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

public import Papers.arxiv_2510_06622.Decompositions
import Mathlib.Analysis.MeanInequalities

/-!
# Rényi Capacity and the Blahut–Arimoto Input Maximization Step

This module formalizes the static variational results of Section IV-C of Ding, Farokhi, Guo, Xu,
and Zhang, *"$\alpha$-leakage Interpretation of Rényi Capacity"* (`arXiv:2510.06622v1`):

* Theorem 1 (`theo:BA`, eq. (29) `eq:BANew`) and its Sibson-type input decomposition (eq. (30)
  `eq:SibsonIDnew`) maximizing $\tilde{D}_\alpha(P_{\hat{X}|Y=y} \| P_X \mid P_{Y|X} \otimes P_X)$
  over the channel input distribution $P_X$ for all orders $\alpha \in [0, \infty)$;
* Rényi capacity $C_\alpha(P_{Y|X})$ and its max–max $\alpha$-leakage characterization (eq. (31)
  `eq:RenyiCap`), attainment on the compact probability simplex for all $\alpha \ge 0$, and bridge
  to the parallel max–min variational representation `InformationTheory.sibsonMutualInfo`.

The alternating maximization algorithm (eqs. (32)–(33)) and its convergence to $C_\alpha(P_{Y|X})$
are formalized in `Papers.arxiv_2510_06622.BlahutArimoto`.

## Main definitions and results

* `Papers.arxiv_2510_06622.baInputWeight`, `Papers.arxiv_2510_06622.baInputPartition`,
  `Papers.arxiv_2510_06622.baInputStep`: Blahut–Arimoto input update $P_X^*$ (Theorem 1).
* `Papers.arxiv_2510_06622.jointFMeanDiv_eq_sum_rpow_inner`,
  `Papers.arxiv_2510_06622.jointFMeanDiv_eq_uncondFMeanDiv_add_baInputStep`,
  `Papers.arxiv_2510_06622.jointFMeanDiv_baInputStep`,
  `Papers.arxiv_2510_06622.jointFMeanDiv_le_baInputStep`: eq. (30) (`eq:SibsonIDnew`) and
  Theorem 1 (`theo:BA`, `eq:BANew`) across all $\alpha \in [0, \infty)$.
* `Papers.arxiv_2510_06622.renyiCapacity`,
  `Papers.arxiv_2510_06622.renyiCapacity_eq_sSup_jointFMeanDiv`,
  `Papers.arxiv_2510_06622.exists_pmfSibsonMutualInfo_eq_renyiCapacity`,
  `Papers.arxiv_2510_06622.ofReal_pmfSibsonMutualInfo_eq_sInf_renyiDiv`,
  `Papers.arxiv_2510_06622.ofReal_renyiCapacity_eq_iSup_sInf_renyiDiv`: Rényi capacity
  $C_\alpha(P_{Y|X})$, max–max characterization (eq. (31)), simplex attainment, and max–min bridge.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2510_06622

variable {X Y : Type*}

/-! ### Section IV-C: Optimal Input Distribution $P_X^*$ (Theorem 1) -/

/-- Unnormalized input weight for the generalized Blahut–Arimoto input update $P_X^*$ at order
$\alpha \in [0, \infty)$ (Section IV-C, Theorem 1, `theo:BA`, lines 467–470):
- $\min_{y \in \mathrm{supp}(W_x)} Q(x|y)$ at $\alpha = 0$,
- $\exp(\sum_y W(y|x) \log Q(x|y))$ at $\alpha = 1$,
- $(\sum_y W(y|x) Q(x|y)^{(\alpha-1)/\alpha})^{\alpha/(\alpha-1)}$ for
  $\alpha \in (0, 1) \cup (1, \infty)$. -/
def baInputWeight [Fintype Y] (α : ℝ) (W : DiscreteChannel X Y) (Q : DiscreteChannel Y X)
    (x : X) : ℝ :=
  if α = 0 then
    Finset.inf' (suppFinset (W x)) (suppFinset_nonempty (W x)) (fun y ↦ (Q y x).toReal)
  else if α = 1 then
    Real.exp (∑ y : Y, (W x y).toReal * Real.log (Q y x).toReal)
  else
    (∑ y : Y, (W x y).toReal * (Q y x).toReal ^ ((α - 1) / α)) ^ (α / (α - 1))

/-- Definitional unfolding of `baInputWeight`. -/
theorem baInputWeight_def [Fintype Y] (α : ℝ) (W : DiscreteChannel X Y) (Q : DiscreteChannel Y X)
    (x : X) :
    baInputWeight α W Q x =
      if α = 0 then
        Finset.inf' (suppFinset (W x)) (suppFinset_nonempty (W x)) (fun y ↦ (Q y x).toReal)
      else if α = 1 then
        Real.exp (∑ y : Y, (W x y).toReal * Real.log (Q y x).toReal)
      else
        (∑ y : Y, (W x y).toReal * (Q y x).toReal ^ ((α - 1) / α)) ^ (α / (α - 1)) := by
  rfl

/-- At $\alpha = 0$, `baInputWeight 0 W Q x = min_{y ∈ supp(W x)} Q(x|y)`. -/
@[simp, grind =]
theorem baInputWeight_zero [Fintype Y] (W : DiscreteChannel X Y) (Q : DiscreteChannel Y X)
    (x : X) :
    baInputWeight 0 W Q x =
      Finset.inf' (suppFinset (W x)) (suppFinset_nonempty (W x)) (fun y ↦ (Q y x).toReal) := by
  simp [baInputWeight_def]

/-- At $\alpha = 1$, `baInputWeight 1 W Q x = exp(∑ y, W(y|x) log Q(x|y))`. -/
@[simp, grind =]
theorem baInputWeight_one [Fintype Y] (W : DiscreteChannel X Y) (Q : DiscreteChannel Y X)
    (x : X) :
    baInputWeight 1 W Q x = Real.exp (∑ y : Y, (W x y).toReal * Real.log (Q y x).toReal) := by
  simp [baInputWeight_def]

/-- For $\alpha \ne 0$ and $\alpha \ne 1$,
`baInputWeight α W Q x = (∑ y, W(y|x) Q(x|y)^((α-1)/α))^(α/(α-1))`. -/
theorem baInputWeight_of_ne [Fintype Y] {α : ℝ} (hα₀ : α ≠ 0) (hα₁ : α ≠ 1)
    (W : DiscreteChannel X Y) (Q : DiscreteChannel Y X) (x : X) :
    baInputWeight α W Q x =
      (∑ y : Y, (W x y).toReal * (Q y x).toReal ^ ((α - 1) / α)) ^ (α / (α - 1)) := by
  simp [baInputWeight_def, hα₀, hα₁]

/-- Non-negativity of `baInputWeight α W Q x`. -/
theorem baInputWeight_nonneg [Fintype Y] (α : ℝ) (W : DiscreteChannel X Y)
    (Q : DiscreteChannel Y X) (x : X) :
    0 ≤ baInputWeight α W Q x := by
  rw [baInputWeight_def]
  split_ifs
  · exact Finset.le_inf' _ _ fun _ _ ↦ ENNReal.toReal_nonneg
  · exact (Real.exp_pos _).le
  · refine Real.rpow_nonneg (Finset.sum_nonneg fun y _ ↦ ?_) _
    exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)

/-- Strict positivity of the inner sum $\sum_y W(y|x) Q(x|y)^\beta$ whenever `Q` covers the
support of `W x`. -/
private lemma sum_channel_mul_rpow_pos [Fintype Y] (β : ℝ) (W : DiscreteChannel X Y)
    (Q : DiscreteChannel Y X) (x : X) (hQx : ∀ y, W x y ≠ 0 → Q y x ≠ 0) :
    0 < ∑ y : Y, (W x y).toReal * (Q y x).toReal ^ β := by
  rw [← sum_suppFinset_toReal_mul]
  refine Finset.sum_pos (fun y hy ↦ ?_) (suppFinset_nonempty (W x))
  have hW : W x y ≠ 0 := mem_suppFinset_iff_ne_zero.1 hy
  have hQ_pos : 0 < (Q y x).toReal := ENNReal.toReal_pos (hQx y hW) ((Q y).apply_ne_top x)
  exact mul_pos (mem_suppFinset_iff.1 hy) (Real.rpow_pos_of_pos hQ_pos β)

/-- Strict positivity of `baInputWeight α W Q x` whenever `W x y ≠ 0 → Q y x ≠ 0` for all `y`. -/
theorem baInputWeight_pos [Fintype Y] (α : ℝ) (W : DiscreteChannel X Y) (Q : DiscreteChannel Y X)
    (x : X) (hQx : ∀ y, W x y ≠ 0 → Q y x ≠ 0) :
    0 < baInputWeight α W Q x := by
  rw [baInputWeight_def]
  split_ifs
  · obtain ⟨y, hy, hmy⟩ := Finset.exists_mem_eq_inf' (suppFinset_nonempty (W x))
      (fun y ↦ (Q y x).toReal)
    rw [hmy]
    exact ENNReal.toReal_pos (hQx y (mem_suppFinset_iff_ne_zero.1 hy)) ((Q y).apply_ne_top x)
  · exact Real.exp_pos _
  · exact Real.rpow_pos_of_pos (sum_channel_mul_rpow_pos _ W Q x hQx) _

/-- Partition function $\sum_{x \in \mathcal{X}} \mathrm{baInputWeight}\,\alpha\,W\,Q\,x$ of the
generalized Blahut–Arimoto input update (Theorem 1, eq. (29), line 467). -/
def baInputPartition [Fintype X] [Fintype Y] (α : ℝ) (W : DiscreteChannel X Y)
    (Q : DiscreteChannel Y X) : ℝ :=
  ∑ x : X, baInputWeight α W Q x

/-- Definitional unfolding of `baInputPartition`. -/
theorem baInputPartition_def [Fintype X] [Fintype Y] (α : ℝ) (W : DiscreteChannel X Y)
    (Q : DiscreteChannel Y X) :
    baInputPartition α W Q = ∑ x : X, baInputWeight α W Q x := by rfl

/-- Strict positivity of `baInputPartition α W Q` on a nonempty input alphabet when `Q` covers the
support of `W`. -/
theorem baInputPartition_pos [Fintype X] [Nonempty X] [Fintype Y] (α : ℝ)
    (W : DiscreteChannel X Y) (Q : DiscreteChannel Y X)
    (hQ : ∀ x y, W x y ≠ 0 → Q y x ≠ 0) :
    0 < baInputPartition α W Q := by
  rw [baInputPartition_def]
  exact Finset.sum_pos (fun x _ ↦ baInputWeight_pos α W Q x (hQ x)) Finset.univ_nonempty

private lemma isProbDist_baInput [Fintype X] [Fintype Y] (α : ℝ) (W : DiscreteChannel X Y)
    (Q : DiscreteChannel Y X) (hZ : 0 < baInputPartition α W Q) :
    IsProbDist (fun x : X ↦ baInputWeight α W Q x / baInputPartition α W Q) := by
  rw [isProbDist_iff]
  refine ⟨fun x ↦ div_nonneg (baInputWeight_nonneg α W Q x) hZ.le, ?_⟩
  rw [← Finset.sum_div, ← baInputPartition_def, div_self hZ.ne']

/-- Optimal input distribution $P_X^* \in \mathrm{PMF}\,X$ maximizing
$\tilde{D}_\alpha(Q \| P_X \mid W \otimes P_X)$ for fixed channel `W` and estimation decision `Q`
(Theorem 1, `theo:BA`, line 470), defaulting to `PMF.uniformFintype X` if the partition sum
vanishes. -/
def baInputStep [Fintype X] [Nonempty X] [Fintype Y] (α : ℝ) (W : DiscreteChannel X Y)
    (Q : DiscreteChannel Y X) : PMF X :=
  if hZ : 0 < baInputPartition α W Q then
    (isProbDist_baInput α W Q hZ).toPMF
  else PMF.uniformFintype X

/-- Real probability mass `(baInputStep α W Q x).toReal` when `Q` covers the support of `W`. -/
theorem toReal_baInputStep_apply [Fintype X] [Nonempty X] [Fintype Y] (α : ℝ)
    (W : DiscreteChannel X Y) (Q : DiscreteChannel Y X)
    (hQ : ∀ x y, W x y ≠ 0 → Q y x ≠ 0) (x : X) :
    (baInputStep α W Q x).toReal = baInputWeight α W Q x / baInputPartition α W Q := by
  have hZ : 0 < baInputPartition α W Q := baInputPartition_pos α W Q hQ
  have hEq : baInputStep α W Q = (isProbDist_baInput α W Q hZ).toPMF := by
    simp [baInputStep, hZ]
  rw [hEq]
  exact (isProbDist_baInput α W Q hZ).toReal_toPMF_apply x

/-- `baInputStep α W Q` assigns strictly positive probability to every input symbol `x : X`
whenever `Q` covers the support of `W`. -/
theorem baInputStep_ne_zero [Fintype X] [Nonempty X] [Fintype Y] (α : ℝ)
    (W : DiscreteChannel X Y) (Q : DiscreteChannel Y X)
    (hQ : ∀ x y, W x y ≠ 0 → Q y x ≠ 0) (x : X) :
    baInputStep α W Q x ≠ 0 := by
  intro hx
  have hpos : 0 < (baInputStep α W Q x).toReal := by
    rw [toReal_baInputStep_apply α W Q hQ x]
    exact div_pos (baInputWeight_pos α W Q x (hQ x)) (baInputPartition_pos α W Q hQ)
  simp [hx] at hpos

/-- Full-support characterization `(baInputStep α W Q).support = Set.univ` when `Q` covers the
support of `W`. -/
theorem support_baInputStep [Fintype X] [Nonempty X] [Fintype Y] (α : ℝ)
    (W : DiscreteChannel X Y) (Q : DiscreteChannel Y X)
    (hQ : ∀ x y, W x y ≠ 0 → Q y x ≠ 0) :
    (baInputStep α W Q).support = Set.univ := by
  ext x
  simp [PMF.mem_support_iff, baInputStep_ne_zero α W Q hQ x]

/-! ### Section IV-C: Equation (30) (`eq:SibsonIDnew`) and Theorem 1 (`theo:BA`, `eq:BANew`) -/

/-- Rewritten joint $\tilde{f}$-mean objective (Section IV-C, lines 475–476): for $\alpha > 0$ with
$\alpha \ne 1$,
$$\tilde{D}_\alpha(Q \| P_X \mid W \otimes P_X) =
  \frac{\alpha}{\alpha - 1} \log \sum_{x \in \mathcal{X}} P_X^{1/\alpha}(x)
    \sum_{y \in \mathcal{Y}} W(y|x) Q^{(\alpha - 1)/\alpha}(x|y).$$ -/
theorem jointFMeanDiv_eq_sum_rpow_inner [Fintype X] [Fintype Y] {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≠ 1) (p : PMF X) (W : DiscreteChannel X Y) (Q : DiscreteChannel Y X) :
    jointFMeanDiv α p W Q =
      (α / (α - 1)) * Real.log (∑ x : X, (p x).toReal ^ (1 / α) *
        ∑ y : Y, (W x y).toReal * (Q y x).toReal ^ ((α - 1) / α)) := by
  rw [jointFMeanDiv_of_ne hα₀.ne' hα₁]
  congr 2
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hpx : p x = 0
  · simp [hpx, Real.zero_rpow (inv_ne_zero hα₀.ne')]
  · have hp_pos : 0 < (p x).toReal := ENNReal.toReal_pos hpx (p.apply_ne_top x)
    have hq_nn : 0 ≤ (Q y x).toReal := ENNReal.toReal_nonneg
    rw [Real.div_rpow hq_nn hp_pos.le, div_eq_mul_inv, ← Real.rpow_neg hp_pos.le]
    have hpow : (p x).toReal * (p x).toReal ^ (-((α - 1) / α)) = (p x).toReal ^ (1 / α) := by
      nth_rw 1 [← Real.rpow_one (p x).toReal]
      rw [← Real.rpow_add hp_pos]
      congr 1
      field_simp [hα₀.ne']
      ring
    calc
      (W x y).toReal * (p x).toReal * ((Q y x).toReal ^ ((α - 1) / α) *
          (p x).toReal ^ (-((α - 1) / α)))
          = ((p x).toReal * (p x).toReal ^ (-((α - 1) / α))) *
            ((W x y).toReal * (Q y x).toReal ^ ((α - 1) / α)) := by ring
      _ = (p x).toReal ^ (1 / α) * ((W x y).toReal * (Q y x).toReal ^ ((α - 1) / α)) := by
          rw [hpow]

private lemma inf_mul_const_nonneg' {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    s.inf' hs (fun i ↦ f i * c) = s.inf' hs f * c := by
  apply le_antisymm
  · obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_inf' hs f
    exact (Finset.inf'_le (fun j ↦ f j * c) hi).trans_eq (by rw [hfi])
  · exact Finset.le_inf' hs _ fun i hi ↦ mul_le_mul_of_nonneg_right (Finset.inf'_le f hi) hc

private lemma jointFMeanDiv_zero_eq_log_inf [Fintype X] [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y) (Q : DiscreteChannel Y X)
    (hQ : ∀ x y, W x y ≠ 0 → Q y x ≠ 0) :
    jointFMeanDiv 0 p W Q =
      Real.log ((suppFinset p).inf' (suppFinset_nonempty p)
        (fun x ↦ baInputWeight 0 W Q x / (p x).toReal)) := by
  simp only [jointFMeanDiv_def, ↓reduceIte, condFMeanDiv_zero]
  set M := (suppFinset p).inf' (suppFinset_nonempty p)
    (fun x ↦ baInputWeight 0 W Q x / (p x).toReal)
  have hM_pos : 0 < M := by
    obtain ⟨x, hx, hmx⟩ := Finset.exists_mem_eq_inf' (suppFinset_nonempty p)
      (fun x ↦ baInputWeight 0 W Q x / (p x).toReal)
    change M = _ at hmx
    rw [hmx]
    exact div_pos (baInputWeight_pos 0 W Q x (hQ x)) (mem_suppFinset_iff.1 hx)
  have hpos_y : ∀ y ∈ suppFinset (channelOutputPMF p W),
      0 < (suppFinset (posteriorPMF p W y)).inf' (suppFinset_nonempty _)
        (fun x ↦ (Q y x).toReal / (p x).toReal) := fun y hy ↦ by
    obtain ⟨x, hx, hmx⟩ := Finset.exists_mem_eq_inf'
      (suppFinset_nonempty (posteriorPMF p W y)) (fun x ↦ (Q y x).toReal / (p x).toReal)
    rw [hmx]
    have hy0 : channelOutputPMF p W y ≠ 0 := mem_suppFinset_iff_ne_zero.1 hy
    have hrx : posteriorPMF p W y x ≠ 0 := mem_suppFinset_iff_ne_zero.1 hx
    rw [posteriorPMF_apply_of_ne_zero hy0] at hrx
    have hmul : p x * W x y ≠ 0 := fun h ↦ by simp [h] at hrx
    exact div_pos
      (ENNReal.toReal_pos (hQ x y (right_ne_zero_of_mul hmul)) ((Q y).apply_ne_top x))
      (ENNReal.toReal_pos (left_ne_zero_of_mul hmul) (p.apply_ne_top x))
  apply le_antisymm
  · obtain ⟨x, hx, hmx⟩ := Finset.exists_mem_eq_inf' (suppFinset_nonempty p)
      (fun x ↦ baInputWeight 0 W Q x / (p x).toReal)
    obtain ⟨y, hy, hmy⟩ := Finset.exists_mem_eq_inf' (suppFinset_nonempty (W x))
      (fun y ↦ (Q y x).toReal)
    have hpx : p x ≠ 0 := mem_suppFinset_iff_ne_zero.1 hx
    have hWxy : W x y ≠ 0 := mem_suppFinset_iff_ne_zero.1 hy
    have hy_out : channelOutputPMF p W y ≠ 0 := by
      rw [channelOutputPMF_apply_fintype]
      intro hsum0
      exact mul_ne_zero hpx hWxy ((Finset.sum_eq_zero_iff.1 hsum0) x (Finset.mem_univ x))
    have hy_supp : y ∈ suppFinset (channelOutputPMF p W) := mem_suppFinset_iff_ne_zero.2 hy_out
    have hx_post : x ∈ suppFinset (posteriorPMF p W y) := by
      rw [mem_suppFinset_iff_ne_zero, posteriorPMF_apply_of_ne_zero hy_out]
      exact ENNReal.div_ne_zero.2 ⟨mul_ne_zero hpx hWxy, PMF.apply_ne_top _ y⟩
    refine (Finset.inf'_le _ hy_supp).trans ?_
    refine Real.log_le_log (hpos_y y hy_supp) ?_
    calc
      (suppFinset (posteriorPMF p W y)).inf' (suppFinset_nonempty _)
          (fun x' ↦ (Q y x').toReal / (p x').toReal)
          ≤ (Q y x).toReal / (p x).toReal := Finset.inf'_le _ hx_post
      _ = baInputWeight 0 W Q x / (p x).toReal := by rw [baInputWeight_zero, ← hmy]
      _ = M := hmx.symm
  · refine Finset.le_inf' _ _ fun y hy ↦ ?_
    refine Real.log_le_log hM_pos ?_
    refine Finset.le_inf' _ _ fun x hx ↦ ?_
    have hy0 : channelOutputPMF p W y ≠ 0 := mem_suppFinset_iff_ne_zero.1 hy
    have hrx : posteriorPMF p W y x ≠ 0 := mem_suppFinset_iff_ne_zero.1 hx
    rw [posteriorPMF_apply_of_ne_zero hy0] at hrx
    have hmul : p x * W x y ≠ 0 := fun h ↦ by simp [h] at hrx
    have hx_supp : x ∈ suppFinset p := mem_suppFinset_iff_ne_zero.2 (left_ne_zero_of_mul hmul)
    have hy_suppW : y ∈ suppFinset (W x) := mem_suppFinset_iff_ne_zero.2 (right_ne_zero_of_mul hmul)
    calc
      M ≤ baInputWeight 0 W Q x / (p x).toReal := Finset.inf'_le _ hx_supp
      _ ≤ (Q y x).toReal / (p x).toReal := by
        rw [baInputWeight_zero]
        exact div_le_div_of_nonneg_right (Finset.inf'_le _ hy_suppW) ENNReal.toReal_nonneg

/-- Core identity behind Equation (30) and Theorem 1: for all $\alpha \ge 0$,
$$\tilde{D}_\alpha(Q \| P_X \mid W \otimes P_X) =
  \tilde{D}_\alpha(P_X^* \| P_X) + \log(\mathrm{baInputPartition}\,\alpha\,W\,Q).$$ -/
private lemma jointFMeanDiv_eq_uncondFMeanDiv_add_log_partition [Fintype X] [Nonempty X]
    [Fintype Y] {α : ℝ} (hα : 0 ≤ α) (p : PMF X) (W : DiscreteChannel X Y)
    (Q : DiscreteChannel Y X) (hQ : ∀ x y, W x y ≠ 0 → Q y x ≠ 0) :
    jointFMeanDiv α p W Q =
      uncondFMeanDiv α (baInputStep α W Q) p + Real.log (baInputPartition α W Q) := by
  set Z := baInputPartition α W Q
  have hZ_pos : 0 < Z := baInputPartition_pos α W Q hQ
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · rw [jointFMeanDiv_zero_eq_log_inf p W Q hQ, uncondFMeanDiv_def, condFMeanDiv_zero]
    have hinf_pos :
        0 < (suppFinset p).inf' (suppFinset_nonempty p)
          (fun x ↦ (baInputStep 0 W Q x).toReal / (p x).toReal) := by
      obtain ⟨x, hx, hmx⟩ := Finset.exists_mem_eq_inf' (suppFinset_nonempty p)
        (fun x ↦ (baInputStep 0 W Q x).toReal / (p x).toReal)
      rw [hmx]
      exact div_pos
        (ENNReal.toReal_pos (baInputStep_ne_zero 0 W Q hQ x) ((baInputStep 0 W Q).apply_ne_top x))
        (mem_suppFinset_iff.1 hx)
    have hinf_eq :
        (suppFinset p).inf' (suppFinset_nonempty p)
          (fun x ↦ baInputWeight 0 W Q x / (p x).toReal) =
        (suppFinset p).inf' (suppFinset_nonempty p)
          (fun x ↦ (baInputStep 0 W Q x).toReal / (p x).toReal) * Z := by
      rw [← inf_mul_const_nonneg' _ _ _ hZ_pos.le]
      refine Finset.inf'_congr _ rfl fun x _ ↦ ?_
      rw [toReal_baInputStep_apply 0 W Q hQ x]
      dsimp only [Z]
      rw [div_right_comm, div_mul_cancel₀ _ hZ_pos.ne']
    rw [hinf_eq, Real.log_mul hinf_pos.ne' hZ_pos.ne']
  · by_cases h1 : α = 1
    · subst h1
      simp only [jointFMeanDiv_def, one_ne_zero, ↓reduceIte, condFMeanDiv_one, uncondFMeanDiv_def]
      have hrewrite :
          (∑ y : Y, (channelOutputPMF p W y).toReal *
            ∑ x : X, (posteriorPMF p W y x).toReal * Real.log ((Q y x).toReal / (p x).toReal)) =
          ∑ x : X, (p x).toReal *
            (∑ y : Y, (W x y).toReal * Real.log ((Q y x).toReal / (p x).toReal)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← mul_assoc, mul_toReal_posteriorPMF_apply, mul_assoc]
      rw [hrewrite, ← sum_suppFinset_toReal_mul p, ← sum_suppFinset_toReal_mul p]
      have hlogZ : Real.log Z = ∑ x ∈ suppFinset p, (p x).toReal * Real.log Z := by
        rw [← Finset.sum_mul, show (∑ x ∈ suppFinset p, (p x).toReal) = 1 from by
          simpa [sum_toReal_pmf] using sum_suppFinset_toReal_mul p (fun _ ↦ 1), one_mul]
      rw [hlogZ, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [← mul_add]
      congr 1
      have hp_pos : 0 < (p x).toReal := mem_suppFinset_iff.1 hx
      have hw_pos : 0 < baInputWeight 1 W Q x := baInputWeight_pos 1 W Q x (hQ x)
      have hstep_pos : 0 < (baInputStep 1 W Q x).toReal := by
        rw [toReal_baInputStep_apply 1 W Q hQ x]
        exact div_pos hw_pos hZ_pos
      have hinner :
          (∑ y : Y, (W x y).toReal * Real.log ((Q y x).toReal / (p x).toReal)) =
            (∑ y : Y, (W x y).toReal * Real.log (Q y x).toReal) - Real.log (p x).toReal := by
        rw [← sum_suppFinset_toReal_mul (W x), ← sum_suppFinset_toReal_mul (W x)]
        have hsum1 : ∑ y ∈ suppFinset (W x), (W x y).toReal = 1 := by
          simpa [sum_toReal_pmf] using sum_suppFinset_toReal_mul (W x) (fun _ ↦ 1)
        calc
          ∑ y ∈ suppFinset (W x), (W x y).toReal * Real.log ((Q y x).toReal / (p x).toReal)
              = ∑ y ∈ suppFinset (W x),
                  ((W x y).toReal * Real.log (Q y x).toReal -
                    (W x y).toReal * Real.log (p x).toReal) := by
                refine Finset.sum_congr rfl fun y hy ↦ ?_
                have hQ_pos : 0 < (Q y x).toReal :=
                  ENNReal.toReal_pos (hQ x y (mem_suppFinset_iff_ne_zero.1 hy))
                    ((Q y).apply_ne_top x)
                rw [Real.log_div hQ_pos.ne' hp_pos.ne', mul_sub]
          _ = (∑ y ∈ suppFinset (W x), (W x y).toReal * Real.log (Q y x).toReal) -
                (∑ y ∈ suppFinset (W x), (W x y).toReal) * Real.log (p x).toReal := by
              rw [Finset.sum_sub_distrib, Finset.sum_mul]
          _ = (∑ y ∈ suppFinset (W x), (W x y).toReal * Real.log (Q y x).toReal) -
                Real.log (p x).toReal := by rw [hsum1, one_mul]
      rw [hinner, Real.log_div hstep_pos.ne' hp_pos.ne', toReal_baInputStep_apply 1 W Q hQ x,
        Real.log_div hw_pos.ne' hZ_pos.ne', baInputWeight_one, Real.log_exp]
      ring
    · rw [jointFMeanDiv_eq_sum_rpow_inner hα_pos h1, uncondFMeanDiv_eq_sum_rpow hα_pos h1]
      set S := ∑ x : X, (p x).toReal ^ (1 / α) *
        (baInputStep α W Q x).toReal ^ ((α - 1) / α)
      have hS_pos : 0 < S := by
        refine Finset.sum_pos' (fun x _ ↦ mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
          (Real.rpow_nonneg ENNReal.toReal_nonneg _)) ?_
        obtain ⟨x₀, hx₀⟩ := suppFinset_nonempty p
        refine ⟨x₀, Finset.mem_univ x₀, mul_pos (Real.rpow_pos_of_pos (mem_suppFinset_iff.1 hx₀) _)
          (Real.rpow_pos_of_pos ?_ _)⟩
        exact ENNReal.toReal_pos (baInputStep_ne_zero α W Q hQ x₀)
          ((baInputStep α W Q).apply_ne_top x₀)
      have hsum_eq :
          (∑ x : X, (p x).toReal ^ (1 / α) *
            ∑ y : Y, (W x y).toReal * (Q y x).toReal ^ ((α - 1) / α)) =
          S * Z ^ ((α - 1) / α) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [mul_assoc]
        congr 1
        set g := ∑ y : Y, (W x y).toReal * (Q y x).toReal ^ ((α - 1) / α)
        have hg_pos : 0 < g := sum_channel_mul_rpow_pos ((α - 1) / α) W Q x (hQ x)
        have hw_eq : baInputWeight α W Q x = g ^ (α / (α - 1)) :=
          baInputWeight_of_ne hα_pos.ne' h1 W Q x
        have hw_rpow : (baInputWeight α W Q x) ^ ((α - 1) / α) = g := by
          rw [hw_eq, ← Real.rpow_mul hg_pos.le]
          have hexp : (α / (α - 1)) * ((α - 1) / α) = 1 := by
            field_simp [hα_pos.ne', sub_ne_zero.2 h1]
          rw [hexp, Real.rpow_one]
        rw [toReal_baInputStep_apply α W Q hQ x,
          Real.div_rpow (baInputWeight_nonneg α W Q x) hZ_pos.le,
          div_mul_cancel₀ _ (Real.rpow_pos_of_pos hZ_pos _).ne', hw_rpow]
      have hZ_rpow_pos : 0 < Z ^ ((α - 1) / α) := Real.rpow_pos_of_pos hZ_pos _
      rw [hsum_eq, Real.log_mul hS_pos.ne' hZ_rpow_pos.ne', Real.log_rpow hZ_pos, mul_add]
      congr 1
      have hcancel : (α / (α - 1)) * ((α - 1) / α * Real.log Z) = Real.log Z := by
        field_simp [hα_pos.ne', sub_ne_zero.2 h1]
      exact hcancel

/-- **Exact maximum value in Theorem 1 (`theo:BA`, `eq:BANew`, Section IV-C, lines 467 and
486–487)**: for all $\alpha \ge 0$ and `Q` covering the support of `W`,
$\tilde{D}_\alpha(Q \| P_X^* \mid W \otimes P_X^*) = \log(\mathrm{baInputPartition}\,\alpha\,W\,Q)$.
-/
theorem jointFMeanDiv_baInputStep [Fintype X] [Nonempty X] [Fintype Y] {α : ℝ} (hα : 0 ≤ α)
    (W : DiscreteChannel X Y) (Q : DiscreteChannel Y X)
    (hQ : ∀ x y, W x y ≠ 0 → Q y x ≠ 0) :
    jointFMeanDiv α (baInputStep α W Q) W Q = Real.log (baInputPartition α W Q) := by
  rw [jointFMeanDiv_eq_uncondFMeanDiv_add_log_partition hα (baInputStep α W Q) W Q hQ,
    uncondFMeanDiv_self hα, zero_add]

/-- **Equation (30) (`eq:SibsonIDnew`, Section IV-C, lines 479–482)**: for all $\alpha \ge 0$, any
input distribution `p : PMF X`, and any `Q : DiscreteChannel Y X` covering the support of `W`,
$$\tilde{D}_\alpha(Q \| P_X \mid W \otimes P_X) =
  \tilde{D}_\alpha(P_X^* \| P_X) + \tilde{D}_\alpha(Q \| P_X^* \mid W \otimes P_X^*).$$ -/
theorem jointFMeanDiv_eq_uncondFMeanDiv_add_baInputStep [Fintype X] [Nonempty X] [Fintype Y]
    {α : ℝ} (hα : 0 ≤ α) (p : PMF X) (W : DiscreteChannel X Y) (Q : DiscreteChannel Y X)
    (hQ : ∀ x y, W x y ≠ 0 → Q y x ≠ 0) :
    jointFMeanDiv α p W Q =
      uncondFMeanDiv α (baInputStep α W Q) p + jointFMeanDiv α (baInputStep α W Q) W Q := by
  rw [jointFMeanDiv_baInputStep hα W Q hQ]
  exact jointFMeanDiv_eq_uncondFMeanDiv_add_log_partition hα p W Q hQ

/-- **Theorem 1 (`theo:BA`, `eq:BANew`, Section IV-C, lines 463–489)**: for all $\alpha \ge 0$,
any input distribution `p : PMF X`, and any `Q : DiscreteChannel Y X` covering the support of `W`,
$$\tilde{D}_\alpha(Q \| P_X \mid W \otimes P_X) \le
  \tilde{D}_\alpha(Q \| P_X^* \mid W \otimes P_X^*) = \log Z_\alpha.$$ -/
theorem jointFMeanDiv_le_baInputStep [Fintype X] [Nonempty X] [Fintype Y] {α : ℝ} (hα : 0 ≤ α)
    (p : PMF X) (W : DiscreteChannel X Y) (Q : DiscreteChannel Y X)
    (hQ : ∀ x y, W x y ≠ 0 → Q y x ≠ 0) :
    jointFMeanDiv α p W Q ≤ jointFMeanDiv α (baInputStep α W Q) W Q := by
  rw [jointFMeanDiv_eq_uncondFMeanDiv_add_baInputStep hα p W Q hQ]
  have hle : uncondFMeanDiv α (baInputStep α W Q) p ≤ 0 :=
    uncondFMeanDiv_le_zero hα (by rw [support_baInputStep α W Q hQ]; exact Set.subset_univ _)
  linarith

/-! ### Section IV-C: Rényi Capacity $C_\alpha(P_{Y|X})$ (Equation (31)) and Simplex Attainment -/

/-- **Rényi capacity** $C_\alpha(P_{Y|X}) = \sup_{P_X} I_\alpha^{\mathrm{S}}(P_X, P_{Y|X})$ of a
discrete channel `W : DiscreteChannel X Y` at order $\alpha \in [0, \infty)$
(Section IV-C, eq. (31), `eq:RenyiCap`, lines 491–495). -/
def renyiCapacity [Fintype X] [Fintype Y] (α : ℝ) (W : DiscreteChannel X Y) : ℝ :=
  sSup (Set.range fun p : PMF X ↦ pmfSibsonMutualInfo α p W)

/-- Definitional unfolding of `renyiCapacity`. -/
theorem renyiCapacity_def [Fintype X] [Fintype Y] (α : ℝ) (W : DiscreteChannel X Y) :
    renyiCapacity α W = sSup (Set.range fun p : PMF X ↦ pmfSibsonMutualInfo α p W) := by rfl

/-- Order-$1$ Sibson mutual information as input-averaged channel KL divergence:
$I_1^{\mathrm{S}}(P_X, W) = \sum_{x \in \mathcal{X}} P_X(x) D_1(W_x \| P_Y)$. -/
theorem pmfSibsonMutualInfo_one_eq_sum_pmfRenyiDiv [Fintype X] [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y) :
    pmfSibsonMutualInfo 1 p W =
      ∑ x : X, (p x).toReal * pmfRenyiDiv 1 (W x) (channelOutputPMF p W) := by
  simp only [pmfSibsonMutualInfo_one, pmfRenyiDiv_one, discreteKLDiv_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← mul_assoc, mul_toReal_posteriorPMF_apply, mul_assoc]
  by_cases hpx : p x = 0
  · simp [hpx]
  by_cases hWxy : W x y = 0
  · simp [hWxy]
  have hy_out : channelOutputPMF p W y ≠ 0 := by
    rw [channelOutputPMF_apply_fintype]
    intro hsum0
    exact mul_ne_zero hpx hWxy ((Finset.sum_eq_zero_iff.1 hsum0) x (Finset.mem_univ x))
  have hp_pos : 0 < (p x).toReal := ENNReal.toReal_pos hpx (p.apply_ne_top x)
  rw [toReal_posteriorPMF_apply_of_ne_zero hy_out x]
  congr 2
  field_simp [hp_pos.ne']

/-- Order-$1$ Sibson mutual information equals Shannon channel mutual information in nats:
$I_1^{\mathrm{S}}(P_X, W) = I(P_X, W) \log 2$. -/
theorem pmfSibsonMutualInfo_one_eq_channelMutualInfo_mul_log_two [Fintype X] [Fintype Y]
    (p : PMF X) (W : DiscreteChannel X Y) :
    pmfSibsonMutualInfo 1 p W = channelMutualInfo p W * Real.log 2 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [pmfSibsonMutualInfo_one_eq_sum_pmfRenyiDiv, channelMutualInfo_eq_sum_discreteKLDiv]
  simp_rw [← mul_div_assoc, pmfRenyiDiv_one]
  rw [← Finset.sum_div, div_mul_cancel₀ _ hlog2]

/-- Non-negativity of Sibson mutual information: $0 \le I_\alpha^{\mathrm{S}}(P_X, W)$ for all
$\alpha \ge 0$. -/
theorem pmfSibsonMutualInfo_nonneg [Fintype X] [Fintype Y] {α : ℝ} (hα : 0 ≤ α) (p : PMF X)
    (W : DiscreteChannel X Y) :
    0 ≤ pmfSibsonMutualInfo α p W := by
  have h0 : jointFMeanDiv α p W (fun _ ↦ p) = 0 := by
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · simp only [jointFMeanDiv_def, ↓reduceIte, condFMeanDiv_zero]
      have hconst : ∀ y ∈ suppFinset (channelOutputPMF p W),
          Real.log ((suppFinset (posteriorPMF p W y)).inf' (suppFinset_nonempty _)
            (fun x ↦ (p x).toReal / (p x).toReal)) = 0 := fun y _ ↦ by
        have hinf : (suppFinset (posteriorPMF p W y)).inf' (suppFinset_nonempty _)
            (fun x ↦ (p x).toReal / (p x).toReal) = 1 := by
          apply le_antisymm
          · obtain ⟨x₀, hx₀⟩ := suppFinset_nonempty (posteriorPMF p W y)
            have hpx₀ : 0 < (p x₀).toReal :=
              mem_suppFinset_iff.1 (suppFinset_posteriorPMF_subset p W y hx₀)
            exact (Finset.inf'_le _ hx₀).trans_eq (div_self hpx₀.ne')
          · refine Finset.le_inf' _ _ fun x hx ↦ ?_
            have hpx : 0 < (p x).toReal :=
              mem_suppFinset_iff.1 (suppFinset_posteriorPMF_subset p W y hx)
            rw [div_self hpx.ne']
        simp [hinf]
      have hinf0 : (suppFinset (channelOutputPMF p W)).inf' (suppFinset_nonempty _)
          (fun y ↦ Real.log ((suppFinset (posteriorPMF p W y)).inf' (suppFinset_nonempty _)
            (fun x ↦ (p x).toReal / (p x).toReal))) = 0 := by
        apply le_antisymm
        · obtain ⟨y₀, hy₀⟩ := suppFinset_nonempty (channelOutputPMF p W)
          exact (Finset.inf'_le _ hy₀).trans_eq (hconst y₀ hy₀)
        · exact Finset.le_inf' _ _ fun y hy ↦ (hconst y hy).ge
      exact hinf0
    · by_cases h1 : α = 1
      · subst h1
        simp only [jointFMeanDiv_def, one_ne_zero, ↓reduceIte, condFMeanDiv_one]
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        have hinner : ∑ x : X, (posteriorPMF p W y x).toReal *
            Real.log ((p x).toReal / (p x).toReal) = 0 := by
          rw [← sum_suppFinset_toReal_mul]
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hpx : 0 < (p x).toReal :=
            mem_suppFinset_iff.1 (suppFinset_posteriorPMF_subset p W y hx)
          simp [div_self hpx.ne']
        rw [hinner, mul_zero]
      · rw [jointFMeanDiv_of_ne hα_pos.ne' h1]
        have hsum1 : ∑ x : X, ∑ y : Y, (W x y).toReal * (p x).toReal *
            ((p x).toReal / (p x).toReal) ^ ((α - 1) / α) = 1 := by
          calc
            ∑ x : X, ∑ y : Y, (W x y).toReal * (p x).toReal *
                ((p x).toReal / (p x).toReal) ^ ((α - 1) / α)
                = ∑ x : X, (p x).toReal * ∑ y : Y, (W x y).toReal := by
                  refine Finset.sum_congr rfl fun x _ ↦ ?_
                  by_cases hpx : p x = 0
                  · simp [hpx]
                  · have hp_pos : 0 < (p x).toReal := ENNReal.toReal_pos hpx (p.apply_ne_top x)
                    simp [div_self hp_pos.ne', Finset.mul_sum, mul_comm]
            _ = ∑ x : X, (p x).toReal * 1 := by
                  refine Finset.sum_congr rfl fun x _ ↦ by rw [sum_toReal_pmf]
            _ = 1 := by simp [sum_toReal_pmf]
        simp [hsum1]
  rw [← h0]
  exact jointFMeanDiv_le_pmfSibsonMutualInfo hα p W (fun _ ↦ p)
    (fun y _ ↦ support_posteriorPMF_subset p W y)

private lemma rpow_sum_le_sum_rpow_of_le_one {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    (∑ i ∈ s, f i) ^ r ≤ ∑ i ∈ s, (f i) ^ r := by
  by_cases hsum : ∑ i ∈ s, f i = 0
  · rw [hsum, Real.zero_rpow hr₀.ne']
    exact Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hf i hi) r
  · have hsum_pos : 0 < ∑ i ∈ s, f i :=
      lt_of_le_of_ne (Finset.sum_nonneg hf) (Ne.symm hsum)
    have hdiv : ∑ i ∈ s, (f i / ∑ j ∈ s, f j) ^ r ≥ 1 := by
      calc
        (1 : ℝ) = ∑ i ∈ s, (f i / ∑ j ∈ s, f j) := by
          rw [← Finset.sum_div, div_self hsum_pos.ne']
        _ ≤ ∑ i ∈ s, (f i / ∑ j ∈ s, f j) ^ r := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hfi_le : f i / ∑ j ∈ s, f j ≤ 1 :=
            (div_le_one hsum_pos).2 (Finset.single_le_sum hf hi)
          have hfi_nn : 0 ≤ f i / ∑ j ∈ s, f j := div_nonneg (hf i hi) hsum_pos.le
          rcases eq_or_lt_of_le hfi_nn with h0 | hpos
          · rw [← h0, Real.zero_rpow hr₀.ne']
          · simpa using Real.rpow_le_rpow_of_exponent_ge hpos hfi_le hr₁
    have hmul := mul_le_mul_of_nonneg_right hdiv (Real.rpow_nonneg hsum_pos.le r)
    rw [one_mul, Finset.sum_mul] at hmul
    refine hmul.trans_eq ?_
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Real.div_rpow (hf i hi) hsum_pos.le,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hsum_pos r).ne']

private lemma pmfSibsonMutualInfo_le_log_card_of_one_lt [Fintype X] [Fintype Y] {α : ℝ}
    (hα₁ : 1 < α) (p : PMF X) (W : DiscreteChannel X Y) :
    pmfSibsonMutualInfo α p W ≤ Real.log (Fintype.card X) := by
  have hα₀ : 0 < α := zero_lt_one.trans hα₁
  have hinv_pos : 0 < α⁻¹ := inv_pos.2 hα₀
  have hinv_le1 : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hα₁.le
  have hne : Nonempty X := p.support_nonempty.nonempty
  have hcard_pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  rw [pmfSibsonMutualInfo_of_ne hα₀.ne' hα₁.ne']
  have hpart_pos : 0 < pmfSibsonPartition α p W := by
    rw [pmfSibsonPartition_def]
    obtain ⟨x₀, hx₀⟩ := suppFinset_nonempty p
    obtain ⟨y₀, hy₀⟩ := suppFinset_nonempty (W x₀)
    have hterm : 0 < (∑ x : X, (p x).toReal * (W x y₀).toReal ^ α) ^ α⁻¹ := by
      refine Real.rpow_pos_of_pos ?_ _
      refine (mul_pos (mem_suppFinset_iff.1 hx₀)
        (Real.rpow_pos_of_pos (mem_suppFinset_iff.1 hy₀) α)).trans_le ?_
      exact Finset.single_le_sum (f := fun x : X ↦ (p x).toReal * (W x y₀).toReal ^ α)
        (fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg α))
        (Finset.mem_univ x₀)
    exact hterm.trans_le (Finset.single_le_sum
      (f := fun y : Y ↦ (∑ x : X, (p x).toReal * (W x y).toReal ^ α) ^ α⁻¹)
      (fun y _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun x _ ↦
        mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg α)) _)
      (Finset.mem_univ y₀))
  have hpart_le : pmfSibsonPartition α p W ≤ (Fintype.card X : ℝ) ^ ((α - 1) / α) := by
    have hstep1 : pmfSibsonPartition α p W ≤ ∑ x : X, (p x).toReal ^ α⁻¹ := by
      rw [pmfSibsonPartition_def]
      calc
        ∑ y : Y, (∑ x : X, (p x).toReal * (W x y).toReal ^ α) ^ α⁻¹
            ≤ ∑ y : Y, ∑ x : X, ((p x).toReal * (W x y).toReal ^ α) ^ α⁻¹ := by
              refine Finset.sum_le_sum fun y _ ↦ ?_
              exact rpow_sum_le_sum_rpow_of_le_one Finset.univ
                (fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg
                  (Real.rpow_nonneg ENNReal.toReal_nonneg α)) hinv_pos hinv_le1
        _ = ∑ x : X, ∑ y : Y, (p x).toReal ^ α⁻¹ * (W x y).toReal := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
              rw [Real.mul_rpow ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg α),
                ← Real.rpow_mul ENNReal.toReal_nonneg, mul_inv_cancel₀ hα₀.ne', Real.rpow_one]
        _ = ∑ x : X, (p x).toReal ^ α⁻¹ := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [← Finset.mul_sum, sum_toReal_pmf, mul_one]
    have hstep2 : ∑ x : X, (p x).toReal ^ α⁻¹ ≤ (Fintype.card X : ℝ) ^ ((α - 1) / α) := by
      have hcard_rpow : (∑ _x : X, |(1 : ℝ)| ^ (α / (α - 1))) ^ ((α - 1) / α) =
          (Fintype.card X : ℝ) ^ ((α - 1) / α) := by
        simp [Finset.sum_const]
      have hlp : (∑ x : X, |(p x).toReal ^ α⁻¹| ^ α) ^ α⁻¹ = 1 := by
        have hinner : ∑ x : X, |(p x).toReal ^ α⁻¹| ^ α = 1 := by
          calc
            ∑ x : X, |(p x).toReal ^ α⁻¹| ^ α = ∑ x : X, (p x).toReal := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [abs_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _),
                ← Real.rpow_mul ENNReal.toReal_nonneg, inv_mul_cancel₀ hα₀.ne', Real.rpow_one]
            _ = 1 := sum_toReal_pmf p
        rw [hinner, Real.one_rpow]
      have hinv_q : (α / (α - 1))⁻¹ = (α - 1) / α := by
        field_simp [hα₀.ne', (sub_pos.2 hα₁).ne']
      have hholder' := Real.inner_le_Lp_mul_Lq Finset.univ
        (fun x : X ↦ (p x).toReal ^ α⁻¹) (fun _ : X ↦ (1 : ℝ))
        (show Real.HolderConjugate α (α / (α - 1)) from
          Real.holderConjugate_iff.2 ⟨hα₁, by field_simp [hα₀.ne', (sub_pos.2 hα₁).ne']; ring⟩)
      simp only [mul_one, one_div] at hholder'
      rw [hlp, one_mul, hinv_q, hcard_rpow] at hholder'
      exact hholder'
    exact hstep1.trans hstep2
  have hlog : Real.log (pmfSibsonPartition α p W) ≤ ((α - 1) / α) * Real.log (Fintype.card X) := by
    calc
      Real.log (pmfSibsonPartition α p W) ≤ Real.log ((Fintype.card X : ℝ) ^ ((α - 1) / α)) :=
        Real.log_le_log hpart_pos hpart_le
      _ = ((α - 1) / α) * Real.log (Fintype.card X) := Real.log_rpow hcard_pos _
  have hcoef_nn : 0 ≤ α / (α - 1) := div_nonneg hα₀.le (sub_nonneg.2 hα₁.le)
  calc
    (α / (α - 1)) * Real.log (pmfSibsonPartition α p W)
        ≤ (α / (α - 1)) * (((α - 1) / α) * Real.log (Fintype.card X)) :=
          mul_le_mul_of_nonneg_left hlog hcoef_nn
    _ = Real.log (Fintype.card X) := by
          field_simp [hα₀.ne', (sub_pos.2 hα₁).ne']

/-- Input-alphabet cardinality upper bound on Sibson mutual information:
$I_\alpha^{\mathrm{S}}(P_X, W) \le \log |\mathcal{X}|$ for all $\alpha \ge 0$. -/
theorem pmfSibsonMutualInfo_le_log_card [Fintype X] [Fintype Y] {α : ℝ} (hα : 0 ≤ α) (p : PMF X)
    (W : DiscreteChannel X Y) :
    pmfSibsonMutualInfo α p W ≤ Real.log (Fintype.card X) := by
  have hne : Nonempty X := p.support_nonempty.nonempty
  have hcard_pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · rw [pmfSibsonMutualInfo_zero]
    have hex_x : ∃ x₀ : X, (Fintype.card X : ℝ)⁻¹ ≤ (p x₀).toReal := by
      by_contra! hlt
      have hsum : ∑ x : X, (p x).toReal < ∑ _x : X, (Fintype.card X : ℝ)⁻¹ :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ ↦ hlt x
      rw [sum_toReal_pmf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ hcard_pos.ne'] at hsum
      exact lt_irrefl 1 hsum
    obtain ⟨x₀, hx₀⟩ := hex_x
    have hpx₀_pos : 0 < (p x₀).toReal := (inv_pos.2 hcard_pos).trans_le hx₀
    have hpx₀ : p x₀ ≠ 0 := fun h ↦ by simp [h] at hpx₀_pos
    obtain ⟨y₀, hy₀⟩ := suppFinset_nonempty (W x₀)
    have hW₀ : W x₀ y₀ ≠ 0 := mem_suppFinset_iff_ne_zero.1 hy₀
    have hy₀_out : channelOutputPMF p W y₀ ≠ 0 := by
      rw [channelOutputPMF_apply_fintype]
      intro hsum0
      exact mul_ne_zero hpx₀ hW₀ ((Finset.sum_eq_zero_iff.1 hsum0) x₀ (Finset.mem_univ x₀))
    have hy₀_supp : y₀ ∈ suppFinset (channelOutputPMF p W) := mem_suppFinset_iff_ne_zero.2 hy₀_out
    have hx₀_post : x₀ ∈ suppFinset (posteriorPMF p W y₀) := by
      rw [mem_suppFinset_iff_ne_zero, posteriorPMF_apply_of_ne_zero hy₀_out]
      exact ENNReal.div_ne_zero.2 ⟨mul_ne_zero hpx₀ hW₀, PMF.apply_ne_top _ y₀⟩
    refine (Finset.inf'_le _ hy₀_supp).trans ?_
    rw [pmfRenyiDiv_zero, neg_le]
    rw [← Real.log_inv]
    exact Real.log_le_log (inv_pos.2 hcard_pos)
      (hx₀.trans (Finset.single_le_sum (fun x _ ↦ ENNReal.toReal_nonneg) hx₀_post))
  · by_cases h1 : α = 1
    · subst h1
      rw [pmfSibsonMutualInfo_one_eq_channelMutualInfo_mul_log_two]
      have h := channelMutualInfo_le_logb_card_left p W
      rw [Real.logb] at h
      exact (le_div_iff₀ (Real.log_pos one_lt_two)).1 h
    · rcases lt_or_gt_of_ne h1 with hlt | hgt
      · let _ : MeasurableSpace X := ⊤
        have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
        let _ : MeasurableSpace Y := ⊤
        have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
        have hmono : sibsonMutualInfo (ENNReal.ofReal α) p.toMeasure (Kernel.ofPMF W) ≤
            sibsonMutualInfo (ENNReal.ofReal 2) p.toMeasure (Kernel.ofPMF W) :=
          sibsonMutualInfo_le_sibsonMutualInfo p.toMeasure (Kernel.ofPMF W)
            (ENNReal.ofReal_le_ofReal (by linarith))
        rw [sibsonMutualInfo_toMeasure_eq hα_pos h1,
          sibsonMutualInfo_toMeasure_eq (by norm_num) (by norm_num)] at hmono
        have hle2 : pmfSibsonMutualInfo α p W ≤ pmfSibsonMutualInfo 2 p W :=
          (ENNReal.ofReal_le_ofReal_iff (pmfSibsonMutualInfo_nonneg (by norm_num) p W)).1 hmono
        exact hle2.trans (pmfSibsonMutualInfo_le_log_card_of_one_lt (by norm_num) p W)
      · exact pmfSibsonMutualInfo_le_log_card_of_one_lt hgt p W

/-- The range of `pmfSibsonMutualInfo α · W` is bounded above for every $\alpha \ge 0$. -/
theorem bddAbove_range_pmfSibsonMutualInfo [Fintype X] [Fintype Y] {α : ℝ} (hα : 0 ≤ α)
    (W : DiscreteChannel X Y) :
    BddAbove (Set.range fun p : PMF X ↦ pmfSibsonMutualInfo α p W) :=
  ⟨Real.log (Fintype.card X), by rintro _ ⟨p, rfl⟩; exact pmfSibsonMutualInfo_le_log_card hα p W⟩

/-- Every input distribution satisfies $I_\alpha^{\mathrm{S}}(P_X, W) \le C_\alpha(W)$. -/
theorem pmfSibsonMutualInfo_le_renyiCapacity [Fintype X] [Fintype Y] {α : ℝ} (hα : 0 ≤ α)
    (p : PMF X) (W : DiscreteChannel X Y) :
    pmfSibsonMutualInfo α p W ≤ renyiCapacity α W :=
  le_csSup (bddAbove_range_pmfSibsonMutualInfo hα W) ⟨p, rfl⟩

/-- Non-negativity of Rényi capacity: $0 \le C_\alpha(W)$ for all $\alpha \ge 0$. -/
theorem renyiCapacity_nonneg [Fintype X] [Nonempty X] [Fintype Y] {α : ℝ} (hα : 0 ≤ α)
    (W : DiscreteChannel X Y) :
    0 ≤ renyiCapacity α W :=
  (pmfSibsonMutualInfo_nonneg hα (PMF.uniformFintype X) W).trans
    (pmfSibsonMutualInfo_le_renyiCapacity hα (PMF.uniformFintype X) W)

/-- Cardinality upper bound $C_\alpha(W) \le \log |\mathcal{X}|$ for all $\alpha \ge 0$. -/
theorem renyiCapacity_le_log_card [Fintype X] [Nonempty X] [Fintype Y] {α : ℝ} (hα : 0 ≤ α)
    (W : DiscreteChannel X Y) :
    renyiCapacity α W ≤ Real.log (Fintype.card X) := by
  rw [renyiCapacity_def]
  exact csSup_le ⟨_, ⟨PMF.uniformFintype X, rfl⟩⟩
    (by rintro _ ⟨p, rfl⟩; exact pmfSibsonMutualInfo_le_log_card hα p W)

/-- Every admissible pair `(p, Q)` satisfies
$\tilde{D}_\alpha(Q \| P_X \mid W \otimes P_X) \le C_\alpha(W)$ (Section IV-C, eq. (31)). -/
theorem jointFMeanDiv_le_renyiCapacity [Fintype X] [Fintype Y] {α : ℝ} (hα : 0 ≤ α)
    (p : PMF X) (W : DiscreteChannel X Y) (Q : DiscreteChannel Y X)
    (hsupp : ∀ y ∈ suppFinset (channelOutputPMF p W),
      (posteriorPMF p W y).support ⊆ (Q y).support) :
    jointFMeanDiv α p W Q ≤ renyiCapacity α W :=
  (jointFMeanDiv_le_pmfSibsonMutualInfo hα p W Q hsupp).trans
    (pmfSibsonMutualInfo_le_renyiCapacity hα p W)

/-- **Equation (31) max–max characterization of Rényi capacity (`eq:RenyiCap`, Section IV-C,
lines 492–495)**: for all $\alpha \ge 0$,
$$C_\alpha(P_{Y|X}) = \sup_{P_X} \sup_{P_{\hat{X}|Y}}
  \tilde{D}_\alpha(P_{\hat{X}|Y=y} \| P_X \mid P_{Y|X} \otimes P_X),$$
where the inner supremum ranges over adversary decision channels covering the posterior supports
$\mathrm{supp}(P_{X|Y=y}) \subseteq \mathrm{supp}(P_{\hat{X}|Y=y})$ for all
$y \in \mathrm{supp}(P_Y)$. -/
theorem renyiCapacity_eq_sSup_jointFMeanDiv [Fintype X] [Fintype Y] {α : ℝ} (hα : 0 ≤ α)
    (W : DiscreteChannel X Y) :
    renyiCapacity α W =
      sSup (Set.range fun p : PMF X ↦
        sSup ((fun Q : DiscreteChannel Y X ↦ jointFMeanDiv α p W Q) ''
          {Q : DiscreteChannel Y X |
            ∀ y ∈ suppFinset (channelOutputPMF p W),
              (posteriorPMF p W y).support ⊆ (Q y).support})) := by
  rw [renyiCapacity_def]
  congr 1
  ext r
  simp only [Set.mem_range]
  refine exists_congr fun p ↦ ?_
  have hgreat :
      IsGreatest
        ((fun Q : DiscreteChannel Y X ↦ jointFMeanDiv α p W Q) ''
          {Q : DiscreteChannel Y X |
            ∀ y ∈ suppFinset (channelOutputPMF p W),
              (posteriorPMF p W y).support ⊆ (Q y).support})
        (pmfSibsonMutualInfo α p W) := by
    refine ⟨⟨optDecisionPMF α p W, fun y _ ↦ by rw [support_optDecisionPMF],
      jointFMeanDiv_optDecisionPMF hα p W⟩, ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    exact jointFMeanDiv_le_pmfSibsonMutualInfo hα p W Q hQ
  rw [hgreat.csSup_eq]

private lemma exists_face_max_zero [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    {S : Finset X} (hS : S.Nonempty) :
    ∃ pS : PMF X,
      ∀ p : PMF X, suppFinset p = S → pmfSibsonMutualInfo 0 p W ≤ pmfSibsonMutualInfo 0 pS W := by
  classical
  let ΔS : Set (X → ℝ) :=
    {w : X → ℝ | (∀ x, 0 ≤ w x) ∧ ∑ x : X, w x = 1 ∧ ∀ x ∉ S, w x = 0}
  have hΔS_eq :
      ΔS = (⋂ x : X, {w : X → ℝ | 0 ≤ w x}) ∩ {w : X → ℝ | ∑ x : X, w x = 1} ∩
        (⋂ x : X, {w : X → ℝ | x ∉ S → w x = 0}) := by
    ext w
    simp [ΔS, and_assoc]
  have hΔS_closed : IsClosed ΔS := by
    rw [hΔS_eq]
    refine ((isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x)).inter
      (isClosed_eq (by fun_prop) continuous_const)).inter
      (isClosed_iInter fun x ↦ ?_)
    by_cases hx : x ∈ S
    · have hEq : {w : X → ℝ | x ∉ S → w x = 0} = Set.univ := by
        ext w; simp [hx]
      rw [hEq]
      exact isClosed_univ
    · have hEq : {w : X → ℝ | x ∉ S → w x = 0} = {w : X → ℝ | w x = 0} := by
        ext w; simp [hx]
      rw [hEq]
      exact isClosed_eq (continuous_apply x) continuous_const
  have hΔS_sub : ΔS ⊆ Set.Icc (0 : X → ℝ) 1 := fun w ⟨hw0, hw1, _⟩ ↦
    ⟨hw0, fun x ↦ (Finset.single_le_sum (fun x' _ ↦ hw0 x') (Finset.mem_univ x)).trans_eq hw1⟩
  have hΔS_comp : IsCompact ΔS := isCompact_Icc.of_isClosed_subset hΔS_closed hΔS_sub
  have hΔS_ne : ΔS.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hS
    refine ⟨fun x ↦ if x = x₀ then 1 else 0, fun x ↦ ?_, ?_, fun x hx ↦ ?_⟩
    · by_cases h : x = x₀ <;> simp [h]
    · simp [Finset.sum_ite_eq']
    · exact ite_eq_right_iff.2 fun h ↦ absurd hx₀ (h ▸ hx)
  let Y_S : Finset X → Finset Y := fun T ↦ Finset.univ.filter (fun y : Y ↦ ∃ x ∈ T, W x y ≠ 0)
  have hY_ne : ∀ {T : Finset X}, T.Nonempty → (Y_S T).Nonempty := by
    intro T ⟨x₀, hx₀⟩
    obtain ⟨y₀, hy₀⟩ := suppFinset_nonempty (W x₀)
    exact ⟨y₀, Finset.mem_filter.2 ⟨Finset.mem_univ y₀, x₀, hx₀, mem_suppFinset_iff_ne_zero.1 hy₀⟩⟩
  have hY_S : (Y_S S).Nonempty := hY_ne hS
  let M_fn : Finset X → Y → (X → ℝ) → ℝ := fun T y w ↦
    ∑ x ∈ T.filter (fun x ↦ W x y ≠ 0), w x
  let M_S : (X → ℝ) → ℝ := fun w ↦ (Y_S S).sup' hY_S (fun y ↦ M_fn S y w)
  have hsup_cont : ∀ (t : Finset Y) (ht : t.Nonempty),
      Continuous (fun w : X → ℝ ↦ t.sup' ht (fun y ↦ M_fn S y w)) := by
    intro t ht
    induction ht using Finset.Nonempty.cons_induction with
    | singleton y =>
      simp only [Finset.sup'_singleton]
      dsimp only [M_fn]
      fun_prop
    | cons y t' hy ht' ih =>
      simp_rw [Finset.sup'_cons ht']
      refine Continuous.max ?_ ih
      dsimp only [M_fn]
      fun_prop
  have hM_cont : Continuous M_S := hsup_cont (Y_S S) hY_S
  obtain ⟨wS, hwS_mem, hwS_min⟩ := hΔS_comp.exists_isMinOn hΔS_ne hM_cont.continuousOn
  let pS : PMF X := (isProbDist_iff.2 ⟨hwS_mem.1, hwS_mem.2.1⟩).toPMF
  have hpS_apply (x : X) : (pS x).toReal = wS x :=
    (isProbDist_iff.2 ⟨hwS_mem.1, hwS_mem.2.1⟩).toReal_toPMF_apply x
  let S' := suppFinset pS
  have hS'_sub : S' ⊆ S := by
    intro x hx
    by_contra hxS
    have h0 : wS x = 0 := hwS_mem.2.2 x hxS
    rw [mem_suppFinset_iff, hpS_apply] at hx
    linarith
  have hYS'_sub : Y_S S' ⊆ Y_S S := by
    intro y hy
    rw [Finset.mem_filter] at hy ⊢
    obtain ⟨hyu, x, hx, hW⟩ := hy
    exact ⟨hyu, x, hS'_sub hx, hW⟩
  have hmi_eq : ∀ q : PMF X,
      pmfSibsonMutualInfo 0 q W =
        -Real.log ((Y_S (suppFinset q)).sup' (hY_ne (suppFinset_nonempty q))
          (fun y ↦ M_fn (suppFinset q) y (fun x ↦ (q x).toReal))) := by
    intro q
    have hY_eq : suppFinset (channelOutputPMF q W) = Y_S (suppFinset q) := by
      ext y
      rw [mem_suppFinset_iff_ne_zero, channelOutputPMF_apply_fintype, Finset.mem_filter]
      refine ⟨fun hy ↦ ⟨Finset.mem_univ y, ?_⟩, fun ⟨_, x, hx, hW⟩ hy0 ↦ ?_⟩
      · by_contra! h0
        apply hy
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        by_cases hqx : q x = 0
        · simp [hqx]
        · rw [h0 x (mem_suppFinset_iff_ne_zero.2 hqx), mul_zero]
      · exact mul_ne_zero (mem_suppFinset_iff_ne_zero.1 hx) hW
          ((Finset.sum_eq_zero_iff.1 hy0) x (Finset.mem_univ x))
    have hpost_eq : ∀ y ∈ suppFinset (channelOutputPMF q W),
        suppFinset (posteriorPMF q W y) = (suppFinset q).filter (fun x ↦ W x y ≠ 0) := by
      intro y hy
      have hy_ne : channelOutputPMF q W y ≠ 0 := mem_suppFinset_iff_ne_zero.1 hy
      ext x
      rw [mem_suppFinset_iff_ne_zero, posteriorPMF_apply_of_ne_zero hy_ne, Finset.mem_filter,
        mem_suppFinset_iff_ne_zero, ENNReal.div_ne_zero]
      exact ⟨fun ⟨hm, _⟩ ↦ mul_ne_zero_iff.1 hm,
        fun ⟨hqx, hW⟩ ↦ ⟨mul_ne_zero hqx hW, PMF.apply_ne_top _ y⟩⟩
    have hM_pos : ∀ y ∈ Y_S (suppFinset q),
        0 < M_fn (suppFinset q) y (fun x ↦ (q x).toReal) := by
      intro y hy
      obtain ⟨_, x, hx, hW⟩ := Finset.mem_filter.1 hy
      have hx_filt : x ∈ (suppFinset q).filter (fun x ↦ W x y ≠ 0) :=
        Finset.mem_filter.2 ⟨hx, hW⟩
      exact (mem_suppFinset_iff.1 hx).trans_le
        (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) hx_filt)
    rw [pmfSibsonMutualInfo_zero]
    have hinf_congr :
        (suppFinset (channelOutputPMF q W)).inf' (suppFinset_nonempty _)
          (fun y ↦ pmfRenyiDiv 0 (posteriorPMF q W y) q) =
        (Y_S (suppFinset q)).inf' (hY_ne (suppFinset_nonempty q))
          (fun y ↦ -Real.log (M_fn (suppFinset q) y (fun x ↦ (q x).toReal))) := by
      refine Finset.inf'_congr _ hY_eq fun y hy ↦ ?_
      rw [pmfRenyiDiv_zero, hpost_eq y hy]
    rw [hinf_congr]
    obtain ⟨y₀, hy₀, hy₀_eq⟩ := Finset.exists_mem_eq_sup' (hY_ne (suppFinset_nonempty q))
      (fun y ↦ M_fn (suppFinset q) y (fun x ↦ (q x).toReal))
    refine le_antisymm ?_ ?_
    · exact (Finset.inf'_le _ hy₀).trans_eq (by rw [← hy₀_eq])
    · refine Finset.le_inf' _ _ fun y hy ↦ neg_le_neg ?_
      exact Real.log_le_log (hM_pos y hy)
        (Finset.le_sup' (fun y' ↦ M_fn (suppFinset q) y' (fun x ↦ (q x).toReal)) hy)
  have hY_S' : (Y_S S').Nonempty := hY_ne (suppFinset_nonempty pS)
  have hM_S'_pos :
      0 < (Y_S S').sup' hY_S' (fun y ↦ M_fn S' y (fun x ↦ (pS x).toReal)) := by
    obtain ⟨y₀, hy₀⟩ := hY_S'
    obtain ⟨_, x₀, hx₀, hW₀⟩ := Finset.mem_filter.1 hy₀
    have hx₀_filt : x₀ ∈ S'.filter (fun x ↦ W x y₀ ≠ 0) := Finset.mem_filter.2 ⟨hx₀, hW₀⟩
    have hterm : 0 < M_fn S' y₀ (fun x ↦ (pS x).toReal) :=
      (mem_suppFinset_iff.1 hx₀).trans_le
        (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) hx₀_filt)
    exact hterm.trans_le (Finset.le_sup' (fun y ↦ M_fn S' y (fun x ↦ (pS x).toReal)) hy₀)
  have hM_S'_le :
      (Y_S S').sup' hY_S' (fun y ↦ M_fn S' y (fun x ↦ (pS x).toReal)) ≤ M_S wS := by
    refine Finset.sup'_le _ _ fun y hy ↦ ?_
    have hsum_eq : M_fn S' y (fun x ↦ (pS x).toReal) = M_fn S y wS := by
      dsimp only [M_fn]
      have hsub : S'.filter (fun x ↦ W x y ≠ 0) ⊆ S.filter (fun x ↦ W x y ≠ 0) :=
        fun x hx ↦ let ⟨hxS', hW⟩ := Finset.mem_filter.1 hx; Finset.mem_filter.2 ⟨hS'_sub hxS', hW⟩
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun x _ ↦ hpS_apply x
      · intro x hxS hxS'
        have hW : W x y ≠ 0 := (Finset.mem_filter.1 hxS).2
        have hx_not_S' : x ∉ S' := fun h ↦ hxS' (Finset.mem_filter.2 ⟨h, hW⟩)
        rw [mem_suppFinset_iff, hpS_apply, not_lt] at hx_not_S'
        exact le_antisymm hx_not_S' (hwS_mem.1 x)
    rw [hsum_eq]
    exact Finset.le_sup' (fun y' ↦ M_fn S y' wS) (hYS'_sub hy)
  refine ⟨pS, fun p hp ↦ ?_⟩
  have hp_mem : (fun x ↦ (p x).toReal) ∈ ΔS := by
    refine ⟨fun _ ↦ ENNReal.toReal_nonneg, sum_toReal_pmf p, fun x hx ↦ ?_⟩
    rw [← hp, mem_suppFinset_iff, not_lt] at hx
    exact le_antisymm hx ENNReal.toReal_nonneg
  have hmin : M_S wS ≤ M_S (fun x ↦ (p x).toReal) := hwS_min hp_mem
  have hle :
      (Y_S S').sup' hY_S' (fun y ↦ M_fn S' y (fun x ↦ (pS x).toReal)) ≤
        M_S (fun x ↦ (p x).toReal) :=
    hM_S'_le.trans hmin
  have hlog :
      -Real.log (M_S (fun x ↦ (p x).toReal)) ≤
        -Real.log ((Y_S S').sup' hY_S' (fun y ↦ M_fn S' y (fun x ↦ (pS x).toReal))) :=
    neg_le_neg (Real.log_le_log hM_S'_pos hle)
  have hp_mi : pmfSibsonMutualInfo 0 p W = -Real.log (M_S (fun x ↦ (p x).toReal)) := by
    rw [hmi_eq p]
    congr 2
    refine Finset.sup'_congr _ ?_ fun y _ ↦ ?_
    · dsimp only [Y_S]; rw [hp]
    · dsimp only [M_fn]; rw [hp]
  have hpS_mi :
      pmfSibsonMutualInfo 0 pS W =
        -Real.log ((Y_S S').sup' hY_S' (fun y ↦ M_fn S' y (fun x ↦ (pS x).toReal))) :=
    hmi_eq pS
  rw [hp_mi, hpS_mi]
  exact hlog

private lemma exists_pmfSibsonMutualInfo_zero_eq_renyiCapacity [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    ∃ pStar : PMF X, pmfSibsonMutualInfo 0 pStar W = renyiCapacity 0 W := by
  classical
  let ℱ : Finset (Finset X) := Finset.univ.filter Finset.Nonempty
  have hℱ_ne : ℱ.Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.univ_nonempty⟩⟩
  let pOfFace : Finset X → PMF X := fun S ↦
    if hS : S.Nonempty then (exists_face_max_zero W hS).choose else PMF.uniformFintype X
  obtain ⟨SStar, _, hSStar_max⟩ :=
    Finset.exists_mem_eq_sup' hℱ_ne (fun S ↦ pmfSibsonMutualInfo 0 (pOfFace S) W)
  let pStar : PMF X := pOfFace SStar
  refine ⟨pStar, le_antisymm (pmfSibsonMutualInfo_le_renyiCapacity le_rfl pStar W) ?_⟩
  rw [renyiCapacity_def]
  refine csSup_le ⟨_, ⟨pStar, rfl⟩⟩ ?_
  rintro _ ⟨p, rfl⟩
  dsimp only
  have hp_ne : (suppFinset p).Nonempty := suppFinset_nonempty p
  have hmem : suppFinset p ∈ ℱ := Finset.mem_filter.2 ⟨Finset.mem_univ _, hp_ne⟩
  have h1 : pmfSibsonMutualInfo 0 p W ≤ pmfSibsonMutualInfo 0 (pOfFace (suppFinset p)) W := by
    dsimp only [pOfFace]
    split_ifs
    exact (exists_face_max_zero W hp_ne).choose_spec p rfl
  have h2 : pmfSibsonMutualInfo 0 (pOfFace (suppFinset p)) W ≤ pmfSibsonMutualInfo 0 pStar W := by
    have hle := Finset.le_sup' (fun S ↦ pmfSibsonMutualInfo 0 (pOfFace S) W) hmem
    change _ ≤ ℱ.sup' hℱ_ne (fun S ↦ pmfSibsonMutualInfo 0 (pOfFace S) W) at hle
    rwa [hSStar_max] at hle
  exact h1.trans h2

/-- **Attainment of Rényi capacity on the compact probability simplex**: for every $\alpha \ge 0$
and every discrete channel `W : DiscreteChannel X Y` on a nonempty finite input alphabet `X`,
there exists a capacity-achieving input distribution `p* : PMF X` with
$I_\alpha^{\mathrm{S}}(p^*, W) = C_\alpha(W)$. -/
theorem exists_pmfSibsonMutualInfo_eq_renyiCapacity [Fintype X] [Nonempty X] [Fintype Y]
    {α : ℝ} (hα : 0 ≤ α) (W : DiscreteChannel X Y) :
    ∃ pStar : PMF X, pmfSibsonMutualInfo α pStar W = renyiCapacity α W := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · exact exists_pmfSibsonMutualInfo_zero_eq_renyiCapacity W
  · by_cases h1 : α = 1
    · subst h1
      obtain ⟨pStar, hpStar⟩ := optimalInputSet_nonempty W
      refine ⟨pStar, le_antisymm (pmfSibsonMutualInfo_le_renyiCapacity zero_le_one pStar W) ?_⟩
      rw [renyiCapacity_def]
      refine csSup_le ⟨_, ⟨pStar, rfl⟩⟩ ?_
      rintro _ ⟨p, rfl⟩
      dsimp only
      rw [pmfSibsonMutualInfo_one_eq_channelMutualInfo_mul_log_two,
        pmfSibsonMutualInfo_one_eq_channelMutualInfo_mul_log_two]
      have hle : channelMutualInfo p W ≤ channelMutualInfo pStar W := by
        rw [mem_optimalInputSet_iff.1 hpStar]
        exact channelMutualInfo_le_infoCapacity p W
      exact mul_le_mul_of_nonneg_right hle (Real.log_pos one_lt_two).le
    · let Δ : Set (X → ℝ) := {w : X → ℝ | (∀ x, 0 ≤ w x) ∧ ∑ x : X, w x = 1}
      have hΔ_eq :
          Δ = (⋂ x : X, {w : X → ℝ | 0 ≤ w x}) ∩ {w : X → ℝ | ∑ x : X, w x = 1} := by
        ext w; simp [Δ]
      have hΔ_closed : IsClosed Δ := by
        rw [hΔ_eq]
        exact (isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x)).inter
          (isClosed_eq (by fun_prop) continuous_const)
      have hΔ_sub : Δ ⊆ Set.Icc (0 : X → ℝ) 1 := fun w ⟨hw0, hw1⟩ ↦
        ⟨hw0, fun x ↦ (Finset.single_le_sum (fun x' _ ↦ hw0 x') (Finset.mem_univ x)).trans_eq hw1⟩
      have hΔ_comp : IsCompact Δ := isCompact_Icc.of_isClosed_subset hΔ_closed hΔ_sub
      have hΔ_ne : Δ.Nonempty :=
        ⟨fun x ↦ (PMF.uniformFintype X x).toReal, fun _ ↦ ENNReal.toReal_nonneg,
          sum_toReal_pmf (PMF.uniformFintype X)⟩
      let F : (X → ℝ) → ℝ := fun w ↦ ∑ y : Y, (∑ x : X, w x * (W x y).toReal ^ α) ^ α⁻¹
      have hF_cont : Continuous F := by
        have hinv : 0 ≤ α⁻¹ := inv_nonneg.2 hα_pos.le
        dsimp only [F]
        fun_prop (disch := exact hinv)
      have hF_pos : ∀ w ∈ Δ, 0 < F w := fun w ⟨hw0, hw1⟩ ↦ by
        have hex : ∃ x₀ : X, 0 < w x₀ := (isProbDist_iff.2 ⟨hw0, hw1⟩).exists_pos
        obtain ⟨x₀, hx₀⟩ := hex
        obtain ⟨y₀, hy₀⟩ := suppFinset_nonempty (W x₀)
        have hterm : 0 < (∑ x : X, w x * (W x y₀).toReal ^ α) ^ α⁻¹ := by
          refine Real.rpow_pos_of_pos ?_ _
          refine (mul_pos hx₀ (Real.rpow_pos_of_pos (mem_suppFinset_iff.1 hy₀) α)).trans_le ?_
          exact Finset.single_le_sum (f := fun x : X ↦ w x * (W x y₀).toReal ^ α)
            (fun x _ ↦ mul_nonneg (hw0 x) (Real.rpow_nonneg ENNReal.toReal_nonneg α))
            (Finset.mem_univ x₀)
        exact hterm.trans_le (Finset.single_le_sum
          (f := fun y : Y ↦ (∑ x : X, w x * (W x y).toReal ^ α) ^ α⁻¹)
          (fun y _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun x _ ↦
            mul_nonneg (hw0 x) (Real.rpow_nonneg ENNReal.toReal_nonneg α)) _)
          (Finset.mem_univ y₀))
      let Φ : (X → ℝ) → ℝ := fun w ↦ (α / (α - 1)) * Real.log (F w)
      have hΦ_cont : ContinuousOn Φ Δ :=
        continuousOn_const.mul
          (ContinuousOn.log hF_cont.continuousOn fun w hw ↦ (hF_pos w hw).ne')
      have hΦ_pmf : ∀ p : PMF X, Φ (fun x ↦ (p x).toReal) = pmfSibsonMutualInfo α p W := fun p ↦ by
        simp [Φ, F, pmfSibsonMutualInfo_of_ne hα_pos.ne' h1, pmfSibsonPartition_def]
      obtain ⟨wStar, hwStar_mem, hwStar_max⟩ := hΔ_comp.exists_isMaxOn hΔ_ne hΦ_cont
      let pStar : PMF X := (isProbDist_iff.2 hwStar_mem).toPMF
      have hpStar_toReal : (fun x ↦ (pStar x).toReal) = wStar :=
        funext fun x ↦ (isProbDist_iff.2 hwStar_mem).toReal_toPMF_apply x
      have hgreat : IsGreatest (Set.range fun p : PMF X ↦ pmfSibsonMutualInfo α p W)
          (pmfSibsonMutualInfo α pStar W) := by
        refine ⟨⟨pStar, rfl⟩, ?_⟩
        rintro _ ⟨p, rfl⟩
        dsimp only
        rw [← hΦ_pmf p, ← hΦ_pmf pStar, hpStar_toReal]
        exact hwStar_max ⟨fun _ ↦ ENNReal.toReal_nonneg, sum_toReal_pmf p⟩
      exact ⟨pStar, by rw [renyiCapacity_def, hgreat.csSup_eq]⟩

/-- **Parallel max–min variational representation for Sibson mutual information** (Section IV-C,
lines 496–497): for $\alpha \in [0, \infty)$,
$I_\alpha^{\mathrm{S}}(P_X, P_{Y|X}) = \inf_{Q_Y} D_\alpha(P_X \otimes P_{Y|X} \| P_X \times Q_Y)$.
-/
theorem ofReal_pmfSibsonMutualInfo_eq_sInf_renyiDiv [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {α : ℝ} (hα : 0 ≤ α) (p : PMF X) (W : DiscreteChannel X Y) :
    ENNReal.ofReal (pmfSibsonMutualInfo α p W) =
      sInf ((fun Q : Measure Y ↦
        renyiDiv (ENNReal.ofReal α) (p.toMeasure ⊗ₘ Kernel.ofPMF W) (p.toMeasure.prod Q)) ''
        {Q : Measure Y | IsProbabilityMeasure Q}) := by
  rw [← sibsonMutualInfo_toMeasure_eq_of_nonneg hα, sibsonMutualInfo_def]

/-- **Parallel max–min representation of Rényi capacity** (Section IV-C, lines 496–497):
for $\alpha \in [0, \infty)$,
$$C_\alpha(P_{Y|X}) = \sup_{P_X} \inf_{Q_Y} D_\alpha(P_X \otimes P_{Y|X} \| P_X \times Q_Y).$$ -/
theorem ofReal_renyiCapacity_eq_iSup_sInf_renyiDiv [Fintype X] [Nonempty X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {α : ℝ} (hα : 0 ≤ α) (W : DiscreteChannel X Y) :
    ENNReal.ofReal (renyiCapacity α W) =
      ⨆ p : PMF X, sInf ((fun Q : Measure Y ↦
        renyiDiv (ENNReal.ofReal α) (p.toMeasure ⊗ₘ Kernel.ofPMF W) (p.toMeasure.prod Q)) ''
        {Q : Measure Y | IsProbabilityMeasure Q}) := by
  obtain ⟨pStar, hpStar⟩ := exists_pmfSibsonMutualInfo_eq_renyiCapacity hα W
  apply le_antisymm
  · rw [← hpStar, ofReal_pmfSibsonMutualInfo_eq_sInf_renyiDiv hα]
    exact le_iSup (fun p : PMF X ↦ sInf ((fun Q : Measure Y ↦
      renyiDiv (ENNReal.ofReal α) (p.toMeasure ⊗ₘ Kernel.ofPMF W) (p.toMeasure.prod Q)) ''
      {Q : Measure Y | IsProbabilityMeasure Q})) pStar
  · refine iSup_le fun p ↦ ?_
    rw [← ofReal_pmfSibsonMutualInfo_eq_sInf_renyiDiv hα]
    exact ENNReal.ofReal_le_ofReal (pmfSibsonMutualInfo_le_renyiCapacity hα p W)

end Papers.arxiv_2510_06622
