module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armando W. Gutiérrez, Olavi Nevanlinna,
   "Metric functionals and weak convergence", arXiv:2506.04154 (v1),
   https://arxiv.org/abs/2506.04154, DOI: https://doi.org/10.4171/zaa/1828. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Horofunction.Normed
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2506_04154.DWeakConvergence

import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Metric Functionals and $d$-Weak Limits on the Closed Unit Ball of $\ell_2$

Formalization of Example 3.16 on the closed unit ball $B_{\ell_2}$ of the real Hilbert sequence
space $\ell_2$: explicit parametrization of all metric functionals on $B_{\ell_2}$, asymptotic
limits along scaled standard basis vectors $\theta e_n$, exact characterization of the $d$-weak
limit set $\Lambda_d(\theta e_n)$, failure of norm convergence, and the $\theta = 1 / 2$
specialization from Armando W. Gutiérrez and Olavi Nevanlinna,
*Metric functionals and weak convergence*
(`dWeakConvergence.tex`, `arXiv:2506.04154v1`).

## Main declarations

Inside `namespace Papers.arxiv_2506_04154`:
- `mem_closure_range_metricInternalMap_closedBall_lpTwo_iff`: explicit $(z, c)$ parametrization of
  every metric functional on `Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1`.
- `smul_single_mem_closedBall_lpTwo`, `half_single_mem_closedBall_lpTwo`: membership of
  $\theta e_n$ and $2^{-1} e_n$ in the closed unit ball of $\ell_2$.
- `exists_tendsto_and_bounds_closedBall_lpTwo_half_single`: every metric functional $h$ on
  $B_{\ell_2}$ has a limit along $2^{-1} e_n$ lying in $[\sqrt{5}/2 - 1, 1/2]$.
- `mem_dWeakLimits_closedBall_lpTwo_smul_single_iff`: for $0 < \theta \le 1$,
  $u \in \Lambda_d(\theta e_n) \iff \|u\|^2 + 2\|u\| \le \theta^2$.
- `not_tendsto_norm_of_mem_dWeakLimits_closedBall_lpTwo_smul_single`: for $0 < \theta \le 1$ and
  $u \in \Lambda_d(\theta e_n)$, $\|\theta e_n\| \not\to \|u\|$.
- `mem_dWeakLimits_closedBall_lpTwo_half_single_iff`:
  $u \in \Lambda_d(2^{-1} e_n) \iff \|u\| \le \sqrt{5}/2 - 1$.

## Source correspondence

In `dWeakConvergence.tex` (`arXiv:2506.04154v1`):
- Example 3.16 (lines 847--863):
  - Explicit metric functional formula on $B_{\ell_2}$ (lines 848--854):
    `mem_closure_range_metricInternalMap_closedBall_lpTwo_iff`.
  - Limit bounds $\sqrt{5}/2 - 1 \le \lim_{n\to\infty} \mathbf{h}(e_n/2) \le 1/2$ (lines 854--857):
    `exists_tendsto_and_bounds_closedBall_lpTwo_half_single`.
  - General $\Lambda_d(\theta e_n)$ characterization and norm non-convergence (lines 858--862):
    `mem_dWeakLimits_closedBall_lpTwo_smul_single_iff`,
    `not_tendsto_norm_of_mem_dWeakLimits_closedBall_lpTwo_smul_single`.
  - Specialization $\Lambda_d(2^{-1} e_n) = (\sqrt{5}/2 - 1) X$ (line 858):
    `mem_dWeakLimits_closedBall_lpTwo_half_single_iff`.

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2506_04154

section HilbertBallExamples

/-! ### Real algebraic helpers -/

private lemma le_one_of_sq_eq_sub_sq {a c t : ℝ} (ha : 0 ≤ a) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hsq : a ^ 2 = c ^ 2 - t ^ 2) : a ≤ 1 := by
  have ha2 : a ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg t]
  nlinarith

private lemma sub_sq_nonneg_of_le {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) : 0 ≤ c ^ 2 - a ^ 2 := by
  nlinarith

private lemma half_sqrt_five_lower_bound {c : ℝ} (hc1 : c ≤ 1) :
    Real.sqrt 5 / 2 - 1 ≤ Real.sqrt ((1 / 2 : ℝ) ^ 2 + c ^ 2) - c := by
  have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by positivity)
  have hs5_ge : 2 ≤ Real.sqrt 5 := by
    have h4 : (2 : ℝ) ^ 2 ≤ 5 := by norm_num
    simpa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2)] using Real.sqrt_le_sqrt h4
  have hdiff : (Real.sqrt 5 / 2 - 1 + c) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 + c ^ 2 := by
    have hid : ((1 / 2 : ℝ) ^ 2 + c ^ 2) - (Real.sqrt 5 / 2 - 1 + c) ^ 2 =
        (Real.sqrt 5 - 2) * (1 - c) := by
      linear_combination -(1 / 4 : ℝ) * hsq5
    have hnn : 0 ≤ (Real.sqrt 5 - 2) * (1 - c) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hle_sqrt : Real.sqrt 5 / 2 - 1 + c ≤ Real.sqrt ((1 / 2 : ℝ) ^ 2 + c ^ 2) := by
    by_cases hpos : 0 ≤ Real.sqrt 5 / 2 - 1 + c
    · rw [← Real.sqrt_sq hpos]
      exact Real.sqrt_le_sqrt hdiff
    · linarith [Real.sqrt_nonneg ((1 / 2 : ℝ) ^ 2 + c ^ 2)]
  linarith

private lemma half_sqrt_upper_bound {c : ℝ} (hc0 : 0 ≤ c) :
    Real.sqrt ((1 / 2 : ℝ) ^ 2 + c ^ 2) - c ≤ 1 / 2 := by
  have hsq : (1 / 2 : ℝ) ^ 2 + c ^ 2 ≤ (1 / 2 + c) ^ 2 := by nlinarith
  have hle_sqrt : Real.sqrt ((1 / 2 : ℝ) ^ 2 + c ^ 2) ≤ 1 / 2 + c := by
    simpa only [Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 1 / 2 + c)] using Real.sqrt_le_sqrt hsq
  linarith

private lemma quad_le_iff_le_sqrt_five_half {a : ℝ} (ha : 0 ≤ a) :
    a ^ 2 + 2 * a ≤ (1 / 2 : ℝ) ^ 2 ↔ a ≤ Real.sqrt 5 / 2 - 1 := by
  have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by positivity)
  have hs5_pos : 0 ≤ Real.sqrt 5 / 2 := by positivity
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsq : (a + 1) ^ 2 ≤ (Real.sqrt 5 / 2) ^ 2 := by nlinarith
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by linarith), Real.sqrt_sq hs5_pos] at hsqrt
    linarith
  · nlinarith

/-! ### Metric functionals and $d$-weak limits on $B_{\ell_2}$ -/

private lemma norm_single_lpTwo (n : ℕ) :
    ‖(lp.single 2 n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)‖ = 1 := by
  simp [lp.norm_single (E := fun _ : ℕ ↦ ℝ) (p := 2) zero_lt_two n (1 : ℝ)]

/-- For $0 \le \theta \le 1$ and $n \in \mathbb{N}$, $\theta e_n$ belongs to the closed unit ball
of $\ell_2$. -/
theorem smul_single_mem_closedBall_lpTwo {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (n : ℕ) :
    θ • lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ) ∈
      Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 := by
  rw [mem_closedBall_zero_iff, norm_smul, norm_single_lpTwo, Real.norm_of_nonneg hθ₀, mul_one]
  exact hθ₁

/-- For every $n \in \mathbb{N}$, $2^{-1} e_n$ belongs to the closed unit ball of $\ell_2$. -/
theorem half_single_mem_closedBall_lpTwo (n : ℕ) :
    (1 / 2 : ℝ) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ) ∈
      Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 :=
  smul_single_mem_closedBall_lpTwo (by positivity) (by norm_num) n

private lemma tendsto_inner_lpTwo_of_coord_of_norm_le_one
    {u : ℕ → lp (fun _ : ℕ ↦ ℝ) 2} {z x : lp (fun _ : ℕ ↦ ℝ) 2}
    (hu_norm : ∀ n, ‖u n‖ ≤ 1) (hz_norm : ‖z‖ ≤ 1)
    (hcoord : ∀ k : ℕ, Tendsto (fun n ↦ u n k) atTop (𝓝 (z k))) :
    Tendsto (fun n ↦ ⟪x, u n⟫) atTop (𝓝 ⟪x, z⟫) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let tail (N : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 := x - ∑ k ∈ Finset.range N, lp.single 2 k (x k)
  have hhasSum := (lp.hasSum_single (p := 2) (by simp) x).tendsto_sum_nat
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hhasSum (ε / 4) (by linarith)
  have htail_norm : ‖tail N‖ < ε / 4 := by
    have hN' := hN N le_rfl
    rwa [dist_comm, dist_eq_norm] at hN'
  have hinner_trunc (y : lp (fun _ : ℕ ↦ ℝ) 2) :
      ⟪∑ k ∈ Finset.range N, lp.single 2 k (x k), y⟫ = ∑ k ∈ Finset.range N, x k * y k := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [lp.inner_single_left]
    simp [mul_comm]
  have herr (y : lp (fun _ : ℕ ↦ ℝ) 2) (hy : ‖y‖ ≤ 1) :
      |⟪x, y⟫ - ∑ k ∈ Finset.range N, x k * y k| ≤ ‖tail N‖ := by
    have hsplit : ⟪x, y⟫ - ∑ k ∈ Finset.range N, x k * y k = ⟪tail N, y⟫ := by
      rw [← hinner_trunc y, ← inner_sub_left]
    rw [hsplit]
    calc |⟪tail N, y⟫| ≤ ‖tail N‖ * ‖y‖ := abs_real_inner_le_norm (tail N) y
      _ ≤ ‖tail N‖ * 1 := mul_le_mul_of_nonneg_left hy (norm_nonneg _)
      _ = ‖tail N‖ := mul_one _
  have hfin_lim :
      Tendsto (fun n ↦ ∑ k ∈ Finset.range N, x k * u n k) atTop
        (𝓝 (∑ k ∈ Finset.range N, x k * z k)) :=
    tendsto_finsetSum _ fun k _ ↦ tendsto_const_nhds.mul (hcoord k)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hfin_lim (ε / 2) (by linarith)
  refine ⟨M, fun n hn ↦ ?_⟩
  have hfin_n : |(∑ k ∈ Finset.range N, x k * u n k) - ∑ k ∈ Finset.range N, x k * z k| < ε / 2 :=
    by simpa [Real.dist_eq] using hM n hn
  have herr_u := herr (u n) (hu_norm n)
  have herr_z := herr z hz_norm
  rw [Real.dist_eq]
  calc |⟪x, u n⟫ - ⟪x, z⟫|
      = |(⟪x, u n⟫ - ∑ k ∈ Finset.range N, x k * u n k) -
          (⟪x, z⟫ - ∑ k ∈ Finset.range N, x k * z k) +
          ((∑ k ∈ Finset.range N, x k * u n k) - ∑ k ∈ Finset.range N, x k * z k)| := by ring_nf
    _ ≤ |⟪x, u n⟫ - ∑ k ∈ Finset.range N, x k * u n k| +
          |⟪x, z⟫ - ∑ k ∈ Finset.range N, x k * z k| +
          |(∑ k ∈ Finset.range N, x k * u n k) - ∑ k ∈ Finset.range N, x k * z k| := by
        linarith [abs_add_le
          ((⟪x, u n⟫ - ∑ k ∈ Finset.range N, x k * u n k) -
            (⟪x, z⟫ - ∑ k ∈ Finset.range N, x k * z k))
          ((∑ k ∈ Finset.range N, x k * u n k) - ∑ k ∈ Finset.range N, x k * z k),
          abs_sub (⟪x, u n⟫ - ∑ k ∈ Finset.range N, x k * u n k)
            (⟪x, z⟫ - ∑ k ∈ Finset.range N, x k * z k)]
    _ < ε / 4 + ε / 4 + ε / 2 := by linarith
    _ = ε := by ring

/-- Explicit parametrization of all metric functionals on the closed unit ball $B_{\ell_2}$ of
$\ell_2$: $h \in \overline{(B_{\ell_2})^\vee}$ if and only if there exist $z \in \ell_2$ and
$c \in \mathbb{R}$ with $\|z\| \le c \le 1$ such that
$h(x) = \sqrt{\|x\|^2 - 2\langle x, z\rangle + c^2} - c$ for all $x \in B_{\ell_2}$. -/
theorem mem_closure_range_metricInternalMap_closedBall_lpTwo_iff
    (h : Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 → ℝ) :
    h ∈ closure (Set.range (Metric.metricInternalMap
        (0 : Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1))) ↔
      ∃ (z : lp (fun _ : ℕ ↦ ℝ) 2) (c : ℝ), ‖z‖ ≤ c ∧ c ≤ 1 ∧
        ∀ x : Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1,
          h x = Real.sqrt (‖x.1‖ ^ 2 - 2 * @inner ℝ _ _ x.1 z + c ^ 2) - c := by
  let B := Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1
  let b0 : B := 0
  have hb0 : b0.1 = 0 := rfl
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  refine ⟨fun hh ↦ ?_, fun ⟨z, c, hzc, hc1, hform⟩ ↦ ?_⟩
  · have hsep_lp : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
      lp.separableSpace (by simp)
    have hmet : TopologicalSpace.MetrizableSpace (Metric.MetricCompactification b0) :=
      Metric.metrizableSpace_metricCompactification b0
    let emb : B → Metric.MetricCompactification b0 :=
      fun w ↦ ⟨Metric.metricInternalMap b0 w, subset_closure ⟨w, rfl⟩⟩
    have hmem_cl : (⟨h, hh⟩ : Metric.MetricCompactification b0) ∈ closure (Set.range emb) := by
      rw [_root_.mem_closure_iff]
      intro U hU hmemU
      rcases isOpen_induced_iff.mp hU with ⟨V, hV, rfl⟩
      rcases _root_.mem_closure_iff.mp hh V hV hmemU with ⟨_, hVmem, w, rfl⟩
      exact ⟨emb w, hVmem, w, rfl⟩
    obtain ⟨s, hs_mem, hs_lim⟩ := mem_closure_iff_seq_limit.mp hmem_cl
    choose w hw using hs_mem
    have hpt (x : B) : Tendsto (fun n ↦ Metric.metricInternalMap b0 (w n) x) atTop (𝓝 (h x)) := by
      have hsub := ((continuous_apply x).comp continuous_subtype_val).continuousAt.tendsto.comp
        hs_lim
      exact hsub.congr fun n ↦ (congrFun (congrArg Subtype.val (hw n)) x).symm
    have hw_mem_Icc (n : ℕ) : ‖(w n).1‖ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨norm_nonneg _, mem_closedBall_zero_iff.mp (w n).2⟩
    obtain ⟨c, hc_mem, φ₁, hφ₁, hc_lim⟩ := isCompact_Icc.tendsto_subseq hw_mem_Icc
    let uIcc : ℕ → (ℕ → Set.Icc (-1 : ℝ) 1) := fun n k ↦
      ⟨(w (φ₁ n)).1 k, abs_le.mp <| by
        have hk : |(w (φ₁ n)).1 k| ≤ ‖(w (φ₁ n)).1‖ := by
          simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm (by simp) (w (φ₁ n)).1 k
        exact hk.trans (mem_closedBall_zero_iff.mp (w (φ₁ n)).2)⟩
    obtain ⟨vIcc, φ₂, hφ₂, hv_lim⟩ := SeqCompactSpace.tendsto_subseq uIcc
    let u : ℕ → B := fun n ↦ w (φ₁ (φ₂ n))
    let v : ℕ → ℝ := fun k ↦ (vIcc k).1
    have hu_norm_lim : Tendsto (fun n ↦ ‖(u n).1‖) atTop (𝓝 c) :=
      hc_lim.comp hφ₂.tendsto_atTop
    have hcoord (k : ℕ) : Tendsto (fun n ↦ (u n).1 k) atTop (𝓝 (v k)) :=
      continuous_subtype_val.continuousAt.tendsto.comp
        ((continuous_apply k).continuousAt.tendsto.comp hv_lim)
    have hsum_le (F : Finset ℕ) : ∑ k ∈ F, |v k| ^ (2 : ℝ) ≤ c ^ (2 : ℝ) := by
      have hlhs : Tendsto (fun n ↦ ∑ k ∈ F, |(u n).1 k| ^ (2 : ℝ)) atTop
          (𝓝 (∑ k ∈ F, |v k| ^ (2 : ℝ))) :=
        tendsto_finsetSum F fun k _ ↦
          (Real.continuousAt_rpow_const _ 2 (Or.inr zero_le_two)).tendsto.comp (hcoord k).abs
      have hrhs : Tendsto (fun n ↦ ‖(u n).1‖ ^ (2 : ℝ)) atTop (𝓝 (c ^ (2 : ℝ))) :=
        (Real.continuousAt_rpow_const _ 2 (Or.inr zero_le_two)).tendsto.comp hu_norm_lim
      refine le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall fun n ↦ ?_)
      simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs] using
        lp.sum_rpow_le_norm_rpow hp2 (u n).1 F
    have hv_sum : Summable (fun k : ℕ ↦ |v k| ^ (2 : ℝ)) :=
      summable_of_sum_le (fun k ↦ Real.rpow_nonneg (abs_nonneg _) _) hsum_le
    have hv_mem : Memℓp v 2 :=
      memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs] using hv_sum)
    let z : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨v, hv_mem⟩
    have hzc : ‖z‖ ≤ c := by
      refine lp.norm_le_of_forall_sum_le hp2 hc_mem.1 fun F ↦ ?_
      simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs] using hsum_le F
    refine ⟨z, c, hzc, hc_mem.2, fun x ↦ ?_⟩
    have hinner_lim : Tendsto (fun n ↦ ⟪x.1, (u n).1⟫) atTop (𝓝 ⟪x.1, z⟫) :=
      tendsto_inner_lpTwo_of_coord_of_norm_le_one
        (fun n ↦ mem_closedBall_zero_iff.mp (u n).2) (hzc.trans hc_mem.2) hcoord
    have hsq_lim : Tendsto (fun n ↦ ‖x.1‖ ^ 2 - 2 * ⟪x.1, (u n).1⟫ + ‖(u n).1‖ ^ 2) atTop
        (𝓝 (‖x.1‖ ^ 2 - 2 * ⟪x.1, z⟫ + c ^ 2)) :=
      ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hinner_lim)).add (hu_norm_lim.pow 2))
    have hmap_lim : Tendsto (fun n ↦ Metric.metricInternalMap b0 (u n) x) atTop
        (𝓝 (Real.sqrt (‖x.1‖ ^ 2 - 2 * ⟪x.1, z⟫ + c ^ 2) - c)) := by
      refine ((Real.continuous_sqrt.continuousAt.tendsto.comp hsq_lim).sub hu_norm_lim).congr
        fun n ↦ ?_
      dsimp only [Function.comp_apply]
      have hsq : ‖x.1 - (u n).1‖ ^ 2 = ‖x.1‖ ^ 2 - 2 * ⟪x.1, (u n).1⟫ + ‖(u n).1‖ ^ 2 :=
        norm_sub_sq_real x.1 (u n).1
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      simp only [Metric.metricInternalMap_apply, Subtype.dist_eq, dist_eq_norm, hb0, zero_sub,
        norm_neg]
    have hu_pt : Tendsto (fun n ↦ Metric.metricInternalMap b0 (u n) x) atTop (𝓝 (h x)) :=
      (hpt x).comp (hφ₁.comp hφ₂).tendsto_atTop
    exact tendsto_nhds_unique hu_pt hmap_lim
  · have hc0 : 0 ≤ c := (norm_nonneg z).trans hzc
    have hcz_nonneg : 0 ≤ c ^ 2 - ‖z‖ ^ 2 := sub_sq_nonneg_of_le (norm_nonneg z) hzc
    let r : ℝ := Real.sqrt (c ^ 2 - ‖z‖ ^ 2)
    have hr_sq : r ^ 2 = c ^ 2 - ‖z‖ ^ 2 := Real.sq_sqrt hcz_nonneg
    let wk (k : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
      z - (z k - r) • lp.single 2 k (1 : ℝ)
    have hwk_sq (k : ℕ) : ‖wk k‖ ^ 2 = c ^ 2 - |z k| ^ 2 := by
      have hid := norm_sub_smul_single_rpow hp2 z k (z k - r)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hid
      have hsub : z k - (z k - r) = r := by ring
      rw [hsub, sq_abs r, hr_sq] at hid
      change ‖wk k‖ ^ 2 = _
      linarith
    have hwk_mem (k : ℕ) : wk k ∈ B := by
      rw [mem_closedBall_zero_iff]
      exact le_one_of_sq_eq_sub_sq (norm_nonneg (wk k)) hc0 hc1 (hwk_sq k)
    let wb (k : ℕ) : B := ⟨wk k, hwk_mem k⟩
    refine mem_closure_range_metricInternalMap_of_tendsto (l := atTop) (w := wb) fun x ↦ ?_
    rw [hform x]
    have hz_decay := tendsto_lp_apply_zero hp2 z
    have hx_decay := tendsto_lp_apply_zero hp2 x.1
    have hwk_norm_lim : Tendsto (fun k ↦ ‖wk k‖) atTop (𝓝 c) := by
      have hsq_lim : Tendsto (fun k ↦ c ^ 2 - |z k| ^ 2) atTop (𝓝 (c ^ 2)) := by
        simpa only [abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
          using tendsto_const_nhds.sub (hz_decay.abs.pow 2)
      have hsqrt_lim := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_lim
      rw [Real.sqrt_sq hc0] at hsqrt_lim
      refine hsqrt_lim.congr fun k ↦ ?_
      dsimp only [Function.comp_apply]
      rw [← hwk_sq k, Real.sqrt_sq (norm_nonneg _)]
    have hinner_lim : Tendsto (fun k ↦ ⟪x.1, wk k⟫) atTop (𝓝 ⟪x.1, z⟫) := by
      have hpert : Tendsto (fun k ↦ ⟪x.1, z⟫ - (z k - r) * x.1 k) atTop (𝓝 ⟪x.1, z⟫) := by
        have hzero : Tendsto (fun k ↦ (z k - r) * x.1 k) atTop (𝓝 0) := by
          simpa only [mul_zero] using (hz_decay.sub tendsto_const_nhds).mul hx_decay
        simpa only [sub_zero] using tendsto_const_nhds.sub hzero
      refine hpert.congr fun k ↦ ?_
      simp only [wk, inner_sub_right, inner_smul_right, lp.inner_single_right]
      simp [mul_comm]
    have hsq_lim : Tendsto (fun k ↦ ‖x.1‖ ^ 2 - 2 * ⟪x.1, wk k⟫ + ‖wk k‖ ^ 2) atTop
        (𝓝 (‖x.1‖ ^ 2 - 2 * ⟪x.1, z⟫ + c ^ 2)) :=
      ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hinner_lim)).add (hwk_norm_lim.pow 2))
    refine ((Real.continuous_sqrt.continuousAt.tendsto.comp hsq_lim).sub hwk_norm_lim).congr
      fun k ↦ ?_
    dsimp only [Function.comp_apply]
    have hsq : ‖x.1 - wk k‖ ^ 2 = ‖x.1‖ ^ 2 - 2 * ⟪x.1, wk k⟫ + ‖wk k‖ ^ 2 :=
      norm_sub_sq_real x.1 (wk k)
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    change _ = Metric.metricInternalMap b0 (wb k) x
    simp only [Metric.metricInternalMap_apply, Subtype.dist_eq, dist_eq_norm, hb0, wb, zero_sub,
      norm_neg]

private lemma tendsto_hilbertBall_functional_smul_single
    (z : lp (fun _ : ℕ ↦ ℝ) 2) (c : ℝ) {θ : ℝ} (hθ₀ : 0 ≤ θ) :
    Tendsto
      (fun n : ℕ ↦
        Real.sqrt (‖θ • lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)‖ ^ 2 -
          2 * ⟪θ • lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ), z⟫ + c ^ 2) - c)
      atTop (𝓝 (Real.sqrt (θ ^ 2 + c ^ 2) - c)) := by
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have hz_decay := tendsto_lp_apply_zero hp2 z
  have hrad : Tendsto (fun n : ℕ ↦ θ ^ 2 - 2 * (θ * z n) + c ^ 2) atTop (𝓝 (θ ^ 2 + c ^ 2)) := by
    have h0 : θ ^ 2 - 2 * (θ * (0 : ℝ)) + c ^ 2 = θ ^ 2 + c ^ 2 := by ring
    rw [← h0]
    exact (tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_const_nhds.mul hz_decay))).add
      tendsto_const_nhds
  refine ((Real.continuous_sqrt.continuousAt.tendsto.comp hrad).sub tendsto_const_nhds).congr
    fun n ↦ ?_
  dsimp only [Function.comp_apply]
  have hnorm : ‖θ • lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)‖ = θ := by
    rw [norm_smul, norm_single_lpTwo, Real.norm_of_nonneg hθ₀, mul_one]
  have hinner : ⟪θ • lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ), z⟫ = θ * z n := by
    rw [inner_smul_left, lp.inner_single_left]
    simp
  rw [hnorm, hinner]

/-- Every metric functional $h$ on $B_{\ell_2}$ converges along $2^{-1} e_n$ to a limit in
$[\sqrt{5}/2 - 1, 1/2]$. -/
theorem exists_tendsto_and_bounds_closedBall_lpTwo_half_single
    {h : Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 → ℝ}
    (hh : h ∈ closure (Set.range (Metric.metricInternalMap
        (0 : Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1)))) :
    ∃ L : ℝ,
      Tendsto
        (fun n : ℕ ↦ h ⟨(1 / 2 : ℝ) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ),
          half_single_mem_closedBall_lpTwo n⟩)
        atTop (𝓝 L) ∧
      Real.sqrt 5 / 2 - 1 ≤ L ∧ L ≤ 1 / 2 := by
  obtain ⟨z, c, hzc, hc1, hform⟩ :=
    (mem_closure_range_metricInternalMap_closedBall_lpTwo_iff h).mp hh
  have hc0 : 0 ≤ c := (norm_nonneg z).trans hzc
  refine ⟨Real.sqrt ((1 / 2 : ℝ) ^ 2 + c ^ 2) - c, ?_,
    half_sqrt_five_lower_bound hc1, half_sqrt_upper_bound hc0⟩
  exact (tendsto_hilbertBall_functional_smul_single z c (by positivity)).congr fun n ↦
    (hform _).symm

/-- On the closed unit ball $X = B_{\ell_2}$ of $\ell_2$, for $0 < \theta \le 1$, a point
$u \in X$ belongs to $\Lambda_d(\theta e_n)$ if and only if $\|u\|^2 + 2\|u\| \le \theta^2$. -/
theorem mem_dWeakLimits_closedBall_lpTwo_smul_single_iff {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    (u : Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) :
    u ∈ dWeakLimits (fun n : ℕ ↦
        (⟨θ • lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ),
          smul_single_mem_closedBall_lpTwo hθ₀.le hθ₁ n⟩ :
          Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1)) ↔
      ‖u.1‖ ^ 2 + 2 * ‖u.1‖ ≤ θ ^ 2 := by
  let B := Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1
  let b0 : B := 0
  rw [mem_dWeakLimits_iff, dWeakTendsto_iff_dWeakTendstoAt b0, dWeakTendstoAt_iff]
  refine ⟨fun hu ↦ ?_, fun hu h hh ↦ ?_⟩
  · by_cases hu0 : u.1 = 0
    · rw [hu0, norm_zero]
      simp [sq_nonneg]
    · have hun : 0 < ‖u.1‖ := norm_pos_iff.mpr hu0
      let z : lp (fun _ : ℕ ↦ ℝ) 2 := -(‖u.1‖⁻¹ • u.1)
      have hz_norm : ‖z‖ ≤ 1 := by
        simp only [z, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ hun.ne', le_rfl]
      let h : B → ℝ := fun x ↦ Real.sqrt (‖x.1‖ ^ 2 - 2 * ⟪x.1, z⟫ + 1 ^ 2) - 1
      have hh : h ∈ closure (Set.range (Metric.metricInternalMap b0)) :=
        (mem_closure_range_metricInternalMap_closedBall_lpTwo_iff h).mpr
          ⟨z, 1, hz_norm, le_rfl, fun _ ↦ rfl⟩
      have hlim := tendsto_hilbertBall_functional_smul_single z 1 hθ₀.le
      have hlim_er :
          Filter.liminf
            (fun n : ℕ ↦
              ((h ⟨θ • lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ),
                smul_single_mem_closedBall_lpTwo hθ₀.le hθ₁ n⟩ : ℝ) : EReal))
            atTop =
          ((Real.sqrt (θ ^ 2 + 1 ^ 2) - 1 : ℝ) : EReal) :=
        (EReal.tendsto_coe.mpr hlim).liminf_eq
      have hle := hu h hh
      rw [hlim_er] at hle
      have hle_real : Real.sqrt (‖u.1‖ ^ 2 - 2 * ⟪u.1, z⟫ + 1 ^ 2) ≤ Real.sqrt (θ ^ 2 + 1 ^ 2) :=
        by linarith [EReal.coe_le_coe_iff.mp hle]
      have hinner_uz : ⟪u.1, z⟫ = -‖u.1‖ := by
        simp only [z, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hun.ne']
      rw [hinner_uz] at hle_real
      have hsq_le := (Real.sqrt_le_sqrt_iff (by positivity)).mp hle_real
      linarith
  · obtain ⟨z, c, hzc, hc1, hform⟩ :=
      (mem_closure_range_metricInternalMap_closedBall_lpTwo_iff h).mp hh
    have hlim :
        Tendsto
          (fun n : ℕ ↦ h ⟨θ • lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ),
            smul_single_mem_closedBall_lpTwo hθ₀.le hθ₁ n⟩)
          atTop (𝓝 (Real.sqrt (θ ^ 2 + c ^ 2) - c)) :=
      (tendsto_hilbertBall_functional_smul_single z c hθ₀.le).congr fun n ↦ (hform _).symm
    rw [(EReal.tendsto_coe.mpr hlim).liminf_eq, hform u]
    refine EReal.coe_le_coe_iff.mpr ?_
    have hz1 : ‖z‖ ≤ 1 := hzc.trans hc1
    have hcs : -⟪u.1, z⟫ ≤ ‖u.1‖ := by
      calc -⟪u.1, z⟫ ≤ |⟪u.1, z⟫| := neg_le_abs _
        _ ≤ ‖u.1‖ * ‖z‖ := abs_real_inner_le_norm u.1 z
        _ ≤ ‖u.1‖ * 1 := mul_le_mul_of_nonneg_left hz1 (norm_nonneg _)
        _ = ‖u.1‖ := mul_one _
    have hrad_le : ‖u.1‖ ^ 2 - 2 * ⟪u.1, z⟫ + c ^ 2 ≤ θ ^ 2 + c ^ 2 := by linarith
    linarith [Real.sqrt_le_sqrt hrad_le]

/-- For $0 < \theta \le 1$ and every $d$-weak limit $u \in \Lambda_d(\theta e_n)$ in $B_{\ell_2}$,
the norms $\|\theta e_n\|$ do not converge to $\|u\|$. -/
theorem not_tendsto_norm_of_mem_dWeakLimits_closedBall_lpTwo_smul_single
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    {u : Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1}
    (hu : u ∈ dWeakLimits (fun n : ℕ ↦
        (⟨θ • lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ),
          smul_single_mem_closedBall_lpTwo hθ₀.le hθ₁ n⟩ :
          Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1))) :
    ¬ Tendsto
        (fun n : ℕ ↦ ‖(θ • lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)‖)
        atTop (𝓝 ‖u.1‖) := by
  intro hnorm_lim
  have hu_ineq :=
    (mem_dWeakLimits_closedBall_lpTwo_smul_single_iff hθ₀ hθ₁ u).mp hu
  have hconst :
      Tendsto
        (fun n : ℕ ↦ ‖(θ • lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)‖)
        atTop (𝓝 θ) := by
    refine tendsto_const_nhds.congr fun n ↦ ?_
    rw [norm_smul, norm_single_lpTwo, Real.norm_of_nonneg hθ₀.le, mul_one]
  have heq : ‖u.1‖ = θ := tendsto_nhds_unique hnorm_lim hconst
  rw [heq] at hu_ineq
  linarith

/-- On the closed unit ball $X = B_{\ell_2}$ of $\ell_2$,
$\Lambda_d(2^{-1} e_n) = (\sqrt{5}/2 - 1) X = \{u \in X \mid \|u\| \le \sqrt{5}/2 - 1\}$. -/
theorem mem_dWeakLimits_closedBall_lpTwo_half_single_iff
    (u : Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) :
    u ∈ dWeakLimits (fun n : ℕ ↦
        (⟨(1 / 2 : ℝ) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ),
          half_single_mem_closedBall_lpTwo n⟩ :
          Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1)) ↔
      ‖u.1‖ ≤ Real.sqrt 5 / 2 - 1 := by
  have hiff := mem_dWeakLimits_closedBall_lpTwo_smul_single_iff (θ := 1 / 2)
    (by positivity) (by norm_num) u
  exact hiff.trans (quad_le_iff_le_sqrt_five_half (norm_nonneg u.1))

end HilbertBallExamples

end Papers.arxiv_2506_04154
