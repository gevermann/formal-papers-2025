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

public import PaperLib.Dynamics.Ergodic.BouschMane
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2506_04154.MetricFunctionals

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Metric Functionals on $\ell_p$, Snowflaked Real Line, and $d$-Weak Convergence in $\ell_1$

Formalization of the sequence-space and snowflaked-line examples from Section 2 and the proof
that $d$-weak convergence implies strong convergence in $\ell_1$ (Proposition 3.12) from
Armando W. Gutiérrez and Olavi Nevanlinna, *Metric functionals and weak convergence*
(`dWeakConvergence.tex`, `arXiv:2506.04154v1`).

## Main declarations

Inside `namespace Papers.arxiv_2506_04154`:
- **$\ell_p$ helpers and coordinate decay**:
  `norm_sub_smul_single_rpow`, `tendsto_lp_apply_zero`, `norm_natCast_smul_single`.
- **$\ell_1$ and $\ell_p$ ($1 < p < \infty$) metric-functional phenomena**:
  `tendsto_metricInternalMap_lpOne_smul_single`, `not_tendsto_lpOne_smul_single`,
  `not_isEmbedding_metricInternalMap_lpOne`, `tendsto_metricInternalMap_lp_smul_single_zero`,
  `zero_mem_closure_range_metricInternalMap_lp`,
  `max_apply_single_neg_single_eq_one_of_mem_closure_lpOne`,
  `zero_notMem_closure_range_metricInternalMap_lpOne`,
  `closure_range_metricInternalMap_closedBall_lpOne_eq_range`.
- **Snowflaked real line (`Dynamics.Snowflake α ℝ`)**:
  `SnowflakeReal.zero_notMem_range_metricInternalMap`,
  `SnowflakeReal.tendsto_metricInternalMap_zero_of_tendsto_abs`,
  `SnowflakeReal.closure_range_metricInternalMap_eq_insert_zero`.
- **Linear metric functionals on $\ell_1$ and Schur-type property (`prop:dWeakStrongl1`)**:
  `linear_subset_notMem_closure_range_metricInternalMap_lpOne`,
  `tsum_sign_mem_closure_range_metricInternalMap_lpOne`,
  `tendsto_of_dWeakTendsto_lpOne`.

## Source correspondence

In `dWeakConvergence.tex` (`arXiv:2506.04154v1`):
- Remark 2.2: `tendsto_metricInternalMap_lpOne_smul_single`,
  `not_tendsto_lpOne_smul_single`, `not_isEmbedding_metricInternalMap_lpOne`.
- Remark 2.3: `tendsto_metricInternalMap_lp_smul_single_zero`,
  `zero_mem_closure_range_metricInternalMap_lp`,
  `max_apply_single_neg_single_eq_one_of_mem_closure_lpOne`,
  `zero_notMem_closure_range_metricInternalMap_lpOne`.
- Inline Section 2.3 examples:
  - Closed unit ball of $\ell_1$: `closure_range_metricInternalMap_closedBall_lpOne_eq_range`.
  - Snowflaked real line: `SnowflakeReal.zero_notMem_range_metricInternalMap`,
    `SnowflakeReal.closure_range_metricInternalMap_eq_insert_zero`.
- Proposition 3.12:
  `tsum_sign_mem_closure_range_metricInternalMap_lpOne`, `tendsto_of_dWeakTendsto_lpOne`.

## Formalization Notes

In the proof of Proposition 3.12 (`\label{prop:dWeakStrongl1}`, lines 751--776), Eq. (3.2) claims
that $\mathbf{h}(x) = \sum_{k \in I} \varepsilon(k) x(k)$ is a metric functional on $\ell_1$ for
every nonempty $I \subseteq \mathbb{N}$ and $\varepsilon : I \to \{-1, 1\}$. Whenever
$I \neq \mathbb{N}$ this fails (`linear_subset_notMem_closure_range_metricInternalMap_lpOne`)
because every metric functional on $\ell_1$ satisfies $\max(\mathbf{h}(e_k), \mathbf{h}(-e_k)) = 1$
for all $k \in \mathbb{N}$. Proposition 3.12 itself holds unconditionally and is proved here using
$I = \mathbb{N}$ (`tsum_sign_mem_closure_range_metricInternalMap_lpOne`).
-/

public section

open Dynamics Filter Function Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2506_04154

/-! ### Snowflaked real line metric compactification -/

namespace SnowflakeReal

section Compactification

variable {α : ℝ≥0} [hα₀ : Fact (0 < α)] [hα₁ : Fact (α ≤ 1)]

/-- The zero functional is never an internal metric functional on `Dynamics.Snowflake α ℝ`. -/
theorem zero_notMem_range_metricInternalMap (b : Snowflake α ℝ) :
    (0 : Snowflake α ℝ → ℝ) ∉ Set.range (Metric.metricInternalMap b) := by
  rintro ⟨w, hw⟩
  let x : Snowflake α ℝ := toSnowflake (w.ofSnowflake + |b.ofSnowflake - w.ofSnowflake| + 1)
  have hx0 := congrFun hw x
  simp only [x, Metric.metricInternalMap_apply, Pi.zero_apply, sub_eq_zero, dist_snowflake,
    Real.dist_eq, ofSnowflake_toSnowflake] at hx0
  have hlt : |b.ofSnowflake - w.ofSnowflake| <
      |w.ofSnowflake + |b.ofSnowflake - w.ofSnowflake| + 1 - w.ofSnowflake| := by
    have hxw : w.ofSnowflake + |b.ofSnowflake - w.ofSnowflake| + 1 - w.ofSnowflake =
        |b.ofSnowflake - w.ofSnowflake| + 1 := by ring
    rw [hxw]
    linarith [le_abs_self (|b.ofSnowflake - w.ofSnowflake| + 1)]
  have hrpow : |b.ofSnowflake - w.ofSnowflake| ^ (α : ℝ) <
      |w.ofSnowflake + |b.ofSnowflake - w.ofSnowflake| + 1 - w.ofSnowflake| ^ (α : ℝ) :=
    Real.rpow_lt_rpow (abs_nonneg _) hlt (NNReal.coe_pos.mpr hα₀.out)
  linarith [hx0]

private lemma rpow_sub_rpow_le {q A B : ℝ} (hq₁ : q ≤ 1) (hA : 0 < A)
    (hAB : A ≤ B) : B ^ q - A ^ q ≤ A ^ (q - 1) * (B - A) := by
  have hdiv : 1 ≤ B / A := (one_le_div hA).mpr hAB
  have hrpow_le : (B / A) ^ q ≤ B / A := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hdiv hq₁
  have hBp : B ^ q = A ^ q * (B / A) ^ q := by
    rw [← Real.mul_rpow hA.le (div_nonneg (hA.trans_le hAB).le hA.le),
      mul_div_cancel₀ _ hA.ne']
  have hAp : A ^ q = A ^ (q - 1) * A := by
    conv_lhs => rw [← sub_add_cancel q 1]
    rw [Real.rpow_add hA, Real.rpow_one]
  calc B ^ q - A ^ q = A ^ q * ((B / A) ^ q - 1) := by rw [hBp]; ring
    _ ≤ A ^ q * (B / A - 1) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right hrpow_le 1) (Real.rpow_nonneg hA.le q)
    _ = A ^ (q - 1) * (B - A) := by
        rw [hAp, mul_assoc, mul_sub, mul_div_cancel₀ _ hA.ne', mul_one]

private lemma abs_sub_rpow_sub_rpow_le {q c b : ℝ} (hq₀ : 0 < q) (hq₁ : q ≤ 1)
    (hcb : |c| < |b|) :
    abs (|c - b| ^ q - |b| ^ q) ≤ (|b| - |c|) ^ (q - 1) * |c| := by
  have hpos : 0 < |b| - |c| := sub_pos.mpr hcb
  have hlower : |b| - |c| ≤ |c - b| := by
    have htri := abs_sub_le b c 0
    rw [sub_zero, sub_zero, abs_sub_comm b c] at htri
    linarith
  have hupper : |c - b| ≤ |b| + |c| := by
    simpa only [sub_eq_add_neg, abs_neg, add_comm] using abs_add_le c (-b)
  have hrpow_lower : (|b| - |c|) ^ q ≤ |c - b| ^ q :=
    Real.rpow_le_rpow hpos.le hlower hq₀.le
  have hrpow_upper : |c - b| ^ q ≤ (|b| + |c|) ^ q :=
    Real.rpow_le_rpow (abs_nonneg _) hupper hq₀.le
  have h1 : (|b| + |c|) ^ q - |b| ^ q ≤ (|b| - |c|) ^ (q - 1) * |c| := by
    have hbpos : 0 < |b| := (abs_nonneg c).trans_lt hcb
    have hstep := rpow_sub_rpow_le hq₁ hbpos (le_add_of_nonneg_right (abs_nonneg c))
    rw [add_sub_cancel_left] at hstep
    have hexp : |b| ^ (q - 1) ≤ (|b| - |c|) ^ (q - 1) :=
      Real.rpow_le_rpow_of_nonpos hpos (sub_le_self |b| (abs_nonneg c)) (sub_nonpos.mpr hq₁)
    exact hstep.trans (mul_le_mul_of_nonneg_right hexp (abs_nonneg c))
  have h2 : |b| ^ q - (|b| - |c|) ^ q ≤ (|b| - |c|) ^ (q - 1) * |c| := by
    have hstep := rpow_sub_rpow_le hq₁ hpos (sub_le_self |b| (abs_nonneg c))
    simpa only [sub_sub_cancel] using hstep
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- For $0 < \alpha < 1$, internal functionals along any sequence diverging to $\pm\infty$
converge pointwise to `0` on `Dynamics.Snowflake α ℝ`. -/
theorem tendsto_metricInternalMap_zero_of_tendsto_abs (hα : α < 1) {w : ℕ → Snowflake α ℝ}
    (hw : Tendsto (fun n ↦ |(w n).ofSnowflake|) atTop atTop) (b x : Snowflake α ℝ) :
    Tendsto (fun n ↦ Metric.metricInternalMap b (w n) x) atTop (𝓝 0) := by
  have tendsto_diff (y : Snowflake α ℝ) :
      Tendsto (fun n ↦ |y.ofSnowflake - (w n).ofSnowflake| ^ (α : ℝ) -
        |(w n).ofSnowflake| ^ (α : ℝ)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n ↦ |(w n).ofSnowflake| - |y.ofSnowflake|) atTop atTop :=
      hw.atTop_add tendsto_const_nhds
    have hrpow_zero :
        Tendsto (fun n ↦ (|(w n).ofSnowflake| - |y.ofSnowflake|) ^ ((α : ℝ) - 1) * |y.ofSnowflake|)
          atTop (𝓝 0) := by
      have hpos : 0 < 1 - (α : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hα)
      have hpow :
          Tendsto (fun n ↦ (|(w n).ofSnowflake| - |y.ofSnowflake|) ^ (-(1 - (α : ℝ))))
            atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hpos).comp hsub
      simpa only [neg_sub, zero_mul] using hpow.mul tendsto_const_nhds
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrpow_zero
    filter_upwards [hw.eventually_gt_atTop |y.ofSnowflake|] with n hn
    simpa only [Real.norm_eq_abs] using
      abs_sub_rpow_sub_rpow_le (NNReal.coe_pos.mpr hα₀.out) (NNReal.coe_le_coe.mpr hα₁.out) hn
  have hsub_diff := (tendsto_diff x).sub (tendsto_diff b)
  simpa only [sub_zero] using hsub_diff.congr fun n ↦ by
    simp only [Metric.metricInternalMap_apply, dist_snowflake, Real.dist_eq]
    ring

/-- For $0 < \alpha < 1$, the metric compactification of `Dynamics.Snowflake α ℝ` consists
exactly of the internals together with the zero functional. -/
theorem closure_range_metricInternalMap_eq_insert_zero (b : Snowflake α ℝ) (hα : α < 1) :
    closure (Set.range (Metric.metricInternalMap b)) =
      insert (0 : Snowflake α ℝ → ℝ) (Set.range (Metric.metricInternalMap b)) := by
  apply Subset.antisymm
  · intro h hh
    have hsep : TopologicalSpace.SeparableSpace (Snowflake α ℝ) :=
      (snowflakeHomeomorph (α := α) (X := ℝ)).symm.surjective.denseRange.separableSpace
        (snowflakeHomeomorph (α := α) (X := ℝ)).symm.continuous
    have hmet : TopologicalSpace.MetrizableSpace (Metric.MetricCompactification b) :=
      Metric.metrizableSpace_metricCompactification b
    let emb : Snowflake α ℝ → Metric.MetricCompactification b :=
      fun w ↦ ⟨Metric.metricInternalMap b w, subset_closure ⟨w, rfl⟩⟩
    have hmem_cl : (⟨h, hh⟩ : Metric.MetricCompactification b) ∈ closure (Set.range emb) := by
      rw [_root_.mem_closure_iff]
      intro U hU hmemU
      rcases isOpen_induced_iff.mp hU with ⟨V, hV, rfl⟩
      rcases _root_.mem_closure_iff.mp hh V hV hmemU with ⟨_, hVmem, w, rfl⟩
      exact ⟨emb w, hVmem, w, rfl⟩
    obtain ⟨s, hs_mem, hs_lim⟩ := mem_closure_iff_seq_limit.mp hmem_cl
    choose w hw using hs_mem
    have hpt : ∀ x : Snowflake α ℝ,
        Tendsto (fun n ↦ Metric.metricInternalMap b (w n) x) atTop (𝓝 (h x)) := fun x ↦ by
      have hsub := ((continuous_apply x).comp continuous_subtype_val).continuousAt.tendsto.comp
        hs_lim
      exact hsub.congr fun n ↦ (congrFun (congrArg Subtype.val (hw n)) x).symm
    by_cases hdiv : Tendsto (fun n ↦ |(w n).ofSnowflake|) atTop atTop
    · left
      ext x
      exact tendsto_nhds_unique (hpt x)
        (tendsto_metricInternalMap_zero_of_tendsto_abs hα hdiv b x)
    · right
      rw [Filter.tendsto_atTop] at hdiv
      push Not at hdiv
      obtain ⟨R, hR⟩ := hdiv
      have hfreq : ∃ᶠ n in atTop, (w n).ofSnowflake ∈ Set.Icc (-R) R :=
        hR.mono fun _ hn ↦ abs_le.mp hn.le
      obtain ⟨v, -, φ, hφ, hv_lim⟩ := isCompact_Icc.tendsto_subseq' hfreq
      have hw_lim : Tendsto (fun n ↦ w (φ n)) atTop (𝓝 (toSnowflake v)) :=
        ((snowflakeHomeomorph (α := α) (X := ℝ)).symm.continuous.continuousAt.tendsto.comp
          hv_lim).congr fun _ ↦ rfl
      have hmap_lim : ∀ x : Snowflake α ℝ,
          Tendsto (fun n ↦ Metric.metricInternalMap b (w (φ n)) x) atTop
            (𝓝 (Metric.metricInternalMap b (toSnowflake v) x)) := fun x ↦
        (continuous_apply x).continuousAt.tendsto.comp
          ((Metric.continuous_metricInternalMap b).continuousAt.tendsto.comp hw_lim)
      refine ⟨toSnowflake v, funext fun x ↦ ?_⟩
      exact (tendsto_nhds_unique ((hpt x).comp hφ.tendsto_atTop) (hmap_lim x)).symm
  · refine Set.insert_subset ?_ subset_closure
    refine mem_closure_range_metricInternalMap_of_tendsto (l := atTop)
      (w := fun n : ℕ ↦ (toSnowflake (n : ℝ) : Snowflake α ℝ)) fun x ↦ ?_
    refine tendsto_metricInternalMap_zero_of_tendsto_abs hα ?_ b x
    refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
    simpa only [ofSnowflake_toSnowflake] using le_abs_self (n : ℝ)

end Compactification

end SnowflakeReal

/-! ### $\ell_1$, $\ell_p$, and closed unit ball of $\ell_1$ examples -/

section LpExamples

/-- Norm-power identity for perturbing a single coordinate of an `lp` sequence:
`‖x - c • lp.single p n 1‖ ^ p.toReal` equals
`‖x‖ ^ p.toReal - |x n| ^ p.toReal + |x n - c| ^ p.toReal`. -/
theorem norm_sub_smul_single_rpow {p : ℝ≥0∞} (hp₀ : 0 < p.toReal)
    (x : lp (fun _ : ℕ ↦ ℝ) p) (n : ℕ) (c : ℝ) :
    ‖x - c • lp.single p n (1 : ℝ)‖ ^ p.toReal =
      ‖x‖ ^ p.toReal - |x n| ^ p.toReal + |x n - c| ^ p.toReal := by
  let y : lp (fun _ : ℕ ↦ ℝ) p := x - c • lp.single p n (1 : ℝ)
  have hcompl_eq : y - ∑ i ∈ ({n} : Finset ℕ), lp.single p i (y i) =
      x - ∑ i ∈ ({n} : Finset ℕ), lp.single p i (x i) := by
    ext k
    simp only [y, lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_single, Finset.sum_singleton,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hk : k = n
    · subst hk; simp
    · simp [Pi.single_eq_of_ne hk]
  have hy := lp.norm_compl_sum_single hp₀ y ({n} : Finset ℕ)
  have hx := lp.norm_compl_sum_single hp₀ x ({n} : Finset ℕ)
  rw [hcompl_eq, hx] at hy
  simp only [Finset.sum_singleton, Real.norm_eq_abs] at hy
  have hyn : y n = x n - c := by
    change x n - c * (lp.single (E := fun _ : ℕ ↦ ℝ) p n (1 : ℝ)) n = x n - c
    simp
  rw [hyn] at hy
  linarith

/-- Every `x : lp (fun _ : ℕ ↦ ℝ) p` (`0 < p.toReal`) satisfies `x n → 0` as `n → ∞`. -/
theorem tendsto_lp_apply_zero {p : ℝ≥0∞} (hp₀ : 0 < p.toReal)
    (x : lp (fun _ : ℕ ↦ ℝ) p) : Tendsto (fun n : ℕ ↦ x n) atTop (𝓝 0) := by
  have hsum : Summable (fun n : ℕ ↦ |x n| ^ p.toReal) := by
    simpa only [Real.norm_eq_abs] using (lp.hasSum_norm hp₀ x).summable
  have hrpow : Tendsto (fun n : ℕ ↦ (|x n| ^ p.toReal) ^ p.toReal⁻¹) atTop (𝓝 (0 ^ p.toReal⁻¹)) :=
    (Real.continuousAt_rpow_const 0 p.toReal⁻¹ (Or.inr (inv_pos.mpr hp₀).le)).tendsto.comp
      hsum.tendsto_atTop_zero
  rw [Real.zero_rpow (inv_ne_zero hp₀.ne')] at hrpow
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (hrpow.congr fun n ↦ ?_)
  rw [← Real.rpow_mul (abs_nonneg _), mul_inv_cancel₀ hp₀.ne', Real.rpow_one, Real.norm_eq_abs]

/-- Norm of `n • e_n` in `lp (fun _ : ℕ ↦ ℝ) p` (`1 ≤ p`). -/
theorem norm_natCast_smul_single (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) :
    ‖(n : ℝ) • (lp.single p n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) p)‖ = (n : ℝ) := by
  rw [norm_smul, lp.norm_single (E := fun _ : ℕ ↦ ℝ) (zero_lt_one.trans_le Fact.out) n (1 : ℝ),
    Real.norm_natCast, norm_one, mul_one]

/-- In $\ell_1$, the internal functionals along $w_n = n e_n$ converge pointwise to
`Metric.metricInternalMap 0 0`. -/
theorem tendsto_metricInternalMap_lpOne_smul_single :
    Tendsto (fun n : ℕ ↦
        Metric.metricInternalMap (0 : lp (fun _ : ℕ ↦ ℝ) 1)
          ((n : ℝ) • lp.single 1 n (1 : ℝ)))
      atTop (𝓝 (Metric.metricInternalMap (0 : lp (fun _ : ℕ ↦ ℝ) 1) 0)) := by
  rw [tendsto_pi_nhds]
  intro x
  have hp1 : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by simp
  have hdecay := tendsto_lp_apply_zero hp1 x
  have hlim : Tendsto (fun n : ℕ ↦ ‖x‖ - |x n| - x n) atTop (𝓝 ‖x‖) := by
    simpa only [abs_zero, sub_zero] using
      (tendsto_const_nhds.sub hdecay.abs).sub hdecay
  rw [Metric.metricInternalMap_apply, dist_zero_right, dist_self, sub_zero]
  refine hlim.congr' ?_
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hdecay 1 zero_lt_one
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
  have hxn_lt : |x n| < 1 := by simpa [Real.dist_eq] using hN₀ n ((le_max_left N₀ 1).trans hn)
  have hn_le : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right N₀ 1).trans hn
  have hid : ‖x - (n : ℝ) • lp.single 1 n (1 : ℝ)‖ =
      ‖x‖ - |x n| + |(x n : ℝ) - n| := by
    simpa only [ENNReal.toReal_one, Real.rpow_one] using
      norm_sub_smul_single_rpow hp1 x n (n : ℝ)
  have hnorm_w : ‖(n : ℝ) • (lp.single 1 n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 1)‖ = (n : ℝ) :=
    norm_natCast_smul_single 1 n
  have hdiff : |(x n : ℝ) - n| = (n : ℝ) - x n := by
    rw [abs_sub_comm, abs_of_nonneg]
    linarith [le_abs_self (x n)]
  simp only [Metric.metricInternalMap_apply, dist_eq_norm, zero_sub, norm_neg,
    hid, hnorm_w, hdiff]
  ring

/-- The sequence $w_n = n e_n$ in $\ell_1$ does not converge to $0$. -/
theorem not_tendsto_lpOne_smul_single :
    ¬ Tendsto (fun n : ℕ ↦ (n : ℝ) • lp.single 1 n (1 : ℝ)) atTop
        (𝓝 (0 : lp (fun _ : ℕ ↦ ℝ) 1)) := by
  intro hlim
  have hnorm : Tendsto (fun n : ℕ ↦
      ‖(n : ℝ) • (lp.single 1 n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 1)‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hlim.norm
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hnorm) 1 zero_lt_one
  have h1 := hN (max N 1) (le_max_left N 1)
  have hnorm_w : ‖((max N 1 : ℕ) : ℝ) •
      (lp.single 1 (max N 1) (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 1)‖ =
      ((max N 1 : ℕ) : ℝ) :=
    norm_natCast_smul_single 1 (max N 1)
  have hge : (1 : ℝ) ≤ ((max N 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right N 1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
  rw [hnorm_w] at h1
  linarith

/-- The internal distance map `Metric.metricInternalMap (0 : lp (fun _ : ℕ ↦ ℝ) 1)` is not a
topological embedding. -/
theorem not_isEmbedding_metricInternalMap_lpOne :
    ¬ Topology.IsEmbedding (Metric.metricInternalMap (0 : lp (fun _ : ℕ ↦ ℝ) 1)) := by
  intro hemb
  have hlim :
      Tendsto (Metric.metricInternalMap (0 : lp (fun _ : ℕ ↦ ℝ) 1) ∘
          fun n : ℕ ↦ (n : ℝ) • lp.single 1 n (1 : ℝ))
        atTop (𝓝 (Metric.metricInternalMap (0 : lp (fun _ : ℕ ↦ ℝ) 1) 0)) :=
    tendsto_metricInternalMap_lpOne_smul_single
  exact not_tendsto_lpOne_smul_single (hemb.tendsto_nhds_iff.mpr hlim)

/-- For $1 < p < \infty$, the internal maps along $w_n = n e_n$ in $\ell_p$ converge pointwise to
zero at every $x \in \ell_p$. -/
theorem tendsto_metricInternalMap_lp_smul_single_zero {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hpTop : p ≠ ⊤) (x : lp (fun _ : ℕ ↦ ℝ) p) :
    Tendsto (fun n : ℕ ↦
        Metric.metricInternalMap (0 : lp (fun _ : ℕ ↦ ℝ) p)
          ((n : ℝ) • lp.single p n (1 : ℝ)) x)
      atTop (𝓝 0) := by
  have hp_pos : (0 : ℝ) < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hpTop
  have hpr : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpTop).mpr hp1
  have hdecay := tendsto_lp_apply_zero hp_pos x
  have hsub_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) - x n) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add hdecay.neg
  have hrem_lim : Tendsto
      (fun n : ℕ ↦ ‖x‖ ^ p.toReal / (p.toReal * ((n : ℝ) - x n) ^ (p.toReal - 1)))
      atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) - x n) ^ (-(p.toReal - 1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (sub_pos.mpr hpr)).comp hsub_atTop
    have hinv : Tendsto
        (fun n : ℕ ↦ ‖x‖ ^ p.toReal / p.toReal * ((n : ℝ) - x n) ^ (-(p.toReal - 1)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hpow
    refine hinv.congr' ?_
    filter_upwards [hsub_atTop.eventually_gt_atTop 0] with n hn
    rw [Real.rpow_neg hn.le]
    ring
  have hlower_lim : Tendsto (fun n : ℕ ↦ -x n) atTop (𝓝 0) := by
    simpa only [neg_zero] using hdecay.neg
  have hupper_lim : Tendsto
      (fun n : ℕ ↦ -x n + ‖x‖ ^ p.toReal / (p.toReal * ((n : ℝ) - x n) ^ (p.toReal - 1)))
      atTop (𝓝 0) := by
    simpa only [add_zero] using hlower_lim.add hrem_lim
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hdecay 1 zero_lt_one
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim hupper_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop (max N₀ 2)] with n hn
    have hxn_lt : |x n| < 1 := by simpa [Real.dist_eq] using hN₀ n ((le_max_left N₀ 2).trans hn)
    have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right N₀ 2).trans hn
    have hb_pos : 0 < (n : ℝ) - x n := by linarith [le_abs_self (x n)]
    have hid := norm_sub_smul_single_rpow hp_pos x n (n : ℝ)
    have ha_nonneg : 0 ≤ ‖x‖ ^ p.toReal - |x n| ^ p.toReal := by
      have h1 : ‖x n‖ ^ p.toReal ≤ ‖x‖ ^ p.toReal := by
        simpa only [Finset.sum_singleton] using lp.sum_rpow_le_norm_rpow hp_pos x {n}
      simpa only [Real.norm_eq_abs, sub_nonneg] using h1
    have hpow_ge : ((n : ℝ) - x n) ^ p.toReal ≤
        ‖x - (n : ℝ) • lp.single p n (1 : ℝ)‖ ^ p.toReal := by
      rw [hid, abs_sub_comm, abs_of_nonneg hb_pos.le]
      linarith
    have hnorm_ge : (n : ℝ) - x n ≤ ‖x - (n : ℝ) • lp.single p n (1 : ℝ)‖ :=
      (Real.rpow_le_rpow_iff hb_pos.le (norm_nonneg _) hp_pos).mp hpow_ge
    have hnorm_w : ‖(n : ℝ) • (lp.single p n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) p)‖ = (n : ℝ) :=
      norm_natCast_smul_single p n
    simp only [Metric.metricInternalMap_apply, dist_eq_norm, zero_sub, norm_neg, hnorm_w]
    linarith
  · filter_upwards [eventually_ge_atTop (max N₀ 2)] with n hn
    have hxn_lt : |x n| < 1 := by simpa [Real.dist_eq] using hN₀ n ((le_max_left N₀ 2).trans hn)
    have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right N₀ 2).trans hn
    have hb_pos : 0 < (n : ℝ) - x n := by linarith [le_abs_self (x n)]
    set b : ℝ := (n : ℝ) - x n
    set a : ℝ := ‖x‖ ^ p.toReal - |x n| ^ p.toReal
    have ha_nonneg : 0 ≤ a := by
      have h1 : ‖x n‖ ^ p.toReal ≤ ‖x‖ ^ p.toReal := by
        simpa only [Finset.sum_singleton] using lp.sum_rpow_le_norm_rpow hp_pos x {n}
      simpa only [a, Real.norm_eq_abs, sub_nonneg] using h1
    have ha_le : a ≤ ‖x‖ ^ p.toReal := sub_le_self _ (Real.rpow_nonneg (abs_nonneg _) _)
    have hid : ‖x - (n : ℝ) • lp.single p n (1 : ℝ)‖ ^ p.toReal = a + b ^ p.toReal := by
      rw [norm_sub_smul_single_rpow hp_pos x n (n : ℝ)]
      rw [abs_sub_comm, abs_of_nonneg hb_pos.le]
    have hnorm_eq : ‖x - (n : ℝ) • lp.single p n (1 : ℝ)‖ =
        b * (1 + a / b ^ p.toReal) ^ p.toReal⁻¹ := by
      have h1 : ‖x - (n : ℝ) • lp.single p n (1 : ℝ)‖ = (a + b ^ p.toReal) ^ p.toReal⁻¹ := by
        rw [← hid, ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]
      have hfactor : a + b ^ p.toReal = b ^ p.toReal * (1 + a / b ^ p.toReal) := by
        have hbp : b ^ p.toReal ≠ 0 := (Real.rpow_pos_of_pos hb_pos _).ne'
        field_simp [hbp]
        ring
      rw [h1, hfactor, Real.mul_rpow (Real.rpow_nonneg hb_pos.le _)
        (add_nonneg zero_le_one (div_nonneg ha_nonneg (Real.rpow_nonneg hb_pos.le _))),
        ← Real.rpow_mul hb_pos.le, mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]
    have hbern : (1 + a / b ^ p.toReal) ^ p.toReal⁻¹ ≤ 1 + p.toReal⁻¹ * (a / b ^ p.toReal) :=
      rpow_one_add_le_one_add_mul_self
        (by linarith [div_nonneg ha_nonneg (Real.rpow_nonneg hb_pos.le p.toReal)])
        (inv_nonneg.mpr hp_pos.le) (inv_le_one_of_one_le₀ hpr.le)
    have hnorm_le : ‖x - (n : ℝ) • lp.single p n (1 : ℝ)‖ ≤
        b + a / (p.toReal * b ^ (p.toReal - 1)) := by
      rw [hnorm_eq]
      calc b * (1 + a / b ^ p.toReal) ^ p.toReal⁻¹
          ≤ b * (1 + p.toReal⁻¹ * (a / b ^ p.toReal)) :=
              mul_le_mul_of_nonneg_left hbern hb_pos.le
        _ = b + a / (p.toReal * b ^ (p.toReal - 1)) := by
              have hbp : b ^ p.toReal = b ^ (p.toReal - 1) * b := by
                conv_lhs => rw [← sub_add_cancel p.toReal 1]
                rw [Real.rpow_add hb_pos, Real.rpow_one]
              rw [hbp]
              have hbne : b ≠ 0 := hb_pos.ne'
              have hbp1 : b ^ (p.toReal - 1) ≠ 0 := (Real.rpow_pos_of_pos hb_pos _).ne'
              have hpne : p.toReal ≠ 0 := hp_pos.ne'
              field_simp
    have hnorm_w : ‖(n : ℝ) • (lp.single p n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) p)‖ = (n : ℝ) :=
      norm_natCast_smul_single p n
    have hrem_le : a / (p.toReal * b ^ (p.toReal - 1)) ≤
        ‖x‖ ^ p.toReal / (p.toReal * b ^ (p.toReal - 1)) :=
      div_le_div_of_nonneg_right ha_le (mul_nonneg hp_pos.le (Real.rpow_nonneg hb_pos.le _))
    simp only [Metric.metricInternalMap_apply, dist_eq_norm, zero_sub, norm_neg, hnorm_w]
    linarith

/-- For $1 < p < \infty$, the zero functional belongs to the metric compactification of $\ell_p$. -/
theorem zero_mem_closure_range_metricInternalMap_lp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hpTop : p ≠ ⊤) :
    (0 : lp (fun _ : ℕ ↦ ℝ) p → ℝ) ∈
      closure (Set.range (Metric.metricInternalMap (0 : lp (fun _ : ℕ ↦ ℝ) p))) :=
  mem_closure_range_metricInternalMap_of_tendsto
    (tendsto_metricInternalMap_lp_smul_single_zero hp1 hpTop)

/-- Every metric functional $h$ in the metric compactification of $\ell_1$ satisfies
$\max(h(e_k), h(-e_k)) = 1$ for every coordinate $k \in \mathbb{N}$. -/
theorem max_apply_single_neg_single_eq_one_of_mem_closure_lpOne {h : lp (fun _ : ℕ ↦ ℝ) 1 → ℝ}
    (hh : h ∈ closure (Set.range (Metric.metricInternalMap (0 : lp (fun _ : ℕ ↦ ℝ) 1))))
    (k : ℕ) :
    max (h (lp.single 1 k (1 : ℝ))) (h (-lp.single 1 k (1 : ℝ))) = 1 := by
  let e : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 k (1 : ℝ)
  let S : Set (lp (fun _ : ℕ ↦ ℝ) 1 → ℝ) := {f | max (f e) (f (-e)) = 1}
  have hS_closed : IsClosed S :=
    isClosed_eq ((continuous_apply e).max (continuous_apply (-e))) continuous_const
  have hrange_sub : Set.range (Metric.metricInternalMap (0 : lp (fun _ : ℕ ↦ ℝ) 1)) ⊆ S := by
    rintro _ ⟨w, rfl⟩
    simp only [S, Set.mem_ofPred_eq, Metric.metricInternalMap_apply, dist_eq_norm,
      zero_sub, norm_neg]
    have hp1 : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by simp
    have hpos : ‖e - w‖ - ‖w‖ = -|w k| + |1 - w k| := by
      rw [norm_sub_rev, show e = (1 : ℝ) • lp.single 1 k (1 : ℝ) by simp [e]]
      have hid := norm_sub_smul_single_rpow hp1 w k 1
      simp only [ENNReal.toReal_one, Real.rpow_one] at hid
      rw [hid, abs_sub_comm]
      ring
    have hneg : ‖-e - w‖ - ‖w‖ = -|w k| + |1 + w k| := by
      rw [norm_sub_rev, show -e = (-1 : ℝ) • lp.single 1 k (1 : ℝ) by simp [e]]
      have hid := norm_sub_smul_single_rpow hp1 w k (-1)
      simp only [ENNReal.toReal_one, Real.rpow_one, sub_neg_eq_add] at hid
      rw [hid, add_comm (w k) 1]
      ring
    rw [hpos, hneg]
    have h1 : -|w k| + |1 - w k| ≤ 1 := by
      linarith [abs_sub_le (1 : ℝ) 0 (w k), show |(1 : ℝ) - 0| = 1 by norm_num,
        show |(0 : ℝ) - w k| = |w k| by simp]
    have h2 : -|w k| + |1 + w k| ≤ 1 := by
      linarith [abs_add_le (1 : ℝ) (w k), show |(1 : ℝ)| = 1 by norm_num]
    rcases le_total 0 (w k) with hw | hw
    · have h2eq : -|w k| + |1 + w k| = 1 := by
        rw [abs_of_nonneg hw, abs_of_nonneg (by linarith)]
        ring
      rw [h2eq]
      exact max_eq_right h1
    · have h1eq : -|w k| + |1 - w k| = 1 := by
        rw [abs_of_nonpos hw, abs_of_nonneg (by linarith)]
        ring
      rw [h1eq]
      exact max_eq_left h2
  exact closure_minimal hrange_sub hS_closed hh

/-- The zero functional does not belong to the metric compactification of $\ell_1$. -/
theorem zero_notMem_closure_range_metricInternalMap_lpOne :
    (0 : lp (fun _ : ℕ ↦ ℝ) 1 → ℝ) ∉
      closure (Set.range (Metric.metricInternalMap (0 : lp (fun _ : ℕ ↦ ℝ) 1))) := by
  intro hh
  have h0 := max_apply_single_neg_single_eq_one_of_mem_closure_lpOne hh 0
  simp only [Pi.zero_apply, max_self] at h0
  norm_num at h0

/-- Counterexample witnessing that a linear functional supported on a proper subset
$I \subsetneq \mathbb{N}$ is never a metric functional on $\ell_1$. -/
theorem linear_subset_notMem_closure_range_metricInternalMap_lpOne
    (I : Set ℕ) (hI : I ≠ Set.univ) (ε : ℕ → ℝ) :
    (fun x : lp (fun _ : ℕ ↦ ℝ) 1 ↦ ∑' k : I, ε k.1 * x k.1) ∉
      closure (Set.range (Metric.metricInternalMap (0 : lp (fun _ : ℕ ↦ ℝ) 1))) := by
  intro hh
  have hex : ∃ k : ℕ, k ∉ I := by
    by_contra h
    push Not at h
    exact hI (Set.eq_univ_of_forall h)
  obtain ⟨k₀, hk₀⟩ := hex
  have hmax := max_apply_single_neg_single_eq_one_of_mem_closure_lpOne hh k₀
  have hzero (s : ℝ) :
      (∑' k : I, ε k.1 * (s • lp.single (E := fun _ : ℕ ↦ ℝ) 1 k₀ (1 : ℝ)) k.1) = 0 := by
    have hpt : ∀ k : I,
        ε k.1 * (s • lp.single (E := fun _ : ℕ ↦ ℝ) 1 k₀ (1 : ℝ)) k.1 = 0 := fun k ↦ by
      have hne : k.1 ≠ k₀ := fun heq ↦ hk₀ (heq ▸ k.2)
      simp [lp.coeFn_smul, lp.coeFn_single, Pi.single_eq_of_ne hne]
    simp only [hpt, tsum_zero]
  have hpos : (∑' k : I, ε k.1 * (lp.single (E := fun _ : ℕ ↦ ℝ) 1 k₀ (1 : ℝ)) k.1) = 0 := by
    simpa only [one_smul] using hzero 1
  have hneg : (∑' k : I, ε k.1 * (-lp.single (E := fun _ : ℕ ↦ ℝ) 1 k₀ (1 : ℝ)) k.1) = 0 := by
    simpa only [neg_one_smul] using hzero (-1)
  rw [hpos, hneg, max_self] at hmax
  norm_num at hmax

private lemma tendsto_norm_sub_norm_of_tendsto_coord {u : ℕ → lp (fun _ : ℕ ↦ ℝ) 1}
    {v x : lp (fun _ : ℕ ↦ ℝ) 1} (hcoord : ∀ k : ℕ, Tendsto (fun n ↦ u n k) atTop (𝓝 (v k))) :
    Tendsto (fun n : ℕ ↦ ‖x - u n‖ - ‖u n‖) atTop (𝓝 (‖x - v‖ - ‖v‖)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let tail (s : Finset ℕ) (f : lp (fun _ : ℕ ↦ ℝ) 1) : lp (fun _ : ℕ ↦ ℝ) 1 :=
    f - ∑ k ∈ s, lp.single 1 k (f k)
  have hnorm_split (s : Finset ℕ) (f : lp (fun _ : ℕ ↦ ℝ) 1) :
      ‖f‖ = (∑ k ∈ s, |f k|) + ‖tail s f‖ := by
    have hs := lp.norm_compl_sum_single (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal) f s
    simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] at hs
    change ‖tail s f‖ = ‖f‖ - ∑ k ∈ s, |f k| at hs
    linarith
  have htail_sub (s : Finset ℕ) (f g : lp (fun _ : ℕ ↦ ℝ) 1) :
      tail s (f - g) = tail s f - tail s g := by
    ext k
    simp [tail, lp.coeFn_single]
    ring
  have hdiff_split (s : Finset ℕ) (y : lp (fun _ : ℕ ↦ ℝ) 1) :
      (‖x - y‖ - ‖y‖) - ∑ k ∈ s, (|x k - y k| - |y k|) =
        ‖tail s x - tail s y‖ - ‖tail s y‖ := by
    rw [hnorm_split s (x - y), hnorm_split s y, htail_sub s x y]
    simp only [lp.coeFn_sub, Pi.sub_apply, Finset.sum_sub_distrib]
    ring
  have hhasSum := (lp.hasSum_single (p := 1) (by simp) x).tendsto_sum_nat
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hhasSum (ε / 4) (by linarith)
  have htail_x : ‖tail (Finset.range N) x‖ < ε / 4 := by
    have hN' := hN N le_rfl
    rwa [dist_comm, dist_eq_norm] at hN'
  let S (y : lp (fun _ : ℕ ↦ ℝ) 1) : ℝ := ∑ k ∈ Finset.range N, (|x k - y k| - |y k|)
  have hS_lim : Tendsto (fun n ↦ S (u n)) atTop (𝓝 (S v)) := by
    refine tendsto_finsetSum _ fun k _ ↦ ?_
    exact ((tendsto_const_nhds.sub (hcoord k)).abs).sub (hcoord k).abs
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hS_lim (ε / 2) (by linarith)
  refine ⟨M, fun n hn ↦ ?_⟩
  have hSn : |S (u n) - S v| < ε / 2 := by simpa [Real.dist_eq] using hM n hn
  have htail_un : |(‖x - u n‖ - ‖u n‖) - S (u n)| ≤ ‖tail (Finset.range N) x‖ := by
    rw [hdiff_split (Finset.range N) (u n), abs_sub_comm]
    simpa only [sub_sub_cancel, norm_sub_rev] using
      abs_norm_sub_norm_le (tail (Finset.range N) (u n))
        (tail (Finset.range N) (u n) - tail (Finset.range N) x)
  have htail_v : |(‖x - v‖ - ‖v‖) - S v| ≤ ‖tail (Finset.range N) x‖ := by
    rw [hdiff_split (Finset.range N) v, abs_sub_comm]
    simpa only [sub_sub_cancel, norm_sub_rev] using
      abs_norm_sub_norm_le (tail (Finset.range N) v)
        (tail (Finset.range N) v - tail (Finset.range N) x)
  rw [Real.dist_eq]
  calc |(‖x - u n‖ - ‖u n‖) - (‖x - v‖ - ‖v‖)|
      = |((‖x - u n‖ - ‖u n‖) - S (u n)) - ((‖x - v‖ - ‖v‖) - S v) + (S (u n) - S v)| := by
          ring_nf
    _ ≤ |(‖x - u n‖ - ‖u n‖) - S (u n)| + |(‖x - v‖ - ‖v‖) - S v| + |S (u n) - S v| := by
          linarith [abs_add_le (((‖x - u n‖ - ‖u n‖) - S (u n)) - ((‖x - v‖ - ‖v‖) - S v))
            (S (u n) - S v), abs_sub ((‖x - u n‖ - ‖u n‖) - S (u n)) ((‖x - v‖ - ‖v‖) - S v)]
    _ < ε / 4 + ε / 4 + ε / 2 := by linarith
    _ = ε := by ring

/-- Every metric functional on the closed unit ball of $\ell_1$ is internal. -/
theorem closure_range_metricInternalMap_closedBall_lpOne_eq_range
    (b : Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) :
    closure (Set.range (Metric.metricInternalMap b)) = Set.range (Metric.metricInternalMap b) := by
  apply Subset.antisymm _ subset_closure
  intro h hh
  have hsep_lp : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 1) :=
    lp.separableSpace (by simp)
  have hmet : TopologicalSpace.MetrizableSpace (Metric.MetricCompactification b) :=
    Metric.metrizableSpace_metricCompactification b
  let emb : Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 → Metric.MetricCompactification b :=
    fun w ↦ ⟨Metric.metricInternalMap b w, subset_closure ⟨w, rfl⟩⟩
  have hmem_cl : (⟨h, hh⟩ : Metric.MetricCompactification b) ∈ closure (Set.range emb) := by
    rw [_root_.mem_closure_iff]
    intro U hU hmemU
    rcases isOpen_induced_iff.mp hU with ⟨V, hV, rfl⟩
    rcases _root_.mem_closure_iff.mp hh V hV hmemU with ⟨_, hVmem, w, rfl⟩
    exact ⟨emb w, hVmem, w, rfl⟩
  obtain ⟨s, hs_mem, hs_lim⟩ := mem_closure_iff_seq_limit.mp hmem_cl
  choose w hw using hs_mem
  have hpt : ∀ x : Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1,
      Tendsto (fun n ↦ Metric.metricInternalMap b (w n) x) atTop (𝓝 (h x)) := fun x ↦ by
    have hsub := ((continuous_apply x).comp continuous_subtype_val).continuousAt.tendsto.comp
      hs_lim
    exact hsub.congr fun n ↦ (congrFun (congrArg Subtype.val (hw n)) x).symm
  let uIcc : ℕ → (ℕ → Set.Icc (-1 : ℝ) 1) := fun n k ↦
    ⟨(w n).1 k, abs_le.mp <| by
      have hk : |(w n).1 k| ≤ ‖(w n).1‖ := by
        simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm (by simp) (w n).1 k
      exact hk.trans (mem_closedBall_zero_iff.mp (w n).2)⟩
  obtain ⟨vIcc, φ, hφ, hv_lim⟩ := SeqCompactSpace.tendsto_subseq uIcc
  let v : ℕ → ℝ := fun k ↦ (vIcc k).1
  have hcoord : ∀ k : ℕ, Tendsto (fun n ↦ (w (φ n)).1 k) atTop (𝓝 (v k)) := fun k ↦
    (continuous_subtype_val.continuousAt.tendsto.comp
      ((continuous_apply k).continuousAt.tendsto.comp hv_lim))
  have hsum_le : ∀ s : Finset ℕ, ∑ k ∈ s, |v k| ≤ 1 := fun s ↦ by
    refine le_of_tendsto (tendsto_finsetSum s fun k _ ↦ (hcoord k).abs)
      (Eventually.of_forall fun n ↦ ?_)
    have hle : ∑ k ∈ s, |(w (φ n)).1 k| ≤ ‖(w (φ n)).1‖ := by
      simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using
        lp.sum_rpow_le_norm_rpow (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal) (w (φ n)).1 s
    exact hle.trans (mem_closedBall_zero_iff.mp (w (φ n)).2)
  have hv_sum : Summable (fun k : ℕ ↦ |v k|) :=
    summable_of_sum_le (fun k ↦ abs_nonneg (v k)) hsum_le
  have hv_mem : Memℓp v 1 :=
    memℓp_gen (by simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using hv_sum)
  let v_lp : lp (fun _ : ℕ ↦ ℝ) 1 := ⟨v, hv_mem⟩
  have hv_norm : ‖v_lp‖ ≤ 1 := by
    refine lp.norm_le_of_forall_sum_le (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal) zero_le_one
      fun s ↦ ?_
    simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using hsum_le s
  let v_ball : Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 :=
    ⟨v_lp, mem_closedBall_zero_iff.mpr hv_norm⟩
  refine ⟨v_ball, funext fun x ↦ ?_⟩
  have hx_lim := tendsto_norm_sub_norm_of_tendsto_coord (v := v_lp) (x := x.1) hcoord
  have hb_lim := tendsto_norm_sub_norm_of_tendsto_coord (v := v_lp) (x := b.1) hcoord
  have hlim_sub : Tendsto (fun n ↦ Metric.metricInternalMap b (w (φ n)) x) atTop
      (𝓝 (Metric.metricInternalMap b v_ball x)) := by
    have hsub : Tendsto (fun n ↦ Metric.metricInternalMap b (w (φ n)) x) atTop
        (𝓝 ((‖x.1 - v_lp‖ - ‖v_lp‖) - (‖b.1 - v_lp‖ - ‖v_lp‖))) :=
      (hx_lim.sub hb_lim).congr fun n ↦ by
        simp only [Metric.metricInternalMap_apply, Subtype.dist_eq, dist_eq_norm]
        ring
    rwa [show (‖x.1 - v_lp‖ - ‖v_lp‖) - (‖b.1 - v_lp‖ - ‖v_lp‖) =
        Metric.metricInternalMap b v_ball x by
      simp only [Metric.metricInternalMap_apply, Subtype.dist_eq, dist_eq_norm, v_ball]
      ring] at hsub
  exact (tendsto_nhds_unique ((hpt x).comp hφ.tendsto_atTop) hlim_sub).symm

end LpExamples

/-! ### Linear metric functionals on $\ell_1$ and Proposition 3.11 ($d$-weak $\implies$ strong) -/

section LpOneDWeakStrong

private lemma summable_sign_mul_lpOne (ε : ℕ → ℝ) (hε : ∀ k, ε k = 1 ∨ ε k = -1)
    (x : lp (fun _ : ℕ ↦ ℝ) 1) : Summable (fun k : ℕ ↦ ε k * x k) := by
  have hp1 : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by simp
  have hx : Summable (fun k : ℕ ↦ |x k|) := by
    simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using
      (lp.memℓp x).summable hp1
  refine hx.of_norm_bounded fun k ↦ ?_
  have h1 : |ε k| = 1 := by
    rcases hε k with h | h <;> simp [h]
  rw [Real.norm_eq_abs, abs_mul, h1, one_mul]

private lemma finset_sum_single_lpOne_apply (s : Finset ℕ) (f : ℕ → ℝ) (k : ℕ) :
    (∑ b ∈ s, lp.single (E := fun _ : ℕ ↦ ℝ) 1 b (f b)) k = if k ∈ s then f k else 0 := by
  simp only [lp.coeFn_sum, lp.coeFn_single, Finset.sum_apply]
  split_ifs with hk
  · refine (Finset.sum_eq_single k (fun b _ hbk ↦ ?_) (fun h ↦ (h hk).elim)).trans ?_
    · simp [Pi.single_eq_of_ne hbk.symm]
    · simp
  · refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hbk : k ≠ b := fun h ↦ hk (h ▸ hb)
    simp [Pi.single_eq_of_ne hbk]

private lemma norm_eq_sum_add_norm_sub_single_lpOne (s : Finset ℕ) (y : lp (fun _ : ℕ ↦ ℝ) 1) :
    ‖y‖ = (∑ k ∈ s, |y k|) + ‖y - ∑ k ∈ s, lp.single 1 k (y k)‖ := by
  have hp1 : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by simp
  have hs := lp.norm_compl_sum_single hp1 y s
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] at hs
  linarith

/-- Every full sign sequence $\varepsilon : \mathbb{N} \to \{-1, 1\}$ generates a linear metric
functional $x \mapsto \sum_{k=0}^\infty \varepsilon(k) x(k)$ in the metric compactification of
$\ell_1$. -/
theorem tsum_sign_mem_closure_range_metricInternalMap_lpOne
    (ε : ℕ → ℝ) (hε : ∀ k : ℕ, ε k = 1 ∨ ε k = -1) :
    (fun x : lp (fun _ : ℕ ↦ ℝ) 1 ↦ ∑' k : ℕ, ε k * x k) ∈
      closure (Set.range (Metric.metricInternalMap (0 : lp (fun _ : ℕ ↦ ℝ) 1))) := by
  let w : ℕ → lp (fun _ : ℕ ↦ ℝ) 1 := fun N ↦
    ∑ k ∈ Finset.range N, lp.single 1 k (-(N : ℝ) * ε k)
  refine mem_closure_range_metricInternalMap_of_tendsto (l := atTop) (w := w) fun x ↦ ?_
  have hw_apply (N k : ℕ) : (w N) k = if k < N then -(N : ℝ) * ε k else 0 := by
    simpa only [Finset.mem_range] using
      finset_sum_single_lpOne_apply (Finset.range N) (fun _ ↦ -(N : ℝ) * ε _) k
  have hw_norm (N : ℕ) : ‖w N‖ = (N : ℝ) * N := by
    have hcompl : w N - ∑ k ∈ Finset.range N, lp.single 1 k ((w N) k) = 0 := by
      ext k
      simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_zero, Pi.zero_apply, sub_eq_zero,
        finset_sum_single_lpOne_apply, Finset.mem_range, hw_apply N k]
      split_ifs <;> rfl
    have hsplit := norm_eq_sum_add_norm_sub_single_lpOne (Finset.range N) (w N)
    rw [hcompl, norm_zero, add_zero] at hsplit
    have hsum_eq : ∑ k ∈ Finset.range N, |(w N) k| = (N : ℝ) * N := by
      calc ∑ k ∈ Finset.range N, |(w N) k|
          = ∑ _k ∈ Finset.range N, (N : ℝ) := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              rw [hw_apply N k, ite_eq_left (Finset.mem_range.mp hk),
                abs_mul, abs_neg, Nat.abs_cast]
              rcases hε k with h | h <;> simp [h]
        _ = (N : ℝ) * N := by simp
    linarith
  let tail : ℕ → lp (fun _ : ℕ ↦ ℝ) 1 := fun N ↦ x - ∑ k ∈ Finset.range N, lp.single 1 k (x k)
  have htail_lim : Tendsto (fun N ↦ ‖tail N‖) atTop (𝓝 0) := by
    have hsum := (lp.hasSum_single (p := 1) (by simp) x).tendsto_sum_nat
    simpa only [tail, dist_comm, dist_eq_norm, norm_sub_rev, sub_self, norm_zero] using
      (tendsto_const_nhds (x := x)).dist hsum
  have hseries_lim :
      Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ε k * x k) atTop (𝓝 (∑' k, ε k * x k)) :=
    (summable_sign_mul_lpOne ε hε x).hasSum.tendsto_sum_nat
  have hsum_lim :
      Tendsto (fun N ↦ (∑ k ∈ Finset.range N, ε k * x k) + ‖tail N‖) atTop
        (𝓝 (∑' k, ε k * x k)) := by
    simpa only [add_zero] using hseries_lim.add htail_lim
  refine hsum_lim.congr' ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ‖x‖
  filter_upwards [eventually_ge_atTop N₀] with N hN
  have hNgt : ‖x‖ < (N : ℝ) := hN₀.trans_le (by exact_mod_cast hN)
  have hxw_compl :
      (x - w N) - ∑ k ∈ Finset.range N, lp.single 1 k ((x - w N) k) = tail N := by
    ext k
    simp only [tail, lp.coeFn_sub, Pi.sub_apply, finset_sum_single_lpOne_apply, Finset.mem_range,
      hw_apply N k]
    split_ifs <;> ring
  have hsplit := norm_eq_sum_add_norm_sub_single_lpOne (Finset.range N) (x - w N)
  rw [hxw_compl] at hsplit
  have hterm : ∑ k ∈ Finset.range N, |(x - w N) k| =
      (N : ℝ) * N + ∑ k ∈ Finset.range N, ε k * x k := by
    have hcongr : ∑ k ∈ Finset.range N, |(x - w N) k| =
        ∑ k ∈ Finset.range N, ((N : ℝ) + ε k * x k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hklt : k < N := Finset.mem_range.mp hk
      have hxk : |x k| < (N : ℝ) := by
        have hle : |x k| ≤ ‖x‖ := by
          simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm (p := 1) one_ne_zero x k
        exact hle.trans_lt hNgt
      have hval : (x - w N) k = (N : ℝ) * ε k + x k := by
        rw [lp.coeFn_sub, Pi.sub_apply, hw_apply N k, ite_eq_left hklt]
        ring
      rw [hval]
      rcases hε k with h | h
      · rw [h, mul_one, one_mul, abs_of_nonneg (by linarith [(abs_lt.mp hxk).1])]
      · rw [h, mul_neg_one, neg_one_mul, show -(N : ℝ) + x k = -((N : ℝ) + -x k) by ring,
          abs_neg, abs_of_nonneg (by linarith [(abs_lt.mp hxk).2])]
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hnorm_xw : ‖x - w N‖ = (N : ℝ) * N + ∑ k ∈ Finset.range N, ε k * x k + ‖tail N‖ := by
    linarith
  simp only [Metric.metricInternalMap_apply, dist_eq_norm, zero_sub, norm_neg, hnorm_xw, hw_norm N]
  ring

private lemma tendsto_of_ereal_le_liminf_and_neg {u : ℕ → ℝ} {c : ℝ}
    (h1 : (c : EReal) ≤ Filter.liminf (fun n ↦ (u n : EReal)) Filter.atTop)
    (h2 : ((-c : ℝ) : EReal) ≤ Filter.liminf (fun n ↦ ((-u n : ℝ) : EReal)) Filter.atTop) :
    Tendsto u Filter.atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hlt1 : ((c - δ : ℝ) : EReal) < Filter.liminf (fun n ↦ (u n : EReal)) Filter.atTop :=
    (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le h1
  have hev1 : ∀ᶠ n in Filter.atTop, c - δ < u n := by
    filter_upwards [Filter.eventually_lt_of_lt_liminf hlt1] with n hn
    exact EReal.coe_lt_coe_iff.mp hn
  have hlt2 : ((-c - δ : ℝ) : EReal) <
      Filter.liminf (fun n ↦ ((-u n : ℝ) : EReal)) Filter.atTop :=
    (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le h2
  have hev2 : ∀ᶠ n in Filter.atTop, u n < c + δ := by
    filter_upwards [Filter.eventually_lt_of_lt_liminf hlt2] with n hn
    have hn' := EReal.coe_lt_coe_iff.mp hn
    linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev1.and hev2)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(hN n hn).1], by linarith [(hN n hn).2]⟩

private lemma tendsto_tsum_sign_of_dWeakTendsto_lpOne
    {y : ℕ → lp (fun _ : ℕ ↦ ℝ) 1} {z : lp (fun _ : ℕ ↦ ℝ) 1}
    (hy : DWeakTendsto y z) (ε : ℕ → ℝ) (hε : ∀ k, ε k = 1 ∨ ε k = -1) :
    Tendsto (fun n ↦ ∑' k : ℕ, ε k * y n k) atTop (𝓝 (∑' k : ℕ, ε k * z k)) := by
  have hε_neg : ∀ k, (-ε k) = 1 ∨ (-ε k) = -1 := fun k ↦ by
    rcases hε k with h | h <;> simp [h]
  have hmem1 := tsum_sign_mem_closure_range_metricInternalMap_lpOne ε hε
  have hmem2 := tsum_sign_mem_closure_range_metricInternalMap_lpOne (fun k ↦ -ε k) hε_neg
  have h1 := dWeakTendstoAt_iff.mp (dWeakTendsto_iff.mp hy 0) _ hmem1
  have h2 := dWeakTendstoAt_iff.mp (dWeakTendsto_iff.mp hy 0) _ hmem2
  have heq_neg (x : lp (fun _ : ℕ ↦ ℝ) 1) :
      (∑' k : ℕ, (-ε k) * x k) = -(∑' k : ℕ, ε k * x k) := by
    simp_rw [neg_mul, tsum_neg]
  simp only [heq_neg] at h2
  exact tendsto_of_ereal_le_liminf_and_neg h1 h2

private lemma tendsto_coord_of_dWeakTendsto_lpOne
    {y : ℕ → lp (fun _ : ℕ ↦ ℝ) 1} {z : lp (fun _ : ℕ ↦ ℝ) 1}
    (hy : DWeakTendsto y z) (k : ℕ) :
    Tendsto (fun n ↦ y n k) atTop (𝓝 (z k)) := by
  let ε₁ : ℕ → ℝ := fun _ ↦ 1
  let ε₂ : ℕ → ℝ := fun m ↦ if m = k then -1 else 1
  have hε₁ : ∀ m, ε₁ m = 1 ∨ ε₁ m = -1 := fun _ ↦ Or.inl rfl
  have hε₂ : ∀ m, ε₂ m = 1 ∨ ε₂ m = -1 := fun m ↦ by
    dsimp [ε₂]; split_ifs <;> simp
  have ht1 := tendsto_tsum_sign_of_dWeakTendsto_lpOne hy ε₁ hε₁
  have ht2 := tendsto_tsum_sign_of_dWeakTendsto_lpOne hy ε₂ hε₂
  have hsub := ((ht1.sub ht2).div_const 2)
  have hdiff (x : lp (fun _ : ℕ ↦ ℝ) 1) :
      ((∑' m, ε₁ m * x m) - ∑' m, ε₂ m * x m) / 2 = x k := by
    rw [← (summable_sign_mul_lpOne ε₁ hε₁ x).tsum_sub (summable_sign_mul_lpOne ε₂ hε₂ x)]
    have hpt (m : ℕ) : ε₁ m * x m - ε₂ m * x m = if m = k then 2 * x k else 0 := by
      dsimp [ε₁, ε₂]
      split_ifs with hmk
      · subst hmk; ring
      · ring
    simp_rw [hpt, tsum_ite_eq]
    ring
  simpa only [hdiff] using hsub

private lemma gliding_hump_block_lower_bound {δ : ℝ} (f : lp (fun _ : ℕ ↦ ℝ) 1)
    {L R : ℕ} (hLR : L ≤ R) (hnorm : δ ≤ ‖f‖)
    (hhead : ∑ k ∈ Finset.range L, |f k| < δ / 8)
    (htail : ∑' k : ℕ, |f (k + R)| < δ / 8)
    {ε : ℕ → ℝ} (hε : ∀ k, ε k = 1 ∨ ε k = -1)
    {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hblock : ∀ k, L ≤ k → k < R → ε k * f k = s * |f k|) :
    δ / 2 < |∑' k : ℕ, ε k * f k| := by
  have hp1 : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by simp
  have hf_abs : Summable (fun k : ℕ ↦ |f k|) := by
    simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using
      (lp.memℓp f).summable hp1
  have hf_sum : Summable (fun k : ℕ ↦ ε k * f k) := summable_sign_mul_lpOne ε hε f
  have hf_norm : ‖f‖ = (∑ k ∈ Finset.range L, |f k|) +
      (∑ k ∈ Finset.Ico L R, |f k|) + ∑' k : ℕ, |f (k + R)| := by
    have hnorm' : ‖f‖ = ∑' k : ℕ, |f k| := by
      simpa only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one, Real.norm_eq_abs] using
        lp.norm_eq_tsum_rpow hp1 f
    rw [hnorm', ← hf_abs.sum_add_tsum_nat_add R, ← Finset.sum_range_add_sum_Ico _ hLR]
  have hmid_gt : 3 * δ / 4 < ∑ k ∈ Finset.Ico L R, |f k| := by linarith
  have htsum_split : (∑' k : ℕ, ε k * f k) =
      (∑ k ∈ Finset.range L, ε k * f k) +
      (∑ k ∈ Finset.Ico L R, ε k * f k) +
      ∑' k : ℕ, ε (k + R) * f (k + R) := by
    rw [← hf_sum.sum_add_tsum_nat_add R, ← Finset.sum_range_add_sum_Ico _ hLR]
  have hmid_val : ∑ k ∈ Finset.Ico L R, ε k * f k = s * ∑ k ∈ Finset.Ico L R, |f k| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    exact hblock k hk.1 hk.2
  have hhead_abs : |∑ k ∈ Finset.range L, ε k * f k| < δ / 8 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
    have hcongr : ∑ k ∈ Finset.range L, |ε k * f k| = ∑ k ∈ Finset.range L, |f k| := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [abs_mul]
      rcases hε k with h | h <;> simp [h]
    rw [hcongr]
    exact hhead
  have htail_abs : |∑' k : ℕ, ε (k + R) * f (k + R)| < δ / 8 := by
    have hs1 : Summable (fun k : ℕ ↦ ε (k + R) * f (k + R)) :=
      (summable_nat_add_iff R).mpr (by simpa only [add_comm] using hf_sum)
    have hle : |∑' k : ℕ, ε (k + R) * f (k + R)| ≤ ∑' k : ℕ, |f (k + R)| := by
      refine (norm_tsum_le_tsum_norm (hs1.norm)).trans_eq ?_
      refine tsum_congr fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      rcases hε (k + R) with h | h <;> simp [h]
    exact hle.trans_lt htail
  have hmid_abs : |∑ k ∈ Finset.Ico L R, ε k * f k| = ∑ k ∈ Finset.Ico L R, |f k| := by
    rw [hmid_val, abs_mul]
    have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [hs1, one_mul, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  have hlow : |∑ k ∈ Finset.Ico L R, ε k * f k| -
      (|∑ k ∈ Finset.range L, ε k * f k| + |∑' k : ℕ, ε (k + R) * f (k + R)|) ≤
      |∑' k : ℕ, ε k * f k| := by
    rw [htsum_split]
    have h1 := abs_sub_abs_le_abs_add
      (∑ k ∈ Finset.Ico L R, ε k * f k)
      ((∑ k ∈ Finset.range L, ε k * f k) + ∑' k : ℕ, ε (k + R) * f (k + R))
    have h2 : |(∑ k ∈ Finset.range L, ε k * f k) + ∑' k : ℕ, ε (k + R) * f (k + R)| ≤
        |∑ k ∈ Finset.range L, ε k * f k| + |∑' k : ℕ, ε (k + R) * f (k + R)| := abs_add_le _ _
    have hsum_re : (∑ k ∈ Finset.range L, ε k * f k) +
        (∑ k ∈ Finset.Ico L R, ε k * f k) +
        ∑' k : ℕ, ε (k + R) * f (k + R) =
        (∑ k ∈ Finset.Ico L R, ε k * f k) +
        ((∑ k ∈ Finset.range L, ε k * f k) + ∑' k : ℕ, ε (k + R) * f (k + R)) := by ring
    rw [hsum_re]
    linarith [h1]
  rw [hmid_abs] at hlow
  linarith

/-- Every $d$-weakly convergent sequence in $\ell_1$ converges strongly, proved via Beauzamy's
gliding-hump construction tested against the linear metric functionals
`tsum_sign_mem_closure_range_metricInternalMap_lpOne`. -/
theorem tendsto_of_dWeakTendsto_lpOne {y : ℕ → lp (fun _ : ℕ ↦ ℝ) 1} {z : lp (fun _ : ℕ ↦ ℝ) 1}
    (hy : DWeakTendsto y z) : Tendsto y atTop (𝓝 z) := by
  by_contra hnot
  let x : ℕ → lp (fun _ : ℕ ↦ ℝ) 1 := fun n ↦ y n - z
  have hx_not : ¬ Tendsto x atTop (𝓝 0) := by
    intro h0
    apply hnot
    simpa only [x, sub_add_cancel, zero_add] using h0.add (tendsto_const_nhds (x := z))
  rw [Metric.tendsto_atTop] at hx_not
  push Not at hx_not
  obtain ⟨δ, hδ, hfreq⟩ := hx_not
  have hcoord (k : ℕ) : Tendsto (fun n ↦ x n k) atTop (𝓝 0) := by
    simpa only [x, lp.coeFn_sub, Pi.sub_apply, sub_self] using
      (tendsto_coord_of_dWeakTendsto_lpOne hy k).sub_const (z k)
  have hp1 : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by simp
  have htail_exists (f : lp (fun _ : ℕ ↦ ℝ) 1) (M : ℕ) :
      ∃ M' > M, (∑' k : ℕ, |f (k + M')|) < δ / 8 := by
    have hf : Summable (fun k : ℕ ↦ |f k|) := by
      simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using
        (lp.memℓp f).summable hp1
    have hrem : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, |f (k + N)|) atTop (𝓝 0) := by
      have hsub : Tendsto (fun N : ℕ ↦ (∑' k, |f k|) - ∑ k ∈ Finset.range N, |f k|)
          atTop (𝓝 0) := by
        simpa only [sub_self] using
          (tendsto_const_nhds (x := ∑' k : ℕ, |f k|)).sub hf.hasSum.tendsto_sum_nat
      refine hsub.congr fun N ↦ ?_
      have hs := hf.sum_add_tsum_nat_add N
      have hcong : (∑' k : ℕ, |f (k + N)|) = ∑' k : ℕ, |f (N + k)| :=
        tsum_congr fun k ↦ by rw [add_comm]
      linarith
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hrem (δ / 8) (by positivity))
    refine ⟨max N (M + 1), by omega, ?_⟩
    have hN' := hN (max N (M + 1)) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _)] at hN'
    exact hN'
  have hnext_n (n M : ℕ) :
      ∃ n' > n, δ ≤ ‖x n'‖ ∧ ∑ k ∈ Finset.range M, |x n' k| < δ / 8 := by
    have hsum_lim : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range M, |x m k|) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.range M) fun k _ ↦ (hcoord k).abs
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hsum_lim (δ / 8) (by positivity)
    obtain ⟨n', hn'1, hn'2⟩ := hfreq (max N₁ (n + 1))
    refine ⟨n', by omega, ?_, ?_⟩
    · simpa only [dist_zero_right] using hn'2
    · have hN1' := hN₁ n' (le_trans (le_max_left _ _) hn'1)
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at hN1'
      exact hN1'
  choose nextM hnextM_gt hnextM_tail using fun (p : ℕ × ℕ) ↦ htail_exists (x p.1) p.2
  choose nextN hnextN_gt hnextN_norm hnextN_head using fun (p : ℕ × ℕ) ↦ hnext_n p.1 p.2
  obtain ⟨n₀, _, hn₀⟩ := hfreq 0
  have hn₀' : δ ≤ ‖x n₀‖ := by simpa only [dist_zero_right] using hn₀
  let seq : ℕ → ℕ × ℕ := Nat.rec (n₀, nextM (n₀, 0)) fun _ nm ↦
    let n' := nextN (nm.1, nm.2)
    (n', nextM (n', nm.2))
  let np : ℕ → ℕ := fun p ↦ (seq p).1
  let M : ℕ → ℕ := fun p ↦ (seq p).2
  have hM_gt (p : ℕ) : (if p = 0 then 0 else M (p - 1)) < M p := by
    cases p with
    | zero => exact hnextM_gt (n₀, 0)
    | succ p => exact hnextM_gt (np (p + 1), M p)
  have hM_strictMono : StrictMono M := by
    refine strictMono_nat_of_lt_succ fun p ↦ ?_
    simpa only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel] using hM_gt (p + 1)
  have hM_ge (p : ℕ) : p < M p := by
    induction p with
    | zero => exact hM_gt 0
    | succ p ih => exact Nat.lt_of_le_of_lt ih (hM_strictMono (Nat.lt_succ_self p))
  have hnp_norm (p : ℕ) : δ ≤ ‖x (np p)‖ := by
    cases p with
    | zero => exact hn₀'
    | succ p => exact hnextN_norm (np p, M p)
  have hnp_head (p : ℕ) :
      ∑ k ∈ Finset.range (if p = 0 then 0 else M (p - 1)), |x (np p) k| < δ / 8 := by
    cases p with
    | zero =>
      simp only [↓reduceIte, Finset.range_zero, Finset.sum_empty]
      positivity
    | succ p => exact hnextN_head (np p, M p)
  have hnp_tail (p : ℕ) : ∑' k : ℕ, |x (np p) (k + M p)| < δ / 8 := by
    cases p with
    | zero => exact hnextM_tail (n₀, 0)
    | succ p => exact hnextM_tail (np (p + 1), M p)
  classical
  let block (k : ℕ) : ℕ := Nat.find (⟨k, hM_ge k⟩ : ∃ p, k < M p)
  have hblock_spec (k : ℕ) : k < M (block k) := Nat.find_spec (⟨k, hM_ge k⟩ : ∃ p, k < M p)
  have hblock_eq (p k : ℕ) (hk1 : (if p = 0 then 0 else M (p - 1)) ≤ k) (hk2 : k < M p) :
      block k = p := by
    refine le_antisymm (Nat.find_min' _ hk2) ?_
    by_contra hlt
    push Not at hlt
    have hlt' : block k ≤ p - 1 := by omega
    have hle : M (block k) ≤ M (p - 1) := hM_strictMono.monotone hlt'
    cases p with
    | zero => omega
    | succ p =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel] at hk1
      exact absurd (hblock_spec k) (not_lt.mpr (hle.trans hk1))
  let ε : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ (block k) * if 0 ≤ x (np (block k)) k then 1 else -1
  have hε : ∀ k, ε k = 1 ∨ ε k = -1 := fun k ↦ by
    dsimp [ε]
    rcases neg_one_pow_eq_or ℝ (block k) with h1 | h1 <;> split_ifs <;> simp [h1]
  have hy_lim := tendsto_tsum_sign_of_dWeakTendsto_lpOne hy ε hε
  have hx_lim : Tendsto (fun n ↦ ∑' k : ℕ, ε k * x n k) atTop (𝓝 0) := by
    have hsub := hy_lim.sub_const (∑' k : ℕ, ε k * z k)
    rw [sub_self] at hsub
    refine hsub.congr fun n ↦ ?_
    have heq : (∑' k, ε k * y n k) - ∑' k, ε k * z k = ∑' k, ε k * x n k := by
      rw [← (summable_sign_mul_lpOne ε hε (y n)).tsum_sub (summable_sign_mul_lpOne ε hε z)]
      refine tsum_congr fun k ↦ ?_
      simp only [x, lp.coeFn_sub, Pi.sub_apply]
      ring
    exact heq
  have hnp_mono : StrictMono np := strictMono_nat_of_lt_succ fun p ↦ hnextN_gt (np p, M p)
  have hx_sub_lim : Tendsto (fun p ↦ ∑' k : ℕ, ε k * x (np p) k) atTop (𝓝 0) :=
    hx_lim.comp hnp_mono.tendsto_atTop
  obtain ⟨P, hP⟩ := Metric.tendsto_atTop.mp hx_sub_lim (δ / 2) (by positivity)
  have hP0 := hP P le_rfl
  rw [Real.dist_eq, sub_zero] at hP0
  have hgt := gliding_hump_block_lower_bound (x (np P)) (hM_gt P).le (hnp_norm P)
    (hnp_head P) (hnp_tail P) hε (neg_one_pow_eq_or ℝ P) fun k hk1 hk2 ↦ by
      dsimp [ε]
      rw [hblock_eq P k hk1 hk2]
      split_ifs with hxk
      · rw [abs_of_nonneg hxk]; ring
      · rw [abs_of_neg (not_le.mp hxk)]; ring
  linarith

end LpOneDWeakStrong

end Papers.arxiv_2506_04154
