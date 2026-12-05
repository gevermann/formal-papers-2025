module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianjun Jin, "Generalized Hilbert matrix
   operators acting on weighted sequence spaces", arXiv:2504.19743,
   https://arxiv.org/abs/2504.19743. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19743.OperatorDefs

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Upper Bound and Well-Definedness of $H_\mu^{\alpha,\beta}$ on Weighted $\ell^p$ Spaces

This module formalizes Section 3.1 (Proposition 3.1) of the paper:

* `WellDefinedGenHilbertLp`: series-convergence well-definedness predicate for
  $H_\mu^{\alpha,\beta}(a)(n)$ on $\ell_{w_1}^p$.
* `summable_majorantSeries_and_rpow_le` (`\label{ee-1}`, equation (3.3)): convergence of the
  majorant series $E_n(t)$ and the Hölder-type upper bound for $E_n(t)^p$.
* `summable_and_tsum_weightLp2_majorantSeries_rpow` (line 377): pointwise weighted $\ell_{w_2}^p$
  summation bound $\sum_{n=0}^\infty w_2(n) E_n(t)^p \le (1 - t)^{-(\beta + 1)(p - 1)}
  t^{-\beta - 1} \sum_{m=0}^\infty w_1(m) |a_m|^p$.
* `isBoundedWeightedLpOp_genHilbertOp` and `norm_genHilbertOp_le_constMeasLpReal`
  (**Proposition 3.1**): if $\mathcal{C}_\mu(\beta, p) < \infty$, then
  $H_\mu^{\alpha,\beta} : \ell_{w_1}^p \to \ell_{w_2}^p$ is well-defined and bounded with
  $\|H_\mu^{\alpha,\beta}\| \le \mathcal{C}_\mu(\beta, p)$.

## Source correspondence

* `GH-25-R-2-sub.tex`:
  - `\label{ee-1}` (equation (3.3)): `summable_majorantSeries_and_rpow_le`.
  - `\label{i}` (Proposition 3.1): `isBoundedWeightedLpOp_genHilbertOp`,
    `norm_genHilbertOp_le_constMeasLpReal`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2504_19743

/-- Series-convergence well-definedness predicate for $H_\mu^{\alpha,\beta}(a)(n)$ on
$\ell_{w_1}^p$: for every $a \in \ell_{w_1}^p$ and $n \in \mathbb{N}$, the series
$\sum_{m=0}^\infty \int_{(0,1)} k_{\alpha,\beta}(m, n) t^m (1 - t)^n a_m \, d\mu(t)$ converges. -/
def WellDefinedGenHilbertLp (μ : Measure ℝ) (α β : ℝ) (w₁ : ℕ → ℝ) (p : ℝ) : Prop :=
  ∀ a : ℕ → ℂ, MemWeightedSeqLp w₁ p a → ∀ n : ℕ, Summable (genHilbertTerm μ α β a n)

/-! ### Section 3.1: Upper bound and Proposition 3.1 -/

section UpperBound

private lemma gamma_add_nat_div_gamma_le {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Real.Gamma (x + (n : ℝ)) / Real.Gamma x ≤ (x + (n : ℝ)) ^ (n : ℝ) := by
  rw [Real.rpow_natCast]
  induction n with
  | zero =>
    simp [div_self (Real.Gamma_pos_of_pos hx).ne']
  | succ k ih =>
    have hxk_pos : 0 < x + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hstep : Real.Gamma (x + ((k + 1 : ℕ) : ℝ)) =
        (x + (k : ℝ)) * Real.Gamma (x + (k : ℝ)) := by
      have harg : x + ((k + 1 : ℕ) : ℝ) = (x + (k : ℝ)) + 1 := by push_cast; ring
      rw [harg, Real.Gamma_add_one hxk_pos.ne']
    rw [hstep, mul_div_assoc]
    have hk_le : x + (k : ℝ) ≤ x + ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hpow_le : (x + (k : ℝ)) ^ k ≤ (x + ((k + 1 : ℕ) : ℝ)) ^ k :=
      pow_le_pow_left₀ hxk_pos.le hk_le k
    calc
      (x + (k : ℝ)) * (Real.Gamma (x + (k : ℝ)) / Real.Gamma x)
        ≤ (x + ((k + 1 : ℕ) : ℝ)) * (x + ((k + 1 : ℕ) : ℝ)) ^ k :=
          mul_le_mul hk_le (ih.trans hpow_le)
            (div_nonneg (Real.Gamma_pos_of_pos hxk_pos).le (Real.Gamma_pos_of_pos hx).le)
            (by linarith)
      _ = (x + ((k + 1 : ℕ) : ℝ)) ^ (k + 1) := by rw [pow_succ']

private lemma exists_bound_kernel_mul_pochhammer_ratio {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hβα : -1 < β - α) (n : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C > 0, ∀ m : ℕ,
      genHilbertKernel α β m n * t ^ m * (1 - t) ^ n *
        pochhammerReal (m : ℝ) α * (pochhammerReal (m : ℝ) β)⁻¹ ≤ C := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have hnβα : 0 < (n : ℝ) + β - α + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hG_pos : 0 < Real.Gamma ((n : ℝ) + β - α + 1) := Real.Gamma_pos_of_pos hnβα
  have hlogt : Real.log t < 0 := Real.log_neg ht.1 ht.2
  have hbase_nn : ∀ k : ℕ, 0 ≤ ((k : ℝ) + β + (n : ℝ) + 1) ^ (n : ℝ) * t ^ k := fun k ↦
    mul_nonneg (Real.rpow_nonneg
      (by linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) n]) _)
      (pow_nonneg ht.1.le k)
  have hlim : Tendsto (fun m : ℕ ↦ ((m : ℝ) + β + (n : ℝ) + 1) ^ (n : ℝ) * t ^ m)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ (n : ℝ) * Real.exp (Real.log t * x)) atTop (𝓝 0) := by
      have h0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) (-Real.log t) (by linarith)
      refine h0.congr fun x ↦ ?_
      ring_nf
    have hshift : Tendsto (fun m : ℕ ↦ (m : ℝ) + β + (n : ℝ) + 1) atTop atTop :=
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add
        tendsto_const_nhds).atTop_add tendsto_const_nhds
    have hcomp := h1.comp hshift
    have hmul := hcomp.mul_const (Real.exp (-Real.log t * (β + (n : ℝ) + 1)))
    rw [zero_mul] at hmul
    refine hmul.congr fun m ↦ ?_
    simp only [Function.comp_apply]
    have htpow : t ^ m = Real.exp (Real.log t * (m : ℝ)) := by
      rw [← Real.rpow_natCast t m, Real.rpow_def_of_pos ht.1]
    rw [htpow, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  obtain ⟨N, hB⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  let C₀ : ℝ := max 1 (Finset.sup' (Finset.range (N + 1))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    fun m ↦ ((m : ℝ) + β + (n : ℝ) + 1) ^ (n : ℝ) * t ^ m)
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  refine ⟨C₀ * (1 - t) ^ n / Real.Gamma ((n : ℝ) + β - α + 1),
    div_pos (mul_pos hC₀_pos (pow_pos h1t n)) hG_pos, fun m ↦ ?_⟩
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hm1_pos : 0 < (m : ℝ) + 1 := by positivity
  have hmα_pos : 0 < (m : ℝ) + α + 1 := by linarith
  have hmβ_pos : 0 < (m : ℝ) + β + 1 := by linarith
  have hGamma_m1 : Real.Gamma ((m : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos hm1_pos).ne'
  have hGamma_mα : Real.Gamma ((m : ℝ) + α + 1) ≠ 0 := (Real.Gamma_pos_of_pos hmα_pos).ne'
  have hGamma_mβ : Real.Gamma ((m : ℝ) + β + 1) ≠ 0 := (Real.Gamma_pos_of_pos hmβ_pos).ne'
  have hker_eq : genHilbertKernel α β m n * t ^ m * (1 - t) ^ n *
      pochhammerReal (m : ℝ) α * (pochhammerReal (m : ℝ) β)⁻¹ =
      (Real.Gamma ((n : ℝ) + (m : ℝ) + β + 1) / Real.Gamma ((m : ℝ) + β + 1)) *
        t ^ m * ((1 - t) ^ n / Real.Gamma ((n : ℝ) + β - α + 1)) := by
    rw [genHilbertKernel_def, pochhammerReal_def, pochhammerReal_def]
    field_simp
  rw [hker_eq]
  have hpoch_le : Real.Gamma ((n : ℝ) + (m : ℝ) + β + 1) / Real.Gamma ((m : ℝ) + β + 1) ≤
      ((m : ℝ) + β + (n : ℝ) + 1) ^ (n : ℝ) := by
    have harg1 : (n : ℝ) + (m : ℝ) + β + 1 = ((m : ℝ) + β + 1) + (n : ℝ) := by ring
    have harg2 : (m : ℝ) + β + (n : ℝ) + 1 = ((m : ℝ) + β + 1) + (n : ℝ) := by ring
    rw [harg1, harg2]
    exact gamma_add_nat_div_gamma_le hmβ_pos n
  have hpoly_le : ((m : ℝ) + β + (n : ℝ) + 1) ^ (n : ℝ) * t ^ m ≤ C₀ := by
    by_cases hmN : N ≤ m
    · have hdist := hB m hmN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hbase_nn m)] at hdist
      exact hdist.le.trans (le_max_left 1 _)
    · push Not at hmN
      have hmem : m ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_lt hmN)
      exact (@Finset.le_sup' ℝ ℕ _ (Finset.range (N + 1))
        (fun k ↦ ((k : ℝ) + β + (n : ℝ) + 1) ^ (n : ℝ) * t ^ k) m hmem).trans
        (le_max_right 1 _)
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hpoch_le (pow_nonneg ht.1.le m))
    (div_nonneg (pow_nonneg h1t.le n) hG_pos.le)
  have h2 := mul_le_mul_of_nonneg_right hpoly_le (div_nonneg (pow_nonneg h1t.le n) hG_pos.le)
  linarith [show C₀ * ((1 - t) ^ n / Real.Gamma ((n : ℝ) + β - α + 1)) =
    C₀ * (1 - t) ^ n / Real.Gamma ((n : ℝ) + β - α + 1) by ring]

private lemma summable_kernel_mul_rpow_pochhammer {α β p : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hβα : -1 < β - α) {a : ℕ → ℂ} (ha : MemWeightedSeqLp (weightLp1 α β p) p a)
    (n : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Summable fun m : ℕ ↦
      genHilbertKernel α β m n * t ^ m * (1 - t) ^ n *
        ‖a m‖ ^ p * pochhammerReal (m : ℝ) α ^ (1 - p) := by
  obtain ⟨C, _, hbound⟩ := exists_bound_kernel_mul_pochhammer_ratio hα hβ hβα n ht
  refine (ha.mul_left C).of_nonneg_of_le (fun m ↦ ?_) fun m ↦ ?_
  · have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    exact mul_nonneg (mul_nonneg (kernelFactor_nonneg hα hβ hβα m n ht)
      (Real.rpow_nonneg (norm_nonneg _) _))
      (Real.rpow_nonneg (pochhammerReal_pos (by linarith) (by linarith)).le _)
  · have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hpα : 0 < pochhammerReal (m : ℝ) α := pochhammerReal_pos (by linarith) (by linarith)
    have hpβ : 0 < pochhammerReal (m : ℝ) β := pochhammerReal_pos (by linarith) (by linarith)
    have hsplit : pochhammerReal (m : ℝ) α ^ (1 - p) =
        pochhammerReal (m : ℝ) α * (pochhammerReal (m : ℝ) β)⁻¹ *
          (pochhammerReal (m : ℝ) α ^ (-p) * pochhammerReal (m : ℝ) β) := by
      have h1 : pochhammerReal (m : ℝ) α ^ (1 - p) =
          pochhammerReal (m : ℝ) α * pochhammerReal (m : ℝ) α ^ (-p) := by
        rw [sub_eq_add_neg, Real.rpow_add hpα, Real.rpow_one]
      rw [h1]
      field_simp [hpβ.ne']
    have hterm_eq : genHilbertKernel α β m n * t ^ m * (1 - t) ^ n *
        ‖a m‖ ^ p * pochhammerReal (m : ℝ) α ^ (1 - p) =
        (genHilbertKernel α β m n * t ^ m * (1 - t) ^ n *
          pochhammerReal (m : ℝ) α * (pochhammerReal (m : ℝ) β)⁻¹) *
          (weightLp1 α β p m * ‖a m‖ ^ p) := by
      rw [hsplit, weightLp1_def]
      ring
    rw [hterm_eq]
    exact mul_le_mul_of_nonneg_right (hbound m)
      (mul_nonneg (weightLp1_pos hα hβ p m).le (Real.rpow_nonneg (norm_nonneg _) _))

private lemma real_tsum_le_of_sum_range_le {f : ℕ → ℝ} (hf_nn : ∀ m, 0 ≤ f m)
    (hsumm : Summable f) {C : ℝ} (hC : ∀ N : ℕ, ∑ m ∈ Finset.range N, f m ≤ C) :
    ∑' m : ℕ, f m ≤ C := by
  refine hsumm.tsum_le_of_sum_le fun s ↦ ?_
  have hsub : s ⊆ Finset.range (s.sup id + 1) := fun m hm ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm))
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ hf_nn m).trans (hC _)

/-- **Equation `(\ref{ee-1})` and summability of $E_n(t)$**: for $1 \le p < \infty$,
$a \in \ell_{w_1}^p$, and $t \in (0, 1)$, the series $E_n(t)$ converges and satisfies
$$E_n(t)^p \le (1 - t)^{-(\beta + 1)(p - 1)} (n + \beta - \alpha + 1)_\alpha^{p - 1}
\sum_{m=0}^\infty k_{\alpha,\beta}(m, n) t^m (1 - t)^n \|a_m\|^p (m + 1)_\alpha^{1 - p}.$$ -/
theorem summable_majorantSeries_and_rpow_le {α β p : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hβα : -1 < β - α) (hp : 1 ≤ p) {a : ℕ → ℂ} (ha : MemWeightedSeqLp (weightLp1 α β p) p a)
    (n : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Summable (fun m : ℕ ↦ genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖) ∧
      majorantSeries α β a n t ^ p ≤
        (1 - t) ^ (-(β + 1) * (p - 1)) *
          pochhammerReal ((n : ℝ) + β - α) α ^ (p - 1) *
          ∑' m : ℕ, genHilbertKernel α β m n * t ^ m * (1 - t) ^ n *
            ‖a m‖ ^ p * pochhammerReal (m : ℝ) α ^ (1 - p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hnβα : 0 < (n : ℝ) + β - α + 1 := by linarith
  have hsum1 := summable_kernel_mul_rpow_pochhammer hα hβ hβα ha n ht
  have hsum2_raw := (hasSum_genHilbertKernel_mul_pochhammer_left hα hβ hβα n ht).summable
  have hsum2 : Summable fun m : ℕ ↦
      genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * pochhammerReal (m : ℝ) α := by
    refine (hsum2_raw.mul_right ((1 - t) ^ n)).congr fun m ↦ ?_
    ring
  have htsum2 : (∑' m : ℕ,
      genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * pochhammerReal (m : ℝ) α) =
      (1 - t) ^ (-(β + 1)) * pochhammerReal ((n : ℝ) + β - α) α := by
    have heq : (fun m : ℕ ↦
        genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * pochhammerReal (m : ℝ) α) =
        fun m : ℕ ↦ (genHilbertKernel α β m n * t ^ m * pochhammerReal (m : ℝ) α) *
          (1 - t) ^ n := by
      ext m; ring
    rw [heq, tsum_mul_right, tsum_genHilbertKernel_mul_pochhammer_left hα hβ hβα n ht]
    have hpow : (1 - t) ^ (-(n : ℝ) - β - 1) * (1 - t) ^ n = (1 - t) ^ (-(β + 1)) := by
      rw [← Real.rpow_natCast (1 - t) n, ← Real.rpow_add h1t]
      congr 1; ring
    calc
      (1 - t) ^ (-(n : ℝ) - β - 1) * pochhammerReal ((n : ℝ) + β - α) α * (1 - t) ^ n
        = ((1 - t) ^ (-(n : ℝ) - β - 1) * (1 - t) ^ n) *
            pochhammerReal ((n : ℝ) + β - α) α := by ring
      _ = (1 - t) ^ (-(β + 1)) * pochhammerReal ((n : ℝ) + β - α) α := by rw [hpow]
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · refine ⟨?_, ?_⟩
    · refine hsum1.congr fun m ↦ ?_
      simp
    · simp only [Real.rpow_one, sub_self, mul_zero, Real.rpow_zero, one_mul]
      refine le_of_eq (tsum_congr fun m ↦ ?_)
      simp
  · set q : ℝ := p / (p - 1)
    have hq_pos : 0 < q := div_pos hp0 (sub_pos.mpr hp_gt)
    have hpq : p.HolderConjugate q := by
      rw [Real.holderConjugate_iff]
      refine ⟨hp_gt, ?_⟩
      dsimp [q]
      field_simp [(sub_pos.mpr hp_gt).ne']
      ring
    set S₁ : ℝ := ∑' m : ℕ, genHilbertKernel α β m n * t ^ m * (1 - t) ^ n *
      ‖a m‖ ^ p * pochhammerReal (m : ℝ) α ^ (1 - p)
    set S₂ : ℝ := (1 - t) ^ (-(β + 1)) * pochhammerReal ((n : ℝ) + β - α) α
    have hS₁_nonneg : 0 ≤ S₁ := tsum_nonneg fun m ↦ by
      have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      exact mul_nonneg (mul_nonneg (kernelFactor_nonneg hα hβ hβα m n ht)
        (Real.rpow_nonneg (norm_nonneg _) _))
        (Real.rpow_nonneg (pochhammerReal_pos (by linarith) (by linarith)).le _)
    have hS₂_nonneg : 0 ≤ S₂ :=
      mul_nonneg (Real.rpow_nonneg h1t.le _) (pochhammerReal_pos (by linarith) (by linarith)).le
    have hfin_bound : ∀ N : ℕ,
        (∑ m ∈ Finset.range N, genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖) ≤
          S₁ ^ (1 / p) * S₂ ^ (1 / q) := by
      intro N
      let f : ℕ → ℝ := fun m ↦
        (genHilbertKernel α β m n * t ^ m * (1 - t) ^ n) ^ (1 / p) * ‖a m‖ *
          pochhammerReal (m : ℝ) α ^ (-(1 / q))
      let g : ℕ → ℝ := fun m ↦
        (genHilbertKernel α β m n * t ^ m * (1 - t) ^ n) ^ (1 / q) *
          pochhammerReal (m : ℝ) α ^ (1 / q)
      have hfg : ∀ m ∈ Finset.range N,
          genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖ = f m * g m := by
        intro m _
        dsimp [f, g]
        have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hk_nn := kernelFactor_nonneg hα hβ hβα m n ht
        have hpα_pos : 0 < pochhammerReal (m : ℝ) α :=
          pochhammerReal_pos (γ := (m : ℝ)) (s := α) (by linarith) (by linarith)
        have hker_pow : (genHilbertKernel α β m n * t ^ m * (1 - t) ^ n) ^ (1 / p) *
            (genHilbertKernel α β m n * t ^ m * (1 - t) ^ n) ^ (1 / q) =
            genHilbertKernel α β m n * t ^ m * (1 - t) ^ n := by
          rw [one_div, one_div, ← Real.rpow_add' hk_nn (by positivity),
            hpq.inv_add_inv_eq_one, Real.rpow_one]
        have hpoch_pow : pochhammerReal (m : ℝ) α ^ (-(1 / q)) *
            pochhammerReal (m : ℝ) α ^ (1 / q) = 1 := by
          rw [← Real.rpow_add hpα_pos, neg_add_cancel, Real.rpow_zero]
        have hnorm_one : ‖a m‖ = ‖a m‖ *
            (pochhammerReal (m : ℝ) α ^ (-(1 / q)) * pochhammerReal (m : ℝ) α ^ (1 / q)) := by
          rw [hpoch_pow, mul_one]
        calc
          genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖
            = ((genHilbertKernel α β m n * t ^ m * (1 - t) ^ n) ^ (1 / p) *
                (genHilbertKernel α β m n * t ^ m * (1 - t) ^ n) ^ (1 / q)) *
                (‖a m‖ * (pochhammerReal (m : ℝ) α ^ (-(1 / q)) *
                  pochhammerReal (m : ℝ) α ^ (1 / q))) := by
              rw [hker_pow, ← hnorm_one]
          _ = ((genHilbertKernel α β m n * t ^ m * (1 - t) ^ n) ^ (1 / p) * ‖a m‖ *
                pochhammerReal (m : ℝ) α ^ (-(1 / q))) *
                ((genHilbertKernel α β m n * t ^ m * (1 - t) ^ n) ^ (1 / q) *
                  pochhammerReal (m : ℝ) α ^ (1 / q)) := by ring
      rw [Finset.sum_congr rfl hfg]
      have hholder := Real.inner_le_Lp_mul_Lq (Finset.range N) f g hpq
      have hf_eq : (∑ m ∈ Finset.range N, |f m| ^ p) =
          ∑ m ∈ Finset.range N, genHilbertKernel α β m n * t ^ m * (1 - t) ^ n *
            ‖a m‖ ^ p * pochhammerReal (m : ℝ) α ^ (1 - p) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        dsimp [f]
        have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hk_nn := kernelFactor_nonneg hα hβ hβα m n ht
        have hpα_pos : 0 < pochhammerReal (m : ℝ) α :=
          pochhammerReal_pos (γ := (m : ℝ)) (s := α) (by linarith) (by linarith)
        rw [abs_of_nonneg (by positivity),
          Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hk_nn _) (norm_nonneg _))
            (Real.rpow_nonneg hpα_pos.le _),
          Real.mul_rpow (Real.rpow_nonneg hk_nn _) (norm_nonneg _),
          ← Real.rpow_mul hk_nn, one_div_mul_cancel hp0.ne', Real.rpow_one,
          ← Real.rpow_mul hpα_pos.le]
        have hexp : -(1 / q) * p = 1 - p := by
          have hinv := hpq.inv_add_inv_eq_one
          field_simp [hq_pos.ne'] at hinv ⊢
          linarith
        rw [hexp]
      have hg_eq : (∑ m ∈ Finset.range N, |g m| ^ q) =
          ∑ m ∈ Finset.range N,
            genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * pochhammerReal (m : ℝ) α := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        dsimp [g]
        have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hk_nn := kernelFactor_nonneg hα hβ hβα m n ht
        have hpα_pos : 0 < pochhammerReal (m : ℝ) α :=
          pochhammerReal_pos (γ := (m : ℝ)) (s := α) (by linarith) (by linarith)
        rw [abs_of_nonneg (by positivity),
          Real.mul_rpow (Real.rpow_nonneg hk_nn _) (Real.rpow_nonneg hpα_pos.le _),
          ← Real.rpow_mul hk_nn, ← Real.rpow_mul hpα_pos.le,
          one_div_mul_cancel hq_pos.ne', Real.rpow_one, Real.rpow_one]
      rw [hf_eq, hg_eq] at hholder
      have h1_le : (∑ m ∈ Finset.range N, genHilbertKernel α β m n * t ^ m * (1 - t) ^ n *
          ‖a m‖ ^ p * pochhammerReal (m : ℝ) α ^ (1 - p)) ^ (1 / p) ≤ S₁ ^ (1 / p) := by
        refine Real.rpow_le_rpow (Finset.sum_nonneg fun m _ ↦ ?_)
          (hsum1.sum_le_tsum (Finset.range N) fun m _ ↦ ?_) (by positivity)
        · have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          exact mul_nonneg (mul_nonneg (kernelFactor_nonneg hα hβ hβα m n ht)
            (Real.rpow_nonneg (norm_nonneg _) _))
            (Real.rpow_nonneg (pochhammerReal_pos (by linarith) (by linarith)).le _)
        · have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          exact mul_nonneg (mul_nonneg (kernelFactor_nonneg hα hβ hβα m n ht)
            (Real.rpow_nonneg (norm_nonneg _) _))
            (Real.rpow_nonneg (pochhammerReal_pos (by linarith) (by linarith)).le _)
      have h2_le : (∑ m ∈ Finset.range N, genHilbertKernel α β m n * t ^ m * (1 - t) ^ n *
          pochhammerReal (m : ℝ) α) ^ (1 / q) ≤ S₂ ^ (1 / q) := by
        rw [← htsum2]
        refine Real.rpow_le_rpow (Finset.sum_nonneg fun m _ ↦ ?_)
          (hsum2.sum_le_tsum (Finset.range N) fun m _ ↦ ?_) (by positivity)
        · have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          exact mul_nonneg (kernelFactor_nonneg hα hβ hβα m n ht)
            (pochhammerReal_pos (by linarith) (by linarith)).le
        · have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          exact mul_nonneg (kernelFactor_nonneg hα hβ hβα m n ht)
            (pochhammerReal_pos (by linarith) (by linarith)).le
      exact hholder.trans (mul_le_mul h1_le h2_le
        (Real.rpow_nonneg (Finset.sum_nonneg fun m _ ↦ by
          have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          exact mul_nonneg (kernelFactor_nonneg hα hβ hβα m n ht)
            (pochhammerReal_pos (by linarith) (by linarith)).le) _)
        (Real.rpow_nonneg hS₁_nonneg _))
    have hsumm : Summable fun m : ℕ ↦
        genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖ :=
      summable_of_sum_range_le
        (fun m ↦ mul_nonneg (kernelFactor_nonneg hα hβ hβα m n ht) (norm_nonneg _)) hfin_bound
    refine ⟨hsumm, ?_⟩
    have hE_le : majorantSeries α β a n t ≤ S₁ ^ (1 / p) * S₂ ^ (1 / q) :=
      real_tsum_le_of_sum_range_le
        (fun m ↦ mul_nonneg (kernelFactor_nonneg hα hβ hβα m n ht) (norm_nonneg _))
        hsumm hfin_bound
    calc
      majorantSeries α β a n t ^ p
        ≤ (S₁ ^ (1 / p) * S₂ ^ (1 / q)) ^ p :=
          Real.rpow_le_rpow (majorantSeries_nonneg hα hβ hβα a n ht) hE_le hp0.le
      _ = (S₁ ^ (1 / p)) ^ p * (S₂ ^ (1 / q)) ^ p :=
          Real.mul_rpow (Real.rpow_nonneg hS₁_nonneg _) (Real.rpow_nonneg hS₂_nonneg _)
      _ = S₁ * S₂ ^ (p - 1) := by
          rw [← Real.rpow_mul hS₁_nonneg, one_div_mul_cancel hp0.ne', Real.rpow_one,
            ← Real.rpow_mul hS₂_nonneg]
          congr 2
          have hinv := hpq.inv_add_inv_eq_one
          field_simp [hq_pos.ne'] at hinv ⊢
          linarith
      _ = (1 - t) ^ (-(β + 1) * (p - 1)) *
            pochhammerReal ((n : ℝ) + β - α) α ^ (p - 1) * S₁ := by
          dsimp [S₂]
          rw [Real.mul_rpow (Real.rpow_nonneg h1t.le _)
            (pochhammerReal_pos (by linarith) (by linarith)).le,
            ← Real.rpow_mul h1t.le]
          ring

/-- Pointwise weighted $\ell_{w_2}^p$ sum bound for $E_n(t)$ on $(0, 1)$ (line 377 of the paper):
$$\sum_{n=0}^\infty w_2(n) E_n(t)^p \le (1 - t)^{-(\beta + 1)(p - 1)} t^{-\beta - 1}
\sum_{m=0}^\infty w_1(m) \|a_m\|^p.$$ -/
theorem summable_and_tsum_weightLp2_majorantSeries_rpow {α β p : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hβα : -1 < β - α) (hp : 1 ≤ p) {a : ℕ → ℂ} (ha : MemWeightedSeqLp (weightLp1 α β p) p a)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Summable (fun n : ℕ ↦ weightLp2 α β p n * majorantSeries α β a n t ^ p) ∧
      (∑' n : ℕ, weightLp2 α β p n * majorantSeries α β a n t ^ p) ≤
        (1 - t) ^ (-(β + 1) * (p - 1)) * t ^ (-β - 1) *
          ∑' m : ℕ, weightLp1 α β p m * ‖a m‖ ^ p := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  let f : ℕ → ℕ → ℝ := fun n m ↦
    (1 - t) ^ (-(β + 1) * (p - 1)) *
      (genHilbertKernel α β m n * t ^ m * (1 - t) ^ n *
        ‖a m‖ ^ p * pochhammerReal (m : ℝ) α ^ (1 - p) * pochhammerReal (n : ℝ) (β - α))
  have hf_nonneg : ∀ n m : ℕ, 0 ≤ f n m := fun n m ↦ by
    dsimp [f]
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    exact mul_nonneg (Real.rpow_nonneg h1t.le _)
      (mul_nonneg (mul_nonneg (mul_nonneg (kernelFactor_nonneg hα hβ hβα m n ht)
        (Real.rpow_nonneg (norm_nonneg _) _))
        (Real.rpow_nonneg (pochhammerReal_pos (by linarith) (by linarith)).le _))
        (pochhammerReal_pos (by linarith) (by linarith)).le)
  have hterm_le : ∀ n : ℕ,
      weightLp2 α β p n * majorantSeries α β a n t ^ p ≤ ∑' m : ℕ, f n m := by
    intro n
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hp_nβα : 0 < pochhammerReal ((n : ℝ) + β - α) α :=
      pochhammerReal_pos (by linarith) (by linarith)
    have h1 := (summable_majorantSeries_and_rpow_le hα hβ hβα hp ha n ht).2
    have hcoeff : weightLp2 α β p n *
        ((1 - t) ^ (-(β + 1) * (p - 1)) * pochhammerReal ((n : ℝ) + β - α) α ^ (p - 1)) =
        (1 - t) ^ (-(β + 1) * (p - 1)) * pochhammerReal (n : ℝ) (β - α) := by
      rw [weightLp2_def]
      have hpow : pochhammerReal ((n : ℝ) + β - α) α ^ (-p) *
          pochhammerReal ((n : ℝ) + β - α) α ^ (p - 1) =
          (pochhammerReal ((n : ℝ) + β - α) α)⁻¹ := by
        rw [← Real.rpow_add hp_nβα, ← Real.rpow_neg_one]
        congr 1; ring
      have hshift := pochhammerReal_mul_shift n (α := β - α) (β := β) hβα
      have harg2 : β - (β - α) = α := by ring
      have harg3 : (n : ℝ) + (β - α) = (n : ℝ) + β - α := by ring
      rw [harg2, harg3] at hshift
      calc
        pochhammerReal ((n : ℝ) + β - α) α ^ (-p) * pochhammerReal (n : ℝ) β *
            ((1 - t) ^ (-(β + 1) * (p - 1)) * pochhammerReal ((n : ℝ) + β - α) α ^ (p - 1))
          = (1 - t) ^ (-(β + 1) * (p - 1)) *
              (pochhammerReal ((n : ℝ) + β - α) α ^ (-p) *
                pochhammerReal ((n : ℝ) + β - α) α ^ (p - 1)) *
              pochhammerReal (n : ℝ) β := by ring
        _ = (1 - t) ^ (-(β + 1) * (p - 1)) *
              (pochhammerReal ((n : ℝ) + β - α) α)⁻¹ *
              (pochhammerReal (n : ℝ) (β - α) * pochhammerReal ((n : ℝ) + β - α) α) := by
              rw [hpow, hshift]
        _ = (1 - t) ^ (-(β + 1) * (p - 1)) * pochhammerReal (n : ℝ) (β - α) := by
              field_simp [hp_nβα.ne']
    calc
      weightLp2 α β p n * majorantSeries α β a n t ^ p
        ≤ weightLp2 α β p n * ((1 - t) ^ (-(β + 1) * (p - 1)) *
            pochhammerReal ((n : ℝ) + β - α) α ^ (p - 1) *
            ∑' m : ℕ, genHilbertKernel α β m n * t ^ m * (1 - t) ^ n *
              ‖a m‖ ^ p * pochhammerReal (m : ℝ) α ^ (1 - p)) :=
          mul_le_mul_of_nonneg_left h1 (weightLp2_pos hβ hβα p n).le
      _ = ((1 - t) ^ (-(β + 1) * (p - 1)) * pochhammerReal (n : ℝ) (β - α)) *
            ∑' m : ℕ, genHilbertKernel α β m n * t ^ m * (1 - t) ^ n *
              ‖a m‖ ^ p * pochhammerReal (m : ℝ) α ^ (1 - p) := by
          rw [← mul_assoc, hcoeff]
      _ = ∑' m : ℕ, f n m := by
          rw [← tsum_mul_left]
          refine tsum_congr fun m ↦ ?_
          dsimp [f]; ring
  have hcol_sum : ∀ m : ℕ,
      (∑' n : ℕ, f n m) = (1 - t) ^ (-(β + 1) * (p - 1)) * t ^ (-β - 1) *
        (weightLp1 α β p m * ‖a m‖ ^ p) := by
    intro m
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hp_mα : 0 < pochhammerReal (m : ℝ) α := pochhammerReal_pos (by linarith) (by linarith)
    have hfactor : ∀ n : ℕ, f n m =
        ((1 - t) ^ (-(β + 1) * (p - 1)) * t ^ m * ‖a m‖ ^ p *
          pochhammerReal (m : ℝ) α ^ (1 - p)) *
          (genHilbertKernel α β m n * (1 - t) ^ n * pochhammerReal (n : ℝ) (β - α)) := by
      intro n; dsimp [f]; ring
    simp_rw [hfactor]
    rw [tsum_mul_left, tsum_genHilbertKernel_mul_pochhammer_right hα hβ hβα m ht]
    have htpow : t ^ m * t ^ (-(m : ℝ) - β - 1) = t ^ (-β - 1) := by
      rw [← Real.rpow_natCast t m, ← Real.rpow_add ht.1]
      congr 1; ring
    have hshift := pochhammerReal_mul_shift m (α := α) (β := β) hα
    have hpoch : pochhammerReal (m : ℝ) α ^ (1 - p) * pochhammerReal ((m : ℝ) + α) (β - α) =
        pochhammerReal (m : ℝ) α ^ (-p) * pochhammerReal (m : ℝ) β := by
      have h1 : pochhammerReal (m : ℝ) α ^ (1 - p) =
          pochhammerReal (m : ℝ) α ^ (-p) * pochhammerReal (m : ℝ) α := by
        rw [sub_eq_add_neg, add_comm, Real.rpow_add hp_mα, Real.rpow_one]
      rw [h1, mul_assoc, hshift]
    calc
      (1 - t) ^ (-(β + 1) * (p - 1)) * t ^ m * ‖a m‖ ^ p *
          pochhammerReal (m : ℝ) α ^ (1 - p) *
          (t ^ (-(m : ℝ) - β - 1) * pochhammerReal ((m : ℝ) + α) (β - α))
        = (1 - t) ^ (-(β + 1) * (p - 1)) * (t ^ m * t ^ (-(m : ℝ) - β - 1)) *
            (pochhammerReal (m : ℝ) α ^ (1 - p) * pochhammerReal ((m : ℝ) + α) (β - α)) *
            ‖a m‖ ^ p := by ring
      _ = (1 - t) ^ (-(β + 1) * (p - 1)) * t ^ (-β - 1) *
            (weightLp1 α β p m * ‖a m‖ ^ p) := by
          rw [htpow, hpoch, weightLp1_def]; ring
  have hcol_summable : ∀ m : ℕ, Summable (fun n : ℕ ↦ f n m) := by
    intro m
    have hfactor : ∀ n : ℕ, f n m =
        ((1 - t) ^ (-(β + 1) * (p - 1)) * t ^ m * ‖a m‖ ^ p *
          pochhammerReal (m : ℝ) α ^ (1 - p)) *
          (genHilbertKernel α β m n * (1 - t) ^ n * pochhammerReal (n : ℝ) (β - α)) := by
      intro n; dsimp [f]; ring
    simp_rw [hfactor]
    exact (hasSum_genHilbertKernel_mul_pochhammer_right hα hβ hβα m ht).summable.mul_left _
  have hrow_summable : ∀ n : ℕ, Summable (fun m : ℕ ↦ f n m) := by
    intro n
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hfactor : ∀ m : ℕ, f n m =
        ((1 - t) ^ (-(β + 1) * (p - 1)) * pochhammerReal (n : ℝ) (β - α)) *
          (genHilbertKernel α β m n * t ^ m * (1 - t) ^ n *
            ‖a m‖ ^ p * pochhammerReal (m : ℝ) α ^ (1 - p)) := by
      intro m; dsimp [f]; ring
    simp_rw [hfactor]
    exact (summable_kernel_mul_rpow_pochhammer hα hβ hβα ha n ht).mul_left _
  have hsum_cols : Summable fun m : ℕ ↦ ∑' n : ℕ, f n m := by
    simp_rw [hcol_sum]
    exact ha.mul_left _
  have hsum_rows : Summable fun n : ℕ ↦ ∑' m : ℕ, f n m := by
    have hcomm := tsum_comm (f := fun n m : ℕ ↦ ENNReal.ofReal (f n m))
    have hcol_enn : ∀ m : ℕ,
        (∑' n : ℕ, ENNReal.ofReal (f n m)) = ENNReal.ofReal (∑' n : ℕ, f n m) :=
      fun m ↦ (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hf_nonneg n m) (hcol_summable m)).symm
    have hrow_enn : ∀ n : ℕ,
        (∑' m : ℕ, ENNReal.ofReal (f n m)) = ENNReal.ofReal (∑' m : ℕ, f n m) :=
      fun n ↦ (ENNReal.ofReal_tsum_of_nonneg (fun m ↦ hf_nonneg n m) (hrow_summable n)).symm
    simp_rw [hrow_enn, hcol_enn] at hcomm
    have hlt : (∑' n : ℕ, ENNReal.ofReal (∑' m : ℕ, f n m)) < ⊤ := by
      rw [hcomm, ← ENNReal.ofReal_tsum_of_nonneg
        (fun m ↦ tsum_nonneg fun n ↦ hf_nonneg n m) hsum_cols]
      exact ENNReal.ofReal_lt_top
    exact summable_of_sum_range_le (fun n ↦ tsum_nonneg fun m ↦ hf_nonneg n m) fun N ↦ by
      have hfin : ENNReal.ofReal (∑ n ∈ Finset.range N, ∑' m : ℕ, f n m) ≤
          ∑' n : ℕ, ENNReal.ofReal (∑' m : ℕ, f n m) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ tsum_nonneg fun m ↦ hf_nonneg n m]
        exact CompleteLattice.summable.sum_le_tsum (Finset.range N) fun _ _ ↦ bot_le
      exact (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp hfin
  have hsumm_lhs : Summable fun n : ℕ ↦ weightLp2 α β p n * majorantSeries α β a n t ^ p :=
    hsum_rows.of_nonneg_of_le
      (fun n ↦ mul_nonneg (weightLp2_pos hβ hβα p n).le
        (Real.rpow_nonneg (majorantSeries_nonneg hα hβ hβα a n ht) _)) hterm_le
  refine ⟨hsumm_lhs, ?_⟩
  have htsum_eq : (∑' n : ℕ, ∑' m : ℕ, f n m) = ∑' m : ℕ, ∑' n : ℕ, f n m := by
    have hcomm := tsum_comm (f := fun n m : ℕ ↦ ENNReal.ofReal (f n m))
    have hcol_enn : ∀ m : ℕ,
        (∑' n : ℕ, ENNReal.ofReal (f n m)) = ENNReal.ofReal (∑' n : ℕ, f n m) :=
      fun m ↦ (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hf_nonneg n m) (hcol_summable m)).symm
    have hrow_enn : ∀ n : ℕ,
        (∑' m : ℕ, ENNReal.ofReal (f n m)) = ENNReal.ofReal (∑' m : ℕ, f n m) :=
      fun n ↦ (ENNReal.ofReal_tsum_of_nonneg (fun m ↦ hf_nonneg n m) (hrow_summable n)).symm
    simp_rw [hrow_enn, hcol_enn,
      ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ tsum_nonneg fun m ↦ hf_nonneg n m) hsum_rows,
      ← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ tsum_nonneg fun n ↦ hf_nonneg n m) hsum_cols]
      at hcomm
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun n ↦ tsum_nonneg fun m ↦ hf_nonneg n m)
      (tsum_nonneg fun m ↦ tsum_nonneg fun n ↦ hf_nonneg n m)).mp hcomm
  calc
    (∑' n : ℕ, weightLp2 α β p n * majorantSeries α β a n t ^ p)
      ≤ ∑' n : ℕ, ∑' m : ℕ, f n m :=
        Summable.tsum_le_tsum hterm_le hsumm_lhs hsum_rows
    _ = ∑' m : ℕ, ∑' n : ℕ, f n m := htsum_eq
    _ = (1 - t) ^ (-(β + 1) * (p - 1)) * t ^ (-β - 1) *
          ∑' m : ℕ, weightLp1 α β p m * ‖a m‖ ^ p := by
        simp_rw [hcol_sum, tsum_mul_left]

private lemma integrableOn_sum_range_Ioo {μ : Measure ℝ} {g : ℕ → ℝ → ℝ}
    (hg : ∀ n : ℕ, IntegrableOn (g n) (Set.Ioo (0 : ℝ) 1) μ) (N : ℕ) :
    IntegrableOn (fun t : ℝ ↦ ∑ n ∈ Finset.range N, g n t) (Set.Ioo (0 : ℝ) 1) μ := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact integrableOn_zero
  | succ k ih =>
    have hfun : (fun t : ℝ ↦ ∑ n ∈ Finset.range (k + 1), g n t) =
        fun t : ℝ ↦ (∑ n ∈ Finset.range k, g n t) + g k t := by
      ext t; exact Finset.sum_range_succ _ k
    rw [hfun]
    exact ih.add (hg k)

private lemma setIntegral_sum_range_Ioo {μ : Measure ℝ} {g : ℕ → ℝ → ℝ}
    (hg : ∀ n : ℕ, IntegrableOn (g n) (Set.Ioo (0 : ℝ) 1) μ) (N : ℕ) :
    (∫ t in Set.Ioo (0 : ℝ) 1, ∑ n ∈ Finset.range N, g n t ∂μ) =
      ∑ n ∈ Finset.range N, ∫ t in Set.Ioo (0 : ℝ) 1, g n t ∂μ := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hfun : (fun t : ℝ ↦ ∑ n ∈ Finset.range (k + 1), g n t) =
        fun t : ℝ ↦ (∑ n ∈ Finset.range k, g n t) + g k t := by
      ext t; exact Finset.sum_range_succ _ k
    rw [hfun, integral_add (integrableOn_sum_range_Ioo hg k) (hg k), ih, Finset.sum_range_succ]

private lemma finset_minkowski_integral {μ : Measure ℝ} {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    {p : ℝ} (hp : 1 ≤ p) {E : ℕ → ℝ → ℝ}
    (hE_nonneg : ∀ n, ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ E n t)
    (hE_int : ∀ n, IntegrableOn (E n) (Set.Ioo (0 : ℝ) 1) μ) (N : ℕ)
    (h_rhs_int : IntegrableOn
      (fun t : ℝ ↦ (∑ n ∈ Finset.range N, w n * E n t ^ p) ^ (1 / p))
      (Set.Ioo (0 : ℝ) 1) μ) :
    (∑ n ∈ Finset.range N, w n * (∫ t in Set.Ioo (0 : ℝ) 1, E n t ∂μ) ^ p) ^ (1 / p) ≤
      ∫ t in Set.Ioo (0 : ℝ) 1, (∑ n ∈ Finset.range N, w n * E n t ^ p) ^ (1 / p) ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · simp only [div_self one_ne_zero, Real.rpow_one]
    have hsum : (∑ n ∈ Finset.range N, w n * ∫ t in Set.Ioo (0 : ℝ) 1, E n t ∂μ) =
        ∫ t in Set.Ioo (0 : ℝ) 1, ∑ n ∈ Finset.range N, w n * E n t ∂μ := by
      rw [setIntegral_sum_range_Ioo (fun n ↦ (hE_int n).const_mul (w n)) N]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [integral_const_mul]
    exact le_of_eq hsum
  · set A : ℕ → ℝ := fun n ↦ ∫ t in Set.Ioo (0 : ℝ) 1, E n t ∂μ
    have hA_nonneg : ∀ n, 0 ≤ A n := fun n ↦
      setIntegral_nonneg measurableSet_Ioo fun t ht ↦ hE_nonneg n t ht
    set S : ℝ := ∑ n ∈ Finset.range N, w n * A n ^ p
    have hS_nonneg : 0 ≤ S :=
      Finset.sum_nonneg fun n _ ↦ mul_nonneg (hw n) (Real.rpow_nonneg (hA_nonneg n) _)
    rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
    · rw [← hS0, Real.zero_rpow (by positivity)]
      exact setIntegral_nonneg measurableSet_Ioo fun t ht ↦
        Real.rpow_nonneg (Finset.sum_nonneg fun n _ ↦
          mul_nonneg (hw n) (Real.rpow_nonneg (hE_nonneg n t ht) _)) _
    · set q : ℝ := p / (p - 1)
      have hq_pos : 0 < q := div_pos hp0 (sub_pos.mpr hp_gt)
      have hpq : p.HolderConjugate q := by
        rw [Real.holderConjugate_iff]
        refine ⟨hp_gt, ?_⟩
        dsimp [q]
        field_simp [(sub_pos.mpr hp_gt).ne']
        ring
      have hS_eq : S = ∫ t in Set.Ioo (0 : ℝ) 1,
          (∑ n ∈ Finset.range N, (w n * A n ^ (p - 1)) * E n t) ∂μ := by
        rw [setIntegral_sum_range_Ioo (fun n ↦ (hE_int n).const_mul _) N]
        dsimp [S]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [integral_const_mul]
        have hpow : A n ^ p = A n ^ (p - 1) * A n := by
          rw [← Real.rpow_add_one' (hA_nonneg n) (by linarith : p - 1 + 1 ≠ 0), sub_add_cancel]
        rw [hpow]
        dsimp [A]
        ring
      have hpoint : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
          (∑ n ∈ Finset.range N, (w n * A n ^ (p - 1)) * E n t) ≤
            (∑ n ∈ Finset.range N, w n * E n t ^ p) ^ (1 / p) * S ^ (1 / q) := by
        intro t ht
        let u : ℕ → ℝ := fun n ↦ w n ^ (1 / p) * E n t
        let v : ℕ → ℝ := fun n ↦ w n ^ (1 / q) * A n ^ (p - 1)
        have huv : ∀ n ∈ Finset.range N, (w n * A n ^ (p - 1)) * E n t = u n * v n := by
          intro n _
          dsimp [u, v]
          have hw_pow : w n ^ (1 / p) * w n ^ (1 / q) = w n := by
            rw [one_div, one_div, ← Real.rpow_add' (hw n) (by positivity),
              hpq.inv_add_inv_eq_one, Real.rpow_one]
          calc
            (w n * A n ^ (p - 1)) * E n t
              = (w n ^ (1 / p) * w n ^ (1 / q)) * A n ^ (p - 1) * E n t := by rw [hw_pow]
            _ = (w n ^ (1 / p) * E n t) * (w n ^ (1 / q) * A n ^ (p - 1)) := by ring
        rw [Finset.sum_congr rfl huv]
        have hholder := Real.inner_le_Lp_mul_Lq (Finset.range N) u v hpq
        have hu_eq : (∑ n ∈ Finset.range N, |u n| ^ p) =
            ∑ n ∈ Finset.range N, w n * E n t ^ p := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          dsimp [u]
          rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hw n) _) (hE_nonneg n t ht)),
            Real.mul_rpow (Real.rpow_nonneg (hw n) _) (hE_nonneg n t ht),
            ← Real.rpow_mul (hw n), one_div_mul_cancel hp0.ne', Real.rpow_one]
        have hv_eq : (∑ n ∈ Finset.range N, |v n| ^ q) = S := by
          dsimp [S]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          dsimp [v]
          rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hw n) _)
              (Real.rpow_nonneg (hA_nonneg n) _)),
            Real.mul_rpow (Real.rpow_nonneg (hw n) _) (Real.rpow_nonneg (hA_nonneg n) _),
            ← Real.rpow_mul (hw n), one_div_mul_cancel hq_pos.ne', Real.rpow_one,
            ← Real.rpow_mul (hA_nonneg n)]
          congr 2
          have hinv := hpq.inv_add_inv_eq_one
          field_simp [hq_pos.ne'] at hinv ⊢
          linarith
        rwa [hu_eq, hv_eq] at hholder
      have hint_le : S ≤
          (∫ t in Set.Ioo (0 : ℝ) 1, (∑ n ∈ Finset.range N, w n * E n t ^ p) ^ (1 / p) ∂μ) *
            S ^ (1 / q) := by
        conv_lhs => rw [hS_eq]
        have hdom : IntegrableOn
            (fun t : ℝ ↦ (∑ n ∈ Finset.range N, w n * E n t ^ p) ^ (1 / p) * S ^ (1 / q))
            (Set.Ioo (0 : ℝ) 1) μ :=
          h_rhs_int.mul_const _
        have hsum_int : IntegrableOn
            (fun t : ℝ ↦ ∑ n ∈ Finset.range N, (w n * A n ^ (p - 1)) * E n t)
            (Set.Ioo (0 : ℝ) 1) μ :=
          integrableOn_sum_range_Ioo (fun n ↦ (hE_int n).const_mul _) N
        refine (setIntegral_mono_on hsum_int hdom measurableSet_Ioo hpoint).trans_eq ?_
        rw [integral_mul_const]
      have hSq_pos : 0 < S ^ (1 / q) := Real.rpow_pos_of_pos hS_pos _
      have hdiv := (div_le_iff₀ hSq_pos).mpr hint_le
      have hS_pow : S / S ^ (1 / q) = S ^ (1 / p) := by
        conv_lhs => rw [div_eq_mul_inv, ← Real.rpow_neg hS_nonneg]; lhs; rw [← Real.rpow_one S]
        rw [one_div, one_div, ← Real.rpow_add hS_pos]
        congr 1
        have hinv := hpq.inv_add_inv_eq_one
        linarith
      rwa [hS_pow] at hdiv

/-- **Proposition 3.1 (`\label{i}`, well-definedness & boundedness part)**: if
$\mathcal{C}_\mu(\beta, p) < \infty$, then $H_\mu^{\alpha,\beta}$ is a well-defined bounded
linear operator from $\ell_{w_1}^p$ into $\ell_{w_2}^p$ with
$\|H_\mu^{\alpha,\beta}(a)\|_{p, w_2} \le \mathcal{C}_\mu(\beta, p) \|a\|_{p, w_1}$. -/
theorem isBoundedWeightedLpOp_genHilbertOp {μ : Measure ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Ioo (0 : ℝ) 1))]
    {α β p : ℝ} (hα : -1 < α) (hβ : -1 < β) (hβα : -1 < β - α) (hp : 1 ≤ p)
    [Fact (∀ n, 0 < weightLp1 α β p n)] [Fact (1 ≤ p)]
    (hfin : constMeasLp μ β p < ⊤) :
    WellDefinedGenHilbertLp μ α β (weightLp1 α β p) p ∧
      IsBoundedWeightedLpOp (weightLp1 α β p) (weightLp2 α β p) p (genHilbertOp μ α β) ∧
      ∀ a : WeightedSeqLp (weightLp1 α β p) p,
        weightedLpNorm (weightLp2 α β p) p (genHilbertOp μ α β a) ≤
          constMeasLpReal μ β p * ‖a‖ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hint_const := (constMeasLp_lt_top_iff_integrable μ β p).mp hfin
  have h_majorant_bound : ∀ a : WeightedSeqLp (weightLp1 α β p) p,
      (∀ n : ℕ, Summable fun m : ℕ ↦ ∫ t in Set.Ioo (0 : ℝ) 1,
        genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖ ∂μ) ∧
      MemWeightedSeqLp (weightLp2 α β p) p (genHilbertOp μ α β a) ∧
      weightedLpNorm (weightLp2 α β p) p (genHilbertOp μ α β a) ≤
        constMeasLpReal μ β p * ‖a‖ := by
    intro a
    have hE_int_eq : ∀ n : ℕ,
        IntegrableOn (majorantSeries α β a n) (Set.Ioo (0 : ℝ) 1) μ ∧
        (Summable fun m : ℕ ↦ ∫ t in Set.Ioo (0 : ℝ) 1,
          genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖ ∂μ) ∧
        majorantIntegral μ α β a n = ∫ t in Set.Ioo (0 : ℝ) 1, majorantSeries α β a n t ∂μ := by
      intro n
      have hw2_pos : 0 < weightLp2 α β p n := weightLp2_pos hβ hβα p n
      have hE_meas : Measurable (majorantSeries α β a n) := by
        rw [show majorantSeries α β a n =
            fun t : ℝ ↦ ∑' m : ℕ, genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖ from
          funext (majorantSeries_def α β a n)]
        refine Measurable.tsum fun m ↦ ?_
        fun_prop
      have hE_dom : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
          majorantSeries α β a n t ≤
            (weightLp2 α β p n ^ (-(1 / p)) * ‖a‖) * constMeasLpIntegrand β p t := by
        intro t ht
        have hsum_w := summable_and_tsum_weightLp2_majorantSeries_rpow hα hβ hβα hp a.mem ht
        have hterm_le : weightLp2 α β p n * majorantSeries α β a n t ^ p ≤
            ∑' k : ℕ, weightLp2 α β p k * majorantSeries α β a k t ^ p :=
          hsum_w.1.le_tsum n fun k _ ↦ mul_nonneg (weightLp2_pos hβ hβα p k).le
            (Real.rpow_nonneg (majorantSeries_nonneg hα hβ hβα a k ht) _)
        have hpow_le : weightLp2 α β p n * majorantSeries α β a n t ^ p ≤
            (constMeasLpIntegrand β p t * ‖a‖) ^ p := by
          have h1 : (1 - t) ^ (-(β + 1) * (p - 1)) * t ^ (-β - 1) =
              constMeasLpIntegrand β p t ^ p := by
            rw [constMeasLpIntegrand_def,
              Real.mul_rpow (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
                (Real.rpow_nonneg ht.1.le _),
              ← Real.rpow_mul (sub_nonneg.mpr ht.2.le), ← Real.rpow_mul ht.1.le]
            congr 2 <;> [field_simp [hp0.ne']; (field_simp [hp0.ne']; ring)]
          rw [Real.mul_rpow (constMeasLpIntegrand_nonneg β p ht) (norm_nonneg a), ← h1,
            a.norm_rpow_eq_tsum]
          exact hterm_le.trans hsum_w.2
        have h1 : (weightLp2 α β p n * majorantSeries α β a n t ^ p) ^ (1 / p) ≤
            constMeasLpIntegrand β p t * ‖a‖ := by
          have hnonneg_lhs : 0 ≤ weightLp2 α β p n * majorantSeries α β a n t ^ p :=
            mul_nonneg hw2_pos.le (Real.rpow_nonneg (majorantSeries_nonneg hα hβ hβα a n ht) _)
          calc
            (weightLp2 α β p n * majorantSeries α β a n t ^ p) ^ (1 / p)
              ≤ ((constMeasLpIntegrand β p t * ‖a‖) ^ p) ^ (1 / p) :=
                Real.rpow_le_rpow hnonneg_lhs hpow_le (by positivity)
            _ = constMeasLpIntegrand β p t * ‖a‖ := by
                rw [← Real.rpow_mul (mul_nonneg (constMeasLpIntegrand_nonneg β p ht)
                  (norm_nonneg a)), mul_one_div_cancel hp0.ne', Real.rpow_one]
        rw [Real.mul_rpow hw2_pos.le
          (Real.rpow_nonneg (majorantSeries_nonneg hα hβ hβα a n ht) _),
          ← Real.rpow_mul (majorantSeries_nonneg hα hβ hβα a n ht),
          mul_one_div_cancel hp0.ne', Real.rpow_one] at h1
        have hw_inv : weightLp2 α β p n ^ (-(1 / p)) * weightLp2 α β p n ^ (1 / p) = 1 := by
          rw [← Real.rpow_add hw2_pos, neg_add_cancel, Real.rpow_zero]
        calc
          majorantSeries α β a n t
            = weightLp2 α β p n ^ (-(1 / p)) *
                (weightLp2 α β p n ^ (1 / p) * majorantSeries α β a n t) := by
              rw [← mul_assoc, hw_inv, one_mul]
          _ ≤ weightLp2 α β p n ^ (-(1 / p)) * (constMeasLpIntegrand β p t * ‖a‖) :=
              mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hw2_pos.le _)
          _ = (weightLp2 α β p n ^ (-(1 / p)) * ‖a‖) * constMeasLpIntegrand β p t := by ring
      have hE_int : IntegrableOn (majorantSeries α β a n) (Set.Ioo (0 : ℝ) 1) μ := by
        refine (hint_const.const_mul (weightLp2 α β p n ^ (-(1 / p)) * ‖a‖)).mono'
          hE_meas.aestronglyMeasurable ?_
        rw [ae_restrict_iff' measurableSet_Ioo]
        exact Eventually.of_forall fun t ht ↦ by
          rw [Real.norm_of_nonneg (majorantSeries_nonneg hα hβ hβα a n ht)]
          exact hE_dom t ht
      have htonelli : (∫⁻ t in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (majorantSeries α β a n t) ∂μ) =
          ∑' m : ℕ, ENNReal.ofReal (∫ t in Set.Ioo (0 : ℝ) 1,
            genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖ ∂μ) := by
        have hmeas_m : ∀ m : ℕ, Measurable fun t : ℝ ↦
            ENNReal.ofReal (genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖) :=
          fun m ↦ ENNReal.measurable_ofReal.comp (by fun_prop)
        have hofReal_E : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (majorantSeries α β a n t) =
              ∑' m : ℕ, ENNReal.ofReal (genHilbertKernel α β m n * t ^ m *
                (1 - t) ^ n * ‖a m‖) := by
          intro t ht
          exact ENNReal.ofReal_tsum_of_nonneg
            (fun m ↦ mul_nonneg (kernelFactor_nonneg hα hβ hβα m n ht) (norm_nonneg _))
            (summable_majorantSeries_and_rpow_le hα hβ hβα hp a.mem n ht).1
        have hlint_congr : (∫⁻ t in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (majorantSeries α β a n t) ∂μ) =
            ∫⁻ t in Set.Ioo (0 : ℝ) 1,
              (∑' m : ℕ, ENNReal.ofReal (genHilbertKernel α β m n * t ^ m *
                (1 - t) ^ n * ‖a m‖)) ∂μ :=
          setLIntegral_congr_fun measurableSet_Ioo hofReal_E
        rw [hlint_congr, lintegral_tsum (fun m ↦ (hmeas_m m).aemeasurable)]
        refine tsum_congr fun m ↦ ?_
        have hint_m : IntegrableOn
            (fun t : ℝ ↦ genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖)
            (Set.Ioo (0 : ℝ) 1) μ :=
          (integrableOn_kernelFactor μ α β m n).mul_const _
        have hae_m : ∀ᵐ t ∂(μ.restrict (Set.Ioo (0 : ℝ) 1)),
            0 ≤ genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖ := by
          rw [ae_restrict_iff' measurableSet_Ioo]
          exact Eventually.of_forall fun t ht ↦
            mul_nonneg (kernelFactor_nonneg hα hβ hβα m n ht) (norm_nonneg _)
        rw [← ofReal_integral_eq_lintegral_ofReal hint_m hae_m]
      have hae_E : ∀ᵐ t ∂(μ.restrict (Set.Ioo (0 : ℝ) 1)), 0 ≤ majorantSeries α β a n t := by
        rw [ae_restrict_iff' measurableSet_Ioo]
        exact Eventually.of_forall fun t ht ↦ majorantSeries_nonneg hα hβ hβα a n ht
      have hlint_E : ENNReal.ofReal (∫ t in Set.Ioo (0 : ℝ) 1, majorantSeries α β a n t ∂μ) =
          ∑' m : ℕ, ENNReal.ofReal (∫ t in Set.Ioo (0 : ℝ) 1,
            genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖ ∂μ) := by
        rw [ofReal_integral_eq_lintegral_ofReal hE_int hae_E, htonelli]
      have hsumm_A : Summable fun m : ℕ ↦ ∫ t in Set.Ioo (0 : ℝ) 1,
          genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖ ∂μ := by
        refine summable_of_sum_range_le (c := ∫ t in Set.Ioo (0 : ℝ) 1, majorantSeries α β a n t ∂μ)
          (fun m ↦ setIntegral_nonneg measurableSet_Ioo fun _ ht ↦
            mul_nonneg (kernelFactor_nonneg hα hβ hβα m n ht) (norm_nonneg _)) fun N ↦ ?_
        have hfin : ENNReal.ofReal (∑ m ∈ Finset.range N, ∫ t in Set.Ioo (0 : ℝ) 1,
            genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖ ∂μ) ≤
            ENNReal.ofReal (∫ t in Set.Ioo (0 : ℝ) 1, majorantSeries α β a n t ∂μ) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun m _ ↦ setIntegral_nonneg measurableSet_Ioo fun _ ht ↦
            mul_nonneg (kernelFactor_nonneg hα hβ hβα m n ht) (norm_nonneg _), hlint_E]
          exact CompleteLattice.summable.sum_le_tsum (Finset.range N) fun _ _ ↦ bot_le
        exact (ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg measurableSet_Ioo fun _ ht ↦
          majorantSeries_nonneg hα hβ hβα a n ht)).mp hfin
      have hA_eq : majorantIntegral μ α β a n =
          ∫ t in Set.Ioo (0 : ℝ) 1, majorantSeries α β a n t ∂μ := by
        rw [majorantIntegral_def]
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun m ↦ setIntegral_nonneg measurableSet_Ioo fun _ ht ↦
            mul_nonneg (kernelFactor_nonneg hα hβ hβα m n ht) (norm_nonneg _)) hsumm_A] at hlint_E
        exact (ENNReal.ofReal_eq_ofReal_iff
          (majorantIntegral_nonneg hα hβ hβα μ a n)
          (setIntegral_nonneg measurableSet_Ioo fun _ ht ↦
            majorantSeries_nonneg hα hβ hβα a n ht)).mp hlint_E.symm
      exact ⟨hE_int, hsumm_A, hA_eq⟩
    have hfin_norm : ∀ N : ℕ,
        (∑ n ∈ Finset.range N, weightLp2 α β p n * ‖genHilbertOp μ α β a n‖ ^ p) ≤
          (constMeasLpReal μ β p * ‖a‖) ^ p := by
      intro N
      have h_rhs_dom : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
          (∑ n ∈ Finset.range N, weightLp2 α β p n * majorantSeries α β a n t ^ p) ^ (1 / p) ≤
            constMeasLpIntegrand β p t * ‖a‖ := by
        intro t ht
        have hsum_w := summable_and_tsum_weightLp2_majorantSeries_rpow hα hβ hβα hp a.mem ht
        have hpartial : (∑ n ∈ Finset.range N, weightLp2 α β p n * majorantSeries α β a n t ^ p) ≤
            (constMeasLpIntegrand β p t * ‖a‖) ^ p := by
          have h1 : (1 - t) ^ (-(β + 1) * (p - 1)) * t ^ (-β - 1) =
              constMeasLpIntegrand β p t ^ p := by
            rw [constMeasLpIntegrand_def,
              Real.mul_rpow (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
                (Real.rpow_nonneg ht.1.le _),
              ← Real.rpow_mul (sub_nonneg.mpr ht.2.le), ← Real.rpow_mul ht.1.le]
            congr 2 <;> [field_simp [hp0.ne']; (field_simp [hp0.ne']; ring)]
          rw [Real.mul_rpow (constMeasLpIntegrand_nonneg β p ht) (norm_nonneg a), ← h1,
            a.norm_rpow_eq_tsum]
          exact (hsum_w.1.sum_le_tsum (Finset.range N) fun n _ ↦
            mul_nonneg (weightLp2_pos hβ hβα p n).le
              (Real.rpow_nonneg (majorantSeries_nonneg hα hβ hβα a n ht) _)).trans hsum_w.2
        calc
          (∑ n ∈ Finset.range N, weightLp2 α β p n * majorantSeries α β a n t ^ p) ^ (1 / p)
            ≤ ((constMeasLpIntegrand β p t * ‖a‖) ^ p) ^ (1 / p) :=
              Real.rpow_le_rpow (Finset.sum_nonneg fun n _ ↦
                mul_nonneg (weightLp2_pos hβ hβα p n).le
                  (Real.rpow_nonneg (majorantSeries_nonneg hα hβ hβα a n ht) _))
                hpartial (by positivity)
          _ = constMeasLpIntegrand β p t * ‖a‖ := by
              rw [← Real.rpow_mul (mul_nonneg (constMeasLpIntegrand_nonneg β p ht)
                (norm_nonneg a)), mul_one_div_cancel hp0.ne', Real.rpow_one]
      have h_rhs_meas : Measurable fun t : ℝ ↦
          (∑ n ∈ Finset.range N, weightLp2 α β p n * majorantSeries α β a n t ^ p) ^ (1 / p) := by
        refine Measurable.pow_const ?_ _
        refine Finset.measurable_sum _ fun n _ ↦ ?_
        refine measurable_const.mul (Measurable.pow_const ?_ _)
        rw [show majorantSeries α β a n =
            fun t : ℝ ↦ ∑' m : ℕ, genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖ from
          funext (majorantSeries_def α β a n)]
        exact Measurable.tsum fun m ↦ by fun_prop
      have h_rhs_int : IntegrableOn
          (fun t : ℝ ↦ (∑ n ∈ Finset.range N,
            weightLp2 α β p n * majorantSeries α β a n t ^ p) ^ (1 / p))
          (Set.Ioo (0 : ℝ) 1) μ := by
        refine (hint_const.mul_const ‖a‖).mono' h_rhs_meas.aestronglyMeasurable ?_
        rw [ae_restrict_iff' measurableSet_Ioo]
        exact Eventually.of_forall fun t ht ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (Finset.sum_nonneg fun n _ ↦
            mul_nonneg (weightLp2_pos hβ hβα p n).le
              (Real.rpow_nonneg (majorantSeries_nonneg hα hβ hβα a n ht) _)) _)]
          exact h_rhs_dom t ht
      have hmink := finset_minkowski_integral (w := weightLp2 α β p)
        (fun n ↦ (weightLp2_pos hβ hβα p n).le) hp
        (fun n t ht ↦ majorantSeries_nonneg hα hβ hβα a n ht)
        (fun n ↦ (hE_int_eq n).1) N h_rhs_int
      have hmink_pow : (∑ n ∈ Finset.range N,
          weightLp2 α β p n * (∫ t in Set.Ioo (0 : ℝ) 1, majorantSeries α β a n t ∂μ) ^ p) ≤
          (constMeasLpReal μ β p * ‖a‖) ^ p := by
        have hint_le : (∫ t in Set.Ioo (0 : ℝ) 1,
            (∑ n ∈ Finset.range N, weightLp2 α β p n * majorantSeries α β a n t ^ p) ^ (1 / p) ∂μ) ≤
            constMeasLpReal μ β p * ‖a‖ := by
          calc
            (∫ t in Set.Ioo (0 : ℝ) 1,
                (∑ n ∈ Finset.range N,
                  weightLp2 α β p n * majorantSeries α β a n t ^ p) ^ (1 / p) ∂μ)
              ≤ ∫ t in Set.Ioo (0 : ℝ) 1, constMeasLpIntegrand β p t * ‖a‖ ∂μ :=
                setIntegral_mono_on h_rhs_int (hint_const.mul_const ‖a‖) measurableSet_Ioo h_rhs_dom
            _ = constMeasLpReal μ β p * ‖a‖ := by
                rw [integral_mul_const, constMeasLpReal_def]
        calc
          (∑ n ∈ Finset.range N,
              weightLp2 α β p n * (∫ t in Set.Ioo (0 : ℝ) 1, majorantSeries α β a n t ∂μ) ^ p)
            = ((∑ n ∈ Finset.range N, weightLp2 α β p n *
                (∫ t in Set.Ioo (0 : ℝ) 1, majorantSeries α β a n t ∂μ) ^ p) ^ (1 / p)) ^ p := by
              rw [← Real.rpow_mul (Finset.sum_nonneg fun n _ ↦
                mul_nonneg (weightLp2_pos hβ hβα p n).le
                  (Real.rpow_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ ht ↦
                    majorantSeries_nonneg hα hβ hβα a n ht) _)),
                one_div_mul_cancel hp0.ne', Real.rpow_one]
          _ ≤ (constMeasLpReal μ β p * ‖a‖) ^ p :=
              Real.rpow_le_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun n _ ↦
                mul_nonneg (weightLp2_pos hβ hβα p n).le
                  (Real.rpow_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ ht ↦
                    majorantSeries_nonneg hα hβ hβα a n ht) _)) _)
                (hmink.trans hint_le) hp0.le
      calc
        (∑ n ∈ Finset.range N, weightLp2 α β p n * ‖genHilbertOp μ α β a n‖ ^ p)
          ≤ ∑ n ∈ Finset.range N,
              weightLp2 α β p n * (∫ t in Set.Ioo (0 : ℝ) 1, majorantSeries α β a n t ∂μ) ^ p := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            rw [← (hE_int_eq n).2.2]
            have hle := norm_genHilbertOp_le_majorantIntegral hα hβ hβα μ a n (hE_int_eq n).2.1
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (norm_nonneg _) hle hp0.le) (weightLp2_pos hβ hβα p n).le
        _ ≤ (constMeasLpReal μ β p * ‖a‖) ^ p := hmink_pow
    have hmem : MemWeightedSeqLp (weightLp2 α β p) p (genHilbertOp μ α β a) :=
      summable_of_sum_range_le
        (fun n ↦ mul_nonneg (weightLp2_pos hβ hβα p n).le (Real.rpow_nonneg (norm_nonneg _) _))
        hfin_norm
    have hnorm : weightedLpNorm (weightLp2 α β p) p (genHilbertOp μ α β a) ≤
        constMeasLpReal μ β p * ‖a‖ := by
      rw [weightedLpNorm_def]
      calc
        (∑' n : ℕ, weightLp2 α β p n * ‖genHilbertOp μ α β a n‖ ^ p) ^ (1 / p)
          ≤ ((constMeasLpReal μ β p * ‖a‖) ^ p) ^ (1 / p) :=
            Real.rpow_le_rpow (tsum_nonneg fun n ↦ mul_nonneg (weightLp2_pos hβ hβα p n).le
              (Real.rpow_nonneg (norm_nonneg _) _))
              (real_tsum_le_of_sum_range_le
                (fun n ↦ mul_nonneg (weightLp2_pos hβ hβα p n).le
                  (Real.rpow_nonneg (norm_nonneg _) _)) hmem hfin_norm) (by positivity)
        _ = constMeasLpReal μ β p * ‖a‖ := by
            rw [← Real.rpow_mul (mul_nonneg (constMeasLpReal_nonneg μ β p) (norm_nonneg a)),
              mul_one_div_cancel hp0.ne', Real.rpow_one]
    exact ⟨fun n ↦ (hE_int_eq n).2.1, hmem, hnorm⟩
  have hterm_summable : ∀ (a : WeightedSeqLp (weightLp1 α β p) p) (n : ℕ),
      Summable (genHilbertTerm μ α β a n) := by
    intro a n
    have hsumA := (h_majorant_bound a).1 n
    have hle : ∀ m : ℕ, ‖genHilbertTerm μ α β a n m‖ ≤
        ∫ t in Set.Ioo (0 : ℝ) 1,
          genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖ ∂μ := by
      intro m
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (kernelFactor_nonneg hα hβ hβα m n ht)]
    exact Summable.of_norm_bounded hsumA hle
  refine ⟨fun a ha n ↦ hterm_summable ⟨a, ha⟩ n,
    ⟨?_, ?_, ?_, constMeasLpReal μ β p, constMeasLpReal_nonneg μ β p, ?_⟩, ?_⟩
  · intro a b
    ext n
    exact genHilbertOp_add μ α β n (hterm_summable a n) (hterm_summable b n)
  · intro c a
    ext n
    exact genHilbertOp_smul μ α β c a n
  · intro a
    exact (h_majorant_bound a).2.1
  · intro a
    exact (h_majorant_bound a).2.2
  · intro a
    exact (h_majorant_bound a).2.2

/-- **Proposition 3.1 (`\label{i}`, operator norm upper bound)**: when
$\mathcal{C}_\mu(\beta, p) < \infty$, the continuous linear operator
`hbound.toCLM : WeightedSeqLp (weightLp1 α β p) p →L[ℂ] WeightedSeqLp (weightLp2 α β p) p`
satisfies `‖hbound.toCLM‖ ≤ constMeasLpReal μ β p`. -/
theorem norm_genHilbertOp_le_constMeasLpReal {μ : Measure ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Ioo (0 : ℝ) 1))]
    {α β p : ℝ} (hα : -1 < α) (hβ : -1 < β) (hβα : -1 < β - α) (hp : 1 ≤ p)
    [Fact (∀ n, 0 < weightLp1 α β p n)] [Fact (∀ n, 0 < weightLp2 α β p n)] [Fact (1 ≤ p)]
    (hfin : constMeasLp μ β p < ⊤) :
    ‖(isBoundedWeightedLpOp_genHilbertOp hα hβ hβα hp hfin).2.1.toCLM‖ ≤ constMeasLpReal μ β p :=
  (isBoundedWeightedLpOp_genHilbertOp hα hβ hβα hp hfin).2.1.norm_toCLM_le
    (constMeasLpReal_nonneg μ β p) (isBoundedWeightedLpOp_genHilbertOp hα hβ hβα hp hfin).2.2

end UpperBound

end Papers.arxiv_2504_19743
