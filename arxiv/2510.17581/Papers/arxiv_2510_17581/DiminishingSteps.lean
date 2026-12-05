module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Humberto Gimenes Macedo and Luís Felipe Bueno, "An Inexact General Descent Method with
Applications in Differential Equation-Constrained Optimization", arXiv:2510.17581 (v1),
https://arxiv.org/abs/2510.17581. Original paper copyright (c) 2025 Humberto Gimenes Macedo
and Luís Felipe Bueno, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Papers.arxiv_2510_17581.Convergence

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Diminishing Step-Size IGDM Convergence and SPD Preconditioned Directions

Formalization of Sections 4.3.2 and 4.4 (`sections/conv_theory.tex`) of Macedo and Bueno
(*An Inexact General Descent Method with Applications in Differential Equation-Constrained
Optimization*, `arXiv:2510.17581v1`): the oscillatory subsequence lemma (`lemma:isl`), global
convergence under diminishing square-summable non-summable step sizes and summable gradient errors
(`thm:c_a_ds`), and uniformly positive-definite symmetric preconditioned directions (`thm:sk_dir`)
in both primal (`H_k s_k = -g_k`) and inverse (`s_k = -B_k g_k`) formulations.

## Main declarations

* **Oscillatory subsequence lemma (`DiminishingSteps`)**:
  `igdm_oscillatory_tendsto_zero`, `igdm_oscillatory_tendsto_zero_of_liminf`.
* **Diminishing step-size convergence (`DiminishingSteps`)**:
  `igdm_diminishing_step_summable_weighted_sq`, `igdm_diminishing_step_tendsto_zero`,
  `igdm_diminishing_step_tendsto_grad_zero`, `igdm_diminishing_step_clusterPt_stationary`,
  `igdm_diminishing_step_convergence`.
* **Uniformly SPD preconditioned directions (`PreconditionedDirections`)**:
  `isGeneralDescentDir_of_isHermitian_eigenvalues_mem_Icc`,
  `isGeneralDescentDir_of_isSymm_eigenvalues_mem_Icc`,
  `exists_isGeneralDescentDir_of_isSymm_eigenvalues_mem_Icc`,
  `isGeneralDescentDir_of_inv_isHermitian_eigenvalues_mem_Icc`,
  `isGeneralDescentDir_of_inv_isSymm_eigenvalues_mem_Icc`.

## Source correspondence

Corresponds to `sections/conv_theory.tex` (`arXiv:2510.17581v1`):

* `\label{lemma:isl}` (`\eqref{eq:lim_norm_gine_0}`–`\eqref{eq:lim_norm_gine_r}`):
  `igdm_oscillatory_tendsto_zero`, `igdm_oscillatory_tendsto_zero_of_liminf`.
* `\label{thm:c_a_ds}` (`\eqref{tk_c1}`, `\eqref{tk_c2}`):
  `igdm_diminishing_step_summable_weighted_sq`, `igdm_diminishing_step_tendsto_zero`,
  `igdm_diminishing_step_tendsto_grad_zero`, `igdm_diminishing_step_clusterPt_stationary`,
  `igdm_diminishing_step_convergence`.
* `\label{thm:sk_dir}`: `isGeneralDescentDir_of_isHermitian_eigenvalues_mem_Icc`,
  `isGeneralDescentDir_of_isSymm_eigenvalues_mem_Icc`,
  `exists_isGeneralDescentDir_of_isSymm_eigenvalues_mem_Icc`,
  `isGeneralDescentDir_of_inv_isHermitian_eigenvalues_mem_Icc`,
  `isGeneralDescentDir_of_inv_isSymm_eigenvalues_mem_Icc`.

## Formalization Notes

In `sections/conv_theory.tex`, the proof of `\label{lemma:isl}` (lines 329–358) omits the
direction-bound factor `c₂'` in `\eqref{eq:diff_grad}` and divides by `L` in
`\eqref{eq:lim_norm_gine_3}` (requiring `0 < L`). The lemma statement itself holds for all
`0 ≤ L` and `0 < c₂'`, proved here by choosing tail threshold `ε ^ 2 / (18 * c₂ * max L 1)`.
-/

@[expose] public section

open Filter Matrix Set TauCeti Topology
open scoped InnerProductSpace Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2510_17581

/-! ### 1. Oscillatory Subsequence Lemma and Diminishing Step-Size Convergence -/

section DiminishingSteps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma tsum_tail_lt_of_summable {a : ℕ → ℝ} (ha_sum : Summable a) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → m ≤ n → (∑ k ∈ Finset.Ico m n, a k) < η := by
  have htend : Tendsto (fun M ↦ ∑ k ∈ Finset.range M, a k) atTop (𝓝 (∑' k, a k)) :=
    ha_sum.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (η / 2) (half_pos hη)
  refine ⟨N, fun m n hm hmn ↦ ?_⟩
  have h1 : (∑ k ∈ Finset.Ico m n, a k) =
      (∑ k ∈ Finset.range n, a k) - (∑ k ∈ Finset.range m, a k) := by
    rw [Finset.sum_Ico_eq_sub _ hmn]
  have hn := hN n (hm.trans hmn)
  have hm' := hN m hm
  rw [Real.dist_eq, abs_lt] at hn hm'
  linarith

/-- **Oscillatory subsequence lemma**: under `L`-smoothness, `z (k + 1) = z k + t k • s k`
with `0 < t k`, `‖s k‖ ≤ c₂ * ‖g k‖`, `‖g k - grad (z k)‖ ≤ δ k`, summable `δ`,
`∑' k, t k * ‖g k‖ ^ 2 < ∞`, and `∀ N ε, 0 < ε → ∃ k ≥ N, ‖g k‖ ≤ ε`, the inexact gradient
norms converge to zero: `Tendsto g atTop (𝓝 0)`. -/
theorem igdm_oscillatory_tendsto_zero {L c₂ : ℝ} {f : E → ℝ} {grad : E → E}
    (hf : HasLipschitzGrad L f grad) (hc₂ : 0 < c₂)
    {z g s : ℕ → E} {t δ : ℕ → ℝ} (hstep : ∀ k, z (k + 1) = z k + t k • s k)
    (ht_pos : ∀ k, 0 < t k) (hs_bound : ∀ k, ‖s k‖ ≤ c₂ * ‖g k‖)
    (hδ_sum : Summable δ) (herr : ∀ k, ‖g k - grad (z k)‖ ≤ δ k)
    (hw_sum : Summable (fun k ↦ t k * ‖g k‖ ^ 2))
    (hinf : ∀ N : ℕ, ∀ ε : ℝ, 0 < ε → ∃ k ≥ N, ‖g k‖ ≤ ε) :
    Tendsto g atTop (𝓝 0) := by
  by_contra hnot
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε_pos, hfreq⟩ := hnot
  have hfreq' : ∃ᶠ k in atTop, ε ≤ ‖g k‖ := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨k, hk, hge⟩ := hfreq N
    refine ⟨k, hk, ?_⟩
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hge
  obtain ⟨N₁, hN₁⟩ := tsum_tail_lt_of_summable hδ_sum (by linarith : 0 < ε / 12)
  let L_pos : ℝ := max L 1
  have hL_ge : L ≤ L_pos := le_max_left L 1
  have hL_pos : 0 < L_pos := lt_of_lt_of_le zero_lt_one (le_max_right L 1)
  have hη₂ : 0 < ε ^ 2 / (18 * c₂ * L_pos) := by positivity
  obtain ⟨N₂, hN₂⟩ := tsum_tail_lt_of_summable hw_sum hη₂
  let N₀ := max N₁ N₂
  have hcontra : ∀ M : ℕ, N₀ ≤ M → ‖g M‖ ≤ 2 * ε / 3 := by
    intro M hM
    by_cases hM_le : ‖g M‖ ≤ ε / 3
    · linarith
    · push Not at hM_le
      have hex_after : ∃ n, M < n ∧ ‖g n‖ ≤ ε / 3 := by
        obtain ⟨n, hn_ge, hn_le⟩ := hinf (M + 1) (ε / 3) (by positivity)
        exact ⟨n, by omega, hn_le⟩
      classical
      let n := Nat.find hex_after
      have hn_spec : M < n ∧ ‖g n‖ ≤ ε / 3 := Nat.find_spec hex_after
      have hmid : ∀ k ∈ Finset.Ico M n, ε / 3 < ‖g k‖ := by
        intro k hk
        rw [Finset.mem_Ico] at hk
        rcases eq_or_lt_of_le hk.1 with rfl | hMk
        · exact hM_le
        · by_contra hle
          push Not at hle
          exact Nat.find_min hex_after hk.2 ⟨hMk, hle⟩
      have hdiff_step : ∀ k, ‖g (k + 1) - g k‖ ≤ δ (k + 1) + L * (t k * (c₂ * ‖g k‖)) + δ k := by
        intro k
        have htri : ‖g (k + 1) - g k‖ ≤
            ‖g (k + 1) - grad (z (k + 1))‖ + ‖grad (z (k + 1)) - grad (z k)‖ +
              ‖grad (z k) - g k‖ := by
          calc
            ‖g (k + 1) - g k‖
                = ‖(g (k + 1) - grad (z (k + 1))) + (grad (z (k + 1)) - grad (z k)) +
                    (grad (z k) - g k)‖ := by congr 1; abel
            _ ≤ ‖(g (k + 1) - grad (z (k + 1))) + (grad (z (k + 1)) - grad (z k))‖ +
                  ‖grad (z k) - g k‖ := norm_add_le _ _
            _ ≤ ‖g (k + 1) - grad (z (k + 1))‖ + ‖grad (z (k + 1)) - grad (z k)‖ +
                  ‖grad (z k) - g k‖ := add_le_add (norm_add_le _ _) le_rfl
        have hlip : ‖grad (z (k + 1)) - grad (z k)‖ ≤ L * (t k * (c₂ * ‖g k‖)) := by
          refine (hf.lipschitz (z (k + 1)) (z k)).trans ?_
          rw [hstep k, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (ht_pos k).le]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hs_bound k) (ht_pos k).le) hf.nonneg
        have hrev : ‖grad (z k) - g k‖ ≤ δ k := by rw [norm_sub_rev]; exact herr k
        linarith [herr (k + 1)]
      have hdiff_sum :
          ‖g n - g M‖ ≤
            (∑ k ∈ Finset.Ico M n, δ (k + 1)) +
              L * c₂ * (∑ k ∈ Finset.Ico M n, t k * ‖g k‖) +
              (∑ k ∈ Finset.Ico M n, δ k) := by
        calc
          ‖g n - g M‖ = ‖∑ k ∈ Finset.Ico M n, (g (k + 1) - g k)‖ := by
              rw [Finset.sum_Ico_eq_sub _ hn_spec.1.le, Finset.sum_range_sub (fun k ↦ g k) n,
                Finset.sum_range_sub (fun k ↦ g k) M]
              congr 1; abel
          _ ≤ ∑ k ∈ Finset.Ico M n, ‖g (k + 1) - g k‖ := norm_sum_le _ _
          _ ≤ ∑ k ∈ Finset.Ico M n, (δ (k + 1) + L * (t k * (c₂ * ‖g k‖)) + δ k) :=
              Finset.sum_le_sum fun k _ ↦ hdiff_step k
          _ = (∑ k ∈ Finset.Ico M n, δ (k + 1)) +
                L * c₂ * (∑ k ∈ Finset.Ico M n, t k * ‖g k‖) +
                (∑ k ∈ Finset.Ico M n, δ k) := by
              simp only [Finset.sum_add_distrib, Finset.mul_sum]
              congr 1; congr 1
              refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hδ1 : (∑ k ∈ Finset.Ico M n, δ (k + 1)) < ε / 12 := by
        have hshift :
            (∑ k ∈ Finset.Ico M n, δ (k + 1)) = ∑ k ∈ Finset.Ico (M + 1) (n + 1), δ k := by
          rw [← Finset.sum_Ico_add' (fun k ↦ δ k) M n 1]
        rw [hshift]
        exact hN₁ (M + 1) (n + 1) (by omega) (by omega)
      have hδ2 : (∑ k ∈ Finset.Ico M n, δ k) < ε / 12 :=
        hN₁ M n ((le_max_left N₁ N₂).trans hM) hn_spec.1.le
      have hmid_sq : ∑ k ∈ Finset.Ico M n, t k * ‖g k‖ ≤
          (3 / ε) * ∑ k ∈ Finset.Ico M n, t k * ‖g k‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hgk := hmid k hk
        have hmul : t k * ‖g k‖ * (ε / 3) ≤ t k * ‖g k‖ * ‖g k‖ :=
          mul_le_mul_of_nonneg_left hgk.le (mul_nonneg (ht_pos k).le (norm_nonneg _))
        have : 3 / ε * (t k * ‖g k‖ ^ 2) = (3 / ε) * (t k * ‖g k‖ * ‖g k‖) := by ring
        rw [this]
        have h3ε : 0 < 3 / ε := by positivity
        calc
          t k * ‖g k‖ = (3 / ε) * (t k * ‖g k‖ * (ε / 3)) := by field_simp [hε_pos.ne']
          _ ≤ (3 / ε) * (t k * ‖g k‖ * ‖g k‖) := mul_le_mul_of_nonneg_left hmul h3ε.le
      have hw_tail : (∑ k ∈ Finset.Ico M n, t k * ‖g k‖ ^ 2) < ε ^ 2 / (18 * c₂ * L_pos) :=
        hN₂ M n ((le_max_right N₁ N₂).trans hM) hn_spec.1.le
      have hL_term : L * c₂ * (∑ k ∈ Finset.Ico M n, t k * ‖g k‖) ≤ ε / 6 := by
        have h1 : L * c₂ * (∑ k ∈ Finset.Ico M n, t k * ‖g k‖) ≤
            L_pos * c₂ * ((3 / ε) * ∑ k ∈ Finset.Ico M n, t k * ‖g k‖ ^ 2) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hL_ge hc₂.le) hmid_sq
            (Finset.sum_nonneg fun k _ ↦ mul_nonneg (ht_pos k).le (norm_nonneg _))
            (mul_nonneg hL_pos.le hc₂.le)
        have h2 : L_pos * c₂ * ((3 / ε) * ∑ k ∈ Finset.Ico M n, t k * ‖g k‖ ^ 2) ≤
            L_pos * c₂ * ((3 / ε) * (ε ^ 2 / (18 * c₂ * L_pos))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw_tail.le (by positivity))
            (by positivity)
        have h3 : L_pos * c₂ * ((3 / ε) * (ε ^ 2 / (18 * c₂ * L_pos))) = ε / 6 := by
          field_simp [hε_pos.ne', hc₂.ne', hL_pos.ne']
          ring
        linarith
      have hgn : ‖g M‖ ≤ ‖g n‖ + ‖g n - g M‖ := by
        calc
          ‖g M‖ = ‖g n - (g n - g M)‖ := by congr 1; abel
          _ ≤ ‖g n‖ + ‖g n - g M‖ := norm_sub_le _ _
      linarith [hn_spec.2]
  rw [Filter.frequently_atTop] at hfreq'
  obtain ⟨M, hMN, hMε⟩ := hfreq' N₀
  linarith [hcontra M hMN]

/-- Variant of `igdm_oscillatory_tendsto_zero` taking
`Filter.liminf (fun k ↦ (‖g k‖ : EReal)) atTop = 0`. -/
theorem igdm_oscillatory_tendsto_zero_of_liminf {L c₂ : ℝ} {f : E → ℝ} {grad : E → E}
    (hf : HasLipschitzGrad L f grad) (hc₂ : 0 < c₂)
    {z g s : ℕ → E} {t δ : ℕ → ℝ} (hstep : ∀ k, z (k + 1) = z k + t k • s k)
    (ht_pos : ∀ k, 0 < t k) (hs_bound : ∀ k, ‖s k‖ ≤ c₂ * ‖g k‖)
    (hδ_sum : Summable δ) (herr : ∀ k, ‖g k - grad (z k)‖ ≤ δ k)
    (hw_sum : Summable (fun k ↦ t k * ‖g k‖ ^ 2))
    (hliminf : Filter.liminf (fun k ↦ (‖g k‖ : EReal)) atTop = 0) :
    Tendsto g atTop (𝓝 0) := by
  refine igdm_oscillatory_tendsto_zero hf hc₂ hstep ht_pos hs_bound hδ_sum herr hw_sum
    fun N ε hε ↦ ?_
  have hfreq : ∃ᶠ k in atTop, (‖g k‖ : EReal) < (ε : EReal) := by
    by_contra hnot
    rw [Filter.not_frequently] at hnot
    have hev : ∀ᶠ k in atTop, (ε : EReal) ≤ (‖g k‖ : EReal) :=
      hnot.mono fun k hk ↦ not_lt.1 hk
    have hle : (ε : EReal) ≤ Filter.liminf (fun k ↦ (‖g k‖ : EReal)) atTop := by
      rw [Filter.liminf_eq]
      exact le_sSup hev
    rw [hliminf] at hle
    exact not_le_of_gt (EReal.coe_pos.2 hε) hle
  rw [Filter.frequently_atTop] at hfreq
  obtain ⟨k, hk, hk_lt⟩ := hfreq N
  exact ⟨k, hk, (EReal.coe_lt_coe_iff.1 hk_lt).le⟩

/-- Under diminishing square-summable, non-summable step sizes and summable gradient-error
tolerances, the weighted sum `∑' k, t k * ‖g k‖ ^ 2` is finite. -/
theorem igdm_diminishing_step_summable_weighted_sq {L c₁ c₂ : ℝ} {f : E → ℝ} {grad : E → E}
    (hf : HasLipschitzGrad L f grad) (hf_bdd : BddBelow (Set.range f))
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {z g s : ℕ → E} {t δ : ℕ → ℝ} (hstep : ∀ k, z (k + 1) = z k + t k • s k)
    (ht_pos : ∀ k, 0 < t k) (ht_sq_sum : Summable (fun k ↦ t k ^ 2))
    (hdir : IsGeneralDescentDir g s c₁ c₂)
    (hδ_nonneg : ∀ k, 0 ≤ δ k) (hδ_sum : Summable δ)
    (herr : ∀ k, ‖g k - grad (z k)‖ ≤ δ k) :
    Summable (fun k ↦ t k * ‖g k‖ ^ 2) := by
  have ht0 : Tendsto t atTop (𝓝 0) := by
    have hsq0 := ht_sq_sum.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at hsq0 ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hsq0 (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun k hk ↦ ?_⟩
    have h1 := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ht_pos k).le]
    nlinarith [(ht_pos k).le]
  have hL' : 0 < L + 1 := by linarith [hf.nonneg]
  have hbound : 0 < c₁ / (c₂ ^ 2 * (L + 1)) := by positivity
  rw [Metric.tendsto_atTop] at ht0
  obtain ⟨k₁, hk₁⟩ := ht0 (c₁ / (c₂ ^ 2 * (L + 1))) hbound
  have hδ0 : Tendsto δ atTop (𝓝 0) := hδ_sum.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at hδ0
  obtain ⟨k₂, hk₂⟩ := hδ0 1 zero_lt_one
  have hδ_sq_sum : Summable (fun k ↦ δ k ^ 2 / 2) := by
    rw [← summable_nat_add_iff k₂]
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      ((hδ_sum.comp_injective (add_left_injective k₂)).mul_left (1 / 2 : ℝ))
    have hle1 : δ (n + k₂) ≤ 1 := by
      have := hk₂ (n + k₂) (Nat.le_add_left k₂ n)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hδ_nonneg _)] at this
      exact this.le
    calc
      δ (n + k₂) ^ 2 / 2 = (1 / 2 : ℝ) * (δ (n + k₂) * δ (n + k₂)) := by ring
      _ ≤ (1 / 2 : ℝ) * (1 * δ (n + k₂)) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hle1 (hδ_nonneg _)) (by norm_num)
      _ = 1 / 2 * δ (n + k₂) := by ring
  obtain ⟨m, hm⟩ := hf_bdd
  have hstep_k₁ : ∀ n : ℕ, (c₁ / 2) * (t (n + k₁) * ‖g (n + k₁)‖ ^ 2) ≤
      f (z (n + k₁)) - f (z (n + k₁ + 1)) + δ (n + k₁) ^ 2 / 2 := by
    intro n
    have hidl := inexact_descent_lemma hf hstep ht_pos hdir herr (n + k₁)
    have ht_le : t (n + k₁) ≤ c₁ / (c₂ ^ 2 * (L + 1)) := by
      have := hk₁ (n + k₁) (Nat.le_add_left k₁ n)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (ht_pos _).le] at this
      exact this.le
    have hcoeff : c₁ / 2 ≤ c₁ - c₂ ^ 2 * ((L + 1) * t (n + k₁) / 2) := by
      have hden_pos : 0 < c₂ ^ 2 * (L + 1) := by positivity
      have hmul : c₂ ^ 2 * (L + 1) * t (n + k₁) ≤ c₁ := (le_div_iff₀' hden_pos).1 ht_le
      linarith
    have hmul_c : (c₁ / 2) * (t (n + k₁) * ‖g (n + k₁)‖ ^ 2) ≤
        t (n + k₁) * (c₁ - c₂ ^ 2 * ((L + 1) * t (n + k₁) / 2)) * ‖g (n + k₁)‖ ^ 2 := by
      have : (c₁ / 2) * (t (n + k₁) * ‖g (n + k₁)‖ ^ 2) =
          t (n + k₁) * (c₁ / 2) * ‖g (n + k₁)‖ ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcoeff (ht_pos _).le) (sq_nonneg _)
    linarith
  have htail_sum : Summable (fun n ↦ t (n + k₁) * ‖g (n + k₁)‖ ^ 2) := by
    have hc₁_half : 0 < c₁ / 2 := by positivity
    have hδ_tail : Summable (fun n ↦ δ (n + k₁) ^ 2 / 2) :=
      hδ_sq_sum.comp_injective (add_left_injective k₁)
    refine summable_of_sum_range_le (fun n ↦ mul_nonneg (ht_pos _).le (sq_nonneg _))
      (c := (f (z k₁) - m + ∑' n, δ (n + k₁) ^ 2 / 2) / (c₁ / 2)) fun K ↦ ?_
    rw [le_div_iff₀' hc₁_half]
    calc
      (c₁ / 2) * ∑ n ∈ Finset.range K, t (n + k₁) * ‖g (n + k₁)‖ ^ 2
          = ∑ n ∈ Finset.range K, (c₁ / 2) * (t (n + k₁) * ‖g (n + k₁)‖ ^ 2) := by
            rw [Finset.mul_sum]
      _ ≤ ∑ n ∈ Finset.range K,
            ((f (z (n + k₁)) - f (z (n + k₁ + 1))) + δ (n + k₁) ^ 2 / 2) :=
            Finset.sum_le_sum fun n _ ↦ hstep_k₁ n
      _ = (∑ n ∈ Finset.range K, (f (z (n + k₁)) - f (z (n + k₁ + 1)))) +
            ∑ n ∈ Finset.range K, δ (n + k₁) ^ 2 / 2 := Finset.sum_add_distrib
      _ = (f (z k₁) - f (z (K + k₁))) + ∑ n ∈ Finset.range K, δ (n + k₁) ^ 2 / 2 := by
            congr 1
            have hsub := Finset.sum_range_sub' (fun n ↦ f (z (n + k₁))) K
            simpa only [zero_add, add_right_comm] using hsub
      _ ≤ (f (z k₁) - m) + ∑' n, δ (n + k₁) ^ 2 / 2 := by
            have hmK : m ≤ f (z (K + k₁)) := hm ⟨z (K + k₁), rfl⟩
            have hsum_le : ∑ n ∈ Finset.range K, δ (n + k₁) ^ 2 / 2 ≤
                ∑' n, δ (n + k₁) ^ 2 / 2 :=
              hδ_tail.sum_le_tsum (Finset.range K) (fun _ _ ↦ by positivity)
            linarith
  exact (summable_nat_add_iff k₁).1 htail_sum

/-- **Global convergence under diminishing step sizes**: if `f` is `L`-smooth and bounded below,
`δ k ≥ 0` is summable, and the positive step sizes `t k > 0` satisfy `∑ t k ^ 2 < ∞` and
`∑ t k = ∞` (`¬ Summable t`), then `g k → 0`. -/
theorem igdm_diminishing_step_tendsto_zero {L c₁ c₂ : ℝ} {f : E → ℝ} {grad : E → E}
    (hf : HasLipschitzGrad L f grad) (hf_bdd : BddBelow (Set.range f))
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {z g s : ℕ → E} {t δ : ℕ → ℝ} (hstep : ∀ k, z (k + 1) = z k + t k • s k)
    (ht_pos : ∀ k, 0 < t k) (ht_sq_sum : Summable (fun k ↦ t k ^ 2))
    (ht_not_sum : ¬ Summable t) (hdir : IsGeneralDescentDir g s c₁ c₂)
    (hδ_nonneg : ∀ k, 0 ≤ δ k) (hδ_sum : Summable δ)
    (herr : ∀ k, ‖g k - grad (z k)‖ ≤ δ k) :
    Tendsto g atTop (𝓝 0) := by
  have hw_sum := igdm_diminishing_step_summable_weighted_sq hf hf_bdd hc₁ hc₂ hstep ht_pos
    ht_sq_sum hdir hδ_nonneg hδ_sum herr
  refine igdm_oscillatory_tendsto_zero hf hc₂ hstep ht_pos (fun k ↦ (hdir k).2)
    hδ_sum herr hw_sum fun N ε hε ↦ ?_
  by_contra hge
  push Not at hge
  have htail_le : ∀ n : ℕ, t (n + N) ≤ (1 / ε ^ 2) * (t (n + N) * ‖g (n + N)‖ ^ 2) := by
    intro n
    have hgt : ε < ‖g (n + N)‖ := hge (n + N) (Nat.le_add_left N n)
    have hsq : ε ^ 2 ≤ ‖g (n + N)‖ ^ 2 := by nlinarith
    have ht_nn : 0 ≤ t (n + N) := (ht_pos (n + N)).le
    have hmul : ε ^ 2 * t (n + N) ≤ t (n + N) * ‖g (n + N)‖ ^ 2 := by nlinarith
    calc
      t (n + N) = (1 / ε ^ 2) * (ε ^ 2 * t (n + N)) := by field_simp [hε.ne']
      _ ≤ (1 / ε ^ 2) * (t (n + N) * ‖g (n + N)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
  have ht_tail : Summable (fun n ↦ t (n + N)) :=
    Summable.of_nonneg_of_le (fun n ↦ (ht_pos _).le) htail_le
      ((hw_sum.comp_injective (add_left_injective N)).mul_left (1 / ε ^ 2))
  exact ht_not_sum ((summable_nat_add_iff N).1 ht_tail)

/-- Global convergence of exact gradients `grad (z k) → 0` under diminishing step sizes. -/
theorem igdm_diminishing_step_tendsto_grad_zero {L c₁ c₂ : ℝ} {f : E → ℝ} {grad : E → E}
    (hf : HasLipschitzGrad L f grad) (hf_bdd : BddBelow (Set.range f))
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {z g s : ℕ → E} {t δ : ℕ → ℝ} (hstep : ∀ k, z (k + 1) = z k + t k • s k)
    (ht_pos : ∀ k, 0 < t k) (ht_sq_sum : Summable (fun k ↦ t k ^ 2))
    (ht_not_sum : ¬ Summable t) (hdir : IsGeneralDescentDir g s c₁ c₂)
    (hδ_nonneg : ∀ k, 0 ≤ δ k) (hδ_sum : Summable δ)
    (herr : ∀ k, ‖g k - grad (z k)‖ ≤ δ k) :
    Tendsto (fun k ↦ grad (z k)) atTop (𝓝 0) := by
  have hg0 := igdm_diminishing_step_tendsto_zero hf hf_bdd hc₁ hc₂ hstep ht_pos ht_sq_sum
    ht_not_sum hdir hδ_nonneg hδ_sum herr
  have hδ0 : Tendsto δ atTop (𝓝 0) := hδ_sum.tendsto_atTop_zero
  rw [tendsto_zero_iff_norm_tendsto_zero] at hg0 ⊢
  refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_) (by simpa using hg0.add hδ0)
  calc
    ‖grad (z k)‖ = ‖(grad (z k) - g k) + g k‖ := by abel_nf
    _ ≤ ‖grad (z k) - g k‖ + ‖g k‖ := norm_add_le _ _
    _ = ‖g k - grad (z k)‖ + ‖g k‖ := by rw [norm_sub_rev]
    _ ≤ δ k + ‖g k‖ := add_le_add (herr k) le_rfl
    _ = ‖g k‖ + δ k := add_comm _ _

/-- Every cluster point `zStar` of the diminishing-step-size IGDM sequence is stationary:
`grad zStar = 0`. -/
theorem igdm_diminishing_step_clusterPt_stationary {L c₁ c₂ : ℝ} {f : E → ℝ} {grad : E → E}
    (hf : HasLipschitzGrad L f grad) (hf_bdd : BddBelow (Set.range f))
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {z g s : ℕ → E} {t δ : ℕ → ℝ} (hstep : ∀ k, z (k + 1) = z k + t k • s k)
    (ht_pos : ∀ k, 0 < t k) (ht_sq_sum : Summable (fun k ↦ t k ^ 2))
    (ht_not_sum : ¬ Summable t) (hdir : IsGeneralDescentDir g s c₁ c₂)
    (hδ_nonneg : ∀ k, 0 ≤ δ k) (hδ_sum : Summable δ)
    (herr : ∀ k, ‖g k - grad (z k)‖ ≤ δ k)
    {zStar : E} (hz : MapClusterPt zStar atTop z) :
    grad zStar = 0 := by
  have hgrad0 := igdm_diminishing_step_tendsto_grad_zero hf hf_bdd hc₁ hc₂ hstep ht_pos ht_sq_sum
    ht_not_sum hdir hδ_nonneg hδ_sum herr
  have hclust : ClusterPt (grad zStar) (map (fun k ↦ grad (z k)) atTop) :=
    hz.map hf.continuous_grad.continuousAt tendsto_map
  have hne : NeBot (𝓝 (grad zStar) ⊓ 𝓝 (0 : E)) :=
    hclust.neBot.mono (inf_le_inf_left _ hgrad0)
  exact eq_of_nhds_neBot hne

/-- **Diminishing Step-Size IGDM Convergence**: under square-summable, non-summable positive steps
and summable gradient errors, both `g k → 0` and `grad (z k) → 0`, and every cluster point is
stationary. -/
theorem igdm_diminishing_step_convergence {L c₁ c₂ : ℝ} {f : E → ℝ} {grad : E → E}
    (hf : HasLipschitzGrad L f grad) (hf_bdd : BddBelow (Set.range f))
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {z g s : ℕ → E} {t δ : ℕ → ℝ} (hstep : ∀ k, z (k + 1) = z k + t k • s k)
    (ht_pos : ∀ k, 0 < t k) (ht_sq_sum : Summable (fun k ↦ t k ^ 2))
    (ht_not_sum : ¬ Summable t) (hdir : IsGeneralDescentDir g s c₁ c₂)
    (hδ_nonneg : ∀ k, 0 ≤ δ k) (hδ_sum : Summable δ)
    (herr : ∀ k, ‖g k - grad (z k)‖ ≤ δ k) :
    Tendsto g atTop (𝓝 0) ∧
      Tendsto (fun k ↦ grad (z k)) atTop (𝓝 0) ∧
      ∀ zStar, MapClusterPt zStar atTop z → grad zStar = 0 :=
  ⟨igdm_diminishing_step_tendsto_zero hf hf_bdd hc₁ hc₂ hstep ht_pos ht_sq_sum ht_not_sum hdir
      hδ_nonneg hδ_sum herr,
    igdm_diminishing_step_tendsto_grad_zero hf hf_bdd hc₁ hc₂ hstep ht_pos ht_sq_sum ht_not_sum
      hdir hδ_nonneg hδ_sum herr,
    fun _ hz ↦ igdm_diminishing_step_clusterPt_stationary hf hf_bdd hc₁ hc₂ hstep ht_pos
      ht_sq_sum ht_not_sum hdir hδ_nonneg hδ_sum herr hz⟩

end DiminishingSteps

/-! ### 2. Uniformly Positive-Definite Preconditioned Descent Directions -/

section PreconditionedDirections

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Uniformly positive-definite preconditioned directions** (`IsHermitian` hypothesis): if `H k`
is Hermitian over `ℝ` with `0 < μ`, all eigenvalues in `[μ, η]`, and `H k *ᵥ s k = -g k` in
`EuclideanSpace ℝ ι`, then `s` satisfies `IsGeneralDescentDir g s (1 / η) (1 / μ)`. -/
theorem isGeneralDescentDir_of_isHermitian_eigenvalues_mem_Icc
    {H : ℕ → Matrix ι ι ℝ} (hH : ∀ k, (H k).IsHermitian)
    {μ η : ℝ} (hμ : 0 < μ)
    (heig : ∀ k i, μ ≤ (hH k).eigenvalues i ∧ (hH k).eigenvalues i ≤ η)
    {g s : ℕ → EuclideanSpace ℝ ι}
    (hsol : ∀ k, (H k).toEuclideanLin (s k) = -g k) :
    IsGeneralDescentDir g s (1 / η) (1 / μ) := by
  intro k
  by_cases hne : IsEmpty ι
  · have hgk : g k = 0 := Subsingleton.elim _ _
    have hsk : s k = 0 := Subsingleton.elim _ _
    simp [hgk, hsk]
  · rw [not_isEmpty_iff] at hne
    have : Nonempty ι := hne
    have hH_herm : (H k).IsHermitian := hH k
    have hmin_ge : μ ≤ hH_herm.minEigenvalue := by
      obtain ⟨i, hi⟩ := hH_herm.isLeast_range_eigenvalues_minEigenvalue.1
      rw [← hi]
      exact (heig k i).1
    have hmax_le : hH_herm.maxEigenvalue ≤ η := by
      obtain ⟨i, hi⟩ := hH_herm.isGreatest_range_eigenvalues_maxEigenvalue.1
      rw [← hi]
      exact (heig k i).2
    have hposdef : (H k).PosDef :=
      hH_herm.posDef_iff_minEigenvalue_pos.2 (lt_of_lt_of_le hμ hmin_ge)
    have hinv_sol : s k = -((H k)⁻¹.toEuclideanLin (g k)) := by
      have hdet : IsUnit (H k).det := (Matrix.isUnit_iff_isUnit_det _).mp hposdef.isUnit
      apply WithLp.ofLp_injective 2
      have hsol_vec : H k *ᵥ (s k).ofLp = -(g k).ofLp :=
        congrArg WithLp.ofLp (hsol k)
      calc
        (s k).ofLp = ((H k)⁻¹ * H k) *ᵥ (s k).ofLp := by rw [nonsing_inv_mul _ hdet, one_mulVec]
        _ = (H k)⁻¹ *ᵥ (H k *ᵥ (s k).ofLp) := by rw [mulVec_mulVec]
        _ = -((H k)⁻¹ *ᵥ (g k).ofLp) := by rw [hsol_vec, mulVec_neg]
    have hquad := (hposdef.inv_quadratic_bounds (g k)).1
    have hnorm_H_pos : 0 < ‖H k‖ := by
      obtain ⟨i₀⟩ := hne
      rw [hposdef.posSemidef.l2_opNorm_eq_maxEigenvalue]
      exact lt_of_lt_of_le (lt_of_lt_of_le hμ hmin_ge)
        ((hH_herm.minEigenvalue_le_eigenvalues i₀).trans (hH_herm.eigenvalues_le_maxEigenvalue i₀))
    have hnorm_H_le : ‖H k‖ ≤ η := by
      rw [hposdef.posSemidef.l2_opNorm_eq_maxEigenvalue]
      exact hmax_le
    have hc₁ : 1 / η * ‖g k‖ ^ 2 ≤ -⟪g k, s k⟫_ℝ := by
      have hinner_eq : -⟪g k, s k⟫_ℝ = ⟪g k, (H k)⁻¹.toEuclideanLin (g k)⟫_ℝ := by
        rw [hinv_sol, inner_neg_right, neg_neg]
      rw [hinner_eq]
      have hinv_le : 1 / η ≤ ‖H k‖⁻¹ := by
        rw [one_div]
        exact inv_anti₀ hnorm_H_pos hnorm_H_le
      exact (mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _)).trans
        (by simpa only [RCLike.re_to_real] using hquad)
    have hc₂ : ‖s k‖ ≤ 1 / μ * ‖g k‖ := by
      rw [hinv_sol, norm_neg]
      have hinv_le : hH_herm.minEigenvalue⁻¹ ≤ 1 / μ := by
        rw [one_div]
        exact inv_anti₀ hμ hmin_ge
      exact (hposdef.norm_toEuclideanLin_inv_le (g k)).trans
        (mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _))
    exact ⟨hc₁, hc₂⟩

/-- **Uniformly positive-definite preconditioned directions** (`Matrix.IsSymm` hypothesis): if
`H k` is real symmetric with `0 < μ`, all eigenvalues in `[μ, η]`, and `H k *ᵥ s k = -g k`, then
`s` satisfies `IsGeneralDescentDir g s (1 / η) (1 / μ)`. -/
theorem isGeneralDescentDir_of_isSymm_eigenvalues_mem_Icc
    {H : ℕ → Matrix ι ι ℝ} (hH : ∀ k, (H k).IsSymm)
    {μ η : ℝ} (hμ : 0 < μ)
    (heig : ∀ k i, μ ≤ (Matrix.isHermitian_iff_isSymm.mpr (hH k)).eigenvalues i ∧
      (Matrix.isHermitian_iff_isSymm.mpr (hH k)).eigenvalues i ≤ η)
    {g s : ℕ → EuclideanSpace ℝ ι}
    (hsol : ∀ k, (H k).toEuclideanLin (s k) = -g k) :
    IsGeneralDescentDir g s (1 / η) (1 / μ) :=
  isGeneralDescentDir_of_isHermitian_eigenvalues_mem_Icc
    (fun k ↦ Matrix.isHermitian_iff_isSymm.mpr (hH k)) hμ heig hsol

/-- Existential form of `isGeneralDescentDir_of_isSymm_eigenvalues_mem_Icc`: for real symmetric
matrices `H k` with eigenvalues uniformly in `[μ, η]` (`0 < μ`, `0 < η`), there exist constants
`c₁ > 0` and `c₂ > 0` satisfying `IsGeneralDescentDir g s c₁ c₂`. -/
theorem exists_isGeneralDescentDir_of_isSymm_eigenvalues_mem_Icc
    {H : ℕ → Matrix ι ι ℝ} (hH : ∀ k, (H k).IsSymm)
    {μ η : ℝ} (hμ : 0 < μ) (hη : 0 < η)
    (heig : ∀ k i, μ ≤ (Matrix.isHermitian_iff_isSymm.mpr (hH k)).eigenvalues i ∧
      (Matrix.isHermitian_iff_isSymm.mpr (hH k)).eigenvalues i ≤ η)
    {g s : ℕ → EuclideanSpace ℝ ι}
    (hsol : ∀ k, (H k).toEuclideanLin (s k) = -g k) :
    ∃ c₁ > 0, ∃ c₂ > 0, IsGeneralDescentDir g s c₁ c₂ :=
  ⟨1 / η, one_div_pos.2 hη, 1 / μ, one_div_pos.2 hμ,
    isGeneralDescentDir_of_isSymm_eigenvalues_mem_Icc hH hμ heig hsol⟩

/-- **Inverse-Hessian preconditioned descent direction** (`IsHermitian` hypothesis): if `B k` is
real symmetric with eigenvalues uniformly in `[μ, η]` (`0 < μ`) and `s k = -(B k *ᵥ g k)`, then
`s` satisfies `IsGeneralDescentDir g s μ η`. -/
theorem isGeneralDescentDir_of_inv_isHermitian_eigenvalues_mem_Icc
    {B : ℕ → Matrix ι ι ℝ} (hB : ∀ k, (B k).IsHermitian)
    {μ η : ℝ} (hμ : 0 < μ)
    (heig : ∀ k i, μ ≤ (hB k).eigenvalues i ∧ (hB k).eigenvalues i ≤ η)
    {g s : ℕ → EuclideanSpace ℝ ι}
    (hsol : ∀ k, s k = -((B k).toEuclideanLin (g k))) :
    IsGeneralDescentDir g s μ η := by
  intro k
  by_cases hne : IsEmpty ι
  · have hgk : g k = 0 := Subsingleton.elim _ _
    have hsk : s k = 0 := Subsingleton.elim _ _
    simp [hgk, hsk]
  · rw [not_isEmpty_iff] at hne
    have : Nonempty ι := hne
    have hBk : (B k).IsHermitian := hB k
    have hmin_ge : μ ≤ hBk.minEigenvalue := by
      obtain ⟨i, hi⟩ := hBk.isLeast_range_eigenvalues_minEigenvalue.1
      rw [← hi]
      exact (heig k i).1
    have hmax_le : hBk.maxEigenvalue ≤ η := by
      obtain ⟨i, hi⟩ := hBk.isGreatest_range_eigenvalues_maxEigenvalue.1
      rw [← hi]
      exact (heig k i).2
    have hposdef : (B k).PosDef :=
      hBk.posDef_iff_minEigenvalue_pos.2 (lt_of_lt_of_le hμ hmin_ge)
    have hc₁ : μ * ‖g k‖ ^ 2 ≤ -⟪g k, s k⟫_ℝ := by
      rw [hsol k, inner_neg_right, neg_neg]
      have hquad := hBk.minEigenvalue_mul_norm_sq_le_re_inner (g k)
      simp only [RCLike.re_to_real] at hquad
      exact (mul_le_mul_of_nonneg_right hmin_ge (sq_nonneg _)).trans hquad
    have hc₂ : ‖s k‖ ≤ η * ‖g k‖ := by
      rw [hsol k, norm_neg]
      have hclm : ‖(B k).toEuclideanLin (g k)‖ ≤ ‖B k‖ * ‖g k‖ := by
        have hlin : (B k).toEuclideanLin (g k) =
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (B k)) (g k) := by
          rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]; rfl
        rw [hlin, ← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℝ) (B k)]
        exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (B k)).le_opNorm (g k)
      have hnorm_le : ‖B k‖ ≤ η := by
        rw [hposdef.posSemidef.l2_opNorm_eq_maxEigenvalue]
        exact hmax_le
      exact hclm.trans (mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg _))
    exact ⟨hc₁, hc₂⟩

/-- **Inverse-Hessian preconditioned descent direction** (`Matrix.IsSymm` hypothesis): if `B k`
is real symmetric with eigenvalues uniformly in `[μ, η]` (`0 < μ`) and `s k = -(B k *ᵥ g k)`, then
`s` satisfies `IsGeneralDescentDir g s μ η`. -/
theorem isGeneralDescentDir_of_inv_isSymm_eigenvalues_mem_Icc
    {B : ℕ → Matrix ι ι ℝ} (hB : ∀ k, (B k).IsSymm)
    {μ η : ℝ} (hμ : 0 < μ)
    (heig : ∀ k i, μ ≤ (Matrix.isHermitian_iff_isSymm.mpr (hB k)).eigenvalues i ∧
      (Matrix.isHermitian_iff_isSymm.mpr (hB k)).eigenvalues i ≤ η)
    {g s : ℕ → EuclideanSpace ℝ ι}
    (hsol : ∀ k, s k = -((B k).toEuclideanLin (g k))) :
    IsGeneralDescentDir g s μ η :=
  isGeneralDescentDir_of_inv_isHermitian_eigenvalues_mem_Icc
    (fun k ↦ Matrix.isHermitian_iff_isSymm.mpr (hB k)) hμ heig hsol

end PreconditionedDirections

end Papers.arxiv_2510_17581

end
