module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeganeh Alimohammadi, Kiana Asgari,
   "Mallows Model with Learned Distance Metrics: Sampling and Maximum Likelihood Estimation",
   arXiv:2507.08108, https://arxiv.org/abs/2507.08108. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Title: Mallows Model with Learned Distance Metrics: Sampling and Maximum Likelihood Estimation
Authors: Yeganeh Alimohammadi, Kiana Asgari
Source: arXiv:2507.08108 (v1), https://arxiv.org/abs/2507.08108
Copyright: Copyright © 2025 Yeganeh Alimohammadi, Kiana Asgari
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode)
Disclaimer of warranties: Provided as-is without warranties (see CC BY 4.0 Section 5).
Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from the source.
Non-endorsement notice: Neither the authors nor the licensor endorse this adaptation.
-/

public import Mathlib.Topology.Maps.Proper.Basic
public import «Papers».arxiv_2507_08108.IdentifiabilityJacobian

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue
import «Papers».arxiv_2507_08108.IdentifiabilityUniformSix

/-!
# Identifiability, Fisher Information, and Auxiliary-Map Analysis (`arXiv:2507.08108v1`)

This module is the top-level entry point for Section 2.2 and Appendix B.2
(`\label{lm: identifiable}`, `\label{lem:local_invertibility}`, `\label{lem:properness}`) of
`arXiv:2507.08108v1`, re-exporting `IdentifiabilityScore`, `IdentifiabilityFisher`, and
`IdentifiabilityJacobian`, and establishing the compiling counterexamples for the off-diagonal
Jacobian and properness claims under standard Lean axioms:

1. **Likelihood, score maps, Fisher information, and global KL identifiability**
   (re-exported from `IdentifiabilityScore` and `IdentifiabilityFisher`):
   * `mallowsEmpiricalLogLik`, `mallowsPopLogLik`, `mallowsAuxMap`, `mallowsEmpiricalScore`,
     `mallowsPopScore`, `hasStrictFDerivAt_mallowsEmpiricalLogLik`,
     `hasStrictFDerivAt_mallowsPopLogLik`.
   * `mallowsFisherMatrix`, `posDef_mallowsFisherMatrix` for all $n \ge 3$, $\alpha_0 > 0$,
     $\beta_0 > 0$ (with $n = 2$ sharpness `not_posDef_mallowsFisherMatrix_two`), and global strict
     Kullback–Leibler identifiability `mallowsPopLogLik_lt_of_ne` /
     `isKLIdentifiableOn_mallowsPopLogLik` on $(0, \infty)^2$.
2. **Diagonal local invertibility, local zero-identifiability, and $\beta \to +\infty$
   concentration** (re-exported from `IdentifiabilityJacobian`):
   * `mallowsAuxCrossCov`, `mallowsAuxJacobian`, `hasStrictFDerivAt_mallowsAuxMap`,
     `det_mallowsAuxJacobian`, `det_mallowsAuxJacobian_diag_neg`, `mallowsAuxDiagHomeomorph`,
     `hasStrictFDerivAt_mallowsPopNegGrad_self`,
     `exists_closedBall_hasIdentifiableZero_mallowsPopScore`, and
     `tendsto_mallowsAuxMap_zero_of_tendsto_beta_atTop`.
3. **Compiling counterexamples for Lemma B.2 off-diagonal invertibility and Lemma B.3 properness**:
   * `counterexample_lemmaB2_offDiagonal_jacobian_singular`: on $S_6$ (`n = 6`, matching the
     transposition $(1\;6)$ used in the proof of Lemma B.2) at $\alpha = 12$, there exist
     $(\alpha_0, \beta_0) \in (0, \infty)^2$ with $\alpha_0 \ne 12$ where
     `(mallowsAuxCrossCov 6 12 α₀ β₀).det = 0` and `(mallowsAuxJacobian 6 12 α₀ β₀).det = 0`.
   * `counterexample_lemmaB3_alpha_tendsto_top_not_zero` and
     `counterexample_lemmaB3_not_isProperMap`: along $\theta_m = (m + 1, 1) \in (0, \infty)^2$
     ($n \ge 2$, $\alpha > 0$), $\|\theta_m\| \to +\infty$ while `mallowsAuxMap n α (θ m) ↛ 0`,
     and the restriction of `mallowsAuxMap n α` to `mallowsParamSpace` is not a proper map into
     `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Papers.arxiv_2507_08108.counterexample_lemmaB3_alpha_tendsto_top_not_zero`,
  `Papers.arxiv_2507_08108.counterexample_lemmaB3_not_isProperMap`.
* `Papers.arxiv_2507_08108.counterexample_lemmaB2_offDiagonal_jacobian_singular`.

## Source correspondence

Corresponds to `arXiv:2507.08108v1`, Section 2.2 (`text/mle.tex`, lines 62–167) and Appendix B.2
(`text/appendix.tex`, `\label{lm: identifiable}`, `\label{lem:local_invertibility}`,
`\label{lem:properness}`, lines 404–624).
-/

@[expose] public section

namespace Papers.arxiv_2507_08108

open scoped BigOperators ENNReal Matrix RealInnerProductSpace Topology
open Filter Finset MeasureTheory ProbabilityTheory Set WithLp

private lemma tendsto_sum_finset {α ι : Type*} {l : Filter α} (s : Finset ι) {f : ι → α → ℝ}
    {g : ι → ℝ} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (h : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-! ### 1. Counterexamples for Lemma B.3 (Properness and $\alpha_m \to +\infty$ Limit) -/

/-- **Counterexample to high-exponent concentration**: for every $n \ge 2$ and $\alpha > 0$, the
sequence $\theta_m = (m + 1, 1) \in (0, \infty)^2$ satisfies $\|\theta_m\| \to +\infty$, yet
$(\boldsymbol{f}_\alpha(\theta_m))_0 \ge 2 e^{-2} / n! > 0$ for all $m$, so `mallowsAuxMap n α
(θ m)` does not converge to `0`. -/
theorem counterexample_lemmaB3_alpha_tendsto_top_not_zero {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : 0 < α) :
    ∃ θ : ℕ → EuclideanSpace ℝ (Fin 2),
      (∀ m, θ m ∈ mallowsParamSpace) ∧
        Tendsto (fun m ↦ ‖θ m‖) atTop atTop ∧
        ¬ Tendsto (fun m ↦ mallowsAuxMap n α (θ m)) atTop (𝓝 0) := by
  let θ : ℕ → EuclideanSpace ℝ (Fin 2) := fun m ↦ mallowsParam ((m : ℝ) + 1) 1
  refine ⟨θ, fun m ↦ ⟨by dsimp only [θ]; simp only [mallowsParam_zero]; positivity,
    zero_lt_one⟩, ?_, ?_⟩
  · refine tendsto_atTop_mono (fun m ↦ ?_)
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    have hle : ‖θ m 0‖ ≤ ‖θ m‖ := PiLp.norm_apply_le (θ m) 0
    simpa only [θ, mallowsParam_zero, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
      using hle
  · intro htend
    have ht0 : Tendsto (fun m ↦ mallowsAuxMap n α (θ m) 0) atTop (𝓝 0) := by
      have hc := ((mallowsProj 0).continuous.tendsto 0).comp htend
      simpa only [Function.comp_def, mallowsProj_apply, map_zero] using hc
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
    have hdiff01 : coordAbsDiff i₀ i₁ = 1 := by norm_num [coordAbsDiff_def, i₀, i₁]
    let τ : Equiv.Perm (Fin n) := Equiv.swap i₀ i₁
    let c : ℝ := 2 * Real.exp (-2) / (Nat.factorial n : ℝ)
    have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hc_pos : 0 < c := div_pos (mul_pos zero_lt_two (Real.exp_pos (-2))) hfac_pos
    have hlb : ∀ m : ℕ, c ≤ mallowsAuxMap n α (θ m) 0 := by
      intro m
      have hmα : 0 < θ m 0 := by dsimp only [θ]; simp only [mallowsParam_zero]; positivity
      have hd_τ : mallowsDist (θ m 0) τ 1 = 2 := by
        rw [mallowsDist_swap_one hmα h01, hdiff01, Real.one_rpow, mul_one]
      have hd_α_τ : mallowsDist α τ 1 = 2 := by
        rw [mallowsDist_swap_one hα h01, hdiff01, Real.one_rpow, mul_one]
      have hw_τ : mallowsWeight (θ m 0) (θ m 1) τ 1 = Real.exp (-2) := by
        rw [mallowsWeight_def, hd_τ]
        simp [θ]
      have hZ_le : mallowsPartition n (θ m 0) (θ m 1) 1 ≤ (Nat.factorial n : ℝ) := by
        rw [mallowsPartition_def]
        calc
          ∑ π : Equiv.Perm (Fin n), mallowsWeight (θ m 0) (θ m 1) π 1
            ≤ ∑ _π : Equiv.Perm (Fin n), (1 : ℝ) := by
              refine Finset.sum_le_sum fun π _ ↦ ?_
              simp only [θ, mallowsParam_one, mallowsWeight_def, neg_one_mul, Real.exp_le_one_iff,
                neg_nonpos, mallowsDist_nonneg]
          _ = (Nat.factorial n : ℝ) := by simp [Fintype.card_perm]
      rw [mallowsAuxMap_zero, integral_mallowsMeasure]
      have hsingle : (mallowsWeight (θ m 0) (θ m 1) τ 1 / mallowsPartition n (θ m 0) (θ m 1) 1) *
          mallowsDist α τ 1 ≤
          ∑ π : Equiv.Perm (Fin n),
            (mallowsWeight (θ m 0) (θ m 1) π 1 / mallowsPartition n (θ m 0) (θ m 1) 1) *
              mallowsDist α π 1 :=
        Finset.single_le_sum (fun π _ ↦ mul_nonneg
          (div_nonneg (mallowsWeight_nonneg _ _ π 1) (mallowsPartition_pos n _ _ 1).le)
          (mallowsDist_nonneg α π 1)) (Finset.mem_univ τ)
      rw [hw_τ, hd_α_τ] at hsingle
      have hdiv : c ≤ (Real.exp (-2) / mallowsPartition n (θ m 0) (θ m 1) 1) * 2 := by
        dsimp only [c]
        rw [show (Real.exp (-2) / mallowsPartition n (θ m 0) (θ m 1) 1) * 2 =
          2 * Real.exp (-2) / mallowsPartition n (θ m 0) (θ m 1) 1 by ring]
        exact div_le_div_of_nonneg_left (mul_nonneg zero_le_two (Real.exp_pos (-2)).le)
          (mallowsPartition_pos n (θ m 0) (θ m 1) 1) hZ_le
      exact hdiv.trans hsingle
    obtain ⟨m, hm⟩ := (ht0.eventually (gt_mem_nhds hc_pos)).exists
    linarith [hlb m]

/-- **Non-properness on $(0, \infty)^2$**: for every $n$ and every $\alpha \in \mathbb{R}$, the
restriction of `mallowsAuxMap n α` to `mallowsParamSpace` is not a proper map into
`EuclideanSpace ℝ (Fin 2)`. -/
theorem counterexample_lemmaB3_not_isProperMap (n : ℕ) (α : ℝ) :
    ¬ IsProperMap (mallowsParamSpace.domRestrict (mallowsAuxMap n α)) := by
  intro hprop
  let g : mallowsParamSpace → EuclideanSpace ℝ (Fin 2) :=
    mallowsParamSpace.domRestrict (mallowsAuxMap n α)
  let x : ℕ → mallowsParamSpace := fun m ↦
    ⟨mallowsParam 1 (((m : ℝ) + 1)⁻¹), zero_lt_one,
      inv_pos.mpr (by positivity : (0 : ℝ) < (m : ℝ) + 1)⟩
  have hx_val : Tendsto (fun m : ℕ ↦ (x m : EuclideanSpace ℝ (Fin 2)))
      atTop (𝓝 (mallowsParam 1 0)) := by
    have hfn : (fun m : ℕ ↦ (x m : EuclideanSpace ℝ (Fin 2))) =
        fun m : ℕ ↦ (1 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (((m : ℝ) + 1)⁻¹) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
      funext fun m ↦ mallowsParam_eq_smul_single 1 (((m : ℝ) + 1)⁻¹)
    have hlim : mallowsParam 1 0 =
        (1 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (0 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
      mallowsParam_eq_smul_single 1 0
    rw [hfn, hlim]
    have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    exact tendsto_const_nhds.add (hinv.smul_const _)
  have hcont_at : ContinuousAt (mallowsAuxMap n α) (mallowsParam 1 0) :=
    (hasStrictFDerivAt_mallowsAuxMap n α (θ := mallowsParam 1 0) zero_lt_one).continuousAt
  let u : EuclideanSpace ℝ (Fin 2) := mallowsAuxMap n α (mallowsParam 1 0)
  have hgx : Tendsto (g ∘ x) atTop (𝓝 u) := hcont_at.tendsto.comp hx_val
  let K : Set (EuclideanSpace ℝ (Fin 2)) := insert u (Set.range (g ∘ x))
  have hK : IsCompact K := hgx.isCompact_insert_range
  have hpre_compact : IsCompact (Subtype.val '' (g ⁻¹' K)) :=
    (hprop.isCompact_preimage hK).image continuous_subtype_val
  have hmem : ∀ m : ℕ, (x m : EuclideanSpace ℝ (Fin 2)) ∈ Subtype.val '' (g ⁻¹' K) := fun m ↦
    ⟨x m, Set.mem_insert_of_mem u ⟨m, rfl⟩, rfl⟩
  have hlim_mem : mallowsParam 1 0 ∈ Subtype.val '' (g ⁻¹' K) :=
    hpre_compact.isClosed.mem_of_tendsto hx_val (Eventually.of_forall hmem)
  obtain ⟨⟨θ, hθ⟩, _, hval⟩ := hlim_mem
  have hβ_pos : 0 < (mallowsParam 1 0) 1 := hval ▸ hθ.2
  simp at hβ_pos

/-! ### 2. Counterexample for Lemma B.2 (Off-Diagonal Jacobian Singularity on $S_6$) -/

section OffDiagonalCounterexample

/-- **Off-diagonal Jacobian singularity on $S_6$**: on `Fin 6` with $\alpha = 12$, there exist
$\alpha_0 > 0$ and $\beta_0 > 0$ with $\alpha_0 \ne 12$ such that the cross-covariance matrix
`mallowsAuxCrossCov 6 12 α₀ β₀` and the Jacobian matrix `mallowsAuxJacobian 6 12 α₀ β₀` both have
determinant `0`. -/
theorem counterexample_lemmaB2_offDiagonal_jacobian_singular :
    ∃ α₀ β₀ : ℝ, 0 < α₀ ∧ 0 < β₀ ∧ α₀ ≠ 12 ∧
      (mallowsAuxCrossCov 6 12 α₀ β₀).det = 0 ∧
      (mallowsAuxJacobian 6 12 α₀ β₀).det = 0 := by
  obtain ⟨α₀, hα₀_pos, hα₀_lt1, hdet0_neg⟩ := exists_alpha_lt_one_det_mallowsAuxCrossCov_zero_neg
  have h12_pos : (0 : ℝ) < 12 := by norm_num
  have h2pow_gt1 : 1 < (2 : ℝ) ^ α₀ := Real.one_lt_rpow one_lt_two hα₀_pos
  have h2pow_lt2 : (2 : ℝ) ^ α₀ < 2 := by
    calc (2 : ℝ) ^ α₀ < (2 : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hα₀_lt1
      _ = 2 := Real.rpow_one 2
  have h3pow_gt2pow : (2 : ℝ) ^ α₀ < (3 : ℝ) ^ α₀ :=
    Real.rpow_lt_rpow zero_le_two (by norm_num) hα₀_pos
  let γ : ℝ := min 4 (min (2 + (2 : ℝ) ^ α₀) (2 * (3 : ℝ) ^ α₀))
  have hγ_gt : 2 * (2 : ℝ) ^ α₀ < γ := by
    simp only [γ, lt_min_iff]
    exact ⟨by linarith, by linarith, by linarith⟩
  let S_adj : Finset (Equiv.Perm (Fin 6)) :=
    Finset.univ.filter fun π ↦ ∃ i j : Fin 6, i ≠ j ∧ coordAbsDiff i j = 1 ∧ π = Equiv.swap i j
  let S_two : Finset (Equiv.Perm (Fin 6)) :=
    Finset.univ.filter fun π ↦ ∃ i j : Fin 6, i ≠ j ∧ coordAbsDiff i j = 2 ∧ π = Equiv.swap i j
  have hS_adj_pos : 0 < (S_adj.card : ℝ) := by
    rw [Nat.cast_pos, Finset.card_pos]
    refine ⟨Equiv.swap 0 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, 1, by decide, ?_, rfl⟩⟩
    norm_num [coordAbsDiff_def]
  have hS_two_pos : 0 < (S_two.card : ℝ) := by
    rw [Nat.cast_pos, Finset.card_pos]
    refine ⟨Equiv.swap 0 2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, 2, by decide, ?_, rfl⟩⟩
    norm_num [coordAbsDiff_def]
  have hadj_vals : ∀ π ∈ S_adj,
      mallowsDist α₀ π 1 = 2 ∧ mallowsDerivDist α₀ π 1 = 0 ∧
        mallowsDist 12 π 1 = 2 ∧ mallowsDerivDist 12 π 1 = 0 := by
    intro π hπ
    obtain ⟨i, j, hij, hd1, rfl⟩ := (Finset.mem_filter.mp hπ).2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mallowsDist_swap_one hα₀_pos hij, hd1, Real.one_rpow, mul_one]
    · rw [mallowsDerivDist_swap_one α₀ hij, hd1, Real.log_one, mul_zero, mul_zero]
    · rw [mallowsDist_swap_one h12_pos hij, hd1, Real.one_rpow, mul_one]
    · rw [mallowsDerivDist_swap_one 12 hij, hd1, Real.log_one, mul_zero, mul_zero]
  have htwo_vals : ∀ π ∈ S_two,
      mallowsDist α₀ π 1 = 2 * (2 : ℝ) ^ α₀ ∧
        mallowsDerivDist α₀ π 1 = 2 * ((2 : ℝ) ^ α₀ * Real.log 2) ∧
        mallowsDerivDist 12 π 1 = 2 * ((2 : ℝ) ^ (12 : ℝ) * Real.log 2) := by
    intro π hπ
    obtain ⟨i, j, hij, hd2, rfl⟩ := (Finset.mem_filter.mp hπ).2
    refine ⟨?_, ?_, ?_⟩
    · rw [mallowsDist_swap_one hα₀_pos hij, hd2]
    · rw [mallowsDerivDist_swap_one α₀ hij, hd2]
    · rw [mallowsDerivDist_swap_one 12 hij, hd2]
  have hexp_decay : ∀ {r : ℝ}, r < 0 → Tendsto (fun β : ℝ ↦ Real.exp (r * β)) atTop (𝓝 0) :=
    fun {r} hr ↦ Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hr tendsto_id)
  have hZ_tend : Tendsto (fun β : ℝ ↦ mallowsPartition 6 α₀ β 1) atTop (𝓝 1) := by
    have hfn : (fun β : ℝ ↦ mallowsPartition 6 α₀ β 1) =
        fun β ↦ 1 + ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin 6))).erase 1,
          Real.exp ((-mallowsDist α₀ π 1) * β) := by
      ext β
      rw [mallowsPartition_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ 1)]
      simp [mallowsWeight_def, mallowsDist_self hα₀_pos, neg_mul, mul_comm]
    rw [hfn]
    simpa only [Finset.sum_const_zero, add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_sum_finset ((Finset.univ : Finset (Equiv.Perm (Fin 6))).erase 1) (g := fun _ ↦ 0)
          fun π hπ ↦
            hexp_decay (neg_lt_zero.mpr (mallowsDist_pos_of_ne hα₀_pos (Finset.mem_erase.mp hπ).1)))
  have hscaled_zero : ∀ {s : ℝ} (g : Equiv.Perm (Fin 6) → ℝ),
      (∀ π, g π ≠ 0 → s < mallowsDist α₀ π 1) →
      Tendsto (fun β : ℝ ↦ Real.exp (s * β) * ∫ π, g π ∂mallowsMeasure 6 α₀ β 1) atTop (𝓝 0) := by
    intro s g hg
    have hnum : Tendsto (fun β : ℝ ↦ ∑ π : Equiv.Perm (Fin 6),
        g π * Real.exp ((s - mallowsDist α₀ π 1) * β)) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using
        tendsto_sum_finset Finset.univ (g := fun _ ↦ 0) fun π _ ↦ by
          by_cases h0 : g π = 0
          · simp only [h0, zero_mul]
            exact tendsto_const_nhds
          · simpa only [mul_zero] using (hexp_decay (sub_neg.mpr (hg π h0))).const_mul (g π)
    have hfn : (fun β : ℝ ↦ Real.exp (s * β) * ∫ π, g π ∂mallowsMeasure 6 α₀ β 1) =
        fun β ↦ (∑ π : Equiv.Perm (Fin 6), g π * Real.exp ((s - mallowsDist α₀ π 1) * β)) /
          mallowsPartition 6 α₀ β 1 := by
      ext β
      rw [integral_mallowsMeasure, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      rw [mallowsWeight_def, sub_mul, Real.exp_sub]
      field_simp [(Real.exp_pos (β * mallowsDist α₀ π 1)).ne',
        (Real.exp_pos (mallowsDist α₀ π 1 * β)).ne']
      rw [Real.exp_neg]
      field_simp [(Real.exp_pos (β * mallowsDist α₀ π 1)).ne']
    rw [hfn]
    have hdiv := hnum.div hZ_tend one_ne_zero
    rw [zero_div] at hdiv
    exact hdiv
  have hderiv_dist_ge : ∀ {γ' : ℝ} {π : Equiv.Perm (Fin 6)},
      mallowsDerivDist γ' π 1 ≠ 0 → 2 * (2 : ℝ) ^ α₀ ≤ mallowsDist α₀ π 1 := by
    intro γ' π hne
    rcases perm_six_dist_dichotomy hα₀_pos π with rfl | hadj | htwo | hge
    · exact absurd (mallowsDerivDist_self γ' 1) hne
    · obtain ⟨i, j, hij, hd1, rfl⟩ := hadj
      rw [mallowsDerivDist_swap_one γ' hij, hd1, Real.log_one, mul_zero, mul_zero] at hne
      exact absurd rfl hne
    · obtain ⟨i, j, hij, hd2, rfl⟩ := htwo
      rw [mallowsDist_swap_one hα₀_pos hij, hd2]
    · exact hγ_gt.le.trans hge
  have hs_lt : 1 + (2 : ℝ) ^ α₀ < 2 * (2 : ℝ) ^ α₀ := by linarith
  have hc01_tend : Tendsto (fun β : ℝ ↦ Real.exp ((1 + (2 : ℝ) ^ α₀) * β) *
      ProbabilityTheory.covariance (fun π ↦ mallowsDist α₀ π 1)
        (fun π ↦ mallowsDerivDist 12 π 1) (mallowsMeasure 6 α₀ β 1)) atTop (𝓝 0) := by
    have h1 := hscaled_zero (s := 1 + (2 : ℝ) ^ α₀)
      (fun π ↦ mallowsDist α₀ π 1 * mallowsDerivDist 12 π 1)
      fun π hne ↦ hs_lt.trans_le (hderiv_dist_ge (mul_ne_zero_iff.mp hne).2)
    have h2 := hscaled_zero (s := 0) (fun π ↦ mallowsDist α₀ π 1) fun π hne ↦
      mallowsDist_pos_of_ne hα₀_pos fun h1 ↦ hne (h1 ▸ mallowsDist_self hα₀_pos 1)
    have h3 := hscaled_zero (s := 1 + (2 : ℝ) ^ α₀) (fun π ↦ mallowsDerivDist 12 π 1)
      fun π hne ↦ hs_lt.trans_le (hderiv_dist_ge hne)
    have hfn : (fun β : ℝ ↦ Real.exp ((1 + (2 : ℝ) ^ α₀) * β) *
        ProbabilityTheory.covariance (fun π ↦ mallowsDist α₀ π 1)
          (fun π ↦ mallowsDerivDist 12 π 1) (mallowsMeasure 6 α₀ β 1)) =
        fun β ↦ Real.exp ((1 + (2 : ℝ) ^ α₀) * β) *
            (∫ π, mallowsDist α₀ π 1 * mallowsDerivDist 12 π 1 ∂mallowsMeasure 6 α₀ β 1) -
          (Real.exp (0 * β) * ∫ π, mallowsDist α₀ π 1 ∂mallowsMeasure 6 α₀ β 1) *
            (Real.exp ((1 + (2 : ℝ) ^ α₀) * β) *
              ∫ π, mallowsDerivDist 12 π 1 ∂mallowsMeasure 6 α₀ β 1) := by
      ext β
      rw [covariance_perm_eq_sub, zero_mul, Real.exp_zero]
      ring
    rw [hfn]
    simpa using h1.sub (h2.mul h3)
  have hc10_tend : Tendsto (fun β : ℝ ↦ Real.exp ((1 + (2 : ℝ) ^ α₀) * β) *
      ProbabilityTheory.covariance (fun π ↦ mallowsDerivDist α₀ π 1)
        (fun π ↦ mallowsDist 12 π 1) (mallowsMeasure 6 α₀ β 1)) atTop (𝓝 0) := by
    have h1 := hscaled_zero (s := 1 + (2 : ℝ) ^ α₀)
      (fun π ↦ mallowsDerivDist α₀ π 1 * mallowsDist 12 π 1)
      fun π hne ↦ hs_lt.trans_le (hderiv_dist_ge (mul_ne_zero_iff.mp hne).1)
    have h2 := hscaled_zero (s := 1 + (2 : ℝ) ^ α₀) (fun π ↦ mallowsDerivDist α₀ π 1)
      fun π hne ↦ hs_lt.trans_le (hderiv_dist_ge hne)
    have h3 := hscaled_zero (s := 0) (fun π ↦ mallowsDist 12 π 1) fun π hne ↦
      mallowsDist_pos_of_ne hα₀_pos fun h1 ↦ hne (h1 ▸ mallowsDist_self h12_pos 1)
    have hfn : (fun β : ℝ ↦ Real.exp ((1 + (2 : ℝ) ^ α₀) * β) *
        ProbabilityTheory.covariance (fun π ↦ mallowsDerivDist α₀ π 1)
          (fun π ↦ mallowsDist 12 π 1) (mallowsMeasure 6 α₀ β 1)) =
        fun β ↦ Real.exp ((1 + (2 : ℝ) ^ α₀) * β) *
            (∫ π, mallowsDerivDist α₀ π 1 * mallowsDist 12 π 1 ∂mallowsMeasure 6 α₀ β 1) -
          (Real.exp ((1 + (2 : ℝ) ^ α₀) * β) *
              ∫ π, mallowsDerivDist α₀ π 1 ∂mallowsMeasure 6 α₀ β 1) *
            (Real.exp (0 * β) * ∫ π, mallowsDist 12 π 1 ∂mallowsMeasure 6 α₀ β 1) := by
      ext β
      rw [covariance_perm_eq_sub, zero_mul, Real.exp_zero]
      ring
    rw [hfn]
    simpa using h1.sub (h2.mul h3)
  have hc00_tend : Tendsto (fun β : ℝ ↦ Real.exp (2 * β) *
      ProbabilityTheory.covariance (fun π ↦ mallowsDist α₀ π 1)
        (fun π ↦ mallowsDist 12 π 1) (mallowsMeasure 6 α₀ β 1))
      atTop (𝓝 (4 * (S_adj.card : ℝ))) := by
    let g_rem : Equiv.Perm (Fin 6) → ℝ := fun π ↦
      if π ∈ S_adj then 0 else mallowsDist α₀ π 1 * mallowsDist 12 π 1
    have hrem := hscaled_zero (s := 2) g_rem fun π hne ↦ by
      have hnot : π ∉ S_adj := fun hmem ↦ hne (by simp [g_rem, hmem])
      have hπ_ne1 : π ≠ 1 := fun h1 ↦ hne (by simp [g_rem, h1, mallowsDist_self hα₀_pos])
      rcases perm_six_dist_dichotomy hα₀_pos π with rfl | hadj | htwo | hge
      · exact absurd rfl hπ_ne1
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ π, hadj⟩) hnot
      · obtain ⟨i, j, hij, hd2, rfl⟩ := htwo
        rw [mallowsDist_swap_one hα₀_pos hij, hd2]
        linarith
      · linarith
    have hmain : Tendsto (fun β : ℝ ↦ Real.exp (2 * β) *
        ∫ π, mallowsDist α₀ π 1 * mallowsDist 12 π 1 ∂mallowsMeasure 6 α₀ β 1)
        atTop (𝓝 (4 * (S_adj.card : ℝ))) := by
      have hsplit : ∀ β : ℝ,
          Real.exp (2 * β) *
            (∫ π, mallowsDist α₀ π 1 * mallowsDist 12 π 1 ∂mallowsMeasure 6 α₀ β 1) =
            (4 * (S_adj.card : ℝ)) / mallowsPartition 6 α₀ β 1 +
              Real.exp (2 * β) * ∫ π, g_rem π ∂mallowsMeasure 6 α₀ β 1 := by
        intro β
        rw [integral_mallowsMeasure, integral_mallowsMeasure, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S_adj)]
        have h1 : ∑ π ∈ Finset.univ.filter (· ∈ S_adj),
            Real.exp (2 * β) * ((mallowsWeight α₀ β π 1 / mallowsPartition 6 α₀ β 1) *
              (mallowsDist α₀ π 1 * mallowsDist 12 π 1)) =
            (4 * (S_adj.card : ℝ)) / mallowsPartition 6 α₀ β 1 := by
          have hfilt : Finset.univ.filter (· ∈ S_adj) = S_adj := by ext π; simp
          rw [hfilt]
          have hterm : ∀ π ∈ S_adj,
              Real.exp (2 * β) * ((mallowsWeight α₀ β π 1 / mallowsPartition 6 α₀ β 1) *
                (mallowsDist α₀ π 1 * mallowsDist 12 π 1)) =
                4 / mallowsPartition 6 α₀ β 1 := by
            intro π hπ
            obtain ⟨hd0, _, hd12, _⟩ := hadj_vals π hπ
            rw [mallowsWeight_def, hd0, hd12, show -β * 2 = -(2 * β) by ring, Real.exp_neg]
            field_simp [(Real.exp_pos (2 * β)).ne']
            ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
          ring
        have h2 : ∑ π ∈ Finset.univ.filter (fun x ↦ x ∉ S_adj),
            Real.exp (2 * β) * ((mallowsWeight α₀ β π 1 / mallowsPartition 6 α₀ β 1) *
              (mallowsDist α₀ π 1 * mallowsDist 12 π 1)) =
            ∑ π : Equiv.Perm (Fin 6),
              Real.exp (2 * β) * ((mallowsWeight α₀ β π 1 / mallowsPartition 6 α₀ β 1) *
                g_rem π) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S_adj)]
          have hz : ∑ π ∈ Finset.univ.filter (· ∈ S_adj),
              Real.exp (2 * β) * ((mallowsWeight α₀ β π 1 / mallowsPartition 6 α₀ β 1) *
                g_rem π) = 0 :=
            Finset.sum_eq_zero fun π hπ ↦ by simp [g_rem, (Finset.mem_filter.mp hπ).2]
          rw [hz, zero_add]
          exact Finset.sum_congr rfl fun π hπ ↦ by simp [g_rem, (Finset.mem_filter.mp hπ).2]
        rw [h1, h2]
      simp_rw [hsplit]
      simpa using (tendsto_const_nhds.div hZ_tend one_ne_zero).add hrem
    have hm1 := hscaled_zero (s := 1) (fun π ↦ mallowsDist α₀ π 1) fun π hne ↦ by
      have hπ1 : π ≠ 1 := fun h1 ↦ hne (h1 ▸ mallowsDist_self hα₀_pos 1)
      linarith [two_le_mallowsDist_of_ne hα₀_pos.le hπ1]
    have hm2 := hscaled_zero (s := 1) (fun π ↦ mallowsDist 12 π 1) fun π hne ↦ by
      have hπ1 : π ≠ 1 := fun h1 ↦ hne (h1 ▸ mallowsDist_self h12_pos 1)
      linarith [two_le_mallowsDist_of_ne hα₀_pos.le hπ1]
    have hfn : (fun β : ℝ ↦ Real.exp (2 * β) *
        ProbabilityTheory.covariance (fun π ↦ mallowsDist α₀ π 1)
          (fun π ↦ mallowsDist 12 π 1) (mallowsMeasure 6 α₀ β 1)) =
        fun β ↦ Real.exp (2 * β) *
            (∫ π, mallowsDist α₀ π 1 * mallowsDist 12 π 1 ∂mallowsMeasure 6 α₀ β 1) -
          (Real.exp (1 * β) * ∫ π, mallowsDist α₀ π 1 ∂mallowsMeasure 6 α₀ β 1) *
            (Real.exp (1 * β) * ∫ π, mallowsDist 12 π 1 ∂mallowsMeasure 6 α₀ β 1) := by
      ext β
      rw [covariance_perm_eq_sub, show (2 : ℝ) * β = 1 * β + 1 * β by ring, Real.exp_add]
      ring
    rw [hfn]
    simpa using hmain.sub (hm1.mul hm2)
  let c_two : ℝ := 4 * (2 : ℝ) ^ α₀ * (2 : ℝ) ^ (12 : ℝ) * (Real.log 2) ^ 2
  have hc_two_pos : 0 < c_two := by
    dsimp only [c_two]
    have hL2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hp1 : 0 < (2 : ℝ) ^ α₀ := Real.rpow_pos_of_pos zero_lt_two α₀
    have hp2 : 0 < (2 : ℝ) ^ (12 : ℝ) := Real.rpow_pos_of_pos zero_lt_two 12
    positivity
  have hc11_tend : Tendsto (fun β : ℝ ↦ Real.exp ((2 * (2 : ℝ) ^ α₀) * β) *
      ProbabilityTheory.covariance (fun π ↦ mallowsDerivDist α₀ π 1)
        (fun π ↦ mallowsDerivDist 12 π 1) (mallowsMeasure 6 α₀ β 1))
      atTop (𝓝 (c_two * (S_two.card : ℝ))) := by
    let g_rem : Equiv.Perm (Fin 6) → ℝ := fun π ↦
      if π ∈ S_two then 0 else mallowsDerivDist α₀ π 1 * mallowsDerivDist 12 π 1
    have hrem := hscaled_zero (s := 2 * (2 : ℝ) ^ α₀) g_rem fun π hne ↦ by
      have hnot : π ∉ S_two := fun hmem ↦ hne (by simp [g_rem, hmem])
      rcases perm_six_dist_dichotomy hα₀_pos π with rfl | hadj | htwo | hge
      · exact absurd (by simp [g_rem]) hne
      · have hmem : π ∈ S_adj := Finset.mem_filter.mpr ⟨Finset.mem_univ π, hadj⟩
        exact absurd (by simp [g_rem, (hadj_vals π hmem).2.1]) hne
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ π, htwo⟩) hnot
      · exact hγ_gt.trans_le hge
    have hmain : Tendsto (fun β : ℝ ↦ Real.exp ((2 * (2 : ℝ) ^ α₀) * β) *
        ∫ π, mallowsDerivDist α₀ π 1 * mallowsDerivDist 12 π 1 ∂mallowsMeasure 6 α₀ β 1)
        atTop (𝓝 (c_two * (S_two.card : ℝ))) := by
      have hsplit : ∀ β : ℝ,
          Real.exp ((2 * (2 : ℝ) ^ α₀) * β) *
            (∫ π, mallowsDerivDist α₀ π 1 * mallowsDerivDist 12 π 1 ∂mallowsMeasure 6 α₀ β 1) =
            (c_two * (S_two.card : ℝ)) / mallowsPartition 6 α₀ β 1 +
              Real.exp ((2 * (2 : ℝ) ^ α₀) * β) * ∫ π, g_rem π ∂mallowsMeasure 6 α₀ β 1 := by
        intro β
        rw [integral_mallowsMeasure, integral_mallowsMeasure, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S_two)]
        have h1 : ∑ π ∈ Finset.univ.filter (· ∈ S_two),
            Real.exp ((2 * (2 : ℝ) ^ α₀) * β) *
              ((mallowsWeight α₀ β π 1 / mallowsPartition 6 α₀ β 1) *
                (mallowsDerivDist α₀ π 1 * mallowsDerivDist 12 π 1)) =
            (c_two * (S_two.card : ℝ)) / mallowsPartition 6 α₀ β 1 := by
          have hfilt : Finset.univ.filter (· ∈ S_two) = S_two := by ext π; simp
          rw [hfilt]
          have hterm : ∀ π ∈ S_two,
              Real.exp ((2 * (2 : ℝ) ^ α₀) * β) *
                ((mallowsWeight α₀ β π 1 / mallowsPartition 6 α₀ β 1) *
                  (mallowsDerivDist α₀ π 1 * mallowsDerivDist 12 π 1)) =
                c_two / mallowsPartition 6 α₀ β 1 := by
            intro π hπ
            obtain ⟨hd0, hdd0, hdd12⟩ := htwo_vals π hπ
            rw [mallowsWeight_def, hd0, hdd0, hdd12,
              show -β * (2 * (2 : ℝ) ^ α₀) = -((2 * (2 : ℝ) ^ α₀) * β) by ring, Real.exp_neg]
            field_simp [(Real.exp_pos ((2 * (2 : ℝ) ^ α₀) * β)).ne']
            dsimp only [c_two]
            ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
          ring
        have h2 : ∑ π ∈ Finset.univ.filter (fun x ↦ x ∉ S_two),
            Real.exp ((2 * (2 : ℝ) ^ α₀) * β) *
              ((mallowsWeight α₀ β π 1 / mallowsPartition 6 α₀ β 1) *
                (mallowsDerivDist α₀ π 1 * mallowsDerivDist 12 π 1)) =
            ∑ π : Equiv.Perm (Fin 6),
              Real.exp ((2 * (2 : ℝ) ^ α₀) * β) *
                ((mallowsWeight α₀ β π 1 / mallowsPartition 6 α₀ β 1) * g_rem π) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S_two)]
          have hz : ∑ π ∈ Finset.univ.filter (· ∈ S_two),
              Real.exp ((2 * (2 : ℝ) ^ α₀) * β) *
                ((mallowsWeight α₀ β π 1 / mallowsPartition 6 α₀ β 1) * g_rem π) = 0 :=
            Finset.sum_eq_zero fun π hπ ↦ by simp [g_rem, (Finset.mem_filter.mp hπ).2]
          rw [hz, zero_add]
          exact Finset.sum_congr rfl fun π hπ ↦ by simp [g_rem, (Finset.mem_filter.mp hπ).2]
        rw [h1, h2]
      simp_rw [hsplit]
      simpa using (tendsto_const_nhds.div hZ_tend one_ne_zero).add hrem
    have hpow_pos : (2 : ℝ) ^ α₀ < 2 * (2 : ℝ) ^ α₀ := by linarith
    have hm1 := hscaled_zero (s := (2 : ℝ) ^ α₀) (fun π ↦ mallowsDerivDist α₀ π 1)
      fun π hne ↦ hpow_pos.trans_le (hderiv_dist_ge hne)
    have hm2 := hscaled_zero (s := (2 : ℝ) ^ α₀) (fun π ↦ mallowsDerivDist 12 π 1)
      fun π hne ↦ hpow_pos.trans_le (hderiv_dist_ge hne)
    have hfn : (fun β : ℝ ↦ Real.exp ((2 * (2 : ℝ) ^ α₀) * β) *
        ProbabilityTheory.covariance (fun π ↦ mallowsDerivDist α₀ π 1)
          (fun π ↦ mallowsDerivDist 12 π 1) (mallowsMeasure 6 α₀ β 1)) =
        fun β ↦ Real.exp ((2 * (2 : ℝ) ^ α₀) * β) *
            (∫ π, mallowsDerivDist α₀ π 1 * mallowsDerivDist 12 π 1 ∂mallowsMeasure 6 α₀ β 1) -
          (Real.exp ((2 : ℝ) ^ α₀ * β) * ∫ π, mallowsDerivDist α₀ π 1 ∂mallowsMeasure 6 α₀ β 1) *
            (Real.exp ((2 : ℝ) ^ α₀ * β) *
              ∫ π, mallowsDerivDist 12 π 1 ∂mallowsMeasure 6 α₀ β 1) := by
      ext β
      rw [covariance_perm_eq_sub,
        show (2 * (2 : ℝ) ^ α₀) * β = (2 : ℝ) ^ α₀ * β + (2 : ℝ) ^ α₀ * β by ring, Real.exp_add]
      ring
    rw [hfn]
    simpa using hmain.sub (hm1.mul hm2)
  have hdet_scaled : Tendsto
      (fun β : ℝ ↦ Real.exp ((2 + 2 * (2 : ℝ) ^ α₀) * β) *
        (mallowsAuxCrossCov 6 12 α₀ β).det)
      atTop (𝓝 ((4 * (S_adj.card : ℝ)) * (c_two * (S_two.card : ℝ)))) := by
    have hfn : (fun β : ℝ ↦ Real.exp ((2 + 2 * (2 : ℝ) ^ α₀) * β) *
        (mallowsAuxCrossCov 6 12 α₀ β).det) =
        fun β ↦ (Real.exp (2 * β) *
            ProbabilityTheory.covariance (fun π ↦ mallowsDist α₀ π 1)
              (fun π ↦ mallowsDist 12 π 1) (mallowsMeasure 6 α₀ β 1)) *
          (Real.exp ((2 * (2 : ℝ) ^ α₀) * β) *
            ProbabilityTheory.covariance (fun π ↦ mallowsDerivDist α₀ π 1)
              (fun π ↦ mallowsDerivDist 12 π 1) (mallowsMeasure 6 α₀ β 1)) -
          (Real.exp ((1 + (2 : ℝ) ^ α₀) * β) *
            ProbabilityTheory.covariance (fun π ↦ mallowsDist α₀ π 1)
              (fun π ↦ mallowsDerivDist 12 π 1) (mallowsMeasure 6 α₀ β 1)) *
          (Real.exp ((1 + (2 : ℝ) ^ α₀) * β) *
            ProbabilityTheory.covariance (fun π ↦ mallowsDerivDist α₀ π 1)
              (fun π ↦ mallowsDist 12 π 1) (mallowsMeasure 6 α₀ β 1)) := by
      ext β
      rw [mallowsAuxCrossCov_def, Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have he1 : (2 + 2 * (2 : ℝ) ^ α₀) * β = 2 * β + (2 * (2 : ℝ) ^ α₀) * β := by ring
      have he2 : 2 * β + (2 * (2 : ℝ) ^ α₀) * β =
          (1 + (2 : ℝ) ^ α₀) * β + (1 + (2 : ℝ) ^ α₀) * β := by ring
      rw [he1, Real.exp_add]
      have hmul : Real.exp (2 * β) * Real.exp ((2 * (2 : ℝ) ^ α₀) * β) =
          Real.exp ((1 + (2 : ℝ) ^ α₀) * β) * Real.exp ((1 + (2 : ℝ) ^ α₀) * β) := by
        rw [← Real.exp_add, ← Real.exp_add, he2]
      linear_combination
        ProbabilityTheory.covariance (fun π ↦ mallowsDist α₀ π 1)
            (fun π ↦ mallowsDerivDist 12 π 1) (mallowsMeasure 6 α₀ β 1) *
          ProbabilityTheory.covariance (fun π ↦ mallowsDerivDist α₀ π 1)
            (fun π ↦ mallowsDist 12 π 1) (mallowsMeasure 6 α₀ β 1) * (-hmul)
    rw [hfn]
    simpa using (hc00_tend.mul hc11_tend).sub (hc01_tend.mul hc10_tend)
  have hlim_pos : 0 < (4 * (S_adj.card : ℝ)) * (c_two * (S_two.card : ℝ)) := by positivity
  obtain ⟨B, hB_pos, hB_det⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (hdet_scaled.eventually (lt_mem_nhds hlim_pos))).exists
  have hdetB_pos : 0 < (mallowsAuxCrossCov 6 12 α₀ B).det :=
    pos_of_mul_pos_right hB_det (Real.exp_pos _).le
  have hcont_det : Continuous (fun β : ℝ ↦ (mallowsAuxCrossCov 6 12 α₀ β).det) := by
    have hcont_w : ∀ π : Equiv.Perm (Fin 6), Continuous (fun β : ℝ ↦ mallowsWeight α₀ β π 1) :=
      fun π ↦ Real.continuous_exp.comp (continuous_neg.mul continuous_const)
    have hcont_Z : Continuous (fun β : ℝ ↦ mallowsPartition 6 α₀ β 1) := by
      have hfn : (fun β : ℝ ↦ mallowsPartition 6 α₀ β 1) =
          fun β ↦ ∑ π : Equiv.Perm (Fin 6), mallowsWeight α₀ β π 1 :=
        funext fun β ↦ mallowsPartition_def 6 α₀ β 1
      rw [hfn]
      exact continuous_sum_finset Finset.univ fun π _ ↦ hcont_w π
    have hcont_int : ∀ g : Equiv.Perm (Fin 6) → ℝ,
        Continuous (fun β : ℝ ↦ ∫ π, g π ∂mallowsMeasure 6 α₀ β 1) := fun g ↦ by
      have hfn : (fun β : ℝ ↦ ∫ π, g π ∂mallowsMeasure 6 α₀ β 1) =
          fun β ↦ ∑ π : Equiv.Perm (Fin 6),
            (mallowsWeight α₀ β π 1 / mallowsPartition 6 α₀ β 1) * g π :=
        funext fun β ↦ integral_mallowsMeasure 6 α₀ β 1 g
      rw [hfn]
      exact continuous_sum_finset Finset.univ fun π _ ↦
        ((hcont_w π).div hcont_Z fun β ↦ mallowsPartition_ne_zero 6 α₀ β 1).mul continuous_const
    have hcont_cov : ∀ g₁ g₂ : Equiv.Perm (Fin 6) → ℝ,
        Continuous (fun β : ℝ ↦ ProbabilityTheory.covariance g₁ g₂ (mallowsMeasure 6 α₀ β 1)) :=
      fun g₁ g₂ ↦ by
        simp_rw [covariance_perm_eq_sub]
        exact (hcont_int _).sub ((hcont_int _).mul (hcont_int _))
    simp_rw [mallowsAuxCrossCov_def, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ((hcont_cov _ _).mul (hcont_cov _ _)).sub ((hcont_cov _ _).mul (hcont_cov _ _))
  obtain ⟨β₀, hβ₀_mem, hβ₀_zero⟩ := intermediate_value_Icc hB_pos.le hcont_det.continuousOn
    ⟨hdet0_neg.le, hdetB_pos.le⟩
  have h0_eq : (mallowsAuxCrossCov 6 12 α₀ β₀).det = 0 := hβ₀_zero
  have hβ₀_ne0 : β₀ ≠ 0 := fun h0 ↦ by rw [h0] at h0_eq; linarith
  have hβ₀_pos : 0 < β₀ := lt_of_le_of_ne hβ₀_mem.1 hβ₀_ne0.symm
  refine ⟨α₀, β₀, hα₀_pos, hβ₀_pos, by linarith, h0_eq, ?_⟩
  rw [det_mallowsAuxJacobian, h0_eq, mul_zero]

end OffDiagonalCounterexample

end Papers.arxiv_2507_08108

end
