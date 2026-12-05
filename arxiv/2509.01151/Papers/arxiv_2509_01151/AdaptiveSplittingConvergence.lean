module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mootta Prangprakhon, Nimit Nimana,
   "Subgradient Splitting Methods for Nonsmooth Fractional Programming with Fixed-Point
   Constraints", arXiv:2509.01151, https://arxiv.org/abs/2509.01151, DOI:
   https://doi.org/10.1007/s10915-026-03367-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_01151.AdaptiveSplittingDescent

import Mathlib.Analysis.PSeries
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Adaptive Subgradient Splitting: Global Convergence and Multi-Operator Extensions

Unconditional global iterate convergence, multi-operator sequential/simultaneous extensions, and a
2D nonsmooth unbounded-domain witness for the Adaptive Fixed-Point Subgradient Splitting Method
(AFSSM) in Section 3.2 of *Subgradient Splitting Methods for Nonsmooth Fractional Programming with
Fixed-Point Constraints* (`arXiv:2509.01151`,
`PN_FSSM_submitted.tex`, lines 819–884):

1. **Unconditional global convergence**: `tendsto_unique_fractionalSolSet_of_isAFSSMSeq` and
   `existsUnique_and_tendsto_of_isAFSSMSeq`, proving on finite-dimensional real inner product spaces
   that every AFSSM trajectory converges to the unique point of `fractionalSolSet T f g` without
   requiring $x_0 \in \mathrm{im}(T)$ or a uniform positive lower bound on $g$.
2. **Multi-operator corollaries**: `existsUnique_and_tendsto_of_isAFSSMSeq_foldr_comp` and
   `existsUnique_and_tendsto_of_isAFSSMSeq_sum_smul`.
3. **2D nonsmooth unbounded-domain witness**: `exists_unbounded_nonsmooth_afssm_convergence_fin2`.

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2509.01151»`:

- `tendsto_unique_fractionalSolSet_of_isAFSSMSeq`, `existsUnique_and_tendsto_of_isAFSSMSeq`
- `existsUnique_and_tendsto_of_isAFSSMSeq_foldr_comp`,
  `existsUnique_and_tendsto_of_isAFSSMSeq_sum_smul`
- `exists_unbounded_nonsmooth_afssm_convergence_fin2`

## Source correspondence

Anchored to `PN_FSSM_submitted.tex` (`arXiv:2509.01151`):

- Section 3.2, global convergence (`\label{2-main-thm}`, lines 819–878):
  `tendsto_unique_fractionalSolSet_of_isAFSSMSeq`, `existsUnique_and_tendsto_of_isAFSSMSeq`.
- Section 3.2, multi-operator remark (lines 880–884) and intended-domain witness:
  `existsUnique_and_tendsto_of_isAFSSMSeq_foldr_comp`,
  `existsUnique_and_tendsto_of_isAFSSMSeq_sum_smul`,
  `exists_unbounded_nonsmooth_afssm_convergence_fin2`.

## Formalization notes

- **Formalization note on initial iterate range membership (`\label{algor2}`, lines 662–664;
  `\label{2-main-thm}`, lines 819–878)**: Shifting any AFSSM trajectory by one iterate via
  `IsAFSSMSeq.shift_one` places the initial iterate of the shifted sequence inside $\mathrm{im}(T)$,
  so global convergence holds unconditionally without requiring $x_0 \in \mathrm{im}(T)$ or any
  uniform positive lower bound on $g$.
-/

public section

namespace Papers.arxiv_2509_01151

open Filter Optimization Set Topology
open scoped BigOperators InnerProductSpace NNReal

/-! ### 1. Step-Size and Residual Limit Helpers -/

section AFSSMLimitHelpers

private lemma tendsto_zero_of_norm_sq_tendsto_zero {E : Type*} [SeminormedAddCommGroup E]
    {v : ℕ → E} (hv : Tendsto (fun n ↦ ‖v n‖ ^ 2) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 0) := by
  have h := (Real.continuous_sqrt.tendsto 0).comp hv
  rw [Real.sqrt_zero] at h
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (h.congr fun _ ↦ Real.sqrt_sq (norm_nonneg _))

private lemma tendsto_zero_of_summable_sq {η : ℕ → ℝ} (hη_sq : Summable (fun n ↦ (η n) ^ 2)) :
    Tendsto η atTop (𝓝 0) :=
  tendsto_zero_of_norm_sq_tendsto_zero
    (by simpa only [Real.norm_eq_abs, sq_abs] using hη_sq.tendsto_atTop_zero)

private lemma tendsto_u_sub_x_zero_of_isAFSSMSeq {H : Type*} [SeminormedAddCommGroup H]
    [NormedSpace ℝ H] {f g : H → ℝ} {η : ℕ → ℝ} {x df dh : ℕ → H}
    (hη_sq : Summable (fun n ↦ (η n) ^ 2)) :
    Tendsto (fun n ↦ afssmAux f g (η n) (x n) (df n) (dh n) - x n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ norm_afssmAux_sub_le_abs f g (η n) (x n) (df n) (dh n)) ?_
  simpa using (tendsto_zero_of_summable_sq hη_sq).abs

private lemma two_mul_g_mul_sub_le_eta_mul_afssmStepScale {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : H → H} {f g : H → ℝ} {η : ℕ → ℝ}
    {x df dh : ℕ → H} {z : H} {ρ : ℝ} {k : ℕ}
    (hT_sqne : MonotoneOperator.IsStronglyQuasiNonexpansive ρ T) (hρ : 0 ≤ ρ)
    (hz : z ∈ Function.fixedPoints T)
    (hf_nonneg : ∀ w ∈ Set.range T, 0 ≤ f w) (hg_pos : ∀ w ∈ Set.range T, 0 < g w)
    (hseq : IsAFSSMSeq T f g η x df dh) (hx₀ : x 0 ∈ Set.range T)
    (hle_succ : ‖x k - z‖ ^ 2 ≤ ‖x (k + 1) - z‖ ^ 2) :
    2 * g z * (fractionalRatio f g (x k) - fractionalRatio f g z) ≤
      η k * afssmStepScale f g (x k) (df k) (dh k) := by
  have hdesc := norm_sub_sq_le_of_isAFSSMSeq hT_sqne hz hf_nonneg hg_pos hseq hx₀ k
  have hres_nn : 0 ≤ ρ * ‖T (afssmAux f g (η k) (x k) (df k) (dh k)) -
      afssmAux f g (η k) (x k) (df k) (dh k)‖ ^ 2 := mul_nonneg hρ (sq_nonneg _)
  have hS_pos := afssmStepScale_pos f g (x k) (df k) (dh k)
  have hle₁ : 2 * g z * η k / afssmStepScale f g (x k) (df k) (dh k) *
        (fractionalRatio f g (x k) - fractionalRatio f g z) ≤ (η k) ^ 2 := by linarith
  have hm1 := mul_le_mul_of_nonneg_left hle₁ hS_pos.le
  have hm2 : afssmStepScale f g (x k) (df k) (dh k) *
      (2 * g z * η k / afssmStepScale f g (x k) (df k) (dh k) *
        (fractionalRatio f g (x k) - fractionalRatio f g z)) =
      η k * (2 * g z * (fractionalRatio f g (x k) - fractionalRatio f g z)) := by
    field_simp [hS_pos.ne']
  exact le_of_mul_le_mul_left (by nlinarith [hm1]) (hseq.eta_pos k)

end AFSSMLimitHelpers

/-! ### 2. Unconditional Global Convergence of AFSSM -/

section AFSSMConvergence
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private lemma exists_afssmStepScale_linear_bound {T : H → H} {f g : H → ℝ} {η : ℕ → ℝ}
    {x df dh : ℕ → H} (hf : ConvexOn ℝ Set.univ f) (hg : ConcaveOn ℝ Set.univ g)
    (hf_nonneg : ∀ w ∈ Set.range T, 0 ≤ f w) (hg_pos : ∀ w ∈ Set.range T, 0 < g w)
    (hseq : IsAFSSMSeq T f g η x df dh) (hbdd : Bornology.IsBounded (Set.range x)) :
    ∃ Rf Rh : ℝ, 0 ≤ Rf ∧ 0 < Rh ∧ ∀ n, x n ∈ Set.range T →
      afssmStepScale f g (x n) (df n) (dh n) ≤
        (1 + Rf) + Rh * fractionalRatio f g (x n) := by
  obtain ⟨Rf₀, hRf₀⟩ := ConvexOn.exists_norm_le_of_mem_hilbertSubdiff_of_isBounded hf hbdd
  obtain ⟨Rh₀, hRh₀⟩ := ConvexOn.exists_norm_le_of_mem_hilbertSubdiff_of_isBounded hg.neg hbdd
  set Rf := max Rf₀ 0
  set Rh := max Rh₀ 1
  refine ⟨Rf, Rh, le_max_right _ _, zero_lt_one.trans_le (le_max_right _ _), fun n hxn ↦ ?_⟩
  have hθ_nonneg : 0 ≤ fractionalRatio f g (x n) :=
    fractionalRatio_nonneg (hf_nonneg (x n) hxn) (hg_pos (x n) hxn).le
  have hdf_le : ‖df n‖ ≤ Rf := (hRf₀ (x n) ⟨n, rfl⟩ (df n) (hseq.df_mem n)).trans (le_max_left _ _)
  have hdh_le : ‖dh n‖ ≤ Rh := (hRh₀ (x n) ⟨n, rfl⟩ (dh n) (hseq.dh_mem n)).trans (le_max_left _ _)
  rw [afssmStepScale_def]
  have h1_le : (1 : ℝ) ≤ (1 + Rf) + Rh * fractionalRatio f g (x n) := by
    have hRf_nonneg : 0 ≤ Rf := le_max_right _ _
    have hRh_nonneg : 0 ≤ Rh := (zero_lt_one.trans_le (le_max_right _ _)).le
    linarith [mul_nonneg hRh_nonneg hθ_nonneg]
  refine max_le h1_le ?_
  calc ‖df n + fractionalRatio f g (x n) • dh n‖
      ≤ ‖df n‖ + ‖fractionalRatio f g (x n) • dh n‖ := norm_add_le _ _
    _ = ‖df n‖ + fractionalRatio f g (x n) * ‖dh n‖ := by
        rw [norm_smul, Real.norm_of_nonneg hθ_nonneg]
    _ ≤ Rf + fractionalRatio f g (x n) * Rh :=
        add_le_add hdf_le (mul_le_mul_of_nonneg_left hdh_le hθ_nonneg)
    _ ≤ (1 + Rf) + Rh * fractionalRatio f g (x n) := by linarith

private lemma tendsto_subseq_fractionalRatio_le {T : H → H} {f g : H → ℝ} {η : ℕ → ℝ}
    {x df dh : ℕ → H} {z : H} {ρ σ : ℝ}
    (hT_sqne : MonotoneOperator.IsStronglyQuasiNonexpansive ρ T) (hρ : 0 ≤ ρ)
    (hz : z ∈ Function.fixedPoints T) (hf : StrongConvexOn Set.univ σ f) (hσ : 0 < σ)
    (hf_nonneg : ∀ w ∈ Set.range T, 0 ≤ f w) (hg : ConcaveOn ℝ Set.univ g)
    (hg_pos : ∀ w ∈ Set.range T, 0 < g w) (hseq : IsAFSSMSeq T f g η x df dh)
    (hη_div : ¬ Summable η) (hη_sq : Summable (fun n ↦ (η n) ^ 2)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ fractionalRatio f g (x (φ k))) atTop
        (𝓝 (Filter.liminf (fun n ↦ fractionalRatio f g (x n)) atTop)) := by
  set θ : ℕ → ℝ := fun n ↦ fractionalRatio f g (x n)
  set L : ℝ := Filter.liminf θ atTop
  have hbdd_ge := isBoundedUnder_ge_fractionalRatio_of_isAFSSMSeq hf_nonneg hg_pos hseq
  have hcobdd_ge := isCoboundedUnder_ge_fractionalRatio_of_isAFSSMSeq hT_sqne hρ hz hf hσ
    hf_nonneg hg hg_pos hseq hη_div hη_sq
  have hfreq_lt (δ : ℝ) (hδ : 0 < δ) : ∀ N : ℕ, ∃ n ≥ N, θ n < L + δ := by
    intro N
    by_contra! hge
    have hL_ge : L + δ ≤ L :=
      Filter.le_liminf_of_le hcobdd_ge (Filter.eventually_atTop.mpr ⟨N, hge⟩)
    linarith
  have hfreq_ball (k N : ℕ) : ∃ n > N, |θ n - L| < 1 / ((k : ℝ) + 1) := by
    have hδ : 0 < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
    have hev_low : ∀ᶠ n in atTop, L - 1 / ((k : ℝ) + 1) < θ n :=
      Filter.eventually_lt_of_lt_liminf (by linarith) hbdd_ge
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev_low
    obtain ⟨n, hn_ge, hn_lt⟩ := hfreq_lt (1 / ((k : ℝ) + 1)) hδ (max (N + 1) M)
    refine ⟨n, (Nat.lt_succ_self N).trans_le ((le_max_left _ _).trans hn_ge), ?_⟩
    exact abs_lt.mpr ⟨by linarith [hM n ((le_max_right _ _).trans hn_ge)], by linarith⟩
  let φ : ℕ → ℕ := Nat.rec
    (Classical.choose (hfreq_ball 0 0))
    (fun k prev ↦ Classical.choose (hfreq_ball (k + 1) prev))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    (Classical.choose_spec (hfreq_ball (k + 1) (φ k))).1
  have hφ_err (k : ℕ) : |θ (φ k) - L| < 1 / ((k : ℝ) + 1) := by
    cases k with
    | zero => exact (Classical.choose_spec (hfreq_ball 0 0)).2
    | succ m => exact (Classical.choose_spec (hfreq_ball (m + 1) (φ m))).2
  refine ⟨φ, hφ_strict, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [Real.dist_eq]
  have hk_le : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
  exact (hφ_err k).trans_le (hk_le.trans_lt hK).le

private lemma isMinOn_of_cluster_subseq {T : H → H} {f g : H → ℝ} {η : ℕ → ℝ}
    {x df dh : ℕ → H} {yStar : H} {σ : ℝ}
    (hT_demi : MonotoneOperator.IsDemiclosedAtZero T)
    (hf : StrongConvexOn Set.univ σ f) (hσ : 0 < σ) (hg : ConcaveOn ℝ Set.univ g)
    (hg_pos : ∀ w ∈ Set.range T, 0 < g w) (hη_sq : Summable (fun n ↦ (η n) ^ 2))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hx_lim : Tendsto (fun k ↦ x (ψ k)) atTop (𝓝 yStar))
    (hres_lim : Tendsto (fun k ↦ T (afssmAux f g (η (ψ k)) (x (ψ k)) (df (ψ k)) (dh (ψ k))) -
      afssmAux f g (η (ψ k)) (x (ψ k)) (df (ψ k)) (dh (ψ k))) atTop (𝓝 0))
    (hratio_le : ∀ z ∈ Function.fixedPoints T,
      Tendsto (fun k ↦ fractionalRatio f g (x (ψ k))) atTop (𝓝 (fractionalRatio f g yStar)) →
        fractionalRatio f g yStar ≤ fractionalRatio f g z) :
    yStar ∈ fractionalSolSet T f g := by
  let u : ℕ → H := fun n ↦ afssmAux f g (η n) (x n) (df n) (dh n)
  have hu_diff : Tendsto (fun k ↦ u (ψ k) - x (ψ k)) atTop (𝓝 0) :=
    (tendsto_u_sub_x_zero_of_isAFSSMSeq (f := f) (g := g) (df := df) (dh := dh) hη_sq).comp
      hψ.tendsto_atTop
  have hu_lim : Tendsto (fun k ↦ u (ψ k)) atTop (𝓝 yStar) := by
    simpa only [sub_add_cancel, zero_add] using hu_diff.add hx_lim
  have hyStar_fix : yStar ∈ Function.fixedPoints T :=
    hT_demi (fun k ↦ u (ψ k)) yStar hu_lim hres_lim
  have hyStar_range : yStar ∈ Set.range T := ⟨yStar, Function.mem_fixedPoints_iff.mp hyStar_fix⟩
  have hf_cont : Continuous f := ConvexOn.continuous_of_univ (hf.convexOn (fun _ ↦ by positivity))
  have hg_cont : Continuous g := ConcaveOn.continuous_of_univ hg
  have hθ_cont : ContinuousAt (fractionalRatio f g) yStar :=
    continuousAt_fractionalRatio hf_cont.continuousAt hg_cont.continuousAt
      (hg_pos yStar hyStar_range).ne'
  have hθ_lim : Tendsto (fun k ↦ fractionalRatio f g (x (ψ k))) atTop
      (𝓝 (fractionalRatio f g yStar)) := (hθ_cont.tendsto).comp hx_lim
  exact mem_fractionalSolSet_iff.mpr ⟨hyStar_fix, fun z hz ↦ hratio_le z hz hθ_lim⟩

private lemma tendsto_of_maingeIndex_afssm {T : H → H} {f g : H → ℝ} {η : ℕ → ℝ}
    {x df dh : ℕ → H} {xStar : H} {ρ σ : ℝ} {n₀ : ℕ}
    (hxStar : xStar ∈ fractionalSolSet T f g)
    (hxStar_uniq : ∀ y, y ∈ fractionalSolSet T f g → y = xStar)
    (hT_sqne : MonotoneOperator.IsStronglyQuasiNonexpansive ρ T) (hρ : 0 < ρ)
    (hT_demi : MonotoneOperator.IsDemiclosedAtZero T)
    (hf : StrongConvexOn Set.univ σ f) (hσ : 0 < σ)
    (hf_nonneg : ∀ w ∈ Set.range T, 0 ≤ f w) (hg : ConcaveOn ℝ Set.univ g)
    (hg_pos : ∀ w ∈ Set.range T, 0 < g w)
    (hseq : IsAFSSMSeq T f g η x df dh) (hη_sq : Summable (fun n ↦ (η n) ^ 2))
    (hx₀ : x 0 ∈ Set.range T) (hbdd : Bornology.IsBounded (Set.range x))
    (hstep_res : ∀ n, ρ * ‖T (afssmAux f g (η n) (x n) (df n) (dh n)) -
        afssmAux f g (η n) (x n) (df n) (dh n)‖ ^ 2 ≤
      ‖x n - xStar‖ ^ 2 - ‖x (n + 1) - xStar‖ ^ 2 + 2 * f xStar * η n + (η n) ^ 2)
    (hν_lim : Tendsto (MonotoneOperator.maingeIndex (fun n ↦ ‖x n - xStar‖ ^ 2) n₀) atTop atTop)
    (hmainge : ∀ n ≥ n₀,
      let ν := MonotoneOperator.maingeIndex (fun k ↦ ‖x k - xStar‖ ^ 2) n₀
      ‖x (ν n) - xStar‖ ^ 2 < ‖x (ν n + 1) - xStar‖ ^ 2 ∧
        ‖x (ν n) - xStar‖ ^ 2 ≤ ‖x (ν n + 1) - xStar‖ ^ 2 ∧
        ‖x n - xStar‖ ^ 2 ≤ ‖x (ν n + 1) - xStar‖ ^ 2) :
    Tendsto x atTop (𝓝 xStar) := by
  let a : ℕ → ℝ := fun n ↦ ‖x n - xStar‖ ^ 2
  let u : ℕ → H := fun n ↦ afssmAux f g (η n) (x n) (df n) (dh n)
  set ν := MonotoneOperator.maingeIndex a n₀
  have hxStar_fix : xStar ∈ Function.fixedPoints T := hxStar.1
  have hgxStar_pos : 0 < g xStar := hg_pos xStar ⟨xStar, Function.mem_fixedPoints_iff.mp hxStar_fix⟩
  have hη_ν0 : Tendsto (fun n ↦ η (ν n)) atTop (𝓝 0) :=
    (tendsto_zero_of_summable_sq hη_sq).comp hν_lim
  have hη_sq_ν0 : Tendsto (fun n ↦ (η (ν n)) ^ 2) atTop (𝓝 0) :=
    hη_sq.tendsto_atTop_zero.comp hν_lim
  have hres_sq_ν0 : Tendsto (fun n ↦ ‖T (u (ν n)) - u (ν n)‖ ^ 2) atTop (𝓝 0) := by
    have htop_ν0 : Tendsto (fun n ↦ (2 * f xStar * η (ν n) + (η (ν n)) ^ 2) / ρ) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds.mul hη_ν0).add hη_sq_ν0).div_const ρ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop_ν0
      (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
    filter_upwards [Filter.eventually_ge_atTop n₀] with n hn
    obtain ⟨_, hle_succ, _⟩ := hmainge n hn
    exact (le_div_iff₀' hρ).mpr (by linarith [hstep_res (ν n)])
  have hres_ν0 : Tendsto (fun n ↦ T (u (ν n)) - u (ν n)) atTop (𝓝 0) :=
    tendsto_zero_of_norm_sq_tendsto_zero hres_sq_ν0
  obtain ⟨Rf, Rh, hRf, hRh, hS_bound⟩ := exists_afssmStepScale_linear_bound
    (hf.convexOn (fun _ ↦ by positivity)) hg hf_nonneg hg_pos hseq hbdd
  have hev_η_le1 : ∀ᶠ n in atTop, η (ν n) ≤ 1 := hη_ν0.eventually_le_const zero_lt_one
  have hev_Rh_η : ∀ᶠ n in atTop, Rh * η (ν n) ≤ g xStar := by
    have hlim : Tendsto (fun n ↦ Rh * η (ν n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := Rh)).mul hη_ν0
    exact hlim.eventually_le_const hgxStar_pos
  set Kθ : ℝ := 2 * fractionalRatio f g xStar + (1 + Rf) / g xStar
  set Cθ : ℝ := (1 + Rf + Rh * Kθ) / (2 * g xStar)
  have hθ_ν_limsup_le : ∀ᶠ n in atTop,
      fractionalRatio f g (x (ν n)) - fractionalRatio f g xStar ≤ Cθ * η (ν n) := by
    have hev_θ_ub : ∀ᶠ n in atTop, fractionalRatio f g (x (ν n)) ≤ Kθ := by
      filter_upwards [Filter.eventually_ge_atTop n₀, hev_η_le1, hev_Rh_η] with n hn hη1 hη_le
      obtain ⟨_, hle_succ, _⟩ := hmainge n hn
      have hle₂ := two_mul_g_mul_sub_le_eta_mul_afssmStepScale hT_sqne hρ.le hxStar_fix hf_nonneg
        hg_pos hseq hx₀ hle_succ
      have hS_le := hS_bound (ν n) (hseq.mem_range hx₀ (ν n))
      have hle₃ : η (ν n) * afssmStepScale f g (x (ν n)) (df (ν n)) (dh (ν n)) ≤
          (1 + Rf) + g xStar * fractionalRatio f g (x (ν n)) := by
        have h1 := mul_le_mul_of_nonneg_left hS_le (hseq.eta_pos (ν n)).le
        have hθ_nn : 0 ≤ fractionalRatio f g (x (ν n)) :=
          fractionalRatio_nonneg (hf_nonneg _ (hseq.mem_range hx₀ (ν n)))
            (hg_pos _ (hseq.mem_range hx₀ (ν n))).le
        have h2 := mul_le_mul_of_nonneg_right hη1 (by linarith : 0 ≤ 1 + Rf)
        have h3 : η (ν n) * Rh * fractionalRatio f g (x (ν n)) ≤
            g xStar * fractionalRatio f g (x (ν n)) :=
          mul_le_mul_of_nonneg_right (by linarith) hθ_nn
        linarith
      have hdiv : fractionalRatio f g (x (ν n)) ≤
          (2 * g xStar * fractionalRatio f g xStar + (1 + Rf)) / g xStar :=
        (le_div_iff₀ hgxStar_pos).mpr (by linarith)
      have hdiv_eq : (2 * g xStar * fractionalRatio f g xStar + (1 + Rf)) / g xStar = Kθ := by
        dsimp only [Kθ]; field_simp [hgxStar_pos.ne']
      linarith
    filter_upwards [Filter.eventually_ge_atTop n₀, hev_θ_ub] with n hn hθ_ub
    obtain ⟨_, hle_succ, _⟩ := hmainge n hn
    have hle₂ := two_mul_g_mul_sub_le_eta_mul_afssmStepScale hT_sqne hρ.le hxStar_fix hf_nonneg
      hg_pos hseq hx₀ hle_succ
    have hS_const : afssmStepScale f g (x (ν n)) (df (ν n)) (dh (ν n)) ≤ 1 + Rf + Rh * Kθ := by
      linarith [hS_bound (ν n) (hseq.mem_range hx₀ (ν n)),
        mul_le_mul_of_nonneg_left hθ_ub hRh.le]
    have hle₃ := hle₂.trans (mul_le_mul_of_nonneg_left hS_const (hseq.eta_pos (ν n)).le)
    dsimp only [Cθ]
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos zero_lt_two hgxStar_pos)]
    linarith
  have hx_ν_conv : Tendsto (fun n ↦ x (ν n)) atTop (𝓝 xStar) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    by_contra hnot
    push Not at hnot
    let χ : ℕ → ℕ := Nat.rec (Classical.choose (hnot 0))
      (fun _ prev ↦ Classical.choose (hnot (prev + 1)))
    have hχ_strict : StrictMono χ := strictMono_nat_of_lt_succ fun k ↦
      (Nat.lt_succ_self (χ k)).trans_le (Classical.choose_spec (hnot (χ k + 1))).1
    have hχ_dist (k : ℕ) : ε ≤ dist (x (ν (χ k))) xStar := by
      cases k with
      | zero => exact (Classical.choose_spec (hnot 0)).2
      | succ m => exact (Classical.choose_spec (hnot (χ m + 1))).2
    obtain ⟨yStar, _, ψ₀, hψ₀_strict, hy_lim⟩ :=
      tendsto_subseq_of_bounded (Metric.isBounded_closure_iff.mpr hbdd)
        (fun k ↦ subset_closure ⟨ν (χ k), rfl⟩)
    have hy_dist : ε ≤ dist yStar xStar :=
      ge_of_tendsto (hy_lim.dist tendsto_const_nhds) (Eventually.of_forall fun j ↦ hχ_dist (ψ₀ j))
    have h_sub_tend : Tendsto (fun j ↦ ν (χ (ψ₀ j))) atTop atTop :=
      hν_lim.comp (hχ_strict.comp hψ₀_strict).tendsto_atTop
    have h_next (k : ℕ) : ∃ j > k, ν (χ (ψ₀ k)) < ν (χ (ψ₀ j)) := by
      obtain ⟨J, hJ⟩ := Filter.tendsto_atTop_atTop.mp h_sub_tend (ν (χ (ψ₀ k)) + 1)
      exact ⟨max (k + 1) J, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_left _ _),
        (Nat.lt_succ_self _).trans_le (hJ _ (le_max_right _ _))⟩
    let β : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ Classical.choose (h_next prev))
    have hβ_strict : StrictMono β := strictMono_nat_of_lt_succ fun k ↦
      (Classical.choose_spec (h_next (β k))).1
    have hψ_strict : StrictMono (fun k ↦ ν (χ (ψ₀ (β k)))) :=
      strictMono_nat_of_lt_succ fun k ↦ (Classical.choose_spec (h_next (β k))).2
    have hy_lim' : Tendsto (fun k ↦ x (ν (χ (ψ₀ (β k))))) atTop (𝓝 yStar) :=
      hy_lim.comp hβ_strict.tendsto_atTop
    have hyStar_sol : yStar ∈ fractionalSolSet T f g := by
      refine isMinOn_of_cluster_subseq hT_demi hf hσ hg hg_pos hη_sq hψ_strict hy_lim'
        (hres_ν0.comp (hχ_strict.comp (hψ₀_strict.comp hβ_strict)).tendsto_atTop)
        fun z hz hθy ↦ ?_
      have hrhs0 : Tendsto (fun k ↦ Cθ * η (ν (χ (ψ₀ (β k))))) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul
          (hη_ν0.comp (hχ_strict.comp (hψ₀_strict.comp hβ_strict)).tendsto_atTop)
      have hev_le :=
        ((hχ_strict.comp (hψ₀_strict.comp hβ_strict)).tendsto_atTop).eventually hθ_ν_limsup_le
      have hle0 := le_of_tendsto_of_tendsto (hθy.sub tendsto_const_nhds) hrhs0 hev_le
      have hxz : fractionalRatio f g xStar ≤ fractionalRatio f g z := hxStar.2 hz
      linarith
    rw [hxStar_uniq yStar hyStar_sol, dist_self] at hy_dist
    linarith
  have ha_ν_succ0 : Tendsto (fun n ↦ a (ν n + 1)) atTop (𝓝 0) := by
    have hux_ν0 : Tendsto (fun n ↦ u (ν n) - x (ν n)) atTop (𝓝 0) :=
      (tendsto_u_sub_x_zero_of_isAFSSMSeq (f := f) (g := g) (df := df) (dh := dh) hη_sq).comp
        hν_lim
    have hx_succ_ν : Tendsto (fun n ↦ x (ν n + 1)) atTop (𝓝 xStar) := by
      have heq : (fun n ↦ x (ν n + 1)) =
          fun n ↦ (T (u (ν n)) - u (ν n)) + (u (ν n) - x (ν n)) + x (ν n) := by
        funext n; rw [hseq.step (ν n)]; abel
      rw [heq]
      simpa using (hres_ν0.add hux_ν0).add hx_ν_conv
    simpa [a] using (hx_succ_ν.sub (tendsto_const_nhds (x := xStar))).norm.pow 2
  have ha0 : Tendsto a atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ha_ν_succ0
      (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
    filter_upwards [Filter.eventually_ge_atTop n₀] with n hn
    exact (hmainge n hn).2.2
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_zero_iff_norm_tendsto_zero.mp
      (tendsto_zero_of_norm_sq_tendsto_zero (v := fun n ↦ x n - xStar) ha0))

private lemma tendsto_unique_fractionalSolSet_of_mem_range_init {T : H → H} {f g : H → ℝ}
    {η : ℕ → ℝ} {x df dh : ℕ → H} {ρ σ M : ℝ}
    (hfix : (Function.fixedPoints T).Nonempty)
    (hT_sqne : MonotoneOperator.IsStronglyQuasiNonexpansive ρ T) (hρ : 0 < ρ)
    (hT_demi : MonotoneOperator.IsDemiclosedAtZero T)
    (hf : StrongConvexOn Set.univ σ f) (hσ : 0 < σ)
    (hf_nonneg : ∀ w ∈ Set.range T, 0 ≤ f w) (hg : ConcaveOn ℝ Set.univ g)
    (hg_pos : ∀ w ∈ Set.range T, 0 < g w) (hg_le : ∀ w ∈ Set.range T, g w ≤ M)
    (hseq : IsAFSSMSeq T f g η x df dh) (hη_div : ¬ Summable η)
    (hη_sq : Summable (fun n ↦ (η n) ^ 2)) (hx₀ : x 0 ∈ Set.range T) :
    ∃ xStar, xStar ∈ fractionalSolSet T f g ∧
      (∀ y, y ∈ fractionalSolSet T f g → y = xStar) ∧
      Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨xStar, hxStar, hxStar_uniq⟩ := existsUnique_mem_fractionalSolSet hfix hT_sqne hρ.le
    hT_demi hf hσ hf_nonneg hg hg_pos hg_le
  have hxStar_fix : xStar ∈ Function.fixedPoints T := hxStar.1
  have hxStar_range : xStar ∈ Set.range T := ⟨xStar, Function.mem_fixedPoints_iff.mp hxStar_fix⟩
  have hgxStar_pos : 0 < g xStar := hg_pos xStar hxStar_range
  have hfxStar_nonneg : 0 ≤ f xStar := hf_nonneg xStar hxStar_range
  have hbdd := isBounded_range_of_isAFSSMSeq hfix hT_sqne hρ.le hf hσ hf_nonneg hg hg_pos hseq hη_sq
  have hη0 : Tendsto η atTop (𝓝 0) := tendsto_zero_of_summable_sq hη_sq
  have hη_sq0 : Tendsto (fun n ↦ (η n) ^ 2) atTop (𝓝 0) := hη_sq.tendsto_atTop_zero
  let u : ℕ → H := fun n ↦ afssmAux f g (η n) (x n) (df n) (dh n)
  let a : ℕ → ℝ := fun n ↦ ‖x n - xStar‖ ^ 2
  have hdiff_bound (n : ℕ) :
      2 * g xStar * η n / afssmStepScale f g (x n) (df n) (dh n) *
          (fractionalRatio f g xStar - fractionalRatio f g (x n)) ≤
        2 * f xStar * η n := by
    have hxn_range : x n ∈ Set.range T := hseq.mem_range hx₀ n
    have hθn_nonneg : 0 ≤ fractionalRatio f g (x n) :=
      fractionalRatio_nonneg (hf_nonneg _ hxn_range) (hg_pos _ hxn_range).le
    have hle_num : g xStar * (fractionalRatio f g xStar - fractionalRatio f g (x n)) ≤ f xStar := by
      rw [mul_sub, mul_comm (g xStar), fractionalRatio_mul_cancel hgxStar_pos.ne']
      linarith [mul_nonneg hgxStar_pos.le hθn_nonneg]
    have hS_ge1 : 1 ≤ afssmStepScale f g (x n) (df n) (dh n) :=
      one_le_afssmStepScale f g (x n) (df n) (dh n)
    have hS_pos : 0 < afssmStepScale f g (x n) (df n) (dh n) :=
      afssmStepScale_pos f g (x n) (df n) (dh n)
    have hcoef_nonneg : 0 ≤ 2 * η n / afssmStepScale f g (x n) (df n) (dh n) :=
      div_nonneg (mul_nonneg zero_le_two (hseq.eta_pos n).le) hS_pos.le
    calc 2 * g xStar * η n / afssmStepScale f g (x n) (df n) (dh n) *
          (fractionalRatio f g xStar - fractionalRatio f g (x n))
        = (2 * η n / afssmStepScale f g (x n) (df n) (dh n)) *
            (g xStar * (fractionalRatio f g xStar - fractionalRatio f g (x n))) := by ring
      _ ≤ (2 * η n / afssmStepScale f g (x n) (df n) (dh n)) * f xStar :=
            mul_le_mul_of_nonneg_left hle_num hcoef_nonneg
      _ = 2 * f xStar * (η n / afssmStepScale f g (x n) (df n) (dh n)) := by ring
      _ ≤ 2 * f xStar * η n :=
            mul_le_mul_of_nonneg_left (div_le_self (hseq.eta_pos n).le hS_ge1)
              (mul_nonneg zero_le_two hfxStar_nonneg)
  have hstep_res (n : ℕ) :
      ρ * ‖T (u n) - u n‖ ^ 2 ≤ a n - a (n + 1) + 2 * f xStar * η n + (η n) ^ 2 := by
    have h1 := norm_sub_sq_le_of_isAFSSMSeq hT_sqne hxStar_fix hf_nonneg hg_pos hseq hx₀ n
    have h2 := hdiff_bound n
    dsimp only [a, u]
    linarith
  refine ⟨xStar, hxStar, hxStar_uniq, ?_⟩
  rcases antitoneOn_Ici_or_exists_maingeIndex a with
    ⟨n₀, hanti⟩ | ⟨n₀, -, -, -, hν_lim, hmainge⟩
  · have ha_conv : ∃ L, Tendsto a atTop (𝓝 L) := by
      refine ⟨sInf (Set.range fun k ↦ a (k + n₀)), ?_⟩
      have hshift_anti : Antitone (fun k ↦ a (k + n₀)) := fun m n hmn ↦
        hanti (Nat.le_add_left n₀ m) (Nat.le_add_left n₀ n) (Nat.add_le_add_right hmn n₀)
      have hshift_bdd : BddBelow (Set.range fun k ↦ a (k + n₀)) :=
        ⟨0, by rintro _ ⟨k, rfl⟩; exact sq_nonneg _⟩
      exact (tendsto_add_atTop_iff_nat n₀).mp (tendsto_atTop_ciInf hshift_anti hshift_bdd)
    obtain ⟨L, ha_lim⟩ := ha_conv
    have hres_sq0 : Tendsto (fun n ↦ ‖T (u n) - u n‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ (le_div_iff₀' hρ).mpr (hstep_res n)) ?_
      have hdiff0 : Tendsto (fun n ↦ a n - a (n + 1)) atTop (𝓝 (L - L)) :=
        ha_lim.sub (ha_lim.comp (tendsto_add_atTop_nat 1))
      rw [sub_self] at hdiff0
      have htop0 : Tendsto (fun n ↦ a n - a (n + 1) + 2 * f xStar * η n + (η n) ^ 2)
          atTop (𝓝 (0 + 2 * f xStar * 0 + 0)) :=
        (hdiff0.add (tendsto_const_nhds.mul hη0)).add hη_sq0
      simpa using htop0.div_const ρ
    have hres0 : Tendsto (fun n ↦ T (u n) - u n) atTop (𝓝 0) :=
      tendsto_zero_of_norm_sq_tendsto_zero hres_sq0
    obtain ⟨φ, hφ_strict, hθφ_lim⟩ := tendsto_subseq_fractionalRatio_le hT_sqne hρ.le hxStar_fix
      hf hσ hf_nonneg hg hg_pos hseq hη_div hη_sq
    obtain ⟨yStar, _, ψ₀, hψ₀_strict, hy_lim⟩ :=
      tendsto_subseq_of_bounded (Metric.isBounded_closure_iff.mpr hbdd)
        (fun j ↦ subset_closure ⟨φ j, rfl⟩)
    set ψ := φ ∘ ψ₀
    have hψ_strict : StrictMono ψ := hφ_strict.comp hψ₀_strict
    have hθψ_lim : Tendsto (fun j ↦ fractionalRatio f g (x (ψ j))) atTop
        (𝓝 (Filter.liminf (fun n ↦ fractionalRatio f g (x n)) atTop)) :=
      hθφ_lim.comp hψ₀_strict.tendsto_atTop
    have hyStar_sol : yStar ∈ fractionalSolSet T f g := by
      refine isMinOn_of_cluster_subseq hT_demi hf hσ hg hg_pos hη_sq hψ_strict hy_lim
        (hres0.comp hψ_strict.tendsto_atTop) fun z hz hθy ↦ ?_
      rw [tendsto_nhds_unique hθy hθψ_lim]
      exact liminf_fractionalRatio_le_of_isAFSSMSeq hT_sqne hρ.le hz hf hσ hf_nonneg hg hg_pos
        hseq hη_div hη_sq
    rw [hxStar_uniq yStar hyStar_sol] at hy_lim
    have ha_sub0 : Tendsto (fun j ↦ a (ψ j)) atTop (𝓝 0) := by
      have hsub := (hy_lim.sub (tendsto_const_nhds (x := xStar))).norm.pow 2
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] at hsub
      exact hsub
    have hL0 : L = 0 := tendsto_nhds_unique (ha_lim.comp hψ_strict.tendsto_atTop) ha_sub0
    rw [hL0] at ha_lim
    exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (tendsto_zero_iff_norm_tendsto_zero.mp
        (tendsto_zero_of_norm_sq_tendsto_zero (v := fun n ↦ x n - xStar) ha_lim))
  · exact tendsto_of_maingeIndex_afssm hxStar hxStar_uniq hT_sqne hρ hT_demi hf hσ hf_nonneg hg
      hg_pos hseq hη_sq hx₀ hbdd hstep_res hν_lim hmainge

/-- Unconditional global convergence of AFSSM: on a finite-dimensional real inner product space, if
$T$ is $\rho$-strongly quasi-nonexpansive ($\rho > 0$) and demiclosed at zero with
$\mathrm{Fix}(T) \ne \emptyset$, $f$ is globally $\sigma$-strongly convex ($\sigma > 0$) and
nonnegative on $\mathrm{im}(T)$, $g$ is globally concave with $0 < g \le M$ on $\mathrm{im}(T)$,
and the step sizes satisfy $\sum_n \eta_n = \infty$ and $\sum_n \eta_n^2 < \infty$, then the
fractional optimization problem admits a unique solution $x^*$ and any AFSSM trajectory
$\{x_n\}_{n \in \mathbb{N}}$ converges to $x^*$ (without requiring $x_0 \in \mathrm{im}(T)$ or any
uniform positive lower bound on $g$). -/
theorem tendsto_unique_fractionalSolSet_of_isAFSSMSeq {T : H → H} {f g : H → ℝ} {η : ℕ → ℝ}
    {x df dh : ℕ → H} {ρ σ M : ℝ} (hfix : (Function.fixedPoints T).Nonempty)
    (hT_sqne : MonotoneOperator.IsStronglyQuasiNonexpansive ρ T) (hρ : 0 < ρ)
    (hT_demi : MonotoneOperator.IsDemiclosedAtZero T)
    (hf : StrongConvexOn Set.univ σ f) (hσ : 0 < σ)
    (hf_nonneg : ∀ w ∈ Set.range T, 0 ≤ f w) (hg : ConcaveOn ℝ Set.univ g)
    (hg_pos : ∀ w ∈ Set.range T, 0 < g w) (hg_le : ∀ w ∈ Set.range T, g w ≤ M)
    (hseq : IsAFSSMSeq T f g η x df dh) (hη_div : ¬ Summable η)
    (hη_sq : Summable (fun n ↦ (η n) ^ 2)) :
    ∃ xStar, xStar ∈ fractionalSolSet T f g ∧
      (∀ y, y ∈ fractionalSolSet T f g → y = xStar) ∧
      Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨hseq', hx₀'⟩ := hseq.shift_one hg_pos
  have hη_div' : ¬ Summable (fun n ↦ η (n + 1)) := by rwa [summable_nat_add_iff 1]
  have hη_sq' : Summable (fun n ↦ (η (n + 1)) ^ 2) := (summable_nat_add_iff 1).mpr hη_sq
  obtain ⟨xStar, hxStar, huniq, hlim'⟩ :=
    tendsto_unique_fractionalSolSet_of_mem_range_init hfix hT_sqne hρ hT_demi hf hσ hf_nonneg hg
      hg_pos hg_le hseq' hη_div' hη_sq' hx₀'
  exact ⟨xStar, hxStar, huniq, (tendsto_add_atTop_iff_nat 1).mp hlim'⟩

/-- `∃!` packaging of `tendsto_unique_fractionalSolSet_of_isAFSSMSeq`: the unique optimal fixed
point $x^* \in \mathcal{S}$ satisfies $x_n \to x^*$ along every AFSSM trajectory. -/
theorem existsUnique_and_tendsto_of_isAFSSMSeq {T : H → H} {f g : H → ℝ} {η : ℕ → ℝ}
    {x df dh : ℕ → H} {ρ σ M : ℝ} (hfix : (Function.fixedPoints T).Nonempty)
    (hT_sqne : MonotoneOperator.IsStronglyQuasiNonexpansive ρ T) (hρ : 0 < ρ)
    (hT_demi : MonotoneOperator.IsDemiclosedAtZero T)
    (hf : StrongConvexOn Set.univ σ f) (hσ : 0 < σ)
    (hf_nonneg : ∀ w ∈ Set.range T, 0 ≤ f w) (hg : ConcaveOn ℝ Set.univ g)
    (hg_pos : ∀ w ∈ Set.range T, 0 < g w) (hg_le : ∀ w ∈ Set.range T, g w ≤ M)
    (hseq : IsAFSSMSeq T f g η x df dh) (hη_div : ¬ Summable η)
    (hη_sq : Summable (fun n ↦ (η n) ^ 2)) :
    ∃! xStar, xStar ∈ fractionalSolSet T f g ∧ Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨xStar, hxStar, huniq, hlim⟩ := tendsto_unique_fractionalSolSet_of_isAFSSMSeq hfix hT_sqne
    hρ hT_demi hf hσ hf_nonneg hg hg_pos hg_le hseq hη_div hη_sq
  exact ⟨xStar, ⟨hxStar, hlim⟩, fun _ ⟨hy, _⟩ ↦ huniq _ hy⟩

end AFSSMConvergence

/-! ### 3. Multi-Operator Composition and Convex-Combination Corollaries -/

section MultiOperatorCorollaries
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Sequential-composition corollary for AFSSM: applying AFSSM to a finite nonempty composition
$T = T_m \circ \cdots \circ T_1$ of $1$-Lipschitz strongly quasi-nonexpansive operators with
positive parameters and nonempty common fixed-point set $\bigcap_{U \in L} \mathrm{Fix}(U)$
yields unique global convergence to the minimizer over $\bigcap_{U \in L} \mathrm{Fix}(U)$. -/
theorem existsUnique_and_tendsto_of_isAFSSMSeq_foldr_comp {L : List (H → H)} (hL : L ≠ [])
    (hSQNE : ∀ U ∈ L, ∃ ρ > 0, MonotoneOperator.IsStronglyQuasiNonexpansive ρ U)
    (hLip : ∀ U ∈ L, LipschitzWith 1 U)
    (hfix : (⋂ U ∈ L, Function.fixedPoints U).Nonempty)
    {f g : H → ℝ} {η : ℕ → ℝ} {x df dh : ℕ → H} {σ M : ℝ}
    (hf : StrongConvexOn Set.univ σ f) (hσ : 0 < σ)
    (hf_nonneg : ∀ w ∈ Set.range (L.foldr Function.comp id), 0 ≤ f w)
    (hg : ConcaveOn ℝ Set.univ g)
    (hg_pos : ∀ w ∈ Set.range (L.foldr Function.comp id), 0 < g w)
    (hg_le : ∀ w ∈ Set.range (L.foldr Function.comp id), g w ≤ M)
    (hseq : IsAFSSMSeq (L.foldr Function.comp id) f g η x df dh)
    (hη_div : ¬ Summable η) (hη_sq : Summable (fun n ↦ (η n) ^ 2)) :
    ∃! xStar,
      xStar ∈ (⋂ U ∈ L, Function.fixedPoints U) ∧
        IsMinOn (fractionalRatio f g) (⋂ U ∈ L, Function.fixedPoints U) xStar ∧
        Tendsto x atTop (𝓝 xStar) := by
  set T : H → H := L.foldr Function.comp id
  have hfp_eq : Function.fixedPoints T = ⋂ U ∈ L, Function.fixedPoints U :=
    MonotoneOperator.fixedPoints_foldr_comp_of_isStronglyQuasiNonexpansive hL hSQNE hfix
  obtain ⟨ρ, hρ, hT_sqne⟩ :=
    MonotoneOperator.exists_pos_isStronglyQuasiNonexpansive_foldr_comp hL hSQNE hfix
  have hT_demi : MonotoneOperator.IsDemiclosedAtZero T :=
    (MonotoneOperator.lipschitzWith_one_foldr_comp hLip).isDemiclosedAtZero
  have hT_fix : (Function.fixedPoints T).Nonempty := hfp_eq.symm ▸ hfix
  obtain ⟨xStar, ⟨hxStar, hlim⟩, huniq⟩ := existsUnique_and_tendsto_of_isAFSSMSeq hT_fix hT_sqne
    hρ hT_demi hf hσ hf_nonneg hg hg_pos hg_le hseq hη_div hη_sq
  rw [mem_fractionalSolSet_iff, hfp_eq] at hxStar
  refine ⟨xStar, ⟨hxStar.1, hxStar.2, hlim⟩, fun y ⟨hy_fp, hy_min, hy_lim⟩ ↦ huniq y ⟨?_, hy_lim⟩⟩
  rw [mem_fractionalSolSet_iff, hfp_eq]
  exact ⟨hy_fp, hy_min⟩

/-- Simultaneous convex-combination corollary for AFSSM: applying AFSSM to a convex combination
$T = \sum_{i \in \iota} \omega_i T_i$ ($\omega_i > 0$, $\sum_i \omega_i = 1$) of $1$-Lipschitz
strongly quasi-nonexpansive operators with positive parameters and nonempty common fixed-point set
$\bigcap_{i \in \iota} \mathrm{Fix}(T_i)$ yields unique global convergence to the minimizer over
$\bigcap_{i \in \iota} \mathrm{Fix}(T_i)$. -/
theorem existsUnique_and_tendsto_of_isAFSSMSeq_sum_smul {ι : Type*} [Fintype ι] [Nonempty ι]
    {ω ρ : ι → ℝ} {T : ι → H → H} (hω : ∀ i, 0 < ω i) (hω1 : ∑ i, ω i = 1)
    (hρ : ∀ i, 0 < ρ i)
    (hT : ∀ i, MonotoneOperator.IsStronglyQuasiNonexpansive (ρ i) (T i))
    (hLip : ∀ i, LipschitzWith 1 (T i))
    (hfix : (⋂ i, Function.fixedPoints (T i)).Nonempty)
    {f g : H → ℝ} {η : ℕ → ℝ} {x df dh : ℕ → H} {σ M : ℝ}
    (hf : StrongConvexOn Set.univ σ f) (hσ : 0 < σ)
    (hf_nonneg : ∀ w ∈ Set.range (fun y ↦ ∑ i, ω i • T i y), 0 ≤ f w)
    (hg : ConcaveOn ℝ Set.univ g)
    (hg_pos : ∀ w ∈ Set.range (fun y ↦ ∑ i, ω i • T i y), 0 < g w)
    (hg_le : ∀ w ∈ Set.range (fun y ↦ ∑ i, ω i • T i y), g w ≤ M)
    (hseq : IsAFSSMSeq (fun y ↦ ∑ i, ω i • T i y) f g η x df dh)
    (hη_div : ¬ Summable η) (hη_sq : Summable (fun n ↦ (η n) ^ 2)) :
    ∃! xStar,
      xStar ∈ (⋂ i, Function.fixedPoints (T i)) ∧
        IsMinOn (fractionalRatio f g) (⋂ i, Function.fixedPoints (T i)) xStar ∧
        Tendsto x atTop (𝓝 xStar) := by
  let S : H → H := fun y ↦ ∑ i, ω i • T i y
  have hfp_eq : Function.fixedPoints S = ⋂ i, Function.fixedPoints (T i) :=
    MonotoneOperator.fixedPoints_sum_smul_of_isStronglyQuasiNonexpansive hω hω1 hρ hT hfix
  obtain ⟨ρComb, hρComb, hS_sqne⟩ :=
    MonotoneOperator.exists_pos_isStronglyQuasiNonexpansive_sum_smul hω hω1 hρ hT hfix
  have hS_demi : MonotoneOperator.IsDemiclosedAtZero S :=
    (MonotoneOperator.lipschitzWith_one_univ_sum_smul (fun i ↦ (hω i).le) hω1
      hLip).isDemiclosedAtZero
  have hS_fix : (Function.fixedPoints S).Nonempty := hfp_eq.symm ▸ hfix
  obtain ⟨xStar, ⟨hxStar, hlim⟩, huniq⟩ := existsUnique_and_tendsto_of_isAFSSMSeq hS_fix hS_sqne
    hρComb hS_demi hf hσ hf_nonneg hg hg_pos hg_le hseq hη_div hη_sq
  rw [mem_fractionalSolSet_iff, hfp_eq] at hxStar
  refine ⟨xStar, ⟨hxStar.1, hxStar.2, hlim⟩, fun y ⟨hy_fp, hy_min, hy_lim⟩ ↦ huniq y ⟨?_, hy_lim⟩⟩
  rw [mem_fractionalSolSet_iff, hfp_eq]
  exact ⟨hy_fp, hy_min⟩

end MultiOperatorCorollaries

/-! ### 4. Unbounded-Domain 2D Nonsmooth Witness -/

section Witness

private lemma summable_shift_inv_sq (c : ℕ) :
    Summable (fun n : ℕ ↦ (1 / ((n : ℝ) + (c : ℝ))) ^ 2) := by
  have heq : (fun n : ℕ ↦ (1 / ((n : ℝ) + (c : ℝ))) ^ 2) =
      fun n : ℕ ↦ 1 / (((n + c : ℕ) : ℝ) ^ 2) := by
    ext n; push_cast; rw [one_div_pow]
  rw [heq]
  exact (summable_nat_add_iff c).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)

private lemma not_summable_shift_inv (c : ℕ) :
    ¬ Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + (c : ℝ))) := by
  have heq : (fun n : ℕ ↦ 1 / ((n : ℝ) + (c : ℝ))) = fun n : ℕ ↦ 1 / ((n + c : ℕ) : ℝ) := by
    ext n; push_cast; rfl
  rw [heq]
  exact fun h ↦ Real.not_summable_one_div_natCast ((summable_nat_add_iff c).mp h)

private lemma norm_sq_fin2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

private lemma exp_convexOn_coord0 :
    ConvexOn ℝ Set.univ (fun v : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-(v 0))) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [show -(a * u 0 + b * v 0) = a * -(u 0) + b * -(v 0) by ring]
  simpa only [smul_eq_mul] using
    convexOn_exp.2 (Set.mem_univ (-(u 0))) (Set.mem_univ (-(v 0))) ha hb hab

/-- Genuine 2D nonsmooth, unbounded-domain witness satisfying every hypothesis of
`tendsto_unique_fractionalSolSet_of_isAFSSMSeq`: on $\mathbb{R}^2$ with the unbounded
closed convex set $C = \{v \mid v_0 \ge 0,\; v_1 \ge 0\}$, $T = P_C$ ($1$-strongly
quasi-nonexpansive, demiclosed, $\mathrm{im}(T) = \mathrm{Fix}(T) = C$), the nonsmooth
$1$-strongly convex numerator $f(v) = \frac{1}{2}\|v\|^2 + |v_0 - 1| + 1$, the non-constant
concave denominator $g(v) = 2 - e^{-v_0}$ (strictly positive on $C$ with $0 < g \le 2$ on $C$,
though unbounded below to $1$ and negative outside $v_0 > -\ln 2$), step sizes
$\eta_n = 1/(n+1)$, and initial point $x_0 = (1, -1) \notin \mathrm{im}(T)$, the AFSSM
trajectory $\{x_n\}$ exists and converges to the unique minimizer $x^* \in \mathcal{S}$. -/
theorem exists_unbounded_nonsmooth_afssm_convergence_fin2 :
    ∃ (T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (f g : EuclideanSpace ℝ (Fin 2) → ℝ) (η : ℕ → ℝ)
      (x df dh : ℕ → EuclideanSpace ℝ (Fin 2)) (ρ σ M : ℝ),
      ¬ Bornology.IsBounded (Function.fixedPoints T) ∧
      0 < ρ ∧ MonotoneOperator.IsStronglyQuasiNonexpansive ρ T ∧
      MonotoneOperator.IsDemiclosedAtZero T ∧
      (Function.fixedPoints T).Nonempty ∧
      0 < σ ∧ StrongConvexOn Set.univ σ f ∧ (∀ w ∈ Set.range T, 0 ≤ f w) ∧
      0 < M ∧ ConcaveOn ℝ Set.univ g ∧ (∀ w ∈ Set.range T, 0 < g w) ∧
      (∀ w ∈ Set.range T, g w ≤ M) ∧
      IsAFSSMSeq T f g η x df dh ∧ ¬ Summable η ∧ Summable (fun n ↦ (η n) ^ 2) ∧
      x 0 ∉ Set.range T ∧
      ∃! xStar, xStar ∈ fractionalSolSet T f g ∧ Tendsto x atTop (𝓝 xStar) := by
  let C : Set (EuclideanSpace ℝ (Fin 2)) := {v | 0 ≤ v 0 ∧ 0 ≤ v 1}
  have hC_ne : C.Nonempty := ⟨0, le_rfl, le_rfl⟩
  have hC_conv : Convex ℝ C := by
    intro u hu v hv a b ha hb _
    simp only [C, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu hv ⊢
    exact ⟨add_nonneg (mul_nonneg ha hu.1) (mul_nonneg hb hv.1),
      add_nonneg (mul_nonneg ha hu.2) (mul_nonneg hb hv.2)⟩
  have hC_closed : IsClosed C := by
    have h0 : Continuous fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0 :=
      PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0
    have h1 : Continuous fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1 :=
      PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1
    exact (isClosed_le continuous_const h0).inter (isClosed_le continuous_const h1)
  let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := metricProj C
  have hT_fix_eq : Function.fixedPoints T = C :=
    MonotoneOperator.fixedPoints_metricProj_eq hC_ne hC_closed hC_conv
  have hT_range_eq : Set.range T = C :=
    MonotoneOperator.range_metricProj_eq hC_ne hC_closed hC_conv
  have hC_unbdd : ¬ Bornology.IsBounded C := by
    intro hbdd
    rw [isBounded_iff_forall_norm_le] at hbdd
    obtain ⟨R, hR⟩ := hbdd
    set m : ℝ := max R 0 + 1
    have hm_mem : EuclideanSpace.single 0 m ∈ C := by
      simp only [C, Set.mem_ofPred_eq, PiLp.single_apply, Fin.isValue]
      exact ⟨by simp; linarith [le_max_right R 0], by simp⟩
    have hm_norm := hR _ hm_mem
    have hnorm_sq : ‖(EuclideanSpace.single 0 m : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = m ^ 2 := by
      rw [norm_sq_fin2]; simp
    have hle : m ≤ R := by
      have hm_pos : 0 ≤ m := by positivity
      nlinarith [norm_nonneg (EuclideanSpace.single 0 m : EuclideanSpace ℝ (Fin 2))]
    linarith [le_max_left R 0]
  let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2 + |v 0 - 1| + 1
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ 2 - Real.exp (-(v 0))
  let η : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let x₀ : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else (-1 : ℝ))
  have hf_sc : StrongConvexOn Set.univ 1 f := by
    have hlin : ConvexOn ℝ Set.univ (fun v : EuclideanSpace ℝ (Fin 2) ↦ |v 0 - 1| + 1) := by
      have habs : ConvexOn ℝ Set.univ (fun v : EuclideanSpace ℝ (Fin 2) ↦ |v 0 - 1|) := by
        refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hlin : a * u 0 + b * v 0 - 1 = a * (u 0 - 1) + b * (v 0 - 1) := by
          calc a * u 0 + b * v 0 - 1 = a * u 0 + b * v 0 - (a + b) := by rw [hab]
            _ = a * (u 0 - 1) + b * (v 0 - 1) := by ring
        rw [hlin]
        calc |a * (u 0 - 1) + b * (v 0 - 1)|
            ≤ |a * (u 0 - 1)| + |b * (v 0 - 1)| := abs_add_le _ _
          _ = a * |u 0 - 1| + b * |v 0 - 1| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      exact habs.add (convexOn_const 1 convex_univ)
    rw [strongConvexOn_iff_convex]
    have hfun : (fun v : EuclideanSpace ℝ (Fin 2) ↦ f v - 1 / 2 * ‖v‖ ^ 2) =
        fun v ↦ |v 0 - 1| + 1 := by
      ext v; simp [f]; ring
    rwa [hfun]
  have hf_univ : ConvexOn ℝ Set.univ f := hf_sc.convexOn (fun _ ↦ by positivity)
  have hg_conc : ConcaveOn ℝ Set.univ g := by
    have hneg : ConvexOn ℝ Set.univ (-g) := by
      have heq : (-g) = fun v : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-(v 0)) + (-2 : ℝ) := by
        ext v; simp [g]; ring
      rw [heq]
      exact exp_convexOn_coord0.add (convexOn_const (-2 : ℝ) convex_univ)
    simpa only [neg_neg] using hneg.neg
  have hg₀ : 0 < g x₀ := by
    have hx0_coord : x₀ 0 = 1 := rfl
    have hexp_le : Real.exp (-(x₀ 0)) ≤ 1 := by
      rw [hx0_coord]
      exact Real.exp_le_one_iff.mpr (by norm_num)
    dsimp only [g]
    linarith
  obtain ⟨x, df, dh, hx_init, hseq⟩ :=
    exists_isAFSSMSeq T (f := f) (g := g) (η := η) (x₀ := x₀) hf_univ hg_conc
      (fun n ↦ by dsimp [η]; positivity) hg₀
  have hx₀_not_mem : x 0 ∉ Set.range T := by
    rw [hT_range_eq, hx_init]
    rintro ⟨_, h1⟩
    have hval : x₀ 1 = -1 := rfl
    linarith
  have hf_nonneg : ∀ w ∈ Set.range T, 0 ≤ f w := fun w _ ↦ by
    dsimp only [f]; positivity
  have hg_pos : ∀ w ∈ Set.range T, 0 < g w := by
    intro w hw
    rw [hT_range_eq] at hw
    have hexp_le : Real.exp (-(w 0)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hw.1])
    dsimp only [g]
    linarith
  have hg_le : ∀ w ∈ Set.range T, g w ≤ 2 := by
    intro w _
    have hexp_pos : 0 < Real.exp (-(w 0)) := Real.exp_pos _
    dsimp only [g]
    linarith
  have hη_div : ¬ Summable η := by simpa [η] using not_summable_shift_inv 1
  have hη_sq : Summable (fun n ↦ (η n) ^ 2) := by simpa [η] using summable_shift_inv_sq 1
  have hT_sqne : MonotoneOperator.IsStronglyQuasiNonexpansive 1 T :=
    MonotoneOperator.isStronglyQuasiNonexpansive_one_metricProj C
  have hT_demi : MonotoneOperator.IsDemiclosedAtZero T :=
    (lipschitzWith_one_metricProj C).isDemiclosedAtZero
  have hT_fix : (Function.fixedPoints T).Nonempty := hT_fix_eq.symm ▸ hC_ne
  refine ⟨T, f, g, η, x, df, dh, 1, 1, 2, hT_fix_eq.symm ▸ hC_unbdd, zero_lt_one, hT_sqne,
    hT_demi, hT_fix, zero_lt_one, hf_sc, hf_nonneg, zero_lt_two, hg_conc, hg_pos, hg_le,
    hseq, hη_div, hη_sq, hx₀_not_mem, ?_⟩
  exact existsUnique_and_tendsto_of_isAFSSMSeq hT_fix hT_sqne zero_lt_one hT_demi hf_sc
    zero_lt_one hf_nonneg hg_conc hg_pos hg_le hseq hη_div hη_sq

end Witness

end Papers.arxiv_2509_01151
