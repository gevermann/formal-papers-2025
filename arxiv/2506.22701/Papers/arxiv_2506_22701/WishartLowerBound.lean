module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi Jie Yu, "Lower bounds for trace
   estimation via Block Krylov and other methods", arXiv:2506.22701,
   https://arxiv.org/abs/2506.22701. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2506_22701.AdaptiveQuery
public import Papers.arxiv_2506_22701.WishartPrelims
public import TauCeti.Probability.Distributions.Wishart.Nonsingular

import PaperLib.Probability.RandomMatrix.WishartExtremeEigenvalues
import PaperLib.Probability.RandomMatrix.WishartHouseholderChart
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2506_22701.WishartPosterior
import TauCeti.Probability.Distributions.Wishart.Congruence

/-!
# Query Lower Bounds for Inverse and Inverse-Power Trace Estimation

Proves the main lower-bound theorems of Section `\label{sec:wishart}` of Shi Jie Yu,
*Lower bounds for trace estimation via Block Krylov and other methods* (`arXiv:2506.22701`),
under standard Lean axioms:

- Theorem `\label{thm:inv_power_trace_estimation}` (`inv_power_trace_lower_bound`): for any
  `p > 1 / 2` and `C > 0`, there exists `δ₀ > 0` depending only on `p` and `C` such that any
  deterministic adaptive `n`-query matrix-vector algorithm estimating `tr(W^{-p})` within a
  multiplicative factor `C` with probability at least `1 - δ` (`δ < δ₀`) on a `d × d` Wishart
  matrix (`d ≥ 2`) must make strictly more than `d / 2` queries (`d / 2 < n`).
- Scale invariance (`inv_power_trace_lower_bound_of_scale`): the identical threshold `δ₀` and
  lower bound `d / 2 < n` hold for every Wishart scale `W ~ W_d(d, σ I_d)` (`σ > 0`), including
  both unit-scale `W_d(d, I_d)` and normalized `W_d(d, d⁻¹ I_d)`.
- Randomized algorithms (`inv_power_trace_lower_bound_randomized`): Yao-style Fubini reduction
  extending the lower bound to arbitrary randomized adaptive matrix-vector protocols.
- Theorem `\label{thm:inv_trace_lower_bd_rephrased_rephrased}` (`inv_trace_lower_bound` and its
  general-scale and randomized corollaries): the `p = 1` specialization for `tr(W⁻¹)`.

## Main declarations

- `Papers.«arxiv-2506.22701».inv_power_trace_lower_bound`
- `Papers.«arxiv-2506.22701».inv_power_trace_lower_bound_of_scale`
- `Papers.«arxiv-2506.22701».inv_power_trace_lower_bound_randomized`
- `Papers.«arxiv-2506.22701».inv_trace_lower_bound`
- `Papers.«arxiv-2506.22701».inv_trace_lower_bound_of_scale`
- `Papers.«arxiv-2506.22701».inv_trace_lower_bound_randomized`
- `Papers.«arxiv-2506.22701».exists_inv_trace_exact_estimator_finTwo`

## Source correspondence

- `main.tex` (`arXiv:2506.22701`, Section `\label{sec:wishart}`):
  - `\label{thm:inv_trace_lower_bd_rephrased_rephrased}` (Chewi et al. 2024):
    `inv_trace_lower_bound`, `inv_trace_lower_bound_of_scale`,
    `inv_trace_lower_bound_randomized`.
  - `\label{thm:inv_power_trace_estimation}`:
    `inv_power_trace_lower_bound`, `inv_power_trace_lower_bound_of_scale`,
    `inv_power_trace_lower_bound_randomized`.

## Formalization notes

- Because the multiplicative accuracy condition `C⁻¹ tr(W^{-p}) ≤ est ≤ C tr(W^{-p})` is invariant
  under positive scalar rescaling `W ↦ s W` (with `est ↦ s^{-p} est`), Theorems 4 and 5
  (`\label{thm:inv_trace_lower_bd_rephrased_rephrased}`, `\label{thm:inv_power_trace_estimation}`)
  hold for every Wishart scale `σ > 0` (`inv_power_trace_lower_bound_of_scale`,
  `inv_trace_lower_bound_of_scale`), resolving the Wishart normalization mismatch in
  Section `\label{subsec:prelim_block_krylov}`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2506_22701

private abbrev Mat (k : ℕ) := Matrix (Fin k) (Fin k) ℝ
private abbrev Sym (k : ℕ) := selfAdjoint.submodule ℝ (Mat k)

/-! ### 1. Helper Lemmas -/

section Helpers

private lemma wishartMinEigenvalue_pos_of_posDef {k : ℕ} (hk : 1 ≤ k) {W : Sym k}
    (hW : (W : Mat k).PosDef) : 0 < TauCeti.Probability.wishartMinEigenvalue W := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨v, hv1, hv_eig⟩ := TauCeti.Probability.exists_unit_eigenvector_wishartMinEigenvalue W
  have hv_ne : v ≠ 0 := by intro h0; simp [h0] at hv1
  have hpos : 0 < dotProduct v ((W : Mat (m + 1)) *ᵥ v) := by
    simpa [star_trivial] using hW.dotProduct_mulVec_pos hv_ne
  rw [hv_eig, dotProduct_smul, smul_eq_mul, hv1, mul_one] at hpos
  exact hpos

private lemma measureReal_inter_ge_add_sub_one {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {A B : Set α}
    (hB : MeasurableSet B) :
    μ.real A + μ.real B - 1 ≤ μ.real (A ∩ B) := by
  have h := measureReal_union_add_inter (μ := μ) (s := A) hB
  have hu : μ.real (A ∪ B) ≤ 1 := by
    have hle : μ (A ∪ B) ≤ μ Set.univ := measure_mono (Set.subset_univ _)
    rw [measure_univ] at hle
    exact (ENNReal.toReal_le_toReal (measure_ne_top μ _) ENNReal.one_ne_top).mpr hle
  linarith

private lemma measureReal_compl_eq_one_sub {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {A : Set α} (hA : MeasurableSet A) :
    μ.real Aᶜ = 1 - μ.real A := by
  rw [Measure.real, prob_compl_eq_one_sub hA,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
  simp [Measure.real]

private lemma measureReal_mono_ae {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {A B : Set α} (h : A ≤ᵐ[μ] B) :
    μ.real A ≤ μ.real B :=
  (ENNReal.toReal_le_toReal (measure_ne_top μ A) (measure_ne_top μ B)).mpr (measure_mono_ae h)

private def scaleAdaptiveProtocol {d n : ℕ} (s : ℝ) (P : AdaptiveQueryProtocol d n) :
    AdaptiveQueryProtocol d n where
  query k hist := P.query k (fun i ↦ s • hist i)
  measurable_query k := (P.measurable_query k).comp
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun r ↦
      measurable_const.mul ((measurable_pi_apply r).comp (measurable_pi_apply i)))

private lemma responsesUpTo_smul' {d n : ℕ} (s : ℝ) (P : AdaptiveQueryProtocol d n)
    (W : Mat d) :
    ∀ (k : ℕ) (hk : k ≤ n),
      P.responsesUpTo (s • W) k hk =
        fun i ↦ s • (scaleAdaptiveProtocol s P).responsesUpTo W k hk i
  | 0, _ => funext fun i ↦ Fin.elim0 i
  | k + 1, hk => by
    have hih := responsesUpTo_smul' s P W k (Nat.le_of_succ_le hk)
    funext i
    induction i using Fin.lastCases with
    | last =>
      change (Fin.snoc (α := fun _ : Fin (k + 1) ↦ Fin d → ℝ)
        (P.responsesUpTo (s • W) k (Nat.le_of_succ_le hk))
        ((s • W) *ᵥ P.query ⟨k, hk⟩ (P.responsesUpTo (s • W) k (Nat.le_of_succ_le hk))))
          (Fin.last k) =
        s • (Fin.snoc (α := fun _ : Fin (k + 1) ↦ Fin d → ℝ)
          ((scaleAdaptiveProtocol s P).responsesUpTo W k (Nat.le_of_succ_le hk))
          (W *ᵥ (scaleAdaptiveProtocol s P).query ⟨k, hk⟩
            ((scaleAdaptiveProtocol s P).responsesUpTo W k (Nat.le_of_succ_le hk)))) (Fin.last k)
      rw [Fin.snoc_last, Fin.snoc_last, hih, Matrix.smul_mulVec]
      rfl
    | cast j =>
      change (Fin.snoc (α := fun _ : Fin (k + 1) ↦ Fin d → ℝ)
        (P.responsesUpTo (s • W) k (Nat.le_of_succ_le hk)) _) j.castSucc =
        s • (Fin.snoc (α := fun _ : Fin (k + 1) ↦ Fin d → ℝ)
          ((scaleAdaptiveProtocol s P).responsesUpTo W k (Nat.le_of_succ_le hk)) _) j.castSucc
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact congrFun hih j

private lemma responses_smul' {d n : ℕ} (s : ℝ) (P : AdaptiveQueryProtocol d n) (W : Mat d) :
    P.responses (s • W) = fun i ↦ s • (scaleAdaptiveProtocol s P).responses W i :=
  responsesUpTo_smul' s P W n le_rfl

private lemma exists_det_of_prod_measureReal_ge {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α]
    (P_alg : Measure Ω) [IsProbabilityMeasure P_alg]
    (μ : Measure α) [IsProbabilityMeasure μ]
    {S : Set (Ω × α)} (hS : MeasurableSet S) {r : ℝ}
    (hr : r ≤ (P_alg.prod μ).real S) :
    ∃ ω : Ω, r ≤ μ.real (Prod.mk ω ⁻¹' S) := by
  by_contra h
  push Not at h
  have hmeas_e : Measurable (fun ω : Ω ↦ μ (Prod.mk ω ⁻¹' S)) :=
    measurable_measure_prodMk_left hS
  have hmeas_r : Measurable (fun ω : Ω ↦ μ.real (Prod.mk ω ⁻¹' S)) :=
    hmeas_e.ennreal_toReal
  have hprod_eq : (P_alg.prod μ).real S = ∫ ω, μ.real (Prod.mk ω ⁻¹' S) ∂P_alg := by
    have hpa : (P_alg.prod μ) S = ∫⁻ ω, μ (Prod.mk ω ⁻¹' S) ∂P_alg := Measure.prod_apply hS
    have hlt_top : ∀ ω : Ω, μ (Prod.mk ω ⁻¹' S) < ⊤ := fun ω ↦ measure_lt_top μ _
    rw [Measure.real, hpa, ← integral_toReal hmeas_e.aemeasurable (ae_of_all _ hlt_top)]
    rfl
  have hdiff_int : Integrable (fun ω : Ω ↦ r - μ.real (Prod.mk ω ⁻¹' S)) P_alg := by
    refine (integrable_const r).sub ?_
    refine Integrable.of_bound hmeas_r.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    have hle : μ (Prod.mk ω ⁻¹' S) ≤ 1 := prob_le_one
    exact (ENNReal.toReal_le_toReal (measure_ne_top μ _) ENNReal.one_ne_top).mpr hle
  have hdiff_nonneg : 0 ≤ fun ω : Ω ↦ r - μ.real (Prod.mk ω ⁻¹' S) :=
    fun ω ↦ sub_nonneg.mpr (h ω).le
  have hsupp : Function.support (fun ω : Ω ↦ r - μ.real (Prod.mk ω ⁻¹' S)) = Set.univ := by
    ext ω; simp [Function.mem_support, sub_ne_zero.mpr (h ω).ne']
  have hpos : 0 < ∫ ω, (r - μ.real (Prod.mk ω ⁻¹' S)) ∂P_alg := by
    rw [integral_pos_iff_support_of_nonneg hdiff_nonneg hdiff_int, hsupp, measure_univ]
    exact zero_lt_one
  have hint_sub : ∫ ω, (r - μ.real (Prod.mk ω ⁻¹' S)) ∂P_alg =
      r - (P_alg.prod μ).real S := by
    rw [integral_sub (integrable_const r), integral_const, probReal_univ, one_smul, hprod_eq]
    refine Integrable.of_bound hmeas_r.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact (ENNReal.toReal_le_toReal (measure_ne_top μ _) ENNReal.one_ne_top).mpr prob_le_one
  linarith

end Helpers

/-! ### 2. Lower Bound for Inverse Power Trace Estimation (`thm:inv_power_trace_estimation`) -/

section InversePowerLowerBound

/-- **Query lower bound for inverse-power trace estimation** on normalized Wishart matrices
`W ~ W_d(d, d⁻¹ I_d)`: for any `p > 1 / 2` and `C > 0`, there exists `δ₀ > 0` depending only on
`p` and `C` such that any deterministic adaptive `n`-query matrix-vector algorithm estimating
`tr(W^{-p})` within a multiplicative factor `C` with probability at least `1 - δ` (`δ < δ₀`) for
`d ≥ 2` must use strictly more than `d / 2` queries (`d / 2 < n`). -/
theorem inv_power_trace_lower_bound {p C : ℝ} (hp : 1 / 2 < p) (hC : 0 < C) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ {d n : ℕ} (_hd : 2 ≤ d) (P : AdaptiveQueryProtocol d n)
        (est : (Fin n → Fin d → ℝ) → ℝ) (_hest : Measurable est)
        {δ : ℝ} (_hδ : δ < δ₀),
        1 - δ ≤ (normalizedWishartMeasure d).real
          {W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) |
            C⁻¹ * invPowerTrace p W ≤ est (P.responses (W : Matrix (Fin d) (Fin d) ℝ)) ∧
            est (P.responses (W : Matrix (Fin d) (Fin d) ℝ)) ≤ C * invPowerTrace p W} →
        d / 2 < n := by
  have hp_pos : 0 < p := by linarith
  obtain ⟨C', hC'_pos, htr_bound⟩ :=
    wishart_inv_power_trace_bound hp (by norm_num : (0 : ℝ) < 1 / 2)
  set c : ℝ := (C ^ 2 * C') ^ (-p⁻¹)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  set x₀ : ℝ := min (c / 2) 1
  have hx₀_pos : 0 < x₀ := lt_min (by positivity) zero_lt_one
  have hx₀_le1 : x₀ ≤ 1 := min_le_right _ _
  have hx₀_lec : x₀ ≤ c / 2 := min_le_left _ _
  set ε : ℝ := (1 / 8 : ℝ) * Real.sqrt x₀
  have hε_pos : 0 < ε := mul_pos (by norm_num) (Real.sqrt_pos.mpr hx₀_pos)
  set δ₀ : ℝ := ε / (2 * (1 + ε))
  have hδ₀_pos : 0 < δ₀ := div_pos hε_pos (by linarith)
  refine ⟨δ₀, hδ₀_pos, fun {d n} hd P est hest {δ} hδ hsucc ↦ ?_⟩
  by_contra hnot
  have hn_le : n ≤ d / 2 := Nat.le_of_not_lt hnot
  have hn_lt : n < d := by omega
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
  set d' : ℕ := d - n
  have hd'1 : 1 ≤ d' := by omega
  have hd'_pos : (0 : ℝ) < d' := by exact_mod_cast hd'1
  have hd'_half : (d : ℝ) / 2 ≤ (d' : ℝ) := by
    have h2 : d ≤ 2 * d' := by omega
    have h2r : (d : ℝ) ≤ 2 * (d' : ℝ) := by exact_mod_cast h2
    linarith
  set μ := normalizedWishartMeasure d
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_normalizedWishartMeasure hd1
  obtain ⟨Q, reconstruct, hQ_orth, hrec_m, hrec_eq⟩ := P.exists_orthonormal_refinement hn_lt.le
  let est' : (Fin n → Fin d → ℝ) → ℝ := est ∘ reconstruct
  have hest' : Measurable est' := hest.comp hrec_m
  have hest'_eq : ∀ W : Mat d, est' (Q.responses W) = est (P.responses W) := fun W ↦ by
    simp only [est', Function.comp_apply, hrec_eq W]
  obtain ⟨V, Y₁, Y₂, Wt, _hV_m, _hY₁_m, _hY₂_m, hWt_m, hV_orth, hblock_ae, hprod_eq⟩ :=
    (wishartPosteriorDecomposition_iff hn_lt (d : ℝ)⁻¹ Q).mp
      (wishart_posterior_normalized hn_lt Q hQ_orth.isLinearlyIndependent)
  rw [← normalizedWishartMeasure_def] at hblock_ae hprod_eq
  set K : ℝ := C * C' * (d : ℝ) ^ (2 * p)
  set E_succ : Set (Sym d) :=
    {W | C⁻¹ * invPowerTrace p W ≤ est (P.responses (W : Mat d)) ∧
      est (P.responses (W : Mat d)) ≤ C * invPowerTrace p W}
  set E_tr : Set (Sym d) := {W | invPowerTrace p W ≤ C' * (d : ℝ) ^ (2 * p)}
  set E_K : Set (Sym d) := {W | est' (Q.responses (W : Mat d)) ≤ K}
  set E_fail : Set (Sym d) := {W | est' (Q.responses (W : Mat d)) < C⁻¹ * invPowerTrace p W}
  set E_eig : Set (Sym d) := {W | TauCeti.Probability.wishartMinEigenvalue (Wt W) < c / (d : ℝ) ^ 2}
  have hrespP_m : Measurable (fun W : Sym d ↦ P.responses (W : Mat d)) :=
    P.measurable_responses.comp measurable_subtype_coe
  have hrespQ_m : Measurable (fun W : Sym d ↦ Q.responses (W : Mat d)) :=
    Q.measurable_responses.comp measurable_subtype_coe
  have htr_m : Measurable (invPowerTrace (d := d) p) := measurable_invPowerTrace p
  have hE_succ_m : MeasurableSet E_succ :=
    (measurableSet_le (measurable_const.mul htr_m) (hest.comp hrespP_m)).inter
      (measurableSet_le (hest.comp hrespP_m) (measurable_const.mul htr_m))
  have hE_tr_m : MeasurableSet E_tr := measurableSet_le htr_m measurable_const
  -- Step 1: P(est' ≤ K) ≥ 1/2 - δ
  have hEK_ge : 1 / 2 - δ ≤ μ.real E_K := by
    have htr_half : 1 / 2 ≤ μ.real E_tr := by
      have h := htr_bound hd1
      linarith
    have hsub : E_succ ∩ E_tr ⊆ E_K := by
      intro W ⟨hW_s, hW_t⟩
      change est' (Q.responses (W : Mat d)) ≤ C * C' * (d : ℝ) ^ (2 * p)
      rw [hest'_eq (W : Mat d)]
      calc est (P.responses (W : Mat d)) ≤ C * invPowerTrace p W := hW_s.2
        _ ≤ C * (C' * (d : ℝ) ^ (2 * p)) := mul_le_mul_of_nonneg_left hW_t hC.le
        _ = C * C' * (d : ℝ) ^ (2 * p) := by ring
    have hinter : μ.real (E_succ ∩ E_tr) ≤ μ.real E_K :=
      measureReal_mono hsub
    have hinc := measureReal_inter_ge_add_sub_one μ hE_tr_m (A := E_succ)
    linarith
  -- Step 2: P(E_fail) ≤ δ
  have hfail_le : μ.real E_fail ≤ δ := by
    have hsub : E_fail ⊆ E_succᶜ := by
      intro W hWf hWs
      have h1 : C⁻¹ * invPowerTrace p W ≤ est' (Q.responses (W : Mat d)) := by
        rw [hest'_eq (W : Mat d)]; exact hWs.1
      exact not_lt_of_ge h1 hWf
    have h1 : μ.real E_fail ≤ μ.real E_succᶜ := measureReal_mono hsub
    rw [measureReal_compl_eq_one_sub μ hE_succ_m] at h1
    linarith
  -- Step 3: a.e. inclusion E_K ∩ E_eig ⊆ E_fail
  have hpow_id : (c / (d : ℝ) ^ 2) ^ (-p) = C * K := by
    have hc_pow : c ^ (-p) = C ^ 2 * C' := by
      dsimp only [c]
      rw [← Real.rpow_mul (by positivity), neg_mul_neg, inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
    have hd_pow : ((d : ℝ) ^ 2) ^ (-p) = ((d : ℝ) ^ (2 * p))⁻¹ := by
      rw [← Real.rpow_two, ← Real.rpow_mul hd_pos.le,
        show (2 : ℝ) * -p = -(2 * p) by ring, Real.rpow_neg hd_pos.le]
    rw [Real.div_rpow hc_pos.le (by positivity), hc_pow, hd_pow, div_inv_eq_mul]
    dsimp only [K]; ring
  have hinter_le_fail : μ.real (E_K ∩ E_eig) ≤ μ.real E_fail := by
    refine measureReal_mono_ae μ ?_
    filter_upwards [ae_posDef_normalizedWishartMeasure d, hblock_ae] with W hW_pd hW_bl
    intro ⟨hWK, hWeig⟩
    have hlam_pos : 0 < TauCeti.Probability.wishartMinEigenvalue W :=
      wishartMinEigenvalue_pos_of_posDef hd1 hW_pd
    have hlam_le : TauCeti.Probability.wishartMinEigenvalue W ≤
        TauCeti.Probability.wishartMinEigenvalue (Wt W) := by
      rw [← wishartMinEigenvalue_conj_orth (hV_orth (Q.responses (W : Mat d))) W, hW_bl.2]
      exact wishart_smaller_than_posterior hn_lt _ _ _ hW_bl.1.posSemidef
    have hlam_lt : TauCeti.Probability.wishartMinEigenvalue W < c / (d : ℝ) ^ 2 :=
      lt_of_le_of_lt hlam_le hWeig
    have hrpow_lt : C * K < (TauCeti.Probability.wishartMinEigenvalue W) ^ (-p) := by
      rw [← hpow_id]
      exact Real.rpow_lt_rpow_of_neg hlam_pos hlam_lt (neg_lt_zero.mpr hp_pos)
    have htr_gt : C * K < invPowerTrace p W :=
      lt_of_lt_of_le hrpow_lt (wishartMinEigenvalue_rpow_neg_le_invPowerTrace hd1 p hW_pd)
    have hK_lt : K < C⁻¹ * invPowerTrace p W := by
      have h1 := mul_lt_mul_of_pos_left htr_gt (inv_pos.mpr hC)
      rwa [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul] at h1
    exact lt_of_le_of_lt hWK hK_lt
  -- Step 4: Product factorization P(E_K ∩ E_eig) = P(E_K) * ν_rem(B)
  set ν_rem := TauCeti.Probability.nonsingularWishartMeasure (d' : ℝ) ((d : ℝ)⁻¹ • (1 : Mat d'))
  have : IsProbabilityMeasure ν_rem :=
    TauCeti.Probability.isProbabilityMeasure_nonsingularWishartMeasure
      (Matrix.PosDef.one.smul (inv_pos.mpr hd_pos)) (by linarith)
  set A : Set (Fin n → Fin d → ℝ) := {t | est' t ≤ K}
  set B : Set (Sym d') := {U | TauCeti.Probability.wishartMinEigenvalue U < c / (d : ℝ) ^ 2}
  have hA_m : MeasurableSet A := measurableSet_le hest' measurable_const
  have hB_m : MeasurableSet B :=
    measurableSet_lt (TauCeti.Probability.measurable_wishartMinEigenvalue d') measurable_const
  have hfactor : μ.real (E_K ∩ E_eig) = μ.real E_K * ν_rem.real B := by
    have hpre_inter :
        E_K ∩ E_eig = (fun W : Sym d ↦ (Q.responses (W : Mat d), Wt W)) ⁻¹' (A ×ˢ B) := rfl
    have hpre_K : E_K = (fun W : Sym d ↦ Q.responses (W : Mat d)) ⁻¹' A := rfl
    have hmeas_eq : μ (E_K ∩ E_eig) = μ E_K * ν_rem B := by
      rw [hpre_inter, ← Measure.map_apply (hrespQ_m.prodMk hWt_m) (hA_m.prod hB_m),
        hprod_eq, Measure.prod_prod, Measure.map_apply hrespQ_m hA_m, ← hpre_K]
    simp only [Measure.real, hmeas_eq, ENNReal.toReal_mul]
  -- Step 5: Lower bound ν_rem.real B ≥ ε
  have hν_ge : ε ≤ ν_rem.real B := by
    set ν₁ := TauCeti.Probability.nonsingularWishartMeasure (d' : ℝ) (1 : Mat d')
    have hν_map : ν_rem = ν₁.map (fun U : Sym d' ↦ (d : ℝ)⁻¹ • U) :=
      nonsingularWishartMeasure_smul_one _ (inv_pos.mpr hd_pos)
    have hsm_m : Measurable (fun U : Sym d' ↦ (d : ℝ)⁻¹ • U) := measurable_const_smul (d : ℝ)⁻¹
    have hpre_B : (fun U : Sym d' ↦ (d : ℝ)⁻¹ • U) ⁻¹' B =
        {U : Sym d' | TauCeti.Probability.wishartMinEigenvalue U < c / (d : ℝ)} := by
      ext U
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, B,
        wishartMinEigenvalue_smul (inv_nonneg.mpr hd_pos.le)]
      constructor <;> intro h
      · have h1 := mul_lt_mul_of_pos_left h hd_pos
        rw [← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul] at h1
        have h2 : (d : ℝ) * (c / (d : ℝ) ^ 2) = c / (d : ℝ) := by field_simp [hd_pos.ne']
        rwa [h2] at h1
      · have h1 := mul_lt_mul_of_pos_left h (inv_pos.mpr hd_pos)
        have h2 : (d : ℝ)⁻¹ * (c / (d : ℝ)) = c / (d : ℝ) ^ 2 := by field_simp [hd_pos.ne']
        rwa [h2] at h1
    have hsub : {U : Sym d' | TauCeti.Probability.wishartMinEigenvalue U < x₀ / (d' : ℝ)} ⊆
        {U : Sym d' | TauCeti.Probability.wishartMinEigenvalue U < c / (d : ℝ)} := by
      intro U hU
      have hrat : x₀ / (d' : ℝ) ≤ c / (d : ℝ) := by
        rw [div_le_div_iff₀ hd'_pos hd_pos]
        calc x₀ * (d : ℝ) ≤ (c / 2) * (d : ℝ) := mul_le_mul_of_nonneg_right hx₀_lec hd_pos.le
          _ = c * ((d : ℝ) / 2) := by ring
          _ ≤ c * (d' : ℝ) := mul_le_mul_of_nonneg_left hd'_half hc_pos.le
      exact lt_of_lt_of_le hU hrat
    have hprob_ν₁ : IsProbabilityMeasure ν₁ :=
      TauCeti.Probability.isProbabilityMeasure_nonsingularWishartMeasure Matrix.PosDef.one
        (by linarith)
    have hB_eq : ν_rem.real B =
        ν₁.real {U : Sym d' | TauCeti.Probability.wishartMinEigenvalue U < c / (d : ℝ)} := by
      rw [Measure.real, hν_map, Measure.map_apply hsm_m hB_m, hpre_B]; rfl
    rw [hB_eq]
    calc ε = (1 / 8 : ℝ) * Real.sqrt x₀ := rfl
      _ ≤ ν₁.real {U : Sym d' | TauCeti.Probability.wishartMinEigenvalue U < x₀ / (d' : ℝ)} :=
        le_measureReal_wishartMinEigenvalue_lt_nonsingularWishartMeasure hd'1 hx₀_pos hx₀_le1
      _ ≤ ν₁.real {U : Sym d' | TauCeti.Probability.wishartMinEigenvalue U < c / (d : ℝ)} :=
        measureReal_mono hsub
  -- Step 6: Combine to obtain ε (1/2 - δ) ≤ δ, contradicting δ < δ₀
  have hcomb : ε * (1 / 2 - δ) ≤ δ := by
    calc ε * (1 / 2 - δ) ≤ ε * μ.real E_K := mul_le_mul_of_nonneg_left hEK_ge hε_pos.le
      _ ≤ ν_rem.real B * μ.real E_K := mul_le_mul_of_nonneg_right hν_ge measureReal_nonneg
      _ = μ.real (E_K ∩ E_eig) := by rw [hfactor, mul_comm]
      _ ≤ μ.real E_fail := hinter_le_fail
      _ ≤ δ := hfail_le
  have hδ₀_le : δ₀ ≤ δ := by
    dsimp only [δ₀]
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * (1 + ε))]
    linarith
  linarith

/-- Scale-invariant version of `inv_power_trace_lower_bound`: holds with the same threshold `δ₀`
for any Wishart scale `σ > 0` (`W ~ W_d(d, σ I_d)`), including unit-scale `W_d(d, I_d)`. -/
theorem inv_power_trace_lower_bound_of_scale {p C : ℝ} (hp : 1 / 2 < p) (hC : 0 < C) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ {d n : ℕ} (_hd : 2 ≤ d) {σ : ℝ} (_hσ : 0 < σ) (P : AdaptiveQueryProtocol d n)
        (est : (Fin n → Fin d → ℝ) → ℝ) (_hest : Measurable est)
        {δ : ℝ} (_hδ : δ < δ₀),
        1 - δ ≤ (TauCeti.Probability.nonsingularWishartMeasure (d : ℝ)
            (σ • (1 : Matrix (Fin d) (Fin d) ℝ))).real
          {W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) |
            C⁻¹ * invPowerTrace p W ≤ est (P.responses (W : Matrix (Fin d) (Fin d) ℝ)) ∧
            est (P.responses (W : Matrix (Fin d) (Fin d) ℝ)) ≤ C * invPowerTrace p W} →
        d / 2 < n := by
  obtain ⟨δ₀, hδ₀_pos, hmain⟩ := inv_power_trace_lower_bound hp hC
  refine ⟨δ₀, hδ₀_pos, fun {d n} hd {σ} hσ P est hest {δ} hδ hsucc ↦ ?_⟩
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
  set s : ℝ := σ * (d : ℝ)
  have hs_pos : 0 < s := mul_pos hσ hd_pos
  let P_norm : AdaptiveQueryProtocol d n := scaleAdaptiveProtocol s P
  let est_norm : (Fin n → Fin d → ℝ) → ℝ := fun t ↦ s ^ p * est (fun i ↦ s • t i)
  have hest_norm : Measurable est_norm :=
    measurable_const.mul (hest.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun r ↦
      measurable_const.mul ((measurable_pi_apply r).comp (measurable_pi_apply i))))
  have hμ_eq : TauCeti.Probability.nonsingularWishartMeasure (d : ℝ) (σ • (1 : Mat d)) =
      (normalizedWishartMeasure d).map (fun W : Sym d ↦ s • W) := by
    rw [normalizedWishartMeasure_def, map_smul_nonsingularWishartMeasure _ _ hs_pos]
    congr 1
    rw [smul_smul]
    congr 1
    dsimp only [s]; field_simp [hd_pos.ne']
  set S_σ : Set (Sym d) :=
    {W | C⁻¹ * invPowerTrace p W ≤ est (P.responses (W : Mat d)) ∧
      est (P.responses (W : Mat d)) ≤ C * invPowerTrace p W}
  set S_norm : Set (Sym d) :=
    {W | C⁻¹ * invPowerTrace p W ≤ est_norm (P_norm.responses (W : Mat d)) ∧
      est_norm (P_norm.responses (W : Mat d)) ≤ C * invPowerTrace p W}
  have hS_σ_m : MeasurableSet S_σ := by
    have htr_m := measurable_invPowerTrace (d := d) p
    have hresp_m : Measurable (fun W : Sym d ↦ P.responses (W : Mat d)) :=
      P.measurable_responses.comp measurable_subtype_coe
    exact (measurableSet_le (measurable_const.mul htr_m) (hest.comp hresp_m)).inter
      (measurableSet_le (hest.comp hresp_m) (measurable_const.mul htr_m))
  have hsm_m : Measurable (fun W : Sym d ↦ s • W) := measurable_const_smul s
  have hprob : IsProbabilityMeasure (normalizedWishartMeasure d) :=
    isProbabilityMeasure_normalizedWishartMeasure hd1
  have hsucc_norm : 1 - δ ≤ (normalizedWishartMeasure d).real S_norm := by
    have hmap_eq : (TauCeti.Probability.nonsingularWishartMeasure (d : ℝ) (σ • (1 : Mat d))).real
        S_σ = (normalizedWishartMeasure d).real ((fun W : Sym d ↦ s • W) ⁻¹' S_σ) := by
      rw [Measure.real, hμ_eq, Measure.map_apply hsm_m hS_σ_m]; rfl
    rw [hmap_eq] at hsucc
    refine hsucc.trans (measureReal_mono_ae (normalizedWishartMeasure d) ?_)
    filter_upwards [ae_posDef_normalizedWishartMeasure d] with W hW hmem
    obtain ⟨hlo, hhi⟩ := hmem
    have hresp_eq : P.responses ((s • W : Sym d) : Mat d) =
        fun i ↦ s • P_norm.responses (W : Mat d) i := responses_smul' s P (W : Mat d)
    have htr_eq : invPowerTrace p (s • W) = s ^ (-p) * invPowerTrace p W :=
      invPowerTrace_smul p hs_pos hW
    have hsp_pos : 0 < s ^ p := Real.rpow_pos_of_pos hs_pos p
    have hcancel : s ^ p * s ^ (-p) = 1 := by
      rw [← Real.rpow_add hs_pos, add_neg_cancel, Real.rpow_zero]
    rw [hresp_eq, htr_eq] at hlo hhi
    constructor
    · have h1 := mul_le_mul_of_nonneg_left hlo hsp_pos.le
      calc C⁻¹ * invPowerTrace p W
          = C⁻¹ * (1 * invPowerTrace p W) := by ring
        _ = C⁻¹ * ((s ^ p * s ^ (-p)) * invPowerTrace p W) := by rw [hcancel]
        _ = s ^ p * (C⁻¹ * (s ^ (-p) * invPowerTrace p W)) := by ring
        _ ≤ est_norm (P_norm.responses (W : Mat d)) := h1
    · have h1 := mul_le_mul_of_nonneg_left hhi hsp_pos.le
      calc est_norm (P_norm.responses (W : Mat d))
          ≤ s ^ p * (C * (s ^ (-p) * invPowerTrace p W)) := h1
        _ = C * ((s ^ p * s ^ (-p)) * invPowerTrace p W) := by ring
        _ = C * invPowerTrace p W := by rw [hcancel, one_mul]
  exact hmain hd P_norm est_norm hest_norm hδ hsucc_norm

/-- Randomized adaptive query lower bound for `tr(W^{-p})` via Yao's principle / Fubini:
for any probability space `(Ω, P_alg)` of random coins, if a jointly measurable randomized adaptive
`n`-query algorithm achieves multiplicative factor `C` with probability at least `1 - δ` (`δ < δ₀`)
under `P_alg.prod (normalizedWishartMeasure d)` (`d ≥ 2`), then `d / 2 < n`. -/
theorem inv_power_trace_lower_bound_randomized {p C : ℝ} (hp : 1 / 2 < p) (hC : 0 < C) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P_alg : Measure Ω) [IsProbabilityMeasure P_alg]
        {d n : ℕ} (_hd : 2 ≤ d)
        (P : Ω → AdaptiveQueryProtocol d n)
        (est : Ω → (Fin n → Fin d → ℝ) → ℝ)
        (_hest_each : ∀ ω, Measurable (est ω))
        (_hest_joint : Measurable fun z : Ω × selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
          est z.1 ((P z.1).responses (z.2 : Matrix (Fin d) (Fin d) ℝ)))
        {δ : ℝ} (_hδ : δ < δ₀),
        1 - δ ≤ (P_alg.prod (normalizedWishartMeasure d)).real
          {z : Ω × selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) |
            C⁻¹ * invPowerTrace p z.2 ≤
              est z.1 ((P z.1).responses (z.2 : Matrix (Fin d) (Fin d) ℝ)) ∧
            est z.1 ((P z.1).responses (z.2 : Matrix (Fin d) (Fin d) ℝ)) ≤
              C * invPowerTrace p z.2} →
        d / 2 < n := by
  obtain ⟨δ₀, hδ₀_pos, hmain⟩ := inv_power_trace_lower_bound hp hC
  refine ⟨δ₀, hδ₀_pos, fun {Ω} _ P_alg _ {d n} hd P est hest_each hest_joint {δ} hδ hsucc ↦ ?_⟩
  have hprob : IsProbabilityMeasure (normalizedWishartMeasure d) :=
    isProbabilityMeasure_normalizedWishartMeasure (by omega)
  have htr_m : Measurable fun z : Ω × Sym d ↦ invPowerTrace p z.2 :=
    (measurable_invPowerTrace p).comp measurable_snd
  have hS_m : MeasurableSet
      {z : Ω × Sym d |
        C⁻¹ * invPowerTrace p z.2 ≤ est z.1 ((P z.1).responses (z.2 : Mat d)) ∧
        est z.1 ((P z.1).responses (z.2 : Mat d)) ≤ C * invPowerTrace p z.2} :=
    (measurableSet_le (measurable_const.mul htr_m) hest_joint).inter
      (measurableSet_le hest_joint (measurable_const.mul htr_m))
  obtain ⟨ω, hω⟩ := exists_det_of_prod_measureReal_ge P_alg (normalizedWishartMeasure d) hS_m hsucc
  exact hmain hd (P ω) (est ω) (hest_each ω) hδ hω

end InversePowerLowerBound

/-! ### 3. Lower Bound for Inverse Trace Estimation -/

section InverseTraceLowerBound

/-- **Query lower bound for inverse trace estimation** (Chewi et al. 2024) on normalized Wishart
matrices `W ~ W_d(d, d⁻¹ I_d)`: `p = 1` specialization for `tr(W⁻¹)`. -/
theorem inv_trace_lower_bound {C : ℝ} (hC : 0 < C) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ {d n : ℕ} (_hd : 2 ≤ d) (P : AdaptiveQueryProtocol d n)
        (est : (Fin n → Fin d → ℝ) → ℝ) (_hest : Measurable est)
        {δ : ℝ} (_hδ : δ < δ₀),
        1 - δ ≤ (normalizedWishartMeasure d).real
          {W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) |
            C⁻¹ * (W : Matrix (Fin d) (Fin d) ℝ)⁻¹.trace ≤
              est (P.responses (W : Matrix (Fin d) (Fin d) ℝ)) ∧
            est (P.responses (W : Matrix (Fin d) (Fin d) ℝ)) ≤
              C * (W : Matrix (Fin d) (Fin d) ℝ)⁻¹.trace} →
        d / 2 < n := by
  obtain ⟨δ₀, hδ₀_pos, hmain⟩ := inv_power_trace_lower_bound (p := 1) (by norm_num) hC
  refine ⟨δ₀, hδ₀_pos, fun {d n} hd P est hest {δ} hδ hsucc ↦ ?_⟩
  have hprob : IsProbabilityMeasure (normalizedWishartMeasure d) :=
    isProbabilityMeasure_normalizedWishartMeasure (by omega)
  have hsucc1 : 1 - δ ≤ (normalizedWishartMeasure d).real
      {W : Sym d | C⁻¹ * invPowerTrace 1 W ≤ est (P.responses (W : Mat d)) ∧
        est (P.responses (W : Mat d)) ≤ C * invPowerTrace 1 W} := by
    refine hsucc.trans (measureReal_mono_ae (normalizedWishartMeasure d) ?_)
    filter_upwards [ae_posDef_normalizedWishartMeasure d] with W hW hmem
    simpa [invPowerTrace_one_eq_trace_inv hW] using hmem
  exact hmain hd P est hest hδ hsucc1

/-- Scale-invariant version of `inv_trace_lower_bound`: holds for every Wishart scale `σ > 0`
(`W ~ W_d(d, σ I_d)`), including unit-scale `W_d(d, I_d)`. -/
theorem inv_trace_lower_bound_of_scale {C : ℝ} (hC : 0 < C) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ {d n : ℕ} (_hd : 2 ≤ d) {σ : ℝ} (_hσ : 0 < σ) (P : AdaptiveQueryProtocol d n)
        (est : (Fin n → Fin d → ℝ) → ℝ) (_hest : Measurable est)
        {δ : ℝ} (_hδ : δ < δ₀),
        1 - δ ≤ (TauCeti.Probability.nonsingularWishartMeasure (d : ℝ)
            (σ • (1 : Matrix (Fin d) (Fin d) ℝ))).real
          {W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) |
            C⁻¹ * (W : Matrix (Fin d) (Fin d) ℝ)⁻¹.trace ≤
              est (P.responses (W : Matrix (Fin d) (Fin d) ℝ)) ∧
            est (P.responses (W : Matrix (Fin d) (Fin d) ℝ)) ≤
              C * (W : Matrix (Fin d) (Fin d) ℝ)⁻¹.trace} →
        d / 2 < n := by
  obtain ⟨δ₀, hδ₀_pos, hmain⟩ := inv_power_trace_lower_bound_of_scale (p := 1) (by norm_num) hC
  refine ⟨δ₀, hδ₀_pos, fun {d n} hd {σ} hσ P est hest {δ} hδ hsucc ↦ ?_⟩
  have hprob : IsProbabilityMeasure
      (TauCeti.Probability.nonsingularWishartMeasure (d : ℝ) (σ • (1 : Mat d))) :=
    TauCeti.Probability.isProbabilityMeasure_nonsingularWishartMeasure
      (Matrix.PosDef.one.smul hσ) (by linarith)
  have hsucc1 : 1 - δ ≤ (TauCeti.Probability.nonsingularWishartMeasure (d : ℝ)
      (σ • (1 : Mat d))).real
      {W : Sym d | C⁻¹ * invPowerTrace 1 W ≤ est (P.responses (W : Mat d)) ∧
        est (P.responses (W : Mat d)) ≤ C * invPowerTrace 1 W} := by
    refine hsucc.trans (measureReal_mono_ae _ ?_)
    filter_upwards [TauCeti.Probability.ae_posDef_nonsingularWishartMeasure _ _] with W hW hmem
    simpa [invPowerTrace_one_eq_trace_inv hW] using hmem
  exact hmain hd hσ P est hest hδ hsucc1

/-- Randomized adaptive query lower bound for `tr(W⁻¹)` (`p = 1`). -/
theorem inv_trace_lower_bound_randomized {C : ℝ} (hC : 0 < C) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P_alg : Measure Ω) [IsProbabilityMeasure P_alg]
        {d n : ℕ} (_hd : 2 ≤ d)
        (P : Ω → AdaptiveQueryProtocol d n)
        (est : Ω → (Fin n → Fin d → ℝ) → ℝ)
        (_hest_each : ∀ ω, Measurable (est ω))
        (_hest_joint : Measurable fun z : Ω × selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
          est z.1 ((P z.1).responses (z.2 : Matrix (Fin d) (Fin d) ℝ)))
        {δ : ℝ} (_hδ : δ < δ₀),
        1 - δ ≤ (P_alg.prod (normalizedWishartMeasure d)).real
          {z : Ω × selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) |
            C⁻¹ * (z.2 : Matrix (Fin d) (Fin d) ℝ)⁻¹.trace ≤
              est z.1 ((P z.1).responses (z.2 : Matrix (Fin d) (Fin d) ℝ)) ∧
            est z.1 ((P z.1).responses (z.2 : Matrix (Fin d) (Fin d) ℝ)) ≤
              C * (z.2 : Matrix (Fin d) (Fin d) ℝ)⁻¹.trace} →
        d / 2 < n := by
  obtain ⟨δ₀, hδ₀_pos, hmain⟩ := inv_power_trace_lower_bound_randomized (p := 1) (by norm_num) hC
  refine ⟨δ₀, hδ₀_pos, fun {Ω} _ P_alg _ {d n} hd P est hest_each hest_joint {δ} hδ hsucc ↦ ?_⟩
  have hprob : IsProbabilityMeasure (normalizedWishartMeasure d) :=
    isProbabilityMeasure_normalizedWishartMeasure (by omega)
  have hae_snd : ∀ᵐ z : Ω × Sym d ∂(P_alg.prod (normalizedWishartMeasure d)),
      (z.2 : Mat d).PosDef :=
    (MeasureTheory.measurePreserving_snd
      (μ := P_alg) (ν := normalizedWishartMeasure d)).quasiMeasurePreserving.ae
      (ae_posDef_normalizedWishartMeasure d)
  have hsucc1 : 1 - δ ≤ (P_alg.prod (normalizedWishartMeasure d)).real
      {z : Ω × Sym d | C⁻¹ * invPowerTrace 1 z.2 ≤ est z.1 ((P z.1).responses (z.2 : Mat d)) ∧
        est z.1 ((P z.1).responses (z.2 : Mat d)) ≤ C * invPowerTrace 1 z.2} := by
    refine hsucc.trans (measureReal_mono_ae _ ?_)
    filter_upwards [hae_snd] with z hz hmem
    simpa [invPowerTrace_one_eq_trace_inv hz] using hmem
  exact hmain P_alg hd P est hest_each hest_joint hδ hsucc1

/-- Non-vacuity witness at `d = 2, n = 2`: querying the two standard basis vectors recovers `W`
exactly, so the hypotheses of `inv_trace_lower_bound` hold jointly for every `C ≥ 1` and `δ ≥ 0`
(and indeed `2 / 2 = 1 < 2`). -/
theorem exists_inv_trace_exact_estimator_finTwo :
    ∃ (P : AdaptiveQueryProtocol 2 2) (est : (Fin 2 → Fin 2 → ℝ) → ℝ),
      Measurable est ∧
      ∀ {C δ : ℝ}, 1 ≤ C → 0 ≤ δ →
        1 - δ ≤ (normalizedWishartMeasure 2).real
          {W : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) |
            C⁻¹ * (W : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.trace ≤
              est (P.responses (W : Matrix (Fin 2) (Fin 2) ℝ)) ∧
            est (P.responses (W : Matrix (Fin 2) (Fin 2) ℝ)) ≤
              C * (W : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.trace} := by
  let P : AdaptiveQueryProtocol 2 2 :=
    { query := fun k _ ↦ Pi.single k 1
      measurable_query := fun _ ↦ measurable_const }
  let est : (Fin 2 → Fin 2 → ℝ) → ℝ := fun t ↦ (Matrix.of fun i j : Fin 2 ↦ t j i)⁻¹.trace
  have hest : Measurable est := by
    have hmat : Measurable (fun t : Fin 2 → Fin 2 → ℝ ↦ Matrix.of fun i j : Fin 2 ↦ t j i) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
        (measurable_pi_apply i).comp (measurable_pi_apply j)
    have hinv_m : Measurable (fun M : Mat 2 ↦ M⁻¹.trace) := by
      have hdet_m : Measurable (fun M : Mat 2 ↦ M.det) := by
        have h : Continuous (fun M : Mat 2 ↦ M.det) := by
          simp_rw [Matrix.det_fin_two]; fun_prop
        exact h.measurable
      have hadj_m : Measurable (fun M : Mat 2 ↦ M.adjugate) := by
        refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
        have h : Continuous (fun M : Mat 2 ↦ M.adjugate i j) := by
          fin_cases i <;> fin_cases j <;>
            simp only [Matrix.adjugate_fin_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
              Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one] <;>
            fun_prop
        exact h.measurable
      have hM_inv : (fun M : Mat 2 ↦ M⁻¹.trace) = fun M ↦ (M.det)⁻¹ * (M.adjugate).trace := by
        funext M
        rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.trace_smul, smul_eq_mul]
      rw [hM_inv]
      refine hdet_m.inv.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
      exact (Matrix.measurable_apply (i := i) (j := i)).comp hadj_m
    exact hinv_m.comp hmat
  refine ⟨P, est, hest, fun {C δ} hC hδ ↦ ?_⟩
  have hprob : IsProbabilityMeasure (normalizedWishartMeasure 2) :=
    isProbabilityMeasure_normalizedWishartMeasure (by omega)
  have hexact : ∀ W : Mat 2, est (P.responses W) = W⁻¹.trace := fun W ↦ by
    have hmat_eq : (Matrix.of fun i j : Fin 2 ↦ P.responses W j i) = W := by
      ext i j
      rw [Matrix.of_apply, P.responses_apply]
      simp [P, Matrix.mulVec_single]
    simp only [est, hmat_eq]
  have htr_nonneg : ∀ W : Sym 2, (W : Mat 2).PosDef → 0 ≤ (W : Mat 2)⁻¹.trace := fun W hW ↦ by
    rw [← invPowerTrace_one_eq_trace_inv hW, invPowerTrace_eq_sum_eigenvaluesInc]
    exact Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (hW.posSemidef.eigenvaluesInc_nonneg _) _
  have huniv : (normalizedWishartMeasure 2).real (Set.univ : Set (Sym 2)) ≤
      (normalizedWishartMeasure 2).real
        {W : Sym 2 | C⁻¹ * (W : Mat 2)⁻¹.trace ≤ est (P.responses (W : Mat 2)) ∧
          est (P.responses (W : Mat 2)) ≤ C * (W : Mat 2)⁻¹.trace} := by
    refine measureReal_mono_ae (normalizedWishartMeasure 2) ?_
    filter_upwards [ae_posDef_normalizedWishartMeasure 2] with W hW _
    rw [hexact (W : Mat 2)]
    have hnn := htr_nonneg W hW
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
    have hinv_le : C⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC
    exact ⟨by nlinarith, by nlinarith⟩
  rw [probReal_univ] at huniv
  linarith

end InverseTraceLowerBound

end Papers.arxiv_2506_22701
