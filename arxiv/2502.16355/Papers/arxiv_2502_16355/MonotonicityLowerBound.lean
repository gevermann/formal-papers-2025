module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deeparnab Chakrabarty, Xi Chen,
   Simeon Ristic, C. Seshadhri, and Erik Waingarten, "Monotonicity Testing of High-Dimensional
   Distributions with Subcube Conditioning", arXiv:2502.16355 (v1),
   https://arxiv.org/abs/2502.16355v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16355.CountLikelihood

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Query-Complexity Lower Bounds for Monotonicity Testing (`thm:mon-lb`, `thm:intro-lb`)

This module formalizes the main monotonicity testing query-complexity lower bounds
(`\label{thm:mon-lb}` in Section 3 and `\label{thm:intro-lb}` in Section 1.1) of Deeparnab
Chakrabarty, Xi Chen, Simeon Ristic, C. Seshadhri, and Erik Waingarten, *Monotonicity Testing of
High-Dimensional Distributions with Subcube Conditioning* (`arXiv:2502.16355v1`), proved under
standard Lean axioms.

## Main declarations

- `monotonicity_tester_query_lower_bound_small_eps`: uniform-in-`ε` query lower bound
  `Ω(n / (ε^2 * (log n)^32))` for `ε ∈ (0, farFromMonotoneConst]` and `c ∈ [2 / 3, 1]`.
- `monotonicity_tester_query_lower_bound_of_margin`: general-margin lower bound for any
  `c ∈ [100 / 199 + δ, 1]` and `ε ∈ (0, 1)`.
- `monotonicity_tester_query_lower_bound`, `strict_monotonicity_tester_query_lower_bound`,
  `monotonicity_tester_query_lower_bound_point99`: standard `2 / 3` soundness, strict `> 2 / 3`
  soundness, and high-confidence `0.99` formulations.

## Source correspondence

- `lower-bound.tex`.
- `intro.tex`.

## Formalization notes

None in this module (the count-vector set discrepancy in Lemma `\label{lemma:hehe}` is documented
and resolved in `Papers.arxiv_2502_16355.CountMixtures`).
-/

public section

open Filter ProbabilityTheory Real
open scoped BigOperators Topology

namespace Papers.arxiv_2502_16355

private lemma tendsto_log_pow_fifteen_div_sqrt :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 15 / Real.sqrt (n : ℝ)) atTop (nhds 0) := by
  have hlo :=
    (isLittleO_log_rpow_rpow_atTop (15 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  refine (hlo.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n _
  simp only [Function.comp_def, Real.sqrt_eq_rpow]
  norm_cast

private lemma query_lower_bound_of_scale {n q : ℕ} (hn27 : 27 ≤ n)
    (hn_far : farFromMonotoneMinDim ≤ n) {β ε c : ℝ} (hβ_pos : 0 < β)
    (hβ_small : β * (Real.log (n : ℝ)) ^ 15 ≤ Real.sqrt (n : ℝ) / 8)
    (hc0 : 0 ≤ c) (hn_tv : 6 / (n : ℝ) ^ 3 < c * (2 - 1 / 100) - 1)
    (hfar : ∀ θ ∈ farNegIdxFinset n (momentDegreeParam n),
      ∀ hs0 : 0 ≤ β / Real.sqrt (n : ℝ), ∀ hs1 : β / Real.sqrt (n : ℝ) ≤ 1,
      ∀ hsℓ : (β / Real.sqrt (n : ℝ)) * (momentDegreeParam n : ℝ) ^ 3 ≤ 1,
        IsEpsFarFromMonotone ε (scaledBiasProdPMF hs0 hs1 hsℓ θ))
    (A : RandSubcubeAlg n q) (hA : IsMonotonicityTester A ε c) :
    (n : ℝ) / (64 * β ^ 2 * (Real.log (n : ℝ)) ^ 32) < (q : ℝ) := by
  let ℓ : ℕ := momentDegreeParam n
  let s : ℝ := β / Real.sqrt (n : ℝ)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlog : 3 < Real.log (n : ℝ) := three_lt_log_of_le hn27
  have hℓ1 : 1 ≤ ℓ := one_le_momentDegreeParam_of_le hn27
  have hℓ_le : (ℓ : ℝ) ≤ Real.log (n : ℝ) := momentDegreeParam_le_log_of_le hn27
  have hs0 : 0 ≤ s := by positivity
  have hsℓ : s * (ℓ : ℝ) ^ 3 ≤ 1 := by
    dsimp only [s]; rw [div_mul_eq_mul_div, div_le_one hsqrt_pos]
    have hcube : (ℓ : ℝ) ^ 3 ≤ (Real.log (n : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg ℓ) hℓ_le 3
    have hpow15 : (Real.log (n : ℝ)) ^ 3 ≤ (Real.log (n : ℝ)) ^ 15 :=
      pow_le_pow_right₀ (by linarith) (by omega)
    nlinarith [mul_le_mul_of_nonneg_left (hcube.trans hpow15) hβ_pos.le]
  have hs1 : s ≤ 1 := by
    have h1 : (1 : ℝ) ≤ (ℓ : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hℓ1)
    nlinarith
  by_contra hq_not
  push Not at hq_not
  have htv := tvDistPMF_sampleMix_yes_no_le (n := n) (ℓ := ℓ) (q := q) hn27 rfl hβ_pos
    hβ_small hq_not rfl hs0 hs1 hsℓ
  have hmass : 1 - (1 / 100 : ℝ) ≤ ∑ θ ∈ farNegIdxFinset n ℓ, (noIdxPriorPMF n ℓ).toProbDist θ := by
    linarith [prob_farNegIdxFinset_ge_point99 hn_far ℓ]
  have hyes_mono : ∀ θ ∈ (yesIdxPriorPMF n ℓ).support,
      IsMonotonePMF (prodPMF (scaledBiasCoordPMF hs0 hs1 hsℓ θ)) := fun θ hθ ↦ by
    rw [← scaledBiasProdPMF_def hs0 hs1 hsℓ θ]
    exact isMonotonePMF_scaledBiasProdPMF_of_mem_support_yesIdxPrior hs0 hs1 hsℓ hθ
  have hno_far : ∀ θ ∈ farNegIdxFinset n ℓ,
      IsEpsFarFromMonotone ε (prodPMF (scaledBiasCoordPMF hs0 hs1 hsℓ θ)) := fun θ hθ ↦ by
    rw [← scaledBiasProdPMF_def hs0 hs1 hsℓ θ]
    exact hfar θ hθ hs0 hs1 hsℓ
  exact not_isMonotonicityTester_of_tvDistPMF_sampleMix₂_lt
    (yesIdxPriorPMF n ℓ) (scaledBiasCoordPMF hs0 hs1 hsℓ)
    (noIdxPriorPMF n ℓ) (scaledBiasCoordPMF hs0 hs1 hsℓ)
    (S_far := farNegIdxFinset n ℓ) (ε := ε) (c := c) (δ := 1 / 100) hc0
    hyes_mono hno_far hmass (htv.trans_lt hn_tv) A hA

/-- **Uniform-in-`ε` monotonicity testing lower bound for small proximity parameters**: there exist
universal constants `C > 0` and `N₀ : ℕ` such that for all `n ≥ N₀`, all
`ε ∈ (0, farFromMonotoneConst]`, and all `c ∈ [2 / 3, 1]`, any `(ε, c)`-monotonicity tester must
make strictly more than `C * n / (ε^2 * (log n)^32)` queries. -/
theorem monotonicity_tester_query_lower_bound_small_eps :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∀ ε : ℝ, ε ∈ Set.Ioc (0 : ℝ) farFromMonotoneConst →
        ∀ q : ℕ, ∀ A : RandSubcubeAlg n q, ∀ c : ℝ, c ∈ Set.Icc (2 / 3 : ℝ) 1 →
          IsMonotonicityTester A ε c →
            C * (n : ℝ) / (ε ^ 2 * (Real.log (n : ℝ)) ^ 32) < (q : ℝ) := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp tendsto_log_pow_fifteen_div_sqrt).2 (1 / 8 : ℝ) (by norm_num))
  refine ⟨farFromMonotoneConst ^ 2 / 64, by have := farFromMonotoneConst_pos; positivity,
    max 27 (max farFromMonotoneMinDim M), fun n hn ε hε q A c hc hA ↦ ?_⟩
  have hn27 : 27 ≤ n := (le_max_left 27 _).trans hn
  have hn_far : farFromMonotoneMinDim ≤ n :=
    ((le_max_left farFromMonotoneMinDim M).trans (le_max_right 27 _)).trans hn
  have hn_M : M ≤ n := ((le_max_right farFromMonotoneMinDim M).trans (le_max_right 27 _)).trans hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let β : ℝ := ε / farFromMonotoneConst
  have hβ_pos : 0 < β := div_pos hε.1 farFromMonotoneConst_pos
  have hβ_le1 : β ≤ 1 := (div_le_one farFromMonotoneConst_pos).mpr hε.2
  have hβ_small : β * (Real.log (n : ℝ)) ^ 15 ≤ Real.sqrt (n : ℝ) / 8 := by
    have h1 : (Real.log (n : ℝ)) ^ 15 ≤ Real.sqrt (n : ℝ) / 8 := by
      have := (div_lt_iff₀ hsqrt_pos).mp (hM n hn_M); linarith
    have hpow : 0 ≤ (Real.log (n : ℝ)) ^ 15 :=
      pow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) 15
    nlinarith
  have hn_tv : 6 / (n : ℝ) ^ 3 < c * (2 - 1 / 100) - 1 := by
    have hn3 : (19683 : ℝ) ≤ (n : ℝ) ^ 3 := by
      have hn_ge : (27 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn27
      linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 27) hn_ge 3]
    have h6 : 6 / (n : ℝ) ^ 3 ≤ 6 / 19683 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn3
    linarith [hc.1]
  have hlb := query_lower_bound_of_scale hn27 hn_far hβ_pos hβ_small (by linarith [hc.1]) hn_tv
    (fun θ hθ hs0 hs1 hsℓ ↦ by
      have hsn : (β / Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) ≤ 1 := by
        rwa [div_mul_cancel₀ _ hsqrt_pos.ne']
      have hfar := isEpsFarFromMonotone_scaledBiasProdPMF_of_mem_farNegIdxFinset
        hn_far hs0 hs1 hsℓ hsn hθ
      have hε_eq :
          farFromMonotoneConst * ((β / Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ)) = ε := by
        rw [div_mul_cancel₀ _ hsqrt_pos.ne']; dsimp only [β]
        exact mul_div_cancel₀ ε farFromMonotoneConst_pos.ne'
      rwa [hε_eq] at hfar) A hA
  refine hlb.trans_eq' ?_
  dsimp only [β]
  have hfc : farFromMonotoneConst ≠ 0 := farFromMonotoneConst_pos.ne'
  have hε_ne : ε ≠ 0 := hε.1.ne'
  field_simp [hfc, hε_ne]

/-- **General-margin monotonicity testing lower bound**: for every margin
`δ > 0` above `100 / 199` and every `ε ∈ (0, 1)`, there exist `C > 0` and `N₀ : ℕ` such that for
all `n ≥ N₀` and all `c ∈ [100 / 199 + δ, 1]`, any `(ε, c)`-monotonicity tester must make
strictly more than `C * n / (ε^2 * (log n)^32)` queries. -/
theorem monotonicity_tester_query_lower_bound_of_margin {δ : ℝ} (hδ : 0 < δ) :
    ∀ ε : ℝ, ε ∈ Set.Ioo (0 : ℝ) 1 →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        ∀ q : ℕ, ∀ A : RandSubcubeAlg n q, ∀ c : ℝ,
          100 / 199 + δ ≤ c → c ≤ 1 → IsMonotonicityTester A ε c →
            C * (n : ℝ) / (ε ^ 2 * (Real.log (n : ℝ)) ^ 32) < (q : ℝ) := by
  intro ε hε
  obtain ⟨Mδ, hMδ⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).2
      (min 1 (δ / 4)) (lt_min one_pos (by positivity)))
  let β : ℝ := if ε ≤ farFromMonotoneConst then ε / farFromMonotoneConst
    else Real.sqrt (fkgFarFromMonotoneConst / (1 - ε))
  have h1mε : 0 < 1 - ε := sub_pos.mpr hε.2
  have hβ_pos : 0 < β := by
    dsimp only [β]; split_ifs
    · exact div_pos hε.1 farFromMonotoneConst_pos
    · exact Real.sqrt_pos.mpr (div_pos fkgFarFromMonotoneConst_pos h1mε)
  have hlim : Tendsto (fun n : ℕ ↦ β * ((Real.log (n : ℝ)) ^ 15 / Real.sqrt (n : ℝ)))
      atTop (nhds 0) := by simpa using tendsto_log_pow_fifteen_div_sqrt.const_mul β
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp hlim).2 (1 / 8 : ℝ) (by norm_num))
  let C : ℝ := ε ^ 2 / (64 * β ^ 2)
  have hC_pos : 0 < C := by have := hε.1; positivity
  refine ⟨C, hC_pos, max 27 (max farFromMonotoneMinDim (max M Mδ)), fun n hn q A c hc _ hA ↦ ?_⟩
  have hn27 : 27 ≤ n := (le_max_left 27 _).trans hn
  have hn_far : farFromMonotoneMinDim ≤ n :=
    ((le_max_left farFromMonotoneMinDim _).trans (le_max_right 27 _)).trans hn
  have hn_M : M ≤ n :=
    ((le_max_left M Mδ).trans ((le_max_right farFromMonotoneMinDim _).trans
      (le_max_right 27 _))).trans hn
  have hn_Mδ : Mδ ≤ n :=
    ((le_max_right M Mδ).trans ((le_max_right farFromMonotoneMinDim _).trans
      (le_max_right 27 _))).trans hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hβ_small : β * (Real.log (n : ℝ)) ^ 15 ≤ Real.sqrt (n : ℝ) / 8 := by
    have h2 : β * (Real.log (n : ℝ)) ^ 15 / Real.sqrt (n : ℝ) < 1 / 8 := by
      simpa [mul_div_assoc] using hM n hn_M
    have := (div_lt_iff₀ hsqrt_pos).mp h2; linarith
  have hn_tv : 6 / (n : ℝ) ^ 3 < c * (2 - 1 / 100) - 1 := by
    have hinv : (n : ℝ)⁻¹ < δ / 4 := by
      have := hMδ n hn_Mδ
      exact (show ((n : ℝ))⁻¹ < min 1 (δ / 4) from by simpa using this).trans_le
        (min_le_right _ _)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have h6n : 6 / (n : ℝ) ^ 3 ≤ 6 * (n : ℝ)⁻¹ := by
      rw [div_eq_mul_inv, show (n : ℝ) ^ 3 = (n : ℝ) * (n : ℝ) ^ 2 by ring, mul_inv]
      have : ((n : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hn1)
      nlinarith [inv_nonneg.mpr hn_pos.le]
    nlinarith
  have hlb := query_lower_bound_of_scale hn27 hn_far hβ_pos hβ_small (by linarith) hn_tv
    (fun θ hθ hs0 hs1 hsℓ ↦ by
      by_cases hsmall : ε ≤ farFromMonotoneConst
      · have hβ_eq : β = ε / farFromMonotoneConst := by dsimp only [β]; split_ifs; rfl
        have hsn : (β / Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) ≤ 1 := by
          rw [div_mul_cancel₀ _ hsqrt_pos.ne', hβ_eq]
          exact (div_le_one farFromMonotoneConst_pos).mpr hsmall
        have hfar := isEpsFarFromMonotone_scaledBiasProdPMF_of_mem_farNegIdxFinset
          hn_far hs0 hs1 hsℓ hsn hθ
        have hε_eq :
            farFromMonotoneConst * ((β / Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ)) = ε := by
          rw [div_mul_cancel₀ _ hsqrt_pos.ne', hβ_eq]
          exact mul_div_cancel₀ ε farFromMonotoneConst_pos.ne'
        rwa [hε_eq] at hfar
      · have hβ_eq : β = Real.sqrt (fkgFarFromMonotoneConst / (1 - ε)) := by
          dsimp only [β]; split_ifs; rfl
        rw [isEpsFarFromMonotone_iff_le_distToMonotonePMF]
        have hsn_eq : (β / Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) = β :=
          div_mul_cancel₀ _ hsqrt_pos.ne'
        have hsn_pos : 0 < (β / Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) := by
          rw [hsn_eq]; exact hβ_pos
        have hfkg := one_sub_div_sq_le_distToMonotonePMF_scaledBiasProdPMF
          (one_le_farFromMonotoneMinDim.trans hn_far) hs0 hs1 hsℓ hsn_pos
          (mem_farNegIdxFinset_iff.mp hθ)
        have hβ_sq : β ^ 2 = fkgFarFromMonotoneConst / (1 - ε) := by
          rw [hβ_eq, Real.sq_sqrt (div_nonneg fkgFarFromMonotoneConst_pos.le h1mε.le)]
        have hε_eq : 1 - fkgFarFromMonotoneConst /
            ((β / Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ)) ^ 2 = ε := by
          rw [hsn_eq, hβ_sq, div_div_cancel₀ fkgFarFromMonotoneConst_pos.ne']; ring
        rwa [hε_eq] at hfkg) A hA
  refine hlb.trans_eq' ?_
  dsimp only [C]
  have hβ_ne : β ≠ 0 := hβ_pos.ne'
  have hε_ne : ε ≠ 0 := hε.1.ne'
  field_simp [hβ_ne, hε_ne]

/-- **Theorem `\label{thm:mon-lb}` & Theorem `\label{thm:intro-lb}` (standard `2 / 3` soundness)**:
for any `ε ∈ (0, 1)`, any `(ε, 2 / 3)`-monotonicity tester over `Fin n → Bool` using subcube
conditioning must make `Ω(n / (ε^2 * (log n)^32))` queries. -/
theorem monotonicity_tester_query_lower_bound :
    ∀ ε : ℝ, ε ∈ Set.Ioo (0 : ℝ) 1 →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        ∀ q : ℕ, ∀ A : RandSubcubeAlg n q,
          IsMonotonicityTester A ε (2 / 3) →
            C * (n : ℝ) / (ε ^ 2 * (Real.log (n : ℝ)) ^ 32) < (q : ℝ) := by
  intro ε hε
  obtain ⟨C, hC, N₀, hN₀⟩ :=
    monotonicity_tester_query_lower_bound_of_margin (δ := 1 / 10) (by norm_num) ε hε
  exact ⟨C, hC, N₀, fun n hn q A hA ↦ hN₀ n hn q A (2 / 3) (by norm_num) (by norm_num) hA⟩

/-- Strict `> 2 / 3` formulation of Theorem `\label{thm:intro-lb}` (`intro.tex:28-29, 56-58`). -/
theorem strict_monotonicity_tester_query_lower_bound :
    ∀ ε : ℝ, ε ∈ Set.Ioo (0 : ℝ) 1 →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        ∀ q : ℕ, ∀ A : RandSubcubeAlg n q,
          IsStrictMonotonicityTester A ε (2 / 3) →
            C * (n : ℝ) / (ε ^ 2 * (Real.log (n : ℝ)) ^ 32) < (q : ℝ) := by
  intro ε hε
  obtain ⟨C, hC, N₀, hN₀⟩ := monotonicity_tester_query_lower_bound ε hε
  exact ⟨C, hC, N₀, fun n hn q A hA ↦ hN₀ n hn q A hA.isMonotonicityTester⟩

/-- High-confidence (`0.99`) formulation of Theorem `\label{thm:mon-lb}`. -/
theorem monotonicity_tester_query_lower_bound_point99 :
    ∀ ε : ℝ, ε ∈ Set.Ioo (0 : ℝ) 1 →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        ∀ q : ℕ, ∀ A : RandSubcubeAlg n q,
          IsMonotonicityTester A ε 0.99 →
            C * (n : ℝ) / (ε ^ 2 * (Real.log (n : ℝ)) ^ 32) < (q : ℝ) := by
  intro ε hε
  obtain ⟨C, hC, N₀, hN₀⟩ :=
    monotonicity_tester_query_lower_bound_of_margin (δ := 1 / 10) (by norm_num) ε hε
  exact ⟨C, hC, N₀, fun n hn q A hA ↦ hN₀ n hn q A 0.99 (by norm_num) (by norm_num) hA⟩

end Papers.arxiv_2502_16355
