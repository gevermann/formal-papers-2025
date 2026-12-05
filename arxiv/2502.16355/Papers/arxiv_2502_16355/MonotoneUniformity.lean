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

public import Papers.arxiv_2502_16355.SparseUniformityDistance
public import Papers.arxiv_2502_16355.GaussianSignReduction

/-!
# Query Complexity Lower Bound for Testing Uniformity of Monotone Distributions

This module formalizes the query-complexity lower bound for testing uniformity of monotone
distributions over `Fin n → Bool` using subcube conditioning queries, for Chakrabarty, Chen,
Ristic, Seshadhri, and Waingarten (*Monotonicity Testing of High-Dimensional Distributions with
Subcube Conditioning*, `arXiv:2502.16355v1`), proved under standard Lean axioms.

The sparse monotone prior and hypercube distance bounds live in
`Papers.arxiv_2502_16355.SparseUniformityDistance`, and the Gaussian sign pushforward and
Gaussian-to-subcube bridge live in
`Papers.arxiv_2502_16355.GaussianSignReduction`.

## Main declarations

- `Papers.arxiv_2502_16355.smallEpsConst`,
  `Papers.arxiv_2502_16355.uniformityLowerBoundConst`,
  `Papers.arxiv_2502_16355.uniformityLowerBoundConstOfEps`: explicit lower-bound constants in
  the small-`ε` and general `ε ∈ (0, 1)` regimes.
- `Papers.arxiv_2502_16355.uniformity_testing_lower_bound_small_eps_of_margin`,
  `Papers.arxiv_2502_16355.uniformity_testing_lower_bound_small_eps_two_thirds`,
  `Papers.arxiv_2502_16355.uniformity_testing_lower_bound_small_eps`: uniform-in-`ε`
  $\Omega(\sqrt{n} / (\varepsilon^2 \log^4 n))$ query lower bounds for `ε ∈ (0, smallEpsConst]`.
- `Papers.arxiv_2502_16355.uniformity_testing_lower_bound_of_margin`,
  `Papers.arxiv_2502_16355.uniformity_testing_lower_bound_two_thirds`,
  `Papers.arxiv_2502_16355.uniformity_testing_lower_bound`:
  $\Omega(\sqrt{n} / (\varepsilon^2 \log^4 n))$ subcube query lower bounds for every
  `ε ∈ (0, 1)`.
- `Papers.arxiv_2502_16355.tvDistPMF_uniformCubePMF_le_one_sub_inv_two_pow`,
  `Papers.arxiv_2502_16355.not_isEpsFarFromUniform_of_one_le`,
  `Papers.arxiv_2502_16355.constAcceptAlg`,
  `Papers.arxiv_2502_16355.isMonotoneUniformityTester_constAcceptAlg_of_one_le`,
  `Papers.arxiv_2502_16355.isMonotoneUniformityTester_constAcceptAlg_of_le_one`: discrepancy
  witness for `ε ≥ 1`.
- `Papers.arxiv_2502_16355.exists_isMonotonePMF_and_isEpsFarFromUniform`,
  `Papers.arxiv_2502_16355.exists_isMonotoneUniformityTester`: intended-domain non-vacuity
  witnesses for the monotone far-from-uniform promise and `IsMonotoneUniformityTester`.

## Source correspondence

- `intro.tex`, `uniformity-of-mon.tex` (Theorem `Uniformity Testing of
  Monotone Distributions -- Lower Bound`, combining `\label{lem:distancelemma}` and
  `\label{lem:mainlemma1}`).

## Formalization notes

- `uniformity-of-mon.tex` (theorem statement of Uniformity Testing of Monotone Distributions --
  Lower Bound): the statement quantifies over all $\varepsilon > 0$, whereas for
  $\varepsilon \ge 1$ every `p : PMF (Fin n → Bool)` satisfies
  `tvDistPMF p (uniformCubePMF n) ≤ 1 - 1 / 2^n < 1 ≤ ε`, so the `0`-query constant-accept
  tester `constAcceptAlg n` satisfies `IsMonotoneUniformityTester (constAcceptAlg n) ε 1`.
-/

public section

open Filter ProbabilityTheory Real

namespace Papers.arxiv_2502_16355

/-! ### 1. Query Complexity Lower Bounds for Monotone Uniformity Testing -/

/-- Small-`ε` threshold `gaussAntiConcConst / 144` for the uniform-constant uniformity lower
bound. -/
noncomputable def smallEpsConst : ℝ := gaussAntiConcConst / 144

/-- Definitional expansion of `smallEpsConst`. -/
lemma smallEpsConst_def : smallEpsConst = gaussAntiConcConst / 144 := by rfl

/-- `smallEpsConst` is strictly positive. -/
theorem smallEpsConst_pos : 0 < smallEpsConst := by
  rw [smallEpsConst_def]; have := gaussAntiConcConst_pos; positivity

/-- Universal constant `gaussAntiConcConst^2 / (256 * 72^2)` in the small-`ε` uniformity lower
bound. -/
noncomputable def uniformityLowerBoundConst : ℝ := gaussAntiConcConst ^ 2 / (256 * 72 ^ 2)

/-- Definitional expansion of `uniformityLowerBoundConst`. -/
lemma uniformityLowerBoundConst_def :
    uniformityLowerBoundConst = gaussAntiConcConst ^ 2 / (256 * 72 ^ 2) := by rfl

/-- `uniformityLowerBoundConst` is strictly positive. -/
theorem uniformityLowerBoundConst_pos : 0 < uniformityLowerBoundConst := by
  rw [uniformityLowerBoundConst_def]; have := gaussAntiConcConst_pos; positivity

/-- Explicit `ε`-dependent constant in the monotone uniformity testing query lower bound for
all `ε ∈ (0, 1)`. -/
noncomputable def uniformityLowerBoundConstOfEps (ε : ℝ) : ℝ :=
  if ε ≤ smallEpsConst then uniformityLowerBoundConst
  else gaussAntiConcConst ^ 2 * ε ^ 2 * (1 - ε) / 4096

/-- Definitional expansion of `uniformityLowerBoundConstOfEps`. -/
lemma uniformityLowerBoundConstOfEps_def (ε : ℝ) :
    uniformityLowerBoundConstOfEps ε =
      if ε ≤ smallEpsConst then uniformityLowerBoundConst
      else gaussAntiConcConst ^ 2 * ε ^ 2 * (1 - ε) / 4096 := by rfl

/-- For every `ε ∈ (0, 1)`, `uniformityLowerBoundConstOfEps ε` is strictly positive. -/
theorem uniformityLowerBoundConstOfEps_pos {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    0 < uniformityLowerBoundConstOfEps ε := by
  rw [uniformityLowerBoundConstOfEps_def]; split_ifs
  · exact uniformityLowerBoundConst_pos
  · have hc := gaussAntiConcConst_pos; have h0 := hε.1; have h1 : 0 < 1 - ε := sub_pos.mpr hε.2
    positivity

private lemma isEpsFarFromUniform_signShiftedProdPMF_small_eps {n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hε_sm : ε ≤ smallEpsConst) {ξ : Fin n → Bool}
    (hξ : ξ ∈ farSparseIdxFinset n) :
    IsEpsFarFromUniform ε (signShiftedProdPMF ((72 / gaussAntiConcConst) * ε) ξ) := by
  have hc_pos : 0 < gaussAntiConcConst := gaussAntiConcConst_pos
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt4_ge_one : (1 : ℝ) ≤ Real.sqrt (Real.sqrt n) :=
    Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (by exact_mod_cast hn))
  have hsqrt4_pos : 0 < Real.sqrt (Real.sqrt n) := by positivity
  let ε' := (72 / gaussAntiConcConst) * ε
  let t := ε' / Real.sqrt (Real.sqrt n)
  have ht0 : 0 ≤ t := by positivity
  have hε'_le : ε' ≤ 1 / 2 := by
    rw [smallEpsConst_def] at hε_sm
    have hmul := mul_le_mul_of_nonneg_left hε_sm (by positivity : 0 ≤ 72 / gaussAntiConcConst)
    exact hmul.trans_eq (by field_simp [hc_pos.ne']; norm_num)
  have ht_half : t ≤ 1 / 2 := (div_le_self (by positivity) hsqrt4_ge_one).trans hε'_le
  let β := signBias t
  have hβ0 : 0 ≤ β := signBias_nonneg ht0
  have hβ1 : β ≤ 1 := (signBias_le_self ht0).trans (ht_half.trans (by norm_num))
  have hβ_ge : 72 * ε / Real.sqrt (Real.sqrt n) ≤ β := by
    refine le_trans (le_of_eq ?_) (gaussAntiConcConst_mul_le_signBias ht0 ht_half)
    dsimp [t, ε']; field_simp [hc_pos.ne']
  have hβn : β * Real.sqrt (Real.sqrt n) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right (signBias_le_self ht0) hsqrt4_pos.le
    rw [show t * Real.sqrt (Real.sqrt n) = ε' from div_mul_cancel₀ ε' hsqrt4_pos.ne'] at hmul
    linarith
  have hmean (i : Fin n) : signBias (sparseMeanVec ε' ξ i) =
      if i ∈ BooleanFunction.boolSupport ξ then β else 0 := by
    by_cases hi : i ∈ BooleanFunction.boolSupport ξ
    · rw [ite_eq_left hi, sparseMeanVec_apply,
        ite_eq_left (BooleanFunction.mem_boolSupport_iff.mp hi)]
    · rw [ite_eq_right hi, sparseMeanVec_apply,
        ite_eq_right fun h ↦ hi (BooleanFunction.mem_boolSupport_iff.mpr h), signBias_zero]
  rw [isEpsFarFromUniform_iff, signShiftedProdPMF_eq_rademacherProdPMF]
  have hbound := seventy_two_inv_mul_le_tvDistPMF_of_const_on_finset hn
    (BooleanFunction.boolSupport ξ) (mem_farSparseIdxFinset_iff.mp hξ) hβ0 hβ1 hβn
    (fun _ ↦ signBias_mem_Icc _) hmean
  have h72 : ε ≤ (1 / 72 : ℝ) * (β * Real.sqrt (Real.sqrt n)) := by
    have hmul := mul_le_mul_of_nonneg_right hβ_ge hsqrt4_pos.le
    rw [div_mul_cancel₀ (72 * ε) hsqrt4_pos.ne'] at hmul; linarith
  exact h72.trans hbound

private lemma exists_scaled_eps_for_Ioo {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (ε' : ℝ) (N₁ : ℕ), 0 < ε' ∧ 1 ≤ N₁ ∧
      1 / (256 * ε' ^ 2) = uniformityLowerBoundConstOfEps ε / ε ^ 2 ∧
      ∀ {n : ℕ}, N₁ ≤ n → ∀ {ξ : Fin n → Bool}, ξ ∈ farSparseIdxFinset n →
        IsEpsFarFromUniform ε (signShiftedProdPMF ε' ξ) := by
  have hc_pos : 0 < gaussAntiConcConst := gaussAntiConcConst_pos
  have hε0 : 0 < ε := hε.1
  by_cases hsm : ε ≤ smallEpsConst
  · refine ⟨(72 / gaussAntiConcConst) * ε, 1, by positivity, le_rfl, ?_, ?_⟩
    · rw [uniformityLowerBoundConstOfEps_def, ite_eq_left hsm, uniformityLowerBoundConst_def]
      field_simp [hc_pos.ne', hε0.ne']
    · intro _ hn _ hξ
      exact isEpsFarFromUniform_signShiftedProdPMF_small_eps hn hε0 hsm hξ
  · have h1m_pos : 0 < 1 - ε := sub_pos.mpr hε.2
    let ε' := 4 / (gaussAntiConcConst * Real.sqrt (1 - ε))
    let N₁ := max 1 (Nat.ceil ((2 * ε') ^ 4))
    refine ⟨ε', N₁, by positivity, le_max_left 1 _, ?_, ?_⟩
    · rw [uniformityLowerBoundConstOfEps_def, ite_eq_right hsm]
      have hsq : Real.sqrt (1 - ε) ^ 2 = 1 - ε := Real.sq_sqrt h1m_pos.le
      dsimp [ε']
      field_simp [hc_pos.ne', hε0.ne', h1m_pos.ne', (Real.sqrt_pos.mpr h1m_pos).ne']
      nlinarith [hsq]
    · intro n hn ξ hξ
      have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
      have hsqrt4_pos : 0 < Real.sqrt (Real.sqrt n) := Real.sqrt_pos.mpr hsqrt_pos
      have hceil : (2 * ε') ^ 4 ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hn)
      have hpow2 : (2 * ε') ^ 2 ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by
        have heq : ((2 * ε') ^ 2) ^ 2 = (2 * ε') ^ 4 := by ring
        linarith)
      have hpow1 : 2 * ε' ≤ Real.sqrt (Real.sqrt n) := Real.le_sqrt_of_sq_le hpow2
      let t := ε' / Real.sqrt (Real.sqrt n)
      have ht0 : 0 ≤ t := by positivity
      have ht_half : t ≤ 1 / 2 := by rw [div_le_div_iff₀ hsqrt4_pos (by norm_num)]; linarith
      let β := signBias t
      have hβ_ge : 4 / (Real.sqrt (1 - ε) * Real.sqrt (Real.sqrt n)) ≤ β := by
        refine le_trans (le_of_eq ?_) (gaussAntiConcConst_mul_le_signBias ht0 ht_half)
        dsimp [t, ε']; field_simp [hc_pos.ne', (Real.sqrt_pos.mpr h1m_pos).ne', hsqrt4_pos.ne']
      have hβ_pos : 0 < β := lt_of_lt_of_le (by positivity) hβ_ge
      have hβ2_ge : 16 / (1 - ε) ≤ β ^ 2 * Real.sqrt n := by
        have hsq := pow_le_pow_left₀ (by positivity) hβ_ge 2
        have hmul := mul_le_mul_of_nonneg_right hsq hsqrt_pos.le
        have hdiv_eq : (4 / (Real.sqrt (1 - ε) * Real.sqrt (Real.sqrt n))) ^ 2 * Real.sqrt n =
            16 / (1 - ε) := by
          rw [div_pow, mul_pow, Real.sq_sqrt h1m_pos.le, Real.sq_sqrt hsqrt_pos.le]
          field_simp [h1m_pos.ne', hsqrt_pos.ne']; ring
        linarith
      rw [isEpsFarFromUniform_iff, signShiftedProdPMF_eq_rademacherProdPMF]
      have hcheb := one_sub_sixteen_div_le_tvDistPMF_of_ge_on_finset hn1
        (BooleanFunction.boolSupport ξ) (mem_farSparseIdxFinset_iff.mp hξ) hβ_pos
        (μ := fun j ↦ signBias (sparseMeanVec ε' ξ j))
        (fun _ ↦ signBias_mem_Icc _) fun i hi ↦ by
          rw [sparseMeanVec_apply, ite_eq_left (BooleanFunction.mem_boolSupport_iff.mp hi)]
      have h16_le : 16 / (β ^ 2 * Real.sqrt n) ≤ 1 - ε := by
        rw [div_le_iff₀ (by positivity)]; have h16 := (div_le_iff₀ h1m_pos).mp hβ2_ge; linarith
      linarith

private lemma not_tester_of_scaled_eps {η ε ε' c : ℝ} {n q N₁ M : ℕ} (hη : 0 < η)
    (hε'_pos : 0 < ε') (hc0 : 0 ≤ c) (hηc : 1 / 2 + η ≤ c)
    (hM : ∀ k ≥ M, gaussianErrorBound k < min (1 / 2 : ℝ) η)
    (hN₀ : max 3 (max N₁ (max M (Nat.ceil ((4 / min (1 / 2 : ℝ) η) ^ 2)))) ≤ n)
    (hfar : ∀ {k : ℕ}, N₁ ≤ k → ∀ {ξ : Fin k → Bool}, ξ ∈ farSparseIdxFinset k →
      IsEpsFarFromUniform ε (signShiftedProdPMF ε' ξ))
    (hq : (q : ℝ) ≤ Real.sqrt n / (256 * ε' ^ 2 * (Real.log n) ^ 4))
    (A : RandSubcubeAlg n q) : ¬ IsMonotoneUniformityTester A ε c := by
  let δ := min (1 / 2 : ℝ) η
  have hδ : 0 < δ := lt_min (by norm_num) hη
  have hn3 : 3 ≤ n := (le_max_left 3 _).trans hN₀
  have hn1 : 1 ≤ n := by omega
  have hN₁_le : N₁ ≤ n := (le_max_left N₁ _).trans ((le_max_right 3 _).trans hN₀)
  have hM_le : M ≤ n := (le_max_left M _).trans
    ((le_max_right N₁ _).trans ((le_max_right 3 _).trans hN₀))
  have hNp_le : Nat.ceil ((4 / δ) ^ 2) ≤ n := (le_max_right M _).trans
    ((le_max_right N₁ _).trans ((le_max_right 3 _).trans hN₀))
  have hprob_ge : 1 - δ ≤
      ∑ ξ ∈ farSparseIdxFinset n, (sparseCoordPriorPMF n hn1).toProbDist ξ := by
    have h4 : 4 / δ ≤ Real.sqrt n :=
      Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans (by exact_mod_cast hNp_le))
    have hdiv : 4 / Real.sqrt n ≤ δ := by
      rw [div_le_iff₀ (by positivity)]; have h4' := (div_le_iff₀ hδ).mp h4; linarith
    linarith [one_sub_four_div_sqrt_le_sum_farSparseIdxFinset n hn1]
  have hmargin : δ ≤ c * (2 - δ) - 1 := by
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_η : δ ≤ η := min_le_right _ _
    nlinarith
  have htv_lt : tvDistPMF (prodPMF (fun _ : Fin q ↦ uniformCubePMF n))
      (sampleMix (signShiftedCoordPMF ε') q (sparseCoordPriorPMF n hn1)) <
      c * (2 - δ) - 1 :=
    (tvDistPMF_sampleMix_signShifted_le_gaussianErrorBound hn1 hn3 hε'_pos hq).trans_lt
      ((hM n hM_le).trans_le hmargin)
  exact not_isMonotoneUniformityTester_of_tvDistPMF_sampleMix_lt
    (sparseCoordPriorPMF n hn1) (signShiftedCoordPMF ε') (S_far := farSparseIdxFinset n)
    hc0 (fun ξ _ ↦ by
      rw [← signShiftedProdPMF_def]; exact isMonotonePMF_signShiftedProdPMF hε'_pos.le ξ)
    (fun ξ hξ ↦ by rw [← signShiftedProdPMF_def]; exact hfar hN₁_le hξ) hprob_ge htv_lt A

/-- General-margin uniform-in-`ε` query lower bound for monotone uniformity testing in the
small-`ε` regime `ε ∈ (0, smallEpsConst]`. -/
theorem uniformity_testing_lower_bound_small_eps_of_margin {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ (n q : ℕ) (A : RandSubcubeAlg n q), N₀ ≤ n →
        ∀ {ε : ℝ}, ε ∈ Set.Ioc (0 : ℝ) smallEpsConst →
          ∀ {c : ℝ}, c ∈ Set.Ioc (1 / 2 : ℝ) 1 → 1 / 2 + η ≤ c →
            IsMonotoneUniformityTester A ε c →
              uniformityLowerBoundConst * Real.sqrt n / (ε ^ 2 * (Real.log n) ^ 4) < (q : ℝ) := by
  let δ := min (1 / 2 : ℝ) η
  have hδ : 0 < δ := lt_min (by norm_num) hη
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp tendsto_gaussianErrorBound_zero).2 δ hδ)
  refine ⟨max 3 (max 1 (max M (Nat.ceil ((4 / δ) ^ 2)))), le_max_left 3 _,
    fun n q A hN₀ ε hε c hc hηc htest ↦ ?_⟩
  have hc_pos : 0 < gaussAntiConcConst := gaussAntiConcConst_pos
  have hε0 : 0 < ε := hε.1
  let ε' := (72 / gaussAntiConcConst) * ε
  by_contra hq_not; push Not at hq_not
  have hq : (q : ℝ) ≤ Real.sqrt n / (256 * ε' ^ 2 * (Real.log n) ^ 4) := by
    have hconst : uniformityLowerBoundConst * Real.sqrt n / (ε ^ 2 * (Real.log n) ^ 4) =
        Real.sqrt n / (256 * ε' ^ 2 * (Real.log n) ^ 4) := by
      rw [uniformityLowerBoundConst_def]; dsimp [ε']; field_simp [hc_pos.ne', hε0.ne']
    rwa [← hconst]
  exact not_tester_of_scaled_eps hη (by positivity) (by linarith [hc.1]) hηc hM hN₀
    (fun {_} hk {_} hξ ↦ isEpsFarFromUniform_signShiftedProdPMF_small_eps hk hε0 hε.2 hξ)
    hq A htest

/-- Uniform-in-`ε` query lower bound for monotone uniformity testing at soundness `2 / 3` in the
small-`ε` regime `ε ∈ (0, smallEpsConst]`. -/
theorem uniformity_testing_lower_bound_small_eps_two_thirds :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ (n q : ℕ) (A : RandSubcubeAlg n q), N₀ ≤ n →
        ∀ {ε : ℝ}, ε ∈ Set.Ioc (0 : ℝ) smallEpsConst →
          IsMonotoneUniformityTester A ε (2 / 3) →
            uniformityLowerBoundConst * Real.sqrt n / (ε ^ 2 * (Real.log n) ^ 4) < (q : ℝ) := by
  obtain ⟨N₀, hN₀3, hN₀⟩ :=
    uniformity_testing_lower_bound_small_eps_of_margin (η := 1 / 6) (by norm_num)
  exact ⟨N₀, hN₀3, fun n q A hn ε hε htest ↦
    hN₀ n q A hn hε (c := 2 / 3) ⟨by norm_num, by norm_num⟩ (by norm_num) htest⟩

/-- Uniform-in-`ε` query lower bound for monotone uniformity testing at soundness `0.99` in the
small-`ε` regime `ε ∈ (0, smallEpsConst]`. -/
theorem uniformity_testing_lower_bound_small_eps :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ (n q : ℕ) (A : RandSubcubeAlg n q), N₀ ≤ n →
        ∀ {ε : ℝ}, ε ∈ Set.Ioc (0 : ℝ) smallEpsConst →
          IsMonotoneUniformityTester A ε 0.99 →
            uniformityLowerBoundConst * Real.sqrt n / (ε ^ 2 * (Real.log n) ^ 4) < (q : ℝ) := by
  obtain ⟨N₀, hN₀3, hN₀⟩ :=
    uniformity_testing_lower_bound_small_eps_of_margin (η := 49 / 100) (by norm_num)
  exact ⟨N₀, hN₀3, fun n q A hn ε hε htest ↦
    hN₀ n q A hn hε (c := 0.99) ⟨by norm_num, by norm_num⟩ (by norm_num) htest⟩

/-- General-margin query lower bound for monotone uniformity testing for every `ε ∈ (0, 1)`. -/
theorem uniformity_testing_lower_bound_of_margin {η : ℝ} (hη : 0 < η) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ (n q : ℕ) (A : RandSubcubeAlg n q), N₀ ≤ n →
        ∀ {c : ℝ}, c ∈ Set.Ioc (1 / 2 : ℝ) 1 → 1 / 2 + η ≤ c →
          IsMonotoneUniformityTester A ε c →
            uniformityLowerBoundConstOfEps ε * Real.sqrt n / (ε ^ 2 * (Real.log n) ^ 4) <
              (q : ℝ) := by
  obtain ⟨ε', N₁, hε'_pos, _, hconst, hfar⟩ := exists_scaled_eps_for_Ioo hε
  let δ := min (1 / 2 : ℝ) η
  have hδ : 0 < δ := lt_min (by norm_num) hη
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp tendsto_gaussianErrorBound_zero).2 δ hδ)
  refine ⟨max 3 (max N₁ (max M (Nat.ceil ((4 / δ) ^ 2)))), le_max_left 3 _,
    fun n q A hN₀ c hc hηc htest ↦ ?_⟩
  by_contra hq_not; push Not at hq_not
  have hq : (q : ℝ) ≤ Real.sqrt n / (256 * ε' ^ 2 * (Real.log n) ^ 4) := by
    have heq : uniformityLowerBoundConstOfEps ε * Real.sqrt n / (ε ^ 2 * (Real.log n) ^ 4) =
        Real.sqrt n / (256 * ε' ^ 2 * (Real.log n) ^ 4) := by
      calc
        uniformityLowerBoundConstOfEps ε * Real.sqrt n / (ε ^ 2 * (Real.log n) ^ 4)
            = (uniformityLowerBoundConstOfEps ε / ε ^ 2) *
                (Real.sqrt n / (Real.log n) ^ 4) := by
              ring
        _ = (1 / (256 * ε' ^ 2)) * (Real.sqrt n / (Real.log n) ^ 4) := by rw [hconst]
        _ = Real.sqrt n / (256 * ε' ^ 2 * (Real.log n) ^ 4) := by ring
    rwa [← heq]
  exact not_tester_of_scaled_eps hη hε'_pos (by linarith [hc.1]) hηc hM hN₀ hfar hq A htest

/-- Query lower bound for monotone uniformity testing at soundness `2 / 3` for every
`ε ∈ (0, 1)`. -/
theorem uniformity_testing_lower_bound_two_thirds :
    ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ (n q : ℕ) (A : RandSubcubeAlg n q), N₀ ≤ n →
        IsMonotoneUniformityTester A ε (2 / 3) →
          c * Real.sqrt n / (ε ^ 2 * (Real.log n) ^ 4) < (q : ℝ) := by
  intro ε hε
  obtain ⟨N₀, hN₀3, hN₀⟩ :=
    uniformity_testing_lower_bound_of_margin (η := 1 / 6) (by norm_num) hε
  exact ⟨uniformityLowerBoundConstOfEps ε, uniformityLowerBoundConstOfEps_pos hε, N₀, hN₀3,
    fun n q A hn htest ↦
      hN₀ n q A hn (c := 2 / 3) ⟨by norm_num, by norm_num⟩ (by norm_num) htest⟩

/-- Query lower bound for monotone uniformity testing at soundness `0.99` for every
`ε ∈ (0, 1)`. -/
theorem uniformity_testing_lower_bound :
    ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ (n q : ℕ) (A : RandSubcubeAlg n q), N₀ ≤ n →
        IsMonotoneUniformityTester A ε 0.99 →
          c * Real.sqrt n / (ε ^ 2 * (Real.log n) ^ 4) < (q : ℝ) := by
  intro ε hε
  obtain ⟨N₀, hN₀3, hN₀⟩ :=
    uniformity_testing_lower_bound_of_margin (η := 49 / 100) (by norm_num) hε
  exact ⟨uniformityLowerBoundConstOfEps ε, uniformityLowerBoundConstOfEps_pos hε, N₀, hN₀3,
    fun n q A hn htest ↦
      hN₀ n q A hn (c := 0.99) ⟨by norm_num, by norm_num⟩ (by norm_num) htest⟩

/-! ### 2. Source-Discrepancy Witness for `ε ≥ 1` -/

/-- Every hypercube distribution `p : PMF (Fin n → Bool)` has total variation distance at most
`1 - 1 / 2^n` from `uniformCubePMF n`. -/
theorem tvDistPMF_uniformCubePMF_le_one_sub_inv_two_pow (n : ℕ) (p : PMF (Fin n → Bool)) :
    tvDistPMF p (uniformCubePMF n) ≤ 1 - 1 / (2 : ℝ) ^ n := by
  have hex : ∃ x₀ : Fin n → Bool, 1 / (2 : ℝ) ^ n ≤ p.toProbDist x₀ := by
    by_contra! hlt
    have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ ↦ hlt x
    rw [p.isProbDist_toProbDist.sum_eq_one, Finset.sum_const, Finset.card_univ,
      BooleanFunction.card_boolCube, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_one_div_cancel (by positivity)] at hsum
    linarith
  obtain ⟨x₀, hx₀⟩ := hex
  have hterm : ∑ x : Fin n → Bool, |p.toProbDist x - (uniformCubePMF n).toProbDist x| ≤
      (∑ x : Fin n → Bool, (p.toProbDist x + 1 / (2 : ℝ) ^ n)) - 2 * (1 / (2 : ℝ) ^ n) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x₀),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ x₀)]
    have hrest : ∑ x ∈ Finset.univ.erase x₀,
        |p.toProbDist x - (uniformCubePMF n).toProbDist x| ≤
        ∑ x ∈ Finset.univ.erase x₀, (p.toProbDist x + 1 / (2 : ℝ) ^ n) :=
      Finset.sum_le_sum fun x _ ↦ by
        rw [toProbDist_uniformCubePMF]
        exact (abs_sub _ _).trans (by
          rw [abs_of_nonneg (p.toProbDist_nonneg x), abs_of_nonneg (by positivity)])
    have hx₀_eq : |p.toProbDist x₀ - (uniformCubePMF n).toProbDist x₀| =
        p.toProbDist x₀ - 1 / (2 : ℝ) ^ n := by
      rw [toProbDist_uniformCubePMF, abs_of_nonneg (by linarith)]
    linarith
  have hsum_all : (∑ x : Fin n → Bool, (p.toProbDist x + 1 / (2 : ℝ) ^ n)) = 2 := by
    rw [Finset.sum_add_distrib, p.isProbDist_toProbDist.sum_eq_one, Finset.sum_const,
      Finset.card_univ, BooleanFunction.card_boolCube, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_one_div_cancel (by positivity)]
    ring
  rw [tvDistPMF_def]; linarith

/-- Source-discrepancy witness: for every `n : ℕ` and every `ε ≥ 1`, no distribution on
`Fin n → Bool` is `ε`-far from `uniformCubePMF n`. -/
theorem not_isEpsFarFromUniform_of_one_le {n : ℕ} {ε : ℝ} (hε : 1 ≤ ε)
    (p : PMF (Fin n → Bool)) : ¬ IsEpsFarFromUniform ε p := by
  rw [isEpsFarFromUniform_iff]
  have hlt : tvDistPMF p (uniformCubePMF n) < 1 := by
    have hle := tvDistPMF_uniformCubePMF_le_one_sub_inv_two_pow n p
    have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ n := by positivity
    linarith
  linarith

/-- Zero-query constant-accept subcube algorithm `PMF.pure (.pure true)`. -/
noncomputable def constAcceptAlg (n : ℕ) : RandSubcubeAlg n 0 :=
  PMF.pure (SubcubeProg.pure true)

/-- Definitional expansion of `constAcceptAlg`. -/
lemma constAcceptAlg_def (n : ℕ) :
    constAcceptAlg n = PMF.pure (SubcubeProg.pure true) := by rfl

/-- `constAcceptAlg n` operates in the coordinate-oracle model. -/
theorem isCoordOracleAlg_constAcceptAlg (n : ℕ) : IsCoordOracleAlg (constAcceptAlg n) := by
  rw [isCoordOracleAlg_iff]; intro T hT
  rw [constAcceptAlg_def, PMF.support_pure, Set.mem_singleton_iff] at hT
  subst hT; exact isCoordOracleProg_pure true

/-- `constAcceptAlg n` accepts every hypercube distribution with probability `1`. -/
@[simp, grind =] theorem algAcceptProb_constAcceptAlg (n : ℕ) (p : PMF (Fin n → Bool)) :
    algAcceptProb (constAcceptAlg n) p = 1 := by
  rw [algAcceptProb_def, constAcceptAlg_def, PMF.pure_bind, SubcubeProg.eval_pure,
    PMF.toProbDist_apply, PMF.pure_apply_self, ENNReal.toReal_one]

/-- Source-discrepancy witness: for every `n : ℕ` and every `ε ≥ 1`, the `0`-query constant-accept
algorithm `constAcceptAlg n` is a valid
`IsMonotoneUniformityTester (constAcceptAlg n) ε 1`. -/
theorem isMonotoneUniformityTester_constAcceptAlg_of_one_le (n : ℕ) {ε : ℝ} (hε : 1 ≤ ε) :
    IsMonotoneUniformityTester (constAcceptAlg n) ε 1 := by
  rw [isMonotoneUniformityTester_iff]
  exact ⟨by simp, fun p _ hfar ↦ False.elim (not_isEpsFarFromUniform_of_one_le hε p hfar)⟩

/-- For every `n : ℕ`, `ε ≥ 1`, and `c ≤ 1`, `constAcceptAlg n` is an
`IsMonotoneUniformityTester (constAcceptAlg n) ε c`. -/
theorem isMonotoneUniformityTester_constAcceptAlg_of_le_one (n : ℕ) {ε c : ℝ} (hε : 1 ≤ ε)
    (hc : c ≤ 1) : IsMonotoneUniformityTester (constAcceptAlg n) ε c := by
  rw [isMonotoneUniformityTester_iff]
  have h1 := isMonotoneUniformityTester_iff.mp
    (isMonotoneUniformityTester_constAcceptAlg_of_one_le n hε)
  exact ⟨hc.trans h1.1, fun p hp hfar ↦ hc.trans (h1.2 p hp hfar)⟩

/-! ### 3. Intended-Domain Non-Vacuity Witnesses -/

/-- Intended-domain non-vacuity of the monotone far-from-uniform promise: for every `n : ℕ`
and `ε : ℝ` with `ε ≤ 1 - 1 / (2 : ℝ) ^ n` (in particular, for every `ε ∈ (0, 1)` once
`1 / (2 : ℝ) ^ n ≤ 1 - ε`), `PMF.pure (fun _ : Fin n ↦ true)` is both `IsMonotonePMF` and
`IsEpsFarFromUniform ε`. -/
theorem exists_isMonotonePMF_and_isEpsFarFromUniform (n : ℕ) {ε : ℝ}
    (hε : ε ≤ 1 - 1 / (2 : ℝ) ^ n) :
    ∃ p : PMF (Fin n → Bool), IsMonotonePMF p ∧ IsEpsFarFromUniform ε p := by
  let x₁ : Fin n → Bool := fun _ ↦ true
  refine ⟨PMF.pure x₁, ?_, ?_⟩
  · rw [isMonotonePMF_iff]; intro x y hxy
    by_cases hx : x = x₁
    · have hy : y = x₁ := funext fun i ↦ by
        have hi : true ≤ y i := by simpa [hx, x₁] using hxy i
        cases hyi : y i
        · rw [hyi] at hi; exact absurd hi (by decide)
        · rfl
      rw [hx, hy]
    · rw [PMF.toProbDist_apply, PMF.pure_apply_of_ne x₁ x hx, ENNReal.toReal_zero]
      exact (PMF.pure x₁).toProbDist_nonneg y
  · rw [isEpsFarFromUniform_iff]
    have hv := sum_sub_le_tvDistPMF (PMF.pure x₁) (uniformCubePMF n) {x₁}
    rw [Finset.sum_singleton, PMF.toProbDist_apply, PMF.pure_apply_self, ENNReal.toReal_one,
      toProbDist_uniformCubePMF] at hv
    linarith

private lemma toMeasure_prodPMF_eq_measurePi {n m : ℕ} (p : PMF (Fin n → Bool)) :
    (prodPMF (fun _ : Fin m ↦ p)).toMeasure =
      MeasureTheory.Measure.pi (fun _ : Fin m ↦ p.toMeasure) := by
  refine MeasureTheory.Measure.ext_of_singleton fun S ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ S (MeasurableSet.singleton S),
    MeasureTheory.Measure.pi_singleton, prodPMF_apply]
  exact Finset.prod_congr rfl fun j _ ↦
    (PMF.toMeasure_apply_singleton p (S j) (MeasurableSet.singleton (S j))).symm

private lemma integral_empirical_apply_eq {n m : ℕ} (hm : 0 < m) (p : PMF (Fin n → Bool))
    (a : Fin n → Bool) :
    ∫ S : Fin m → Fin n → Bool, ((PMF.empirical hm S) a).toReal
        ∂MeasureTheory.Measure.pi (fun _ : Fin m ↦ p.toMeasure) = (p a).toReal := by
  let q := prodPMF (fun _ : Fin m ↦ p)
  rw [MeasureTheory.integral_fintype (MeasureTheory.Integrable.of_finite)]
  have hreal (S : Fin m → Fin n → Bool) :
      (MeasureTheory.Measure.pi (fun _ : Fin m ↦ p.toMeasure)).real {S} = (q S).toReal := by
    rw [MeasureTheory.Measure.real_def, ← toMeasure_prodPMF_eq_measurePi p,
      PMF.toMeasure_apply_singleton _ S (MeasurableSet.singleton S)]
  simp_rw [hreal, smul_eq_mul, PMF.toReal_empirical_apply]
  have hcard (S : Fin m → Fin n → Bool) :
      ((Finset.univ.filter (fun j : Fin m ↦ S j = a)).card : ℝ) =
        ∑ j : Fin m, if S j = a then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp_rw [hcard, div_eq_inv_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner (j : Fin m) :
      (∑ S : Fin m → Fin n → Bool, (q S).toReal * ((m : ℝ)⁻¹ * if S j = a then (1 : ℝ) else 0)) =
        (m : ℝ)⁻¹ * (p a).toReal := by
    have hmul : ∀ S : Fin m → Fin n → Bool,
        (q S).toReal * ((m : ℝ)⁻¹ * if S j = a then (1 : ℝ) else 0) =
          (m : ℝ)⁻¹ * (if S j = a then q.toProbDist S else 0) := fun S ↦ by
      rw [PMF.toProbDist_apply]; split_ifs <;> ring
    simp_rw [hmul, ← Finset.mul_sum, ← Finset.sum_filter,
      ← toProbDist_map_eq_sum_filter q (fun S : Fin m → Fin n → Bool ↦ S j) a]
    rw [show q.map (fun S : Fin m → Fin n → Bool ↦ S j) = p from
      map_eval_prodPMF (fun _ : Fin m ↦ p) j, PMF.toProbDist_apply]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  field_simp [hm0]

private lemma integral_tvDist_empirical_self_le {n m : ℕ} (hm : 0 < m) (p : PMF (Fin n → Bool)) :
    ∫ S : Fin m → Fin n → Bool, (PMF.empirical hm S).tvDist p
        ∂MeasureTheory.Measure.pi (fun _ : Fin m ↦ p.toMeasure) ≤
      (2 : ℝ) ^ n / (4 * Real.sqrt m) := by
  let μ := MeasureTheory.Measure.pi (fun _ : Fin m ↦ p.toMeasure)
  let q := prodPMF (fun _ : Fin m ↦ p)
  have hμ : μ = q.toMeasure := (toMeasure_prodPMF_eq_measurePi p).symm
  have hterm (a : Fin n → Bool) :
      ∫ S : Fin m → Fin n → Bool, |((PMF.empirical hm S) a).toReal - (p a).toReal| ∂μ ≤
        1 / (2 * Real.sqrt m) := by
    let f : (Fin m → Fin n → Bool) → ℝ := fun S ↦ ((PMF.empirical hm S) a).toReal
    have hf_meas : Measurable f := Measurable.of_discrete
    have hbd : HasBoundedDifferences f (fun _ : Fin m ↦ 1 / (m : ℝ)) := by
      simpa only [f, ← PMF.eventProb_singleton] using
        PMF.hasBoundedDifferences_eventProb_empirical hm ({a} : Finset (Fin n → Bool))
    have hvar : Var[f; μ] ≤ 1 / (4 * (m : ℝ)) := by
      have hv := hbd.variance_le (fun _ : Fin m ↦ p.toMeasure) hf_meas
      have hsum : (∑ _ : Fin m, (1 / (m : ℝ)) ^ 2) = 1 / (m : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
        field_simp [hm0]
      rw [hsum] at hv
      exact hv.trans_eq (by ring)
    have hvar_eq : Var[f; μ] = ∫ S, (f S - (p a).toReal) ^ 2 ∂μ := by
      rw [variance_eq_integral hf_meas.aemeasurable, integral_empirical_apply_eq hm p a]
    have hsq_le : (∫ S, |f S - (p a).toReal| ∂μ) ^ 2 ≤ ∫ S, (f S - (p a).toReal) ^ 2 ∂μ := by
      rw [MeasureTheory.integral_fintype (MeasureTheory.Integrable.of_finite),
        MeasureTheory.integral_fintype (MeasureTheory.Integrable.of_finite)]
      have hreal (S : Fin m → Fin n → Bool) : μ.real {S} = (q S).toReal := by
        rw [MeasureTheory.Measure.real_def, hμ,
          PMF.toMeasure_apply_singleton _ S (MeasurableSet.singleton S)]
      simp_rw [hreal, smul_eq_mul]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m → Fin n → Bool))
        (fun S ↦ Real.sqrt (q S).toReal)
        (fun S ↦ Real.sqrt (q S).toReal * |f S - (p a).toReal|)
      have hL : (∑ S, Real.sqrt (q S).toReal * (Real.sqrt (q S).toReal * |f S - (p a).toReal|)) =
          ∑ S, (q S).toReal * |f S - (p a).toReal| := Finset.sum_congr rfl fun S _ ↦ by
        rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
      have hR1 : (∑ S, Real.sqrt (q S).toReal ^ 2) = 1 := by
        simp_rw [Real.sq_sqrt ENNReal.toReal_nonneg]
        exact q.isProbDist_toProbDist.sum_eq_one
      have hR2 : (∑ S, (Real.sqrt (q S).toReal * |f S - (p a).toReal|) ^ 2) =
          ∑ S, (q S).toReal * (f S - (p a).toReal) ^ 2 := Finset.sum_congr rfl fun S _ ↦ by
        rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, sq_abs]
      rw [hL, hR1, hR2, one_mul] at hcs
      exact hcs
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hsq_bound : (∫ S, |f S - (p a).toReal| ∂μ) ^ 2 ≤ (1 / (2 * Real.sqrt m)) ^ 2 := by
      calc
        (∫ S, |f S - (p a).toReal| ∂μ) ^ 2 ≤ ∫ S, (f S - (p a).toReal) ^ 2 ∂μ := hsq_le
        _ = Var[f; μ] := hvar_eq.symm
        _ ≤ 1 / (4 * (m : ℝ)) := hvar
        _ = (1 / (2 * Real.sqrt m)) ^ 2 := by
          rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hm_pos.le]; ring
    exact le_of_sq_le_sq hsq_bound (by positivity)
  have htv_eq :
      (∫ S : Fin m → Fin n → Bool, (PMF.empirical hm S).tvDist p ∂μ) =
        (1 / 2 : ℝ) * ∑ a : Fin n → Bool,
          ∫ S : Fin m → Fin n → Bool, |((PMF.empirical hm S) a).toReal - (p a).toReal| ∂μ := by
    simp_rw [PMF.tvDist_def, MeasureTheory.integral_const_mul]
    rw [MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite]
    simp_rw [MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [htv_eq]
  calc
    (1 / 2 : ℝ) * ∑ a : Fin n → Bool,
        ∫ S : Fin m → Fin n → Bool, |((PMF.empirical hm S) a).toReal - (p a).toReal| ∂μ
        ≤ (1 / 2 : ℝ) * ∑ _a : Fin n → Bool, (1 / (2 * Real.sqrt m)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ hterm a) (by norm_num)
    _ = (2 : ℝ) ^ n / (4 * Real.sqrt m) := by
      rw [Finset.sum_const, Finset.card_univ, BooleanFunction.card_boolCube, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      ring

private lemma prodPMF_event_le_measureReal {n m : ℕ} (p : PMF (Fin n → Bool))
    (P : (Fin m → Fin n → Bool) → Prop) [DecidablePred P] :
    ∑ S ∈ Finset.univ.filter P, (prodPMF (fun _ : Fin m ↦ p)).toProbDist S =
      (MeasureTheory.Measure.pi (fun _ : Fin m ↦ p.toMeasure)).real {S | P S} := by
  let q := prodPMF (fun _ : Fin m ↦ p)
  rw [← toMeasure_prodPMF_eq_measurePi p, MeasureTheory.Measure.real_def]
  have hset : ({S : Fin m → Fin n → Bool | P S} : Set _) =
      ((Finset.univ.filter P : Finset _) : Set _) := by ext S; simp
  rw [hset, ← MeasureTheory.sum_measure_singleton]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
  rw [ENNReal.toReal_sum fun S _ ↦ q.apply_ne_top S]
  rfl

/-- Intended-domain non-vacuity of `IsMonotoneUniformityTester`: for every dimension `n : ℕ`
and proximity parameter `ε ∈ Set.Ioo (0 : ℝ) 1`, there exist a query count `q : ℕ` and a
coordinate-oracle algorithm `A : RandSubcubeAlg n q` satisfying `IsCoordOracleAlg A` and
`IsMonotoneUniformityTester A ε 0.99`. -/
theorem exists_isMonotoneUniformityTester (n : ℕ) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (q : ℕ) (A : RandSubcubeAlg n q),
      IsCoordOracleAlg A ∧ IsMonotoneUniformityTester A ε 0.99 := by
  by_cases hfar : 1 - 1 / (2 : ℝ) ^ n < ε
  · refine ⟨0, constAcceptAlg n, isCoordOracleAlg_constAcceptAlg n, ?_⟩
    rw [isMonotoneUniformityTester_iff]
    refine ⟨by norm_num, fun p _ hp ↦ ?_⟩
    exfalso
    rw [isEpsFarFromUniform_iff] at hp
    linarith [tvDistPMF_uniformCubePMF_le_one_sub_inv_two_pow n p]
  · push Not at hfar
    let R : ℝ := max ((2 : ℝ) ^ (2 * n + 4) / ε ^ 2) (8 * Real.log 200 / ε ^ 2)
    let m : ℕ := Nat.ceil R + 1
    have hm : 0 < m := Nat.succ_pos _
    let pred : (Fin m → Fin n → Bool) → Bool :=
      fun S ↦ decide ((PMF.empirical hm S).tvDist (uniformCubePMF n) ≤ ε / 2)
    let A : RandSubcubeAlg n m :=
      PMF.pure ((replicateSubcubeQuery (⊤ : Subcube (Fin n)) m).map pred)
    refine ⟨m, A, ?_, ?_⟩
    · rw [isCoordOracleAlg_iff]; intro T hT
      rw [PMF.support_pure, Set.mem_singleton_iff] at hT; subst hT
      rw [isCoordOracleProg_map]
      exact isCoordOracleProg_replicateSubcubeQuery (Or.inl rfl) m
    · have hε_pos : 0 < ε := hε.1
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hR_le_m : R ≤ (m : ℝ) := by
        have h1 : R ≤ (Nat.ceil R : ℝ) := Nat.le_ceil R
        have h2 : (Nat.ceil R : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_succ (Nat.ceil R)
        exact h1.trans h2
      have hm_ge1 : (2 : ℝ) ^ (2 * n + 4) / ε ^ 2 ≤ (m : ℝ) :=
        (le_max_left _ _).trans hR_le_m
      have hm_ge2 : 8 * Real.log 200 / ε ^ 2 ≤ (m : ℝ) :=
        (le_max_right _ _).trans hR_le_m
      have hbias : (2 : ℝ) ^ n / (4 * Real.sqrt m) ≤ ε / 4 := by
        have hsq : ((2 : ℝ) ^ n / ε) ^ 2 ≤ (m : ℝ) := by
          rw [div_pow, ← pow_mul]
          have hpow : (2 : ℝ) ^ (n * 2) ≤ (2 : ℝ) ^ (2 * n + 4) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          exact (div_le_div_of_nonneg_right hpow (by positivity)).trans hm_ge1
        have hsqrt : (2 : ℝ) ^ n / ε ≤ Real.sqrt m := Real.le_sqrt_of_sq_le hsq
        rw [div_le_iff₀ (by positivity)]
        have hmul := (div_le_iff₀ hε_pos).mp hsqrt
        linarith
      have hexp_le : Real.exp (-2 * (ε / 4) ^ 2 / ∑ _ : Fin m, (1 / (m : ℝ)) ^ 2) ≤ 1 / 100 := by
        have hsum : (∑ _ : Fin m, (1 / (m : ℝ)) ^ 2) = 1 / (m : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hm_pos.ne']
        rw [hsum]
        have harg : -2 * (ε / 4) ^ 2 / (1 / (m : ℝ)) ≤ -Real.log 200 := by
          have hmul := (div_le_iff₀ (by positivity : 0 < ε ^ 2)).mp hm_ge2
          have heq : -2 * (ε / 4) ^ 2 / (1 / (m : ℝ)) = -(m : ℝ) * ε ^ 2 / 8 := by
            field_simp [hm_pos.ne']; ring
          rw [heq]; linarith
        calc
          Real.exp (-2 * (ε / 4) ^ 2 / (1 / (m : ℝ))) ≤ Real.exp (-Real.log 200) :=
            Real.exp_le_exp.mpr harg
          _ = 1 / 200 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
          _ ≤ 1 / 100 := by norm_num
      have heval (p : PMF (Fin n → Bool)) :
          A.bind (·.eval p) = (prodPMF (fun _ : Fin m ↦ p)).map pred := by
        simp only [A, PMF.pure_bind, SubcubeProg.eval_map, eval_replicateSubcubeQuery,
          subcubeCondPMF_top]
      let f : (Fin m → Fin n → Bool) → ℝ :=
        fun S ↦ (PMF.empirical hm S).tvDist (uniformCubePMF n)
      have hf_meas : Measurable f := Measurable.of_discrete
      have hbd : HasBoundedDifferences f (fun _ : Fin m ↦ 1 / (m : ℝ)) :=
        PMF.hasBoundedDifferences_tvDist_empirical hm (uniformCubePMF n)
      rw [isMonotoneUniformityTester_iff]
      refine ⟨?_, ?_⟩
      · let u := uniformCubePMF n
        let μ := MeasureTheory.Measure.pi (fun _ : Fin m ↦ u.toMeasure)
        have hrej : algRejectProb A u ≤ 1 / 100 := by
          rw [algRejectProb_def, heval u, toProbDist_map_eq_sum_filter]
          have hfilter : Finset.univ.filter (fun S ↦ pred S = false) =
              Finset.univ.filter (fun S ↦ ε / 2 < f S) := by
            ext S; simp [pred, f]
          rw [hfilter, prodPMF_event_le_measureReal u (fun S ↦ ε / 2 < f S)]
          have hmean : ∫ S, f S ∂μ ≤ ε / 4 :=
            (integral_tvDist_empirical_self_le hm u).trans hbias
          have hsub : {S : Fin m → Fin n → Bool | ε / 2 < f S} ⊆
              {S | ε / 4 ≤ f S - ∫ y, f y ∂μ} := fun S hS ↦ by
            simp only [Set.mem_ofPred_eq] at hS ⊢; linarith
          exact (MeasureTheory.measureReal_mono hsub).trans
            ((hbd.measureReal_sub_integral_ge_le (fun _ ↦ u.toMeasure) hf_meas
              (by positivity)).trans hexp_le)
        rw [algRejectProb_eq_one_sub_algAcceptProb] at hrej
        linarith
      · intro p _ hp
        rw [isEpsFarFromUniform_iff] at hp
        let μ := MeasureTheory.Measure.pi (fun _ : Fin m ↦ p.toMeasure)
        have hacc : algAcceptProb A p ≤ 1 / 100 := by
          rw [algAcceptProb_def, heval p, toProbDist_map_eq_sum_filter]
          have hfilter : Finset.univ.filter (fun S ↦ pred S = true) =
              Finset.univ.filter (fun S ↦ f S ≤ ε / 2) := by
            ext S; simp [pred, f]
          rw [hfilter, prodPMF_event_le_measureReal p (fun S ↦ f S ≤ ε / 2)]
          have htri : ∀ S : Fin m → Fin n → Bool,
              tvDistPMF p (uniformCubePMF n) - (PMF.empirical hm S).tvDist p ≤ f S := fun S ↦ by
            have ht := PMF.tvDist_triangle p (PMF.empirical hm S) (uniformCubePMF n)
            rw [PMF.tvDist_comm p (PMF.empirical hm S)] at ht
            linarith
          have hmean_ge : 3 * ε / 4 ≤ ∫ S, f S ∂μ := by
            have hle_int :
                ∫ S, (tvDistPMF p (uniformCubePMF n) - (PMF.empirical hm S).tvDist p) ∂μ ≤
                  ∫ S, f S ∂μ :=
              MeasureTheory.integral_mono MeasureTheory.Integrable.of_finite
                MeasureTheory.Integrable.of_finite htri
            rw [MeasureTheory.integral_sub (MeasureTheory.integrable_const _)
              MeasureTheory.Integrable.of_finite, MeasureTheory.integral_const,
              MeasureTheory.probReal_univ, one_smul] at hle_int
            have hself := (integral_tvDist_empirical_self_le hm p).trans hbias
            linarith
          have hsub : {S : Fin m → Fin n → Bool | f S ≤ ε / 2} ⊆
              {S | f S - ∫ y, f y ∂μ ≤ -(ε / 4)} := fun S hS ↦ by
            simp only [Set.mem_ofPred_eq] at hS ⊢; linarith
          exact (MeasureTheory.measureReal_mono hsub).trans
            ((hbd.measureReal_sub_integral_le_neg_le (fun _ ↦ p.toMeasure) hf_meas
              (by positivity)).trans hexp_le)
        rw [algRejectProb_eq_one_sub_algAcceptProb]
        linarith

end Papers.arxiv_2502_16355
