module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Mackenzie, "Sparse Random Matrices
   for Dimensionality Reduction", arXiv:2512.23756, https://arxiv.org/abs/2512.23756. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_23756.Preliminaries
public import Papers.arxiv_2512_23756.StandardJL
public import Papers.arxiv_2512_23756.SparseJL
public import Papers.arxiv_2512_23756.SparserJL

/-!
# Literal-Logarithm Corollaries and Non-Vacuity Witnesses

This module provides:

1. Direct corollaries of `distributional_jl`, `collision_bound`, and `sparser_jl` on the
   standard high-confidence regime `δ ∈ (0, 1/2]` where `log (2 / δ) ≤ 2 log (1 / δ)` and
   `log (2 d / δ) ≤ 2 log (d / δ)`, yielding the literal `log (1 / δ)` and `log (d / δ)`
   expressions of `arXiv:2512.23756`.
2. Concrete, non-degenerate intended-domain non-vacuity witnesses inhabiting all joint
   hypotheses of `hanson_wright_inequality`, `johnson_lindenstrauss_gaussian`, `sparse_jl`
   (for both Achlioptas distributions), and `sparser_jl` (on `graphConstructionMeasure`).

## Main results

* `Papers.arxiv_2512_23756.distributional_jl_le_half`
* `Papers.arxiv_2512_23756.collision_bound_le_half`
* `Papers.arxiv_2512_23756.sparser_jl_le_half`
* `Papers.arxiv_2512_23756.hanson_wright_nonvacuous`
* `Papers.arxiv_2512_23756.johnson_lindenstrauss_gaussian_nonvacuous`
* `Papers.arxiv_2512_23756.sparse_jl_nonvacuous_binaryCoins`
* `Papers.arxiv_2512_23756.sparse_jl_nonvacuous_sparseBinaryCoins`
* `Papers.arxiv_2512_23756.sparser_jl_nonvacuous`
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Matrix

namespace Papers.arxiv_2512_23756

/-! ### Literal `log (1 / δ)` and `log (d / δ)` corollaries for `δ ≤ 1 / 2` -/

/-- For `δ ∈ (0, 1/2]`, `log (2 / δ) ≤ 2 * log (1 / δ)`. -/
private theorem log_two_div_le_two_mul_log_one_div {δ : ℝ} (hδ0 : 0 < δ) (hδh : δ ≤ 1 / 2) :
    Real.log (2 / δ) ≤ 2 * Real.log (1 / δ) := by
  have h1 : 2 / δ ≤ (1 / δ) ^ 2 := by
    rw [div_pow, one_pow, div_le_div_iff₀ hδ0 (sq_pos_of_pos hδ0)]
    nlinarith only [hδ0, hδh]
  calc Real.log (2 / δ)
      ≤ Real.log ((1 / δ) ^ 2) := Real.log_le_log (by positivity) h1
    _ = 2 * Real.log (1 / δ) := by rw [Real.log_pow]; norm_num

/-- For `d ≥ 1` and `δ ∈ (0, 1/2]`, `log (2 d / δ) ≤ 2 * log (d / δ)`. -/
private theorem log_two_mul_div_le_two_mul_log_div {d : ℕ} {δ : ℝ}
    (hd : 0 < d) (hδ0 : 0 < δ) (hδh : δ ≤ 1 / 2) :
    Real.log (2 * (d : ℝ) / δ) ≤ 2 * Real.log ((d : ℝ) / δ) := by
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 2 * (d : ℝ) / δ ≤ ((d : ℝ) / δ) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ hδ0 (sq_pos_of_pos hδ0)]
    have hdδ : 0 ≤ (d : ℝ) * δ := by positivity
    nlinarith only [hd_ge1, hδh, hdδ]
  calc Real.log (2 * (d : ℝ) / δ)
      ≤ Real.log (((d : ℝ) / δ) ^ 2) := Real.log_le_log (by positivity) h1
    _ = 2 * Real.log ((d : ℝ) / δ) := by rw [Real.log_pow]; norm_num

/-- **Distributional JL (`δ ≤ 1/2` literal `log(1/δ)` form)** (`lemma:distributional_jl`,
`main.tex:137-142`): for `ε ∈ (0, 1)` and `δ ∈ (0, 1/2]`, there exists
`k ≤ C * log (1 / δ) / ε^2` guaranteeing `P(‖R v‖² ∈ (1 - ε, 1 + ε)) ≥ 1 - δ`. -/
theorem distributional_jl_le_half :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ε δ : ℝ}, 0 < ε → ε < 1 → 0 < δ → δ ≤ 1 / 2 →
        ∃ k : ℕ, 0 < k ∧ (k : ℝ) ≤ C * Real.log (1 / δ) / ε ^ 2 ∧
          ∀ {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
            {R : Ω → Matrix (Fin k) (Fin d) ℝ},
            iIndepFun (fun (p : Fin k × Fin d) (ω : Ω) ↦ R ω p.1 p.2) P →
            (∀ i j, HasLaw (fun ω ↦ R ω i j) (gaussianReal 0 ((k : ℝ≥0)⁻¹)) P) →
            ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
              1 - δ ≤ P.real {ω | ‖Matrix.toEuclideanLin (R ω) v‖ ^ 2 ∈
                Set.Ioo (1 - ε) (1 + ε)} := by
  obtain ⟨C, hC, hjl⟩ := distributional_jl
  refine ⟨2 * C, by positivity, ?_⟩
  intro ε δ hε0 hε1 hδ0 hδh
  obtain ⟨k, hk_pos, hk_le, hprob⟩ := hjl hε0 hε1 hδ0 (by linarith)
  have hlog := log_two_div_le_two_mul_log_one_div hδ0 hδh
  refine ⟨k, hk_pos, ?_, hprob⟩
  calc (k : ℝ) ≤ C * Real.log (2 / δ) / ε ^ 2 := hk_le
    _ ≤ C * (2 * Real.log (1 / δ)) / ε ^ 2 := by gcongr
    _ = (2 * C) * Real.log (1 / δ) / ε ^ 2 := by ring

/-- **Collision Bound (`δ ≤ 1/2` literal `log(1/δ) log(d/δ)` form)** (`lemma:collision_bound`,
`main.tex:419-421`). -/
theorem collision_bound_le_half {C_k : ℝ} (hCk : 0 < C_k) :
    ∃ C_s : ℝ, 0 < C_s ∧
      ∀ {d k : ℕ} {ε δ : ℝ}, 0 < d → 0 < k → 0 < ε → ε < 1 → 0 < δ → δ ≤ 1 / 2 →
        (k : ℝ) ≤ C_k * Real.log (1 / δ) / ε ^ 2 →
        ∃ s : ℕ, 0 < s ∧ s ≤ k ∧
          (s : ℝ) ≤ C_s * Real.log (1 / δ) * Real.log ((d : ℝ) / δ) / ε ∧
          ∀ [MeasurableSpace (Finset (Fin k))] [MeasurableSingletonClass (Finset (Fin k))]
            {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
            {S : Fin d → Ω → Finset (Fin k)},
            iIndepFun S P →
            (∀ i, HasLaw (S i) (uniformPowersetCard k s) P) →
            1 - δ / 2 ≤ P.real {ω | ∀ i j : Fin d, i ≠ j →
              ∑ r : Fin k, rowIndicator (fun l ↦ S l ω) r i * rowIndicator (fun l ↦ S l ω) r j ≤
                2 * (s : ℝ) ^ 2 / k} := by
  obtain ⟨C_s, hCs, hcol⟩ := collision_bound hCk
  refine ⟨4 * C_s, by positivity, ?_⟩
  intro d k ε δ hd hk hε0 hε1 hδ0 hδh hk_le
  have hk_le2 : (k : ℝ) ≤ C_k * Real.log (2 / δ) / ε ^ 2 := by
    have hle : Real.log (1 / δ) ≤ Real.log (2 / δ) :=
      Real.log_le_log (by positivity) (by gcongr; norm_num)
    exact hk_le.trans (by gcongr)
  obtain ⟨s, hs_pos, hsk, hs_le, hprob⟩ := hcol hd hk hε0 hε1 hδ0 (by linarith) hk_le2
  have hlog1 := log_two_div_le_two_mul_log_one_div hδ0 hδh
  have hlog2 := log_two_mul_div_le_two_mul_log_div hd hδ0 hδh
  have hlog1_nn : 0 ≤ Real.log (2 / δ) :=
    Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
  have hlog2_nn : 0 ≤ Real.log (2 * (d : ℝ) / δ) := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    exact Real.log_nonneg (by rw [one_le_div hδ0]; nlinarith)
  refine ⟨s, hs_pos, hsk, ?_, hprob⟩
  calc (s : ℝ) ≤ C_s * Real.log (2 / δ) * Real.log (2 * d / δ) / ε := hs_le
    _ ≤ C_s * (2 * Real.log (1 / δ)) * (2 * Real.log ((d : ℝ) / δ)) / ε := by
        refine div_le_div_of_nonneg_right ?_ hε0.le
        have h1 : Real.log (2 / δ) * Real.log (2 * (d : ℝ) / δ) ≤
            (2 * Real.log (1 / δ)) * (2 * Real.log ((d : ℝ) / δ)) :=
          mul_le_mul hlog1 hlog2 hlog2_nn (by linarith)
        nlinarith [hCs, h1]
    _ = (4 * C_s) * Real.log (1 / δ) * Real.log ((d : ℝ) / δ) / ε := by ring

/-- **Sparser JL Theorem (`δ ≤ 1/2` literal `log(1/δ)` and `log(d/δ)` form)** (`thm:sparser_jl`,
`main.tex:376-381`). -/
theorem sparser_jl_le_half :
    ∃ C_k C_s : ℝ, 0 < C_k ∧ 0 < C_s ∧
      ∀ {d : ℕ} {ε δ : ℝ}, 0 < d → 0 < ε → ε < 1 → 0 < δ → δ ≤ 1 / 2 →
        ∃ k s : ℕ, 0 < s ∧ s ≤ k ∧
          (k : ℝ) ≤ C_k * Real.log (1 / δ) / ε ^ 2 ∧
          (s : ℝ) ≤ C_s * Real.log (1 / δ) * Real.log ((d : ℝ) / δ) / ε ∧
          ∀ [MeasurableSpace (Finset (Fin k))] [MeasurableSingletonClass (Finset (Fin k))]
            {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
            {S : Fin d → Ω → Finset (Fin k)} {σ : Fin k × Fin d → Ω → ℝ},
            iIndepFun S P →
            (∀ i, HasLaw (S i) (uniformPowersetCard k s) P) →
            iIndepFun σ P →
            (∀ p, HasLaw (σ p) TauCeti.Probability.rademacherMeasure P) →
            IndepFun (fun ω i ↦ S i ω) (fun ω p ↦ σ p ω) P →
            ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
              P.real {ω | ‖Matrix.toEuclideanLin
                  (graphConstructionMatrix s (fun i ↦ S i ω) (fun p ↦ σ p ω)) v‖ ^ 2 ∉
                Set.Ioo (1 - ε) (1 + ε)} ≤ δ := by
  obtain ⟨C_k, C_s, hCk, hCs, hsp⟩ := sparser_jl
  refine ⟨2 * C_k, 4 * C_s, by positivity, by positivity, ?_⟩
  intro d ε δ hd hε0 hε1 hδ0 hδh
  obtain ⟨k, s, hs_pos, hsk, hk_le, hs_le, hprob⟩ := hsp hd hε0 hε1 hδ0 (by linarith)
  have hlog1 := log_two_div_le_two_mul_log_one_div hδ0 hδh
  have hlog2 := log_two_mul_div_le_two_mul_log_div hd hδ0 hδh
  have hlog1_nn : 0 ≤ Real.log (2 / δ) :=
    Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
  have hlog2_nn : 0 ≤ Real.log (2 * (d : ℝ) / δ) := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    exact Real.log_nonneg (by rw [one_le_div hδ0]; nlinarith)
  refine ⟨k, s, hs_pos, hsk, ?_, ?_, hprob⟩
  · calc (k : ℝ) ≤ C_k * Real.log (2 / δ) / ε ^ 2 := hk_le
      _ ≤ C_k * (2 * Real.log (1 / δ)) / ε ^ 2 := by gcongr
      _ = (2 * C_k) * Real.log (1 / δ) / ε ^ 2 := by ring
  · calc (s : ℝ) ≤ C_s * Real.log (2 / δ) * Real.log (2 * d / δ) / ε := hs_le
      _ ≤ C_s * (2 * Real.log (1 / δ)) * (2 * Real.log ((d : ℝ) / δ)) / ε := by
          refine div_le_div_of_nonneg_right ?_ hε0.le
          have h1 : Real.log (2 / δ) * Real.log (2 * (d : ℝ) / δ) ≤
              (2 * Real.log (1 / δ)) * (2 * Real.log ((d : ℝ) / δ)) :=
            mul_le_mul hlog1 hlog2 hlog2_nn (by linarith)
          nlinarith [hCs, h1]
      _ = (4 * C_s) * Real.log (1 / δ) * Real.log ((d : ℝ) / δ) / ε := by ring

/-! ### Non-degenerate intended-domain joint-hypothesis witnesses -/

/-- Standard basis family of 4 distinct nonzero orthogonal unit vectors in `ℝ^4`. -/
def basis4 : Fin 4 → EuclideanSpace ℝ (Fin 4) :=
  fun i ↦ WithLp.toLp 2 (fun j : Fin 4 ↦ if i = j then (1 : ℝ) else 0)

/-- Dense unit vector `(1/2, 1/2, 1/2, 1/2) ∈ ℝ^4` with all four coordinates nonzero. -/
def denseUnit4 : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun _ : Fin 4 ↦ (1 / 2 : ℝ))

private theorem norm_denseUnit4 : ‖denseUnit4‖ = 1 := by
  have hsq : ‖denseUnit4‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [denseUnit4]
    norm_num
  nlinarith [norm_nonneg denseUnit4]

/-- Non-degenerate intended-domain witness for `hanson_wright_inequality` (`thm:hanson-wright`):
`4` independent Rademacher coordinates on a nonzero symmetric off-diagonal `4 × 4` matrix
with `t = 4`. -/
theorem hanson_wright_nonvacuous :
    ∃ (C : ℝ) (B : Matrix (Fin 4) (Fin 4) ℝ),
      0 < C ∧ B.IsSymm ∧ B ≠ 0 ∧ 0 < frobeniusNorm B ∧ 0 < operatorNorm B ∧
      ∫ ω : Fin 4 → ℝ,
          |(fun i ↦ ω i) ⬝ᵥ B *ᵥ (fun i ↦ ω i) -
            ∫ ω' : Fin 4 → ℝ, (fun i ↦ ω' i) ⬝ᵥ B *ᵥ (fun i ↦ ω' i)
              ∂(Measure.pi fun _ : Fin 4 ↦ TauCeti.Probability.rademacherMeasure)| ^ (4 : ℝ)
          ∂(Measure.pi fun _ : Fin 4 ↦ TauCeti.Probability.rademacherMeasure) ≤
        C ^ (4 : ℝ) * (max (Real.sqrt 4 * frobeniusNorm B) (4 * operatorNorm B)) ^ (4 : ℝ) := by
  obtain ⟨C, hC, hhw⟩ := hanson_wright_inequality
  let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  have hsymm : B.IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, B, Matrix.of_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  have hne : B ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M 0 1) h0
    simp [B] at hval
  let P : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 ↦ TauCeti.Probability.rademacherMeasure
  have hind : iIndepFun (fun (i : Fin 4) (ω : Fin 4 → ℝ) ↦ ω i) P :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hlaw (i : Fin 4) :
      HasLaw (fun ω : Fin 4 → ℝ ↦ ω i) TauCeti.Probability.rademacherMeasure P :=
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  exact ⟨C, B, hC, hsymm, hne, frobeniusNorm_pos_of_ne_zero hne, operatorNorm_pos_of_ne_zero hne,
    hhw hind hlaw B (by norm_num : (2 : ℝ) ≤ 4)⟩

/-- Non-degenerate intended-domain witness for `johnson_lindenstrauss_gaussian` (`thm:jl`):
`4` distinct nonzero orthogonal unit vectors in `ℝ^4`, `ε = 1/2`, canonical `gaussianJLMeasure`.
-/
theorem johnson_lindenstrauss_gaussian_nonvacuous :
    ∃ k : ℕ, 0 < k ∧
      (3 / 4 : ℝ) ≤ (gaussianJLMeasure k 4).real
        {R : Matrix (Fin k) (Fin 4) ℝ | SatisfiesJLGuarantee basis4 R (1 / 2)} := by
  obtain ⟨C, _, hjl⟩ := johnson_lindenstrauss_gaussian
  obtain ⟨k, hk_pos, _, hprob⟩ :=
    hjl (by omega : 2 ≤ 4) basis4 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have : IsProbabilityMeasure (gaussianJLMeasure k 4) := isProbabilityMeasure_gaussianJLMeasure k 4
  have h := hprob (P := gaussianJLMeasure k 4) (R := id)
    (iIndepFun_entries_gaussianJLMeasure k 4) (hasLaw_entry_gaussianJLMeasure k 4)
  exact ⟨k, hk_pos, by norm_num at h ⊢; exact h⟩

/-- Non-degenerate intended-domain witness for `sparse_jl` (`thm:jl_binary_coins`) under the
Rademacher `±1` distribution (`eq:binarycoins`). -/
theorem sparse_jl_nonvacuous_binaryCoins :
    ∃ k : ℕ, 0 < k ∧
      (3 / 4 : ℝ) ≤ (iidMatrixMeasure k 4 binaryCoinsMeasure).real
        {R : Matrix (Fin k) (Fin 4) ℝ |
          SatisfiesJLGuarantee basis4 ((Real.sqrt k)⁻¹ • R) (1 / 2)} := by
  obtain ⟨C, _, hjl⟩ := sparse_jl
  obtain ⟨k, hk_pos, _, hprob⟩ :=
    hjl (by omega : 2 ≤ 4) basis4 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have : IsProbabilityMeasure (iidMatrixMeasure k 4 binaryCoinsMeasure) :=
    isProbabilityMeasure_iidMatrixMeasure k 4 binaryCoinsMeasure
  have h := hprob (P := iidMatrixMeasure k 4 binaryCoinsMeasure) (R := id)
    isAchlioptasLaw_binaryCoinsMeasure
    (iIndepFun_entries_iidMatrixMeasure k 4 binaryCoinsMeasure)
    (hasLaw_entry_iidMatrixMeasure k 4 binaryCoinsMeasure)
  exact ⟨k, hk_pos, by norm_num at h ⊢; exact h⟩

/-- Non-degenerate intended-domain witness for `sparse_jl` (`thm:jl_binary_coins`) under the
Achlioptas sparse `±√3 / 0` distribution (`eq:sparsebinarycoins`). -/
theorem sparse_jl_nonvacuous_sparseBinaryCoins :
    ∃ k : ℕ, 0 < k ∧
      (3 / 4 : ℝ) ≤ (iidMatrixMeasure k 4 sparseBinaryCoinsMeasure).real
        {R : Matrix (Fin k) (Fin 4) ℝ |
          SatisfiesJLGuarantee basis4 ((Real.sqrt k)⁻¹ • R) (1 / 2)} := by
  obtain ⟨C, _, hjl⟩ := sparse_jl
  obtain ⟨k, hk_pos, _, hprob⟩ :=
    hjl (by omega : 2 ≤ 4) basis4 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have : IsProbabilityMeasure sparseBinaryCoinsMeasure :=
    isProbabilityMeasure_sparseBinaryCoinsMeasure
  have : IsProbabilityMeasure (iidMatrixMeasure k 4 sparseBinaryCoinsMeasure) :=
    isProbabilityMeasure_iidMatrixMeasure k 4 sparseBinaryCoinsMeasure
  have h := hprob (P := iidMatrixMeasure k 4 sparseBinaryCoinsMeasure) (R := id)
    isAchlioptasLaw_sparseBinaryCoinsMeasure
    (iIndepFun_entries_iidMatrixMeasure k 4 sparseBinaryCoinsMeasure)
    (hasLaw_entry_iidMatrixMeasure k 4 sparseBinaryCoinsMeasure)
  exact ⟨k, hk_pos, by norm_num at h ⊢; exact h⟩

/-- Non-degenerate intended-domain witness for `sparser_jl` (`thm:sparser_jl`) on
`graphConstructionMeasure`: `d = 4`, dense unit vector `(1/2, 1/2, 1/2, 1/2)`, `ε = 1/2`,
`δ = 1/4`, inhabiting all five independence and distributional hypotheses simultaneously. -/
theorem sparser_jl_nonvacuous :
    ∃ k s : ℕ, 0 < s ∧ s ≤ k ∧
      ∀ [MeasurableSpace (Finset (Fin k))] [MeasurableSingletonClass (Finset (Fin k))],
        (graphConstructionMeasure k 4 s).real
          {ω | ‖Matrix.toEuclideanLin (graphConstructionMatrix s ω.1 ω.2) denseUnit4‖ ^ 2 ∉
            Set.Ioo (1 / 2 : ℝ) (3 / 2)} ≤ 1 / 4 := by
  obtain ⟨C_k, C_s, _, _, hsp⟩ := sparser_jl
  obtain ⟨k, s, hs_pos, hsk, _, _, hprob⟩ :=
    hsp (d := 4) (by omega) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  refine ⟨k, s, hs_pos, hsk, ?_⟩
  intro _ _
  have : IsProbabilityMeasure (graphConstructionMeasure k 4 s) :=
    isProbabilityMeasure_graphConstructionMeasure hsk
  have h := hprob (P := graphConstructionMeasure k 4 s)
    (S := fun i ω ↦ ω.1 i) (σ := fun p ω ↦ ω.2 p)
    (iIndepFun_fst_graphConstructionMeasure hsk)
    (hasLaw_fst_graphConstructionMeasure hsk)
    (iIndepFun_snd_graphConstructionMeasure hsk)
    (hasLaw_snd_graphConstructionMeasure hsk)
    (indepFun_fst_snd_graphConstructionMeasure hsk)
    denseUnit4 norm_denseUnit4
  norm_num at h ⊢
  exact h

end Papers.arxiv_2512_23756
