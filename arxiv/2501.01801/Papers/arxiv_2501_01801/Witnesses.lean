module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David P. Woodruff, Taisuke Yasuda, "John
   Ellipsoids via Lazy Updates", arXiv:2501.01801, https://arxiv.org/abs/2501.01801. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01801.FastLeverageScores
public import Papers.arxiv_2501_01801.LazyJohnEllipsoid

/-!
# Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses

This module proves concrete, non-degenerate intended-domain joint-hypothesis witnesses for all
headline theorems of `arXiv:2501.01801` (*"John Ellipsoids via Lazy Updates"*), certifying that no
theorem hypothesis bundle is vacuous or restricted to trivial `0`/`1`-dimensional inputs.

## Main definitions

- `witnessMat`: explicit non-square, non-diagonal full-column-rank `4 × 2` real matrix
  `!![1, 0; 0, 1; 1, 1; 1, -1]` with `witnessMatᵀ * witnessMat = 3 • 1`.

## Main results

- `witnessMat_posDef`: `(witnessMatᵀ * witnessMat).PosDef`.
- `john_ellipsoid_lazy_algorithm_nonvacuous` (`thm:john-ellipsoid-algorithm`).
- `streaming_john_ellipsoid_nonvacuous` (`thm:streaming-john-ellipsoid`).
- `fast_rectangular_matmul_nonvacuous` (`thm:fast-matrix-multiplication`,
  `cor:fast-matrix-multiplication`).
- `fast_and_linear_leverage_scores_nonvacuous` (`thm:fast-leverage-scores`,
  `thm:linear-time-leverage-scores`).
- `leverage_sampling_and_jl_nonvacuous` (`thm:leverage-score-sampling`, `thm:jl1984`).
- `approx_quadratic_and_chi_sq_nonvacuous` (`lem:chi-square-chernoff`,
  `lem:chi-squared-blow-up`, `lem:approx-quadratic`).
-/

open scoped Matrix MatrixOrder
open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace Papers.arxiv_2501_01801

public section

/-- Concrete non-degenerate `4 × 2` full-column-rank test matrix (`Aᵀ * A = 3 • 1`). -/
def witnessMat : Matrix (Fin 4) (Fin 2) ℝ :=
  !![1, 0; 0, 1; 1, 1; 1, -1]

/-- `witnessMatᵀ * witnessMat = 3 • 1` is positive definite. -/
theorem witnessMat_posDef : (witnessMatᵀ * witnessMat).PosDef := by
  have hgram : witnessMatᵀ * witnessMat = !![(3 : ℝ), 0; 0, 3] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [witnessMat, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  rw [hgram, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun x hx ↦ ?_⟩
  have hq : star x ⬝ᵥ (!![(3 : ℝ), 0; 0, 3] *ᵥ x) = 3 * ((x 0) ^ 2 + (x 1) ^ 2) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sq]; ring
  rw [hq]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h
    refine hx (funext fun i ↦ ?_)
    fin_cases i
    · exact h.1
    · exact h.2
  rcases hne with h0 | h1
  · have : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero h0
    nlinarith [sq_nonneg (x 1)]
  · have : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero h1
    nlinarith [sq_nonneg (x 0)]

/-- Concrete non-degenerate non-vacuity witness for **Theorem `thm:john-ellipsoid-algorithm`**
(`john_ellipsoid_lazy_algorithm`) on `witnessMat` (`4 × 2`), `p = 1`, `ε = 1 / 4`. -/
theorem john_ellipsoid_lazy_algorithm_nonvacuous :
    ∃ (C : ℝ) (alg : MatMulAlgorithm 4 2 (lazyT 1 4 2 * lazyJLDim 1 (1 / 4) 4 2)),
      0 < C ∧
      IsProbabilityMeasure (lazyJohnMeasure 1 (1 / 4) 4 2) ∧
      (3 / 4 : ℝ) ≤ (lazyJohnMeasure 1 (1 / 4) 4 2).real {ω |
        let Q := lazyJohnOutput 1 (1 / 4) witnessMat alg ω
        let ops := lazyJohnOps 1 (1 / 4) witnessMat alg ω
        Q.PosDef ∧
        IsApproxJohnEllipsoid witnessMat (1 / 4) Q ∧
        (ops : ℝ) ≤ C * (
          ((1 / 4 : ℝ)⁻¹ * (4 : ℝ) * (2 : ℝ) *
            (Real.log ((4 : ℝ) / (2 : ℝ)) +
              (Real.log ((1 / 4 : ℝ)⁻¹ * Real.log (4 : ℝ) + 2)) ^ 2 + 1)) +
          (4 : ℝ) * ((1 / 4 : ℝ)⁻¹ * (Real.log (4 : ℝ) + 1)) ^ 50 +
          (4 : ℝ) ^ (1 / 10 : ℝ) * (2 : ℝ) ^ (matMulExponent + 1) *
            (1 / 4 : ℝ) ^ (-3 : ℤ) * (Real.log (4 : ℝ)) ^ 2)} := by
  rcases john_ellipsoid_lazy_algorithm (p := 1) (le_refl 1) with ⟨C, hC, hmain⟩
  rcases hmain (n := 4) (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (ε := 1 / 4) (by norm_num) (by norm_num) with ⟨alg, hprob, hA⟩
  have hres := hA witnessMat_posDef
  have h34 : (3 / 4 : ℝ) = 1 - (4 : ℝ) ^ (-(1 : ℝ)) := by norm_num
  refine ⟨C, alg, hC, hprob, ?_⟩
  rw [h34]
  exact hres

/-- Concrete non-degenerate non-vacuity witness for **Theorem `thm:streaming-john-ellipsoid`**
(`streaming_john_ellipsoid`) on `witnessMat` (`4 × 2`), `ε = 1 / 4`. -/
theorem streaming_john_ellipsoid_nonvacuous :
    let T : ℕ := max 1 ⌈5 * (1 / 4 : ℝ)⁻¹ * Real.log (2 * (4 : ℝ) / (2 : ℝ))⌉₊
    let Q := streamingOutput (List.ofFn fun i : Fin 4 ↦ witnessMat i) T
    1 ≤ T ∧ Q.PosDef ∧ IsApproxJohnEllipsoid witnessMat (1 / 4) Q := by
  have h := streaming_john_ellipsoid (hd := by norm_num) (hdn := by norm_num)
    witnessMat_posDef (ε := 1 / 4) (by norm_num) (by norm_num)
  exact ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- Concrete non-degenerate non-vacuity witness for **Theorem `thm:fast-matrix-multiplication`**
and **Corollary `cor:fast-matrix-multiplication`** on `(n, d, t) = (4, 2, 2)`. -/
theorem fast_rectangular_matmul_nonvacuous :
    (∃ (C : ℝ) (alg : MatMulAlgorithm 4 4 1), 0 < C ∧
      (alg.prog.numOps : ℝ) ≤ C * (4 : ℝ) ^ 2 * (Real.log ((4 : ℝ) + 2)) ^ 2) ∧
    (∃ (C : ℝ) (alg : MatMulAlgorithm 4 2 2), 0 < C ∧
      (alg.prog.numOps : ℝ) ≤
        C * ((4 : ℝ) * (2 : ℝ) + (4 : ℝ) * (2 : ℝ) ^ 11) * (Real.log ((2 : ℝ) + 2)) ^ 2) := by
  constructor
  · rcases fast_rectangular_matmul_square with ⟨C, hC, hsq⟩
    have ht : ((1 : ℕ) : ℝ) ≤ ((4 : ℕ) : ℝ) ^ rectMatMulAlpha := by
      simpa using Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 4) (by linarith [rectMatMulAlpha_ge])
    rcases hsq 4 1 (by norm_num) ht with ⟨alg, hops⟩
    exact ⟨C, alg, hC, hops⟩
  · rcases fast_rectangular_matmul with ⟨C, hC, hrect⟩
    rcases hrect 4 2 2 (by norm_num) (by norm_num) (by norm_num) with ⟨alg, hops⟩
    exact ⟨C, alg, hC, hops⟩

/-- Concrete non-degenerate non-vacuity witness for **Theorem `thm:fast-leverage-scores`** and
**Theorem `thm:linear-time-leverage-scores`** on `witnessMat` (`4 × 2`, `ε = δ = 1 / 4`). -/
theorem fast_and_linear_leverage_scores_nonvacuous :
    (∃ μ : Measure ((Fin (max 1 ⌈16 * Real.log (2 / (1 / 4 : ℝ))⌉₊) →
        (Fin 4 → Fin (max 1 ⌈8 * (2 : ℝ) ^ 2 / ((1 / 4 : ℝ) / 16) ^ 2⌉₊)) × (Fin 4 → Bool)) ×
        Matrix (Fin (max 1 ⌈128 * (1 / 4 : ℝ) ^ (-2 : ℤ) *
          Real.log (4 * (4 : ℝ) / (1 / 4 : ℝ))⌉₊)) (Fin 2) ℝ),
      IsProbabilityMeasure μ) ∧
    (∃ (C : ℝ) (alg : MatMulAlgorithm 4 2
        (max 1 ⌈128 * (1 / 4 : ℝ) ^ (-2 : ℤ) * Real.log (4 * (4 : ℝ) / (1 / 4 : ℝ))⌉₊)),
      0 < C ∧
      ((alg.prog.numOps + 2 * 4 *
          max 1 ⌈128 * (1 / 4 : ℝ) ^ (-2 : ℤ) * Real.log (4 * (4 : ℝ) / (1 / 4 : ℝ))⌉₊ : ℕ) : ℝ) ≤
        C * ((4 : ℝ) * (2 : ℝ) *
            (Real.log ((1 / 4 : ℝ)⁻¹ * Real.log (4 * (4 : ℝ) / (1 / 4 : ℝ)) + 2)) ^ 2 +
          (4 : ℝ) * ((1 / 4 : ℝ)⁻¹ * Real.log (4 * (4 : ℝ) / (1 / 4 : ℝ))) ^ 26)) := by
  constructor
  · have h := fast_leverage_scores (hn := by norm_num) (hd := by norm_num) witnessMat_posDef
      (ε := 1 / 4) (δ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨_, h.1⟩
  · rcases linear_time_leverage_scores_of_embedding with ⟨C, hC, hlin⟩
    have hQlo : IsApproxLoewner ((1 / 4 : ℝ) / 4) (witnessMatᵀ * witnessMat)
        (witnessMatᵀ * witnessMat) := by
      have hpsd : (witnessMatᵀ * witnessMat).PosSemidef := witnessMat_posDef.posSemidef
      rw [isApproxLoewner_iff]
      refine ⟨?_, ?_⟩
      · rw [Matrix.le_iff]
        have hsub : witnessMatᵀ * witnessMat - (1 - (1 / 4 : ℝ) / 4) • (witnessMatᵀ * witnessMat) =
            ((1 / 4 : ℝ) / 4) • (witnessMatᵀ * witnessMat) := by
          rw [sub_smul, one_smul]; abel
        rw [hsub]; exact hpsd.smul (by norm_num)
      · rw [Matrix.le_iff]
        have hsub : (1 + (1 / 4 : ℝ) / 4) • (witnessMatᵀ * witnessMat) - witnessMatᵀ * witnessMat =
            ((1 / 4 : ℝ) / 4) • (witnessMatᵀ * witnessMat) := by
          rw [add_smul, one_smul]; abel
        rw [hsub]; exact hpsd.smul (by norm_num)
    rcases hlin (by norm_num) (by norm_num) witnessMat_posDef
      (ε := 1 / 4) (δ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hQlo with ⟨alg, _, hops⟩
    exact ⟨C, alg, hC, hops⟩

/-- Concrete non-degenerate non-vacuity witness for **Theorem `thm:leverage-score-sampling`** and
**Theorem `thm:jl1984`** on `witnessMat` (`4 × 2`), `ε = 1 / 4`, `δ = 1 / 4`. -/
theorem leverage_sampling_and_jl_nonvacuous :
    (let α := leverageSampleAlpha 2 (1 / 4) (1 / 4)
     let p := leverageSampleProb (fun _ : Fin 4 ↦ (1 : ℝ)) α
     0 < α ∧ IsProbabilityMeasure (bernoulliSampleMeasure p) ∧
     (3 / 4 : ℝ) ≤ (bernoulliSampleMeasure p {ω |
       IsApproxLoewner (1 / 4)
         ((leverageSampleDiag p ω * witnessMat)ᵀ * (leverageSampleDiag p ω * witnessMat))
         (witnessMatᵀ * witnessMat)}).toReal) ∧
    (let m := max 1 ⌈8 * (1 / 4 : ℝ) ^ (-2 : ℤ) * Real.log (2 * (4 : ℝ) / (1 / 4 : ℝ))⌉₊
     (3 / 4 : ℝ) ≤ (gaussianMatMeasure m 2).real {G : Matrix (Fin m) (Fin 2) ℝ |
       ∀ i : Fin 4, IsApproxScalar (1 / 4)
         (((G *ᵥ witnessMat i) ⬝ᵥ (G *ᵥ witnessMat i)) / (m : ℝ))
         (witnessMat i ⬝ᵥ witnessMat i)}) := by
  constructor
  · intro α p
    have h := leverage_score_sampling (hd := by norm_num) witnessMat
      (τ' := fun _ ↦ (1 : ℝ)) (fun i ↦ leverageScore_le_one witnessMat i)
      (ε := 1 / 4) (δ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨h.1, h.2.1, ?_⟩
    have : IsProbabilityMeasure (bernoulliSampleMeasure p) := h.2.1
    have hmono : (bernoulliSampleMeasure p {ω |
        (∀ x : Fin 2 → ℝ, IsApproxScalar (1 / 4)
          (((leverageSampleDiag p ω * witnessMat) *ᵥ x) ⬝ᵥ
            ((leverageSampleDiag p ω * witnessMat) *ᵥ x))
          ((witnessMat *ᵥ x) ⬝ᵥ (witnessMat *ᵥ x))) ∧
        IsApproxLoewner (1 / 4)
          ((leverageSampleDiag p ω * witnessMat)ᵀ * (leverageSampleDiag p ω * witnessMat))
          (witnessMatᵀ * witnessMat)}).toReal ≤
      (bernoulliSampleMeasure p {ω |
        IsApproxLoewner (1 / 4)
          ((leverageSampleDiag p ω * witnessMat)ᵀ * (leverageSampleDiag p ω * witnessMat))
          (witnessMatᵀ * witnessMat)}).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun _ hω ↦ hω.2)
    linarith [h.2.2]
  · intro m
    have hm1 : 1 ≤ m := le_max_left 1 _
    have hm_ge : 8 * (1 / 4 : ℝ) ^ (-2 : ℤ) * Real.log (2 * (4 : ℝ) / (1 / 4 : ℝ)) ≤ (m : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right 1 _))
    have hjl := gaussian_johnson_lindenstrauss hm1 (ε := 1 / 4) (δ := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) hm_ge (fun i ↦ witnessMat i)
    linarith

/-- Concrete non-degenerate non-vacuity witness for **Lemma `lem:chi-squared-blow-up`** and
**Lemma `lem:approx-quadratic`** at explicit dimension `N ≥ 2` and `d = 2, T = 1, ε = 1 / 4`. -/
theorem approx_quadratic_and_chi_sq_nonvacuous :
    let N : ℕ := max 2 ⌈Real.exp (1 / blowUpConst (1 / 40) (1 + 4))⌉₊
    let A : Matrix (Fin N) (Fin 2) ℝ := fun i ↦ if i.val = 0 then ![1, 0] else ![0, 1]
    (Aᵀ * A).PosDef ∧
    ∃ C : ℝ, 0 < C ∧
      let μ := approxQuadMeasure N 2 1 (blowUpDof (1 / 40) (1 + 4))
        (coarseBranch (1 / 360) (1 + 4)) (blowUpDof (1 / 360) (1 + 4 + 4)) (coarseDepth (1 / 60))
      IsProbabilityMeasure μ ∧
      1 - (N : ℝ) ^ (-(1 : ℝ)) ≤ μ.real {ω |
        ∀ t : Fin 2,
          (approxQuadQ (1 / 40) (1 / 60) (1 / 360) 1 (1 / 4) A (fun _ ↦ 2 / (N : ℝ)) ω t).PosDef ∧
          IsApproxLoewner (1 / 4)
            (approxQuadQ (1 / 40) (1 / 60) (1 / 360) 1 (1 / 4) A (fun _ ↦ 2 / (N : ℝ)) ω t)
            (weightedGram A (approxQuadV (1 / 40) (1 / 60) (1 / 360) 1 (1 / 4)
              A (fun _ ↦ 2 / (N : ℝ)) ω t))} := by
  intro N A
  have hN2 : 2 ≤ N := le_max_left 2 _
  have hApd : (Aᵀ * A).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      simp, fun x hx ↦ ?_⟩
    have hq : star x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = ∑ i : Fin N, (A i ⬝ᵥ x) ^ 2 := by
      rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp only [dotProduct, Matrix.mulVec, sq]
    rw [hq]
    have h0 : A ⟨0, by omega⟩ ⬝ᵥ x = x 0 := by simp [A, dotProduct, Fin.sum_univ_two]
    have h1 : A ⟨1, by omega⟩ ⬝ᵥ x = x 1 := by simp [A, dotProduct, Fin.sum_univ_two]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h
      refine hx (funext fun j ↦ ?_)
      fin_cases j
      · exact h.1
      · exact h.2
    rcases hne with hx0 | hx1
    · exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
        ⟨⟨0, by omega⟩, Finset.mem_univ _, by rw [h0]; exact sq_pos_of_ne_zero hx0⟩
    · exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
        ⟨⟨1, by omega⟩, Finset.mem_univ _, by rw [h1]; exact sq_pos_of_ne_zero hx1⟩
  refine ⟨hApd, ?_⟩
  rcases approx_quadratic_guarantee (θ := 1 / 40) (θ₀ := 1 / 60) (θ₁ := 1 / 360) (p := 1)
    (by norm_num) (by norm_num) (by norm_num) (le_refl 1) with ⟨C, hC, hguar⟩
  have hT_le : ((1 : ℕ) : ℝ) ≤ blowUpConst (1 / 40) (1 + 4) * Real.log (N : ℝ) := by
    have hc0 : 0 < blowUpConst (1 / 40) (1 + 4) := blowUpConst_pos (1 / 40) (1 + 4)
    have hexp : Real.exp (1 / blowUpConst (1 / 40) (1 + 4)) ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right 2 _))
    have hlog : 1 / blowUpConst (1 / 40) (1 + 4) ≤ Real.log (N : ℝ) := by
      calc 1 / blowUpConst (1 / 40) (1 + 4)
          = Real.log (Real.exp (1 / blowUpConst (1 / 40) (1 + 4))) := (Real.log_exp _).symm
        _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) hexp
    have hmul := mul_le_mul_of_nonneg_left hlog hc0.le
    rw [mul_div_cancel₀ _ hc0.ne'] at hmul
    norm_num at hmul ⊢
    exact hmul
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hspec := hguar hN2 (by norm_num) hN2 (le_refl 1) hT_le hApd
    (w0 := fun _ ↦ 2 / (N : ℝ)) (fun _ ↦ by positivity) (fun _ _ ↦ by positivity)
    (ε := 1 / 4) (by norm_num) (by norm_num)
  have : IsProbabilityMeasure (approxQuadMeasure N 2 1 (blowUpDof (1 / 40) (1 + 4))
      (coarseBranch (1 / 360) (1 + 4)) (blowUpDof (1 / 360) (1 + 4 + 4)) (coarseDepth (1 / 60))) :=
    hspec.1
  exact ⟨C, hC, hspec.1,
    le_trans hspec.2 (measureReal_mono fun ω hω t ↦ ⟨(hω.1 t).1, (hω.1 t).2.1⟩)⟩

end

end Papers.arxiv_2501_01801
