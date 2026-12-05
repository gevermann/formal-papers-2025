module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jung-Chao Ban, Jyy-I Hong, Cheng-Yu Tsai,
   Yu-Liang Wu, "Projected Spread Models", arXiv:2501.01091, https://arxiv.org/abs/2501.01091.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01091.RandomSpread

/-!
# End-to-End Random Spread Model Theorems for Section 4.2 Examples

This module instantiates the random limit theorems from `Papers.arxiv_2501_01091.RandomSpread`
(`prop_rand_oneSpread_treePop`, `thm_random_oneSpread_zeroBlock`,
`thm_random_oneSpread_kBlock_pure`, and `ae_surv_of_pos_offspring` /
`ae_surv_treePop_of_pos_children`) on all three worked random examples of Section 4.2
(`arXiv:2501.01091v1`):

## Main declarations

* `Papers.arxiv_2501_01091.ex421_ae_surv`,
  `Papers.arxiv_2501_01091.ex421_random_spread_rates`:
  unconditional almost-sure survival, `L log L` growth rate `ρ > 4.407`, and `0`-block projected
  spread-rate convergence for the five-type model of Subsection 4.2.1.
* `Papers.arxiv_2501_01091.exR1TreeProbs_ae_surv`,
  `Papers.arxiv_2501_01091.offspringMeanMatrix_exR1TreeProbs_eq`,
  `Papers.arxiv_2501_01091.exR1_treePop_rates`,
  `Papers.arxiv_2501_01091.exR1Code`,
  `Papers.arxiv_2501_01091.ex422_randomTree_kBlock_rates`:
  almost-sure survival, unprojected `(13 + √193)/12` growth and empirical ratios for Example 3.3,
  and end-to-end `k = 1` projected spread rates on `randomTreeMeasure (PMF.pure b₀) exR1TreeProbs`
  for Subsection 4.2.2 (Example 3.4).
* `Papers.arxiv_2501_01091.ex423_canonical_rates`,
  `Papers.arxiv_2501_01091.ex423TreeProbs`,
  `Papers.arxiv_2501_01091.ex423Pat`,
  `Papers.arxiv_2501_01091.ex423Pot2Equiv`,
  `Papers.arxiv_2501_01091.card_potentialPattern_ex423_two`,
  `Papers.arxiv_2501_01091.patternOccurProb_ex423Pat`,
  `Papers.arxiv_2501_01091.offspringMeanMatrix_ex423_induced_eq`,
  `Papers.arxiv_2501_01091.ex423TreeCode`,
  `Papers.arxiv_2501_01091.ex423TreeProbs_ae_surv`,
  `Papers.arxiv_2501_01091.ex423_randomTree_kBlock_rates`:
  both the canonical `12`-type substitution process and the full two-type `2`-tree realization
  for Subsection 4.2.3 (`k = 2`), recovering all `12` potential `2`-patterns, their
  exact occurrence probabilities, the induced `12 × 12` mean matrix `ex423Mean`, growth rate
  `(5 + √145) / 12`, and projected spread rates `(√145 - 7) / 36`, `(√145 - 7) / 18`, `1 / 3`, and
  `(15 - √145) / 12`.

## Source correspondence

* `arXiv:2501.01091v1`, Subsection 4.2 and Examples 3.3–3.4.

## Formalization notes

See `README.md#formalization-notes` and `Papers/arxiv_2501_01091/Errata.lean`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2501_01091

/-! ### Common private helpers -/

section Helpers

private lemma sum_pmf_toReal_univ' {α : Type*} [Fintype α] (μ : PMF α) :
    ∑ a : α, (μ a).toReal = 1 := by
  have h1 := congrArg ENNReal.toReal μ.tsum_coe
  rwa [tsum_fintype, ENNReal.toReal_sum (fun a _ ↦ μ.apply_ne_top a), ENNReal.toReal_one] at h1

private lemma ennreal_eq_ofReal_div {x : ℝ≥0∞} {a b : ℝ} (hne : x ≠ ⊤) (hb : 0 < b)
    (htr : x.toReal = a / b) : x = ENNReal.ofReal a / ENNReal.ofReal b := by
  rw [← ENNReal.ofReal_toReal hne, htr, ENNReal.ofReal_div_of_pos hb]

private lemma matrix_eq_reindex_of_reindex_symm {ι κ : Type*}
    (e : ι ≃ κ) {A : Matrix κ κ ℝ} {B : Matrix ι ι ℝ}
    (h : Matrix.reindex e.symm e.symm A = B) : A = Matrix.reindex e e B := by
  ext x y
  have hij := congrFun (congrFun h (e.symm x)) (e.symm y)
  simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using hij

private lemma exists_eq_mul_of_wordLen_succ' {d m : ℕ} {g : FreeMonoid (Fin d)}
    (hg : wordLen g = m + 1) :
    ∃ (v : FreeMonoid (Fin d)) (j : Fin d), g = v * FreeMonoid.of j ∧ wordLen v = m := by
  have hne : g.toList ≠ [] := by
    intro h; rw [wordLen_def, h, List.length_nil] at hg; exact Nat.succ_ne_zero m hg.symm
  have hpos : g.toList.length = m + 1 := by rwa [← wordLen_def]
  refine ⟨FreeMonoid.ofList g.toList.dropLast, g.toList.getLast hne,
    FreeMonoid.ext_iff.mpr (by simp [List.dropLast_append_getLast hne]), ?_⟩
  rw [wordLen_ofList, List.length_dropLast, hpos, Nat.add_sub_cancel]

private lemma deltaLt_two_eq (d : ℕ) :
    deltaLt d 2 = Finset.cons (1 : FreeMonoid (Fin d))
      (Finset.univ.map ⟨FreeMonoid.of, FreeMonoid.of_injective⟩) (by
        simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
          not_exists]
        intro i hi; have hl := congrArg wordLen hi; simp at hl) := by
  ext g
  simp only [mem_deltaLt, Finset.mem_cons, Finset.mem_map, Finset.mem_univ,
    Function.Embedding.coeFn_mk, true_and]
  refine ⟨fun hg ↦ ?_, fun h ↦ by rcases h with rfl | ⟨i, rfl⟩ <;> simp⟩
  rcases Nat.eq_zero_or_pos (wordLen g) with h0 | hpos
  · exact Or.inl (wordLen_eq_zero_iff.mp h0)
  · obtain ⟨v, i, rfl, hlen⟩ := exists_eq_mul_of_wordLen_succ' (by omega : wordLen g = 0 + 1)
    have hv1 : v = 1 := wordLen_eq_zero_iff.mp hlen
    subst hv1
    exact Or.inr ⟨i, (one_mul _).symm⟩

private lemma sigmaShell_one_eq (d : ℕ) :
    sigmaShell d 1 = Finset.univ.map ⟨FreeMonoid.of, FreeMonoid.of_injective⟩ := by
  ext g
  simp only [mem_sigmaShell, Finset.mem_map, Finset.mem_univ,
    Function.Embedding.coeFn_mk, true_and]
  refine ⟨fun hg ↦ ?_, fun ⟨i, hi⟩ ↦ by subst hi; simp⟩
  obtain ⟨v, i, rfl, hlen⟩ := exists_eq_mul_of_wordLen_succ' hg
  have hv1 : v = 1 := wordLen_eq_zero_iff.mp hlen
  subst hv1
  exact ⟨i, (one_mul _).symm⟩

end Helpers

/-! ### 1. Subsection 4.2.1: Five-type `0`-block random spread model -/

section Ex421Random

private lemma ex421Probs_toReal_eq (i : Fin 5) (k : Fin 3) :
    (ex421Probs i k).toReal =
      (![![2 / 5, 3 / 5, 0], ![1 / 3, 1 / 3, 1 / 3], ![2 / 3, 1 / 3, 0],
        ![1 / 5, 4 / 5, 0], ![1 / 2, 1 / 2, 0]] : Fin 5 → Fin 3 → ℝ) i k := by
  have hs (r : Fin 5) : ∑ m : Fin 3, (ex421Probs r m).toReal = 1 :=
    sum_pmf_toReal_univ' (ex421Probs r)
  have hm (r c : Fin 5) :
      ∑ m : Fin 3, (ex421Probs r m).toReal * (ex421Offspring r m c : ℝ) = ex421MeanTrue r c := by
    have h := congrFun (congrFun ex421MeanTrue_eq_offspringMeanMatrix r) c
    simpa only [offspringMeanMatrix_apply] using h
  have hs0 := hs 0; have hm00 := hm 0 0; have hm01 := hm 0 1
  have hs1 := hs 1; have hm11 := hm 1 1; have hm14 := hm 1 4; have hm12 := hm 1 2
  have hs2 := hs 2; have hm20 := hm 2 0; have hm23 := hm 2 3
  have hs3 := hs 3; have hm30 := hm 3 0; have hm32 := hm 3 2
  have hs4 := hs 4; have hm40 := hm 4 0; have hm41 := hm 4 1
  simp only [Fin.sum_univ_three] at hs0 hs1 hs2 hs3 hs4
  simp only [Fin.sum_univ_three, ex421Offspring_def, ex421MeanTrue_def, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at hm00 hm01 hm11 hm14 hm12 hm20 hm23 hm30 hm32 hm40 hm41
  norm_num
    at hs0 hs1 hs2 hs3 hs4 hm00 hm01 hm11 hm14 hm12 hm20 hm23 hm30 hm32 hm40 hm41
  fin_cases i <;> fin_cases k <;> norm_num <;> linarith

private lemma ex421Probs_pos_offspring (i : Fin 5) (k : Fin 3) (hpk : ex421Probs i k ≠ 0) :
    ∃ j : Fin 5, 0 < ex421Offspring i k j := by
  have htr : (ex421Probs i k).toReal ≠ 0 := fun hz ↦
    hpk (((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right ((ex421Probs i).apply_ne_top k))
  rw [ex421Probs_toReal_eq] at htr
  fin_cases i <;> fin_cases k
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · simp at htr
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨0, by decide⟩
  · simp at htr
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · simp at htr
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · simp at htr

/-- Almost-sure survival of the canonical five-type random `1`-spread model of Subsection 4.2.1
from any initial type `i₀ : Fin 5`. -/
theorem ex421_ae_surv (i₀ : Fin 5) :
    ∀ᵐ ω ∂(canonicalSubstMeasure ex421Probs),
      ∀ t : ℕ, ∃ j : Fin 5, 0 < canonicalSubstProcess ex421Offspring (Pi.single i₀ 1) t ω j := by
  refine ae_surv_of_pos_offspring
    (isStochasticSubstitutionProcess_canonicalSubstProcess ex421Probs ex421Offspring
      (Pi.single i₀ 1))
    ?_ ex421Probs_pos_offspring
  filter_upwards with ω
  exact ⟨i₀, by simp [canonicalSubstProcess_zero]⟩

/-- End-to-end random `0`-block limit theorem (`thm_random 1s0b`) for the five-type random
`1`-spread model of Subsection 4.2.1 (`M = ex421MeanTrue`, `ρ > 4.407`): for any initial type
`i₀ : Fin 5` and admissible window sequence `IsValidWindowSeq kseq`, the normalized projected
populations converge a.s. to `(∑_{Φ i = a} w i) * W` with `0 < W` a.s., and the window ratios
converge a.s. to `∑_{Φ i = a} w i` where `w` is the unique normalized positive left Perron
eigenvector of `ex421MeanTrue`. -/
theorem ex421_random_spread_rates (i₀ : Fin 5) {kseq : ℕ → ℕ} (hk : IsValidWindowSeq kseq) :
    let μ := canonicalSubstMeasure ex421Probs
    let α := canonicalSubstProcess ex421Offspring (Pi.single i₀ 1)
    ∃ w : Fin 5 → ℝ,
      (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ w ᵥ* ex421MeanTrue = ex421MeanTrue.perronRoot • w ∧
      let u : Fin 3 → ℝ :=
        fun a ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin 5 ↦ ex421Code i = a), w i
      (∃ W : CanonicalSubstSample (Fin 5) (fun _ ↦ Fin 3) → ℝ, Measurable W ∧ (∀ ω, 0 ≤ W ω) ∧
        (∀ᵐ ω ∂μ, ∀ a : Fin 3,
          Tendsto (fun n ↦ (projectedPop ex421Code (α n ω) a : ℝ) / ex421MeanTrue.perronRoot ^ n)
            atTop (𝓝 (u a * W ω))) ∧
        (∀ᵐ ω ∂μ, 0 < W ω)) ∧
      (∀ᵐ ω ∂μ, ∀ a : Fin 3,
        Tendsto (fun n ↦ randProjectedWindowRatio ex421Code α kseq a ω n) atTop (𝓝 (u a))) := by
  intro μ α
  obtain ⟨w, ⟨hw_pos, hw_sum, hw_eig⟩, _⟩ :=
    existsUnique_perronLeftVec_of_isPrimitive ex421MeanTrue_isPrimitive
  have heq : countableOffspringMeanMatrix ex421Probs ex421Offspring = ex421MeanTrue := by
    rw [countableOffspringMeanMatrix_eq_offspringMeanMatrix, ex421MeanTrue_eq_offspringMeanMatrix]
  have hρ : 1 < ex421MeanTrue.perronRoot := by linarith [ex421MeanTrue_perronRoot_bounds.1]
  have hllog : ∀ i j : Fin 5, Summable fun k : Fin 3 ↦ (ex421Probs i k).toReal *
      ((ex421Offspring i k j : ℝ) * Real.log (ex421Offspring i k j : ℝ)) :=
    fun _ _ ↦ (hasSum_fintype _).summable
  have hproc := isStochasticSubstitutionProcess_canonicalSubstProcess
    ex421Probs ex421Offspring (Pi.single i₀ 1)
  have hmain := thm_random_oneSpread_zeroBlock hllog hproc
    (heq.symm ▸ ex421MeanTrue_isPrimitive) (heq.symm ▸ hρ) hw_pos hw_sum (heq.symm ▸ hw_eig)
    ex421Code hk
  rw [heq] at hmain
  obtain ⟨⟨W, hWm, hWnn, hWlim, hWpos⟩, hwin, _⟩ := hmain
  have hsurv := ex421_ae_surv i₀
  have hWpos' : ∀ᵐ ω ∂μ, 0 < W ω := by filter_upwards [hsurv, hWpos] with ω hs hp; exact hp hs
  have hwin' : ∀ᵐ ω ∂μ, ∀ a : Fin 3,
      Tendsto (fun n ↦ randProjectedWindowRatio ex421Code α kseq a ω n) atTop
        (𝓝 (∑ i ∈ Finset.univ.filter (fun i : Fin 5 ↦ ex421Code i = a), w i)) := by
    filter_upwards [hsurv, hwin] with ω hs hw; exact hw hs
  exact ⟨w, hw_pos, hw_sum, hw_eig, ⟨W, hWm, hWnn, hWlim, hWpos'⟩, hwin'⟩

end Ex421Random

/-! ### 2. Subsection 4.2.2: Two-type and `1`-block random tree models (`ex: r1`, `ex: r2`) -/

section Ex422Random

private lemma exR1Pot_root_and_prob :
    ((exR1Pot1Equiv 0).1.root = 0 ∧
      (patternOccurProb exR1TreeProbs (exR1Pot1Equiv 0).1).toReal = 1 / 3) ∧
    ((exR1Pot1Equiv 1).1.root = 0 ∧
      (patternOccurProb exR1TreeProbs (exR1Pot1Equiv 1).1).toReal = 2 / 3) ∧
    ((exR1Pot1Equiv 2).1.root = 1 ∧
      (patternOccurProb exR1TreeProbs (exR1Pot1Equiv 2).1).toReal = 1 / 2) ∧
    ((exR1Pot1Equiv 3).1.root = 1 ∧
      (patternOccurProb exR1TreeProbs (exR1Pot1Equiv 3).1).toReal = 1 / 2) := by
  obtain ⟨h0, h1⟩ := exR2_initial_probs
  have haux (b₀ : Fin 2) (k : Fin 4) {v : ℝ} (hv : v ≠ 0)
      (hm : (randomTreeMeasure (PMF.pure b₀) exR1TreeProbs
        {ω | inducedTreePop exR1TreeProbs 1 0 ω = Pi.single (exR1Pot1Equiv k) 1}).toReal = v) :
      (exR1Pot1Equiv k).1.root = b₀ ∧
        (patternOccurProb exR1TreeProbs (exR1Pot1Equiv k).1).toReal = v := by
    rw [randomTreeMeasure_pure_inducedTreePop_zero_eq_single] at hm
    split_ifs at hm with hroot
    · exact ⟨hroot, hm⟩
    · simp at hm; exact absurd hm.symm hv
  exact ⟨haux 0 0 (by norm_num) (by simpa using h0 0),
    haux 0 1 (by norm_num) (by simpa using h0 1),
    haux 1 2 (by norm_num) (by simpa using h1 2),
    haux 1 3 (by norm_num) (by simpa using h1 3)⟩

private lemma exR1Pot_offspring (k : Fin 4) (c : Fin 2) :
    onePatternOffspring (exR1Pot1Equiv k).1 c =
      (![![1, 1], ![2, 1], ![1, 0], ![1, 1]] : Fin 4 → Fin 2 → ℕ) k c := by
  have hm0 (k : Fin 4) :
      (onePatternOffspring (exR1Pot1Equiv k).1 0 : ℝ) * (1 / 3) = ex422MeanTrue k 0 := by
    have h := congrFun (congrFun offspringMeanMatrix_exR1_induced_eq k) 0
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      offspringMeanMatrix_inducedOne_apply] at h
    rwa [exR1Pot_root_and_prob.1.1, exR1Pot_root_and_prob.1.2] at h
  have hm1 (k : Fin 4) :
      (onePatternOffspring (exR1Pot1Equiv k).1 1 : ℝ) * (1 / 2) = ex422MeanTrue k 2 := by
    have h := congrFun (congrFun offspringMeanMatrix_exR1_induced_eq k) 2
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      offspringMeanMatrix_inducedOne_apply] at h
    rwa [exR1Pot_root_and_prob.2.2.1.1, exR1Pot_root_and_prob.2.2.1.2] at h
  have hc0 (k : Fin 4) :
      (onePatternOffspring (exR1Pot1Equiv k).1 0 : ℝ) = 3 * ex422MeanTrue k 0 := by
    linarith [hm0 k]
  have hc1 (k : Fin 4) :
      (onePatternOffspring (exR1Pot1Equiv k).1 1 : ℝ) = 2 * ex422MeanTrue k 2 := by
    linarith [hm1 k]
  have hreal (k : Fin 4) (c : Fin 2) :
      (onePatternOffspring (exR1Pot1Equiv k).1 c : ℝ) =
        ((![![1, 1], ![2, 1], ![1, 0], ![1, 1]] : Fin 4 → Fin 2 → ℕ) k c : ℝ) := by
    fin_cases c
    · change (onePatternOffspring (exR1Pot1Equiv k).1 0 : ℝ) = _
      rw [hc0 k]; fin_cases k <;> norm_num [ex422MeanTrue_def]
    · change (onePatternOffspring (exR1Pot1Equiv k).1 1 : ℝ) = _
      rw [hc1 k]; fin_cases k <;> norm_num [ex422MeanTrue_def]
  exact Nat.cast_injective (hreal k c)

/-- Almost-sure survival of `treePop 3` under `randomTreeMeasure (PMF.pure b₀) exR1TreeProbs`
for any initial type `b₀ : Fin 2`. -/
theorem exR1TreeProbs_ae_surv (b₀ : Fin 2) :
    ∀ᵐ ω ∂(randomTreeMeasure (PMF.pure b₀) exR1TreeProbs),
      ∀ t : ℕ, ∃ b : Fin 2, 0 < treePop 3 t ω b := by
  refine ae_surv_treePop_of_pos_children exR1TreeProbs b₀ fun b q hq ↦ ?_
  rcases q with ⟨q₁, hq₁⟩
  dsimp only at *
  subst hq₁
  have hq' : patternOccurProb exR1TreeProbs q₁ ≠ 0 := by
    rw [patternOccurProb_one]; exact hq
  let η : PotentialPattern exR1TreeProbs 1 := ⟨q₁, (isPotentialPattern_iff _ _).mpr hq'⟩
  let k : Fin 4 := exR1Pot1Equiv.symm η
  have hη : η = exR1Pot1Equiv k := (exR1Pot1Equiv.apply_symm_apply η).symm
  have hpos_k : ∀ k' : Fin 4, 0 < onePatternOffspring (exR1Pot1Equiv k').1 0 := fun k' ↦ by
    rw [exR1Pot_offspring k' 0]; fin_cases k' <;> decide
  have hcard : 0 < onePatternOffspring q₁ 0 := by
    change 0 < onePatternOffspring η.1 0
    rw [hη]; exact hpos_k k
  rw [onePatternOffspring_apply, Finset.card_pos] at hcard
  obtain ⟨i, hi⟩ := hcard
  rw [Finset.mem_filter] at hi
  exact ⟨i, by simp [hi.2]⟩

private lemma exR1TreeProbs_eq_patternOccurProb (b : Fin 2) (q : TreePattern 3 1 (Fin 2))
    (hq : q.root = b) : exR1TreeProbs b ⟨q, hq⟩ = patternOccurProb exR1TreeProbs q := by
  subst hq; exact (patternOccurProb_one exR1TreeProbs q).symm

/-- The offspring mean matrix of `exR1TreeProbs` equals `exR1Mean = [[5/3, 1], [1, 1/2]]`. -/
theorem offspringMeanMatrix_exR1TreeProbs_eq :
    offspringMeanMatrix exR1TreeProbs (fun _ q ↦ onePatternOffspring q.1) = exR1Mean := by
  ext b c
  rw [offspringMeanMatrix_apply]
  have hterm (b : Fin 2) (q : RootedOnePattern 3 (Fin 2) b) (hq : exR1TreeProbs b q ≠ 0) :
      ∃ k : Fin 4, (exR1Pot1Equiv k).1 = q.1 := by
    rcases q with ⟨q₁, hq₁⟩
    dsimp only at *
    subst hq₁
    have hpot : IsPotentialPattern exR1TreeProbs q₁ := by
      rw [isPotentialPattern_iff, patternOccurProb_one]; exact hq
    exact ⟨exR1Pot1Equiv.symm ⟨q₁, hpot⟩,
      congrArg (fun η : PotentialPattern exR1TreeProbs 1 ↦ η.1)
        (exR1Pot1Equiv.apply_symm_apply ⟨q₁, hpot⟩)⟩
  have hprob_sum : ∀ b c : Fin 2,
      ∑ q : RootedOnePattern 3 (Fin 2) b,
        (exR1TreeProbs b q).toReal * (onePatternOffspring q.1 c : ℝ) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin 4 ↦ (exR1Pot1Equiv k).1.root = b),
        (patternOccurProb exR1TreeProbs (exR1Pot1Equiv k).1).toReal *
          (onePatternOffspring (exR1Pot1Equiv k).1 c : ℝ) := by
    intro b c
    let S := (Finset.univ.filter (fun k : Fin 4 ↦ (exR1Pot1Equiv k).1.root = b)).attach
    let g (k : {x : Fin 4 // x ∈ Finset.univ.filter
        (fun k : Fin 4 ↦ (exR1Pot1Equiv k).1.root = b)}) : RootedOnePattern 3 (Fin 2) b :=
      ⟨(exR1Pot1Equiv k.1).1, (Finset.mem_filter.mp k.2).2⟩
    have hg_inj : Function.Injective g := fun k₁ k₂ h ↦ Subtype.ext <|
      exR1Pot1Equiv.injective <| Subtype.coe_injective
        (congrArg (fun r : RootedOnePattern 3 (Fin 2) b ↦ r.1) h)
    rw [← Finset.sum_subset (Finset.subset_univ (S.image g)) (fun q _ hq_not ↦ by
      by_cases hqz : exR1TreeProbs b q = 0
      · simp [hqz]
      · exfalso; apply hq_not
        obtain ⟨k, hk⟩ := hterm b q hqz
        have hroot : (exR1Pot1Equiv k).1.root = b := by rw [hk]; exact q.2
        refine Finset.mem_image.mpr ⟨⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hroot⟩⟩,
          Finset.mem_attach _ _, Subtype.ext hk⟩)]
    rw [Finset.sum_image (fun x _ y _ h ↦ hg_inj h)]
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans (Finset.sum_attach _ _)
    dsimp only [g]
    rw [exR1TreeProbs_eq_patternOccurProb]
  rw [hprob_sum b c]
  obtain ⟨⟨r0, p0⟩, ⟨r1, p1⟩, ⟨r2, p2⟩, ⟨r3, p3⟩⟩ := exR1Pot_root_and_prob
  have hf0 : Finset.univ.filter (fun k : Fin 4 ↦ (exR1Pot1Equiv k).1.root = 0) = {0, 1} := by
    ext k; fin_cases k <;> simp [r0, r1, r2, r3]
  have hf1 : Finset.univ.filter (fun k : Fin 4 ↦ (exR1Pot1Equiv k).1.root = 1) = {2, 3} := by
    ext k; fin_cases k <;> simp [r0, r1, r2, r3]
  fin_cases b <;> dsimp only [Fin.isValue]
  · change (∑ k ∈ Finset.univ.filter (fun k : Fin 4 ↦ (exR1Pot1Equiv k).1.root = 0),
        (patternOccurProb exR1TreeProbs (exR1Pot1Equiv k).1).toReal *
          (onePatternOffspring (exR1Pot1Equiv k).1 c : ℝ)) = _
    rw [hf0, Finset.sum_pair (by decide), p0, p1, exR1Pot_offspring 0 c, exR1Pot_offspring 1 c]
    fin_cases c <;> norm_num [exR1Mean_def]
  · change (∑ k ∈ Finset.univ.filter (fun k : Fin 4 ↦ (exR1Pot1Equiv k).1.root = 1),
        (patternOccurProb exR1TreeProbs (exR1Pot1Equiv k).1).toReal *
          (onePatternOffspring (exR1Pot1Equiv k).1 c : ℝ)) = _
    rw [hf1, Finset.sum_pair (by decide), p2, p3, exR1Pot_offspring 2 c, exR1Pot_offspring 3 c]
    fin_cases c <;> norm_num [exR1Mean_def]

/-- Unprojected random `1`-spread limit theorem (`prop_randpm 1-spread model`) on `treePop 3`
under `randomTreeMeasure (PMF.pure b₀) exR1TreeProbs` for Example `\label{ex: r1}`: almost surely,
`treePop 3 n ω j / ((13 + √193)/12)^n → exR1Eigvec j * W ω` with `0 < W ω`, and the empirical
spread ratios converge to `exR1Eigvec j`. -/
theorem exR1_treePop_rates (b₀ : Fin 2) :
    let μ := randomTreeMeasure (PMF.pure b₀) exR1TreeProbs
    (∃ W : RandomTreeSample 3 (Fin 2) → ℝ, Measurable W ∧ (∀ ω, 0 ≤ W ω) ∧
      (∀ᵐ ω ∂μ, ∀ j : Fin 2,
        Tendsto (fun n ↦ (treePop 3 n ω j : ℝ) / ((13 + Real.sqrt 193) / 12) ^ n) atTop
          (𝓝 (exR1Eigvec j * W ω))) ∧
      (∀ᵐ ω ∂μ, 0 < W ω)) ∧
    (∀ᵐ ω ∂μ, Tendsto (fun n ↦ ∑ j : Fin 2, (treePop 3 n ω j : ℝ)) atTop atTop ∧
      ∀ j : Fin 2, Tendsto (fun n ↦ randSpreadRatio (treePop 3) j ω n) atTop
        (𝓝 (exR1Eigvec j))) := by
  intro μ
  have hM := offspringMeanMatrix_exR1TreeProbs_eq
  have hρ : 1 < exR1Mean.perronRoot := by linarith [exR1Mean_perronRoot.2.1]
  have hres := prop_rand_oneSpread_treePop exR1TreeProbs b₀ (hM.symm ▸ exR1Mean_isPrimitive)
    (hM.symm ▸ hρ) exR1Eigvec_properties.1 exR1Eigvec_properties.2.1
    (hM.symm ▸ exR1Mean_perronRoot.1.symm ▸ exR1Eigvec_properties.2.2)
  dsimp only at hres
  rw [hM, exR1Mean_perronRoot.1] at hres
  obtain ⟨⟨W, hWm, hWnn, hWlim, hWpos⟩, hratio⟩ := hres
  have hsurv := exR1TreeProbs_ae_surv b₀
  refine ⟨⟨W, hWm, hWnn, hWlim, ?_⟩, ?_⟩
  · filter_upwards [hsurv, hWpos] with ω hs hp; exact hp hs
  · filter_upwards [hsurv, hratio] with ω hs hr; exact hr hs

/-- The `1`-block code `Φ^[1] : TreePattern 3 1 (Fin 2) → Fin 2` from Subsection 4.2.2 mapping
`b₁, b₃ ↦ 0` (`a`) and `b₂, b₄ ↦ 1` (`b`). -/
def exR1Code (q : TreePattern 3 1 (Fin 2)) : Fin 2 :=
  if q = (exR1Pot1Equiv 1).1 ∨ q = (exR1Pot1Equiv 3).1 then 1 else 0

private lemma exR1Code_comp_equiv (i : Fin 4) :
    exR1Code (exR1Pot1Equiv i).1 = ex422Code i := by
  have hinj : ∀ a b : Fin 4, (exR1Pot1Equiv a).1 = (exR1Pot1Equiv b).1 ↔ a = b := fun a b ↦
    ⟨fun h ↦ exR1Pot1Equiv.injective (Subtype.ext h), fun h ↦ h ▸ rfl⟩
  fin_cases i <;> simp [exR1Code, ex422Code_def, hinj]

/-- End-to-end random `1`-block projected limit theorem (`thm_random 1skb`) on
`randomTreeMeasure (PMF.pure b₀) exR1TreeProbs` for Subsection 4.2.2 (`ex: r2`): for any initial
type `b₀ : Fin 2` and admissible window sequence `IsValidWindowSeq kseq`, the induced `1`-block
growth rate is `(13 + √193)/12` (`2.241 < ρ < 2.242`) and the projected window ratios converge
almost surely to `(25 + √193) / (3 * (19 + √193))` and `(32 + 2√193) / (3 * (19 + √193))`. -/
theorem ex422_randomTree_kBlock_rates (b₀ : Fin 2) {kseq : ℕ → ℕ} (hk : IsValidWindowSeq kseq) :
    let μ := randomTreeMeasure (PMF.pure b₀) exR1TreeProbs
    let ρ : ℝ := (13 + Real.sqrt 193) / 12
    let u : Fin 2 → ℝ :=
      ![(25 + Real.sqrt 193) / (3 * (19 + Real.sqrt 193)),
        (32 + 2 * Real.sqrt 193) / (3 * (19 + Real.sqrt 193))]
    (∃ Wk : RandomTreeSample 3 (Fin 2) → ℝ, Measurable Wk ∧ (∀ ω, 0 ≤ Wk ω) ∧
      (∀ᵐ ω ∂μ, ∀ a : Fin 2,
        Tendsto (fun n ↦ (inducedProjectedTreePop exR1TreeProbs 1 exR1Code n ω a : ℝ) / ρ ^ n)
          atTop (𝓝 (u a * Wk ω))) ∧
      (∀ᵐ ω ∂μ, 0 < Wk ω)) ∧
    (∀ᵐ ω ∂μ, ∀ a : Fin 2,
      Tendsto (fun n ↦ inducedProjectedWindowRatio exR1TreeProbs 1 exR1Code kseq a ω n)
        atTop (𝓝 (u a))) := by
  intro μ ρ u
  have hM := matrix_eq_reindex_of_reindex_symm exR1Pot1Equiv offspringMeanMatrix_exR1_induced_eq
  have hprim :
      (offspringMeanMatrix (fun _ ↦ inducedChoicePMF exR1TreeProbs 1)
        (inducedSpreadOffspring exR1TreeProbs 1 le_rfl)).IsPrimitive := by
    rw [hM]
    exact (isPrimitive_reindex_iff exR1Pot1Equiv ex422MeanTrue).mpr ex422MeanTrue_isPrimitive
  have hre := perronRoot_and_vec_reindex exR1Pot1Equiv ex422MeanTrue_isPrimitive
    ex422EigvecTrue_properties.1 ex422EigvecTrue_properties.2.1
    (ex422MeanTrue_perronRoot.1.symm ▸ ex422EigvecTrue_properties.2.2.1)
  have hρ_eq :
      (offspringMeanMatrix (fun _ ↦ inducedChoicePMF exR1TreeProbs 1)
        (inducedSpreadOffspring exR1TreeProbs 1 le_rfl)).perronRoot = ρ := by
    rw [hM, hre.1, ex422MeanTrue_perronRoot.1]
  have hρ_gt : 1 < (offspringMeanMatrix (fun _ ↦ inducedChoicePMF exR1TreeProbs 1)
      (inducedSpreadOffspring exR1TreeProbs 1 le_rfl)).perronRoot := by
    have hlb : (2.241 : ℝ) < ρ := by
      dsimp only [ρ]; rw [← exR1Mean_perronRoot.1]; exact exR1Mean_perronRoot.2.1
    rw [hρ_eq]; linarith
  have hwM : (fun η ↦ ex422EigvecTrue (exR1Pot1Equiv.symm η)) ᵥ*
      offspringMeanMatrix (fun _ ↦ inducedChoicePMF exR1TreeProbs 1)
        (inducedSpreadOffspring exR1TreeProbs 1 le_rfl) =
      (offspringMeanMatrix (fun _ ↦ inducedChoicePMF exR1TreeProbs 1)
        (inducedSpreadOffspring exR1TreeProbs 1 le_rfl)).perronRoot •
        (fun η ↦ ex422EigvecTrue (exR1Pot1Equiv.symm η)) := by
    rw [hM]; exact hre.2.2.2
  have hu_eq (a : Fin 2) :
      ∑ η ∈ Finset.univ.filter (fun η : PotentialPattern exR1TreeProbs 1 ↦ exR1Code η.1 = a),
        ex422EigvecTrue (exR1Pot1Equiv.symm η) = u a := by
    have hsum : (∑ η ∈ Finset.univ.filter
        (fun η : PotentialPattern exR1TreeProbs 1 ↦ exR1Code η.1 = a),
          ex422EigvecTrue (exR1Pot1Equiv.symm η)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ ex422Code i = a), ex422EigvecTrue i := by
      refine Finset.sum_bij (fun η _ ↦ exR1Pot1Equiv.symm η) (fun η hη ↦ ?_)
        (fun _ _ _ _ h ↦ exR1Pot1Equiv.symm.injective h)
        (fun i hi ↦ ⟨exR1Pot1Equiv i, ?_, exR1Pot1Equiv.symm_apply_apply i⟩)
        (fun _ _ ↦ rfl)
      · rw [Finset.mem_filter] at hη ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← exR1Code_comp_equiv, exR1Pot1Equiv.apply_symm_apply]
        exact hη.2
      · rw [Finset.mem_filter] at hi ⊢
        exact ⟨Finset.mem_univ _, by rw [exR1Code_comp_equiv]; exact hi.2⟩
    rw [hsum]
    fin_cases a
    · change ∑ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ ex422Code i = 0), ex422EigvecTrue i = _
      have hf0 : Finset.univ.filter (fun i : Fin 4 ↦ ex422Code i = 0) = {0, 2} := by decide
      rw [hf0, Finset.sum_pair (by decide)]
      exact ex422EigvecTrue_properties.2.2.2.1
    · change ∑ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ ex422Code i = 1), ex422EigvecTrue i = _
      have hf1 : Finset.univ.filter (fun i : Fin 4 ↦ ex422Code i = 1) = {1, 3} := by decide
      rw [hf1, Finset.sum_pair (by decide)]
      exact ex422EigvecTrue_properties.2.2.2.2
  have hmain := thm_random_oneSpread_kBlock_pure b₀ exR1TreeProbs le_rfl hprim hρ_gt
    hre.2.1 hre.2.2.1 hwM exR1Code hk
  simp only [hρ_eq, hu_eq] at hmain
  obtain ⟨⟨Wk, hWkm, hWknn, hWklim, hWkpos⟩, hwin⟩ := hmain
  have hsurv := exR1TreeProbs_ae_surv b₀
  refine ⟨⟨Wk, hWkm, hWknn, hWklim, ?_⟩, ?_⟩
  · filter_upwards [hsurv, hWkpos] with ω hs hp; exact hp hs
  · filter_upwards [hsurv, hwin] with ω hs hw; exact hw hs

end Ex422Random

/-! ### 3. Subsection 4.2.3: Canonical `12`-type process and `2`-tree realization -/

section Ex423Random

/-- Random `0`-block limit theorem (`thm_random 1s0b`) for the canonical `12`-type substitution
process `canonicalSubstProcess ex423Offspring (Pi.single i₀ 1)` under `ex423Probs`, giving exact
growth rate `(5 + √145) / 12` and survival-conditional spread rates `(√145 - 7) / 36`,
`(√145 - 7) / 18`, `1 / 3`, and `(15 - √145) / 12`. -/
theorem ex423_canonical_rates (i₀ : Fin 12) {kseq : ℕ → ℕ} (hk : IsValidWindowSeq kseq) :
    let μ := canonicalSubstMeasure ex423Probs
    let α := canonicalSubstProcess ex423Offspring (Pi.single i₀ 1)
    let ρ : ℝ := (5 + Real.sqrt 145) / 12
    let u : Fin 4 → ℝ :=
      ![(Real.sqrt 145 - 7) / 36, (Real.sqrt 145 - 7) / 18, 1 / 3, (15 - Real.sqrt 145) / 12]
    (∃ W : CanonicalSubstSample (Fin 12) (fun _ ↦ Fin 4 × Fin 4) → ℝ,
      Measurable W ∧ (∀ ω, 0 ≤ W ω) ∧
      (∀ᵐ ω ∂μ, ∀ a : Fin 4,
        Tendsto (fun n ↦ (projectedPop ex423Code (α n ω) a : ℝ) / ρ ^ n) atTop
          (𝓝 (u a * W ω))) ∧
      (∀ᵐ ω ∂μ, (∀ t, ∃ l, 0 < α t ω l) → 0 < W ω)) ∧
    (∀ᵐ ω ∂μ, (∀ t, ∃ l, 0 < α t ω l) → ∀ a : Fin 4,
      Tendsto (fun n ↦ randProjectedWindowRatio ex423Code α kseq a ω n) atTop (𝓝 (u a))) := by
  intro μ α ρ u
  have heq : countableOffspringMeanMatrix ex423Probs ex423Offspring = ex423Mean := by
    rw [countableOffspringMeanMatrix_eq_offspringMeanMatrix, ex423Mean_eq_offspringMeanMatrix]
  have hρ_eq : (countableOffspringMeanMatrix ex423Probs ex423Offspring).perronRoot = ρ := by
    rw [heq]; exact ex423Mean_perronRoot.1
  have hρ_gt : 1 < (countableOffspringMeanMatrix ex423Probs ex423Offspring).perronRoot := by
    have hlb : (1.420132 : ℝ) < ρ := by
      dsimp only [ρ]; rw [← ex423Mean_perronRoot.1]; exact ex423Mean_perronRoot.2.2.1
    rw [hρ_eq]; linarith
  have hllog : ∀ i j : Fin 12, Summable fun k : Fin 4 × Fin 4 ↦ (ex423Probs i k).toReal *
      ((ex423Offspring i k j : ℝ) * Real.log (ex423Offspring i k j : ℝ)) :=
    fun _ _ ↦ (hasSum_fintype _).summable
  have hproc := isStochasticSubstitutionProcess_canonicalSubstProcess
    ex423Probs ex423Offspring (Pi.single i₀ 1)
  have hu_eq (a : Fin 4) :
      ∑ i ∈ Finset.univ.filter (fun i : Fin 12 ↦ ex423Code i = a), ex423Eigvec i = u a := by
    fin_cases a
    · exact ex423_projected_rates.1
    · exact ex423_projected_rates.2.1
    · exact ex423_projected_rates.2.2.1
    · exact ex423_projected_rates.2.2.2
  have hmain := thm_random_oneSpread_zeroBlock hllog hproc (heq.symm ▸ ex423Mean_isPrimitive)
    hρ_gt ex423Eigvec_properties.1 ex423Eigvec_properties.2.1
    (heq.symm ▸ ex423Mean_perronRoot.1 ▸ ex423Eigvec_properties.2.2) ex423Code hk
  simp only [hρ_eq, hu_eq] at hmain
  exact ⟨hmain.1, hmain.2.1⟩

private lemma ex423BaseProbs_toReal_values :
    (ex423BaseProbs 0 0).toReal = 1 / 3 ∧ (ex423BaseProbs 0 1).toReal = 2 / 3 ∧
      (ex423BaseProbs 1 0).toReal = 1 / 2 ∧ (ex423BaseProbs 1 1).toReal = 1 / 2 := by
  have hs0 := sum_pmf_toReal_univ' (ex423BaseProbs 0)
  have hs1 := sum_pmf_toReal_univ' (ex423BaseProbs 1)
  rw [Fin.sum_univ_two] at hs0 hs1
  have hm00 := congrFun (congrFun ex423BaseMean_eq_offspringMeanMatrix 0) 0
  have hm11 := congrFun (congrFun ex423BaseMean_eq_offspringMeanMatrix 1) 1
  simp only [offspringMeanMatrix_apply, Fin.sum_univ_two] at hm00 hm11
  change (ex423BaseProbs 0 0).toReal * (1 : ℕ) + (ex423BaseProbs 0 1).toReal * (0 : ℕ) = 1 / 3
    at hm00
  change (ex423BaseProbs 1 0).toReal * (0 : ℕ) + (ex423BaseProbs 1 1).toReal * (1 : ℕ) = 1 / 2
    at hm11
  norm_num at hm00 hm11
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma ex423BaseProbs_values :
    ex423BaseProbs 0 0 = 1 / 3 ∧ ex423BaseProbs 0 1 = 2 / 3 ∧
      ex423BaseProbs 1 0 = 1 / 2 ∧ ex423BaseProbs 1 1 = 1 / 2 := by
  obtain ⟨h00, h01, h10, h11⟩ := ex423BaseProbs_toReal_values
  exact ⟨by simpa using ennreal_eq_ofReal_div ((ex423BaseProbs 0).apply_ne_top 0) (by norm_num) h00,
    by simpa using ennreal_eq_ofReal_div ((ex423BaseProbs 0).apply_ne_top 1) (by norm_num) h01,
    by simpa using ennreal_eq_ofReal_div ((ex423BaseProbs 1).apply_ne_top 0) (by norm_num) h10,
    by simpa using ennreal_eq_ofReal_div ((ex423BaseProbs 1).apply_ne_top 1) (by norm_num) h11⟩

private def ex423AtomChildren : Fin 2 → Fin 2 → Fin 2 → Option (Fin 2)
  | 0, 0 => ![some 0, some 1]
  | 0, 1 => ![some 1, none]
  | 1, 0 => ![some 0, none]
  | 1, 1 => ![some 0, some 1]

private def ex423Atom (b m : Fin 2) : RootedOnePattern 2 (Fin 2) b :=
  ⟨TreePattern.ofChildren b (ex423AtomChildren b m), TreePattern.ofChildren_root _ _⟩

private lemma ex423Atom_injective (b : Fin 2) : Function.Injective (ex423Atom b) := fun m₁ m₂ h ↦ by
  have h0 := congrArg (fun q : RootedOnePattern 2 (Fin 2) b ↦ q.1.label (FreeMonoid.of 0)) h
  have h1 := congrArg (fun q : RootedOnePattern 2 (Fin 2) b ↦ q.1.label (FreeMonoid.of 1)) h
  fin_cases b <;> fin_cases m₁ <;> fin_cases m₂ <;> first | rfl |
    simp [ex423Atom, ex423AtomChildren] at h0 h1

/-- Canonical ordered-children `2`-tree realization of the two-type base random `1`-spread law
`ex423BaseProbs` (`p^(b₁)` assigning `1/3, 2/3` to `(0; 0, 1), (0; 1, none)` and `p^(b₂)`
assigning `1/2, 1/2` to `(1; 0, none), (1; 0, 1)`). -/
def ex423TreeProbs (b : Fin 2) : PMF (RootedOnePattern 2 (Fin 2) b) :=
  (ex423BaseProbs b).map (ex423Atom b)

private lemma ex423TreeProbs_atom (b m : Fin 2) :
    ex423TreeProbs b (ex423Atom b m) = ex423BaseProbs b m := by
  rw [ex423TreeProbs, PMF.map_apply, tsum_fintype, Finset.sum_eq_single m (fun m' _ hm' ↦ by
    simp [show ex423Atom b m ≠ ex423Atom b m' from fun h ↦ hm' (ex423Atom_injective b h).symm])
    (fun hm ↦ (hm (Finset.mem_univ m)).elim)]
  simp

private lemma ex423TreeProbs_ne_zero_iff (b : Fin 2) (q : RootedOnePattern 2 (Fin 2) b) :
    ex423TreeProbs b q ≠ 0 ↔ ∃ m : Fin 2, ex423Atom b m = q := by
  rw [← (ex423TreeProbs b).mem_support_iff, ex423TreeProbs, PMF.mem_support_map_iff]
  refine ⟨fun ⟨m, _, hmq⟩ ↦ ⟨m, hmq⟩, ?_⟩
  rintro ⟨m, rfl⟩
  refine ⟨m, ?_, rfl⟩
  rw [(ex423BaseProbs b).mem_support_iff]
  obtain ⟨h00, h01, h10, h11⟩ := ex423BaseProbs_values
  fin_cases b <;> fin_cases m <;> norm_num [h00, h01, h10, h11]

private def ex423PatCfg : Fin 12 → Fin 2 × Fin 2 × Fin 2 × Fin 2
  | 0 => (0, 0, 0, 0) | 1 => (0, 0, 0, 1) | 2 => (0, 0, 1, 0) | 3 => (0, 0, 1, 1)
  | 4 => (0, 1, 0, 0) | 5 => (0, 1, 1, 0)
  | 6 => (1, 0, 0, 0) | 7 => (1, 0, 1, 0)
  | 8 => (1, 1, 0, 0) | 9 => (1, 1, 0, 1) | 10 => (1, 1, 1, 0) | 11 => (1, 1, 1, 1)

private def ex423CfgToFin : Fin 2 × Fin 2 × Fin 2 × Fin 2 → Fin 12
  | (0, 0, 0, 0) => 0 | (0, 0, 0, 1) => 1 | (0, 0, 1, 0) => 2 | (0, 0, 1, 1) => 3
  | (0, 1, 0, _) => 4 | (0, 1, 1, _) => 5
  | (1, 0, 0, _) => 6 | (1, 0, 1, _) => 7
  | (1, 1, 0, 0) => 8 | (1, 1, 0, 1) => 9 | (1, 1, 1, 0) => 10 | (1, 1, 1, 1) => 11

private def mkEx423Pat (b m₀ mL mR : Fin 2) : TreePattern 2 2 (Fin 2) where
  label g := match g.toList with
    | [] => some b
    | [i] => ex423AtomChildren b m₀ i
    | [i, j] => match ex423AtomChildren b m₀ i with
      | none => none
      | some c => ex423AtomChildren c (if i = 0 then mL else mR) j
    | _ => none
  root_isSome := by simp
  depth_le g _ hg := by
    cases h : g.toList with
    | nil => simp [wordLen_def, h]
    | cons i l =>
      cases l with
      | nil => simp [wordLen_def, h]
      | cons j l' => cases l' with | nil => simp [wordLen_def, h] | cons _ _ => simp [h] at hg
  prefix_closed u j hu := by
    cases h : u.toList with
    | nil => simp
    | cons i l =>
      have hmul : (u * FreeMonoid.of j).toList = i :: (l ++ [j]) := by simp [h]
      cases l with
      | nil =>
        simp only [hmul, List.nil_append] at hu ⊢
        cases hc : ex423AtomChildren b m₀ i <;> simp [hc] at hu ⊢
      | cons _ l' => cases l' <;> simp [hmul] at hu

private lemma mkEx423Pat_root (b m₀ mL mR : Fin 2) : (mkEx423Pat b m₀ mL mR).root = b := by
  rw [TreePattern.root_def]; rfl

/-- The `12` explicit potential `2`-patterns `\mathbf{b}_1, \dots, \mathbf{b}_{12}` of Subsection
4.2.3 (Figures 5 and 6). -/
def ex423Pat (idx : Fin 12) : TreePattern 2 2 (Fin 2) :=
  let cfg := ex423PatCfg idx
  mkEx423Pat cfg.1 cfg.2.1 cfg.2.2.1 cfg.2.2.2

private def ex423Decode (q : TreePattern 2 2 (Fin 2)) : Fin 12 :=
  if q.root = 0 then
    if q.label (FreeMonoid.of 1) = some 1 then
      let mL : ℕ := if q.label (FreeMonoid.of 0 * FreeMonoid.of 0) = some 0 then 0 else 1
      let mR : ℕ := if q.label (FreeMonoid.of 1 * FreeMonoid.of 1) = some 1 then 1 else 0
      ⟨2 * mL + mR, by dsimp [mL, mR]; split_ifs <;> omega⟩
    else
      if q.label (FreeMonoid.of 0 * FreeMonoid.of 1) = some 1 then 5 else 4
  else
    if q.label (FreeMonoid.of 1) = some 1 then
      let mL : ℕ := if q.label (FreeMonoid.of 0 * FreeMonoid.of 0) = some 0 then 0 else 1
      let mR : ℕ := if q.label (FreeMonoid.of 1 * FreeMonoid.of 1) = some 1 then 1 else 0
      ⟨8 + 2 * mL + mR, by dsimp [mL, mR]; split_ifs <;> omega⟩
    else
      if q.label (FreeMonoid.of 0 * FreeMonoid.of 1) = some 1 then 6 else 7

private lemma ex423Decode_pat (idx : Fin 12) : ex423Decode (ex423Pat idx) = idx := by
  fin_cases idx <;> rfl

private lemma mkEx423Pat_ofChildren_eq (b m₀ mL mR : Fin 2) :
    TreePattern.ofChildren b (fun j ↦ (mkEx423Pat b m₀ mL mR).label (1 * FreeMonoid.of j)) =
      (ex423Atom b m₀).1 := by
  refine TreePattern.ext_deltaLe fun x hx ↦ ?_
  rcases (mem_deltaLe.mp hx).lt_or_eq with hlt | heq
  · rw [wordLen_eq_zero_iff.mp (by omega : wordLen x = 0), TreePattern.label_one,
      TreePattern.label_one, TreePattern.ofChildren_root, (ex423Atom b m₀).2]
  · obtain ⟨v, j, rfl, hlen⟩ := exists_eq_mul_of_wordLen_succ' (by omega : wordLen x = 0 + 1)
    have hv1 : v = 1 := wordLen_eq_zero_iff.mp hlen
    subst hv1
    rw [one_mul, TreePattern.ofChildren_of, ex423Atom, TreePattern.ofChildren_of]
    rfl

private lemma isPotentialPattern_mkEx423Pat (b m₀ mL mR : Fin 2) :
    IsPotentialPattern ex423TreeProbs (mkEx423Pat b m₀ mL mR) := by
  rw [isPotentialPattern_iff_forall_deltaLt, deltaLt_two_eq]
  intro g hg c hc
  simp only [Finset.mem_cons, Finset.mem_map, Finset.mem_univ,
    Function.Embedding.coeFn_mk, true_and] at hg
  rcases hg with rfl | ⟨i, rfl⟩
  · have hrc : c = b := by
      have h1 : (mkEx423Pat b m₀ mL mR).label 1 = some b := rfl
      rw [hc, Option.some.injEq] at h1; exact h1
    subst hrc
    refine (ex423TreeProbs_ne_zero_iff c _).mpr
      ⟨m₀, Subtype.ext (mkEx423Pat_ofChildren_eq c m₀ mL mR)⟩
  · refine (ex423TreeProbs_ne_zero_iff c _).mpr ⟨if i = 0 then mL else mR, Subtype.ext ?_⟩
    refine TreePattern.ext_deltaLe fun x hx ↦ ?_
    rcases (mem_deltaLe.mp hx).lt_or_eq with hlt | heq
    · rw [wordLen_eq_zero_iff.mp (by omega : wordLen x = 0), TreePattern.label_one,
        TreePattern.label_one, TreePattern.ofChildren_root, (ex423Atom c _).2]
    · obtain ⟨v, j, rfl, hlen⟩ := exists_eq_mul_of_wordLen_succ' (by omega : wordLen x = 0 + 1)
      have hv1 : v = 1 := wordLen_eq_zero_iff.mp hlen
      subst hv1
      rw [one_mul, TreePattern.ofChildren_of, ex423Atom, TreePattern.ofChildren_of]
      have hlab : (mkEx423Pat b m₀ mL mR).label (FreeMonoid.of i) = ex423AtomChildren b m₀ i := rfl
      rw [hlab] at hc
      change _ = match ex423AtomChildren b m₀ i with
        | none => none
        | some c' => ex423AtomChildren c' (if i = 0 then mL else mR) j
      rw [hc]

private lemma ex423AtomChildren_zero_isSome (b m₀ : Fin 2) :
    ∃ c₀ : Fin 2, ex423AtomChildren b m₀ 0 = some c₀ := by
  fin_cases b <;> fin_cases m₀ <;> simp [ex423AtomChildren]

private lemma mkEx423Pat_cfgToFin (b m₀ mL mR : Fin 2) :
    ex423Pat (ex423CfgToFin (b, m₀, mL, mR)) = mkEx423Pat b m₀ mL mR := by
  refine TreePattern.ext_deltaLe fun g hg ↦ ?_
  have hle : wordLen g ≤ 2 := mem_deltaLe.mp hg
  rcases Nat.eq_zero_or_pos (wordLen g) with h0 | hpos
  · rw [wordLen_eq_zero_iff.mp h0]
    fin_cases b <;> fin_cases m₀ <;> fin_cases mL <;> fin_cases mR <;> rfl
  · rcases eq_or_lt_of_le hle with h2 | h1
    · obtain ⟨v, j, rfl, hlen⟩ := exists_eq_mul_of_wordLen_succ' h2
      obtain ⟨w, i, rfl, hlen'⟩ := exists_eq_mul_of_wordLen_succ' hlen
      have hw1 : w = 1 := wordLen_eq_zero_iff.mp hlen'
      subst hw1
      rw [one_mul]
      fin_cases b <;> fin_cases m₀ <;> fin_cases mL <;> fin_cases mR <;>
        fin_cases i <;> fin_cases j <;> rfl
    · obtain ⟨v, i, rfl, hlen⟩ := exists_eq_mul_of_wordLen_succ' (by omega : wordLen g = 0 + 1)
      have hv1 : v = 1 := wordLen_eq_zero_iff.mp hlen
      subst hv1
      rw [one_mul]
      fin_cases b <;> fin_cases m₀ <;> fin_cases mL <;> fin_cases mR <;> fin_cases i <;> rfl

private lemma ex423Pat_surj (η : PotentialPattern ex423TreeProbs 2) :
    ∃ idx : Fin 12, η.1 = ex423Pat idx := by
  have hη := (isPotentialPattern_iff_forall_deltaLt ex423TreeProbs η.1).mp η.2
  have h1 := hη 1 (mem_deltaLt.mpr (by simp)) η.1.root (TreePattern.label_one _)
  obtain ⟨m₀, hm₀⟩ := (ex423TreeProbs_ne_zero_iff _ _).mp h1
  have hch1 (i : Fin 2) : η.1.label (FreeMonoid.of i) = ex423AtomChildren η.1.root m₀ i := by
    have hi := congrArg (fun q : RootedOnePattern 2 (Fin 2) η.1.root ↦
      q.1.label (FreeMonoid.of i)) hm₀
    simpa [ex423Atom, TreePattern.ofChildren_of] using hi.symm
  obtain ⟨c₀, hc₀⟩ := ex423AtomChildren_zero_isSome η.1.root m₀
  have h0lab : η.1.label (FreeMonoid.of 0) = some c₀ := (hch1 0).trans hc₀
  have h0 := hη (FreeMonoid.of 0) (mem_deltaLt.mpr (by simp)) c₀ h0lab
  obtain ⟨mL, hmL⟩ := (ex423TreeProbs_ne_zero_iff _ _).mp h0
  have hchL (j : Fin 2) : η.1.label (FreeMonoid.of 0 * FreeMonoid.of j) =
      ex423AtomChildren c₀ mL j := by
    have hj := congrArg (fun q : RootedOnePattern 2 (Fin 2) c₀ ↦ q.1.label (FreeMonoid.of j)) hmL
    simpa [ex423Atom, TreePattern.ofChildren_of] using hj.symm
  have hR_ex : ∃ mR : Fin 2, ∀ j : Fin 2,
      η.1.label (FreeMonoid.of 1 * FreeMonoid.of j) =
        match ex423AtomChildren η.1.root m₀ 1 with
        | none => none
        | some c₁ => ex423AtomChildren c₁ mR j := by
    cases hc₁ : ex423AtomChildren η.1.root m₀ 1 with
    | none =>
      refine ⟨0, fun j ↦ ?_⟩
      cases hj : η.1.label (FreeMonoid.of 1 * FreeMonoid.of j) with
      | none => rfl
      | some d =>
        have hcl := η.1.prefix_closed (FreeMonoid.of 1) j (by simp [hj])
        rw [(hch1 1).trans hc₁] at hcl; simp at hcl
    | some c₁ =>
      have h1' := hη (FreeMonoid.of 1) (mem_deltaLt.mpr (by simp)) c₁ ((hch1 1).trans hc₁)
      obtain ⟨mR, hmR⟩ := (ex423TreeProbs_ne_zero_iff _ _).mp h1'
      refine ⟨mR, fun j ↦ ?_⟩
      have hj := congrArg (fun q : RootedOnePattern 2 (Fin 2) c₁ ↦ q.1.label (FreeMonoid.of j)) hmR
      simpa [ex423Atom, TreePattern.ofChildren_of] using hj.symm
  obtain ⟨mR, hchR⟩ := hR_ex
  refine ⟨ex423CfgToFin (η.1.root, m₀, mL, mR), ?_⟩
  rw [mkEx423Pat_cfgToFin]
  refine TreePattern.ext_deltaLe fun g hg ↦ ?_
  have hle : wordLen g ≤ 2 := mem_deltaLe.mp hg
  rcases Nat.eq_zero_or_pos (wordLen g) with h0' | hpos
  · rw [wordLen_eq_zero_iff.mp h0', TreePattern.label_one]
    rfl
  · rcases eq_or_lt_of_le hle with h2 | h1'
    · obtain ⟨v, j, rfl, hlen⟩ := exists_eq_mul_of_wordLen_succ' h2
      obtain ⟨w, i, rfl, hlen'⟩ := exists_eq_mul_of_wordLen_succ' hlen
      have hw1 : w = 1 := wordLen_eq_zero_iff.mp hlen'
      subst hw1
      rw [one_mul]
      change η.1.label (FreeMonoid.of i * FreeMonoid.of j) =
        match ex423AtomChildren η.1.root m₀ i with
        | none => none
        | some c => ex423AtomChildren c (if i = 0 then mL else mR) j
      fin_cases i
      · change η.1.label (FreeMonoid.of 0 * FreeMonoid.of j) =
          match ex423AtomChildren η.1.root m₀ 0 with
          | none => none
          | some c => ex423AtomChildren c (if (0 : Fin 2) = 0 then mL else mR) j
        simp only [↓reduceIte, hc₀]
        exact hchL j
      · change η.1.label (FreeMonoid.of 1 * FreeMonoid.of j) =
          match ex423AtomChildren η.1.root m₀ 1 with
          | none => none
          | some c => ex423AtomChildren c (if (1 : Fin 2) = 0 then mL else mR) j
        simp only [Fin.reduceEq, ↓reduceIte]
        exact hchR j
    · obtain ⟨v, i, rfl, hlen⟩ := exists_eq_mul_of_wordLen_succ' (by omega : wordLen g = 0 + 1)
      have hv1 : v = 1 := wordLen_eq_zero_iff.mp hlen
      subst hv1
      rw [one_mul]
      exact hch1 i

/-- Canonical bijection `Fin 12 ≃ PotentialPattern ex423TreeProbs 2` ordering the twelve potential
`2`-patterns `\mathbf{b}_1, \dots, \mathbf{b}_{12}` of Subsection 4.2.3 (Figures 5–6). -/
def ex423Pot2Equiv : Fin 12 ≃ PotentialPattern ex423TreeProbs 2 where
  toFun idx := ⟨ex423Pat idx, isPotentialPattern_mkEx423Pat _ _ _ _⟩
  invFun η := ex423Decode η.1
  left_inv idx := ex423Decode_pat idx
  right_inv η := by
    obtain ⟨idx, hidx⟩ := ex423Pat_surj η
    apply Subtype.ext
    change ex423Pat (ex423Decode η.1) = η.1
    rw [hidx, ex423Decode_pat]

/-- The two-type `2`-tree model `ex423TreeProbs` has exactly `12` potential `2`-patterns. -/
theorem card_potentialPattern_ex423_two : Fintype.card (PotentialPattern ex423TreeProbs 2) = 12 :=
  (Fintype.card_congr ex423Pot2Equiv.symm).trans (Fintype.card_fin 12)

private lemma patternOccurProb_mkEx423Pat (b m₀ mL mR : Fin 2) :
    (patternOccurProb ex423TreeProbs (mkEx423Pat b m₀ mL mR)).toReal =
      (ex423BaseProbs b m₀).toReal *
        ((match ex423AtomChildren b m₀ 0 with
          | none => 1
          | some c₀ => (ex423BaseProbs c₀ mL).toReal) *
         (match ex423AtomChildren b m₀ 1 with
          | none => 1
          | some c₁ => (ex423BaseProbs c₁ mR).toReal)) := by
  have hsub0 (c₀ : Fin 2) (hc₀ : ex423AtomChildren b m₀ 0 = some c₀) :
      TreePattern.ofChildren c₀
          (fun j ↦ (mkEx423Pat b m₀ mL mR).label (FreeMonoid.of 0 * FreeMonoid.of j)) =
        (ex423Atom c₀ mL).1 := by
    refine TreePattern.ext_deltaLe fun x hx ↦ ?_
    rcases (mem_deltaLe.mp hx).lt_or_eq with hlt | heq
    · rw [wordLen_eq_zero_iff.mp (by omega : wordLen x = 0), TreePattern.label_one,
        TreePattern.label_one, TreePattern.ofChildren_root, (ex423Atom c₀ mL).2]
    · obtain ⟨v, j, rfl, hlen⟩ := exists_eq_mul_of_wordLen_succ' (by omega : wordLen x = 0 + 1)
      have hv1 : v = 1 := wordLen_eq_zero_iff.mp hlen
      subst hv1
      rw [one_mul, TreePattern.ofChildren_of, ex423Atom, TreePattern.ofChildren_of]
      change (match ex423AtomChildren b m₀ 0 with
        | none => none | some c => ex423AtomChildren c mL j) = ex423AtomChildren c₀ mL j
      rw [hc₀]
  have hsub1 (c₁ : Fin 2) (hc₁ : ex423AtomChildren b m₀ 1 = some c₁) :
      TreePattern.ofChildren c₁
          (fun j ↦ (mkEx423Pat b m₀ mL mR).label (FreeMonoid.of 1 * FreeMonoid.of j)) =
        (ex423Atom c₁ mR).1 := by
    refine TreePattern.ext_deltaLe fun x hx ↦ ?_
    rcases (mem_deltaLe.mp hx).lt_or_eq with hlt | heq
    · rw [wordLen_eq_zero_iff.mp (by omega : wordLen x = 0), TreePattern.label_one,
        TreePattern.label_one, TreePattern.ofChildren_root, (ex423Atom c₁ mR).2]
    · obtain ⟨v, j, rfl, hlen⟩ := exists_eq_mul_of_wordLen_succ' (by omega : wordLen x = 0 + 1)
      have hv1 : v = 1 := wordLen_eq_zero_iff.mp hlen
      subst hv1
      rw [one_mul, TreePattern.ofChildren_of, ex423Atom, TreePattern.ofChildren_of]
      change (match ex423AtomChildren b m₀ 1 with
        | none => none | some c => ex423AtomChildren c mR j) = ex423AtomChildren c₁ mR j
      rw [hc₁]
  have hlab1 : (mkEx423Pat b m₀ mL mR).label 1 = some b := rfl
  have hlab (i : Fin 2) :
      (mkEx423Pat b m₀ mL mR).label (FreeMonoid.of i) = ex423AtomChildren b m₀ i := rfl
  rw [patternOccurProb_eq_prod, deltaLt_two_eq, Finset.prod_cons,
    Finset.prod_map, Fin.prod_univ_two, ENNReal.toReal_mul, ENNReal.toReal_mul]
  simp only [Function.Embedding.coeFn_mk]
  rw [hlab1, hlab 0, hlab 1]
  dsimp only
  congr 1
  · rw [show (⟨TreePattern.ofChildren b _, _⟩ : RootedOnePattern 2 (Fin 2) b) =
        ex423Atom b m₀ from Subtype.ext (mkEx423Pat_ofChildren_eq b m₀ mL mR),
      ex423TreeProbs_atom]
  · congr 1
    · cases hc₀ : ex423AtomChildren b m₀ 0 with
      | none => simp
      | some c₀ =>
        dsimp only
        rw [show (⟨TreePattern.ofChildren c₀ _, _⟩ : RootedOnePattern 2 (Fin 2) c₀) =
            ex423Atom c₀ mL from Subtype.ext (hsub0 c₀ hc₀), ex423TreeProbs_atom]
    · cases hc₁ : ex423AtomChildren b m₀ 1 with
      | none => simp
      | some c₁ =>
        dsimp only
        rw [show (⟨TreePattern.ofChildren c₁ _, _⟩ : RootedOnePattern 2 (Fin 2) c₁) =
            ex423Atom c₁ mR from Subtype.ext (hsub1 c₁ hc₁), ex423TreeProbs_atom]

/-- Exact occurrence probabilities
`(1/18, 1/18, 1/9, 1/9, 1/3, 1/3, 1/6, 1/3, 1/12, 1/12, 1/6, 1/6)`
of the twelve potential `2`-patterns `ex423Pat idx` matching Figures 5 and 6 (`arXiv:2501.01091v1`).
-/
theorem patternOccurProb_ex423Pat (idx : Fin 12) :
    (patternOccurProb ex423TreeProbs (ex423Pat idx)).toReal =
      (![1 / 18, 1 / 18, 1 / 9, 1 / 9, 1 / 3, 1 / 3,
        1 / 6, 1 / 3, 1 / 12, 1 / 12, 1 / 6, 1 / 6] : Fin 12 → ℝ) idx := by
  obtain ⟨h00, h01, h10, h11⟩ := ex423BaseProbs_toReal_values
  fin_cases idx <;> dsimp only [ex423Pat, ex423PatCfg] <;>
    rw [patternOccurProb_mkEx423Pat] <;>
    norm_num [ex423AtomChildren, h00, h01, h10, h11]

private def ex423OneProb (b : Fin 2) (c : Fin 2 → Option (Fin 2)) : ℝ :=
  if c = ex423AtomChildren b 0 then (ex423BaseProbs b 0).toReal
  else if c = ex423AtomChildren b 1 then (ex423BaseProbs b 1).toReal
  else 0

private lemma ex423TreeProbs_ofChildren_toReal (b : Fin 2) (c : Fin 2 → Option (Fin 2)) :
    (ex423TreeProbs b ⟨TreePattern.ofChildren b c, TreePattern.ofChildren_root b c⟩).toReal =
      ex423OneProb b c := by
  have hne : ex423AtomChildren b 0 ≠ ex423AtomChildren b 1 := fun h ↦ by
    fin_cases b
    · have h0 := congrFun h 0; simp [ex423AtomChildren] at h0
    · have h1 := congrFun h 1; simp [ex423AtomChildren] at h1
  by_cases h0 : c = ex423AtomChildren b 0
  · have hq : (⟨TreePattern.ofChildren b c, TreePattern.ofChildren_root b c⟩ :
        RootedOnePattern 2 (Fin 2) b) = ex423Atom b 0 := by
      subst h0; rfl
    rw [hq, ex423TreeProbs_atom, ex423OneProb, ite_eq_left h0]
  · by_cases h1 : c = ex423AtomChildren b 1
    · have hq : (⟨TreePattern.ofChildren b c, TreePattern.ofChildren_root b c⟩ :
          RootedOnePattern 2 (Fin 2) b) = ex423Atom b 1 := by
        subst h1; rfl
      rw [hq, ex423TreeProbs_atom, ex423OneProb, ite_eq_right (by rw [h1]; exact hne.symm),
        ite_eq_left h1]
    · have hzero : ex423TreeProbs b
          ⟨TreePattern.ofChildren b c, TreePattern.ofChildren_root b c⟩ = 0 := by
        by_contra hnz
        obtain ⟨m, hm⟩ := (ex423TreeProbs_ne_zero_iff b _).mp hnz
        have hc : c = ex423AtomChildren b m := funext fun j ↦ by
          have hj := congrArg (fun q : RootedOnePattern 2 (Fin 2) b ↦
            q.1.label (FreeMonoid.of j)) hm
          simpa [ex423Atom, TreePattern.ofChildren_of] using hj.symm
        fin_cases m
        · exact h0 hc
        · exact h1 hc
      rw [hzero, ENNReal.toReal_zero, ex423OneProb, ite_eq_right h0, ite_eq_right h1]

private def ex423GroupTerm (r₀ : Option (Fin 2)) (c₀ c₁ : Option (Fin 2))
    (q₂ : TreePattern 2 2 (Fin 2)) : ℝ :=
  if (r₀ = some q₂.root ∧ c₀ = q₂.label (FreeMonoid.of 0) ∧
      c₁ = q₂.label (FreeMonoid.of 1)) ∧
     ((c₀ = none → q₂.label (FreeMonoid.of 0 * FreeMonoid.of 0) = none ∧
        q₂.label (FreeMonoid.of 0 * FreeMonoid.of 1) = none) ∧
      (c₁ = none → q₂.label (FreeMonoid.of 1 * FreeMonoid.of 0) = none ∧
        q₂.label (FreeMonoid.of 1 * FreeMonoid.of 1) = none)) then
    (match c₀ with
      | none => 1
      | some b => ex423OneProb b (fun l ↦ q₂.label (FreeMonoid.of 0 * FreeMonoid.of l))) *
    (match c₁ with
      | none => 1
      | some b => ex423OneProb b (fun l ↦ q₂.label (FreeMonoid.of 1 * FreeMonoid.of l)))
  else 0

private def ex423GroupIdx : Fin 4 → Fin 2 × Fin 2
  | 0 => (0, 0) | 1 => (0, 1) | 2 => (1, 0) | 3 => (1, 1)

private def ex423LeftGroup' : Fin 12 → Fin 4
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 3
  | 6 => 0 | 7 => 1 | 8 => 0 | 9 => 0 | 10 => 1 | 11 => 1

private def ex423RightGroup' : Fin 12 → Option (Fin 4)
  | 0 => some 2 | 1 => some 3 | 2 => some 2 | 3 => some 3
  | 8 => some 2 | 9 => some 3 | 10 => some 2 | 11 => some 3
  | _ => none

private def ex423AtomRow' : Fin 4 → Fin 12 → ℝ
  | 0 => ![1 / 6, 1 / 6, 1 / 3, 1 / 3, 0, 0, 0, 0, 0, 0, 0, 0]
  | 1 => ![0, 0, 0, 0, 1 / 2, 1 / 2, 0, 0, 0, 0, 0, 0]
  | 2 => ![0, 0, 0, 0, 0, 0, 1 / 3, 2 / 3, 0, 0, 0, 0]
  | 3 => ![0, 0, 0, 0, 0, 0, 0, 0, 1 / 6, 1 / 6, 1 / 3, 1 / 3]

private lemma mkEx423Pat_label_of (b m₀ mL mR i : Fin 2) :
    (mkEx423Pat b m₀ mL mR).label (FreeMonoid.of i) = ex423AtomChildren b m₀ i := rfl

private lemma mkEx423Pat_label_of_zero_mul (b m₀ mL mR j : Fin 2) :
    (mkEx423Pat b m₀ mL mR).label (FreeMonoid.of 0 * FreeMonoid.of j) =
      match ex423AtomChildren b m₀ 0 with
      | none => none
      | some c => ex423AtomChildren c mL j := rfl

private lemma mkEx423Pat_label_of_one_mul (b m₀ mL mR j : Fin 2) :
    (mkEx423Pat b m₀ mL mR).label (FreeMonoid.of 1 * FreeMonoid.of j) =
      match ex423AtomChildren b m₀ 1 with
      | none => none
      | some c => ex423AtomChildren c mR j := rfl

private lemma ex423GroupTerm_pat_eq (g : Fin 4) (j : Fin 12) :
    ex423GroupTerm (some (ex423GroupIdx g).1)
      (ex423AtomChildren (ex423GroupIdx g).1 (ex423GroupIdx g).2 0)
      (ex423AtomChildren (ex423GroupIdx g).1 (ex423GroupIdx g).2 1)
      (ex423Pat j) = ex423AtomRow' g j := by
  obtain ⟨h00, h01, h10, h11⟩ := ex423BaseProbs_toReal_values
  have h_oneProb_00 : ex423OneProb 0 (fun l ↦ ![some 0, some 1] l) = 1 / 3 := by
    simp [ex423OneProb, show (fun l : Fin 2 ↦ ![some 0, some 1] l) = ex423AtomChildren 0 0 from rfl,
      h00]
  have h_oneProb_01 : ex423OneProb 0 (fun l ↦ ![some 1, none] l) = 2 / 3 := by
    have hne : (fun l : Fin 2 ↦ (![some 1, none] : Fin 2 → Option (Fin 2)) l) ≠
        ex423AtomChildren 0 0 := fun h ↦ by
      have := congrFun h 0; simp [ex423AtomChildren] at this
    rw [ex423OneProb, ite_eq_right hne,
      ite_eq_left (show (fun l : Fin 2 ↦ (![some 1, none] : Fin 2 → Option (Fin 2)) l) =
        ex423AtomChildren 0 1 from rfl), h01]
  have h_oneProb_10 : ex423OneProb 1 (fun l ↦ ![some 0, none] l) = 1 / 2 := by
    simp [ex423OneProb, show (fun l : Fin 2 ↦ ![some 0, none] l) = ex423AtomChildren 1 0 from rfl,
      h10]
  have h_oneProb_11 : ex423OneProb 1 (fun l ↦ ![some 0, some 1] l) = 1 / 2 := by
    have hne : (fun l : Fin 2 ↦ (![some 0, some 1] : Fin 2 → Option (Fin 2)) l) ≠
        ex423AtomChildren 1 0 := fun h ↦ by
      have := congrFun h 1; simp [ex423AtomChildren] at this
    rw [ex423OneProb, ite_eq_right hne,
      ite_eq_left (show (fun l : Fin 2 ↦ (![some 0, some 1] : Fin 2 → Option (Fin 2)) l) =
        ex423AtomChildren 1 1 from rfl), h11]
  fin_cases g <;> fin_cases j <;>
    simp only [ex423GroupTerm, ex423GroupIdx, ex423Pat, ex423PatCfg,
      mkEx423Pat_root, mkEx423Pat_label_of, mkEx423Pat_label_of_zero_mul,
      mkEx423Pat_label_of_one_mul, ex423AtomChildren, ex423AtomRow',
      Matrix.cons_val_zero, Matrix.cons_val_one]
  all_goals
    first
    | (rw [ite_eq_left (by decide)];
       norm_num [h_oneProb_00, h_oneProb_01, h_oneProb_10, h_oneProb_11])
    | (rw [ite_eq_right (by decide)]; norm_num)

private lemma ex423Pot2Equiv_coe (i : Fin 12) : (ex423Pot2Equiv i).1 = ex423Pat i := rfl

/-- Reindexing the offspring mean matrix of the induced `1`-spread model over
`PotentialPattern ex423TreeProbs 2` along `ex423Pot2Equiv` yields `ex423Mean`. -/
theorem offspringMeanMatrix_ex423_induced_eq :
    Matrix.reindex ex423Pot2Equiv.symm ex423Pot2Equiv.symm
      (offspringMeanMatrix (fun _ ↦ inducedChoicePMF ex423TreeProbs 2)
        (inducedSpreadOffspring ex423TreeProbs 2 (by omega))) = ex423Mean := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  rw [offspringMeanMatrix_induced_apply, Fin.sum_univ_two]
  have hdir (dir : Fin 2) (q₁ q₂ : TreePattern 2 2 (Fin 2)) :
      (if (∀ g ∈ deltaLt 2 2, q₁.label (FreeMonoid.of dir * g) = q₂.label g) ∧
          (∀ v ∈ sigmaShell 2 1, q₁.label (FreeMonoid.of dir * v) = none →
            ∀ l : Fin 2, q₂.label (v * FreeMonoid.of l) = none) then
        ∏ v ∈ sigmaShell 2 1,
          match q₁.label (FreeMonoid.of dir * v) with
          | none => 1
          | some b => (ex423TreeProbs b ⟨TreePattern.ofChildren b
              (fun l ↦ q₂.label (v * FreeMonoid.of l)), TreePattern.ofChildren_root _ _⟩).toReal
      else 0) =
        ex423GroupTerm (q₁.label (FreeMonoid.of dir))
          (q₁.label (FreeMonoid.of dir * FreeMonoid.of 0))
          (q₁.label (FreeMonoid.of dir * FreeMonoid.of 1)) q₂ := by
    have hcond :
        ((∀ g ∈ deltaLt 2 2, q₁.label (FreeMonoid.of dir * g) = q₂.label g) ∧
          (∀ v ∈ sigmaShell 2 1, q₁.label (FreeMonoid.of dir * v) = none →
            ∀ l : Fin 2, q₂.label (v * FreeMonoid.of l) = none)) ↔
        ((q₁.label (FreeMonoid.of dir) = some q₂.root ∧
          q₁.label (FreeMonoid.of dir * FreeMonoid.of 0) = q₂.label (FreeMonoid.of 0) ∧
          q₁.label (FreeMonoid.of dir * FreeMonoid.of 1) = q₂.label (FreeMonoid.of 1)) ∧
         ((q₁.label (FreeMonoid.of dir * FreeMonoid.of 0) = none →
            q₂.label (FreeMonoid.of 0 * FreeMonoid.of 0) = none ∧
            q₂.label (FreeMonoid.of 0 * FreeMonoid.of 1) = none) ∧
          (q₁.label (FreeMonoid.of dir * FreeMonoid.of 1) = none →
            q₂.label (FreeMonoid.of 1 * FreeMonoid.of 0) = none ∧
            q₂.label (FreeMonoid.of 1 * FreeMonoid.of 1) = none))) := by
      rw [deltaLt_two_eq, sigmaShell_one_eq]
      simp only [Finset.mem_cons, Finset.mem_map, Finset.mem_univ,
        Function.Embedding.coeFn_mk, true_and]
      refine ⟨fun ⟨hg, hv⟩ ↦ ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, fun ⟨⟨h0, h1, h2⟩, hL, hR⟩ ↦ ⟨?_, ?_⟩⟩
      · simpa [TreePattern.label_one] using hg 1 (Or.inl rfl)
      · exact hg (FreeMonoid.of 0) (Or.inr ⟨0, rfl⟩)
      · exact hg (FreeMonoid.of 1) (Or.inr ⟨1, rfl⟩)
      · intro hnone
        exact ⟨hv (FreeMonoid.of 0) ⟨0, rfl⟩ hnone 0, hv (FreeMonoid.of 0) ⟨0, rfl⟩ hnone 1⟩
      · intro hnone
        exact ⟨hv (FreeMonoid.of 1) ⟨1, rfl⟩ hnone 0, hv (FreeMonoid.of 1) ⟨1, rfl⟩ hnone 1⟩
      · rintro g (rfl | ⟨k, rfl⟩)
        · simpa [TreePattern.label_one] using h0
        · fin_cases k <;> assumption
      · rintro v ⟨k, rfl⟩ hnone j
        fin_cases k <;> fin_cases j <;> dsimp only [Fin.isValue] at * <;> simp_all
    have hprod :
        (∏ v ∈ sigmaShell 2 1, match q₁.label (FreeMonoid.of dir * v) with
          | none => 1
          | some b => (ex423TreeProbs b ⟨TreePattern.ofChildren b
              (fun l ↦ q₂.label (v * FreeMonoid.of l)), TreePattern.ofChildren_root _ _⟩).toReal) =
        (match q₁.label (FreeMonoid.of dir * FreeMonoid.of 0) with
          | none => 1
          | some b => ex423OneProb b (fun l ↦ q₂.label (FreeMonoid.of 0 * FreeMonoid.of l))) *
        (match q₁.label (FreeMonoid.of dir * FreeMonoid.of 1) with
          | none => 1
          | some b => ex423OneProb b (fun l ↦ q₂.label (FreeMonoid.of 1 * FreeMonoid.of l))) := by
      rw [sigmaShell_one_eq, Finset.prod_map, Fin.prod_univ_two]
      simp only [Function.Embedding.coeFn_mk]
      congr 1 <;> cases q₁.label _ <;> simp [ex423TreeProbs_ofChildren_toReal]
    dsimp only [ex423GroupTerm]
    by_cases hc :
        (∀ g ∈ deltaLt 2 2, q₁.label (FreeMonoid.of dir * g) = q₂.label g) ∧
          (∀ v ∈ sigmaShell 2 1, q₁.label (FreeMonoid.of dir * v) = none →
            ∀ l : Fin 2, q₂.label (v * FreeMonoid.of l) = none)
    · have hc' := hcond.mp hc
      rw [ite_eq_left hc, ite_eq_left hc', hprod]
    · have hc' : ¬ ((q₁.label (FreeMonoid.of dir) = some q₂.root ∧
          q₁.label (FreeMonoid.of dir * FreeMonoid.of 0) = q₂.label (FreeMonoid.of 0) ∧
          q₁.label (FreeMonoid.of dir * FreeMonoid.of 1) = q₂.label (FreeMonoid.of 1)) ∧
         ((q₁.label (FreeMonoid.of dir * FreeMonoid.of 0) = none →
            q₂.label (FreeMonoid.of 0 * FreeMonoid.of 0) = none ∧
            q₂.label (FreeMonoid.of 0 * FreeMonoid.of 1) = none) ∧
          (q₁.label (FreeMonoid.of dir * FreeMonoid.of 1) = none →
            q₂.label (FreeMonoid.of 1 * FreeMonoid.of 0) = none ∧
            q₂.label (FreeMonoid.of 1 * FreeMonoid.of 1) = none))) :=
        fun h' ↦ hc (hcond.mpr h')
      rw [ite_eq_right hc, ite_eq_right hc']
  simp only [ex423Pot2Equiv_coe, show (2 - 1 : ℕ) = 1 from rfl]
  trans (ex423GroupTerm ((ex423Pat i).label (FreeMonoid.of 0))
      ((ex423Pat i).label (FreeMonoid.of 0 * FreeMonoid.of 0))
      ((ex423Pat i).label (FreeMonoid.of 0 * FreeMonoid.of 1)) (ex423Pat j) +
    ex423GroupTerm ((ex423Pat i).label (FreeMonoid.of 1))
      ((ex423Pat i).label (FreeMonoid.of 1 * FreeMonoid.of 0))
      ((ex423Pat i).label (FreeMonoid.of 1 * FreeMonoid.of 1)) (ex423Pat j))
  · congr 1 <;>
      [convert hdir 0 (ex423Pat i) (ex423Pat j); convert hdir 1 (ex423Pat i) (ex423Pat j)] <;>
      cases (ex423Pat i).label _ <;> rfl
  have hL :
      ex423GroupTerm ((ex423Pat i).label (FreeMonoid.of 0))
        ((ex423Pat i).label (FreeMonoid.of 0 * FreeMonoid.of 0))
        ((ex423Pat i).label (FreeMonoid.of 0 * FreeMonoid.of 1)) (ex423Pat j) =
      ex423AtomRow' (ex423LeftGroup' i) j := by
    rw [← ex423GroupTerm_pat_eq (ex423LeftGroup' i) j]
    fin_cases i <;> rfl
  have hR :
      ex423GroupTerm ((ex423Pat i).label (FreeMonoid.of 1))
        ((ex423Pat i).label (FreeMonoid.of 1 * FreeMonoid.of 0))
        ((ex423Pat i).label (FreeMonoid.of 1 * FreeMonoid.of 1)) (ex423Pat j) =
      match ex423RightGroup' i with
      | none => 0
      | some g => ex423AtomRow' g j := by
    fin_cases i <;> first
    | exact ex423GroupTerm_pat_eq 2 j
    | exact ex423GroupTerm_pat_eq 3 j
    | simp [ex423GroupTerm, ex423RightGroup', ex423Pat, ex423PatCfg, mkEx423Pat,
        ex423AtomChildren]
  rw [hL, hR]
  fin_cases i <;> fin_cases j <;>
    norm_num [ex423LeftGroup', ex423RightGroup', ex423AtomRow', ex423Mean_def]

/-- The `2`-block code `Φ^[2] : TreePattern 2 2 (Fin 2) → Fin 4` of Subsection 4.2.3
(`main.tex:1484-1488`): mapping `b₁, b₂, b₉, b₁₀ ↦ 0` (`a`), `b₃, b₄, b₁₁, b₁₂ ↦ 1` (`b`),
`b₅, b₈ ↦ 2` (`c`), and `b₆, b₇ ↦ 3` (`d`). -/
def ex423TreeCode (q : TreePattern 2 2 (Fin 2)) : Fin 4 :=
  if (q.label (FreeMonoid.of 1)).isSome then
    if q.label (FreeMonoid.of 0 * FreeMonoid.of 0) = some 0 then 0 else 1
  else
    if (q.label (FreeMonoid.of 0 * FreeMonoid.of 1)).isSome then 3 else 2

private lemma ex423TreeCode_pat (i : Fin 12) : ex423TreeCode (ex423Pat i) = ex423Code i := by
  fin_cases i <;> rfl

/-- Almost-sure survival of `treePop 2` under `randomTreeMeasure (PMF.pure b₀) ex423TreeProbs`
for any initial type `b₀ : Fin 2`. -/
theorem ex423TreeProbs_ae_surv (b₀ : Fin 2) :
    ∀ᵐ ω ∂(randomTreeMeasure (PMF.pure b₀) ex423TreeProbs),
      ∀ t : ℕ, ∃ b : Fin 2, 0 < treePop 2 t ω b := by
  refine ae_surv_treePop_of_pos_children ex423TreeProbs b₀ fun b q hq ↦ ?_
  obtain ⟨m, hm⟩ := (ex423TreeProbs_ne_zero_iff b q).mp hq
  refine ⟨0, ?_⟩
  rw [← hm]
  fin_cases b <;> fin_cases m <;> decide

/-- End-to-end random `2`-block projected limit theorem (`thm_random 1skb`) on
`randomTreeMeasure (PMF.pure b₀) ex423TreeProbs` for Subsection 4.2.3 (`k = 2`): for any initial
type `b₀ : Fin 2` and admissible window sequence `IsValidWindowSeq kseq`, the induced `2`-block
growth rate is `(5 + √145) / 12` (`≈ 1.4201325`) and the projected empirical window ratios
converge almost surely to `(√145 - 7) / 36`, `(√145 - 7) / 18`, `1 / 3`, and `(15 - √145) / 12`.
-/
theorem ex423_randomTree_kBlock_rates (b₀ : Fin 2) {kseq : ℕ → ℕ} (hk : IsValidWindowSeq kseq) :
    let μ := randomTreeMeasure (PMF.pure b₀) ex423TreeProbs
    let ρ : ℝ := (5 + Real.sqrt 145) / 12
    let u : Fin 4 → ℝ :=
      ![(Real.sqrt 145 - 7) / 36, (Real.sqrt 145 - 7) / 18, 1 / 3, (15 - Real.sqrt 145) / 12]
    (∃ Wk : RandomTreeSample 2 (Fin 2) → ℝ, Measurable Wk ∧ (∀ ω, 0 ≤ Wk ω) ∧
      (∀ᵐ ω ∂μ, ∀ a : Fin 4,
        Tendsto (fun n ↦ (inducedProjectedTreePop ex423TreeProbs 2 ex423TreeCode n ω a : ℝ) /
          ρ ^ n) atTop (𝓝 (u a * Wk ω))) ∧
      (∀ᵐ ω ∂μ, 0 < Wk ω)) ∧
    (∀ᵐ ω ∂μ, ∀ a : Fin 4,
      Tendsto (fun n ↦ inducedProjectedWindowRatio ex423TreeProbs 2 ex423TreeCode kseq a ω n)
        atTop (𝓝 (u a))) := by
  intro μ ρ u
  have hM := matrix_eq_reindex_of_reindex_symm ex423Pot2Equiv offspringMeanMatrix_ex423_induced_eq
  have hprim :
      (offspringMeanMatrix (fun _ ↦ inducedChoicePMF ex423TreeProbs 2)
        (inducedSpreadOffspring ex423TreeProbs 2 (by omega))).IsPrimitive := by
    rw [hM]; exact (isPrimitive_reindex_iff ex423Pot2Equiv ex423Mean).mpr ex423Mean_isPrimitive
  have hre := perronRoot_and_vec_reindex ex423Pot2Equiv ex423Mean_isPrimitive
    ex423Eigvec_properties.1 ex423Eigvec_properties.2.1
    (ex423Mean_perronRoot.1.symm ▸ ex423Eigvec_properties.2.2)
  have hρ_eq :
      (offspringMeanMatrix (fun _ ↦ inducedChoicePMF ex423TreeProbs 2)
        (inducedSpreadOffspring ex423TreeProbs 2 (by omega))).perronRoot = ρ := by
    rw [hM, hre.1, ex423Mean_perronRoot.1]
  have hρ_gt : 1 < (offspringMeanMatrix (fun _ ↦ inducedChoicePMF ex423TreeProbs 2)
      (inducedSpreadOffspring ex423TreeProbs 2 (by omega))).perronRoot := by
    have hlb : (1.420132 : ℝ) < ρ := by
      dsimp only [ρ]; rw [← ex423Mean_perronRoot.1]; exact ex423Mean_perronRoot.2.2.1
    rw [hρ_eq]; linarith
  have hwM : (fun η ↦ ex423Eigvec (ex423Pot2Equiv.symm η)) ᵥ*
      offspringMeanMatrix (fun _ ↦ inducedChoicePMF ex423TreeProbs 2)
        (inducedSpreadOffspring ex423TreeProbs 2 (by omega)) =
      (offspringMeanMatrix (fun _ ↦ inducedChoicePMF ex423TreeProbs 2)
        (inducedSpreadOffspring ex423TreeProbs 2 (by omega))).perronRoot •
        (fun η ↦ ex423Eigvec (ex423Pot2Equiv.symm η)) := by
    rw [hM]; exact hre.2.2.2
  have hu_eq (a : Fin 4) :
      ∑ η ∈ Finset.univ.filter
          (fun η : PotentialPattern ex423TreeProbs 2 ↦ ex423TreeCode η.1 = a),
        ex423Eigvec (ex423Pot2Equiv.symm η) = u a := by
    have hsum : (∑ η ∈ Finset.univ.filter
        (fun η : PotentialPattern ex423TreeProbs 2 ↦ ex423TreeCode η.1 = a),
          ex423Eigvec (ex423Pot2Equiv.symm η)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin 12 ↦ ex423Code i = a), ex423Eigvec i := by
      refine Finset.sum_bij (fun η _ ↦ ex423Pot2Equiv.symm η) (fun η hη ↦ ?_)
        (fun _ _ _ _ h ↦ ex423Pot2Equiv.symm.injective h)
        (fun i hi ↦ ⟨ex423Pot2Equiv i, ?_, ex423Pot2Equiv.symm_apply_apply i⟩)
        (fun _ _ ↦ rfl)
      · rw [Finset.mem_filter] at hη ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← ex423TreeCode_pat, show ex423Pat (ex423Pot2Equiv.symm η) =
          (ex423Pot2Equiv (ex423Pot2Equiv.symm η)).1 from rfl, ex423Pot2Equiv.apply_symm_apply]
        exact hη.2
      · rw [Finset.mem_filter] at hi ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        change ex423TreeCode (ex423Pat i) = a
        rw [ex423TreeCode_pat]; exact hi.2
    rw [hsum]
    fin_cases a
    · exact ex423_projected_rates.1
    · exact ex423_projected_rates.2.1
    · exact ex423_projected_rates.2.2.1
    · exact ex423_projected_rates.2.2.2
  have hmain := thm_random_oneSpread_kBlock_pure b₀ ex423TreeProbs (by omega) hprim hρ_gt
    hre.2.1 hre.2.2.1 hwM ex423TreeCode hk
  simp only [hρ_eq, hu_eq] at hmain
  obtain ⟨⟨Wk, hWkm, hWknn, hWklim, hWkpos⟩, hwin⟩ := hmain
  have hsurv := ex423TreeProbs_ae_surv b₀
  refine ⟨⟨Wk, hWkm, hWknn, hWklim, ?_⟩, ?_⟩
  · filter_upwards [hsurv, hWkpos] with ω hs hp; exact hp hs
  · filter_upwards [hsurv, hwin] with ω hs hw; exact hw hs

end Ex423Random

end Papers.arxiv_2501_01091
