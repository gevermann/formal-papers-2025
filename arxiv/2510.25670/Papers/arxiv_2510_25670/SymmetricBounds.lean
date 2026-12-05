module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phuc Tran, Nisheeth K. Vishnoi, Van H. Vu,
   "Spectral Perturbation Bounds for Low-Rank Approximation with Applications to Privacy",
   arXiv:2510.25670 (v1), https://arxiv.org/abs/2510.25670. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25670.SymmetricSplit

import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2510_25670.SegmentIntegrals

/-!
# Symmetric Indefinite Interaction-Aware Perturbation Bounds (Theorem 4.5)

This module formalizes the three-block resolvent decomposition, Lemma 4.6 (`\label{lemma: M_1f2}`),
Theorem 4.5 (`\label{main2.1}`), and a non-degenerate `4 × 4` witness from Sections 4–5 of
`arXiv:2510.25670v1`, building on `SymmetricSplit`:

1. `LemmaFourSixAndTheoremFourFive`: three-block spectral decomposition of the left vertical
   contour integral `M₁` (`lemma_symmContourM1_bound`), the interaction-aware symmetric spectral
   perturbation bound (`symm_interaction_perturbation_bound`), and its combined-log corollary
   (`symm_interaction_perturbation_combined_log_bound`).
2. `Witness`: non-degenerate `4 × 4` witness (`exists_symm_perturbation_witness`) jointly
   satisfying all hypotheses and conclusions of Theorems 4.1 and 4.5.

All results are proved under standard Lean axioms.
-/

public section

open scoped Matrix ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2510_25670

private lemma continuousOn_sum {ι α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β} {S : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma norm_ofReal_add_ofReal_mul_I (x y : ℝ) :
    ‖(x : ℂ) + (y : ℂ) * Complex.I‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]

private lemma norm_sq_ofReal_add_ofReal_mul_I_sub_ofReal (x y r : ℝ) :
    ‖(x : ℂ) + (y : ℂ) * Complex.I - (r : ℂ)‖ ^ 2 = (x - r) ^ 2 + y ^ 2 := by
  rw [show (x : ℂ) + (y : ℂ) * Complex.I - (r : ℂ) = ((x - r : ℝ) : ℂ) + (y : ℂ) * Complex.I by
    push_cast; ring, norm_ofReal_add_ofReal_mul_I, Real.sq_sqrt (by positivity)]

section LemmaFourSixAndTheoremFourFive

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

private noncomputable def symmThreeBlockTerm {A E : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n)))
    (a₀ : ℝ) (p₁ : Fin n × Fin n) (t : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  (((a₀ : ℂ) + (t : ℂ) * Complex.I) /
      ((((a₀ : ℂ) + (t : ℂ) * Complex.I) - (eigval hA p₁.1 : ℂ)) *
        (((a₀ : ℂ) + (t : ℂ) * Complex.I) - (eigval hA p₁.2 : ℂ)))) •
    toComplexMatrix (outerMatrix (u p₁.1) (u p₁.1) * E * outerMatrix (u p₁.2) (u p₁.2))

private lemma intervalIntegrable_symmThreeBlockSum {A E : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n)))
    {a₀ a₁ T : ℝ} (hT : 0 ≤ T)
    (hav_fr : ∀ z ∈ rectFrontierSet a₀ a₁ T, ∀ i : Fin n, z ≠ (eigval hA i : ℂ))
    (S : Finset (Fin n × Fin n)) :
    IntervalIntegrable (fun t : ℝ ↦ ‖∑ p₁ ∈ S, symmThreeBlockTerm hA (E := E) u a₀ p₁ t‖)
      MeasureTheory.volume (-T) T := by
  have hc : ContinuousOn (fun t : ℝ ↦ ∑ p₁ ∈ S, symmThreeBlockTerm hA (E := E) u a₀ p₁ t)
      (Set.Icc (-T) T) := continuousOn_sum _ fun p₁ _ ↦ ContinuousOn.smul
    ((by fun_prop : Continuous fun t : ℝ ↦ (a₀ : ℂ) + (t : ℂ) * Complex.I).continuousOn.div
      (((by fun_prop : Continuous _).continuousOn.sub continuousOn_const).mul
        ((by fun_prop : Continuous _).continuousOn.sub continuousOn_const))
      fun t ht ↦ mul_ne_zero (sub_ne_zero.mpr (hav_fr _ (mem_rectFrontierSet_left ht) p₁.1))
        (sub_ne_zero.mpr (hav_fr _ (mem_rectFrontierSet_left ht) p₁.2))) continuousOn_const
  exact (hc.norm.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable

private lemma symmContourM1_threeBlock_split {A E : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    {u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))} (hu : IsOrderedEigenbasis hA u)
    {a₀ a₁ T : ℝ} (hT : 0 < T) (havoid : ∀ i : Fin n, eigval hA i ≠ a₀ ∧ eigval hA i ≠ a₁)
    (r₁ : ℕ) :
    let P : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < r₁
    let Q : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ r₁ ≤ i.val
    symmContourM1 A E a₀ T ≤
      (∫ t : ℝ in (-T)..T, ‖∑ p₁ ∈ P ×ˢ P, symmThreeBlockTerm hA (E := E) u a₀ p₁ t‖) +
        (∫ t : ℝ in (-T)..T, ‖∑ p₁ ∈ Q ×ˢ Q, symmThreeBlockTerm hA (E := E) u a₀ p₁ t‖) +
        (∫ t : ℝ in (-T)..T,
          ‖∑ p₁ ∈ P ×ˢ Q ∪ Q ×ˢ P, symmThreeBlockTerm hA (E := E) u a₀ p₁ t‖) := by
  intro P Q
  have hav_fr := avoid_rectFrontierSet_of_ne hA hT havoid
  have hdisjPQ : Disjoint P Q := Finset.disjoint_left.mpr fun i hi hQ ↦
    absurd ((Finset.mem_filter.mp hi).2.trans_le (Finset.mem_filter.mp hQ).2) (lt_irrefl _)
  have hint := intervalIntegrable_symmThreeBlockSum (E := E) hA u hT.le hav_fr
  have hintL : IntervalIntegrable (fun t : ℝ ↦
      ‖((a₀ : ℂ) + (t : ℂ) * Complex.I) •
        (matResolvent (toComplexMatrix A) ((a₀ : ℂ) + (t : ℂ) * Complex.I) * toComplexMatrix E *
          matResolvent (toComplexMatrix A) ((a₀ : ℂ) + (t : ℂ) * Complex.I))‖)
      MeasureTheory.volume (-T) T :=
    ((continuousOn_resolventSandwichNorm hA E hav_fr).comp
      (by fun_prop : Continuous fun t : ℝ ↦ (a₀ : ℂ) + (t : ℂ) * Complex.I).continuousOn
      fun t ht ↦ mem_rectFrontierSet_left (by rwa [Set.uIcc_of_le (by linarith)] at ht))
      |>.intervalIntegrable
  rw [symmContourM1_def]
  have hmono := intervalIntegral.integral_mono_on (by linarith) hintL
    (((hint (P ×ˢ P)).add (hint (Q ×ˢ Q))).add (hint (P ×ˢ Q ∪ Q ×ˢ P))) fun t ht ↦ by
      have hexp : ((a₀ : ℂ) + (t : ℂ) * Complex.I) •
          (matResolvent (toComplexMatrix A) ((a₀ : ℂ) + (t : ℂ) * Complex.I) * toComplexMatrix E *
            matResolvent (toComplexMatrix A) ((a₀ : ℂ) + (t : ℂ) * Complex.I)) =
          ∑ p₁ ∈ (Finset.univ : Finset (Fin n × Fin n)),
            symmThreeBlockTerm hA (E := E) u a₀ p₁ t := by
        rw [matResolvent_toComplexMatrix_eq_sum hA hu (hav_fr _ (mem_rectFrontierSet_left ht)),
          Finset.sum_mul]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.smul_sum]; simp_rw [Finset.smul_sum]
        rw [← Finset.univ_product_univ, Finset.sum_product]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [symmThreeBlockTerm]
        rw [toComplexMatrix_mul, toComplexMatrix_mul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_mul, smul_smul, smul_smul, div_eq_mul_inv, mul_inv]
        congr 1; ring
      have hprod_eq : (Finset.univ : Finset (Fin n × Fin n)) =
          (P ×ˢ P) ∪ (Q ×ˢ Q) ∪ (P ×ˢ Q ∪ Q ×ˢ P) := by
        ext ⟨i, j⟩; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_product, P, Q,
          Finset.mem_filter, true_and, true_iff]
        rcases Nat.lt_or_ge i.val r₁ with hi | hi <;>
          rcases Nat.lt_or_ge j.val r₁ with hj | hj <;> tauto
      have hd12 : Disjoint (P ×ˢ P) (Q ×ˢ Q) := Finset.disjoint_product.mpr (Or.inl hdisjPQ)
      have hd123 : Disjoint ((P ×ˢ P) ∪ (Q ×ˢ Q)) (P ×ˢ Q ∪ Q ×ˢ P) := by
        rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
        exact ⟨⟨Finset.disjoint_product.mpr (Or.inr hdisjPQ),
            Finset.disjoint_product.mpr (Or.inl hdisjPQ)⟩,
          ⟨Finset.disjoint_product.mpr (Or.inl hdisjPQ.symm),
            Finset.disjoint_product.mpr (Or.inr hdisjPQ.symm)⟩⟩
      rw [hexp, hprod_eq, Finset.sum_union hd123, Finset.sum_union hd12]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  refine hmono.trans_eq ?_
  rw [intervalIntegral.integral_add ((hint (P ×ˢ P)).add (hint (Q ×ˢ Q))) (hint (P ×ˢ Q ∪ Q ×ˢ P)),
    intervalIntegral.integral_add (hint (P ×ˢ P)) (hint (Q ×ˢ Q))]

private lemma symmContourM1_threeBlock_le {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (E : Matrix (Fin n) (Fin n) 𝕜)
    {u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))} (hu : IsOrderedEigenbasis hA u)
    {p k : ℕ} (hsplit : IsTopSingularSplit hA p k) (hsv : singVal A p < singVal A (p - 1)) :
    let δ_k : ℝ := eigengap hA k hsplit.one_le_k hsplit.k_lt_n
    let lam_k : ℝ := eigval hA ⟨k - 1, by have := hsplit.one_le_k; have := hsplit.k_lt_n; omega⟩
    let a₀ : ℝ := lam_k - δ_k / 2
    let T : ℝ := 2 * singVal A 0
    let r₁ : ℕ := halvingDistPSD hA k hsplit.one_le_k (by have := hsplit.k_lt_n; omega)
    let x₁ : ℝ := interactionPos E u r₁
    symmContourM1 A E a₀ T ≤
      (r₁ : ℝ) ^ 2 * x₁ * (2 * Real.pi * a₀ / δ_k + 2 * Real.log (3 * T / δ_k)) +
        ‖E‖ * (4 * Real.pi + 2 * Real.log (3 * T / δ_k) + 16 * Real.log (5 * T / δ_k)) := by
  intro δ_k lam_k a₀ T r₁ x₁
  obtain ⟨hsv0, hδ_pos, _, hδ_le_T, ha₀_nn⟩ := topSingularSplit_pos_and_scale_bounds hA hsplit hsv
  obtain ⟨ha₀_le_T, _, _, hgap, havoid, _⟩ := symmTopContour_gap hA hsplit hsv
  have hT_pos : 0 < T := by positivity
  have hav_fr := avoid_rectFrontierSet_of_ne hA hT_pos havoid
  let P : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < r₁
  let Q : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ r₁ ≤ i.val
  have hdisjPQ : Disjoint P Q := Finset.disjoint_left.mpr fun i hi hQ ↦
    absurd ((Finset.mem_filter.mp hi).2.trans_le (Finset.mem_filter.mp hQ).2) (lt_irrefl _)
  have hint := intervalIntegrable_symmThreeBlockSum (E := E) hA u hT_pos.le hav_fr
  have hM1_split := symmContourM1_threeBlock_split (E := E) hA hu hT_pos havoid r₁
  dsimp only at hM1_split
  have hP_dist (t : ℝ) (i : Fin n) : Real.sqrt (t ^ 2 + (δ_k / 2) ^ 2) ≤
      ‖((a₀ : ℂ) + (t : ℂ) * Complex.I) - (eigval hA i : ℂ)‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_ofReal_add_ofReal_mul_I_sub_ofReal]
    exact Real.sqrt_le_sqrt (by
      have hsq : (δ_k / 2) ^ 2 ≤ (a₀ - eigval hA i) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (by positivity) (hgap i).1 2
      linarith)
  have hrn : r₁ ≤ n := halvingDistPSD_le hA k hsplit.one_le_k (by have := hsplit.k_lt_n; omega)
  have hTop : (∫ t : ℝ in (-T)..T, ‖∑ p₁ ∈ P ×ˢ P, symmThreeBlockTerm hA (E := E) u a₀ p₁ t‖) ≤
      (r₁ : ℝ) ^ 2 * x₁ * (2 * Real.pi * a₀ / δ_k + 2 * Real.log (3 * T / δ_k)) := by
    have hintR : IntervalIntegrable
        (fun t : ℝ ↦ (r₁ : ℝ) ^ 2 * x₁ * (Real.sqrt (a₀ ^ 2 + t ^ 2) / ((δ_k / 2) ^ 2 + t ^ 2)))
        MeasureTheory.volume (-T) T :=
      (by fun_prop (disch := intro t; positivity) : Continuous _).intervalIntegrable (-T) T
    have hpt (t : ℝ) : ‖∑ p₁ ∈ P ×ˢ P, symmThreeBlockTerm hA (E := E) u a₀ p₁ t‖ ≤
        (r₁ : ℝ) ^ 2 * x₁ * (Real.sqrt (a₀ ^ 2 + t ^ 2) / ((δ_k / 2) ^ 2 + t ^ 2)) := by
      have hcard : (P ×ˢ P).card = r₁ * r₁ := by
        rw [Finset.card_product, Fin.card_filter_val_lt, min_eq_right hrn]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
        (x₁ * (Real.sqrt (a₀ ^ 2 + t ^ 2) / ((δ_k / 2) ^ 2 + t ^ 2))) fun p₁ hp₁ ↦ ?_).trans_eq
        (by rw [hcard, nsmul_eq_mul]; push_cast; ring))
      dsimp only [symmThreeBlockTerm]
      rw [outerMatrix_mul_mul_outerMatrix, toComplexMatrix_smul, smul_smul, norm_smul, norm_mul,
        toComplexMatrix_outerMatrix, l2_opNorm_outerMatrix, norm_toComplexVec, norm_toComplexVec,
        u.norm_eq_one p₁.1, u.norm_eq_one p₁.2, mul_one, mul_one, norm_toComplexHom, norm_div,
        norm_ofReal_add_ofReal_mul_I]
      have hden : (δ_k / 2) ^ 2 + t ^ 2 ≤
          ‖(((a₀ : ℂ) + (t : ℂ) * Complex.I) - (eigval hA p₁.1 : ℂ)) *
            (((a₀ : ℂ) + (t : ℂ) * Complex.I) - (eigval hA p₁.2 : ℂ))‖ := by
        rw [norm_mul, ← Real.mul_self_sqrt (by positivity : 0 ≤ (δ_k / 2) ^ 2 + t ^ 2)]
        exact mul_le_mul (by simpa [add_comm] using hP_dist t p₁.1)
          (by simpa [add_comm] using hP_dist t p₁.2) (Real.sqrt_nonneg _) (norm_nonneg _)
      exact (mul_le_mul (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hden)
        (norm_inner_le_interactionPos E u (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2
          (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).2).2)
        (norm_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
    have hmono := intervalIntegral.integral_mono_on (by linarith) (hint (P ×ˢ P)) hintR fun t _ ↦
      hpt t
    rw [intervalIntegral.integral_const_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left
      (vertical_left_segment_bound ha₀_nn hδ_pos hδ_le_T)
      (mul_nonneg (sq_nonneg _) (interactionPos_nonneg E u r₁)))
  have hTailCross :
      (∫ t : ℝ in (-T)..T, ‖∑ p₁ ∈ Q ×ˢ Q, symmThreeBlockTerm hA (E := E) u a₀ p₁ t‖) +
      (∫ t : ℝ in (-T)..T,
        ‖∑ p₁ ∈ P ×ˢ Q ∪ Q ×ˢ P, symmThreeBlockTerm hA (E := E) u a₀ p₁ t‖) ≤
      ‖E‖ * (4 * Real.pi + 2 * Real.log (3 * T / δ_k) + 16 * Real.log (5 * T / δ_k)) := by
    by_cases hr_lt : r₁ < n
    · have hk_pos : 0 < lam_k := (isTopSingularSplit_iff.mp hsplit).2.2.2.1
        ⟨k - 1, by have := hsplit.one_le_k; have := hsplit.k_lt_n; omega⟩
        (by dsimp; have := hsplit.one_le_k; omega)
      have hk_le_r₁ := le_halvingDistPSD_of_eigval_pos hA k hsplit.one_le_k
        (by have := hsplit.k_lt_n; omega) hk_pos
      have hlamr := eigval_halvingDistPSD_le hA k hsplit.one_le_k
        (by have := hsplit.k_lt_n; omega) hr_lt
      have hlamk_r : eigval hA ⟨r₁, hr_lt⟩ ≤ eigval hA ⟨k, hsplit.k_lt_n⟩ :=
        eigval_antitone hA (Fin.le_def.mpr hk_le_r₁)
      have ha₀_eq : a₀ = (lam_k + eigval hA ⟨k, hsplit.k_lt_n⟩) / 2 := by
        dsimp [a₀, δ_k]; rw [eigengap_def]; ring
      let dQ := |a₀ - eigval hA ⟨r₁, hr_lt⟩|
      have hdQ_nn : 0 ≤ a₀ - eigval hA ⟨r₁, hr_lt⟩ := by linarith
      have hdQ_eq : dQ = a₀ - eigval hA ⟨r₁, hr_lt⟩ := abs_of_nonneg hdQ_nn
      have hdQ1 : δ_k / 2 ≤ dQ := (hgap ⟨r₁, hr_lt⟩).1
      have hdQ_pos : 0 < dQ := lt_of_lt_of_le (by positivity) hdQ1
      have hdQ2 : lam_k / 4 ≤ dQ := by rw [hdQ_eq, ha₀_eq]; linarith
      have hdQ3 : lam_k / 2 ≤ dQ + δ_k / 2 := by rw [hdQ_eq]; dsimp [a₀]; linarith
      have ha₀_le_lamk : a₀ ≤ lam_k := by dsimp [a₀]; linarith
      have hQ_dist (t : ℝ) : ∀ i ∈ Q, Real.sqrt (dQ ^ 2 + t ^ 2) ≤
          ‖((a₀ : ℂ) + (t : ℂ) * Complex.I) - (eigval hA i : ℂ)‖ := fun i hiQ ↦ by
        have hi_le := eigval_antitone hA
          (Fin.le_def.mpr (Finset.mem_filter.mp hiQ).2 : (⟨r₁, hr_lt⟩ : Fin n) ≤ i)
        rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_ofReal_add_ofReal_mul_I_sub_ofReal]
        exact Real.sqrt_le_sqrt (by
          have hsq : dQ ^ 2 ≤ (a₀ - eigval hA i) ^ 2 := by
            rw [hdQ_eq]; exact pow_le_pow_left₀ hdQ_nn (by linarith) 2
          linarith)
      have hTail : (∫ t : ℝ in (-T)..T,
            ‖∑ p₁ ∈ Q ×ˢ Q, symmThreeBlockTerm hA (E := E) u a₀ p₁ t‖) ≤
          ‖E‖ * (4 * Real.pi + 2 * Real.log (3 * T / δ_k)) := by
        have hintR : IntervalIntegrable
            (fun t : ℝ ↦ ‖E‖ * (Real.sqrt (a₀ ^ 2 + t ^ 2) / (dQ ^ 2 + t ^ 2)))
            MeasureTheory.volume (-T) T :=
          (by fun_prop (disch := intro t; positivity) : Continuous _).intervalIntegrable (-T) T
        have hmono := intervalIntegral.integral_mono_on (by linarith) (hint (Q ×ˢ Q)) hintR
          fun t _ ↦ by
            have hcb := l2_opNorm_crossBlock_resolvent_le hA E u Q Q
              (Real.sqrt_pos.mpr (by positivity : 0 < dQ ^ 2 + t ^ 2))
              (Real.sqrt_pos.mpr (by positivity : 0 < dQ ^ 2 + t ^ 2)) (hQ_dist t) (hQ_dist t)
            rw [Finset.sum_product]; refine hcb.trans_eq ?_
            rw [norm_ofReal_add_ofReal_mul_I, Real.mul_self_sqrt (by positivity)]; ring
        rw [intervalIntegral.integral_const_mul] at hmono
        exact hmono.trans (mul_le_mul_of_nonneg_left
          (tail_block_segment_bound ha₀_nn ha₀_le_lamk hδ_pos hδ_le_T hdQ1 hdQ2)
          (norm_nonneg E))
      have hCross : (∫ t : ℝ in (-T)..T,
            ‖∑ p₁ ∈ P ×ˢ Q ∪ Q ×ˢ P, symmThreeBlockTerm hA (E := E) u a₀ p₁ t‖) ≤
          ‖E‖ * (16 * Real.log (5 * T / δ_k)) := by
        let ψ : ℝ → ℝ := fun t ↦
          2 * ‖E‖ * ((a₀ + |t|) / Real.sqrt ((t ^ 2 + (δ_k / 2) ^ 2) * (t ^ 2 + dQ ^ 2)))
        have hψ_cont : Continuous ψ := by
          fun_prop (disch := intro t; exact (Real.sqrt_pos.mpr (by positivity)).ne')
        have hmono := intervalIntegral.integral_mono_on (by linarith)
          (hint (P ×ˢ Q ∪ Q ×ˢ P)) (hψ_cont.intervalIntegrable (-T) T) fun t _ ↦ by
            have hcb := l2_opNorm_symmCrossBlock_resolvent_le hA E u hdisjPQ
              (Real.sqrt_pos.mpr (by positivity : 0 < t ^ 2 + (δ_k / 2) ^ 2))
              (Real.sqrt_pos.mpr (by positivity : 0 < dQ ^ 2 + t ^ 2))
              (fun i _ ↦ hP_dist t i) (hQ_dist t)
            refine hcb.trans ?_
            rw [norm_ofReal_add_ofReal_mul_I, ← Real.sqrt_mul (by positivity),
              show (t ^ 2 + (δ_k / 2) ^ 2) * (dQ ^ 2 + t ^ 2) =
                (t ^ 2 + (δ_k / 2) ^ 2) * (t ^ 2 + dQ ^ 2) by ring]
            have ha₀_0 : 0 ≤ a₀ := ha₀_nn
            have hsqrt_le : Real.sqrt (a₀ ^ 2 + t ^ 2) ≤ a₀ + |t| := Real.sqrt_le_iff.mpr
              ⟨by positivity, by rw [← sq_abs t]; nlinarith [mul_nonneg ha₀_0 (abs_nonneg t)]⟩
            exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _)) (by positivity))
        have hneg : (∫ t : ℝ in (-T)..0, ψ t) = ∫ t : ℝ in (0 : ℝ)..T, ψ t := by
          simpa [ψ, abs_neg] using
            (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := T) ψ).symm
        have heven : (∫ t : ℝ in (-T)..T, ψ t) = 4 * ‖E‖ * (∫ t : ℝ in (0 : ℝ)..T,
            (a₀ + t) / Real.sqrt ((t ^ 2 + (δ_k / 2) ^ 2) * (t ^ 2 + dQ ^ 2))) := by
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (hψ_cont.intervalIntegrable (-T) 0) (hψ_cont.intervalIntegrable 0 T), hneg, ← two_mul]
          have hcongr : Set.EqOn ψ (fun t : ℝ ↦ (2 * ‖E‖) *
              ((a₀ + t) / Real.sqrt ((t ^ 2 + (δ_k / 2) ^ 2) * (t ^ 2 + dQ ^ 2))))
              (Set.uIcc 0 T) := fun t ht ↦ by
            rw [Set.uIcc_of_le hT_pos.le] at ht; dsimp [ψ]; rw [abs_of_nonneg ht.1]
          rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]; ring
        calc (∫ t : ℝ in (-T)..T, _) ≤ ∫ t : ℝ in (-T)..T, ψ t := hmono
          _ = ‖E‖ * (4 * (∫ t : ℝ in (0 : ℝ)..T,
                (a₀ + t) / Real.sqrt ((t ^ 2 + (δ_k / 2) ^ 2) * (t ^ 2 + dQ ^ 2)))) := by
              rw [heven]; ring
          _ ≤ ‖E‖ * (16 * Real.log (5 * T / δ_k)) := mul_le_mul_of_nonneg_left
              (cross_segment_integral_bound ha₀_nn hδ_pos (by linarith) hdQ1
                (a₀_le_three_mul_gap hδ_pos hdQ1 hdQ3)) (norm_nonneg E)
      linarith only [hTail, hCross]
    · have hr_eq : r₁ = n := Nat.le_antisymm hrn (not_lt.mp hr_lt)
      have hQ_empty : Q = ∅ := by
        ext i; simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_le]; omega
      simp_rw [hQ_empty, Finset.product_empty, Finset.empty_product, Finset.union_empty,
        Finset.sum_empty, norm_zero, intervalIntegral.integral_zero, add_zero]
      have := Real.log_nonneg ((le_div_iff₀ hδ_pos).mpr (by linarith) : 1 ≤ 3 * T / δ_k)
      have := Real.log_nonneg ((le_div_iff₀ hδ_pos).mpr (by linarith) : 1 ≤ 5 * T / δ_k)
      exact mul_nonneg (norm_nonneg E) (by positivity)
  linarith only [hM1_split, hTop, hTailCross]

/-- Interaction-aware left vertical contour bound for `symmContourM1` decomposing interactions
across the top, bottom, and tail eigenblocks. -/
theorem lemma_symmContourM1_bound {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (E : Matrix (Fin n) (Fin n) 𝕜)
    {u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))} (hu : IsOrderedEigenbasis hA u)
    {p k : ℕ} (hsplit : IsTopSingularSplit hA p k) (hsv : singVal A p < singVal A (p - 1)) :
    let δ_k : ℝ := eigengap hA k hsplit.one_le_k hsplit.k_lt_n
    let a₀ : ℝ := eigval hA ⟨k - 1, by have := hsplit.one_le_k; have := hsplit.k_lt_n; omega⟩ -
      δ_k / 2
    let T : ℝ := 2 * singVal A 0
    let r₁ : ℕ := halvingDistPSD hA k hsplit.one_le_k (by have := hsplit.k_lt_n; omega)
    let r₂ : ℕ := halvingDistNeg hA (p - k)
      (by have := hsplit.k_lt_p; omega) (by have := hsplit.p_lt_n; omega)
    let r : ℕ := halvingDistSymm hA p k hsplit.one_le_k hsplit.k_lt_p hsplit.p_lt_n
    let x_bar : ℝ := interactionSymm E u r₁ r₂
    symmContourM1 A E a₀ T ≤
      (r : ℝ) ^ 2 * x_bar * (2 * Real.pi * a₀ / δ_k + 2 * Real.log (6 * singVal A 0 / δ_k)) +
        (20 + 4 * Real.pi / Real.log 10) * ‖E‖ * Real.log (10 * singVal A 0 / δ_k) := by
  intro δ_k a₀ T r₁ r₂ r x_bar
  obtain ⟨hsv0, hδ_pos, _, hδ_le_T, ha₀_nonneg⟩ :=
    topSingularSplit_pos_and_scale_bounds hA hsplit hsv
  obtain ⟨_, _, _, _, havoid, _⟩ := symmTopContour_gap hA hsplit hsv
  set s := singVal A 0 / δ_k
  have hs_half : 1 / 2 ≤ s := (div_le_div_iff₀ (by norm_num) hδ_pos).mpr (by linarith [hδ_le_T])
  have h6s : 6 * singVal A 0 / δ_k = 6 * s := by dsimp [s]; ring
  have h10s : 10 * singVal A 0 / δ_k = 10 * s := by dsimp [s]; ring
  have hcoeff_nn : 0 ≤ 2 * Real.pi * a₀ / δ_k + 2 * Real.log (6 * s) :=
    add_nonneg (div_nonneg (mul_nonneg (by positivity) ha₀_nonneg) hδ_pos.le)
      (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith : 1 ≤ 6 * s)))
  rw [h6s, h10s]
  rcases le_total 1 s with hs_ge | hs_le
  · have h3blk := symmContourM1_threeBlock_le hA E hu hsplit hsv
    dsimp only at h3blk
    rw [show 3 * T / δ_k = 6 * s by dsimp [T, s]; ring,
      show 5 * T / δ_k = 10 * s by dsimp [T, s]; ring] at h3blk
    have hr_le : (r₁ : ℝ) ≤ (r : ℝ) :=
      Nat.cast_le.mpr (le_halvingDistSymm_left hA p k hsplit.one_le_k hsplit.k_lt_p hsplit.p_lt_n)
    have hr2x : (r₁ : ℝ) ^ 2 * interactionPos E u r₁ ≤ (r : ℝ) ^ 2 * x_bar :=
      mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hr_le 2)
        (le_interactionSymm_left E u r₁ r₂) (interactionPos_nonneg E u r₁) (by positivity)
    linarith only [h3blk, mul_le_mul_of_nonneg_right hr2x hcoeff_nn,
      mul_le_mul_of_nonneg_left (lemma_M1_numeric_large_s hs_ge) (norm_nonneg E)]
  · have hn1 : 1 ≤ n := by have := hsplit.p_lt_n; omega
    have hN1_raw : symmContourM1 A E a₀ T ≤ ‖E‖ * symmContourN1 hA hn1 a₀ T := by
      rw [symmContourM1_def, symmContourN1_def]
      exact seg_resolvent_le_mul_scalar hA E hn1 (by linarith : -T ≤ T) (by positivity) havoid
        (by fun_prop : Continuous fun t : ℝ ↦ (a₀ : ℂ) + (t : ℂ) * Complex.I)
        fun _ ht ↦ mem_rectFrontierSet_left ht
    have hN1_bd := lemma_symmContourN1_bound hA hsplit hsv; dsimp only at hN1_bd
    have ha₀_le_sig : a₀ ≤ singVal A 0 - δ_k / 2 := by
      have : eigval hA ⟨k - 1, by have := hsplit.one_le_k; have := hsplit.k_lt_n; omega⟩ ≤
          singVal A 0 := by
        rw [singVal_zero_eq_l2_opNorm]; exact (le_abs_self _).trans (abs_eigval_le_l2_opNorm hA _)
      dsimp [a₀]; linarith
    have ha₀_div : a₀ / δ_k ≤ s - 1 / 2 := by
      have hne : δ_k ≠ 0 := hδ_pos.ne'
      have h1 : s - 1 / 2 = (singVal A 0 - δ_k / 2) / δ_k := by
        dsimp [s]
        rw [show (1 / 2 : ℝ) = (δ_k / 2) / δ_k from (eq_div_iff hne).mpr (by ring), ← sub_div]
      rw [h1]; exact div_le_div_of_nonneg_right ha₀_le_sig hδ_pos.le
    have hN1_s : symmContourN1 hA hn1 a₀ T ≤
        2 * Real.pi * (s - 1 / 2) + 4 * Real.log (6 * s) := by
      rw [show |3 * T / δ_k| = 6 * s by
        rw [abs_of_pos (by positivity)]; dsimp [T, s]; ring] at hN1_bd
      rw [show 2 * Real.pi * a₀ / δ_k = 2 * Real.pi * (a₀ / δ_k) by ring] at hN1_bd
      linarith [mul_le_mul_of_nonneg_left ha₀_div (by positivity : 0 ≤ 2 * Real.pi)]
    have hr2x_nn : 0 ≤ (r : ℝ) ^ 2 * x_bar * (2 * Real.pi * a₀ / δ_k + 2 * Real.log (6 * s)) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (interactionSymm_nonneg E u r₁ r₂)) hcoeff_nn
    linarith only [hN1_raw, mul_le_mul_of_nonneg_left hN1_s (norm_nonneg E),
      mul_le_mul_of_nonneg_left (lemma_M1_numeric_small_s hs_half hs_le) (norm_nonneg E), hr2x_nn]

private lemma symm_interaction_pos_half_bound {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (E : Matrix (Fin n) (Fin n) 𝕜)
    {u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))} (hu : IsOrderedEigenbasis hA u)
    {p k : ℕ} (hsplit : IsTopSingularSplit hA p k) (hsv : singVal A p < singVal A (p - 1)) :
    let δ_k : ℝ := eigengap hA k hsplit.one_le_k hsplit.k_lt_n
    let lam_k : ℝ := eigval hA ⟨k - 1, by have := hsplit.one_le_k; have := hsplit.k_lt_n; omega⟩
    let a₀ : ℝ := lam_k - δ_k / 2
    let a₁ : ℝ := 2 * singVal A 0
    let r₁ : ℕ := halvingDistPSD hA k hsplit.one_le_k (by have := hsplit.k_lt_n; omega)
    let x₁ : ℝ := interactionPos E u r₁
    2 * contourF1 (toComplexMatrix A) (toComplexMatrix E) id a₀ a₁ a₁ ≤
      12 * (‖E‖ + (r₁ : ℝ) ^ 2 * x₁) * Real.log (6 * singVal A 0 / δ_k) +
        2 * (r₁ : ℝ) ^ 2 * x₁ * (lam_k / δ_k) := by
  intro δ_k lam_k a₀ a₁ r₁ x₁
  obtain ⟨hsv0, hδ_pos, _, hδ_le_T, ha₀_nonneg⟩ :=
    topSingularSplit_pos_and_scale_bounds hA hsplit hsv
  obtain ⟨ha₀_le_a₁, _, _, _, havoid, _⟩ := symmTopContour_gap hA hsplit hsv
  set s := singVal A 0 / δ_k
  have hs_half : 1 / 2 ≤ s := (div_le_div_iff₀ (by norm_num) hδ_pos).mpr (by linarith [hδ_le_T])
  have hx₁_nn : 0 ≤ x₁ := interactionPos_nonneg E u r₁
  have ha₀_le_lamk : a₀ ≤ lam_k := by dsimp [a₀]; linarith
  have hlamk_nn : 0 ≤ lam_k := ha₀_nonneg.trans ha₀_le_lamk
  have hlog6s_nn : 0 ≤ Real.log (6 * s) := Real.log_nonneg (by linarith : 1 ≤ 6 * s)
  have h6s_eq : 6 * singVal A 0 / δ_k = 6 * s := by dsimp [s]; ring
  rw [h6s_eq]
  rcases le_or_gt s 2 with hs_le2 | hs_gt2
  · have hF1 := symm_contourF1_pos_bound hA E hsplit hsv; dsimp only at hF1; rw [h6s_eq] at hF1
    have hlamk_le_sig : lam_k ≤ singVal A 0 := by
      rw [singVal_zero_eq_l2_opNorm]; exact (le_abs_self _).trans (abs_eigval_le_l2_opNorm hA _)
    have hsm : 3 * (Real.log (6 * s) + lam_k / δ_k) ≤ 6 * Real.log (6 * s) := by
      linarith [div_le_div_of_nonneg_right hlamk_le_sig hδ_pos.le,
        psd_interaction_contour_numeric_small_s hs_half hs_le2]
    have h2F1 : 2 * contourF1 (toComplexMatrix A) (toComplexMatrix E) id a₀ a₁ a₁ ≤
        12 * ‖E‖ * Real.log (6 * s) := by linarith [mul_le_mul_of_nonneg_left hsm (norm_nonneg E)]
    linarith [show (0 : ℝ) ≤ 12 * (r₁ : ℝ) ^ 2 * x₁ * Real.log (6 * s) by positivity,
      show (0 : ℝ) ≤ 2 * (r₁ : ℝ) ^ 2 * x₁ * (lam_k / δ_k) by positivity]
  · have hn1 : 1 ≤ n := by have := hsplit.p_lt_n; omega
    have ha₁_pos : 0 < a₁ := by positivity
    have hsum := two_pi_mul_contourF1_le_symmContourM1_add_N hA E hn1 ha₀_le_a₁ ha₁_pos havoid
    have hM1 := symmContourM1_threeBlock_le hA E hu hsplit hsv
    obtain ⟨hN2, hN4⟩ := symmContourN2_N4_le_sqrt2 hA hsplit hsv
    have hN3 := (lemma_symmContourN3_bound hA hsplit hsv).2
    dsimp only at hsum hM1 hN2 hN4 hN3
    have hlog3 : 3 * a₁ / δ_k = 6 * s := by dsimp [a₁, s]; ring
    have hlog5 : 5 * a₁ / δ_k = 10 * s := by dsimp [a₁, s]; ring
    have hcoeff_r : 2 * Real.pi * a₀ / δ_k + 2 * Real.log (3 * a₁ / δ_k) ≤
        2 * Real.pi * (lam_k / δ_k) + 2 * Real.log (6 * s) := by
      rw [show 2 * Real.pi * a₀ / δ_k = 2 * Real.pi * (a₀ / δ_k) by ring, hlog3]
      linarith [mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right ha₀_le_lamk hδ_pos.le) (by positivity : 0 ≤ 2 * Real.pi)]
    rw [hlog3, hlog5] at hM1; rw [hlog3] at hcoeff_r
    have hM1' : symmContourM1 A E a₀ a₁ ≤
        (r₁ : ℝ) ^ 2 * x₁ * (2 * Real.pi * (lam_k / δ_k) + 2 * Real.log (6 * s)) +
          ‖E‖ * (4 * Real.pi + 2 * Real.log (6 * s) + 16 * Real.log (10 * s)) :=
      hM1.trans (add_le_add
        (mul_le_mul_of_nonneg_left hcoeff_r (by positivity : 0 ≤ (r₁ : ℝ) ^ 2 * x₁)) le_rfl)
    have hNsum : symmContourN2 hA hn1 a₀ a₁ a₁ + symmContourN3 hA hn1 a₁ a₁ +
        symmContourN4 hA hn1 a₀ a₁ a₁ ≤ 2 * Real.sqrt 2 + 2 * Real.sqrt 2 * Real.pi := by linarith
    have hsum4 : 2 * Real.pi * contourF1 (toComplexMatrix A) (toComplexMatrix E) id a₀ a₁ a₁ ≤
        (r₁ : ℝ) ^ 2 * x₁ * (2 * Real.pi * (lam_k / δ_k) + 2 * Real.log (6 * s)) +
          ‖E‖ * (4 * Real.pi + 2 * Real.log (6 * s) + 16 * Real.log (10 * s) +
            2 * Real.sqrt 2 + 2 * Real.sqrt 2 * Real.pi) := by
      have hEN := mul_le_mul_of_nonneg_left hNsum (norm_nonneg E)
      change 2 * Real.pi * contourF1 (toComplexMatrix A) (toComplexMatrix E) id a₀ a₁ a₁ ≤ _ at hsum
      linarith only [hsum, hM1', hEN]
    have hdiv_pi : 2 * contourF1 (toComplexMatrix A) (toComplexMatrix E) id a₀ a₁ a₁ ≤
        (r₁ : ℝ) ^ 2 * x₁ * ((2 * Real.pi * (lam_k / δ_k) + 2 * Real.log (6 * s)) / Real.pi) +
          2 * (‖E‖ * ((4 * Real.pi + 2 * Real.log (6 * s) + 16 * Real.log (10 * s) +
            2 * Real.sqrt 2 + 2 * Real.sqrt 2 * Real.pi) / (2 * Real.pi))) := by
      have h1 : Real.pi * (2 * contourF1 (toComplexMatrix A) (toComplexMatrix E) id a₀ a₁ a₁) ≤
          (r₁ : ℝ) ^ 2 * x₁ * (2 * Real.pi * (lam_k / δ_k) + 2 * Real.log (6 * s)) +
            ‖E‖ * (4 * Real.pi + 2 * Real.log (6 * s) + 16 * Real.log (10 * s) +
              2 * Real.sqrt 2 + 2 * Real.sqrt 2 * Real.pi) := by linarith only [hsum4]
      exact ((le_div_iff₀' Real.pi_pos).mpr h1).trans_eq (by field_simp [Real.pi_ne_zero])
    have hr2_log : (2 * Real.pi * (lam_k / δ_k) + 2 * Real.log (6 * s)) / Real.pi ≤
        2 * (lam_k / δ_k) + 12 * Real.log (6 * s) := by
      have hdiv_log := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * Real.log (6 * s))
        one_pos (by linarith [Real.pi_gt_three] : 1 ≤ Real.pi)
      rw [show (2 * Real.pi * (lam_k / δ_k) + 2 * Real.log (6 * s)) / Real.pi =
        2 * (lam_k / δ_k) + 2 * Real.log (6 * s) / Real.pi by field_simp [Real.pi_ne_zero]]
      linarith
    linarith only [hdiv_pi,
      mul_le_mul_of_nonneg_left hr2_log (by positivity : 0 ≤ (r₁ : ℝ) ^ 2 * x₁),
      mul_le_mul_of_nonneg_left (psd_interaction_contour_numeric_large_s (by linarith : 3 / 2 ≤ s))
        (norm_nonneg E)]

private lemma halvingDistPSD_neg_le_halvingDistNeg {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) {p k : ℕ} (hsplit : IsTopSingularSplit hA p k)
    (hsv : singVal A p < singVal A (p - 1)) :
    let hsn := isTopSingularSplit_neg hA hsplit hsv
    halvingDistPSD hA.neg (p - k) hsn.one_le_k (by have := hsn.k_lt_n; omega) ≤
      halvingDistNeg hA (p - k) (by have := hsplit.k_lt_p; omega)
        (by have := hsplit.p_lt_n; omega) := by
  intro hsn
  set r₂ := halvingDistNeg hA (p - k) (by have := hsplit.k_lt_p; omega)
    (by have := hsplit.p_lt_n; omega)
  have h0_nn : 0 ≤ eigval hA ⟨0, by have := hsplit.p_lt_n; omega⟩ :=
    ((isTopSingularSplit_iff.mp hsplit).2.2.2.1 ⟨0, by have := hsplit.p_lt_n; omega⟩
      (by dsimp; have := hsplit.one_le_k; omega)).le
  have hq_np : eigval hA ⟨n - (p - k), by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega⟩ ≤
      0 := (isTopSingularSplit_iff.mp hsplit).2.2.2.2.1
    ⟨n - (p - k), by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega⟩ (by dsimp; omega)
  have hsub := eigval_sub_ge_of_halvingDistNeg hA (p - k) (by have := hsplit.k_lt_p; omega)
    (by have := hsplit.p_lt_n; omega) h0_nn hq_np
  have hr2_1 := one_le_halvingDistNeg hA (p - k) (by have := hsplit.k_lt_p; omega)
    (by have := hsplit.p_lt_n; omega)
  have hr2_n := halvingDistNeg_le hA (p - k) (by have := hsplit.k_lt_p; omega)
    (by have := hsplit.p_lt_n; omega)
  by_cases hr2_eq : r₂ = n
  · rw [hr2_eq]; exact halvingDistPSD_le hA.neg (p - k) hsn.one_le_k (by have := hsn.k_lt_n; omega)
  · rw [halvingDistPSD_def]
    refine Nat.sInf_le ⟨hr2_1, hr2_n, fun hr' ↦ ?_⟩
    have hpkn : p - k < n := by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega
    have hpk1 : 1 ≤ p - k := by have := hsplit.k_lt_p; omega
    have hanti := eigval_antitone hA (Fin.le_def.mpr (by rw [Fin.val_rev]; dsimp; omega) :
      (⟨r₂, hr'⟩ : Fin n).rev ≤ ⟨n - r₂, Nat.sub_lt (by omega) hr2_1⟩)
    have hrev_q : (⟨p - k - 1, by omega⟩ : Fin n).rev = ⟨n - (p - k), by omega⟩ := by
      ext; simp only [Fin.val_rev]; omega
    rw [eigval_neg hA, eigval_neg hA, hrev_q]; rw [abs_of_nonpos hq_np] at hsub; linarith

private lemma interactionPos_neg_rev_le {E : Matrix (Fin n) (Fin n) 𝕜}
    (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    interactionPos (-E) (u.reindex Fin.revPerm) r₁ ≤ interactionNeg E u r₂ := by
  rw [interactionPos_def, interactionNeg_def]
  refine NNReal.coe_le_coe.mpr (Finset.sup_le fun ⟨i, j⟩ hij ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
  have hnorm : ‖⟪(u.reindex Fin.revPerm) i, (-E).toEuclideanLin ((u.reindex Fin.revPerm) j)⟫_𝕜‖₊ =
      ‖⟪u i.rev, E.toEuclideanLin (u j.rev)⟫_𝕜‖₊ := by
    ext; simp only [OrthonormalBasis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply, coe_nnNorm,
      show (-E).toEuclideanLin = -(E.toEuclideanLin) from map_neg _ E, LinearMap.neg_apply,
      inner_neg_right, norm_neg]
  rw [hnorm]
  exact Finset.le_sup (f := fun p : Fin n × Fin n ↦ ‖⟪u p.1, E.toEuclideanLin (u p.2)⟫_𝕜‖₊)
    (b := (i.rev, j.rev)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simp only [Fin.rev_rev]; exact hij.1.trans_le hr,
      by simp only [Fin.rev_rev]; exact hij.2.trans_le hr⟩)

private lemma symm_interaction_blocks_bound {A E : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (hE : E.IsHermitian)
    {u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))} (hu : IsOrderedEigenbasis hA u)
    {p k : ℕ} (hsplit : IsTopSingularSplit hA p k)
    (hgap : 4 * ‖E‖ ≤ min (eigengap hA k hsplit.one_le_k hsplit.k_lt_n)
      (eigengap hA (n - (p - k))
        (by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega)
        (by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega)))
    (hsvgap : 2 * ‖E‖ < singVal A (p - 1) - singVal A p) :
    let δ_k : ℝ := eigengap hA k hsplit.one_le_k hsplit.k_lt_n
    let δ_q : ℝ := eigengap hA (n - (p - k))
      (by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega)
      (by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega)
    let r₁ : ℕ := halvingDistPSD hA k hsplit.one_le_k (by have := hsplit.k_lt_n; omega)
    let r₂ : ℕ := halvingDistNeg hA (p - k)
      (by have := hsplit.k_lt_p; omega) (by have := hsplit.p_lt_n; omega)
    let r : ℕ := halvingDistSymm hA p k hsplit.one_le_k hsplit.k_lt_p hsplit.p_lt_n
    let x_bar : ℝ := interactionSymm E u r₁ r₂
    ‖(A + E).truncatedSVD p - A.truncatedSVD p‖ ≤
      12 * (‖E‖ + (r : ℝ) ^ 2 * x_bar) *
          (Real.log (6 * singVal A 0 / δ_k) + Real.log (6 * singVal A 0 / δ_q)) +
        2 * (r : ℝ) ^ 2 * x_bar *
          (eigval hA ⟨k - 1, by have := hsplit.one_le_k; have := hsplit.k_lt_n; omega⟩ / δ_k +
            |eigval hA ⟨n - (p - k), by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega⟩| /
              δ_q) := by
  intro δ_k δ_q r₁ r₂ r x_bar
  have hk1 : 1 ≤ k := hsplit.one_le_k
  have hkn : k < n := hsplit.k_lt_n
  let q : ℕ := n - (p - k)
  have hq1 : 1 ≤ q := by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega
  have hqn : q < n := by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega
  let lam_k : ℝ := eigval hA ⟨k - 1, by omega⟩
  let lam_q_succ : ℝ := eigval hA ⟨q, hqn⟩
  have hsv : singVal A p < singVal A (p - 1) := by linarith [norm_nonneg E]
  obtain ⟨hsv0, hδ_k_pos, hδ_q_pos, hδ_k_le, ha₀_nn⟩ :=
    topSingularSplit_pos_and_scale_bounds hA hsplit hsv
  let v := orderedEigenbasis (hA.add hE)
  have hv := isOrderedEigenbasis_orderedEigenbasis (hA.add hE)
  have hweyl := (weyl_preserves_topSingularSplit hA hE hu hv hsplit hsvgap).2.2.2.2.2.2
  have hpos := (l2_opNorm_topPosSubsum_sub_le_two_mul_contourF1 hA hE hu hv hsplit hsv
    (hgap.trans (min_le_left _ _))).trans (symm_interaction_pos_half_bound hA E hu hsplit hsv)
  have hneg1 := l2_opNorm_bottomNegSubsum_sub_le_two_mul_contourF1 hA hE hu hv hsplit hsv
    (hgap.trans (min_le_right _ _))
  have hsn := isTopSingularSplit_neg hA hsplit hsv
  have hsv_neg : singVal (-A) p < singVal (-A) (p - 1) := by simpa only [singVal_neg] using hsv
  have hneg2 := symm_interaction_pos_half_bound hA.neg (-E)
    (isOrderedEigenbasis_neg_rev hA hu) hsn hsv_neg
  dsimp only at hpos hneg1 hneg2
  obtain ⟨hgap_eq, heig_eq, hq_nonpos, hb₀_neg⟩ := neg_contour_params hA hsplit
  rw [contourF1_id_neg A E (-(2 * singVal A 0)) (lam_q_succ + δ_q / 2) (2 * singVal A 0),
    hb₀_neg, show -(-(2 * singVal A 0)) = 2 * singVal (-A) 0 by rw [singVal_neg]; ring,
    show 2 * singVal A 0 = 2 * singVal (-A) 0 by rw [singVal_neg]] at hneg1
  have hneg := hneg1.trans hneg2
  rw [norm_neg, singVal_neg, hgap_eq, heig_eq,
    show -lam_q_succ = |lam_q_succ| from (abs_of_nonpos hq_nonpos).symm] at hneg
  have hr1_le_r : (r₁ : ℝ) ≤ (r : ℝ) :=
    Nat.cast_le.mpr (le_halvingDistSymm_left hA p k hk1 hsplit.k_lt_p hsplit.p_lt_n)
  have hr1'_le_r2 := halvingDistPSD_neg_le_halvingDistNeg hA hsplit hsv
  have hr1'_le_r : (halvingDistPSD hA.neg (p - k) hsn.one_le_k
      (by have := hsn.k_lt_n; omega) : ℝ) ≤ (r : ℝ) :=
    Nat.cast_le.mpr (hr1'_le_r2.trans (le_halvingDistSymm_right hA p k hk1 hsplit.k_lt_p
      hsplit.p_lt_n))
  have hrx1 : (r₁ : ℝ) ^ 2 * interactionPos E u r₁ ≤ (r : ℝ) ^ 2 * x_bar :=
    mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hr1_le_r 2)
      (le_interactionSymm_left E u r₁ r₂) (interactionPos_nonneg E u r₁) (by positivity)
  have hrx2 : (halvingDistPSD hA.neg (p - k) hsn.one_le_k
      (by have := hsn.k_lt_n; omega) : ℝ) ^ 2 * interactionPos (-E) (u.reindex Fin.revPerm)
        (halvingDistPSD hA.neg (p - k) hsn.one_le_k (by have := hsn.k_lt_n; omega)) ≤
      (r : ℝ) ^ 2 * x_bar :=
    mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hr1'_le_r 2)
      ((interactionPos_neg_rev_le u hr1'_le_r2).trans (le_interactionSymm_right E u r₁ r₂))
      (interactionPos_nonneg (-E) _ _) (by positivity)
  have hδ_q_le : δ_q ≤ 2 * singVal A 0 := by
    dsimp [δ_q]; rw [← hgap_eq, ← singVal_neg, singVal_zero_eq_l2_opNorm]
    exact eigengap_le_two_mul_l2_opNorm hA.neg (p - k) hsn.one_le_k hsn.k_lt_n
  have hlog_k_nn := Real.log_nonneg ((le_div_iff₀ hδ_k_pos).mpr (by linarith) :
    1 ≤ 6 * singVal A 0 / δ_k)
  have hlog_q_nn := Real.log_nonneg ((le_div_iff₀ hδ_q_pos).mpr (by linarith) :
    1 ≤ 6 * singVal A 0 / δ_q)
  have hlamk_nn : 0 ≤ lam_k := ha₀_nn.trans (by linarith)
  change ‖(A + E).truncatedSVD p - A.truncatedSVD p‖ ≤ _
  linarith only [hweyl, hpos, hneg,
    mul_le_mul_of_nonneg_right (add_le_add_left hrx1 ‖E‖) hlog_k_nn,
    mul_le_mul_of_nonneg_right (add_le_add_left hrx2 ‖E‖) hlog_q_nn,
    mul_le_mul_of_nonneg_right hrx1 (div_nonneg hlamk_nn hδ_k_pos.le),
    mul_le_mul_of_nonneg_right hrx2 (div_nonneg (abs_nonneg lam_q_succ) hδ_q_pos.le)]

private lemma symm_interaction_rat_nonneg {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (E : Matrix (Fin n) (Fin n) 𝕜) (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n)))
    {p k : ℕ} (hsplit : IsTopSingularSplit hA p k) (hsv : singVal A p < singVal A (p - 1)) :
    0 ≤ (halvingDistSymm hA p k hsplit.one_le_k hsplit.k_lt_p hsplit.p_lt_n : ℝ) ^ 2 *
      interactionSymm E u (halvingDistPSD hA k hsplit.one_le_k (by have := hsplit.k_lt_n; omega))
        (halvingDistNeg hA (p - k) (by have := hsplit.k_lt_p; omega)
          (by have := hsplit.p_lt_n; omega)) *
      (eigval hA ⟨k - 1, by have := hsplit.one_le_k; have := hsplit.k_lt_n; omega⟩ /
          eigengap hA k hsplit.one_le_k hsplit.k_lt_n +
        |eigval hA ⟨n - (p - k), by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega⟩| /
          eigengap hA (n - (p - k)) (by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega)
            (by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega)) := by
  obtain ⟨_, hδ_k_pos, hδ_q_pos, _, ha₀_nn⟩ := topSingularSplit_pos_and_scale_bounds hA hsplit hsv
  have hlamk_nn : 0 ≤ eigval hA ⟨k - 1, by have := hsplit.one_le_k; have := hsplit.k_lt_n; omega⟩ :=
    ha₀_nn.trans (by linarith)
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (interactionSymm_nonneg E u _ _))
    (add_nonneg (div_nonneg hlamk_nn hδ_k_pos.le) (div_nonneg (abs_nonneg _) hδ_q_pos.le))

/-- **Interaction-Aware Symmetric Spectral Perturbation Bound.**
Under `4 * ‖E‖ ≤ min {δ_k, δ_{n-(p-k)}}` and `2 * ‖E‖ < σ_p - σ_{p+1}`, the rank-`p` truncated
SVD perturbation of an indefinite Hermitian matrix satisfies the interaction-aware bound in terms
of the combined halving distance `r` and interaction parameter `x_bar`. -/
theorem symm_interaction_perturbation_bound {A E : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (hE : E.IsHermitian)
    {u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))} (hu : IsOrderedEigenbasis hA u)
    {p k : ℕ} (hsplit : IsTopSingularSplit hA p k)
    (hgap : 4 * ‖E‖ ≤ min (eigengap hA k hsplit.one_le_k hsplit.k_lt_n)
      (eigengap hA (n - (p - k))
        (by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega)
        (by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega)))
    (hsvgap : 2 * ‖E‖ < singVal A (p - 1) - singVal A p) :
    let hk1 : 1 ≤ k := hsplit.one_le_k
    let hkn : k < n := hsplit.k_lt_n
    let q : ℕ := n - (p - k)
    let hq1 : 1 ≤ q := by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega
    let hqn : q < n := by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega
    let δ_k : ℝ := eigengap hA k hk1 hkn
    let δ_q : ℝ := eigengap hA q hq1 hqn
    let lam_k : ℝ := eigval hA ⟨k - 1, by omega⟩
    let lam_q_succ : ℝ := eigval hA ⟨q, hqn⟩
    let r₁ : ℕ := halvingDistPSD hA k hk1 (by omega)
    let r₂ : ℕ := halvingDistNeg hA (p - k) (by have := hsplit.k_lt_p; omega)
      (by have := hsplit.p_lt_n; omega)
    let r : ℕ := halvingDistSymm hA p k hk1 hsplit.k_lt_p hsplit.p_lt_n
    let x_bar : ℝ := interactionSymm E u r₁ r₂
    ‖(A + E).truncatedSVD p - A.truncatedSVD p‖ ≤
      12 * (‖E‖ + (r : ℝ) ^ 2 * x_bar) *
          (Real.log (6 * singVal A 0 / δ_k) + Real.log (6 * singVal A 0 / δ_q)) +
        30 * (r : ℝ) ^ 2 * x_bar * (lam_k / δ_k + |lam_q_succ| / δ_q) := by
  dsimp only
  have hsv : singVal A p < singVal A (p - 1) := by linarith [norm_nonneg E]
  have hbase := symm_interaction_blocks_bound hA hE hu hsplit hgap hsvgap
  have hrat := symm_interaction_rat_nonneg hA E u hsplit hsv
  dsimp only at hbase; linarith only [hbase, hrat]

/-- Combined-logarithm form of the interaction-aware symmetric spectral perturbation bound,
factoring out `Real.log (36 * singVal A 0 ^ 2 / (δ_k * δ_q))` with factor `12` on all four
terms. -/
theorem symm_interaction_perturbation_combined_log_bound {A E : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (hE : E.IsHermitian)
    {u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))} (hu : IsOrderedEigenbasis hA u)
    {p k : ℕ} (hsplit : IsTopSingularSplit hA p k)
    (hgap : 4 * ‖E‖ ≤ min (eigengap hA k hsplit.one_le_k hsplit.k_lt_n)
      (eigengap hA (n - (p - k))
        (by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega)
        (by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega)))
    (hsvgap : 2 * ‖E‖ < singVal A (p - 1) - singVal A p) :
    let hk1 : 1 ≤ k := hsplit.one_le_k
    let hkn : k < n := hsplit.k_lt_n
    let q : ℕ := n - (p - k)
    let hq1 : 1 ≤ q := by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega
    let hqn : q < n := by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega
    let δ_k : ℝ := eigengap hA k hk1 hkn
    let δ_q : ℝ := eigengap hA q hq1 hqn
    let lam_k : ℝ := eigval hA ⟨k - 1, by omega⟩
    let lam_q_succ : ℝ := eigval hA ⟨q, hqn⟩
    let r₁ : ℕ := halvingDistPSD hA k hk1 (by omega)
    let r₂ : ℕ := halvingDistNeg hA (p - k) (by have := hsplit.k_lt_p; omega)
      (by have := hsplit.p_lt_n; omega)
    let r : ℕ := halvingDistSymm hA p k hk1 hsplit.k_lt_p hsplit.p_lt_n
    let x_bar : ℝ := interactionSymm E u r₁ r₂
    ‖(A + E).truncatedSVD p - A.truncatedSVD p‖ ≤
      12 * (‖E‖ * Real.log (36 * singVal A 0 ^ 2 / (δ_k * δ_q)) +
        (r : ℝ) ^ 2 * x_bar * (lam_k / δ_k) +
        (r : ℝ) ^ 2 * x_bar * (|lam_q_succ| / δ_q) +
        (r : ℝ) ^ 2 * x_bar * Real.log (36 * singVal A 0 ^ 2 / (δ_k * δ_q))) := by
  intro hk1 hkn q hq1 hqn δ_k δ_q lam_k lam_q_succ r₁ r₂ r x_bar
  have hsv : singVal A p < singVal A (p - 1) := by linarith [norm_nonneg E]
  obtain ⟨hsv0, hδ_k_pos, hδ_q_pos, _, _⟩ := topSingularSplit_pos_and_scale_bounds hA hsplit hsv
  have hbase := symm_interaction_blocks_bound hA hE hu hsplit hgap hsvgap
  have hrat := symm_interaction_rat_nonneg hA E u hsplit hsv
  have hlog_prod : Real.log (6 * singVal A 0 / δ_k) + Real.log (6 * singVal A 0 / δ_q) =
      Real.log (36 * singVal A 0 ^ 2 / (δ_k * δ_q)) := by
    rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; ring
  dsimp only at hbase hrat; rw [hlog_prod] at hbase; linarith only [hbase, hrat]

end LemmaFourSixAndTheoremFourFive

section Witness

/-- **Non-degenerate intended-domain symmetric witness:** an explicit `4 × 4` indefinite real
symmetric matrix `A = diag(20, 2, -1, -18)` (`p = 2`, `k = 1`, `δ_1 = 18`, `δ_3 = 17`,
`σ_2 - σ_3 = 16`) and a non-diagonal symmetric perturbation `E` (`E_{1,2} = E_{2,1} = 1/2`,
`‖E‖ = 1/2`), jointly satisfying all hypotheses and conclusions of both symmetric bounds. -/
theorem exists_symm_perturbation_witness :
    ∃ (A E : Matrix (Fin 4) (Fin 4) ℝ) (p k : ℕ)
      (hA : A.IsHermitian) (u : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
      (hsplit : IsTopSingularSplit hA p k),
      E.IsHermitian ∧
      IsOrderedEigenbasis hA u ∧
      E ≠ Matrix.diagonal (Matrix.diag E) ∧
      0 < ‖E‖ ∧
      4 * ‖E‖ ≤ min (eigengap hA k hsplit.one_le_k hsplit.k_lt_n)
        (eigengap hA (4 - (p - k))
          (by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega)
          (by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega)) ∧
      2 * ‖E‖ < singVal A (p - 1) - singVal A p ∧
      ‖(A + E).truncatedSVD p - A.truncatedSVD p‖ ≤
        6 * ‖E‖ * (Real.log (6 * singVal A 0 / eigengap hA k hsplit.one_le_k hsplit.k_lt_n) +
          eigval hA ⟨k - 1, by have := hsplit.one_le_k; have := hsplit.k_lt_n; omega⟩ /
            eigengap hA k hsplit.one_le_k hsplit.k_lt_n +
          Real.log |6 * singVal A 0 / eigengap hA (4 - (p - k))
            (by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega)
            (by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega)| +
          |eigval hA ⟨4 - (p - k), by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega⟩| /
            eigengap hA (4 - (p - k))
              (by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega)
              (by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega)) ∧
      ‖(A + E).truncatedSVD p - A.truncatedSVD p‖ ≤
        12 * (‖E‖ + (halvingDistSymm hA p k hsplit.one_le_k hsplit.k_lt_p hsplit.p_lt_n : ℝ) ^ 2 *
            interactionSymm E u
              (halvingDistPSD hA k hsplit.one_le_k (by have := hsplit.k_lt_n; omega))
              (halvingDistNeg hA (p - k)
                (by have := hsplit.k_lt_p; omega) (by have := hsplit.p_lt_n; omega))) *
          (Real.log (6 * singVal A 0 / eigengap hA k hsplit.one_le_k hsplit.k_lt_n) +
            Real.log (6 * singVal A 0 / eigengap hA (4 - (p - k))
              (by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega)
              (by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega))) +
        30 * (halvingDistSymm hA p k hsplit.one_le_k hsplit.k_lt_p hsplit.p_lt_n : ℝ) ^ 2 *
          interactionSymm E u
            (halvingDistPSD hA k hsplit.one_le_k (by have := hsplit.k_lt_n; omega))
            (halvingDistNeg hA (p - k)
              (by have := hsplit.k_lt_p; omega) (by have := hsplit.p_lt_n; omega)) *
          (eigval hA ⟨k - 1, by have := hsplit.one_le_k; have := hsplit.k_lt_n; omega⟩ /
              eigengap hA k hsplit.one_le_k hsplit.k_lt_n +
            |eigval hA ⟨4 - (p - k), by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega⟩| /
              eigengap hA (4 - (p - k))
                (by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega)
                (by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega)) := by
  let d : Fin 4 → ℝ := ![20, 2, -1, -18]
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal d
  let E : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i j : Fin 4 ↦ if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then (1 / 2 : ℝ) else 0
  have hA : A.IsHermitian := Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ rfl
  have hE : E.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [E]
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have hanti : Antitone d := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [d] <;> norm_num
  have hA_vec : ∀ i : Fin 4, A.toEuclideanLin (b i) = (d i : ℝ) • b i := fun i ↦ by
    ext j; simp [A, b, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply, eq_comm]
  have heig : ∀ i : Fin 4, eigval hA i = d i := eigval_eq_of_eigenbasis hA b hanti hA_vec
  have hb : IsOrderedEigenbasis hA b := isOrderedEigenbasis_iff.mpr fun i ↦ by
    simpa [heig i] using hA_vec i
  have hS_eq : topSymmIndexSet 4 2 1 = {0, 3} := by
    ext i; fin_cases i <;> simp [topSymmIndexSet_def]
  have hsplit : IsTopSingularSplit hA 2 1 := by
    rw [isTopSingularSplit_iff]
    refine ⟨le_rfl, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · intro i hi; fin_cases i <;> simp_all [d]
    · intro i hi; fin_cases i <;> simp_all [d]
    · intro i hi j hj; rw [hS_eq] at hi hj
      fin_cases i <;> fin_cases j <;> simp_all [d]; norm_num
  have hE_not_diag : E ≠ Matrix.diagonal (Matrix.diag E) := fun heq ↦ by
    have h12 := congrFun (congrFun heq 1) 2; simp [E] at h12
  have hE_norm_le : ‖E‖ ≤ 1 / 2 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    change ‖E.toEuclideanLin x‖ ≤ (1 / 2 : ℝ) * ‖x‖
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hx0 : (E.toEuclideanLin x).ofLp 0 = 0 := by
      simp [E, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have hx1 : (E.toEuclideanLin x).ofLp 1 = (1 / 2 : ℝ) * x.ofLp 2 := by
      simp [E, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have hx2 : (E.toEuclideanLin x).ofLp 2 = (1 / 2 : ℝ) * x.ofLp 1 := by
      simp [E, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have hx3 : (E.toEuclideanLin x).ofLp 3 = 0 := by
      simp [E, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    simp only [Fin.sum_univ_four, hx0, hx1, hx2, hx3, Real.norm_eq_abs, abs_zero, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    nlinarith [mul_self_nonneg (|x.ofLp 0|), mul_self_nonneg (|x.ofLp 3|)]
  have hE_norm : ‖E‖ = 1 / 2 :=
    le_antisymm hE_norm_le (by simpa [E] using Matrix.norm_apply_le_l2_opNorm E 1 2)
  have hgap_k : eigengap hA 1 le_rfl (by omega) = 18 := by
    rw [eigengap_def, heig ⟨0, by omega⟩, heig ⟨1, by omega⟩]; norm_num [d]
  have hgap_q : eigengap hA (4 - (2 - 1)) (by omega) (by omega) = 17 := by
    rw [eigengap_def, heig ⟨2, by omega⟩, heig ⟨3, by omega⟩]; norm_num [d]
  have hsep : ∀ i ∈ topSymmIndexSet 4 2 1, ∀ j ∉ topSymmIndexSet 4 2 1,
      |eigval hA j| < |eigval hA i| := fun i hi j hj ↦ by
    rw [hS_eq] at hi hj; fin_cases i <;> fin_cases j <;> simp_all [d] <;> norm_num
  have hcard : (topSymmIndexSet 4 2 1).card = 2 := card_topSymmIndexSet (by omega) (by omega)
  obtain ⟨⟨i, hi, hsv1_eq⟩, _⟩ := exists_singVal_pred_eq_of_gap hA hcard (by omega) hsep
  obtain ⟨⟨j, hj, hsv2_eq⟩, _⟩ := exists_singVal_eq_of_gap hA hcard (by omega) hsep
  have hsv1_ge : 18 ≤ singVal A 1 := by
    rw [hsv1_eq]; rw [hS_eq] at hi; fin_cases i <;> simp_all [d]; norm_num
  have hsv2_le : singVal A 2 ≤ 2 := by
    rw [hsv2_eq]; rw [hS_eq] at hj; fin_cases j <;> simp_all [d]
  have hgap : 4 * ‖E‖ ≤ min (eigengap hA 1 hsplit.one_le_k hsplit.k_lt_n)
      (eigengap hA (4 - (2 - 1)) (by omega) (by omega)) := by
    rw [hE_norm, hgap_k, hgap_q]; norm_num
  have hsvgap : 2 * ‖E‖ < singVal A (2 - 1) - singVal A 2 := by
    rw [hE_norm]; change 2 * (1 / 2 : ℝ) < singVal A 1 - singVal A 2; linarith
  exact ⟨A, E, 2, 1, hA, b, hsplit, hE, hb, hE_not_diag, by linarith, hgap, hsvgap,
    symm_spectral_perturbation_bound hA hE hsplit hgap hsvgap,
    symm_interaction_perturbation_bound hA hE hb hsplit hgap hsvgap⟩

end Witness

end Papers.arxiv_2510_25670
