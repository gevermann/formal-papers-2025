module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih-Yu Chang, "Spectral and Nilpotent
   Matrix Orderings: Comparison and Applications in Dynamic Systems", arXiv:2510.08579 (v1),
   https://arxiv.org/abs/2510.08579v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_08579.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# SNO Antisymmetry up to Similarity and Literal-Order Counterexamples

This module completes Section `\label{sec:Review Spectral and Nilpotent Ordering}` of Shih-Yu Chang,
*Spectral and Nilpotent Matrix Orderings: Comparison and Applications in Dynamic Systems*
(`arXiv:2510.08579v1`, `OperatorCompare_SNO_v3.tex`, lines 149–237):

1. **Similarity antisymmetry of `SNOLe` (`snoLe_antisymm_isSimilar`)**: two complex square
   matrices satisfying `SNOLe A B` and `SNOLe B A` are similar (`Matrix.IsSimilar A B`).
2. **Counterexamples for the literal clauses (`not_nilpotentOrderLiteral_antisymm_isSimilar`,
   `not_snoLiteralLe_antisymm_isSimilar`)**: the $3 \times 3$ matrices
   `diag(0, J₂(-1))` and `diag(0, -1, -1)` satisfy both directions of `NilpotentOrderLiteral` and
   `SNOLiteralLe` yet are not similar.

## Main declarations

* `Papers.arxiv_2510_08579.snoLe_antisymm_isSimilar`.
* `Papers.arxiv_2510_08579.not_nilpotentOrderLiteral_antisymm_isSimilar`.
* `Papers.arxiv_2510_08579.not_snoLiteralLe_antisymm_isSimilar`.
* `Papers.arxiv_2510_08579.nilpotentLt_unequal_multiplicity_witness`.

## Source correspondence

Corresponds to `OperatorCompare_SNO_v3.tex`,
Section `\label{sec:Review Spectral and Nilpotent Ordering}` (`\label{def: SNO}`,
`\label{eq3: def: SNO}`–`\label{eq4: def: SNO}`).

## Formalization Notes

* In `\label{def: SNO}`, the literal existential clause defining `≼_N` allows `m_k(X₁) = m_k(X₂)`
  at an earlier eigenvalue while later eigenvalue partitions disagree, so `NilpotentOrderLiteral`
  fails antisymmetry up to similarity (`not_nilpotentOrderLiteral_antisymm_isSimilar`). Moreover,
  `\label{eq3: def: SNO}` writes non-strict `≼_w` rather than `≺_w` before the equal-spectrum
  tie-breaker `\label{eq4: def: SNO}`, so `SNOLiteralLe` also fails similarity antisymmetry
  (`not_snoLiteralLe_antisymm_isSimilar`). Replacing `≼_w` with `≺_w` and `NilpotentOrderLiteral`
  with `NilpotentLexLe` yields `SNOLe`, which is antisymmetric up to similarity
  (`snoLe_antisymm_isSimilar`).
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2510_08579

/-- **Antisymmetry of SNO up to similarity.** If `SNOLe A B` and `SNOLe B A`, then `A` and `B`
are similar (`Matrix.IsSimilar A B`). -/
theorem snoLe_antisymm_isSimilar {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hAB : SNOLe A B) (hBA : SNOLe B A) : Matrix.IsSimilar A B := by
  classical
  rw [snoLe_iff] at hAB hBA
  have hspec : sortedEigenvalues A = sortedEigenvalues B := by
    rcases hAB with hs₁ | ⟨heq₁, _⟩
    · rcases hBA with hs₂ | ⟨heq₂, _⟩
      · exact False.elim (spectralWeakLt_irrefl A (spectralWeakLt_trans hs₁ hs₂))
      · exact heq₂.symm
    · exact heq₁
  have hnil : ∀ k : ℕ, jordanPartitionAt A k = jordanPartitionAt B k := by
    rcases hAB with hs₁ | ⟨_, hn₁⟩
    · have hs' : StrictWeakMajorizes (sortedEigenvalues A) (sortedEigenvalues B) :=
        spectralWeakLt_iff.mp hs₁
      rw [hspec] at hs'
      exact False.elim (strictWeakMajorizes_irrefl _ hs')
    · rcases hBA with hs₂ | ⟨_, hn₂⟩
      · have hs' : StrictWeakMajorizes (sortedEigenvalues B) (sortedEigenvalues A) :=
          spectralWeakLt_iff.mp hs₂
        rw [← hspec] at hs'
        exact False.elim (strictWeakMajorizes_irrefl _ hs')
      · rw [nilpotentLexLe_iff] at hn₁ hn₂
        rcases hn₁ with heq₁ | hlt₁
        · exact heq₁
        · rcases hn₂ with heq₂ | hlt₂
          · exact fun k ↦ (heq₂ k).symm
          · exact False.elim (nilpotentLt_asymm hlt₁ hlt₂)
  have hroots : A.charpoly.roots = B.charpoly.roots := by
    rw [← map_sortedEigenvalues_eq_roots A, ← map_sortedEigenvalues_eq_roots B, hspec]
  have hdist : distinctEigenvalues A = distinctEigenvalues B :=
    distinctEigenvalues_eq_of_roots_eq hroots
  have hker (μ : ℂ) (m : ℕ) :
      Module.finrank ℂ
        (LinearMap.ker (((A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ) ^ m).mulVecLin)) =
      Module.finrank ℂ
        (LinearMap.ker (((B - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ) ^ m).mulVecLin)) := by
    rw [← sum_map_min_eigenJordanPartition A μ m, ← sum_map_min_eigenJordanPartition B μ m]
    congr 2
    by_cases hμ : μ ∈ distinctEigenvalues A
    · have hidxA : (distinctEigenvalues A).idxOf μ < (distinctEigenvalues A).length :=
        List.idxOf_lt_length_iff.mpr hμ
      have hidxB : (distinctEigenvalues A).idxOf μ < (distinctEigenvalues B).length := by
        rwa [← hdist]
      have hA_eq :
          jordanPartitionAt A ((distinctEigenvalues A).idxOf μ) =
            ⟨A.charpoly.rootMultiplicity μ, eigenJordanPartition A μ⟩ := by
        rw [jordanPartitionAt_of_lt A hidxA, List.getElem_idxOf hidxA]
      have hB_eq :
          jordanPartitionAt B ((distinctEigenvalues A).idxOf μ) =
            ⟨B.charpoly.rootMultiplicity μ, eigenJordanPartition B μ⟩ := by
        have hgetB : (distinctEigenvalues B)[(distinctEigenvalues A).idxOf μ]'hidxB = μ := by
          simp only [hdist] at hidxB ⊢
          exact List.getElem_idxOf hidxB
        rw [jordanPartitionAt_of_lt B hidxB, hgetB]
      have hk := hnil ((distinctEigenvalues A).idxOf μ)
      rw [hA_eq, hB_eq] at hk
      exact congrArg (fun x : Σ d, Nat.Partition d ↦ x.2.parts) hk
    · have hnotA : μ ∉ A.charpoly.roots := by
        rwa [← mem_distinctEigenvalues_iff]
      have hnotB : μ ∉ B.charpoly.roots := by
        rwa [← hroots]
      rw [eigenJordanPartition_parts_eq_zero_of_notMem A hnotA,
        eigenJordanPartition_parts_eq_zero_of_notMem B hnotB]
  obtain ⟨p₁, r₁, μ₁, hsum₁, hr₁, hsimA⟩ := Matrix.exists_isSimilar_jordanNormalMatrix A
  obtain ⟨p₂, r₂, μ₂, hsum₂, hr₂, hsimB⟩ := Matrix.exists_isSimilar_jordanNormalMatrix B
  refine hsimA.trans (Matrix.IsSimilar.trans ?_ hsimB.symm)
  rw [Matrix.isSimilar_jordanNormalMatrix_iff_exists_equiv hsum₁ hsum₂ hr₁ hr₂]
  have hkerJ (ν : ℂ) (m : ℕ) :
      ∑ i with μ₁ i = ν, min m (r₁ i) = ∑ j with μ₂ j = ν, min m (r₂ j) := by
    rw [← Matrix.finrank_ker_jordanNormalMatrix_sub_pow r₁ μ₁ hsum₁ ν m,
      ← Matrix.finrank_ker_jordanNormalMatrix_sub_pow r₂ μ₂ hsum₂ ν m,
      ← hsimA.finrank_ker_sub_pow_eq ν m, ← hsimB.finrank_ker_sub_pow_eq ν m, hker ν m]
  have hcount_gt (ν : ℂ) (k : ℕ) :
      Finset.card (Finset.univ.filter fun i : Fin p₁ ↦ μ₁ i = ν ∧ k < r₁ i) =
        Finset.card (Finset.univ.filter fun j : Fin p₂ ↦ μ₂ j = ν ∧ k < r₂ j) := by
    have hdiff {p : ℕ} (r : Fin p → ℕ) (μ : Fin p → ℂ) :
        ∑ i with μ i = ν, min (k + 1) (r i) =
          ∑ i with μ i = ν, min k (r i) +
            Finset.card (Finset.univ.filter fun i : Fin p ↦ μ i = ν ∧ k < r i) := by
      rw [Finset.card_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hμ : μ i = ν <;> by_cases hk : k < r i <;> simp [hμ, hk] <;> omega
    have h1 := hdiff r₁ μ₁
    have h2 := hdiff r₂ μ₂
    rw [hkerJ ν (k + 1), hkerJ ν k] at h1
    omega
  have hcount_succ (ν : ℂ) (k : ℕ) :
      Finset.card (Finset.univ.filter fun i : Fin p₁ ↦ μ₁ i = ν ∧ r₁ i = k + 1) =
        Finset.card (Finset.univ.filter fun j : Fin p₂ ↦ μ₂ j = ν ∧ r₂ j = k + 1) := by
    have hsplit {p : ℕ} (r : Fin p → ℕ) (μ : Fin p → ℂ) :
        Finset.card (Finset.univ.filter fun i : Fin p ↦ μ i = ν ∧ k < r i) =
          Finset.card (Finset.univ.filter fun i : Fin p ↦ μ i = ν ∧ r i = k + 1) +
            Finset.card (Finset.univ.filter fun i : Fin p ↦ μ i = ν ∧ k + 1 < r i) := by
      rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hμ : μ i = ν <;> by_cases h1 : k < r i <;> by_cases h2 : r i = k + 1 <;>
        by_cases h3 : k + 1 < r i <;> simp [hμ, h1, h2, h3] <;> omega
    have h1 := hsplit r₁ μ₁
    have h2 := hsplit r₂ μ₂
    rw [hcount_gt ν k, hcount_gt ν (k + 1)] at h1
    omega
  have hcard (a : ℕ × ℂ) :
      Fintype.card {i : Fin p₁ // (r₁ i, μ₁ i) = a} =
        Fintype.card {j : Fin p₂ // (r₂ j, μ₂ j) = a} := by
    rcases a with ⟨m, ν⟩
    rw [Fintype.card_subtype, Fintype.card_subtype]
    rcases m with _ | k
    · have h1 : Finset.univ.filter (fun i : Fin p₁ ↦ μ₁ i = ν ∧ r₁ i = 0) = ∅ := by
        ext i; simp [(hr₁ i).ne']
      have h2 : Finset.univ.filter (fun j : Fin p₂ ↦ μ₂ j = ν ∧ r₂ j = 0) = ∅ := by
        ext j; simp [(hr₂ j).ne']
      simp only [Prod.mk.injEq, and_comm, h1, h2, Finset.card_empty]
    · simpa only [Prod.mk.injEq, and_comm] using hcount_succ ν k
  refine ⟨Equiv.ofFiberEquiv fun a ↦ Fintype.equivOfCardEq (hcard a), fun i ↦ ?_⟩
  exact Prod.ext_iff.mp (Equiv.ofFiberEquiv_map (fun a ↦ Fintype.equivOfCardEq (hcard a)) i)

private lemma jordanSum_1_2 : ∑ i : Fin 2, ![1, 2] i = 3 := by decide
private lemma jordanSum_1_1_1 : ∑ i : Fin 3, ![1, 1, 1] i = 3 := by decide

private lemma jordanNormalMatrix_diag_three {p : ℕ} (r : Fin p → ℕ) (ν : Fin p → ℂ)
    (hsum : ∑ i, r i = 3) (k : Fin p) (j : Fin (r k)) (a : Fin 3)
    (ha : a = Fin.cast hsum (finSigmaFinEquiv ⟨k, j⟩)) :
    Matrix.jordanNormalMatrix r ν hsum a a = ν k := by
  subst ha
  rw [Matrix.jordanNormalMatrix_apply_same, Matrix.upperJordanBlock_apply_diag]

private lemma charpoly_diag_zero_j2_neg_one :
    (Matrix.jordanNormalMatrix ![1, 2] (![0, -1] : Fin 2 → ℂ) jordanSum_1_2).charpoly =
      Polynomial.X * (Polynomial.X + 1) * (Polynomial.X + 1) := by
  rw [Matrix.charpoly_of_isUpperTriangular _ (Matrix.isUpperTriangular_jordanNormalMatrix _ _ _),
    Fin.prod_univ_three]
  have h0 := jordanNormalMatrix_diag_three ![1, 2] (![0, -1] : Fin 2 → ℂ) jordanSum_1_2
    0 ⟨0, by decide⟩ 0 (by decide)
  have h1 := jordanNormalMatrix_diag_three ![1, 2] (![0, -1] : Fin 2 → ℂ) jordanSum_1_2
    1 ⟨0, by decide⟩ 1 (by decide)
  have h2 := jordanNormalMatrix_diag_three ![1, 2] (![0, -1] : Fin 2 → ℂ) jordanSum_1_2
    1 ⟨1, by decide⟩ 2 (by decide)
  rw [h0, h1, h2, show (![0, -1] : Fin 2 → ℂ) 0 = 0 from rfl,
    show (![0, -1] : Fin 2 → ℂ) 1 = -1 from rfl]
  simp only [map_zero, sub_zero, map_neg, map_one, sub_neg_eq_add]

private lemma charpoly_diag_zero_neg_one_neg_one :
    (Matrix.jordanNormalMatrix ![1, 1, 1] (![0, -1, -1] : Fin 3 → ℂ) jordanSum_1_1_1).charpoly =
      Polynomial.X * (Polynomial.X + 1) * (Polynomial.X + 1) := by
  rw [Matrix.charpoly_of_isUpperTriangular _ (Matrix.isUpperTriangular_jordanNormalMatrix _ _ _),
    Fin.prod_univ_three]
  have h0 := jordanNormalMatrix_diag_three ![1, 1, 1] (![0, -1, -1] : Fin 3 → ℂ) jordanSum_1_1_1
    0 ⟨0, by decide⟩ 0 (by decide)
  have h1 := jordanNormalMatrix_diag_three ![1, 1, 1] (![0, -1, -1] : Fin 3 → ℂ) jordanSum_1_1_1
    1 ⟨0, by decide⟩ 1 (by decide)
  have h2 := jordanNormalMatrix_diag_three ![1, 1, 1] (![0, -1, -1] : Fin 3 → ℂ) jordanSum_1_1_1
    2 ⟨0, by decide⟩ 2 (by decide)
  rw [h0, h1, h2, show (![0, -1, -1] : Fin 3 → ℂ) 0 = 0 from rfl,
    show (![0, -1, -1] : Fin 3 → ℂ) 1 = -1 from rfl,
    show (![0, -1, -1] : Fin 3 → ℂ) 2 = -1 from rfl]
  simp only [map_zero, sub_zero, map_neg, map_one, sub_neg_eq_add]

private lemma roots_of_charpoly_zero_neg_one_neg_one {M : Matrix (Fin 3) (Fin 3) ℂ}
    (hM : M.charpoly = Polynomial.X * (Polynomial.X + 1) * (Polynomial.X + 1)) :
    M.charpoly.roots = {0, -1, -1} := by
  rw [hM, show (Polynomial.X + (1 : Polynomial ℂ)) = Polynomial.X - Polynomial.C (-1) by
      simp [sub_neg_eq_add],
    Polynomial.roots_mul
      (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero _))
        (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_X, Polynomial.roots_X_sub_C]
  rfl

/-- **Counterexample to similarity antisymmetry for the literal `NilpotentOrderLiteral` clause**:
for $A = \mathrm{diag}(0, J_2(-1))$ and $B = \mathrm{diag}(0, -1, -1)$ in
`Matrix (Fin 3) (Fin 3) ℂ`, both `NilpotentOrderLiteral A B` and `NilpotentOrderLiteral B A` hold
(via `k = 0`, eigenvalue `0`), yet `¬ Matrix.IsSimilar A B`. -/
theorem not_nilpotentOrderLiteral_antisymm_isSimilar :
    let A : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.jordanNormalMatrix ![1, 2] ![0, -1] (by decide : ∑ i : Fin 2, ![1, 2] i = 3)
    let B : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.jordanNormalMatrix ![1, 1, 1] ![0, -1, -1]
        (by decide : ∑ i : Fin 3, ![1, 1, 1] i = 3)
    NilpotentOrderLiteral A B ∧ NilpotentOrderLiteral B A ∧ ¬ Matrix.IsSimilar A B := by
  intro A B
  have hrootsA : A.charpoly.roots = {0, -1, -1} :=
    roots_of_charpoly_zero_neg_one_neg_one charpoly_diag_zero_j2_neg_one
  have hrootsB : B.charpoly.roots = {0, -1, -1} :=
    roots_of_charpoly_zero_neg_one_neg_one charpoly_diag_zero_neg_one_neg_one
  have hdist_eq : ∀ M : Matrix (Fin 3) (Fin 3) ℂ, M.charpoly.roots = {0, -1, -1} →
      distinctEigenvalues M = [0, -1] := fun M hM ↦ by
    refine (eq_distinctEigenvalues_of_pairwise_lexLt M [0, -1] ?_ fun μ ↦ ?_).symm
    · rw [List.pairwise_pair]; exact lexLt_iff.mpr (Or.inl (by norm_num))
    · rw [hM]; simp
  have hdistA : distinctEigenvalues A = [0, -1] := hdist_eq A hrootsA
  have hdistB : distinctEigenvalues B = [0, -1] := hdist_eq B hrootsB
  have hj0 : jordanPartitionAt A 0 = jordanPartitionAt B 0 := by
    have hkA : 0 < (distinctEigenvalues A).length := by simp [hdistA]
    have hkB : 0 < (distinctEigenvalues B).length := by simp [hdistB]
    rw [jordanPartitionAt_of_lt A hkA, jordanPartitionAt_of_lt B hkB]
    have hgetA : (distinctEigenvalues A)[0]'hkA = 0 := by simp [hdistA]
    have hgetB : (distinctEigenvalues B)[0]'hkB = 0 := by simp [hdistB]
    rw [hgetA, hgetB]
    have hm : A.charpoly.rootMultiplicity 0 = B.charpoly.rootMultiplicity 0 := by
      rw [← Polynomial.count_roots, ← Polynomial.count_roots, hrootsA, hrootsB]
    have hpartsA : (eigenJordanPartition A 0).parts = {1} := by
      rw [eigenJordanPartition_parts_of_isSimilar_jordanNormalMatrix
        (fun i ↦ by fin_cases i <;> decide) (Matrix.IsSimilar.refl A) 0]
      have hf : (Finset.univ.filter (fun i : Fin 2 ↦ (![0, -1] : Fin 2 → ℂ) i = 0)) = {0} := by
        ext i; fin_cases i <;> simp [show (-1 : ℂ) ≠ 0 by norm_num]
      rw [hf]; rfl
    have hpartsB : (eigenJordanPartition B 0).parts = {1} := by
      rw [eigenJordanPartition_parts_of_isSimilar_jordanNormalMatrix
        (fun i ↦ by fin_cases i <;> decide) (Matrix.IsSimilar.refl B) 0]
      have hf : (Finset.univ.filter (fun i : Fin 3 ↦ (![0, -1, -1] : Fin 3 → ℂ) i = 0)) =
          {0} := by
        ext i; fin_cases i <;> simp [show (-1 : ℂ) ≠ 0 by norm_num]
      rw [hf]; rfl
    have heq_part : ∀ {m₁ m₂ : ℕ} (hm' : m₁ = m₂) (q₁ : Nat.Partition m₁) (q₂ : Nat.Partition m₂),
        q₁.parts = q₂.parts → (⟨m₁, q₁⟩ : Σ m, Nat.Partition m) = ⟨m₂, q₂⟩
      | _, _, rfl, q₁, q₂, hp => congrArg (Sigma.mk _) (Nat.Partition.ext hp)
    exact heq_part hm _ _ (hpartsA.trans hpartsB.symm)
  have hlitAB : NilpotentOrderLiteral A B := by
    rw [nilpotentOrderLiteral_iff]
    refine ⟨0, by simp [hdistA], fun _ hj ↦ absurd hj (Nat.not_lt_zero _), ?_⟩
    rw [hj0]
    exact sigmaPartitionDomLe_iff.mpr (partitionDominanceLe_iff.mpr fun _ ↦ le_rfl)
  have hlitBA : NilpotentOrderLiteral B A := by
    rw [nilpotentOrderLiteral_iff]
    refine ⟨0, by simp [hdistB], fun _ hj ↦ absurd hj (Nat.not_lt_zero _), ?_⟩
    rw [hj0]
    exact sigmaPartitionDomLe_iff.mpr (partitionDominanceLe_iff.mpr fun _ ↦ le_rfl)
  have hnot_sim : ¬ Matrix.IsSimilar A B := by
    classical
    intro hsim
    have hker := hsim.finrank_ker_sub_pow_eq (-1) 1
    rw [Matrix.finrank_ker_jordanNormalMatrix_sub_pow,
      Matrix.finrank_ker_jordanNormalMatrix_sub_pow] at hker
    have hfA : Finset.univ.filter (fun i : Fin 2 ↦ (![0, -1] : Fin 2 → ℂ) i = -1) = {1} := by
      ext i; fin_cases i <;> simp [show (0 : ℂ) ≠ -1 by norm_num]
    have hfB : Finset.univ.filter (fun i : Fin 3 ↦ (![0, -1, -1] : Fin 3 → ℂ) i = -1) =
        {1, 2} := by
      ext i; fin_cases i <;> simp [show (0 : ℂ) ≠ -1 by norm_num]
    rw [hfA, hfB] at hker
    simp at hker
  exact ⟨hlitAB, hlitBA, hnot_sim⟩

/-- **Counterexample to similarity antisymmetry for the literal `SNOLiteralLe` relation**:
the matrices $A = \mathrm{diag}(0, J_2(-1))$ and $B = \mathrm{diag}(0, -1, -1)$ satisfy both
`SNOLiteralLe A B` and `SNOLiteralLe B A`, yet `¬ Matrix.IsSimilar A B`. -/
theorem not_snoLiteralLe_antisymm_isSimilar :
    let A : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.jordanNormalMatrix ![1, 2] ![0, -1] (by decide : ∑ i : Fin 2, ![1, 2] i = 3)
    let B : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.jordanNormalMatrix ![1, 1, 1] ![0, -1, -1]
        (by decide : ∑ i : Fin 3, ![1, 1, 1] i = 3)
    SNOLiteralLe A B ∧ SNOLiteralLe B A ∧ ¬ Matrix.IsSimilar A B := by
  intro A B
  obtain ⟨hlitAB, hlitBA, hnot_sim⟩ := not_nilpotentOrderLiteral_antisymm_isSimilar
  have hspec : sortedEigenvalues A = sortedEigenvalues B :=
    sortedEigenvalues_eq_of_charpoly_eq
      (charpoly_diag_zero_j2_neg_one.trans charpoly_diag_zero_neg_one_neg_one.symm)
  exact ⟨snoLiteralLe_iff.mpr (Or.inr ⟨hspec, hlitAB⟩),
    snoLiteralLe_iff.mpr (Or.inr ⟨hspec.symm, hlitBA⟩), hnot_sim⟩

/-- Concrete witness that `NilpotentLt` (and hence `NilpotentOrderLiteral`) compares Jordan
partitions across unequal algebraic multiplicities (`m₁ ≠ m₂`) and unequal distinct-eigenvalue
counts (`K₁ ≠ K₂`), matching `\label{eq1: dom ordering}` and footnotes 2–3 of `\label{def: SNO}`:
for `A = diag(2, 1, 0)` and `B = diag(J₂(2), 0)`, `A` has partition `(1)` of `1` at `λ₁ = 2`
while `B` has partition `(2)` of `2` at `λ₁ = 2`, giving `NilpotentLt A B` at `k = 0`. -/
theorem nilpotentLt_unequal_multiplicity_witness :
    let A : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.jordanNormalMatrix ![1, 1, 1] ![2, 1, 0]
        (by decide : ∑ i : Fin 3, ![1, 1, 1] i = 3)
    let B : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.jordanNormalMatrix ![2, 1] ![2, 0] (by decide : ∑ i : Fin 2, ![2, 1] i = 3)
    (distinctEigenvalues A).length ≠ (distinctEigenvalues B).length ∧
      NilpotentOrderLiteral A B ∧ NilpotentLt A B := by
  intro A B
  have hcharA : A.charpoly =
      (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 1) * Polynomial.X := by
    rw [Matrix.charpoly_of_isUpperTriangular _ (Matrix.isUpperTriangular_jordanNormalMatrix _ _ _),
      Fin.prod_univ_three]
    have h0 := jordanNormalMatrix_diag_three ![1, 1, 1] (![2, 1, 0] : Fin 3 → ℂ) jordanSum_1_1_1
      0 ⟨0, by decide⟩ 0 (by decide)
    have h1 := jordanNormalMatrix_diag_three ![1, 1, 1] (![2, 1, 0] : Fin 3 → ℂ) jordanSum_1_1_1
      1 ⟨0, by decide⟩ 1 (by decide)
    have h2 := jordanNormalMatrix_diag_three ![1, 1, 1] (![2, 1, 0] : Fin 3 → ℂ) jordanSum_1_1_1
      2 ⟨0, by decide⟩ 2 (by decide)
    rw [h0, h1, h2, show (![2, 1, 0] : Fin 3 → ℂ) 0 = 2 from rfl,
      show (![2, 1, 0] : Fin 3 → ℂ) 1 = 1 from rfl,
      show (![2, 1, 0] : Fin 3 → ℂ) 2 = 0 from rfl]
    simp only [map_zero, sub_zero]
  have hcharB : B.charpoly =
      (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 2) * Polynomial.X := by
    rw [Matrix.charpoly_of_isUpperTriangular _ (Matrix.isUpperTriangular_jordanNormalMatrix _ _ _),
      Fin.prod_univ_three]
    have h0 := jordanNormalMatrix_diag_three ![2, 1] (![2, 0] : Fin 2 → ℂ)
      (by decide : ∑ i : Fin 2, ![2, 1] i = 3) 0 ⟨0, by decide⟩ 0 (by decide)
    have h1 := jordanNormalMatrix_diag_three ![2, 1] (![2, 0] : Fin 2 → ℂ)
      (by decide : ∑ i : Fin 2, ![2, 1] i = 3) 0 ⟨1, by decide⟩ 1 (by decide)
    have h2 := jordanNormalMatrix_diag_three ![2, 1] (![2, 0] : Fin 2 → ℂ)
      (by decide : ∑ i : Fin 2, ![2, 1] i = 3) 1 ⟨0, by decide⟩ 2 (by decide)
    rw [h0, h1, h2, show (![2, 0] : Fin 2 → ℂ) 0 = 2 from rfl,
      show (![2, 0] : Fin 2 → ℂ) 1 = 0 from rfl]
    simp only [map_zero, sub_zero]
  have hrootsA : A.charpoly.roots = {2, 1, 0} := by
    rw [hcharA, Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)) Polynomial.X_ne_zero),
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X]
    rfl
  have hrootsB : B.charpoly.roots = {2, 2, 0} := by
    rw [hcharB, Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)) Polynomial.X_ne_zero),
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X]
    rfl
  have hdistA : distinctEigenvalues A = [2, 1, 0] := by
    refine (eq_distinctEigenvalues_of_pairwise_lexLt A [2, 1, 0] ?_ fun μ ↦ ?_).symm
    · simp [List.pairwise_cons, lexLt_iff]
    · rw [hrootsA]; simp
  have hdistB : distinctEigenvalues B = [2, 0] := by
    refine (eq_distinctEigenvalues_of_pairwise_lexLt B [2, 0] ?_ fun μ ↦ ?_).symm
    · rw [List.pairwise_pair]; exact lexLt_iff.mpr (Or.inl (by norm_num))
    · rw [hrootsB]; simp
  have hpartsA : (eigenJordanPartition A 2).parts = {1} := by
    rw [eigenJordanPartition_parts_of_isSimilar_jordanNormalMatrix
      (fun i ↦ by fin_cases i <;> decide) (Matrix.IsSimilar.refl A) 2]
    have hf : (Finset.univ.filter (fun i : Fin 3 ↦ (![2, 1, 0] : Fin 3 → ℂ) i = 2)) = {0} := by
      ext i; fin_cases i <;> simp [show (1 : ℂ) ≠ 2 by norm_num, show (0 : ℂ) ≠ 2 by norm_num]
    rw [hf]; rfl
  have hpartsB : (eigenJordanPartition B 2).parts = {2} := by
    rw [eigenJordanPartition_parts_of_isSimilar_jordanNormalMatrix
      (fun i ↦ by fin_cases i <;> decide) (Matrix.IsSimilar.refl B) 2]
    have hf : (Finset.univ.filter (fun i : Fin 2 ↦ (![2, 0] : Fin 2 → ℂ) i = 2)) = {0} := by
      ext i; fin_cases i <;> simp [show (0 : ℂ) ≠ 2 by norm_num]
    rw [hf]; rfl
  have hkA : 0 < (distinctEigenvalues A).length := by simp [hdistA]
  have hkB : 0 < (distinctEigenvalues B).length := by simp [hdistB]
  have hsA : partitionSortedParts (eigenJordanPartition A 2) = [1] := by
    refine (eq_partitionSortedParts_of_perm _ [1] (List.pairwise_singleton _ _) ?_).symm
    simp [hpartsA]
  have hsB : partitionSortedParts (eigenJordanPartition B 2) = [2] := by
    refine (eq_partitionSortedParts_of_perm _ [2] (List.pairwise_singleton _ _) ?_).symm
    simp [hpartsB]
  have hdom : PartitionDominanceLt (jordanPartitionAt A 0).2 (jordanPartitionAt B 0).2 := by
    rw [jordanPartitionAt_of_lt A hkA, jordanPartitionAt_of_lt B hkB]
    have hgA : (distinctEigenvalues A)[0]'hkA = 2 := by simp [hdistA]
    have hgB : (distinctEigenvalues B)[0]'hkB = 2 := by simp [hdistB]
    rw [hgA, hgB, partitionDominanceLt_iff, partitionDominanceLe_iff]
    refine ⟨fun j ↦ ?_, fun hne ↦ ?_⟩
    · rw [partitionPartialSum_def, partitionPartialSum_def, hsA, hsB]
      rcases j with _ | j <;> simp
    · dsimp only at hne
      rw [hpartsA, hpartsB] at hne
      have hcnt := congrArg (Multiset.count 1) hne
      simp at hcnt
  refine ⟨by simp [hdistA, hdistB], ?_, ?_⟩
  · rw [nilpotentOrderLiteral_iff]
    refine ⟨0, by simp [hdistA, hdistB], fun _ hj ↦ absurd hj (Nat.not_lt_zero _), ?_⟩
    exact sigmaPartitionDomLe_iff.mpr (partitionDominanceLt_iff.mp hdom).1
  · rw [nilpotentLt_iff]
    exact ⟨0, fun _ hj ↦ absurd hj (Nat.not_lt_zero _), sigmaPartitionDomLt_iff.mpr hdom⟩

end Papers.arxiv_2510_08579
