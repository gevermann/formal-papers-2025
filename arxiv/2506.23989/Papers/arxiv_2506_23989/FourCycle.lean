module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Balla, Lianna Hambardzumyan, István
   Tomon, "Factorization norms and an inverse theorem for MaxCut", arXiv:2506.23989,
   https://arxiv.org/abs/2506.23989, DOI: https://doi.org/10.1007/s00208-026-03355-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23989.MonoRectangle
import Mathlib.Data.Nat.Log

/-!
# Four-Cycle-Free Matrices, Zarankiewicz Bound, CHHS Matrices, and Smallest Eigenvalue (§6–7)

This module formalizes Sections 6 and 7 together with Theorems 1.5, 1.6, 2.2, and 2.3 of Balla,
Hambardzumyan, and Tomon (`arXiv:2506.23989`):

* `lemma_regularize` (**Lemma 6.1**, `lemma:regularize`): one-sided degree regularization of a
  Boolean matrix while preserving bipartite average degree up to a factor `1 / 3`.
* `claim_bin_eigenvalues` (**Claim in Lemma 6.2**) and `lemma_c4_free` (**Lemma 6.2**,
  `lemma:C4-free`): every `C₄`-free Boolean matrix of average degree at least `d` satisfies
  `gamma2 M ≥ c * √d`.
* `thm_four_cycle` (**Theorem 1.5**, `thm:four_cycle`): `gamma2 M = Θ(√(matrixDegeneracy M))` for
  every `C₄`-free Boolean matrix `M`.
* `thm_chhs_mod` and `thm_chhs_int` (**Theorem 2.2**): `gamma2 (P_p(q, p)) = Θ(√q)` for prime `p`
  and `1 ≤ q ≤ p - 1`, and `gamma2 (P(q, p)) = Θ(min(√q, p^{1/4}))` for all `1 ≤ q ≤ p - 1`; plus
  standard-Lean-axioms counterexamples `not_isFourCycleFree_chhsModMatrix_six` and
  `not_exists_const_le_gamma2_chhsModMatrix_unrestricted` showing that primality of `p` is
  essential for the modular lower bound `gamma2 (P_p(q, p)) = Ω(√q)`.
-/

public section

open scoped BigOperators Kronecker Matrix
open PaperLib PaperLib.Matrix

namespace Papers.arxiv_2506_23989

variable {m n V : Type*}

/-! ### Lemma 6.1: One-sided regularization of bipartite graphs -/

/-- A submatrix of `M` attaining the maximum bipartite average degree `d₀ > 0` has minimum row and
column degree at least `d₀ / 2`. -/
private theorem exists_max_avgDegree_submatrix [Fintype m] [Fintype n]
    {M : Matrix m n ℝ} (_hM : IsBooleanMatrix M) {d : ℝ} (hd0 : 0 < d)
    (hd : d ≤ matrixAvgDegree M) :
    ∃ (A : Finset m) (B : Finset n) (d₀ : ℝ),
      A.Nonempty ∧ B.Nonempty ∧
      d ≤ d₀ ∧
      matrixAvgDegree (M.submatrix (fun i : A ↦ i.1) (fun j : B ↦ j.1)) = d₀ ∧
      (∀ i ∈ A, d₀ / 2 ≤ ∑ j ∈ B, M i j) ∧
      (∀ j ∈ B, d₀ / 2 ≤ ∑ i ∈ A, M i j) := by
  classical
  let avg : Finset m × Finset n → ℝ := fun p ↦
    matrixAvgDegree (M.submatrix (fun i : p.1 ↦ i.1) (fun j : p.2 ↦ j.1))
  obtain ⟨⟨A, B⟩, _, hmax⟩ :=
    (Finset.univ : Finset (Finset m × Finset n)).exists_max_image avg Finset.univ_nonempty
  set d₀ : ℝ := avg (A, B)
  have huniv : avg (Finset.univ, Finset.univ) = matrixAvgDegree M := by
    simp [avg, matrixAvgDegree_eq_div, oneCount_eq_sum]
  have hdd₀ : d ≤ d₀ := hd.trans (huniv ▸ hmax (Finset.univ, Finset.univ) (Finset.mem_univ _))
  have hd₀_pos : 0 < d₀ := hd0.trans_le hdd₀
  have hAne : A.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have : d₀ = 0 := by
      simp [d₀, avg, matrixAvgDegree_eq_div, oneCount_submatrix, rectSum_eq_sum, h]
    linarith
  have hBne : B.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have : d₀ = 0 := by
      simp [d₀, avg, matrixAvgDegree_eq_div, oneCount_submatrix, rectSum_eq_sum, h]
    linarith
  have hAB_pos : (0 : ℝ) < (A.card : ℝ) + B.card := by
    exact_mod_cast Nat.add_pos_left hAne.card_pos B.card
  have hrect_eq : 2 * rectSum M A B = d₀ * ((A.card : ℝ) + B.card) := by
    have : 2 * rectSum M A B / ((A.card : ℝ) + B.card) = d₀ := by
      simp [d₀, avg, matrixAvgDegree_eq_div, oneCount_submatrix, Fintype.card_coe]
    exact (div_eq_iff hAB_pos.ne').mp this
  refine ⟨A, B, d₀, hAne, hBne, hdd₀, rfl, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · by_contra hlt; push Not at hlt
    let A' := A.erase i
    have hA'c : (A'.card : ℝ) + 1 = A.card := by exact_mod_cast Finset.card_erase_add_one hi
    have hsum : rectSum M A' B + ∑ j ∈ B, M i j = rectSum M A B :=
      Finset.sum_erase_add A (fun x ↦ ∑ j ∈ B, M x j) hi
    have hpos' : (0 : ℝ) < (A'.card : ℝ) + B.card := by
      have : (0 : ℝ) < B.card := Nat.cast_pos.mpr hBne.card_pos; linarith
    have hle : avg (A', B) ≤ d₀ := hmax (A', B) (Finset.mem_univ _)
    simp only [avg, matrixAvgDegree_eq_div, oneCount_submatrix, Fintype.card_coe] at hle
    have hmul := (div_le_iff₀ hpos').mp hle
    have h1 : d₀ * ((A.card : ℝ) + B.card) = d₀ * ((A'.card : ℝ) + B.card) + d₀ := by
      rw [← hA'c]; ring
    linarith
  · by_contra hlt; push Not at hlt
    let B' := B.erase j
    have hB'c : (B'.card : ℝ) + 1 = B.card := by exact_mod_cast Finset.card_erase_add_one hj
    have hsum : rectSum M A B' + ∑ i ∈ A, M i j = rectSum M A B := by
      simp only [rectSum_eq_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_erase_add B (fun y ↦ M i y) hj
    have hpos' : (0 : ℝ) < (A.card : ℝ) + B'.card := by
      have : (0 : ℝ) < A.card := Nat.cast_pos.mpr hAne.card_pos; linarith
    have hle : avg (A, B') ≤ d₀ := hmax (A, B') (Finset.mem_univ _)
    simp only [avg, matrixAvgDegree_eq_div, oneCount_submatrix, Fintype.card_coe] at hle
    have hmul := (div_le_iff₀ hpos').mp hle
    have h1 : d₀ * ((A.card : ℝ) + B.card) = d₀ * ((A.card : ℝ) + B'.card) + d₀ := by
      rw [← hB'c]; ring
    linarith

/-- **Lemma 6.1 (`lemma:regularize`)**: every Boolean matrix `M ∈ {0, 1}^{m × n}` of bipartite
average degree at least `d > 0` contains a nonempty submatrix `N = M[A' × B']` of bipartite average
degree `d' ≥ d / 3` such that every row and column of `N` has at least `d' / 2` ones, and either
`rowL2Norm N ^ 2 ≤ 6 * d'` or `colL2Norm N ^ 2 ≤ 6 * d'`. -/
theorem lemma_regularize [Fintype m] [Fintype n] {M : Matrix m n ℝ} (hM : IsBooleanMatrix M)
    {d : ℝ} (hd0 : 0 < d) (hd : d ≤ matrixAvgDegree M) :
    ∃ (A' : Finset m) (B' : Finset n) (d' : ℝ),
      A'.Nonempty ∧ B'.Nonempty ∧
      d / 3 ≤ d' ∧
      matrixAvgDegree (M.submatrix (fun i : A' ↦ i.1) (fun j : B' ↦ j.1)) = d' ∧
      (∀ i ∈ A', d' / 2 ≤ ∑ j ∈ B', M i j) ∧
      (∀ j ∈ B', d' / 2 ≤ ∑ i ∈ A', M i j) ∧
      (rowL2Norm (M.submatrix (fun i : A' ↦ i.1) (fun j : B' ↦ j.1)) ^ 2 ≤ 6 * d' ∨
       colL2Norm (M.submatrix (fun i : A' ↦ i.1) (fun j : B' ↦ j.1)) ^ 2 ≤ 6 * d') := by
  classical
  obtain ⟨A₀, B₀, d₀, hA₀ne, hB₀ne, hdd₀, hd₀_eq, hrow₀, hcol₀⟩ :=
    exists_max_avgDegree_submatrix hM hd0 hd
  have hd₀_pos : 0 < d₀ := hd0.trans_le hdd₀
  have hA₀p : (0 : ℝ) < A₀.card := Nat.cast_pos.mpr hA₀ne.card_pos
  have hB₀p : (0 : ℝ) < B₀.card := Nat.cast_pos.mpr hB₀ne.card_pos
  have hrect₀ : 2 * rectSum M A₀ B₀ = d₀ * ((A₀.card : ℝ) + B₀.card) := by
    simp only [matrixAvgDegree_eq_div, oneCount_submatrix, Fintype.card_coe] at hd₀_eq
    exact (div_eq_iff (by positivity)).mp hd₀_eq
  by_cases hcmp : B₀.card ≤ A₀.card
  · -- Prune rows in `A₀` of degree `> 2 * d₀`.
    have hcmp' : (B₀.card : ℝ) ≤ A₀.card := by exact_mod_cast hcmp
    let A₁ : Finset m := A₀.filter fun i ↦ ∑ j ∈ B₀, M i j ≤ 2 * d₀
    have hA₁c : (A₀.card : ℝ) / 2 ≤ (A₁.card : ℝ) := by
      let C := A₀ \ A₁
      have hpart : (C.card : ℝ) + A₁.card = A₀.card := by
        exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ A₀)
      have hbad : (C.card : ℝ) * (2 * d₀) ≤ rectSum M A₀ B₀ := by
        have h1 : (C.card : ℝ) * (2 * d₀) ≤ ∑ i ∈ C, ∑ j ∈ B₀, M i j := by
          simpa using Finset.card_nsmul_le_sum C (fun i ↦ ∑ j ∈ B₀, M i j) (2 * d₀) fun i hi ↦
            le_of_not_ge fun hle ↦ (Finset.mem_sdiff.mp hi).2
              (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, hle⟩)
        exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          fun i _ _ ↦ Finset.sum_nonneg fun j _ ↦ hM.nonneg i j)
      have : (C.card : ℝ) * d₀ ≤ ((A₀.card : ℝ) / 2) * d₀ := by nlinarith
      linarith [le_of_mul_le_mul_right this hd₀_pos]
    have hA₁p : (0 : ℝ) < A₁.card := by linarith
    have havg₁ : d₀ / 3 ≤ matrixAvgDegree (M.submatrix (fun i : A₁ ↦ i.1) (fun j : B₀ ↦ j.1)) := by
      rw [matrixAvgDegree_eq_div, oneCount_submatrix, Fintype.card_coe, Fintype.card_coe,
        le_div_iff₀ (by positivity)]
      have h1 : (A₁.card : ℝ) * (d₀ / 2) ≤ rectSum M A₁ B₀ := by
        simpa [rectSum_eq_sum] using Finset.card_nsmul_le_sum A₁ (fun i ↦ ∑ j ∈ B₀, M i j) (d₀ / 2)
          fun i hi ↦ hrow₀ i (Finset.filter_subset _ A₀ hi)
      nlinarith
    obtain ⟨S, T, d', hSne, hTne, hd', hd'_eq, hrS, hcT⟩ :=
      exists_max_avgDegree_submatrix (hM.submatrix (fun i : A₁ ↦ i.1) (fun j : B₀ ↦ j.1))
        (by positivity : 0 < d₀ / 3) havg₁
    let A' : Finset m := S.image Subtype.val
    let B' : Finset n := T.image Subtype.val
    have hA'c : A'.card = S.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hB'c : B'.card = T.card := Finset.card_image_of_injective _ Subtype.val_injective
    have havg' : matrixAvgDegree (M.submatrix (fun i : A' ↦ i.1) (fun j : B' ↦ j.1)) = d' := by
      rw [← hd'_eq]
      simp only [matrixAvgDegree_eq_div, oneCount_submatrix, Fintype.card_coe, hA'c, hB'c,
        rectSum_eq_sum, A', B']
      congr 2; rw [Finset.sum_image fun _ _ _ _ h ↦ Subtype.val_injective h]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_image fun _ _ _ _ h ↦ Subtype.val_injective h
    refine ⟨A', B', d', hSne.image _, hTne.image _, (by linarith), havg',
      fun i hi ↦ ?_, fun j hj ↦ ?_, Or.inl ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      simpa [B', Finset.sum_image fun _ _ _ _ h ↦ Subtype.val_injective h] using hrS x hx
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
      simpa [A', Finset.sum_image fun _ _ _ _ h ↦ Subtype.val_injective h] using hcT y hy
    · have hd'nn : 0 ≤ 6 * d' := by linarith
      have hr : rowL2Norm (M.submatrix (fun i : A' ↦ i.1) (fun j : B' ↦ j.1)) ≤ √(6 * d') :=
        (rowL2Norm_le_iff (Real.sqrt_nonneg _)).mpr fun x ↦ Real.sqrt_le_sqrt <| by
          obtain ⟨a, _, ha⟩ := Finset.mem_image.mp x.2
          have haA₁ : x.1 ∈ A₁ := ha ▸ a.2
          have hB'sub : B' ⊆ B₀ := fun y hy ↦ by
            obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy; exact b.2
          calc ∑ y : B', (M x.1 y.1) ^ 2 = ∑ y ∈ B', M x.1 y := by
                simp_rw [hM.sq_eq]; exact Finset.sum_coe_sort B' (fun y ↦ M x.1 y)
            _ ≤ ∑ y ∈ B₀, M x.1 y :=
                Finset.sum_le_sum_of_subset_of_nonneg hB'sub fun y _ _ ↦ hM.nonneg x.1 y
            _ ≤ 2 * d₀ := (Finset.mem_filter.mp haA₁).2
            _ ≤ 6 * d' := by linarith
      exact (pow_le_pow_left₀ (rowL2Norm_nonneg _) hr 2).trans_eq (Real.sq_sqrt hd'nn)
  · -- Symmetric case `A₀.card < B₀.card`: prune columns in `B₀` of degree `> 2 * d₀`.
    have hcmp' : (A₀.card : ℝ) ≤ B₀.card := by exact_mod_cast (show A₀.card ≤ B₀.card by omega)
    let B₁ : Finset n := B₀.filter fun j ↦ ∑ i ∈ A₀, M i j ≤ 2 * d₀
    have hB₁c : (B₀.card : ℝ) / 2 ≤ (B₁.card : ℝ) := by
      let C := B₀ \ B₁
      have hpart : (C.card : ℝ) + B₁.card = B₀.card := by
        exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ B₀)
      have hbad : (C.card : ℝ) * (2 * d₀) ≤ rectSum M A₀ B₀ := by
        have h1 : (C.card : ℝ) * (2 * d₀) ≤ ∑ j ∈ C, ∑ i ∈ A₀, M i j := by
          simpa using Finset.card_nsmul_le_sum C (fun j ↦ ∑ i ∈ A₀, M i j) (2 * d₀) fun j hj ↦
            le_of_not_ge fun hle ↦ (Finset.mem_sdiff.mp hj).2
              (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj).1, hle⟩)
        have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j ↦ ∑ i ∈ A₀, M i j)
          (s := C) (t := B₀) Finset.sdiff_subset
          fun j _ _ ↦ Finset.sum_nonneg fun i _ ↦ hM.nonneg i j
        exact h1.trans (h2.trans_eq Finset.sum_comm)
      have : (C.card : ℝ) * d₀ ≤ ((B₀.card : ℝ) / 2) * d₀ := by nlinarith
      linarith [le_of_mul_le_mul_right this hd₀_pos]
    have hB₁p : (0 : ℝ) < B₁.card := by linarith
    have havg₁ : d₀ / 3 ≤ matrixAvgDegree (M.submatrix (fun i : A₀ ↦ i.1) (fun j : B₁ ↦ j.1)) := by
      rw [matrixAvgDegree_eq_div, oneCount_submatrix, Fintype.card_coe, Fintype.card_coe,
        le_div_iff₀ (by positivity)]
      have h1 : (B₁.card : ℝ) * (d₀ / 2) ≤ ∑ j ∈ B₁, ∑ i ∈ A₀, M i j := by
        simpa using Finset.card_nsmul_le_sum B₁ (fun j ↦ ∑ i ∈ A₀, M i j) (d₀ / 2)
          fun j hj ↦ hcol₀ j (Finset.filter_subset _ B₀ hj)
      have h1' : (B₁.card : ℝ) * (d₀ / 2) ≤ rectSum M A₀ B₁ := h1.trans_eq Finset.sum_comm
      nlinarith
    obtain ⟨S, T, d', hSne, hTne, hd', hd'_eq, hrS, hcT⟩ :=
      exists_max_avgDegree_submatrix (hM.submatrix (fun i : A₀ ↦ i.1) (fun j : B₁ ↦ j.1))
        (by positivity : 0 < d₀ / 3) havg₁
    let A' : Finset m := S.image Subtype.val
    let B' : Finset n := T.image Subtype.val
    have hA'c : A'.card = S.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hB'c : B'.card = T.card := Finset.card_image_of_injective _ Subtype.val_injective
    have havg' : matrixAvgDegree (M.submatrix (fun i : A' ↦ i.1) (fun j : B' ↦ j.1)) = d' := by
      rw [← hd'_eq]
      simp only [matrixAvgDegree_eq_div, oneCount_submatrix, Fintype.card_coe, hA'c, hB'c,
        rectSum_eq_sum, A', B']
      congr 2; rw [Finset.sum_image fun _ _ _ _ h ↦ Subtype.val_injective h]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_image fun _ _ _ _ h ↦ Subtype.val_injective h
    refine ⟨A', B', d', hSne.image _, hTne.image _, (by linarith), havg',
      fun i hi ↦ ?_, fun j hj ↦ ?_, Or.inr ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      simpa [B', Finset.sum_image fun _ _ _ _ h ↦ Subtype.val_injective h] using hrS x hx
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
      simpa [A', Finset.sum_image fun _ _ _ _ h ↦ Subtype.val_injective h] using hcT y hy
    · have hd'nn : 0 ≤ 6 * d' := by linarith
      have hc : colL2Norm (M.submatrix (fun i : A' ↦ i.1) (fun j : B' ↦ j.1)) ≤ √(6 * d') :=
        (colL2Norm_le_iff (Real.sqrt_nonneg _)).mpr fun y ↦ Real.sqrt_le_sqrt <| by
          obtain ⟨b, _, hb⟩ := Finset.mem_image.mp y.2
          have hbB₁ : y.1 ∈ B₁ := hb ▸ b.2
          have hA'sub : A' ⊆ A₀ := fun x hx ↦ by
            obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx; exact a.2
          calc ∑ x : A', (M x.1 y.1) ^ 2 = ∑ x ∈ A', M x y.1 := by
                simp_rw [hM.sq_eq]; exact Finset.sum_coe_sort A' (fun x ↦ M x y.1)
            _ ≤ ∑ x ∈ A₀, M x y.1 :=
                Finset.sum_le_sum_of_subset_of_nonneg hA'sub fun x _ _ ↦ hM.nonneg x y.1
            _ ≤ 2 * d₀ := (Finset.mem_filter.mp hbB₁).2
            _ ≤ 6 * d' := by linarith
      exact (pow_le_pow_left₀ (colL2Norm_nonneg _) hc 2).trans_eq (Real.sq_sqrt hd'nn)

/-! ### Claim in Lemma 6.2, Lemma 6.2 (`lemma:C4-free`), and Theorem 1.5 (`thm:four_cycle`) -/

/-- **Claim in Lemma 6.2 (second-moment / Paley–Zygmund eigenvalue tail bound)**: if `B` is an
`s × s` real positive semidefinite matrix with `B.trace ≥ s * α` and
`∑ i, ∑ j, (B i j) ^ 2 ≤ K * s * α ^ 2` (`α > 0`, `K > 0`), then at least `s / (4 * K)` eigenvalues
of `B` are at least `α / 2`. -/
theorem claim_bin_eigenvalues {α_idx : Type*} [Fintype α_idx] [DecidableEq α_idx]
    {B : Matrix α_idx α_idx ℝ} (hB : B.PosSemidef) {α K : ℝ} (hα : 0 < α) (hK : 0 < K)
    (htr : (Fintype.card α_idx : ℝ) * α ≤ B.trace)
    (hfrob : (∑ i : α_idx, ∑ j : α_idx, (B i j) ^ 2) ≤ K * (Fintype.card α_idx : ℝ) * α ^ 2) :
    (Fintype.card α_idx : ℝ) / (4 * K) ≤
      ((Finset.univ.filter fun k : Fin (Fintype.card α_idx) ↦
        α / 2 ≤ hB.isHermitian.eigenvalues₀ k).card : ℝ) := by
  classical
  set s : ℕ := Fintype.card α_idx
  by_cases hs0 : s = 0
  · simp [s, hs0]
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs0)
  let hH := hB.isHermitian
  let ev := hH.eigenvalues₀
  -- Express `trace B` and `∑ i, ∑ j, (B i j) ^ 2 = trace (B ^ 2)` in terms of `ev`.
  have hsum_ev : (∑ k : Fin s, ev k) = B.trace := by
    rw [hH.trace_eq_sum_eigenvalues]
    exact Fintype.sum_equiv (Fintype.equivOfCardEq (by simp)) ev hH.eigenvalues
      fun k ↦ by simp [ev, Matrix.IsHermitian.eigenvalues]
  have hsum_sq : (∑ k : Fin s, ev k ^ 2) = ∑ i : α_idx, ∑ j : α_idx, (B i j) ^ 2 := by
    have htr2 : (B * B).trace = ∑ i : α_idx, ∑ j : α_idx, (B i j) ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hsym : B j i = B i j := by simpa using congrFun (congrFun hH.eq i) j
      rw [hsym, sq]
    rw [← htr2]
    let U : Matrix α_idx α_idx ℝ := ↑hH.eigenvectorUnitary
    have hspec : B = U * Matrix.diagonal hH.eigenvalues * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
    have hUTU : star U * U = 1 := hH.eigenvectorUnitary.2.1
    have hB2 : B * B = U * Matrix.diagonal (fun i ↦ hH.eigenvalues i ^ 2) * star U := by
      calc B * B = (U * Matrix.diagonal hH.eigenvalues) * (star U * U) *
              (Matrix.diagonal hH.eigenvalues * star U) := by
            nth_rw 1 [hspec]; nth_rw 2 [hspec]; simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal hH.eigenvalues * Matrix.diagonal hH.eigenvalues) * star U := by
            rw [hUTU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i ↦ hH.eigenvalues i ^ 2) * star U := by
            rw [Matrix.diagonal_mul_diagonal]; simp_rw [sq]
    rw [hB2, Matrix.trace_mul_cycle, hUTU, Matrix.one_mul, Matrix.trace_diagonal]
    exact Fintype.sum_equiv (Fintype.equivOfCardEq (by simp))
      (fun k ↦ ev k ^ 2) (fun i ↦ hH.eigenvalues i ^ 2)
      fun k ↦ by simp [ev, Matrix.IsHermitian.eigenvalues]
  let good : Finset (Fin s) := Finset.univ.filter fun k ↦ α / 2 ≤ ev k
  let bad : Finset (Fin s) := Finset.univ \ good
  have hbad_le : ∑ k ∈ bad, ev k ≤ (s : ℝ) * (α / 2) := by
    calc ∑ k ∈ bad, ev k ≤ (bad.card : ℝ) * (α / 2) := by
          simpa using Finset.sum_le_card_nsmul bad ev (α / 2) fun k hk ↦
            le_of_not_ge fun hge ↦ (Finset.mem_sdiff.mp hk).2
              (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hge⟩)
      _ ≤ (s : ℝ) * (α / 2) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (bad.card_le_univ.trans_eq (Fintype.card_fin s))) (by positivity)
  have hgood_ge : (s : ℝ) * α / 2 ≤ ∑ k ∈ good, ev k := by
    have hsplit : (∑ k ∈ good, ev k) + (∑ k ∈ bad, ev k) = B.trace := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ good), hsum_ev]
    linarith
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt good ev (fun _ ↦ (1 : ℝ))
  have hcs_sq : ((s : ℝ) * α / 2) ^ 2 ≤ (good.card : ℝ) * (K * (s : ℝ) * α ^ 2) := by
    have h1 := pow_le_pow_left₀ (by positivity) (hgood_ge.trans (by simpa using hcs)) 2
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (Nat.cast_nonneg _)] at h1
    have h2 : ∑ k ∈ good, ev k ^ 2 ≤ K * (s : ℝ) * α ^ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ good)
        fun _ _ _ ↦ sq_nonneg _).trans (hsum_sq.trans_le hfrob)
    calc ((s : ℝ) * α / 2) ^ 2 ≤ (∑ k ∈ good, ev k ^ 2) * (good.card : ℝ) := by simpa using h1
      _ ≤ (K * (s : ℝ) * α ^ 2) * (good.card : ℝ) :=
          mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
      _ = (good.card : ℝ) * (K * (s : ℝ) * α ^ 2) := mul_comm _ _
  rw [div_le_iff₀ (by positivity)]
  have hmul : ((s : ℝ) / 4) * ((s : ℝ) * α ^ 2) ≤
      ((good.card : ℝ) * K) * ((s : ℝ) * α ^ 2) := by linarith
  have := le_of_mul_le_mul_right hmul (by positivity : 0 < (s : ℝ) * α ^ 2)
  linarith

/-- Core spectral lower bound of Lemma 6.2 when all column sums lie in `[d / 2, 6 * d]` and all row
sums are at least `d / 2` with `d ≥ 300000`. -/
private theorem gamma2_ge_of_c4_free_col_reg [Fintype m] [Fintype n] [Nonempty n]
    {N : Matrix m n ℝ} (hN : IsBooleanMatrix N) (hc4 : IsFourCycleFree N)
    {d : ℝ} (hd_big : 300000 ≤ d)
    (hrow_lo : ∀ i : m, d / 2 ≤ ∑ j : n, N i j)
    (hcol_lo : ∀ j : n, d / 2 ≤ ∑ i : m, N i j)
    (hcol_hi : ∀ j : n, ∑ i : m, N i j ≤ 6 * d) :
    √d / 200000 ≤ gamma2 N := by
  classical
  have hd0 : 0 < d := by linarith
  let deg : m → ℝ := fun i ↦ ∑ j : n, N i j
  have hdeg_pos : ∀ i, 0 < deg i := fun i ↦ lt_of_lt_of_le (by positivity) (hrow_lo i)
  have hdeg_le_n : ∀ i, deg i ≤ (Fintype.card n : ℝ) := fun i ↦
    (Finset.sum_le_sum fun j _ ↦ hN.le_one i j).trans_eq (by simp)
  set f : ℝ := oneCount N
  have hnc_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hf_ge : d * (Fintype.card n : ℝ) / 2 ≤ f := by
    have h1 : (Fintype.card n : ℝ) * (d / 2) ≤ ∑ j : n, ∑ i : m, N i j := by
      simpa using Finset.card_nsmul_le_sum Finset.univ (fun j ↦ ∑ i : m, N i j) (d / 2)
        fun j _ ↦ hcol_lo j
    have h2 : (∑ j : n, ∑ i : m, N i j) = f := by simp [f, oneCount_eq_sum, Finset.sum_comm]
    linarith
  have hf_pos : 0 < f := lt_of_lt_of_le (by positivity) hf_ge
  have hfn_pos : 0 < f * (Fintype.card n : ℝ) := mul_pos hf_pos hnc_pos
  -- Choose unit vectors `u i = √(deg i / f)` and `v j = 1 / √|n|`; work with `A = Nᵀ ∘ (v uᵀ)` so
  -- that `B := Aᵀ * A ∈ ℝ^{m × m}` has `∑ k, √(λ_k(B)) = traceNorm A ≤ gamma2 Nᵀ = gamma2 N`!
  let u : m → ℝ := fun i ↦ √(deg i / f)
  let v : n → ℝ := fun _ ↦ 1 / √(Fintype.card n : ℝ)
  have hu1 : ∑ i : m, u i ^ 2 = 1 := by
    simp_rw [u, Real.sq_sqrt (div_nonneg (hdeg_pos _).le hf_pos.le), ← Finset.sum_div]
    exact div_self hf_pos.ne'
  have hv1 : ∑ j : n, v j ^ 2 = 1 := by
    simp [v, Real.sq_sqrt hnc_pos.le]
  let A : Matrix n m ℝ := hadamard Nᵀ (Matrix.vecMulVec v u)
  have htr_le_γ : traceNorm A ≤ gamma2 N :=
    (traceNorm_hadamard_vecMulVec_le_gamma2 Nᵀ hv1.le hu1.le).trans_eq (gamma2_transpose N)
  let B : Matrix m m ℝ := Aᵀ * A
  have hBpsd : B.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; simp [B, Matrix.mul_apply, mul_comm], fun x ↦ ?_⟩
    have heq : star x ⬝ᵥ B *ᵥ x = ∑ j : n, (∑ i : m, A j i * x i) ^ 2 := by
      simp only [B, star_trivial, dotProduct, Matrix.mulVec, Matrix.mul_apply,
        Matrix.transpose_apply]
      calc ∑ a : m, x a * ∑ b : m, (∑ j : n, A j a * A j b) * x b
          = ∑ a : m, ∑ j : n, ∑ b : m, (A j a * x a) * (A j b * x b) :=
            Finset.sum_congr rfl fun a _ ↦ by
              rw [Finset.mul_sum,
                Finset.sum_congr rfl fun b _ ↦ by rw [Finset.sum_mul, Finset.mul_sum],
                Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
        _ = ∑ j : n, (∑ i : m, A j i * x i) ^ 2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [sq, Finset.sum_mul]
            exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
    rw [heq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hBH : B.IsHermitian := hBpsd.isHermitian
  -- Bound `∑ k : Fin |m|, √(hBH.eigenvalues₀ k) ≤ traceNorm A` by trace duality on `B = Aᵀ * A`.
  have htr_ge : (∑ k : Fin (Fintype.card m), √(hBH.eigenvalues₀ k)) ≤ traceNorm A := by
    let ub := hBH.eigenvectorBasis
    let ev := hBH.eigenvalues
    let posS : Finset m := Finset.univ.filter fun i : m ↦ 0 < ev i
    let TA : EuclideanSpace ℝ m → EuclideanSpace ℝ n := fun x ↦ WithLp.toLp 2 (A *ᵥ x.ofLp)
    have hTA_inner : ∀ i i' : m,
        @inner ℝ _ _ (TA (ub i)) (TA (ub i')) = if i = i' then ev i else 0 := fun i i' ↦ by
      have h1 : @inner ℝ _ _ (TA (ub i)) (TA (ub i')) =
          @inner ℝ _ _ (ub i) (WithLp.toLp 2 (B *ᵥ (ub i').ofLp)) := by
        simp only [TA, B, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
        calc ∑ j : n, (∑ b : m, A j b * (ub i').ofLp b) * (∑ a : m, A j a * (ub i).ofLp a)
            = ∑ j : n, ∑ a : m, ∑ b : m,
                (A j a * A j b) * (ub i').ofLp b * (ub i).ofLp a :=
              Finset.sum_congr rfl fun j _ ↦ by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun a _ ↦ by
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by ring
          _ = ∑ a : m, (∑ b : m, (∑ j : n, A j a * A j b) * (ub i').ofLp b) * (ub i).ofLp a := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              simp_rw [← Finset.sum_mul]
              congr 1; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun b _ ↦ (Finset.sum_mul _ _ _).symm
      have heig : (WithLp.toLp 2 (B *ᵥ (ub i').ofLp) : EuclideanSpace ℝ m) = ev i' • ub i' := by
        ext a; exact congrFun (hBH.mulVec_eigenvectorBasis i') a
      rw [h1, heig, inner_smul_right, orthonormal_iff_ite.mp ub.orthonormal i i']
      split_ifs with h
      · subst h; ring
      · ring
    let w : posS → EuclideanSpace ℝ n := fun s ↦ (1 / √(ev s.1)) • TA (ub s.1)
    have hw_on : Orthonormal ℝ w := by
      rw [orthonormal_iff_ite]
      intro s t
      have hs : 0 < ev s.1 := (Finset.mem_filter.mp s.2).2
      have ht : 0 < ev t.1 := (Finset.mem_filter.mp t.2).2
      simp only [w, inner_smul_left, inner_smul_right, conj_trivial, hTA_inner, Subtype.ext_iff]
      split_ifs with h
      · rw [← h]
        have hsq : √(ev s.1) * √(ev s.1) = ev s.1 := Real.mul_self_sqrt hs.le
        have hsp : √(ev s.1) ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
        field_simp [hsp]; linarith
      · ring
    have hu_on : Orthonormal ℝ (fun s : posS ↦ ub s.1) :=
      ub.orthonormal.comp Subtype.val Subtype.val_injective
    let Z : Matrix n m ℝ := Matrix.of fun j i ↦ ∑ s : posS, (w s).ofLp j * (ub s.1).ofLp i
    have hZ_op : ∀ (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m),
        ∑ j : n, ∑ i : m, Z j i * x.ofLp j * y.ofLp i ≤ 1 * ‖x‖ * ‖y‖ := fun x y ↦ by
      have hrew : (∑ j : n, ∑ i : m, Z j i * x.ofLp j * y.ofLp i) =
          ∑ s : posS, @inner ℝ _ _ (w s) x * @inner ℝ _ _ (ub s.1) y := by
        simp only [Z, Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        calc ∑ j : n, ∑ i : m, (∑ s : posS, (w s).ofLp j * (ub s.1).ofLp i) * x.ofLp j * y.ofLp i
            = ∑ j : n, ∑ s : posS, ∑ i : m,
                (x.ofLp j * (w s).ofLp j) * (y.ofLp i * (ub s.1).ofLp i) :=
              Finset.sum_congr rfl fun j _ ↦ by
                simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
          _ = ∑ s : posS, (∑ j : n, x.ofLp j * (w s).ofLp j) *
                (∑ i : m, y.ofLp i * (ub s.1).ofLp i) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hrew, one_mul]
      calc ∑ s : posS, @inner ℝ _ _ (w s) x * @inner ℝ _ _ (ub s.1) y
          ≤ √(∑ s : posS, @inner ℝ _ _ (w s) x ^ 2) *
              √(∑ s : posS, @inner ℝ _ _ (ub s.1) y ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt _ _ _
        _ ≤ ‖x‖ * ‖y‖ := mul_le_mul
            (Real.sqrt_le_iff.mpr ⟨norm_nonneg x, by simpa using hw_on.sum_inner_products_le x⟩)
            (Real.sqrt_le_iff.mpr ⟨norm_nonneg y, by simpa using hu_on.sum_inner_products_le y⟩)
            (Real.sqrt_nonneg _) (norm_nonneg x)
    have hpair : (∑ s : posS, √(ev s.1)) = ∑ j : n, ∑ i : m, Z j i * A j i := by
      have hterm : ∀ s : posS,
          (∑ j : n, ∑ i : m, (w s).ofLp j * (ub s.1).ofLp i * A j i) = √(ev s.1) := fun s ↦ by
        have hs : 0 < ev s.1 := (Finset.mem_filter.mp s.2).2
        have h1 : (∑ j : n, ∑ i : m, (w s).ofLp j * (ub s.1).ofLp i * A j i) =
            @inner ℝ _ _ (w s) (TA (ub s.1)) := by
          simp only [TA, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
            Matrix.mulVec, dotProduct, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
        rw [h1]; simp only [w, inner_smul_left, conj_trivial, hTA_inner, ↓reduceIte]
        have hsp : √(ev s.1) ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
        have hsq := Real.mul_self_sqrt hs.le
        field_simp [hsp]; linarith
      calc ∑ s : posS, √(ev s.1)
          = ∑ s : posS, ∑ j : n, ∑ i : m, (w s).ofLp j * (ub s.1).ofLp i * A j i :=
            Finset.sum_congr rfl fun s _ ↦ (hterm s).symm
        _ = ∑ j : n, ∑ i : m, Z j i * A j i := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ ↦ by simp [Z, Finset.sum_mul]
    have hsum_all : (∑ k : Fin (Fintype.card m), √(hBH.eigenvalues₀ k)) =
        ∑ s : posS, √(ev s.1) := by
      have h1 : (∑ k : Fin (Fintype.card m), √(hBH.eigenvalues₀ k)) = ∑ i : m, √(ev i) :=
        Fintype.sum_equiv (Fintype.equivOfCardEq (by simp))
          (fun k ↦ √(hBH.eigenvalues₀ k)) (fun i ↦ √(ev i))
          fun k ↦ by simp [ev, Matrix.IsHermitian.eigenvalues]
      rw [h1, Finset.sum_coe_sort posS (fun i ↦ √(ev i))]
      exact (Finset.sum_subset (Finset.subset_univ posS) fun i _ hi ↦
        Real.sqrt_eq_zero_of_nonpos (not_lt.mp fun hp ↦
          hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩))).symm
    rw [hsum_all, hpair]
    simpa only [one_mul] using frobenius_inner_le_mul_traceNorm Z A hZ_op
  -- Compute entries of `B`: `B i i = deg i ^ 2 / (f |n|)`, and for `i ≠ i'`,
  -- `(B i i') ^ 2 = deg i * deg i' / (f |n|) ^ 2 * (∑ j, N i j * N i' j)`.
  have hB_apply : ∀ i i' : m,
      B i i' = (u i * u i' / (Fintype.card n : ℝ)) * ∑ j : n, N i j * N i' j := fun i i' ↦ by
    simp only [B, A, Matrix.mul_apply, Matrix.transpose_apply, hadamard_apply,
      Matrix.vecMulVec_apply, v]
    have hsq : (1 / √(Fintype.card n : ℝ)) * (1 / √(Fintype.card n : ℝ)) =
        1 / (Fintype.card n : ℝ) := by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hnc_pos.le]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc N i j * (1 / √(Fintype.card n : ℝ) * u i) *
            (N i' j * (1 / √(Fintype.card n : ℝ) * u i'))
        = ((1 / √(Fintype.card n : ℝ)) * (1 / √(Fintype.card n : ℝ))) *
            (u i * u i') * (N i j * N i' j) := by ring
      _ = u i * u i' / (Fintype.card n : ℝ) * (N i j * N i' j) := by rw [hsq]; ring
  have hB_diag : ∀ i : m, B i i = deg i ^ 2 / (f * (Fintype.card n : ℝ)) := fun i ↦ by
    rw [hB_apply, show (∑ j : n, N i j * N i j) = deg i from
      Finset.sum_congr rfl fun j _ ↦ by rw [← sq, hN.sq_eq]]
    simp only [u]
    rw [Real.mul_self_sqrt (div_nonneg (hdeg_pos i).le hf_pos.le)]
    field_simp [hf_pos.ne', hnc_pos.ne']
  have hcommon_01 : ∀ {i i' : m}, i ≠ i' →
      (∑ j : n, N i j * N i' j) = 0 ∨ (∑ j : n, N i j * N i' j) = 1 := fun {i i'} hne ↦ by
    let S : Finset n := Finset.univ.filter fun j ↦ N i j = 1 ∧ N i' j = 1
    have hsum : (∑ j : n, N i j * N i' j) = (S.card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rcases hN i j with h1 | h1 <;> rcases hN i' j with h2 | h2 <;> simp [h1, h2]
    have hle1 : S.card ≤ 1 := Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ by
      obtain ⟨h11, h21⟩ := (Finset.mem_filter.mp hj₁).2
      obtain ⟨h12, h22⟩ := (Finset.mem_filter.mp hj₂).2
      exact (hc4 i i' j₁ j₂ h11 h12 h21 h22).resolve_left hne
    rw [hsum]
    rcases (show S.card = 0 ∨ S.card = 1 by omega) with h | h <;> simp [h]
  have hB_off_sq : ∀ {i i' : m}, i ≠ i' →
      (B i i') ^ 2 = (deg i * deg i' / (f * (Fintype.card n : ℝ)) ^ 2) *
        ∑ j : n, N i j * N i' j := fun {i i'} hne ↦ by
    have hsq_sum : (∑ j : n, N i j * N i' j) ^ 2 = ∑ j : n, N i j * N i' j := by
      rcases hcommon_01 hne with h | h <;> simp [h]
    rw [hB_apply, mul_pow, hsq_sum, div_pow, mul_pow]
    simp only [u, Real.sq_sqrt (div_nonneg (hdeg_pos _).le hf_pos.le)]
    field_simp [hf_pos.ne', hnc_pos.ne']
  -- Partition `m` into disjoint degree bins `I t = {i | 3^t ≤ deg i < 3^(t+1)}` for `t ≤ T_max`.
  let Tmax : ℕ := Nat.log 3 (Fintype.card n)
  let P : Finset ℕ := Finset.range (Tmax + 1)
  let I : ℕ → Finset m := fun t ↦
    Finset.univ.filter fun i ↦ (3 : ℝ) ^ t ≤ deg i ∧ deg i < (3 : ℝ) ^ (t + 1)
  let r : ℕ → ℕ := fun t ↦ Nat.floor (((I t).card : ℝ) / 4400)
  -- For each `t ∈ P` and each `k < r t`, Cauchy interlacing + Paley–Zygmund gives
  -- `hBH.eigenvalues₀ ⟨k, _⟩ ≥ (3^t)^2 / (2 * f * |n|)`.
  have hbin_ev : ∀ (t : ℕ) (k : ℕ) (hkm : k < Fintype.card m), k < r t →
      (3 : ℝ) ^ t / (2 * √(f * (Fintype.card n : ℝ))) ≤ √(hBH.eigenvalues₀ ⟨k, hkm⟩) := by
    intro t k hkm hkr
    have hkr' : (k : ℝ) + 1 ≤ ((I t).card : ℝ) / 4400 :=
      (show (k : ℝ) + 1 ≤ (r t : ℝ) by exact_mod_cast hkr).trans
        (Nat.floor_le (by positivity))
    have hIt_pos : 0 < (I t).card := by
      by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hkr'; linarith
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hIt_pos
    set D : ℝ := (3 : ℝ) ^ t
    have hD_pos : 0 < D := by positivity
    have hd_le_6D : d ≤ 6 * D := by
      have h1 := hrow_lo i₀
      have h2 : deg i₀ < 3 * D := by simpa [D, pow_succ'] using (Finset.mem_filter.mp hi₀).2.2
      linarith
    let emb : I t ↪ m := ⟨Subtype.val, Subtype.val_injective⟩
    let Bt : Matrix (I t) (I t) ℝ := B.submatrix emb emb
    have hBt_psd : Bt.PosSemidef := hBpsd.submatrix emb
    set α₀ : ℝ := D ^ 2 / (f * (Fintype.card n : ℝ))
    have hα₀_pos : 0 < α₀ := by positivity
    have hBt_tr : (Fintype.card (I t) : ℝ) * α₀ ≤ Bt.trace := by
      simp only [Bt, emb, Matrix.trace, Matrix.diag, Matrix.submatrix_apply, hB_diag,
        Fintype.card_coe, α₀, ← mul_div_assoc, ← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ hfn_pos.le
      simpa using Finset.card_nsmul_le_sum Finset.univ (fun x : I t ↦ deg x.1 ^ 2) (D ^ 2)
        fun x _ ↦ pow_le_pow_left₀ hD_pos.le (Finset.mem_filter.mp x.2).2.1 2
    have hBt_frob : (∑ x : I t, ∑ y : I t, (Bt x y) ^ 2) ≤
        1100 * (Fintype.card (I t) : ℝ) * α₀ ^ 2 := by
      have hrow_frob : ∀ x : I t, ∑ y : I t, (Bt x y) ^ 2 ≤ 1100 * α₀ ^ 2 := fun x ↦ by
        have hdx : deg x.1 ≤ 3 * D :=
          (by simpa [D, pow_succ'] using (Finset.mem_filter.mp x.2).2.2 : deg x.1 < 3 * D).le
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
        have hdiag_x : (Bt x x) ^ 2 ≤ 81 * α₀ ^ 2 := by
          change (B x.1 x.1) ^ 2 ≤ 81 * α₀ ^ 2
          simp only [hB_diag, α₀, div_pow, ← mul_div_assoc]
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg (f * Fintype.card n))
          calc (deg x.1 ^ 2) ^ 2 = deg x.1 ^ 4 := by ring
            _ ≤ (3 * D) ^ 4 := pow_le_pow_left₀ (hdeg_pos x.1).le hdx 4
            _ = 81 * (D ^ 2) ^ 2 := by ring
        have hoff_x : ∑ y ∈ Finset.univ.erase x, (Bt x y) ^ 2 ≤ 972 * α₀ ^ 2 := by
          have h1 : ∀ y ∈ Finset.univ.erase x,
              (Bt x y) ^ 2 ≤ (9 * D ^ 2 / (f * (Fintype.card n : ℝ)) ^ 2) *
                ∑ j : n, N x.1 j * N y.1 j := fun y hy ↦ by
            have hne : x.1 ≠ y.1 := fun h ↦ (Finset.ne_of_mem_erase hy) (Subtype.ext h).symm
            have hdy : deg y.1 ≤ 3 * D :=
              (by simpa [D, pow_succ'] using (Finset.mem_filter.mp y.2).2.2 : deg y.1 < 3 * D).le
            change (B x.1 y.1) ^ 2 ≤ _
            rw [hB_off_sq hne]
            refine mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right ?_ (sq_nonneg (f * Fintype.card n)))
              (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hN.nonneg _ _) (hN.nonneg _ _))
            calc deg x.1 * deg y.1 ≤ (3 * D) * (3 * D) :=
                  mul_le_mul hdx hdy (hdeg_pos y.1).le (by positivity)
              _ = 9 * D ^ 2 := by ring
          have h2 : (∑ y ∈ Finset.univ.erase x, ∑ j : n, N x.1 j * N y.1 j) ≤ 108 * D ^ 2 := by
            rw [Finset.sum_comm]
            calc ∑ j : n, ∑ y ∈ Finset.univ.erase x, N x.1 j * N y.1 j
                = ∑ j : n, N x.1 j * (∑ y ∈ Finset.univ.erase x, N y.1 j) :=
                  Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
              _ ≤ ∑ j : n, N x.1 j * (6 * d) := Finset.sum_le_sum fun j _ ↦
                  mul_le_mul_of_nonneg_left (by
                    calc ∑ y ∈ Finset.univ.erase x, N y.1 j
                        ≤ ∑ y : I t, N y.1 j :=
                          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                            fun y _ _ ↦ hN.nonneg y.1 j
                      _ = ∑ i ∈ I t, N i j := Finset.sum_coe_sort (I t) (fun i ↦ N i j)
                      _ ≤ ∑ i : m, N i j :=
                          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                            fun i _ _ ↦ hN.nonneg i j
                      _ ≤ 6 * d := hcol_hi j) (hN.nonneg x.1 j)
              _ = deg x.1 * (6 * d) := (Finset.sum_mul _ _ _).symm
              _ ≤ (3 * D) * (6 * (6 * D)) :=
                  mul_le_mul hdx (by linarith) (by positivity) (by positivity)
              _ = 108 * D ^ 2 := by ring
          calc ∑ y ∈ Finset.univ.erase x, (Bt x y) ^ 2
              ≤ (9 * D ^ 2 / (f * (Fintype.card n : ℝ)) ^ 2) *
                  ∑ y ∈ Finset.univ.erase x, ∑ j : n, N x.1 j * N y.1 j :=
                (Finset.sum_le_sum h1).trans_eq (Finset.mul_sum _ _ _).symm
            _ ≤ (9 * D ^ 2 / (f * (Fintype.card n : ℝ)) ^ 2) * (108 * D ^ 2) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = 972 * α₀ ^ 2 := by simp only [α₀, div_pow]; ring
        linarith [sq_nonneg α₀]
      calc ∑ x : I t, ∑ y : I t, (Bt x y) ^ 2
          ≤ (Fintype.card (I t) : ℝ) * (1100 * α₀ ^ 2) := by
            simpa using Finset.sum_le_card_nsmul Finset.univ _ (1100 * α₀ ^ 2)
              fun x _ ↦ hrow_frob x
        _ = 1100 * (Fintype.card (I t) : ℝ) * α₀ ^ 2 := by ring
    have hgood := claim_bin_eigenvalues hBt_psd hα₀_pos (by norm_num : (0 : ℝ) < 1100)
      hBt_tr hBt_frob
    let good := Finset.univ.filter fun j : Fin (Fintype.card (I t)) ↦
      α₀ / 2 ≤ hBt_psd.isHermitian.eigenvalues₀ j
    have hgood' : ((I t).card : ℝ) / 4400 ≤ (good.card : ℝ) :=
      (le_of_eq (by rw [Fintype.card_coe]; norm_num)).trans hgood
    have hk_lt_good : k < good.card := by
      have : (k : ℝ) + 1 ≤ (good.card : ℝ) := hkr'.trans hgood'
      exact_mod_cast this
    have hk_lt_It : k < Fintype.card (I t) :=
      hk_lt_good.trans_le (good.card_le_univ.trans_eq (Fintype.card_fin _))
    -- Since `good.card > k`, some `j ∈ good` has `k ≤ j.1`, and `eigenvalues₀` is antitone!
    have hex_j : ∃ j ∈ good, k ≤ j.1 := by
      by_contra hall; push Not at hall
      have hsub : good.image Fin.val ⊆ Finset.range k := fun a ha ↦ by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
        exact Finset.mem_range.mpr (hall j hj)
      have hle := (Finset.card_image_of_injective good Fin.val_injective).symm.trans_le
        ((Finset.card_le_card hsub).trans_eq (Finset.card_range k))
      omega
    obtain ⟨j, hj, hkj⟩ := hex_j
    have hev_k : α₀ / 2 ≤ hBt_psd.isHermitian.eigenvalues₀ ⟨k, hk_lt_It⟩ :=
      (Finset.mem_filter.mp hj).2.trans (hBt_psd.isHermitian.eigenvalues₀_antitone hkj)
    have hint : hBt_psd.isHermitian.eigenvalues₀ ⟨k, hk_lt_It⟩ ≤ hBH.eigenvalues₀ ⟨k, hkm⟩ :=
      hBH.eigenvalues₀_submatrix_le emb ⟨k, hk_lt_It⟩
    have h4 : D ^ 2 / (4 * (f * (Fintype.card n : ℝ))) ≤ hBH.eigenvalues₀ ⟨k, hkm⟩ := by
      have : D ^ 2 / (4 * (f * (Fintype.card n : ℝ))) ≤ α₀ / 2 := by
        simp only [α₀, div_div]
        exact div_le_div_of_nonneg_left (sq_nonneg D) (by positivity) (by linarith)
      exact this.trans (hev_k.trans hint)
    calc D / (2 * √(f * (Fintype.card n : ℝ)))
        = √(D ^ 2 / (4 * (f * (Fintype.card n : ℝ)))) := by
          have hs4 : √(4 : ℝ) = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
          rw [Real.sqrt_div (sq_nonneg D), Real.sqrt_sq hD_pos.le,
            Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hs4]
      _ ≤ √(hBH.eigenvalues₀ ⟨k, hkm⟩) := Real.sqrt_le_sqrt h4
  -- Sum over disjoint index blocks `K t = {k : Fin |m| | z t ≤ k.1 < r t}` for `t ∈ P`.
  let z : ℕ → ℕ := fun t ↦ (P.filter fun u ↦ t < u).sup r
  let K : ℕ → Finset (Fin (Fintype.card m)) := fun t ↦
    Finset.univ.filter fun k ↦ z t ≤ k.1 ∧ k.1 < r t
  have hK_disj : Set.PairwiseDisjoint (P : Set ℕ) K := fun t₁ ht₁ t₂ ht₂ hne ↦
    Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ by
      obtain ⟨hz₁, hr₁⟩ := (Finset.mem_filter.mp hk₁).2
      obtain ⟨hz₂, hr₂⟩ := (Finset.mem_filter.mp hk₂).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : r t₂ ≤ z t₁ := Finset.le_sup (f := r) (Finset.mem_filter.mpr ⟨ht₂, hlt⟩)
        omega
      · have : r t₁ ≤ z t₂ := Finset.le_sup (f := r) (Finset.mem_filter.mpr ⟨ht₁, hgt⟩)
        omega
  have hr_le_m : ∀ t, r t ≤ Fintype.card m := fun t ↦ by
    have h1 : (r t : ℝ) ≤ (I t).card :=
      (Nat.floor_le (by positivity)).trans (by linarith [Nat.cast_nonneg (α := ℝ) (I t).card])
    exact (show r t ≤ (I t).card by exact_mod_cast h1).trans (I t).card_le_univ
  have hK_card : ∀ t ∈ P, (r t : ℝ) - ∑ u ∈ P.filter (fun u ↦ t < u), (r u : ℝ) ≤
      ((K t).card : ℝ) := fun t _ ↦ by
    by_cases hlt : z t < r t
    · have hcard_eq : (K t).card = r t - z t := by
        rw [← Nat.card_Ico (z t) (r t)]
        refine Finset.card_bij (fun k _ ↦ k.1)
          (fun k hk ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hk).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun a ha ↦ ⟨⟨a, (Finset.mem_Ico.mp ha).2.trans_le (hr_le_m t)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp ha⟩, rfl⟩)
      have hz_le : z t ≤ ∑ u ∈ P.filter (fun u ↦ t < u), r u :=
        Finset.sup_le fun u hu ↦ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hu
      rw [hcard_eq, Nat.cast_sub hlt.le]
      have hz_le' : (z t : ℝ) ≤ ∑ u ∈ P.filter (fun u ↦ t < u), (r u : ℝ) := by
        exact_mod_cast hz_le
      linarith
    · have hz_le : z t ≤ ∑ u ∈ P.filter (fun u ↦ t < u), r u :=
        Finset.sup_le fun u hu ↦ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hu
      have h1 : (r t : ℝ) ≤ ∑ u ∈ P.filter (fun u ↦ t < u), (r u : ℝ) := by
        exact_mod_cast (Nat.le_of_not_lt hlt).trans hz_le
      linarith [Nat.cast_nonneg (α := ℝ) (K t).card]
  have hgeom : ∀ u : ℕ, ∑ t ∈ Finset.range u, (3 : ℝ) ^ t ≤ (3 : ℝ) ^ u / 2 := fun u ↦ by
    induction u with
    | zero => simp
    | succ u ih => rw [Finset.sum_range_succ, pow_succ]; linarith
  have htele : (1 / 2 : ℝ) * ∑ u ∈ P, (r u : ℝ) * (3 : ℝ) ^ u ≤
      ∑ t ∈ P, (3 : ℝ) ^ t * ((r t : ℝ) - ∑ u ∈ P.filter (fun u ↦ t < u), (r u : ℝ)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    have hswap : (∑ t ∈ P, ∑ u ∈ P.filter (fun u ↦ t < u), (3 : ℝ) ^ t * (r u : ℝ)) =
        ∑ u ∈ P, (r u : ℝ) * ∑ t ∈ Finset.range u, (3 : ℝ) ^ t := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [← Finset.sum_filter]
      have hfu : P.filter (fun t ↦ t < u) = Finset.range u := by
        ext t; simp only [P, Finset.mem_filter, Finset.mem_range]
        have hu' := Finset.mem_range.mp hu
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩
      rw [hfu, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
    rw [hswap, show (∑ t ∈ P, (3 : ℝ) ^ t * (r t : ℝ)) -
        (∑ u ∈ P, (r u : ℝ) * ∑ t ∈ Finset.range u, (3 : ℝ) ^ t) =
        ∑ u ∈ P, (r u : ℝ) * ((3 : ℝ) ^ u - ∑ t ∈ Finset.range u, (3 : ℝ) ^ t) by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ by ring]
    exact Finset.sum_le_sum fun u _ ↦ by
      have hg := hgeom u; nlinarith [Nat.cast_nonneg (α := ℝ) (r u)]
  -- Bound `∑ u ∈ P, r u * 3^u ≥ ∑ u ∈ P, (|I u| / 4400) * 3^u - ∑ u ∈ P, 3^u ≥ f / 20000`!
  have hsum_Iu : f / 3 ≤ ∑ u ∈ P, ((I u).card : ℝ) * (3 : ℝ) ^ u := by
    have hpart : ∀ i : m, ∃ u ∈ P, i ∈ I u := fun i ↦ by
      have hdi_nat : ∃ c : ℕ, 1 ≤ c ∧ c ≤ Fintype.card n ∧ deg i = (c : ℝ) := by
        let c := (Finset.univ.filter fun j : n ↦ N i j = 1).card
        have heq : deg i = (c : ℝ) := by
          simp only [deg, c, Finset.card_filter, Nat.cast_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rcases hN i j with h | h <;> simp [h]
        have hpos : 1 ≤ c := by
          have : (0 : ℝ) < c := heq ▸ hdeg_pos i; exact_mod_cast this
        exact ⟨c, hpos, (Finset.card_le_univ _), heq⟩
      obtain ⟨c, hc1, hcn, hce⟩ := hdi_nat
      let u := Nat.log 3 c
      have hu_le : u ≤ Tmax := Nat.log_mono_right hcn
      have hlo : 3 ^ u ≤ c := Nat.pow_log_le_self 3 (by omega)
      have hhi : c < 3 ^ (u + 1) := Nat.lt_pow_succ_log_self (by norm_num) c
      exact ⟨u, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨Finset.mem_univ i,
        hce ▸ (by exact_mod_cast hlo), hce ▸ (by exact_mod_cast hhi)⟩⟩
    have hdisjI : Set.PairwiseDisjoint (P : Set ℕ) I := fun u₁ _ u₂ _ hne ↦
      Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        obtain ⟨hl1, hu1'⟩ := (Finset.mem_filter.mp h1).2
        obtain ⟨hl2, hu2'⟩ := (Finset.mem_filter.mp h2).2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (3 : ℝ) ^ (u₁ + 1) ≤ (3 : ℝ) ^ u₂ := pow_le_pow_right₀ (by norm_num) hlt
          linarith
        · have : (3 : ℝ) ^ (u₂ + 1) ≤ (3 : ℝ) ^ u₁ := pow_le_pow_right₀ (by norm_num) hgt
          linarith
    have hunion : P.biUnion I = Finset.univ :=
      Finset.eq_univ_of_forall fun i ↦ by
        obtain ⟨u, huP, hi⟩ := hpart i; exact Finset.mem_biUnion.mpr ⟨u, huP, hi⟩
    have hf_split : f = ∑ u ∈ P, ∑ i ∈ I u, deg i := by
      rw [← Finset.sum_biUnion hdisjI, hunion]; rfl
    rw [hf_split, Finset.sum_div]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    have hle : ∑ i ∈ I u, deg i ≤ ((I u).card : ℝ) * (3 : ℝ) ^ (u + 1) := by
      simpa using Finset.sum_le_card_nsmul (I u) deg ((3 : ℝ) ^ (u + 1)) fun i hi ↦
        (Finset.mem_filter.mp hi).2.2.le
    rw [pow_succ] at hle; linarith
  have hsum_3u : ∑ u ∈ P, (3 : ℝ) ^ u ≤ (3 / 2 : ℝ) * (Fintype.card n : ℝ) := by
    have h3T : (3 : ℝ) ^ Tmax ≤ (Fintype.card n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 3 Fintype.card_ne_zero
    have hg := hgeom (Tmax + 1)
    change ∑ u ∈ P, (3 : ℝ) ^ u ≤ (3 : ℝ) ^ (Tmax + 1) / 2 at hg
    rw [pow_succ] at hg; linarith
  have hsum_ru : f / 20000 ≤ ∑ u ∈ P, (r u : ℝ) * (3 : ℝ) ^ u := by
    have h1 : ∑ u ∈ P, (((I u).card : ℝ) / 4400 - 1) * (3 : ℝ) ^ u ≤
        ∑ u ∈ P, (r u : ℝ) * (3 : ℝ) ^ u :=
      Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_right
        (by linarith [Nat.lt_floor_add_one (((I u).card : ℝ) / 4400)]) (by positivity)
    have h2 : ∑ u ∈ P, (((I u).card : ℝ) / 4400 - 1) * (3 : ℝ) ^ u =
        (1 / 4400 : ℝ) * (∑ u ∈ P, ((I u).card : ℝ) * (3 : ℝ) ^ u) - ∑ u ∈ P, (3 : ℝ) ^ u := by
      simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun u _ ↦ by ring
    have hn_le : (3 / 2 : ℝ) * (Fintype.card n : ℝ) ≤ f / 100000 := by
      have : d * (Fintype.card n : ℝ) ≤ 2 * f := by linarith
      have : 300000 * (Fintype.card n : ℝ) ≤ d * (Fintype.card n : ℝ) :=
        mul_le_mul_of_nonneg_right hd_big hnc_pos.le
      linarith
    linarith
  -- Assemble the trace-norm lower bound!
  have htr_lb : √d / 200000 ≤ traceNorm A := by
    refine le_trans ?_ htr_ge
    have h1 : ∑ t ∈ P, ∑ k ∈ K t, √(hBH.eigenvalues₀ k) ≤
        ∑ k : Fin (Fintype.card m), √(hBH.eigenvalues₀ k) := by
      rw [← Finset.sum_biUnion hK_disj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ ↦ Real.sqrt_nonneg _
    have h2 : ∀ t ∈ P,
        ((3 : ℝ) ^ t / (2 * √(f * (Fintype.card n : ℝ)))) *
          ((r t : ℝ) - ∑ u ∈ P.filter (fun u ↦ t < u), (r u : ℝ)) ≤
        ∑ k ∈ K t, √(hBH.eigenvalues₀ k) := fun t ht ↦ by
      calc ((3 : ℝ) ^ t / (2 * √(f * (Fintype.card n : ℝ)))) *
              ((r t : ℝ) - ∑ u ∈ P.filter (fun u ↦ t < u), (r u : ℝ))
          ≤ ((K t).card : ℝ) * ((3 : ℝ) ^ t / (2 * √(f * (Fintype.card n : ℝ)))) := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hK_card t ht) (by positivity)
        _ ≤ ∑ k ∈ K t, √(hBH.eigenvalues₀ k) := by
            simpa using Finset.card_nsmul_le_sum (K t) (fun k ↦ √(hBH.eigenvalues₀ k)) _
              fun k hk ↦ hbin_ev t k.1 k.2 (Finset.mem_filter.mp hk).2.2
    have h3 : (1 / (2 * √(f * (Fintype.card n : ℝ)))) * (f / 40000) ≤
        ∑ k : Fin (Fintype.card m), √(hBH.eigenvalues₀ k) := by
      refine le_trans ?_ ((Finset.sum_le_sum h2).trans h1)
      have hrw : (∑ t ∈ P, ((3 : ℝ) ^ t / (2 * √(f * (Fintype.card n : ℝ)))) *
          ((r t : ℝ) - ∑ u ∈ P.filter (fun u ↦ t < u), (r u : ℝ))) =
          (1 / (2 * √(f * (Fintype.card n : ℝ)))) *
          ∑ t ∈ P, (3 : ℝ) ^ t * ((r t : ℝ) - ∑ u ∈ P.filter (fun u ↦ t < u), (r u : ℝ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
      rw [hrw]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h4 : √d / 200000 ≤ (1 / (2 * √(f * (Fintype.card n : ℝ)))) * (f / 40000) := by
      have hsimp : (1 / (2 * √(f * (Fintype.card n : ℝ)))) * (f / 40000) =
          √(f / (Fintype.card n : ℝ)) / 80000 := by
        rw [Real.sqrt_div hf_pos.le, Real.sqrt_mul hf_pos.le]
        have hsf : √f ≠ 0 := (Real.sqrt_pos.mpr hf_pos).ne'
        have hsn : √(Fintype.card n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hnc_pos).ne'
        have hf_sq : f = √f * √f := (Real.mul_self_sqrt hf_pos.le).symm
        nth_rw 2 [hf_sq]; field_simp [hsf, hsn]; ring
      rw [hsimp]
      have hfn_ge : √(d / 2) ≤ √(f / (Fintype.card n : ℝ)) :=
        Real.sqrt_le_sqrt ((le_div_iff₀ hnc_pos).mpr (by linarith))
      have hd2 : √d / 2 ≤ √(d / 2) := by
        rw [Real.sqrt_div hd0.le]
        exact div_le_div_of_nonneg_left (Real.sqrt_nonneg d) (Real.sqrt_pos.mpr two_pos)
          (by rw [← Real.sqrt_sq two_pos.le]; exact Real.sqrt_le_sqrt (by norm_num))
      linarith [Real.sqrt_nonneg d]
    exact h4.trans h3
  exact htr_lb.trans htr_le_γ

/-- Explicit universal constant `c_c4 > 0` in Lemma 6.2 (`lemma:C4-free`) and Theorem 1.5
(`thm:four_cycle`). -/
noncomputable def fourCycleConst : ℝ :=
  1 / 400000

/-- Positivity of `fourCycleConst`. -/
theorem fourCycleConst_pos : 0 < fourCycleConst := by
  unfold fourCycleConst; norm_num

/-- **Lemma 6.2 (`lemma:C4-free`)**: there exists an absolute constant `c > 0` (`fourCycleConst`)
such that every `C₄`-free Boolean matrix `M` of bipartite average degree at least `d` satisfies
`c * √d ≤ gamma2 M`. -/
theorem lemma_c4_free [Fintype m] [Fintype n] {M : Matrix m n ℝ} (hM : IsBooleanMatrix M)
    (hc4 : IsFourCycleFree M) {d : ℝ} (hd : d ≤ matrixAvgDegree M) :
    fourCycleConst * √d ≤ gamma2 M := by
  by_cases hd0 : d ≤ 0
  · rw [Real.sqrt_eq_zero_of_nonpos hd0, mul_zero]; exact gamma2_nonneg M
  push Not at hd0
  by_cases hsmall : d < 900000
  · have hM0 : M ≠ 0 :=
    fun h0 ↦ by simp [matrixAvgDegree_eq_div, oneCount_eq_sum, h0] at hd; linarith
    have h1 : 1 ≤ gamma2 M := one_le_gamma2_of_boolean_ne_zero hM hM0
    have hsd : √d ≤ 1000 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1000)]; exact Real.sqrt_le_sqrt (by linarith)
    unfold fourCycleConst; linarith
  push Not at hsmall
  obtain ⟨A', B', d', hA'ne, hB'ne, hd', _, hrow', hcol', hreg⟩ := lemma_regularize hM hd0 hd
  have : Nonempty A' := hA'ne.to_subtype
  have : Nonempty B' := hB'ne.to_subtype
  let N := M.submatrix (fun i : A' ↦ i.1) (fun j : B' ↦ j.1)
  have hN : IsBooleanMatrix N := hM.submatrix _ _
  have hNc4 : IsFourCycleFree N := hc4.submatrix Subtype.val_injective Subtype.val_injective
  have hd'_big : 300000 ≤ d' := by linarith
  have hrowN : ∀ i : A', d' / 2 ≤ ∑ j : B', N i j := fun i ↦ by
    simp only [N, Matrix.submatrix_apply]
    rw [Finset.sum_coe_sort B' (fun j ↦ M i.1 j)]
    exact hrow' i.1 i.2
  have hcolN : ∀ j : B', d' / 2 ≤ ∑ i : A', N i j := fun j ↦ by
    simp only [N, Matrix.submatrix_apply]
    rw [Finset.sum_coe_sort A' (fun i ↦ M i j.1)]
    exact hcol' j.1 j.2
  have hγN : √d' / 200000 ≤ gamma2 N := by
    rcases hreg with hr | hc
    · have hcolNT : ∀ i : A', ∑ j : B', Nᵀ j i ≤ 6 * d' := fun i ↦ by
        have hle := (rowL2Norm_le_iff (rowL2Norm_nonneg N)).mp le_rfl i
        have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
        simpa [Matrix.transpose_apply, hN.sq_eq] using h1.trans hr
      exact (gamma2_ge_of_c4_free_col_reg (fun j i ↦ hN i j) hNc4.transpose hd'_big
        hcolN hrowN hcolNT).trans_eq (gamma2_transpose N)
    · have hcolN' : ∀ j : B', ∑ i : A', N i j ≤ 6 * d' := fun j ↦ by
        have hle := (colL2Norm_le_iff (colL2Norm_nonneg N)).mp le_rfl j
        have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
        simpa [hN.sq_eq] using h1.trans hc
      exact gamma2_ge_of_c4_free_col_reg hN hNc4 hd'_big hrowN hcolN hcolN'
  have hsd : √d / 2 ≤ √d' := by
    rw [← Real.sqrt_sq two_pos.le, ← Real.sqrt_div hd0.le]
    exact Real.sqrt_le_sqrt (by linarith)
  have hle : fourCycleConst * √d ≤ √d' / 200000 := by unfold fourCycleConst; linarith
  exact hle.trans (hγN.trans (gamma2_submatrix_le M _ _))

/-- **Theorem 1.5 (`thm:four_cycle`)**: for every `C₄`-free Boolean matrix `M` of degeneracy
`d = matrixDegeneracy M`, `fourCycleConst * √d ≤ gamma2 M ≤ 2 * √d` (so `gamma2 M = Θ(√d)`). -/
theorem thm_four_cycle [Fintype m] [Fintype n] {M : Matrix m n ℝ} (hM : IsBooleanMatrix M)
    (hc4 : IsFourCycleFree M) :
    fourCycleConst * √(matrixDegeneracy M : ℝ) ≤ gamma2 M ∧
      gamma2 M ≤ 2 * √(matrixDegeneracy M : ℝ) := by
  refine ⟨?_, hM.gamma2_le_two_mul_sqrt_degeneracy⟩
  by_cases hd0 : matrixDegeneracy M = 0
  · simp [hd0, gamma2_nonneg]
  obtain ⟨A, B, _, havg⟩ := hM.exists_submatrix_matrixAvgDegree_ge (Nat.pos_of_ne_zero hd0)
  exact (lemma_c4_free (hM.submatrix _ _)
    (hc4.submatrix Subtype.val_injective Subtype.val_injective) havg).trans
    (gamma2_submatrix_le M _ _)

/-! ### Theorem 2.2: CHHS point-line incidence matrices + composite-modulus disproof -/

/-- For prime `p`, the modular CHHS matrix `chhsModMatrix q p` (`q ≤ p`) is `C₄`-free. -/
theorem isFourCycleFree_chhsModMatrix_of_prime {q p : ℕ} (hp : p.Prime) (hqp : q ≤ p) :
    IsFourCycleFree (chhsModMatrix q p) := by
  intro ⟨x₁, x₁'⟩ ⟨x₂, x₂'⟩ ⟨y₁, y₁'⟩ ⟨y₂, y₂'⟩ h11 h12 h21 h22
  have eq_of : ∀ {r c}, chhsModMatrix q p r c = 1 →
      ((r.1.1 + 1 : ℕ) : ZMod p) * ((c.1.1 + 1 : ℕ) : ZMod p) + r.2 = c.2 := fun h ↦ by
    simp only [chhsModMatrix_apply] at h; split_ifs at h with heq
    · exact heq
    · norm_num at h
  have e11 := eq_of h11; have e12 := eq_of h12; have e21 := eq_of h21; have e22 := eq_of h22
  have hprod : ((((x₁.1 + 1 : ℤ) - (x₂.1 + 1)) * ((y₁.1 + 1 : ℤ) - (y₂.1 + 1)) : ℤ) : ZMod p) =
      0 := by
    have hcast : ((((x₁.1 + 1 : ℤ) - (x₂.1 + 1)) * ((y₁.1 + 1 : ℤ) - (y₂.1 + 1)) : ℤ) : ZMod p) =
        (((x₁.1 + 1 : ℕ) : ZMod p) - ((x₂.1 + 1 : ℕ) : ZMod p)) *
          (((y₁.1 + 1 : ℕ) : ZMod p) - ((y₂.1 + 1 : ℕ) : ZMod p)) := by push_cast; ring
    rw [hcast]
    calc (((x₁.1 + 1 : ℕ) : ZMod p) - ((x₂.1 + 1 : ℕ) : ZMod p)) *
            (((y₁.1 + 1 : ℕ) : ZMod p) - ((y₂.1 + 1 : ℕ) : ZMod p))
        = ((((x₁.1 + 1 : ℕ) : ZMod p) * ((y₁.1 + 1 : ℕ) : ZMod p) + x₁') -
           (((x₂.1 + 1 : ℕ) : ZMod p) * ((y₁.1 + 1 : ℕ) : ZMod p) + x₂')) -
          ((((x₁.1 + 1 : ℕ) : ZMod p) * ((y₂.1 + 1 : ℕ) : ZMod p) + x₁') -
           (((x₂.1 + 1 : ℕ) : ZMod p) * ((y₂.1 + 1 : ℕ) : ZMod p) + x₂')) := by ring
      _ = (y₁' - y₁') - (y₂' - y₂') := by rw [e11, e21, e12, e22]
      _ = 0 := by ring
  have hdvd_prod : (p : ℤ) ∣ ((x₁.1 + 1 : ℤ) - (x₂.1 + 1)) * ((y₁.1 + 1 : ℤ) - (y₂.1 + 1)) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hprod
  have hinj : ∀ {a b : Fin q}, (p : ℤ) ∣ ((a.1 + 1 : ℤ) - (b.1 + 1)) → a = b := fun {a b} hd ↦ by
    obtain ⟨k, hk⟩ := hd
    have hlt : |(a.1 : ℤ) - b.1| < (p : ℤ) := by rw [abs_lt]; constructor <;> omega
    have hk0 : k = 0 := by
      by_contra hkne
      have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hkne
      have habs : |(a.1 : ℤ) - b.1| = (p : ℤ) * |k| := by
        rw [show (a.1 : ℤ) - b.1 = (p : ℤ) * k by linarith, abs_mul,
          abs_of_nonneg (Nat.cast_nonneg p)]
      nlinarith
    subst hk0; exact Fin.ext (by omega)
  have hnat_dvd : p ∣ ((x₁.1 + 1 : ℤ) - (x₂.1 + 1)).natAbs *
      ((y₁.1 + 1 : ℤ) - (y₂.1 + 1)).natAbs := by
    rw [← Int.natAbs_mul]; exact Int.natCast_dvd.mp hdvd_prod
  rcases hp.dvd_mul.mp hnat_dvd with hx | hy
  · left
    have hxeq : x₁ = x₂ := hinj (Int.natCast_dvd.mpr hx)
    subst hxeq
    exact Prod.ext rfl (by linear_combination e11 - e21)
  · right
    have hyeq : y₁ = y₂ := hinj (Int.natCast_dvd.mpr hy)
    subst hyeq
    exact Prod.ext rfl (e11.symm.trans e12)

/-- The integer CHHS matrix `chhsIntMatrix q p` is `C₄`-free for ALL `q, p : ℕ` (no primality
needed). -/
theorem isFourCycleFree_chhsIntMatrix (q p : ℕ) : IsFourCycleFree (chhsIntMatrix q p) := by
  intro ⟨x₁, x₁'⟩ ⟨x₂, x₂'⟩ ⟨y₁, y₁'⟩ ⟨y₂, y₂'⟩ h11 h12 h21 h22
  have eq_of : ∀ {r c}, chhsIntMatrix q p r c = 1 →
      ((r.1.1 : ℤ) + 1) * ((c.1.1 : ℤ) + 1) + (r.2.1 : ℤ) = (c.2.1 : ℤ) := fun h ↦ by
    simp only [chhsIntMatrix_apply] at h; split_ifs at h with heq
    · exact_mod_cast heq
    · norm_num at h
  have e11 := eq_of h11; have e12 := eq_of h12; have e21 := eq_of h21; have e22 := eq_of h22
  have hprod : ((x₁.1 : ℤ) - x₂.1) * ((y₁.1 : ℤ) - y₂.1) = 0 := by linarith
  rcases mul_eq_zero.mp hprod with hx | hy
  · left
    have h1 : x₁.1 = x₂.1 := by omega
    have h2 : x₁'.1 = x₂'.1 := by
      have : (x₁.1 : ℤ) = x₂.1 := by exact_mod_cast h1
      nlinarith
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  · right
    have h1 : y₁.1 = y₂.1 := by omega
    have h2 : y₁'.1 = y₂'.1 := by
      have : (y₁.1 : ℤ) = y₂.1 := by exact_mod_cast h1
      nlinarith
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)

/-- **Theorem 2.2 (part 1, modular CHHS matrix `P_p` for prime `p`)**: for every prime `p` and
every `q` with `1 ≤ q ≤ p - 1`, `fourCycleConst * √q ≤ gamma2 (chhsModMatrix q p) ≤ √q`
(so `gamma2 (P_p(q, p)) = Θ(√q)`). -/
theorem thm_chhs_mod {q p : ℕ} [NeZero p] (hp : p.Prime) (hq1 : 1 ≤ q) (hqp : q ≤ p - 1) :
    fourCycleConst * √(q : ℝ) ≤ gamma2 (chhsModMatrix q p) ∧
      gamma2 (chhsModMatrix q p) ≤ √(q : ℝ) := by
  have hbool := isBooleanMatrix_chhsModMatrix q p
  have hrow : ∀ r : Fin q × ZMod p, ∑ c : Fin q × ZMod p, chhsModMatrix q p r c = (q : ℝ) := by
    intro ⟨x, x'⟩
    rw [Fintype.sum_prod_type]
    simp [chhsModMatrix_apply]
  refine ⟨?_, (gamma2_le_rowL2Norm _).trans ((rowL2Norm_le_iff (Real.sqrt_nonneg _)).mpr fun r ↦
    Real.sqrt_le_sqrt (by simp_rw [hbool.sq_eq]; exact (hrow r).le))⟩
  have havg : (q : ℝ) ≤ matrixAvgDegree (chhsModMatrix q p) := by
    have hpos : (0 : ℝ) < (q : ℝ) * p := mul_pos (Nat.cast_pos.mpr (by omega))
      (Nat.cast_pos.mpr hp.pos)
    have hone : oneCount (chhsModMatrix q p) = (q : ℝ) * ((q : ℝ) * p) := by
      simp [oneCount_eq_sum, hrow, ZMod.card p, mul_comm]
    rw [matrixAvgDegree_eq_div, hone, Fintype.card_prod, Fintype.card_fin, ZMod.card p]
    push_cast
    refine le_of_eq ?_
    have hq_ne : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
    have hp_ne : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp.pos).ne'
    field_simp [hq_ne, hp_ne]; ring
  exact lemma_c4_free hbool (isFourCycleFree_chhsModMatrix_of_prime hp (by omega)) havg

/-- **Theorem 2.2 (part 2, integer CHHS matrix `P`)**: for all integers `q, p` with
`1 ≤ q ≤ p - 1`, `(fourCycleConst / 4) * min √q (p ^ (1/4)) ≤ gamma2 (chhsIntMatrix q p)` and
`gamma2 (chhsIntMatrix q p) ≤ 2 * min √q (p ^ (1/4))` (so `gamma2 (P(q, p)) = Θ(min(√q, p^{1/4}))`
for all `1 ≤ q ≤ p - 1`, without any primality assumption on `p`). -/
theorem thm_chhs_int {q p : ℕ} (hq1 : 1 ≤ q) (hqp : q ≤ p - 1) :
    (fourCycleConst / 4) * min √(q : ℝ) ((p : ℝ) ^ ((1 : ℝ) / 4)) ≤
        gamma2 (chhsIntMatrix q p) ∧
      gamma2 (chhsIntMatrix q p) ≤ 2 * min √(q : ℝ) ((p : ℝ) ^ ((1 : ℝ) / 4)) := by
  have hp2 : 2 ≤ p := by omega
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hbool := isBooleanMatrix_chhsIntMatrix q p
  have hrow_y : ∀ (x : Fin q) (x' : Fin p) (y : Fin q),
      (∑ y' : Fin p, if (x.1 + 1) * (y.1 + 1) + x'.1 = y'.1 then (1 : ℝ) else 0) ≤ 1 := by
    intro x x' y
    by_cases hlt : (x.1 + 1) * (y.1 + 1) + x'.1 < p
    · rw [Finset.sum_eq_single ⟨(x.1 + 1) * (y.1 + 1) + x'.1, hlt⟩
        (fun y' _ hne ↦ by split_ifs with h <;> [exact (hne (Fin.ext h.symm)).elim; rfl])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp
    · rw [Finset.sum_eq_zero fun y' _ ↦ by
        split_ifs with h <;> [exact (hlt (h ▸ y'.2)).elim; rfl]]
      norm_num
  have hcol_x : ∀ (x : Fin q) (y : Fin q) (y' : Fin p),
      (∑ x' : Fin p, if (x.1 + 1) * (y.1 + 1) + x'.1 = y'.1 then (1 : ℝ) else 0) ≤ 1 := by
    intro x y y'
    by_cases hle : (x.1 + 1) * (y.1 + 1) ≤ y'.1
    · let x₀ : Fin p := ⟨y'.1 - (x.1 + 1) * (y.1 + 1), by omega⟩
      rw [Finset.sum_eq_single x₀
        (fun x' _ hne ↦ by
          split_ifs with h <;> [exact (hne (Fin.ext (by simp [x₀]; omega))).elim; rfl])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp [x₀, Nat.add_sub_of_le hle]
    · rw [Finset.sum_eq_zero fun x' _ ↦ by split_ifs with h <;> [omega; rfl]]; norm_num
  -- Upper bound: `gamma2 P ≤ √q` AND `gamma2 P ≤ 2 * p ^ (1 / 4)`.
  have hup_q : gamma2 (chhsIntMatrix q p) ≤ √(q : ℝ) :=
    (gamma2_le_rowL2Norm _).trans ((rowL2Norm_le_iff (Real.sqrt_nonneg _)).mpr fun ⟨x, x'⟩ ↦
      Real.sqrt_le_sqrt <| by
        simp only [Fintype.sum_prod_type, chhsIntMatrix_apply]
        simpa using Finset.sum_le_card_nsmul Finset.univ _ (1 : ℝ) fun y _ ↦ hrow_y x x' y)
  have hup_p : gamma2 (chhsIntMatrix q p) ≤ 2 * (p : ℝ) ^ ((1 : ℝ) / 4) := by
    have hp14 : √(√(p : ℝ)) = (p : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hp_pos.le]; norm_num
    -- Split `P = P₁ + P₂` at `x.1 + 1 ≤ √p`: `P₁` has col sums `≤ √p`, `P₂` has row sums `≤ √p`!
    let P₁ : Matrix (Fin q × Fin p) (Fin q × Fin p) ℝ :=
      Matrix.of fun r c ↦ if (r.1.1 : ℝ) + 1 ≤ √(p : ℝ) then chhsIntMatrix q p r c else 0
    let P₂ : Matrix (Fin q × Fin p) (Fin q × Fin p) ℝ :=
      Matrix.of fun r c ↦ if (r.1.1 : ℝ) + 1 ≤ √(p : ℝ) then 0 else chhsIntMatrix q p r c
    have hsplit : chhsIntMatrix q p = P₁ + P₂ := by
      ext r c; simp only [P₁, P₂, Matrix.add_apply, Matrix.of_apply]; split_ifs <;> simp
    have hγ1 : gamma2 P₁ ≤ √(√(p : ℝ)) :=
      (gamma2_le_colL2Norm P₁).trans ((colL2Norm_le_iff (Real.sqrt_nonneg _)).mpr fun ⟨y, y'⟩ ↦
        Real.sqrt_le_sqrt <| by
          classical
          rw [Fintype.sum_prod_type]
          let Sx : Finset (Fin q) := Finset.univ.filter fun x : Fin q ↦ (x.1 : ℝ) + 1 ≤ √p
          have h1 : (∑ x : Fin q, ∑ x' : Fin p, P₁ (x, x') (y, y') ^ 2) ≤ (Sx.card : ℝ) := by
            rw [← Finset.sum_subset (Finset.subset_univ Sx) fun x _ hx ↦ by
              have hnot : ¬ ((x.1 : ℝ) + 1 ≤ √p) := by simpa [Sx] using hx
              simp [P₁, hnot]]
            simpa using Finset.sum_le_card_nsmul Sx _ (1 : ℝ) fun x hx ↦ by
              have hle : (x.1 : ℝ) + 1 ≤ √p := (Finset.mem_filter.mp hx).2
              simpa [P₁, hle, chhsIntMatrix_apply] using hcol_x x y y'
          have hSxc : Sx.card ≤ Nat.floor (√(p : ℝ)) := by
            rw [← Finset.card_range (Nat.floor (√(p : ℝ)))]
            refine Finset.card_le_card_of_injOn Fin.val (fun x hx ↦ Finset.mem_range.mpr ?_)
              (fun _ _ _ _ h ↦ Fin.ext h)
            have hle : ((x.1 + 1 : ℕ) : ℝ) ≤ √(p : ℝ) := by
              push_cast; exact (Finset.mem_filter.mp hx).2
            have := Nat.le_floor hle; omega
          exact h1.trans ((by exact_mod_cast hSxc : (Sx.card : ℝ) ≤ _).trans
            (Nat.floor_le (Real.sqrt_nonneg p))))
    have hγ2 : gamma2 P₂ ≤ √(√(p : ℝ)) :=
      (gamma2_le_rowL2Norm P₂).trans ((rowL2Norm_le_iff (Real.sqrt_nonneg _)).mpr fun ⟨x, x'⟩ ↦
        Real.sqrt_le_sqrt <| by
          classical
          by_cases hx : (x.1 : ℝ) + 1 ≤ √(p : ℝ)
          · simp [P₂, hx]
          have hx_gt : √(p : ℝ) < ((x.1 + 1 : ℕ) : ℝ) := by push_cast; exact not_le.mp hx
          rw [Fintype.sum_prod_type]
          let Sy : Finset (Fin q) := Finset.univ.filter fun y : Fin q ↦ (y.1 : ℝ) + 1 ≤ √p
          have h1 : (∑ y : Fin q, ∑ y' : Fin p, P₂ (x, x') (y, y') ^ 2) ≤ (Sy.card : ℝ) := by
            rw [← Finset.sum_subset (Finset.subset_univ Sy) fun y _ hy ↦ by
              have hy_gt : √(p : ℝ) < ((y.1 + 1 : ℕ) : ℝ) := by
                push_cast; exact not_le.mp (by simpa [Sy] using hy)
              refine Finset.sum_eq_zero fun y' _ ↦ ?_
              have hprod_gt : (p : ℝ) < ((x.1 + 1 : ℕ) : ℝ) * ((y.1 + 1 : ℕ) : ℝ) := by
                calc (p : ℝ) = √p * √p := (Real.mul_self_sqrt hp_pos.le).symm
                  _ < ((x.1 + 1 : ℕ) : ℝ) * ((y.1 + 1 : ℕ) : ℝ) :=
                      mul_lt_mul'' hx_gt hy_gt (Real.sqrt_nonneg p) (Real.sqrt_nonneg p)
              have hgt_nat : p < (x.1 + 1) * (y.1 + 1) := by exact_mod_cast hprod_gt
              have hne : (x.1 + 1) * (y.1 + 1) + x'.1 ≠ y'.1 := by have := y'.2; omega
              simp [P₂, hx, chhsIntMatrix_apply, hne]]
            simpa using Finset.sum_le_card_nsmul Sy _ (1 : ℝ) fun y _ ↦ by
              simpa [P₂, hx, chhsIntMatrix_apply] using hrow_y x x' y
          have hSyc : Sy.card ≤ Nat.floor (√(p : ℝ)) := by
            rw [← Finset.card_range (Nat.floor (√(p : ℝ)))]
            refine Finset.card_le_card_of_injOn Fin.val (fun y hy ↦ Finset.mem_range.mpr ?_)
              (fun _ _ _ _ h ↦ Fin.ext h)
            have hle : ((y.1 + 1 : ℕ) : ℝ) ≤ √(p : ℝ) := by
              push_cast; exact (Finset.mem_filter.mp hy).2
            have := Nat.le_floor hle; omega
          exact h1.trans ((by exact_mod_cast hSyc : (Sy.card : ℝ) ≤ _).trans
            (Nat.floor_le (Real.sqrt_nonneg p))))
    rw [hsplit, ← hp14]
    linarith [gamma2_add_le P₁ P₂]
  have hupper : gamma2 (chhsIntMatrix q p) ≤ 2 * min √(q : ℝ) ((p : ℝ) ^ ((1 : ℝ) / 4)) := by
    rw [mul_min_of_nonneg _ _ two_pos.le]
    exact le_min (by linarith [Real.sqrt_nonneg (q : ℝ)]) hup_p
  -- Lower bound: restrict to the leading `r = min q ⌊√p / 2⌋` slopes!
  refine ⟨?_, hupper⟩
  have hc4_pos := fourCycleConst_pos
  by_cases hp16 : p < 16
  · have hne0 : chhsIntMatrix q p ≠ 0 := fun h0 ↦ by
      have := congrFun (congrFun h0 (⟨0, by omega⟩, ⟨0, by omega⟩))
        (⟨0, by omega⟩, ⟨1, by omega⟩)
      simp [chhsIntMatrix_apply] at this
    have h1 : 1 ≤ gamma2 (chhsIntMatrix q p) := one_le_gamma2_of_boolean_ne_zero hbool hne0
    have hp14_le : (p : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
      calc (p : ℝ) ^ ((1 : ℝ) / 4) ≤ (16 : ℝ) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow hp_pos.le (by exact_mod_cast hp16.le) (by norm_num)
        _ = 2 := by rw [show (16 : ℝ) =
          (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le]; norm_num
    have hmin_le : min √(q : ℝ) ((p : ℝ) ^ ((1 : ℝ) / 4)) ≤ 2 := (min_le_right _ _).trans hp14_le
    have hc_le1 : fourCycleConst ≤ 1 := by unfold fourCycleConst; norm_num
    nlinarith
  have hsp_ge4 : 4 ≤ √(p : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (not_lt.mp hp16))
  let r : ℕ := min q (Nat.floor (√(p : ℝ) / 2))
  have hr1 : 1 ≤ r := le_min hq1 (Nat.le_floor (by linarith))
  have hrq : r ≤ q := min_le_left _ _
  have hr_le_sp : (r : ℝ) ≤ √(p : ℝ) / 2 :=
    (by exact_mod_cast min_le_right q _ : (r : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
  have hrsq : r * r ≤ p / 4 := by
    have : (r : ℝ) * r ≤ (p : ℝ) / 4 := by
      calc (r : ℝ) * r ≤ (√p / 2) * (√p / 2) :=
            mul_le_mul hr_le_sp hr_le_sp (by positivity) (by positivity)
        _ = √p * √p / (2 * 2) := div_mul_div_comm _ _ _ _
        _ = (p : ℝ) / 4 := by rw [Real.mul_self_sqrt hp_pos.le]; norm_num
    have hnat : 4 * (r * r) ≤ p := by exact_mod_cast (by linarith : 4 * ((r : ℝ) * r) ≤ p)
    omega
  -- Submatrix on `Fin r × Fin p`: every `x, y < r` and `x' < p / 2` has `(x+1)(y+1) + x' < p`!
  let emb : Fin r × Fin p ↪ Fin q × Fin p :=
    ⟨fun z ↦ (Fin.castLE hrq z.1, z.2), fun a b h ↦
      Prod.ext (Fin.ext (congrArg (fun w : Fin q × Fin p ↦ w.1.1) h))
        (congrArg (Prod.snd : Fin q × Fin p → Fin p) h)⟩
  let N := (chhsIntMatrix q p).submatrix emb emb
  have havgN : (r : ℝ) / 3 ≤ matrixAvgDegree N := by
    have hones : (r : ℝ) * r * ((p / 2 : ℕ) : ℝ) ≤ oneCount N := by
      simp only [oneCount_eq_sum, Fintype.sum_prod_type]
      have hterm : ∀ (x y : Fin r) (x' : Fin p), x'.1 < p / 2 →
          (1 : ℝ) ≤ ∑ y' : Fin p, N (x, x') (y, y') := fun x y x' hx' ↦ by
        have hmul : (x.1 + 1) * (y.1 + 1) ≤ r * r := Nat.mul_le_mul x.2 y.2
        have hlt : (x.1 + 1) * (y.1 + 1) + x'.1 < p := by omega
        refine Finset.single_le_sum (f := fun y' ↦ N (x, x') (y, y'))
          (fun y' _ ↦ hbool.nonneg _ _) (Finset.mem_univ ⟨(x.1 + 1) * (y.1 + 1) + x'.1, hlt⟩)
          |>.trans' ?_
        exact ((chhsIntMatrix_apply q p (emb (x, x'))
          (emb (y, ⟨(x.1 + 1) * (y.1 + 1) + x'.1, hlt⟩))).trans (ite_eq_left rfl)).ge
      let Fp : Finset (Fin p) := Finset.univ.filter fun z : Fin p ↦ z.1 < p / 2
      calc (r : ℝ) * r * ((p / 2 : ℕ) : ℝ)
          = ∑ _x : Fin r, ∑ _x' ∈ Fp, ∑ _y : Fin r, (1 : ℝ) := by
            have hfc : Fp.card = p / 2 := by
              calc Fp.card = (Finset.range (p / 2)).card :=
                    Finset.card_bij (fun z _ ↦ z.1)
                      (fun z hz ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hz).2)
                      (fun _ _ _ _ h ↦ Fin.ext h)
                      (fun a ha ↦ ⟨⟨a, by have := Finset.mem_range.mp ha; omega⟩,
                        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)
                _ = p / 2 := Finset.card_range _
            simp [hfc, mul_left_comm, mul_comm]
        _ ≤ ∑ x : Fin r, ∑ x' ∈ Fp, ∑ y : Fin r, ∑ y' : Fin p, N (x, x') (y, y') :=
            Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun x' hx' ↦
              Finset.sum_le_sum fun y _ ↦ hterm x y x' (Finset.mem_filter.mp hx').2
        _ ≤ ∑ x : Fin r, ∑ x' : Fin p, ∑ y : Fin r, ∑ y' : Fin p, N (x, x') (y, y') :=
            Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ _) fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                Finset.sum_nonneg fun _ _ ↦ hbool.nonneg _ _
    have hp2_ge : (p : ℝ) / 3 ≤ ((p / 2 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
      exact_mod_cast (show p ≤ (p / 2) * 3 by omega)
    have hrp_pos : (0 : ℝ) < (r : ℝ) * p := by positivity
    rw [matrixAvgDegree_eq_div, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      le_div_iff₀ (by
      push_cast; linarith)]
    push_cast
    have : (r : ℝ) * r * (p / 3) ≤ (r : ℝ) * r * ((p / 2 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hp2_ge (by positivity)
    linarith
  have hγN := (lemma_c4_free (hbool.submatrix _ _)
    ((isFourCycleFree_chhsIntMatrix q p).submatrix emb.injective emb.injective) havgN).trans
    (gamma2_submatrix_le _ _ _)
  have hmin_le : min √(q : ℝ) ((p : ℝ) ^ ((1 : ℝ) / 4)) ≤ 4 * √((r : ℝ) / 3) := by
    rcases le_total q (Nat.floor (√(p : ℝ) / 2)) with h1 | h2
    · have hreq : r = q := min_eq_left h1
      refine (min_le_left _ _).trans ?_
      rw [hreq, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4), ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) q])
    · have hreq : r = Nat.floor (√(p : ℝ) / 2) := min_eq_right h2
      have hr_ge : √(p : ℝ) / 4 ≤ (r : ℝ) := by
        rw [hreq]; linarith [Nat.lt_floor_add_one (√(p : ℝ) / 2)]
      refine (min_le_right _ _).trans ?_
      rw [show (p : ℝ) ^ ((1 : ℝ) / 4) = √(√(p : ℝ)) by
            rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hp_pos.le]; norm_num,
        ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4), ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
  nlinarith

end Papers.arxiv_2506_23989
