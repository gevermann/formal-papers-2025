module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rami Luisto, "A short survey on almost orthogonal vectors in a few specific large dimensions",
arXiv:2510.23609 (v1), https://arxiv.org/abs/2510.23609v1. Original paper copyright (c) 2025 Rami
Luisto, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2510_23609.Basic

/-!
# Explicit Almost Orthogonal Constructions, Antipodal Riesz Energy, and Clique Pruning

This module formalizes the explicit `(n + 2)`-vector construction from Section 4.2, the antipodal
Riesz `p`-energy from Section 5.1.3, and the candidate-pruning clique reduction from Section 5.2
of Rami Luisto, *A short survey on almost orthogonal vectors in a few specific large dimensions*
(`arXiv:2510.23609v1`), proved under standard Lean axioms:

1. **Explicit `(n + 2)` construction in `ℝ^{768}` (and any even dimension `n ≥ 2`)**: adding the
   all-ones unit vector `u_+ = (1, 1, …, 1) / √n` and alternating unit vector
   `u_- = (1, -1, 1, -1, …) / √n` to the standard basis gives `n + 2` pairwise `(1 / √n)`-almost
   orthogonal unit vectors; in `ℝ^{768}` this yields `770` pairwise `0.04`-almost orthogonal unit
   vectors (`1 / √768 < 0.04`).
2. **Antipodal Riesz `p`-energy**: defines both the `Fin k × Bool`-indexed antipodal family
   `antipodalFamily` and the literal `2 * k`-vector concatenation `[v₁, …, vₖ, -v₁, …, -vₖ]`
   (`antipodalSequence`), defines `antipodalRieszEnergy`, proves its equivalence to the `i < j`
   energy sum `∑_{i < j} 1 / dist (w i) (w j) ^ p` (`antipodalRieszEnergy_eq_sum_lt`), establishes
   linear-isometry invariance and strict positivity (`antipodalRieszEnergy_pos`), proves the
   closest-pair lower bound, and deduces the intrinsic pairwise absolute cosine-similarity bound
   `|cosineSimilarity (v i) (v j)| ≤ 1 - (antipodalRieszEnergy p v) ^ (-2 / p) / 2` for distinct
   non-collinear unit vectors.
3. **Candidate-pruning clique characterization**: defines `almostOrthogonalityGraph ε v` on an
   indexed family `v : ι → V` and proves that a finite subset `s : Finset ι` of nonzero vectors
   is a clique (or `m`-clique) if and only if `fun i : s ↦ v i` is pairwise `ε`-almost orthogonal.

## Main declarations

* `Papers.arxiv_2510_23609.exists_add_two_almostOrthogonal_even_dim`,
  `Papers.arxiv_2510_23609.exists_770_almostOrthogonal_fin768`
* `Papers.arxiv_2510_23609.antipodalSequence`,
  `Papers.arxiv_2510_23609.antipodalSequence_def`,
  `Papers.arxiv_2510_23609.antipodalSequence_of_lt`,
  `Papers.arxiv_2510_23609.antipodalSequence_of_ge`
* `Papers.arxiv_2510_23609.antipodalFamily`,
  `Papers.arxiv_2510_23609.antipodalFamily_def`,
  `Papers.arxiv_2510_23609.antipodalRieszEnergy`,
  `Papers.arxiv_2510_23609.antipodalRieszEnergy_def`,
  `Papers.arxiv_2510_23609.antipodalRieszEnergy_eq_sum_lt`,
  `Papers.arxiv_2510_23609.antipodalRieszEnergy_map_linearIsometry`,
  `Papers.arxiv_2510_23609.antipodalRieszEnergy_pos`,
  `Papers.arxiv_2510_23609.antipodalRieszEnergy_ge_pair_contribution`,
  `Papers.arxiv_2510_23609.abs_cosineSimilarity_le_of_antipodalRieszEnergy`
* `Papers.arxiv_2510_23609.almostOrthogonalityGraph`,
  `Papers.arxiv_2510_23609.almostOrthogonalityGraph_adj`,
  `Papers.arxiv_2510_23609.isClique_almostOrthogonalityGraph_iff_pairwiseAlmostOrthogonal`,
  `Papers.arxiv_2510_23609.isNClique_almostOrthogonalityGraph_iff_pairwiseAlmostOrthogonal`

## Source correspondence

* `main.tex` (`arXiv:2510.23609v1`):
  - Section 4.2 (`\label{sec:JohnsonLindenstrauss}`, lines 765–766): explicit `(n + 2)`-vector
    construction in even dimension and `770`-vector construction in `ℝ^{768}`
    (`exists_add_two_almostOrthogonal_even_dim`, `exists_770_almostOrthogonal_fin768`).
  - Section 5.1.3 (lines 822–834): Riesz `p`-energy on antipodal-augmented unit vectors
    (`antipodalSequence`, `antipodalFamily`, `antipodalRieszEnergy`,
    `antipodalRieszEnergy_eq_sum_lt`, `antipodalRieszEnergy_map_linearIsometry`,
    `antipodalRieszEnergy_pos`, `antipodalRieszEnergy_ge_pair_contribution`,
    `abs_cosineSimilarity_le_of_antipodalRieszEnergy`).
  - Section 5.2 (lines 861–863): subset-pruning formulation as a clique problem in the threshold
    graph of pairwise `ε`-almost orthogonality (`almostOrthogonalityGraph`,
    `isClique_almostOrthogonalityGraph_iff_pairwiseAlmostOrthogonal`,
    `isNClique_almostOrthogonalityGraph_iff_pairwiseAlmostOrthogonal`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_23609

open Real InnerProductGeometry
open scoped RealInnerProductSpace

noncomputable section

section ExplicitConstructions

private lemma sum_range_two_mul_alt_sign (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m), (if Even k then (1 : ℝ) else -1) = 0 := by
  induction m with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    have he : Even (2 * r) := ⟨r, by omega⟩
    have ho : ¬ Even (2 * r + 1) := by rintro ⟨q, hq⟩; omega
    simp [he, ho]

/-- Appending the all-ones vector `(1, 1, …, 1) / √n` and the alternating vector
`(1, -1, 1, -1, …) / √n` to the standard basis of `ℝ^n` (`n ≥ 2` even) produces `n + 2` unit
vectors that are pairwise `(1 / √n)`-almost orthogonal. -/
theorem exists_add_two_almostOrthogonal_even_dim {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    ∃ v : Fin (n + 2) → EuclideanSpace ℝ (Fin n),
      (∀ i, ‖v i‖ = 1) ∧ PairwiseAlmostOrthogonal (1 / Real.sqrt (n : ℝ)) v := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let uPlus : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ : Fin n ↦ 1 / Real.sqrt (n : ℝ)
  let uAlt : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun k : Fin n ↦ (if Even k.val then (1 : ℝ) else -1) / Real.sqrt (n : ℝ)
  have huPlus_norm : ‖uPlus‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin n, ‖uPlus i‖ ^ 2 = 1 := by
      simp only [uPlus, Real.norm_eq_abs, sq_abs, div_pow, one_pow, Real.sq_sqrt hn_pos.le,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']
    rw [hsum, Real.sqrt_one]
  have huAlt_norm : ‖uAlt‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin n, ‖uAlt i‖ ^ 2 = 1 := by
      have hterm : ∀ k : Fin n, ‖uAlt k‖ ^ 2 = 1 / (n : ℝ) := fun k ↦ by
        dsimp only [uAlt]
        rw [Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hn_pos.le]
        split_ifs <;> norm_num
      rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']
    rw [hsum, Real.sqrt_one]
  have hinner_plus_alt : ⟪uPlus, uAlt⟫ = 0 := by
    rw [PiLp.inner_apply]
    obtain ⟨m, rfl⟩ := heven
    have hsum_sign : ∑ k : Fin (m + m), (if Even k.val then (1 : ℝ) else -1) = 0 := by
      have hcast : m + m = 2 * m := by omega
      have h1 : ∑ k : Fin (m + m), (if Even k.val then (1 : ℝ) else -1) =
          ∑ k ∈ Finset.range (2 * m), (if Even k then (1 : ℝ) else -1) := by
        rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ if Even k then (1 : ℝ) else -1) (2 * m)]
        exact Fintype.sum_equiv (finCongr hcast) _ _ fun k ↦ by simp
      rw [h1, sum_range_two_mul_alt_sign m]
    have hterm : ∀ k : Fin (m + m),
        ⟪uPlus k, uAlt k⟫ = (1 / ((m + m : ℕ) : ℝ)) * (if Even k.val then (1 : ℝ) else -1) := by
      intro k
      simp only [uPlus, uAlt, RCLike.inner_apply, conj_trivial]
      rw [div_mul_div_comm, Real.mul_self_sqrt hn_pos.le]
      ring
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.mul_sum, hsum_sign, mul_zero]
  let v : Fin (n + 2) → EuclideanSpace ℝ (Fin n) := fun i ↦
    if h1 : i.val < n then EuclideanSpace.single ⟨i.val, h1⟩ (1 : ℝ)
    else if i.val = n then uPlus
    else uAlt
  have hv_norm : ∀ i : Fin (n + 2), ‖v i‖ = 1 := fun i ↦ by
    dsimp only [v]
    split_ifs
    · simp
    · exact huPlus_norm
    · exact huAlt_norm
  refine ⟨v, hv_norm, ?_⟩
  rw [pairwiseAlmostOrthogonal_def]
  refine ⟨fun i ↦ norm_ne_zero_iff.mp (by rw [hv_norm i]; exact one_ne_zero), fun i j hij ↦ ?_⟩
  dsimp only
  rw [isAlmostOrthogonal_iff_of_norm_eq_one (hv_norm i) (hv_norm j)]
  dsimp only [v]
  have hsingle_uPlus : ∀ k : Fin n, |⟪EuclideanSpace.single k (1 : ℝ), uPlus⟫| ≤
      1 / Real.sqrt (n : ℝ) := fun k ↦ by
    rw [EuclideanSpace.inner_single_left]
    simp [uPlus, abs_of_pos hsqrt_pos]
  have hsingle_uAlt : ∀ k : Fin n, |⟪EuclideanSpace.single k (1 : ℝ), uAlt⟫| ≤
      1 / Real.sqrt (n : ℝ) := fun k ↦ by
    rw [EuclideanSpace.inner_single_left]
    simp only [conj_trivial, one_mul, uAlt, abs_div, abs_of_pos hsqrt_pos]
    split_ifs <;> norm_num
  by_cases hi1 : i.val < n
  · rw [dite_eq_left hi1]
    by_cases hj1 : j.val < n
    · rw [dite_eq_left hj1]
      have hne : (⟨i.val, hi1⟩ : Fin n) ≠ ⟨j.val, hj1⟩ := fun heq ↦
        hij (Fin.ext (congrArg (Fin.val : Fin n → ℕ) heq))
      rw [EuclideanSpace.inner_single_right, PiLp.single_apply, ite_eq_right hne.symm]
      simp only [conj_trivial, mul_zero, abs_zero]
      positivity
    · rw [dite_eq_right hj1]
      by_cases hj2 : j.val = n
      · rw [ite_eq_left hj2]; exact hsingle_uPlus ⟨i.val, hi1⟩
      · rw [ite_eq_right hj2]; exact hsingle_uAlt ⟨i.val, hi1⟩
  · rw [dite_eq_right hi1]
    by_cases hi2 : i.val = n
    · rw [ite_eq_left hi2]
      by_cases hj1 : j.val < n
      · rw [dite_eq_left hj1, real_inner_comm]; exact hsingle_uPlus ⟨j.val, hj1⟩
      · rw [dite_eq_right hj1]
        by_cases hj2 : j.val = n
        · exfalso; exact hij (Fin.ext (by omega))
        · rw [ite_eq_right hj2, hinner_plus_alt, abs_zero]; positivity
    · rw [ite_eq_right hi2]
      by_cases hj1 : j.val < n
      · rw [dite_eq_left hj1, real_inner_comm]; exact hsingle_uAlt ⟨j.val, hj1⟩
      · rw [dite_eq_right hj1]
        by_cases hj2 : j.val = n
        · rw [ite_eq_left hj2, real_inner_comm, hinner_plus_alt, abs_zero]; positivity
        · exfalso; exact hij (Fin.ext (by omega))

/-- Concrete `770`-vector construction in `ℝ^{768}`: there exist `770` unit vectors in
`EuclideanSpace ℝ (Fin 768)` that are pairwise `0.04`-almost orthogonal (since
`1 / √768 < 0.04`). -/
theorem exists_770_almostOrthogonal_fin768 :
    ∃ v : Fin 770 → EuclideanSpace ℝ (Fin 768),
      (∀ i, ‖v i‖ = 1) ∧ PairwiseAlmostOrthogonal (4 / 100) v := by
  obtain ⟨v, hnorm, hpao⟩ :=
    exists_add_two_almostOrthogonal_even_dim (n := 768) (by omega) ⟨384, rfl⟩
  refine ⟨v, hnorm, hpao.mono ?_⟩
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
  have hsqrt : (25 : ℝ) < Real.sqrt ((768 : ℕ) : ℝ) := by
    have hnum : (25 : ℝ) ^ 2 < ((768 : ℕ) : ℝ) := by norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ ((768 : ℕ) : ℝ)),
      Real.sqrt_nonneg ((768 : ℕ) : ℝ)]
  linarith

end ExplicitConstructions

section AntipodalRieszEnergy

section NegDefs

variable {V : Type*} [Neg V]

/-- The `2 * k`-vector antipodal sequence `[v₁, …, vₖ, -v₁, …, -vₖ]` indexed by `Fin (2 * k)`,
ordered as the `k` vectors followed by their negations. -/
def antipodalSequence {k : ℕ} (v : Fin k → V) : Fin (2 * k) → V :=
  fun idx ↦ if h : idx.val < k then v ⟨idx.val, h⟩ else -v ⟨idx.val - k, by omega⟩

/-- Definitional unfolding of `antipodalSequence`. -/
theorem antipodalSequence_def {k : ℕ} (v : Fin k → V) (idx : Fin (2 * k)) :
    antipodalSequence v idx =
      if h : idx.val < k then v ⟨idx.val, h⟩ else -v ⟨idx.val - k, by omega⟩ := by rfl

/-- Evaluation of `antipodalSequence` on the first `k` indices (`idx.val < k`). -/
@[simp, grind =]
theorem antipodalSequence_of_lt {k : ℕ} (v : Fin k → V) {idx : Fin (2 * k)} (h : idx.val < k) :
    antipodalSequence v idx = v ⟨idx.val, h⟩ := by
  rw [antipodalSequence_def, dite_eq_left h]

/-- Evaluation of `antipodalSequence` on the antipodal second half (`k ≤ idx.val`). -/
@[simp, grind =]
theorem antipodalSequence_of_ge {k : ℕ} (v : Fin k → V) {idx : Fin (2 * k)} (h : k ≤ idx.val) :
    antipodalSequence v idx = -v ⟨idx.val - k, by omega⟩ := by
  rw [antipodalSequence_def, dite_eq_right (not_lt.mpr h)]

end NegDefs

section NormedDefs

variable {V : Type*} [NormedAddCommGroup V]

/-- The antipodal-expanded family of `2 * k` vectors `[v₁, …, vₖ, -v₁, …, -vₖ]` indexed by
`Fin k × Bool`. -/
def antipodalFamily {k : ℕ} (v : Fin k → V) : Fin k × Bool → V :=
  fun p ↦ if p.2 then v p.1 else -v p.1

/-- Definitional unfolding of `antipodalFamily`. -/
theorem antipodalFamily_def {k : ℕ} (v : Fin k → V) (p : Fin k × Bool) :
    antipodalFamily v p = if p.2 then v p.1 else -v p.1 := by rfl

/-- The antipodal Riesz `p`-energy `(1 / 2) * ∑_{a ≠ b} dist (w a) (w b) ^ (-p)` (equivalently
`∑_{i < j} 1 / dist (w i) (w j) ^ p` on the `2 * k` antipodal vectors `w`). -/
def antipodalRieszEnergy {k : ℕ} (p : ℝ) (v : Fin k → V) : ℝ :=
  (1 / 2) * ∑ pair ∈ (Finset.univ : Finset (Fin k × Bool)).offDiag,
    (dist (antipodalFamily v pair.1) (antipodalFamily v pair.2)) ^ (-p)

/-- Definitional unfolding of `antipodalRieszEnergy`. -/
theorem antipodalRieszEnergy_def {k : ℕ} (p : ℝ) (v : Fin k → V) :
    antipodalRieszEnergy p v =
      (1 / 2) * ∑ pair ∈ (Finset.univ : Finset (Fin k × Bool)).offDiag,
        (dist (antipodalFamily v pair.1) (antipodalFamily v pair.2)) ^ (-p) := by rfl

/-- Exact equivalence between `antipodalRieszEnergy` and the upper-triangular sum
`∑_{i < j} 1 / (dist (w i) (w j)) ^ p` over the `2 * k`-vector antipodal sequence
`w = antipodalSequence v`. -/
theorem antipodalRieszEnergy_eq_sum_lt {k : ℕ} (p : ℝ) (v : Fin k → V) :
    antipodalRieszEnergy p v =
      ∑ ij ∈ (Finset.univ : Finset (Fin (2 * k) × Fin (2 * k))).filter
          (fun q ↦ q.1 < q.2),
        1 / (dist (antipodalSequence v ij.1) (antipodalSequence v ij.2)) ^ p := by
  let e : Fin k × Bool ≃ Fin (2 * k) :=
    { toFun := fun q ↦ if q.2 then ⟨q.1.val, by omega⟩ else ⟨k + q.1.val, by omega⟩
      invFun := fun idx ↦
        if h : idx.val < k then (⟨idx.val, h⟩, true) else (⟨idx.val - k, by omega⟩, false)
      left_inv := fun ⟨i, b⟩ ↦ by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [dite_eq_right (by omega : ¬ k + i.val < k)]
          ext <;> simp
        · simp only [↓reduceIte, dite_eq_left i.isLt, Fin.eta]
      right_inv := fun idx ↦ by
        dsimp only
        by_cases h : idx.val < k
        · rw [dite_eq_left h]; simp
        · rw [dite_eq_right h]; simp only [Bool.false_eq_true, ↓reduceIte]; ext; simp only; omega }
  have he_val : ∀ q : Fin k × Bool, antipodalSequence v (e q) = antipodalFamily v q := by
    rintro ⟨i, b⟩
    cases b
    · have hge : k ≤ (e (i, false)).val := by simp [e]
      rw [antipodalSequence_of_ge v hge, antipodalFamily_def]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show (⟨(e (i, false)).val - k, by omega⟩ : Fin k) = i from Fin.ext (by simp [e])]
    · have hlt : (e (i, true)).val < k := by simp [e]
      rw [antipodalSequence_of_lt v hlt, antipodalFamily_def]
      simp [e]
  have hsum_off :
      ∑ pair ∈ (Finset.univ : Finset (Fin k × Bool)).offDiag,
          (dist (antipodalFamily v pair.1) (antipodalFamily v pair.2)) ^ (-p) =
        ∑ ij ∈ (Finset.univ : Finset (Fin (2 * k))).offDiag,
          (dist (antipodalSequence v ij.1) (antipodalSequence v ij.2)) ^ (-p) := by
    refine Finset.sum_bij (fun pair _ ↦ (e pair.1, e pair.2)) ?_ ?_ ?_ ?_
    · intro pair hpair
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hpair ⊢
      exact e.injective.ne hpair
    · intro p₁ _ p₂ _ h
      exact Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h))
    · intro ij hij
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hij
      exact ⟨(e.symm ij.1, e.symm ij.2), by simpa using e.symm.injective.ne hij, by simp⟩
    · intro pair _; rw [he_val pair.1, he_val pair.2]
  let Slt : Finset (Fin (2 * k) × Fin (2 * k)) := Finset.univ.filter fun q ↦ q.1 < q.2
  let Sgt : Finset (Fin (2 * k) × Fin (2 * k)) := Finset.univ.filter fun q ↦ q.2 < q.1
  have hdisj : Disjoint Slt Sgt := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hunion : Slt ∪ Sgt = (Finset.univ : Finset (Fin (2 * k))).offDiag := by
    ext ⟨a, b⟩
    simp only [Slt, Sgt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_offDiag, ne_iff_lt_or_gt]
  have hswap :
      ∑ ij ∈ Sgt, (dist (antipodalSequence v ij.1) (antipodalSequence v ij.2)) ^ (-p) =
        ∑ ij ∈ Slt, (dist (antipodalSequence v ij.1) (antipodalSequence v ij.2)) ^ (-p) := by
    refine Finset.sum_bij (fun ij _ ↦ (ij.2, ij.1)) (fun _ h ↦ by simpa [Slt, Sgt] using h)
      (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun ij hij ↦ ⟨(ij.2, ij.1), by simpa [Slt, Sgt] using hij, rfl⟩)
      (fun ij _ ↦ by rw [dist_comm])
  rw [antipodalRieszEnergy_def, hsum_off, ← hunion, Finset.sum_union hdisj, hswap, ← two_mul,
    ← mul_assoc, one_div_mul_cancel two_ne_zero, one_mul]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [Real.rpow_neg dist_nonneg, one_div]

end NormedDefs

section InnerProductProps

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- `antipodalRieszEnergy` is invariant under linear isometries. -/
@[simp]
theorem antipodalRieszEnergy_map_linearIsometry {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {k : ℕ} (p : ℝ) (f : V →ₗᵢ[ℝ] W) (v : Fin k → V) :
    antipodalRieszEnergy p (fun i ↦ f (v i)) = antipodalRieszEnergy p v := by
  rw [antipodalRieszEnergy_def, antipodalRieszEnergy_def]
  congr 1
  refine Finset.sum_congr rfl fun pair _ ↦ ?_
  have h1 : antipodalFamily (fun i ↦ f (v i)) pair.1 = f (antipodalFamily v pair.1) := by
    rw [antipodalFamily_def, antipodalFamily_def]; cases pair.1.2 <;> simp
  have h2 : antipodalFamily (fun i ↦ f (v i)) pair.2 = f (antipodalFamily v pair.2) := by
    rw [antipodalFamily_def, antipodalFamily_def]; cases pair.2.2 <;> simp
  rw [h1, h2, f.dist_map]

/-- For any nonempty family (`k ≥ 1`) of unit vectors and any real exponent `p`, the antipodal
Riesz `p`-energy is strictly positive. -/
theorem antipodalRieszEnergy_pos {k : ℕ} (hk : 1 ≤ k) (p : ℝ)
    {v : Fin k → V} (hv : ∀ i, ‖v i‖ = 1) :
    0 < antipodalRieszEnergy p v := by
  let i0 : Fin k := ⟨0, by omega⟩
  let p₁ : Fin k × Bool := (i0, true)
  let p₂ : Fin k × Bool := (i0, false)
  have hp12 : p₁ ≠ p₂ := by simp [p₁, p₂]
  have hmem : (p₁, p₂) ∈ (Finset.univ : Finset (Fin k × Bool)).offDiag := by
    simp [Finset.mem_offDiag, hp12]
  have hdist : dist (antipodalFamily v p₁) (antipodalFamily v p₂) = 2 := by
    rw [antipodalFamily_def, antipodalFamily_def]
    simp only [p₁, p₂, ↓reduceIte, Bool.false_eq_true]
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ (v i0), norm_smul, hv i0, mul_one,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hterm_pos : 0 < (dist (antipodalFamily v p₁) (antipodalFamily v p₂)) ^ (-p) := by
    rw [hdist]
    exact Real.rpow_pos_of_pos two_pos (-p)
  have hle : (dist (antipodalFamily v p₁) (antipodalFamily v p₂)) ^ (-p) ≤
      ∑ q ∈ (Finset.univ : Finset (Fin k × Bool)).offDiag,
        (dist (antipodalFamily v q.1) (antipodalFamily v q.2)) ^ (-p) :=
    Finset.single_le_sum
      (f := fun q : (Fin k × Bool) × (Fin k × Bool) ↦
        (dist (antipodalFamily v q.1) (antipodalFamily v q.2)) ^ (-p))
      (fun _ _ ↦ Real.rpow_nonneg dist_nonneg (-p)) hmem
  rw [antipodalRieszEnergy_def]
  linarith

/-- For unit vectors with `i ≠ j`, the antipodal Riesz `p`-energy dominates the closest-pair
contribution `(2 * (1 - |⟪v i, v j⟫|)) ^ (-p / 2)`, showing why minimizing `antipodalRieszEnergy`
pushes pairwise absolute cosine similarities toward `0`. -/
theorem antipodalRieszEnergy_ge_pair_contribution {k : ℕ} {p : ℝ}
    {v : Fin k → V} (hv : ∀ i, ‖v i‖ = 1) {i j : Fin k} (hij : i ≠ j) :
    (2 * (1 - |⟪v i, v j⟫|)) ^ (-p / 2) ≤ antipodalRieszEnergy p v := by
  set s : Bool := decide (0 ≤ ⟪v i, v j⟫)
  let p₁ : Fin k × Bool := (i, true)
  let p₂ : Fin k × Bool := (j, s)
  have hp12 : p₁ ≠ p₂ := fun h ↦ hij (congrArg Prod.fst h)
  have hmem12 : (p₁, p₂) ∈ (Finset.univ : Finset (Fin k × Bool)).offDiag := by
    simp [Finset.mem_offDiag, hp12]
  have hmem21 : (p₂, p₁) ∈ (Finset.univ : Finset (Fin k × Bool)).offDiag := by
    simp [Finset.mem_offDiag, hp12.symm]
  have hpair_ne : (p₁, p₂) ≠ (p₂, p₁) := fun h ↦ hp12 (congrArg Prod.fst h)
  have hsum_ge :
      (dist (antipodalFamily v p₁) (antipodalFamily v p₂)) ^ (-p) +
        (dist (antipodalFamily v p₂) (antipodalFamily v p₁)) ^ (-p) ≤
      ∑ q ∈ (Finset.univ : Finset (Fin k × Bool)).offDiag,
        (dist (antipodalFamily v q.1) (antipodalFamily v q.2)) ^ (-p) := by
    have hsub : ({(p₁, p₂), (p₂, p₁)} : Finset ((Fin k × Bool) × (Fin k × Bool))) ⊆
        (Finset.univ : Finset (Fin k × Bool)).offDiag := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ ↦
      Real.rpow_nonneg (dist_nonneg : 0 ≤ dist (antipodalFamily v q.1) (antipodalFamily v q.2))
        (-p)
    rwa [Finset.sum_pair hpair_ne] at hle
  have hdist_symm : dist (antipodalFamily v p₂) (antipodalFamily v p₁) =
      dist (antipodalFamily v p₁) (antipodalFamily v p₂) := dist_comm _ _
  have hdist_sq : dist (antipodalFamily v p₁) (antipodalFamily v p₂) ^ 2 =
      2 * (1 - |⟪v i, v j⟫|) := by
    rw [dist_eq_norm, norm_sub_sq_real]
    have h1 : antipodalFamily v p₁ = v i := by simp [antipodalFamily_def, p₁]
    rw [h1, hv i]
    by_cases hge : 0 ≤ ⟪v i, v j⟫
    · have hs : s = true := by simp [s, hge]
      have h2 : antipodalFamily v p₂ = v j := by simp [antipodalFamily_def, p₂, hs]
      rw [h2, hv j, abs_of_nonneg hge]; ring
    · have hlt : ⟪v i, v j⟫ < 0 := lt_of_not_ge hge
      have hs : s = false := by simp [s, hge]
      have h2 : antipodalFamily v p₂ = -v j := by simp [antipodalFamily_def, p₂, hs]
      rw [h2, norm_neg, hv j, inner_neg_right, abs_of_neg hlt]; ring
  have hdist_eq : dist (antipodalFamily v p₁) (antipodalFamily v p₂) =
      Real.sqrt (2 * (1 - |⟪v i, v j⟫|)) := by
    rw [← Real.sqrt_sq dist_nonneg, hdist_sq]
  have hrpow_eq : (dist (antipodalFamily v p₁) (antipodalFamily v p₂)) ^ (-p) =
      (2 * (1 - |⟪v i, v j⟫|)) ^ (-p / 2) := by
    have hnonneg2 : 0 ≤ 2 * (1 - |⟪v i, v j⟫|) := by rw [← hdist_sq]; exact sq_nonneg _
    rw [hdist_eq, Real.sqrt_eq_rpow, ← Real.rpow_mul hnonneg2]
    congr 1; ring
  rw [antipodalRieszEnergy_def]
  rw [hdist_symm, hrpow_eq] at hsum_ge
  linarith

/-- Intrinsic pairwise absolute cosine-similarity bound from the antipodal Riesz `p`-energy
(`p > 0`): for any family of unit vectors and any distinct indices `i ≠ j` representing
non-collinear directions (`v i ≠ v j` and `v i ≠ -v j`),
`|cosineSimilarity (v i) (v j)| ≤ 1 - (antipodalRieszEnergy p v) ^ (-2 / p) / 2`. -/
theorem abs_cosineSimilarity_le_of_antipodalRieszEnergy {k : ℕ} {p : ℝ}
    (hp : 0 < p) {v : Fin k → V} (hv : ∀ i, ‖v i‖ = 1)
    {i j : Fin k} (hij : i ≠ j) (hdir : v i ≠ v j ∧ v i ≠ -v j) :
    |cosineSimilarity (v i) (v j)| ≤ 1 - (antipodalRieszEnergy p v) ^ (-2 / p) / 2 := by
  have hlt_one : |⟪v i, v j⟫| < 1 := by
    have hsub_pos : 0 < ‖v i - v j‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hdir.1))
    have hadd_ne : v i + v j ≠ 0 := fun h0 ↦ hdir.2 (eq_neg_of_add_eq_zero_left h0)
    have hadd_pos : 0 < ‖v i + v j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hadd_ne)
    rw [norm_sub_sq_real, hv i, hv j] at hsub_pos
    rw [norm_add_sq_real, hv i, hv j] at hadd_pos
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hd_pos : 0 < 2 * (1 - |⟪v i, v j⟫|) := by linarith
  set E : ℝ := antipodalRieszEnergy p v
  have hge : (2 * (1 - |⟪v i, v j⟫|)) ^ (-p / 2) ≤ E :=
    antipodalRieszEnergy_ge_pair_contribution hv hij
  have hE : 0 < E := lt_of_lt_of_le (Real.rpow_pos_of_pos hd_pos _) hge
  have hpair : ((2 * (1 - |⟪v i, v j⟫|)) ^ (p / 2))⁻¹ ≤ E := by
    rwa [show -p / 2 = -(p / 2) by ring, Real.rpow_neg hd_pos.le] at hge
  have hinv_le : E⁻¹ ≤ (2 * (1 - |⟪v i, v j⟫|)) ^ (p / 2) :=
    inv_le_of_inv_le₀ (Real.rpow_pos_of_pos hd_pos _) hpair
  have hrpow_le : (E⁻¹) ^ (2 / p) ≤ ((2 * (1 - |⟪v i, v j⟫|)) ^ (p / 2)) ^ (2 / p) :=
    Real.rpow_le_rpow (inv_pos.mpr hE).le hinv_le (by positivity)
  have hE_lhs : (E⁻¹) ^ (2 / p) = E ^ (-2 / p) := by
    rw [Real.inv_rpow hE.le, ← Real.rpow_neg hE.le, show -(2 / p) = -2 / p by ring]
  have hcollapse : ((2 * (1 - |⟪v i, v j⟫|)) ^ (p / 2)) ^ (2 / p) = 2 * (1 - |⟪v i, v j⟫|) := by
    rw [← Real.rpow_mul hd_pos.le, show (p / 2) * (2 / p) = 1 by field_simp [hp.ne'],
      Real.rpow_one]
  rw [hE_lhs, hcollapse] at hrpow_le
  rw [cosineSimilarity_of_norm_eq_one (hv i) (hv j)]
  linarith

end InnerProductProps

end AntipodalRieszEnergy

section CandidatePruningClique

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The threshold graph on an indexed family `v : ι → V` in which two distinct indices `i ≠ j`
are adjacent precisely when `v i` and `v j` are `ε`-almost orthogonal. -/
def almostOrthogonalityGraph {ι : Type*} (ε : ℝ) (v : ι → V) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ IsAlmostOrthogonal ε (v i) (v j)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency in `almostOrthogonalityGraph` holds if and only if the indices are distinct and the
corresponding vectors are `ε`-almost orthogonal. -/
@[simp, grind =]
theorem almostOrthogonalityGraph_adj {ι : Type*} (ε : ℝ) (v : ι → V) (i j : ι) :
    (almostOrthogonalityGraph ε v).Adj i j ↔ i ≠ j ∧ IsAlmostOrthogonal ε (v i) (v j) := by
  rfl

/-- A finite candidate subset `s : Finset ι` of nonzero vectors forms a clique in
`almostOrthogonalityGraph ε v` if and only if the restricted family `fun i : s ↦ v i` is pairwise
`ε`-almost orthogonal. -/
theorem isClique_almostOrthogonalityGraph_iff_pairwiseAlmostOrthogonal
    {ι : Type*} {ε : ℝ} {v : ι → V} {s : Finset ι} (hnz : ∀ i ∈ s, v i ≠ 0) :
    (almostOrthogonalityGraph ε v).IsClique (s : Set ι) ↔
      PairwiseAlmostOrthogonal ε (fun i : s ↦ v i) := by
  rw [SimpleGraph.isClique_iff, pairwiseAlmostOrthogonal_def]
  refine ⟨fun h ↦ ⟨fun i ↦ hnz i.1 i.2, fun i j hij ↦ ?_⟩, fun ⟨_, hpao⟩ i hi j hj hij ↦ ?_⟩
  · exact (h i.2 j.2 (Subtype.coe_ne_coe.mpr hij)).2
  · exact ⟨hij, @hpao ⟨i, hi⟩ ⟨j, hj⟩ (fun heq ↦ hij (congrArg Subtype.val heq))⟩

/-- A finite candidate subset `s : Finset ι` of nonzero vectors forms an `m`-clique in
`almostOrthogonalityGraph ε v` if and only if `s` has cardinality `m` and the restricted family
`fun i : s ↦ v i` is pairwise `ε`-almost orthogonal. -/
theorem isNClique_almostOrthogonalityGraph_iff_pairwiseAlmostOrthogonal
    {ι : Type*} {ε : ℝ} {v : ι → V} {s : Finset ι} {m : ℕ} (hnz : ∀ i ∈ s, v i ≠ 0) :
    (almostOrthogonalityGraph ε v).IsNClique m s ↔
      s.card = m ∧ PairwiseAlmostOrthogonal ε (fun i : s ↦ v i) := by
  rw [SimpleGraph.isNClique_iff, isClique_almostOrthogonalityGraph_iff_pairwiseAlmostOrthogonal hnz,
    and_comm]

end CandidatePruningClique

end

end Papers.arxiv_2510_23609
