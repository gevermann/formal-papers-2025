module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tingzeng Wu, Wenwei Zhang, and Hong-Jian Lai
   (arXiv metadata lists Tingzeng Wu), "Two identities of hook immanantal polynomials of (di)graphs
   and their applications" (arXiv metadata title: "On the edge reconstruction of the second
   immanantal polynomials of undirected graph and digraph"), arXiv:2507.14607v1,
   https://arxiv.org/abs/2507.14607. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2507_14607.Defs

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Inclusion-Exclusion Hook Immanant Matrix Identities and Counterexamples

This module develops matrix-level inclusion-exclusion identities for the `k`-th hook immanant
inside `namespace Papers.arxiv_2507_14607`, using only standard Lean axioms. It proves the
repaired matrix identities corresponding to Lemmas 3.1, 3.2, and 3.3 of the source paper,
together with concrete complex-matrix counterexamples refuting the literal compiled statements
of those three lemmas.

## Main declarations

- **Rim-hook immanants**: `horizRimImmanant`, `vertRimImmanant`,
  `horizRimImmanant_charmatrix_adjMatrix`, `vertRimImmanant_charmatrix_adjMatrix`.
- **Single-entry keeping and zeroing**: `hookImmanant_eq_keepEntry_add_zeroEntry`, `lemma_3_1`,
  `lemma_3_1_symm`, `lemma_3_1_counterexample`.
- **Symmetric-pair zeroing**: `hookImmanant_zeroSymEntry_self`, `hookImmanant_zeroSymEntry_ne`,
  `lemma_3_2_general`, `lemma_3_2_two_mul`, `lemma_3_2`, `lemma_3_2_of_isSymm`,
  `lemma_3_2_counterexample`.
- **Support-restricted symmetric identities**: `lemma_3_3_of_subset`, `lemma_3_3`,
  `lemma_3_3_counterexample`.
-/

namespace Papers.arxiv_2507_14607

open scoped Matrix

public section

/-! ### Rim-Hook Immanants for Arbitrary Matrices -/

section RimImmanants

/-- The horizontal 2-rim-hook minor immanant of `B` after deleting rows and columns `i` and `j`,
equal to `(deleteTwoRowCol B i j).hookImmanant (k - 2)` for `2 ≤ k` and `0` otherwise. -/
noncomputable def horizRimImmanant {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (k : ℕ) (B : Matrix ι ι R) (i j : ι) : R :=
  if 2 ≤ k then (deleteTwoRowCol B i j).hookImmanant (k - 2) else 0

/-- Definitional unfolding of `horizRimImmanant`. -/
theorem horizRimImmanant_def {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (k : ℕ) (B : Matrix ι ι R) (i j : ι) :
    horizRimImmanant k B i j =
      if 2 ≤ k then (deleteTwoRowCol B i j).hookImmanant (k - 2) else 0 := by
  rfl

/-- The vertical 2-rim-hook minor immanant of `B` after deleting rows and columns `i` and `j`,
returning `1` for the empty minor when `k = 1` and `(deleteTwoRowCol B i j).hookImmanant k`
otherwise. -/
noncomputable def vertRimImmanant {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (k : ℕ) (B : Matrix ι ι R) (i j : ι) : R :=
  if Fintype.card {x : ι // x ≠ i ∧ x ≠ j} = 0 ∧ k = 1 then 1
  else (deleteTwoRowCol B i j).hookImmanant k

/-- Definitional unfolding of `vertRimImmanant`. -/
theorem vertRimImmanant_def {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (k : ℕ) (B : Matrix ι ι R) (i j : ι) :
    vertRimImmanant k B i j =
      if Fintype.card {x : ι // x ≠ i ∧ x ≠ j} = 0 ∧ k = 1 then 1
      else (deleteTwoRowCol B i j).hookImmanant k := by
  rfl

/-- On the characteristic matrix of a simple graph adjacency matrix, `horizRimImmanant` agrees
with `graphHorizRimPoly`. -/
theorem horizRimImmanant_charmatrix_adjMatrix {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (k : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    horizRimImmanant k (G.adjMatrix R).charmatrix u v = graphHorizRimPoly k G u v R := by
  simp only [horizRimImmanant_def, graphHorizRimPoly_def, deleteTwoRowCol_charmatrix_adjMatrix,
    Matrix.hookImmanantPoly_def]

/-- On the characteristic matrix of a simple graph adjacency matrix, `vertRimImmanant` agrees
with `graphVertRimPoly`. -/
theorem vertRimImmanant_charmatrix_adjMatrix {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (k : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    vertRimImmanant k (G.adjMatrix R).charmatrix u v = graphVertRimPoly k G u v R := by
  simp only [vertRimImmanant_def, graphVertRimPoly_def, deleteTwoRowCol_charmatrix_adjMatrix,
    Matrix.hookImmanantPoly_def]

end RimImmanants

/-! ### Private Permutation-Product and Index-Partition Helpers -/

section Helpers

private lemma keepEntry_reindex {ι κ R : Type*} [DecidableEq ι] [DecidableEq κ] [Zero R]
    (e : ι ≃ κ) (B : Matrix ι ι R) (i j : ι) :
    (keepEntry B i j).reindex e e = keepEntry (B.reindex e e) (e i) (e j) := by
  ext s t
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, keepEntry_apply, e.symm_apply_eq]

private lemma zeroEntry_reindex {ι κ R : Type*} [DecidableEq ι] [DecidableEq κ] [Zero R]
    (e : ι ≃ κ) (B : Matrix ι ι R) (i j : ι) :
    (zeroEntry B i j).reindex e e = zeroEntry (B.reindex e e) (e i) (e j) := by
  ext s t
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, zeroEntry_apply, e.symm_apply_eq]

private lemma zeroSymEntry_reindex {ι κ R : Type*} [DecidableEq ι] [DecidableEq κ] [Zero R]
    (e : ι ≃ κ) (B : Matrix ι ι R) (i j : ι) :
    (zeroSymEntry B i j).reindex e e = zeroSymEntry (B.reindex e e) (e i) (e j) := by
  ext s t
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, zeroSymEntry_apply, e.symm_apply_eq]

private lemma prod_keepEntry {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (B : Matrix ι ι R) (i j : ι) (σ : Equiv.Perm ι) :
    ∏ r : ι, keepEntry B i j (σ r) r = if σ j = i then ∏ r : ι, B (σ r) r else 0 := by
  by_cases h : σ j = i
  · rw [ite_eq_left h]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    by_cases hr : r = j
    · subst hr; simp [keepEntry_apply, h]
    · have hσr : σ r ≠ i := fun h' ↦ hr (σ.injective (h'.trans h.symm))
      simp [keepEntry_apply, hr, hσr]
  · rw [ite_eq_right h]
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp [keepEntry_apply, h]

private lemma prod_zeroEntry {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (B : Matrix ι ι R) (i j : ι) (σ : Equiv.Perm ι) :
    ∏ r : ι, zeroEntry B i j (σ r) r = if σ j ≠ i then ∏ r : ι, B (σ r) r else 0 := by
  by_cases h : σ j = i
  · rw [ite_eq_right (not_not.mpr h)]
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp [zeroEntry_apply, h]
  · rw [ite_eq_left h]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    by_cases hr : r = j
    · subst hr; simp [zeroEntry_apply, h]
    · simp [zeroEntry_apply, hr]

private lemma prod_zeroSymEntry {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (B : Matrix ι ι R) (i j : ι) (σ : Equiv.Perm ι) :
    ∏ r : ι, zeroSymEntry B i j (σ r) r =
      if σ j ≠ i ∧ σ i ≠ j then ∏ r : ι, B (σ r) r else 0 := by
  by_cases h : σ j ≠ i ∧ σ i ≠ j
  · rw [ite_eq_left h]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [zeroSymEntry_apply]
    split_ifs with hcond
    · rcases hcond with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
      · exact False.elim (h.1 h1)
      · exact False.elim (h.2 h1)
    · rfl
  · rw [ite_eq_right h]
    by_cases h1 : σ j = i
    · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp [zeroSymEntry_apply, h1]
    · have h2 : σ i = j := by
        by_contra hne
        exact h ⟨h1, hne⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [zeroSymEntry_apply, h2]

private lemma prod_keepEntry_keepEntry {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (B : Matrix ι ι R) {i j : ι} (hij : i ≠ j) (σ : Equiv.Perm ι) :
    ∏ r : ι, keepEntry (keepEntry B i j) j i (σ r) r =
      if σ j = i ∧ σ i = j then ∏ r : ι, B (σ r) r else 0 := by
  by_cases h : σ j = i ∧ σ i = j
  · rw [ite_eq_left h]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    by_cases hrj : r = j
    · subst hrj
      simp [keepEntry_apply, h.1, hij, hij.symm]
    · by_cases hri : r = i
      · subst hri
        simp [keepEntry_apply, h.2, hij, hij.symm]
      · have hσi : σ r ≠ i := fun h' ↦ hrj (σ.injective (h'.trans h.1.symm))
        have hσj : σ r ≠ j := fun h' ↦ hri (σ.injective (h'.trans h.2.symm))
        simp [keepEntry_apply, hrj, hri, hσi, hσj]
  · rw [ite_eq_right h]
    by_cases h2 : σ i = j
    · have h1 : σ j ≠ i := fun h' ↦ h ⟨h', h2⟩
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      by_cases hjj : σ j = j <;> simp [keepEntry_apply, h1, hjj, hij.symm]
    · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [keepEntry_apply, h2]

private lemma sum_fin_prod_split {n : ℕ} {R : Type*} [AddCommMonoid R] (f : Fin n → Fin n → R) :
    (∑ i : Fin n, ∑ j : Fin n, f i j) =
      (∑ i : Fin n, f i i) +
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), (f p.1 p.2 + f p.2 p.1) := by
  let S_eq := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2)
  let S_lt := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  let S_gt := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1)
  have hdisj1 : Disjoint S_eq S_lt :=
    Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ (ne_of_lt h2) h1
  have hdisj2 : Disjoint (S_eq ∪ S_lt) S_gt := by
    refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
    have hgt : p.2 < p.1 := (Finset.mem_filter.mp hp2).2
    rcases Finset.mem_union.mp hp1 with heq | hlt
    · exact (ne_of_gt hgt) (Finset.mem_filter.mp heq).2
    · exact lt_asymm (Finset.mem_filter.mp hlt).2 hgt
  have hunion : S_eq ∪ S_lt ∪ S_gt = Finset.univ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      S_eq, S_lt, S_gt]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  have hdiag : ∑ p ∈ S_eq, f p.1 p.2 = ∑ i : Fin n, f i i := by
    refine Finset.sum_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ h ↦ Prod.ext h
        (((Finset.mem_filter.mp hp₁).2.symm.trans h).trans (Finset.mem_filter.mp hp₂).2))
      (fun i _ ↦ ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      (fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2])
  have hswap : ∑ p ∈ S_gt, f p.1 p.2 = ∑ p ∈ S_lt, f p.2 p.1 := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun p₁ _ p₂ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun p hp ↦ ⟨(p.2, p.1),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  calc ∑ i : Fin n, ∑ j : Fin n, f i j
      = ∑ p : Fin n × Fin n, f p.1 p.2 :=
          (Fintype.sum_prod_type (fun p : Fin n × Fin n ↦ f p.1 p.2)).symm
    _ = ∑ p ∈ S_eq ∪ S_lt ∪ S_gt, f p.1 p.2 := by rw [hunion]
    _ = (∑ p ∈ S_eq, f p.1 p.2) + (∑ p ∈ S_lt, f p.1 p.2) + (∑ p ∈ S_gt, f p.1 p.2) := by
          rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    _ = (∑ i : Fin n, f i i) +
          ((∑ p ∈ S_lt, f p.1 p.2) + (∑ p ∈ S_lt, f p.2 p.1)) := by
          rw [hdiag, hswap, add_assoc]
    _ = (∑ i : Fin n, f i i) + ∑ p ∈ S_lt, (f p.1 p.2 + f p.2 p.1) := by
          rw [Finset.sum_add_distrib]

private lemma sum_fin_le_split {n : ℕ} {R : Type*} [AddCommMonoid R] (f : Fin n → Fin n → R) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≤ p.2), f p.1 p.2) =
      (∑ i : Fin n, f i i) +
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), f p.1 p.2 := by
  let S_eq := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2)
  let S_lt := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  have hdisj : Disjoint S_eq S_lt :=
    Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ (ne_of_lt h2) h1
  have hunion : S_eq ∪ S_lt = Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≤ p.2) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S_eq, S_lt,
      le_iff_eq_or_lt]
  rw [← hunion, Finset.sum_union hdisj]
  congr 1
  refine Finset.sum_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
    (fun p₁ hp₁ p₂ hp₂ h ↦ Prod.ext h
      (((Finset.mem_filter.mp hp₁).2.symm.trans h).trans (Finset.mem_filter.mp hp₂).2))
    (fun i _ ↦ ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
    (fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2])

private lemma card_fin_lt_pairs (n : ℕ) :
    (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).card = n * (n - 1) / 2 := by
  have hsplit := sum_fin_prod_split (n := n) (R := ℕ) (fun _ _ ↦ 1)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    show (1 + 1 : ℕ) = 2 from rfl] at hsplit
  have hmul : 2 * (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).card = n * (n - 1) := by
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have : (m + 1) * (m + 1) = (m + 1) + (m + 1) * m := by ring
      omega
  omega

private lemma two_mul_choose_pairs_cast (n : ℕ) {R : Type*} [CommRing R] :
    (2 : R) * ((n * (n - 1) / 2 : ℕ) : R) = (n : R) ^ 2 - (n : R) := by
  have hdiv : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
    have heven : Even (n * (n - 1)) := Nat.even_mul_pred_self n
    exact Nat.mul_div_cancel' (even_iff_two_dvd.mp heven)
  calc (2 : R) * ((n * (n - 1) / 2 : ℕ) : R)
      = ((2 * (n * (n - 1) / 2) : ℕ) : R) := by push_cast; rfl
    _ = ((n * (n - 1) : ℕ) : R) := by rw [hdiv]
    _ = (n : R) ^ 2 - (n : R) := by
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        ring

end Helpers

/-! ### Single-Entry Keeping/Zeroing Decomposition and Repaired Sum Identity -/

section Lemma31

/-- Splitting a matrix at entry `(i, j)` decomposes its `k`-th hook immanant into the sum of the
hook immanants of `keepEntry B i j` and `zeroEntry B i j`. -/
theorem hookImmanant_eq_keepEntry_add_zeroEntry {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (k : ℕ) (B : Matrix ι ι R) (i j : ι) :
    B.hookImmanant k = (keepEntry B i j).hookImmanant k + (zeroEntry B i j).hookImmanant k := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  rw [← Matrix.hookImmanant_reindex e k B,
    ← Matrix.hookImmanant_reindex e k (keepEntry B i j), keepEntry_reindex,
    ← Matrix.hookImmanant_reindex e k (zeroEntry B i j), zeroEntry_reindex,
    Matrix.hookImmanant_fin_eq_sum_hookChar, Matrix.hookImmanant_fin_eq_sum_hookChar,
    Matrix.hookImmanant_fin_eq_sum_hookChar, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [prod_keepEntry, prod_zeroEntry, ← mul_add]
  congr 1
  by_cases h : σ (e j) = e i
  · simp [h]
  · simp [h]

/-- Summing the `k`-th hook immanants of `keepEntry B i j` over all ordered pairs `(i, j)` yields
`|ι|` times the `k`-th hook immanant of `B`. -/
theorem lemma_3_1 {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (k : ℕ) (B : Matrix ι ι R) :
    ∑ i : ι, ∑ j : ι, (keepEntry B i j).hookImmanant k =
      (Fintype.card ι : R) * B.hookImmanant k := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hlhs : (∑ i : ι, ∑ j : ι, (keepEntry B i j).hookImmanant k) =
      ∑ i : Fin (Fintype.card ι), ∑ j : Fin (Fintype.card ι),
        (keepEntry (B.reindex e e) i j).hookImmanant k := by
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Matrix.hookImmanant_reindex e k (keepEntry B (e.symm i) (e.symm j)),
      keepEntry_reindex, e.apply_symm_apply, e.apply_symm_apply]
  rw [hlhs, ← Matrix.hookImmanant_reindex e k B]
  simp_rw [Matrix.hookImmanant_fin_eq_sum_hookChar, prod_keepEntry, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext j
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hinner : ∀ j : Fin (Fintype.card ι),
      (∑ i : Fin (Fintype.card ι),
        if σ j = i then
          (Nat.Partition.hookChar (Fintype.card ι) k σ : R) *
            ∏ r : Fin (Fintype.card ι), (B.reindex e e) (σ r) r
        else 0) =
      (Nat.Partition.hookChar (Fintype.card ι) k σ : R) *
        ∏ r : Fin (Fintype.card ι), (B.reindex e e) (σ r) r := fun j ↦ by
    simp
  simp_rw [hinner]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- For a symmetric `n × n` matrix `B`, the diagonal terms plus twice the strictly upper-triangular
`keepEntry` hook immanants equal `n` times the `k`-th hook immanant of `B`. -/
theorem lemma_3_1_symm {n : ℕ} {R : Type*} [CommRing R] (k : ℕ)
    (B : Matrix (Fin n) (Fin n) R) (hB : B.IsSymm) :
    (∑ i : Fin n, (keepEntry B i i).hookImmanant k) +
      2 * (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        (keepEntry B p.1 p.2).hookImmanant k) =
      (n : R) * B.hookImmanant k := by
  have htr : ∀ i j : Fin n, (keepEntry B j i).hookImmanant k = (keepEntry B i j).hookImmanant k :=
    fun i j ↦ by
      rw [← Matrix.hookImmanant_transpose k (keepEntry B j i), keepEntry_transpose, hB.eq]
  have hfull := lemma_3_1 k B
  rw [Fintype.card_fin] at hfull
  rw [← hfull, sum_fin_prod_split]
  congr 1
  rw [two_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [htr p.1 p.2]

end Lemma31

/-! ### Symmetric-Pair Zeroing Decomposition and Repaired Second Matrix Identity -/

section Lemma32

/-- Zeroing a diagonal entry `(i, i)` subtracts `(keepEntry B i i).hookImmanant k` from
`B.hookImmanant k`. -/
theorem hookImmanant_zeroSymEntry_self {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (k : ℕ) (B : Matrix ι ι R) (i : ι) :
    (zeroSymEntry B i i).hookImmanant k = B.hookImmanant k - (keepEntry B i i).hookImmanant k := by
  rw [zeroSymEntry_self, hookImmanant_eq_keepEntry_add_zeroEntry k B i i, add_sub_cancel_left]

private lemma hookImmanant_inclExcl_ne {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (k : ℕ) (B : Matrix ι ι R) {i j : ι} (hij : i ≠ j) :
    (zeroSymEntry B i j).hookImmanant k + (keepEntry B i j).hookImmanant k +
        (keepEntry B j i).hookImmanant k =
      B.hookImmanant k + (keepEntry (keepEntry B i j) j i).hookImmanant k := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have heij : e i ≠ e j := fun h ↦ hij (e.injective h)
  rw [← Matrix.hookImmanant_reindex e k (zeroSymEntry B i j), zeroSymEntry_reindex,
    ← Matrix.hookImmanant_reindex e k (keepEntry B i j), keepEntry_reindex,
    ← Matrix.hookImmanant_reindex e k (keepEntry B j i), keepEntry_reindex,
    ← Matrix.hookImmanant_reindex e k B,
    ← Matrix.hookImmanant_reindex e k (keepEntry (keepEntry B i j) j i),
    keepEntry_reindex, keepEntry_reindex]
  simp_rw [Matrix.hookImmanant_fin_eq_sum_hookChar, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [prod_zeroSymEntry, prod_keepEntry, prod_keepEntry, prod_keepEntry_keepEntry _ heij]
  by_cases h1 : σ (e j) = e i <;> by_cases h2 : σ (e i) = e j <;> simp [h1, h2]

private lemma card_subtype_ne_and_ne {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι}
    (hij : i ≠ j) : Fintype.card {x : ι // x ≠ i ∧ x ≠ j} + 2 = Fintype.card ι := by
  have h2 : 2 ≤ Fintype.card ι := by
    have hle := Finset.card_le_univ ({i, j} : Finset ι)
    rwa [Finset.card_pair hij] at hle
  have hc0 := Fintype.card_congr (Equiv.subtypeEquivRight (α := ι)
    (p := fun x ↦ x ≠ i ∧ x ≠ j) (q := fun x ↦ x ∉ ({i, j} : Finset ι))
    (fun _ ↦ by simp [not_or]))
  rw [hc0, Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_pair hij]
  omega

private lemma hookImmanant_keepEntry_keepEntry {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] {k : ℕ} (hk1 : 1 ≤ k) (B : Matrix ι ι R) {i j : ι} (hij : i ≠ j) :
    (keepEntry (keepEntry B i j) j i).hookImmanant k =
      B i j * B j i * (horizRimImmanant k B i j - vertRimImmanant k B i j) := by
  let M : Matrix ι ι R := keepEntry (keepEntry B i j) j i
  have hrow : ∀ t : ι, t ≠ i → t ≠ j → M i t = 0 := fun t hti htj ↦ by
    simp [M, keepEntry_apply, hij, hti, htj]
  have hcol : ∀ s : ι, s ≠ i → s ≠ j → M s i = 0 := fun s _ hsj ↦ by
    simp [M, keepEntry_apply, hsj]
  have hmain := Matrix.hookImmanant_eq_sum_fixed_plus_swap M hij hrow hcol hk1
  have hMii : M i i = 0 := by simp [M, keepEntry_apply, hij]
  have hMij : M i j = B i j := by simp [M, keepEntry_apply, hij, hij.symm]
  have hMji : M j i = B j i := by simp [M, keepEntry_apply, hij, hij.symm]
  have hsub : M.submatrix (Subtype.val : {x : ι // x ≠ i ∧ x ≠ j} → ι) Subtype.val =
      deleteTwoRowCol B i j := by
    ext x y
    simp [M, deleteTwoRowCol_apply, keepEntry_apply, x.2.1, x.2.2, y.2.1, y.2.2]
  have hcard_iff : Fintype.card ι = 2 ↔ Fintype.card {x : ι // x ≠ i ∧ x ≠ j} = 0 := by
    have hc := card_subtype_ne_and_ne hij
    omega
  rw [hMii, zero_mul, zero_add, hMij, hMji, hsub] at hmain
  simpa only [horizRimImmanant_def, vertRimImmanant_def, hcard_iff] using hmain

/-- Inclusion-exclusion decomposition for zeroing a symmetric off-diagonal pair `(i, j)` with
`i ≠ j` and `1 ≤ k`. -/
theorem hookImmanant_zeroSymEntry_ne {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {k : ℕ} (hk1 : 1 ≤ k) (B : Matrix ι ι R) {i j : ι} (hij : i ≠ j) :
    (zeroSymEntry B i j).hookImmanant k =
      B.hookImmanant k - (keepEntry B i j).hookImmanant k - (keepEntry B j i).hookImmanant k +
        B i j * B j i * (horizRimImmanant k B i j - vertRimImmanant k B i j) := by
  have hie := hookImmanant_inclExcl_ne k B hij
  have hkk := hookImmanant_keepEntry_keepEntry hk1 B hij
  rw [hkk] at hie
  linear_combination hie

/-- Division-free general form of the second matrix identity over any commutative ring `R`,
holding for every square matrix `B : Matrix (Fin n) (Fin n) R` and `1 ≤ k`. -/
theorem lemma_3_2_general {n : ℕ} {R : Type*} [CommRing R] {k : ℕ} (hk1 : 1 ≤ k)
    (B : Matrix (Fin n) (Fin n) R) :
    ((n * (n - 1) / 2 : ℕ) : R) * B.hookImmanant k =
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≤ p.2),
         (zeroSymEntry B p.1 p.2).hookImmanant k) -
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
         B p.1 p.2 * B p.2 p.1 * horizRimImmanant k B p.1 p.2) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
         B p.1 p.2 * B p.2 p.1 * vertRimImmanant k B p.1 p.2) := by
  let S_lt := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  have hle := sum_fin_le_split (fun i j : Fin n ↦ (zeroSymEntry B i j).hookImmanant k)
  have hdiag : (∑ i : Fin n, (zeroSymEntry B i i).hookImmanant k) =
      (n : R) * B.hookImmanant k - ∑ i : Fin n, (keepEntry B i i).hookImmanant k := by
    simp_rw [hookImmanant_zeroSymEntry_self]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hoff : (∑ p ∈ S_lt, (zeroSymEntry B p.1 p.2).hookImmanant k) =
      ((n * (n - 1) / 2 : ℕ) : R) * B.hookImmanant k -
        (∑ p ∈ S_lt,
          ((keepEntry B p.1 p.2).hookImmanant k + (keepEntry B p.2 p.1).hookImmanant k)) +
        (∑ p ∈ S_lt, B p.1 p.2 * B p.2 p.1 * horizRimImmanant k B p.1 p.2) -
        (∑ p ∈ S_lt, B p.1 p.2 * B p.2 p.1 * vertRimImmanant k B p.1 p.2) := by
    have hcongr : ∑ p ∈ S_lt, (zeroSymEntry B p.1 p.2).hookImmanant k =
        ∑ p ∈ S_lt,
          (B.hookImmanant k -
            ((keepEntry B p.1 p.2).hookImmanant k + (keepEntry B p.2 p.1).hookImmanant k) +
            B p.1 p.2 * B p.2 p.1 * horizRimImmanant k B p.1 p.2 -
            B p.1 p.2 * B p.2 p.1 * vertRimImmanant k B p.1 p.2) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [hookImmanant_zeroSymEntry_ne hk1 B (ne_of_lt (Finset.mem_filter.mp hp).2)]
      ring
    rw [hcongr, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, card_fin_lt_pairs]
  have hkeep : (∑ i : Fin n, (keepEntry B i i).hookImmanant k) +
      (∑ p ∈ S_lt, ((keepEntry B p.1 p.2).hookImmanant k + (keepEntry B p.2 p.1).hookImmanant k)) =
      (n : R) * B.hookImmanant k := by
    dsimp only [S_lt]
    rw [← sum_fin_prod_split (fun i j : Fin n ↦ (keepEntry B i j).hookImmanant k)]
    simpa only [Fintype.card_fin] using lemma_3_1 k B
  rw [hle, hdiag, hoff]
  linear_combination hkeep

/-- Twice the second matrix identity over any commutative ring `R`, holding for arbitrary square
matrices `B : Matrix (Fin n) (Fin n) R` and `1 ≤ k`. -/
theorem lemma_3_2_two_mul {n : ℕ} {R : Type*} [CommRing R] {k : ℕ} (hk1 : 1 ≤ k)
    (B : Matrix (Fin n) (Fin n) R) :
    ((n : R) ^ 2 - (n : R)) * B.hookImmanant k =
      2 * ((∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≤ p.2),
              (zeroSymEntry B p.1 p.2).hookImmanant k) -
           (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
              B p.1 p.2 * B p.2 p.1 * horizRimImmanant k B p.1 p.2) +
           (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
              B p.1 p.2 * B p.2 p.1 * vertRimImmanant k B p.1 p.2)) := by
  rw [← lemma_3_2_general hk1 B, ← mul_assoc, two_mul_choose_pairs_cast]

/-- Repaired second matrix identity over any characteristic-zero field, with `B p.1 p.2 * B p.2 p.1`
replacing `B p.1 p.2 ^ 2` so that symmetry of `B` is not needed. -/
theorem lemma_3_2 {n : ℕ} {R : Type*} [Field R] [CharZero R] {k : ℕ} (hk1 : 1 ≤ k)
    (B : Matrix (Fin n) (Fin n) R) :
    (1 / 2 : R) * ((n : R) ^ 2 - (n : R)) * B.hookImmanant k =
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≤ p.2),
         (zeroSymEntry B p.1 p.2).hookImmanant k) -
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
         B p.1 p.2 * B p.2 p.1 * horizRimImmanant k B p.1 p.2) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
         B p.1 p.2 * B p.2 p.1 * vertRimImmanant k B p.1 p.2) := by
  rw [← lemma_3_2_general hk1 B, ← two_mul_choose_pairs_cast n (R := R)]
  ring

/-- Repaired second matrix identity for symmetric matrices over a characteristic-zero field,
recovering the `B p.1 p.2 ^ 2` factors. -/
theorem lemma_3_2_of_isSymm {n : ℕ} {R : Type*} [Field R] [CharZero R] {k : ℕ} (hk1 : 1 ≤ k)
    (B : Matrix (Fin n) (Fin n) R) (hB : B.IsSymm) :
    (1 / 2 : R) * ((n : R) ^ 2 - (n : R)) * B.hookImmanant k =
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≤ p.2),
         (zeroSymEntry B p.1 p.2).hookImmanant k) -
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
         B p.1 p.2 ^ 2 * horizRimImmanant k B p.1 p.2) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
         B p.1 p.2 ^ 2 * vertRimImmanant k B p.1 p.2) := by
  have hsym : ∀ p : Fin n × Fin n, B p.1 p.2 * B p.2 p.1 = B p.1 p.2 ^ 2 := fun p ↦ by
    rw [hB.apply p.2 p.1, sq]
  simpa only [hsym] using lemma_3_2 hk1 B

end Lemma32

/-! ### Support-Restricted Symmetric Matrix Identity -/

section Lemma33

/-- Subset form of the symmetric matrix hook-immanant identity over any commutative ring `R`,
restricting the off-diagonal sums to any `E ⊆ {p | p.1 < p.2}` containing the off-diagonal
support of `B` and the diagonal sum to any `D` containing the diagonal support of `B`. -/
theorem lemma_3_3_of_subset {n : ℕ} {R : Type*} [CommRing R] {k : ℕ} (hk1 : 1 ≤ k)
    (B : Matrix (Fin n) (Fin n) R) (hB : B.IsSymm)
    (E : Finset (Fin n × Fin n)) (hElt : ∀ p ∈ E, p.1 < p.2)
    (hE : ∀ p : Fin n × Fin n, p.1 < p.2 → B p.1 p.2 ≠ 0 → p ∈ E)
    (D : Finset (Fin n)) (hD : ∀ i : Fin n, B i i ≠ 0 → i ∈ D) :
    ((E.card : R) - ((n - D.card : ℕ) : R)) * B.hookImmanant k =
      (∑ i ∈ D, (zeroSymEntry B i i).hookImmanant k) +
      (∑ p ∈ E, (zeroSymEntry B p.1 p.2).hookImmanant k) -
      (∑ p ∈ E, B p.1 p.2 ^ 2 * horizRimImmanant k B p.1 p.2) +
      (∑ p ∈ E, B p.1 p.2 ^ 2 * vertRimImmanant k B p.1 p.2) := by
  let S_lt := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  have hEsub : E ⊆ S_lt := fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hElt p hp⟩
  have hgen := lemma_3_2_general hk1 B
  rw [sum_fin_le_split (fun i j : Fin n ↦ (zeroSymEntry B i j).hookImmanant k)] at hgen
  have hDsplit : (∑ i : Fin n, (zeroSymEntry B i i).hookImmanant k) =
      (∑ i ∈ D, (zeroSymEntry B i i).hookImmanant k) +
        ((n - D.card : ℕ) : R) * B.hookImmanant k := by
    rw [← Finset.sum_sdiff (Finset.subset_univ D), add_comm]
    congr 1
    have hconst : ∑ i ∈ Finset.univ \ D, (zeroSymEntry B i i).hookImmanant k =
        ∑ _ ∈ Finset.univ \ D, B.hookImmanant k := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have h0 : B i i = 0 := by
        by_contra hne
        exact (Finset.mem_sdiff.mp hi).2 (hD i hne)
      rw [zeroSymEntry_eq_self_of_eq_zero h0 h0]
    rw [hconst, Finset.sum_const, nsmul_eq_mul,
      Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin]
  have hEsplit : (∑ p ∈ S_lt, (zeroSymEntry B p.1 p.2).hookImmanant k) =
      (∑ p ∈ E, (zeroSymEntry B p.1 p.2).hookImmanant k) +
        ((S_lt.card - E.card : ℕ) : R) * B.hookImmanant k := by
    rw [← Finset.sum_sdiff hEsub, add_comm]
    congr 1
    have hconst : ∑ p ∈ S_lt \ E, (zeroSymEntry B p.1 p.2).hookImmanant k =
        ∑ _ ∈ S_lt \ E, B.hookImmanant k := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
      have hnotE : p ∉ E := (Finset.mem_sdiff.mp hp).2
      have h0 : B p.1 p.2 = 0 := by
        by_contra hne
        exact hnotE (hE p hlt hne)
      have h0' : B p.2 p.1 = 0 := by rw [hB.apply p.1 p.2, h0]
      rw [zeroSymEntry_eq_self_of_eq_zero h0 h0']
    rw [hconst, Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hEsub]
  have hRimSum : ∀ g : Fin n × Fin n → R,
      (∑ p ∈ S_lt, B p.1 p.2 * B p.2 p.1 * g p) = ∑ p ∈ E, B p.1 p.2 ^ 2 * g p := fun g ↦ by
    rw [← Finset.sum_subset hEsub]
    · refine Finset.sum_congr rfl fun p _ ↦ by rw [hB.apply p.1 p.2, sq]
    · intro p hp hnotE
      have h0 : B p.1 p.2 = 0 := by
        by_contra hne
        exact hnotE (hE p (Finset.mem_filter.mp hp).2 hne)
      simp [h0]
  have hcard : ((S_lt.card - E.card : ℕ) : R) = ((n * (n - 1) / 2 : ℕ) : R) - (E.card : R) := by
    rw [Nat.cast_sub (Finset.card_le_card hEsub), card_fin_lt_pairs]
  rw [hDsplit, hEsplit, hRimSum (fun p ↦ horizRimImmanant k B p.1 p.2),
    hRimSum (fun p ↦ vertRimImmanant k B p.1 p.2), hcard] at hgen
  linear_combination hgen

/-- Repaired support-restricted identity for symmetric matrices `B`, with the corrected `+` sign
before the vertical rim-hook sum. -/
theorem lemma_3_3 {n : ℕ} {R : Type*} [CommRing R] [DecidableEq R] {k : ℕ} (hk1 : 1 ≤ k)
    (B : Matrix (Fin n) (Fin n) R) (hB : B.IsSymm) :
    let I₁ := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≤ p.2 ∧ B p.1 p.2 ≠ 0)
    let I₂ := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ B p.1 p.2 ≠ 0)
    let c := (Finset.univ.filter (fun i : Fin n ↦ B i i = 0)).card
    ((I₂.card : R) - (c : R)) * B.hookImmanant k =
      (∑ p ∈ I₁, (zeroSymEntry B p.1 p.2).hookImmanant k) -
      (∑ p ∈ I₂, B p.1 p.2 ^ 2 * horizRimImmanant k B p.1 p.2) +
      (∑ p ∈ I₂, B p.1 p.2 ^ 2 * vertRimImmanant k B p.1 p.2) := by
  intro I₁ I₂ c
  let D : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ B i i ≠ 0)
  have hsub := lemma_3_3_of_subset hk1 B hB I₂
    (fun p hp ↦ (Finset.mem_filter.mp hp).2.1)
    (fun p hlt hne ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hne⟩)
    D (fun i hne ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
  have hc : n - D.card = c := by
    have hcomp : Finset.univ.filter (fun i : Fin n ↦ B i i = 0) = Finset.univ \ D := by
      ext i
      simp [D]
    rw [show c = (Finset.univ.filter (fun i : Fin n ↦ B i i = 0)).card from rfl, hcomp,
      Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin]
  have hI1 : (∑ p ∈ I₁, (zeroSymEntry B p.1 p.2).hookImmanant k) =
      (∑ i ∈ D, (zeroSymEntry B i i).hookImmanant k) +
      (∑ p ∈ I₂, (zeroSymEntry B p.1 p.2).hookImmanant k) := by
    let Ddiag : Finset (Fin n × Fin n) :=
      Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2 ∧ B p.1 p.2 ≠ 0)
    have hdisj : Disjoint Ddiag I₂ :=
      Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ (ne_of_lt h2.1) h1.1
    have hunion : Ddiag ∪ I₂ = I₁ := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Ddiag, I₂, I₁,
        le_iff_eq_or_lt]
      tauto
    rw [← hunion, Finset.sum_union hdisj]
    congr 1
    refine Finset.sum_bij (fun p _ ↦ p.1)
      (fun p hp ↦ by
        have h := (Finset.mem_filter.mp hp).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1 ▸ h.2⟩)
      (fun p₁ hp₁ p₂ hp₂ h ↦ Prod.ext h
        (((Finset.mem_filter.mp hp₁).2.1.symm.trans h).trans (Finset.mem_filter.mp hp₂).2.1))
      (fun i hi ↦ ⟨(i, i),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.mp hi).2⟩, rfl⟩)
      (fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2.1])
  rw [← hc, hI1]
  exact hsub

end Lemma33

/-! ### Counterexamples Refuting the Literal Compiled Matrix Identities -/

section Counterexamples

private lemma vertRimImmanant_fin3_one_zero_one (B : Matrix (Fin 3) (Fin 3) ℂ) :
    vertRimImmanant 1 B 0 1 = B 2 2 := by
  let e : {x : Fin 3 // x ≠ 0 ∧ x ≠ 1} ≃ Fin 1 :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ ⟨2, by decide, by decide⟩
      left_inv := fun ⟨x, hx0, hx1⟩ ↦ by
        apply Subtype.ext
        fin_cases x <;> simp at hx0 hx1 ⊢
      right_inv := fun y ↦ by fin_cases y; rfl }
  have hcard : Fintype.card {x : Fin 3 // x ≠ 0 ∧ x ≠ 1} = 1 := by
    rw [Fintype.card_congr e, Fintype.card_fin]
  simp only [vertRimImmanant_def, hcard, one_ne_zero, false_and, ↓reduceIte]
  rw [← Matrix.hookImmanant_reindex e 1 (deleteTwoRowCol B 0 1),
    Matrix.hookImmanant_one_eq_det (by decide), Matrix.det_fin_one]
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, deleteTwoRowCol_apply, e]

/-- Counterexample refuting the upper-triangular sum identity on a symmetric `2 × 2` complex
matrix at `k = 1`, where the left-hand side is `-1` and the right-hand side is `-2`. -/
theorem lemma_3_1_counterexample :
    ∃ B : Matrix (Fin 2) (Fin 2) ℂ, B.IsSymm ∧
      (∑ p ∈ Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 ≤ p.2),
        (keepEntry B p.1 p.2).hookImmanant 1) ≠ (2 : ℂ) * B.hookImmanant 1 := by
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
  refine ⟨B, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  · have hS : Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 ≤ p.2) =
        {(0, 0), (0, 1), (1, 1)} := by decide
    rw [hS]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      Fin.reduceEq, and_false, or_self, not_false_eq_true, Finset.sum_singleton, and_self,
      false_and]
    simp only [Matrix.hookImmanant_one_eq_det (by decide : 1 ≤ Fintype.card (Fin 2)),
      Matrix.det_fin_two, keepEntry_apply, B]
    norm_num

/-- Counterexample refuting the unassumed-symmetry identity with `B p.1 p.2 ^ 2` on a
non-symmetric `3 × 3` complex matrix at `k = 1`, where the left-hand side is `0` and the
right-hand side is `1`. -/
theorem lemma_3_2_counterexample :
    ∃ B : Matrix (Fin 3) (Fin 3) ℂ,
      (1 / 2 : ℂ) * ((3 : ℂ) ^ 2 - 3) * B.hookImmanant 1 ≠
        (∑ p ∈ Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦ p.1 ≤ p.2),
          (zeroSymEntry B p.1 p.2).hookImmanant 1) -
        (∑ p ∈ Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦ p.1 < p.2),
          B p.1 p.2 ^ 2 * horizRimImmanant 1 B p.1 p.2) +
        (∑ p ∈ Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦ p.1 < p.2),
          B p.1 p.2 ^ 2 * vertRimImmanant 1 B p.1 p.2) := by
  let B : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 0, 0, 0; 0, 0, 1]
  refine ⟨B, ?_⟩
  have hBdet : B.hookImmanant 1 = 0 := by
    rw [Matrix.hookImmanant_one_eq_det (by decide), Matrix.det_fin_three]
    simp [B]
  have hzero : ∀ p : Fin 3 × Fin 3, (zeroSymEntry B p.1 p.2).hookImmanant 1 = 0 := fun p ↦ by
    rw [Matrix.hookImmanant_one_eq_det (by decide)]
    refine Matrix.det_eq_zero_of_row_eq_zero (1 : Fin 3) fun j ↦ ?_
    rw [zeroSymEntry_apply]
    split_ifs
    · rfl
    · fin_cases j <;> simp [B]
  have hhoriz : ∀ p : Fin 3 × Fin 3, horizRimImmanant 1 B p.1 p.2 = 0 := fun p ↦ by
    rw [horizRimImmanant_def]
    simp
  have hSlt : Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦ p.1 < p.2) =
      {(0, 1), (0, 2), (1, 2)} := by decide
  have hvert : (∑ p ∈ Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦ p.1 < p.2),
      B p.1 p.2 ^ 2 * vertRimImmanant 1 B p.1 p.2) = 1 := by
    rw [hSlt]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      Fin.reduceEq, and_false, or_self, not_false_eq_true, Finset.sum_singleton, false_and]
    rw [vertRimImmanant_fin3_one_zero_one]
    simp [B]
  rw [hBdet, Finset.sum_eq_zero (fun p _ ↦ hzero p),
    Finset.sum_eq_zero (fun p _ ↦ by rw [hhoriz p, mul_zero]), hvert]
  norm_num

/-- Counterexample refuting the sign-flipped support-restricted symmetric identity on a symmetric
`3 × 3` complex matrix at `k = 1`, where the left-hand side is `0` and the right-hand side is
`-2`. -/
theorem lemma_3_3_counterexample :
    let _ : DecidableEq ℂ := Classical.decEq ℂ
    ∃ B : Matrix (Fin 3) (Fin 3) ℂ, B.IsSymm ∧
      let I₁ := Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦ p.1 ≤ p.2 ∧ B p.1 p.2 ≠ 0)
      let I₂ := Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦ p.1 < p.2 ∧ B p.1 p.2 ≠ 0)
      let c := (Finset.univ.filter (fun i : Fin 3 ↦ B i i = 0)).card
      ((I₂.card : ℂ) - (c : ℂ)) * B.hookImmanant 1 ≠
        (∑ p ∈ I₁, (zeroSymEntry B p.1 p.2).hookImmanant 1) -
        (∑ p ∈ I₂,
          (B p.1 p.2 ^ 2 * horizRimImmanant 1 B p.1 p.2 +
            B p.1 p.2 ^ 2 * vertRimImmanant 1 B p.1 p.2)) := by
  classical
  let B : Matrix (Fin 3) (Fin 3) ℂ := !![1, 1, 0; 1, 1, 0; 0, 0, 1]
  refine ⟨B, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  · dsimp only
    have hBdet : B.hookImmanant 1 = 0 := by
      rw [Matrix.hookImmanant_one_eq_det (by decide), Matrix.det_fin_three]
      simp [B]
    have hI1 : Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦ p.1 ≤ p.2 ∧ B p.1 p.2 ≠ 0) =
        {(0, 0), (0, 1), (1, 1), (2, 2)} := by
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [B]
    have hI2 : Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦ p.1 < p.2 ∧ B p.1 p.2 ≠ 0) =
        {(0, 1)} := by
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [B]
    have hsum1 : (∑ p ∈ ({(0, 0), (0, 1), (1, 1), (2, 2)} : Finset (Fin 3 × Fin 3)),
        (zeroSymEntry B p.1 p.2).hookImmanant 1) = -1 := by
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
        Fin.reduceEq, and_false, or_self, not_false_eq_true, Finset.sum_singleton, false_and]
      simp only [Matrix.hookImmanant_one_eq_det (by decide : 1 ≤ Fintype.card (Fin 3)),
        Matrix.det_fin_three, zeroSymEntry_apply, B]
      norm_num
    have hsum2 : (∑ p ∈ ({(0, 1)} : Finset (Fin 3 × Fin 3)),
        (B p.1 p.2 ^ 2 * horizRimImmanant 1 B p.1 p.2 +
          B p.1 p.2 ^ 2 * vertRimImmanant 1 B p.1 p.2)) = 1 := by
      rw [Finset.sum_singleton, horizRimImmanant_def, vertRimImmanant_fin3_one_zero_one]
      simp [B]
    rw [hBdet, hI1, hI2, hsum1, hsum2]
    norm_num

end Counterexamples

end

end Papers.arxiv_2507_14607
