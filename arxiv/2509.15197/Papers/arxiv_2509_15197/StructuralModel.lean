module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anamitra Chaudhuri, Yang Ni, and Anirban
   Bhattacharya, "Consistent causal discovery with equal error variances: a least-squares
   perspective" (arXiv listing: "Consistent Bayesian causal discovery for structural equation
   models with equal error variances"), arXiv:2509.15197 (2026-03-23 revision),
   https://arxiv.org/abs/2509.15197. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Statistics.Causal.DSeparation
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2509_15197.Basic

import PaperLib.Probability.GraphicalModel.BayesianNetwork

/-!
# Linear Equal-Variance Structural Equation Models (`LinearEqualVarSEM`)

Structural equation model carrier and matrix-algebraic preliminaries for `arXiv:2509.15197`,
Section 2:

1. **DAG-supported matrices and sink-elimination Gram identifiability**: nilpotency of powers
   `pow_card_eq_zero_of_isAcyclic`, unitriangular determinant `(1 - B).det = 1`, geometric-series
   inverse `(1 - B)⁻¹`, vanishing of `(1 - B)⁻¹ k j` outside `Relation.ReflTransGen D.Adj j k`
   (`Digraph.descendantSet`), and sink-elimination Gram identifiability
   `eq_of_isAcyclic_of_transpose_one_sub_mul_self_eq`.
2. **Linear equal-variance SEM carrier (`LinearEqualVarSEM`)**: structural equations over `(Ω, P)`
   with nonzero parent weights, mutually independent centered `L²` errors of common variance
   `σ ^ 2`, reduced form `X = (1 - B)⁻¹ ε`, constructors `ofErrors` and `ofProductMeasure`, and
   independence between candidate-supergraph parent vectors and nodewise latent errors.

## Main declarations

- `Papers.arxiv_2509_15197.pow_card_eq_zero_of_isAcyclic`,
  `Papers.arxiv_2509_15197.det_one_sub_of_isAcyclic`,
  `Papers.arxiv_2509_15197.isUnit_det_one_sub_of_isAcyclic`,
  `Papers.arxiv_2509_15197.isUnit_one_sub_of_isAcyclic`,
  `Papers.arxiv_2509_15197.one_sub_inv_eq_geom_sum_of_isAcyclic`,
  `Papers.arxiv_2509_15197.one_sub_inv_apply_eq_zero_of_not_reflTransGen`,
  `Papers.arxiv_2509_15197.one_sub_inv_apply_eq_zero_of_notMem_descendantSet`,
  `Papers.arxiv_2509_15197.one_sub_inv_diag_of_isAcyclic`,
  `Papers.arxiv_2509_15197.eq_of_isAcyclic_of_transpose_one_sub_mul_self_eq`
- `Papers.arxiv_2509_15197.LinearEqualVarSEM`,
  `Papers.arxiv_2509_15197.LinearEqualVarSEM.acyclicDag`,
  `Papers.arxiv_2509_15197.LinearEqualVarSEM.weightMatrix`,
  `Papers.arxiv_2509_15197.LinearEqualVarSEM.obs_eq_inv_mulVec_err`,
  `Papers.arxiv_2509_15197.LinearEqualVarSEM.ofErrors`,
  `Papers.arxiv_2509_15197.LinearEqualVarSEM.ofProductMeasure`,
  `Papers.arxiv_2509_15197.LinearEqualVarSEM.indepFun_obs_parent_err`,
  `Papers.arxiv_2509_15197.LinearEqualVarSEM.indepFun_sum_obs_parent_err`

## Source correspondence

- `BCDBiometrika.tex`:
  - Section 2, structural model (`\label{eq:model}`, lines 228–243): `LinearEqualVarSEM`,
    `LinearEqualVarSEM.weightMatrix`, `LinearEqualVarSEM.obs_eq_inv_mulVec_err`,
    `LinearEqualVarSEM.ofErrors`, `LinearEqualVarSEM.ofProductMeasure`.
  - Section 2, reduced-form matrix algebra (lines 264–268): `det_one_sub_of_isAcyclic`,
    `isUnit_one_sub_of_isAcyclic`, `eq_of_isAcyclic_of_transpose_one_sub_mul_self_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_15197

open MeasureTheory ProbabilityTheory Relation
open scoped BigOperators Matrix ENNReal

/-! ### 1. DAG-Supported Matrices and Sink-Elimination Identifiability -/

section DAGMatrixAlgebra

variable {V : Type*} [Fintype V]

private lemma submatrix_apply_eq_zero_of_le {D : Digraph V} (hD : D.IsAcyclic)
    {σ : Fin (Fintype.card V) ≃ V} (hσ : D.IsTopologicalOrdering σ)
    {B : Matrix V V ℝ} (hB : ∀ j k, ¬ D.Adj k j → B j k = 0)
    {i j : Fin (Fintype.card V)} (hij : i ≤ j) : B (σ i) (σ j) = 0 := by
  apply hB; rcases eq_or_lt_of_le hij with rfl | hlt
  · exact hD.isLoopless.not_adj_self (σ i)
  · exact hσ hlt

variable [DecidableEq V]

private lemma pow_ne_zero_reflTransGen_and_add_le {D : Digraph V} (hD : D.IsAcyclic)
    {σ : Fin (Fintype.card V) ≃ V} (hσ : D.IsTopologicalOrdering σ)
    {B : Matrix V V ℝ} (hB : ∀ j k, ¬ D.Adj k j → B j k = 0) :
    ∀ (m : ℕ) {k j : V}, (B ^ m) k j ≠ 0 →
      ReflTransGen D.Adj j k ∧ (σ.symm j : ℕ) + m ≤ (σ.symm k : ℕ)
  | 0, k, j, hne => by
    obtain rfl : k = j := by by_contra h; exact hne (by simp [h])
    exact ⟨.refl, Nat.add_zero _ ▸ le_rfl⟩
  | m + 1, k, j, hne => by
    rw [pow_succ, Matrix.mul_apply] at hne
    obtain ⟨l, -, hprod⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hadj : D.Adj j l := by by_contra hna; exact right_ne_zero_of_mul hprod (hB l j hna)
    have hlt := (hD.isTopologicalOrdering_iff_adj_imp_lt.mp hσ) hadj
    obtain ⟨hreach, hstep⟩ :=
      pow_ne_zero_reflTransGen_and_add_le hD hσ hB m (left_ne_zero_of_mul hprod)
    exact ⟨.head hadj hreach, by omega⟩

/-- A matrix `B` supported on a finite acyclic digraph `D` satisfies `B ^ Fintype.card V = 0`. -/
theorem pow_card_eq_zero_of_isAcyclic {D : Digraph V} (hD : D.IsAcyclic)
    {B : Matrix V V ℝ} (hB : ∀ j k, ¬ D.Adj k j → B j k = 0) : B ^ Fintype.card V = 0 := by
  obtain ⟨σ, hσ⟩ := hD.exists_isTopologicalOrdering
  ext k j; by_contra hne
  obtain ⟨-, hbound⟩ := pow_ne_zero_reflTransGen_and_add_le hD hσ hB (Fintype.card V) hne
  have hlt := (σ.symm k).isLt; omega

private lemma one_sub_mul_geom_sum (B : Matrix V V ℝ) :
    ∀ n : ℕ, (1 - B) * (∑ m ∈ Finset.range n, B ^ m) = 1 - B ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, Matrix.mul_add, one_sub_mul_geom_sum B n, sub_mul, one_mul,
      ← pow_succ']
    abel

/-- For any matrix `B` supported on a finite acyclic digraph `D`, `1 - B` has determinant `1`. -/
theorem det_one_sub_of_isAcyclic {D : Digraph V} (hD : D.IsAcyclic)
    {B : Matrix V V ℝ} (hB : ∀ j k, ¬ D.Adj k j → B j k = 0) : (1 - B).det = 1 := by
  obtain ⟨σ, hσ⟩ := hD.exists_isTopologicalOrdering
  have hlow : ((1 - B).submatrix σ σ).IsLowerTriangular := fun i j (hij : i < j) ↦ by
    simp [hij.ne, submatrix_apply_eq_zero_of_le hD hσ hB hij.le]
  rw [← Matrix.det_submatrix_equiv_self σ (1 - B), Matrix.det_of_isLowerTriangular _ hlow]
  exact Finset.prod_eq_one fun i _ ↦ by simp [submatrix_apply_eq_zero_of_le hD hσ hB le_rfl]

/-- For any matrix `B` supported on a finite acyclic digraph `D`, `(1 - B).det` is a unit. -/
theorem isUnit_det_one_sub_of_isAcyclic {D : Digraph V} (hD : D.IsAcyclic)
    {B : Matrix V V ℝ} (hB : ∀ j k, ¬ D.Adj k j → B j k = 0) : IsUnit (1 - B).det :=
  (det_one_sub_of_isAcyclic hD hB).symm ▸ isUnit_one

/-- For any matrix `B` supported on a finite acyclic digraph `D`, `1 - B` is invertible. -/
theorem isUnit_one_sub_of_isAcyclic {D : Digraph V} (hD : D.IsAcyclic)
    {B : Matrix V V ℝ} (hB : ∀ j k, ¬ D.Adj k j → B j k = 0) : IsUnit (1 - B) :=
  (Matrix.isUnit_iff_isUnit_det (1 - B)).mpr (isUnit_det_one_sub_of_isAcyclic hD hB)

/-- For `B` supported on a finite acyclic digraph `D`, `(1 - B)⁻¹` equals the truncated geometric
series `∑ m ∈ Finset.range (Fintype.card V), B ^ m`. -/
theorem one_sub_inv_eq_geom_sum_of_isAcyclic {D : Digraph V} (hD : D.IsAcyclic)
    {B : Matrix V V ℝ} (hB : ∀ j k, ¬ D.Adj k j → B j k = 0) :
    (1 - B)⁻¹ = ∑ m ∈ Finset.range (Fintype.card V), B ^ m := by
  apply Matrix.inv_eq_right_inv
  rw [one_sub_mul_geom_sum, pow_card_eq_zero_of_isAcyclic hD hB, sub_zero]

/-- If `¬ ReflTransGen D.Adj j k`, then `(1 - B)⁻¹ k j = 0` for any `B` supported on acyclic `D`.
-/
theorem one_sub_inv_apply_eq_zero_of_not_reflTransGen {D : Digraph V} (hD : D.IsAcyclic)
    {B : Matrix V V ℝ} (hB : ∀ j k, ¬ D.Adj k j → B j k = 0)
    {k j : V} (hnot : ¬ ReflTransGen D.Adj j k) : (1 - B)⁻¹ k j = 0 := by
  obtain ⟨σ, hσ⟩ := hD.exists_isTopologicalOrdering
  rw [one_sub_inv_eq_geom_sum_of_isAcyclic hD hB, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  by_contra hne; exact hnot (pow_ne_zero_reflTransGen_and_add_le hD hσ hB m hne).1

/-- Descendant-set formulation: if `k ∉ D.descendantSet {j}`, then `(1 - B)⁻¹ k j = 0`. -/
theorem one_sub_inv_apply_eq_zero_of_notMem_descendantSet {D : Digraph V} (hD : D.IsAcyclic)
    {B : Matrix V V ℝ} (hB : ∀ j k, ¬ D.Adj k j → B j k = 0)
    {k j : V} (hnot : k ∉ D.descendantSet {j}) : (1 - B)⁻¹ k j = 0 :=
  one_sub_inv_apply_eq_zero_of_not_reflTransGen hD hB fun hreach ↦
    hnot (Digraph.mem_descendantSet_iff.mpr ⟨j, rfl, hreach⟩)

/-- Every diagonal entry of `(1 - B)⁻¹` equals `1` when `B` is supported on an acyclic digraph. -/
theorem one_sub_inv_diag_of_isAcyclic {D : Digraph V} (hD : D.IsAcyclic)
    {B : Matrix V V ℝ} (hB : ∀ j k, ¬ D.Adj k j → B j k = 0) (j : V) : (1 - B)⁻¹ j j = 1 := by
  obtain ⟨σ, hσ⟩ := hD.exists_isTopologicalOrdering
  rw [one_sub_inv_eq_geom_sum_of_isAcyclic hD hB, Matrix.sum_apply]
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨j⟩
  rw [Finset.sum_eq_single 0]
  · simp
  · intro m _ hm0; by_contra hne
    obtain ⟨-, hbound⟩ := pow_ne_zero_reflTransGen_and_add_le hD hσ hB m hne; omega
  · simp [hpos.ne']

end DAGMatrixAlgebra

section SinkIdentifiability

private lemma sum_col_unit_mul {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ} {s : V}
    (hcol : ∀ j : V, A j s = if j = s then 1 else 0) (k : V) :
    ∑ j : V, A j s * A j k = A s k := by
  rw [Finset.sum_eq_single s]
  · simp [hcol s]
  · intro j _ hjs; simp [hcol j, hjs]
  · simp

private lemma eq_of_isAcyclic_of_gram_eq_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V], Fintype.card V = n →
      ∀ {D₁ D₂ : Digraph V}, D₁.IsAcyclic → D₂.IsAcyclic →
      ∀ {B₁ B₂ : Matrix V V ℝ},
        (∀ j k, ¬ D₁.Adj k j → B₁ j k = 0) → (∀ j k, ¬ D₂.Adj k j → B₂ j k = 0) →
        (1 - B₁)ᵀ * (1 - B₁) = (1 - B₂)ᵀ * (1 - B₂) → B₁ = B₂
  | 0, V, _, _, hn, _, _, _, _, _, _, _, _, _ => by
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
    ext i; exact isEmptyElim i
  | n + 1, V, _, _, hn, D₁, D₂, hD₁, hD₂, B₁, B₂, hB₁, hB₂, hgram => by
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨s, hs⟩ := hD₁.exists_isSink
    have hB₁_col : ∀ j : V, B₁ j s = 0 := fun j ↦ hB₁ j s (hs.not_adj j)
    have h1B₁_col : ∀ j : V, (1 - B₁) j s = if j = s then 1 else 0 :=
      fun j ↦ by simp [Matrix.one_apply, hB₁_col j]
    have hB₂_ss : B₂ s s = 0 := hB₂ s s (hD₂.isLoopless.not_adj_self s)
    have hB₂_col : ∀ j : V, B₂ j s = 0 := by
      have hss := congr_fun (congr_fun hgram s) s
      simp only [Matrix.mul_apply, Matrix.transpose_apply] at hss
      rw [sum_col_unit_mul h1B₁_col s, h1B₁_col s, ite_eq_left rfl,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ s)] at hss
      have hss_diag : (1 - B₂) s s * (1 - B₂) s s = 1 := by simp [hB₂_ss]
      have hcongr : ∑ j ∈ Finset.univ.erase s, (1 - B₂) j s * (1 - B₂) j s =
          ∑ j ∈ Finset.univ.erase s, B₂ j s ^ 2 :=
        Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj, sq]
      have hsum0 : ∑ j ∈ Finset.univ.erase s, B₂ j s ^ 2 = 0 := by linarith
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (B₂ j s)).mp hsum0
      intro j; by_cases hjs : j = s
      · exact hjs ▸ hB₂_ss
      · exact sq_eq_zero_iff.mp (hall j (Finset.mem_erase.mpr ⟨hjs, Finset.mem_univ j⟩))
    have h1B₂_col : ∀ j : V, (1 - B₂) j s = if j = s then 1 else 0 :=
      fun j ↦ by simp [Matrix.one_apply, hB₂_col j]
    have hrow_s : ∀ k : V, B₁ s k = B₂ s k := fun k ↦ by
      have hsk := congr_fun (congr_fun hgram s) k
      simp only [Matrix.mul_apply, Matrix.transpose_apply] at hsk
      rw [sum_col_unit_mul h1B₁_col k, sum_col_unit_mul h1B₂_col k] at hsk
      simp only [Matrix.sub_apply] at hsk; linarith
    let W := {v : V // v ≠ s}
    have hcardW : Fintype.card W = n := by
      have h1 := Fintype.card_subtype_compl (fun v : V ↦ v = s)
      simp only [Fintype.card_unique] at h1
      change Fintype.card {v : V // ¬ v = s} = n; omega
    let B₁' : Matrix W W ℝ := B₁.submatrix Subtype.val Subtype.val
    let B₂' : Matrix W W ℝ := B₂.submatrix Subtype.val Subtype.val
    have hB₁' : ∀ j k : W, ¬ (D₁.induce {v : V | v ≠ s}).Adj k j → B₁' j k = 0 :=
      fun j k hna ↦ hB₁ j.1 k.1 fun hadj ↦ hna (Digraph.induce_adj.mpr hadj)
    have hB₂' : ∀ j k : W, ¬ (D₂.induce {v : V | v ≠ s}).Adj k j → B₂' j k = 0 :=
      fun j k hna ↦ hB₂ j.1 k.1 fun hadj ↦ hna (Digraph.induce_adj.mpr hadj)
    have hsub_one : ∀ (B : Matrix V V ℝ) (u v : W),
        (1 - B.submatrix Subtype.val Subtype.val) u v = (1 - B) u.1 v.1 := fun B u v ↦ by
      by_cases huv : u = v
      · subst huv; simp
      · simp [huv, Subtype.coe_ne_coe.mpr huv]
    have hgram' : (1 - B₁')ᵀ * (1 - B₁') = (1 - B₂')ᵀ * (1 - B₂') := by
      ext u v; have huv := congr_fun (congr_fun hgram u.1) v.1
      simp only [Matrix.mul_apply, Matrix.transpose_apply] at huv ⊢
      dsimp only [B₁', B₂']; simp_rw [hsub_one]
      have hsplit : ∀ B : Matrix V V ℝ,
          ∑ j : V, (1 - B) j u.1 * (1 - B) j v.1 =
            (1 - B) s u.1 * (1 - B) s v.1 + ∑ j : W, (1 - B) j.1 u.1 * (1 - B) j.1 v.1 := fun B ↦ by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]; congr 1
        have heq : Finset.univ.erase s = Finset.univ.filter (fun j : V ↦ j ≠ s) := by
          ext x; simp [and_comm]
        rw [heq]; exact Finset.sum_subtype _ (fun _ ↦ by simp) fun j ↦ (1 - B) j u.1 * (1 - B) j v.1
      rw [hsplit B₁, hsplit B₂] at huv
      have hs_eq : (1 - B₁) s u.1 * (1 - B₁) s v.1 = (1 - B₂) s u.1 * (1 - B₂) s v.1 := by
        simp [Matrix.sub_apply, hrow_s u.1, hrow_s v.1]
      linarith
    have hB_eq' :=
      eq_of_isAcyclic_of_gram_eq_aux n hcardW (hD₁.induce _) (hD₂.induce _) hB₁' hB₂' hgram'
    ext j k; by_cases hjs : j = s
    · exact hjs ▸ hrow_s k
    · by_cases hks : k = s
      · rw [hks, hB₁_col j, hB₂_col j]
      · exact congr_fun (congr_fun hB_eq' ⟨j, hjs⟩) ⟨k, hks⟩

/-- Sink-elimination Gram identifiability: if `B₁` and `B₂` are supported on finite acyclic
digraphs `D₁` and `D₂` on `V` and `(1 - B₁)ᵀ * (1 - B₁) = (1 - B₂)ᵀ * (1 - B₂)`, then `B₁ = B₂`. -/
theorem eq_of_isAcyclic_of_transpose_one_sub_mul_self_eq {V : Type*} [Fintype V] [DecidableEq V]
    {D₁ D₂ : Digraph V} (hD₁ : D₁.IsAcyclic) (hD₂ : D₂.IsAcyclic)
    {B₁ B₂ : Matrix V V ℝ} (hB₁ : ∀ j k, ¬ D₁.Adj k j → B₁ j k = 0)
    (hB₂ : ∀ j k, ¬ D₂.Adj k j → B₂ j k = 0)
    (hgram : (1 - B₁)ᵀ * (1 - B₁) = (1 - B₂)ᵀ * (1 - B₂)) : B₁ = B₂ :=
  eq_of_isAcyclic_of_gram_eq_aux (Fintype.card V) rfl hD₁ hD₂ hB₁ hB₂ hgram

end SinkIdentifiability

/-! ### 2. Linear Equal-Variance Structural Equation Model (`LinearEqualVarSEM`) -/

section SubtypeSumHelpers

/-- Summing `f k.1 * g k` over `k : ↥S` via indicator extension to `k : ↥T` for `S ⊆ T`. -/
theorem sum_subtype_dite_subset {p : ℕ} {S T : Finset (Fin p)} (hST : S ⊆ T)
    (f : Fin p → ℝ) (g : ↥S → ℝ) :
    ∑ k : ↥T, f k.1 * (if hk : k.1 ∈ S then g ⟨k.1, hk⟩ else 0) = ∑ k : ↥S, f k.1 * g k := by
  have h1 : ∑ k : ↥T, f k.1 * (if hk : k.1 ∈ S then g ⟨k.1, hk⟩ else 0) =
      ∑ x ∈ T, if hx : x ∈ S then f x * g ⟨x, hx⟩ else 0 := by
    rw [← Finset.sum_coe_sort T]
    exact Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k.1 ∈ S <;> simp [hk]
  rw [h1, ← Finset.sum_subset hST]
  · rw [← Finset.sum_coe_sort S]; exact Finset.sum_congr rfl fun k _ ↦ dite_eq_left k.2
  · intro x _ hx; exact dite_eq_right hx

/-- Summing indicator-extended parent weights against `f : Fin p → ℝ` over `Fin p`. -/
theorem sum_univ_dite_mul {p : ℕ} (S : Finset (Fin p)) (g : ↥S → ℝ) (f : Fin p → ℝ) :
    ∑ k : Fin p, (if hk : k ∈ S then g ⟨k, hk⟩ else 0) * f k = ∑ k : ↥S, f k.1 * g k := by
  rw [← sum_subtype_dite_subset (Finset.subset_univ S) f g, ← Finset.sum_coe_sort Finset.univ]
  exact Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k.1 ∈ S <;> simp [hk, mul_comm]

end SubtypeSumHelpers

/-- A recursive linear structural equation model on `p` observed real random variables over `(Ω, P)`
with nonzero direct parent effects and mutually independent centered `L²` errors of common positive
standard deviation `σ` (`arXiv:2509.15197`, Section 2, Equation `\eqref{eq:model}`). -/
structure LinearEqualVarSEM (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) (p : ℕ) where
  /-- Data-generating directed acyclic graph on `Fin p`. -/
  dag : Digraph (Fin p)
  /-- Acyclicity of `dag`. -/
  isAcyclic_dag : dag.IsAcyclic
  /-- Common positive error standard deviation across all `p` nodes. -/
  σ : ℝ
  /-- Strict positivity of `σ`. -/
  σ_pos : 0 < σ
  /-- Direct linear causal effect coefficients indexed by each node's parent finset. -/
  coef : (j : Fin p) → ↥(parentFinset dag j) → ℝ
  /-- Every parent edge in `dag` carries a nonzero direct causal coefficient. -/
  coef_ne_zero : ∀ (j : Fin p) (k : ↥(parentFinset dag j)), coef j k ≠ 0
  /-- Latent additive error random variables on `(Ω, P)`. -/
  err : Fin p → Ω → ℝ
  /-- Observed endogenous random variables on `(Ω, P)`. -/
  obs : Fin p → Ω → ℝ
  /-- Measurability of each latent error variable. -/
  measurable_err : ∀ j, Measurable (err j)
  /-- Square-integrability of each latent error variable under `P`. -/
  memLp_err : ∀ j, MemLp (err j) 2 P
  /-- Mutual independence of the `p` latent error variables under `P`. -/
  indep_err : iIndepFun err P
  /-- Zero-mean condition on each latent error variable under `P`. -/
  mean_err : ∀ j, ∫ ω, err j ω ∂P = 0
  /-- Equal error variance condition `variance (err j) P = σ ^ 2` across all `p` nodes. -/
  var_err : ∀ j, variance (err j) P = σ ^ 2
  /-- Pointwise recursive linear structural equation relating `obs` and `err`. -/
  obs_eq : ∀ (j : Fin p) (ω : Ω),
    obs j ω = (∑ k : ↥(parentFinset dag j), obs k.1 ω * coef j k) + err j ω

namespace LinearEqualVarSEM

section BasicAPI

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}

/-- The data-generating DAG of `M` bundled as an `AcyclicDigraph (Fin p)`. -/
def acyclicDag (M : LinearEqualVarSEM Ω P p) : AcyclicDigraph (Fin p) :=
  ⟨M.dag, M.isAcyclic_dag⟩

/-- Definitional unfolding of `LinearEqualVarSEM.acyclicDag`. -/
lemma acyclicDag_def (M : LinearEqualVarSEM Ω P p) :
    M.acyclicDag = ⟨M.dag, M.isAcyclic_dag⟩ := rfl

/-- Coercing `M.acyclicDag` to `Digraph (Fin p)` recovers `M.dag`. -/
@[simp] theorem coe_acyclicDag (M : LinearEqualVarSEM Ω P p) :
    (M.acyclicDag : Digraph (Fin p)) = M.dag := rfl

/-- The `p × p` structural weight matrix `B*` whose `(j, k)` entry equals `M.coef j k` when
`k ∈ parentFinset M.dag j` and `0` otherwise. -/
noncomputable def weightMatrix (M : LinearEqualVarSEM Ω P p) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun j k ↦ if h : k ∈ parentFinset M.dag j then M.coef j ⟨k, h⟩ else 0

/-- Definitional unfolding of `LinearEqualVarSEM.weightMatrix`. -/
lemma weightMatrix_def (M : LinearEqualVarSEM Ω P p) :
    M.weightMatrix =
      Matrix.of fun j k ↦ if h : k ∈ parentFinset M.dag j then M.coef j ⟨k, h⟩ else 0 := rfl

/-- Entrywise evaluation of `M.weightMatrix`. -/
@[simp, grind =] theorem weightMatrix_apply (M : LinearEqualVarSEM Ω P p) (j k : Fin p) :
    M.weightMatrix j k = if h : k ∈ parentFinset M.dag j then M.coef j ⟨k, h⟩ else 0 := rfl

/-- Evaluation of `M.weightMatrix j k` when `k ∈ parentFinset M.dag j`. -/
theorem weightMatrix_apply_of_mem_parentFinset (M : LinearEqualVarSEM Ω P p) {j k : Fin p}
    (h : k ∈ parentFinset M.dag j) : M.weightMatrix j k = M.coef j ⟨k, h⟩ := dite_eq_left h

/-- Evaluation of `M.weightMatrix j k` along a directed edge `M.dag.Adj k j`. -/
theorem weightMatrix_apply_of_adj (M : LinearEqualVarSEM Ω P p) {j k : Fin p}
    (h : M.dag.Adj k j) : M.weightMatrix j k = M.coef j ⟨k, mem_parentFinset_iff.mpr h⟩ :=
  dite_eq_left (mem_parentFinset_iff.mpr h)

/-- Vanishing of `M.weightMatrix j k` when `¬ M.dag.Adj k j`. -/
theorem weightMatrix_apply_of_not_adj (M : LinearEqualVarSEM Ω P p) {j k : Fin p}
    (h : ¬ M.dag.Adj k j) : M.weightMatrix j k = 0 :=
  dite_eq_right fun hk ↦ h (mem_parentFinset_iff.mp hk)

/-- Every diagonal entry of `M.weightMatrix` vanishes because `M.dag` is loopless. -/
theorem weightMatrix_diag (M : LinearEqualVarSEM Ω P p) (j : Fin p) :
    M.weightMatrix j j = 0 :=
  M.weightMatrix_apply_of_not_adj (M.isAcyclic_dag.isLoopless.not_adj_self j)

/-- Nonzero entries of `M.weightMatrix` correspond exactly to incoming arcs of `M.dag`. -/
@[grind =] theorem weightMatrix_ne_zero_iff (M : LinearEqualVarSEM Ω P p) {j k : Fin p} :
    M.weightMatrix j k ≠ 0 ↔ M.dag.Adj k j := by
  by_cases h : M.dag.Adj k j
  · rw [M.weightMatrix_apply_of_adj h]; exact iff_of_true (M.coef_ne_zero j _) h
  · rw [M.weightMatrix_apply_of_not_adj h]; exact iff_of_false (not_not.mpr rfl) h

/-- The matrix `1 - M.weightMatrix` has determinant `1`. -/
@[simp] theorem det_one_sub_weightMatrix (M : LinearEqualVarSEM Ω P p) :
    (1 - M.weightMatrix).det = 1 :=
  det_one_sub_of_isAcyclic M.isAcyclic_dag fun _ _ ↦ M.weightMatrix_apply_of_not_adj

/-- `(1 - M.weightMatrix).det` is a unit. -/
theorem isUnit_det_one_sub_weightMatrix (M : LinearEqualVarSEM Ω P p) :
    IsUnit (1 - M.weightMatrix).det :=
  isUnit_det_one_sub_of_isAcyclic M.isAcyclic_dag fun _ _ ↦ M.weightMatrix_apply_of_not_adj

/-- `1 - M.weightMatrix` is invertible. -/
theorem isUnit_one_sub_weightMatrix (M : LinearEqualVarSEM Ω P p) : IsUnit (1 - M.weightMatrix) :=
  isUnit_one_sub_of_isAcyclic M.isAcyclic_dag fun _ _ ↦ M.weightMatrix_apply_of_not_adj

/-- The inverse matrix `(1 - M.weightMatrix)⁻¹` has determinant `1`. -/
theorem det_one_sub_weightMatrix_inv (M : LinearEqualVarSEM Ω P p) :
    (1 - M.weightMatrix)⁻¹.det = 1 := by
  rw [Matrix.det_nonsing_inv, M.det_one_sub_weightMatrix, Ring.inverse_one]

/-- Matrix-vector structural relation `(1 - M.weightMatrix) *ᵥ obs = err` at each outcome `ω`. -/
theorem one_sub_weightMatrix_mulVec_obs (M : LinearEqualVarSEM Ω P p) (ω : Ω) :
    (1 - M.weightMatrix) *ᵥ (fun j ↦ M.obs j ω) = fun j ↦ M.err j ω := by
  ext j; rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, M.obs_eq j ω]
  have hsum : (M.weightMatrix *ᵥ (fun k ↦ M.obs k ω)) j =
      ∑ k : ↥(parentFinset M.dag j), M.obs k.1 ω * M.coef j k :=
    sum_univ_dite_mul (parentFinset M.dag j) (M.coef j) (fun k ↦ M.obs k ω)
  linarith

/-- Reduced-form representation `obs(ω) = (1 - M.weightMatrix)⁻¹ *ᵥ err(ω)`. -/
theorem obs_eq_inv_mulVec_err (M : LinearEqualVarSEM Ω P p) (ω : Ω) :
    (fun j ↦ M.obs j ω) = (1 - M.weightMatrix)⁻¹ *ᵥ (fun j ↦ M.err j ω) := by
  rw [← M.one_sub_weightMatrix_mulVec_obs ω, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ M.isUnit_det_one_sub_weightMatrix, Matrix.one_mulVec]

/-- Coordinatewise reduced-form expansion of `M.obs j ω` in terms of `M.err`. -/
theorem obs_apply_eq_sum_inv_mul_err (M : LinearEqualVarSEM Ω P p) (j : Fin p) (ω : Ω) :
    M.obs j ω = ∑ k : Fin p, (1 - M.weightMatrix)⁻¹ j k * M.err k ω := by
  simpa [Matrix.mulVec, dotProduct] using congr_fun (M.obs_eq_inv_mulVec_err ω) j

/-- Every observed variable `M.obs j` is measurable. -/
theorem measurable_obs (M : LinearEqualVarSEM Ω P p) (j : Fin p) : Measurable (M.obs j) := by
  rw [funext (M.obs_apply_eq_sum_inv_mul_err j)]
  exact Finset.measurable_sum Finset.univ fun k _ ↦ (M.measurable_err k).const_mul _

/-- Every observed variable `M.obs j` belongs to `L²(P)`. -/
theorem memLp_obs (M : LinearEqualVarSEM Ω P p) (j : Fin p) : MemLp (M.obs j) 2 P := by
  rw [funext (M.obs_apply_eq_sum_inv_mul_err j)]
  exact memLp_finsetSum Finset.univ fun k _ ↦ (M.memLp_err k).const_mul _

/-- Under a probability measure `P`, every observed variable `M.obs j` is integrable. -/
theorem integrable_obs [IsProbabilityMeasure P] (M : LinearEqualVarSEM Ω P p) (j : Fin p) :
    Integrable (M.obs j) P := (M.memLp_obs j).integrable one_le_two

/-- Under a probability measure `P`, every observed variable `M.obs j` has expectation zero. -/
theorem mean_obs [IsProbabilityMeasure P] (M : LinearEqualVarSEM Ω P p) (j : Fin p) :
    ∫ ω, M.obs j ω ∂P = 0 := by
  simp_rw [M.obs_apply_eq_sum_inv_mul_err j]
  rw [integral_finsetSum Finset.univ fun k _ ↦
    ((M.memLp_err k).integrable one_le_two).const_mul _]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [integral_const_mul, M.mean_err k, mul_zero]

end BasicAPI

section Constructors

/-- Construct a `LinearEqualVarSEM` from latent errors `err` on `(Ω, P)` by solving the linear
structural system via `(1 - B)⁻¹ *ᵥ err`. -/
noncomputable def ofErrors {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    (dag : Digraph (Fin p)) (hdag : dag.IsAcyclic) (σ : ℝ) (hσ : 0 < σ)
    (coef : (j : Fin p) → ↥(parentFinset dag j) → ℝ)
    (hcoef : ∀ (j : Fin p) (k : ↥(parentFinset dag j)), coef j k ≠ 0)
    (err : Fin p → Ω → ℝ) (herr_meas : ∀ j, Measurable (err j))
    (herr_lp : ∀ j, MemLp (err j) 2 P) (herr_indep : iIndepFun err P)
    (herr_mean : ∀ j, ∫ ω, err j ω ∂P = 0) (herr_var : ∀ j, variance (err j) P = σ ^ 2) :
    LinearEqualVarSEM Ω P p :=
  let B : Matrix (Fin p) (Fin p) ℝ :=
    Matrix.of fun j k ↦ if h : k ∈ parentFinset dag j then coef j ⟨k, h⟩ else 0
  { dag := dag, isAcyclic_dag := hdag, σ := σ, σ_pos := hσ, coef := coef, coef_ne_zero := hcoef,
    err := err, obs := fun j ω ↦ ((1 - B)⁻¹ *ᵥ (fun k ↦ err k ω)) j,
    measurable_err := herr_meas, memLp_err := herr_lp, indep_err := herr_indep,
    mean_err := herr_mean, var_err := herr_var,
    obs_eq := fun j ω ↦ by
      have hsupp : ∀ a b, ¬ dag.Adj b a → B a b = 0 :=
        fun a b hna ↦ dite_eq_right fun hb ↦ hna (mem_parentFinset_iff.mp hb)
      have hunit : IsUnit (1 - B).det := isUnit_det_one_sub_of_isAcyclic hdag hsupp
      have hvec : ((1 - B) *ᵥ ((1 - B)⁻¹ *ᵥ (fun k ↦ err k ω))) j = err j ω := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at hvec
      have hsum := sum_univ_dite_mul (parentFinset dag j) (coef j)
        (fun k ↦ ((1 - B)⁻¹ *ᵥ (fun m ↦ err m ω)) k)
      change (B *ᵥ ((1 - B)⁻¹ *ᵥ (fun k ↦ err k ω))) j = _ at hsum
      linarith }

@[simp] theorem ofErrors_dag {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    (dag : Digraph (Fin p)) (hdag : dag.IsAcyclic) (σ : ℝ) (hσ : 0 < σ)
    (coef : (j : Fin p) → ↥(parentFinset dag j) → ℝ) (hcoef : ∀ j k, coef j k ≠ 0)
    (err : Fin p → Ω → ℝ) (herr_meas : ∀ j, Measurable (err j))
    (herr_lp : ∀ j, MemLp (err j) 2 P) (herr_indep : iIndepFun err P)
    (herr_mean : ∀ j, ∫ ω, err j ω ∂P = 0) (herr_var : ∀ j, variance (err j) P = σ ^ 2) :
    (ofErrors dag hdag σ hσ coef hcoef err herr_meas herr_lp herr_indep herr_mean herr_var).dag =
      dag := by rfl

@[simp] theorem ofErrors_σ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    (dag : Digraph (Fin p)) (hdag : dag.IsAcyclic) (σ : ℝ) (hσ : 0 < σ)
    (coef : (j : Fin p) → ↥(parentFinset dag j) → ℝ) (hcoef : ∀ j k, coef j k ≠ 0)
    (err : Fin p → Ω → ℝ) (herr_meas : ∀ j, Measurable (err j))
    (herr_lp : ∀ j, MemLp (err j) 2 P) (herr_indep : iIndepFun err P)
    (herr_mean : ∀ j, ∫ ω, err j ω ∂P = 0) (herr_var : ∀ j, variance (err j) P = σ ^ 2) :
    (ofErrors dag hdag σ hσ coef hcoef err herr_meas herr_lp herr_indep herr_mean herr_var).σ =
      σ := by rfl

/-- Construct a `LinearEqualVarSEM` on the product error space `(Fin p → ℝ, Measure.pi P_err)`
from marginal centered equal-variance probability measures `P_err j` on `ℝ`. -/
noncomputable def ofProductMeasure {p : ℕ}
    (dag : Digraph (Fin p)) (hdag : dag.IsAcyclic) (σ : ℝ) (hσ : 0 < σ)
    (coef : (j : Fin p) → ↥(parentFinset dag j) → ℝ)
    (hcoef : ∀ (j : Fin p) (k : ↥(parentFinset dag j)), coef j k ≠ 0)
    (P_err : Fin p → Measure ℝ) [∀ j, IsProbabilityMeasure (P_err j)]
    (hlp : ∀ j, MemLp id 2 (P_err j)) (hmean : ∀ j, ∫ x, x ∂(P_err j) = 0)
    (hvar : ∀ j, variance id (P_err j) = σ ^ 2) :
    LinearEqualVarSEM (Fin p → ℝ) (Measure.pi P_err) p :=
  ofErrors dag hdag σ hσ coef hcoef (fun j ω ↦ ω j) (fun j ↦ measurable_pi_apply j)
    (fun j ↦ (hlp j).comp_measurePreserving (measurePreserving_eval P_err j))
    (iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id)
    (fun j ↦ by
      have hmp := measurePreserving_eval P_err j
      rw [← hmean j, ← hmp.map_eq, integral_map (measurable_pi_apply j).aemeasurable]
      rw [hmp.map_eq]; exact aestronglyMeasurable_id)
    (fun j ↦ by
      have hmp := measurePreserving_eval P_err j
      rw [← hvar j, ← hmp.map_eq,
        variance_map aemeasurable_id (measurable_pi_apply j).aemeasurable]; rfl)

@[simp] theorem ofProductMeasure_dag {p : ℕ}
    (dag : Digraph (Fin p)) (hdag : dag.IsAcyclic) (σ : ℝ) (hσ : 0 < σ)
    (coef : (j : Fin p) → ↥(parentFinset dag j) → ℝ) (hcoef : ∀ j k, coef j k ≠ 0)
    (P_err : Fin p → Measure ℝ) [∀ j, IsProbabilityMeasure (P_err j)]
    (hlp : ∀ j, MemLp id 2 (P_err j)) (hmean : ∀ j, ∫ x, x ∂(P_err j) = 0)
    (hvar : ∀ j, variance id (P_err j) = σ ^ 2) :
    (ofProductMeasure dag hdag σ hσ coef hcoef P_err hlp hmean hvar).dag = dag := by rfl

@[simp] theorem ofProductMeasure_σ {p : ℕ}
    (dag : Digraph (Fin p)) (hdag : dag.IsAcyclic) (σ : ℝ) (hσ : 0 < σ)
    (coef : (j : Fin p) → ↥(parentFinset dag j) → ℝ) (hcoef : ∀ j k, coef j k ≠ 0)
    (P_err : Fin p → Measure ℝ) [∀ j, IsProbabilityMeasure (P_err j)]
    (hlp : ∀ j, MemLp id 2 (P_err j)) (hmean : ∀ j, ∫ x, x ∂(P_err j) = 0)
    (hvar : ∀ j, variance id (P_err j) = σ ^ 2) :
    (ofProductMeasure dag hdag σ hσ coef hcoef P_err hlp hmean hvar).σ = σ := by rfl

end Constructors

section SupergraphParentIndependence

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}

/-- In any acyclic supergraph `γ ≥ M.dag`, no `γ`-parent of `j` is reachable from `j` in `M.dag`. -/
theorem not_reflTransGen_dag_of_mem_parentFinset_of_le (M : LinearEqualVarSEM Ω P p)
    {γ : Digraph (Fin p)} (hγ : γ.IsAcyclic) (hle : M.dag ≤ γ) {j k : Fin p}
    (hk : k ∈ parentFinset γ j) : ¬ ReflTransGen M.dag.Adj j k := fun hreach ↦
  hγ.not_transGen_self j
    (TransGen.tail' (ReflTransGen.mono (fun _ _ h ↦ hle h) j k hreach)
      (mem_parentFinset_iff.mp hk))

/-- For any acyclic supergraph `γ ≥ M.dag` and `k ∈ parentFinset γ j`,
`(1 - M.weightMatrix)⁻¹ k j = 0`. -/
theorem one_sub_weightMatrix_inv_apply_eq_zero_of_mem_parentFinset_of_le
    (M : LinearEqualVarSEM Ω P p) {γ : Digraph (Fin p)} (hγ : γ.IsAcyclic) (hle : M.dag ≤ γ)
    {j k : Fin p} (hk : k ∈ parentFinset γ j) : (1 - M.weightMatrix)⁻¹ k j = 0 :=
  one_sub_inv_apply_eq_zero_of_not_reflTransGen M.isAcyclic_dag
    (fun _ _ ↦ M.weightMatrix_apply_of_not_adj)
    (M.not_reflTransGen_dag_of_mem_parentFinset_of_le hγ hle hk)

/-- For any acyclic supergraph `γ ≥ M.dag`, the parent vector
`ω ↦ (fun k : ↥(parentFinset γ j) ↦ M.obs k.1 ω)` is independent of `M.err j`. -/
theorem indepFun_obs_parent_err (M : LinearEqualVarSEM Ω P p) {γ : Digraph (Fin p)}
    (hγ : γ.IsAcyclic) (hle : M.dag ≤ γ) (j : Fin p) :
    IndepFun (fun ω (k : ↥(parentFinset γ j)) ↦ M.obs k.1 ω) (M.err j) P := by
  let S : Set (Fin p) := {m : Fin p | m ≠ j}
  let T : Set (Fin p) := {j}
  have hdisj : Disjoint S T := Set.disjoint_singleton_right.mpr fun h ↦ h rfl
  have hind := M.indep_err.indepFun_set S T hdisj M.measurable_err
  let φ : (S → ℝ) → (↥(parentFinset γ j) → ℝ) :=
    fun u k ↦ ∑ m : S, (1 - M.weightMatrix)⁻¹ k.1 m.1 * u m
  have hφ : Measurable φ := Measurable.of_eval fun _ ↦
    Finset.measurable_sum Finset.univ fun m _ ↦ (measurable_pi_apply m).const_mul _
  have hcomp := hind.comp hφ (measurable_pi_apply (⟨j, rfl⟩ : T))
  have hlhs : (φ ∘ fun a (i : S) ↦ M.err i.1 a) =
      fun ω (k : ↥(parentFinset γ j)) ↦ M.obs k.1 ω := by
    ext ω k; simp only [Function.comp_apply, φ, M.obs_apply_eq_sum_inv_mul_err k.1 ω]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      M.one_sub_weightMatrix_inv_apply_eq_zero_of_mem_parentFinset_of_le hγ hle k.2,
      zero_mul, zero_add]
    have heq : Finset.univ.erase j = Finset.univ.filter (fun m : Fin p ↦ m ≠ j) := by
      ext m; simp [and_comm]
    rw [heq]
    exact (Finset.sum_subtype _ (fun _ ↦ by simp [S])
      fun m ↦ (1 - M.weightMatrix)⁻¹ k.1 m * M.err m ω).symm
  exact hlhs ▸ hcomp

/-- In an acyclic supergraph `γ ≥ M.dag`, any linear combination of `j`'s `γ`-parents is
independent of `M.err j`. -/
theorem indepFun_sum_obs_parent_err (M : LinearEqualVarSEM Ω P p) {γ : Digraph (Fin p)}
    (hγ : γ.IsAcyclic) (hle : M.dag ≤ γ) (j : Fin p) (β : ↥(parentFinset γ j) → ℝ) :
    IndepFun (fun ω ↦ ∑ k : ↥(parentFinset γ j), M.obs k.1 ω * β k) (M.err j) P :=
  (M.indepFun_obs_parent_err hγ hle j).comp
    (Finset.measurable_sum Finset.univ fun k _ ↦ (measurable_pi_apply k).mul_const _) measurable_id

end SupergraphParentIndependence

end LinearEqualVarSEM

end Papers.arxiv_2509_15197
