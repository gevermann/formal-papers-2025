module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cooper, Zhibin Du, "Determinants of
   Steiner Distance Hypermatrices", arXiv:2505.10501 (v1), https://arxiv.org/abs/2505.10501.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_10501.Defs

import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum

/-!
# Near-Diagonalization of Steiner Distance Hypermatrices (`arXiv:2505.10501v1`)

This module formalizes the near-diagonalization and hyperdeterminant tree-independence theory of
Cooper & Du (`arXiv:2505.10501v1`) inside `namespace Papers.arxiv_2505_10501`:

1. **Zeta/Möbius action and `P'_T` on `ℋ_V`**: `(Z *ᵥ c) r = c ⬝ᵥ J`, `(Z *ᵥ c) w = c ⬝ᵥ a_e`
   (`w ≠ r`), non-root column comparison of `Z⁻¹` with `augIncidenceMatrix`, both sign conventions
   `augCutCoordMatrix hT r *ᵥ c = Z *ᵥ c` and `rootedCompCutCoordMatrix hT r *ᵥ c = -(Z *ᵥ c)` on
   `zeroSumSubmodule V`, and the `Z`-basis diagonalization on `zeroSumSubmodule V`.
2. **Symmetry and homogeneous forms of `U` and `𝕀_{n-1}^k ⊕ [0]`**: symmetry and binomial /
   closed-form `eval` formulas for `nearDiagOffHypermatrix`, `nearDiagIdentityHypermatrix`, and
   `nearDiagModelHypermatrix`.
3. **Near-diagonalization over all of `V → ℝ`**: multilinear-form and entrywise mode-`k` congruence
   identities for even `k ≥ 2`, odd `k ≥ 1`, and unified parity.
4. **Hyperdeterminant formula and tree-independence**: hyperdeterminant formula on `Fin n`,
   even/odd specializations, universe-polymorphic tree-independence for all `n`-vertex trees and
   `k ≥ 2`, and concrete entry verification for `n = 5`, `k = 4`.

## Main declarations

- `treeZetaMatrix_mulVec_root_eq_dotProduct`,
  `treeZetaMatrix_mulVec_ne_root_eq_cutIndicator`,
  `treeMobiusMatrix_col_ne_root_eq_augIncidenceMatrix`,
  `augCutCoordMatrix_mulVec_eq_treeZetaMatrix`,
  `rootedCompCutCoordMatrix_mulVec_eq_neg_treeZetaMatrix`,
  `neg_treeMobiusMatrix_mulVec_rootedCompCutCoordMatrix_of_mem_zeroSumSubmodule`,
  `toMultilinearMap_steinerHypermatrix_zeroSumSubmodule`.
- `Papers.arxiv_2505_10501.isSymmetric_nearDiagOffHypermatrix`,
  `Papers.arxiv_2505_10501.isSymmetric_nearDiagIdentityHypermatrix`,
  `Papers.arxiv_2505_10501.isSymmetric_nearDiagModelHypermatrix`,
  `Papers.arxiv_2505_10501.eval_nearDiagIdentityHypermatrix`,
  `Papers.arxiv_2505_10501.eval_nearDiagOffHypermatrix_eq_sum_choose`,
  `Papers.arxiv_2505_10501.eval_nearDiagOffHypermatrix`,
  `Papers.arxiv_2505_10501.eval_nearDiagOffHypermatrix_eq_neg_sum`,
  `Papers.arxiv_2505_10501.eval_nearDiagModelHypermatrix`.
- `Papers.arxiv_2505_10501.toMultilinearMap_steinerHypermatrix_nearDiagModel`,
  `Papers.arxiv_2505_10501.steinerHypermatrix_eq_congruenceTransform_nearDiagModel`,
  `Papers.arxiv_2505_10501.toMultilinearMap_steinerHypermatrix_even`,
  `Papers.arxiv_2505_10501.steinerHypermatrix_eq_congruenceTransform_even`,
  `Papers.arxiv_2505_10501.toMultilinearMap_steinerHypermatrix_odd`,
  `Papers.arxiv_2505_10501.steinerHypermatrix_eq_congruenceTransform_odd`.
- `Papers.arxiv_2505_10501.steinerHyperdet_eq_hyperdet_nearDiagModel`,
  `Papers.arxiv_2505_10501.steinerHyperdet_eq_hyperdet_even`,
  `Papers.arxiv_2505_10501.steinerHyperdet_eq_hyperdet_odd`,
  `Papers.arxiv_2505_10501.steinerHyperdet_eq_of_card_eq`,
  `Papers.arxiv_2505_10501.figure_one_nearDiagModel_fin_five_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2505.10501v1`):
- Lines 205–208:
  `treeMobiusMatrix_col_ne_root_eq_augIncidenceMatrix`,
  `rootedCompCutCoordMatrix_mulVec_eq_neg_treeZetaMatrix`,
  `toMultilinearMap_steinerHypermatrix_zeroSumSubmodule`.
- Lines 211–258:
  `eval_nearDiagOffHypermatrix`, `toMultilinearMap_steinerHypermatrix_even`,
  `steinerHypermatrix_eq_congruenceTransform_even`, `toMultilinearMap_steinerHypermatrix_odd`,
  `steinerHypermatrix_eq_congruenceTransform_odd`.
- Lines 260–280:
  `steinerHyperdet_eq_hyperdet_even`, `steinerHyperdet_eq_hyperdet_nearDiagModel`,
  `steinerHyperdet_eq_of_card_eq`, `figure_one_nearDiagModel_fin_five_witness`.

## Formalization Notes

1. Lines 211–213 and 217 of `arXiv:2505.10501v1` write `c_1, …, c_n` for the `k` vector arguments
   of the order-`k` multilinear form; formalized with `c : Fin k → V → ℝ`.
2. Line 269 of `arXiv:2505.10501v1` writes `det(Z)^{(k-1)^n}` when quoting Hu–Huang–Ling–Qi (2013,
   Prop. 4.4), whose congruence scaling exponent is `k(k-1)^{n-1}`
   (`Hypermatrix.hyperdet_congruenceTransform`); because `det(Z) = 1`, both powers evaluate to `1`
   and the conclusion `det(M) = det(U - 2(𝕀_{n-1}^k ⊕ [0]))` is unaffected.
-/

public section

namespace Papers.arxiv_2505_10501

open SimpleGraph
open scoped Matrix

/-! ### 1. Zeta/Möbius Relationship with `P'_T` on `ℋ_V` -/

/-- At the root `r`, `(Z *ᵥ c) r` equals the inner product `c ⬝ᵥ J` with the all-ones vector. -/
theorem treeZetaMatrix_mulVec_root_eq_dotProduct {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) (c : V → ℝ) :
    (hT.treeZetaMatrix r ℝ *ᵥ c) r = c ⬝ᵥ allOnesVec V :=
  (hT.treeZetaMatrix_mulVec_root r c).trans (dotProduct_allOnesVec c).symm

/-- At any non-root vertex `w ≠ r`, `(Z *ᵥ c) w` equals `c ⬝ᵥ a_e` for parent edge `e` of `w`. -/
theorem treeZetaMatrix_mulVec_ne_root_eq_cutIndicator {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree) {r w : V} (hw : w ≠ r) (c : V → ℝ) :
    (hT.treeZetaMatrix r ℝ *ᵥ c) w =
      c ⬝ᵥ cutIndicator hT r (hT.treeParentEdgeEquiv r ⟨w, hw⟩) := by
  rw [hT.treeZetaMatrix_mulVec_eq_sum_edgeSide hw, dotProduct_cutIndicator,
    cutSet_treeParentEdgeEquiv]

/-- Every non-root column `u ≠ r` of the rooted tree Möbius matrix `Z⁻¹` agrees with the
corresponding column of `augIncidenceMatrix hT r`. -/
theorem treeMobiusMatrix_col_ne_root_eq_augIncidenceMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {r u : V} (hu : u ≠ r) (v : V) :
    hT.treeMobiusMatrix r ℝ v u = augIncidenceMatrix hT r v u := by
  have hneg := hT.neg_treeMobiusMatrix_col_ne_root hu ℝ v; rw [Matrix.neg_apply] at hneg
  rw [neg_eq_iff_eq_neg.mp hneg, augIncidenceMatrix_apply_ne_root hT hu v]
  have hpu : hT.treeParent r u ≠ u := (hT.isChild_treeParent hu).ne
  by_cases hvu : v = u <;> by_cases hvp : v = hT.treeParent r u <;> simp [hvu, hvp, hpu, hpu.symm]

private lemma dotProduct_centeredCutVec_of_zeroSum {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree) (r : V) (e : T.edgeFinset)
    {c : V → ℝ} (hc : c ∈ zeroSumSubmodule V) :
    c ⬝ᵥ centeredCutVec hT r e = c ⬝ᵥ cutIndicator hT r e := by
  have hsum := (dotProduct_allOnesVec c).trans ((mem_zeroSumSubmodule_iff c).mp hc)
  rw [centeredCutVec_def, dotProduct_sub, dotProduct_smul, hsum, smul_zero, sub_zero]

/-- On `zeroSumSubmodule V`, the augmented coordinate matrix `augCutCoordMatrix hT r` (with `A(e)`
chosen as the descendant component not containing `r`) agrees with `hT.treeZetaMatrix r ℝ`. -/
theorem augCutCoordMatrix_mulVec_eq_treeZetaMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree) (r : V) {c : V → ℝ}
    (hc : c ∈ zeroSumSubmodule V) :
    augCutCoordMatrix hT r *ᵥ c = hT.treeZetaMatrix r ℝ *ᵥ c := by
  ext u
  by_cases hu : u = r
  · subst u; rw [Matrix.mulVec, dotProduct]
    simp only [augCutCoordMatrix_apply_root, one_mul]
    exact (hT.treeZetaMatrix_mulVec_root r c).symm
  · rw [Matrix.mulVec, dotProduct]; simp_rw [augCutCoordMatrix_apply_ne_root hT hu]
    change centeredCutVec hT r (hT.treeParentEdgeEquiv r ⟨u, hu⟩) ⬝ᵥ c = _
    rw [dotProduct_comm, dotProduct_centeredCutVec_of_zeroSum hT r _ hc,
      ← treeZetaMatrix_mulVec_ne_root_eq_cutIndicator hT hu c]

/-- On `zeroSumSubmodule V`, the root-containing component coordinate matrix
`rootedCompCutCoordMatrix hT r` satisfies `rootedCompCutCoordMatrix hT r *ᵥ c = -(Z *ᵥ c)`. -/
theorem rootedCompCutCoordMatrix_mulVec_eq_neg_treeZetaMatrix {V : Type*} [Fintype V]
    [DecidableEq V] {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree) (r : V) {c : V → ℝ}
    (hc : c ∈ zeroSumSubmodule V) :
    rootedCompCutCoordMatrix hT r *ᵥ c = -(hT.treeZetaMatrix r ℝ *ᵥ c) := by
  have hsum : ∑ v : V, c v = 0 := (mem_zeroSumSubmodule_iff c).mp hc
  ext u; rw [Pi.neg_apply]
  by_cases hu : u = r
  · subst u; rw [Matrix.mulVec, dotProduct]
    simp only [rootedCompCutCoordMatrix_apply_root, one_mul]
    rw [hT.treeZetaMatrix_mulVec_root r c, hsum, neg_zero]
  · rw [Matrix.mulVec, dotProduct]
    simp_rw [rootedCompCutCoordMatrix_apply_ne_root hT hu, neg_mul]; rw [Finset.sum_neg_distrib]
    change -(centeredCutVec hT r (hT.treeParentEdgeEquiv r ⟨u, hu⟩) ⬝ᵥ c) = _
    rw [dotProduct_comm, dotProduct_centeredCutVec_of_zeroSum hT r _ hc,
      treeZetaMatrix_mulVec_ne_root_eq_cutIndicator hT hu c]

/-- On `zeroSumSubmodule V`, `-Z⁻¹` is a left inverse to `rootedCompCutCoordMatrix hT r`. -/
theorem neg_treeMobiusMatrix_mulVec_rootedCompCutCoordMatrix_of_mem_zeroSumSubmodule
    {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [Fintype T.edgeSet]
    (hT : T.IsTree) (r : V) {c : V → ℝ} (hc : c ∈ zeroSumSubmodule V) :
    (-hT.treeMobiusMatrix r ℝ) *ᵥ (rootedCompCutCoordMatrix hT r *ᵥ c) = c := by
  rw [rootedCompCutCoordMatrix_mulVec_eq_neg_treeZetaMatrix hT r hc, Matrix.mulVec_neg,
    Matrix.neg_mulVec, neg_neg, Matrix.mulVec_mulVec, hT.treeMobiusMatrix_mul_treeZetaMatrix r ℝ,
    Matrix.one_mulVec]

/-! ### 2. Symmetry and Homogeneous-Form Evaluation of `U` and `𝕀_{n-1}^k ⊕ [0]` -/

/-- The off-diagonal near-diagonal model hypermatrix `U = nearDiagOffHypermatrix k r` is
mode-symmetric. -/
theorem isSymmetric_nearDiagOffHypermatrix {V : Type*} [DecidableEq V] (k : ℕ) (r : V) :
    (nearDiagOffHypermatrix k r : Hypermatrix k V ℝ).IsSymmetric := by
  rw [Hypermatrix.isSymmetric_iff]
  intro σ m
  rw [nearDiagOffHypermatrix_apply, nearDiagOffHypermatrix_apply]
  let S₂ := Finset.univ.filter fun j : Fin k ↦ m j ≠ r
  let S₁ := Finset.univ.filter fun j : Fin k ↦ (m ∘ σ) j ≠ r
  have hmap : S₁ = S₂.map σ.symm.toEmbedding := by
    ext j
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply, Function.comp_apply]
    exact ⟨fun hj ↦ ⟨σ j, hj, σ.symm_apply_apply j⟩,
      fun ⟨i, hi, hij⟩ ↦ by rwa [← hij, σ.apply_symm_apply]⟩
  have hcard : S₁.card = S₂.card := by rw [hmap, Finset.card_map]
  have hne : S₁.Nonempty ↔ S₂.Nonempty := by rw [hmap, Finset.map_nonempty]
  have hconst : (∀ j₁ ∈ S₁, ∀ j₂ ∈ S₁, (m ∘ σ) j₁ = (m ∘ σ) j₂) ↔
      ∀ i₁ ∈ S₂, ∀ i₂ ∈ S₂, m i₁ = m i₂ := by
    rw [hmap]; simp only [Finset.mem_map, Equiv.toEmbedding_apply, Function.comp_apply]
    constructor
    · intro h i₁ hi₁ i₂ hi₂
      simpa only [σ.apply_symm_apply] using
        h (σ.symm i₁) ⟨i₁, hi₁, rfl⟩ (σ.symm i₂) ⟨i₂, hi₂, rfl⟩
    · rintro h _ ⟨i₁, hi₁, rfl⟩ _ ⟨i₂, hi₂, rfl⟩
      simpa only [σ.apply_symm_apply] using h i₁ hi₁ i₂ hi₂
  change (if S₁.Nonempty ∧ S₁.card < k ∧ ∀ j₁ ∈ S₁, ∀ j₂ ∈ S₁, (m ∘ σ) j₁ = (m ∘ σ) j₂
      then (-1 : ℝ) ^ (S₁.card - 1) else 0) =
    if S₂.Nonempty ∧ S₂.card < k ∧ ∀ i₁ ∈ S₂, ∀ i₂ ∈ S₂, m i₁ = m i₂
      then (-1 : ℝ) ^ (S₂.card - 1) else 0
  rw [hcard]
  exact ite_congr (propext (and_congr hne (and_congr Iff.rfl hconst))) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- The padded identity hypermatrix `𝕀_{n-1}^k ⊕ [0] = nearDiagIdentityHypermatrix k r` is
mode-symmetric. -/
theorem isSymmetric_nearDiagIdentityHypermatrix {V : Type*} [DecidableEq V] (k : ℕ) (r : V) :
    (nearDiagIdentityHypermatrix k r : Hypermatrix k V ℝ).IsSymmetric := by
  rw [nearDiagIdentityHypermatrix_def]; exact Hypermatrix.isSymmetric_diagonalTensor k _

/-- The unified parity model hypermatrix `nearDiagModelHypermatrix k r` is mode-symmetric. -/
theorem isSymmetric_nearDiagModelHypermatrix {V : Type*} [DecidableEq V] (k : ℕ) (r : V) :
    (nearDiagModelHypermatrix k r : Hypermatrix k V ℝ).IsSymmetric := by
  rw [nearDiagModelHypermatrix_def]; split_ifs
  · exact (isSymmetric_nearDiagOffHypermatrix k r).sub
      ((isSymmetric_nearDiagIdentityHypermatrix k r).smul (2 : ℝ))
  · exact isSymmetric_nearDiagOffHypermatrix k r

/-- Homogeneous form of `nearDiagIdentityHypermatrix k r` (`1 ≤ k`): sums `y w ^ k` over all
non-root vertices `w ≠ r`. -/
theorem eval_nearDiagIdentityHypermatrix {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : 1 ≤ k) (r : V) (y : V → ℝ) :
    (nearDiagIdentityHypermatrix k r).eval y = ∑ w ∈ Finset.univ.erase r, y w ^ k := by
  rw [nearDiagIdentityHypermatrix_def, Hypermatrix.eval_diagonalTensor hk,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
  simp only [↓reduceIte, zero_mul, zero_add]
  exact Finset.sum_congr rfl fun w hw ↦ by rw [ite_eq_right (Finset.mem_erase.mp hw).1, one_mul]

private def twoValTuple {V : Type*} {k : ℕ} (r w : V) (S : Finset (Fin k)) : Fin k → V :=
  fun j ↦ if j ∈ S then w else r

private lemma filter_ne_twoValTuple {V : Type*} [DecidableEq V] {k : ℕ} {r w : V} (hw : w ≠ r)
    (S : Finset (Fin k)) :
    (Finset.univ.filter fun j : Fin k ↦ twoValTuple r w S j ≠ r) = S := by
  ext j; simp only [twoValTuple]; by_cases hj : j ∈ S <;> simp [hj, hw]

private lemma prod_twoValTuple {V : Type*} {k : ℕ} (r w : V) (S : Finset (Fin k)) (y : V → ℝ) :
    (∏ j : Fin k, y (twoValTuple r w S j)) = y w ^ S.card * y r ^ (k - S.card) := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin k ↦ j ∈ S)]
  congr 1
  · have hS : (Finset.univ.filter fun j : Fin k ↦ j ∈ S) = S := by ext j; simp
    rw [hS, Finset.prod_congr rfl (g := fun _ ↦ y w) fun j hj ↦ by simp [twoValTuple, hj],
      Finset.prod_const]
  · have hSc : (Finset.univ.filter fun j : Fin k ↦ j ∉ S) = Sᶜ := by ext j; simp
    rw [hSc, Finset.prod_congr rfl (g := fun _ ↦ y r) fun j hj ↦ by
        simp [twoValTuple, Finset.mem_compl.mp hj],
      Finset.prod_const, Finset.card_compl, Fintype.card_fin]

/-- Binomial-sum expansion of `(nearDiagOffHypermatrix k r).eval y`. -/
theorem eval_nearDiagOffHypermatrix_eq_sum_choose {V : Type*} [Fintype V] [DecidableEq V]
    (k : ℕ) (r : V) (y : V → ℝ) :
    (nearDiagOffHypermatrix k r).eval y =
      ∑ w ∈ Finset.univ.erase r,
        ∑ t ∈ Finset.Ico 1 k, (k.choose t : ℝ) * (-1 : ℝ) ^ (t - 1) * y w ^ t * y r ^ (k - t) := by
  rw [Hypermatrix.eval_def]
  let P : (Fin k → V) → Prop := fun m ↦
    let S := Finset.univ.filter fun j : Fin k ↦ m j ≠ r
    S.Nonempty ∧ S.card < k ∧ ∀ j₁ ∈ S, ∀ j₂ ∈ S, m j₁ = m j₂
  let G : Finset (Finset (Fin k)) := Finset.univ.filter fun S ↦ S.Nonempty ∧ S.card < k
  have hfilter : (∑ m : Fin k → V, nearDiagOffHypermatrix k r m * ∏ j : Fin k, y (m j)) =
      ∑ m ∈ Finset.univ.filter P, nearDiagOffHypermatrix k r m * ∏ j : Fin k, y (m j) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
    have hzero : (∑ m ∈ Finset.univ.filter (fun m ↦ ¬ P m),
        nearDiagOffHypermatrix k r m * ∏ j : Fin k, y (m j)) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        rw [nearDiagOffHypermatrix_apply, ite_eq_right (Finset.mem_filter.mp hm).2, zero_mul]
    rw [hzero, add_zero]
  have hbij : (∑ m ∈ Finset.univ.filter P, nearDiagOffHypermatrix k r m * ∏ j : Fin k, y (m j)) =
      ∑ p ∈ (Finset.univ.erase r) ×ˢ G,
        (-1 : ℝ) ^ (p.2.card - 1) * (y p.1 ^ p.2.card * y r ^ (k - p.2.card)) := by
    refine (Finset.sum_bij (fun p _ ↦ twoValTuple r p.1 p.2) ?_ ?_ ?_ ?_).symm
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      rcases (Finset.mem_filter.mp hp2).2 with ⟨hSne, hSlt⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩; dsimp only [P]
      rw [filter_ne_twoValTuple (Finset.mem_erase.mp hp1).1 p.2]
      exact ⟨hSne, hSlt, fun j₁ hj₁ j₂ hj₂ ↦ by simp [twoValTuple, hj₁, hj₂]⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_product.mp hp₁ with ⟨hp1₁, hp2₁⟩
      rcases Finset.mem_product.mp hp₂ with ⟨hp1₂, _⟩
      have hS : p₁.2 = p₂.2 := by
        rw [← filter_ne_twoValTuple (Finset.mem_erase.mp hp1₁).1 p₁.2,
          ← filter_ne_twoValTuple (Finset.mem_erase.mp hp1₂).1 p₂.2, heq]
      obtain ⟨j₀, hj₀⟩ := (Finset.mem_filter.mp hp2₁).2.1
      have hj₀' : j₀ ∈ p₂.2 := hS ▸ hj₀
      have hval := congrFun heq j₀; simp only [twoValTuple, hj₀, hj₀', ↓reduceIte] at hval
      exact Prod.ext hval hS
    · intro m hm
      let S := Finset.univ.filter fun j : Fin k ↦ m j ≠ r
      have ⟨hSne, hSlt, hSconst⟩ : S.Nonempty ∧ S.card < k ∧ ∀ j₁ ∈ S, ∀ j₂ ∈ S, m j₁ = m j₂ :=
        (Finset.mem_filter.mp hm).2
      have ⟨j₀, hj₀⟩ := hSne
      have hw : m j₀ ∈ Finset.univ.erase r :=
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hj₀).2, Finset.mem_univ _⟩
      refine ⟨(m j₀, S), Finset.mem_product.mpr
        ⟨hw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSne, hSlt⟩⟩, funext fun j ↦ ?_⟩
      by_cases hj : j ∈ S
      · simp only [twoValTuple, hj, ↓reduceIte]; exact (hSconst j hj j₀ hj₀).symm
      · simp only [twoValTuple, hj, ↓reduceIte]
        have hnot : ¬ m j ≠ r := fun hne ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        push Not at hnot; exact hnot.symm
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      rcases (Finset.mem_filter.mp hp2).2 with ⟨hSne, hSlt⟩
      rw [nearDiagOffHypermatrix_apply, filter_ne_twoValTuple (Finset.mem_erase.mp hp1).1 p.2,
        prod_twoValTuple, ite_eq_left ⟨hSne, hSlt, fun j₁ hj₁ j₂ hj₂ ↦ by
          simp [twoValTuple, hj₁, hj₂]⟩]
  rw [hfilter, hbij, Finset.sum_product]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hG_eq : G = (Finset.Ico 1 k).biUnion (fun t ↦ Finset.powersetCard t Finset.univ) := by
    ext S; simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_Ico, Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun ⟨hne, hlt⟩ ↦ ⟨S.card, ⟨Finset.card_pos.mpr hne, hlt⟩, rfl⟩,
      fun ⟨_, ⟨ht1, htk⟩, hcard⟩ ↦ ⟨Finset.card_pos.mp (by omega), by omega⟩⟩
  have hdisj : ((Finset.Ico 1 k : Set ℕ)).PairwiseDisjoint
      (fun t ↦ Finset.powersetCard t (Finset.univ : Finset (Fin k))) := by
    intro t₁ _ t₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    exact fun _ hS₁ hS₂ ↦
      hne ((Finset.mem_powersetCard.mp hS₁).2.symm.trans (Finset.mem_powersetCard.mp hS₂).2)
  rw [hG_eq, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hcongr : (∑ S ∈ Finset.powersetCard t (Finset.univ : Finset (Fin k)),
        (-1 : ℝ) ^ (S.card - 1) * (y w ^ S.card * y r ^ (k - S.card))) =
      ∑ _S ∈ Finset.powersetCard t (Finset.univ : Finset (Fin k)),
        (-1 : ℝ) ^ (t - 1) * (y w ^ t * y r ^ (k - t)) :=
    Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]
  rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]; ring

/-- Closed-form homogeneous evaluation of `U = nearDiagOffHypermatrix k r` for `1 ≤ k`. -/
theorem eval_nearDiagOffHypermatrix {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : 1 ≤ k) (r : V) (y : V → ℝ) :
    (nearDiagOffHypermatrix k r).eval y =
      ∑ w ∈ Finset.univ.erase r, (-(y r - y w) ^ k + y r ^ k + (-y w) ^ k) := by
  rw [eval_nearDiagOffHypermatrix_eq_sum_choose]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hterm : ∀ t ∈ Finset.Ico 1 k,
      (k.choose t : ℝ) * (-1 : ℝ) ^ (t - 1) * y w ^ t * y r ^ (k - t) =
        -((-y w) ^ t * y r ^ (k - t) * (k.choose t : ℝ)) := by
    intro t ht
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Ico.mp ht).1
    rw [Nat.add_sub_cancel, pow_succ, pow_succ, neg_eq_neg_one_mul (y w), mul_pow]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
  have hbinom := add_pow (-y w) (y r) k
  rw [Finset.sum_range_succ, ← Finset.add_sum_erase (Finset.range k) _ (Finset.mem_range.mpr hk)]
    at hbinom
  have herase : (Finset.range k).erase 0 = Finset.Ico 1 k := by
    ext t; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
  rw [herase] at hbinom
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one,
    Nat.sub_self, Nat.choose_self] at hbinom
  rw [show y r - y w = -y w + y r by ring]; linarith

/-- Negated-sum form of `eval_nearDiagOffHypermatrix` for `1 ≤ k`. -/
theorem eval_nearDiagOffHypermatrix_eq_neg_sum {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : 1 ≤ k) (r : V) (y : V → ℝ) :
    (nearDiagOffHypermatrix k r).eval y =
      -∑ w ∈ Finset.univ.erase r, ((y r - y w) ^ k - y r ^ k - (-y w) ^ k) := by
  rw [eval_nearDiagOffHypermatrix hk, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Unified homogeneous-form evaluation of `nearDiagModelHypermatrix k r` for every `1 ≤ k`. -/
theorem eval_nearDiagModelHypermatrix {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : 1 ≤ k) (r : V) (y : V → ℝ) :
    (nearDiagModelHypermatrix k r).eval y =
      ∑ w ∈ Finset.univ.erase r, (y r ^ k - y w ^ k - (y r - y w) ^ k) := by
  rcases Nat.even_or_odd k with hkeven | hkodd
  · rw [nearDiagModelHypermatrix_of_even hkeven, Hypermatrix.eval_sub, Hypermatrix.eval_smul_left,
      eval_nearDiagOffHypermatrix hk, eval_nearDiagIdentityHypermatrix hk, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [hkeven.neg_pow]; ring
  · rw [nearDiagModelHypermatrix_of_odd hkodd, eval_nearDiagOffHypermatrix hk]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [hkodd.neg_pow]; ring

/-! ### 3. Diagonalization on `ℋ_V` and Near-Diagonalization over `V → ℝ` -/

private lemma eval_steinerHypermatrix_eq_sum_erase_root {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {k : ℕ} (hk : 1 ≤ k) (r : V) (c : V → ℝ) :
    (T.steinerHypermatrix k : Hypermatrix k V ℝ).eval c =
      ∑ w ∈ Finset.univ.erase r,
        (((hT.treeZetaMatrix r ℝ *ᵥ c) r) ^ k - ((hT.treeZetaMatrix r ℝ *ᵥ c) w) ^ k -
          ((hT.treeZetaMatrix r ℝ *ᵥ c) r - (hT.treeZetaMatrix r ℝ *ᵥ c) w) ^ k) := by
  classical
  rw [hT.eval_steinerHypermatrix_eq_sum hk c, ← Finset.sum_coe_sort T.edgeFinset,
    ← (hT.treeParentEdgeEquiv r).sum_comp]
  refine Finset.sum_bij (fun (w : {w : V // w ≠ r}) _ ↦ w.1)
    (fun w _ ↦ Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun w hw ↦ ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, Finset.mem_univ _, rfl⟩)
    fun ⟨w, hw⟩ _ ↦ ?_
  rw [hT.treeParentEdgeEquiv_apply_coe, Sym2.lift_mk]; dsimp only
  let p := hT.treeParent r w
  have hbr : T.IsBridge s(w, p) := by
    simpa [Sym2.eq_swap] using
      isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic (hT.adj_treeParent hw)
  have hpart : (∑ v' ∈ T.edgeSide p w, c v') = (∑ v' : V, c v') - ∑ v' ∈ T.edgeSide w p, c v' := by
    rw [← hbr.compl_edgeSide hT.connected.preconnected]
    linarith [Finset.sum_add_sum_compl (T.edgeSide w p) c]
  rw [hT.treeZetaMatrix_mulVec_root r c, hT.treeZetaMatrix_mulVec_eq_sum_edgeSide hw c, hpart]
  ring

/-- In the rooted zeta basis `Z`, for `2 ≤ k` even and vectors `c : Fin k → V → ℝ` in
`zeroSumSubmodule V`, `M(c_1, …, c_k)` equals `(-2 • (𝕀_{n-1}^k ⊕ [0]))(Z c_1, …, Z c_k)`. -/
theorem toMultilinearMap_steinerHypermatrix_zeroSumSubmodule {V : Type*} [Fintype V]
    [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree) (r : V) {k : ℕ} (hk : 2 ≤ k)
    (hkeven : Even k) {c : Fin k → V → ℝ} (hc : ∀ j, c j ∈ zeroSumSubmodule V) :
    (T.steinerHypermatrix k : Hypermatrix k V ℝ).toMultilinearMap c =
      ((-2 : ℝ) • nearDiagIdentityHypermatrix k r).toMultilinearMap
        (fun j ↦ hT.treeZetaMatrix r ℝ *ᵥ c j) := by
  let B := ((-2 : ℝ) • nearDiagIdentityHypermatrix k r).congruenceTransform
    (hT.treeZetaMatrix r ℝ)
  have heval : ∀ x ∈ zeroSumSubmodule V,
      (T.steinerHypermatrix k : Hypermatrix k V ℝ).eval x = B.eval x := by
    intro x hx
    have hroot : (hT.treeZetaMatrix r ℝ *ᵥ x) r = 0 :=
      (hT.treeZetaMatrix_mulVec_root r x).trans ((mem_zeroSumSubmodule_iff x).mp hx)
    rw [eval_steinerHypermatrix_eq_sum_erase_root hT (by omega) r x,
      Hypermatrix.congruenceTransform_eval, Hypermatrix.eval_smul_left,
      eval_nearDiagIdentityHypermatrix (by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp only [hroot, zero_pow (by omega : k ≠ 0), zero_sub, hkeven.neg_pow]; ring
  rw [Hypermatrix.toMultilinearMap_eq_on_submodule_of_eval_eq (isSymmetric_steinerHypermatrix T k)
      (((isSymmetric_nearDiagIdentityHypermatrix k r).smul (-2 : ℝ)).congruenceTransform _)
      heval c hc,
    Hypermatrix.congruenceTransform_toMultilinearMap, MultilinearMap.compLinearMap_apply]; rfl

private lemma toMultilinearMap_piSingle {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (A : Hypermatrix k V ℝ) (m : Fin k → V) :
    A.toMultilinearMap (fun j ↦ Pi.single (m j) 1) = A m := by
  rw [Hypermatrix.toMultilinearMap_apply, Finset.sum_eq_single m]
  · simp
  · intro l _ hlm
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hlm
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (Pi.single_eq_of_ne hj 1), mul_zero]
  · exact fun hm ↦ absurd (Finset.mem_univ m) hm

private lemma hypermatrix_eq_of_toMultilinearMap_eq {V : Type*} [Fintype V]
    {k : ℕ} {A B : Hypermatrix k V ℝ} (h : A.toMultilinearMap = B.toMultilinearMap) :
    A = B := by
  classical
  exact funext fun m ↦ by rw [← toMultilinearMap_piSingle A m, ← toMultilinearMap_piSingle B m, h]

/-- For any finite tree `T` rooted at `r`, `1 ≤ k`, and all `c : Fin k → V → ℝ`,
`M(c_1, …, c_k) = nearDiagModelHypermatrix k r (Z c_1, …, Z c_k)`. -/
theorem toMultilinearMap_steinerHypermatrix_nearDiagModel {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) {k : ℕ} (hk : 1 ≤ k) (c : Fin k → V → ℝ) :
    (T.steinerHypermatrix k : Hypermatrix k V ℝ).toMultilinearMap c =
      (nearDiagModelHypermatrix k r).toMultilinearMap (fun j ↦ hT.treeZetaMatrix r ℝ *ᵥ c j) := by
  let B := (nearDiagModelHypermatrix k r).congruenceTransform (hT.treeZetaMatrix r ℝ)
  have heq : (T.steinerHypermatrix k : Hypermatrix k V ℝ).toMultilinearMap = B.toMultilinearMap :=
    Hypermatrix.toMultilinearMap_eq_of_eval_eq (isSymmetric_steinerHypermatrix T k)
      ((isSymmetric_nearDiagModelHypermatrix k r).congruenceTransform _) fun x ↦ by
        rw [Hypermatrix.congruenceTransform_eval, eval_nearDiagModelHypermatrix hk,
          eval_steinerHypermatrix_eq_sum_erase_root hT hk r x]
  rw [DFunLike.congr_fun heq c, Hypermatrix.congruenceTransform_toMultilinearMap,
    MultilinearMap.compLinearMap_apply]; rfl

/-- For any finite tree `T` rooted at `r` and `1 ≤ k`, `T.steinerHypermatrix k` is the mode-`k`
congruence transform of `nearDiagModelHypermatrix k r` by `hT.treeZetaMatrix r ℝ`. -/
theorem steinerHypermatrix_eq_congruenceTransform_nearDiagModel {V : Type*} [Fintype V]
    [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree) (r : V) {k : ℕ} (hk : 1 ≤ k) :
    (T.steinerHypermatrix k : Hypermatrix k V ℝ) =
      (nearDiagModelHypermatrix k r).congruenceTransform (hT.treeZetaMatrix r ℝ) := by
  refine hypermatrix_eq_of_toMultilinearMap_eq ?_; ext c
  rw [toMultilinearMap_steinerHypermatrix_nearDiagModel hT r hk c,
    Hypermatrix.congruenceTransform_toMultilinearMap, MultilinearMap.compLinearMap_apply]; rfl

/-- Near-diagonalization of the multilinear form of `T.steinerHypermatrix k` for even `2 ≤ k`:
`M(c_1, …, c_k) = (U - 2(𝕀_{n-1}^k ⊕ [0]))(Z c_1, …, Z c_k)`. -/
theorem toMultilinearMap_steinerHypermatrix_even {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) {k : ℕ} (hk : 2 ≤ k) (hkeven : Even k)
    (c : Fin k → V → ℝ) :
    (T.steinerHypermatrix k : Hypermatrix k V ℝ).toMultilinearMap c =
      (nearDiagOffHypermatrix k r - (2 : ℝ) • nearDiagIdentityHypermatrix k r).toMultilinearMap
        (fun j ↦ hT.treeZetaMatrix r ℝ *ᵥ c j) := by
  rw [toMultilinearMap_steinerHypermatrix_nearDiagModel hT r (by omega) c,
    nearDiagModelHypermatrix_of_even hkeven]

/-- Entrywise mode-`k` congruence of `T.steinerHypermatrix k` with `U - 2(𝕀_{n-1}^k ⊕ [0])` via
`hT.treeZetaMatrix r ℝ` for even `2 ≤ k`. -/
theorem steinerHypermatrix_eq_congruenceTransform_even {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) {k : ℕ} (hk : 2 ≤ k) (hkeven : Even k) :
    (T.steinerHypermatrix k : Hypermatrix k V ℝ) =
      (nearDiagOffHypermatrix k r -
        (2 : ℝ) • nearDiagIdentityHypermatrix k r).congruenceTransform (hT.treeZetaMatrix r ℝ) := by
  rw [steinerHypermatrix_eq_congruenceTransform_nearDiagModel hT r (by omega),
    nearDiagModelHypermatrix_of_even hkeven]

/-- Near-diagonalization of the multilinear form of `T.steinerHypermatrix k` for odd `1 ≤ k`:
`M(c_1, …, c_k) = U(Z c_1, …, Z c_k)`. -/
theorem toMultilinearMap_steinerHypermatrix_odd {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) {k : ℕ} (hk : 1 ≤ k) (hkodd : Odd k)
    (c : Fin k → V → ℝ) :
    (T.steinerHypermatrix k : Hypermatrix k V ℝ).toMultilinearMap c =
      (nearDiagOffHypermatrix k r).toMultilinearMap (fun j ↦ hT.treeZetaMatrix r ℝ *ᵥ c j) := by
  rw [toMultilinearMap_steinerHypermatrix_nearDiagModel hT r hk c,
    nearDiagModelHypermatrix_of_odd hkodd]

/-- Entrywise mode-`k` congruence of `T.steinerHypermatrix k` with `U` via `hT.treeZetaMatrix r ℝ`
for odd `1 ≤ k`. -/
theorem steinerHypermatrix_eq_congruenceTransform_odd {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) {k : ℕ} (hk : 1 ≤ k) (hkodd : Odd k) :
    (T.steinerHypermatrix k : Hypermatrix k V ℝ) =
      (nearDiagOffHypermatrix k r).congruenceTransform (hT.treeZetaMatrix r ℝ) := by
  rw [steinerHypermatrix_eq_congruenceTransform_nearDiagModel hT r hk,
    nearDiagModelHypermatrix_of_odd hkodd]

/-! ### 4. Hyperdeterminant Formula and Tree-Independence -/

/-- For any finite tree `T` with `Fintype.card V = n` (`1 ≤ n`) and `2 ≤ k`, `T.steinerHyperdet k`
equals the hyperdeterminant of `nearDiagModelHypermatrix k (n - 1)` on `Fin n`. -/
theorem steinerHyperdet_eq_hyperdet_nearDiagModel {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {n k : ℕ} (hcard : Fintype.card V = n)
    (hn : 1 ≤ n) (hk : 2 ≤ k) :
    T.steinerHyperdet k =
      Hypermatrix.hyperdet (nearDiagModelHypermatrix k (⟨n - 1, by omega⟩ : Fin n)) := by
  subst hcard
  let φ := SimpleGraph.Iso.comap (Fintype.equivFin V).symm T
  have hT' : (T.comap (Fintype.equivFin V).symm).IsTree := φ.isTree_iff.mpr hT
  let rFin : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
  have htrans : (fun m : Fin k → Fin (Fintype.card V) ↦
        (T.steinerHypermatrix k : Hypermatrix k V ℝ) ((Fintype.equivFin V).symm ∘ m)) =
      ((T.comap (Fintype.equivFin V).symm).steinerHypermatrix k :
        Hypermatrix k (Fin (Fintype.card V)) ℝ) :=
    funext fun m ↦ φ.steinerHypermatrix_eq k m
  rw [T.steinerHyperdet_def k, htrans,
    steinerHypermatrix_eq_congruenceTransform_nearDiagModel hT' rFin (by omega),
    Hypermatrix.hyperdet_congruenceTransform hn hk, hT'.det_treeZetaMatrix rFin ℝ, one_pow, one_mul]

/-- For any finite tree `T` with `Fintype.card V = n` (`1 ≤ n`) and even `2 ≤ k`,
`T.steinerHyperdet k = det(U - 2(𝕀_{n-1}^k ⊕ [0]))`. -/
theorem steinerHyperdet_eq_hyperdet_even {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {n k : ℕ} (hcard : Fintype.card V = n)
    (hn : 1 ≤ n) (hk : 2 ≤ k) (hkeven : Even k) :
    T.steinerHyperdet k = Hypermatrix.hyperdet
      (nearDiagOffHypermatrix k (⟨n - 1, by omega⟩ : Fin n) -
        (2 : ℝ) • nearDiagIdentityHypermatrix k (⟨n - 1, by omega⟩ : Fin n)) := by
  rw [steinerHyperdet_eq_hyperdet_nearDiagModel hT hcard hn hk,
    nearDiagModelHypermatrix_of_even hkeven]

/-- For any finite tree `T` with `Fintype.card V = n` (`1 ≤ n`) and odd `2 ≤ k`,
`T.steinerHyperdet k = det(U)`. -/
theorem steinerHyperdet_eq_hyperdet_odd {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {n k : ℕ} (hcard : Fintype.card V = n)
    (hn : 1 ≤ n) (hk : 2 ≤ k) (hkodd : Odd k) :
    T.steinerHyperdet k =
      Hypermatrix.hyperdet (nearDiagOffHypermatrix k (⟨n - 1, by omega⟩ : Fin n)) := by
  rw [steinerHyperdet_eq_hyperdet_nearDiagModel hT hcard hn hk,
    nearDiagModelHypermatrix_of_odd hkodd]

/-- Any two finite trees `T₁` and `T₂` (even on vertex types in distinct universes) with the same
number of vertices have identical order-`k` Steiner hyperdeterminants for all `2 ≤ k`. -/
theorem steinerHyperdet_eq_of_card_eq {V₁ : Type*} {V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (hcard : Fintype.card V₁ = Fintype.card V₂) {k : ℕ} (hk : 2 ≤ k) :
    T₁.steinerHyperdet k = T₂.steinerHyperdet k := by
  have : Nonempty V₁ := hT₁.connected.nonempty
  have hn : 1 ≤ Fintype.card V₁ := Fintype.card_pos
  rw [steinerHyperdet_eq_hyperdet_nearDiagModel hT₁ rfl hn hk,
    steinerHyperdet_eq_hyperdet_nearDiagModel hT₂ hcard.symm hn hk]

/-- Concrete entry values `-2`, `0`, `+1`, `-1` of the order-`4`, dimension-`5` near-diagonal
model hypermatrix `nearDiagModelHypermatrix 4 (4 : Fin 5)` with root `4`. -/
theorem figure_one_nearDiagModel_fin_five_witness :
    nearDiagModelHypermatrix 4 (4 : Fin 5) ![0, 0, 0, 0] = -2 ∧
      nearDiagModelHypermatrix 4 (4 : Fin 5) ![4, 4, 4, 4] = 0 ∧
      nearDiagModelHypermatrix 4 (4 : Fin 5) ![0, 4, 4, 4] = 1 ∧
      nearDiagModelHypermatrix 4 (4 : Fin 5) ![0, 0, 4, 4] = -1 ∧
      nearDiagModelHypermatrix 4 (4 : Fin 5) ![0, 0, 0, 4] = 1 ∧
      nearDiagModelHypermatrix 4 (4 : Fin 5) ![0, 1, 4, 4] = 0 := by
  have heven : Even 4 := ⟨2, rfl⟩
  simp only [nearDiagModelHypermatrix_of_even heven, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    nearDiagOffHypermatrix_apply, nearDiagIdentityHypermatrix_apply_of_pos (by decide : 0 < 4)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_right (by decide)]; norm_num
  · rw [ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_left (by decide)]; norm_num
  · rw [ite_eq_left (by decide), ite_eq_right (by decide), show
      (Finset.univ.filter fun j : Fin 4 ↦ (![0, 4, 4, 4] : Fin 4 → Fin 5) j ≠ 4).card = 1 by decide]
    norm_num
  · rw [ite_eq_left (by decide), ite_eq_right (by decide), show
      (Finset.univ.filter fun j : Fin 4 ↦ (![0, 0, 4, 4] : Fin 4 → Fin 5) j ≠ 4).card = 2 by decide]
    norm_num
  · rw [ite_eq_left (by decide), ite_eq_right (by decide), show
      (Finset.univ.filter fun j : Fin 4 ↦ (![0, 0, 0, 4] : Fin 4 → Fin 5) j ≠ 4).card = 3 by decide]
    norm_num
  · rw [ite_eq_right (by decide), ite_eq_right (by decide)]; norm_num

end Papers.arxiv_2505_10501
