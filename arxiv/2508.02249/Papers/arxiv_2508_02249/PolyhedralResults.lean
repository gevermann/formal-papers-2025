module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Kuhlmann, Robert Weismantel, "A
   Threshold Number for the Shortest Vector Problem in the Infinity Norm", arXiv:2508.02249
   (v4), https://arxiv.org/abs/2508.02249v4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Basic
public import Papers.arxiv_2508_02249.Defs
public import Papers.arxiv_2508_02249.OrthogonalAndSparsity
public import Papers.arxiv_2508_02249.ThresholdTheorem
public import TauCeti.Geometry.Convex.PolyhedralComplex.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.Extreme
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Decomposition
import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Existence
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Polyhedral Applications of the $\ell_\infty$ Shortest Vector Threshold

This module formalizes the polyhedral and sparse integer programming results of Sections 2 and 4
of `shortest_vector.tex` (`arXiv:2508.02249v4`), connecting the
shortest-vector threshold $f(\Delta) = \Delta - 1$ to face dimensions of integer-hull vertices and
support bounds for optimal standard-form integer linear programs.

## Main declarations

- `Papers.arxiv_2508_02249.lemma_subspaces_to_fullrank`: Lemma
  `\label{lemma_subspaces_to_fullrank}`, proving finiteness of `subspaceSvThresholdSet Δ`,
  membership of `Δ - 1` in `subspaceSvThresholdSet Δ`, and the equality
  $\overline{f}(\Delta) = \Delta - 1$ via Hermite normal form reduction and Theorem
  `\label{thm_shortest_vector}`.
- `Papers.arxiv_2508_02249.thm_vertices_integer_hull`: Theorem
  `\label{thm_vertices_integer_hull}`, showing every vertex of $\mathrm{conv}(P \cap \mathbb{Z}^n)$
  for $P = \{x \in \mathbb{R}^n : A x \le b\}$ with $\Delta$-modular $A$ lies on a polyhedral face
  of $P$ of dimension at most $\Delta - 1$.
- `Papers.arxiv_2508_02249.exists_extremePoint_of_nonneg_halfspacePolyhedron`: existence of an
  extreme point for any nonempty finite-row half-space polyhedron contained in the nonnegative
  orthant.
- `Papers.arxiv_2508_02249.thm_support_bound`: Theorem `\label{thm_support_bound}`, proving
  that any feasible bounded standard-form ILP with row $\Delta$-modular constraint matrix admits
  an optimal integer solution $z^*$ with $|\mathrm{supp}(z^*)| \le m + \Delta - 1$.
- `Papers.arxiv_2508_02249.nondegenerate_polyhedral_witness`: concrete non-degenerate
  $\Delta = 2$ joint-hypothesis witness for `thm_vertices_integer_hull` and `thm_support_bound`.

## Source correspondence

Corresponds to Sections 2 and 4
of `shortest_vector.tex` (`arXiv:2508.02249v4`):
- Lemma `\label{lemma_subspaces_to_fullrank}` (lines 469–488): `lemma_subspaces_to_fullrank`.
- Theorem `\label{thm_vertices_integer_hull}` (lines 175–178, 491–497):
  `thm_vertices_integer_hull`.
- Theorem `\label{thm_support_bound}` (lines 198–205, 516–524):
  `exists_extremePoint_of_nonneg_halfspacePolyhedron`, `thm_support_bound`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_02249

open Matrix

/-! ### Part 1: Subspace Reduction (`lemma_subspaces_to_fullrank`) -/

/-- Over a field, a matrix with linearly independent rows has injective left-multiplication
`vecMul`. -/
private lemma vecMul_injective_of_linearIndependent_rows {K : Type*} [Field K] {k n : ℕ}
    {B : Matrix (Fin k) (Fin n) K} (hli : LinearIndependent K B.row) :
    Function.Injective B.vecMul := by
  intro v₁ v₂ hv
  have hsub : (v₁ - v₂) ᵥ* B = 0 := by
    rw [Matrix.sub_vecMul]
    exact sub_eq_zero.mpr hv
  have hsum : ∑ i : Fin k, (v₁ - v₂) i • B.row i = 0 := by
    ext j
    have hj := congrFun hsub j
    simpa [Matrix.vecMul, dotProduct, Matrix.row] using hj
  have hzero := Fintype.linearIndependent_iff.mp hli (v₁ - v₂) hsum
  ext i
  exact sub_eq_zero.mp (hzero i)

/-- Every `n ∈ svThresholdSet Δ` belongs to `subspaceSvThresholdSet Δ` via `I = ∅`. -/
private lemma svThresholdSet_subset_subspaceSvThresholdSet (Δ : ℕ) :
    svThresholdSet Δ ⊆ subspaceSvThresholdSet Δ := by
  intro n hn
  rcases mem_svThresholdSet_iff.mp hn with ⟨m, A, hA, hmin⟩
  rw [mem_subspaceSvThresholdSet_iff]
  refine ⟨m, n, A, ∅, (isDeltaModular_iff.mp hA).1, linearIndependent_empty_type, ?_, by simp, ?_⟩
  · apply le_antisymm
    · exact subspaceMaxDet_le_of_isDeltaModular hA ∅
    · obtain ⟨r₀, hr₀⟩ := (isDeltaModular_iff.mp hA).2.2
      rw [subspaceMaxDet_def]
      let rJ₀ : Fin (n - (∅ : Finset (Fin m)).card) → Fin m :=
        fun j ↦ r₀ ⟨j.1, by simpa using j.2⟩
      have hcard : (∅ : Finset (Fin m)).card + (n - (∅ : Finset (Fin m)).card) = n := by simp
      let e : Fin (∅ : Finset (Fin m)).card ⊕ Fin (n - (∅ : Finset (Fin m)).card) ≃ Fin n :=
        finSumFinEquiv.trans (finCongr hcard)
      have hle := Finset.le_sup (s := (Finset.univ : Finset
        (Fin (n - (∅ : Finset (Fin m)).card) → Fin m)))
        (f := fun rJ ↦
          let eI : Fin (∅ : Finset (Fin m)).card ≃ (∅ : Finset (Fin m)) :=
            (Fintype.equivFinOfCardEq (Fintype.card_coe (∅ : Finset (Fin m)))).symm
          let rowFn : Fin (∅ : Finset (Fin m)).card ⊕
              Fin (n - (∅ : Finset (Fin m)).card) → Fin m :=
            Sum.elim (fun k ↦ (eI k).1) rJ
          if h : (∅ : Finset (Fin m)).card + (n - (∅ : Finset (Fin m)).card) = n then
            (A.submatrix (rowFn ∘ (finSumFinEquiv.trans (finCongr h)).symm) id).det.natAbs
          else 0)
        (Finset.mem_univ rJ₀)
      dsimp only at hle
      simp only [hcard, ↓reduceDIte] at hle
      have hrow_eq :
          (Sum.elim (fun k : Fin (∅ : Finset (Fin m)).card ↦
              (((Fintype.equivFinOfCardEq (Fintype.card_coe (∅ : Finset (Fin m)))).symm k).1)) rJ₀ ∘
            e.symm) = r₀ := by
        ext j
        have hsymm : e.symm j = Sum.inr ⟨j.1, by simp⟩ := by
          apply e.injective
          rw [Equiv.apply_symm_apply]
          apply Fin.ext
          change j.1 = (finCongr hcard (finSumFinEquiv (Sum.inr ⟨j.1, by simp⟩))).1
          rw [finSumFinEquiv_apply_right]
          simp
          rfl
        simp only [Function.comp_apply]
        rw [hsymm]
        rfl
      change (A.submatrix ((Sum.elim _ rJ₀) ∘ e.symm) id).det.natAbs ≤ _ at hle
      rw [hrow_eq, hr₀] at hle
      simpa only [hcard, ↓reduceDIte] using hle
  · intro z hz _
    exact hmin z hz

/-- Every element of `subspaceSvThresholdSet Δ` is bounded above by `Δ - 1` (for `1 ≤ Δ`),
proved by Hermite normal form reduction of `A_I` and `exists_short_vector_of_isDeltaModular`. -/
private lemma le_sub_one_of_mem_subspaceSvThresholdSet {Δ d : ℕ} (hΔ : 1 ≤ Δ)
    (hd : d ∈ subspaceSvThresholdSet Δ) : d ≤ Δ - 1 := by
  rcases mem_subspaceSvThresholdSet_iff.mp hd with
    ⟨m, n, A, I, hA_full, hli, hΔI, rfl, hmin⟩
  have hkn : I.card ≤ n := by
    have h1 := hli.fintype_card_le_finrank
    simp only [Fintype.card_coe, Module.finrank_pi, Fintype.card_fin] at h1
    exact h1
  let eI : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let AI : Matrix (Fin I.card) (Fin n) ℤ := A.submatrix (fun t ↦ (eI t).1) id
  have hli_AI_Q : LinearIndependent ℚ (AI.map (Int.cast : ℤ → ℚ)).row := by
    have hrow : (AI.map (Int.cast : ℤ → ℚ)).row =
        (fun i : I ↦ (A.map (Int.cast : ℤ → ℚ)).row i.1) ∘ eI := by
      ext t j
      simp [AI, Matrix.row]
    rw [hrow]
    exact hli.comp eI eI.injective
  have hrank_AI_Q : (AI.map (Int.cast : ℤ → ℚ)).rank = I.card := by
    have h := (Matrix.rank_eq_card_iff_vecMul_injective (AI.map (Int.cast : ℤ → ℚ))).mpr
      (vecMul_injective_of_linearIndependent_rows hli_AI_Q)
    simpa [Fintype.card_fin] using h
  obtain ⟨r, H, U, hdecomp⟩ := Matrix.exists_isHermiteDecomposition AI
  have hrk : r = I.card := by
    have h1 := hdecomp.rank_map_eq (R := ℚ)
    omega
  subst hrk
  have hHpos : 0 < H.det := hdecomp.isHermiteNormalForm.det_pos
  have hHabs_pos : 0 < H.det.natAbs := Int.natAbs_pos.mpr (ne_of_gt hHpos)
  have hUdet : U.val.det.natAbs = 1 := by
    rcases hdecomp.det_eq_one_or_neg_one with h | h <;> simp [h]
  let AU : Matrix (Fin m) (Fin n) ℤ := A * U.val
  let rightIdx : Fin (n - I.card) → Fin n := fun j ↦ ⟨I.card + j.1, by omega⟩
  let A' : Matrix (Fin m) (Fin (n - I.card)) ℤ := AU.submatrix id rightIdx
  have hcard : I.card + (n - I.card) = n := by omega
  let τ : Fin I.card ⊕ Fin (n - I.card) ≃ Fin n := finSumFinEquiv.trans (finCongr hcard)
  have hτ_inl : ∀ t : Fin I.card, τ (Sum.inl t) = Fin.castLE hkn t := fun t ↦ by
    ext; simp [τ]
  have hτ_inr : ∀ j : Fin (n - I.card), τ (Sum.inr j) = rightIdx j := fun j ↦ by
    ext; simp [τ, rightIdx]
  -- Block lower-triangular determinant identity for every `rJ : Fin (n - I.card) → Fin m`.
  have hdet_eq : ∀ rJ : Fin (n - I.card) → Fin m,
      (A.submatrix (Sum.elim (fun t ↦ (eI t).1) rJ ∘ τ.symm) id).det.natAbs =
        H.det.natAbs * (A'.submatrix rJ id).det.natAbs := by
    intro rJ
    let rowFn : Fin I.card ⊕ Fin (n - I.card) → Fin m := Sum.elim (fun t ↦ (eI t).1) rJ
    let M : Matrix (Fin n) (Fin n) ℤ := A.submatrix (rowFn ∘ τ.symm) id
    let C : Matrix (Fin (n - I.card)) (Fin I.card) ℤ := AU.submatrix rJ (Fin.castLE hkn)
    have hMU_blocks : (M * U.val).submatrix τ τ =
        Matrix.fromBlocks H 0 C (A'.submatrix rJ id) := by
      have hMU : M * U.val = AU.submatrix (rowFn ∘ τ.symm) id := by
        ext i j
        simp [M, AU, Matrix.mul_apply]
      rw [hMU]
      ext a b
      cases a with
      | inl t =>
        cases b with
        | inl s =>
          have h1 : AU (eI t).1 (Fin.castLE hkn s) = (AI * U.val) t (Fin.castLE hkn s) := by
            simp [AU, AI, Matrix.mul_apply]
          simp only [Matrix.submatrix_apply, Function.comp_apply, Equiv.symm_apply_apply, id_eq,
            Matrix.fromBlocks_apply₁₁]
          rw [hτ_inl]
          change AU (eI t).1 (Fin.castLE hkn s) = H t s
          rw [h1, hdecomp.mul_eq_hermitePad, hermitePad_apply_castLE H hkn]
        | inr j =>
          have h1 : AU (eI t).1 (rightIdx j) = (AI * U.val) t (rightIdx j) := by
            simp [AU, AI, Matrix.mul_apply]
          simp only [Matrix.submatrix_apply, Function.comp_apply, Equiv.symm_apply_apply, id_eq,
            Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
          rw [hτ_inr]
          change AU (eI t).1 (rightIdx j) = 0
          rw [h1, hdecomp.mul_eq_hermitePad]
          exact hermitePad_apply_of_le H t (by simp [rightIdx])
      | inr i =>
        cases b with
        | inl s =>
          simp only [Matrix.submatrix_apply, Function.comp_apply, Equiv.symm_apply_apply, id_eq,
            Matrix.fromBlocks_apply₂₁]
          rw [hτ_inl]
          rfl
        | inr j =>
          simp only [Matrix.submatrix_apply, Function.comp_apply, Equiv.symm_apply_apply, id_eq,
            Matrix.fromBlocks_apply₂₂]
          rw [hτ_inr]
          rfl
    have hdet1 : ((M * U.val).submatrix τ τ).det.natAbs = M.det.natAbs := by
      rw [Matrix.det_submatrix_equiv_self τ, Matrix.det_mul, Int.natAbs_mul, hUdet, mul_one]
    have hdet2 : ((M * U.val).submatrix τ τ).det.natAbs =
        H.det.natAbs * (A'.submatrix rJ id).det.natAbs := by
      rw [hMU_blocks, Matrix.det_fromBlocks_zero₁₂, Int.natAbs_mul]
    exact hdet1.symm.trans hdet2
  let Δ' : ℕ :=
    (Finset.univ : Finset (Fin (n - I.card) → Fin m)).sup fun rJ ↦
      (A'.submatrix rJ id).det.natAbs
  have hΔ_factor : Δ = H.det.natAbs * Δ' := by
    rw [← hΔI, subspaceMaxDet_def]
    have hcongr :
        (Finset.univ : Finset (Fin (n - I.card) → Fin m)).sup (fun rJ ↦
          let eI' : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
          let rowFn : Fin I.card ⊕ Fin (n - I.card) → Fin m := Sum.elim (fun k ↦ (eI' k).1) rJ
          if h : I.card + (n - I.card) = n then
            (A.submatrix (rowFn ∘ (finSumFinEquiv.trans (finCongr h)).symm) id).det.natAbs
          else 0) =
        (Finset.univ : Finset (Fin (n - I.card) → Fin m)).sup fun rJ ↦
          H.det.natAbs * (A'.submatrix rJ id).det.natAbs := by
      refine Finset.sup_congr rfl fun rJ _ ↦ ?_
      dsimp only
      simp only [hcard, ↓reduceDIte]
      exact hdet_eq rJ
    rw [hcongr]
    exact (Finset.apply_sup_eq_sup_comp
      (s := (Finset.univ : Finset (Fin (n - I.card) → Fin m)))
      (f := fun rJ ↦ (A'.submatrix rJ id).det.natAbs)
      (g := (H.det.natAbs * ·))
      (fun a b ↦ (Nat.mul_max_mul_left H.det.natAbs a b).symm) (Nat.mul_zero H.det.natAbs)).symm
  have hΔ'_pos : 1 ≤ Δ' := by
    by_contra h0
    have hΔ'0 : Δ' = 0 := by omega
    rw [hΔ'0, mul_zero] at hΔ_factor
    omega
  have hΔ'_le : Δ' ≤ Δ := by
    rw [hΔ_factor]
    exact Nat.le_mul_of_pos_left Δ' hHabs_pos
  -- Zero-padding helper on the first `I.card` coordinates.
  let pad : (Fin (n - I.card) → ℤ) → (Fin n → ℤ) :=
    fun w j ↦ if hj : I.card ≤ j.1 then w ⟨j.1 - I.card, by omega⟩ else 0
  have hpad_right : ∀ (w : Fin (n - I.card) → ℤ) (j : Fin (n - I.card)),
      pad w (rightIdx j) = w j := fun w j ↦ by
    have hge : I.card ≤ (rightIdx j).1 := by simp [rightIdx]
    simp only [pad, hge, ↓reduceDIte]
    congr 1
    ext
    simp [rightIdx]
  have hpad_left : ∀ (w : Fin (n - I.card) → ℤ) (t : Fin I.card),
      pad w (Fin.castLE hkn t) = 0 := fun w t ↦ by
    have hnot : ¬ I.card ≤ (Fin.castLE hkn t).1 := by simp [t.2]
    simp [pad]
  have hAU_pad : ∀ w : Fin (n - I.card) → ℤ, AU *ᵥ pad w = A' *ᵥ w := fun w ↦ by
    ext i
    rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
    have hsplit : (∑ j : Fin n, AU i j * pad w j) =
        ∑ s : Fin I.card ⊕ Fin (n - I.card), AU i (τ s) * pad w (τ s) :=
      (Equiv.sum_comp τ fun j ↦ AU i j * pad w j).symm
    rw [hsplit, Fintype.sum_sum_type]
    have hleft : ∑ t : Fin I.card, AU i (τ (Sum.inl t)) * pad w (τ (Sum.inl t)) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [hτ_inl, hpad_left, mul_zero]
    have hright : ∑ j : Fin (n - I.card), AU i (τ (Sum.inr j)) * pad w (τ (Sum.inr j)) =
        ∑ j : Fin (n - I.card), A' i j * w j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hτ_inr, hpad_right]
      rfl
    rw [hleft, zero_add, hright]
  -- `A'` is `Δ'`-modular.
  have hA'_mod : IsDeltaModular Δ' A' := by
    rw [isDeltaModular_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [hasFullColRank_iff_mulVec_injective]
      intro w₁ w₂ hw
      have h1 : A *ᵥ (U.val *ᵥ pad w₁) = A *ᵥ (U.val *ᵥ pad w₂) := by
        simpa [AU, Matrix.mulVec_mulVec, hAU_pad] using hw
      have h2 : U.val *ᵥ pad w₁ = U.val *ᵥ pad w₂ :=
        (hasFullColRank_iff_mulVec_injective.mp hA_full) h1
      have h3 : pad w₁ = pad w₂ := by
        have hinv := congrArg (U⁻¹.val *ᵥ ·) h2
        simpa [Matrix.mulVec_mulVec, hdecomp.inv_mul] using hinv
      ext j
      have hj := congrFun h3 (rightIdx j)
      simpa [hpad_right] using hj
    · intro rJ
      exact Finset.le_sup (f := fun r : Fin (n - I.card) → Fin m ↦ (A'.submatrix r id).det.natAbs)
        (Finset.mem_univ rJ)
    · have huniv_ne : (Finset.univ : Finset (Fin (n - I.card) → Fin m)).Nonempty := by
        by_cases h0 : n - I.card = 0
        · refine ⟨fun j ↦ False.elim (by have := j.2; omega), Finset.mem_univ _⟩
        · have hnm : n ≤ m := hA_full.le_rows
          have hm_pos : 0 < m := by omega
          exact ⟨fun _ ↦ ⟨0, hm_pos⟩, Finset.mem_univ _⟩
      obtain ⟨rJ, -, hrJ⟩ := Finset.exists_mem_eq_sup Finset.univ huniv_ne
        fun r : Fin (n - I.card) → Fin m ↦ (A'.submatrix r id).det.natAbs
      exact ⟨rJ, hrJ.symm⟩
  -- Derive `n - I.card ≤ Δ - 1` by contradiction using `exists_short_vector_of_isDeltaModular`.
  by_contra hgt
  obtain ⟨z', hz'_ne, hz'_norm⟩ := exists_short_vector_of_isDeltaModular hA'_mod (by omega)
  let zStar : Fin n → ℤ := U.val *ᵥ pad z'
  have hzStar_ne : zStar ≠ 0 := by
    intro h0
    have hpad0 : pad z' = 0 := by
      have hinv := congrArg (U⁻¹.val *ᵥ ·) h0
      simpa [zStar, Matrix.mulVec_mulVec, hdecomp.inv_mul] using hinv
    apply hz'_ne
    ext j
    have hj := congrFun hpad0 (rightIdx j)
    simpa [hpad_right] using hj
  have hAzStar_eq : A *ᵥ zStar = A' *ᵥ z' := by
    rw [← hAU_pad z']
    simp [zStar, AU, Matrix.mulVec_mulVec]
  have hAI_zero : ∀ i ∈ I, (A *ᵥ zStar) i = 0 := by
    intro i hi
    let t : Fin I.card := eI.symm ⟨i, hi⟩
    have hit : (eI t).1 = i := by simp [t]
    have hrow : (A *ᵥ zStar) i = (AI *ᵥ zStar) t := by
      simp [AI, hit, Matrix.mulVec, dotProduct]
    rw [hrow]
    have hcalc : AI *ᵥ zStar = H *ᵥ (pad z' ∘ Fin.castLE hkn) := by
      calc
        AI *ᵥ zStar = (AI * U.val) *ᵥ pad z' := by simp [zStar, Matrix.mulVec_mulVec]
        _ = hermitePad H n *ᵥ pad z' := by rw [hdecomp.mul_eq_hermitePad]
        _ = H *ᵥ (pad z' ∘ Fin.castLE hkn) := hermitePad_mulVec H hkn (pad z')
    have hcomp0 : pad z' ∘ Fin.castLE hkn = 0 := funext fun s ↦ hpad_left z' s
    rw [hcalc, hcomp0, Matrix.mulVec_zero, Pi.zero_apply]
  have hge2 : 2 ≤ intVecInfNorm (A *ᵥ zStar) := hmin zStar hzStar_ne hAI_zero
  rw [hAzStar_eq, hz'_norm] at hge2
  omega

/-- **Lemma `\label{lemma_subspaces_to_fullrank}`** (`arXiv:2508.02249v4`, lines 469–488): for
every `Δ ≥ 1`, the subspace threshold set `subspaceSvThresholdSet Δ` is bounded above, attains its
maximum at `Δ - 1`, and satisfies `subspaceSvThreshold Δ = Δ - 1`. -/
theorem lemma_subspaces_to_fullrank {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    BddAbove (subspaceSvThresholdSet Δ) ∧
      Δ - 1 ∈ subspaceSvThresholdSet Δ ∧ subspaceSvThreshold Δ = Δ - 1 := by
  have hbdd : BddAbove (subspaceSvThresholdSet Δ) :=
    ⟨Δ - 1, fun _ hd ↦ le_sub_one_of_mem_subspaceSvThresholdSet hΔ hd⟩
  have hmem : Δ - 1 ∈ subspaceSvThresholdSet Δ :=
    svThresholdSet_subset_subspaceSvThresholdSet Δ (sub_one_mem_svThresholdSet hΔ)
  refine ⟨hbdd, hmem, ?_⟩
  rw [subspaceSvThreshold_def]
  exact le_antisymm
    (csSup_le ⟨Δ - 1, hmem⟩ fun _ hd ↦ le_sub_one_of_mem_subspaceSvThresholdSet hΔ hd)
    (le_csSup hbdd hmem)

/-! ### Part 2: Vertices of the Integer Hull (`thm_vertices_integer_hull`) -/

/-- Extending a linearly independent subset of rows `S₀ ⊆ T` of a rational matrix `AQ` to a
maximal linearly independent subset `I` with `S₀ ⊆ I ⊆ T` spanning all rows indexed by `T`. -/
private lemma exists_max_linearIndependent_rows {m n : ℕ}
    (AQ : Matrix (Fin m) (Fin n) ℚ) (S₀ T : Finset (Fin m))
    (hS₀T : S₀ ⊆ T) (hS₀ : LinearIndependent ℚ (fun i : S₀ ↦ AQ.row i.1)) :
    ∃ I : Finset (Fin m), S₀ ⊆ I ∧ I ⊆ T ∧
      LinearIndependent ℚ (fun i : I ↦ AQ.row i.1) ∧
      ∀ k ∈ T, AQ.row k ∈ Submodule.span ℚ (Set.range fun i : I ↦ AQ.row i.1) := by
  classical
  let C : Finset (Finset (Fin m)) :=
    T.powerset.filter fun I ↦ S₀ ⊆ I ∧ LinearIndependent ℚ (fun i : I ↦ AQ.row i.1)
  have hS₀_mem : S₀ ∈ C :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS₀T, Finset.Subset.refl S₀, hS₀⟩
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image C Finset.card ⟨S₀, hS₀_mem⟩
  rcases Finset.mem_filter.mp hI_mem with ⟨hIT_pow, hS₀I, hI_li⟩
  have hIT : I ⊆ T := Finset.mem_powerset.mp hIT_pow
  refine ⟨I, hS₀I, hIT, hI_li, fun k hkT ↦ ?_⟩
  by_cases hkI : k ∈ I
  · exact Submodule.subset_span ⟨⟨k, hkI⟩, rfl⟩
  · by_contra hnot_span
    let I' : Finset (Fin m) := insert k I
    have hI'_li : LinearIndependent ℚ (fun i : I' ↦ AQ.row i.1) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      let k₀ : I' := ⟨k, Finset.mem_insert_self k I⟩
      have hsplit : ∑ i : I', g i • AQ.row i.1 =
          g k₀ • AQ.row k + ∑ i : I, g ⟨i.1, Finset.mem_insert_of_mem i.2⟩ • AQ.row i.1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
        congr 1
        refine Finset.sum_bij (fun x hx ↦ ⟨x.1, ?_⟩) ?_ ?_ ?_ ?_
        · rcases Finset.mem_insert.mp x.2 with hx_eq | hxI
          · exact absurd (Subtype.ext hx_eq) (Finset.mem_erase.mp hx).1
          · exact hxI
        · intro x _; exact Finset.mem_univ _
        · intro x₁ _ x₂ _ h; exact Subtype.ext (Subtype.mk.inj h)
        · intro y _
          refine ⟨⟨y.1, Finset.mem_insert_of_mem y.2⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩,
            rfl⟩
          intro heq
          have hval : y.1 = k := congrArg Subtype.val heq
          exact hkI (hval ▸ y.2)
        · intro x _; rfl
      rw [hsplit] at hg
      have hgk0 : g k₀ = 0 := by
        by_contra hne
        have hrow_eq : AQ.row k =
            ∑ i : I, (-(g k₀)⁻¹ * g ⟨i.1, Finset.mem_insert_of_mem i.2⟩) • AQ.row i.1 := by
          have h1 : g k₀ • AQ.row k =
              -(∑ i : I, g ⟨i.1, Finset.mem_insert_of_mem i.2⟩ • AQ.row i.1) :=
            eq_neg_of_add_eq_zero_left hg
          have h2 := congrArg ((g k₀)⁻¹ • ·) h1
          rw [inv_smul_smul₀ hne, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib] at h2
          rw [h2]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← neg_smul, smul_smul, neg_mul]
        apply hnot_span
        rw [hrow_eq]
        exact Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      rw [hgk0, zero_smul, zero_add] at hg
      have hrest := Fintype.linearIndependent_iff.mp hI_li
        (fun i : I ↦ g ⟨i.1, Finset.mem_insert_of_mem i.2⟩) hg
      intro i
      rcases Finset.mem_insert.mp i.2 with hi_eq | hiI
      · have : i = k₀ := Subtype.ext hi_eq
        rw [this, hgk0]
      · exact hrest ⟨i.1, hiI⟩
    have hI'_mem : I' ∈ C :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hkT hIT),
         Finset.Subset.trans hS₀I (Finset.subset_insert k I), hI'_li⟩
    have hcard_le := hI_max I' hI'_mem
    have hcard_eq : I'.card = I.card + 1 := Finset.card_insert_of_notMem hkI
    omega

/-- A square matrix over `ℚ` with linearly independent rows has nonzero determinant. -/
private lemma det_ne_zero_of_linearIndependent_rows {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℚ} (hli : LinearIndependent ℚ B.row) : B.det ≠ 0 := by
  obtain ⟨e, he⟩ := (Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero (A := B)).mp hli
  let eEquiv : Fin n ≃ Fin n :=
    Equiv.ofBijective e (Finite.injective_iff_bijective.mp e.injective)
  have hsub : B.submatrix id e = B.submatrix (Equiv.refl (Fin n)) eEquiv := rfl
  rw [hsub] at he
  intro hB0
  have habs := Matrix.abs_det_submatrix_equiv_equiv (Equiv.refl (Fin n)) eEquiv B
  rw [hB0, abs_zero, abs_eq_zero] at habs
  exact he habs

/-- If `A` has full column rank and `I` indexes linearly independent rows of `A`, then
`1 ≤ subspaceMaxDet A I`. -/
private lemma one_le_subspaceMaxDet_of_linearIndependent {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} (hA : HasFullColRank A) {I : Finset (Fin m)}
    (hI_li : LinearIndependent ℚ (fun i : I ↦ (A.map (Int.cast : ℤ → ℚ)).row i.1)) :
    1 ≤ subspaceMaxDet A I := by
  classical
  let AQ : Matrix (Fin m) (Fin n) ℚ := A.map (Int.cast : ℤ → ℚ)
  obtain ⟨J, hIJ, -, hJ_li, hJ_span⟩ :=
    exists_max_linearIndependent_rows AQ I Finset.univ (Finset.subset_univ I) hI_li
  have hJ_card_le : J.card ≤ n := by
    have h1 := hJ_li.fintype_card_le_finrank
    simp only [Fintype.card_coe, Module.finrank_pi, Fintype.card_fin] at h1
    exact h1
  have hJ_card_ge : n ≤ J.card := by
    obtain ⟨r₀, hr₀⟩ := hA.exists_submatrix_det_ne_zero
    let BQ : Matrix (Fin n) (Fin n) ℚ := AQ.submatrix r₀ id
    have hBQ_det : BQ.det ≠ 0 := by
      have hcast : BQ.det = ((A.submatrix r₀ id).det : ℚ) := by
        have hsub : BQ = (A.submatrix r₀ id).map (Int.castRingHom ℚ) := by ext i j; rfl
        rw [hsub]
        exact ((Int.castRingHom ℚ).map_det (A.submatrix r₀ id)).symm
      rw [hcast]
      exact Int.cast_ne_zero.mpr hr₀
    have hBQ_li : LinearIndependent ℚ BQ.row := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hmul : c ᵥ* BQ = 0 := by
        ext j
        have hj := congrFun hc j
        simpa [Matrix.vecMul, dotProduct, Matrix.row] using hj
      have hadj := congrArg (· ᵥ* BQ.adjugate) hmul
      rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one,
        Matrix.zero_vecMul] at hadj
      intro i
      have hi := congrFun hadj i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left hBQ_det
    have hspan_le : Submodule.span ℚ (Set.range BQ.row) ≤
        Submodule.span ℚ (Set.range fun j : J ↦ AQ.row j.1) := by
      rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      exact hJ_span (r₀ t) (Finset.mem_univ _)
    have h1 : n = Module.finrank ℚ (Submodule.span ℚ (Set.range BQ.row)) := by
      rw [finrank_span_eq_card hBQ_li, Fintype.card_fin]
    have h2 : Module.finrank ℚ (Submodule.span ℚ (Set.range fun j : J ↦ AQ.row j.1)) = J.card := by
      rw [finrank_span_eq_card hJ_li, Fintype.card_coe]
    have hmono := Submodule.finrank_mono hspan_le
    omega
  have hJ_card : J.card = n := le_antisymm hJ_card_le hJ_card_ge
  have hI_le_n : I.card ≤ n := by
    rw [← hJ_card]
    exact Finset.card_le_card hIJ
  have hcard : I.card + (n - I.card) = n := by omega
  have hdiff_card : Fintype.card (J \ I : Finset (Fin m)) = n - I.card := by
    rw [Fintype.card_coe, Finset.card_sdiff, Finset.inter_eq_left.mpr hIJ, hJ_card]
  let eDiff : Fin (n - I.card) ≃ (J \ I : Finset (Fin m)) :=
    (Fintype.equivFinOfCardEq hdiff_card).symm
  let rJ : Fin (n - I.card) → Fin m := fun t ↦ (eDiff t).1
  let eI : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let τ : Fin I.card ⊕ Fin (n - I.card) ≃ Fin n := finSumFinEquiv.trans (finCongr hcard)
  let rowFn : Fin I.card ⊕ Fin (n - I.card) → Fin m := Sum.elim (fun k ↦ (eI k).1) rJ
  -- Map `Fin n` injectively into `J` matching `rowFn ∘ τ.symm`.
  let toJ : Fin n → J := fun idx ↦
    match τ.symm idx with
    | Sum.inl t => ⟨(eI t).1, hIJ (eI t).2⟩
    | Sum.inr s => ⟨(eDiff s).1, (Finset.mem_sdiff.mp (eDiff s).2).1⟩
  have htoJ_val : ∀ idx : Fin n, (toJ idx).1 = (rowFn ∘ τ.symm) idx := fun idx ↦ by
    simp only [toJ, Function.comp_apply, rowFn]
    cases τ.symm idx <;> rfl
  have htoJ_inj : Function.Injective toJ := by
    intro a b hab
    apply τ.symm.injective
    have hval := congrArg Subtype.val hab
    simp only [toJ] at hval
    cases ha : τ.symm a with
    | inl t₁ =>
      cases hb : τ.symm b with
      | inl t₂ =>
        rw [ha, hb] at hval
        exact congrArg Sum.inl (eI.injective (Subtype.ext hval))
      | inr s₂ =>
        rw [ha, hb] at hval
        exfalso
        have hm1 : (eI t₁).1 ∈ I := (eI t₁).2
        rw [hval] at hm1
        exact (Finset.mem_sdiff.mp (eDiff s₂).2).2 hm1
    | inr s₁ =>
      cases hb : τ.symm b with
      | inl t₂ =>
        rw [ha, hb] at hval
        exfalso
        have hm2 : (eI t₂).1 ∈ I := (eI t₂).2
        rw [← hval] at hm2
        exact (Finset.mem_sdiff.mp (eDiff s₁).2).2 hm2
      | inr s₂ =>
        rw [ha, hb] at hval
        exact congrArg Sum.inr (eDiff.injective (Subtype.ext hval))
  have hsub_li : LinearIndependent ℚ (AQ.submatrix (rowFn ∘ τ.symm) id).row := by
    have hrow_eq : (AQ.submatrix (rowFn ∘ τ.symm) id).row =
        (fun j : J ↦ AQ.row j.1) ∘ toJ := by
      ext idx c
      simp [Matrix.row, htoJ_val]
    rw [hrow_eq]
    exact hJ_li.comp toJ htoJ_inj
  have hdetQ_ne : (AQ.submatrix (rowFn ∘ τ.symm) id).det ≠ 0 :=
    det_ne_zero_of_linearIndependent_rows hsub_li
  have hdetZ_ne : (A.submatrix (rowFn ∘ τ.symm) id).det ≠ 0 := by
    intro h0
    apply hdetQ_ne
    have hcast : (AQ.submatrix (rowFn ∘ τ.symm) id).det =
        ((A.submatrix (rowFn ∘ τ.symm) id).det : ℚ) := by
      have hsub : AQ.submatrix (rowFn ∘ τ.symm) id =
          (A.submatrix (rowFn ∘ τ.symm) id).map (Int.castRingHom ℚ) := by ext i j; rfl
      rw [hsub]
      exact ((Int.castRingHom ℚ).map_det (A.submatrix (rowFn ∘ τ.symm) id)).symm
    rw [hcast, h0, Int.cast_zero]
  have hpos : 1 ≤ (A.submatrix (rowFn ∘ τ.symm) id).det.natAbs :=
    Nat.succ_le_of_lt (Int.natAbs_pos.mpr hdetZ_ne)
  have hsup : (A.submatrix (rowFn ∘ τ.symm) id).det.natAbs ≤ subspaceMaxDet A I := by
    rw [subspaceMaxDet_def]
    simp only [hcard, ↓reduceDIte]
    exact Finset.le_sup (s := (Finset.univ : Finset (Fin (n - I.card) → Fin m)))
      (f := fun rJ' ↦
        let eI' : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
        let rowFn' : Fin I.card ⊕ Fin (n - I.card) → Fin m := Sum.elim (fun k ↦ (eI' k).1) rJ'
        (A.submatrix (rowFn' ∘ (finSumFinEquiv.trans (finCongr hcard)).symm) id).det.natAbs)
      (Finset.mem_univ rJ)
  exact le_trans hpos hsup

/-- **Theorem `\label{thm_vertices_integer_hull}`**: if `A : Matrix (Fin m) (Fin n) ℤ` is
`Δ`-modular, `b : Fin m → ℤ`, and `P = {x ∈ ℝ^n | A x ≤ b}`, then every vertex `y` of
`integerHull P` lies on a polyhedral face `F` of `P` of dimension at most `Δ - 1`. -/
theorem thm_vertices_integer_hull {m n Δ : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} (hA : IsDeltaModular Δ A) (b : Fin m → ℤ) :
    let P := (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))
    ∀ y ∈ Set.extremePoints ℝ (integerHull P),
      ∃ F : Set (Fin n → ℝ),
        TauCeti.IsPolyhedralFace P F ∧ y ∈ F ∧
          Module.finrank ℝ (vectorSpan ℝ F) ≤ Δ - 1 := by
  intro P y hy_ext
  let AR : Matrix (Fin m) (Fin n) ℝ := A.map (Int.cast : ℤ → ℝ)
  let AQ : Matrix (Fin m) (Fin n) ℚ := A.map (Int.cast : ℤ → ℚ)
  let bR : Fin m → ℝ := fun i ↦ (b i : ℝ)
  have hy_mem : y ∈ P ∩ intPoints (Fin n) := by
    rw [integerHull_def] at hy_ext
    exact extremePoints_convexHull_subset hy_ext
  rcases hy_mem with ⟨hyP, ⟨yZ, hyZ⟩⟩
  have hy_eq : ∀ j : Fin n, y j = (yZ j : ℝ) := fun j ↦ by
    rw [← hyZ]
    rfl
  have hmul_y : ∀ i : Fin m, (AR *ᵥ y) i = ((A *ᵥ yZ) i : ℝ) := fun i ↦ by
    simp [AR, Matrix.mulVec, dotProduct, hy_eq]
  have hyZ_le : ∀ i : Fin m, (A *ᵥ yZ) i ≤ b i := fun i ↦ by
    have h1 : (AR *ᵥ y) i ≤ bR i := hyP i
    rw [hmul_y i] at h1
    dsimp only [bR] at h1
    exact_mod_cast h1
  let K : Finset (Fin m) := Finset.univ.filter fun i ↦ (A *ᵥ yZ) i = b i
  obtain ⟨I, -, hIK, hI_li, hI_span⟩ :=
    exists_max_linearIndependent_rows AQ ∅ K (Finset.empty_subset K) linearIndependent_empty_type
  let F : Set (Fin n → ℝ) := {x ∈ P | ∀ i ∈ I, (AR *ᵥ x) i = bR i}
  have hyF : y ∈ F := by
    refine ⟨hyP, fun i hi ↦ ?_⟩
    have hiK : (A *ᵥ yZ) i = b i := (Finset.mem_filter.mp (hIK hi)).2
    rw [hmul_y i, hiK]
  -- `F` is a polyhedral face of `P`, exposed by `l(x) = ∑ i ∈ I, (AR *ᵥ x) i`.
  have hF_face : TauCeti.IsPolyhedralFace P F := by
    refine ⟨⟨y, hyF⟩, fun _ ↦ ?_⟩
    let l : StrongDual ℝ (Fin n → ℝ) :=
      ∑ i ∈ I, ∑ j : Fin n, AR i j • ContinuousLinearMap.proj j
    have hl_apply : ∀ x : Fin n → ℝ, l x = ∑ i ∈ I, (AR *ᵥ x) i := fun x ↦ by
      simp [l, Matrix.mulVec, dotProduct]
    refine ⟨l, ?_⟩
    ext x
    constructor
    · intro ⟨hxP, hxI⟩
      refine ⟨hxP, fun z hzP ↦ ?_⟩
      rw [hl_apply z, hl_apply x]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [hxI i hi]
      exact hzP i
    · intro ⟨hxP, hxMax⟩
      refine ⟨hxP, fun i hi ↦ ?_⟩
      have hge : ∑ k ∈ I, bR k ≤ ∑ k ∈ I, (AR *ᵥ x) k := by
        have hy_le := hxMax y hyP
        rw [hl_apply y, hl_apply x] at hy_le
        have hy_sum : ∑ k ∈ I, (AR *ᵥ y) k = ∑ k ∈ I, bR k :=
          Finset.sum_congr rfl fun k hk ↦ hyF.2 k hk
        linarith
      have hle_each : ∀ k ∈ I, (AR *ᵥ x) k ≤ bR k := fun k _ ↦ hxP k
      have hsum_eq : ∑ k ∈ I, (AR *ᵥ x) k = ∑ k ∈ I, bR k :=
        le_antisymm (Finset.sum_le_sum hle_each) hge
      exact (Finset.sum_eq_sum_iff_of_le hle_each).mp hsum_eq i hi
  -- Dimension bound `finrank ℝ (vectorSpan ℝ F) ≤ n - I.card`.
  let AI_Z : Matrix I (Fin n) ℤ := A.submatrix Subtype.val id
  let AI_R : Matrix I (Fin n) ℝ := AR.submatrix Subtype.val id
  have hAI_li_Z : LinearIndependent ℤ AI_Z.row := by
    rw [← Matrix.linearIndependent_rat_row_iff]
    exact hI_li
  have hAI_li_R : LinearIndependent ℝ AI_R.row := by
    have hmap : AI_R = AI_Z.map (algebraMap ℤ ℝ) := by
      ext i j; simp [AI_R, AI_Z, AR]
    rw [hmap, Matrix.linearIndependent_map_algebraMap_row_iff]
    exact hAI_li_Z
  have hspan_le_ker : vectorSpan ℝ F ≤ LinearMap.ker AI_R.mulVecLin := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    change x₁ -ᵥ x₂ ∈ LinearMap.ker AI_R.mulVecLin
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, vsub_eq_sub]
    ext i
    simp only [AI_R, Pi.zero_apply]
    change (AR *ᵥ (x₁ - x₂)) i.1 = 0
    rw [Matrix.mulVec_sub, Pi.sub_apply, hx₁.2 i.1 i.2, hx₂.2 i.1 i.2, sub_self]
  have hdim_le : Module.finrank ℝ (vectorSpan ℝ F) ≤ n - I.card := by
    calc
      Module.finrank ℝ (vectorSpan ℝ F) ≤ Module.finrank ℝ (LinearMap.ker AI_R.mulVecLin) :=
        Submodule.finrank_mono hspan_le_ker
      _ = Fintype.card (Fin n) - Fintype.card I :=
        Matrix.finrank_ker_mulVecLin_of_linearIndependent_rows hAI_li_R
      _ = n - I.card := by simp
  -- Show `n - I.card ≤ Δ - 1` by contradiction using `lemma_subspaces_to_fullrank`.
  have hnI_le : n - I.card ≤ Δ - 1 := by
    by_contra hgt
    let ΔI : ℕ := subspaceMaxDet A I
    have hΔI_pos : 1 ≤ ΔI :=
      one_le_subspaceMaxDet_of_linearIndependent (isDeltaModular_iff.mp hA).1 hI_li
    have hΔI_le : ΔI ≤ Δ := subspaceMaxDet_le_of_isDeltaModular hA I
    obtain ⟨hbdd_I, -, hsub_eq⟩ := lemma_subspaces_to_fullrank hΔI_pos
    have hnot_mem : n - I.card ∉ subspaceSvThresholdSet ΔI := by
      intro hmem
      have hle : n - I.card ≤ subspaceSvThreshold ΔI := by
        rw [subspaceSvThreshold_def]
        exact le_csSup hbdd_I hmem
      omega
    have hex : ∃ zStar : Fin n → ℤ,
        zStar ≠ 0 ∧ (∀ i ∈ I, (A *ᵥ zStar) i = 0) ∧ intVecInfNorm (A *ᵥ zStar) ≤ 1 := by
      by_contra hno
      push Not at hno
      apply hnot_mem
      rw [mem_subspaceSvThresholdSet_iff]
      exact ⟨m, n, A, I, (isDeltaModular_iff.mp hA).1, hI_li, rfl, rfl,
        fun z hz hIz ↦ by have := hno z hz hIz; omega⟩
    obtain ⟨zStar, hzStar_ne, hIzStar, hnorm_le1⟩ := hex
    -- `A_I *ᵥ zStar = 0` extends to `A_K *ᵥ zStar = 0` since `I` spans all rows in `K`.
    have hKzStar : ∀ k ∈ K, (A *ᵥ zStar) k = 0 := by
      intro k hkK
      let zQ : Fin n → ℚ := fun j ↦ (zStar j : ℚ)
      let φ : (Fin n → ℚ) →ₗ[ℚ] ℚ :=
        ∑ j : Fin n, zQ j • LinearMap.proj j
      have hφ_apply : ∀ v : Fin n → ℚ, φ v = v ⬝ᵥ zQ := fun v ↦ by
        simp [φ, LinearMap.sum_apply, dotProduct, mul_comm]
      have hspan_ker : Submodule.span ℚ (Set.range fun i : I ↦ AQ.row i.1) ≤ LinearMap.ker φ := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        change AQ.row i.1 ∈ LinearMap.ker φ
        rw [LinearMap.mem_ker, hφ_apply]
        have hdot : AQ.row i.1 ⬝ᵥ zQ = ((A *ᵥ zStar) i.1 : ℚ) := by
          simp [AQ, zQ, Matrix.row, Matrix.mulVec, dotProduct]
        rw [hdot, hIzStar i.1 i.2, Int.cast_zero]
      have hφk : φ (AQ.row k) = 0 := hspan_ker (hI_span k hkK)
      rw [hφ_apply] at hφk
      have hdot : AQ.row k ⬝ᵥ zQ = ((A *ᵥ zStar) k : ℚ) := by
        simp [AQ, zQ, Matrix.row, Matrix.mulVec, dotProduct]
      rw [hdot] at hφk
      exact_mod_cast hφk
    -- Construct `yPlus = y + zStar` and `yMinus = y - zStar` in `integerHull P`.
    let yPlus : Fin n → ℝ := fun j ↦ ((yZ j + zStar j : ℤ) : ℝ)
    let yMinus : Fin n → ℝ := fun j ↦ ((yZ j - zStar j : ℤ) : ℝ)
    have hbd_coord := intVecInfNorm_le_one_iff.mp hnorm_le1
    have hyPlus_mem : yPlus ∈ integerHull P := by
      refine inter_intPoints_subset_integerHull P ⟨?_, intCast_mem_intPoints (yZ + zStar)⟩
      intro i
      have heval : (AR *ᵥ yPlus) i = ((A *ᵥ (yZ + zStar)) i : ℝ) := by
        simp [AR, yPlus, Matrix.mulVec, dotProduct]
      rw [heval, Matrix.mulVec_add, Pi.add_apply]
      have hint : (A *ᵥ yZ) i + (A *ᵥ zStar) i ≤ b i := by
        by_cases hiK : i ∈ K
        · have h1 : (A *ᵥ yZ) i = b i := (Finset.mem_filter.mp hiK).2
          rw [h1, hKzStar i hiK, add_zero]
        · have hne : (A *ᵥ yZ) i ≠ b i := fun h ↦ hiK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hle := hyZ_le i
          have hbd := (hbd_coord i).2
          omega
      exact Int.cast_le.mpr hint
    have hyMinus_mem : yMinus ∈ integerHull P := by
      refine inter_intPoints_subset_integerHull P ⟨?_, intCast_mem_intPoints (yZ - zStar)⟩
      intro i
      have heval : (AR *ᵥ yMinus) i = ((A *ᵥ (yZ - zStar)) i : ℝ) := by
        simp [AR, yMinus, Matrix.mulVec, dotProduct]
      rw [heval, Matrix.mulVec_sub, Pi.sub_apply]
      have hint : (A *ᵥ yZ) i - (A *ᵥ zStar) i ≤ b i := by
        by_cases hiK : i ∈ K
        · have h1 : (A *ᵥ yZ) i = b i := (Finset.mem_filter.mp hiK).2
          rw [h1, hKzStar i hiK, sub_zero]
        · have hne : (A *ᵥ yZ) i ≠ b i := fun h ↦ hiK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hle := hyZ_le i
          have hbd := (hbd_coord i).1
          omega
      exact Int.cast_le.mpr hint
    have hy_seg : y ∈ openSegment ℝ yPlus yMinus := by
      refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yPlus, yMinus, hy_eq j, Int.cast_add,
        Int.cast_sub]
      ring
    have heq_y : yPlus = y ∧ yMinus = y :=
      (mem_extremePoints.mp hy_ext).2 yPlus hyPlus_mem yMinus hyMinus_mem hy_seg
    apply hzStar_ne
    ext j
    have hj := congrFun heq_y.1 j
    simp only [yPlus, hy_eq j, Int.cast_add] at hj
    have h0R : (zStar j : ℝ) = 0 := by linarith
    exact_mod_cast h0R
  exact ⟨F, hF_face, hyF, le_trans hdim_le hnI_le⟩

/-! ### Part 3: Support Bound for Standard-Form ILPs (`thm_support_bound`) -/

/-- Any nonempty finite-row half-space polyhedron contained in the nonnegative orthant
`{x : Fin n → ℝ | 0 ≤ x}` admits at least one extreme point. -/
theorem exists_extremePoint_of_nonneg_halfspacePolyhedron {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) ℝ} {d : Fin k → ℝ}
    (hne : (M.halfspacePolyhedron d).Nonempty)
    (hnonneg : ∀ x ∈ M.halfspacePolyhedron d, 0 ≤ x) :
    (Set.extremePoints ℝ (M.halfspacePolyhedron d)).Nonempty := by
  classical
  let Q : Set (Fin n → ℝ) := M.halfspacePolyhedron d
  let act : (Fin n → ℝ) → Finset (Fin k) := fun x ↦ Finset.univ.filter fun i ↦ (M *ᵥ x) i = d i
  let S : Set ℕ := {c : ℕ | ∃ x ∈ Q, (act x).card = c}
  have hS_ne : S.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hne
    exact ⟨(act x₀).card, x₀, hx₀, rfl⟩
  have hS_bdd : BddAbove S := ⟨k, by
    rintro c ⟨x, -, rfl⟩
    calc
      (act x).card ≤ (Finset.univ : Finset (Fin k)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = k := by simp⟩
  obtain ⟨v, hvQ, hv_card⟩ := Nat.sSup_mem hS_ne hS_bdd
  refine ⟨v, (Matrix.mem_extremePoints_halfspacePolyhedron_iff).mpr ⟨hvQ, ?_⟩⟩
  intro w hw_act
  by_contra hw_ne
  have hex_coord : ∃ j : Fin n, w j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hw_ne (funext hall)
  obtain ⟨j, hj⟩ := hex_coord
  let u : Fin n → ℝ := if w j < 0 then w else -w
  have huj : u j < 0 := by
    dsimp only [u]
    split_ifs with hlt
    · exact hlt
    · have hpos : 0 < w j := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hj)
      simp [hpos]
  have hu_act : ∀ i : Fin k, (M *ᵥ v) i = d i → (M *ᵥ u) i = 0 := by
    intro i hi
    dsimp only [u]
    split_ifs
    · exact hw_act i hi
    · rw [Matrix.mulVec_neg, Pi.neg_apply, hw_act i hi, neg_zero]
  let posIdx : Finset (Fin k) := Finset.univ.filter fun i ↦ 0 < (M *ᵥ u) i
  have hpos_ne : posIdx.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hle0 : ∀ i : Fin k, (M *ᵥ u) i ≤ 0 := fun i ↦ by
      by_contra hgt
      have hmem : i ∈ posIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hgt⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty i hmem
    have hvj : 0 ≤ v j := hnonneg v hvQ j
    have hneg_pos : 0 < -u j := neg_pos.mpr huj
    let t : ℝ := (v j + 1) / (-u j)
    have ht_nonneg : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hneg_pos)
    have hv_ray : v + t • u ∈ Q := by
      intro i
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : (M *ᵥ v) i ≤ d i := hvQ i
      have h2 : t * (M *ᵥ u) i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_nonneg (hle0 i)
      linarith
    have hj_nonneg : 0 ≤ (v + t • u) j := hnonneg (v + t • u) hv_ray j
    have hj_val : (v + t • u) j = -1 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, t]
      have hu0 : u j ≠ 0 := ne_of_lt huj
      have hcalc : (v j + 1) / (-u j) * u j = -(v j + 1) := by
        field_simp [hu0]
      linarith
    linarith
  let ratio : Fin k → ℝ := fun i ↦ (d i - (M *ᵥ v) i) / (M *ᵥ u) i
  obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := Finset.exists_min_image posIdx ratio hpos_ne
  have hi₀_pos : 0 < (M *ᵥ u) i₀ := (Finset.mem_filter.mp hi₀_mem).2
  have hi₀_not_act : i₀ ∉ act v := by
    intro hmem
    have heq := (Finset.mem_filter.mp hmem).2
    have h0 := hu_act i₀ heq
    linarith
  have hi₀_slack : 0 < d i₀ - (M *ᵥ v) i₀ := by
    have hle : (M *ᵥ v) i₀ ≤ d i₀ := hvQ i₀
    have hne : (M *ᵥ v) i₀ ≠ d i₀ :=
      fun h ↦ hi₀_not_act (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    linarith [lt_of_le_of_ne hle hne]
  let tStar : ℝ := ratio i₀
  have htStar_pos : 0 < tStar := div_pos hi₀_slack hi₀_pos
  let v' : Fin n → ℝ := v + tStar • u
  have hv'_Q : v' ∈ Q := by
    intro i
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi : 0 < (M *ᵥ u) i
    · have hi_mem : i ∈ posIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      have hmin := hi₀_min i hi_mem
      have hmul : tStar * (M *ᵥ u) i ≤ d i - (M *ᵥ v) i := (le_div_iff₀ hi).mp hmin
      linarith
    · have hle0 : (M *ᵥ u) i ≤ 0 := not_lt.mp hi
      have h1 : (M *ᵥ v) i ≤ d i := hvQ i
      have h2 : tStar * (M *ᵥ u) i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt htStar_pos) hle0
      linarith
  have hact_sub : act v ⊆ act v' := by
    intro i hi
    have heq : (M *ᵥ v) i = d i := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      heq, hu_act i heq, mul_zero, add_zero]
  have hi₀_act' : i₀ ∈ act v' := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hne0 : (M *ᵥ u) i₀ ≠ 0 := ne_of_gt hi₀_pos
    have hmul : tStar * (M *ᵥ u) i₀ = d i₀ - (M *ᵥ v) i₀ := by
      dsimp only [tStar, ratio]
      exact div_mul_cancel₀ _ hne0
    linarith
  have hcard_lt : (act v).card < (act v').card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hact_sub, fun heq ↦
      hi₀_not_act (heq ▸ hi₀_act')⟩)
  have hcard_le : (act v').card ≤ sSup S := le_csSup hS_bdd ⟨v', hv'_Q, rfl⟩
  omega

/-- Given a feasible bounded standard-form ILP `max {c ⬝ᵥ x | A x = b, x ≥ 0, x ∈ ℤ^n}`, the
lexicographically smallest optimal nonnegative integer solution `zStar` is an extreme point of
the integer hull of `{x ∈ ℝ^n | A x = b ∧ 0 ≤ x}`. -/
private lemma exists_optimal_extremePoint_standardILP {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ} {c : Fin n → ℝ}
    (hopt : ∃ z₀ : Fin n → ℤ, IsOptimalStandardILP A b c z₀) :
    let S : Set (Fin n → ℝ) :=
      {x | (A.map (Int.cast : ℤ → ℝ)) *ᵥ x = (fun i ↦ (b i : ℝ)) ∧ 0 ≤ x}
    ∃ zStar : Fin n → ℤ,
      IsOptimalStandardILP A b c zStar ∧
        (fun j ↦ (zStar j : ℝ)) ∈ Set.extremePoints ℝ (integerHull S) := by
  intro S
  let AR : Matrix (Fin m) (Fin n) ℝ := A.map (Int.cast : ℤ → ℝ)
  let bR : Fin m → ℝ := fun i ↦ (b i : ℝ)
  obtain ⟨z₀, hz₀⟩ := hopt
  rcases isOptimalStandardILP_iff.mp hz₀ with ⟨hz₀_eq, hz₀_nonneg, hz₀_opt⟩
  let opt : ℝ := c ⬝ᵥ fun j ↦ (z₀ j : ℝ)
  let T_opt : Set (Fin n → ℤ) :=
    {z | A *ᵥ z = b ∧ 0 ≤ z ∧ c ⬝ᵥ (fun j ↦ (z j : ℝ)) = opt}
  have hz₀_T : z₀ ∈ T_opt := ⟨hz₀_eq, hz₀_nonneg, rfl⟩
  -- Construct a lexicographically minimal `zStar ∈ T_opt` by induction on coordinate prefix.
  have hlex_prefix : ∀ k : ℕ, k ≤ n →
      ∃ zStar ∈ T_opt, ∀ t : Fin n, t.1 < k →
        ∀ z ∈ T_opt, (∀ s : Fin n, s.1 < t.1 → z s = zStar s) → zStar t ≤ z t := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨z₀, hz₀_T, fun t ht ↦ False.elim (Nat.not_lt_zero t.1 ht)⟩
    | succ k ih =>
      intro hkn
      obtain ⟨z₁, hz₁_T, hz₁_lex⟩ := ih (Nat.le_of_succ_le hkn)
      let tk : Fin n := ⟨k, hkn⟩
      let Sk : Set ℕ :=
        {a : ℕ | ∃ z ∈ T_opt, (∀ s : Fin n, s.1 < k → z s = z₁ s) ∧ (z tk).toNat = a}
      have hSk_ne : Sk.Nonempty := ⟨(z₁ tk).toNat, z₁, hz₁_T, fun _ _ ↦ rfl, rfl⟩
      obtain ⟨zStar, hzStar_T, hzStar_pre, hzStar_min⟩ := Nat.sInf_mem hSk_ne
      refine ⟨zStar, hzStar_T, fun t ht z hz_T hpre ↦ ?_⟩
      by_cases htk : t.1 < k
      · have hpre₁ : ∀ s : Fin n, s.1 < t.1 → z s = z₁ s := fun s hs ↦
          (hpre s hs).trans (hzStar_pre s (lt_trans hs htk))
        rw [hzStar_pre t htk]
        exact hz₁_lex t htk z hz_T hpre₁
      · have hteq : t = tk := Fin.ext (by dsimp only [tk]; omega)
        subst hteq
        have hpre₁ : ∀ s : Fin n, s.1 < k → z s = z₁ s := fun s hs ↦
          (hpre s hs).trans (hzStar_pre s hs)
        have hmem_Sk : (z tk).toNat ∈ Sk := ⟨z, hz_T, hpre₁, rfl⟩
        have hnat_le : (zStar tk).toNat ≤ (z tk).toNat := by
          rw [hzStar_min]
          exact Nat.sInf_le hmem_Sk
        have h1 : ((zStar tk).toNat : ℤ) = zStar tk := Int.toNat_of_nonneg (hzStar_T.2.1 tk)
        have h2 : ((z tk).toNat : ℤ) = z tk := Int.toNat_of_nonneg (hz_T.2.1 tk)
        omega
  obtain ⟨zStar, hzStar_T, hlex⟩ := hlex_prefix n le_rfl
  let zStarR : Fin n → ℝ := fun j ↦ (zStar j : ℝ)
  have hzStar_opt : IsOptimalStandardILP A b c zStar := by
    rw [isOptimalStandardILP_iff]
    refine ⟨hzStar_T.1, hzStar_T.2.1, fun x hxA hx0 ↦ ?_⟩
    rw [hzStar_T.2.2]
    exact hz₀_opt x hxA hx0
  have hzStar_S : zStarR ∈ S := by
    refine ⟨funext fun i ↦ ?_, fun j ↦ ?_⟩
    · have heval : (AR *ᵥ zStarR) i = ((A *ᵥ zStar) i : ℝ) := by
        simp [AR, zStarR, Matrix.mulVec, dotProduct]
      rw [heval, hzStar_T.1]
    · have h0 : (0 : ℤ) ≤ zStar j := hzStar_T.2.1 j
      change (0 : ℝ) ≤ (zStar j : ℝ)
      exact_mod_cast h0
  refine ⟨zStar, hzStar_opt, mem_extremePoints.mpr ⟨?_, ?_⟩⟩
  · exact inter_intPoints_subset_integerHull S ⟨hzStar_S, intCast_mem_intPoints zStar⟩
  · intro x₁ hx₁ x₂ hx₂ ⟨a, b', ha, hb', hab, hcomb⟩
    rw [integerHull_def, mem_convexHull_iff_exists_fintype] at hx₁ hx₂
    obtain ⟨ι₁, _, w₁, p₁, hw₁_nonneg, hw₁_sum, hp₁_mem, hx₁_eq⟩ := hx₁
    obtain ⟨ι₂, _, w₂, p₂, hw₂_nonneg, hw₂_sum, hp₂_mem, hx₂_eq⟩ := hx₂
    -- Extract underlying integer vectors `q₁, q₂` with `A *ᵥ q = b`, `0 ≤ q`, `c ⬝ᵥ p ≤ opt`.
    have hex₁ : ∀ i : ι₁, ∃ q : Fin n → ℤ,
        p₁ i = (fun j ↦ (q j : ℝ)) ∧ A *ᵥ q = b ∧ 0 ≤ q ∧ c ⬝ᵥ p₁ i ≤ opt := by
      intro i
      rcases hp₁_mem i with ⟨⟨hA_p, h0_p⟩, ⟨q, hq⟩⟩
      have hp_eq : p₁ i = fun j ↦ (q j : ℝ) := hq.symm
      have hAq : A *ᵥ q = b := by
        ext r
        have hr := congrFun hA_p r
        rw [hp_eq] at hr
        have heval : (AR *ᵥ fun j ↦ (q j : ℝ)) r = ((A *ᵥ q) r : ℝ) := by
          simp [AR, Matrix.mulVec, dotProduct]
        rw [heval] at hr
        exact_mod_cast hr
      have h0q : 0 ≤ q := fun j ↦ by
        have hj : (0 : ℝ) ≤ (q j : ℝ) := by simpa [hp_eq] using h0_p j
        change (0 : ℤ) ≤ q j
        exact_mod_cast hj
      exact ⟨q, hp_eq, hAq, h0q, hp_eq ▸ hz₀_opt q hAq h0q⟩
    have hex₂ : ∀ j : ι₂, ∃ q : Fin n → ℤ,
        p₂ j = (fun r ↦ (q r : ℝ)) ∧ A *ᵥ q = b ∧ 0 ≤ q ∧ c ⬝ᵥ p₂ j ≤ opt := by
      intro j
      rcases hp₂_mem j with ⟨⟨hA_p, h0_p⟩, ⟨q, hq⟩⟩
      have hp_eq : p₂ j = fun r ↦ (q r : ℝ) := hq.symm
      have hAq : A *ᵥ q = b := by
        ext r
        have hr := congrFun hA_p r
        rw [hp_eq] at hr
        have heval : (AR *ᵥ fun s ↦ (q s : ℝ)) r = ((A *ᵥ q) r : ℝ) := by
          simp [AR, Matrix.mulVec, dotProduct]
        rw [heval] at hr
        exact_mod_cast hr
      have h0q : 0 ≤ q := fun r ↦ by
        have hr : (0 : ℝ) ≤ (q r : ℝ) := by simpa [hp_eq] using h0_p r
        change (0 : ℤ) ≤ q r
        exact_mod_cast hr
      exact ⟨q, hp_eq, hAq, h0q, hp_eq ▸ hz₀_opt q hAq h0q⟩
    choose q₁ hq₁_eq hq₁_A hq₁_0 hq₁_le using hex₁
    choose q₂ hq₂_eq hq₂_A hq₂_0 hq₂_le using hex₂
    -- Every positively weighted atom lies in `T_opt`.
    have hdot_x₁ : c ⬝ᵥ x₁ = ∑ i : ι₁, w₁ i * (c ⬝ᵥ p₁ i) := by
      rw [← hx₁_eq, dotProduct_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [dotProduct_smul, smul_eq_mul]
    have hdot_x₂ : c ⬝ᵥ x₂ = ∑ j : ι₂, w₂ j * (c ⬝ᵥ p₂ j) := by
      rw [← hx₂_eq, dotProduct_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [dotProduct_smul, smul_eq_mul]
    have hsum_opt₁ : ∑ i : ι₁, w₁ i * (opt - c ⬝ᵥ p₁ i) = opt - c ⬝ᵥ x₁ := by
      rw [hdot_x₁]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw₁_sum, one_mul]
    have hsum_opt₂ : ∑ j : ι₂, w₂ j * (opt - c ⬝ᵥ p₂ j) = opt - c ⬝ᵥ x₂ := by
      rw [hdot_x₂]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw₂_sum, one_mul]
    have hnonneg_opt₁ : 0 ≤ ∑ i : ι₁, w₁ i * (opt - c ⬝ᵥ p₁ i) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw₁_nonneg i) (sub_nonneg.mpr (hq₁_le i))
    have hnonneg_opt₂ : 0 ≤ ∑ j : ι₂, w₂ j * (opt - c ⬝ᵥ p₂ j) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw₂_nonneg j) (sub_nonneg.mpr (hq₂_le j))
    have hcomb_opt : a * (c ⬝ᵥ x₁) + b' * (c ⬝ᵥ x₂) = opt := by
      have hdot := congrArg (c ⬝ᵥ ·) hcomb
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hdot
      exact hdot.trans hzStar_T.2.2
    have hgap_sum : a * (opt - c ⬝ᵥ x₁) + b' * (opt - c ⬝ᵥ x₂) = 0 := by
      calc
        a * (opt - c ⬝ᵥ x₁) + b' * (opt - c ⬝ᵥ x₂)
            = (a + b') * opt - (a * (c ⬝ᵥ x₁) + b' * (c ⬝ᵥ x₂)) := by ring
        _ = 0 := by rw [hab, one_mul, hcomb_opt, sub_self]
    have hcx₁_eq : ∑ i : ι₁, w₁ i * (opt - c ⬝ᵥ p₁ i) = 0 := by
      rw [hsum_opt₁]
      nlinarith [hgap_sum, hsum_opt₁, hsum_opt₂, hnonneg_opt₁, hnonneg_opt₂, ha, hb']
    have hcx₂_eq : ∑ j : ι₂, w₂ j * (opt - c ⬝ᵥ p₂ j) = 0 := by
      rw [hsum_opt₂]
      nlinarith [hgap_sum, hsum_opt₁, hsum_opt₂, hnonneg_opt₁, hnonneg_opt₂, ha, hb']
    have hq₁_T : ∀ i : ι₁, w₁ i ≠ 0 → q₁ i ∈ T_opt := by
      intro i hi
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i' _ ↦ mul_nonneg (hw₁_nonneg i') (sub_nonneg.mpr (hq₁_le i')))).mp
        hcx₁_eq i (Finset.mem_univ i)
      have heq : c ⬝ᵥ p₁ i = opt := by
        have h0 := (mul_eq_zero.mp hterm).resolve_left hi
        linarith
      exact ⟨hq₁_A i, hq₁_0 i, hq₁_eq i ▸ heq⟩
    have hq₂_T : ∀ j : ι₂, w₂ j ≠ 0 → q₂ j ∈ T_opt := by
      intro j hj
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j' _ ↦ mul_nonneg (hw₂_nonneg j') (sub_nonneg.mpr (hq₂_le j')))).mp
        hcx₂_eq j (Finset.mem_univ j)
      have heq : c ⬝ᵥ p₂ j = opt := by
        have h0 := (mul_eq_zero.mp hterm).resolve_left hj
        linarith
      exact ⟨hq₂_A j, hq₂_0 j, hq₂_eq j ▸ heq⟩
    -- Strong induction on coordinate `t < n` shows every positively weighted atom equals `zStar`.
    have hcoord_eq : ∀ t : ℕ, ∀ ht : t < n,
        (∀ i : ι₁, w₁ i ≠ 0 → q₁ i ⟨t, ht⟩ = zStar ⟨t, ht⟩) ∧
        (∀ j : ι₂, w₂ j ≠ 0 → q₂ j ⟨t, ht⟩ = zStar ⟨t, ht⟩) := by
      intro t
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        intro ht
        let ft : Fin n := ⟨t, ht⟩
        have hge₁ : ∀ i : ι₁, 0 ≤ w₁ i * (p₁ i ft - zStarR ft) := fun i ↦ by
          by_cases hi : w₁ i = 0
          · simp [hi]
          · have hpre : ∀ s : Fin n, s.1 < ft.1 → q₁ i s = zStar s := fun s hs ↦
              (ih s.1 hs s.2).1 i hi
            have hle_int : zStar ft ≤ q₁ i ft := hlex ft ft.2 (q₁ i) (hq₁_T i hi) hpre
            have hle_R : zStarR ft ≤ p₁ i ft := by
              rw [hq₁_eq i]
              dsimp only [zStarR]
              exact_mod_cast hle_int
            exact mul_nonneg (hw₁_nonneg i) (sub_nonneg.mpr hle_R)
        have hge₂ : ∀ j : ι₂, 0 ≤ w₂ j * (p₂ j ft - zStarR ft) := fun j ↦ by
          by_cases hj : w₂ j = 0
          · simp [hj]
          · have hpre : ∀ s : Fin n, s.1 < ft.1 → q₂ j s = zStar s := fun s hs ↦
              (ih s.1 hs s.2).2 j hj
            have hle_int : zStar ft ≤ q₂ j ft := hlex ft ft.2 (q₂ j) (hq₂_T j hj) hpre
            have hle_R : zStarR ft ≤ p₂ j ft := by
              rw [hq₂_eq j]
              dsimp only [zStarR]
              exact_mod_cast hle_int
            exact mul_nonneg (hw₂_nonneg j) (sub_nonneg.mpr hle_R)
        have hsum₁ : ∑ i : ι₁, w₁ i * (p₁ i ft - zStarR ft) = x₁ ft - zStarR ft := by
          have hx₁_ft : x₁ ft = ∑ i : ι₁, w₁ i * p₁ i ft := by
            rw [← hx₁_eq, Finset.sum_apply]
            simp [Pi.smul_apply, smul_eq_mul]
          rw [hx₁_ft]
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw₁_sum, one_mul]
        have hsum₂ : ∑ j : ι₂, w₂ j * (p₂ j ft - zStarR ft) = x₂ ft - zStarR ft := by
          have hx₂_ft : x₂ ft = ∑ j : ι₂, w₂ j * p₂ j ft := by
            rw [← hx₂_eq, Finset.sum_apply]
            simp [Pi.smul_apply, smul_eq_mul]
          rw [hx₂_ft]
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw₂_sum, one_mul]
        have hcomb_ft : a * x₁ ft + b' * x₂ ft = zStarR ft := by
          have h := congrFun hcomb ft
          simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
        have hnn₁ : 0 ≤ ∑ i : ι₁, w₁ i * (p₁ i ft - zStarR ft) :=
          Finset.sum_nonneg fun i _ ↦ hge₁ i
        have hnn₂ : 0 ≤ ∑ j : ι₂, w₂ j * (p₂ j ft - zStarR ft) :=
          Finset.sum_nonneg fun j _ ↦ hge₂ j
        have hgap_ft : a * (x₁ ft - zStarR ft) + b' * (x₂ ft - zStarR ft) = 0 := by
          calc
            a * (x₁ ft - zStarR ft) + b' * (x₂ ft - zStarR ft)
                = (a * x₁ ft + b' * x₂ ft) - (a + b') * zStarR ft := by ring
            _ = 0 := by rw [hcomb_ft, hab, one_mul, sub_self]
        have hzero₁ : ∑ i : ι₁, w₁ i * (p₁ i ft - zStarR ft) = 0 := by
          rw [hsum₁]
          nlinarith [hgap_ft, hsum₁, hsum₂, hnn₁, hnn₂, ha, hb']
        have hzero₂ : ∑ j : ι₂, w₂ j * (p₂ j ft - zStarR ft) = 0 := by
          rw [hsum₂]
          nlinarith [hgap_ft, hsum₁, hsum₂, hnn₁, hnn₂, ha, hb']
        refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
        · have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ ↦ hge₁ i')).mp
            hzero₁ i (Finset.mem_univ i)
          have heqR : p₁ i ft = zStarR ft := by
            have h0 := (mul_eq_zero.mp hterm).resolve_left hi
            linarith
          rw [hq₁_eq i] at heqR
          dsimp only [zStarR] at heqR
          exact_mod_cast heqR
        · have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ ↦ hge₂ j')).mp
            hzero₂ j (Finset.mem_univ j)
          have heqR : p₂ j ft = zStarR ft := by
            have h0 := (mul_eq_zero.mp hterm).resolve_left hj
            linarith
          rw [hq₂_eq j] at heqR
          dsimp only [zStarR] at heqR
          exact_mod_cast heqR
    constructor
    · rw [← hx₁_eq]
      calc
        ∑ i : ι₁, w₁ i • p₁ i = ∑ i : ι₁, w₁ i • zStarR := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : w₁ i = 0
          · simp [hi]
          · congr 1
            ext ft
            rw [hq₁_eq i]
            exact congrArg (Int.cast : ℤ → ℝ) ((hcoord_eq ft.1 ft.2).1 i hi)
        _ = (∑ i : ι₁, w₁ i) • zStarR := (Finset.sum_smul ..).symm
        _ = zStarR := by rw [hw₁_sum, one_smul]
    · rw [← hx₂_eq]
      calc
        ∑ j : ι₂, w₂ j • p₂ j = ∑ j : ι₂, w₂ j • zStarR := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : w₂ j = 0
          · simp [hj]
          · congr 1
            ext ft
            rw [hq₂_eq j]
            exact congrArg (Int.cast : ℤ → ℝ) ((hcoord_eq ft.1 ft.2).2 j hj)
        _ = (∑ j : ι₂, w₂ j) • zStarR := (Finset.sum_smul ..).symm
        _ = zStarR := by rw [hw₂_sum, one_smul]

/-- **Theorem `\label{thm_support_bound}`**: let `A : Matrix (Fin m) (Fin n) ℤ` be row
`Δ`-modular (`IsRowDeltaModular Δ A`), `b : Fin m → ℤ`, and `c : Fin n → ℝ`. If the standard-form
integer linear program `\eqref{ilp_standard_form}` has an optimal integer solution, then there
exists an optimal integer solution `zStar : Fin n → ℤ` with support size at most `m + Δ - 1`. -/
theorem thm_support_bound {m n Δ : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} (hA : IsRowDeltaModular Δ A)
    (b : Fin m → ℤ) (c : Fin n → ℝ)
    (hopt : ∃ z₀ : Fin n → ℤ, IsOptimalStandardILP A b c z₀) :
    ∃ zStar : Fin n → ℤ,
      IsOptimalStandardILP A b c zStar ∧ (vecSupport zStar).card ≤ m + Δ - 1 := by
  let AR : Matrix (Fin m) (Fin n) ℝ := A.map (Int.cast : ℤ → ℝ)
  let bR : Fin m → ℝ := fun i ↦ (b i : ℝ)
  let S : Set (Fin n → ℝ) := {x | AR *ᵥ x = bR ∧ 0 ≤ x}
  -- Step 1: Extract an optimal integer vertex `zStar` of `integerHull S`.
  obtain ⟨zStar, hzStar_opt, hv_ext_S⟩ := exists_optimal_extremePoint_standardILP hopt
  rcases isOptimalStandardILP_iff.mp hzStar_opt with ⟨hzStar_A, hzStar_nonneg, _⟩
  let zStarR : Fin n → ℝ := fun j ↦ (zStar j : ℝ)
  let v : Fin n → ℝ := zStarR
  have hv_eq_zStarR : v = zStarR := rfl
  have hvA : AR *ᵥ v = bR := by
    ext i
    have heval : (AR *ᵥ zStarR) i = ((A *ᵥ zStar) i : ℝ) := by
      simp [AR, zStarR, Matrix.mulVec, dotProduct]
    rw [hv_eq_zStarR, heval, hzStar_A]
  -- Step 2: Construct an orthogonal lattice basis `W` of `ker(A) ∩ ℤ^n`.
  have hA_full : HasFullColRank Aᵀ := (isDeltaModular_iff.mp (isRowDeltaModular_iff.mp hA)).1
  have hmn : m ≤ n := hA_full.le_rows
  obtain ⟨W, _, _, _, _, hker_real, hWR_inj, hW_mod_imp⟩ := exists_orthogonal_lattice_basis hA_full
  let δ : ℕ := Δ / fullRankRowSubdetGcd A
  obtain ⟨_, hδ_pos, hδ_le, hW_mod⟩ := hW_mod_imp Δ hA
  let WR : Matrix (Fin n) (Fin (n - m)) ℝ := W.map (Int.cast : ℤ → ℝ)
  let P_W : Set (Fin (n - m) → ℝ) := WR.halfspacePolyhedron zStarR
  -- Step 3: Show `0 ∈ Set.extremePoints ℝ (integerHull P_W)` via `y ↦ zStarR - WR *ᵥ y`.
  let φ : (Fin (n - m) → ℝ) → (Fin n → ℝ) := fun y ↦ zStarR - WR *ᵥ y
  have hφ_inj : Function.Injective φ := fun y₁ y₂ h ↦ by
    have hsub : WR *ᵥ y₁ = WR *ᵥ y₂ := by
      ext i
      have hi := congrFun h i
      simp only [φ, Pi.sub_apply] at hi
      linarith
    exact hWR_inj hsub
  have hφ_mem_hull : ∀ y ∈ integerHull P_W, φ y ∈ integerHull S := by
    have hconv_pre : Convex ℝ (φ ⁻¹' integerHull S) := by
      intro y₁ hy₁ y₂ hy₂ a b ha hb hab
      change φ (a • y₁ + b • y₂) ∈ integerHull S
      have haff : φ (a • y₁ + b • y₂) = a • φ y₁ + b • φ y₂ := by
        ext i
        simp only [φ, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.sub_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        calc
          zStarR i - (a * (WR *ᵥ y₁) i + b * (WR *ᵥ y₂) i)
              = (a + b) * zStarR i - (a * (WR *ᵥ y₁) i + b * (WR *ᵥ y₂) i) := by rw [hab, one_mul]
          _ = a * (zStarR i - (WR *ᵥ y₁) i) + b * (zStarR i - (WR *ᵥ y₂) i) := by ring
      rw [haff]
      exact convex_integerHull S hy₁ hy₂ ha hb hab
    have hsub_pre : P_W ∩ intPoints (Fin (n - m)) ⊆ φ ⁻¹' integerHull S := by
      rintro y ⟨hyPW, ⟨yZ, rfl⟩⟩
      change φ (Pi.intCastAddMonoidHom (Fin (n - m)) yZ) ∈ integerHull S
      refine inter_intPoints_subset_integerHull S ⟨⟨?_, ?_⟩, ?_⟩
      · have hker0 : AR *ᵥ (WR *ᵥ Pi.intCastAddMonoidHom (Fin (n - m)) yZ) = 0 :=
          (hker_real _).mpr ⟨Pi.intCastAddMonoidHom (Fin (n - m)) yZ, rfl⟩
        rw [Matrix.mulVec_sub, hker0, sub_zero, ← hv_eq_zStarR, hvA]
      · intro i
        have hi := hyPW i
        simp only [φ, Pi.sub_apply, Pi.zero_apply]
        linarith
      · refine ⟨zStar - W *ᵥ yZ, funext fun i ↦ ?_⟩
        simp [φ, zStarR, WR, Matrix.mulVec, dotProduct]
    intro y hy
    rw [integerHull_def] at hy
    exact convexHull_min hsub_pre hconv_pre hy
  have h0_ext : (0 : Fin (n - m) → ℝ) ∈ Set.extremePoints ℝ (integerHull P_W) := by
    rw [mem_extremePoints]
    refine ⟨?_, ?_⟩
    · refine inter_intPoints_subset_integerHull P_W ⟨?_, zero_mem_intPoints⟩
      intro i
      rw [Matrix.mulVec_zero, Pi.zero_apply]
      have h0 : (0 : ℤ) ≤ zStar i := hzStar_nonneg i
      change (0 : ℝ) ≤ (zStar i : ℝ)
      exact_mod_cast h0
    · intro y₁ hy₁ y₂ hy₂ ⟨a, b, ha, hb, hab, hcomb⟩
      have hφ0 : φ 0 = v := by
        simp [φ, hv_eq_zStarR]
      have hseg : v ∈ openSegment ℝ (φ y₁) (φ y₂) := by
        refine ⟨a, b, ha, hb, hab, ?_⟩
        calc
          a • φ y₁ + b • φ y₂ = φ (a • y₁ + b • y₂) := by
            ext i
            simp only [φ, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.sub_apply, Pi.add_apply,
              Pi.smul_apply, smul_eq_mul]
            calc
              a * (zStarR i - (WR *ᵥ y₁) i) + b * (zStarR i - (WR *ᵥ y₂) i)
                  = (a + b) * zStarR i - (a * (WR *ᵥ y₁) i + b * (WR *ᵥ y₂) i) := by ring
              _ = zStarR i - (a * (WR *ᵥ y₁) i + b * (WR *ᵥ y₂) i) := by rw [hab, one_mul]
          _ = φ 0 := by rw [hcomb]
          _ = v := hφ0
      have hpair := (mem_extremePoints.mp hv_ext_S).2
        (φ y₁) (hφ_mem_hull y₁ hy₁) (φ y₂) (hφ_mem_hull y₂ hy₂) hseg
      exact ⟨hφ_inj (hpair.1.trans hφ0.symm), hφ_inj (hpair.2.trans hφ0.symm)⟩
  -- Step 4: Apply `thm_vertices_integer_hull` to `W` and `zStar` at `0`.
  obtain ⟨F, hF_face, h0F, hF_dim⟩ := thm_vertices_integer_hull hW_mod zStar 0 h0_ext
  -- Step 5: Bound `|supp(zStar)|` via `ker(W_I) ≤ vectorSpan ℝ F` and rank-nullity.
  let I : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ zStar i = 0
  let WR_I : Matrix I (Fin (n - m)) ℝ := WR.submatrix Subtype.val id
  have hker_le : LinearMap.ker WR_I.mulVecLin ≤ vectorSpan ℝ F := by
    intro w hw
    have hw_zero : ∀ i : Fin n, zStar i = 0 → (WR *ᵥ w) i = 0 := fun i hi ↦ by
      have h1 :=
        congrFun (LinearMap.mem_ker.mp hw) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      simpa [WR_I, Matrix.mulVec, dotProduct] using h1
    obtain ⟨l, hF_eq⟩ := hF_face.isExposed ⟨0, h0F⟩
    let Mv : ℝ := ∑ i : Fin n, |(WR *ᵥ w) i|
    have hMv_nonneg : 0 ≤ Mv := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    let ε : ℝ := 1 / (Mv + 1)
    have hε_pos : 0 < ε := by positivity
    have hε_mem_PW : ∀ s : ℝ, |s| ≤ ε → s • w ∈ P_W := by
      intro s hs i
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hi0 : zStar i = 0
      · rw [hw_zero i hi0, mul_zero]
        simp [zStarR, hi0]
      · have hz_ge1 : (1 : ℝ) ≤ zStarR i := by
          have hz_ge0 : (0 : ℤ) ≤ zStar i := hzStar_nonneg i
          have hz_int : (1 : ℤ) ≤ zStar i := by omega
          dsimp only [zStarR]
          exact_mod_cast hz_int
        have habs_le : |(WR *ᵥ w) i| ≤ Mv :=
          Finset.single_le_sum (f := fun j : Fin n ↦ |(WR *ᵥ w) j|) (fun j _ ↦ abs_nonneg _)
            (Finset.mem_univ i)
        have hprod_le : s * (WR *ᵥ w) i ≤ 1 := by
          calc
            s * (WR *ᵥ w) i ≤ |s * (WR *ᵥ w) i| := le_abs_self _
            _ = |s| * |(WR *ᵥ w) i| := abs_mul s _
            _ ≤ ε * Mv := mul_le_mul hs habs_le (abs_nonneg _) (le_of_lt hε_pos)
            _ = Mv / (Mv + 1) := by dsimp only [ε]; ring
            _ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        linarith
    have hpos_PW : ε • w ∈ P_W := hε_mem_PW ε (by rw [abs_of_pos hε_pos])
    have hneg_PW : (-ε) • w ∈ P_W := hε_mem_PW (-ε) (by rw [abs_neg, abs_of_pos hε_pos])
    have h0_max : ∀ x ∈ P_W, l x ≤ 0 := by
      have h0_mem : (0 : Fin (n - m) → ℝ) ∈ {x ∈ P_W | ∀ y ∈ P_W, l y ≤ l x} := by
        rwa [← hF_eq]
      intro x hx
      simpa using h0_mem.2 x hx
    have h1 : ε * l w ≤ 0 := by simpa using h0_max (ε • w) hpos_PW
    have h2 : (-ε) * l w ≤ 0 := by simpa using h0_max ((-ε) • w) hneg_PW
    have hlw0 : l w = 0 := by nlinarith
    have hεw_F : ε • w ∈ F := by
      rw [hF_eq]
      refine ⟨hpos_PW, fun x hx ↦ ?_⟩
      simpa [hlw0] using h0_max x hx
    have hvsub : ε • w ∈ vectorSpan ℝ F := by
      simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hεw_F h0F
    have hsmul : ε⁻¹ • (ε • w) ∈ vectorSpan ℝ F := Submodule.smul_mem _ _ hvsub
    rwa [inv_smul_smul₀ (ne_of_gt hε_pos)] at hsmul
  have hrn := LinearMap.finrank_range_add_finrank_ker WR_I.mulVecLin
  have hrange_le : Module.finrank ℝ (LinearMap.range WR_I.mulVecLin) ≤ I.card := by
    calc
      Module.finrank ℝ (LinearMap.range WR_I.mulVecLin) ≤ Module.finrank ℝ (I → ℝ) :=
        Submodule.finrank_le _
      _ = I.card := by simp
  have hker_dim : Module.finrank ℝ (LinearMap.ker WR_I.mulVecLin) ≤ Δ - 1 :=
    le_trans (Submodule.finrank_mono hker_le) (le_trans hF_dim (by omega))
  have hfin_dom : Module.finrank ℝ (Fin (n - m) → ℝ) = n - m := by simp
  have hpart : (vecSupport zStar).card + I.card = n := by
    rw [vecSupport_def]
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i : Fin n ↦ zStar i = 0)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    have hcomm : (Finset.univ.filter fun i : Fin n ↦ zStar i ≠ 0).card + I.card = n := by
      dsimp only [I]
      simpa [Ne, add_comm] using h
    exact hcomm
  refine ⟨zStar, hzStar_opt, ?_⟩
  omega

/-- Concrete non-degenerate joint-hypothesis witness for Theorems
`\label{thm_vertices_integer_hull}` and `\label{thm_support_bound}` (together with
`exists_extremePoint_of_nonneg_halfspacePolyhedron`) on non-diagonal `Δ = 2` integer data. -/
theorem nondegenerate_polyhedral_witness :
    let A : Matrix (Fin 3) (Fin 2) ℤ := Matrix.of ![![2, 1], ![-1, 0], ![0, -1]]
    let b : Fin 3 → ℤ := ![2, 0, 0]
    let P : Set (Fin 2 → ℝ) := (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))
    let c : Fin 3 → ℝ := ![1, 1, 1]
    IsDeltaModular 2 A ∧
      (∀ x ∈ P, 0 ≤ x) ∧
      (0 : Fin 2 → ℝ) ∈ Set.extremePoints ℝ (integerHull P) ∧
      (∃ F : Set (Fin 2 → ℝ),
        TauCeti.IsPolyhedralFace P F ∧ (0 : Fin 2 → ℝ) ∈ F ∧
          Module.finrank ℝ (vectorSpan ℝ F) ≤ 1) ∧
      (Set.extremePoints ℝ P).Nonempty ∧
      IsRowDeltaModular 2 (sparsityLowerMatrix 2) ∧
      (∃ zStar : Fin 3 → ℤ,
        IsOptimalStandardILP (sparsityLowerMatrix 2) (sparsityLowerRhs 2) c zStar ∧
          (vecSupport zStar).card ≤ 2 + 2 - 1) := by
  intro A b P c
  have hA_mod : IsDeltaModular 2 A := by
    rw [isDeltaModular_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [hasFullColRank_iff_mulVec_injective]
      intro z₁ z₂ hEq
      have h1 : -z₁ 0 = -z₂ 0 := by
        simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hEq 1
      have h2 : -z₁ 1 = -z₂ 1 := by
        simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hEq 2
      ext j
      rcases j with ⟨_ | _ | _, hj⟩
      · exact neg_inj.mp h1
      · exact neg_inj.mp h2
      · omega
    · intro r
      rw [Matrix.det_fin_two]
      simp only [Matrix.submatrix_apply, id_eq]
      exact (by decide : ∀ i j : Fin 3, (A i 0 * A j 1 - A i 1 * A j 0).natAbs ≤ 2) (r 0) (r 1)
    · refine ⟨![0, 2], ?_⟩
      rw [Matrix.det_fin_two]
      decide
  have hP_nonneg : ∀ x ∈ P, 0 ≤ x := by
    intro x hx j
    rw [Matrix.mem_halfspacePolyhedron_iff] at hx
    rcases j with ⟨_ | _ | _, hj⟩
    · have h1 := hx 1
      simpa [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
    · have h2 := hx 2
      simpa [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h2
    · omega
  have h0P : (0 : Fin 2 → ℝ) ∈ P := by
    rw [Matrix.mem_halfspacePolyhedron_iff]
    intro i
    rw [Matrix.mulVec_zero, Pi.zero_apply]
    change (0 : ℝ) ≤ (b i : ℝ)
    exact_mod_cast (by decide : ∀ k : Fin 3, (0 : ℤ) ≤ b k) i
  have h0_ext : (0 : Fin 2 → ℝ) ∈ Set.extremePoints ℝ (integerHull P) := by
    rw [mem_extremePoints]
    refine ⟨inter_intPoints_subset_integerHull P ⟨h0P, zero_mem_intPoints⟩, ?_⟩
    intro x₁ hx₁ x₂ hx₂ ⟨a, b', ha, hb', _, hcomb⟩
    have hsub : integerHull P ⊆ P :=
      integerHull_subset_of_convex (Matrix.convex_halfspacePolyhedron _ _)
    have hx₁_nn := hP_nonneg x₁ (hsub hx₁)
    have hx₂_nn := hP_nonneg x₂ (hsub hx₂)
    constructor <;>
    · ext j
      have hhj := congrFun hcomb j
      have h1 : 0 ≤ x₁ j := hx₁_nn j
      have h2 : 0 ≤ x₂ j := hx₂_nn j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hhj ⊢
      nlinarith
  have hface := thm_vertices_integer_hull hA_mod b 0 h0_ext
  have hP_ext := exists_extremePoint_of_nonneg_halfspacePolyhedron ⟨0, h0P⟩ hP_nonneg
  have hrow : IsRowDeltaModular 2 (sparsityLowerMatrix 2) :=
    (isTotallyDeltaModular_iff.mp (sparsityLowerMatrix_isTotallyDeltaModular (by decide : 1 ≤ 2))).1
  have hmul_ones : sparsityLowerMatrix 2 *ᵥ (fun _ ↦ (1 : ℤ)) = sparsityLowerRhs 2 := by
    rw [sparsityLowerMatrix_def, sparsityLowerRhs_def]
    decide
  have hopt_ones : ∃ z₀ : Fin 3 → ℤ,
      IsOptimalStandardILP (sparsityLowerMatrix 2) (sparsityLowerRhs 2) c z₀ := by
    refine ⟨fun _ ↦ 1, isOptimalStandardILP_iff.mpr ⟨hmul_ones, fun _ ↦ zero_le_one, ?_⟩⟩
    intro x hxA hx0
    rw [sparsityLowerMatrix_unique_nonneg_int_sol (by decide : 1 ≤ 2) hxA hx0]
  have hsupp := thm_support_bound hrow (sparsityLowerRhs 2) c hopt_ones
  exact ⟨hA_mod, hP_nonneg, h0_ext, hface, hP_ext, hrow, hsupp⟩

end Papers.arxiv_2508_02249

