module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernesto Vallejo, Pedro David Sánchez
   Salazar, "On the computation of Kronecker coefficients I: column-row polytopes",
   arXiv:2510.16278, https://arxiv.org/abs/2510.16278. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Geometry.Convex.RegularPolytope
public import Papers.arxiv_2510_16278.Defs
public import Papers.arxiv_2510_16278.JacobiTrudiPairing
public import Papers.arxiv_2510_16278.PolytopeDimBounds

import Mathlib.Analysis.Convex.Exposed
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Papers.arxiv_2510_16278.Cones
import Papers.arxiv_2510_16278.GeometricCancellation
import Papers.arxiv_2510_16278.ReducedInequalities

/-!
# Dimension Reduction and Face Formulas for Kronecker Coefficients

Formalization of face characterizations, strict dimension drop $d - 1$, alternating face formula
`\label{teor:kron-eficiente}`, and Baldoni–Vergne remarks from
Section 9 (`computing_kronecker_2.tex`, `arXiv:2510.16278`) under standard Lean axioms.

## Source correspondence
`computing_kronecker_2.tex` (`arXiv:2510.16278`):
* `\label{teor:kron-eficiente}` & `\label{ecua:crdif-pq}`: `isFace_face*`, `freeDiffSubspace`,
  `finrank_freeDiffSubspace_le`, `diffWitness`, `diffWitnessOne`, `affineDim_face*_le`,
  `facesPlusFinset`, `facesMinusFinset`, `spechtKroneckerCoeff_eq_sum_faces_diff`.
* `\label{ecua:dimension balver}` & remarks: `dimBound_sub_one_eq`, `baldoniVergneBound`,
  `dimBound_sub_one_eq_baldoniVergneBound_two`, `dimBound_three_six_three_sub_one`.

## Formalization Notes
None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2510_16278

/-! ### Faces of the column-row polytope -/

section PolytopeFaces

private def entryLinear (p q r : ℕ) (k : Fin r) (i : Fin p) (j : Fin q) :
    Tensor3 p q r ℝ →ₗ[ℝ] ℝ where
  toFun X := X k i j; map_add' _ _ := rfl; map_smul' _ _ := rfl

private lemma entryLinear_apply (p q r : ℕ) (k : Fin r) (i : Fin p) (j : Fin q)
    (X : Tensor3 p q r ℝ) : entryLinear p q r k i j X = X k i j := rfl

private def diagEntryLinear (p q r j : ℕ) : Tensor3 p q r ℝ →ₗ[ℝ] ℝ :=
  if h : 0 < r ∧ j < p ∧ j < q then
    entryLinear p q r ⟨0, h.1⟩ ⟨0, Nat.zero_lt_of_lt h.2.1⟩ ⟨j, h.2.2⟩ else 0

private lemma diagEntryLinear_apply (p q r j : ℕ) (X : Tensor3 p q r ℝ) :
    diagEntryLinear p q r j X = diagEntry X j := by
  rw [diagEntryLinear, diagEntry_def]; split_ifs <;> rfl

private def reducedColSumLinear (p q r j t : ℕ) : Tensor3 p q r ℝ →ₗ[ℝ] ℝ :=
  if h : 0 < p ∧ j < q then ∑ u ∈ Finset.range t, if hu : 1 + u / p < r then
    entryLinear p q r ⟨1 + u / p, hu⟩ ⟨p - 1 - u % p, by omega⟩ ⟨j, h.2⟩ else 0 else 0

private lemma reducedColSumLinear_apply (p q r j t : ℕ) (X : Tensor3 p q r ℝ) :
    reducedColSumLinear p q r j t X = reducedColSum X j t := by
  rw [reducedColSumLinear, reducedColSum_def]; split_ifs
  · simp only [LinearMap.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
  · rfl

private def reducedRowSumLinear (p q r i s : ℕ) : Tensor3 p q r ℝ →ₗ[ℝ] ℝ :=
  if h : 0 < q ∧ i < p then ∑ v ∈ Finset.range s, if hv : 1 + v / q < r then
    entryLinear p q r ⟨1 + v / q, hv⟩ ⟨i, h.2⟩ ⟨q - 1 - v % q, by omega⟩ else 0 else 0

private lemma reducedRowSumLinear_apply (p q r i s : ℕ) (X : Tensor3 p q r ℝ) :
    reducedRowSumLinear p q r i s X = reducedRowSum X i s := by
  rw [reducedRowSumLinear, reducedRowSum_def]; split_ifs
  · simp only [LinearMap.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
  · rfl

private lemma isFace_crPolytope_of_linear_nonneg {n r : ℕ} {lam mu : n.Partition}
    {tau : Fin r → ℕ} (L : Tensor3 lam.parts.card mu.parts.card r ℝ →ₗ[ℝ] ℝ)
    (hnonneg : ∀ X ∈ crPolytope lam mu tau, 0 ≤ L X) :
    Convex.IsFace (crPolytope lam mu tau) {X ∈ crPolytope lam mu tau | L X = 0} := by
  rw [Convex.isFace_iff]; rintro ⟨X₀, hX₀P, hX₀L⟩
  refine ⟨⟨-L, L.continuous_of_finiteDimensional.neg⟩, ?_⟩
  ext Y; simp only [Set.mem_ofPred_eq, ContinuousLinearMap.coe_mk', LinearMap.neg_apply]
  exact ⟨fun ⟨hYP, _⟩ ↦ ⟨hYP, fun Z hZP ↦ by linarith [hnonneg Z hZP]⟩,
    fun ⟨hYP, hmax⟩ ↦ ⟨hYP, le_antisymm (by linarith [hmax X₀ hX₀P]) (hnonneg Y hYP)⟩⟩

/-- Every subset `faceP1 lam mu tau i` is an exposed face of `crPolytope lam mu tau`. -/
theorem isFace_faceP1 {n r : ℕ} (lam mu : n.Partition) (tau : Fin r → ℕ)
    (i : Fin lam.parts.card) : Convex.IsFace (crPolytope lam mu tau) (faceP1 lam mu tau i) := by
  rw [show faceP1 lam mu tau i = {X ∈ crPolytope lam mu tau |
      diagEntryLinear lam.parts.card mu.parts.card r i.1 X = 0} by
    ext X; simp only [mem_faceP1_iff, Set.mem_ofPred_eq, diagEntryLinear_apply]]
  refine isFace_crPolytope_of_linear_nonneg _ fun X hX ↦ ?_
  rw [diagEntryLinear_apply, diagEntry_def]; split_ifs
  · exact (mem_crCone_iff.mp (mem_crPolytope_iff.mp hX).2).1 _ _ _
  · exact le_rfl

/-- Every subset `faceP2 lam mu tau i j` is an exposed face of `crPolytope lam mu tau`. -/
theorem isFace_faceP2 {n r : ℕ} (lam mu : n.Partition) (tau : Fin r → ℕ)
    (i j : Fin lam.parts.card) : Convex.IsFace (crPolytope lam mu tau) (faceP2 lam mu tau i j) := by
  by_cases h : 1 < r ∧ j.1 < mu.parts.card
  · rw [show faceP2 lam mu tau i j = {X ∈ crPolytope lam mu tau |
        entryLinear lam.parts.card mu.parts.card r ⟨1, h.1⟩ i ⟨j.1, h.2⟩ X = 0} by
      ext X; simp only [mem_faceP2_iff, Set.mem_ofPred_eq, entryLinear_apply]
      exact ⟨fun ⟨hX, _, _, h0⟩ ↦ ⟨hX, h0⟩, fun ⟨hX, h0⟩ ↦ ⟨hX, h.1, h.2, h0⟩⟩]
    exact isFace_crPolytope_of_linear_nonneg _
      fun X hX ↦ (mem_crCone_iff.mp (mem_crPolytope_iff.mp hX).2).1 _ _ _
  · rw [show faceP2 lam mu tau i j = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun _ hX ↦
      h ⟨(mem_faceP2_iff.mp hX).2.choose, (mem_faceP2_iff.mp hX).2.choose_spec.choose⟩]
    exact Convex.isFace_empty _

/-- When `lam.parts.card ≤ mu.parts.card`, every `faceC lam mu tau j t` is an exposed face
of `crPolytope lam mu tau`. -/
theorem isFace_faceC {n r : ℕ} {lam mu : n.Partition} (hpq : lam.parts.card ≤ mu.parts.card)
    (tau : Fin r → ℕ) (j t : ℕ) :
    Convex.IsFace (crPolytope lam mu tau) (faceC lam mu tau j t) := by
  by_cases h : 1 < r ∧ j < lam.parts.card ∧ j + 1 < mu.parts.card ∧ 1 ≤ t ∧ t ≤ lam.parts.card
  · let L := diagEntryLinear lam.parts.card mu.parts.card r j +
      reducedColSumLinear lam.parts.card mu.parts.card r j (t - 1) -
      reducedColSumLinear lam.parts.card mu.parts.card r (j + 1) t
    rw [show faceC lam mu tau j t = {X ∈ crPolytope lam mu tau | L X = 0} by
      ext X; simp only [mem_faceC_iff, Set.mem_ofPred_eq, L, LinearMap.sub_apply,
        LinearMap.add_apply, diagEntryLinear_apply, reducedColSumLinear_apply, sub_eq_zero]
      exact ⟨fun ⟨hX, _, _, _, _, _, he⟩ ↦ ⟨hX, he⟩,
        fun ⟨hX, he⟩ ↦ ⟨hX, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, he⟩⟩]
    refine isFace_crPolytope_of_linear_nonneg L fun X hX ↦ ?_
    have hc := holdsColIneqC_iff.mp (holdsColIneqC_of_mem_crCone hpq (by omega)
      (mem_crPolytope_iff.mp hX).2 h.2.2.1 h.2.2.2.1
      (h.2.2.2.2.trans (Nat.le_mul_of_pos_right _ (by omega))))
    simp only [L, LinearMap.sub_apply, LinearMap.add_apply, diagEntryLinear_apply,
      reducedColSumLinear_apply]; linarith
  · rw [show faceC lam mu tau j t = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun _ hX ↦ by
      rcases (mem_faceC_iff.mp hX).2 with ⟨h1, h2, h3, h4, h5, _⟩; exact h ⟨h1, h2, h3, h4, h5⟩]
    exact Convex.isFace_empty _

/-- When `lam.parts.card ≤ mu.parts.card`, every `faceR lam mu tau i s` is an exposed face
of `crPolytope lam mu tau`. -/
theorem isFace_faceR {n r : ℕ} {lam mu : n.Partition} (hpq : lam.parts.card ≤ mu.parts.card)
    (tau : Fin r → ℕ) (i s : ℕ) :
    Convex.IsFace (crPolytope lam mu tau) (faceR lam mu tau i s) := by
  by_cases h : 1 < r ∧ i + 1 < lam.parts.card ∧ 1 ≤ s ∧ s ≤ mu.parts.card
  · let L := diagEntryLinear lam.parts.card mu.parts.card r i +
      reducedRowSumLinear lam.parts.card mu.parts.card r i (s - 1) -
      reducedRowSumLinear lam.parts.card mu.parts.card r (i + 1) s
    rw [show faceR lam mu tau i s = {X ∈ crPolytope lam mu tau | L X = 0} by
      ext X; simp only [mem_faceR_iff, Set.mem_ofPred_eq, L, LinearMap.sub_apply,
        LinearMap.add_apply, diagEntryLinear_apply, reducedRowSumLinear_apply, sub_eq_zero]
      exact ⟨fun ⟨hX, _, _, _, _, he⟩ ↦ ⟨hX, he⟩,
        fun ⟨hX, he⟩ ↦ ⟨hX, h.1, h.2.1, h.2.2.1, h.2.2.2, he⟩⟩]
    refine isFace_crPolytope_of_linear_nonneg L fun X hX ↦ ?_
    have hr := holdsRowIneqR_iff.mp (holdsRowIneqR_of_mem_crCone hpq (by omega)
      (mem_crPolytope_iff.mp hX).2 h.2.1 h.2.2.1
      (h.2.2.2.trans (Nat.le_mul_of_pos_right _ (by omega))))
    simp only [L, LinearMap.sub_apply, LinearMap.add_apply, diagEntryLinear_apply,
      reducedRowSumLinear_apply]; linarith
  · rw [show faceR lam mu tau i s = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun _ hX ↦ by
      rcases (mem_faceR_iff.mp hX).2 with ⟨h1, h2, h3, h4, _⟩; exact h ⟨h1, h2, h3, h4⟩]
    exact Convex.isFace_empty _

end PolytopeFaces

/-! ### Difference subspace `freeDiffSubspace` and dimension upper bound -/

section FreeDiffSubspace

private lemma isAntiDiagConstMatrix_zero (p q : ℕ) :
    IsAntiDiagConstMatrix (0 : Matrix (Fin p) (Fin q) ℝ) :=
  isAntiDiagConstMatrix_iff.mpr ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl⟩

private lemma isAntiDiagConstMatrix_add {p q : ℕ} {A B : Matrix (Fin p) (Fin q) ℝ}
    (hA : IsAntiDiagConstMatrix A) (hB : IsAntiDiagConstMatrix B) :
    IsAntiDiagConstMatrix (A + B) := by
  rw [isAntiDiagConstMatrix_iff] at hA hB ⊢
  exact ⟨fun i j h ↦ by simp [hA.1 i j h, hB.1 i j h],
    fun i₁ i₂ j₁ j₂ hs h ↦ by simp [hA.2 i₁ i₂ j₁ j₂ hs h, hB.2 i₁ i₂ j₁ j₂ hs h]⟩

private lemma isAntiDiagConstMatrix_smul {p q : ℕ} (c : ℝ) {A : Matrix (Fin p) (Fin q) ℝ}
    (hA : IsAntiDiagConstMatrix A) : IsAntiDiagConstMatrix (c • A) := by
  rw [isAntiDiagConstMatrix_iff] at hA ⊢
  exact ⟨fun i j h ↦ by simp [hA.1 i j h],
    fun i₁ i₂ j₁ j₂ hs h ↦ by simp [hA.2 i₁ i₂ j₁ j₂ hs h]⟩

/-- Ambient linear subspace of `Tensor3 p q r ℝ` containing differences of points in
`crPolytope lam mu tau`. -/
def freeDiffSubspace (p q r : ℕ) : Submodule ℝ (Tensor3 p q r ℝ) where
  carrier := {Z : Tensor3 p q r ℝ |
    (∀ i, rowMarginal Z i = 0) ∧ (∀ j, colMarginal Z j = 0) ∧ (∀ k, levelMarginal Z k = 0) ∧
    (∀ (k : Fin r) (i : Fin p) (j : Fin q), p * (k.1 + 1) < i.1 + j.1 + 1 → Z k i j = 0) ∧
    (∀ hr : 0 < r, IsAntiDiagConstMatrix (Z ⟨0, hr⟩))}
  zero_mem' := ⟨fun _ ↦ by simp [rowMarginal_apply], fun _ ↦ by simp [colMarginal_apply],
    fun _ ↦ by simp [levelMarginal_apply], fun _ _ _ _ ↦ rfl,
    fun _ ↦ isAntiDiagConstMatrix_zero p q⟩
  add_mem' {X Y} hX hY := ⟨
    fun i ↦ by simp only [rowMarginal_apply, Pi.add_apply, Matrix.add_apply,
      Finset.sum_add_distrib]; rw [← rowMarginal_apply, ← rowMarginal_apply, hX.1 i, hY.1 i,
      add_zero],
    fun j ↦ by simp only [colMarginal_apply, Pi.add_apply, Matrix.add_apply,
      Finset.sum_add_distrib]; rw [← colMarginal_apply, ← colMarginal_apply, hX.2.1 j, hY.2.1 j,
      add_zero],
    fun k ↦ by simp only [levelMarginal_apply, Pi.add_apply, Matrix.add_apply,
      Finset.sum_add_distrib]; rw [← levelMarginal_apply, ← levelMarginal_apply, hX.2.2.1 k,
      hY.2.2.1 k, add_zero],
    fun k i j h ↦ by simp [hX.2.2.2.1 k i j h, hY.2.2.2.1 k i j h],
    fun hr ↦ isAntiDiagConstMatrix_add (hX.2.2.2.2 hr) (hY.2.2.2.2 hr)⟩
  smul_mem' c {X} hX := ⟨
    fun i ↦ by simp only [rowMarginal_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
      ← Finset.mul_sum]; rw [← rowMarginal_apply, hX.1 i, mul_zero],
    fun j ↦ by simp only [colMarginal_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
      ← Finset.mul_sum]; rw [← colMarginal_apply, hX.2.1 j, mul_zero],
    fun k ↦ by simp only [levelMarginal_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
      ← Finset.mul_sum]; rw [← levelMarginal_apply, hX.2.2.1 k, mul_zero],
    fun k i j h ↦ by simp [hX.2.2.2.1 k i j h],
    fun hr ↦ isAntiDiagConstMatrix_smul c (hX.2.2.2.2 hr)⟩

theorem coe_freeDiffSubspace (p q r : ℕ) :
    (freeDiffSubspace p q r : Set (Tensor3 p q r ℝ)) = {Z : Tensor3 p q r ℝ |
      (∀ i, rowMarginal Z i = 0) ∧ (∀ j, colMarginal Z j = 0) ∧ (∀ k, levelMarginal Z k = 0) ∧
      (∀ (k : Fin r) (i : Fin p) (j : Fin q), p * (k.1 + 1) < i.1 + j.1 + 1 → Z k i j = 0) ∧
      (∀ hr : 0 < r, IsAntiDiagConstMatrix (Z ⟨0, hr⟩))} := (rfl)

@[simp, grind =]
theorem mem_freeDiffSubspace_iff {p q r : ℕ} {Z : Tensor3 p q r ℝ} :
    Z ∈ freeDiffSubspace p q r ↔
      (∀ i, rowMarginal Z i = 0) ∧ (∀ j, colMarginal Z j = 0) ∧ (∀ k, levelMarginal Z k = 0) ∧
      (∀ (k : Fin r) (i : Fin p) (j : Fin q), p * (k.1 + 1) < i.1 + j.1 + 1 → Z k i j = 0) ∧
      (∀ hr : 0 < r, IsAntiDiagConstMatrix (Z ⟨0, hr⟩)) := Iff.rfl

/-- Differences of points in `crPolytope lam mu tau` belong to `freeDiffSubspace` when
`lam.parts.card ≤ mu.parts.card`. -/
theorem sub_mem_freeDiffSubspace {n r : ℕ} {lam mu : n.Partition} {tau : Fin r → ℕ}
    (hpq : lam.parts.card ≤ mu.parts.card) {X Y : Tensor3 lam.parts.card mu.parts.card r ℝ}
    (hX : X ∈ crPolytope lam mu tau) (hY : Y ∈ crPolytope lam mu tau) :
    X - Y ∈ freeDiffSubspace lam.parts.card mu.parts.card r := by
  rw [crPolytope_eq_marginalAffineSpace_inter_crCone, Set.mem_inter_iff,
    mem_marginalAffineSpace_iff] at hX hY
  rw [mem_freeDiffSubspace_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun k ↦ ?_, fun k i j h ↦ ?_, fun hr ↦ ?_⟩
  · simp only [rowMarginal_apply, Pi.sub_apply, Matrix.sub_apply, Finset.sum_sub_distrib]
    rw [← rowMarginal_apply, ← rowMarginal_apply]; linarith [congrFun hX.1.1 i, congrFun hY.1.1 i]
  · simp only [colMarginal_apply, Pi.sub_apply, Matrix.sub_apply, Finset.sum_sub_distrib]
    rw [← colMarginal_apply, ← colMarginal_apply]
    linarith [congrFun hX.1.2.1 j, congrFun hY.1.2.1 j]
  · simp only [levelMarginal_apply, Pi.sub_apply, Matrix.sub_apply, Finset.sum_sub_distrib]
    rw [← levelMarginal_apply, ← levelMarginal_apply]
    linarith [congrFun hX.1.2.2 k, congrFun hY.1.2.2 k]
  · have hvx := (satisfiesVanishing_iff_entries.mp (mem_crCone_iff.mp hX.2).2.1).1 k i j h
    have hvy := (satisfiesVanishing_iff_entries.mp (mem_crCone_iff.mp hY.2).2.1).1 k i j h
    simp [hvx, hvy]
  · rw [Pi.sub_apply, sub_eq_add_neg, ← neg_one_smul ℝ (Y ⟨0, hr⟩)]
    exact isAntiDiagConstMatrix_add (firstLevel_isAntiDiagConst_of_le hpq hr hX.2)
      (isAntiDiagConstMatrix_smul (-1) (firstLevel_isAntiDiagConst_of_le hpq hr hY.2))

/-- For `S ⊆ crPolytope lam mu tau` with `lam.parts.card ≤ mu.parts.card`, `vectorSpan ℝ S`
lies inside `freeDiffSubspace lam.parts.card mu.parts.card r`. -/
theorem vectorSpan_le_freeDiffSubspace {n r : ℕ} {lam mu : n.Partition} {tau : Fin r → ℕ}
    (hpq : lam.parts.card ≤ mu.parts.card)
    {S : Set (Tensor3 lam.parts.card mu.parts.card r ℝ)} (hS : S ⊆ crPolytope lam mu tau) :
    vectorSpan ℝ S ≤ freeDiffSubspace lam.parts.card mu.parts.card r := by
  rw [vectorSpan_def, Submodule.span_le]
  rintro _ ⟨X, hX, Y, hY, rfl⟩; exact sub_mem_freeDiffSubspace hpq (hS hX) (hS hY)

/-- Linear restriction mapping `freeDiffSubspace p q r` to the free polytope coordinates
`{x : Fin r × Fin p × Fin q // isFreePolyPos p q r x}`. -/
def freeDiffToPolyCoords (p q r : ℕ) :
    freeDiffSubspace p q r →ₗ[ℝ] ({x : Fin r × Fin p × Fin q // isFreePolyPos p q r x} → ℝ) where
  toFun Z x := Z.1 x.1.1 x.1.2.1 x.1.2.2; map_add' _ _ := rfl; map_smul' _ _ := rfl

theorem freeDiffToPolyCoords_def (p q r : ℕ) (Z : freeDiffSubspace p q r) :
    freeDiffToPolyCoords p q r Z = fun x ↦ Z.1 x.1.1 x.1.2.1 x.1.2.2 := (rfl)

@[simp, grind =]
theorem freeDiffToPolyCoords_apply (p q r : ℕ) (Z : freeDiffSubspace p q r)
    (x : {x : Fin r × Fin p × Fin q // isFreePolyPos p q r x}) :
    freeDiffToPolyCoords p q r Z x = Z.1 x.1.1 x.1.2.1 x.1.2.2 := (rfl)

private lemma eq_zero_of_sum_sum_eq_zero {α β : Type*} [Fintype α] [Fintype β]
    {f : α → β → ℝ} (hsum : ∑ a : α, ∑ b : β, f a b = 0) (a₀ : α) (b₀ : β)
    (hzero : ∀ a b, (a, b) ≠ (a₀, b₀) → f a b = 0) : f a₀ b₀ = 0 := by
  rw [← hsum, Finset.sum_eq_single a₀
    (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ hzero a b (by simp [ha]))
    (fun h ↦ absurd (Finset.mem_univ a₀) h)]
  exact (Finset.sum_eq_single b₀ (fun b _ hb ↦ hzero a₀ b (by simp [hb]))
    (fun h ↦ absurd (Finset.mem_univ b₀) h)).symm

/-- When `0 < p`, `2 ≤ r`, and `p ≤ q`, `freeDiffToPolyCoords p q r` is injective. -/
theorem freeDiffToPolyCoords_injective {p q r : ℕ} (hp : 0 < p) (hr : 2 ≤ r) (hpq : p ≤ q) :
    Function.Injective (freeDiffToPolyCoords p q r) := by
  rw [injective_iff_map_eq_zero]; intro Z hZfree
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  rcases mem_freeDiffSubspace_iff.mp Z.2 with ⟨hrow, hcol, hlev, hvan, hanti⟩
  have hfree (k : Fin r) (i : Fin p) (j : Fin q) (hx : isFreePolyPos p q r (k, i, j)) :
      Z.1 k i j = 0 := by simpa [freeDiffToPolyCoords_apply] using congrFun hZfree ⟨(k, i, j), hx⟩
  have hk_lt_last (k : Fin r) (hk : k.1 < r - 1) : ∀ i j, Z.1 k i j = 0 := by
    have hne00 (i : Fin p) (j : Fin q) (hne : (i, j) ≠ (⟨0, hp⟩, ⟨0, hq⟩)) : Z.1 k i j = 0 := by
      by_cases hk0 : k.1 = 0
      · by_cases hij : i.1 + j.1 < p
        · have hfp : isFreePolyPos p q r (k, ⟨0, hp⟩, ⟨i.1 + j.1, lt_of_lt_of_le hij hpq⟩) := by
            rw [isFreePolyPos_iff, isFreeConePos_iff]
            have hlt : (⟨0, hp⟩ : Fin p).1 + (⟨i.1 + j.1, lt_of_lt_of_le hij hpq⟩ : Fin q).1 <
                p * (k.1 + 1) := by
              dsimp; rw [Nat.zero_add]
              exact lt_of_lt_of_le hij (Nat.le_mul_of_pos_right p (Nat.succ_pos _))
            refine ⟨⟨hlt, fun _ ↦ rfl⟩, ?_, ?_⟩
            · rintro ⟨_, hj⟩
              change i.1 + j.1 = 0 at hj
              exact hne (Prod.ext (Fin.ext (Nat.eq_zero_of_add_eq_zero_right hj))
                (Fin.ext (Nat.eq_zero_of_add_eq_zero_left hj)))
            · rintro ⟨hl, _⟩
              dsimp at hl
              omega
          have heq := (hanti (by omega)).eq_of_add_eq (i₁ := i) (j₁ := j) (i₂ := ⟨0, hp⟩)
            (j₂ := ⟨i.1 + j.1, lt_of_lt_of_le hij hpq⟩) (by dsimp; omega)
          rw [show (⟨0, by omega⟩ : Fin r) = k from Fin.ext hk0.symm] at heq
          exact heq.trans (hfree k ⟨0, hp⟩ ⟨i.1 + j.1, lt_of_lt_of_le hij hpq⟩ hfp)
        · exact hvan k i j (by simp [hk0]; omega)
      · by_cases hij : i.1 + j.1 < p * (k.1 + 1)
        · exact hfree k i j (isFreePolyPos_iff.mpr ⟨isFreeConePos_iff.mpr ⟨hij, fun h0 ↦
            absurd h0 hk0⟩, fun ⟨hi0, hj0⟩ ↦ hne (Prod.ext (Fin.ext hi0) (Fin.ext hj0)),
            fun ⟨hl, _⟩ ↦ absurd hl (by dsimp; omega)⟩)
        · exact hvan k i j (by omega)
    intro i j; by_cases h00 : (i, j) = (⟨0, hp⟩, ⟨0, hq⟩)
    · rcases Prod.ext_iff.mp h00 with ⟨rfl, rfl⟩
      exact eq_zero_of_sum_sum_eq_zero (levelMarginal_apply Z.1 k ▸ hlev k) ⟨0, hp⟩ ⟨0, hq⟩ hne00
    · exact hne00 i j h00
  let klast : Fin r := ⟨r - 1, by omega⟩
  have hlast_pos (i : Fin p) (j : Fin q) (hi : 0 < i.1) (hj : 0 < j.1) : Z.1 klast i j = 0 := by
    by_cases hij : i.1 + j.1 < p * (klast.1 + 1)
    · refine hfree klast i j ?_; rw [isFreePolyPos_iff, isFreeConePos_iff]; dsimp only [klast]
      exact ⟨⟨hij, fun h0 ↦ by omega⟩, fun ⟨hi0, _⟩ ↦ by omega,
        fun ⟨_, h⟩ ↦ by rcases h with h0 | h0 <;> omega⟩
    · exact hvan klast i j (by omega)
  have hlast_col0 (i : Fin p) (hi : 0 < i.1) : Z.1 klast i ⟨0, hq⟩ = 0 :=
    eq_zero_of_sum_sum_eq_zero (rowMarginal_apply Z.1 i ▸ hrow i) klast ⟨0, hq⟩ fun m b hne ↦ by
      by_cases hm : m.1 < r - 1
      · exact hk_lt_last m hm i b
      · have hmk : m = klast := Fin.ext (by have := m.isLt; dsimp [klast]; omega)
        exact hmk ▸ hlast_pos i b hi (by by_contra hb; exact hne (Prod.ext hmk (Fin.ext (by
          dsimp; omega))))
  have hlast_row0 (j : Fin q) (hj : 0 < j.1) : Z.1 klast ⟨0, hp⟩ j = 0 :=
    eq_zero_of_sum_sum_eq_zero (colMarginal_apply Z.1 j ▸ hcol j) klast ⟨0, hp⟩ fun m a hne ↦ by
      by_cases hm : m.1 < r - 1
      · exact hk_lt_last m hm a j
      · have hmk : m = klast := Fin.ext (by have := m.isLt; dsimp [klast]; omega)
        exact hmk ▸ hlast_pos a j (by by_contra ha; exact hne (Prod.ext hmk (Fin.ext (by
          dsimp; omega)))) hj
  have hlast_ne00 (i : Fin p) (j : Fin q) (hne : (i, j) ≠ (⟨0, hp⟩, ⟨0, hq⟩)) :
      Z.1 klast i j = 0 := by
    by_cases ha : 0 < i.1 <;> by_cases hb : 0 < j.1
    · exact hlast_pos i j ha hb
    · exact (Fin.ext (by dsimp; omega) : j = ⟨0, hq⟩) ▸ hlast_col0 i ha
    · exact (Fin.ext (by dsimp; omega) : i = ⟨0, hp⟩) ▸ hlast_row0 j hb
    · exact absurd (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))) hne
  apply Subtype.ext; ext k i j; by_cases hm : k.1 < r - 1
  · exact hk_lt_last k hm i j
  · rw [show k = klast from Fin.ext (by have := k.isLt; dsimp [klast]; omega)]
    by_cases h00 : (i, j) = (⟨0, hp⟩, ⟨0, hq⟩)
    · rcases Prod.ext_iff.mp h00 with ⟨rfl, rfl⟩
      exact eq_zero_of_sum_sum_eq_zero
        (levelMarginal_apply Z.1 klast ▸ hlev klast) ⟨0, hp⟩ ⟨0, hq⟩ hlast_ne00
    · exact hlast_ne00 i j h00

/-- Dimension upper bound `Module.finrank ℝ (freeDiffSubspace p q r) ≤ dimBound p q r` when
`0 < p`, `2 ≤ r`, and `p ≤ q ≤ p * r`. -/
theorem finrank_freeDiffSubspace_le {p q r : ℕ} (hp : 0 < p) (hr : 2 ≤ r) (hpq : p ≤ q)
    (hqpr : q ≤ p * r) : Module.finrank ℝ (freeDiffSubspace p q r) ≤ dimBound p q r := by
  refine (LinearMap.finrank_le_finrank_of_injective
    (freeDiffToPolyCoords_injective hp hr hpq)).trans_eq ?_
  rw [Module.finrank_fintype_fun_eq_card, card_isFreePolyPos hp hr hpq hqpr]

private lemma affineDim_subset_crPolytope_ker_le_sub_one {n r : ℕ} {lam mu : n.Partition}
    (tau : Fin r → ℕ) (hp : 0 < lam.parts.card) (hr : 2 ≤ r)
    (hpq : lam.parts.card ≤ mu.parts.card) (hqpr : mu.parts.card ≤ lam.parts.card * r)
    (L : Tensor3 lam.parts.card mu.parts.card r ℝ →ₗ[ℝ] ℝ)
    {S : Set (Tensor3 lam.parts.card mu.parts.card r ℝ)}
    (hS : S ⊆ {X ∈ crPolytope lam mu tau | L X = 0})
    (hW : ∃ W ∈ freeDiffSubspace lam.parts.card mu.parts.card r, L W ≠ 0) :
    Convex.affineDim S ≤ dimBound lam.parts.card mu.parts.card r - 1 := by
  have hvs_free := vectorSpan_le_freeDiffSubspace hpq fun X hX ↦ (hS hX).1
  have hvs_ker : vectorSpan ℝ S ≤ LinearMap.ker L := by
    rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨X, hX, Y, hY, rfl⟩; dsimp only
    rw [SetLike.mem_coe, LinearMap.mem_ker, vsub_eq_sub, map_sub, (hS hX).2, (hS hY).2, sub_self]
  have hlt : freeDiffSubspace lam.parts.card mu.parts.card r ⊓ LinearMap.ker L <
      freeDiffSubspace lam.parts.card mu.parts.card r := lt_of_le_of_ne inf_le_left fun heq ↦
    let ⟨W, hW_mem, hWL⟩ := hW; hWL (LinearMap.mem_ker.mp (heq.symm ▸ hW_mem).2)
  rw [Convex.affineDim_def]
  exact Nat.le_sub_one_of_lt (((Submodule.finrank_mono (le_inf hvs_free hvs_ker)).trans_lt
    (Submodule.finrank_lt_finrank_of_lt hlt)).trans_le (finrank_freeDiffSubspace_le hp hr hpq hqpr))

end FreeDiffSubspace

/-! ### Dimension-drop witnesses and face dimension bounds -/

section WitnessAndFaceBounds

/-- Linear witness `Z_{k₀} - Z_{k₁}` in `freeDiffSubspace p q r` when `2 ≤ p`, `2 ≤ r`, and
`p ≤ q`, where `k₁ = 1` if `k₀ = 0` and `k₁ = 0` otherwise. -/
def diffWitness (p q r : ℕ) (hp2 : 2 ≤ p) (k₀ : Fin p) : Tensor3 p q r ℝ :=
  perturbZ p q r k₀ - perturbZ p q r (if k₀.1 = 0 then ⟨1, hp2⟩ else ⟨0, by omega⟩)

theorem diffWitness_def (p q r : ℕ) (hp2 : 2 ≤ p) (k₀ : Fin p) :
    diffWitness p q r hp2 k₀ =
      perturbZ p q r k₀ - perturbZ p q r (if k₀.1 = 0 then ⟨1, hp2⟩ else ⟨0, by omega⟩) := (rfl)

@[simp, grind =]
theorem diffWitness_apply (p q r : ℕ) (hp2 : 2 ≤ p) (k₀ : Fin p) (k : Fin r) (i : Fin p)
    (j : Fin q) :
    diffWitness p q r hp2 k₀ k i j = perturbZ p q r k₀ k i j -
      perturbZ p q r (if k₀.1 = 0 then ⟨1, hp2⟩ else ⟨0, by omega⟩) k i j := (rfl)

/-- `diffWitness p q r hp2 k₀` belongs to `freeDiffSubspace p q r` for `2 ≤ p`, `2 ≤ r`,
`p ≤ q`. -/
theorem diffWitness_mem_freeDiffSubspace {p q r : ℕ} (hp2 : 2 ≤ p) (hr : 2 ≤ r) (hpq : p ≤ q)
    (k₀ : Fin p) : diffWitness p q r hp2 k₀ ∈ freeDiffSubspace p q r := by
  let k₁ : Fin p := if k₀.1 = 0 then ⟨1, hp2⟩ else ⟨0, by omega⟩
  have hr0 : 0 < r := by omega
  rw [diffWitness_def, mem_freeDiffSubspace_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun k ↦ ?_, fun k i j h ↦ ?_, fun hr' ↦ ?_⟩
  · simp only [rowMarginal_apply, Pi.sub_apply, Matrix.sub_apply, Finset.sum_sub_distrib]
    rw [← rowMarginal_apply, ← rowMarginal_apply, rowMarginal_perturbZ hr hpq k₀ i,
      rowMarginal_perturbZ hr hpq k₁ i, sub_self]
  · simp only [colMarginal_apply, Pi.sub_apply, Matrix.sub_apply, Finset.sum_sub_distrib]
    rw [← colMarginal_apply, ← colMarginal_apply, colMarginal_perturbZ hr hpq k₀ j,
      colMarginal_perturbZ hr hpq k₁ j, sub_self]
  · simp only [levelMarginal_apply, Pi.sub_apply, Matrix.sub_apply, Finset.sum_sub_distrib]
    rw [← levelMarginal_apply, ← levelMarginal_apply]
    rcases hk : k.1 with _ | _ | _
    · rw [show k = ⟨0, hr0⟩ from Fin.ext hk, levelMarginal_perturbZ_zero hr hpq k₀,
        levelMarginal_perturbZ_zero hr hpq k₁, sub_self]
    · rw [show k = ⟨1, hr⟩ from Fin.ext hk, levelMarginal_perturbZ_one hr hpq k₀,
        levelMarginal_perturbZ_one hr hpq k₁, sub_self]
    · rw [levelMarginal_perturbZ_of_two_le k₀ (by omega),
        levelMarginal_perturbZ_of_two_le k₁ (by omega), sub_self]
  · have h0 := (satisfiesVanishing_iff_entries.mp (satisfiesVanishing_perturbZ hpq k₀)).1 k i j h
    have h1 := (satisfiesVanishing_iff_entries.mp (satisfiesVanishing_perturbZ hpq k₁)).1 k i j h
    rw [Pi.sub_apply, Matrix.sub_apply, h0, h1, sub_self]
  · rw [Pi.sub_apply, sub_eq_add_neg, ← neg_one_smul ℝ (perturbZ p q r k₁ ⟨0, hr'⟩)]
    exact isAntiDiagConstMatrix_add (isAntiDiagConstMatrix_perturbZ hr' hpq k₀)
      (isAntiDiagConstMatrix_smul (-1) (isAntiDiagConstMatrix_perturbZ hr' hpq k₁))

private lemma diffWitness_diagEntry_eq {p q r : ℕ} (hp2 : 2 ≤ p) (hr : 2 ≤ r) (hpq : p ≤ q)
    (k₀ : Fin p) : diagEntry (diffWitness p q r hp2 k₀) k₀.1 = if k₀.1 = 0 then -2 else -1 := by
  rw [diffWitness_def]; by_cases hk0 : k₀.1 = 0 <;> simp only [hk0, ↓reduceIte]
  · rw [diagEntry_sub_perturbZ (by omega) hpq, diagEntry_perturbZ (by omega) hpq]
    simp [hk0]; norm_num
  · rw [diagEntry_sub_perturbZ (by omega) hpq, diagEntry_perturbZ (by omega) hpq]; simp [hk0]

private lemma diffWitness_secondLevel_eq_one {p q r : ℕ} (hp2 : 2 ≤ p) (hr : 2 ≤ r) (hpq : p ≤ q)
    (k₀ : Fin p) : diffWitness p q r hp2 k₀ ⟨1, hr⟩ k₀ ⟨k₀.1, lt_of_lt_of_le k₀.isLt hpq⟩ = 1 := by
  rw [diffWitness_apply, perturbZ_apply, perturbZ_apply]
  by_cases hk0 : k₀.1 = 0 <;> simp [hk0, show (1 : ℕ) ≠ 0 by omega]

private lemma diffWitness_colFace_le {p q r : ℕ} (hp2 : 2 ≤ p) (hr : 2 ≤ r) (hpq : p ≤ q)
    {j t : ℕ} (hj : j < p) (ht1 : 1 ≤ t) (htj : t + j ≤ p) :
    let Z := diffWitness p q r hp2 ⟨j, hj⟩
    diagEntry Z j + reducedColSum Z j (t - 1) - reducedColSum Z (j + 1) t ≤ -1 := by
  intro Z; have hdiag := diffWitness_diagEntry_eq hp2 hr hpq ⟨j, hj⟩; dsimp only [Z] at hdiag ⊢
  rw [hdiag, diffWitness_def, reducedColSum_sub_perturbZ hr hpq, reducedColSum_perturbZ hr hpq,
    reducedColSum_sub_perturbZ hr hpq, reducedColSum_perturbZ hr hpq]
  by_cases hj0 : j = 0 <;> simp only [hj0, ↓reduceIte]
  · simp only [Nat.sub_zero, show ¬(p ≤ t - 1) by omega, show (0 : ℕ) ≠ 1 by omega,
      show (1 : ℕ) ≠ 0 by omega, and_false, false_and, ↓reduceIte, add_zero, sub_zero]
    split_ifs <;> linarith
  · simp [hj0, show ¬(p - j ≤ t - 1) by omega]

private lemma diffWitness_rowFace_le {p q r : ℕ} (hp2 : 2 ≤ p) (hr : 2 ≤ r) (hpq : p ≤ q)
    {i s : ℕ} (hi : i < p) (hs1 : 1 ≤ s) (hsi : s + i ≤ q) :
    let Z := diffWitness p q r hp2 ⟨i, hi⟩
    diagEntry Z i + reducedRowSum Z i (s - 1) - reducedRowSum Z (i + 1) s ≤ -1 := by
  intro Z; have hdiag := diffWitness_diagEntry_eq hp2 hr hpq ⟨i, hi⟩; dsimp only [Z] at hdiag ⊢
  rw [hdiag, diffWitness_def, reducedRowSum_sub_perturbZ hr hpq, reducedRowSum_perturbZ hr hpq,
    reducedRowSum_sub_perturbZ hr hpq, reducedRowSum_perturbZ hr hpq]
  by_cases hi0 : i = 0 <;> simp only [hi0, ↓reduceIte]
  · simp only [Nat.sub_zero, show ¬(q ≤ s - 1) by omega, show (0 : ℕ) ≠ 1 by omega,
      show (1 : ℕ) ≠ 0 by omega, and_false, false_and, ↓reduceIte, add_zero, sub_zero]
    split_ifs <;> linarith
  · simp [hi0, show ¬(q - i ≤ s - 1) by omega]

/-- Linear witness in `freeDiffSubspace 1 q r` when `p = 1`, `2 ≤ q`, and `3 ≤ r`. -/
def diffWitnessOne (q r : ℕ) : Tensor3 1 q r ℝ := fun k ↦ Matrix.of fun _ j ↦
  if k.1 = 1 ∧ j.1 = 0 then 1 else if k.1 = 1 ∧ j.1 = 1 then -1
  else if k.1 = r - 1 ∧ j.1 = 0 then -1 else if k.1 = r - 1 ∧ j.1 = 1 then 1 else 0

theorem diffWitnessOne_def (q r : ℕ) :
    diffWitnessOne q r = fun k ↦ Matrix.of fun _ j ↦
      if k.1 = 1 ∧ j.1 = 0 then 1 else if k.1 = 1 ∧ j.1 = 1 then -1
      else if k.1 = r - 1 ∧ j.1 = 0 then -1 else if k.1 = r - 1 ∧ j.1 = 1 then 1 else 0 := (rfl)

@[simp, grind =]
theorem diffWitnessOne_apply (q r : ℕ) (k : Fin r) (i : Fin 1) (j : Fin q) :
    diffWitnessOne q r k i j =
      if k.1 = 1 ∧ j.1 = 0 then 1 else if k.1 = 1 ∧ j.1 = 1 then -1
      else if k.1 = r - 1 ∧ j.1 = 0 then -1 else if k.1 = r - 1 ∧ j.1 = 1 then 1 else 0 := (rfl)

/-- `diffWitnessOne q r` belongs to `freeDiffSubspace 1 q r` when `2 ≤ q` and `3 ≤ r`. -/
theorem diffWitnessOne_mem_freeDiffSubspace {q r : ℕ} (hq2 : 2 ≤ q) (hr3 : 3 ≤ r) :
    diffWitnessOne q r ∈ freeDiffSubspace 1 q r := by
  have hsum_j (k : Fin r) (i : Fin 1) : (∑ j : Fin q, diffWitnessOne q r k i j) = 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ ({⟨0, by omega⟩, ⟨1, hq2⟩} : Finset (Fin q)))]
    · rw [Finset.sum_pair (by simp [Fin.ext_iff]), diffWitnessOne_apply, diffWitnessOne_apply]
      dsimp; by_cases hk1 : k.1 = 1 <;> by_cases hkr : k.1 = r - 1 <;>
        simp [hk1, hkr, show r ≠ 2 by omega]
    · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hj
      rw [diffWitnessOne_apply]; simp [hj.1, hj.2]
  have hsum_k (i : Fin 1) (j : Fin q) : (∑ k : Fin r, diffWitnessOne q r k i j) = 0 := by
    rw [← Finset.sum_subset
      (Finset.subset_univ ({⟨1, by omega⟩, ⟨r - 1, by omega⟩} : Finset (Fin r)))]
    · rw [Finset.sum_pair (by simp [Fin.ext_iff]; omega), diffWitnessOne_apply,
        diffWitnessOne_apply]
      dsimp; by_cases hj0 : j.1 = 0 <;> by_cases hj1 : j.1 = 1 <;>
        simp [hj0, hj1, show (1 : ℕ) ≠ r - 1 by omega, show r - 1 ≠ (1 : ℕ) by omega]
    · intro k _ hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hk
      rw [diffWitnessOne_apply]; simp [hk.1, hk.2]
  rw [mem_freeDiffSubspace_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun k ↦ ?_, fun k i j h ↦ ?_, fun hr ↦ ?_⟩
  · rw [rowMarginal_apply]; exact Finset.sum_eq_zero fun k _ ↦ hsum_j k i
  · rw [colMarginal_apply, Finset.sum_comm]; exact Finset.sum_eq_zero fun i _ ↦ hsum_k i j
  · rw [levelMarginal_apply]; exact Finset.sum_eq_zero fun i _ ↦ hsum_j k i
  · rw [diffWitnessOne_apply]
    by_cases hj0 : j.1 = 0 <;> by_cases hj1 : j.1 = 1 <;>
      simp only [hj0, hj1, ↓reduceIte, and_false, and_true]
    all_goals (split_ifs <;> first | rfl | omega)
  · have hzero : diffWitnessOne q r ⟨0, hr⟩ = 0 := by
      ext i j; rw [diffWitnessOne_apply]
      simp [show (0 : ℕ) ≠ 1 by omega, show (0 : ℕ) ≠ r - 1 by omega]
    rw [hzero]; exact isAntiDiagConstMatrix_zero 1 q

private lemma diffWitnessOne_colFace {q r : ℕ} (hq2 : 2 ≤ q) (hr3 : 3 ≤ r) :
    diagEntry (diffWitnessOne q r) 0 + reducedColSum (diffWitnessOne q r) 0 0 -
      reducedColSum (diffWitnessOne q r) 1 1 = 1 := by
  have hd : diagEntry (diffWitnessOne q r) 0 = 0 := by
    rw [diagEntry_of_lt _ (by omega) Nat.zero_lt_one (by omega), diffWitnessOne_apply]
    simp [show (0 : ℕ) ≠ r - 1 by omega]
  have hs2 : reducedColSum (diffWitnessOne q r) 1 1 = -1 := by
    rw [reducedColSum_of_le_rows _ Nat.zero_lt_one hq2 (by omega) le_rfl,
      show Finset.univ.filter (fun i : Fin 1 ↦ 1 - 1 ≤ i.1) = {0} from by
        ext i; simp [Fin.ext_iff], Finset.sum_singleton, diffWitnessOne_apply]
    simp
  rw [hd, reducedColSum_zero, hs2]; norm_num

private lemma exists_witness_one {p q r : ℕ} (hp1 : p = 1) (hq2 : 2 ≤ q) (hr3 : 3 ≤ r) :
    ∃ W ∈ freeDiffSubspace p q r, W ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 ∧
      W ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ = -1 ∧
      diagEntry W 0 + reducedColSum W 0 0 - reducedColSum W 1 1 = 1 := by
  subst hp1; exact ⟨diffWitnessOne q r, diffWitnessOne_mem_freeDiffSubspace hq2 hr3,
    by simp [diffWitnessOne_apply], by simp [diffWitnessOne_apply], diffWitnessOne_colFace hq2 hr3⟩

private lemma dimBound_one_eq_zero_of_not {q r : ℕ} (hr : 2 ≤ r) (hq : 1 ≤ q) (hqr : q ≤ r)
    (hnot : ¬(2 ≤ q ∧ 3 ≤ r)) : dimBound 1 q r = 0 := by
  rw [dimBound_def]
  rcases show q = 1 ∨ (q = 2 ∧ r = 2) by omega with rfl | ⟨rfl, rfl⟩ <;> [simp; decide]; omega

private lemma two_mul_choose_two_nat (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n with | zero => rfl | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    cases m with | zero => simp | succ k => rw [Nat.succ_sub_one, Nat.succ_sub_one]; ring

/-- When `2 ≤ p`, `2 ≤ r`, and `p ≤ q ≤ p * r`, `dimBound p q r ≥ 2`. -/
theorem two_le_dimBound_of_two_le {p q r : ℕ} (hp2 : 2 ≤ p) (hr : 2 ≤ r) (hpq : p ≤ q)
    (hqpr : q ≤ p * r) : 2 ≤ dimBound p q r := by
  have h2p := two_mul_choose_two_nat p
  have h2q := two_mul_choose_two_nat q
  have hp1 : 1 ≤ p := by omega
  have hq1 : 1 ≤ q := by omega
  zify [hp1, hq1] at h2p h2q; zify at hp2 hr hpq hqpr ⊢
  have h1 := mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hqpr)
  have h2 := mul_nonneg (sub_nonneg.mpr hpq) (by nlinarith : (0 : ℤ) ≤ p * (r - 1) - 1)
  have hnn : 0 ≤ (q - p : ℤ) * (p * r - q) + (q - p) * (p * (r - 1) - 1) +
      2 * (p ^ 2 * (r - 1) - p - r) := by nlinarith [h1, h2]
  have hbound : p.choose 2 + q.choose 2 + (p + q + r) ≤ p * q * r := by zify; linarith
  rw [dimBound_def]; omega

/-- When `2 ≤ p`, `2 ≤ r`, and `p ≤ q ≤ p * r`, `1 ≤ dimBound p q r`. -/
theorem one_le_dimBound_of_two_le {p q r : ℕ} (hp2 : 2 ≤ p) (hr : 2 ≤ r) (hpq : p ≤ q)
    (hqpr : q ≤ p * r) : 1 ≤ dimBound p q r :=
  Nat.one_le_of_lt (lt_of_lt_of_le Nat.one_lt_two (two_le_dimBound_of_two_le hp2 hr hpq hqpr))

private lemma affineDim_le_dimBound_sub_one_of_one {n r : ℕ} {lam mu : n.Partition}
    {tau : Fin r → ℕ} {S : Set (Tensor3 lam.parts.card mu.parts.card r ℝ)}
    (hS : S ⊆ crPolytope lam mu tau) (hr : 2 ≤ r) (hpq : lam.parts.card ≤ mu.parts.card)
    (hqpr : mu.parts.card ≤ lam.parts.card * r) (hp1 : lam.parts.card = 1)
    (hnot : ¬(2 ≤ mu.parts.card ∧ 3 ≤ r)) :
    Convex.affineDim S ≤ dimBound lam.parts.card mu.parts.card r - 1 := by
  have h1 := (Convex.affineDim_mono hS).trans (affineDim_crPolytope_le lam mu tau hr hpq hqpr)
  have h0 : dimBound lam.parts.card mu.parts.card r = 0 := by
    rw [hp1] at hpq ⊢; exact dimBound_one_eq_zero_of_not hr hpq (by simpa [hp1] using hqpr) hnot
  omega

/-- Every diagonal-vanishing face `faceP1 lam mu tau i` has affine dimension at most
`dimBound p q r - 1` when `2 ≤ r` and `p ≤ q ≤ p * r`. -/
theorem affineDim_faceP1_le {n r : ℕ} (lam mu : n.Partition) (tau : Fin r → ℕ)
    (hr : 2 ≤ r) (hpq : lam.parts.card ≤ mu.parts.card)
    (hqpr : mu.parts.card ≤ lam.parts.card * r) (i : Fin lam.parts.card) :
    Convex.affineDim (faceP1 lam mu tau i) ≤ dimBound lam.parts.card mu.parts.card r - 1 := by
  by_cases hp2 : 2 ≤ lam.parts.card
  · refine affineDim_subset_crPolytope_ker_le_sub_one tau i.pos hr hpq hqpr
      (diagEntryLinear _ _ _ i.1) (fun X hX ↦ (mem_faceP1_iff.mp hX).imp_right fun h ↦ by
        rwa [diagEntryLinear_apply])
      ⟨diffWitness _ _ _ hp2 i, diffWitness_mem_freeDiffSubspace hp2 hr hpq i, ?_⟩
    rw [diagEntryLinear_apply, diffWitness_diagEntry_eq hp2 hr hpq i]; split_ifs <;> norm_num
  · have hp1 : lam.parts.card = 1 := by have := i.pos; omega
    by_cases hqr : 2 ≤ mu.parts.card ∧ 3 ≤ r
    · let L := entryLinear lam.parts.card mu.parts.card r ⟨1, by omega⟩ i ⟨1, by omega⟩
      obtain ⟨W, hW, _, hw1, _⟩ := exists_witness_one (q := mu.parts.card) hp1 hqr.1 hqr.2
      refine affineDim_subset_crPolytope_ker_le_sub_one tau i.pos hr hpq hqpr L (fun X hX ↦ ?_)
        ⟨W, hW, ?_⟩
      · rcases mem_faceP1_iff.mp hX with ⟨hXP, hXd⟩; refine ⟨hXP, ?_⟩
        have hc := holdsColIneqC_iff.mp (holdsColIneqC_of_mem_crCone hpq (by omega)
          (mem_crPolytope_iff.mp hXP).2 (j := 0) (t := 1) (by omega) le_rfl
          (by rw [hp1, one_mul]; omega))
        rw [show i.1 = 0 by omega] at hXd
        rw [hXd, Nat.sub_self, reducedColSum_zero, add_zero,
          reducedColSum_of_le_rows X i.pos (by omega) hr (by omega),
          show Finset.univ.filter (fun a : Fin lam.parts.card ↦ lam.parts.card - 1 ≤ a.1) = {i}
            from by ext a; simp [Fin.ext_iff]; omega, Finset.sum_singleton] at hc
        have hnn : 0 ≤ X ⟨1, hr⟩ i ⟨1, by omega⟩ :=
          (mem_crCone_iff.mp (mem_crPolytope_iff.mp hXP).2).1 _ _ _
        rw [entryLinear_apply]; linarith
      · rw [entryLinear_apply, show i = ⟨0, i.pos⟩ from Fin.ext (by omega), hw1]; norm_num
    · exact affineDim_le_dimBound_sub_one_of_one (fun _ hX ↦ (mem_faceP1_iff.mp hX).1)
        hr hpq hqpr hp1 hqr

/-- Every diagonal second-level face `faceP2 lam mu tau ℓ ℓ` has affine dimension at most
`dimBound p q r - 1` when `2 ≤ r` and `p ≤ q ≤ p * r`. -/
theorem affineDim_faceP2_diag_le {n r : ℕ} (lam mu : n.Partition) (tau : Fin r → ℕ)
    (hr : 2 ≤ r) (hpq : lam.parts.card ≤ mu.parts.card)
    (hqpr : mu.parts.card ≤ lam.parts.card * r) (ℓ : Fin lam.parts.card) :
    Convex.affineDim (faceP2 lam mu tau ℓ ℓ) ≤ dimBound lam.parts.card mu.parts.card r - 1 := by
  have hℓq : ℓ.1 < mu.parts.card := lt_of_lt_of_le ℓ.isLt hpq
  let L := entryLinear lam.parts.card mu.parts.card r ⟨1, hr⟩ ℓ ⟨ℓ.1, hℓq⟩
  have hsub : faceP2 lam mu tau ℓ ℓ ⊆ {X ∈ crPolytope lam mu tau | L X = 0} := fun X hX ↦ by
    rcases mem_faceP2_iff.mp hX with ⟨hXP, _, _, he⟩
    exact ⟨hXP, by simpa [L, entryLinear_apply] using he⟩
  by_cases hp2 : 2 ≤ lam.parts.card
  · refine affineDim_subset_crPolytope_ker_le_sub_one tau ℓ.pos hr hpq hqpr L hsub
      ⟨diffWitness _ _ _ hp2 ℓ, diffWitness_mem_freeDiffSubspace hp2 hr hpq ℓ, ?_⟩
    rw [entryLinear_apply, diffWitness_secondLevel_eq_one hp2 hr hpq ℓ]; norm_num
  · have hp1 : lam.parts.card = 1 := by have := ℓ.pos; omega
    by_cases hqr : 2 ≤ mu.parts.card ∧ 3 ≤ r
    · obtain ⟨W, hW, hw0, _⟩ := exists_witness_one (q := mu.parts.card) hp1 hqr.1 hqr.2
      refine affineDim_subset_crPolytope_ker_le_sub_one tau ℓ.pos hr hpq hqpr L hsub ⟨W, hW, ?_⟩
      have hℓ0 : ℓ.1 = 0 := by have := ℓ.isLt; omega
      rw [entryLinear_apply, show (⟨ℓ.1, hℓq⟩ : Fin mu.parts.card) = ⟨0, by omega⟩ from
        Fin.ext hℓ0, show ℓ = ⟨0, ℓ.pos⟩ from Fin.ext hℓ0, hw0]
      exact one_ne_zero
    · exact affineDim_le_dimBound_sub_one_of_one (fun _ hX ↦ (mem_faceP2_iff.mp hX).1)
        hr hpq hqpr hp1 hqr

/-- Every column face `faceC lam mu tau j t` (with `1 ≤ t` and `t + j ≤ lam.parts.card`) has
affine dimension at most `dimBound p q r - 1` when `2 ≤ r` and `p ≤ q ≤ p * r`. -/
theorem affineDim_faceC_le {n r : ℕ} (lam mu : n.Partition) (tau : Fin r → ℕ)
    (hr : 2 ≤ r) (hpq : lam.parts.card ≤ mu.parts.card)
    (hqpr : mu.parts.card ≤ lam.parts.card * r) {j t : ℕ} (ht1 : 1 ≤ t)
    (htj : t + j ≤ lam.parts.card) :
    Convex.affineDim (faceC lam mu tau j t) ≤ dimBound lam.parts.card mu.parts.card r - 1 := by
  by_cases hjq : j + 1 < mu.parts.card
  · have hj : j < lam.parts.card := by omega
    let L := diagEntryLinear lam.parts.card mu.parts.card r j +
      reducedColSumLinear lam.parts.card mu.parts.card r j (t - 1) -
      reducedColSumLinear lam.parts.card mu.parts.card r (j + 1) t
    have hsub : faceC lam mu tau j t ⊆ {X ∈ crPolytope lam mu tau | L X = 0} := fun X hX ↦ by
      rcases mem_faceC_iff.mp hX with ⟨hXP, _, _, _, _, _, he⟩
      exact ⟨hXP, by simp only [L, LinearMap.sub_apply, LinearMap.add_apply,
        diagEntryLinear_apply, reducedColSumLinear_apply, sub_eq_zero]; exact he⟩
    by_cases hp2 : 2 ≤ lam.parts.card
    · refine affineDim_subset_crPolytope_ker_le_sub_one tau (by omega) hr hpq hqpr L hsub
        ⟨diffWitness _ _ _ hp2 ⟨j, hj⟩, diffWitness_mem_freeDiffSubspace hp2 hr hpq ⟨j, hj⟩, ?_⟩
      simp only [L, LinearMap.sub_apply, LinearMap.add_apply, diagEntryLinear_apply,
        reducedColSumLinear_apply]; linarith [diffWitness_colFace_le hp2 hr hpq hj ht1 htj]
    · have hp1 : lam.parts.card = 1 := by omega
      by_cases hr3 : 3 ≤ r
      · obtain ⟨W, hW, _, _, hcol⟩ := exists_witness_one (q := mu.parts.card) hp1 (by omega) hr3
        refine affineDim_subset_crPolytope_ker_le_sub_one tau (by omega) hr hpq hqpr L hsub
          ⟨W, hW, ?_⟩
        simp only [L, show j = 0 by omega, show t = 1 by omega, Nat.sub_self, LinearMap.sub_apply,
          LinearMap.add_apply, diagEntryLinear_apply, reducedColSumLinear_apply]; linarith
      · exact affineDim_le_dimBound_sub_one_of_one (fun _ hX ↦ (mem_faceC_iff.mp hX).1)
          hr hpq hqpr hp1 (by omega)
  · rw [show faceC lam mu tau j t = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun _ hX ↦
      hjq (mem_faceC_iff.mp hX).2.2.2.1, Convex.affineDim_empty]; exact Nat.zero_le _

/-- Every row face `faceR lam mu tau i s` (with `1 ≤ s` and `s + i ≤ mu.parts.card`) has affine
dimension at most `dimBound p q r - 1` when `2 ≤ r` and `p ≤ q ≤ p * r`. -/
theorem affineDim_faceR_le {n r : ℕ} (lam mu : n.Partition) (tau : Fin r → ℕ)
    (hr : 2 ≤ r) (hpq : lam.parts.card ≤ mu.parts.card)
    (hqpr : mu.parts.card ≤ lam.parts.card * r) {i s : ℕ} (hs1 : 1 ≤ s)
    (hsi : s + i ≤ mu.parts.card) :
    Convex.affineDim (faceR lam mu tau i s) ≤ dimBound lam.parts.card mu.parts.card r - 1 := by
  by_cases hi1 : i + 1 < lam.parts.card
  · have hp2 : 2 ≤ lam.parts.card := by omega
    have hi : i < lam.parts.card := by omega
    let L := diagEntryLinear lam.parts.card mu.parts.card r i +
      reducedRowSumLinear lam.parts.card mu.parts.card r i (s - 1) -
      reducedRowSumLinear lam.parts.card mu.parts.card r (i + 1) s
    refine affineDim_subset_crPolytope_ker_le_sub_one tau (by omega) hr hpq hqpr L
      (fun X hX ↦ by
        rcases mem_faceR_iff.mp hX with ⟨hXP, _, _, _, _, he⟩
        exact ⟨hXP, by simp only [L, LinearMap.sub_apply, LinearMap.add_apply,
          diagEntryLinear_apply, reducedRowSumLinear_apply, sub_eq_zero]; exact he⟩)
      ⟨diffWitness _ _ _ hp2 ⟨i, hi⟩, diffWitness_mem_freeDiffSubspace hp2 hr hpq ⟨i, hi⟩, by
        simp only [L, LinearMap.sub_apply, LinearMap.add_apply, diagEntryLinear_apply,
          reducedRowSumLinear_apply]; linarith [diffWitness_rowFace_le hp2 hr hpq hi hs1 hsi]⟩
  · rw [show faceR lam mu tau i s = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun _ hX ↦
      hi1 (mem_faceR_iff.mp hX).2.2.1, Convex.affineDim_empty]; exact Nat.zero_le _

section FaceCollections

/-- Finite collection of constituent faces of `facesPlus lam mu tau ℓ`. -/
noncomputable def facesPlusFinset {n : ℕ} (lam mu : n.Partition) {r : ℕ} (tau : Fin r → ℕ)
    (ℓ : Fin lam.parts.card) : Finset (Set (Tensor3 lam.parts.card mu.parts.card r ℝ)) :=
  @Multiset.toFinset _ (Classical.decEq _) <|
    if 0 < ℓ.1 then
      ({faceP1 lam mu tau ⟨ℓ.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) ℓ.isLt⟩,
        faceP2 lam mu tau ℓ ℓ} : Multiset _) +
      (((Finset.range (lam.parts.card + 1)).filter
        (fun t ↦ 1 ≤ t ∧ t + ℓ.1 + 1 ≤ lam.parts.card)).val.map
          (fun t ↦ faceC lam mu tau (ℓ.1 - 1) t)) +
      (((Finset.range (mu.parts.card + 1)).filter
        (fun s ↦ 1 ≤ s ∧ s + ℓ.1 + 1 ≤ mu.parts.card)).val.map
          (fun s ↦ faceR lam mu tau (ℓ.1 - 1) s))
    else ({faceP2 lam mu tau ℓ ℓ} : Multiset _)

theorem facesPlusFinset_def {n : ℕ} (lam mu : n.Partition) {r : ℕ} (tau : Fin r → ℕ)
    (ℓ : Fin lam.parts.card) :
    facesPlusFinset lam mu tau ℓ = @Multiset.toFinset _ (Classical.decEq _) (
      if 0 < ℓ.1 then
        ({faceP1 lam mu tau ⟨ℓ.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) ℓ.isLt⟩,
          faceP2 lam mu tau ℓ ℓ} : Multiset _) +
        (((Finset.range (lam.parts.card + 1)).filter
          (fun t ↦ 1 ≤ t ∧ t + ℓ.1 + 1 ≤ lam.parts.card)).val.map
            (fun t ↦ faceC lam mu tau (ℓ.1 - 1) t)) +
        (((Finset.range (mu.parts.card + 1)).filter
          (fun s ↦ 1 ≤ s ∧ s + ℓ.1 + 1 ≤ mu.parts.card)).val.map
            (fun s ↦ faceR lam mu tau (ℓ.1 - 1) s))
      else ({faceP2 lam mu tau ℓ ℓ} : Multiset _)) := (rfl)

/-- `facesPlus lam mu tau ℓ` equals the union of the faces in `facesPlusFinset lam mu tau ℓ`. -/
theorem facesPlus_eq_biUnion {n : ℕ} (lam mu : n.Partition) {r : ℕ} (tau : Fin r → ℕ)
    (ℓ : Fin lam.parts.card) : facesPlus lam mu tau ℓ = ⋃ F ∈ facesPlusFinset lam mu tau ℓ, F := by
  classical
  ext X; rw [mem_facesPlus_iff, facesPlusFinset_def]; split_ifs
  · simp only [Set.mem_union, Set.mem_iUnion, Multiset.mem_toFinset, Multiset.mem_add,
      Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, Multiset.mem_map,
      Finset.mem_val, Finset.mem_filter, Finset.mem_range, exists_prop]
    refine ⟨?_, ?_⟩
    · rintro (((h | h) | ⟨t, ⟨ht1, htp⟩, hX⟩) | ⟨s, ⟨hs1, hsq⟩, hX⟩)
      · exact ⟨_, Or.inl (Or.inl (Or.inl rfl)), h⟩
      · exact ⟨_, Or.inl (Or.inl (Or.inr rfl)), h⟩
      · exact ⟨_, Or.inl (Or.inr ⟨t, ⟨Nat.lt_succ_of_le (by omega), ht1, htp⟩, rfl⟩), hX⟩
      · exact ⟨_, Or.inr ⟨s, ⟨Nat.lt_succ_of_le (by omega), hs1, hsq⟩, rfl⟩, hX⟩
    · rintro ⟨_, ((rfl | rfl) | ⟨t, ⟨_, h⟩, rfl⟩) | ⟨s, ⟨_, h⟩, rfl⟩, hX⟩ <;>
        first | exact Or.inl (Or.inl (Or.inl hX)) | exact Or.inl (Or.inl (Or.inr hX)) |
          exact Or.inl (Or.inr ⟨_, h, hX⟩) | exact Or.inr ⟨_, h, hX⟩
  · simp only [Set.mem_iUnion, Multiset.mem_toFinset, Multiset.mem_singleton, exists_prop,
      exists_eq_left]

/-- Finite collection of constituent faces of `facesMinus lam mu tau ℓ`. -/
noncomputable def facesMinusFinset {n : ℕ} (lam mu : n.Partition) {r : ℕ} (tau : Fin r → ℕ)
    (ℓ : Fin lam.parts.card) : Finset (Set (Tensor3 lam.parts.card mu.parts.card r ℝ)) :=
  @Multiset.toFinset _ (Classical.decEq _) <|
    if ℓ.1 + 1 = lam.parts.card ∧ lam.parts.card = mu.parts.card then
      ({faceP1 lam mu tau ℓ} : Multiset _)
    else
      (((Finset.range (lam.parts.card + 1)).filter
        (fun t ↦ 1 ≤ t ∧ t + ℓ.1 ≤ lam.parts.card)).val.map
          (fun t ↦ faceC lam mu tau ℓ.1 t)) +
      (((Finset.range (mu.parts.card + 1)).filter
        (fun s ↦ 1 ≤ s ∧ s + ℓ.1 ≤ mu.parts.card)).val.map
          (fun s ↦ faceR lam mu tau ℓ.1 s))

theorem facesMinusFinset_def {n : ℕ} (lam mu : n.Partition) {r : ℕ} (tau : Fin r → ℕ)
    (ℓ : Fin lam.parts.card) :
    facesMinusFinset lam mu tau ℓ = @Multiset.toFinset _ (Classical.decEq _) (
      if ℓ.1 + 1 = lam.parts.card ∧ lam.parts.card = mu.parts.card then
        ({faceP1 lam mu tau ℓ} : Multiset _)
      else
        (((Finset.range (lam.parts.card + 1)).filter
          (fun t ↦ 1 ≤ t ∧ t + ℓ.1 ≤ lam.parts.card)).val.map
            (fun t ↦ faceC lam mu tau ℓ.1 t)) +
        (((Finset.range (mu.parts.card + 1)).filter
          (fun s ↦ 1 ≤ s ∧ s + ℓ.1 ≤ mu.parts.card)).val.map
            (fun s ↦ faceR lam mu tau ℓ.1 s))) := (rfl)

/-- `facesMinus lam mu tau ℓ` equals the union of the faces in `facesMinusFinset lam mu tau ℓ`. -/
theorem facesMinus_eq_biUnion {n : ℕ} (lam mu : n.Partition) {r : ℕ} (tau : Fin r → ℕ)
    (ℓ : Fin lam.parts.card) :
    facesMinus lam mu tau ℓ = ⋃ F ∈ facesMinusFinset lam mu tau ℓ, F := by
  classical
  ext X; rw [mem_facesMinus_iff, facesMinusFinset_def]; split_ifs
  · simp only [Set.mem_iUnion, Multiset.mem_toFinset, Multiset.mem_singleton, exists_prop,
      exists_eq_left]
  · simp only [Set.mem_union, Set.mem_iUnion, Multiset.mem_toFinset, Multiset.mem_add,
      Multiset.mem_map, Finset.mem_val, Finset.mem_filter, Finset.mem_range, exists_prop]
    refine ⟨?_, ?_⟩
    · rintro (⟨t, ⟨ht1, htp⟩, hX⟩ | ⟨s, ⟨hs1, hsq⟩, hX⟩)
      · exact ⟨_, Or.inl ⟨t, ⟨Nat.lt_succ_of_le (by omega), ht1, htp⟩, rfl⟩, hX⟩
      · exact ⟨_, Or.inr ⟨s, ⟨Nat.lt_succ_of_le (by omega), hs1, hsq⟩, rfl⟩, hX⟩
    · rintro ⟨_, (⟨t, ⟨_, h⟩, rfl⟩ | ⟨s, ⟨_, h⟩, rfl⟩), hX⟩ <;>
        first | exact Or.inl ⟨_, h, hX⟩ | exact Or.inr ⟨_, h, hX⟩

/-- Every constituent face `F ∈ facesPlusFinset lam mu tau ℓ` is an exposed face of
`crPolytope lam mu tau` of affine dimension at most `dimBound p q r - 1`. -/
theorem facesPlus_components_isFace_and_affineDim_le {n r : ℕ} (lam mu : n.Partition)
    (tau : Fin r → ℕ) (hr : 2 ≤ r) (hpq : lam.parts.card ≤ mu.parts.card)
    (hqpr : mu.parts.card ≤ lam.parts.card * r) (ℓ : Fin lam.parts.card) :
    ∀ F ∈ facesPlusFinset lam mu tau ℓ, Convex.IsFace (crPolytope lam mu tau) F ∧
      Convex.affineDim F ≤ dimBound lam.parts.card mu.parts.card r - 1 := by
  classical
  intro F hF; rw [facesPlusFinset_def] at hF; split_ifs at hF
  · simp only [Multiset.mem_toFinset, Multiset.mem_add, Multiset.insert_eq_cons,
      Multiset.mem_cons, Multiset.mem_singleton, Multiset.mem_map, Finset.mem_val,
      Finset.mem_filter, Finset.mem_range] at hF
    rcases hF with ((rfl | rfl) | ⟨t, ⟨_, ht1, htp⟩, rfl⟩) | ⟨s, ⟨_, hs1, hsq⟩, rfl⟩
    · exact ⟨isFace_faceP1 lam mu tau _, affineDim_faceP1_le lam mu tau hr hpq hqpr _⟩
    · exact ⟨isFace_faceP2 lam mu tau ℓ ℓ, affineDim_faceP2_diag_le lam mu tau hr hpq hqpr ℓ⟩
    · exact ⟨isFace_faceC hpq tau (ℓ.1 - 1) t,
        affineDim_faceC_le lam mu tau hr hpq hqpr ht1 (by omega)⟩
    · exact ⟨isFace_faceR hpq tau (ℓ.1 - 1) s,
        affineDim_faceR_le lam mu tau hr hpq hqpr hs1 (by omega)⟩
  · simp only [Multiset.mem_toFinset, Multiset.mem_singleton] at hF; subst hF
    exact ⟨isFace_faceP2 lam mu tau ℓ ℓ, affineDim_faceP2_diag_le lam mu tau hr hpq hqpr ℓ⟩

/-- Every constituent face `F ∈ facesMinusFinset lam mu tau ℓ` is an exposed face of
`crPolytope lam mu tau` of affine dimension at most `dimBound p q r - 1`. -/
theorem facesMinus_components_isFace_and_affineDim_le {n r : ℕ} (lam mu : n.Partition)
    (tau : Fin r → ℕ) (hr : 2 ≤ r) (hpq : lam.parts.card ≤ mu.parts.card)
    (hqpr : mu.parts.card ≤ lam.parts.card * r) (ℓ : Fin lam.parts.card) :
    ∀ F ∈ facesMinusFinset lam mu tau ℓ, Convex.IsFace (crPolytope lam mu tau) F ∧
      Convex.affineDim F ≤ dimBound lam.parts.card mu.parts.card r - 1 := by
  classical
  intro F hF; rw [facesMinusFinset_def] at hF; split_ifs at hF
  · simp only [Multiset.mem_toFinset, Multiset.mem_singleton] at hF; subst hF
    exact ⟨isFace_faceP1 lam mu tau ℓ, affineDim_faceP1_le lam mu tau hr hpq hqpr ℓ⟩
  · simp only [Multiset.mem_toFinset, Multiset.mem_add, Multiset.mem_map, Finset.mem_val,
      Finset.mem_filter, Finset.mem_range] at hF
    rcases hF with ⟨t, ⟨_, ht1, htp⟩, rfl⟩ | ⟨s, ⟨_, hs1, hsq⟩, rfl⟩
    · exact ⟨isFace_faceC hpq tau ℓ.1 t, affineDim_faceC_le lam mu tau hr hpq hqpr ht1 htp⟩
    · exact ⟨isFace_faceR hpq tau ℓ.1 s, affineDim_faceR_le lam mu tau hr hpq hqpr hs1 hsq⟩

end FaceCollections

end WitnessAndFaceBounds

/-! ### Main efficient face formula (`teor:kron-eficiente`) and remarks -/

section MainTheoremAndRemarks

/-- Alternating face-count identity for Kronecker coefficients. -/
theorem spechtKroneckerCoeff_eq_sum_faces_diff_eq {n : ℕ} (lam mu nu : n.Partition)
    (hr : 2 ≤ nu.parts.card) (hpq : lam.parts.card ≤ mu.parts.card) (ℓ : Fin lam.parts.card) :
    (TauCeti.spechtKroneckerCoeff lam mu nu : ℤ) =
      ∑ σ ∈ validJTPerms nu, (Equiv.Perm.sign σ : ℤ) *
        ((intPointCount (facesPlus lam mu (pairComp nu σ) ℓ) : ℤ) -
          (intPointCount (facesMinus lam mu (pairCompBar nu σ) ℓ) : ℤ)) := by
  rw [spechtKroneckerCoeff_eq_sum_pairComp_diff lam mu nu hr]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  have h1 : pairComp nu σ ⟨1, hr⟩ = pairCompBar nu σ ⟨1, hr⟩ + 1 := by
    have hpos := pairComp_one_pos hσ; have hbar := pairCompBar_one_eq nu σ hr; omega
  have h2 : ∀ k : Fin nu.parts.card, 2 ≤ k.1 → pairCompBar nu σ k = pairComp nu σ k := by
    intro k hk; rw [show k = ⟨(k.1 - 2) + 2, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact pairCompBar_tail_eq nu σ (by omega)
  rw [intPointCount_crPolytope_sub_eq_faces lam mu hr hpq (pairCompBar_zero_eq nu σ hr) h1 h2 ℓ]

/-- **Main dimension-reduction theorem**:
$g(\lambda, \mu, \nu)$ equals the signed alternating sum of integer points in $F^+_\ell$ and
$F^-_\ell$, whose constituent pieces are exposed faces of affine dimension at most
$p q r - \binom{p}{2} - \binom{q}{2} - (p + q + r) + 1$. -/
theorem spechtKroneckerCoeff_eq_sum_faces_diff {n : ℕ} (lam mu nu : n.Partition)
    (hr : 2 ≤ nu.parts.card) (hpq : lam.parts.card ≤ mu.parts.card)
    (hqpr : mu.parts.card ≤ lam.parts.card * nu.parts.card) (ℓ : Fin lam.parts.card) :
    (TauCeti.spechtKroneckerCoeff lam mu nu : ℤ) =
      ∑ σ ∈ validJTPerms nu, (Equiv.Perm.sign σ : ℤ) *
        ((intPointCount (facesPlus lam mu (pairComp nu σ) ℓ) : ℤ) -
          (intPointCount (facesMinus lam mu (pairCompBar nu σ) ℓ) : ℤ)) ∧
    ∀ σ ∈ validJTPerms nu,
      (∀ F ∈ facesPlusFinset lam mu (pairComp nu σ) ℓ,
        Convex.IsFace (crPolytope lam mu (pairComp nu σ)) F ∧
          Convex.affineDim F ≤ dimBound lam.parts.card mu.parts.card nu.parts.card - 1) ∧
      (∀ F ∈ facesMinusFinset lam mu (pairCompBar nu σ) ℓ,
        Convex.IsFace (crPolytope lam mu (pairCompBar nu σ)) F ∧
          Convex.affineDim F ≤ dimBound lam.parts.card mu.parts.card nu.parts.card - 1) :=
  ⟨spechtKroneckerCoeff_eq_sum_faces_diff_eq lam mu nu hr hpq ℓ, fun σ _ ↦
    ⟨facesPlus_components_isFace_and_affineDim_le lam mu (pairComp nu σ) hr hpq hqpr ℓ,
     facesMinus_components_isFace_and_affineDim_le lam mu (pairCompBar nu σ) hr hpq hqpr ℓ⟩⟩

/-- Integer evaluation of `dimBound p q r - 1` when `2 ≤ p`, `2 ≤ r`, and `p ≤ q ≤ p * r`. -/
theorem dimBound_sub_one_eq {p q r : ℕ} (hp2 : 2 ≤ p) (hr : 2 ≤ r) (hpq : p ≤ q)
    (hqpr : q ≤ p * r) : ((dimBound p q r - 1 : ℕ) : ℤ) =
      (p * q * r : ℤ) - p.choose 2 - q.choose 2 - (p + q + r) + 1 := by
  have h2 := two_le_dimBound_of_two_le hp2 hr hpq hqpr
  have h1 : 1 ≤ dimBound p q r := by omega
  have hle : p.choose 2 + q.choose 2 + (p + q + r) ≤ p * q * r := by rw [dimBound_def] at h2; omega
  rw [Nat.cast_sub h1, dimBound_def, Nat.sub_sub, Nat.sub_sub, Nat.cast_sub (by omega),
    Nat.cast_one]; push_cast; ring

/-- Baldoni–Vergne quasi-polynomial degree bound
$p q r - \binom{p}{2} - \binom{q}{2} - \binom{r}{2} - (p + q + r) + 2$. -/
def baldoniVergneBound (p q r : ℕ) : ℕ :=
  p * q * r + 2 - p.choose 2 - q.choose 2 - r.choose 2 - (p + q + r)

theorem baldoniVergneBound_def (p q r : ℕ) :
    baldoniVergneBound p q r =
      p * q * r + 2 - p.choose 2 - q.choose 2 - r.choose 2 - (p + q + r) := (rfl)

/-- When `r = 2`, `dimBound p q 2 - 1` equals `baldoniVergneBound p q 2`. -/
theorem dimBound_sub_one_eq_baldoniVergneBound_two (p q : ℕ) :
    dimBound p q 2 - 1 = baldoniVergneBound p q 2 := by
  rw [dimBound_def, baldoniVergneBound_def, show (2 : ℕ).choose 2 = 1 by decide]; omega

/-- For `(p, q, r) = (3, 6, 3)`, `dimBound 3 6 3 - 1 = 25`. -/
theorem dimBound_three_six_three_sub_one : dimBound 3 6 3 - 1 = 25 := by
  rw [dimBound_three_six_three]

end MainTheoremAndRemarks

end Papers.arxiv_2510_16278
