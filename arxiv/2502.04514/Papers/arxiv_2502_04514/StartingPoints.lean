module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakob Moosbauer, Michael Poole, "Flip
   Graphs with Symmetry and New Matrix Multiplication Schemes", arXiv:2502.04514,
   https://arxiv.org/abs/2502.04514. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Partition.Finpartition
public import PaperLib.LinearAlgebra.Matrix.BilinearScheme
public import Papers.arxiv_2502_04514.FlipGraph

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Strassen's Symmetric Scheme and Diagonal Starting Points (Lemma 7)

This module formalizes the `2 × 2` Strassen symmetry example from Section 2 (`main.tex:153-181`,
`209-221`, `277-286`) and the diagonal-partition starting points from Section 4
(`main.tex:500-561`) of Jakob Moosbauer and Michael Poole, *Flip Graphs with Symmetry and New
Matrix Multiplication Schemes* (`arXiv:2502.04514`):

* Strassen's `2 × 2` rank-7 scheme `strassenScheme K` (`main.tex:211-221`), its exact equivalence
  with `Matrix.BilinearMulScheme.strassen` from `PaperLib.LinearAlgebra.Matrix.BilinearScheme`,
  its `C₃ × ℤ₂`-invariance and orbit decomposition (`main.tex:279-285`), and the resulting
  `Cslib.Tensor.Rank 7` bound on `Cslib.Tensor.mm 2 2 2`.
* Definition 6 (`\label{def:starting-point}`, `main.tex:510-522`): diagonal partition starting
  points `startingPoint K P = startingPointFullOrbits K P ∪ diagPartitionTensors K P`.
* Lemma 7 (`main.tex:526-561`): for `G = C₃` (any partition) and `G = C₃ × ℤ₂` (any
  reversal-invariant partition), `startingPoint K P` is a `G`-invariant matrix multiplication
  scheme and every `s ∈ startingPointFullOrbits K P` has full orbit size `|G|`.
-/

public section

namespace Papers.arxiv_2502_04514

section ReversalHelpers

variable {n : ℕ} {K : Type*} [CommRing K]

/-- Reversal `revMat` distributes over matrix addition. -/
theorem revMat_add (A B : Matrix (Fin n) (Fin n) K) :
    revMat (A + B) = revMat A + revMat B := by
  ext r c
  simp [revMat_apply]

/-- Reversal `revMat` distributes over matrix subtraction. -/
theorem revMat_sub (A B : Matrix (Fin n) (Fin n) K) :
    revMat (A - B) = revMat A - revMat B := by
  ext r c
  simp [revMat_apply]

/-- Reversal `revMat` maps the matrix unit `E_{i, j}` to `E_{rev i, rev j}`. -/
theorem revMat_matUnit (i j : Fin n) :
    revMat (matUnit (K := K) i j) = matUnit (Fin.rev i) (Fin.rev j) := by
  ext r c
  simp only [revMat_apply, matUnit_apply]
  have h1 : (i = Fin.rev r ∧ j = Fin.rev c) ↔ (Fin.rev i = r ∧ Fin.rev j = c) := by
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by rw [h1, Fin.rev_rev], by rw [h2, Fin.rev_rev]⟩
    · rintro ⟨h1, h2⟩; exact ⟨by rw [← h1, Fin.rev_rev], by rw [← h2, Fin.rev_rev]⟩
  exact if_congr h1 rfl rfl

/-- If the stabilizer of `s` in `G` is trivial, then `orbitFinset G s` has full cardinality
`Nat.card G`. -/
theorem orbitFinset_card_eq_natCard_of_trivial_stab
    (G : Subgroup (SymmetryGroup n K)) [Finite G] {s : MatTensor n K}
    (htriv : ∀ g ∈ G, g • s = s → g = 1) :
    (orbitFinset G s).card = Nat.card G := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hmul := orbitFinset_card_mul_stab_eq_natCard G s
  have hstab_eq : (Finset.univ.filter fun h : G ↦ (h : SymmetryGroup n K) • s = s) = {1} := by
    ext ⟨g, hg⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hfix
      exact Subtype.ext (htriv g hg hfix)
    · intro h1
      have hg1 : g = 1 := congrArg Subtype.val h1
      rw [hg1, one_smul]
  rw [hstab_eq, Finset.card_singleton, mul_one] at hmul
  exact hmul

end ReversalHelpers

section StrassenScheme

/-- The `l`-th rank-one tensor of Strassen's `2 × 2` matrix multiplication scheme in symmetric
tensor form (`main.tex:213-220`). Index `0` is the `C₃ × ℤ₂`-fixed diagonal term, indices
`1, 2, 3` form the first `C₃`-orbit, and indices `4, 5, 6` form its `ℤ₂`-reversed image. -/
def strassenTerm (K : Type*) [CommRing K] : Fin 7 → MatTensor 2 K
  | 0 => pureTensor (matUnit 0 0 + matUnit 1 1) (matUnit 0 0 + matUnit 1 1)
      (matUnit 0 0 + matUnit 1 1)
  | 1 => pureTensor (matUnit 0 0) (matUnit 0 1 - matUnit 1 1) (matUnit 1 0 + matUnit 1 1)
  | 2 => pureTensor (matUnit 1 0 + matUnit 1 1) (matUnit 0 0) (matUnit 0 1 - matUnit 1 1)
  | 3 => pureTensor (matUnit 0 1 - matUnit 1 1) (matUnit 1 0 + matUnit 1 1) (matUnit 0 0)
  | 4 => pureTensor (matUnit 1 1) (matUnit 1 0 - matUnit 0 0) (matUnit 0 0 + matUnit 0 1)
  | 5 => pureTensor (matUnit 0 0 + matUnit 0 1) (matUnit 1 1) (matUnit 1 0 - matUnit 0 0)
  | 6 => pureTensor (matUnit 1 0 - matUnit 0 0) (matUnit 0 0 + matUnit 0 1) (matUnit 1 1)

/-- Explicit formula for the `C₃ × ℤ₂`-fixed diagonal term `strassenTerm K 0`. -/
theorem strassenTerm_zero (K : Type*) [CommRing K] :
    strassenTerm K 0 =
      pureTensor (matUnit 0 0 + matUnit 1 1) (matUnit 0 0 + matUnit 1 1)
        (matUnit 0 0 + matUnit 1 1) := by
  rfl

/-- Explicit formula for the seventh term `strassenTerm K 6`. -/
theorem strassenTerm_six (K : Type*) [CommRing K] :
    strassenTerm K 6 =
      pureTensor (matUnit 1 0 - matUnit 0 0) (matUnit 0 0 + matUnit 0 1) (matUnit 1 1) := by
  rfl

/-- Permutation aligning `Matrix.BilinearMulScheme.strassen` (`PaperLib`) with `strassenTerm`. -/
private def strassenIdxEquiv : Fin 7 ≃ Fin 7 where
  toFun
    | 0 => 0
    | 1 => 2
    | 2 => 1
    | 3 => 4
    | 4 => 5
    | 5 => 6
    | 6 => 3
  invFun
    | 0 => 0
    | 1 => 2
    | 2 => 1
    | 3 => 6
    | 4 => 3
    | 5 => 4
    | 6 => 5
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma pureTensor_congr {n : ℕ} {K : Type*} [CommRing K]
    {A₁ A₂ B₁ B₂ C₁ C₂ : Matrix (Fin n) (Fin n) K}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (hC : C₁ = C₂) :
    pureTensor A₁ B₁ C₁ = pureTensor A₂ B₂ C₂ := by
  rw [hA, hB, hC]

private lemma strassenTerm_eq_paperLib (K : Type*) [CommRing K] (j : Fin 7) :
    strassenTerm K (strassenIdxEquiv j) =
      pureTensor
        ((Matrix.BilinearMulScheme.strassen.leftWeight j).map (Int.cast : ℤ → K))
        ((Matrix.BilinearMulScheme.strassen.rightWeight j).map (Int.cast : ℤ → K))
        ((Matrix.BilinearMulScheme.strassen.outWeight j).transpose.map (Int.cast : ℤ → K)) := by
  have hcast : ∀ (M N : Matrix (Fin 2) (Fin 2) ℤ), M = N →
      M.map (Int.cast : ℤ → K) = N.map (Int.cast : ℤ → K) := fun _ _ h ↦ by rw [h]
  have hmat : ∀ (i j : Fin 2),
      matUnit (K := K) i j = (matUnit (K := ℤ) i j).map (Int.cast : ℤ → K) := fun i j ↦ by
    ext r c; simp only [Matrix.map_apply, matUnit_apply]; split_ifs <;> simp
  have hadd : ∀ (A B : Matrix (Fin 2) (Fin 2) ℤ),
      A.map (Int.cast : ℤ → K) + B.map (Int.cast : ℤ → K) =
        (A + B).map (Int.cast : ℤ → K) := fun A B ↦ by
    ext r c; simp
  have hsub : ∀ (A B : Matrix (Fin 2) (Fin 2) ℤ),
      A.map (Int.cast : ℤ → K) - B.map (Int.cast : ℤ → K) =
        (A - B).map (Int.cast : ℤ → K) := fun A B ↦ by
    ext r c; simp
  fin_cases j <;>
    · dsimp only [strassenTerm, strassenIdxEquiv]
      simp only [hmat, hadd, hsub]
      refine pureTensor_congr (hcast _ _ ?_) (hcast _ _ ?_) (hcast _ _ ?_) <;>
        · ext r c
          fin_cases r <;> fin_cases c <;> decide

/-- The sum of the seven Strassen tensors in `main.tex:213-220` agrees with the tensorization of
`Matrix.BilinearMulScheme.strassen` from `PaperLib.LinearAlgebra.Matrix.BilinearScheme`. -/
theorem sum_strassenTerm_eq_paperLib (K : Type*) [CommRing K] :
    (∑ l : Fin 7, strassenTerm K l) =
      ∑ j : Fin 7,
        pureTensor
          ((Matrix.BilinearMulScheme.strassen.leftWeight j).map (Int.cast : ℤ → K))
          ((Matrix.BilinearMulScheme.strassen.rightWeight j).map (Int.cast : ℤ → K))
          ((Matrix.BilinearMulScheme.strassen.outWeight j).transpose.map (Int.cast : ℤ → K)) := by
  rw [← Equiv.sum_comp strassenIdxEquiv]
  exact Finset.sum_congr rfl fun j _ ↦ strassenTerm_eq_paperLib K j

/-- Strassen's seven rank-one tensors sum to `matMulTensor 2 K` over every commutative ring `K`
(`main.tex:211-221`), proved via `Matrix.BilinearMulScheme.satisfiesBrent_strassen`. -/
theorem sum_strassenTerm_eq_matMulTensor (K : Type*) [CommRing K] :
    (∑ l : Fin 7, strassenTerm K l) = matMulTensor 2 K := by
  rw [sum_strassenTerm_eq_paperLib]
  apply ext_toCslibTensor
  intro a b c
  simp only [map_sum, Finset.sum_apply, toCslibTensor_pureTensor,
    toCslibTensor_matMulTensor_apply, Matrix.map_apply, Matrix.transpose_apply]
  have hcast :
      (∑ j : Fin 7,
        ((Matrix.BilinearMulScheme.strassen.leftWeight j a.1 a.2 : ℤ) : K) *
        ((Matrix.BilinearMulScheme.strassen.rightWeight j b.1 b.2 : ℤ) : K) *
        ((Matrix.BilinearMulScheme.strassen.outWeight j c.2 c.1 : ℤ) : K)) =
      ((∑ j : Fin 7,
        Matrix.BilinearMulScheme.strassen.outWeight j c.2 c.1 *
        Matrix.BilinearMulScheme.strassen.leftWeight j a.1 a.2 *
        Matrix.BilinearMulScheme.strassen.rightWeight j b.1 b.2 : ℤ) : K) := by
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hcast, Matrix.BilinearMulScheme.satisfiesBrent_strassen c.2 a.1 a.2 b.1 c.1 b.2]
  by_cases h1 : a.1 = c.2 <;> by_cases h2 : a.2 = b.1 <;> by_cases h3 : b.2 = c.1 <;>
    simp [h1, h2, h3, eq_comm]

/-- Distinguishing coordinate triple for each of the seven Strassen tensors. -/
private def strassenProbe : Fin 7 → (Fin 2 × Fin 2) × (Fin 2 × Fin 2) × (Fin 2 × Fin 2)
  | 0 => ((0, 0), (0, 0), (0, 0))
  | 1 => ((0, 0), (0, 1), (1, 0))
  | 2 => ((1, 0), (0, 0), (0, 1))
  | 3 => ((0, 1), (1, 0), (0, 0))
  | 4 => ((1, 1), (1, 0), (0, 1))
  | 5 => ((0, 1), (1, 1), (1, 0))
  | 6 => ((1, 0), (0, 1), (1, 1))

private lemma toCslibTensor_strassenTerm_probe (K : Type*) [CommRing K] (l l' : Fin 7) :
    let p := strassenProbe l
    toCslibTensor 2 K (strassenTerm K l') p.1 p.2.1 p.2.2 = if l' = l then 1 else 0 := by
  fin_cases l <;> fin_cases l' <;>
    simp [strassenProbe, strassenTerm]

/-- Over every nontrivial commutative ring `K`, all seven Strassen tensors are pairwise distinct. -/
theorem strassenTerm_injective (K : Type*) [CommRing K] [Nontrivial K] :
    Function.Injective (strassenTerm K) := by
  intro l₁ l₂ h
  by_contra hne
  let p := strassenProbe l₁
  have hc := congrFun (congrFun (congrFun (congrArg (toCslibTensor 2 K) h) p.1) p.2.1) p.2.2
  have h1 := toCslibTensor_strassenTerm_probe K l₁ l₁
  have h2 := toCslibTensor_strassenTerm_probe K l₁ l₂
  dsimp only [p] at hc h1 h2
  simp only [↓reduceIte] at h1
  simp only [Ne.symm hne, ↓reduceIte] at h2
  rw [h1, h2] at hc
  exact one_ne_zero hc

/-- Strassen's `2 × 2` matrix multiplication scheme as a 7-element `Finset` (`main.tex:211-221`). -/
def strassenScheme (K : Type*) [CommRing K] [DecidableEq (MatTensor 2 K)] :
    Finset (MatTensor 2 K) :=
  (Finset.univ : Finset (Fin 7)).image (strassenTerm K)

/-- Membership characterization for `strassenScheme K`. -/
theorem mem_strassenScheme_iff (K : Type*) [CommRing K] [DecidableEq (MatTensor 2 K)]
    {t : MatTensor 2 K} :
    t ∈ strassenScheme K ↔ ∃ l : Fin 7, strassenTerm K l = t := by
  simp [strassenScheme]

/-- The zero tensor does not belong to `strassenScheme K` over any nontrivial ring `K`. -/
theorem zero_not_mem_strassenScheme (K : Type*) [CommRing K] [Nontrivial K]
    [DecidableEq (MatTensor 2 K)] :
    (0 : MatTensor 2 K) ∉ strassenScheme K := by
  intro h0
  rcases (mem_strassenScheme_iff K).mp h0 with ⟨l, hl⟩
  let p := strassenProbe l
  have hc := congrFun (congrFun (congrFun (congrArg (toCslibTensor 2 K) hl) p.1) p.2.1) p.2.2
  have hp := toCslibTensor_strassenTerm_probe K l l
  dsimp only [p] at hc hp
  simp only [↓reduceIte] at hp
  rw [hp, map_zero] at hc
  exact one_ne_zero hc

/-- `strassenScheme K` has cardinality `7` over every nontrivial commutative ring `K`. -/
theorem strassenScheme_card (K : Type*) [CommRing K] [Nontrivial K]
    [DecidableEq (MatTensor 2 K)] :
    (strassenScheme K).card = 7 := by
  rw [strassenScheme, Finset.card_image_of_injective _ (strassenTerm_injective K),
    Finset.card_univ, Fintype.card_fin]

/-- `strassenScheme K` is a valid `2 × 2` matrix multiplication scheme over every nontrivial
commutative ring `K`. -/
theorem strassenScheme_isMatMulScheme (K : Type*) [CommRing K] [Nontrivial K]
    [DecidableEq (MatTensor 2 K)] :
    IsMatMulScheme (strassenScheme K) := by
  rw [isMatMulScheme_iff]
  refine ⟨?_, ?_⟩
  · intro t ht
    rcases Finset.mem_image.mp ht with ⟨l, _, rfl⟩
    fin_cases l <;> exact isRankOne_pureTensor _ _ _
  · rw [strassenScheme,
      Finset.sum_image (fun a _ b _ h ↦ strassenTerm_injective K h)]
    exact sum_strassenTerm_eq_matMulTensor K

/-- Strassen's scheme certifies `Cslib.Tensor.Rank 7` for `Cslib.Tensor.mm 2 2 2` over every
nontrivial commutative ring `K`. -/
theorem cslibTensorRank_strassen (K : Type*) [CommRing K] [Nontrivial K] :
    Cslib.Tensor.Rank 7 (Cslib.Tensor.mm 2 2 2 : Cslib.Tensor K _ _ _) := by
  classical
  have hS := strassenScheme_isMatMulScheme K
  have hcard := strassenScheme_card K
  simpa only [hcard] using hS.cslibTensorRank

/-- Index permutation of `Fin 7` induced by the cyclic generator `symC3Gen 2 K` on
`strassenTerm K`. -/
def strassenC3Perm : Fin 7 → Fin 7
  | 0 => 0
  | 1 => 3
  | 2 => 1
  | 3 => 2
  | 4 => 6
  | 5 => 4
  | 6 => 5

/-- Index permutation of `Fin 7` induced by the reversal generator `symZ2Gen 2 K` on
`strassenTerm K`. -/
def strassenZ2Perm : Fin 7 → Fin 7
  | 0 => 0
  | 1 => 4
  | 2 => 5
  | 3 => 6
  | 4 => 1
  | 5 => 2
  | 6 => 3

/-- The cyclic generator `symC3Gen 2 K` permutes Strassen's seven tensors. -/
theorem symC3Gen_smul_strassenTerm (K : Type*) [CommRing K] (l : Fin 7) :
    symC3Gen 2 K • strassenTerm K l = strassenTerm K (strassenC3Perm l) := by
  fin_cases l <;> simp [strassenTerm, strassenC3Perm, symC3Gen_smul_pureTensor]

/-- The reversal generator `symZ2Gen 2 K` permutes Strassen's seven tensors. -/
theorem symZ2Gen_smul_strassenTerm (K : Type*) [CommRing K] (l : Fin 7) :
    symZ2Gen 2 K • strassenTerm K l = strassenTerm K (strassenZ2Perm l) := by
  have hrev0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have hrev1 : Fin.rev (1 : Fin 2) = 0 := rfl
  fin_cases l <;>
    simp only [strassenTerm, strassenZ2Perm, symZ2Gen_smul_pureTensor, revMat_add, revMat_sub,
      revMat_matUnit, hrev0, hrev1, add_comm]

/-- Strassen's diagonal term `strassenTerm K 0` is fixed by every element of `C₃ × ℤ₂`. -/
theorem symC3Z2_smul_strassenTerm_zero (K : Type*) [CommRing K]
    {g : SymmetryGroup 2 K} (hg : g ∈ symC3Z2 2 K) :
    g • strassenTerm K 0 = strassenTerm K 0 := by
  rcases (mem_symC3Z2_iff g).mp hg with ⟨c, hc, z, hz, rfl⟩
  rw [mul_smul]
  have hz0 : z • strassenTerm K 0 = strassenTerm K 0 := by
    rcases (mem_symZ2_iff z).mp hz with rfl | rfl
    · exact one_smul _ _
    · exact symZ2Gen_smul_strassenTerm K 0
  rw [hz0]
  rcases (mem_symC3_iff c).mp hc with rfl | rfl | rfl
  · exact one_smul _ _
  · exact symC3Gen_smul_strassenTerm K 0
  · rw [sq, mul_smul, symC3Gen_smul_strassenTerm, symC3Gen_smul_strassenTerm]
    rfl

/-- Strassen's scheme is invariant under `C₃ × ℤ₂` (`main.tex:277-285`). -/
theorem strassenScheme_isGInvariant (K : Type*) [CommRing K] [DecidableEq (MatTensor 2 K)] :
    IsGInvariant (symC3Z2 2 K) (strassenScheme K) := by
  rw [isGInvariant_iff]
  intro g hg t ht
  rcases Finset.mem_image.mp ht with ⟨l, _, rfl⟩
  rcases (mem_symC3Z2_iff g).mp hg with ⟨c, hc, z, hz, rfl⟩
  rw [mul_smul]
  have hz_mem : ∃ l₁ : Fin 7, z • strassenTerm K l = strassenTerm K l₁ := by
    rcases (mem_symZ2_iff z).mp hz with rfl | rfl
    · exact ⟨l, one_smul _ _⟩
    · exact ⟨strassenZ2Perm l, symZ2Gen_smul_strassenTerm K l⟩
  rcases hz_mem with ⟨l₁, hl₁⟩
  rw [hl₁]
  rcases (mem_symC3_iff c).mp hc with rfl | rfl | rfl
  · rw [one_smul]
    exact Finset.mem_image.mpr ⟨l₁, Finset.mem_univ _, rfl⟩
  · rw [symC3Gen_smul_strassenTerm]
    exact Finset.mem_image.mpr ⟨strassenC3Perm l₁, Finset.mem_univ _, rfl⟩
  · rw [sq, mul_smul, symC3Gen_smul_strassenTerm, symC3Gen_smul_strassenTerm]
    exact Finset.mem_image.mpr ⟨strassenC3Perm (strassenC3Perm l₁), Finset.mem_univ _, rfl⟩

/-- The `C₃ × ℤ₂`-orbit of Strassen's second term consists of the six non-fixed Strassen tensors
(`main.tex:279-285`). -/
theorem orbitFinset_strassenTerm_one (K : Type*) [CommRing K] [DecidableEq (MatTensor 2 K)] :
    orbitFinset (symC3Z2 2 K) (strassenTerm K 1) =
      {strassenTerm K 1, strassenTerm K 2, strassenTerm K 3,
       strassenTerm K 4, strassenTerm K 5, strassenTerm K 6} := by
  ext x
  simp only [mem_orbitFinset_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨g, hg, rfl⟩
    rcases (mem_symC3Z2_iff g).mp hg with ⟨c, hc, z, hz, rfl⟩
    rw [mul_smul]
    rcases (mem_symZ2_iff z).mp hz with rfl | rfl <;>
      rcases (mem_symC3_iff c).mp hc with rfl | rfl | rfl <;>
      simp [sq, mul_smul, symZ2Gen_smul_strassenTerm, symC3Gen_smul_strassenTerm,
        strassenZ2Perm, strassenC3Perm]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨1, (symC3Z2 2 K).one_mem, one_smul _ _⟩
    · refine ⟨(symC3Gen 2 K) ^ 2, (symC3Z2 2 K).pow_mem
        (symC3_le_symC3Z2 2 K (symC3Gen_mem_symC3 2 K)) 2, ?_⟩
      simp [sq, mul_smul, symC3Gen_smul_strassenTerm, strassenC3Perm]
    · refine ⟨symC3Gen 2 K, symC3_le_symC3Z2 2 K (symC3Gen_mem_symC3 2 K), ?_⟩
      simp [symC3Gen_smul_strassenTerm, strassenC3Perm]
    · refine ⟨symZ2Gen 2 K, symZ2_le_symC3Z2 2 K (symZ2Gen_mem_symZ2 2 K), ?_⟩
      simp [symZ2Gen_smul_strassenTerm, strassenZ2Perm]
    · refine ⟨(symC3Gen 2 K) ^ 2 * symZ2Gen 2 K, (symC3Z2 2 K).mul_mem
        ((symC3Z2 2 K).pow_mem (symC3_le_symC3Z2 2 K (symC3Gen_mem_symC3 2 K)) 2)
        (symZ2_le_symC3Z2 2 K (symZ2Gen_mem_symZ2 2 K)), ?_⟩
      simp [sq, mul_smul, symZ2Gen_smul_strassenTerm, symC3Gen_smul_strassenTerm,
        strassenZ2Perm, strassenC3Perm]
    · refine ⟨symC3Gen 2 K * symZ2Gen 2 K, (symC3Z2 2 K).mul_mem
        (symC3_le_symC3Z2 2 K (symC3Gen_mem_symC3 2 K))
        (symZ2_le_symC3Z2 2 K (symZ2Gen_mem_symZ2 2 K)), ?_⟩
      simp [mul_smul, symZ2Gen_smul_strassenTerm, symC3Gen_smul_strassenTerm,
        strassenZ2Perm, strassenC3Perm]

/-- Exact `C₃ × ℤ₂`-orbit decomposition of Strassen's algorithm (`main.tex:279-285`):
`strassenScheme K = {t₀} ∪ (C₃ × ℤ₂) · t₁`. -/
theorem strassenScheme_eq_orbit_decomp (K : Type*) [CommRing K] [DecidableEq (MatTensor 2 K)] :
    strassenScheme K = {strassenTerm K 0} ∪ orbitFinset (symC3Z2 2 K) (strassenTerm K 1) := by
  rw [orbitFinset_strassenTerm_one]
  ext x
  simp only [strassenScheme, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_singleton, Finset.mem_insert]
  constructor
  · rintro ⟨l, rfl⟩
    fin_cases l <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩

/-- Strassen's `2 × 2` scheme packaged as a `symC3Z2 2 K`-invariant scheme. -/
noncomputable def strassenGScheme (K : Type*) [Field K] :
    GInvariantScheme 2 K (symC3Z2 2 K) := by
  classical
  exact
    { tensors := strassenScheme K
      isScheme := strassenScheme_isMatMulScheme K
      isInvariant := strassenScheme_isGInvariant K }

/-- The underlying `Finset` of `strassenGScheme K` is `strassenScheme K`. -/
theorem strassenGScheme_tensors (K : Type*) [Field K] :
    (strassenGScheme K).tensors = by classical exact strassenScheme K := by
  classical
  rfl

end StrassenScheme

section DiagonalStartingPoints

variable {n : ℕ}

/-- A partition `P` of `Fin n` is reversal-invariant if `p ↦ {n - 1 - i | i ∈ p}` preserves
`P.parts` (Definition 6, `main.tex:512-513`). -/
def IsRevInvariantPartition (P : Finpartition (Finset.univ : Finset (Fin n))) : Prop :=
  ∀ p ∈ P.parts, p.image Fin.rev ∈ P.parts

/-- The diagonal sum matrix `∑ i ∈ p, E_{i, i}` attached to a block `p ⊆ Fin n`. -/
def diagBlock (K : Type*) [CommRing K] (p : Finset (Fin n)) : Matrix (Fin n) (Fin n) K :=
  ∑ i ∈ p, matUnit (K := K) i i

/-- The `C₃`-invariant diagonal rank-one tensor `(∑_{i ∈ p} E_{i,i})^{⊗ 3}` attached to a block
`p ⊆ Fin n` (`main.tex:516`). -/
def diagTensor (K : Type*) [CommRing K] (p : Finset (Fin n)) : MatTensor n K :=
  pureTensor (diagBlock K p) (diagBlock K p) (diagBlock K p)

/-- The set `T` of diagonal-partition rank-one tensors (Definition 6, `main.tex:515-517`). -/
def diagPartitionTensors (K : Type*) [CommRing K] [DecidableEq (MatTensor n K)]
    (P : Finpartition (Finset.univ : Finset (Fin n))) : Finset (MatTensor n K) :=
  P.parts.image (diagTensor K)

/-- Type 1 standard-basis terms of `S`: non-diagonal entries `E_{i,j} ⊗ E_{j,k} ⊗ E_{k,i}` of
`ℳ_n` with `¬(i = j ∧ j = k)` (`main.tex:537-540`). -/
def startingPointMatMulTerms (K : Type*) [CommRing K] [DecidableEq (MatTensor n K)] :
    Finset (MatTensor n K) :=
  ((Finset.univ : Finset (Fin n × Fin n × Fin n)).filter
      fun t ↦ ¬ (t.1 = t.2.1 ∧ t.2.1 = t.2.2)).image
    fun t ↦ pureTensor (matUnit (K := K) t.1 t.2.1) (matUnit t.2.1 t.2.2) (matUnit t.2.2 t.1)

/-- Type 2 standard-basis terms of `S`: correction terms `-E_{i,i} ⊗ E_{j,j} ⊗ E_{k,k}` for
triples `(i, j, k)` in a common block of `P` with `¬(i = j ∧ j = k)` (`main.tex:538-540`). -/
def startingPointCorrectionTerms (K : Type*) [CommRing K] [DecidableEq (MatTensor n K)]
    (P : Finpartition (Finset.univ : Finset (Fin n))) : Finset (MatTensor n K) :=
  ((Finset.univ : Finset (Fin n × Fin n × Fin n)).filter fun t ↦
      (∃ p ∈ P.parts, t.1 ∈ p ∧ t.2.1 ∈ p ∧ t.2.2 ∈ p) ∧ ¬ (t.1 = t.2.1 ∧ t.2.1 = t.2.2)).image
    fun t ↦ -(pureTensor (matUnit (K := K) t.1 t.1) (matUnit t.2.1 t.2.1) (matUnit t.2.2 t.2.2))

/-- The full-orbit part `S` of the starting point for diagonal partition `P`, decomposing
`ℳ_n - ∑_{t ∈ T} t` into standard basis rank-one tensors (Definition 6, `main.tex:519-520`). -/
def startingPointFullOrbits (K : Type*) [CommRing K] [DecidableEq (MatTensor n K)]
    (P : Finpartition (Finset.univ : Finset (Fin n))) : Finset (MatTensor n K) :=
  startingPointMatMulTerms K ∪ startingPointCorrectionTerms K P

/-- The complete starting point `S ∪ T` for a diagonal partition `P`
(Definition 6, `main.tex:520-521`). -/
def startingPoint (K : Type*) [CommRing K] [DecidableEq (MatTensor n K)]
    (P : Finpartition (Finset.univ : Finset (Fin n))) : Finset (MatTensor n K) :=
  startingPointFullOrbits K P ∪ diagPartitionTensors K P

/-- Characterization of `IsRevInvariantPartition P`. -/
theorem isRevInvariantPartition_iff (P : Finpartition (Finset.univ : Finset (Fin n))) :
    IsRevInvariantPartition P ↔ ∀ p ∈ P.parts, p.image Fin.rev ∈ P.parts := by
  rfl

/-- Unfolding identity for `diagTensor K p`. -/
theorem diagTensor_eq (K : Type*) [CommRing K] (p : Finset (Fin n)) :
    diagTensor K p = pureTensor (diagBlock K p) (diagBlock K p) (diagBlock K p) := by
  rfl

/-- Unfolding identity for `startingPoint K P`. -/
theorem startingPoint_eq (K : Type*) [CommRing K] [DecidableEq (MatTensor n K)]
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    startingPoint K P = startingPointFullOrbits K P ∪ diagPartitionTensors K P := by
  rfl

/-- Unfolding identity for `startingPointFullOrbits K P`. -/
theorem startingPointFullOrbits_eq (K : Type*) [CommRing K] [DecidableEq (MatTensor n K)]
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    startingPointFullOrbits K P =
      startingPointMatMulTerms K ∪ startingPointCorrectionTerms K P := by
  rfl

/-- Membership characterization for `diagPartitionTensors K P`. -/
theorem mem_diagPartitionTensors_iff (K : Type*) [CommRing K] [DecidableEq (MatTensor n K)]
    (P : Finpartition (Finset.univ : Finset (Fin n))) {x : MatTensor n K} :
    x ∈ diagPartitionTensors K P ↔ ∃ p ∈ P.parts, diagTensor K p = x := by
  simp [diagPartitionTensors]

/-- Membership characterization for `startingPointMatMulTerms K`. -/
theorem mem_startingPointMatMulTerms_iff (K : Type*) [CommRing K] [DecidableEq (MatTensor n K)]
    {x : MatTensor n K} :
    x ∈ startingPointMatMulTerms K ↔
      ∃ i j k : Fin n, ¬ (i = j ∧ j = k) ∧
        pureTensor (matUnit (K := K) i j) (matUnit j k) (matUnit k i) = x := by
  simp only [startingPointMatMulTerms, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, Prod.exists]

/-- Membership characterization for `startingPointCorrectionTerms K P`. -/
theorem mem_startingPointCorrectionTerms_iff (K : Type*) [CommRing K] [DecidableEq (MatTensor n K)]
    (P : Finpartition (Finset.univ : Finset (Fin n))) {x : MatTensor n K} :
    x ∈ startingPointCorrectionTerms K P ↔
      ∃ i j k : Fin n,
        ((∃ p ∈ P.parts, i ∈ p ∧ j ∈ p ∧ k ∈ p) ∧ ¬ (i = j ∧ j = k)) ∧
        -(pureTensor (matUnit (K := K) i i) (matUnit j j) (matUnit k k)) = x := by
  simp only [startingPointCorrectionTerms, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, Prod.exists]

/-- Entry formula for `diagBlock K p`. -/
theorem diagBlock_apply {K : Type*} [CommRing K] (p : Finset (Fin n)) (r c : Fin n) :
    diagBlock K p r c = if r = c ∧ r ∈ p then 1 else 0 := by
  simp only [diagBlock, Matrix.sum_apply, matUnit_apply]
  by_cases hrc : r = c
  · subst hrc
    by_cases hr : r ∈ p
    · rw [Finset.sum_eq_single r]
      · simp [hr]
      · intro i _ hir; simp [hir]
      · intro hnr; exact absurd hr hnr
    · have h0 : ∀ i ∈ p, (if i = r ∧ i = r then (1 : K) else 0) = 0 := by
        intro i hi
        have hir : i ≠ r := fun h ↦ hr (h ▸ hi)
        simp [hir]
      rw [Finset.sum_eq_zero h0]
      simp [hr]
  · have h0 : ∀ i ∈ p, (if i = r ∧ i = c then (1 : K) else 0) = 0 := by
      intro i _
      have : ¬ (i = r ∧ i = c) := fun ⟨h1, h2⟩ ↦ hrc (h1.symm.trans h2)
      simp [this]
    rw [Finset.sum_eq_zero h0]
    simp [hrc]

/-- Coordinate evaluation of `diagTensor K p`. -/
theorem toCslibTensor_diagTensor {K : Type*} [CommRing K] (p : Finset (Fin n))
    (a b c : Fin n × Fin n) :
    toCslibTensor n K (diagTensor K p) a b c =
      if a.1 = a.2 ∧ a.1 ∈ p ∧ b.1 = b.2 ∧ b.1 ∈ p ∧ c.1 = c.2 ∧ c.1 ∈ p then 1 else 0 := by
  rcases a with ⟨a₁, a₂⟩
  rcases b with ⟨b₁, b₂⟩
  rcases c with ⟨c₁, c₂⟩
  simp only [diagTensor, toCslibTensor_pureTensor, diagBlock_apply]
  by_cases ha : a₁ = a₂
  · subst ha
    by_cases hb : b₁ = b₂
    · subst hb
      by_cases hc : c₁ = c₂
      · subst hc
        by_cases hap : a₁ ∈ p <;> by_cases hbp : b₁ ∈ p <;> by_cases hcp : c₁ ∈ p <;>
          simp [hap, hbp, hcp]
      · simp [hc]
    · simp [hb]
  · simp [ha]

private lemma diagTensor_injOn_parts {K : Type*} [CommRing K] [Nontrivial K]
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    Set.InjOn (diagTensor K) (P.parts : Set (Finset (Fin n))) := by
  intro p hp q hq hEq
  rcases P.nonempty_of_mem_parts hp with ⟨i, hi⟩
  have hc := congrFun (congrFun (congrFun (congrArg (toCslibTensor n K) hEq)
    (i, i)) (i, i)) (i, i)
  simp only [toCslibTensor_diagTensor, true_and, and_self, hi, ↓reduceIte] at hc
  by_cases hiq : i ∈ q
  · exact P.eq_of_mem_parts hp hq hi hiq
  · simp only [hiq, ↓reduceIte] at hc
    exact absurd hc one_ne_zero

private lemma matMulTerm_inj {K : Type*} [CommRing K] [Nontrivial K] :
    Function.Injective (fun t : Fin n × Fin n × Fin n ↦
      pureTensor (matUnit (K := K) t.1 t.2.1) (matUnit t.2.1 t.2.2) (matUnit t.2.2 t.1)) := by
  rintro ⟨i₁, j₁, k₁⟩ ⟨i₂, j₂, k₂⟩ h
  have hc := congrFun (congrFun (congrFun (congrArg (toCslibTensor n K) h)
    (i₁, j₁)) (j₁, k₁)) (k₁, i₁)
  simp only [toCslibTensor_pureTensor, matUnit_apply, and_self, ↓reduceIte, mul_one] at hc
  by_contra hne
  have h0 : (if i₂ = i₁ ∧ j₂ = j₁ then (1 : K) else 0) *
      (if j₂ = j₁ ∧ k₂ = k₁ then 1 else 0) *
      (if k₂ = k₁ ∧ i₂ = i₁ then 1 else 0) = 0 := by
    by_cases hi : i₂ = i₁ <;> by_cases hj : j₂ = j₁ <;> by_cases hk : k₂ = k₁
    · subst hi; subst hj; subst hk; exact absurd rfl hne
    · simp [hk]
    · simp [hj]
    · simp [hj]
    · simp [hi]
    · simp [hi]
    · simp [hi]
    · simp [hi]
  rw [h0] at hc
  exact one_ne_zero hc

private lemma corrTerm_inj {K : Type*} [CommRing K] [Nontrivial K] :
    Function.Injective (fun t : Fin n × Fin n × Fin n ↦
      -(pureTensor (matUnit (K := K) t.1 t.1) (matUnit t.2.1 t.2.1) (matUnit t.2.2 t.2.2))) := by
  rintro ⟨i₁, j₁, k₁⟩ ⟨i₂, j₂, k₂⟩ h
  have h' := neg_injective h
  have hc := congrFun (congrFun (congrFun (congrArg (toCslibTensor n K) h')
    (i₁, i₁)) (j₁, j₁)) (k₁, k₁)
  simp only [toCslibTensor_pureTensor, matUnit_apply, and_self, ↓reduceIte, mul_one] at hc
  by_contra hne
  have h0 : (if i₂ = i₁ then (1 : K) else 0) *
      (if j₂ = j₁ then 1 else 0) *
      (if k₂ = k₁ then 1 else 0) = 0 := by
    by_cases hi : i₂ = i₁ <;> by_cases hj : j₂ = j₁ <;> by_cases hk : k₂ = k₁
    · subst hi; subst hj; subst hk; exact absurd rfl hne
    · simp [hk]
    · simp [hj]
    · simp [hj]
    · simp [hi]
    · simp [hi]
    · simp [hi]
    · simp [hi]
  rw [h0] at hc
  exact one_ne_zero hc

/-- Type 1 and Type 2 terms in `startingPointFullOrbits` are always disjoint over any nontrivial
commutative ring `K`. -/
theorem disjoint_startingPointMatMulTerms_correctionTerms (K : Type*) [CommRing K] [Nontrivial K]
    [DecidableEq (MatTensor n K)] (P : Finpartition (Finset.univ : Finset (Fin n))) :
    Disjoint (startingPointMatMulTerms K) (startingPointCorrectionTerms K P) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rcases Finset.mem_image.mp hx₁ with ⟨⟨i₁, j₁, k₁⟩, h1, rfl⟩
  rcases Finset.mem_image.mp hx₂ with ⟨⟨i₂, j₂, k₂⟩, _, hEq⟩
  have hne1 : ¬ (i₁ = j₁ ∧ j₁ = k₁) := (Finset.mem_filter.mp h1).2
  have hc := congrFun (congrFun (congrFun (congrArg (toCslibTensor n K) hEq)
    (i₁, j₁)) (j₁, k₁)) (k₁, i₁)
  simp only [map_neg, Pi.neg_apply, toCslibTensor_pureTensor, matUnit_apply, and_self,
    ↓reduceIte, mul_one] at hc
  have h0 : (if i₂ = i₁ ∧ i₂ = j₁ then (1 : K) else 0) *
      (if j₂ = j₁ ∧ j₂ = k₁ then 1 else 0) *
      (if k₂ = k₁ ∧ k₂ = i₁ then 1 else 0) = 0 := by
    by_cases h12 : i₂ = i₁ ∧ i₂ = j₁
    · by_cases h23 : j₂ = j₁ ∧ j₂ = k₁
      · exact absurd ⟨h12.1.symm.trans h12.2, h23.1.symm.trans h23.2⟩ hne1
      · simp [h23]
    · simp [h12]
  rw [h0, neg_zero] at hc
  exact one_ne_zero hc.symm

/-- The full-orbit part `S` and diagonal-partition part `T` of a starting point are disjoint over
every nontrivial commutative ring `K`. -/
theorem disjoint_startingPointFullOrbits_diagPartitionTensors (K : Type*) [CommRing K]
    [Nontrivial K] [DecidableEq (MatTensor n K)]
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    Disjoint (startingPointFullOrbits K P) (diagPartitionTensors K P) := by
  rw [Finset.disjoint_right]
  intro x hxT hxS
  rcases Finset.mem_image.mp hxT with ⟨p, hp, rfl⟩
  rcases P.nonempty_of_mem_parts hp with ⟨m, hm⟩
  rcases Finset.mem_union.mp hxS with hx₁ | hx₂
  · rcases Finset.mem_image.mp hx₁ with ⟨⟨i, j, k⟩, h1, hEq⟩
    have hne : ¬ (i = j ∧ j = k) := (Finset.mem_filter.mp h1).2
    have hc := congrFun (congrFun (congrFun (congrArg (toCslibTensor n K) hEq)
      (m, m)) (m, m)) (m, m)
    simp only [toCslibTensor_pureTensor, toCslibTensor_diagTensor, matUnit_apply,
      and_self, hm, ↓reduceIte] at hc
    have h0 : (if i = m ∧ j = m then (1 : K) else 0) *
        (if j = m ∧ k = m then 1 else 0) *
        (if k = m ∧ i = m then 1 else 0) = 0 := by
      by_cases h12 : i = m ∧ j = m
      · by_cases h23 : j = m ∧ k = m
        · exact absurd ⟨h12.1.trans h12.2.symm, h23.1.trans h23.2.symm⟩ hne
        · simp [h23]
      · simp [h12]
    rw [h0] at hc
    exact one_ne_zero hc.symm
  · rcases Finset.mem_image.mp hx₂ with ⟨⟨i, j, k⟩, h2, hEq⟩
    have hne : ¬ (i = j ∧ j = k) := (Finset.mem_filter.mp h2).2.2
    have hc := congrFun (congrFun (congrFun (congrArg (toCslibTensor n K) hEq)
      (m, m)) (m, m)) (m, m)
    simp only [map_neg, Pi.neg_apply, toCslibTensor_pureTensor, toCslibTensor_diagTensor,
      matUnit_apply, and_self, hm, ↓reduceIte] at hc
    have h0 : (if i = m then (1 : K) else 0) *
        (if j = m then 1 else 0) *
        (if k = m then 1 else 0) = 0 := by
      by_cases hi : i = m
      · by_cases hj : j = m
        · by_cases hk : k = m
          · exact absurd ⟨hi.trans hj.symm, hj.trans hk.symm⟩ hne
          · simp [hk]
        · simp [hj]
      · simp [hi]
    rw [h0, neg_zero] at hc
    exact one_ne_zero hc.symm

/-- Exact sum identity for the full-orbit part `S`:
`∑ s ∈ startingPointFullOrbits K P, s = matMulTensor n K - ∑ t ∈ diagPartitionTensors K P, t`
(Definition 6, `main.tex:519-520`). -/
theorem sum_startingPointFullOrbits (K : Type*) [CommRing K] [Nontrivial K]
    [DecidableEq (MatTensor n K)] (P : Finpartition (Finset.univ : Finset (Fin n))) :
    (∑ s ∈ startingPointFullOrbits K P, s) =
      matMulTensor n K - ∑ t ∈ diagPartitionTensors K P, t := by
  rw [eq_sub_iff_add_eq]
  rw [startingPointFullOrbits,
    Finset.sum_union (disjoint_startingPointMatMulTerms_correctionTerms K P)]
  rw [startingPointMatMulTerms, Finset.sum_image (fun a _ b _ h ↦ matMulTerm_inj h)]
  rw [startingPointCorrectionTerms, Finset.sum_image (fun a _ b _ h ↦ corrTerm_inj h)]
  rw [diagPartitionTensors, Finset.sum_image (diagTensor_injOn_parts P)]
  apply ext_toCslibTensor
  rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩
  simp only [map_add, map_sum, map_neg, Pi.add_apply, Finset.sum_apply, Pi.neg_apply,
    toCslibTensor_pureTensor, toCslibTensor_diagTensor, toCslibTensor_matMulTensor_apply,
    matUnit_apply]
  have hS1 :
      (∑ x ∈ (Finset.univ : Finset (Fin n × Fin n × Fin n)).filter
          (fun t ↦ ¬ (t.1 = t.2.1 ∧ t.2.1 = t.2.2)),
        (if x.1 = a₁ ∧ x.2.1 = a₂ then (1 : K) else 0) *
        (if x.2.1 = b₁ ∧ x.2.2 = b₂ then 1 else 0) *
        (if x.2.2 = c₁ ∧ x.1 = c₂ then 1 else 0)) =
      if a₁ = c₂ ∧ a₂ = b₁ ∧ b₂ = c₁ ∧ ¬ (a₁ = a₂ ∧ a₂ = b₂) then 1 else 0 := by
    by_cases hcond : a₁ = c₂ ∧ a₂ = b₁ ∧ b₂ = c₁ ∧ ¬ (a₁ = a₂ ∧ a₂ = b₂)
    · rcases hcond with ⟨h1, h2, h3, hne⟩
      rw [Finset.sum_eq_single (a₁, a₂, b₂)]
      · subst h1; subst h2; subst h3
        simp [hne]
      · intro x _ hxne
        by_cases hx1 : x.1 = a₁ ∧ x.2.1 = a₂
        · by_cases hx2 : x.2.1 = b₁ ∧ x.2.2 = b₂
          · exact absurd (Prod.ext hx1.1 (Prod.ext hx1.2 hx2.2)) hxne
          · simp [hx2]
        · simp [hx1]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    · simp only [hcond, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro x hx
      have hne : ¬ (x.1 = x.2.1 ∧ x.2.1 = x.2.2) := (Finset.mem_filter.mp hx).2
      by_cases hx1 : x.1 = a₁ ∧ x.2.1 = a₂
      · by_cases hx2 : x.2.1 = b₁ ∧ x.2.2 = b₂
        · by_cases hx3 : x.2.2 = c₁ ∧ x.1 = c₂
          · exfalso
            apply hcond
            refine ⟨hx1.1.symm.trans hx3.2, hx1.2.symm.trans hx2.1, hx2.2.symm.trans hx3.1, ?_⟩
            rwa [← hx1.1, ← hx1.2, ← hx2.2]
          · simp [hx3]
        · simp [hx2]
      · simp [hx1]
  have hS2 :
      (∑ x ∈ (Finset.univ : Finset (Fin n × Fin n × Fin n)).filter (fun t ↦
          (∃ p ∈ P.parts, t.1 ∈ p ∧ t.2.1 ∈ p ∧ t.2.2 ∈ p) ∧ ¬ (t.1 = t.2.1 ∧ t.2.1 = t.2.2)),
        -((if x.1 = a₁ ∧ x.1 = a₂ then (1 : K) else 0) *
          (if x.2.1 = b₁ ∧ x.2.1 = b₂ then 1 else 0) *
          (if x.2.2 = c₁ ∧ x.2.2 = c₂ then 1 else 0))) =
      if a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧
          (∃ p ∈ P.parts, a₁ ∈ p ∧ b₁ ∈ p ∧ c₁ ∈ p) ∧
          ¬ (a₁ = b₁ ∧ b₁ = c₁) then -1 else 0 := by
    by_cases hcond : a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧
        (∃ p ∈ P.parts, a₁ ∈ p ∧ b₁ ∈ p ∧ c₁ ∈ p) ∧ ¬ (a₁ = b₁ ∧ b₁ = c₁)
    · rcases hcond with ⟨ha, hb, hc, hex, hne⟩
      rw [Finset.sum_eq_single (a₁, b₁, c₁)]
      · subst ha; subst hb; subst hc
        simp [hex, hne]
      · intro x _ hxne
        by_cases hx1 : x.1 = a₁ ∧ x.1 = a₂
        · by_cases hx2 : x.2.1 = b₁ ∧ x.2.1 = b₂
          · by_cases hx3 : x.2.2 = c₁ ∧ x.2.2 = c₂
            · exact absurd (Prod.ext hx1.1 (Prod.ext hx2.1 hx3.1)) hxne
            · simp [hx3]
          · simp [hx2]
        · simp [hx1]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex, hne⟩)
    · simp only [hcond, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro x hx
      rcases (Finset.mem_filter.mp hx).2 with ⟨hex, hne⟩
      by_cases hx1 : x.1 = a₁ ∧ x.1 = a₂
      · by_cases hx2 : x.2.1 = b₁ ∧ x.2.1 = b₂
        · by_cases hx3 : x.2.2 = c₁ ∧ x.2.2 = c₂
          · exfalso
            apply hcond
            refine ⟨hx1.1.symm.trans hx1.2, hx2.1.symm.trans hx2.2, hx3.1.symm.trans hx3.2, ?_, ?_⟩
            · rwa [← hx1.1, ← hx2.1, ← hx3.1]
            · rwa [← hx1.1, ← hx2.1, ← hx3.1]
          · simp [hx3]
        · simp [hx2]
      · simp [hx1]
  have hT :
      (∑ p ∈ P.parts,
        if a₁ = a₂ ∧ a₁ ∈ p ∧ b₁ = b₂ ∧ b₁ ∈ p ∧ c₁ = c₂ ∧ c₁ ∈ p then (1 : K) else 0) =
      if a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧
          (∃ p ∈ P.parts, a₁ ∈ p ∧ b₁ ∈ p ∧ c₁ ∈ p) then 1 else 0 := by
    by_cases hcond : a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧
        (∃ p ∈ P.parts, a₁ ∈ p ∧ b₁ ∈ p ∧ c₁ ∈ p)
    · rcases hcond with ⟨ha, hb, hc, ⟨p₀, hp₀, ha₀, hb₀, hc₀⟩⟩
      simp only [ha, hb, hc, true_and]
      have hex : ∃ p ∈ P.parts, a₂ ∈ p ∧ b₂ ∈ p ∧ c₂ ∈ p :=
        ⟨p₀, hp₀, ha ▸ ha₀, hb ▸ hb₀, hc ▸ hc₀⟩
      simp only [hex, ↓reduceIte]
      rw [Finset.sum_eq_single p₀]
      · simp [ha ▸ ha₀, hb ▸ hb₀, hc ▸ hc₀]
      · intro p hp hne
        have hnot : a₂ ∉ p := fun hap ↦ hne (P.eq_of_mem_parts hp hp₀ hap (ha ▸ ha₀))
        simp [hnot]
      · intro hnot; exact absurd hp₀ hnot
    · simp only [hcond, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro p hp
      by_cases h1 : a₁ = a₂ ∧ a₁ ∈ p ∧ b₁ = b₂ ∧ b₁ ∈ p ∧ c₁ = c₂ ∧ c₁ ∈ p
      · exfalso
        exact hcond ⟨h1.1, h1.2.2.1, h1.2.2.2.2.1, ⟨p, hp, h1.2.1, h1.2.2.2.1, h1.2.2.2.2.2⟩⟩
      · simp [h1]
  rw [hS1, hS2, hT]
  by_cases ha : a₁ = a₂
  · subst ha
    by_cases hb : b₁ = b₂
    · subst hb
      by_cases hc : c₁ = c₂
      · subst hc
        by_cases hab : a₁ = b₁
        · subst hab
          by_cases hbc : a₁ = c₁
          · subst hbc
            have hex : ∃ p ∈ P.parts, a₁ ∈ p := by
              rcases P.exists_mem (Finset.mem_univ a₁) with ⟨p, hp, hap⟩
              exact ⟨p, hp, hap⟩
            simp [hex]
          · simp [hbc]
            split_ifs <;> simp
        · simp [hab]
          split_ifs <;> simp
      · simp only [hc, false_and, and_false, ↓reduceIte, add_zero]
        exact if_congr ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩,
          fun h ↦ absurd (h.2.2.symm.trans (h.2.1.symm.trans h.1)) hc⟩ rfl rfl
    · simp only [hb, false_and, and_false, ↓reduceIte, add_zero]
      exact if_congr ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩,
        fun h ↦ ⟨h.1, h.2.1, h.2.2, fun ⟨_, hh⟩ ↦ hb (h.2.1.symm.trans hh)⟩⟩ rfl rfl
  · simp only [ha, false_and, ↓reduceIte, add_zero]
    exact if_congr ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩,
      fun h ↦ ⟨h.1, h.2.1, h.2.2, not_false⟩⟩ rfl rfl

/-- Every diagonal-partition starting point is a valid matrix multiplication scheme over any
nontrivial commutative ring `K` (part of Lemma 7, `main.tex:526-530`). -/
theorem startingPoint_isMatMulScheme (K : Type*) [CommRing K] [Nontrivial K]
    [DecidableEq (MatTensor n K)] (P : Finpartition (Finset.univ : Finset (Fin n))) :
    IsMatMulScheme (startingPoint K P) := by
  rw [isMatMulScheme_iff]
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hxS | hxT
    · rcases Finset.mem_union.mp hxS with hx1 | hx2
      · rcases Finset.mem_image.mp hx1 with ⟨t, _, rfl⟩
        exact isRankOne_pureTensor _ _ _
      · rcases Finset.mem_image.mp hx2 with ⟨t, _, rfl⟩
        simpa only [neg_one_zsmul] using isRankOne_zsmul (-1) (isRankOne_pureTensor _ _ _)
    · rcases Finset.mem_image.mp hxT with ⟨p, _, rfl⟩
      exact isRankOne_pureTensor _ _ _
  · rw [startingPoint,
      Finset.sum_union (disjoint_startingPointFullOrbits_diagPartitionTensors K P),
      sum_startingPointFullOrbits, sub_add_cancel]

private lemma revMat_diagBlock {K : Type*} [CommRing K] (p : Finset (Fin n)) :
    revMat (diagBlock K p) = diagBlock K (p.image Fin.rev) := by
  ext r c
  simp only [revMat_apply, diagBlock_apply]
  have h1 : (Fin.rev r = Fin.rev c ∧ Fin.rev r ∈ p) ↔ (r = c ∧ r ∈ p.image Fin.rev) := by
    constructor
    · rintro ⟨hrc, hrp⟩
      refine ⟨Fin.rev_injective hrc, Finset.mem_image.mpr ⟨Fin.rev r, hrp, Fin.rev_rev r⟩⟩
    · rintro ⟨rfl, hrp⟩
      rcases Finset.mem_image.mp hrp with ⟨x, hxp, hx⟩
      refine ⟨rfl, ?_⟩
      rw [← hx, Fin.rev_rev]
      exact hxp
  exact if_congr h1 rfl rfl

private lemma symC3Gen_mem_startingPoint (K : Type*) [CommRing K] [DecidableEq (MatTensor n K)]
    (P : Finpartition (Finset.univ : Finset (Fin n))) {x : MatTensor n K}
    (hx : x ∈ startingPoint K P) :
    symC3Gen n K • x ∈ startingPoint K P := by
  rcases Finset.mem_union.mp hx with hxS | hxT
  · apply Finset.mem_union_left
    rcases Finset.mem_union.mp hxS with hx1 | hx2
    · apply Finset.mem_union_left
      rcases Finset.mem_image.mp hx1 with ⟨⟨i, j, k⟩, hmem, rfl⟩
      rw [symC3Gen_smul_pureTensor]
      refine Finset.mem_image.mpr ⟨(j, k, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      have hne := (Finset.mem_filter.mp hmem).2
      rintro ⟨hjk, hki⟩
      exact hne ⟨hki.symm.trans hjk.symm, hjk⟩
    · apply Finset.mem_union_right
      rcases Finset.mem_image.mp hx2 with ⟨⟨i, j, k⟩, hmem, rfl⟩
      rw [smul_neg, symC3Gen_smul_pureTensor]
      rcases (Finset.mem_filter.mp hmem).2 with ⟨⟨p, hp, hi, hj, hk⟩, hne⟩
      refine Finset.mem_image.mpr ⟨(j, k, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨p, hp, hj, hk, hi⟩, ?_⟩, rfl⟩
      rintro ⟨hjk, hki⟩
      exact hne ⟨hki.symm.trans hjk.symm, hjk⟩
  · apply Finset.mem_union_right
    rcases Finset.mem_image.mp hxT with ⟨p, hp, rfl⟩
    rw [diagTensor, symC3Gen_smul_pureTensor]
    exact Finset.mem_image.mpr ⟨p, hp, rfl⟩

private lemma symZ2Gen_mem_startingPoint (K : Type*) [CommRing K] [DecidableEq (MatTensor n K)]
    {P : Finpartition (Finset.univ : Finset (Fin n))} (hP : IsRevInvariantPartition P)
    {x : MatTensor n K} (hx : x ∈ startingPoint K P) :
    symZ2Gen n K • x ∈ startingPoint K P := by
  rcases Finset.mem_union.mp hx with hxS | hxT
  · apply Finset.mem_union_left
    rcases Finset.mem_union.mp hxS with hx1 | hx2
    · apply Finset.mem_union_left
      rcases Finset.mem_image.mp hx1 with ⟨⟨i, j, k⟩, hmem, rfl⟩
      rw [symZ2Gen_smul_pureTensor, revMat_matUnit, revMat_matUnit, revMat_matUnit]
      refine Finset.mem_image.mpr ⟨(i.rev, j.rev, k.rev),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      have hne := (Finset.mem_filter.mp hmem).2
      rintro ⟨hij, hjk⟩
      exact hne ⟨Fin.rev_injective hij, Fin.rev_injective hjk⟩
    · apply Finset.mem_union_right
      rcases Finset.mem_image.mp hx2 with ⟨⟨i, j, k⟩, hmem, rfl⟩
      rw [smul_neg, symZ2Gen_smul_pureTensor, revMat_matUnit, revMat_matUnit, revMat_matUnit]
      rcases (Finset.mem_filter.mp hmem).2 with ⟨⟨p, hp, hi, hj, hk⟩, hne⟩
      refine Finset.mem_image.mpr ⟨(i.rev, j.rev, k.rev),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨p.image Fin.rev, hP p hp,
            Finset.mem_image_of_mem _ hi,
            Finset.mem_image_of_mem _ hj,
            Finset.mem_image_of_mem _ hk⟩, ?_⟩, rfl⟩
      rintro ⟨hij, hjk⟩
      exact hne ⟨Fin.rev_injective hij, Fin.rev_injective hjk⟩
  · apply Finset.mem_union_right
    rcases Finset.mem_image.mp hxT with ⟨p, hp, rfl⟩
    rw [diagTensor, symZ2Gen_smul_pureTensor, revMat_diagBlock]
    exact Finset.mem_image.mpr ⟨p.image Fin.rev, hP p hp, rfl⟩

private lemma fin_rev_fixed_unique {i j : Fin n} (hi : i.rev = i) (hj : j.rev = j) : i = j := by
  ext
  have h1 := congrArg Fin.val hi
  have h2 := congrArg Fin.val hj
  simp only [Fin.val_rev] at h1 h2
  omega

private lemma pureTensor_matUnit_eq_iff {K : Type*} [CommRing K] [Nontrivial K]
    {a₁ a₂ b₁ b₂ c₁ c₂ a₁' a₂' b₁' b₂' c₁' c₂' : Fin n} :
    pureTensor (matUnit (K := K) a₁ a₂) (matUnit b₁ b₂) (matUnit c₁ c₂) =
      pureTensor (matUnit (K := K) a₁' a₂') (matUnit b₁' b₂') (matUnit c₁' c₂') ↔
      a₁ = a₁' ∧ a₂ = a₂' ∧ b₁ = b₁' ∧ b₂ = b₂' ∧ c₁ = c₁' ∧ c₂ = c₂' := by
  constructor
  · intro h
    have hc := congrFun (congrFun (congrFun (congrArg (toCslibTensor n K) h)
      (a₁, a₂)) (b₁, b₂)) (c₁, c₂)
    simp only [toCslibTensor_pureTensor, matUnit_apply, and_self, ↓reduceIte, mul_one] at hc
    by_contra hnot
    have h0 : (if a₁' = a₁ ∧ a₂' = a₂ then (1 : K) else 0) *
        (if b₁' = b₁ ∧ b₂' = b₂ then 1 else 0) *
        (if c₁' = c₁ ∧ c₂' = c₂ then 1 else 0) = 0 := by
      by_cases h1 : a₁' = a₁ ∧ a₂' = a₂
      · by_cases h2 : b₁' = b₁ ∧ b₂' = b₂
        · by_cases h3 : c₁' = c₁ ∧ c₂' = c₂
          · exact absurd ⟨h1.1.symm, h1.2.symm, h2.1.symm, h2.2.symm, h3.1.symm, h3.2.symm⟩ hnot
          · simp [h3]
        · simp [h2]
      · simp [h1]
    rw [h0] at hc
    exact one_ne_zero hc
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl

private lemma symC3Z2_trivial_stab_of_startingPointFullOrbits {K : Type*} [CommRing K]
    [Nontrivial K] [DecidableEq (MatTensor n K)]
    (P : Finpartition (Finset.univ : Finset (Fin n)))
    {s : MatTensor n K} (hs : s ∈ startingPointFullOrbits K P)
    {g : SymmetryGroup n K} (hg : g ∈ symC3Z2 n K) (hfix : g • s = s) :
    g = 1 := by
  rcases (mem_symC3Z2_iff g).mp hg with ⟨c, hc, z, hz, rfl⟩
  have haux : ∀ (i j k : Fin n), ¬ (i = j ∧ j = k) →
      (c * z) • pureTensor (matUnit (K := K) i j) (matUnit j k) (matUnit k i) =
        pureTensor (matUnit i j) (matUnit j k) (matUnit k i) → c * z = 1 := by
    intro i j k hne h
    rw [mul_smul] at h
    rcases (mem_symZ2_iff z).mp hz with rfl | rfl <;>
      rcases (mem_symC3_iff c).mp hc with rfl | rfl | rfl
    · exact mul_one 1
    · simp only [one_smul, symC3Gen_smul_pureTensor, pureTensor_matUnit_eq_iff] at h
      exact absurd ⟨h.1.symm, h.2.2.1.symm⟩ hne
    · simp only [one_smul, sq, mul_smul, symC3Gen_smul_pureTensor,
        pureTensor_matUnit_eq_iff] at h
      exact absurd ⟨h.2.2.1, h.2.2.2.2.1⟩ hne
    · simp only [one_smul, symZ2Gen_smul_pureTensor, revMat_matUnit,
        pureTensor_matUnit_eq_iff] at h
      exact absurd ⟨fin_rev_fixed_unique h.1 h.2.1, fin_rev_fixed_unique h.2.1 h.2.2.2.1⟩ hne
    · simp only [symZ2Gen_smul_pureTensor, symC3Gen_smul_pureTensor, revMat_matUnit,
        pureTensor_matUnit_eq_iff] at h
      have hij : i = j := by
        calc i = j.rev := h.1.symm
          _ = k.rev.rev := by rw [h.2.1]
          _ = k := Fin.rev_rev k
          _ = i.rev := h.2.2.2.2.1.symm
          _ = j.rev.rev := by rw [h.1]
          _ = j := Fin.rev_rev j
      have hjk : j = k := by
        calc j = k.rev := h.2.1.symm
          _ = i.rev.rev := by rw [h.2.2.2.2.1]
          _ = i := Fin.rev_rev i
          _ = j.rev := h.1.symm
          _ = k.rev.rev := by rw [h.2.1]
          _ = k := Fin.rev_rev k
      exact absurd ⟨hij, hjk⟩ hne
    · simp only [sq, mul_smul, symZ2Gen_smul_pureTensor, symC3Gen_smul_pureTensor,
        revMat_matUnit, pureTensor_matUnit_eq_iff] at h
      have hij : i = j := by
        calc i = k.rev := h.1.symm
          _ = j.rev.rev := by rw [h.2.2.2.1]
          _ = j := Fin.rev_rev j
      have hjk : j = k := by
        calc j = i.rev := h.2.1.symm
          _ = k.rev.rev := by rw [h.1]
          _ = k := Fin.rev_rev k
      exact absurd ⟨hij, hjk⟩ hne
  have haux2 : ∀ (i j k : Fin n), ¬ (i = j ∧ j = k) →
      (c * z) • pureTensor (matUnit (K := K) i i) (matUnit j j) (matUnit k k) =
        pureTensor (matUnit i i) (matUnit j j) (matUnit k k) → c * z = 1 := by
    intro i j k hne h
    rw [mul_smul] at h
    rcases (mem_symZ2_iff z).mp hz with rfl | rfl <;>
      rcases (mem_symC3_iff c).mp hc with rfl | rfl | rfl
    · exact mul_one 1
    · simp only [one_smul, symC3Gen_smul_pureTensor, pureTensor_matUnit_eq_iff] at h
      exact absurd ⟨h.1.symm, h.2.2.1.symm⟩ hne
    · simp only [one_smul, sq, mul_smul, symC3Gen_smul_pureTensor,
        pureTensor_matUnit_eq_iff] at h
      exact absurd ⟨h.2.2.1, h.2.2.2.2.1⟩ hne
    · simp only [one_smul, symZ2Gen_smul_pureTensor, revMat_matUnit,
        pureTensor_matUnit_eq_iff] at h
      exact absurd ⟨fin_rev_fixed_unique h.1 h.2.2.1, fin_rev_fixed_unique h.2.2.1 h.2.2.2.2.1⟩ hne
    · simp only [symZ2Gen_smul_pureTensor, symC3Gen_smul_pureTensor, revMat_matUnit,
        pureTensor_matUnit_eq_iff] at h
      have hij : i = j := by
        calc i = j.rev := h.1.symm
          _ = k.rev.rev := by rw [h.2.2.1]
          _ = k := Fin.rev_rev k
          _ = i.rev := h.2.2.2.2.1.symm
          _ = j.rev.rev := by rw [h.1]
          _ = j := Fin.rev_rev j
      have hjk : j = k := by
        calc j = k.rev := h.2.2.1.symm
          _ = i.rev.rev := by rw [h.2.2.2.2.1]
          _ = i := Fin.rev_rev i
          _ = j.rev := h.1.symm
          _ = k.rev.rev := by rw [h.2.2.1]
          _ = k := Fin.rev_rev k
      exact absurd ⟨hij, hjk⟩ hne
    · simp only [sq, mul_smul, symZ2Gen_smul_pureTensor, symC3Gen_smul_pureTensor,
        revMat_matUnit, pureTensor_matUnit_eq_iff] at h
      have hij : i = j := by
        calc i = k.rev := h.1.symm
          _ = j.rev.rev := by rw [h.2.2.2.2.1]
          _ = j := Fin.rev_rev j
      have hjk : j = k := by
        calc j = i.rev := h.2.2.1.symm
          _ = k.rev.rev := by rw [h.1]
          _ = k := Fin.rev_rev k
      exact absurd ⟨hij, hjk⟩ hne
  rcases Finset.mem_union.mp hs with hs1 | hs2
  · rcases Finset.mem_image.mp hs1 with ⟨⟨i, j, k⟩, hmem, rfl⟩
    exact haux i j k (Finset.mem_filter.mp hmem).2 hfix
  · rcases Finset.mem_image.mp hs2 with ⟨⟨i, j, k⟩, hmem, rfl⟩
    rw [smul_neg] at hfix
    exact haux2 i j k (Finset.mem_filter.mp hmem).2.2 (neg_injective hfix)

/-- Characterization of `C₃`-fixed tensors in the standard schoolbook scheme (`main.tex:499-500`):
`E_{i,j} ⊗ E_{j,k} ⊗ E_{k,i}` is `C₃`-fixed if and only if `i = j = k`. -/
theorem c3_fixed_standardTerm_iff {K : Type*} [CommRing K] [Nontrivial K] (i j k : Fin n) :
    symC3Gen n K • pureTensor (matUnit (K := K) i j) (matUnit j k) (matUnit k i) =
      pureTensor (matUnit i j) (matUnit j k) (matUnit k i) ↔ i = j ∧ j = k := by
  simp only [symC3Gen_smul_pureTensor, pureTensor_matUnit_eq_iff]
  constructor
  · intro h; exact ⟨h.1.symm, h.2.2.1.symm⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Characterization of `ℤ₂`-fixed tensors in the standard schoolbook scheme (`main.tex:500-503`):
`E_{i,j} ⊗ E_{j,k} ⊗ E_{k,i}` is `ℤ₂`-fixed if and only if `i = j = k` and `2 * i + 1 = n`
(which occurs uniquely at the middle index when `n` is odd, and never when `n` is even). -/
theorem z2_fixed_standardTerm_iff {K : Type*} [CommRing K] [Nontrivial K] (i j k : Fin n) :
    symZ2Gen n K • pureTensor (matUnit (K := K) i j) (matUnit j k) (matUnit k i) =
      pureTensor (matUnit i j) (matUnit j k) (matUnit k i) ↔
      i = j ∧ j = k ∧ 2 * i.1 + 1 = n := by
  simp only [symZ2Gen_smul_pureTensor, revMat_matUnit, pureTensor_matUnit_eq_iff]
  constructor
  · intro h
    have hij := fin_rev_fixed_unique h.1 h.2.1
    have hjk := fin_rev_fixed_unique h.2.1 h.2.2.2.1
    have hi := congrArg Fin.val h.1
    simp only [Fin.val_rev] at hi
    exact ⟨hij, hjk, by omega⟩
  · rintro ⟨rfl, rfl, hn⟩
    have hi : i.rev = i := by ext; simp only [Fin.val_rev]; omega
    exact ⟨hi, hi, hi, hi, hi, hi⟩

/-- **Lemma 7 (`C₃` case, `main.tex:526-561`)**: For any diagonal partition `P` of `Fin n`,
`startingPoint K P` is a `C₃`-invariant matrix multiplication scheme, and every `s` in its
non-diagonal part `startingPointFullOrbits K P` has full `C₃`-orbit of size `|C₃| = 3`. -/
theorem startingPoint_lemma_C3 (K : Type*) [CommRing K] [Nontrivial K]
    [DecidableEq (MatTensor n K)] (P : Finpartition (Finset.univ : Finset (Fin n))) :
    IsMatMulScheme (startingPoint K P) ∧
      IsGInvariant (symC3 n K) (startingPoint K P) ∧
      ∀ s ∈ startingPointFullOrbits K P,
        (orbitFinset (symC3 n K) s).card = Nat.card (symC3 n K) := by
  refine ⟨startingPoint_isMatMulScheme K P, ?_, ?_⟩
  · rw [isGInvariant_iff]
    intro g hg x hx
    rcases (mem_symC3_iff g).mp hg with rfl | rfl | rfl
    · simpa using hx
    · exact symC3Gen_mem_startingPoint K P hx
    · rw [sq, mul_smul]
      exact symC3Gen_mem_startingPoint K P (symC3Gen_mem_startingPoint K P hx)
  · intro s hs
    exact orbitFinset_card_eq_natCard_of_trivial_stab (symC3 n K) fun g hg hfix ↦
      symC3Z2_trivial_stab_of_startingPointFullOrbits P hs (symC3_le_symC3Z2 n K hg) hfix

/-- **Lemma 7 (`C₃ × ℤ₂` case, `main.tex:526-561`)**: For any reversal-invariant diagonal
partition `P` of `Fin n`, `startingPoint K P` is a `(C₃ × ℤ₂)`-invariant matrix multiplication
scheme, and every `s` in its non-diagonal part `startingPointFullOrbits K P` has full
`(C₃ × ℤ₂)`-orbit of size `|C₃ × ℤ₂|` (`= 6` for `2 ≤ n`). -/
theorem startingPoint_lemma_C3Z2 (K : Type*) [CommRing K] [Nontrivial K]
    [DecidableEq (MatTensor n K)] {P : Finpartition (Finset.univ : Finset (Fin n))}
    (hP : IsRevInvariantPartition P) :
    IsMatMulScheme (startingPoint K P) ∧
      IsGInvariant (symC3Z2 n K) (startingPoint K P) ∧
      ∀ s ∈ startingPointFullOrbits K P,
        (orbitFinset (symC3Z2 n K) s).card = Nat.card (symC3Z2 n K) := by
  refine ⟨startingPoint_isMatMulScheme K P, ?_, ?_⟩
  · rw [isGInvariant_iff]
    intro g hg x hx
    rcases (mem_symC3Z2_iff g).mp hg with ⟨c, hc, z, hz, rfl⟩
    rw [mul_smul]
    have hzx : z • x ∈ startingPoint K P := by
      rcases (mem_symZ2_iff z).mp hz with rfl | rfl
      · simpa using hx
      · exact symZ2Gen_mem_startingPoint K hP hx
    rcases (mem_symC3_iff c).mp hc with rfl | rfl | rfl
    · simpa using hzx
    · exact symC3Gen_mem_startingPoint K P hzx
    · rw [sq, mul_smul]
      exact symC3Gen_mem_startingPoint K P (symC3Gen_mem_startingPoint K P hzx)
  · intro s hs
    exact orbitFinset_card_eq_natCard_of_trivial_stab (symC3Z2 n K) fun g hg hfix ↦
      symC3Z2_trivial_stab_of_startingPointFullOrbits P hs hg hfix

/-- A reversal-invariant diagonal partition starting point packaged as a `GInvariantScheme` for
`symC3Z2 n K`. -/
noncomputable def startingPointC3Z2GScheme (K : Type*) [Field K]
    {P : Finpartition (Finset.univ : Finset (Fin n))} (hP : IsRevInvariantPartition P) :
    GInvariantScheme n K (symC3Z2 n K) := by
  classical
  exact
    { tensors := startingPoint K P
      isScheme := (startingPoint_lemma_C3Z2 K hP).1
      isInvariant := (startingPoint_lemma_C3Z2 K hP).2.1 }

/-- The underlying `Finset` of `startingPointC3Z2GScheme K hP` is `startingPoint K P`. -/
theorem startingPointC3Z2GScheme_tensors (K : Type*) [Field K]
    {P : Finpartition (Finset.univ : Finset (Fin n))} (hP : IsRevInvariantPartition P) :
    (startingPointC3Z2GScheme K hP).tensors = by classical exact startingPoint K P := by
  classical
  rfl

end DiagonalStartingPoints

end Papers.arxiv_2502_04514

end
