module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, "Lifting for Arbitrary
   Gadgets", arXiv:2503.24351, https://arxiv.org/abs/2503.24351. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.Rank
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2503_24351.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matrix Rank Helpers, Gavinsky–Lovett Biased Rectangles, and Rank Decrement (`arXiv:2503.24351`)

Linear-algebraic and matrix-rank infrastructure over an arbitrary field `R` for Sections 3–4 of
Siddharth Iyer, *Lifting for Arbitrary Gadgets* (`arXiv:2503.24351`):
- `exists_col_basis_subset`, `exists_row_basis_subset`, `exists_col_basis_univ_eq`,
  `exists_row_basis_univ_eq`: finite row/column basis extraction bounded by `Matrix.rank`.
- `rank_pullback_le`, `matrix_rank_smul_le`, `subRank`, `subRank_le_of_subset`, `subRank_le_rank`.
- `rank_decrement_of_monoRect` (`eq:rank-decrement`): for any monochromatic subrectangle
  `Rx × Ry ⊆ A × B`, `subRank R g Rx B + subRank R g A Ry ≤ subRank R g A B + 3`.
- `gavinsky_lovett_biased_monoRect`: the Gavinsky–Lovett biased monochromatic rectangle lemma
  (Section 3, Case 1).
-/

public section

namespace Papers.arxiv_2503_24351

open Cslib.Communication
open scoped Matrix

/-! ## 1. Finite Row/Column Basis Extraction and Pullback Rank -/

/-- Column-basis extraction for any subset `S` of columns in a matrix over field `R`: returns a
linearly independent subset `I ⊆ S` of cardinality at most `M.rank` whose columns span all columns
in `S`. -/
theorem exists_col_basis_subset (R : Type*) [Field R] {X Y : Type*} [Finite X] [Fintype Y]
    (M : Matrix X Y R) (S : Finset Y) :
    ∃ I : Finset Y, I ⊆ S ∧ I.card ≤ M.rank ∧
      LinearIndependent R (fun y : I ↦ fun x : X ↦ M x y.1) ∧
      ∀ y ∈ S, (fun x : X ↦ M x y) ∈
        Submodule.span R (Set.image (fun y' : Y ↦ fun x : X ↦ M x y') (I : Set Y)) := by
  classical
  let := Fintype.ofFinite X
  let colVec : Y → (X → R) := fun y x ↦ M x y
  let cand := S.powerset.filter fun I : Finset Y ↦
    LinearIndependent R (fun y : I ↦ colVec y.1)
  have hne : cand.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    exact linearIndependent_empty_type
  obtain ⟨I, hImem, hImax⟩ := Finset.exists_max_image cand Finset.card hne
  have hIS : I ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hImem).1
  have hIlin : LinearIndependent R (fun y : I ↦ colVec y.1) := (Finset.mem_filter.mp hImem).2
  have hIcard : I.card ≤ M.rank := by
    have hsub : ∀ y : I, colVec y.1 ∈ LinearMap.range M.mulVecLin := by
      intro y
      refine ⟨Pi.single y.1 1, ?_⟩
      ext x
      simp only [colVec, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    let colInRange : I → LinearMap.range M.mulVecLin := fun y ↦ ⟨colVec y.1, hsub y⟩
    have hlinRange : LinearIndependent R colInRange := by
      rw [Fintype.linearIndependent_iff]
      intro g hg y
      have h0 : ∑ z : I, g z • colVec z.1 = 0 := by
        ext x
        have hgx := congr_fun (congrArg Subtype.val hg) x
        simpa [colInRange, Submodule.coe_sum, Submodule.coe_smul] using hgx
      exact (Fintype.linearIndependent_iff.mp hIlin g h0) y
    have hle := hlinRange.fintype_card_le_finrank
    rw [Matrix.rank]
    simpa [Fintype.card_coe] using hle
  refine ⟨I, hIS, hIcard, hIlin, ?_⟩
  intro y hyS
  by_cases hyI : y ∈ I
  · exact Submodule.subset_span ⟨y, hyI, rfl⟩
  · by_contra hnot
    have hInsLin : LinearIndependent R (fun z : ↥(insert y I) ↦ colVec z.1) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      let g' : Y → R := fun w ↦ if hw : w ∈ insert y I then g ⟨w, hw⟩ else 0
      have hsum_eq : ∑ z : ↥(insert y I), g z • colVec z.1 =
          ∑ w ∈ insert y I, g' w • colVec w := by
        rw [Finset.univ_eq_attach]
        symm
        rw [← Finset.sum_attach (insert y I) (fun w ↦ g' w • colVec w)]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        simp only [g', dite_eq_left z.2]
      have hsum_I : ∑ z : I, g ⟨z.1, Finset.mem_insert_of_mem z.2⟩ • colVec z.1 =
          ∑ w ∈ I, g' w • colVec w := by
        rw [Finset.univ_eq_attach]
        symm
        rw [← Finset.sum_attach I (fun w ↦ g' w • colVec w)]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        simp only [g', dite_eq_left (Finset.mem_insert_of_mem z.2)]
      have hsplit : g' y • colVec y + ∑ w ∈ I, g' w • colVec w = 0 := by
        have h1 := hg
        rw [hsum_eq, Finset.sum_insert hyI] at h1
        exact h1
      have hy0 : g' y = 0 := by
        by_contra hne
        have hcomb : colVec y = (-(g' y)⁻¹) • ∑ w ∈ I, g' w • colVec w := by
          have hsc := congrArg (fun v ↦ (-(g' y)⁻¹) • v) hsplit
          simp only [smul_add, smul_smul, neg_mul, inv_mul_cancel₀ hne, neg_one_smul,
            smul_zero] at hsc
          calc
            colVec y = colVec y + (-colVec y + -(g' y)⁻¹ • ∑ w ∈ I, g' w • colVec w) := by
              rw [hsc, add_zero]
            _ = (-(g' y)⁻¹) • ∑ w ∈ I, g' w • colVec w := by abel
        apply hnot
        change colVec y ∈ Submodule.span R (colVec '' ↑I)
        rw [hcomb]
        refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun w hw ↦ ?_)
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, hw, rfl⟩)
      have hsub0 : ∑ z : I, g ⟨z.1, Finset.mem_insert_of_mem z.2⟩ • colVec z.1 = 0 := by
        rw [hsum_I]
        simpa [hy0, zero_smul, zero_add] using hsplit
      have hcoeff0 := Fintype.linearIndependent_iff.mp hIlin
        (fun w : I ↦ g ⟨w.1, Finset.mem_insert_of_mem w.2⟩) hsub0
      intro z
      by_cases hz : z.1 = y
      · have hzeq : z = ⟨y, Finset.mem_insert_self y I⟩ := Subtype.ext hz
        rw [hzeq]
        simpa [g', Finset.mem_insert_self y I] using hy0
      · have hzI : z.1 ∈ I := Finset.mem_of_mem_insert_of_ne z.2 hz
        exact hcoeff0 ⟨z.1, hzI⟩
    have hInsMem : insert y I ∈ cand := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hyS, hIS⟩), hInsLin⟩
    have hcard := hImax (insert y I) hInsMem
    rw [Finset.card_insert_of_notMem hyI] at hcard
    omega

/-- Row-basis extraction for any subset `S` of rows in a matrix over field `R`: returns a linearly
independent subset `I ⊆ S` of cardinality at most `M.rank` whose rows span all rows in `S`. -/
theorem exists_row_basis_subset (R : Type*) [Field R] {X Y : Type*} [Finite X] [Fintype Y]
    (M : Matrix X Y R) (S : Finset X) :
    ∃ I : Finset X, I ⊆ S ∧ I.card ≤ M.rank ∧
      LinearIndependent R (fun x : I ↦ fun y : Y ↦ M x.1 y) ∧
      ∀ x ∈ S, (fun y : Y ↦ M x y) ∈
        Submodule.span R (Set.image (fun x' : X ↦ fun y : Y ↦ M x' y) (I : Set X)) := by
  let := Fintype.ofFinite X
  obtain ⟨I, hIS, hcard, hlin, hspan⟩ := exists_col_basis_subset R Mᵀ S
  rw [Matrix.rank_transpose] at hcard
  exact ⟨I, hIS, hcard, hlin, hspan⟩

/-- Exact column-basis extraction on `Finset.univ`: `I.card = M.rank`. -/
theorem exists_col_basis_univ_eq (R : Type*) [Field R] {X Y : Type*} [Finite X] [Fintype Y]
    (M : Matrix X Y R) :
    ∃ I : Finset Y, I.card = M.rank ∧
      LinearIndependent R (fun y : I ↦ fun x : X ↦ M x y.1) ∧
      ∀ y : Y, (fun x : X ↦ M x y) ∈
        Submodule.span R (Set.image (fun y' : Y ↦ fun x : X ↦ M x y') (I : Set Y)) := by
  classical
  let := Fintype.ofFinite X
  obtain ⟨I, _, hle, hlin, hspan⟩ := exists_col_basis_subset R M Finset.univ
  have hge : M.rank ≤ I.card := by
    have hrange_le : LinearMap.range M.mulVecLin ≤
        Submodule.span R (Set.image (fun y' : Y ↦ fun x : X ↦ M x y') (I : Set Y)) := by
      rintro _ ⟨v, rfl⟩
      have hmv : M.mulVecLin v = ∑ y : Y, v y • (fun x : X ↦ M x y) := by
        ext x
        simp [Matrix.mulVec, dotProduct, mul_comm]
      rw [hmv]
      exact Submodule.sum_mem _ fun y _ ↦ Submodule.smul_mem _ _ (hspan y (Finset.mem_univ y))
    have hfin := Submodule.finrank_mono hrange_le
    have himg_eq : ((fun y' : Y ↦ fun x : X ↦ M x y') '' (I : Set Y)) =
        ((I.image (fun y' : Y ↦ fun x : X ↦ M x y') : Finset (X → R)) : Set (X → R)) := by
      simp
    have hspan_le : Module.finrank R
        (Submodule.span R (Set.image (fun y' : Y ↦ fun x : X ↦ M x y') (I : Set Y))) ≤
        I.card := by
      rw [himg_eq]
      calc
        Module.finrank R
            (Submodule.span R ((I.image (fun y' : Y ↦ fun x : X ↦ M x y') : Finset (X → R)) :
              Set (X → R))) ≤
            (I.image (fun y' : Y ↦ fun x : X ↦ M x y')).card := by
          simpa using finrank_span_le_card
            ((I.image (fun y' : Y ↦ fun x : X ↦ M x y') : Finset (X → R)) : Set (X → R))
        _ ≤ I.card := Finset.card_image_le
    rw [Matrix.rank]
    exact hfin.trans hspan_le
  exact ⟨I, le_antisymm hle hge, hlin, fun y ↦ hspan y (Finset.mem_univ y)⟩

/-- Exact row-basis extraction on `Finset.univ`: `I.card = M.rank`. -/
theorem exists_row_basis_univ_eq (R : Type*) [Field R] {X Y : Type*} [Finite X] [Fintype Y]
    (M : Matrix X Y R) :
    ∃ I : Finset X, I.card = M.rank ∧
      LinearIndependent R (fun x : I ↦ fun y : Y ↦ M x.1 y) ∧
      ∀ x : X, (fun y : Y ↦ M x y) ∈
        Submodule.span R (Set.image (fun x' : X ↦ fun y : Y ↦ M x' y) (I : Set X)) := by
  let := Fintype.ofFinite X
  obtain ⟨I, hcard, hlin, hspan⟩ := exists_col_basis_univ_eq R Mᵀ
  rw [Matrix.rank_transpose] at hcard
  exact ⟨I, hcard, hlin, hspan⟩

/-- Rank of any submatrix / pullback matrix `N x' y' = M (f x') (g y')` never exceeds `M.rank`
over any field `R` (without requiring `f` or `g` to be injective). -/
theorem rank_pullback_le (R : Type*) [Field R] {X Y X' Y' : Type*}
    [Finite X] [Fintype Y] [Finite X'] [Fintype Y']
    (M : Matrix X Y R) (f : X' → X) (g : Y' → Y) :
    (Matrix.of fun x' y' ↦ M (f x') (g y')).rank ≤ M.rank := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite X'
  let N : Matrix X' Y' R := Matrix.of fun x' y' ↦ M (f x') (g y')
  obtain ⟨I, hIcard, hIlin, _⟩ := exists_col_basis_univ_eq R N
  have hsub : ∀ y' : I, (fun x : X ↦ M x (g y'.1)) ∈ LinearMap.range M.mulVecLin := by
    intro y'
    refine ⟨Pi.single (g y'.1) 1, ?_⟩
    ext x
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  let colInRange : I → LinearMap.range M.mulVecLin := fun y' ↦ ⟨fun x ↦ M x (g y'.1), hsub y'⟩
  have hlinRange : LinearIndependent R colInRange := by
    rw [Fintype.linearIndependent_iff]
    intro c hc y'
    have hc_pull : ∑ z : I, c z • (fun x' : X' ↦ N x' z.1) = 0 := by
      ext x'
      have hx' : (∑ z : I, c z • (fun x : X ↦ M x (g z.1))) (f x') = 0 := by
        simpa [colInRange, Submodule.coe_sum, Submodule.coe_smul] using
          congr_fun (congrArg Subtype.val hc) (f x')
      simpa [N] using hx'
    exact Fintype.linearIndependent_iff.mp hIlin c hc_pull y'
  have hle := hlinRange.fintype_card_le_finrank
  rw [Fintype.card_coe] at hle
  rw [← hIcard]
  simpa [Matrix.rank] using hle

/-- Scalar multiplication cannot increase matrix rank over a field. -/
theorem matrix_rank_smul_le {R X Y : Type*} [Field R] [Fintype Y]
    (c : R) (A : Matrix X Y R) :
    (c • A).rank ≤ A.rank := by
  simp only [Matrix.rank]
  have hrange : LinearMap.range (c • A).mulVecLin ≤ LinearMap.range A.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    refine ⟨c • v, ?_⟩
    ext x
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Submodule.finrank_mono hrange

/-- The `0/1` indicator matrix of a combinatorial rectangle `S × T` over `R`. -/
private noncomputable def rectIndMatrix (R : Type*) [Field R] {X Y : Type*}
    (S : Set X) (T : Set Y) : Matrix X Y R := by
  classical
  exact fun x y ↦ if x ∈ S ∧ y ∈ T then 1 else 0

private theorem rank_rectIndMatrix_le_one (R : Type*) [Field R] {X Y : Type*}
    [Fintype Y] (S : Set X) (T : Set Y) :
    (rectIndMatrix R S T).rank ≤ 1 := by
  classical
  let u : X → R := fun x ↦ if x ∈ S then 1 else 0
  have hrange : LinearMap.range (rectIndMatrix R S T).mulVecLin ≤
      Submodule.span R ({u} : Set (X → R)) := by
    rintro _ ⟨v, rfl⟩
    have hmv : (rectIndMatrix R S T).mulVecLin v =
        (∑ y : Y, (if y ∈ T then (1 : R) else 0) * v y) • u := by
      ext x
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
        rectIndMatrix, u, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ T <;> simp [hx, hy]
    rw [hmv]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
  calc
    (rectIndMatrix R S T).rank
      = Module.finrank R (LinearMap.range (rectIndMatrix R S T).mulVecLin) := rfl
    _ ≤ Module.finrank R (Submodule.span R ({u} : Set (X → R))) := Submodule.finrank_mono hrange
    _ ≤ 1 := by simpa using finrank_span_le_card ({u} : Set (X → R))

/-! ## 2. Submatrix Rank and Rank Decrement (`eq:rank-decrement`) -/

/-- Rank of the submatrix of `communicationMatrix R g` restricted to `A × B`. -/
@[expose] noncomputable def subRank (R : Type*) [Field R] {X Y : Type*} (g : X → Y → Bool)
    (A : Finset X) (B : Finset Y) : ℕ :=
  (communicationMatrix R (fun x : A ↦ fun y : B ↦ g x.1 y.1)).rank

theorem subRank_le_of_subset (R : Type*) [Field R] {X Y : Type*} (g : X → Y → Bool)
    {A' A : Finset X} {B' B : Finset Y} (hA : A' ⊆ A) (hB : B' ⊆ B) :
    subRank R g A' B' ≤ subRank R g A B := by
  have h := rank_pullback_le R (communicationMatrix R (fun x : A ↦ fun y : B ↦ g x.1 y.1))
    (fun x : A' ↦ (⟨x.1, hA x.2⟩ : A)) (fun y : B' ↦ (⟨y.1, hB y.2⟩ : B))
  have heq : (Matrix.of fun (x' : A') (y' : B') ↦
      communicationMatrix R (fun (x : A) (y : B) ↦ g x.1 y.1)
        ⟨x'.1, hA x'.2⟩ ⟨y'.1, hB y'.2⟩) =
      communicationMatrix R (fun x : A' ↦ fun y : B' ↦ g x.1 y.1) := by
    ext x' y'; rfl
  rwa [heq] at h

theorem subRank_le_rank (R : Type*) [Field R] {X Y : Type*} [Finite X] [Fintype Y]
    (g : X → Y → Bool) (A : Finset X) (B : Finset Y) :
    subRank R g A B ≤ (communicationMatrix R g).rank := by
  have h := rank_pullback_le R (communicationMatrix R g) (fun x : A ↦ x.1) (fun y : B ↦ y.1)
  have heq : (Matrix.of fun (x' : A) (y' : B) ↦ communicationMatrix R g x'.1 y'.1) =
      communicationMatrix R (fun x : A ↦ fun y : B ↦ g x.1 y.1) := by
    ext x' y'; rfl
  rwa [heq] at h

/-- **Rank decrement on a monochromatic subrectangle** (`arXiv:2503.24351`, Section 4,
eq. `eq:rank-decrement`): for any monochromatic subrectangle `Rx × Ry ⊆ A × B`,
`subRank R g Rx B + subRank R g A Ry ≤ subRank R g A B + 3`. -/
theorem rank_decrement_of_monoRect (R : Type*) [Field R] {X Y : Type*}
    (g : X → Y → Bool) {A Rx : Finset X} {B Ry : Finset Y}
    (hRx : Rx ⊆ A) (hRy : Ry ⊆ B) (hmono : IsMonoFinRect g Rx Ry) :
    subRank R g Rx B + subRank R g A Ry ≤ subRank R g A B + 3 := by
  classical
  obtain ⟨c, hc⟩ := hmono
  let cR : R := if c then 1 else 0
  let M_AB : Matrix A B R := communicationMatrix R (fun x : A ↦ fun y : B ↦ g x.1 y.1)
  let RxInA : Set A := {x : A | x.1 ∈ Rx}
  let RyInB : Set B := {y : B | y.1 ∈ Ry}
  let Rmat : Matrix A B R := cR • rectIndMatrix R RxInA RyInB
  let M' : Matrix A B R := M_AB - Rmat
  have hRmat_rk : (-Rmat).rank ≤ 1 := by
    have hneg : -Rmat = (-cR) • rectIndMatrix R RxInA RyInB := by
      ext x y; simp [Rmat]
    rw [hneg]
    exact le_trans (matrix_rank_smul_le (-cR) _) (rank_rectIndMatrix_le_one R RxInA RyInB)
  have hM'_rk : M'.rank ≤ subRank R g A B + 1 := by
    have hsub : M' = M_AB + (-Rmat) := sub_eq_add_neg M_AB Rmat
    rw [hsub]
    exact (fact_rank_subadd M_AB (-Rmat)).trans (Nat.add_le_add_left hRmat_rk _)
  have htop_le : subRank R g Rx B ≤ 1 + subRank R g Rx (B \ Ry) := by
    let N : Matrix Rx B R := communicationMatrix R (fun x : Rx ↦ fun y : B ↦ g x.1 y.1)
    let N1 : Matrix Rx B R := cR • rectIndMatrix R Set.univ RyInB
    let N2 : Matrix Rx B R := fun x y ↦ if y.1 ∈ Ry then 0 else N x y
    have hN_split : N = N1 + N2 := by
      ext x y
      change N x y = cR * rectIndMatrix R Set.univ RyInB x y + N2 x y
      dsimp [N, N1, N2, cR, rectIndMatrix, RyInB]
      by_cases hy : y.1 ∈ Ry
      · have hgc : g x.1 y.1 = c := hc x.1 x.2 y.1 hy
        cases hc_val : c <;> simp [hy, hgc, hc_val]
      · simp [hy]
    have hN1_rk : N1.rank ≤ 1 :=
      (matrix_rank_smul_le cR _).trans (rank_rectIndMatrix_le_one R _ _)
    have hN2_rk : N2.rank ≤ subRank R g Rx (B \ Ry) := by
      obtain ⟨J, hJcard, hJlin, _⟩ := exists_col_basis_univ_eq R N2
      have hJsub : ∀ y : J, y.1.1 ∉ Ry := by
        intro y hy
        have hcol0 : (fun x : Rx ↦ N2 x y.1) = 0 := by
          ext x; simp [N2, hy]
        have hc0 := Fintype.linearIndependent_iff.mp hJlin (Pi.single y 1) (by
          rw [Finset.sum_eq_single y]
          · simp [hcol0]
          · intro y' _ hne; simp [hne]
          · intro hnot; exact absurd (Finset.mem_univ y) hnot) y
        simp at hc0
      let Nsub : Matrix Rx (↥(B \ Ry)) R :=
        communicationMatrix R (fun x : Rx ↦ fun y : ↥(B \ Ry) ↦ g x.1 y.1)
      let colSub : J → LinearMap.range Nsub.mulVecLin := fun y ↦
        ⟨fun x ↦ Nsub x ⟨y.1.1, Finset.mem_sdiff.mpr ⟨y.1.2, hJsub y⟩⟩,
         ⟨Pi.single ⟨y.1.1, Finset.mem_sdiff.mpr ⟨y.1.2, hJsub y⟩⟩ 1, by
           ext x; simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩⟩
      have hlinSub : LinearIndependent R colSub := by
        rw [Fintype.linearIndependent_iff]
        intro a ha y
        have hzero : ∑ z : J, a z • (fun x : Rx ↦ N2 x z.1) = 0 := by
          ext x
          have hx := congr_fun (congrArg Subtype.val ha) x
          have hsub_eq : ∀ z : J,
              Nsub x ⟨z.1.1, Finset.mem_sdiff.mpr ⟨z.1.2, hJsub z⟩⟩ = N2 x z.1 := by
            intro z; simp [Nsub, N2, N, hJsub z, communicationMatrix_apply]
          simpa [colSub, Submodule.coe_sum, Submodule.coe_smul, hsub_eq] using hx
        exact Fintype.linearIndependent_iff.mp hJlin a hzero y
      have hle := hlinSub.fintype_card_le_finrank
      rw [Fintype.card_coe] at hle
      rw [← hJcard]
      simpa [subRank, Nsub, Matrix.rank] using hle
    calc
      subRank R g Rx B = N.rank := rfl
      _ = (N1 + N2).rank := by rw [hN_split]
      _ ≤ N1.rank + N2.rank := fact_rank_subadd N1 N2
      _ ≤ 1 + subRank R g Rx (B \ Ry) := add_le_add hN1_rk hN2_rk
  have hleft_le : subRank R g A Ry ≤ 1 + subRank R g (A \ Rx) Ry := by
    let K : Matrix A Ry R := communicationMatrix R (fun x : A ↦ fun y : Ry ↦ g x.1 y.1)
    let K1 : Matrix A Ry R := cR • rectIndMatrix R RxInA Set.univ
    let K2 : Matrix A Ry R := fun x y ↦ if x.1 ∈ Rx then 0 else K x y
    have hK_split : K = K1 + K2 := by
      ext x y
      change K x y = cR * rectIndMatrix R RxInA Set.univ x y + K2 x y
      dsimp [K, K1, K2, cR, rectIndMatrix, RxInA]
      by_cases hx : x.1 ∈ Rx
      · have hgc : g x.1 y.1 = c := hc x.1 hx y.1 y.2
        cases hc_val : c <;> simp [hx, hgc, hc_val]
      · simp [hx]
    have hK1_rk : K1.rank ≤ 1 :=
      (matrix_rank_smul_le cR _).trans (rank_rectIndMatrix_le_one R _ _)
    have hK2_rk : K2.rank ≤ subRank R g (A \ Rx) Ry := by
      obtain ⟨I, hIcard, hIlin, _⟩ := exists_row_basis_univ_eq R K2
      have hIsub : ∀ x : I, x.1.1 ∉ Rx := by
        intro x hx
        have hrow0 : (fun y : Ry ↦ K2 x.1 y) = 0 := by
          ext y; simp [K2, hx]
        have hc0 := Fintype.linearIndependent_iff.mp hIlin (Pi.single x 1) (by
          rw [Finset.sum_eq_single x]
          · ext y; simp [hrow0]
          · intro x' _ hne; simp [hne]
          · intro hnot; exact absurd (Finset.mem_univ x) hnot) x
        simp at hc0
      let Ksub : Matrix (↥(A \ Rx)) Ry R :=
        communicationMatrix R (fun x : ↥(A \ Rx) ↦ fun y : Ry ↦ g x.1 y.1)
      let rowSub : I → LinearMap.range Ksubᵀ.mulVecLin := fun x ↦
        ⟨fun y ↦ Ksub ⟨x.1.1, Finset.mem_sdiff.mpr ⟨x.1.2, hIsub x⟩⟩ y,
         ⟨Pi.single ⟨x.1.1, Finset.mem_sdiff.mpr ⟨x.1.2, hIsub x⟩⟩ 1, by
           ext y; simp⟩⟩
      have hlinSub : LinearIndependent R rowSub := by
        rw [Fintype.linearIndependent_iff]
        intro a ha x
        have hzero : ∑ z : I, a z • (fun y : Ry ↦ K2 z.1 y) = 0 := by
          ext y
          have hy := congr_fun (congrArg Subtype.val ha) y
          have hsub_eq : ∀ z : I,
              Ksub ⟨z.1.1, Finset.mem_sdiff.mpr ⟨z.1.2, hIsub z⟩⟩ y = K2 z.1 y := by
            intro z; simp [Ksub, K2, K, hIsub z, communicationMatrix_apply]
          simpa [rowSub, Submodule.coe_sum, Submodule.coe_smul, hsub_eq] using hy
        exact Fintype.linearIndependent_iff.mp hIlin a hzero x
      have hle := hlinSub.fintype_card_le_finrank
      rw [Fintype.card_coe, ← Matrix.rank, Matrix.rank_transpose] at hle
      rw [← hIcard]
      exact hle
    calc
      subRank R g A Ry = K.rank := rfl
      _ = (K1 + K2).rank := by rw [hK_split]
      _ ≤ K1.rank + K2.rank := fact_rank_subadd K1 K2
      _ ≤ 1 + subRank R g (A \ Rx) Ry := add_le_add hK1_rk hK2_rk
  let Mtr := communicationMatrix R (fun x : Rx ↦ fun y : ↥(B \ Ry) ↦ g x.1 y.1)
  let Mbl := communicationMatrix R (fun x : ↥(A \ Rx) ↦ fun y : Ry ↦ g x.1 y.1)
  obtain ⟨I₁, hI₁card, hI₁lin, _⟩ := exists_row_basis_univ_eq R Mtr
  obtain ⟨I₂, hI₂card, hI₂lin, _⟩ := exists_row_basis_univ_eq R Mbl
  let I₁A : Finset A := I₁.image fun x ↦ ⟨x.1, hRx x.2⟩
  let I₂A : Finset A := I₂.image fun x ↦ ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩
  have hI₁A_card : I₁A.card = I₁.card := Finset.card_image_of_injective I₁
    (by rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ h; simpa using h)
  have hI₂A_card : I₂A.card = I₂.card := Finset.card_image_of_injective I₂
    (by rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ h; simpa using h)
  have hdisj : Disjoint I₁A I₂A := by
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    rcases Finset.mem_image.mp ha₁ with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp ha₂ with ⟨x₂, _, hx⟩
    have hx' : x₂.1 = x₁.1 := congrArg Subtype.val hx
    have hnot : x₂.1 ∉ Rx := (Finset.mem_sdiff.mp x₂.2).2
    exact hnot (hx' ▸ x₁.2)
  let rowUnion : ↥(I₁A ∪ I₂A) → LinearMap.range M'ᵀ.mulVecLin := fun x ↦
    ⟨fun y : B ↦ M' x.1 y, ⟨Pi.single x.1 1, by ext y; simp⟩⟩
  have hlinUnion : LinearIndependent R rowUnion := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    let coeffA : A → R := fun x ↦ if hx : x ∈ I₁A ∪ I₂A then a ⟨x, hx⟩ else 0
    have hsum_all : ∀ y : B, (∑ x ∈ I₁A, coeffA x * M' x y) +
        (∑ x ∈ I₂A, coeffA x * M' x y) = 0 := by
      intro y
      have hy := congr_fun (congrArg Subtype.val ha) y
      have h0 : ∑ x : ↥(I₁A ∪ I₂A), a x * M' x.1 y = 0 := by
        simpa [rowUnion, Submodule.coe_sum, Submodule.coe_smul] using hy
      have hattach : (∑ x ∈ I₁A ∪ I₂A, coeffA x * M' x y) =
          ∑ x : ↥(I₁A ∪ I₂A), a x * M' x.1 y := by
        rw [← Finset.sum_coe_sort (I₁A ∪ I₂A) (fun x ↦ coeffA x * M' x y)]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        dsimp only [coeffA]
        split_ifs with hmem
        · rfl
        · exact absurd x.2 hmem
      rw [← Finset.sum_union hdisj, hattach, h0]
    have hcoeff2_sub : ∀ x₂ ∈ I₂, coeffA ⟨x₂.1, (Finset.mem_sdiff.mp x₂.2).1⟩ = 0 := by
      let f₂ : ↥(A \ Rx) → A := fun x₂ ↦ ⟨x₂.1, (Finset.mem_sdiff.mp x₂.2).1⟩
      have hf₂ : Function.Injective f₂ := by rintro ⟨x₁, _⟩ ⟨x₂, _⟩ h; simpa [f₂] using h
      let b : ↥(A \ Rx) → R := fun x₂ ↦ coeffA (f₂ x₂)
      have hb0 : ∑ x₂ : I₂, b x₂.1 • (fun y : Ry ↦ Mbl x₂.1 y) = 0 := by
        ext y
        have hsum_y := hsum_all ⟨y.1, hRy y.2⟩
        have hpart1 : ∑ x ∈ I₁A, coeffA x * M' x ⟨y.1, hRy y.2⟩ = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          rcases Finset.mem_image.mp hx with ⟨x₁, _, rfl⟩
          have hgc := hc x₁.1 x₁.2 y.1 y.2
          have hM0 : M' ⟨x₁.1, hRx x₁.2⟩ ⟨y.1, hRy y.2⟩ = 0 := by
            dsimp [M', M_AB, Rmat, rectIndMatrix, RxInA, RyInB, cR]
            cases hc_val : c <;> simp [x₁.2, y.2, hgc, hc_val]
          rw [hM0, mul_zero]
        rw [hpart1, zero_add] at hsum_y
        have himg2 : ∑ x ∈ I₂A, coeffA x * M' x ⟨y.1, hRy y.2⟩ =
            ∑ x₂ ∈ I₂, b x₂ * Mbl x₂ y := by
          dsimp [I₂A]
          rw [Finset.sum_image (fun x₁ _ x₂ _ h ↦ hf₂ h)]
          refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
          have hnot : x₂.1 ∉ Rx := (Finset.mem_sdiff.mp x₂.2).2
          have hMeq : M' (f₂ x₂) ⟨y.1, hRy y.2⟩ = Mbl x₂ y := by
            dsimp [f₂, M', M_AB, Rmat, rectIndMatrix, RxInA, Mbl]
            simp [hnot]
          rw [hMeq]
        rw [himg2, ← Finset.sum_coe_sort I₂ (fun x₂ ↦ b x₂ * Mbl x₂ y)] at hsum_y
        simpa using hsum_y
      have hcoef := Fintype.linearIndependent_iff.mp hI₂lin (fun x₂ : I₂ ↦ b x₂.1) hb0
      intro x₂ hx₂
      exact hcoef ⟨x₂, hx₂⟩
    have hI₂A_zero : ∀ x ∈ I₂A, coeffA x = 0 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨x₂, hx₂, rfl⟩
      exact hcoeff2_sub x₂ hx₂
    have hcoeff1_sub : ∀ x₁ ∈ I₁, coeffA ⟨x₁.1, hRx x₁.2⟩ = 0 := by
      let f₁ : ↥Rx → A := fun x₁ ↦ ⟨x₁.1, hRx x₁.2⟩
      have hf₁ : Function.Injective f₁ := by rintro ⟨x₁, _⟩ ⟨x₂, _⟩ h; simpa [f₁] using h
      let b : ↥Rx → R := fun x₁ ↦ coeffA (f₁ x₁)
      have hb0 : ∑ x₁ : I₁, b x₁.1 • (fun y : ↥(B \ Ry) ↦ Mtr x₁.1 y) = 0 := by
        ext y
        have hyB : y.1 ∈ B := (Finset.mem_sdiff.mp y.2).1
        have hyNot : y.1 ∉ Ry := (Finset.mem_sdiff.mp y.2).2
        have hsum_y := hsum_all ⟨y.1, hyB⟩
        have hpart2 : ∑ x ∈ I₂A, coeffA x * M' x ⟨y.1, hyB⟩ = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by rw [hI₂A_zero x hx, zero_mul]
        rw [hpart2, add_zero] at hsum_y
        have himg1 : ∑ x ∈ I₁A, coeffA x * M' x ⟨y.1, hyB⟩ =
            ∑ x₁ ∈ I₁, b x₁ * Mtr x₁ y := by
          dsimp [I₁A]
          rw [Finset.sum_image (fun x₁ _ x₂ _ h ↦ hf₁ h)]
          refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
          have hMeq : M' (f₁ x₁) ⟨y.1, hyB⟩ = Mtr x₁ y := by
            dsimp [f₁, M', M_AB, Rmat, rectIndMatrix, RyInB, Mtr]
            simp [hyNot]
          rw [hMeq]
        rw [himg1, ← Finset.sum_coe_sort I₁ (fun x₁ ↦ b x₁ * Mtr x₁ y)] at hsum_y
        simpa using hsum_y
      have hcoef := Fintype.linearIndependent_iff.mp hI₁lin (fun x₁ : I₁ ↦ b x₁.1) hb0
      intro x₁ hx₁
      exact hcoef ⟨x₁, hx₁⟩
    intro x
    rcases Finset.mem_union.mp x.2 with hx₁ | hx₂
    · rcases Finset.mem_image.mp hx₁ with ⟨x₁, hx₁mem, hxeq⟩
      have h0 : coeffA x.1 = 0 := by rw [← hxeq]; exact hcoeff1_sub x₁ hx₁mem
      dsimp only [coeffA] at h0
      split_ifs at h0 with hmem
      · exact h0
      · exact absurd x.2 hmem
    · rcases Finset.mem_image.mp hx₂ with ⟨x₂, hx₂mem, hxeq⟩
      have h0 : coeffA x.1 = 0 := by rw [← hxeq]; exact hcoeff2_sub x₂ hx₂mem
      dsimp only [coeffA] at h0
      split_ifs at h0 with hmem
      · exact h0
      · exact absurd x.2 hmem
  have hmid_le : subRank R g Rx (B \ Ry) + subRank R g (A \ Rx) Ry ≤ M'.rank := by
    have hcard_le := hlinUnion.fintype_card_le_finrank
    rw [Fintype.card_coe, Finset.card_union_of_disjoint hdisj, hI₁A_card, hI₂A_card,
      hI₁card, hI₂card, ← Matrix.rank, Matrix.rank_transpose] at hcard_le
    exact hcard_le
  omega

/-! ## 3. Gavinsky–Lovett Biased Monochromatic Rectangle Lemma -/

/-- **Gavinsky–Lovett biased monochromatic rectangle lemma** (`arXiv:2503.24351`, Section 3,
Case 1): if `g : X → Y → Bool` misses value `b` on fewer than
`|X| · |Y| / (4 · max 1 (rk_R g))` inputs over any field `R`, then `g` contains a monochromatic
rectangle `A × B` with `2 · |A| > |X|` and `2 · |B| > |Y|` (hence density `> 1/4`). -/
theorem gavinsky_lovett_biased_monoRect (R : Type*) [Field R] {X Y : Type*}
    [Fintype X] [Fintype Y] (g : X → Y → Bool) (b : Bool)
    (hbias : 4 * max 1 (communicationMatrix R g).rank *
        (Finset.univ.filter fun xy : X × Y ↦ g xy.1 xy.2 ≠ b).card <
      Fintype.card X * Fintype.card Y) :
    ∃ A : Finset X, ∃ B : Finset Y,
      A.Nonempty ∧ B.Nonempty ∧
      (∀ x ∈ A, ∀ y ∈ B, g x y = b) ∧
      Fintype.card X < 2 * A.card ∧ Fintype.card Y < 2 * B.card := by
  classical
  let r := max 1 (communicationMatrix R g).rank
  have hrpos : 1 ≤ r := le_max_left 1 _
  have hXYpos : 0 < Fintype.card X * Fintype.card Y := lt_of_le_of_lt (Nat.zero_le _) hbias
  let badCountX : X → ℕ := fun x ↦ (Finset.univ.filter fun y : Y ↦ g x y ≠ b).card
  have hbadSum : (∑ x : X, badCountX x) =
      (Finset.univ.filter fun xy : X × Y ↦ g xy.1 xy.2 ≠ b).card := by
    rw [Finset.card_filter,
      Fintype.sum_prod_type (fun xy : X × Y ↦ if g xy.1 xy.2 ≠ b then 1 else 0)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [badCountX, Finset.card_filter]
  let E : Finset X := Finset.univ.filter fun x : X ↦ 2 * r * badCountX x < Fintype.card Y
  have hEc_card : 2 * Eᶜ.card < Fintype.card X := by
    have hmarkov : Fintype.card Y * Eᶜ.card ≤ ∑ x ∈ Eᶜ, 2 * r * badCountX x := by
      calc
        Fintype.card Y * Eᶜ.card = ∑ _x ∈ Eᶜ, Fintype.card Y := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ Eᶜ, 2 * r * badCountX x := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          simp only [E, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
            not_lt] at hx
          exact hx
    have hsum_le : ∑ x ∈ Eᶜ, 2 * r * badCountX x ≤
        2 * r * (Finset.univ.filter fun xy : X × Y ↦ g xy.1 xy.2 ≠ b).card := by
      rw [← Finset.mul_sum, ← hbadSum]
      exact Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ ↦ Nat.zero_le _))
    have hmul : 2 * Eᶜ.card * Fintype.card Y < Fintype.card X * Fintype.card Y := by
      calc
        2 * Eᶜ.card * Fintype.card Y = 2 * (Fintype.card Y * Eᶜ.card) := by ring
        _ ≤ 2 * (2 * r * (Finset.univ.filter fun xy : X × Y ↦ g xy.1 xy.2 ≠ b).card) :=
          Nat.mul_le_mul_left 2 (hmarkov.trans hsum_le)
        _ = 4 * r * (Finset.univ.filter fun xy : X × Y ↦ g xy.1 xy.2 ≠ b).card := by ring
        _ < Fintype.card X * Fintype.card Y := hbias
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hE_large : Fintype.card X < 2 * E.card := by
    have hcomp : E.card + Eᶜ.card = Fintype.card X := Finset.card_add_card_compl E
    omega
  have hE_ne : E.Nonempty := Finset.card_pos.mp (by omega)
  let M := communicationMatrix R g
  obtain ⟨I, hIE, hIrank, _, hIspan⟩ := exists_row_basis_subset R M E
  have hIr : I.card ≤ r := hIrank.trans (le_max_right 1 _)
  let B : Finset Y := Finset.univ.filter fun y : Y ↦ ∀ x ∈ I, g x y = b
  have hBc_card : 2 * Bᶜ.card < Fintype.card Y := by
    by_cases hIempty : I = ∅
    · have hB_univ : B = Finset.univ := by ext y; simp [B, hIempty]
      have hBc0 : Bᶜ.card = 0 := by simp [hB_univ]
      have hYpos : 0 < Fintype.card Y := Nat.pos_of_mul_pos_left hXYpos
      omega
    · have hIne : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr hIempty
      have hunion : Bᶜ ⊆ I.biUnion fun x ↦ Finset.univ.filter fun y : Y ↦ g x y ≠ b := by
        intro y hy
        simp only [B, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
          not_forall] at hy
        rcases hy with ⟨x, hxI, hne⟩
        exact Finset.mem_biUnion.mpr ⟨x, hxI, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hne⟩⟩
      have hB_le_sum : Bᶜ.card ≤ ∑ x ∈ I, badCountX x :=
        (Finset.card_le_card hunion).trans Finset.card_biUnion_le
      have hlt_mul : (∑ x ∈ I, 2 * r * badCountX x) < I.card * Fintype.card Y := by
        have hlt_each : ∀ x ∈ I, 2 * r * badCountX x < Fintype.card Y := fun x hxI ↦
          (Finset.mem_filter.mp (hIE hxI)).2
        calc
          ∑ x ∈ I, 2 * r * badCountX x < ∑ _x ∈ I, Fintype.card Y :=
            Finset.sum_lt_sum_of_nonempty hIne hlt_each
          _ = I.card * Fintype.card Y := by rw [Finset.sum_const, smul_eq_mul]
      have hmul_lt : 2 * Bᶜ.card * r < r * Fintype.card Y := by
        calc
          2 * Bᶜ.card * r = 2 * r * Bᶜ.card := by ring
          _ ≤ 2 * r * ∑ x ∈ I, badCountX x := Nat.mul_le_mul_left _ hB_le_sum
          _ = ∑ x ∈ I, 2 * r * badCountX x := by rw [Finset.mul_sum]
          _ < I.card * Fintype.card Y := hlt_mul
          _ ≤ r * Fintype.card Y := Nat.mul_le_mul_right _ hIr
      have hmul_lt' : r * (2 * Bᶜ.card) < r * Fintype.card Y := by
        simpa [Nat.mul_comm, Nat.mul_assoc] using hmul_lt
      exact Nat.lt_of_mul_lt_mul_left hmul_lt'
  have hB_large : Fintype.card Y < 2 * B.card := by
    have hcomp : B.card + Bᶜ.card = Fintype.card Y := Finset.card_add_card_compl B
    omega
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨E, B, hE_ne, hB_ne, ?_, hE_large, hB_large⟩
  intro x hxE y hyB
  have hyB_prop : ∀ x' ∈ I, g x' y = b := (Finset.mem_filter.mp hyB).2
  have hspan_x := hIspan x hxE
  cases b
  · have hzero : M x y = 0 := by
      refine Submodule.span_induction
        (p := fun v : Y → R ↦ fun _ ↦ v y = 0) ?_ ?_ ?_ ?_ hspan_x
      · rintro _ ⟨x', hx'I, rfl⟩
        simp [M, communicationMatrix_apply, hyB_prop x' hx'I]
      · rfl
      · intro u v _ _ hu hv; change u y + v y = 0; rw [hu, hv, add_zero]
      · intro c u _ hu; change c * u y = 0; rw [hu, mul_zero]
    cases hxy : g x y
    · rfl
    · exfalso
      have h1 : M x y = 1 := by simp [M, communicationMatrix_apply, hxy]
      rw [h1] at hzero
      exact one_ne_zero hzero
  · obtain ⟨y₀, hy₀⟩ := hB_ne
    have hy₀_prop : ∀ x' ∈ I, g x' y₀ = true := (Finset.mem_filter.mp hy₀).2
    have hconst : M x y = M x y₀ := by
      refine Submodule.span_induction
        (p := fun v : Y → R ↦ fun _ ↦ v y = v y₀) ?_ ?_ ?_ ?_ hspan_x
      · rintro _ ⟨x', hx'I, rfl⟩
        simp [M, communicationMatrix_apply, hyB_prop x' hx'I, hy₀_prop x' hx'I]
      · rfl
      · intro u v _ _ hu hv; change u y + v y = u y₀ + v y₀; rw [hu, hv]
      · intro c u _ hu; change c * u y = c * u y₀; rw [hu]
    have htrue0 : g x y₀ = true := by
      by_contra hnot
      have hfalse0 : g x y₀ = false := Bool.eq_false_iff.mpr hnot
      have hM0 : M x y₀ = 0 := by simp [M, communicationMatrix_apply, hfalse0]
      have hB_sub : B ⊆ Finset.univ.filter fun y' : Y ↦ g x y' ≠ true := by
        intro y' hy'
        have hy'_prop : ∀ x' ∈ I, g x' y' = true := (Finset.mem_filter.mp hy').2
        have hconst' : M x y' = M x y₀ := by
          refine Submodule.span_induction
            (p := fun v : Y → R ↦ fun _ ↦ v y' = v y₀) ?_ ?_ ?_ ?_ hspan_x
          · rintro _ ⟨x', hx'I, rfl⟩
            simp [M, communicationMatrix_apply, hy'_prop x' hx'I, hy₀_prop x' hx'I]
          · rfl
          · intro u v _ _ hu hv; change u y' + v y' = u y₀ + v y₀; rw [hu, hv]
          · intro c u _ hu; change c * u y' = c * u y₀; rw [hu]
        have hMy' : M x y' = 0 := hconst'.trans hM0
        have hgf : g x y' = false := by
          cases hg' : g x y'
          · rfl
          · exfalso; simp [M, communicationMatrix_apply, hg'] at hMy'
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ y', by simp [hgf]⟩
      have hB_le : B.card ≤ badCountX x := Finset.card_le_card hB_sub
      have hx_good : 2 * r * badCountX x < Fintype.card Y := (Finset.mem_filter.mp hxE).2
      have h2B : 2 * B.card < Fintype.card Y := by
        calc
          2 * B.card ≤ 2 * badCountX x := Nat.mul_le_mul_left 2 hB_le
          _ ≤ 2 * r * badCountX x := by
            have := Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left (badCountX x) hrpos)
            simpa [Nat.mul_assoc] using this
          _ < Fintype.card Y := hx_good
      omega
    cases hxy : g x y
    · exfalso
      have h0 : M x y = 0 := by simp [M, communicationMatrix_apply, hxy]
      have h1 : M x y₀ = 1 := by simp [M, communicationMatrix_apply, htrue0]
      rw [h0, h1] at hconst
      exact zero_ne_one hconst
    · rfl

end Papers.arxiv_2503_24351
