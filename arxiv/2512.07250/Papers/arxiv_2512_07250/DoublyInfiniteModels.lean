module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil, "Non-Hermitian
   Bose-Hubbard-like quantum models", arXiv:2512.07250 (v1), https://arxiv.org/abs/2512.07250,
   DOI: https://doi.org/10.1088/1742-6596/3152/1/012023. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (CC-BY-4.0, https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07250.MatrixContinuedFractions

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Doubly-Infinite Matrix Models and Bidirectional Green's Functions

This module formalizes Section 5.2 (including Lemma 1) of `arXiv:2512.07250v1`:
bidirectional `[-M, N]` block-tridiagonal Hamiltonians, doubly-infinite `ℤ`-indexed
block-tridiagonal resolvent equations, and the central Green's function determinant formula
`G(z) = det F₀(z)` with `F₀(z) = [A₀ - z I - C₀ F₋₁(z) B₋₁ - B₀ F₁(z) C₁]⁻¹`.

## Main declarations

- `biTruncatedBlockTridiag`, `biTruncated_greensFunction_formula`: finite `[-M, N]`
  block-tridiagonal partitioned model and Schur-complement proof that the central `(0, 0)` block of
  `(ℍ - z I)⁻¹` equals `F₀(z)` with determinant `det F₀(z)`.
- `doublyInfinite_resolvent_zero_eq`, `doublyInfinite_resolvent_exists`,
  `doublyInfinite_greensFunction_det`: `ℤ`-indexed doubly-infinite resolvent solution existence,
  uniqueness at site `0` under outward matrix continued-fraction boundary recurrences, and Lemma 1
  (`G(z) = det F₀(z)`).
- `hermitizedTwoSiteBidirectional_greensFunction`: concrete `6 × 6` complex bidirectional
  Hermitized sanity check verifying `G(1) = det F₀(1) = 9 / 25`.

## Source correspondence

- Doubly-infinite partitioned block-tridiagonal Hamiltonian and left/right continued-fraction
  recurrences: `\label{bimatrix}`, `\label{bilcf}` (Section 5.2).
- Central block Green's function determinant formula (Lemma 1): `\label{humacf}`,
  `\label{lemmautwo}` (Section 5.2).
-/

@[expose] public section

namespace Papers.arxiv_2512_07250

open scoped Matrix

/-! ### Bidirectional `[-M, N]` Partitioned Matrix Models -/

/-- Finite `[-M, N]` block-tridiagonal truncation indexed by `(Fin M ⊕ Unit) ⊕ Fin N`,
corresponding to left sites `{-M, ..., -1}`, central site `{0}`, and right sites `{1, ..., N}`. -/
def biTruncatedBlockTridiag {R : Type*} [Zero R] (M N d : ℕ)
    (A_L : Fin M → Matrix (Fin d) (Fin d) R)
    (B_L C_L : Fin (M - 1) → Matrix (Fin d) (Fin d) R)
    (B_minus1 C_zero A_zero B_zero C_one : Matrix (Fin d) (Fin d) R)
    (A_R : Fin N → Matrix (Fin d) (Fin d) R)
    (B_R C_R : Fin (N - 1) → Matrix (Fin d) (Fin d) R) :
    Matrix ((Fin M ⊕ Unit) ⊕ Fin N) ((Fin M ⊕ Unit) ⊕ Fin N) (Matrix (Fin d) (Fin d) R) :=
  let H_L := blockTridiag M d A_L B_L C_L
  let B_LC : Matrix (Fin M) Unit (Matrix (Fin d) (Fin d) R) :=
    Matrix.of fun i _ ↦ if i.val + 1 = M then B_minus1 else 0
  let C_CL : Matrix Unit (Fin M) (Matrix (Fin d) (Fin d) R) :=
    Matrix.of fun _ j ↦ if j.val + 1 = M then C_zero else 0
  let H_0 : Matrix Unit Unit (Matrix (Fin d) (Fin d) R) :=
    Matrix.of fun _ _ ↦ A_zero
  let H_LU := Matrix.fromBlocks H_L B_LC C_CL H_0
  let H_R := blockTridiag N d A_R B_R C_R
  let B_UR : Matrix (Fin M ⊕ Unit) (Fin N) (Matrix (Fin d) (Fin d) R) :=
    Matrix.of fun u j ↦
      match u with
      | Sum.inl _ => 0
      | Sum.inr () => if j.val = 0 then B_zero else 0
  let C_RU : Matrix (Fin N) (Fin M ⊕ Unit) (Matrix (Fin d) (Fin d) R) :=
    Matrix.of fun i u ↦
      match u with
      | Sum.inl _ => 0
      | Sum.inr () => if i.val = 0 then C_one else 0
  Matrix.fromBlocks H_LU B_UR C_RU H_R

private def blockFlattenRect {ι₁ ι₂ : Type*} {d : ℕ} {R : Type*}
    (P : Matrix ι₁ ι₂ (Matrix (Fin d) (Fin d) R)) :
    Matrix (ι₁ × Fin d) (ι₂ × Fin d) R :=
  Matrix.of fun p q ↦ P p.1 q.1 p.2 q.2

@[local simp]
private lemma blockFlattenRect_apply {ι₁ ι₂ : Type*} {d : ℕ} {R : Type*}
    (P : Matrix ι₁ ι₂ (Matrix (Fin d) (Fin d) R)) (p : ι₁ × Fin d) (q : ι₂ × Fin d) :
    blockFlattenRect P p q = P p.1 q.1 p.2 q.2 :=
  rfl

private lemma reindex_sub_eq {m n : Type*} {R : Type*} [Sub R]
    (e : m ≃ n) (A B : Matrix m m R) :
    (A - B).reindex e e = A.reindex e e - B.reindex e e := by
  ext i j
  rfl

private lemma isUnit_reindex_equiv_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {R : Type*} [CommRing R]
    (e : m ≃ n) (A : Matrix m m R) :
    IsUnit (A.reindex e e) ↔ IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, Matrix.det_reindex_self]

private lemma inv_mul_cancel_unit_mat {𝔽 : Type*} [Field 𝔽] {d : ℕ}
    {M : Matrix (Fin d) (Fin d) 𝔽} (hM : IsUnit M) :
    M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM)

private lemma mul_inv_cancel_unit_mat {𝔽 : Type*} [Field 𝔽] {d : ℕ}
    {M : Matrix (Fin d) (Fin d) 𝔽} (hM : IsUnit M) :
    M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)

private lemma blockFlatten_fromBlocks {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    {d : ℕ} {R : Type*} [Ring R]
    (P11 : Matrix ι₁ ι₁ (Matrix (Fin d) (Fin d) R))
    (P12 : Matrix ι₁ ι₂ (Matrix (Fin d) (Fin d) R))
    (P21 : Matrix ι₂ ι₁ (Matrix (Fin d) (Fin d) R))
    (P22 : Matrix ι₂ ι₂ (Matrix (Fin d) (Fin d) R))
    (z : R) :
    (blockFlatten (Matrix.fromBlocks P11 P12 P21 P22) -
        z • (1 : Matrix ((ι₁ ⊕ ι₂) × Fin d) ((ι₁ ⊕ ι₂) × Fin d) R)).reindex
        (Equiv.sumProdDistrib ι₁ ι₂ (Fin d)) (Equiv.sumProdDistrib ι₁ ι₂ (Fin d)) =
      Matrix.fromBlocks
        (blockFlatten P11 - z • (1 : Matrix (ι₁ × Fin d) (ι₁ × Fin d) R))
        (blockFlattenRect P12)
        (blockFlattenRect P21)
        (blockFlatten P22 - z • (1 : Matrix (ι₂ × Fin d) (ι₂ × Fin d) R)) := by
  ext x y
  rcases x with ⟨i, α⟩ | ⟨i, α⟩ <;> rcases y with ⟨j, β⟩ | ⟨j, β⟩
  · by_cases hij : i = j
    · subst hij
      by_cases hαβ : α = β
      · subst hαβ; simp
      · have hne1 : ((Sum.inl i : ι₁ ⊕ ι₂), α) ≠ (Sum.inl i, β) :=
          fun h ↦ hαβ (congrArg Prod.snd h)
        have hne2 : (i, α) ≠ (i, β) := fun h ↦ hαβ (congrArg Prod.snd h)
        simp [hne1, hne2]
    · have hne1 : ((Sum.inl i : ι₁ ⊕ ι₂), α) ≠ (Sum.inl j, β) :=
        fun h ↦ hij (Sum.inl.inj (congrArg Prod.fst h))
      have hne2 : (i, α) ≠ (j, β) := fun h ↦ hij (congrArg Prod.fst h)
      simp [hne1, hne2]
  · have hne : ((Sum.inl i : ι₁ ⊕ ι₂), α) ≠ (Sum.inr j, β) :=
      fun h ↦ Sum.inl_ne_inr (congrArg Prod.fst h)
    simp [hne]
  · have hne : ((Sum.inr i : ι₁ ⊕ ι₂), α) ≠ (Sum.inl j, β) :=
      fun h ↦ Sum.inr_ne_inl (congrArg Prod.fst h)
    simp [hne]
  · by_cases hij : i = j
    · subst hij
      by_cases hαβ : α = β
      · subst hαβ; simp
      · have hne1 : ((Sum.inr i : ι₁ ⊕ ι₂), α) ≠ (Sum.inr i, β) :=
          fun h ↦ hαβ (congrArg Prod.snd h)
        have hne2 : (i, α) ≠ (i, β) := fun h ↦ hαβ (congrArg Prod.snd h)
        simp [hne1, hne2]
    · have hne1 : ((Sum.inr i : ι₁ ⊕ ι₂), α) ≠ (Sum.inr j, β) :=
        fun h ↦ hij (Sum.inr.inj (congrArg Prod.fst h))
      have hne2 : (i, α) ≠ (j, β) := fun h ↦ hij (congrArg Prod.fst h)
      simp [hne1, hne2]

private lemma right_schur_coupling_eq {𝔽 : Type*} [Field 𝔽] (M N d : ℕ)
    (B_zero C_one : Matrix (Fin d) (Fin d) 𝔽)
    (H_R_inv : Matrix (Fin N × Fin d) (Fin N × Fin d) 𝔽)
    (F_one : Matrix (Fin d) (Fin d) 𝔽)
    (hR00 : ∀ (hN : 0 < N) (α β : Fin d),
      H_R_inv (⟨0, hN⟩, α) (⟨0, hN⟩, β) = F_one α β)
    (hR_empty : ¬ 0 < N → F_one = 0) :
    let B_UR : Matrix (Fin M ⊕ Unit) (Fin N) (Matrix (Fin d) (Fin d) 𝔽) :=
      Matrix.of fun u j ↦
        match u with
        | Sum.inl _ => 0
        | Sum.inr () => if j.val = 0 then B_zero else 0
    let C_RU : Matrix (Fin N) (Fin M ⊕ Unit) (Matrix (Fin d) (Fin d) 𝔽) :=
      Matrix.of fun i u ↦
        match u with
        | Sum.inl _ => 0
        | Sum.inr () => if i.val = 0 then C_one else 0
    blockFlattenRect B_UR * H_R_inv * blockFlattenRect C_RU =
      blockFlattenRect
        (Matrix.fromBlocks (0 : Matrix (Fin M) (Fin M) (Matrix (Fin d) (Fin d) 𝔽)) 0 0
          (Matrix.of fun (_ _ : Unit) ↦ B_zero * F_one * C_one)) := by
  intro B_UR C_RU
  ext ⟨u, α⟩ ⟨v, β⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  cases u with
  | inl i =>
    cases v with
    | inl j => simp [B_UR]
    | inr v0 => cases v0; simp [B_UR]
  | inr u0 =>
    cases u0
    cases v with
    | inl j => simp [C_RU]
    | inr v0 =>
      cases v0
      by_cases hN : 0 < N
      · let j0 : Fin N := ⟨0, hN⟩
        have hsum1 : ∀ x : Fin N, x ∈ Finset.univ → x ≠ j0 →
            ∑ γ : Fin d,
              (∑ y : Fin N, ∑ δ : Fin d,
                blockFlattenRect B_UR (Sum.inr (), α) (y, δ) * H_R_inv (y, δ) (x, γ)) *
              blockFlattenRect C_RU (x, γ) (Sum.inr (), β) = 0 := by
          intro x _ hx
          have hx0 : x.val ≠ 0 := fun h ↦ hx (Fin.ext h)
          simp [C_RU, hx0]
        rw [Finset.sum_eq_single j0 hsum1 (fun h ↦ False.elim (h (Finset.mem_univ j0)))]
        have hj0_val : j0.val = 0 := rfl
        simp only [blockFlattenRect_apply, B_UR, C_RU, Matrix.of_apply, hj0_val, ↓reduceIte,
          Matrix.fromBlocks_apply₂₂]
        have hinner : ∀ γ : Fin d,
            (∑ y : Fin N, ∑ δ : Fin d,
              (if y.val = 0 then B_zero else 0) α δ * H_R_inv (y, δ) (⟨0, hN⟩, γ)) =
            ∑ δ : Fin d, B_zero α δ * F_one δ γ := by
          intro γ
          rw [Finset.sum_eq_single (⟨0, hN⟩ : Fin N)]
          · simp only [↓reduceIte]
            exact Finset.sum_congr rfl fun δ _ ↦ by rw [hR00 hN δ γ]
          · intro y _ hy
            have hy0 : y.val ≠ 0 := fun h ↦ hy (Fin.ext h)
            simp [hy0]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ _))
        dsimp only [j0]
        simp_rw [hinner, Matrix.mul_apply]
      · have hempty : IsEmpty (Fin N) := ⟨fun x ↦ hN x.pos⟩
        rw [hR_empty hN]
        simp [Finset.univ_eq_empty]

private lemma left_schur_coupling_eq {𝔽 : Type*} [Field 𝔽] (M d : ℕ)
    (B_minus1 C_zero : Matrix (Fin d) (Fin d) 𝔽)
    (H_L_inv : Matrix (Fin M × Fin d) (Fin M × Fin d) 𝔽)
    (F_minus1 : Matrix (Fin d) (Fin d) 𝔽)
    (hLlast : ∀ (hM : 0 < M) (α β : Fin d),
      H_L_inv (⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩, α)
        (⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩, β) = F_minus1 α β)
    (hL_empty : ¬ 0 < M → F_minus1 = 0) :
    let B_LC : Matrix (Fin M) Unit (Matrix (Fin d) (Fin d) 𝔽) :=
      Matrix.of fun i _ ↦ if i.val + 1 = M then B_minus1 else 0
    let C_CL : Matrix Unit (Fin M) (Matrix (Fin d) (Fin d) 𝔽) :=
      Matrix.of fun _ j ↦ if j.val + 1 = M then C_zero else 0
    blockFlattenRect C_CL * H_L_inv * blockFlattenRect B_LC =
      blockFlattenRect
        (Matrix.of fun (_ _ : Unit) ↦ C_zero * F_minus1 * B_minus1) := by
  intro B_LC C_CL
  ext ⟨u, α⟩ ⟨v, β⟩
  cases u; cases v
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hM : 0 < M
  · let last : Fin M := ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩
    have hsum1 : ∀ x : Fin M, x ∈ Finset.univ → x ≠ last →
        ∑ γ : Fin d,
          (∑ y : Fin M, ∑ δ : Fin d,
            blockFlattenRect C_CL ((), α) (y, δ) * H_L_inv (y, δ) (x, γ)) *
          blockFlattenRect B_LC (x, γ) ((), β) = 0 := by
      intro x _ hx
      have hxlast : x.val + 1 ≠ M := fun h ↦ hx (Fin.ext (by dsimp [last]; omega))
      simp [B_LC, hxlast]
    rw [Finset.sum_eq_single last hsum1 (fun h ↦ False.elim (h (Finset.mem_univ last)))]
    have hlast_eq : last.val + 1 = M := by dsimp [last]; omega
    simp only [blockFlattenRect_apply, Matrix.of_apply, C_CL, B_LC, hlast_eq, ↓reduceIte]
    have hinner : ∀ γ : Fin d,
        (∑ y : Fin M, ∑ δ : Fin d,
          (if y.val + 1 = M then C_zero else 0) α δ * H_L_inv (y, δ) (last, γ)) =
        ∑ δ : Fin d, C_zero α δ * F_minus1 δ γ := by
      intro γ
      rw [Finset.sum_eq_single last]
      · simp only [hlast_eq, ↓reduceIte]
        exact Finset.sum_congr rfl fun δ _ ↦ by rw [hLlast hM δ γ]
      · intro y _ hy
        have hylast : y.val + 1 ≠ M := fun h ↦ hy (Fin.ext (by dsimp [last]; omega))
        simp [hylast]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    simp_rw [hinner, Matrix.mul_apply]
  · have hempty : IsEmpty (Fin M) := ⟨fun x ↦ hM x.pos⟩
    rw [hL_empty hM]
    simp [Finset.univ_eq_empty]

/-- Central Green's function formula for the finite `[-M, N]` block-tridiagonal truncation:
when the left downward denominators, right upward denominators, and central Schur complement
`F₀(z)⁻¹ = A₀ - z I - C₀ F₋₁(z) B₋₁ - B₀ F₁(z) C₁` are invertible, the full resolvent exists,
its `(0, 0)` `d × d` block equals `F₀(z)`, and the Green's function determinant `G(z)` equals
`det F₀(z)`. -/
theorem biTruncated_greensFunction_formula {𝔽 : Type*} [Field 𝔽] (M N d : ℕ)
    (A_L : Fin M → Matrix (Fin d) (Fin d) 𝔽)
    (B_L C_L : Fin (M - 1) → Matrix (Fin d) (Fin d) 𝔽)
    (B_minus1 C_zero A_zero B_zero C_one : Matrix (Fin d) (Fin d) 𝔽)
    (A_R : Fin N → Matrix (Fin d) (Fin d) 𝔽)
    (B_R C_R : Fin (N - 1) → Matrix (Fin d) (Fin d) 𝔽)
    (z : 𝔽)
    (hden_L : ∀ j : Fin M, IsUnit (mcfDownwardDenom A_L B_L C_L z j))
    (hden_R : ∀ k : Fin N, IsUnit (mcfUpwardDenom A_R B_R C_R z k))
    (hden_0 :
      let F_minus1 : Matrix (Fin d) (Fin d) 𝔽 :=
        if hM : 0 < M then mcfDownward A_L B_L C_L z ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩ else 0
      let F_one : Matrix (Fin d) (Fin d) 𝔽 :=
        if hN : 0 < N then mcfUpward A_R B_R C_R z ⟨0, hN⟩ else 0
      IsUnit (A_zero - z • 1 - C_zero * F_minus1 * B_minus1 - B_zero * F_one * C_one)) :
    let F_minus1 : Matrix (Fin d) (Fin d) 𝔽 :=
      if hM : 0 < M then mcfDownward A_L B_L C_L z ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩ else 0
    let F_one : Matrix (Fin d) (Fin d) 𝔽 :=
      if hN : 0 < N then mcfUpward A_R B_R C_R z ⟨0, hN⟩ else 0
    let F_zero : Matrix (Fin d) (Fin d) 𝔽 :=
      (A_zero - z • 1 - C_zero * F_minus1 * B_minus1 - B_zero * F_one * C_one)⁻¹
    let H_z : Matrix (((Fin M ⊕ Unit) ⊕ Fin N) × Fin d) (((Fin M ⊕ Unit) ⊕ Fin N) × Fin d) 𝔽 :=
      blockFlatten
        (biTruncatedBlockTridiag M N d A_L B_L C_L B_minus1 C_zero A_zero B_zero C_one
          A_R B_R C_R) - z • 1
    let G_block : Matrix (Fin d) (Fin d) 𝔽 :=
      Matrix.of fun α β ↦ (H_z⁻¹) (Sum.inl (Sum.inr ()), α) (Sum.inl (Sum.inr ()), β)
    IsUnit H_z ∧ G_block = F_zero ∧ G_block.det = F_zero.det := by
  intro F_minus1 F_one F_zero H_z G_block
  let H_L_z : Matrix (Fin M × Fin d) (Fin M × Fin d) 𝔽 :=
    blockFlatten (blockTridiag M d A_L B_L C_L) - z • 1
  let H_R_z : Matrix (Fin N × Fin d) (Fin N × Fin d) 𝔽 :=
    blockFlatten (blockTridiag N d A_R B_R C_R) - z • 1
  have hL_unit : IsUnit H_L_z := by
    by_cases hM : 0 < M
    · exact (blockGreensFunction_last_last_eq_mcfDownward M d hM A_L B_L C_L z hden_L).1
    · have hempty : IsEmpty (Fin M × Fin d) := ⟨fun p ↦ hM p.1.pos⟩
      have h1 : H_L_z = 1 := Subsingleton.elim _ _
      rw [h1]
      exact isUnit_one
  have hR_unit : IsUnit H_R_z := by
    by_cases hN : 0 < N
    · exact (blockGreensFunction_zero_zero_eq_mcfUpward N d hN A_R B_R C_R z hden_R).1
    · have hempty : IsEmpty (Fin N × Fin d) := ⟨fun p ↦ hN p.1.pos⟩
      have h1 : H_R_z = 1 := Subsingleton.elim _ _
      rw [h1]
      exact isUnit_one
  have hL_last : ∀ (hM : 0 < M) (α β : Fin d),
      (H_L_z⁻¹) (⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩, α)
        (⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩, β) = F_minus1 α β := by
    intro hM α β
    dsimp only [F_minus1]
    rw [dite_eq_left hM]
    exact (blockGreensFunction_last_last_eq_mcfDownward M d hM A_L B_L C_L z hden_L).2 α β
  have hL_empty : ¬ 0 < M → F_minus1 = 0 := by
    intro hM
    dsimp only [F_minus1]
    rw [dite_eq_right hM]
  have hR_zero : ∀ (hN : 0 < N) (α β : Fin d),
      (H_R_z⁻¹) (⟨0, hN⟩, α) (⟨0, hN⟩, β) = F_one α β := by
    intro hN α β
    dsimp only [F_one]
    rw [dite_eq_left hN]
    exact (blockGreensFunction_zero_zero_eq_mcfUpward N d hN A_R B_R C_R z hden_R).2 α β
  have hR_empty : ¬ 0 < N → F_one = 0 := by
    intro hN
    dsimp only [F_one]
    rw [dite_eq_right hN]
  let B_LC : Matrix (Fin M) Unit (Matrix (Fin d) (Fin d) 𝔽) :=
    Matrix.of fun i _ ↦ if i.val + 1 = M then B_minus1 else 0
  let C_CL : Matrix Unit (Fin M) (Matrix (Fin d) (Fin d) 𝔽) :=
    Matrix.of fun _ j ↦ if j.val + 1 = M then C_zero else 0
  let H_0 : Matrix Unit Unit (Matrix (Fin d) (Fin d) 𝔽) :=
    Matrix.of fun _ _ ↦ A_zero
  let H_LU := Matrix.fromBlocks (blockTridiag M d A_L B_L C_L) B_LC C_CL H_0
  let B_UR : Matrix (Fin M ⊕ Unit) (Fin N) (Matrix (Fin d) (Fin d) 𝔽) :=
    Matrix.of fun u j ↦
      match u with
      | Sum.inl _ => 0
      | Sum.inr () => if j.val = 0 then B_zero else 0
  let C_RU : Matrix (Fin N) (Fin M ⊕ Unit) (Matrix (Fin d) (Fin d) 𝔽) :=
    Matrix.of fun i u ↦
      match u with
      | Sum.inl _ => 0
      | Sum.inr () => if i.val = 0 then C_one else 0
  let e : (((Fin M ⊕ Unit) ⊕ Fin N) × Fin d) ≃
      ((Fin M ⊕ Unit) × Fin d) ⊕ (Fin N × Fin d) :=
    Equiv.sumProdDistrib (Fin M ⊕ Unit) (Fin N) (Fin d)
  let e1 : ((Fin M ⊕ Unit) × Fin d) ≃ (Fin M × Fin d) ⊕ (Unit × Fin d) :=
    Equiv.sumProdDistrib (Fin M) Unit (Fin d)
  have hHz_re :
      H_z.reindex e e =
        Matrix.fromBlocks (blockFlatten H_LU - z • 1) (blockFlattenRect B_UR)
          (blockFlattenRect C_RU) H_R_z :=
    blockFlatten_fromBlocks H_LU B_UR C_RU (blockTridiag N d A_R B_R C_R) z
  let S_LU : Matrix ((Fin M ⊕ Unit) × Fin d) ((Fin M ⊕ Unit) × Fin d) 𝔽 :=
    (blockFlatten H_LU - z • 1) -
      blockFlattenRect B_UR * H_R_z⁻¹ * blockFlattenRect C_RU
  let D_0 : Matrix (Fin d) (Fin d) 𝔽 :=
    A_zero - z • 1 - C_zero * F_minus1 * B_minus1 - B_zero * F_one * C_one
  let S_0 : Matrix (Unit × Fin d) (Unit × Fin d) 𝔽 :=
    blockFlattenRect (Matrix.of fun (_ _ : Unit) ↦ D_0)
  have hSLU_re :
      S_LU.reindex e1 e1 =
        Matrix.fromBlocks H_L_z (blockFlattenRect B_LC) (blockFlattenRect C_CL)
          (blockFlattenRect
            (Matrix.of fun (_ _ : Unit) ↦ A_zero - z • 1 - B_zero * F_one * C_one)) := by
    dsimp only [S_LU]
    rw [reindex_sub_eq, blockFlatten_fromBlocks (blockTridiag M d A_L B_L C_L) B_LC C_CL H_0 z]
    rw [right_schur_coupling_eq M N d B_zero C_one H_R_z⁻¹ F_one hR_zero hR_empty]
    ext x y
    rcases x with ⟨i, α⟩ | ⟨⟨⟩, α⟩ <;> rcases y with ⟨j, β⟩ | ⟨⟨⟩, β⟩
    · simp [e1, H_L_z]
    · simp [e1]
    · simp [e1]
    · by_cases hαβ : α = β
      · subst hαβ
        simp [e1, H_0]
      · have hne : (((), α) : Unit × Fin d) ≠ ((), β) := fun h ↦ hαβ (congrArg Prod.snd h)
        simp [e1, H_0, hne, hαβ]
  have hS0_eq :
      blockFlattenRect (Matrix.of fun (_ _ : Unit) ↦ A_zero - z • 1 - B_zero * F_one * C_one) -
        blockFlattenRect C_CL * H_L_z⁻¹ * blockFlattenRect B_LC = S_0 := by
    rw [left_schur_coupling_eq M d B_minus1 C_zero H_L_z⁻¹ F_minus1 hL_last hL_empty]
    ext ⟨⟨⟩, α⟩ ⟨⟨⟩, β⟩
    simp only [Matrix.sub_apply, blockFlattenRect_apply, Matrix.of_apply, S_0, D_0]
    ring
  let eu : Unit × Fin d ≃ Fin d :=
    { toFun := Prod.snd
      invFun := fun α ↦ ((), α)
      left_inv := fun ⟨⟨⟩, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hS0_re : S_0.reindex eu eu = D_0 := by
    ext α β
    rfl
  have hS0_unit : IsUnit S_0 := by
    rw [← isUnit_reindex_equiv_iff eu, hS0_re]
    exact hden_0
  have hS0_inv : S_0⁻¹ = blockFlattenRect (Matrix.of fun (_ _ : Unit) ↦ F_zero) := by
    apply Matrix.inv_eq_right_inv
    ext ⟨⟨⟩, α⟩ ⟨⟨⟩, β⟩
    have hD0_inv : D_0 * F_zero = 1 := mul_inv_cancel_unit_mat hden_0
    have hmul :
        (S_0 * blockFlattenRect (Matrix.of fun (_ _ : Unit) ↦ F_zero)) ((), α) ((), β) =
          (D_0 * F_zero) α β := by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Finset.univ_unique,
        Finset.sum_singleton, blockFlattenRect_apply, Matrix.of_apply, S_0]
    rw [hmul, hD0_inv]
    by_cases hαβ : α = β
    · subst hαβ; simp
    · have hne : (((), α) : Unit × Fin d) ≠ ((), β) := fun h ↦ hαβ (congrArg Prod.snd h)
      simp [hne, hαβ]
  have hHL_inv : Invertible H_L_z := hL_unit.invertible
  have hHR_inv : Invertible H_R_z := hR_unit.invertible
  have hS0_inv_inst : Invertible S_0 := hS0_unit.invertible
  have hschur0 :
      Invertible
        (blockFlattenRect (Matrix.of fun (_ _ : Unit) ↦ A_zero - z • 1 - B_zero * F_one * C_one) -
          blockFlattenRect C_CL * ⅟H_L_z * blockFlattenRect B_LC) := by
    rw [Matrix.invOf_eq_nonsing_inv, hS0_eq]
    exact hS0_inv_inst
  have hSLU_blocks_inv :
      Invertible
        (Matrix.fromBlocks H_L_z (blockFlattenRect B_LC) (blockFlattenRect C_CL)
          (blockFlattenRect
            (Matrix.of fun (_ _ : Unit) ↦ A_zero - z • 1 - B_zero * F_one * C_one))) :=
    Matrix.fromBlocks₁₁Invertible _ _ _ _
  have hSLU_re_inv : Invertible (S_LU.reindex e1 e1) := by
    rw [hSLU_re]
    exact hSLU_blocks_inv
  have hSLU_unit : IsUnit S_LU := by
    rw [← isUnit_reindex_equiv_iff e1]
    exact isUnit_of_invertible _
  have hSLU_inv : Invertible S_LU := hSLU_unit.invertible
  have hschurLU :
      Invertible
        ((blockFlatten H_LU - z • 1) -
          blockFlattenRect B_UR * ⅟H_R_z * blockFlattenRect C_RU) := by
    rw [Matrix.invOf_eq_nonsing_inv]
    exact hSLU_inv
  have hHz_blocks_inv :
      Invertible
        (Matrix.fromBlocks (blockFlatten H_LU - z • 1)
          (blockFlattenRect B_UR) (blockFlattenRect C_RU) H_R_z) :=
    Matrix.fromBlocks₂₂Invertible _ _ _ _
  have hHz_re_inv : Invertible (H_z.reindex e e) := by
    rw [hHz_re]
    exact hHz_blocks_inv
  have hHz_unit : IsUnit H_z := by
    rw [← isUnit_reindex_equiv_iff e]
    exact isUnit_of_invertible _
  have hG_eq : G_block = F_zero := by
    ext α β
    dsimp only [G_block, Matrix.of_apply]
    have h1 :
        (H_z⁻¹) (Sum.inl (Sum.inr ()), α) (Sum.inl (Sum.inr ()), β) =
          ((H_z.reindex e e)⁻¹) (Sum.inl (Sum.inr (), α)) (Sum.inl (Sum.inr (), β)) := by
      rw [Matrix.inv_reindex]
      simp [e]
    have h2 :
        ((H_z.reindex e e)⁻¹) (Sum.inl (Sum.inr (), α)) (Sum.inl (Sum.inr (), β)) =
          (S_LU⁻¹) (Sum.inr (), α) (Sum.inr (), β) := by
      have hblock_inv :=
        Matrix.invOf_fromBlocks₂₂_eq (blockFlatten H_LU - z • 1)
          (blockFlattenRect B_UR) (blockFlattenRect C_RU) H_R_z
      simp only [Matrix.invOf_eq_nonsing_inv, S_LU] at hblock_inv
      have hentry := congrFun (congrFun hblock_inv (Sum.inl (Sum.inr (), α)))
        (Sum.inl (Sum.inr (), β))
      simpa only [hHz_re, Matrix.fromBlocks_apply₁₁] using hentry
    have h3 :
        (S_LU⁻¹) (Sum.inr (), α) (Sum.inr (), β) =
          ((S_LU.reindex e1 e1)⁻¹) (Sum.inr ((), α)) (Sum.inr ((), β)) := by
      rw [Matrix.inv_reindex]
      simp [e1]
    have h4 :
        ((S_LU.reindex e1 e1)⁻¹) (Sum.inr ((), α)) (Sum.inr ((), β)) =
          (S_0⁻¹) ((), α) ((), β) := by
      have hblock_inv :=
        Matrix.invOf_fromBlocks₁₁_eq H_L_z (blockFlattenRect B_LC) (blockFlattenRect C_CL)
          (blockFlattenRect
            (Matrix.of fun (_ _ : Unit) ↦ A_zero - z • 1 - B_zero * F_one * C_one))
      simp only [Matrix.invOf_eq_nonsing_inv, hS0_eq] at hblock_inv
      have hentry := congrFun (congrFun hblock_inv (Sum.inr ((), α))) (Sum.inr ((), β))
      simpa only [hSLU_re, Matrix.fromBlocks_apply₂₂] using hentry
    rw [h1, h2, h3, h4, hS0_inv]
    rfl
  exact ⟨hHz_unit, hG_eq, congrArg Matrix.det hG_eq⟩

/-! ### Doubly-Infinite `ℤ`-Indexed Resolvent and Lemma 1 -/

/-- Any `ℤ`-indexed vector solving the doubly-infinite block-tridiagonal resolvent equation with
source `v` at site `0` and outward continued-fraction recurrences satisfies `ψ 0 = F₀(z) v`. -/
theorem doublyInfinite_resolvent_zero_eq {𝔽 : Type*} [Field 𝔽] {d : ℕ}
    (A B C : ℤ → Matrix (Fin d) (Fin d) 𝔽)
    (F : ℤ → Matrix (Fin d) (Fin d) 𝔽)
    (z : 𝔽) (v : Fin d → 𝔽)
    (hden_zero : IsUnit (A 0 - z • 1 - C 0 * F (-1) * B (-1) - B 0 * F 1 * C 1))
    (ψ : ℤ → (Fin d → 𝔽))
    (hres : ∀ k : ℤ,
      C k *ᵥ ψ (k - 1) + (A k - z • 1) *ᵥ ψ k + B k *ᵥ ψ (k + 1) = if k = 0 then v else 0)
    (hψ_neg : ∀ j : ℤ, 1 ≤ j → ψ (-j) = -(F (-j) * B (-j)) *ᵥ ψ (-j + 1))
    (hψ_pos : ∀ k : ℤ, 1 ≤ k → ψ k = -(F k * C k) *ᵥ ψ (k - 1)) :
    let F_zero : Matrix (Fin d) (Fin d) 𝔽 :=
      (A 0 - z • 1 - C 0 * F (-1) * B (-1) - B 0 * F 1 * C 1)⁻¹
    ψ 0 = F_zero *ᵥ v := by
  intro F_zero
  have h0 := hres 0
  simp only [↓reduceIte, zero_sub, zero_add] at h0
  have hneg1 : ψ (-1) = -(F (-1) * B (-1)) *ᵥ ψ 0 := by simpa using hψ_neg 1 le_rfl
  have hpos1 : ψ 1 = -(F 1 * C 1) *ᵥ ψ 0 := by simpa using hψ_pos 1 le_rfl
  rw [hneg1, hpos1] at h0
  have hlin : (A 0 - z • 1 - C 0 * F (-1) * B (-1) - B 0 * F 1 * C 1) *ᵥ ψ 0 = v := by
    have hmat :
        C 0 *ᵥ (-(F (-1) * B (-1)) *ᵥ ψ 0) + (A 0 - z • 1) *ᵥ ψ 0 +
          B 0 *ᵥ (-(F 1 * C 1) *ᵥ ψ 0) =
        (A 0 - z • 1 - C 0 * F (-1) * B (-1) - B 0 * F 1 * C 1) *ᵥ ψ 0 := by
      simp only [Matrix.mulVec_mulVec, ← Matrix.add_mulVec]
      congr 1
      simp only [mul_neg, Matrix.mul_assoc]
      abel
    exact hmat.symm.trans h0
  have hinv : F_zero * (A 0 - z • 1 - C 0 * F (-1) * B (-1) - B 0 * F 1 * C 1) = 1 :=
    inv_mul_cancel_unit_mat hden_zero
  calc
    ψ 0 = (1 : Matrix (Fin d) (Fin d) 𝔽) *ᵥ ψ 0 := (Matrix.one_mulVec _).symm
    _ = (F_zero * (A 0 - z • 1 - C 0 * F (-1) * B (-1) - B 0 * F 1 * C 1)) *ᵥ ψ 0 := by
          rw [hinv]
    _ = F_zero *ᵥ ((A 0 - z • 1 - C 0 * F (-1) * B (-1) - B 0 * F 1 * C 1) *ᵥ ψ 0) :=
          (Matrix.mulVec_mulVec _ _ _).symm
    _ = F_zero *ᵥ v := by rw [hlin]

private def doublyInfiniteRightWalk {𝔽 : Type*} [Field 𝔽] {d : ℕ}
    (C F : ℤ → Matrix (Fin d) (Fin d) 𝔽) (ψ0 : Fin d → 𝔽) : ℕ → (Fin d → 𝔽)
  | 0 => ψ0
  | n + 1 => -(F ((n : ℤ) + 1) * C ((n : ℤ) + 1)) *ᵥ doublyInfiniteRightWalk C F ψ0 n

private def doublyInfiniteLeftWalk {𝔽 : Type*} [Field 𝔽] {d : ℕ}
    (B F : ℤ → Matrix (Fin d) (Fin d) 𝔽) (ψ0 : Fin d → 𝔽) : ℕ → (Fin d → 𝔽)
  | 0 => ψ0
  | n + 1 => -(F (-((n : ℤ) + 1)) * B (-((n : ℤ) + 1))) *ᵥ doublyInfiniteLeftWalk B F ψ0 n

/-- Constructive existence of a `ℤ`-indexed resolvent state satisfying the doubly-infinite
resolvent equation and outward matrix continued-fraction recurrences for any source vector `v`. -/
theorem doublyInfinite_resolvent_exists {𝔽 : Type*} [Field 𝔽] {d : ℕ}
    (A B C : ℤ → Matrix (Fin d) (Fin d) 𝔽)
    (F : ℤ → Matrix (Fin d) (Fin d) 𝔽)
    (z : 𝔽) (v : Fin d → 𝔽)
    (hden_neg : ∀ j : ℤ, 1 ≤ j →
      IsUnit (A (-j) - z • 1 - C (-j) * F (-j - 1) * B (-j - 1)))
    (hF_neg : ∀ j : ℤ, 1 ≤ j →
      F (-j) = (A (-j) - z • 1 - C (-j) * F (-j - 1) * B (-j - 1))⁻¹)
    (hden_pos : ∀ k : ℤ, 1 ≤ k →
      IsUnit (A k - z • 1 - B k * F (k + 1) * C (k + 1)))
    (hF_pos : ∀ k : ℤ, 1 ≤ k →
      F k = (A k - z • 1 - B k * F (k + 1) * C (k + 1))⁻¹)
    (hden_zero : IsUnit (A 0 - z • 1 - C 0 * F (-1) * B (-1) - B 0 * F 1 * C 1)) :
    ∃ ψ : ℤ → (Fin d → 𝔽),
      (∀ k : ℤ,
        C k *ᵥ ψ (k - 1) + (A k - z • 1) *ᵥ ψ k + B k *ᵥ ψ (k + 1) = if k = 0 then v else 0) ∧
      (∀ j : ℤ, 1 ≤ j → ψ (-j) = -(F (-j) * B (-j)) *ᵥ ψ (-j + 1)) ∧
      (∀ k : ℤ, 1 ≤ k → ψ k = -(F k * C k) *ᵥ ψ (k - 1)) := by
  let F_zero : Matrix (Fin d) (Fin d) 𝔽 :=
    (A 0 - z • 1 - C 0 * F (-1) * B (-1) - B 0 * F 1 * C 1)⁻¹
  let ψ0 : Fin d → 𝔽 := F_zero *ᵥ v
  let ψ : ℤ → (Fin d → 𝔽) := fun k ↦
    match k with
    | Int.ofNat n => doublyInfiniteRightWalk C F ψ0 n
    | Int.negSucc n => doublyInfiniteLeftWalk B F ψ0 (n + 1)
  have hψ_nat : ∀ n : ℕ, ψ (n : ℤ) = doublyInfiniteRightWalk C F ψ0 n := fun _ ↦ rfl
  have hψ_neg_nat : ∀ n : ℕ, ψ (-(n : ℤ)) = doublyInfiniteLeftWalk B F ψ0 n := by
    intro n; cases n <;> rfl
  have hψ_pos : ∀ k : ℤ, 1 ≤ k → ψ k = -(F k * C k) *ᵥ ψ (k - 1) := by
    intro k hk
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k)
    cases n with
    | zero => omega
    | succ m =>
      have hk_eq : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by omega
      have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
      rw [hψ_nat (m + 1), hsub, hψ_nat m, hk_eq]; rfl
  have hψ_neg : ∀ j : ℤ, 1 ≤ j → ψ (-j) = -(F (-j) * B (-j)) *ᵥ ψ (-j + 1) := by
    intro j hj
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ j)
    cases n with
    | zero => omega
    | succ m =>
      have hj_eq : -((m + 1 : ℕ) : ℤ) = -((m : ℤ) + 1) := by omega
      have hadd : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by omega
      rw [hψ_neg_nat (m + 1), hadd, hψ_neg_nat m, hj_eq]; rfl
  refine ⟨ψ, ?_, hψ_neg, hψ_pos⟩
  intro k
  rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
  · have hne0 : k ≠ 0 := ne_of_lt hk_neg
    simp only [hne0, ↓reduceIte]
    have h1 : 1 ≤ -k := by omega
    have h2 : 1 ≤ 1 - k := by omega
    have hk_eq : -(-k) = k := neg_neg k
    have hstep1 : ψ k = -(F k * B k) *ᵥ ψ (k + 1) := by
      have h := hψ_neg (-k) h1
      rwa [hk_eq] at h
    have hstep2 : ψ (k - 1) = -(F (k - 1) * B (k - 1)) *ᵥ ψ k := by
      have h := hψ_neg (1 - k) h2
      have h1' : -(1 - k) = k - 1 := by omega
      have h2' : k - 1 + 1 = k := by omega
      rw [h1', h2'] at h
      exact h
    have hden_k : IsUnit (A k - z • 1 - C k * F (k - 1) * B (k - 1)) := by
      have h := hden_neg (-k) h1
      have hsub : -(-k) - 1 = k - 1 := by omega
      rw [hsub] at h
      rwa [hk_eq] at h
    have hFk : F k = (A k - z • 1 - C k * F (k - 1) * B (k - 1))⁻¹ := by
      have h := hF_neg (-k) h1
      have hsub : -(-k) - 1 = k - 1 := by omega
      rw [hsub] at h
      rwa [hk_eq] at h
    have hmul1 : (A k - z • 1 - C k * F (k - 1) * B (k - 1)) * F k = 1 := by
      rw [hFk]; exact mul_inv_cancel_unit_mat hden_k
    rw [hstep2, hstep1]
    have hmat :
        C k *ᵥ (-(F (k - 1) * B (k - 1)) *ᵥ (-(F k * B k) *ᵥ ψ (k + 1))) +
          (A k - z • 1) *ᵥ (-(F k * B k) *ᵥ ψ (k + 1)) +
          B k *ᵥ ψ (k + 1) =
        (-((A k - z • 1 - C k * F (k - 1) * B (k - 1)) * F k * B k) + B k) *ᵥ ψ (k + 1) := by
      simp only [Matrix.mulVec_mulVec, ← Matrix.add_mulVec]
      congr 1
      simp only [sub_mul, mul_neg, neg_mul, neg_neg, Matrix.mul_assoc]
      abel
    rw [hmat, hmul1]
    simp
  · simp only [↓reduceIte, zero_sub, zero_add]
    have hneg1 : ψ (-1) = -(F (-1) * B (-1)) *ᵥ ψ 0 := by simpa using hψ_neg 1 le_rfl
    have hpos1 : ψ 1 = -(F 1 * C 1) *ᵥ ψ 0 := by simpa using hψ_pos 1 le_rfl
    rw [hneg1, hpos1]
    have hmul0 : (A 0 - z • 1 - C 0 * F (-1) * B (-1) - B 0 * F 1 * C 1) * F_zero = 1 :=
      mul_inv_cancel_unit_mat hden_zero
    have hmat :
        C 0 *ᵥ (-(F (-1) * B (-1)) *ᵥ ψ 0) + (A 0 - z • 1) *ᵥ ψ 0 +
          B 0 *ᵥ (-(F 1 * C 1) *ᵥ ψ 0) =
        (A 0 - z • 1 - C 0 * F (-1) * B (-1) - B 0 * F 1 * C 1) *ᵥ ψ 0 := by
      simp only [Matrix.mulVec_mulVec, ← Matrix.add_mulVec]
      congr 1
      simp only [mul_neg, Matrix.mul_assoc]
      abel
    have hψ0_eq : ψ 0 = F_zero *ᵥ v := rfl
    rw [hmat, hψ0_eq, Matrix.mulVec_mulVec, hmul0, Matrix.one_mulVec]
  · have hne0 : k ≠ 0 := ne_of_gt hk_pos
    simp only [hne0, ↓reduceIte]
    have h1 : 1 ≤ k := by omega
    have hstep1 : ψ k = -(F k * C k) *ᵥ ψ (k - 1) := hψ_pos k h1
    have hstep2 : ψ (k + 1) = -(F (k + 1) * C (k + 1)) *ᵥ ψ k := by
      simpa using hψ_pos (k + 1) (by omega)
    have hmul1 : (A k - z • 1 - B k * F (k + 1) * C (k + 1)) * F k = 1 := by
      rw [hF_pos k h1]; exact mul_inv_cancel_unit_mat (hden_pos k h1)
    rw [hstep2, hstep1]
    have hmat :
        C k *ᵥ ψ (k - 1) + (A k - z • 1) *ᵥ (-(F k * C k) *ᵥ ψ (k - 1)) +
          B k *ᵥ (-(F (k + 1) * C (k + 1)) *ᵥ (-(F k * C k) *ᵥ ψ (k - 1))) =
        (C k + -((A k - z • 1 - B k * F (k + 1) * C (k + 1)) * F k * C k)) *ᵥ ψ (k - 1) := by
      simp only [Matrix.mulVec_mulVec, ← Matrix.add_mulVec]
      congr 1
      simp only [sub_mul, mul_neg, neg_mul, neg_neg, Matrix.mul_assoc]
      abel
    rw [hmat, hmul1]
    simp

/-- Doubly-infinite Green's function determinant identity (Lemma 1): for any `ℤ`-indexed
block-tridiagonal model with bidirectional matrix continued
fractions `F₋ⱼ(z)` (`j ≥ 1`) and `Fₖ(z)` (`k ≥ 1`), the `(0, 0)` Green's function block equals
`F₀(z) = [A₀ - z I - C₀ F₋₁(z) B₋₁ - B₀ F₁(z) C₁]⁻¹` and its determinant `G(z)` equals
`det F₀(z)`. -/
theorem doublyInfinite_greensFunction_det {𝔽 : Type*} [Field 𝔽] {d : ℕ}
    (A B C : ℤ → Matrix (Fin d) (Fin d) 𝔽)
    (F : ℤ → Matrix (Fin d) (Fin d) 𝔽)
    (z : 𝔽)
    (hden_zero : IsUnit (A 0 - z • 1 - C 0 * F (-1) * B (-1) - B 0 * F 1 * C 1))
    (ψ : Fin d → ℤ → (Fin d → 𝔽))
    (hres : ∀ (β : Fin d) (k : ℤ),
      C k *ᵥ ψ β (k - 1) + (A k - z • 1) *ᵥ ψ β k + B k *ᵥ ψ β (k + 1) =
        if k = 0 then Pi.single β 1 else 0)
    (hψ_neg : ∀ (β : Fin d) (j : ℤ), 1 ≤ j →
      ψ β (-j) = -(F (-j) * B (-j)) *ᵥ ψ β (-j + 1))
    (hψ_pos : ∀ (β : Fin d) (k : ℤ), 1 ≤ k →
      ψ β k = -(F k * C k) *ᵥ ψ β (k - 1)) :
    let F_zero : Matrix (Fin d) (Fin d) 𝔽 :=
      (A 0 - z • 1 - C 0 * F (-1) * B (-1) - B 0 * F 1 * C 1)⁻¹
    let G_block : Matrix (Fin d) (Fin d) 𝔽 := Matrix.of fun α β ↦ ψ β 0 α
    G_block = F_zero ∧ G_block.det = F_zero.det := by
  intro F_zero G_block
  have hG : G_block = F_zero := by
    ext α β
    have hβ := doublyInfinite_resolvent_zero_eq A B C F z (Pi.single β 1) hden_zero
      (ψ β) (hres β) (hψ_neg β) (hψ_pos β)
    have hα : ψ β 0 α = (F_zero *ᵥ Pi.single β 1) α := congrFun hβ α
    simpa [G_block, Matrix.mulVec_single] using hα
  exact ⟨hG, congrArg Matrix.det hG⟩

/-! ### Concrete `d = 2` Hermitized Bidirectional Sanity Check -/

/-- Concrete intended-domain verification on a bidirectional `[-1, 1]` Hermitized `2 × 2`
block-tridiagonal model (`6 × 6` complex matrix) with `a₋₁ = -i/2`, `a₀ = 0`, `a₁ = i/2`, unit
off-diagonal couplings, and `z = 1`, verifying `G(1) = det F₀(1) = 9/25`. -/
theorem hermitizedTwoSiteBidirectional_greensFunction :
    let A_minus1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I / 2; Complex.I / 2, 0]
    let A_zero : Matrix (Fin 2) (Fin 2) ℂ := 0
    let A_one : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I / 2; -Complex.I / 2, 0]
    let σx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let A_L : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := ![A_minus1]
    let B_L : Fin 0 → Matrix (Fin 2) (Fin 2) ℂ := ![]
    let C_L : Fin 0 → Matrix (Fin 2) (Fin 2) ℂ := ![]
    let A_R : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := ![A_one]
    let B_R : Fin 0 → Matrix (Fin 2) (Fin 2) ℂ := ![]
    let C_R : Fin 0 → Matrix (Fin 2) (Fin 2) ℂ := ![]
    let z : ℂ := 1
    let H_z :=
      blockFlatten
        (biTruncatedBlockTridiag 1 1 2 A_L B_L C_L σx σx A_zero σx σx A_R B_R C_R) - z • 1
    let G_block : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun α β ↦ (H_z⁻¹) (Sum.inl (Sum.inr ()), α) (Sum.inl (Sum.inr ()), β)
    IsUnit H_z ∧ G_block = !![3 / 5, 0; 0, 3 / 5] ∧ G_block.det = 9 / 25 := by
  intro A_minus1 A_zero A_one σx A_L B_L C_L A_R B_R C_R z H_z G_block
  have hImul : Complex.I * Complex.I = -1 := by
    rw [← sq]
    exact Complex.I_sq
  have hdet_L0 : (mcfDownwardDenom A_L B_L C_L z ⟨0, Nat.zero_lt_one⟩).det = 3 / 4 := by
    rw [mcfDownwardDenom_zero A_L B_L C_L z ⟨0, Nat.zero_lt_one⟩ rfl]
    simp only [A_L, A_minus1, z, one_smul, Matrix.cons_val_zero, Matrix.det_fin_two,
      Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
      Matrix.one_apply]
    norm_num
    linear_combination (1 / 4 : ℂ) * Complex.I_sq
  have hden_L : ∀ j : Fin 1, IsUnit (mcfDownwardDenom A_L B_L C_L z j) := by
    intro j
    fin_cases j
    rw [Matrix.isUnit_iff_isUnit_det, hdet_L0]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hdet_R0 : (mcfUpwardDenom A_R B_R C_R z ⟨0, Nat.zero_lt_one⟩).det = 3 / 4 := by
    rw [mcfUpwardDenom_last A_R B_R C_R z ⟨0, Nat.zero_lt_one⟩ rfl]
    simp only [A_R, A_one, z, one_smul, Matrix.cons_val_zero, Matrix.det_fin_two,
      Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
      Matrix.one_apply]
    norm_num
    linear_combination (1 / 4 : ℂ) * Complex.I_sq
  have hden_R : ∀ k : Fin 1, IsUnit (mcfUpwardDenom A_R B_R C_R z k) := by
    intro k
    fin_cases k
    rw [Matrix.isUnit_iff_isUnit_det, hdet_R0]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hF_minus1 :
      mcfDownward A_L B_L C_L z ⟨0, Nat.zero_lt_one⟩ =
        !![-(4 / 3 : ℂ), 2 / 3 * Complex.I; -(2 / 3 : ℂ) * Complex.I, -(4 / 3 : ℂ)] := by
    rw [mcfDownward_def]
    apply Matrix.inv_eq_right_inv
    rw [mcfDownwardDenom_zero A_L B_L C_L z ⟨0, Nat.zero_lt_one⟩ rfl]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A_L, A_minus1, z, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (1 / 3 : ℂ) * hImul
    · ring
    · ring
    · linear_combination (1 / 3 : ℂ) * hImul
  have hF_one :
      mcfUpward A_R B_R C_R z ⟨0, Nat.zero_lt_one⟩ =
        !![-(4 / 3 : ℂ), -(2 / 3 : ℂ) * Complex.I; 2 / 3 * Complex.I, -(4 / 3 : ℂ)] := by
    rw [mcfUpward_def]
    apply Matrix.inv_eq_right_inv
    rw [mcfUpwardDenom_last A_R B_R C_R z ⟨0, Nat.zero_lt_one⟩ rfl]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A_R, A_one, z, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (1 / 3 : ℂ) * hImul
    · ring
    · ring
    · linear_combination (1 / 3 : ℂ) * hImul
  have hD0 :
      A_zero - z • 1 - σx * mcfDownward A_L B_L C_L z ⟨0, Nat.zero_lt_one⟩ * σx -
        σx * mcfUpward A_R B_R C_R z ⟨0, Nat.zero_lt_one⟩ * σx =
        !![(5 / 3 : ℂ), 0; 0, (5 / 3 : ℂ)] := by
    rw [hF_minus1, hF_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A_zero, σx, z]
    all_goals ring
  have hden_0 :
      IsUnit
        (A_zero - z • 1 -
          σx * (if hM : 0 < 1 then
            mcfDownward A_L B_L C_L z ⟨1 - 1, Nat.sub_lt hM Nat.one_pos⟩ else 0) * σx -
          σx * (if hN : 0 < 1 then mcfUpward A_R B_R C_R z ⟨0, hN⟩ else 0) * σx) := by
    simp only [Nat.zero_lt_one, ↓reduceDIte, Nat.sub_self, hD0]
    rw [Matrix.isUnit_iff_isUnit_det]
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hF0 :
      (A_zero - z • 1 -
        σx * (if hM : 0 < 1 then
          mcfDownward A_L B_L C_L z ⟨1 - 1, Nat.sub_lt hM Nat.one_pos⟩ else 0) * σx -
        σx * (if hN : 0 < 1 then mcfUpward A_R B_R C_R z ⟨0, hN⟩ else 0) * σx)⁻¹ =
        !![(3 / 5 : ℂ), 0; 0, (3 / 5 : ℂ)] := by
    simp only [Nat.zero_lt_one, ↓reduceDIte, Nat.sub_self, hD0]
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hmain :=
    biTruncated_greensFunction_formula 1 1 2 A_L B_L C_L σx σx A_zero σx σx A_R B_R C_R z
      hden_L hden_R hden_0
  dsimp only at hmain
  rw [hF0] at hmain
  refine ⟨hmain.1, hmain.2.1, ?_⟩
  rw [hmain.2.2]
  simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_fin_one]
  norm_num

end Papers.arxiv_2512_07250

end
