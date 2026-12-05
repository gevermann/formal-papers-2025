module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonidas Gkimisis, Igor Pontes Duff, Pawan
   Goyal, Peter Benner, "On the representation of energy-preserving quadratic operators with
   application to Operator Inference", arXiv:2503.10824, https://arxiv.org/abs/2503.10824.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2503_10824.AppendixMatrices

import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vectorized Row-Elimination & Full-Rank Existence Proof (Appendix A)

This module completes the vectorized linear-system proof of the skew-symmetric-block
representation theorem (`\label{thm:equvilence_between_H}` in Appendix A of
`example.tex`, `arXiv:2503.10824`) by constructing the explicit
two-sided invertible row elimination `matP * matA = Matrix.fromRows matA1 matB`
(`\eqref{eq:constraint_1}`), proving full row rank `5n³ / 6 + n² / 2 - n / 3 ≤ n³` of
`[𝒜₁; 𝒞]`, and solving `\eqref{eq:solve_H_tH}` under standard Lean axioms.

## Main declarations

- `matA1`, `matP`, `matPInv`, `matP_mul_matA`, and `isQuadEquiv_iff_matA1_mulVec`: reduced
  constraint matrix `𝒜₁` and explicit invertible elimination `𝐏 𝒜 = [𝒜₁; ℬ]`.
- `card_stacked_rows`, `card_stacked_rows_le_cube`, `card_stacked_rows_eq_cube_of_one_or_two`, and
  `card_stacked_rows_lt_cube`: row-count bounds `5n³ / 6 + n² / 2 - n / 3 ≤ n³` with equality iff
  `n ∈ {1, 2}`.
- `linearIndependent_stacked_rows`, `rank_stacked_rows`, and
  `appendix_exists_skewSymmetricBlocks_representation`: linear independence and full row rank of
  `[𝒜₁; 𝒞]`, proving consistency of `[𝒜₁; 𝒞] v = [𝒜₁ H_vect; 0]` (`\eqref{eq:solve_H_tH}`).

## Source correspondence

- `example.tex` (`arXiv:2503.10824`), Appendix A, equations
  `\eqref{eq:constraint_1}`–`\eqref{eq:solve_H_tH}`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Kronecker

namespace Papers.arxiv_2503_10824

section RowElimination

variable {n : ℕ} {R : Type*}

private def rowPair [Zero R] [One R] [Add R] (p : (Fin n × Fin n) × Fin n)
    (c : (Fin n × Fin n) × Fin n) : R :=
  (if c = p then 1 else 0) + (if c = ((p.1.2, p.1.1), p.2) then 1 else 0)

private lemma rowPair_swap [Zero R] [One R] [AddCommMagma R] (i j k : Fin n)
    (c : (Fin n × Fin n) × Fin n) :
    rowPair (R := R) ((j, i), k) c = rowPair ((i, j), k) c := by
  unfold rowPair
  exact add_comm _ _

private lemma matA_apply_eq_rowPair [Zero R] [One R] [Add R]
    (q : OffDiagSymTriple n) (c : (Fin n × Fin n) × Fin n) :
    matA (R := R) q c = rowPair q.1 c := by
  simp [matA_apply, rowPair]

private def embedElim (t : EnergyTriple n) : OffDiagSymTriple n :=
  if h1 : t.1.1 = t.1.2.1 then
    ⟨((t.1.1, t.1.1), t.1.2.2), le_rfl,
      fun h : ((t.1.1, t.1.1), t.1.2.2).1.1 = ((t.1.1, t.1.1), t.1.2.2).1.2 ∧
          ((t.1.1, t.1.1), t.1.2.2).1.2 = ((t.1.1, t.1.1), t.1.2.2).2 ↦
        t.2.2.2 ⟨h1, h1.symm.trans h.2⟩⟩
  else if t.1.2.1 = t.1.2.2 then
    ⟨((t.1.2.1, t.1.2.1), t.1.1), le_rfl,
      fun h : ((t.1.2.1, t.1.2.1), t.1.1).1.1 = ((t.1.2.1, t.1.2.1), t.1.1).1.2 ∧
          ((t.1.2.1, t.1.2.1), t.1.1).1.2 = ((t.1.2.1, t.1.2.1), t.1.1).2 ↦
        h1 h.2.symm⟩
  else
    ⟨((t.1.1, t.1.2.2), t.1.2.1), le_trans t.2.1 t.2.2.1,
      fun h : ((t.1.1, t.1.2.2), t.1.2.1).1.1 = ((t.1.1, t.1.2.2), t.1.2.1).1.2 ∧
          ((t.1.1, t.1.2.2), t.1.2.1).1.2 = ((t.1.1, t.1.2.2), t.1.2.1).2 ↦
        h1 (h.1.trans h.2)⟩

private def offDiagInv (q : OffDiagSymTriple n) : ReducedSymTriple n ⊕ EnergyTriple n :=
  if h1 : q.1.1.1 < q.1.1.2 ∧ q.1.2 = q.1.1.1 then
    Sum.inl ⟨q.1, Or.inl h1⟩
  else if h2 : q.1.1.1 < q.1.1.2 ∧ q.1.2 = q.1.1.2 then
    Sum.inl ⟨q.1, Or.inr (Or.inl h2)⟩
  else if h3 : q.1.1.1 < q.1.1.2 ∧ q.1.1.2 < q.1.2 then
    Sum.inl ⟨q.1, Or.inr (Or.inr (Or.inl h3))⟩
  else if h4 : q.1.1.1 < q.1.1.2 ∧ q.1.2 < q.1.1.1 then
    Sum.inl ⟨((q.1.1.1, q.1.2), q.1.1.2), Or.inr (Or.inr (Or.inr ⟨h4.2, h4.1⟩))⟩
  else if h5 : q.1.1.1 = q.1.1.2 ∧ q.1.1.1 < q.1.2 then
    Sum.inr ⟨(q.1.1.1, q.1.1.1, q.1.2), le_rfl, le_of_lt h5.2, fun h ↦ ne_of_lt h5.2 h.2⟩
  else if h6 : q.1.1.1 = q.1.1.2 ∧ q.1.2 < q.1.1.1 then
    Sum.inr ⟨(q.1.2, q.1.1.1, q.1.1.1), le_of_lt h6.2, le_rfl, fun h ↦ ne_of_lt h6.2 h.1⟩
  else
    Sum.inr ⟨(q.1.1.1, q.1.2, q.1.1.2),
      by have hlt : q.1.1.1 < q.1.1.2 := lt_of_le_of_ne q.2.1 fun heq ↦ by
           rcases lt_trichotomy q.1.2 q.1.1.1 with hk1 | hk2 | hk3
           · exact h6 ⟨heq, hk1⟩
           · exact q.2.2 ⟨heq, heq.symm.trans hk2.symm⟩
           · exact h5 ⟨heq, hk3⟩
         have hk1 : ¬(q.1.2 < q.1.1.1) := fun hk ↦ h4 ⟨hlt, hk⟩
         have hk2 : q.1.2 ≠ q.1.1.1 := fun hk ↦ h1 ⟨hlt, hk⟩
         exact le_of_lt (lt_of_le_of_ne (not_lt.mp hk1) hk2.symm),
      by have hlt : q.1.1.1 < q.1.1.2 := lt_of_le_of_ne q.2.1 fun heq ↦ by
           rcases lt_trichotomy q.1.2 q.1.1.1 with hk1 | hk2 | hk3
           · exact h6 ⟨heq, hk1⟩
           · exact q.2.2 ⟨heq, heq.symm.trans hk2.symm⟩
           · exact h5 ⟨heq, hk3⟩
         have hk3 : ¬(q.1.1.2 < q.1.2) := fun hk ↦ h3 ⟨hlt, hk⟩
         exact not_lt.mp hk3,
      fun h ↦ by
        have hlt : q.1.1.1 < q.1.1.2 := lt_of_le_of_ne q.2.1 fun heq ↦ by
          rcases lt_trichotomy q.1.2 q.1.1.1 with hk1 | hk2 | hk3
          · exact h6 ⟨heq, hk1⟩
          · exact q.2.2 ⟨heq, heq.symm.trans hk2.symm⟩
          · exact h5 ⟨heq, hk3⟩
        exact ne_of_lt hlt (h.1.trans h.2)⟩

private lemma offDiagInv_embedReduced (p : ReducedSymTriple n) :
    offDiagInv (embedReduced p) = Sum.inl p := by
  rcases p with ⟨⟨⟨i, j⟩, k⟩, ⟨hij, hk⟩ | ⟨hij, hk⟩ | ⟨hij, hjk⟩ | ⟨hji, hik⟩⟩
  · dsimp only at hij hk
    subst hk
    simp [offDiagInv, le_of_lt hij, hij]
  · dsimp only at hij hk
    subst hk
    simp [offDiagInv, le_of_lt hij, hij, ne_of_gt hij]
  · simp [offDiagInv, le_of_lt hij, hij, hjk, ne_of_gt hjk,
      ne_of_gt (lt_trans hij hjk)]
  · dsimp only at hji hik
    simp [offDiagInv, not_le_of_gt hji, hik, hji, ne_of_lt hji,
      ne_of_lt (lt_trans hji hik), not_lt_of_gt (lt_trans hji hik)]

private lemma offDiagInv_embedElim (t : EnergyTriple n) :
    offDiagInv (embedElim t) = Sum.inr t := by
  rcases t with ⟨⟨a, b, c⟩, hab, hbc, hne⟩
  dsimp only [embedElim]
  split_ifs with h1 h2
  · subst h1
    have hac : a < c := lt_of_le_of_ne hbc fun h ↦ hne ⟨rfl, h⟩
    simp [offDiagInv, hac]
  · subst h2
    have hab' : a < b := lt_of_le_of_ne hab h1
    simp [offDiagInv, hab', le_of_lt hab', ne_of_gt hab']
  · have hab' : a < b := lt_of_le_of_ne hab h1
    have hbc' : b < c := lt_of_le_of_ne hbc h2
    have hac : a < c := lt_trans hab' hbc'
    simp [offDiagInv, hac, ne_of_gt hab', ne_of_lt hac, ne_of_lt hbc',
      not_lt_of_gt hbc', not_lt_of_gt hab']

private def offDiagEquiv (n : ℕ) :
    ReducedSymTriple n ⊕ EnergyTriple n ≃ OffDiagSymTriple n where
  toFun
    | Sum.inl p => embedReduced p
    | Sum.inr t => embedElim t
  invFun := offDiagInv
  left_inv
    | Sum.inl p => offDiagInv_embedReduced p
    | Sum.inr t => offDiagInv_embedElim t
  right_inv q := by
    rcases q with ⟨⟨⟨i, j⟩, k⟩, hij, hne⟩
    dsimp only [offDiagInv]
    split_ifs with h1 h2 h3 h4 h5 h6
    · apply Subtype.ext; simp [le_of_lt h1.1]
    · apply Subtype.ext; simp [le_of_lt h2.1]
    · apply Subtype.ext; simp [le_of_lt h3.1]
    · apply Subtype.ext; simp [not_le_of_gt h4.2]
    · rcases h5 with ⟨rfl, hik⟩
      simp [embedElim]
    · rcases h6 with ⟨rfl, hki⟩
      simp [embedElim, ne_of_lt hki]
    · have hij' : i < j := lt_of_le_of_ne hij fun h ↦ by
        rcases lt_trichotomy k i with hk1 | hk2 | hk3
        · exact h6 ⟨h, hk1⟩
        · exact hne ⟨h, h.symm.trans hk2.symm⟩
        · exact h5 ⟨h, hk3⟩
      have hik : i < k := by
        rcases lt_trichotomy k i with hk1 | hk2 | hk3
        · exact absurd ⟨hij', hk1⟩ h4
        · exact absurd ⟨hij', hk2⟩ h1
        · exact hk3
      have hkj : k < j := by
        rcases lt_trichotomy k j with hk1 | hk2 | hk3
        · exact hk1
        · exact absurd ⟨hij', hk2⟩ h2
        · exact absurd ⟨hij', hk3⟩ h3
      simp [embedElim, ne_of_lt hik, ne_of_lt hkj]

/-- Reduced equivalence constraint matrix `𝒜₁` (`\eqref{eq:constraint_1}`), obtained by
restricting `𝒜` to `ReducedSymTriple n`. -/
def matA1 [Zero R] [One R] [Add R] :
    Matrix (ReducedSymTriple n) ((Fin n × Fin n) × Fin n) R :=
  matA.submatrix embedReduced id

/-- Definitional unfolding of `matA1`. -/
theorem matA1_def [Zero R] [One R] [Add R] :
    matA1 (n := n) (R := R) = matA.submatrix embedReduced id := by
  unfold matA1; rfl

/-- Entry access for `matA1`. -/
@[simp]
theorem matA1_apply [Zero R] [One R] [Add R]
    (p : ReducedSymTriple n) (c : (Fin n × Fin n) × Fin n) :
    matA1 (R := R) p c = matA (embedReduced p) c := by
  unfold matA1; rfl

/-- Matrix-vector product `(matA1 *ᵥ v) p = (matA *ᵥ v) (embedReduced p)`. -/
@[simp]
theorem matA1_mulVec [Semiring R]
    (v : (Fin n × Fin n) × Fin n → R) (p : ReducedSymTriple n) :
    (matA1 (R := R) *ᵥ v) p = (matA (R := R) *ᵥ v) (embedReduced p) := by
  unfold matA1; rfl

private def elimCoeff [CommRing R] (t : EnergyTriple n) (p : ReducedSymTriple n) : R :=
  if t.1.1 = t.1.2.1 then
    if p.1 = ((t.1.1, t.1.2.2), t.1.1) then 2 else 0
  else if t.1.2.1 = t.1.2.2 then
    if p.1 = ((t.1.1, t.1.2.1), t.1.2.1) then 2 else 0
  else
    (if p.1 = ((t.1.1, t.1.2.1), t.1.2.2) then 1 else 0) +
    (if p.1 = ((t.1.2.1, t.1.1), t.1.2.2) then 1 else 0)

/-- Explicit row-elimination matrix `𝐏` satisfying `𝐏 𝒜 = [𝒜₁; ℬ]`
(line 522 of Appendix A). -/
def matP [CommRing R] :
    Matrix (ReducedSymTriple n ⊕ EnergyTriple n) (OffDiagSymTriple n) R :=
  Matrix.of fun r q ↦ match r with
    | Sum.inl p => if q = embedReduced p then 1 else 0
    | Sum.inr t =>
        (if q = embedElim t then 1 else 0) +
        match (offDiagEquiv n).symm q with
        | Sum.inl p => elimCoeff t p
        | Sum.inr _ => 0

/-- Explicit two-sided inverse `𝐏⁻¹` of the row-elimination matrix `matP`. -/
def matPInv [CommRing R] :
    Matrix (OffDiagSymTriple n) (ReducedSymTriple n ⊕ EnergyTriple n) R :=
  Matrix.of fun q r ↦ match (offDiagEquiv n).symm q, r with
    | Sum.inl p, Sum.inl p' => if p = p' then 1 else 0
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr t, Sum.inl p' => -elimCoeff t p'
    | Sum.inr t, Sum.inr t' => if t = t' then 1 else 0

private lemma offDiagEquiv_apply_inl (p : ReducedSymTriple n) :
    offDiagEquiv n (Sum.inl p) = embedReduced p := rfl

private lemma offDiagEquiv_apply_inr (t : EnergyTriple n) :
    offDiagEquiv n (Sum.inr t) = embedElim t := rfl

private lemma embedReduced_injective : Function.Injective (embedReduced (n := n)) := by
  intro a b h
  have := congr_arg offDiagInv h
  rw [offDiagInv_embedReduced, offDiagInv_embedReduced] at this
  exact Sum.inl.inj this

private lemma embedElim_injective : Function.Injective (embedElim (n := n)) := by
  intro a b h
  have := congr_arg offDiagInv h
  rw [offDiagInv_embedElim, offDiagInv_embedElim] at this
  exact Sum.inr.inj this

private lemma embedReduced_ne_embedElim (p : ReducedSymTriple n) (t : EnergyTriple n) :
    embedReduced p ≠ embedElim t := by
  intro h
  have := congr_arg offDiagInv h
  rw [offDiagInv_embedReduced, offDiagInv_embedElim] at this
  cases this

/-- `matP * matPInv = 1`. -/
theorem matP_mul_matPInv [CommRing R] :
    matP (n := n) (R := R) * matPInv (n := n) (R := R) = 1 := by
  ext r₁ r₂
  simp only [Matrix.mul_apply, matP, matPInv, Matrix.of_apply, Matrix.one_apply]
  rw [← Equiv.sum_comp (offDiagEquiv n)]
  simp only [Fintype.sum_sum_type, Equiv.symm_apply_apply, offDiagEquiv_apply_inl,
    offDiagEquiv_apply_inr]
  rcases r₁ with p₁ | t₁ <;> rcases r₂ with p₂ | t₂
  · simp [embedReduced_injective.eq_iff, (embedReduced_ne_embedElim _ _).symm, @eq_comm _ p₂ p₁]
  · simp [(embedReduced_ne_embedElim _ _).symm]
  · simp [embedReduced_ne_embedElim, embedElim_injective.eq_iff]
  · simp [embedReduced_ne_embedElim, embedElim_injective.eq_iff, @eq_comm _ t₂ t₁]

/-- `matPInv * matP = 1`. -/
theorem matPInv_mul_matP [CommRing R] :
    matPInv (n := n) (R := R) * matP (n := n) (R := R) = 1 := by
  ext q₁ q₂
  simp only [Matrix.mul_apply, matP, matPInv, Matrix.of_apply, Matrix.one_apply,
    Fintype.sum_sum_type]
  obtain ⟨s₁, rfl⟩ := (offDiagEquiv n).surjective q₁
  obtain ⟨s₂, rfl⟩ := (offDiagEquiv n).surjective q₂
  simp only [Equiv.symm_apply_apply]
  rcases s₁ with p₁ | t₁ <;> rcases s₂ with p₂ | t₂
  · simp [offDiagEquiv_apply_inl, embedReduced_injective.eq_iff]
  · simp [offDiagEquiv_apply_inl, offDiagEquiv_apply_inr, embedReduced_ne_embedElim,
      (embedReduced_ne_embedElim _ _).symm]
  · simp [offDiagEquiv_apply_inl, offDiagEquiv_apply_inr, embedReduced_ne_embedElim,
      (embedReduced_ne_embedElim _ _).symm, embedReduced_injective.eq_iff]
  · simp [offDiagEquiv_apply_inr, (embedReduced_ne_embedElim _ _).symm, embedElim_injective.eq_iff]

/-- Row elimination identity `𝐏 𝒜 = [𝒜₁; ℬ]` (line 522 of Appendix A). -/
theorem matP_mul_matA [CommRing R] :
    matP (n := n) (R := R) * matA = Matrix.fromRows matA1 matB := by
  ext r c
  simp only [Matrix.mul_apply, matP, Matrix.of_apply]
  rw [← Equiv.sum_comp (offDiagEquiv n)]
  simp only [Fintype.sum_sum_type, Equiv.symm_apply_apply, offDiagEquiv_apply_inl,
    offDiagEquiv_apply_inr]
  rcases r with p | t
  · simp [(embedReduced_ne_embedElim _ _).symm, embedReduced_injective.eq_iff]
  · simp only [Matrix.fromRows_apply_inr, embedReduced_ne_embedElim, ↓reduceIte, zero_add,
      add_zero, embedElim_injective.eq_iff, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ]
    rcases t with ⟨⟨a, b, d⟩, hab, hbd, hne⟩
    simp only [elimCoeff, embedElim, matA_apply_eq_rowPair]
    split_ifs with h1' h2'
    · subst h1'
      simp only [matB_apply]
      have had : a < d := lt_of_le_of_ne hbd fun h ↦ hne ⟨rfl, h⟩
      let p₀ : ReducedSymTriple n := ⟨((a, d), a), Or.inl ⟨had, rfl⟩⟩
      have hsum : (∑ p : ReducedSymTriple n,
          (if p.1 = ((a, d), a) then (2 : R) else 0) * rowPair (embedReduced p).1 c) =
          (2 : R) * rowPair ((a, d), a) c := by
        rw [Finset.sum_eq_single p₀]
        · simp [p₀, le_of_lt had]
        · intro p _ hp
          have hp1 : p.1 ≠ ((a, d), a) := fun h ↦ hp (Subtype.ext h)
          simp [hp1]
        · intro hmem; exact absurd (Finset.mem_univ p₀) hmem
      rw [hsum, rowPair_swap d a a c]
      simp only [rowPair]
      ring
    · subst h2'
      simp only [matB_apply]
      have hab' : a < b := lt_of_le_of_ne hab h1'
      let p₀ : ReducedSymTriple n := ⟨((a, b), b), Or.inr (Or.inl ⟨hab', rfl⟩)⟩
      have hsum : (∑ p : ReducedSymTriple n,
          (if p.1 = ((a, b), b) then (2 : R) else 0) * rowPair (embedReduced p).1 c) =
          (2 : R) * rowPair ((a, b), b) c := by
        rw [Finset.sum_eq_single p₀]
        · simp [p₀, le_of_lt hab']
        · intro p _ hp
          have hp1 : p.1 ≠ ((a, b), b) := fun h ↦ hp (Subtype.ext h)
          simp [hp1]
        · intro hmem; exact absurd (Finset.mem_univ p₀) hmem
      rw [hsum, rowPair_swap b a b c]
      simp only [rowPair]
      ring
    · simp only [matB_apply]
      have hab' : a < b := lt_of_le_of_ne hab h1'
      have hbd' : b < d := lt_of_le_of_ne hbd h2'
      let p₁ : ReducedSymTriple n := ⟨((a, b), d), Or.inr (Or.inr (Or.inl ⟨hab', hbd'⟩))⟩
      let p₂ : ReducedSymTriple n := ⟨((b, a), d), Or.inr (Or.inr (Or.inr ⟨hab', hbd'⟩))⟩
      have hp12 : p₁ ≠ p₂ := fun h ↦
        ne_of_lt hab' (congr_arg (fun p : ReducedSymTriple n ↦ p.1.1.1) h)
      have hsum : (∑ p : ReducedSymTriple n,
          ((if p.1 = ((a, b), d) then (1 : R) else 0) +
           (if p.1 = ((b, a), d) then 1 else 0)) * rowPair (embedReduced p).1 c) =
          rowPair ((a, b), d) c + rowPair ((b, d), a) c := by
        rw [Finset.sum_eq_add p₁ p₂ hp12]
        · simp [p₁, p₂, le_of_lt hab', not_le_of_gt hab', ne_of_lt hab',
            ne_of_gt hab']
        · rintro p - ⟨hne₁, hne₂⟩
          have h1p : p.1 ≠ ((a, b), d) := fun h ↦ hne₁ (Subtype.ext h)
          have h2p : p.1 ≠ ((b, a), d) := fun h ↦ hne₂ (Subtype.ext h)
          simp [h1p, h2p]
        · intro hmem; exact absurd (Finset.mem_univ p₁) hmem
        · intro hmem; exact absurd (Finset.mem_univ p₂) hmem
      rw [hsum]
      simp only [rowPair]
      ring

/-- Reduced quadratic equivalence `\eqref{eq:constraint_1}`: for energy-preserving operators,
`IsQuadEquiv H H' ↔ 𝒜₁ H_vect = 𝒜₁ H'_vect`. -/
theorem isQuadEquiv_iff_matA1_mulVec [CommRing R] [IsDomain R] [NeZero (6 : R)]
    {H H' : Matrix (Fin n) (Fin n × Fin n) R}
    (hH : IsCyclicSumZero H) (hH' : IsCyclicSumZero H') :
    IsQuadEquiv H H' ↔ matA1 *ᵥ vectMat H = matA1 *ᵥ vectMat H' := by
  rw [isQuadEquiv_iff_matA_mulVec hH hH']
  constructor
  · intro hA
    have hP : (matP (R := R) * matA) *ᵥ vectMat H = (matP (R := R) * matA) *ᵥ vectMat H' := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hA]
    rw [matP_mul_matA] at hP
    ext p
    exact congr_fun hP (Sum.inl p)
  · intro hA1
    have hstacked : Matrix.fromRows (matA1 (R := R)) matB *ᵥ vectMat H =
        Matrix.fromRows (matA1 (R := R)) matB *ᵥ vectMat H' := by
      ext (p | t)
      · exact congr_fun hA1 p
      · simp [hH.matB_mulVec_eq_zero, hH'.matB_mulVec_eq_zero]
    rw [← matP_mul_matA, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hstacked
    calc matA *ᵥ vectMat H
        = (matPInv (R := R) * matP (R := R)) *ᵥ (matA *ᵥ vectMat H) := by
          rw [matPInv_mul_matP, Matrix.one_mulVec]
      _ = matPInv *ᵥ (matP *ᵥ (matA *ᵥ vectMat H)) := by rw [← Matrix.mulVec_mulVec]
      _ = matPInv *ᵥ (matP *ᵥ (matA *ᵥ vectMat H')) := by rw [hstacked]
      _ = (matPInv (R := R) * matP (R := R)) *ᵥ (matA *ᵥ vectMat H') := by
          rw [Matrix.mulVec_mulVec]
      _ = matA *ᵥ vectMat H' := by rw [matPInv_mul_matP, Matrix.one_mulVec]

end RowElimination

section FullRowRankAndExistence

/-- Total row count of `[𝒜₁; 𝒞]` satisfies
`6 (|ReducedSymTriple n| + |SkewIndex n|) + 2n = 5n³ + 3n²`, matching
`5n³ / 6 + n² / 2 - n / 3` on line 564 of Appendix A. -/
theorem card_stacked_rows (n : ℕ) :
    6 * (Fintype.card (ReducedSymTriple n) + Fintype.card (SkewIndex n)) + 2 * n =
      5 * n ^ 3 + 3 * n ^ 2 := by
  have hA1 := card_reducedSymTriple n
  have hC := card_skewIndex n
  rcases n with _ | m
  · norm_num at hA1 hC ⊢
  · have hm : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [hm] at hA1
    have hmulA1 : 6 * Fintype.card (ReducedSymTriple (m + 1)) = 2 * ((m + 1) * (m + 2) * m) := by
      linarith
    have hmulC : 6 * Fintype.card (SkewIndex (m + 1)) = 3 * ((m + 1) ^ 2 * (m + 2)) := by
      linarith
    linarith [show 2 * ((m + 1) * (m + 2) * m) + 3 * ((m + 1) ^ 2 * (m + 2)) + 2 * (m + 1) =
      5 * (m + 1) ^ 3 + 3 * (m + 1) ^ 2 by ring]

/-- The stacked constraint matrix `[𝒜₁; 𝒞]` never has more rows than columns (`n³`). -/
theorem card_stacked_rows_le_cube (n : ℕ) :
    Fintype.card (ReducedSymTriple n) + Fintype.card (SkewIndex n) ≤ n ^ 3 := by
  rcases n with _ | _ | _ | m
  · have h := card_stacked_rows 0
    norm_num at h ⊢
  · have h := card_stacked_rows 1
    norm_num at h ⊢
    omega
  · have h := card_stacked_rows 2
    norm_num at h ⊢
    omega
  · have h := card_stacked_rows (m + 3)
    have hge : 3 * (m + 3) ^ 2 ≤ (m + 3) ^ 3 + 2 * (m + 3) := by
      nlinarith [sq_nonneg m]
    linarith

/-- For `n ∈ {1, 2}`, `[𝒜₁; 𝒞]` is square (`5n³ / 6 + n² / 2 - n / 3 = n³`). -/
theorem card_stacked_rows_eq_cube_of_one_or_two {n : ℕ} (hn : n = 1 ∨ n = 2) :
    Fintype.card (ReducedSymTriple n) + Fintype.card (SkewIndex n) = n ^ 3 := by
  rcases hn with rfl | rfl
  · have h := card_stacked_rows 1
    norm_num at h ⊢
    omega
  · have h := card_stacked_rows 2
    norm_num at h ⊢
    omega

/-- For `n ≥ 3`, `[𝒜₁; 𝒞]` is strictly underdetermined (`5n³ / 6 + n² / 2 - n / 3 < n³`). -/
theorem card_stacked_rows_lt_cube {n : ℕ} (hn : 3 ≤ n) :
    Fintype.card (ReducedSymTriple n) + Fintype.card (SkewIndex n) < n ^ 3 := by
  have h := card_stacked_rows n
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hgt : 3 * (3 + m) ^ 2 < (3 + m) ^ 3 + 2 * (3 + m) := by nlinarith
  linarith

private lemma sum_matC_eval {n : ℕ} {K : Type*} [CommRing K]
    (β : SkewIndex n → K) (x y z : Fin n) :
    (∑ q : SkewIndex n, β q * matC q ((x, y), z)) =
      if h : y ≤ z then
        (if y = z then (2 : K) else 1) * β (x, ⟨(y, z), h⟩)
      else
        β (x, ⟨(z, y), le_of_lt (not_le.mp h)⟩) := by
  rw [Fintype.sum_prod_type]
  have hr : ∀ r : Fin n, r ≠ x →
      (∑ uw : {p : Fin n × Fin n // p.1 ≤ p.2}, β (r, uw) * matC (r, uw) ((x, y), z)) = 0 := by
    intro r hrx
    refine Finset.sum_eq_zero fun uw _ ↦ ?_
    simp [matC_apply, hrx.symm]
  rw [Finset.sum_eq_single x (fun r _ hrx ↦ hr r hrx) (fun hx ↦ absurd (Finset.mem_univ x) hx)]
  split_ifs with hyz heq
  · subst heq
    let uw₀ : {p : Fin n × Fin n // p.1 ≤ p.2} := ⟨(y, y), le_rfl⟩
    rw [Finset.sum_eq_single uw₀]
    · simp only [uw₀, matC_apply, ↓reduceIte]
      ring
    · intro uw _ huw
      have hne : uw.1 ≠ (y, y) := fun h ↦ huw (Subtype.ext h)
      have h1 : ((x, y), y) ≠ ((x, uw.1.1), uw.1.2) := fun h ↦
        hne (Prod.ext (congr_arg (fun c ↦ c.1.2) h).symm (congr_arg (fun c ↦ c.2) h).symm)
      have h2 : ((x, y), y) ≠ ((x, uw.1.2), uw.1.1) := fun h ↦
        hne (Prod.ext (congr_arg (fun c ↦ c.2) h).symm (congr_arg (fun c ↦ c.1.2) h).symm)
      simp [matC_apply, h1, h2]
    · intro hmem; exact absurd (Finset.mem_univ uw₀) hmem
  · let uw₀ : {p : Fin n × Fin n // p.1 ≤ p.2} := ⟨(y, z), hyz⟩
    rw [Finset.sum_eq_single uw₀]
    · simp [uw₀, matC_apply, Ne.symm heq]
    · intro uw _ huw
      have hne : uw.1 ≠ (y, z) := fun h ↦ huw (Subtype.ext h)
      have h1 : ((x, y), z) ≠ ((x, uw.1.1), uw.1.2) := fun h ↦
        hne (Prod.ext (congr_arg (fun c ↦ c.1.2) h).symm (congr_arg (fun c ↦ c.2) h).symm)
      have h2 : ((x, y), z) ≠ ((x, uw.1.2), uw.1.1) := fun h ↦ by
        have hy : uw.1.2 = y := (congr_arg (fun c ↦ c.1.2) h).symm
        have hz : uw.1.1 = z := (congr_arg (fun c ↦ c.2) h).symm
        exact heq (le_antisymm hyz (hz ▸ hy ▸ uw.2))
      simp [matC_apply, h1, h2]
    · intro hmem; exact absurd (Finset.mem_univ uw₀) hmem
  · have hzy : z < y := not_le.mp hyz
    let uw₀ : {p : Fin n × Fin n // p.1 ≤ p.2} := ⟨(z, y), le_of_lt hzy⟩
    rw [Finset.sum_eq_single uw₀]
    · simp [uw₀, matC_apply, ne_of_lt hzy]
    · intro uw _ huw
      have hne : uw.1 ≠ (z, y) := fun h ↦ huw (Subtype.ext h)
      have h1 : ((x, y), z) ≠ ((x, uw.1.1), uw.1.2) := fun h ↦ by
        have hy : uw.1.1 = y := (congr_arg (fun c ↦ c.1.2) h).symm
        have hz : uw.1.2 = z := (congr_arg (fun c ↦ c.2) h).symm
        exact hyz (hy ▸ hz ▸ uw.2)
      have h2 : ((x, y), z) ≠ ((x, uw.1.2), uw.1.1) := fun h ↦
        hne (Prod.ext (congr_arg (fun c ↦ c.2) h).symm (congr_arg (fun c ↦ c.1.2) h).symm)
      simp [matC_apply, h1, h2]
    · intro hmem; exact absurd (Finset.mem_univ uw₀) hmem

private lemma embedReduced_fst_lt {n : ℕ} (p : ReducedSymTriple n) :
    (embedReduced p).1.1.1 < (embedReduced p).1.1.2 := by
  rcases p with ⟨⟨⟨i, j⟩, k⟩, h1 | h1 | h1 | h1⟩ <;>
  simp [le_of_lt h1.1, not_le_of_gt h1.1, h1.1, h1.2]

private lemma sum_matA1_diag_eq_zero {n : ℕ} {K : Type*} [CommRing K]
    (α : ReducedSymTriple n → K) (x z : Fin n) :
    (∑ p : ReducedSymTriple n, α p * matA1 p ((x, x), z)) = 0 := by
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  have hlt := embedReduced_fst_lt p
  have h1 : ((x, x), z) ≠ (embedReduced p).1 := fun h ↦
    ne_of_lt hlt ((congr_arg (fun c ↦ c.1.1) h).symm.trans (congr_arg (fun c ↦ c.1.2) h))
  have h2 : ((x, x), z) ≠
      (((embedReduced p).1.1.2, (embedReduced p).1.1.1), (embedReduced p).1.2) :=
    fun h ↦ ne_of_gt hlt ((congr_arg (fun c ↦ c.1.1) h).symm.trans (congr_arg (fun c ↦ c.1.2) h))
  simp [matA1_apply, matA_apply, h1, h2]

private lemma sum_matA1_of_lt_eq_zero {n : ℕ} {K : Type*} [CommRing K]
    (α : ReducedSymTriple n → K) {a b z : Fin n} (hab : a < b) (haz : a < z) (hzb : z < b) :
    (∑ p : ReducedSymTriple n, α p * matA1 p ((a, b), z)) = 0 := by
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  have hne : (embedReduced p).1 ≠ ((a, b), z) := by
    rcases p with ⟨⟨⟨i, j⟩, k⟩, ⟨hij, hk⟩ | ⟨hij, hk⟩ | ⟨hij, hjk⟩ | ⟨hji, hik⟩⟩
    · dsimp only at hij hk
      subst hk
      rw [embedReduced_val_of_le (le_of_lt hij)]
      simp only [ne_eq, Prod.mk.injEq, and_assoc]
      rintro ⟨rfl, _, rfl⟩
      exact lt_irrefl _ haz
    · dsimp only at hij hk
      subst hk
      rw [embedReduced_val_of_le (le_of_lt hij)]
      simp only [ne_eq, Prod.mk.injEq, and_assoc]
      rintro ⟨_, rfl, rfl⟩
      exact lt_irrefl _ hzb
    · rw [embedReduced_val_of_le (le_of_lt hij)]
      simp only [ne_eq, Prod.mk.injEq, and_assoc]
      rintro ⟨_, rfl, rfl⟩
      exact lt_asymm hjk hzb
    · rw [embedReduced_val_of_not_le (not_le_of_gt hji)]
      simp only [ne_eq, Prod.mk.injEq, and_assoc]
      rintro ⟨rfl, _, rfl⟩
      exact lt_asymm hji haz
  have hlt := embedReduced_fst_lt p
  have h1 : ((a, b), z) ≠ (embedReduced p).1 := hne.symm
  have h2 : ((a, b), z) ≠
      (((embedReduced p).1.1.2, (embedReduced p).1.1.1), (embedReduced p).1.2) :=
    fun h ↦ by
      have ha : a = (embedReduced p).1.1.2 := congr_arg (fun c ↦ c.1.1) h
      have hb : b = (embedReduced p).1.1.1 := congr_arg (fun c ↦ c.1.2) h
      omega
  simp [matA1_apply, matA_apply, h1, h2]

private lemma sum_matA1_at_reduced {n : ℕ} {K : Type*} [CommRing K]
    (α : ReducedSymTriple n → K) (p₀ : ReducedSymTriple n) :
    (∑ p : ReducedSymTriple n, α p * matA1 p (embedReduced p₀).1) = α p₀ := by
  have hlt := embedReduced_fst_lt p₀
  rw [Finset.sum_eq_single p₀]
  · have hne : (embedReduced p₀).1 ≠
        (((embedReduced p₀).1.1.2, (embedReduced p₀).1.1.1), (embedReduced p₀).1.2) :=
      fun h ↦ ne_of_lt hlt (congr_arg (fun c ↦ c.1.1) h)
    simp [matA1_apply, matA_apply, hne]
  · intro p _ hp
    have hinj : (embedReduced p).1 ≠ (embedReduced p₀).1 := fun h ↦ by
      have : embedReduced p = embedReduced p₀ := Subtype.ext h
      have := congr_arg offDiagInv this
      rw [offDiagInv_embedReduced, offDiagInv_embedReduced] at this
      exact hp (Sum.inl.inj this)
    have hltp := embedReduced_fst_lt p
    have hsw : (embedReduced p₀).1 ≠
        (((embedReduced p).1.1.2, (embedReduced p).1.1.1), (embedReduced p).1.2) := fun h ↦ by
      have h1 : (embedReduced p₀).1.1.1 = (embedReduced p).1.1.2 := congr_arg (fun c ↦ c.1.1) h
      have h2 : (embedReduced p₀).1.1.2 = (embedReduced p).1.1.1 := congr_arg (fun c ↦ c.1.2) h
      omega
    simp [matA1_apply, matA_apply, hinj.symm, hsw]
  · intro hmem; exact absurd (Finset.mem_univ p₀) hmem

private lemma sum_matA1_swap_at_reduced {n : ℕ} {K : Type*} [CommRing K]
    (α : ReducedSymTriple n → K) (p₀ : ReducedSymTriple n) :
    (∑ p : ReducedSymTriple n,
      α p * matA1 p (((embedReduced p₀).1.1.2, (embedReduced p₀).1.1.1), (embedReduced p₀).1.2)) =
      α p₀ := by
  have hcomm : ∀ p : ReducedSymTriple n,
      matA1 (R := K) p (((embedReduced p₀).1.1.2, (embedReduced p₀).1.1.1), (embedReduced p₀).1.2) =
        matA1 (R := K) p (embedReduced p₀).1 := by
    intro p
    simp only [matA1_apply, matA_apply (R := K)]
    have e1 : ((((embedReduced p₀).1.1.2, (embedReduced p₀).1.1.1), (embedReduced p₀).1.2) =
        (embedReduced p).1) ↔
        ((embedReduced p₀).1 =
          (((embedReduced p).1.1.2, (embedReduced p).1.1.1), (embedReduced p).1.2)) := by
      constructor <;> intro h <;>
        exact Prod.ext (Prod.ext (congr_arg (fun c ↦ c.1.2) h)
          (congr_arg (fun c ↦ c.1.1) h)) (congr_arg (fun c ↦ c.2) h)
    have e2 : ((((embedReduced p₀).1.1.2, (embedReduced p₀).1.1.1), (embedReduced p₀).1.2) =
        (((embedReduced p).1.1.2, (embedReduced p).1.1.1), (embedReduced p).1.2)) ↔
        ((embedReduced p₀).1 = (embedReduced p).1) := by
      constructor <;> intro h <;>
        exact Prod.ext (Prod.ext (congr_arg (fun c ↦ c.1.2) h)
          (congr_arg (fun c ↦ c.1.1) h)) (congr_arg (fun c ↦ c.2) h)
    simp only [e1, e2, add_comm]
  simp_rw [hcomm]
  exact sum_matA1_at_reduced α p₀

/-- Linear independence of the stacked rows of `[𝒜₁; 𝒞]` over any field `K` with `6 ≠ 0`
(line 554 of Appendix A). -/
theorem linearIndependent_stacked_rows (n : ℕ) (K : Type*) [Field K] [NeZero (6 : K)] :
    LinearIndependent K (Matrix.fromRows (matA1 (n := n) (R := K)) matC).row := by
  have h2 : (2 : K) ≠ 0 := fun h0 ↦ NeZero.ne (6 : K) (by
    calc (6 : K) = 3 * 2 := by norm_num
      _ = 0 := by rw [h0, mul_zero])
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let α : ReducedSymTriple n → K := fun p ↦ g (Sum.inl p)
  let β : SkewIndex n → K := fun q ↦ g (Sum.inr q)
  have heval : ∀ x y z : Fin n,
      (∑ p : ReducedSymTriple n, α p * matA1 p ((x, y), z)) +
        (∑ q : SkewIndex n, β q * matC q ((x, y), z)) = 0 := by
    intro x y z
    have hc := congr_fun hg ((x, y), z)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_sum_type,
      Matrix.row_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Pi.zero_apply] at hc
    exact hc
  have hβ_diag : ∀ r : Fin n, β (r, ⟨(r, r), le_rfl⟩) = 0 := by
    intro r
    have h := heval r r r
    rw [sum_matA1_diag_eq_zero, sum_matC_eval] at h
    simp only [le_rfl, ↓reduceDIte, ↓reduceIte, zero_add, mul_eq_zero, h2, false_or] at h
    exact h
  have h2idx : ∀ {a b : Fin n} (hab : a < b),
      β (a, ⟨(a, b), le_of_lt hab⟩) = 0 ∧
      α ⟨((a, b), a), Or.inl ⟨hab, rfl⟩⟩ = 0 ∧
      β (b, ⟨(a, a), le_rfl⟩) = 0 ∧
      β (b, ⟨(a, b), le_of_lt hab⟩) = 0 ∧
      α ⟨((a, b), b), Or.inr (Or.inl ⟨hab, rfl⟩)⟩ = 0 ∧
      β (a, ⟨(b, b), le_rfl⟩) = 0 := by
    intro a b hab
    have h1 := heval a a b
    rw [sum_matA1_diag_eq_zero, sum_matC_eval] at h1
    simp only [le_of_lt hab, ↓reduceDIte, ne_of_lt hab, ↓reduceIte, one_mul, zero_add] at h1
    let p₁ : ReducedSymTriple n := ⟨((a, b), a), Or.inl ⟨hab, rfl⟩⟩
    have hp₁ : (embedReduced p₁).1 = ((a, b), a) := by simp [p₁, le_of_lt hab]
    have h2' := heval a b a
    rw [← hp₁, sum_matA1_at_reduced, hp₁, sum_matC_eval] at h2'
    simp only [not_le_of_gt hab, ↓reduceDIte] at h2'
    rw [h1, add_zero] at h2'
    have h3 := heval b a a
    have h3a : (∑ p : ReducedSymTriple n, α p * matA1 p ((b, a), a)) = α p₁ := by
      simpa [hp₁] using sum_matA1_swap_at_reduced α p₁
    rw [h3a, sum_matC_eval] at h3
    simp only [le_rfl, ↓reduceDIte, ↓reduceIte, h2', zero_add, mul_eq_zero, h2, false_or] at h3
    have h4 := heval b b a
    rw [sum_matA1_diag_eq_zero, sum_matC_eval] at h4
    simp only [not_le_of_gt hab, ↓reduceDIte, zero_add] at h4
    let p₂ : ReducedSymTriple n := ⟨((a, b), b), Or.inr (Or.inl ⟨hab, rfl⟩)⟩
    have hp₂ : (embedReduced p₂).1 = ((a, b), b) := by simp [p₂, le_of_lt hab]
    have h5 := heval b a b
    have h5a : (∑ p : ReducedSymTriple n, α p * matA1 p ((b, a), b)) = α p₂ := by
      simpa [hp₂] using sum_matA1_swap_at_reduced α p₂
    rw [h5a, sum_matC_eval] at h5
    simp only [le_of_lt hab, ↓reduceDIte, ne_of_lt hab, ↓reduceIte, one_mul] at h5
    rw [h4, add_zero] at h5
    have h6 := heval a b b
    rw [← hp₂, sum_matA1_at_reduced, hp₂, sum_matC_eval] at h6
    simp only [le_rfl, ↓reduceDIte, ↓reduceIte, h5, zero_add, mul_eq_zero, h2, false_or] at h6
    exact ⟨h1, h2', h3, h4, h5, h6⟩
  have h3idx : ∀ {a b c : Fin n} (hab : a < b) (hbc : b < c),
      β (a, ⟨(b, c), le_of_lt hbc⟩) = 0 ∧
      α ⟨((a, b), c), Or.inr (Or.inr (Or.inl ⟨hab, hbc⟩))⟩ = 0 ∧
      β (b, ⟨(a, c), le_of_lt (lt_trans hab hbc)⟩) = 0 ∧
      α ⟨((b, a), c), Or.inr (Or.inr (Or.inr ⟨hab, hbc⟩))⟩ = 0 ∧
      β (c, ⟨(a, b), le_of_lt hab⟩) = 0 := by
    intro a b c hab hbc
    have hac : a < c := lt_trans hab hbc
    have h1 := heval a c b
    rw [sum_matA1_of_lt_eq_zero α hac hab hbc, sum_matC_eval] at h1
    simp only [not_le_of_gt hbc, ↓reduceDIte, zero_add] at h1
    let p₃ : ReducedSymTriple n := ⟨((a, b), c), Or.inr (Or.inr (Or.inl ⟨hab, hbc⟩))⟩
    have hp₃ : (embedReduced p₃).1 = ((a, b), c) := by simp [p₃, le_of_lt hab]
    have h2' := heval a b c
    rw [← hp₃, sum_matA1_at_reduced, hp₃, sum_matC_eval] at h2'
    simp only [le_of_lt hbc, ↓reduceDIte, ne_of_lt hbc, ↓reduceIte, one_mul] at h2'
    rw [h1, add_zero] at h2'
    have h3 := heval b a c
    have h3a : (∑ p : ReducedSymTriple n, α p * matA1 p ((b, a), c)) = α p₃ := by
      simpa [hp₃] using sum_matA1_swap_at_reduced α p₃
    rw [h3a, sum_matC_eval] at h3
    simp only [le_of_lt hac, ↓reduceDIte, ne_of_lt hac, ↓reduceIte, one_mul, h2', zero_add] at h3
    let p₄ : ReducedSymTriple n := ⟨((b, a), c), Or.inr (Or.inr (Or.inr ⟨hab, hbc⟩))⟩
    have hp₄ : (embedReduced p₄).1 = ((b, c), a) := by
      simp [p₄, not_le_of_gt hab]
    have h4 := heval b c a
    rw [← hp₄, sum_matA1_at_reduced, hp₄, sum_matC_eval] at h4
    simp only [not_le_of_gt hac, ↓reduceDIte, h3, add_zero] at h4
    have h5 := heval c b a
    have h5a : (∑ p : ReducedSymTriple n, α p * matA1 p ((c, b), a)) = α p₄ := by
      simpa [hp₄] using sum_matA1_swap_at_reduced α p₄
    rw [h5a, sum_matC_eval] at h5
    simp only [not_le_of_gt hab, ↓reduceDIte, h4, zero_add] at h5
    exact ⟨h1, h2', h3, h4, h5⟩
  rintro (p | ⟨r, ⟨⟨u, w⟩, huw⟩⟩)
  · rcases p with ⟨⟨⟨i, j⟩, k⟩, ⟨hij, hk⟩ | ⟨hij, hk⟩ | ⟨hij, hjk⟩ | ⟨hji, hik⟩⟩
    · dsimp only at hij hk
      subst hk
      exact (h2idx hij).2.1
    · dsimp only at hij hk
      subst hk
      exact (h2idx hij).2.2.2.2.1
    · exact (h3idx hij hjk).2.1
    · exact (h3idx hji hik).2.2.2.1
  · rcases lt_or_eq_of_le huw with huw' | heq
    · rcases lt_trichotomy r u with hru | rfl | hur
      · exact (h3idx hru huw').1
      · exact (h2idx huw').1
      · rcases lt_trichotomy r w with hrw | rfl | hwr
        · exact (h3idx hur hrw).2.2.1
        · exact (h2idx huw').2.2.2.1
        · exact (h3idx huw' hwr).2.2.2.2
    · dsimp only at heq
      subst heq
      rcases lt_trichotomy r u with hru | rfl | hur
      · exact (h2idx hru).2.2.2.2.2
      · exact hβ_diag r
      · exact (h2idx hur).2.2.1

/-- Full row rank of `[𝒜₁; 𝒞]`:
`rank [𝒜₁; 𝒞] = |ReducedSymTriple n ⊕ SkewIndex n|`. -/
theorem rank_stacked_rows (n : ℕ) (K : Type*) [Field K] [NeZero (6 : K)] :
    (Matrix.fromRows (matA1 (n := n) (R := K)) matC).rank =
      Fintype.card (ReducedSymTriple n ⊕ SkewIndex n) :=
  (linearIndependent_stacked_rows n K).rank_matrix

/-- Appendix A alternative proof:
for any energy-preserving `H : Matrix (Fin n) (Fin n × Fin n) K`, the stacked linear system
`[𝒜₁; 𝒞] v = [𝒜₁ H_vect; 0]` (`\eqref{eq:solve_H_tH}`) is consistent, and `H' := unvectMat v`
satisfies `HasSkewSymmetricBlocks H'`, `IsQuadEquiv H H'`, and `IsEnergyPreserving H'`. -/
theorem appendix_exists_skewSymmetricBlocks_representation
    (n : ℕ) (K : Type*) [Field K] [NeZero (6 : K)]
    (H : Matrix (Fin n) (Fin n × Fin n) K) (hH : IsEnergyPreserving H) :
    ∃ v ∈ LinearMap.range (Matrix.fromRows (matA1 (n := n) (R := K)) matC).mulVecLin,
      ∃ H' : Matrix (Fin n) (Fin n × Fin n) K,
        Matrix.fromRows matA1 matC *ᵥ vectMat H' = v ∧
        v = Sum.elim (matA1 *ᵥ vectMat H) 0 ∧
        HasSkewSymmetricBlocks H' ∧
        IsQuadEquiv H H' ∧
        IsEnergyPreserving H' := by
  have hcyc : IsCyclicSumZero H := hH.isCyclicSumZero
  let rhs : ReducedSymTriple n ⊕ SkewIndex n → K := Sum.elim (matA1 *ᵥ vectMat H) 0
  obtain ⟨u, hu⟩ := (linearIndependent_stacked_rows n K).mulVec_surjective rhs
  let H' : Matrix (Fin n) (Fin n × Fin n) K := unvectMat u
  have hu' : Matrix.fromRows (matA1 (n := n) (R := K)) matC *ᵥ vectMat H' = rhs := by
    simpa [H', vectMat_unvectMat] using hu
  have hA1 : matA1 *ᵥ vectMat H' = matA1 *ᵥ vectMat H := by
    ext p
    have hp := congr_fun hu' (Sum.inl p)
    simpa [rhs] using hp
  have hC : matC *ᵥ vectMat H' = 0 := by
    ext s
    have hs := congr_fun hu' (Sum.inr s)
    simpa [rhs] using hs
  have hskew : HasSkewSymmetricBlocks H' :=
    hasSkewSymmetricBlocks_iff_matC_mulVec.mpr hC
  have hcyc' : IsCyclicSumZero H' := hskew.isCyclicSumZero
  have hequiv : IsQuadEquiv H H' :=
    (isQuadEquiv_iff_matA1_mulVec hcyc hcyc').mpr hA1.symm
  exact ⟨rhs, ⟨u, hu⟩, H', hu', rfl, hskew, hequiv, hskew.isEnergyPreserving⟩

end FullRowRankAndExistence

end Papers.arxiv_2503_10824
