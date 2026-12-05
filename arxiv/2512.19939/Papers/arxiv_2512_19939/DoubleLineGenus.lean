/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rayan Ibrahim, Allison H. Moore, "Methods
   for Analyzing RNA Pseudoknots via Chord Diagrams and Intersection Graphs", arXiv:2512.19939
   (v1), https://arxiv.org/abs/2512.19939v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_19939.SecondaryStructures

import PaperLib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-!
# Double-Line Genus Formula and Six-Motif Secondary Structure Witness

Formalization of the general double-line closed-loop genus formula $g = (P - L)/2$
(`Modeling_RNA_arxiv1.tex` line 178) for arbitrary `D : PartialMatching n b` with `[NeZero n]`,
plus a 25-base, 6-chord crossingless witness realizing all six motifs of Section 2.3 and
Figure 4 under standard Lean axioms.

## Main declarations

- Part A (`[NeZero n]`, `D : TauCeti.PartialMatching n b`):
  `one_le_orbitCount_finRotate_mul`, `two_mul_genus_add_orbitCount_finRotate_mul`,
  `two_dvd_sub_orbitCount_finRotate_mul`, `genus_eq_doubleLine_formula`.
- Part B (Section 2.3, Figure 4): `motifGalleryDiagram`, `motifGalleryDiagram_arcs`,
  `isCrossingless_motifGalleryDiagram`, `isDanglingEnd_motifGalleryDiagram_0`,
  `isDanglingEnd_motifGalleryDiagram_24`,
  `isExteriorLoopBase_and_not_dangling_motifGalleryDiagram_17`,
  `isMultiloopBase_motifGalleryDiagram_2`, `isBulgeBase_motifGalleryDiagram_4`,
  `isHairpinBase_motifGalleryDiagram_6`, `isInteriorLoopBase_motifGalleryDiagram_19`.

## Source correspondence

`Modeling_RNA_arxiv1.tex` (`arXiv:2512.19939v1`): Section 2.1
(line 178) for Part A; Section 2.3 for Part B.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_19939

open Equiv Finset Matrix SimpleGraph TauCeti

/-! ### First-return permutation and orbit-count invariance -/

section FirstReturn

private noncomputable def firstHit {α : Type*} (σ : Perm α) (p : α → Prop) [DecidablePred p]
    (hreach : ∀ x : α, ∃ k : ℕ, 0 < k ∧ p ((σ ^ k) x)) (z : α) : {x : α // p x} :=
  if hz : p z then ⟨z, hz⟩
  else ⟨(σ ^ Nat.find (hreach z)) z, (Nat.find_spec (hreach z)).2⟩

private noncomputable def firstReturnFun {α : Type*} (σ : Perm α) (p : α → Prop)
    [DecidablePred p] (hreach : ∀ x : α, ∃ k : ℕ, 0 < k ∧ p ((σ ^ k) x))
    (x : {x : α // p x}) : {x : α // p x} :=
  ⟨(σ ^ Nat.find (hreach x.1)) x.1, (Nat.find_spec (hreach x.1)).2⟩

private theorem find_hreach_eq_one {α : Type*} (σ : Perm α) (p : α → Prop) [DecidablePred p]
    (hreach : ∀ x : α, ∃ k : ℕ, 0 < k ∧ p ((σ ^ k) x)) {z : α} (hσ : p (σ z)) :
    Nat.find (hreach z) = 1 :=
  le_antisymm (Nat.find_le ⟨Nat.one_pos, by simpa using hσ⟩) (Nat.find_spec (hreach z)).1

private theorem find_hreach_eq_succ {α : Type*} (σ : Perm α) (p : α → Prop) [DecidablePred p]
    (hreach : ∀ x : α, ∃ k : ℕ, 0 < k ∧ p ((σ ^ k) x)) {z : α} (hσ : ¬ p (σ z)) :
    Nat.find (hreach z) = Nat.find (hreach (σ z)) + 1 := by
  set k := Nat.find (hreach (σ z))
  have hk_spec := Nat.find_spec (hreach (σ z))
  have hle : Nat.find (hreach z) ≤ k + 1 :=
    Nat.find_le ⟨Nat.succ_pos k, by simpa [pow_succ, Perm.mul_apply] using hk_spec.2⟩
  have hm_spec := Nat.find_spec (hreach z)
  have hge : k + 1 ≤ Nat.find (hreach z) := by
    rcases Nat.eq_zero_or_pos (Nat.find (hreach z)) with h0 | hm_pos
    · exact absurd h0 hm_spec.1.ne'
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
      have hj_pos : 0 < j := by
        rcases Nat.eq_zero_or_pos j with rfl | hjp
        · exfalso; have hp1 := hm_spec.2; rw [hj, pow_one] at hp1; exact hσ hp1
        · exact hjp
      have hkj : k ≤ j := Nat.find_le ⟨hj_pos, by
        have hp := hm_spec.2; rw [hj, pow_succ, Perm.mul_apply] at hp; exact hp⟩
      omega
  omega

private theorem firstHit_apply_of_not {α : Type*} (σ : Perm α) (p : α → Prop) [DecidablePred p]
    (hreach : ∀ x : α, ∃ k : ℕ, 0 < k ∧ p ((σ ^ k) x)) {z : α} (hz : ¬ p z) :
    firstHit σ p hreach z = firstHit σ p hreach (σ z) := by
  simp only [firstHit, hz, ↓reduceDIte]
  by_cases hσ : p (σ z)
  · simp only [hσ, ↓reduceDIte, find_hreach_eq_one σ p hreach hσ, pow_one]
  · simp only [hσ, ↓reduceDIte, find_hreach_eq_succ σ p hreach hσ, pow_succ, Perm.mul_apply]

private theorem firstReturnFun_eq_firstHit_apply {α : Type*} (σ : Perm α) (p : α → Prop)
    [DecidablePred p] (hreach : ∀ x : α, ∃ k : ℕ, 0 < k ∧ p ((σ ^ k) x))
    (x : {x : α // p x}) :
    firstReturnFun σ p hreach x = firstHit σ p hreach (σ x.1) := by
  simp only [firstReturnFun, firstHit]
  by_cases hσ : p (σ x.1)
  · simp only [hσ, ↓reduceDIte, find_hreach_eq_one σ p hreach hσ, pow_one]
  · simp only [hσ, ↓reduceDIte, find_hreach_eq_succ σ p hreach hσ, pow_succ, Perm.mul_apply]

private theorem firstReturnFun_injective {α : Type*} (σ : Perm α) (p : α → Prop)
    [DecidablePred p] (hreach : ∀ x : α, ∃ k : ℕ, 0 < k ∧ p ((σ ^ k) x)) :
    Function.Injective (firstReturnFun σ p hreach) := by
  have aux : ∀ x y : {x : α // p x},
      firstReturnFun σ p hreach x = firstReturnFun σ p hreach y →
      Nat.find (hreach x.1) ≤ Nat.find (hreach y.1) → x = y := by
    intro x y heq hmn
    set m := Nat.find (hreach x.1); set n := Nat.find (hreach y.1)
    have hm_pos : 0 < m := (Nat.find_spec (hreach x.1)).1
    have hval : (σ ^ m) x.1 = (σ ^ n) y.1 := congrArg Subtype.val heq
    rw [show n = m + (n - m) by omega, pow_add, Perm.mul_apply] at hval
    have hxy : x.1 = (σ ^ (n - m)) y.1 := (σ ^ m).injective hval
    rcases Nat.eq_zero_or_pos (n - m) with h0 | hpos
    · rw [h0, pow_zero, Perm.one_apply] at hxy; exact Subtype.ext hxy
    · exact absurd ⟨hpos, hxy ▸ x.2⟩ (Nat.find_min (hreach y.1) (by omega))
  intro x y heq
  rcases le_total (Nat.find (hreach x.1)) (Nat.find (hreach y.1)) with h | h
  · exact aux x y heq h
  · exact (aux y x heq.symm h).symm

private noncomputable def firstReturnPerm {α : Type*} [Finite α] (σ : Perm α) (p : α → Prop)
    [DecidablePred p] (hreach : ∀ x : α, ∃ k : ℕ, 0 < k ∧ p ((σ ^ k) x)) :
    Perm {x : α // p x} :=
  Equiv.ofBijective (firstReturnFun σ p hreach)
    ((Finite.injective_iff_bijective).mp (firstReturnFun_injective σ p hreach))

private theorem orbitCount_firstReturn {α : Type*} [Finite α] (σ : Perm α) (p : α → Prop)
    [DecidablePred p] (hreach : ∀ x : α, ∃ k : ℕ, 0 < k ∧ p ((σ ^ k) x)) :
    TauCeti.orbitCount (firstReturnPerm σ p hreach) = TauCeti.orbitCount σ := by
  let σ' := firstReturnPerm σ p hreach
  have hup : ∀ x : {x : α // p x}, σ.SameCycle x.1 (σ' x).1 := fun x ↦
    ⟨(Nat.find (hreach x.1) : ℤ), by simp [σ', firstReturnPerm, firstReturnFun]⟩
  have hhit : ∀ z : α, σ'.SameCycle (firstHit σ p hreach z) (firstHit σ p hreach (σ z)) := by
    intro z
    by_cases hz : p z
    · have h1 : firstHit σ p hreach z = ⟨z, hz⟩ := by simp [firstHit, hz]
      have h2 : firstHit σ p hreach (σ z) = σ' ⟨z, hz⟩ :=
        (firstReturnFun_eq_firstHit_apply σ p hreach ⟨z, hz⟩).symm
      rw [h1, h2]; exact ⟨1, by simp⟩
    · rw [firstHit_apply_of_not σ p hreach hz]
  have hback : ∀ z : α, σ.SameCycle (firstHit σ p hreach z).1 z := fun z ↦ by
    by_cases hz : p z
    · simp only [firstHit, hz, ↓reduceDIte]; exact Perm.SameCycle.refl σ z
    · refine Perm.SameCycle.symm ⟨(Nat.find (hreach z) : ℤ), ?_⟩; simp [firstHit, hz]
  let e : Quotient (Perm.SameCycle.setoid σ') ≃ Quotient (Perm.SameCycle.setoid σ) :=
    { toFun := Quotient.map Subtype.val fun _ _ h ↦ h.map_of_forall_sameCycle_apply hup
      invFun := Quotient.lift (fun z ↦ Quotient.mk _ (firstHit σ p hreach z))
        fun _ _ h ↦ Quotient.sound (h.map_of_forall_sameCycle_apply hhit)
      left_inv := fun q ↦ Quotient.inductionOn q fun x ↦ by simp [firstHit, x.2]
      right_inv := fun q ↦ Quotient.inductionOn q fun z ↦ Quotient.sound (hback z) }
  rw [TauCeti.orbitCount_def, TauCeti.orbitCount_def]; exact Nat.card_congr e

end FirstReturn

/-! ### Five-block bijection and `ZMod 2` crossing-indicator identities -/

section FiveBlockAndZMod2

private theorem val_finRotate {m : ℕ} [NeZero m] (i : Fin m) :
    (finRotate m i).1 = if i.1 + 1 < m then i.1 + 1 else 0 := by
  rcases m with _ | k
  · exact absurd rfl (NeZero.ne 0)
  · rw [coe_finRotate]
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp i.isLt) with h | h
    · rw [ite_eq_left_iff.mpr fun hn ↦ (hn (Fin.ext h)).elim,
        ite_eq_right_iff.mpr fun hlt ↦ by omega]
    · have hi : i ≠ Fin.last k :=
        fun e ↦ by have hv := congrArg Fin.val e; rw [Fin.val_last] at hv; omega
      rw [ite_eq_right_iff.mpr fun hp ↦ (hi hp).elim,
        ite_eq_left_iff.mpr fun hn ↦ (hn (Nat.succ_lt_succ h)).elim]

private def fiveBlockFwd (ℓ₁ ℓ₂ r₁ r₂ x : ℕ) : ℕ :=
  if x < ℓ₁ then x
  else if r₁ < x ∧ x < r₂ then x - r₁ - 1 + ℓ₁
  else if ℓ₂ < x ∧ x < r₁ then x - ℓ₂ - 1 + ℓ₁ + (r₂ - r₁ - 1)
  else if ℓ₁ < x ∧ x < ℓ₂ then x + r₂ - ℓ₂ - 3
  else x - 4

private def fiveBlockInv (ℓ₁ ℓ₂ r₁ r₂ y : ℕ) : ℕ :=
  if y < ℓ₁ then y
  else if y < ℓ₁ + (r₂ - r₁ - 1) then y - ℓ₁ + r₁ + 1
  else if y < ℓ₁ + (r₂ - ℓ₂ - 2) then y - (ℓ₁ + (r₂ - r₁ - 1)) + ℓ₂ + 1
  else if y < r₂ - 3 then y + ℓ₂ + 3 - r₂
  else y + 4

private theorem fiveBlockFwd_lt {n ℓ₁ ℓ₂ r₁ r₂ x : ℕ} (h12 : ℓ₁ < ℓ₂) (h23 : ℓ₂ < r₁)
    (h34 : r₁ < r₂) (h4n : r₂ < n) (hx : x < n) (hx1 : x ≠ ℓ₁) (hx2 : x ≠ ℓ₂)
    (hx3 : x ≠ r₁) (hx4 : x ≠ r₂) : fiveBlockFwd ℓ₁ ℓ₂ r₁ r₂ x < n - 4 := by
  dsimp only [fiveBlockFwd]; split_ifs <;> omega

private theorem fiveBlockInv_spec {n ℓ₁ ℓ₂ r₁ r₂ y : ℕ} (h12 : ℓ₁ < ℓ₂) (h23 : ℓ₂ < r₁)
    (h34 : r₁ < r₂) (h4n : r₂ < n) (hy : y < n - 4) :
    let x := fiveBlockInv ℓ₁ ℓ₂ r₁ r₂ y; x < n ∧ x ≠ ℓ₁ ∧ x ≠ ℓ₂ ∧ x ≠ r₁ ∧ x ≠ r₂ := by
  dsimp only [fiveBlockInv]; split_ifs <;> omega

private theorem fiveBlockInv_fwd {ℓ₁ ℓ₂ r₁ r₂ x : ℕ} (h12 : ℓ₁ < ℓ₂) (h23 : ℓ₂ < r₁)
    (h34 : r₁ < r₂) (hx1 : x ≠ ℓ₁) (hx2 : x ≠ ℓ₂) (hx3 : x ≠ r₁) (hx4 : x ≠ r₂) :
    fiveBlockInv ℓ₁ ℓ₂ r₁ r₂ (fiveBlockFwd ℓ₁ ℓ₂ r₁ r₂ x) = x := by
  dsimp only [fiveBlockFwd, fiveBlockInv]; split_ifs <;> omega

private theorem fiveBlockFwd_inv {ℓ₁ ℓ₂ r₁ r₂ y : ℕ} (h12 : ℓ₁ < ℓ₂) (h23 : ℓ₂ < r₁)
    (h34 : r₁ < r₂) : fiveBlockFwd ℓ₁ ℓ₂ r₁ r₂ (fiveBlockInv ℓ₁ ℓ₂ r₁ r₂ y) = y := by
  dsimp only [fiveBlockFwd, fiveBlockInv]; split_ifs <;> omega

private def fiveBlockEquiv {n : ℕ} (ℓ₁ ℓ₂ r₁ r₂ : Fin n)
    (h12 : ℓ₁ < ℓ₂) (h23 : ℓ₂ < r₁) (h34 : r₁ < r₂) :
    {x : Fin n // x ≠ ℓ₁ ∧ x ≠ r₁ ∧ x ≠ ℓ₂ ∧ x ≠ r₂} ≃ Fin (n - 4) where
  toFun x := ⟨fiveBlockFwd ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 x.1.1,
    fiveBlockFwd_lt (Fin.lt_def.mp h12) (Fin.lt_def.mp h23) (Fin.lt_def.mp h34) r₂.isLt x.1.isLt
      (Fin.val_ne_of_ne x.2.1) (Fin.val_ne_of_ne x.2.2.2.1)
      (Fin.val_ne_of_ne x.2.2.1) (Fin.val_ne_of_ne x.2.2.2.2)⟩
  invFun y :=
    have hsp := fiveBlockInv_spec (Fin.lt_def.mp h12) (Fin.lt_def.mp h23)
      (Fin.lt_def.mp h34) r₂.isLt y.isLt
    ⟨⟨fiveBlockInv ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 y.1, hsp.1⟩,
      Fin.ne_of_val_ne hsp.2.1, Fin.ne_of_val_ne hsp.2.2.2.1,
      Fin.ne_of_val_ne hsp.2.2.1, Fin.ne_of_val_ne hsp.2.2.2.2⟩
  left_inv x := Subtype.ext (Fin.ext (fiveBlockInv_fwd (Fin.lt_def.mp h12) (Fin.lt_def.mp h23)
    (Fin.lt_def.mp h34) (Fin.val_ne_of_ne x.2.1)
    (Fin.val_ne_of_ne x.2.2.2.1) (Fin.val_ne_of_ne x.2.2.1) (Fin.val_ne_of_ne x.2.2.2.2)))
  right_inv _ := Fin.ext (fiveBlockFwd_inv (Fin.lt_def.mp h12) (Fin.lt_def.mp h23)
    (Fin.lt_def.mp h34))

private theorem fiveBlockEquiv_val {n : ℕ} (ℓ₁ ℓ₂ r₁ r₂ : Fin n) (h12 : ℓ₁ < ℓ₂)
    (h23 : ℓ₂ < r₁) (h34 : r₁ < r₂) (x : {x : Fin n // x ≠ ℓ₁ ∧ x ≠ r₁ ∧ x ≠ ℓ₂ ∧ x ≠ r₂}) :
    (fiveBlockEquiv ℓ₁ ℓ₂ r₁ r₂ h12 h23 h34 x).1 = fiveBlockFwd ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 x.1.1 := rfl

private theorem fiveBlockEquiv_symm_val {n : ℕ} (ℓ₁ ℓ₂ r₁ r₂ : Fin n) (h12 : ℓ₁ < ℓ₂)
    (h23 : ℓ₂ < r₁) (h34 : r₁ < r₂) (y : Fin (n - 4)) :
    ((fiveBlockEquiv ℓ₁ ℓ₂ r₁ r₂ h12 h23 h34).symm y).1.1 =
      fiveBlockInv ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 y.1 := rfl

private theorem fiveBlockFwd_succ {ℓ₁ ℓ₂ r₁ r₂ x : ℕ}
    (h12 : ℓ₁ < ℓ₂) (h23 : ℓ₂ < r₁) (h34 : r₁ < r₂)
    (hx1 : x ≠ ℓ₁) (hx2 : x ≠ ℓ₂) (hx3 : x ≠ r₁) (hx4 : x ≠ r₂)
    (hs1 : x + 1 ≠ ℓ₁) (hs2 : x + 1 ≠ ℓ₂) (hs3 : x + 1 ≠ r₁) (hs4 : x + 1 ≠ r₂) :
    fiveBlockFwd ℓ₁ ℓ₂ r₁ r₂ (x + 1) = fiveBlockFwd ℓ₁ ℓ₂ r₁ r₂ x + 1 := by
  dsimp only [fiveBlockFwd]; split_ifs <;> omega

private def blockIdxNat (ℓ₁ ℓ₂ r₁ r₂ x : ℕ) : ℕ :=
  if x < ℓ₁ then 0 else if x < ℓ₂ then 1 else if x < r₁ then 2 else if x < r₂ then 3 else 4

private def perm5Nat (k : ℕ) : ℕ :=
  if k = 1 then 3 else if k = 3 then 1 else k

private def indZ2 (P : Prop) [Decidable P] : ZMod 2 := if P then 1 else 0

private theorem indZ2_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    indZ2 P = indZ2 Q := by simp only [indZ2, h]

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl

private theorem zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  fin_cases a <;> fin_cases b <;> rfl

private theorem indZ2_interval_eq_add {n : ℕ} {a b x : Fin n} (hab : a < b)
    (hxa : x ≠ a) (hxb : x ≠ b) :
    indZ2 (a < x ∧ x < b) = indZ2 (x < a) + indZ2 (x < b) := by
  simp only [indZ2]
  rcases lt_or_gt_of_ne hxa with h1 | h1 <;> rcases lt_or_gt_of_ne hxb with h2 | h2
  · simp [h1, h2, lt_asymm h1, zmod2_add_self]
  · exact absurd (h1.trans (hab.trans h2)) (lt_irrefl x)
  · simp [h1, h2, lt_asymm h1]
  · simp [h1, lt_asymm h1, lt_asymm h2]

private theorem indZ2_areCrossing_of_lt {n : ℕ} {x₁ x₂ y₁ y₂ : Fin n}
    (hx : x₁ < x₂) (hy : y₁ < y₂) (h11 : x₁ ≠ y₁) (_ : x₁ ≠ y₂)
    (h21 : x₂ ≠ y₁) (h22 : x₂ ≠ y₂) :
    indZ2 (AreCrossing (x₁, x₂) (y₁, y₂)) =
      indZ2 (x₁ < y₁) + indZ2 (x₂ < y₁) + indZ2 (x₁ < y₂) + indZ2 (x₂ < y₂) := by
  have hx' := Fin.lt_def.mp hx; have hy' := Fin.lt_def.mp hy
  have h11' := Fin.val_ne_of_ne h11
  have h21' := Fin.val_ne_of_ne h21; have h22' := Fin.val_ne_of_ne h22
  have flip : ∀ {a b : ℕ}, a ≠ b → (b < a ↔ ¬ a < b) := fun h ↦
    ⟨fun hba hab ↦ lt_asymm hab hba, fun nab ↦ (lt_or_gt_of_ne h).resolve_left nab⟩
  have hcr : AreCrossing (x₁, x₂) (y₁, y₂) ↔
      (x₁.1 < y₁.1 ∧ ¬ x₂.1 < y₁.1 ∧ x₂.1 < y₂.1) ∨
      (¬ x₁.1 < y₁.1 ∧ x₁.1 < y₂.1 ∧ ¬ x₂.1 < y₂.1) := by
    simp only [areCrossing_def, Fin.lt_def, flip h21', flip h11', flip h22']
  rw [indZ2_congr hcr, indZ2_congr (@Fin.lt_def _ x₁ y₁), indZ2_congr (@Fin.lt_def _ x₂ y₁),
    indZ2_congr (@Fin.lt_def _ x₁ y₂), indZ2_congr (@Fin.lt_def _ x₂ y₂)]
  dsimp only [indZ2]
  by_cases a11 : x₁.1 < y₁.1 <;> by_cases a21 : x₂.1 < y₁.1 <;>
    by_cases a12 : x₁.1 < y₂.1 <;> by_cases a22 : x₂.1 < y₂.1
  all_goals first | omega | (split_ifs <;> tauto)

private theorem indZ2_areCrossing_minmax {n : ℕ} {x₁ x₂ y₁ y₂ : Fin n}
    (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) (h11 : x₁ ≠ y₁) (h12 : x₁ ≠ y₂)
    (h21 : x₂ ≠ y₁) (h22 : x₂ ≠ y₂) :
    indZ2 (AreCrossing (min x₁ x₂, max x₁ x₂) (min y₁ y₂, max y₁ y₂)) =
      indZ2 (x₁ < y₁) + indZ2 (x₂ < y₁) + indZ2 (x₁ < y₂) + indZ2 (x₂ < y₂) := by
  rcases lt_or_gt_of_ne hx with hx | hx <;> rcases lt_or_gt_of_ne hy with hy | hy <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, hx.le, hy.le]
  · exact indZ2_areCrossing_of_lt hx hy h11 h12 h21 h22
  · rw [indZ2_areCrossing_of_lt hx hy h12 h11 h22 h21]; ring
  · rw [indZ2_areCrossing_of_lt hx hy h21 h22 h11 h12]; ring
  · rw [indZ2_areCrossing_of_lt hx hy h22 h21 h12 h11]; ring

private theorem blockIdxNat_cases {n : ℕ} {ℓ₁ ℓ₂ r₁ r₂ : Fin n}
    (h12 : ℓ₁ < ℓ₂) (h23 : ℓ₂ < r₁) (h34 : r₁ < r₂)
    (x : {x : Fin n // x ≠ ℓ₁ ∧ x ≠ r₁ ∧ x ≠ ℓ₂ ∧ x ≠ r₂}) :
    (blockIdxNat ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 x.1.1 = 0 ∧ x.1.1 < ℓ₁.1 ∧
      fiveBlockFwd ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 x.1.1 = x.1.1) ∨
    (blockIdxNat ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 x.1.1 = 1 ∧ ℓ₁.1 < x.1.1 ∧ x.1.1 < ℓ₂.1 ∧
      fiveBlockFwd ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 x.1.1 = x.1.1 + r₂.1 - ℓ₂.1 - 3) ∨
    (blockIdxNat ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 x.1.1 = 2 ∧ ℓ₂.1 < x.1.1 ∧ x.1.1 < r₁.1 ∧
      fiveBlockFwd ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 x.1.1 =
        x.1.1 - ℓ₂.1 - 1 + ℓ₁.1 + (r₂.1 - r₁.1 - 1)) ∨
    (blockIdxNat ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 x.1.1 = 3 ∧ r₁.1 < x.1.1 ∧ x.1.1 < r₂.1 ∧
      fiveBlockFwd ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 x.1.1 = x.1.1 - r₁.1 - 1 + ℓ₁.1) ∨
    (blockIdxNat ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 x.1.1 = 4 ∧ r₂.1 < x.1.1 ∧
      fiveBlockFwd ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 x.1.1 = x.1.1 - 4) := by
  have h12' := Fin.lt_def.mp h12; have h23' := Fin.lt_def.mp h23; have h34' := Fin.lt_def.mp h34
  have hx1 := Fin.val_ne_of_ne x.2.1; have hx2 := Fin.val_ne_of_ne x.2.2.2.1
  have hx3 := Fin.val_ne_of_ne x.2.2.1; have hx4 := Fin.val_ne_of_ne x.2.2.2.2
  dsimp only [blockIdxNat, fiveBlockFwd]
  by_cases c1 : x.1.1 < ℓ₁.1
  · exact Or.inl ⟨by split_ifs; rfl, c1, by split_ifs; rfl⟩
  · by_cases c2 : x.1.1 < ℓ₂.1
    · exact Or.inr (Or.inl ⟨by split_ifs; rfl, lt_of_le_of_ne (Nat.not_lt.mp c1) hx1.symm,
        c2, by split_ifs <;> first | rfl | omega⟩)
    · by_cases c3 : x.1.1 < r₁.1
      · exact Or.inr (Or.inr (Or.inl ⟨by split_ifs; rfl,
          lt_of_le_of_ne (Nat.not_lt.mp c2) hx2.symm, c3,
          by split_ifs <;> first | rfl | omega⟩))
      · by_cases c4 : x.1.1 < r₂.1
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by split_ifs; rfl,
            lt_of_le_of_ne (Nat.not_lt.mp c3) hx3.symm, c4,
            by split_ifs <;> first | rfl | omega⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by split_ifs; rfl,
            lt_of_le_of_ne (Nat.not_lt.mp c4) hx4.symm,
            by split_ifs <;> first | rfl | omega⟩)))

private theorem blockIdxNat_lt_iff {n : ℕ} {ℓ₁ ℓ₂ r₁ r₂ : Fin n}
    (h12 : ℓ₁ < ℓ₂) (h23 : ℓ₂ < r₁) (h34 : r₁ < r₂)
    {p q : {x : Fin n // x ≠ ℓ₁ ∧ x ≠ r₁ ∧ x ≠ ℓ₂ ∧ x ≠ r₂}}
    (hne_blk : blockIdxNat ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 p.1.1 ≠
      blockIdxNat ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 q.1.1) :
    p.1 < q.1 ↔
      blockIdxNat ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 p.1.1 < blockIdxNat ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 q.1.1 := by
  rw [Fin.lt_def]; have h12' := Fin.lt_def.mp h12
  have h23' := Fin.lt_def.mp h23; have h34' := Fin.lt_def.mp h34
  rcases blockIdxNat_cases h12 h23 h34 p with ⟨hkp, hp1, _⟩ | ⟨hkp, hp1, hp2, _⟩ |
    ⟨hkp, hp1, hp2, _⟩ | ⟨hkp, hp1, hp2, _⟩ | ⟨hkp, hp1, _⟩ <;>
  rcases blockIdxNat_cases h12 h23 h34 q with ⟨hkq, hq1, _⟩ | ⟨hkq, hq1, hq2, _⟩ |
    ⟨hkq, hq1, hq2, _⟩ | ⟨hkq, hq1, hq2, _⟩ | ⟨hkq, hq1, _⟩ <;>
  omega

private theorem fiveBlockEquiv_lt_iff_same_block {n : ℕ} {ℓ₁ ℓ₂ r₁ r₂ : Fin n}
    (h12 : ℓ₁ < ℓ₂) (h23 : ℓ₂ < r₁) (h34 : r₁ < r₂)
    {p q : {x : Fin n // x ≠ ℓ₁ ∧ x ≠ r₁ ∧ x ≠ ℓ₂ ∧ x ≠ r₂}}
    (heq_blk : blockIdxNat ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 p.1.1 =
      blockIdxNat ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 q.1.1) :
    fiveBlockEquiv ℓ₁ ℓ₂ r₁ r₂ h12 h23 h34 p < fiveBlockEquiv ℓ₁ ℓ₂ r₁ r₂ h12 h23 h34 q ↔
      p.1 < q.1 := by
  rw [Fin.lt_def, fiveBlockEquiv_val, fiveBlockEquiv_val, Fin.lt_def]
  have h12' := Fin.lt_def.mp h12; have h23' := Fin.lt_def.mp h23; have h34' := Fin.lt_def.mp h34
  rcases blockIdxNat_cases h12 h23 h34 p with ⟨hkp, hp1, hfp⟩ | ⟨hkp, hp1, hp2, hfp⟩ |
    ⟨hkp, hp1, hp2, hfp⟩ | ⟨hkp, hp1, hp2, hfp⟩ | ⟨hkp, hp1, hfp⟩ <;>
  rcases blockIdxNat_cases h12 h23 h34 q with ⟨hkq, hq1, hfq⟩ | ⟨hkq, hq1, hq2, hfq⟩ |
    ⟨hkq, hq1, hq2, hfq⟩ | ⟨hkq, hq1, hq2, hfq⟩ | ⟨hkq, hq1, hfq⟩ <;>
  omega

private def perm5Fin : ℕ → Fin 5
  | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 1 | _ => 4

private def fiveBlockBand (ℓ₁ ℓ₂ r₁ r₂ n : ℕ) : Fin 5 → ℕ × ℕ
  | 0 => (0, ℓ₁)
  | 1 => (ℓ₁, ℓ₁ + (r₂ - (r₁ + 1)))
  | 2 => (ℓ₁ + (r₂ - (r₁ + 1)), ℓ₁ + (r₂ - (ℓ₂ + 2)))
  | 3 => (ℓ₁ + (r₂ - (ℓ₂ + 2)), r₂ - 3)
  | 4 => (r₂ - 3, n)

private theorem fiveBlockBand_mono {ℓ₁ ℓ₂ r₁ r₂ n : ℕ}
    (h12 : ℓ₁ < ℓ₂) (h23 : ℓ₂ < r₁) (h34 : r₁ < r₂) {i j : Fin 5} (hij : i < j) :
    (fiveBlockBand ℓ₁ ℓ₂ r₁ r₂ n i).2 ≤ (fiveBlockBand ℓ₁ ℓ₂ r₁ r₂ n j).1 := by
  have hle1 : r₁ + 1 ≤ r₂ := h34
  have hle2 : ℓ₂ + 2 ≤ r₂ := by omega
  have hle3 : 3 ≤ r₂ := by omega
  fin_cases i <;> fin_cases j <;>
    first | exact absurd hij (by decide) | (dsimp only [fiveBlockBand]; zify; omega)

private theorem fiveBlockFwd_mem_band {n : ℕ} {ℓ₁ ℓ₂ r₁ r₂ : Fin n}
    (h12 : ℓ₁ < ℓ₂) (h23 : ℓ₂ < r₁) (h34 : r₁ < r₂)
    (x : {x : Fin n // x ≠ ℓ₁ ∧ x ≠ r₁ ∧ x ≠ ℓ₂ ∧ x ≠ r₂}) :
    let k := perm5Fin (blockIdxNat ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 x.1.1)
    k.1 = perm5Nat (blockIdxNat ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 x.1.1) ∧
      (fiveBlockBand ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 n k).1 ≤ fiveBlockFwd ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 x.1.1 ∧
      fiveBlockFwd ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 x.1.1 < (fiveBlockBand ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 n k).2 := by
  have h12' := Fin.lt_def.mp h12; have h23' := Fin.lt_def.mp h23
  have h34' := Fin.lt_def.mp h34; have hxn := x.1.isLt
  have hle1 : r₁.1 + 1 ≤ r₂.1 := h34'; have hle2 : ℓ₂.1 + 2 ≤ r₂.1 := by omega
  have hle3 : 3 ≤ r₂.1 := by omega
  rcases blockIdxNat_cases h12 h23 h34 x with ⟨hk, hx1, hf⟩ | ⟨hk, hx1, hx2, hf⟩ |
    ⟨hk, hx1, hx2, hf⟩ | ⟨hk, hx1, hx2, hf⟩ | ⟨hk, hx1, hf⟩
  · dsimp only; rw [hk, hf]; dsimp only [perm5Fin, fiveBlockBand]; exact ⟨rfl, Nat.zero_le _, hx1⟩
  · have hle4 : ℓ₂.1 + 3 ≤ x.1.1 + r₂.1 := by omega
    dsimp only; rw [hk, hf, Nat.sub_sub]; dsimp only [perm5Fin, fiveBlockBand]
    exact ⟨rfl, by zify; omega, by zify; omega⟩
  · have hle4 : ℓ₂.1 + 1 ≤ x.1.1 := hx1
    dsimp only; rw [hk, hf]; simp only [Nat.sub_sub]; dsimp only [perm5Fin, fiveBlockBand]
    exact ⟨rfl, by zify; omega, by zify; omega⟩
  · have hle4 : r₁.1 + 1 ≤ x.1.1 := hx1
    dsimp only; rw [hk, hf, Nat.sub_sub]; dsimp only [perm5Fin, fiveBlockBand]
    exact ⟨rfl, by zify; omega, by zify; omega⟩
  · have hle4 : 4 ≤ x.1.1 := by omega
    dsimp only; rw [hk, hf]; dsimp only [perm5Fin, fiveBlockBand]
    exact ⟨rfl, by zify; omega, by zify; omega⟩

private theorem fiveBlockEquiv_lt_iff_ne_block {n : ℕ} {ℓ₁ ℓ₂ r₁ r₂ : Fin n}
    (h12 : ℓ₁ < ℓ₂) (h23 : ℓ₂ < r₁) (h34 : r₁ < r₂)
    {p q : {x : Fin n // x ≠ ℓ₁ ∧ x ≠ r₁ ∧ x ≠ ℓ₂ ∧ x ≠ r₂}}
    (hne_blk : blockIdxNat ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 p.1.1 ≠
      blockIdxNat ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 q.1.1) :
    fiveBlockEquiv ℓ₁ ℓ₂ r₁ r₂ h12 h23 h34 p < fiveBlockEquiv ℓ₁ ℓ₂ r₁ r₂ h12 h23 h34 q ↔
      perm5Nat (blockIdxNat ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 p.1.1) <
        perm5Nat (blockIdxNat ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 q.1.1) := by
  rw [Fin.lt_def, fiveBlockEquiv_val, fiveBlockEquiv_val]
  have h12' := Fin.lt_def.mp h12; have h23' := Fin.lt_def.mp h23; have h34' := Fin.lt_def.mp h34
  obtain ⟨hkp_eq, hp_lo, hp_hi⟩ := fiveBlockFwd_mem_band h12 h23 h34 p
  obtain ⟨hkq_eq, hq_lo, hq_hi⟩ := fiveBlockFwd_mem_band h12 h23 h34 q
  set kp := perm5Fin (blockIdxNat ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 p.1.1)
  set kq := perm5Fin (blockIdxNat ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 q.1.1)
  rw [← hkp_eq, ← hkq_eq, ← Fin.lt_def]
  have hne_k : kp ≠ kq := fun h ↦ by
    have h1 := hkp_eq.symm.trans ((congrArg Fin.val h).trans hkq_eq)
    dsimp only [perm5Nat] at h1; split_ifs at h1 <;> omega
  rcases lt_or_gt_of_ne hne_k with hlt | hlt
  · exact ⟨fun _ ↦ hlt,
      fun _ ↦ (hp_hi.trans_le (fiveBlockBand_mono (n := n) h12' h23' h34' hlt)).trans_le hq_lo⟩
  · exact ⟨fun hfpq ↦ absurd
      ((hq_hi.trans_le (fiveBlockBand_mono (n := n) h12' h23' h34' hlt)).trans_le hp_lo)
      (not_lt.mpr hfpq.le), fun h ↦ absurd h (not_lt.mpr hlt.le)⟩

private theorem indZ2_fiveBlockEquiv_sub {n : ℕ} {ℓ₁ ℓ₂ r₁ r₂ : Fin n}
    (h12 : ℓ₁ < ℓ₂) (h23 : ℓ₂ < r₁) (h34 : r₁ < r₂)
    {p q : {x : Fin n // x ≠ ℓ₁ ∧ x ≠ r₁ ∧ x ≠ ℓ₂ ∧ x ≠ r₂}} :
    indZ2 (fiveBlockEquiv ℓ₁ ℓ₂ r₁ r₂ h12 h23 h34 p <
        fiveBlockEquiv ℓ₁ ℓ₂ r₁ r₂ h12 h23 h34 q) - indZ2 (p.1 < q.1) =
      indZ2 (ℓ₁ < p.1 ∧ p.1 < r₁) * indZ2 (ℓ₂ < q.1 ∧ q.1 < r₂) +
      indZ2 (ℓ₂ < p.1 ∧ p.1 < r₂) * indZ2 (ℓ₁ < q.1 ∧ q.1 < r₁) := by
  have h12' := Fin.lt_def.mp h12; have h23' := Fin.lt_def.mp h23; have h34' := Fin.lt_def.mp h34
  have hfu : ∀ x : {x : Fin n // x ≠ ℓ₁ ∧ x ≠ r₁ ∧ x ≠ ℓ₂ ∧ x ≠ r₂},
      indZ2 (ℓ₁ < x.1 ∧ x.1 < r₁) = indZ2 (blockIdxNat ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 x.1.1 = 1 ∨
        blockIdxNat ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 x.1.1 = 2) := fun x ↦ by
    refine indZ2_congr ?_; rw [Fin.lt_def, Fin.lt_def]
    rcases blockIdxNat_cases h12 h23 h34 x with ⟨hk, hx1, _⟩ | ⟨hk, hx1, hx2, _⟩ |
      ⟨hk, hx1, hx2, _⟩ | ⟨hk, hx1, hx2, _⟩ | ⟨hk, hx1, _⟩ <;>
      exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
  have hfv : ∀ x : {x : Fin n // x ≠ ℓ₁ ∧ x ≠ r₁ ∧ x ≠ ℓ₂ ∧ x ≠ r₂},
      indZ2 (ℓ₂ < x.1 ∧ x.1 < r₂) = indZ2 (blockIdxNat ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 x.1.1 = 2 ∨
        blockIdxNat ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 x.1.1 = 3) := fun x ↦ by
    refine indZ2_congr ?_; rw [Fin.lt_def, Fin.lt_def]
    rcases blockIdxNat_cases h12 h23 h34 x with ⟨hk, hx1, _⟩ | ⟨hk, hx1, hx2, _⟩ |
      ⟨hk, hx1, hx2, _⟩ | ⟨hk, hx1, hx2, _⟩ | ⟨hk, hx1, _⟩ <;>
      exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
  rw [hfu p, hfu q, hfv p, hfv q]
  by_cases hblk :
      blockIdxNat ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 p.1.1 = blockIdxNat ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 q.1.1
  · have hlt := fiveBlockEquiv_lt_iff_same_block h12 h23 h34 hblk
    rw [indZ2_congr hlt, sub_self, hblk]
    by_cases a1 : blockIdxNat ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 q.1.1 = 1 ∨
        blockIdxNat ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 q.1.1 = 2 <;>
      by_cases a2 : blockIdxNat ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 q.1.1 = 2 ∨
        blockIdxNat ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 q.1.1 = 3 <;>
      simp only [indZ2, a1, a2, ↓reduceIte] <;> decide
  · have h1 := blockIdxNat_lt_iff h12 h23 h34 hblk
    have h2 := fiveBlockEquiv_lt_iff_ne_block h12 h23 h34 hblk
    rw [indZ2_congr h1, indZ2_congr h2]; simp only [indZ2]
    have hi_lt : blockIdxNat ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 p.1.1 < 5 := by
      dsimp only [blockIdxNat]; split_ifs <;> omega
    have hj_lt : blockIdxNat ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 q.1.1 < 5 := by
      dsimp only [blockIdxNat]; split_ifs <;> omega
    generalize blockIdxNat ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 p.1.1 = i at hi_lt hblk ⊢
    generalize blockIdxNat ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 q.1.1 = j at hj_lt hblk ⊢
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with
        rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hblk | (dsimp only [perm5Nat]; decide)

end FiveBlockAndZMod2

/-! ### Double-line genus theorem (`even_modTwoRank_and_add_orbitCount`) -/

section DoubleLineGenusProof

private theorem rank_fromBlocks_swap_two {V' : Type*} [Fintype V']
    (A' : Matrix V' V' (ZMod 2)) (B : Matrix V' (Fin 2) (ZMod 2)) :
    (Matrix.fromBlocks A' B Bᵀ
      (Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ZMod 2) else 1)).rank =
      (A' - B * (Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ZMod 2) else 1) * Bᵀ).rank + 2 := by
  let J : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i = j then 0 else 1
  have hJJ : J * J = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hBJ : B * J * J = B := by rw [Matrix.mul_assoc, hJJ, Matrix.mul_one]
  have hJB : J * J * Bᵀ = Bᵀ := by rw [hJJ, Matrix.one_mul]
  have hJ_rank : J.rank = 2 := by simpa using Matrix.rank_of_isUnit J ⟨⟨J, J, hJJ, hJJ⟩, rfl⟩
  calc (Matrix.fromBlocks A' B Bᵀ J).rank
      = (A' - B * J * Bᵀ).rank + J.rank := Matrix.rank_fromBlocks_of_mul_eq₂₂ A' hBJ hJB
    _ = (A' - B * J * Bᵀ).rank + 2 := by rw [hJ_rank]

private theorem doubleLine_invariant_fin4 (D : PartialMatching 4 2)
    (hcross : D.val 0 = 2 ∧ D.val 1 = 3) :
    Even (modTwoRank (intersectionGraph D)) ∧
      modTwoRank (intersectionGraph D) + TauCeti.orbitCount (finRotate 4 * D.val) = 3 := by
  have hval2 := D.apply_eq_of_apply_eq hcross.1; have hval3 := D.apply_eq_of_apply_eq hcross.2
  have harcs : D.arcs = {(0, 2), (1, 3)} := by
    refine (Finset.eq_of_subset_of_card_le (fun c hc ↦ ?_)
      (D.card_arcs_eq.trans_le (by decide : 2 ≤
        ({(0, 2), (1, 3)} : Finset (Fin 4 × Fin 4)).card))).symm
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · exact mem_arcs_iff_lt_val.mpr ⟨by decide, hcross.1⟩
    · rcases Finset.mem_singleton.mp hc' with rfl
      exact mem_arcs_iff_lt_val.mpr ⟨by decide, hcross.2⟩
  let e : Fin 2 ≃ D.arcs :=
    { toFun := fun i ↦ if i = 0 then ⟨(0, 2), by rw [harcs]; decide⟩
        else ⟨(1, 3), by rw [harcs]; decide⟩
      invFun := fun c ↦ if c.1 = (0, 2) then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨c, hc⟩ ↦ by
        rw [harcs] at hc; rcases Finset.mem_insert.mp hc with rfl | hc'
        · rfl
        · rcases Finset.mem_singleton.mp hc' with rfl; rfl }
  let J : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i = j then 0 else 1
  have hsub : ((intersectionGraph D).adjMatrix (ZMod 2)).submatrix e e = J := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [e, J, SimpleGraph.adjMatrix_apply, intersectionGraph_adj, areCrossing_def]
  have hJJ : J * J = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hrank : modTwoRank (intersectionGraph D) = 2 := by
    rw [modTwoRank_def, ← Matrix.rank_submatrix _ e e, hsub]
    simpa using Matrix.rank_of_isUnit J ⟨⟨J, J, hJJ, hJJ⟩, rfl⟩
  let σ : Perm (Fin 4) := finRotate 4 * D.val
  have hσ0 : σ 0 = 3 := by simp [σ, Perm.mul_apply, hcross.1]
  have hσ3 : σ 3 = 2 := by simp [σ, Perm.mul_apply, hval3]
  have hσ2 : σ 2 = 1 := by simp [σ, Perm.mul_apply, hval2]
  have hfrom0 : ∀ z : Fin 4, σ.SameCycle 0 z := fun z ↦ by
    fin_cases z
    · exact Perm.SameCycle.refl σ 0
    · exact ⟨3, by simp [pow_succ, Perm.mul_apply, hσ0, hσ3, hσ2]⟩
    · exact ⟨2, by simp [pow_succ, Perm.mul_apply, hσ0, hσ3]⟩
    · exact ⟨1, by simp [hσ0]⟩
  have horb : TauCeti.orbitCount σ = 1 :=
    TauCeti.orbitCount_eq_one_of_forall_sameCycle fun x y ↦ (hfrom0 x).symm.trans (hfrom0 y)
  rw [hrank, horb]; exact ⟨⟨1, rfl⟩, rfl⟩

private theorem reach_of_crossing {n b : ℕ} (hn4 : 4 < n) (D : PartialMatching n b)
    {u v : Fin n × Fin n} (hu : u ∈ D.arcs) (hv : v ∈ D.arcs)
    (h12 : u.1 < v.1) (h23 : v.1 < u.2) (h34 : u.2 < v.2) :
    let p : Fin n → Prop := fun x ↦ x ≠ u.1 ∧ x ≠ u.2 ∧ x ≠ v.1 ∧ x ≠ v.2
    let σ : Perm (Fin n) := finRotate n * D.val
    ∀ x : Fin n, ∃ k : ℕ, 0 < k ∧ p ((σ ^ k) x) := by
  intro p σ
  have : NeZero n := ⟨by omega⟩
  have h12' := Fin.lt_def.mp h12; have h23' := Fin.lt_def.mp h23
  have h34' := Fin.lt_def.mp h34; have h4n' := v.2.isLt
  have hD_l1 := val_fst_eq_snd_of_mem_arcs hu; have hD_r1 := val_snd_eq_fst_of_mem_arcs hu
  have hD_l2 := val_fst_eq_snd_of_mem_arcs hv; have hD_r2 := val_snd_eq_fst_of_mem_arcs hv
  have hσ_l1 : (σ u.1).1 = u.2.1 + 1 := by
    simp only [σ, Perm.mul_apply, hD_l1, val_finRotate]; split_ifs <;> omega
  have hσ_r2 : (σ v.2).1 = v.1.1 + 1 := by
    simp only [σ, Perm.mul_apply, hD_r2, val_finRotate]; split_ifs <;> omega
  have hσ_r1 : (σ u.2).1 = u.1.1 + 1 := by
    simp only [σ, Perm.mul_apply, hD_r1, val_finRotate]; split_ifs <;> omega
  have hσ_l2 : (σ v.1).1 = if v.2.1 + 1 < n then v.2.1 + 1 else 0 := by
    simp only [σ, Perm.mul_apply, hD_l2, val_finRotate]
  have hp_mem : ∀ z : Fin n, z.1 ≠ u.1.1 → z.1 ≠ u.2.1 → z.1 ≠ v.1.1 → z.1 ≠ v.2.1 → p z :=
    fun z h1 h2 h3 h4 ↦ (by simp only [p, ne_eq, Fin.ext_iff]; exact ⟨h1, h2, h3, h4⟩)
  have hstep1 : p (σ u.1) ∨ σ u.1 = v.2 := by
    by_cases h : u.2.1 + 1 < v.2.1
    · exact Or.inl (hp_mem _ (by omega) (by omega) (by omega) (by omega))
    · exact Or.inr (Fin.ext (by omega))
  have hstep2 : p (σ v.2) ∨ σ v.2 = u.2 := by
    by_cases h : v.1.1 + 1 < u.2.1
    · exact Or.inl (hp_mem _ (by omega) (by omega) (by omega) (by omega))
    · exact Or.inr (Fin.ext (by omega))
  have hstep3 : p (σ u.2) ∨ σ u.2 = v.1 := by
    by_cases h : u.1.1 + 1 < v.1.1
    · exact Or.inl (hp_mem _ (by omega) (by omega) (by omega) (by omega))
    · exact Or.inr (Fin.ext (by omega))
  have hstep4 : p (σ v.1) ∨ σ v.1 = u.1 := by
    by_cases h4 : v.2.1 + 1 < n
    · have hval : (σ v.1).1 = v.2.1 + 1 := by simp only [hσ_l2, h4, ↓reduceIte]
      exact Or.inl (hp_mem _ (by omega) (by omega) (by omega) (by omega))
    · have hval : (σ v.1).1 = 0 := by simp only [hσ_l2, h4, ↓reduceIte]
      by_cases h0 : 0 < u.1.1
      · exact Or.inl (hp_mem _ (by omega) (by omega) (by omega) (by omega))
      · exact Or.inr (Fin.ext (by omega))
  have hnot_all : ¬ (σ u.1 = v.2 ∧ σ v.2 = u.2 ∧ σ u.2 = v.1 ∧ σ v.1 = u.1) := by
    rintro ⟨e1, e2, e3, e4⟩; rw [Fin.ext_iff, hσ_l1] at e1; rw [Fin.ext_iff, hσ_r2] at e2
    rw [Fin.ext_iff, hσ_r1] at e3; rw [Fin.ext_iff, hσ_l2] at e4; split_ifs at e4 <;> omega
  have hpow : ∀ {a b : Fin n}, σ a = b → ∀ k, 0 < k → p ((σ ^ k) b) →
      ∃ m : ℕ, 0 < m ∧ p ((σ ^ m) a) := fun hab k _ hp ↦
    ⟨k + 1, Nat.succ_pos k, by simpa [pow_succ, Perm.mul_apply, hab] using hp⟩
  have hcycle : ∀ {a b c d : Fin n},
      (p (σ a) ∨ σ a = b) → (p (σ b) ∨ σ b = c) → (p (σ c) ∨ σ c = d) → (p (σ d) ∨ σ d = a) →
      ¬ (σ a = b ∧ σ b = c ∧ σ c = d ∧ σ d = a) → ∃ k : ℕ, 0 < k ∧ p ((σ ^ k) a) := by
    intro a b c d ha hb hc hd hno
    rcases ha with h1 | e1; · exact ⟨1, Nat.one_pos, by simpa using h1⟩
    rcases hb with h2 | e2; · exact hpow e1 1 Nat.one_pos (by simpa using h2)
    rcases hc with h3 | e3
    · exact hpow e1 2 (by omega) (by simpa [pow_two, Perm.mul_apply, e2] using h3)
    rcases hd with h4 | e4
    · exact hpow e1 3 (by omega) (by simpa [pow_succ, Perm.mul_apply, e2, e3] using h4)
    · exact (hno ⟨e1, e2, e3, e4⟩).elim
  have hfour : ∀ z : Fin n, z = u.1 ∨ z = v.2 ∨ z = u.2 ∨ z = v.1 →
      ∃ k : ℕ, 0 < k ∧ p ((σ ^ k) z) := by
    rintro z (rfl | rfl | rfl | rfl)
    · exact hcycle hstep1 hstep2 hstep3 hstep4 hnot_all
    · exact hcycle hstep2 hstep3 hstep4 hstep1 fun ⟨h2, h3, h4, h1⟩ ↦ hnot_all ⟨h1, h2, h3, h4⟩
    · exact hcycle hstep3 hstep4 hstep1 hstep2 fun ⟨h3, h4, h1, h2⟩ ↦ hnot_all ⟨h1, h2, h3, h4⟩
    · exact hcycle hstep4 hstep1 hstep2 hstep3 fun ⟨h4, h1, h2, h3⟩ ↦ hnot_all ⟨h1, h2, h3, h4⟩
  intro x
  by_cases hp : p (σ x); · exact ⟨1, Nat.one_pos, by simpa using hp⟩
  have hor : σ x = u.1 ∨ σ x = v.2 ∨ σ x = u.2 ∨ σ x = v.1 := by
    simp only [p, not_and, not_not] at hp
    by_cases h1 : σ x = u.1; · exact Or.inl h1
    by_cases h2 : σ x = u.2; · exact Or.inr (Or.inr (Or.inl h2))
    by_cases h3 : σ x = v.1; · exact Or.inr (Or.inr (Or.inr h3))
    exact Or.inr (Or.inl (hp h1 h2 h3))
  obtain ⟨k, _, hpk⟩ := hfour (σ x) hor
  exact ⟨k + 1, Nat.succ_pos k, by simpa [pow_succ, Perm.mul_apply] using hpk⟩

private theorem step_firstReturn_crossing {n b : ℕ} (hn4 : 4 < n) [NeZero (n - 4)]
    (D : PartialMatching n b) {u v : Fin n × Fin n}
    (hu : u ∈ D.arcs) (hv : v ∈ D.arcs)
    (h12 : u.1 < v.1) (h23 : v.1 < u.2) (h34 : u.2 < v.2)
    (hreach : ∀ x : Fin n, ∃ k : ℕ, 0 < k ∧
      (fun z ↦ z ≠ u.1 ∧ z ≠ u.2 ∧ z ≠ v.1 ∧ z ≠ v.2) (((finRotate n * D.val) ^ k) x)) :
    ∀ y : {x : Fin n // x ≠ u.1 ∧ x ≠ u.2 ∧ x ≠ v.1 ∧ x ≠ v.2},
      firstHit (finRotate n * D.val) (fun z ↦ z ≠ u.1 ∧ z ≠ u.2 ∧ z ≠ v.1 ∧ z ≠ v.2) hreach
        (finRotate n y.1) =
        (fiveBlockEquiv u.1 v.1 u.2 v.2 h12 h23 h34).symm
          (finRotate (n - 4) (fiveBlockEquiv u.1 v.1 u.2 v.2 h12 h23 h34 y)) := by
  have : NeZero n := ⟨by omega⟩
  let ℓ₁ := u.1; let ℓ₂ := v.1; let r₁ := u.2; let r₂ := v.2
  let p : Fin n → Prop := fun x ↦ x ≠ ℓ₁ ∧ x ≠ r₁ ∧ x ≠ ℓ₂ ∧ x ≠ r₂
  let σ : Perm (Fin n) := finRotate n * D.val
  let φ := fiveBlockEquiv ℓ₁ ℓ₂ r₁ r₂ h12 h23 h34
  have h12' := Fin.lt_def.mp h12; have h23' := Fin.lt_def.mp h23
  have h34' := Fin.lt_def.mp h34; have h4n' := r₂.isLt
  have hD_l1 := val_fst_eq_snd_of_mem_arcs hu; have hD_r1 := val_snd_eq_fst_of_mem_arcs hu
  have hD_l2 := val_fst_eq_snd_of_mem_arcs hv; have hD_r2 := val_snd_eq_fst_of_mem_arcs hv
  have hσ_l1 : (σ ℓ₁).1 = r₁.1 + 1 := by
    simp only [σ, ℓ₁, r₁, Perm.mul_apply, hD_l1, val_finRotate]; split_ifs <;> omega
  have hσ_r2 : (σ r₂).1 = ℓ₂.1 + 1 := by
    simp only [σ, r₂, ℓ₂, Perm.mul_apply, hD_r2, val_finRotate]; split_ifs <;> omega
  have hσ_r1 : (σ r₁).1 = ℓ₁.1 + 1 := by
    simp only [σ, r₁, ℓ₁, Perm.mul_apply, hD_r1, val_finRotate]; split_ifs <;> omega
  have hσ_l2 : (σ ℓ₂).1 = if r₂.1 + 1 < n then r₂.1 + 1 else 0 := by
    simp only [σ, ℓ₂, r₂, Perm.mul_apply, hD_l2, val_finRotate]
  have hp_iff : ∀ z : Fin n, p z ↔ z.1 ≠ ℓ₁.1 ∧ z.1 ≠ r₁.1 ∧ z.1 ≠ ℓ₂.1 ∧ z.1 ≠ r₂.1 :=
    fun z ↦ by simp only [p, ne_eq, Fin.ext_iff]
  let b₁ := ℓ₁.1; let b₂ := ℓ₁.1 + (r₂.1 - r₁.1 - 1)
  let b₃ := ℓ₁.1 + (r₂.1 - ℓ₂.1 - 2); let b₄ := r₂.1 - 3
  let wrap (m : ℕ) : Fin (n - 4) := if h : m < n - 4 then ⟨m, h⟩ else 0
  have hwrap_val : ∀ m, m < n - 4 → (wrap m).1 = m := fun m hm ↦ by simp [wrap, hm]
  have hwrap_zero : ∀ m, ¬ m < n - 4 → (wrap m).1 = 0 := fun m hm ↦ by simp [wrap, hm]
  have hnot_p : ∀ {z : Fin n}, z = ℓ₁ ∨ z = r₂ ∨ z = r₁ ∨ z = ℓ₂ → ¬ p z := by
    rintro z (rfl | rfl | rfl | rfl) hp; exacts [hp.1 rfl, hp.2.2.2 rfl, hp.2.1 rfl, hp.2.2.1 rfl]
  have hhit_step : ∀ {z : Fin n} {m : ℕ}, ¬ p z → p (σ z) →
      fiveBlockInv ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 (wrap m).1 = (σ z).1 →
      firstHit σ p hreach z = φ.symm (wrap m) := fun {z m} hnz hpz hinv ↦ by
    rw [firstHit_apply_of_not σ p hreach hnz]
    have hfh : firstHit σ p hreach (σ z) = ⟨σ z, hpz⟩ := by
      dsimp only [firstHit]; split_ifs; rfl
    rw [hfh]; refine Subtype.ext (Fin.ext ?_)
    rw [fiveBlockEquiv_symm_val, hinv]
  have hp_mem : ∀ z : Fin n, z.1 ≠ ℓ₁.1 → z.1 ≠ r₁.1 → z.1 ≠ ℓ₂.1 → z.1 ≠ r₂.1 → p z :=
    fun z h1 h2 h3 h4 ↦ (hp_iff z).mpr ⟨h1, h2, h3, h4⟩
  have hhit_l1_step : r₁.1 + 1 < r₂.1 → firstHit σ p hreach ℓ₁ = φ.symm (wrap b₁) := fun h ↦
    hhit_step (hnot_p (Or.inl rfl)) (hp_mem _ (by omega) (by omega) (by omega) (by omega)) (by
      rw [hwrap_val b₁ (by omega), hσ_l1]; dsimp only [fiveBlockInv]; split_ifs <;> omega)
  have hhit_r2_step : ℓ₂.1 + 1 < r₁.1 → firstHit σ p hreach r₂ = φ.symm (wrap b₂) := fun h ↦
    hhit_step (hnot_p (Or.inr (Or.inl rfl)))
      (hp_mem _ (by omega) (by omega) (by omega) (by omega)) (by
        rw [hwrap_val b₂ (by omega), hσ_r2]; dsimp only [fiveBlockInv]; split_ifs <;> omega)
  have hhit_r1_step : ℓ₁.1 + 1 < ℓ₂.1 → firstHit σ p hreach r₁ = φ.symm (wrap b₃) := fun h ↦
    hhit_step (hnot_p (Or.inr (Or.inr (Or.inl rfl))))
      (hp_mem _ (by omega) (by omega) (by omega) (by omega)) (by
        rw [hwrap_val b₃ (by omega), hσ_r1]; dsimp only [fiveBlockInv]; split_ifs <;> omega)
  have hhit_l2_step1 : r₂.1 + 1 < n → firstHit σ p hreach ℓ₂ = φ.symm (wrap b₄) := fun h ↦ by
    have hval : (σ ℓ₂).1 = r₂.1 + 1 := by simp only [hσ_l2, h, ↓reduceIte]
    exact hhit_step (hnot_p (Or.inr (Or.inr (Or.inr rfl))))
      (hp_mem _ (by omega) (by omega) (by omega) (by omega)) (by
        rw [hwrap_val b₄ (by omega), hval]; dsimp only [fiveBlockInv]; split_ifs <;> omega)
  have hhit_l2_step0 : ¬ r₂.1 + 1 < n → 0 < ℓ₁.1 →
      firstHit σ p hreach ℓ₂ = φ.symm (wrap b₄) := fun h1 h2 ↦ by
    have hval : (σ ℓ₂).1 = 0 := by simp only [hσ_l2, h1, ↓reduceIte]
    exact hhit_step (hnot_p (Or.inr (Or.inr (Or.inr rfl))))
      (hp_mem _ (by omega) (by omega) (by omega) (by omega)) (by
        rw [hwrap_zero b₄ (by omega), hval]; dsimp only [fiveBlockInv]; split_ifs; omega)
  have hwrap_eq : ∀ m₁ m₂, m₁ = m₂ → wrap m₁ = wrap m₂ := fun _ _ h ↦ h ▸ rfl
  have hhit_l2 : firstHit σ p hreach ℓ₂ = φ.symm (wrap b₄) := by
    by_cases h4 : r₂.1 + 1 < n; · exact hhit_l2_step1 h4
    by_cases h0 : 0 < ℓ₁.1; · exact hhit_l2_step0 h4 h0
    have hval : (σ ℓ₂).1 = 0 := by simp only [hσ_l2, h4, ↓reduceIte]
    rw [firstHit_apply_of_not σ p hreach (hnot_p (Or.inr (Or.inr (Or.inr rfl)))),
      show σ ℓ₂ = ℓ₁ from Fin.ext (by omega), show wrap b₄ = wrap b₁ from by
        ext; rw [hwrap_zero b₄ (by omega), hwrap_val b₁ (by omega)]; omega]
    by_cases h3 : r₁.1 + 1 < r₂.1; · exact hhit_l1_step h3
    rw [firstHit_apply_of_not σ p hreach (hnot_p (Or.inl rfl)),
      show σ ℓ₁ = r₂ from Fin.ext (by omega), hwrap_eq b₁ b₂ (by omega)]
    by_cases h2 : ℓ₂.1 + 1 < r₁.1; · exact hhit_r2_step h2
    rw [firstHit_apply_of_not σ p hreach (hnot_p (Or.inr (Or.inl rfl))),
      show σ r₂ = r₁ from Fin.ext (by omega), hwrap_eq b₂ b₃ (by omega)]
    by_cases h1 : ℓ₁.1 + 1 < ℓ₂.1; · exact hhit_r1_step h1
    omega
  have hhit_r1 : firstHit σ p hreach r₁ = φ.symm (wrap b₃) := by
    by_cases h1 : ℓ₁.1 + 1 < ℓ₂.1; · exact hhit_r1_step h1
    rw [firstHit_apply_of_not σ p hreach (hnot_p (Or.inr (Or.inr (Or.inl rfl)))),
      show σ r₁ = ℓ₂ from Fin.ext (by omega), hwrap_eq b₃ b₄ (by omega), hhit_l2]
  have hhit_r2 : firstHit σ p hreach r₂ = φ.symm (wrap b₂) := by
    by_cases h2 : ℓ₂.1 + 1 < r₁.1; · exact hhit_r2_step h2
    rw [firstHit_apply_of_not σ p hreach (hnot_p (Or.inr (Or.inl rfl))),
      show σ r₂ = r₁ from Fin.ext (by omega), hwrap_eq b₂ b₃ (by omega), hhit_r1]
  have hhit_l1 : firstHit σ p hreach ℓ₁ = φ.symm (wrap b₁) := by
    by_cases h3 : r₁.1 + 1 < r₂.1; · exact hhit_l1_step h3
    rw [firstHit_apply_of_not σ p hreach (hnot_p (Or.inl rfl)),
      show σ ℓ₁ = r₂ from Fin.ext (by omega), hwrap_eq b₁ b₂ (by omega), hhit_r2]
  intro y
  change firstHit σ p hreach (finRotate n y.1) = φ.symm (finRotate (n - 4) (φ y))
  have hy1 := Fin.val_ne_of_ne y.2.1; have hy2 := Fin.val_ne_of_ne y.2.2.1
  have hy3 := Fin.val_ne_of_ne y.2.2.2.1; have hy4 := Fin.val_ne_of_ne y.2.2.2.2
  have hrot_y := val_finRotate (φ y)
  have hrot_eq_wrap : finRotate (n - 4) (φ y) = wrap ((φ y).1 + 1) := by
    ext; rw [hrot_y]; split_ifs with h; exacts [(hwrap_val _ h).symm, (hwrap_zero _ h).symm]
  by_cases hp_rot : p (finRotate n y.1)
  · have hfh : firstHit σ p hreach (finRotate n y.1) = ⟨finRotate n y.1, hp_rot⟩ := by
      dsimp only [firstHit]; split_ifs; rfl
    rw [hfh, Equiv.eq_symm_apply]; ext
    by_cases hs : y.1.1 + 1 < n
    · have hf_val : (finRotate n y.1).1 = y.1.1 + 1 :=
        (val_finRotate y.1).trans (ite_eq_left_iff.mpr fun hc ↦ (hc hs).elim)
      have hpr := (hp_iff _).mp hp_rot; rw [hf_val] at hpr
      have hφ_succ : (φ ⟨finRotate n y.1, hp_rot⟩).1 = (φ y).1 + 1 := by
        rw [fiveBlockEquiv_val, fiveBlockEquiv_val, hf_val]
        exact fiveBlockFwd_succ h12' h23' h34' hy1 hy3 hy2 hy4 hpr.1 hpr.2.2.1 hpr.2.1 hpr.2.2.2
      have hlt : (φ y).1 + 1 < n - 4 := hφ_succ ▸ (φ ⟨finRotate n y.1, hp_rot⟩).isLt
      rw [hφ_succ, hrot_y, ite_eq_left_iff.mpr fun hc ↦ (hc hlt).elim]
    · have hf_val : (finRotate n y.1).1 = 0 :=
        (val_finRotate y.1).trans (ite_eq_right_iff.mpr fun hc ↦ (hs hc).elim)
      have hpr := (hp_iff _).mp hp_rot; rw [hf_val] at hpr
      have hφ_y : (φ y).1 = n - 5 := by
        rw [fiveBlockEquiv_val]; dsimp only [fiveBlockFwd]; split_ifs <;> omega
      have hφ_0 : (φ ⟨finRotate n y.1, hp_rot⟩).1 = 0 := by
        rw [fiveBlockEquiv_val, hf_val]; dsimp only [fiveBlockFwd]; split_ifs <;> omega
      rw [hφ_0, hrot_y, ite_eq_right_iff.mpr fun hc ↦ by omega]
  · have hrot_n : (finRotate n y.1).1 = if y.1.1 + 1 < n then y.1.1 + 1 else 0 := val_finRotate y.1
    have hcases : finRotate n y.1 = ℓ₁ ∨ finRotate n y.1 = r₂ ∨
        finRotate n y.1 = r₁ ∨ finRotate n y.1 = ℓ₂ := by
      simp only [p, not_and, not_not] at hp_rot
      by_cases h1 : finRotate n y.1 = ℓ₁; · exact Or.inl h1
      by_cases h2 : finRotate n y.1 = r₁; · exact Or.inr (Or.inr (Or.inl h2))
      by_cases h3 : finRotate n y.1 = ℓ₂; · exact Or.inr (Or.inr (Or.inr h3))
      exact Or.inr (Or.inl (hp_rot h1 h2 h3))
    have hφy_val : (φ y).1 = fiveBlockFwd ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 y.1.1 := rfl
    have hbranch : ∀ {z : Fin n} {m : ℕ} (he : finRotate n y.1 = z),
        firstHit σ p hreach z = φ.symm (wrap m) →
        ((if y.1.1 + 1 < n then y.1.1 + 1 else 0) = z.1 →
          fiveBlockFwd ℓ₁.1 ℓ₂.1 r₁.1 r₂.1 y.1.1 + 1 = m) →
        firstHit σ p hreach (finRotate n y.1) = φ.symm (finRotate (n - 4) (φ y)) :=
      fun he hhit hm ↦ by
        have hev := congrArg Fin.val he; rw [hrot_n] at hev
        rw [he, hhit, hrot_eq_wrap]; exact congrArg φ.symm (hwrap_eq _ _ (hm hev).symm)
    rcases hcases with he | he | he | he
    · have hev := congrArg Fin.val he; rw [hrot_n] at hev
      have hw : finRotate (n - 4) (φ y) = wrap b₁ := by
        rw [hrot_eq_wrap]
        have hw' : (φ y).1 + 1 = b₁ ∨ (φ y).1 + 1 = n - 4 ∧ b₁ = 0 := by
          rw [hφy_val]; dsimp only [fiveBlockFwd]; split_ifs at hev ⊢ <;> omega
        rcases hw' with hw' | ⟨hw', hb0⟩
        · exact hwrap_eq _ _ hw'
        · ext; rw [hwrap_zero _ (by omega), hwrap_val _ (by omega)]; exact hb0.symm
      rw [he, hhit_l1, hw]
    · exact hbranch he hhit_r2 fun hev ↦ by dsimp only [fiveBlockFwd]; split_ifs at hev ⊢ <;> omega
    · exact hbranch he hhit_r1 fun hev ↦ by dsimp only [fiveBlockFwd]; split_ifs at hev ⊢ <;> omega
    · exact hbranch he hhit_l2 fun hev ↦ by dsimp only [fiveBlockFwd]; split_ifs at hev ⊢ <;> omega

private theorem endpoints_mem_p_of_mem_sdiff {n b : ℕ} (D : PartialMatching n b)
    {u v c : Fin n × Fin n} (hu : u ∈ D.arcs) (hv : v ∈ D.arcs) (hc : c ∈ D.arcs)
    (hcu : c ≠ u) (hcv : c ≠ v) :
    (c.1 ≠ u.1 ∧ c.1 ≠ u.2 ∧ c.1 ≠ v.1 ∧ c.1 ≠ v.2) ∧
      (c.2 ≠ u.1 ∧ c.2 ≠ u.2 ∧ c.2 ≠ v.1 ∧ c.2 ≠ v.2) :=
  ⟨⟨fst_ne_fst_of_mem_arcs_ne hc hu hcu, fst_ne_snd_of_mem_arcs hc hu,
      fst_ne_fst_of_mem_arcs_ne hc hv hcv, fst_ne_snd_of_mem_arcs hc hv⟩,
    ⟨(fst_ne_snd_of_mem_arcs hu hc).symm, snd_ne_snd_of_mem_arcs_ne hc hu hcu,
      (fst_ne_snd_of_mem_arcs hv hc).symm, snd_ne_snd_of_mem_arcs_ne hc hv hcv⟩⟩

private theorem card_arcs_erase_erase {n b : ℕ} (D : PartialMatching n b)
    {u v : Fin n × Fin n} (hu : u ∈ D.arcs) (hv : v ∈ D.arcs) (huv : u ≠ v) :
    ((D.arcs.erase u).erase v).card = b - 2 := by
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv⟩),
    Finset.card_erase_of_mem hu, D.card_arcs_eq]; rfl

private theorem dval_mem_p {n b : ℕ} (D : PartialMatching n b) {u v : Fin n × Fin n}
    (hu : u ∈ D.arcs) (hv : v ∈ D.arcs) {x : Fin n}
    (hx : x ≠ u.1 ∧ x ≠ u.2 ∧ x ≠ v.1 ∧ x ≠ v.2) :
    D.val x ≠ u.1 ∧ D.val x ≠ u.2 ∧ D.val x ≠ v.1 ∧ D.val x ≠ v.2 :=
  ⟨fun h ↦ hx.2.1 (D.val.injective (h.trans (val_snd_eq_fst_of_mem_arcs hu).symm)),
   fun h ↦ hx.1 (D.val.injective (h.trans (val_fst_eq_snd_of_mem_arcs hu).symm)),
   fun h ↦ hx.2.2.2 (D.val.injective (h.trans (val_snd_eq_fst_of_mem_arcs hv).symm)),
   fun h ↦ hx.2.2.1 (D.val.injective (h.trans (val_fst_eq_snd_of_mem_arcs hv).symm))⟩

private def crossingDeleteMatching {n b : ℕ} (D : PartialMatching n b) {u v : Fin n × Fin n}
    (hu : u ∈ D.arcs) (hv : v ∈ D.arcs) (h12 : u.1 < v.1) (h23 : v.1 < u.2) (h34 : u.2 < v.2) :
    PartialMatching (n - 4) (b - 2) :=
  let p : Fin n → Prop := fun x ↦ x ≠ u.1 ∧ x ≠ u.2 ∧ x ≠ v.1 ∧ x ≠ v.2
  let φ := fiveBlockEquiv u.1 v.1 u.2 v.2 h12 h23 h34
  let D_S : Perm {x : Fin n // p x} :=
    { toFun := fun x ↦ ⟨D.val x.1, dval_mem_p D hu hv x.2⟩
      invFun := fun x ↦ ⟨D.val x.1, dval_mem_p D hu hv x.2⟩
      left_inv := fun x ↦ Subtype.ext (D.involutive x.1)
      right_inv := fun x ↦ Subtype.ext (D.involutive x.1) }
  let val' : Perm (Fin (n - 4)) := φ.permCongr D_S
  { val := val'
    involutive := fun y ↦ by simp [val', Equiv.permCongr_apply, D_S]
    card_openers := by
      rw [← card_arcs_erase_erase D hu hv (fun e ↦ lt_irrefl _ (e ▸ h12))]
      refine (Finset.card_bij (fun c hc ↦
          let hmc := Finset.mem_erase.mp hc; let hmc2 := Finset.mem_erase.mp hmc.2
          let hp := endpoints_mem_p_of_mem_sdiff D hu hv hmc2.2 hmc2.1 hmc.1
          min (φ ⟨c.1, hp.1⟩) (φ ⟨c.2, hp.2⟩)) ?_ ?_ ?_).symm
      · intro c hc
        have hmc := Finset.mem_erase.mp hc; have hmc2 := Finset.mem_erase.mp hmc.2
        have hp := endpoints_mem_p_of_mem_sdiff D hu hv hmc2.2 hmc2.1 hmc.1
        have hne_φ : φ ⟨c.1, hp.1⟩ ≠ φ ⟨c.2, hp.2⟩ :=
          fun heq ↦ (left_lt_right_of_mem_arcs hmc2.2).ne (congrArg Subtype.val (φ.injective heq))
        have hv1 : val' (φ ⟨c.1, hp.1⟩) = φ ⟨c.2, hp.2⟩ := by
          simp [val', Equiv.permCongr_apply, D_S, val_fst_eq_snd_of_mem_arcs hmc2.2]
        have hv2 : val' (φ ⟨c.2, hp.2⟩) = φ ⟨c.1, hp.1⟩ := by
          simp [val', Equiv.permCongr_apply, D_S, val_snd_eq_fst_of_mem_arcs hmc2.2]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases lt_or_gt_of_ne hne_φ with h | h
        · rwa [min_eq_left h.le, hv1]
        · rwa [min_eq_right h.le, hv2]
      · intro c₁ hc₁ c₂ hc₂ heq
        have h1m := Finset.mem_erase.mp hc₁; have h1m2 := Finset.mem_erase.mp h1m.2
        have h2m := Finset.mem_erase.mp hc₂; have h2m2 := Finset.mem_erase.mp h2m.2
        have hp1 := endpoints_mem_p_of_mem_sdiff D hu hv h1m2.2 h1m2.1 h1m.1
        have hp2 := endpoints_mem_p_of_mem_sdiff D hu hv h2m2.2 h2m2.1 h2m.1
        have hne1 : φ ⟨c₁.1, hp1.1⟩ ≠ φ ⟨c₁.2, hp1.2⟩ :=
          fun e ↦ (left_lt_right_of_mem_arcs h1m2.2).ne (congrArg Subtype.val (φ.injective e))
        have hne2 : φ ⟨c₂.1, hp2.1⟩ ≠ φ ⟨c₂.2, hp2.2⟩ :=
          fun e ↦ (left_lt_right_of_mem_arcs h2m2.2).ne (congrArg Subtype.val (φ.injective e))
        rcases lt_or_gt_of_ne hne1 with h1 | h1 <;> rcases lt_or_gt_of_ne hne2 with h2 | h2
        · simp only [min_eq_left h1.le, min_eq_left h2.le] at heq
          have hfst : c₁.1 = c₂.1 := congrArg Subtype.val (φ.injective heq)
          exact Prod.ext hfst ((val_fst_eq_snd_of_mem_arcs h1m2.2).symm.trans
            ((congrArg D.val hfst).trans (val_fst_eq_snd_of_mem_arcs h2m2.2)))
        · simp only [min_eq_left h1.le, min_eq_right h2.le] at heq
          exact (fst_ne_snd_of_mem_arcs h1m2.2 h2m2.2
            (congrArg Subtype.val (φ.injective heq))).elim
        · simp only [min_eq_right h1.le, min_eq_left h2.le] at heq
          exact (fst_ne_snd_of_mem_arcs h2m2.2 h1m2.2
            (congrArg Subtype.val (φ.injective heq)).symm).elim
        · simp only [min_eq_right h1.le, min_eq_right h2.le] at heq
          have hsnd : c₁.2 = c₂.2 := congrArg Subtype.val (φ.injective heq)
          exact Prod.ext ((val_snd_eq_fst_of_mem_arcs h1m2.2).symm.trans
            ((congrArg D.val hsnd).trans (val_snd_eq_fst_of_mem_arcs h2m2.2))) hsnd
      · intro y hy
        have hylt : y < val' y := (Finset.mem_filter.mp hy).2
        let x₁ : {x : Fin n // p x} := φ.symm y
        let x₂ : {x : Fin n // p x} := D_S x₁
        have hxne : x₁.1 ≠ x₂.1 := fun heq ↦ hylt.ne' (by
          have hfix : D_S (φ.symm y) = φ.symm y := Subtype.ext heq.symm
          simp only [val', Equiv.permCongr_apply]; rw [hfix, Equiv.apply_symm_apply])
        have hmem_D : (min x₁.1 x₂.1, max x₁.1 x₂.1) ∈ D.arcs := by
          rcases lt_or_gt_of_ne hxne with hlt | hgt <;>
            [rw [min_eq_left hlt.le, max_eq_right hlt.le];
             rw [min_eq_right hgt.le, max_eq_left hgt.le]] <;>
            exact mem_arcs_iff_lt_val.mpr ⟨‹_›, by first | rfl | exact D.apply_apply x₁.1⟩
        have hne_uv : ∀ z : Fin n, x₁.1 ≠ z → x₂.1 ≠ z → min x₁.1 x₂.1 ≠ z := fun z h1 h2 hm ↦
          (min_choice x₁.1 x₂.1).elim (fun e ↦ h1 (e ▸ hm)) fun e ↦ h2 (e ▸ hm)
        have hne_u : (min x₁.1 x₂.1, max x₁.1 x₂.1) ≠ u :=
          fun e ↦ hne_uv u.1 x₁.2.1 x₂.2.1 (Prod.ext_iff.mp e).1
        have hne_v : (min x₁.1 x₂.1, max x₁.1 x₂.1) ≠ v :=
          fun e ↦ hne_uv v.1 x₁.2.2.2.1 x₂.2.2.2.1 (Prod.ext_iff.mp e).1
        refine ⟨(min x₁.1 x₂.1, max x₁.1 x₂.1),
          Finset.mem_erase.mpr ⟨hne_v, Finset.mem_erase.mpr ⟨hne_u, hmem_D⟩⟩, ?_⟩
        dsimp only; have hp_c := endpoints_mem_p_of_mem_sdiff D hu hv hmem_D hne_u hne_v
        have hs : ∀ {a : Fin n} (ha : p a) (b : {x : Fin n // p x}),
            a = b.1 → (⟨a, ha⟩ : {x : Fin n // p x}) = b := fun _ _ e ↦ Subtype.ext e
        rcases lt_or_gt_of_ne hxne with hlt | hgt <;>
          [rw [hs _ x₁ (min_eq_left hlt.le), hs _ x₂ (max_eq_right hlt.le), φ.apply_symm_apply];
           rw [hs _ x₂ (min_eq_right hgt.le), hs _ x₁ (max_eq_left hgt.le), φ.apply_symm_apply]] <;>
          [exact min_eq_left hylt.le; exact min_eq_right hylt.le] }

private theorem crossingDeleteMatching_val_apply {n b : ℕ} (D : PartialMatching n b)
    {u v : Fin n × Fin n} (hu : u ∈ D.arcs) (hv : v ∈ D.arcs) (h12 : u.1 < v.1)
    (h23 : v.1 < u.2) (h34 : u.2 < v.2) (x : Fin n)
    (hx : x ≠ u.1 ∧ x ≠ u.2 ∧ x ≠ v.1 ∧ x ≠ v.2) :
    (crossingDeleteMatching D hu hv h12 h23 h34).val
        (fiveBlockEquiv u.1 v.1 u.2 v.2 h12 h23 h34 ⟨x, hx⟩) =
      fiveBlockEquiv u.1 v.1 u.2 v.2 h12 h23 h34 ⟨D.val x, dval_mem_p D hu hv hx⟩ := by
  dsimp only [crossingDeleteMatching]; simp only [Equiv.permCongr_apply,
    Equiv.symm_apply_apply]; rfl

private theorem crossingDeleteMatching_symm_val {n b : ℕ} (D : PartialMatching n b)
    {u v : Fin n × Fin n} (hu : u ∈ D.arcs) (hv : v ∈ D.arcs)
    (h12 : u.1 < v.1) (h23 : v.1 < u.2) (h34 : u.2 < v.2) (y : Fin (n - 4)) :
    ((fiveBlockEquiv u.1 v.1 u.2 v.2 h12 h23 h34).symm
        ((crossingDeleteMatching D hu hv h12 h23 h34).val y)).1 =
      D.val ((fiveBlockEquiv u.1 v.1 u.2 v.2 h12 h23 h34).symm y).1 := by
  dsimp only [crossingDeleteMatching]; simp only [Equiv.permCongr_apply,
    Equiv.symm_apply_apply]; rfl

private theorem orbitCount_crossingDelete {n b : ℕ} (hn4 : 4 < n) (D : PartialMatching n b)
    {u v : Fin n × Fin n} (hu : u ∈ D.arcs) (hv : v ∈ D.arcs)
    (h12 : u.1 < v.1) (h23 : v.1 < u.2) (h34 : u.2 < v.2) :
    TauCeti.orbitCount (finRotate n * D.val) =
      TauCeti.orbitCount (finRotate (n - 4) *
        (crossingDeleteMatching D hu hv h12 h23 h34).val) := by
  have : NeZero (n - 4) := ⟨by omega⟩
  let D' := crossingDeleteMatching D hu hv h12 h23 h34
  let p : Fin n → Prop := fun x ↦ x ≠ u.1 ∧ x ≠ u.2 ∧ x ≠ v.1 ∧ x ≠ v.2
  let φ := fiveBlockEquiv u.1 v.1 u.2 v.2 h12 h23 h34
  let σ : Perm (Fin n) := finRotate n * D.val
  have hreach := reach_of_crossing hn4 D hu hv h12 h23 h34
  have hstep := step_firstReturn_crossing hn4 D hu hv h12 h23 h34 hreach
  have hconj : φ.permCongr (firstReturnPerm σ p hreach) = finRotate (n - 4) * D'.val := by
    ext z; simp only [Equiv.permCongr_apply, Perm.mul_apply]
    let y : {x : Fin n // p x} := ⟨D.val (φ.symm z).1, dval_mem_p D hu hv (φ.symm z).2⟩
    have hfr : firstReturnPerm σ p hreach (φ.symm z) = firstHit σ p hreach (finRotate n y.1) :=
      firstReturnFun_eq_firstHit_apply σ p hreach (φ.symm z)
    have hD'z : D'.val z = φ y := rfl
    rw [hfr, hstep y, hD'z, Equiv.apply_symm_apply]
  rw [← orbitCount_firstReturn σ p hreach, ← Equiv.orbitCount_permCongr φ, hconj]

section CrossingDeleteArcs

variable {n b : ℕ} (D : PartialMatching n b) {u v : Fin n × Fin n}
  (hu : u ∈ D.arcs) (hv : v ∈ D.arcs) (h12 : u.1 < v.1) (h23 : v.1 < u.2) (h34 : u.2 < v.2)

private def crossingDeleteArcsToFun
    (c : {c : Fin n × Fin n // c ∈ D.arcs ∧ c ≠ u ∧ c ≠ v}) :
    (crossingDeleteMatching D hu hv h12 h23 h34).arcs :=
  let φ := fiveBlockEquiv u.1 v.1 u.2 v.2 h12 h23 h34
  let hpc := endpoints_mem_p_of_mem_sdiff D hu hv c.2.1 c.2.2.1 c.2.2.2
  let a := φ ⟨c.1.1, hpc.1⟩; let d := φ ⟨c.1.2, hpc.2⟩
  have hne : a ≠ d := fun e ↦
    (left_lt_right_of_mem_arcs c.2.1).ne (congrArg Subtype.val (φ.injective e))
  ⟨(min a d, max a d), by
    rw [mem_arcs_iff_lt_val]
    rcases lt_or_gt_of_ne hne with h | h <;>
      [rw [min_eq_left h.le, max_eq_right h.le]; rw [min_eq_right h.le, max_eq_left h.le]] <;>
      refine ⟨‹_›, ?_⟩
    · rw [crossingDeleteMatching_val_apply D hu hv h12 h23 h34 c.1.1 hpc.1]
      congr 2; exact val_fst_eq_snd_of_mem_arcs c.2.1
    · rw [crossingDeleteMatching_val_apply D hu hv h12 h23 h34 c.1.2 hpc.2]
      congr 2; exact val_snd_eq_fst_of_mem_arcs c.2.1⟩

private def crossingDeleteArcsInvFun
    (c' : (crossingDeleteMatching D hu hv h12 h23 h34).arcs) :
    {c : Fin n × Fin n // c ∈ D.arcs ∧ c ≠ u ∧ c ≠ v} :=
  let φ := fiveBlockEquiv u.1 v.1 u.2 v.2 h12 h23 h34
  let x₁ := φ.symm c'.1.1; let x₂ := φ.symm c'.1.2
  have hxne : x₁.1 ≠ x₂.1 := fun e ↦
    (left_lt_right_of_mem_arcs c'.2).ne (φ.symm.injective (Subtype.ext e))
  have hmem_D : (min x₁.1 x₂.1, max x₁.1 x₂.1) ∈ D.arcs := by
    have hDx1 : D.val x₁.1 = x₂.1 :=
      (crossingDeleteMatching_symm_val D hu hv h12 h23 h34 c'.1.1).symm.trans
        (congrArg (fun z ↦ (φ.symm z).1) (val_fst_eq_snd_of_mem_arcs c'.2))
    rcases lt_or_gt_of_ne hxne with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]; exact mem_arcs_iff_lt_val.mpr ⟨h, hDx1⟩
    · rw [min_eq_right h.le, max_eq_left h.le]
      exact mem_arcs_iff_lt_val.mpr ⟨h, D.apply_eq_of_apply_eq hDx1⟩
  have hne_uv : ∀ z : Fin n, x₁.1 ≠ z → x₂.1 ≠ z → min x₁.1 x₂.1 ≠ z := fun z h1 h2 hm ↦
    (min_choice x₁.1 x₂.1).elim (fun e ↦ h1 (e ▸ hm)) fun e ↦ h2 (e ▸ hm)
  ⟨(min x₁.1 x₂.1, max x₁.1 x₂.1), hmem_D,
    fun e ↦ hne_uv u.1 x₁.2.1 x₂.2.1 (Prod.ext_iff.mp e).1,
    fun e ↦ hne_uv v.1 x₁.2.2.2.1 x₂.2.2.2.1 (Prod.ext_iff.mp e).1⟩

private theorem crossingDeleteArcs_left_inv :
    Function.LeftInverse (crossingDeleteArcsInvFun D hu hv h12 h23 h34)
      (crossingDeleteArcsToFun D hu hv h12 h23 h34) := fun c ↦ by
  apply Subtype.ext
  let φ := fiveBlockEquiv u.1 v.1 u.2 v.2 h12 h23 h34
  let hpc := endpoints_mem_p_of_mem_sdiff D hu hv c.2.1 c.2.2.1 c.2.2.2
  have hlt_c := left_lt_right_of_mem_arcs c.2.1
  let a := φ ⟨c.1.1, hpc.1⟩; let d := φ ⟨c.1.2, hpc.2⟩
  have hne : a ≠ d := fun e ↦ hlt_c.ne (congrArg Subtype.val (φ.injective e))
  change (min (φ.symm (min a d)).1 (φ.symm (max a d)).1,
      max (φ.symm (min a d)).1 (φ.symm (max a d)).1) = c.1
  rcases lt_or_gt_of_ne hne with h | h <;>
    [rw [min_eq_left h.le, max_eq_right h.le, φ.symm_apply_apply, φ.symm_apply_apply];
     rw [min_eq_right h.le, max_eq_left h.le, φ.symm_apply_apply, φ.symm_apply_apply]] <;>
    [exact Prod.ext (min_eq_left hlt_c.le) (max_eq_right hlt_c.le);
     exact Prod.ext (min_eq_right hlt_c.le) (max_eq_left hlt_c.le)]

private theorem crossingDeleteArcs_right_inv :
    Function.RightInverse (crossingDeleteArcsInvFun D hu hv h12 h23 h34)
      (crossingDeleteArcsToFun D hu hv h12 h23 h34) := fun c' ↦ by
  apply Subtype.ext
  let p : Fin n → Prop := fun x ↦ x ≠ u.1 ∧ x ≠ u.2 ∧ x ≠ v.1 ∧ x ≠ v.2
  let φ := fiveBlockEquiv u.1 v.1 u.2 v.2 h12 h23 h34
  let y := crossingDeleteArcsInvFun D hu hv h12 h23 h34 c'
  have hlt' := left_lt_right_of_mem_arcs c'.2
  have hxne : (φ.symm c'.1.1).1 ≠ (φ.symm c'.1.2).1 :=
    fun e ↦ hlt'.ne (φ.symm.injective (Subtype.ext e))
  have hs : ∀ {a : Fin n} (ha : p a) (b : {x : Fin n // p x}),
      a = b.1 → (⟨a, ha⟩ : {x : Fin n // p x}) = b := fun _ _ e ↦ Subtype.ext e
  let hpy := endpoints_mem_p_of_mem_sdiff D hu hv y.2.1 y.2.2.1 y.2.2.2
  have hy1 : y.1.1 = min (φ.symm c'.1.1).1 (φ.symm c'.1.2).1 := rfl
  have hy2 : y.1.2 = max (φ.symm c'.1.1).1 (φ.symm c'.1.2).1 := rfl
  change (min (φ ⟨y.1.1, hpy.1⟩) (φ ⟨y.1.2, hpy.2⟩),
      max (φ ⟨y.1.1, hpy.1⟩) (φ ⟨y.1.2, hpy.2⟩)) = c'.1
  rcases lt_or_gt_of_ne hxne with h | h <;>
    [rw [hs _ (φ.symm c'.1.1) (hy1.trans (min_eq_left h.le)),
       hs _ (φ.symm c'.1.2) (hy2.trans (max_eq_right h.le)),
       φ.apply_symm_apply, φ.apply_symm_apply];
     rw [hs _ (φ.symm c'.1.2) (hy1.trans (min_eq_right h.le)),
       hs _ (φ.symm c'.1.1) (hy2.trans (max_eq_left h.le)),
       φ.apply_symm_apply, φ.apply_symm_apply]] <;>
    [exact Prod.ext (min_eq_left hlt'.le) (max_eq_right hlt'.le);
     exact Prod.ext (min_eq_right hlt'.le) (max_eq_left hlt'.le)]

end CrossingDeleteArcs

private def crossingDeleteArcsEquiv {n b : ℕ} (D : PartialMatching n b)
    {u v : Fin n × Fin n} (hu : u ∈ D.arcs) (hv : v ∈ D.arcs)
    (h12 : u.1 < v.1) (h23 : v.1 < u.2) (h34 : u.2 < v.2) :
    {c : Fin n × Fin n // c ∈ D.arcs ∧ c ≠ u ∧ c ≠ v} ≃
      (crossingDeleteMatching D hu hv h12 h23 h34).arcs :=
  ⟨crossingDeleteArcsToFun D hu hv h12 h23 h34, crossingDeleteArcsInvFun D hu hv h12 h23 h34,
    crossingDeleteArcs_left_inv D hu hv h12 h23 h34,
    crossingDeleteArcs_right_inv D hu hv h12 h23 h34⟩

private theorem modTwoRank_crossingDelete {n b : ℕ} (D : PartialMatching n b)
    {u v : Fin n × Fin n} (hu : u ∈ D.arcs) (hv : v ∈ D.arcs)
    (h12 : u.1 < v.1) (h23 : v.1 < u.2) (h34 : u.2 < v.2) :
    modTwoRank (intersectionGraph D) =
      modTwoRank (intersectionGraph (crossingDeleteMatching D hu hv h12 h23 h34)) + 2 := by
  classical
  let D' := crossingDeleteMatching D hu hv h12 h23 h34
  let p : Fin n → Prop := fun x ↦ x ≠ u.1 ∧ x ≠ u.2 ∧ x ≠ v.1 ∧ x ≠ v.2
  let φ := fiveBlockEquiv u.1 v.1 u.2 v.2 h12 h23 h34
  let R := {c : Fin n × Fin n // c ∈ D.arcs ∧ c ≠ u ∧ c ≠ v}
  have huv_ne : u ≠ v := fun e ↦ lt_irrefl _ (e ▸ h12)
  have hcross_uv : AreCrossing u v := Or.inl ⟨h12, h23, h34⟩
  let eSplit : R ⊕ Fin 2 ≃ D.arcs :=
    { toFun := fun s ↦ match s with
        | Sum.inl c => ⟨c.1, c.2.1⟩ | Sum.inr 0 => ⟨u, hu⟩ | Sum.inr 1 => ⟨v, hv⟩
      invFun := fun c ↦ if hcu : c.1 = u then Sum.inr 0
        else if hcv : c.1 = v then Sum.inr 1 else Sum.inl ⟨c.1, c.2, hcu, hcv⟩
      left_inv := fun s ↦ by
        rcases s with ⟨c, _, hcu, hcv⟩ | i <;> [simp [hcu,
          hcv]; (fin_cases i <;> simp [huv_ne.symm])]
      right_inv := fun c ↦ by
        dsimp only; split_ifs with h1 h2; exacts [Subtype.ext h1.symm, Subtype.ext h2.symm, rfl] }
  let A : Matrix D.arcs D.arcs (ZMod 2) := (intersectionGraph D).adjMatrix (ZMod 2)
  let A'' : Matrix R R (ZMod 2) :=
    A.submatrix (fun c : R ↦ ⟨c.1, c.2.1⟩) (fun c : R ↦ ⟨c.1, c.2.1⟩)
  let B : Matrix R (Fin 2) (ZMod 2) :=
    Matrix.of fun c i ↦ if i = 0 then indZ2 (AreCrossing c.1 u) else indZ2 (AreCrossing c.1 v)
  let J : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1
  have hblock : A.submatrix eSplit eSplit = Matrix.fromBlocks A'' B Bᵀ J := by
    have hsymm : ∀ x y : Fin n × Fin n, AreCrossing x y = AreCrossing y x :=
      fun x y ↦ propext ⟨AreCrossing.symm, AreCrossing.symm⟩
    ext s t; rcases s with c₁ | i <;> rcases t with c₂ | j
    · rfl
    · fin_cases j <;> simp [A, B, eSplit, SimpleGraph.adjMatrix_apply, indZ2]
    · fin_cases i <;> simp [A, B, eSplit, SimpleGraph.adjMatrix_apply, indZ2, hsymm]
    · fin_cases i <;> fin_cases j <;>
        simp [A, J, eSplit, SimpleGraph.adjMatrix_apply, hcross_uv, hcross_uv.symm]
  have hrankD : modTwoRank (intersectionGraph D) = (A'' - B * J * Bᵀ).rank + 2 := by
    rw [modTwoRank_def, ← Matrix.rank_submatrix A eSplit eSplit, hblock]
    exact rank_fromBlocks_swap_two A'' B
  have hp_c : ∀ c : R, p c.1.1 ∧ p c.1.2 := fun c ↦
    endpoints_mem_p_of_mem_sdiff D hu hv c.2.1 c.2.2.1 c.2.2.2
  let eArcs : R ≃ D'.arcs := crossingDeleteArcsEquiv D hu hv h12 h23 h34
  have he_val : ∀ c : R, (eArcs c).1 = (min (φ ⟨c.1.1, (hp_c c).1⟩) (φ ⟨c.1.2, (hp_c c).2⟩),
      max (φ ⟨c.1.1, (hp_c c).1⟩) (φ ⟨c.1.2, (hp_c c).2⟩)) := fun _ ↦ rfl
  have hBu : ∀ c : R, B c 0 = indZ2 (u.1 < c.1.1 ∧ c.1.1 < u.2) +
      indZ2 (u.1 < c.1.2 ∧ c.1.2 < u.2) := fun c ↦ by
    have hp1 := (hp_c c).1; have hp2 := (hp_c c).2
    simp only [B, Matrix.of_apply, ↓reduceIte]
    rw [indZ2_areCrossing_of_lt (left_lt_right_of_mem_arcs c.2.1) (left_lt_right_of_mem_arcs hu)
      hp1.1 hp1.2.1 hp2.1 hp2.2.1,
      indZ2_interval_eq_add (left_lt_right_of_mem_arcs hu) hp1.1 hp1.2.1,
      indZ2_interval_eq_add (left_lt_right_of_mem_arcs hu) hp2.1 hp2.2.1]; ring
  have hBv : ∀ c : R, B c 1 = indZ2 (v.1 < c.1.1 ∧ c.1.1 < v.2) +
      indZ2 (v.1 < c.1.2 ∧ c.1.2 < v.2) := fun c ↦ by
    have hp1 := (hp_c c).1; have hp2 := (hp_c c).2
    have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
    simp only [B, Matrix.of_apply, h10, ↓reduceIte]
    rw [indZ2_areCrossing_of_lt (left_lt_right_of_mem_arcs c.2.1) (left_lt_right_of_mem_arcs hv)
      hp1.2.2.1 hp1.2.2.2 hp2.2.2.1 hp2.2.2.2,
      indZ2_interval_eq_add (left_lt_right_of_mem_arcs hv) hp1.2.2.1 hp1.2.2.2,
      indZ2_interval_eq_add (left_lt_right_of_mem_arcs hv) hp2.2.2.1 hp2.2.2.2]; ring
  have hJ00 : J 0 0 = 0 := rfl; have hJ01 : J 0 1 = 1 := rfl
  have hJ10 : J 1 0 = 1 := rfl; have hJ11 : J 1 1 = 0 := rfl
  have hsub' : ((intersectionGraph D').adjMatrix (ZMod 2)).submatrix eArcs eArcs =
      A'' - B * J * Bᵀ := by
    ext c₁ c₂
    by_cases heq : c₁ = c₂
    · subst heq
      have hdiag : ((intersectionGraph D').adjMatrix (ZMod 2)).submatrix eArcs eArcs c₁ c₁ = 0 :=
        by simp [SimpleGraph.adjMatrix_apply]
      have hA_diag : A'' c₁ c₁ = 0 := by simp [A'', A, SimpleGraph.adjMatrix_apply]
      have hBJB_diag : (B * J * Bᵀ) c₁ c₁ = 0 := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
          hJ00, hJ01, hJ10, hJ11, mul_zero, zero_add, add_zero, mul_one]
        rw [mul_comm (B c₁ 1) (B c₁ 0)]; exact zmod2_add_self _
      rw [Matrix.sub_apply, hdiag, hA_diag, hBJB_diag, sub_zero]
    · have hc_ne : c₁.1 ≠ c₂.1 := fun e ↦ heq (Subtype.ext e)
      have hc1D := c₁.2.1; have hc2D := c₂.2.1
      have h11 := fst_ne_fst_of_mem_arcs_ne hc1D hc2D hc_ne
      have h12' := fst_ne_snd_of_mem_arcs hc1D hc2D
      have h21 := (fst_ne_snd_of_mem_arcs hc2D hc1D).symm
      have h22 := snd_ne_snd_of_mem_arcs_ne hc1D hc2D hc_ne
      let P := {x : Fin n // p x}
      let x₁ : P := ⟨c₁.1.1, (hp_c c₁).1⟩; let x₂ : P := ⟨c₁.1.2, (hp_c c₁).2⟩
      let y₁ : P := ⟨c₂.1.1, (hp_c c₂).1⟩; let y₂ : P := ⟨c₂.1.2, (hp_c c₂).2⟩
      have hinj : ∀ {a b : {x : Fin n // p x}}, a.1 ≠ b.1 → φ a ≠ φ b :=
        fun h e ↦ h (congrArg Subtype.val (φ.injective e))
      have hLHS : ((intersectionGraph D').adjMatrix (ZMod 2)).submatrix eArcs eArcs c₁ c₂ =
          indZ2 (φ x₁ < φ y₁) + indZ2 (φ x₂ < φ y₁) +
            indZ2 (φ x₁ < φ y₂) + indZ2 (φ x₂ < φ y₂) := by
        simp only [Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply, intersectionGraph_adj,
          he_val c₁, he_val c₂]
        exact indZ2_areCrossing_minmax (hinj (left_lt_right_of_mem_arcs hc1D).ne)
          (hinj (left_lt_right_of_mem_arcs hc2D).ne) (hinj h11) (hinj h12') (hinj h21) (hinj h22)
      have hA : A'' c₁ c₂ = indZ2 (x₁.1 < y₁.1) + indZ2 (x₂.1 < y₁.1) +
          indZ2 (x₁.1 < y₂.1) + indZ2 (x₂.1 < y₂.1) := by
        simp only [A'', A, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply,
          intersectionGraph_adj]
        exact indZ2_areCrossing_of_lt (left_lt_right_of_mem_arcs hc1D)
          (left_lt_right_of_mem_arcs hc2D) h11 h12' h21 h22
      have hBJB : (B * J * Bᵀ) c₁ c₂ = B c₁ 0 * B c₂ 1 + B c₁ 1 * B c₂ 0 := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
          hJ00, hJ01, hJ10, hJ11]; ring
      have hdiff : ((intersectionGraph D').adjMatrix (ZMod 2)).submatrix eArcs eArcs c₁ c₂ -
          A'' c₁ c₂ = (B * J * Bᵀ) c₁ c₂ := by
        have hrearr : ∀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ZMod 2, (a₁ + a₂ + a₃ + a₄) -
            (b₁ + b₂ + b₃ + b₄) = (a₁ - b₁) + (a₂ - b₂) + (a₃ - b₃) + (a₄ - b₄) :=
          fun _ _ _ _ _ _ _ _ ↦ by ring
        rw [hLHS, hA, hBJB, hBu c₁, hBv c₁, hBu c₂, hBv c₂, hrearr,
          indZ2_fiveBlockEquiv_sub h12 h23 h34 (p := x₁) (q := y₁),
          indZ2_fiveBlockEquiv_sub h12 h23 h34 (p := x₂) (q := y₁),
          indZ2_fiveBlockEquiv_sub h12 h23 h34 (p := x₁) (q := y₂),
          indZ2_fiveBlockEquiv_sub h12 h23 h34 (p := x₂) (q := y₂)]; ring
      rw [Matrix.sub_apply, zmod2_sub_eq_add, ← hdiff]; ring
  rw [hrankD, modTwoRank_def, ← Matrix.rank_submatrix _ eArcs eArcs, hsub']

private theorem even_modTwoRank_and_add_orbitCount :
    ∀ (b n : ℕ) [NeZero n] (D : PartialMatching n b),
      Even (modTwoRank (intersectionGraph D)) ∧
        modTwoRank (intersectionGraph D) + TauCeti.orbitCount (finRotate n * D.val) = b + 1 := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro n _ D
    classical
    by_cases hcross : IsCrossingless D
    · have hr : modTwoRank (intersectionGraph D) = 0 := by
        have hev : (intersectionGraph D).adjMatrix (ZMod 2) = 0 := by
          ext c₁ c₂; simp [SimpleGraph.adjMatrix_apply, show intersectionGraph D = ⊥ from hcross]
        rw [modTwoRank_def, hev, Matrix.rank_zero]
      rw [hr, zero_add, orbitCount_finRotate_mul_of_isCrossingless hcross]; exact ⟨Even.zero, rfl⟩
    · have hex : ∃ u ∈ D.arcs, ∃ v ∈ D.arcs, u.1 < v.1 ∧ v.1 < u.2 ∧ u.2 < v.2 := by
        rw [isCrossingless_iff_no_crossing] at hcross; push Not at hcross
        obtain ⟨u, hu, v, hv, huv⟩ := hcross
        rcases (areCrossing_def u v).mp huv with h | h <;>
          [exact ⟨u, hu, v, hv, h⟩; exact ⟨v, hv, u, hu, h⟩]
      obtain ⟨u, hu, v, hv, h12, h23, h34⟩ := hex
      have huv_ne : u ≠ v := fun e ↦ lt_irrefl _ (e ▸ h12)
      have hb2_le : 2 ≤ b := by
        rw [← D.card_arcs_eq, ← Finset.card_pair huv_ne]
        exact Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hu, by simpa using hv⟩)
      have h12' := Fin.lt_def.mp h12; have h23' := Fin.lt_def.mp h23
      have h34' := Fin.lt_def.mp h34; have h4n' := v.2.isLt
      have h4_le : 4 ≤ n := by omega
      rcases eq_or_lt_of_le h4_le with rfl | hn4
      · have hu_eq : u = (0, 2) := by ext <;> simp <;> omega
        have hv_eq : v = (1, 3) := by ext <;> simp <;> omega
        subst hu_eq hv_eq
        have hD0 := val_fst_eq_snd_of_mem_arcs hu; have hD1 := val_fst_eq_snd_of_mem_arcs hv
        have hD2 := D.apply_eq_of_apply_eq hD0; have hD3 := D.apply_eq_of_apply_eq hD1
        have hb2 : b = 2 := by
          have harcs_sub : D.arcs ⊆ {(0, 2), (1, 3)} := fun c hc ↦ by
            have hlt := Fin.lt_def.mp (left_lt_right_of_mem_arcs hc)
            have hcval := val_fst_eq_snd_of_mem_arcs hc
            rcases (by have := c.1.isLt; omega :
                c.1.1 = 0 ∨ c.1.1 = 1 ∨ c.1.1 = 2 ∨ c.1.1 = 3) with h | h | h | h
            · have c1 : c.1 = 0 := Fin.ext h
              exact Finset.mem_insert.mpr (Or.inl (Prod.ext c1 (by rw [← hcval, c1, hD0])))
            · have c1 : c.1 = 1 := Fin.ext h
              exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
                (Prod.ext c1 (by rw [← hcval, c1, hD1]))))
            · have c1 : c.1 = 2 := Fin.ext h; have c2 : c.2 = 0 := by rw [← hcval, c1, hD2]
              have hlt' : c.1.1 < c.2.1 := hlt; rw [c1, c2] at hlt'; simp at hlt'
            · have c1 : c.1 = 3 := Fin.ext h; have c2 : c.2 = 1 := by rw [← hcval, c1, hD3]
              have hlt' : c.1.1 < c.2.1 := hlt; rw [c1, c2] at hlt'; simp at hlt'
          have hcard_le := (Finset.card_le_card harcs_sub).trans Finset.card_le_two
          rw [D.card_arcs_eq] at hcard_le; omega
        subst hb2
        exact doubleLine_invariant_fin4 D ⟨hD0, hD1⟩
      · have : NeZero (n - 4) := ⟨by omega⟩
        obtain ⟨hev', hsum'⟩ :=
          ih (b - 2) (by omega) (n - 4) (crossingDeleteMatching D hu hv h12 h23 h34)
        have horb := orbitCount_crossingDelete hn4 D hu hv h12 h23 h34
        have hrank := modTwoRank_crossingDelete D hu hv h12 h23 h34
        exact ⟨hrank ▸ hev'.add ⟨1, rfl⟩, by rw [hrank, horb]; omega⟩

end DoubleLineGenusProof

/-! ### Part A: General double-line genus theorems -/

section DoubleLineGenusTheorems

variable {n b : ℕ}

/-- Every nonempty chord diagram (`[NeZero n]`) has at least one double-line closed loop
(`1 ≤ TauCeti.orbitCount (finRotate n * D.val)`). -/
theorem one_le_orbitCount_finRotate_mul [NeZero n] (D : PartialMatching n b) :
    1 ≤ TauCeti.orbitCount (finRotate n * D.val) :=
  Equiv.Perm.orbitCount_pos (finRotate n * D.val)

/-- General double-line loop identity: `2 * genus D + TauCeti.orbitCount (finRotate n * D.val) =
b + 1` for every linear chord diagram `D : PartialMatching n b` with `[NeZero n]`. -/
theorem two_mul_genus_add_orbitCount_finRotate_mul [NeZero n] (D : PartialMatching n b) :
    2 * genus D + TauCeti.orbitCount (finRotate n * D.val) = b + 1 := by
  obtain ⟨⟨k, hk⟩, hsum⟩ := even_modTwoRank_and_add_orbitCount b n D
  rw [show 2 * genus D = modTwoRank (intersectionGraph D) by rw [genus_def, hk]; omega, hsum]

/-- Parity divisibility for the double-line genus formula: `2 ∣ b - (L - 1)` where
`L = TauCeti.orbitCount (finRotate n * D.val)`. -/
theorem two_dvd_sub_orbitCount_finRotate_mul [NeZero n] (D : PartialMatching n b) :
    2 ∣ b - (TauCeti.orbitCount (finRotate n * D.val) - 1) := by
  have := one_le_orbitCount_finRotate_mul D
  have := two_mul_genus_add_orbitCount_finRotate_mul D; exact ⟨genus D, by omega⟩

/-- General double-line genus formula ($g = (P - L)/2$): `genus D = (b - (L - 1)) / 2` for every
`n, b` with `[NeZero n]` and `D : PartialMatching n b`. -/
theorem genus_eq_doubleLine_formula [NeZero n] (D : PartialMatching n b) :
    genus D = (b - (TauCeti.orbitCount (finRotate n * D.val) - 1)) / 2 := by
  have := one_le_orbitCount_finRotate_mul D
  have := two_mul_genus_add_orbitCount_finRotate_mul D; omega

end DoubleLineGenusTheorems

/-! ### Part B: Full 6-motif non-vacuity witness (Section 2.3 and Figure 4) -/

section MotifGalleryWitness

/-- Crossingless 25-base, 6-chord secondary structure
`[(1, 16), (3, 8), (5, 7), (11, 13), (18, 23), (20, 21)]` realizing all six structural motifs:
dangling ends (`0`, `24`), non-dangling exterior loop (`17`), multiloop (`2`), bulge (`4`), hairpin
loop (`6`), and interior loop (`19`). -/
def motifGalleryDiagram : PartialMatching 25 6 :=
  let f : Fin 25 → Fin 25 := fun x ↦
    match x.1 with
    | 1 => 16 | 16 => 1 | 3 => 8 | 8 => 3 | 5 => 7 | 7 => 5
    | 11 => 13 | 13 => 11 | 18 => 23 | 23 => 18 | 20 => 21 | 21 => 20 | _ => x
  ⟨⟨f, f, fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩,
    fun x ↦ by fin_cases x <;> rfl, by decide⟩

/-- The chord set of `motifGalleryDiagram` is
`{(1, 16), (3, 8), (5, 7), (11, 13), (18, 23), (20, 21)}`. -/
theorem motifGalleryDiagram_arcs :
    motifGalleryDiagram.arcs = {(1, 16), (3, 8), (5, 7), (11, 13), (18, 23), (20, 21)} := by
  let A : Finset (Fin 25 × Fin 25) := {(1, 16), (3, 8), (5, 7), (11, 13), (18, 23), (20, 21)}
  refine (Finset.eq_of_subset_of_card_le (fun c hc ↦ ?_)
    (motifGalleryDiagram.card_arcs_eq.trans_le (by decide : 6 ≤ A.card))).symm
  rcases (by simpa [A] using hc : c = (1, 16) ∨ c = (3, 8) ∨ c = (5, 7) ∨
      c = (11, 13) ∨ c = (18, 23) ∨ c = (20, 21)) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact mem_arcs_iff_lt_val.mpr (by decide)

private theorem motifGallery_mem_arcs_cases {c : Fin 25 × Fin 25}
    (hc : c ∈ motifGalleryDiagram.arcs) :
    c = (1, 16) ∨ c = (3, 8) ∨ c = (5, 7) ∨ c = (11, 13) ∨ c = (18, 23) ∨ c = (20, 21) := by
  rw [motifGalleryDiagram_arcs] at hc; simpa using hc

/-- `motifGalleryDiagram` is crossingless. -/
theorem isCrossingless_motifGalleryDiagram : IsCrossingless motifGalleryDiagram := by
  rw [isCrossingless_iff_no_crossing]; intro c₁ hc₁ c₂ hc₂
  rcases motifGallery_mem_arcs_cases hc₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases motifGallery_mem_arcs_cases hc₂ with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem mem_segmentPartition_of_closed_local {n b : ℕ} {D : PartialMatching n b}
    {S : Finset (Fin n × Fin n)} {a₀ : Fin n × Fin n} (ha₀ : a₀ ∈ S) (hsub : S ⊆ D.arcs)
    (hconn : ∀ c ∈ S, Relation.EqvGen (SegStep D) a₀ c)
    (hclosed : ∀ u ∈ S, ∀ v ∈ D.arcs, v ∉ S → ¬ SegStep D u v ∧ ¬ SegStep D v u) :
    S ∈ (segmentPartition D).parts := by
  have heqv_mem : ∀ {x y}, Relation.EqvGen (SegStep D) x y → (x ∈ S ↔ y ∈ S) := fun h ↦ by
    induction h with
    | rel u v huv =>
      obtain ⟨hu, hv, _⟩ := (segStep_def D u v).mp huv
      exact ⟨fun huS ↦ by_contra fun hvS ↦ (hclosed u huS v hv hvS).1 huv,
        fun hvS ↦ by_contra fun huS ↦ (hclosed v hvS u hu huS).2 huv⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  refine (mem_segmentPartition_parts_iff_exists D S).mpr ⟨a₀, hsub ha₀, ?_⟩
  ext c; simp only [Finset.mem_filter, segSetoid_r_iff]
  exact ⟨fun hc ↦ ⟨hsub hc, hconn c hc⟩, fun ⟨_, hr⟩ ↦ (heqv_mem hr).mp ha₀⟩

private theorem motifGallery_not_segStep {u v : Fin 25 × Fin 25}
    (hu : u ∈ motifGalleryDiagram.arcs) (hv : v ∈ motifGalleryDiagram.arcs)
    (h1 : ¬ (u = (3, 8) ∧ v = (5, 7))) (h2 : ¬ (u = (18, 23) ∧ v = (20, 21))) :
    ¬ SegStep motifGalleryDiagram u v := by
  intro hstep
  obtain ⟨_, _, hlt, hgt, hunobs⟩ := (segStep_def _ _ _).mp hstep
  have ha11 : (11, 13) ∈ motifGalleryDiagram.arcs := by rw [motifGalleryDiagram_arcs]; decide
  have ha3 : (3, 8) ∈ motifGalleryDiagram.arcs := by rw [motifGalleryDiagram_arcs]; decide
  have hobs11 : ∀ c, c = (3, 8) ∨ c = (5, 7) → IsChordObstructed motifGalleryDiagram (1, 16) c :=
    fun c hc ↦ (isChordObstructed_def _ _ _).mpr ⟨(11, 13), ha11,
      Or.inl ((mem_chordBetweenSet_iff _ _ 11).mpr (Or.inr (by rcases hc with rfl | rfl <;>
        simp [Set.uIoo])))⟩
  rcases motifGallery_mem_arcs_cases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases motifGallery_mem_arcs_cases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
  first
  | exact absurd ⟨rfl, rfl⟩ h1 | exact absurd ⟨rfl, rfl⟩ h2
  | (rw [Fin.lt_def] at hlt hgt; dsimp only at hlt hgt; omega)
  | exact hunobs (hobs11 _ (Or.inl rfl)) | exact hunobs (hobs11 _ (Or.inr rfl))
  | exact hunobs ((isChordObstructed_def _ _ _).mpr ⟨(3, 8), ha3,
      Or.inl ((mem_chordBetweenSet_iff _ _ 3).mpr (Or.inl (by simp [Set.uIoo])))⟩)

private theorem motifGallery_seg_singleton {a : Fin 25 × Fin 25}
    (ha1 : a = (1, 16) ∨ a = (11, 13)) :
    ({a} : Finset (Fin 25 × Fin 25)) ∈ (segmentPartition motifGalleryDiagram).parts := by
  have ha : a ∈ motifGalleryDiagram.arcs := by
    rw [motifGalleryDiagram_arcs]; rcases ha1 with rfl | rfl <;> decide
  refine mem_segmentPartition_of_closed_local (Finset.mem_singleton_self a)
    (Finset.singleton_subset_iff.mpr ha)
    (fun c hc ↦ by rw [Finset.mem_singleton.mp hc]; exact Relation.EqvGen.refl a)
    (fun u hu v hv _ ↦ ?_)
  rw [Finset.mem_singleton.mp hu]
  rcases ha1 with rfl | rfl <;>
    exact ⟨motifGallery_not_segStep ha hv (fun ⟨e, _⟩ ↦ absurd e (by decide))
      (fun ⟨e, _⟩ ↦ absurd e (by decide)),
      motifGallery_not_segStep hv ha (fun ⟨_, e⟩ ↦ absurd e (by decide))
      (fun ⟨_, e⟩ ↦ absurd e (by decide))⟩

private theorem motifGallery_seg_pair {a b : Fin 25 × Fin 25}
    (hab : (a, b) = ((3, 8), (5, 7)) ∨ (a, b) = ((18, 23), (20, 21))) :
    ({a, b} : Finset (Fin 25 × Fin 25)) ∈ (segmentPartition motifGalleryDiagram).parts := by
  have hbasic : a ∈ motifGalleryDiagram.arcs ∧ b ∈ motifGalleryDiagram.arcs ∧ a.1 < b.1 ∧
      b.2 < a.2 ∧ ∀ w ∈ motifGalleryDiagram.arcs,
        w.1 ∉ chordBetweenSet a b ∧ w.2 ∉ chordBetweenSet a b := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      refine ⟨by rw [motifGalleryDiagram_arcs]; decide, by rw [motifGalleryDiagram_arcs]; decide,
        by decide, by decide, fun w hw ↦ ?_⟩ <;>
      · rcases motifGallery_mem_arcs_cases hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [mem_chordBetweenSet_iff, Set.uIoo]
  obtain ⟨ha, hb, hlt, hgt, hno⟩ := hbasic
  have hstep : SegStep motifGalleryDiagram a b :=
    (segStep_def _ _ _).mpr ⟨ha, hb, hlt, hgt, fun ⟨w, hw, hm⟩ ↦ hm.elim (hno w hw).1 (hno w hw).2⟩
  refine mem_segmentPartition_of_closed_local (Finset.mem_insert_self a {b})
    (Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩)
    (fun c hc ↦ by
      rcases Finset.mem_insert.mp hc with rfl | hc' <;>
        [exact Relation.EqvGen.refl _;
         (rw [Finset.mem_singleton.mp hc']; exact Relation.EqvGen.rel _ _ hstep)])
    (fun u hu v hv hvS ↦ ?_)
  have huD : u ∈ motifGalleryDiagram.arcs :=
    (Finset.mem_insert.mp hu).elim (fun e ↦ e ▸ ha) fun e ↦ Finset.mem_singleton.mp e ▸ hb
  have h1 : ¬ (u = (3, 8) ∧ v = (5, 7)) ∧ ¬ (u = (18, 23) ∧ v = (20, 21)) ∧
      ¬ (v = (3, 8) ∧ u = (5, 7)) ∧ ¬ (v = (18, 23) ∧ u = (20, 21)) := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun ⟨_, h⟩ ↦ by subst h; exact hvS (by decide),
        fun ⟨h, _⟩ ↦ by subst h; exact absurd hu (by decide),
        fun ⟨h, _⟩ ↦ by subst h; exact hvS (by decide),
        fun ⟨_, h⟩ ↦ by subst h; exact absurd hu (by decide)⟩
    · exact ⟨fun ⟨h, _⟩ ↦ by subst h; exact absurd hu (by decide),
        fun ⟨_, h⟩ ↦ by subst h; exact hvS (by decide),
        fun ⟨_, h⟩ ↦ by subst h; exact absurd hu (by decide),
        fun ⟨h, _⟩ ↦ by subst h; exact hvS (by decide)⟩
  exact ⟨motifGallery_not_segStep huD hv h1.1 h1.2.1,
    motifGallery_not_segStep hv huD h1.2.2.1 h1.2.2.2⟩

private theorem motifGallery_seg1 :
    ({(1, 16)} : Finset (Fin 25 × Fin 25)) ∈ (segmentPartition motifGalleryDiagram).parts :=
  motifGallery_seg_singleton (Or.inl rfl)

private theorem motifGallery_seg2 :
    ({(3, 8), (5, 7)} : Finset (Fin 25 × Fin 25)) ∈
      (segmentPartition motifGalleryDiagram).parts := motifGallery_seg_pair (Or.inl rfl)

private theorem motifGallery_seg3 :
    ({(11, 13)} : Finset (Fin 25 × Fin 25)) ∈ (segmentPartition motifGalleryDiagram).parts :=
  motifGallery_seg_singleton (Or.inr rfl)

private theorem motifGallery_seg4 :
    ({(18, 23), (20, 21)} : Finset (Fin 25 × Fin 25)) ∈
      (segmentPartition motifGalleryDiagram).parts := motifGallery_seg_pair (Or.inr rfl)

private theorem motifGallery_part_cases {P : Finset (Fin 25 × Fin 25)}
    (hP : P ∈ (segmentPartition motifGalleryDiagram).parts) :
    P = {(1, 16)} ∨ P = {(3, 8), (5, 7)} ∨ P = {(11, 13)} ∨ P = {(18, 23), (20, 21)} := by
  let seg := segmentPartition motifGalleryDiagram
  obtain ⟨c, hcP⟩ := nonempty_of_mem_segmentPartition hP
  rcases motifGallery_mem_arcs_cases (seg.le hP hcP) with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (seg.eq_of_mem_parts hP motifGallery_seg1 hcP (by decide))
  · exact Or.inr (Or.inl (seg.eq_of_mem_parts hP motifGallery_seg2 hcP (by decide)))
  · exact Or.inr (Or.inl (seg.eq_of_mem_parts hP motifGallery_seg2 hcP (by decide)))
  · exact Or.inr (Or.inr (Or.inl (seg.eq_of_mem_parts hP motifGallery_seg3 hcP (by decide))))
  · exact Or.inr (Or.inr (Or.inr (seg.eq_of_mem_parts hP motifGallery_seg4 hcP (by decide))))
  · exact Or.inr (Or.inr (Or.inr (seg.eq_of_mem_parts hP motifGallery_seg4 hcP (by decide))))

/-- Base `0` is a dangling end of `motifGalleryDiagram`. -/
theorem isDanglingEnd_motifGalleryDiagram_0 : IsDanglingEnd motifGalleryDiagram 0 :=
  ⟨by decide, ⟨(1, 16), by rw [motifGalleryDiagram_arcs]; decide⟩,
    Or.inl fun y hy ↦ by fin_cases y <;> revert hy <;> decide⟩

/-- Base `24` is a dangling end of `motifGalleryDiagram`. -/
theorem isDanglingEnd_motifGalleryDiagram_24 : IsDanglingEnd motifGalleryDiagram 24 :=
  ⟨by decide, ⟨(1, 16), by rw [motifGalleryDiagram_arcs]; decide⟩,
    Or.inr fun y hy ↦ by fin_cases y <;> revert hy <;> decide⟩

/-- Base `17` lies in the exterior loop of `motifGalleryDiagram` and is not a dangling end. -/
theorem isExteriorLoopBase_and_not_dangling_motifGalleryDiagram_17 :
    IsExteriorLoopBase motifGalleryDiagram 17 ∧ ¬ IsDanglingEnd motifGalleryDiagram 17 := by
  refine ⟨⟨by decide, fun c hc ⟨h1, h2⟩ ↦ ?_⟩, fun ⟨_, _, h⟩ ↦ ?_⟩
  · rcases motifGallery_mem_arcs_cases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      revert h1 h2 <;> decide
  · rcases h with hl | hr <;>
      [exact absurd (hl 1 (by decide)) (by decide); exact absurd (hr 18 (by decide)) (by decide)]

/-- Base `2` lies in a multiloop of `motifGalleryDiagram` (nested in `{(1, 16)}` and outside
child segments `{(3, 8), (5, 7)}` and `{(11, 13)}`). -/
theorem isMultiloopBase_motifGalleryDiagram_2 : IsMultiloopBase motifGalleryDiagram 2 := by
  refine ⟨by decide, {(1, 16)}, motifGallery_seg1, fun c hc ↦ ?_, ?_, fun S' hS' ⟨c', hc',
    hcx⟩ ↦ ?_⟩
  · rw [Finset.mem_singleton.mp hc]; exact ⟨by decide, by decide⟩
  · refine Finset.one_lt_card.mpr ⟨{(3, 8), (5, 7)}, ?_, {(11, 13)}, ?_, by decide⟩
    · rw [mem_childSegments_iff]; refine ⟨motifGallery_seg2, fun c' hc' c hc ↦ ?_⟩
      rw [Finset.mem_singleton.mp hc]
      rcases (by simpa using hc' : c' = (3, 8) ∨ c' = (5, 7)) with rfl | rfl <;> decide
    · rw [mem_childSegments_iff]; refine ⟨motifGallery_seg3, fun c' hc' c hc ↦ ?_⟩
      rw [Finset.mem_singleton.mp hc', Finset.mem_singleton.mp hc]; decide
  · obtain ⟨hS'_part, hS'_nest⟩ := (mem_childSegments_iff _ _ _).mp hS'
    rcases motifGallery_part_cases hS'_part with rfl | rfl | rfl | rfl
    · exact absurd (hS'_nest (1, 16) (by decide) (1, 16) (by decide)).1 (by decide)
    · rcases (by simpa using hc' : c' = (3, 8) ∨ c' = (5, 7)) with rfl | rfl <;>
        exact absurd hcx (by decide)
    · rw [Finset.mem_singleton.mp hc'] at hcx; exact absurd hcx (by decide)
    · exact absurd (hS'_nest (18, 23) (by decide) (1, 16) (by decide)).2 (by decide)

/-- Base `4` lies in a bulge of `motifGalleryDiagram` between consecutive chords `(3, 8)` and
`(5, 7)`. -/
theorem isBulgeBase_motifGalleryDiagram_4 : IsBulgeBase motifGalleryDiagram 4 := by
  refine ⟨by decide, {(3, 8), (5, 7)}, motifGallery_seg2, (3, 8), (5, 7), ?_,
    Or.inl ⟨by decide, by decide⟩, Or.inl ⟨⟨4, by decide, by decide⟩, ?_⟩⟩
  · refine ⟨Finset.mem_insert_self _ _, by decide, by decide, fun c hc ↦ ?_⟩
    rcases (by simpa using hc : c = (3, 8) ∨ c = (5, 7)) with rfl | rfl <;>
      [exact Or.inl le_rfl; exact Or.inr le_rfl]
  · rintro ⟨z, hz1, hz2⟩; rw [Fin.lt_def] at hz1 hz2; dsimp only at hz1 hz2; omega

/-- Base `6` lies in a hairpin loop of `motifGalleryDiagram` inside segment `{(3, 8), (5, 7)}`. -/
theorem isHairpinBase_motifGalleryDiagram_6 : IsHairpinBase motifGalleryDiagram 6 := by
  refine ⟨by decide, {(3, 8), (5, 7)}, motifGallery_seg2, fun c hc ↦ ?_, fun S' hS' hnest ↦ ?_⟩
  · rcases (by simpa using hc : c = (3, 8) ∨ c = (5, 7)) with rfl | rfl <;>
      exact ⟨by decide, by decide⟩
  · rcases motifGallery_part_cases hS' with rfl | rfl | rfl | rfl
    · exact absurd (hnest (1, 16) (by decide) (3, 8) (by decide)).1 (by decide)
    · exact absurd (hnest (3, 8) (by decide) (3, 8) (by decide)).1 (by decide)
    · exact absurd (hnest (11, 13) (Finset.mem_singleton_self _) (5, 7) (by decide)).2 (by decide)
    · exact absurd (hnest (18, 23) (Finset.mem_insert_self _ _) (5, 7) (by decide)).2 (by decide)

/-- Base `19` lies in an interior loop of `motifGalleryDiagram` between consecutive chords
`(18, 23)` and `(20, 21)`. -/
theorem isInteriorLoopBase_motifGalleryDiagram_19 :
    IsInteriorLoopBase motifGalleryDiagram 19 := by
  refine ⟨by decide, {(18, 23), (20, 21)}, motifGallery_seg4, (18, 23), (20, 21), ?_,
    Or.inl ⟨by decide, by decide⟩, ⟨19, by decide, by decide⟩, ⟨22, by decide, by decide⟩⟩
  refine ⟨Finset.mem_insert_self _ _, by decide, by decide, fun c hc ↦ ?_⟩
  rcases (by simpa using hc : c = (18, 23) ∨ c = (20, 21)) with rfl | rfl <;>
    [exact Or.inl le_rfl; exact Or.inr le_rfl]

end MotifGalleryWitness

end Papers.arxiv_2512_19939
