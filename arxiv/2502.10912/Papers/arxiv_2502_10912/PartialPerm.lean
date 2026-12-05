/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Colarusso, Sam Evens, "Orbits on a
   product of two flags and a line and the Bruhat order, I", arXiv:2502.10912,
   https://arxiv.org/abs/2502.10912, DOI: https://doi.org/10.1016/j.jpaa.2025.108100. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.PEquiv
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Strict Partial Permutations ($\mathcal{I}_n$)

Definition and enumeration of strict partial permutations (`StrictPartialPerm`) modeling
$\mathcal{I}_n$ in Section 4 (`\label{s:models}`, Proposition `\label{p:strictly}`) of
Colarusso--Evens (`arXiv:2502.10912`).

## Main declarations

* `Papers.arxiv_2502_10912.StrictPartialPerm`: partial bijections `α ≃. α` with strictly proper
  domain and range.
* `StrictPartialPerm.dom`, `StrictPartialPerm.ran`, `StrictPartialPerm.toEquiv`,
  `StrictPartialPerm.ofEquiv`, `StrictPartialPerm.equivSigmaEquiv`,
  `StrictPartialPerm.card_strictPartialPerm`: fiber classification and exact cardinality
  $\sum_{r=0}^{n-1} \binom{n}{r}^2 r!$.
* `StrictPartialPerm.restrictPerm`, `StrictPartialPerm.dom_restrictPerm`,
  `StrictPartialPerm.ran_restrictPerm`: restriction of `w : Equiv.Perm α` outside `w⁻¹(Δ)`.

## Source correspondence

Source file: `Sinew.tex` (`arXiv:2502.10912`):
* Section 4:
  `StrictPartialPerm`, `StrictPartialPerm.card_strictPartialPerm`, `StrictPartialPerm.restrictPerm`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2502_10912

/-- A strict partial permutation on `α`: a partial bijection `α ≃. α` whose domain and range are
strictly proper subsets of `α` (modeling $\mathcal{I}_n$ in Section 4). -/
@[ext]
structure StrictPartialPerm (α : Type*) where
  /-- The underlying partial equivalence on `α`. -/
  toPEquiv : α ≃. α
  /-- Some element lies outside the domain. -/
  dom_ne_univ : ∃ x : α, toPEquiv x = none
  /-- Some element lies outside the range. -/
  ran_ne_univ : ∃ y : α, toPEquiv.symm y = none

namespace StrictPartialPerm
variable {α : Type*}

/-- Decidable equality on strict partial permutations over finite decidable types. -/
instance [Fintype α] [DecidableEq α] : DecidableEq (StrictPartialPerm α) :=
  fun κ₁ κ₂ ↦ decidable_of_iff (∀ x : α, κ₁.toPEquiv x = κ₂.toPEquiv x)
    ⟨fun h ↦ StrictPartialPerm.ext (PEquiv.ext h), fun h _ ↦ h ▸ rfl⟩

/-- The domain finset of a strict partial permutation on a finite type `α`. -/
def dom [Fintype α] (κ : StrictPartialPerm α) : Finset α :=
  Finset.univ.filter fun x ↦ (κ.toPEquiv x).isSome

/-- The range finset of a strict partial permutation on a finite type `α`. -/
def ran [Fintype α] (κ : StrictPartialPerm α) : Finset α :=
  Finset.univ.filter fun y ↦ (κ.toPEquiv.symm y).isSome

@[simp] theorem mem_dom_iff [Fintype α] {κ : StrictPartialPerm α} {x : α} :
    x ∈ κ.dom ↔ (κ.toPEquiv x).isSome := by simp [dom]

@[simp] theorem mem_ran_iff [Fintype α] {κ : StrictPartialPerm α} {y : α} :
    y ∈ κ.ran ↔ (κ.toPEquiv.symm y).isSome := by simp [ran]

/-- The domain of a strict partial permutation is strictly contained in `Finset.univ`. -/
theorem dom_ssubset_univ [Fintype α] (κ : StrictPartialPerm α) : κ.dom ⊂ Finset.univ := by
  rw [Finset.ssubset_univ_iff]; intro heq
  obtain ⟨x, hx⟩ := κ.dom_ne_univ; have : x ∈ κ.dom := heq ▸ Finset.mem_univ x; simp [hx] at this

/-- The range of a strict partial permutation is strictly contained in `Finset.univ`. -/
theorem ran_ssubset_univ [Fintype α] (κ : StrictPartialPerm α) : κ.ran ⊂ Finset.univ := by
  rw [Finset.ssubset_univ_iff]; intro heq
  obtain ⟨y, hy⟩ := κ.ran_ne_univ; have : y ∈ κ.ran := heq ▸ Finset.mem_univ y; simp [hy] at this

/-- The induced bijection `κ.dom ≃ κ.ran`. -/
def toEquiv [Fintype α] (κ : StrictPartialPerm α) : κ.dom ≃ κ.ran where
  toFun x :=
    have hx := mem_dom_iff.mp x.2
    ⟨(κ.toPEquiv x.1).get hx, mem_ran_iff.mpr (by
      rw [(κ.toPEquiv.eq_some_iff).mpr (Option.some_get hx).symm]; rfl)⟩
  invFun y :=
    have hy := mem_ran_iff.mp y.2
    ⟨(κ.toPEquiv.symm y.1).get hy, mem_dom_iff.mpr (by
      rw [(κ.toPEquiv.eq_some_iff).mp (Option.some_get hy).symm]; rfl)⟩
  left_inv x := Subtype.ext (by
    have hx := mem_dom_iff.mp x.2
    simp [(κ.toPEquiv.eq_some_iff).mpr (Option.some_get hx).symm])
  right_inv y := Subtype.ext (by
    have hy := mem_ran_iff.mp y.2
    simp [(κ.toPEquiv.eq_some_iff).mp (Option.some_get hy).symm])

/-- Construct a `StrictPartialPerm α` from proper subsets `A, B ⊂ Finset.univ` and `e : A ≃ B`. -/
def ofEquiv [Fintype α] [DecidableEq α] {A B : Finset α}
    (hA : A ⊂ Finset.univ) (hB : B ⊂ Finset.univ) (e : A ≃ B) : StrictPartialPerm α where
  toPEquiv :=
    { toFun := fun x ↦ if hx : x ∈ A then some (e ⟨x, hx⟩).1 else none
      invFun := fun y ↦ if hy : y ∈ B then some (e.symm ⟨y, hy⟩).1 else none
      inv := fun a b ↦ by
        split_ifs with hb ha ha
        · refine ⟨fun h ↦ by obtain rfl : (e.symm ⟨b, hb⟩).1 = a := Option.some.inj h; simp,
            fun h ↦ by have he : e ⟨a, ha⟩ = ⟨b, hb⟩ := Subtype.ext (Option.some.inj h)
                       rw [← he, e.symm_apply_apply]⟩
        · exact ⟨fun h ↦ absurd (Option.some.inj h ▸ (e.symm ⟨b, hb⟩).2) ha, fun h ↦ by simp at h⟩
        · exact ⟨fun h ↦ by simp at h, fun h ↦ absurd (Option.some.inj h ▸ (e ⟨a, ha⟩).2) hb⟩
        · simp }
  dom_ne_univ := by obtain ⟨x, -, hx⟩ := Finset.exists_of_ssubset hA; exact ⟨x, by simp [hx]⟩
  ran_ne_univ := by
    obtain ⟨y, -, hy⟩ := Finset.exists_of_ssubset hB; exact ⟨y, by dsimp [PEquiv.symm]; simp [hy]⟩

private lemma sigma_equiv_eq {P : Finset α → Prop}
    {A₁ A₂ : {A : Finset α // P A}} {B₁ B₂ : {B : Finset α // P B}}
    {e₁ : A₁.1 ≃ B₁.1} {e₂ : A₂.1 ≃ B₂.1} (hA : A₁ = A₂) (hB : B₁ = B₂)
    (he : ∀ x (hx₁ : x ∈ A₁.1) (hx₂ : x ∈ A₂.1), (e₁ ⟨x, hx₁⟩).1 = (e₂ ⟨x, hx₂⟩).1) :
    (⟨A₁, B₁, e₁⟩ : Σ A : {A // P A}, Σ B : {B // P B}, (A.1 ≃ B.1)) = ⟨A₂, B₂, e₂⟩ := by
  subst hA; subst hB; congr 1; congr 1; ext ⟨x, hx⟩; exact he x hx hx

/-- Equivalence classifying `StrictPartialPerm α` by proper domain, proper range, and bijection. -/
def equivSigmaEquiv (α : Type*) [Fintype α] [DecidableEq α] :
    StrictPartialPerm α ≃
      Σ A : {A : Finset α // A ≠ Finset.univ},
        Σ B : {B : Finset α // B ≠ Finset.univ}, (A.1 ≃ B.1) where
  toFun κ := ⟨⟨κ.dom, Finset.ssubset_univ_iff.mp κ.dom_ssubset_univ⟩,
    ⟨κ.ran, Finset.ssubset_univ_iff.mp κ.ran_ssubset_univ⟩, κ.toEquiv⟩
  invFun x := ofEquiv (Finset.ssubset_univ_iff.mpr x.1.2)
    (Finset.ssubset_univ_iff.mpr x.2.1.2) x.2.2
  left_inv κ := by
    ext1; apply PEquiv.ext; intro a; dsimp only [ofEquiv, PEquiv.coe_mk]; split_ifs with ha
    · exact Option.some_get (mem_dom_iff.mp ha)
    · rw [mem_dom_iff] at ha; cases h : κ.toPEquiv a <;> simp_all
  right_inv x := by
    rcases x with ⟨⟨A, hA⟩, ⟨B, hB⟩, e⟩
    have hA' := Finset.ssubset_univ_iff.mpr hA; have hB' := Finset.ssubset_univ_iff.mpr hB
    have hdom : (ofEquiv hA' hB' e).dom = A := by
      ext a; simp only [mem_dom_iff, ofEquiv, PEquiv.coe_mk]; split_ifs with ha <;> simp [ha]
    have hran : (ofEquiv hA' hB' e).ran = B := by
      ext b; simp only [mem_ran_iff, ofEquiv]
      change (if hy : b ∈ B then some (e.symm ⟨b, hy⟩).1 else none).isSome = true ↔ b ∈ B
      split_ifs with hb <;> simp [hb]
    refine sigma_equiv_eq (Subtype.ext hdom) (Subtype.ext hran) fun x hx₁ hx₂ ↦ ?_
    exact Option.some.inj ((Option.some_get (mem_dom_iff.mp hx₁)).trans
      (by simp [ofEquiv, hx₂] : (ofEquiv hA' hB' e).toPEquiv x = some (e ⟨x, hx₂⟩).1))

/-- Finite-type instance on `StrictPartialPerm α`. -/
instance [Fintype α] [DecidableEq α] : Fintype (StrictPartialPerm α) :=
  Fintype.ofEquiv _ (equivSigmaEquiv α).symm

private lemma card_filter_ne_univ_card_eq [Fintype α] [DecidableEq α] {r : ℕ}
    (hr : r < Fintype.card α) :
    (Finset.univ.filter fun A : {A : Finset α // A ≠ Finset.univ} ↦ #A.1 = r).card =
      (Fintype.card α).choose r := by
  rw [← Finset.card_univ (α := α), ← Finset.card_powersetCard r (Finset.univ : Finset α)]
  refine Finset.card_bij (fun A _ ↦ A.1) (fun _ hA ↦
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hA).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) fun A hA ↦ ?_
  rcases Finset.mem_powersetCard.mp hA with ⟨_, hc⟩
  exact ⟨⟨A, fun h ↦ by rw [h, Finset.card_univ] at hc; omega⟩, by simp [hc], rfl⟩

/-- Exact cardinality of `StrictPartialPerm α`: `∑ r < n, (n.choose r)^2 * r.factorial`. -/
theorem card_strictPartialPerm (α : Type*) [Fintype α] [DecidableEq α] :
    Fintype.card (StrictPartialPerm α) =
      ∑ r ∈ Finset.range (Fintype.card α), (Fintype.card α).choose r ^ 2 * r.factorial := by
  rw [Fintype.card_congr (equivSigmaEquiv α), Fintype.card_sigma]; simp_rw [Fintype.card_sigma]
  have hterm : ∀ A : {A : Finset α // A ≠ Finset.univ},
      (∑ B : {B : Finset α // B ≠ Finset.univ}, Fintype.card (A.1 ≃ B.1)) =
        (Fintype.card α).choose (#A.1) * (#A.1).factorial := fun A ↦ by
    have hB : ∀ B : {B : Finset α // B ≠ Finset.univ}, Fintype.card (A.1 ≃ B.1) =
        if #B.1 = #A.1 then (#A.1).factorial else 0 := fun B ↦ by
      split_ifs with hc
      · have e : A.1 ≃ B.1 := Fintype.equivOfCardEq (by simp [hc])
        rw [Fintype.card_congr (Equiv.equivCongr e (Equiv.refl B.1)), Fintype.card_perm,
          Fintype.card_coe]; exact congrArg Nat.factorial hc
      · rw [Fintype.card_eq_zero_iff]; exact ⟨fun e ↦ hc ((Fintype.card_coe B.1).symm.trans
          ((Fintype.card_congr e.symm).trans (Fintype.card_coe A.1)))⟩
    simp_rw [hB, ← Finset.sum_filter]
    have hlt : #A.1 < Fintype.card α := by
      rw [← Finset.card_univ (α := α)]; exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr A.2)
    rw [Finset.sum_const, card_filter_ne_univ_card_eq hlt, smul_eq_mul]
  simp_rw [hterm]
  have hpart := (Finset.sum_biUnion (s := Finset.range (Fintype.card α))
    (t := fun r ↦ Finset.univ.filter fun A : {A : Finset α // A ≠ Finset.univ} ↦ #A.1 = r)
    (f := fun A ↦ (Fintype.card α).choose (#A.1) * (#A.1).factorial) fun _ _ _ _ hne ↦
      Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
        hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)).symm
  rw [show (Finset.range (Fintype.card α)).biUnion (fun r ↦ Finset.univ.filter
      fun A : {A : Finset α // A ≠ Finset.univ} ↦ #A.1 = r) = Finset.univ from by
    ext A; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
      true_and, exists_eq_right', iff_true]
    rw [← Finset.card_univ (α := α)]
    exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr A.2)] at hpart
  rw [← hpart]; refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.sum_congr rfl (fun A hA ↦ by rw [(Finset.mem_filter.mp hA).2]), Finset.sum_const,
    card_filter_ne_univ_card_eq (Finset.mem_range.mp hr), smul_eq_mul, sq, mul_assoc]

/-- Restrict a permutation `w : Equiv.Perm α` to `{x | w x ∉ Δ}` for a nonempty `Δ : Finset α`. -/
def restrictPerm (α : Type*) [DecidableEq α] (w : Equiv.Perm α) {Δ : Finset α}
    (hΔ : Δ.Nonempty) : StrictPartialPerm α where
  toPEquiv :=
    { toFun := fun x ↦ if w x ∈ Δ then none else some (w x)
      invFun := fun y ↦ if y ∈ Δ then none else some (w.symm y)
      inv := fun a b ↦ by
        split_ifs with hb ha ha
        · simp
        · simp only [Option.some.injEq, false_iff]; intro h; exact absurd (h ▸ hb) ha
        · simp only [Option.some.injEq, iff_false]
          intro h; exact absurd (by simpa [← h] using ha) hb
        · simp only [Option.some.injEq]; exact ⟨fun h ↦ by simp [← h], fun h ↦ by simp [← h]⟩ }
  dom_ne_univ := by obtain ⟨y, hy⟩ := hΔ; exact ⟨w.symm y, by simp [hy]⟩
  ran_ne_univ := by obtain ⟨y, hy⟩ := hΔ; exact ⟨y, by dsimp [PEquiv.symm]; simp [hy]⟩

@[simp] theorem restrictPerm_toPEquiv_apply (α : Type*) [DecidableEq α] (w : Equiv.Perm α)
    {Δ : Finset α} (hΔ : Δ.Nonempty) (x : α) :
    (restrictPerm α w hΔ).toPEquiv x = if w x ∈ Δ then none else some (w x) := rfl

@[simp] theorem dom_restrictPerm (α : Type*) [Fintype α] [DecidableEq α] (w : Equiv.Perm α)
    {Δ : Finset α} (hΔ : Δ.Nonempty) :
    (restrictPerm α w hΔ).dom = Finset.univ \ Δ.preimage w w.injective.injOn := by
  ext x; simp only [mem_dom_iff, restrictPerm_toPEquiv_apply, Finset.mem_sdiff, Finset.mem_univ,
    Finset.mem_preimage, true_and]; split_ifs with h <;> simp [h]

@[simp] theorem ran_restrictPerm (α : Type*) [Fintype α] [DecidableEq α] (w : Equiv.Perm α)
    {Δ : Finset α} (hΔ : Δ.Nonempty) :
    (restrictPerm α w hΔ).ran = Finset.univ \ Δ := by
  ext y; simp only [mem_ran_iff, Finset.mem_sdiff, Finset.mem_univ, true_and]
  change (if y ∈ Δ then none else some (w.symm y)).isSome = true ↔ y ∉ Δ
  split_ifs with h <;> simp [h]
end StrictPartialPerm

end Papers.arxiv_2502_10912
