module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Grzesik, Marek Skrzypczyk,
   "Antidirected paths in oriented graphs", arXiv:2506.11866, https://arxiv.org/abs/2506.11866.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.OrientedPathCycle

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Anticycles and Anticycle Containment

This module defines anticycles (`IsAnticycle`), constructs canonical even anticycles
`anticycle m` on `ZMod (m + 1)`, proves that every anticycle has even order at least `4` and is
isomorphic to `anticycle (Fintype.card U - 1)`, and characterizes `ContainsAnticycleOfLength`.

## Main declarations

- `Papers.arxiv_2506_11866.IsAnticycle`
- `Papers.arxiv_2506_11866.IsAnticycle.even_card`
- `Papers.arxiv_2506_11866.IsAnticycle.four_le_card`
- `Papers.arxiv_2506_11866.anticycle`
- `Papers.arxiv_2506_11866.isAnticycle_anticycle`
- `Papers.arxiv_2506_11866.IsAnticycle.exists_iso_anticycle`
- `Papers.arxiv_2506_11866.ContainsAnticycleOfLength`
- `Papers.arxiv_2506_11866.containsAnticycleOfLength_iff`

## Source correspondence

- `new_main.tex`:
  - Section 1 (lines 63–64): `IsAnticycle`, `IsAnticycle.even_card`, `anticycle`,
    `ContainsAnticycleOfLength`.

## Formalization Notes

None.
-/

public section

open Finset Function Digraph

namespace Papers.arxiv_2506_11866

section Anticycles

/-- A finite digraph `C` on `U` is an **anticycle** (`IsAnticycle C`) if `C` is an anti-directed
oriented cycle. -/
@[expose] def IsAnticycle {U : Type*} [Fintype U] (C : Digraph U) : Prop :=
  C.IsOrientedCycle ∧ C.IsAntiDirected

/-- Definitional unfolding of `IsAnticycle`. -/
lemma isAnticycle_def {U : Type*} [Fintype U] (C : Digraph U) :
    IsAnticycle C = (C.IsOrientedCycle ∧ C.IsAntiDirected) := rfl

/-- Logical characterization of `IsAnticycle`. -/
@[grind =] theorem isAnticycle_iff {U : Type*} [Fintype U] {C : Digraph U} :
    IsAnticycle C ↔ C.IsOrientedCycle ∧ C.IsAntiDirected := .rfl

/-- Every anticycle has even length (`Even (Fintype.card U)`). -/
theorem IsAnticycle.even_card {U : Type*} [Fintype U] {C : Digraph U} (hC : IsAnticycle C) :
    Even (Fintype.card U) := by
  by_contra hodd
  obtain ⟨u, hout, hin⟩ := Digraph.exists_nonSwitch_of_odd hC.1 (Nat.not_even_iff_odd.mp hodd)
  obtain ⟨v, hv⟩ := Digraph.inDegree_pos_iff.mp (by omega : 0 < C.inDegree u)
  obtain ⟨w, hw⟩ := Digraph.outDegree_pos_iff.mp (by omega : 0 < C.outDegree u)
  exact hC.2 v u w ⟨hv, hw⟩

/-- Every anticycle has at least `4` vertices. -/
theorem IsAnticycle.four_le_card {U : Type*} [Fintype U] {C : Digraph U} (hC : IsAnticycle C) :
    4 ≤ Fintype.card U := by
  have h3 := hC.1.three_le_card
  obtain ⟨t, ht⟩ := hC.even_card
  omega

/-- The canonical even anticycle on `ZMod (m + 1)` alternating edge directions by index parity. -/
@[expose] def anticycle (m : ℕ) : Digraph (ZMod (m + 1)) :=
  Digraph.orientedCycle (m + 1) (fun i ↦ decide (i.val % 2 = 0))

/-- Definitional unfolding of `anticycle`. -/
lemma anticycle_def (m : ℕ) :
    anticycle m = Digraph.orientedCycle (m + 1) (fun i ↦ decide (i.val % 2 = 0)) := rfl

/-- Whenever `3 ≤ m + 1` and `Even (m + 1)`, `anticycle m` is an anticycle. -/
theorem isAnticycle_anticycle {m : ℕ} (hm3 : 3 ≤ m + 1) (hmeven : Even (m + 1)) :
    IsAnticycle (anticycle m) := by
  refine ⟨Digraph.isOrientedCycle_orientedCycle hm3 _, fun u v w ⟨huv, hvw⟩ ↦ ?_⟩
  rw [anticycle_def, Digraph.orientedCycle_adj] at huv hvw
  have hmod_succ : ∀ x : ZMod (m + 1), (x + 1).val % 2 = 1 - x.val % 2 := fun x ↦ by
    have hlt : x.val < m + 1 := ZMod.val_lt x
    by_cases hlast : x.val + 1 = m + 1
    · have hx1 : x + 1 = 0 := by
        apply ZMod.val_injective
        rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod, hlast, Nat.mod_self,
          ZMod.val_zero]
      rw [hx1, ZMod.val_zero]
      obtain ⟨r, hr⟩ := hmeven
      omega
    · have hx1 : (x + 1).val = x.val + 1 := by
        rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hx1]; omega
  rcases huv with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> rcases hvw with ⟨_, h2⟩ | ⟨h2, h2'⟩
  · have hm := hmod_succ u
    simp only [decide_eq_true_eq] at h1 h2
    omega
  · have hu : u = w := add_right_cancel h2
    subst hu
    simp_all
  · simp_all
  · have hm := hmod_succ w
    simp only [decide_eq_false_iff_not] at h1 h2'
    rw [h2] at h1
    omega

/-- Helper: transporting `orientedCycle n dirs` across a cardinality equality `n = m + 1`. -/
private def orientedCycleIsoCast {n m : ℕ} (h : n = m + 1) (dirs : ZMod n → Bool) :
    (Digraph.orientedCycle n dirs).Iso
      (Digraph.orientedCycle (m + 1) (fun i ↦ dirs ((Equiv.cast (congrArg ZMod h)).symm i))) := by
  subst h
  exact RelIso.refl _

private lemma zmod_cast_val {n m : ℕ} (h : n = m + 1) (i : ZMod (m + 1)) :
    ((Equiv.cast (congrArg ZMod h)).symm i).val = i.val := by
  subst h
  rfl

/-- Any `IsAnticycle C` on `U` is isomorphic to `anticycle (Fintype.card U - 1)`. -/
theorem IsAnticycle.exists_iso_anticycle {U : Type*} [Fintype U] {C : Digraph U}
    (hC : IsAnticycle C) :
    Nonempty (C.Iso (anticycle (Fintype.card U - 1))) := by
  have h4 := hC.four_le_card
  have hcard_eq : Fintype.card U = Fintype.card U - 1 + 1 := (Nat.sub_add_cancel (by omega)).symm
  obtain ⟨dirs, ⟨φ⟩⟩ := hC.1.exists_iso_orientedCycle
  have : NeZero (Fintype.card U) := ⟨by omega⟩
  have hanti_c : (Digraph.orientedCycle (Fintype.card U) dirs).IsAntiDirected := by
    intro u v w ⟨huv, hvw⟩
    exact hC.2 (φ.symm u) (φ.symm v) (φ.symm w)
      ⟨φ.symm.map_rel_iff.mpr huv, φ.symm.map_rel_iff.mpr hvw⟩
  have halt : ∀ i : ZMod (Fintype.card U), dirs (i + 1) = !dirs i := fun i ↦ by
    by_contra heq
    have heq' : dirs ((i + 1) - 1) = dirs (i + 1) := by
      have hi1 : i + 1 - 1 = i := add_sub_cancel_right i 1
      rw [hi1]
      cases hdi : dirs i <;> cases hdi1 : dirs (i + 1)
      · rfl
      · exact (heq (by simp [hdi, hdi1])).elim
      · exact (heq (by simp [hdi, hdi1])).elim
      · rfl
    obtain ⟨hout, hin⟩ :=
      Digraph.orientedCycle_outDegree_eq_one_and_inDegree_eq_one_of_eq dirs heq'
    obtain ⟨u, hu⟩ := Digraph.inDegree_pos_iff.mp (by omega : 0 <
      (Digraph.orientedCycle (Fintype.card U) dirs).inDegree (i + 1))
    obtain ⟨w, hw⟩ := Digraph.outDegree_pos_iff.mp (by omega : 0 <
      (Digraph.orientedCycle (Fintype.card U) dirs).outDegree (i + 1))
    exact hanti_c u (i + 1) w ⟨hu, hw⟩
  have hdir_val : ∀ k : ℕ, dirs (k : ZMod (Fintype.card U)) =
      if k % 2 = 0 then dirs 0 else !dirs 0 := by
    intro k
    induction k with
    | zero => simp
    | succ r ih =>
      rw [Nat.cast_succ, halt, ih]
      by_cases hr : r % 2 = 0
      · have hr1 : (r + 1) % 2 ≠ 0 := by omega
        simp [hr, hr1]
      · have hr1 : (r + 1) % 2 = 0 := by omega
        simp [hr, hr1]
  have hdir_all : ∀ i : ZMod (Fintype.card U),
      dirs i = if i.val % 2 = 0 then dirs 0 else !dirs 0 := fun i ↦ by
    simpa [ZMod.natCast_zmod_val] using hdir_val i.val
  have hdirs0 : (∀ i : ZMod (Fintype.card U), dirs i = decide (i.val % 2 = 0)) ∨
      (∀ i : ZMod (Fintype.card U), dirs i = decide ((i + 1).val % 2 = 0)) := by
    cases hd0 : dirs 0
    · right
      intro i
      rw [hdir_all i, hd0]
      have hmod : (i + 1).val % 2 = 1 - i.val % 2 := by
        have hlt : i.val < Fintype.card U := ZMod.val_lt i
        by_cases hlast : i.val + 1 = Fintype.card U
        · have hi1 : i + 1 = 0 := by
            apply ZMod.val_injective
            rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod, hlast, Nat.mod_self,
              ZMod.val_zero]
          rw [hi1, ZMod.val_zero]
          obtain ⟨r, hr⟩ := hC.even_card
          omega
        · have hi1 : (i + 1).val = i.val + 1 := by
            rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod,
              Nat.mod_eq_of_lt (by omega)]
          rw [hi1]; omega
      have hlt2 := i.val.mod_lt (by decide : 0 < 2)
      by_cases hm : i.val % 2 = 0 <;> simp [hm, hmod]; omega
    · left
      intro i
      rw [hdir_all i, hd0]
      by_cases hm : i.val % 2 = 0 <;> simp [hm]
  have hiso_cast : ∀ d' : ZMod (Fintype.card U) → Bool,
      (∀ i, d' i = decide (i.val % 2 = 0)) →
      Nonempty ((Digraph.orientedCycle (Fintype.card U) d').Iso
        (anticycle (Fintype.card U - 1))) := fun d' hd' ↦ by
    have hd'_eq : d' = fun i ↦ decide (i.val % 2 = 0) := funext hd'
    rw [hd'_eq, anticycle_def]
    let χ := orientedCycleIsoCast hcard_eq (fun i ↦ decide (i.val % 2 = 0))
    have hfun : (fun i : ZMod (Fintype.card U - 1 + 1) ↦
        decide (((Equiv.cast (congrArg ZMod hcard_eq)).symm i).val % 2 = 0)) =
        (fun i ↦ decide (i.val % 2 = 0)) := by
      funext i
      rw [zmod_cast_val hcard_eq i]
    rw [hfun] at χ
    exact ⟨χ⟩
  rcases hdirs0 with hd_eq | hd_shift
  · obtain ⟨χ⟩ := hiso_cast dirs hd_eq
    exact ⟨φ.trans χ⟩
  · have hEq : Digraph.orientedCycle (Fintype.card U) dirs =
        Digraph.orientedCycle (Fintype.card U) (fun x ↦ decide ((x + 1).val % 2 = 0)) := by
      congr 1; funext x; exact hd_shift x
    let ψ : (Digraph.orientedCycle (Fintype.card U) dirs).Iso
        (Digraph.orientedCycle (Fintype.card U) (fun x ↦ decide (x.val % 2 = 0))) :=
      { toEquiv := Equiv.addRight (1 : ZMod (Fintype.card U))
        map_rel_iff' := fun {i j} ↦ by
          rw [hEq]
          simp only [Equiv.coe_addRight, Digraph.orientedCycle_adj]
          constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · refine .inl ⟨?_, h2⟩
            calc j = (j + 1) - 1 := (add_sub_cancel_right j 1).symm
              _ = ((i + 1) + 1) - 1 := by rw [h1]
              _ = i + 1 := by ring
          · refine .inr ⟨?_, h2⟩
            calc i = (i + 1) - 1 := (add_sub_cancel_right i 1).symm
              _ = ((j + 1) + 1) - 1 := by rw [h1]
              _ = j + 1 := by ring
          · exact .inl ⟨by rw [h1], h2⟩
          · exact .inr ⟨by rw [h1], h2⟩ }
    obtain ⟨χ⟩ := hiso_cast (fun x ↦ decide (x.val % 2 = 0)) (fun _ ↦ rfl)
    exact ⟨(φ.trans ψ).trans χ⟩

private lemma iso_isAnticycle_iff {U₁ U₂ : Type*} [Fintype U₁] [Fintype U₂]
    {C₁ : Digraph U₁} {C₂ : Digraph U₂} (φ : C₁.Iso C₂) :
    IsAnticycle C₁ ↔ IsAnticycle C₂ := by
  refine and_congr φ.isOrientedCycle_iff ⟨fun h x y z ⟨hxy, hyz⟩ ↦ ?_,
    fun h u v w ⟨huv, hvw⟩ ↦ h (φ u) (φ v) (φ w)
      ⟨φ.map_rel_iff.mpr huv, φ.map_rel_iff.mpr hvw⟩⟩
  obtain ⟨u, rfl⟩ := φ.surjective x
  obtain ⟨v, rfl⟩ := φ.surjective y
  obtain ⟨w, rfl⟩ := φ.surjective z
  exact h u v w ⟨φ.map_rel_iff.mp hxy, φ.map_rel_iff.mp hyz⟩

/-- `G` **contains an anticycle of length `len`** if `G` contains a copy of some anticycle on
`len` vertices (`Fin len`). -/
@[expose] def ContainsAnticycleOfLength {V : Type*} (G : Digraph V) (len : ℕ) : Prop :=
  ∃ C : Digraph (Fin len), IsAnticycle C ∧ C.ContainsCopy G

/-- Definitional unfolding of `ContainsAnticycleOfLength`. -/
lemma containsAnticycleOfLength_def {V : Type*} (G : Digraph V) (len : ℕ) :
    ContainsAnticycleOfLength G len =
      ∃ C : Digraph (Fin len), IsAnticycle C ∧ C.ContainsCopy G := rfl

/-- Characterization of `ContainsAnticycleOfLength G len` via `anticycle (len - 1)` when `4 ≤ len`
and `Even len`. -/
theorem containsAnticycleOfLength_iff {V : Type*} {G : Digraph V} {len : ℕ} :
    ContainsAnticycleOfLength G len ↔
      4 ≤ len ∧ Even len ∧ (anticycle (len - 1)).ContainsCopy G := by
  constructor
  · rintro ⟨C, hC, hcopy⟩
    have h4 : 4 ≤ len := by simpa using hC.four_le_card
    have heven : Even len := by simpa using hC.even_card
    obtain ⟨φ⟩ := hC.exists_iso_anticycle
    rw [Fintype.card_fin] at φ
    exact ⟨h4, heven, φ.containsCopy_iff_left.mp hcopy⟩
  · rintro ⟨h4, heven, hcopy⟩
    have hcard : Fintype.card (ZMod (len - 1 + 1)) = len := by
      rw [ZMod.card]
      omega
    let e : ZMod (len - 1 + 1) ≃ Fin len := Fintype.equivFinOfCardEq hcard
    let C : Digraph (Fin len) := (anticycle (len - 1)).mapEquiv e
    let φ : (anticycle (len - 1)).Iso C := (anticycle (len - 1)).isoMapEquiv e
    have hA : IsAnticycle (anticycle (len - 1)) :=
      isAnticycle_anticycle (by omega) (by rw [Nat.sub_add_cancel (by omega)]; exact heven)
    exact ⟨C, (iso_isAnticycle_iff φ).mp hA, φ.containsCopy_iff_left.mp hcopy⟩

/-- Containing a copy of an anticycle `C` on any finite vertex type `U` of cardinality `len` yields
`ContainsAnticycleOfLength G len`. -/
theorem ContainsAnticycleOfLength.of_copy {U V : Type*} [Fintype U] {C : Digraph U}
    {G : Digraph V} {len : ℕ} (hcard : Fintype.card U = len) (hC : IsAnticycle C)
    (hcopy : C.ContainsCopy G) : ContainsAnticycleOfLength G len := by
  let e : U ≃ Fin len := Fintype.equivFinOfCardEq hcard
  let C' : Digraph (Fin len) := C.mapEquiv e
  let φ : C.Iso C' := C.isoMapEquiv e
  exact ⟨C', (iso_isAnticycle_iff φ).mp hC, φ.containsCopy_iff_left.mp hcopy⟩

/-- Arc reversal preserves and reflects `ContainsAnticycleOfLength`. -/
@[simp] theorem containsAnticycleOfLength_reverse_iff {V : Type*} {G : Digraph V} {len : ℕ} :
    ContainsAnticycleOfLength G.reverse len ↔ ContainsAnticycleOfLength G len := by
  constructor
  · rintro ⟨C, hC, hcopy⟩
    refine ⟨C.reverse, ⟨Digraph.isOrientedCycle_reverse_iff.mpr hC.1, hC.2.reverse⟩,
      Digraph.containsCopy_reverse_iff.mpr hcopy⟩
  · rintro ⟨C, hC, hcopy⟩
    refine ⟨C.reverse, ⟨Digraph.isOrientedCycle_reverse_iff.mpr hC.1, hC.2.reverse⟩, ?_⟩
    simpa [Digraph.containsCopy_reverse_iff] using hcopy

end Anticycles

end Papers.arxiv_2506_11866
