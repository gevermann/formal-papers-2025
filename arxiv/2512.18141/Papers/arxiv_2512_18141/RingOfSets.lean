module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Streit, Vijay K. Garg, "Constrained
   Cuts, Flows, and Lattice-Linearity", arXiv:2512.18141, https://arxiv.org/abs/2512.18141.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2512_18141.LatticeLinearity

import Mathlib.Data.Fintype.Card

/-!
# Rings of Sets and Join-Irreducibles (Lemma `lem:moore`)

Formalizes finite rings of sets (`main.tex:369, 1096-1099`), their distributive lattice structure,
counterexamples to the literal non-strict `Z ⊆ X` and bottom-element boundary wording of
Lemma `lem:moore` (`main.tex:1096-1099`) in Robert Streit and Vijay K. Garg, *"Constrained Cuts,
Flows, and Lattice-Linearity"* (`arXiv:2512.18141`), and the sharp repaired characterizations and
cardinality bound for join-irreducibles.

## Main definitions

* `Papers.arxiv_2512_18141.RingOfSets`: a finite family of subsets of `γ` closed under binary
  union and binary intersection.
* `Papers.arxiv_2512_18141.RingOfSets.Elem`: elements of a finite ring of sets, endowed with
  a `DistribLattice` instance ordered by `⊆`.

## Main results

* `Papers.arxiv_2512_18141.lem_moore_literal_false`,
  `lem_moore_strict_bot_nonempty_counterexample`, `lem_moore_extended_empty_counterexample`:
  witnesses for the literal `Z ⊆ X` wording and bottom-element boundary cases of Lemma `lem:moore`.
* `Papers.arxiv_2512_18141.isSupIrred_ringOfSets_iff` and
  `isSupIrred_ringOfSets_iff_least_containing`: sharp repaired Lemma `lem:moore` for strict
  join-irreducibles (`SupIrred`).
* `Papers.arxiv_2512_18141.isExtendedSupIrred_ringOfSets_iff`: repaired Lemma `lem:moore` for
  extended join-irreducibles (`main.tex:372`).
* `Papers.arxiv_2512_18141.card_supIrred_ringOfSets_le`: at most `|γ|` strictly join-irreducible
  sets in a ring of sets over `γ` (`main.tex:1418`).
-/

public section

namespace Papers.arxiv_2512_18141

/-- A finite *ring of sets* (`main.tex:369, 1097`): a finite family of finite subsets of `γ`
closed under binary union and binary intersection. -/
@[ext]
structure RingOfSets (γ : Type*) [DecidableEq γ] where
  /-- The underlying finite family of subsets of `γ`. -/
  carrier : Finset (Finset γ)
  /-- Closure under binary union. -/
  union_mem : ∀ X ∈ carrier, ∀ Y ∈ carrier, X ∪ Y ∈ carrier
  /-- Closure under binary intersection. -/
  inter_mem : ∀ X ∈ carrier, ∀ Y ∈ carrier, X ∩ Y ∈ carrier

section RingOfSets

variable {γ : Type*} [DecidableEq γ]

/-- An element of a finite ring of sets `R`. -/
@[ext]
structure RingOfSets.Elem (R : RingOfSets γ) where
  /-- The underlying subset of `γ`. -/
  val : Finset γ
  /-- Proof that `val` belongs to `R.carrier`. -/
  mem : val ∈ R.carrier

namespace RingOfSets

variable {R : RingOfSets γ}

instance instDecidableEqElem : DecidableEq R.Elem := fun a b ↦
  decidable_of_iff (a.val = b.val) ⟨fun h ↦ Elem.ext h, fun h ↦ congrArg Elem.val h⟩

/-- Equivalence between `R.Elem` and the subtype `{S // S ∈ R.carrier}`. -/
@[expose] def elemEquivSubtype (R : RingOfSets γ) : R.Elem ≃ {S // S ∈ R.carrier} where
  toFun x := ⟨x.val, x.mem⟩
  invFun x := ⟨x.val, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeElem : Fintype R.Elem :=
  Fintype.ofEquiv {S // S ∈ R.carrier} R.elemEquivSubtype.symm

instance instDistribLatticeElem : DistribLattice R.Elem where
  le a b := a.val ⊆ b.val
  le_refl _ := Finset.Subset.rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ h₂ := Elem.ext (Finset.Subset.antisymm h₁ h₂)
  sup a b := ⟨a.val ∪ b.val, R.union_mem a.val a.mem b.val b.mem⟩
  le_sup_left _ _ := Finset.subset_union_left
  le_sup_right _ _ := Finset.subset_union_right
  sup_le _ _ _ h₁ h₂ := Finset.union_subset h₁ h₂
  inf a b := ⟨a.val ∩ b.val, R.inter_mem a.val a.mem b.val b.mem⟩
  inf_le_left _ _ := Finset.inter_subset_left
  inf_le_right _ _ := Finset.inter_subset_right
  le_inf _ _ _ h₁ h₂ := Finset.subset_inter h₁ h₂
  le_sup_inf a b c := by
    change (a.val ∪ b.val) ∩ (a.val ∪ c.val) ⊆ a.val ∪ (b.val ∩ c.val)
    rw [Finset.union_inter_distrib_left]

/-- Order relation on `R.Elem` is subset inclusion. -/
theorem elem_le_iff (a b : R.Elem) : a ≤ b ↔ a.val ⊆ b.val := Iff.rfl

/-- Strict order relation on `R.Elem` is strict subset inclusion. -/
theorem elem_lt_iff (a b : R.Elem) : a < b ↔ a.val ⊂ b.val := Iff.rfl

/-- Join on `R.Elem` is union of underlying sets. -/
@[simp] theorem elem_sup_val (a b : R.Elem) : (a ⊔ b).val = a.val ∪ b.val := rfl

/-- Meet on `R.Elem` is intersection of underlying sets. -/
@[simp] theorem elem_inf_val (a b : R.Elem) : (a ⊓ b).val = a.val ∩ b.val := rfl

/-- The least element `⋂ R.carrier` of a nonempty finite ring of sets `R`. -/
@[expose] def botElem (R : RingOfSets γ) (hne : R.carrier.Nonempty) : R.Elem :=
  ⟨R.carrier.inf' hne id,
    inf'_closed (fun x y hx hy ↦ R.inter_mem x hx y hy) R.carrier hne id fun _ h ↦ h⟩

/-- `R.botElem hne` lies below every element of `R`. -/
theorem botElem_le (hne : R.carrier.Nonempty) (a : R.Elem) : R.botElem hne ≤ a :=
  Finset.inf'_le (f := id) a.mem

/-- `OrderBot` structure on `R.Elem` when `R.carrier` is nonempty. -/
@[expose, instance_reducible] def orderBotElem (R : RingOfSets γ) (hne : R.carrier.Nonempty) :
    OrderBot R.Elem where
  bot := R.botElem hne
  bot_le := botElem_le hne

end RingOfSets

/-- Counterexample to the literal statement of Lemma `lem:moore` (`main.tex:1096-1099`), which
writes non-strict `Z ⊆ X` instead of strict `Z ⊂ X`: taking `Z = X ∈ R.carrier` makes the
right-hand side false for every `X`, whereas `{0}` is join-irreducible in `{∅, {0}}` over `Fin 1`.
-/
theorem lem_moore_literal_false :
    ∃ (R : RingOfSets (Fin 1)) (X : R.Elem),
      (IsExtendedSupIrred X ∧ SupIrred X) ∧
      ¬ ∃ y ∈ X.val, ∀ Z : Finset (Fin 1), Z ⊆ X.val → y ∉ Z ∨ Z ∉ R.carrier := by
  let R : RingOfSets (Fin 1) :=
    { carrier := {∅, {0}}
      union_mem := by
        intro X hX Y hY
        simp only [Finset.mem_insert, Finset.mem_singleton] at hX hY ⊢
        rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;> simp
      inter_mem := by
        intro X hX Y hY
        simp only [Finset.mem_insert, Finset.mem_singleton] at hX hY ⊢
        rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;> simp }
  have hmem : ({0} : Finset (Fin 1)) ∈ R.carrier := by simp [R]
  let X : R.Elem := ⟨{0}, hmem⟩
  have hsup : SupIrred X := by
    refine ⟨?_, ?_⟩
    · intro hmin
      have h0mem : (∅ : Finset (Fin 1)) ∈ R.carrier := by simp [R]
      have hle : X ≤ ⟨∅, h0mem⟩ := hmin (Finset.empty_subset _)
      exact Finset.notMem_empty 0 (hle (Finset.mem_singleton_self 0))
    · intro A B hAB
      have h0in : (0 : Fin 1) ∈ A.val ∪ B.val := by
        have hval : A.val ∪ B.val = {0} := congrArg RingOfSets.Elem.val hAB
        rw [hval]
        exact Finset.mem_singleton_self 0
      have hAsub : A.val ⊆ {0} := (le_sup_left : A ≤ A ⊔ B).trans_eq hAB
      have hBsub : B.val ⊆ {0} := (le_sup_right : B ≤ A ⊔ B).trans_eq hAB
      rcases Finset.mem_union.mp h0in with hA | hB
      · exact Or.inl (RingOfSets.Elem.ext
          (Finset.Subset.antisymm hAsub (Finset.singleton_subset_iff.mpr hA)))
      · exact Or.inr (RingOfSets.Elem.ext
          (Finset.Subset.antisymm hBsub (Finset.singleton_subset_iff.mpr hB)))
  refine ⟨R, X, ⟨hsup.2, hsup⟩, ?_⟩
  rintro ⟨y, hy, hZ⟩
  rcases hZ {0} Finset.Subset.rfl with hny | hnf
  · exact hny hy
  · exact hnf hmem

/-- Even after replacing `Z ⊆ X` by strict `Z ⊂ X`, the characterization in Lemma `lem:moore`
fails at the bottom element `X_⊥` of `R` when `X_⊥ ≠ ∅` under strict `SupIrred`. -/
theorem lem_moore_strict_bot_nonempty_counterexample :
    ∃ (R : RingOfSets (Fin 2)) (X : R.Elem),
      ¬ SupIrred X ∧ (∃ y ∈ X.val, ∀ Z : Finset (Fin 2), Z ⊂ X.val → y ∉ Z ∨ Z ∉ R.carrier) := by
  let R : RingOfSets (Fin 2) :=
    { carrier := {{0}, {0, 1}}
      union_mem := by
        intro X hX Y hY
        simp only [Finset.mem_insert, Finset.mem_singleton] at hX hY ⊢
        rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;> decide
      inter_mem := by
        intro X hX Y hY
        simp only [Finset.mem_insert, Finset.mem_singleton] at hX hY ⊢
        rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;> decide }
  have hmem : ({0} : Finset (Fin 2)) ∈ R.carrier := by simp [R]
  let X : R.Elem := ⟨{0}, hmem⟩
  refine ⟨R, X, ?_, 0, Finset.mem_singleton_self 0, ?_⟩
  · intro hsup
    apply hsup.1
    intro Y _
    have hY := Y.mem
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at hY
    rcases hY with hY | hY
    · rw [RingOfSets.elem_le_iff, hY]
    · rw [RingOfSets.elem_le_iff, hY]
      exact Finset.singleton_subset_iff.mpr (by simp)
  · intro Z hZ
    left
    intro h0Z
    have hsub : ({0} : Finset (Fin 2)) ⊆ Z := Finset.singleton_subset_iff.mpr h0Z
    exact (Finset.ssubset_iff_subset_ne.mp hZ).2
      (Finset.Subset.antisymm (Finset.ssubset_iff_subset_ne.mp hZ).1 hsub)

/-- Second boundary counterexample for Lemma `lem:moore` (`main.tex:1096-1099`): under the
paper's extended join-irreducibility (`main.tex:372`, which includes the bottom element), `∅` is
extended join-irreducible in `{∅, {0}}` yet contains no element `y ∈ ∅`. -/
theorem lem_moore_extended_empty_counterexample :
    ∃ (R : RingOfSets (Fin 1)) (X : R.Elem),
      IsExtendedSupIrred X ∧
        ¬ (∃ y ∈ X.val, ∀ Z : Finset (Fin 1), Z ⊂ X.val → y ∉ Z ∨ Z ∉ R.carrier) := by
  let R : RingOfSets (Fin 1) :=
    { carrier := {∅, {0}}
      union_mem := by
        intro X hX Y hY
        simp only [Finset.mem_insert, Finset.mem_singleton] at hX hY ⊢
        rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;> simp
      inter_mem := by
        intro X hX Y hY
        simp only [Finset.mem_insert, Finset.mem_singleton] at hX hY ⊢
        rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;> simp }
  have hmem : (∅ : Finset (Fin 1)) ∈ R.carrier := by simp [R]
  let X : R.Elem := ⟨∅, hmem⟩
  refine ⟨R, X, ?_, ?_⟩
  · intro A B hAB
    left
    have hsub : A.val ⊆ ∅ := (le_sup_left : A ≤ A ⊔ B).trans_eq hAB
    exact RingOfSets.Elem.ext (Finset.subset_empty.mp hsub)
  · rintro ⟨y, hy, _⟩
    exact Finset.notMem_empty y hy

/-- **Repaired Lemma `lem:moore` (strict `SupIrred` characterization)** (`main.tex:1096-1099`):
in a finite nonempty ring of sets `R` over `γ` with bottom element `X_⊥ = (R.botElem hne).val`,
an element `X : R.Elem` is strictly join-irreducible (`SupIrred`) if and only if there exists
`y ∈ X.val \ X_⊥` belonging to no strictly smaller member of `R`. -/
theorem isSupIrred_ringOfSets_iff {R : RingOfSets γ} (hne : R.carrier.Nonempty) (X : R.Elem) :
    SupIrred X ↔
      ∃ y ∈ X.val \ (R.botElem hne).val, ∀ Z ∈ R.carrier, Z ⊂ X.val → y ∉ Z := by
  set botE : R.Elem := R.botElem hne
  constructor
  · intro hsup
    have hne_bot : X.val ≠ botE.val := by
      intro heq
      apply hsup.1
      intro Y _
      rw [RingOfSets.elem_le_iff, heq]
      exact R.botElem_le hne Y
    let below : Finset (Finset γ) := R.carrier.filter fun Z ↦ Z ⊂ X.val
    have hbot_below : botE.val ∈ below :=
      Finset.mem_filter.mpr ⟨botE.mem,
        Finset.ssubset_iff_subset_ne.mpr ⟨R.botElem_le hne X, hne_bot.symm⟩⟩
    have hbelow_ne : below.Nonempty := ⟨botE.val, hbot_below⟩
    let U : Finset γ := below.sup' hbelow_ne id
    have hU_sub : U ⊆ X.val :=
      Finset.sup'_le hbelow_ne id fun Z hZ ↦
        (Finset.ssubset_iff_subset_ne.mp (Finset.mem_filter.mp hZ).2).1
    have hU_ne : U ≠ X.val := by
      intro hUX
      have hmem_of_sup : ∀ (s : Finset (Finset γ)) (hs : s.Nonempty),
          (∀ Z ∈ s, Z ∈ R.carrier) → s.sup' hs id = X.val → X.val ∈ s := by
        intro s hs
        induction hs using Finset.Nonempty.cons_induction with
        | singleton a =>
          intro _ heq
          simp only [Finset.sup'_singleton, id_eq] at heq
          simp [heq]
        | cons a s ha hs ih =>
          intro hmem heq
          rw [Finset.sup'_cons (H := hs)] at heq
          have ha_mem : a ∈ R.carrier := hmem a (Finset.mem_cons_self a s)
          have hs_mem : s.sup' hs id ∈ R.carrier :=
            sup'_closed (fun x y hx hy ↦ R.union_mem x hx y hy) s hs id fun Z hZ ↦
              hmem Z (Finset.mem_cons_of_mem hZ)
          have hjoin : (⟨a, ha_mem⟩ : R.Elem) ⊔ ⟨s.sup' hs id, hs_mem⟩ = X :=
            RingOfSets.Elem.ext heq
          rcases hsup.2 hjoin with hA | hB
          · have hax : a = X.val := congrArg RingOfSets.Elem.val hA
            exact hax ▸ Finset.mem_cons_self a s
          · have hsx : s.sup' hs id = X.val := congrArg RingOfSets.Elem.val hB
            exact Finset.mem_cons_of_mem
              (ih (fun Z hZ ↦ hmem Z (Finset.mem_cons_of_mem hZ)) hsx)
      have hXin := hmem_of_sup below hbelow_ne (fun Z hZ ↦ (Finset.mem_filter.mp hZ).1) hUX
      exact lt_irrefl X.val (Finset.mem_filter.mp hXin).2
    have hdiff_ne : (X.val \ U).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      exact hU_ne (Finset.Subset.antisymm hU_sub hempty)
    obtain ⟨y, hy⟩ := hdiff_ne
    obtain ⟨hyX, hyU⟩ := Finset.mem_sdiff.mp hy
    have hyBot : y ∉ botE.val := fun h ↦
      hyU (Finset.le_sup' (f := id) hbot_below h)
    refine ⟨y, Finset.mem_sdiff.mpr ⟨hyX, hyBot⟩, fun Z hZF hZX hyZ ↦ ?_⟩
    exact hyU (Finset.le_sup' (f := id) (Finset.mem_filter.mpr ⟨hZF, hZX⟩) hyZ)
  · rintro ⟨y, hy, hno⟩
    obtain ⟨hyX, hyBot⟩ := Finset.mem_sdiff.mp hy
    refine ⟨?_, ?_⟩
    · intro hmin
      have hle : X ≤ botE := hmin (R.botElem_le hne X)
      exact hyBot (hle hyX)
    · intro A B hAB
      have hyAB : y ∈ A.val ∪ B.val := by
        have hval : A.val ∪ B.val = X.val := congrArg RingOfSets.Elem.val hAB
        exact hval.symm ▸ hyX
      have hAsub : A.val ⊆ X.val := (le_sup_left : A ≤ A ⊔ B).trans_eq hAB
      have hBsub : B.val ⊆ X.val := (le_sup_right : B ≤ A ⊔ B).trans_eq hAB
      rcases Finset.mem_union.mp hyAB with hyA | hyB
      · left
        apply RingOfSets.Elem.ext
        by_contra hneA
        exact hno A.val A.mem (Finset.ssubset_iff_subset_ne.mpr ⟨hAsub, hneA⟩) hyA
      · right
        apply RingOfSets.Elem.ext
        by_contra hneB
        exact hno B.val B.mem (Finset.ssubset_iff_subset_ne.mpr ⟨hBsub, hneB⟩) hyB

/-- Equivalent least-element form of Lemma `lem:moore` (`main.tex:1103-1108`): `X : R.Elem` is
strictly join-irreducible iff for some `y ∈ X.val \ X_⊥`, `X` is the least member of `R`
containing `y`. -/
theorem isSupIrred_ringOfSets_iff_least_containing {R : RingOfSets γ}
    (hne : R.carrier.Nonempty) (X : R.Elem) :
    SupIrred X ↔
      ∃ y ∈ X.val \ (R.botElem hne).val, ∀ Z ∈ R.carrier, y ∈ Z → X.val ⊆ Z := by
  rw [isSupIrred_ringOfSets_iff hne X]
  constructor
  · rintro ⟨y, hy, hno⟩
    refine ⟨y, hy, fun Z hZF hyZ ↦ ?_⟩
    have hXZ_mem : X.val ∩ Z ∈ R.carrier := R.inter_mem X.val X.mem Z hZF
    have hXZ_sub : X.val ∩ Z ⊆ X.val := Finset.inter_subset_left
    have hyXZ : y ∈ X.val ∩ Z := Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hy).1, hyZ⟩
    have heq : X.val ∩ Z = X.val := by
      by_contra hne'
      exact hno (X.val ∩ Z) hXZ_mem (Finset.ssubset_iff_subset_ne.mpr ⟨hXZ_sub, hne'⟩) hyXZ
    exact heq ▸ Finset.inter_subset_right
  · rintro ⟨y, hy, hleast⟩
    refine ⟨y, hy, fun Z hZF hZX hyZ ↦ ?_⟩
    exact (Finset.ssubset_iff_subset_ne.mp hZX).2
      (Finset.Subset.antisymm (Finset.ssubset_iff_subset_ne.mp hZX).1 (hleast Z hZF hyZ))

/-- Extended join-irreducibility characterization on a finite nonempty ring of sets: `X : R.Elem`
is extended join-irreducible iff `X = R.botElem hne` or there exists `y ∈ X.val` in no strictly
smaller member of `R`. -/
theorem isExtendedSupIrred_ringOfSets_iff {R : RingOfSets γ} (hne : R.carrier.Nonempty)
    (X : R.Elem) :
    IsExtendedSupIrred X ↔
      X = R.botElem hne ∨ ∃ y ∈ X.val, ∀ Z ∈ R.carrier, Z ⊂ X.val → y ∉ Z := by
  let _ : OrderBot R.Elem := R.orderBotElem hne
  rw [isExtendedSupIrred_iff_supIrred_or_eq_bot, isSupIrred_ringOfSets_iff hne X]
  constructor
  · rintro (⟨y, hy, hno⟩ | hbot)
    · exact Or.inr ⟨y, (Finset.mem_sdiff.mp hy).1, hno⟩
    · exact Or.inl hbot
  · rintro (hbot | ⟨y, hyX, hno⟩)
    · exact Or.inr hbot
    · by_cases heq : X = R.botElem hne
      · exact Or.inr heq
      · left
        have hne_val : X.val ≠ (R.botElem hne).val := fun h ↦ heq (RingOfSets.Elem.ext h)
        have hyBot : y ∉ (R.botElem hne).val := fun hyB ↦
          hno (R.botElem hne).val (R.botElem hne).mem
            (Finset.ssubset_iff_subset_ne.mpr ⟨R.botElem_le hne X, Ne.symm hne_val⟩) hyB
        exact ⟨y, Finset.mem_sdiff.mpr ⟨hyX, hyBot⟩, hno⟩

/-- Succinctness bound (`main.tex:1418`): the number of strictly join-irreducible elements of a
ring of sets `R` on a finite ground set `γ` is at most `Fintype.card γ`. -/
theorem card_supIrred_ringOfSets_le [Fintype γ] {R : RingOfSets γ} (hne : R.carrier.Nonempty) :
    Nat.card { X : R.Elem // SupIrred X } ≤ Fintype.card γ := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hpick : ∀ X : R.Elem, SupIrred X →
      ∃ y : γ, y ∈ X.val ∧ ∀ Z ∈ R.carrier, y ∈ Z → X.val ⊆ Z := by
    intro X hX
    obtain ⟨y, hy, hleast⟩ := (isSupIrred_ringOfSets_iff_least_containing hne X).mp hX
    exact ⟨y, (Finset.mem_sdiff.mp hy).1, hleast⟩
  let S_irred : Finset R.Elem := Finset.univ.filter fun X : R.Elem ↦ SupIrred X
  let f : {X : R.Elem // X ∈ S_irred} → γ := fun X ↦
    (hpick X.val (Finset.mem_filter.mp X.2).2).choose
  have hf_inj : Function.Injective f := by
    intro A B hAB
    have hA := (hpick A.val (Finset.mem_filter.mp A.2).2).choose_spec
    have hB := (hpick B.val (Finset.mem_filter.mp B.2).2).choose_spec
    have hfA_in_B : f A ∈ B.val.val := by
      rw [hAB]
      exact hB.1
    have hfB_in_A : f B ∈ A.val.val := by
      rw [← hAB]
      exact hA.1
    have hAB_sub : A.val.val ⊆ B.val.val := hA.2 B.val.val B.val.mem hfA_in_B
    have hBA_sub : B.val.val ⊆ A.val.val := hB.2 A.val.val A.val.mem hfB_in_A
    exact Subtype.ext (RingOfSets.Elem.ext (Finset.Subset.antisymm hAB_sub hBA_sub))
  have hcard : S_irred.card = Fintype.card {X : R.Elem // X ∈ S_irred} := (Fintype.card_coe _).symm
  have hle : Fintype.card {X : R.Elem // X ∈ S_irred} ≤ Fintype.card γ :=
    Fintype.card_le_of_injective f hf_inj
  have hfilt : (Finset.univ.filter fun X : R.Elem ↦ SupIrred X).card = S_irred.card := by
    congr 1
  omega

end RingOfSets

end Papers.arxiv_2512_18141
