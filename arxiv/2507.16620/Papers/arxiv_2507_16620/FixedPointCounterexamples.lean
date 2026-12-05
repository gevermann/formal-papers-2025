module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Hamdi Al Alakkad,
   "Transordinal Fixed-Point Operators and Self-Referential Games: A Categorical Framework for
   Reflective Semantic Convergence", arXiv:2507.16620, https://arxiv.org/abs/2507.16620.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Papers.arxiv_2507_16620.FixedPointTheorem
public import Papers.arxiv_2507_16620.Transordinal

import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Limits.Preorder
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Sharpness Counterexamples for Theorem 4.1 (`arXiv:2507.16620`)

This module supplies three compiling counterexamples under standard Lean axioms establishing the
necessity of the three sharp clarifications in our formalization of Definition 3.2 and
Theorem 4.1 (`\label{def:transordinalfp}`, `main.tex:118-127,
171-179`):

1. `counterexample_strict_lt_continuity_insufficient`: if continuity is assumed only for chains
   of length `λ < κ` (the parenthetical clause in `main.tex:172`) rather than length `≤ κ`, then
   the minimal stabilization rank `Θ` can strictly exceed `κ` (witnessed on `Set.Iic (ω + 1)`
   with `κ = ω`, where `Θ = ω + 1 > ω`).
2. `counterexample_arbitrary_iso_not_initial`: if stabilization in Definition 3.2(4) /
   Theorem 4.1(1),(3) (`main.tex:124,176`) is interpreted as mere existence of *some* isomorphism
   `X_Θ ≅ X_{Θ+1}` rather than the connecting morphism `w_{Θ, Θ+1}` being an isomorphism, then
   `X_Θ` need not carry an initial `F`-algebra (witnessed on a 3-object small category with a
   split idempotent `e : A ⟶ A`, where `X_1 ≅ A ≅ X_2` while the initial `F`-algebra is
   `X_ω ≅ B ≇ A`).
3. `counterexample_plain_morphism_not_unique`: in Theorem 4.1(2) (`main.tex:175,205`), the
   claim that for any other fixed object `Z ≅ F(Z)` there is a unique morphism `X_Θ ⟶ Z` fails
   for plain morphisms in `C` and holds specifically for `F`-algebra homomorphisms (witnessed on
   a 3-object small category with `Aut(B) ≅ ℤ/2ℤ`, where `X_Θ = A` is the initial `F`-algebra,
   `F(B) = B`, yet `Hom(A, B)` has two distinct morphisms).
-/

public section

namespace Papers.arxiv_2507_16620

open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor

/-! ### Counterexample 1: Strict `< κ` Continuity Does Not Force `Θ ≤ κ` -/

section StrictLtContinuity

/-- Small complete-lattice preorder category `Set.Iic (ω + 1)`. -/
abbrev OmegaPlusOneCat : Type 1 := Set.Iic (Order.succ (Ordinal.omega0 : Ordinal.{0}))

/-- Monotone endofunctor on `Set.Iic (ω + 1)` sending `n ↦ n + 1`, `ω ↦ ω + 1`, `ω + 1 ↦ ω + 1`. -/
noncomputable def omegaPlusOneStepFunctor : OmegaPlusOneCat ⥤ OmegaPlusOneCat where
  obj x :=
    ⟨min (Order.succ x.1) (Order.succ (Ordinal.omega0 : Ordinal.{0})),
      Set.mem_Iic.2 (min_le_right _ _)⟩
  map {x y} f :=
    homOfLE (min_le_min_right (Order.succ (Ordinal.omega0 : Ordinal.{0}))
      (Order.succ_le_succ (leOfHom f)))

private lemma omegaPlusOneStepFunctor_obj_val (x : OmegaPlusOneCat) :
    (omegaPlusOneStepFunctor.obj x).1 =
      min (Order.succ x.1) (Order.succ (Ordinal.omega0 : Ordinal.{0})) := by
  rfl

private theorem omegaPlusOne_hasColimitsOfShape (J : Type 1) [SmallCategory J] :
    HasColimitsOfShape J OmegaPlusOneCat :=
  ⟨fun D => ⟨⟨⟨
    { pt := ⟨⨆ j : J, (D.obj j).1, Set.mem_Iic.2 (ciSup_le' fun j => (D.obj j).2)⟩
      ι :=
        { app j := homOfLE (le_ciSup
            ⟨Order.succ Ordinal.omega0, by rintro _ ⟨k, rfl⟩; exact (D.obj k).2⟩ j)
          naturality _ _ _ := by subsingleton } },
    { desc s := homOfLE (show (⨆ j : J, (D.obj j).1) ≤ s.pt.1 from
        ciSup_le' fun j => leOfHom (s.ι.app j))
      fac _ _ := by subsingleton
      uniq _ _ _ := by subsingleton }⟩⟩⟩⟩

/-- **Counterexample 4.1(a)**: On the small category `OmegaPlusOneCat` with initial object and
all ordinal-indexed chain colimits, `omegaPlusOneStepFunctor` preserves colimits of every
nonempty chain of length `λ < ω`, yet `F(ω) = ω + 1 ≠ ω` and its Adámek chain fails to stabilize
at or before `κ = ω` (its minimal stabilization rank is `ω + 1 > ω`). -/
theorem counterexample_strict_lt_continuity_insufficient :
    ∃ (_ : HasInitial OmegaPlusOneCat)
      (_ : ∀ α : Ordinal.{0}, HasColimitsOfShape (Set.Iio α) OmegaPlusOneCat),
      (∀ (α : Ordinal.{0}), 0 < α → α < Ordinal.omega0 →
        PreservesColimitsOfShape (Set.Iio α) omegaPlusOneStepFunctor) ∧
      (∃ (_ : HasOrdinalColimitsUpTo.{0} OmegaPlusOneCat (Order.succ Ordinal.omega0)),
        ¬ StabilizesAt omegaPlusOneStepFunctor (Order.succ Ordinal.omega0)
          ⟨Ordinal.omega0, Set.mem_Iic.2 (Order.le_succ Ordinal.omega0)⟩ ∧
        StabilizesAt omegaPlusOneStepFunctor (Order.succ Ordinal.omega0)
          ⟨Order.succ Ordinal.omega0, Set.mem_Iic.2 (le_refl _)⟩) := by
  have hInit : HasInitial OmegaPlusOneCat :=
    (Preorder.isInitialBot (C := OmegaPlusOneCat)).hasInitial
  have hAll : ∀ α : Ordinal.{0}, HasColimitsOfShape (Set.Iio α) OmegaPlusOneCat :=
    fun α => omegaPlusOne_hasColimitsOfShape (Set.Iio α)
  have hPresLt : ∀ (α : Ordinal.{0}), 0 < α → α < Ordinal.omega0 →
      PreservesColimitsOfShape (Set.Iio α) omegaPlusOneStepFunctor := by
    intro α hpos hlt
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hlt
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rw [hn] at hpos
      exact (lt_irrefl _ hpos).elim
    · refine ⟨fun {D} => ⟨fun {c} hc => ⟨?_⟩⟩⟩
      let topIdx : Set.Iio α := ⟨((n - 1 : ℕ) : Ordinal.{0}), by
        rw [hn]
        exact (Nat.cast_lt (α := Ordinal.{0})).2 (Nat.sub_lt hn_pos Nat.one_pos)⟩
      have hmax : ∀ j : Set.Iio α, j ≤ topIdx := by
        intro j
        have hj : j.1 < (n : Ordinal.{0}) := hn ▸ j.2
        obtain ⟨m, hm⟩ := Ordinal.lt_omega0.1 (hj.trans (Ordinal.natCast_lt_omega0 n))
        change j.1 ≤ ((n - 1 : ℕ) : Ordinal.{0})
        rw [hm] at hj ⊢
        exact Nat.cast_le.2 (Nat.le_sub_one_of_lt (Nat.cast_lt.1 hj))
      have hcTop : c.pt ≤ D.obj topIdx := by
        let sc : Cocone D :=
          { pt := D.obj topIdx
            ι :=
              { app j := D.map (homOfLE (hmax j))
                naturality _ _ _ := by subsingleton } }
        exact leOfHom (hc.desc sc)
      have hEq : c.pt = D.obj topIdx := le_antisymm hcTop (leOfHom (c.ι.app topIdx))
      refine
        { desc := fun s => homOfLE (by
            have hle : omegaPlusOneStepFunctor.obj (D.obj topIdx) ≤ s.pt :=
              leOfHom (s.ι.app topIdx)
            change omegaPlusOneStepFunctor.obj c.pt ≤ s.pt
            rw [hEq]
            exact hle)
          fac := fun _ _ => by subsingleton
          uniq := fun _ _ _ => by subsingleton }
  have hOrd : HasOrdinalColimitsUpTo.{0} OmegaPlusOneCat (Order.succ Ordinal.omega0) :=
    hasOrdinalColimitsUpTo_of_forall OmegaPlusOneCat hAll (Order.succ Ordinal.omega0)
  let κ : Ordinal.{0} := Order.succ Ordinal.omega0
  have hNat : ∀ n : ℕ,
      ((adamekChain omegaPlusOneStepFunctor κ).obj
        ⟨(n : Ordinal.{0}), Set.mem_Iic.2 ((Ordinal.natCast_lt_omega0 n).le.trans
          (Order.le_succ Ordinal.omega0))⟩).1 = (n : Ordinal.{0}) := by
    intro n
    induction n with
    | zero =>
      have e : (adamekChain omegaPlusOneStepFunctor κ).obj
          ⟨(⊥ : Ordinal.{0}), Set.mem_Iic.2 bot_le⟩ ≅ (⊥ : OmegaPlusOneCat) :=
        adamekChainBotIso omegaPlusOneStepFunctor κ ≪≫
          initialIsInitial.uniqueUpToIso (Preorder.isInitialBot (C := OmegaPlusOneCat))
      have hle1 : ((adamekChain omegaPlusOneStepFunctor κ).obj
          ⟨(0 : Ordinal.{0}), Set.mem_Iic.2 bot_le⟩).1 ≤ (0 : Ordinal.{0}) := leOfHom e.hom
      exact le_antisymm hle1 bot_le
    | succ n ih =>
      have hlt : (n : Ordinal.{0}) < κ :=
        (Ordinal.natCast_lt_omega0 n).trans (Order.lt_succ Ordinal.omega0)
      have e := adamekChainSuccIso omegaPlusOneStepFunctor κ (n : Ordinal.{0}) hlt
      have hEq : (adamekChain omegaPlusOneStepFunctor κ).obj
            ⟨Order.succ (n : Ordinal.{0}), Order.succ_le_of_lt hlt⟩ =
          omegaPlusOneStepFunctor.obj
            ((adamekChain omegaPlusOneStepFunctor κ).obj ⟨(n : Ordinal.{0}), hlt.le⟩) :=
        le_antisymm (leOfHom e.hom) (leOfHom e.inv)
      have hval := congrArg Subtype.val hEq
      have hcast : ((n + 1 : ℕ) : Ordinal.{0}) = Order.succ (n : Ordinal.{0}) := by
        rw [Order.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
      have hsucc_lt : Order.succ (n : Ordinal.{0}) ≤ κ := Order.succ_le_of_lt hlt
      have hIdxEq : (⟨((n + 1 : ℕ) : Ordinal.{0}), Set.mem_Iic.2
          ((Ordinal.natCast_lt_omega0 (n + 1)).le.trans (Order.le_succ Ordinal.omega0))⟩ :
            Set.Iic κ) = ⟨Order.succ (n : Ordinal.{0}), hsucc_lt⟩ := Subtype.ext hcast
      calc ((adamekChain omegaPlusOneStepFunctor κ).obj
              ⟨((n + 1 : ℕ) : Ordinal.{0}), Set.mem_Iic.2
                ((Ordinal.natCast_lt_omega0 (n + 1)).le.trans (Order.le_succ Ordinal.omega0))⟩).1
          = ((adamekChain omegaPlusOneStepFunctor κ).obj
              ⟨Order.succ (n : Ordinal.{0}), hsucc_lt⟩).1 := by rw [hIdxEq]
        _ = (omegaPlusOneStepFunctor.obj
              ((adamekChain omegaPlusOneStepFunctor κ).obj ⟨(n : Ordinal.{0}), hlt.le⟩)).1 := hval
        _ = min (Order.succ (n : Ordinal.{0})) κ := by
            rw [omegaPlusOneStepFunctor_obj_val, ih]
        _ = Order.succ (n : Ordinal.{0}) := min_eq_left hsucc_lt
        _ = ((n + 1 : ℕ) : Ordinal.{0}) := hcast.symm
  have hOmega :
      ((adamekChain omegaPlusOneStepFunctor κ).obj
        ⟨Ordinal.omega0, Set.mem_Iic.2 (Order.le_succ Ordinal.omega0)⟩).1 = Ordinal.omega0 := by
    have hc := adamekChainIsColimit omegaPlusOneStepFunctor κ Ordinal.omega0
      (Order.le_succ Ordinal.omega0) Ordinal.isSuccLimit_omega0
    have hge : Ordinal.omega0 ≤
        ((adamekChain omegaPlusOneStepFunctor κ).obj
          ⟨Ordinal.omega0, Set.mem_Iic.2 (Order.le_succ Ordinal.omega0)⟩).1 := by
      refine Ordinal.omega0_le.2 fun n => ?_
      have hle : ((adamekChain omegaPlusOneStepFunctor κ).obj
          ⟨(n : Ordinal.{0}), Set.mem_Iic.2 ((Ordinal.natCast_lt_omega0 n).le.trans
            (Order.le_succ Ordinal.omega0))⟩).1 ≤
          ((adamekChain omegaPlusOneStepFunctor κ).obj
            ⟨Ordinal.omega0, Set.mem_Iic.2 (Order.le_succ Ordinal.omega0)⟩).1 :=
        leOfHom ((adamekChain omegaPlusOneStepFunctor κ).map
          (homOfLE (Ordinal.natCast_lt_omega0 n).le))
      rw [hNat n] at hle
      exact hle
    have hle : ((adamekChain omegaPlusOneStepFunctor κ).obj
        ⟨Ordinal.omega0, Set.mem_Iic.2 (Order.le_succ Ordinal.omega0)⟩).1 ≤ Ordinal.omega0 := by
      let omegaObj : OmegaPlusOneCat :=
        ⟨Ordinal.omega0, Set.mem_Iic.2 (Order.le_succ Ordinal.omega0)⟩
      let sc : Cocone ((Set.principalSegIio
          (⟨Ordinal.omega0, Set.mem_Iic.2 (Order.le_succ Ordinal.omega0)⟩ :
            Set.Iic κ)).monotone.functor ⋙ adamekChain omegaPlusOneStepFunctor κ) :=
        { pt := omegaObj
          ι :=
            { app j := homOfLE (by
                obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 j.2
                have hEqj : j.1 = ⟨(n : Ordinal.{0}), Set.mem_Iic.2
                    ((Ordinal.natCast_lt_omega0 n).le.trans (Order.le_succ Ordinal.omega0))⟩ :=
                  Subtype.ext hn
                change ((adamekChain omegaPlusOneStepFunctor κ).obj j.1).1 ≤ Ordinal.omega0
                rw [hEqj, hNat n]
                exact (Ordinal.natCast_lt_omega0 n).le)
              naturality _ _ _ := by subsingleton } }
      exact leOfHom (hc.desc sc)
    exact le_antisymm hle hge
  have hNotStab : ¬ StabilizesAt omegaPlusOneStepFunctor κ
      ⟨Ordinal.omega0, Set.mem_Iic.2 (Order.le_succ Ordinal.omega0)⟩ := by
    intro hstab
    have hinv := @inv _ _ _ _ (adamekChainStr omegaPlusOneStepFunctor κ
      ⟨Ordinal.omega0, Set.mem_Iic.2 (Order.le_succ Ordinal.omega0)⟩) hstab
    have hle : (omegaPlusOneStepFunctor.obj ((adamekChain omegaPlusOneStepFunctor κ).obj
        ⟨Ordinal.omega0, Set.mem_Iic.2 (Order.le_succ Ordinal.omega0)⟩)).1 ≤
        ((adamekChain omegaPlusOneStepFunctor κ).obj
          ⟨Ordinal.omega0, Set.mem_Iic.2 (Order.le_succ Ordinal.omega0)⟩).1 :=
      leOfHom hinv
    rw [omegaPlusOneStepFunctor_obj_val, hOmega, min_self] at hle
    exact (Order.lt_succ Ordinal.omega0).not_ge hle
  have hStabSucc : StabilizesAt omegaPlusOneStepFunctor κ
      ⟨Order.succ Ordinal.omega0, Set.mem_Iic.2 (le_refl _)⟩ := by
    have hlt : Ordinal.omega0 < κ := Order.lt_succ Ordinal.omega0
    have e := adamekChainSuccIso omegaPlusOneStepFunctor κ Ordinal.omega0 hlt
    have hEq : ((adamekChain omegaPlusOneStepFunctor κ).obj ⟨κ, Set.mem_Iic.2 (le_refl _)⟩).1 =
        κ := by
      have h1 : (adamekChain omegaPlusOneStepFunctor κ).obj ⟨κ, Set.mem_Iic.2 (le_refl _)⟩ =
          omegaPlusOneStepFunctor.obj ((adamekChain omegaPlusOneStepFunctor κ).obj
            ⟨Ordinal.omega0, hlt.le⟩) :=
        le_antisymm (leOfHom e.hom) (leOfHom e.inv)
      have hval := congrArg Subtype.val h1
      rw [omegaPlusOneStepFunctor_obj_val, hOmega, min_self] at hval
      exact hval
    refine ⟨⟨homOfLE ?_, by subsingleton, by subsingleton⟩⟩
    change (omegaPlusOneStepFunctor.obj ((adamekChain omegaPlusOneStepFunctor κ).obj
      ⟨κ, Set.mem_Iic.2 (le_refl _)⟩)).1 ≤
      ((adamekChain omegaPlusOneStepFunctor κ).obj ⟨κ, Set.mem_Iic.2 (le_refl _)⟩).1
    rw [omegaPlusOneStepFunctor_obj_val, hEq]
    exact min_le_right _ _
  exact ⟨hInit, hAll, hPresLt, hOrd, hNotStab, hStabSucc⟩

end StrictLtContinuity

/-! ### Counterexample 2: Arbitrary Isomorphism `X_1 ≅ X_2` Does Not Imply Initiality -/

section SplitIdempotent

/-- Objects of the 3-object small category with initial object `I` and split idempotent
`e = ret ≫ sec : A ⟶ A` through `B`. -/
inductive SplitIdemObj : Type
  | I | A | B
  deriving DecidableEq

/-- Morphisms of `SplitIdemObj`. -/
inductive SplitIdemHom : SplitIdemObj → SplitIdemObj → Type
  | idI : SplitIdemHom .I .I
  | toA : SplitIdemHom .I .A
  | toB : SplitIdemHom .I .B
  | idA : SplitIdemHom .A .A
  | idem : SplitIdemHom .A .A
  | ret : SplitIdemHom .A .B
  | sec : SplitIdemHom .B .A
  | idB : SplitIdemHom .B .B
  deriving DecidableEq

/-- Composition of morphisms in `SplitIdemObj`. -/
@[expose] def splitIdemComp : ∀ {X Y Z : SplitIdemObj},
    SplitIdemHom X Y → SplitIdemHom Y Z → SplitIdemHom X Z
  | .I, .I, _, .idI, g => g
  | .I, .A, .A, .toA, .idA => .toA
  | .I, .A, .A, .toA, .idem => .toA
  | .I, .A, .B, .toA, .ret => .toB
  | .I, .B, .A, .toB, .sec => .toA
  | .I, .B, .B, .toB, .idB => .toB
  | .A, .A, _, .idA, g => g
  | .A, .A, .A, .idem, .idA => .idem
  | .A, .A, .A, .idem, .idem => .idem
  | .A, .A, .B, .idem, .ret => .ret
  | .A, .B, .A, .ret, .sec => .idem
  | .A, .B, .B, .ret, .idB => .ret
  | .B, .A, .A, .sec, .idA => .sec
  | .B, .A, .A, .sec, .idem => .sec
  | .B, .A, .B, .sec, .ret => .idB
  | .B, .B, _, .idB, g => g

/-- Small category structure on `SplitIdemObj`. -/
instance instSmallCategorySplitIdemObj : SmallCategory SplitIdemObj where
  Hom := SplitIdemHom
  id
    | .I => .idI
    | .A => .idA
    | .B => .idB
  comp := splitIdemComp
  id_comp := by rintro X Y f; cases f <;> rfl
  comp_id := by rintro X Y f; cases f <;> rfl
  assoc := by rintro W X Y Z f g h; cases f <;> cases g <;> cases h <;> rfl

/-- Endofunctor on `SplitIdemObj` mapping `I ↦ A`, `toA ↦ idem`, `toB ↦ ret`, and acting as the
identity on the full subcategory `{A, B}`. -/
@[expose] def splitIdemFunctor : SplitIdemObj ⥤ SplitIdemObj where
  obj
    | .I => .A
    | .A => .A
    | .B => .B
  map
    | .idI => .idA
    | .toA => .idem
    | .toB => .ret
    | .idA => .idA
    | .idem => .idem
    | .ret => .ret
    | .sec => .sec
    | .idB => .idB
  map_id := by rintro X; cases X <;> rfl
  map_comp := by rintro X Y Z f g; cases f <;> cases g <;> rfl

private theorem splitIdem_toI_false {X : SplitIdemObj} (hX : X ≠ .I)
    (f : X ⟶ SplitIdemObj.I) : False := by
  cases X with
  | I => exact hX rfl
  | A => cases f
  | B => cases f

private def splitIdemToB : ∀ (X : SplitIdemObj), X ⟶ SplitIdemObj.B
  | .I => .toB
  | .A => .ret
  | .B => .idB

private lemma splitIdemHom_toB_unique {X : SplitIdemObj} (f g : X ⟶ SplitIdemObj.B) : f = g := by
  cases f <;> cases g <;> rfl

private lemma splitIdem_comp_toB {X Y : SplitIdemObj} (f : X ⟶ Y) :
    f ≫ splitIdemToB Y = splitIdemToB X :=
  splitIdemHom_toB_unique _ _

private def splitIdemDescB : ∀ {X : SplitIdemObj}, X ≠ .I → (SplitIdemObj.B ⟶ X)
  | .I, h => (h rfl).elim
  | .A, _ => .sec
  | .B, _ => .idB

private lemma splitIdem_hom_toA_unique {X : SplitIdemObj} (hX : X ≠ .A)
    (f g : X ⟶ SplitIdemObj.A) : f = g := by
  cases X with
  | A => exact (hX rfl).elim
  | I => cases f; cases g; rfl
  | B => cases f; cases g; rfl

private lemma splitIdem_fac_AB {X Y : SplitIdemObj} (hX : X = .A) (hY : Y = .B) (f : X ⟶ Y)
    (sk : Y ⟶ SplitIdemObj.A) (sj : X ⟶ SplitIdemObj.A) (hw : f ≫ sk = sj) :
    splitIdemToB X ≫ SplitIdemHom.sec = sj := by
  subst hX; subst hY; cases f; cases sk; exact hw

private lemma splitIdem_fac_AA {X Y : SplitIdemObj} (hX : X = .A) (hY : Y = .A) (f : X ⟶ Y)
    (hne : f ≫ eqToHom hY ≠ eqToHom hX) (sk : Y ⟶ SplitIdemObj.A) (sj : X ⟶ SplitIdemObj.A)
    (hw : f ≫ sk = sj) : splitIdemToB X ≫ SplitIdemHom.sec = sj := by
  subst hX; subst hY
  cases f with
  | idA => exact (hne rfl).elim
  | idem => cases sk <;> exact hw

private lemma splitIdemHom_I_eq {X Y : SplitIdemObj} (hX : X = .I) (hY : Y = .I) (f : X ⟶ Y) :
    f = eqToHom (hX.trans hY.symm) := by
  subst hX; subst hY; cases f; rfl

private def splitIdem_isInitial_I : IsInitial SplitIdemObj.I :=
  IsInitial.ofUniqueHom
    (fun Y =>
      match Y with
      | .I => .idI
      | .A => .toA
      | .B => .toB)
    (fun Y f => by cases f <;> rfl)

private theorem splitIdem_hasColimitsOfShape_linearOrder {J : Type*} [LinearOrder J] :
    HasColimitsOfShape J SplitIdemObj := by
  classical
  refine ⟨fun D => ?_⟩
  by_cases hAllI : ∀ j : J, D.obj j = .I
  · refine ⟨⟨⟨
      { pt := .I
        ι :=
          { app j := eqToHom (hAllI j)
            naturality j₁ j₂ u := by
              simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
              rw [splitIdemHom_I_eq (hAllI j₁) (hAllI j₂) (D.map u), eqToHom_trans] } },
      { desc s :=
          if hne : Nonempty J then
            let j₀ := Classical.arbitrary J
            eqToHom (hAllI j₀).symm ≫ s.ι.app j₀
          else splitIdem_isInitial_I.to s.pt
        fac s j := by
          have hne : Nonempty J := ⟨j⟩
          simp only [hne, ↓reduceDIte]
          let j₀ := Classical.arbitrary J
          rcases le_total j j₀ with h | h
          · have hw := s.w (homOfLE h)
            rw [splitIdemHom_I_eq (hAllI j) (hAllI j₀) (D.map (homOfLE h))] at hw
            simpa [Category.assoc] using hw
          · have hw := s.w (homOfLE h)
            rw [splitIdemHom_I_eq (hAllI j₀) (hAllI j) (D.map (homOfLE h))] at hw
            have h1 := congrArg (fun g => eqToHom ((hAllI j).trans (hAllI j₀).symm) ≫ g) hw
            simpa [Category.assoc] using h1.symm
        uniq s m hm := by
          apply splitIdem_isInitial_I.hom_ext }⟩⟩⟩
  · push Not at hAllI
    obtain ⟨j₀, hj₀⟩ := hAllI
    by_cases hEvA : ∃ j : J, ∃ hj : D.obj j = .A,
        ∀ (k : J) (hjk : j ≤ k), ∃ hk : D.obj k = .A,
          D.map (homOfLE hjk) ≫ eqToHom hk = eqToHom hj
    · obtain ⟨jA, hjA, htail⟩ := hEvA
      let legA (i : J) : D.obj i ⟶ SplitIdemObj.A :=
        if hi : i ≤ jA then D.map (homOfLE hi) ≫ eqToHom hjA
        else eqToHom (htail i (le_of_not_ge hi)).1
      have hlegA_nat : ∀ {i₁ i₂ : J} (u : i₁ ⟶ i₂), D.map u ≫ legA i₂ = legA i₁ := by
        intro i₁ i₂ u
        have h₁₂ : i₁ ≤ i₂ := leOfHom u
        dsimp only [legA]
        split_ifs with h₂ h₁ h₁
        · rw [← Category.assoc, ← Functor.map_comp]; rfl
        · exact (h₁ (h₁₂.trans h₂)).elim
        · have hj₂ : jA ≤ i₂ := le_of_not_ge h₂
          obtain ⟨hEq₂, hmap₂⟩ := htail i₂ hj₂
          have hfac : D.map u = D.map (homOfLE h₁) ≫ D.map (homOfLE hj₂) := by
            rw [← Functor.map_comp]; rfl
          rw [hfac, Category.assoc, hmap₂]
        · have hj₁ : jA ≤ i₁ := le_of_not_ge h₁
          have hj₂ : jA ≤ i₂ := le_of_not_ge h₂
          obtain ⟨hEq₁, hmap₁⟩ := htail i₁ hj₁
          obtain ⟨hEq₂, hmap₂⟩ := htail i₂ hj₂
          have hcomp : D.map (homOfLE hj₁) ≫ D.map u = D.map (homOfLE hj₂) := by
            rw [← Functor.map_comp]; rfl
          have hEq : eqToHom hjA ≫ eqToHom hEq₁.symm ≫ D.map u ≫ eqToHom hEq₂ = eqToHom hjA := by
            calc eqToHom hjA ≫ eqToHom hEq₁.symm ≫ D.map u ≫ eqToHom hEq₂
                = (D.map (homOfLE hj₁) ≫ eqToHom hEq₁) ≫ eqToHom hEq₁.symm ≫
                    D.map u ≫ eqToHom hEq₂ := by rw [hmap₁]
              _ = D.map (homOfLE hj₁) ≫ D.map u ≫ eqToHom hEq₂ := by
                  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
              _ = D.map (homOfLE hj₂) ≫ eqToHom hEq₂ := by rw [← Category.assoc, hcomp]
              _ = eqToHom hjA := hmap₂
          have hIdA : eqToHom hEq₁.symm ≫ D.map u ≫ eqToHom hEq₂ = 𝟙 SplitIdemObj.A := by
            have := congrArg (fun m => eqToHom hjA.symm ≫ m) hEq
            simpa [Category.assoc] using this
          have := congrArg (fun m => eqToHom hEq₁ ≫ m) hIdA
          simpa [Category.assoc] using this
      refine ⟨⟨⟨
        { pt := .A
          ι :=
            { app := legA
              naturality _ _ u := by
                simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
                exact hlegA_nat u } },
        { desc s := eqToHom hjA.symm ≫ s.ι.app jA
          fac s i := by
            dsimp only [legA]
            split_ifs with hi
            · rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
              exact s.w (homOfLE hi)
            · have hji : jA ≤ i := le_of_not_ge hi
              obtain ⟨hEq, hmap⟩ := htail i hji
              have hw := s.w (homOfLE hji)
              calc eqToHom hEq ≫ eqToHom hjA.symm ≫ s.ι.app jA
                  = eqToHom hEq ≫ eqToHom hjA.symm ≫ D.map (homOfLE hji) ≫ s.ι.app i := by
                    rw [← hw]
                _ = (eqToHom hEq ≫ eqToHom hjA.symm ≫ D.map (homOfLE hji) ≫ eqToHom hEq) ≫
                      eqToHom hEq.symm ≫ s.ι.app i := by
                    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
                _ = s.ι.app i := by
                    rw [hmap]
                    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          uniq s m hm := by
            have h := hm jA
            dsimp only [legA] at h
            simp only [le_refl, ↓reduceDIte] at h
            change (D.map (𝟙 jA) ≫ eqToHom hjA) ≫ m = s.ι.app jA at h
            rw [D.map_id, Category.id_comp] at h
            have := congrArg (fun g => eqToHom hjA.symm ≫ g) h
            simpa [Category.assoc] using this }⟩⟩⟩
    · refine ⟨⟨⟨
        { pt := .B
          ι :=
            { app j := splitIdemToB (D.obj j)
              naturality _ _ u := by
                simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
                exact splitIdem_comp_toB (D.map u) } },
        { desc s := splitIdemDescB (fun hpt => splitIdem_toI_false hj₀ (s.ι.app j₀ ≫ eqToHom hpt))
          fac s j := by
            rcases s with ⟨pt, ι⟩
            cases pt with
            | I => exact (splitIdem_toI_false hj₀ (ι.app j₀)).elim
            | B => exact splitIdemHom_toB_unique _ _
            | A =>
              dsimp only [splitIdemDescB]
              by_cases hDj : D.obj j = .A
              · push Not at hEvA
                obtain ⟨k, hjk, hnot⟩ := hEvA j hDj
                have hw : D.map (homOfLE hjk) ≫ ι.app k = ι.app j := by
                  simp
                cases hDk : D.obj k with
                | I => exact (splitIdem_toI_false (by rw [hDj]; decide)
                    (D.map (homOfLE hjk) ≫ eqToHom hDk)).elim
                | B => exact splitIdem_fac_AB hDj hDk (D.map (homOfLE hjk)) (ι.app k) (ι.app j) hw
                | A =>
                  exact splitIdem_fac_AA hDj hDk (D.map (homOfLE hjk)) (hnot hDk)
                    (ι.app k) (ι.app j) hw
              · exact splitIdem_hom_toA_unique hDj _ _
          uniq s m hm := by
            rcases s with ⟨pt, ι⟩
            cases pt with
            | I => exact (splitIdem_toI_false hj₀ (ι.app j₀)).elim
            | A => exact splitIdem_hom_toA_unique (by decide : SplitIdemObj.B ≠ SplitIdemObj.A) _ _
            | B => exact splitIdemHom_toB_unique _ _ }⟩⟩⟩

private theorem splitIdemFunctor_preservesColimitsOfShape_nonempty {J : Type*} [LinearOrder J]
    [Nonempty J] : PreservesColimitsOfShape J splitIdemFunctor := by
  classical
  refine ⟨fun {D} => ⟨fun {c} hc => ?_⟩⟩
  let j₀ := Classical.arbitrary J
  by_cases hAllI : ∀ j : J, D.obj j = .I
  · have hIsoI : c.pt ≅ .I := by
      let cI : Cocone D :=
        { pt := .I
          ι :=
            { app j := eqToHom (hAllI j)
              naturality j₁ j₂ u := by
                simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
                rw [splitIdemHom_I_eq (hAllI j₁) (hAllI j₂) (D.map u), eqToHom_trans] } }
      exact ⟨hc.desc cI, eqToHom (hAllI j₀).symm ≫ c.ι.app j₀,
        hc.hom_ext fun j => by
          rcases le_total j j₀ with h | h
          · have hw := c.w (homOfLE h)
            have hfac := hc.fac cI j
            rw [splitIdemHom_I_eq (hAllI j) (hAllI j₀) (D.map (homOfLE h))] at hw
            rw [Category.comp_id, ← Category.assoc, hfac]
            simpa [cI, Category.assoc] using hw
          · have hw := c.w (homOfLE h)
            have hfac := hc.fac cI j
            rw [splitIdemHom_I_eq (hAllI j₀) (hAllI j) (D.map (homOfLE h))] at hw
            rw [Category.comp_id, ← Category.assoc, hfac]
            have h1 := congrArg (fun g => eqToHom ((hAllI j).trans (hAllI j₀).symm) ≫ g) hw
            simpa [cI, Category.assoc] using h1.symm,
        by apply splitIdem_isInitial_I.hom_ext⟩
    have hcEqI : c.pt = .I := by
      cases hpt : c.pt with
      | I => rfl
      | A => exact (splitIdem_toI_false (by decide) (eqToHom hpt.symm ≫ hIsoI.hom)).elim
      | B => exact (splitIdem_toI_false (by decide) (eqToHom hpt.symm ≫ hIsoI.hom)).elim
    refine ⟨
      { desc s := eqToHom (by
          change splitIdemFunctor.obj c.pt = splitIdemFunctor.obj (D.obj j₀)
          rw [hcEqI, hAllI j₀]) ≫ s.ι.app j₀
        fac s j := by
          have hj := hAllI j
          have hj₀ := hAllI j₀
          have hci : c.ι.app j = eqToHom (hj.trans hcEqI.symm) :=
            splitIdemHom_I_eq hj hcEqI (c.ι.app j)
          rcases le_total j j₀ with h | h
          · have hw := s.w (homOfLE h)
            have hDu : D.map (homOfLE h) = eqToHom (hj.trans hj₀.symm) :=
              splitIdemHom_I_eq hj hj₀ (D.map (homOfLE h))
            dsimp only [Functor.mapCocone_ι_app]
            rw [hci, eqToHom_map, ← Category.assoc, eqToHom_trans]
            rw [Functor.comp_map, hDu, eqToHom_map] at hw
            exact hw
          · have hw := s.w (homOfLE h)
            have hDu : D.map (homOfLE h) = eqToHom (hj₀.trans hj.symm) :=
              splitIdemHom_I_eq hj₀ hj (D.map (homOfLE h))
            dsimp only [Functor.mapCocone_ι_app]
            rw [hci, eqToHom_map, ← Category.assoc, eqToHom_trans]
            rw [Functor.comp_map, hDu, eqToHom_map] at hw
            have hw' := congrArg
              (fun g => eqToHom (congrArg splitIdemFunctor.obj (hj.trans hj₀.symm)) ≫ g) hw
            simpa [Category.assoc] using hw'.symm
        uniq s m hm := by
          have h := hm j₀
          have hj₀ := hAllI j₀
          have hci : c.ι.app j₀ = eqToHom (hj₀.trans hcEqI.symm) :=
            splitIdemHom_I_eq hj₀ hcEqI (c.ι.app j₀)
          dsimp only [Functor.mapCocone_ι_app] at h
          rw [hci, eqToHom_map] at h
          have := congrArg
            (fun g => eqToHom (congrArg splitIdemFunctor.obj (hcEqI.trans hj₀.symm)) ≫ g) h
          simpa [Category.assoc] using this }⟩
  · push Not at hAllI
    obtain ⟨j₁, hj₁⟩ := hAllI
    refine ⟨?_⟩
    have hge_neI : ∀ j : J, j₁ ≤ j → D.obj j ≠ .I := fun j hle hEq =>
      splitIdem_toI_false hj₁ (D.map (homOfLE hle) ≫ eqToHom hEq)
    have hpt_neI : c.pt ≠ .I := fun hEq =>
      splitIdem_toI_false hj₁ (c.ι.app j₁ ≫ eqToHom hEq)
    have hF_eq : ∀ X : SplitIdemObj, X ≠ .I → splitIdemFunctor.obj X = X := fun X hX => by
      cases X with
      | I => exact (hX rfl).elim
      | A => rfl
      | B => rfl
    have hF_map : ∀ {X Y : SplitIdemObj} (hX : X ≠ .I) (hY : Y ≠ .I) (f : X ⟶ Y),
        splitIdemFunctor.map f = eqToHom (hF_eq X hX) ≫ f ≫ eqToHom (hF_eq Y hY).symm := by
      intro X Y hX hY f
      cases X <;> cases Y <;> first | exact (hX rfl).elim | exact (hY rfl).elim | cases f <;> rfl
    have hle_j1_of_I : ∀ j : J, D.obj j = .I → j ≤ j₁ := fun j hj => by
      by_contra hgt
      exact hge_neI j (le_of_not_ge hgt) hj
    let liftCocone (s : Cocone (D ⋙ splitIdemFunctor)) : Cocone D :=
      { pt := s.pt
        ι :=
          { app j :=
              if hj : D.obj j = .I then
                D.map (homOfLE (hle_j1_of_I j hj)) ≫
                  eqToHom (hF_eq (D.obj j₁) hj₁).symm ≫ s.ι.app j₁
              else eqToHom (hF_eq (D.obj j) hj).symm ≫ s.ι.app j
            naturality j a u := by
              simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
              split_ifs with ha hj hj
              · rw [← Category.assoc, ← Functor.map_comp]; rfl
              · exact (splitIdem_toI_false hj (D.map u ≫ eqToHom ha)).elim
              · rcases le_total j₁ a with h1a | ha1
                · have hw := s.w (homOfLE h1a)
                  rw [Functor.comp_map, hF_map hj₁ ha] at hw
                  have hsplit : D.map u =
                      D.map (homOfLE (hle_j1_of_I j hj)) ≫ D.map (homOfLE h1a) := by
                    rw [← Functor.map_comp]; rfl
                  rw [hsplit, Category.assoc]
                  have hw' := congrArg (fun g => eqToHom (hF_eq (D.obj j₁) hj₁).symm ≫ g) hw
                  simpa [Category.assoc] using congrArg (fun g => D.map _ ≫ g) hw'
                · have hw := s.w (homOfLE ha1)
                  rw [Functor.comp_map, hF_map ha hj₁] at hw
                  have hsplit : D.map (homOfLE (hle_j1_of_I j hj)) =
                      D.map u ≫ D.map (homOfLE ha1) := by
                    rw [← Functor.map_comp]; rfl
                  rw [hsplit, Category.assoc]
                  have hw' := congrArg (fun g => eqToHom (hF_eq (D.obj a) ha).symm ≫ g) hw
                  simpa [Category.assoc] using congrArg (fun g => D.map u ≫ g) hw'.symm
              · have hw := s.w u
                rw [Functor.comp_map, hF_map hj ha] at hw
                have hw' := congrArg (fun g => eqToHom (hF_eq (D.obj j) hj).symm ≫ g) hw
                simpa [Category.assoc] using hw' } }
    refine
      { desc s := eqToHom (hF_eq c.pt hpt_neI) ≫ hc.desc (liftCocone s)
        fac s j := by
          dsimp only [Functor.mapCocone_ι_app]
          by_cases hj : D.obj j = .I
          · have hjlt : j ≤ j₁ := hle_j1_of_I j hj
            have hci : c.ι.app j = D.map (homOfLE hjlt) ≫ c.ι.app j₁ := (c.w (homOfLE hjlt)).symm
            rw [hci, Functor.map_comp, Category.assoc]
            have hfac1 : splitIdemFunctor.map (c.ι.app j₁) ≫ eqToHom (hF_eq c.pt hpt_neI) ≫
                hc.desc (liftCocone s) = s.ι.app j₁ := by
              rw [hF_map hj₁ hpt_neI, Category.assoc, Category.assoc, eqToHom_trans_assoc,
                eqToHom_refl, Category.id_comp, hc.fac (liftCocone s) j₁]
              dsimp only [liftCocone]
              simp only [hj₁, ↓reduceDIte, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
            rw [hfac1]
            exact s.w (homOfLE hjlt)
          · rw [hF_map hj hpt_neI, Category.assoc, Category.assoc, eqToHom_trans_assoc,
              eqToHom_refl, Category.id_comp, hc.fac (liftCocone s) j]
            dsimp only [liftCocone]
            simp only [hj, ↓reduceDIte, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        uniq s m hm := by
          have hm' : eqToHom (hF_eq c.pt hpt_neI).symm ≫ m = hc.desc (liftCocone s) := by
            refine hc.uniq (liftCocone s) _ fun j => ?_
            by_cases hj : D.obj j = .I
            · have hjlt : j ≤ j₁ := hle_j1_of_I j hj
              have hci : c.ι.app j = D.map (homOfLE hjlt) ≫ c.ι.app j₁ :=
                (c.w (homOfLE hjlt)).symm
              dsimp only [liftCocone]
              simp only [hj, ↓reduceDIte]
              rw [hci, Category.assoc]
              have hm1 := hm j₁
              dsimp only [Functor.mapCocone_ι_app] at hm1
              rw [hF_map hj₁ hpt_neI] at hm1
              have h1 := congrArg (fun g => eqToHom (hF_eq (D.obj j₁) hj₁).symm ≫ g) hm1
              simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at h1
              rw [h1]
            · dsimp only [liftCocone]
              simp only [hj, ↓reduceDIte]
              have hmj := hm j
              dsimp only [Functor.mapCocone_ι_app] at hmj
              rw [hF_map hj hpt_neI] at hmj
              have h1 := congrArg (fun g => eqToHom (hF_eq (D.obj j) hj).symm ≫ g) hmj
              simpa [Category.assoc] using h1
          rw [← hm', ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] }

/-- **Counterexample 4.1(b)**: On the 3-object small category `SplitIdemObj` with initial object
`I`, all ordinal-indexed chain colimits, and `ω`-continuous endofunctor `splitIdemFunctor`, the
Adámek chain satisfies `X_1 ≅ X_2` (both are isomorphic to `A`), yet `w_{1,2}` is the
non-invertible idempotent `e : A ⟶ A` and `X_1 ≅ A` cannot carry an initial
`splitIdemFunctor`-algebra (because the initial algebra has carrier `B ≇ A`). -/
theorem counterexample_arbitrary_iso_not_initial :
    ∃ (_ : HasInitial SplitIdemObj)
      (_ : HasOrdinalColimitsUpTo.{0} SplitIdemObj (Ordinal.omega0 : Ordinal.{0}))
      (_ : PreservesColimitsOfShape (Set.Iio (Ordinal.omega0 : Ordinal.{0})) splitIdemFunctor),
      Nonempty ((adamekChain splitIdemFunctor (Ordinal.omega0 : Ordinal.{0})).obj
          ⟨(1 : Ordinal.{0}), Set.mem_Iic.2 (by simpa using (Ordinal.natCast_lt_omega0 1).le)⟩ ≅
        (adamekChain splitIdemFunctor (Ordinal.omega0 : Ordinal.{0})).obj
          ⟨(2 : Ordinal.{0}), Set.mem_Iic.2 (by simpa using (Ordinal.natCast_lt_omega0 2).le)⟩) ∧
      (∀ (str : splitIdemFunctor.obj
          ((adamekChain splitIdemFunctor (Ordinal.omega0 : Ordinal.{0})).obj
            ⟨(1 : Ordinal.{0}), Set.mem_Iic.2 (by simpa using (Ordinal.natCast_lt_omega0 1).le)⟩) ⟶
          (adamekChain splitIdemFunctor (Ordinal.omega0 : Ordinal.{0})).obj
            ⟨(1 : Ordinal.{0}), Set.mem_Iic.2 (by simpa using (Ordinal.natCast_lt_omega0 1).le)⟩),
        ¬ Nonempty (IsInitial (⟨_, str⟩ : Algebra splitIdemFunctor))) := by
  have hInit : HasInitial SplitIdemObj := splitIdem_isInitial_I.hasInitial
  have hOrd : HasOrdinalColimitsUpTo.{0} SplitIdemObj (Ordinal.omega0 : Ordinal.{0}) :=
    { hasColimitsOfShape_Iio := fun _ _ _ => splitIdem_hasColimitsOfShape_linearOrder }
  have : Nonempty (Set.Iio (Ordinal.omega0 : Ordinal.{0})) := ⟨⟨0, Ordinal.omega0_pos⟩⟩
  have hPres : PreservesColimitsOfShape (Set.Iio (Ordinal.omega0 : Ordinal.{0}))
      splitIdemFunctor := splitIdemFunctor_preservesColimitsOfShape_nonempty
  have e0 : (adamekChain splitIdemFunctor (Ordinal.omega0 : Ordinal.{0})).obj
      ⟨(0 : Ordinal.{0}), Set.mem_Iic.2 bot_le⟩ ≅ SplitIdemObj.I :=
    adamekChainBotIso splitIdemFunctor (Ordinal.omega0 : Ordinal.{0}) ≪≫
      initialIsInitial.uniqueUpToIso splitIdem_isInitial_I
  have h0lt : (0 : Ordinal.{0}) < Ordinal.omega0 := Ordinal.omega0_pos
  have h1lt : (1 : Ordinal.{0}) < Ordinal.omega0 := by simp
  have h2lt : (2 : Ordinal.{0}) < Ordinal.omega0 := by simp
  have h1Eq : Order.succ (0 : Ordinal.{0}) = 1 := by simp
  have h2Eq : Order.succ (1 : Ordinal.{0}) = 2 := by
    rw [Order.succ_eq_add_one, one_add_one_eq_two]
  have e1 : (adamekChain splitIdemFunctor (Ordinal.omega0 : Ordinal.{0})).obj
      ⟨(1 : Ordinal.{0}), Set.mem_Iic.2 h1lt.le⟩ ≅ SplitIdemObj.A :=
    eqToIso (congrArg (adamekChain splitIdemFunctor (Ordinal.omega0 : Ordinal.{0})).obj
      (Subtype.ext h1Eq.symm)) ≪≫
      adamekChainSuccIso splitIdemFunctor (Ordinal.omega0 : Ordinal.{0}) 0 h0lt ≪≫
      splitIdemFunctor.mapIso e0
  have e2 : (adamekChain splitIdemFunctor (Ordinal.omega0 : Ordinal.{0})).obj
      ⟨(2 : Ordinal.{0}), Set.mem_Iic.2 h2lt.le⟩ ≅ SplitIdemObj.A :=
    eqToIso (congrArg (adamekChain splitIdemFunctor (Ordinal.omega0 : Ordinal.{0})).obj
      (Subtype.ext h2Eq.symm)) ≪≫
      adamekChainSuccIso splitIdemFunctor (Ordinal.omega0 : Ordinal.{0}) 1 h1lt ≪≫
      splitIdemFunctor.mapIso e1
  refine ⟨hInit, hOrd, hPres, ⟨e1 ≪≫ e2.symm⟩, ?_⟩
  have hBInit : IsInitial (⟨SplitIdemObj.B, SplitIdemHom.idB⟩ : Algebra splitIdemFunctor) :=
    IsInitial.ofUniqueHom
      (fun Y =>
        match Y with
        | ⟨.I, s⟩ => (splitIdem_toI_false (by decide) s).elim
        | ⟨.B, s⟩ => { f := .idB, h := by cases s; rfl }
        | ⟨.A, s⟩ => { f := .sec, h := by cases s <;> rfl })
      (fun Y g => by
        rcases Y with ⟨a, s⟩
        cases a with
        | I => exact (splitIdem_toI_false (by decide) s).elim
        | B => apply Algebra.Hom.ext; cases g.f; rfl
        | A => apply Algebra.Hom.ext; cases g.f; rfl)
  intro str ⟨hX1Init⟩
  have hAlgIso : (⟨_, str⟩ : Algebra splitIdemFunctor) ≅ ⟨SplitIdemObj.B, SplitIdemHom.idB⟩ :=
    IsInitial.uniqueUpToIso hX1Init hBInit
  have hAB : SplitIdemObj.A ≅ SplitIdemObj.B := e1.symm ≪≫ (Algebra.forget _).mapIso hAlgIso
  have hcomp : hAB.hom ≫ hAB.inv = SplitIdemHom.idA := hAB.hom_inv_id
  cases h1 : hAB.hom
  cases h2 : hAB.inv
  rw [h1, h2] at hcomp
  change SplitIdemHom.idem = SplitIdemHom.idA at hcomp
  cases hcomp

end SplitIdempotent

/-! ### Counterexample 3: Plain Morphisms `X_Θ ⟶ Z` Need Not Be Unique -/

section Involution

/-- Objects of the 3-object small category with initial object `I`, `End(A) = {id}`,
`Aut(B) ≅ ℤ/2ℤ`, and two distinct morphisms `A ⟶ B`. -/
inductive InvolutionObj : Type
  | I | A | B
  deriving DecidableEq

/-- Morphisms of `InvolutionObj`. -/
inductive InvolutionHom : InvolutionObj → InvolutionObj → Type
  | idI : InvolutionHom .I .I
  | toA : InvolutionHom .I .A
  | toB : InvolutionHom .I .B
  | idA : InvolutionHom .A .A
  | ab (b : Bool) : InvolutionHom .A .B
  | bb (b : Bool) : InvolutionHom .B .B
  deriving DecidableEq

/-- Composition of morphisms in `InvolutionObj`. -/
@[expose] def involutionComp : ∀ {X Y Z : InvolutionObj},
    InvolutionHom X Y → InvolutionHom Y Z → InvolutionHom X Z
  | .I, .I, _, .idI, g => g
  | .I, .A, .A, .toA, .idA => .toA
  | .I, .A, .B, .toA, .ab _ => .toB
  | .I, .B, .B, .toB, .bb _ => .toB
  | .A, .A, _, .idA, g => g
  | .A, .B, .B, .ab b₁, .bb b₂ => .ab (xor b₁ b₂)
  | .B, .B, .B, .bb b₁, .bb b₂ => .bb (xor b₁ b₂)

/-- Small category structure on `InvolutionObj`. -/
instance instSmallCategoryInvolutionObj : SmallCategory InvolutionObj where
  Hom := InvolutionHom
  id
    | .I => .idI
    | .A => .idA
    | .B => .bb false
  comp := involutionComp
  id_comp := by
    rintro X Y f
    cases f with
    | bb b => change InvolutionHom.bb (xor false b) = .bb b; simp
    | _ => rfl
  comp_id := by
    rintro X Y f
    cases f with
    | ab b => change InvolutionHom.ab (xor b false) = .ab b; simp
    | bb b => change InvolutionHom.bb (xor b false) = .bb b; simp
    | _ => rfl
  assoc := by
    rintro W X Y Z f g h
    cases f <;> cases g <;> cases h <;> first | rfl | (simp [involutionComp])

/-- Endofunctor on `InvolutionObj` mapping `I ↦ A`, `A ↦ A`, `B ↦ B`, collapsing all morphisms
into `B` onto the `false` branch (`F(σ) = idB`, `F(ab b) = ab false`). -/
@[expose] def involutionFunctor : InvolutionObj ⥤ InvolutionObj where
  obj
    | .I => .A
    | .A => .A
    | .B => .B
  map
    | .idI => .idA
    | .toA => .idA
    | .toB => .ab false
    | .idA => .idA
    | .ab _ => .ab false
    | .bb _ => .bb false
  map_id := by rintro X; cases X <;> rfl
  map_comp := by rintro X Y Z f g; cases f <;> cases g <;> rfl

private def involution_isInitial_I : IsInitial InvolutionObj.I :=
  IsInitial.ofUniqueHom
    (fun Y =>
      match Y with
      | .I => .idI
      | .A => .toA
      | .B => .toB)
    (fun Y f => by cases f <;> rfl)

private lemma involutionHom_I_eq {X Y : InvolutionObj} (hX : X = .I) (hY : Y = .I) (f : X ⟶ Y) :
    f = eqToHom (hX.trans hY.symm) := by
  subst hX; subst hY; cases f; rfl

private lemma involutionHom_A_eq {X Y : InvolutionObj} (hX : X = .A) (hY : Y = .A) (f : X ⟶ Y) :
    f = eqToHom (hX.trans hY.symm) := by
  subst hX; subst hY; cases f; rfl

private lemma involutionFunctor_map_B {X Y : InvolutionObj} (hX : X = .B) (hY : Y = .B)
    (f : X ⟶ Y) :
    involutionFunctor.map f = eqToHom (congrArg involutionFunctor.obj (hX.trans hY.symm)) := by
  subst hX; subst hY; cases f; rfl

private theorem involution_no_A_to_I (f : InvolutionObj.A ⟶ InvolutionObj.I) : False := by
  cases f

private theorem involution_no_B_to_I (f : InvolutionObj.B ⟶ InvolutionObj.I) : False := by
  cases f

private theorem involution_no_B_to_A (f : InvolutionObj.B ⟶ InvolutionObj.A) : False := by
  cases f

private lemma involution_bb_self (b : Bool) :
    (InvolutionHom.bb b : InvolutionObj.B ⟶ InvolutionObj.B) ≫ InvolutionHom.bb b =
      𝟙 InvolutionObj.B := by
  change InvolutionHom.bb (xor b b) = .bb false
  simp

private lemma involution_isIso_bb (f : InvolutionObj.B ⟶ InvolutionObj.B) : IsIso f := by
  cases f with
  | bb b => exact ⟨⟨.bb b, involution_bb_self b, involution_bb_self b⟩⟩

private theorem involution_hasColimitsOfShape_linearOrder {J : Type*} [LinearOrder J] :
    HasColimitsOfShape J InvolutionObj := by
  classical
  refine ⟨fun D => ?_⟩
  by_cases hB : ∃ j : J, D.obj j = .B
  · obtain ⟨jB, hjB⟩ := hB
    have hgeB : ∀ {k : J}, jB ≤ k → D.obj k = .B := fun {k} hle => by
      cases hDk : D.obj k with
      | B => rfl
      | I =>
        exact (involution_no_B_to_I (eqToHom hjB.symm ≫ D.map (homOfLE hle) ≫ eqToHom hDk)).elim
      | A =>
        exact (involution_no_B_to_A (eqToHom hjB.symm ≫ D.map (homOfLE hle) ≫ eqToHom hDk)).elim
    let legB (j : J) : D.obj j ⟶ InvolutionObj.B :=
      if hj : j ≤ jB then D.map (homOfLE hj) ≫ eqToHom hjB
      else
        have hjbj : jB ≤ j := le_of_not_ge hj
        let g : InvolutionObj.B ⟶ InvolutionObj.B :=
          eqToHom hjB.symm ≫ D.map (homOfLE hjbj) ≫ eqToHom (hgeB hjbj)
        eqToHom (hgeB hjbj) ≫ @inv _ _ _ _ g (involution_isIso_bb g)
    have hlegB_nat : ∀ {i₁ i₂ : J} (u : i₁ ⟶ i₂), D.map u ≫ legB i₂ = legB i₁ := by
      intro i₁ i₂ u
      have h₁₂ : i₁ ≤ i₂ := leOfHom u
      dsimp only [legB]
      split_ifs with h₂ h₁ h₁
      · rw [← Category.assoc, ← Functor.map_comp]; rfl
      · exact (h₁ (h₁₂.trans h₂)).elim
      · have hj₂ : jB ≤ i₂ := le_of_not_ge h₂
        let g₂ : InvolutionObj.B ⟶ InvolutionObj.B :=
          eqToHom hjB.symm ≫ D.map (homOfLE hj₂) ≫ eqToHom (hgeB hj₂)
        have : IsIso g₂ := involution_isIso_bb g₂
        have hfac : D.map u = D.map (homOfLE h₁) ≫ D.map (homOfLE hj₂) := by
          rw [← Functor.map_comp]; rfl
        rw [hfac, Category.assoc, ← Category.assoc (D.map (homOfLE hj₂))]
        have hcancel : (D.map (homOfLE hj₂) ≫ eqToHom (hgeB hj₂)) ≫ inv g₂ = eqToHom hjB := by
          have hg₂ : eqToHom hjB ≫ g₂ = D.map (homOfLE hj₂) ≫ eqToHom (hgeB hj₂) := by
            dsimp only [g₂]; simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          rw [← hg₂, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
        rw [hcancel]
      · have hj₁ : jB ≤ i₁ := le_of_not_ge h₁
        have hj₂ : jB ≤ i₂ := le_of_not_ge h₂
        let g₁ : InvolutionObj.B ⟶ InvolutionObj.B :=
          eqToHom hjB.symm ≫ D.map (homOfLE hj₁) ≫ eqToHom (hgeB hj₁)
        let g₂ : InvolutionObj.B ⟶ InvolutionObj.B :=
          eqToHom hjB.symm ≫ D.map (homOfLE hj₂) ≫ eqToHom (hgeB hj₂)
        have : IsIso g₁ := involution_isIso_bb g₁
        have : IsIso g₂ := involution_isIso_bb g₂
        have hcomp : g₁ ≫ (eqToHom (hgeB hj₁).symm ≫ D.map u ≫ eqToHom (hgeB hj₂)) = g₂ := by
          dsimp only [g₁, g₂]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          rw [← Category.assoc (D.map (homOfLE hj₁)), ← Functor.map_comp]
          rfl
        have hEq : eqToHom (hgeB hj₁).symm ≫ D.map u ≫ eqToHom (hgeB hj₂) ≫ inv g₂ = inv g₁ := by
          have h1 : (eqToHom (hgeB hj₁).symm ≫ D.map u ≫ eqToHom (hgeB hj₂)) ≫ inv g₂ = inv g₁ := by
            calc (eqToHom (hgeB hj₁).symm ≫ D.map u ≫ eqToHom (hgeB hj₂)) ≫ inv g₂
                = inv g₁ ≫ (g₁ ≫ (eqToHom (hgeB hj₁).symm ≫ D.map u ≫ eqToHom (hgeB hj₂))) ≫
                    inv g₂ := by
                  simp only [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
              _ = inv g₁ ≫ g₂ ≫ inv g₂ := by rw [hcomp]
              _ = inv g₁ := by rw [IsIso.hom_inv_id, Category.comp_id]
          simpa [Category.assoc] using h1
        have := congrArg (fun m => eqToHom (hgeB hj₁) ≫ m) hEq
        simpa [Category.assoc] using this
    refine ⟨⟨⟨
      { pt := .B
        ι :=
          { app := legB
            naturality _ _ u := by
              simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
              exact hlegB_nat u } },
      { desc s := eqToHom hjB.symm ≫ s.ι.app jB
        fac s j := by
          dsimp only [legB]
          split_ifs with hj
          · rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
            exact s.w (homOfLE hj)
          · have hjbj : jB ≤ j := le_of_not_ge hj
            let g : InvolutionObj.B ⟶ InvolutionObj.B :=
              eqToHom hjB.symm ≫ D.map (homOfLE hjbj) ≫ eqToHom (hgeB hjbj)
            have : IsIso g := involution_isIso_bb g
            have hw := s.w (homOfLE hjbj)
            rw [Category.assoc]
            calc eqToHom (hgeB hjbj) ≫ inv g ≫ eqToHom hjB.symm ≫ s.ι.app jB
                = eqToHom (hgeB hjbj) ≫ inv g ≫ eqToHom hjB.symm ≫
                    D.map (homOfLE hjbj) ≫ s.ι.app j := by rw [← hw]
              _ = eqToHom (hgeB hjbj) ≫ inv g ≫ g ≫ eqToHom (hgeB hjbj).symm ≫ s.ι.app j := by
                  dsimp only [g]
                  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
              _ = s.ι.app j := by
                  rw [← Category.assoc (inv g), IsIso.inv_hom_id, Category.id_comp,
                    ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
        uniq s m hm := by
          have h := hm jB
          dsimp only [legB] at h
          simp only [le_refl, ↓reduceDIte] at h
          change (D.map (𝟙 jB) ≫ eqToHom hjB) ≫ m = s.ι.app jB at h
          rw [D.map_id, Category.id_comp] at h
          have := congrArg (fun g => eqToHom hjB.symm ≫ g) h
          simpa [Category.assoc] using this }⟩⟩⟩
  · push Not at hB
    by_cases hA : ∃ j : J, D.obj j = .A
    · obtain ⟨jA, hjA⟩ := hA
      have hgeA : ∀ {k : J}, jA ≤ k → D.obj k = .A := fun {k} hle => by
        cases hDk : D.obj k with
        | A => rfl
        | B => exact (hB k hDk).elim
        | I =>
          exact (involution_no_A_to_I (eqToHom hjA.symm ≫ D.map (homOfLE hle) ≫ eqToHom hDk)).elim
      let legA (j : J) : D.obj j ⟶ InvolutionObj.A :=
        if hj : j ≤ jA then D.map (homOfLE hj) ≫ eqToHom hjA
        else eqToHom (hgeA (le_of_not_ge hj))
      have hlegA_nat : ∀ {i₁ i₂ : J} (u : i₁ ⟶ i₂), D.map u ≫ legA i₂ = legA i₁ := by
        intro i₁ i₂ u
        have huniq : ∀ (X : InvolutionObj) (f g : X ⟶ InvolutionObj.A), f = g := by
          intro X f g; cases f <;> cases g <;> rfl
        exact huniq _ _ _
      refine ⟨⟨⟨
        { pt := .A
          ι :=
            { app := legA
              naturality _ _ u := by
                simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
                exact hlegA_nat u } },
        { desc s := eqToHom hjA.symm ≫ s.ι.app jA
          fac s j := by
            dsimp only [legA]
            split_ifs with hj
            · rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
              exact s.w (homOfLE hj)
            · have hja : jA ≤ j := le_of_not_ge hj
              have hw := s.w (homOfLE hja)
              have hEqj := hgeA hja
              have hmap : D.map (homOfLE hja) = eqToHom (hjA.trans hEqj.symm) :=
                involutionHom_A_eq hjA hEqj (D.map (homOfLE hja))
              rw [← hw, hmap]
              simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          uniq s m hm := by
            have h := hm jA
            dsimp only [legA] at h
            simp only [le_refl, ↓reduceDIte] at h
            change (D.map (𝟙 jA) ≫ eqToHom hjA) ≫ m = s.ι.app jA at h
            rw [D.map_id, Category.id_comp] at h
            have := congrArg (fun g => eqToHom hjA.symm ≫ g) h
            simpa [Category.assoc] using this }⟩⟩⟩
    · push Not at hA
      have hAllI : ∀ j : J, D.obj j = .I := fun j => by
        cases hDj : D.obj j with
        | I => rfl
        | A => exact (hA j hDj).elim
        | B => exact (hB j hDj).elim
      refine ⟨⟨⟨
        { pt := .I
          ι :=
            { app j := eqToHom (hAllI j)
              naturality j₁ j₂ u := by
                simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
                rw [involutionHom_I_eq (hAllI j₁) (hAllI j₂) (D.map u), eqToHom_trans] } },
        { desc s :=
            if hne : Nonempty J then
              let j₀ := Classical.arbitrary J
              eqToHom (hAllI j₀).symm ≫ s.ι.app j₀
            else involution_isInitial_I.to s.pt
          fac s j := by
            have hne : Nonempty J := ⟨j⟩
            simp only [hne, ↓reduceDIte]
            let j₀ := Classical.arbitrary J
            rcases le_total j j₀ with h | h
            · have hw := s.w (homOfLE h)
              rw [involutionHom_I_eq (hAllI j) (hAllI j₀) (D.map (homOfLE h))] at hw
              simpa [Category.assoc] using hw
            · have hw := s.w (homOfLE h)
              rw [involutionHom_I_eq (hAllI j₀) (hAllI j) (D.map (homOfLE h))] at hw
              have h1 := congrArg (fun g => eqToHom ((hAllI j).trans (hAllI j₀).symm) ≫ g) hw
              simpa [Category.assoc] using h1.symm
          uniq s m hm := by apply involution_isInitial_I.hom_ext }⟩⟩⟩

private theorem involutionFunctor_preservesColimitsOfShape_nonempty {J : Type*} [LinearOrder J]
    [Nonempty J] : PreservesColimitsOfShape J involutionFunctor := by
  classical
  refine ⟨fun {D} => ⟨fun {c} hc => ?_⟩⟩
  let j₀ := Classical.arbitrary J
  by_cases hB : ∃ j : J, D.obj j = .B
  · obtain ⟨jB, hjB⟩ := hB
    have hcEqB : c.pt = .B := by
      cases hpt : c.pt with
      | B => rfl
      | I => exact (involution_no_B_to_I (eqToHom hjB.symm ≫ c.ι.app jB ≫ eqToHom hpt)).elim
      | A => exact (involution_no_B_to_A (eqToHom hjB.symm ≫ c.ι.app jB ≫ eqToHom hpt)).elim
    have hF_B : involutionFunctor.obj c.pt = .B := by rw [hcEqB]; rfl
    have hFjB : involutionFunctor.obj (D.obj jB) = .B := by rw [hjB]; rfl
    refine ⟨
      { desc s := eqToHom (hF_B.trans hFjB.symm) ≫ s.ι.app jB
        fac s j := by
          dsimp only [Functor.mapCocone_ι_app]
          rcases le_total j jB with h | h
          · have hw := s.w (homOfLE h)
            have hci : c.ι.app j = D.map (homOfLE h) ≫ c.ι.app jB := (c.w (homOfLE h)).symm
            rw [hci, Functor.map_comp, Category.assoc]
            have hBself : involutionFunctor.map (c.ι.app jB) ≫ eqToHom (hF_B.trans hFjB.symm) =
                𝟙 (involutionFunctor.obj (D.obj jB)) := by
              rw [involutionFunctor_map_B hjB hcEqB (c.ι.app jB), eqToHom_trans, eqToHom_refl]
            rw [← Category.assoc (involutionFunctor.map (c.ι.app jB)), hBself, Category.id_comp]
            exact hw
          · have hw := s.w (homOfLE h)
            have hDj : D.obj j = .B := by
              cases hDj : D.obj j with
              | B => rfl
              | I =>
                exact (involution_no_B_to_I
                  (eqToHom hjB.symm ≫ D.map (homOfLE h) ≫ eqToHom hDj)).elim
              | A =>
                exact (involution_no_B_to_A
                  (eqToHom hjB.symm ≫ D.map (homOfLE h) ≫ eqToHom hDj)).elim
            have hmapB := involutionFunctor_map_B hjB hDj (D.map (homOfLE h))
            have hmapC := involutionFunctor_map_B hDj hcEqB (c.ι.app j)
            rw [hmapC, ← Category.assoc, eqToHom_trans]
            rw [Functor.comp_map, hmapB] at hw
            have := congrArg
              (fun g => eqToHom (congrArg involutionFunctor.obj (hDj.trans hjB.symm)) ≫ g) hw
            simpa [Category.assoc] using this.symm
        uniq s m hm := by
          have h := hm jB
          dsimp only [Functor.mapCocone_ι_app] at h
          rw [involutionFunctor_map_B hjB hcEqB (c.ι.app jB)] at h
          have := congrArg (fun g => eqToHom (hF_B.trans hFjB.symm) ≫ g) h
          simpa [Category.assoc] using this }⟩
  · push Not at hB
    let hToA : ∀ (X : InvolutionObj), X ≠ .B → (X ⟶ InvolutionObj.A) := fun X hX =>
      match X with
      | .I => InvolutionHom.toA
      | .A => InvolutionHom.idA
      | .B => (hX rfl).elim
    have hc_neB : c.pt ≠ .B := by
      let cA : Cocone D :=
        { pt := .A
          ι :=
            { app j := hToA (D.obj j) (hB j)
              naturality j₁ j₂ u := by
                simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
                have : ∀ (X : InvolutionObj) (f g : X ⟶ InvolutionObj.A), f = g := by
                  intro X f g; cases f <;> cases g <;> rfl
                exact this _ _ _ } }
      intro hcB
      exact involution_no_B_to_A (eqToHom hcB.symm ≫ hc.desc cA)
    have hFcA : involutionFunctor.obj c.pt = .A := by
      cases hpt : c.pt with
      | I => rfl
      | A => rfl
      | B => exact (hc_neB hpt).elim
    have hFjA : ∀ j : J, involutionFunctor.obj (D.obj j) = .A := fun j => by
      cases hDj : D.obj j with
      | I => rfl
      | A => rfl
      | B => exact (hB j hDj).elim
    have hFmap_id : ∀ {X Y : InvolutionObj} (hX : X ≠ .B) (hY : Y ≠ .B) (f : X ⟶ Y),
        involutionFunctor.map f =
          eqToHom (by
            cases X <;> cases Y <;>
              first | rfl | exact (hX rfl).elim | exact (hY rfl).elim) := by
      intro X Y hX hY f
      cases f <;> first | rfl | exact (hY rfl).elim
    refine ⟨
      { desc s := eqToHom (hFcA.trans (hFjA j₀).symm) ≫ s.ι.app j₀
        fac s j := by
          dsimp only [Functor.mapCocone_ι_app]
          have hci : involutionFunctor.map (c.ι.app j) =
              eqToHom ((hFjA j).trans hFcA.symm) := hFmap_id (hB j) hc_neB (c.ι.app j)
          rw [hci, ← Category.assoc, eqToHom_trans]
          rcases le_total j j₀ with h | h
          · have hw := s.w (homOfLE h)
            rw [Functor.comp_map, hFmap_id (hB j) (hB j₀)] at hw
            simpa [Category.assoc] using hw
          · have hw := s.w (homOfLE h)
            rw [Functor.comp_map, hFmap_id (hB j₀) (hB j)] at hw
            have := congrArg (fun g => eqToHom ((hFjA j).trans (hFjA j₀).symm) ≫ g) hw
            simpa [Category.assoc] using this.symm
        uniq s m hm := by
          have h := hm j₀
          dsimp only [Functor.mapCocone_ι_app] at h
          rw [hFmap_id (hB j₀) hc_neB (c.ι.app j₀)] at h
          have := congrArg (fun g => eqToHom (hFcA.trans (hFjA j₀).symm) ≫ g) h
          simpa [Category.assoc] using this }⟩

/-- **Counterexample 4.1(c)**: On the 3-object small category `InvolutionObj` with initial object
`I`, all ordinal-indexed chain colimits, and `ω`-continuous endofunctor `involutionFunctor`:
- `(A, idA)` is an initial `involutionFunctor`-algebra (so `X_Θ ≅ A`),
- `B` is another fixed object (`involutionFunctor.obj B = B`, so `B ≅ F(B)`),
- There is a unique `F`-algebra homomorphism `(A, idA) ⟶ (B, idB)`,
- Yet `Hom(A, B)` contains **two distinct morphisms** `ab false ≠ ab true` in `InvolutionObj`,
  refuting the literal plain-morphism uniqueness claim of Theorem 4.1(2) (`main.tex:175`). -/
theorem counterexample_plain_morphism_not_unique :
    ∃ (_ : HasInitial InvolutionObj)
      (_ : HasOrdinalColimitsUpTo.{0} InvolutionObj (Ordinal.omega0 : Ordinal.{0}))
      (_ : PreservesColimitsOfShape (Set.Iio (Ordinal.omega0 : Ordinal.{0})) involutionFunctor),
      Nonempty (IsInitial (⟨InvolutionObj.A, InvolutionHom.idA⟩ : Algebra involutionFunctor)) ∧
      Nonempty (InvolutionObj.B ≅ involutionFunctor.obj InvolutionObj.B) ∧
      (∃ f g : InvolutionObj.A ⟶ InvolutionObj.B, f ≠ g) := by
  have hInit : HasInitial InvolutionObj := involution_isInitial_I.hasInitial
  have hOrd : HasOrdinalColimitsUpTo.{0} InvolutionObj (Ordinal.omega0 : Ordinal.{0}) :=
    { hasColimitsOfShape_Iio := fun _ _ _ => involution_hasColimitsOfShape_linearOrder }
  have : Nonempty (Set.Iio (Ordinal.omega0 : Ordinal.{0})) := ⟨⟨0, Ordinal.omega0_pos⟩⟩
  have hPres : PreservesColimitsOfShape (Set.Iio (Ordinal.omega0 : Ordinal.{0}))
      involutionFunctor := involutionFunctor_preservesColimitsOfShape_nonempty
  have hAInit : IsInitial (⟨InvolutionObj.A, InvolutionHom.idA⟩ : Algebra involutionFunctor) :=
    IsInitial.ofUniqueHom
      (fun Y =>
        match Y with
        | ⟨.I, s⟩ => (involution_no_A_to_I s).elim
        | ⟨.A, s⟩ => { f := .idA, h := by cases s; rfl }
        | ⟨.B, .bb b⟩ =>
          { f := .ab b
            h := by change InvolutionHom.ab (xor false b) = .ab b; simp })
      (fun Y g => by
        rcases Y with ⟨a, s⟩
        cases a with
        | I => exact (involution_no_A_to_I s).elim
        | A => apply Algebra.Hom.ext; cases g.f; rfl
        | B =>
          cases s with
          | bb b =>
            apply Algebra.Hom.ext
            have gh := g.h
            cases hgf : g.f with
            | ab b' =>
              rw [hgf] at gh
              change InvolutionHom.ab (xor false b) = .ab b' at gh
              have hb : b' = b := by simpa using gh.symm
              rw [hb])
  exact ⟨hInit, hOrd, hPres, ⟨hAInit⟩, ⟨Iso.refl InvolutionObj.B⟩,
    ⟨InvolutionHom.ab false, InvolutionHom.ab true, fun h => by cases h⟩⟩

end Involution

end Papers.arxiv_2507_16620
