module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquim Reizi Higuchi,
   "Existence Theorem for Cumulative Universe Towers and Its Applications",
   arXiv:2506.21653 (GF1__1_.tex), https://arxiv.org/abs/2506.21653v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.SetTheory.CumulativeHierarchy.GrothendieckUniverse
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.Data.W.Basic

/-!
# Shared Definitions for Cumulative Universe Towers (`arXiv:2506.21653`)

Core ZFC type formers, inductive-recursive code syntax and decoding, ZFC set and universe
categories, cumulative universe towers, and propositional resizing predicates.
-/

public section

universe u

namespace Papers.arxiv_2506_21653

open ZFSet CategoryTheory

/-! ### 1. ZFC Type Formers and Internal Function Graphs -/

/-- The empty ZFC set `∅` representing the empty/initial type. -/
@[expose] def zfEmpty : ZFSet.{u} := ∅
/-- The singleton ZFC set `{∅}` representing the unit/terminal type. -/
@[expose] def zfStar : ZFSet.{u} := {∅}
/-- The ZFC natural-number set `ZFSet.omega`. -/
@[expose] def zfNat : ZFSet.{u} := ZFSet.omega
/-- The ZFC graph `{(a, f a) | a ∈ A}` of a Lean function `f : A → ZFSet.{u}`. -/
@[expose] noncomputable def zfGraph {A : ZFSet.{u}} (f : A → ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range fun a : A ↦ ZFSet.pair a.1 (f a)
/-- The ZFC graph `{((a, b), R (a, b)) | a ∈ A, b ∈ B}` of a function on `A × B`. -/
@[expose] noncomputable def zfGraphPair {A B : ZFSet.{u}} (R : A × B → ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range fun p : A × B ↦ ZFSet.pair (ZFSet.pair p.1.1 p.2.1) (R p)
/-- Internal ZFC function application: returns a witness `w` with `(x, w) ∈ g`, or `∅`. -/
@[expose] noncomputable def zfApply (g x : ZFSet.{u}) : ZFSet.{u} :=
  @dite _ (∃ w, ZFSet.pair x w ∈ g) (Classical.dec _) (fun h ↦ h.choose) (fun _ ↦ ∅)
/-- Dependent product set `Π_{a ∈ A} B a` in ZFC. -/
@[expose] noncomputable def zfPi (A : ZFSet.{u}) (B : A → ZFSet.{u}) : ZFSet.{u} :=
  (ZFSet.funs A (⋃ a : A, B a)).sep fun f ↦ ∀ a : A, ∀ w, ZFSet.pair a.1 w ∈ f → w ∈ B a
/-- Dependent sum set `Σ_{a ∈ A} B a` in ZFC. -/
@[expose] noncomputable def zfSigma (A : ZFSet.{u}) (B : A → ZFSet.{u}) : ZFSet.{u} :=
  ⋃ a : A, ZFSet.prod {a.1} (B a)
/-- Internal ZFC identity type `Id_u(s, t)` encoded as `{∅ | s ∈ u ∧ t ∈ u ∧ s = t}`. -/
@[expose] def zfId (u s t : ZFSet.{u}) : ZFSet.{u} :=
  ({∅} : ZFSet.{u}).sep fun _ ↦ s ∈ u ∧ t ∈ u ∧ s = t
/-- A ZFC set `P` is an *h-proposition* (`(-1)`-truncated) if it has at most one element. -/
@[expose] def IsHProp (P : ZFSet.{u}) : Prop := ∀ x ∈ P, ∀ y ∈ P, x = y
/-- One-step polynomial functor `X ↦ Σ_{a ∈ A} (B a → X)` on ZFC sets for `W`-types. -/
@[expose] noncomputable def zfWStep (A : ZFSet.{u}) (B : A → ZFSet.{u}) (X : ZFSet.{u}) :
    ZFSet.{u} :=
  ⋃ a : A, ZFSet.prod {a.1} (ZFSet.funs (B a) X)
/-- Transfinite stage `W_α(A, B)` constructed by cumulative iteration of `zfWStep`. -/
noncomputable def zfWStage (A : ZFSet.{u}) (B : A → ZFSet.{u}) (α : Ordinal.{u}) : ZFSet.{u} :=
  ⋃ β : Set.Iio α, zfWStep A B (zfWStage A B β.1)
termination_by α
decreasing_by exact β.2
/-- Unfolding equation for `zfWStage`. -/
theorem zfWStage_def (A : ZFSet.{u}) (B : A → ZFSet.{u}) (α : Ordinal.{u}) :
    zfWStage A B α = ⋃ β : Set.Iio α, zfWStep A B (zfWStage A B β.1) := by rw [zfWStage]
/-- Closure ordinal `((⨆ a : A, (B a).card) ⊔ ℵ₀)⁺.ord` at which `zfWStage` stabilizes. -/
@[expose] noncomputable def zfWClosureOrd (A : ZFSet.{u}) (B : A → ZFSet.{u}) : Ordinal.{u} :=
  (Order.succ ((⨆ a : A, (B a).card) ⊔ Cardinal.aleph0)).ord
/-- The ZFC `W`-type `W_{a ∈ A} B a`, realized at `zfWClosureOrd A B`. -/
@[expose] noncomputable def zfW (A : ZFSet.{u}) (B : A → ZFSet.{u}) : ZFSet.{u} :=
  zfWStage A B (zfWClosureOrd A B)
/-- ZFC quotient `A / ~_r` realized as the set of equivalence classes under `Relation.EqvGen r`. -/
@[expose] noncomputable def zfQuot (A : ZFSet.{u}) (r : A → A → Prop) : ZFSet.{u} :=
  ZFSet.range fun a : A ↦ A.sep fun b ↦ ∃ hb : b ∈ A, Relation.EqvGen r a ⟨b, hb⟩

/-! ### 2. Inductive-Recursive Code Syntax, Decoding, and Universe Class -/

/-- Syntactic ZFC code for the unit/star type, tagged with `0`. -/
@[expose] noncomputable def irStarCode : ZFSet.{u} := ZFSet.pair ((0 : Ordinal.{u}).toZFSet) ∅
/-- Syntactic ZFC code for the natural numbers type, tagged with `1`. -/
@[expose] noncomputable def irNatCode : ZFSet.{u} := ZFSet.pair ((1 : Ordinal.{u}).toZFSet) ∅
/-- Syntactic ZFC code for the empty/initial type, tagged with `2`. -/
@[expose] noncomputable def irZeroCode : ZFSet.{u} := ZFSet.pair ((2 : Ordinal.{u}).toZFSet) ∅
/-- Syntactic ZFC code for a dependent product `Π`, tagged with `3`. -/
@[expose] noncomputable def irPiCode (u g : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pair ((3 : Ordinal.{u}).toZFSet) (ZFSet.pair u g)
/-- Syntactic ZFC code for a dependent sum `Σ`, tagged with `4`. -/
@[expose] noncomputable def irSigmaCode (u g : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pair ((4 : Ordinal.{u}).toZFSet) (ZFSet.pair u g)
/-- Syntactic ZFC code for an identity type `Id`, tagged with `5`. -/
@[expose] noncomputable def irIdCode (u s t : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pair ((5 : Ordinal.{u}).toZFSet) (ZFSet.pair u (ZFSet.pair s t))
/-- Syntactic ZFC code for a quotient type `Quot`, tagged with `6`. -/
@[expose] noncomputable def irQuotCode (u rc : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pair ((6 : Ordinal.{u}).toZFSet) (ZFSet.pair u rc)
private lemma rank_snd_lt_pair (a b : ZFSet.{u}) : b.rank < (ZFSet.pair a b).rank :=
  (rank_lt_of_mem (mem_pair.2 (Or.inr rfl))).trans (rank_lt_of_mem (mem_pair.2 (Or.inr rfl)))
/-- First subcode rank bound in a tagged nested pair. -/
theorem rank_fst_lt_taggedPair {t u g c : ZFSet.{u}}
    (h : c = ZFSet.pair t (ZFSet.pair u g)) : u.rank < c.rank := by
  subst h
  exact ((rank_lt_of_mem (mem_singleton.2 rfl)).trans
    (rank_lt_of_mem (mem_pair.2 (Or.inl rfl)))).trans (rank_snd_lt_pair t (ZFSet.pair u g))
/-- Application subcode rank bound in a tagged nested pair. -/
theorem rank_zfApply_lt_taggedPair {t u g c : ZFSet.{u}} (x : ZFSet.{u})
    (h : c = ZFSet.pair t (ZFSet.pair u g)) : (zfApply g x).rank < c.rank := by
  subst h
  have hg : g.rank < (ZFSet.pair t (ZFSet.pair u g)).rank :=
    (rank_snd_lt_pair u g).trans (rank_snd_lt_pair t (ZFSet.pair u g))
  rw [zfApply]; split_ifs with hx
  · exact ((rank_snd_lt_pair x _).trans (rank_lt_of_mem hx.choose_spec)).trans hg
  · rw [rank_empty]; exact zero_le.trans_lt hg
/-- One-step recursion functional for well-founded IR decoding `irEl`. -/
@[expose] noncomputable def irElStep (c : ZFSet.{u})
    (f : ∀ y : ZFSet.{u}, y.rank < c.rank → ZFSet.{u}) : ZFSet.{u} :=
  @ite _ (c = irStarCode) (Classical.dec _) zfStar <|
  @ite _ (c = irNatCode) (Classical.dec _) zfNat <|
  @ite _ (c = irZeroCode) (Classical.dec _) zfEmpty <|
  @dite _ (∃ u g, c = irPiCode u g) (Classical.dec _) (fun h ↦
    zfPi (f h.choose (rank_fst_lt_taggedPair h.choose_spec.choose_spec)) fun x ↦
      f (zfApply h.choose_spec.choose x.1)
        (rank_zfApply_lt_taggedPair x.1 h.choose_spec.choose_spec)) fun _ ↦
  @dite _ (∃ u g, c = irSigmaCode u g) (Classical.dec _) (fun h ↦
    zfSigma (f h.choose (rank_fst_lt_taggedPair h.choose_spec.choose_spec)) fun x ↦
      f (zfApply h.choose_spec.choose x.1)
        (rank_zfApply_lt_taggedPair x.1 h.choose_spec.choose_spec)) fun _ ↦
  @dite _ (∃ u s t, c = irIdCode u s t) (Classical.dec _) (fun h ↦
    zfId (f h.choose (rank_fst_lt_taggedPair h.choose_spec.choose_spec.choose_spec))
      h.choose_spec.choose h.choose_spec.choose_spec.choose) fun _ ↦
  @dite _ (∃ u rc, c = irQuotCode u rc) (Classical.dec _) (fun h ↦
    zfQuot (f h.choose (rank_fst_lt_taggedPair h.choose_spec.choose_spec)) fun x y ↦
      (f (zfApply h.choose_spec.choose (ZFSet.pair x.1 y.1))
        (rank_zfApply_lt_taggedPair _ h.choose_spec.choose_spec)).Nonempty) fun _ ↦ ∅
/-- Unfolding equation for `irElStep`. -/
theorem irElStep_def (c : ZFSet.{u}) (f : ∀ y : ZFSet.{u}, y.rank < c.rank → ZFSet.{u}) :
    irElStep c f = (
      @ite _ (c = irStarCode) (Classical.dec _) zfStar <|
      @ite _ (c = irNatCode) (Classical.dec _) zfNat <|
      @ite _ (c = irZeroCode) (Classical.dec _) zfEmpty <|
      @dite _ (∃ u g, c = irPiCode u g) (Classical.dec _) (fun h ↦
        zfPi (f h.choose (rank_fst_lt_taggedPair h.choose_spec.choose_spec)) fun x ↦
          f (zfApply h.choose_spec.choose x.1)
            (rank_zfApply_lt_taggedPair x.1 h.choose_spec.choose_spec)) fun _ ↦
      @dite _ (∃ u g, c = irSigmaCode u g) (Classical.dec _) (fun h ↦
        zfSigma (f h.choose (rank_fst_lt_taggedPair h.choose_spec.choose_spec)) fun x ↦
          f (zfApply h.choose_spec.choose x.1)
            (rank_zfApply_lt_taggedPair x.1 h.choose_spec.choose_spec)) fun _ ↦
      @dite _ (∃ u s t, c = irIdCode u s t) (Classical.dec _) (fun h ↦
        zfId (f h.choose (rank_fst_lt_taggedPair h.choose_spec.choose_spec.choose_spec))
          h.choose_spec.choose h.choose_spec.choose_spec.choose) fun _ ↦
      @dite _ (∃ u rc, c = irQuotCode u rc) (Classical.dec _) (fun h ↦
        zfQuot (f h.choose (rank_fst_lt_taggedPair h.choose_spec.choose_spec)) fun x y ↦
          (f (zfApply h.choose_spec.choose (ZFSet.pair x.1 y.1))
            (rank_zfApply_lt_taggedPair _ h.choose_spec.choose_spec)).Nonempty) fun _ ↦ ∅) := rfl
/-- Well-founded inductive-recursive decoding `irEl : ZFSet.{u} → ZFSet.{u}` by `ZFSet.rank`. -/
@[expose] noncomputable def irEl : ZFSet.{u} → ZFSet.{u} :=
  WellFounded.fix (InvImage.wf ZFSet.rank wellFounded_lt) irElStep
/-- Inductive-recursive predicate specifying valid ZFC syntactic codes. -/
inductive IsIRCode (hasId hasZeroQuot : Bool) : ZFSet.{u} → Prop where
  | star : IsIRCode hasId hasZeroQuot irStarCode
  | nat : IsIRCode hasId hasZeroQuot irNatCode
  | zero (h : hasZeroQuot = true) : IsIRCode hasId hasZeroQuot irZeroCode
  | pi {u} (hu : IsIRCode hasId hasZeroQuot u) (B : irEl u → ZFSet.{u})
      (hB : ∀ a, IsIRCode hasId hasZeroQuot (B a)) :
      IsIRCode hasId hasZeroQuot (irPiCode u (zfGraph B))
  | sigma {u} (hu : IsIRCode hasId hasZeroQuot u) (B : irEl u → ZFSet.{u})
      (hB : ∀ a, IsIRCode hasId hasZeroQuot (B a)) :
      IsIRCode hasId hasZeroQuot (irSigmaCode u (zfGraph B))
  | id (h : hasId = true) {u} (hu : IsIRCode hasId hasZeroQuot u) {s t}
      (hs : s ∈ irEl u) (ht : t ∈ irEl u) : IsIRCode hasId hasZeroQuot (irIdCode u s t)
  | quot (h : hasZeroQuot = true) {u} (hu : IsIRCode hasId hasZeroQuot u)
      (R : irEl u × irEl u → ZFSet.{u}) (hR : ∀ p, IsIRCode hasId hasZeroQuot (R p)) :
      IsIRCode hasId hasZeroQuot (irQuotCode u (zfGraphPair R))
/-- Bundled subtype of well-formed IR codes satisfying `IsIRCode hasId hasZeroQuot`. -/
abbrev IRCode (hasId hasZeroQuot : Bool) : Type (u + 1) :=
  { c : ZFSet.{u} // IsIRCode.{u} hasId hasZeroQuot c }
/-- Semantic decoding `IRCode.el c` of a well-formed IR code `c` into `ZFSet.{u}`. -/
@[expose] noncomputable def IRCode.el {hasId hasZeroQuot : Bool}
    (c : IRCode.{u} hasId hasZeroQuot) : ZFSet.{u} := irEl c.1

/-- General Tarski-style inductive-recursive universe `IsIRUniverse U C D`. -/
class IsIRUniverse (U : ZFSet.{u}) (C : Set ZFSet.{u}) (D : ZFSet.{u} → ZFSet.{u}) : Prop where
  decode_subset : D '' C ⊆ (U : Set ZFSet.{u})
  has_star : ∃ c ∈ C, D c = zfStar
  has_nat : ∃ c ∈ C, D c = zfNat
  has_pi : ∀ u ∈ C, ∀ B : D u → ZFSet.{u}, (∀ a, B a ∈ C) → ∃ c ∈ C, D c = zfPi (D u) (D ∘ B)
  has_sigma : ∀ u ∈ C, ∀ B : D u → ZFSet.{u}, (∀ a, B a ∈ C) →
    ∃ c ∈ C, D c = zfSigma (D u) (D ∘ B)
  has_id : ∀ u ∈ C, ∀ s ∈ D u, ∀ t ∈ D u, ∃ c ∈ C, D c = zfId (D u) s t

/-! ### 3. ZFC Set Categories, Universe Tower, and Resizing Predicates -/

/-- An object of the category of ZFC sets in universe `u`, wrapping a `ZFSet.{u}`. -/
@[ext] structure ZFSetCat : Type (u + 1) where
  /-- Underlying ZFC set wrapped by this object of `ZFSetCat`. -/
  val : ZFSet.{u}
/-- The category structure on `ZFSetCat.{u}` with morphisms given by Lean functions. -/
instance instCategoryZFSetCat : Category.{u + 1, u + 1} ZFSetCat.{u} where
  Hom X Y := X.val → Y.val
  id _ := id
  comp f g := g ∘ f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
/-- Object property picking out ZFC sets belonging to `U : ZFSet.{u}`. -/
@[expose] def universeSetProp (U : ZFSet.{u}) : ObjectProperty ZFSetCat.{u} := fun X ↦ X.val ∈ U
/-- Full subcategory of `ZFSetCat.{u}` consisting of sets in `U`. -/
abbrev UniverseSetCat (U : ZFSet.{u}) : Type (u + 1) :=
  (universeSetProp U).FullSubcategory
/-- Object property on `UniverseSetCat U` selecting `(-1)`-truncated types (`IsHProp`). -/
@[expose] def propInUProp (U : ZFSet.{u}) : ObjectProperty (UniverseSetCat U) :=
  fun X ↦ IsHProp X.obj.val
/-- Full subcategory `U^{\le 0}` of `(-1)`-truncated ZFC sets inside `U`. -/
abbrev PropInU (U : ZFSet.{u}) : Type (u + 1) := (propInUProp U).FullSubcategory
/-- The `i`-th stage `U_i := V_{κ_i}` of a cumulative universe tower (`def:universe-tower`). -/
@[expose] noncomputable def universeTowerAt (κ : ℕ → Cardinal.{u}) (i : ℕ) : ZFSet.{u} :=
  V_ (κ i).ord
/-- Monotonicity of a universe tower along `i ≤ j` (`def:universe-tower`). -/
theorem universeTowerAt_subset_of_le {κ : ℕ → Cardinal.{u}} (hκ : StrictMono κ)
    {i j : ℕ} (hij : i ≤ j) : universeTowerAt κ i ⊆ universeTowerAt κ j := fun _ hx ↦
  mem_vonNeumann.2 ((mem_vonNeumann.1 hx).trans_le (Cardinal.ord_le_ord.2 (hκ.monotone hij)))
/-- Canonical universe-lifting inclusion `lift_{i → j} : U_i → U_j` (`def:lift`). -/
@[expose] def liftMap {κ : ℕ → Cardinal.{u}} (hκ : StrictMono κ) {i j : ℕ} (hij : i ≤ j) :
    universeTowerAt κ i → universeTowerAt κ j :=
  fun x ↦ ⟨x.1, universeTowerAt_subset_of_le hκ hij x.2⟩
/-- Universe-lifting functor `UniverseSetCat (U_i) ⥤ UniverseSetCat (U_j)` (`def:lift`). -/
@[expose] noncomputable def towerLiftFunctor {κ : ℕ → Cardinal.{u}} (hκ : StrictMono κ) {i j : ℕ}
    (hij : i ≤ j) :
    UniverseSetCat (universeTowerAt κ i) ⥤ UniverseSetCat (universeTowerAt κ j) :=
  ObjectProperty.ιOfLE fun _ hX ↦ universeTowerAt_subset_of_le hκ hij hX
/-- Cumulativity predicate for a universe tower `(V_{κ_i})_{i ∈ ℕ}` (`def:cumulativity`). -/
@[mk_iff] structure IsCumulative (κ : ℕ →
  Cardinal.{u}) (hκ : StrictMono κ) : Prop where
  preserves_zfPi : ∀ {i j} (hij : i < j) (A : universeTowerAt κ i) (B : A.1 → universeTowerAt κ i)
    (h : zfPi A.1 (fun a ↦ (B a).1) ∈ universeTowerAt κ i), (liftMap hκ hij.le ⟨_, h⟩ : ZFSet.{u})
      = zfPi (liftMap hκ hij.le A).1 (fun a ↦ (liftMap hκ hij.le (B a)).1)
  preserves_zfSigma : ∀ {i j} (hij : i < j) (A : universeTowerAt κ i)
    (B : A.1 → universeTowerAt κ i) (h : zfSigma A.1 (fun a ↦ (B a).1) ∈ universeTowerAt κ i),
    (liftMap hκ hij.le ⟨_, h⟩ : ZFSet.{u}) =
      zfSigma (liftMap hκ hij.le A).1 (fun a ↦ (liftMap hκ hij.le (B a)).1)
  preserves_zfId : ∀ {i j} (hij : i < j) (U : universeTowerAt κ i) (s t : ZFSet.{u})
    (h : zfId U.1 s t ∈ universeTowerAt κ i),
    (liftMap hκ hij.le ⟨_, h⟩ : ZFSet.{u}) = zfId (liftMap hκ hij.le U).1 s t
  preserves_zfW : ∀ {i j} (hij : i < j) (A : universeTowerAt κ i) (B : A.1 → universeTowerAt κ i)
    (h : zfW A.1 (fun a ↦ (B a).1) ∈ universeTowerAt κ i), (liftMap hκ hij.le ⟨_, h⟩ : ZFSet.{u})
      = zfW (liftMap hκ hij.le A).1 (fun a ↦ (liftMap hκ hij.le (B a)).1)
  preserves_finiteLimits : ∀ {i j} (hij : i < j),
    Limits.PreservesFiniteLimits (towerLiftFunctor hκ hij.le)
  preserves_finiteColimits : ∀ {i j} (hij : i < j),
    Limits.PreservesFiniteColimits (towerLiftFunctor hκ hij.le)
/-- Propositional resizing at level `i`: every `P ∈ U_i^{\le 0}` is equivalent to some
`Q ∈ U_0^{\le 0}` (`def:resizing`). -/
@[expose] def PropResizingAt (κ : ℕ → Cardinal.{u}) (i : ℕ) : Prop :=
  ∀ P ∈ universeTowerAt κ i, IsHProp P →
    ∃ Q ∈ universeTowerAt κ 0, IsHProp Q ∧ Nonempty (P ≃ Q)

end Papers.arxiv_2506_21653

end
