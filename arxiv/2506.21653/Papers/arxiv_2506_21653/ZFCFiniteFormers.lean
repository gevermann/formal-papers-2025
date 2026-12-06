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

public import Papers.arxiv_2506_21653.Defs

/-!
# Base ZFC Type Formers, Function Graphs, and Finite (Co)limits (`arXiv:2506.21653`)

ZFC set-theoretic API for base types (`zfEmpty`, `zfStar`, `zfNat`, `zfBool`), internal function
graphs and evaluation (`zfGraph`, `zfGraphPair`, `zfApply`, `zfFuncEquiv`), and finite limits and
colimits (`ZFSet.prod`, `zfProd_mem_of_isGrothendieckUniverse`, `zfEqualizer`, `zfCoprod`, `zfQuot`,
`zfCoequalizer`, `zfPullback`, `zfPushout`), with canonical equivalences, cardinal/rank bounds,
and Grothendieck universe closure.
-/

public section

universe u

namespace Papers.arxiv_2506_21653

open ZFSet

/-! ### 1. Base ZFC Types -/

section BaseTypes
/-- Unfolding equation for `zfEmpty`. -/
theorem zfEmpty_def : zfEmpty.{u} = ∅ := rfl
/-- Membership characterization for `zfEmpty`. -/
@[simp, grind =] theorem mem_zfEmpty_iff {x : ZFSet.{u}} : x ∈ zfEmpty.{u} ↔ False := by
  simp [zfEmpty_def]
/-- The ordinal rank of `zfEmpty` is `0`. -/
@[simp] theorem rank_zfEmpty : zfEmpty.{u}.rank = 0 := by simp [zfEmpty_def]
/-- The cardinality of `zfEmpty` is `0`. -/
@[simp] theorem card_zfEmpty : zfEmpty.{u}.card = 0 := by simp [zfEmpty_def]
/-- Every nonempty Grothendieck universe contains `zfEmpty`. -/
theorem zfEmpty_mem_of_isGrothendieckUniverse {U : ZFSet.{u}} [IsGrothendieckUniverse U]
    (hU : U.Nonempty) : zfEmpty.{u} ∈ U :=
  zfEmpty_def ▸ IsGrothendieckUniverse.empty_mem_of_nonempty hU

/-- Unfolding equation for `zfStar`. -/
theorem zfStar_def : zfStar.{u} = {∅} := rfl
/-- Membership characterization for `zfStar`. -/
@[simp, grind =] theorem mem_zfStar_iff {x : ZFSet.{u}} : x ∈ zfStar.{u} ↔ x = ∅ := by
  rw [zfStar_def, mem_singleton]
/-- The ordinal rank of `zfStar` is `1`. -/
@[simp] theorem rank_zfStar : zfStar.{u}.rank = 1 := by
  rw [zfStar_def, rank_singleton, rank_empty, Order.succ_eq_add_one, zero_add]
/-- The cardinality of `zfStar` is `1`. -/
@[simp] theorem card_zfStar : zfStar.{u}.card = 1 := by rw [zfStar_def, card_singleton]
/-- Every nonempty Grothendieck universe contains `zfStar`. -/
theorem zfStar_mem_of_isGrothendieckUniverse {U : ZFSet.{u}} [IsGrothendieckUniverse U]
    (hU : U.Nonempty) : zfStar.{u} ∈ U :=
  zfStar_def ▸ IsGrothendieckUniverse.singleton_mem
    (IsGrothendieckUniverse.empty_mem_of_nonempty hU)

/-- Unfolding equation for `zfNat`. -/
theorem zfNat_def : zfNat.{u} = ZFSet.omega := rfl
/-- Membership characterization for `zfNat`. -/
@[simp, grind =] theorem mem_zfNat_iff {x : ZFSet.{u}} :
    x ∈ zfNat.{u} ↔ ∃ n : ℕ, (n : Ordinal.{u}).toZFSet = x := zfNat_def ▸ mem_omega_iff
/-- The ordinal rank of `zfNat` is `Ordinal.omega0`. -/
@[simp] theorem rank_zfNat : zfNat.{u}.rank = Ordinal.omega0 := by rw [zfNat_def, rank_omega]
/-- The cardinality of `zfNat` is `Cardinal.aleph0`. -/
@[simp] theorem card_zfNat : zfNat.{u}.card = Cardinal.aleph0 := by rw [zfNat_def, card_omega]
/-- Any set containing `ZFSet.omega` contains `zfNat`. -/
theorem zfNat_mem_of_omega_mem {U : ZFSet.{u}} (hω : ZFSet.omega.{u} ∈ U) : zfNat.{u} ∈ U :=
  zfNat_def ▸ hω
/-- Every Grothendieck universe of rank strictly above `Ordinal.omega0` contains `zfNat`. -/
theorem zfNat_mem_of_isGrothendieckUniverse {U : ZFSet.{u}} [IsGrothendieckUniverse U]
    (hω : Ordinal.omega0.{u} < U.rank) : zfNat.{u} ∈ U := by
  rw [zfNat_def, IsGrothendieckUniverse.eq_vonNeumann_rank (U := U), mem_vonNeumann, rank_omega]
  exact hω
/-- For any strongly inaccessible cardinal `κ`, `V_ κ.ord` contains `zfNat`. -/
theorem zfNat_mem_vonNeumann_ord {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) :
    zfNat.{u} ∈ V_ κ.ord := zfNat_def ▸ hκ.omega_mem_vonNeumann_ord

/-- The two-element ZFC set `{∅, {∅}}` representing booleans. -/
def zfBool : ZFSet.{u} := {∅, {∅}}
/-- Unfolding equation for `zfBool`. -/
theorem zfBool_def : zfBool.{u} = {∅, {∅}} := by rfl
/-- Membership characterization for `zfBool`. -/
@[simp, grind =] theorem mem_zfBool_iff {x : ZFSet.{u}} :
    x ∈ zfBool.{u} ↔ x = ∅ ∨ x = {∅} := by rw [zfBool_def, mem_pair]
/-- The ordinal rank of `zfBool` is `2`. -/
@[simp] theorem rank_zfBool : zfBool.{u}.rank = 2 := by
  rw [zfBool_def, rank_pair, rank_empty, rank_singleton, rank_empty, Order.succ_eq_add_one,
    zero_add, Order.succ_eq_add_one, one_add_one_eq_two, max_eq_right one_le_two]
/-- The cardinality of `zfBool` is `2`. -/
@[simp] theorem card_zfBool : zfBool.{u}.card = 2 :=
  zfBool_def ▸ card_pair_of_ne fun h ↦ notMem_empty ∅
    (by have hm : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := mem_singleton.2 rfl; rwa [← h] at hm)
/-- Every nonempty Grothendieck universe contains `zfBool`. -/
theorem zfBool_mem_of_isGrothendieckUniverse {U : ZFSet.{u}} [IsGrothendieckUniverse U]
    (hU : U.Nonempty) : zfBool.{u} ∈ U :=
  have h0 : (∅ : ZFSet.{u}) ∈ U := IsGrothendieckUniverse.empty_mem_of_nonempty hU
  zfBool_def ▸ IsGrothendieckUniverse.pair_mem h0 (IsGrothendieckUniverse.singleton_mem h0)
end BaseTypes

/-! ### 2. Internal ZFC Function Graphs and Evaluation -/

section Functions
/-- Unfolding equation for `zfGraph`. -/
theorem zfGraph_def {A : ZFSet.{u}} (f : A → ZFSet.{u}) :
    zfGraph f = ZFSet.range fun a : A ↦ ZFSet.pair a.1 (f a) := rfl
/-- Membership characterization for `zfGraph`. -/
@[simp, grind =] theorem mem_zfGraph_iff {A : ZFSet.{u}} {f : A → ZFSet.{u}} {z : ZFSet.{u}} :
    z ∈ zfGraph f ↔ ∃ a : A, ZFSet.pair a.1 (f a) = z := by rw [zfGraph_def, mem_range]
/-- Unfolding equation for `zfGraphPair`. -/
theorem zfGraphPair_def {A B : ZFSet.{u}} (R : A × B → ZFSet.{u}) : zfGraphPair R =
    ZFSet.range fun p : A × B ↦ ZFSet.pair (ZFSet.pair p.1.1 p.2.1) (R p) := rfl
/-- Membership characterization for `zfGraphPair`. -/
@[simp, grind =] theorem mem_zfGraphPair_iff {A B : ZFSet.{u}} {R : A × B → ZFSet.{u}}
    {z : ZFSet.{u}} :
    z ∈ zfGraphPair R ↔ ∃ p : A × B, ZFSet.pair (ZFSet.pair p.1.1 p.2.1) (R p) = z := by
  rw [zfGraphPair_def, mem_range]

/-- Unfolding equation for `zfApply`. -/
theorem zfApply_def (g x : ZFSet.{u}) : zfApply g x =
    @dite _ (∃ w, ZFSet.pair x w ∈ g) (Classical.dec _) (fun h ↦ h.choose) (fun _ ↦ ∅) := rfl
/-- Whenever `∃ w, ZFSet.pair x w ∈ g`, the pair `(x, zfApply g x)` belongs to `g`. -/
theorem pair_zfApply_mem_of_exists {g x : ZFSet.{u}} (h : ∃ w, ZFSet.pair x w ∈ g) :
    ZFSet.pair x (zfApply g x) ∈ g := by rw [zfApply_def, dite_eq_left h]; exact h.choose_spec
/-- If `w` is the unique value with `ZFSet.pair x w ∈ g`, then `zfApply g x = w`. -/
theorem zfApply_eq_of_unique {g x w : ZFSet.{u}} (hw : ZFSet.pair x w ∈ g)
    (hu : ∀ w', ZFSet.pair x w' ∈ g → w' = w) : zfApply g x = w :=
  hu _ (pair_zfApply_mem_of_exists ⟨w, hw⟩)
/-- Evaluating `zfApply` on `zfGraph f` at `a.1` recovers `f a`. -/
theorem zfApply_zfGraph {A : ZFSet.{u}} (f : A → ZFSet.{u}) (a : A) :
    zfApply (zfGraph f) a.1 = f a := by
  refine zfApply_eq_of_unique (mem_zfGraph_iff.2 ⟨a, rfl⟩) fun w hw ↦ ?_
  obtain ⟨a', ha'⟩ := mem_zfGraph_iff.1 hw; obtain ⟨ha_eq, hw_eq⟩ := pair_inj.1 ha'
  obtain rfl : a' = a := Subtype.ext ha_eq; exact hw_eq.symm
/-- Evaluating `zfApply` on `zfGraphPair R` at `ZFSet.pair a.1 b.1` recovers `R (a, b)`. -/
theorem zfApply_zfGraphPair {A B : ZFSet.{u}} (R : A × B → ZFSet.{u}) (a : A) (b : B) :
    zfApply (zfGraphPair R) (ZFSet.pair a.1 b.1) = R (a, b) := by
  refine zfApply_eq_of_unique (mem_zfGraphPair_iff.2 ⟨(a, b), rfl⟩) fun w hw ↦ ?_
  obtain ⟨⟨a', b'⟩, hp⟩ := mem_zfGraphPair_iff.1 hw
  obtain ⟨hp1, hp2⟩ := pair_inj.1 hp; obtain ⟨ha, hb⟩ := pair_inj.1 hp1
  obtain rfl : a' = a := Subtype.ext ha; obtain rfl : b' = b := Subtype.ext hb; exact hp2.symm

/-- `zfGraph f` is a ZFC function from `A` to `B` if and only if `f` takes values in `B`. -/
theorem zfGraph_isFunc {A B : ZFSet.{u}} (f : A → ZFSet.{u}) :
    IsFunc A B (zfGraph f) ↔ ∀ a : A, f a ∈ B := by
  refine ⟨fun ⟨hsub, _⟩ a ↦ (pair_mem_prod.1 (hsub (mem_zfGraph_iff.2 ⟨a, rfl⟩))).2,
    fun hf ↦ ⟨fun z hz ↦ ?_, fun x hx ↦ ⟨f ⟨x, hx⟩, mem_zfGraph_iff.2 ⟨⟨x, hx⟩, rfl⟩,
      fun w hw ↦ ?_⟩⟩⟩
  · obtain ⟨a, rfl⟩ := mem_zfGraph_iff.1 hz; exact pair_mem_prod.2 ⟨a.2, hf a⟩
  · obtain ⟨a, ha⟩ := mem_zfGraph_iff.1 hw; obtain ⟨hax, haw⟩ := pair_inj.1 ha
    obtain rfl : a = ⟨x, hx⟩ := Subtype.ext hax; exact haw.symm
/-- Any ZFC function `g ∈ ZFSet.funs A B` equals the graph of its internal evaluation. -/
theorem zfGraph_zfApply_eq {A B g : ZFSet.{u}} (hg : IsFunc A B g) :
    zfGraph (fun a : A ↦ zfApply g a.1) = g := by
  ext z; rw [mem_zfGraph_iff]
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun hz ↦ ?_⟩
  · obtain ⟨w, hw, _⟩ := hg.2 a.1 a.2; exact ha ▸ pair_zfApply_mem_of_exists ⟨w, hw⟩
  · obtain ⟨x, hx, w, _, rfl⟩ := mem_prod.1 (hg.1 hz); obtain ⟨w₀, hw₀, huniq⟩ := hg.2 x hx
    exact ⟨⟨x, hx⟩, by rw [zfApply_eq_of_unique hw₀ huniq, huniq w hz]⟩

/-- Canonical bijection between Lean functions `A → B` and ZFC functions `ZFSet.funs A B`. -/
noncomputable def zfFuncEquiv (A B : ZFSet.{u}) : (A → B) ≃ ZFSet.funs A B where
  toFun f := ⟨zfGraph fun a ↦ (f a).1, mem_funs.2 ((zfGraph_isFunc _).2 fun a ↦ (f a).2)⟩
  invFun g a := ⟨zfApply g.1 a.1, by
    have hg := mem_funs.1 g.2; obtain ⟨w, hw, _⟩ := hg.2 a.1 a.2
    exact (pair_mem_prod.1 (hg.1 (pair_zfApply_mem_of_exists ⟨w, hw⟩))).2⟩
  left_inv f := funext fun a ↦ Subtype.ext (zfApply_zfGraph (fun x ↦ (f x).1) a)
  right_inv g := Subtype.ext (zfGraph_zfApply_eq (mem_funs.1 g.2))
/-- Forward evaluation of `zfFuncEquiv` as a ZFC graph. -/
@[simp] theorem zfFuncEquiv_apply (A B : ZFSet.{u}) (f : A → B) :
    (zfFuncEquiv A B f : ZFSet.{u}) = zfGraph fun a ↦ (f a).1 := by rfl
/-- Inverse evaluation of `zfFuncEquiv` via `zfApply`. -/
@[simp] theorem zfFuncEquiv_symm_apply (A B : ZFSet.{u}) (g : ZFSet.funs A B) (a : A) :
    ((zfFuncEquiv A B).symm g a : ZFSet.{u}) = zfApply g.1 a.1 := by rfl

/-- If `∃ w, ZFSet.pair x w ∈ g`, then `(zfApply g x).rank < g.rank`. -/
theorem rank_zfApply_lt_of_exists_pair {g x : ZFSet.{u}} (h : ∃ w, ZFSet.pair x w ∈ g) :
    (zfApply g x).rank < g.rank :=
  ((rank_lt_of_mem (mem_pair.2 (Or.inr rfl))).trans
    (rank_lt_of_mem (mem_pair.2 (Or.inr rfl)))).trans
    (rank_lt_of_mem (pair_zfApply_mem_of_exists h))
/-- If `ZFSet.pair x w ∈ g`, then `(zfApply g x).rank < g.rank`. -/
theorem rank_zfApply_lt_of_mem_pair {g x w : ZFSet.{u}} (h : ZFSet.pair x w ∈ g) :
    (zfApply g x).rank < g.rank := rank_zfApply_lt_of_exists_pair ⟨w, h⟩
/-- Every Grothendieck universe containing `A` and the values of `f` contains `zfGraph f`. -/
theorem zfGraph_mem_of_isGrothendieckUniverse {U : ZFSet.{u}} [IsGrothendieckUniverse U]
    {A : ZFSet.{u}} (hA : A ∈ U) (f : A → ZFSet.{u}) (hf : ∀ a : A, f a ∈ U) :
    zfGraph f ∈ U := by
  rw [show zfGraph f = ⋃ a : A, ({ZFSet.pair a.1 (f a)} : ZFSet.{u}) by ext z; simp [eq_comm]]
  exact IsGrothendieckUniverse.iUnion_subtype_mem hA _ fun a ↦
    IsGrothendieckUniverse.singleton_mem (IsGrothendieckUniverse.kuratowskiPair_mem
      (IsGrothendieckUniverse.isTransitive.mem_trans a.2 hA) (hf a))
/-- Every Grothendieck universe containing `A`, `B`, and the values of `R` contains
`zfGraphPair R`. -/
theorem zfGraphPair_mem_of_isGrothendieckUniverse {U : ZFSet.{u}} [IsGrothendieckUniverse U]
    {A B : ZFSet.{u}} (hA : A ∈ U) (hB : B ∈ U) (R : A × B → ZFSet.{u})
    (hR : ∀ p : A × B, R p ∈ U) : zfGraphPair R ∈ U := by
  rw [show zfGraphPair R = ⋃ a : A, ⋃ b : B,
      ({ZFSet.pair (ZFSet.pair a.1 b.1) (R (a, b))} : ZFSet.{u}) by
    ext z; simp [eq_comm, Prod.exists]]
  exact IsGrothendieckUniverse.iUnion_subtype_mem hA _ fun a ↦
    IsGrothendieckUniverse.iUnion_subtype_mem hB _ fun b ↦
      IsGrothendieckUniverse.singleton_mem (IsGrothendieckUniverse.kuratowskiPair_mem
        (IsGrothendieckUniverse.kuratowskiPair_mem
          (IsGrothendieckUniverse.isTransitive.mem_trans a.2 hA)
          (IsGrothendieckUniverse.isTransitive.mem_trans b.2 hB)) (hR (a, b)))
end Functions

/-! ### 3. Finite Limit and Colimit ZFC Sets -/

section FiniteLimitsAndColimits
/-- Equalizer `{a ∈ A | f a = g a}` of two maps `f g : A → B` in ZFC. -/
def zfEqualizer (A B : ZFSet.{u}) (f g : A → B) : ZFSet.{u} :=
  A.sep fun a ↦ ∃ ha : a ∈ A, f ⟨a, ha⟩ = g ⟨a, ha⟩
/-- Unfolding equation for `zfEqualizer`. -/
theorem zfEqualizer_def (A B : ZFSet.{u}) (f g : A → B) :
    zfEqualizer A B f g = A.sep fun a ↦ ∃ ha : a ∈ A, f ⟨a, ha⟩ = g ⟨a, ha⟩ := by rfl
/-- Membership characterization for `zfEqualizer`. -/
@[simp, grind =] theorem mem_zfEqualizer_iff {A B : ZFSet.{u}} {f g : A → B} {a : ZFSet.{u}} :
    a ∈ zfEqualizer A B f g ↔ ∃ ha : a ∈ A, f ⟨a, ha⟩ = g ⟨a, ha⟩ := by
  rw [zfEqualizer_def, mem_sep]; exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨ha, h⟩ ↦ ⟨ha, ha, h⟩⟩

/-- Disjoint union `({∅} × A) ∪ ({{∅}} × B)` representing the binary coproduct in ZFC. -/
def zfCoprod (A B : ZFSet.{u}) : ZFSet.{u} := ZFSet.prod {∅} A ∪ ZFSet.prod {{∅}} B
/-- Unfolding equation for `zfCoprod`. -/
theorem zfCoprod_def (A B : ZFSet.{u}) :
    zfCoprod A B = ZFSet.prod {∅} A ∪ ZFSet.prod {{∅}} B := by rfl
/-- Membership characterization for `zfCoprod`. -/
@[simp, grind =] theorem mem_zfCoprod_iff {A B z : ZFSet.{u}} :
    z ∈ zfCoprod A B ↔ (∃ a ∈ A, z = ZFSet.pair ∅ a) ∨ (∃ b ∈ B, z = ZFSet.pair {∅} b) := by
  rw [zfCoprod_def, mem_union]; simp only [mem_prod, mem_singleton, exists_eq_left]

/-- Unfolding equation for `zfQuot`. -/
theorem zfQuot_def (A : ZFSet.{u}) (r : A → A → Prop) : zfQuot A r =
    ZFSet.range fun a : A ↦ A.sep fun b ↦ ∃ hb : b ∈ A, Relation.EqvGen r a ⟨b, hb⟩ := rfl
/-- Membership characterization for `zfQuot`. -/
@[simp, grind =] theorem mem_zfQuot_iff {A : ZFSet.{u}} {r : A → A → Prop} {c : ZFSet.{u}} :
    c ∈ zfQuot A r ↔
      ∃ a : A, A.sep (fun b ↦ ∃ hb : b ∈ A, Relation.EqvGen r a ⟨b, hb⟩) = c :=
  zfQuot_def A r ▸ mem_range
/-- When `r` is an equivalence relation on `A`, `zfQuot A r` consists of the direct
`r`-equivalence classes `{b ∈ A | r a b}`. -/
theorem mem_zfQuot_iff_of_equivalence {A : ZFSet.{u}} {r : A → A → Prop}
    (hr : Equivalence r) {c : ZFSet.{u}} :
    c ∈ zfQuot A r ↔ ∃ a : A, A.sep (fun b ↦ ∃ hb : b ∈ A, r a ⟨b, hb⟩) = c := by
  rw [mem_zfQuot_iff]
  simp_rw [show ∀ a b : A, Relation.EqvGen r a b ↔ r a b from fun a b ↦ ⟨fun h ↦ by
    induction h with
    | rel _ _ hab => exact hab | refl _ => exact hr.refl _
    | symm _ _ _ hba => exact hr.symm hba | trans _ _ _ _ _ hab hbc => exact hr.trans hab hbc,
    Relation.EqvGen.rel a b⟩]

/-- Coequalizer of `p q : R → S` in ZFC, defined as the quotient of `S` by `p r ~ q r`. -/
noncomputable def zfCoequalizer (R S : ZFSet.{u}) (p q : R → S) : ZFSet.{u} :=
  zfQuot S fun s₁ s₂ ↦ ∃ r : R, p r = s₁ ∧ q r = s₂
/-- Unfolding equation for `zfCoequalizer`. -/
theorem zfCoequalizer_def (R S : ZFSet.{u}) (p q : R → S) :
    zfCoequalizer R S p q = zfQuot S fun s₁ s₂ ↦ ∃ r : R, p r = s₁ ∧ q r = s₂ := by rfl
/-- Membership characterization for `zfCoequalizer`. -/
@[simp, grind =] theorem mem_zfCoequalizer_iff {R S : ZFSet.{u}} {p q : R → S} {c : ZFSet.{u}} :
    c ∈ zfCoequalizer R S p q ↔ ∃ s : S, S.sep (fun b ↦ ∃ hb : b ∈ S,
      Relation.EqvGen (fun s₁ s₂ ↦ ∃ r : R, p r = s₁ ∧ q r = s₂) s ⟨b, hb⟩) = c :=
  zfCoequalizer_def R S p q ▸ mem_zfQuot_iff

/-- Pullback `{(a, b) ∈ A × B | f a = g b}` of `f : A → C` and `g : B → C` in ZFC. -/
def zfPullback (A B C : ZFSet.{u}) (f : A → C) (g : B → C) : ZFSet.{u} :=
  (ZFSet.prod A B).sep fun p ↦ ∃ (a : ZFSet.{u}) (ha : a ∈ A) (b : ZFSet.{u}) (hb : b ∈ B),
    p = ZFSet.pair a b ∧ f ⟨a, ha⟩ = g ⟨b, hb⟩
/-- Unfolding equation for `zfPullback`. -/
theorem zfPullback_def (A B C : ZFSet.{u}) (f : A → C) (g : B → C) : zfPullback A B C f g =
    (ZFSet.prod A B).sep fun p ↦ ∃ (a : ZFSet.{u}) (ha : a ∈ A) (b : ZFSet.{u}) (hb : b ∈ B),
      p = ZFSet.pair a b ∧ f ⟨a, ha⟩ = g ⟨b, hb⟩ := by rfl
/-- Membership characterization for `zfPullback`. -/
@[simp, grind =] theorem mem_zfPullback_iff {A B C : ZFSet.{u}} {f : A → C} {g : B → C}
    {p : ZFSet.{u}} :
    p ∈ zfPullback A B C f g ↔ ∃ a : A, ∃ b : B, p = ZFSet.pair a.1 b.1 ∧ f a = g b := by
  rw [zfPullback_def, mem_sep]
  exact ⟨fun ⟨_, a, ha, b, hb, hp, hfg⟩ ↦ ⟨⟨a, ha⟩, ⟨b, hb⟩, hp, hfg⟩,
    fun ⟨a, b, hp, hfg⟩ ↦ ⟨hp ▸ pair_mem_prod.2 ⟨a.2, b.2⟩, a.1, a.2, b.1, b.2, hp, hfg⟩⟩

/-- Pushout of `f : R → A` and `g : R → B` in ZFC, defined as the coequalizer of the two
canonical inclusions `R → zfCoprod A B`. -/
noncomputable def zfPushout (R A B : ZFSet.{u}) (f : R → A) (g : R → B) : ZFSet.{u} :=
  zfCoequalizer R (zfCoprod A B)
    (fun r ↦ ⟨ZFSet.pair ∅ (f r).1, mem_zfCoprod_iff.2 (Or.inl ⟨_, (f r).2, rfl⟩)⟩)
    (fun r ↦ ⟨ZFSet.pair {∅} (g r).1, mem_zfCoprod_iff.2 (Or.inr ⟨_, (g r).2, rfl⟩)⟩)
/-- Unfolding equation for `zfPushout`. -/
theorem zfPushout_def (R A B : ZFSet.{u}) (f : R → A) (g : R → B) :
    zfPushout R A B f g = zfCoequalizer R (zfCoprod A B)
      (fun r ↦ ⟨ZFSet.pair ∅ (f r).1, mem_zfCoprod_iff.2 (Or.inl ⟨_, (f r).2, rfl⟩)⟩)
      (fun r ↦ ⟨ZFSet.pair {∅} (g r).1, mem_zfCoprod_iff.2 (Or.inr ⟨_, (g r).2, rfl⟩)⟩) := by
  rfl
/-- Membership characterization for `zfPushout`. -/
@[simp, grind =] theorem mem_zfPushout_iff {R A B : ZFSet.{u}} {f : R → A} {g : R → B}
    {c : ZFSet.{u}} :
    c ∈ zfPushout R A B f g ↔ ∃ s : zfCoprod A B, (zfCoprod A B).sep (fun b ↦
      ∃ hb : b ∈ zfCoprod A B, Relation.EqvGen (fun s₁ s₂ : zfCoprod A B ↦ ∃ r : R,
        (⟨ZFSet.pair ∅ (f r).1, mem_zfCoprod_iff.2 (Or.inl ⟨_, (f r).2, rfl⟩)⟩ :
          zfCoprod A B) = s₁ ∧
        (⟨ZFSet.pair {∅} (g r).1, mem_zfCoprod_iff.2 (Or.inr ⟨_, (g r).2, rfl⟩)⟩ :
          zfCoprod A B) = s₂) s ⟨b, hb⟩) = c :=
  zfPushout_def R A B f g ▸ mem_zfCoequalizer_iff

/-- Canonical bijection `ZFSet.prod A B ≃ A × B`. -/
noncomputable def zfProdEquiv (A B : ZFSet.{u}) : ZFSet.prod A B ≃ A × B where
  toFun p :=
    let h := mem_prod.1 p.2
    (⟨h.choose, h.choose_spec.1⟩, ⟨h.choose_spec.2.choose, h.choose_spec.2.choose_spec.1⟩)
  invFun q := ⟨ZFSet.pair q.1.1 q.2.1, pair_mem_prod.2 ⟨q.1.2, q.2.2⟩⟩
  left_inv p := Subtype.ext (mem_prod.1 p.2).choose_spec.2.choose_spec.2.symm
  right_inv q := by
    obtain ⟨ha, hb⟩ := pair_inj.1
      (mem_prod.1 (pair_mem_prod.2 ⟨q.1.2, q.2.2⟩)).choose_spec.2.choose_spec.2.symm
    exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
/-- Inverse evaluation of `zfProdEquiv`. -/
@[simp] theorem zfProdEquiv_symm_apply (A B : ZFSet.{u}) (q : A × B) :
    ((zfProdEquiv A B).symm q : ZFSet.{u}) = ZFSet.pair q.1.1 q.2.1 := by rfl
/-- Forward evaluation of `zfProdEquiv` on an ordered pair. -/
@[simp] theorem zfProdEquiv_apply (A B : ZFSet.{u}) (a : A) (b : B)
    {h : ZFSet.pair a.1 b.1 ∈ ZFSet.prod A B} :
    zfProdEquiv A B ⟨ZFSet.pair a.1 b.1, h⟩ = (a, b) := by
  exact ((zfProdEquiv A B).eq_symm_apply).1 rfl
/-- Recovering `p.1` from `zfProdEquiv A B p`. -/
theorem pair_zfProdEquiv_apply (A B : ZFSet.{u}) (p : ZFSet.prod A B) :
    ZFSet.pair (zfProdEquiv A B p).1.1 (zfProdEquiv A B p).2.1 = p.1 := by
  rw [← zfProdEquiv_symm_apply, Equiv.symm_apply_apply]

/-- Canonical bijection `zfEqualizer A B f g ≃ {a : A // f a = g a}`. -/
def zfEqualizerEquiv (A B : ZFSet.{u}) (f g : A → B) :
    zfEqualizer A B f g ≃ {a : A // f a = g a} where
  toFun x := ⟨⟨x.1, (mem_zfEqualizer_iff.1 x.2).1⟩, (mem_zfEqualizer_iff.1 x.2).2⟩
  invFun a := ⟨a.1.1, mem_zfEqualizer_iff.2 ⟨a.1.2, a.2⟩⟩
  left_inv _ := rfl; right_inv _ := rfl
/-- Forward coercion of `zfEqualizerEquiv`. -/
@[simp] theorem zfEqualizerEquiv_apply (A B : ZFSet.{u}) (f g : A → B)
    (x : zfEqualizer A B f g) : ((zfEqualizerEquiv A B f g x : A) : ZFSet.{u}) = x.1 := by rfl
/-- Inverse coercion of `zfEqualizerEquiv`. -/
@[simp] theorem zfEqualizerEquiv_symm_apply (A B : ZFSet.{u}) (f g : A → B)
    (a : {a : A // f a = g a}) :
    ((zfEqualizerEquiv A B f g).symm a : ZFSet.{u}) = a.1.1 := by rfl

/-- Canonical bijection `zfCoprod A B ≃ A ⊕ B`. -/
noncomputable def zfCoprodEquiv (A B : ZFSet.{u}) : zfCoprod A B ≃ A ⊕ B where
  toFun p := @dite _ (∃ a ∈ A, p.1 = ZFSet.pair ∅ a) (Classical.dec _)
    (fun h ↦ Sum.inl ⟨h.choose, h.choose_spec.1⟩)
    (fun h ↦ let h' := (mem_zfCoprod_iff.1 p.2).resolve_left h
      Sum.inr ⟨h'.choose, h'.choose_spec.1⟩)
  invFun
    | Sum.inl a => ⟨ZFSet.pair ∅ a.1, mem_zfCoprod_iff.2 (Or.inl ⟨a.1, a.2, rfl⟩)⟩
    | Sum.inr b => ⟨ZFSet.pair {∅} b.1, mem_zfCoprod_iff.2 (Or.inr ⟨b.1, b.2, rfl⟩)⟩
  left_inv p := by
    dsimp only; by_cases h : ∃ a ∈ A, p.1 = ZFSet.pair ∅ a
    · rw [dite_eq_left h]; exact Subtype.ext h.choose_spec.2.symm
    · rw [dite_eq_right h]
      exact Subtype.ext ((mem_zfCoprod_iff.1 p.2).resolve_left h).choose_spec.2.symm
  right_inv
    | Sum.inl a => by
      have h : ∃ a' ∈ A, ZFSet.pair ∅ a.1 = ZFSet.pair ∅ a' := ⟨a.1, a.2, rfl⟩
      dsimp only; rw [dite_eq_left h]
      exact congrArg Sum.inl (Subtype.ext (pair_inj.1 h.choose_spec.2).2.symm)
    | Sum.inr b => by
      have h : ¬ ∃ a' ∈ A, ZFSet.pair {∅} b.1 = ZFSet.pair ∅ a' := fun ⟨_, _, ha⟩ ↦ by
        have hm : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := mem_singleton.2 rfl
        rw [(pair_inj.1 ha).1] at hm; exact notMem_empty _ hm
      have h' : ∃ b' ∈ B, ZFSet.pair {∅} b.1 = ZFSet.pair {∅} b' := ⟨b.1, b.2, rfl⟩
      dsimp only; rw [dite_eq_right h]
      exact congrArg Sum.inr (Subtype.ext (pair_inj.1 h'.choose_spec.2).2.symm)
/-- Inverse evaluation of `zfCoprodEquiv` on `Sum.inl`. -/
@[simp] theorem zfCoprodEquiv_symm_apply_inl (A B : ZFSet.{u}) (a : A) :
    ((zfCoprodEquiv A B).symm (Sum.inl a) : ZFSet.{u}) = ZFSet.pair ∅ a.1 := by rfl
/-- Inverse evaluation of `zfCoprodEquiv` on `Sum.inr`. -/
@[simp] theorem zfCoprodEquiv_symm_apply_inr (A B : ZFSet.{u}) (b : B) :
    ((zfCoprodEquiv A B).symm (Sum.inr b) : ZFSet.{u}) = ZFSet.pair {∅} b.1 := by rfl
/-- Forward evaluation of `zfCoprodEquiv` on a left-tagged pair. -/
@[simp] theorem zfCoprodEquiv_apply_inl (A B : ZFSet.{u}) (a : A)
    {h : ZFSet.pair ∅ a.1 ∈ zfCoprod A B} :
    zfCoprodEquiv A B ⟨ZFSet.pair ∅ a.1, h⟩ = Sum.inl a := by
  exact ((zfCoprodEquiv A B).eq_symm_apply).1 rfl
/-- Forward evaluation of `zfCoprodEquiv` on a right-tagged pair. -/
@[simp] theorem zfCoprodEquiv_apply_inr (A B : ZFSet.{u}) (b : B)
    {h : ZFSet.pair {∅} b.1 ∈ zfCoprod A B} :
    zfCoprodEquiv A B ⟨ZFSet.pair {∅} b.1, h⟩ = Sum.inr b := by
  exact ((zfCoprodEquiv A B).eq_symm_apply).1 rfl

/-- Canonical bijection `zfQuot A r ≃ Quot r`. -/
noncomputable def zfQuotEquiv (A : ZFSet.{u}) (r : A → A → Prop) : zfQuot A r ≃ Quot r :=
  have hclass : ∀ {a₁ a₂ : A},
      (A.sep fun b ↦ ∃ hb : b ∈ A, Relation.EqvGen r a₁ ⟨b, hb⟩) =
        (A.sep fun b ↦ ∃ hb : b ∈ A, Relation.EqvGen r a₂ ⟨b, hb⟩) ↔
          Relation.EqvGen r a₁ a₂ := fun {a₁ a₂} ↦
    ⟨fun heq ↦ by
      have hm : a₁.1 ∈ A.sep fun b ↦ ∃ hb : b ∈ A, Relation.EqvGen r a₁ ⟨b, hb⟩ :=
        mem_sep.2 ⟨a₁.2, a₁.2, Relation.EqvGen.refl a₁⟩
      rw [heq, mem_sep] at hm; exact Relation.EqvGen.symm _ _ hm.2.2,
     fun hrel ↦ by
      ext b; simp only [mem_sep]; exact and_congr_right fun hb ↦
        ⟨fun ⟨_, hr⟩ ↦ ⟨hb, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hrel) hr⟩,
         fun ⟨_, hr⟩ ↦ ⟨hb, Relation.EqvGen.trans _ _ _ hrel hr⟩⟩⟩
  { toFun := fun c ↦ Quot.mk r (mem_zfQuot_iff.1 c.2).choose
    invFun := Quot.lift (fun a ↦ ⟨A.sep fun b ↦ ∃ hb : b ∈ A, Relation.EqvGen r a ⟨b, hb⟩,
        mem_zfQuot_iff.2 ⟨a, rfl⟩⟩)
      fun _ _ h ↦ Subtype.ext (hclass.2 (Relation.EqvGen.rel _ _ h))
    left_inv := fun c ↦ Subtype.ext (mem_zfQuot_iff.1 c.2).choose_spec
    right_inv := fun q ↦ Quot.inductionOn q fun a ↦
      Quot.eqvGen_sound (hclass.1 (mem_zfQuot_iff.1 (mem_zfQuot_iff.2 ⟨a, rfl⟩ :
        (A.sep fun b ↦ ∃ hb : b ∈ A, Relation.EqvGen r a ⟨b, hb⟩) ∈ zfQuot A r)).choose_spec) }
/-- Inverse evaluation of `zfQuotEquiv` as a ZFC equivalence class. -/
@[simp] theorem zfQuotEquiv_symm_apply (A : ZFSet.{u}) (r : A → A → Prop) (a : A) :
    ((zfQuotEquiv A r).symm (Quot.mk r a) : ZFSet.{u}) =
      A.sep fun b ↦ ∃ hb : b ∈ A, Relation.EqvGen r a ⟨b, hb⟩ := by rfl
/-- Forward evaluation of `zfQuotEquiv` on an equivalence class. -/
@[simp] theorem zfQuotEquiv_apply (A : ZFSet.{u}) (r : A → A → Prop) (a : A)
    {h : (A.sep fun b ↦ ∃ hb : b ∈ A, Relation.EqvGen r a ⟨b, hb⟩) ∈ zfQuot A r} :
    zfQuotEquiv A r ⟨A.sep fun b ↦ ∃ hb : b ∈ A, Relation.EqvGen r a ⟨b, hb⟩, h⟩ =
      Quot.mk r a := by
  exact ((zfQuotEquiv A r).eq_symm_apply).1 rfl

/-- Canonical bijection `zfCoequalizer R S p q ≃ Quot fun s₁ s₂ ↦ ∃ r : R, p r = s₁ ∧ q r = s₂`. -/
noncomputable def zfCoequalizerEquiv (R S : ZFSet.{u}) (p q : R → S) :
    zfCoequalizer R S p q ≃ Quot fun s₁ s₂ : S ↦ ∃ r : R, p r = s₁ ∧ q r = s₂ :=
  let e0 : zfCoequalizer R S p q ≃ zfQuot S (fun s₁ s₂ ↦ ∃ r : R, p r = s₁ ∧ q r = s₂) :=
    { toFun := fun c ↦ ⟨c.1, c.2⟩, invFun := fun c ↦ ⟨c.1, c.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  e0.trans (zfQuotEquiv S fun s₁ s₂ ↦ ∃ r : R, p r = s₁ ∧ q r = s₂)
/-- Inverse evaluation of `zfCoequalizerEquiv` as a ZFC equivalence class. -/
@[simp] theorem zfCoequalizerEquiv_symm_apply (R S : ZFSet.{u}) (p q : R → S) (s : S) :
    ((zfCoequalizerEquiv R S p q).symm (Quot.mk _ s) : ZFSet.{u}) =
      S.sep fun b ↦ ∃ hb : b ∈ S,
        Relation.EqvGen (fun s₁ s₂ ↦ ∃ r : R, p r = s₁ ∧ q r = s₂) s ⟨b, hb⟩ := by rfl
/-- Forward evaluation of `zfCoequalizerEquiv` on an equivalence class. -/
theorem zfCoequalizerEquiv_apply_class (R S : ZFSet.{u}) (p q : R → S) (s : S)
    {h : (S.sep fun b ↦ ∃ hb : b ∈ S,
      Relation.EqvGen (fun s₁ s₂ ↦ ∃ r : R, p r = s₁ ∧ q r = s₂) s ⟨b, hb⟩) ∈
        zfCoequalizer R S p q} :
    zfCoequalizerEquiv R S p q ⟨S.sep fun b ↦ ∃ hb : b ∈ S,
      Relation.EqvGen (fun s₁ s₂ ↦ ∃ r : R, p r = s₁ ∧ q r = s₂) s ⟨b, hb⟩, h⟩ = Quot.mk _ s := by
  exact ((zfCoequalizerEquiv R S p q).eq_symm_apply).1 rfl
/-- Forward evaluation of `zfCoequalizerEquiv` on an unfolded equivalence class. -/
@[simp] theorem zfCoequalizerEquiv_apply (R S : ZFSet.{u}) (p q : R → S) (s : S)
    {h : (S.sep fun b ↦ ∃ hb : b ∈ S, Relation.EqvGen
      (fun s₁ s₂ ↦ ∃ x : ZFSet.{u}, ∃ hx : x ∈ R, p ⟨x, hx⟩ = s₁ ∧ q ⟨x, hx⟩ = s₂)
      s ⟨b, hb⟩) ∈ zfCoequalizer R S p q} :
    zfCoequalizerEquiv R S p q ⟨S.sep fun b ↦ ∃ hb : b ∈ S, Relation.EqvGen
      (fun s₁ s₂ ↦ ∃ x : ZFSet.{u}, ∃ hx : x ∈ R, p ⟨x, hx⟩ = s₁ ∧ q ⟨x, hx⟩ = s₂)
      s ⟨b, hb⟩, h⟩ = Quot.mk _ s := by
  have heq : (S.sep fun b ↦ ∃ hb : b ∈ S, Relation.EqvGen
      (fun s₁ s₂ ↦ ∃ x : ZFSet.{u}, ∃ hx : x ∈ R, p ⟨x, hx⟩ = s₁ ∧ q ⟨x, hx⟩ = s₂) s ⟨b, hb⟩) =
      (S.sep fun b ↦ ∃ hb : b ∈ S,
        Relation.EqvGen (fun s₁ s₂ ↦ ∃ r : R, p r = s₁ ∧ q r = s₂) s ⟨b, hb⟩) := by
    simp only [Subtype.exists]
  exact ((zfCoequalizerEquiv R S p q).eq_symm_apply).1
    (Subtype.ext (heq.trans (zfCoequalizerEquiv_symm_apply R S p q s).symm))

/-- Canonical bijection `zfPullback A B C f g ≃ { p : A × B // f p.1 = g p.2 }`. -/
noncomputable def zfPullbackEquiv (A B C : ZFSet.{u}) (f : A → C) (g : B → C) :
    zfPullback A B C f g ≃ { p : A × B // f p.1 = g p.2 } where
  toFun x := ⟨zfProdEquiv A B ⟨x.1, sep_subset x.2⟩, by
    obtain ⟨a, b, hp, hfg⟩ := mem_zfPullback_iff.1 x.2
    obtain ⟨ha, hb⟩ := pair_inj.1 ((pair_zfProdEquiv_apply A B ⟨x.1, sep_subset x.2⟩).trans hp)
    rw [Subtype.ext ha, Subtype.ext hb]; exact hfg⟩
  invFun q := ⟨ZFSet.pair q.1.1.1 q.1.2.1, mem_zfPullback_iff.2 ⟨q.1.1, q.1.2, rfl, q.2⟩⟩
  left_inv x := Subtype.ext (pair_zfProdEquiv_apply A B ⟨x.1, sep_subset x.2⟩)
  right_inv q := Subtype.ext (zfProdEquiv_apply A B q.1.1 q.1.2)

/-- Canonical bijection
`zfPushout R A B f g ≃ Quot fun x y : A ⊕ B ↦ ∃ r : R, Sum.inl (f r) = x ∧ Sum.inr (g r) = y`. -/
noncomputable def zfPushoutEquiv (R A B : ZFSet.{u}) (f : R → A) (g : R → B) :
    zfPushout R A B f g ≃
      Quot fun x y : A ⊕ B ↦ ∃ r : R, Sum.inl (f r) = x ∧ Sum.inr (g r) = y :=
  let p : R → zfCoprod A B :=
    fun r ↦ ⟨ZFSet.pair ∅ (f r).1, mem_zfCoprod_iff.2 (Or.inl ⟨_, (f r).2, rfl⟩)⟩
  let q : R → zfCoprod A B :=
    fun r ↦ ⟨ZFSet.pair {∅} (g r).1, mem_zfCoprod_iff.2 (Or.inr ⟨_, (g r).2, rfl⟩)⟩
  let rS := fun s₁ s₂ : zfCoprod A B ↦ ∃ r : R, p r = s₁ ∧ q r = s₂
  let rT := fun x y : A ⊕ B ↦ ∃ r : R, Sum.inl (f r) = x ∧ Sum.inr (g r) = y
  let eSum := zfCoprodEquiv A B
  let e1 : zfPushout R A B f g ≃ zfCoequalizer R (zfCoprod A B) p q :=
    { toFun := fun c ↦ ⟨c.1, c.2⟩, invFun := fun c ↦ ⟨c.1, c.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let e3 : Quot rS ≃ Quot rT :=
    { toFun := Quot.lift (fun s ↦ Quot.mk rT (eSum s))
        (fun _ _ ⟨r, h1, h2⟩ ↦ Quot.sound ⟨r, h1 ▸ (zfCoprodEquiv_apply_inl A B (f r)).symm,
          h2 ▸ (zfCoprodEquiv_apply_inr A B (g r)).symm⟩)
      invFun := Quot.lift (fun x ↦ Quot.mk rS (eSum.symm x))
        (fun _ _ ⟨r, h1, h2⟩ ↦ Quot.sound
          ⟨r, Subtype.ext (h1 ▸ (zfCoprodEquiv_symm_apply_inl A B (f r)).symm),
            Subtype.ext (h2 ▸ (zfCoprodEquiv_symm_apply_inr A B (g r)).symm)⟩)
      left_inv := fun z ↦ Quot.inductionOn z fun s ↦ congrArg (Quot.mk rS) (eSum.symm_apply_apply s)
      right_inv := fun z ↦ Quot.inductionOn z fun x ↦ congrArg (Quot.mk rT)
        (eSum.apply_symm_apply x) }
  e1.trans ((zfCoequalizerEquiv R (zfCoprod A B) p q).trans e3)

/-- Ordinal rank bound `(ZFSet.pair x y).rank ≤ o + 1` whenever `x.rank < o` and `y.rank < o`. -/
theorem rank_pair_le_of_lt {x y : ZFSet.{u}} {o : Ordinal.{u}}
    (hx : x.rank < o) (hy : y.rank < o) : (ZFSet.pair x y).rank ≤ o + 1 := by
  have h1 : ({x} : ZFSet.{u}).rank ≤ o := by rw [rank_singleton, Order.succ_le_iff]; exact hx
  have h2 : ({x, y} : ZFSet.{u}).rank ≤ o := by
    rw [rank_pair]; exact max_le (Order.succ_le_of_lt hx) (Order.succ_le_of_lt hy)
  rw [ZFSet.pair, rank_pair, ← Order.succ_eq_add_one]
  exact max_le (Order.succ_le_succ h1) (Order.succ_le_succ h2)

/-- Cardinality of the ZFC Cartesian product `ZFSet.prod A B`. -/
theorem card_zfProd (A B : ZFSet.{u}) : (ZFSet.prod A B).card = A.card * B.card :=
  Cardinal.lift_injective.{u + 1, u} (by
    rw [← cardinalMk_coe_sort, Cardinal.mk_congr (zfProdEquiv A B), Cardinal.mk_prod,
      Cardinal.lift_id, Cardinal.lift_id, cardinalMk_coe_sort, cardinalMk_coe_sort,
      Cardinal.lift_mul])
private lemma rank_zfProd_le_add_two (A B : ZFSet.{u}) :
    (ZFSet.prod A B).rank ≤ max A.rank B.rank + 2 := by
  let m : Ordinal.{u} := max A.rank B.rank
  rw [rank_le_iff]; intro z hz; obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.1 hz
  exact (rank_pair_le_of_lt ((rank_lt_of_mem ha).trans_le (le_max_left _ _))
    ((rank_lt_of_mem hb).trans_le (le_max_right _ _))).trans_lt
      ((add_lt_add_iff_left m).2 (mod_cast (by decide : 1 < 2)))
/-- Sharp ordinal rank bound for `ZFSet.prod A B`. -/
theorem rank_zfProd_le (A B : ZFSet.{u}) :
    (ZFSet.prod A B).rank ≤ max A.rank B.rank + Ordinal.omega0 :=
  (rank_zfProd_le_add_two A B).trans (by gcongr; exact (Ordinal.natCast_lt_omega0 2).le)

/-- Cardinality bound for `zfEqualizer A B f g`. -/
theorem card_zfEqualizer_le (A B : ZFSet.{u}) (f g : A → B) :
    (zfEqualizer A B f g).card ≤ A.card := zfEqualizer_def A B f g ▸ card_mono sep_subset
/-- Rank bound for `zfEqualizer A B f g`. -/
theorem rank_zfEqualizer_le (A B : ZFSet.{u}) (f g : A → B) :
    (zfEqualizer A B f g).rank ≤ A.rank := zfEqualizer_def A B f g ▸ rank_mono sep_subset

/-- Cardinality of `zfCoprod A B`. -/
@[simp] theorem card_zfCoprod (A B : ZFSet.{u}) : (zfCoprod A B).card = A.card + B.card :=
  Cardinal.lift_injective.{u + 1, u} (by
    rw [← cardinalMk_coe_sort, Cardinal.mk_congr (zfCoprodEquiv A B), Cardinal.mk_sum,
      Cardinal.lift_id, Cardinal.lift_id, cardinalMk_coe_sort, cardinalMk_coe_sort,
      Cardinal.lift_add])
private lemma rank_zfCoprod_le_add_four (A B : ZFSet.{u}) :
    (zfCoprod A B).rank ≤ max A.rank B.rank + 4 := by
  have h1 : ({(∅ : ZFSet.{u})} : ZFSet.{u}).rank = 1 := by
    rw [rank_singleton, rank_empty, Order.succ_eq_add_one, zero_add]
  have h2 : ({{(∅ : ZFSet.{u})}} : ZFSet.{u}).rank = 2 := by
    rw [rank_singleton, h1, Order.succ_eq_add_one, one_add_one_eq_two]
  have h12 : (1 : Ordinal.{u}) + 2 = 3 := by norm_cast
  have h22 : (2 : Ordinal.{u}) + 2 = 4 := by norm_cast
  have hA : (ZFSet.prod {∅} A).rank ≤ max 1 A.rank + 2 := by
    simpa [h1] using rank_zfProd_le_add_two {∅} A
  have hB : (ZFSet.prod {{∅}} B).rank ≤ max 2 B.rank + 2 := by
    simpa [h2] using rank_zfProd_le_add_two {{∅}} B
  rw [zfCoprod_def, rank_union]
  refine max_le ?_ ?_
  · calc (ZFSet.prod {∅} A).rank ≤ max 1 A.rank + 2 := hA
      _ ≤ (max A.rank B.rank + 1) + 2 := by
          gcongr; exact max_le (le_add_of_nonneg_left zero_le) ((le_max_left _ _).trans le_self_add)
      _ = max A.rank B.rank + 3 := by rw [add_assoc, h12]
      _ ≤ max A.rank B.rank + 4 := by gcongr; exact mod_cast (by decide : 3 ≤ 4)
  · calc (ZFSet.prod {{∅}} B).rank ≤ max 2 B.rank + 2 := hB
      _ ≤ (max A.rank B.rank + 2) + 2 := by
          gcongr; exact max_le (le_add_of_nonneg_left zero_le)
            ((le_max_right _ _).trans le_self_add)
      _ = max A.rank B.rank + 4 := by rw [add_assoc, h22]
/-- Sharp ordinal rank bound for `zfCoprod A B`. -/
theorem rank_zfCoprod_le (A B : ZFSet.{u}) :
    (zfCoprod A B).rank ≤ max A.rank B.rank + Ordinal.omega0 :=
  (rank_zfCoprod_le_add_four A B).trans (by gcongr; exact (Ordinal.natCast_lt_omega0 4).le)

/-- Ordinal rank bound `(zfQuot A r).rank ≤ A.rank + 1`. -/
theorem rank_zfQuot_le (A : ZFSet.{u}) (r : A → A → Prop) : (zfQuot A r).rank ≤ A.rank + 1 := by
  have hsub : zfQuot A r ⊆ powerset A := fun c hc ↦
    let ⟨_, ha⟩ := mem_zfQuot_iff.1 hc; mem_powerset.2 (ha ▸ sep_subset)
  exact (rank_mono hsub).trans (by rw [rank_powerset, Order.succ_eq_add_one])
/-- Cardinality bound `(zfQuot A r).card ≤ A.card`. -/
theorem card_zfQuot_le (A : ZFSet.{u}) (r : A → A → Prop) : (zfQuot A r).card ≤ A.card := by
  let g : Shrink.{u} A → ZFSet.{u} := fun s ↦
    A.sep fun b ↦ ∃ hb : b ∈ A, Relation.EqvGen r ((equivShrink.{u} A).symm s) ⟨b, hb⟩
  have h_eq : zfQuot A r = ZFSet.range g := by
    ext c; simp only [mem_zfQuot_iff, mem_range, g]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨equivShrink.{u} A a, by simpa using ha⟩,
      fun ⟨s, hs⟩ ↦ ⟨(equivShrink.{u} A).symm s, hs⟩⟩
  rw [h_eq]; simpa [card] using Cardinal.lift_le.1 (lift_card_range_le.{u, u} (f := g))

/-- Cardinality bound `(zfCoequalizer R S p q).card ≤ S.card`. -/
theorem card_zfCoequalizer_le (R S : ZFSet.{u}) (p q : R → S) :
    (zfCoequalizer R S p q).card ≤ S.card := zfCoequalizer_def R S p q ▸ card_zfQuot_le S _
/-- Sharp ordinal rank bound `(zfCoequalizer R S p q).rank ≤ S.rank + 1`. -/
theorem rank_zfCoequalizer_le (R S : ZFSet.{u}) (p q : R → S) :
    (zfCoequalizer R S p q).rank ≤ S.rank + 1 := zfCoequalizer_def R S p q ▸ rank_zfQuot_le S _
/-- Rank bound `(zfCoequalizer R S p q).rank ≤ S.rank + Ordinal.omega0`. -/
theorem rank_zfCoequalizer_le_add_omega (R S : ZFSet.{u}) (p q : R → S) :
    (zfCoequalizer R S p q).rank ≤ S.rank + Ordinal.omega0 :=
  (rank_zfCoequalizer_le R S p q).trans (by gcongr; exact Order.one_le_iff_pos.2 Ordinal.omega0_pos)

/-- Sharp ordinal rank bound for `zfPullback A B C f g`. -/
theorem rank_zfPullback_le (A B C : ZFSet.{u}) (f : A → C) (g : B → C) :
    (zfPullback A B C f g).rank ≤ max A.rank B.rank + Ordinal.omega0 :=
  (zfPullback_def A B C f g ▸ rank_mono sep_subset).trans (rank_zfProd_le A B)
/-- Sharp ordinal rank bound for `zfPushout R A B f g`. -/
theorem rank_zfPushout_le (R A B : ZFSet.{u}) (f : R → A) (g : R → B) :
    (zfPushout R A B f g).rank ≤ max A.rank B.rank + Ordinal.omega0 := by
  have h41 : (4 : Ordinal.{u}) + 1 = 5 := by norm_cast
  calc (zfPushout R A B f g).rank
      ≤ (zfCoprod A B).rank + 1 := rank_zfCoequalizer_le _ _ _ _
    _ ≤ (max A.rank B.rank + 4) + 1 := by gcongr; exact rank_zfCoprod_le_add_four A B
    _ = max A.rank B.rank + 5 := by rw [add_assoc, h41]
    _ ≤ max A.rank B.rank + Ordinal.omega0 := by gcongr; exact (Ordinal.natCast_lt_omega0 5).le

/-- Every Grothendieck universe containing `A` and `B` contains `ZFSet.prod A B`. -/
theorem zfProd_mem_of_isGrothendieckUniverse {U : ZFSet.{u}} [IsGrothendieckUniverse U]
    {A B : ZFSet.{u}} (hA : A ∈ U) (hB : B ∈ U) : ZFSet.prod A B ∈ U :=
  IsGrothendieckUniverse.prod_mem hA hB
/-- Every Grothendieck universe containing `A` contains `zfEqualizer A B f g`. -/
theorem zfEqualizer_mem_of_isGrothendieckUniverse {U : ZFSet.{u}} [IsGrothendieckUniverse U]
    {A B : ZFSet.{u}} (hA : A ∈ U) (f g : A → B) : zfEqualizer A B f g ∈ U :=
  zfEqualizer_def A B f g ▸ IsGrothendieckUniverse.sep_mem _ hA
/-- Every Grothendieck universe containing `A` and `B` contains `zfCoprod A B`. -/
theorem zfCoprod_mem_of_isGrothendieckUniverse {U : ZFSet.{u}} [IsGrothendieckUniverse U]
    {A B : ZFSet.{u}} (hA : A ∈ U) (hB : B ∈ U) : zfCoprod A B ∈ U :=
  have h1 : ({(∅ : ZFSet.{u})} : ZFSet.{u}) ∈ U :=
    IsGrothendieckUniverse.singleton_mem (IsGrothendieckUniverse.empty_mem_of_nonempty ⟨A, hA⟩)
  zfCoprod_def A B ▸ IsGrothendieckUniverse.union_mem (IsGrothendieckUniverse.prod_mem h1 hA)
    (IsGrothendieckUniverse.prod_mem (IsGrothendieckUniverse.singleton_mem h1) hB)
/-- Every Grothendieck universe containing `A` contains `zfQuot A r`. -/
theorem zfQuot_mem_of_isGrothendieckUniverse {U : ZFSet.{u}} [IsGrothendieckUniverse U]
    {A : ZFSet.{u}} (hA : A ∈ U) (r : A → A → Prop) : zfQuot A r ∈ U :=
  IsGrothendieckUniverse.mem_of_subset
    (fun _ hc ↦ let ⟨_, ha⟩ := mem_zfQuot_iff.1 hc; mem_powerset.2 (ha ▸ sep_subset))
    (IsGrothendieckUniverse.powerset_mem hA)
/-- Every Grothendieck universe containing `S` contains `zfCoequalizer R S p q`. -/
theorem zfCoequalizer_mem_of_isGrothendieckUniverse {U : ZFSet.{u}} [IsGrothendieckUniverse U]
    {R S : ZFSet.{u}} (hS : S ∈ U) (p q : R → S) : zfCoequalizer R S p q ∈ U :=
  zfCoequalizer_def R S p q ▸ zfQuot_mem_of_isGrothendieckUniverse hS _
/-- Every Grothendieck universe containing `A` and `B` contains `zfPullback A B C f g`. -/
theorem zfPullback_mem_of_isGrothendieckUniverse {U : ZFSet.{u}} [IsGrothendieckUniverse U]
    {A B C : ZFSet.{u}} (hA : A ∈ U) (hB : B ∈ U) (f : A → C) (g : B → C) :
    zfPullback A B C f g ∈ U :=
  zfPullback_def A B C f g ▸
    IsGrothendieckUniverse.sep_mem _ (IsGrothendieckUniverse.prod_mem hA hB)
/-- Every Grothendieck universe containing `A` and `B` contains `zfPushout R A B f g`. -/
theorem zfPushout_mem_of_isGrothendieckUniverse {U : ZFSet.{u}} [IsGrothendieckUniverse U]
    {R A B : ZFSet.{u}} (hA : A ∈ U) (hB : B ∈ U) (f : R → A) (g : R → B) :
    zfPushout R A B f g ∈ U := by
  rw [zfPushout_def]
  exact zfCoequalizer_mem_of_isGrothendieckUniverse
    (zfCoprod_mem_of_isGrothendieckUniverse hA hB) _ _

/-- Counterexample to Lemma 0.22(C) (`GF1__1_.tex:1508`): the literal raw relation
`fun s₁ s₂ ↦ ∃ r : R, p r = s₁ ∧ q r = s₂` is not in general an equivalence relation (it can
fail reflexivity, symmetry, and transitivity on concrete `ZFSet` maps), justifying the
`Relation.EqvGen` equivalence closure in `zfCoequalizer`. -/
theorem rawCoequalizerRel_not_equivalence_counterexamples :
    (∃ (R S : ZFSet.{u}) (p q : R → S),
      (¬ ∀ s : S, ∃ r : R, p r = s ∧ q r = s) ∧
      (¬ ∀ s₁ s₂ : S, (∃ r : R, p r = s₁ ∧ q r = s₂) →
        ∃ r : R, p r = s₂ ∧ q r = s₁)) ∧
    (∃ (R S : ZFSet.{u}) (p q : R → S),
      ¬ ∀ s₁ s₂ s₃ : S,
        (∃ r : R, p r = s₁ ∧ q r = s₂) →
        (∃ r : R, p r = s₂ ∧ q r = s₃) →
        (∃ r : R, p r = s₁ ∧ q r = s₃)) := by
  have h01 : (∅ : ZFSet.{u}) ≠ ({∅} : ZFSet.{u}) := fun h ↦ by
    have hm : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := mem_singleton.2 rfl
    rw [← h] at hm
    exact notMem_empty ∅ hm
  have h12 : ({∅} : ZFSet.{u}) ≠ ({{∅}} : ZFSet.{u}) := fun h ↦ by
    have hm : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := mem_singleton.2 rfl
    rw [h, mem_singleton] at hm
    exact h01 hm
  constructor
  · refine ⟨zfStar.{u}, zfBool.{u},
      (fun _ ↦ ⟨∅, mem_zfBool_iff.2 (Or.inl rfl)⟩),
      (fun _ ↦ ⟨{∅}, mem_zfBool_iff.2 (Or.inr rfl)⟩), ?_, ?_⟩
    · intro href
      obtain ⟨_, _, hq⟩ := href ⟨∅, mem_zfBool_iff.2 (Or.inl rfl)⟩
      exact h01 (Subtype.ext_iff.1 hq).symm
    · intro hsym
      have hfwd : ∃ r : zfStar.{u},
          (⟨∅, mem_zfBool_iff.2 (Or.inl rfl)⟩ : zfBool.{u}) =
            ⟨∅, mem_zfBool_iff.2 (Or.inl rfl)⟩ ∧
          (⟨{∅}, mem_zfBool_iff.2 (Or.inr rfl)⟩ : zfBool.{u}) =
            ⟨{∅}, mem_zfBool_iff.2 (Or.inr rfl)⟩ :=
        ⟨⟨∅, mem_zfStar_iff.2 rfl⟩, rfl, rfl⟩
      obtain ⟨_, hp, _⟩ := hsym _ _ hfwd
      exact h01 (Subtype.ext_iff.1 hp)
  · let S : ZFSet.{u} := ({∅, {∅}, {{∅}}} : ZFSet.{u})
    have hs0 : (∅ : ZFSet.{u}) ∈ S := by simp [S]
    have hs1 : ({∅} : ZFSet.{u}) ∈ S := by simp [S]
    have hs2 : ({{∅}} : ZFSet.{u}) ∈ S := by simp [S]
    let p : zfBool.{u} → S := fun r ↦
      @ite _ (r.1 = ∅) (Classical.dec _) ⟨∅, hs0⟩ ⟨{∅}, hs1⟩
    let q : zfBool.{u} → S := fun r ↦
      @ite _ (r.1 = ∅) (Classical.dec _) ⟨{∅}, hs1⟩ ⟨{{∅}}, hs2⟩
    refine ⟨zfBool.{u}, S, p, q, ?_⟩
    intro htrans
    have hstep1 : ∃ r : zfBool.{u}, p r = ⟨∅, hs0⟩ ∧ q r = ⟨{∅}, hs1⟩ :=
      ⟨⟨∅, mem_zfBool_iff.2 (Or.inl rfl)⟩, by simp [p], by simp [q]⟩
    have hstep2 : ∃ r : zfBool.{u}, p r = ⟨{∅}, hs1⟩ ∧ q r = ⟨{{∅}}, hs2⟩ :=
      ⟨⟨{∅}, mem_zfBool_iff.2 (Or.inr rfl)⟩, by simp [p, h01.symm], by simp [q, h01.symm]⟩
    have h13 : ∃ r : zfBool.{u}, p r = ⟨∅, hs0⟩ ∧ q r = ⟨{{∅}}, hs2⟩ :=
      htrans ⟨∅, hs0⟩ ⟨{∅}, hs1⟩ ⟨{{∅}}, hs2⟩ hstep1 hstep2
    obtain ⟨r, hp, hq⟩ := h13
    by_cases hr : r.1 = ∅
    · simp only [q, hr, ↓reduceIte, Subtype.mk.injEq] at hq
      exact h12 hq
    · simp only [p, hr, ↓reduceIte, Subtype.mk.injEq] at hp
      exact h01 hp.symm

end FiniteLimitsAndColimits

end Papers.arxiv_2506_21653

end
