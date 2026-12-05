module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hangyang Meng, Yuting Yang, "Connectivity
   of $p$-subgroup posets with irreducible characters", arXiv:2512.22410,
   https://arxiv.org/abs/2512.22410. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Order.SetNotation
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Order

import Mathlib.Data.Fintype.BigOperators

/-!
# Poset Connectivity and the $p$-Subgroup Poset $\mathcal{S}_{p,e}(G)$

This module defines poset connected components, the lower-set Alexandroff topology, homotopy
equivalence of posets, the $p$-subgroup poset $\mathcal{S}_{p,e}(G)$, right conjugation on
$\pi_0 \mathcal{S}_{p,e}(G)$, and strongly $p^k$-embedded subgroups from Sections 1–3 of
Hangyang Meng and Yuting Yang, *Connectivity of $p$-subgroup posets with irreducible characters*
(`arXiv:2512.22410`).

## Main declarations

* `posetCompRel`, `PosetPiZero`, `PosetConnected`, `PosetDisconnected`
* `posetPiZeroMap`, `posetPiZeroOrderIso`, `posetCompRel_fiber_iff`
* `piZeroSigmaFiberEquiv`, `piZero_card_eq_finsum_fiber`, `piZero_card_eq_sum_fiber`,
  `piZero_card_le_of_surjective`
* `PosetLower`, `monotone_iff_continuous_posetLower`, `PosetHomotopic`, `PosetHomotopyEquiv`,
  `PosetHomotopyEquiv.card_piZero_eq`, `posetPiZeroEquivOfDiscrete`
* `conjSubgroup`, `mem_normalizer_iff_conjSubgroup_eq`, `S_pe`, `S_p`, `S_pe.conj`,
  `S_pe.piZeroConjRight`, `S_pe.stab`, `S_pe.exists_sylow_in_component`,
  `S_pe.piZeroConjRight_transitive`, `IsStronglyPEmbedded`, `sPeOrderIsoOfMulEquiv`

## Source correspondence

* Section 1 & Section 2:
  * `\mathcal{S}_{p,e}(G)`, `\mathcal{S}_p(G)`: `S_pe`, `S_p`.
  * `\pi_0(X)`, connected and disconnected posets: `PosetPiZero`, `PosetConnected`,
    `PosetDisconnected`.
  * Strongly $p^e$-embedded subgroup: `IsStronglyPEmbedded`.
  * Lemma 5: `piZeroSigmaFiberEquiv`, `piZero_card_eq_sum_fiber`,
    `piZero_card_le_of_surjective`.
* Section 3:
  * Intrinsic lower-set topology and homotopy equivalence of posets: `PosetLower`,
    `monotone_iff_continuous_posetLower`, `PosetHomotopyEquiv`,
    `PosetHomotopyEquiv.card_piZero_eq`.
-/

public section

namespace Papers.arxiv_2512_22410

/-! ### 1. Poset Connected Components, Fiber Decomposition, and Lower-Set Topology -/

section PosetConnectivity

/-- Two elements of a preorder lie in the same connected component if they are joined by a finite
fence of comparable elements (`x_i ≤ x_{i+1}` or `x_{i+1} ≤ x_i`). -/
def posetCompRel (X : Type*) [Preorder X] : X → X → Prop :=
  Relation.EqvGen (fun x y : X => x ≤ y)

/-- Setoid of poset connected components. -/
def posetCompSetoid (X : Type*) [Preorder X] : Setoid X :=
  Relation.EqvGen.setoid (fun x y : X => x ≤ y)

/-- The set `π₀(X)` of connected components of a preorder `X`. -/
abbrev PosetPiZero (X : Type*) [Preorder X] : Type _ :=
  Quotient (posetCompSetoid X)

/-- A preorder is connected if it has a unique connected component (`|π₀(X)| = 1`). -/
def PosetConnected (X : Type*) [Preorder X] : Prop :=
  Nat.card (PosetPiZero X) = 1

/-- A preorder is disconnected if it has more than one connected component (`|π₀(X)| > 1`). -/
def PosetDisconnected (X : Type*) [Preorder X] : Prop :=
  1 < Nat.card (PosetPiZero X)

theorem posetCompRel_def (X : Type*) [Preorder X] :
    posetCompRel X = Relation.EqvGen (fun x y : X => x ≤ y) := by
  rfl

theorem posetConnected_def (X : Type*) [Preorder X] :
    PosetConnected X = (Nat.card (PosetPiZero X) = 1) := by
  rfl

theorem posetDisconnected_def (X : Type*) [Preorder X] :
    PosetDisconnected X = (1 < Nat.card (PosetPiZero X)) := by
  rfl

theorem posetCompRel_refl {X : Type*} [Preorder X] (x : X) : posetCompRel X x x :=
  Relation.EqvGen.refl x

theorem posetCompRel_of_le {X : Type*} [Preorder X] {x y : X} (h : x ≤ y) :
    posetCompRel X x y :=
  Relation.EqvGen.rel x y h

theorem posetCompRel_symm {X : Type*} [Preorder X] {x y : X} (h : posetCompRel X x y) :
    posetCompRel X y x :=
  Relation.EqvGen.symm x y h

theorem posetCompRel_trans {X : Type*} [Preorder X] {x y z : X}
    (h1 : posetCompRel X x y) (h2 : posetCompRel X y z) : posetCompRel X x z :=
  Relation.EqvGen.trans x y z h1 h2

/-- Induction principle for the poset connectedness relation `posetCompRel`. -/
theorem posetCompRel_ind {X : Type*} [Preorder X] {P : X → X → Prop}
    (hrel : ∀ x y, x ≤ y → P x y)
    (hrefl : ∀ x, P x x)
    (hsymm : ∀ x y, P x y → P y x)
    (htrans : ∀ x y z, P x y → P y z → P x z)
    {x y : X} (h : posetCompRel X x y) : P x y := by
  induction h with
  | rel a b hab => exact hrel a b hab
  | refl a => exact hrefl a
  | symm a b _ ih => exact hsymm a b ih
  | trans a b c _ _ ih1 ih2 => exact htrans a b c ih1 ih2

theorem posetCompRel_iff_quotient_eq {X : Type*} [Preorder X] {x y : X} :
    posetCompRel X x y ↔ (⟦x⟧ : PosetPiZero X) = ⟦y⟧ := by
  exact (@Quotient.eq'' X (posetCompSetoid X) x y).symm

/-- `PosetConnected X` is equivalent to `Nonempty X ∧ ∀ x y : X, posetCompRel X x y`. -/
theorem posetConnected_iff {X : Type*} [Preorder X] :
    PosetConnected X ↔ Nonempty X ∧ ∀ x y : X, posetCompRel X x y := by
  rw [posetConnected_def, Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨hsub, hne⟩
    obtain ⟨c⟩ := hne
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    exact ⟨⟨x⟩, fun a b => posetCompRel_iff_quotient_eq.mpr (Subsingleton.elim _ _)⟩
  · rintro ⟨⟨x⟩, hall⟩
    refine ⟨⟨fun a b => ?_⟩, ⟨⟦x⟧⟩⟩
    obtain ⟨a', rfl⟩ := Quotient.exists_rep a
    obtain ⟨b', rfl⟩ := Quotient.exists_rep b
    exact posetCompRel_iff_quotient_eq.mp (hall a' b')

/-- A monotone map between preorders descends to `PosetPiZero`. -/
def posetPiZeroMap {X Y : Type*} [Preorder X] [Preorder Y] {f : X → Y} (hf : Monotone f) :
    PosetPiZero X → PosetPiZero Y :=
  Quotient.map' f fun _ _ h =>
    posetCompRel_ind (fun _ _ hab => posetCompRel_of_le (hf hab))
      (fun a => posetCompRel_refl (f a))
      (fun _ _ ih => posetCompRel_symm ih)
      (fun _ _ _ ih1 ih2 => posetCompRel_trans ih1 ih2) h

@[simp]
theorem posetPiZeroMap_mk {X Y : Type*} [Preorder X] [Preorder Y] {f : X → Y}
    (hf : Monotone f) (x : X) :
    posetPiZeroMap hf ⟦x⟧ = ⟦f x⟧ := by
  rfl

/-- An order isomorphism induces a bijection on `PosetPiZero`. -/
def posetPiZeroOrderIso {X Y : Type*} [Preorder X] [Preorder Y] (e : X ≃o Y) :
    PosetPiZero X ≃ PosetPiZero Y where
  toFun := posetPiZeroMap e.monotone
  invFun := posetPiZeroMap e.symm.monotone
  left_inv c := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    simp
  right_inv c := by
    obtain ⟨y, rfl⟩ := Quotient.exists_rep c
    simp

/-- Two elements in the same fiber of `posetPiZeroMap hf` are connected in the fiber subposet
if and only if they are connected in `X`. -/
theorem posetCompRel_fiber_iff {X Y : Type*} [Preorder X] [Preorder Y] {f : X → Y}
    (hf : Monotone f) (C : PosetPiZero Y) (a b : {x : X // (⟦f x⟧ : PosetPiZero Y) = C}) :
    posetCompRel {x : X // (⟦f x⟧ : PosetPiZero Y) = C} a b ↔ posetCompRel X a.1 b.1 := by
  constructor
  · intro h
    induction h with
    | rel u v huv => exact posetCompRel_of_le huv
    | refl u => exact posetCompRel_refl u.1
    | symm u v _ ih => exact posetCompRel_symm ih
    | trans u v w _ _ ih1 ih2 => exact posetCompRel_trans ih1 ih2
  · intro h
    suffices ∀ x y : X, posetCompRel X x y →
        ∀ (hx : (⟦f x⟧ : PosetPiZero Y) = C) (hy : (⟦f y⟧ : PosetPiZero Y) = C),
          posetCompRel {x : X // (⟦f x⟧ : PosetPiZero Y) = C} ⟨x, hx⟩ ⟨y, hy⟩ from
      this a.1 b.1 h a.2 b.2
    intro x y hxy
    induction hxy with
    | rel u v huv =>
      intro hu hv
      exact posetCompRel_of_le huv
    | refl u =>
      intro hu hv
      exact posetCompRel_refl _
    | symm u v _ ih =>
      intro hu hv
      exact posetCompRel_symm (ih hv hu)
    | trans u v w huv _ ih1 ih2 =>
      intro hu hw
      have hv : (⟦f v⟧ : PosetPiZero Y) = C := by
        have h1 : posetPiZeroMap hf ⟦u⟧ = posetPiZeroMap hf ⟦v⟧ :=
          congrArg (posetPiZeroMap hf) (Quotient.sound huv)
        simpa [hu] using h1.symm
      exact posetCompRel_trans (ih1 hu hv) (ih2 hv hw)

private theorem sigma_eq_of_eq_of_eq {α : Type*} {β : α → Type*} {a₁ a₂ : α}
    (h : a₁ = a₂) {b₁ : β a₁} {b₂ : β a₂} (hb : h ▸ b₁ = b₂) :
    (⟨a₁, b₁⟩ : Σ a, β a) = ⟨a₂, b₂⟩ := by
  subst h
  subst hb
  rfl

private theorem mk_fiber_eq {X Y : Type*} [Preorder X] [Preorder Y] {f : X → Y}
    (hf : Monotone f) {a b : X} (hab : posetCompRel X a b) :
    (⟨⟦f a⟧, (⟦⟨a, rfl⟩⟧ : PosetPiZero {x : X // (⟦f x⟧ : PosetPiZero Y) = ⟦f a⟧})⟩ :
      Σ C : PosetPiZero Y, PosetPiZero {x : X // (⟦f x⟧ : PosetPiZero Y) = C}) =
    ⟨⟦f b⟧, ⟦⟨b, rfl⟩⟧⟩ := by
  have hC : (⟦f a⟧ : PosetPiZero Y) = ⟦f b⟧ :=
    congrArg (posetPiZeroMap hf) (Quotient.sound hab)
  refine sigma_eq_of_eq_of_eq hC ?_
  have hrec : ∀ {C₁ C₂ : PosetPiZero Y} (h : C₁ = C₂) (x : X) (hx : (⟦f x⟧ : PosetPiZero Y) = C₁),
      h ▸ (⟦⟨x, hx⟩⟧ : PosetPiZero {z : X // (⟦f z⟧ : PosetPiZero Y) = C₁}) =
      (⟦⟨x, hx.trans h⟩⟧ : PosetPiZero {z : X // (⟦f z⟧ : PosetPiZero Y) = C₂}) := by
    rintro C _ rfl x hx
    rfl
  rw [hrec hC a rfl]
  exact Quotient.sound ((posetCompRel_fiber_iff hf ⟦f b⟧ ⟨a, hC⟩ ⟨b, rfl⟩).mpr hab)

/-- Decomposition of `π₀(X)` into the disjoint union of `π₀(f⁻¹(C))` over `C ∈ π₀(Y)` for any
monotone map `f : X → Y`. -/
noncomputable def piZeroSigmaFiberEquiv {X Y : Type*} [Preorder X] [Preorder Y] {f : X → Y}
    (hf : Monotone f) :
    PosetPiZero X ≃ Σ C : PosetPiZero Y, PosetPiZero {x : X // (⟦f x⟧ : PosetPiZero Y) = C} where
  toFun := Quotient.lift
    (fun x => ⟨⟦f x⟧, ⟦⟨x, rfl⟩⟧⟩)
    (fun _ _ hab => mk_fiber_eq hf hab)
  invFun p := Quotient.lift
    (fun x : {x : X // (⟦f x⟧ : PosetPiZero Y) = p.1} => (⟦x.1⟧ : PosetPiZero X))
    (fun a b hab => Quotient.sound ((posetCompRel_fiber_iff hf p.1 a b).mp hab))
    p.2
  left_inv c := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    rfl
  right_inv p := by
    obtain ⟨C, c⟩ := p
    obtain ⟨⟨x, hx⟩, rfl⟩ := Quotient.exists_rep c
    subst hx
    rfl

/-- Cardinality decomposition `|π₀(X)| = ∑ᶠ C : π₀(Y), |π₀(f⁻¹(C))|` for a monotone map
between finite preorders. -/
theorem piZero_card_eq_finsum_fiber {X Y : Type*} [Preorder X] [Preorder Y] [Finite X] [Finite Y]
    {f : X → Y} (hf : Monotone f) :
    Nat.card (PosetPiZero X) =
      ∑ᶠ C : PosetPiZero Y, Nat.card (PosetPiZero {x : X // (⟦f x⟧ : PosetPiZero Y) = C}) := by
  have : Finite (PosetPiZero Y) := Quotient.finite _
  let _ := Fintype.ofFinite (PosetPiZero Y)
  rw [Nat.card_congr (piZeroSigmaFiberEquiv hf), Nat.card_sigma, finsum_eq_sum_of_fintype]

/-- Finite-sum form `|π₀(X)| = ∑ C : π₀(Y), |π₀(f⁻¹(C))|` for a monotone map between finite
preorders. -/
theorem piZero_card_eq_sum_fiber {X Y : Type*} [Preorder X] [Preorder Y] [Finite X] [Finite Y]
    [Fintype (PosetPiZero Y)] {f : X → Y} (hf : Monotone f) :
    Nat.card (PosetPiZero X) =
      ∑ C : PosetPiZero Y, Nat.card (PosetPiZero {x : X // (⟦f x⟧ : PosetPiZero Y) = C}) := by
  rw [piZero_card_eq_finsum_fiber hf, finsum_eq_sum_of_fintype]

/-- A surjective monotone map between preorders satisfies `|π₀(Y)| ≤ |π₀(X)|`. -/
theorem piZero_card_le_of_surjective {X Y : Type*} [Preorder X] [Preorder Y] [Finite X]
    {f : X → Y} (hf : Monotone f) (hsurj : Function.Surjective f) :
    Nat.card (PosetPiZero Y) ≤ Nat.card (PosetPiZero X) := by
  refine Nat.card_le_card_of_surjective (posetPiZeroMap hf) fun C => ?_
  obtain ⟨y, rfl⟩ := Quotient.exists_rep C
  obtain ⟨x, rfl⟩ := hsurj y
  exact ⟨⟦x⟧, rfl⟩

/-- Wrapper carrying the intrinsic Alexandroff lower-set topology on a preorder, generated by the
downward sets `{y | y ≤ x}`. -/
structure PosetLower (X : Type*) where
  /-- Underlying element of the preorder. -/
  val : X

/-- Intrinsic Alexandroff lower-set topology on `PosetLower X`, generated by `{y | y ≤ x}`. -/
instance instTopologicalSpacePosetLower (X : Type*) [Preorder X] :
    TopologicalSpace (PosetLower X) :=
  TopologicalSpace.generateFrom {U : Set (PosetLower X) | ∃ x : X, U = {y | y.val ≤ x}}

/-- A map between preorders is monotone if and only if it is continuous with respect to the
intrinsic lower-set Alexandroff topology. -/
theorem monotone_iff_continuous_posetLower {X Y : Type*} [Preorder X] [Preorder Y] (f : X → Y) :
    Monotone f ↔ Continuous (fun x : PosetLower X => (⟨f x.val⟩ : PosetLower Y)) := by
  let BX : Set (Set (PosetLower X)) := {U | ∃ x : X, U = {y | y.val ≤ x}}
  let BY : Set (Set (PosetLower Y)) := {U | ∃ y : Y, U = {z | z.val ≤ y}}
  have htopX : (instTopologicalSpacePosetLower X) = TopologicalSpace.generateFrom BX := rfl
  have htopY : (instTopologicalSpacePosetLower Y) = TopologicalSpace.generateFrom BY := rfl
  constructor
  · intro hf
    rw [htopY]
    refine continuous_generateFrom_iff.mpr ?_
    rintro _ ⟨y, rfl⟩
    have hset : (fun x : PosetLower X => (⟨f x.val⟩ : PosetLower Y)) ⁻¹'
        {z : PosetLower Y | z.val ≤ y} =
        ⋃ x ∈ {x : X | f x ≤ y}, {z : PosetLower X | z.val ≤ x} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      exact ⟨fun h => ⟨z.val, h, le_rfl⟩, fun ⟨x, hx, hzx⟩ => (hf hzx).trans hx⟩
    rw [hset, htopX]
    refine isOpen_iUnion fun x => isOpen_iUnion fun _ => ?_
    exact TopologicalSpace.isOpen_generateFrom_of_mem (⟨x, rfl⟩ : _ ∈ BX)
  · intro hcont a b hab
    rw [htopX, htopY] at hcont
    have hopen : @IsOpen (PosetLower X) (TopologicalSpace.generateFrom BX)
        ((fun x : PosetLower X => (⟨f x.val⟩ : PosetLower Y)) ⁻¹'
          {z : PosetLower Y | z.val ≤ f b}) :=
      hcont.isOpen_preimage _
        (TopologicalSpace.isOpen_generateFrom_of_mem (⟨f b, rfl⟩ : _ ∈ BY))
    suffices ∀ U : Set (PosetLower X),
        TopologicalSpace.GenerateOpen BX U →
        (⟨b⟩ : PosetLower X) ∈ U → (⟨a⟩ : PosetLower X) ∈ U from
      this _ hopen le_rfl
    intro U hU hbU
    induction hU with
    | basic V hV =>
      rcases hV with ⟨x, rfl⟩
      exact hab.trans hbU
    | univ => trivial
    | inter V₁ V₂ _ _ ih1 ih2 => exact ⟨ih1 hbU.1, ih2 hbU.2⟩
    | sUnion S _ ih =>
      rcases Set.mem_sUnion.mp hbU with ⟨V, hVS, hbV⟩
      exact Set.mem_sUnion.mpr ⟨V, hVS, ih V hVS hbV⟩

/-- Two monotone maps `f, g : X →o Y` are homotopic (`f ≃ g`) if they are joined by a finite
fence of pointwise-comparable monotone maps (`f_i ≤ f_{i+1}` or `f_{i+1} ≤ f_i`). -/
def PosetHomotopic {X Y : Type*} [Preorder X] [Preorder Y] (f g : X →o Y) : Prop :=
  posetCompRel (X →o Y) f g

theorem posetHomotopic_def {X Y : Type*} [Preorder X] [Preorder Y] (f g : X →o Y) :
    PosetHomotopic f g = posetCompRel (X →o Y) f g := by
  rfl

theorem PosetHomotopic.refl {X Y : Type*} [Preorder X] [Preorder Y] (f : X →o Y) :
    PosetHomotopic f f :=
  posetCompRel_refl f

theorem PosetHomotopic.of_le {X Y : Type*} [Preorder X] [Preorder Y] {f g : X →o Y}
    (h : f ≤ g) : PosetHomotopic f g :=
  posetCompRel_of_le h

theorem PosetHomotopic.symm {X Y : Type*} [Preorder X] [Preorder Y] {f g : X →o Y}
    (h : PosetHomotopic f g) : PosetHomotopic g f :=
  posetCompRel_symm h

theorem PosetHomotopic.trans {X Y : Type*} [Preorder X] [Preorder Y] {f g h : X →o Y}
    (h1 : PosetHomotopic f g) (h2 : PosetHomotopic g h) : PosetHomotopic f h :=
  posetCompRel_trans h1 h2

theorem PosetHomotopic.eval {X Y : Type*} [Preorder X] [Preorder Y] {f g : X →o Y}
    (h : PosetHomotopic f g) (x : X) : posetCompRel Y (f x) (g x) :=
  posetCompRel_ind (fun _ _ hab => posetCompRel_of_le (OrderHom.le_def.mp hab x))
    (fun a => posetCompRel_refl (a x))
    (fun _ _ ih => posetCompRel_symm ih)
    (fun _ _ _ ih1 ih2 => posetCompRel_trans ih1 ih2) h

/-- Homotopy equivalence between two preorders via monotone maps whose compositions are homotopic
to the identity via fences of pointwise-comparable monotone maps. -/
structure PosetHomotopyEquiv (X Y : Type*) [Preorder X] [Preorder Y] where
  /-- Forward monotone map. -/
  toFun : X →o Y
  /-- Backward monotone map. -/
  invFun : Y →o X
  /-- Fence homotopy `invFun ∘ toFun ≃ id_X`. -/
  left_inv_homotopic : PosetHomotopic (invFun.comp toFun) OrderHom.id
  /-- Fence homotopy `toFun ∘ invFun ≃ id_Y`. -/
  right_inv_homotopic : PosetHomotopic (toFun.comp invFun) OrderHom.id

/-- Homotopy-equivalent preorders have isomorphic `π₀`. -/
def PosetHomotopyEquiv.piZeroEquiv {X Y : Type*} [Preorder X] [Preorder Y]
    (e : PosetHomotopyEquiv X Y) : PosetPiZero X ≃ PosetPiZero Y where
  toFun := posetPiZeroMap e.toFun.monotone
  invFun := posetPiZeroMap e.invFun.monotone
  left_inv c := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    exact Quotient.sound (e.left_inv_homotopic.eval x)
  right_inv c := by
    obtain ⟨y, rfl⟩ := Quotient.exists_rep c
    exact Quotient.sound (e.right_inv_homotopic.eval y)

/-- Homotopy-equivalent preorders have equal numbers of connected components. -/
theorem PosetHomotopyEquiv.card_piZero_eq {X Y : Type*} [Preorder X] [Preorder Y]
    (e : PosetHomotopyEquiv X Y) :
    Nat.card (PosetPiZero X) = Nat.card (PosetPiZero Y) :=
  Nat.card_congr e.piZeroEquiv

/-- In a discrete preorder (where `x ≤ y → x = y`), connected components are singletons. -/
def posetPiZeroEquivOfDiscrete {X : Type*} [Preorder X] (hdisc : ∀ x y : X, x ≤ y → x = y) :
    PosetPiZero X ≃ X where
  toFun := Quotient.lift id fun _ _ h =>
    posetCompRel_ind hdisc (fun _ => rfl) (fun _ _ ih => ih.symm)
      (fun _ _ _ ih1 ih2 => ih1.trans ih2) h
  invFun x := ⟦x⟧
  left_inv c := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    rfl
  right_inv _ := rfl

/-- A discrete preorder satisfies `|π₀(X)| = |X|`. -/
theorem card_posetPiZero_of_discrete {X : Type*} [Preorder X] (hdisc : ∀ x y : X, x ≤ y → x = y) :
    Nat.card (PosetPiZero X) = Nat.card X :=
  Nat.card_congr (posetPiZeroEquivOfDiscrete hdisc)

end PosetConnectivity

/-! ### 2. The Subgroup Poset `S_{p,e}(G)`, Right Conjugation, and Strongly `p^k`-Embedded Subgroups
-/

section SubgroupPoset

/-- Right conjugation `H^g = g⁻¹ H g` of a subgroup `H ≤ G` by `g : G`. -/
def conjSubgroup {G : Type*} [Group G] (H : Subgroup G) (g : G) : Subgroup G :=
  H.map (MulAut.conj g⁻¹).toMonoidHom

@[simp]
theorem mem_conjSubgroup {G : Type*} [Group G] {H : Subgroup G} {g x : G} :
    x ∈ conjSubgroup H g ↔ g * x * g⁻¹ ∈ H := by
  simp only [conjSubgroup, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    inv_inv]
  constructor
  · rintro ⟨h, hh, rfl⟩
    simpa [mul_assoc] using hh
  · intro hx
    exact ⟨g * x * g⁻¹, hx, by group⟩

@[simp]
theorem conjSubgroup_one {G : Type*} [Group G] (H : Subgroup G) : conjSubgroup H 1 = H := by
  ext x; simp

@[simp]
theorem conjSubgroup_mul {G : Type*} [Group G] (H : Subgroup G) (g₁ g₂ : G) :
    conjSubgroup (conjSubgroup H g₁) g₂ = conjSubgroup H (g₁ * g₂) := by
  ext x; simp [mul_assoc]

theorem conjSubgroup_conjSubgroup_inv {G : Type*} [Group G] (H : Subgroup G) (g : G) :
    conjSubgroup (conjSubgroup H g) g⁻¹ = H := by
  rw [conjSubgroup_mul, mul_inv_cancel, conjSubgroup_one]

theorem conjSubgroup_mono {G : Type*} [Group G] {H K : Subgroup G} (hHK : H ≤ K) (g : G) :
    conjSubgroup H g ≤ conjSubgroup K g :=
  fun _ hx => mem_conjSubgroup.mpr (hHK (mem_conjSubgroup.mp hx))

theorem conjSubgroup_inf {G : Type*} [Group G] (H K : Subgroup G) (g : G) :
    conjSubgroup (H ⊓ K) g = conjSubgroup H g ⊓ conjSubgroup K g := by
  ext x; simp

theorem mem_normalizer_iff_conjSubgroup_eq {G : Type*} [Group G] {H : Subgroup G} {g : G} :
    g ∈ Subgroup.normalizer (H : Set G) ↔ conjSubgroup H g = H := by
  rw [Subgroup.mem_normalizer_iff, Subgroup.ext_iff]
  simp only [mem_conjSubgroup]
  exact ⟨fun h x => (h x).symm, fun h x => (h x).symm⟩

theorem isPGroup_conjSubgroup {G : Type*} [Group G] {p : ℕ} {H : Subgroup G}
    (hH : IsPGroup p H) (g : G) :
    IsPGroup p (conjSubgroup H g) :=
  hH.map _

theorem natCard_conjSubgroup {G : Type*} [Group G] (H : Subgroup G) (g : G) :
    Nat.card ↥(conjSubgroup H g) = Nat.card ↥H :=
  Subgroup.card_map_of_injective (MulAut.conj g⁻¹).injective

/-- The poset `S_{p,e}(G)` of `p`-subgroups of `G` of cardinality strictly greater than `p ^ e`. -/
abbrev S_pe (G : Type*) [Group G] (p e : ℕ) : Type _ :=
  {H : Subgroup G // IsPGroup p H ∧ p ^ e < Nat.card ↥H}

/-- The poset `S_p(G) = S_{p,0}(G)` of nontrivial `p`-subgroups of `G`. -/
abbrev S_p (G : Type*) [Group G] (p : ℕ) : Type _ :=
  S_pe G p 0

/-- For a finite `p`-group `H` with `p` prime, `p ^ e < |H|` is equivalent to `p ^ (e + 1) ∣ |H|`.
-/
theorem prime_pow_lt_card_iff_dvd {p e : ℕ} [hp : Fact p.Prime] {H : Type*} [Group H] [Finite H]
    (hH : IsPGroup p H) :
    p ^ e < Nat.card H ↔ p ^ (e + 1) ∣ Nat.card H := by
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hH
  rw [hk, Nat.pow_lt_pow_iff_right hp.out.one_lt, Nat.pow_dvd_pow_iff_le_right hp.out.one_lt]
  omega

/-- Right conjugation of elements of `S_{p,e}(G)`. -/
def S_pe.conj {G : Type*} [Group G] {p e : ℕ} (H : S_pe G p e) (g : G) : S_pe G p e :=
  ⟨conjSubgroup H.1 g, isPGroup_conjSubgroup H.2.1 g, by
    rw [natCard_conjSubgroup]; exact H.2.2⟩

@[simp]
theorem S_pe.conj_val {G : Type*} [Group G] {p e : ℕ} (H : S_pe G p e) (g : G) :
    (H.conj g).1 = conjSubgroup H.1 g := by
  rfl

theorem S_pe.conj_monotone {G : Type*} [Group G] {p e : ℕ} (g : G) :
    Monotone (fun H : S_pe G p e => H.conj g) :=
  fun _ _ h => conjSubgroup_mono h g

/-- Right conjugation action of `G` on `π₀(S_{p,e}(G))`, defined by `[H] • g = [H^g]`. -/
def S_pe.piZeroConjRight {G : Type*} [Group G] {p e : ℕ}
    (C : PosetPiZero (S_pe G p e)) (g : G) : PosetPiZero (S_pe G p e) :=
  posetPiZeroMap (S_pe.conj_monotone g) C

@[simp]
theorem S_pe.piZeroConjRight_mk {G : Type*} [Group G] {p e : ℕ} (H : S_pe G p e) (g : G) :
    S_pe.piZeroConjRight ⟦H⟧ g = ⟦H.conj g⟧ := by
  rfl

@[simp]
theorem S_pe.piZeroConjRight_one {G : Type*} [Group G] {p e : ℕ}
    (C : PosetPiZero (S_pe G p e)) :
    S_pe.piZeroConjRight C 1 = C := by
  obtain ⟨H, rfl⟩ := Quotient.exists_rep C
  exact congrArg Quotient.mk'' (Subtype.ext (conjSubgroup_one H.1))

theorem S_pe.piZeroConjRight_mul {G : Type*} [Group G] {p e : ℕ}
    (C : PosetPiZero (S_pe G p e)) (g₁ g₂ : G) :
    S_pe.piZeroConjRight (S_pe.piZeroConjRight C g₁) g₂ = S_pe.piZeroConjRight C (g₁ * g₂) := by
  obtain ⟨H, rfl⟩ := Quotient.exists_rep C
  exact congrArg Quotient.mk'' (Subtype.ext (conjSubgroup_mul H.1 g₁ g₂))

/-- The stabilizer in `G` of a connected component `C ∈ π₀(S_{p,e}(G))` under right conjugation. -/
def S_pe.stab {G : Type*} [Group G] {p e : ℕ} (C : PosetPiZero (S_pe G p e)) : Subgroup G where
  carrier := {g : G | S_pe.piZeroConjRight C g = C}
  one_mem' := S_pe.piZeroConjRight_one C
  mul_mem' {a b} ha hb := by
    change S_pe.piZeroConjRight C (a * b) = C
    rw [← S_pe.piZeroConjRight_mul, ha, hb]
  inv_mem' {a} ha := by
    change S_pe.piZeroConjRight C a⁻¹ = C
    calc S_pe.piZeroConjRight C a⁻¹
        = S_pe.piZeroConjRight (S_pe.piZeroConjRight C a) a⁻¹ := by rw [ha]
      _ = S_pe.piZeroConjRight C (a * a⁻¹) := S_pe.piZeroConjRight_mul C a a⁻¹
      _ = C := by rw [mul_inv_cancel, S_pe.piZeroConjRight_one]

@[simp]
theorem S_pe.mem_stab_iff {G : Type*} [Group G] {p e : ℕ}
    {C : PosetPiZero (S_pe G p e)} {g : G} :
    g ∈ S_pe.stab C ↔ S_pe.piZeroConjRight C g = C := by
  rfl

/-- Every connected component of `S_{p,e}(G)` contains a Sylow `p`-subgroup of `G`. -/
theorem S_pe.exists_sylow_in_component {G : Type*} [Group G] {p e : ℕ} [Finite G]
    (C : PosetPiZero (S_pe G p e)) :
    ∃ (P : Sylow p G) (hP : p ^ e < Nat.card ↥P),
      (⟦⟨P.1, P.isPGroup, hP⟩⟧ : PosetPiZero (S_pe G p e)) = C := by
  obtain ⟨H, rfl⟩ := Quotient.exists_rep C
  obtain ⟨P, hHP⟩ := H.2.1.exists_le_sylow
  have hP : p ^ e < Nat.card ↥P := lt_of_lt_of_le H.2.2 (Subgroup.card_le_of_le hHP)
  refine ⟨P, hP, Quotient.sound (posetCompRel_symm (posetCompRel_of_le hHP))⟩

/-- `G` acts transitively on `π₀(S_{p,e}(G))` by right conjugation. -/
theorem S_pe.piZeroConjRight_transitive {G : Type*} [Group G] {p e : ℕ} [Fact p.Prime] [Finite G]
    (C₁ C₂ : PosetPiZero (S_pe G p e)) :
    ∃ g : G, S_pe.piZeroConjRight C₁ g = C₂ := by
  obtain ⟨P₁, hP₁, rfl⟩ := S_pe.exists_sylow_in_component C₁
  obtain ⟨P₂, hP₂, rfl⟩ := S_pe.exists_sylow_in_component C₂
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P₁ P₂
  refine ⟨g⁻¹, ?_⟩
  rw [S_pe.piZeroConjRight_mk]
  congr 1
  apply Subtype.ext
  ext x
  rw [S_pe.conj_val, mem_conjSubgroup, inv_inv]
  change g⁻¹ * x * g ∈ P₁.1 ↔ x ∈ P₂.1
  rw [← hg, Sylow.coe_subgroup_smul,
    Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.conj_inv_apply]

/-- A proper subgroup `H < G` is strongly `p^k`-embedded in `G` if `p^k ∣ |H|` and
`p^k ∤ |H ∩ H^x|` for every `x ∈ G \ H`. -/
def IsStronglyPEmbedded (G : Type*) [Group G] (p k : ℕ) (H : Subgroup G) : Prop :=
  H ≠ ⊤ ∧ p ^ k ∣ Nat.card ↥H ∧ ∀ x : G, x ∉ H → ¬ (p ^ k ∣ Nat.card ↥(H ⊓ conjSubgroup H x))

theorem isStronglyPEmbedded_iff {G : Type*} [Group G] {p k : ℕ} {H : Subgroup G} :
    IsStronglyPEmbedded G p k H ↔
      H ≠ ⊤ ∧ p ^ k ∣ Nat.card ↥H ∧
        ∀ x : G, x ∉ H → ¬ (p ^ k ∣ Nat.card ↥(H ⊓ conjSubgroup H x)) := by
  rfl

/-- Order isomorphism `S_{p,e}(G) ≃o S_{p,e}(G')` induced by a group isomorphism `φ : G ≃* G'`. -/
def sPeOrderIsoOfMulEquiv {G G' : Type*} [Group G] [Group G'] {p e : ℕ} (φ : G ≃* G') :
    S_pe G p e ≃o S_pe G' p e where
  toFun H := ⟨H.1.map φ.toMonoidHom, H.2.1.map φ.toMonoidHom, by
    rw [Subgroup.card_map_of_injective φ.injective]; exact H.2.2⟩
  invFun K := ⟨K.1.map φ.symm.toMonoidHom, K.2.1.map φ.symm.toMonoidHom, by
    rw [Subgroup.card_map_of_injective φ.symm.injective]; exact K.2.2⟩
  left_inv H := Subtype.ext (by
    ext g
    simp [Subgroup.mem_map])
  right_inv K := Subtype.ext (by
    ext g'
    simp [Subgroup.mem_map])
  map_rel_iff' {H₁ H₂} := by
    change H₁.1.map φ.toMonoidHom ≤ H₂.1.map φ.toMonoidHom ↔ H₁.1 ≤ H₂.1
    constructor
    · intro h x hx
      have hx' : φ x ∈ H₂.1.map φ.toMonoidHom := h ⟨x, hx, rfl⟩
      rcases hx' with ⟨y, hy, hyx⟩
      exact φ.injective hyx ▸ hy
    · exact Subgroup.map_mono

@[simp]
theorem sPeOrderIsoOfMulEquiv_apply_val {G G' : Type*} [Group G] [Group G'] {p e : ℕ}
    (φ : G ≃* G') (H : S_pe G p e) :
    (sPeOrderIsoOfMulEquiv φ H).1 = H.1.map φ.toMonoidHom := by
  rfl

@[simp]
theorem sPeOrderIsoOfMulEquiv_symm_apply_val {G G' : Type*} [Group G] [Group G'] {p e : ℕ}
    (φ : G ≃* G') (K : S_pe G' p e) :
    ((sPeOrderIsoOfMulEquiv φ).symm K).1 = K.1.map φ.symm.toMonoidHom := by
  rfl

end SubgroupPoset

end Papers.arxiv_2512_22410
