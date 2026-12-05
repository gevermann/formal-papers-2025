module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Płaczek, "Complexity of
   Nonassociative Lambek Calculus with classical logic", arXiv:2501.00493,
   https://arxiv.org/abs/2501.00493, DOI: https://doi.org/10.4204/EPTCS.415.15. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.SetLike.Basic
public import Papers.arxiv_2501_00493.Defs

/-!
# Partial Residuated Boolean Algebras and Filter Theory

Under standard Lean axioms, this module formalizes partial first-order structures, partial bounded
lattices (including their intrinsic poset characterization via the Dedekind–MacNeille completion),
partial residuated Boolean algebras, and lattice/partial prime filter theory, following Sections
3.1 and 3.2 of Płaczek (`arXiv:2501.00493`, `example.tex`).

## Main definitions

- `Papers.arxiv_2501_00493.PartialFunction`, `Papers.arxiv_2501_00493.PartialStructure`,
  `Papers.arxiv_2501_00493.PartialEmbedding`: partial functions (`example.tex:210-212`), general
  partial first-order structures (`example.tex:216-218`), and embeddings (`example.tex:220-227`).
- `Papers.arxiv_2501_00493.PartialBoundedLattice`,
  `Papers.arxiv_2501_00493.PartialBoundedLattice.IsCompatiblePoset`: partial bounded lattices
  and partial distributive lattices (`example.tex:230-235`).
- `Papers.arxiv_2501_00493.PartialRBA`, `Papers.arxiv_2501_00493.PartialRBA.IsPartialRBA`,
  `Papers.arxiv_2501_00493.PartialRBA.HasTotalNeg`,
  `Papers.arxiv_2501_00493.PartialRBA.HasUnitMul`,
  `Papers.arxiv_2501_00493.PartialRBA.HasWeakUnitMul`,
  `Papers.arxiv_2501_00493.PartialRBA.unitCompletion`: partial residuated Boolean algebras
  (`example.tex:236-238`) and canonical two-sided unit completion.
- `Papers.arxiv_2501_00493.LatticeFilter`, `Papers.arxiv_2501_00493.PartialPrimeFilter`:
  1-to-1 recall of Mathlib's `Order.PFilter` for Section 3.2 lattice filters (`example.tex:250-260`)
  and partial prime filters (`(F1)`, `(F2')`, `(F3)`, `(FB)`, `example.tex:266-275`).

## Main results

- `Papers.arxiv_2501_00493.PartialBoundedLattice.isPartialBoundedLattice_iff_isCompatiblePoset`:
  Dedekind–MacNeille poset characterization of partial bounded lattices (`example.tex:234-235`).
- `Papers.arxiv_2501_00493.PartialRBA.isPartialRBA_iff_unitCompletion`: exact reduction of
  Definition 3.5 (`IsPartialRBA`) to `HasWeakUnitMul` plus unital `IsPartialRBA ∧ HasUnitMul` on
  `unitCompletion`.
- `Papers.arxiv_2501_00493.bool_filter_isPrime_iff`,
  `Papers.arxiv_2501_00493.exists_prime_filter_superset_notMem`,
  `Papers.arxiv_2501_00493.exists_prime_filter_separating`,
  `Papers.arxiv_2501_00493.exists_prime_filters_mul`: Section 3.2 filter lemmas (`bool-filter`,
  `sep-filter-strong`, `sep-filter`, `product1prime`, `example.tex:279-333`) recalled on
  `Order.PFilter` from `PaperLib`.
-/

public section

namespace Papers.arxiv_2501_00493

open PaperLib

universe u v

/-! ### General partial functions, partial structures, and embeddings (Section 3.1) -/

/-- Definition 3.1 (`example.tex:210-214`): a partial function `f : X → Y` represented as
`X → Option Y` (with `none` representing `∞` / undefined). -/
abbrev PartialFunction (X Y : Type*) := X → Option Y

/-- A partial function `f : X → Option Y` is total if `f x` is defined for every `x : X`
(`example.tex:211-212`). -/
def PartialFunction.IsTotal {X Y : Type*} (f : PartialFunction X Y) : Prop :=
  ∀ x : X, (f x).isSome

/-- Definition 3.2 (`example.tex:216-218`): a general partial first-order structure indexed by
operation symbols `I`, constants `J`, and relation symbols `K`. -/
@[ext]
structure PartialStructure (I J K : Type*) where
  /-- Arity of each partial operation symbol. -/
  arityFun : I → ℕ
  /-- Arity of each relation symbol. -/
  arityRel : K → ℕ
  /-- Underlying carrier set `U`. -/
  carrier : Type u
  /-- Partial operations `f_i : U^{n_i} → Option U`. -/
  ops : (i : I) → (Fin (arityFun i) → carrier) → Option carrier
  /-- Distinguished constants `a_j ∈ U`. -/
  consts : J → carrier
  /-- Relations `R_k ⊆ U^{m_k}`. -/
  rels : (k : K) → Set (Fin (arityRel k) → carrier)

/-- A partial structure is total if every partial operation is defined on all tuples
(`example.tex:218`). -/
def PartialStructure.IsTotal {I J K : Type*} (S : PartialStructure.{u} I J K) : Prop :=
  ∀ i x, (S.ops i x).isSome

/-- Definition 3.3 (`example.tex:220-227`): an embedding from a partial structure `A` into a
structure `B` of the same signature. -/
structure PartialEmbedding {I J K : Type*} (A : PartialStructure.{u} I J K)
    (B : PartialStructure.{v} I J K) where
  /-- Underlying function on carriers. -/
  toFun : A.carrier → B.carrier
  /-- Injectivity on carriers. -/
  injective : Function.Injective toFun
  /-- Preservation of constants `(i)`. -/
  map_const : ∀ j, toFun (A.consts j) = B.consts j
  /-- Preservation of defined partial operations `(ii)`. -/
  map_op : ∀ i (x : Fin (A.arityFun i) → A.carrier) (h : A.arityFun i = B.arityFun i) y,
    A.ops i x = some y →
      B.ops i (fun m ↦ toFun (x (m.cast h.symm))) = some (toFun y)
  /-- Reflection and preservation of relations `(iii)`. -/
  map_rel_iff : ∀ k (x : Fin (A.arityRel k) → A.carrier) (h : A.arityRel k = B.arityRel k),
    (fun m ↦ toFun (x (m.cast h.symm))) ∈ B.rels k ↔ x ∈ A.rels k

/-! ### Partial bounded lattices (`example.tex:230-235`) -/

/-- A partial bounded lattice structure `(L, ∨, ∧, ⊤, ⊥, ≤)` with partial binary join and meet
(`example.tex:230-234`). -/
@[ext]
structure PartialBoundedLattice where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Partial binary join `∨`. -/
  sup : carrier → carrier → Option carrier
  /-- Partial binary meet `∧`. -/
  inf : carrier → carrier → Option carrier
  /-- Distinguished top element `⊤`. -/
  top : carrier
  /-- Distinguished bottom element `⊥`. -/
  bot : carrier
  /-- Binary order relation `≤ ⊆ L × L`. -/
  leRel : Set (carrier × carrier)

/-- Order relation `L.le a b` on a `PartialBoundedLattice`. -/
@[expose]
def PartialBoundedLattice.le (L : PartialBoundedLattice.{u}) (a b : L.carrier) : Prop :=
  (a, b) ∈ L.leRel

/-- An embedding of a partial bounded lattice `L` into a total bounded lattice `L'`. -/
structure PartialBoundedLattice.Embedding (L : PartialBoundedLattice.{u}) (L' : Type v)
    [Lattice L'] [BoundedOrder L'] where
  /-- Underlying map into the total bounded lattice. -/
  toFun : L.carrier → L'
  /-- Injectivity of the embedding. -/
  injective : Function.Injective toFun
  /-- Preservation of `⊤`. -/
  map_top : toFun L.top = ⊤
  /-- Preservation of `⊥`. -/
  map_bot : toFun L.bot = ⊥
  /-- Preservation of defined binary joins. -/
  map_sup : ∀ a b c, L.sup a b = some c → toFun c = toFun a ⊔ toFun b
  /-- Preservation of defined binary meets. -/
  map_inf : ∀ a b c, L.inf a b = some c → toFun c = toFun a ⊓ toFun b
  /-- Order embedding property. -/
  map_le_iff : ∀ a b, toFun a ≤ toFun b ↔ L.le a b

/-- `L` embeds into the total bounded lattice `L'`. -/
@[expose]
def PartialBoundedLattice.EmbedsInto (L : PartialBoundedLattice.{u}) (L' : Type v)
    [Lattice L'] [BoundedOrder L'] : Prop :=
  Nonempty (L.Embedding L')

/-- Definition 3.4 (`example.tex:230-232`): `L` is a partial bounded lattice if it embeds into a
total bounded lattice. -/
@[expose]
def PartialBoundedLattice.IsPartialBoundedLattice (L : PartialBoundedLattice.{u}) : Prop :=
  ∃ (L' : Type u) (_ : Lattice L') (_ : BoundedOrder L'), L.EmbedsInto L'

/-- Definition 3.4 (`example.tex:232`): `L` is a partial distributive lattice if it embeds into a
total bounded distributive lattice. -/
@[expose]
def PartialBoundedLattice.IsPartialDistribLattice (L : PartialBoundedLattice.{u}) : Prop :=
  ∃ (L' : Type u) (_ : DistribLattice L') (_ : BoundedOrder L'), L.EmbedsInto L'

/-- Intrinsic poset characterization of a partial bounded lattice (`example.tex:234-235`): `le` is
a partial order with bounds `top` and `bot`, and every defined `sup` / `inf` is the least upper /
greatest lower bound with respect to `le`. -/
structure PartialBoundedLattice.IsCompatiblePoset (L : PartialBoundedLattice.{u}) : Prop where
  /-- Reflexivity of `le`. -/
  le_refl : ∀ a, L.le a a
  /-- Transitivity of `le`. -/
  le_trans : ∀ a b c, L.le a b → L.le b c → L.le a c
  /-- Antisymmetry of `le`. -/
  le_antisymm : ∀ a b, L.le a b → L.le b a → a = b
  /-- `top` is the greatest element. -/
  le_top : ∀ a, L.le a L.top
  /-- `bot` is the least element. -/
  bot_le : ∀ a, L.le L.bot a
  /-- Every defined join is a least upper bound. -/
  sup_spec : ∀ a b c, L.sup a b = some c →
    L.le a c ∧ L.le b c ∧ ∀ d, L.le a d → L.le b d → L.le c d
  /-- Every defined meet is a greatest lower bound. -/
  inf_spec : ∀ a b c, L.inf a b = some c →
    L.le c a ∧ L.le c b ∧ ∀ d, L.le d a → L.le d b → L.le d c

/-- Any embedding of `L` into a total bounded lattice witnesses `L.IsCompatiblePoset`. -/
theorem PartialBoundedLattice.Embedding.isCompatiblePoset {L : PartialBoundedLattice.{u}}
    {L' : Type v} [Lattice L'] [BoundedOrder L'] (e : L.Embedding L') :
    L.IsCompatiblePoset where
  le_refl a := (e.map_le_iff a a).mp le_rfl
  le_trans a b c hab hbc :=
    (e.map_le_iff a c).mp (((e.map_le_iff a b).mpr hab).trans ((e.map_le_iff b c).mpr hbc))
  le_antisymm a b hab hba :=
    e.injective (le_antisymm ((e.map_le_iff a b).mpr hab) ((e.map_le_iff b a).mpr hba))
  le_top a := (e.map_le_iff a L.top).mp (by rw [e.map_top]; exact le_top)
  bot_le a := (e.map_le_iff L.bot a).mp (by rw [e.map_bot]; exact bot_le)
  sup_spec a b c hc := by
    have hsup := e.map_sup a b c hc
    refine ⟨(e.map_le_iff a c).mp ?_, (e.map_le_iff b c).mp ?_, fun d had hbd ↦ ?_⟩
    · rw [hsup]; exact le_sup_left
    · rw [hsup]; exact le_sup_right
    · apply (e.map_le_iff c d).mp
      rw [hsup]
      exact sup_le ((e.map_le_iff a d).mpr had) ((e.map_le_iff b d).mpr hbd)
  inf_spec a b c hc := by
    have hinf := e.map_inf a b c hc
    refine ⟨(e.map_le_iff c a).mp ?_, (e.map_le_iff c b).mp ?_, fun d hda hdb ↦ ?_⟩
    · rw [hinf]; exact inf_le_left
    · rw [hinf]; exact inf_le_right
    · apply (e.map_le_iff d c).mp
      rw [hinf]
      exact le_inf ((e.map_le_iff d a).mpr hda) ((e.map_le_iff d b).mpr hdb)

private def dmUpper (L : PartialBoundedLattice.{u}) (S : Set L.carrier) : Set L.carrier :=
  {u | ∀ x ∈ S, L.le x u}

private def dmLower (L : PartialBoundedLattice.{u}) (S : Set L.carrier) : Set L.carrier :=
  {l | ∀ u ∈ S, L.le l u}

private def dmClose (L : PartialBoundedLattice.{u}) (S : Set L.carrier) : Set L.carrier :=
  dmLower L (dmUpper L S)

private lemma subset_dmClose (L : PartialBoundedLattice.{u}) (S : Set L.carrier) :
    S ⊆ dmClose L S :=
  fun _ hx _ hu ↦ hu _ hx

private lemma dmClose_mono (L : PartialBoundedLattice.{u}) {S T : Set L.carrier} (h : S ⊆ T) :
    dmClose L S ⊆ dmClose L T :=
  fun _ hx u hu ↦ hx u fun y hy ↦ hu y (h hy)

private lemma dmClose_idem (L : PartialBoundedLattice.{u}) (S : Set L.carrier) :
    dmClose L (dmClose L S) = dmClose L S := by
  apply Set.Subset.antisymm
  · intro x hx u hu
    apply hx
    intro y hy
    exact hy u hu
  · exact subset_dmClose L (dmClose L S)

private lemma dmClose_principal (L : PartialBoundedLattice.{u}) (a : L.carrier) :
    dmClose L {x | L.le x a} = {x | L.le x a} := by
  apply Set.Subset.antisymm
  · intro x hx
    exact hx a fun _ hy ↦ hy
  · exact subset_dmClose L _

private def DMCut (L : PartialBoundedLattice.{u}) : Type u :=
  {S : Set L.carrier // dmClose L S = S}

private instance dmCutLattice (L : PartialBoundedLattice.{u}) : Lattice (DMCut L) where
  le S T := S.1 ⊆ T.1
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm S T h₁ h₂ := Subtype.ext (Set.Subset.antisymm h₁ h₂)
  sup S T := ⟨dmClose L (S.1 ∪ T.1), dmClose_idem L _⟩
  le_sup_left _ _ := Set.subset_union_left.trans (subset_dmClose L _)
  le_sup_right _ _ := Set.subset_union_right.trans (subset_dmClose L _)
  sup_le S T U hSU hTU := by
    change dmClose L (S.1 ∪ T.1) ⊆ U.1
    rw [← U.2]
    exact dmClose_mono L (Set.union_subset hSU hTU)
  inf S T := ⟨S.1 ∩ T.1, by
    apply Set.Subset.antisymm
    · intro x hx
      refine ⟨?_, ?_⟩
      · rw [← S.2]; exact dmClose_mono L Set.inter_subset_left hx
      · rw [← T.2]; exact dmClose_mono L Set.inter_subset_right hx
    · exact subset_dmClose L _⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ h₁ h₂ := Set.subset_inter h₁ h₂

@[instance_reducible]
private def dmCutBoundedOrder (L : PartialBoundedLattice.{u}) (h : L.IsCompatiblePoset) :
    BoundedOrder (DMCut L) where
  top := ⟨Set.univ, Set.Subset.antisymm (fun _ _ ↦ trivial) (subset_dmClose L _)⟩
  le_top _ _ _ := trivial
  bot := ⟨{L.bot}, by
    apply Set.Subset.antisymm
    · intro x hx
      have hxb : L.le x L.bot := hx L.bot fun y hy ↦ by
        rw [Set.mem_singleton_iff.mp hy]
        exact h.le_refl L.bot
      exact Set.mem_singleton_iff.mpr (h.le_antisymm x L.bot hxb (h.bot_le x))
    · exact subset_dmClose L _⟩
  bot_le S x hx := by
    rw [Set.mem_singleton_iff.mp hx, ← S.2]
    intro u _
    exact h.bot_le u

/-- Characterization of partial bounded lattices (`example.tex:234-235`): `L` embeds into a total
bounded lattice if and only if `L.IsCompatiblePoset` holds (proved via the Dedekind–MacNeille
completion). -/
theorem PartialBoundedLattice.isPartialBoundedLattice_iff_isCompatiblePoset
    (L : PartialBoundedLattice.{u}) :
    L.IsPartialBoundedLattice ↔ L.IsCompatiblePoset := by
  constructor
  · rintro ⟨L', _, _, ⟨e⟩⟩
    exact e.isCompatiblePoset
  · intro h
    let instBO : BoundedOrder (DMCut L) := dmCutBoundedOrder L h
    refine ⟨DMCut L, inferInstance, instBO, ⟨?_⟩⟩
    refine
      { toFun := fun a ↦ ⟨{x | L.le x a}, dmClose_principal L a⟩
        injective := fun a b hab ↦ ?_
        map_top := ?_
        map_bot := ?_
        map_sup := fun a b c hc ↦ ?_
        map_inf := fun a b c hc ↦ ?_
        map_le_iff := fun a b ↦ ?_ }
    · have hset : ({x | L.le x a} : Set L.carrier) = {x | L.le x b} :=
        congrArg Subtype.val hab
      have hab' : L.le a b := (Set.ext_iff.mp hset a).mp (h.le_refl a)
      have hba' : L.le b a := (Set.ext_iff.mp hset b).mpr (h.le_refl b)
      exact h.le_antisymm a b hab' hba'
    · apply Subtype.ext
      exact Set.eq_univ_of_forall h.le_top
    · apply Subtype.ext
      exact Set.ext fun x ↦
        ⟨fun hx ↦ Set.mem_singleton_iff.mpr (h.le_antisymm x L.bot hx (h.bot_le x)),
         fun hx ↦ (Set.mem_singleton_iff.mp hx) ▸ h.le_refl L.bot⟩
    · rcases h.sup_spec a b c hc with ⟨hac, hbc, hleast⟩
      apply Subtype.ext
      apply Set.Subset.antisymm
      · intro x hxc u hu
        have hau : L.le a u := hu a (Or.inl (h.le_refl a))
        have hbu : L.le b u := hu b (Or.inr (h.le_refl b))
        exact h.le_trans x c u hxc (hleast u hau hbu)
      · intro x hx
        exact hx c fun y hy ↦ hy.elim (fun hya ↦ h.le_trans y a c hya hac)
          (fun hyb ↦ h.le_trans y b c hyb hbc)
    · rcases h.inf_spec a b c hc with ⟨hca, hcb, hgreatest⟩
      apply Subtype.ext
      exact Set.ext fun x ↦
        ⟨fun hxc ↦ ⟨h.le_trans x c a hxc hca, h.le_trans x c b hxc hcb⟩,
         fun ⟨hxa, hxb⟩ ↦ hgreatest x hxa hxb⟩
    · constructor
      · intro hsub
        exact hsub (h.le_refl a)
      · intro hab x hxa
        exact h.le_trans x a b hxa hab

/-! ### Partial residuated Boolean algebras (`example.tex:236-238`) -/

/-- A partial residuated Boolean algebra structure `(B, ⊗, \, /, ∨, ∧, ¬, 1, ⊤, ⊥, ≤)`. -/
@[ext]
structure PartialRBA where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Partial product `⊗`. -/
  mul : carrier → carrier → Option carrier
  /-- Partial left residual `\`. -/
  ldiv : carrier → carrier → Option carrier
  /-- Partial right residual `/`. -/
  rdiv : carrier → carrier → Option carrier
  /-- Partial binary join `∨`. -/
  sup : carrier → carrier → Option carrier
  /-- Partial binary meet `∧`. -/
  inf : carrier → carrier → Option carrier
  /-- Partial negation `¬`. -/
  neg : carrier → Option carrier
  /-- Multiplicative unit `1`. -/
  one : carrier
  /-- Additive top `⊤`. -/
  top : carrier
  /-- Additive bottom `⊥`. -/
  bot : carrier
  /-- Order relation `≤ ⊆ B × B`. -/
  leRel : Set (carrier × carrier)

/-- Order relation `B.le a b` on a `PartialRBA`. -/
@[expose]
def PartialRBA.le (B : PartialRBA.{u}) (a b : B.carrier) : Prop :=
  (a, b) ∈ B.leRel

/-- Underlying partial bounded lattice structure of a `PartialRBA`. -/
@[expose]
def PartialRBA.toPartialBoundedLattice (B : PartialRBA.{u}) : PartialBoundedLattice.{u} where
  carrier := B.carrier
  sup := B.sup
  inf := B.inf
  top := B.top
  bot := B.bot
  leRel := B.leRel

@[simp, grind =]
theorem PartialRBA.toPartialBoundedLattice_carrier (B : PartialRBA.{u}) :
    B.toPartialBoundedLattice.carrier = B.carrier := rfl

@[simp, grind =]
theorem PartialRBA.toPartialBoundedLattice_le (B : PartialRBA.{u}) (a b : B.carrier) :
    B.toPartialBoundedLattice.le a b ↔ B.le a b := Iff.rfl

/-- Negation is total on `B` and satisfies the Boolean complement equations `a ∨ ¬a = ⊤` and
`a ∧ ¬a = ⊥` in `B` (`example.tex:237-238`). -/
@[expose]
def PartialRBA.HasTotalNeg (B : PartialRBA.{u}) : Prop :=
  ∀ a : B.carrier, ∃ na : B.carrier,
    B.neg a = some na ∧ B.sup a na = some B.top ∧ B.inf a na = some B.bot

/-- Multiplication by the unit `1` is defined and two-sided on all elements of `B`
(`example.tex:470`, `526`, `602`). -/
@[expose]
def PartialRBA.HasUnitMul (B : PartialRBA.{u}) : Prop :=
  ∀ a : B.carrier, B.mul B.one a = some a ∧ B.mul a B.one = some a

/-- Weak unit compatibility: whenever `1 ⊗ a` or `a ⊗ 1` is defined in `B`, it equals `a`. -/
@[expose]
def PartialRBA.HasWeakUnitMul (B : PartialRBA.{u}) : Prop :=
  ∀ a c : B.carrier, (B.mul B.one a = some c → c = a) ∧ (B.mul a B.one = some c → c = a)

/-- Canonical unit completion of `B`, adjoining `1 ⊗ a = a` and `a ⊗ 1 = a` wherever undefined. -/
abbrev PartialRBA.unitCompletion (B : PartialRBA.{u}) [DecidableEq B.carrier] : PartialRBA.{u} where
  carrier := B.carrier
  mul x y := if x = B.one then some y else if y = B.one then some x else B.mul x y
  ldiv := B.ldiv
  rdiv := B.rdiv
  sup := B.sup
  inf := B.inf
  neg := B.neg
  one := B.one
  top := B.top
  bot := B.bot
  leRel := B.leRel

/-- `B.unitCompletion` always satisfies `HasUnitMul`. -/
theorem PartialRBA.unitCompletion_hasUnitMul (B : PartialRBA.{u}) [DecidableEq B.carrier] :
    B.unitCompletion.HasUnitMul := by
  intro (a : B.carrier)
  refine ⟨by simp [PartialRBA.unitCompletion], ?_⟩
  simp only [PartialRBA.unitCompletion, ↓reduceIte]
  split_ifs with ha
  · exact congrArg some ha.symm
  · rfl

/-- An embedding of a partial residuated Boolean algebra `B` into a total residuated Boolean
algebra `A`. -/
structure PartialRBA.Embedding (B : PartialRBA.{u}) (A : Type v) [ResiduatedBooleanAlgebra A] where
  /-- Underlying map on carriers. -/
  toFun : B.carrier → A
  /-- Injectivity. -/
  injective : Function.Injective toFun
  /-- Preservation of `1`. -/
  map_one : toFun B.one = 1
  /-- Preservation of `⊤`. -/
  map_top : toFun B.top = ⊤
  /-- Preservation of `⊥`. -/
  map_bot : toFun B.bot = ⊥
  /-- Preservation of defined products. -/
  map_mul : ∀ a b c, B.mul a b = some c → toFun c = toFun a * toFun b
  /-- Preservation of defined left residuals. -/
  map_ldiv : ∀ a b c, B.ldiv a b = some c →
    toFun c = PaperLib.ResiduatedGroupoid.ldiv (toFun a) (toFun b)
  /-- Preservation of defined right residuals. -/
  map_rdiv : ∀ a b c, B.rdiv a b = some c →
    toFun c = PaperLib.ResiduatedGroupoid.rdiv (toFun a) (toFun b)
  /-- Preservation of defined joins. -/
  map_sup : ∀ a b c, B.sup a b = some c → toFun c = toFun a ⊔ toFun b
  /-- Preservation of defined meets. -/
  map_inf : ∀ a b c, B.inf a b = some c → toFun c = toFun a ⊓ toFun b
  /-- Preservation of defined negations. -/
  map_neg : ∀ a c, B.neg a = some c → toFun c = (toFun a)ᶜ
  /-- Order embedding property. -/
  map_le_iff : ∀ a b, toFun a ≤ toFun b ↔ B.le a b

/-- Every embedding of a `PartialRBA` into a total residuated Boolean algebra restricts to an
embedding of its underlying `PartialBoundedLattice`. -/
def PartialRBA.Embedding.toPartialBoundedLatticeEmbedding {B : PartialRBA.{u}} {A : Type v}
    [ResiduatedBooleanAlgebra A] (e : B.Embedding A) :
    B.toPartialBoundedLattice.Embedding A where
  toFun := e.toFun
  injective := e.injective
  map_top := e.map_top
  map_bot := e.map_bot
  map_sup := e.map_sup
  map_inf := e.map_inf
  map_le_iff := e.map_le_iff

/-- `B` embeds into the total residuated Boolean algebra `A`. -/
@[expose]
def PartialRBA.EmbedsInto (B : PartialRBA.{u}) (A : Type v) [ResiduatedBooleanAlgebra A] : Prop :=
  Nonempty (B.Embedding A)

/-- Definition 3.5 (`example.tex:236-238`): a partial structure `B` is a partial residuated Boolean
algebra if it embeds into a total residuated Boolean algebra and has total Boolean negation
satisfying `a ∨ ¬a = ⊤` and `a ∧ ¬a = ⊥`. -/
@[expose]
def PartialRBA.IsPartialRBA (B : PartialRBA.{u}) : Prop :=
  (∃ (A : Type u) (_ : ResiduatedBooleanAlgebra A), B.EmbedsInto A) ∧ B.HasTotalNeg

/-- Exact equivalence between Definition 3.5 (`B.IsPartialRBA`) and weak unit compatibility plus
unital partial-RBA structure on `B.unitCompletion`. -/
theorem PartialRBA.isPartialRBA_iff_unitCompletion (B : PartialRBA.{u}) [DecidableEq B.carrier] :
    B.IsPartialRBA ↔
      B.HasWeakUnitMul ∧ B.unitCompletion.IsPartialRBA ∧ B.unitCompletion.HasUnitMul := by
  constructor
  · rintro ⟨⟨A, _, ⟨e⟩⟩, hneg⟩
    have hweak : B.HasWeakUnitMul := by
      intro a c
      constructor
      · intro h1
        apply e.injective
        have hm := e.map_mul B.one a c h1
        rw [e.map_one, PaperLib.UnitalResiduatedGroupoid.one_mul_eq] at hm
        exact hm
      · intro h2
        apply e.injective
        have hm := e.map_mul a B.one c h2
        rw [e.map_one, PaperLib.UnitalResiduatedGroupoid.mul_one_eq] at hm
        exact hm
    refine ⟨hweak, ⟨⟨A, inferInstance, ⟨?_⟩⟩, hneg⟩, B.unitCompletion_hasUnitMul⟩
    refine
      { toFun := e.toFun
        injective := e.injective
        map_one := e.map_one
        map_top := e.map_top
        map_bot := e.map_bot
        map_mul := fun (x : B.carrier) (y : B.carrier) (c : B.carrier) hc ↦ ?_
        map_ldiv := e.map_ldiv
        map_rdiv := e.map_rdiv
        map_sup := e.map_sup
        map_inf := e.map_inf
        map_neg := e.map_neg
        map_le_iff := e.map_le_iff }
    dsimp [PartialRBA.unitCompletion] at hc
    split_ifs at hc with hx hy
    · subst hx
      cases Option.some.inj hc
      rw [e.map_one, PaperLib.UnitalResiduatedGroupoid.one_mul_eq]
    · subst hy
      cases Option.some.inj hc
      rw [e.map_one, PaperLib.UnitalResiduatedGroupoid.mul_one_eq]
    · exact e.map_mul x y c hc
  · rintro ⟨hweak, ⟨⟨A, _, ⟨e⟩⟩, hneg⟩, _⟩
    refine ⟨⟨A, inferInstance, ⟨?_⟩⟩, hneg⟩
    refine
      { toFun := e.toFun
        injective := e.injective
        map_one := e.map_one
        map_top := e.map_top
        map_bot := e.map_bot
        map_mul := fun (x : B.carrier) (y : B.carrier) (c : B.carrier) hc ↦ ?_
        map_ldiv := e.map_ldiv
        map_rdiv := e.map_rdiv
        map_sup := e.map_sup
        map_inf := e.map_inf
        map_neg := e.map_neg
        map_le_iff := e.map_le_iff }
    apply e.map_mul x y c
    dsimp [PartialRBA.unitCompletion]
    split_ifs with hx hy
    · subst hx
      exact congrArg some ((hweak y c).1 hc).symm
    · subst hy
      exact congrArg some ((hweak x c).2 hc).symm
    · exact hc

/-- View any total residuated Boolean algebra as a `PartialRBA` with all operations total. -/
abbrev PartialRBA.ofTotal (A : Type u) [ResiduatedBooleanAlgebra A] : PartialRBA.{u} where
  carrier := A
  mul a b := some (a * b)
  ldiv a b := some (PaperLib.ResiduatedGroupoid.ldiv a b)
  rdiv a b := some (PaperLib.ResiduatedGroupoid.rdiv a b)
  sup a b := some (a ⊔ b)
  inf a b := some (a ⊓ b)
  neg a := some aᶜ
  one := 1
  top := ⊤
  bot := ⊥
  leRel := {p | p.1 ≤ p.2}

theorem PartialRBA.ofTotal_carrier (A : Type u) [ResiduatedBooleanAlgebra A] :
    (PartialRBA.ofTotal A).carrier = A := rfl
theorem PartialRBA.ofTotal_mul {A : Type u} [ResiduatedBooleanAlgebra A]
    (a b : A) : (PartialRBA.ofTotal A).mul a b = some (a * b) := rfl
theorem PartialRBA.ofTotal_ldiv {A : Type u} [ResiduatedBooleanAlgebra A]
    (a b : A) :
    (PartialRBA.ofTotal A).ldiv a b = some (PaperLib.ResiduatedGroupoid.ldiv a b) := rfl
theorem PartialRBA.ofTotal_rdiv {A : Type u} [ResiduatedBooleanAlgebra A]
    (a b : A) :
    (PartialRBA.ofTotal A).rdiv a b = some (PaperLib.ResiduatedGroupoid.rdiv a b) := rfl
theorem PartialRBA.ofTotal_sup {A : Type u} [ResiduatedBooleanAlgebra A]
    (a b : A) : (PartialRBA.ofTotal A).sup a b = some (a ⊔ b) := rfl
theorem PartialRBA.ofTotal_inf {A : Type u} [ResiduatedBooleanAlgebra A]
    (a b : A) : (PartialRBA.ofTotal A).inf a b = some (a ⊓ b) := rfl
theorem PartialRBA.ofTotal_neg {A : Type u} [ResiduatedBooleanAlgebra A]
    (a : A) : (PartialRBA.ofTotal A).neg a = some aᶜ := rfl
theorem PartialRBA.ofTotal_one (A : Type u) [ResiduatedBooleanAlgebra A] :
    (PartialRBA.ofTotal A).one = (1 : A) := rfl
theorem PartialRBA.ofTotal_top (A : Type u) [ResiduatedBooleanAlgebra A] :
    (PartialRBA.ofTotal A).top = (⊤ : A) := rfl
theorem PartialRBA.ofTotal_bot (A : Type u) [ResiduatedBooleanAlgebra A] :
    (PartialRBA.ofTotal A).bot = (⊥ : A) := rfl
theorem PartialRBA.ofTotal_le {A : Type u} [ResiduatedBooleanAlgebra A]
    (a b : A) : (PartialRBA.ofTotal A).le a b ↔ a ≤ b := Iff.rfl

/-- The identity embedding of `PartialRBA.ofTotal A` into `A`. -/
def PartialRBA.ofTotalEmbedding (A : Type u) [ResiduatedBooleanAlgebra A] :
    (PartialRBA.ofTotal A).Embedding A where
  toFun := id
  injective := Function.injective_id
  map_one := rfl
  map_top := rfl
  map_bot := rfl
  map_mul _ _ _ h := (Option.some.inj h).symm
  map_ldiv _ _ _ h := (Option.some.inj h).symm
  map_rdiv _ _ _ h := (Option.some.inj h).symm
  map_sup _ _ _ h := (Option.some.inj h).symm
  map_inf _ _ _ h := (Option.some.inj h).symm
  map_neg _ _ h := (Option.some.inj h).symm
  map_le_iff _ _ := Iff.rfl

/-- Every total residuated Boolean algebra satisfies `HasTotalNeg`. -/
theorem PartialRBA.ofTotal_hasTotalNeg (A : Type u) [ResiduatedBooleanAlgebra A] :
    (PartialRBA.ofTotal A).HasTotalNeg := by
  unfold PartialRBA.HasTotalNeg
  dsimp [PartialRBA.ofTotal]
  intro a
  exact ⟨aᶜ, rfl, congrArg some sup_compl_eq_top, congrArg some inf_compl_eq_bot⟩

/-- Every total residuated Boolean algebra satisfies `HasUnitMul`. -/
theorem PartialRBA.ofTotal_hasUnitMul (A : Type u) [ResiduatedBooleanAlgebra A] :
    (PartialRBA.ofTotal A).HasUnitMul := by
  unfold PartialRBA.HasUnitMul
  dsimp [PartialRBA.ofTotal]
  intro a
  exact ⟨congrArg some (PaperLib.UnitalResiduatedGroupoid.one_mul_eq a),
    congrArg some (PaperLib.UnitalResiduatedGroupoid.mul_one_eq a)⟩

/-- Every total residuated Boolean algebra is a `PartialRBA`. -/
theorem PartialRBA.ofTotal_isPartialRBA (A : Type u) [ResiduatedBooleanAlgebra A] :
    (PartialRBA.ofTotal A).IsPartialRBA :=
  ⟨⟨A, inferInstance, ⟨PartialRBA.ofTotalEmbedding A⟩⟩, PartialRBA.ofTotal_hasTotalNeg A⟩

/-! ### Lattice filters and prime filters (Section 3.2, `example.tex:250-333`) -/

/-- Definition 3.6 (`example.tex:250-260`): nonempty lattice filters `(F1)`--`(F2)`, recalled via
Mathlib's `Order.PFilter L`. -/
abbrev LatticeFilter (L : Type u) [Lattice L] := Order.PFilter L

/-- Lemma 3.7 (`bool-filter`, `example.tex:279-282`): in a Boolean algebra, a proper filter `F` is
prime if and only if `a ∈ F ∨ aᶜ ∈ F` for all `a`. -/
theorem bool_filter_isPrime_iff {B : Type u} [BooleanAlgebra B] {F : Order.PFilter B}
    (hF : PaperLib.PFilter.IsProper F) :
    F.IsPrime ↔ ∀ a : B, a ∈ F ∨ aᶜ ∈ F :=
  PaperLib.PFilter.isPrime_iff_mem_or_compl hF

/-- Lemma 3.8 (`sep-filter-strong`, `example.tex:290-293`): in a distributive lattice, every filter
`F` omitting `b` extends to a prime filter `P ≥ F` omitting `b`. -/
theorem exists_prime_filter_superset_notMem {L : Type u} [DistribLattice L] (F : Order.PFilter L)
    {b : L} (hb : b ∉ F) :
    ∃ P : Order.PFilter L, P.IsPrime ∧ F ≤ P ∧ b ∉ P :=
  PaperLib.PFilter.exists_prime_ge_notMem F hb

/-- Corollary 3.9 (`sep-filter`, `example.tex:305-308`): in a distributive lattice, if `¬ a ≤ b`,
there exists a prime filter containing `a` and omitting `b`. -/
theorem exists_prime_filter_separating {L : Type u} [DistribLattice L] {a b : L}
    (h : ¬ a ≤ b) : ∃ F : Order.PFilter L, F.IsPrime ∧ a ∈ F ∧ b ∉ F :=
  PaperLib.PFilter.exists_prime_separating h

/-- First half of Lemma 3.10 (`product1prime`, `example.tex:314-333`): left prime filter extension
for `F * G ⊆ H`. -/
theorem exists_prime_filter_mul_left {B : Type u} [ResiduatedBooleanAlgebra B]
    {F G H : Order.PFilter B} (hH : H.IsPrime) (hmul : ∀ x ∈ F, ∀ y ∈ G, x * y ∈ H) :
    ∃ F' : Order.PFilter B, F'.IsPrime ∧ F ≤ F' ∧ ∀ x ∈ F', ∀ y ∈ G, x * y ∈ H :=
  PaperLib.ResiduatedBooleanAlgebra.exists_prime_mul_left hH hmul

/-- Second half of Lemma 3.10 (`product1prime`, `example.tex:314-333`): right prime filter
extension for `F * G ⊆ H`. -/
theorem exists_prime_filter_mul_right {B : Type u} [ResiduatedBooleanAlgebra B]
    {F G H : Order.PFilter B} (hH : H.IsPrime) (hmul : ∀ x ∈ F, ∀ y ∈ G, x * y ∈ H) :
    ∃ G' : Order.PFilter B, G'.IsPrime ∧ G ≤ G' ∧ ∀ x ∈ F, ∀ y ∈ G', x * y ∈ H :=
  PaperLib.ResiduatedBooleanAlgebra.exists_prime_mul_right hH hmul

/-- Lemma 3.10 (`product1prime`, `example.tex:314-317`): simultaneous left and right prime filter
extensions for `F * G ⊆ H`. -/
theorem exists_prime_filters_mul {B : Type u} [ResiduatedBooleanAlgebra B]
    {F G H : Order.PFilter B} (hH : H.IsPrime) (hmul : ∀ x ∈ F, ∀ y ∈ G, x * y ∈ H) :
    ∃ F' G' : Order.PFilter B, F'.IsPrime ∧ G'.IsPrime ∧ F ≤ F' ∧ G ≤ G' ∧
      (∀ x ∈ F', ∀ y ∈ G, x * y ∈ H) ∧ (∀ x ∈ F, ∀ y ∈ G', x * y ∈ H) :=
  PaperLib.ResiduatedBooleanAlgebra.exists_primes_mul hH hmul

/-! ### Partial prime filters (`example.tex:271-275`) -/

/-- A prime filter on a partial residuated Boolean algebra `B`, satisfying `(F1)`, `(F2')`, `(F3)`,
`⊤ ∈ F`, and `⊥ ∉ F`. -/
@[ext]
structure PartialPrimeFilter (B : PartialRBA.{u}) where
  /-- Underlying subset of `B.carrier`. -/
  carrier : Set B.carrier
  /-- `⊤` belongs to every prime filter. -/
  top_mem : B.top ∈ carrier
  /-- `⊥` does not belong to any prime filter (properness). -/
  bot_notMem : B.bot ∉ carrier
  /-- Upward closure `(F1)`. -/
  mem_of_le : ∀ {a b : B.carrier}, B.le a b → a ∈ carrier → b ∈ carrier
  /-- Partial meet closure `(F2')`. -/
  inf_mem : ∀ {a b c : B.carrier},
    a ∈ carrier → b ∈ carrier → B.inf a b = some c → c ∈ carrier
  /-- Partial primality `(F3)`. -/
  sup_mem : ∀ {a b c : B.carrier},
    B.sup a b = some c → c ∈ carrier → a ∈ carrier ∨ b ∈ carrier

/-- `SetLike` instance for partial prime filters. -/
instance PartialPrimeFilter.instSetLike {B : PartialRBA.{u}} :
    SetLike (PartialPrimeFilter B) B.carrier where
  coe F := F.carrier
  coe_injective _ _ h := PartialPrimeFilter.ext h

/-- Condition `(FB)` for partial prime filters when `B` has total Boolean negation
(`example.tex:266-269`): if `B.neg a = some na`, then `na ∈ F ↔ a ∉ F`. -/
theorem PartialPrimeFilter.neg_mem_iff {B : PartialRBA.{u}} (hneg : B.HasTotalNeg)
    (F : PartialPrimeFilter B) {a na : B.carrier} (hna : B.neg a = some na) :
    na ∈ F ↔ a ∉ F := by
  rcases hneg a with ⟨na', hna', hsup, hinf⟩
  have heq : na' = na := Option.some.inj (hna'.symm.trans hna)
  subst heq
  constructor
  · intro hnaF haF
    exact F.bot_notMem (F.inf_mem haF hnaF hinf)
  · intro haF
    exact (F.sup_mem hsup F.top_mem).resolve_left haF

/-- When `B` has total Boolean negation, two partial prime filters with one contained in the other
are equal. -/
theorem PartialPrimeFilter.eq_of_subset {B : PartialRBA.{u}} (hneg : B.HasTotalNeg)
    {F G : PartialPrimeFilter B} (hsub : ∀ a, a ∈ F → a ∈ G) : F = G := by
  ext a
  constructor
  · exact hsub a
  · intro haG
    by_contra haF
    rcases hneg a with ⟨na, hna, _, hinf⟩
    have hnaF : na ∈ F := (F.neg_mem_iff hneg hna).mpr haF
    have hnaG : na ∈ G := hsub na hnaF
    exact G.bot_notMem (G.inf_mem haG hnaG hinf)

/-- Pullback of a prime filter on a total residuated Boolean algebra `A` along a `PartialRBA`
embedding `e : B.Embedding A`. -/
@[expose]
def PartialPrimeFilter.comap {B : PartialRBA.{u}} {A : Type v} [ResiduatedBooleanAlgebra A]
    (e : B.Embedding A) (F : Order.PFilter A) (hF : F.IsPrime) : PartialPrimeFilter B where
  carrier := {a | e.toFun a ∈ F}
  top_mem := by
    change e.toFun B.top ∈ F
    rw [e.map_top]
    exact Order.PFilter.top_mem
  bot_notMem := by
    change e.toFun B.bot ∉ F
    rw [e.map_bot]
    exact PaperLib.PFilter.bot_notMem_of_isPrime hF
  mem_of_le hab ha := F.mem_of_le ((e.map_le_iff _ _).mpr hab) ha
  inf_mem ha hb hc := by
    change e.toFun _ ∈ F
    rw [e.map_inf _ _ _ hc]
    exact F.inf_mem ha hb
  sup_mem {a b c} hc hcF := by
    have hsup : e.toFun a ⊔ e.toFun b ∈ F := by
      rw [← e.map_sup a b c hc]
      exact hcF
    exact PaperLib.PFilter.mem_or_mem_of_isPrime hF hsup

@[simp, grind =]
theorem PartialPrimeFilter.mem_comap {B : PartialRBA.{u}} {A : Type v}
    [ResiduatedBooleanAlgebra A] (e : B.Embedding A) (F : Order.PFilter A) (hF : F.IsPrime)
    (a : B.carrier) : a ∈ PartialPrimeFilter.comap e F hF ↔ e.toFun a ∈ F := Iff.rfl

end Papers.arxiv_2501_00493

end
