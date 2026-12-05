module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tein van der Lugt, "An order-theoretic
   circuit syntax and characterisation of the concept lattice", arXiv:2507.05428 (v1),
   https://arxiv.org/abs/2507.05428. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_05428.ConceptCircuit

import Mathlib.Data.Fin.Basic

/-!
# The Basic Circuit and Dual Universal Characterisation

This module formalizes Subsection 3.2 (`\label{subsec:primitive-circuit}`) of Tein van der Lugt,
*"An order-theoretic circuit syntax and characterisation of the concept lattice"*
(`arXiv:2507.05428v1`):

1. **Basic gate subsets (`basicLeft G` and `basicRight G`, `\label{def:cls-circuit}`)**:
   `A_G := {a ∈ A | ¬∃! b ∈ B, G a b}` and
   `B_G := {b ∈ B | (¬∃! a ∈ A, G a b) ∨ ∀ a ∈ A, G a b → ∃! b' ∈ B, G a b'}`.
2. **The basic circuit `basicCircuit G` (`\label{def:cls-circuit}`)**:
   carried by `A_G ⊕ B_G` with `inl a ≤ inr b ↔ G a b` and discrete order on `A_G` and `B_G`,
   input map `λ_G` collapsing unique-child inputs to their unique output gate, and output map
   `μ_G` collapsing unique-parent outputs (whose parent is not unique-child) to their unique
   input gate.
3. **Connectivity and trivial endomorphism monoid (`\label{prop:cls-trivial-endomorphism-group}`)**:
   `basicCircuit_connectivity` (`G_{cls(G)} = G`), `basicCircuit_end_eq_id`
   (`End(cls(G)) = {id}`), together with the counterexample `naiveDisjointUnionCircuit` on
   `A ⊕ B` showing why edge-case pruning is necessary for trivial endomorphisms.
4. **Universal characterisation of `basicCircuit G` (`\label{thm:primitive-theorem}`,
   `\label{cor:basic-circuit}`)**:
   connectivity `G`, canonical outgoing morphisms `fromBasicCircuitHom : basicCircuit G → P`
   whenever `G ≤ G_P`, embedding property for every morphism `f : basicCircuit G → Q` when
   `G_Q = G`, uniqueness up to `CircuitIso`, the lower Galois adjoint
   `(basicCircuit, connectivity)`, and the sandwich characterisation
   `G_P = G ↔ basicCircuit G ≤ P ≤ conceptCircuit G`.
5. **Examples (`\label{ex:ccc}` and Example 32 / `figures/primitive/example-*.tikz`)**:
   strict separation `basicCircuit cccRelation < conceptCircuit cccRelation`, and the 7-gate
   isomorphism `primitiveExampleIsoBasicCircuit` for the 5×5 example relation.

## Main declarations

- `basicLeft`, `basicRight`, `BasicGate`, `basicInputMap`, `basicOutputMap`, `basicCircuit`
- `basicCircuit_connectivity`, `basicCircuit_end_eq_id`
- `naiveDisjointUnionCircuit`, `naiveDisjointUnionCircuit_nontrivial_end_exists`
- `fromBasicCircuitHom`, `basicCircuit_has_outgoing_hom`, `basicCircuit_hom_isEmbedding`,
  `basicCircuitHomToEmbedding`, `basicCircuit_exists_injective_hom`,
  `basicCircuit_unique_iso`, `main_basicCircuit_characterisation`
- `basicCircuit_le_iff`, `galoisConnection_basicCircuit_connectivity`,
  `connectivity_eq_iff_sandwich`
- `basicCircuit_cccRelation_lt_conceptCircuit`, `primitiveExampleRelation`,
  `primitiveExampleCircuit`, `primitiveExampleIsoBasicCircuit`

## Source correspondence

- `sections/faithful-circuits.tex`
  (`\label{subsec:primitive-circuit}`):
  - `\label{def:cls-circuit}`: `basicLeft`, `basicRight`, `BasicGate`, `basicInputMap`,
    `basicOutputMap`, `basicCircuit`
  - Example 32 (`figures/primitive/example-relation.tikz`,
    `figures/primitive/example-circuit.tikz`):
    `primitiveExampleRelation`, `primitiveExampleCircuit`, `primitiveExample_connectivity`,
    `primitiveExampleIsoBasicCircuit`
  - `\label{prop:cls-trivial-endomorphism-group}`: `basicCircuit_end_eq_id`,
    `naiveDisjointUnionCircuit`, `naiveDisjointUnionCircuit_nontrivial_end_exists`
  - `\label{thm:primitive-theorem}`: `basicCircuit_connectivity`, `fromBasicCircuitHom`,
    `basicCircuit_has_outgoing_hom`, `basicCircuit_hom_isEmbedding`,
    `basicCircuitHomToEmbedding`, `basicCircuit_exists_injective_hom`,
    `basicCircuit_unique_iso`, `main_basicCircuit_characterisation`
  - `\label{cor:basic-circuit}` and sandwich equivalence: `basicCircuit_le_iff`,
    `basicCircuit_mono`, `galoisConnection_basicCircuit_connectivity`,
    `connectivity_eq_iff_sandwich`
-/

@[expose] public section

namespace Papers.arxiv_2507_05428

universe uP uQ uK uA uB

/-! ### 1. Basic gate subsets and definition of `basicCircuit G` (`\label{def:cls-circuit}`) -/

section BasicDefinition

variable {A : Type uA} {B : Type uB}

/-- Left basic-gate subset `A_G := {a ∈ A | |Ch_G(a)| ≠ 1}` (Definition 31),
expressed without finiteness hypotheses as `{a : A | ¬∃! b : B, G a b}`. -/
def basicLeft (G : A → B → Prop) : Set A :=
  {a : A | ¬∃! b : B, G a b}

/-- Right basic-gate subset `B_G := {b ∈ B | |Pa_G(b)| ≠ 1 ∨ ∀ a ∈ Pa_G(b), |Ch_G(a)| = 1}`
(Definition 31). -/
def basicRight (G : A → B → Prop) : Set B :=
  {b : B | (¬∃! a : A, G a b) ∨ ∀ a : A, G a b → ∃! b' : B, G a b'}

@[simp, grind =]
theorem mem_basicLeft_iff {G : A → B → Prop} {a : A} :
    a ∈ basicLeft G ↔ ¬∃! b : B, G a b := Iff.rfl

@[simp, grind =]
theorem mem_basicRight_iff {G : A → B → Prop} {b : B} :
    b ∈ basicRight G ↔ (¬∃! a : A, G a b) ∨ ∀ a : A, G a b → ∃! b' : B, G a b' := Iff.rfl

/-- If `a` has a unique child `b`, then `b ∈ basicRight G`. -/
theorem unique_child_mem_basicRight {G : A → B → Prop} {a : A} {b : B}
    (ha : ∃! b' : B, G a b') (hab : G a b) : b ∈ basicRight G := by
  by_cases hpa : ∃! a' : A, G a' b
  · refine Or.inr fun a' ha'b ↦ ?_
    have heq : a' = a := hpa.unique ha'b hab
    exact heq ▸ ha
  · exact Or.inl hpa

/-- If `b ∉ basicRight G`, then `b` has a unique parent `a`, and every parent of `b` lies in
`basicLeft G`. -/
theorem unique_parent_mem_basicLeft {G : A → B → Prop} {b : B}
    (hb : b ∉ basicRight G) :
    (∃! a : A, G a b) ∧ ∀ a : A, G a b → a ∈ basicLeft G := by
  rw [mem_basicRight_iff, not_or, Classical.not_not] at hb
  refine ⟨hb.1, fun a hab ha_uniq ↦ hb.2 fun a' ha'b ↦ ?_⟩
  have heq : a' = a := hb.1.unique ha'b hab
  exact heq ▸ ha_uniq

/-- Gate carrier `A_G ⊕ B_G` of the basic circuit `basicCircuit G` (Definition 31). -/
abbrev BasicGate (G : A → B → Prop) : Type (max uA uB) :=
  {a : A // a ∈ basicLeft G} ⊕ {b : B // b ∈ basicRight G}

/-- Partial order relation on `BasicGate G`: discrete on `A_G` and `B_G`, with `inl a ≤ inr b`
iff `G a.1 b.1` (Definition 31). -/
def BasicGate.le (G : A → B → Prop) : BasicGate G → BasicGate G → Prop
  | .inl a₁, .inl a₂ => a₁ = a₂
  | .inl a, .inr b => G a.1 b.1
  | .inr _, .inl _ => False
  | .inr b₁, .inr b₂ => b₁ = b₂

instance instPartialOrderBasicGate (G : A → B → Prop) : PartialOrder (BasicGate G) where
  le := BasicGate.le G
  le_refl x := by cases x <;> rfl
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> cases z <;> simp only [BasicGate.le] at hxy hyz ⊢
    · exact hxy.trans hyz
    · subst hxy; exact hyz
    · subst hyz; exact hxy
    · exact hxy.trans hyz
  le_antisymm x y hxy hyx := by
    cases x <;> cases y <;> simp only [BasicGate.le] at hxy hyx ⊢
    · exact congrArg Sum.inl hxy
    · exact congrArg Sum.inr hxy

/-- Input map `λ_{cls(G)} : A → A_G ⊕ B_G` (Definition 31). -/
noncomputable def basicInputMap (G : A → B → Prop) (a : A) : BasicGate G :=
  @dite (BasicGate G) (a ∈ basicLeft G) (Classical.propDecidable _)
    (fun ha ↦ Sum.inl ⟨a, ha⟩)
    (fun ha ↦
      let hu : ∃! b : B, G a b := Classical.not_not.mp ha
      Sum.inr ⟨hu.choose, unique_child_mem_basicRight hu hu.choose_spec.1⟩)

/-- Output map `μ_{cls(G)} : B → A_G ⊕ B_G` (Definition 31). -/
noncomputable def basicOutputMap (G : A → B → Prop) (b : B) : BasicGate G :=
  @dite (BasicGate G) (b ∈ basicRight G) (Classical.propDecidable _)
    (fun hb ↦ Sum.inr ⟨b, hb⟩)
    (fun hb ↦
      let hu : ∃! a : A, G a b := (unique_parent_mem_basicLeft hb).1
      Sum.inl ⟨hu.choose, (unique_parent_mem_basicLeft hb).2 hu.choose hu.choose_spec.1⟩)

theorem basicInputMap_of_mem_basicLeft {G : A → B → Prop} {a : A} (ha : a ∈ basicLeft G) :
    basicInputMap G a = Sum.inl ⟨a, ha⟩ := by
  unfold basicInputMap
  exact dite_eq_left ha

theorem basicInputMap_of_unique_child {G : A → B → Prop} {a : A} {b : B}
    (ha : ∃! b' : B, G a b') (hab : G a b) :
    basicInputMap G a = Sum.inr ⟨b, unique_child_mem_basicRight ha hab⟩ := by
  have hnot : a ∉ basicLeft G := fun h ↦ h ha
  unfold basicInputMap
  rw [dite_eq_right hnot]
  dsimp only
  congr 1
  apply Subtype.ext
  exact (Classical.not_not.mp hnot).unique (Classical.not_not.mp hnot).choose_spec.1 hab

theorem basicOutputMap_of_mem_basicRight {G : A → B → Prop} {b : B} (hb : b ∈ basicRight G) :
    basicOutputMap G b = Sum.inr ⟨b, hb⟩ := by
  unfold basicOutputMap
  exact dite_eq_left hb

theorem basicOutputMap_of_unique_parent {G : A → B → Prop} {a : A} {b : B}
    (hb : b ∉ basicRight G) (hab : G a b) :
    basicOutputMap G b = Sum.inl ⟨a, (unique_parent_mem_basicLeft hb).2 a hab⟩ := by
  unfold basicOutputMap
  rw [dite_eq_right hb]
  dsimp only
  congr 1
  apply Subtype.ext
  exact (unique_parent_mem_basicLeft hb).1.unique
    (unique_parent_mem_basicLeft hb).1.choose_spec.1 hab

/-- The basic circuit `cls(G)` associated to a binary relation `G : A → B → Prop`
(Definition 31). -/
noncomputable def basicCircuit (G : A → B → Prop) : Circuit.{max uA uB} A B where
  Carrier := BasicGate G
  inputMap := basicInputMap G
  outputMap := basicOutputMap G

@[simp, grind =]
theorem basicCircuit_inputMap (G : A → B → Prop) (a : A) :
    (basicCircuit G).inputMap a = basicInputMap G a := rfl

@[simp, grind =]
theorem basicCircuit_outputMap (G : A → B → Prop) (b : B) :
    (basicCircuit G).outputMap b = basicOutputMap G b := rfl

end BasicDefinition

/-! ### 2. Connectivity and trivial endomorphism monoid
(`\label{prop:cls-trivial-endomorphism-group}`) -/

section BasicProperties

variable {A : Type uA} {B : Type uB}

/-- Property (i) of Theorem 34: `basicCircuit G` has connectivity `G`. -/
theorem basicCircuit_connectivity (G : A → B → Prop) :
    (basicCircuit G).connectivity = G := by
  ext a b
  change BasicGate.le G (basicInputMap G a) (basicOutputMap G b) ↔ G a b
  by_cases ha : a ∈ basicLeft G <;> by_cases hb : b ∈ basicRight G
  · rw [basicInputMap_of_mem_basicLeft ha, basicOutputMap_of_mem_basicRight hb]
    rfl
  · obtain ⟨hu, hpa⟩ := unique_parent_mem_basicLeft hb
    rw [basicInputMap_of_mem_basicLeft ha]
    refine ⟨fun hle ↦ ?_, fun hab ↦ ?_⟩
    · rw [basicOutputMap_of_unique_parent hb hu.choose_spec.1] at hle
      change (⟨a, ha⟩ : {x : A // x ∈ basicLeft G}) = ⟨hu.choose, _⟩ at hle
      have heq : a = hu.choose := congrArg Subtype.val hle
      exact heq ▸ hu.choose_spec.1
    · rw [basicOutputMap_of_unique_parent hb hab]
      rfl
  · have hu : ∃! b' : B, G a b' := Classical.not_not.mp ha
    rw [basicOutputMap_of_mem_basicRight hb]
    refine ⟨fun hle ↦ ?_, fun hab ↦ ?_⟩
    · rw [basicInputMap_of_unique_child hu hu.choose_spec.1] at hle
      change (⟨hu.choose, _⟩ : {y : B // y ∈ basicRight G}) = ⟨b, hb⟩ at hle
      have heq : hu.choose = b := congrArg Subtype.val hle
      exact heq ▸ hu.choose_spec.1
    · rw [basicInputMap_of_unique_child hu hab]
      rfl
  · have huA : ∃! b' : B, G a b' := Classical.not_not.mp ha
    obtain ⟨huB, _⟩ := unique_parent_mem_basicLeft hb
    rw [basicInputMap_of_unique_child huA huA.choose_spec.1,
      basicOutputMap_of_unique_parent hb huB.choose_spec.1]
    refine ⟨False.elim, fun hab ↦ hb (unique_child_mem_basicRight huA hab)⟩

/-- Each circuit endomorphism of `basicCircuit G` is the identity morphism
(Proposition 33). -/
theorem basicCircuit_end_eq_id (G : A → B → Prop)
    (f : CircuitHom (basicCircuit G) (basicCircuit G)) :
    f = CircuitHom.id (basicCircuit G) := by
  ext x
  rcases x with a | b
  · have hle : Sum.inl a ≤ f (Sum.inl a) := by
      have hin := f.map_input a.1
      rwa [basicCircuit_inputMap, basicInputMap_of_mem_basicLeft a.2] at hin
    cases hfx : f (Sum.inl a) with
    | inl a' =>
        rw [hfx] at hle
        change a = a' at hle
        exact congrArg Sum.inl hle.symm
    | inr b =>
        rw [hfx] at hle
        change G a.1 b.1 at hle
        exfalso
        apply a.2
        refine ⟨b.1, hle, fun b' hab' ↦ ?_⟩
        have hconn : (basicCircuit G).inputMap a.1 ≤ (basicCircuit G).outputMap b' :=
          (congrFun (congrFun (basicCircuit_connectivity G) a.1) b').mpr hab'
        have hmono : f ((basicCircuit G).inputMap a.1) ≤ f ((basicCircuit G).outputMap b') :=
          f.monotone hconn
        rw [basicCircuit_inputMap, basicInputMap_of_mem_basicLeft a.2, hfx] at hmono
        have hout : Sum.inr b ≤ (basicCircuit G).outputMap b' := hmono.trans (f.map_output b')
        by_cases hb' : b' ∈ basicRight G
        · rw [basicCircuit_outputMap, basicOutputMap_of_mem_basicRight hb'] at hout
          change b = ⟨b', hb'⟩ at hout
          exact (congrArg Subtype.val hout).symm
        · obtain ⟨huB, _⟩ := unique_parent_mem_basicLeft hb'
          rw [basicCircuit_outputMap, basicOutputMap_of_unique_parent hb' huB.choose_spec.1] at hout
          exact False.elim hout
  · have hle : f (Sum.inr b) ≤ Sum.inr b := by
      have hout := f.map_output b.1
      rwa [basicCircuit_outputMap, basicOutputMap_of_mem_basicRight b.2] at hout
    cases hfx : f (Sum.inr b) with
    | inr b' =>
        rw [hfx] at hle
        change b' = b at hle
        exact congrArg Sum.inr hle
    | inl a =>
        rw [hfx] at hle
        change G a.1 b.1 at hle
        exfalso
        have huA : ∃! a' : A, G a' b.1 := by
          refine ⟨a.1, hle, fun a' ha'b ↦ ?_⟩
          have hconn : (basicCircuit G).inputMap a' ≤ (basicCircuit G).outputMap b.1 :=
            (congrFun (congrFun (basicCircuit_connectivity G) a') b.1).mpr ha'b
          have hmono : f ((basicCircuit G).inputMap a') ≤ f ((basicCircuit G).outputMap b.1) :=
            f.monotone hconn
          rw [basicCircuit_outputMap, basicOutputMap_of_mem_basicRight b.2, hfx] at hmono
          have hin : (basicCircuit G).inputMap a' ≤ Sum.inl a := (f.map_input a').trans hmono
          by_cases ha' : a' ∈ basicLeft G
          · rw [basicCircuit_inputMap, basicInputMap_of_mem_basicLeft ha'] at hin
            change (⟨a', ha'⟩ : {x : A // x ∈ basicLeft G}) = a at hin
            exact congrArg Subtype.val hin
          · have hu' : ∃! b' : B, G a' b' := Classical.not_not.mp ha'
            rw [basicCircuit_inputMap, basicInputMap_of_unique_child hu' hu'.choose_spec.1] at hin
            exact False.elim hin
        rcases b.2 with hnot | hall
        · exact hnot huA
        · exact a.2 (hall a.1 hle)

/-- Naive disjoint-union circuit `(A ⊕ B, ≤, Sum.inl, Sum.inr)` discussed before Definition 31:
it has connectivity `G` but does not in general have a trivial endomorphism monoid. -/
def naiveDisjointUnionCircuit (G : A → B → Prop) : Circuit.{max uA uB} A B where
  Carrier := A ⊕ B
  partialOrder :=
    { le := fun x y ↦ match x, y with
        | .inl a₁, .inl a₂ => a₁ = a₂
        | .inl a, .inr b => G a b
        | .inr _, .inl _ => False
        | .inr b₁, .inr b₂ => b₁ = b₂
      le_refl := fun x ↦ by cases x <;> rfl
      le_trans := fun x y z hxy hyz ↦ by
        cases x <;> cases y <;> cases z <;> dsimp at hxy hyz ⊢
        · exact hxy.trans hyz
        · subst hxy; exact hyz
        · subst hyz; exact hxy
        · exact hxy.trans hyz
      le_antisymm := fun x y hxy hyx ↦ by
        cases x <;> cases y <;> dsimp at hxy hyx ⊢
        · exact congrArg Sum.inl hxy
        · exact congrArg Sum.inr hxy }
  inputMap := Sum.inl
  outputMap := Sum.inr

theorem naiveDisjointUnionCircuit_connectivity (G : A → B → Prop) :
    (naiveDisjointUnionCircuit G).connectivity = G := rfl

/-- Counterexample showing that `naiveDisjointUnionCircuit` can have a non-identity endomorphism
(remark before Proposition 33): on `A = Unit`, `B = Unit` with `G () () = True`, collapsing both
gates to `Sum.inr ()` is a non-identity circuit endomorphism. -/
theorem naiveDisjointUnionCircuit_nontrivial_end_exists :
    let G : Unit → Unit → Prop := fun _ _ ↦ True
    ∃ f : CircuitHom (naiveDisjointUnionCircuit G) (naiveDisjointUnionCircuit G),
      f ≠ CircuitHom.id (naiveDisjointUnionCircuit G) := by
  intro G
  let f : CircuitHom (naiveDisjointUnionCircuit G) (naiveDisjointUnionCircuit G) :=
    { toFun := fun _ ↦ Sum.inr ()
      monotone' := fun _ _ _ ↦ rfl
      map_input' := fun _ ↦ trivial
      map_output' := fun _ ↦ rfl }
  refine ⟨f, fun h ↦ ?_⟩
  have h0 := congrArg (fun g : CircuitHom (naiveDisjointUnionCircuit G) _ ↦ g (Sum.inl ())) h
  cases h0

end BasicProperties

/-! ### 3. Universal characterisation of `basicCircuit G` (`\label{thm:primitive-theorem}`) -/

section BasicUniversal

variable {A : Type uA} {B : Type uB}

/-- Canonical outgoing morphism `basicCircuit G → P` whenever `G ≤ P.connectivity`, mapping
`inl a ↦ λ_P(a)` for `a ∈ A_G` and `inr b ↦ μ_P(b)` for `b ∈ B_G` (Theorem 34). -/
def fromBasicCircuitHom (G : A → B → Prop) {P : Circuit.{uP} A B}
    (hP : G ≤ P.connectivity) : CircuitHom (basicCircuit G) P where
  toFun
    | .inl a => P.inputMap a.1
    | .inr b => P.outputMap b.1
  monotone' x y hxy := by
    cases x <;> cases y
    · exact le_of_eq (congrArg (fun z : {a : A // a ∈ basicLeft G} ↦ P.inputMap z.1) hxy)
    · exact hP _ _ hxy
    · exact False.elim hxy
    · exact le_of_eq (congrArg (fun z : {b : B // b ∈ basicRight G} ↦ P.outputMap z.1) hxy)
  map_input' a := by
    by_cases ha : a ∈ basicLeft G
    · rw [basicCircuit_inputMap, basicInputMap_of_mem_basicLeft ha]
    · have hu : ∃! b : B, G a b := Classical.not_not.mp ha
      rw [basicCircuit_inputMap, basicInputMap_of_unique_child hu hu.choose_spec.1]
      exact hP a hu.choose hu.choose_spec.1
  map_output' b := by
    by_cases hb : b ∈ basicRight G
    · rw [basicCircuit_outputMap, basicOutputMap_of_mem_basicRight hb]
    · obtain ⟨hu, _⟩ := unique_parent_mem_basicLeft hb
      rw [basicCircuit_outputMap, basicOutputMap_of_unique_parent hb hu.choose_spec.1]
      exact hP hu.choose b hu.choose_spec.1

/-- Property (ii) of Theorem 34: any circuit `P` with connectivity `G ≤ G_P` admits a morphism
`basicCircuit G → P`. -/
theorem basicCircuit_has_outgoing_hom (G : A → B → Prop) (P : Circuit.{uP} A B)
    (hP : G ≤ P.connectivity) : Nonempty (CircuitHom (basicCircuit G) P) :=
  ⟨fromBasicCircuitHom G hP⟩

/-- Final claim of Theorem 34: for any circuit `Q` admitting outgoing morphisms into every
circuit `P` with `G ≤ G_P`, every circuit morphism `f : basicCircuit G → Q` reflects the partial
order and is thus an embedding. -/
theorem basicCircuit_hom_isEmbedding {G : A → B → Prop} {Q : Circuit.{uQ} A B}
    (hQ2 : ∀ P : Circuit.{max uA uB} A B, G ≤ P.connectivity → Nonempty (CircuitHom Q P))
    (f : CircuitHom (basicCircuit G) Q) :
    ∀ p₁ p₂ : basicCircuit G, f p₁ ≤ f p₂ → p₁ ≤ p₂ := by
  obtain ⟨g⟩ := hQ2 (basicCircuit G) (basicCircuit_connectivity G).symm.le
  have hgf : g.comp f = CircuitHom.id (basicCircuit G) :=
    basicCircuit_end_eq_id G (g.comp f)
  intro p₁ p₂ hle
  have hcomp : g (f p₁) ≤ g (f p₂) := g.monotone hle
  have h1 : g (f p₁) = p₁ := congrArg (fun h : CircuitHom (basicCircuit G) _ ↦ h p₁) hgf
  have h2 : g (f p₂) = p₂ := congrArg (fun h : CircuitHom (basicCircuit G) _ ↦ h p₂) hgf
  rwa [h1, h2] at hcomp

/-- Packages any morphism `f : basicCircuit G → Q` into a `CircuitEmbedding` when `Q` satisfies
property (ii) of Theorem 34. -/
def basicCircuitHomToEmbedding {G : A → B → Prop} {Q : Circuit.{uQ} A B}
    (hQ2 : ∀ P : Circuit.{max uA uB} A B, G ≤ P.connectivity → Nonempty (CircuitHom Q P))
    (f : CircuitHom (basicCircuit G) Q) :
    CircuitEmbedding (basicCircuit G) Q where
  __ := f
  le_of_le' := basicCircuit_hom_isEmbedding hQ2 f

/-- Property (iii) of Theorem 34: if `Q` satisfies (i) and (ii), there exists an injective
morphism `basicCircuit G → Q` (in fact an embedding). -/
theorem basicCircuit_exists_injective_hom {G : A → B → Prop} {Q : Circuit.{uQ} A B}
    (hQ1 : Q.connectivity = G)
    (hQ2 : ∀ P : Circuit.{max uA uB} A B, G ≤ P.connectivity → Nonempty (CircuitHom Q P)) :
    ∃ f : CircuitHom (basicCircuit G) Q, Function.Injective f := by
  obtain ⟨f⟩ := basicCircuit_has_outgoing_hom G Q hQ1.symm.le
  exact ⟨f, (basicCircuitHomToEmbedding hQ2 f).injective⟩

/-- Uniqueness up to circuit isomorphism (Theorem 34): any circuit `Q` satisfying (i)
`Q.connectivity = G` and (iii) an injective morphism into every circuit satisfying (i) and (ii) is
circuit-isomorphic to `basicCircuit G`. -/
theorem basicCircuit_unique_iso {G : A → B → Prop} {Q : Circuit.{uQ} A B}
    (hQ1 : Q.connectivity = G)
    (hQ3 : ∀ Q' : Circuit.{max uA uB} A B, Q'.connectivity = G →
      (∀ P : Circuit.{max uA uB} A B, G ≤ P.connectivity → Nonempty (CircuitHom Q' P)) →
      ∃ f : CircuitHom Q Q', Function.Injective f) :
    Nonempty (CircuitIso Q (basicCircuit G)) := by
  obtain ⟨f, hf_inj⟩ :=
    hQ3 (basicCircuit G) (basicCircuit_connectivity G) (basicCircuit_has_outgoing_hom G)
  obtain ⟨g⟩ := basicCircuit_has_outgoing_hom G Q hQ1.symm.le
  have hcomp : f.comp g = CircuitHom.id (basicCircuit G) :=
    basicCircuit_end_eq_id G (f.comp g)
  have hgf : ∀ q : Q, g (f q) = q := fun q ↦ by
    apply hf_inj
    change (f.comp g) (f q) = f q
    rw [hcomp]
    rfl
  have hfg : ∀ x : basicCircuit G, f (g x) = x := fun x ↦
    congrArg (fun h : CircuitHom (basicCircuit G) _ ↦ h x) hcomp
  exact ⟨⟨f, g, hgf, hfg⟩⟩

/-- Combined statement of Theorem 34: `basicCircuit G` satisfies (i)–(iii), every morphism out
of `basicCircuit G` to a circuit satisfying (i) and (ii) is an embedding, and any circuit satisfying
(i)–(iii) is circuit-isomorphic to `basicCircuit G`. -/
theorem main_basicCircuit_characterisation (G : A → B → Prop) :
    (basicCircuit G).connectivity = G ∧
    (∀ P : Circuit.{uP} A B, G ≤ P.connectivity →
      Nonempty (CircuitHom (basicCircuit G) P)) ∧
    (∀ Q : Circuit.{uQ} A B, Q.connectivity = G →
      (∀ P : Circuit.{max uA uB} A B, G ≤ P.connectivity → Nonempty (CircuitHom Q P)) →
      ∃ f : CircuitHom (basicCircuit G) Q, Function.Injective f) ∧
    (∀ (Q : Circuit.{uQ} A B), Q.connectivity = G →
      (∀ P : Circuit.{max uA uB} A B, G ≤ P.connectivity → Nonempty (CircuitHom Q P)) →
      ∀ f : CircuitHom (basicCircuit G) Q,
        ∀ p₁ p₂ : basicCircuit G, f p₁ ≤ f p₂ → p₁ ≤ p₂) ∧
    (∀ Q : Circuit.{uQ} A B,
      Q.connectivity = G →
      (∀ P : Circuit.{max uA uB} A B, G ≤ P.connectivity → Nonempty (CircuitHom Q P)) →
      (∀ Q' : Circuit.{max uA uB} A B, Q'.connectivity = G →
        (∀ P : Circuit.{max uA uB} A B, G ≤ P.connectivity → Nonempty (CircuitHom Q' P)) →
        ∃ f : CircuitHom Q Q', Function.Injective f) →
      Nonempty (CircuitIso Q (basicCircuit G))) :=
  ⟨basicCircuit_connectivity G,
    fun P hP ↦ basicCircuit_has_outgoing_hom G P hP,
    fun _ hQ1 hQ2 ↦ basicCircuit_exists_injective_hom hQ1 hQ2,
    fun _ _ hQ2 f ↦ basicCircuit_hom_isEmbedding hQ2 f,
    fun _ hQ1 _ hQ3 ↦ basicCircuit_unique_iso hQ1 hQ3⟩

/-- Characterization of expressivity above `basicCircuit G` (Corollary 35):
`G ≤ G_P ↔ basicCircuit G ≤ P`. -/
theorem basicCircuit_le_iff (G : A → B → Prop) (P : Circuit.{uP} A B) :
    G ≤ P.connectivity ↔ Circuit.Le (basicCircuit G) P := by
  refine ⟨fun h ↦ basicCircuit_has_outgoing_hom G P h, fun ⟨f⟩ ↦ ?_⟩
  exact (basicCircuit_connectivity G).symm.le.trans f.connectivity_le

/-- `G ↦ basicCircuit G` is monotone with respect to `Circuit.Le` (Corollary 35). -/
theorem basicCircuit_mono {G₁ G₂ : A → B → Prop} (h : G₁ ≤ G₂) :
    Circuit.Le (basicCircuit G₁) (basicCircuit G₂) :=
  (basicCircuit_le_iff G₁ (basicCircuit G₂)).1
    (h.trans (basicCircuit_connectivity G₂).symm.le)

/-- `basicCircuit` is lower Galois adjoint to `Circuit.connectivity` at universe `max uA uB`
(Corollary 35). -/
theorem galoisConnection_basicCircuit_connectivity (A : Type uA) (B : Type uB) :
    GaloisConnection
      basicCircuit
      (Circuit.connectivity : Circuit.{max uA uB} A B → A → B → Prop) :=
  fun G P ↦ (basicCircuit_le_iff G P).symm

/-- Sandwich characterisation of connectivity (Subsection 3.2):
`P.connectivity = G ↔ basicCircuit G ≤ P ∧ P ≤ conceptCircuit G`. -/
theorem connectivity_eq_iff_sandwich (P : Circuit.{uP} A B) (G : A → B → Prop) :
    P.connectivity = G ↔
      Circuit.Le (basicCircuit G) P ∧ Circuit.Le P (conceptCircuit G) := by
  rw [← basicCircuit_le_iff G P, ← le_conceptCircuit_iff P G]
  exact ⟨fun h ↦ ⟨h.symm.le, h.le⟩, fun ⟨h₁, h₂⟩ ↦ le_antisymm h₂ h₁⟩

end BasicUniversal

/-! ### 4. Examples (`\label{ex:ccc}` separation and `figures/primitive/example-*.tikz`) -/

section BasicExamples

private theorem fin5_cases (i : Fin 5) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  rcases i with ⟨_ | _ | _ | _ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · omega

/-- Strict separation `basicCircuit cccRelation < conceptCircuit cccRelation` (Example 22):
the basic circuit embeds into the concept lattice circuit, while no morphism exists in the
reverse direction. -/
theorem basicCircuit_cccRelation_lt_conceptCircuit :
    basicCircuit cccRelation < conceptCircuit cccRelation := by
  refine lt_iff_le_not_ge.2 ⟨?_, ?_⟩
  · exact (basicCircuit_le_iff cccRelation (conceptCircuit cccRelation)).1
      (conceptCircuit_connectivity cccRelation).symm.le
  · rintro ⟨f⟩
    obtain ⟨g⟩ := basicCircuit_has_outgoing_hom cccRelation cccClassicalCircuit
      cccClassical_connectivity.symm.le
    exact isEmpty_circuitHom_cccDiamond_cccClassical.false
      (g.comp (f.comp cccDiamondIsoConceptCircuit.toHom))

/-- The 5×5 relation `G` from `figures/primitive/example-relation.tikz`:
edges `(a₁, b₂)`, `(a₂, b₂)`, `(a₂, b₃)`, `(a₃, b₂)`, `(a₃, b₃)`, `(a₃, b₄)`, `(a₅, b₅)`
indexed by `Fin 5`. -/
def primitiveExampleRelation (a b : Fin 5) : Prop :=
  (a = 0 ∧ b = 1) ∨
  (a = 1 ∧ (b = 1 ∨ b = 2)) ∨
  (a = 2 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨
  (a = 4 ∧ b = 4)

/-- The 7 gates of `figures/primitive/example-circuit.tikz`:
lower gates `a₂, a₃, a₄` and upper gates `b₁, b₂, b₃, b₅`. -/
inductive PrimitiveExampleGate : Type
  | a2 | a3 | a4 | b1 | b2 | b3 | b5
  deriving DecidableEq

/-- Canonical embedding of `PrimitiveExampleGate` into `Fin 7`. -/
def PrimitiveExampleGate.toFin : PrimitiveExampleGate → Fin 7
  | .a2 => 0
  | .a3 => 1
  | .a4 => 2
  | .b1 => 3
  | .b2 => 4
  | .b3 => 5
  | .b5 => 6

theorem PrimitiveExampleGate.toFin_injective : Function.Injective PrimitiveExampleGate.toFin
  | .a2, .a2, _ => rfl
  | .a3, .a3, _ => rfl
  | .a4, .a4, _ => rfl
  | .b1, .b1, _ => rfl
  | .b2, .b2, _ => rfl
  | .b3, .b3, _ => rfl
  | .b5, .b5, _ => rfl

instance instFinitePrimitiveExampleGate : Finite PrimitiveExampleGate :=
  Finite.intro {
    toFun := PrimitiveExampleGate.toFin
    invFun := fun i ↦
      if i.val = 0 then .a2
      else if i.val = 1 then .a3
      else if i.val = 2 then .a4
      else if i.val = 3 then .b1
      else if i.val = 4 then .b2
      else if i.val = 5 then .b3
      else .b5
    left_inv := fun x ↦ by cases x <;> rfl
    right_inv := fun i ↦ by
      rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | n, hn⟩
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · omega
  }

/-- Partial order on `PrimitiveExampleGate` matching `figures/primitive/example-circuit.tikz`:
`a₂ < b₂, b₃` and `a₃ < b₂, b₃`, while `a₄, b₁, b₅` are isolated. -/
def primitiveExampleLE : PrimitiveExampleGate → PrimitiveExampleGate → Bool
  | .a2, .a2 => true
  | .a2, .b2 => true
  | .a2, .b3 => true
  | .a3, .a3 => true
  | .a3, .b2 => true
  | .a3, .b3 => true
  | .a4, .a4 => true
  | .b1, .b1 => true
  | .b2, .b2 => true
  | .b3, .b3 => true
  | .b5, .b5 => true
  | _, _ => false

instance instPartialOrderPrimitiveExampleGate : PartialOrder PrimitiveExampleGate where
  le x y := primitiveExampleLE x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide

/-- The 7-gate circuit `cls(G)` from `figures/primitive/example-circuit.tikz`. -/
def primitiveExampleCircuit : Circuit (Fin 5) (Fin 5) where
  Carrier := PrimitiveExampleGate
  inputMap a :=
    if a.val = 0 then .b2
    else if a.val = 1 then .a2
    else if a.val = 2 then .a3
    else if a.val = 3 then .a4
    else .b5
  outputMap b :=
    if b.val = 0 then .b1
    else if b.val = 1 then .b2
    else if b.val = 2 then .b3
    else if b.val = 3 then .a3
    else .b5

instance instFinitePrimitiveExampleCircuit : Finite primitiveExampleCircuit :=
  instFinitePrimitiveExampleGate

theorem primitiveExample_connectivity :
    primitiveExampleCircuit.connectivity = primitiveExampleRelation := by
  ext a b
  change primitiveExampleLE (primitiveExampleCircuit.inputMap a)
    (primitiveExampleCircuit.outputMap b) = true ↔ primitiveExampleRelation a b
  rcases fin5_cases a with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases b with rfl | rfl | rfl | rfl | rfl <;>
    dsimp [primitiveExampleCircuit, primitiveExampleRelation, primitiveExampleLE] <;> decide

/-- The 7-gate circuit `primitiveExampleCircuit` (`figures/primitive/example-circuit.tikz`) is
circuit-isomorphic to `basicCircuit primitiveExampleRelation`. -/
theorem primitiveExampleIsoBasicCircuit :
    Nonempty (CircuitIso primitiveExampleCircuit (basicCircuit primitiveExampleRelation)) := by
  have ha0_not : (0 : Fin 5) ∉ basicLeft primitiveExampleRelation := by
    intro h
    apply h
    refine ⟨1, Or.inl ⟨rfl, rfl⟩, fun b hb ↦ ?_⟩
    rcases fin5_cases b with rfl | rfl | rfl | rfl | rfl <;>
      simp only [primitiveExampleRelation] at hb <;> first | rfl | cases hb <;> contradiction
  have ha1 : (1 : Fin 5) ∈ basicLeft primitiveExampleRelation := by
    intro hu
    have h12 : (1 : Fin 5) = 2 :=
      hu.unique (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)) (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))
    exact absurd h12 (by decide)
  have ha2 : (2 : Fin 5) ∈ basicLeft primitiveExampleRelation := by
    intro hu
    have h12 : (1 : Fin 5) = 2 :=
      hu.unique (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)))
        (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)))
    exact absurd h12 (by decide)
  have ha3 : (3 : Fin 5) ∈ basicLeft primitiveExampleRelation := by
    rintro ⟨b, hb, _⟩
    rcases fin5_cases b with rfl | rfl | rfl | rfl | rfl <;>
      simp only [primitiveExampleRelation] at hb <;> cases hb <;> contradiction
  have ha4_not : (4 : Fin 5) ∉ basicLeft primitiveExampleRelation := by
    intro h
    apply h
    refine ⟨4, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), fun b hb ↦ ?_⟩
    rcases fin5_cases b with rfl | rfl | rfl | rfl | rfl <;>
      simp only [primitiveExampleRelation] at hb <;> first | rfl | cases hb <;> contradiction
  have hb0 : (0 : Fin 5) ∈ basicRight primitiveExampleRelation := by
    refine Or.inl ?_
    rintro ⟨a, ha, _⟩
    rcases fin5_cases a with rfl | rfl | rfl | rfl | rfl <;>
      simp only [primitiveExampleRelation] at ha <;> cases ha <;> contradiction
  have hb1 : (1 : Fin 5) ∈ basicRight primitiveExampleRelation := by
    refine Or.inl fun hu ↦ ?_
    have h01 : (0 : Fin 5) = 1 :=
      hu.unique (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
    exact absurd h01 (by decide)
  have hb2 : (2 : Fin 5) ∈ basicRight primitiveExampleRelation := by
    refine Or.inl fun hu ↦ ?_
    have h12 : (1 : Fin 5) = 2 :=
      hu.unique (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))
        (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)))
    exact absurd h12 (by decide)
  have hb3_not : (3 : Fin 5) ∉ basicRight primitiveExampleRelation := by
    rintro (hnot | hall)
    · apply hnot
      refine ⟨2, Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩)), fun a ha ↦ ?_⟩
      rcases fin5_cases a with rfl | rfl | rfl | rfl | rfl <;>
        simp only [primitiveExampleRelation] at ha <;> first | rfl | cases ha <;> contradiction
    · exact ha2 (hall 2 (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩))))
  have hb4 : (4 : Fin 5) ∈ basicRight primitiveExampleRelation := by
    refine Or.inr fun a ha ↦ ?_
    rcases fin5_cases a with rfl | rfl | rfl | rfl | rfl
    · simp only [primitiveExampleRelation] at ha; cases ha <;> contradiction
    · simp only [primitiveExampleRelation] at ha; cases ha <;> contradiction
    · simp only [primitiveExampleRelation] at ha; cases ha <;> contradiction
    · simp only [primitiveExampleRelation] at ha; cases ha <;> contradiction
    · exact Classical.not_not.mp ha4_not
  let phi : PrimitiveExampleGate → BasicGate primitiveExampleRelation
    | .a2 => Sum.inl ⟨1, ha1⟩
    | .a3 => Sum.inl ⟨2, ha2⟩
    | .a4 => Sum.inl ⟨3, ha3⟩
    | .b1 => Sum.inr ⟨0, hb0⟩
    | .b2 => Sum.inr ⟨1, hb1⟩
    | .b3 => Sum.inr ⟨2, hb2⟩
    | .b5 => Sum.inr ⟨4, hb4⟩
  have hinj : Function.Injective phi := by
    intro x y hxy
    cases x <;> cases y <;> simp only [phi, Sum.inl.injEq, Sum.inr.injEq, Subtype.mk.injEq] at hxy
    all_goals first | rfl | cases hxy
  have hsurj : Function.Surjective phi := by
    rintro (⟨a, ha⟩ | ⟨b, hb⟩)
    · rcases fin5_cases a with rfl | rfl | rfl | rfl | rfl
      · exact absurd ha ha0_not
      · exact ⟨.a2, rfl⟩
      · exact ⟨.a3, rfl⟩
      · exact ⟨.a4, rfl⟩
      · exact absurd ha ha4_not
    · rcases fin5_cases b with rfl | rfl | rfl | rfl | rfl
      · exact ⟨.b1, rfl⟩
      · exact ⟨.b2, rfl⟩
      · exact ⟨.b3, rfl⟩
      · exact absurd hb hb3_not
      · exact ⟨.b5, rfl⟩
  have hrefl : ∀ x y : PrimitiveExampleGate, phi x ≤ phi y ↔ x ≤ y := by
    intro x y
    change BasicGate.le primitiveExampleRelation (phi x) (phi y) ↔
      primitiveExampleLE x y = true
    cases x <;> cases y <;>
      dsimp [phi, BasicGate.le, primitiveExampleRelation, primitiveExampleLE] <;>
      simp only [Subtype.ext_iff, Bool.false_eq_true] <;> decide
  have hinp : ∀ a : Fin 5,
      phi (primitiveExampleCircuit.inputMap a) =
        (basicCircuit primitiveExampleRelation).inputMap a := by
    intro a
    rw [basicCircuit_inputMap]
    rcases fin5_cases a with rfl | rfl | rfl | rfl | rfl
    · symm
      exact (basicInputMap_of_unique_child (Classical.not_not.mp ha0_not)
        (Or.inl ⟨rfl, rfl⟩)).trans (by simp [phi, primitiveExampleCircuit])
    · exact (basicInputMap_of_mem_basicLeft ha1).symm
    · exact (basicInputMap_of_mem_basicLeft ha2).symm
    · exact (basicInputMap_of_mem_basicLeft ha3).symm
    · symm
      exact (basicInputMap_of_unique_child (Classical.not_not.mp ha4_not)
        (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))).trans (by simp [phi, primitiveExampleCircuit])
  have hout : ∀ b : Fin 5,
      phi (primitiveExampleCircuit.outputMap b) =
        (basicCircuit primitiveExampleRelation).outputMap b := by
    intro b
    rw [basicCircuit_outputMap]
    rcases fin5_cases b with rfl | rfl | rfl | rfl | rfl
    · exact (basicOutputMap_of_mem_basicRight hb0).symm
    · exact (basicOutputMap_of_mem_basicRight hb1).symm
    · exact (basicOutputMap_of_mem_basicRight hb2).symm
    · symm
      exact (basicOutputMap_of_unique_parent hb3_not
        (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩)))).trans
        (by simp [phi, primitiveExampleCircuit])
    · exact (basicOutputMap_of_mem_basicRight hb4).symm
  let eqv := Equiv.ofBijective phi ⟨hinj, hsurj⟩
  have heqv_apply : ∀ z : BasicGate primitiveExampleRelation, phi (eqv.symm z) = z :=
    fun z ↦ eqv.apply_symm_apply z
  let f : CircuitHom primitiveExampleCircuit (basicCircuit primitiveExampleRelation) :=
    { toFun := phi
      monotone' _ _ h := (hrefl _ _).2 h
      map_input' a := le_of_eq (hinp a).symm
      map_output' b := le_of_eq (hout b) }
  let g : CircuitHom (basicCircuit primitiveExampleRelation) primitiveExampleCircuit :=
    { toFun := eqv.symm
      monotone' z₁ z₂ h := (hrefl _ _).1 (by
        rwa [heqv_apply z₁, heqv_apply z₂])
      map_input' a := (hrefl _ _).1 (by
        dsimp [basicCircuit]
        rw [hinp a, heqv_apply]
        exact le_rfl)
      map_output' b := (hrefl _ _).1 (by
        dsimp [basicCircuit]
        rw [hout b, heqv_apply]
        exact le_rfl) }
  exact ⟨⟨f, g, eqv.left_inv, eqv.right_inv⟩⟩

end BasicExamples

end Papers.arxiv_2507_05428
