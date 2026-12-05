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

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Logic.Relation
public import Mathlib.Order.Comparable
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.RelIso.Basic

/-!
# Order-Theoretic Circuit Syntax, Morphisms, and Syntactical Equivalence

This module formalizes Section 1 (`\label{sec:first-definitions}`) of Tein van der Lugt,
*"An order-theoretic circuit syntax and characterisation of the concept lattice"*
(`arXiv:2507.05428v1`):

1. **Circuits (`Papers.«arxiv-2507.05428».Circuit`)**: partial orders `(P, ≤)` equipped with
   an input map `inputMap : A → P` and an output map `outputMap : B → P`, together with
   finiteness (`Circuit.IsFinite`).
2. **Circuit morphisms, embeddings, and isomorphisms**:
   `CircuitHom`, `CircuitEmbedding`, and `CircuitIso`, along with the characterization of circuit
   isomorphisms as bijective circuit embeddings preserving `inputMap` and `outputMap` strictly
   (`circuitIso_iff_bijective_embedding_eq`).
3. **Expressivity preorder and syntactical equivalence**:
   the cross-universe relation `Circuit.Le P Q` (`Nonempty (CircuitHom P Q)`), the `Preorder`
   instance on `Circuit.{uP} A B`, and `SyntacticallyEquiv P Q`.
4. **Past inputs and future outputs**:
   `Circuit.pastInputs` (`p⁻`) and `Circuit.futureOutputs` (`p⁺`), and monotonicity of both
   under circuit morphisms (`CircuitHom.pastInputs_subset`, `CircuitHom.futureOutputs_subset`).
5. **Paper examples and separations**:
   - `\label{ex:circuit-diagram}`: the 4-gate circuit `exampleDiagramCircuit`;
   - `\label{eq:embedding-but-not-isomorphism}` and `\label{ex:syntatical-equivalence}`:
     a bijective circuit embedding that is not a circuit isomorphism, and two syntactically
     equivalent circuits that are not isomorphic (`notIsoLeftCircuit`, `notIsoRightCircuit`);
   - `\label{ex:nonlocal-comp}`: strict separation `bipartiteNoInteractionCircuit <
     bipartiteInteractionCircuit` between local bipartite composition and joint interaction.

## Main declarations

- `Circuit`, `Circuit.IsFinite`
- `CircuitHom`, `CircuitEmbedding`, `CircuitIso`, `circuitIso_iff_bijective_embedding_eq`
- `Circuit.Le`, `instPreorderCircuit`, `SyntacticallyEquiv`
- `Circuit.pastInputs`, `Circuit.futureOutputs`,
  `CircuitHom.pastInputs_subset`, `CircuitHom.futureOutputs_subset`
- `exampleDiagramCircuit`, `notIsoLeftCircuit`, `notIsoRightCircuit`,
  `bipartiteNoInteractionCircuit`, `bipartiteInteractionCircuit`,
  `bipartiteNoInteraction_lt_bipartiteInteraction`

## Source correspondence

- `sections/first-definitions.tex`:
  - `\label{def:circuit}`: `Circuit`, `Circuit.IsFinite`
  - `\label{ex:circuit-diagram}`: `ExampleDiagramGate`, `exampleDiagramCircuit`
  - `\label{def:morphism}`: `CircuitHom`, `CircuitEmbedding`, `CircuitIso`
  - `\label{eq:embedding-but-not-isomorphism}`: `notIsoLeftCircuit`, `notIsoRightCircuit`,
    `notIsoEmbedding`, `bijective_notIsoEmbedding`, `isEmpty_circuitIso_notIso`
  - `\label{def:preorder}`: `Circuit.Le`, `instPreorderCircuit`, `SyntacticallyEquiv`
  - `\label{eq:ppluspminus}`: `Circuit.pastInputs`, `Circuit.futureOutputs`
  - `\label{prop:morphisms-respect-plusminus}`:
    `CircuitHom.pastInputs_subset`, `CircuitHom.futureOutputs_subset`
  - `\label{ex:nonlocal-comp}`: `BipartiteNoInteractionGate`, `bipartiteNoInteractionCircuit`,
    `bipartiteInteractionCircuit`, `bipartiteNoInteraction_le_bipartiteInteraction`,
    `isEmpty_circuitHom_bipartiteInteraction_noInteraction`,
    `bipartiteNoInteraction_lt_bipartiteInteraction`
  - `\label{ex:syntatical-equivalence}`: `syntacticallyEquiv_notIso`
-/

@[expose] public section

namespace Papers.arxiv_2507_05428

/-! ### 1. Circuits -/

/-- A circuit from `A` to `B` is a partially ordered set of gates `Carrier` equipped with an
input map `inputMap : A → Carrier` and an output map `outputMap : B → Carrier`. -/
structure Circuit.{uP, uA, uB} (A : Type uA) (B : Type uB) : Type (max uA uB (uP + 1)) where
  /-- The underlying set of gates of the circuit. -/
  Carrier : Type uP
  /-- The causal partial order on the gates of the circuit. -/
  [partialOrder : PartialOrder Carrier]
  /-- The input map `λ : A → P`. -/
  inputMap : A → Carrier
  /-- The output map `μ : B → P`. -/
  outputMap : B → Carrier

universe uP uQ uR uS uA uB

instance {A : Type uA} {B : Type uB} : CoeSort (Circuit.{uP} A B) (Type uP) where
  coe := Circuit.Carrier

instance {A : Type uA} {B : Type uB} (P : Circuit.{uP} A B) : PartialOrder P.Carrier :=
  P.partialOrder

/-- A circuit `(P, ≤, λ, μ)` is finite when its gate set `P`, input set `A`, and output set `B`
are all finite. -/
def Circuit.IsFinite {A : Type uA} {B : Type uB} (P : Circuit.{uP} A B) : Prop :=
  Finite P ∧ Finite A ∧ Finite B

/-- Definitional expansion of `Circuit.IsFinite`. -/
theorem Circuit.isFinite_def {A : Type uA} {B : Type uB} (P : Circuit.{uP} A B) :
    P.IsFinite = (Finite P ∧ Finite A ∧ Finite B) := rfl

/-! ### 2. Circuit morphisms, embeddings, and isomorphisms -/

/-- A morphism `f : P → Q` between circuits from `A` to `B` is an order-preserving map on gates
satisfying `λ_Q(a) ≤ f(λ_P(a))` for all inputs `a : A` and `f(μ_P(b)) ≤ μ_Q(b)` for all
outputs `b : B`. -/
structure CircuitHom {A : Type uA} {B : Type uB}
    (P : Circuit.{uP} A B) (Q : Circuit.{uQ} A B) : Type (max uA uB uP uQ) where
  /-- Underlying function between gate sets. -/
  toFun : P → Q
  /-- Order preservation: `p ≤ p' → f p ≤ f p'`. -/
  monotone' : Monotone toFun
  /-- Input preservation: `λ_Q a ≤ f (λ_P a)`. -/
  map_input' : ∀ a : A, Q.inputMap a ≤ toFun (P.inputMap a)
  /-- Output preservation: `f (μ_P b) ≤ μ_Q b`. -/
  map_output' : ∀ b : B, toFun (P.outputMap b) ≤ Q.outputMap b

namespace CircuitHom

section Basic

variable {A : Type uA} {B : Type uB}
variable {P : Circuit.{uP} A B} {Q : Circuit.{uQ} A B} {R : Circuit.{uR} A B}

instance : FunLike (CircuitHom P Q) P Q where
  coe := toFun
  coe_injective := by
    intro f g h
    cases f
    cases g
    congr

@[ext]
theorem ext {f g : CircuitHom P Q} (h : ∀ p : P, f p = g p) : f = g :=
  DFunLike.ext f g h

instance : OrderHomClass (CircuitHom P Q) P Q where
  map_rel f _ _ h := f.monotone' h

protected theorem monotone (f : CircuitHom P Q) : Monotone f :=
  f.monotone'

theorem map_input (f : CircuitHom P Q) (a : A) :
    Q.inputMap a ≤ f (P.inputMap a) :=
  f.map_input' a

theorem map_output (f : CircuitHom P Q) (b : B) :
    f (P.outputMap b) ≤ Q.outputMap b :=
  f.map_output' b

/-- The underlying order homomorphism `P →o Q` of a circuit morphism. -/
def toOrderHom (f : CircuitHom P Q) : P →o Q where
  toFun := f
  monotone' := f.monotone

@[simp, grind =]
theorem toOrderHom_apply (f : CircuitHom P Q) (p : P) :
    f.toOrderHom p = f p := rfl

/-- The identity circuit morphism `P → P`. -/
def id (P : Circuit.{uP} A B) : CircuitHom P P where
  toFun := _root_.id
  monotone' := monotone_id
  map_input' _ := le_rfl
  map_output' _ := le_rfl

@[simp, grind =]
theorem id_apply (P : Circuit.{uP} A B) (p : P) :
    CircuitHom.id P p = p := rfl

/-- Composition of circuit morphisms `P → Q` and `Q → R`. -/
def comp (g : CircuitHom Q R) (f : CircuitHom P Q) : CircuitHom P R where
  toFun := g ∘ f
  monotone' := g.monotone.comp f.monotone
  map_input' a := (g.map_input a).trans (g.monotone (f.map_input a))
  map_output' b := (g.monotone (f.map_output b)).trans (g.map_output b)

@[simp, grind =]
theorem comp_apply (g : CircuitHom Q R) (f : CircuitHom P Q) (p : P) :
    (g.comp f) p = g (f p) := rfl

@[simp]
theorem comp_id (f : CircuitHom P Q) : f.comp (CircuitHom.id P) = f := rfl

@[simp]
theorem id_comp (f : CircuitHom P Q) : (CircuitHom.id Q).comp f = f := rfl

theorem comp_assoc (T : Circuit.{uS} A B)
    (h : CircuitHom R T) (g : CircuitHom Q R) (f : CircuitHom P Q) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

end Basic

end CircuitHom

/-- A circuit embedding `f : P ↪ Q` is a circuit morphism that is also an order embedding
(`f p ≤ f p' → p ≤ p'`). -/
structure CircuitEmbedding {A : Type uA} {B : Type uB}
    (P : Circuit.{uP} A B) (Q : Circuit.{uQ} A B) : Type (max uA uB uP uQ)
    extends CircuitHom P Q where
  /-- Order reflection: `f p ≤ f p' → p ≤ p'`. -/
  le_of_le' : ∀ ⦃p₁ p₂ : P⦄, toFun p₁ ≤ toFun p₂ → p₁ ≤ p₂

namespace CircuitEmbedding

section Basic

variable {A : Type uA} {B : Type uB}
variable {P : Circuit.{uP} A B} {Q : Circuit.{uQ} A B} {R : Circuit.{uR} A B}

instance : FunLike (CircuitEmbedding P Q) P Q where
  coe f := f.toFun
  coe_injective f g h := by
    cases f with | mk f₁ _ =>
    cases g with | mk g₁ _ =>
    congr
    exact DFunLike.coe_injective h

@[ext]
theorem ext {f g : CircuitEmbedding P Q} (h : ∀ p : P, f p = g p) : f = g :=
  DFunLike.ext f g h

theorem le_iff_le (f : CircuitEmbedding P Q) {p₁ p₂ : P} :
    f p₁ ≤ f p₂ ↔ p₁ ≤ p₂ :=
  ⟨fun h ↦ f.le_of_le' h, fun h ↦ f.monotone h⟩

theorem injective (f : CircuitEmbedding P Q) : Function.Injective f := by
  intro p₁ p₂ h
  exact le_antisymm (f.le_of_le' (le_of_eq h)) (f.le_of_le' (le_of_eq h.symm))

/-- Underlying order embedding `P ↪o Q` of a circuit embedding. -/
def toOrderEmbedding (f : CircuitEmbedding P Q) : P ↪o Q where
  toFun := f
  inj' := f.injective
  map_rel_iff' := f.le_iff_le

@[simp, grind =]
theorem toOrderEmbedding_apply (f : CircuitEmbedding P Q) (p : P) :
    f.toOrderEmbedding p = f p := rfl

/-- The identity circuit embedding `P ↪ P`. -/
def id (P : Circuit.{uP} A B) : CircuitEmbedding P P where
  __ := CircuitHom.id P
  le_of_le' _ _ h := h

@[simp, grind =]
theorem id_apply (P : Circuit.{uP} A B) (p : P) :
    CircuitEmbedding.id P p = p := rfl

/-- Composition of circuit embeddings. -/
def comp (g : CircuitEmbedding Q R) (f : CircuitEmbedding P Q) : CircuitEmbedding P R where
  __ := g.toCircuitHom.comp f.toCircuitHom
  le_of_le' _ _ h := f.le_of_le' (g.le_of_le' h)

@[simp, grind =]
theorem comp_apply (g : CircuitEmbedding Q R) (f : CircuitEmbedding P Q) (p : P) :
    (g.comp f) p = g (f p) := rfl

end Basic

end CircuitEmbedding

/-- A circuit isomorphism `f : P ≃ Q` is a bijective circuit morphism whose inverse is also a
circuit morphism. -/
structure CircuitIso {A : Type uA} {B : Type uB}
    (P : Circuit.{uP} A B) (Q : Circuit.{uQ} A B) : Type (max uA uB uP uQ) where
  /-- Forward circuit morphism `P → Q`. -/
  toHom : CircuitHom P Q
  /-- Inverse circuit morphism `Q → P`. -/
  invHom : CircuitHom Q P
  /-- Left inverse identity `invHom (toHom p) = p`. -/
  left_inv' : ∀ p : P, invHom (toHom p) = p
  /-- Right inverse identity `toHom (invHom q) = q`. -/
  right_inv' : ∀ q : Q, toHom (invHom q) = q

namespace CircuitIso

section Basic

variable {A : Type uA} {B : Type uB}
variable {P : Circuit.{uP} A B} {Q : Circuit.{uQ} A B} {R : Circuit.{uR} A B}

instance : FunLike (CircuitIso P Q) P Q where
  coe e := e.toHom
  coe_injective e₁ e₂ h := by
    have h₁ : e₁.toHom = e₂.toHom := DFunLike.coe_injective h
    have h₂ : e₁.invHom = e₂.invHom := by
      ext q
      have hq : e₁.toHom (e₁.invHom q) = e₁.toHom (e₂.invHom q) := by
        calc
          e₁.toHom (e₁.invHom q) = q := e₁.right_inv' q
          _ = e₂.toHom (e₂.invHom q) := (e₂.right_inv' q).symm
          _ = e₁.toHom (e₂.invHom q) := by rw [h₁]
      calc
        e₁.invHom q = e₁.invHom (e₁.toHom (e₁.invHom q)) := (e₁.left_inv' _).symm
        _ = e₁.invHom (e₁.toHom (e₂.invHom q)) := by rw [hq]
        _ = e₂.invHom q := e₁.left_inv' _
    cases e₁
    cases e₂
    congr

@[ext]
theorem ext {e₁ e₂ : CircuitIso P Q} (h : ∀ p : P, e₁ p = e₂ p) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Underlying bijection `P ≃ Q` of a circuit isomorphism. -/
def toEquiv (e : CircuitIso P Q) : P ≃ Q where
  toFun := e.toHom
  invFun := e.invHom
  left_inv := e.left_inv'
  right_inv := e.right_inv'

@[simp, grind =]
theorem toEquiv_apply (e : CircuitIso P Q) (p : P) : e.toEquiv p = e p := rfl

@[simp, grind =]
theorem toEquiv_symm_apply (e : CircuitIso P Q) (q : Q) : e.toEquiv.symm q = e.invHom q := rfl

theorem bijective (e : CircuitIso P Q) : Function.Bijective e :=
  e.toEquiv.bijective

theorem injective (e : CircuitIso P Q) : Function.Injective e :=
  e.toEquiv.injective

theorem surjective (e : CircuitIso P Q) : Function.Surjective e :=
  e.toEquiv.surjective

@[simp]
theorem invHom_apply (e : CircuitIso P Q) (p : P) : e.invHom (e p) = p :=
  e.left_inv' p

@[simp]
theorem apply_invHom (e : CircuitIso P Q) (q : Q) : e (e.invHom q) = q :=
  e.right_inv' q

theorem le_iff_le (e : CircuitIso P Q) {p₁ p₂ : P} : e p₁ ≤ e p₂ ↔ p₁ ≤ p₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ e.toHom.monotone h⟩
  have h' := e.invHom.monotone h
  simpa using h'

/-- Any circuit isomorphism strictly preserves the input map: `e (λ_P a) = λ_Q a`. -/
@[simp, grind =]
theorem map_input (e : CircuitIso P Q) (a : A) :
    e (P.inputMap a) = Q.inputMap a := by
  refine le_antisymm ?_ (e.toHom.map_input a)
  have h : e.toHom (P.inputMap a) ≤ e.toHom (e.invHom (Q.inputMap a)) :=
    e.toHom.monotone (e.invHom.map_input a)
  rw [e.right_inv'] at h
  exact h

/-- Any circuit isomorphism strictly preserves the output map: `e (μ_P b) = μ_Q b`. -/
@[simp, grind =]
theorem map_output (e : CircuitIso P Q) (b : B) :
    e (P.outputMap b) = Q.outputMap b := by
  refine le_antisymm (e.toHom.map_output b) ?_
  have h : e.toHom (e.invHom (Q.outputMap b)) ≤ e.toHom (P.outputMap b) :=
    e.toHom.monotone (e.invHom.map_output b)
  rw [e.right_inv'] at h
  exact h

/-- Underlying order isomorphism `P ≃o Q` of a circuit isomorphism. -/
def toOrderIso (e : CircuitIso P Q) : P ≃o Q where
  toEquiv := e.toEquiv
  map_rel_iff' := e.le_iff_le

/-- Underlying circuit embedding `P ↪ Q` of a circuit isomorphism. -/
def toCircuitEmbedding (e : CircuitIso P Q) : CircuitEmbedding P Q where
  __ := e.toHom
  le_of_le' _ _ h := e.le_iff_le.1 h

/-- Identity circuit isomorphism `P ≃ P`. -/
def refl (P : Circuit.{uP} A B) : CircuitIso P P where
  toHom := CircuitHom.id P
  invHom := CircuitHom.id P
  left_inv' _ := rfl
  right_inv' _ := rfl

@[simp, grind =]
theorem refl_apply (P : Circuit.{uP} A B) (p : P) :
    CircuitIso.refl P p = p := rfl

/-- Inverse of a circuit isomorphism `P ≃ Q`. -/
def symm (e : CircuitIso P Q) : CircuitIso Q P where
  toHom := e.invHom
  invHom := e.toHom
  left_inv' := e.right_inv'
  right_inv' := e.left_inv'

@[simp, grind =]
theorem symm_symm (e : CircuitIso P Q) : e.symm.symm = e := rfl

/-- Composition of circuit isomorphisms `P ≃ Q` and `Q ≃ R`. -/
def trans (e₁ : CircuitIso P Q) (e₂ : CircuitIso Q R) : CircuitIso P R where
  toHom := e₂.toHom.comp e₁.toHom
  invHom := e₁.invHom.comp e₂.invHom
  left_inv' p := by
    change e₁.invHom (e₂.invHom (e₂.toHom (e₁.toHom p))) = p
    rw [e₂.left_inv', e₁.left_inv']
  right_inv' r := by
    change e₂.toHom (e₁.toHom (e₁.invHom (e₂.invHom r))) = r
    rw [e₁.right_inv', e₂.right_inv']

@[simp, grind =]
theorem trans_apply (e₁ : CircuitIso P Q) (e₂ : CircuitIso Q R) (p : P) :
    (e₁.trans e₂) p = e₂ (e₁ p) := rfl

end Basic

end CircuitIso

/-- A circuit morphism `f : P → Q` is the underlying map of a circuit isomorphism `P ≃ Q` if and
only if `f` is bijective, reflects the partial order, and strictly preserves `inputMap` and
`outputMap`. -/
theorem circuitIso_iff_bijective_embedding_eq {A : Type uA} {B : Type uB}
    {P : Circuit.{uP} A B} {Q : Circuit.{uQ} A B} (f : CircuitHom P Q) :
    (∃ e : CircuitIso P Q, (e : P → Q) = f) ↔
      Function.Bijective f ∧
      (∀ p₁ p₂ : P, f p₁ ≤ f p₂ → p₁ ≤ p₂) ∧
      (∀ a : A, f (P.inputMap a) = Q.inputMap a) ∧
      (∀ b : B, f (P.outputMap b) = Q.outputMap b) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨e, he⟩
    have hfun : ∀ p : P, e p = f p := fun p ↦ congrArg (fun g ↦ g p) he
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [he] using e.bijective
    · intro p₁ p₂ hle
      rw [← hfun p₁, ← hfun p₂] at hle
      exact e.le_iff_le.1 hle
    · intro a
      rw [← hfun, e.map_input]
    · intro b
      rw [← hfun, e.map_output]
  · rintro ⟨hbij, hrefl, hinp, hout⟩
    let eqv : P ≃ Q := Equiv.ofBijective f hbij
    have heqv_symm : ∀ q : Q, f (eqv.symm q) = q := fun q ↦ eqv.apply_symm_apply q
    let invHom : CircuitHom Q P :=
      { toFun := eqv.symm
        monotone' := fun q₁ q₂ hle ↦ by
          refine hrefl _ _ ?_
          rwa [heqv_symm q₁, heqv_symm q₂]
        map_input' := fun a ↦ by
          refine hrefl _ _ ?_
          rw [hinp a]
          rw [heqv_symm]
        map_output' := fun b ↦ by
          refine hrefl _ _ ?_
          rw [hout b]
          rw [heqv_symm] }
    refine ⟨⟨f, invHom, eqv.left_inv, eqv.right_inv⟩, rfl⟩

/-! ### 3. Preorder on circuits and syntactical equivalence -/

/-- Expressivity relation `P preceq Q` across universe levels: there exists at least one circuit
morphism `P → Q`. -/
def Circuit.Le {A : Type uA} {B : Type uB}
    (P : Circuit.{uP} A B) (Q : Circuit.{uQ} A B) : Prop :=
  Nonempty (CircuitHom P Q)

/-- Definitional expansion of `Circuit.Le`. -/
theorem Circuit.le_def {A : Type uA} {B : Type uB}
    (P : Circuit.{uP} A B) (Q : Circuit.{uQ} A B) :
    Circuit.Le P Q = Nonempty (CircuitHom P Q) := rfl

theorem Circuit.le_refl {A : Type uA} {B : Type uB} (P : Circuit.{uP} A B) :
    Circuit.Le P P :=
  ⟨CircuitHom.id P⟩

theorem Circuit.le_trans {A : Type uA} {B : Type uB}
    {P : Circuit.{uP} A B} {Q : Circuit.{uQ} A B} {R : Circuit.{uR} A B}
    (h₁ : Circuit.Le P Q) (h₂ : Circuit.Le Q R) : Circuit.Le P R :=
  ⟨h₂.some.comp h₁.some⟩

/-- The preorder on `Circuit.{uP} A B` given by existence of a circuit morphism. -/
instance instPreorderCircuit (A : Type uA) (B : Type uB) :
    Preorder (Circuit.{uP} A B) where
  le := Circuit.Le
  le_refl := Circuit.le_refl
  le_trans _ _ _ := Circuit.le_trans

theorem circuit_le_iff_nonempty_hom {A : Type uA} {B : Type uB}
    {P Q : Circuit.{uP} A B} :
    P ≤ Q ↔ Nonempty (CircuitHom P Q) := Iff.rfl

/-- Two circuits `P` and `Q` from `A` to `B` are syntactically equivalent when there exist
morphisms in both directions: `P preceq Q` and `Q preceq P`. -/
def SyntacticallyEquiv {A : Type uA} {B : Type uB}
    (P : Circuit.{uP} A B) (Q : Circuit.{uQ} A B) : Prop :=
  Circuit.Le P Q ∧ Circuit.Le Q P

/-- Definitional expansion of `SyntacticallyEquiv`. -/
theorem syntacticallyEquiv_def {A : Type uA} {B : Type uB}
    (P : Circuit.{uP} A B) (Q : Circuit.{uQ} A B) :
    SyntacticallyEquiv P Q = (Circuit.Le P Q ∧ Circuit.Le Q P) := rfl

theorem syntacticallyEquiv_iff_le_and_le {A : Type uA} {B : Type uB}
    {P Q : Circuit.{uP} A B} :
    SyntacticallyEquiv P Q ↔ P ≤ Q ∧ Q ≤ P := Iff.rfl

theorem CircuitIso.syntacticallyEquiv {A : Type uA} {B : Type uB}
    {P : Circuit.{uP} A B} {Q : Circuit.{uQ} A B} (e : CircuitIso P Q) :
    SyntacticallyEquiv P Q :=
  ⟨⟨e.toHom⟩, ⟨e.invHom⟩⟩

theorem SyntacticallyEquiv.refl {A : Type uA} {B : Type uB} (P : Circuit.{uP} A B) :
    SyntacticallyEquiv P P :=
  ⟨Circuit.le_refl P, Circuit.le_refl P⟩

theorem SyntacticallyEquiv.symm {A : Type uA} {B : Type uB}
    {P : Circuit.{uP} A B} {Q : Circuit.{uQ} A B} (h : SyntacticallyEquiv P Q) :
    SyntacticallyEquiv Q P :=
  ⟨h.2, h.1⟩

theorem SyntacticallyEquiv.trans {A : Type uA} {B : Type uB}
    {P : Circuit.{uP} A B} {Q : Circuit.{uQ} A B} {R : Circuit.{uR} A B}
    (h₁ : SyntacticallyEquiv P Q) (h₂ : SyntacticallyEquiv Q R) :
    SyntacticallyEquiv P R :=
  ⟨Circuit.le_trans h₁.1 h₂.1, Circuit.le_trans h₂.2 h₁.2⟩

/-! ### 4. Past inputs and future outputs -/

section PastFuture

variable {A : Type uA} {B : Type uB}

/-- The set `p⁻ = {a ∈ A | λ_P(a) ≤ p}` of inputs lying in the past of a gate `p : P`. -/
def Circuit.pastInputs (P : Circuit.{uP} A B) (p : P) : Set A :=
  {a : A | P.inputMap a ≤ p}

/-- The set `p⁺ = {b ∈ B | p ≤ μ_P(b)}` of outputs lying in the future of a gate `p : P`. -/
def Circuit.futureOutputs (P : Circuit.{uP} A B) (p : P) : Set B :=
  {b : B | p ≤ P.outputMap b}

@[simp, grind =]
theorem Circuit.mem_pastInputs_iff (P : Circuit.{uP} A B) (p : P) (a : A) :
    a ∈ P.pastInputs p ↔ P.inputMap a ≤ p := Iff.rfl

@[simp, grind =]
theorem Circuit.mem_futureOutputs_iff (P : Circuit.{uP} A B) (p : P) (b : B) :
    b ∈ P.futureOutputs p ↔ p ≤ P.outputMap b := Iff.rfl

theorem Circuit.pastInputs_mono (P : Circuit.{uP} A B) {p₁ p₂ : P} (h : p₁ ≤ p₂) :
    P.pastInputs p₁ ⊆ P.pastInputs p₂ :=
  fun _ ha ↦ ha.trans h

theorem Circuit.futureOutputs_anti (P : Circuit.{uP} A B) {p₁ p₂ : P} (h : p₁ ≤ p₂) :
    P.futureOutputs p₂ ⊆ P.futureOutputs p₁ :=
  fun _ hb ↦ h.trans hb

/-- Circuit morphisms enlarge past input sets: for every morphism `f : P → Q` and gate `p : P`,
`p⁻ ⊆ (f p)⁻`. -/
theorem CircuitHom.pastInputs_subset {P : Circuit.{uP} A B} {Q : Circuit.{uQ} A B}
    (f : CircuitHom P Q) (p : P) :
    P.pastInputs p ⊆ Q.pastInputs (f p) :=
  fun a ha ↦ (f.map_input a).trans (f.monotone ha)

/-- Circuit morphisms enlarge future output sets: for every morphism `f : P → Q` and gate `p : P`,
`p⁺ ⊆ (f p)⁺`. -/
theorem CircuitHom.futureOutputs_subset {P : Circuit.{uP} A B} {Q : Circuit.{uQ} A B}
    (f : CircuitHom P Q) (p : P) :
    P.futureOutputs p ⊆ Q.futureOutputs (f p) :=
  fun b hb ↦ (f.monotone hb).trans (f.map_output b)

end PastFuture

/-! ### 5. Examples and separations from Section 1 -/

section Examples

/-- Gates of the 4-gate example circuit from Section 1: `{p, q, r, s}`. -/
inductive ExampleDiagramGate : Type
  | p | q | r | s
  deriving DecidableEq

/-- Canonical embedding of `ExampleDiagramGate` into `Fin 4`. -/
def ExampleDiagramGate.toFin : ExampleDiagramGate → Fin 4
  | .p => 0
  | .q => 1
  | .r => 2
  | .s => 3

theorem ExampleDiagramGate.toFin_injective : Function.Injective ExampleDiagramGate.toFin
  | .p, .p, _ => rfl
  | .q, .q, _ => rfl
  | .r, .r, _ => rfl
  | .s, .s, _ => rfl

instance instFiniteExampleDiagramGate : Finite ExampleDiagramGate :=
  Finite.intro {
    toFun := ExampleDiagramGate.toFin
    invFun := fun i ↦
      if i.val = 0 then .p else if i.val = 1 then .q else if i.val = 2 then .r else .s
    left_inv := fun x ↦ by cases x <;> rfl
    right_inv := fun i ↦ by
      rcases i with ⟨_ | _ | _ | _ | n, hn⟩
      · rfl
      · rfl
      · rfl
      · rfl
      · omega
  }

/-- Order relation on `ExampleDiagramGate`: `q < p`, `q < r < s`, with `p ‖ r` and `p ‖ s`. -/
def exampleDiagramLE : ExampleDiagramGate → ExampleDiagramGate → Bool
  | .q, _ => true
  | .p, .p => true
  | .r, .r => true
  | .r, .s => true
  | .s, .s => true
  | _, _ => false

instance instPartialOrderExampleDiagramGate : PartialOrder ExampleDiagramGate where
  le x y := exampleDiagramLE x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide

/-- Input map of `exampleDiagramCircuit`. -/
def exampleDiagramInputMap (i : Fin 3) : ExampleDiagramGate :=
  if i.val = 0 then .p else if i.val = 1 then .r else .s

/-- Output map of `exampleDiagramCircuit`. -/
def exampleDiagramOutputMap (j : Fin 2) : ExampleDiagramGate :=
  if j.val = 0 then .p else .s

/-- The 4-gate circuit `(P, ≤, λ, μ)` from Example 3 of Section 1 over `Fin 3` and `Fin 2`. -/
def exampleDiagramCircuit : Circuit (Fin 3) (Fin 2) where
  Carrier := ExampleDiagramGate
  inputMap := exampleDiagramInputMap
  outputMap := exampleDiagramOutputMap

instance instFiniteExampleDiagramCircuit : Finite exampleDiagramCircuit :=
  instFiniteExampleDiagramGate

theorem exampleDiagramCircuit_incomp_p_r :
    IncompRel (· ≤ ·) (ExampleDiagramGate.p : exampleDiagramCircuit) .r :=
  ⟨Bool.false_ne_true, Bool.false_ne_true⟩

theorem exampleDiagramCircuit_incomp_p_s :
    IncompRel (· ≤ ·) (ExampleDiagramGate.p : exampleDiagramCircuit) .s :=
  ⟨Bool.false_ne_true, Bool.false_ne_true⟩

/-- Two-gate chain used in Section 1's embedding-vs-isomorphism and syntactical-equivalence
examples. -/
inductive TwoGateChain : Type
  | bot | top
  deriving DecidableEq

/-- Canonical embedding of `TwoGateChain` into `Fin 2`. -/
def TwoGateChain.toFin : TwoGateChain → Fin 2
  | .bot => 0
  | .top => 1

theorem TwoGateChain.toFin_injective : Function.Injective TwoGateChain.toFin
  | .bot, .bot, _ => rfl
  | .top, .top, _ => rfl

instance instFiniteTwoGateChain : Finite TwoGateChain :=
  Finite.intro {
    toFun := TwoGateChain.toFin
    invFun := fun i ↦ if i.val = 0 then .bot else .top
    left_inv := fun x ↦ by cases x <;> rfl
    right_inv := fun i ↦ by
      rcases i with ⟨_ | _ | n, hn⟩
      · rfl
      · rfl
      · omega
  }

instance instPartialOrderTwoGateChain : PartialOrder TwoGateChain where
  le x y := (TwoGateChain.toFin x).val ≤ (TwoGateChain.toFin y).val
  le_refl _ := Nat.le_refl _
  le_trans _ _ _ := Nat.le_trans
  le_antisymm _ _ h₁ h₂ := TwoGateChain.toFin_injective (Fin.ext (Nat.le_antisymm h₁ h₂))

/-- Output map of `notIsoLeftCircuit`. -/
def notIsoLeftOutputMap (j : Fin 2) : TwoGateChain :=
  if j.val = 0 then .bot else .top

/-- Left circuit `P` in Section 1's bijective-embedding counterexample: `bot < top`,
`λ(0) = bot`, `μ(0) = bot`, `μ(1) = top`. -/
def notIsoLeftCircuit : Circuit (Fin 1) (Fin 2) where
  Carrier := TwoGateChain
  inputMap _ := .bot
  outputMap := notIsoLeftOutputMap

instance instFiniteNotIsoLeftCircuit : Finite notIsoLeftCircuit := instFiniteTwoGateChain

/-- Right circuit `Q` in Section 1's bijective-embedding counterexample: `bot < top`,
`λ(0) = bot`, `μ(0) = top`, `μ(1) = top`. -/
def notIsoRightCircuit : Circuit (Fin 1) (Fin 2) where
  Carrier := TwoGateChain
  inputMap _ := .bot
  outputMap _ := .top

instance instFiniteNotIsoRightCircuit : Finite notIsoRightCircuit := instFiniteTwoGateChain

/-- The identity map on `TwoGateChain` is a circuit embedding `notIsoLeftCircuit ↪
notIsoRightCircuit`. -/
def notIsoEmbedding : CircuitEmbedding notIsoLeftCircuit notIsoRightCircuit where
  toFun := id
  monotone' := monotone_id
  map_input' _ := le_rfl
  map_output' j := by
    change (TwoGateChain.toFin (notIsoLeftOutputMap j)).val ≤ (TwoGateChain.toFin .top).val
    by_cases hj : j.val = 0 <;> simp [notIsoLeftOutputMap, TwoGateChain.toFin, hj]
  le_of_le' _ _ h := h

theorem bijective_notIsoEmbedding : Function.Bijective notIsoEmbedding :=
  Function.bijective_id

/-- There is no circuit isomorphism between `notIsoLeftCircuit` and `notIsoRightCircuit`
because `μ_P 0 ≠ μ_P 1` in `notIsoLeftCircuit` while `μ_Q 0 = μ_Q 1` in `notIsoRightCircuit`. -/
theorem isEmpty_circuitIso_notIso :
    IsEmpty (CircuitIso notIsoLeftCircuit notIsoRightCircuit) := by
  refine ⟨fun e ↦ ?_⟩
  have h0 : e (notIsoLeftCircuit.outputMap 0) = notIsoRightCircuit.outputMap 0 := e.map_output 0
  have h1 : e (notIsoLeftCircuit.outputMap 1) = notIsoRightCircuit.outputMap 1 := e.map_output 1
  have heq : e TwoGateChain.bot = e TwoGateChain.top := h0.trans h1.symm
  have hbot_top : (TwoGateChain.bot : TwoGateChain) = .top := e.injective heq
  exact absurd hbot_top (by decide)

/-- Reverse circuit morphism `notIsoRightCircuit → notIsoLeftCircuit` collapsing both gates to
`TwoGateChain.bot`. -/
def notIsoReverseHom : CircuitHom notIsoRightCircuit notIsoLeftCircuit where
  toFun _ := .bot
  monotone' _ _ _ := le_rfl
  map_input' _ := le_rfl
  map_output' j := by
    change (TwoGateChain.toFin .bot).val ≤ (TwoGateChain.toFin (notIsoLeftOutputMap j)).val
    by_cases hj : j.val = 0 <;> simp [notIsoLeftOutputMap, TwoGateChain.toFin, hj]

/-- `notIsoLeftCircuit` and `notIsoRightCircuit` are syntactically equivalent yet not
circuit-isomorphic (Example 9 of Section 1). -/
theorem syntacticallyEquiv_notIso :
    SyntacticallyEquiv notIsoLeftCircuit notIsoRightCircuit ∧
      IsEmpty (CircuitIso notIsoLeftCircuit notIsoRightCircuit) :=
  ⟨⟨⟨notIsoEmbedding.toCircuitHom⟩, ⟨notIsoReverseHom⟩⟩, isEmpty_circuitIso_notIso⟩

/-- Gates of the bipartite non-interacting circuit from Example 8 of Section 1: `{a, b, c, d}`
with `a, b < c, d`. -/
inductive BipartiteNoInteractionGate : Type
  | a | b | c | d
  deriving DecidableEq

/-- Canonical embedding of `BipartiteNoInteractionGate` into `Fin 4`. -/
def BipartiteNoInteractionGate.toFin : BipartiteNoInteractionGate → Fin 4
  | .a => 0
  | .b => 1
  | .c => 2
  | .d => 3

theorem BipartiteNoInteractionGate.toFin_injective :
    Function.Injective BipartiteNoInteractionGate.toFin
  | .a, .a, _ => rfl
  | .b, .b, _ => rfl
  | .c, .c, _ => rfl
  | .d, .d, _ => rfl

instance instFiniteBipartiteNoInteractionGate : Finite BipartiteNoInteractionGate :=
  Finite.intro {
    toFun := BipartiteNoInteractionGate.toFin
    invFun := fun i ↦
      if i.val = 0 then .a else if i.val = 1 then .b else if i.val = 2 then .c else .d
    left_inv := fun x ↦ by cases x <;> rfl
    right_inv := fun i ↦ by
      rcases i with ⟨_ | _ | _ | _ | n, hn⟩
      · rfl
      · rfl
      · rfl
      · rfl
      · omega
  }

/-- Partial order on `BipartiteNoInteractionGate` with bottom layer `{a, b}` and top layer
`{c, d}`. -/
def bipartiteNoInteractionLE : BipartiteNoInteractionGate → BipartiteNoInteractionGate → Bool
  | .a, .a => true
  | .b, .b => true
  | .c, .c => true
  | .d, .d => true
  | .a, .c => true
  | .a, .d => true
  | .b, .c => true
  | .b, .d => true
  | _, _ => false

instance instPartialOrderBipartiteNoInteractionGate :
    PartialOrder BipartiteNoInteractionGate where
  le x y := bipartiteNoInteractionLE x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide

/-- Input map of `bipartiteNoInteractionCircuit`. -/
def bipartiteNoInteractionInput (i : Fin 2) : BipartiteNoInteractionGate :=
  if i.val = 0 then .a else .b

/-- Output map of `bipartiteNoInteractionCircuit`. -/
def bipartiteNoInteractionOutput (j : Fin 2) : BipartiteNoInteractionGate :=
  if j.val = 0 then .c else .d

/-- The 4-gate bipartite circuit `P` from Example 8 of Section 1 with `a, b < c, d`. -/
def bipartiteNoInteractionCircuit : Circuit (Fin 2) (Fin 2) where
  Carrier := BipartiteNoInteractionGate
  inputMap := bipartiteNoInteractionInput
  outputMap := bipartiteNoInteractionOutput

instance instFiniteBipartiteNoInteractionCircuit : Finite bipartiteNoInteractionCircuit :=
  instFiniteBipartiteNoInteractionGate

/-- The single-gate interaction circuit `Q` from Example 8 of Section 1 with unique gate `q`. -/
def bipartiteInteractionCircuit : Circuit (Fin 2) (Fin 2) where
  Carrier := Unit
  inputMap _ := ()
  outputMap _ := ()

instance instFiniteBipartiteInteractionCircuit : Finite bipartiteInteractionCircuit :=
  Finite.intro (n := 1) {
    toFun := fun _ ↦ 0
    invFun := fun _ ↦ ()
    left_inv := fun ⟨⟩ ↦ rfl
    right_inv := fun i ↦ by
      rcases i with ⟨_ | n, hn⟩
      · rfl
      · omega
  }

/-- Unique morphism `bipartiteNoInteractionCircuit → bipartiteInteractionCircuit` sending every
gate to `()`. -/
def bipartiteToInteractionHom :
    CircuitHom bipartiteNoInteractionCircuit bipartiteInteractionCircuit where
  toFun _ := ()
  monotone' _ _ _ := le_rfl
  map_input' _ := le_rfl
  map_output' _ := le_rfl

theorem bipartiteNoInteraction_le_bipartiteInteraction :
    bipartiteNoInteractionCircuit ≤ bipartiteInteractionCircuit :=
  ⟨bipartiteToInteractionHom⟩

/-- Non-existence of any morphism `bipartiteInteractionCircuit → bipartiteNoInteractionCircuit`
(Example 8 of Section 1), proved via `CircuitHom.pastInputs_subset` and
`CircuitHom.futureOutputs_subset`. -/
theorem isEmpty_circuitHom_bipartiteInteraction_noInteraction :
    IsEmpty (CircuitHom bipartiteInteractionCircuit bipartiteNoInteractionCircuit) := by
  refine ⟨fun f ↦ ?_⟩
  have ha : (0 : Fin 2) ∈ bipartiteNoInteractionCircuit.pastInputs (f ()) :=
    f.pastInputs_subset () (le_rfl : bipartiteInteractionCircuit.inputMap 0 ≤ ())
  have hb : (1 : Fin 2) ∈ bipartiteNoInteractionCircuit.pastInputs (f ()) :=
    f.pastInputs_subset () (le_rfl : bipartiteInteractionCircuit.inputMap 1 ≤ ())
  have hc : (0 : Fin 2) ∈ bipartiteNoInteractionCircuit.futureOutputs (f ()) :=
    f.futureOutputs_subset () (le_rfl : () ≤ bipartiteInteractionCircuit.outputMap 0)
  have hd : (1 : Fin 2) ∈ bipartiteNoInteractionCircuit.futureOutputs (f ()) :=
    f.futureOutputs_subset () (le_rfl : () ≤ bipartiteInteractionCircuit.outputMap 1)
  change bipartiteNoInteractionLE .a (f ()) = true at ha
  change bipartiteNoInteractionLE .b (f ()) = true at hb
  change bipartiteNoInteractionLE (f ()) .c = true at hc
  change bipartiteNoInteractionLE (f ()) .d = true at hd
  cases hq : f () <;> simp_all [bipartiteNoInteractionLE]

/-- Strict expressivity order `bipartiteNoInteractionCircuit < bipartiteInteractionCircuit`
(Example 8 of Section 1). -/
theorem bipartiteNoInteraction_lt_bipartiteInteraction :
    bipartiteNoInteractionCircuit < bipartiteInteractionCircuit :=
  lt_iff_le_not_ge.2
    ⟨bipartiteNoInteraction_le_bipartiteInteraction,
      fun ⟨f⟩ ↦ isEmpty_circuitHom_bipartiteInteraction_noInteraction.false f⟩

end Examples

end Papers.arxiv_2507_05428
