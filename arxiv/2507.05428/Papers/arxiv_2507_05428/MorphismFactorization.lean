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

public import PaperLib.Order.Hom.CompatibleCongruence
public import Papers.arxiv_2507_05428.Circuit

/-!
# Circuit Morphism Factorization and Syntactical Rewrites

This module formalizes Section 2 (`\label{sec:why-rewrites}`) of Tein van der Lugt,
*"An order-theoretic circuit syntax and characterisation of the concept lattice"*
(`arXiv:2507.05428v1`):

1. **Quotient circuits and morphism kernels (`Circuit.quotient`, `CircuitHom.ker`)**:
   equips `P / c` with its canonical quotient circuit structure whenever `c` is a compatible
   congruence on the underlying poset `P`, shows `Circuit.quotientProj` is a surjective circuit
   morphism, characterizes kernels of circuit morphisms `f : CircuitHom P Q` as compatible
   congruences via `Order.CompatibleCongruence.ker f.toOrderHom`, and constructs the canonical
   factorization `f = (CircuitHom.quotientFactor f).comp (CircuitHom.quotientProj f)`
   (`\label{prop:morphism-decomposition-1}`).
2. **Three types of injective circuit morphisms (`\label{def:injective-morphism-types}`)**:
   - adding isolated gates (`Circuit.addIsolated`, `Circuit.addIsolatedEmb`: disjoint union with
     discrete `S` incomparable to `P`);
   - adding wires (`Circuit.IsWireAddition`, `Circuit.addWiresHom`);
   - advancing inputs and delaying outputs (`Circuit.IsInputOutputShift`,
     `Circuit.shiftInputOutputEmb`).
3. **Full morphism factorization (`\label{thm:morphism-decomposition-2}`)**:
   both general 4-step factorization (`CircuitHom.exists_fourStep_factorization`: quotient, isolated
   gate addition, wire addition, and input-advancing/output-delaying), finite atomic decomposition
   (`CircuitHom.exists_finite_atomic_factorization`), arbitrary finite rewrite sequences
   (`Circuit.RewriteChain`, `exists_circuitHom_iff_rewriteChain`), and the
   `\label{deco-1} .. \label{deco-5}` concrete decomposition example.
4. **Quotient sharpness witnesses from Section 2**:
   - `\label{ex:non-compatible-congruence}`: 3-chain antisymmetry failure, plus the 4-element
     disjoint pair of 2-chains showing both the source statement (merging the convex chain yields a
     transitive quotient relation) and the intended non-transitive partition `{p}, {q, r}, {s}`
     (detailed in `README.md#formalization-notes`);
   - convex-classes non-compatibility example on the bipartite circuit
     `bipartiteNoInteractionCircuit` with classes `{a, d}` and `{b, c}`.

## Main declarations

- `Circuit.quotient`, `Circuit.quotientProj`, `Circuit.quotientLift`
- `CircuitHom.ker`, `CircuitHom.quotientFactor`, `CircuitHom.quotientFactor_injective`,
  `CircuitHom.quotientFactor_comp_proj`
- `Circuit.AtomicQuotientChain`, `Circuit.exists_atomicQuotientChain`
- `Circuit.addIsolated`, `Circuit.addIsolatedEmb`, `CircuitHom.AddsIsolatedGates`
- `Circuit.IsWireAddition`, `Circuit.addWiresHom`, `CircuitHom.AddsWires`
- `Circuit.withInputOutput`, `Circuit.shiftInputOutputEmb`,
  `CircuitHom.AdvancesInputsDelaysOutputs`
- `CircuitHom.exists_injective_threeStep_factorization`,
  `CircuitHom.exists_fourStep_factorization`, `CircuitHom.exists_finite_atomic_factorization`,
  `CircuitHom.compFourStep`, `Circuit.RewriteChain`,
  `exists_circuitHom_iff_fourStep_factorization`, `exists_circuitHom_iff_rewriteChain`
- `nonCompatibleThreeChain`, `twoChain_nonTransitive_example`,
  `twoChain_paperClasses_transitive`, `bipartite_convexClasses_not_compatible`,
  `deco1QuotientIsoDeco2`, `deco_rewrite_chain_steps`

## Source correspondence

- `sections/circuit-morphisms.tex`:
  - `\label{def:quotient-order}`: `Order.QuotientRel`
  - `\label{ex:non-compatible-congruence}`: `nonCompatibleThreeChain`,
    `twoChain_nonTransitive_example`, `twoChain_paperClasses_transitive`
  - `\label{def:compatible-congruence}`: `Circuit.quotient`, `Circuit.quotientProj`
  - convex-classes non-compatibility (`\label{def:compatible-congruence}` remark):
    `bipartite_convexClasses_not_compatible`
  - `\label{prop:decomposition-into-atomic-quotients}`: `Circuit.AtomicQuotientChain`,
    `Circuit.exists_atomicQuotientChain`, `Order.isCompatibleCongruence_iff_atomicQuotientChain`
  - `\label{prop:morphism-decomposition-1}`: `CircuitHom.ker`, `CircuitHom.quotientFactor`,
    `CircuitHom.quotientFactor_injective`, `CircuitHom.quotientFactor_comp_proj`,
    `quotientFactor_not_always_embedding`
  - `\label{def:injective-morphism-types}`: `Circuit.addIsolated`, `Circuit.addIsolatedEmb`,
    `Circuit.IsWireAddition`, `Circuit.addWiresHom`, `Circuit.shiftInputOutputEmb`
  - `\label{thm:morphism-decomposition-2}`: `CircuitHom.exists_fourStep_factorization`,
    `CircuitHom.exists_finite_atomic_factorization`, `Circuit.RewriteChain`,
    `exists_circuitHom_iff_fourStep_factorization`, `exists_circuitHom_iff_rewriteChain`,
    `deco_rewrite_chain_steps`
  - See `README.md#formalization-notes` for Example 11 (`\label{ex:non-compatible-congruence}`).
-/

@[expose] public section

namespace Papers.arxiv_2507_05428

open Order

universe uA uB uP uQ uR uS

/-! ### 1. Quotient circuits and kernel factorization -/

section QuotientCircuit

variable {A : Type uA} {B : Type uB}

/-- Given a circuit `P` and a compatible congruence `c` on its gate poset `P.Carrier`, the
*quotient circuit* `P / c` has gate set `c.Quotient`, partial order `Relation.TransGen (QuotientRel
c.toSetoid)`, input map `c.mk ∘ P.inputMap`, and output map `c.mk ∘ P.outputMap`
(Definition 12). -/
def Circuit.quotient (P : Circuit.{uP} A B) (c : CompatibleCongruence P) : Circuit.{uP} A B where
  Carrier := c.Quotient
  inputMap a := c.mk (P.inputMap a)
  outputMap b := c.mk (P.outputMap b)

/-- The canonical surjective quotient circuit morphism `P → P / c`. -/
def Circuit.quotientProj (P : Circuit.{uP} A B) (c : CompatibleCongruence P) :
    CircuitHom P (P.quotient c) where
  toFun := c.mk
  monotone' _ _ h := c.mk_le_mk_of_le h
  map_input' _ := le_rfl
  map_output' _ := le_rfl

@[simp, grind =]
theorem Circuit.quotientProj_apply (P : Circuit.{uP} A B) (c : CompatibleCongruence P) (p : P) :
    P.quotientProj c p = c.mk p := rfl

theorem Circuit.quotientProj_surjective (P : Circuit.{uP} A B) (c : CompatibleCongruence P) :
    Function.Surjective (P.quotientProj c) :=
  c.surjective_mk

/-- Universal lifting of a circuit morphism `f : P → Q` constant on `c`-classes to `P / c → Q`. -/
def Circuit.quotientLift {P : Circuit.{uP} A B} {Q : Circuit.{uQ} A B}
    (c : CompatibleCongruence P) (f : CircuitHom P Q) (hf : ∀ x y : P, c.r x y → f x = f y) :
    CircuitHom (P.quotient c) Q where
  toFun := c.lift f.toOrderHom hf
  monotone' := (c.lift f.toOrderHom hf).monotone
  map_input' a := f.map_input a
  map_output' b := f.map_output b

@[simp, grind =]
theorem Circuit.quotientLift_apply {P : Circuit.{uP} A B} {Q : Circuit.{uQ} A B}
    (c : CompatibleCongruence P) (f : CircuitHom P Q) (hf : ∀ x y : P, c.r x y → f x = f y)
    (p : P) :
    Circuit.quotientLift c f hf (c.mk p) = f p := rfl

end QuotientCircuit

namespace CircuitHom

variable {A : Type uA} {B : Type uB} {P : Circuit.{uP} A B} {Q : Circuit.{uQ} A B}

/-- The kernel `ker f` of a circuit morphism `f : P → Q` as a compatible congruence on `P`. -/
def ker (f : CircuitHom P Q) : CompatibleCongruence P :=
  CompatibleCongruence.ker f.toOrderHom

theorem ker_rel_iff (f : CircuitHom P Q) {p₁ p₂ : P} :
    (f.ker).r p₁ p₂ ↔ f p₁ = f p₂ := Iff.rfl

theorem ker_mk_eq_mk_iff (f : CircuitHom P Q) {p₁ p₂ : P} :
    f.ker.mk p₁ = f.ker.mk p₂ ↔ f p₁ = f p₂ :=
  f.ker.mk_eq_mk_iff

/-- Canonical injective quotient morphism `[f] : P / ker f → Q` (Proposition 17). -/
def quotientFactor (f : CircuitHom P Q) : CircuitHom (P.quotient f.ker) Q :=
  Circuit.quotientLift f.ker f fun _ _ h ↦ h

@[simp, grind =]
theorem quotientFactor_apply (f : CircuitHom P Q) (p : P) :
    f.quotientFactor (f.ker.mk p) = f p := rfl

/-- `[f] : P / ker f → Q` is injective. -/
theorem quotientFactor_injective (f : CircuitHom P Q) :
    Function.Injective f.quotientFactor := by
  intro q₁ q₂ hq
  obtain ⟨p₁, rfl⟩ := f.ker.surjective_mk q₁
  obtain ⟨p₂, rfl⟩ := f.ker.surjective_mk q₂
  exact f.ker.mk_eq_mk_iff.2 hq

/-- Canonical factorization `f = [f] ∘ π_f` (Proposition 17). -/
theorem quotientFactor_comp_proj (f : CircuitHom P Q) :
    f.quotientFactor.comp (P.quotientProj f.ker) = f := by
  ext p
  rfl

end CircuitHom

/-! ### 2. Circuit-level atomic quotient chains -/

section CircuitAtomicChains

variable {A : Type uA} {B : Type uB}

/-- A finite sequence of quotients of circuits by atomic compatible congruences
(Proposition 14). -/
inductive Circuit.AtomicQuotientChain :
    Circuit.{uP} A B → Circuit.{uP} A B → Type (max uA uB (uP + 1))
  | refl (P : Circuit.{uP} A B) : Circuit.AtomicQuotientChain P P
  | step {P Q : Circuit.{uP} A B} (c : CompatibleCongruence P) (hc : c.IsAtomic)
      (rest : Circuit.AtomicQuotientChain (P.quotient c) Q) :
      Circuit.AtomicQuotientChain P Q

namespace Circuit.AtomicQuotientChain

/-- Composite surjective circuit morphism `P → Q` of a `Circuit.AtomicQuotientChain P Q`. -/
noncomputable def toCircuitHom {P Q : Circuit.{uP} A B}
    (chain : Circuit.AtomicQuotientChain P Q) : CircuitHom P Q :=
  @Circuit.AtomicQuotientChain.rec A B
    (fun X Y _ ↦ CircuitHom X Y)
    (fun X ↦ CircuitHom.id X)
    (fun {X _Y} c _ _ ih ↦ ih.comp (X.quotientProj c))
    P Q chain

@[simp, grind =]
theorem toCircuitHom_refl (P : Circuit.{uP} A B) :
    (Circuit.AtomicQuotientChain.refl P).toCircuitHom = CircuitHom.id P := rfl

@[simp, grind =]
theorem toCircuitHom_step {P Q : Circuit.{uP} A B}
    (c : CompatibleCongruence P) (hc : c.IsAtomic)
    (rest : Circuit.AtomicQuotientChain (P.quotient c) Q) :
    (Circuit.AtomicQuotientChain.step c hc rest).toCircuitHom =
      rest.toCircuitHom.comp (P.quotientProj c) := rfl

theorem surjective_toCircuitHom {P Q : Circuit.{uP} A B}
    (chain : Circuit.AtomicQuotientChain P Q) : Function.Surjective chain.toCircuitHom := by
  induction chain with
  | refl _ => exact Function.surjective_id
  | step c _ _ ih => exact ih.comp (Circuit.quotientProj_surjective _ c)

end Circuit.AtomicQuotientChain

private noncomputable def circuitAtomicChainOfOrderChain {A : Type uA} {B : Type uB}
    {P₀ Q₀ : Type uP} [hP₀ : PartialOrder P₀] [hQ₀ : PartialOrder Q₀]
    (chain : Order.AtomicQuotientChain P₀ Q₀) :
    ∀ (inputMap : A → P₀) (outputMap : B → P₀),
      Σ' (R : Circuit.{uP} A B)
        (ch : Circuit.AtomicQuotientChain
          ({ Carrier := P₀, partialOrder := hP₀,
             inputMap := inputMap, outputMap := outputMap } : Circuit.{uP} A B) R)
        (iso : @OrderIso R.Carrier Q₀ R.partialOrder.toLE hQ₀.toLE),
        (∀ p : P₀, iso (ch.toCircuitHom p) = chain.toOrderHom p) ∧
        (∀ a : A, ch.toCircuitHom (inputMap a) = R.inputMap a) ∧
        (∀ b : B, ch.toCircuitHom (outputMap b) = R.outputMap b) :=
  @Order.AtomicQuotientChain.rec
    (fun (X Y : Type uP) [hX : PartialOrder X] [hY : PartialOrder Y]
        (ch₀ : Order.AtomicQuotientChain X Y) ↦
      ∀ (inputMap : A → X) (outputMap : B → X),
        Σ' (R : Circuit.{uP} A B)
          (ch : Circuit.AtomicQuotientChain
            ({ Carrier := X, partialOrder := hX,
               inputMap := inputMap, outputMap := outputMap } : Circuit.{uP} A B) R)
          (iso : @OrderIso R.Carrier Y R.partialOrder.toLE hY.toLE),
          (∀ p : X, iso (ch.toCircuitHom p) = ch₀.toOrderHom p) ∧
          (∀ a : A, ch.toCircuitHom (inputMap a) = R.inputMap a) ∧
          (∀ b : B, ch.toCircuitHom (outputMap b) = R.outputMap b))
    (fun X [hX : PartialOrder X] inputMap outputMap ↦
      let P : Circuit.{uP} A B :=
        { Carrier := X, partialOrder := hX, inputMap := inputMap, outputMap := outputMap }
      ⟨P, .refl P, @OrderIso.refl X hX.toLE, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩)
    (fun {X _Y} [_hX : PartialOrder X] [_hY : PartialOrder _Y]
        (c : CompatibleCongruence X) (hc : c.IsAtomic) _rest ih inputMap outputMap ↦
      let ⟨R, restCh, iso, hiso, hinp, hout⟩ :=
        ih (fun a ↦ c.mk (inputMap a)) (fun b ↦ c.mk (outputMap b))
      ⟨R, .step c hc restCh, iso, fun p ↦ hiso (c.mk p), hinp, hout⟩)
    P₀ Q₀ hP₀ hQ₀ chain

/-- On any circuit `P` with finite gate set `P.Carrier`, any quotient circuit `P / c` factors
up to circuit isomorphism as a finite composition of quotients by atomic compatible congruences
(Proposition 14). -/
theorem Circuit.exists_atomicQuotientChain {A : Type uA} {B : Type uB}
    (P : Circuit.{uP} A B) [Finite P] (c : CompatibleCongruence P) :
    ∃ (Q : Circuit.{uP} A B) (chain : Circuit.AtomicQuotientChain P Q)
      (e : CircuitIso (P.quotient c) Q),
      ∀ p : P, e (c.mk p) = chain.toCircuitHom p := by
  obtain ⟨Q₀, hQ₀, oChain, oIso, hoIso⟩ := c.exists_atomicQuotientChain
  let ⟨R, ch, iso, hiso, hinp, hout⟩ :=
    circuitAtomicChainOfOrderChain oChain P.inputMap P.outputMap
  let isoSymm := @OrderIso.symm _ _ R.partialOrder.toLE hQ₀.toLE iso
  have hcomp : ∀ p : P, isoSymm (oIso (c.mk p)) = ch.toCircuitHom p := fun p ↦ by
    apply iso.injective
    rw [iso.apply_symm_apply, hoIso, ← hiso]
  let eHom : CircuitHom (P.quotient c) R :=
    { toFun := fun q ↦ isoSymm (oIso q)
      monotone' := fun q₁ q₂ h ↦ (isoSymm.le_iff_le).2 (oIso.monotone h)
      map_input' := fun a ↦ by
        change R.inputMap a ≤ isoSymm (oIso (c.mk (P.inputMap a)))
        rw [hcomp, hinp a]
      map_output' := fun b ↦ by
        change isoSymm (oIso (c.mk (P.outputMap b))) ≤ R.outputMap b
        rw [hcomp, hout b] }
  let eInv : CircuitHom R (P.quotient c) :=
    { toFun := fun r ↦ oIso.symm (iso r)
      monotone' := fun _ _ h ↦ oIso.symm.monotone (iso.monotone h)
      map_input' := fun a ↦ by
        change c.mk (P.inputMap a) ≤ oIso.symm (iso (R.inputMap a))
        rw [← oIso.le_iff_le, oIso.apply_symm_apply, hoIso, ← hiso, hinp a]
      map_output' := fun b ↦ by
        change oIso.symm (iso (R.outputMap b)) ≤ c.mk (P.outputMap b)
        rw [← oIso.le_iff_le, oIso.apply_symm_apply, hoIso, ← hiso, hout b] }
  refine ⟨R, ch, ⟨eHom, eInv, ?_, ?_⟩, hcomp⟩
  · intro q
    let q' : c.Quotient := q
    exact (congrArg oIso.symm (iso.apply_symm_apply (oIso q'))).trans (oIso.symm_apply_apply q')
  · intro r
    change isoSymm (oIso (oIso.symm (iso r))) = r
    rw [oIso.apply_symm_apply, iso.symm_apply_apply]

end CircuitAtomicChains

/-! ### 3. Three elementary types of injective circuit morphisms -/

section InjectiveMorphismTypes

variable {A : Type uA} {B : Type uB}

/-- Partial order on `P ⊔ S` where `P` keeps its order and every element of `S` is isolated
(incomparable to all other elements). -/
def isolatedSumLE (P : Type uP) [LE P] (S : Type uS) : P ⊕ S → P ⊕ S → Prop
  | .inl p₁, .inl p₂ => p₁ ≤ p₂
  | .inr s₁, .inr s₂ => s₁ = s₂
  | _, _ => False

/-- Partial order instance on `P ⊕ S` making `S` a discrete incomparable summand. -/
@[instance_reducible]
def partialOrderIsolatedSum (P : Type uP) [PartialOrder P] (S : Type uS) :
    PartialOrder (P ⊕ S) where
  le := isolatedSumLE P S
  le_refl
    | .inl _ => le_rfl
    | .inr _ => rfl
  le_trans
    | .inl _, .inl _, .inl _ => fun h₁ h₂ ↦ h₁.trans h₂
    | .inr _, .inr _, .inr _ => fun h₁ h₂ ↦ h₁.trans h₂
    | .inl _, .inr _, _ => False.elim
    | .inr _, .inl _, _ => False.elim
    | .inl _, .inl _, .inr _ => fun _ ↦ False.elim
    | .inr _, .inr _, .inl _ => fun _ ↦ False.elim
  le_antisymm
    | .inl _, .inl _ => fun h₁ h₂ ↦ congrArg Sum.inl (le_antisymm h₁ h₂)
    | .inr _, .inr _ => fun h₁ _ ↦ congrArg Sum.inr h₁
    | .inl _, .inr _ => False.elim
    | .inr _, .inl _ => False.elim

/-- Wrapper type `Circuit.AddIsolatedCarrier P S` carrying the isolated-gates partial order. -/
def Circuit.AddIsolatedCarrier (P : Type uP) (S : Type uS) : Type (max uP uS) :=
  P ⊕ S

instance instPartialOrderAddIsolatedCarrier (P : Type uP) [PartialOrder P] (S : Type uS) :
    PartialOrder (Circuit.AddIsolatedCarrier P S) :=
  partialOrderIsolatedSum P S

/-- Circuit `P ⊔ S` obtained from `P` by adding isolated gates `S` (Definition 18(i)). -/
def Circuit.addIsolated (P : Circuit.{uP} A B) (S : Type uS) :
    Circuit.{max uP uS} A B where
  Carrier := Circuit.AddIsolatedCarrier P S
  inputMap a := Sum.inl (P.inputMap a)
  outputMap b := Sum.inl (P.outputMap b)

/-- Inclusion circuit embedding `P ↪ P ⊔ S` adding isolated gates `S` (Definition 18(i)). -/
def Circuit.addIsolatedEmb (P : Circuit.{uP} A B) (S : Type uS) :
    CircuitEmbedding P (P.addIsolated S) where
  toFun := Sum.inl
  monotone' _ _ h := h
  map_input' _ := le_rfl
  map_output' _ := le_rfl
  le_of_le' _ _ h := h

@[simp, grind =]
theorem Circuit.addIsolatedEmb_apply (P : Circuit.{uP} A B) (S : Type uS) (p : P) :
    P.addIsolatedEmb S p = Sum.inl p := rfl

/-- Predicate expressing that a map `f : P → Q` *adds isolated gates* up to explicit identification
`Q = P ⊔ S`, i.e., `f` is `Circuit.addIsolatedEmb P S` up to circuit isomorphism. -/
def CircuitHom.AddsIsolatedGates {P : Circuit.{uP} A B} {Q : Circuit.{uQ} A B}
    (f : CircuitHom P Q) : Prop :=
  ∃ (S : Type uQ) (e : CircuitIso (P.addIsolated S) Q),
    ∀ p : P, e (P.addIsolatedEmb S p) = f p

/-- A morphism of the form `id : (P, ≤, λ, μ) → (P, ≤', λ, μ)` on the same gate set `P` and
input/output maps where `p ≤ q → p ≤' q` *adds wires* (Definition 18(ii)). -/
def Circuit.IsWireAddition (P Q : Circuit.{uP} A B) : Prop :=
  ∃ hEq : P.Carrier = Q.Carrier,
    (∀ p₁ p₂ : P, p₁ ≤ p₂ → hEq ▸ p₁ ≤ hEq ▸ p₂) ∧
    (∀ a : A, hEq ▸ P.inputMap a = Q.inputMap a) ∧
    (∀ b : B, hEq ▸ P.outputMap b = Q.outputMap b)

/-- Canonical wire-addition circuit morphism `(P, ≤, λ, μ) → (Q, ≤', λ, μ)` when `P` and `Q` share
carrier and input/output maps with refined order `≤ ⊆ ≤'`. -/
def Circuit.addWiresHom {P Q : Circuit.{uP} A B}
    (hcarrier : P.Carrier = Q.Carrier)
    (hle : ∀ p₁ p₂ : P, p₁ ≤ p₂ → hcarrier ▸ p₁ ≤ hcarrier ▸ p₂)
    (hinp : ∀ a : A, hcarrier ▸ P.inputMap a = Q.inputMap a)
    (hout : ∀ b : B, hcarrier ▸ P.outputMap b = Q.outputMap b) :
    CircuitHom P Q where
  toFun p := hcarrier ▸ p
  monotone' _ _ h := hle _ _ h
  map_input' a := le_of_eq (hinp a).symm
  map_output' b := le_of_eq (hout b)

private theorem eqRec_injective {α β : Type uP} (h : α = β) :
    Function.Injective (fun x : α ↦ h ▸ x) := by
  cases h
  exact Function.injective_id

theorem Circuit.addWiresHom_injective {P Q : Circuit.{uP} A B}
    (hcarrier : P.Carrier = Q.Carrier)
    (hle : ∀ p₁ p₂ : P, p₁ ≤ p₂ → hcarrier ▸ p₁ ≤ hcarrier ▸ p₂)
    (hinp : ∀ a : A, hcarrier ▸ P.inputMap a = Q.inputMap a)
    (hout : ∀ b : B, hcarrier ▸ P.outputMap b = Q.outputMap b) :
    Function.Injective (Circuit.addWiresHom hcarrier hle hinp hout) :=
  eqRec_injective hcarrier

/-- Predicate expressing that a circuit morphism `f : P → Q` *adds wires* up to circuit
isomorphism (Definition 18(ii)). -/
def CircuitHom.AddsWires {P : Circuit.{uP} A B} {Q : Circuit.{uQ} A B}
    (f : CircuitHom P Q) : Prop :=
  ∃ (P' Q' : Circuit.{uQ} A B)
    (eP : CircuitIso P P') (eQ : CircuitIso Q' Q)
    (hcarrier : P'.Carrier = Q'.Carrier)
    (hle : ∀ p₁ p₂ : P', p₁ ≤ p₂ → hcarrier ▸ p₁ ≤ hcarrier ▸ p₂)
    (hinp : ∀ a : A, hcarrier ▸ P'.inputMap a = Q'.inputMap a)
    (hout : ∀ b : B, hcarrier ▸ P'.outputMap b = Q'.outputMap b),
    ∀ p : P, eQ (Circuit.addWiresHom hcarrier hle hinp hout (eP p)) = f p

/-- Circuit obtained from `P` by replacing the input and output maps while keeping the same
carrier and partial order. -/
def Circuit.withInputOutput (P : Circuit.{uP} A B) (input' : A → P) (output' : B → P) :
    Circuit.{uP} A B where
  Carrier := P.Carrier
  partialOrder := P.partialOrder
  inputMap := input'
  outputMap := output'

/-- A circuit morphism `id : (P, ≤, λ, μ) → (P, ≤, λ', μ')` on the same poset `(P, ≤)` satisfying
`λ'(a) ≤ λ(a)` and `μ(b) ≤ μ'(b)` *advances inputs and delays outputs* (Definition 18(iii));
it is always a circuit embedding. -/
def Circuit.shiftInputOutputEmb (P : Circuit.{uP} A B) (input' : A → P) (output' : B → P)
    (hinp : ∀ a : A, input' a ≤ P.inputMap a)
    (hout : ∀ b : B, P.outputMap b ≤ output' b) :
    CircuitEmbedding P (P.withInputOutput input' output') where
  toFun := id
  monotone' := monotone_id
  map_input' := hinp
  map_output' := hout
  le_of_le' _ _ h := h

/-- Predicate expressing that a circuit morphism `f : P → Q` *advances inputs and delays outputs*
up to circuit isomorphism (Definition 18(iii)). -/
def CircuitHom.AdvancesInputsDelaysOutputs {P : Circuit.{uP} A B} {Q : Circuit.{uQ} A B}
    (f : CircuitHom P Q) : Prop :=
  ∃ (P' : Circuit.{uQ} A B) (input' : A → P') (output' : B → P')
    (hinp : ∀ a : A, input' a ≤ P'.inputMap a)
    (hout : ∀ b : B, P'.outputMap b ≤ output' b)
    (eP : CircuitIso P P')
    (eQ : CircuitIso (P'.withInputOutput input' output') Q),
    ∀ p : P, eQ (P'.shiftInputOutputEmb input' output' hinp hout (eP p)) = f p

theorem Circuit.addIsolatedEmb_addsIsolatedGates (P : Circuit.{uP} A B) (S : Type (max uP uQ)) :
    (P.addIsolatedEmb S).toCircuitHom.AddsIsolatedGates :=
  ⟨S, CircuitIso.refl _, fun _ ↦ rfl⟩

theorem Circuit.addWiresHom_addsWires {P Q : Circuit.{uP} A B}
    (hcarrier : P.Carrier = Q.Carrier)
    (hle : ∀ p₁ p₂ : P, p₁ ≤ p₂ → hcarrier ▸ p₁ ≤ hcarrier ▸ p₂)
    (hinp : ∀ a : A, hcarrier ▸ P.inputMap a = Q.inputMap a)
    (hout : ∀ b : B, hcarrier ▸ P.outputMap b = Q.outputMap b) :
    (Circuit.addWiresHom hcarrier hle hinp hout).AddsWires :=
  ⟨P, Q, CircuitIso.refl P, CircuitIso.refl Q, hcarrier, hle, hinp, hout, fun _ ↦ rfl⟩

theorem Circuit.shiftInputOutputEmb_advancesInputsDelaysOutputs
    (P : Circuit.{uP} A B) (input' : A → P) (output' : B → P)
    (hinp : ∀ a : A, input' a ≤ P.inputMap a)
    (hout : ∀ b : B, P.outputMap b ≤ output' b) :
    (P.shiftInputOutputEmb input' output' hinp hout).toCircuitHom.AdvancesInputsDelaysOutputs :=
  ⟨P, input', output', hinp, hout, CircuitIso.refl P,
    CircuitIso.refl (P.withInputOutput input' output'), fun _ ↦ rfl⟩

end InjectiveMorphismTypes

/-! ### 4. Four-step and finite atomic factorization theorems -/

section FactorizationTheorem

variable {A : Type uA} {B : Type uB}

/-- Intermediate circuit `Q̃ = (Q, ≤_Q, f ∘ λ_P, f ∘ μ_P)` in Theorem 20. -/
def CircuitHom.tildeCircuit {P : Circuit.{uP} A B} {Q : Circuit.{uQ} A B}
    (f : CircuitHom P Q) : Circuit.{uQ} A B :=
  Q.withInputOutput (fun a ↦ f (P.inputMap a)) (fun b ↦ f (P.outputMap b))

private noncomputable def factorEquivSumCompl {α : Type uP} {β : Type uQ}
    (φ : α → β) (hφ : Function.Injective φ) :
    α ⊕ {y : β // y ∉ Set.range φ} ≃ β := by
  classical
  exact
    { toFun := Sum.elim φ Subtype.val
      invFun := fun y ↦
        if hy : y ∈ Set.range φ then Sum.inl (Classical.choose hy) else Sum.inr ⟨y, hy⟩
      left_inv := fun x ↦ by
        rcases x with x | ⟨y, hy⟩
        · have hx : φ x ∈ Set.range φ := ⟨x, rfl⟩
          simp only [Sum.elim_inl, hx, ↓reduceDIte]
          exact congrArg Sum.inl (hφ (Classical.choose_spec hx))
        · simp only [Sum.elim_inr, hy, ↓reduceDIte]
      right_inv := fun y ↦ by
        by_cases hy : y ∈ Set.range φ
        · simp only [hy, ↓reduceDIte, Sum.elim_inl]
          exact Classical.choose_spec hy
        · simp only [hy, ↓reduceDIte, Sum.elim_inr] }

private lemma factor_threeStep_of_injective {R : Circuit.{uR} A B} {Q : Circuit.{uQ} A B}
    (g : CircuitHom R Q) (hg : Function.Injective g) :
    ∃ (S : Type uQ)
      (P₂ : Circuit.{max uR uQ} A B)
      (input' : A → P₂) (output' : B → P₂)
      (hinp : ∀ a : A, input' a ≤ P₂.inputMap a)
      (hout : ∀ b : B, P₂.outputMap b ≤ output' b)
      (ι : CircuitHom R (R.addIsolated S))
      (w : CircuitHom (R.addIsolated S) P₂)
      (r : CircuitHom P₂ (P₂.withInputOutput input' output'))
      (e : CircuitIso (P₂.withInputOutput input' output') Q),
      (∀ x : R, e (r (w (ι x))) = g x) ∧
      ι = (R.addIsolatedEmb S).toCircuitHom ∧
      (∃ (hcarrier : (R.addIsolated S).Carrier = P₂.Carrier)
         (hle : ∀ x₁ x₂ : R.addIsolated S, x₁ ≤ x₂ → hcarrier ▸ x₁ ≤ hcarrier ▸ x₂)
         (hinpW : ∀ a : A, hcarrier ▸ (R.addIsolated S).inputMap a = P₂.inputMap a)
         (houtW : ∀ b : B, hcarrier ▸ (R.addIsolated S).outputMap b = P₂.outputMap b),
        w = Circuit.addWiresHom hcarrier hle hinpW houtW) ∧
      r = (P₂.shiftInputOutputEmb input' output' hinp hout).toCircuitHom := by
  let S := {q : Q // q ∉ Set.range g}
  let P₁ := R.addIsolated S
  let eqv : P₁.Carrier ≃ Q.Carrier := factorEquivSumCompl g hg
  let hOrd₂ : PartialOrder P₁.Carrier := PartialOrder.lift eqv eqv.injective
  let P₂ : Circuit.{max uR uQ} A B :=
    { Carrier := P₁.Carrier
      partialOrder := hOrd₂
      inputMap := P₁.inputMap
      outputMap := P₁.outputMap }
  let input' : A → P₂ := fun a ↦ eqv.symm (Q.inputMap a)
  let output' : B → P₂ := fun b ↦ eqv.symm (Q.outputMap b)
  have hinp : ∀ a : A, P₂.partialOrder.le (input' a) (P₂.inputMap a) := fun a ↦ by
    change eqv (eqv.symm (Q.inputMap a)) ≤ eqv (Sum.inl (R.inputMap a))
    rw [eqv.apply_symm_apply]
    exact g.map_input a
  have hout : ∀ b : B, P₂.partialOrder.le (P₂.outputMap b) (output' b) := fun b ↦ by
    change eqv (Sum.inl (R.outputMap b)) ≤ eqv (eqv.symm (Q.outputMap b))
    rw [eqv.apply_symm_apply]
    exact g.map_output b
  have hle : ∀ x₁ x₂ : P₁,
      P₁.partialOrder.le x₁ x₂ → P₂.partialOrder.le x₁ x₂ := by
    intro x₁ x₂ hx
    change eqv x₁ ≤ eqv x₂
    rcases x₁ with r₁ | ⟨s₁, hs₁⟩ <;> rcases x₂ with r₂ | ⟨s₂, hs₂⟩
    · exact g.monotone hx
    · exact False.elim hx
    · exact False.elim hx
    · have hs : (⟨s₁, hs₁⟩ : S) = ⟨s₂, hs₂⟩ := hx
      rw [hs]
  let ι := (R.addIsolatedEmb S).toCircuitHom
  let w : CircuitHom P₁ P₂ :=
    Circuit.addWiresHom rfl hle (fun _ ↦ rfl) (fun _ ↦ rfl)
  let r := (P₂.shiftInputOutputEmb input' output' hinp hout).toCircuitHom
  let e : CircuitIso (P₂.withInputOutput input' output') Q :=
    { toHom :=
        { toFun := eqv
          monotone' := fun _ _ h ↦ h
          map_input' := fun a ↦ by
            change Q.inputMap a ≤ eqv (eqv.symm (Q.inputMap a))
            rw [eqv.apply_symm_apply]
          map_output' := fun b ↦ by
            change eqv (eqv.symm (Q.outputMap b)) ≤ Q.outputMap b
            rw [eqv.apply_symm_apply] }
      invHom :=
        { toFun := eqv.symm
          monotone' := fun q₁ q₂ h ↦ by
            change eqv (eqv.symm q₁) ≤ eqv (eqv.symm q₂)
            rwa [eqv.apply_symm_apply, eqv.apply_symm_apply]
          map_input' := fun _ ↦ le_rfl
          map_output' := fun _ ↦ le_rfl }
      left_inv' := eqv.left_inv
      right_inv' := eqv.right_inv }
  refine ⟨S, P₂, input', output', hinp, hout, ι, w, r, e, fun x ↦ rfl, rfl,
    ⟨rfl, hle, fun _ ↦ rfl, fun _ ↦ rfl, rfl⟩, rfl⟩

/-- **Injective Morphism Factorization (Theorem 20, step 2)**:
every injective circuit morphism `g : R → Q` factors up to isomorphism as isolated-gate addition,
wire addition, and input-advancing/output-delaying. -/
theorem CircuitHom.exists_injective_threeStep_factorization {R : Circuit.{uR} A B}
    {Q : Circuit.{uQ} A B} (g : CircuitHom R Q) (hg : Function.Injective g) :
    ∃ (S : Type uQ)
      (P₂ : Circuit.{max uR uQ} A B)
      (input' : A → P₂) (output' : B → P₂)
      (hinp : ∀ a : A, input' a ≤ P₂.inputMap a)
      (hout : ∀ b : B, P₂.outputMap b ≤ output' b)
      (ι : CircuitHom R (R.addIsolated S))
      (w : CircuitHom (R.addIsolated S) P₂)
      (r : CircuitHom P₂ (P₂.withInputOutput input' output'))
      (e : CircuitIso (P₂.withInputOutput input' output') Q),
      (∀ x : R, e (r (w (ι x))) = g x) ∧
      ι = (R.addIsolatedEmb S).toCircuitHom ∧
      (∃ (hcarrier : (R.addIsolated S).Carrier = P₂.Carrier)
         (hle : ∀ x₁ x₂ : R.addIsolated S, x₁ ≤ x₂ → hcarrier ▸ x₁ ≤ hcarrier ▸ x₂)
         (hinpW : ∀ a : A, hcarrier ▸ (R.addIsolated S).inputMap a = P₂.inputMap a)
         (houtW : ∀ b : B, hcarrier ▸ (R.addIsolated S).outputMap b = P₂.outputMap b),
        w = Circuit.addWiresHom hcarrier hle hinpW houtW) ∧
      r = (P₂.shiftInputOutputEmb input' output' hinp hout).toCircuitHom :=
  factor_threeStep_of_injective g hg

/-- **Morphism Factorization Theorem (Theorem 20, forward)**:
every circuit morphism `f : P → Q` factors up to circuit isomorphism as a composition of four maps:
1. a quotient by a compatible congruence on `P`;
2. an inclusion adding isolated gates;
3. a map adding wires (preserving the carrier and input/output maps while strengthening `≤`);
4. an embedding advancing inputs and delaying outputs. -/
theorem CircuitHom.exists_fourStep_factorization {P : Circuit.{uP} A B} {Q : Circuit.{uQ} A B}
    (f : CircuitHom P Q) :
    ∃ (c : CompatibleCongruence P)
      (S : Type uQ)
      (P₂ : Circuit.{max uP uQ} A B)
      (input' : A → P₂) (output' : B → P₂)
      (hinp : ∀ a : A, input' a ≤ P₂.inputMap a)
      (hout : ∀ b : B, P₂.outputMap b ≤ output' b)
      (π : CircuitHom P (P.quotient c))
      (ι : CircuitHom (P.quotient c) ((P.quotient c).addIsolated S))
      (w : CircuitHom ((P.quotient c).addIsolated S) P₂)
      (r : CircuitHom P₂ (P₂.withInputOutput input' output'))
      (e : CircuitIso (P₂.withInputOutput input' output') Q),
      (∀ p : P, e (r (w (ι (π p)))) = f p) ∧
      π = P.quotientProj c ∧
      ι = ((P.quotient c).addIsolatedEmb S).toCircuitHom ∧
      (∃ (hcarrier : ((P.quotient c).addIsolated S).Carrier = P₂.Carrier)
         (hle : ∀ x₁ x₂ : (P.quotient c).addIsolated S,
            x₁ ≤ x₂ → hcarrier ▸ x₁ ≤ hcarrier ▸ x₂)
         (hinpW : ∀ a : A,
            hcarrier ▸ ((P.quotient c).addIsolated S).inputMap a = P₂.inputMap a)
         (houtW : ∀ b : B,
            hcarrier ▸ ((P.quotient c).addIsolated S).outputMap b = P₂.outputMap b),
        w = Circuit.addWiresHom hcarrier hle hinpW houtW) ∧
      r = (P₂.shiftInputOutputEmb input' output' hinp hout).toCircuitHom := by
  obtain ⟨S, P₂, input', output', hinp, hout, ι, w, r, e, hcomp, hι, hw, hr⟩ :=
    factor_threeStep_of_injective f.quotientFactor f.quotientFactor_injective
  refine ⟨f.ker, S, P₂, input', output', hinp, hout, P.quotientProj f.ker, ι, w, r, e,
    fun p ↦ hcomp (f.ker.mk p), rfl, hι, hw, hr⟩

/-- **Finite Morphism Factorization Theorem (Theorem 20 for finite `P`)**:
for any circuit morphism `f : P → Q` from a circuit `P` with finite gate set, `P / ker f` factors
into a finite sequence of atomic compatible congruence quotients followed by adding isolated gates,
adding wires, and advancing inputs / delaying outputs. -/
theorem CircuitHom.exists_finite_atomic_factorization {P : Circuit.{uP} A B}
    {Q : Circuit.{uQ} A B} (f : CircuitHom P Q) [Finite P] :
    ∃ (P_q : Circuit.{uP} A B)
      (qChain : Circuit.AtomicQuotientChain P P_q)
      (S : Type uQ)
      (P₂ : Circuit.{max uP uQ} A B)
      (input' : A → P₂) (output' : B → P₂)
      (hinp : ∀ a : A, input' a ≤ P₂.inputMap a)
      (hout : ∀ b : B, P₂.outputMap b ≤ output' b)
      (ι : CircuitHom P_q (P_q.addIsolated S))
      (w : CircuitHom (P_q.addIsolated S) P₂)
      (r : CircuitHom P₂ (P₂.withInputOutput input' output'))
      (e : CircuitIso (P₂.withInputOutput input' output') Q),
      (∀ p : P, e (r (w (ι (qChain.toCircuitHom p)))) = f p) ∧
      ι = (P_q.addIsolatedEmb S).toCircuitHom ∧
      (∃ (hcarrier : (P_q.addIsolated S).Carrier = P₂.Carrier)
         (hle : ∀ x₁ x₂ : P_q.addIsolated S, x₁ ≤ x₂ → hcarrier ▸ x₁ ≤ hcarrier ▸ x₂)
         (hinpW : ∀ a : A,
            hcarrier ▸ (P_q.addIsolated S).inputMap a = P₂.inputMap a)
         (houtW : ∀ b : B,
            hcarrier ▸ (P_q.addIsolated S).outputMap b = P₂.outputMap b),
        w = Circuit.addWiresHom hcarrier hle hinpW houtW) ∧
      r = (P₂.shiftInputOutputEmb input' output' hinp hout).toCircuitHom := by
  obtain ⟨P_q, qChain, eQuot, heQuot⟩ := P.exists_atomicQuotientChain f.ker
  let f' : CircuitHom P_q Q := f.quotientFactor.comp eQuot.invHom
  have hf'_inj : Function.Injective f' :=
    f.quotientFactor_injective.comp eQuot.symm.injective
  obtain ⟨S, P₂, input', output', hinp, hout, ι, w, r, e, hcomp, hι, hw, hr⟩ :=
    factor_threeStep_of_injective f' hf'_inj
  refine ⟨P_q, qChain, S, P₂, input', output', hinp, hout, ι, w, r, e, ?_, hι, hw, hr⟩
  intro p
  rw [hcomp (qChain.toCircuitHom p), ← heQuot p]
  have hInv : eQuot.invHom (eQuot (f.ker.mk p)) = f.ker.mk p :=
    eQuot.invHom_apply (f.ker.mk p)
  change f.quotientFactor (eQuot.invHom (eQuot (f.ker.mk p))) = f p
  rw [hInv]
  exact f.quotientFactor_apply p

/-- Composite of a quotient morphism, an isolated-gate addition, a wire addition, an
input-advancing/output-delaying map, and a circuit isomorphism (Theorem 20). -/
def CircuitHom.compFourStep {P : Circuit.{uP} A B} {Q : Circuit.{uQ} A B}
    {P₁ : Circuit.{uP} A B} {P₂ P₃ P₄ : Circuit.{max uP uQ} A B}
    (f₁ : CircuitHom P P₁) (f₂ : CircuitHom P₁ P₂) (f₃ : CircuitHom P₂ P₃)
    (f₄ : CircuitHom P₃ P₄) (e : CircuitIso P₄ Q) : CircuitHom P Q :=
  e.toHom.comp (f₄.comp (f₃.comp (f₂.comp f₁)))

/-- Full iff form of Theorem 20 in canonical four-step form for an arbitrary gate function
`f₀ : P → Q`: `f₀` is the underlying map of a circuit morphism if and only if it factors (up to
circuit isomorphism) as a quotient by a compatible congruence, an isolated-gate addition, a wire
addition, and an input-advancing/output-delaying embedding. -/
theorem exists_circuitHom_iff_fourStep_factorization
    {P : Circuit.{uP} A B} {Q : Circuit.{uQ} A B} (f₀ : P → Q) :
    (∃ f : CircuitHom P Q, (f : P → Q) = f₀) ↔
      ∃ (c : CompatibleCongruence P)
        (S : Type uQ)
        (P₂ : Circuit.{max uP uQ} A B)
        (input' : A → P₂) (output' : B → P₂)
        (hinp : ∀ a : A, input' a ≤ P₂.inputMap a)
        (hout : ∀ b : B, P₂.outputMap b ≤ output' b)
        (π : CircuitHom P (P.quotient c))
        (ι : CircuitHom (P.quotient c) ((P.quotient c).addIsolated S))
        (w : CircuitHom ((P.quotient c).addIsolated S) P₂)
        (r : CircuitHom P₂ (P₂.withInputOutput input' output'))
        (e : CircuitIso (P₂.withInputOutput input' output') Q),
        (∀ p : P, e (r (w (ι (π p)))) = f₀ p) ∧
        π = P.quotientProj c ∧
        ι = ((P.quotient c).addIsolatedEmb S).toCircuitHom ∧
        (∃ (hcarrier : ((P.quotient c).addIsolated S).Carrier = P₂.Carrier)
           (hle : ∀ x₁ x₂ : (P.quotient c).addIsolated S,
              x₁ ≤ x₂ → hcarrier ▸ x₁ ≤ hcarrier ▸ x₂)
           (hinpW : ∀ a : A,
              hcarrier ▸ ((P.quotient c).addIsolated S).inputMap a = P₂.inputMap a)
           (houtW : ∀ b : B,
              hcarrier ▸ ((P.quotient c).addIsolated S).outputMap b = P₂.outputMap b),
          w = Circuit.addWiresHom hcarrier hle hinpW houtW) ∧
        r = (P₂.shiftInputOutputEmb input' output' hinp hout).toCircuitHom := by
  refine ⟨?_, ?_⟩
  · rintro ⟨f, rfl⟩
    exact f.exists_fourStep_factorization
  · rintro ⟨c, S, P₂, input', output', hinp, hout, π, ι, w, r, e, hcomp, _, _, _, _⟩
    exact ⟨CircuitHom.compFourStep π ι w r e, funext hcomp⟩

/-- An arbitrary finite sequence of the four elementary circuit rewrite operations (quotient by a
compatible congruence, isolated-gate addition, wire addition, and input-advancing/output-delaying),
terminated by a circuit isomorphism (Theorem 20). -/
inductive Circuit.RewriteChain :
    Circuit.{uP} A B → Circuit.{uQ} A B → Type (max uA uB (max uP uQ + 1))
  | iso {P : Circuit.{uP} A B} {Q : Circuit.{uQ} A B} (e : CircuitIso P Q) :
      Circuit.RewriteChain P Q
  | quotient {P : Circuit.{uP} A B} {Q : Circuit.{uQ} A B}
      (c : CompatibleCongruence P) (rest : Circuit.RewriteChain (P.quotient c) Q) :
      Circuit.RewriteChain P Q
  | addIsolated {P : Circuit.{uP} A B} {Q : Circuit.{uQ} A B}
      (S : Type uP) (rest : Circuit.RewriteChain (P.addIsolated S) Q) :
      Circuit.RewriteChain P Q
  | addWires {P P' : Circuit.{uP} A B} {Q : Circuit.{uQ} A B}
      (hcarrier : P.Carrier = P'.Carrier)
      (hle : ∀ x₁ x₂ : P, x₁ ≤ x₂ → hcarrier ▸ x₁ ≤ hcarrier ▸ x₂)
      (hinpW : ∀ a : A, hcarrier ▸ P.inputMap a = P'.inputMap a)
      (houtW : ∀ b : B, hcarrier ▸ P.outputMap b = P'.outputMap b)
      (rest : Circuit.RewriteChain P' Q) :
      Circuit.RewriteChain P Q
  | shiftInputOutput {P : Circuit.{uP} A B} {Q : Circuit.{uQ} A B}
      (input' : A → P) (output' : B → P)
      (hinp : ∀ a : A, input' a ≤ P.inputMap a)
      (hout : ∀ b : B, P.outputMap b ≤ output' b)
      (rest : Circuit.RewriteChain (P.withInputOutput input' output') Q) :
      Circuit.RewriteChain P Q

/-- Composite circuit morphism `P → Q` induced by an arbitrary finite `Circuit.RewriteChain P Q`. -/
def Circuit.RewriteChain.toCircuitHom {P : Circuit.{uP} A B} {Q : Circuit.{uQ} A B} :
    Circuit.RewriteChain P Q → CircuitHom P Q
  | .iso e => e.toHom
  | .quotient c rest => rest.toCircuitHom.comp (P.quotientProj c)
  | .addIsolated S rest => rest.toCircuitHom.comp (P.addIsolatedEmb S).toCircuitHom
  | .addWires hcarrier hle hinpW houtW rest =>
      rest.toCircuitHom.comp (Circuit.addWiresHom hcarrier hle hinpW houtW)
  | .shiftInputOutput input' output' hinp hout rest =>
      rest.toCircuitHom.comp (P.shiftInputOutputEmb input' output' hinp hout).toCircuitHom

/-- Universe lift of a circuit `P : Circuit.{uP} A B` via `ULift.{uQ}` on its gate carrier. -/
def Circuit.ulift (P : Circuit.{uP, uA, uB} A B) : Circuit.{max uP uQ, uA, uB} A B where
  Carrier := ULift.{uQ} P.Carrier
  partialOrder :=
    { le x y := P.partialOrder.le x.down y.down
      lt x y := P.partialOrder.lt x.down y.down
      le_refl x := P.partialOrder.le_refl x.down
      le_trans _ _ _ := P.partialOrder.le_trans _ _ _
      le_antisymm _ _ h₁ h₂ := congrArg ULift.up (P.partialOrder.le_antisymm _ _ h₁ h₂)
      lt_iff_le_not_ge _ _ := P.partialOrder.lt_iff_le_not_ge _ _ }
  inputMap a := ULift.up (P.inputMap a)
  outputMap b := ULift.up (P.outputMap b)

/-- Canonical circuit isomorphism `P ≃ P.ulift`. -/
def Circuit.isoULift (P : Circuit.{uP, uA, uB} A B) :
    CircuitIso P (Circuit.ulift.{uA, uB, uP, uQ} P) where
  toHom :=
    { toFun := ULift.up
      monotone' _ _ h := h
      map_input' _ := P.partialOrder.le_refl _
      map_output' _ := P.partialOrder.le_refl _ }
  invHom :=
    { toFun := ULift.down
      monotone' _ _ h := h
      map_input' _ := P.partialOrder.le_refl _
      map_output' _ := P.partialOrder.le_refl _ }
  left_inv' _ := rfl
  right_inv' _ := rfl

/-- Full arbitrary-finite-sequence characterization of Theorem 20: a gate map `f₀ : P → Q`
defines a circuit morphism if and only if it is the composite of a finite sequence of quotients,
isolated-gate additions, wire additions, and input-advancing/output-delaying maps (up to circuit
isomorphism). -/
theorem exists_circuitHom_iff_rewriteChain
    {P : Circuit.{uP} A B} {Q : Circuit.{uQ} A B} (f₀ : P → Q) :
    (∃ f : CircuitHom P Q, (f : P → Q) = f₀) ↔
      ∃ (P' : Circuit.{max uP uQ} A B) (e₀ : CircuitIso P P')
        (ch : Circuit.RewriteChain P' Q),
        ∀ p : P, ch.toCircuitHom (e₀ p) = f₀ p := by
  refine ⟨?_, ?_⟩
  · rintro ⟨f, rfl⟩
    let P₀ : Circuit.{max uP uQ} A B := Circuit.ulift.{uA, uB, uP, uQ} P
    let e₀ : CircuitIso P P₀ := Circuit.isoULift.{uA, uB, uP, uQ} P
    let Q₁ : Circuit.{max uP uQ} A B :=
      { Carrier := ULift.{uP} Q.Carrier
        partialOrder :=
          { le x y := Q.partialOrder.le x.down y.down
            lt x y := Q.partialOrder.lt x.down y.down
            le_refl x := Q.partialOrder.le_refl x.down
            le_trans _ _ _ := Q.partialOrder.le_trans _ _ _
            le_antisymm _ _ h₁ h₂ := congrArg ULift.up (Q.partialOrder.le_antisymm _ _ h₁ h₂)
            lt_iff_le_not_ge _ _ := Q.partialOrder.lt_iff_le_not_ge _ _ }
        inputMap a := ULift.up (Q.inputMap a)
        outputMap b := ULift.up (Q.outputMap b) }
    let eQ₁ : CircuitIso Q₁ Q :=
      { toHom :=
          { toFun := ULift.down
            monotone' _ _ h := h
            map_input' _ := Q.partialOrder.le_refl _
            map_output' _ := Q.partialOrder.le_refl _ }
        invHom :=
          { toFun := ULift.up
            monotone' _ _ h := h
            map_input' _ := Q.partialOrder.le_refl _
            map_output' _ := Q.partialOrder.le_refl _ }
        left_inv' _ := rfl
        right_inv' _ := rfl }
    let f' : CircuitHom P₀ Q₁ := eQ₁.invHom.comp (f.comp e₀.invHom)
    obtain ⟨c, S, P₂, input', output', hinp, hout, π, ι, w, r, e, hcomp, hπ, hι,
      ⟨hcarrier, hle, hinpW, houtW, hw⟩, hr⟩ := f'.exists_fourStep_factorization
    let ch : Circuit.RewriteChain P₀ Q :=
      .quotient c (.addIsolated S (.addWires hcarrier hle hinpW houtW
        (.shiftInputOutput input' output' hinp hout (.iso (e.trans eQ₁)))))
    refine ⟨P₀, e₀, ch, fun p ↦ ?_⟩
    have hstep : ch.toCircuitHom (e₀ p) = eQ₁ (e (r (w (ι (π (e₀ p)))))) := by
      dsimp [ch]
      rw [hπ, hι, hw, hr]
      rfl
    rw [hstep, hcomp (e₀ p)]
    rfl
  · rintro ⟨P', e₀, ch, hch⟩
    exact ⟨ch.toCircuitHom.comp e₀.toHom, funext hch⟩

/-- Same-universe specialization of Theorem 20's arbitrary-finite-sequence characterization:
for `P Q : Circuit.{uP} A B`, `f₀ : P → Q` defines a circuit morphism if and only if it is
pointwise equal to `ch.toCircuitHom` for a finite `Circuit.RewriteChain P Q`. -/
theorem exists_circuitHom_iff_rewriteChain_sameUniverse
    {P Q : Circuit.{uP} A B} (f₀ : P → Q) :
    (∃ f : CircuitHom P Q, (f : P → Q) = f₀) ↔
      ∃ ch : Circuit.RewriteChain P Q, (ch.toCircuitHom : P → Q) = f₀ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨f, rfl⟩
    obtain ⟨c, S, P₂, input', output', hinp, hout, π, ι, w, r, e, hcomp, hπ, hι,
      ⟨hcarrier, hle, hinpW, houtW, hw⟩, hr⟩ := f.exists_fourStep_factorization
    let ch : Circuit.RewriteChain P Q :=
      .quotient c (.addIsolated S (.addWires hcarrier hle hinpW houtW
        (.shiftInputOutput input' output' hinp hout (.iso e))))
    refine ⟨ch, ?_⟩
    ext p
    have hstep : ch.toCircuitHom p = e (r (w (ι (π p)))) := by
      dsimp [ch]
      rw [hπ, hι, hw, hr]
      rfl
    exact hstep.trans (hcomp p)
  · rintro ⟨ch, hch⟩
    exact ⟨ch.toCircuitHom, hch⟩

end FactorizationTheorem

/-! ### 5. Quotient sharpness witnesses and concrete rewrite example from Section 2 -/

section Examples

/-- Three-element chain `p < q < r` from Example 11 of Section 2. -/
inductive ThreeChainGate : Type
  | p | q | r
  deriving DecidableEq

/-- Canonical embedding of `ThreeChainGate` into `Fin 3`. -/
def ThreeChainGate.toFin : ThreeChainGate → Fin 3
  | .p => 0
  | .q => 1
  | .r => 2

theorem ThreeChainGate.toFin_injective : Function.Injective ThreeChainGate.toFin
  | .p, .p, _ => rfl
  | .q, .q, _ => rfl
  | .r, .r, _ => rfl

instance instPartialOrderThreeChainGate : PartialOrder ThreeChainGate where
  le x y := (ThreeChainGate.toFin x).val ≤ (ThreeChainGate.toFin y).val
  le_refl _ := Nat.le_refl _
  le_trans _ _ _ := Nat.le_trans
  le_antisymm _ _ h₁ h₂ := ThreeChainGate.toFin_injective (Fin.ext (Nat.le_antisymm h₁ h₂))

/-- Class map identifying the endpoints `{p, r}` of `ThreeChainGate` (Example 11). -/
def threeChainMergeEndsClass : ThreeChainGate → Fin 2
  | .p => 0
  | .q => 1
  | .r => 0

/-- Equivalence relation on `ThreeChainGate` with classes `{p, r}` and `{q}` (Example 11). -/
def threeChainMergeEndsSetoid : Setoid ThreeChainGate :=
  Setoid.ker threeChainMergeEndsClass

/-- Example 11, first claim: on the three-element chain `p < q < r`, merging `{p, r}` and `{q}`
yields a non-antisymmetric quotient relation (not a compatible congruence). -/
theorem nonCompatibleThreeChain :
    ¬ IsCompatibleCongruence threeChainMergeEndsSetoid := by
  intro h
  have hpr : threeChainMergeEndsSetoid .p .r := rfl
  have hpq_le : (ThreeChainGate.p : ThreeChainGate) ≤ .q := by decide
  have hqr_le : (ThreeChainGate.q : ThreeChainGate) ≤ .r := by decide
  have hpq : Relation.TransGen (QuotientRel threeChainMergeEndsSetoid)
      (Quotient.mk threeChainMergeEndsSetoid .p) (Quotient.mk threeChainMergeEndsSetoid .q) :=
    Relation.TransGen.single (quotientRel_of_le threeChainMergeEndsSetoid hpq_le)
  have hqr : Relation.TransGen (QuotientRel threeChainMergeEndsSetoid)
      (Quotient.mk threeChainMergeEndsSetoid .q) (Quotient.mk threeChainMergeEndsSetoid .p) :=
    Relation.TransGen.single ⟨.q, .r, rfl, Quotient.eq.2 hpr, hqr_le⟩
  have heq : Quotient.mk threeChainMergeEndsSetoid .p = Quotient.mk threeChainMergeEndsSetoid .q :=
    h hpq hqr
  have hpq_cls : threeChainMergeEndsClass .p = threeChainMergeEndsClass .q := Quotient.eq.1 heq
  exact absurd hpq_cls (by decide)

/-- Disjoint pair of 2-element chains `p < q` and `r < s` from Example 11 of Section 2. -/
inductive TwoChainPairGate : Type
  | p | q | r | s
  deriving DecidableEq

/-- Order relation on `TwoChainPairGate`: `p < q` and `r < s` with `p, q ‖ r, s`. -/
def twoChainPairLE : TwoChainPairGate → TwoChainPairGate → Bool
  | .p, .p => true
  | .p, .q => true
  | .q, .q => true
  | .r, .r => true
  | .r, .s => true
  | .s, .s => true
  | _, _ => false

instance instPartialOrderTwoChainPairGate : PartialOrder TwoChainPairGate where
  le x y := twoChainPairLE x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide

/-- Class map merging `q` and `r` on `TwoChainPairGate` (Example 11). -/
def twoChainMergeMiddleClass : TwoChainPairGate → Fin 3
  | .p => 0
  | .q => 1
  | .r => 1
  | .s => 2

/-- Equivalence relation on `TwoChainPairGate` with classes `{p}`, `{q, r}`, and `{s}`
(Example 11). -/
def twoChainMergeMiddleSetoid : Setoid TwoChainPairGate :=
  Setoid.ker twoChainMergeMiddleClass

/-- Example 11, corrected second claim: on `P = {p, q, r, s}` with `p < q` and `r < s`
incomparable chains, the equivalence relation with classes `{p}`, `{q, r}`, and `{s}` yields a
non-transitive quotient relation. -/
theorem twoChain_nonTransitive_example :
    ¬ ∀ x y z : Quotient twoChainMergeMiddleSetoid,
      Order.QuotientRel twoChainMergeMiddleSetoid x y →
      Order.QuotientRel twoChainMergeMiddleSetoid y z →
      Order.QuotientRel twoChainMergeMiddleSetoid x z := by
  intro htrans
  have hqr : twoChainMergeMiddleSetoid .q .r := rfl
  have hpq : (TwoChainPairGate.p : TwoChainPairGate) ≤ .q := rfl
  have hrs : (TwoChainPairGate.r : TwoChainPairGate) ≤ .s := rfl
  have h01 : Order.QuotientRel twoChainMergeMiddleSetoid
      (Quotient.mk twoChainMergeMiddleSetoid .p) (Quotient.mk twoChainMergeMiddleSetoid .q) :=
    quotientRel_of_le twoChainMergeMiddleSetoid hpq
  have h13 : Order.QuotientRel twoChainMergeMiddleSetoid
      (Quotient.mk twoChainMergeMiddleSetoid .q) (Quotient.mk twoChainMergeMiddleSetoid .s) :=
    ⟨.r, .s, Quotient.eq.2 hqr, rfl, hrs⟩
  rcases htrans _ _ _ h01 h13 with ⟨u, v, ha, hb, hab⟩
  have ha' : twoChainMergeMiddleClass .p = twoChainMergeMiddleClass u := Quotient.eq.1 ha
  have hb' : twoChainMergeMiddleClass .s = twoChainMergeMiddleClass v := Quotient.eq.1 hb
  have hab' : twoChainPairLE u v = true := hab
  cases u <;> cases v <;> simp [twoChainMergeMiddleClass, twoChainPairLE] at ha' hb' hab'

/-- Class map literally printed in Example 11 of `arXiv:2507.05428v1` (`{p}`, `{q}`, `{r, s}`). -/
def twoChainLiteralPaperClass : TwoChainPairGate → Fin 3
  | .p => 0
  | .q => 1
  | .r => 2
  | .s => 2

/-- Equivalence relation literally printed in Example 11 of `arXiv:2507.05428v1`
(`{p}`, `{q}`, `{r, s}`). -/
def twoChainLiteralPaperSetoid : Setoid TwoChainPairGate :=
  Setoid.ker twoChainLiteralPaperClass

private lemma quotientRel_twoChainLiteralPaper_iff (a b : TwoChainPairGate) :
    Order.QuotientRel twoChainLiteralPaperSetoid
      (Quotient.mk twoChainLiteralPaperSetoid a) (Quotient.mk twoChainLiteralPaperSetoid b) ↔
      (twoChainPairLE a b = true ∨ (a = .s ∧ b = .r)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u, v, ha, hb, hab⟩
    have ha' : twoChainLiteralPaperClass a = twoChainLiteralPaperClass u := Quotient.eq.1 ha
    have hb' : twoChainLiteralPaperClass b = twoChainLiteralPaperClass v := Quotient.eq.1 hb
    have hab' : twoChainPairLE u v = true := hab
    cases a <;> cases b <;> cases u <;> cases v <;>
      simp [twoChainLiteralPaperClass, twoChainPairLE] at ha' hb' hab' ⊢
  · rintro (hab | ⟨rfl, rfl⟩)
    · exact quotientRel_of_le twoChainLiteralPaperSetoid hab
    · exact ⟨.r, .r, Quotient.eq.2 rfl, rfl, rfl⟩

/-- Example 11, evaluation of literal source text: on `P = {p, q, r, s}` with `p < q` and `r < s`
incomparable chains, the equivalence relation literally printed in `arXiv:2507.05428v1`
(`{p}`, `{r, s}`, `{q}`) yields a transitive quotient relation (`README.md#formalization-notes`). -/
theorem twoChain_paperClasses_transitive :
    ∀ x y z : Quotient twoChainLiteralPaperSetoid,
      Order.QuotientRel twoChainLiteralPaperSetoid x y →
      Order.QuotientRel twoChainLiteralPaperSetoid y z →
      Order.QuotientRel twoChainLiteralPaperSetoid x z := by
  intro x y z hxy hyz
  obtain ⟨a, rfl⟩ := Quotient.exists_rep x
  obtain ⟨b, rfl⟩ := Quotient.exists_rep y
  obtain ⟨c, rfl⟩ := Quotient.exists_rep z
  rw [quotientRel_twoChainLiteralPaper_iff] at hxy hyz ⊢
  rcases hxy with hab | ⟨rfl, rfl⟩
  · rcases hyz with hbc | ⟨rfl, rfl⟩
    · have hab' : twoChainPairLE a b = true := hab
      have hbc' : twoChainPairLE b c = true := hbc
      cases a <;> cases b <;> cases c <;>
        simp [twoChainPairLE] at hab' hbc' ⊢
    · cases a <;> simp [twoChainPairLE] at hab ⊢
  · rcases hyz with hbc | ⟨hbot, _⟩
    · cases c <;> simp [twoChainPairLE] at hbc ⊢
    · cases hbot

/-- Class map partitioning `bipartiteNoInteractionCircuit.Carrier` into `{a, d}` and `{b, c}`. -/
def bipartiteConvexClass : bipartiteNoInteractionCircuit.Carrier → Fin 2
  | .a => 0
  | .d => 0
  | .b => 1
  | .c => 1

/-- Equivalence relation on `bipartiteNoInteractionCircuit.Carrier` with convex classes `{a, d}`
and `{b, c}`. -/
def bipartiteConvexSetoid : Setoid bipartiteNoInteractionCircuit.Carrier :=
  Setoid.ker bipartiteConvexClass

/-- Convex-classes non-compatibility example (remark following Definition 12): on the 4-gate
bipartite poset `bipartiteNoInteractionCircuit.Carrier` (`a, b < c, d`), the partition into
convex classes `{a, d}` and `{b, c}` is not a compatible congruence. -/
theorem bipartite_convexClasses_not_compatible :
    (∀ x : bipartiteNoInteractionCircuit.Carrier,
      Set.OrdConnected {y : bipartiteNoInteractionCircuit.Carrier | bipartiteConvexSetoid x y}) ∧
    ¬ IsCompatibleCongruence bipartiteConvexSetoid := by
  refine ⟨fun x ↦ ⟨fun u hu v hv z hz ↦ ?_⟩, fun hcompat ↦ ?_⟩
  · have hu' : bipartiteConvexClass x = bipartiteConvexClass u := hu
    have hv' : bipartiteConvexClass x = bipartiteConvexClass v := hv
    have huz : bipartiteNoInteractionLE u z = true := hz.1
    have hzv : bipartiteNoInteractionLE z v = true := hz.2
    change bipartiteConvexClass x = bipartiteConvexClass z
    cases x <;> cases u <;> cases v <;> cases z <;>
      revert hu' hv' huz hzv <;> decide
  · have hcb : bipartiteConvexSetoid .c .b := rfl
    have hda : bipartiteConvexSetoid .d .a := rfl
    have hac : (BipartiteNoInteractionGate.a : bipartiteNoInteractionCircuit.Carrier) ≤ .c := rfl
    have hbd : (BipartiteNoInteractionGate.b : bipartiteNoInteractionCircuit.Carrier) ≤ .d := rfl
    have hab : Relation.TransGen (Order.QuotientRel bipartiteConvexSetoid)
        (Quotient.mk bipartiteConvexSetoid .a) (Quotient.mk bipartiteConvexSetoid .b) :=
      Relation.TransGen.single ⟨.a, .c, rfl, Quotient.eq.2 hcb, hac⟩
    have hba : Relation.TransGen (Order.QuotientRel bipartiteConvexSetoid)
        (Quotient.mk bipartiteConvexSetoid .b) (Quotient.mk bipartiteConvexSetoid .a) :=
      Relation.TransGen.single ⟨.b, .d, rfl, Quotient.eq.2 hda, hbd⟩
    have heq := hcompat hab hba
    have hab_cls : bipartiteConvexClass .a = bipartiteConvexClass .b := Quotient.eq.1 heq
    exact absurd hab_cls (by decide)

/-- Counterexample to `[f]` being an order embedding in the footnote to Proposition 17: adding a
wire from a discrete 2-gate circuit to a 2-chain has injective kernel factor `[f]` that fails to
reflect `≤`. -/
theorem quotientFactor_not_always_embedding :
    ∃ (P Q : Circuit.{0} (Fin 1) (Fin 2)) (f : CircuitHom P Q),
      Function.Injective f.quotientFactor ∧
      ¬ (∀ q₁ q₂ : P.quotient f.ker,
        f.quotientFactor q₁ ≤ f.quotientFactor q₂ → q₁ ≤ q₂) := by
  let hDisc : PartialOrder TwoGateChain :=
    { le x y := x = y
      lt _ _ := False
      le_refl _ := rfl
      le_trans _ _ _ h₁ h₂ := h₁.trans h₂
      le_antisymm _ _ h₁ _ := h₁
      lt_iff_le_not_ge _ _ := ⟨False.elim, fun h ↦ h.2 h.1.symm⟩ }
  let P : Circuit (Fin 1) (Fin 2) :=
    { Carrier := TwoGateChain
      partialOrder := hDisc
      inputMap _ := .bot
      outputMap _ := .top }
  let f : CircuitHom P notIsoRightCircuit :=
    { toFun := id
      monotone' := fun x y h ↦ by cases h; exact le_rfl
      map_input' _ := le_rfl
      map_output' _ := le_rfl }
  refine ⟨P, notIsoRightCircuit, f, f.quotientFactor_injective, fun hrefl ↦ ?_⟩
  have hle : f.quotientFactor (f.ker.mk .bot) ≤ f.quotientFactor (f.ker.mk .top) :=
    Fin.zero_le 1
  have hq : f.ker.mk (.bot : TwoGateChain) ≤ f.ker.mk (.top : TwoGateChain) := hrefl _ _ hle
  let liftId : P.Carrier → TwoGateChain := fun x ↦ x
  have hmono : Monotone (fun q : (P.quotient f.ker).Carrier ↦
      @Order.CompatibleCongruence.lift P.Carrier hDisc TwoGateChain hDisc f.ker
        (@OrderHom.id TwoGateChain hDisc.toPreorder) (fun _ _ h ↦ h) q) :=
    (@Order.CompatibleCongruence.lift P.Carrier hDisc TwoGateChain hDisc f.ker
      (@OrderHom.id TwoGateChain hDisc.toPreorder) (fun _ _ h ↦ h)).monotone
  have heq : liftId .bot = liftId .top := hmono hq
  exact absurd heq (by decide)

/-- Gates of the initial 4-gate circuit (`deco-1`) in Section 2's decomposition example. -/
inductive Deco1Gate : Type
  | g0 | g1 | g4 | g5
  deriving DecidableEq

/-- Canonical embedding of `Deco1Gate` into `Fin 4`. -/
def Deco1Gate.toFin : Deco1Gate → Fin 4
  | .g0 => 0
  | .g1 => 1
  | .g4 => 2
  | .g5 => 3

theorem Deco1Gate.toFin_injective : Function.Injective Deco1Gate.toFin
  | .g0, .g0, _ => rfl
  | .g1, .g1, _ => rfl
  | .g4, .g4, _ => rfl
  | .g5, .g5, _ => rfl

instance instFiniteDeco1Gate : Finite Deco1Gate :=
  Finite.intro {
    toFun := Deco1Gate.toFin
    invFun := fun i ↦
      if i.val = 0 then .g0 else if i.val = 1 then .g1 else if i.val = 2 then .g4 else .g5
    left_inv := fun x ↦ by cases x <;> rfl
    right_inv := fun i ↦ by
      rcases i with ⟨_ | _ | _ | _ | n, hn⟩
      · rfl
      · rfl
      · rfl
      · rfl
      · omega
  }

/-- Partial order on `Deco1Gate`: `g5 < g4` with `g0`, `g1` isolated. -/
def deco1LE : Deco1Gate → Deco1Gate → Bool
  | .g0, .g0 => true
  | .g1, .g1 => true
  | .g4, .g4 => true
  | .g5, .g4 => true
  | .g5, .g5 => true
  | _, _ => false

instance instPartialOrderDeco1Gate : PartialOrder Deco1Gate where
  le x y := deco1LE x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide

/-- Initial circuit `deco1Circuit` (`circuits/deco-1.tikz`) on `Fin 3 → Fin 3`. -/
def deco1Circuit : Circuit (Fin 3) (Fin 3) where
  Carrier := Deco1Gate
  inputMap i := if i.val = 0 then .g0 else if i.val = 1 then .g4 else .g5
  outputMap j := if j.val = 0 then .g1 else if j.val = 1 then .g4 else .g5

instance instFiniteDeco1Circuit : Finite deco1Circuit := instFiniteDeco1Gate

/-- Atomic compatible congruence merging the incomparable pair `{g0, g1}` in `deco1Circuit`. -/
def deco1AtomicCong : CompatibleCongruence deco1Circuit :=
  CompatibleCongruence.ofOrdConnected {Deco1Gate.g0, Deco1Gate.g1}
    (ordConnected_pair_of_incomp ⟨Bool.false_ne_true, Bool.false_ne_true⟩)

theorem deco1AtomicCong_isAtomic : deco1AtomicCong.IsAtomic :=
  ⟨.g0, .g1, Or.inr ⟨Bool.false_ne_true, Bool.false_ne_true⟩, rfl⟩

/-- Gates of the middle three circuits (`circuits/deco-2.tikz`, `deco-3.tikz`) on 3 gates. -/
inductive Deco2Gate : Type
  | g01 | g4 | g5
  deriving DecidableEq

/-- Canonical embedding of `Deco2Gate` into `Fin 3`. -/
def Deco2Gate.toFin : Deco2Gate → Fin 3
  | .g01 => 0
  | .g4 => 1
  | .g5 => 2

theorem Deco2Gate.toFin_injective : Function.Injective Deco2Gate.toFin
  | .g01, .g01, _ => rfl
  | .g4, .g4, _ => rfl
  | .g5, .g5, _ => rfl

instance instFiniteDeco2Gate : Finite Deco2Gate :=
  Finite.intro {
    toFun := Deco2Gate.toFin
    invFun := fun i ↦ if i.val = 0 then .g01 else if i.val = 1 then .g4 else .g5
    left_inv := fun x ↦ by cases x <;> rfl
    right_inv := fun i ↦ by
      rcases i with ⟨_ | _ | _ | n, hn⟩
      · rfl
      · rfl
      · rfl
      · omega
  }

/-- Partial order on `Deco2Gate`: `g5 < g4` with `g01` isolated. -/
def deco2LE : Deco2Gate → Deco2Gate → Bool
  | .g01, .g01 => true
  | .g4, .g4 => true
  | .g5, .g4 => true
  | .g5, .g5 => true
  | _, _ => false

instance instPartialOrderDeco2Gate : PartialOrder Deco2Gate where
  le x y := deco2LE x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide

/-- Second circuit `deco2Circuit` (`circuits/deco-2.tikz`), isomorphic to `deco1Circuit /
deco1AtomicCong`. -/
def deco2Circuit : Circuit (Fin 3) (Fin 3) where
  Carrier := Deco2Gate
  inputMap i := if i.val = 0 then .g01 else if i.val = 1 then .g4 else .g5
  outputMap j := if j.val = 0 then .g01 else if j.val = 1 then .g4 else .g5

instance instFiniteDeco2Circuit : Finite deco2Circuit := instFiniteDeco2Gate

/-- Order homomorphism from `deco1Circuit` to `deco2Circuit` collapsing `{g0, g1}` to `g01`. -/
def deco1ToDeco2OrderHom : deco1Circuit.Carrier →o deco2Circuit.Carrier where
  toFun
    | .g0 => .g01
    | .g1 => .g01
    | .g4 => .g4
    | .g5 => .g5
  monotone' x y h := by cases x <;> cases y <;> first | rfl | exact False.elim (by cases h)

/-- Canonical circuit isomorphism `deco1Circuit / deco1AtomicCong ≃ deco2Circuit` identifying the
abstract quotient circuit with `circuits/deco-2.tikz`. -/
def deco1QuotientIsoDeco2 :
    CircuitIso (deco1Circuit.quotient deco1AtomicCong) deco2Circuit where
  toHom :=
    { toFun := deco1AtomicCong.lift deco1ToDeco2OrderHom fun x y h ↦ by
        rcases h with rfl | ⟨hx, hy⟩
        · rfl
        · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rfl
      monotone' := (deco1AtomicCong.lift deco1ToDeco2OrderHom _).monotone
      map_input' := fun a ↦ by
        have ha : a = 0 ∨ a = 1 ∨ a = 2 := by omega
        rcases ha with rfl | rfl | rfl <;> rfl
      map_output' := fun b ↦ by
        have hb : b = 0 ∨ b = 1 ∨ b = 2 := by omega
        rcases hb with rfl | rfl | rfl <;> rfl }
  invHom :=
    { toFun := fun
        | .g01 => deco1AtomicCong.mk .g0
        | .g4 => deco1AtomicCong.mk .g4
        | .g5 => deco1AtomicCong.mk .g5
      monotone' := fun x y h ↦ by
        cases x <;> cases y
        · exact le_rfl
        · cases h
        · cases h
        · cases h
        · exact le_rfl
        · cases h
        · cases h
        · exact deco1AtomicCong.mk_le_mk_of_le rfl
        · exact le_rfl
      map_input' := fun a ↦ by
        have ha : a = 0 ∨ a = 1 ∨ a = 2 := by omega
        rcases ha with rfl | rfl | rfl <;> rfl
      map_output' := fun b ↦ by
        have hb : b = 0 ∨ b = 1 ∨ b = 2 := by omega
        rcases hb with rfl | rfl | rfl
        · exact le_of_eq (deco1AtomicCong.mk_eq_mk_iff.2 (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩))
        · exact le_rfl
        · exact le_rfl }
  left_inv' q := by
    obtain ⟨x, rfl⟩ := deco1AtomicCong.surjective_mk q
    cases x
    · rfl
    · exact deco1AtomicCong.mk_eq_mk_iff.2 (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)
    · rfl
    · rfl
  right_inv' x := by cases x <;> rfl

/-- Fourth circuit `deco4Circuit` (`circuits/deco-4.tikz`) obtained from `deco2Circuit.addIsolated
Unit` by adding wires `g01 < g4` and `g5 < extra`. -/
def deco4LE : Deco2Gate ⊕ Unit → Deco2Gate ⊕ Unit → Bool
  | .inl .g01, .inl .g01 => true
  | .inl .g01, .inl .g4 => true
  | .inl .g4, .inl .g4 => true
  | .inl .g5, .inl .g4 => true
  | .inl .g5, .inl .g5 => true
  | .inl .g5, .inr () => true
  | .inr (), .inr () => true
  | _, _ => false

theorem deco4LE_trans :
    ∀ x y z : Deco2Gate ⊕ Unit,
      deco4LE x y = true → deco4LE y z = true → deco4LE x z = true := by
  intro x y z hxy hyz
  rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z
  · cases x <;> cases y <;> cases z <;> simp_all [deco4LE]
  · cases x <;> cases y <;> simp_all [deco4LE]
  · cases x <;> cases y <;> simp_all [deco4LE]
  · cases x <;> simp_all [deco4LE]
  · cases y <;> simp_all [deco4LE]
  · cases hxy
  · cases hyz
  · rfl

theorem deco4LE_antisymm :
    ∀ x y : Deco2Gate ⊕ Unit,
      deco4LE x y = true → deco4LE y x = true → x = y := by
  intro x y hxy hyx
  rcases x with x | x <;> rcases y with y | y
  · cases x <;> cases y <;> simp_all [deco4LE]
  · simp_all [deco4LE]
  · simp_all [deco4LE]
  · rfl

/-- Partial order instance on `Deco2Gate ⊕ Unit` for `deco4Circuit`. -/
@[instance_reducible]
def partialOrderDeco4 : PartialOrder (Circuit.AddIsolatedCarrier Deco2Gate Unit) where
  le x y := deco4LE x y = true
  lt x y := deco4LE x y = true ∧ deco4LE y x = false
  le_refl x := by rcases x with x | x <;> [cases x; skip] <;> rfl
  le_trans := deco4LE_trans
  le_antisymm := deco4LE_antisymm
  lt_iff_le_not_ge x y := by
    cases h : deco4LE y x <;> simp

/-- Wire-enriched circuit `deco4Circuit` (`circuits/deco-4.tikz`). -/
def deco4Circuit : Circuit (Fin 3) (Fin 3) where
  Carrier := Circuit.AddIsolatedCarrier Deco2Gate Unit
  partialOrder := partialOrderDeco4
  inputMap a := Sum.inl (deco2Circuit.inputMap a)
  outputMap b := Sum.inl (deco2Circuit.outputMap b)

/-- Monotonicity of the identity on gates from `deco2Circuit.addIsolated Unit` to `deco4Circuit`
(Example 19). -/
theorem deco3_le_deco4 :
    ∀ x₁ x₂ : deco2Circuit.addIsolated Unit,
      (deco2Circuit.addIsolated Unit).partialOrder.le x₁ x₂ →
      deco4Circuit.partialOrder.le x₁ x₂ := by
  intro x₁ x₂ hx
  change deco4LE x₁ x₂ = true
  rcases x₁ with x₁ | ⟨⟩ <;> rcases x₂ with x₂ | ⟨⟩
  · cases x₁ <;> cases x₂ <;> first | rfl | cases hx
  · exact False.elim hx
  · exact False.elim hx
  · rfl

/-- Delayed output map of `deco-5` (`circuits/deco-5.tikz`) in Example 19. -/
def deco5Output (j : Fin 3) : deco4Circuit :=
  if j.val = 2 then Sum.inr () else deco4Circuit.outputMap j

/-- Proof that `deco5Output` delays outputs relative to `deco4Circuit.outputMap` (Example 19). -/
theorem deco4_output_le_deco5 :
    ∀ b : Fin 3,
      deco4Circuit.partialOrder.le (deco4Circuit.outputMap b) (deco5Output b) := by
  intro b
  have hb : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases hb with rfl | rfl | rfl <;> rfl

/-- Concrete four-step rewrite chain `deco-1 ↠ deco-2 ↪ deco-3 → deco-4 ↪ deco-5` from Example 19
(`circuits/deco-1.tikz` .. `circuits/deco-5.tikz`): step 1 is an atomic quotient (identified with
`deco2Circuit` via `deco1QuotientIsoDeco2`), step 2 adds an isolated gate, step 3 adds wires,
and step 4 delays output `2` to the new gate. -/
theorem deco_rewrite_chain_steps :
    let step1 := deco1Circuit.quotientProj deco1AtomicCong
    let step2 := (deco2Circuit.addIsolatedEmb Unit).toCircuitHom
    let step3 : CircuitHom (deco2Circuit.addIsolated Unit) deco4Circuit :=
      Circuit.addWiresHom rfl deco3_le_deco4 (fun _ ↦ rfl) (fun _ ↦ rfl)
    let step4 := (deco4Circuit.shiftInputOutputEmb deco4Circuit.inputMap deco5Output
      (fun _ ↦ le_rfl) deco4_output_le_deco5).toCircuitHom
    Function.Surjective step1 ∧
    CircuitHom.AddsIsolatedGates step2 ∧
    CircuitHom.AddsWires step3 ∧
    CircuitHom.AdvancesInputsDelaysOutputs step4 := by
  intro step1 step2 step3 step4
  refine ⟨Circuit.quotientProj_surjective _ _,
    ⟨Unit, CircuitIso.refl _, fun _ ↦ rfl⟩,
    ⟨deco2Circuit.addIsolated Unit, deco4Circuit, CircuitIso.refl _, CircuitIso.refl _,
      rfl, deco3_le_deco4, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    ⟨deco4Circuit, deco4Circuit.inputMap, deco5Output, fun _ ↦ le_rfl, deco4_output_le_deco5,
      CircuitIso.refl _, CircuitIso.refl _, fun _ ↦ rfl⟩⟩

/-- Sanity check exercising `[Finite P]` typeclass synthesis in
`CircuitHom.exists_finite_atomic_factorization` directly on `deco1Circuit`. -/
theorem deco1_finite_atomic_factorization :
    ∃ (P_q : Circuit.{0} (Fin 3) (Fin 3))
      (qChain : Circuit.AtomicQuotientChain deco1Circuit P_q)
      (g : CircuitHom P_q deco2Circuit),
      Function.Injective g ∧
      ∀ p : deco1Circuit,
        g (qChain.toCircuitHom p) =
          deco1QuotientIsoDeco2.toHom ((deco1Circuit.quotientProj deco1AtomicCong) p) := by
  let f : CircuitHom deco1Circuit deco2Circuit :=
    deco1QuotientIsoDeco2.toHom.comp (deco1Circuit.quotientProj deco1AtomicCong)
  obtain ⟨P_q, qChain, S, P₂, input', output', hinp, hout, ι, w, r, e, hcomp, rfl,
    ⟨hcarrier, hle, hinpW, houtW, rfl⟩, rfl⟩ :=
    f.exists_finite_atomic_factorization
  let g : CircuitHom P_q deco2Circuit :=
    e.toHom.comp ((P₂.shiftInputOutputEmb input' output' hinp hout).toCircuitHom.comp
      ((Circuit.addWiresHom hcarrier hle hinpW houtW).comp
        (P_q.addIsolatedEmb S).toCircuitHom))
  have hinj : Function.Injective g :=
    e.injective.comp ((P₂.shiftInputOutputEmb input' output' hinp hout).injective.comp
      ((Circuit.addWiresHom_injective hcarrier hle hinpW houtW).comp
        (P_q.addIsolatedEmb S).injective))
  exact ⟨P_q, qChain, g, hinj, hcomp⟩

end Examples

end Papers.arxiv_2507_05428
