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

public import PaperLib.Order.CompleteLattice.ContextClosure
public import Papers.arxiv_2507_05428.Circuit

import Mathlib.Order.Hom.CompleteLattice

/-!
# Connectivity and Universal Characterisation of the Concept Lattice

This module formalizes Section 3 and Subsection 3.1 (`\label{sec:connectivity}`,
`\label{subsec:concept-circuit}`) of Tein van der Lugt, *"An order-theoretic circuit syntax and
characterisation of the concept lattice"* (`arXiv:2507.05428v1`):

1. **Circuit connectivity (`Circuit.connectivity`)**: the binary relation `G_P a b ↔ λ_P a ≤ μ_P b`,
   monotonicity under `CircuitHom`, `Circuit.Le`, and invariance under `SyntacticallyEquiv`
   (`\label{def:connectivity}`).
2. **Three isomorphic concept-lattice circuits**: `conceptCircuit G` on `Concept A B G`,
   `extentClosedsCircuit G` on `(extentClosure G).Closeds`, and `intentClosedsDualCircuit G` on
   `((intentClosure G).Closeds)ᵒᵈ`, together with the commuting triangle of circuit isomorphisms
   (`conceptCircuitIsoExtentCloseds`, `conceptCircuitIsoIntentClosedsDual`,
   `extentClosedsIsoIntentClosedsDual`, `conceptCircuitIsoExtentCloseds_trans`).
3. **Past inputs, future outputs, density, and trivial endomorphism monoid**:
   `conceptCircuit_input_le_iff`, `conceptCircuit_le_output_iff`, `conceptCircuit_pastInputs`,
   `conceptCircuit_futureOutputs`, `conceptCircuit_eq_biSup_inputMap`,
   `conceptCircuit_eq_biInf_outputMap` (`\label{prop:la-mu-properties}`), and
   `conceptCircuit_end_eq_id` (`\label{prop:trivial-endomorphism-group}`).
4. **Incoming morphisms into complete-lattice circuits
   (`\label{prop:any-lattice-admits-incoming-morphisms}`)**:
   both the join-based morphism `incomingJoinHom` (`p ↦ ⨆ a ∈ p⁻, λ_L a`) and the dual
   meet-based morphism `incomingMeetHom` (`p ↦ ⨅ b ∈ p⁺, μ_L b`), plus a witness that they are
   generally distinct.
5. **Universal characterisation of `conceptCircuit G` (`\label{thm:main-thm}`,
   `\label{cor:concept-lattice}`)**: connectivity, universal incoming morphisms, the explicit
   formula `⟨P(C(p⁻)), C(p⁻)⟩`, embedding property for every `g : conceptCircuit G → Q`,
   uniqueness up to `CircuitIso`, the Galois connection `(connectivity, conceptCircuit)`, and the
   Basic Theorem of Formal Concept Analysis remark.
6. **Examples (`\label{ex:ccc}` and the 5-gate concept lattice example)**:
   `cccRelation`, `cccClassicalCircuit`, `cccDiamondCircuit`, the quotient morphism
   `cccClassicalToDiamondHom`, `cccClassical_lt_cccDiamond`, `cccDiamondIsoConceptCircuit`, and
   the 5-gate concept lattice `latticeExampleCircuit`.

## Main declarations

- `Circuit.connectivity`, `CircuitHom.connectivity_le`, `Circuit.connectivity_monotone`
- `conceptCircuit`, `extentClosedsCircuit`, `intentClosedsDualCircuit`,
  `conceptCircuitIsoExtentCloseds_trans`
- `conceptCircuit_input_le_iff`, `conceptCircuit_le_output_iff`,
  `conceptCircuit_eq_biSup_inputMap`, `conceptCircuit_eq_biInf_outputMap`
- `conceptCircuit_end_eq_id`
- `Circuit.IsCompleteLattice`, `incomingJoinHom`, `incomingMeetHom`,
  `completeLattice_admits_incoming_hom`, `incomingJoinHom_ne_incomingMeetHom_witness`
- `conceptCircuit_connectivity`, `conceptCircuit_has_incoming_hom`,
  `conceptCircuit_hom_isEmbedding`, `conceptCircuit_unique_iso`,
  `le_conceptCircuit_iff`, `galoisConnection_connectivity_conceptCircuit`,
  `isCircuitIso_conceptCircuit_iff_dense`
- `cccRelation`, `cccClassicalCircuit`, `cccDiamondCircuit`, `cccClassical_lt_cccDiamond`,
  `cccDiamondIsoConceptCircuit`, `latticeExampleRelation`, `latticeExampleCircuit`,
  `latticeExampleIsoConceptCircuit`

## Source correspondence

- `sections/faithful-circuits.tex`:
  - `\label{def:connectivity}`: `Circuit.connectivity`, `CircuitHom.connectivity_le`,
    `Circuit.connectivity_monotone`
  - `\label{ex:ccc}`: `cccRelation`, `cccClassicalCircuit`, `cccDiamondCircuit`,
    `cccClassical_connectivity`, `cccDiamond_connectivity`, `cccClassicalToDiamondHom`,
    `cccClassicalToDiamond_surjective`, `isEmpty_circuitHom_cccDiamond_cccClassical`,
    `cccClassical_lt_cccDiamond`
  - Section 3.1 extent-closure example: `cccRelation_extentClosure_zero`,
    `cccRelation_isClosed_singleton_one`
  - Three concept lattice perspectives & `\tikzfig{commutative-diagrams/three-concept-lattices}`:
    `conceptCircuit`, `extentClosedsCircuit`, `intentClosedsDualCircuit`,
    `conceptCircuitIsoExtentCloseds`, `conceptCircuitIsoIntentClosedsDual`,
    `extentClosedsIsoIntentClosedsDual`, `conceptCircuitIsoExtentCloseds_trans`
  - Example 25 (`lattice-example-relation.tikz`, `lattice-example-L.tikz`):
    `latticeExampleRelation`, `latticeExampleCircuit`, `latticeExampleIsoConceptCircuit`
  - `\label{prop:la-mu-properties}`: `conceptCircuit_input_le_iff`,
    `conceptCircuit_le_output_iff`, `conceptCircuit_pastInputs`, `conceptCircuit_futureOutputs`,
    `conceptCircuit_eq_biSup_inputMap`, `conceptCircuit_eq_biInf_outputMap`
  - `\label{prop:trivial-endomorphism-group}`: `conceptCircuit_end_eq_id`
  - `\label{prop:any-lattice-admits-incoming-morphisms}`: `Circuit.IsCompleteLattice`,
    `incomingJoinHom`, `incomingMeetHom`, `completeLattice_admits_incoming_hom`,
    `incomingJoinHom_ne_incomingMeetHom_witness`
  - `\label{thm:main-thm}`: `conceptCircuit_connectivity`, `toConceptCircuitHom`,
    `toConceptCircuitHom_apply`, `conceptCircuit_has_incoming_hom`,
    `conceptCircuit_hom_isEmbedding`, `conceptCircuitHomToEmbedding`,
    `conceptCircuit_exists_injective_hom`, `conceptCircuit_unique_iso`,
    `main_conceptCircuit_characterisation`
  - `\label{cor:concept-lattice}`: `le_conceptCircuit_iff`, `conceptCircuit_mono`,
    `galoisConnection_connectivity_conceptCircuit`
  - Basic Theorem of FCA remark: `isCircuitIso_conceptCircuit_iff_dense`,
    `isCircuitIso_conceptCircuit_ofCompleteLattice_iff`
  - Note on Remark following Definition 24 (`sections/faithful-circuits.tex`, line 150):
    `π_A ∘ μ_{L_G}` is `b ↦ P({b}) = lowerPolar G {b}` (`extentClosedsCircuit.outputMap`),
    verified by `extentCloseds_outputMap_ne_upperPolar`; see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2507_05428

open OrderDual Set

universe uP uQ uK uL uA uB

/-! ### 1. Circuit connectivity -/

section Connectivity

variable {A : Type uA} {B : Type uB}

/-- The connectivity relation `G_P : A → B → Prop` of a circuit `P` from `A` to `B`, defined by
`G_P a b ↔ λ_P a ≤ μ_P b` (Definition 21). -/
def Circuit.connectivity (P : Circuit.{uP} A B) (a : A) (b : B) : Prop :=
  P.inputMap a ≤ P.outputMap b

/-- Definitional expansion of `Circuit.connectivity`. -/
theorem Circuit.connectivity_def (P : Circuit.{uP} A B) :
    P.connectivity = fun a b ↦ P.inputMap a ≤ P.outputMap b := rfl

@[simp, grind =]
theorem Circuit.connectivity_iff (P : Circuit.{uP} A B) (a : A) (b : B) :
    P.connectivity a b ↔ P.inputMap a ≤ P.outputMap b := Iff.rfl

/-- Circuit morphisms are monotone with respect to connectivity (`G_P ⊆ G_Q`). -/
theorem CircuitHom.connectivity_le {P : Circuit.{uP} A B} {Q : Circuit.{uQ} A B}
    (f : CircuitHom P Q) : P.connectivity ≤ Q.connectivity := by
  intro a b hab
  exact (f.map_input a).trans ((f.monotone hab).trans (f.map_output b))

/-- The expressivity relation `P ≤ Q` implies `G_P ⊆ G_Q`. -/
theorem Circuit.connectivity_monotone_le {P : Circuit.{uP} A B} {Q : Circuit.{uQ} A B}
    (h : Circuit.Le P Q) : P.connectivity ≤ Q.connectivity :=
  h.some.connectivity_le

/-- Connectivity is an order-preserving map `Circuit.{uP} A B → (A → B → Prop)`
(Definition 21). -/
theorem Circuit.connectivity_monotone (A : Type uA) (B : Type uB) :
    Monotone (Circuit.connectivity : Circuit.{uP} A B → A → B → Prop) :=
  fun _ _ h ↦ Circuit.connectivity_monotone_le h

/-- Syntactically equivalent circuits have identical connectivity. -/
theorem SyntacticallyEquiv.connectivity_eq {P : Circuit.{uP} A B} {Q : Circuit.{uQ} A B}
    (h : SyntacticallyEquiv P Q) : P.connectivity = Q.connectivity :=
  le_antisymm (Circuit.connectivity_monotone_le h.1) (Circuit.connectivity_monotone_le h.2)

/-- Distinct connectivities witness syntactical inequivalence. -/
theorem not_syntacticallyEquiv_of_connectivity_ne {P : Circuit.{uP} A B} {Q : Circuit.{uQ} A B}
    (h : P.connectivity ≠ Q.connectivity) : ¬ SyntacticallyEquiv P Q :=
  fun heq ↦ h heq.connectivity_eq

end Connectivity

/-! ### 2. The concept lattice and its three isomorphic representations -/

section ConceptLatticeCircuit

variable {A : Type uA} {B : Type uB} (G : A → B → Prop)

/-- The concept lattice circuit `L_G` associated with a binary relation `G : A → B → Prop`,
whose carrier is `Concept A B G`, with `λ_{L_G}(a) = Concept.ofObject G a` and
`μ_{L_G}(b) = Concept.ofAttribute G b`. -/
def conceptCircuit : Circuit.{max uA uB} A B where
  Carrier := Concept A B G
  inputMap := Concept.ofObject G
  outputMap := Concept.ofAttribute G

@[simp, grind =]
theorem conceptCircuit_inputMap (a : A) :
    (conceptCircuit G).inputMap a = Concept.ofObject G a := rfl

@[simp, grind =]
theorem conceptCircuit_outputMap (b : B) :
    (conceptCircuit G).outputMap b = Concept.ofAttribute G b := rfl

/-- Extent-closure perspective `L_A` on the concept lattice circuit, carried by
`(extentClosure G).Closeds` with `λ(a) = ⟨lowerPolar G (upperPolar G {a}), ...⟩` and
`μ(b) = ⟨lowerPolar G {b}, ...⟩`. -/
def extentClosedsCircuit : Circuit.{uA} A B where
  Carrier := (extentClosure G).Closeds
  inputMap a := ⟨lowerPolar G (upperPolar G {a}), lowerPolar_upperPolar_lowerPolar G _⟩
  outputMap b := ⟨lowerPolar G {b}, lowerPolar_upperPolar_lowerPolar G _⟩

/-- Intent-closure dual perspective `L_B^op` on the concept lattice circuit, carried by
`((intentClosure G).Closeds)ᵒᵈ`. -/
def intentClosedsDualCircuit : Circuit.{uB} A B where
  Carrier := ((intentClosure G).Closeds)ᵒᵈ
  inputMap a := OrderDual.toDual ⟨upperPolar G {a}, upperPolar_lowerPolar_upperPolar G _⟩
  outputMap b := OrderDual.toDual
    ⟨upperPolar G (lowerPolar G {b}), upperPolar_lowerPolar_upperPolar G _⟩

/-- Circuit isomorphism `π_A : conceptCircuit G ≃ extentClosedsCircuit G` sending each concept
to its extent. -/
def conceptCircuitIsoExtentCloseds :
    CircuitIso (conceptCircuit G) (extentClosedsCircuit G) where
  toHom :=
    { toFun := Concept.conceptOrderIsoExtentCloseds G
      monotone' := (Concept.conceptOrderIsoExtentCloseds G).monotone
      map_input' _ := le_rfl
      map_output' _ := le_rfl }
  invHom :=
    { toFun := (Concept.conceptOrderIsoExtentCloseds G).symm
      monotone' := (Concept.conceptOrderIsoExtentCloseds G).symm.monotone
      map_input' a := by
        change Concept.ofObject G a ≤
          (Concept.conceptOrderIsoExtentCloseds G).symm ((extentClosedsCircuit G).inputMap a)
        rw [← (Concept.conceptOrderIsoExtentCloseds G).le_iff_le]
        change lowerPolar G (upperPolar G {a}) ⊆ lowerPolar G (upperPolar G {a})
        exact Subset.rfl
      map_output' b := by
        change (Concept.conceptOrderIsoExtentCloseds G).symm
          ((extentClosedsCircuit G).outputMap b) ≤ Concept.ofAttribute G b
        rw [← (Concept.conceptOrderIsoExtentCloseds G).le_iff_le]
        change lowerPolar G {b} ⊆ lowerPolar G {b}
        exact Subset.rfl }
  left_inv' := (Concept.conceptOrderIsoExtentCloseds G).left_inv
  right_inv' := (Concept.conceptOrderIsoExtentCloseds G).right_inv

/-- Circuit isomorphism `π_B : conceptCircuit G ≃ intentClosedsDualCircuit G` sending each concept
to its intent in the dual order. -/
def conceptCircuitIsoIntentClosedsDual :
    CircuitIso (conceptCircuit G) (intentClosedsDualCircuit G) where
  toHom :=
    { toFun := Concept.conceptOrderIsoIntentClosedsDual G
      monotone' := (Concept.conceptOrderIsoIntentClosedsDual G).monotone
      map_input' _ := le_rfl
      map_output' _ := le_rfl }
  invHom :=
    { toFun := (Concept.conceptOrderIsoIntentClosedsDual G).symm
      monotone' := (Concept.conceptOrderIsoIntentClosedsDual G).symm.monotone
      map_input' a := by
        change Concept.ofObject G a ≤
          (Concept.conceptOrderIsoIntentClosedsDual G).symm
            ((intentClosedsDualCircuit G).inputMap a)
        rw [← (Concept.conceptOrderIsoIntentClosedsDual G).le_iff_le]
        change upperPolar G {a} ⊆ upperPolar G {a}
        exact Subset.rfl
      map_output' b := by
        change (Concept.conceptOrderIsoIntentClosedsDual G).symm
          ((intentClosedsDualCircuit G).outputMap b) ≤ Concept.ofAttribute G b
        rw [← (Concept.conceptOrderIsoIntentClosedsDual G).le_iff_le]
        change upperPolar G (lowerPolar G {b}) ⊆ upperPolar G (lowerPolar G {b})
        exact Subset.rfl }
  left_inv' := (Concept.conceptOrderIsoIntentClosedsDual G).left_inv
  right_inv' := (Concept.conceptOrderIsoIntentClosedsDual G).right_inv

/-- Circuit isomorphism `extentClosedsCircuit G ≃ intentClosedsDualCircuit G` given by the polar
maps `(upperPolar G, lowerPolar G)`. -/
def extentClosedsIsoIntentClosedsDual :
    CircuitIso (extentClosedsCircuit G) (intentClosedsDualCircuit G) where
  toHom :=
    { toFun := Order.extentClosedsOrderIsoIntentClosedsDual G
      monotone' := (Order.extentClosedsOrderIsoIntentClosedsDual G).monotone
      map_input' a := by
        change OrderDual.toDual _ ≤ Order.extentClosedsOrderIsoIntentClosedsDual G _
        change upperPolar G (lowerPolar G (upperPolar G {a})) ⊆ upperPolar G {a}
        rw [upperPolar_lowerPolar_upperPolar]
      map_output' b := by
        change Order.extentClosedsOrderIsoIntentClosedsDual G _ ≤ OrderDual.toDual _
        change upperPolar G (lowerPolar G {b}) ⊆ upperPolar G (lowerPolar G {b})
        exact Subset.rfl }
  invHom :=
    { toFun := (Order.extentClosedsOrderIsoIntentClosedsDual G).symm
      monotone' := (Order.extentClosedsOrderIsoIntentClosedsDual G).symm.monotone
      map_input' a := by
        change lowerPolar G (upperPolar G {a}) ⊆ lowerPolar G (upperPolar G {a})
        exact Subset.rfl
      map_output' b := by
        change lowerPolar G (upperPolar G (lowerPolar G {b})) ⊆ lowerPolar G {b}
        rw [lowerPolar_upperPolar_lowerPolar] }
  left_inv' := (Order.extentClosedsOrderIsoIntentClosedsDual G).left_inv
  right_inv' := (Order.extentClosedsOrderIsoIntentClosedsDual G).right_inv

/-- Commuting triangle of circuit isomorphisms among `conceptCircuit G`, `extentClosedsCircuit G`,
and `intentClosedsDualCircuit G`. -/
theorem conceptCircuitIsoExtentCloseds_trans :
    (conceptCircuitIsoExtentCloseds G).trans (extentClosedsIsoIntentClosedsDual G) =
      conceptCircuitIsoIntentClosedsDual G := by
  ext v
  exact congrArg (fun e ↦ e v) (Concept.conceptOrderIsoExtentCloseds_trans G)

/-- Counterexample to the literal formula `π_A ∘ μ_{L_G} = C({-})` in the Remark after
Definition 24 (`sections/faithful-circuits.tex`, line 150): on `A = B = Bool` with
`G x y := x = false ∧ y = true`, `π_A (μ_{L_G} true) = lowerPolar G {true} = {false}` whereas
`upperPolar G {true} = ∅` (`README.md#formalization-notes`). -/
theorem extentCloseds_outputMap_ne_upperPolar :
    let G : Bool → Bool → Prop := fun x y ↦ x = false ∧ y = true
    ((conceptCircuitIsoExtentCloseds G) ((conceptCircuit G).outputMap true)).1 ≠
      upperPolar G {true} := by
  intro G heq
  have hmem :
      false ∈ ((conceptCircuitIsoExtentCloseds G) ((conceptCircuit G).outputMap true)).1 := by
    intro b hb
    rcases mem_singleton_iff.1 hb with rfl
    exact ⟨rfl, rfl⟩
  rw [heq] at hmem
  have hfalse : true = false ∧ false = true := hmem (mem_singleton true)
  exact Bool.false_ne_true hfalse.1.symm

end ConceptLatticeCircuit

/-! ### 3. Properties of λ_{L_G}, μ_{L_G}, and endomorphisms -/

section ConceptProperties

variable {A : Type uA} {B : Type uB} (G : A → B → Prop)

/-- `λ_{L_G}(a) ≤ v ↔ a ∈ v.extent` (Proposition 26). -/
theorem conceptCircuit_input_le_iff (v : Concept A B G) (a : A) :
    (conceptCircuit G).inputMap a ≤ v ↔ a ∈ v.extent :=
  (Concept.ofObjects_le_iff (r := G) (s := {a}) (c := v)).trans Set.singleton_subset_iff

/-- `v ≤ μ_{L_G}(b) ↔ b ∈ v.intent` (Proposition 26). -/
theorem conceptCircuit_le_output_iff (v : Concept A B G) (b : B) :
    v ≤ (conceptCircuit G).outputMap b ↔ b ∈ v.intent :=
  (Concept.le_ofAttributes_iff (r := G) (c := v) (t := {b})).trans Set.singleton_subset_iff

/-- In `conceptCircuit G`, the past input set `v⁻` equals `v.extent`. -/
@[simp, grind =]
theorem conceptCircuit_pastInputs (v : Concept A B G) :
    (conceptCircuit G).pastInputs v = v.extent := by
  ext a
  exact conceptCircuit_input_le_iff G v a

/-- In `conceptCircuit G`, the future output set `v⁺` equals `v.intent`. -/
@[simp, grind =]
theorem conceptCircuit_futureOutputs (v : Concept A B G) :
    (conceptCircuit G).futureOutputs v = v.intent := by
  ext b
  exact conceptCircuit_le_output_iff G v b

/-- Join-density formula `v = ⨆ a ∈ v.extent, λ_{L_G}(a)` (Proposition 26). -/
theorem conceptCircuit_eq_biSup_inputMap (v : Concept A B G) :
    v = @iSup (Concept A B G) _ _ fun a ↦
      @iSup (Concept A B G) _ _ fun (_ : a ∈ v.extent) ↦ (conceptCircuit G).inputMap a :=
  Concept.eq_biSup_ofObject v

/-- Meet-density formula `v = ⨅ b ∈ v.intent, μ_{L_G}(b)` (Proposition 26). -/
theorem conceptCircuit_eq_biInf_outputMap (v : Concept A B G) :
    v = @iInf (Concept A B G) _ _ fun b ↦
      @iInf (Concept A B G) _ _ fun (_ : b ∈ v.intent) ↦ (conceptCircuit G).outputMap b :=
  Concept.eq_biInf_ofAttribute v

/-- The only circuit endomorphism of `conceptCircuit G` is the identity morphism
(Proposition 27). -/
theorem conceptCircuit_end_eq_id
    (f : CircuitHom (conceptCircuit G) (conceptCircuit G)) :
    f = CircuitHom.id (conceptCircuit G) := by
  ext v
  let : CompleteLattice (conceptCircuit G).Carrier := Concept.instCompleteLattice
  refine le_antisymm ?_ ?_
  · calc
      f v = f (⨅ b ∈ v.intent, (conceptCircuit G).outputMap b) :=
            congrArg f (conceptCircuit_eq_biInf_outputMap G v)
      _ ≤ ⨅ b ∈ v.intent, f ((conceptCircuit G).outputMap b) := by
            refine le_iInf₂ fun b hb ↦ f.monotone ?_
            exact (iInf_le (fun y ↦ ⨅ (_ : y ∈ v.intent), (conceptCircuit G).outputMap y) b).trans
              (iInf_le (fun (_ : b ∈ v.intent) ↦ (conceptCircuit G).outputMap b) hb)
      _ ≤ ⨅ b ∈ v.intent, (conceptCircuit G).outputMap b := by
            refine le_iInf₂ fun b hb ↦ (f.map_output b).trans' ?_
            exact (iInf_le (fun y ↦ ⨅ (_ : y ∈ v.intent),
              f ((conceptCircuit G).outputMap y)) b).trans
              (iInf_le (fun (_ : b ∈ v.intent) ↦ f ((conceptCircuit G).outputMap b)) hb)
      _ = v := (conceptCircuit_eq_biInf_outputMap G v).symm
  · calc
      v = ⨆ a ∈ v.extent, (conceptCircuit G).inputMap a := conceptCircuit_eq_biSup_inputMap G v
      _ ≤ ⨆ a ∈ v.extent, f ((conceptCircuit G).inputMap a) := by
            refine iSup₂_le fun a ha ↦ (f.map_input a).trans ?_
            exact (le_iSup (fun x ↦ ⨆ (_ : x ∈ v.extent),
              f ((conceptCircuit G).inputMap x)) a).trans'
              (le_iSup (fun (_ : a ∈ v.extent) ↦ f ((conceptCircuit G).inputMap a)) ha)
      _ ≤ f (⨆ a ∈ v.extent, (conceptCircuit G).inputMap a) := by
            refine iSup₂_le fun a ha ↦ f.monotone ?_
            exact (le_iSup (fun x ↦ ⨆ (_ : x ∈ v.extent), (conceptCircuit G).inputMap x) a).trans'
              (le_iSup (fun (_ : a ∈ v.extent) ↦ (conceptCircuit G).inputMap a) ha)
      _ = f v := congrArg f (conceptCircuit_eq_biSup_inputMap G v).symm

end ConceptProperties

/-! ### 4. Complete-lattice circuits admit incoming morphisms -/

section CompleteLatticeIncoming

variable {A : Type uA} {B : Type uB}

/-- Predicate stating that the underlying partial order of a circuit `L` is a complete lattice:
every subset `S : Set L` has a least upper bound. -/
def Circuit.IsCompleteLattice (L : Circuit.{uL} A B) : Prop :=
  ∀ S : Set L, ∃ s : L, IsLUB S s

/-- Definitional expansion of `Circuit.IsCompleteLattice`. -/
theorem Circuit.isCompleteLattice_def (L : Circuit.{uL} A B) :
    L.IsCompleteLattice = ∀ S : Set L, ∃ s : L, IsLUB S s := rfl

/-- Constructs a circuit from a type `L` already carrying a `CompleteLattice` instance. -/
def Circuit.ofCompleteLattice (L : Type uL) [CompleteLattice L]
    (inputMap : A → L) (outputMap : B → L) : Circuit.{uL} A B where
  Carrier := L
  inputMap := inputMap
  outputMap := outputMap

/-- Every circuit constructed from a `CompleteLattice` satisfies `Circuit.IsCompleteLattice`. -/
theorem CompleteLattice.circuit_isCompleteLattice (L : Type uL) [CompleteLattice L]
    (inputMap : A → L) (outputMap : B → L) :
    (Circuit.ofCompleteLattice L inputMap outputMap).IsCompleteLattice :=
  fun (S : Set L) ↦ ⟨(sSup S : L), @isLUB_sSup L _ S⟩

/-- Canonical `CompleteLattice` structure on `L.Carrier` induced by `hL : L.IsCompleteLattice`,
whose underlying partial order is definitionally `L.partialOrder`. -/
@[instance_reducible]
noncomputable def Circuit.toCompleteLattice {L : Circuit.{uL} A B}
    (hL : L.IsCompleteLattice) : CompleteLattice L.Carrier :=
  let : SupSet L.Carrier := ⟨fun S ↦ (hL S).choose⟩
  completeLatticeOfSup L.Carrier fun S ↦ (hL S).choose_spec

/-- The join-based incoming morphism `p ↦ ⨆ a ∈ p⁻, λ_L(a)` from any circuit `P` with
`P.connectivity ≤ L.connectivity` into a complete-lattice circuit `L` (Proposition 28). -/
noncomputable def incomingJoinHom {P : Circuit.{uP} A B} {L : Circuit.{uL} A B}
    (hL : L.IsCompleteLattice) (hconn : P.connectivity ≤ L.connectivity) :
    CircuitHom P L where
  toFun p :=
    let : CompleteLattice L.Carrier := L.toCompleteLattice hL
    ⨆ a ∈ P.pastInputs p, L.inputMap a
  monotone' p q hpq := by
    let : CompleteLattice L.Carrier := L.toCompleteLattice hL
    refine iSup₂_le fun a ha ↦ ?_
    exact (le_iSup (fun x ↦ ⨆ (_ : x ∈ P.pastInputs q), L.inputMap x) a).trans'
      (le_iSup (fun (_ : a ∈ P.pastInputs q) ↦ L.inputMap a) (ha.trans hpq))
  map_input' a := by
    let : CompleteLattice L.Carrier := L.toCompleteLattice hL
    exact (le_iSup (fun x ↦ ⨆ (_ : x ∈ P.pastInputs (P.inputMap a)), L.inputMap x) a).trans'
      (le_iSup (fun (_ : a ∈ P.pastInputs (P.inputMap a)) ↦ L.inputMap a) le_rfl)
  map_output' b := by
    let : CompleteLattice L.Carrier := L.toCompleteLattice hL
    refine iSup₂_le fun a ha ↦ ?_
    exact hconn a b ha

/-- The dual meet-based incoming morphism `p ↦ ⨅ b ∈ p⁺, μ_L(b)` into a complete-lattice
circuit `L` (Proposition 28). -/
noncomputable def incomingMeetHom {P : Circuit.{uP} A B} {L : Circuit.{uL} A B}
    (hL : L.IsCompleteLattice) (hconn : P.connectivity ≤ L.connectivity) :
    CircuitHom P L where
  toFun p :=
    let : CompleteLattice L.Carrier := L.toCompleteLattice hL
    ⨅ b ∈ P.futureOutputs p, L.outputMap b
  monotone' p q hpq := by
    let : CompleteLattice L.Carrier := L.toCompleteLattice hL
    refine le_iInf₂ fun b hb ↦ ?_
    exact (iInf_le (fun y ↦ ⨅ (_ : y ∈ P.futureOutputs p), L.outputMap y) b).trans
      (iInf_le (fun (_ : b ∈ P.futureOutputs p) ↦ L.outputMap b) (hpq.trans hb))
  map_input' a := by
    let : CompleteLattice L.Carrier := L.toCompleteLattice hL
    refine le_iInf₂ fun b hb ↦ ?_
    exact hconn a b hb
  map_output' b := by
    let : CompleteLattice L.Carrier := L.toCompleteLattice hL
    exact (iInf_le (fun y ↦ ⨅ (_ : y ∈ P.futureOutputs (P.outputMap b)), L.outputMap y) b).trans
      (iInf_le (fun (_ : b ∈ P.futureOutputs (P.outputMap b)) ↦ L.outputMap b) le_rfl)

/-- Any complete-lattice circuit `L` of connectivity `G` admits an incoming morphism from every
circuit `P` with connectivity `G_P ≤ G` (Proposition 28). -/
theorem completeLattice_admits_incoming_hom {L : Circuit.{uL} A B} (hL : L.IsCompleteLattice)
    {G : A → B → Prop} (hLG : L.connectivity = G)
    {P : Circuit.{uP} A B} (hPG : P.connectivity ≤ G) :
    Nonempty (CircuitHom P L) :=
  ⟨incomingJoinHom hL (hLG ▸ hPG)⟩

/-- Witness showing that the join construction `incomingJoinHom` and the dual meet construction
`incomingMeetHom` yield distinct morphisms in general. -/
theorem incomingJoinHom_ne_incomingMeetHom_witness :
    ∃ (P L : Circuit.{0} Empty Empty) (hL : L.IsCompleteLattice)
      (hconn : P.connectivity ≤ L.connectivity),
      incomingJoinHom hL hconn ≠ incomingMeetHom hL hconn := by
  let P : Circuit Empty Empty :=
    { Carrier := Unit
      inputMap := Empty.elim
      outputMap := Empty.elim }
  let L : Circuit Empty Empty :=
    { Carrier := TwoGateChain
      inputMap := Empty.elim
      outputMap := Empty.elim }
  have hL : L.IsCompleteLattice := fun S ↦ by
    by_cases htop : TwoGateChain.top ∈ S
    · refine ⟨.top, fun x _ ↦ ?_, fun y hy ↦ hy htop⟩
      cases x <;> decide
    · refine ⟨.bot, fun x hx ↦ ?_, fun y _ ↦ ?_⟩
      · cases x
        · exact le_rfl
        · exact absurd hx htop
      · cases y <;> decide
  have hconn : P.connectivity ≤ L.connectivity := fun a ↦ Empty.elim a
  refine ⟨P, L, hL, hconn, fun heq ↦ ?_⟩
  let : CompleteLattice L.Carrier := L.toCompleteLattice hL
  have happ := congrArg (fun f : CircuitHom P L ↦ f ()) heq
  change (⨆ a : Empty, _) = (⨅ b : Empty, _) at happ
  simp only [iSup_of_empty, iInf_of_empty] at happ
  have hle : (TwoGateChain.top : TwoGateChain) ≤ .bot :=
    (le_top (a := TwoGateChain.top)).trans (happ ▸ bot_le)
  exact absurd hle (by decide)

end CompleteLatticeIncoming

/-! ### 5. Universal characterisation of the concept lattice circuit (`\label{thm:main-thm}`) -/

section MainTheorem

variable {A : Type uA} {B : Type uB}

/-- Property (i) of Theorem 29: the concept lattice `conceptCircuit G` has connectivity `G`. -/
theorem conceptCircuit_connectivity (G : A → B → Prop) :
    (conceptCircuit G).connectivity = G := by
  ext a b
  exact Concept.ofObject_le_ofAttribute_iff

/-- Canonical incoming morphism `P → conceptCircuit G` whenever `P.connectivity ≤ G`, given
explicitly by
`p ↦ ⟨lowerPolar G (upperPolar G (P.pastInputs p)), upperPolar G (P.pastInputs p)⟩`. -/
def toConceptCircuitHom (G : A → B → Prop) {P : Circuit.{uP} A B}
    (hP : P.connectivity ≤ G) : CircuitHom P (conceptCircuit G) where
  toFun p := Concept.ofObjects G (P.pastInputs p)
  monotone' _ _ hpq :=
    Concept.ofObjects_le_iff.2 ((P.pastInputs_mono hpq).trans (subset_lowerPolar_upperPolar G _))
  map_input' a := by
    change Concept.ofObject G a ≤ Concept.ofObjects G (P.pastInputs (P.inputMap a))
    exact Concept.ofObjects_le_iff.2
      (Set.singleton_subset_iff.2 ((subset_lowerPolar_upperPolar G _) le_rfl))
  map_output' b := by
    change Concept.ofObjects G (P.pastInputs (P.outputMap b)) ≤ Concept.ofAttribute G b
    rw [Concept.ofObjects_le_iff]
    intro a ha j hj
    rw [Set.mem_singleton_iff] at hj
    subst hj
    exact hP a j ha

@[simp, grind =]
theorem toConceptCircuitHom_apply (G : A → B → Prop) {P : Circuit.{uP} A B}
    (hP : P.connectivity ≤ G) (p : P) :
    toConceptCircuitHom G hP p = Concept.ofObjects G (P.pastInputs p) := rfl

/-- The explicit morphism `toConceptCircuitHom G hP` agrees with `incomingJoinHom` into
`conceptCircuit G`. -/
theorem toConceptCircuitHom_eq_incomingJoinHom (G : A → B → Prop) {P : Circuit.{uP} A B}
    (hP : P.connectivity ≤ G) :
    toConceptCircuitHom G hP =
      incomingJoinHom
        (CompleteLattice.circuit_isCompleteLattice (Concept A B G)
          (Concept.ofObject G) (Concept.ofAttribute G))
        ((conceptCircuit_connectivity G).symm ▸ hP) := by
  ext p
  let hL := CompleteLattice.circuit_isCompleteLattice (Concept A B G)
    (Concept.ofObject G) (Concept.ofAttribute G)
  let : CompleteLattice (conceptCircuit G).Carrier := (conceptCircuit G).toCompleteLattice hL
  change Concept.ofObjects G (P.pastInputs p) =
    ⨆ a ∈ P.pastInputs p, (conceptCircuit G).inputMap a
  have hEq :
      (⨆ a ∈ P.pastInputs p, (conceptCircuit G).inputMap a : (conceptCircuit G).Carrier) =
        @iSup _ _ (Concept.instCompleteLattice.toSupSet) fun a ↦
          @iSup _ _ (Concept.instCompleteLattice.toSupSet) fun (_ : a ∈ P.pastInputs p) ↦
            Concept.ofObject G a := by
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun a ha ↦ ?_
      have hle : Concept.ofObject G a ≤
          @iSup _ _ (Concept.instCompleteLattice.toSupSet) fun x ↦
            @iSup _ _ (Concept.instCompleteLattice.toSupSet) fun (_ : x ∈ P.pastInputs p) ↦
              Concept.ofObject G x :=
        (le_iSup (fun x ↦ ⨆ (_ : x ∈ P.pastInputs p), Concept.ofObject G x) a).trans'
          (le_iSup (fun (_ : a ∈ P.pastInputs p) ↦ Concept.ofObject G a) ha)
      exact hle
    · refine @iSup₂_le _ _ _ (Concept.instCompleteLattice) _ _ fun a ha ↦ ?_
      exact (le_iSup (fun x ↦ ⨆ (_ : x ∈ P.pastInputs p), (conceptCircuit G).inputMap x) a).trans'
        (le_iSup (fun (_ : a ∈ P.pastInputs p) ↦ (conceptCircuit G).inputMap a) ha)
  rw [hEq]
  refine le_antisymm ?_ ?_
  · rw [Concept.ofObjects_le_iff]
    intro a ha
    rw [← Set.singleton_subset_iff, ← Concept.ofObjects_le_iff]
    exact (le_iSup (fun x ↦ ⨆ (_ : x ∈ P.pastInputs p), Concept.ofObject G x) a).trans'
      (le_iSup (fun (_ : a ∈ P.pastInputs p) ↦ Concept.ofObject G a) ha)
  · refine iSup₂_le fun a ha ↦ ?_
    exact Concept.ofObjects_le_iff.2
      (Set.singleton_subset_iff.2 (subset_lowerPolar_upperPolar G _ ha))

/-- Property (ii) of Theorem 29: any circuit `P` with connectivity `G_P ≤ G` admits a morphism
`P → conceptCircuit G`. -/
theorem conceptCircuit_has_incoming_hom (G : A → B → Prop) (P : Circuit.{uP} A B)
    (hP : P.connectivity ≤ G) : Nonempty (CircuitHom P (conceptCircuit G)) :=
  ⟨toConceptCircuitHom G hP⟩

/-- Final claim of Theorem 29: for any circuit `Q` with connectivity `G`, every circuit morphism
`g : conceptCircuit G → Q` reflects the partial order and is thus an embedding. -/
theorem conceptCircuit_hom_isEmbedding {G : A → B → Prop} {Q : Circuit.{uQ} A B}
    (hQ : Q.connectivity = G) (g : CircuitHom (conceptCircuit G) Q) :
    ∀ p₁ p₂ : conceptCircuit G, g p₁ ≤ g p₂ → p₁ ≤ p₂ := by
  have hQle : Q.connectivity ≤ G := hQ.le
  let f : CircuitHom Q (conceptCircuit G) := toConceptCircuitHom G hQle
  have hfg : f.comp g = CircuitHom.id (conceptCircuit G) :=
    conceptCircuit_end_eq_id G (f.comp g)
  intro p₁ p₂ hle
  have hcomp : f (g p₁) ≤ f (g p₂) := f.monotone hle
  have h1 : f (g p₁) = p₁ := congrArg (fun h : CircuitHom (conceptCircuit G) _ ↦ h p₁) hfg
  have h2 : f (g p₂) = p₂ := congrArg (fun h : CircuitHom (conceptCircuit G) _ ↦ h p₂) hfg
  rwa [h1, h2] at hcomp

/-- Packages any morphism `g : conceptCircuit G → Q` into a `CircuitEmbedding` when
`Q.connectivity = G`. -/
def conceptCircuitHomToEmbedding {G : A → B → Prop} {Q : Circuit.{uQ} A B}
    (hQ : Q.connectivity = G) (g : CircuitHom (conceptCircuit G) Q) :
    CircuitEmbedding (conceptCircuit G) Q where
  __ := g
  le_of_le' := conceptCircuit_hom_isEmbedding hQ g

/-- Property (iii) of Theorem 29: if `K` satisfies (i) and (ii), there exists an injective
morphism `conceptCircuit G → K` (in fact an embedding). -/
theorem conceptCircuit_exists_injective_hom {G : A → B → Prop} {K : Circuit.{uK} A B}
    (hK1 : K.connectivity = G)
    (hK2 : ∀ P : Circuit.{max uA uB} A B, P.connectivity ≤ G → Nonempty (CircuitHom P K)) :
    ∃ g : CircuitHom (conceptCircuit G) K, Function.Injective g := by
  obtain ⟨g⟩ := hK2 (conceptCircuit G) (conceptCircuit_connectivity G).le
  exact ⟨g, (conceptCircuitHomToEmbedding hK1 g).injective⟩

/-- Uniqueness up to circuit isomorphism (Theorem 29): any circuit `K` satisfying (ii) incoming
morphisms from every `P` with `P.connectivity ≤ G` and (iii) an injective morphism into every
circuit satisfying (i) and (ii) is circuit-isomorphic to `conceptCircuit G`. -/
theorem conceptCircuit_unique_iso {G : A → B → Prop} {K : Circuit.{uK} A B}
    (hK2 : ∀ P : Circuit.{max uA uB} A B, P.connectivity ≤ G → Nonempty (CircuitHom P K))
    (hK3 : ∀ K' : Circuit.{max uA uB} A B, K'.connectivity = G →
      (∀ P : Circuit.{max uA uB} A B, P.connectivity ≤ G → Nonempty (CircuitHom P K')) →
      ∃ f : CircuitHom K K', Function.Injective f) :
    Nonempty (CircuitIso K (conceptCircuit G)) := by
  obtain ⟨f, hf_inj⟩ :=
    hK3 (conceptCircuit G) (conceptCircuit_connectivity G) (conceptCircuit_has_incoming_hom G)
  obtain ⟨g⟩ := hK2 (conceptCircuit G) (conceptCircuit_connectivity G).le
  have hcomp : f.comp g = CircuitHom.id (conceptCircuit G) :=
    conceptCircuit_end_eq_id G (f.comp g)
  have hgf : ∀ k : K, g (f k) = k := fun k ↦ by
    apply hf_inj
    change (f.comp g) (f k) = f k
    rw [hcomp]
    rfl
  have hfg : ∀ v : conceptCircuit G, f (g v) = v := fun v ↦
    congrArg (fun h : CircuitHom (conceptCircuit G) _ ↦ h v) hcomp
  exact ⟨⟨f, g, hgf, hfg⟩⟩

/-- Combined statement of Theorem 29: `conceptCircuit G` satisfies (i)–(iii), every morphism out
of `conceptCircuit G` to a circuit of connectivity `G` is an embedding, and any circuit satisfying
(i)–(iii) is circuit-isomorphic to `conceptCircuit G`. -/
theorem main_conceptCircuit_characterisation (G : A → B → Prop) :
    (conceptCircuit G).connectivity = G ∧
    (∀ P : Circuit.{uP} A B, P.connectivity ≤ G →
      Nonempty (CircuitHom P (conceptCircuit G))) ∧
    (∀ K : Circuit.{uQ} A B,
      K.connectivity = G →
      (∀ P : Circuit.{max uA uB} A B, P.connectivity ≤ G → Nonempty (CircuitHom P K)) →
      ∃ g : CircuitHom (conceptCircuit G) K, Function.Injective g) ∧
    (∀ (Q : Circuit.{uQ} A B), Q.connectivity = G →
      ∀ g : CircuitHom (conceptCircuit G) Q,
        ∀ p₁ p₂ : conceptCircuit G, g p₁ ≤ g p₂ → p₁ ≤ p₂) ∧
    (∀ K : Circuit.{uQ} A B,
      K.connectivity = G →
      (∀ P : Circuit.{max uA uB} A B, P.connectivity ≤ G → Nonempty (CircuitHom P K)) →
      (∀ K' : Circuit.{max uA uB} A B, K'.connectivity = G →
        (∀ P : Circuit.{max uA uB} A B, P.connectivity ≤ G → Nonempty (CircuitHom P K')) →
        ∃ f : CircuitHom K K', Function.Injective f) →
      Nonempty (CircuitIso K (conceptCircuit G))) :=
  ⟨conceptCircuit_connectivity G,
    fun P hP ↦ conceptCircuit_has_incoming_hom G P hP,
    fun _ hK1 hK2 ↦ conceptCircuit_exists_injective_hom hK1 hK2,
    fun _ hQ g ↦ conceptCircuit_hom_isEmbedding hQ g,
    fun _ _ hK2 hK3 ↦ conceptCircuit_unique_iso hK2 hK3⟩

/-- Characterization of expressivity up to `conceptCircuit G` (Corollary 30):
`G_P ≤ G ↔ P ≤ conceptCircuit G`. -/
theorem le_conceptCircuit_iff (P : Circuit.{uP} A B) (G : A → B → Prop) :
    P.connectivity ≤ G ↔ Circuit.Le P (conceptCircuit G) := by
  refine ⟨fun h ↦ conceptCircuit_has_incoming_hom G P h, fun ⟨f⟩ ↦ ?_⟩
  exact f.connectivity_le.trans_eq (conceptCircuit_connectivity G)

/-- `G ↦ conceptCircuit G` is monotone with respect to `Circuit.Le` (Corollary 30). -/
theorem conceptCircuit_mono {G₁ G₂ : A → B → Prop} (h : G₁ ≤ G₂) :
    Circuit.Le (conceptCircuit G₁) (conceptCircuit G₂) :=
  (le_conceptCircuit_iff (conceptCircuit G₁) G₂).1
    ((conceptCircuit_connectivity G₁).le.trans h)

/-- `Circuit.connectivity` is lower Galois adjoint to `conceptCircuit` at universe `max uA uB`
(Corollary 30). -/
theorem galoisConnection_connectivity_conceptCircuit (A : Type uA) (B : Type uB) :
    GaloisConnection
      (Circuit.connectivity : Circuit.{max uA uB} A B → A → B → Prop)
      conceptCircuit :=
  fun P G ↦ le_conceptCircuit_iff P G

/-- Basic Theorem of Formal Concept Analysis remark (`sections/faithful-circuits.tex`):
for a complete-lattice type `L` equipped with input/output maps `la : A → L`, `mu : B → L`, the
circuit `Circuit.ofCompleteLattice L la mu` is circuit-isomorphic to `conceptCircuit G` if and
only if its connectivity equals `G` and the ranges of `la` and `mu` are join- and meet-dense in
`L`, respectively. -/
theorem isCircuitIso_conceptCircuit_ofCompleteLattice_iff
    {L : Type uL} [CompleteLattice L] (la : A → L) (mu : B → L) (G : A → B → Prop) :
    Nonempty (CircuitIso (Circuit.ofCompleteLattice L la mu) (conceptCircuit G)) ↔
      (Circuit.ofCompleteLattice L la mu).connectivity = G ∧
        IsSupDense (Set.range la) ∧ IsInfDense (Set.range mu) := by
  let C := Circuit.ofCompleteLattice L la mu
  refine ⟨?_, ?_⟩
  · rintro ⟨e⟩
    have hconn : C.connectivity = G :=
      e.syntacticallyEquiv.connectivity_eq.trans (conceptCircuit_connectivity G)
    refine ⟨hconn, ?_, ?_⟩
    · refine isSupDense_iff.2 fun z ↦ ?_
      let iso : Concept A B G ≃o L := e.symm.toOrderIso
      let zC : C := z
      have hsup : e zC = ⨆ a ∈ (e zC).extent, Concept.ofObject G a :=
        conceptCircuit_eq_biSup_inputMap G (e zC)
      have hz_eq : z = iso (⨆ a ∈ (e zC).extent, Concept.ofObject G a) := by
        change zC = e.invHom _
        rw [← hsup, e.invHom_apply]
      have heinv : iso (⨆ a ∈ (e zC).extent, Concept.ofObject G a) =
          sSup (la '' (e zC).extent) := by
        rw [map_iSup]
        have hiSup : (⨆ a, iso (⨆ (_ : a ∈ (e zC).extent), Concept.ofObject G a)) =
            ⨆ a ∈ (e zC).extent, la a := by
          refine iSup_congr fun a ↦ ?_
          rw [map_iSup]
          refine iSup_congr fun _ ↦ ?_
          change e.invHom ((conceptCircuit G).inputMap a) = C.inputMap a
          exact e.symm.map_input a
        rw [hiSup, sSup_image']
        refine le_antisymm
          (iSup₂_le fun a ha ↦ le_iSup (fun x : (e zC).extent ↦ la x.1) ⟨a, ha⟩)
          (iSup_le fun x ↦ ?_)
        exact (le_iSup (fun y ↦ ⨆ (_ : y ∈ (e zC).extent), la y) x.1).trans'
          (le_iSup (fun (_ : x.1 ∈ (e zC).extent) ↦ la x.1) x.2)
      refine ⟨la '' (e zC).extent, Set.image_subset_range _ _, hz_eq.trans heinv⟩
    · refine isInfDense_iff.2 fun z ↦ ?_
      let iso : Concept A B G ≃o L := e.symm.toOrderIso
      let zC : C := z
      have hinf : e zC = ⨅ b ∈ (e zC).intent, Concept.ofAttribute G b :=
        conceptCircuit_eq_biInf_outputMap G (e zC)
      have hz_eq : z = iso (⨅ b ∈ (e zC).intent, Concept.ofAttribute G b) := by
        change zC = e.invHom _
        rw [← hinf, e.invHom_apply]
      have heinv : iso (⨅ b ∈ (e zC).intent, Concept.ofAttribute G b) =
          sInf (mu '' (e zC).intent) := by
        rw [map_iInf]
        have hiInf : (⨅ b, iso (⨅ (_ : b ∈ (e zC).intent), Concept.ofAttribute G b)) =
            ⨅ b ∈ (e zC).intent, mu b := by
          refine iInf_congr fun b ↦ ?_
          rw [map_iInf]
          refine iInf_congr fun _ ↦ ?_
          change e.invHom ((conceptCircuit G).outputMap b) = C.outputMap b
          exact e.symm.map_output b
        rw [hiInf, sInf_image']
        refine le_antisymm (le_iInf fun x ↦ ?_)
          (le_iInf₂ fun b hb ↦ iInf_le (fun x : (e zC).intent ↦ mu x.1) ⟨b, hb⟩)
        exact (iInf_le (fun y ↦ ⨅ (_ : y ∈ (e zC).intent), mu y) x.1).trans
          (iInf_le (fun (_ : x.1 ∈ (e zC).intent) ↦ mu x.1) x.2)
      refine ⟨mu '' (e zC).intent, Set.image_subset_range _ _, hz_eq.trans heinv⟩
  · rintro ⟨hconn, hf, hg⟩
    have hconn' : (fun a b ↦ la a ≤ mu b) = G := hconn
    subst hconn'
    let e := Concept.orderIsoOfDenseMaps la mu hf hg
    refine ⟨{
      toHom :=
        { toFun := e
          monotone' := e.monotone
          map_input' a := by
            change Concept.ofObject (fun x y ↦ la x ≤ mu y) a ≤ e (la a)
            rw [Concept.orderIsoOfDenseMaps_apply_left la mu hf hg a]
          map_output' b := by
            change e (mu b) ≤ Concept.ofAttribute (fun x y ↦ la x ≤ mu y) b
            rw [Concept.orderIsoOfDenseMaps_apply_right la mu hf hg b] }
      invHom :=
        { toFun := e.symm
          monotone' := e.symm.monotone
          map_input' a := by
            change la a ≤ e.symm (Concept.ofObject (fun x y ↦ la x ≤ mu y) a)
            rw [← Concept.orderIsoOfDenseMaps_apply_left la mu hf hg a, e.symm_apply_apply]
          map_output' b := by
            change e.symm (Concept.ofAttribute (fun x y ↦ la x ≤ mu y) b) ≤ mu b
            rw [← Concept.orderIsoOfDenseMaps_apply_right la mu hf hg b, e.symm_apply_apply] }
      left_inv' := e.left_inv
      right_inv' := e.right_inv }⟩

/-- Version of the Basic Theorem of Formal Concept Analysis remark stated directly for any circuit
`L` satisfying `L.IsCompleteLattice`. -/
theorem isCircuitIso_conceptCircuit_iff_dense {L : Circuit.{uL} A B}
    (hL : L.IsCompleteLattice) (G : A → B → Prop) :
    Nonempty (CircuitIso L (conceptCircuit G)) ↔
      L.connectivity = G ∧
        @IsSupDense L (L.toCompleteLattice hL) (Set.range L.inputMap) ∧
        @IsInfDense L (L.toCompleteLattice hL) (Set.range L.outputMap) := by
  let inst : CompleteLattice L.Carrier := L.toCompleteLattice hL
  let C := @Circuit.ofCompleteLattice A B L.Carrier inst L.inputMap L.outputMap
  let e : CircuitIso L C :=
    { toHom :=
        { toFun := id
          monotone' _ _ h := h
          map_input' _ := le_rfl
          map_output' _ := le_rfl }
      invHom :=
        { toFun := id
          monotone' _ _ h := h
          map_input' _ := le_rfl
          map_output' _ := le_rfl }
      left_inv' _ := rfl
      right_inv' _ := rfl }
  have hiso : Nonempty (CircuitIso L (conceptCircuit G)) ↔
      Nonempty (CircuitIso C (conceptCircuit G)) :=
    ⟨fun ⟨φ⟩ ↦ ⟨e.symm.trans φ⟩, fun ⟨φ⟩ ↦ ⟨e.trans φ⟩⟩
  have hconn : C.connectivity = L.connectivity := rfl
  rw [hiso, @isCircuitIso_conceptCircuit_ofCompleteLattice_iff A B L.Carrier inst
    L.inputMap L.outputMap G, hconn]

end MainTheorem

/-! ### 6. Examples from Section 3 and Subsection 3.1 -/

section Examples

/-- The canonical 3×3 connectivity relation `C_3` from Example 22 (`figures/ccc-relation.tikz`). -/
def cccRelation (i j : Fin 3) : Prop :=
  (i = 0 ∧ (j = 0 ∨ j = 1)) ∨ i = 1 ∨ (i = 2 ∧ (j = 1 ∨ j = 2))

/-- Gates of the 6-gate classical circuit `cls(C_3)` (`figures/circuits/ccc-classical.tikz`):
bottom layer `bot 0, bot 1, bot 2` and top layer `top 0, top 1, top 2`. -/
inductive CccClassicalGate : Type
  | bot (i : Fin 3)
  | top (j : Fin 3)
  deriving DecidableEq

/-- Canonical equivalence of `CccClassicalGate` with `Fin 3 ⊕ Fin 3`. -/
def CccClassicalGate.toSum : CccClassicalGate → Fin 3 ⊕ Fin 3
  | .bot i => Sum.inl i
  | .top j => Sum.inr j

theorem CccClassicalGate.toSum_injective : Function.Injective CccClassicalGate.toSum
  | .bot _, .bot _, h => congrArg CccClassicalGate.bot (Sum.inl.inj h)
  | .top _, .top _, h => congrArg CccClassicalGate.top (Sum.inr.inj h)

instance instFiniteCccClassicalGate : Finite CccClassicalGate :=
  Finite.intro (n := 6) {
    toFun := fun
      | .bot i => ⟨i.val, by omega⟩
      | .top j => ⟨j.val + 3, by omega⟩
    invFun := fun k ↦
      if h : k.val < 3 then .bot ⟨k.val, h⟩
      else .top ⟨k.val - 3, by omega⟩
    left_inv := fun x ↦ by
      rcases x with ⟨_ | _ | _ | n, hn⟩ | ⟨_ | _ | _ | n, hn⟩
      · rfl
      · rfl
      · rfl
      · omega
      · rfl
      · rfl
      · rfl
      · omega
    right_inv := fun k ↦ by
      rcases k with ⟨_ | _ | _ | _ | _ | _ | n, hn⟩
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · omega
  }

/-- Partial order relation on `CccClassicalGate`: `bot i ≤ top j ↔ cccRelation i j`. -/
def cccClassicalLE : CccClassicalGate → CccClassicalGate → Bool
  | .bot i, .bot i' => decide (i = i')
  | .top j, .top j' => decide (j = j')
  | .bot i, .top j =>
      if i.val = 0 then decide (j.val = 0 ∨ j.val = 1)
      else if i.val = 1 then true
      else decide (j.val = 1 ∨ j.val = 2)
  | .top _, .bot _ => false

instance instPartialOrderCccClassicalGate : PartialOrder CccClassicalGate where
  le x y := cccClassicalLE x y = true
  le_refl x := by cases x <;> simp [cccClassicalLE]
  le_trans x y z := by
    cases x <;> cases y <;> cases z <;>
      dsimp [cccClassicalLE] <;>
      simp only [decide_eq_true_eq, Bool.false_eq_true, false_implies, implies_true]
    · rintro rfl rfl; rfl
    · rintro rfl h; exact h
    · rintro h rfl; exact h
    · rintro rfl rfl; rfl
  le_antisymm x y := by
    cases x <;> cases y <;>
      dsimp [cccClassicalLE] <;>
      simp only [decide_eq_true_eq, Bool.false_eq_true, false_implies, implies_true]
    · rintro rfl _; rfl
    · rintro rfl _; rfl

/-- The 6-gate circuit `cls(C_3)` from Example 22 (`figures/circuits/ccc-classical.tikz`). -/
def cccClassicalCircuit : Circuit (Fin 3) (Fin 3) where
  Carrier := CccClassicalGate
  inputMap := .bot
  outputMap := .top

instance instFiniteCccClassicalCircuit : Finite cccClassicalCircuit := instFiniteCccClassicalGate

/-- Gates of the 4-gate diamond circuit `latt(C_3)` (`figures/circuits/ccc-diamond.tikz`). -/
inductive CccDiamondGate : Type
  | bot | left | right | top
  deriving DecidableEq

/-- Canonical embedding of `CccDiamondGate` into `Fin 4`. -/
def CccDiamondGate.toFin : CccDiamondGate → Fin 4
  | .bot => 0
  | .left => 1
  | .right => 2
  | .top => 3

theorem CccDiamondGate.toFin_injective : Function.Injective CccDiamondGate.toFin
  | .bot, .bot, _ => rfl
  | .left, .left, _ => rfl
  | .right, .right, _ => rfl
  | .top, .top, _ => rfl

instance instFiniteCccDiamondGate : Finite CccDiamondGate :=
  Finite.intro {
    toFun := CccDiamondGate.toFin
    invFun := fun i ↦
      if i.val = 0 then .bot else if i.val = 1 then .left else if i.val = 2 then .right else .top
    left_inv := fun x ↦ by cases x <;> rfl
    right_inv := fun i ↦ by
      rcases i with ⟨_ | _ | _ | _ | n, hn⟩
      · rfl
      · rfl
      · rfl
      · rfl
      · omega
  }

/-- Partial order on `CccDiamondGate`: `bot < left < top`, `bot < right < top`, with
`left ‖ right`. -/
def cccDiamondLE : CccDiamondGate → CccDiamondGate → Bool
  | .bot, _ => true
  | .left, .left => true
  | .left, .top => true
  | .right, .right => true
  | .right, .top => true
  | .top, .top => true
  | _, _ => false

instance instPartialOrderCccDiamondGate : PartialOrder CccDiamondGate where
  le x y := cccDiamondLE x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide

/-- The 4-gate circuit `latt(C_3)` from Example 22 (`figures/circuits/ccc-diamond.tikz`). -/
def cccDiamondCircuit : Circuit (Fin 3) (Fin 3) where
  Carrier := CccDiamondGate
  inputMap i := if i.val = 0 then .left else if i.val = 1 then .bot else .right
  outputMap j := if j.val = 0 then .left else if j.val = 1 then .top else .right

instance instFiniteCccDiamondCircuit : Finite cccDiamondCircuit := instFiniteCccDiamondGate

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨_ | _ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

private theorem fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  rcases i with ⟨_ | _ | _ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · omega

theorem cccClassical_connectivity :
    cccClassicalCircuit.connectivity = cccRelation := by
  ext i j
  change cccClassicalLE (cccClassicalCircuit.inputMap i)
    (cccClassicalCircuit.outputMap j) = true ↔ cccRelation i j
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    simp [cccClassicalCircuit, cccRelation, cccClassicalLE]

theorem cccDiamond_connectivity :
    cccDiamondCircuit.connectivity = cccRelation := by
  ext i j
  change cccDiamondLE (cccDiamondCircuit.inputMap i)
    (cccDiamondCircuit.outputMap j) = true ↔ cccRelation i j
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    simp [cccDiamondCircuit, cccRelation, cccDiamondLE]

/-- Quotient morphism `cccClassicalCircuit → cccDiamondCircuit` merging `{bot 0, top 0}` to `left`,
`{bot 1}` to `bot`, `{top 1}` to `top`, and `{bot 2, top 2}` to `right`
(`figures/circuits/ccc-classical-merge.tikz`). -/
def cccClassicalToDiamondHom : CircuitHom cccClassicalCircuit cccDiamondCircuit where
  toFun
    | .bot 0 => .left
    | .top 0 => .left
    | .bot 1 => .bot
    | .top 1 => .top
    | .bot 2 => .right
    | .top 2 => .right
  monotone' x y h := by
    change cccClassicalLE x y = true at h
    rcases x with i | j <;> rcases y with i' | j'
    · rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases i' with rfl | rfl | rfl <;>
        first | rfl | exact absurd h (by decide)
    · rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j' with rfl | rfl | rfl <;>
        first | rfl | exact absurd h (by decide)
    · cases h
    · rcases fin3_cases j with rfl | rfl | rfl <;> rcases fin3_cases j' with rfl | rfl | rfl <;>
        first | rfl | exact absurd h (by decide)
  map_input' a := by rcases fin3_cases a with rfl | rfl | rfl <;> rfl
  map_output' b := by rcases fin3_cases b with rfl | rfl | rfl <;> rfl

theorem cccClassicalToDiamond_surjective : Function.Surjective cccClassicalToDiamondHom := by
  intro q
  cases q
  · exact ⟨.bot 1, rfl⟩
  · exact ⟨.bot 0, rfl⟩
  · exact ⟨.bot 2, rfl⟩
  · exact ⟨.top 1, rfl⟩

/-- Non-existence of any reverse morphism `cccDiamondCircuit → cccClassicalCircuit` (Example 22):
gate `left` has past inputs `{0, 1}` and future outputs `{0, 1}`, whereas no gate in
`cccClassicalCircuit` contains both. -/
theorem isEmpty_circuitHom_cccDiamond_cccClassical :
    IsEmpty (CircuitHom cccDiamondCircuit cccClassicalCircuit) := by
  refine ⟨fun f ↦ ?_⟩
  have ha0 : (0 : Fin 3) ∈ cccClassicalCircuit.pastInputs (f .left) :=
    f.pastInputs_subset .left
      (by decide : cccDiamondLE (cccDiamondCircuit.inputMap 0) .left = true)
  have ha1 : (1 : Fin 3) ∈ cccClassicalCircuit.pastInputs (f .left) :=
    f.pastInputs_subset .left
      (by decide : cccDiamondLE (cccDiamondCircuit.inputMap 1) .left = true)
  have hb0 : (0 : Fin 3) ∈ cccClassicalCircuit.futureOutputs (f .left) :=
    f.futureOutputs_subset .left
      (by decide : cccDiamondLE .left (cccDiamondCircuit.outputMap 0) = true)
  have hb1 : (1 : Fin 3) ∈ cccClassicalCircuit.futureOutputs (f .left) :=
    f.futureOutputs_subset .left
      (by decide : cccDiamondLE .left (cccDiamondCircuit.outputMap 1) = true)
  cases h : f .left with
  | bot i =>
      rw [h] at ha0 ha1 hb0 hb1
      rcases fin3_cases i with rfl | rfl | rfl
      · change cccClassicalLE (.bot 1) (.bot 0) = true at ha1
        exact absurd ha1 (by decide)
      · change cccClassicalLE (.bot 0) (.bot 1) = true at ha0
        exact absurd ha0 (by decide)
      · change cccClassicalLE (.bot 0) (.bot 2) = true at ha0
        exact absurd ha0 (by decide)
  | top j =>
      rw [h] at hb0 hb1
      rcases fin3_cases j with rfl | rfl | rfl
      · change cccClassicalLE (.top 0) (.top 1) = true at hb1
        exact absurd hb1 (by decide)
      · change cccClassicalLE (.top 1) (.top 0) = true at hb0
        exact absurd hb0 (by decide)
      · change cccClassicalLE (.top 2) (.top 0) = true at hb0
        exact absurd hb0 (by decide)

/-- Strict expressivity order `cccClassicalCircuit < cccDiamondCircuit` (Example 22). -/
theorem cccClassical_lt_cccDiamond : cccClassicalCircuit < cccDiamondCircuit :=
  lt_iff_le_not_ge.2
    ⟨⟨cccClassicalToDiamondHom⟩,
      fun ⟨f⟩ ↦ isEmpty_circuitHom_cccDiamond_cccClassical.false f⟩

/-- Evaluation of `extentClosure cccRelation` in Section 3.1: the closure of `{0}` is `{0, 1}`,
while `{1}` is already closed. -/
theorem cccRelation_extentClosure_zero :
    extentClosure cccRelation {0} = ({0, 1} : Set (Fin 3)) := by
  ext i
  rcases fin3_cases i with rfl | rfl | rfl <;>
    simp [mem_lowerPolar_iff, mem_upperPolar_iff, cccRelation]

theorem cccRelation_isClosed_singleton_one :
    (extentClosure cccRelation).IsClosed ({1} : Set (Fin 3)) := by
  ext i
  change i ∈ lowerPolar cccRelation (upperPolar cccRelation {1}) ↔ i ∈ ({1} : Set (Fin 3))
  simp only [mem_lowerPolar_iff, mem_upperPolar_iff, Set.mem_singleton_iff, forall_eq, cccRelation]
  rcases fin3_cases i with rfl | rfl | rfl
  · refine ⟨fun h ↦ absurd (h (b := 2) (Or.inr (Or.inl trivial))) (by decide),
      fun h ↦ absurd h (by decide)⟩
  · simp
  · refine ⟨fun h ↦ absurd (h (b := 0) (Or.inr (Or.inl trivial))) (by decide),
      fun h ↦ absurd h (by decide)⟩

/-- The 4-gate diamond circuit `cccDiamondCircuit` is circuit-isomorphic to
`conceptCircuit cccRelation`. -/
noncomputable def cccDiamondIsoConceptCircuit :
    CircuitIso cccDiamondCircuit (conceptCircuit cccRelation) :=
  Classical.choice <| by
    let phi : CccDiamondGate → Concept (Fin 3) (Fin 3) cccRelation
      | .bot => Concept.ofObject cccRelation 1
      | .left => Concept.ofObject cccRelation 0
      | .right => Concept.ofObject cccRelation 2
      | .top => Concept.ofAttribute cccRelation 1
    have hphi_extent : ∀ x : CccDiamondGate, (phi x).extent = match x with
        | .bot => ({1} : Set (Fin 3))
        | .left => {0, 1}
        | .right => {1, 2}
        | .top => {0, 1, 2} := by
      intro x
      cases x
      · change lowerPolar cccRelation (upperPolar cccRelation {1}) = {1}
        ext i
        simp only [mem_lowerPolar_iff, mem_upperPolar_iff, Set.mem_singleton_iff, forall_eq,
          cccRelation]
        rcases fin3_cases i with rfl | rfl | rfl
        · refine ⟨fun h ↦ absurd (h (b := 2) (Or.inr (Or.inl trivial))) (by decide),
            fun h ↦ absurd h (by decide)⟩
        · simp
        · refine ⟨fun h ↦ absurd (h (b := 0) (Or.inr (Or.inl trivial))) (by decide),
            fun h ↦ absurd h (by decide)⟩
      · change lowerPolar cccRelation (upperPolar cccRelation {0}) = {0, 1}
        ext i; rcases fin3_cases i with rfl | rfl | rfl <;>
          simp [lowerPolar, upperPolar, cccRelation]
      · change lowerPolar cccRelation (upperPolar cccRelation {2}) = {1, 2}
        ext i; rcases fin3_cases i with rfl | rfl | rfl <;>
          simp [lowerPolar, upperPolar, cccRelation]
      · change lowerPolar cccRelation {1} = {0, 1, 2}
        ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp [lowerPolar, cccRelation]
    have hconcept_cases : ∀ c : Concept (Fin 3) (Fin 3) cccRelation, ∃ x : CccDiamondGate,
        phi x = c := by
      intro c
      have h1 : (1 : Fin 3) ∈ c.extent := by
        rw [← c.lowerPolar_intent]
        intro j _
        exact Or.inr (Or.inl rfl)
      by_cases h0 : (0 : Fin 3) ∈ c.extent <;> by_cases h2 : (2 : Fin 3) ∈ c.extent
      · refine ⟨.top, Concept.ext ((hphi_extent .top).trans ?_)⟩
        ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp [h0, h1, h2]
      · refine ⟨.left, Concept.ext ((hphi_extent .left).trans ?_)⟩
        ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp [h0, h1, h2]
      · refine ⟨.right, Concept.ext ((hphi_extent .right).trans ?_)⟩
        ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp [h0, h1, h2]
      · refine ⟨.bot, Concept.ext ((hphi_extent .bot).trans ?_)⟩
        ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp [h0, h1, h2]
    have hinj : Function.Injective phi := by
      intro x y hxy
      have he : ∀ i : Fin 3, i ∈ (phi x).extent ↔ i ∈ (phi y).extent := fun i ↦ by
        rw [congrArg Concept.extent hxy]
      have h0 := he 0; rw [hphi_extent x, hphi_extent y] at h0
      have h2 := he 2; rw [hphi_extent x, hphi_extent y] at h2
      cases x <;> cases y <;> simp at h0 h2 ⊢
    have hrefl : ∀ x y : CccDiamondGate, phi x ≤ phi y ↔ x ≤ y := by
      intro x y
      rw [← Concept.extent_subset_extent_iff, hphi_extent x, hphi_extent y]
      refine ⟨fun h ↦ ?_, fun h a ha ↦ ?_⟩
      · have h0 : (0 : Fin 3) ∈ _ → (0 : Fin 3) ∈ _ := fun hx ↦ h hx
        have h1 : (1 : Fin 3) ∈ _ → (1 : Fin 3) ∈ _ := fun hx ↦ h hx
        have h2 : (2 : Fin 3) ∈ _ → (2 : Fin 3) ∈ _ := fun hx ↦ h hx
        cases x <;> cases y <;> simp [cccDiamondLE, LE.le] at h0 h1 h2 ⊢
      · rcases fin3_cases a with rfl | rfl | rfl <;> cases x <;> cases y <;>
          simp [cccDiamondLE, LE.le] at h ha ⊢
    have hinp : ∀ a : Fin 3,
        phi (cccDiamondCircuit.inputMap a) = (conceptCircuit cccRelation).inputMap a := by
      intro a; rcases fin3_cases a with rfl | rfl | rfl <;> rfl
    have hout : ∀ b : Fin 3,
        phi (cccDiamondCircuit.outputMap b) = (conceptCircuit cccRelation).outputMap b := by
      intro b
      rcases fin3_cases b with rfl | rfl | rfl
      · apply Concept.ext
        change (phi .left).extent = lowerPolar cccRelation {0}
        rw [hphi_extent .left]
        ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp [lowerPolar, cccRelation]
      · rfl
      · apply Concept.ext
        change (phi .right).extent = lowerPolar cccRelation {2}
        rw [hphi_extent .right]
        ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp [lowerPolar, cccRelation]
    let eqv := Equiv.ofBijective phi ⟨hinj, hconcept_cases⟩
    have heqv_apply : ∀ c : Concept (Fin 3) (Fin 3) cccRelation, phi (eqv.symm c) = c :=
      fun c ↦ eqv.apply_symm_apply c
    let f : CircuitHom cccDiamondCircuit (conceptCircuit cccRelation) :=
      { toFun := phi
        monotone' _ _ h := (hrefl _ _).2 h
        map_input' a := le_of_eq (hinp a).symm
        map_output' b := le_of_eq (hout b) }
    let g : CircuitHom (conceptCircuit cccRelation) cccDiamondCircuit :=
      { toFun := eqv.symm
        monotone' c₁ c₂ h := (hrefl _ _).1 (by
          rwa [heqv_apply c₁, heqv_apply c₂])
        map_input' a := (hrefl _ _).1 (by
          dsimp [conceptCircuit]
          rw [hinp a, heqv_apply]
          exact le_rfl)
        map_output' b := (hrefl _ _).1 (by
          dsimp [conceptCircuit]
          rw [hout b, heqv_apply]
          exact le_rfl) }
    exact ⟨⟨f, g, eqv.left_inv, eqv.right_inv⟩⟩

/-- The 4×3 binary relation from the lattice example in Section 3.1
(`figures/lattice-example-relation.tikz`): `A = {1,2,3,4}` indexed by `Fin 4` and `B = {x,y,z}`
indexed by `Fin 3`. -/
def latticeExampleRelation (a : Fin 4) (b : Fin 3) : Prop :=
  (a = 0 ∧ b = 0) ∨ a = 1 ∨ (a = 2 ∧ (b = 1 ∨ b = 2)) ∨ (a = 3 ∧ b = 2)

/-- The 5 gates of `figures/lattice-example-L.tikz`: `{2, 12, 23, 234, 1234}`. -/
inductive LatticeExampleGate : Type
  | e2 | e12 | e23 | e234 | e1234
  deriving DecidableEq

/-- Canonical embedding of `LatticeExampleGate` into `Fin 5`. -/
def LatticeExampleGate.toFin : LatticeExampleGate → Fin 5
  | .e2 => 0
  | .e12 => 1
  | .e23 => 2
  | .e234 => 3
  | .e1234 => 4

theorem LatticeExampleGate.toFin_injective : Function.Injective LatticeExampleGate.toFin
  | .e2, .e2, _ => rfl
  | .e12, .e12, _ => rfl
  | .e23, .e23, _ => rfl
  | .e234, .e234, _ => rfl
  | .e1234, .e1234, _ => rfl

instance instFiniteLatticeExampleGate : Finite LatticeExampleGate :=
  Finite.intro {
    toFun := LatticeExampleGate.toFin
    invFun := fun i ↦
      if i.val = 0 then .e2
      else if i.val = 1 then .e12
      else if i.val = 2 then .e23
      else if i.val = 3 then .e234
      else .e1234
    left_inv := fun x ↦ by cases x <;> rfl
    right_inv := fun i ↦ by
      rcases i with ⟨_ | _ | _ | _ | _ | n, hn⟩
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · omega
  }

/-- Partial order on `LatticeExampleGate` matching `figures/lattice-example-L.tikz`. -/
def latticeExampleLE : LatticeExampleGate → LatticeExampleGate → Bool
  | .e2, _ => true
  | .e12, .e12 => true
  | .e12, .e1234 => true
  | .e23, .e23 => true
  | .e23, .e234 => true
  | .e23, .e1234 => true
  | .e234, .e234 => true
  | .e234, .e1234 => true
  | .e1234, .e1234 => true
  | _, _ => false

instance instPartialOrderLatticeExampleGate : PartialOrder LatticeExampleGate where
  le x y := latticeExampleLE x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide

/-- The 5-gate circuit `L_G` from `figures/lattice-example-L.tikz`. -/
def latticeExampleCircuit : Circuit (Fin 4) (Fin 3) where
  Carrier := LatticeExampleGate
  inputMap a :=
    if a.val = 0 then .e12 else if a.val = 1 then .e2 else if a.val = 2 then .e23 else .e234
  outputMap b :=
    if b.val = 0 then .e12 else if b.val = 1 then .e23 else .e234

instance instFiniteLatticeExampleCircuit : Finite latticeExampleCircuit :=
  instFiniteLatticeExampleGate

theorem latticeExample_connectivity :
    latticeExampleCircuit.connectivity = latticeExampleRelation := by
  ext a b
  change latticeExampleLE (latticeExampleCircuit.inputMap a)
    (latticeExampleCircuit.outputMap b) = true ↔ latticeExampleRelation a b
  rcases fin4_cases a with rfl | rfl | rfl | rfl <;>
    rcases fin3_cases b with rfl | rfl | rfl <;>
    dsimp [latticeExampleCircuit, latticeExampleRelation, latticeExampleLE] <;> decide

/-- The 5-gate circuit `latticeExampleCircuit` (`figures/lattice-example-L.tikz`) is
circuit-isomorphic to `conceptCircuit latticeExampleRelation`. -/
theorem latticeExampleIsoConceptCircuit :
    Nonempty (CircuitIso latticeExampleCircuit (conceptCircuit latticeExampleRelation)) := by
  let phi : LatticeExampleGate → Concept (Fin 4) (Fin 3) latticeExampleRelation
    | .e2 => Concept.ofObject latticeExampleRelation 1
    | .e12 => Concept.ofObject latticeExampleRelation 0
    | .e23 => Concept.ofObject latticeExampleRelation 2
    | .e234 => Concept.ofObject latticeExampleRelation 3
    | .e1234 => ⊤
  have hphi_extent : ∀ x : LatticeExampleGate, (phi x).extent = match x with
      | .e2 => ({1} : Set (Fin 4))
      | .e12 => {0, 1}
      | .e23 => {1, 2}
      | .e234 => {1, 2, 3}
      | .e1234 => Set.univ := by
    intro x
    cases x
    · change lowerPolar latticeExampleRelation (upperPolar latticeExampleRelation {1}) = {1}
      ext a
      simp only [mem_lowerPolar_iff, mem_upperPolar_iff, Set.mem_singleton_iff, forall_eq,
        latticeExampleRelation]
      rcases fin4_cases a with rfl | rfl | rfl | rfl
      · refine ⟨fun h ↦ absurd (h (b := 1) (Or.inr (Or.inl trivial))) (by decide),
          fun h ↦ absurd h (by decide)⟩
      · simp
      · refine ⟨fun h ↦ absurd (h (b := 0) (Or.inr (Or.inl trivial))) (by decide),
          fun h ↦ absurd h (by decide)⟩
      · refine ⟨fun h ↦ absurd (h (b := 0) (Or.inr (Or.inl trivial))) (by decide),
          fun h ↦ absurd h (by decide)⟩
    · change lowerPolar latticeExampleRelation (upperPolar latticeExampleRelation {0}) = {0, 1}
      ext a; rcases fin4_cases a with rfl | rfl | rfl | rfl <;>
        simp [lowerPolar, upperPolar, latticeExampleRelation]
    · change lowerPolar latticeExampleRelation (upperPolar latticeExampleRelation {2}) = {1, 2}
      ext a; rcases fin4_cases a with rfl | rfl | rfl | rfl <;>
        simp [lowerPolar, upperPolar, latticeExampleRelation]
    · change lowerPolar latticeExampleRelation (upperPolar latticeExampleRelation {3}) =
        {1, 2, 3}
      ext a; rcases fin4_cases a with rfl | rfl | rfl | rfl <;>
        simp [lowerPolar, upperPolar, latticeExampleRelation]
    · simp [phi]
  have hconcept_cases : ∀ c : Concept (Fin 4) (Fin 3) latticeExampleRelation,
      ∃ x : LatticeExampleGate, phi x = c := by
    intro c
    have h1 : (1 : Fin 4) ∈ c.extent := by
      rw [← c.lowerPolar_intent]
      intro j _; exact Or.inr (Or.inl rfl)
    have h_univ : (0 : Fin 4) ∈ c.extent → (2 : Fin 4) ∈ c.extent → c.extent = Set.univ := by
      intro h0 h2
      rw [eq_univ_iff_forall]
      intro a
      rw [← c.lowerPolar_intent]
      intro b hb
      have h0b := c.rel_extent_intent h0 hb
      have h2b := c.rel_extent_intent h2 hb
      rcases fin3_cases b with rfl | rfl | rfl <;> simp [latticeExampleRelation] at h0b h2b
    have h_two_of_three : (3 : Fin 4) ∈ c.extent → (2 : Fin 4) ∈ c.extent := by
      intro h3
      rw [← c.lowerPolar_intent]
      intro b hb
      have h3b := c.rel_extent_intent h3 hb
      rcases fin3_cases b with rfl | rfl | rfl <;> simp [latticeExampleRelation] at h3b ⊢
    by_cases h0 : (0 : Fin 4) ∈ c.extent <;> by_cases h2 : (2 : Fin 4) ∈ c.extent
    · exact ⟨.e1234, Concept.ext ((hphi_extent .e1234).trans (h_univ h0 h2).symm)⟩
    · refine ⟨.e12, Concept.ext ((hphi_extent .e12).trans ?_)⟩
      ext a
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases fin4_cases a with rfl | rfl | rfl | rfl
      · simp [h0]
      · simp [h1]
      · simp [h2]
      · refine ⟨fun h ↦ absurd h (by decide), fun h3 ↦ absurd (h_two_of_three h3) h2⟩
    · by_cases h3 : (3 : Fin 4) ∈ c.extent
      · refine ⟨.e234, Concept.ext ((hphi_extent .e234).trans ?_)⟩
        ext a; rcases fin4_cases a with rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3]
      · refine ⟨.e23, Concept.ext ((hphi_extent .e23).trans ?_)⟩
        ext a; rcases fin4_cases a with rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3]
    · refine ⟨.e2, Concept.ext ((hphi_extent .e2).trans ?_)⟩
      ext a
      simp only [Set.mem_singleton_iff]
      rcases fin4_cases a with rfl | rfl | rfl | rfl
      · simp [h0]
      · simp [h1]
      · simp [h2]
      · refine ⟨fun h ↦ absurd h (by decide), fun h3 ↦ absurd (h_two_of_three h3) h2⟩
  have hinj : Function.Injective phi := by
    intro x y hxy
    have he : ∀ a : Fin 4, a ∈ (phi x).extent ↔ a ∈ (phi y).extent := fun a ↦ by
      rw [congrArg Concept.extent hxy]
    have h0 := he 0; rw [hphi_extent x, hphi_extent y] at h0
    have h2 := he 2; rw [hphi_extent x, hphi_extent y] at h2
    have h3 := he 3; rw [hphi_extent x, hphi_extent y] at h3
    cases x <;> cases y <;> simp at h0 h2 h3 ⊢
  have hrefl : ∀ x y : LatticeExampleGate, phi x ≤ phi y ↔ x ≤ y := by
    intro x y
    rw [← Concept.extent_subset_extent_iff, hphi_extent x, hphi_extent y]
    refine ⟨fun h ↦ ?_, fun h a ha ↦ ?_⟩
    · have h0 : (0 : Fin 4) ∈ _ → (0 : Fin 4) ∈ _ := fun hx ↦ h hx
      have h1 : (1 : Fin 4) ∈ _ → (1 : Fin 4) ∈ _ := fun hx ↦ h hx
      have h2 : (2 : Fin 4) ∈ _ → (2 : Fin 4) ∈ _ := fun hx ↦ h hx
      have h3 : (3 : Fin 4) ∈ _ → (3 : Fin 4) ∈ _ := fun hx ↦ h hx
      cases x <;> cases y <;> simp [latticeExampleLE, LE.le] at h0 h1 h2 h3 ⊢
    · rcases fin4_cases a with rfl | rfl | rfl | rfl <;> cases x <;> cases y <;>
        simp [latticeExampleLE, LE.le] at h ha ⊢
  have hinp : ∀ a : Fin 4,
      phi (latticeExampleCircuit.inputMap a) =
        (conceptCircuit latticeExampleRelation).inputMap a := by
    intro a; rcases fin4_cases a with rfl | rfl | rfl | rfl <;> rfl
  have hout : ∀ b : Fin 3,
      phi (latticeExampleCircuit.outputMap b) =
        (conceptCircuit latticeExampleRelation).outputMap b := by
    intro b
    apply Concept.ext
    rcases fin3_cases b with rfl | rfl | rfl
    · change (phi .e12).extent = lowerPolar latticeExampleRelation {0}
      rw [hphi_extent .e12]
      ext a; rcases fin4_cases a with rfl | rfl | rfl | rfl <;>
        simp [lowerPolar, latticeExampleRelation]
    · change (phi .e23).extent = lowerPolar latticeExampleRelation {1}
      rw [hphi_extent .e23]
      ext a; rcases fin4_cases a with rfl | rfl | rfl | rfl <;>
        simp [lowerPolar, latticeExampleRelation]
    · change (phi .e234).extent = lowerPolar latticeExampleRelation {2}
      rw [hphi_extent .e234]
      ext a; rcases fin4_cases a with rfl | rfl | rfl | rfl <;>
        simp [lowerPolar, latticeExampleRelation]
  let eqv := Equiv.ofBijective phi ⟨hinj, hconcept_cases⟩
  have heqv_apply : ∀ c : Concept (Fin 4) (Fin 3) latticeExampleRelation, phi (eqv.symm c) = c :=
    fun c ↦ eqv.apply_symm_apply c
  let f : CircuitHom latticeExampleCircuit (conceptCircuit latticeExampleRelation) :=
    { toFun := phi
      monotone' _ _ h := (hrefl _ _).2 h
      map_input' a := le_of_eq (hinp a).symm
      map_output' b := le_of_eq (hout b) }
  let g : CircuitHom (conceptCircuit latticeExampleRelation) latticeExampleCircuit :=
    { toFun := eqv.symm
      monotone' c₁ c₂ h := (hrefl _ _).1 (by
        rwa [heqv_apply c₁, heqv_apply c₂])
      map_input' a := (hrefl _ _).1 (by
        dsimp [conceptCircuit]
        rw [hinp a, heqv_apply]
        exact le_rfl)
      map_output' b := (hrefl _ _).1 (by
        dsimp [conceptCircuit]
        rw [hout b, heqv_apply]
        exact le_rfl) }
  exact ⟨⟨f, g, eqv.left_inv, eqv.right_inv⟩⟩

end Examples

end Papers.arxiv_2507_05428
