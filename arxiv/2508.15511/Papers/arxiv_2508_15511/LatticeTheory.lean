module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Mata, "Infinite convex geometries with
   lower semi-modularity and join semi-distributivity", arXiv:2508.15511,
   https://arxiv.org/abs/2508.15511. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Algebra.Lattice
public import PaperLib.ModelTheory.LinearOrder.AtomicDNF
public import PaperLib.Order.Lattice.IteratedOrdinalSum
public import Papers.arxiv_2508_15511.ConvexGeometry
public import Papers.arxiv_2508_15511.ModelTheory

import PaperLib.ModelTheory.Semantics.Diagram.LosTarski
import Mathlib.Tactic.FinCases

/-!
# First-Order Lattice Axioms, Prenex `(LSM')`, Non-Universality, and Chain Preservation

Formalizes the first-order lattice axiomatization of finite convex geometries and its
union-of-chains preservation from Adam Mata, *"Infinite convex geometries with lower
semi-modularity and join semi-distributivity"* (`arXiv:2508.15511`), inside
`namespace Papers.arxiv_2508_15511` with standard Lean axioms.

## Main declarations

- `PaperLatticeAxiom`, `paperLatticeTheory`, `models_paperLatticeTheory_iff_models_lattice`:
  axioms `(1)–(8)` and equivalence with `FirstOrder.Language.Theory.lattice`.
- `jsdSentence`, `realize_jsdSentence_iff`: `(JSD)` and equivalence with `IsJoinSemidistributive`.
- `realize_alpha_le_iff`, `covByBdFormula`, `realize_covByBdFormula_iff`: order `(α)` and covering
  `(β)` formulas.
- `lsmSentence`, `lsmMatrix`, `lsmPrenexSentence`, `realize_lsmPrenexSentence_iff_lsmSentence`,
  `isForallExists_lsmPrenexSentence`: `(LSM)` and its `∀∃` (`Π₂`) prenex form `(LSM')`.
- `convexGeometryLatticeTheory`, `models_convexGeometryLatticeTheory_iff`,
  `finite_nontrivial_models_convexGeometryLatticeTheory_iff`: combined theory and finite
  representation bridge.
- `lsmNaiveUniversalSentence`, `fin3_not_models_lsmNaiveUniversalSentence`, `pentagonHostGeom`,
  `pentagonEmbedding`, `not_isLowerModularLattice_pentagonN5`,
  `not_exists_isUniversal_convexGeometryLatticeTheory`: errata counterexamples.
- `directLimit_models_convexGeometryLatticeTheory`, `directLimit_lattice_jsd_lsm`,
  `iSup_chain_models_convexGeometryLatticeTheory`, `iSup_chain_lattice_jsd_lsm`: closure under
  directed limits and chain unions.

## Source correspondence

In `Infinite-convex-geometries-with-lower-semi-modularity-and-join-semi-distributivity.tex`
(`arXiv:2508.15511`):
- Section 4 (`\label{defining_section}`, lines 204–251): `PaperLatticeAxiom`,
  `paperLatticeTheory`, `jsdSentence`, `realize_alpha_le_iff`, `covByBdFormula`, `lsmSentence`,
  `lsmMatrix`, `lsmPrenexSentence`, `convexGeometryLatticeTheory`.
- Section 7 (lines 411–419): `directLimit_models_convexGeometryLatticeTheory`,
  `iSup_chain_models_convexGeometryLatticeTheory`.

## Formalization Notes

- Section 4 (line 245) claims a universal prenex form `∀ x ∀ y ∀ z ∀ r, Φ`
  (`lsmNaiveUniversalSentence`), refuted on `Fin 3` (`fin3_not_models_lsmNaiveUniversalSentence`).
- Section 4 (lines 224, 250) concludes the class is defined by universal formulas;
  `not_exists_isUniversal_convexGeometryLatticeTheory` refutes equivalence to any universal theory
  via `pentagonEmbedding : PentagonN5 ↪[Language.lattice] pentagonHostGeom.ClosedSet`.
-/

public section

namespace Papers.arxiv_2508_15511

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula FirstOrder.Lattice

/-! ### 1. Paper Lattice Axioms (1)–(8) -/

/-- Index type for the eight equational lattice axioms `(1)–(8)`. -/
inductive PaperLatticeAxiom : Type
  /-- `(1) ∀ x, x ⊔ x = x`. -/
  | supIdem
  /-- `(2) ∀ x, x ⊓ x = x`. -/
  | infIdem
  /-- `(3) ∀ x ∀ y, x ⊔ y = y ⊔ x`. -/
  | supComm
  /-- `(4) ∀ x ∀ y, x ⊓ y = y ⊓ x`. -/
  | infComm
  /-- `(6) ∀ x ∀ y, (x ⊓ y) ⊔ y = y`. -/
  | supInfSelf
  /-- `(5) ∀ x ∀ y, (x ⊔ y) ⊓ y = y`. -/
  | infSupSelf
  /-- `(7) ∀ x ∀ y ∀ z, (x ⊔ y) ⊔ z = x ⊔ (y ⊔ z)`. -/
  | supAssoc
  /-- `(8) ∀ x ∀ y ∀ z, (x ⊓ y) ⊓ z = x ⊓ (y ⊓ z)`. -/
  | infAssoc
  deriving DecidableEq

/-- Finite enumeration of `PaperLatticeAxiom`. -/
instance PaperLatticeAxiom.instFintype : Fintype PaperLatticeAxiom where
  elems := {.supIdem, .infIdem, .supComm, .infComm, .supInfSelf,
    .infSupSelf, .supAssoc, .infAssoc}
  complete := fun ax ↦ by cases ax <;> decide

/-- Universal `Language.lattice`-sentence corresponding to each `PaperLatticeAxiom`. -/
def PaperLatticeAxiom.toSentence : PaperLatticeAxiom → Language.lattice.Sentence
  | .supIdem => ∀' ((&0 ⊔ &0 : Language.lattice.Term (Empty ⊕ Fin 1)) =' &0)
  | .infIdem => ∀' ((&0 ⊓ &0 : Language.lattice.Term (Empty ⊕ Fin 1)) =' &0)
  | .supComm => ∀' ∀' ((&0 ⊔ &1 : Language.lattice.Term (Empty ⊕ Fin 2)) =' (&1 ⊔ &0))
  | .infComm => ∀' ∀' ((&0 ⊓ &1 : Language.lattice.Term (Empty ⊕ Fin 2)) =' (&1 ⊓ &0))
  | .supInfSelf => ∀' ∀' (((&0 ⊓ &1 : Language.lattice.Term (Empty ⊕ Fin 2)) ⊔ &1) =' &1)
  | .infSupSelf => ∀' ∀' (((&0 ⊔ &1 : Language.lattice.Term (Empty ⊕ Fin 2)) ⊓ &1) =' &1)
  | .supAssoc => ∀' ∀' ∀'
      (((&0 ⊔ &1 : Language.lattice.Term (Empty ⊕ Fin 3)) ⊔ &2) =' (&0 ⊔ (&1 ⊔ &2)))
  | .infAssoc => ∀' ∀' ∀'
      (((&0 ⊓ &1 : Language.lattice.Term (Empty ⊕ Fin 3)) ⊓ &2) =' (&0 ⊓ (&1 ⊓ &2)))

/-- Definitional unfolding of `PaperLatticeAxiom.toSentence`. -/
theorem PaperLatticeAxiom.toSentence_def (ax : PaperLatticeAxiom) :
    ax.toSentence = match ax with
      | .supIdem => ∀' ((&0 ⊔ &0 : Language.lattice.Term (Empty ⊕ Fin 1)) =' &0)
      | .infIdem => ∀' ((&0 ⊓ &0 : Language.lattice.Term (Empty ⊕ Fin 1)) =' &0)
      | .supComm => ∀' ∀' ((&0 ⊔ &1 : Language.lattice.Term (Empty ⊕ Fin 2)) =' (&1 ⊔ &0))
      | .infComm => ∀' ∀' ((&0 ⊓ &1 : Language.lattice.Term (Empty ⊕ Fin 2)) =' (&1 ⊓ &0))
      | .supInfSelf => ∀' ∀' (((&0 ⊓ &1 : Language.lattice.Term (Empty ⊕ Fin 2)) ⊔ &1) =' &1)
      | .infSupSelf => ∀' ∀' (((&0 ⊔ &1 : Language.lattice.Term (Empty ⊕ Fin 2)) ⊓ &1) =' &1)
      | .supAssoc => ∀' ∀' ∀'
          (((&0 ⊔ &1 : Language.lattice.Term (Empty ⊕ Fin 3)) ⊔ &2) =' (&0 ⊔ (&1 ⊔ &2)))
      | .infAssoc => ∀' ∀' ∀'
          (((&0 ⊓ &1 : Language.lattice.Term (Empty ⊕ Fin 3)) ⊓ &2) =' (&0 ⊓ (&1 ⊓ &2))) := by
  cases ax <;> rfl

/-- Algebraic law on `L` corresponding to each `PaperLatticeAxiom`. -/
def PaperLatticeAxiom.toProp (L : Type*) [Max L] [Min L] : PaperLatticeAxiom → Prop
  | .supIdem => ∀ a : L, a ⊔ a = a
  | .infIdem => ∀ a : L, a ⊓ a = a
  | .supComm => ∀ a b : L, a ⊔ b = b ⊔ a
  | .infComm => ∀ a b : L, a ⊓ b = b ⊓ a
  | .supInfSelf => ∀ a b : L, (a ⊓ b) ⊔ b = b
  | .infSupSelf => ∀ a b : L, (a ⊔ b) ⊓ b = b
  | .supAssoc => ∀ a b c : L, (a ⊔ b) ⊔ c = a ⊔ (b ⊔ c)
  | .infAssoc => ∀ a b c : L, (a ⊓ b) ⊓ c = a ⊓ (b ⊓ c)

/-- Definitional unfolding of `PaperLatticeAxiom.toProp`. -/
theorem PaperLatticeAxiom.toProp_def (L : Type*) [Max L] [Min L] (ax : PaperLatticeAxiom) :
    ax.toProp L = match ax with
      | .supIdem => ∀ a : L, a ⊔ a = a
      | .infIdem => ∀ a : L, a ⊓ a = a
      | .supComm => ∀ a b : L, a ⊔ b = b ⊔ a
      | .infComm => ∀ a b : L, a ⊓ b = b ⊓ a
      | .supInfSelf => ∀ a b : L, (a ⊓ b) ⊔ b = b
      | .infSupSelf => ∀ a b : L, (a ⊔ b) ⊓ b = b
      | .supAssoc => ∀ a b c : L, (a ⊔ b) ⊔ c = a ⊔ (b ⊔ c)
      | .infAssoc => ∀ a b c : L, (a ⊓ b) ⊓ c = a ⊓ (b ⊓ c) := by
  cases ax <;> rfl

/-- In a compatible structure `L`, `ax.toSentence` holds iff `ax.toProp L` holds. -/
@[simp, grind =]
theorem PaperLatticeAxiom.realize_toSentence_iff_toProp {L : Type*} [Max L] [Min L]
    [CompatibleLattice L] (ax : PaperLatticeAxiom) : L ⊨ ax.toSentence ↔ ax.toProp L := by
  cases ax <;> simp [toSentence, toProp, Sentence.Realize, Formula.Realize, Fin.snoc]

/-- Every paper lattice axiom sentence is universal (`IsUniversal`). -/
theorem PaperLatticeAxiom.isUniversal_toSentence (ax : PaperLatticeAxiom) :
    ax.toSentence.IsUniversal := by
  cases ax <;> first
    | exact (IsAtomic.equal _ _).isUniversal.all.all.all
    | exact (IsAtomic.equal _ _).isUniversal.all.all
    | exact (IsAtomic.equal _ _).isUniversal.all

/-- The first-order theory consisting of the eight paper lattice axioms `(1)–(8)`. -/
def paperLatticeTheory : Language.lattice.Theory := Set.range PaperLatticeAxiom.toSentence

/-- Definitional unfolding of `paperLatticeTheory`. -/
theorem paperLatticeTheory_def :
    paperLatticeTheory = Set.range PaperLatticeAxiom.toSentence := by rfl

/-- Membership characterization for `paperLatticeTheory`. -/
@[grind =]
theorem mem_paperLatticeTheory_iff {σ : Language.lattice.Sentence} :
    σ ∈ paperLatticeTheory ↔ ∃ ax : PaperLatticeAxiom, ax.toSentence = σ := by exact Iff.rfl

/-- `paperLatticeTheory` is a universal (`Π₁`) first-order theory. -/
instance isUniversal_paperLatticeTheory : paperLatticeTheory.IsUniversal :=
  ⟨by rintro _ ⟨ax, rfl⟩; exact ax.isUniversal_toSentence⟩

/-- `paperLatticeTheory` is a `∀∃` (`Π₂`) first-order theory. -/
theorem isForallExistsTheory_paperLatticeTheory : IsForallExistsTheory paperLatticeTheory :=
  isForallExistsTheory_of_isUniversal paperLatticeTheory

/-- Semantic characterization of `paperLatticeTheory` on any compatible `[Max M] [Min M]`. -/
theorem models_paperLatticeTheory_iff_toProp {M : Type*} [Max M] [Min M] [CompatibleLattice M] :
    M ⊨ paperLatticeTheory ↔ ∀ ax : PaperLatticeAxiom, ax.toProp M := by
  rw [Theory.model_iff]
  exact ⟨fun h ax ↦ (ax.realize_toSentence_iff_toProp).mp (h _ ⟨ax, rfl⟩),
    fun h _ ⟨ax, hax⟩ ↦ hax ▸ (ax.realize_toSentence_iff_toProp).mpr (h ax)⟩

/-- On any compatible `[Max M] [Min M]`, `paperLatticeTheory` has the same models as
`Theory.lattice`. -/
theorem models_paperLatticeTheory_iff_models_lattice_of_compatible {M : Type*} [Max M] [Min M]
    [CompatibleLattice M] : M ⊨ paperLatticeTheory ↔ M ⊨ Theory.lattice := by
  rw [models_paperLatticeTheory_iff_toProp, models_lattice_iff]
  refine ⟨fun h ↦ ⟨h .supComm, h .supAssoc, h .infComm, h .infAssoc, fun a b ↦ ?_,
      fun a b ↦ ?_⟩, fun ⟨h1, h2, h3, h4, h5, h6⟩ ax ↦ ?_⟩
  · rw [h .supComm, h .infComm, h .supInfSelf]
  · rw [h .infComm, h .supComm, h .infSupSelf]
  · cases ax with
    | supIdem => exact fun a ↦ (congrArg (a ⊔ ·) (h6 a a).symm).trans (h5 a (a ⊔ a))
    | infIdem => exact fun a ↦ (congrArg (a ⊓ ·) (h5 a a).symm).trans (h6 a (a ⊓ a))
    | supComm => exact h1 | infComm => exact h3
    | supInfSelf => exact fun a b ↦ by rw [h1, h3, h5]
    | infSupSelf => exact fun a b ↦ by rw [h3, h1, h6]
    | supAssoc => exact h2 | infAssoc => exact h4

/-- On any `Language.lattice`-structure `M`, `paperLatticeTheory` has the same models as
`FirstOrder.Language.Theory.lattice`. -/
theorem models_paperLatticeTheory_iff_models_lattice (M : Type*) [Language.lattice.Structure M] :
    M ⊨ paperLatticeTheory ↔ M ⊨ Theory.lattice := by
  let _ := supOfLatticeStructure M
  let _ := infOfLatticeStructure M
  let _ := compatibleLatticeOfLatticeStructure M
  exact models_paperLatticeTheory_iff_models_lattice_of_compatible

/-! ### 2. Join-Semidistributivity `(JSD)` -/

/-- First-order sentence expressing join-semidistributivity `(JSD)`. -/
def jsdSentence : Language.lattice.Sentence :=
  ∀' ∀' ∀' ((((&0 ⊔ &1 : Language.lattice.Term (Empty ⊕ Fin 3)) =' (&0 ⊔ &2)) ⟹
    ((&0 ⊔ (&1 ⊓ &2)) =' ((&0 ⊔ &1) ⊓ (&0 ⊔ &2)))))

/-- Definitional unfolding of `jsdSentence`. -/
theorem jsdSentence_def :
    jsdSentence =
      ∀' ∀' ∀' ((((&0 ⊔ &1 : Language.lattice.Term (Empty ⊕ Fin 3)) =' (&0 ⊔ &2)) ⟹
        ((&0 ⊔ (&1 ⊓ &2)) =' ((&0 ⊔ &1) ⊓ (&0 ⊔ &2))))) := by rfl

/-- `jsdSentence` is universal (`IsUniversal`). -/
theorem isUniversal_jsdSentence : jsdSentence.IsUniversal :=
  (((IsAtomic.equal _ _).isQF).imp ((IsAtomic.equal _ _).isQF)).isUniversal.all.all.all

/-- `jsdSentence` is a `∀∃` (`Π₂`) sentence. -/
theorem isForallExists_jsdSentence : IsForallExists jsdSentence :=
  isForallExists_of_isUniversal isUniversal_jsdSentence

/-- In any compatible lattice `L`, `L ⊨ jsdSentence` iff `IsJoinSemidistributive L`. -/
@[simp, grind =]
theorem realize_jsdSentence_iff {L : Type*} [_root_.Lattice L] [CompatibleLattice L] :
    L ⊨ jsdSentence ↔ IsJoinSemidistributive L := by
  simp [jsdSentence_def, Sentence.Realize, Formula.Realize, isJoinSemidistributive_iff, Fin.snoc]

/-! ### 3. Order `(α)` and Covering `(β)` Formulas -/

/-- Realization of `(α)` (`leBdFormula s t`) matches `≤` in any compatible lattice `L`. -/
theorem realize_alpha_le_iff {L : Type*} [_root_.Lattice L] [CompatibleLattice L]
    {α : Type*} {n : ℕ} (s t : Language.lattice.Term (α ⊕ Fin n)) (v : α → L)
    (xs : Fin n → L) :
    (leBdFormula s t).Realize v xs ↔ s.realize (Sum.elim v xs) ≤ t.realize (Sum.elim v xs) :=
  realize_leBdFormula s t v xs

/-- First-order bounded formula `(β)` expressing covering `s ⋖ t`. -/
def covByBdFormula {α : Type*} {n : ℕ} (s t : Language.lattice.Term (α ⊕ Fin n)) :
    Language.lattice.BoundedFormula α n :=
  ∼(s =' t) ⊓ leBdFormula s t ⊓
    ∀' ((leBdFormula s.liftSucc Term.lastVar ⊓ leBdFormula Term.lastVar t.liftSucc) ⟹
      (Term.lastVar =' s.liftSucc ⊔ t.liftSucc =' Term.lastVar))

/-- Definitional unfolding of `covByBdFormula`. -/
theorem covByBdFormula_def {α : Type*} {n : ℕ} (s t : Language.lattice.Term (α ⊕ Fin n)) :
    covByBdFormula s t =
      ∼(s =' t) ⊓ leBdFormula s t ⊓
        ∀' ((leBdFormula s.liftSucc Term.lastVar ⊓ leBdFormula Term.lastVar t.liftSucc) ⟹
          (Term.lastVar =' s.liftSucc ⊔ t.liftSucc =' Term.lastVar)) := by rfl

private lemma realize_leBdFormula_ops {L : Type*} [Max L] [Min L] [CompatibleLattice L]
    {α : Type*} {m : ℕ} (u₁ u₂ : Language.lattice.Term (α ⊕ Fin m)) (v : α → L)
    (w : Fin m → L) :
    (leBdFormula u₁ u₂).Realize v w ↔
      u₁.realize (Sum.elim v w) ⊔ u₂.realize (Sum.elim v w) = u₂.realize (Sum.elim v w) :=
  (BoundedFormula.realize_bdEqual (u₁ ⊔ u₂) u₂).trans (by rw [FirstOrder.Lattice.realize_sup])

private lemma realize_covByBdFormula_ops {L : Type*} [Max L] [Min L] [CompatibleLattice L]
    {α : Type*} {n : ℕ} (s t : Language.lattice.Term (α ⊕ Fin n)) (v : α → L)
    (xs : Fin n → L) :
    (covByBdFormula s t).Realize v xs ↔
      let a := s.realize (Sum.elim v xs)
      let b := t.realize (Sum.elim v xs)
      a ≠ b ∧ a ⊔ b = b ∧ ∀ z : L, (a ⊔ z = z ∧ z ⊔ b = b) → (z = a ∨ b = z) := by
  rw [covByBdFormula_def]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_bdEqual, realize_leBdFormula_ops, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_sup, Term.realize_liftSucc,
    Term.realize_var, Sum.elim_inr, Fin.snoc_last, and_assoc]

/-- Realization of `covByBdFormula s t` coincides with `⋖` in any compatible lattice `L`. -/
@[simp, grind =]
theorem realize_covByBdFormula_iff {L : Type*} [_root_.Lattice L] [CompatibleLattice L]
    {α : Type*} {n : ℕ} (s t : Language.lattice.Term (α ⊕ Fin n)) (v : α → L)
    (xs : Fin n → L) :
    (covByBdFormula s t).Realize v xs ↔
      s.realize (Sum.elim v xs) ⋖ t.realize (Sum.elim v xs) := by
  rw [realize_covByBdFormula_ops]; simp only [sup_eq_right]
  refine ⟨fun ⟨hne, hle, hbtw⟩ ↦ ⟨lt_of_le_of_ne hle hne, fun c hac hcb ↦ ?_⟩,
    fun hcov ↦ ⟨hcov.ne, hcov.le, fun c ⟨hac, hcb⟩ ↦ (hcov.eq_or_eq hac hcb).imp id Eq.symm⟩⟩
  rcases hbtw c ⟨hac.le, hcb.le⟩ with rfl | rfl <;> exact lt_irrefl _ ‹_›

/-! ### 4. Lower Semimodularity `(LSM)` and `∀∃` Prenex Form `(LSM')` -/

/-- First-order sentence expressing lower semimodularity `(LSM)` via `covByBdFormula`. -/
def lsmSentence : Language.lattice.Sentence :=
  ∀' ∀' (covByBdFormula (&0 : Language.lattice.Term (Empty ⊕ Fin 2)) (&0 ⊔ &1) ⟹
    covByBdFormula (&0 ⊓ &1) &1)

/-- Definitional unfolding of `lsmSentence`. -/
theorem lsmSentence_def :
    lsmSentence =
      ∀' ∀' (covByBdFormula (&0 : Language.lattice.Term (Empty ⊕ Fin 2)) (&0 ⊔ &1) ⟹
        covByBdFormula (&0 ⊓ &1) &1) := by rfl

/-- In any compatible lattice `L`, `L ⊨ lsmSentence` iff `IsLowerModularLattice L`. -/
@[simp, grind =]
theorem realize_lsmSentence_iff {L : Type*} [_root_.Lattice L] [CompatibleLattice L] :
    L ⊨ lsmSentence ↔ IsLowerModularLattice L := by
  rw [lsmSentence_def, Sentence.Realize, Formula.Realize]
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_covByBdFormula_iff,
    FirstOrder.Lattice.realize_sup, FirstOrder.Lattice.realize_inf]
  refine ⟨fun h ↦ ⟨fun {a b} hcov ↦ ?_⟩, fun h a b hcov ↦ ?_⟩
  · simpa [Fin.snoc] using h a b (by simpa [Fin.snoc] using hcov)
  · simpa [Fin.snoc] using h.inf_covBy_of_covBy_sup (by simpa [Fin.snoc] using hcov)

/-- Quantifier-free matrix `Φ(x, y, r, z)` for `(LSM')` (`&0=x, &1=y, &2=r, &3=z`). -/
def lsmMatrix : Language.lattice.BoundedFormula Empty 4 :=
  (∼((&0 : Language.lattice.Term (Empty ⊕ Fin 4)) =' (&0 ⊔ &1)) ⊓ leBdFormula &0 (&0 ⊔ &1) ⊓
      ((leBdFormula &0 &3 ⊓ leBdFormula &3 (&0 ⊔ &1)) ⟹ (&3 =' &0 ⊔ (&0 ⊔ &1) =' &3))) ⟹
    (∼((&0 ⊓ &1 : Language.lattice.Term (Empty ⊕ Fin 4)) =' &1) ⊓ leBdFormula (&0 ⊓ &1) &1 ⊓
      ((leBdFormula (&0 ⊓ &1) &2 ⊓ leBdFormula &2 &1) ⟹ (&2 =' (&0 ⊓ &1) ⊔ &1 =' &2)))

/-- Definitional unfolding of `lsmMatrix`. -/
theorem lsmMatrix_def :
    lsmMatrix =
      ((∼((&0 : Language.lattice.Term (Empty ⊕ Fin 4)) =' (&0 ⊔ &1)) ⊓
          leBdFormula &0 (&0 ⊔ &1) ⊓
          ((leBdFormula &0 &3 ⊓ leBdFormula &3 (&0 ⊔ &1)) ⟹
            (&3 =' &0 ⊔ (&0 ⊔ &1) =' &3))) ⟹
        (∼((&0 ⊓ &1 : Language.lattice.Term (Empty ⊕ Fin 4)) =' &1) ⊓
          leBdFormula (&0 ⊓ &1) &1 ⊓
          ((leBdFormula (&0 ⊓ &1) &2 ⊓ leBdFormula &2 &1) ⟹
            (&2 =' (&0 ⊓ &1) ⊔ &1 =' &2)))) := by rfl

/-- Corrected `∀∃` (`Π₂`) prenex sentence `(LSM')`: `∀ x ∀ y ∀ r ∃ z, Φ(x, y, r, z)`. -/
def lsmPrenexSentence : Language.lattice.Sentence := ∀' ∀' ∀' ∃' lsmMatrix

/-- Definitional unfolding of `lsmPrenexSentence`. -/
theorem lsmPrenexSentence_def : lsmPrenexSentence = ∀' ∀' ∀' ∃' lsmMatrix := by rfl

/-- `lsmMatrix` is quantifier-free (`IsQF`). -/
theorem isQF_lsmMatrix : lsmMatrix.IsQF := by
  have h : ∀ {s t : Language.lattice.Term (Empty ⊕ Fin 4)}, (s =' t).IsQF :=
    fun {_ _} ↦ (IsAtomic.equal _ _).isQF
  exact ((h.not.inf h).inf ((h.inf h).imp (h.sup h))).imp
    ((h.not.inf h).inf ((h.inf h).imp (h.sup h)))

/-- `lsmPrenexSentence` is a `∀∃` (`Π₂`) sentence. -/
theorem isForallExists_lsmPrenexSentence : IsForallExists lsmPrenexSentence :=
  (IsForallExists.of_isExistential isQF_lsmMatrix.isExistential.ex).all.all.all

private lemma realize_lsmMatrix_ops {L : Type*} [Max L] [Min L] [CompatibleLattice L]
    (x y r z : L) :
    lsmMatrix.Realize default (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc default x) y) r) z) ↔
      ((x ≠ x ⊔ y ∧ x ⊔ (x ⊔ y) = x ⊔ y ∧
        ((x ⊔ z = z ∧ z ⊔ (x ⊔ y) = x ⊔ y) → (z = x ∨ x ⊔ y = z))) →
      (x ⊓ y ≠ y ∧ (x ⊓ y) ⊔ y = y ∧
        (((x ⊓ y) ⊔ r = r ∧ r ⊔ y = y) → (r = x ⊓ y ∨ y = r)))) := by
  rw [lsmMatrix_def]
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_bdEqual, realize_leBdFormula_ops, BoundedFormula.realize_sup,
    FirstOrder.Lattice.realize_sup, FirstOrder.Lattice.realize_inf, and_assoc]
  simp [Fin.snoc]

private lemma realize_lsmMatrix_lattice_iff {L : Type*} [_root_.Lattice L] [CompatibleLattice L]
    (x y r z : L) :
    lsmMatrix.Realize default (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc default x) y) r) z) ↔
      ((x ≠ x ⊔ y ∧ x ≤ x ⊔ y ∧ ((x ≤ z ∧ z ≤ x ⊔ y) → (z = x ∨ x ⊔ y = z))) →
        (x ⊓ y ≠ y ∧ x ⊓ y ≤ y ∧ ((x ⊓ y ≤ r ∧ r ≤ y) → (r = x ⊓ y ∨ y = r)))) := by
  simpa [sup_eq_right] using realize_lsmMatrix_ops x y r z

/-- Semantic equivalence between `lsmPrenexSentence` (`(LSM')`) and `lsmSentence` (`(LSM)`). -/
theorem realize_lsmPrenexSentence_iff_lsmSentence (L : Type*) [Language.lattice.Structure L] :
    L ⊨ lsmPrenexSentence ↔ L ⊨ lsmSentence := by
  classical
  let _ := supOfLatticeStructure L
  let _ := infOfLatticeStructure L
  let _ := compatibleLatticeOfLatticeStructure L
  rw [lsmPrenexSentence_def, lsmSentence_def, Sentence.Realize, Formula.Realize, Sentence.Realize,
    Formula.Realize]
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_imp,
    realize_covByBdFormula_ops, FirstOrder.Lattice.realize_sup, FirstOrder.Lattice.realize_inf]
  refine forall_congr' fun x ↦ forall_congr' fun y ↦ ?_
  have h0 : (&0 : Language.lattice.Term (Empty ⊕ Fin 2)).realize
      (Sum.elim default (Fin.snoc (Fin.snoc default x) y)) = x := by simp [Fin.snoc]
  have h1 : (&1 : Language.lattice.Term (Empty ⊕ Fin 2)).realize
      (Sum.elim default (Fin.snoc (Fin.snoc default x) y)) = y := by simp [Fin.snoc]
  simp_rw [realize_lsmMatrix_ops, h0, h1]
  refine ⟨fun h ⟨hne, hle, hz⟩ ↦ ?_, fun h r ↦ ?_⟩
  · obtain ⟨z₀, hz₀⟩ := h x
    obtain ⟨hc1, hc2, _⟩ := hz₀ ⟨hne, hle, hz z₀⟩
    refine ⟨hc1, hc2, fun r hr ↦ ?_⟩
    obtain ⟨z, hz'⟩ := h r
    exact (hz' ⟨hne, hle, hz z⟩).2.2 hr
  · by_cases hz : ∀ z : L, (x ⊔ z = z ∧ z ⊔ (x ⊔ y) = x ⊔ y) → (z = x ∨ x ⊔ y = z)
    · exact ⟨x, fun ⟨hne, hle, _⟩ ↦
        let ⟨hc1, hc2, hc3⟩ := h ⟨hne, hle, hz⟩; ⟨hc1, hc2, hc3 r⟩⟩
    · push Not at hz
      obtain ⟨z, hnz⟩ := hz
      exact ⟨z, fun ⟨_, _, hzp⟩ ↦ False.elim ((hzp hnz.1).elim hnz.2.1 hnz.2.2)⟩

/-- In any compatible lattice `L`, `L ⊨ lsmPrenexSentence` iff `IsLowerModularLattice L`. -/
@[simp, grind =]
theorem realize_lsmPrenexSentence_iff {L : Type*} [_root_.Lattice L] [CompatibleLattice L] :
    L ⊨ lsmPrenexSentence ↔ IsLowerModularLattice L :=
  (realize_lsmPrenexSentence_iff_lsmSentence L).trans realize_lsmSentence_iff

/-! ### 5. Convex-Geometry Lattice Theory and Finite Representation Bridge -/

/-- First-order `∀∃` (`Π₂`) lattice theory of convex geometries. -/
def convexGeometryLatticeTheory : Language.lattice.Theory :=
  paperLatticeTheory ∪ {jsdSentence, lsmPrenexSentence}

/-- Definitional unfolding of `convexGeometryLatticeTheory`. -/
theorem convexGeometryLatticeTheory_def :
    convexGeometryLatticeTheory = paperLatticeTheory ∪ {jsdSentence, lsmPrenexSentence} := by rfl

/-- Membership characterization for `convexGeometryLatticeTheory`. -/
@[simp, grind =]
theorem mem_convexGeometryLatticeTheory_iff {σ : Language.lattice.Sentence} :
    σ ∈ convexGeometryLatticeTheory ↔
      σ ∈ paperLatticeTheory ∨ σ = jsdSentence ∨ σ = lsmPrenexSentence := by
  rw [convexGeometryLatticeTheory_def, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- `convexGeometryLatticeTheory` is a `∀∃` (`Π₂`) theory. -/
theorem isForallExistsTheory_convexGeometryLatticeTheory :
    IsForallExistsTheory convexGeometryLatticeTheory := by
  rintro σ hσ
  rcases mem_convexGeometryLatticeTheory_iff.mp hσ with hP | rfl | rfl
  · exact isForallExistsTheory_paperLatticeTheory hP
  · exact isForallExists_jsdSentence
  · exact isForallExists_lsmPrenexSentence

/-- Semantic characterization of `convexGeometryLatticeTheory` on any compatible lattice `L`. -/
theorem models_convexGeometryLatticeTheory_iff_of_lattice (L : Type*) [_root_.Lattice L]
    [CompatibleLattice L] :
    L ⊨ convexGeometryLatticeTheory ↔ IsJoinSemidistributive L ∧ IsLowerModularLattice L := by
  rw [convexGeometryLatticeTheory_def, Theory.model_union_iff,
    models_paperLatticeTheory_iff_models_lattice_of_compatible, Theory.model_insert_iff,
    Theory.model_singleton_iff, realize_jsdSentence_iff, realize_lsmPrenexSentence_iff]
  exact ⟨fun ⟨_, hJSD, hLSM⟩ ↦ ⟨hJSD, hLSM⟩, fun ⟨hJSD, hLSM⟩ ↦ ⟨inferInstance, hJSD, hLSM⟩⟩

/-- Every model of `convexGeometryLatticeTheory` models `FirstOrder.Language.Theory.lattice`. -/
theorem models_lattice_of_models_convexGeometryLatticeTheory (L : Type*)
    [Language.lattice.Structure L] [hL : L ⊨ convexGeometryLatticeTheory] :
    L ⊨ Theory.lattice :=
  (models_paperLatticeTheory_iff_models_lattice L).mp (hL.mono Set.subset_union_left)

/-- Semantic characterization of `convexGeometryLatticeTheory` on any
`Language.lattice`-structure. -/
theorem models_convexGeometryLatticeTheory_iff (L : Type*) [Language.lattice.Structure L] :
    L ⊨ convexGeometryLatticeTheory ↔
      ∃ (_ : L ⊨ Theory.lattice),
        let _ := latticeOfModel L
        IsJoinSemidistributive L ∧ IsLowerModularLattice L := by
  refine ⟨fun hL ↦ ?_, fun ⟨hLat, hJSD, hLSM⟩ ↦ ?_⟩
  · have hLat : L ⊨ Theory.lattice := models_lattice_of_models_convexGeometryLatticeTheory L
    let _ := latticeOfModel L; let _ := compatibleLatticeOfModel L
    exact ⟨hLat, (models_convexGeometryLatticeTheory_iff_of_lattice L).mp hL⟩
  · let _ := latticeOfModel L; let _ := compatibleLatticeOfModel L
    exact (models_convexGeometryLatticeTheory_iff_of_lattice L).mpr ⟨hJSD, hLSM⟩

/-- For any finite convex geometry `G`, `G.ClosedSet` models `convexGeometryLatticeTheory`. -/
theorem closedSet_models_convexGeometryLatticeTheory {X : Type*} [Finite X]
    (G : SetConvexGeometry X) : G.ClosedSet ⊨ convexGeometryLatticeTheory :=
  (models_convexGeometryLatticeTheory_iff_of_lattice G.ClosedSet).mpr
    ⟨isJoinSemidistributive_closedSet G.2, isLowerModularLattice_closedSet G.2⟩

/-- Finite nontrivial compatible lattices modeling `convexGeometryLatticeTheory` are order-
isomorphic to closed-set lattices of finite nonempty convex geometries. -/
theorem finite_lattice_models_convexGeometryLatticeTheory_iff.{u}
    (L : Type u) [_root_.Lattice L] [CompatibleLattice L] [Finite L] [Nontrivial L] :
    L ⊨ convexGeometryLatticeTheory ↔
      ∃ (X : Type u) (_ : Finite X) (_ : Nonempty X) (G : SetConvexGeometry X),
        Nonempty (L ≃o G.ClosedSet) :=
  (models_convexGeometryLatticeTheory_iff_of_lattice L).trans
    (finite_lattice_isomorphic_convexGeometry_iff L)

/-- Finite nontrivial `Language.lattice`-structures modeling `convexGeometryLatticeTheory` are
`Language.lattice`-isomorphic to closed-set lattices of finite nonempty convex geometries. -/
theorem finite_nontrivial_models_convexGeometryLatticeTheory_iff.{u}
    (L : Type u) [Language.lattice.Structure L] [Finite L] [Nontrivial L] :
    L ⊨ convexGeometryLatticeTheory ↔
      ∃ (X : Type u) (_ : Finite X) (_ : Nonempty X) (G : SetConvexGeometry X),
        Nonempty (L ≃[Language.lattice] G.ClosedSet) := by
  refine ⟨fun hL ↦ ?_, fun ⟨X, _, _, G, ⟨e⟩⟩ ↦ ?_⟩
  · obtain ⟨hLat, hJSD, hLSM⟩ := (models_convexGeometryLatticeTheory_iff L).mp hL
    let _ := latticeOfModel L; let _ := compatibleLatticeOfModel L
    obtain ⟨X, _, _, G, ⟨iso⟩⟩ := (finite_lattice_isomorphic_convexGeometry_iff L).mp ⟨hJSD, hLSM⟩
    exact ⟨X, inferInstance, inferInstance, G,
      ⟨(Language.latticeEquivEquiv L G.ClosedSet).symm iso⟩⟩
  · have _ := closedSet_models_convexGeometryLatticeTheory G
    exact StrongHomClass.theory_model e.symm

/-! ### 6. Section 4 Errata Counterexamples: Naive Universal `(LSM')` and Non-Universality -/

/-- Naive universal sentence `∀ x ∀ y ∀ z ∀ r, Φ(x, y, r, z)` for lower semimodularity. -/
def lsmNaiveUniversalSentence : Language.lattice.Sentence := ∀' ∀' ∀' ∀' lsmMatrix

/-- Definitional unfolding of `lsmNaiveUniversalSentence`. -/
theorem lsmNaiveUniversalSentence_def :
    lsmNaiveUniversalSentence = ∀' ∀' ∀' ∀' lsmMatrix := by rfl

/-- `lsmNaiveUniversalSentence` is syntactically universal (`IsUniversal`). -/
theorem isUniversal_lsmNaiveUniversalSentence : lsmNaiveUniversalSentence.IsUniversal :=
  isQF_lsmMatrix.isUniversal.all.all.all.all

/-- The 3-element chain lattice `Fin 3` models `convexGeometryLatticeTheory`. -/
theorem fin3_models_convexGeometryLatticeTheory :
    let _ := compatibleLatticeOfOps (Fin 3)
    Fin 3 ⊨ convexGeometryLatticeTheory := by
  intro _
  exact (models_convexGeometryLatticeTheory_iff_of_lattice (Fin 3)).mpr
    ⟨isJoinSemidistributive_of_distribLattice (Fin 3), ⟨fun {a b} h ↦ by revert a b h; decide⟩⟩

/-- **Erratum counterexample 1**: `Fin 3` models `convexGeometryLatticeTheory` yet refutes
`lsmNaiveUniversalSentence` at `(x, y, r, z) = (0, 2, 1, 0)`. -/
theorem fin3_not_models_lsmNaiveUniversalSentence :
    let _ := compatibleLatticeOfOps (Fin 3)
    ¬ Fin 3 ⊨ lsmNaiveUniversalSentence := by
  intro _ h
  rw [lsmNaiveUniversalSentence_def, Sentence.Realize, Formula.Realize] at h
  simp only [BoundedFormula.realize_all] at h
  have hinst := h (0 : Fin 3) 2 1 0
  rw [realize_lsmMatrix_lattice_iff] at hinst
  exact absurd ((hinst ⟨by decide, by decide, fun _ ↦ Or.inl rfl⟩).2.2 ⟨by decide, by decide⟩)
    (by decide)

private def orderFin4Map₁ : Fin 4 → Fin 4 := ![1, 0, 2, 3]
private def orderFin4Map₂ : Fin 4 → Fin 4 := ![1, 2, 3, 0]

/-- Three generating chains on `Fin 4`: `0<1<2<3`, `1<0<2<3`, and `3<0<1<2`. -/
@[instance_reducible]
def pentagonHostOrders : Fin 3 → LinearOrder (Fin 4)
  | 0 => inferInstance
  | 1 => LinearOrder.lift' orderFin4Map₁ fun a b h ↦ by
      fin_cases a <;> fin_cases b <;> revert h <;> decide
  | 2 => LinearOrder.lift' orderFin4Map₂ fun a b h ↦ by
      fin_cases a <;> fin_cases b <;> revert h <;> decide

private lemma pentagonHostOrders_zero_le (x y : Fin 4) :
    (pentagonHostOrders 0).le x y ↔ x ≤ y := by rfl

private lemma pentagonHostOrders_one_le (x y : Fin 4) :
    (pentagonHostOrders 1).le x y ↔ orderFin4Map₁ x ≤ orderFin4Map₁ y := by rfl

private lemma pentagonHostOrders_two_le (x y : Fin 4) :
    (pentagonHostOrders 2).le x y ↔ orderFin4Map₂ x ≤ orderFin4Map₂ y := by rfl

/-- The 4-element convex geometry `pentagonHostGeom` on `Fin 4` generated by `pentagonHostOrders`.
-/
def pentagonHostGeom : SetConvexGeometry (Fin 4) :=
  ⟨chainsGeneratedFamily pentagonHostOrders, isSetConvexGeometry_chainsGeneratedFamily _⟩

/-- Definitional unfolding of `pentagonHostGeom`. -/
theorem pentagonHostGeom_def :
    pentagonHostGeom =
      ⟨chainsGeneratedFamily pentagonHostOrders,
        isSetConvexGeometry_chainsGeneratedFamily _⟩ := by rfl

/-- `pentagonHostGeom.ClosedSet` models `convexGeometryLatticeTheory`. -/
theorem closedSet_pentagonHostGeom_models_convexGeometryLatticeTheory :
    pentagonHostGeom.ClosedSet ⊨ convexGeometryLatticeTheory :=
  closedSet_models_convexGeometryLatticeTheory pentagonHostGeom

private lemma mem_pentagonHost_of_iic (i : Fin 3) (x : Fin 4) (S : Set (Fin 4))
    (hS : ∀ z : Fin 4, z ∈ S ↔ (pentagonHostOrders i).le z x) : S ∈ pentagonHostGeom.1 := by
  rw [show S = {z : Fin 4 | (pentagonHostOrders i).le z x} from Set.ext hS]
  exact chainDownsets_subset_chainsGeneratedFamily pentagonHostOrders i
    (iic_mem_chainDownsets (pentagonHostOrders i) x)

private def pentagonMap : PentagonN5 → pentagonHostGeom.ClosedSet
  | .bot => ⟨∅, pentagonHostGeom.2.empty_mem⟩
  | .a => ⟨{3}, mem_pentagonHost_of_iic 2 3 {3} fun z ↦ by
      rw [pentagonHostOrders_two_le]; fin_cases z <;> decide⟩
  | .b => ⟨{0, 3}, mem_pentagonHost_of_iic 2 0 {0, 3} fun z ↦ by
      rw [pentagonHostOrders_two_le]; fin_cases z <;> decide⟩
  | .c => ⟨{1}, mem_pentagonHost_of_iic 1 1 {1} fun z ↦ by
      rw [pentagonHostOrders_one_le]; fin_cases z <;> decide⟩
  | .top => ⟨{0, 1, 3}, mem_pentagonHost_of_iic 2 1 {0, 1, 3} fun z ↦ by
      rw [pentagonHostOrders_two_le]; fin_cases z <;> decide⟩

private lemma pentagonMap_injective : Function.Injective pentagonMap := fun x y hxy ↦ by
  have h : ∀ z : Fin 4, z ∈ (pentagonMap x : Set (Fin 4)) ↔ z ∈ (pentagonMap y : Set (Fin 4)) :=
    Set.ext_iff.mp (congrArg SetLike.coe hxy)
  have h0 := h 0; have h1 := h 1; have h3 := h 3
  cases x <;> cases y <;> first | rfl | exact False.elim (by simp [pentagonMap] at h0 h1 h3)

private lemma pentagonHost_sup_3_1 : pentagonMap .a ⊔ pentagonMap .c = pentagonMap .top := by
  refine le_antisymm (sup_le (by simp [pentagonMap]) (by simp [pentagonMap])) ?_
  rw [ClosedSet.le_iff_subset, ClosedSet.coe_sup]
  intro x hx; rw [Set.mem_convexityHull_iff]; rintro T ⟨B, hB, rfl⟩ hSub
  rcases (by simpa [pentagonMap] using hx : x = 0 ∨ x = 1 ∨ x = 3) with rfl | rfl | rfl
  · refine Set.mem_sInter.mpr fun T hTB ↦ ?_
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hB hTB)
    have h3T : (3 : Fin 4) ∈ T := Set.mem_sInter.mp (hSub (Set.mem_union_left _ rfl)) T hTB
    have h1T : (1 : Fin 4) ∈ T := Set.mem_sInter.mp (hSub (Set.mem_union_right _ rfl)) T hTB
    fin_cases i
    · exact hi ((pentagonHostOrders_zero_le 0 1).mpr (by decide)) h1T
    · exact hi ((pentagonHostOrders_one_le 0 3).mpr (by decide)) h3T
    · exact hi ((pentagonHostOrders_two_le 0 1).mpr (by decide)) h1T
  · exact hSub (Set.mem_union_right _ rfl)
  · exact hSub (Set.mem_union_left _ rfl)

private lemma pentagonMap_le_top (x : PentagonN5) : pentagonMap x ≤ pentagonMap .top := by
  cases x <;> rw [ClosedSet.le_iff_subset] <;> simp [pentagonMap]

private lemma pentagonMap_sup (x y : PentagonN5) :
    pentagonMap (x ⊔ y) = pentagonMap x ⊔ pentagonMap y := by
  have hab : pentagonMap .a ≤ pentagonMap .b := by
    rw [ClosedSet.le_iff_subset]; simp [pentagonMap]
  have hbc : pentagonMap .b ⊔ pentagonMap .c = pentagonMap .top :=
    le_antisymm (sup_le (pentagonMap_le_top .b) (pentagonMap_le_top .c))
      (pentagonHost_sup_3_1 ▸ sup_le_sup_right hab _)
  have hca : pentagonMap .c ⊔ pentagonMap .a = pentagonMap .top :=
    (sup_comm _ _).trans pentagonHost_sup_3_1
  have hcb : pentagonMap .c ⊔ pentagonMap .b = pentagonMap .top := (sup_comm _ _).trans hbc
  cases x <;> cases y <;> first
    | exact (sup_idem _).symm | exact (bot_sup_eq _).symm | exact (sup_bot_eq _).symm
    | exact (sup_of_le_right (pentagonMap_le_top _)).symm
    | exact (sup_of_le_left (pentagonMap_le_top _)).symm
    | exact (sup_of_le_right hab).symm | exact (sup_of_le_left hab).symm
    | exact pentagonHost_sup_3_1.symm | exact hca.symm | exact hbc.symm | exact hcb.symm

private lemma pentagonMap_inf (x y : PentagonN5) :
    pentagonMap (x ⊓ y) = pentagonMap x ⊓ pentagonMap y := by
  have hab : pentagonMap .a ≤ pentagonMap .b := by
    rw [ClosedSet.le_iff_subset]; simp [pentagonMap]
  have hac : pentagonMap .a ⊓ pentagonMap .c = pentagonMap .bot :=
    SetLike.coe_injective <| by rw [ClosedSet.coe_inf]; ext z; fin_cases z <;> simp [pentagonMap]
  have hbc : pentagonMap .b ⊓ pentagonMap .c = pentagonMap .bot :=
    SetLike.coe_injective <| by rw [ClosedSet.coe_inf]; ext z; fin_cases z <;> simp [pentagonMap]
  have hca : pentagonMap .c ⊓ pentagonMap .a = pentagonMap .bot := (inf_comm _ _).trans hac
  have hcb : pentagonMap .c ⊓ pentagonMap .b = pentagonMap .bot := (inf_comm _ _).trans hbc
  cases x <;> cases y <;> first
    | exact (inf_idem _).symm | exact (bot_inf_eq _).symm | exact (inf_bot_eq _).symm
    | exact (inf_of_le_right (pentagonMap_le_top _)).symm
    | exact (inf_of_le_left (pentagonMap_le_top _)).symm
    | exact (inf_of_le_left hab).symm | exact (inf_of_le_right hab).symm
    | exact hac.symm | exact hca.symm | exact hbc.symm | exact hcb.symm

/-- Lattice embedding `PentagonN5 ↪[Language.lattice] pentagonHostGeom.ClosedSet`. -/
def pentagonEmbedding :
    @FirstOrder.Language.Embedding Language.lattice PentagonN5 pentagonHostGeom.ClosedSet
      (structureOfLattice PentagonN5) _ :=
  let _ := compatibleLatticeOfOps PentagonN5
  let hom : LatticeHom PentagonN5 pentagonHostGeom.ClosedSet :=
    { toFun := pentagonMap, map_sup' := pentagonMap_sup, map_inf' := pentagonMap_inf }
  (Language.latticeEmbeddingEquiv PentagonN5 pentagonHostGeom.ClosedSet).symm
    ⟨hom, pentagonMap_injective⟩

/-- `PentagonN5` is not lower semimodular: `c ⋖ c ⊔ b = top`, while `c ⊓ b = bot < a < b`. -/
theorem not_isLowerModularLattice_pentagonN5 : ¬ IsLowerModularLattice PentagonN5 := by
  intro h
  have hcov : (PentagonN5.c : PentagonN5) ⋖ PentagonN5.c ⊔ PentagonN5.b := by
    change PentagonN5.c ⋖ PentagonN5.top
    refine ⟨⟨rfl, fun htc ↦ PentagonN5.noConfusion htc⟩, fun x hcx hxtop ↦ ?_⟩
    cases x <;> first | exact PentagonN5.noConfusion hcx.1 | exact hcx.2 rfl | exact hxtop.2 rfl
  have hinf : PentagonN5.bot ⋖ PentagonN5.b := h.inf_covBy_of_covBy_sup hcov
  exact hinf.2 (c := PentagonN5.a) ⟨rfl, fun hba ↦ PentagonN5.noConfusion hba⟩
    ⟨rfl, fun hab ↦ PentagonN5.noConfusion hab⟩

/-- `PentagonN5` does not model `lsmPrenexSentence`. -/
theorem not_models_lsmPrenexSentence_pentagonN5 :
    let _ := structureOfLattice PentagonN5
    ¬ PentagonN5 ⊨ lsmPrenexSentence := by
  intro _ h
  let _ := compatibleLatticeOfOps PentagonN5
  exact not_isLowerModularLattice_pentagonN5
    ((realize_lsmPrenexSentence_iff (L := PentagonN5)).mp h)

/-- **Erratum counterexample 2 (non-universality)**: `convexGeometryLatticeTheory` is not
semantically equivalent on nonempty `Language.lattice`-structures to any universal theory `T'`. -/
theorem not_exists_isUniversal_convexGeometryLatticeTheory :
    ¬ ∃ T' : Language.lattice.Theory, T'.IsUniversal ∧
      ∀ (M : Type) [Language.lattice.Structure M] [Nonempty M],
        (M ⊨ convexGeometryLatticeTheory ↔ M ⊨ T') := by
  rintro ⟨T', hT'U, hiff⟩
  let _ := compatibleLatticeOfOps PentagonN5
  have hHost : pentagonHostGeom.ClosedSet ⊨ convexGeometryLatticeTheory :=
    closedSet_pentagonHostGeom_models_convexGeometryLatticeTheory
  have hHostT' : pentagonHostGeom.ClosedSet ⊨ T' := (hiff pentagonHostGeom.ClosedSet).mp hHost
  have hN5T' : PentagonN5 ⊨ T' := Theory.IsUniversal.models_of_embedding pentagonEmbedding
  have hN5Mod : PentagonN5 ⊨ convexGeometryLatticeTheory := (hiff PentagonN5).mpr hN5T'
  exact not_models_lsmPrenexSentence_pentagonN5
    (hN5Mod.realize_of_mem lsmPrenexSentence (by simp))

/-! ### 7. Direct-Limit and Chain-Union Preservation -/

/-- The direct limit of any nonempty directed system of models of `convexGeometryLatticeTheory`
models `convexGeometryLatticeTheory`. -/
theorem directLimit_models_convexGeometryLatticeTheory {ι : Type*} [Preorder ι]
    [IsDirectedOrder ι] [Nonempty ι] (G : ι → Type*) [∀ i, Language.lattice.Structure (G i)]
    [∀ i, G i ⊨ convexGeometryLatticeTheory]
    (f : ∀ i j, i ≤ j → G i ↪[Language.lattice] G j)
    [DirectedSystem G fun i j h ↦ f i j h] :
    Language.DirectLimit G f ⊨ convexGeometryLatticeTheory :=
  isForallExistsTheory_convexGeometryLatticeTheory.model_directLimit f

/-- The direct limit of any nonempty directed system of models of `convexGeometryLatticeTheory` is
a lattice satisfying `(JSD)` and `(LSM)`. -/
theorem directLimit_lattice_jsd_lsm {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (G : ι → Type*) [∀ i, Language.lattice.Structure (G i)]
    [∀ i, G i ⊨ convexGeometryLatticeTheory]
    (f : ∀ i j, i ≤ j → G i ↪[Language.lattice] G j)
    [DirectedSystem G fun i j h ↦ f i j h] :
    ∃ (_ : Language.DirectLimit G f ⊨ Theory.lattice),
      let _ := latticeOfModel (Language.DirectLimit G f)
      IsJoinSemidistributive (Language.DirectLimit G f) ∧
        IsLowerModularLattice (Language.DirectLimit G f) := by
  have _ := directLimit_models_convexGeometryLatticeTheory G f
  exact (models_convexGeometryLatticeTheory_iff (Language.DirectLimit G f)).mp inferInstance

/-- The union `⨆ i, S i` of any nonempty directed family of substructure models of
`convexGeometryLatticeTheory` models `convexGeometryLatticeTheory`. -/
theorem iSup_chain_models_convexGeometryLatticeTheory {ι : Type*} [Preorder ι]
    [IsDirectedOrder ι] [Nonempty ι] {M : Type*} [Language.lattice.Structure M]
    (S : ι →o Language.lattice.Substructure M) [∀ i, S i ⊨ convexGeometryLatticeTheory] :
    (⨆ i, S i : Language.lattice.Substructure M) ⊨ convexGeometryLatticeTheory :=
  isForallExistsTheory_convexGeometryLatticeTheory.model_iSup_chain S

/-- The union `⨆ i, S i` of any nonempty directed family of models of
`convexGeometryLatticeTheory` is a lattice satisfying `(JSD)` and `(LSM)`. -/
theorem iSup_chain_lattice_jsd_lsm {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {M : Type*} [Language.lattice.Structure M] (S : ι →o Language.lattice.Substructure M)
    [∀ i, S i ⊨ convexGeometryLatticeTheory] :
    ∃ (_ : (⨆ i, S i : Language.lattice.Substructure M) ⊨ Theory.lattice),
      let _ := latticeOfModel (⨆ i, S i : Language.lattice.Substructure M)
      IsJoinSemidistributive (⨆ i, S i : Language.lattice.Substructure M) ∧
        IsLowerModularLattice (⨆ i, S i : Language.lattice.Substructure M) := by
  have _ := iSup_chain_models_convexGeometryLatticeTheory S
  exact (models_convexGeometryLatticeTheory_iff _).mp inferInstance

end Papers.arxiv_2508_15511
