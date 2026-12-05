module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albin Jaldevik, Jan Snellman, "Poset
   probability in two-row partition posets", arXiv:2501.11073 (v5),
   https://arxiv.org/abs/2501.11073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Extension.LinearExtension
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.Order.Defs.Unbundled
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Order.UpperLower.CompleteLattice
public import TauCeti.Combinatorics.Young.OfRowLens

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.SetLike.Fintype
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Basic

/-!
# Core Definitions for Poset Probability and Blocking Ideals

This module defines the basic objects used throughout the formalization of Albin Jaldevik and
Jan Snellman, "Poset probability in two-row partition posets" (`arXiv:2501.11073v5`):

* Linear extensions (`LinExt`, `linExtCount`), linear extensions placing `α` before `β`
  (`LinExtBefore`, `linExtBeforeCount`), poset probability (`posetProb`), incomparability
  (`Incomparable`), relation-augmented posets (`AddRel`, `addRelPartialOrder`), and
  admissible partitions (`AdmissiblePartitions`).
* Saturated chain counts (`satChainCount`), chains introducing `α` before `β` (`ChainsBefore`),
  blocking ideals (`BlockingIdeals`, `insertAlpha`, `fourChain`, `FourChains`), and the
  complete ideal, constant ideal (fixed part), and variable part (`completeIdeal`,
  `constantIdeal`, `variablePart`).
* Partition cell posets (`CellPoset`, `SkewCellPoset`), two-row and one-row Young diagrams
  (`twoRowDiagram`, `oneRowDiagram`), and the bounded-difference filter (`boundedDiffFilter`).

All definitions and lemmas live inside `namespace Papers.arxiv_2501_11073` under standard Lean
axioms.
-/

namespace Papers.arxiv_2501_11073

public section

/-! ### Linear extensions and poset probability -/

/-- The type of linear extensions of a finite poset `P`, realized as bijections
`Fin (Fintype.card P) ≃ P` with order-preserving inverse. -/
abbrev LinExt (P : Type*) [LE P] [Fintype P] :=
  {e : Fin (Fintype.card P) ≃ P // e.IsLinearExtension}

/-- The number `e(P)` of linear extensions of a finite poset `P`. -/
noncomputable def linExtCount (P : Type*) [Preorder P] [Finite P] : ℕ :=
  Order.linearExtensionCount P

lemma linExtCount_def (P : Type*) [Preorder P] [Finite P] :
    linExtCount P = Order.linearExtensionCount P := by
  rw [linExtCount]

lemma linExtCount_eq_natCard (P : Type*) [Preorder P] [Fintype P] :
    linExtCount P = Nat.card (LinExt P) := by
  rw [linExtCount_def, Order.linearExtensionCount_eq_natCard]

lemma linExtCount_pos (P : Type*) [PartialOrder P] [Finite P] : 0 < linExtCount P := by
  rw [linExtCount_def]
  exact Order.linearExtensionCount_pos P

lemma linExtCount_ne_zero (P : Type*) [PartialOrder P] [Finite P] : linExtCount P ≠ 0 := by
  rw [linExtCount_def]
  exact Order.linearExtensionCount_ne_zero P

/-- Linear extensions of `P` that place `α` strictly before `β`. -/
@[expose] def LinExtBefore (P : Type*) [LE P] [Fintype P] (α β : P) : Type _ :=
  {e : LinExt P // e.1.symm α < e.1.symm β}

/-- The number `e(P; α < β)` of linear extensions of `P` placing `α` before `β`. -/
noncomputable def linExtBeforeCount (P : Type*) [Preorder P] [Fintype P] (α β : P) : ℕ :=
  Nat.card (LinExtBefore P α β)

lemma linExtBeforeCount_def (P : Type*) [Preorder P] [Fintype P] (α β : P) :
    linExtBeforeCount P α β = Nat.card (LinExtBefore P α β) := by
  rw [linExtBeforeCount]

/-- The poset probability `Pr(P; α < β) = e(P; α < β) / e(P)` that a uniformly random linear
extension of `P` places `α` before `β`. -/
noncomputable def posetProb (P : Type*) [Preorder P] [Fintype P] (α β : P) : ℝ :=
  (linExtBeforeCount P α β : ℝ) / (linExtCount P : ℝ)

lemma posetProb_def (P : Type*) [Preorder P] [Fintype P] (α β : P) :
    posetProb P α β = (linExtBeforeCount P α β : ℝ) / (linExtCount P : ℝ) := by
  rw [posetProb]

/-- Two elements `α` and `β` of a poset are incomparable when neither `α ≤ β` nor `β ≤ α`. -/
def Incomparable {P : Type*} [LE P] (α β : P) : Prop :=
  ¬ (α ≤ β) ∧ ¬ (β ≤ α)

@[simp] lemma incomparable_iff {P : Type*} [LE P] (α β : P) :
    Incomparable α β ↔ ¬ (α ≤ β) ∧ ¬ (β ≤ α) :=
  Iff.rfl

lemma Incomparable.symm {P : Type*} [LE P] {α β : P} (h : Incomparable α β) :
    Incomparable β α :=
  ⟨h.2, h.1⟩

lemma Incomparable.ne {P : Type*} [Preorder P] {α β : P} (h : Incomparable α β) : α ≠ β :=
  fun heq ↦ h.1 (heq ▸ le_rfl)

lemma Incomparable.not_le {P : Type*} [LE P] {α β : P} (h : Incomparable α β) : ¬ (α ≤ β) :=
  h.1

lemma Incomparable.not_ge {P : Type*} [LE P] {α β : P} (h : Incomparable α β) : ¬ (β ≤ α) :=
  h.2

/-- Wrapper type carrying the poset `P(α < β)` obtained by adjoining the relation `α ≤ β` and its
transitive closure to `P`. -/
structure AddRel (P : Type*) (_α _β : P) where
  /-- Underlying element of `P`. -/
  val : P

/-- Canonical embedding of `P` into `AddRel P α β`. -/
def toAddRel {P : Type*} {α β : P} (x : P) : AddRel P α β :=
  ⟨x⟩

/-- Canonical projection from `AddRel P α β` back to `P`. -/
def ofAddRel {P : Type*} {α β : P} (x : AddRel P α β) : P :=
  x.val

/-- The underlying bijection `P ≃ AddRel P α β`. -/
def addRelEquiv (P : Type*) (α β : P) : P ≃ AddRel P α β where
  toFun := toAddRel
  invFun := ofAddRel
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma ofAddRel_toAddRel {P : Type*} {α β : P} (x : P) :
    ofAddRel (α := α) (β := β) (toAddRel (α := α) (β := β) x) = x := by
  rw [ofAddRel, toAddRel]

@[simp] lemma toAddRel_ofAddRel {P : Type*} {α β : P} (x : AddRel P α β) :
    toAddRel (α := α) (β := β) (ofAddRel x) = x := by
  rcases x with ⟨x⟩
  rw [ofAddRel, toAddRel]

@[simp] lemma addRelEquiv_apply {P : Type*} (α β : P) (x : P) :
    addRelEquiv P α β x = toAddRel (α := α) (β := β) x := by
  rw [addRelEquiv]
  rfl

@[simp] lemma addRelEquiv_symm_apply {P : Type*} (α β : P) (x : AddRel P α β) :
    (addRelEquiv P α β).symm x = ofAddRel x := by
  rw [addRelEquiv]
  rfl

instance instFintypeAddRel {P : Type*} [Fintype P] {α β : P} : Fintype (AddRel P α β) :=
  Fintype.ofEquiv P (addRelEquiv P α β)

instance instFiniteAddRel {P : Type*} [Finite P] {α β : P} : Finite (AddRel P α β) :=
  Finite.of_equiv P (addRelEquiv P α β)

lemma card_addRel {P : Type*} [Fintype P] (α β : P) :
    Fintype.card (AddRel P α β) = Fintype.card P :=
  Fintype.card_congr (addRelEquiv P α β).symm

/-- The partial order on `AddRel P α β` obtained by adjoining `α ≤ β` and its transitive closure
to `P`, valid whenever `¬ (β ≤ α)`. -/
@[instance_reducible]
def addRelPartialOrder {P : Type*} [PartialOrder P] {α β : P} (h : ¬ β ≤ α) :
    PartialOrder (AddRel P α β) where
  le x y := ofAddRel x ≤ ofAddRel y ∨ (ofAddRel x ≤ α ∧ β ≤ ofAddRel y)
  le_refl x := Or.inl le_rfl
  le_trans x y z hxy hyz := by
    rcases hxy with hxy | ⟨hxα, hβy⟩
    · rcases hyz with hyz | ⟨hyα, hβz⟩
      · exact Or.inl (hxy.trans hyz)
      · exact Or.inr ⟨hxy.trans hyα, hβz⟩
    · rcases hyz with hyz | ⟨hyα, _⟩
      · exact Or.inr ⟨hxα, hβy.trans hyz⟩
      · exact (h (hβy.trans hyα)).elim
  le_antisymm x y hxy hyx := by
    have heq : ofAddRel x = ofAddRel y := by
      rcases hxy with hxy | ⟨hxα, hβy⟩
      · rcases hyx with hyx | ⟨hyα, hβx⟩
        · exact le_antisymm hxy hyx
        · exact (h ((hβx.trans hxy).trans hyα)).elim
      · rcases hyx with hyx | ⟨hyα, _⟩
        · exact (h ((hβy.trans hyx).trans hxα)).elim
        · exact (h (hβy.trans hyα)).elim
    calc
      x = toAddRel (ofAddRel x) := (toAddRel_ofAddRel x).symm
      _ = toAddRel (ofAddRel y) := congrArg toAddRel heq
      _ = y := toAddRel_ofAddRel y

lemma addRel_le_iff {P : Type*} [PartialOrder P] {α β : P} (h : ¬ β ≤ α)
    (x y : AddRel P α β) :
    @LE.le (AddRel P α β) (addRelPartialOrder h).toLE x y ↔
      ofAddRel x ≤ ofAddRel y ∨ (ofAddRel x ≤ α ∧ β ≤ ofAddRel y) :=
  Iff.rfl

/-! ### Saturated chains, blocking ideals, and ideal decomposition -/

/-- The number `ℓ(P)` of saturated (maximal) chains in a poset `P`. -/
noncomputable def satChainCount (P : Type*) [LE P] : ℕ :=
  Nat.card (Flag P)

lemma satChainCount_def (P : Type*) [LE P] : satChainCount P = Nat.card (Flag P) := by
  rw [satChainCount]

/-- The set of saturated chains in `J(P)` that contain some order ideal with `α ∈ U` and `β ∉ U`
(i.e. introducing `α` before `β`). -/
def ChainsBefore (P : Type*) [PartialOrder P] (α β : P) : Set (Flag (LowerSet P)) :=
  {C | ∃ U ∈ C, α ∈ U ∧ β ∉ U}

lemma chainsBefore_def (P : Type*) [PartialOrder P] (α β : P) :
    ChainsBefore P α β = {C | ∃ U ∈ C, α ∈ U ∧ β ∉ U} := by
  rw [ChainsBefore]

@[simp] lemma mem_chainsBefore_iff {P : Type*} [PartialOrder P] {α β : P}
    {C : Flag (LowerSet P)} :
    C ∈ ChainsBefore P α β ↔ ∃ U ∈ C, α ∈ U ∧ β ∉ U :=
  Iff.rfl

/-- The set `B_P(α, β)` of blocking ideals for `α` before `β`: order ideals `T` of `P` omitting
both `α` and `β` such that `T ∪ {α}` is again an order ideal of `P`. -/
def BlockingIdeals (P : Type*) [PartialOrder P] (α β : P) : Set (LowerSet P) :=
  {T : LowerSet P | α ∉ T ∧ β ∉ T ∧ IsLowerSet (insert α (T : Set P))}

lemma blockingIdeals_def (P : Type*) [PartialOrder P] (α β : P) :
    BlockingIdeals P α β =
      {T : LowerSet P | α ∉ T ∧ β ∉ T ∧ IsLowerSet (insert α (T : Set P))} := by
  rw [BlockingIdeals]

@[simp] lemma mem_blockingIdeals_iff {P : Type*} [PartialOrder P] {α β : P} {T : LowerSet P} :
    T ∈ BlockingIdeals P α β ↔ α ∉ T ∧ β ∉ T ∧ IsLowerSet (insert α (T : Set P)) :=
  Iff.rfl

lemma finite_blockingIdeals {P : Type*} [PartialOrder P] [Finite P] (α β : P) :
    (BlockingIdeals P α β).Finite :=
  Set.toFinite _

noncomputable instance instFintypeBlockingIdeals {P : Type*} [PartialOrder P] [Finite P]
    (α β : P) : Fintype (BlockingIdeals P α β) :=
  (finite_blockingIdeals α β).fintype

/-- For a blocking ideal `T ∈ B_P(α, β)`, the order ideal `T ∪ {α}` in `J(P)`. -/
def insertAlpha {P : Type*} [PartialOrder P] {α β : P} (T : BlockingIdeals P α β) :
    LowerSet P :=
  ⟨insert α (T.1 : Set P), T.2.2.2⟩

lemma insertAlpha_def {P : Type*} [PartialOrder P] {α β : P} (T : BlockingIdeals P α β) :
    insertAlpha T = ⟨insert α (T.1 : Set P), ((mem_blockingIdeals_iff).mp T.2).2.2⟩ := by
  rw [insertAlpha]

@[simp] lemma coe_insertAlpha {P : Type*} [PartialOrder P] {α β : P}
    (T : BlockingIdeals P α β) :
    (insertAlpha T : Set P) = insert α (T.1 : Set P) := by
  rw [insertAlpha_def]
  rfl

@[simp] lemma mem_insertAlpha_iff {P : Type*} [PartialOrder P] {α β : P}
    (T : BlockingIdeals P α β) (x : P) :
    x ∈ insertAlpha T ↔ x = α ∨ x ∈ T.1 := by
  rw [insertAlpha_def]
  rfl

lemma le_insertAlpha {P : Type*} [PartialOrder P] {α β : P} (T : BlockingIdeals P α β) :
    T.1 ≤ insertAlpha T :=
  fun x hx ↦ (mem_insertAlpha_iff T x).mpr (Or.inr hx)

lemma lt_insertAlpha {P : Type*} [PartialOrder P] {α β : P} (T : BlockingIdeals P α β) :
    T.1 < insertAlpha T := by
  refine lt_of_le_of_ne (le_insertAlpha T) fun heq ↦ ?_
  have hmem : α ∈ T.1 := heq ▸ (mem_insertAlpha_iff T α).mpr (Or.inl rfl)
  exact ((mem_blockingIdeals_iff).mp T.2).1 hmem

lemma covBy_insertAlpha {P : Type*} [PartialOrder P] {α β : P} (T : BlockingIdeals P α β) :
    T.1 ⋖ insertAlpha T := by
  refine ⟨lt_insertAlpha T, fun U hTU hUT ↦ ?_⟩
  have hsub : (T.1 : Set P) ⊂ (U : Set P) := hTU
  obtain ⟨x, hxU, hxT⟩ := Set.exists_of_ssubset hsub
  have hxins : x ∈ insertAlpha T := hUT.le hxU
  have hxα : x = α := ((mem_insertAlpha_iff T x).mp hxins).resolve_right hxT
  have hle : insertAlpha T ≤ U := by
    intro y hy
    rcases (mem_insertAlpha_iff T y).mp hy with rfl | hyT
    · exact hxα ▸ hxU
    · exact hTU.le hyT
  exact not_le_of_gt hUT hle

/-- The four-element chain `{⊥, T, T ∪ {α}, ⊤}` in `J(P)` associated with a blocking ideal `T`. -/
def fourChain {P : Type*} [PartialOrder P] {α β : P} (T : BlockingIdeals P α β) :
    Set (LowerSet P) :=
  {⊥, T.1, insertAlpha T, ⊤}

lemma fourChain_def {P : Type*} [PartialOrder P] {α β : P} (T : BlockingIdeals P α β) :
    fourChain T = {⊥, T.1, insertAlpha T, ⊤} := by
  rw [fourChain]

@[simp] lemma mem_fourChain_iff {P : Type*} [PartialOrder P] {α β : P}
    (T : BlockingIdeals P α β) (U : LowerSet P) :
    U ∈ fourChain T ↔ U = ⊥ ∨ U = T.1 ∨ U = insertAlpha T ∨ U = ⊤ :=
  Iff.rfl

@[simp] lemma fourChain_subset_iff {P : Type*} [PartialOrder P] {α β : P}
    (T : BlockingIdeals P α β) (S : Set (LowerSet P)) :
    fourChain T ⊆ S ↔ ⊥ ∈ S ∧ T.1 ∈ S ∧ insertAlpha T ∈ S ∧ ⊤ ∈ S := by
  simp [fourChain_def, Set.insert_subset_iff]

/-- The family `C_P(α < β)` of four-element chains `{⊥, T, T ∪ {α}, ⊤}` indexed by
`T ∈ B_P(α, β)`. -/
def FourChains (P : Type*) [PartialOrder P] (α β : P) : Set (Set (LowerSet P)) :=
  Set.range (fourChain (P := P) (α := α) (β := β))

lemma fourChains_def (P : Type*) [PartialOrder P] (α β : P) :
    FourChains P α β = Set.range (fourChain (P := P) (α := α) (β := β)) := by
  rw [FourChains]

@[simp] lemma mem_fourChains_iff {P : Type*} [PartialOrder P] {α β : P}
    {S : Set (LowerSet P)} :
    S ∈ FourChains P α β ↔ ∃ T : BlockingIdeals P α β, fourChain T = S :=
  Iff.rfl

/-- The complete ideal `D_P(α, β) = {z ∈ P | ¬ (α ≤ z) ∧ ¬ (β ≤ z)}`. -/
def completeIdeal (P : Type*) [PartialOrder P] (α β : P) : Set P :=
  {z : P | ¬ α ≤ z ∧ ¬ β ≤ z}

lemma completeIdeal_def (P : Type*) [PartialOrder P] (α β : P) :
    completeIdeal P α β = {z : P | ¬ α ≤ z ∧ ¬ β ≤ z} := by
  rw [completeIdeal]

@[simp] lemma mem_completeIdeal_iff {P : Type*} [PartialOrder P] {α β z : P} :
    z ∈ completeIdeal P α β ↔ ¬ α ≤ z ∧ ¬ β ≤ z :=
  Iff.rfl

/-- The complete ideal `D_P(α, β)` packaged as a `LowerSet P`. -/
def completeIdealLowerSet (P : Type*) [PartialOrder P] (α β : P) : LowerSet P :=
  ⟨completeIdeal P α β, fun _ _ hxy hx ↦ by
    rw [mem_completeIdeal_iff] at hx ⊢
    exact ⟨fun hα ↦ hx.1 (hα.trans hxy), fun hβ ↦ hx.2 (hβ.trans hxy)⟩⟩

@[simp] lemma coe_completeIdealLowerSet (P : Type*) [PartialOrder P] (α β : P) :
    (completeIdealLowerSet P α β : Set P) = completeIdeal P α β := by
  rw [completeIdealLowerSet]
  rfl

@[simp] lemma mem_completeIdealLowerSet_iff {P : Type*} [PartialOrder P] {α β z : P} :
    z ∈ completeIdealLowerSet P α β ↔ ¬ α ≤ z ∧ ¬ β ≤ z := by
  rw [completeIdealLowerSet]
  exact mem_completeIdeal_iff

/-- The constant ideal (fixed part) `A_P(α) = {z ∈ P | z < α}`. -/
def constantIdeal (P : Type*) [PartialOrder P] (α : P) : Set P :=
  {z : P | z < α}

lemma constantIdeal_def (P : Type*) [PartialOrder P] (α : P) :
    constantIdeal P α = {z : P | z < α} := by
  rw [constantIdeal]

@[simp] lemma mem_constantIdeal_iff {P : Type*} [PartialOrder P] {α z : P} :
    z ∈ constantIdeal P α ↔ z < α :=
  Iff.rfl

/-- The constant ideal `A_P(α)` packaged as a `LowerSet P`. -/
def constantIdealLowerSet (P : Type*) [PartialOrder P] (α : P) : LowerSet P :=
  ⟨constantIdeal P α, fun _ _ hxy hx ↦ by
    rw [mem_constantIdeal_iff] at hx ⊢
    exact lt_of_le_of_lt hxy hx⟩

@[simp] lemma coe_constantIdealLowerSet (P : Type*) [PartialOrder P] (α : P) :
    (constantIdealLowerSet P α : Set P) = constantIdeal P α := by
  rw [constantIdealLowerSet]
  rfl

@[simp] lemma mem_constantIdealLowerSet_iff {P : Type*} [PartialOrder P] {α z : P} :
    z ∈ constantIdealLowerSet P α ↔ z < α := by
  rw [constantIdealLowerSet]
  exact mem_constantIdeal_iff

/-- Admissible partitions `(D, U)` of `P \ {α}` from equation `(AP)`
(`blocking_ideals.tex:267-276`): `D` is an order ideal containing `Λ_P(α) \ {α}`, `U` is an
order filter containing `V_P(α) \ {α}` and `β`, and `D ⊔ U` partitions `P \ {α}`. -/
def AdmissiblePartitions (P : Type*) [PartialOrder P] (α β : P) :
    Set (LowerSet P × UpperSet P) :=
  {p | Disjoint (p.1 : Set P) (p.2 : Set P) ∧
       (p.1 : Set P) ∪ (p.2 : Set P) = ({α} : Set P)ᶜ ∧
       constantIdeal P α ⊆ (p.1 : Set P) ∧
       {z : P | α < z} ⊆ (p.2 : Set P) ∧
       β ∈ p.2}

lemma admissiblePartitions_def (P : Type*) [PartialOrder P] (α β : P) :
    AdmissiblePartitions P α β =
      {p | Disjoint (p.1 : Set P) (p.2 : Set P) ∧
           (p.1 : Set P) ∪ (p.2 : Set P) = ({α} : Set P)ᶜ ∧
           constantIdeal P α ⊆ (p.1 : Set P) ∧
           {z : P | α < z} ⊆ (p.2 : Set P) ∧
           β ∈ p.2} := by
  rw [AdmissiblePartitions]

@[simp] lemma mem_admissiblePartitions_iff {P : Type*} [PartialOrder P] {α β : P}
    {p : LowerSet P × UpperSet P} :
    p ∈ AdmissiblePartitions P α β ↔
      Disjoint (p.1 : Set P) (p.2 : Set P) ∧
        (p.1 : Set P) ∪ (p.2 : Set P) = ({α} : Set P)ᶜ ∧
        constantIdeal P α ⊆ (p.1 : Set P) ∧
        {z : P | α < z} ⊆ (p.2 : Set P) ∧
        β ∈ p.2 :=
  Iff.rfl

lemma finite_admissiblePartitions {P : Type*} [PartialOrder P] [Finite P] (α β : P) :
    (AdmissiblePartitions P α β).Finite :=
  Set.toFinite _

noncomputable instance instFintypeAdmissiblePartitions {P : Type*} [PartialOrder P] [Finite P]
    (α β : P) : Fintype (AdmissiblePartitions P α β) :=
  (finite_admissiblePartitions α β).fintype

/-- The variable part `G_P(α, β) = {z ∈ P | ¬ (α ≤ z) ∧ ¬ (β ≤ z) ∧ ¬ (z ≤ α)}`. -/
def variablePart (P : Type*) [PartialOrder P] (α β : P) : Set P :=
  {z : P | ¬ α ≤ z ∧ ¬ β ≤ z ∧ ¬ z ≤ α}

lemma variablePart_def (P : Type*) [PartialOrder P] (α β : P) :
    variablePart P α β = {z : P | ¬ α ≤ z ∧ ¬ β ≤ z ∧ ¬ z ≤ α} := by
  rw [variablePart]

@[simp] lemma mem_variablePart_iff {P : Type*} [PartialOrder P] {α β z : P} :
    z ∈ variablePart P α β ↔ ¬ α ≤ z ∧ ¬ β ≤ z ∧ ¬ z ≤ α :=
  Iff.rfl

theorem variablePart_eq_sdiff (P : Type*) [PartialOrder P] (α β : P) :
    variablePart P α β = completeIdeal P α β \ constantIdeal P α := by
  ext z
  simp only [mem_variablePart_iff, Set.mem_sdiff, mem_completeIdeal_iff, mem_constantIdeal_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, fun hz ↦ h3 hz.le⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, h2, fun hz ↦ ?_⟩
    rcases lt_or_eq_of_le hz with hlt | rfl
    · exact h3 hlt
    · exact h1 le_rfl

/-! ### Partition posets, two-row diagrams, and bounded-difference filter -/

/-- The cell poset `P_λ` of a Young diagram `λ`, inheriting the coordinatewise partial order on
`ℕ × ℕ` and canonical `Fintype` structure from `lam.cells`. -/
abbrev CellPoset (lam : YoungDiagram) := ↥lam.cells

/-- The skew cell poset `P_{λ / μ}` of cells in `λ \ μ`. -/
abbrev SkewCellPoset (μ lam : YoungDiagram) := ↥(lam.cells \ μ.cells)

/-- Antitonicity of the two-element row-length vector `![lam₁, lam₂]` when `lam₂ ≤ lam₁`. -/
lemma antitone_twoRowVec {lam₁ lam₂ : ℕ} (h : lam₂ ≤ lam₁) :
    Antitone ![lam₁, lam₂] := by
  intro i j hij
  match i, j with
  | 0, 0 => exact le_rfl
  | 0, 1 => exact h
  | 1, 0 => exact absurd hij (by decide)
  | 1, 1 => exact le_rfl

/-- The two-row Young diagram `(lam₁, lam₂)` for `lam₂ ≤ lam₁`. -/
def twoRowDiagram (lam₁ lam₂ : ℕ) (h : lam₂ ≤ lam₁) : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![lam₁, lam₂] (antitone_twoRowVec h)

lemma twoRowDiagram_def (lam₁ lam₂ : ℕ) (h : lam₂ ≤ lam₁) :
    twoRowDiagram lam₁ lam₂ h = YoungDiagram.ofRowLensFin ![lam₁, lam₂] (antitone_twoRowVec h) := by
  rw [twoRowDiagram]

@[simp] lemma rowLen_twoRowDiagram_zero (lam₁ lam₂ : ℕ) (h : lam₂ ≤ lam₁) :
    (twoRowDiagram lam₁ lam₂ h).rowLen 0 = lam₁ := by
  simpa [twoRowDiagram_def] using
    YoungDiagram.rowLen_ofRowLensFin ![lam₁, lam₂] (antitone_twoRowVec h) ⟨0, by decide⟩

@[simp] lemma rowLen_twoRowDiagram_one (lam₁ lam₂ : ℕ) (h : lam₂ ≤ lam₁) :
    (twoRowDiagram lam₁ lam₂ h).rowLen 1 = lam₂ := by
  simpa [twoRowDiagram_def] using
    YoungDiagram.rowLen_ofRowLensFin ![lam₁, lam₂] (antitone_twoRowVec h) ⟨1, by decide⟩

@[simp] lemma rowLen_twoRowDiagram_of_ge_two (lam₁ lam₂ : ℕ) (h : lam₂ ≤ lam₁)
    {i : ℕ} (hi : 2 ≤ i) :
    (twoRowDiagram lam₁ lam₂ h).rowLen i = 0 := by
  rw [twoRowDiagram_def]
  exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le ![lam₁, lam₂] (antitone_twoRowVec h) hi

@[simp] lemma mem_twoRowDiagram (lam₁ lam₂ : ℕ) (h : lam₂ ≤ lam₁) (c : ℕ × ℕ) :
    c ∈ twoRowDiagram lam₁ lam₂ h ↔ (c.1 = 0 ∧ c.2 < lam₁) ∨ (c.1 = 1 ∧ c.2 < lam₂) := by
  rw [YoungDiagram.mem_iff_lt_rowLen]
  rcases c with ⟨i, j⟩
  match i with
  | 0 => simp [rowLen_twoRowDiagram_zero]
  | 1 => simp [rowLen_twoRowDiagram_one]
  | n + 2 =>
    have hge : 2 ≤ n + 2 := by omega
    simp [rowLen_twoRowDiagram_of_ge_two lam₁ lam₂ h hge]

lemma colLen_twoRowDiagram_zero_le (lam₁ lam₂ : ℕ) (h : lam₂ ≤ lam₁) :
    (twoRowDiagram lam₁ lam₂ h).colLen 0 ≤ 2 := by
  rw [twoRowDiagram_def]
  exact YoungDiagram.colLen_zero_ofRowLensFin_le ![lam₁, lam₂] (antitone_twoRowVec h)

@[simp] lemma colLen_twoRowDiagram_zero (lam₁ lam₂ : ℕ) (h : lam₂ ≤ lam₁) :
    (twoRowDiagram lam₁ lam₂ h).colLen 0 =
      if 0 < lam₂ then 2 else if 0 < lam₁ then 1 else 0 := by
  have hle : (twoRowDiagram lam₁ lam₂ h).colLen 0 ≤ 2 := colLen_twoRowDiagram_zero_le lam₁ lam₂ h
  split_ifs with h2 h1
  · have hmem : (1, 0) ∈ twoRowDiagram lam₁ lam₂ h := by simp [h2]
    have hlt : 1 < (twoRowDiagram lam₁ lam₂ h).colLen 0 :=
      (YoungDiagram.mem_iff_lt_colLen).mp hmem
    omega
  · have hnot1 : (1, 0) ∉ twoRowDiagram lam₁ lam₂ h := by simp [h2]
    have hle1 : (twoRowDiagram lam₁ lam₂ h).colLen 0 ≤ 1 := by
      by_contra hgt
      push Not at hgt
      exact hnot1 ((YoungDiagram.mem_iff_lt_colLen).mpr hgt)
    have hmem : (0, 0) ∈ twoRowDiagram lam₁ lam₂ h := by simp [h1]
    have hlt : 0 < (twoRowDiagram lam₁ lam₂ h).colLen 0 :=
      (YoungDiagram.mem_iff_lt_colLen).mp hmem
    omega
  · have hnot0 : (0, 0) ∉ twoRowDiagram lam₁ lam₂ h := by simp [h1]
    by_contra hne
    have hpos : 0 < (twoRowDiagram lam₁ lam₂ h).colLen 0 := Nat.pos_of_ne_zero hne
    exact hnot0 ((YoungDiagram.mem_iff_lt_colLen).mpr hpos)

@[simp] lemma card_twoRowDiagram (lam₁ lam₂ : ℕ) (h : lam₂ ≤ lam₁) :
    (twoRowDiagram lam₁ lam₂ h).card = lam₁ + lam₂ := by
  rw [twoRowDiagram_def, YoungDiagram.card_ofRowLensFin]
  simp [Fin.sum_univ_two]

@[simp] lemma twoRowDiagram_le_iff {μ₁ μ₂ lam₁ lam₂ : ℕ}
    (hμ : μ₂ ≤ μ₁) (hlam : lam₂ ≤ lam₁) :
    twoRowDiagram μ₁ μ₂ hμ ≤ twoRowDiagram lam₁ lam₂ hlam ↔ μ₁ ≤ lam₁ ∧ μ₂ ≤ lam₂ := by
  constructor
  · intro hle
    refine ⟨?_, ?_⟩
    · by_contra hgt
      push Not at hgt
      have hmem : (0, lam₁) ∈ twoRowDiagram μ₁ μ₂ hμ := by simp [hgt]
      have hmem' : (0, lam₁) ∈ twoRowDiagram lam₁ lam₂ hlam := hle hmem
      simp at hmem'
    · by_contra hgt
      push Not at hgt
      have hmem : (1, lam₂) ∈ twoRowDiagram μ₁ μ₂ hμ := by simp [hgt]
      have hmem' : (1, lam₂) ∈ twoRowDiagram lam₁ lam₂ hlam := hle hmem
      simp at hmem'
  · rintro ⟨h1, h2⟩ c hc
    rw [mem_twoRowDiagram] at hc ⊢
    rcases hc with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · exact Or.inl ⟨hi, lt_of_lt_of_le hj h1⟩
    · exact Or.inr ⟨hi, lt_of_lt_of_le hj h2⟩

/-- The one-row Young diagram `(a)`. -/
def oneRowDiagram (a : ℕ) : YoungDiagram :=
  twoRowDiagram a 0 (Nat.zero_le a)

lemma oneRowDiagram_def (a : ℕ) : oneRowDiagram a = twoRowDiagram a 0 (Nat.zero_le a) := by
  rw [oneRowDiagram]

@[simp] lemma mem_oneRowDiagram (a : ℕ) (c : ℕ × ℕ) :
    c ∈ oneRowDiagram a ↔ c.1 = 0 ∧ c.2 < a := by
  simp [oneRowDiagram_def]

@[simp] lemma rowLen_oneRowDiagram (a i : ℕ) :
    (oneRowDiagram a).rowLen i = if i = 0 then a else 0 := by
  rw [oneRowDiagram_def]
  match i with
  | 0 => simp
  | 1 => simp
  | n + 2 =>
    have hge : 2 ≤ n + 2 := by omega
    simp [rowLen_twoRowDiagram_of_ge_two a 0 (Nat.zero_le a) hge]

@[simp] lemma card_oneRowDiagram (a : ℕ) : (oneRowDiagram a).card = a := by
  simp [oneRowDiagram_def]

@[simp] lemma oneRowDiagram_le_twoRowDiagram_iff {a lam₁ lam₂ : ℕ} (h : lam₂ ≤ lam₁) :
    oneRowDiagram a ≤ twoRowDiagram lam₁ lam₂ h ↔ a ≤ lam₁ := by
  simp [oneRowDiagram_def]

/-- The filter on `ℕ × ℕ` sending `λ₂ → ∞` while constraining `λ₂ ≤ λ₁ ≤ λ₂ + r`. -/
def boundedDiffFilter (r : ℕ) : Filter (ℕ × ℕ) :=
  Filter.comap Prod.snd Filter.atTop ⊓
    Filter.principal {p : ℕ × ℕ | p.2 ≤ p.1 ∧ p.1 ≤ p.2 + r}

lemma boundedDiffFilter_def (r : ℕ) :
    boundedDiffFilter r =
      Filter.comap Prod.snd Filter.atTop ⊓
        Filter.principal {p : ℕ × ℕ | p.2 ≤ p.1 ∧ p.1 ≤ p.2 + r} := by
  rw [boundedDiffFilter]

lemma mem_boundedDiffFilter_iff (r : ℕ) {s : Set (ℕ × ℕ)} :
    s ∈ boundedDiffFilter r ↔
      ∃ N : ℕ, ∀ lam₁ lam₂ : ℕ, N ≤ lam₂ → lam₂ ≤ lam₁ → lam₁ ≤ lam₂ + r → (lam₁, lam₂) ∈ s := by
  rw [boundedDiffFilter_def, Filter.mem_inf_principal]
  simp only [Filter.mem_comap, Filter.mem_atTop_sets]
  constructor
  · rintro ⟨t, ⟨N, hN⟩, hsub⟩
    refine ⟨N, fun lam₁ lam₂ h2 hle hbd ↦ ?_⟩
    exact hsub (hN lam₂ h2) ⟨hle, hbd⟩
  · rintro ⟨N, hN⟩
    refine ⟨Set.Ici N, ⟨N, fun b hb ↦ hb⟩, ?_⟩
    rintro ⟨lam₁, lam₂⟩ h2 ⟨hle, hbd⟩
    exact hN lam₁ lam₂ h2 hle hbd

lemma eventually_boundedDiffFilter_iff (r : ℕ) {p : ℕ × ℕ → Prop} :
    (∀ᶠ x in boundedDiffFilter r, p x) ↔
      ∃ N : ℕ, ∀ lam₁ lam₂ : ℕ, N ≤ lam₂ → lam₂ ≤ lam₁ → lam₁ ≤ lam₂ + r → p (lam₁, lam₂) :=
  mem_boundedDiffFilter_iff r

lemma tendsto_boundedDiffFilter_iff {α : Type*} (r : ℕ) {f : ℕ × ℕ → α} {l : Filter α} :
    Filter.Tendsto f (boundedDiffFilter r) l ↔
      ∀ s ∈ l, ∃ N : ℕ, ∀ lam₁ lam₂ : ℕ,
        N ≤ lam₂ → lam₂ ≤ lam₁ → lam₁ ≤ lam₂ + r → f (lam₁, lam₂) ∈ s := by
  rw [Filter.tendsto_def]
  exact forall₂_congr fun s _ ↦ mem_boundedDiffFilter_iff r

instance boundedDiffFilter_neBot (r : ℕ) : (boundedDiffFilter r).NeBot := by
  rw [Filter.neBot_iff]
  intro hbot
  have hmem : (∅ : Set (ℕ × ℕ)) ∈ boundedDiffFilter r := by rw [hbot]; trivial
  obtain ⟨N, hN⟩ := (mem_boundedDiffFilter_iff r).mp hmem
  exact hN N N le_rfl le_rfl (Nat.le_add_right N r)

end

end Papers.arxiv_2501_11073
