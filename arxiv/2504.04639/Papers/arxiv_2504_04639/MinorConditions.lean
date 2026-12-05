module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Larrauri, "Ineffectiveness for
   Search and Undecidability of PCSP Meta-Problems", arXiv:2504.04639,
   https://arxiv.org/abs/2504.04639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04639.Minions
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Quotient

/-!
# Descriptions, Interpretations, Exponential Minions, Minor Conditions, and Patterns

This module formalizes Section 2 ("Minor Conditions") and Section 5 ("Main Definitions") of
Larrauri (`arXiv:2504.04639`, `main.tex:451-962`):

- Multi-sorted primitive positive formulas (`PPFormula`), minor conditions (`MinorCondition`),
  satisfaction (`Satisfies`, `SatisfiesClosed`), satisfying assignments (`MinorAssignment`),
  and the promise minor condition problem (`PMC`, `sPMC`).
- Section 5.1: Minion properties (`MinionProp`), descriptions (`Description`), description
  equivalence (`descEquiv`), quotient minions (`quotMinion`), `D`-stability (`IsDescStable`),
  internality at arity `h` (`IsInternal`), internal references (`IsInternalRef`), internal
  definitions (`IsInternalDef`), and **Lemma `le:internal_criterion`**
  (`isInternal_of_internalRef`).
- Section 5.2: `Σ`-interpretations over a minion (`Interpretation`), quotient interpretations
  (`quotInterp`), restricted interpretations (`restrictInterp`), global induced structures
  (`globalStruct`), local induced structures (`localStruct`),
  **Observation `obs:restricted_interpretation`** (`globalStruct_disjointUnion_iso`,
  `localStruct_disjointUnion_eq`), and **Lemma `le:local_structure_quotient`**
  (`localStruct_quotInterp_eq`, `localStruct_subset_of_partialHom`).
- Section 5.3: Exponential minions `C^I` (`expMinion`), canonical projection `pj` (`canonProj`),
  **Lemma `lem:hom_to_power_minion`** (`hasMinionHom_expMinion_of_hasHom`,
  `relHom_of_partialHom_expMinion`), and **Lemma `lem:hom_to_power_minion_disjoint_union`**
  (`hasMinionHom_expMinion_disjointUnion`, `relHom_of_partialHom_expMinion_disjointUnion`).
- Section 5.4: Patterns (`Pattern`) and the algebraic core of **Lemma `le:patterns`**
  (`relHom_of_pattern_assignment`, paired with its polynomial-time reduction wrapper in
  `Complexity.lean`).
-/

public section

namespace Papers.arxiv_2504_04639

open Turing.MultiTapeTM

/-! ### Multi-Sorted Primitive Positive Formulas and Minor Conditions (`main.tex:451-458`) -/

/-- A minor identity `x_i = x_j^π` between variables indexed by `V` with assigned positive arities
`ar : V → ℕ+`: `i` has arity `ar i`, `j` has arity `ar j`, and `π : Fin (ar j) → Fin (ar i)`. -/
structure MinorEq {V : Type*} (ar : V → ℕ+) where
  /-- Left-hand variable index. -/
  lhs : V
  /-- Right-hand variable index. -/
  rhs : V
  /-- Minor map `π : Fin (ar rhs) → Fin (ar lhs)`. -/
  map : Fin (ar rhs) → Fin (ar lhs)

/-- A primitive positive formula `Φ(x)` in `L_MC` with one free variable `x` of arity `freeAr`,
presented in prenex-conjunctive normal form `∃ y_1 ... y_k, ⋀ eqns` over variable index type
`Option (Fin numBound)` where `none` is the free variable `x` and `some i` is the `i`-th bound
variable. Every pp-formula in `L_MC` is equivalent to one in this form by introducing existential
variables for subterms, with the same maximum arity. -/
structure PPFormula1 (freeAr : ℕ+) where
  /-- Number of existentially quantified variables. -/
  numBound : ℕ
  /-- Arities of the existentially quantified variables. -/
  boundAr : Fin numBound → ℕ+
  /-- Conjunction of minor identities on `Option (Fin numBound)` (`none` = free variable). -/
  eqns : List (MinorEq (fun v : Option (Fin numBound) => Option.elim v freeAr boundAr))

/-- Arity of each variable in `Φ : PPFormula1 freeAr`. -/
@[expose] def PPFormula1.varAr {freeAr : ℕ+} (Φ : PPFormula1 freeAr)
    (v : Option (Fin Φ.numBound)) : ℕ+ :=
  Option.elim v freeAr Φ.boundAr

/-- The arity of `Φ` is at most `h` if the free variable and all bound variables have
arity `≤ h`. -/
@[expose] def PPFormula1.ArityLe {freeAr : ℕ+} (Φ : PPFormula1 freeAr) (h : ℕ+) : Prop :=
  freeAr ≤ h ∧ ∀ i : Fin Φ.numBound, Φ.boundAr i ≤ h

/-- Satisfaction `M ⊨ Φ(f)` of a unary pp-formula `Φ(x)` at `f ∈ M(freeAr)`. -/
@[expose] def PPFormula1.Satisfies {freeAr : ℕ+} (M : Minion) (Φ : PPFormula1 freeAr)
    (f : M.Elem freeAr) : Prop :=
  ∃ assign : (i : Fin Φ.numBound) → M.Elem (Φ.boundAr i),
    let val : (v : Option (Fin Φ.numBound)) → M.Elem (Option.elim v freeAr Φ.boundAr) :=
      fun v => match v with | none => f | some i => assign i
    ∀ e ∈ Φ.eqns, val e.lhs = M.minor (val e.rhs) e.map

/-- Partial minion homomorphisms up to arity `h` preserve satisfaction of pp-formulas of arity
at most `h`. -/
theorem PPFormula1.satisfies_map_partialHom {M N : Minion} {h freeAr : ℕ+}
    (F : PartialMinionHom M N h) (Φ : PPFormula1 freeAr) (hΦ : Φ.ArityLe h)
    {f : M.Elem freeAr} (hsat : Φ.Satisfies M f) :
    Φ.Satisfies N (F.toFun hΦ.1 f) := by
  obtain ⟨assign, hassign⟩ := hsat
  refine ⟨fun i => F.toFun (hΦ.2 i) (assign i), fun e he => ?_⟩
  let valM : (v : Option (Fin Φ.numBound)) → M.Elem (Option.elim v freeAr Φ.boundAr) :=
    fun v => match v with | none => f | some i => assign i
  let arLe : ∀ v : Option (Fin Φ.numBound), Option.elim v freeAr Φ.boundAr ≤ h :=
    fun v => match v with | none => hΦ.1 | some i => hΦ.2 i
  have hval : ∀ v : Option (Fin Φ.numBound),
      (match v with | none => F.toFun hΦ.1 f | some i => F.toFun (hΦ.2 i) (assign i) :
        N.Elem (Option.elim v freeAr Φ.boundAr)) = F.toFun (arLe v) (valM v) := by
    intro v; cases v <;> rfl
  change (match e.lhs with
      | none => F.toFun hΦ.1 f | some i => F.toFun (hΦ.2 i) (assign i) :
        N.Elem (Option.elim e.lhs freeAr Φ.boundAr)) =
    N.minor (match e.rhs with
      | none => F.toFun hΦ.1 f | some i => F.toFun (hΦ.2 i) (assign i) :
        N.Elem (Option.elim e.rhs freeAr Φ.boundAr)) e.map
  rw [hval e.lhs, hval e.rhs, ← F.map_minor (arLe e.rhs) (arLe e.lhs) (valM e.rhs) e.map]
  exact congrArg (F.toFun (arLe e.lhs)) (hassign e he)

/-- Minion homomorphisms preserve satisfaction of all pp-formulas. -/
theorem PPFormula1.satisfies_map_hom {M N : Minion} {freeAr : ℕ+}
    (F : MinionHom M N) (Φ : PPFormula1 freeAr) {f : M.Elem freeAr} (hsat : Φ.Satisfies M f) :
    Φ.Satisfies N (F.toFun f) := by
  obtain ⟨assign, hassign⟩ := hsat
  refine ⟨fun i => F.toFun (assign i), fun e he => ?_⟩
  let valM : (v : Option (Fin Φ.numBound)) → M.Elem (Option.elim v freeAr Φ.boundAr) :=
    fun v => match v with | none => f | some i => assign i
  have hval : ∀ v : Option (Fin Φ.numBound),
      (match v with | none => F.toFun f | some i => F.toFun (assign i) :
        N.Elem (Option.elim v freeAr Φ.boundAr)) = F.toFun (valM v) := by
    intro v; cases v <;> rfl
  change (match e.lhs with | none => F.toFun f | some i => F.toFun (assign i) :
        N.Elem (Option.elim e.lhs freeAr Φ.boundAr)) =
    N.minor (match e.rhs with | none => F.toFun f | some i => F.toFun (assign i) :
        N.Elem (Option.elim e.rhs freeAr Φ.boundAr)) e.map
  rw [hval e.lhs, hval e.rhs, ← F.map_minor (valM e.rhs) e.map]
  exact congrArg F.toFun (hassign e he)

/-- A closed minor condition of arity bounded by `h : ℕ+`: `k` existentially quantified variables
of positive arities `≤ h` and a finite list of minor identities `x_i = x_j^π`
(`main.tex:454-458`, `1151`). -/
structure MinorCondition (h : ℕ+) where
  /-- Number of existentially quantified variables. -/
  numVars : ℕ
  /-- Arity of each variable (bounded by `h`). -/
  varAr : Fin numVars → {n : ℕ+ // n ≤ h}
  /-- List of minor identities `x_lhs = x_rhs^map`. -/
  eqns : List (MinorEq (fun i : Fin numVars => (varAr i).val))

/-- A satisfying assignment of a minor condition `Φ` in a minion `M` (`main.tex:456`). -/
structure MinorAssignment {h : ℕ+} (Φ : MinorCondition h) (M : Minion) where
  /-- Image of each existentially quantified variable in `M`. -/
  val : (i : Fin Φ.numVars) → M.Elem (Φ.varAr i).val
  /-- Every minor identity holds in `M`. -/
  sat : ∀ e ∈ Φ.eqns, val e.lhs = M.minor (val e.rhs) e.map

/-- Satisfaction `M ⊨ Φ` of a closed minor condition `Φ` in `M`. -/
@[expose] def MinorCondition.Satisfiable {h : ℕ+} (M : Minion) (Φ : MinorCondition h) : Prop :=
  Nonempty (MinorAssignment Φ M)

/-- Push a satisfying assignment forward along a partial minion homomorphism up to arity `h`. -/
def MinorAssignment.mapPartial {h : ℕ+} {Φ : MinorCondition h} {M N : Minion}
    (F : PartialMinionHom M N h) (a : MinorAssignment Φ M) : MinorAssignment Φ N where
  val i := F.toFun (Φ.varAr i).2 (a.val i)
  sat e he := by
    rw [a.sat e he, F.map_minor (Φ.varAr e.rhs).2 (Φ.varAr e.lhs).2]

/-- Push a satisfying assignment forward along a minion homomorphism. -/
def MinorAssignment.mapHom {h : ℕ+} {Φ : MinorCondition h} {M N : Minion}
    (F : MinionHom M N) (a : MinorAssignment Φ M) : MinorAssignment Φ N :=
  a.mapPartial (F.toPartial h)

@[simp] theorem MinorAssignment.mapHom_val {h : ℕ+} {Φ : MinorCondition h} {M N : Minion}
    (F : MinionHom M N) (a : MinorAssignment Φ M) (i : Fin Φ.numVars) :
    (a.mapHom F).val i = F.toFun (a.val i) := by rfl

/-! ### Section 5.1: Descriptions and Quotient Minions (`main.tex:667-710`) -/

/-- A property over a minion `M` is a pair `(ar, pred)` where `pred ⊆ M(ar)` (`main.tex:669`). -/
structure MinionProp (M : Minion) where
  /-- Arity of the property. -/
  ar : ℕ+
  /-- Subset of `M.Elem ar`. -/
  pred : Set (M.Elem ar)

/-- A description over `M` is a set (family) of properties over `M` (`main.tex:670`). -/
structure Description (M : Minion) where
  /-- Index type of properties in the description. -/
  Idx : Type*
  /-- Properties in the description. -/
  prop : Idx → MinionProp M

/-- A description is finite when its index type is finite. -/
@[expose] def Description.IsFinite {M : Minion} (D : Description M) : Prop :=
  Finite D.Idx

/-- Description equivalence `f₁ ~_D f₂` on `M(n)`: for every `P ∈ D` and every
`π : Fin n → Fin P.ar`, `f₁^π ∈ P ↔ f₂^π ∈ P` (`main.tex:671-672`). -/
@[expose] def descEquiv {M : Minion} (D : Description M) {n : ℕ+} (f₁ f₂ : M.Elem n) : Prop :=
  ∀ (k : D.Idx) (π : Fin n → Fin (D.prop k).ar),
    M.minor f₁ π ∈ (D.prop k).pred ↔ M.minor f₂ π ∈ (D.prop k).pred

theorem descEquiv_refl {M : Minion} (D : Description M) {n : ℕ+} (f : M.Elem n) :
    descEquiv D f f := fun _ _ => Iff.rfl

theorem descEquiv_symm {M : Minion} (D : Description M) {n : ℕ+} {f₁ f₂ : M.Elem n}
    (h : descEquiv D f₁ f₂) : descEquiv D f₂ f₁ := fun k π => (h k π).symm

theorem descEquiv_trans {M : Minion} (D : Description M) {n : ℕ+} {f₁ f₂ f₃ : M.Elem n}
    (h1 : descEquiv D f₁ f₂) (h2 : descEquiv D f₂ f₃) : descEquiv D f₁ f₃ :=
  fun k π => (h1 k π).trans (h2 k π)

/-- Equivalence relation `descSetoid D n` on `M.Elem n`. -/
@[expose] def descSetoid {M : Minion} (D : Description M) (n : ℕ+) : Setoid (M.Elem n) where
  r := descEquiv D
  iseqv := ⟨descEquiv_refl D, descEquiv_symm D, descEquiv_trans D⟩

/-- Description equivalence is compatible with minoring operations (`main.tex:675`). -/
theorem descEquiv_minor {M : Minion} (D : Description M) {n m : ℕ+} {f₁ f₂ : M.Elem n}
    (h : descEquiv D f₁ f₂) (σ : Fin n → Fin m) :
    descEquiv D (M.minor f₁ σ) (M.minor f₂ σ) := by
  intro k π
  rw [← M.minor_comp, ← M.minor_comp]
  exact h k (π ∘ σ)

/-- The quotient minion `M / D` (`main.tex:674-675`). -/
@[expose] def quotMinion {M : Minion} (D : Description M) : Minion where
  Elem n := Quotient (descSetoid D n)
  minor q π := Quotient.liftOn q (fun f => Quotient.mk (descSetoid D _) (M.minor f π))
    (fun _ _ h => Quotient.sound (descEquiv_minor D h π))
  minor_id q := Quotient.inductionOn q fun f => by
    change Quotient.mk (descSetoid D _) (M.minor f id) = Quotient.mk (descSetoid D _) f
    rw [M.minor_id]
  minor_comp q π₁ π₂ := Quotient.inductionOn q fun f => by
    change Quotient.mk (descSetoid D _) (M.minor f (π₁ ∘ π₂)) =
      Quotient.mk (descSetoid D _) (M.minor (M.minor f π₂) π₁)
    rw [M.minor_comp]

/-- Canonical quotient projection `M → M / D`. -/
@[expose] def quotMk {M : Minion} (D : Description M) : MinionHom M (quotMinion D) where
  toFun f := Quotient.mk (descSetoid D _) f
  map_minor _ _ := rfl

/-- Exact equality characterization in `quotMinion D`. -/
theorem quotMk_eq_iff {M : Minion} (D : Description M) {n : ℕ+} {f₁ f₂ : M.Elem n} :
    (quotMk D).toFun f₁ = (quotMk D).toFun f₂ ↔ descEquiv D f₁ f₂ :=
  Quotient.eq (r := descSetoid D n)

/-- If `D` is finite, then `M / D` is locally finite (`main.tex:675`). -/
theorem quotMinion_isLocallyFinite {M : Minion} {D : Description M} (hD : D.IsFinite) :
    (quotMinion D).IsLocallyFinite := by
  classical
  have : Finite D.Idx := hD
  intro n
  let sig : (quotMinion D).Elem n → ((k : D.Idx) → (Fin n → Fin (D.prop k).ar) → Prop) :=
    Quotient.lift
      (fun f k π => M.minor f π ∈ (D.prop k).pred)
      (fun _ _ h => by funext k π; exact propext (h k π))
  have hinj : Function.Injective sig := by
    intro q₁ q₂ h
    refine Quotient.inductionOn₂ q₁ q₂ (fun f₁ f₂ h => Quotient.sound fun k π => ?_) h
    exact eq_iff_iff.mp (congrFun (congrFun h k) π)
  exact Finite.of_injective sig hinj

/-- Quotient of a property `Q` in `M / D`: `{ ⟨f⟩ | f ∈ Q }`. -/
@[expose] def MinionProp.quot {M : Minion} (Q : MinionProp M) (D : Description M) :
    MinionProp (quotMinion D) where
  ar := Q.ar
  pred := {q | ∃ f ∈ Q.pred, (quotMk D).toFun f = q}

/-- A property `Q` is `D`-stable if `f ~_D g` and `f ∈ Q` imply `g ∈ Q` (`main.tex:678-679`). -/
@[expose] def IsDescStable {M : Minion} (D : Description M) (Q : MinionProp M) : Prop :=
  ∀ {f g : M.Elem Q.ar}, descEquiv D f g → f ∈ Q.pred → g ∈ Q.pred

/-- For a `D`-stable property `Q`, `⟨f⟩ ∈ Q / D ↔ f ∈ Q`. -/
theorem mem_quot_iff_of_isDescStable {M : Minion} {D : Description M} {Q : MinionProp M}
    (hQ : IsDescStable D Q) (f : M.Elem Q.ar) :
    (quotMk D).toFun f ∈ (Q.quot D).pred ↔ f ∈ Q.pred := by
  constructor
  · rintro ⟨g, hg, hgf⟩
    exact hQ ((quotMk_eq_iff D).mp hgf) hg
  · intro hf
    exact ⟨f, hf, rfl⟩

/-- Every property appearing directly in `D` is `D`-stable. -/
theorem isDescStable_of_mem_desc {M : Minion} (D : Description M) (k : D.Idx) :
    IsDescStable D (D.prop k) := by
  intro f g hfg hf
  have h := hfg k id
  rw [M.minor_id, M.minor_id] at h
  exact h.mp hf

/-- A property `Q` is internal at arity `h` w.r.t. `D` if `Q.ar ≤ h`, `Q` is `D`-stable, and
every partial homomorphism `F : M ⇀^h M / D` maps `Q` into `Q / D` (`main.tex:680-683`). -/
@[expose] def IsInternal {M : Minion} (D : Description M) (h : ℕ+) (Q : MinionProp M) : Prop :=
  Q.ar ≤ h ∧ IsDescStable D Q ∧
    ∀ (F : PartialMinionHom M (quotMinion D) h) (f : M.Elem Q.ar) (hQ : Q.ar ≤ h),
      f ∈ Q.pred → F.toFun hQ f ∈ (Q.quot D).pred

/-- An internal reference to `Q` w.r.t. `D` is a unary pp-formula `Φ(x)` such that
`M / D ⊨ Φ(q) → q ∈ Q / D` (`main.tex:685-689`). -/
@[expose] def IsInternalRef {M : Minion} (D : Description M) (Q : MinionProp M)
    (Φ : PPFormula1 Q.ar) : Prop :=
  ∀ q : (quotMinion D).Elem Q.ar, Φ.Satisfies (quotMinion D) q → q ∈ (Q.quot D).pred

/-- **Lemma `le:internal_criterion`** (`main.tex:692-700`): If `Q` is `D`-stable, `Q.ar ≤ h`,
and every `f ∈ Q` satisfies some internal reference `φ_f` of arity `≤ h` in `M`, then `Q` is
internal at arity `h` w.r.t. `D`. -/
theorem isInternal_of_internalRef {M : Minion} {D : Description M} {Q : MinionProp M} {h : ℕ+}
    (hQle : Q.ar ≤ h) (hstab : IsDescStable D Q)
    (href : ∀ f ∈ Q.pred, ∃ Φ : PPFormula1 Q.ar,
      Φ.ArityLe h ∧ IsInternalRef D Q Φ ∧ Φ.Satisfies M f) :
    IsInternal D h Q := by
  refine ⟨hQle, hstab, fun F f _ hf => ?_⟩
  obtain ⟨Φ, hΦle, hΦref, hΦsat⟩ := href f hf
  exact hΦref (F.toFun hQle f) (Φ.satisfies_map_partialHom F hΦle hΦsat)

/-- An internal definition of `Q` w.r.t. `D`: an internal reference `Φ` satisfied by every
`f ∈ Q` in `M` (`main.tex:704-708`). -/
def IsInternalDef {M : Minion} (D : Description M) (Q : MinionProp M)
    (Φ : PPFormula1 Q.ar) : Prop :=
  IsInternalRef D Q Φ ∧ ∀ f ∈ Q.pred, Φ.Satisfies M f

/-- Internally definable `D`-stable properties of arity `≤ h` are internal at arity `h`
(`main.tex:709`). -/
theorem isInternal_of_internalDef {M : Minion} {D : Description M} {Q : MinionProp M} {h : ℕ+}
    (hstab : IsDescStable D Q) {Φ : PPFormula1 Q.ar} (hΦle : Φ.ArityLe h)
    (hdef : IsInternalDef D Q Φ) :
    IsInternal D h Q :=
  isInternal_of_internalRef hΦle.1 hstab fun f hf => ⟨Φ, hΦle, hdef.1, hdef.2 f hf⟩

/-! ### Section 5.2: Interpretations over Minions (`main.tex:712-783`) -/

/-- A `Σ`-interpretation `I` over a minion `M` (`main.tex:715`). -/
structure Interpretation (sig : RelSig) (M : Minion) where
  /-- Domain property `U^I ⊆ M(ar U)`. -/
  dom : MinionProp M
  /-- Relation property `R^I ⊆ M(ar R^I)` for each symbol `R ∈ Σ`. -/
  rel : sig.Sym → MinionProp M
  /-- Projection maps `Π^I_{R, i} : Fin (ar R^I) → Fin (ar U^I)`. -/
  proj : (R : sig.Sym) → Fin (sig.ar R) → (Fin (rel R).ar → Fin dom.ar)

/-- Quotient interpretation `I / D` over `M / D` (`main.tex:718-720`). -/
@[expose] def Interpretation.quot {sig : RelSig} {M : Minion} (I : Interpretation sig M)
    (D : Description M) : Interpretation sig (quotMinion D) where
  dom := I.dom.quot D
  rel R := (I.rel R).quot D
  proj := I.proj

/-- Restricted interpretation `I|_{M_j}` on a summand of a disjoint union `⨆_k M_k`
(`main.tex:721-722`). -/
@[expose] def Interpretation.restrictSummand {sig : RelSig} {ι : Type*} {F : ι → Minion}
    (I : Interpretation sig (Minion.disjointUnion F)) (j : ι) : Interpretation sig (F j) where
  dom := ⟨I.dom.ar, {f | (⟨j, f⟩ : (Minion.disjointUnion F).Elem I.dom.ar) ∈ I.dom.pred}⟩
  rel R := ⟨(I.rel R).ar,
    {g | (⟨j, g⟩ : (Minion.disjointUnion F).Elem (I.rel R).ar) ∈ (I.rel R).pred}⟩
  proj := I.proj

theorem Interpretation.restrictSummand_dom {sig : RelSig} {ι : Type*} {F : ι → Minion}
    (I : Interpretation sig (Minion.disjointUnion F)) (j : ι) :
    (I.restrictSummand j).dom =
      ⟨I.dom.ar, {f | (⟨j, f⟩ : (Minion.disjointUnion F).Elem I.dom.ar) ∈ I.dom.pred}⟩ := rfl

theorem Interpretation.restrictSummand_rel {sig : RelSig} {ι : Type*} {F : ι → Minion}
    (I : Interpretation sig (Minion.disjointUnion F)) (j : ι) (R : sig.Sym) :
    (I.restrictSummand j).rel R =
      ⟨(I.rel R).ar,
        {g | (⟨j, g⟩ : (Minion.disjointUnion F).Elem (I.rel R).ar) ∈ (I.rel R).pred}⟩ := rfl

theorem Interpretation.restrictSummand_proj {sig : RelSig} {ι : Type*} {F : ι → Minion}
    (I : Interpretation sig (Minion.disjointUnion F)) (j : ι) (R : sig.Sym) (i : Fin (sig.ar R)) :
    (I.restrictSummand j).proj R i = I.proj R i := rfl

/-- The global `Σ`-structure `S_I` induced by `I` (`main.tex:727-732`). -/
@[expose] def globalStruct {sig : RelSig} {M : Minion} (I : Interpretation sig M) :
    RelStruct sig where
  Dom := {f : M.Elem I.dom.ar // f ∈ I.dom.pred}
  Rel R := {t | ∃ g ∈ (I.rel R).pred, ∀ i : Fin (sig.ar R), (t i).val = M.minor g (I.proj R i)}

/-- Domain `U^{I, f} = { π : Fin n → Fin (ar U^I) | f^π ∈ U^I }` of the local structure
(`main.tex:734-735`). -/
@[expose] def localDom {sig : RelSig} {M : Minion} (I : Interpretation sig M) {n : ℕ+}
    (f : M.Elem n) : Set (Fin n → Fin I.dom.ar) :=
  {π | M.minor f π ∈ I.dom.pred}

/-- The local `Σ`-structure `S_{I, f}` induced by `I` on `f`'s minors (`main.tex:736-741`).
Note: in `main.tex:741`, the tuple of maps is `(Π_{R,1} ∘ σ, ..., Π_{R,k} ∘ σ)` because
`f^(Π_{R,i} ∘ σ) = (f^σ)^(Π_{R,i})`. -/
@[expose] def localStruct {sig : RelSig} {M : Minion} (I : Interpretation sig M) {n : ℕ+}
    (f : M.Elem n) : RelStruct sig where
  Dom := {π : Fin n → Fin I.dom.ar // M.minor f π ∈ I.dom.pred}
  Rel R := {t | ∃ σ : Fin n → Fin (I.rel R).ar,
    M.minor f σ ∈ (I.rel R).pred ∧ ∀ i : Fin (sig.ar R), (t i).val = I.proj R i ∘ σ}

private theorem sigma_cast_mk {ι : Type*} {P : ι → Type*} {j : ι}
    (p : Σ i, P i) (h : p.1 = j) :
    (⟨j, cast (by rw [h]) p.2⟩ : Σ i, P i) = p := by
  rcases p with ⟨j', x⟩
  dsimp only at h
  subst h
  rfl

/-- **Observation `obs:restricted_interpretation` (1)** (`main.tex:745-749`):
For an interpretation `I` over a disjoint union `⨆_j M_j`, `S_I ≅ ⨆_j S_{I|_{M_j}}`. -/
def globalStruct_disjointUnion_iso {sig : RelSig} {ι : Type*} (F : ι → Minion)
    (I : Interpretation sig (Minion.disjointUnion F)) :
    RelIso (globalStruct I)
      (RelStruct.disjointUnion fun j => globalStruct (I.restrictSummand j)) where
  toEquiv :=
    { toFun := fun ⟨⟨j, f⟩, hf⟩ => ⟨j, ⟨f, hf⟩⟩
      invFun := fun ⟨j, ⟨f, hf⟩⟩ => ⟨⟨j, f⟩, hf⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  map_rel_iff R t := by
    constructor
    · rintro ⟨j, s, ⟨g, hg, hgs⟩, ht⟩
      refine ⟨⟨j, g⟩, hg, fun i => ?_⟩
      have hti := congrFun ht i
      have h1 : (t i).val = ⟨j, (s i).val⟩ := by
        rcases hti_eq : t i with ⟨⟨j', f'⟩, hf'⟩
        simp only [Function.comp_apply, Equiv.coe_fn_mk, hti_eq] at hti
        have hj' : j' = j := congrArg Sigma.fst hti
        subst hj'
        have hf : (⟨f', hf'⟩ : (globalStruct (I.restrictSummand j')).Dom) = s i :=
          eq_of_heq (Sigma.mk.inj_iff.mp hti).2
        exact congrArg (Sigma.mk j') (congrArg Subtype.val hf)
      rw [h1, hgs i]
      rfl
    · rintro ⟨⟨j, g⟩, hg, hgt⟩
      have hj : ∀ i, (t i).val.1 = j := fun i => congrArg Sigma.fst (hgt i)
      refine ⟨j, fun i => ⟨cast (by rw [hj i]; rfl) (t i).val.2, ?_⟩, ⟨g, hg, ?_⟩, ?_⟩
      · change (⟨j, cast (by rw [hj i]) (t i).val.2⟩ : (Minion.disjointUnion F).Elem I.dom.ar) ∈
          I.dom.pred
        rw [sigma_cast_mk (t i).val (hj i)]
        exact (t i).2
      · intro i
        have heq : (⟨j, cast (by rw [hj i]) (t i).val.2⟩ :
            (Minion.disjointUnion F).Elem I.dom.ar) = ⟨j, (F j).minor g (I.proj R i)⟩ :=
          (sigma_cast_mk (t i).val (hj i)).trans (hgt i)
        exact eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      · funext i
        rcases ht_eq : t i with ⟨⟨j', f'⟩, hf'⟩
        have hj' : j' = j := by simpa [ht_eq] using hj i
        subst hj'
        simp only [Function.comp_apply, Equiv.coe_fn_mk, ht_eq]
        refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
        have h1 : (⟨j', f'⟩ : (Minion.disjointUnion F).Elem I.dom.ar) =
            ⟨j', cast (by rw [hj i]) (t i).val.2⟩ := by
          have h2 : (t i).val = ⟨j', f'⟩ := congrArg Subtype.val ht_eq
          rw [← h2]
          exact (sigma_cast_mk (t i).val (hj i)).symm
        exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2

/-- **Observation `obs:restricted_interpretation` (2)** (`main.tex:750-751`):
Local structures on a disjoint union coincide with local structures on the summand. -/
theorem localStruct_disjointUnion_eq {sig : RelSig} {ι : Type*} (F : ι → Minion)
    (I : Interpretation sig (Minion.disjointUnion F)) (j : ι) {n : ℕ+} (f : (F j).Elem n) :
    localStruct I (⟨j, f⟩ : (Minion.disjointUnion F).Elem n) =
      localStruct (I.restrictSummand j) f := rfl

/-- `I` is `D`-stable if `U^I` and every `R^I` are `D`-stable (`main.tex:754-755`). -/
@[expose] def Interpretation.IsDescStable {sig : RelSig} {M : Minion} (D : Description M)
    (I : Interpretation sig M) : Prop :=
  _root_.Papers.arxiv_2504_04639.IsDescStable D I.dom ∧
    ∀ R : sig.Sym, _root_.Papers.arxiv_2504_04639.IsDescStable D (I.rel R)

/-- `I` is internal at arity `h` w.r.t. `D` if `U^I` and every `R^I` are internal at arity `h`
(`main.tex:755-756`). -/
@[expose] def Interpretation.IsInternal {sig : RelSig} {M : Minion} (D : Description M) (h : ℕ+)
    (I : Interpretation sig M) : Prop :=
  _root_.Papers.arxiv_2504_04639.IsInternal D h I.dom ∧
    ∀ R : sig.Sym, _root_.Papers.arxiv_2504_04639.IsInternal D h (I.rel R)

theorem Interpretation.IsInternal.isDescStable {sig : RelSig} {M : Minion} {D : Description M}
    {h : ℕ+} {I : Interpretation sig M} (hI : I.IsInternal D h) : I.IsDescStable D :=
  ⟨hI.1.2.1, fun R => (hI.2 R).2.1⟩

/-- **Lemma `le:local_structure_quotient` (1)** (`main.tex:764-765`):
If `I` is `D`-stable, then `S_{I, f} = S_{I/D, ⟨f⟩}` for every `f ∈ M`. -/
theorem localStruct_quotInterp_eq {sig : RelSig} {M : Minion} {D : Description M}
    {I : Interpretation sig M} (hI : I.IsDescStable D) {n : ℕ+} (f : M.Elem n) :
    localStruct (I.quot D) ((quotMk D).toFun f) = localStruct I f := by
  have hdom : (fun π : Fin n → Fin I.dom.ar =>
      (quotMinion D).minor ((quotMk D).toFun f) π ∈ (quotMk D).toFun '' I.dom.pred) =
      (fun π => M.minor f π ∈ I.dom.pred) := by
    funext π
    rw [← (quotMk D).map_minor]
    exact propext (mem_quot_iff_of_isDescStable hI.1 (M.minor f π))
  have hrel : ∀ R : sig.Sym, (fun σ : Fin n → Fin (I.rel R).ar =>
      (quotMinion D).minor ((quotMk D).toFun f) σ ∈ (quotMk D).toFun '' (I.rel R).pred) =
      (fun σ => M.minor f σ ∈ (I.rel R).pred) := fun R => by
    funext σ
    rw [← (quotMk D).map_minor]
    exact propext (mem_quot_iff_of_isDescStable (hI.2 R) (M.minor f σ))
  change RelStruct.mk {π : Fin n → Fin I.dom.ar //
      (quotMinion D).minor ((quotMk D).toFun f) π ∈ (quotMk D).toFun '' I.dom.pred}
    (fun R => {t | ∃ σ : Fin n → Fin (I.rel R).ar,
      (quotMinion D).minor ((quotMk D).toFun f) σ ∈ (quotMk D).toFun '' (I.rel R).pred ∧
      ∀ i : Fin (sig.ar R), (t i).val = I.proj R i ∘ σ}) =
    RelStruct.mk {π : Fin n → Fin I.dom.ar // M.minor f π ∈ I.dom.pred}
      (fun R => {t | ∃ σ : Fin n → Fin (I.rel R).ar,
        M.minor f σ ∈ (I.rel R).pred ∧
        ∀ i : Fin (sig.ar R), (t i).val = I.proj R i ∘ σ})
  generalize hP : (fun π : Fin n → Fin I.dom.ar =>
      (quotMinion D).minor ((quotMk D).toFun f) π ∈ (quotMk D).toFun '' I.dom.pred) = P
  rw [hdom] at hP
  subst hP
  congr 1
  funext R
  ext t
  simp only [Set.mem_ofPred_eq]
  exact exists_congr fun σ => by rw [congrFun (hrel R) σ]

/-- **Lemma `le:local_structure_quotient` (2)** (`main.tex:766-769`):
If `I` is internal at arity `h` w.r.t. `D` and `F : M ⇀^h M / D` is a partial homomorphism,
then for every `f ∈ M(n)` with `n ≤ h`, `S_{I, f}` embeds as a substructure of
`S_{I/D, F(f)}` via the identity inclusion on maps `Fin n → Fin (ar U^I)`. -/
def localStruct_incl_of_partialHom {sig : RelSig} {M : Minion} {D : Description M} {h : ℕ+}
    {I : Interpretation sig M} (hI : I.IsInternal D h)
    (F : PartialMinionHom M (quotMinion D) h) {n : ℕ+} (hn : n ≤ h) (f : M.Elem n) :
    RelHom (localStruct I f) (localStruct (I.quot D) (F.toFun hn f)) where
  toFun π := ⟨π.val, by
    have h1 := hI.1.2.2 F (M.minor f π.val) hI.1.1 π.2
    rw [F.map_minor hn hI.1.1 f π.val] at h1
    exact h1⟩
  map_rel R t ht := by
    obtain ⟨σ, hσ, htσ⟩ := ht
    refine ⟨σ, ?_, fun i => htσ i⟩
    have h1 := (hI.2 R).2.2 F (M.minor f σ) (hI.2 R).1 hσ
    rw [F.map_minor hn (hI.2 R).1 f σ] at h1
    exact h1

/-! ### Section 5.3: The Exponential Minion (`main.tex:788-858`) -/

/-- An `n`-ary element of the exponential minion `C^I`: a pair `(f, χ)` where `f ∈ M(n)` and
`χ : S_{I, f} → C` is a section homomorphism (`main.tex:791-793`). -/
@[ext] structure ExpElem {sig : RelSig} {M : Minion} (I : Interpretation sig M)
    (C : RelStruct sig) (n : ℕ+) where
  /-- Base element `f ∈ M(n)`. -/
  base : M.Elem n
  /-- Section homomorphism `χ : S_{I, f} → C`. -/
  sec : RelHom (localStruct I base) C

/-- Extensionality criterion for elements of the exponential minion `C^I`. -/
theorem expElem_eq {sig : RelSig} {M : Minion} {I : Interpretation sig M}
    {C : RelStruct sig} {n : ℕ+} {e₁ e₂ : ExpElem I C n} (hb : e₁.base = e₂.base)
    (hs : ∀ (π : Fin n → Fin I.dom.ar) (h1 : M.minor e₁.base π ∈ I.dom.pred)
      (h2 : M.minor e₂.base π ∈ I.dom.pred), e₁.sec ⟨π, h1⟩ = e₂.sec ⟨π, h2⟩) : e₁ = e₂ := by
  cases e₁; cases e₂
  dsimp only at hb hs
  subst hb
  congr 1
  apply RelHom.ext
  funext ⟨π, h⟩
  exact hs π h h

/-- Minoring on `C^I`: `(f, χ)^π = (f^π, γ ↦ χ(γ ∘ π))` (`main.tex:794`). -/
@[expose] def ExpElem.minor {sig : RelSig} {M : Minion} {I : Interpretation sig M}
    {C : RelStruct sig} {n m : ℕ+} (e : ExpElem I C n) (π : Fin n → Fin m) : ExpElem I C m where
  base := M.minor e.base π
  sec :=
    { toFun := fun γ => e.sec ⟨γ.val ∘ π, by rw [M.minor_comp]; exact γ.2⟩
      map_rel := fun R t ht => by
        obtain ⟨σ, hσ, htσ⟩ := ht
        have hrel : (fun i => ⟨(t i).val ∘ π, by rw [M.minor_comp]; exact (t i).2⟩) ∈
            (localStruct I e.base).Rel R := by
          refine ⟨σ ∘ π, ?_, fun i => ?_⟩
          · rw [M.minor_comp]; exact hσ
          · change (t i).val ∘ π = I.proj R i ∘ (σ ∘ π)
            rw [htσ i]; rfl
        exact e.sec.map_rel R _ hrel }

/-- The exponential minion `C^I` (`main.tex:791-795`). -/
@[expose] def expMinion {sig : RelSig} {M : Minion} (I : Interpretation sig M)
    (C : RelStruct sig) : Minion where
  Elem n := ExpElem I C n
  minor e π := e.minor π
  minor_id e := expElem_eq (M.minor_id e.base) fun _ _ _ => rfl
  minor_comp e π₁ π₂ := expElem_eq (M.minor_comp e.base π₁ π₂) fun _ _ _ => rfl

theorem ExpElem.minor_sec_apply {sig : RelSig} {M : Minion} {I : Interpretation sig M}
    {C : RelStruct sig} {n m : ℕ+} (e : ExpElem I C n) (π : Fin n → Fin m)
    (γ : (localStruct I (M.minor e.base π)).Dom) :
    (e.minor π).sec γ = e.sec ⟨γ.val ∘ π, by rw [M.minor_comp]; exact γ.2⟩ := rfl

theorem expMinion_minor {sig : RelSig} {M : Minion} (I : Interpretation sig M)
    (C : RelStruct sig) {n m : ℕ+} (e : ExpElem I C n) (π : Fin n → Fin m) :
    (expMinion I C).minor e π = e.minor π := rfl

/-- First-coordinate projection `C^I → M` is a minion homomorphism. -/
@[expose] def expMinionFst {sig : RelSig} {M : Minion} (I : Interpretation sig M)
    (C : RelStruct sig) : MinionHom (expMinion I C) M where
  toFun e := e.base
  map_minor _ _ := rfl

@[simp] theorem expMinionFst_toFun {sig : RelSig} {M : Minion} (I : Interpretation sig M)
    (C : RelStruct sig) {n : ℕ+} (e : ExpElem I C n) :
    (expMinionFst I C).toFun e = e.base := rfl

/-- If `M` is locally finite and `C` has finite universe, then `C^I` is locally finite. -/
theorem expMinion_isLocallyFinite {sig : RelSig} {M : Minion} (I : Interpretation sig M)
    (C : RelStruct sig) (hM : M.IsLocallyFinite) (hC : Finite C.Dom) :
    (expMinion I C).IsLocallyFinite := by
  classical
  have : Finite C.Dom := hC
  intro n
  have : Finite (M.Elem n) := hM n
  have : ∀ f : M.Elem n, Finite (localStruct I f).Dom := fun _ => Subtype.finite
  let emb : ExpElem I C n → Σ f : M.Elem n, (localStruct I f).Dom → C.Dom :=
    fun e => ⟨e.base, e.sec.toFun⟩
  have hinj : Function.Injective emb := by
    intro e₁ e₂ h
    have hb : e₁.base = e₂.base := congrArg Sigma.fst h
    cases e₁ with
    | mk b₁ s₁ =>
      cases e₂ with
      | mk b₂ s₂ =>
        dsimp only at hb
        subst hb
        have hs : s₁.toFun = s₂.toFun := eq_of_heq (Sigma.mk.inj_iff.mp h).2
        congr 1
        exact RelHom.ext hs
  exact Finite.of_injective emb hinj

/-- The canonical projection `pj : C^I ⇀ C` defined on pairs `(f, χ)` with `f ∈ U^I`, sending
`(f, χ)` to `χ(id)` (`main.tex:795`). -/
def canonProj {sig : RelSig} {M : Minion} {I : Interpretation sig M} {C : RelStruct sig}
    (e : ExpElem I C I.dom.ar) (he : e.base ∈ I.dom.pred) : C.Dom :=
  e.sec ⟨id, by rw [M.minor_id]; exact he⟩

private theorem canonProj_congr {sig : RelSig} {M : Minion} {I : Interpretation sig M}
    {C : RelStruct sig} {e₁ e₂ : ExpElem I C I.dom.ar}
    (h1 : e₁.base ∈ I.dom.pred) (h2 : e₂.base ∈ I.dom.pred) (he : e₁ = e₂) :
    canonProj e₁ h1 = canonProj e₂ h2 := by
  subst he; rfl

/-- **Lemma `lem:hom_to_power_minion` (1)** (`main.tex:806-807`):
If `I` is `D`-stable and `S_I → C`, then `M → C^{I/D}`. -/
def minionHom_expMinion_of_relHom {sig : RelSig} {M : Minion} {D : Description M}
    {I : Interpretation sig M} (hI : I.IsDescStable D) {C : RelStruct sig}
    (H : RelHom (globalStruct I) C) : MinionHom M (expMinion (I.quot D) C) where
  toFun {n} f :=
    { base := (quotMk D).toFun f
      sec :=
        { toFun := fun π => H ⟨M.minor f π.val, by
            have hmem := π.2
            rw [← (quotMk D).map_minor] at hmem
            exact (mem_quot_iff_of_isDescStable hI.1 _).mp hmem⟩
          map_rel := fun R t ht => by
            obtain ⟨σ, hσ, htσ⟩ := ht
            have hσ' : M.minor f σ ∈ (I.rel R).pred := by
              rw [← (quotMk D).map_minor] at hσ
              exact (mem_quot_iff_of_isDescStable (hI.2 R) _).mp hσ
            have hrel : (fun i => (⟨M.minor f (t i).val, by
                have hmem := (t i).2
                rw [← (quotMk D).map_minor] at hmem
                exact (mem_quot_iff_of_isDescStable hI.1 _).mp hmem⟩ : (globalStruct I).Dom)) ∈
                (globalStruct I).Rel R := by
              refine ⟨M.minor f σ, hσ', fun i => ?_⟩
              let σ' : Fin n → Fin (I.rel R).ar := σ
              have hti : (t i).val = I.proj R i ∘ σ' := htσ i
              change M.minor f (t i).val = M.minor (M.minor f σ') (I.proj R i)
              exact (congrArg (M.minor f) hti).trans (M.minor_comp f (I.proj R i) σ')
            exact H.map_rel R _ hrel } }
  map_minor {n m} f π :=
    expElem_eq rfl fun γ _ _ => by
      change H ⟨M.minor (M.minor f π) γ, _⟩ = H ⟨M.minor f (γ ∘ π), _⟩
      congr 1
      apply Subtype.ext
      exact (M.minor_comp f γ π).symm

/-- Existential statement of **Lemma `lem:hom_to_power_minion` (1)** (`main.tex:806-807`). -/
theorem hasMinionHom_expMinion_of_hasHom {sig : RelSig} {M : Minion} {D : Description M}
    {I : Interpretation sig M} (hI : I.IsDescStable D) {C : RelStruct sig}
    (hH : HasHom (globalStruct I) C) : HasMinionHom M (expMinion (I.quot D) C) :=
  let ⟨H⟩ := hH; ⟨minionHom_expMinion_of_relHom hI H⟩

/-- **Lemma `lem:hom_to_power_minion` (2)** (`main.tex:808-810`):
If `I` is internal at arity `h` w.r.t. `D` and `F : M ⇀^h C^{I/D}` is a partial homomorphism,
then `pj ∘ F|_{U^I}` is a homomorphism `S_I → C`. -/
def relHom_of_partialHom_expMinion {sig : RelSig} {M : Minion} {D : Description M} {h : ℕ+}
    {I : Interpretation sig M} (hI : I.IsInternal D h) {C : RelStruct sig}
    (F : PartialMinionHom M (expMinion (I.quot D) C) h) :
    RelHom (globalStruct I) C where
  toFun x :=
    let F' : PartialMinionHom M (quotMinion D) h :=
      (expMinionFst (I.quot D) C).toPartial h |>.comp F
    canonProj (F.toFun hI.1.1 x.val) (hI.1.2.2 F' x.val hI.1.1 x.2)
  map_rel R t ht := by
    obtain ⟨g, hg, hgt⟩ := ht
    let F' : PartialMinionHom M (quotMinion D) h :=
      (expMinionFst (I.quot D) C).toPartial h |>.comp F
    let b : (quotMinion D).Elem ((I.quot D).rel R).ar := (F.toFun (hI.2 R).1 g).base
    have hFg_mem : b ∈ ((I.quot D).rel R).pred := (hI.2 R).2.2 F' g (hI.2 R).1 hg
    have hdom_mem : ∀ i : Fin (sig.ar R),
        (quotMinion D).minor b ((I.quot D).proj R i) ∈ (I.quot D).dom.pred := by
      intro i
      have hminor := F.map_minor (hI.2 R).1 hI.1.1 g (I.proj R i)
      have hb : (F.toFun hI.1.1 (t i).val).base =
          (quotMinion D).minor b ((I.quot D).proj R i) := by
        rw [hgt i]
        exact congrArg ExpElem.base hminor
      rw [← hb]
      exact hI.1.2.2 F' (t i).val hI.1.1 (t i).2
    let tup : Fin (sig.ar R) → (localStruct (I.quot D) b).Dom :=
      fun i => ⟨(I.quot D).proj R i, hdom_mem i⟩
    have htup : tup ∈ (localStruct (I.quot D) b).Rel R :=
      ⟨id, Eq.mpr (congrArg (· ∈ ((I.quot D).rel R).pred) ((quotMinion D).minor_id b)) hFg_mem,
        fun _ => rfl⟩
    have hres := (F.toFun (hI.2 R).1 g).sec.map_rel R tup htup
    convert hres using 1
    funext i
    have hminor := F.map_minor (hI.2 R).1 hI.1.1 g (I.proj R i)
    have hti := hgt i
    have heq : (F.toFun hI.1.1 (t i).val : ExpElem (I.quot D) C (I.quot D).dom.ar) =
        (expMinion (I.quot D) C).minor (F.toFun (hI.2 R).1 g) (I.proj R i) := by
      rw [hti]; exact hminor
    exact canonProj_congr (I := I.quot D) (hI.1.2.2 F' (t i).val hI.1.1 (t i).2) (hdom_mem i) heq

/-- **Lemma `lem:hom_to_power_minion_disjoint_union` (1)** (`main.tex:849`):
For a disjoint union `M = ⨆_k M_k`, if `I` is `D`-stable and `S_{I_k} → C`, then `M_k → C^{I/D}`. -/
theorem hasMinionHom_expMinion_disjointUnion {sig : RelSig} {ι : Type*} {F : ι → Minion}
    {D : Description (Minion.disjointUnion F)} {I : Interpretation sig (Minion.disjointUnion F)}
    (hI : I.IsDescStable D) {C : RelStruct sig} {k : ι}
    (hH : HasHom (globalStruct (I.restrictSummand k)) C) :
    HasMinionHom (F k) (expMinion (I.quot D) C) := by
  obtain ⟨H⟩ := hH
  refine ⟨{
    toFun := fun {n} f =>
      { base := (quotMk D).toFun (⟨k, f⟩ : (Minion.disjointUnion F).Elem n)
        sec :=
          { toFun := fun π => H ⟨(F k).minor f π.val, by
              have hmem : (quotMk D).toFun ((Minion.disjointUnion F).minor
                  (⟨k, f⟩ : (Minion.disjointUnion F).Elem n) π.val) ∈ (I.dom.quot D).pred :=
                ((quotMk D).map_minor (⟨k, f⟩ : (Minion.disjointUnion F).Elem n) π.val).symm ▸ π.2
              exact (mem_quot_iff_of_isDescStable hI.1 _).mp hmem⟩
            map_rel := fun R t ht => by
              obtain ⟨σ, hσ, htσ⟩ := ht
              have hσ' : (⟨k, (F k).minor f σ⟩ : (Minion.disjointUnion F).Elem (I.rel R).ar) ∈
                  (I.rel R).pred := by
                have hmem : (quotMk D).toFun ((Minion.disjointUnion F).minor
                    (⟨k, f⟩ : (Minion.disjointUnion F).Elem n) σ) ∈ ((I.rel R).quot D).pred :=
                  ((quotMk D).map_minor (⟨k, f⟩ : (Minion.disjointUnion F).Elem n) σ).symm ▸ hσ
                exact (mem_quot_iff_of_isDescStable (hI.2 R) _).mp hmem
              have hrel : (fun i => (⟨(F k).minor f (t i).val, by
                  have hmem : (quotMk D).toFun ((Minion.disjointUnion F).minor
                      (⟨k, f⟩ : (Minion.disjointUnion F).Elem n) (t i).val) ∈
                      (I.dom.quot D).pred :=
                    ((quotMk D).map_minor (⟨k, f⟩ : (Minion.disjointUnion F).Elem n)
                      (t i).val).symm ▸ (t i).2
                  exact (mem_quot_iff_of_isDescStable hI.1 _).mp hmem⟩ :
                  (globalStruct (I.restrictSummand k)).Dom)) ∈
                  (globalStruct (I.restrictSummand k)).Rel R := by
                refine ⟨(F k).minor f σ, hσ', fun i => ?_⟩
                dsimp only
                rw [htσ i]
                exact (F k).minor_comp f (I.proj R i) σ
              exact H.map_rel R _ hrel } }
    map_minor := fun f π =>
      expElem_eq rfl fun γ _ _ => by
        change H ⟨(F k).minor ((F k).minor f π) γ, _⟩ = H ⟨(F k).minor f (γ ∘ π), _⟩
        congr 1
        apply Subtype.ext
        exact ((F k).minor_comp f γ π).symm }⟩

/-- **Lemma `lem:hom_to_power_minion_disjoint_union` (2)** (`main.tex:850-852`):
For a disjoint union `M = ⨆_k M_k`, if `I` is internal at arity `h` w.r.t. `D` and
`H : M_k ⇀^h C^{I/D}`, then `pj ∘ H|_{U^{I_k}}` is a homomorphism `S_{I_k} → C`. -/
noncomputable def relHom_of_partialHom_expMinion_disjointUnion {sig : RelSig} {ι : Type*}
    {F : ι → Minion} {D : Description (Minion.disjointUnion F)} {h : ℕ+}
    {I : Interpretation sig (Minion.disjointUnion F)} (hI : I.IsInternal D h)
    {C : RelStruct sig} {k : ι}
    (H : PartialMinionHom (F k) (expMinion (I.quot D) C) h) :
    RelHom (globalStruct (I.restrictSummand k)) C := by
  classical
  -- Extend `H` to a partial homomorphism `⨆_j M_j ⇀^h M / D` on the first coordinate
  -- by using `F' = fst ∘ H` on summand `k` and `quotMk D` on all other summands `j ≠ k`.
  let Fext : PartialMinionHom (Minion.disjointUnion F) (quotMinion D) h :=
    { toFun := fun {n} hn p =>
        if hk : p.1 = k then (H.toFun hn (cast (by rw [hk]) p.2)).base
        else (quotMk D).toFun p
      map_minor := fun {n m} hn hm p π => by
        rcases p with ⟨j, f⟩
        rw [Minion.disjointUnion_minor]
        dsimp only
        by_cases hk : j = k
        · subst hk
          simp only [↓reduceDIte, cast_eq]
          exact congrArg ExpElem.base (H.map_minor hn hm f π)
        · simp only [hk, ↓reduceDIte]
          rfl }
  have hdom_ok : ∀ (f : (F k).Elem I.dom.ar),
      (⟨k, f⟩ : (Minion.disjointUnion F).Elem I.dom.ar) ∈ I.dom.pred →
      (H.toFun hI.1.1 f).base ∈ (I.quot D).dom.pred := fun f hf => by
    have h1 := hI.1.2.2 Fext ⟨k, f⟩ hI.1.1 hf
    dsimp only [Fext] at h1
    simp only [↓reduceDIte, cast_eq] at h1
    exact h1
  have hrel_ok : ∀ (R : sig.Sym) (g : (F k).Elem (I.rel R).ar),
      (⟨k, g⟩ : (Minion.disjointUnion F).Elem (I.rel R).ar) ∈ (I.rel R).pred →
      (H.toFun (hI.2 R).1 g).base ∈ ((I.quot D).rel R).pred := fun R g hg => by
    have h1 := (hI.2 R).2.2 Fext ⟨k, g⟩ (hI.2 R).1 hg
    dsimp only [Fext] at h1
    simp only [↓reduceDIte, cast_eq] at h1
    exact h1
  exact
    { toFun := fun x => canonProj (H.toFun hI.1.1 x.val) (hdom_ok x.val x.2)
      map_rel := fun R t ht => by
        obtain ⟨g, hg, hgt⟩ := ht
        let b : (quotMinion D).Elem ((I.quot D).rel R).ar := (H.toFun (hI.2 R).1 g).base
        have hHg_mem : b ∈ ((I.quot D).rel R).pred := hrel_ok R g hg
        have hdom_mem : ∀ i : Fin (sig.ar R),
            (quotMinion D).minor b ((I.quot D).proj R i) ∈ (I.quot D).dom.pred := by
          intro i
          have hminor := H.map_minor (hI.2 R).1 hI.1.1 g (I.proj R i)
          have hb : (H.toFun hI.1.1 (t i).val).base =
              (quotMinion D).minor b ((I.quot D).proj R i) := by
            rw [hgt i]
            exact congrArg ExpElem.base hminor
          rw [← hb]
          exact hdom_ok (t i).val (t i).2
        let tup : Fin (sig.ar R) → (localStruct (I.quot D) b).Dom :=
          fun i => ⟨(I.quot D).proj R i, hdom_mem i⟩
        have htup : tup ∈ (localStruct (I.quot D) b).Rel R :=
          ⟨id, Eq.mpr (congrArg (· ∈ ((I.quot D).rel R).pred) ((quotMinion D).minor_id b)) hHg_mem,
            fun _ => rfl⟩
        have hres := (H.toFun (hI.2 R).1 g).sec.map_rel R tup htup
        convert hres using 1
        funext i
        have hminor := H.map_minor (hI.2 R).1 hI.1.1 g (I.proj R i)
        have hti := hgt i
        have heq : (H.toFun hI.1.1 (t i).val : ExpElem (I.quot D) C (I.quot D).dom.ar) =
            (expMinion (I.quot D) C).minor (H.toFun (hI.2 R).1 g) (I.proj R i) := by
          rw [hti]; exact hminor
        exact canonProj_congr (I := I.quot D) (hdom_ok (t i).val (t i).2) (hdom_mem i) heq }

/-! ### Section 5.4: Patterns (`main.tex:861-935`) -/

/-- The assembled minor condition `Ψ_I` of a pattern for a finite `Σ`-structure `I`, given
internal references `ψ_v` for vertices `v ∈ I` and `ψ_{R, r}` for constraint tuples `r ∈ R^I`
(`main.tex:870-881`). -/
structure PatternInstance {sig : RelSig} {M : Minion} (I : Interpretation sig M)
    (D : Description M) (h : ℕ+) (J : FinRelStruct sig) where
  /-- The underlying closed minor condition of arity at most `h`. -/
  cond : MinorCondition h
  /-- Variable index `x_v` for each vertex `v ∈ J`. -/
  varV : Fin J.size → Fin cond.numVars
  /-- Each `x_v` has arity `I.dom.ar`. -/
  varV_ar : ∀ v, (cond.varAr (varV v)).val = I.dom.ar
  /-- Variable index `x_{R, r}` for each constraint tuple `r ∈ R^J`. -/
  varR : (R : sig.Sym) → Fin (J.rels R).length → Fin cond.numVars
  /-- Each `x_{R, r}` has arity `(I.rel R).ar`. -/
  varR_ar : ∀ R r, (cond.varAr (varR R r)).val = (I.rel R).ar
  /-- Every assignment of `cond` in `M / D` maps `x_v` into `U^I / D`. -/
  refV : ∀ (a : MinorAssignment cond (quotMinion D)) (v : Fin J.size),
    cast (congrArg (quotMinion D).Elem (varV_ar v)) (a.val (varV v)) ∈ (I.quot D).dom.pred
  /-- Every assignment of `cond` in `M / D` maps `x_{R, r}` into `R^I / D`. -/
  refR : ∀ (a : MinorAssignment cond (quotMinion D)) (R : sig.Sym) (r : Fin (J.rels R).length),
    cast (congrArg (quotMinion D).Elem (varR_ar R r)) (a.val (varR R r)) ∈ ((I.quot D).rel R).pred
  /-- `cond` contains the minor identity `x_{r(i)} = x_{R, r}^{Π_{R, i}}` for every constraint
  tuple `r ∈ R^J` and coordinate `i`. -/
  has_compat : ∀ (R : sig.Sym) (r : Fin (J.rels R).length) (i : Fin (sig.ar R)),
    ∃ e ∈ cond.eqns, e.lhs = varV ((J.rels R)[r.val] i) ∧ ∃ (hr : e.rhs = varR R r),
      ∀ (k : Fin (cond.varAr e.rhs).val),
        (e.map k).val =
          (I.proj R i ⟨k.val, by rw [← varR_ar R r, ← hr]; exact k.isLt⟩).val

private theorem cast_minor_eq {N : Minion} {n₁ n₂ m₁ m₂ : ℕ+}
    (h₁ : n₁ = m₁) (h₂ : n₂ = m₂) (x : N.Elem n₁) (y : N.Elem n₂)
    (π : Fin n₂ → Fin n₁) (π' : Fin m₂ → Fin m₁)
    (hsat : x = N.minor y π)
    (hmap : ∀ k : Fin n₂, (π k).val = (π' ⟨k.val, h₂ ▸ k.isLt⟩).val) :
    cast (congrArg N.Elem h₁) x = N.minor (cast (congrArg N.Elem h₂) y) π' := by
  subst h₁; subst h₂
  have hpeq : π = π' := funext fun k => Fin.ext (hmap k)
  simpa [hpeq] using hsat

private theorem expElem_base_cast {sig : RelSig} {M : Minion} {I : Interpretation sig M}
    {C : RelStruct sig} {n m : ℕ+} (h : n = m) (e : ExpElem I C n) :
    (cast (congrArg (expMinion I C).Elem h) e).base = cast (congrArg M.Elem h) e.base := by
  subst h; rfl

/-- Any assignment of a `PatternInstance` in an arbitrary minion `N` satisfies
`x_{r(i)} = x_{R, r}^{Π_{R, i}}`. -/
theorem PatternInstance.compat {sig : RelSig} {M : Minion} {I : Interpretation sig M}
    {D : Description M} {h : ℕ+} {J : FinRelStruct sig} (P : PatternInstance I D h J)
    (N : Minion) (a : MinorAssignment P.cond N) (R : sig.Sym) (r : Fin (J.rels R).length)
    (i : Fin (sig.ar R)) :
    cast (congrArg N.Elem (P.varV_ar ((J.rels R)[r.val] i)))
      (a.val (P.varV ((J.rels R)[r.val] i))) =
      N.minor (cast (congrArg N.Elem (P.varR_ar R r)) (a.val (P.varR R r))) (I.proj R i) := by
  obtain ⟨e, he, hl, hr, hm⟩ := P.has_compat R r i
  have hsat := a.sat e he
  rcases e with ⟨lhs, rhs, π⟩
  dsimp only at hl hr hm hsat
  subst hl; subst hr
  exact cast_minor_eq (P.varV_ar ((J.rels R)[r.val] i)) (P.varR_ar R r) _ _ π (I.proj R i)
    hsat (fun k => hm k)

/-- **Algebraic core of Lemma `le:patterns`** (`main.tex:886-935`):
Any satisfying assignment `F` of a pattern instance `Ψ_J` in `T^{I/D}` extracts a relational
homomorphism `J → T` via `v ↦ pj(F(x_v))`. -/
def relHom_of_pattern_assignment {sig : RelSig} {M : Minion} {I : Interpretation sig M}
    {D : Description M} {h : ℕ+} {J : FinRelStruct sig} {T : RelStruct sig}
    (P : PatternInstance I D h J)
    (F : MinorAssignment P.cond (expMinion (I.quot D) T)) :
    RelHom J.toRelStruct T where
  toFun v :=
    let Fq : MinorAssignment P.cond (quotMinion D) := F.mapHom (expMinionFst (I.quot D) T)
    let ev : ExpElem (I.quot D) T (I.quot D).dom.ar :=
      cast (congrArg (expMinion (I.quot D) T).Elem (P.varV_ar v)) (F.val (P.varV v))
    have hmem : ev.base ∈ (I.quot D).dom.pred := by
      have h1 := P.refV Fq v
      have h2 : ev.base = cast (congrArg (quotMinion D).Elem (P.varV_ar v)) (Fq.val (P.varV v)) :=
        expElem_base_cast (P.varV_ar v) (F.val (P.varV v))
      rw [h2]; exact h1
    canonProj ev hmem
  map_rel R t ht := by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ht
    let r : Fin (J.rels R).length := ⟨k, hk⟩
    let Fq : MinorAssignment P.cond (quotMinion D) := F.mapHom (expMinionFst (I.quot D) T)
    let er : ExpElem (I.quot D) T ((I.quot D).rel R).ar :=
      cast (congrArg (expMinion (I.quot D) T).Elem (P.varR_ar R r)) (F.val (P.varR R r))
    have her_mem : er.base ∈ ((I.quot D).rel R).pred := by
      have h1 := P.refR Fq R r
      have h2 : er.base =
          cast (congrArg (quotMinion D).Elem (P.varR_ar R r)) (Fq.val (P.varR R r)) :=
        expElem_base_cast (P.varR_ar R r) (F.val (P.varR R r))
      rw [h2]; exact h1
    have hdom_mem : ∀ i : Fin (sig.ar R),
        (quotMinion D).minor er.base ((I.quot D).proj R i) ∈ (I.quot D).dom.pred := by
      intro i
      have hc := P.compat (expMinion (I.quot D) T) F R r i
      have hb := congrArg ExpElem.base hc
      change (cast (congrArg (expMinion (I.quot D) T).Elem (P.varV_ar ((J.rels R)[k] i)))
          (F.val (P.varV ((J.rels R)[k] i)))).base =
        (quotMinion D).minor er.base ((I.quot D).proj R i) at hb
      rw [← hb]
      have h1 := P.refV Fq ((J.rels R)[k] i)
      have h2 : (cast (congrArg (expMinion (I.quot D) T).Elem (P.varV_ar ((J.rels R)[k] i)))
          (F.val (P.varV ((J.rels R)[k] i)))).base =
          cast (congrArg (quotMinion D).Elem (P.varV_ar ((J.rels R)[k] i)))
            (Fq.val (P.varV ((J.rels R)[k] i))) :=
        expElem_base_cast (P.varV_ar ((J.rels R)[k] i)) (F.val (P.varV ((J.rels R)[k] i)))
      rw [h2]; exact h1
    let tup : Fin (sig.ar R) → (localStruct (I.quot D) er.base).Dom :=
      fun i => ⟨(I.quot D).proj R i, hdom_mem i⟩
    have htup : tup ∈ (localStruct (I.quot D) er.base).Rel R :=
      ⟨id, Eq.mpr (congrArg (· ∈ ((I.quot D).rel R).pred) ((quotMinion D).minor_id er.base))
        her_mem, fun _ => rfl⟩
    have hres := er.sec.map_rel R tup htup
    convert hres using 1
    funext i
    have hc : (cast (congrArg (expMinion (I.quot D) T).Elem (P.varV_ar ((J.rels R)[k] i)))
        (F.val (P.varV ((J.rels R)[k] i))) : ExpElem (I.quot D) T (I.quot D).dom.ar) =
        (expMinion (I.quot D) T).minor er ((I.quot D).proj R i) :=
      P.compat (expMinion (I.quot D) T) F R r i
    have hmem_v : (cast (congrArg (expMinion (I.quot D) T).Elem (P.varV_ar ((J.rels R)[k] i)))
        (F.val (P.varV ((J.rels R)[k] i)))).base ∈ (I.quot D).dom.pred := by
      rw [expElem_base_cast (P.varV_ar ((J.rels R)[k] i)) (F.val (P.varV ((J.rels R)[k] i)))]
      exact P.refV Fq ((J.rels R)[k] i)
    exact canonProj_congr (I := I.quot D) hmem_v (hdom_mem i) hc

theorem relHom_of_partialHom_expMinion_apply {sig : RelSig} {M : Minion} {D : Description M}
    {h : ℕ+} {I : Interpretation sig M} (hI : I.IsInternal D h) {C : RelStruct sig}
    (F : PartialMinionHom M (expMinion (I.quot D) C) h) (x : (globalStruct I).Dom)
    (hmem : (F.toFun hI.1.1 x.val).base ∈ (I.quot D).dom.pred) :
    relHom_of_partialHom_expMinion hI F x = canonProj (F.toFun hI.1.1 x.val) hmem := by rfl

theorem relHom_of_pattern_assignment_apply {sig : RelSig} {M : Minion} {I : Interpretation sig M}
    {D : Description M} {h : ℕ+} {J : FinRelStruct sig} {T : RelStruct sig}
    (P : PatternInstance I D h J)
    (F : MinorAssignment P.cond (expMinion (I.quot D) T)) (v : Fin J.size)
    (hmem : (cast (congrArg (expMinion (I.quot D) T).Elem (P.varV_ar v))
      (F.val (P.varV v))).base ∈ (I.quot D).dom.pred) :
    relHom_of_pattern_assignment P F v =
      canonProj (cast (congrArg (expMinion (I.quot D) T).Elem (P.varV_ar v))
        (F.val (P.varV v))) hmem := by rfl

end Papers.arxiv_2504_04639
