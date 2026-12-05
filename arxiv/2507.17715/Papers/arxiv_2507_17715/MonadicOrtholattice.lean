module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph McDonald, "Canonical completion and
   duality for cylindric ortholattices and cylindric Boolean algebras", arXiv:2507.17715 (v1),
   https://arxiv.org/abs/2507.17715. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.NonClassical.OrthomodularLattice
public import PaperLib.Topology.Spectral.QuantifierAlgebra

/-!
# Monadic Ortholattices, Quantifier-Closed Sub-Ortholattices, and the 12-Element Quantum Example

This module formalizes the distributivity characterization of Boolean algebras among ortholattices,
direct products of ortholattices, monadic ortholattices and their quantifier-closed
sub-ortholattices, and the 12-element non-distributive quantum monadic ortholattice
$\mathrm{mOL}_{12}$ (including its Hasse covering diagram) from Section 2 of Joseph McDonald,
*Canonical completion and duality for cylindric ortholattices and cylindric Boolean algebras*
(`arXiv:2507.17715v1`), formalized under standard Lean axioms.

## Main declarations

- `toBooleanAlgebraOfDistrib`, `exists_booleanAlgebra_iff_distrib`,
  `instProdOrtholattice`, `instProdComplOrthomodularLattice`: Boolean algebras as distributive
  ortholattices and direct products of ortholattices.
- `IsOrtholatticeQuantifier`, `MonadicOrtholattice`, `MonadicOrtholattice.closureOperator`,
  `MonadicOrtholattice.ClosedElem`, `instMonadicOrtholatticeOfBoolean`, `idMonadicOrtholattice`,
  `instProdMonadicOrtholattice`: ortholattice quantifiers, monadic ortholattices, and closed
  sub-ortholattices.
- `MO2`, `MOL12`, `MOL12.card`, `MOL12.not_distrib`, `MOL12.hasseEdge`,
  `MOL12.covBy_iff_hasseEdge`, `MOL12.isLeast_qExists`, `MOL12.qExists_eq_self_iff_isBullet`:
  the 6-element modular ortholattice $\mathrm{MO}_2$ and the 12-element monadic ortholattice
  $\mathrm{mOL}_{12}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2507.17715v1`):

- Section 2, `\label{ol}` (lines 74–88): `Ortholattice`, `toBooleanAlgebraOfDistrib`,
  `exists_booleanAlgebra_iff_distrib`, `instProdOrtholattice`,
  `instProdComplOrthomodularLattice`.
- Section 2, `\label{mol}` (lines 89–105): `IsOrtholatticeQuantifier`,
  `isOrtholatticeQuantifier_iff`, `MonadicOrtholattice`,
  `IsOrtholatticeQuantifier.monadicOrtholattice`,
  `MonadicOrtholattice.isOrtholatticeQuantifier_qExists`, `qExists_mono`, `qExists_top`,
  `qExists_eq_bot_iff`, `qExists_compl_of_qExists_eq`, `qExists_inf_of_qExists_eq`,
  `MonadicOrtholattice.closureOperator`, `MonadicOrtholattice.ClosedElem`,
  `instMonadicOrtholatticeOfBoolean`, `instProdMonadicOrtholattice`.
- Section 2, `\label{12elements}` and inline TikZ Hasse diagram (lines 111–135): `MO2`,
  `MO2.not_distrib`, `MOL12`, `MOL12.d`, `MOL12.l`, `MOL12.e`, `MOL12.n`, `MOL12.g`, `MOL12.j`,
  `MOL12.k`, `MOL12.f`, `MOL12.m`, `MOL12.h`, `MOL12.i`, `MOL12.a`, `MOL12.isBullet`,
  `MOL12.card`, `MOL12.not_distrib`, `MOL12.hasseEdge`, `MOL12.covBy_iff_hasseEdge`,
  `MOL12.isLeast_qExists`, `MOL12.qExists_eq_self_iff_isBullet`.

-/

@[expose] public section

namespace Papers.arxiv_2507_17715

/-! ### Distributivity characterization and direct products of ortholattices -/

/-- Equip an ortholattice satisfying the meet-over-join distributive law with a `BooleanAlgebra`
structure sharing `toLattice`, `toBoundedOrder`, and `toCompl` definitionally. -/
@[instance_reducible] def toBooleanAlgebraOfDistrib {A : Type*} [Ortholattice A]
    (h : ∀ x y z : A, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)) : BooleanAlgebra A where
  __ := (inferInstance : Ortholattice A)
  __ := DistribLattice.ofInfSupLe fun x y z ↦ (h x y z).le
  sdiff a b := a ⊓ bᶜ; himp a b := b ⊔ aᶜ
  inf_compl_le_bot a := (Ortholattice.inf_compl_eq_bot a).le
  top_le_sup_compl a := (Ortholattice.sup_compl_eq_top a).ge

/-- Set difference in `toBooleanAlgebraOfDistrib` unfolds to `a ⊓ bᶜ`. -/
@[simp, grind =] lemma sdiff_toBooleanAlgebraOfDistrib {A : Type*} [Ortholattice A]
    (h : ∀ x y z : A, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)) (a b : A) :
    @SDiff.sdiff A (toBooleanAlgebraOfDistrib h).toSDiff a b = a ⊓ bᶜ := rfl

/-- Heyting implication in `toBooleanAlgebraOfDistrib` unfolds to `b ⊔ aᶜ`. -/
@[simp, grind =] lemma himp_toBooleanAlgebraOfDistrib {A : Type*} [Ortholattice A]
    (h : ∀ x y z : A, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)) (a b : A) :
    @HImp.himp A (toBooleanAlgebraOfDistrib h).toHImp a b = b ⊔ aᶜ := rfl

/-- An ortholattice `A` admits a `BooleanAlgebra` structure with the same lattice operations,
bounds, and complementation if and only if `A` satisfies the distributive law
`x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)`. -/
theorem exists_booleanAlgebra_iff_distrib {A : Type*} [Ortholattice A] :
    (∃ inst : BooleanAlgebra A,
      inst.toLattice = (inferInstance : Lattice A) ∧
        inst.toBoundedOrder ≍ (inferInstance : BoundedOrder A) ∧
        inst.toCompl = (inferInstance : Compl A)) ↔
      ∀ x y z : A, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) := by
  constructor
  · rintro ⟨inst, hLat, _, _⟩ x y z
    have hdist := @inf_sup_left A inst.toDistribLattice x y z
    change @Min.min A inst.toLattice.toSemilatticeInf.toMin x
        (@Max.max A inst.toLattice.toSemilatticeSup.toMax y z) =
      @Max.max A inst.toLattice.toSemilatticeSup.toMax
        (@Min.min A inst.toLattice.toSemilatticeInf.toMin x y)
        (@Min.min A inst.toLattice.toSemilatticeInf.toMin x z) at hdist
    rwa [hLat] at hdist
  · exact fun h ↦ ⟨toBooleanAlgebraOfDistrib h, rfl, HEq.rfl, rfl⟩

/-- Componentwise ortholattice structure on a binary product `A × B` of ortholattices. -/
scoped instance instProdOrtholattice {A B : Type*} [Ortholattice A] [Ortholattice B] :
    Ortholattice (A × B) where
  compl_compl p := Prod.ext (Ortholattice.compl_compl p.1) (Ortholattice.compl_compl p.2)
  compl_anti h := ⟨Ortholattice.compl_anti h.1, Ortholattice.compl_anti h.2⟩
  inf_compl_eq_bot p :=
    Prod.ext (Ortholattice.inf_compl_eq_bot p.1) (Ortholattice.inf_compl_eq_bot p.2)
  sup_compl_eq_top p :=
    Prod.ext (Ortholattice.sup_compl_eq_top p.1) (Ortholattice.sup_compl_eq_top p.2)

/-- Componentwise orthomodular lattice structure on `A × B` for orthomodular lattices `A`, `B`. -/
scoped instance instProdComplOrthomodularLattice {A B : Type*}
    [ComplOrthomodularLattice A] [ComplOrthomodularLattice B] :
    ComplOrthomodularLattice (A × B) where
  orthomodular h := Prod.ext
    (ComplOrthomodularLattice.orthomodular h.1) (ComplOrthomodularLattice.orthomodular h.2)

/-! ### Monadic ortholattices and quantifier-closed sub-ortholattices -/

/-- Predicate asserting that `c : A → A` is a quantifier on an ortholattice `A`: binary join
preservation, normalization at `⊥`, idempotence, extensiveness, and stability of complemented
images `c (c a)ᶜ = (c a)ᶜ`. -/
def IsOrtholatticeQuantifier {A : Type*} [Ortholattice A] (c : A → A) : Prop :=
  (∀ a b : A, c (a ⊔ b) = c a ⊔ c b) ∧ c ⊥ = ⊥ ∧ (∀ a : A, c (c a) = c a) ∧
    (∀ a : A, a ≤ c a) ∧ ∀ a : A, c (c a)ᶜ = (c a)ᶜ

/-- Definitional unfolding of `IsOrtholatticeQuantifier`. -/
lemma isOrtholatticeQuantifier_def {A : Type*} [Ortholattice A] (c : A → A) :
    IsOrtholatticeQuantifier c =
      ((∀ a b : A, c (a ⊔ b) = c a ⊔ c b) ∧ c ⊥ = ⊥ ∧ (∀ a : A, c (c a) = c a) ∧
        (∀ a : A, a ≤ c a) ∧ ∀ a : A, c (c a)ᶜ = (c a)ᶜ) := rfl

/-- Logical characterization of `IsOrtholatticeQuantifier`. -/
@[grind =] lemma isOrtholatticeQuantifier_iff {A : Type*} [Ortholattice A] {c : A → A} :
    IsOrtholatticeQuantifier c ↔
      (∀ a b : A, c (a ⊔ b) = c a ⊔ c b) ∧ c ⊥ = ⊥ ∧ (∀ a : A, c (c a) = c a) ∧
        (∀ a : A, a ≤ c a) ∧ ∀ a : A, c (c a)ᶜ = (c a)ᶜ := Iff.rfl

/-- A *monadic ortholattice* is an ortholattice `A` equipped with a quantifier `qExists : A → A`
satisfying finite join preservation, normalization at `⊥`, idempotence, extensiveness, and
orthocomplement closure on existential images. -/
class MonadicOrtholattice (A : Type*) extends Ortholattice A where
  /-- Existential quantifier `∃ : A → A` on the ortholattice `A`. -/
  qExists : A → A
  /-- Finite additivity: `qExists (a ⊔ b) = qExists a ⊔ qExists b`. -/
  qExists_sup : ∀ a b : A, qExists (a ⊔ b) = qExists a ⊔ qExists b
  /-- Normalization at `⊥`: `qExists ⊥ = ⊥`. -/
  qExists_bot : qExists ⊥ = ⊥
  /-- Idempotence: `qExists (qExists a) = qExists a`. -/
  qExists_idem : ∀ a : A, qExists (qExists a) = qExists a
  /-- Extensiveness: `a ≤ qExists a`. -/
  le_qExists : ∀ a : A, a ≤ qExists a
  /-- Orthocomplement stability of existential images: `qExists (qExists a)ᶜ = (qExists a)ᶜ`. -/
  qExists_compl_qExists : ∀ a : A, qExists (qExists a)ᶜ = (qExists a)ᶜ

open MonadicOrtholattice
attribute [simp, grind =] qExists_sup qExists_bot qExists_idem qExists_compl_qExists

/-- Equip an ortholattice `A` with a `MonadicOrtholattice` structure from a proof of
`IsOrtholatticeQuantifier c`, sharing `Ortholattice A` definitionally. -/
@[instance_reducible]
def IsOrtholatticeQuantifier.monadicOrtholattice {A : Type*} [Ortholattice A] {c : A → A}
    (hc : IsOrtholatticeQuantifier c) : MonadicOrtholattice A where
  qExists := c; qExists_sup := hc.1; qExists_bot := hc.2.1
  qExists_idem := hc.2.2.1; le_qExists := hc.2.2.2.1; qExists_compl_qExists := hc.2.2.2.2

section MonadicOrtholatticeCalculus

variable {A : Type*} [MonadicOrtholattice A]
/-- The quantifier `qExists` of any `MonadicOrtholattice` satisfies `IsOrtholatticeQuantifier`. -/
theorem MonadicOrtholattice.isOrtholatticeQuantifier_qExists :
    IsOrtholatticeQuantifier (qExists : A → A) :=
  ⟨qExists_sup, qExists_bot, qExists_idem, le_qExists, qExists_compl_qExists⟩
/-- Monotonicity of `qExists` on a monadic ortholattice. -/
theorem qExists_mono : Monotone (qExists : A → A) := fun a b hab ↦ by
  have hsup : qExists a ⊔ qExists b = qExists b := by rw [← qExists_sup, sup_eq_right.mpr hab]
  exact sup_eq_right.mp hsup
/-- `qExists` preserves the top element `⊤`. -/
@[simp] theorem qExists_top : qExists (⊤ : A) = ⊤ := eq_top_iff.mpr (le_qExists ⊤)
/-- `qExists a = ⊥` holds if and only if `a = ⊥`. -/
@[simp] theorem qExists_eq_bot_iff {a : A} : qExists a = ⊥ ↔ a = ⊥ :=
  ⟨fun h ↦ le_bot_iff.mp ((le_qExists a).trans h.le), by rintro rfl; exact qExists_bot⟩
/-- If `a` is closed under `qExists` (`qExists a = a`), then `aᶜ` is also closed under
`qExists`. -/
theorem qExists_compl_of_qExists_eq {a : A} (h : qExists a = a) : qExists aᶜ = aᶜ := by
  rw [← h, qExists_compl_qExists]
/-- If `a` and `b` are both closed under `qExists`, then their meet `a ⊓ b` is closed under
`qExists`. -/
theorem qExists_inf_of_qExists_eq {a b : A} (ha : qExists a = a) (hb : qExists b = b) :
    qExists (a ⊓ b) = a ⊓ b := by
  have hdm : a ⊓ b = (aᶜ ⊔ bᶜ)ᶜ := by
    rw [Ortholattice.compl_sup, Ortholattice.compl_compl, Ortholattice.compl_compl]
  have hsup : qExists (aᶜ ⊔ bᶜ) = aᶜ ⊔ bᶜ := by
    rw [qExists_sup, qExists_compl_of_qExists_eq ha, qExists_compl_of_qExists_eq hb]
  rw [hdm]; exact qExists_compl_of_qExists_eq hsup

end MonadicOrtholatticeCalculus

namespace MonadicOrtholattice
/-- View the existential quantifier `qExists` on a monadic ortholattice `A` as a bundled
`ClosureOperator A`. -/
def closureOperator (A : Type*) [MonadicOrtholattice A] : ClosureOperator A where
  toFun := qExists; monotone' := qExists_mono
  le_closure' := le_qExists; idempotent' := qExists_idem
@[simp, grind =] lemma closureOperator_apply {A : Type*} [MonadicOrtholattice A] (a : A) :
    closureOperator A a = qExists a := rfl
@[simp, grind =] lemma isClosed_closureOperator_iff {A : Type*} [MonadicOrtholattice A] {a : A} :
    (closureOperator A).IsClosed a ↔ qExists a = a := Iff.rfl
/-- The subtype `{a : A // qExists a = a}` of quantifier-closed elements of a monadic ortholattice
`A`. -/
def ClosedElem (A : Type*) [MonadicOrtholattice A] : Type _ := {a : A // qExists a = a}

namespace ClosedElem
variable {A : Type*} [MonadicOrtholattice A]
/-- Coercion of a quantifier-closed element into the ambient monadic ortholattice `A`. -/
instance instCoeOut : CoeOut (ClosedElem A) A := ⟨Subtype.val⟩
@[simp, grind =] lemma qExists_coe (x : ClosedElem A) : qExists (x : A) = x := x.2
/-- Extensionality for `ClosedElem A` via coercion to `A`. -/
@[ext] theorem ext {x y : ClosedElem A} (h : (x : A) = y) : x = y := Subtype.ext h
@[simp] lemma coe_mk (a : A) (ha : qExists a = a) : ((⟨a, ha⟩ : ClosedElem A) : A) = a := rfl
/-- Partial order on `ClosedElem A` induced from `A`. -/
instance instPartialOrder : PartialOrder (ClosedElem A) := Subtype.partialOrder _
@[simp, grind =] lemma coe_le_coe {x y : ClosedElem A} : (x : A) ≤ y ↔ x ≤ y := Iff.rfl
/-- Sub-lattice structure on `ClosedElem A` with joins and meets inherited from `A`. -/
instance instLattice : Lattice (ClosedElem A) where
  sup x y := ⟨(x : A) ⊔ y, by rw [qExists_sup, x.2, y.2]⟩
  inf x y := ⟨(x : A) ⊓ y, qExists_inf_of_qExists_eq x.2 y.2⟩
  le_sup_left _ _ := le_sup_left; le_sup_right _ _ := le_sup_right; sup_le _ _ _ := sup_le
  inf_le_left _ _ := inf_le_left; inf_le_right _ _ := inf_le_right; le_inf _ _ _ := le_inf
/-- Bounded order structure on `ClosedElem A` with `⊤` and `⊥` inherited from `A`. -/
instance instBoundedOrder : BoundedOrder (ClosedElem A) where
  top := ⟨⊤, qExists_top⟩; le_top _ := le_top; bot := ⟨⊥, qExists_bot⟩; bot_le _ := bot_le
/-- Orthocomplementation on `ClosedElem A` inherited from `A`. -/
instance instCompl : Compl (ClosedElem A) where
  compl x := ⟨(x : A)ᶜ, qExists_compl_of_qExists_eq x.2⟩
@[simp, grind =] lemma coe_sup (x y : ClosedElem A) :
    ((x ⊔ y : ClosedElem A) : A) = (x : A) ⊔ (y : A) := rfl
@[simp, grind =] lemma coe_inf (x y : ClosedElem A) :
    ((x ⊓ y : ClosedElem A) : A) = (x : A) ⊓ (y : A) := rfl
@[simp, grind =] lemma coe_top : ((⊤ : ClosedElem A) : A) = ⊤ := rfl
@[simp, grind =] lemma coe_bot : ((⊥ : ClosedElem A) : A) = ⊥ := rfl
@[simp, grind =] lemma coe_compl (x : ClosedElem A) : ((xᶜ : ClosedElem A) : A) = (x : A)ᶜ := rfl
/-- The quantifier-closed elements `{a : A // qExists a = a}` of any monadic ortholattice `A` form
a sub-ortholattice of `A`. -/
instance instOrtholattice : Ortholattice (ClosedElem A) where
  compl_compl x := ext (Ortholattice.compl_compl (x : A))
  compl_anti h := Ortholattice.compl_anti h
  inf_compl_eq_bot x := ext (Ortholattice.inf_compl_eq_bot (x : A))
  sup_compl_eq_top x := ext (Ortholattice.sup_compl_eq_top (x : A))
end ClosedElem
end MonadicOrtholattice

/-- Every Halmos `MonadicBooleanAlgebra` is a `MonadicOrtholattice` under `qExists := existsOp`,
sharing `BooleanAlgebra.toOrtholattice` definitionally. -/
instance (priority := 100) instMonadicOrtholatticeOfBoolean {B : Type*}
    [MonadicBooleanAlgebra B] : MonadicOrtholattice B where
  __ := BooleanAlgebra.toOrtholattice
  qExists := existsOp; qExists_sup := existsOp_sup; qExists_bot := existsOp_bot
  qExists_idem := existsOp_idem; le_qExists := le_existsOp; qExists_compl_qExists := existsOp_compl

/-- Discrete `MonadicOrtholattice` structure on any ortholattice `A` given by the identity
quantifier `qExists := id`. -/
@[instance_reducible] def idMonadicOrtholattice (A : Type*) [Ortholattice A] :
    MonadicOrtholattice A where
  qExists := id; qExists_sup _ _ := rfl; qExists_bot := rfl
  qExists_idem _ := rfl; le_qExists _ := le_rfl; qExists_compl_qExists _ := rfl

/-- Componentwise `MonadicOrtholattice` structure on `A × B` for monadic ortholattices `A`, `B`. -/
instance instProdMonadicOrtholattice {A B : Type*} [MonadicOrtholattice A] [MonadicOrtholattice B] :
    MonadicOrtholattice (A × B) where
  qExists p := (qExists p.1, qExists p.2)
  qExists_sup p q := Prod.ext (qExists_sup p.1 q.1) (qExists_sup p.2 q.2)
  qExists_bot := Prod.ext qExists_bot qExists_bot
  qExists_idem p := Prod.ext (qExists_idem p.1) (qExists_idem p.2)
  le_qExists p := ⟨le_qExists p.1, le_qExists p.2⟩
  qExists_compl_qExists p := Prod.ext (qExists_compl_qExists p.1) (qExists_compl_qExists p.2)
@[simp, grind =] lemma fst_qExists {A B : Type*} [MonadicOrtholattice A] [MonadicOrtholattice B]
    (p : A × B) : (qExists p).1 = qExists p.1 := rfl
@[simp, grind =] lemma snd_qExists {A B : Type*} [MonadicOrtholattice A] [MonadicOrtholattice B]
    (p : A × B) : (qExists p).2 = qExists p.2 := rfl
@[simp, grind =] lemma mk_qExists {A B : Type*} [MonadicOrtholattice A] [MonadicOrtholattice B]
    (a : A) (b : B) : qExists (a, b) = (qExists a, qExists b) := rfl

/-! ### The 6-element modular ortholattice `MO2` and 12-element monadic ortholattice `MOL12` -/

/-- The 6-element height-2 modular ortholattice $\mathrm{MO}_2$ with four pairwise incomparable
interior atoms/coatoms `p`, `pCompl`, `q`, `qCompl` between `bot` and `top`. -/
inductive MO2 : Type
  /-- Bottom element `⊥` of `MO2`. -/ | bot
  /-- First closed atom `p` of `MO2`. -/ | p
  /-- Orthocomplement `pᶜ` of `p` in `MO2`. -/ | pCompl
  /-- First non-closed atom `q` of `MO2`. -/ | q
  /-- Orthocomplement `qᶜ` of `q` in `MO2`. -/ | qCompl
  /-- Top element `⊤` of `MO2`. -/ | top
  deriving DecidableEq

namespace MO2

/-- Explicit 6-element `Fintype` instance on `MO2`. -/
instance instFintype : Fintype MO2 where
  elems := ⟨([bot, p, pCompl, q, qCompl, top] : List MO2), by decide⟩
  complete x := by cases x <;> decide
/-- `MO2` has cardinality 6. -/
theorem card : Fintype.card MO2 = 6 := rfl
/-- `MO2` is nontrivial (`bot ≠ top`). -/
instance instNontrivial : Nontrivial MO2 := ⟨⟨bot, top, by decide⟩⟩

/-- Boolean decision procedure for the partial order on `MO2`. -/
def leBool : MO2 → MO2 → Bool
  | .bot, _ => true | _, .top => true
  | .p, .p | .pCompl, .pCompl | .q, .q | .qCompl, .qCompl => true
  | _, _ => false
/-- Orthocomplementation on `MO2` swapping `bot ↔ top`, `p ↔ pCompl`, and `q ↔ qCompl`. -/
def complOp : MO2 → MO2
  | .bot => .top | .p => .pCompl | .pCompl => .p
  | .q => .qCompl | .qCompl => .q | .top => .bot
/-- Existential quantifier on `MO2` fixing `{bot, p, pCompl, top}` and sending `q, qCompl ↦ top`. -/
def qExistsOp : MO2 → MO2
  | .bot => .bot | .p => .p | .pCompl => .pCompl
  | .q => .top | .qCompl => .top | .top => .top

/-- `MO2` is an orthomodular lattice (`ComplOrthomodularLattice`). -/
instance instComplOrthomodularLattice : ComplOrthomodularLattice MO2 where
  le x y := leBool x y = true; lt x y := leBool x y = true ∧ ¬ leBool y x = true
  sup x y := if leBool x y then y else if leBool y x then x else .top
  inf x y := if leBool x y then x else if leBool y x then y else .bot
  top := .top; bot := .bot; compl := complOp
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm x y := by cases x <;> cases y <;> decide
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide
  le_top x := by cases x <;> rfl
  bot_le x := by cases x <;> rfl
  compl_compl x := by cases x <;> rfl
  compl_anti {x y} := by cases x <;> cases y <;> decide
  inf_compl_eq_bot x := by cases x <;> rfl
  sup_compl_eq_top x := by cases x <;> rfl
  orthomodular {x y} := by cases x <;> cases y <;> decide
/-- Decidable ordering on `MO2`. -/
instance instDecidableLE (x y : MO2) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (leBool x y = true))
/-- `MO2` is a `MonadicOrtholattice` under `qExistsOp`. -/
instance instMonadicOrtholattice : MonadicOrtholattice MO2 where
  qExists := qExistsOp; qExists_bot := rfl
  qExists_sup x y := by cases x <;> cases y <;> rfl
  qExists_idem x := by cases x <;> rfl
  le_qExists x := by cases x <;> decide
  qExists_compl_qExists x := by cases x <;> rfl
/-- `MO2` fails the distributive law (`p ⊓ (pCompl ⊔ q) = p ≠ bot = (p ⊓ pCompl) ⊔ (p ⊓ q)`). -/
theorem not_distrib : ¬ ∀ x y z : MO2, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) := fun h ↦ by
  have hp : MO2.p ⊓ (MO2.pCompl ⊔ MO2.q) = (MO2.p ⊓ MO2.pCompl) ⊔ (MO2.p ⊓ MO2.q) :=
    h .p .pCompl .q
  nomatch hp
/-- `MO2` admits no `DistribLattice` structure sharing its ortholattice operations. -/
theorem not_exists_distribLattice :
    ¬ ∃ inst : DistribLattice MO2, inst.toLattice = (inferInstance : Lattice MO2) := by
  rintro ⟨inst, hL⟩
  refine not_distrib fun x y z ↦ ?_
  have hd := @inf_sup_left MO2 inst x y z
  change @Min.min MO2 inst.toLattice.toSemilatticeInf.toMin x
      (@Max.max MO2 inst.toLattice.toSemilatticeSup.toMax y z) =
    @Max.max MO2 inst.toLattice.toSemilatticeSup.toMax
      (@Min.min MO2 inst.toLattice.toSemilatticeInf.toMin x y)
      (@Min.min MO2 inst.toLattice.toSemilatticeInf.toMin x z) at hd
  rwa [hL] at hd
end MO2

/-- The 12-element quantum monadic ortholattice $\mathrm{mOL}_{12}$, realized as the direct product
`Bool × MO2` of the 2-element discrete monadic Boolean algebra with `MO2`. -/
structure MOL12 : Type where
  /-- Construct an element of `MOL12` from `Bool × MO2`. -/
  ofProd ::
  /-- Underlying pair in `Bool × MO2`. -/
  toProd : Bool × MO2
  deriving DecidableEq

namespace MOL12
/-- Canonical bijection between `MOL12` and `Bool × MO2`. -/
def equivProd : MOL12 ≃ Bool × MO2 := ⟨toProd, ofProd, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- `Fintype` instance on `MOL12` transported from `Bool × MO2`. -/
instance instFintype : Fintype MOL12 := Fintype.ofEquiv (Bool × MO2) equivProd.symm
/-- `MOL12` has exactly 12 elements. -/
theorem card : Fintype.card MOL12 = 12 := by
  rw [Fintype.card_congr equivProd, Fintype.card_prod, Fintype.card_bool, MO2.card]
/-- Bottom $\bullet$-element `d` of $\mathrm{mOL}_{12}$ (`(false, bot)`). -/
def d : MOL12 := ⟨(false, .bot)⟩
/-- Atom $\bullet$-element `l` of $\mathrm{mOL}_{12}$ (`(false, p)`). -/
def l : MOL12 := ⟨(false, .p)⟩
/-- Atom $\bullet$-element `e` of $\mathrm{mOL}_{12}$ (`(false, pCompl)`). -/
def e : MOL12 := ⟨(false, .pCompl)⟩
/-- Atom $\bullet$-element `n` of $\mathrm{mOL}_{12}$ (`(true, bot)`). -/
def n : MOL12 := ⟨(true, .bot)⟩
/-- Atom $*$-element `g` of $\mathrm{mOL}_{12}$ (`(false, q)`). -/
def g : MOL12 := ⟨(false, .q)⟩
/-- Atom $*$-element `j` of $\mathrm{mOL}_{12}$ (`(false, qCompl)`). -/
def j : MOL12 := ⟨(false, .qCompl)⟩
/-- Coatom $\bullet$-element `k` of $\mathrm{mOL}_{12}$ (`(true, pCompl)`). -/
def k : MOL12 := ⟨(true, .pCompl)⟩
/-- Coatom $\bullet$-element `f` of $\mathrm{mOL}_{12}$ (`(true, p)`). -/
def f : MOL12 := ⟨(true, .p)⟩
/-- Coatom $\bullet$-element `m` of $\mathrm{mOL}_{12}$ (`(false, top)`). -/
def m : MOL12 := ⟨(false, .top)⟩
/-- Coatom $*$-element `h` of $\mathrm{mOL}_{12}$ (`(true, qCompl)`). -/
def h : MOL12 := ⟨(true, .qCompl)⟩
/-- Coatom $*$-element `i` of $\mathrm{mOL}_{12}$ (`(true, q)`). -/
def i : MOL12 := ⟨(true, .q)⟩
/-- Top $\bullet$-element `a` of $\mathrm{mOL}_{12}$ (`(true, top)`). -/
def a : MOL12 := ⟨(true, .top)⟩
/-- `MOL12` is nontrivial (`d ≠ a`). -/
instance instNontrivial : Nontrivial MOL12 := ⟨⟨d, a, by decide⟩⟩
/-- Predicate identifying the eight $\bullet$-marked elements `{d, l, e, n, k, f, m, a}` of
$\mathrm{mOL}_{12}$ (as opposed to the four $*$-marked elements `{g, j, h, i}`). -/
def isBullet (x : MOL12) : Prop :=
  x = d ∨ x = l ∨ x = e ∨ x = n ∨ x = k ∨ x = f ∨ x = m ∨ x = a
/-- Decidability of `MOL12.isBullet`. -/
instance instDecidableIsBullet (x : MOL12) : Decidable (isBullet x) :=
  inferInstanceAs (Decidable (x = d ∨ x = l ∨ x = e ∨ x = n ∨ x = k ∨ x = f ∨ x = m ∨ x = a))
/-- `ComplOrthomodularLattice` structure on `MOL12` transported from `Bool × MO2`. -/
instance instComplOrthomodularLattice : ComplOrthomodularLattice MOL12 where
  le x y := x.toProd ≤ y.toProd; lt x y := x.toProd < y.toProd
  sup x y := ⟨x.toProd ⊔ y.toProd⟩; inf x y := ⟨x.toProd ⊓ y.toProd⟩
  top := a; bot := d; compl x := ⟨x.toProdᶜ⟩
  le_refl x := le_refl x.toProd; le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ hxy hyx := congrArg ofProd (le_antisymm hxy hyx)
  le_sup_left x y := show x.toProd ≤ x.toProd ⊔ y.toProd from le_sup_left
  le_sup_right x y := show y.toProd ≤ x.toProd ⊔ y.toProd from le_sup_right
  sup_le _ _ _ := sup_le
  inf_le_left x y := show x.toProd ⊓ y.toProd ≤ x.toProd from inf_le_left
  inf_le_right x y := show x.toProd ⊓ y.toProd ≤ y.toProd from inf_le_right
  le_inf _ _ _ := le_inf
  le_top x := show x.toProd ≤ (⊤ : Bool × MO2) from le_top
  bot_le x := show (⊥ : Bool × MO2) ≤ x.toProd from bot_le
  compl_compl x := congrArg ofProd (Ortholattice.compl_compl x.toProd)
  compl_anti h := Ortholattice.compl_anti h
  inf_compl_eq_bot x := congrArg ofProd (Ortholattice.inf_compl_eq_bot x.toProd)
  sup_compl_eq_top x := congrArg ofProd (Ortholattice.sup_compl_eq_top x.toProd)
  orthomodular h := congrArg ofProd (ComplOrthomodularLattice.orthomodular h)
/-- Decidable ordering on `MOL12`. -/
instance instDecidableLE (x y : MOL12) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (x.toProd ≤ y.toProd))
/-- Decidable strict ordering on `MOL12`. -/
instance instDecidableLT (x y : MOL12) : Decidable (x < y) :=
  decidable_of_iff (x ≤ y ∧ ¬ y ≤ x) lt_iff_le_not_ge.symm
/-- `MonadicOrtholattice` structure on `MOL12` induced by the discrete quantifier on `Bool` and
`MO2.qExistsOp` on `MO2`. -/
instance instMonadicOrtholattice : MonadicOrtholattice MOL12 :=
  let _ : MonadicOrtholattice Bool := idMonadicOrtholattice Bool
  { qExists x := ⟨qExists x.toProd⟩
    qExists_sup x y := congrArg ofProd (qExists_sup x.toProd y.toProd)
    qExists_bot := congrArg ofProd qExists_bot
    qExists_idem x := congrArg ofProd (qExists_idem x.toProd)
    le_qExists x := le_qExists x.toProd
    qExists_compl_qExists x := congrArg ofProd (qExists_compl_qExists x.toProd) }

/-- Boolean adjacency predicate encoding the 22 upward covering edges of the Hasse diagram of
$\mathrm{mOL}_{12}$. -/
def hasseEdge (x y : MOL12) : Bool :=
  (x == d && (y == e || y == g || y == j || y == l || y == n)) ||
  (x == e && (y == k || y == m)) ||
  (x == g && (y == i || y == m)) ||
  (x == j && (y == h || y == m)) ||
  (x == l && (y == f || y == m)) ||
  (x == n && (y == f || y == h || y == i || y == k)) ||
  ((x == f || x == h || x == i || x == k || x == m) && y == a)

/-- Covering relation `x ⋖ y` in `MOL12` coincides with the 22 edges of `hasseEdge`. -/
theorem covBy_iff_hasseEdge (x y : MOL12) : x ⋖ y ↔ hasseEdge x y = true := by
  rw [covBy_iff_lt_and_eq_or_eq]
  rcases x with ⟨⟨bx, ux⟩⟩; rcases y with ⟨⟨by_, uy⟩⟩
  cases bx <;> cases ux <;> cases by_ <;> cases uy <;> decide

/-- `MOL12` is not distributive (`l ⊓ (e ⊔ g) = l ≠ d = (l ⊓ e) ⊔ (l ⊓ g)`). -/
theorem not_distrib : ¬ ∀ x y z : MOL12, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) := fun hdist ↦ by
  have hl : l ⊓ (e ⊔ g) = (l ⊓ e) ⊔ (l ⊓ g) := hdist l e g
  nomatch hl

/-- An element of `MOL12` is fixed by `qExists` if and only if it is one of the eight
$\bullet$-elements. -/
theorem qExists_eq_self_iff_isBullet (x : MOL12) : qExists x = x ↔ isBullet x := by
  rcases x with ⟨⟨b, u⟩⟩; cases b <;> cases u <;> decide

/-- For every `x : MOL12`, `qExists x` is the least $\bullet$-element above `x`. -/
theorem isLeast_qExists (x : MOL12) : IsLeast {y : MOL12 | isBullet y ∧ x ≤ y} (qExists x) := by
  refine ⟨⟨(qExists_eq_self_iff_isBullet (qExists x)).mp (qExists_idem x), le_qExists x⟩, ?_⟩
  rintro y ⟨hyBullet, hxy⟩
  exact ((qExists_eq_self_iff_isBullet y).mpr hyBullet) ▸ qExists_mono hxy
end MOL12

end Papers.arxiv_2507_17715
