module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaohao Liu, Heyan Wang, Wenjuan Chen, "The
   completeness and congruences of quasi-Boolean algebras", arXiv:2510.23094v1,
   https://arxiv.org/abs/2510.23094. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Order.Hom.Bounded
public import Mathlib.Order.Hom.Lattice

/-!
# Preliminaries on Quasi-Boolean Algebras

This module formalizes Section 2 (and the six-element algebra $\mathbf{6}$ from Section 5) of
Xiaohao Liu, Heyan Wang, and Wenjuan Chen, *The completeness and congruences of quasi-Boolean
algebras* (`arXiv:2510.23094v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_23094.QuasiLattice`, `Papers.arxiv_2510_23094.DistribQuasiLattice`,
  `Papers.arxiv_2510_23094.IsBooleanAlgebraAxioms`,
  `Papers.arxiv_2510_23094.booleanAlgebraOfAxioms`,
  `Papers.arxiv_2510_23094.QuasiBooleanAlgebra`, `Papers.arxiv_2510_23094.IsFlat`:
  quasi-lattices, distributive quasi-lattices, Boolean algebra axioms `(B1)–(B4)`, `QB`-algebras,
  and flat `QB`-algebras ($1 = 0$).
* `Papers.arxiv_2510_23094.IsRegular`, `Papers.arxiv_2510_23094.IsIrregular`,
  `Papers.arxiv_2510_23094.regularSet`, `Papers.arxiv_2510_23094.irregularSet`,
  `Papers.arxiv_2510_23094.RegularSubalgebra`, `Papers.arxiv_2510_23094.qle`: regular/irregular
  elements, the Boolean algebra $\mathscr{R}(\mathbf{Q})$, and the canonical quasi-order.
* `Papers.arxiv_2510_23094.QBHom`, `Papers.arxiv_2510_23094.QBEmbedding`,
  `Papers.arxiv_2510_23094.IsQBEpimorphism`, `Papers.arxiv_2510_23094.QBIso`,
  `Papers.arxiv_2510_23094.QBCon`, `Papers.arxiv_2510_23094.chiCon`,
  `Papers.arxiv_2510_23094.tauCon`, `Papers.arxiv_2510_23094.QuotChi`,
  `Papers.arxiv_2510_23094.QuotTau`, `Papers.arxiv_2510_23094.cloud`,
  `Papers.arxiv_2510_23094.subdirectEmbedding`: morphisms, congruences, quotients
  $\mathbf{Q}/\chi$ and $\mathbf{Q}/\tau$, clouds, and subdirect representation.
* `Papers.arxiv_2510_23094.QB2`, `Papers.arxiv_2510_23094.QB4`,
  `Papers.arxiv_2510_23094.QB4Bar`, `Papers.arxiv_2510_23094.QBA`,
  `Papers.arxiv_2510_23094.F3`, `Papers.arxiv_2510_23094.F5`,
  `Papers.arxiv_2510_23094.FlatOdd`, `Papers.arxiv_2510_23094.QB6`: concrete finite
  `QB`-algebras and explicit isomorphisms and embeddings.

## Source correspondence

* Definitions 2.1–2.3 (lines 157–204) & flat `QB`-algebras (line 245): `IsBooleanAlgebraAxioms`,
  `booleanAlgebraOfAxioms`, `exists_booleanAlgebra_iff_axioms`, `QuasiLattice`,
  `DistribQuasiLattice`, `QuasiBooleanAlgebra`, `IsFlat`.
* Examples 2.1–2.5 (lines 207–268) & Example 5.1 (lines 606–620): `QB4`, `QB4Bar`, `QBA`, `F3`,
  `F5`, `FlatOdd`, `QB6`.
* Regular elements, Lemma 2.1 (lines 270–280), Lemma 2.2 (lines 282–300), Remark 2.1
  (lines 301–303): `IsRegular`, `RegularSubalgebra`, `qle`, `chiCon`, `tauCon`, `QuotChi`,
  `QuotTau`, `cloud`.
* `QB`-morphisms, Remark 2.2, Theorem 2.1, Example 2.6 (lines 305–318): `QBHom`, `QBEmbedding`,
  `IsQBEpimorphism`, `QBIso`, `qb4IsoQB4Bar`, `subdirectEmbedding`, `quotChiQB4IsoBool`,
  `quotTauQB4IsoF3`, `qb4EmbeddingBoolProdF3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_23094

/-! ### 1. Quasi-lattices and distributive quasi-lattices -/

/-- A quasi-lattice (`q`-lattice) is an algebra `(L, ⊔, ⊓)` satisfying `(QL1)–(QL5)`. -/
class QuasiLattice (L : Type*) extends Max L, Min L where
  /-- Join is commutative (`(QL1)`). -/
  sup_comm : ∀ x y : L, x ⊔ y = y ⊔ x
  /-- Meet is commutative (`(QL1)`). -/
  inf_comm : ∀ x y : L, x ⊓ y = y ⊓ x
  /-- Join is associative (`(QL2)`). -/
  sup_assoc : ∀ x y z : L, x ⊔ (y ⊔ z) = (x ⊔ y) ⊔ z
  /-- Meet is associative (`(QL2)`). -/
  inf_assoc : ∀ x y z : L, x ⊓ (y ⊓ z) = (x ⊓ y) ⊓ z
  /-- Join-meet absorption up to self-join (`(QL3)`). -/
  sup_inf_self : ∀ x y : L, x ⊔ (x ⊓ y) = x ⊔ x
  /-- Meet-join absorption up to self-meet (`(QL3)`). -/
  inf_sup_self : ∀ x y : L, x ⊓ (x ⊔ y) = x ⊓ x
  /-- Right absorption of a duplicated join argument (`(QL4)`). -/
  sup_sup_idem_right : ∀ x y : L, x ⊔ (y ⊔ y) = x ⊔ y
  /-- Right absorption of a duplicated meet argument (`(QL4)`). -/
  inf_inf_idem_right : ∀ x y : L, x ⊓ (y ⊓ y) = x ⊓ y
  /-- Self-join equals self-meet (`(QL5)`). -/
  sup_self_eq_inf_self : ∀ x : L, x ⊔ x = x ⊓ x

/-- A distributive quasi-lattice is a quasi-lattice where `⊔` and `⊓` distribute over each other. -/
class DistribQuasiLattice (L : Type*) extends QuasiLattice L where
  /-- Left distributivity of join over meet. -/
  sup_inf_left : ∀ x y z : L, x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ (x ⊔ z)
  /-- Left distributivity of meet over join. -/
  inf_sup_left : ∀ x y z : L, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)

section QuasiLatticeLemmas
variable {L : Type*} [QuasiLattice L]

instance instStdCommutativeSup : Std.Commutative (α := L) (· ⊔ ·) := ⟨QuasiLattice.sup_comm⟩
instance instStdAssociativeSup : Std.Associative (α := L) (· ⊔ ·) :=
  ⟨fun x y z ↦ (QuasiLattice.sup_assoc x y z).symm⟩
instance instStdCommutativeInf : Std.Commutative (α := L) (· ⊓ ·) := ⟨QuasiLattice.inf_comm⟩
instance instStdAssociativeInf : Std.Associative (α := L) (· ⊓ ·) :=
  ⟨fun x y z ↦ (QuasiLattice.inf_assoc x y z).symm⟩
theorem QuasiLattice.sup_assoc' (x y z : L) : (x ⊔ y) ⊔ z = x ⊔ (y ⊔ z) :=
  (QuasiLattice.sup_assoc x y z).symm
theorem QuasiLattice.inf_assoc' (x y z : L) : (x ⊓ y) ⊓ z = x ⊓ (y ⊓ z) :=
  (QuasiLattice.inf_assoc x y z).symm

attribute [simp, grind =] QuasiLattice.sup_sup_idem_right QuasiLattice.inf_inf_idem_right

@[simp, grind =] theorem sup_sup_idem_left (x y : L) : (x ⊔ x) ⊔ y = x ⊔ y := by
  rw [QuasiLattice.sup_comm, QuasiLattice.sup_sup_idem_right, QuasiLattice.sup_comm]
@[simp, grind =] theorem inf_inf_idem_left (x y : L) : (x ⊓ x) ⊓ y = x ⊓ y := by
  rw [QuasiLattice.inf_comm, QuasiLattice.inf_inf_idem_right, QuasiLattice.inf_comm]
@[simp, grind =] theorem sup_idem_of_sup (x y : L) : (x ⊔ y) ⊔ (x ⊔ y) = x ⊔ y := by
  calc (x ⊔ y) ⊔ (x ⊔ y) = (x ⊔ x) ⊔ (y ⊔ y) := by ac_rfl
    _ = x ⊔ y := by rw [sup_sup_idem_left, QuasiLattice.sup_sup_idem_right]
@[simp, grind =] theorem inf_idem_of_inf (x y : L) : (x ⊓ y) ⊓ (x ⊓ y) = x ⊓ y := by
  calc (x ⊓ y) ⊓ (x ⊓ y) = (x ⊓ x) ⊓ (y ⊓ y) := by ac_rfl
    _ = x ⊓ y := by rw [inf_inf_idem_left, QuasiLattice.inf_inf_idem_right]
@[simp, grind =] theorem inf_idem_of_sup (x y : L) : (x ⊔ y) ⊓ (x ⊔ y) = x ⊔ y := by
  rw [← QuasiLattice.sup_self_eq_inf_self, sup_idem_of_sup]
@[simp, grind =] theorem sup_idem_of_inf (x y : L) : (x ⊓ y) ⊔ (x ⊓ y) = x ⊓ y := by
  rw [QuasiLattice.sup_self_eq_inf_self, inf_idem_of_inf]
@[simp, grind =] theorem sup_inf_self_right (x y : L) : x ⊔ (y ⊓ y) = x ⊔ y := by
  rw [← QuasiLattice.sup_self_eq_inf_self, QuasiLattice.sup_sup_idem_right]
@[simp, grind =] theorem inf_self_sup_left (x y : L) : (x ⊓ x) ⊔ y = x ⊔ y := by
  rw [← QuasiLattice.sup_self_eq_inf_self, sup_sup_idem_left]
@[simp, grind =] theorem inf_sup_self_right (x y : L) : x ⊓ (y ⊔ y) = x ⊓ y := by
  rw [QuasiLattice.sup_self_eq_inf_self, QuasiLattice.inf_inf_idem_right]
@[simp, grind =] theorem sup_self_inf_left (x y : L) : (x ⊔ x) ⊓ y = x ⊓ y := by
  rw [QuasiLattice.sup_self_eq_inf_self, inf_inf_idem_left]
end QuasiLatticeLemmas

/-- Right distributivity of join over meet and meet over join in a distributive quasi-lattice. -/
theorem DistribQuasiLattice.sup_inf_right {L : Type*} [DistribQuasiLattice L] (x y z : L) :
    (x ⊓ y) ⊔ z = (x ⊔ z) ⊓ (y ⊔ z) := by
  rw [QuasiLattice.sup_comm, sup_inf_left, QuasiLattice.sup_comm z x, QuasiLattice.sup_comm z y]
theorem DistribQuasiLattice.inf_sup_right {L : Type*} [DistribQuasiLattice L] (x y z : L) :
    (x ⊔ y) ⊓ z = (x ⊓ z) ⊔ (y ⊓ z) := by
  rw [QuasiLattice.inf_comm, inf_sup_left, QuasiLattice.inf_comm z x, QuasiLattice.inf_comm z y]

/-! ### 2. Boolean algebras (equational axioms) and quasi-Boolean algebras -/

/-- Equational axioms `(B1)–(B4)` characterizing a Boolean algebra `(B, ⊔, ⊓, ᶜ, ⊥, ⊤)`. -/
structure IsBooleanAlgebraAxioms (B : Type*) [Max B] [Min B] [Compl B] [Bot B] [Top B] : Prop where
  /-- Join is commutative (`(B1)`). -/
  sup_comm : ∀ x y : B, x ⊔ y = y ⊔ x
  /-- Meet is commutative (`(B1)`). -/
  inf_comm : ∀ x y : B, x ⊓ y = y ⊓ x
  /-- Join is associative (`(B1)`). -/
  sup_assoc : ∀ x y z : B, x ⊔ (y ⊔ z) = (x ⊔ y) ⊔ z
  /-- Meet is associative (`(B1)`). -/
  inf_assoc : ∀ x y z : B, x ⊓ (y ⊓ z) = (x ⊓ y) ⊓ z
  /-- Join-meet absorption (`(B1)`). -/
  sup_inf_absorb : ∀ x y : B, x ⊔ (x ⊓ y) = x
  /-- Meet-join absorption (`(B1)`). -/
  inf_sup_absorb : ∀ x y : B, x ⊓ (x ⊔ y) = x
  /-- Join distributes over meet (`(B2)`). -/
  sup_inf_left : ∀ x y z : B, x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ (x ⊔ z)
  /-- Meet distributes over join (`(B2)`). -/
  inf_sup_left : ∀ x y z : B, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)
  /-- Join with `⊤` yields `⊤` (`(B3)`). -/
  sup_top : ∀ x : B, x ⊔ ⊤ = ⊤
  /-- Meet with `⊥` yields `⊥` (`(B3)`). -/
  inf_bot : ∀ x : B, x ⊓ ⊥ = ⊥
  /-- Join with complement yields `⊤` (`(B4)`). -/
  sup_compl : ∀ x : B, x ⊔ xᶜ = ⊤
  /-- Meet with complement yields `⊥` (`(B4)`). -/
  inf_compl : ∀ x : B, x ⊓ xᶜ = ⊥

/-- Every Mathlib `BooleanAlgebra` satisfies the equational axioms `(B1)–(B4)`. -/
theorem BooleanAlgebra.isBooleanAlgebraAxioms (B : Type*) [BooleanAlgebra B] :
    IsBooleanAlgebraAxioms B where
  sup_comm := _root_.sup_comm; inf_comm := _root_.inf_comm
  sup_assoc x y z := (_root_.sup_assoc x y z).symm
  inf_assoc x y z := (_root_.inf_assoc x y z).symm
  sup_inf_absorb _ _ := _root_.sup_inf_self; inf_sup_absorb _ _ := _root_.inf_sup_self
  sup_inf_left := _root_.sup_inf_left; inf_sup_left := _root_.inf_sup_left
  sup_top := sup_top_eq; inf_bot := inf_bot_eq
  sup_compl _ := sup_compl_eq_top; inf_compl _ := inf_compl_eq_bot

/-- Construct a Mathlib `BooleanAlgebra` from `(B1)–(B4)` preserving operations definitionally. -/
@[expose, instance_reducible]
def booleanAlgebraOfAxioms {B : Type*} [Max B] [Min B] [Compl B] [Bot B] [Top B]
    (h : IsBooleanAlgebraAxioms B) : BooleanAlgebra B :=
  let lat : Lattice B := Lattice.mk' h.sup_comm (fun a b c ↦ (h.sup_assoc a b c).symm)
    h.inf_comm (fun a b c ↦ (h.inf_assoc a b c).symm) h.sup_inf_absorb h.inf_sup_absorb
  { lat with
    compl := Compl.compl, top := ⊤, bot := ⊥
    sdiff := fun x y ↦ x ⊓ yᶜ, himp := fun x y ↦ y ⊔ xᶜ
    le_sup_inf := by intro x y z; rw [← h.sup_inf_left]
    inf_compl_le_bot := by intro x; rw [h.inf_compl]
    top_le_sup_compl := by intro x; rw [h.sup_compl]
    le_top := by intro a; change a ⊔ ⊤ = ⊤; exact h.sup_top a
    bot_le := by intro a; change ⊥ ⊔ a = a; rw [← h.inf_bot a, h.sup_comm, h.sup_inf_absorb] }

/-- An algebra `(B, ⊔, ⊓, ᶜ, ⊥, ⊤)` admits a compatible `BooleanAlgebra` structure if and only if
it satisfies `(B1)–(B4)`. -/
theorem exists_booleanAlgebra_iff_axioms (B : Type*) [Max B] [Min B] [Compl B] [Bot B] [Top B] :
    (∃ inst : BooleanAlgebra B,
      inst.toMax = ‹_› ∧ inst.toMin = ‹_› ∧ inst.toCompl = ‹_› ∧
        inst.toBot = ‹_› ∧ inst.toTop = ‹_›) ↔ IsBooleanAlgebraAxioms B := by
  refine ⟨?_, fun h ↦ ⟨booleanAlgebraOfAxioms h, rfl, rfl, rfl, rfl, rfl⟩⟩
  rintro ⟨inst, hmax, hmin, hcompl, hbot, htop⟩
  subst hmax hmin hcompl hbot htop; exact BooleanAlgebra.isBooleanAlgebraAxioms B

/-- A quasi-Boolean algebra (`QB`-algebra) is an algebra `(Q, ⊔, ⊓, ᶜ, ⊥, ⊤)` satisfying
`(QB1)–(QB5)`. -/
class QuasiBooleanAlgebra (Q : Type*) extends
    DistribQuasiLattice Q, Compl Q, Bot Q, Top Q where
  /-- Join with `⊤` yields `⊤` (`(QB2)`). -/
  sup_top : ∀ x : Q, x ⊔ ⊤ = ⊤
  /-- Meet with `⊥` yields `⊥` (`(QB2)`). -/
  inf_bot : ∀ x : Q, x ⊓ ⊥ = ⊥
  /-- Join with complement yields `⊤` (`(QB3)`). -/
  sup_compl : ∀ x : Q, x ⊔ xᶜ = ⊤
  /-- Meet with complement yields `⊥` (`(QB3)`). -/
  inf_compl : ∀ x : Q, x ⊓ xᶜ = ⊥
  /-- Complement of a self-meet equals self-join of the complement (`(QB4)`). -/
  compl_inf_self : ∀ x : Q, (x ⊓ x)ᶜ = xᶜ ⊔ xᶜ
  /-- Complement is involutive (`(QB5)`). -/
  compl_compl : ∀ x : Q, xᶜᶜ = x

attribute [simp, grind =] QuasiBooleanAlgebra.sup_top QuasiBooleanAlgebra.inf_bot
  QuasiBooleanAlgebra.sup_compl QuasiBooleanAlgebra.inf_compl QuasiBooleanAlgebra.compl_compl

/-- Every Boolean algebra is canonically a quasi-Boolean algebra with the same operations. -/
instance instQuasiBooleanAlgebraOfBooleanAlgebra {B : Type*} [BooleanAlgebra B] :
    QuasiBooleanAlgebra B where
  sup_comm := _root_.sup_comm; inf_comm := _root_.inf_comm
  sup_assoc x y z := (_root_.sup_assoc x y z).symm
  inf_assoc x y z := (_root_.inf_assoc x y z).symm
  sup_inf_self _ _ := (by simp); inf_sup_self _ _ := (by simp)
  sup_sup_idem_right _ _ := (by simp); inf_inf_idem_right _ _ := (by simp)
  sup_self_eq_inf_self _ := (by simp)
  sup_inf_left := _root_.sup_inf_left; inf_sup_left := _root_.inf_sup_left
  sup_top := sup_top_eq; inf_bot := inf_bot_eq
  sup_compl _ := sup_compl_eq_top; inf_compl _ := inf_compl_eq_bot
  compl_inf_self _ := (by simp); compl_compl := _root_.compl_compl

/-- Construct a flat quasi-Boolean algebra on `F` (`⊥ = ⊤ = z`, constant binary ops `z`) from an
involution `c` fixing `z`. -/
@[expose, instance_reducible]
def QuasiBooleanAlgebra.ofFlat {F : Type*} (z : F) (c : F → F) (hz : c z = z)
    (hinv : ∀ x : F, c (c x) = x) : QuasiBooleanAlgebra F where
  max _ _ := z; min _ _ := z; compl := c; bot := z; top := z
  sup_comm _ _ := rfl; inf_comm _ _ := rfl; sup_assoc _ _ _ := rfl; inf_assoc _ _ _ := rfl
  sup_inf_self _ _ := rfl; inf_sup_self _ _ := rfl
  sup_sup_idem_right _ _ := rfl; inf_inf_idem_right _ _ := rfl; sup_self_eq_inf_self _ := rfl
  sup_inf_left _ _ _ := rfl; inf_sup_left _ _ _ := rfl
  sup_top _ := rfl; inf_bot _ := rfl; sup_compl _ := rfl; inf_compl _ := rfl
  compl_inf_self _ := hz; compl_compl := hinv

/-- Transfer a `QuasiBooleanAlgebra` structure along a surjective map preserving operations. -/
@[expose, instance_reducible]
def QuasiBooleanAlgebra.ofSurjective {Q₁ Q₂ : Type*} [QuasiBooleanAlgebra Q₁]
    [Max Q₂] [Min Q₂] [Compl Q₂] [Bot Q₂] [Top Q₂] (f : Q₁ → Q₂) (hf : Function.Surjective f)
    (hsup : ∀ x y, f (x ⊔ y) = f x ⊔ f y) (hinf : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (hcompl : ∀ x, f xᶜ = (f x)ᶜ) (hbot : f ⊥ = ⊥) (htop : f ⊤ = ⊤) :
    QuasiBooleanAlgebra Q₂ where
  sup_comm := hf.forall₂.mpr fun _ _ ↦ by rw [← hsup, ← hsup, QuasiLattice.sup_comm]
  inf_comm := hf.forall₂.mpr fun _ _ ↦ by rw [← hinf, ← hinf, QuasiLattice.inf_comm]
  sup_assoc := hf.forall₃.mpr fun _ _ _ ↦ by simp only [← hsup, QuasiLattice.sup_assoc]
  inf_assoc := hf.forall₃.mpr fun _ _ _ ↦ by simp only [← hinf, QuasiLattice.inf_assoc]
  sup_inf_self := hf.forall₂.mpr fun _ _ ↦ by rw [← hinf, ← hsup, ← hsup, QuasiLattice.sup_inf_self]
  inf_sup_self := hf.forall₂.mpr fun _ _ ↦ by rw [← hsup, ← hinf, ← hinf, QuasiLattice.inf_sup_self]
  sup_sup_idem_right := hf.forall₂.mpr fun _ _ ↦ by
    simp only [← hsup, QuasiLattice.sup_sup_idem_right]
  inf_inf_idem_right := hf.forall₂.mpr fun _ _ ↦ by
    simp only [← hinf, QuasiLattice.inf_inf_idem_right]
  sup_self_eq_inf_self := hf.forall.mpr fun _ ↦ by
    rw [← hsup, ← hinf, QuasiLattice.sup_self_eq_inf_self]
  sup_inf_left := hf.forall₃.mpr fun _ _ _ ↦ by
    simp only [← hinf, ← hsup, DistribQuasiLattice.sup_inf_left]
  inf_sup_left := hf.forall₃.mpr fun _ _ _ ↦ by
    simp only [← hsup, ← hinf, DistribQuasiLattice.inf_sup_left]
  sup_top := hf.forall.mpr fun _ ↦ by rw [← htop, ← hsup, QuasiBooleanAlgebra.sup_top]
  inf_bot := hf.forall.mpr fun _ ↦ by rw [← hbot, ← hinf, QuasiBooleanAlgebra.inf_bot]
  sup_compl := hf.forall.mpr fun _ ↦ by rw [← hcompl, ← hsup, QuasiBooleanAlgebra.sup_compl, htop]
  inf_compl := hf.forall.mpr fun _ ↦ by rw [← hcompl, ← hinf, QuasiBooleanAlgebra.inf_compl, hbot]
  compl_inf_self := hf.forall.mpr fun _ ↦ by
    simp only [← hinf, ← hcompl, ← hsup, QuasiBooleanAlgebra.compl_inf_self]
  compl_compl := hf.forall.mpr fun _ ↦ by rw [← hcompl, ← hcompl, QuasiBooleanAlgebra.compl_compl]

section QuasiBooleanIdentities
variable {Q : Type*} [QuasiBooleanAlgebra Q]

theorem sup_top (x : Q) : x ⊔ ⊤ = ⊤ := QuasiBooleanAlgebra.sup_top x
@[simp, grind =] theorem top_sup (x : Q) : ⊤ ⊔ x = ⊤ := by
  rw [QuasiLattice.sup_comm, QuasiBooleanAlgebra.sup_top]
theorem inf_bot (x : Q) : x ⊓ ⊥ = ⊥ := QuasiBooleanAlgebra.inf_bot x
@[simp, grind =] theorem bot_inf (x : Q) : ⊥ ⊓ x = ⊥ := by
  rw [QuasiLattice.inf_comm, QuasiBooleanAlgebra.inf_bot]
theorem sup_compl (x : Q) : x ⊔ xᶜ = ⊤ := QuasiBooleanAlgebra.sup_compl x
@[simp, grind =] theorem compl_sup_self (x : Q) : xᶜ ⊔ x = ⊤ := by
  rw [QuasiLattice.sup_comm, QuasiBooleanAlgebra.sup_compl]
theorem inf_compl (x : Q) : x ⊓ xᶜ = ⊥ := QuasiBooleanAlgebra.inf_compl x
@[simp, grind =] theorem compl_inf_self' (x : Q) : xᶜ ⊓ x = ⊥ := by
  rw [QuasiLattice.inf_comm, QuasiBooleanAlgebra.inf_compl]
@[simp, grind =] theorem bot_sup_self : (⊥ : Q) ⊔ ⊥ = ⊥ := by
  rw [QuasiLattice.sup_self_eq_inf_self, QuasiBooleanAlgebra.inf_bot]
@[simp, grind =] theorem top_inf_self : (⊤ : Q) ⊓ ⊤ = ⊤ := by
  rw [← QuasiLattice.sup_self_eq_inf_self, QuasiBooleanAlgebra.sup_top]
@[simp, grind =] theorem inf_top_eq_inf_self (x : Q) : x ⊓ ⊤ = x ⊓ x := by
  rw [← QuasiBooleanAlgebra.sup_compl x, QuasiLattice.inf_sup_self]
@[simp, grind =] theorem top_inf_eq_inf_self (x : Q) : ⊤ ⊓ x = x ⊓ x := by
  rw [QuasiLattice.inf_comm, inf_top_eq_inf_self]
@[simp, grind =] theorem sup_bot_eq_sup_self (x : Q) : x ⊔ ⊥ = x ⊔ x := by
  rw [← QuasiBooleanAlgebra.inf_compl x, QuasiLattice.sup_inf_self]
@[simp, grind =] theorem bot_sup_eq_sup_self (x : Q) : ⊥ ⊔ x = x ⊔ x := by
  rw [QuasiLattice.sup_comm, sup_bot_eq_sup_self]

/-- Complement in a quasi-Boolean algebra is an involution, hence bijective. -/
theorem qb_compl_involutive : Function.Involutive (Compl.compl : Q → Q) :=
  QuasiBooleanAlgebra.compl_compl
theorem qb_compl_injective : Function.Injective (Compl.compl : Q → Q) :=
  qb_compl_involutive.injective
theorem qb_compl_surjective : Function.Surjective (Compl.compl : Q → Q) :=
  qb_compl_involutive.surjective
theorem qb_compl_bijective : Function.Bijective (Compl.compl : Q → Q) :=
  qb_compl_involutive.bijective
@[simp, grind =] theorem qb_compl_inj_iff {x y : Q} : xᶜ = yᶜ ↔ x = y := qb_compl_injective.eq_iff

/-- In a quasi-Boolean algebra, `⊤ᶜ = ⊥`. -/
@[simp, grind =] theorem compl_top_eq_bot : (⊤ : Q)ᶜ = ⊥ := by
  calc (⊤ : Q)ᶜ = (⊤ : Q)ᶜ ⊔ (⊤ : Q)ᶜ := by
        rw [← QuasiBooleanAlgebra.compl_inf_self, top_inf_self]
    _ = ⊥ := by rw [QuasiLattice.sup_self_eq_inf_self, ← inf_top_eq_inf_self, compl_inf_self']

/-- In a quasi-Boolean algebra, `⊥ᶜ = ⊤`. -/
@[simp, grind =] theorem compl_bot_eq_top : (⊥ : Q)ᶜ = ⊤ := by
  rw [← compl_top_eq_bot (Q := Q), QuasiBooleanAlgebra.compl_compl]

theorem compl_sup_self_eq (x : Q) : (x ⊔ x)ᶜ = xᶜ ⊔ xᶜ := by
  rw [QuasiLattice.sup_self_eq_inf_self, QuasiBooleanAlgebra.compl_inf_self]

private lemma eq_compl_of_idem_compl {a b : Q} (ha : a ⊔ a = a) (hb : b ⊔ b = b)
    (hsup : a ⊔ b = ⊤) (hinf : a ⊓ b = ⊥) : aᶜ = b := by
  have ha_inf : a ⊓ a = a := by rwa [← QuasiLattice.sup_self_eq_inf_self]
  have hac : aᶜ ⊓ aᶜ = aᶜ := by
    rw [← QuasiLattice.sup_self_eq_inf_self, ← QuasiBooleanAlgebra.compl_inf_self, ha_inf]
  have hb_inf : b ⊓ b = b := by rwa [← QuasiLattice.sup_self_eq_inf_self]
  have h1 : b = b ⊓ aᶜ := by
    calc b = b ⊓ (a ⊔ aᶜ) := by rw [QuasiBooleanAlgebra.sup_compl a, inf_top_eq_inf_self, hb_inf]
      _ = b ⊓ aᶜ := by rw [DistribQuasiLattice.inf_sup_left, QuasiLattice.inf_comm b a, hinf,
        bot_sup_eq_sup_self, sup_idem_of_inf]
  have h2 : aᶜ = aᶜ ⊓ b := by
    calc aᶜ = aᶜ ⊓ (a ⊔ b) := by rw [hsup, inf_top_eq_inf_self, hac]
      _ = aᶜ ⊓ b := by rw [DistribQuasiLattice.inf_sup_left, compl_inf_self', bot_sup_eq_sup_self,
        sup_idem_of_inf]
  exact h2.trans ((QuasiLattice.inf_comm aᶜ b).trans h1.symm)

/-- De Morgan's law for join in any quasi-Boolean algebra: `(x ⊔ y)ᶜ = xᶜ ⊓ yᶜ`. -/
@[simp, grind =] theorem compl_sup_distrib (x y : Q) : (x ⊔ y)ᶜ = xᶜ ⊓ yᶜ := by
  apply eq_compl_of_idem_compl (sup_idem_of_sup x y) (sup_idem_of_inf xᶜ yᶜ)
  · have h1 : (x ⊔ y) ⊔ xᶜ = ⊤ := by
      calc (x ⊔ y) ⊔ xᶜ = y ⊔ (x ⊔ xᶜ) := by ac_rfl
        _ = ⊤ := by simp
    have h2 : (x ⊔ y) ⊔ yᶜ = ⊤ := by
      calc (x ⊔ y) ⊔ yᶜ = x ⊔ (y ⊔ yᶜ) := by ac_rfl
        _ = ⊤ := by simp
    rw [DistribQuasiLattice.sup_inf_left, h1, h2, top_inf_self]
  · have h1 : x ⊓ (xᶜ ⊓ yᶜ) = ⊥ := by
      calc x ⊓ (xᶜ ⊓ yᶜ) = (x ⊓ xᶜ) ⊓ yᶜ := by ac_rfl
        _ = ⊥ := by simp
    have h2 : y ⊓ (xᶜ ⊓ yᶜ) = ⊥ := by
      calc y ⊓ (xᶜ ⊓ yᶜ) = xᶜ ⊓ (y ⊓ yᶜ) := by ac_rfl
        _ = ⊥ := by simp
    rw [DistribQuasiLattice.inf_sup_right, h1, h2, bot_sup_self]

/-- De Morgan's law for meet in any quasi-Boolean algebra: `(x ⊓ y)ᶜ = xᶜ ⊔ yᶜ`. -/
@[simp, grind =] theorem compl_inf_distrib (x y : Q) : (x ⊓ y)ᶜ = xᶜ ⊔ yᶜ := by
  apply qb_compl_injective; simp
end QuasiBooleanIdentities

/-- A quasi-Boolean algebra `Q` is flat if `⊤ = ⊥` (`1 = 0`). -/
@[expose] def IsFlat (Q : Type*) [QuasiBooleanAlgebra Q] : Prop := (⊤ : Q) = ⊥
theorem isFlat_def (Q : Type*) [QuasiBooleanAlgebra Q] : IsFlat Q = ((⊤ : Q) = ⊥) := rfl
@[simp, grind =] theorem isFlat_iff (Q : Type*) [QuasiBooleanAlgebra Q] :
    IsFlat Q ↔ (⊤ : Q) = ⊥ := Iff.rfl
theorem not_isFlat_iff (Q : Type*) [QuasiBooleanAlgebra Q] : ¬ IsFlat Q ↔ (⊤ : Q) ≠ ⊥ := Iff.rfl
/-- Any non-flat quasi-Boolean algebra has at least two distinct elements (`⊤ ≠ ⊥`). -/
theorem nontrivial_of_not_isFlat {Q : Type*} [QuasiBooleanAlgebra Q] (h : ¬ IsFlat Q) :
    Nontrivial Q := ⟨⟨⊤, ⊥, h⟩⟩

/-- In a flat quasi-Boolean algebra, every join equals `⊥`. -/
theorem sup_eq_bot_of_isFlat {Q : Type*} [QuasiBooleanAlgebra Q] (h : IsFlat Q) (x y : Q) :
    x ⊔ y = ⊥ := by
  have hx (z : Q) : z ⊔ z = ⊥ := by
    rw [← sup_bot_eq_sup_self, ← h, QuasiBooleanAlgebra.sup_top, h]
  rw [← sup_sup_idem_left, hx x, bot_sup_eq_sup_self, hx y]

/-- In a flat quasi-Boolean algebra, every meet equals `⊥`. -/
theorem inf_eq_bot_of_isFlat {Q : Type*} [QuasiBooleanAlgebra Q] (h : IsFlat Q) (x y : Q) :
    x ⊓ y = ⊥ := by
  rw [← inf_sup_self_right, ← sup_self_inf_left, sup_eq_bot_of_isFlat h x x,
    sup_eq_bot_of_isFlat h y y, QuasiBooleanAlgebra.inf_bot]

/-! ### 3. Regular and irregular elements and the regular Boolean subalgebra -/

/-- An element `x` of a quasi-Boolean algebra is regular if `x ⊔ x = x`. -/
@[expose] def IsRegular {Q : Type*} [QuasiBooleanAlgebra Q] (x : Q) : Prop := x ⊔ x = x
/-- An element `x` of a quasi-Boolean algebra is irregular if it is not regular. -/
@[expose] def IsIrregular {Q : Type*} [QuasiBooleanAlgebra Q] (x : Q) : Prop := ¬ IsRegular x
/-- The set $\mathscr{R}(Q)$ of all regular elements of a quasi-Boolean algebra `Q`. -/
@[expose] def regularSet (Q : Type*) [QuasiBooleanAlgebra Q] : Set Q := {x | IsRegular x}
/-- The set $\mathscr{IR}(Q)$ of all irregular elements of a quasi-Boolean algebra `Q`. -/
@[expose] def irregularSet (Q : Type*) [QuasiBooleanAlgebra Q] : Set Q := {x | IsIrregular x}
theorem regularSet_def (Q : Type*) [QuasiBooleanAlgebra Q] : regularSet Q = {x | IsRegular x} :=
  rfl
theorem irregularSet_def (Q : Type*) [QuasiBooleanAlgebra Q] :
    irregularSet Q = {x | IsIrregular x} := rfl

section RegularElements
variable {Q : Type*} [QuasiBooleanAlgebra Q]

theorem isRegular_def (x : Q) : IsRegular x = (x ⊔ x = x) := rfl
@[simp, grind =] theorem isRegular_iff {x : Q} : IsRegular x ↔ x ⊔ x = x := Iff.rfl
/-- An element is regular iff `x ⊓ x = x`. -/
theorem isRegular_iff_inf {x : Q} : IsRegular x ↔ x ⊓ x = x := by
  rw [isRegular_iff, QuasiLattice.sup_self_eq_inf_self]
@[simp, grind =] theorem mem_regularSet_iff {x : Q} : x ∈ regularSet Q ↔ IsRegular x := Iff.rfl
theorem isIrregular_def (x : Q) : IsIrregular x = ¬ IsRegular x := rfl
@[grind =] theorem isIrregular_iff {x : Q} : IsIrregular x ↔ ¬ IsRegular x := Iff.rfl
@[simp] theorem not_isIrregular_iff {x : Q} : ¬ IsIrregular x ↔ IsRegular x := not_not
@[simp, grind =] theorem mem_irregularSet_iff {x : Q} : x ∈ irregularSet Q ↔ IsIrregular x :=
  Iff.rfl
theorem irregularSet_eq_compl : irregularSet Q = (regularSet Q)ᶜ := rfl
theorem disjoint_regularSet_irregularSet : Disjoint (regularSet Q) (irregularSet Q) :=
  Set.disjoint_iff.mpr fun _ ⟨h₁, h₂⟩ ↦ h₂ h₁
theorem regularSet_union_irregularSet : regularSet Q ∪ irregularSet Q = Set.univ :=
  Set.union_compl_self (regularSet Q)

@[grind .] theorem isRegular_bot : IsRegular (⊥ : Q) := bot_sup_self
@[grind .] theorem isRegular_top : IsRegular (⊤ : Q) := QuasiBooleanAlgebra.sup_top ⊤
@[grind .] theorem isRegular_sup (x y : Q) : IsRegular (x ⊔ y) := sup_idem_of_sup x y
theorem isRegular_sup_self (x : Q) : IsRegular (x ⊔ x) := isRegular_sup x x
@[grind .] theorem isRegular_inf (x y : Q) : IsRegular (x ⊓ y) := sup_idem_of_inf x y
theorem isRegular_inf_self (x : Q) : IsRegular (x ⊓ x) := isRegular_inf x x
/-- Regularity is preserved under complementation. -/
theorem IsRegular.compl {x : Q} (hx : IsRegular x) : IsRegular xᶜ := by
  rw [isRegular_iff, ← compl_sup_self_eq, hx]
@[grind =] theorem isRegular_compl_iff {x : Q} : IsRegular xᶜ ↔ IsRegular x :=
  ⟨fun h ↦ by simpa using h.compl, IsRegular.compl⟩
theorem IsIrregular.compl {x : Q} (hx : IsIrregular x) : IsIrregular xᶜ := by
  rwa [isIrregular_iff, isRegular_compl_iff]
@[simp, grind =] theorem isIrregular_compl_iff {x : Q} : IsIrregular xᶜ ↔ IsIrregular x := by
  rw [isIrregular_iff, isIrregular_iff, isRegular_compl_iff]
theorem IsRegular.sup_eq_self {x : Q} (hx : IsRegular x) : x ⊔ x = x := hx
theorem IsRegular.inf_eq_self {x : Q} (hx : IsRegular x) : x ⊓ x = x := isRegular_iff_inf.mp hx
end RegularElements

/-- Every element of a Boolean algebra is regular when viewed as a quasi-Boolean algebra. -/
theorem isRegular_of_booleanAlgebra {B : Type*} [BooleanAlgebra B] (x : B) : IsRegular x :=
  sup_idem x
@[simp] theorem regularSet_eq_univ_of_booleanAlgebra (B : Type*) [BooleanAlgebra B] :
    regularSet B = Set.univ := Set.eq_univ_of_forall isRegular_of_booleanAlgebra

/-- A quasi-Boolean algebra in which every element is regular carries a canonical `BooleanAlgebra`
structure with the same operations. -/
@[expose, instance_reducible]
def booleanAlgebraOfForallIsRegular {Q : Type*} [QuasiBooleanAlgebra Q]
    (hreg : ∀ x : Q, IsRegular x) : BooleanAlgebra Q :=
  booleanAlgebraOfAxioms
    { sup_comm := QuasiLattice.sup_comm, inf_comm := QuasiLattice.inf_comm
      sup_assoc := QuasiLattice.sup_assoc, inf_assoc := QuasiLattice.inf_assoc
      sup_inf_absorb := fun x y ↦ (QuasiLattice.sup_inf_self x y).trans (hreg x)
      inf_sup_absorb := fun x y ↦ (QuasiLattice.inf_sup_self x y).trans (hreg x).inf_eq_self
      sup_inf_left := DistribQuasiLattice.sup_inf_left
      inf_sup_left := DistribQuasiLattice.inf_sup_left
      sup_top := QuasiBooleanAlgebra.sup_top, inf_bot := QuasiBooleanAlgebra.inf_bot
      sup_compl := QuasiBooleanAlgebra.sup_compl, inf_compl := QuasiBooleanAlgebra.inf_compl }

/-- The regular subalgebra $\mathscr{R}(\mathbf{Q})$ of a quasi-Boolean algebra `Q`. -/
@[ext] structure RegularSubalgebra (Q : Type*) [QuasiBooleanAlgebra Q] where
  /-- The underlying element of `Q`. -/
  val : Q
  /-- Proof that the underlying element is regular. -/
  property : IsRegular val
  deriving DecidableEq

attribute [coe] RegularSubalgebra.val

namespace RegularSubalgebra
/-- Canonical equivalence between `RegularSubalgebra Q` and `regularSet Q`. -/
@[expose] def equivRegularSet (Q : Type*) [QuasiBooleanAlgebra Q] :
    RegularSubalgebra Q ≃ regularSet Q :=
  ⟨fun x ↦ ⟨x.val, x.property⟩, fun x ↦ ⟨x.1, x.2⟩,
   fun x ↦ by cases x; rfl, fun x ↦ by cases x; rfl⟩

section Operations
variable {Q : Type*} [QuasiBooleanAlgebra Q]

instance instCoeOut : CoeOut (RegularSubalgebra Q) Q := ⟨RegularSubalgebra.val⟩
@[simp] theorem coe_mk (x : Q) (hx : IsRegular x) :
    ((⟨x, hx⟩ : RegularSubalgebra Q) : Q) = x := rfl
@[simp] theorem coe_inj {x y : RegularSubalgebra Q} : (x : Q) = (y : Q) ↔ x = y :=
  ⟨fun h ↦ RegularSubalgebra.ext h, congrArg RegularSubalgebra.val⟩
@[grind .] theorem coe_isRegular (x : RegularSubalgebra Q) : IsRegular (x : Q) := x.property
@[simp] theorem coe_sup_self (x : RegularSubalgebra Q) : (x : Q) ⊔ (x : Q) = (x : Q) := x.property

instance instMax : Max (RegularSubalgebra Q) := ⟨fun x y ↦ ⟨(x : Q) ⊔ (y : Q), isRegular_sup _ _⟩⟩
instance instMin : Min (RegularSubalgebra Q) := ⟨fun x y ↦ ⟨(x : Q) ⊓ (y : Q), isRegular_inf _ _⟩⟩
instance instCompl : Compl (RegularSubalgebra Q) := ⟨fun x ↦ ⟨(x : Q)ᶜ, x.property.compl⟩⟩
instance instBot : Bot (RegularSubalgebra Q) := ⟨⟨⊥, isRegular_bot⟩⟩
instance instTop : Top (RegularSubalgebra Q) := ⟨⟨⊤, isRegular_top⟩⟩

@[simp, norm_cast, grind =] theorem coe_sup (x y : RegularSubalgebra Q) :
    ((x ⊔ y : RegularSubalgebra Q) : Q) = (x : Q) ⊔ (y : Q) := rfl
@[simp, norm_cast, grind =] theorem coe_inf (x y : RegularSubalgebra Q) :
    ((x ⊓ y : RegularSubalgebra Q) : Q) = (x : Q) ⊓ (y : Q) := rfl
@[simp, norm_cast, grind =] theorem coe_compl (x : RegularSubalgebra Q) :
    ((xᶜ : RegularSubalgebra Q) : Q) = (x : Q)ᶜ := rfl
@[simp, norm_cast, grind =] theorem coe_bot : ((⊥ : RegularSubalgebra Q) : Q) = ⊥ := rfl
@[simp, norm_cast, grind =] theorem coe_top : ((⊤ : RegularSubalgebra Q) : Q) = ⊤ := rfl
@[simp] theorem mk_sup_mk (x y : Q) (hx : IsRegular x) (hy : IsRegular y) :
    (⟨x, hx⟩ : RegularSubalgebra Q) ⊔ ⟨y, hy⟩ = ⟨x ⊔ y, isRegular_sup x y⟩ := rfl
@[simp] theorem mk_inf_mk (x y : Q) (hx : IsRegular x) (hy : IsRegular y) :
    (⟨x, hx⟩ : RegularSubalgebra Q) ⊓ ⟨y, hy⟩ = ⟨x ⊓ y, isRegular_inf x y⟩ := rfl
@[simp] theorem compl_mk (x : Q) (hx : IsRegular x) :
    (⟨x, hx⟩ : RegularSubalgebra Q)ᶜ = ⟨xᶜ, hx.compl⟩ := rfl

/-- The regular elements $\mathscr{R}(\mathbf{Q})$ form a Boolean algebra. -/
instance instBooleanAlgebra : BooleanAlgebra (RegularSubalgebra Q) :=
  booleanAlgebraOfAxioms
    { sup_comm := fun _ _ ↦ RegularSubalgebra.ext (QuasiLattice.sup_comm _ _)
      inf_comm := fun _ _ ↦ RegularSubalgebra.ext (QuasiLattice.inf_comm _ _)
      sup_assoc := fun _ _ _ ↦ RegularSubalgebra.ext (QuasiLattice.sup_assoc _ _ _)
      inf_assoc := fun _ _ _ ↦ RegularSubalgebra.ext (QuasiLattice.inf_assoc _ _ _)
      sup_inf_absorb := fun x y ↦
        RegularSubalgebra.ext ((QuasiLattice.sup_inf_self (x : Q) (y : Q)).trans x.property)
      inf_sup_absorb := fun x y ↦ RegularSubalgebra.ext
        ((QuasiLattice.inf_sup_self (x : Q) (y : Q)).trans x.property.inf_eq_self)
      sup_inf_left := fun _ _ _ ↦ RegularSubalgebra.ext (DistribQuasiLattice.sup_inf_left _ _ _)
      inf_sup_left := fun _ _ _ ↦ RegularSubalgebra.ext (DistribQuasiLattice.inf_sup_left _ _ _)
      sup_top := fun _ ↦ RegularSubalgebra.ext (QuasiBooleanAlgebra.sup_top _)
      inf_bot := fun _ ↦ RegularSubalgebra.ext (QuasiBooleanAlgebra.inf_bot _)
      sup_compl := fun _ ↦ RegularSubalgebra.ext (QuasiBooleanAlgebra.sup_compl _)
      inf_compl := fun _ ↦ RegularSubalgebra.ext (QuasiBooleanAlgebra.inf_compl _) }

@[simp] theorem le_iff {x y : RegularSubalgebra Q} : x ≤ y ↔ (x : Q) ⊔ (y : Q) = (y : Q) := by
  change x ⊔ y = y ↔ _; rw [← coe_inj, coe_sup]

instance instFintype [Fintype Q] [DecidableEq Q] : Fintype (RegularSubalgebra Q) :=
  Fintype.ofEquiv {x : Q // x ⊔ x = x}
    ⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.val, x.property⟩,
     fun x ↦ by cases x; rfl, fun x ↦ by cases x; rfl⟩
end Operations
end RegularSubalgebra

/-! ### 4. The canonical quasi-order and its algebraic properties -/

/-- The canonical quasi-order on a quasi-Boolean algebra: `qle x y` holds iff `x ⊔ y = y ⊔ y`. -/
@[expose] def qle {Q : Type*} [QuasiBooleanAlgebra Q] (x y : Q) : Prop := x ⊔ y = y ⊔ y

section QuasiOrder
variable {Q : Type*} [QuasiBooleanAlgebra Q]

theorem qle_def (x y : Q) : qle x y = (x ⊔ y = y ⊔ y) := rfl
@[grind =] theorem qle_iff_sup {x y : Q} : qle x y ↔ x ⊔ y = y ⊔ y := Iff.rfl

/-- Equivalent meet characterization of the quasi-order: `qle x y ↔ x ⊓ y = x ⊓ x`. -/
theorem qle_iff_inf {x y : Q} : qle x y ↔ x ⊓ y = x ⊓ x := by
  rw [qle_iff_sup]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc x ⊓ y = x ⊓ (x ⊔ y) := by rw [← inf_sup_self_right x y, h]
      _ = x ⊓ x := QuasiLattice.inf_sup_self x y
  · calc x ⊔ y = (x ⊓ x) ⊔ y := (inf_self_sup_left x y).symm
      _ = y ⊔ (y ⊓ x) := by rw [← h]; ac_rfl
      _ = y ⊔ y := QuasiLattice.sup_inf_self y x

/-- The relation `qle` is reflexive. -/
@[refl, grind .] theorem qle_refl (x : Q) : qle x x := rfl
/-- The relation `qle` is transitive, forming a preorder (`IsPreorder`). -/
theorem qle_trans {x y z : Q} (hxy : qle x y) (hyz : qle y z) : qle x z := by
  rw [qle_iff_sup] at *
  calc x ⊔ z = x ⊔ (y ⊔ z) := by rw [← QuasiLattice.sup_sup_idem_right x z, hyz]
    _ = (y ⊔ y) ⊔ z := by rw [QuasiLattice.sup_assoc, hxy]
    _ = z ⊔ z := by rw [sup_sup_idem_left, hyz]

instance instIsPreorderQle : IsPreorder Q qle where refl := qle_refl; trans _ _ _ := qle_trans
@[simp, grind .] theorem bot_qle (x : Q) : qle ⊥ x := bot_sup_eq_sup_self x
@[simp, grind .] theorem qle_top (x : Q) : qle x ⊤ := by
  rw [qle_iff_sup, QuasiBooleanAlgebra.sup_top, QuasiBooleanAlgebra.sup_top]
@[simp, grind .] theorem inf_self_qle (x : Q) : qle (x ⊓ x) x := by
  rw [qle_iff_sup, inf_self_sup_left]
@[simp, grind .] theorem qle_sup_self (x : Q) : qle x (x ⊔ x) := by
  rw [qle_iff_sup, QuasiLattice.sup_sup_idem_right, sup_idem_of_sup]

/-- Mutual quasi-inequalities imply equal self-meets and equal self-joins. -/
theorem inf_self_eq_of_qle_antisymm {x y : Q} (hxy : qle x y) (hyx : qle y x) :
    x ⊓ x = y ⊓ y := by rw [qle_iff_inf] at hxy hyx; rw [← hxy, ← hyx, QuasiLattice.inf_comm]
theorem sup_self_eq_of_qle_antisymm {x y : Q} (hxy : qle x y) (hyx : qle y x) :
    x ⊔ x = y ⊔ y := by
  rw [QuasiLattice.sup_self_eq_inf_self x, QuasiLattice.sup_self_eq_inf_self y]
  exact inf_self_eq_of_qle_antisymm hxy hyx
/-- On regular elements, the quasi-order `qle` is antisymmetric. -/
theorem eq_of_isRegular_of_qle_antisymm {x y : Q} (hx : IsRegular x) (hy : IsRegular y)
    (hxy : qle x y) (hyx : qle y x) : x = y := by
  rw [← hx.sup_eq_self, ← hy.sup_eq_self]; exact sup_self_eq_of_qle_antisymm hxy hyx

/-- Meet and join are monotone and complement is antitone with respect to `qle`. -/
theorem qle_inf_of_qle {x y u v : Q} (hxy : qle x y) (huv : qle u v) : qle (x ⊓ u) (y ⊓ v) := by
  rw [qle_iff_inf] at *
  calc (x ⊓ u) ⊓ (y ⊓ v) = (x ⊓ y) ⊓ (u ⊓ v) := by ac_rfl
    _ = (x ⊓ u) ⊓ (x ⊓ u) := by rw [hxy, huv]; ac_rfl
theorem qle_sup_of_qle {x y u v : Q} (hxy : qle x y) (huv : qle u v) : qle (x ⊔ u) (y ⊔ v) := by
  rw [qle_iff_sup] at *
  calc (x ⊔ u) ⊔ (y ⊔ v) = (x ⊔ y) ⊔ (u ⊔ v) := by ac_rfl
    _ = (y ⊔ v) ⊔ (y ⊔ v) := by rw [hxy, huv]; ac_rfl
theorem qle_compl_of_qle {x y : Q} (hxy : qle x y) : qle yᶜ xᶜ := by
  rw [qle_iff_sup] at hxy; rw [qle_iff_inf]
  have h := congrArg Compl.compl hxy
  rw [compl_sup_distrib, compl_sup_distrib] at h; rwa [QuasiLattice.inf_comm] at h
@[simp, grind =] theorem qle_compl_iff {x y : Q} : qle yᶜ xᶜ ↔ qle x y :=
  ⟨fun h ↦ by simpa using qle_compl_of_qle h, qle_compl_of_qle⟩
end QuasiOrder

/-- On any Boolean algebra, `qle` coincides with the lattice order `≤`. -/
theorem qle_iff_le {B : Type*} [BooleanAlgebra B] {x y : B} : qle x y ↔ x ≤ y := by
  rw [qle_iff_sup, sup_idem, sup_eq_right]

/-! ### 5. Homomorphisms, embeddings, epimorphisms, isomorphisms, and direct products -/

/-- Typeclass for maps between quasi-Boolean algebras preserving `⊔`, `⊓`, `ᶜ`, `⊥`, and `⊤`. -/
class QBHomClass (F : Type*) (Q₁ Q₂ : outParam Type*)
    [QuasiBooleanAlgebra Q₁] [QuasiBooleanAlgebra Q₂] [FunLike F Q₁ Q₂] : Prop extends
    SupHomClass F Q₁ Q₂, InfHomClass F Q₁ Q₂, BotHomClass F Q₁ Q₂, TopHomClass F Q₁ Q₂ where
  /-- A quasi-Boolean homomorphism preserves complements. -/
  map_compl : ∀ (f : F) (x : Q₁), f xᶜ = (f x)ᶜ

attribute [simp, grind =] QBHomClass.map_compl

/-- Any `QBHomClass` morphism preserves regular elements. -/
theorem map_isRegular {F Q₁ Q₂ : Type*} [QuasiBooleanAlgebra Q₁] [QuasiBooleanAlgebra Q₂]
    [FunLike F Q₁ Q₂] [QBHomClass F Q₁ Q₂] (f : F) {x : Q₁} (hx : IsRegular x) :
    IsRegular (f x) := by rw [isRegular_iff, ← SupHomClass.map_sup, hx.sup_eq_self]

/-- Any `QBHomClass` morphism is monotone with respect to `qle`. -/
theorem map_qle {F Q₁ Q₂ : Type*} [QuasiBooleanAlgebra Q₁] [QuasiBooleanAlgebra Q₂]
    [FunLike F Q₁ Q₂] [QBHomClass F Q₁ Q₂] (f : F) {x y : Q₁} (h : qle x y) :
    qle (f x) (f y) := by
  rw [qle_iff_sup] at *; rw [← SupHomClass.map_sup, h, SupHomClass.map_sup]

/-- A homomorphism of quasi-Boolean algebras (`QB`-homomorphism) preserves `⊔`, `⊓`, `ᶜ`, `⊥`. -/
structure QBHom (Q₁ Q₂ : Type*) [QuasiBooleanAlgebra Q₁] [QuasiBooleanAlgebra Q₂] where
  /-- Underlying function of a `QB`-homomorphism. -/
  toFun : Q₁ → Q₂
  /-- Preservation of join. -/
  map_sup' : ∀ x y : Q₁, toFun (x ⊔ y) = toFun x ⊔ toFun y
  /-- Preservation of meet. -/
  map_inf' : ∀ x y : Q₁, toFun (x ⊓ y) = toFun x ⊓ toFun y
  /-- Preservation of complement. -/
  map_compl' : ∀ x : Q₁, toFun xᶜ = (toFun x)ᶜ
  /-- Preservation of `⊥`. -/
  map_bot' : toFun ⊥ = ⊥

namespace QBHom
/-- The identity `QB`-homomorphism on `Q`. -/
@[expose] def id (Q : Type*) [QuasiBooleanAlgebra Q] : QBHom Q Q :=
  ⟨_root_.id, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, rfl⟩

section Basic
variable {Q₁ Q₂ Q₃ : Type*} [QuasiBooleanAlgebra Q₁] [QuasiBooleanAlgebra Q₂]
  [QuasiBooleanAlgebra Q₃]

instance instFunLike : FunLike (QBHom Q₁ Q₂) Q₁ Q₂ where
  coe := QBHom.toFun
  coe_injective f g h := by cases f; cases g; congr

instance instQBHomClass : QBHomClass (QBHom Q₁ Q₂) Q₁ Q₂ where
  map_sup := QBHom.map_sup'; map_inf := QBHom.map_inf'
  map_compl := QBHom.map_compl'; map_bot := QBHom.map_bot'
  map_top f := by
    change f.toFun ⊤ = ⊤
    rw [← compl_bot_eq_top (Q := Q₁), f.map_compl', f.map_bot', compl_bot_eq_top]

@[ext] theorem ext {f g : QBHom Q₁ Q₂} (h : ∀ x : Q₁, f x = g x) : f = g := DFunLike.ext f g h
@[simp] theorem coe_mk (f : Q₁ → Q₂) (hsup hinf hcompl hbot) :
    ((⟨f, hsup, hinf, hcompl, hbot⟩ : QBHom Q₁ Q₂) : Q₁ → Q₂) = f := rfl
/-- Every `QB`-homomorphism preserves `⊤` (`f 1 = 1`). -/
@[grind =] protected theorem map_top (f : QBHom Q₁ Q₂) : f ⊤ = ⊤ := TopHomClass.map_top f
@[grind =] protected theorem map_bot (f : QBHom Q₁ Q₂) : f ⊥ = ⊥ := BotHomClass.map_bot f
protected theorem map_sup (f : QBHom Q₁ Q₂) (x y : Q₁) : f (x ⊔ y) = f x ⊔ f y :=
  SupHomClass.map_sup f x y
protected theorem map_inf (f : QBHom Q₁ Q₂) (x y : Q₁) : f (x ⊓ y) = f x ⊓ f y :=
  InfHomClass.map_inf f x y
protected theorem map_compl (f : QBHom Q₁ Q₂) (x : Q₁) : f xᶜ = (f x)ᶜ := QBHomClass.map_compl f x
@[simp, grind =] theorem id_apply (x : Q₁) : QBHom.id Q₁ x = x := rfl

/-- Composition of `QB`-homomorphisms. -/
@[expose] def comp (g : QBHom Q₂ Q₃) (f : QBHom Q₁ Q₂) : QBHom Q₁ Q₃ :=
  ⟨fun x ↦ g (f x), fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ ↦ by simp, by simp⟩
@[simp, grind =] theorem comp_apply (g : QBHom Q₂ Q₃) (f : QBHom Q₁ Q₂) (x : Q₁) :
    g.comp f x = g (f x) := rfl
end Basic
end QBHom

/-- A `QB`-epimorphism is a surjective `QB`-homomorphism. -/
@[expose] def IsQBEpimorphism {Q₁ Q₂ : Type*} [QuasiBooleanAlgebra Q₁] [QuasiBooleanAlgebra Q₂]
    (f : QBHom Q₁ Q₂) : Prop := Function.Surjective f
theorem isQBEpimorphism_def {Q₁ Q₂ : Type*} [QuasiBooleanAlgebra Q₁] [QuasiBooleanAlgebra Q₂]
    (f : QBHom Q₁ Q₂) : IsQBEpimorphism f = Function.Surjective f := rfl
@[simp, grind =] theorem isQBEpimorphism_iff {Q₁ Q₂ : Type*} [QuasiBooleanAlgebra Q₁]
    [QuasiBooleanAlgebra Q₂] {f : QBHom Q₁ Q₂} : IsQBEpimorphism f ↔ Function.Surjective f :=
  Iff.rfl

/-- A `QB`-embedding is an injective `QB`-homomorphism. -/
structure QBEmbedding (Q₁ Q₂ : Type*) [QuasiBooleanAlgebra Q₁] [QuasiBooleanAlgebra Q₂] extends
    QBHom Q₁ Q₂ where
  /-- Injectivity of the underlying function. -/
  inj' : Function.Injective toFun

namespace QBEmbedding
/-- The identity `QB`-embedding on `Q`. -/
@[expose] def refl (Q : Type*) [QuasiBooleanAlgebra Q] : QBEmbedding Q Q :=
  ⟨QBHom.id Q, Function.injective_id⟩
/-- Canonical embedding of $\mathscr{R}(\mathbf{Q})$ into `Q`. -/
@[expose] def regularSubtype (Q : Type*) [QuasiBooleanAlgebra Q] :
    QBEmbedding (RegularSubalgebra Q) Q :=
  ⟨⟨RegularSubalgebra.val, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, rfl⟩,
   fun _ _ h ↦ RegularSubalgebra.ext h⟩

section Basic
variable {Q₁ Q₂ Q₃ : Type*} [QuasiBooleanAlgebra Q₁] [QuasiBooleanAlgebra Q₂]
  [QuasiBooleanAlgebra Q₃]

instance instFunLike : FunLike (QBEmbedding Q₁ Q₂) Q₁ Q₂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact QBHom.ext (congrFun h)
instance instEmbeddingLike : EmbeddingLike (QBEmbedding Q₁ Q₂) Q₁ Q₂ := ⟨QBEmbedding.inj'⟩
instance instQBHomClass : QBHomClass (QBEmbedding Q₁ Q₂) Q₁ Q₂ where
  map_sup f := f.map_sup'; map_inf f := f.map_inf'
  map_compl f := f.map_compl'; map_bot f := f.map_bot'; map_top f := f.toQBHom.map_top

@[ext] theorem ext {f g : QBEmbedding Q₁ Q₂} (h : ∀ x : Q₁, f x = g x) : f = g :=
  DFunLike.ext f g h
@[simp] theorem coe_toQBHom (f : QBEmbedding Q₁ Q₂) : (f.toQBHom : Q₁ → Q₂) = f := rfl
@[grind =] protected theorem map_top (f : QBEmbedding Q₁ Q₂) : f ⊤ = ⊤ :=
  TopHomClass.map_top f
@[grind =] protected theorem map_bot (f : QBEmbedding Q₁ Q₂) : f ⊥ = ⊥ :=
  BotHomClass.map_bot f
theorem injective (f : QBEmbedding Q₁ Q₂) : Function.Injective f := f.inj'

/-- A `QB`-embedding reflects and preserves regularity, irregularity, and `qle`. -/
@[grind =] theorem map_isRegular_iff (f : QBEmbedding Q₁ Q₂) {x : Q₁} :
    IsRegular (f x) ↔ IsRegular x := by
  rw [isRegular_iff, isRegular_iff, ← SupHomClass.map_sup, f.injective.eq_iff]
@[simp, grind =] theorem map_isIrregular_iff (f : QBEmbedding Q₁ Q₂) {x : Q₁} :
    IsIrregular (f x) ↔ IsIrregular x := by
  rw [isIrregular_iff, isIrregular_iff, f.map_isRegular_iff]
@[simp, grind =] theorem map_qle_iff (f : QBEmbedding Q₁ Q₂) {x y : Q₁} :
    qle (f x) (f y) ↔ qle x y := by
  rw [qle_iff_sup, qle_iff_sup, ← SupHomClass.map_sup, ← SupHomClass.map_sup, f.injective.eq_iff]
@[simp, grind =] theorem refl_apply (x : Q₁) : QBEmbedding.refl Q₁ x = x := rfl
@[simp] theorem regularSubtype_apply (x : RegularSubalgebra Q₁) : regularSubtype Q₁ x = (x : Q₁) :=
  rfl

/-- Composition of `QB`-embeddings. -/
@[expose] def trans (f : QBEmbedding Q₁ Q₂) (g : QBEmbedding Q₂ Q₃) : QBEmbedding Q₁ Q₃ :=
  ⟨g.toQBHom.comp f.toQBHom, g.injective.comp f.injective⟩
@[simp, grind =] theorem trans_apply (f : QBEmbedding Q₁ Q₂) (g : QBEmbedding Q₂ Q₃) (x : Q₁) :
    f.trans g x = g (f x) := rfl

/-- Restriction of a `QB`-embedding to the regular Boolean subalgebras. -/
@[expose] def restrictRegular (f : QBEmbedding Q₁ Q₂) :
    QBEmbedding (RegularSubalgebra Q₁) (RegularSubalgebra Q₂) :=
  ⟨⟨fun x ↦ ⟨f x.val, map_isRegular f x.property⟩,
    fun x y ↦ RegularSubalgebra.ext (SupHomClass.map_sup f x.val y.val),
    fun x y ↦ RegularSubalgebra.ext (InfHomClass.map_inf f x.val y.val),
    fun x ↦ RegularSubalgebra.ext (QBHomClass.map_compl f x.val),
    RegularSubalgebra.ext (BotHomClass.map_bot f)⟩,
   fun _ _ h ↦ RegularSubalgebra.ext <| f.injective (congrArg RegularSubalgebra.val h)⟩
@[simp] theorem coe_restrictRegular_apply (f : QBEmbedding Q₁ Q₂) (x : RegularSubalgebra Q₁) :
    (f.restrictRegular x : Q₂) = f x := rfl
end Basic
end QBEmbedding

/-- A `QB`-isomorphism is a bijective `QB`-homomorphism bundled as an equivalence. -/
structure QBIso (Q₁ Q₂ : Type*) [QuasiBooleanAlgebra Q₁] [QuasiBooleanAlgebra Q₂] extends
    Q₁ ≃ Q₂, QBHom Q₁ Q₂

/-- Underlying `QB`-homomorphism of a `QB`-isomorphism. -/
add_decl_doc QBIso.toQBHom

namespace QBIso
/-- The identity `QB`-isomorphism on `Q`. -/
@[expose] def refl (Q : Type*) [QuasiBooleanAlgebra Q] : QBIso Q Q :=
  ⟨Equiv.refl Q, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, rfl⟩

section Basic
variable {Q₁ Q₂ Q₃ : Type*} [QuasiBooleanAlgebra Q₁] [QuasiBooleanAlgebra Q₂]
  [QuasiBooleanAlgebra Q₃]

/-- `FunLike` instance coercing a `QBIso` to a function. -/
instance instFunLike : FunLike (QBIso Q₁ Q₂) Q₁ Q₂ where
  coe f := f.toFun
  coe_injective f g h := by
    cases f with | mk e₁ _ _ _ _ => cases g with | mk e₂ _ _ _ _ =>
      congr; exact Equiv.ext (congrFun h)
/-- `EquivLike` instance on `QBIso`. -/
instance instEquivLike : EquivLike (QBIso Q₁ Q₂) Q₁ Q₂ where
  coe f := f.toFun; inv f := f.invFun
  left_inv f := f.left_inv; right_inv f := f.right_inv
  coe_injective' _ _ h _ := DFunLike.coe_injective h
/-- `QBIso` satisfies `QBHomClass`. -/
instance instQBHomClass : QBHomClass (QBIso Q₁ Q₂) Q₁ Q₂ where
  map_sup f := f.map_sup'; map_inf f := f.map_inf'
  map_compl f := f.map_compl'; map_bot f := f.map_bot'; map_top f := f.toQBHom.map_top

@[ext] theorem ext {f g : QBIso Q₁ Q₂} (h : ∀ x : Q₁, f x = g x) : f = g := DFunLike.ext f g h
@[grind =] protected theorem map_top (f : QBIso Q₁ Q₂) : f ⊤ = ⊤ := TopHomClass.map_top f
@[grind =] protected theorem map_bot (f : QBIso Q₁ Q₂) : f ⊥ = ⊥ := BotHomClass.map_bot f
/-- View a `QBIso` as a `QBEmbedding`. -/
@[expose] def toQBEmbedding (f : QBIso Q₁ Q₂) : QBEmbedding Q₁ Q₂ :=
  ⟨f.toQBHom, f.toEquiv.injective⟩
@[simp] theorem coe_toQBEmbedding (f : QBIso Q₁ Q₂) : (f.toQBEmbedding : Q₁ → Q₂) = f := rfl
@[simp] theorem coe_toQBHom (f : QBIso Q₁ Q₂) : (f.toQBHom : Q₁ → Q₂) = f := rfl
@[simp] theorem coe_toEquiv (f : QBIso Q₁ Q₂) : (f.toEquiv : Q₁ → Q₂) = f := rfl

/-- Inverse of a `QB`-isomorphism. -/
@[expose] def symm (f : QBIso Q₁ Q₂) : QBIso Q₂ Q₁ where
  toEquiv := f.toEquiv.symm
  map_sup' x y := f.toEquiv.injective <| by
    have hf (z : Q₂) : f (f.toEquiv.symm z) = z := f.toEquiv.apply_symm_apply z
    change f (f.toEquiv.symm (x ⊔ y)) = f (f.toEquiv.symm x ⊔ f.toEquiv.symm y)
    rw [hf, SupHomClass.map_sup, hf, hf]
  map_inf' x y := f.toEquiv.injective <| by
    have hf (z : Q₂) : f (f.toEquiv.symm z) = z := f.toEquiv.apply_symm_apply z
    change f (f.toEquiv.symm (x ⊓ y)) = f (f.toEquiv.symm x ⊓ f.toEquiv.symm y)
    rw [hf, InfHomClass.map_inf, hf, hf]
  map_compl' x := f.toEquiv.injective <| by
    have hf (z : Q₂) : f (f.toEquiv.symm z) = z := f.toEquiv.apply_symm_apply z
    change f (f.toEquiv.symm xᶜ) = f (f.toEquiv.symm x)ᶜ; rw [hf, QBHomClass.map_compl, hf]
  map_bot' := f.toEquiv.injective <| by
    change f (f.toEquiv.symm ⊥) = f ⊥; rw [f.map_bot]; exact f.toEquiv.apply_symm_apply ⊥

@[simp, grind =] theorem symm_apply_apply (f : QBIso Q₁ Q₂) (x : Q₁) : f.symm (f x) = x :=
  f.toEquiv.symm_apply_apply x
@[simp, grind =] theorem apply_symm_apply (f : QBIso Q₁ Q₂) (y : Q₂) : f (f.symm y) = y :=
  f.toEquiv.apply_symm_apply y
@[simp] theorem symm_symm (f : QBIso Q₁ Q₂) : f.symm.symm = f := by ext; rfl
@[simp, grind =] theorem refl_apply (x : Q₁) : QBIso.refl Q₁ x = x := rfl

/-- Composition of `QB`-isomorphisms. -/
@[expose] def trans (f : QBIso Q₁ Q₂) (g : QBIso Q₂ Q₃) : QBIso Q₁ Q₃ :=
  ⟨f.toEquiv.trans g.toEquiv, fun _ _ ↦ by simp [Equiv.trans_apply],
   fun _ _ ↦ by simp [Equiv.trans_apply], fun _ ↦ by simp [Equiv.trans_apply],
   by simp [Equiv.trans_apply]⟩
@[simp, grind =] theorem trans_apply (f : QBIso Q₁ Q₂) (g : QBIso Q₂ Q₃) (x : Q₁) :
    f.trans g x = g (f x) := rfl

/-- Construct a `QB`-isomorphism from a bijective `QB`-homomorphism. -/
@[expose] noncomputable def ofBijective {f : QBHom Q₁ Q₂} (hf : Function.Bijective f) :
    QBIso Q₁ Q₂ :=
  ⟨Equiv.ofBijective f hf, f.map_sup', f.map_inf', f.map_compl', f.map_bot'⟩
@[simp] theorem ofBijective_apply {f : QBHom Q₁ Q₂} (hf : Function.Bijective f) (x : Q₁) :
    ofBijective hf x = f x := rfl
/-- `QB`-isomorphism preserves and reflects flatness. -/
theorem isFlat_iff_of_iso (f : QBIso Q₁ Q₂) : IsFlat Q₁ ↔ IsFlat Q₂ := by
  rw [isFlat_iff, isFlat_iff, ← f.map_top, ← f.map_bot, (EquivLike.injective f).eq_iff]
end Basic
end QBIso

section Products
/-- Indexed direct product of a family of quasi-Boolean algebras. -/
instance instQuasiBooleanAlgebraPi {ι : Type*} {Q : ι → Type*}
    [∀ i, QuasiBooleanAlgebra (Q i)] : QuasiBooleanAlgebra (∀ i, Q i) where
  __ := (inferInstance : Max (∀ i, Q i)); __ := (inferInstance : Min (∀ i, Q i))
  __ := (inferInstance : Compl (∀ i, Q i)); __ := (inferInstance : Bot (∀ i, Q i))
  __ := (inferInstance : Top (∀ i, Q i))
  sup_comm x y := funext fun i ↦ QuasiLattice.sup_comm (x i) (y i)
  inf_comm x y := funext fun i ↦ QuasiLattice.inf_comm (x i) (y i)
  sup_assoc x y z := funext fun i ↦ QuasiLattice.sup_assoc (x i) (y i) (z i)
  inf_assoc x y z := funext fun i ↦ QuasiLattice.inf_assoc (x i) (y i) (z i)
  sup_inf_self x y := funext fun i ↦ QuasiLattice.sup_inf_self (x i) (y i)
  inf_sup_self x y := funext fun i ↦ QuasiLattice.inf_sup_self (x i) (y i)
  sup_sup_idem_right x y := funext fun i ↦ QuasiLattice.sup_sup_idem_right (x i) (y i)
  inf_inf_idem_right x y := funext fun i ↦ QuasiLattice.inf_inf_idem_right (x i) (y i)
  sup_self_eq_inf_self x := funext fun i ↦ QuasiLattice.sup_self_eq_inf_self (x i)
  sup_inf_left x y z := funext fun i ↦ DistribQuasiLattice.sup_inf_left (x i) (y i) (z i)
  inf_sup_left x y z := funext fun i ↦ DistribQuasiLattice.inf_sup_left (x i) (y i) (z i)
  sup_top x := funext fun i ↦ sup_top (x i); inf_bot x := funext fun i ↦ inf_bot (x i)
  sup_compl x := funext fun i ↦ sup_compl (x i); inf_compl x := funext fun i ↦ inf_compl (x i)
  compl_inf_self x := funext fun i ↦ QuasiBooleanAlgebra.compl_inf_self (x i)
  compl_compl x := funext fun i ↦ QuasiBooleanAlgebra.compl_compl (x i)

/-- Direct product of two quasi-Boolean algebras with coordinatewise operations. -/
instance instQuasiBooleanAlgebraProd {Q₁ Q₂ : Type*}
    [QuasiBooleanAlgebra Q₁] [QuasiBooleanAlgebra Q₂] : QuasiBooleanAlgebra (Q₁ × Q₂) where
  __ := (inferInstance : Max (Q₁ × Q₂)); __ := (inferInstance : Min (Q₁ × Q₂))
  __ := (inferInstance : Compl (Q₁ × Q₂)); __ := (inferInstance : Bot (Q₁ × Q₂))
  __ := (inferInstance : Top (Q₁ × Q₂))
  sup_comm _ _ := Prod.ext (QuasiLattice.sup_comm _ _) (QuasiLattice.sup_comm _ _)
  inf_comm _ _ := Prod.ext (QuasiLattice.inf_comm _ _) (QuasiLattice.inf_comm _ _)
  sup_assoc _ _ _ := Prod.ext (QuasiLattice.sup_assoc _ _ _) (QuasiLattice.sup_assoc _ _ _)
  inf_assoc _ _ _ := Prod.ext (QuasiLattice.inf_assoc _ _ _) (QuasiLattice.inf_assoc _ _ _)
  sup_inf_self _ _ := Prod.ext (QuasiLattice.sup_inf_self _ _) (QuasiLattice.sup_inf_self _ _)
  inf_sup_self _ _ := Prod.ext (QuasiLattice.inf_sup_self _ _) (QuasiLattice.inf_sup_self _ _)
  sup_sup_idem_right _ _ :=
    Prod.ext (QuasiLattice.sup_sup_idem_right _ _) (QuasiLattice.sup_sup_idem_right _ _)
  inf_inf_idem_right _ _ :=
    Prod.ext (QuasiLattice.inf_inf_idem_right _ _) (QuasiLattice.inf_inf_idem_right _ _)
  sup_self_eq_inf_self _ :=
    Prod.ext (QuasiLattice.sup_self_eq_inf_self _) (QuasiLattice.sup_self_eq_inf_self _)
  sup_inf_left _ _ _ :=
    Prod.ext (DistribQuasiLattice.sup_inf_left _ _ _) (DistribQuasiLattice.sup_inf_left _ _ _)
  inf_sup_left _ _ _ :=
    Prod.ext (DistribQuasiLattice.inf_sup_left _ _ _) (DistribQuasiLattice.inf_sup_left _ _ _)
  sup_top _ := Prod.ext (sup_top _) (sup_top _); inf_bot _ := Prod.ext (inf_bot _) (inf_bot _)
  sup_compl _ := Prod.ext (sup_compl _) (sup_compl _)
  inf_compl _ := Prod.ext (inf_compl _) (inf_compl _)
  compl_inf_self _ :=
    Prod.ext (QuasiBooleanAlgebra.compl_inf_self _) (QuasiBooleanAlgebra.compl_inf_self _)
  compl_compl _ := Prod.ext (QuasiBooleanAlgebra.compl_compl _) (QuasiBooleanAlgebra.compl_compl _)

@[simp, grind =] theorem Prod.mk_compl {α β : Type*} [Compl α] [Compl β] (a : α) (b : β) :
    (a, b)ᶜ = (aᶜ, bᶜ) := rfl
@[grind =] theorem isRegular_prod_iff {Q₁ Q₂ : Type*} [QuasiBooleanAlgebra Q₁]
    [QuasiBooleanAlgebra Q₂] {p : Q₁ × Q₂} : IsRegular p ↔ IsRegular p.1 ∧ IsRegular p.2 := by
  rw [isRegular_iff, Prod.ext_iff, isRegular_iff, isRegular_iff]; rfl

/-- First projection from a product of quasi-Boolean algebras as a `QBHom`. -/
@[expose] def QBHom.fst (Q₁ Q₂ : Type*) [QuasiBooleanAlgebra Q₁] [QuasiBooleanAlgebra Q₂] :
    QBHom (Q₁ × Q₂) Q₁ := ⟨Prod.fst, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, rfl⟩
/-- Second projection from a product of quasi-Boolean algebras as a `QBHom`. -/
@[expose] def QBHom.snd (Q₁ Q₂ : Type*) [QuasiBooleanAlgebra Q₁] [QuasiBooleanAlgebra Q₂] :
    QBHom (Q₁ × Q₂) Q₂ := ⟨Prod.snd, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, rfl⟩
/-- Pairing of two `QB`-homomorphisms into a direct product. -/
@[expose] def QBHom.prodMk {Q Q₁ Q₂ : Type*} [QuasiBooleanAlgebra Q] [QuasiBooleanAlgebra Q₁]
    [QuasiBooleanAlgebra Q₂] (f : QBHom Q Q₁) (g : QBHom Q Q₂) : QBHom Q (Q₁ × Q₂) :=
  ⟨fun x ↦ (f x, g x), fun x y ↦ Prod.ext (f.map_sup x y) (g.map_sup x y),
   fun x y ↦ Prod.ext (f.map_inf x y) (g.map_inf x y),
   fun x ↦ Prod.ext (f.map_compl x) (g.map_compl x), Prod.ext f.map_bot g.map_bot⟩
@[simp, grind =] theorem QBHom.prodMk_apply {Q Q₁ Q₂ : Type*} [QuasiBooleanAlgebra Q]
    [QuasiBooleanAlgebra Q₁] [QuasiBooleanAlgebra Q₂] (f : QBHom Q Q₁) (g : QBHom Q Q₂) (x : Q) :
    QBHom.prodMk f g x = (f x, g x) := rfl

/-- Direct product of two `QB`-isomorphisms. -/
@[expose] def QBIso.prodCongr {Q₁ Q₂ R₁ R₂ : Type*} [QuasiBooleanAlgebra Q₁]
    [QuasiBooleanAlgebra Q₂] [QuasiBooleanAlgebra R₁] [QuasiBooleanAlgebra R₂]
    (e₁ : QBIso Q₁ R₁) (e₂ : QBIso Q₂ R₂) : QBIso (Q₁ × Q₂) (R₁ × R₂) :=
  ⟨Equiv.prodCongr e₁.toEquiv e₂.toEquiv,
   fun x y ↦ Prod.ext (SupHomClass.map_sup e₁ x.1 y.1) (SupHomClass.map_sup e₂ x.2 y.2),
   fun x y ↦ Prod.ext (InfHomClass.map_inf e₁ x.1 y.1) (InfHomClass.map_inf e₂ x.2 y.2),
   fun x ↦ Prod.ext (QBHomClass.map_compl e₁ x.1) (QBHomClass.map_compl e₂ x.2),
   Prod.ext e₁.map_bot e₂.map_bot⟩
@[simp, grind =] theorem QBIso.prodCongr_apply {Q₁ Q₂ R₁ R₂ : Type*} [QuasiBooleanAlgebra Q₁]
    [QuasiBooleanAlgebra Q₂] [QuasiBooleanAlgebra R₁] [QuasiBooleanAlgebra R₂]
    (e₁ : QBIso Q₁ R₁) (e₂ : QBIso Q₂ R₂) (p : Q₁ × Q₂) :
    QBIso.prodCongr e₁ e₂ p = (e₁ p.1, e₂ p.2) := rfl
end Products

/-! ### 6. Congruences, quotients, clouds, `χ` and `τ`, and subdirect representation -/

/-- A congruence relation on a quasi-Boolean algebra `Q` is an equivalence relation compatible with
join `⊔`, meet `⊓`, and complement `ᶜ`. -/
structure QBCon (Q : Type*) [QuasiBooleanAlgebra Q] extends Setoid Q where
  /-- Compatibility with join `⊔`. -/
  sup' : ∀ {x y u v : Q}, r x y → r u v → r (x ⊔ u) (y ⊔ v)
  /-- Compatibility with meet `⊓`. -/
  inf' : ∀ {x y u v : Q}, r x y → r u v → r (x ⊓ u) (y ⊓ v)
  /-- Compatibility with complement `ᶜ`. -/
  compl' : ∀ {x y : Q}, r x y → r xᶜ yᶜ

namespace QBCon
section Basic
variable {Q Q₁ Q₂ : Type*} [QuasiBooleanAlgebra Q] [QuasiBooleanAlgebra Q₁]
  [QuasiBooleanAlgebra Q₂]

instance instFunLike : FunLike (QBCon Q) Q (Q → Prop) where
  coe θ := θ.r
  coe_injective θ₁ θ₂ h := by
    rcases θ₁ with ⟨⟨r₁, _⟩, _, _, _⟩; rcases θ₂ with ⟨⟨r₂, _⟩, _, _, _⟩; subst h; rfl
@[simp] theorem rel_eq_coe (θ : QBCon Q) : θ.r = θ := rfl
@[simp] theorem mk_apply (s : Setoid Q) (hsup hinf hcompl) (x y : Q) :
    (⟨s, hsup, hinf, hcompl⟩ : QBCon Q) x y ↔ s.r x y := Iff.rfl
@[ext] theorem ext {θ₁ θ₂ : QBCon Q} (h : ∀ x y : Q, θ₁ x y ↔ θ₂ x y) : θ₁ = θ₂ :=
  DFunLike.coe_injective <| funext fun x ↦ funext fun y ↦ propext (h x y)
@[refl, simp] protected theorem refl (θ : QBCon Q) (x : Q) : θ x x := θ.iseqv.refl x
protected theorem symm {θ : QBCon Q} {x y : Q} (h : θ x y) : θ y x := θ.iseqv.symm h
theorem comm (θ : QBCon Q) (x y : Q) : θ x y ↔ θ y x := ⟨θ.symm, θ.symm⟩
protected theorem trans {θ : QBCon Q} {x y z : Q} (h₁ : θ x y) (h₂ : θ y z) : θ x z :=
  θ.iseqv.trans h₁ h₂
protected theorem sup {θ : QBCon Q} {x y u v : Q} (h₁ : θ x y) (h₂ : θ u v) :
    θ (x ⊔ u) (y ⊔ v) := θ.sup' h₁ h₂
protected theorem inf {θ : QBCon Q} {x y u v : Q} (h₁ : θ x y) (h₂ : θ u v) :
    θ (x ⊓ u) (y ⊓ v) := θ.inf' h₁ h₂
protected theorem compl {θ : QBCon Q} {x y : Q} (h : θ x y) : θ xᶜ yᶜ := θ.compl' h
@[simp, grind =] theorem compl_iff (θ : QBCon Q) {x y : Q} : θ xᶜ yᶜ ↔ θ x y :=
  ⟨fun h ↦ by simpa using θ.compl h, θ.compl⟩

instance instLE : LE (QBCon Q) where le θ₁ θ₂ := ∀ ⦃x y : Q⦄, θ₁ x y → θ₂ x y
theorem le_def {θ₁ θ₂ : QBCon Q} : θ₁ ≤ θ₂ ↔ ∀ ⦃x y : Q⦄, θ₁ x y → θ₂ x y := Iff.rfl
instance instPartialOrder : PartialOrder (QBCon Q) where
  le_refl _ _ _ := id
  le_trans _ _ _ h₁ h₂ _ _ h := h₂ (h₁ h)
  le_antisymm _ _ h₁ h₂ := ext fun _ _ ↦ ⟨fun h ↦ h₁ h, fun h ↦ h₂ h⟩
instance instInfSet : InfSet (QBCon Q) where
  sInf S :=
    ⟨⟨fun x y ↦ ∀ θ ∈ S, θ x y,
      ⟨fun x θ _ ↦ θ.refl x, fun h θ hθ ↦ θ.symm (h θ hθ),
       fun h₁ h₂ θ hθ ↦ θ.trans (h₁ θ hθ) (h₂ θ hθ)⟩⟩,
     fun h₁ h₂ θ hθ ↦ θ.sup (h₁ θ hθ) (h₂ θ hθ),
     fun h₁ h₂ θ hθ ↦ θ.inf (h₁ θ hθ) (h₂ θ hθ),
     fun h θ hθ ↦ θ.compl (h θ hθ)⟩

/-- Complete lattice structure on `QBCon Q` with `⊥` ($\Delta$) and `⊤` ($\nabla$). -/
instance instCompleteLattice : CompleteLattice (QBCon Q) where
  __ := completeLatticeOfInf (QBCon Q) fun _ ↦
    ⟨fun θ hθ _ _ h ↦ h θ hθ, fun _ hθ _ _ h _ hθ' ↦ hθ hθ' h⟩
  bot := ⟨⟨Eq, eq_equivalence⟩, fun h₁ h₂ ↦ h₁ ▸ h₂ ▸ rfl,
    fun h₁ h₂ ↦ h₁ ▸ h₂ ▸ rfl, fun h ↦ h ▸ rfl⟩
  bot_le θ x _ h := h ▸ θ.refl x
  top := ⟨⟨fun _ _ ↦ True, ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩⟩,
    fun _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ ↦ trivial⟩
  le_top _ _ _ _ := trivial
  inf θ₁ θ₂ :=
    ⟨⟨fun x y ↦ θ₁ x y ∧ θ₂ x y,
      ⟨fun x ↦ ⟨θ₁.refl x, θ₂.refl x⟩, fun h ↦ ⟨θ₁.symm h.1, θ₂.symm h.2⟩,
       fun h₁ h₂ ↦ ⟨θ₁.trans h₁.1 h₂.1, θ₂.trans h₁.2 h₂.2⟩⟩⟩,
     fun h₁ h₂ ↦ ⟨θ₁.sup h₁.1 h₂.1, θ₂.sup h₁.2 h₂.2⟩,
     fun h₁ h₂ ↦ ⟨θ₁.inf h₁.1 h₂.1, θ₂.inf h₁.2 h₂.2⟩,
     fun h ↦ ⟨θ₁.compl h.1, θ₂.compl h.2⟩⟩
  inf_le_left _ _ _ _ h := h.1; inf_le_right _ _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ _ h := ⟨h₁ h, h₂ h⟩

instance instInhabited : Inhabited (QBCon Q) := ⟨⊥⟩
@[simp, grind =] theorem bot_apply (x y : Q) : (⊥ : QBCon Q) x y ↔ x = y := Iff.rfl
@[simp, grind =] theorem top_apply (x y : Q) : (⊤ : QBCon Q) x y ↔ True := Iff.rfl
@[simp, grind =] theorem inf_apply (θ₁ θ₂ : QBCon Q) (x y : Q) :
    (θ₁ ⊓ θ₂) x y ↔ θ₁ x y ∧ θ₂ x y := Iff.rfl
@[simp, grind =] theorem sInf_apply (S : Set (QBCon Q)) (x y : Q) :
    sInf S x y ↔ ∀ θ ∈ S, θ x y := Iff.rfl

/-- Pullback of a congruence along a `QB`-homomorphism. -/
@[expose] def comap (f : QBHom Q₁ Q₂) (θ : QBCon Q₂) : QBCon Q₁ :=
  ⟨⟨fun x y ↦ θ (f x) (f y),
    ⟨fun x ↦ θ.refl (f x), fun h ↦ θ.symm h, fun h₁ h₂ ↦ θ.trans h₁ h₂⟩⟩,
   fun h₁ h₂ ↦ by simpa only [SupHomClass.map_sup] using θ.sup h₁ h₂,
   fun h₁ h₂ ↦ by simpa only [InfHomClass.map_inf] using θ.inf h₁ h₂,
   fun h ↦ by simpa only [QBHomClass.map_compl] using θ.compl h⟩
@[simp, grind =] theorem comap_apply (f : QBHom Q₁ Q₂) (θ : QBCon Q₂) (x y : Q₁) :
    θ.comap f x y ↔ θ (f x) (f y) := Iff.rfl
/-- Kernel congruence of a `QB`-homomorphism. -/
@[expose] def ker (f : QBHom Q₁ Q₂) : QBCon Q₁ := (⊥ : QBCon Q₂).comap f
@[simp, grind =] theorem ker_apply (f : QBHom Q₁ Q₂) (x y : Q₁) : ker f x y ↔ f x = f y := Iff.rfl
/-- Product congruence $\theta_1 \times \theta_2$ on $Q_1 \times Q_2$. -/
@[expose] def prod (θ₁ : QBCon Q₁) (θ₂ : QBCon Q₂) : QBCon (Q₁ × Q₂) :=
  ⟨⟨fun p q ↦ θ₁ p.1 q.1 ∧ θ₂ p.2 q.2,
    ⟨fun p ↦ ⟨θ₁.refl p.1, θ₂.refl p.2⟩, fun h ↦ ⟨θ₁.symm h.1, θ₂.symm h.2⟩,
     fun h₁ h₂ ↦ ⟨θ₁.trans h₁.1 h₂.1, θ₂.trans h₁.2 h₂.2⟩⟩⟩,
   fun h₁ h₂ ↦ ⟨θ₁.sup h₁.1 h₂.1, θ₂.sup h₁.2 h₂.2⟩,
   fun h₁ h₂ ↦ ⟨θ₁.inf h₁.1 h₂.1, θ₂.inf h₁.2 h₂.2⟩,
   fun h ↦ ⟨θ₁.compl h.1, θ₂.compl h.2⟩⟩
@[simp, grind =] theorem prod_apply (θ₁ : QBCon Q₁) (θ₂ : QBCon Q₂) (p q : Q₁ × Q₂) :
    θ₁.prod θ₂ p q ↔ θ₁ p.1 q.1 ∧ θ₂ p.2 q.2 := Iff.rfl

/-- The quotient carrier `Q / θ` of a quasi-Boolean algebra `Q` by a congruence `θ`. -/
@[expose] def Quotient (θ : QBCon Q) : Type _ := _root_.Quotient θ.toSetoid
instance Quotient.instMax (θ : QBCon Q) : Max θ.Quotient :=
  ⟨_root_.Quotient.map₂ (· ⊔ ·) fun _ _ h₁ _ _ h₂ ↦ θ.sup h₁ h₂⟩
instance Quotient.instMin (θ : QBCon Q) : Min θ.Quotient :=
  ⟨_root_.Quotient.map₂ (· ⊓ ·) fun _ _ h₁ _ _ h₂ ↦ θ.inf h₁ h₂⟩
instance Quotient.instCompl (θ : QBCon Q) : Compl θ.Quotient :=
  ⟨_root_.Quotient.map Compl.compl fun _ _ h ↦ θ.compl h⟩
instance Quotient.instBot (θ : QBCon Q) : Bot θ.Quotient := ⟨_root_.Quotient.mk θ.toSetoid ⊥⟩
instance Quotient.instTop (θ : QBCon Q) : Top θ.Quotient := ⟨_root_.Quotient.mk θ.toSetoid ⊤⟩
/-- Quotient quasi-Boolean algebra structure on `θ.Quotient` ($\mathbf{Q}/\theta$). -/
instance Quotient.instQuasiBooleanAlgebra (θ : QBCon Q) : QuasiBooleanAlgebra θ.Quotient :=
  QuasiBooleanAlgebra.ofSurjective (_root_.Quotient.mk θ.toSetoid) _root_.Quotient.mk_surjective
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) rfl rfl

/-- Canonical quotient `QB`-homomorphism `Q → θ.Quotient` sending `x ↦ x / θ`. -/
@[expose] def mkQuot (θ : QBCon Q) : QBHom Q θ.Quotient :=
  ⟨_root_.Quotient.mk θ.toSetoid, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, rfl⟩
theorem mkQuot_surjective (θ : QBCon Q) : Function.Surjective θ.mkQuot :=
  _root_.Quotient.mk_surjective
theorem isQBEpimorphism_mkQuot (θ : QBCon Q) : IsQBEpimorphism θ.mkQuot := θ.mkQuot_surjective
@[simp, grind =] theorem mkQuot_eq_iff {θ : QBCon Q} {x y : Q} : θ.mkQuot x = θ.mkQuot y ↔ θ x y :=
  _root_.Quotient.eq
@[elab_as_elim] theorem Quotient.ind {θ : QBCon Q} {motive : θ.Quotient → Prop}
    (h : ∀ x : Q, motive (θ.mkQuot x)) (q : θ.Quotient) : motive q :=
  _root_.Quotient.inductionOn q h
@[elab_as_elim] theorem Quotient.ind₂ {θ : QBCon Q} {motive : θ.Quotient → θ.Quotient → Prop}
    (h : ∀ x y : Q, motive (θ.mkQuot x) (θ.mkQuot y)) (q₁ q₂ : θ.Quotient) : motive q₁ q₂ :=
  _root_.Quotient.inductionOn₂ q₁ q₂ h

/-- Universal property of `θ.Quotient`: lift a `QB`-homomorphism constant on `θ`-classes. -/
@[expose] def lift (θ : QBCon Q) (f : QBHom Q Q₂) (hf : ∀ x y : Q, θ x y → f x = f y) :
    QBHom θ.Quotient Q₂ :=
  ⟨_root_.Quotient.lift f hf, fun q₁ q₂ ↦ Quotient.ind₂ (fun x y ↦ f.map_sup x y) q₁ q₂,
   fun q₁ q₂ ↦ Quotient.ind₂ (fun x y ↦ f.map_inf x y) q₁ q₂,
   fun q ↦ Quotient.ind (fun x ↦ f.map_compl x) q, f.map_bot⟩
@[simp, grind =] theorem lift_mkQuot (θ : QBCon Q) (f : QBHom Q Q₂)
    (hf : ∀ x y : Q, θ x y → f x = f y) (x : Q) : θ.lift f hf (θ.mkQuot x) = f x := rfl
end Basic
end QBCon

/-- The least congruence on `Q` containing a binary relation `r`. -/
@[expose] def qbConGen {Q : Type*} [QuasiBooleanAlgebra Q] (r : Q → Q → Prop) : QBCon Q :=
  sInf {θ : QBCon Q | ∀ x y, r x y → θ x y}
theorem le_qbConGen {Q : Type*} [QuasiBooleanAlgebra Q] {r : Q → Q → Prop} {x y : Q} (h : r x y) :
    qbConGen r x y := fun _ hθ ↦ hθ x y h
theorem qbConGen_le {Q : Type*} [QuasiBooleanAlgebra Q] {r : Q → Q → Prop} {θ : QBCon Q}
    (h : ∀ x y, r x y → θ x y) : qbConGen r ≤ θ := sInf_le h

/-- The relation $\chi = \{\langle x, y \rangle \in Q^2 \mid x \le y \text{ and } y \le x\}$. -/
@[expose] def chiRel (Q : Type*) [QuasiBooleanAlgebra Q] (x y : Q) : Prop := qle x y ∧ qle y x
theorem chiRel_def (Q : Type*) [QuasiBooleanAlgebra Q] (x y : Q) :
    chiRel Q x y = (qle x y ∧ qle y x) := rfl
theorem chiRel_iff_sup_self {Q : Type*} [QuasiBooleanAlgebra Q] {x y : Q} :
    chiRel Q x y ↔ x ⊔ x = y ⊔ y := by
  refine ⟨fun ⟨hxy, hyx⟩ ↦ sup_self_eq_of_qle_antisymm hxy hyx, fun h ↦ ⟨?_, ?_⟩⟩
  · rw [qle_iff_sup, ← sup_sup_idem_left, h, sup_sup_idem_left]
  · rw [qle_iff_sup, ← sup_sup_idem_left, ← h, sup_sup_idem_left]

/-- The relation $\tau = \{\langle x, y \rangle \in Q^2 \mid x = y \text{ or } x, y \in
\mathscr{R}(Q)\}$. -/
@[expose] def tauRel (Q : Type*) [QuasiBooleanAlgebra Q] (x y : Q) : Prop :=
  x = y ∨ (IsRegular x ∧ IsRegular y)
theorem tauRel_def (Q : Type*) [QuasiBooleanAlgebra Q] (x y : Q) :
    tauRel Q x y = (x = y ∨ (IsRegular x ∧ IsRegular y)) := rfl

/-- The canonical congruence $\chi$ on `Q` whose quotient is Boolean. -/
@[expose] def chiCon (Q : Type*) [QuasiBooleanAlgebra Q] : QBCon Q :=
  ⟨⟨chiRel Q, ⟨fun x ↦ ⟨qle_refl x, qle_refl x⟩, fun h ↦ ⟨h.2, h.1⟩,
    fun h₁ h₂ ↦ ⟨qle_trans h₁.1 h₂.1, qle_trans h₂.2 h₁.2⟩⟩⟩,
   fun h₁ h₂ ↦ ⟨qle_sup_of_qle h₁.1 h₂.1, qle_sup_of_qle h₁.2 h₂.2⟩,
   fun h₁ h₂ ↦ ⟨qle_inf_of_qle h₁.1 h₂.1, qle_inf_of_qle h₁.2 h₂.2⟩,
   fun h ↦ ⟨qle_compl_of_qle h.2, qle_compl_of_qle h.1⟩⟩

/-- The canonical congruence $\tau$ on `Q` collapsing all regular elements into a single class. -/
@[expose] def tauCon (Q : Type*) [QuasiBooleanAlgebra Q] : QBCon Q :=
  ⟨⟨tauRel Q, ⟨fun _ ↦ Or.inl rfl,
    fun h ↦ h.elim (fun hxy ↦ Or.inl hxy.symm) (fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩),
    fun h₁ h₂ ↦ by
      rcases h₁ with rfl | ⟨hx, hy⟩; · exact h₂
      rcases h₂ with rfl | ⟨_, hz⟩; · exact Or.inr ⟨hx, hy⟩
      exact Or.inr ⟨hx, hz⟩⟩⟩,
   fun _ _ ↦ Or.inr ⟨isRegular_sup _ _, isRegular_sup _ _⟩,
   fun _ _ ↦ Or.inr ⟨isRegular_inf _ _, isRegular_inf _ _⟩,
   fun h ↦ h.elim (fun hxy ↦ Or.inl (congrArg Compl.compl hxy))
     (fun ⟨hx, hy⟩ ↦ Or.inr ⟨hx.compl, hy.compl⟩)⟩

theorem chiCon_def {Q : Type*} [QuasiBooleanAlgebra Q] (x y : Q) :
    chiCon Q x y = (qle x y ∧ qle y x) := rfl
@[simp, grind =] theorem chiCon_iff_sup_self {Q : Type*} [QuasiBooleanAlgebra Q] {x y : Q} :
    chiCon Q x y ↔ x ⊔ x = y ⊔ y := chiRel_iff_sup_self
theorem chiCon_iff_inf_self {Q : Type*} [QuasiBooleanAlgebra Q] {x y : Q} :
    chiCon Q x y ↔ x ⊓ x = y ⊓ y := by
  rw [chiCon_iff_sup_self, QuasiLattice.sup_self_eq_inf_self x,
    QuasiLattice.sup_self_eq_inf_self y]
@[simp, grind =] theorem tauCon_iff {Q : Type*} [QuasiBooleanAlgebra Q] {x y : Q} :
    tauCon Q x y ↔ x = y ∨ (IsRegular x ∧ IsRegular y) := Iff.rfl

/-- The quotient algebra $\mathbf{Q}/\chi$ of a quasi-Boolean algebra `Q` by $\chi$. -/
abbrev QuotChi (Q : Type*) [QuasiBooleanAlgebra Q] : Type _ := (chiCon Q).Quotient
theorem isRegular_quotChi {Q : Type*} [QuasiBooleanAlgebra Q] (q : QuotChi Q) : IsRegular q := by
  refine QBCon.Quotient.ind (fun x ↦ ?_) q
  rw [isRegular_iff, ← SupHomClass.map_sup, QBCon.mkQuot_eq_iff, chiCon_iff_sup_self,
    sup_idem_of_sup]
/-- The quotient algebra $\mathbf{Q}/\chi$ is a Boolean algebra. -/
instance instBooleanAlgebraQuotChi (Q : Type*) [QuasiBooleanAlgebra Q] :
    BooleanAlgebra (QuotChi Q) := booleanAlgebraOfForallIsRegular isRegular_quotChi

/-- Canonical `QB`-isomorphism between $\mathbf{Q}/\chi$ and $\mathscr{R}(\mathbf{Q})$. -/
@[expose] def quotChiIsoRegular (Q : Type*) [QuasiBooleanAlgebra Q] :
    QBIso (QuotChi Q) (RegularSubalgebra Q) :=
  let toReg : QBHom Q (RegularSubalgebra Q) :=
    ⟨fun x ↦ ⟨x ⊔ x, isRegular_sup_self x⟩,
     fun x y ↦ RegularSubalgebra.ext <| by
       change (x ⊔ y) ⊔ (x ⊔ y) = (x ⊔ x) ⊔ (y ⊔ y); ac_rfl,
     fun x y ↦ RegularSubalgebra.ext <| by
       change (x ⊓ y) ⊔ (x ⊓ y) = (x ⊔ x) ⊓ (y ⊔ y)
       rw [QuasiLattice.sup_self_eq_inf_self, QuasiLattice.sup_self_eq_inf_self x,
         QuasiLattice.sup_self_eq_inf_self y]; ac_rfl,
     fun x ↦ RegularSubalgebra.ext (compl_sup_self_eq x).symm,
     RegularSubalgebra.ext bot_sup_self⟩
  let fwd := (chiCon Q).lift toReg fun _ _ hxy ↦ RegularSubalgebra.ext (chiCon_iff_sup_self.mp hxy)
  ⟨⟨fwd, fun r ↦ (chiCon Q).mkQuot r.val,
    fun q ↦ QBCon.Quotient.ind (fun x ↦ by
      change (chiCon Q).mkQuot (x ⊔ x) = (chiCon Q).mkQuot x
      rw [QBCon.mkQuot_eq_iff, chiCon_iff_sup_self, sup_idem_of_sup]) q,
    fun r ↦ RegularSubalgebra.ext r.property.sup_eq_self⟩,
   fwd.map_sup', fwd.map_inf', fwd.map_compl', fwd.map_bot'⟩
@[simp] theorem quotChiIsoRegular_mkQuot {Q : Type*} [QuasiBooleanAlgebra Q] (x : Q) :
    (quotChiIsoRegular Q ((chiCon Q).mkQuot x) : Q) = x ⊔ x := rfl
@[simp] theorem quotChiIsoRegular_symm_apply {Q : Type*} [QuasiBooleanAlgebra Q]
    (r : RegularSubalgebra Q) : (quotChiIsoRegular Q).symm r = (chiCon Q).mkQuot r.val := rfl

/-- The quotient algebra $\mathbf{Q}/\tau$ of a quasi-Boolean algebra `Q` by $\tau$. -/
abbrev QuotTau (Q : Type*) [QuasiBooleanAlgebra Q] : Type _ := (tauCon Q).Quotient
/-- The quotient algebra $\mathbf{Q}/\tau$ is a flat quasi-Boolean algebra (`1 / τ = 0 / τ`). -/
theorem isFlat_quotTau (Q : Type*) [QuasiBooleanAlgebra Q] : IsFlat (QuotTau Q) := by
  change (tauCon Q).mkQuot ⊤ = (tauCon Q).mkQuot ⊥
  rw [QBCon.mkQuot_eq_iff, tauCon_iff]; exact Or.inr ⟨isRegular_top, isRegular_bot⟩

/-- The cloud $x/\chi = \{y \in Q \mid \langle x, y \rangle \in \chi\}$ of `x` in `Q`. -/
@[expose] def cloud {Q : Type*} [QuasiBooleanAlgebra Q] (x : Q) : Set Q := {y : Q | chiCon Q x y}
theorem cloud_def {Q : Type*} [QuasiBooleanAlgebra Q] (x : Q) :
    cloud x = {y : Q | chiCon Q x y} := rfl
theorem mem_cloud_iff_chiCon {Q : Type*} [QuasiBooleanAlgebra Q] {x y : Q} :
    y ∈ cloud x ↔ chiCon Q x y := Iff.rfl
@[simp, grind =] theorem mem_cloud_iff {Q : Type*} [QuasiBooleanAlgebra Q] {x y : Q} :
    y ∈ cloud x ↔ x ⊔ x = y ⊔ y := chiCon_iff_sup_self
@[grind .] theorem self_mem_cloud {Q : Type*} [QuasiBooleanAlgebra Q] (x : Q) : x ∈ cloud x :=
  ⟨qle_refl x, qle_refl x⟩
@[grind .] theorem sup_self_mem_cloud {Q : Type*} [QuasiBooleanAlgebra Q] (x : Q) :
    x ⊔ x ∈ cloud x := by rw [mem_cloud_iff, sup_idem_of_sup]
theorem cloud_eq_cloud_iff {Q : Type*} [QuasiBooleanAlgebra Q] {x y : Q} :
    cloud x = cloud y ↔ x ⊔ x = y ⊔ y :=
  ⟨fun h ↦ mem_cloud_iff.mp (h ▸ self_mem_cloud y), fun h ↦ by ext; simp [h]⟩

/-- Canonical subdirect `QB`-embedding of `Q` into $\mathbf{Q}/\chi \times \mathbf{Q}/\tau$. -/
@[expose] def subdirectEmbedding (Q : Type*) [QuasiBooleanAlgebra Q] :
    QBEmbedding Q (QuotChi Q × QuotTau Q) where
  toQBHom := QBHom.prodMk (chiCon Q).mkQuot (tauCon Q).mkQuot
  inj' x y h := by
    change ((chiCon Q).mkQuot x, (tauCon Q).mkQuot x) =
      ((chiCon Q).mkQuot y, (tauCon Q).mkQuot y) at h
    rw [Prod.mk.injEq, QBCon.mkQuot_eq_iff, QBCon.mkQuot_eq_iff, chiCon_iff_sup_self,
      tauCon_iff] at h
    rcases h with ⟨hchi, rfl | ⟨hx, hy⟩⟩; · rfl
    rw [← hx.sup_eq_self, ← hy.sup_eq_self, hchi]
@[simp, grind =] theorem subdirectEmbedding_apply {Q : Type*} [QuasiBooleanAlgebra Q] (x : Q) :
    subdirectEmbedding Q x = ((chiCon Q).mkQuot x, (tauCon Q).mkQuot x) := rfl

/-! ### 7. Concrete finite quasi-Boolean algebras and explicit isomorphisms -/

/-- The two-element Boolean algebra $\mathbf{2} = \{0, 1\}$. -/
inductive QB2 : Type | zero | one deriving DecidableEq
namespace QB2
instance instFintype : Fintype QB2 := Fintype.ofEquiv Bool
  ⟨fun b ↦ cond b .one .zero, fun | .zero => false | .one => true,
   fun b ↦ by cases b <;> rfl, fun x ↦ by cases x <;> rfl⟩
@[simp] theorem card_eq : Fintype.card QB2 = 2 := by decide
instance instMax : Max QB2 := ⟨fun | .zero, .zero => .zero | _, _ => .one⟩
instance instMin : Min QB2 := ⟨fun | .one, .one => .one | _, _ => .zero⟩
instance instCompl : Compl QB2 := ⟨fun | .zero => .one | .one => .zero⟩
instance instBot : Bot QB2 := ⟨.zero⟩
instance instTop : Top QB2 := ⟨.one⟩
instance instBooleanAlgebra : BooleanAlgebra QB2 :=
  booleanAlgebraOfAxioms ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem not_isFlat : ¬ IsFlat QB2 := by rintro ⟨⟩
end QB2
theorem card_QB2 : Fintype.card QB2 = 2 := QB2.card_eq
/-- Canonical `QB`-isomorphism between $\mathbf{2}$ (`QB2`) and `Bool`. -/
@[expose] def qb2IsoBool : QBIso QB2 Bool :=
  ⟨⟨fun | .zero => false | .one => true, fun b ↦ cond b .one .zero,
    fun x ↦ by cases x <;> rfl, fun b ↦ by cases b <;> rfl⟩,
   by decide, by decide, by decide, rfl⟩

/-- The four-element non-flat quasi-Boolean algebra $\mathbf{4} = \{0, a, b, 1\}$. -/
inductive QB4 : Type | zero | a | b | one deriving DecidableEq
namespace QB4
instance instFintype : Fintype QB4 := Fintype.ofEquiv (Fin 4)
  ⟨fun | ⟨0, _⟩ => .zero | ⟨1, _⟩ => .a | ⟨2, _⟩ => .b | ⟨3, _⟩ => .one,
   fun | .zero => 0 | .a => 1 | .b => 2 | .one => 3,
   fun | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl, fun x ↦ by cases x <;> rfl⟩
@[simp] theorem card_eq : Fintype.card QB4 = 4 := by decide
instance instQuasiBooleanAlgebra : QuasiBooleanAlgebra QB4 where
  max | .zero, .zero | .zero, .a | .a, .zero | .a, .a => .zero | _, _ => .one
  min | .b, .b | .b, .one | .one, .b | .one, .one => .one | _, _ => .zero
  compl | .zero => .one | .a => .b | .b => .a | .one => .zero
  bot := .zero; top := .one
  sup_comm := (by decide); inf_comm := (by decide); sup_assoc := (by decide)
  inf_assoc := (by decide); sup_inf_self := (by decide); inf_sup_self := (by decide)
  sup_sup_idem_right := (by decide); inf_inf_idem_right := (by decide)
  sup_self_eq_inf_self := (by decide); sup_inf_left := (by decide); inf_sup_left := (by decide)
  sup_top := (by decide); inf_bot := (by decide); sup_compl := (by decide)
  inf_compl := (by decide); compl_inf_self := (by decide); compl_compl := (by decide)
theorem not_isFlat : ¬ IsFlat QB4 := by rintro ⟨⟩
end QB4
theorem card_QB4 : Fintype.card QB4 = 4 := QB4.card_eq

/-- The four-element non-flat quasi-Boolean algebra $\bar{\mathbf{4}} = \{0, a, b, 1\}$. -/
inductive QB4Bar : Type | zero | a | b | one deriving DecidableEq
namespace QB4Bar
instance instFintype : Fintype QB4Bar := Fintype.ofEquiv (Fin 4)
  ⟨fun | ⟨0, _⟩ => .zero | ⟨1, _⟩ => .a | ⟨2, _⟩ => .b | ⟨3, _⟩ => .one,
   fun | .zero => 0 | .a => 1 | .b => 2 | .one => 3,
   fun | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl, fun x ↦ by cases x <;> rfl⟩
@[simp] theorem card_eq : Fintype.card QB4Bar = 4 := by decide
instance instQuasiBooleanAlgebra : QuasiBooleanAlgebra QB4Bar where
  max | .zero, .zero | .zero, .b | .b, .zero | .b, .b => .zero | _, _ => .one
  min | .a, .a | .a, .one | .one, .a | .one, .one => .one | _, _ => .zero
  compl | .zero => .one | .a => .b | .b => .a | .one => .zero
  bot := .zero; top := .one
  sup_comm := (by decide); inf_comm := (by decide); sup_assoc := (by decide)
  inf_assoc := (by decide); sup_inf_self := (by decide); inf_sup_self := (by decide)
  sup_sup_idem_right := (by decide); inf_inf_idem_right := (by decide)
  sup_self_eq_inf_self := (by decide); sup_inf_left := (by decide); inf_sup_left := (by decide)
  sup_top := (by decide); inf_bot := (by decide); sup_compl := (by decide)
  inf_compl := (by decide); compl_inf_self := (by decide); compl_compl := (by decide)
theorem not_isFlat : ¬ IsFlat QB4Bar := by rintro ⟨⟩
end QB4Bar
theorem card_QB4Bar : Fintype.card QB4Bar = 4 := QB4Bar.card_eq
/-- Explicit `QB`-isomorphism between $\mathbf{4}$ and $\bar{\mathbf{4}}$ swapping `a` and `b`. -/
@[expose] def qb4IsoQB4Bar : QBIso QB4 QB4Bar :=
  ⟨⟨fun | .zero => .zero | .a => .b | .b => .a | .one => .one,
    fun | .zero => .zero | .a => .b | .b => .a | .one => .one,
    fun x ↦ by cases x <;> rfl, fun y ↦ by cases y <;> rfl⟩,
   by decide, by decide, by decide, rfl⟩

/-- The six-element non-flat quasi-Boolean algebra $\mathbf{A} = \{0, a, e, f, b, 1\}$. -/
inductive QBA : Type | zero | a | e | f | b | one deriving DecidableEq
namespace QBA
instance instFintype : Fintype QBA := Fintype.ofEquiv (Fin 6)
  ⟨fun | ⟨0, _⟩ => .zero | ⟨1, _⟩ => .a | ⟨2, _⟩ => .e
       | ⟨3, _⟩ => .f | ⟨4, _⟩ => .b | ⟨5, _⟩ => .one,
   fun | .zero => 0 | .a => 1 | .e => 2 | .f => 3 | .b => 4 | .one => 5,
   fun | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => rfl,
   fun x ↦ by cases x <;> rfl⟩
@[simp] theorem card_eq : Fintype.card QBA = 6 := by decide
instance instQuasiBooleanAlgebra : QuasiBooleanAlgebra QBA where
  max
    | .zero, .zero => .zero
    | .zero, .a | .zero, .e | .a, .zero | .a, .a | .a, .e | .e, .zero | .e, .a | .e, .e => .a
    | .zero, .f | .zero, .b | .f, .zero | .f, .f | .f, .b | .b, .zero | .b, .f | .b, .b => .f
    | _, _ => .one
  min
    | .one, .one => .one
    | .a, .a | .a, .e | .a, .one | .e, .a | .e, .e | .e, .one | .one, .a | .one, .e => .a
    | .f, .f | .f, .b | .f, .one | .b, .f | .b, .b | .b, .one | .one, .f | .one, .b => .f
    | _, _ => .zero
  compl | .zero => .one | .a => .f | .e => .b | .f => .a | .b => .e | .one => .zero
  bot := .zero; top := .one
  sup_comm := (by decide); inf_comm := (by decide); sup_assoc := (by decide)
  inf_assoc := (by decide); sup_inf_self := (by decide); inf_sup_self := (by decide)
  sup_sup_idem_right := (by decide); inf_inf_idem_right := (by decide)
  sup_self_eq_inf_self := (by decide); sup_inf_left := (by decide); inf_sup_left := (by decide)
  sup_top := (by decide); inf_bot := (by decide); sup_compl := (by decide)
  inf_compl := (by decide); compl_inf_self := (by decide); compl_compl := (by decide)
theorem not_isFlat : ¬ IsFlat QBA := by rintro ⟨⟩
end QBA
theorem card_QBA : Fintype.card QBA = 6 := QBA.card_eq

/-- The three-element flat quasi-Boolean algebra $\mathbf{F}_3 = \{0, c, d\}$ with $1 = 0$. -/
inductive F3 : Type | zero | c | d deriving DecidableEq
namespace F3
instance instFintype : Fintype F3 := Fintype.ofEquiv (Fin 3)
  ⟨fun | ⟨0, _⟩ => .zero | ⟨1, _⟩ => .c | ⟨2, _⟩ => .d,
   fun | .zero => 0 | .c => 1 | .d => 2,
   fun | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl, fun x ↦ by cases x <;> rfl⟩
@[simp] theorem card_eq : Fintype.card F3 = 3 := by decide
instance instQuasiBooleanAlgebra : QuasiBooleanAlgebra F3 :=
  QuasiBooleanAlgebra.ofFlat .zero (fun | .zero => .zero | .c => .d | .d => .c) rfl (by decide)
theorem isFlat_F3 : IsFlat F3 := rfl
end F3
theorem card_F3 : Fintype.card F3 = 3 := F3.card_eq

/-- The five-element flat quasi-Boolean algebra $\mathbf{F}_5 = \{0, g, h, i, j\}$ with $1 = 0$. -/
inductive F5 : Type | zero | g | h | i | j deriving DecidableEq
namespace F5
instance instFintype : Fintype F5 := Fintype.ofEquiv (Fin 5)
  ⟨fun | ⟨0, _⟩ => .zero | ⟨1, _⟩ => .g | ⟨2, _⟩ => .h | ⟨3, _⟩ => .i | ⟨4, _⟩ => .j,
   fun | .zero => 0 | .g => 1 | .h => 2 | .i => 3 | .j => 4,
   fun | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => rfl, fun x ↦ by cases x <;> rfl⟩
@[simp] theorem card_eq : Fintype.card F5 = 5 := by decide
instance instQuasiBooleanAlgebra : QuasiBooleanAlgebra F5 :=
  QuasiBooleanAlgebra.ofFlat .zero
    (fun | .zero => .zero | .g => .i | .h => .j | .i => .g | .j => .h) rfl (by decide)
theorem isFlat_F5 : IsFlat F5 := rfl
end F5
theorem card_F5 : Fintype.card F5 = 5 := F5.card_eq

/-- The canonical $(2k+1)$-element flat quasi-Boolean algebra $\mathbf{F}_{2k+1}$ having one
self-complementary zero element and `k` complementary pairs of irregular elements. -/
inductive FlatOdd (k : ℕ) : Type | zero | pos (i : Fin k) | neg (i : Fin k) deriving DecidableEq
namespace FlatOdd
/-- Equivalence between `FlatOdd k` and `Option (Fin k ⊕ Fin k)`. -/
@[expose] def equivOptionSum (k : ℕ) : FlatOdd k ≃ Option (Fin k ⊕ Fin k) :=
  ⟨fun | .zero => none | .pos i => some (.inl i) | .neg i => some (.inr i),
   fun | none => .zero | some (.inl i) => .pos i | some (.inr i) => .neg i,
   fun x ↦ by cases x <;> rfl, fun y ↦ by rcases y with _ | (_ | _) <;> rfl⟩
instance instFintype (k : ℕ) : Fintype (FlatOdd k) :=
  Fintype.ofEquiv (Option (Fin k ⊕ Fin k)) (equivOptionSum k).symm
@[simp] theorem card_eq (k : ℕ) : Fintype.card (FlatOdd k) = 2 * k + 1 := by
  rw [Fintype.card_congr (equivOptionSum k), Fintype.card_option, Fintype.card_sum,
    Fintype.card_fin, Nat.two_mul]
instance instQuasiBooleanAlgebra (k : ℕ) : QuasiBooleanAlgebra (FlatOdd k) :=
  QuasiBooleanAlgebra.ofFlat .zero
    (fun | .zero => .zero | .pos i => .neg i | .neg i => .pos i) rfl fun x ↦ by cases x <;> rfl
theorem isFlat_flatOdd (k : ℕ) : IsFlat (FlatOdd k) := rfl
@[simp] theorem compl_eq_self_iff {k : ℕ} (x : FlatOdd k) : xᶜ = x ↔ x = ⊥ := by
  cases x <;> refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> cases h <;> rfl
end FlatOdd
theorem card_FlatOdd (k : ℕ) : Fintype.card (FlatOdd k) = 2 * k + 1 := FlatOdd.card_eq k
/-- Explicit `QB`-isomorphism $\mathbf{F}_3 \cong \mathbf{F}_{2 \cdot 1 + 1}$. -/
@[expose] def f3IsoFlatOddOne : QBIso F3 (FlatOdd 1) :=
  ⟨⟨fun | .zero => .zero | .c => .pos 0 | .d => .neg 0,
    fun | .zero => .zero | .pos _ => .c | .neg _ => .d,
    fun x ↦ by cases x <;> rfl, fun | .zero | .pos ⟨0, _⟩ | .neg ⟨0, _⟩ => rfl⟩,
   fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun x ↦ by cases x <;> rfl, rfl⟩
/-- Explicit `QB`-isomorphism $\mathbf{F}_5 \cong \mathbf{F}_{2 \cdot 2 + 1}$. -/
@[expose] def f5IsoFlatOddTwo : QBIso F5 (FlatOdd 2) :=
  ⟨⟨fun | .zero => .zero | .g => .pos 0 | .h => .pos 1 | .i => .neg 0 | .j => .neg 1,
    fun | .zero => .zero | .pos ⟨0, _⟩ => .g | .pos ⟨1, _⟩ => .h
        | .neg ⟨0, _⟩ => .i | .neg ⟨1, _⟩ => .j,
    fun x ↦ by cases x <;> rfl,
    fun | .zero | .pos ⟨0, _⟩ | .pos ⟨1, _⟩ | .neg ⟨0, _⟩ | .neg ⟨1, _⟩ => rfl⟩,
   fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun x ↦ by cases x <;> rfl, rfl⟩

/-- The six-element irreducible non-flat `QB`-algebra $\mathbf{6} = \{0, a, e, f, b, 1\}$. -/
inductive QB6 : Type | zero | a | e | f | b | one deriving DecidableEq
namespace QB6
instance instFintype : Fintype QB6 := Fintype.ofEquiv (Fin 6)
  ⟨fun | ⟨0, _⟩ => .zero | ⟨1, _⟩ => .a | ⟨2, _⟩ => .e
       | ⟨3, _⟩ => .f | ⟨4, _⟩ => .b | ⟨5, _⟩ => .one,
   fun | .zero => 0 | .a => 1 | .e => 2 | .f => 3 | .b => 4 | .one => 5,
   fun | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => rfl,
   fun x ↦ by cases x <;> rfl⟩
@[simp] theorem card_eq : Fintype.card QB6 = 6 := by decide
instance instQuasiBooleanAlgebra : QuasiBooleanAlgebra QB6 where
  max
    | .zero, .zero | .zero, .a | .zero, .e
    | .a, .zero | .a, .a | .a, .e | .e, .zero | .e, .a | .e, .e => .zero | _, _ => .one
  min
    | .f, .f | .f, .b | .f, .one
    | .b, .f | .b, .b | .b, .one | .one, .f | .one, .b | .one, .one => .one | _, _ => .zero
  compl | .zero => .one | .a => .b | .e => .f | .f => .e | .b => .a | .one => .zero
  bot := .zero; top := .one
  sup_comm := (by decide); inf_comm := (by decide); sup_assoc := (by decide)
  inf_assoc := (by decide); sup_inf_self := (by decide); inf_sup_self := (by decide)
  sup_sup_idem_right := (by decide); inf_inf_idem_right := (by decide)
  sup_self_eq_inf_self := (by decide); sup_inf_left := (by decide); inf_sup_left := (by decide)
  sup_top := (by decide); inf_bot := (by decide); sup_compl := (by decide)
  inf_compl := (by decide); compl_inf_self := (by decide); compl_compl := (by decide)
theorem not_isFlat : ¬ IsFlat QB6 := by rintro ⟨⟩
end QB6
theorem card_QB6 : Fintype.card QB6 = 6 := QB6.card_eq
/-- Canonical `QB`-embedding of $\mathbf{4}$ into $\mathbf{6}$ preserving $\{0, a, b, 1\}$. -/
@[expose] def qb4EmbeddingQB6 : QBEmbedding QB4 QB6 :=
  ⟨⟨fun | .zero => .zero | .a => .a | .b => .b | .one => .one,
    by decide, by decide, by decide, rfl⟩,
   fun x y h ↦ by cases x <;> cases y <;> cases h <;> rfl⟩

/-- Explicit `QB`-isomorphism $\mathbf{4}/\chi \cong \mathbf{2}$ (`Bool`). -/
@[expose] def quotChiQB4IsoBool : QBIso (QuotChi QB4) Bool where
  toFun := _root_.Quotient.lift (fun | .zero | .a => false | .b | .one => true) (by
    intro x y h; change chiCon QB4 x y at h; rw [chiCon_iff_sup_self] at h
    cases x <;> cases y <;> cases h <;> rfl)
  invFun b := cond b ((chiCon QB4).mkQuot .one) ((chiCon QB4).mkQuot .zero)
  left_inv q := QBCon.Quotient.ind (fun x ↦ by
    cases x <;> exact (QBCon.mkQuot_eq_iff (θ := chiCon QB4)).mpr
      (chiCon_iff_sup_self.mpr rfl)) q
  right_inv b := by cases b <;> rfl
  map_sup' q₁ q₂ := QBCon.Quotient.ind₂ (by decide) q₁ q₂
  map_inf' q₁ q₂ := QBCon.Quotient.ind₂ (by decide) q₁ q₂
  map_compl' q := QBCon.Quotient.ind (by decide) q
  map_bot' := rfl
/-- Explicit `QB`-isomorphism $\mathbf{4}/\chi \cong \mathbf{2}$ (`QB2`). -/
@[expose] def quotChiQB4IsoQB2 : QBIso (QuotChi QB4) QB2 := quotChiQB4IsoBool.trans qb2IsoBool.symm

/-- Explicit `QB`-isomorphism $\mathbf{4}/\tau \cong \mathbf{F}_3$. -/
@[expose] def quotTauQB4IsoF3 : QBIso (QuotTau QB4) F3 where
  toFun := _root_.Quotient.lift (fun | .zero | .one => F3.zero | .a => .c | .b => .d) (by
    intro x y h; change tauCon QB4 x y at h; rw [tauCon_iff] at h
    rcases h with rfl | ⟨hx, hy⟩; · rfl
    rw [isRegular_iff] at hx hy; cases x <;> cases hx <;> cases y <;> cases hy <;> rfl)
  invFun | .zero => (tauCon QB4).mkQuot .zero | .c => (tauCon QB4).mkQuot .a
         | .d => (tauCon QB4).mkQuot .b
  left_inv q := QBCon.Quotient.ind (fun x ↦ by
    cases x <;> first | rfl |
      exact (QBCon.mkQuot_eq_iff (θ := tauCon QB4)).mpr (Or.inr ⟨rfl, rfl⟩)) q
  right_inv y := by cases y <;> rfl
  map_sup' q₁ q₂ := QBCon.Quotient.ind₂ (by decide) q₁ q₂
  map_inf' q₁ q₂ := QBCon.Quotient.ind₂ (by decide) q₁ q₂
  map_compl' q := QBCon.Quotient.ind (by decide) q
  map_bot' := rfl

/-- Explicit `QB`-embedding of $\mathbf{4}$ into $\mathbf{2} \times \mathbf{F}_3$. -/
@[expose] def qb4EmbeddingQB2ProdF3 : QBEmbedding QB4 (QB2 × F3) :=
  (subdirectEmbedding QB4).trans (QBIso.prodCongr quotChiQB4IsoQB2 quotTauQB4IsoF3).toQBEmbedding
/-- Explicit `QB`-embedding of $\mathbf{4}$ into `Bool × F3`. -/
@[expose] def qb4EmbeddingBoolProdF3 : QBEmbedding QB4 (Bool × F3) :=
  (subdirectEmbedding QB4).trans (QBIso.prodCongr quotChiQB4IsoBool quotTauQB4IsoF3).toQBEmbedding

end Papers.arxiv_2510_23094
