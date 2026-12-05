module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Corina Ciungu, "Classification of
   states on certain orthomodular structures", arXiv:2503.00006,
   https://arxiv.org/abs/2503.00006. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_00006/README.md.
-/

public import PaperLib.Logic.QuantumAlgebra.BCKAlgebra
public import PaperLib.Order.Lattice.Orthoposet.Constructions
public import Papers.arxiv_2503_00006.OrthomodularEquivalence

/-!
# Compatibility, Distributivity, and Concrete Orthomodular Models

This module formalizes the concluding part of Section 2 of Lavinia Corina Ciungu's preprint
*Classification of states on certain orthomodular structures* (`arXiv:2503.00006v1`), introducing
implicative-Boolean algebras, compatibility $x \mathcal{C} y$, distributive triples, and the
Foulis–Holland theorem, together with concrete canonical and finite counterexample models (`Bool`,
`ClosedSubmodule 𝕜 E`, `ModularM (κ ⊕ κ)`, and `SixElemNonIOML`).

## Main declarations

- `Papers.arxiv_2503_00006.ImplicativeBooleanAlgebra`,
  `Papers.arxiv_2503_00006.ImplicativeBooleanAlgebra.ext`,
  `Papers.arxiv_2503_00006.ImplicativeBooleanAlgebra.ofIOMAndIsSupComm`,
  `Papers.arxiv_2503_00006.ImplicativeBooleanAlgebra.isSupComm`: implicative-Boolean algebras.
- `Papers.arxiv_2503_00006.ImplicativeInvolutiveBEAlgebra.Commutes`,
  `Papers.arxiv_2503_00006.ImplicativeInvolutiveBEAlgebra.IsDistributiveTriple`,
  `Papers.arxiv_2503_00006.ImplicativeInvolutiveBEAlgebra.IsDistributive`,
  `Papers.arxiv_2503_00006.ImplicativeOrthomodularLattice.foulis_holland`: compatibility,
  distributivity, compatibility laws, and the Foulis–Holland theorem.
- `Papers.arxiv_2503_00006.Bool.instImplicativeBooleanAlgebra`,
  `Papers.arxiv_2503_00006.ClosedSubmodule.instImplicativeOrthomodularLattice`,
  `Papers.arxiv_2503_00006.ModularM.instImplicativeOrthomodularLattice`,
  `Papers.arxiv_2503_00006.ModularM.not_isSupComm`,
  `Papers.arxiv_2503_00006.SixElemNonIOML`,
  `Papers.arxiv_2503_00006.SixElemNonIOML.not_satisfiesIOM`: canonical Boolean, infinite
  Hilbert-space, modular horizontal-sum $MO_\kappa$, and 6-element non-IOML instances.

## Source correspondence

- Implicative-Boolean algebras (Section 2, preceding Definition 2.12): `ImplicativeBooleanAlgebra`.
- Definition 2.12, Proposition 2.13, Theorem 2.14:
  `Commutes`, `IsDistributiveTriple`, `IsDistributive`, `commutes_self`, `commutes_zero`,
  `zero_commutes`, `commutes_one`, `one_commutes`, `commutes_bCompl_self`, `bCompl_commutes_self`,
  `Commutes.of_leL`, `Commutes.of_leQ`, `commutes_imp_self`, `Commutes.bCompl_right`,
  `Commutes.bCompl_left`, `Commutes.bCompl_bCompl`, `Commutes.symm`, `foulis_holland`.
-/

public section

namespace Papers.arxiv_2503_00006

open BEAlgebra BoundedBEAlgebra _root_.InvolutiveBEAlgebra QuantumWajsbergAlgebra

section CommutativityAndDistributivity

/-- An *implicative-Boolean algebra* is an implicative-orthomodular lattice satisfying
$x \Cup y = y \Cup x$ for all $x, y$. -/
class ImplicativeBooleanAlgebra (X : Type*)
    extends ImplicativeOrthomodularLattice X where
  /-- Join commutativity in an implicative-Boolean algebra: $x \Cup y = y \Cup x$. -/
  cup_comm (x y : X) : cup x y = cup y x

namespace ImplicativeBooleanAlgebra

/-- Extensionality for `ImplicativeBooleanAlgebra` instances on the same carrier `X`. -/
@[ext]
theorem ext {X : Type*} {A B : ImplicativeBooleanAlgebra X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (himp : ∀ x y : X, @imp X A.toBEAlgebra x y = @imp X B.toBEAlgebra x y) : A = B := by
  cases A
  cases B
  congr
  exact ImplicativeOrthomodularLattice.ext h1 h0 himp

/-- Construct an `ImplicativeBooleanAlgebra` from `SatisfiesIOM X` and `BEAlgebra.IsSupComm X`. -/
@[expose, instance_reducible]
def ofIOMAndIsSupComm {X : Type*} [ImplicativeInvolutiveBEAlgebra X]
    (hiom : SatisfiesIOM X) (hsup : BEAlgebra.IsSupComm X) :
    ImplicativeBooleanAlgebra X where
  cap_imp_self := satisfiesIOM_iff.1 hiom
  cup_comm := BEAlgebra.isSupComm_iff.1 hsup

/-- Every implicative-Boolean algebra satisfies `BEAlgebra.IsSupComm`. -/
lemma isSupComm (X : Type*) [ImplicativeBooleanAlgebra X] : BEAlgebra.IsSupComm X :=
  (BEAlgebra.isSupComm_iff).2 cup_comm

end ImplicativeBooleanAlgebra

namespace ImplicativeInvolutiveBEAlgebra

section

variable {X : Type*} [ImplicativeInvolutiveBEAlgebra X]

/-- Compatibility $x \mathcal{C} y$ in an implicative involutive BE algebra, defined by
$x = (x \to y^*) \to (x \to y)^*$. -/
def Commutes (x y : X) : Prop :=
  x = imp (imp x (bCompl y)) (bCompl (imp x y))

/-- Definitional unfolding of `Commutes`. -/
lemma commutes_def (x y : X) :
    Commutes x y = (x = imp (imp x (bCompl y)) (bCompl (imp x y))) := by
  rfl

/-- Characterization of `Commutes x y`. -/
@[grind =]
lemma commutes_iff (x y : X) :
    Commutes x y ↔ x = imp (imp x (bCompl y)) (bCompl (imp x y)) := by
  exact Iff.rfl

/-- A triple $(x, y, z)$ in an implicative involutive BE algebra is *distributive* if it satisfies
`(Idis_1)` and `(Idis_2)`. -/
def IsDistributiveTriple (x y z : X) : Prop :=
  bCompl (imp (imp (bCompl x) y) (bCompl z)) =
    imp (imp x (bCompl z)) (bCompl (imp y (bCompl z))) ∧
  bCompl (imp (imp x (bCompl y)) z) =
    imp (imp (bCompl z) x) (bCompl (imp (bCompl z) y))

/-- Definitional characterization of `IsDistributiveTriple`. -/
lemma isDistributiveTriple_iff (x y z : X) :
    IsDistributiveTriple x y z ↔
      bCompl (imp (imp (bCompl x) y) (bCompl z)) =
        imp (imp x (bCompl z)) (bCompl (imp y (bCompl z))) ∧
      bCompl (imp (imp x (bCompl y)) z) =
        imp (imp (bCompl z) x) (bCompl (imp (bCompl z) y)) := by
  exact Iff.rfl

end

/-- An implicative involutive BE algebra is *distributive* if every triple $(x, y, z)$ is
distributive. -/
def IsDistributive (X : Type*) [ImplicativeInvolutiveBEAlgebra X] : Prop :=
  ∀ x y z : X, IsDistributiveTriple x y z

variable {X : Type*} [ImplicativeInvolutiveBEAlgebra X]

/-- Reflexivity of compatibility: $x \mathcal{C} x$. -/
@[simp]
lemma commutes_self (x : X) : Commutes x x := by
  rw [commutes_iff, imp_bCompl_self]
  have h1 : imp x x = 1 := imp_self x
  have hb : imp (bCompl x) 0 = bCompl (bCompl x) := (bCompl_def (bCompl x)).symm
  rw [h1, bCompl_one, hb, bCompl_bCompl]

/-- Compatibility with bottom on the right: $x \mathcal{C} 0$. -/
@[simp]
lemma commutes_zero (x : X) : Commutes x 0 := by
  rw [commutes_iff, bCompl_zero, imp_one, one_imp, ← bCompl_def, bCompl_bCompl]

/-- Compatibility with bottom on the left: $0 \mathcal{C} x$. -/
@[simp]
lemma zero_commutes (x : X) : Commutes 0 x := by
  rw [commutes_iff, zero_imp, zero_imp, bCompl_one, one_imp]

/-- Compatibility with top on the right: $x \mathcal{C} 1$. -/
@[simp]
lemma commutes_one (x : X) : Commutes x 1 := by
  rw [commutes_iff, bCompl_one]
  have h1 : imp x (1 : X) = 1 := imp_one x
  have hb : imp (imp x (0 : X)) 0 = bCompl (bCompl x) := by
    rw [← bCompl_def x, ← bCompl_def (bCompl x)]
  rw [h1, bCompl_one, hb, bCompl_bCompl]

/-- Compatibility with top on the left: $1 \mathcal{C} x$. -/
@[simp]
lemma one_commutes (x : X) : Commutes 1 x := by
  rw [commutes_iff]
  have h1 : imp (1 : X) (bCompl x) = bCompl x := one_imp (bCompl x)
  have h2 : imp (1 : X) x = x := one_imp x
  rw [h1, h2]
  exact (imp_self (bCompl x)).symm

/-- Compatibility with its own complement on the right: $x \mathcal{C} x^*$. -/
@[simp]
lemma commutes_bCompl_self (x : X) : Commutes x (bCompl x) := by
  rw [commutes_iff, bCompl_bCompl]
  have h1 : imp x x = 1 := imp_self x
  rw [h1, one_imp, imp_bCompl_self, bCompl_bCompl]

/-- Compatibility with its own complement on the left: $x^* \mathcal{C} x$. -/
@[simp]
lemma bCompl_commutes_self (x : X) : Commutes (bCompl x) x := by
  simpa only [bCompl_bCompl] using commutes_bCompl_self (bCompl x)

/-- Order criterion for compatibility: $x \le_L y$ or $x \le_L y^*$ implies $x \mathcal{C} y$. -/
lemma Commutes.of_leL {x y : X} (h : leL x y ∨ leL x (bCompl y)) : Commutes x y := by
  rw [commutes_iff]
  rcases h with hxy | hxy
  · have h1 : imp x y = 1 := (le_iff_imp_eq_one x y).1 (le_of_leL hxy)
    have h2 : imp x (bCompl y) = bCompl x := ((leL_iff_bCompl_imp_eq x y).1 hxy).symm
    rw [h1, h2, bCompl_one, ← bCompl_def, bCompl_bCompl]
  · have h1 : imp x (bCompl y) = 1 := (le_iff_imp_eq_one x (bCompl y)).1 (le_of_leL hxy)
    have h2 : imp x y = bCompl x := by
      have := ((leL_iff_bCompl_imp_eq x (bCompl y)).1 hxy).symm
      rwa [bCompl_bCompl] at this
    rw [h1, h2, one_imp, bCompl_bCompl]

/-- Quantum-order criterion for compatibility: $x \le_Q y$ or $x \le_Q y^*$ implies
$x \mathcal{C} y$. -/
lemma Commutes.of_leQ {x y : X} (h : leQ x y ∨ leQ x (bCompl y)) : Commutes x y :=
  Commutes.of_leL (h.imp leL_of_leQ leL_of_leQ)

/-- Compatibility with a right-shifted implication: $x \mathcal{C} (y \to x)$. -/
lemma commutes_imp_self (x y : X) : Commutes x (imp y x) :=
  Commutes.of_leL (Or.inl (leL_imp_right x y))

end ImplicativeInvolutiveBEAlgebra

namespace ImplicativeOrthomodularLattice

open ImplicativeInvolutiveBEAlgebra

variable {X : Type*} [ImplicativeOrthomodularLattice X]

private lemma commutes_iff_ortholattice (x y : X) :
    Commutes x y ↔
      @Ortholattice.Commutes X (toComplOrthomodularLattice ‹_›).toOrtholattice x y := by
  let L := toComplOrthomodularLattice ‹_›
  rw [commutes_iff, Ortholattice.commutes_iff]
  have h1 : @Min.min X L.toMin x y = bCompl (imp x (bCompl y)) := by
    rw [toComplOrthomodularLattice_inf, odot_def]
  have h2 : @Min.min X L.toMin x (@Compl.compl X L.toCompl y) = bCompl (imp x y) := by
    rw [toComplOrthomodularLattice_inf, toComplOrthomodularLattice_compl, odot_def, bCompl_bCompl]
  have hsup : ∀ a b : X, @Max.max X L.toMax a b = imp (bCompl a) b := by
    intro a b
    rw [toComplOrthomodularLattice_sup, oplus_def]
  rw [h1, h2, hsup, bCompl_bCompl]

/-- Symmetry of $x \mathcal{C} y$ in an implicative-orthomodular lattice. -/
lemma Commutes.symm {x y : X} (h : Commutes x y) : Commutes y x := by
  rw [commutes_iff_ortholattice] at h ⊢
  exact @Ortholattice.Commutes.symm X (toComplOrthomodularLattice ‹_›) x y h

/-- Compatibility is preserved under right complementation: $x \mathcal{C} y \implies
x \mathcal{C} y^*$ in an IOML. -/
lemma Commutes.bCompl_right {x y : X} (h : Commutes x y) : Commutes x (bCompl y) := by
  rw [commutes_iff] at h ⊢
  rwa [bCompl_bCompl, imp_bCompl_comm (imp x y) (imp x (bCompl y))]

/-- Compatibility is preserved under left complementation: $x \mathcal{C} y \implies
x^* \mathcal{C} y$ in an IOML. -/
lemma Commutes.bCompl_left {x y : X} (h : Commutes x y) : Commutes (bCompl x) y :=
  Commutes.symm (Commutes.bCompl_right (Commutes.symm h))

/-- Compatibility is preserved under simultaneous complementation: $x \mathcal{C} y \implies
x^* \mathcal{C} y^*$ in an IOML. -/
lemma Commutes.bCompl_bCompl {x y : X} (h : Commutes x y) : Commutes (bCompl x) (bCompl y) :=
  Commutes.bCompl_right (Commutes.bCompl_left h)

/-- Foulis–Holland theorem: if one of $x, y, z$ commutes with the other two in an
implicative-orthomodular lattice, then $(x, y, z)$ is a distributive triple. -/
theorem foulis_holland {x y z : X}
    (h : (Commutes x y ∧ Commutes x z) ∨ (Commutes y x ∧ Commutes y z) ∨
      (Commutes z x ∧ Commutes z y)) :
    IsDistributiveTriple x y z := by
  let L := toComplOrthomodularLattice ‹_›
  have hinf := toComplOrthomodularLattice_inf ‹ImplicativeOrthomodularLattice X›
  have hsup := toComplOrthomodularLattice_sup ‹ImplicativeOrthomodularLattice X›
  have ic : ∀ a b : X, @Min.min X L.toMin a b = @Min.min X L.toMin b a :=
    fun a b ↦ @inf_comm X L.toLattice.toSemilatticeInf a b
  have sc : ∀ a b : X, @Max.max X L.toMax a b = @Max.max X L.toMax b a :=
    fun a b ↦ @sup_comm X L.toLattice.toSemilatticeSup a b
  have h1 : odot (oplus x y) z = oplus (odot x z) (odot y z) := by
    rw [← hinf (oplus x y) z, ← hsup x y, ← hsup (odot x z) (odot y z), ← hinf x z, ← hinf y z]
    rcases h with ⟨hxy, hxz⟩ | ⟨hyx, hyz⟩ | ⟨hzx, hzy⟩
    · rw [commutes_iff_ortholattice] at hxy hxz
      rw [ic (@Max.max X L.toMax x y) z,
        @Ortholattice.inf_sup_eq_of_commutes_left X L x z y hxz hxy,
        ic z x, ic z y]
    · rw [commutes_iff_ortholattice] at hyx hyz
      rw [sc x y, ic (@Max.max X L.toMax y x) z,
        @Ortholattice.inf_sup_eq_of_commutes_left X L y z x hyz hyx,
        ic z y, ic z x, sc]
    · rw [commutes_iff_ortholattice] at hzx hzy
      rw [ic (@Max.max X L.toMax x y) z,
        @Ortholattice.inf_sup_eq_of_commutes X L z x y hzx hzy,
        ic z x, ic z y]
  have h2 : oplus z (odot x y) = odot (oplus z x) (oplus z y) := by
    rw [← hsup z (odot x y), ← hinf x y, ← hinf (oplus z x) (oplus z y), ← hsup z x, ← hsup z y]
    rcases h with ⟨hxy, hxz⟩ | ⟨hyx, hyz⟩ | ⟨hzx, hzy⟩
    · rw [commutes_iff_ortholattice] at hxy hxz
      exact @Ortholattice.sup_inf_eq_of_commutes_left X L x z y hxz hxy
    · rw [commutes_iff_ortholattice] at hyx hyz
      rw [ic x y,
        @Ortholattice.sup_inf_eq_of_commutes_left X L y z x hyz hyx,
        ic (@Max.max X L.toMax z y) (@Max.max X L.toMax z x)]
    · rw [commutes_iff_ortholattice] at hzx hzy
      exact @Ortholattice.sup_inf_eq_of_commutes X L z x y hzx hzy
  have hid1 : bCompl (imp (imp (bCompl x) y) (bCompl z)) =
      imp (imp x (bCompl z)) (bCompl (imp y (bCompl z))) := by
    calc
      bCompl (imp (imp (bCompl x) y) (bCompl z))
        = odot (oplus x y) z := by rw [oplus_def, odot_def]
      _ = oplus (odot x z) (odot y z) := h1
      _ = imp (imp x (bCompl z)) (bCompl (imp y (bCompl z))) := by
        rw [oplus_def, odot_def, odot_def, bCompl_bCompl]
  have hid2 : bCompl (imp (imp x (bCompl y)) z) =
      imp (imp (bCompl z) x) (bCompl (imp (bCompl z) y)) := by
    calc
      bCompl (imp (imp x (bCompl y)) z)
        = bCompl (oplus (odot x y) z) := by rw [oplus_def, odot_def, bCompl_bCompl]
      _ = bCompl (oplus z (odot x y)) := by rw [oplus_comm]
      _ = bCompl (odot (oplus z x) (oplus z y)) := by rw [h2]
      _ = imp (imp (bCompl z) x) (bCompl (imp (bCompl z) y)) := by
        rw [odot_def, oplus_def, oplus_def, bCompl_bCompl]
  exact ⟨hid1, hid2⟩

end ImplicativeOrthomodularLattice

end CommutativityAndDistributivity

section ConcreteModels

open ImplicativeInvolutiveBEAlgebra ImplicativeOrthomodularLattice

/-- Canonical implicative-Boolean algebra structure on `Bool`. -/
instance Bool.instImplicativeBooleanAlgebra :
    ImplicativeBooleanAlgebra Bool where
  imp_imp_eq_self a b := by cases a <;> cases b <;> rfl
  cap_imp_self a b := by
    simp only [cap_def, Bool.bCompl_eq, Bool.imp_eq]
    cases a <;> cases b <;> rfl
  cup_comm a b := by
    simp only [cup_def, Bool.imp_eq]
    cases a <;> cases b <;> rfl

/-- Canonical implicative-orthomodular lattice structure on the closed linear subspaces
`ClosedSubmodule 𝕜 E` of any Hilbert space `E` over `𝕜` (`RCLike 𝕜`). -/
@[expose, instance_reducible]
noncomputable def ClosedSubmodule.instImplicativeOrthomodularLattice
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] :
    ImplicativeOrthomodularLattice (ClosedSubmodule 𝕜 E) :=
  ComplOrthomodularLattice.toImplicativeOrthomodularLattice (ClosedSubmodule 𝕜 E)

namespace HilbertIOML

attribute [scoped instance] ClosedSubmodule.instImplicativeOrthomodularLattice

end HilbertIOML

/-- Canonical implicative-orthomodular lattice structure on the horizontal sum
`ModularM (κ ⊕ κ)` (and in particular on the six-element modular ortholattice $MO_2$,
`ModularM (Fin 2 ⊕ Fin 2)`). -/
@[expose, instance_reducible]
noncomputable def ModularM.instImplicativeOrthomodularLattice {κ : Type*} :
    ImplicativeOrthomodularLattice (ModularM (κ ⊕ κ)) :=
  ComplOrthomodularLattice.toImplicativeOrthomodularLattice (ModularM (κ ⊕ κ))

namespace MO2IOML

attribute [scoped instance] ModularM.instImplicativeOrthomodularLattice

end MO2IOML

namespace ModularM

open scoped MO2IOML

private lemma compl_atom_inl {κ : Type*} (k : κ) :
    (_root_.ModularM.atom (Sum.inl k) : _root_.ModularM (κ ⊕ κ))ᶜ = .atom (.inr k) :=
  rfl

/-- Whenever `[Nontrivial κ]`, `ModularM (κ ⊕ κ)` fails join commutativity $x \Cup y = y \Cup x$
and is therefore not an implicative-Boolean algebra. -/
theorem not_isSupComm {κ : Type*} [Nontrivial κ] :
    ¬ BEAlgebra.IsSupComm (ModularM (κ ⊕ κ)) := by
  intro h
  obtain ⟨i, j, hij⟩ := exists_pair_ne κ
  let x : _root_.ModularM (κ ⊕ κ) := .atom (.inl i)
  let y : _root_.ModularM (κ ⊕ κ) := .atom (.inl j)
  have hxy := (BEAlgebra.isSupComm_iff.1 h) x y
  have hcup_xy : cup x y = y := by
    rw [cup_def, ComplOrthomodularLattice.toImplicativeOrthomodularLattice_imp,
      ComplOrthomodularLattice.toImplicativeOrthomodularLattice_imp,
      Ortholattice.compl_sup, Ortholattice.compl_compl,
      compl_atom_inl, _root_.ModularM.atom_inf_atom_of_ne Sum.inl_ne_inr,
      _root_.ModularM.bot_sup]
  have hcup_yx : cup y x = x := by
    rw [cup_def, ComplOrthomodularLattice.toImplicativeOrthomodularLattice_imp,
      ComplOrthomodularLattice.toImplicativeOrthomodularLattice_imp,
      Ortholattice.compl_sup, Ortholattice.compl_compl,
      compl_atom_inl, _root_.ModularM.atom_inf_atom_of_ne Sum.inl_ne_inr,
      _root_.ModularM.bot_sup]
  rw [hcup_xy, hcup_yx] at hxy
  exact hij (Sum.inl.inj (_root_.ModularM.atom.inj hxy).symm)

end ModularM

/-- A 6-element implicative involutive BE algebra that is not an implicative-orthomodular lattice,
used as a counterexample to unital Jauch-Piron richness on general implicative involutive BE
algebras. -/
inductive SixElemNonIOML : Type
  /-- Element `0` (bottom). -/ | e0
  /-- Element `1`. -/ | e1
  /-- Element `2`. -/ | e2
  /-- Element `3`. -/ | e3
  /-- Element `4`. -/ | e4
  /-- Element `5` (top). -/ | e5
  deriving DecidableEq, Repr

namespace SixElemNonIOML

/-- Finite enumeration of `SixElemNonIOML`. -/
instance instFintype : Fintype SixElemNonIOML where
  elems := {.e0, .e1, .e2, .e3, .e4, .e5}
  complete x := by cases x <;> simp

/-- `SixElemNonIOML` is nontrivial. -/
instance instNontrivial : Nontrivial SixElemNonIOML :=
  ⟨⟨.e0, .e5, by decide⟩⟩

/-- Top element of `SixElemNonIOML`. -/
instance instOne : One SixElemNonIOML := ⟨.e5⟩

/-- Bottom element of `SixElemNonIOML`. -/
instance instZero : Zero SixElemNonIOML := ⟨.e0⟩

/-- Implication table of `SixElemNonIOML`. -/
@[expose]
def impTable : SixElemNonIOML → SixElemNonIOML → SixElemNonIOML
  | .e0, _ => .e5
  | .e1, .e0 => .e2
  | .e1, .e1 => .e5
  | .e1, .e2 => .e2
  | .e1, .e3 => .e2
  | .e1, .e4 => .e5
  | .e1, .e5 => .e5
  | .e2, .e0 => .e1
  | .e2, .e1 => .e1
  | .e2, .e2 => .e5
  | .e2, .e3 => .e5
  | .e2, .e4 => .e4
  | .e2, .e5 => .e5
  | .e3, .e0 => .e4
  | .e3, .e1 => .e4
  | .e3, .e2 => .e5
  | .e3, .e3 => .e5
  | .e3, .e4 => .e4
  | .e3, .e5 => .e5
  | .e4, .e0 => .e3
  | .e4, .e1 => .e5
  | .e4, .e2 => .e2
  | .e4, .e3 => .e3
  | .e4, .e4 => .e5
  | .e4, .e5 => .e5
  | .e5, y => y

/-- Order $x \le y \iff x \to y = 1$ on `SixElemNonIOML`. -/
instance instLE : LE SixElemNonIOML :=
  ⟨fun x y ↦ impTable x y = .e5⟩

/-- Decidability of `≤` on `SixElemNonIOML`. -/
instance instDecidableLE (x y : SixElemNonIOML) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (impTable x y = .e5))

/-- `SixElemNonIOML` is a BE algebra. -/
instance instBEAlgebra : BEAlgebra SixElemNonIOML where
  imp := impTable
  imp_self x := by cases x <;> rfl
  imp_one x := by cases x <;> rfl
  one_imp x := by cases x <;> rfl
  imp_left_comm x y z := by cases x <;> cases y <;> cases z <;> rfl
  le_iff_imp_eq_one _ _ := Iff.rfl

/-- `SixElemNonIOML` is a bounded BE algebra. -/
instance instBoundedBEAlgebra : BoundedBEAlgebra SixElemNonIOML where
  zero_le x := by cases x <;> rfl

/-- Evaluation of `imp` on `SixElemNonIOML`. -/
@[simp]
lemma imp_eq (x y : SixElemNonIOML) : imp x y = impTable x y := by
  rfl

/-- Evaluation of `bCompl` on `SixElemNonIOML`. -/
@[simp]
lemma bCompl_eq (x : SixElemNonIOML) : bCompl x = impTable x .e0 := by
  exact bCompl_def x

/-- `SixElemNonIOML` is an implicative involutive BE algebra. -/
instance instImplicativeInvolutiveBEAlgebra :
    ImplicativeInvolutiveBEAlgebra SixElemNonIOML where
  bCompl_bCompl x := by simp only [bCompl_eq]; cases x <;> rfl
  imp_imp_eq_self x y := by cases x <;> cases y <;> rfl

/-- `SixElemNonIOML` fails `(IOM)` at `(.e1, .e3)` and is therefore not an IOML. -/
theorem not_satisfiesIOM : ¬ SatisfiesIOM SixElemNonIOML := by
  intro h
  have hiom := (satisfiesIOM_iff.1 h) .e1 .e3
  rw [cap_def, bCompl_eq, imp_eq, bCompl_eq, imp_eq, imp_eq, bCompl_eq] at hiom
  exact absurd hiom (by decide)

end SixElemNonIOML

end ConcreteModels

end Papers.arxiv_2503_00006

end
