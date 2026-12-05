module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph McDonald, "Cylindric
   quasi-implication algebras", arXiv:2511.16968 (v1), https://arxiv.org/abs/2511.16968.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.NonClassical.OrthomodularLattice
public import PaperLib.Logic.NonClassical.QuantumMonadicAlgebra
public import PaperLib.Order.Ortholattice.Basic
public import PaperLib.Topology.Spectral.QuantifierAlgebra
import Mathlib.Tactic.ScopedNS

/-!
# Quantum Cylindric Algebras

This module formalizes Section 2 ("Quantum cylindric algebras") of Joseph McDonald,
*"Cylindric quasi-implication algebras"* (`arXiv:2511.16968`), under standard Lean axioms.

## Main declarations

- `orthomodular_iff_sup_inf_compl`, `orthomodular_iff_inf_sup_compl`,
  `orthomodular_iff_sup_or_inf_eq`, `orthomodular_tfae_equational`: Kalmbach's equational
  characterization of orthomodular lattices among ortholattices.
- `complOrthomodularLatticeProd`, `complOrthomodularLatticePi`,
  `complOrthomodularLatticeOfSurjective`, `complOrthomodularLatticeOfOrtholatticeHomSurjective`,
  `Subortholattice.toComplOrthomodularLattice`: closure of the variety of orthomodular lattices
  under binary direct products, arbitrary indexed direct products, surjective ortholattice
  homomorphic images, and subortholattices.
- `existsOp_eq_self_iff_compl`, `monadicClosedSubortholattice`: recall of
  `QuantumLogic.MonadicOrtholattice`, `QuantumLogic.QuantumMonadicAlgebra`, complement invariance
  of quantifier-closed elements, and the subortholattice of quantifier-closed elements.
- `DiagFreeCylindricOrtholattice`, `DiagFreeQuantumCylindricAlgebra`, `CylindricOrtholattice`,
  `QuantumCylindricAlgebra`, `CylindricBooleanAlgebra.toQuantumCylindricAlgebra`: diagonal-free
  and full `I`-dimensional cylindric ortholattices and quantum cylindric algebras, coordinate
  monadic reducts, and the embedding of cylindric Boolean algebras into quantum cylindric
  algebras.

## Source correspondence

Corresponds to Section 2 of `main.tex`:

- `\label{ortholattice}`: recalls `Ortholattice` from
  `PaperLib.Logic.NonClassical.OrthomodularLattice`.
- `\label{oml}`: recalls `ComplOrthomodularLattice` from
  `PaperLib.Logic.NonClassical.OrthomodularLattice`.
- `\label{oml characterization}`: `orthomodular_iff_sup_inf_compl`,
  `orthomodular_iff_inf_sup_compl`, `orthomodular_iff_sup_or_inf_eq`,
  `orthomodular_tfae_equational`.
- Remark on variety closure (`main.tex`, lines 110–112): `complOrthomodularLatticeProd`,
  `complOrthomodularLatticePi`, `complOrthomodularLatticeOfSurjective`,
  `complOrthomodularLatticeOfOrtholatticeHomSurjective`,
  `Subortholattice.toComplOrthomodularLattice`.
- `\label{monadic ortholattice}` and Remark (`main.tex`, lines 113–128): recalls
  `QuantumLogic.MonadicOrtholattice` and `QuantumLogic.QuantumMonadicAlgebra` from
  `PaperLib.Logic.NonClassical.QuantumMonadicAlgebra`, together with
  `existsOp_eq_self_iff_compl` and `monadicClosedSubortholattice`.
- `\label{quantum cylindric algebra}`: `DiagFreeCylindricOrtholattice`,
  `DiagFreeCylindricOrtholattice.ext`, `DiagFreeCylindricOrtholattice.toMonadicOrtholattice`,
  `DiagFreeQuantumCylindricAlgebra`, `DiagFreeQuantumCylindricAlgebra.ext`,
  `DiagFreeQuantumCylindricAlgebra.toQuantumMonadicAlgebra`, `CylindricOrtholattice`,
  `CylindricOrtholattice.ext`, `QuantumCylindricAlgebra`, `QuantumCylindricAlgebra.ext`,
  `CylindricBooleanAlgebra.toQuantumCylindricAlgebra`.
-/

@[expose] public section

namespace Papers.arxiv_2511_16968

open QuantumLogic
open scoped Ortholattice

/-! ### Kalmbach's equational characterization of orthomodular lattices -/

section KalmbachCharacterization

variable {A : Type*} [Ortholattice A]

/-- In any ortholattice, Husimi's orthomodular law `x ≤ y → y = x ⊔ (y ⊓ xᶜ)` is equivalent to
the unconditional join identity `x ⊔ y = x ⊔ (xᶜ ⊓ (x ⊔ y))`. -/
theorem orthomodular_iff_sup_inf_compl :
    (∀ ⦃x y : A⦄, x ≤ y → y = x ⊔ (y ⊓ xᶜ)) ↔
      (∀ x y : A, x ⊔ y = x ⊔ (xᶜ ⊓ (x ⊔ y))) := by
  constructor
  · intro hom x y
    simpa only [inf_comm] using hom (le_sup_left : x ≤ x ⊔ y)
  · intro heq x y hxy
    have h := heq x y
    rw [sup_eq_right.mpr hxy, inf_comm] at h
    exact h

/-- In any ortholattice, Husimi's orthomodular law `x ≤ y → y = x ⊔ (y ⊓ xᶜ)` is equivalent to
the unconditional meet identity `x ⊓ y = x ⊓ (xᶜ ⊔ (x ⊓ y))`. -/
theorem orthomodular_iff_inf_sup_compl :
    (∀ ⦃x y : A⦄, x ≤ y → y = x ⊔ (y ⊓ xᶜ)) ↔
      (∀ x y : A, x ⊓ y = x ⊓ (xᶜ ⊔ (x ⊓ y))) := by
  rw [Ortholattice.orthomodular_iff_dual]
  constructor
  · intro hdual x y
    simpa only [sup_comm] using hdual (inf_le_left : x ⊓ y ≤ x)
  · intro heq x y hxy
    have h := heq y x
    rw [inf_eq_right.mpr hxy, sup_comm] at h
    exact h

/-- Kalmbach's disjunction characterization: an ortholattice is orthomodular if and only if it
satisfies either `x ⊔ y = x ⊔ (xᶜ ⊓ (x ⊔ y))` or `x ⊓ y = x ⊓ (xᶜ ⊔ (x ⊓ y))`. -/
theorem orthomodular_iff_sup_or_inf_eq :
    (∀ ⦃x y : A⦄, x ≤ y → y = x ⊔ (y ⊓ xᶜ)) ↔
      ((∀ x y : A, x ⊔ y = x ⊔ (xᶜ ⊓ (x ⊔ y))) ∨
        (∀ x y : A, x ⊓ y = x ⊓ (xᶜ ⊔ (x ⊓ y)))) := by
  constructor
  · intro hom
    exact Or.inl (orthomodular_iff_sup_inf_compl.mp hom)
  · rintro (hsup | hinf)
    · exact orthomodular_iff_sup_inf_compl.mpr hsup
    · exact orthomodular_iff_inf_sup_compl.mpr hinf

variable (A) in
/-- Four-way `List.TFAE` equivalence on any ortholattice `A` between Husimi's orthomodular law,
Kalmbach's join equation, Kalmbach's meet equation, and their disjunction. -/
theorem orthomodular_tfae_equational :
    List.TFAE
      [∀ ⦃x y : A⦄, x ≤ y → y = x ⊔ (y ⊓ xᶜ),
       ∀ x y : A, x ⊔ y = x ⊔ (xᶜ ⊓ (x ⊔ y)),
       ∀ x y : A, x ⊓ y = x ⊓ (xᶜ ⊔ (x ⊓ y)),
       (∀ x y : A, x ⊔ y = x ⊔ (xᶜ ⊓ (x ⊔ y))) ∨
         (∀ x y : A, x ⊓ y = x ⊓ (xᶜ ⊔ (x ⊓ y)))] := by
  tfae_have 1 ↔ 2 := orthomodular_iff_sup_inf_compl
  tfae_have 1 ↔ 3 := orthomodular_iff_inf_sup_compl
  tfae_have 1 ↔ 4 := orthomodular_iff_sup_or_inf_eq
  tfae_finish

end KalmbachCharacterization

/-! ### Variety closure of orthomodular lattices -/

/-- Binary direct products of orthomodular lattices are orthomodular lattices. -/
@[instance_reducible]
def complOrthomodularLatticeProd (L₁ L₂ : Type*)
    [ComplOrthomodularLattice L₁] [ComplOrthomodularLattice L₂] :
    ComplOrthomodularLattice (L₁ × L₂) where
  compl_compl x := Prod.ext (Ortholattice.compl_compl x.1) (Ortholattice.compl_compl x.2)
  compl_anti h := ⟨Ortholattice.compl_anti h.1, Ortholattice.compl_anti h.2⟩
  inf_compl_eq_bot x :=
    Prod.ext (Ortholattice.inf_compl_eq_bot x.1) (Ortholattice.inf_compl_eq_bot x.2)
  sup_compl_eq_top x :=
    Prod.ext (Ortholattice.sup_compl_eq_top x.1) (Ortholattice.sup_compl_eq_top x.2)
  orthomodular h :=
    Prod.ext (ComplOrthomodularLattice.orthomodular h.1)
      (ComplOrthomodularLattice.orthomodular h.2)

/-- Arbitrary indexed direct products of orthomodular lattices are orthomodular lattices. -/
@[instance_reducible]
def complOrthomodularLatticePi {ι : Type*} (L : ι → Type*)
    [∀ i, ComplOrthomodularLattice (L i)] :
    ComplOrthomodularLattice (∀ i, L i) where
  compl_compl x := funext fun i ↦ Ortholattice.compl_compl (x i)
  compl_anti h i := Ortholattice.compl_anti (h i)
  inf_compl_eq_bot x := funext fun i ↦ Ortholattice.inf_compl_eq_bot (x i)
  sup_compl_eq_top x := funext fun i ↦ Ortholattice.sup_compl_eq_top (x i)
  orthomodular h := funext fun i ↦ ComplOrthomodularLattice.orthomodular (h i)

/-- Surjective ortholattice homomorphic images of orthomodular lattices are orthomodular. -/
@[instance_reducible]
def complOrthomodularLatticeOfSurjective {L₁ L₂ : Type*}
    [ComplOrthomodularLattice L₁] [Ortholattice L₂] (f : L₁ → L₂) (hf : Function.Surjective f)
    (hsup : ∀ x y, f (x ⊔ y) = f x ⊔ f y) (hinf : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (hcompl : ∀ x, f xᶜ = (f x)ᶜ) (hbot : f ⊥ = ⊥) (htop : f ⊤ = ⊤) :
    ComplOrthomodularLattice L₂ where
  orthomodular {a b} hab := by
    have _ : f ⊥ = ⊥ ∧ f ⊤ = ⊤ := ⟨hbot, htop⟩
    rcases hf a with ⟨x, rfl⟩
    rcases hf b with ⟨y, rfl⟩
    have hom : x ⊔ y = x ⊔ ((x ⊔ y) ⊓ xᶜ) :=
      ComplOrthomodularLattice.orthomodular (le_sup_left : x ≤ x ⊔ y)
    calc f y
      _ = f x ⊔ f y := (sup_eq_right.mpr hab).symm
      _ = f (x ⊔ y) := (hsup x y).symm
      _ = f (x ⊔ ((x ⊔ y) ⊓ xᶜ)) := congrArg f hom
      _ = f x ⊔ ((f x ⊔ f y) ⊓ (f x)ᶜ) := by rw [hsup, hinf, hsup, hcompl]
      _ = f x ⊔ (f y ⊓ (f x)ᶜ) := by rw [sup_eq_right.mpr hab]

/-- Surjective bundled `OrtholatticeHom` images of orthomodular lattices are orthomodular. -/
@[instance_reducible]
def complOrthomodularLatticeOfOrtholatticeHomSurjective {L₁ L₂ : Type*}
    [ComplOrthomodularLattice L₁] [Ortholattice L₂] (f : L₁ →ₒ L₂) (hf : Function.Surjective f) :
    ComplOrthomodularLattice L₂ :=
  complOrthomodularLatticeOfSurjective f hf (map_sup f) (map_inf f)
    (OrtholatticeHom.map_compl f) (map_bot f) (map_top f)

/-- Every subortholattice of an orthomodular lattice is an orthomodular lattice. -/
@[instance_reducible]
def Subortholattice.toComplOrthomodularLattice {M : Type*} [ComplOrthomodularLattice M]
    (S : Subortholattice M) : ComplOrthomodularLattice S where
  orthomodular {x y} h :=
    Subtype.ext (ComplOrthomodularLattice.orthomodular (show (x : M) ≤ y from h))

/-! ### Monadic ortholattices and quantum monadic algebras -/

/-- Remark (`main.tex`, line 128): in any monadic ortholattice, `existsOp x = x` if and only if
`existsOp xᶜ = xᶜ`. -/
theorem existsOp_eq_self_iff_compl (A : Type*) [QuantumLogic.MonadicOrtholattice A] {x : A} :
    QuantumLogic.MonadicOrtholattice.existsOp x = x ↔
      QuantumLogic.MonadicOrtholattice.existsOp xᶜ = xᶜ :=
  QuantumLogic.MonadicOrtholattice.existsOp_eq_self_iff_compl

/-- Remark (`main.tex`, line 128): the quantifier-closed elements `{x : A | existsOp x = x}` of a
monadic ortholattice form a `Subortholattice A`. -/
def monadicClosedSubortholattice (A : Type*) [QuantumLogic.MonadicOrtholattice A] :
    Subortholattice A :=
  QuantumLogic.MonadicOrtholattice.closedSubortholattice A

/-! ### Cylindric ortholattices and quantum cylindric algebras -/

/-- An *`I`-dimensional diagonal-free cylindric ortholattice* is an ortholattice `A` equipped with
an `I`-indexed family of pairwise commuting quantifiers `cylOp : I → A → A`. -/
class DiagFreeCylindricOrtholattice (I A : Type*) extends Ortholattice A where
  /-- Coordinate existential quantifier `∃_i : A → A`. -/
  cylOp : I → A → A
  /-- Normalization at bottom: `cylOp i ⊥ = ⊥`. -/
  cylOp_bot (i : I) : cylOp i ⊥ = ⊥
  /-- Extensiveness: `a ≤ cylOp i a`. -/
  le_cylOp (i : I) (a : A) : a ≤ cylOp i a
  /-- Finite additivity: `cylOp i (a ⊔ b) = cylOp i a ⊔ cylOp i b`. -/
  cylOp_sup (i : I) (a b : A) : cylOp i (a ⊔ b) = cylOp i a ⊔ cylOp i b
  /-- Idempotence: `cylOp i (cylOp i a) = cylOp i a`. -/
  cylOp_idem (i : I) (a : A) : cylOp i (cylOp i a) = cylOp i a
  /-- Complement stability: `cylOp i (cylOp i a)ᶜ = (cylOp i a)ᶜ`. -/
  cylOp_compl_cylOp (i : I) (a : A) : cylOp i (cylOp i a)ᶜ = (cylOp i a)ᶜ
  /-- Pairwise commutation of coordinate quantifiers: `cylOp i (cylOp k a) = cylOp k (cylOp i a)`.
  -/
  cylOp_comm (i k : I) (a : A) : cylOp i (cylOp k a) = cylOp k (cylOp i a)

export DiagFreeCylindricOrtholattice
  (cylOp cylOp_bot le_cylOp cylOp_sup cylOp_idem cylOp_compl_cylOp cylOp_comm)

scoped[Papers.arxiv_2511_16968] attribute [simp, grind =]
  cylOp_bot cylOp_sup cylOp_idem cylOp_compl_cylOp

/-- Extensionality for `DiagFreeCylindricOrtholattice` structures on fixed `(I, A)`. -/
@[ext] theorem DiagFreeCylindricOrtholattice.ext {I A : Type*}
    {c₁ c₂ : DiagFreeCylindricOrtholattice I A}
    (h_orth : c₁.toOrtholattice = c₂.toOrtholattice)
    (h_cyl : ∀ (i : I) (a : A),
      @DiagFreeCylindricOrtholattice.cylOp I A c₁ i a =
        @DiagFreeCylindricOrtholattice.cylOp I A c₂ i a) :
    c₁ = c₂ := by
  cases c₁
  cases c₂
  cases h_orth
  congr
  exact funext fun i ↦ funext (h_cyl i)

/-- The `i`-th coordinate `MonadicOrtholattice` reduct of a `DiagFreeCylindricOrtholattice`. -/
@[instance_reducible]
def DiagFreeCylindricOrtholattice.toMonadicOrtholattice {I A : Type*}
    [DiagFreeCylindricOrtholattice I A] (i : I) : QuantumLogic.MonadicOrtholattice A where
  existsOp := cylOp i
  existsOp_bot := cylOp_bot i
  le_existsOp := le_cylOp i
  existsOp_sup := cylOp_sup i
  existsOp_idem := cylOp_idem i
  existsOp_compl_existsOp := cylOp_compl_cylOp i

section DiagFreeCylindricOrtholatticeCalculus

variable {I A : Type*} [DiagFreeCylindricOrtholattice I A]

/-- Monotonicity of `cylOp i` in any diagonal-free cylindric ortholattice. -/
theorem cylOp_mono (i : I) : Monotone (cylOp i : A → A) :=
  @QuantumLogic.MonadicOrtholattice.existsOp_mono A
    (DiagFreeCylindricOrtholattice.toMonadicOrtholattice i)

/-- `cylOp i ⊤ = ⊤` in any diagonal-free cylindric ortholattice. -/
@[scoped simp] theorem cylOp_top (i : I) : cylOp i (⊤ : A) = ⊤ :=
  @QuantumLogic.MonadicOrtholattice.existsOp_top A
    (DiagFreeCylindricOrtholattice.toMonadicOrtholattice i)

/-- Complement invariance of `cylOp i`-closed elements. -/
theorem cylOp_eq_self_iff_compl {i : I} {a : A} : cylOp i a = a ↔ cylOp i aᶜ = aᶜ :=
  @QuantumLogic.MonadicOrtholattice.existsOp_eq_self_iff_compl A
    (DiagFreeCylindricOrtholattice.toMonadicOrtholattice i) a

end DiagFreeCylindricOrtholatticeCalculus

/-- An *`I`-dimensional diagonal-free quantum cylindric algebra* is a diagonal-free cylindric
ortholattice whose underlying ortholattice is orthomodular. -/
class DiagFreeQuantumCylindricAlgebra (I A : Type*) extends
    ComplOrthomodularLattice A, DiagFreeCylindricOrtholattice I A

/-- Extensionality for `DiagFreeQuantumCylindricAlgebra` structures on fixed `(I, A)`. -/
@[ext] theorem DiagFreeQuantumCylindricAlgebra.ext {I A : Type*}
    {q₁ q₂ : DiagFreeQuantumCylindricAlgebra I A}
    (h_orth : q₁.toOrtholattice = q₂.toOrtholattice)
    (h_cyl : ∀ (i : I) (a : A),
      @DiagFreeCylindricOrtholattice.cylOp I A q₁.toDiagFreeCylindricOrtholattice i a =
        @DiagFreeCylindricOrtholattice.cylOp I A q₂.toDiagFreeCylindricOrtholattice i a) :
    q₁ = q₂ := by
  cases q₁
  cases q₂
  rename_i om₁ _ _ _ _ _ _ _ om₂ _ _ _ _ _ _ _
  have hom : om₁ = om₂ := by
    cases om₁
    cases om₂
    cases h_orth
    rfl
  cases hom
  congr
  exact funext fun i ↦ funext (h_cyl i)

/-- The `i`-th coordinate `QuantumMonadicAlgebra` reduct of a
`DiagFreeQuantumCylindricAlgebra`. -/
@[instance_reducible]
def DiagFreeQuantumCylindricAlgebra.toQuantumMonadicAlgebra (I A : Type*)
    [DiagFreeQuantumCylindricAlgebra I A] (i : I) : QuantumLogic.QuantumMonadicAlgebra A where
  __ := (inferInstance : ComplOrthomodularLattice A)
  __ := DiagFreeCylindricOrtholattice.toMonadicOrtholattice i

/-- An *`I`-dimensional cylindric ortholattice* expands a `DiagFreeCylindricOrtholattice` by
diagonal elements `diag : I → I → A` satisfying symmetry, self-diagonal universality, and
off-diagonal cylindric transitivity. -/
class CylindricOrtholattice (I A : Type*) extends DiagFreeCylindricOrtholattice I A where
  /-- Diagonal element `δ_{i,k} : A`. -/
  diag : I → I → A
  /-- Symmetry of diagonal elements: `diag i k = diag k i`. -/
  diag_symm (i k : I) : diag i k = diag k i
  /-- Self-diagonal identity: `diag i i = ⊤`. -/
  diag_self (i : I) : diag i i = ⊤
  /-- Off-diagonal cylindric transitivity: `cylOp k (diag i k ⊓ diag k l) = diag i l` for
  `i ≠ k` and `l ≠ k`. -/
  cylOp_diag_inf_diag {i k l : I} (hik : i ≠ k) (hlk : l ≠ k) :
    cylOp k (diag i k ⊓ diag k l) = diag i l

export CylindricOrtholattice (diag diag_symm diag_self cylOp_diag_inf_diag)

scoped[Papers.arxiv_2511_16968] attribute [simp, grind =] diag_self

/-- Extensionality for `CylindricOrtholattice` structures on fixed `(I, A)`. -/
@[ext] theorem CylindricOrtholattice.ext {I A : Type*}
    {c₁ c₂ : CylindricOrtholattice I A}
    (h_orth : c₁.toOrtholattice = c₂.toOrtholattice)
    (h_cyl : ∀ (i : I) (a : A),
      @DiagFreeCylindricOrtholattice.cylOp I A c₁.toDiagFreeCylindricOrtholattice i a =
        @DiagFreeCylindricOrtholattice.cylOp I A c₂.toDiagFreeCylindricOrtholattice i a)
    (h_diag : ∀ i k : I,
      @CylindricOrtholattice.diag I A c₁ i k = @CylindricOrtholattice.diag I A c₂ i k) :
    c₁ = c₂ := by
  cases c₁
  cases c₂
  rename_i df₁ _ _ _ _ df₂ _ _ _ _
  have hdf : df₁ = df₂ := DiagFreeCylindricOrtholattice.ext h_orth h_cyl
  cases hdf
  congr
  exact funext fun i ↦ funext (h_diag i)

/-- An *`I`-dimensional quantum cylindric algebra* is an `I`-dimensional cylindric ortholattice
whose underlying ortholattice is orthomodular. -/
class QuantumCylindricAlgebra (I A : Type*) extends
    ComplOrthomodularLattice A, CylindricOrtholattice I A

/-- Extensionality for `QuantumCylindricAlgebra` structures on fixed `(I, A)`. -/
@[ext] theorem QuantumCylindricAlgebra.ext {I A : Type*}
    {q₁ q₂ : QuantumCylindricAlgebra I A}
    (h_orth : q₁.toOrtholattice = q₂.toOrtholattice)
    (h_cyl : ∀ (i : I) (a : A),
      @DiagFreeCylindricOrtholattice.cylOp I A q₁.toDiagFreeCylindricOrtholattice i a =
        @DiagFreeCylindricOrtholattice.cylOp I A q₂.toDiagFreeCylindricOrtholattice i a)
    (h_diag : ∀ i k : I,
      @CylindricOrtholattice.diag I A q₁.toCylindricOrtholattice i k =
        @CylindricOrtholattice.diag I A q₂.toCylindricOrtholattice i k) :
    q₁ = q₂ := by
  cases q₁
  cases q₂
  rename_i om₁ _ _ _ _ _ _ _ _ _ _ _ om₂ _ _ _ _ _ _ _ _ _ _ _
  have hom : om₁ = om₂ := by
    cases om₁
    cases om₂
    cases h_orth
    rfl
  cases hom
  congr
  · exact funext fun i ↦ funext (h_cyl i)
  · exact funext fun i ↦ funext (h_diag i)

/-- Every `I`-dimensional cylindric Boolean algebra `CylindricBooleanAlgebra I B` is an
`I`-dimensional quantum cylindric algebra, with `existsOp_compl_existsOp` derived from Halmos's
quasi-multiplicativity law `existsOp_inf_existsOp` in a Boolean algebra. -/
@[instance_reducible]
def CylindricBooleanAlgebra.toQuantumCylindricAlgebra (I B : Type*)
    [CylindricBooleanAlgebra I B] : QuantumCylindricAlgebra I B where
  __ := BooleanAlgebra.toComplOrthomodularLattice
  cylOp := DiagFreeCylindricBooleanAlgebra.cylOp
  cylOp_bot := DiagFreeCylindricBooleanAlgebra.cylOp_bot
  le_cylOp := DiagFreeCylindricBooleanAlgebra.le_cylOp
  cylOp_sup i a b :=
    @_root_.existsOp_sup B (DiagFreeCylindricBooleanAlgebra.monadicBooleanAlgebra i) a b
  cylOp_idem i a :=
    @_root_.existsOp_idem B (DiagFreeCylindricBooleanAlgebra.monadicBooleanAlgebra i) a
  cylOp_compl_cylOp i a :=
    @_root_.existsOp_compl B (DiagFreeCylindricBooleanAlgebra.monadicBooleanAlgebra i) a
  cylOp_comm := DiagFreeCylindricBooleanAlgebra.cylOp_comm
  diag := CylindricBooleanAlgebra.diag
  diag_symm := CylindricBooleanAlgebra.diag_symm
  diag_self := CylindricBooleanAlgebra.diag_self
  cylOp_diag_inf_diag := CylindricBooleanAlgebra.cylOp_diag_inf_diag

end Papers.arxiv_2511_16968
