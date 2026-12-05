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

public import PaperLib.Logic.QuantumAlgebra.QuasiImplication
public import Papers.arxiv_2511_16968.QuantumCylindric
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.Tactic.ScopedNS

/-!
# Cylindric Quasi-Implication Algebras and Category Isomorphism `QCA ≅ CQIA`

This module formalizes Section 3 ("Cylindric quasi-implication algebras") of Joseph McDonald,
*"Cylindric quasi-implication algebras"* (`arXiv:2511.16968`), under standard Lean axioms.

## Main declarations

- `MonadicQuasiImplicationAlgebra`, `MonadicQuasiImplicationAlgebra.ext`, `diaOp_sup`,
  `diaOp_mono`, `diaOp_idem`: monadic quasi-implication algebras, additivity, monotonicity, and
  idempotence of the modal possibility operator `◇`.
- `CylindricQuasiImplicationAlgebra`, `CylindricQuasiImplicationAlgebra.ext`,
  `CylindricQuasiImplicationAlgebra.toMonadicQuasiImplicationAlgebra`, `cylDia_sup`,
  `cylDia_mono`, `cylDia_idem`, `cylDia_one`: `I`-dimensional cylindric quasi-implication algebras
  and their coordinate monadic reducts.
- `useful_lemma`, `QuantumCylindricAlgebra.toCylindricQuasiImplicationAlgebra`,
  `CylindricQuasiImplicationAlgebra.toQuantumCylindricAlgebra`,
  `QuantumCylindricAlgebra.toCylindricQuasiImplicationAlgebra_toQuantumCylindricAlgebra`,
  `CylindricQuasiImplicationAlgebra.toQuantumCylindricAlgebra_toCylindricQuasiImplicationAlgebra`:
  Sasaki-hook meet recovery and exact mutual inverse conversions between quantum cylindric
  algebras and cylindric quasi-implication algebras.
- `QuantumCylindricHom`, `CylindricQuasiImplicationHom`,
  `QuantumCylindricHom.toCylindricQuasiImplicationHom`,
  `CylindricQuasiImplicationHom.toQuantumCylindricHom`, `QCACat`, `CQIACat`, `qcaToCqiaFunctor`,
  `cqiaToQcaFunctor`, `qcaToCqiaFunctor_comp_cqiaToQcaFunctor`,
  `cqiaToQcaFunctor_comp_qcaToCqiaFunctor`, `qcaEquivCqia`, `qcaIsoCqia`: homomorphisms,
  categories `QCA` and `CQIA`, strict inverse functors, and the category isomorphism `QCA ≅ CQIA`.

## Source correspondence

Corresponds to Section 3 of `main.tex`:

- `\label{quasi-implication algebra}` through `\label{meets}`: reuses `QuasiImplicationAlgebra`
  and `BoundedQuasiImplicationAlgebra` from `PaperLib.Logic.QuantumAlgebra.QuasiImplication`.
- `\label{def of mqia}`: `MonadicQuasiImplicationAlgebra`, `MonadicQuasiImplicationAlgebra.ext`.
- `\label{idempotent}`: `qImp_qImp_compl_self_eq_qSup`, `diaOp_sup`, `diaOp_mono`, `diaOp_idem`.
- `\label{I-dimensional cylindric quasi-implication algebra}`: `CylindricQuasiImplicationAlgebra`,
  `CylindricQuasiImplicationAlgebra.ext`,
  `CylindricQuasiImplicationAlgebra.toMonadicQuasiImplicationAlgebra`, `cylDia_sup`,
  `cylDia_mono`, `cylDia_idem`, `cylDia_one`.
- `\label{useful lemma}`: `useful_lemma`.
- `\label{alg to imp}`: `QuantumCylindricAlgebra.toCylindricQuasiImplicationAlgebra`.
- `\label{imp to alg}`: `CylindricQuasiImplicationAlgebra.toQuantumCylindricAlgebra`.
- `\label{alg homo}`: `QuantumCylindricHom`.
- `\label{imp homo}`: `CylindricQuasiImplicationHom`.
- `\label{homo lemma1}`: `QuantumCylindricHom.toCylindricQuasiImplicationHom`.
- `\label{homo lemma2}`: `CylindricQuasiImplicationHom.toQuantumCylindricHom`.
- Category isomorphism `QCA ≅ CQIA` (`main.tex`, lines 321–326):
  `QuantumCylindricAlgebra.toCylindricQuasiImplicationAlgebra_toQuantumCylindricAlgebra`,
  `CylindricQuasiImplicationAlgebra.toQuantumCylindricAlgebra_toCylindricQuasiImplicationAlgebra`,
  `QCACat`, `CQIACat`, `qcaToCqiaFunctor`, `cqiaToQcaFunctor`,
  `qcaToCqiaFunctor_comp_cqiaToQcaFunctor`, `cqiaToQcaFunctor_comp_qcaToCqiaFunctor`,
  `qcaEquivCqia`, `qcaIsoCqia`.
-/

@[expose] public section

namespace Papers.arxiv_2511_16968

open QuasiImplicationAlgebra BoundedQuasiImplicationAlgebra
open scoped Papers.arxiv_2511_16968

/-! ### Monadic quasi-implication algebras -/

/-- A *monadic quasi-implication algebra* is a bounded quasi-implication algebra `A` equipped with
a unary modal possibility operator `diaOp : A → A` (`◇`) satisfying closure, extensiveness,
complement stability of closed images, normalization at `0`, and join preservation in implicational
form. -/
class MonadicQuasiImplicationAlgebra (A : Type*) extends BoundedQuasiImplicationAlgebra A where
  /-- Modal possibility operator `◇ : A → A`. -/
  diaOp : A → A
  /-- Closure law: `◇◇x · ◇x = 1`. -/
  qImp_diaOp_diaOp (x : A) : qImp (diaOp (diaOp x)) (diaOp x) = 1
  /-- Extensiveness law: `x · ◇x = 1`. -/
  qImp_self_diaOp (x : A) : qImp x (diaOp x) = 1
  /-- Complement stability of modal images: `◇(◇x · 0) = ◇x · 0`. -/
  diaOp_compl_diaOp (x : A) : diaOp (qImp (diaOp x) 0) = qImp (diaOp x) 0
  /-- Normalization at zero: `◇0 = 0`. -/
  diaOp_zero : diaOp 0 = 0
  /-- Implicational join-preservation law:
  `◇(((x · 0) · (y · 0)) · x) = ((◇x · 0) · (◇y · 0)) · ◇x`. -/
  diaOp_sup_formula (x y : A) :
    diaOp (qImp (qImp (qImp x 0) (qImp y 0)) x) =
      qImp (qImp (qImp (diaOp x) 0) (qImp (diaOp y) 0)) (diaOp x)

export MonadicQuasiImplicationAlgebra
  (diaOp qImp_diaOp_diaOp qImp_self_diaOp diaOp_compl_diaOp diaOp_zero diaOp_sup_formula)

scoped[Papers.arxiv_2511_16968] attribute [simp, grind =]
  qImp_self_diaOp diaOp_compl_diaOp diaOp_zero

/-- Extensionality for `MonadicQuasiImplicationAlgebra` structures on a fixed carrier `A`. -/
@[ext] theorem MonadicQuasiImplicationAlgebra.ext {A : Type*}
    {m₁ m₂ : MonadicQuasiImplicationAlgebra A}
    (h_bqia : m₁.toBoundedQuasiImplicationAlgebra = m₂.toBoundedQuasiImplicationAlgebra)
    (h_dia : ∀ x : A, @diaOp A m₁ x = @diaOp A m₂ x) :
    m₁ = m₂ := by
  cases m₁
  cases m₂
  cases h_bqia
  congr
  exact funext h_dia

private theorem qImp_eq_sasakiHook {A : Type*} [BoundedQuasiImplicationAlgebra A] (x y : A) :
    qImp x y =
      @Ortholattice.sasakiHook A
        (BoundedQuasiImplicationAlgebra.toComplOrthomodularLattice A).toOrtholattice x y := by
  have h := congrArg
    (fun inst ↦ @qImp A inst.toQuasiImplicationAlgebra x y)
    (BoundedQuasiImplicationAlgebra.toComplOrthomodularLattice_toBoundedQuasiImplicationAlgebra A)
  exact h.symm

private theorem sasakiHook_sasakiHook_compl_self_eq_sup
    {L : Type*} [ComplOrthomodularLattice L] (x y : L) :
    Ortholattice.sasakiHook (Ortholattice.sasakiHook xᶜ yᶜ) x = x ⊔ y := by
  simp only [Ortholattice.sasakiHook_def, Ortholattice.compl_compl]
  have h1 : x ≤ x ⊔ (xᶜ ⊓ yᶜ) := le_sup_left
  rw [inf_eq_right.mpr h1, Ortholattice.compl_sup,
    Ortholattice.compl_inf, Ortholattice.compl_compl, Ortholattice.compl_compl,
    sup_comm, inf_comm]
  exact (ComplOrthomodularLattice.orthomodular (le_sup_left : x ≤ x ⊔ y)).symm

/-- In any bounded quasi-implication algebra, `((x · 0) · (y · 0)) · x` equals the derived join
`qSup x y`. -/
theorem qImp_qImp_compl_self_eq_qSup {A : Type*} [BoundedQuasiImplicationAlgebra A] (x y : A) :
    qImp (qImp (qImp x 0) (qImp y 0)) x = qSup x y := by
  let L := BoundedQuasiImplicationAlgebra.toComplOrthomodularLattice A
  have hx0 : qImp x 0 = L.toCompl.compl x := rfl
  have hy0 : qImp y 0 = L.toCompl.compl y := rfl
  rw [hx0, hy0, qImp_eq_sasakiHook, qImp_eq_sasakiHook, ← toComplOrthomodularLattice_sup A x y]
  exact @sasakiHook_sasakiHook_compl_self_eq_sup A L x y

section MonadicQuasiImplicationCalculus

variable {A : Type*} [MonadicQuasiImplicationAlgebra A]

variable (A) in
/-- Finite additivity `◇(qSup x y) = qSup (◇x) (◇y)` in any monadic quasi-implication algebra. -/
theorem diaOp_sup (x y : A) : diaOp (qSup x y) = qSup (diaOp x) (diaOp y) := by
  rw [← qImp_qImp_compl_self_eq_qSup x y, ← qImp_qImp_compl_self_eq_qSup (diaOp x) (diaOp y)]
  exact diaOp_sup_formula x y

variable (A) in
/-- Monotonicity of `diaOp` with respect to the implicational order:
`x · y = 1 → ◇x · ◇y = 1`. -/
theorem diaOp_mono {x y : A} (h : qImp x y = 1) : qImp (diaOp x) (diaOp y) = 1 := by
  have hsup : qSup x y = y :=
    qLe_antisymm
      (qLe_iff_qImp_eq_one.mpr (qSup_le_of_qImp h (qImp_self y)))
      (qLe_iff_qImp_eq_one.mpr (qLe_qSup_right x y))
  have hd : diaOp y = qSup (diaOp x) (diaOp y) :=
    (congrArg diaOp hsup.symm).trans (diaOp_sup A x y)
  rw [hd]
  exact qLe_qSup_left (diaOp x) (diaOp y)

variable (A) in
/-- Idempotence `◇◇x = ◇x` in any monadic quasi-implication algebra. -/
@[simp, grind =] theorem diaOp_idem (x : A) : diaOp (diaOp x) = diaOp x :=
  qLe_antisymm
    (qLe_iff_qImp_eq_one.mpr (qImp_diaOp_diaOp x))
    (qLe_iff_qImp_eq_one.mpr (qImp_self_diaOp (diaOp x)))

end MonadicQuasiImplicationCalculus

/-! ### Cylindric quasi-implication algebras -/

/-- An *`I`-dimensional cylindric quasi-implication algebra* is a bounded quasi-implication
algebra `A` equipped with pairwise commuting modal cylindrification operators `cylDia : I → A → A`
and diagonal constants `diagQ : I → I → A` satisfying the implicational cylindric axioms. -/
class CylindricQuasiImplicationAlgebra (I A : Type*) extends BoundedQuasiImplicationAlgebra A where
  /-- Coordinate modal possibility operator `◇_i : A → A`. -/
  cylDia : I → A → A
  /-- Diagonal constant `d_{i,k} : A`. -/
  diagQ : I → I → A
  /-- Closure law: `◇_i ◇_i x · ◇_i x = 1`. -/
  qImp_cylDia_cylDia (i : I) (x : A) : qImp (cylDia i (cylDia i x)) (cylDia i x) = 1
  /-- Extensiveness law: `x · ◇_i x = 1`. -/
  qImp_self_cylDia (i : I) (x : A) : qImp x (cylDia i x) = 1
  /-- Complement stability: `◇_i(◇_i x · 0) = ◇_i x · 0`. -/
  cylDia_compl_cylDia (i : I) (x : A) : cylDia i (qImp (cylDia i x) 0) = qImp (cylDia i x) 0
  /-- Normalization at zero: `◇_i 0 = 0`. -/
  cylDia_zero (i : I) : cylDia i 0 = 0
  /-- Implicational join-preservation law for `◇_i`. -/
  cylDia_sup_formula (i : I) (x y : A) :
    cylDia i (qImp (qImp (qImp x 0) (qImp y 0)) x) =
      qImp (qImp (qImp (cylDia i x) 0) (qImp (cylDia i y) 0)) (cylDia i x)
  /-- Pairwise commutation of coordinate modal operators: `◇_i ◇_k x = ◇_k ◇_i x`. -/
  cylDia_comm (i k : I) (x : A) : cylDia i (cylDia k x) = cylDia k (cylDia i x)
  /-- Symmetry of diagonal elements: `d_{i,k} = d_{k,i}`. -/
  diagQ_symm (i k : I) : diagQ i k = diagQ k i
  /-- Self-diagonal identity: `d_{i,i} = 1`. -/
  diagQ_self (i : I) : diagQ i i = 1
  /-- Off-diagonal cylindric transitivity:
  `◇_k(((d_{i,k} · d_{k,l}) · (d_{i,k} · 0)) · 0) = d_{i,l}` for `i ≠ k` and `l ≠ k`. -/
  cylDia_diagQ_inf {i k l : I} (hik : i ≠ k) (hlk : l ≠ k) :
    cylDia k (qImp (qImp (qImp (diagQ i k) (diagQ k l)) (qImp (diagQ i k) 0)) 0) = diagQ i l

export CylindricQuasiImplicationAlgebra
  (cylDia diagQ qImp_cylDia_cylDia qImp_self_cylDia cylDia_compl_cylDia cylDia_zero
    cylDia_sup_formula cylDia_comm diagQ_symm diagQ_self cylDia_diagQ_inf)

scoped[Papers.arxiv_2511_16968] attribute [simp, grind =] qImp_self_cylDia cylDia_compl_cylDia
  cylDia_zero diagQ_self

/-- Extensionality for `CylindricQuasiImplicationAlgebra` structures on fixed `(I, A)`. -/
@[ext] theorem CylindricQuasiImplicationAlgebra.ext {I A : Type*}
    {c₁ c₂ : CylindricQuasiImplicationAlgebra I A}
    (h_bqia : c₁.toBoundedQuasiImplicationAlgebra = c₂.toBoundedQuasiImplicationAlgebra)
    (h_cyl : ∀ (i : I) (x : A), @cylDia I A c₁ i x = @cylDia I A c₂ i x)
    (h_diag : ∀ i k : I, @diagQ I A c₁ i k = @diagQ I A c₂ i k) :
    c₁ = c₂ := by
  cases c₁
  cases c₂
  cases h_bqia
  congr
  · exact funext fun i ↦ funext (h_cyl i)
  · exact funext fun i ↦ funext (h_diag i)

/-- The `i`-th coordinate `MonadicQuasiImplicationAlgebra` reduct of a
`CylindricQuasiImplicationAlgebra`. -/
@[instance_reducible]
def CylindricQuasiImplicationAlgebra.toMonadicQuasiImplicationAlgebra
    {I A : Type*} [CylindricQuasiImplicationAlgebra I A] (i : I) :
    MonadicQuasiImplicationAlgebra A where
  diaOp := cylDia i
  qImp_diaOp_diaOp := qImp_cylDia_cylDia i
  qImp_self_diaOp := qImp_self_cylDia i
  diaOp_compl_diaOp := cylDia_compl_cylDia i
  diaOp_zero := cylDia_zero i
  diaOp_sup_formula := cylDia_sup_formula i

section CylindricQuasiImplicationCalculus

variable {I A : Type*} [CylindricQuasiImplicationAlgebra I A]

/-- Finite additivity of `cylDia i` in any cylindric quasi-implication algebra. -/
theorem cylDia_sup (i : I) (x y : A) : cylDia i (qSup x y) = qSup (cylDia i x) (cylDia i y) :=
  @diaOp_sup A (CylindricQuasiImplicationAlgebra.toMonadicQuasiImplicationAlgebra i) x y

/-- Monotonicity of `cylDia i` with respect to the implicational order. -/
theorem cylDia_mono (i : I) {x y : A} (h : qImp x y = 1) :
    qImp (cylDia i x) (cylDia i y) = 1 :=
  @diaOp_mono A (CylindricQuasiImplicationAlgebra.toMonadicQuasiImplicationAlgebra i) x y h

/-- Idempotence `◇_i ◇_i x = ◇_i x` in any cylindric quasi-implication algebra. -/
@[simp, grind =] theorem cylDia_idem (i : I) (x : A) : cylDia i (cylDia i x) = cylDia i x :=
  @diaOp_idem A (CylindricQuasiImplicationAlgebra.toMonadicQuasiImplicationAlgebra i) x

/-- Preservation of `1` by `cylDia i`: `◇_i 1 = 1`. -/
@[simp, grind =] theorem cylDia_one (i : I) : cylDia i (1 : A) = 1 :=
  qLe_antisymm
    (qLe_iff_qImp_eq_one.mpr (qImp_one (cylDia i 1)))
    (qLe_iff_qImp_eq_one.mpr (qImp_self_cylDia i 1))

end CylindricQuasiImplicationCalculus

/-! ### Mutual conversions between `QCA` and `CQIA` -/

/-- Sasaki-hook recovery of binary meets in any orthomodular lattice:
`((x →_S y) →_S xᶜ)ᶜ = x ⊓ y`. -/
theorem useful_lemma {A : Type*} [ComplOrthomodularLattice A] (x y : A) :
    (Ortholattice.sasakiHook (Ortholattice.sasakiHook x y) xᶜ)ᶜ = x ⊓ y :=
  ComplOrthomodularLattice.sasakiHook_sasakiHook_compl_compl x y

/-- Every `I`-dimensional quantum cylindric algebra induces an `I`-dimensional cylindric
quasi-implication algebra via the Sasaki hook `x · y = xᶜ ⊔ (x ⊓ y)`. -/
@[instance_reducible]
def QuantumCylindricAlgebra.toCylindricQuasiImplicationAlgebra
    (I A : Type*) [QuantumCylindricAlgebra I A] :
    CylindricQuasiImplicationAlgebra I A where
  __ := ComplOrthomodularLattice.toBoundedQuasiImplicationAlgebra A
  cylDia := cylOp
  diagQ := diag
  qImp_cylDia_cylDia i x := by
    change Ortholattice.sasakiHook (cylOp i (cylOp i x)) (cylOp i x) = ⊤
    rw [cylOp_idem, Ortholattice.sasakiHook_self]
  qImp_self_cylDia i x := by
    change Ortholattice.sasakiHook x (cylOp i x) = ⊤
    rw [Ortholattice.sasakiHook_def, inf_eq_left.mpr (le_cylOp i x), Ortholattice.compl_sup_eq_top]
  cylDia_compl_cylDia i x := by
    change cylOp i (Ortholattice.sasakiHook (cylOp i x) ⊥) =
      Ortholattice.sasakiHook (cylOp i x) ⊥
    rw [Ortholattice.sasakiHook_bot, cylOp_compl_cylOp]
  cylDia_zero := cylOp_bot
  cylDia_sup_formula i x y := by
    change cylOp i (Ortholattice.sasakiHook
        (Ortholattice.sasakiHook (Ortholattice.sasakiHook x ⊥) (Ortholattice.sasakiHook y ⊥)) x) =
      Ortholattice.sasakiHook
        (Ortholattice.sasakiHook
          (Ortholattice.sasakiHook (cylOp i x) ⊥) (Ortholattice.sasakiHook (cylOp i y) ⊥))
        (cylOp i x)
    rw [Ortholattice.sasakiHook_bot, Ortholattice.sasakiHook_bot, Ortholattice.sasakiHook_bot,
      Ortholattice.sasakiHook_bot, sasakiHook_sasakiHook_compl_self_eq_sup,
      sasakiHook_sasakiHook_compl_self_eq_sup, cylOp_sup]
  cylDia_comm := cylOp_comm
  diagQ_symm := diag_symm
  diagQ_self := diag_self
  cylDia_diagQ_inf {i k l} hik hlk := by
    change cylOp k (Ortholattice.sasakiHook
      (Ortholattice.sasakiHook
        (Ortholattice.sasakiHook (diag i k) (diag k l))
        (Ortholattice.sasakiHook (diag i k) ⊥)) ⊥) = diag i l
    rw [Ortholattice.sasakiHook_bot, Ortholattice.sasakiHook_bot, useful_lemma]
    exact cylOp_diag_inf_diag hik hlk

/-- Every `I`-dimensional cylindric quasi-implication algebra induces an `I`-dimensional quantum
cylindric algebra on its underlying orthomodular lattice. -/
@[instance_reducible]
def CylindricQuasiImplicationAlgebra.toQuantumCylindricAlgebra
    (I A : Type*) [CylindricQuasiImplicationAlgebra I A] :
    QuantumCylindricAlgebra I A where
  __ := BoundedQuasiImplicationAlgebra.toComplOrthomodularLattice A
  cylOp := cylDia
  cylOp_bot := cylDia_zero
  le_cylOp := qImp_self_cylDia
  cylOp_sup := cylDia_sup
  cylOp_idem := cylDia_idem
  cylOp_compl_cylOp := cylDia_compl_cylDia
  cylOp_comm := cylDia_comm
  diag := diagQ
  diag_symm := diagQ_symm
  diag_self := diagQ_self
  cylOp_diag_inf_diag {i k l} hik hlk := by
    change cylDia k
      ((BoundedQuasiImplicationAlgebra.toComplOrthomodularLattice A).toMin.min
        (diagQ i k) (diagQ k l)) = diagQ i l
    rw [BoundedQuasiImplicationAlgebra.inf_eq_qImp_qImp_zero]
    exact cylDia_diagQ_inf hik hlk

/-- Exact round-trip theorem: converting a `QuantumCylindricAlgebra` to a
`CylindricQuasiImplicationAlgebra` and back recovers the original `QuantumCylindricAlgebra`. -/
theorem QuantumCylindricAlgebra.toCylindricQuasiImplicationAlgebra_toQuantumCylindricAlgebra
    (I A : Type*) [inst : QuantumCylindricAlgebra I A] :
    @CylindricQuasiImplicationAlgebra.toQuantumCylindricAlgebra I A
      (QuantumCylindricAlgebra.toCylindricQuasiImplicationAlgebra I A) = inst := by
  apply QuantumCylindricAlgebra.ext
  · exact congrArg (@ComplOrthomodularLattice.toOrtholattice A)
      (ComplOrthomodularLattice.toBoundedQuasiImplicationAlgebra_toComplOrthomodularLattice A)
  · intro _ _; rfl
  · intro _ _; rfl

/-- Exact round-trip theorem: converting a `CylindricQuasiImplicationAlgebra` to a
`QuantumCylindricAlgebra` and back recovers the original `CylindricQuasiImplicationAlgebra`. -/
theorem
    CylindricQuasiImplicationAlgebra.toQuantumCylindricAlgebra_toCylindricQuasiImplicationAlgebra
    (I A : Type*) [inst : CylindricQuasiImplicationAlgebra I A] :
    @QuantumCylindricAlgebra.toCylindricQuasiImplicationAlgebra I A
      (CylindricQuasiImplicationAlgebra.toQuantumCylindricAlgebra I A) = inst := by
  apply CylindricQuasiImplicationAlgebra.ext
  · exact
      BoundedQuasiImplicationAlgebra.toComplOrthomodularLattice_toBoundedQuasiImplicationAlgebra A
  · intro _ _; rfl
  · intro _ _; rfl

/-! ### Homomorphisms and category isomorphism `QCA ≅ CQIA` -/

/-- A homomorphism of `I`-dimensional quantum cylindric algebras preserves `⊓`, `⊔`, `(·)ᶜ`, `⊥`,
`⊤`, `cylOp i`, and `diag i k`. -/
structure QuantumCylindricHom (I A A' : Type*)
    [QuantumCylindricAlgebra I A] [QuantumCylindricAlgebra I A'] where
  /-- Underlying function `A → A'`. -/
  toFun : A → A'
  /-- Preservation of binary meets. -/
  map_inf' (x y : A) : toFun (x ⊓ y) = toFun x ⊓ toFun y
  /-- Preservation of binary joins. -/
  map_sup' (x y : A) : toFun (x ⊔ y) = toFun x ⊔ toFun y
  /-- Preservation of orthocomplementation. -/
  map_compl' (x : A) : toFun xᶜ = (toFun x)ᶜ
  /-- Preservation of bottom. -/
  map_bot' : toFun ⊥ = ⊥
  /-- Preservation of top. -/
  map_top' : toFun ⊤ = ⊤
  /-- Preservation of coordinate quantifiers. -/
  map_cylOp' (i : I) (x : A) : toFun (cylOp i x) = cylOp i (toFun x)
  /-- Preservation of diagonal constants. -/
  map_diag' (i k : I) : toFun (diag i k) = diag i k

namespace QuantumCylindricHom

section Basic

variable {I A A' : Type*} [QuantumCylindricAlgebra I A] [QuantumCylindricAlgebra I A']

instance instFunLike : FunLike (QuantumCylindricHom I A A') A A' where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Extensionality for `QuantumCylindricHom`. -/
@[ext] theorem ext {f g : QuantumCylindricHom I A A'} (h : ∀ x : A, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Preservation of binary meets along a `QuantumCylindricHom`. -/
@[simp] theorem map_inf (f : QuantumCylindricHom I A A') (x y : A) :
    f (x ⊓ y) = f x ⊓ f y := f.map_inf' x y

/-- Preservation of binary joins along a `QuantumCylindricHom`. -/
@[simp] theorem map_sup (f : QuantumCylindricHom I A A') (x y : A) :
    f (x ⊔ y) = f x ⊔ f y := f.map_sup' x y

/-- Preservation of orthocomplementation along a `QuantumCylindricHom`. -/
@[simp] theorem map_compl (f : QuantumCylindricHom I A A') (x : A) :
    f xᶜ = (f x)ᶜ := f.map_compl' x

/-- Preservation of `⊥` along a `QuantumCylindricHom`. -/
@[simp] theorem map_bot (f : QuantumCylindricHom I A A') :
    f (⊥ : A) = ⊥ := f.map_bot'

/-- Preservation of `⊤` along a `QuantumCylindricHom`. -/
@[simp] theorem map_top (f : QuantumCylindricHom I A A') :
    f (⊤ : A) = ⊤ := f.map_top'

/-- Preservation of coordinate quantifiers along a `QuantumCylindricHom`. -/
@[simp] theorem map_cylOp (f : QuantumCylindricHom I A A') (i : I) (x : A) :
    f (cylOp i x) = cylOp i (f x) := f.map_cylOp' i x

/-- Preservation of diagonal constants along a `QuantumCylindricHom`. -/
@[simp] theorem map_diag (f : QuantumCylindricHom I A A') (i k : I) :
    f (diag i k) = diag i k := f.map_diag' i k

end Basic

/-- Identity homomorphism on a `QuantumCylindricAlgebra`. -/
def id (I A : Type*) [QuantumCylindricAlgebra I A] : QuantumCylindricHom I A A where
  toFun x := x
  map_inf' _ _ := rfl
  map_sup' _ _ := rfl
  map_compl' _ := rfl
  map_bot' := rfl
  map_top' := rfl
  map_cylOp' _ _ := rfl
  map_diag' _ _ := rfl

/-- Composition of `QuantumCylindricHom` morphisms. -/
def comp {I A A' A'' : Type*}
    [QuantumCylindricAlgebra I A] [QuantumCylindricAlgebra I A'] [QuantumCylindricAlgebra I A'']
    (g : QuantumCylindricHom I A' A'') (f : QuantumCylindricHom I A A') :
    QuantumCylindricHom I A A'' where
  toFun x := g (f x)
  map_inf' x y := by rw [f.map_inf, g.map_inf]
  map_sup' x y := by rw [f.map_sup, g.map_sup]
  map_compl' x := by rw [f.map_compl, g.map_compl]
  map_bot' := by rw [f.map_bot, g.map_bot]
  map_top' := by rw [f.map_top, g.map_top]
  map_cylOp' i x := by rw [f.map_cylOp, g.map_cylOp]
  map_diag' i k := by rw [f.map_diag, g.map_diag]

@[simp] theorem id_apply {I A : Type*} [QuantumCylindricAlgebra I A] (x : A) :
    QuantumCylindricHom.id I A x = x := rfl

@[simp] theorem comp_apply {I A A' A'' : Type*}
    [QuantumCylindricAlgebra I A] [QuantumCylindricAlgebra I A'] [QuantumCylindricAlgebra I A'']
    (g : QuantumCylindricHom I A' A'') (f : QuantumCylindricHom I A A') (x : A) :
    g.comp f x = g (f x) := rfl

end QuantumCylindricHom

/-- A homomorphism of `I`-dimensional cylindric quasi-implication algebras preserves `qImp`,
`cylDia i`, `diagQ i k`, and `0`. -/
structure CylindricQuasiImplicationHom (I A A' : Type*)
    [CylindricQuasiImplicationAlgebra I A] [CylindricQuasiImplicationAlgebra I A'] where
  /-- Underlying function `A → A'`. -/
  toFun : A → A'
  /-- Preservation of quasi-implication. -/
  map_qImp' (x y : A) : toFun (qImp x y) = qImp (toFun x) (toFun y)
  /-- Preservation of coordinate modal possibility operators. -/
  map_cylDia' (i : I) (x : A) : toFun (cylDia i x) = cylDia i (toFun x)
  /-- Preservation of diagonal constants. -/
  map_diagQ' (i k : I) : toFun (diagQ i k) = diagQ i k
  /-- Preservation of zero. -/
  map_zero' : toFun 0 = 0

namespace CylindricQuasiImplicationHom

section Basic

variable {I A A' : Type*}
  [CylindricQuasiImplicationAlgebra I A] [CylindricQuasiImplicationAlgebra I A']

instance instFunLike : FunLike (CylindricQuasiImplicationHom I A A') A A' where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Extensionality for `CylindricQuasiImplicationHom`. -/
@[ext] theorem ext {f g : CylindricQuasiImplicationHom I A A'} (h : ∀ x : A, f x = g x) :
    f = g :=
  DFunLike.ext f g h

/-- Preservation of quasi-implication along a `CylindricQuasiImplicationHom`. -/
@[simp] theorem map_qImp (f : CylindricQuasiImplicationHom I A A') (x y : A) :
    f (qImp x y) = qImp (f x) (f y) := f.map_qImp' x y

/-- Preservation of coordinate modal operators along a `CylindricQuasiImplicationHom`. -/
@[simp] theorem map_cylDia (f : CylindricQuasiImplicationHom I A A') (i : I) (x : A) :
    f (cylDia i x) = cylDia i (f x) := f.map_cylDia' i x

/-- Preservation of diagonal constants along a `CylindricQuasiImplicationHom`. -/
@[simp] theorem map_diagQ (f : CylindricQuasiImplicationHom I A A') (i k : I) :
    f (diagQ i k) = diagQ i k := f.map_diagQ' i k

/-- Preservation of `0` along a `CylindricQuasiImplicationHom`. -/
@[simp] theorem map_zero (f : CylindricQuasiImplicationHom I A A') :
    f (0 : A) = 0 := f.map_zero'

/-- Preservation of `1` along a `CylindricQuasiImplicationHom`. -/
@[simp] theorem map_one (f : CylindricQuasiImplicationHom I A A') :
    f (1 : A) = 1 := by
  rw [← qImp_self (0 : A), map_qImp, qImp_self]

end Basic

/-- Identity homomorphism on a `CylindricQuasiImplicationAlgebra`. -/
def id (I A : Type*) [CylindricQuasiImplicationAlgebra I A] :
    CylindricQuasiImplicationHom I A A where
  toFun x := x
  map_qImp' _ _ := rfl
  map_cylDia' _ _ := rfl
  map_diagQ' _ _ := rfl
  map_zero' := rfl

/-- Composition of `CylindricQuasiImplicationHom` morphisms. -/
def comp {I A A' A'' : Type*}
    [CylindricQuasiImplicationAlgebra I A]
    [CylindricQuasiImplicationAlgebra I A']
    [CylindricQuasiImplicationAlgebra I A'']
    (g : CylindricQuasiImplicationHom I A' A'') (f : CylindricQuasiImplicationHom I A A') :
    CylindricQuasiImplicationHom I A A'' where
  toFun x := g (f x)
  map_qImp' x y := by rw [f.map_qImp, g.map_qImp]
  map_cylDia' i x := by rw [f.map_cylDia, g.map_cylDia]
  map_diagQ' i k := by rw [f.map_diagQ, g.map_diagQ]
  map_zero' := by rw [f.map_zero, g.map_zero]

@[simp] theorem id_apply {I A : Type*} [CylindricQuasiImplicationAlgebra I A] (x : A) :
    CylindricQuasiImplicationHom.id I A x = x := rfl

@[simp] theorem comp_apply {I A A' A'' : Type*}
    [CylindricQuasiImplicationAlgebra I A]
    [CylindricQuasiImplicationAlgebra I A']
    [CylindricQuasiImplicationAlgebra I A'']
    (g : CylindricQuasiImplicationHom I A' A'') (f : CylindricQuasiImplicationHom I A A') (x : A) :
    g.comp f x = g (f x) := rfl

end CylindricQuasiImplicationHom

/-- Every homomorphism of quantum cylindric algebras is a homomorphism of the induced
cylindric quasi-implication algebras. -/
def QuantumCylindricHom.toCylindricQuasiImplicationHom
    {I A A' : Type*} [QuantumCylindricAlgebra I A] [QuantumCylindricAlgebra I A']
    (f : QuantumCylindricHom I A A') :
    @CylindricQuasiImplicationHom I A A'
      (QuantumCylindricAlgebra.toCylindricQuasiImplicationAlgebra I A)
      (QuantumCylindricAlgebra.toCylindricQuasiImplicationAlgebra I A') :=
  @CylindricQuasiImplicationHom.mk I A A'
    (QuantumCylindricAlgebra.toCylindricQuasiImplicationAlgebra I A)
    (QuantumCylindricAlgebra.toCylindricQuasiImplicationAlgebra I A')
    f
    (fun x y ↦ by
      change f (Ortholattice.sasakiHook x y) = Ortholattice.sasakiHook (f x) (f y)
      rw [Ortholattice.sasakiHook_def, Ortholattice.sasakiHook_def,
        f.map_sup, f.map_compl, f.map_inf])
    f.map_cylOp
    f.map_diag
    f.map_bot

/-- Every homomorphism of cylindric quasi-implication algebras is a homomorphism of the induced
quantum cylindric algebras. -/
def CylindricQuasiImplicationHom.toQuantumCylindricHom
    {I A A' : Type*}
    [CylindricQuasiImplicationAlgebra I A] [CylindricQuasiImplicationAlgebra I A']
    (f : CylindricQuasiImplicationHom I A A') :
    @QuantumCylindricHom I A A'
      (CylindricQuasiImplicationAlgebra.toQuantumCylindricAlgebra I A)
      (CylindricQuasiImplicationAlgebra.toQuantumCylindricAlgebra I A') :=
  @QuantumCylindricHom.mk I A A'
    (CylindricQuasiImplicationAlgebra.toQuantumCylindricAlgebra I A)
    (CylindricQuasiImplicationAlgebra.toQuantumCylindricAlgebra I A')
    f
    (fun x y ↦ by
      change f ((BoundedQuasiImplicationAlgebra.toComplOrthomodularLattice A).toMin.min x y) =
        (BoundedQuasiImplicationAlgebra.toComplOrthomodularLattice A').toMin.min (f x) (f y)
      simp only [inf_eq_qImp_qImp_zero, f.map_qImp, f.map_zero])
    (fun x y ↦ by
      change f (qSup x y) = qSup (f x) (f y)
      simp only [qSup_def, f.map_qImp])
    (fun x ↦ by
      change f (qCompl x) = qCompl (f x)
      simp only [qCompl_def, f.map_qImp, f.map_zero])
    f.map_zero
    f.map_one
    f.map_cylDia
    f.map_diagQ

/-- Bundled object of the category `QCA` of `I`-dimensional quantum cylindric algebras. -/
structure QCACat.{u, v} (I : Type v) : Type (max (u + 1) v) where
  /-- Underlying carrier set. -/
  carrier : Type u
  /-- Quantum cylindric algebra structure on `carrier`. -/
  [inst : QuantumCylindricAlgebra I carrier]

scoped[Papers.arxiv_2511_16968] attribute [instance] QCACat.inst

/-- Category instance on `QCACat.{u, v} I` (`QCA`) with quantum cylindric algebra homomorphisms. -/
instance instCategoryQCACat.{u, v} (I : Type v) :
    CategoryTheory.Category.{u, max (u + 1) v} (QCACat.{u, v} I) where
  Hom X Y := QuantumCylindricHom I X.carrier Y.carrier
  id X := QuantumCylindricHom.id I X.carrier
  comp f g := QuantumCylindricHom.comp g f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Bundled object of the category `CQIA` of `I`-dimensional cylindric quasi-implication
algebras. -/
structure CQIACat.{u, v} (I : Type v) : Type (max (u + 1) v) where
  /-- Underlying carrier set. -/
  carrier : Type u
  /-- Cylindric quasi-implication algebra structure on `carrier`. -/
  [inst : CylindricQuasiImplicationAlgebra I carrier]

scoped[Papers.arxiv_2511_16968] attribute [instance] CQIACat.inst

/-- Category instance on `CQIACat.{u, v} I` (`CQIA`) with cylindric quasi-implication algebra
homomorphisms. -/
instance instCategoryCQIACat.{u, v} (I : Type v) :
    CategoryTheory.Category.{u, max (u + 1) v} (CQIACat.{u, v} I) where
  Hom X Y := CylindricQuasiImplicationHom I X.carrier Y.carrier
  id X := CylindricQuasiImplicationHom.id I X.carrier
  comp f g := CylindricQuasiImplicationHom.comp g f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

open CategoryTheory

/-- The canonical functor `QCA ⥤ CQIA` sending an `I`-dimensional quantum cylindric algebra to
its induced `I`-dimensional cylindric quasi-implication algebra. -/
def qcaToCqiaFunctor.{u, v} (I : Type v) : QCACat.{u, v} I ⥤ CQIACat.{u, v} I where
  obj X :=
    { carrier := X.carrier
      inst := @QuantumCylindricAlgebra.toCylindricQuasiImplicationAlgebra I X.carrier X.inst }
  map f := f.toCylindricQuasiImplicationHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The canonical functor `CQIA ⥤ QCA` sending an `I`-dimensional cylindric quasi-implication
algebra to its induced `I`-dimensional quantum cylindric algebra. -/
def cqiaToQcaFunctor.{u, v} (I : Type v) : CQIACat.{u, v} I ⥤ QCACat.{u, v} I where
  obj X :=
    { carrier := X.carrier
      inst := @CylindricQuasiImplicationAlgebra.toQuantumCylindricAlgebra I X.carrier X.inst }
  map f := f.toQuantumCylindricHom
  map_id _ := rfl
  map_comp _ _ := rfl

private def qcaHomApply.{u, v} {I : Type v} {X Y : QCACat.{u, v} I}
    (f : X ⟶ Y) (x : X.carrier) : Y.carrier :=
  @QuantumCylindricHom.toFun I X.carrier Y.carrier X.inst Y.inst f x

private def cqiaHomApply.{u, v} {I : Type v} {X Y : CQIACat.{u, v} I}
    (f : X ⟶ Y) (x : X.carrier) : Y.carrier :=
  @CylindricQuasiImplicationHom.toFun I X.carrier Y.carrier X.inst Y.inst f x

private theorem eqToHom_qcaCat_apply.{u, v} {I : Type v} {A : Type u}
    {inst₁ inst₂ : QuantumCylindricAlgebra I A}
    (h : ({ carrier := A, inst := inst₁ } : QCACat.{u, v} I) = { carrier := A, inst := inst₂ })
    (x : A) :
    qcaHomApply (eqToHom h) x = x := by
  cases h
  rfl

private theorem eqToHom_cqiaCat_apply.{u, v} {I : Type v} {A : Type u}
    {inst₁ inst₂ : CylindricQuasiImplicationAlgebra I A}
    (h : ({ carrier := A, inst := inst₁ } : CQIACat.{u, v} I) =
      { carrier := A, inst := inst₂ })
    (x : A) :
    cqiaHomApply (eqToHom h) x = x := by
  cases h
  rfl

/-- Strict left inverse identity `qcaToCqiaFunctor I ⋙ cqiaToQcaFunctor I = 𝟭 (QCACat I)`. -/
theorem qcaToCqiaFunctor_comp_cqiaToQcaFunctor.{u, v} (I : Type v) :
    qcaToCqiaFunctor.{u, v} I ⋙ cqiaToQcaFunctor.{u, v} I = 𝟭 (QCACat.{u, v} I) := by
  have h_obj_aux : ∀ (A : Type u) (instA : QuantumCylindricAlgebra I A),
      ({ carrier := A,
         inst := @CylindricQuasiImplicationAlgebra.toQuantumCylindricAlgebra I A
           (@QuantumCylindricAlgebra.toCylindricQuasiImplicationAlgebra I A instA) } :
        QCACat.{u, v} I) = { carrier := A, inst := instA } :=
    fun A instA ↦ congrArg (fun i ↦ ({ carrier := A, inst := i } : QCACat.{u, v} I))
      (@QuantumCylindricAlgebra.toCylindricQuasiImplicationAlgebra_toQuantumCylindricAlgebra
        I A instA)
  refine CategoryTheory.Functor.ext (fun X ↦ h_obj_aux X.carrier X.inst) fun X Y f ↦ ?_
  cases X
  cases Y
  rename_i A instA B instB
  dsimp only [qcaToCqiaFunctor, cqiaToQcaFunctor, Functor.comp_obj, Functor.comp_map,
    Functor.id_obj, Functor.id_map,
    QuantumCylindricHom.toCylindricQuasiImplicationHom,
    CylindricQuasiImplicationHom.toQuantumCylindricHom,
    QuantumCylindricHom.comp]
  rcases f with ⟨f_toFun, _, _, _, _, _, _, _⟩
  congr 1
  funext x
  have h1 := eqToHom_qcaCat_apply (h_obj_aux A instA) x
  have h2 := eqToHom_qcaCat_apply (h_obj_aux B instB).symm (f_toFun x)
  exact ((congrArg (fun u ↦ qcaHomApply (eqToHom (h_obj_aux B instB).symm) (f_toFun u))
    h1).trans h2).symm

/-- Strict right inverse identity `cqiaToQcaFunctor I ⋙ qcaToCqiaFunctor I = 𝟭 (CQIACat I)`. -/
theorem cqiaToQcaFunctor_comp_qcaToCqiaFunctor.{u, v} (I : Type v) :
    cqiaToQcaFunctor.{u, v} I ⋙ qcaToCqiaFunctor.{u, v} I = 𝟭 (CQIACat.{u, v} I) := by
  have h_obj_aux : ∀ (A : Type u) (instA : CylindricQuasiImplicationAlgebra I A),
      ({ carrier := A,
         inst := @QuantumCylindricAlgebra.toCylindricQuasiImplicationAlgebra I A
           (@CylindricQuasiImplicationAlgebra.toQuantumCylindricAlgebra I A instA) } :
        CQIACat.{u, v} I) = { carrier := A, inst := instA } :=
    fun A instA ↦ congrArg (fun i ↦ ({ carrier := A, inst := i } : CQIACat.{u, v} I))
      (CylindricQuasiImplicationAlgebra.toQuantumCylindricAlgebra_toCylindricQuasiImplicationAlgebra
        I A)
  refine CategoryTheory.Functor.ext (fun X ↦ h_obj_aux X.carrier X.inst) fun X Y f ↦ ?_
  cases X
  cases Y
  rename_i A instA B instB
  dsimp only [qcaToCqiaFunctor, cqiaToQcaFunctor, Functor.comp_obj, Functor.comp_map,
    Functor.id_obj, Functor.id_map,
    QuantumCylindricHom.toCylindricQuasiImplicationHom,
    CylindricQuasiImplicationHom.toQuantumCylindricHom,
    CylindricQuasiImplicationHom.comp]
  rcases f with ⟨f_toFun, _, _, _, _⟩
  congr 1
  funext x
  have h1 := eqToHom_cqiaCat_apply (h_obj_aux A instA) x
  have h2 := eqToHom_cqiaCat_apply (h_obj_aux B instB).symm (f_toFun x)
  exact ((congrArg (fun u ↦ cqiaHomApply (eqToHom (h_obj_aux B instB).symm) (f_toFun u))
    h1).trans h2).symm

/-- Isomorphism of categories `QCA ≅ CQIA` (realized as a strict equivalence with inverse
functors `qcaToCqiaFunctor` and `cqiaToQcaFunctor`). -/
def qcaEquivCqia.{u, v} (I : Type v) : QCACat.{u, v} I ≌ CQIACat.{u, v} I :=
  CategoryTheory.Equivalence.mk
    (qcaToCqiaFunctor.{u, v} I)
    (cqiaToQcaFunctor.{u, v} I)
    (eqToIso (qcaToCqiaFunctor_comp_cqiaToQcaFunctor.{u, v} I).symm)
    (eqToIso (cqiaToQcaFunctor_comp_qcaToCqiaFunctor.{u, v} I))

/-- Isomorphism of categories `QCA ≅ CQIA` in `CategoryTheory.Cat` witnessing that
`qcaToCqiaFunctor` and `cqiaToQcaFunctor` are mutually inverse functors. -/
def qcaIsoCqia.{u, v} (I : Type v) :
    CategoryTheory.Cat.of (QCACat.{u, v} I) ≅ CategoryTheory.Cat.of (CQIACat.{u, v} I) where
  hom := (qcaToCqiaFunctor.{u, v} I).toCatHom
  inv := (cqiaToQcaFunctor.{u, v} I).toCatHom
  hom_inv_id := CategoryTheory.Cat.ext (qcaToCqiaFunctor_comp_cqiaToQcaFunctor.{u, v} I)
  inv_hom_id := CategoryTheory.Cat.ext (cqiaToQcaFunctor_comp_qcaToCqiaFunctor.{u, v} I)

end Papers.arxiv_2511_16968
