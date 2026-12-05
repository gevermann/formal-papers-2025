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

public import Papers.arxiv_2507_17715.MonadicOrtholattice

/-!
# Cylindric Ortholattices, Concrete Non-Distributive Models, and Categorical Morphisms

This module formalizes diagonal-free and full `I`-dimensional cylindric ortholattices, bridges from
cylindric Boolean algebras, product models separating cylindric ortholattices from cylindric Boolean
algebras, and the category $\mathcal{COL}$ of `I`-dimensional cylindric ortholattices and their
homomorphisms from Sections 2 and 6 of Joseph McDonald, *Canonical completion and duality for
cylindric ortholattices and cylindric Boolean algebras* (`arXiv:2507.17715v1`), formalized under
standard Lean axioms.

## Main declarations

- `DiagFreeCylindricOrtholattice`, `CylindricOrtholattice`,
  `instDiagFreeCylindricOrtholatticeOfBoolean`, `instCylindricOrtholatticeOfBoolean`,
  `instProdCylindricOrtholattice`, `not_setCylOp_zero_inf_setCylOp_one_diag_compl`,
  `mol12ProdSetFin2_witness`: cylindric ortholattices, bridges, and 2-dimensional witnesses.
- `CylindricOrtholatticeHom`, `toCylindricOrtholatticeHom`, `CylindricOrtholatticeEquiv`,
  `CylindricOrtholatticeCat`: morphisms, equivalences, and the category $\mathcal{COL}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2507.17715v1`):

- Section 2, `\label{coll}` (lines 138–151): `DiagFreeCylindricOrtholattice`,
  `DiagFreeCylindricOrtholattice.monadicOrtholattice`, `CylindricOrtholattice`,
  `instDiagFreeCylindricOrtholatticeOfBoolean`, `instCylindricOrtholatticeOfBoolean`,
  `instProdCylindricOrtholattice`, `not_setCylOp_zero_inf_setCylOp_one_diag_compl`,
  `mol12ProdSetFin2_witness`.
- Section 6, homomorphisms and $\mathcal{COL}$ (lines 477–488): `CylindricOrtholatticeHom`,
  `CylindricOrtholatticeEquiv`, `CylindricOrtholatticeCat`, `CylindricOrtholatticeCat.Iso.mk`.

-/

@[expose] public section

namespace Papers.arxiv_2507_17715

open CategoryTheory MonadicOrtholattice

universe u v

/-! ### Diagonal-free and full `I`-dimensional cylindric ortholattices -/

/-- An *`I`-dimensional diagonal-free cylindric ortholattice* is an ortholattice `A` equipped with
an `I`-indexed family of pairwise commuting ortholattice quantifiers `cylExists i : A → A`. -/
class DiagFreeCylindricOrtholattice (I A : Type*) extends Ortholattice A where
  /-- Coordinate existential cylindrification operators `∃_i : A → A`. -/
  cylExists : I → A → A
  /-- Finite additivity of `cylExists i`. -/
  cylExists_sup : ∀ (i : I) (a b : A), cylExists i (a ⊔ b) = cylExists i a ⊔ cylExists i b
  /-- Normalization of `cylExists i` at `⊥`. -/
  cylExists_bot : ∀ i : I, cylExists i ⊥ = ⊥
  /-- Idempotence of `cylExists i`. -/
  cylExists_idem : ∀ (i : I) (a : A), cylExists i (cylExists i a) = cylExists i a
  /-- Extensiveness of `cylExists i`. -/
  le_cylExists : ∀ (i : I) (a : A), a ≤ cylExists i a
  /-- Orthocomplement stability of `cylExists i`-images. -/
  cylExists_compl_cylExists : ∀ (i : I) (a : A), cylExists i (cylExists i a)ᶜ = (cylExists i a)ᶜ
  /-- Pairwise commutation of coordinate cylindrifications. -/
  cylExists_comm : ∀ (i k : I) (a : A), cylExists i (cylExists k a) = cylExists k (cylExists i a)

open DiagFreeCylindricOrtholattice

/-- The `i`-th coordinate `MonadicOrtholattice` reduct of a `DiagFreeCylindricOrtholattice`,
sharing `toOrtholattice` definitionally. -/
@[instance_reducible]
def DiagFreeCylindricOrtholattice.monadicOrtholattice {I A : Type*}
    [DiagFreeCylindricOrtholattice I A] (i : I) : MonadicOrtholattice A where
  qExists := cylExists i; qExists_sup := cylExists_sup i; qExists_bot := cylExists_bot i
  qExists_idem := cylExists_idem i; le_qExists := le_cylExists i
  qExists_compl_qExists := cylExists_compl_cylExists i

section DiagFreeCylindricCalculus

variable {I A : Type*} [DiagFreeCylindricOrtholattice I A]
/-- Each `cylExists i` satisfies `IsOrtholatticeQuantifier`. -/
theorem isOrtholatticeQuantifier_cylExists (i : I) :
    IsOrtholatticeQuantifier (cylExists i : A → A) :=
  @MonadicOrtholattice.isOrtholatticeQuantifier_qExists A
    (DiagFreeCylindricOrtholattice.monadicOrtholattice i)
/-- Monotonicity of `cylExists i`. -/
theorem cylExists_mono (i : I) : Monotone (cylExists i : A → A) :=
  @qExists_mono A (DiagFreeCylindricOrtholattice.monadicOrtholattice i)
/-- `cylExists i` preserves `⊤`. -/
@[simp] theorem cylExists_top (i : I) : cylExists i (⊤ : A) = ⊤ :=
  @qExists_top A (DiagFreeCylindricOrtholattice.monadicOrtholattice i)
/-- `cylExists i a = ⊥` holds if and only if `a = ⊥`. -/
@[simp] theorem cylExists_eq_bot_iff {i : I} {a : A} : cylExists i a = ⊥ ↔ a = ⊥ :=
  @qExists_eq_bot_iff A (DiagFreeCylindricOrtholattice.monadicOrtholattice i) a
/-- If `cylExists i a = a`, then `cylExists i aᶜ = aᶜ`. -/
theorem cylExists_compl_of_cylExists_eq {i : I} {a : A} (h : cylExists i a = a) :
    cylExists i aᶜ = aᶜ :=
  @qExists_compl_of_qExists_eq A (DiagFreeCylindricOrtholattice.monadicOrtholattice i) a h

end DiagFreeCylindricCalculus

/-- An *`I`-dimensional cylindric ortholattice* expands an `I`-dimensional diagonal-free cylindric
ortholattice by diagonal constants `cylDiag : I → I → A` satisfying symmetry, self-diagonal
universality `cylDiag i i = ⊤`, and off-diagonal cylindric transitivity
`cylExists k (cylDiag i k ⊓ cylDiag k l) = cylDiag i l` for `i ≠ k` and `l ≠ k`. -/
class CylindricOrtholattice (I A : Type*) extends DiagFreeCylindricOrtholattice I A where
  /-- Diagonal constants `δ_{i,k} : A`. -/
  cylDiag : I → I → A
  /-- Symmetry of diagonal constants: `cylDiag i k = cylDiag k i`. -/
  cylDiag_symm : ∀ i k : I, cylDiag i k = cylDiag k i
  /-- Self-diagonal universality: `cylDiag i i = ⊤`. -/
  cylDiag_self : ∀ i : I, cylDiag i i = ⊤
  /-- Off-diagonal cylindric transitivity: `cylExists k (cylDiag i k ⊓ cylDiag k l) = cylDiag i l`
  whenever `i ≠ k` and `l ≠ k`. -/
  cylExists_cylDiag_inf_cylDiag :
    ∀ {i k l : I}, i ≠ k → l ≠ k → cylExists k (cylDiag i k ⊓ cylDiag k l) = cylDiag i l

open CylindricOrtholattice

/-- Every `DiagFreeCylindricBooleanAlgebra` is a `DiagFreeCylindricOrtholattice` under
`cylExists := cylOp`, sharing `BooleanAlgebra.toOrtholattice` definitionally. -/
instance (priority := 100) instDiagFreeCylindricOrtholatticeOfBoolean {I B : Type*}
    [DiagFreeCylindricBooleanAlgebra I B] : DiagFreeCylindricOrtholattice I B where
  __ := BooleanAlgebra.toOrtholattice
  cylExists := cylOp; cylExists_sup := cylOp_sup; cylExists_bot := cylOp_bot
  cylExists_idem := cylOp_idem; le_cylExists := le_cylOp
  cylExists_compl_cylExists i a :=
    @existsOp_compl B (DiagFreeCylindricBooleanAlgebra.monadicBooleanAlgebra i) a
  cylExists_comm := cylOp_comm

/-- Every `CylindricBooleanAlgebra` is a `CylindricOrtholattice` under `cylExists := cylOp` and
`cylDiag := diag`, sharing `BooleanAlgebra.toOrtholattice` definitionally. -/
instance (priority := 100) instCylindricOrtholatticeOfBoolean {I B : Type*}
    [CylindricBooleanAlgebra I B] : CylindricOrtholattice I B where
  __ := instDiagFreeCylindricOrtholatticeOfBoolean
  cylDiag := diag; cylDiag_symm := diag_symm; cylDiag_self := diag_self
  cylExists_cylDiag_inf_cylDiag hik hlk := cylOp_diag_inf_diag hik hlk

/-- Product `CylindricOrtholattice` structure on `M × B` for a monadic ortholattice `M` and an
`I`-dimensional cylindric Boolean algebra `B`, with `cylExists i (x, y) := (qExists x, cylOp i y)`
and `cylDiag i k := (⊤, diag i k)`. -/
instance instProdCylindricOrtholattice {I M B : Type*} [MonadicOrtholattice M]
    [CylindricBooleanAlgebra I B] : CylindricOrtholattice I (M × B) where
  cylExists i p := (qExists p.1, cylOp i p.2)
  cylExists_sup i p q := Prod.ext (qExists_sup p.1 q.1) (cylOp_sup i p.2 q.2)
  cylExists_bot i := Prod.ext qExists_bot (cylOp_bot i)
  cylExists_idem i p := Prod.ext (qExists_idem p.1) (cylOp_idem i p.2)
  le_cylExists i p := ⟨le_qExists p.1, le_cylOp i p.2⟩
  cylExists_compl_cylExists i p := Prod.ext (qExists_compl_qExists p.1)
    (@existsOp_compl B (DiagFreeCylindricBooleanAlgebra.monadicBooleanAlgebra i) p.2)
  cylExists_comm i k p := Prod.ext rfl (cylOp_comm i k p.2)
  cylDiag i k := (⊤, diag i k)
  cylDiag_symm i k := Prod.ext rfl (diag_symm i k)
  cylDiag_self i := Prod.ext rfl (diag_self i)
  cylExists_cylDiag_inf_cylDiag {_ _ _} hik hlk :=
    Prod.ext (by simp only [Prod.fst_inf, top_inf_eq, qExists_top]) (cylOp_diag_inf_diag hik hlk)

@[simp, grind =] lemma mk_cylExists {I M B : Type*} [MonadicOrtholattice M]
    [CylindricBooleanAlgebra I B] (i : I) (x : M) (y : B) :
    cylExists i (x, y) = (qExists x, cylOp i y) := rfl
@[simp, grind =] lemma fst_cylExists {I M B : Type*} [MonadicOrtholattice M]
    [CylindricBooleanAlgebra I B] (i : I) (p : M × B) : (cylExists i p).1 = qExists p.1 := rfl
@[simp, grind =] lemma snd_cylExists {I M B : Type*} [MonadicOrtholattice M]
    [CylindricBooleanAlgebra I B] (i : I) (p : M × B) : (cylExists i p).2 = cylOp i p.2 := rfl
@[simp, grind =] lemma cylDiag_prod {I M B : Type*} [MonadicOrtholattice M]
    [CylindricBooleanAlgebra I B] (i k : I) : (cylDiag i k : M × B) = (⊤, diag i k) := rfl

section ConcreteCylindricWitnesses
attribute [local instance] setCylindricBooleanAlgebra
/-- On the canonical concrete cylindric Boolean algebra `Set (Fin 2 → Bool)`, the mixed-index
formula `setCylOp 0 (setDiag 0 1 ∩ S) ∩ setCylOp 1 (setDiag 0 1 ∩ Sᶜ) = ∅` fails at
`S = setCoordTrue (Fin 2) 0`, confirming that off-diagonal complement disjointness requires
matching quantifier indices. -/
theorem not_setCylOp_zero_inf_setCylOp_one_diag_compl :
    ¬ ∀ S : Set (Fin 2 → Bool),
      setCylOp (0 : Fin 2) (setDiag 0 1 ∩ S) ∩ setCylOp 1 (setDiag 0 1 ∩ Sᶜ) = ∅ := fun h ↦ by
  have hS := h (setCoordTrue (Fin 2) 0)
  let f : Fin 2 → Bool := fun j ↦ j == 1
  have hf0 : f ∈ setCylOp (0 : Fin 2) (setDiag 0 1 ∩ setCoordTrue (Fin 2) 0) :=
    mem_setCylOp.mpr ⟨fun _ ↦ true, ⟨mem_setDiag.mpr rfl, mem_setCoordTrue.mpr rfl⟩,
      fun j hj ↦ by fin_cases j <;> [exact absurd rfl hj; rfl]⟩
  have hf1 : f ∈ setCylOp (1 : Fin 2) (setDiag 0 1 ∩ (setCoordTrue (Fin 2) 0)ᶜ) :=
    mem_setCylOp.mpr ⟨fun _ ↦ false, ⟨mem_setDiag.mpr rfl, by rw [compl_setCoordTrue]; rfl⟩,
      fun j hj ↦ by fin_cases j <;> [rfl; exact absurd rfl hj]⟩
  have hmem : f ∈ setCylOp (0 : Fin 2) (setDiag 0 1 ∩ setCoordTrue (Fin 2) 0) ∩
      setCylOp 1 (setDiag 0 1 ∩ (setCoordTrue (Fin 2) 0)ᶜ) := ⟨hf0, hf1⟩
  rw [hS] at hmem; exact hmem

/-- Joint intended-domain witness on `MOL12 × Set (Fin 2 → Bool)` establishing that this
2-dimensional cylindric ortholattice is (1) non-distributive, (2) fails same-index off-diagonal
complement disjointness `cylExists 0 (cylDiag 0 1 ⊓ a) ⊓ cylExists 0 (cylDiag 0 1 ⊓ aᶜ) = ⊥`,
(3) fails the mixed-index variant
`cylExists 0 (cylDiag 0 1 ⊓ a) ⊓ cylExists 1 (cylDiag 0 1 ⊓ aᶜ) = ⊥`,
(4) has distinct coordinate cylindrifications `cylExists 0 ≠ cylExists 1`, and (5) has a strictly
proper nontrivial off-diagonal `⊥ < cylDiag 0 1 ∧ cylDiag 0 1 < ⊤`. -/
theorem mol12ProdSetFin2_witness :
    let A := MOL12 × Set (Fin 2 → Bool)
    (¬ ∀ x y z : A, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)) ∧
      (¬ ∀ a : A, cylExists (0 : Fin 2) (cylDiag (0 : Fin 2) (1 : Fin 2) ⊓ a) ⊓
        cylExists (0 : Fin 2) (cylDiag (0 : Fin 2) (1 : Fin 2) ⊓ aᶜ) = ⊥) ∧
      (¬ ∀ a : A, cylExists (0 : Fin 2) (cylDiag (0 : Fin 2) (1 : Fin 2) ⊓ a) ⊓
        cylExists (1 : Fin 2) (cylDiag (0 : Fin 2) (1 : Fin 2) ⊓ aᶜ) = ⊥) ∧
      (cylExists (I := Fin 2) (A := A) 0 ≠ cylExists (I := Fin 2) (A := A) 1) ∧
      (⊥ < (cylDiag (0 : Fin 2) (1 : Fin 2) : A) ∧ (cylDiag (0 : Fin 2) (1 : Fin 2) : A) < ⊤) := by
  refine ⟨fun hdist ↦ MOL12.not_distrib fun x y z ↦
    congrArg Prod.fst (hdist (x, ∅) (y, ∅) (z, ∅)), ?_, ?_, ?_, ?_, ?_⟩
  · intro hc7
    have h0 : (cylExists (0 : Fin 2)
        (cylDiag (0 : Fin 2) (1 : Fin 2) ⊓ (MOL12.i, (∅ : Set (Fin 2 → Bool)))) ⊓
      cylExists (0 : Fin 2)
        (cylDiag (0 : Fin 2) (1 : Fin 2) ⊓ (MOL12.i, (∅ : Set (Fin 2 → Bool)))ᶜ)).1 =
      (⊥ : MOL12 × Set (Fin 2 → Bool)).1 := congrArg Prod.fst (hc7 (MOL12.i, ∅))
    change qExists ((⊤ : MOL12) ⊓ MOL12.i) ⊓ qExists ((⊤ : MOL12) ⊓ MOL12.iᶜ) = MOL12.d at h0
    nomatch h0
  · intro hmix
    have h1 : (cylExists (0 : Fin 2)
        (cylDiag (0 : Fin 2) (1 : Fin 2) ⊓ (MOL12.i, (∅ : Set (Fin 2 → Bool)))) ⊓
      cylExists (1 : Fin 2)
        (cylDiag (0 : Fin 2) (1 : Fin 2) ⊓ (MOL12.i, (∅ : Set (Fin 2 → Bool)))ᶜ)).1 =
      (⊥ : MOL12 × Set (Fin 2 → Bool)).1 := congrArg Prod.fst (hmix (MOL12.i, ∅))
    change qExists ((⊤ : MOL12) ⊓ MOL12.i) ⊓ qExists ((⊤ : MOL12) ⊓ MOL12.iᶜ) = MOL12.d at h1
    nomatch h1
  · intro hEq
    have hset : setCylOp (0 : Fin 2) (setCoordTrue (Fin 2) 0) =
        setCylOp 1 (setCoordTrue (Fin 2) 0) :=
      congrArg Prod.snd (congrFun hEq (MOL12.d, setCoordTrue (Fin 2) 0))
    have hmem : (fun _ : Fin 2 ↦ false) ∈ setCylOp (0 : Fin 2) (setCoordTrue (Fin 2) 0) :=
      mem_setCylOp.mpr ⟨fun j ↦ j == 0, mem_setCoordTrue.mpr rfl,
        fun j hj ↦ by fin_cases j <;> [exact absurd rfl hj; rfl]⟩
    rw [hset, mem_setCylOp] at hmem
    rcases hmem with ⟨g, hg0, hfg⟩
    exact Bool.false_ne_true ((hfg 0 (by decide)).trans (mem_setCoordTrue.mp hg0))
  · exact lt_of_le_of_ne bot_le fun hbot ↦ bot_ne_top (congrArg Prod.fst hbot : (⊥ : MOL12) = ⊤)
  · refine lt_of_le_of_ne le_top fun htop ↦ ?_
    have hsnd : setDiag (0 : Fin 2) 1 = (Set.univ : Set (Fin 2 → Bool)) := congrArg Prod.snd htop
    have hmem : (fun j : Fin 2 ↦ j == 0) ∈ setDiag (0 : Fin 2) 1 := by rw [hsnd]; trivial
    exact Bool.false_ne_true (mem_setDiag.mp hmem).symm
end ConcreteCylindricWitnesses

/-! ### Homomorphisms, equivalences, and the category `CylindricOrtholatticeCat` -/

/-- A homomorphism of `I`-dimensional cylindric ortholattices is a bounded lattice homomorphism
preserving orthocomplementation, every coordinate cylindrification `cylExists i`, and every
diagonal constant `cylDiag i k`. -/
structure CylindricOrtholatticeHom (I A B : Type*) [CylindricOrtholattice I A]
    [CylindricOrtholattice I B] extends BoundedLatticeHom A B where
  /-- Preservation of orthocomplementation: `toFun aᶜ = (toFun a)ᶜ`. -/
  map_compl' : ∀ a : A, toFun aᶜ = (toFun a)ᶜ
  /-- Preservation of coordinate cylindrifications:
  `toFun (cylExists i a) = cylExists i (toFun a)`. -/
  map_cylExists' : ∀ (i : I) (a : A), toFun (cylExists i a) = cylExists i (toFun a)
  /-- Preservation of diagonal constants: `toFun (cylDiag i k) = cylDiag i k`. -/
  map_cylDiag' : ∀ i k : I, toFun (cylDiag i k) = cylDiag i k

namespace CylindricOrtholatticeHom

variable {I A B C D : Type*} [CylindricOrtholattice I A] [CylindricOrtholattice I B]
  [CylindricOrtholattice I C] [CylindricOrtholattice I D]
/-- `FunLike` instance for `CylindricOrtholatticeHom`. -/
instance instFunLike : FunLike (CylindricOrtholatticeHom I A B) A B where
  coe f := f.toBoundedLatticeHom
  coe_injective f g h := by cases f; cases g; congr; exact BoundedLatticeHom.ext (congrFun h)
/-- `BoundedLatticeHomClass` instance for `CylindricOrtholatticeHom`. -/
instance instBoundedLatticeHomClass :
    BoundedLatticeHomClass (CylindricOrtholatticeHom I A B) A B where
  map_sup f := f.map_sup'; map_inf f := f.map_inf'; map_top f := f.map_top'; map_bot f := f.map_bot'
/-- Pointwise extensionality for `CylindricOrtholatticeHom`. -/
@[ext] theorem ext {f g : CylindricOrtholatticeHom I A B} (h : ∀ a : A, f a = g a) : f = g :=
  DFunLike.ext f g h
@[simp] theorem coe_toBoundedLatticeHom (f : CylindricOrtholatticeHom I A B) :
    (f.toBoundedLatticeHom : A → B) = f := rfl
@[simp] theorem toBoundedLatticeHom_apply (f : CylindricOrtholatticeHom I A B) (a : A) :
    f.toBoundedLatticeHom a = f a := rfl
/-- Every `CylindricOrtholatticeHom` preserves orthocomplementation. -/
@[simp, grind =] theorem map_compl (f : CylindricOrtholatticeHom I A B) (a : A) :
    f aᶜ = (f a)ᶜ := f.map_compl' a
/-- Every `CylindricOrtholatticeHom` commutes with `cylExists i`. -/
@[simp, grind =] theorem map_cylExists (f : CylindricOrtholatticeHom I A B) (i : I) (a : A) :
    f (cylExists i a) = cylExists i (f a) := f.map_cylExists' i a
/-- Every `CylindricOrtholatticeHom` preserves `cylDiag i k`. -/
@[simp, grind =] theorem map_cylDiag (f : CylindricOrtholatticeHom I A B) (i k : I) :
    f (cylDiag i k) = cylDiag i k := f.map_cylDiag' i k
variable (I A) in
/-- Identity `CylindricOrtholatticeHom` on `A`. -/
protected def id : CylindricOrtholatticeHom I A A :=
  ⟨BoundedLatticeHom.id A, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
@[simp] theorem coe_id : (CylindricOrtholatticeHom.id I A : A → A) = _root_.id := rfl
@[simp] theorem id_apply (a : A) : CylindricOrtholatticeHom.id I A a = a := rfl
/-- Composition of `CylindricOrtholatticeHom`s. -/
def comp (g : CylindricOrtholatticeHom I B C) (f : CylindricOrtholatticeHom I A B) :
    CylindricOrtholatticeHom I A C :=
  ⟨g.toBoundedLatticeHom.comp f.toBoundedLatticeHom,
    fun a ↦ by change g (f aᶜ) = (g (f a))ᶜ; rw [map_compl, map_compl],
    fun i a ↦ by
      change g (f (cylExists i a)) = cylExists i (g (f a)); rw [map_cylExists, map_cylExists],
    fun i k ↦ by change g (f (cylDiag i k)) = cylDiag i k; rw [map_cylDiag, map_cylDiag]⟩
@[simp] theorem coe_comp (g : CylindricOrtholatticeHom I B C) (f : CylindricOrtholatticeHom I A B) :
    (g.comp f : A → C) = g ∘ f := rfl
@[simp] theorem comp_apply (g : CylindricOrtholatticeHom I B C)
    (f : CylindricOrtholatticeHom I A B) (a : A) : g.comp f a = g (f a) := rfl
/-- Associativity of `CylindricOrtholatticeHom.comp`. -/
@[simp] theorem comp_assoc (h : CylindricOrtholatticeHom I C D)
    (g : CylindricOrtholatticeHom I B C) (f : CylindricOrtholatticeHom I A B) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl
/-- Right identity law for `CylindricOrtholatticeHom.comp`. -/
@[simp] theorem comp_id (f : CylindricOrtholatticeHom I A B) :
    f.comp (CylindricOrtholatticeHom.id I A) = f := ext fun _ ↦ rfl
/-- Left identity law for `CylindricOrtholatticeHom.comp`. -/
@[simp] theorem id_comp (f : CylindricOrtholatticeHom I A B) :
    (CylindricOrtholatticeHom.id I B).comp f = f := ext fun _ ↦ rfl

end CylindricOrtholatticeHom

/-- View a `CylindricBooleanHom` as a `CylindricOrtholatticeHom` between the underlying
`CylindricOrtholattice` reducts. -/
def toCylindricOrtholatticeHom {I A B : Type*}
    [CylindricBooleanAlgebra I A] [CylindricBooleanAlgebra I B] (f : CylindricBooleanHom I A B) :
    CylindricOrtholatticeHom I A B where
  toBoundedLatticeHom := f.toBoundedLatticeHom
  map_compl' := map_compl' f
  map_cylExists' := f.map_cylOp
  map_cylDiag' := f.map_diag

/-- An isomorphism (equivalence) of `I`-dimensional cylindric ortholattices is an order
isomorphism preserving orthocomplementation, every `cylExists i`, and every `cylDiag i k`. -/
structure CylindricOrtholatticeEquiv (I A B : Type*) [CylindricOrtholattice I A]
    [CylindricOrtholattice I B] extends A ≃o B where
  /-- Preservation of orthocomplementation: `toFun aᶜ = (toFun a)ᶜ`. -/
  map_compl' : ∀ a : A, toFun aᶜ = (toFun a)ᶜ
  /-- Preservation of coordinate cylindrifications:
  `toFun (cylExists i a) = cylExists i (toFun a)`. -/
  map_cylExists' : ∀ (i : I) (a : A), toFun (cylExists i a) = cylExists i (toFun a)
  /-- Preservation of diagonal constants: `toFun (cylDiag i k) = cylDiag i k`. -/
  map_cylDiag' : ∀ i k : I, toFun (cylDiag i k) = cylDiag i k

namespace CylindricOrtholatticeEquiv

variable {I A B C : Type*} [CylindricOrtholattice I A] [CylindricOrtholattice I B]
  [CylindricOrtholattice I C]
/-- `EquivLike` instance for `CylindricOrtholatticeEquiv`. -/
instance instEquivLike : EquivLike (CylindricOrtholatticeEquiv I A B) A B where
  coe e := e.toRelIso; inv e := e.toRelIso.symm
  left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact OrderIso.ext h₁
/-- `OrderIsoClass` instance for `CylindricOrtholatticeEquiv`. -/
instance instOrderIsoClass : OrderIsoClass (CylindricOrtholatticeEquiv I A B) A B where
  map_le_map_iff e _ _ := e.map_rel_iff'
/-- Pointwise extensionality for `CylindricOrtholatticeEquiv`. -/
@[ext] theorem ext {e₁ e₂ : CylindricOrtholatticeEquiv I A B} (h : ∀ a : A, e₁ a = e₂ a) :
    e₁ = e₂ := DFunLike.ext e₁ e₂ h
@[simp] theorem coe_toRelIso (e : CylindricOrtholatticeEquiv I A B) : (e.toRelIso : A → B) = e :=
  rfl
@[simp] theorem toRelIso_apply (e : CylindricOrtholatticeEquiv I A B) (a : A) :
    e.toRelIso a = e a := rfl
/-- Every `CylindricOrtholatticeEquiv` preserves orthocomplementation. -/
@[simp, grind =] theorem map_compl (e : CylindricOrtholatticeEquiv I A B) (a : A) :
    e aᶜ = (e a)ᶜ := e.map_compl' a
/-- Every `CylindricOrtholatticeEquiv` commutes with `cylExists i`. -/
@[simp, grind =] theorem map_cylExists (e : CylindricOrtholatticeEquiv I A B) (i : I) (a : A) :
    e (cylExists i a) = cylExists i (e a) := e.map_cylExists' i a
/-- Every `CylindricOrtholatticeEquiv` preserves `cylDiag i k`. -/
@[simp, grind =] theorem map_cylDiag (e : CylindricOrtholatticeEquiv I A B) (i k : I) :
    e (cylDiag i k) = cylDiag i k := e.map_cylDiag' i k
/-- View a `CylindricOrtholatticeEquiv` as a `CylindricOrtholatticeHom`. -/
def toCylindricOrtholatticeHom (e : CylindricOrtholatticeEquiv I A B) :
    CylindricOrtholatticeHom I A B :=
  ⟨e.toRelIso, e.map_compl, e.map_cylExists, e.map_cylDiag⟩
@[simp] theorem coe_toCylindricOrtholatticeHom (e : CylindricOrtholatticeEquiv I A B) :
    (e.toCylindricOrtholatticeHom : A → B) = e := rfl
@[simp] theorem toCylindricOrtholatticeHom_apply (e : CylindricOrtholatticeEquiv I A B) (a : A) :
    e.toCylindricOrtholatticeHom a = e a := rfl
variable (I A) in
/-- Identity `CylindricOrtholatticeEquiv` on `A`. -/
def refl : CylindricOrtholatticeEquiv I A A :=
  ⟨OrderIso.refl A, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
@[simp] theorem refl_apply (a : A) : refl I A a = a := rfl
/-- Inverse of a `CylindricOrtholatticeEquiv`. -/
def symm (e : CylindricOrtholatticeEquiv I A B) : CylindricOrtholatticeEquiv I B A :=
  ⟨e.toRelIso.symm,
    fun b ↦ e.toRelIso.injective <| by
      have hb : ∀ y : B, e (e.toRelIso.symm y) = y := e.toRelIso.apply_symm_apply
      change e (e.toRelIso.symm bᶜ) = e (e.toRelIso.symm b)ᶜ; rw [hb, e.map_compl, hb],
    fun i b ↦ e.toRelIso.injective <| by
      have hb : ∀ y : B, e (e.toRelIso.symm y) = y := e.toRelIso.apply_symm_apply
      change e (e.toRelIso.symm (cylExists i b)) = e (cylExists i (e.toRelIso.symm b))
      rw [hb, e.map_cylExists, hb],
    fun i k ↦ e.toRelIso.injective <| by
      have hb : ∀ y : B, e (e.toRelIso.symm y) = y := e.toRelIso.apply_symm_apply
      change e (e.toRelIso.symm (cylDiag i k)) = e (cylDiag i k); rw [hb, e.map_cylDiag]⟩
@[simp] theorem apply_symm_apply (e : CylindricOrtholatticeEquiv I A B) (b : B) :
    e (e.symm b) = b := e.toRelIso.apply_symm_apply b
@[simp] theorem symm_apply_apply (e : CylindricOrtholatticeEquiv I A B) (a : A) :
    e.symm (e a) = a := e.toRelIso.symm_apply_apply a
@[simp] theorem symm_symm (e : CylindricOrtholatticeEquiv I A B) : e.symm.symm = e := rfl
@[simp] theorem toRelIso_symm (e : CylindricOrtholatticeEquiv I A B) :
    e.symm.toRelIso = e.toRelIso.symm := rfl
/-- Composition of `CylindricOrtholatticeEquiv`s. -/
def trans (e₁ : CylindricOrtholatticeEquiv I A B) (e₂ : CylindricOrtholatticeEquiv I B C) :
    CylindricOrtholatticeEquiv I A C :=
  ⟨e₁.toRelIso.trans e₂.toRelIso,
    fun a ↦ by change e₂ (e₁ aᶜ) = (e₂ (e₁ a))ᶜ; rw [e₁.map_compl, e₂.map_compl],
    fun i a ↦ by
      change e₂ (e₁ (cylExists i a)) = cylExists i (e₂ (e₁ a))
      rw [e₁.map_cylExists, e₂.map_cylExists],
    fun i k ↦ by change e₂ (e₁ (cylDiag i k)) = cylDiag i k; rw [e₁.map_cylDiag, e₂.map_cylDiag]⟩
@[simp] theorem trans_apply (e₁ : CylindricOrtholatticeEquiv I A B)
    (e₂ : CylindricOrtholatticeEquiv I B C) (a : A) : e₁.trans e₂ a = e₂ (e₁ a) := rfl
@[simp] theorem symm_trans_apply (e₁ : CylindricOrtholatticeEquiv I A B)
    (e₂ : CylindricOrtholatticeEquiv I B C) (c : C) :
    (e₁.trans e₂).symm c = e₁.symm (e₂.symm c) := rfl
/-- Left inverse composition for `toCylindricOrtholatticeHom`. -/
@[simp] theorem symm_comp_toCylindricOrtholatticeHom (e : CylindricOrtholatticeEquiv I A B) :
    e.symm.toCylindricOrtholatticeHom.comp e.toCylindricOrtholatticeHom =
      CylindricOrtholatticeHom.id I A :=
  CylindricOrtholatticeHom.ext e.symm_apply_apply
/-- Right inverse composition for `toCylindricOrtholatticeHom`. -/
@[simp] theorem toCylindricOrtholatticeHom_comp_symm (e : CylindricOrtholatticeEquiv I A B) :
    e.toCylindricOrtholatticeHom.comp e.symm.toCylindricOrtholatticeHom =
      CylindricOrtholatticeHom.id I B :=
  CylindricOrtholatticeHom.ext e.apply_symm_apply

end CylindricOrtholatticeEquiv

/-- The bundled category `CylindricOrtholatticeCat I` ($\mathcal{COL}$) of `I`-dimensional
cylindric ortholattices and their homomorphisms. -/
structure CylindricOrtholatticeCat (I : Type v) : Type (max (u + 1) v) where
  /-- Bundle a carrier and `CylindricOrtholattice I` instance into `CylindricOrtholatticeCat I`. -/
  of ::
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- `CylindricOrtholattice I` instance on `carrier`. -/
  [str : CylindricOrtholattice I carrier]

instance CylindricOrtholatticeCat.instCylindricOrtholattice {I : Type v}
    (X : CylindricOrtholatticeCat.{u, v} I) : CylindricOrtholattice I X.carrier := X.str

namespace CylindricOrtholatticeCat

/-- Coercion from `CylindricOrtholatticeCat I` to `Type u`. -/
instance instCoeSort (I : Type v) : CoeSort (CylindricOrtholatticeCat.{u, v} I) (Type u) :=
  ⟨CylindricOrtholatticeCat.carrier⟩
/-- Morphisms in `CylindricOrtholatticeCat I`, wrapping `CylindricOrtholatticeHom`. -/
@[ext] structure Hom {I : Type v} (X Y : CylindricOrtholatticeCat.{u, v} I) : Type u where
  /-- Wrap a `CylindricOrtholatticeHom` into `CylindricOrtholatticeCat.Hom`. -/
  mk ::
  /-- Underlying `CylindricOrtholatticeHom`. -/
  hom' : CylindricOrtholatticeHom I X Y
/-- `Category` instance on `CylindricOrtholatticeCat I`. -/
instance instCategory (I : Type v) :
    Category.{u, max (u + 1) v} (CylindricOrtholatticeCat.{u, v} I) where
  Hom := Hom; id X := ⟨CylindricOrtholatticeHom.id I X⟩; comp f g := ⟨g.hom'.comp f.hom'⟩
/-- `ConcreteCategory` instance on `CylindricOrtholatticeCat I`. -/
instance instConcreteCategory (I : Type v) :
    ConcreteCategory.{u} (CylindricOrtholatticeCat.{u, v} I)
      (fun X Y ↦ CylindricOrtholatticeHom I X Y) where
  hom f := f.hom'; ofHom f := ⟨f⟩
/-- Extract the underlying `CylindricOrtholatticeHom` from a morphism in
`CylindricOrtholatticeCat I`. -/
abbrev Hom.hom {I : Type v} {X Y : CylindricOrtholatticeCat.{u, v} I} (f : X ⟶ Y) :
    CylindricOrtholatticeHom I X Y :=
  ConcreteCategory.hom (C := CylindricOrtholatticeCat.{u, v} I) f
/-- Bundle a `CylindricOrtholatticeHom` as a morphism in `CylindricOrtholatticeCat I`. -/
abbrev ofHom {I : Type v} {X Y : Type u} [CylindricOrtholattice I X]
    [CylindricOrtholattice I Y] (f : CylindricOrtholatticeHom I X Y) :
    of (I := I) X ⟶ of (I := I) Y :=
  ConcreteCategory.ofHom (C := CylindricOrtholatticeCat.{u, v} I)
    (X := of (I := I) X) (Y := of (I := I) Y) f
/-- Pointwise extensionality for morphisms in `CylindricOrtholatticeCat I`. -/
@[ext] theorem ext {I : Type v} {X Y : CylindricOrtholatticeCat.{u, v} I} {f g : X ⟶ Y}
    (w : ∀ x : X, f x = g x) : f = g := ConcreteCategory.hom_ext _ _ w
@[simp] theorem hom_id {I : Type v} {X : CylindricOrtholatticeCat.{u, v} I} :
    Hom.hom (𝟙 X) = CylindricOrtholatticeHom.id I X := rfl
@[simp] theorem hom_comp {I : Type v} {X Y Z : CylindricOrtholatticeCat.{u, v} I}
    (f : X ⟶ Y) (g : Y ⟶ Z) : Hom.hom (f ≫ g) = (Hom.hom g).comp (Hom.hom f) := rfl
@[simp] theorem hom_ofHom {I : Type v} {X Y : Type u} [CylindricOrtholattice I X]
    [CylindricOrtholattice I Y] (f : CylindricOrtholatticeHom I X Y) :
    Hom.hom (ofHom f) = f := rfl
/-- Construct an isomorphism `X ≅ Y` in `CylindricOrtholatticeCat I` from a
`CylindricOrtholatticeEquiv`. -/
@[simps] def Iso.mk {I : Type v} {X Y : CylindricOrtholatticeCat.{u, v} I}
    (e : CylindricOrtholatticeEquiv I X Y) : X ≅ Y where
  hom := ConcreteCategory.ofHom e.toCylindricOrtholatticeHom
  inv := ConcreteCategory.ofHom e.symm.toCylindricOrtholatticeHom
  hom_inv_id := Hom.ext (CylindricOrtholatticeEquiv.symm_comp_toCylindricOrtholatticeHom e)
  inv_hom_id := Hom.ext (CylindricOrtholatticeEquiv.toCylindricOrtholatticeHom_comp_symm e)
end CylindricOrtholatticeCat

end Papers.arxiv_2507_17715
