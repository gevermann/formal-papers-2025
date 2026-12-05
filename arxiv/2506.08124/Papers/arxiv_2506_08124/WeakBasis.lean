module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, Elena Caviglia, Luca
   Mesiti, "Primitive quantales", arXiv:2506.08124, https://arxiv.org/abs/2506.08124. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Order.Atoms
public import Mathlib.RingTheory.Ideal.Defs
public import Papers.arxiv_2506_08124.QuantaleModules

import Mathlib.Data.Set.Finite.Basic
import Mathlib.RingTheory.Int.Basic

/-!
# Endomorphism Quantales and Weak Bases of Quantale Modules

This file formalizes the quantale of endomorphisms of a module over a unital quantale, its
canonical evaluation action, weak bases and bases of quantale modules, unique extension of
assignments on a weak basis to module endomorphisms, the counterexample showing that the ideal
lattice of the integers admits no weak basis over the truth-value quantale, and the weak-basis
structure of atomistic frames and powersets under standard Lean axioms, following Goswami,
Caviglia, and Mesiti, *Primitive quantales* (`arXiv:2506.08124`).

## Main declarations

- `Papers.arxiv_2506_08124.QuantaleModuleHom.instCompleteLattice`,
  `Papers.arxiv_2506_08124.QuantaleModuleHom.instMonoid`,
  `Papers.arxiv_2506_08124.QuantaleModuleHom.instIsQuantale`: complete lattice structure on
  `QuantaleModuleHom Q M N` and unital quantale structure on `QuantaleModuleHom Q M M`.
- `Papers.arxiv_2506_08124.moduleEndSubquantale`,
  `Papers.arxiv_2506_08124.moduleEndEquivSubquantale`: realization of `QuantaleModuleHom Q M M`
  as a subquantale of `sSupHom M M`.
- `Papers.arxiv_2506_08124.instMulActionQuantaleModuleEnd`,
  `Papers.arxiv_2506_08124.instIsQuantaleModuleEnd`: canonical evaluation module structure of `M`
  over `QuantaleModuleHom Q M M`.
- `Papers.arxiv_2506_08124.IsWeakBasis`, `Papers.arxiv_2506_08124.IsBasis`,
  `Papers.arxiv_2506_08124.HasWeakBasis`, `Papers.arxiv_2506_08124.HasBasis`: weak bases and
  bases of `Q`-modules, coordinate representation `IsWeakBasis.repr` as a `Q`-module isomorphism
  `QuantaleModuleEquiv Q M (I → Q)`, and universe-polymorphic `HasWeakBasis` / `HasBasis`
  predicates.
- `Papers.arxiv_2506_08124.IsWeakBasis.extend`,
  `Papers.arxiv_2506_08124.IsWeakBasis.extend_apply_basis`,
  `Papers.arxiv_2506_08124.IsWeakBasis.eq_extend_of_forall_apply_eq`: unique extension of any
  assignment `I → M` on a weak basis to a `Q`-module endomorphism of `M`.
- `Papers.arxiv_2506_08124.isWeakBasis_truthQuantale_iff`,
  `Papers.arxiv_2506_08124.not_hasWeakBasis_ideal_int`,
  `Papers.arxiv_2506_08124.not_hasBasis_ideal_int`: subset-join characterization of weak bases
  over `TruthQuantale` and proof that `Ideal ℤ` has neither a weak basis nor a basis over
  `TruthQuantale`.
- `Papers.arxiv_2506_08124.isWeakBasis_atoms`,
  `Papers.arxiv_2506_08124.hasWeakBasis_of_isAtomistic`,
  `Papers.arxiv_2506_08124.isWeakBasis_singleton_set`,
  `Papers.arxiv_2506_08124.isWeakBasis_singleton_ofFrame_set`: weak bases of atomistic frames and
  powerset quantales over `TruthQuantale`.

## Source correspondence

Corresponds to `paper.tex`, Section `\label{dtq}` (lines 359--425):
- `\label{propendqm}` (lines 359--369): `QuantaleModuleHom.instCompleteLattice`,
  `QuantaleModuleHom.instMonoid`, `QuantaleModuleHom.instIsQuantale`, `moduleEndSubquantale`,
  `moduleEndEquivSubquantale`, `instMulActionQuantaleModuleEnd`, `instIsQuantaleModuleEnd`.
- Lines 373--378: `IsWeakBasis`, `isWeakBasis_iff_existsUnique_coeff`,
  `isWeakBasis_iff_bijective_iSupSmul`, `IsWeakBasis.repr`, `IsBasis`,
  `isBasis_iff_existsUnique_finite_coeff`, `HasWeakBasis`, `HasBasis`.
- `\label{propbasis}` (lines 380--387): `IsWeakBasis.extend`, `IsWeakBasis.extend_apply_basis`,
  `IsWeakBasis.eq_extend_of_forall_apply_eq`, `IsWeakBasis.existsUnique_hom`.
- `\label{remlackbasis}`, `\label{exalackbasis}`
  (lines 389--401): `isWeakBasis_truthQuantale_iff`, `isBasis_truthQuantale_iff`,
  `not_hasWeakBasis_ideal_int`, `not_hasBasis_ideal_int`.
- `\label{propatomic}` and lines 405--424: `isWeakBasis_atoms`, `hasWeakBasis_of_isAtomistic`,
  `isWeakBasis_singleton_set`, `hasWeakBasis_set`, `isBasis_singleton_set`,
  `hasBasis_set_of_finite`, `isWeakBasis_singleton_ofFrame_set`, `hasWeakBasis_ofFrame_set`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped PaperLib.sSupHom Papers.arxiv_2506_08124

namespace Papers.arxiv_2506_08124

/-! ### Module Endomorphism Quantale and Evaluation Module -/

namespace QuantaleModuleHom

section Lattice

variable {Q M N K : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
  [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
  [CompleteLattice N] [MulAction Q N] [IsQuantaleModule Q N]
  [CompleteLattice K] [MulAction Q K] [IsQuantaleModule Q K]

/-- Associativity of composition of `Q`-module homomorphisms. -/
lemma comp_assoc (h : QuantaleModuleHom Q N K) (g : QuantaleModuleHom Q M N)
    (f : QuantaleModuleHom Q M M) : h.comp (g.comp f) = (h.comp g).comp f :=
  ext fun _ ↦ rfl

@[simp] lemma id_comp (f : QuantaleModuleHom Q M N) : (QuantaleModuleHom.id Q N).comp f = f :=
  ext fun _ ↦ rfl

@[simp] lemma comp_id (f : QuantaleModuleHom Q M N) : f.comp (QuantaleModuleHom.id Q M) = f :=
  ext fun _ ↦ rfl

/-- Pointwise supremum of a family of `Q`-module homomorphisms. -/
def supSet (S : Set (QuantaleModuleHom Q M N)) : QuantaleModuleHom Q M N where
  toFun m := ⨆ f ∈ S, f m
  map_sSup' T := by
    apply le_antisymm
    · refine iSup₂_le fun f hf ↦ ?_
      rw [map_sSup]
      refine sSup_le ?_
      rintro _ ⟨x, hx, rfl⟩
      exact (le_iSup₂ (f := fun (g : QuantaleModuleHom Q M N) (_ : g ∈ S) ↦ g x) f hf).trans
        (le_sSup ⟨x, hx, rfl⟩)
    · refine sSup_le ?_
      rintro _ ⟨x, hx, rfl⟩
      refine iSup₂_le fun f hf ↦ ?_
      have hfx : f x ≤ f (sSup T) := by rw [map_sSup]; exact le_sSup ⟨x, hx, rfl⟩
      exact hfx.trans
        (le_iSup₂ (f := fun (g : QuantaleModuleHom Q M N) (_ : g ∈ S) ↦ g (sSup T)) f hf)
  map_smul' a m := by
    change (⨆ f ∈ S, f (a • m)) = a • ⨆ f ∈ S, f m
    simp only [map_smul, smul_iSup]

/-- Complete lattice structure on `QuantaleModuleHom Q M N` with pointwise suprema and induced
infima. -/
instance instCompleteLattice : CompleteLattice (QuantaleModuleHom Q M N) where
  __ := (inferInstance : PartialOrder (QuantaleModuleHom Q M N))
  __ := (inferInstance : OrderBot (QuantaleModuleHom Q M N))
  top := supSet Set.univ
  le_top f m := le_iSup₂
    (f := fun (g : QuantaleModuleHom Q M N)
      (_ : g ∈ (Set.univ : Set (QuantaleModuleHom Q M N))) ↦ g m) f trivial
  sup f g :=
    { tosSupHom := f.tosSupHom ⊔ g.tosSupHom
      map_smul' a m := by
        change f (a • m) ⊔ g (a • m) = a • (f m ⊔ g m)
        rw [map_smul, map_smul, smul_sup] }
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ hfh hgh m := sup_le (hfh m) (hgh m)
  inf f g := supSet {h : QuantaleModuleHom Q M N | h ≤ f ∧ h ≤ g}
  inf_le_left _ _ m := iSup₂_le fun _ hh ↦ hh.1 m
  inf_le_right _ _ m := iSup₂_le fun _ hh ↦ hh.2 m
  le_inf h f g hhf hhg m :=
    le_iSup₂ (f := fun (k : QuantaleModuleHom Q M N) (_ : k ≤ f ∧ k ≤ g) ↦ k m) h ⟨hhf, hhg⟩
  sSup := supSet
  isLUB_sSup S := ⟨fun f hf m ↦
      le_iSup₂ (f := fun (g : QuantaleModuleHom Q M N) (_ : g ∈ S) ↦ g m) f hf,
    fun _ hg m ↦ iSup₂_le fun f hf ↦ hg hf m⟩
  sInf S := supSet {h : QuantaleModuleHom Q M N | ∀ f ∈ S, h ≤ f}
  isGLB_sInf S := ⟨fun f hf m ↦ iSup₂_le fun _ hh ↦ hh f hf m,
    fun h hh m ↦
      le_iSup₂ (f := fun (k : QuantaleModuleHom Q M N) (_ : ∀ f ∈ S, k ≤ f) ↦ k m) h hh⟩

@[simp, grind =] lemma sSup_apply (S : Set (QuantaleModuleHom Q M N)) (m : M) :
    sSup S m = ⨆ f ∈ S, f m := rfl
@[simp, grind =] lemma sup_apply (f g : QuantaleModuleHom Q M N) (m : M) :
    (f ⊔ g) m = f m ⊔ g m := rfl
@[simp, grind =] lemma iSup_apply {ι : Sort*} (f : ι → QuantaleModuleHom Q M N) (m : M) :
    (⨆ i, f i) m = ⨆ i, f i m := by rw [iSup, sSup_apply, iSup_range]

end Lattice

section EndQuantale

variable {Q M : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
  [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]

/-- Monoid structure on `QuantaleModuleHom Q M M` with multiplication given by composition and
identity given by `QuantaleModuleHom.id Q M`. -/
instance instMonoid : Monoid (QuantaleModuleHom Q M M) where
  mul := QuantaleModuleHom.comp
  one := QuantaleModuleHom.id Q M
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

@[simp, grind =] lemma mul_apply (f g : QuantaleModuleHom Q M M) (m : M) :
    (f * g) m = f (g m) := rfl
@[simp, grind =] lemma one_apply (m : M) : (1 : QuantaleModuleHom Q M M) m = m := rfl

/-- The endomorphisms `QuantaleModuleHom Q M M` of a `Q`-module `M` form a unital quantale under
composition and pointwise suprema. -/
instance instIsQuantale : IsQuantale (QuantaleModuleHom Q M M) where
  mul_sSup_distrib _ _ := by ext; simp [map_iSup]
  sSup_mul_distrib _ _ := by ext; simp

/-- The endomorphism quantale of a nontrivial `Q`-module is nontrivial. -/
instance instNontrivial [Nontrivial M] : Nontrivial (QuantaleModuleHom Q M M) :=
  ⟨⟨1, ⊥, fun h ↦ top_ne_bot (congrArg (fun f : QuantaleModuleHom Q M M ↦ f ⊤) h)⟩⟩

end EndQuantale

end QuantaleModuleHom

section EndSubquantaleAndAction

private lemma sSupHom_sSup_apply {M N : Type*} [CompleteLattice M] [CompleteLattice N]
    (S : Set (sSupHom M N)) (m : M) : (sSup S) m = ⨆ f ∈ S, f m := by
  let g : sSupHom M N :=
    { toFun := fun x ↦ ⨆ f ∈ S, f x
      map_sSup' := fun T ↦ by
        apply le_antisymm
        · refine iSup₂_le fun f hf ↦ ?_
          rw [map_sSup]
          refine sSup_le ?_
          rintro _ ⟨x, hx, rfl⟩
          exact (le_iSup₂ (f := fun (h : sSupHom M N) (_ : h ∈ S) ↦ h x) f hf).trans
            (le_sSup ⟨x, hx, rfl⟩)
        · refine sSup_le ?_
          rintro _ ⟨x, hx, rfl⟩
          refine iSup₂_le fun f hf ↦ ?_
          have hfx : f x ≤ f (sSup T) := by rw [map_sSup]; exact le_sSup ⟨x, hx, rfl⟩
          exact hfx.trans
            (le_iSup₂ (f := fun (h : sSupHom M N) (_ : h ∈ S) ↦ h (sSup T)) f hf) }
  refine le_antisymm ?_ (iSup₂_le fun f hf ↦ le_sSup hf m)
  exact (sSup_le (fun f hf x ↦
    le_iSup₂ (f := fun (h : sSupHom M N) (_ : h ∈ S) ↦ h x) f hf) : sSup S ≤ g) m

/-- The `Q`-module endomorphisms of `M` realized as a subquantale of the join-endomorphism quantale
`sSupHom M M`. -/
def moduleEndSubquantale (Q M : Type*) [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M] : Subquantale (sSupHom M M) where
  carrier := {f : sSupHom M M | ∀ (a : Q) (m : M), f (a • m) = a • f m}
  one_mem' _ _ := rfl
  mul_mem' hf hg a m := by rw [PaperLib.sSupHom.mul_apply, hg a m, hf a _]; rfl
  sSup_mem' {S} hS a m := by
    rw [sSupHom_sSup_apply, sSupHom_sSup_apply]; simp_rw [smul_iSup]
    exact iSup_congr fun f ↦ iSup_congr fun hf ↦ hS hf a m

@[simp, grind =]
lemma mem_moduleEndSubquantale {Q M : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M] {f : sSupHom M M} :
    f ∈ moduleEndSubquantale Q M ↔ ∀ (a : Q) (m : M), f (a • m) = a • f m := Iff.rfl

/-- Canonical quantale isomorphism between `QuantaleModuleHom Q M M` and the subquantale
`moduleEndSubquantale Q M` of `sSupHom M M`. -/
def moduleEndEquivSubquantale (Q M : Type*) [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M] :
    QuantaleEquiv (QuantaleModuleHom Q M M) (moduleEndSubquantale Q M) where
  toFun f := ⟨f.tosSupHom, f.map_smul'⟩
  invFun g := ⟨g.1, g.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_rel_iff' := Iff.rfl

@[simp]
lemma coe_moduleEndEquivSubquantale_apply {Q M : Type*} [Monoid Q] [CompleteLattice Q]
    [IsQuantale Q] [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
    (f : QuantaleModuleHom Q M M) :
    (moduleEndEquivSubquantale Q M f : sSupHom M M) = f.tosSupHom := rfl

@[simp]
lemma moduleEndEquivSubquantale_symm_apply {Q M : Type*} [Monoid Q] [CompleteLattice Q]
    [IsQuantale Q] [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
    (g : moduleEndSubquantale Q M) (m : M) :
    (moduleEndEquivSubquantale Q M).symm g m = (g : sSupHom M M) m := rfl

/-- Canonical evaluation `MulAction` of `QuantaleModuleHom Q M M` on `M`. -/
instance instMulActionQuantaleModuleEnd {Q M : Type*} [Monoid Q] [CompleteLattice Q]
    [IsQuantale Q] [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M] :
    MulAction (QuantaleModuleHom Q M M) M where
  smul f m := f m
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp, grind =]
lemma moduleEnd_smul_def {Q M : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
    (f : QuantaleModuleHom Q M M) (m : M) : f • m = f m := rfl

/-- Every `Q`-module `M` is a module over its endomorphism quantale `QuantaleModuleHom Q M M` via
evaluation. -/
instance instIsQuantaleModuleEnd {Q M : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M] :
    IsQuantaleModule (QuantaleModuleHom Q M M) M where
  sSup_smul S m := QuantaleModuleHom.sSup_apply S m
  smul_sSup f T := by rw [moduleEnd_smul_def, map_sSup, sSup_image]; rfl

end EndSubquantaleAndAction

/-! ### Pointwise Product Modules and Linear-Combination Homomorphisms -/

section ProductModule

/-- Pointwise `Q`-module structure on an indexed product `∀ i, N i` of `Q`-modules. -/
instance instIsQuantaleModulePi {Q : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    {I : Type*} {N : I → Type*} [∀ i, CompleteLattice (N i)] [∀ i, MulAction Q (N i)]
    [∀ i, IsQuantaleModule Q (N i)] : IsQuantaleModule Q (∀ i, N i) where
  sSup_smul S f := by
    ext i
    rw [Pi.smul_apply, IsQuantaleModule.sSup_smul]
    simp only [iSup_apply, Pi.smul_apply]
  smul_sSup a T := by
    ext i
    rw [Pi.smul_apply, sSup_apply, smul_iSup]
    simp only [iSup_apply, Pi.smul_apply, iSup_subtype]

/-- Over a subsingleton quantale `Q`, every `Q`-module is a subsingleton. -/
lemma subsingleton_of_subsingleton_quantale (Q M : Type*) [Monoid Q] [CompleteLattice Q]
    [IsQuantale Q] [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M] [Subsingleton Q] :
    Subsingleton M :=
  ⟨fun x y ↦ by
    have hx : x = ⊥ := by rw [← one_smul Q x, Subsingleton.elim (1 : Q) ⊥, bot_smul]
    have hy : y = ⊥ := by rw [← one_smul Q y, Subsingleton.elim (1 : Q) ⊥, bot_smul]
    exact hx.trans hy.symm⟩

/-- The canonical `Q`-module homomorphism `(I → Q) → M` sending a family of scalars `c` to the
arbitrary join `⨆ i : I, c i • t i`. -/
def iSupSmul (Q : Type*) [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    {M : Type*} [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
    {I : Type*} (t : I → M) : QuantaleModuleHom Q (I → Q) M where
  toFun c := ⨆ i : I, c i • t i
  map_sSup' S := by
    apply le_antisymm
    · refine iSup_le fun i ↦ ?_
      rw [sSup_apply, iSup_smul]
      exact iSup_le fun ⟨c, hcS⟩ ↦
        (le_iSup (fun j : I ↦ c j • t j) i).trans (le_sSup ⟨c, hcS, rfl⟩)
    · refine sSup_le ?_
      rintro _ ⟨c, hcS, rfl⟩
      have hle : c ≤ sSup S := le_sSup hcS
      exact iSup_mono fun i ↦ smul_mono_left (hle i) (t i)
  map_smul' a c := by
    change (⨆ i : I, (a * c i) • t i) = a • ⨆ i : I, c i • t i
    rw [smul_iSup]
    exact iSup_congr fun i ↦ mul_smul a (c i) (t i)

@[simp, grind =]
lemma iSupSmul_apply {Q M I : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M] (t : I → M) (c : I → Q) :
    iSupSmul Q t c = ⨆ i : I, c i • t i := rfl

end ProductModule

/-! ### Weak Bases and Bases of Quantale Modules -/

/-- A family `t : I → M` in a `Q`-module `M` is a *weak basis* if every `m : M` can be written in a
unique way as an arbitrary join `⨆ j : J, (α j : Q) • t j.1` with `J : Set I` and nonzero scalars
`α : J → {a : Q // a ≠ ⊥}`. -/
def IsWeakBasis (Q : Type*) [Bot Q] {M : Type*} [CompleteLattice M] [SMul Q M] {I : Type*}
    (t : I → M) : Prop :=
  ∀ m : M, ∃! p : Sigma (fun J : Set I ↦ J → {a : Q // a ≠ ⊥}),
    m = ⨆ j : p.1, (p.2 j : Q) • t j.1

lemma isWeakBasis_def (Q : Type*) [Bot Q] {M : Type*} [CompleteLattice M] [SMul Q M] {I : Type*}
    (t : I → M) :
    IsWeakBasis Q t = ∀ m : M, ∃! p : Sigma (fun J : Set I ↦ J → {a : Q // a ≠ ⊥}),
      m = ⨆ j : p.1, (p.2 j : Q) • t j.1 := rfl

/-- A family `t : I → M` is a *basis* of `M` over `Q` if it is a weak basis and every nonzero
support set occurring in the representation of an element of `M` is finite. -/
def IsBasis (Q : Type*) [Bot Q] {M : Type*} [CompleteLattice M] [SMul Q M] {I : Type*}
    (t : I → M) : Prop :=
  IsWeakBasis Q t ∧
    ∀ (m : M) (p : Sigma (fun J : Set I ↦ J → {a : Q // a ≠ ⊥})),
      m = (⨆ j : p.1, (p.2 j : Q) • t j.1) → p.1.Finite

lemma isBasis_def (Q : Type*) [Bot Q] {M : Type*} [CompleteLattice M] [SMul Q M] {I : Type*}
    (t : I → M) :
    IsBasis Q t = (IsWeakBasis Q t ∧
      ∀ (m : M) (p : Sigma (fun J : Set I ↦ J → {a : Q // a ≠ ⊥})),
        m = (⨆ j : p.1, (p.2 j : Q) • t j.1) → p.1.Finite) := rfl

/-- A `Q`-module `M` *has a weak basis* if some subset `B : Set M` forms a weak basis under
inclusion. -/
def HasWeakBasis (Q M : Type*) [Bot Q] [CompleteLattice M] [SMul Q M] : Prop :=
  ∃ B : Set M, IsWeakBasis Q (Subtype.val : B → M)

lemma hasWeakBasis_def (Q M : Type*) [Bot Q] [CompleteLattice M] [SMul Q M] :
    HasWeakBasis Q M = ∃ B : Set M, IsWeakBasis Q (Subtype.val : B → M) := rfl

/-- A `Q`-module `M` *has a basis* if some subset `B : Set M` forms a basis under inclusion. -/
def HasBasis (Q M : Type*) [Bot Q] [CompleteLattice M] [SMul Q M] : Prop :=
  ∃ B : Set M, IsBasis Q (Subtype.val : B → M)

lemma hasBasis_def (Q M : Type*) [Bot Q] [CompleteLattice M] [SMul Q M] :
    HasBasis Q M = ∃ B : Set M, IsBasis Q (Subtype.val : B → M) := rfl

/-- Every basis is a weak basis. -/
lemma IsBasis.isWeakBasis {Q M I : Type*} [Bot Q] [CompleteLattice M] [SMul Q M]
    {t : I → M} (hb : IsBasis Q t) : IsWeakBasis Q t := hb.1

/-- Over a finite index type `I`, every weak basis is automatically a basis. -/
lemma IsWeakBasis.isBasis_of_finite {Q M I : Type*} [Bot Q] [CompleteLattice M] [SMul Q M]
    [Finite I] {t : I → M} (ht : IsWeakBasis Q t) : IsBasis Q t :=
  ⟨ht, fun _ p _ ↦ Set.toFinite p.1⟩

/-- Every module with a basis has a weak basis. -/
lemma HasBasis.hasWeakBasis {Q M : Type*} [Bot Q] [CompleteLattice M] [SMul Q M]
    (h : HasBasis Q M) : HasWeakBasis Q M :=
  let ⟨B, hB⟩ := h; ⟨B, hB.isWeakBasis⟩

private lemma sigma_support_ext {Q I : Type*} [Bot Q]
    {p q : Sigma (fun J : Set I ↦ J → {a : Q // a ≠ ⊥})}
    (hJ : p.1 = q.1)
    (hval : ∀ (i : I) (hp : i ∈ p.1) (hq : i ∈ q.1), (p.2 ⟨i, hp⟩ : Q) = (q.2 ⟨i, hq⟩ : Q)) :
    p = q := by
  rcases p with ⟨Jp, αp⟩; rcases q with ⟨Jq, αq⟩
  dsimp at hJ hval; subst hJ; congr
  funext ⟨i, hi⟩
  exact Subtype.ext (hval i hi hi)

/-- Bijection between support-indexed nonzero scalar families and total scalar families `I → Q`
obtained by extending outside the support by `⊥`. -/
private noncomputable def supportCoeffEquiv (Q I : Type*) [Bot Q] :
    Sigma (fun J : Set I ↦ J → {a : Q // a ≠ ⊥}) ≃ (I → Q) where
  toFun p := by classical exact fun i ↦ if hi : i ∈ p.1 then (p.2 ⟨i, hi⟩ : Q) else ⊥
  invFun c := ⟨{i : I | c i ≠ ⊥}, fun j ↦ ⟨c j.1, j.2⟩⟩
  left_inv p := by
    classical
    refine sigma_support_ext ?_ fun i _ hq ↦ ?_
    · ext i
      simp only [Set.mem_ofPred_eq]
      split_ifs with hi
      · exact ⟨fun _ ↦ hi, fun _ ↦ (p.2 ⟨i, hi⟩).2⟩
      · exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h hi⟩
    · simp [hq]
  right_inv c := by
    classical
    ext i
    by_cases hi : c i = ⊥ <;> simp [hi]

section WeakBasisTheory

variable {Q M N I I' : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
  [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
  [CompleteLattice N] [MulAction Q N] [IsQuantaleModule Q N]

private lemma iSup_supportCoeffEquiv_smul (t : I → M)
    (p : Sigma (fun J : Set I ↦ J → {a : Q // a ≠ ⊥})) :
    (⨆ i : I, supportCoeffEquiv Q I p i • t i) = ⨆ j : p.1, (p.2 j : Q) • t j.1 := by
  classical
  apply le_antisymm
  · refine iSup_le fun i ↦ ?_
    change (if hi : i ∈ p.1 then (p.2 ⟨i, hi⟩ : Q) else ⊥) • t i ≤ _
    split_ifs with hi
    · exact le_iSup (fun j : p.1 ↦ (p.2 j : Q) • t j.1) ⟨i, hi⟩
    · rw [bot_smul]; exact bot_le
  · refine iSup_le fun ⟨i, hi⟩ ↦ ?_
    have hval : supportCoeffEquiv Q I p i = (p.2 ⟨i, hi⟩ : Q) := by
      change (if h : i ∈ p.1 then (p.2 ⟨i, h⟩ : Q) else ⊥) = _
      simp [hi]
    rw [← hval]
    exact le_iSup (fun k : I ↦ supportCoeffEquiv Q I p k • t k) i

/-- Total-coefficient characterization of `IsWeakBasis`: every `m : M` admits a unique total family
of scalars `c : I → Q` with `m = ⨆ i : I, c i • t i`. -/
theorem isWeakBasis_iff_existsUnique_coeff {t : I → M} :
    IsWeakBasis Q t ↔ ∀ m : M, ∃! c : I → Q, m = ⨆ i : I, c i • t i := by
  unfold IsWeakBasis
  refine forall_congr' fun m ↦ ?_
  refine (supportCoeffEquiv Q I).existsUnique_congr fun p ↦ ?_
  rw [iSup_supportCoeffEquiv_smul]

/-- A family `t : I → M` is a weak basis if and only if the linear-combination homomorphism
`iSupSmul Q t : QuantaleModuleHom Q (I → Q) M` is bijective. -/
theorem isWeakBasis_iff_bijective_iSupSmul {t : I → M} :
    IsWeakBasis Q t ↔ Function.Bijective (iSupSmul Q t) := by
  rw [isWeakBasis_iff_existsUnique_coeff, Function.bijective_iff_existsUnique]
  refine forall_congr' fun m ↦ existsUnique_congr fun c ↦ ?_
  rw [iSupSmul_apply, eq_comm]

/-- Coordinate representation associated to a weak basis `ht : IsWeakBasis Q t`, packaged as a
`Q`-module isomorphism `QuantaleModuleEquiv Q M (I → Q)`. -/
noncomputable def IsWeakBasis.repr {t : I → M} (ht : IsWeakBasis Q t) :
    QuantaleModuleEquiv Q M (I → Q) :=
  (QuantaleModuleEquiv.ofBijective (iSupSmul Q t)
    (isWeakBasis_iff_bijective_iSupSmul.mp ht)).symm

/-- Reconstructing `m : M` from its coordinate family `ht.repr m`. -/
@[simp]
lemma IsWeakBasis.iSup_repr_smul {t : I → M} (ht : IsWeakBasis Q t) (m : M) :
    (⨆ i : I, ht.repr m i • t i) = m :=
  (QuantaleModuleEquiv.ofBijective (iSupSmul Q t)
    (isWeakBasis_iff_bijective_iSupSmul.mp ht)).apply_symm_apply m

/-- Uniqueness of coordinates in `ht.repr` on any join expansion `⨆ i : I, c i • t i`. -/
lemma IsWeakBasis.repr_iSup_smul {t : I → M} (ht : IsWeakBasis Q t) (c : I → Q) :
    ht.repr (⨆ i : I, c i • t i) = c :=
  (QuantaleModuleEquiv.ofBijective (iSupSmul Q t)
    (isWeakBasis_iff_bijective_iSupSmul.mp ht)).symm_apply_apply c

/-- If `m = ⨆ i : I, c i • t i`, then `c` equals `ht.repr m`. -/
lemma IsWeakBasis.repr_eq_of_eq {t : I → M} (ht : IsWeakBasis Q t) {m : M} {c : I → Q}
    (h : m = ⨆ i : I, c i • t i) : ht.repr m = c := by subst h; exact ht.repr_iSup_smul c

private lemma iSup_update_bot_smul [DecidableEq I] (t : I → M) (i : I) (a : Q) :
    (⨆ j : I, Function.update (fun _ : I ↦ (⊥ : Q)) i a j • t j) = a • t i := by
  refine le_antisymm (iSup_le fun j ↦ ?_) (le_iSup_of_le i (by simp))
  rcases eq_or_ne j i with rfl | hne <;> simp [*]

/-- Coordinates of a basis element `t i`: `ht.repr (t i)` takes value `1` at `i` and `⊥`
elsewhere. -/
lemma IsWeakBasis.repr_basis [DecidableEq I] {t : I → M} (ht : IsWeakBasis Q t) (i : I) :
    ht.repr (t i) = Function.update (fun _ : I ↦ (⊥ : Q)) i 1 :=
  ht.repr_eq_of_eq (by rw [iSup_update_bot_smul, one_smul])

/-- Over a nontrivial quantale `Q`, every element of a weak basis is distinct from `⊥`. -/
lemma IsWeakBasis.ne_bot [Nontrivial Q] {t : I → M} (ht : IsWeakBasis Q t) (i : I) :
    t i ≠ ⊥ := by
  classical
  intro hbot
  have h1 : ht.repr (t i) i = 1 := by rw [ht.repr_basis i, Function.update_self]
  rw [hbot, map_bot] at h1
  exact one_ne_bot (Q := Q) h1.symm

/-- Over a nontrivial quantale `Q`, any weak basis `t : I → M` is injective. -/
lemma IsWeakBasis.injective [Nontrivial Q] {t : I → M} (ht : IsWeakBasis Q t) :
    Function.Injective t := by
  classical
  intro i₁ i₂ h; by_contra hne
  have hrepr : ht.repr (t i₁) i₁ = ht.repr (t i₂) i₁ := by rw [h]
  rw [ht.repr_basis i₁, ht.repr_basis i₂, Function.update_self, Function.update_of_ne hne] at hrepr
  exact one_ne_bot (Q := Q) hrepr

/-- Total-coefficient characterization of `IsBasis`: `t` is a weak basis and every scalar expansion
of an element of `M` has finite nonzero support. -/
theorem isBasis_iff_existsUnique_finite_coeff {t : I → M} :
    IsBasis Q t ↔
      IsWeakBasis Q t ∧
        ∀ (m : M) (c : I → Q), m = (⨆ i : I, c i • t i) → {i : I | c i ≠ ⊥}.Finite := by
  refine and_congr_right fun _ ↦ ⟨fun hfin m c hm ↦ ?_, fun hfin m p hm ↦ ?_⟩
  · refine hfin m ((supportCoeffEquiv Q I).symm c) ?_
    rwa [← iSup_supportCoeffEquiv_smul, Equiv.apply_symm_apply]
  · have hset : {i : I | supportCoeffEquiv Q I p i ≠ ⊥} = p.1 :=
      congrArg Sigma.fst ((supportCoeffEquiv Q I).left_inv p)
    rw [← hset]
    exact hfin m (supportCoeffEquiv Q I p) (by rwa [iSup_supportCoeffEquiv_smul])

/-- Given `ht : IsWeakBasis Q t`, `t` is a basis if and only if the support of `ht.repr m` is
finite for every `m : M`. -/
theorem IsWeakBasis.isBasis_iff_finite_repr {t : I → M} (ht : IsWeakBasis Q t) :
    IsBasis Q t ↔ ∀ m : M, {i : I | ht.repr m i ≠ ⊥}.Finite := by
  rw [isBasis_iff_existsUnique_finite_coeff]
  refine ⟨fun h m ↦ h.2 m (ht.repr m) (ht.iSup_repr_smul m).symm, fun h ↦ ⟨ht, fun m c hm ↦ ?_⟩⟩
  rw [← ht.repr_eq_of_eq hm]; exact h m

/-- For a basis `hb : IsBasis Q t`, the coordinate support `{i | hb.isWeakBasis.repr m i ≠ ⊥}` is
finite for every `m : M`. -/
lemma IsBasis.finite_support_repr {t : I → M} (hb : IsBasis Q t) (m : M) :
    {i : I | hb.isWeakBasis.repr m i ≠ ⊥}.Finite :=
  (hb.isWeakBasis.isBasis_iff_finite_repr.mp hb) m

/-- Reindexing a weak basis along an equivalence `e : I' ≃ I` preserves `IsWeakBasis`. -/
lemma IsWeakBasis.comp_equiv {t : I → M} (ht : IsWeakBasis Q t) (e : I' ≃ I) :
    IsWeakBasis Q (t ∘ e) := by
  rw [isWeakBasis_iff_bijective_iSupSmul]
  have hcomp : ⇑(iSupSmul Q (t ∘ e)) =
      ⇑(iSupSmul Q t) ∘ ⇑(Equiv.arrowCongr e (Equiv.refl Q)) := by
    ext c'
    change (⨆ i' : I', c' i' • t (e i')) = ⨆ i : I, c' (e.symm i) • t i
    exact e.iSup_congr fun _ ↦ by simp
  rw [hcomp]
  exact (isWeakBasis_iff_bijective_iSupSmul.mp ht).comp (Equiv.bijective _)

lemma isWeakBasis_comp_equiv_iff {t : I → M} (e : I' ≃ I) :
    IsWeakBasis Q (t ∘ e) ↔ IsWeakBasis Q t :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_equiv e.symm, fun h ↦ h.comp_equiv e⟩

/-- Reindexing a basis along an equivalence `e : I' ≃ I` preserves `IsBasis`. -/
lemma IsBasis.comp_equiv {t : I → M} (hb : IsBasis Q t) (e : I' ≃ I) :
    IsBasis Q (t ∘ e) := by
  rw [isBasis_iff_existsUnique_finite_coeff]
  refine ⟨hb.isWeakBasis.comp_equiv e, fun m c' hm ↦ ?_⟩
  have hm' : m = ⨆ i : I, c' (e.symm i) • t i := hm.trans (e.iSup_congr fun _ ↦ by simp)
  have hfin : {i : I | c' (e.symm i) ≠ ⊥}.Finite :=
    (isBasis_iff_existsUnique_finite_coeff.mp hb).2 m (fun i ↦ c' (e.symm i)) hm'
  have himg : e.symm '' {i : I | c' (e.symm i) ≠ ⊥} = {i' : I' | c' i' ≠ ⊥} := by
    ext i'; simp only [Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, hi, heq⟩ ↦ heq ▸ hi, fun hi' ↦ ⟨e i', by simpa using hi', e.symm_apply_apply i'⟩⟩
  exact himg ▸ hfin.image e.symm

lemma isBasis_comp_equiv_iff {t : I → M} (e : I' ≃ I) :
    IsBasis Q (t ∘ e) ↔ IsBasis Q t :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_equiv e.symm, fun h ↦ h.comp_equiv e⟩

/-- Transporting a weak basis along a `Q`-module isomorphism `e : QuantaleModuleEquiv Q M N`. -/
lemma QuantaleModuleEquiv.isWeakBasis_comp (e : QuantaleModuleEquiv Q M N) {t : I → M}
    (ht : IsWeakBasis Q t) : IsWeakBasis Q (e ∘ t) := by
  rw [isWeakBasis_iff_bijective_iSupSmul]
  have hcomp : ⇑(iSupSmul Q (e ∘ t)) = ⇑e ∘ ⇑(iSupSmul Q t) := by
    ext c; change (⨆ i : I, c i • e (t i)) = e (⨆ i : I, c i • t i)
    rw [map_iSup]; exact iSup_congr fun i ↦ (map_smul e (c i) (t i)).symm
  rw [hcomp]
  exact (EquivLike.bijective e).comp (isWeakBasis_iff_bijective_iSupSmul.mp ht)

lemma QuantaleModuleEquiv.isWeakBasis_comp_iff (e : QuantaleModuleEquiv Q M N) {t : I → M} :
    IsWeakBasis Q (e ∘ t) ↔ IsWeakBasis Q t :=
  ⟨fun h ↦ by simpa [Function.comp_def] using (QuantaleModuleEquiv.symm e).isWeakBasis_comp h,
    e.isWeakBasis_comp⟩

/-- Transporting a basis along a `Q`-module isomorphism `e : QuantaleModuleEquiv Q M N`. -/
lemma QuantaleModuleEquiv.isBasis_comp (e : QuantaleModuleEquiv Q M N) {t : I → M}
    (hb : IsBasis Q t) : IsBasis Q (e ∘ t) := by
  rw [isBasis_iff_existsUnique_finite_coeff]
  refine ⟨e.isWeakBasis_comp hb.isWeakBasis, fun n c hn ↦ ?_⟩
  have hm : QuantaleModuleEquiv.symm e n = ⨆ i : I, c i • t i := by
    apply EquivLike.injective e; rw [e.apply_symm_apply, hn, map_iSup]
    exact iSup_congr fun i ↦ (map_smul e (c i) (t i)).symm
  exact (isBasis_iff_existsUnique_finite_coeff.mp hb).2 (QuantaleModuleEquiv.symm e n) c hm

lemma QuantaleModuleEquiv.isBasis_comp_iff (e : QuantaleModuleEquiv Q M N) {t : I → M} :
    IsBasis Q (e ∘ t) ↔ IsBasis Q t :=
  ⟨fun h ↦ by simpa [Function.comp_def] using (QuantaleModuleEquiv.symm e).isBasis_comp h,
    e.isBasis_comp⟩

private lemma isBasis_empty_of_subsingleton [Subsingleton Q] :
    IsBasis Q (Subtype.val : (∅ : Set M) → M) := by
  have : Subsingleton M := subsingleton_of_subsingleton_quantale Q M
  refine IsWeakBasis.isBasis_of_finite (isWeakBasis_iff_bijective_iSupSmul.mpr ?_)
  exact ⟨fun _ _ _ ↦ funext fun x ↦ x.2.elim, fun _ ↦ ⟨fun x ↦ x.2.elim, Subsingleton.elim _ _⟩⟩

/-- Any indexed weak basis `t : I → M` (with `I` in any universe) witnesses `HasWeakBasis Q M`. -/
theorem IsWeakBasis.hasWeakBasis {t : I → M} (ht : IsWeakBasis Q t) : HasWeakBasis Q M := by
  classical
  by_cases hQ : Nontrivial Q
  · let e : Set.range t ≃ I := (Equiv.ofInjective t ht.injective).symm
    have hcoe : (Subtype.val : Set.range t → M) = t ∘ e := by
      ext x; change x.1 = t ((Equiv.ofInjective t ht.injective).symm x)
      exact ((Equiv.ofInjective t ht.injective).apply_symm_apply x).symm |> congrArg Subtype.val
    exact ⟨Set.range t, hcoe ▸ ht.comp_equiv e⟩
  · rw [not_nontrivial_iff_subsingleton] at hQ
    exact ⟨∅, (isBasis_empty_of_subsingleton (Q := Q) (M := M)).isWeakBasis⟩

/-- Any indexed basis `t : I → M` (with `I` in any universe) witnesses `HasBasis Q M`. -/
theorem IsBasis.hasBasis {t : I → M} (hb : IsBasis Q t) : HasBasis Q M := by
  classical
  by_cases hQ : Nontrivial Q
  · let e : Set.range t ≃ I := (Equiv.ofInjective t hb.isWeakBasis.injective).symm
    have hcoe : (Subtype.val : Set.range t → M) = t ∘ e := by
      ext x; change x.1 = t ((Equiv.ofInjective t hb.isWeakBasis.injective).symm x)
      exact ((Equiv.ofInjective t hb.isWeakBasis.injective).apply_symm_apply x).symm
        |> congrArg Subtype.val
    exact ⟨Set.range t, hcoe ▸ hb.comp_equiv e⟩
  · rw [not_nontrivial_iff_subsingleton] at hQ
    exact ⟨∅, isBasis_empty_of_subsingleton (Q := Q) (M := M)⟩

/-- `HasWeakBasis` is preserved along `Q`-module isomorphisms. -/
lemma QuantaleModuleEquiv.hasWeakBasis (e : QuantaleModuleEquiv Q M N) (h : HasWeakBasis Q M) :
    HasWeakBasis Q N :=
  let ⟨_, hB⟩ := h; (e.isWeakBasis_comp hB).hasWeakBasis

lemma QuantaleModuleEquiv.hasWeakBasis_iff (e : QuantaleModuleEquiv Q M N) :
    HasWeakBasis Q M ↔ HasWeakBasis Q N :=
  ⟨e.hasWeakBasis, (QuantaleModuleEquiv.symm e).hasWeakBasis⟩

/-- `HasBasis` is preserved along `Q`-module isomorphisms. -/
lemma QuantaleModuleEquiv.hasBasis (e : QuantaleModuleEquiv Q M N) (h : HasBasis Q M) :
    HasBasis Q N :=
  let ⟨_, hB⟩ := h; (e.isBasis_comp hB).hasBasis

lemma QuantaleModuleEquiv.hasBasis_iff (e : QuantaleModuleEquiv Q M N) :
    HasBasis Q M ↔ HasBasis Q N :=
  ⟨e.hasBasis, (QuantaleModuleEquiv.symm e).hasBasis⟩

end WeakBasisTheory

section StandardBases

/-- The single-element family `fun _ : Unit ↦ (1 : Q)` is a basis of `Q` over itself. -/
lemma isBasis_unit_one_self (Q : Type*) [Monoid Q] [CompleteLattice Q] [IsQuantale Q] :
    IsBasis Q (fun _ : Unit ↦ (1 : Q)) := by
  refine IsWeakBasis.isBasis_of_finite (isWeakBasis_iff_existsUnique_coeff.mpr fun a ↦ ?_)
  refine ⟨fun _ ↦ a, by change a = ⨆ _ : Unit, a * 1; simp, fun c hc ↦ ?_⟩
  ext ⟨⟩; simpa using hc.symm

/-- Every unital quantale `Q` has a basis `{1}` as a left module over itself. -/
lemma hasBasis_self (Q : Type*) [Monoid Q] [CompleteLattice Q] [IsQuantale Q] : HasBasis Q Q :=
  (isBasis_unit_one_self Q).hasBasis

/-- Every unital quantale `Q` has a weak basis as a left module over itself. -/
lemma hasWeakBasis_self (Q : Type*) [Monoid Q] [CompleteLattice Q] [IsQuantale Q] :
    HasWeakBasis Q Q :=
  (hasBasis_self Q).hasWeakBasis

end StandardBases

/-! ### Extending Weak Basis Assignments to Module Endomorphisms -/

section Extend

variable {Q M I : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
  [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]

/-- Canonical extension of an assignment `m : I → M` on a weak basis `t : I → M` to a `Q`-module
endomorphism `QuantaleModuleHom Q M M`, sending `n ↦ ⨆ i : I, ht.repr n i • m i`. -/
noncomputable def IsWeakBasis.extend {t : I → M} (ht : IsWeakBasis Q t) (m : I → M) :
    QuantaleModuleHom Q M M :=
  (iSupSmul Q m).comp ht.repr.toQuantaleModuleHom

lemma IsWeakBasis.extend_apply {t : I → M} (ht : IsWeakBasis Q t) (m : I → M) (n : M) :
    ht.extend m n = ⨆ i : I, ht.repr n i • m i := rfl

/-- Evaluating `ht.extend m` at the `i`-th weak-basis element returns `m i`. -/
@[simp]
lemma IsWeakBasis.extend_apply_basis {t : I → M} (ht : IsWeakBasis Q t) (m : I → M) (i : I) :
    ht.extend m (t i) = m i := by
  classical
  rw [ht.extend_apply, ht.repr_basis i, iSup_update_bot_smul, one_smul]

/-- Uniqueness of the extension: any `Q`-module endomorphism `f` satisfying `f (t i) = m i` for all
`i : I` equals `ht.extend m`. -/
theorem IsWeakBasis.eq_extend_of_forall_apply_eq {t : I → M} (ht : IsWeakBasis Q t) {m : I → M}
    {f : QuantaleModuleHom Q M M} (hf : ∀ i : I, f (t i) = m i) : f = ht.extend m := by
  ext n
  conv_lhs => rw [← ht.iSup_repr_smul n]
  rw [map_iSup, ht.extend_apply]
  exact iSup_congr fun i ↦ by rw [map_smul, hf i]

/-- Universal property of a weak basis for endomorphisms: every assignment `m : I → M` extends
uniquely to `f : QuantaleModuleHom Q M M` with `∀ i, f (t i) = m i`. -/
theorem IsWeakBasis.existsUnique_hom {t : I → M} (ht : IsWeakBasis Q t) (m : I → M) :
    ∃! f : QuantaleModuleHom Q M M, ∀ i : I, f (t i) = m i :=
  ⟨ht.extend m, ht.extend_apply_basis m, fun _ hf ↦ ht.eq_extend_of_forall_apply_eq hf⟩

end Extend

/-! ### Weak Bases Over `TruthQuantale` and the `Ideal ℤ` Counterexample -/

section TruthQuantaleBases

/-- Any order isomorphism between complete lattices upgrades to a `TruthQuantale`-module
isomorphism. -/
def OrderIso.toTruthQuantaleModuleEquiv {M N : Type*} [CompleteLattice M] [CompleteLattice N]
    (e : M ≃o N) : QuantaleModuleEquiv TruthQuantale M N where
  toRelIso := e
  map_smul' q m := by
    change e (q • m) = q • e m
    rcases truthQuantale_eq_bot_or_eq_top q with rfl | rfl
    · rw [bot_smul, bot_smul, map_bot]
    · rw [truthQuantale_top_smul, truthQuantale_top_smul]

@[simp]
lemma OrderIso.toTruthQuantaleModuleEquiv_apply {M N : Type*} [CompleteLattice M]
    [CompleteLattice N] (e : M ≃o N) (m : M) :
    OrderIso.toTruthQuantaleModuleEquiv e m = e m := rfl

private def truthSupportEquiv (I : Type*) :
    Sigma (fun J : Set I ↦ J → {a : TruthQuantale // a ≠ ⊥}) ≃ Set I where
  toFun p := p.1
  invFun J := ⟨J, fun _ ↦ ⟨⊤, top_ne_bot⟩⟩
  left_inv p := by
    rcases p with ⟨J, α⟩; dsimp; congr; funext j
    exact Subtype.ext ((truthQuantale_eq_bot_or_eq_top (α j).1).resolve_left (α j).2).symm
  right_inv _ := rfl

private lemma iSup_truthSupportEquiv {M I : Type*} [CompleteLattice M] (t : I → M)
    (p : Sigma (fun J : Set I ↦ J → {a : TruthQuantale // a ≠ ⊥})) :
    (⨆ j : p.1, (p.2 j : TruthQuantale) • t j.1) = ⨆ j ∈ p.1, t j := by
  have htop : ∀ j : p.1, (p.2 j : TruthQuantale) = ⊤ := fun j ↦
    (truthQuantale_eq_bot_or_eq_top (p.2 j).1).resolve_left (p.2 j).2
  refine le_antisymm (iSup_le fun j ↦ ?_) (iSup₂_le fun i hi ↦ ?_)
  · rw [htop j, truthQuantale_top_smul]
    exact le_iSup₂ (f := fun (i : I) (_ : i ∈ p.1) ↦ t i) j.1 j.2
  · have h1 : t i = (p.2 ⟨i, hi⟩ : TruthQuantale) • t i := by
      rw [htop ⟨i, hi⟩, truthQuantale_top_smul]
    exact h1 ▸ le_iSup (fun j : p.1 ↦ (p.2 j : TruthQuantale) • t j.1) ⟨i, hi⟩

/-- Over `TruthQuantale`, a family `t : I → M` in a complete lattice `M` is a weak basis if and
only if every `m : M` can be written as `⨆ j ∈ J, t j` for a unique subset `J : Set I`. -/
theorem isWeakBasis_truthQuantale_iff {M I : Type*} [CompleteLattice M] {t : I → M} :
    IsWeakBasis TruthQuantale t ↔ ∀ m : M, ∃! J : Set I, m = ⨆ j ∈ J, t j := by
  unfold IsWeakBasis
  refine forall_congr' fun m ↦ (truthSupportEquiv I).existsUnique_congr fun p ↦ ?_
  rw [iSup_truthSupportEquiv]; rfl

/-- Over `TruthQuantale`, a family `t : I → M` is a basis if and only if every `m : M` admits a
unique subset representation `m = ⨆ j ∈ J, t j` and every such subset `J` is finite. -/
theorem isBasis_truthQuantale_iff {M I : Type*} [CompleteLattice M] {t : I → M} :
    IsBasis TruthQuantale t ↔
      (∀ m : M, ∃! J : Set I, m = ⨆ j ∈ J, t j) ∧
        ∀ (m : M) (J : Set I), m = (⨆ j ∈ J, t j) → J.Finite := by
  rw [IsBasis, isWeakBasis_truthQuantale_iff]
  refine and_congr_right fun _ ↦ ⟨fun h m J hm ↦ ?_, fun h m p hm ↦ ?_⟩
  · exact h m ((truthSupportEquiv I).symm J) (by rwa [iSup_truthSupportEquiv])
  · rw [iSup_truthSupportEquiv] at hm; exact h m p.1 hm

/-- The complete lattice `Ideal ℤ` of ideals of the ring of integers has no weak basis as a module
over the field quantale `TruthQuantale`. -/
theorem not_hasWeakBasis_ideal_int : ¬ HasWeakBasis TruthQuantale (Ideal ℤ) := by
  rintro ⟨B, hB⟩
  have hBiff := isWeakBasis_truthQuantale_iff.mp hB
  -- Step 1: `Ideal.span {2}` is neither `⊥` nor `⊤`, yielding a basis ideal `b₀ ∈ B` with
  -- `b₀.1 ≠ ⊥` and `b₀.1 ≠ ⊤`.
  let I₂ : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hI₂_ne_bot : I₂ ≠ ⊥ := by
    intro hbot
    have hmem : (2 : ℤ) ∈ I₂ := Ideal.mem_span_singleton_self 2
    rw [hbot, Submodule.mem_bot] at hmem; omega
  have hI₂_ne_top : I₂ ≠ ⊤ := by
    intro htop
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (htop ▸ Submodule.mem_top : (1 : ℤ) ∈ I₂)
    omega
  obtain ⟨J₂, hJ₂, _⟩ := hBiff I₂
  have hJ₂_nonempty : J₂.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]; rintro rfl
    simp only [Set.mem_empty_iff_false, iSup_false, iSup_bot] at hJ₂
    exact hI₂_ne_bot hJ₂
  obtain ⟨b₀, hb₀J₂⟩ := hJ₂_nonempty
  have hb₀_ne_bot : (b₀ : Ideal ℤ) ≠ ⊥ := hB.ne_bot b₀
  have hb₀_ne_top : (b₀ : Ideal ℤ) ≠ ⊤ := fun htop ↦ hI₂_ne_top (top_unique (by
    rw [← htop, hJ₂]
    exact le_iSup₂ (f := fun (j : B) (_ : j ∈ J₂) ↦ (j : Ideal ℤ)) b₀ hb₀J₂))
  -- Step 2: Write `b₀ = Ideal.span {n}` with `n : ℕ` and `2 ≤ n`.
  let n : ℕ := (Submodule.IsPrincipal.generator (b₀ : Ideal ℤ)).natAbs
  have hb₀_eq : (b₀ : Ideal ℤ) = Ideal.span {(n : ℤ)} := by
    dsimp [n]; rw [Int.span_natAbs, Ideal.span_singleton_generator]
  have hn_ne_zero : n ≠ 0 := fun hn ↦ hb₀_ne_bot (by simp [hb₀_eq, hn])
  have hn_ne_one : n ≠ 1 := fun hn ↦ hb₀_ne_top (by simp [hb₀_eq, hn])
  have hn_ge_two : 2 ≤ n := by omega
  -- Step 3: Consider `K = Ideal.span {n^2}`, which satisfies `⊥ < K < b₀`.
  let K : Ideal ℤ := Ideal.span {((n * n : ℕ) : ℤ)}
  have hK_ne_bot : K ≠ ⊥ := by
    intro hbot
    have hmem : ((n * n : ℕ) : ℤ) ∈ K := Ideal.mem_span_singleton_self _
    rw [hbot, Submodule.mem_bot, Nat.cast_eq_zero, mul_eq_zero] at hmem
    exact hn_ne_zero (hmem.elim id id)
  have hK_le : K ≤ (b₀ : Ideal ℤ) := by
    rw [hb₀_eq, Ideal.span_singleton_le_span_singleton]
    exact ⟨(n : ℤ), by push_cast; ring⟩
  have hb₀_not_le_K : ¬ ((b₀ : Ideal ℤ) ≤ K) := by
    rw [hb₀_eq, Ideal.span_singleton_le_span_singleton, Int.natCast_dvd_natCast]
    intro hdvd
    have hle : n * n ≤ n := Nat.le_of_dvd (by omega) hdvd
    have hlt : n < n * n := (by omega : n < 2 * n).trans_le (Nat.mul_le_mul_right n hn_ge_two)
    omega
  -- Step 4: Expand `K = ⨆ j ∈ J, j.1`; then `{b₀}` and `insert b₀ J` both have supremum `b₀`.
  obtain ⟨J, hJ, _⟩ := hBiff K
  have hJ_nonempty : J.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]; rintro rfl
    simp only [Set.mem_empty_iff_false, iSup_false, iSup_bot] at hJ
    exact hK_ne_bot hJ
  have hb₀_not_mem_J : b₀ ∉ J := fun hb₀J ↦ hb₀_not_le_K (by
    rw [hJ]
    exact le_iSup₂ (f := fun (j : B) (_ : j ∈ J) ↦ (j : Ideal ℤ)) b₀ hb₀J)
  obtain ⟨_, _, huniq⟩ := hBiff (b₀ : Ideal ℤ)
  have hrep1 : (b₀ : Ideal ℤ) = ⨆ j ∈ ({b₀} : Set B), (j : Ideal ℤ) := by simp
  have hrep2 : (b₀ : Ideal ℤ) = ⨆ j ∈ insert b₀ J, (j : Ideal ℤ) := by
    rw [iSup_insert, ← hJ, sup_eq_left.mpr hK_le]
  have heq_sets : ({b₀} : Set B) = insert b₀ J :=
    (huniq {b₀} hrep1).trans (huniq (insert b₀ J) hrep2).symm
  obtain ⟨j₁, hj₁J⟩ := hJ_nonempty
  have hj₁_mem : j₁ ∈ ({b₀} : Set B) := heq_sets ▸ Set.mem_insert_of_mem b₀ hj₁J
  exact hb₀_not_mem_J (Set.mem_singleton_iff.mp hj₁_mem ▸ hj₁J)

/-- The complete lattice `Ideal ℤ` has no basis over `TruthQuantale`. -/
theorem not_hasBasis_ideal_int : ¬ HasBasis TruthQuantale (Ideal ℤ) :=
  fun h ↦ not_hasWeakBasis_ideal_int h.hasWeakBasis

/-- No indexed family `t : I → Ideal ℤ` is a weak basis of `Ideal ℤ` over `TruthQuantale`. -/
theorem not_isWeakBasis_ideal_int {I : Type*} (t : I → Ideal ℤ) :
    ¬ IsWeakBasis TruthQuantale t :=
  fun ht ↦ not_hasWeakBasis_ideal_int ht.hasWeakBasis

/-- No indexed family `t : I → Ideal ℤ` is a basis of `Ideal ℤ` over `TruthQuantale`. -/
theorem not_isBasis_ideal_int {I : Type*} (t : I → Ideal ℤ) :
    ¬ IsBasis TruthQuantale t :=
  fun hb ↦ not_hasBasis_ideal_int hb.hasBasis

end TruthQuantaleBases

/-! ### Atomistic Frames and Powerset Quantales -/

section AtomisticFramesAndPowersets

/-- In an atomistic frame `L` (where every element is a join of atoms, matching the paper's
"atomic frame" convention and Mathlib's `IsAtomistic`), the family of atoms `{a : L // IsAtom a}`
forms a weak basis of `L` as a module over `TruthQuantale`. -/
theorem isWeakBasis_atoms (L : Type*) [Order.Frame L] [IsAtomistic L] :
    IsWeakBasis TruthQuantale (Subtype.val : {a : L // IsAtom a} → L) := by
  rw [isWeakBasis_truthQuantale_iff]
  intro ℓ
  refine ⟨{a : {x : L // IsAtom x} | (a : L) ≤ ℓ}, ?_, fun J hJ ↦ ?_⟩
  · refine le_antisymm ?_ (iSup₂_le fun _ hj ↦ hj)
    conv_lhs => rw [← sSup_atoms_le_eq ℓ]
    exact sSup_le fun a ⟨ha, haℓ⟩ ↦
      le_iSup₂ (f := fun (j : {x : L // IsAtom x}) (_ : (j : L) ≤ ℓ) ↦ (j : L)) ⟨a, ha⟩ haℓ
  · ext a₀; simp only [Set.mem_ofPred_eq]
    refine ⟨fun ha₀J ↦ hJ ▸ le_iSup₂
      (f := fun (j : {x : L // IsAtom x}) (_ : j ∈ J) ↦ (j : L)) a₀ ha₀J, fun ha₀ℓ ↦ ?_⟩
    by_contra ha₀_not_mem
    have hmeet : (a₀ : L) = ⨆ j ∈ J, (a₀ : L) ⊓ (j : L) := by
      calc (a₀ : L) = (a₀ : L) ⊓ ℓ := (inf_eq_left.mpr ha₀ℓ).symm
        _ = (a₀ : L) ⊓ ⨆ j ∈ J, (j : L) := by rw [hJ]
        _ = ⨆ j ∈ J, (a₀ : L) ⊓ (j : L) := by simp only [inf_iSup_eq]
    have hbot : (⨆ j ∈ J, (a₀ : L) ⊓ (j : L)) = ⊥ := le_bot_iff.mp (iSup₂_le fun j hjJ ↦
      (a₀.2.inf_eq_bot_of_ne j.2 fun hval ↦ ha₀_not_mem (Subtype.ext hval ▸ hjJ)).le)
    exact a₀.2.ne_bot (hmeet.trans hbot)

/-- Every atomistic frame has a weak basis over `TruthQuantale`. -/
theorem hasWeakBasis_of_isAtomistic (L : Type*) [Order.Frame L] [IsAtomistic L] :
    HasWeakBasis TruthQuantale L := ⟨{a : L | IsAtom a}, isWeakBasis_atoms L⟩

/-- Every finite atomistic frame has a basis over `TruthQuantale` given by its atoms. -/
theorem isBasis_atoms_of_finite (L : Type*) [Order.Frame L] [IsAtomistic L] [Finite L] :
    IsBasis TruthQuantale (Subtype.val : {a : L // IsAtom a} → L) :=
  (isWeakBasis_atoms L).isBasis_of_finite

/-- Every finite atomistic frame has a basis over `TruthQuantale`. -/
theorem hasBasis_of_isAtomistic_of_finite (L : Type*) [Order.Frame L] [IsAtomistic L] [Finite L] :
    HasBasis TruthQuantale L := (isBasis_atoms_of_finite L).hasBasis

/-- For any type `X`, the family of singletons `x ↦ ({x} : Set X)` is a weak basis of `Set X` over
`TruthQuantale`. -/
theorem isWeakBasis_singleton_set (X : Type*) :
    IsWeakBasis TruthQuantale (fun x : X ↦ ({x} : Set X)) := by
  have hbij : Function.Bijective
      (fun x : X ↦ (⟨{x}, Set.isAtom_singleton x⟩ : {s : Set X // IsAtom s})) := by
    refine ⟨fun x₁ x₂ h ↦ Set.singleton_eq_singleton_iff.mp (congrArg Subtype.val h), ?_⟩
    rintro ⟨s, hs⟩; obtain ⟨x, rfl⟩ := Set.isAtom_iff.mp hs; exact ⟨x, rfl⟩
  exact (isWeakBasis_atoms (Set X)).comp_equiv (Equiv.ofBijective _ hbij)

/-- For any type `X`, `Set X` has a weak basis over `TruthQuantale`. -/
theorem hasWeakBasis_set (X : Type*) : HasWeakBasis TruthQuantale (Set X) :=
  (isWeakBasis_singleton_set X).hasWeakBasis

/-- For a finite type `X`, singletons form a basis of `Set X` over `TruthQuantale`. -/
theorem isBasis_singleton_set (X : Type*) [Finite X] :
    IsBasis TruthQuantale (fun x : X ↦ ({x} : Set X)) :=
  (isWeakBasis_singleton_set X).isBasis_of_finite

/-- For a finite type `X`, `Set X` has a basis over `TruthQuantale`. -/
theorem hasBasis_set_of_finite (X : Type*) [Finite X] : HasBasis TruthQuantale (Set X) :=
  (isBasis_singleton_set X).hasBasis

/-- For any type `X`, the singleton elements `x ↦ OfFrame.toOfFrame {x}` form a weak basis of the
powerset quantale `MultiplicativeLattice.OfFrame (Set X)` over `TruthQuantale`. -/
theorem isWeakBasis_singleton_ofFrame_set (X : Type*) :
    IsWeakBasis TruthQuantale
      (fun x : X ↦ MultiplicativeLattice.OfFrame.toOfFrame ({x} : Set X)) :=
  (OrderIso.toTruthQuantaleModuleEquiv
    (MultiplicativeLattice.OfFrame.orderIso (L := Set X)).symm).isWeakBasis_comp
      (isWeakBasis_singleton_set X)

/-- For any type `X`, the powerset quantale `MultiplicativeLattice.OfFrame (Set X)` has a weak
basis over `TruthQuantale`. -/
theorem hasWeakBasis_ofFrame_set (X : Type*) :
    HasWeakBasis TruthQuantale (MultiplicativeLattice.OfFrame (Set X)) :=
  (isWeakBasis_singleton_ofFrame_set X).hasWeakBasis

/-- For a finite type `X`, singletons form a basis of `MultiplicativeLattice.OfFrame (Set X)` over
`TruthQuantale`. -/
theorem isBasis_singleton_ofFrame_set (X : Type*) [Finite X] :
    IsBasis TruthQuantale
      (fun x : X ↦ MultiplicativeLattice.OfFrame.toOfFrame ({x} : Set X)) :=
  (isWeakBasis_singleton_ofFrame_set X).isBasis_of_finite

/-- For a finite type `X`, `MultiplicativeLattice.OfFrame (Set X)` has a basis over
`TruthQuantale`. -/
theorem hasBasis_ofFrame_set_of_finite (X : Type*) [Finite X] :
    HasBasis TruthQuantale (MultiplicativeLattice.OfFrame (Set X)) :=
  (isBasis_singleton_ofFrame_set X).hasBasis

end AtomisticFramesAndPowersets

end Papers.arxiv_2506_08124
