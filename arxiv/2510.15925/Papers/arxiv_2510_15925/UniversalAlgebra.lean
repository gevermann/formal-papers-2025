module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kleyn, "Continuous Group of
   Transformations", arXiv:2510.15925 (v1), https://arxiv.org/abs/2510.15925. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Substructures
public import PaperLib.ModelTheory.UniversalAlgebra.Product
public import PaperLib.ModelTheory.UniversalAlgebra.Congruence

/-!
# Universal Algebras and Representations of Universal Algebras

Formalization of Chapter 1, §§1.1–1.2 and §1.3 (part 1) of Aleks Kleyn,
*Continuous Group of Transformations* (`arXiv:2510.15925v1`).

## Main declarations

- §1.1: `mapImage`, `ker_isEquivalence`, `maps_and_kernel_equivalence`, `ker_quotientMk_eq`.
- §1.2: `OperatorLang`, `opApply`, `cartesianPower_funMap_apply`, `cartesianPower_opApply`,
  `cartesianPowerEvalHom`, `IsClosedUnderOps`, `substructureOfClosed`, `product_of_homomorphisms`,
  `isomorphismOfBijectiveHom`, `AlgEnd`, `homEmptyEquiv`, `algEndEmptyEquiv`,
  `congruence_iff_substructure_prod`, `firstIsomorphismFactorization`,
  `first_isomorphism_operatorLang`.
- §1.3: `AlgebraRep`, `AlgebraRep.Effective`, `AlgebraRep.Free`, `AlgebraRep.Transitive`,
  `AlgebraRep.SingleTransitive`, `AlgebraRep.Free.effective`, `AlgebraRep.effective_iff_ne`,
  `AlgebraRep.effective_iff_ne_one`, `RepMorphism`, `isRepMorphism_iff`, `ReducedRepMorphism`,
  `isReducedRepMorphism_iff`, `IsStableSet`, `IsRestrictCompatible`, `subrepresentationOfRep`,
  `subrepresentationInclusion`, `Subrepresentation`, `subrepClosure`, `giSubrepClosure`,
  `subrepClosure_induction`, `AlgebraRep.IsGeneratingSet`.
-/

@[expose] public section

namespace Papers.arxiv_2510_15925

open FirstOrder

/-! ### §1.1 Equivalence Relations, Image, and Kernel Equivalence -/

section EquivalenceAndMaps

/-- The image of a map `f : A → B`, realized as `Set.range f`. -/
def mapImage {A B : Type*} (f : A → B) : Set B := Set.range f

/-- Definitional unfolding of `mapImage f` as `Set.range f`. -/
theorem mapImage_def {A B : Type*} (f : A → B) : mapImage f = Set.range f := rfl

@[simp] theorem mem_mapImage {A B : Type*} {f : A → B} {b : B} :
    b ∈ mapImage f ↔ ∃ a : A, f a = b := Iff.rfl

/-- The kernel `{(a, b) | f a = f b}` of a map `f : A → B` is an equivalence relation. -/
theorem ker_isEquivalence {A B : Type*} (f : A → B) :
    Equivalence (fun a b : A ↦ f a = f b) := (Setoid.ker f).iseqv

/-- Universal property of the quotient map (`maps and kernel equivalence`): for `N : Setoid A`
and `f : A → S` with `N ≤ Setoid.ker f`, there is a unique `h : Quotient N → S` satisfying
`∀ a, h ⟦a⟧ = f a`. -/
theorem maps_and_kernel_equivalence {A S : Type*}
    (N : Setoid A) (f : A → S) (hf : N ≤ Setoid.ker f) :
    ∃! h : Quotient N → S, ∀ a : A, h (Quotient.mk N a) = f a :=
  ⟨Quotient.lift (s := N) f (fun _ _ hab ↦ hf hab), fun _ ↦ rfl,
    fun _ hh' ↦ funext fun q ↦ Quotient.inductionOn q hh'⟩

/-- The canonical quotient projection `Quotient.mk N` has kernel `N`. -/
theorem ker_quotientMk_eq {A : Type*} (N : Setoid A) : Setoid.ker (Quotient.mk N) = N :=
  Setoid.ext fun _ _ ↦ Quotient.eq

end EquivalenceAndMaps

/-! ### §1.2 Operator Domains, Universal Algebras, and Morphisms -/

section UniversalAlgebra

universe u v w w'

/-- An operator domain `(Ω, arity)` induces a relational-empty `FirstOrder.Language` with
`n`-ary function symbols `{ω : Ω // arity ω = n}`. -/
def OperatorLang (Ω : Type u) (arity : Ω → ℕ) : FirstOrder.Language.{u, 0} where
  Functions n := {ω : Ω // arity ω = n}
  Relations _ := Empty

/-- Definitional unfolding of `Functions` of `OperatorLang Ω arity`. -/
theorem operatorLang_functions_def (Ω : Type u) (arity : Ω → ℕ) (n : ℕ) :
    (OperatorLang Ω arity).Functions n = {ω : Ω // arity ω = n} := rfl

/-- Definitional unfolding of `Relations` of `OperatorLang Ω arity`. -/
theorem operatorLang_relations_def (Ω : Type u) (arity : Ω → ℕ) (n : ℕ) :
    (OperatorLang Ω arity).Relations n = Empty := rfl

/-- Every `OperatorLang` has no relation symbols and is therefore algebraic. -/
instance instIsAlgebraicOperatorLang (Ω : Type u) (arity : Ω → ℕ) :
    FirstOrder.Language.IsAlgebraic (OperatorLang Ω arity) :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- When `Ω` is empty, `OperatorLang Ω arity` is relational. -/
instance instIsRelationalOperatorLang (Ω : Type u) [IsEmpty Ω] (arity : Ω → ℕ) :
    FirstOrder.Language.IsRelational (OperatorLang Ω arity) :=
  fun _ ↦ ⟨fun ⟨ω, _⟩ ↦ isEmptyElim ω⟩

/-- Evaluation of an operator `ω : Ω` in an `(OperatorLang Ω arity)`-structure `A`. -/
def opApply {Ω : Type u} (arity : Ω → ℕ) {A : Type w} [(OperatorLang Ω arity).Structure A]
    (ω : Ω) (a : Fin (arity ω) → A) : A :=
  FirstOrder.Language.Structure.funMap (L := OperatorLang Ω arity) ⟨ω, rfl⟩ a

/-- Definitional unfolding of `opApply`. -/
theorem opApply_def {Ω : Type u} (arity : Ω → ℕ) {A : Type w} [(OperatorLang Ω arity).Structure A]
    (ω : Ω) (a : Fin (arity ω) → A) :
    opApply arity ω a =
      FirstOrder.Language.Structure.funMap (L := OperatorLang Ω arity) ⟨ω, rfl⟩ a := rfl

@[simp] theorem hom_map_opApply {Ω : Type u} {arity : Ω → ℕ} {A : Type w} {B : Type w'}
    [(OperatorLang Ω arity).Structure A] [(OperatorLang Ω arity).Structure B]
    (φ : A →[OperatorLang Ω arity] B) (ω : Ω) (a : Fin (arity ω) → A) :
    φ (opApply arity ω a) = opApply arity ω (φ ∘ a) := φ.map_fun ⟨ω, rfl⟩ a

/-- On a Cartesian power `A → B` via `piStructure`, function symbols act pointwise. -/
theorem cartesianPower_funMap_apply {L : FirstOrder.Language.{u, v}} {A : Type w} {B : Type w'}
    [L.Structure B] {n : ℕ} (f : L.Functions n) (φ : Fin n → A → B) (x : A) :
    FirstOrder.Language.Structure.funMap f φ x =
      FirstOrder.Language.Structure.funMap f (fun k ↦ φ k x) :=
  FirstOrder.Language.pi_funMap_apply f φ x

/-- Pointwise evaluation of `opApply` on a Cartesian power `A → B` of an `Ω`-algebra `B`. -/
theorem cartesianPower_opApply {Ω : Type u} (arity : Ω → ℕ) {A : Type w} {B : Type w'}
    [(OperatorLang Ω arity).Structure B] (ω : Ω) (φ : Fin (arity ω) → A → B) (x : A) :
    opApply arity ω φ x = opApply arity ω (fun k ↦ φ k x) :=
  FirstOrder.Language.pi_funMap_apply (L := OperatorLang Ω arity) ⟨ω, rfl⟩ φ x

/-- Evaluation at `x : A` as an `L`-homomorphism `(A → B) →[L] B`. -/
def cartesianPowerEvalHom (L : FirstOrder.Language.{u, v}) (A : Type w) (B : Type w')
    [L.Structure B] (x : A) : (A → B) →[L] B :=
  FirstOrder.Language.Hom.proj L (fun _ : A ↦ B) x

@[simp] theorem cartesianPowerEvalHom_apply {L : FirstOrder.Language.{u, v}}
    {A : Type w} {B : Type w'} [L.Structure B] (x : A) (φ : A → B) :
    cartesianPowerEvalHom L A B x φ = φ x := rfl

/-- A subset `B ⊆ A` is closed under `Ω`-operations if `opApply arity ω b ∈ B` for `b i ∈ B`. -/
def IsClosedUnderOps {Ω : Type u} (arity : Ω → ℕ) {A : Type w}
    [(OperatorLang Ω arity).Structure A] (B : Set A) : Prop :=
  ∀ (ω : Ω) (b : Fin (arity ω) → A), (∀ i, b i ∈ B) → opApply arity ω b ∈ B

/-- Definitional unfolding of `IsClosedUnderOps`. -/
theorem isClosedUnderOps_def {Ω : Type u} (arity : Ω → ℕ) {A : Type w}
    [(OperatorLang Ω arity).Structure A] (B : Set A) :
    IsClosedUnderOps arity B =
      (∀ (ω : Ω) (b : Fin (arity ω) → A), (∀ i, b i ∈ B) → opApply arity ω b ∈ B) := rfl

/-- Equivalence between `IsClosedUnderOps` and `FirstOrder.Language.ClosedUnder`. -/
theorem isClosedUnderOps_iff_closedUnder {Ω : Type u} (arity : Ω → ℕ) {A : Type w}
    [(OperatorLang Ω arity).Structure A] (B : Set A) :
    IsClosedUnderOps arity B ↔
      ∀ {n : ℕ} (f : (OperatorLang Ω arity).Functions n), FirstOrder.Language.ClosedUnder f B := by
  refine ⟨fun h _ ⟨ω, hω⟩ x hx ↦ ?_, fun h ω b hb ↦ h ⟨ω, rfl⟩ b hb⟩
  subst hω; exact h ω x hx

/-- Promote a closed subset `B ⊆ A` to an `(OperatorLang Ω arity).Substructure A`. -/
def substructureOfClosed {Ω : Type u} (arity : Ω → ℕ) {A : Type w}
    [(OperatorLang Ω arity).Structure A] (B : Set A) (hB : IsClosedUnderOps arity B) :
    (OperatorLang Ω arity).Substructure A where
  carrier := B
  fun_mem {_} f := (isClosedUnderOps_iff_closedUnder arity B).mp hB f

@[simp] theorem mem_substructureOfClosed {Ω : Type u} (arity : Ω → ℕ) {A : Type w}
    [(OperatorLang Ω arity).Structure A] {B : Set A} (hB : IsClosedUnderOps arity B) {x : A} :
    x ∈ substructureOfClosed arity B hB ↔ x ∈ B := Iff.rfl

/-- Every substructure of an `Ω`-algebra is closed under `Ω`-operations. -/
theorem substructure_isClosedUnderOps {Ω : Type u} (arity : Ω → ℕ) {A : Type w}
    [(OperatorLang Ω arity).Structure A] (S : (OperatorLang Ω arity).Substructure A) :
    IsClosedUnderOps arity (S : Set A) := fun ω b hb ↦ S.fun_mem ⟨ω, rfl⟩ b hb

/-- Product of homomorphisms: `g.comp f` preserves every `L`-operation. -/
theorem product_of_homomorphisms {L : FirstOrder.Language.{u, v}} {A B C : Type*}
    [L.Structure A] [L.Structure B] [L.Structure C] (g : B →[L] C) (f : A →[L] B)
    {n : ℕ} (ω : L.Functions n) (a : Fin n → A) :
    g.comp f (FirstOrder.Language.Structure.funMap ω a) =
      FirstOrder.Language.Structure.funMap ω (fun k ↦ g.comp f (a k)) :=
  (g.comp f).map_fun ω a

/-- In an algebraic language, any bijective homomorphism `φ : A →[L] B` gives `A ≃[L] B`. -/
noncomputable def isomorphismOfBijectiveHom {L : FirstOrder.Language.{u, v}} [L.IsAlgebraic]
    {A B : Type*} [L.Structure A] [L.Structure B]
    (φ : A →[L] B) (hφ : Function.Bijective φ) : A ≃[L] B where
  toEquiv := _root_.Equiv.ofBijective φ hφ
  map_fun' := φ.map_fun
  map_rel' {_} r := isEmptyElim r

@[simp] theorem isomorphismOfBijectiveHom_apply {L : FirstOrder.Language.{u, v}} [L.IsAlgebraic]
    {A B : Type*} [L.Structure A] [L.Structure B]
    (φ : A →[L] B) (hφ : Function.Bijective φ) (a : A) :
    isomorphismOfBijectiveHom φ hφ a = φ a := rfl

/-- Endomorphism of an `L`-structure `A`, wrapping `A →[L] A` as a monoid. -/
structure AlgEnd (L : FirstOrder.Language.{u, v}) (A : Type w) [L.Structure A] where
  /-- The underlying `L`-homomorphism `A →[L] A`. -/
  toHom : A →[L] A

namespace AlgEnd

variable {L : FirstOrder.Language.{u, v}} {A : Type w} [L.Structure A]

instance instFunLike : FunLike (AlgEnd L A) A A where
  coe e := e.toHom
  coe_injective _ _ h := by
    cases ‹AlgEnd L A›; cases ‹AlgEnd L A›; congr; exact DFunLike.coe_injective h

instance instHomClass : FirstOrder.Language.HomClass L (AlgEnd L A) A A where
  map_fun e _ f x := e.toHom.map_fun f x
  map_rel e _ r x hr := e.toHom.map_rel r x hr

instance instStrongHomClass [L.IsAlgebraic] :
    FirstOrder.Language.StrongHomClass L (AlgEnd L A) A A :=
  FirstOrder.Language.HomClass.strongHomClassOfIsAlgebraic

/-- Two endomorphisms are equal iff they agree pointwise on `A`. -/
@[ext] theorem ext {e₁ e₂ : AlgEnd L A} (h : ∀ x : A, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp] theorem toHom_apply (e : AlgEnd L A) (x : A) : e.toHom x = e x := rfl

instance instMonoid : Monoid (AlgEnd L A) where
  one := ⟨FirstOrder.Language.Hom.id L A⟩
  mul g h := ⟨g.toHom.comp h.toHom⟩
  one_mul _ := rfl; mul_one _ := rfl; mul_assoc _ _ _ := rfl

instance instInhabited : Inhabited (AlgEnd L A) := ⟨1⟩

@[simp] theorem one_apply (x : A) : (1 : AlgEnd L A) x = x := rfl
@[simp] theorem mul_apply (g h : AlgEnd L A) (x : A) : (g * h) x = g (h x) := rfl

/-- Restrict `e : AlgEnd L A` to a substructure `S` stabilized by `e`. -/
def restrict (e : AlgEnd L A) (S : L.Substructure A) (hS : ∀ m, m ∈ S → e m ∈ S) : AlgEnd L S :=
  ⟨(e.toHom.domRestrict S).codRestrict S fun m ↦ hS m.1 m.2⟩

@[simp] theorem coe_restrict_apply (e : AlgEnd L A) (S : L.Substructure A)
    (hS : ∀ m, m ∈ S → e m ∈ S) (m : S) : (e.restrict S hS m : A) = e m := rfl

@[simp] theorem restrict_one (S : L.Substructure A)
    (h1 : ∀ m, m ∈ S → (1 : AlgEnd L A) m ∈ S) : (1 : AlgEnd L A).restrict S h1 = 1 :=
  ext fun _ ↦ Subtype.ext rfl

/-- Restriction of `S`-stabilizing endomorphisms respects composition. -/
theorem restrict_mul (g h : AlgEnd L A) (S : L.Substructure A)
    (hg : ∀ m, m ∈ S → g m ∈ S) (hh : ∀ m, m ∈ S → h m ∈ S)
    (hgh : ∀ m, m ∈ S → (g * h) m ∈ S) :
    (g * h).restrict S hgh = g.restrict S hg * h.restrict S hh :=
  ext fun _ ↦ Subtype.ext rfl

end AlgEnd

/-- When `Ω` is empty, `A →[OperatorLang Ω arity] B` coincides with `A → B`. -/
def homEmptyEquiv (Ω : Type u) (arity : Ω → ℕ) (A : Type w) (B : Type w') [IsEmpty Ω]
    [(OperatorLang Ω arity).Structure A] [(OperatorLang Ω arity).Structure B] :
    (A →[OperatorLang Ω arity] B) ≃ (A → B) where
  toFun φ := φ
  invFun f := ⟨f, fun {_} ω _ ↦ isEmptyElim ω.1, fun {_} r _ _ ↦ Empty.elim r⟩
  left_inv _ := FirstOrder.Language.Hom.ext fun _ ↦ rfl
  right_inv _ := rfl

@[simp] theorem homEmptyEquiv_apply (Ω : Type u) (arity : Ω → ℕ) (A : Type w) (B : Type w')
    [IsEmpty Ω] [(OperatorLang Ω arity).Structure A] [(OperatorLang Ω arity).Structure B]
    (φ : A →[OperatorLang Ω arity] B) (a : A) : homEmptyEquiv Ω arity A B φ a = φ a := rfl

@[simp] theorem homEmptyEquiv_symm_apply (Ω : Type u) (arity : Ω → ℕ) (A : Type w) (B : Type w')
    [IsEmpty Ω] [(OperatorLang Ω arity).Structure A] [(OperatorLang Ω arity).Structure B]
    (f : A → B) (a : A) : (homEmptyEquiv Ω arity A B).symm f a = f a := rfl

/-- When `Ω` is empty, `AlgEnd (OperatorLang Ω arity) A` coincides with `A → A`. -/
def algEndEmptyEquiv (Ω : Type u) (arity : Ω → ℕ) (A : Type w) [IsEmpty Ω]
    [(OperatorLang Ω arity).Structure A] : AlgEnd (OperatorLang Ω arity) A ≃ (A → A) where
  toFun e := e
  invFun f := ⟨(homEmptyEquiv Ω arity A A).symm f⟩
  left_inv _ := AlgEnd.ext fun _ ↦ rfl
  right_inv _ := rfl

/-- An equivalence `N : Setoid A` is an `L`-congruence iff its graph is closed on `A × A`. -/
theorem congruence_iff_substructure_prod {L : FirstOrder.Language.{u, v}} {A : Type w}
    [L.Structure A] (N : Setoid A) :
    (∃ c : L.Congruence A, c.toSetoid = N) ↔
      ∀ {n : ℕ} (f : L.Functions n), FirstOrder.Language.ClosedUnder f {p : A × A | N p.1 p.2} := by
  refine ⟨?_, fun hcl ↦ ⟨⟨N, fun {_} f {x y} hxy ↦ ?_⟩, rfl⟩⟩
  · rintro ⟨c, rfl⟩ n f x hx
    change c (FirstOrder.Language.Structure.funMap f x).1
      (FirstOrder.Language.Structure.funMap f x).2
    rw [FirstOrder.Language.prod_funMap]; exact c.fun_equiv f hx
  · have hmem := hcl f (fun i ↦ (x i, y i)) hxy
    rw [FirstOrder.Language.prod_funMap] at hmem; exact hmem

/-- First Isomorphism equivalence `(ker φ).Quotient ≃[OperatorLang Ω arity] φ.range`. -/
noncomputable def firstIsomorphismFactorization {Ω : Type u} {arity : Ω → ℕ}
    {A : Type w} {B : Type w'} [(OperatorLang Ω arity).Structure A]
    [(OperatorLang Ω arity).Structure B] (φ : A →[OperatorLang Ω arity] B) :
    (FirstOrder.Language.Congruence.ker φ).Quotient ≃[OperatorLang Ω arity] φ.range :=
  FirstOrder.Language.Congruence.quotientKerEquivRange φ

/-- First Isomorphism factorization: `quotMk` is surjective, `φ.range.subtype` is injective,
and the factored map recovers `φ`. -/
theorem first_isomorphism_operatorLang {Ω : Type u} {arity : Ω → ℕ}
    {A : Type w} {B : Type w'} [(OperatorLang Ω arity).Structure A]
    [(OperatorLang Ω arity).Structure B] (φ : A →[OperatorLang Ω arity] B) :
    let c := FirstOrder.Language.Congruence.ker φ
    Function.Surjective c.quotMk ∧ Function.Injective φ.range.subtype ∧
      ∀ a : A, φ.range.subtype (firstIsomorphismFactorization φ (c.quotMk a)) = φ a :=
  ⟨(FirstOrder.Language.Congruence.ker φ).quotMk_surjective, φ.range.subtype.injective,
    FirstOrder.Language.Congruence.coe_quotientKerEquivRange_quotMk φ⟩

end UniversalAlgebra

/-! ### §1.3 Representations of Universal Algebras, Morphisms, and Subrepresentations -/

section Representations

universe u₁ v₁ u₂ v₂ w₁ w₂ w₃ w₄

/-- A representation of an `L₁`-structure `A₁` in an `L₂`-structure `A₂`: an `L₁`-structure on
`AlgEnd L₂ A₂` together with an `L₁`-homomorphism `A₁ →[L₁] AlgEnd L₂ A₂`. -/
structure AlgebraRep (L₁ : FirstOrder.Language.{u₁, v₁}) (L₂ : FirstOrder.Language.{u₂, v₂})
    (A₁ : Type w₁) (A₂ : Type w₂) [L₁.Structure A₁] [L₂.Structure A₂] where
  /-- The `L₁`-structure on `AlgEnd L₂ A₂`. -/
  endStruct : L₁.Structure (AlgEnd L₂ A₂)
  /-- The representation homomorphism `A₁ →[L₁] AlgEnd L₂ A₂`. -/
  toHom : @FirstOrder.Language.Hom L₁ A₁ (AlgEnd L₂ A₂) _ endStruct

namespace AlgebraRep

variable {L₁ : FirstOrder.Language.{u₁, v₁}} {L₂ : FirstOrder.Language.{u₂, v₂}}
variable {A₁ : Type w₁} {A₂ : Type w₂} [L₁.Structure A₁] [L₂.Structure A₂]

instance instCoeFun : CoeFun (AlgebraRep L₁ L₂ A₁ A₂) (fun _ ↦ A₁ → AlgEnd L₂ A₂) :=
  ⟨fun f ↦ f.toHom⟩

/-- Construct an `AlgebraRep` from `[L₁.Structure (AlgEnd L₂ A₂)]` and a homomorphism. -/
def ofHom [endStruct : L₁.Structure (AlgEnd L₂ A₂)] (toHom : A₁ →[L₁] AlgEnd L₂ A₂) :
    AlgebraRep L₁ L₂ A₁ A₂ := ⟨endStruct, toHom⟩

@[simp] theorem ofHom_apply [L₁.Structure (AlgEnd L₂ A₂)]
    (φ : A₁ →[L₁] AlgEnd L₂ A₂) (a : A₁) : ofHom φ a = φ a := rfl

/-- Every representation preserves `L₁`-function symbols into `f.endStruct`. -/
theorem map_fun (f : AlgebraRep L₁ L₂ A₁ A₂) {n : ℕ} (ω : L₁.Functions n) (x : Fin n → A₁) :
    f (FirstOrder.Language.Structure.funMap ω x) =
      @FirstOrder.Language.Structure.funMap L₁ (AlgEnd L₂ A₂) f.endStruct n ω
        (fun k ↦ f (x k)) :=
  @FirstOrder.Language.Hom.map_fun L₁ A₁ (AlgEnd L₂ A₂) _ f.endStruct f.toHom n ω x

/-- Every transformation `f a` preserves `L₂`-function symbols on `A₂`. -/
theorem map_act_fun (f : AlgebraRep L₁ L₂ A₁ A₂) (a : A₁) {n : ℕ} (ω : L₂.Functions n)
    (x : Fin n → A₂) :
    f a (FirstOrder.Language.Structure.funMap ω x) =
      FirstOrder.Language.Structure.funMap ω (fun k ↦ f a (x k)) :=
  (f a).toHom.map_fun ω x

/-- Every transformation `f a` preserves `opApply` for an operator domain `(Ω₂, arity₂)`. -/
theorem map_act_opApply {Ω₂ : Type u₂} (arity₂ : Ω₂ → ℕ)
    [(OperatorLang Ω₂ arity₂).Structure A₂]
    (f : AlgebraRep L₁ (OperatorLang Ω₂ arity₂) A₁ A₂)
    (a : A₁) (ω : Ω₂) (x : Fin (arity₂ ω) → A₂) :
    f a (opApply arity₂ ω x) = opApply arity₂ ω (fun k ↦ f a (x k)) :=
  hom_map_opApply (f a).toHom ω x

/-- A representation `f` is effective (faithful) when `⇑f` is injective. -/
def Effective (f : AlgebraRep L₁ L₂ A₁ A₂) : Prop := Function.Injective f

/-- Definitional unfolding of `AlgebraRep.Effective`. -/
theorem effective_def (f : AlgebraRep L₁ L₂ A₁ A₂) :
    f.Effective = Function.Injective f := rfl

/-- An effective representation of an algebraic `L₁`-structure yields an `L₁`-embedding. -/
def Effective.toEmbedding [L₁.IsAlgebraic] {f : AlgebraRep L₁ L₂ A₁ A₂} (hf : f.Effective) :
    @FirstOrder.Language.Embedding L₁ A₁ (AlgEnd L₂ A₂) _ f.endStruct :=
  @FirstOrder.Language.Embedding.ofInjective L₁ A₁ (AlgEnd L₂ A₂) _ f.endStruct _ f.toHom hf

/-- A representation `f` is free if `f a m = f b m` implies `a = b`. -/
def Free (f : AlgebraRep L₁ L₂ A₁ A₂) : Prop := ∀ a b : A₁, ∀ m : A₂, f a m = f b m → a = b

/-- Definitional unfolding of `AlgebraRep.Free`. -/
theorem free_def (f : AlgebraRep L₁ L₂ A₁ A₂) :
    f.Free = (∀ a b : A₁, ∀ m : A₂, f a m = f b m → a = b) := rfl

/-- A representation `f` is transitive if `∀ a b : A₂, ∃ g : A₁, f g b = a`. -/
def Transitive (f : AlgebraRep L₁ L₂ A₁ A₂) : Prop := ∀ a b : A₂, ∃ g : A₁, f g b = a

/-- Definitional unfolding of `AlgebraRep.Transitive`. -/
theorem transitive_def (f : AlgebraRep L₁ L₂ A₁ A₂) :
    f.Transitive = (∀ a b : A₂, ∃ g : A₁, f g b = a) := rfl

/-- A representation `f` is single transitive if it is transitive and free. -/
def SingleTransitive (f : AlgebraRep L₁ L₂ A₁ A₂) : Prop := f.Transitive ∧ f.Free

/-- Definitional unfolding of `AlgebraRep.SingleTransitive`. -/
theorem singleTransitive_def (f : AlgebraRep L₁ L₂ A₁ A₂) :
    f.SingleTransitive = (f.Transitive ∧ f.Free) := rfl

/-- `f` is single transitive iff for all `a, b : A₂` there is a unique `g : A₁` with
`f g b = a`. -/
theorem singleTransitive_iff_existsUnique (f : AlgebraRep L₁ L₂ A₁ A₂) :
    f.SingleTransitive ↔ ∀ a b : A₂, ∃! g : A₁, f g b = a := by
  refine ⟨fun ⟨htr, hfr⟩ a b ↦ ?_, fun h ↦ ⟨fun a b ↦ (h a b).exists, fun g₁ g₂ m hgm ↦ ?_⟩⟩
  · obtain ⟨g, hg⟩ := htr a b
    exact ⟨g, hg, fun g' hg' ↦ hfr g' g b (hg'.trans hg.symm)⟩
  · exact (h (f g₁ m) m).unique rfl hgm.symm

/-- Every free representation in a nonempty algebra `A₂` is effective. -/
theorem Free.effective [Nonempty A₂] {f : AlgebraRep L₁ L₂ A₁ A₂} (hf : f.Free) :
    f.Effective := fun _ _ hab ↦
  let ⟨m⟩ := ‹Nonempty A₂›
  hf _ _ m (DFunLike.congr_fun hab m)

/-- `f` is effective iff distinct elements `a ≠ b` act differently on some `m : A₂`. -/
theorem effective_iff_ne (f : AlgebraRep L₁ L₂ A₁ A₂) :
    f.Effective ↔ ∀ a b : A₁, a ≠ b → ∃ m : A₂, f a m ≠ f b m := by
  refine ⟨fun heff a b hab ↦ ?_, fun hne a b hab ↦ ?_⟩
  · by_contra hcon; push Not at hcon; exact hab (heff (AlgEnd.ext hcon))
  · by_contra habne; obtain ⟨m, hm⟩ := hne a b habne; exact hm (DFunLike.congr_fun hab m)

/-- Group specialization: when `[Group A₁]` and `f` preserves `1` and `*`, `f` is effective iff
every `a ≠ 1` acts non-trivially on some `m : A₂`. -/
theorem effective_iff_ne_one [Group A₁] (f : AlgebraRep L₁ L₂ A₁ A₂)
    (hone : f 1 = 1) (hmul : ∀ a b : A₁, f (a * b) = f a * f b) :
    f.Effective ↔ ∀ a : A₁, a ≠ 1 → ∃ m : A₂, f a m ≠ m := by
  refine ⟨fun heff a ha ↦ ?_, fun hne a b hab ↦ ?_⟩
  · by_contra hcon; push Not at hcon
    have hfa1 : f a = f 1 := by rw [hone]; exact AlgEnd.ext hcon
    exact ha (heff hfa1)
  · have hinv : f (b⁻¹ * a) = 1 := by
      rw [hmul, hab, ← hmul, inv_mul_cancel, hone]
    have hba1 : b⁻¹ * a = 1 := by
      by_contra hne1; obtain ⟨m, hm⟩ := hne (b⁻¹ * a) hne1; exact hm (DFunLike.congr_fun hinv m)
    exact (inv_mul_eq_one.mp hba1).symm

end AlgebraRep

/-! ### Morphisms and Reduced Morphisms of Representations -/

section RepMorphisms

variable {L₁ : FirstOrder.Language.{u₁, v₁}} {L₂ : FirstOrder.Language.{u₂, v₂}}
variable {A₁ : Type w₁} {A₂ : Type w₂} {B₁ : Type w₃} {B₂ : Type w₄}
variable [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂]

/-- Equivariance predicate stating that `(r₁, r₂)` is a morphism from `f` to `g`. -/
def IsRepMorphism (f : AlgebraRep L₁ L₂ A₁ A₂) (g : AlgebraRep L₁ L₂ B₁ B₂)
    (r₁ : A₁ →[L₁] B₁) (r₂ : A₂ →[L₂] B₂) : Prop :=
  ∀ a : A₁, r₂.comp (f a).toHom = (g (r₁ a)).toHom.comp r₂

/-- Definitional unfolding of `IsRepMorphism`. -/
theorem isRepMorphism_def (f : AlgebraRep L₁ L₂ A₁ A₂) (g : AlgebraRep L₁ L₂ B₁ B₂)
    (r₁ : A₁ →[L₁] B₁) (r₂ : A₂ →[L₂] B₂) :
    IsRepMorphism f g r₁ r₂ = (∀ a : A₁, r₂.comp (f a).toHom = (g (r₁ a)).toHom.comp r₂) := rfl

/-- `(r₁, r₂)` is a morphism of representations iff `r₂ (f a m) = g (r₁ a) (r₂ m)`. -/
theorem isRepMorphism_iff (f : AlgebraRep L₁ L₂ A₁ A₂) (g : AlgebraRep L₁ L₂ B₁ B₂)
    (r₁ : A₁ →[L₁] B₁) (r₂ : A₂ →[L₂] B₂) :
    IsRepMorphism f g r₁ r₂ ↔ ∀ (a : A₁) (m : A₂), r₂ (f a m) = g (r₁ a) (r₂ m) :=
  ⟨fun h a m ↦ DFunLike.congr_fun (h a) m, fun h a ↦ FirstOrder.Language.Hom.ext (h a)⟩

/-- Bundled morphism `(fst, snd)` from representation `f` to representation `g`. -/
@[ext] structure RepMorphism (f : AlgebraRep L₁ L₂ A₁ A₂) (g : AlgebraRep L₁ L₂ B₁ B₂) where
  /-- Homomorphism `A₁ →[L₁] B₁` on acting algebras. -/
  fst : A₁ →[L₁] B₁
  /-- Homomorphism `A₂ →[L₂] B₂` on carrier algebras. -/
  snd : A₂ →[L₂] B₂
  /-- Equivariance `snd ∘ f a = g (fst a) ∘ snd`. -/
  comm' : IsRepMorphism f g fst snd

namespace RepMorphism

/-- Equivariance of a `RepMorphism` as composition of homomorphisms. -/
theorem comm {f : AlgebraRep L₁ L₂ A₁ A₂} {g : AlgebraRep L₁ L₂ B₁ B₂}
    (r : RepMorphism f g) (a : A₁) :
    r.snd.comp (f a).toHom = (g (r.fst a)).toHom.comp r.snd := r.comm' a

@[simp] theorem map_act {f : AlgebraRep L₁ L₂ A₁ A₂} {g : AlgebraRep L₁ L₂ B₁ B₂}
    (r : RepMorphism f g) (a : A₁) (m : A₂) : r.snd (f a m) = g (r.fst a) (r.snd m) :=
  DFunLike.congr_fun (r.comm a) m

/-- Identity morphism on a representation `f`. -/
def id (f : AlgebraRep L₁ L₂ A₁ A₂) : RepMorphism f f :=
  ⟨FirstOrder.Language.Hom.id L₁ A₁, FirstOrder.Language.Hom.id L₂ A₂, fun _ ↦ rfl⟩

/-- Composition of representation morphisms. -/
def comp {C₁ C₂ : Type*} [L₁.Structure C₁] [L₂.Structure C₂]
    {f : AlgebraRep L₁ L₂ A₁ A₂} {g : AlgebraRep L₁ L₂ B₁ B₂} {h : AlgebraRep L₁ L₂ C₁ C₂}
    (s : RepMorphism g h) (r : RepMorphism f g) : RepMorphism f h where
  fst := s.fst.comp r.fst
  snd := s.snd.comp r.snd
  comm' a := FirstOrder.Language.Hom.ext fun m ↦ by
    change s.snd (r.snd (f a m)) = h (s.fst (r.fst a)) (s.snd (r.snd m))
    rw [r.map_act, s.map_act]

end RepMorphism

/-- Predicate for `r₂ : A₂ →[L₂] B₂` to be a reduced morphism from `f` to `g`. -/
def IsReducedRepMorphism (f : AlgebraRep L₁ L₂ A₁ A₂) (g : AlgebraRep L₁ L₂ A₁ B₂)
    (r₂ : A₂ →[L₂] B₂) : Prop :=
  IsRepMorphism f g (FirstOrder.Language.Hom.id L₁ A₁) r₂

/-- Definitional unfolding of `IsReducedRepMorphism`. -/
theorem isReducedRepMorphism_def (f : AlgebraRep L₁ L₂ A₁ A₂) (g : AlgebraRep L₁ L₂ A₁ B₂)
    (r₂ : A₂ →[L₂] B₂) :
    IsReducedRepMorphism f g r₂ =
      (∀ a : A₁, r₂.comp (f a).toHom = (g a).toHom.comp r₂) := rfl

/-- `r₂ : A₂ →[L₂] B₂` is a reduced morphism from `f` to `g` iff `r₂ (f a m) = g a (r₂ m)`. -/
theorem isReducedRepMorphism_iff (f : AlgebraRep L₁ L₂ A₁ A₂) (g : AlgebraRep L₁ L₂ A₁ B₂)
    (r₂ : A₂ →[L₂] B₂) :
    IsReducedRepMorphism f g r₂ ↔ ∀ (a : A₁) (m : A₂), r₂ (f a m) = g a (r₂ m) :=
  isRepMorphism_iff f g (FirstOrder.Language.Hom.id L₁ A₁) r₂

/-- Bundled reduced morphism of representations `f` and `g` of the same algebra `A₁`. -/
structure ReducedRepMorphism (f : AlgebraRep L₁ L₂ A₁ A₂) (g : AlgebraRep L₁ L₂ A₁ B₂) where
  /-- The underlying `L₂`-homomorphism `A₂ →[L₂] B₂`. -/
  toHom : A₂ →[L₂] B₂
  /-- Equivariance `toHom ∘ f a = g a ∘ toHom`. -/
  comm' : IsReducedRepMorphism f g toHom

namespace ReducedRepMorphism

instance instFunLike {f : AlgebraRep L₁ L₂ A₁ A₂} {g : AlgebraRep L₁ L₂ A₁ B₂} :
    FunLike (ReducedRepMorphism f g) A₂ B₂ where
  coe r := r.toHom
  coe_injective _ _ h := by
    cases ‹ReducedRepMorphism f g›; cases ‹ReducedRepMorphism f g›
    congr; exact DFunLike.coe_injective h

instance instHomClass {f : AlgebraRep L₁ L₂ A₁ A₂} {g : AlgebraRep L₁ L₂ A₁ B₂} :
    FirstOrder.Language.HomClass L₂ (ReducedRepMorphism f g) A₂ B₂ where
  map_fun r _ ω x := r.toHom.map_fun ω x
  map_rel r _ rel x hr := r.toHom.map_rel rel x hr

/-- Two reduced morphisms are equal iff they agree pointwise on `A₂`. -/
@[ext] theorem ext {f : AlgebraRep L₁ L₂ A₁ A₂} {g : AlgebraRep L₁ L₂ A₁ B₂}
    {r s : ReducedRepMorphism f g} (h : ∀ m : A₂, r m = s m) : r = s := DFunLike.ext r s h

@[simp] theorem toHom_apply {f : AlgebraRep L₁ L₂ A₁ A₂} {g : AlgebraRep L₁ L₂ A₁ B₂}
    (r : ReducedRepMorphism f g) (m : A₂) : r.toHom m = r m := rfl

@[simp] theorem map_act {f : AlgebraRep L₁ L₂ A₁ A₂} {g : AlgebraRep L₁ L₂ A₁ B₂}
    (r : ReducedRepMorphism f g) (a : A₁) (m : A₂) : r (f a m) = g a (r m) :=
  (isReducedRepMorphism_iff f g r.toHom).mp r.comm' a m

/-- Promote a `ReducedRepMorphism` to a `RepMorphism` with `fst = Hom.id L₁ A₁`. -/
def toRepMorphism {f : AlgebraRep L₁ L₂ A₁ A₂} {g : AlgebraRep L₁ L₂ A₁ B₂}
    (r : ReducedRepMorphism f g) : RepMorphism f g :=
  ⟨FirstOrder.Language.Hom.id L₁ A₁, r.toHom, r.comm'⟩

/-- Identity reduced morphism on `f`. -/
def id (f : AlgebraRep L₁ L₂ A₁ A₂) : ReducedRepMorphism f f :=
  ⟨FirstOrder.Language.Hom.id L₂ A₂, fun _ ↦ rfl⟩

/-- Composition of reduced morphisms of representations. -/
def comp {C₂ : Type*} [L₂.Structure C₂]
    {f : AlgebraRep L₁ L₂ A₁ A₂} {g : AlgebraRep L₁ L₂ A₁ B₂} {h : AlgebraRep L₁ L₂ A₁ C₂}
    (s : ReducedRepMorphism g h) (r : ReducedRepMorphism f g) : ReducedRepMorphism f h where
  toHom := s.toHom.comp r.toHom
  comm' a := FirstOrder.Language.Hom.ext fun m ↦ by
    change s (r (f a m)) = h a (s (r m)); rw [r.map_act, s.map_act]

end ReducedRepMorphism

end RepMorphisms

/-! ### Stable Sets, Subrepresentations, Complete Lattice, and Closure Operator -/

section Subrepresentations

variable {L₁ : FirstOrder.Language.{u₁, v₁}} {L₂ : FirstOrder.Language.{u₂, v₂}}
variable {A₁ : Type w₁} {A₂ : Type w₂} [L₁.Structure A₁] [L₂.Structure A₂]

/-- A subset `B₂ ⊆ A₂` is stable under `f` if `f a m ∈ B₂` for all `a : A₁` and `m ∈ B₂`. -/
def IsStableSet (f : AlgebraRep L₁ L₂ A₁ A₂) (B₂ : Set A₂) : Prop :=
  ∀ (a : A₁) {m : A₂}, m ∈ B₂ → f a m ∈ B₂

/-- Definitional unfolding of `IsStableSet`. -/
theorem isStableSet_def (f : AlgebraRep L₁ L₂ A₁ A₂) (B₂ : Set A₂) :
    IsStableSet f B₂ = (∀ (a : A₁) {m : A₂}, m ∈ B₂ → f a m ∈ B₂) := rfl

/-- An `L₁`-structure `endStructS` on `AlgEnd L₂ S` is restriction-compatible with `endStruct`
on `AlgEnd L₂ A₂` when `L₁`-operations commute with restriction to `S`. -/
def IsRestrictCompatible (S : L₂.Substructure A₂)
    (endStruct : L₁.Structure (AlgEnd L₂ A₂)) (endStructS : L₁.Structure (AlgEnd L₂ S)) : Prop :=
  (∀ {n : ℕ} (ω : L₁.Functions n) (φ : Fin n → AlgEnd L₂ A₂)
    (hφ : ∀ k m, m ∈ S → φ k m ∈ S) (m : S),
    ((@FirstOrder.Language.Structure.funMap L₁ _ endStructS n ω
      (fun k ↦ (φ k).restrict S (hφ k)) m : S) : A₂) =
      (@FirstOrder.Language.Structure.funMap L₁ _ endStruct n ω φ) m) ∧
  (∀ {n : ℕ} (r : L₁.Relations n) (φ : Fin n → AlgEnd L₂ A₂)
    (hφ : ∀ k m, m ∈ S → φ k m ∈ S),
    @FirstOrder.Language.Structure.RelMap L₁ _ endStruct n r φ →
      @FirstOrder.Language.Structure.RelMap L₁ _ endStructS n r
        (fun k ↦ (φ k).restrict S (hφ k)))

/-- Restricting a representation `f` to a stable substructure `S` with compatible `endStructS`
yields a subrepresentation `AlgebraRep L₁ L₂ A₁ S`. -/
def subrepresentationOfRep (f : AlgebraRep L₁ L₂ A₁ A₂) (S : L₂.Substructure A₂)
    (hS : IsStableSet f S) (endStructS : L₁.Structure (AlgEnd L₂ S))
    (hcompat : IsRestrictCompatible S f.endStruct endStructS) : AlgebraRep L₁ L₂ A₁ S where
  endStruct := endStructS
  toHom :=
    { toFun := fun a ↦ (f a).restrict S (fun _ hm ↦ hS a hm)
      map_fun' := fun {n} ω x ↦ by
        apply AlgEnd.ext; intro m; apply Subtype.ext
        have hEq := hcompat.1 ω (fun k ↦ f (x k)) (fun k _ hm ↦ hS (x k) hm) m
        change f (FirstOrder.Language.Structure.funMap ω x) m =
          ((@FirstOrder.Language.Structure.funMap L₁ _ endStructS n ω
            (fun k ↦ (f (x k)).restrict S (fun _ hm ↦ hS (x k) hm)) m : S) : A₂)
        rw [hEq, f.map_fun ω x]
      map_rel' := fun {n} r x hx ↦
        hcompat.2 r (fun k ↦ f (x k)) (fun k _ hm ↦ hS (x k) hm)
          (@FirstOrder.Language.Hom.map_rel L₁ A₁ (AlgEnd L₂ A₂) _ f.endStruct f.toHom n r x hx) }

@[simp] theorem coe_subrepresentationOfRep_apply (f : AlgebraRep L₁ L₂ A₁ A₂)
    (S : L₂.Substructure A₂) (hS : IsStableSet f S)
    (endStructS : L₁.Structure (AlgEnd L₂ S))
    (hcompat : IsRestrictCompatible S f.endStruct endStructS) (a : A₁) (m : S) :
    (subrepresentationOfRep f S hS endStructS hcompat a m : A₂) = f a m := rfl

/-- The inclusion `S.subtype.toHom : S →[L₂] A₂` is a reduced morphism into `f`. -/
def subrepresentationInclusion (f : AlgebraRep L₁ L₂ A₁ A₂) (S : L₂.Substructure A₂)
    (hS : IsStableSet f S) (endStructS : L₁.Structure (AlgEnd L₂ S))
    (hcompat : IsRestrictCompatible S f.endStruct endStructS) :
    ReducedRepMorphism (subrepresentationOfRep f S hS endStructS hcompat) f where
  toHom := S.subtype.toHom
  comm' _ := FirstOrder.Language.Hom.ext fun _ ↦ rfl

/-- Bundled subrepresentation of `f`: an `L₂`-substructure of `A₂` stable under every `f a`. -/
structure Subrepresentation (f : AlgebraRep L₁ L₂ A₁ A₂) where
  /-- The underlying `L₂`-substructure of `A₂`. -/
  toSubstructure : L₂.Substructure A₂
  /-- Stability under `f a` for all `a : A₁`. -/
  stable' : IsStableSet f toSubstructure

namespace Subrepresentation

/-- The underlying substructure of a `Subrepresentation` is stable under `f`. -/
theorem stable {f : AlgebraRep L₁ L₂ A₁ A₂} (S : Subrepresentation f) :
    IsStableSet f S.toSubstructure := S.stable'

instance instSetLike (f : AlgebraRep L₁ L₂ A₁ A₂) : SetLike (Subrepresentation f) A₂ where
  coe S := S.toSubstructure
  coe_injective S T h := by cases S; cases T; congr; exact SetLike.coe_injective h

instance instPartialOrder (f : AlgebraRep L₁ L₂ A₁ A₂) : PartialOrder (Subrepresentation f) :=
  .ofSetLike (Subrepresentation f)

/-- Two subrepresentations are equal iff they have the same elements. -/
@[ext] theorem ext {f : AlgebraRep L₁ L₂ A₁ A₂} {S T : Subrepresentation f}
    (h : ∀ x : A₂, x ∈ S ↔ x ∈ T) : S = T := SetLike.ext h

/-- Subrepresentations are closed under all `L₂`-function symbols. -/
theorem fun_mem {f : AlgebraRep L₁ L₂ A₁ A₂} (S : Subrepresentation f)
    {n : ℕ} (ω : L₂.Functions n) (x : Fin n → A₂) (hx : ∀ i, x i ∈ S) :
    FirstOrder.Language.Structure.funMap ω x ∈ S := S.toSubstructure.fun_mem ω x hx

/-- Subrepresentations are closed under `f a` for every `a : A₁`. -/
theorem act_mem {f : AlgebraRep L₁ L₂ A₁ A₂} (S : Subrepresentation f)
    (a : A₁) {m : A₂} (hm : m ∈ S) : f a m ∈ S := S.stable' a hm

instance instTop (f : AlgebraRep L₁ L₂ A₁ A₂) : Top (Subrepresentation f) :=
  ⟨⟨⊤, fun _ _ _ ↦ Set.mem_univ _⟩⟩

instance instInhabited (f : AlgebraRep L₁ L₂ A₁ A₂) : Inhabited (Subrepresentation f) := ⟨⊤⟩

@[simp] theorem mem_top {f : AlgebraRep L₁ L₂ A₁ A₂} (x : A₂) :
    x ∈ (⊤ : Subrepresentation f) := Set.mem_univ x

@[simp] theorem coe_top (f : AlgebraRep L₁ L₂ A₁ A₂) :
    ((⊤ : Subrepresentation f) : Set A₂) = Set.univ := rfl

instance instMin (f : AlgebraRep L₁ L₂ A₁ A₂) : Min (Subrepresentation f) where
  min S T :=
    ⟨S.toSubstructure ⊓ T.toSubstructure, fun a _ hm ↦ ⟨S.act_mem a hm.1, T.act_mem a hm.2⟩⟩

@[simp] theorem coe_inf {f : AlgebraRep L₁ L₂ A₁ A₂} (S T : Subrepresentation f) :
    ((S ⊓ T : Subrepresentation f) : Set A₂) = (S : Set A₂) ∩ (T : Set A₂) := rfl

@[simp] theorem mem_inf {f : AlgebraRep L₁ L₂ A₁ A₂} {S T : Subrepresentation f} {x : A₂} :
    x ∈ S ⊓ T ↔ x ∈ S ∧ x ∈ T := Iff.rfl

instance instInfSet (f : AlgebraRep L₁ L₂ A₁ A₂) : InfSet (Subrepresentation f) where
  sInf 𝔖 :=
    { toSubstructure :=
        { carrier := ⋂ S ∈ 𝔖, (S : Set A₂)
          fun_mem := fun {_} ω x hx ↦ Set.mem_iInter₂.mpr fun S hS ↦
            S.fun_mem ω x fun i ↦ Set.mem_iInter₂.mp (hx i) S hS }
      stable' := fun a {_} hm ↦ Set.mem_iInter₂.mpr fun S hS ↦
        S.act_mem a (Set.mem_iInter₂.mp hm S hS) }

@[simp] theorem coe_sInf {f : AlgebraRep L₁ L₂ A₁ A₂} (𝔖 : Set (Subrepresentation f)) :
    ((sInf 𝔖 : Subrepresentation f) : Set A₂) = ⋂ S ∈ 𝔖, (S : Set A₂) := rfl

/-- An element lies in `sInf 𝔖` iff it lies in every `S ∈ 𝔖`. -/
theorem mem_sInf {f : AlgebraRep L₁ L₂ A₁ A₂} {𝔖 : Set (Subrepresentation f)} {x : A₂} :
    x ∈ sInf 𝔖 ↔ ∀ S ∈ 𝔖, x ∈ S := Set.mem_iInter₂

/-- The family of all subrepresentations of `f` forms a `CompleteLattice`. -/
instance instCompleteLattice (f : AlgebraRep L₁ L₂ A₁ A₂) :
    CompleteLattice (Subrepresentation f) where
  __ := completeLatticeOfInf (Subrepresentation f) fun _ ↦
    IsGLB.of_image
      (fun {S T : Subrepresentation f} ↦ show (S : Set A₂) ≤ T ↔ S ≤ T from SetLike.coe_subset_coe)
      isGLB_biInf
  le := (· ≤ ·); lt := (· < ·)
  top := ⊤; le_top := fun _ _ _ ↦ Set.mem_univ _
  inf := (· ⊓ ·); sInf := InfSet.sInf
  le_inf := fun _ _ _ ha hb _ hx ↦ ⟨ha hx, hb hx⟩
  inf_le_left := fun _ _ _ ↦ And.left; inf_le_right := fun _ _ _ ↦ And.right

/-- An element lies in `⨅ i, S i` iff it lies in `S i` for every `i`. -/
theorem mem_iInf {f : AlgebraRep L₁ L₂ A₁ A₂} {ι : Sort*}
    {S : ι → Subrepresentation f} {x : A₂} :
    x ∈ ⨅ i, S i ↔ ∀ i, x ∈ S i := by simp only [iInf, mem_sInf, Set.forall_mem_range]

end Subrepresentation

/-- Closure operator `J[f, X]` sending `X ⊆ A₂` to the least subrepresentation containing `X`. -/
def subrepClosure (f : AlgebraRep L₁ L₂ A₁ A₂) (X : Set A₂) : Subrepresentation f :=
  sInf {S : Subrepresentation f | X ⊆ S}

/-- Definitional unfolding of `subrepClosure f X`. -/
theorem subrepClosure_def (f : AlgebraRep L₁ L₂ A₁ A₂) (X : Set A₂) :
    subrepClosure f X = sInf {S : Subrepresentation f | X ⊆ S} := rfl

/-- An element lies in `subrepClosure f X` iff it lies in every subrepresentation containing `X`. -/
theorem mem_subrepClosure {f : AlgebraRep L₁ L₂ A₁ A₂} {X : Set A₂} {x : A₂} :
    x ∈ subrepClosure f X ↔ ∀ S : Subrepresentation f, X ⊆ S → x ∈ S :=
  Subrepresentation.mem_sInf

@[simp] theorem subset_subrepClosure (f : AlgebraRep L₁ L₂ A₁ A₂) (X : Set A₂) :
    X ⊆ (subrepClosure f X : Set A₂) := fun _ hx ↦ mem_subrepClosure.mpr fun _ hS ↦ hS hx

@[simp] theorem subrepClosure_le {f : AlgebraRep L₁ L₂ A₁ A₂} {X : Set A₂}
    {S : Subrepresentation f} : subrepClosure f X ≤ S ↔ X ⊆ S :=
  ⟨fun h ↦ (subset_subrepClosure f X).trans h, fun h _ hx ↦ mem_subrepClosure.mp hx S h⟩

/-- Galois insertion between `subrepClosure f` and the carrier coercion. -/
def giSubrepClosure (f : AlgebraRep L₁ L₂ A₁ A₂) :
    GaloisInsertion (subrepClosure f) (fun S : Subrepresentation f ↦ (S : Set A₂)) where
  choice X _ := subrepClosure f X
  gc _ _ := subrepClosure_le
  le_l_u _ := subset_subrepClosure f _
  choice_eq _ _ := rfl

@[gcongr] theorem subrepClosure_mono {f : AlgebraRep L₁ L₂ A₁ A₂} ⦃X Y : Set A₂⦄
    (h : X ⊆ Y) : subrepClosure f X ≤ subrepClosure f Y :=
  (giSubrepClosure f).gc.monotone_l h

@[simp] theorem subrepClosure_eq {f : AlgebraRep L₁ L₂ A₁ A₂} (S : Subrepresentation f) :
    subrepClosure f (S : Set A₂) = S := (giSubrepClosure f).l_u_eq S

/-- Idempotence of `subrepClosure f`. -/
theorem subrepClosure_idempotent (f : AlgebraRep L₁ L₂ A₁ A₂) (X : Set A₂) :
    subrepClosure f (subrepClosure f X : Set A₂) = subrepClosure f X :=
  subrepClosure_eq (subrepClosure f X)

/-- Induction principle for `subrepClosure f X`. -/
theorem subrepClosure_induction {f : AlgebraRep L₁ L₂ A₁ A₂} {X : Set A₂}
    {p : A₂ → Prop} {x : A₂} (hx : x ∈ subrepClosure f X) (hX : ∀ y ∈ X, p y)
    (hfun : ∀ {n : ℕ} (ω : L₂.Functions n) (v : Fin n → A₂),
      (∀ i, p (v i)) → p (FirstOrder.Language.Structure.funMap ω v))
    (hact : ∀ (a : A₁) {y : A₂}, p y → p (f a y)) : p x :=
  let S : Subrepresentation f := ⟨⟨{y | p y}, fun {_} ω _ hv ↦ hfun ω _ hv⟩, hact⟩
  mem_subrepClosure.mp hx S hX

/-- A subset `X ⊆ A₂` is a generating set of `f` if `subrepClosure f X = ⊤`. -/
def AlgebraRep.IsGeneratingSet (f : AlgebraRep L₁ L₂ A₁ A₂) (X : Set A₂) : Prop :=
  subrepClosure f X = ⊤

/-- Definitional unfolding of `AlgebraRep.IsGeneratingSet`. -/
theorem AlgebraRep.isGeneratingSet_def (f : AlgebraRep L₁ L₂ A₁ A₂) (X : Set A₂) :
    f.IsGeneratingSet X = (subrepClosure f X = ⊤) := rfl

/-- `X` is a generating set of `f` iff every `x : A₂` belongs to `subrepClosure f X`. -/
theorem AlgebraRep.isGeneratingSet_iff (f : AlgebraRep L₁ L₂ A₁ A₂) (X : Set A₂) :
    f.IsGeneratingSet X ↔ ∀ x : A₂, x ∈ subrepClosure f X :=
  ⟨fun h x ↦ h ▸ Subrepresentation.mem_top x,
    fun h ↦ Subrepresentation.ext fun x ↦ ⟨fun _ ↦ Subrepresentation.mem_top x, fun _ ↦ h x⟩⟩

end Subrepresentations

end Representations

end Papers.arxiv_2510_15925
