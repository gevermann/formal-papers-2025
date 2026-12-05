module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirco A. Mannucci, Corey Thuro,
   "Resource-Bounded Type Theory: Compositional Cost Analysis via Graded Modalities",
   arXiv:2512.06952 (v1), https://arxiv.org/abs/2512.06952. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06952.ConcreteModels
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-!
# Syntactic Clone Initiality and Presheaf Non-Initiality

Formalization with standard Lean axioms of Theorem 4.22 and its
Embedding Corollary 4.23 (Section 4.7 of Mannucci and Thuro, `arXiv:2512.06952v1`), including the
presheaf non-initiality counterexamples (`parityNatRBModel`, `counterexample_presheaf_not_initial`,
`counterexample_gSemPresheaf_not_initial`) and categorical initiality of `synRBAlgebra`
(`synRBAlgebra_isInitial`, `synRBAlgebraULift_isInitial`, `unique_hom_to_rbCatModel`).

## Main declarations

- `Papers.arxiv_2512_06952.parityNatRBModel`,
  `Papers.arxiv_2512_06952.parityNatRBModel_consistent`,
  `Papers.arxiv_2512_06952.PresheafModelMorphism`,
  `Papers.arxiv_2512_06952.counterexample_presheaf_not_initial`,
  `Papers.arxiv_2512_06952.GSemPresheafModelMorphism`,
  `Papers.arxiv_2512_06952.counterexample_gSemPresheaf_not_initial`: non-degenerate parity
  resource-bounded model on `Type 0` proving that neither `presheafRBModel` nor `gSemPresheaf` in
  `ℕ ⥤ Type 0` is initial among resource-bounded models.
- `Papers.arxiv_2512_06952.RBCloneStruct`, `Papers.arxiv_2512_06952.RBCloneRel`,
  `Papers.arxiv_2512_06952.IsLawfulRBClone`, `Papers.arxiv_2512_06952.RBCloneAlgebra`,
  `Papers.arxiv_2512_06952.RBCloneHom`, `Papers.arxiv_2512_06952.synRBAlgebra`,
  `Papers.arxiv_2512_06952.synRBAlgebraULift`,
  `Papers.arxiv_2512_06952.RBCatModel.toCloneAlgebra`: clone algebra signature, lawfulness,
  syntactic clone algebra `synRBAlgebra`, universe-lifted variant `synRBAlgebraULift`, and
  embedding of any `RBCatModel` as a clone algebra.
- `Papers.arxiv_2512_06952.synRBAlgebra_isInitial`,
  `Papers.arxiv_2512_06952.synRBAlgebraULift_isInitial`,
  `Papers.arxiv_2512_06952.unique_hom_to_rbCatModel`,
  `Papers.arxiv_2512_06952.unique_hom_to_rbCatModel_embedding`,
  `Papers.arxiv_2512_06952.unique_hom_to_rbCatModel_sameUniv`: categorical initiality
  (`Limits.IsInitial`) of `synRBAlgebra` / `synRBAlgebraULift` and universal property into any
  `RBCatModel`, instantiated to `setRBModel`, `presheafRBModel`, and `parityNatRBModel`.

## Source correspondence

Formalizes and repairs Section 4.7 of
`main.tex` (`arXiv:2512.06952v1`):
- Theorem 4.22: `synRBAlgebra_isInitial`,
  `synRBAlgebraULift_isInitial`, and `unique_hom_to_rbCatModel`.
- Corollary 4.23 (`Embedding into arbitrary models`): `unique_hom_to_rbCatModel_embedding`.

## Formalization Notes

Theorem 4.22 identifies the initial syntactic model $\mathbf{Syn}$ with the ambient presheaf topos
$\mathbf{Set}^L$; `counterexample_presheaf_not_initial` and
`counterexample_gSemPresheaf_not_initial` construct `parityNatRBModel` showing why $\mathbf{Set}^L$
itself is not initial, whereas the syntactic clone algebra `synRBAlgebra` is initial (see
`Papers/arxiv_2512_06952/README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2512_06952

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe u₀ u v w₀ w₁

section PresheafNonInitiality

/-- Value carrier for `parityNatRBModel`, interpreting both `.bool` and `.nat` as `Bool`. -/
@[expose] def ParityVal : GTy ℕ → Type 0
  | .bool => Bool | .nat => Bool | .prod A B => ParityVal A × ParityVal B
  | .arr c A B => { f : ParityVal A → ParityVal B × ℕ // ∀ a, (f a).2 ≤ c }
  | .box s A => ParityVal A × { b : ℕ // b ≤ s }

/-- Graded arrow carrier for `parityNatRBModel`. -/
abbrev ParityArrObj (c : ℕ) (A B : GTy ℕ) : Type 0 :=
  { f : ParityVal A → ParityVal B × ℕ // ∀ a, (f a).2 ≤ c }

/-- Graded box carrier for `parityNatRBModel`. -/
abbrev ParityBoxObj (s : ℕ) (A : GTy ℕ) : Type 0 := ParityVal A × { b : ℕ // b ≤ s }

/-- Adapter from `rbValObj` to `ParityVal`. -/
@[expose] def valToParity :
    ∀ A : GTy ℕ, rbValObj Bool Bool ParityArrObj ParityBoxObj A → ParityVal A
  | .bool, x => x | .nat, x => x | .prod A B, p => (valToParity A p.1, valToParity B p.2)
  | .arr _ _ _, x => x | .box _ _, x => x

/-- Inverse adapter from `ParityVal` to `rbValObj`. -/
@[expose] def parityToVal :
    ∀ A : GTy ℕ, ParityVal A → rbValObj Bool Bool ParityArrObj ParityBoxObj A
  | .bool, x => x | .nat, x => x | .prod A B, p => (parityToVal A p.1, parityToVal B p.2)
  | .arr _ _ _, x => x | .box _ _, x => x

private theorem valToParity_parityToVal (A : GTy ℕ) (x : ParityVal A) :
    valToParity A (parityToVal A x) = x := by
  induction A with
  | bool | nat | arr _ _ _ | box _ _ => rfl
  | prod _ _ ihA ihB => exact Prod.ext (ihA x.1) (ihB x.2)

private theorem parityToVal_valToParity (A : GTy ℕ)
    (x : rbValObj Bool Bool ParityArrObj ParityBoxObj A) :
    parityToVal A (valToParity A x) = x := by
  induction A with
  | bool | nat | arr _ _ _ | box _ _ => rfl
  | prod _ _ ihA ihB => exact Prod.ext (ihA x.1) (ihB x.2)

/-- Categorical resource-bounded signature `parityNatRBStruct` on `Type 0` identifying natural
number literals by their parity. -/
abbrev parityNatRBStruct : RBCatStruct ℕ (Type 0) where
  resObj := ℕ; leObj := { p : ℕ × ℕ // p.1 ≤ p.2 }; leMap := ↾Subtype.val
  addMor := ↾fun p => p.1 + p.2; supMor := ↾fun p => p.1 ⊔ p.2
  botMor := ↾fun _ => ⊥; constRes a := ↾fun _ => a
  baseBool := Bool; baseNat := Bool; arrObj := ParityArrObj; boxObj := ParityBoxObj
  ttMor := ↾fun _ => true; ffMor := ↾fun _ => false; natLitMor n := ↾fun _ => decide (n % 2 = 1)
  iteMor _ := ↾fun p => if p.1 then p.2.1 else p.2.2
  evalMor _ A B := ↾fun p => let res := p.1.1 (valToParity A p.2); (parityToVal B res.1, res.2)
  curry c A B X h hh := ↾fun x =>
    ⟨fun a => let res := h (x, parityToVal A a); (valToParity B res.1, res.2), fun a => by
      let p : X ⊗ rbValObj Bool Bool ParityArrObj ParityBoxObj A := (x, parityToVal A a)
      rcases hh with ⟨w, hw⟩; have hc := ConcreteCategory.congr_hom hw p
      change (w p).1 = ((h p).2, c) at hc; have hl := (w p).2; rwa [hc] at hl⟩
  boxIntro s A _ t ht := ↾fun x => (valToParity A (t x).1, ⟨(t x).2, by
    rcases ht with ⟨w, hw⟩; have hc := ConcreteCategory.congr_hom hw x
    change (w x).1 = ((t x).2, s) at hc; have hl := (w x).2; rwa [hc] at hl⟩)
  boxCounit _ A := ↾fun p => parityToVal A p.1
  boxMono _ hs := ↾fun p => (p.1, ⟨p.2.1, p.2.2.trans hs⟩)
  arrMono _ _ hc := ↾fun f => ⟨f.1, fun a => (f.2 a).trans hc⟩
  boxMap _ {A B} g := ↾fun p => (valToParity B (g (parityToVal A p.1)), p.2)

private theorem parity_internalLe_iff {X : Type 0} (f g : X ⟶ parityNatRBStruct.resObj) :
    InternalLe parityNatRBStruct f g ↔ ∀ x, (f x : ℕ) ≤ (g x : ℕ) := by
  constructor
  · rintro ⟨w, hw⟩ x; have hc := ConcreteCategory.congr_hom hw x
    change (w x).1 = (f x, g x) at hc; have hl := (w x).2; rwa [hc] at hl
  · intro hfg; exact ⟨↾fun x => ⟨(f x, g x), hfg x⟩, ConcreteCategory.hom_ext _ _ fun _ => rfl⟩

private theorem isLawfulRBOrder_parity : IsLawfulRBOrder parityNatRBStruct := by
  refine ⟨⟨fun {Z} g h eq => ConcreteCategory.hom_ext _ _ fun x =>
      Subtype.ext (ConcreteCategory.congr_hom eq x)⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ f; exact (parity_internalLe_iff f f).mpr fun _ => le_rfl
  · intro _ f g h h1 h2; exact (parity_internalLe_iff f h).mpr fun x =>
      ((parity_internalLe_iff f g).mp h1 x).trans ((parity_internalLe_iff g h).mp h2 x)
  · intro _ _; exact (parity_internalLe_iff _ _).mpr fun _ => bot_le
  · intro _ _ _ _ _ hf hg; exact (parity_internalLe_iff _ _).mpr fun x =>
      add_le_add ((parity_internalLe_iff _ _).mp hf x) ((parity_internalLe_iff _ _).mp hg x)
  · intro _ _ _; exact (parity_internalLe_iff _ _).mpr fun _ => le_sup_left
  · intro _ _ _; exact (parity_internalLe_iff _ _).mpr fun _ => le_sup_right
  · intro _ _ _ _ hf hg; exact (parity_internalLe_iff _ _).mpr fun x =>
      sup_le ((parity_internalLe_iff _ _).mp hf x) ((parity_internalLe_iff _ _).mp hg x)

private theorem isLawfulRBConst_parity : IsLawfulRBConst parityNatRBStruct :=
  ⟨ConcreteCategory.hom_ext _ _ fun _ => rfl, fun _ _ => ConcreteCategory.hom_ext _ _ fun _ => rfl,
    fun _ _ => ConcreteCategory.hom_ext _ _ fun _ => rfl,
    fun hab => (parity_internalLe_iff _ _).mpr fun _ => hab⟩

private theorem isLawfulRBCurrying_parity : IsLawfulRBCurrying parityNatRBStruct := by
  refine ⟨fun c A B => (parity_internalLe_iff _ _).mpr fun p => p.1.2 (valToParity A p.2),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c A B X h _; refine ConcreteCategory.hom_ext _ _ fun ⟨x, a⟩ => ?_
    let p : X ⊗ parityNatRBStruct.valObj A := (x, parityToVal A (valToParity A a))
    have hp : p = (x, a) := congrArg (fun u => (x, u)) (parityToVal_valToParity A a)
    change (parityToVal B (valToParity B (h p).1), (h p).2) = h (x, a)
    rw [hp, parityToVal_valToParity B]; exact Prod.mk.eta
  · intro c A B X h _ k hk
    refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (funext fun a => ?_)
    let p : X ⊗ parityNatRBStruct.valObj A := (x, parityToVal A a)
    have hev := ConcreteCategory.congr_hom hk p
    change (parityToVal B ((k x).1 (valToParity A (parityToVal A a))).1,
      ((k x).1 (valToParity A (parityToVal A a))).2) = h p at hev
    rw [valToParity_parityToVal A a] at hev; apply Prod.ext
    · have h1 := congrArg (valToParity B) (congrArg Prod.fst hev)
      rwa [valToParity_parityToVal B _] at h1
    · change ((k x).1 a).2 = (h p).2; exact congrArg Prod.snd hev
  · intros; exact ConcreteCategory.hom_ext _ _ fun _ => rfl
  · intros; exact ConcreteCategory.hom_ext _ _ fun _ => rfl
  · intros; exact ConcreteCategory.hom_ext _ _ fun _ => rfl
  · intros; exact ConcreteCategory.hom_ext _ _ fun _ => rfl

private theorem isLawfulRBBox_parity : IsLawfulRBBox parityNatRBStruct := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intros; exact ConcreteCategory.hom_ext _ _ fun _ => rfl
  · intros; exact ConcreteCategory.hom_ext _ _ fun _ => rfl
  · intros; exact ConcreteCategory.hom_ext _ _ fun _ => rfl
  · intros; apply ConcreteCategory.hom_ext; intro _; exact Prod.ext rfl (Subtype.ext rfl)
  · intro _ A; exact ConcreteCategory.hom_ext _ _ fun ⟨a, _⟩ =>
      Prod.ext (valToParity_parityToVal A a) rfl
  · intro _ A B D f g; refine ConcreteCategory.hom_ext _ _ fun ⟨a, _⟩ => Prod.ext ?_ rfl
    change valToParity D (g (f (parityToVal A a))) =
      valToParity D (g (parityToVal B (valToParity B (f (parityToVal A a)))))
    rw [parityToVal_valToParity B]
  · intro _ A B g; refine ConcreteCategory.hom_ext _ _ fun ⟨a, _⟩ => ?_
    change parityToVal B (valToParity B (g (parityToVal A a))) = g (parityToVal A a)
    exact parityToVal_valToParity B _
  · intro _ A B _ t g _ _; apply ConcreteCategory.hom_ext; intro x; apply Prod.ext
    · change valToParity B (g (parityToVal A (valToParity A (t x).1))) = valToParity B (g (t x).1)
      rw [parityToVal_valToParity A]
    · exact Subtype.ext rfl
  · intros; exact ConcreteCategory.hom_ext _ _ fun _ => rfl

private theorem isLawfulRBIte_parity : IsLawfulRBIte parityNatRBStruct := by
  refine ⟨fun A => (parity_internalLe_iff _ _).mpr fun ⟨c, _⟩ => ?_, ?_⟩
  · cases c <;> dsimp [parityNatRBStruct] <;> [exact le_sup_right; exact le_sup_left]
  · intros; exact ConcreteCategory.hom_ext _ _ fun ⟨c, _⟩ => by cases c <;> rfl

/-- `parityNatRBStruct` satisfies all categorical resource-bounded model laws. -/
theorem parityNatRBStruct_lawful : IsLawfulRBModel parityNatRBStruct :=
  ⟨isLawfulRBOrder_parity, isLawfulRBConst_parity, isLawfulRBCurrying_parity,
    isLawfulRBBox_parity, isLawfulRBIte_parity⟩

/-- Lawful non-degenerate resource-bounded model `parityNatRBModel` on `Type 0` interpreting
both `.bool` and `.nat` as `Bool`, mapping `natLit n` to `decide (n % 2 = 1)`. -/
abbrev parityNatRBModel : RBCatModel ℕ (Type 0) :=
  ⟨parityNatRBStruct, parityNatRBStruct_lawful⟩

/-- Consistency and parity identification in `parityNatRBModel`: `ttMor ≠ ffMor`,
`natLitMor 0 ≠ natLitMor 1`, and `natLitMor 0 = natLitMor 2`. -/
theorem parityNatRBModel_consistent :
    parityNatRBModel.1.ttMor ≠ parityNatRBModel.1.ffMor ∧
      parityNatRBModel.1.natLitMor 0 ≠ parityNatRBModel.1.natLitMor 1 ∧
      parityNatRBModel.1.natLitMor 0 = parityNatRBModel.1.natLitMor 2 := by
  refine ⟨fun h => ?_, fun h => ?_, ConcreteCategory.hom_ext _ _ fun _ => rfl⟩
  · cases ConcreteCategory.congr_hom h PUnit.unit
  · cases ConcreteCategory.congr_hom h PUnit.unit

/-- Literal-preserving functor morphism from `presheafRBModel L` into `M : RBCatModel L C`. -/
structure PresheafModelMorphism (L : Type u) [ResourceLattice L]
    {C : Type v} [Category.{w₀} C] [CartesianMonoidalCategory C] (M : RBCatModel L C) where
  /-- Underlying functor. -/ F : (L ⥤ Type u) ⥤ C
  /-- Terminal iso. -/ unitIso : 𝟙_ C ≅ F.obj (𝟙_ (L ⥤ Type u))
  /-- Bool iso. -/ boolIso : F.obj ((presheafRBModel L).valObj .bool) ≅ M.valObj .bool
  /-- Nat iso. -/ natIso : F.obj ((presheafRBModel L).valObj .nat) ≅ M.valObj .nat
  /-- `tt` law. -/
  map_tt : unitIso.hom ≫ F.map (presheafRBModel L).1.ttMor ≫ boolIso.hom = M.1.ttMor
  /-- `ff` law. -/
  map_ff : unitIso.hom ≫ F.map (presheafRBModel L).1.ffMor ≫ boolIso.hom = M.1.ffMor
  /-- `natLit` law. -/
  map_natLit : ∀ n : ℕ,
    unitIso.hom ≫ F.map ((presheafRBModel L).1.natLitMor n) ≫ natIso.hom = M.1.natLitMor n

/-- Identity `PresheafModelMorphism` on `presheafRBModel L`. -/
def presheafModelMorphism_id (L : Type u) [ResourceLattice L] :
    PresheafModelMorphism L (presheafRBModel L) where
  F := 𝟭 (L ⥤ Type u); unitIso := Iso.refl _; boolIso := Iso.refl _; natIso := Iso.refl _
  map_tt := by simp
  map_ff := by simp
  map_natLit _ := by simp

/-- Stage-evaluation `PresheafModelMorphism` from `presheafRBModel L` into `setRBModel L`. -/
def presheafModelMorphism_eval_set (L : Type u) [ResourceLattice L] (r₀ : L) :
    PresheafModelMorphism L (setRBModel L) where
  F := (evaluation L (Type u)).obj r₀
  unitIso := Iso.refl _; boolIso := Iso.refl _; natIso := Iso.refl _
  map_tt := rfl; map_ff := rfl; map_natLit _ := rfl

private def isZeroPresheaf :
    (presheafRBModel ℕ).valObj .nat ⟶ (presheafRBModel ℕ).valObj .bool where
  app _ := ↾fun n => if n.down = 0 then ⟨true⟩ else ⟨false⟩; naturality _ _ _ := rfl

/-- Counterexample showing `presheafRBModel ℕ` in `ℕ ⥤ Type 0` is not initial:
there is no `PresheafModelMorphism` into `parityNatRBModel`. -/
theorem counterexample_presheaf_not_initial :
    IsEmpty (PresheafModelMorphism ℕ parityNatRBModel) := by
  refine ⟨fun φ => ?_⟩
  let f := φ.natIso.inv ≫ φ.F.map isZeroPresheaf ≫ φ.boolIso.hom
  have htt : (presheafRBModel ℕ).1.natLitMor 0 ≫ isZeroPresheaf =
      (presheafRBModel ℕ).1.ttMor :=
    NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  have hff : (presheafRBModel ℕ).1.natLitMor 2 ≫ isZeroPresheaf =
      (presheafRBModel ℕ).1.ffMor :=
    NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  have h0 : parityNatRBModel.1.natLitMor 0 ≫ f = parityNatRBModel.1.ttMor := by
    rw [← φ.map_natLit 0]; simp only [f, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (φ.F.map _), ← φ.F.map_comp, htt]; exact φ.map_tt
  have h2 : parityNatRBModel.1.natLitMor 2 ≫ f = parityNatRBModel.1.ffMor := by
    rw [← φ.map_natLit 2]; simp only [f, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (φ.F.map _), ← φ.F.map_comp, hff]; exact φ.map_ff
  exact parityNatRBModel_consistent.1
    (h0.symm.trans ((congrArg (· ≫ f) parityNatRBModel_consistent.2.2).trans h2))

/-- Canonical global literal morphism for `.tt` into `gSemPresheaf δ .bool`. -/
def gSemPresheafTT (L : Type u) [ResourceLattice L] (δ : CostParams L) :
    𝟙_ (L ⥤ Type u) ⟶ gSemPresheaf δ .bool where
  app r := ↾fun _ => ⟨(.tt, ⊥), .tt, bot_le, (gSemVal_bool δ r .tt).mpr ⟨.tt, Or.inl rfl⟩⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext rfl

/-- Canonical global literal morphism for `.ff` into `gSemPresheaf δ .bool`. -/
def gSemPresheafFF (L : Type u) [ResourceLattice L] (δ : CostParams L) :
    𝟙_ (L ⥤ Type u) ⟶ gSemPresheaf δ .bool where
  app r := ↾fun _ => ⟨(.ff, ⊥), .ff, bot_le, (gSemVal_bool δ r .ff).mpr ⟨.ff, Or.inr rfl⟩⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext rfl

/-- Canonical global literal morphism for `.natLit n` into `gSemPresheaf δ .nat`. -/
def gSemPresheafNatLit (L : Type u) [ResourceLattice L] (δ : CostParams L) (n : ℕ) :
    𝟙_ (L ⥤ Type u) ⟶ gSemPresheaf δ .nat where
  app r := ↾fun _ =>
    ⟨(.natLit n, ⊥), .natLit n, bot_le, (gSemVal_nat δ r (.natLit n)).mpr ⟨.natLit n, n, rfl⟩⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext rfl

/-- Literal-preserving functor morphism from `gSemPresheaf δ` into `M : RBCatModel L C`. -/
structure GSemPresheafModelMorphism (L : Type u) [ResourceLattice L] (δ : CostParams L)
    {C : Type v} [Category.{w₀} C] [CartesianMonoidalCategory C] (M : RBCatModel L C) where
  /-- Underlying functor. -/ F : (L ⥤ Type u) ⥤ C
  /-- Terminal iso. -/ unitIso : 𝟙_ C ≅ F.obj (𝟙_ (L ⥤ Type u))
  /-- Bool iso. -/ boolIso : F.obj (gSemPresheaf δ .bool) ≅ M.valObj .bool
  /-- Nat iso. -/ natIso : F.obj (gSemPresheaf δ .nat) ≅ M.valObj .nat
  /-- `tt` law. -/ map_tt : unitIso.hom ≫ F.map (gSemPresheafTT L δ) ≫ boolIso.hom = M.1.ttMor
  /-- `ff` law. -/ map_ff : unitIso.hom ≫ F.map (gSemPresheafFF L δ) ≫ boolIso.hom = M.1.ffMor
  /-- `natLit` law. -/
  map_natLit : ∀ n : ℕ,
    unitIso.hom ≫ F.map (gSemPresheafNatLit L δ n) ≫ natIso.hom = M.1.natLitMor n

/-- Positive non-vacuity check: evaluation at stage `⊥ : L` gives a valid
`GSemPresheafModelMorphism L δ (setRBModel L)`. -/
def gSemPresheafModelMorphism_eval_set (L : Type u) [ResourceLattice L] (δ : CostParams L) :
    GSemPresheafModelMorphism L δ (setRBModel L) where
  F := (evaluation L (Type u)).obj ⊥; unitIso := Iso.refl _
  boolIso :=
    { hom := ↾fun x => match x.1.1 with | .tt => ⟨true⟩ | _ => ⟨false⟩
      inv := ↾fun b => if b.down then
        ⟨(.tt, ⊥), .tt, le_rfl, (gSemVal_bool δ ⊥ .tt).mpr ⟨.tt, Or.inl rfl⟩⟩
        else ⟨(.ff, ⊥), .ff, le_rfl, (gSemVal_bool δ ⊥ .ff).mpr ⟨.ff, Or.inr rfl⟩⟩
      hom_inv_id := ConcreteCategory.hom_ext _ _ fun ⟨⟨v, b⟩, _, hle, hsem⟩ => Subtype.ext (by
        have hx := (gSemPresheaf_bool_iff δ (v, b)).mp ⟨‹_›, hle, hsem⟩
        rcases hx.1 with rfl | rfl <;> exact Prod.ext rfl (le_bot_iff.mp hx.2).symm)
      inv_hom_id := ConcreteCategory.hom_ext _ _ fun ⟨b⟩ => by cases b <;> rfl }
  natIso :=
    { hom := ↾fun x => match x.1.1 with | .natLit n => ⟨n⟩ | _ => ⟨0⟩
      inv := ↾fun n => ⟨(.natLit n.down, ⊥), .natLit n.down, le_rfl,
        (gSemVal_nat δ ⊥ (.natLit n.down)).mpr ⟨.natLit n.down, n.down, rfl⟩⟩
      hom_inv_id := ConcreteCategory.hom_ext _ _ fun ⟨⟨v, b⟩, _, hle, hsem⟩ => Subtype.ext (by
        have hx := (gSemPresheaf_nat_iff δ (v, b)).mp ⟨‹_›, hle, hsem⟩
        rcases hx.1 with ⟨n, rfl⟩; exact Prod.ext rfl (le_bot_iff.mp hx.2).symm)
      inv_hom_id := ConcreteCategory.hom_ext _ _ fun ⟨_⟩ => rfl }
  map_tt := rfl; map_ff := rfl; map_natLit _ := rfl

private def isZeroGSem : gSemPresheaf timeCostParams .nat ⟶ gSemPresheaf timeCostParams .bool where
  app r := ↾fun x =>
    ⟨(if x.1.1 = .natLit 0 then .tt else .ff, x.1.2), by split_ifs <;> [exact .tt; exact .ff],
      x.2.2.1, by split_ifs <;> [exact (gSemVal_bool timeCostParams r .tt).mpr ⟨.tt, Or.inl rfl⟩;
        exact (gSemVal_bool timeCostParams r .ff).mpr ⟨.ff, Or.inr rfl⟩]⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext rfl

/-- Counterexample showing `gSemPresheaf timeCostParams` in `ℕ ⥤ Type 0` is not initial:
there is no `GSemPresheafModelMorphism` into `parityNatRBModel`. -/
theorem counterexample_gSemPresheaf_not_initial :
    IsEmpty (GSemPresheafModelMorphism ℕ timeCostParams parityNatRBModel) := by
  refine ⟨fun φ => ?_⟩
  let f := φ.natIso.inv ≫ φ.F.map isZeroGSem ≫ φ.boolIso.hom
  have htt : gSemPresheafNatLit ℕ timeCostParams 0 ≫ isZeroGSem =
      gSemPresheafTT ℕ timeCostParams :=
    NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext rfl)
  have hff : gSemPresheafNatLit ℕ timeCostParams 2 ≫ isZeroGSem =
      gSemPresheafFF ℕ timeCostParams :=
    NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext rfl)
  have h0 : parityNatRBModel.1.natLitMor 0 ≫ f = parityNatRBModel.1.ttMor := by
    rw [← φ.map_natLit 0]; simp only [f, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (φ.F.map _), ← φ.F.map_comp, htt]; exact φ.map_tt
  have h2 : parityNatRBModel.1.natLitMor 2 ≫ f = parityNatRBModel.1.ffMor := by
    rw [← φ.map_natLit 2]; simp only [f, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (φ.F.map _), ← φ.F.map_comp, hff]; exact φ.map_ff
  exact parityNatRBModel_consistent.1
    (h0.symm.trans ((congrArg (· ≫ f) parityNatRBModel_consistent.2.2).trans h2))

end PresheafNonInitiality

section SyntacticCloneInitiality

/-- Abstract clone algebra signature for the graded-arrow calculus over `(L, δ)`. -/
structure RBCloneStruct (L : Type u₀) [ResourceLattice L] (δ : CostParams L) :
    Type (max u₀ (w₀ + 1)) where
  /-- Element carrier. -/ hom : List (GTy L) → GTy L → Type w₀
  /-- Cost bound predicate. -/ HasCostBound : ∀ {Γ : List (GTy L)} {A : GTy L}, hom Γ A → L → Prop
  /-- Variable op. -/ varOp : ∀ {Γ : List (GTy L)} {x : ℕ} {A : GTy L}, Γ[x]? = some A → hom Γ A
  /-- True op. -/ ttOp : ∀ {Γ : List (GTy L)}, hom Γ .bool
  /-- False op. -/ ffOp : ∀ {Γ : List (GTy L)}, hom Γ .bool
  /-- Literal op. -/ natLitOp : ∀ {Γ : List (GTy L)}, ℕ → hom Γ .nat
  /-- Lambda op. -/
  lamOp : ∀ {Γ : List (GTy L)} {c : L} {A B : GTy L} (m : hom (A :: Γ) B),
    HasCostBound m c → hom Γ (.arr c A B)
  /-- App op. -/
  appOp : ∀ {Γ : List (GTy L)} {c : L} {A B : GTy L}, hom Γ (.arr c A B) → hom Γ A → hom Γ B
  /-- Pair op. -/
  pairOp : ∀ {Γ : List (GTy L)} {A B : GTy L}, hom Γ A → hom Γ B → hom Γ (.prod A B)
  /-- First proj op. -/ fstOp : ∀ {Γ : List (GTy L)} {A B : GTy L}, hom Γ (.prod A B) → hom Γ A
  /-- Second proj op. -/ sndOp : ∀ {Γ : List (GTy L)} {A B : GTy L}, hom Γ (.prod A B) → hom Γ B
  /-- Conditional op. -/
  iteOp : ∀ {Γ : List (GTy L)} {A : GTy L}, hom Γ .bool → hom Γ A → hom Γ A → hom Γ A
  /-- Box intro op. -/
  boxOp : ∀ {Γ : List (GTy L)} {s : L} {A : GTy L} (m : hom Γ A),
    HasCostBound m s → hom Γ (.box s A)
  /-- Box elim op. -/ unboxOp : ∀ {Γ : List (GTy L)} {s : L} {A : GTy L}, hom Γ (.box s A) → hom Γ A
  /-- Box mono op. -/
  monotoneOp : ∀ {Γ : List (GTy L)} {s₁ s₂ : L} {A : GTy L},
    s₁ ≤ s₂ → hom Γ (.box s₁ A) → hom Γ (.box s₂ A)
  /-- Arrow mono op. -/
  arrMonoOp : ∀ {Γ : List (GTy L)} {c₁ c₂ : L} {A B : GTy L},
    c₁ ≤ c₂ → hom Γ (.arr c₁ A B) → hom Γ (.arr c₂ A B)

/-- Relational interpretation specification `RBCloneRel S Γ b t A m` in `S : RBCloneStruct L δ`. -/
inductive RBCloneRel {L : Type u₀} [ResourceLattice L] {δ : CostParams L}
    (S : RBCloneStruct.{u₀, w₀} L δ) :
    ∀ (Γ : List (GTy L)), L → GTerm L → ∀ (A : GTy L), S.hom Γ A → Prop where
  /-- `.var` rule. -/
  | var {Γ x A} (hget : Γ[x]? = some A) : RBCloneRel S Γ ⊥ (.var x) A (S.varOp hget)
  /-- `.tt` rule. -/ | tt {Γ} : RBCloneRel S Γ ⊥ .tt .bool S.ttOp
  /-- `.ff` rule. -/ | ff {Γ} : RBCloneRel S Γ ⊥ .ff .bool S.ffOp
  /-- `.natLit` rule. -/ | natLit {Γ} (n : ℕ) : RBCloneRel S Γ ⊥ (.natLit n) .nat (S.natLitOp n)
  /-- `.lam` rule. -/
  | lam {Γ b c A B body} {m : S.hom (A :: Γ) B} (hm : RBCloneRel S (A :: Γ) b body B m)
      (hbc : b ≤ c) (hh : S.HasCostBound m c) :
      RBCloneRel S Γ ⊥ (.lam A body) (.arr c A B) (S.lamOp m hh)
  /-- `.app` rule. -/
  | app {Γ bf ba c f a A B} {mf : S.hom Γ (.arr c A B)} {ma : S.hom Γ A} :
      RBCloneRel S Γ bf f (.arr c A B) mf → RBCloneRel S Γ ba a A ma →
      RBCloneRel S Γ (bf + ba + c + δ.appCost) (.app f a) B (S.appOp mf ma)
  /-- `.pair` rule. -/
  | pair {Γ ba bb a b A B} {ma : S.hom Γ A} {mb : S.hom Γ B} :
      RBCloneRel S Γ ba a A ma → RBCloneRel S Γ bb b B mb →
      RBCloneRel S Γ (ba + bb) (.pair a b) (.prod A B) (S.pairOp ma mb)
  /-- `.fst` rule. -/
  | fst {Γ b t A B} {mt : S.hom Γ (.prod A B)} : RBCloneRel S Γ b t (.prod A B) mt →
      RBCloneRel S Γ (b + δ.projCost) (.fst t) A (S.fstOp mt)
  /-- `.snd` rule. -/
  | snd {Γ b t A B} {mt : S.hom Γ (.prod A B)} : RBCloneRel S Γ b t (.prod A B) mt →
      RBCloneRel S Γ (b + δ.projCost) (.snd t) B (S.sndOp mt)
  /-- `.ite` rule. -/
  | ite {Γ bc bt bf cond thn els A} {mc : S.hom Γ .bool} {mt mf : S.hom Γ A} :
      RBCloneRel S Γ bc cond .bool mc → RBCloneRel S Γ bt thn A mt →
      RBCloneRel S Γ bf els A mf →
      RBCloneRel S Γ (bc + (bt ⊔ bf) + δ.ifCost) (.ite cond thn els) A (S.iteOp mc mt mf)
  /-- `.box` rule. -/
  | box {Γ b s t A} {mt : S.hom Γ A} (hm : RBCloneRel S Γ b t A mt) (hbs : b ≤ s)
      (ht : S.HasCostBound mt s) : RBCloneRel S Γ b (.box s t) (.box s A) (S.boxOp mt ht)
  /-- `.unbox` rule. -/
  | unbox {Γ b s t A} {mt : S.hom Γ (.box s A)} : RBCloneRel S Γ b t (.box s A) mt →
      RBCloneRel S Γ (b + δ.unboxCost) (.unbox t) A (S.unboxOp mt)
  /-- Box mono rule. -/
  | monotone {Γ b s₁ s₂ t A} {mt : S.hom Γ (.box s₁ A)}
      (hm : RBCloneRel S Γ b t (.box s₁ A) mt) (hs : s₁ ≤ s₂) :
      RBCloneRel S Γ b t (.box s₂ A) (S.monotoneOp hs mt)
  /-- Arrow mono rule. -/
  | arrMono {Γ b c₁ c₂ t A B} {mt : S.hom Γ (.arr c₁ A B)}
      (hm : RBCloneRel S Γ b t (.arr c₁ A B) mt) (hc : c₁ ≤ c₂) :
      RBCloneRel S Γ b t (.arr c₂ A B) (S.arrMonoOp hc mt)

/-- Lawfulness predicate for a clone signature `S : RBCloneStruct L δ`. -/
structure IsLawfulRBClone {L : Type u₀} [ResourceLattice L] {δ : CostParams L}
    (S : RBCloneStruct.{u₀, w₀} L δ) : Prop where
  /-- Upward closure. -/
  cost_mono : ∀ {Γ A b₁ b₂} {m : S.hom Γ A}, b₁ ≤ b₂ → S.HasCostBound m b₁ → S.HasCostBound m b₂
  /-- `varOp` cost. -/ var_cost : ∀ {Γ x A} (hget : Γ[x]? = some A), S.HasCostBound (S.varOp hget) ⊥
  /-- `ttOp` cost. -/ tt_cost : ∀ {Γ}, S.HasCostBound (S.ttOp (Γ := Γ)) ⊥
  /-- `ffOp` cost. -/ ff_cost : ∀ {Γ}, S.HasCostBound (S.ffOp (Γ := Γ)) ⊥
  /-- `natLitOp` cost. -/ natLit_cost : ∀ {Γ} (n : ℕ), S.HasCostBound (S.natLitOp (Γ := Γ) n) ⊥
  /-- `lamOp` cost. -/
  lam_cost : ∀ {Γ c A B} (m : S.hom (A :: Γ) B) (hm : S.HasCostBound m c),
    S.HasCostBound (S.lamOp m hm) ⊥
  /-- `appOp` cost. -/
  app_cost : ∀ {Γ bf ba c A B} {mf : S.hom Γ (.arr c A B)} {ma : S.hom Γ A},
    S.HasCostBound mf bf → S.HasCostBound ma ba →
    S.HasCostBound (S.appOp mf ma) (bf + ba + c + δ.appCost)
  /-- `pairOp` cost. -/
  pair_cost : ∀ {Γ ba bb A B} {ma : S.hom Γ A} {mb : S.hom Γ B},
    S.HasCostBound ma ba → S.HasCostBound mb bb → S.HasCostBound (S.pairOp ma mb) (ba + bb)
  /-- `fstOp` cost. -/
  fst_cost : ∀ {Γ b A B} {mt : S.hom Γ (.prod A B)},
    S.HasCostBound mt b → S.HasCostBound (S.fstOp mt) (b + δ.projCost)
  /-- `sndOp` cost. -/
  snd_cost : ∀ {Γ b A B} {mt : S.hom Γ (.prod A B)},
    S.HasCostBound mt b → S.HasCostBound (S.sndOp mt) (b + δ.projCost)
  /-- `iteOp` cost. -/
  ite_cost : ∀ {Γ bc bt bf A} {mc : S.hom Γ .bool} {mt mf : S.hom Γ A},
    S.HasCostBound mc bc → S.HasCostBound mt bt → S.HasCostBound mf bf →
    S.HasCostBound (S.iteOp mc mt mf) (bc + (bt ⊔ bf) + δ.ifCost)
  /-- `boxOp` cost. -/
  box_cost : ∀ {Γ b s A} (mt : S.hom Γ A), b ≤ s → ∀ (hs : S.HasCostBound mt s),
    S.HasCostBound mt b → S.HasCostBound (S.boxOp mt hs) b
  /-- `unboxOp` cost. -/
  unbox_cost : ∀ {Γ b s A} {mt : S.hom Γ (.box s A)},
    S.HasCostBound mt b → S.HasCostBound (S.unboxOp mt) (b + δ.unboxCost)
  /-- `monotoneOp` cost. -/
  monotone_cost : ∀ {Γ b s₁ s₂ A} (hs : s₁ ≤ s₂) {mt : S.hom Γ (.box s₁ A)},
    S.HasCostBound mt b → S.HasCostBound (S.monotoneOp hs mt) b
  /-- `arrMonoOp` cost. -/
  arrMono_cost : ∀ {Γ b c₁ c₂ A B} (hc : c₁ ≤ c₂) {mt : S.hom Γ (.arr c₁ A B)},
    S.HasCostBound mt b → S.HasCostBound (S.arrMonoOp hc mt) b
  /-- Derivation coherence. -/
  rel_unique : ∀ {Γ b₁ b₂ t A} {m₁ m₂ : S.hom Γ A},
    RBCloneRel S Γ b₁ t A m₁ → RBCloneRel S Γ b₂ t A m₂ → m₁ = m₂

/-- Lawful resource-bounded clone algebra `(S, hS)`. -/
abbrev RBCloneAlgebra (L : Type u₀) [ResourceLattice L] (δ : CostParams L) :
    Type (max u₀ (w₀ + 1)) :=
  { S : RBCloneStruct.{u₀, w₀} L δ // IsLawfulRBClone S }

/-- Morphism of lawful resource-bounded clone algebras preserving `HasCostBound` and all 14 ops. -/
@[ext]
structure RBCloneHom {L : Type u₀} [ResourceLattice L] {δ : CostParams L}
    (A₁ A₂ : RBCloneAlgebra.{u₀, w₀} L δ) : Type (max u₀ w₀) where
  /-- Componentwise map. -/ map : ∀ {Γ : List (GTy L)} {A : GTy L}, A₁.1.hom Γ A → A₂.1.hom Γ A
  /-- Cost preservation. -/
  map_cost : ∀ {Γ A b} {m : A₁.1.hom Γ A}, A₁.1.HasCostBound m b → A₂.1.HasCostBound (map m) b
  /-- `varOp` law. -/
  map_var : ∀ {Γ x A} (hget : Γ[x]? = some A), map (A₁.1.varOp hget) = A₂.1.varOp hget
  /-- `ttOp` law. -/ map_tt : ∀ {Γ}, map (A₁.1.ttOp (Γ := Γ)) = A₂.1.ttOp
  /-- `ffOp` law. -/ map_ff : ∀ {Γ}, map (A₁.1.ffOp (Γ := Γ)) = A₂.1.ffOp
  /-- `natLitOp` law. -/
  map_natLit : ∀ {Γ} (n : ℕ), map (A₁.1.natLitOp (Γ := Γ) n) = A₂.1.natLitOp n
  /-- `lamOp` law. -/
  map_lam : ∀ {Γ c A B} (m : A₁.1.hom (A :: Γ) B) (hm : A₁.1.HasCostBound m c),
    map (A₁.1.lamOp m hm) = A₂.1.lamOp (map m) (map_cost hm)
  /-- `appOp` law. -/
  map_app : ∀ {Γ c A B} (mf : A₁.1.hom Γ (.arr c A B)) (ma : A₁.1.hom Γ A),
    map (A₁.1.appOp mf ma) = A₂.1.appOp (map mf) (map ma)
  /-- `pairOp` law. -/
  map_pair : ∀ {Γ A B} (ma : A₁.1.hom Γ A) (mb : A₁.1.hom Γ B),
    map (A₁.1.pairOp ma mb) = A₂.1.pairOp (map ma) (map mb)
  /-- `fstOp` law. -/
  map_fst : ∀ {Γ A B} (mt : A₁.1.hom Γ (.prod A B)), map (A₁.1.fstOp mt) = A₂.1.fstOp (map mt)
  /-- `sndOp` law. -/
  map_snd : ∀ {Γ A B} (mt : A₁.1.hom Γ (.prod A B)), map (A₁.1.sndOp mt) = A₂.1.sndOp (map mt)
  /-- `iteOp` law. -/
  map_ite : ∀ {Γ A} (mc : A₁.1.hom Γ .bool) (mt mf : A₁.1.hom Γ A),
    map (A₁.1.iteOp mc mt mf) = A₂.1.iteOp (map mc) (map mt) (map mf)
  /-- `boxOp` law. -/
  map_box : ∀ {Γ s A} (mt : A₁.1.hom Γ A) (hs : A₁.1.HasCostBound mt s),
    map (A₁.1.boxOp mt hs) = A₂.1.boxOp (map mt) (map_cost hs)
  /-- `unboxOp` law. -/
  map_unbox : ∀ {Γ s A} (mt : A₁.1.hom Γ (.box s A)), map (A₁.1.unboxOp mt) = A₂.1.unboxOp (map mt)
  /-- `monotoneOp` law. -/
  map_monotone : ∀ {Γ s₁ s₂ A} (hs : s₁ ≤ s₂) (mt : A₁.1.hom Γ (.box s₁ A)),
    map (A₁.1.monotoneOp hs mt) = A₂.1.monotoneOp hs (map mt)
  /-- `arrMonoOp` law. -/
  map_arrMono : ∀ {Γ c₁ c₂ A B} (hc : c₁ ≤ c₂) (mt : A₁.1.hom Γ (.arr c₁ A B)),
    map (A₁.1.arrMonoOp hc mt) = A₂.1.arrMonoOp hc (map mt)

/-- Category instance on lawful resource-bounded clone algebras `RBCloneAlgebra.{u₀, w₀} L δ`. -/
scoped instance instCategoryRBCloneAlgebra {L : Type u₀} [ResourceLattice L] {δ : CostParams L} :
    Category (RBCloneAlgebra.{u₀, w₀} L δ) where
  Hom := RBCloneHom
  id _ :=
    { map := fun m => m, map_cost := id, map_var := fun _ => rfl, map_tt := rfl, map_ff := rfl,
      map_natLit := fun _ => rfl, map_lam := fun _ _ => rfl, map_app := fun _ _ => rfl,
      map_pair := fun _ _ => rfl, map_fst := fun _ => rfl, map_snd := fun _ => rfl,
      map_ite := fun _ _ _ => rfl, map_box := fun _ _ => rfl, map_unbox := fun _ => rfl,
      map_monotone := fun _ _ => rfl, map_arrMono := fun _ _ => rfl }
  comp f g :=
    { map := fun m => g.map (f.map m), map_cost := fun hm => g.map_cost (f.map_cost hm),
      map_var := fun h => by rw [f.map_var h, g.map_var h],
      map_tt := by intro Γ; rw [f.map_tt, g.map_tt],
      map_ff := by intro Γ; rw [f.map_ff, g.map_ff],
      map_natLit := by intro Γ n; rw [f.map_natLit n, g.map_natLit n],
      map_lam := fun m hm => by rw [f.map_lam m hm, g.map_lam],
      map_app := fun mf ma => by rw [f.map_app, g.map_app],
      map_pair := fun ma mb => by rw [f.map_pair, g.map_pair],
      map_fst := fun mt => by rw [f.map_fst, g.map_fst],
      map_snd := fun mt => by rw [f.map_snd, g.map_snd],
      map_ite := fun mc mt mf => by rw [f.map_ite, g.map_ite],
      map_box := fun mt hs => by rw [f.map_box mt hs, g.map_box],
      map_unbox := fun mt => by rw [f.map_unbox, g.map_unbox],
      map_monotone := fun hs mt => by rw [f.map_monotone, g.map_monotone],
      map_arrMono := fun hc mt => by rw [f.map_arrMono, g.map_arrMono] }
  id_comp _ := rfl; comp_id _ := rfl; assoc _ _ _ := rfl

private theorem rbCloneAlgebra_rel_exists {L : Type u₀} [ResourceLattice L] {δ : CostParams L}
    (A : RBCloneAlgebra.{u₀, w₀} L δ) {Γ r b t T} (ht : GHasType δ Γ r b t T) :
    ∃ m : A.1.hom Γ T, RBCloneRel A.1 Γ b t T m ∧ A.1.HasCostBound m b := by
  induction ht with
  | var h => exact ⟨_, .var h, A.2.var_cost h⟩
  | tt => exact ⟨_, .tt, A.2.tt_cost⟩ | ff => exact ⟨_, .ff, A.2.ff_cost⟩
  | natLit n => exact ⟨_, .natLit n, A.2.natLit_cost n⟩
  | lam _ hbc ih =>
    rcases ih with ⟨m, hm, hc⟩; exact ⟨_, .lam hm hbc (A.2.cost_mono hbc hc), A.2.lam_cost m _⟩
  | app _ _ ihf iha =>
    rcases ihf with ⟨_, hmf, hcf⟩; rcases iha with ⟨_, hma, hca⟩
    exact ⟨_, .app hmf hma, A.2.app_cost hcf hca⟩
  | pair _ _ iha ihb =>
    rcases iha with ⟨_, hma, hca⟩; rcases ihb with ⟨_, hmb, hcb⟩
    exact ⟨_, .pair hma hmb, A.2.pair_cost hca hcb⟩
  | fst _ ih => rcases ih with ⟨_, hmt, hct⟩; exact ⟨_, .fst hmt, A.2.fst_cost hct⟩
  | snd _ ih => rcases ih with ⟨_, hmt, hct⟩; exact ⟨_, .snd hmt, A.2.snd_cost hct⟩
  | ite _ _ _ ihc iht ihf =>
    rcases ihc with ⟨_, hmc, hcc⟩; rcases iht with ⟨_, hmt, hct⟩; rcases ihf with ⟨_, hmf, hcf⟩
    exact ⟨_, .ite hmc hmt hmf, A.2.ite_cost hcc hct hcf⟩
  | box _ hbs ih =>
    rcases ih with ⟨mt, hmt, hct⟩
    exact ⟨_, .box hmt hbs (A.2.cost_mono hbs hct), A.2.box_cost mt hbs _ hct⟩
  | unbox _ ih => rcases ih with ⟨_, hmt, hct⟩; exact ⟨_, .unbox hmt, A.2.unbox_cost hct⟩
  | monotone _ hs ih =>
    rcases ih with ⟨_, hmt, hct⟩; exact ⟨_, .monotone hmt hs, A.2.monotone_cost hs hct⟩
  | arrMono _ hc ih =>
    rcases ih with ⟨_, hmt, hct⟩; exact ⟨_, .arrMono hmt hc, A.2.arrMono_cost hc hct⟩

private theorem rbCloneHom_preserves_rel {L : Type u₀} [ResourceLattice L] {δ : CostParams L}
    {A₁ A₂ : RBCloneAlgebra.{u₀, w₀} L δ} (Φ : A₁ ⟶ A₂)
    {Γ b t T} {m : A₁.1.hom Γ T} (hm : RBCloneRel A₁.1 Γ b t T m) :
    RBCloneRel A₂.1 Γ b t T (Φ.map m) := by
  induction hm with
  | var h => rw [Φ.map_var h]; exact .var h | tt => rw [Φ.map_tt]; exact .tt
  | ff => rw [Φ.map_ff]; exact .ff | natLit n => rw [Φ.map_natLit n]; exact .natLit n
  | lam _ hbc hh ih => rw [Φ.map_lam]; exact .lam ih hbc (Φ.map_cost hh)
  | app _ _ ihf iha => rw [Φ.map_app]; exact .app ihf iha
  | pair _ _ iha ihb => rw [Φ.map_pair]; exact .pair iha ihb
  | fst _ ih => rw [Φ.map_fst]; exact .fst ih | snd _ ih => rw [Φ.map_snd]; exact .snd ih
  | ite _ _ _ ihc iht ihf => rw [Φ.map_ite]; exact .ite ihc iht ihf
  | box _ hbs ht ih => rw [Φ.map_box]; exact .box ih hbs (Φ.map_cost ht)
  | unbox _ ih => rw [Φ.map_unbox]; exact .unbox ih
  | monotone _ hs ih => rw [Φ.map_monotone]; exact .monotone ih hs
  | arrMono _ hc ih => rw [Φ.map_arrMono]; exact .arrMono ih hc

/-- Syntactic clone signature `synRBStruct L δ` whose elements are well-typed terms in `GTerm L`. -/
abbrev synRBStruct (L : Type u₀) [ResourceLattice L] (δ : CostParams L) :
    RBCloneStruct.{u₀, u₀} L δ where
  hom Γ A := { t : GTerm L // ∃ r b : L, GHasType δ Γ r b t A }
  HasCostBound {Γ A} x b := ∃ r b₀ : L, b₀ ≤ b ∧ GHasType δ Γ r b₀ x.1 A
  varOp hget := ⟨.var _, ⊥, ⊥, .var hget⟩
  ttOp := ⟨.tt, ⊥, ⊥, .tt⟩; ffOp := ⟨.ff, ⊥, ⊥, .ff⟩; natLitOp n := ⟨.natLit n, ⊥, ⊥, .natLit n⟩
  lamOp m hm :=
    ⟨.lam _ m.1, _, ⊥, .lam hm.choose_spec.choose_spec.2 hm.choose_spec.choose_spec.1⟩
  appOp mf ma := ⟨.app mf.1 ma.1, ⊥, _,
    .app (gHasType_rebudget mf.2.choose_spec.choose_spec)
      (gHasType_rebudget ma.2.choose_spec.choose_spec)⟩
  pairOp ma mb := ⟨.pair ma.1 mb.1, ⊥, _,
    .pair (gHasType_rebudget ma.2.choose_spec.choose_spec)
      (gHasType_rebudget mb.2.choose_spec.choose_spec)⟩
  fstOp mt := ⟨.fst mt.1, _, _, .fst mt.2.choose_spec.choose_spec⟩
  sndOp mt := ⟨.snd mt.1, _, _, .snd mt.2.choose_spec.choose_spec⟩
  iteOp mc mt mf := ⟨.ite mc.1 mt.1 mf.1, ⊥, _,
    .ite (gHasType_rebudget mc.2.choose_spec.choose_spec)
      (gHasType_rebudget mt.2.choose_spec.choose_spec)
      (gHasType_rebudget mf.2.choose_spec.choose_spec)⟩
  boxOp mt hs :=
    ⟨.box _ mt.1, _, _, .box hs.choose_spec.choose_spec.2 hs.choose_spec.choose_spec.1⟩
  unboxOp mt := ⟨.unbox mt.1, _, _, .unbox mt.2.choose_spec.choose_spec⟩
  monotoneOp hs mt := ⟨mt.1, _, _, .monotone mt.2.choose_spec.choose_spec hs⟩
  arrMonoOp hc mt := ⟨mt.1, _, _, .arrMono mt.2.choose_spec.choose_spec hc⟩

private theorem synRBStruct_rel_val {L : Type u₀} [ResourceLattice L] {δ : CostParams L}
    {Γ b t A} {m : (synRBStruct L δ).hom Γ A} (hm : RBCloneRel (synRBStruct L δ) Γ b t A m) :
    m.1 = t := by induction hm <;> simp_all

/-- Lawfulness of `synRBStruct L δ`. -/
theorem synRBStruct_lawful (L : Type u₀) [ResourceLattice L] (δ : CostParams L) :
    IsLawfulRBClone (synRBStruct L δ) where
  cost_mono hle := fun ⟨r, b₀, hb, ht⟩ => ⟨r, b₀, hb.trans hle, ht⟩
  var_cost h := ⟨⊥, ⊥, le_rfl, .var h⟩
  tt_cost := ⟨⊥, ⊥, le_rfl, .tt⟩; ff_cost := ⟨⊥, ⊥, le_rfl, .ff⟩
  natLit_cost n := ⟨⊥, ⊥, le_rfl, .natLit n⟩
  lam_cost _ hm := ⟨_, ⊥, le_rfl, .lam hm.choose_spec.choose_spec.2 hm.choose_spec.choose_spec.1⟩
  app_cost := by
    rintro _ _ _ _ _ _ _ _ ⟨rf, bf, hbf, htf⟩ ⟨ra, ba, hba, hta⟩
    exact ⟨rf ⊔ ra, bf + ba + _ + δ.appCost,
      add_le_add_of_resourceLattice (add_le_add_of_resourceLattice
        (add_le_add_of_resourceLattice hbf hba) le_rfl) le_rfl,
      .app (gHasType_rebudget htf) (gHasType_rebudget hta)⟩
  pair_cost := by
    rintro _ _ _ _ _ _ _ ⟨ra, ba, hba, hta⟩ ⟨rb, bb, hbb, htb⟩
    exact ⟨ra ⊔ rb, ba + bb, add_le_add_of_resourceLattice hba hbb,
      .pair (gHasType_rebudget hta) (gHasType_rebudget htb)⟩
  fst_cost := by
    rintro _ _ _ _ _ ⟨r, b₀, hb, ht⟩
    exact ⟨r, b₀ + δ.projCost, add_le_add_of_resourceLattice hb le_rfl, .fst ht⟩
  snd_cost := by
    rintro _ _ _ _ _ ⟨r, b₀, hb, ht⟩
    exact ⟨r, b₀ + δ.projCost, add_le_add_of_resourceLattice hb le_rfl, .snd ht⟩
  ite_cost := by
    rintro _ _ _ _ _ _ _ _ ⟨rc, bc, hbc, htc⟩ ⟨rt, bt, hbt, htt⟩ ⟨rf, bf, hbf, htf⟩
    exact ⟨rc ⊔ rt ⊔ rf, bc + (bt ⊔ bf) + δ.ifCost, add_le_add_of_resourceLattice
      (add_le_add_of_resourceLattice hbc
        (sup_le (hbt.trans le_sup_left) (hbf.trans le_sup_right))) le_rfl,
      .ite (gHasType_rebudget htc) (gHasType_rebudget htt) (gHasType_rebudget htf)⟩
  box_cost := by
    rintro _ _ _ _ _ hbs _ ⟨rb, b₀, hb₀, htb⟩; exact ⟨rb, b₀, hb₀, .box htb (hb₀.trans hbs)⟩
  unbox_cost := by
    rintro _ _ _ _ _ ⟨r, b₀, hb, ht⟩
    exact ⟨r, b₀ + δ.unboxCost, add_le_add_of_resourceLattice hb le_rfl, .unbox ht⟩
  monotone_cost := by rintro _ _ _ _ _ hs _ ⟨r, b₀, hb, ht⟩; exact ⟨r, b₀, hb, .monotone ht hs⟩
  arrMono_cost := by rintro _ _ _ _ _ _ hc _ ⟨r, b₀, hb, ht⟩; exact ⟨r, b₀, hb, .arrMono ht hc⟩
  rel_unique h₁ h₂ := Subtype.ext ((synRBStruct_rel_val h₁).trans (synRBStruct_rel_val h₂).symm)

/-- Syntactic clone algebra `synRBAlgebra L δ` of well-typed graded terms. -/
abbrev synRBAlgebra (L : Type u₀) [ResourceLattice L] (δ : CostParams L) :
    RBCloneAlgebra.{u₀, u₀} L δ :=
  ⟨synRBStruct L δ, synRBStruct_lawful L δ⟩

/-- Universe-lifting wrapper `uliftRBCloneStruct` on clone signatures. -/
abbrev uliftRBCloneStruct {L : Type u₀} [ResourceLattice L] {δ : CostParams L}
    (S : RBCloneStruct.{u₀, w₀} L δ) : RBCloneStruct.{u₀, max w₀ w₁} L δ where
  hom Γ A := ULift.{w₁} (S.hom Γ A); HasCostBound m b := S.HasCostBound m.down b
  varOp h := ⟨S.varOp h⟩; ttOp := ⟨S.ttOp⟩; ffOp := ⟨S.ffOp⟩; natLitOp n := ⟨S.natLitOp n⟩
  lamOp m hm := ⟨S.lamOp m.down hm⟩; appOp mf ma := ⟨S.appOp mf.down ma.down⟩
  pairOp ma mb := ⟨S.pairOp ma.down mb.down⟩; fstOp mt := ⟨S.fstOp mt.down⟩
  sndOp mt := ⟨S.sndOp mt.down⟩; iteOp mc mt mf := ⟨S.iteOp mc.down mt.down mf.down⟩
  boxOp mt hs := ⟨S.boxOp mt.down hs⟩; unboxOp mt := ⟨S.unboxOp mt.down⟩
  monotoneOp hs mt := ⟨S.monotoneOp hs mt.down⟩; arrMonoOp hc mt := ⟨S.arrMonoOp hc mt.down⟩

private theorem uliftRBCloneRel_iff {L : Type u₀} [ResourceLattice L]
    {δ : CostParams L} {S : RBCloneStruct.{u₀, w₀} L δ} {Γ b t A}
    {m : (uliftRBCloneStruct.{u₀, w₀, w₁} S).hom Γ A} :
    RBCloneRel (uliftRBCloneStruct.{u₀, w₀, w₁} S) Γ b t A m ↔ RBCloneRel S Γ b t A m.down := by
  constructor
  · intro h; exact RBCloneRel.rec
      (motive := fun Γ b t A (m : (uliftRBCloneStruct.{u₀, w₀, w₁} S).hom Γ A) _ =>
        RBCloneRel S Γ b t A m.down)
      (fun h => .var h) .tt .ff (fun n => .natLit n) (fun _ hbc hh ih => .lam ih hbc hh)
      (fun _ _ ihf iha => .app ihf iha) (fun _ _ iha ihb => .pair iha ihb)
      (fun _ ih => .fst ih) (fun _ ih => .snd ih) (fun _ _ _ ihc iht ihf => .ite ihc iht ihf)
      (fun _ hbs ht ih => .box ih hbs ht) (fun _ ih => .unbox ih)
      (fun _ hs ih => .monotone ih hs) (fun _ hc ih => .arrMono ih hc) h
  · intro h; rcases m with ⟨m⟩; dsimp only at h
    exact RBCloneRel.rec
      (motive := fun Γ b t A (m : S.hom Γ A) _ =>
        RBCloneRel (uliftRBCloneStruct.{u₀, w₀, w₁} S) Γ b t A ⟨m⟩)
      (fun h => .var h) .tt .ff (fun n => .natLit n) (fun _ hbc hh ih => .lam ih hbc hh)
      (fun _ _ ihf iha => .app ihf iha) (fun _ _ iha ihb => .pair iha ihb)
      (fun _ ih => .fst ih) (fun _ ih => .snd ih) (fun _ _ _ ihc iht ihf => .ite ihc iht ihf)
      (fun _ hbs ht ih => .box ih hbs ht) (fun _ ih => .unbox ih)
      (fun _ hs ih => .monotone ih hs) (fun _ hc ih => .arrMono ih hc) h

/-- Lawfulness preservation under `uliftRBCloneStruct`. -/
theorem uliftRBCloneStruct_lawful {L : Type u₀} [ResourceLattice L]
    {δ : CostParams L} (A : RBCloneAlgebra.{u₀, w₀} L δ) :
    IsLawfulRBClone (uliftRBCloneStruct.{u₀, w₀, w₁} A.1) where
  cost_mono h := A.2.cost_mono h; var_cost h := A.2.var_cost h
  tt_cost := A.2.tt_cost; ff_cost := A.2.ff_cost; natLit_cost n := A.2.natLit_cost n
  lam_cost m hm := A.2.lam_cost m.down hm; app_cost hf ha := A.2.app_cost hf ha
  pair_cost ha hb := A.2.pair_cost ha hb; fst_cost ht := A.2.fst_cost ht
  snd_cost ht := A.2.snd_cost ht; ite_cost hc ht hf := A.2.ite_cost hc ht hf
  box_cost mt hbs hs hb := A.2.box_cost mt.down hbs hs hb; unbox_cost ht := A.2.unbox_cost ht
  monotone_cost := by intro _ _ _ _ _ hs _ ht; exact A.2.monotone_cost hs ht
  arrMono_cost := by intro _ _ _ _ _ _ hc _ ht; exact A.2.arrMono_cost hc ht
  rel_unique h₁ h₂ :=
    ULift.ext (A.2.rel_unique (uliftRBCloneRel_iff.mp h₁) (uliftRBCloneRel_iff.mp h₂))

/-- Universe-lifted syntactic clone algebra `synRBAlgebraULift.{u₀, w₀} L δ`. -/
abbrev synRBAlgebraULift (L : Type u₀) [ResourceLattice L] (δ : CostParams L) :
    RBCloneAlgebra.{u₀, max u₀ w₀} L δ :=
  ⟨uliftRBCloneStruct.{u₀, u₀, w₀} (synRBStruct L δ),
    uliftRBCloneStruct_lawful.{u₀, u₀, w₀} (synRBAlgebra L δ)⟩

/-- Clone algebra signature `RBCatModel.toCloneStruct` induced by `M : RBCatModel L C`. -/
abbrev RBCatModel.toCloneStruct {L : Type u₀} [ResourceLattice L] {δ : CostParams L}
    {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] (M : RBCatModel L C) :
    RBCloneStruct.{u₀, v} L δ where
  hom Γ A := M.ctxObj Γ ⟶ M.valObj A ⊗ M.1.resObj
  HasCostBound {Γ A} m b :=
    InternalLe M.1 (m ≫ M.costMor A) (toUnit (M.ctxObj Γ) ≫ M.1.constRes b)
  varOp {Γ _ _} hget := lift (M.ctxProj _ _ _ hget) (toUnit (M.ctxObj Γ) ≫ M.1.botMor)
  ttOp {Γ} := lift (toUnit (M.ctxObj Γ) ≫ M.1.ttMor) (toUnit _ ≫ M.1.botMor)
  ffOp {Γ} := lift (toUnit (M.ctxObj Γ) ≫ M.1.ffMor) (toUnit _ ≫ M.1.botMor)
  natLitOp {Γ} n := lift (toUnit (M.ctxObj Γ) ≫ M.1.natLitMor n) (toUnit _ ≫ M.1.botMor)
  lamOp {Γ c A B} m hm := lift (M.1.curry c A B (M.ctxObj Γ) m hm) (toUnit _ ≫ M.1.botMor)
  appOp mf ma := rbAppMor M δ _ _ _ mf ma
  pairOp ma mb :=
    lift (lift (ma ≫ fst _ _) (mb ≫ fst _ _)) (M.1.addM (ma ≫ snd _ _) (mb ≫ snd _ _))
  fstOp mt :=
    lift (mt ≫ fst _ _ ≫ fst _ _) (M.1.addM (mt ≫ snd _ _) (toUnit _ ≫ M.1.constRes δ.projCost))
  sndOp mt :=
    lift (mt ≫ fst _ _ ≫ snd _ _) (M.1.addM (mt ≫ snd _ _) (toUnit _ ≫ M.1.constRes δ.projCost))
  iteOp mc mt mf := rbIteMor M δ _ mc mt mf
  boxOp {Γ s A} mt ht := lift (M.1.boxIntro s A (M.ctxObj Γ) mt ht) (mt ≫ snd _ _)
  unboxOp {_ s A} mt :=
    lift (mt ≫ fst _ _ ≫ M.1.boxCounit s A)
      (M.1.addM (mt ≫ snd _ _) (toUnit _ ≫ M.1.constRes δ.unboxCost))
  monotoneOp hs mt := mt ≫ (M.1.boxMono _ hs ⊗ₘ 𝟙 M.1.resObj)
  arrMonoOp hc mt := mt ≫ (M.1.arrMono _ _ hc ⊗ₘ 𝟙 M.1.resObj)

/-- Equivalence between `RBCloneRel (M.toCloneStruct (δ := δ))` and `RBInterpRel M δ`. -/
theorem rbCloneRel_iff_rbInterpRel {L : Type u₀} [ResourceLattice L] {δ : CostParams L}
    {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] (M : RBCatModel L C)
    {Γ : List (GTy L)} {b : L} {t : GTerm L} {A : GTy L}
    {m : M.ctxObj Γ ⟶ M.valObj A ⊗ M.1.resObj} :
    RBCloneRel (M.toCloneStruct (δ := δ)) Γ b t A m ↔ RBInterpRel M δ Γ b t A m := by
  constructor
  · intro h; exact RBCloneRel.rec
      (motive := fun Γ b t A (m : (M.toCloneStruct (δ := δ)).hom Γ A) _ =>
        RBInterpRel M δ Γ b t A m)
      (fun h => .var h) .tt .ff (fun n => .natLit n) (fun _ hbc hh ih => .lam ih hbc hh)
      (fun _ _ ihf iha => .app ihf iha) (fun _ _ iha ihb => .pair iha ihb)
      (fun _ ih => .fst ih) (fun _ ih => .snd ih) (fun _ _ _ ihc iht ihf => .ite ihc iht ihf)
      (fun _ hbs ht ih => .box ih hbs ht) (fun _ ih => .unbox ih)
      (fun _ hs ih => .monotone ih hs) (fun _ hc ih => .arrMono ih hc) h
  · intro h; exact RBInterpRel.rec
      (motive := fun Γ b t A (m : M.ctxObj Γ ⟶ M.valObj A ⊗ M.1.resObj) _ =>
        RBCloneRel (M.toCloneStruct (δ := δ)) Γ b t A m)
      (fun h => .var h) .tt .ff (fun n => .natLit n) (fun _ hbc hh ih => .lam ih hbc hh)
      (fun _ _ ihf iha => .app ihf iha) (fun _ _ iha ihb => .pair iha ihb)
      (fun _ ih => .fst ih) (fun _ ih => .snd ih) (fun _ _ _ ihc iht ihf => .ite ihc iht ihf)
      (fun _ hbs ht ih => .box ih hbs ht) (fun _ ih => .unbox ih)
      (fun _ hs ih => .monotone ih hs) (fun _ hc ih => .arrMono ih hc) h

private theorem m_addM_eq {L : Type u₀} [ResourceLattice L]
    {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] (M : RBCatModel L C)
    {X : C} (f g : X ⟶ M.1.resObj) : M.1.addM f g = lift f g ≫ M.1.addMor := rfl

private theorem m_supM_eq {L : Type u₀} [ResourceLattice L]
    {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] (M : RBCatModel L C)
    {X : C} (f g : X ⟶ M.1.resObj) : M.1.supM f g = lift f g ≫ M.1.supMor := rfl

private theorem m_costMor_eq {L : Type u₀} [ResourceLattice L]
    {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] (M : RBCatModel L C)
    (A : GTy L) : M.costMor A = snd (M.valObj A) M.1.resObj := rfl

private theorem m_rbAppMor_cost {L : Type u₀} [ResourceLattice L] {δ : CostParams L}
    {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] (M : RBCatModel L C)
    {X : C} (c : L) (A B : GTy L) (mf : X ⟶ M.1.arrObj c A B ⊗ M.1.resObj)
    (ma : X ⟶ M.1.valObj A ⊗ M.1.resObj) :
    rbAppMor M δ c A B mf ma ≫ M.costMor B = M.1.addM (M.1.addM
      (M.1.addM (mf ≫ M.costMor (.arr c A B)) (ma ≫ M.costMor A))
      ((lift (mf ≫ fst _ _) (ma ≫ fst _ _) ≫ M.1.evalMor c A B) ≫ snd _ _))
      (toUnit X ≫ M.1.constRes δ.appCost) := lift_snd _ _

private theorem m_rbIteMor_cost {L : Type u₀} [ResourceLattice L] {δ : CostParams L}
    {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] (M : RBCatModel L C)
    {X : C} (A : GTy L) (mc : X ⟶ M.1.baseBool ⊗ M.1.resObj)
    (mt mf : X ⟶ M.1.valObj A ⊗ M.1.resObj) :
    rbIteMor M δ A mc mt mf ≫ M.costMor A = M.1.addM (M.1.addM (mc ≫ M.costMor .bool)
      ((lift (mc ≫ fst _ _) (lift mt mf) ≫ M.1.iteMor A) ≫ snd _ _))
      (toUnit X ≫ M.1.constRes δ.ifCost) := lift_snd _ _

private theorem m_constRes_add_ctx {L : Type u₀} [ResourceLattice L]
    {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    (M : RBCatModel L C) (X : C) (a b : L) :
    M.1.addM (toUnit X ≫ M.1.constRes a) (toUnit X ≫ M.1.constRes b) =
      toUnit X ≫ M.1.constRes (a + b) := by
  rw [m_addM_eq, ← comp_lift, Category.assoc]; exact congrArg (toUnit X ≫ ·) (M.2.2.1.2.1 a b)

private theorem m_bot_cost {L : Type u₀} [ResourceLattice L]
    {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    (M : RBCatModel L C) {Γ : List (GTy L)} {A : GTy L} (v : M.ctxObj Γ ⟶ M.valObj A) :
    InternalLe M.1 (lift v (toUnit (M.ctxObj Γ) ≫ M.1.botMor) ≫ M.costMor A)
      (toUnit (M.ctxObj Γ) ≫ M.1.constRes ⊥) := by
  rw [m_costMor_eq, lift_snd, M.2.2.1.1]; exact M.2.1.2.1 _

/-- Lawfulness of `M.toCloneStruct` for any `M : RBCatModel L C`. -/
theorem RBCatModel.toCloneStruct_lawful {L : Type u₀} [ResourceLattice L] {δ : CostParams L}
    {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] (M : RBCatModel L C) :
    IsLawfulRBClone (M.toCloneStruct (δ := δ)) where
  cost_mono := by
    intro Γ _ _ _ _ hle hm; dsimp only [RBCatModel.toCloneStruct] at hm ⊢
    exact M.2.1.2.2.1 hm (internalLe_precomp M.1 (toUnit (M.ctxObj Γ)) (M.2.2.1.2.2.2 hle))
  var_cost _ := m_bot_cost M _; tt_cost := m_bot_cost M _; ff_cost := m_bot_cost M _
  natLit_cost _ := m_bot_cost M _; lam_cost _ _ := m_bot_cost M _
  app_cost {Γ bf ba c A B mf ma} hf ha := by
    dsimp only [RBCatModel.toCloneStruct] at hf ha ⊢
    rw [m_rbAppMor_cost, ← m_constRes_add_ctx M _ (bf + ba + c) δ.appCost,
      ← m_constRes_add_ctx M _ (bf + ba) c, ← m_constRes_add_ctx M _ bf ba]
    refine M.2.1.2.2.2.2.1 (M.2.1.2.2.2.2.1 (M.2.1.2.2.2.2.1 hf ha) ?_) (M.2.1.2.1 _)
    have hce := internalLe_precomp M.1 (lift (mf ≫ fst _ _) (ma ≫ fst _ _)) (M.2.2.2.1.1 c A B)
    rw [← Category.assoc, ← Category.assoc] at hce
    rwa [toUnit_unique (lift _ _ ≫ toUnit _) (toUnit (M.ctxObj Γ))] at hce
  pair_cost ha hb := by
    dsimp only [RBCatModel.toCloneStruct] at ha hb ⊢
    rw [m_costMor_eq, lift_snd, ← m_constRes_add_ctx]; exact M.2.1.2.2.2.2.1 ha hb
  fst_cost ht := by
    dsimp only [RBCatModel.toCloneStruct] at ht ⊢
    rw [m_costMor_eq, lift_snd, ← m_constRes_add_ctx]; exact M.2.1.2.2.2.2.1 ht (M.2.1.2.1 _)
  snd_cost ht := by
    dsimp only [RBCatModel.toCloneStruct] at ht ⊢
    rw [m_costMor_eq, lift_snd, ← m_constRes_add_ctx]; exact M.2.1.2.2.2.2.1 ht (M.2.1.2.1 _)
  ite_cost {Γ bc bt bf A mc mt mf} hc ht hf := by
    dsimp only [RBCatModel.toCloneStruct] at hc ht hf ⊢
    rw [m_rbIteMor_cost, ← m_constRes_add_ctx M _ (bc + (bt ⊔ bf)) δ.ifCost,
      ← m_constRes_add_ctx M _ bc (bt ⊔ bf)]
    refine M.2.1.2.2.2.2.1 (M.2.1.2.2.2.2.1 hc ?_) (M.2.1.2.1 _)
    have hci := internalLe_precomp M.1 (lift (mc ≫ fst _ _) (lift mt mf)) (M.2.2.2.2.2.1 A)
    have heq : lift (mc ≫ fst _ _) (lift mt mf) ≫ snd _ _ ≫ (snd _ _ ⊗ₘ snd _ _) ≫ M.1.supMor =
        M.1.supM (mt ≫ M.costMor A) (mf ≫ M.costMor A) := by
      rw [m_supM_eq, m_costMor_eq, ← Category.assoc, ← Category.assoc, lift_snd, lift_map]
    rw [← Category.assoc] at hci; refine M.2.1.2.2.1 hci ?_
    have hsup : M.1.supM (toUnit (M.ctxObj Γ) ≫ M.1.constRes bt)
        (toUnit (M.ctxObj Γ) ≫ M.1.constRes bf) = toUnit (M.ctxObj Γ) ≫ M.1.constRes (bt ⊔ bf) := by
      rw [m_supM_eq, ← comp_lift, Category.assoc]
      exact congrArg (toUnit (M.ctxObj Γ) ≫ ·) (M.2.2.1.2.2.1 bt bf)
    rw [heq, ← hsup]
    exact M.2.1.2.2.2.2.2.2.2 (M.2.1.2.2.1 ht (M.2.1.2.2.2.2.2.1 _ _))
      (M.2.1.2.2.1 hf (M.2.1.2.2.2.2.2.2.1 _ _))
  box_cost := by
    intro _ _ _ _ _ _ _ hb; dsimp only [RBCatModel.toCloneStruct] at hb ⊢
    rw [m_costMor_eq, lift_snd]; exact hb
  unbox_cost ht := by
    dsimp only [RBCatModel.toCloneStruct] at ht ⊢
    rw [m_costMor_eq, lift_snd, ← m_constRes_add_ctx]; exact M.2.1.2.2.2.2.1 ht (M.2.1.2.1 _)
  monotone_cost := by
    intro _ _ _ _ _ _ _ ht; dsimp only [RBCatModel.toCloneStruct] at ht ⊢
    rw [m_costMor_eq, Category.assoc, tensorHom_snd, Category.comp_id]; exact ht
  arrMono_cost := by
    intro _ _ _ _ _ _ _ _ ht; dsimp only [RBCatModel.toCloneStruct] at ht ⊢
    rw [m_costMor_eq, Category.assoc, tensorHom_snd, Category.comp_id]; exact ht
  rel_unique h₁ h₂ :=
    rbInterpRel_unique M δ ((rbCloneRel_iff_rbInterpRel M).mp h₁)
      ((rbCloneRel_iff_rbInterpRel M).mp h₂)

/-- Lawful clone algebra `M.toCloneAlgebra` associated with `M : RBCatModel L C`. -/
abbrev RBCatModel.toCloneAlgebra {L : Type u₀} [ResourceLattice L] {δ : CostParams L}
    {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] (M : RBCatModel L C) :
    RBCloneAlgebra.{u₀, v} L δ :=
  ⟨M.toCloneStruct, M.toCloneStruct_lawful⟩

/-- Universe-lifted clone algebra `M.toCloneAlgebraULift` in `RBCloneAlgebra.{u₀, max u₀ v} L δ`. -/
abbrev RBCatModel.toCloneAlgebraULift {L : Type u₀} [ResourceLattice L] {δ : CostParams L}
    {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] (M : RBCatModel L C) :
    RBCloneAlgebra.{u₀, max u₀ v} L δ :=
  ⟨uliftRBCloneStruct.{u₀, v, u₀} M.toCloneStruct,
    uliftRBCloneStruct_lawful.{u₀, v, u₀} M.toCloneAlgebra⟩

private theorem synRBAlgebra_mem_rel {L : Type u₀} [ResourceLattice L] {δ : CostParams L}
    {Γ A} (x : (synRBAlgebra L δ).1.hom Γ A) :
    ∃ b, RBCloneRel (synRBAlgebra L δ).1 Γ b x.1 A x := by
  obtain ⟨m, hm, _⟩ := rbCloneAlgebra_rel_exists (synRBAlgebra L δ) x.2.choose_spec.choose_spec
  exact ⟨_, (Subtype.ext (synRBStruct_rel_val hm) : m = x) ▸ hm⟩

private noncomputable def synChoose {L : Type u₀} [ResourceLattice L] {δ : CostParams L}
    (A₂ : RBCloneAlgebra.{u₀, w₀} L δ) {Γ T} (x : (synRBStruct L δ).hom Γ T) : A₂.1.hom Γ T :=
  Classical.choose (rbCloneAlgebra_rel_exists A₂ x.2.choose_spec.choose_spec)

private theorem synChoose_rel {L : Type u₀} [ResourceLattice L] {δ : CostParams L}
    (A₂ : RBCloneAlgebra.{u₀, w₀} L δ) {Γ T} (x : (synRBStruct L δ).hom Γ T) :
    RBCloneRel A₂.1 Γ (Classical.choose x.2.choose_spec) x.1 T (synChoose A₂ x) :=
  (Classical.choose_spec (rbCloneAlgebra_rel_exists A₂ x.2.choose_spec.choose_spec)).1

private theorem synChoose_eq_of_rel {L : Type u₀} [ResourceLattice L] {δ : CostParams L}
    {A₂ : RBCloneAlgebra.{u₀, w₀} L δ} {Γ b T} {x : (synRBStruct L δ).hom Γ T}
    {m : A₂.1.hom Γ T} (hm : RBCloneRel A₂.1 Γ b x.1 T m) : synChoose A₂ x = m :=
  A₂.2.rel_unique (synChoose_rel A₂ x) hm

private theorem synChoose_map_cost {L : Type u₀} [ResourceLattice L] {δ : CostParams L}
    (A₂ : RBCloneAlgebra.{u₀, w₀} L δ) {Γ A b} {x : (synRBStruct L δ).hom Γ A}
    (hx : (synRBStruct L δ).HasCostBound x b) : A₂.1.HasCostBound (synChoose A₂ x) b := by
  rcases hx with ⟨r, b₀, hb₀, ht₀⟩; obtain ⟨m₀, hm₀, hc₀⟩ := rbCloneAlgebra_rel_exists A₂ ht₀
  rw [synChoose_eq_of_rel hm₀]; exact A₂.2.cost_mono hb₀ hc₀

private theorem synChoose_lam {L : Type u₀} [ResourceLattice L] {δ : CostParams L}
    (A₂ : RBCloneAlgebra.{u₀, w₀} L δ) {Γ c A B} (m : (synRBStruct L δ).hom (A :: Γ) B)
    (hm : (synRBStruct L δ).HasCostBound m c) (hc : A₂.1.HasCostBound (synChoose A₂ m) c) :
    synChoose A₂ ((synRBStruct L δ).lamOp m hm) = A₂.1.lamOp (synChoose A₂ m) hc := by
  have hs := hm.choose_spec.choose_spec; obtain ⟨m', hm', _⟩ := rbCloneAlgebra_rel_exists A₂ hs.2
  exact synChoose_eq_of_rel (.lam ((synChoose_eq_of_rel hm').symm ▸ hm') hs.1 hc)

private theorem synChoose_box {L : Type u₀} [ResourceLattice L] {δ : CostParams L}
    (A₂ : RBCloneAlgebra.{u₀, w₀} L δ) {Γ s A} (mt : (synRBStruct L δ).hom Γ A)
    (hs : (synRBStruct L δ).HasCostBound mt s) (hc : A₂.1.HasCostBound (synChoose A₂ mt) s) :
    synChoose A₂ ((synRBStruct L δ).boxOp mt hs) = A₂.1.boxOp (synChoose A₂ mt) hc := by
  have hsp := hs.choose_spec.choose_spec; obtain ⟨m', hm', _⟩ := rbCloneAlgebra_rel_exists A₂ hsp.2
  exact synChoose_eq_of_rel (.box ((synChoose_eq_of_rel hm').symm ▸ hm') hsp.1 hc)

private noncomputable def synRBAlgebra_hom_mk {L : Type u₀} [ResourceLattice L] {δ : CostParams L}
    (A₂ : RBCloneAlgebra.{u₀, u₀} L δ) : synRBAlgebra L δ ⟶ A₂ where
  map x := synChoose A₂ x; map_cost hx := synChoose_map_cost A₂ hx
  map_var hget := synChoose_eq_of_rel (.var hget)
  map_tt := synChoose_eq_of_rel .tt; map_ff := synChoose_eq_of_rel .ff
  map_natLit n := synChoose_eq_of_rel (.natLit n)
  map_lam m hm := synChoose_lam A₂ m hm _
  map_app _ _ := synChoose_eq_of_rel (.app (synChoose_rel A₂ _) (synChoose_rel A₂ _))
  map_pair _ _ := synChoose_eq_of_rel (.pair (synChoose_rel A₂ _) (synChoose_rel A₂ _))
  map_fst _ := synChoose_eq_of_rel (.fst (synChoose_rel A₂ _))
  map_snd _ := synChoose_eq_of_rel (.snd (synChoose_rel A₂ _))
  map_ite _ _ _ :=
    synChoose_eq_of_rel (.ite (synChoose_rel A₂ _) (synChoose_rel A₂ _) (synChoose_rel A₂ _))
  map_box mt hs := synChoose_box A₂ mt hs _
  map_unbox _ := synChoose_eq_of_rel (.unbox (synChoose_rel A₂ _))
  map_monotone hs _ := synChoose_eq_of_rel (.monotone (synChoose_rel A₂ _) hs)
  map_arrMono hc _ := synChoose_eq_of_rel (.arrMono (synChoose_rel A₂ _) hc)

/-- Uniqueness of clone morphisms out of `synRBAlgebra L δ`. -/
@[instance_reducible] noncomputable def synRBAlgebra_unique_hom (L : Type u₀) [ResourceLattice L]
    (δ : CostParams L) (A₂ : RBCloneAlgebra.{u₀, u₀} L δ) : Unique (synRBAlgebra L δ ⟶ A₂) where
  default := synRBAlgebra_hom_mk A₂
  uniq Φ := RBCloneHom.ext (funext fun _ => funext fun _ => funext fun x => by
    obtain ⟨_, hx⟩ := synRBAlgebra_mem_rel x
    exact A₂.2.rel_unique (rbCloneHom_preserves_rel Φ hx) (synChoose_rel A₂ x))

/-- Categorical initiality of `synRBAlgebra L δ` in `RBCloneAlgebra.{u₀, u₀} L δ`. -/
noncomputable def synRBAlgebra_isInitial (L : Type u₀) [ResourceLattice L] (δ : CostParams L) :
    Limits.IsInitial (synRBAlgebra L δ) :=
  @Limits.IsInitial.ofUnique _ _ (synRBAlgebra L δ) (synRBAlgebra_unique_hom L δ)

private noncomputable def synRBAlgebraULift_hom_mk {L : Type u₀} [ResourceLattice L]
    {δ : CostParams L} (A₂ : RBCloneAlgebra.{u₀, max u₀ w₀} L δ) :
    synRBAlgebraULift.{u₀, w₀} L δ ⟶ A₂ where
  map x := synChoose A₂ x.down; map_cost hx := synChoose_map_cost A₂ hx
  map_var hget := synChoose_eq_of_rel (.var hget)
  map_tt := synChoose_eq_of_rel .tt; map_ff := synChoose_eq_of_rel .ff
  map_natLit n := synChoose_eq_of_rel (.natLit n)
  map_lam m hm := synChoose_lam A₂ m.down hm _
  map_app _ _ := synChoose_eq_of_rel (.app (synChoose_rel A₂ _) (synChoose_rel A₂ _))
  map_pair _ _ := synChoose_eq_of_rel (.pair (synChoose_rel A₂ _) (synChoose_rel A₂ _))
  map_fst _ := synChoose_eq_of_rel (.fst (synChoose_rel A₂ _))
  map_snd _ := synChoose_eq_of_rel (.snd (synChoose_rel A₂ _))
  map_ite _ _ _ :=
    synChoose_eq_of_rel (.ite (synChoose_rel A₂ _) (synChoose_rel A₂ _) (synChoose_rel A₂ _))
  map_box mt hs := synChoose_box A₂ mt.down hs _
  map_unbox _ := synChoose_eq_of_rel (.unbox (synChoose_rel A₂ _))
  map_monotone hs _ := synChoose_eq_of_rel (.monotone (synChoose_rel A₂ _) hs)
  map_arrMono hc _ := synChoose_eq_of_rel (.arrMono (synChoose_rel A₂ _) hc)

/-- Uniqueness of clone morphisms out of `synRBAlgebraULift.{u₀, w₀} L δ`. -/
@[instance_reducible] noncomputable def synRBAlgebraULift_unique_hom (L : Type u₀)
    [ResourceLattice L] (δ : CostParams L) (A₂ : RBCloneAlgebra.{u₀, max u₀ w₀} L δ) :
    Unique (synRBAlgebraULift.{u₀, w₀} L δ ⟶ A₂) where
  default := synRBAlgebraULift_hom_mk.{u₀, w₀} A₂
  uniq Φ := RBCloneHom.ext (funext fun _ => funext fun _ => funext fun x => by
    obtain ⟨_, hx⟩ := synRBAlgebra_mem_rel x.down
    exact A₂.2.rel_unique (rbCloneHom_preserves_rel Φ (uliftRBCloneRel_iff.mpr hx))
      (synChoose_rel A₂ x.down))

/-- Categorical initiality of `synRBAlgebraULift.{u₀, w₀} L δ` in
`RBCloneAlgebra.{u₀, max u₀ w₀} L δ`. -/
noncomputable def synRBAlgebraULift_isInitial (L : Type u₀) [ResourceLattice L]
    (δ : CostParams L) : Limits.IsInitial (synRBAlgebraULift.{u₀, w₀} L δ) :=
  @Limits.IsInitial.ofUnique _ _ (synRBAlgebraULift.{u₀, w₀} L δ)
    (synRBAlgebraULift_unique_hom.{u₀, w₀} L δ)

/-- Universal property into any lawful categorical model `M : RBCatModel L C`: there exists a
unique clone morphism `Φ : synRBAlgebraULift.{u₀, v} L δ ⟶ M.toCloneAlgebraULift`, evaluating
every `ht : GHasType δ Γ r b t A` to `rbInterp M ht` while preserving `InternalLe`. -/
theorem unique_hom_to_rbCatModel {L : Type u₀} [ResourceLattice L] {δ : CostParams L}
    {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] (M : RBCatModel L C) :
    ∃! Φ : synRBAlgebraULift.{u₀, v} L δ ⟶ M.toCloneAlgebraULift,
      ∀ {Γ r b t A} (ht : GHasType δ Γ r b t A),
        (Φ.map ⟨⟨t, r, b, ht⟩⟩).down = rbInterp M ht ∧
        InternalLe M.1 ((Φ.map ⟨⟨t, r, b, ht⟩⟩).down ≫ M.costMor A)
          (toUnit (M.ctxObj Γ) ≫ M.1.constRes b) := by
  let Φ₀ := (synRBAlgebraULift_unique_hom.{u₀, v} L δ M.toCloneAlgebraULift).default
  refine ⟨Φ₀, fun {Γ r b t A} ht => ?_, fun Φ _ =>
    (synRBAlgebraULift_unique_hom.{u₀, v} L δ M.toCloneAlgebraULift).uniq Φ⟩
  have hrel := uliftRBCloneRel_iff.mp (rbCloneHom_preserves_rel Φ₀ (uliftRBCloneRel_iff.mpr (by
    obtain ⟨m, hm, _⟩ := rbCloneAlgebra_rel_exists (synRBAlgebra L δ) ht
    exact (Subtype.ext (synRBStruct_rel_val hm) :
      m = (⟨t, r, b, ht⟩ : (synRBStruct L δ).hom Γ A)) ▸ hm)))
  have heq : (Φ₀.map ⟨⟨t, r, b, ht⟩⟩).down = rbInterp M ht :=
    rbInterpRel_unique M δ ((rbCloneRel_iff_rbInterpRel M).mp hrel) (rbInterp_spec M ht)
  exact ⟨heq, heq ▸ rbCost_preservation M ht⟩

/-- Embedding corollary: for closed `GHasTypeWithin δ [] r b t A`, the unique
initiality morphism sends `t` to `rbInterp M ht` with internal cost bounded by `b` and `r`. -/
theorem unique_hom_to_rbCatModel_embedding {L : Type u₀} [ResourceLattice L] {δ : CostParams L}
    {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] (M : RBCatModel L C)
    {r b : L} {t : GTerm L} {A : GTy L} (ht : GHasTypeWithin δ [] r b t A) :
    ∃! Φ : synRBAlgebraULift.{u₀, v} L δ ⟶ M.toCloneAlgebraULift,
      (Φ.map ⟨⟨t, r, b, (gHasTypeWithin_iff.mp ht).1⟩⟩).down =
        rbInterp M (gHasTypeWithin_iff.mp ht).1 ∧
      InternalLe M.1 ((Φ.map ⟨⟨t, r, b, (gHasTypeWithin_iff.mp ht).1⟩⟩).down ≫ M.costMor A)
        (toUnit (M.ctxObj []) ≫ M.1.constRes b) ∧
      InternalLe M.1 ((Φ.map ⟨⟨t, r, b, (gHasTypeWithin_iff.mp ht).1⟩⟩).down ≫ M.costMor A)
        (toUnit (M.ctxObj []) ≫ M.1.constRes r) := by
  obtain ⟨Φ₀, Φ_spec, _⟩ := unique_hom_to_rbCatModel M
  obtain ⟨heq, hle_b⟩ := Φ_spec (gHasTypeWithin_iff.mp ht).1
  obtain ⟨m, ⟨_, _, hm_eq, hm_r⟩, _⟩ := rbEmbedding M (gHasTypeWithin_iff.mp ht).1
  have hmr : InternalLe M.1 (rbInterp M (gHasTypeWithin_iff.mp ht).1 ≫ M.costMor A)
      (toUnit (M.ctxObj []) ≫ M.1.constRes r) :=
    (hm_eq (gHasTypeWithin_iff.mp ht).1).symm ▸ hm_r (gHasTypeWithin_iff.mp ht).2
  refine ⟨Φ₀, ⟨heq, hle_b, heq ▸ hmr⟩, fun Φ _ =>
    let u := synRBAlgebraULift_unique_hom.{u₀, v} L δ M.toCloneAlgebraULift
    (u.uniq Φ).trans (u.uniq Φ₀).symm⟩

/-- Same-universe universal property for `M : RBCatModel L C` with `Category.{u₀} C`. -/
theorem unique_hom_to_rbCatModel_sameUniv {L : Type u₀} [ResourceLattice L] {δ : CostParams L}
    {C : Type u} [Category.{u₀} C] [CartesianMonoidalCategory C] (M : RBCatModel L C) :
    ∃! Φ : synRBAlgebra L δ ⟶ M.toCloneAlgebra,
      ∀ {Γ r b t A} (ht : GHasType δ Γ r b t A),
        Φ.map ⟨t, r, b, ht⟩ = rbInterp M ht ∧
        InternalLe M.1 (Φ.map ⟨t, r, b, ht⟩ ≫ M.costMor A)
          (toUnit (M.ctxObj Γ) ≫ M.1.constRes b) := by
  let Φ₀ := (synRBAlgebra_unique_hom L δ M.toCloneAlgebra).default
  refine ⟨Φ₀, fun {Γ r b t A} ht => ?_, fun Φ _ =>
    (synRBAlgebra_unique_hom L δ M.toCloneAlgebra).uniq Φ⟩
  have hrel := rbCloneHom_preserves_rel Φ₀ (by
    obtain ⟨m, hm, _⟩ := rbCloneAlgebra_rel_exists (synRBAlgebra L δ) ht
    exact (Subtype.ext (synRBStruct_rel_val hm) :
      m = (⟨t, r, b, ht⟩ : (synRBStruct L δ).hom Γ A)) ▸ hm)
  have heq : Φ₀.map ⟨t, r, b, ht⟩ = rbInterp M ht :=
    rbInterpRel_unique M δ ((rbCloneRel_iff_rbInterpRel M).mp hrel) (rbInterp_spec M ht)
  exact ⟨heq, heq ▸ rbCost_preservation M ht⟩

/-- Concrete specialization to `setRBModel ℕ`: the unique initiality morphism evaluates
`benchTerm` under `timeCostParams` to `((⟨true⟩, ⟨true⟩), 5)`. -/
theorem unique_hom_to_setRBModel_benchTerm :
    ∃! Φ : synRBAlgebra ℕ timeCostParams ⟶ (setRBModel ℕ).toCloneAlgebra,
      Φ.map ⟨benchTerm, 10, 5, (gHasTypeWithin_iff.mp benchTerm_hasTypeWithin).1⟩ PUnit.unit =
        ((⟨true⟩, ⟨true⟩), 5) := by
  let u := synRBAlgebra_unique_hom ℕ timeCostParams (setRBModel ℕ).toCloneAlgebra
  obtain ⟨Φ, hΦ, _⟩ := unique_hom_to_rbCatModel_sameUniv (setRBModel ℕ)
  refine ⟨Φ, ?_, fun Ψ _ => (u.uniq Ψ).trans (u.uniq Φ).symm⟩
  dsimp only; rw [(hΦ (gHasTypeWithin_iff.mp benchTerm_hasTypeWithin).1).1]
  exact setRBModel_benchTerm

/-- Concrete specialization to `presheafRBModel ℕ`: at every stage `r : ℕ`, the unique initiality
morphism evaluates `benchTerm` under `timeCostParams` to `((⟨true⟩, ⟨true⟩), 5)`. -/
theorem unique_hom_to_presheafRBModel_benchTerm (r : ℕ) :
    ∃! Φ : synRBAlgebra ℕ timeCostParams ⟶ (presheafRBModel ℕ).toCloneAlgebra,
      (Φ.map ⟨benchTerm, 10, 5, (gHasTypeWithin_iff.mp benchTerm_hasTypeWithin).1⟩).app r
        PUnit.unit = ((⟨true⟩, ⟨true⟩), (5 : ℕ)) := by
  let u := synRBAlgebra_unique_hom ℕ timeCostParams (presheafRBModel ℕ).toCloneAlgebra
  obtain ⟨Φ, hΦ, _⟩ := unique_hom_to_rbCatModel_sameUniv (presheafRBModel ℕ)
  refine ⟨Φ, ?_, fun Ψ _ => (u.uniq Ψ).trans (u.uniq Φ).symm⟩
  dsimp only; rw [(hΦ (gHasTypeWithin_iff.mp benchTerm_hasTypeWithin).1).1]
  exact (presheafRBModel_benchTerm r).1

/-- Concrete specialization to `parityNatRBModel`: `synRBAlgebra` admits a unique morphism into
`parityNatRBModel.toCloneAlgebra`, mapping `.natLit 0` and `.natLit 2` to the same morphism. -/
theorem unique_hom_to_parityNatRBModel :
    ∃! Φ : synRBAlgebra ℕ timeCostParams ⟶ parityNatRBModel.toCloneAlgebra,
      Φ.map (Γ := []) ⟨.natLit 0, 0, 0, .natLit 0⟩ =
        Φ.map (Γ := []) ⟨.natLit 2, 0, 0, .natLit 2⟩ := by
  let u := synRBAlgebra_unique_hom ℕ timeCostParams parityNatRBModel.toCloneAlgebra
  obtain ⟨Φ, hΦ, _⟩ := unique_hom_to_rbCatModel_sameUniv parityNatRBModel
  refine ⟨Φ, ?_, fun Ψ _ => (u.uniq Ψ).trans (u.uniq Φ).symm⟩
  dsimp only
  have h0 := GHasType.natLit (δ := timeCostParams) (Γ := []) (r := 0) 0
  have h2 := GHasType.natLit (δ := timeCostParams) (Γ := []) (r := 0) 2
  rw [(hΦ h0).1, (hΦ h2).1, rbInterp_natLit parityNatRBModel 0 h0,
    rbInterp_natLit parityNatRBModel 2 h2, parityNatRBModel_consistent.2.2]

end SyntacticCloneInitiality

end Papers.arxiv_2512_06952
