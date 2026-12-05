module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ares Fabregat-Hernández, Javier Palanca,
   Vicent Botti, "Transparent Semantic Spaces: A Categorical Approach to Explainable Word
   Embeddings", arXiv:2508.20701 (v1), https://arxiv.org/abs/2508.20701. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.MarkovCategory.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2508_20701.Defs
import Mathlib.Data.Fin.VecNotation

/-!
# Section 3: The Category `\P_T`, Markov Subcategory, and Refutation of Theorem 3.7

Section 3 (`sec:P_T`) and Appendix A (`thm:MonoidalCatA`) of `arXiv:2508.20701v1`:
1. The symmetric monoidal, copy-discard, and Markov category `FinStochObj` (`⊗ₖ`, Remark 3.6) and
   identification of `gradedPiece T 0` (`{<eos>}`) with `PUnit`.
2. Section 3 constructions: `middleWordProj` (`π_{2k+1}`), `middleWordFiber`, `ngramExtendMatrix`,
   `fiberMatrix`, `aggregateFiberMatrix`, `SemanticSpace` (Def 3.9), `semanticTelephone` (Exa 3.8).
3. Formal refutations (standard Lean axioms only) of Theorem 3.7 (`thm:MonoidalCat`):
   `pt_identity_fails`, `pt_comp_assoc_fails`, `pt_compProd_assoc_fails`, and
   `pt_tensor_assoc_fails_even_up_to_iso`.
-/

public section
namespace Papers.arxiv_2508_20701

open CategoryTheory MonoidalCategory BraidedCategory ComonObj
open scoped Kronecker ComonObj
universe u

section MarkovSubcategory

/-- Finite state spaces forming objects of the row-stochastic Markov subcategory (Remark 3.6). -/
structure FinStochObj : Type (u + 1) where
  /-- Underlying finite state type. -/
  carrier : Type u
  /-- Fintype witness on `carrier`. -/
  [fintype : Fintype carrier]
  /-- Decidable equality witness on `carrier`. -/
  [decidableEq : DecidableEq carrier]

/-- Canonical `Fintype` instance on `X.carrier` inside `Papers.«arxiv-2508.20701»`. -/
scoped instance instFintypeFinStochObjCarrier (X : FinStochObj.{u}) : Fintype X.carrier :=
  X.fintype

/-- Canonical `DecidableEq` instance on `X.carrier` inside `Papers.«arxiv-2508.20701»`. -/
scoped instance instDecidableEqFinStochObjCarrier (X : FinStochObj.{u}) :
    DecidableEq X.carrier := X.decidableEq

/-- Morphisms in `FinStochObj`: rectangular row-stochastic matrices over `ℝ`. -/
@[ext] structure RowStochHom (X Y : FinStochObj.{u}) : Type u where
  /-- Transition probability matrix with rows summing to `1`. -/
  toMatrix : Matrix X.carrier Y.carrier ℝ
  isRowStochastic : IsRectRowStochastic toMatrix

/-- Coerce a `RowStochHom` to a `ProbMatrix`. -/
def RowStochHom.toProbMatrix {X Y : FinStochObj.{u}} (f : RowStochHom X Y) :
    ProbMatrix X.carrier Y.carrier :=
  Papers.arxiv_2508_20701.toProbMatrix f.toMatrix f.isRowStochastic
@[simp] lemma RowStochHom.toProbMatrix_toMatrix {X Y : FinStochObj.{u}} (f : RowStochHom X Y) :
    f.toProbMatrix.toMatrix = f.toMatrix := by simp [RowStochHom.toProbMatrix]

lemma isRectRowStochastic_one {X : Type*} [Fintype X] [DecidableEq X] :
    IsRectRowStochastic (1 : Matrix X X ℝ) :=
  (isRectRowStochastic_iff _).mpr
    ⟨fun _ _ => by simp only [Matrix.one_apply]; split_ifs <;> norm_num,
     fun _ => by simp [Matrix.one_apply]⟩

lemma isRectRowStochastic_mul {X Y Z : Type*} [Fintype Y] [Fintype Z] {A : Matrix X Y ℝ}
    {B : Matrix Y Z ℝ} (hA : IsRectRowStochastic A) (hB : IsRectRowStochastic B) :
    IsRectRowStochastic (A * B) := by
  rw [isRectRowStochastic_iff] at hA hB ⊢
  refine ⟨fun x z => Finset.sum_nonneg fun y _ => mul_nonneg (hA.1 x y) (hB.1 y z), fun x => ?_⟩
  simp only [Matrix.mul_apply]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hB.2, mul_one, hA.2 x]

lemma isRectRowStochastic_kronecker {X₁ Y₁ X₂ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂]
    {A : Matrix X₁ Y₁ ℝ} {B : Matrix X₂ Y₂ ℝ} (hA : IsRectRowStochastic A)
    (hB : IsRectRowStochastic B) : IsRectRowStochastic (A ⊗ₖ B) := by
  rw [isRectRowStochastic_iff] at hA hB ⊢
  refine ⟨fun x y => mul_nonneg (hA.1 x.1 y.1) (hB.1 x.2 y.2), fun ⟨x₁, x₂⟩ => ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [Matrix.kronecker_apply, ← Finset.mul_sum, hB.2 x₂, mul_one, hA.2 x₁]

/-- Deterministic `0/1` matrix induced by a map `f : X → Y`. -/
def detMatrix {X Y : Type*} [DecidableEq Y] (f : X → Y) : Matrix X Y ℝ :=
  Matrix.of fun x y => if f x = y then 1 else 0
@[simp] lemma detMatrix_apply {X Y : Type*} [DecidableEq Y] (f : X → Y) (x : X) (y : Y) :
    detMatrix f x y = if f x = y then 1 else 0 := by rfl

lemma isRectRowStochastic_detMatrix {X Y : Type*} [Fintype Y] [DecidableEq Y] (f : X → Y) :
    IsRectRowStochastic (detMatrix f) :=
  (isRectRowStochastic_iff _).mpr
    ⟨fun _ _ => by simp only [detMatrix_apply]; split_ifs <;> norm_num, fun _ => by simp⟩

@[simp] lemma detMatrix_id {X : Type*} [DecidableEq X] :
    detMatrix (id : X → X) = (1 : Matrix X X ℝ) := by ext x y; simp [Matrix.one_apply]

@[simp] lemma detMatrix_mul_detMatrix {X Y Z : Type*} [Fintype Y] [DecidableEq Y] [DecidableEq Z]
    (f : X → Y) (g : Y → Z) : detMatrix f * detMatrix g = detMatrix (g ∘ f) := by
  ext x z; simp only [Matrix.mul_apply, detMatrix_apply, Function.comp_apply]
  rw [Finset.sum_eq_single_of_mem (f x) (Finset.mem_univ _)]
  · simp
  · intro y _ hy; simp [Ne.symm hy]

@[simp] lemma detMatrix_kronecker_detMatrix {X₁ Y₁ X₂ Y₂ : Type*} [DecidableEq Y₁] [DecidableEq Y₂]
    (f : X₁ → Y₁) (g : X₂ → Y₂) : detMatrix f ⊗ₖ detMatrix g = detMatrix (Prod.map f g) := by
  ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  simp only [Matrix.kronecker_apply, detMatrix_apply, Prod.map_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- `FinStochObj` forms a category under rectangular row-stochastic matrix multiplication. -/
noncomputable instance instCategoryFinStochObj : Category FinStochObj.{u} where
  Hom := RowStochHom
  id X := ⟨1, isRectRowStochastic_one⟩
  comp f g := ⟨f.toMatrix * g.toMatrix, isRectRowStochastic_mul f.isRowStochastic g.isRowStochastic⟩
  id_comp _ := by ext; simp
  comp_id _ := by ext; simp
  assoc _ _ _ := by ext; simp [Matrix.mul_assoc]

@[ext] lemma rowStochHom_ext {X Y : FinStochObj.{u}} {f g : X ⟶ Y} (h : f.toMatrix = g.toMatrix) :
    f = g := RowStochHom.ext h
@[simp] lemma rowStochHom_id_toMatrix (X : FinStochObj.{u}) : (𝟙 X : X ⟶ X).toMatrix = 1 := by rfl
@[simp] lemma rowStochHom_comp_toMatrix {X Y Z : FinStochObj.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toMatrix = f.toMatrix * g.toMatrix := by rfl

/-- Deterministic morphism in `FinStochObj` induced by a function `f : X.carrier → Y.carrier`. -/
def detHom {X Y : FinStochObj.{u}} (f : X.carrier → Y.carrier) : X ⟶ Y :=
  (⟨detMatrix f, isRectRowStochastic_detMatrix f⟩ : RowStochHom X Y)
@[simp] lemma detHom_toMatrix {X Y : FinStochObj.{u}} (f : X.carrier → Y.carrier) :
    (detHom f).toMatrix = detMatrix f := by rfl

/-- Equivalence between finite carrier types induces an isomorphism in `FinStochObj`. -/
noncomputable def equivIso {X Y : FinStochObj.{u}} (e : X.carrier ≃ Y.carrier) : X ≅ Y where
  hom := detHom e; inv := detHom e.symm
  hom_inv_id := by apply rowStochHom_ext; simp [← detMatrix_id]
  inv_hom_id := by apply rowStochHom_ext; simp [← detMatrix_id]

@[simp] private lemma equivIso_hom {X Y : FinStochObj.{u}} (e : X.carrier ≃ Y.carrier) :
    (equivIso e).hom = detHom e := by rfl
private lemma detHom_id (X : FinStochObj.{u}) :
    (𝟙 X : X ⟶ X) = detHom (id : X.carrier → X.carrier) := rowStochHom_ext detMatrix_id.symm
private lemma detHom_comp {X Y Z : FinStochObj.{u}} (f : X.carrier → Y.carrier)
    (g : Y.carrier → Z.carrier) : detHom f ≫ detHom g = detHom (g ∘ f) :=
  rowStochHom_ext (detMatrix_mul_detMatrix f g)
private lemma detHom_congr {X Y : FinStochObj.{u}} {f g : X.carrier → Y.carrier}
    (h : ∀ x, f x = g x) : detHom f = detHom g := congrArg detHom (funext h)

/-- Monoidal structure data on `FinStochObj` (`X × Y`, `⊗ₖ`, unit `PUnit`). -/
noncomputable instance instMonoidalCategoryStructFinStochObj :
    MonoidalCategoryStruct FinStochObj.{u} where
  tensorObj X Y := ⟨X.carrier × Y.carrier⟩
  whiskerLeft X {_ _} f := ⟨(1 : Matrix X.carrier X.carrier ℝ) ⊗ₖ f.toMatrix,
    isRectRowStochastic_kronecker isRectRowStochastic_one f.isRowStochastic⟩
  whiskerRight {_ _} f Y := ⟨f.toMatrix ⊗ₖ (1 : Matrix Y.carrier Y.carrier ℝ),
    isRectRowStochastic_kronecker f.isRowStochastic isRectRowStochastic_one⟩
  tensorHom f g :=
    ⟨f.toMatrix ⊗ₖ g.toMatrix, isRectRowStochastic_kronecker f.isRowStochastic g.isRowStochastic⟩
  tensorUnit := ⟨PUnit.{u + 1}⟩
  associator X Y Z := equivIso (Equiv.prodAssoc X.carrier Y.carrier Z.carrier)
  leftUnitor X := equivIso (Equiv.punitProd X.carrier)
  rightUnitor X := equivIso (Equiv.prodPUnit X.carrier)

@[simp] lemma finStoch_tensorUnit_carrier : (𝟙_ FinStochObj.{u}).carrier = PUnit.{u + 1} := by rfl
@[simp] lemma rowStochHom_tensorHom_toMatrix {X₁ Y₁ X₂ Y₂ : FinStochObj.{u}}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) : (f ⊗ₘ g).toMatrix = f.toMatrix ⊗ₖ g.toMatrix := by rfl
@[simp] lemma rowStochHom_whiskerLeft_toMatrix (X : FinStochObj.{u}) {Y₁ Y₂ : FinStochObj.{u}}
    (f : Y₁ ⟶ Y₂) : (X ◁ f).toMatrix = (1 : Matrix X.carrier X.carrier ℝ) ⊗ₖ f.toMatrix := by rfl
@[simp] lemma rowStochHom_whiskerRight_toMatrix {X₁ X₂ : FinStochObj.{u}} (f : X₁ ⟶ X₂)
    (Y : FinStochObj.{u}) :
    (f ▷ Y).toMatrix = f.toMatrix ⊗ₖ (1 : Matrix Y.carrier Y.carrier ℝ) := by rfl
@[simp] lemma finStoch_associator_hom (X Y Z : FinStochObj.{u}) :
    (α_ X Y Z).hom = detHom (Equiv.prodAssoc X.carrier Y.carrier Z.carrier) := by rfl
@[simp] lemma finStoch_associator_inv (X Y Z : FinStochObj.{u}) :
    (α_ X Y Z).inv = detHom (Equiv.prodAssoc X.carrier Y.carrier Z.carrier).symm := by rfl
@[simp] lemma finStoch_leftUnitor_hom (X : FinStochObj.{u}) :
    (λ_ X).hom = detHom (Equiv.punitProd X.carrier) := by rfl
@[simp] lemma finStoch_leftUnitor_inv (X : FinStochObj.{u}) :
    (λ_ X).inv = detHom (Equiv.punitProd X.carrier).symm := by rfl
@[simp] lemma finStoch_rightUnitor_hom (X : FinStochObj.{u}) :
    (ρ_ X).hom = detHom (Equiv.prodPUnit X.carrier) := by rfl
@[simp] lemma finStoch_rightUnitor_inv (X : FinStochObj.{u}) :
    (ρ_ X).inv = detHom (Equiv.prodPUnit X.carrier).symm := by rfl

private lemma detHom_tensorHom {X₁ Y₁ X₂ Y₂ : FinStochObj.{u}} (f : X₁.carrier → Y₁.carrier)
    (g : X₂.carrier → Y₂.carrier) : detHom f ⊗ₘ detHom g = detHom (Prod.map f g) :=
  rowStochHom_ext (detMatrix_kronecker_detMatrix f g)
private lemma detHom_whiskerLeft (X : FinStochObj.{u}) {Y₁ Y₂ : FinStochObj.{u}}
    (f : Y₁.carrier → Y₂.carrier) : X ◁ detHom f = detHom (Prod.map id f) :=
  rowStochHom_ext <| by
    rw [rowStochHom_whiskerLeft_toMatrix, detHom_toMatrix, ← detMatrix_id]
    exact detMatrix_kronecker_detMatrix id f
private lemma detHom_whiskerRight {X₁ X₂ : FinStochObj.{u}} (f : X₁.carrier → X₂.carrier)
    (Y : FinStochObj.{u}) : detHom f ▷ Y = detHom (Prod.map f id) :=
  rowStochHom_ext <| by
    rw [rowStochHom_whiskerRight_toMatrix, detHom_toMatrix, ← detMatrix_id]
    exact detMatrix_kronecker_detMatrix f id
private lemma detHom_nat {X X' Y Y' : FinStochObj.{u}} {eX : X.carrier ≃ X'.carrier}
    {eY : Y.carrier ≃ Y'.carrier} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (h : ∀ x y', f.toMatrix x (eY.symm y') = g.toMatrix (eX x) y') :
    f ≫ detHom eY = detHom eX ≫ g := by
  apply rowStochHom_ext; ext x y'
  simp only [rowStochHom_comp_toMatrix, detHom_toMatrix, Matrix.mul_apply, detMatrix_apply]
  rw [Finset.sum_eq_single_of_mem (eY.symm y') (Finset.mem_univ _),
    Finset.sum_eq_single_of_mem (eX x) (Finset.mem_univ _)]
  · simp [h x y']
  · intro _ _ hx; simp [Ne.symm hx]
  · intro _ _ hy; have hne : eY _ ≠ y' := fun he => hy (eY.eq_symm_apply.mpr he); simp [hne]

/-- Symmetric monoidal category laws for `FinStochObj` under Kronecker products (Remark 3.6). -/
noncomputable instance instMonoidalCategoryFinStochObj : MonoidalCategory FinStochObj.{u} where
  tensorHom_def _ _ := rowStochHom_ext <| by
    simp only [rowStochHom_tensorHom_toMatrix, rowStochHom_comp_toMatrix,
      rowStochHom_whiskerRight_toMatrix, rowStochHom_whiskerLeft_toMatrix]
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  id_tensorHom_id _ _ := rowStochHom_ext (by simp)
  tensorHom_comp_tensorHom _ _ _ _ := rowStochHom_ext (by simp [Matrix.mul_kronecker_mul])
  whiskerLeft_id _ _ := rowStochHom_ext (by simp)
  id_whiskerRight _ _ := rowStochHom_ext (by simp)
  associator_naturality _ _ _ := by
    rw [finStoch_associator_hom, finStoch_associator_hom]
    exact detHom_nat fun ⟨⟨_, _⟩, _⟩ ⟨_, _, _⟩ => by simp [Equiv.prodAssoc, mul_assoc]
  leftUnitor_naturality _ := by
    rw [finStoch_leftUnitor_hom, finStoch_leftUnitor_hom]
    exact detHom_nat fun ⟨p, _⟩ _ => by cases p; simp [Equiv.punitProd, Equiv.prodComm]
  rightUnitor_naturality _ := by
    rw [finStoch_rightUnitor_hom, finStoch_rightUnitor_hom]
    exact detHom_nat fun ⟨_, p⟩ _ => by cases p; simp [Equiv.prodPUnit]
  pentagon _ _ _ _ := by
    simp only [finStoch_associator_hom, detHom_whiskerRight, detHom_whiskerLeft, detHom_comp]
    exact detHom_congr fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
  triangle _ _ := by
    simp only [finStoch_associator_hom, finStoch_leftUnitor_hom, finStoch_rightUnitor_hom,
      detHom_whiskerLeft, detHom_whiskerRight, detHom_comp]
    exact detHom_congr fun ⟨⟨_, _⟩, _⟩ => rfl

/-- Braided monoidal structure on `FinStochObj` induced by Cartesian product swapping. -/
noncomputable instance instBraidedCategoryFinStochObj : BraidedCategory FinStochObj.{u} where
  braiding X Y := equivIso (Equiv.prodComm X.carrier Y.carrier)
  braiding_naturality_right _ _ := by
    intros; rw [equivIso_hom, equivIso_hom]
    exact detHom_nat fun ⟨_, _⟩ ⟨_, _⟩ => by simp [Equiv.prodComm, Matrix.one_apply, mul_comm]
  braiding_naturality_left _ _ := by
    rw [equivIso_hom, equivIso_hom]
    exact detHom_nat fun ⟨_, _⟩ ⟨_, _⟩ => by simp [Equiv.prodComm, Matrix.one_apply, mul_comm]
  hexagon_forward _ _ _ := by
    simp only [equivIso_hom, finStoch_associator_hom, detHom_whiskerLeft, detHom_whiskerRight,
      detHom_comp]; exact detHom_congr fun ⟨⟨_, _⟩, _⟩ => rfl
  hexagon_reverse _ _ _ := by
    simp only [equivIso_hom, finStoch_associator_inv, detHom_whiskerLeft, detHom_whiskerRight,
      detHom_comp]; exact detHom_congr fun ⟨_, _, _⟩ => rfl

@[simp] lemma finStoch_braiding_hom (X Y : FinStochObj.{u}) :
    (β_ X Y).hom = detHom (Equiv.prodComm X.carrier Y.carrier) := by rfl

/-- Symmetric monoidal structure on `FinStochObj`. -/
noncomputable instance instSymmetricCategoryFinStochObj : SymmetricCategory FinStochObj.{u} where
  symmetry _ _ := by
    simp only [finStoch_braiding_hom, detHom_comp, detHom_id]; exact detHom_congr fun ⟨_, _⟩ => rfl

/-- Deterministic copying `x ↦ (x, x)` and discarding `x ↦ ()` on `FinStochObj`. -/
noncomputable instance instComonObjFinStochObj (X : FinStochObj.{u}) : ComonObj X where
  counit := detHom (fun _ => (PUnit.unit : PUnit.{u + 1}))
  comul := detHom (fun x => (x, x))
  counit_comul := by
    simp only [finStoch_leftUnitor_inv, detHom_whiskerRight, detHom_comp]
    exact detHom_congr fun _ => rfl
  comul_counit := by
    simp only [finStoch_rightUnitor_inv, detHom_whiskerLeft, detHom_comp]
    exact detHom_congr fun _ => rfl
  comul_assoc := by
    simp only [finStoch_associator_hom, detHom_whiskerLeft, detHom_whiskerRight, detHom_comp]
    exact detHom_congr fun _ => rfl

private lemma finStoch_comul (X : FinStochObj.{u}) :
    (Δ[X] : X ⟶ X ⊗ X) = detHom (fun x => (x, x)) := by rfl
private lemma finStoch_counit (X : FinStochObj.{u}) :
    (ε[X] : X ⟶ 𝟙_ FinStochObj.{u}) = detHom (fun _ => (PUnit.unit : PUnit.{u + 1})) := by rfl

noncomputable instance instIsCommComonObjFinStochObj (X : FinStochObj.{u}) :
    IsCommComonObj X where
  comul_comm := by
    simp only [finStoch_comul, finStoch_braiding_hom, detHom_comp]; exact detHom_congr fun _ => rfl

lemma rowStochHom_copy_toMatrix (X : FinStochObj.{u}) :
    (Δ[X] : X ⟶ X ⊗ X).toMatrix = detMatrix (fun x => (x, x)) := by rfl
@[simp] lemma rowStochHom_copy_apply (X : FinStochObj.{u}) (x x₁ x₂ : X.carrier) :
    (Δ[X] : X ⟶ X ⊗ X).toMatrix x (x₁, x₂) = if x = x₁ ∧ x = x₂ then 1 else 0 := by
  simp only [rowStochHom_copy_toMatrix, detMatrix_apply, Prod.mk.injEq]
lemma rowStochHom_discard_toMatrix (X : FinStochObj.{u}) :
    (ε[X] : X ⟶ 𝟙_ FinStochObj.{u}).toMatrix =
      detMatrix (fun _ => (PUnit.unit : PUnit.{u + 1})) := by rfl
@[simp] lemma rowStochHom_discard_apply (X : FinStochObj.{u}) (x : X.carrier) (u : PUnit.{u + 1}) :
    (ε[X] : X ⟶ 𝟙_ FinStochObj.{u}).toMatrix x u = 1 := by
  simp [rowStochHom_discard_toMatrix, Subsingleton.elim PUnit.unit u]

/-- Copy-discard category structure on `FinStochObj`. -/
noncomputable instance instCopyDiscardCategoryFinStochObj :
    CopyDiscardCategory FinStochObj.{u} where
  copy_tensor _ _ := by
    simp only [MonoidalCategory.tensorμ, finStoch_comul, finStoch_associator_hom,
      finStoch_associator_inv, finStoch_braiding_hom, detHom_whiskerLeft, detHom_whiskerRight,
      detHom_tensorHom, detHom_comp]; exact detHom_congr fun ⟨_, _⟩ => rfl
  discard_tensor _ _ := by
    simp only [finStoch_counit, finStoch_leftUnitor_hom, detHom_tensorHom, detHom_comp]
    exact detHom_congr fun ⟨_, _⟩ => rfl
  copy_unit := by
    simp only [finStoch_comul, finStoch_leftUnitor_inv]; exact detHom_congr fun p => by cases p; rfl
  discard_unit := by
    simp only [finStoch_counit, detHom_id]; exact detHom_congr fun p => by cases p; rfl

/-- `FinStochObj` is a Markov category: row-stochastic morphisms preserve mass (Remark 3.6). -/
noncomputable instance instMarkovCategoryFinStochObj : MarkovCategory FinStochObj.{u} where
  discard_natural f := by
    apply rowStochHom_ext; ext x u
    rw [rowStochHom_comp_toMatrix, Matrix.mul_apply]; simp_rw [rowStochHom_discard_apply, mul_one]
    exact ((isRectRowStochastic_iff _).mp f.isRowStochastic).2 x

/-- The `0`-th graded piece `L_T^0` is the singleton `{eosExpr T}`. -/
lemma gradedPiece_zero_eq_singleton {α : Type*} (T : List α) : gradedPiece T 0 = {eosExpr T} := by
  ext x; simp only [mem_gradedPiece, Set.mem_singleton_iff]
  refine ⟨fun hx => ?_, fun hx => by subst hx; exact exprLen_eos T⟩
  rw [exprLen_def] at hx
  exact TextExpr.ext ((List.length_eq_zero_iff.mp hx).trans (eosExpr_val T).symm)

/-- Canonical equivalence identifying `{x : TextExpr T // exprLen x = 0}` with `PUnit`. -/
def gradedPieceZeroEquivPUnit {α : Type u} (T : List α) :
    {x : TextExpr T // exprLen x = 0} ≃ PUnit.{u + 1} where
  toFun _ := PUnit.unit
  invFun _ := ⟨eosExpr T, exprLen_eos T⟩
  left_inv x := Subtype.ext (TextExpr.ext (by
    rw [eosExpr_val]; exact (List.length_eq_zero_iff.mp (by rw [← exprLen_def]; exact x.2)).symm))
  right_inv _ := Subsingleton.elim _ _

/-- The `0`-th graded piece `L_T^0` has cardinality `1`. -/
theorem gradedPieceZero_card {α : Type u} (T : List α) [Fintype {x : TextExpr T // exprLen x = 0}] :
    Fintype.card {x : TextExpr T // exprLen x = 0} = 1 := by
  rw [Fintype.card_congr (gradedPieceZeroEquivPUnit T), Fintype.card_punit]

/-- The `n`-th graded piece `L_T^n` packaged as an object of `FinStochObj`. -/
@[expose] noncomputable def gradedPieceObj {α : Type u} [DecidableEq α] (T : List α) (n : ℕ) :
    FinStochObj.{u} :=
  @FinStochObj.mk {x : TextExpr T // exprLen x = n} (Fintype.ofFinite _) inferInstance

/-- Canonical isomorphism `L_T^0 ≅ 𝟙_ FinStochObj` in the Markov subcategory. -/
noncomputable def finStochObjGradedZeroIsoUnit {α : Type u} [DecidableEq α] (T : List α) :
    gradedPieceObj T 0 ≅ 𝟙_ FinStochObj.{u} := equivIso (gradedPieceZeroEquivPUnit T)

/-- Any morphism from `L_T^0 ≃ PUnit` to `X` defines a probability distribution on `X`. -/
lemma stateFromUnit_isDist {X : FinStochObj.{u}} (p : 𝟙_ FinStochObj.{u} ⟶ X) :
    (∀ x : X.carrier, 0 ≤ p.toMatrix PUnit.unit x) ∧
      ∑ x : X.carrier, p.toMatrix PUnit.unit x = 1 :=
  ⟨((isRectRowStochastic_iff _).mp p.isRowStochastic).1 PUnit.unit,
    ((isRectRowStochastic_iff _).mp p.isRowStochastic).2 PUnit.unit⟩

end MarkovSubcategory

section PaperConstructions

/-- Map sending each expression `g ∈ L_T^{2k+1}` to its middle word `w ∈ L_T^1` (L420). -/
def middleWord {α : Type*} {T : List α} (k : ℕ)
    (g : {x : TextExpr T // exprLen x = 2 * k + 1}) : {w : TextExpr T // exprLen w = 1} :=
  have hk : k < g.1.val.length := by rw [← exprLen_def, g.2]; omega
  have hsplit : g.1.val.take k ++ [g.1.val[k]] ++ g.1.val.drop (k + 1) = g.1.val := by
    rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hk,
      List.take_append_drop]
  ⟨⟨[g.1.val[k]], List.IsInfix.trans ⟨g.1.val.take k, g.1.val.drop (k + 1), hsplit⟩ g.1.isInfix⟩,
    by rw [exprLen_def, List.length_singleton]⟩
lemma middleWord_val {α : Type*} {T : List α} (k : ℕ)
    (g : {x : TextExpr T // exprLen x = 2 * k + 1}) :
    (middleWord k g).1.val = [g.1.val[k]'(by rw [← exprLen_def, g.2]; omega)] := by rfl

/-- If `g = g⁻ w g⁺` with `ℓ(g⁻) = k`, then `middleWord k g = w`. -/
lemma middleWord_of_append {α : Type*} {T : List α} {k : ℕ}
    {g : {x : TextExpr T // exprLen x = 2 * k + 1}} {w : {x : TextExpr T // exprLen x = 1}}
    {gMinus gPlus : List α} (hMinus : gMinus.length = k)
    (hg : g.1.val = gMinus ++ w.1.val ++ gPlus) : middleWord k g = w := by
  rcases List.length_eq_one_iff.mp (by rw [← exprLen_def]; exact w.2) with ⟨a, ha⟩
  apply Subtype.ext; apply TextExpr.ext; rw [middleWord_val, ha]; subst hMinus
  simp [hg, ha, List.append_assoc]

/-- Deterministic middle-word projection `π_{2k+1} : L_T^{2k+1} → L_T^1` (Section 3, L420). -/
noncomputable def middleWordProj {α : Type u} [DecidableEq α] (T : List α) (k : ℕ) :
    gradedPieceObj T (2 * k + 1) ⟶ gradedPieceObj T 1 := detHom (middleWord k)
lemma middleWordProj_apply {α : Type u} [DecidableEq α] (T : List α) (k : ℕ)
    (g : {x : TextExpr T // exprLen x = 2 * k + 1}) (w : {x : TextExpr T // exprLen x = 1}) :
    (middleWordProj T k).toMatrix g w = if middleWord k g = w then 1 else 0 := by rfl

/-- `π_{2k+1}` sends `g⁻ w g⁺` to `w` with probability `1`. -/
lemma middleWordProj_of_append {α : Type u} [DecidableEq α] (T : List α) (k : ℕ)
    (g : {x : TextExpr T // exprLen x = 2 * k + 1}) (w : {x : TextExpr T // exprLen x = 1})
    {gMinus gPlus : List α} (hMinus : gMinus.length = k)
    (hg : g.1.val = gMinus ++ w.1.val ++ gPlus) : (middleWordProj T k).toMatrix g w = 1 := by
  rw [middleWordProj_apply]
  exact ite_eq_left_iff.mpr fun hne => False.elim (hne (middleWord_of_append hMinus hg))

/-- Middle-word fiber `π_{2k+1}^{-1}(w) ⊆ L_T^{2k+1}` (L414). -/
def middleWordFiber {α : Type*} (T : List α) (k : ℕ)
    (w : {x : TextExpr T // exprLen x = 1}) : Set {x : TextExpr T // exprLen x = 2 * k + 1} :=
  {g | middleWord k g = w}
@[simp] lemma mem_middleWordFiber {α : Type*} (T : List α) (k : ℕ)
    (w : {x : TextExpr T // exprLen x = 1}) (g : {x : TextExpr T // exprLen x = 2 * k + 1}) :
    g ∈ middleWordFiber T k w ↔ middleWord k g = w := Iff.rfl

/-- Characterization of `π_{2k+1}^{-1}(w)` as expressions `g⁻ w g⁺` with `ℓ(g⁻) = ℓ(g⁺) = k`. -/
theorem mem_middleWordFiber_iff_exists_context {α : Type*} (T : List α) (k : ℕ)
    (w : {x : TextExpr T // exprLen x = 1}) (g : {x : TextExpr T // exprLen x = 2 * k + 1}) :
    g ∈ middleWordFiber T k w ↔ ∃ gMinus gPlus : List α,
      gMinus.length = k ∧ gPlus.length = k ∧ g.1.val = gMinus ++ w.1.val ++ gPlus := by
  refine ⟨fun hg => ?_, fun ⟨_, _, hMinus, _, hval⟩ =>
    (mem_middleWordFiber T k w g).mpr (middleWord_of_append hMinus hval)⟩
  have hglen : g.1.val.length = 2 * k + 1 := by rw [← exprLen_def]; exact g.2
  have hk : k < g.1.val.length := by omega
  refine ⟨g.1.val.take k, g.1.val.drop (k + 1), by simp [hglen]; omega, by simp [hglen]; omega, ?_⟩
  have hwval : w.1.val = [g.1.val[k]] := by
    rw [← (mem_middleWordFiber T k w g).mp hg, middleWord_val]
  rw [hwval, List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hk,
    List.take_append_drop]

/-- `n`-gram right-extension matrix `L_T^n → L_T^{n+1}` (Example 3.1(1), L429-430). -/
noncomputable def ngramExtendMatrix {α : Type*} [DecidableEq α] (T : List α) (n : ℕ) :
    ProbMatrix {g : TextExpr T // exprLen g = n} {t : TextExpr T // exprLen t = n + 1} where
  toMatrix := Matrix.of fun g t =>
    if g.1.val <+: t.1.val then (empiricalCondProb t.1 g.1 : ℝ) else 0
  nonneg _ _ := by dsimp; split_ifs <;> [exact unitInterval.nonneg _; norm_num]
  le_one _ _ := by dsimp; split_ifs <;> [exact unitInterval.le_one _; norm_num]
@[simp] lemma ngramExtendMatrix_apply {α : Type*} [DecidableEq α] (T : List α) (n : ℕ)
    (g : {g : TextExpr T // exprLen g = n}) (t : {t : TextExpr T // exprLen t = n + 1}) :
    (ngramExtendMatrix T n).toMatrix g t =
      if g.1.val <+: t.1.val then (empiricalCondProb t.1 g.1 : ℝ) else 0 := by rfl

/-- Total context count `∑_{v ∈ L_T^1} C(g⁻ v g⁺)` for a `(2k+1)`-gram `g` (Eq. `eq:pw2v`). -/
noncomputable def cbowContextCount {α : Type*} [DecidableEq α] (T : List α) (k : ℕ)
    (g : {x : TextExpr T // exprLen x = 2 * k + 1}) : ℕ :=
  let _ : Fintype {v : TextExpr T // exprLen v = 1} := Fintype.ofFinite _
  ∑ v : {v : TextExpr T // exprLen v = 1},
    occCount T (g.1.val.take k ++ v.1.val ++ g.1.val.drop (k + 1))

lemma occCount_le_cbowContextCount {α : Type*} [DecidableEq α] (T : List α) (k : ℕ)
    (g : {x : TextExpr T // exprLen x = 2 * k + 1}) :
    occCount T g.1.val ≤ cbowContextCount T k g := by
  let _ : Fintype {v : TextExpr T // exprLen v = 1} := Fintype.ofFinite _
  have hk : k < g.1.val.length := by rw [← exprLen_def, g.2]; omega
  have heq : g.1.val.take k ++ (middleWord k g).1.val ++ g.1.val.drop (k + 1) = g.1.val := by
    rw [middleWord_val, List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hk,
      List.take_append_drop]
  have hle := Finset.single_le_sum (f := fun v : {v : TextExpr T // exprLen v = 1} =>
    occCount T (g.1.val.take k ++ v.1.val ++ g.1.val.drop (k + 1)))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (middleWord k g))
  rw [heq] at hle; exact hle

/-- Conditional probability `p(w | g^±)` of Eq. `eq:pw2v` for `g ∈ π_{2k+1}^{-1}(w)`. -/
noncomputable def cbowProb {α : Type*} [DecidableEq α] (T : List α) (k : ℕ)
    (g : {x : TextExpr T // exprLen x = 2 * k + 1}) : ℝ :=
  (occCount T g.1.val : ℝ) / (cbowContextCount T k g : ℝ)

/-- Fiber morphism `P_w : {w} → π_{2k+1}^{-1}(w)` using `cbowProb` (Example 3.1(2), L434). -/
noncomputable def fiberMatrix {α : Type*} [DecidableEq α] (T : List α) (k : ℕ)
    (w : {x : TextExpr T // exprLen x = 1}) :
    ProbMatrix {v : {x : TextExpr T // exprLen x = 1} // v = w}
      {g : {x : TextExpr T // exprLen x = 2 * k + 1} // g ∈ middleWordFiber T k w} where
  toMatrix := Matrix.of fun _ g => cbowProb T k g.1
  nonneg _ _ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  le_one _ g := div_le_one_of_le₀
    (Nat.cast_le.mpr (occCount_le_cbowContextCount T k g.1)) (Nat.cast_nonneg _)

/-- Aggregated fiber matrix over all words `w ∈ L_T^1` (Example 3.1(2), Eq. `eq:fibers`). -/
noncomputable def aggregateFiberMatrix {α : Type*} [DecidableEq α] (T : List α) (k : ℕ) :
    ProbMatrix {w : TextExpr T // exprLen w = 1}
      (Σ w : {w : TextExpr T // exprLen w = 1},
        {g : {x : TextExpr T // exprLen x = 2 * k + 1} // g ∈ middleWordFiber T k w}) where
  toMatrix := Matrix.of fun w p => if w = p.1 then cbowProb T k p.2.1 else 0
  nonneg _ _ := by
    dsimp; split_ifs <;> [exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _); norm_num]
  le_one _ p := by
    dsimp; split_ifs
    · exact div_le_one_of_le₀
        (Nat.cast_le.mpr (occCount_le_cbowContextCount T k p.2.1)) (Nat.cast_nonneg _)
    · norm_num

/-- Disjoint union of middle-word fibers `⨆_w π_{2k+1}^{-1}(w)` identifies with `L_T^{2k+1}`. -/
def sigmaMiddleWordFiberEquiv {α : Type*} (T : List α) (k : ℕ) :
    (Σ w : {w : TextExpr T // exprLen w = 1},
      {g : {x : TextExpr T // exprLen x = 2 * k + 1} // g ∈ middleWordFiber T k w}) ≃
      {g : TextExpr T // exprLen g = 2 * k + 1} where
  toFun p := p.2.1
  invFun g := ⟨middleWord k g, ⟨g, rfl⟩⟩
  left_inv p := by
    rcases p with ⟨w, ⟨g, hg⟩⟩
    have hw : middleWord k g = w := (mem_middleWordFiber T k w g).mp hg; subst hw; rfl
  right_inv _ := rfl

end PaperConstructions

section PTAndRefutations

/-- Identity probabilistic matrix `1 : ProbMatrix X X`. -/
def idProbMatrix (X : Type*) [DecidableEq X] : ProbMatrix X X where
  toMatrix := (1 : Matrix X X ℝ)
  nonneg _ _ := by simp only [Matrix.one_apply]; split_ifs <;> norm_num
  le_one _ _ := by simp only [Matrix.one_apply]; split_ifs <;> norm_num
@[simp] lemma idProbMatrix_toMatrix (X : Type*) [DecidableEq X] :
    (idProbMatrix X).toMatrix = (1 : Matrix X X ℝ) := by rfl

private noncomputable def ptScaledComp {X Y Z : Type*} [Fintype Y] [Fintype Z]
    (f : ProbMatrix X Y) (g : ProbMatrix Y Z) (s : X → ℝ)
    (hs : ∀ i j, (f.toMatrix * g.toMatrix) i j ≤ s i)
    (hsS : ∀ i, IsRectRowStochastic f.toMatrix → IsRectRowStochastic g.toMatrix → s i = 1) :
    ProbMatrix X Z :=
  let _ := Classical.propDecidable
  { toMatrix := Matrix.of fun i j =>
      if IsRectRowStochastic f.toMatrix ∧ IsRectRowStochastic g.toMatrix
      then (f.toMatrix * g.toMatrix) i j
      else ((Nat.ceil (s i) : ℕ) : ℝ)⁻¹ * (f.toMatrix * g.toMatrix) i j
    nonneg i j := by
      have hnn : 0 ≤ (f.toMatrix * g.toMatrix) i j :=
        Finset.sum_nonneg fun k _ => mul_nonneg (f.nonneg i k) (g.nonneg k j)
      rw [Matrix.of_apply]; split_ifs
      · exact hnn
      · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) hnn
    le_one i j := by
      rw [Matrix.of_apply]; split_ifs with h
      · exact (hs i j).trans (le_of_eq (hsS i h.1 h.2))
      · rw [inv_mul_eq_div]
        exact div_le_one_of_le₀ ((hs i j).trans (Nat.le_ceil _)) (Nat.cast_nonneg _) }

/-- Paper's `\P_T` composition (literal Appendix A Eq. `eq:def:compmorphceilA`, L1048):
if both `f, g` are row-stochastic then `f * g`; otherwise row `i` is divided by `⌈∑ k, f i k⌉₊`. -/
noncomputable def ptComp {X Y Z : Type*} [Fintype Y] [Fintype Z]
    (f : ProbMatrix X Y) (g : ProbMatrix Y Z) : ProbMatrix X Z :=
  ptScaledComp f g (fun i => ∑ k : Y, f.toMatrix i k)
    (fun i j => (Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (g.le_one k j) (f.nonneg i k)).trans (by simp))
    (fun i hf _ => ((isRectRowStochastic_iff _).mp hf).2 i)
lemma ptComp_apply {X Y Z : Type*} [Fintype Y] [Fintype Z]
    (f : ProbMatrix X Y) (g : ProbMatrix Y Z) (i : X) (j : Z) :
    (ptComp f g).toMatrix i j =
      ((Nat.ceil (∑ k : Y, f.toMatrix i k) : ℕ) : ℝ)⁻¹ * (f.toMatrix * g.toMatrix) i j := by
  let _ := Classical.propDecidable
  dsimp only [ptComp, ptScaledComp, Matrix.of_apply]; split_ifs with h
  · simp [((isRectRowStochastic_iff _).mp h.1).2 i]
  · rfl
lemma ptComp_of_rowStochastic {X Y Z : Type*} [Fintype Y] [Fintype Z]
    {f : ProbMatrix X Y} {g : ProbMatrix Y Z} (hf : IsRectRowStochastic f.toMatrix) :
    (ptComp f g).toMatrix = f.toMatrix * g.toMatrix := by
  ext i j; rw [ptComp_apply, ((isRectRowStochastic_iff _).mp hf).2 i]; simp

/-- Alternate `\P_T` composition (`ptCompProd`, L484): if both `f, g` are row-stochastic then
`f * g`; otherwise row `i` is divided by `⌈∑ k, (f * g) i k⌉₊`. -/
noncomputable def ptCompProd {X Y Z : Type*} [Fintype Y] [Fintype Z]
    (f : ProbMatrix X Y) (g : ProbMatrix Y Z) : ProbMatrix X Z :=
  ptScaledComp f g (fun i => ∑ k : Z, (f.toMatrix * g.toMatrix) i k)
    (fun i j => Finset.single_le_sum (fun k _ =>
      Finset.sum_nonneg fun m _ => mul_nonneg (f.nonneg i m) (g.nonneg m k)) (Finset.mem_univ j))
    (fun i hf hg => ((isRectRowStochastic_iff _).mp (isRectRowStochastic_mul hf hg)).2 i)
lemma ptCompProd_apply {X Y Z : Type*} [Fintype Y] [Fintype Z]
    (f : ProbMatrix X Y) (g : ProbMatrix Y Z) (i : X) (j : Z) :
    (ptCompProd f g).toMatrix i j =
      ((Nat.ceil (∑ k : Z, (f.toMatrix * g.toMatrix) i k) : ℕ) : ℝ)⁻¹ *
        (f.toMatrix * g.toMatrix) i j := by
  let _ := Classical.propDecidable
  dsimp only [ptCompProd, ptScaledComp, Matrix.of_apply]; split_ifs with h
  · simp [((isRectRowStochastic_iff _).mp (isRectRowStochastic_mul h.1 h.2)).2 i]
  · rfl

/-- Semantic space on text `T`: an endomorphism of `L_T^1` in `\P_T` (Definition 3.9, L554). -/
abbrev SemanticSpace {α : Type*} (T : List α) : Type _ :=
  ProbMatrix {w : TextExpr T // exprLen w = 1} {w : TextExpr T // exprLen w = 1}

/-- `k`-fold iteration of a semantic space under `\P_T` composition (Example 3.8, L544). -/
noncomputable def semanticTelephone {α : Type*} [DecidableEq α] {T : List α}
    (f : SemanticSpace T) : ℕ → SemanticSpace T
  | 0 => idProbMatrix {w : TextExpr T // exprLen w = 1}
  | k + 1 =>
    let _ : Fintype {w : TextExpr T // exprLen w = 1} := Fintype.ofFinite _
    ptComp f (semanticTelephone f k)

/-- For a row-stochastic semantic space `f`, `k`-step semantic telephone equals `f^k`. -/
theorem semanticTelephone_of_rowStochastic {α : Type*} [DecidableEq α] {T : List α}
    {f : SemanticSpace T}
    (hf : let _ : Fintype {w : TextExpr T // exprLen w = 1} := Fintype.ofFinite _
      IsRectRowStochastic f.toMatrix) :
    ∀ k : ℕ,
      let _ : Fintype {w : TextExpr T // exprLen w = 1} := Fintype.ofFinite _
      (semanticTelephone f k).toMatrix = f.toMatrix ^ k ∧
        IsRectRowStochastic (semanticTelephone f k).toMatrix := by
  let _ : Fintype {w : TextExpr T // exprLen w = 1} := Fintype.ofFinite _
  intro k; induction k with
  | zero => exact ⟨by simp [semanticTelephone, pow_zero], isRectRowStochastic_one⟩
  | succ k ih =>
    change (ptComp f (semanticTelephone f k)).toMatrix = f.toMatrix ^ (k + 1) ∧
      IsRectRowStochastic (ptComp f (semanticTelephone f k)).toMatrix
    rw [ptComp_of_rowStochastic hf, ih.1, ← pow_succ']
    exact ⟨rfl, by rw [pow_succ', ← ih.1]; exact isRectRowStochastic_mul hf ih.2⟩

/-- Paper's tensor product on objects in `\P_T` (L444): `{z ∈ X_T | ∃ x ∈ X, ∃ y ∈ Y, z = xy}`
when nonempty, and `{eosExpr T}` (`L_T^0`) otherwise. -/
noncomputable def ptTensorObj {α : Type*} (T : List α)
    (X Y : Set (TextExpr T)) : Set (TextExpr T) :=
  let _ := Classical.propDecidable
  let S : Set (TextExpr T) := {z | ∃ x ∈ X, ∃ y ∈ Y, z.val = x.val ++ y.val}
  if S.Nonempty then S else {eosExpr T}
lemma ptTensorObj_of_nonempty {α : Type*} (T : List α) {X Y : Set (TextExpr T)}
    (h : {z : TextExpr T | ∃ x ∈ X, ∃ y ∈ Y, z.val = x.val ++ y.val}.Nonempty) :
    ptTensorObj T X Y = {z : TextExpr T | ∃ x ∈ X, ∃ y ∈ Y, z.val = x.val ++ y.val} := by
  let _ := Classical.propDecidable; exact ite_eq_left_iff.mpr fun h' => absurd h h'
lemma ptTensorObj_of_empty {α : Type*} (T : List α) {X Y : Set (TextExpr T)}
    (h : ¬ {z : TextExpr T | ∃ x ∈ X, ∃ y ∈ Y, z.val = x.val ++ y.val}.Nonempty) :
    ptTensorObj T X Y = {eosExpr T} := by
  let _ := Classical.propDecidable; exact ite_eq_right_iff.mpr fun h' => absurd h' h

private lemma ptTensor_graded_set_eq {α : Type*} (T : List α) (k m : ℕ) :
    {z : TextExpr T | ∃ x ∈ gradedPiece T k, ∃ y ∈ gradedPiece T m, z.val = x.val ++ y.val} =
      gradedPiece T (k + m) := by
  ext z; simp only [Set.mem_ofPred_eq, mem_gradedPiece, exprLen_def]
  refine ⟨fun ⟨x, hx, y, hy, hz⟩ => by rw [hz, List.length_append, hx, hy], fun hz => ?_⟩
  have hxinf : z.val.take k <:+: T := (List.take_prefix k z.val).isInfix.trans z.isInfix
  have hyinf : z.val.drop k <:+: T := (List.drop_suffix k z.val).isInfix.trans z.isInfix
  refine ⟨⟨z.val.take k, hxinf⟩, by simp [hz], ⟨z.val.drop k, hyinf⟩, by simp [hz],
    (List.take_append_drop k z.val).symm⟩

/-- Example 3.2(1): when `L_T^{k+m}` is nonempty, `L_T^k ⊗ L_T^m = L_T^{k+m}`. -/
lemma ptTensorObj_gradedPiece_of_nonempty {α : Type*} (T : List α) (k m : ℕ)
    (h : (gradedPiece T (k + m)).Nonempty) :
    ptTensorObj T (gradedPiece T k) (gradedPiece T m) = gradedPiece T (k + m) := by
  have hne : {z : TextExpr T | ∃ x ∈ gradedPiece T k, ∃ y ∈ gradedPiece T m,
      z.val = x.val ++ y.val}.Nonempty := (ptTensor_graded_set_eq T k m).symm ▸ h
  rw [ptTensorObj_of_nonempty T hne, ptTensor_graded_set_eq]

/-- Example 3.2(1): `L_T^k ⊗ L_T^m = L_T^m ⊗ L_T^k` for all `k, m`. -/
lemma ptTensorObj_gradedPiece_comm {α : Type*} (T : List α) (k m : ℕ) :
    ptTensorObj T (gradedPiece T k) (gradedPiece T m) =
      ptTensorObj T (gradedPiece T m) (gradedPiece T k) := by
  by_cases h : (gradedPiece T (k + m)).Nonempty
  · have h' : (gradedPiece T (m + k)).Nonempty := by simpa [add_comm] using h
    rw [ptTensorObj_gradedPiece_of_nonempty T k m h,
      ptTensorObj_gradedPiece_of_nonempty T m k h', add_comm]
  · have h1 : ¬ {z : TextExpr T | ∃ x ∈ gradedPiece T k, ∃ y ∈ gradedPiece T m,
        z.val = x.val ++ y.val}.Nonempty := (ptTensor_graded_set_eq T k m).symm ▸ h
    have h2 : ¬ {z : TextExpr T | ∃ x ∈ gradedPiece T m, ∃ y ∈ gradedPiece T k,
        z.val = x.val ++ y.val}.Nonempty := by
      rw [ptTensor_graded_set_eq, add_comm]; exact h
    rw [ptTensorObj_of_empty T h1, ptTensorObj_of_empty T h2]

/-- Empty-piece caveat for Example 3.2(1): if `L_T^{k+m}` is empty (e.g. `T = [0, 1]`, `k = 1`,
`m = 2`), `ptTensorObj` returns `{eosExpr T} ≠ gradedPiece T (k + m)`. -/
lemma ptTensorObj_gradedPiece_empty_caveat :
    let T : List (Fin 2) := [0, 1]
    gradedPiece T (1 + 2) = ∅ ∧
      ptTensorObj T (gradedPiece T 1) (gradedPiece T 2) = {eosExpr T} := by
  intro T
  have he : gradedPiece T (1 + 2) = ∅ := by
    ext z; simp only [mem_gradedPiece, exprLen_def, Set.mem_empty_iff_false, iff_false]
    have hl := z.isInfix.length_le; have hT : T.length = 2 := rfl; omega
  refine ⟨he, ptTensorObj_of_empty T ?_⟩
  rw [ptTensor_graded_set_eq, he]; exact Set.not_nonempty_empty

/-- Example 3.2(3): for any nonempty `X`, `X ⊗ L_T^0 = X` and `L_T^0 ⊗ X = X`. -/
lemma ptTensorObj_gradedPiece_zero {α : Type*} (T : List α) {X : Set (TextExpr T)}
    (hX : X.Nonempty) :
    ptTensorObj T X (gradedPiece T 0) = X ∧ ptTensorObj T (gradedPiece T 0) X = X := by
  have hR : {z : TextExpr T | ∃ x ∈ X, ∃ y ∈ gradedPiece T 0, z.val = x.val ++ y.val} = X := by
    ext z; simp only [Set.mem_ofPred_eq, gradedPiece_zero_eq_singleton, Set.mem_singleton_iff,
      exists_eq_left, eosExpr_val, List.append_nil]
    exact ⟨fun ⟨x, hx, hz⟩ => (TextExpr.ext hz).symm ▸ hx, fun hz => ⟨z, hz, rfl⟩⟩
  have hL : {z : TextExpr T | ∃ x ∈ gradedPiece T 0, ∃ y ∈ X, z.val = x.val ++ y.val} = X := by
    ext z; simp only [Set.mem_ofPred_eq, gradedPiece_zero_eq_singleton, Set.mem_singleton_iff,
      exists_eq_left, eosExpr_val, List.nil_append]
    exact ⟨fun ⟨y, hy, hz⟩ => (TextExpr.ext hz).symm ▸ hy, fun hz => ⟨z, hz, rfl⟩⟩
  exact ⟨by rw [ptTensorObj_of_nonempty T (hR.symm ▸ hX), hR],
    by rw [ptTensorObj_of_nonempty T (hL.symm ▸ hX), hL]⟩

private noncomputable def mkProbMatrix2 (a b c d : ℝ) (ha : 0 ≤ a ∧ a ≤ 1 := by norm_num)
    (hb : 0 ≤ b ∧ b ≤ 1 := by norm_num) (hc : 0 ≤ c ∧ c ≤ 1 := by norm_num)
    (hd : 0 ≤ d ∧ d ≤ 1 := by norm_num) : ProbMatrix (Fin 2) (Fin 2) where
  toMatrix := !![a, b; c, d]
  nonneg i j := by fin_cases i <;> fin_cases j <;> simp [ha.1, hb.1, hc.1, hd.1]
  le_one i j := by fin_cases i <;> fin_cases j <;> simp [ha.2, hb.2, hc.2, hd.2]
private lemma mat2_eq {A B : Matrix (Fin 2) (Fin 2) ℝ} (h00 : A 0 0 = B 0 0)
    (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption
private lemma ptComp_fin2 (f g : ProbMatrix (Fin 2) (Fin 2)) (i j : Fin 2) :
    (ptComp f g).toMatrix i j = ((Nat.ceil (f.toMatrix i 0 + f.toMatrix i 1) : ℕ) : ℝ)⁻¹ *
      (f.toMatrix i 0 * g.toMatrix 0 j + f.toMatrix i 1 * g.toMatrix 1 j) := by
  rw [ptComp_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
private lemma ptCompProd_fin2 (f g : ProbMatrix (Fin 2) (Fin 2)) (i j : Fin 2) :
    (ptCompProd f g).toMatrix i j =
      ((Nat.ceil ((f.toMatrix i 0 * g.toMatrix 0 0 + f.toMatrix i 1 * g.toMatrix 1 0) +
        (f.toMatrix i 0 * g.toMatrix 0 1 + f.toMatrix i 1 * g.toMatrix 1 1)) : ℕ) : ℝ)⁻¹ *
      (f.toMatrix i 0 * g.toMatrix 0 j + f.toMatrix i 1 * g.toMatrix 1 j) := by
  rw [ptCompProd_apply, Fin.sum_univ_two]; simp only [Matrix.mul_apply, Fin.sum_univ_two]

/-- All-ones `2 × 2` probabilistic matrix witnessing identity failure in `\P_T`. -/
noncomputable def ptNonIdMatrix : ProbMatrix (Fin 2) (Fin 2) := mkProbMatrix2 1 1 1 1

/-- Refutation 1 of Theorem 3.7 (`thm:MonoidalCat` / `thm:MonoidalCatA`): identity fails under
both `ptComp` and `ptCompProd`. -/
theorem pt_identity_fails :
    ptComp ptNonIdMatrix (idProbMatrix (Fin 2)) ≠ ptNonIdMatrix ∧
      ptCompProd (idProbMatrix (Fin 2)) ptNonIdMatrix ≠ ptNonIdMatrix ∧
      ptCompProd ptNonIdMatrix (idProbMatrix (Fin 2)) ≠ ptNonIdMatrix := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    · have hm := congrArg (fun m => m.toMatrix 0 0) h
      first | rw [ptComp_fin2] at hm | rw [ptCompProd_fin2] at hm
      norm_num [ptNonIdMatrix, mkProbMatrix2] at hm

/-- First witness matrix for non-associativity of `ptComp`. -/
noncomputable def ptAssocF : ProbMatrix (Fin 2) (Fin 2) := mkProbMatrix2 1 (1 / 4) (1 / 4) 1
/-- Second witness matrix for non-associativity of `ptComp`. -/
noncomputable def ptAssocG : ProbMatrix (Fin 2) (Fin 2) := mkProbMatrix2 1 (1 / 4) 1 1
/-- Third witness matrix for non-associativity of `ptComp`. -/
noncomputable def ptAssocH : ProbMatrix (Fin 2) (Fin 2) := mkProbMatrix2 1 (1 / 4) (1 / 4) 1

/-- Refutation 2 of Theorem 3.7 (`thm:MonoidalCat` / `thm:MonoidalCatA`): `ptComp` is not
associative even on strictly positive unit-diagonal probabilistic matrices. -/
theorem pt_comp_assoc_fails :
    (∀ i j, 0 < ptAssocF.toMatrix i j ∧ 0 < ptAssocG.toMatrix i j ∧
      0 < ptAssocH.toMatrix i j) ∧
    (∀ i, ptAssocF.toMatrix i i = 1 ∧ ptAssocG.toMatrix i i = 1 ∧
      ptAssocH.toMatrix i i = 1) ∧
    ptComp (ptComp ptAssocF ptAssocG) ptAssocH ≠
      ptComp ptAssocF (ptComp ptAssocG ptAssocH) := by
  have hc78 : Nat.ceil ((7 / 8 : ℝ)) = 1 := (Nat.ceil_eq_iff (by norm_num)).mpr (by norm_num)
  have hc54 : Nat.ceil ((5 / 4 : ℝ)) = 2 := (Nat.ceil_eq_iff (by norm_num)).mpr (by norm_num)
  have hfg : (ptComp ptAssocF ptAssocG).toMatrix = !![(5 / 8 : ℝ), 1 / 4; 5 / 8, 17 / 32] := by
    refine mat2_eq ?_ ?_ ?_ ?_ <;>
      (rw [ptComp_fin2]; norm_num [ptAssocF, ptAssocG, mkProbMatrix2, hc54])
  have hgh : (ptComp ptAssocG ptAssocH).toMatrix = !![(17 / 32 : ℝ), 1 / 4; 5 / 8, 5 / 8] := by
    refine mat2_eq ?_ ?_ ?_ ?_ <;>
      (rw [ptComp_fin2]; norm_num [ptAssocG, ptAssocH, mkProbMatrix2, hc54])
  have hlhs : (ptComp (ptComp ptAssocF ptAssocG) ptAssocH).toMatrix 0 0 = 11 / 16 := by
    rw [ptComp_fin2, hfg]; norm_num [ptAssocH, mkProbMatrix2, hc78]
  have hrhs : (ptComp ptAssocF (ptComp ptAssocG ptAssocH)).toMatrix 0 0 = 11 / 32 := by
    rw [ptComp_fin2, hgh]; norm_num [ptAssocF, mkProbMatrix2, hc54]
  refine ⟨fun i j => by fin_cases i <;> fin_cases j <;> norm_num [ptAssocF, ptAssocG, ptAssocH,
    mkProbMatrix2], fun i => by fin_cases i <;> norm_num [ptAssocF, ptAssocG, ptAssocH,
    mkProbMatrix2], fun h => ?_⟩
  have := congrArg (fun m => m.toMatrix 0 0) h; linarith

/-- First witness matrix for non-associativity of `ptCompProd`. -/
noncomputable def ptProdAssocF : ProbMatrix (Fin 2) (Fin 2) := mkProbMatrix2 1 1 (1 / 2) 1
/-- Second witness matrix for non-associativity of `ptCompProd`. -/
noncomputable def ptProdAssocG : ProbMatrix (Fin 2) (Fin 2) := mkProbMatrix2 1 (1 / 4) (1 / 4) 1
/-- Third witness matrix for non-associativity of `ptCompProd`. -/
noncomputable def ptProdAssocH : ProbMatrix (Fin 2) (Fin 2) := mkProbMatrix2 1 (1 / 4) (1 / 4) 1

/-- Refutation 3 of Theorem 3.7 (`thm:MonoidalCat` / `thm:MonoidalCatA`): `ptCompProd` is also
not associative even on strictly positive unit-diagonal probabilistic matrices. -/
theorem pt_compProd_assoc_fails :
    (∀ i j, 0 < ptProdAssocF.toMatrix i j ∧ 0 < ptProdAssocG.toMatrix i j ∧
      0 < ptProdAssocH.toMatrix i j) ∧
    (∀ i, ptProdAssocF.toMatrix i i = 1 ∧ ptProdAssocG.toMatrix i i = 1 ∧
      ptProdAssocH.toMatrix i i = 1) ∧
    ptCompProd (ptCompProd ptProdAssocF ptProdAssocG) ptProdAssocH ≠
      ptCompProd ptProdAssocF (ptCompProd ptProdAssocG ptProdAssocH) := by
  have hc52 : Nat.ceil ((5 / 2 : ℝ)) = 3 := (Nat.ceil_eq_iff (by norm_num)).mpr (by norm_num)
  have hc158 : Nat.ceil ((15 / 8 : ℝ)) = 2 := (Nat.ceil_eq_iff (by norm_num)).mpr (by norm_num)
  have hc2524 : Nat.ceil ((25 / 24 : ℝ)) = 2 := (Nat.ceil_eq_iff (by norm_num)).mpr (by norm_num)
  have hc2516 : Nat.ceil ((25 / 16 : ℝ)) = 2 := (Nat.ceil_eq_iff (by norm_num)).mpr (by norm_num)
  have hc7532 : Nat.ceil ((75 / 32 : ℝ)) = 3 := (Nat.ceil_eq_iff (by norm_num)).mpr (by norm_num)
  have hfg : (ptCompProd ptProdAssocF ptProdAssocG).toMatrix =
      !![(5 / 12 : ℝ), 5 / 12; 3 / 8, 9 / 16] := by
    refine mat2_eq ?_ ?_ ?_ ?_ <;>
      (rw [ptCompProd_fin2]; norm_num [ptProdAssocF, ptProdAssocG, mkProbMatrix2, hc52, hc158])
  have hgh : (ptCompProd ptProdAssocG ptProdAssocH).toMatrix =
      !![(17 / 32 : ℝ), 1 / 4; 1 / 4, 17 / 32] := by
    refine mat2_eq ?_ ?_ ?_ ?_ <;>
      (rw [ptCompProd_fin2]; norm_num [ptProdAssocG, ptProdAssocH, mkProbMatrix2, hc2516])
  have hlhs :
      (ptCompProd (ptCompProd ptProdAssocF ptProdAssocG) ptProdAssocH).toMatrix 0 0 = 25 / 96 := by
    rw [ptCompProd_fin2, hfg]; norm_num [ptProdAssocH, mkProbMatrix2, hc2524]
  have hrhs :
      (ptCompProd ptProdAssocF (ptCompProd ptProdAssocG ptProdAssocH)).toMatrix 0 0 = 25 / 64 := by
    rw [ptCompProd_fin2, hgh]; norm_num [ptProdAssocF, mkProbMatrix2, hc7532, hc2516]
  refine ⟨fun i j => by fin_cases i <;> fin_cases j <;> norm_num [ptProdAssocF, ptProdAssocG,
    ptProdAssocH, mkProbMatrix2], fun i => by fin_cases i <;> norm_num [ptProdAssocF, ptProdAssocG,
    ptProdAssocH, mkProbMatrix2], fun h => ?_⟩
  have := congrArg (fun m => m.toMatrix 0 0) h; linarith

/-- Witness text `T = [0, 2, 3, 1, 2, 3, 4]` for tensor-product non-associativity in `\P_T`. -/
def ptCounterText : List (Fin 5) := [0, 2, 3, 1, 2, 3, 4]
private def ptExpr0 : TextExpr ptCounterText := ⟨[0], ⟨[], [2, 3, 1, 2, 3, 4], rfl⟩⟩
private def ptExpr1 : TextExpr ptCounterText := ⟨[1], ⟨[0, 2, 3], [2, 3, 4], rfl⟩⟩
private def ptExpr2 : TextExpr ptCounterText := ⟨[2], ⟨[0], [3, 1, 2, 3, 4], rfl⟩⟩
private def ptExpr4 : TextExpr ptCounterText := ⟨[4], ⟨[0, 2, 3, 1, 2, 3], [], rfl⟩⟩
private def ptExpr02 : TextExpr ptCounterText := ⟨[0, 2], ⟨[], [3, 1, 2, 3, 4], rfl⟩⟩
private def ptExpr12 : TextExpr ptCounterText := ⟨[1, 2], ⟨[0, 2, 3], [3, 4], rfl⟩⟩

/-- First witness subset `X = {[0], [1]}`. -/
def ptCounterX : Set (TextExpr ptCounterText) := {ptExpr0, ptExpr1}
/-- Second witness subset `Y = {[2]}`. -/
def ptCounterY : Set (TextExpr ptCounterText) := {ptExpr2}
/-- Third witness subset `Z = {[4]}`. -/
def ptCounterZ : Set (TextExpr ptCounterText) := {ptExpr4}

lemma ptTensorObj_left_assoc_eq :
    ptTensorObj ptCounterText (ptTensorObj ptCounterText ptCounterX ptCounterY) ptCounterZ =
      {eosExpr ptCounterText} := by
  have hxy : ptTensorObj ptCounterText ptCounterX ptCounterY = {ptExpr02, ptExpr12} := by
    rw [ptTensorObj_of_nonempty ptCounterText ⟨ptExpr02, ptExpr0, Or.inl rfl, ptExpr2, rfl, rfl⟩]
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      ptCounterX, ptCounterY]
    refine ⟨fun ⟨x, hx, y, hy, hz⟩ => ?_, ?_⟩
    · rcases hx with rfl | rfl <;> subst hy <;> [left; right] <;> exact TextExpr.ext hz
    · rintro (rfl | rfl)
      · exact ⟨ptExpr0, Or.inl rfl, ptExpr2, rfl, rfl⟩
      · exact ⟨ptExpr1, Or.inr rfl, ptExpr2, rfl, rfl⟩
  have h024 : ¬ ([0, 2, 4] : List (Fin 5)) <:+: ptCounterText := by
    rw [← occCount_pos_iff_isInfix, occCount_def]; decide
  have h124 : ¬ ([1, 2, 4] : List (Fin 5)) <:+: ptCounterText := by
    rw [← occCount_pos_iff_isInfix, occCount_def]; decide
  rw [hxy]; apply ptTensorObj_of_empty
  rintro ⟨z, u, hu | hu, w, hw, hz⟩ <;> subst hu hw
  · exact h024 (by rw [show ([0, 2, 4] : List (Fin 5)) = z.val from hz.symm]; exact z.isInfix)
  · exact h124 (by rw [show ([1, 2, 4] : List (Fin 5)) = z.val from hz.symm]; exact z.isInfix)

lemma ptTensorObj_right_assoc_eq :
    ptTensorObj ptCounterText ptCounterX (ptTensorObj ptCounterText ptCounterY ptCounterZ) =
      ptCounterX := by
  have h24 : ¬ ([2, 4] : List (Fin 5)) <:+: ptCounterText := by
    rw [← occCount_pos_iff_isInfix, occCount_def]; decide
  have hyz : ptTensorObj ptCounterText ptCounterY ptCounterZ = {eosExpr ptCounterText} := by
    apply ptTensorObj_of_empty; rintro ⟨z, y, hy, w, hw, hz⟩; subst hy hw
    exact h24 (by rw [show ([2, 4] : List (Fin 5)) = z.val from hz.symm]; exact z.isInfix)
  rw [hyz, ptTensorObj_of_nonempty ptCounterText
    ⟨ptExpr0, ptExpr0, Or.inl rfl, eosExpr _, rfl, by simp⟩]
  ext z; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun ⟨x, hx, y, hy, hz⟩ => ?_, fun hz => ⟨z, hz, eosExpr _, rfl, by simp⟩⟩
  subst hy; rwa [show z = x from TextExpr.ext (by simpa using hz)]

/-- No `1 × 2` and `2 × 1` matrices factor the `2 × 2` identity under arbitrary row rescaling. -/
theorem no_rowRescaled_factorization_fin1_fin2 :
    ¬ ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ) (c : Fin 2 → ℝ),
      (∀ i, 0 < c i) ∧ (fun i j => c i * (B * A) i j) = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rintro ⟨A, B, c, _, h⟩
  have h00 : c 0 * (B 0 0 * A 0 0) = 1 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun h 0) 0
  have h01 : c 0 * (B 0 0 * A 0 1) = 0 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun h 0) 1
  have h11 : c 1 * (B 1 0 * A 0 1) = 1 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun h 1) 1
  have ha01 : A 0 1 = 0 := (mul_eq_zero.mp (by rw [mul_assoc]; exact h01)).resolve_left
    (mul_ne_zero (fun hc => by simp [hc] at h00) (fun hb => by simp [hb] at h00))
  simp [ha01] at h11

/-- Refutation 4 of Theorem 3.7 (`thm:MonoidalCat` / `thm:MonoidalCatA`): tensor associativity
fails (`card = 1` vs `card = 2`) and cannot hold even up to isomorphism under any row-rescaled
matrix multiplication. -/
theorem pt_tensor_assoc_fails_even_up_to_iso :
    ptTensorObj ptCounterText (ptTensorObj ptCounterText ptCounterX ptCounterY) ptCounterZ =
        {eosExpr ptCounterText} ∧
      ptTensorObj ptCounterText ptCounterX (ptTensorObj ptCounterText ptCounterY ptCounterZ) =
        ptCounterX ∧
      Nat.card {z : TextExpr ptCounterText //
        z ∈ ptTensorObj ptCounterText (ptTensorObj ptCounterText ptCounterX ptCounterY)
          ptCounterZ} = 1 ∧
      Nat.card {z : TextExpr ptCounterText //
        z ∈ ptTensorObj ptCounterText ptCounterX
          (ptTensorObj ptCounterText ptCounterY ptCounterZ)} = 2 ∧
      ¬ ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ) (c : Fin 2 → ℝ),
        (∀ i, 0 < c i) ∧ (fun i j => c i * (B * A) i j) = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have h01 : ptExpr0 ≠ ptExpr1 := fun h => by
    have := congrArg TextExpr.val h; simp [ptExpr0, ptExpr1] at this
  refine ⟨ptTensorObj_left_assoc_eq, ptTensorObj_right_assoc_eq, ?_, ?_,
    no_rowRescaled_factorization_fin1_fin2⟩
  · rw [ptTensorObj_left_assoc_eq, Nat.card_coe_set_eq, Set.ncard_singleton]
  · rw [ptTensorObj_right_assoc_eq, ptCounterX, Nat.card_coe_set_eq, Set.ncard_pair h01]

/-- Non-vacuity check: the witness text, expression subsets, probabilistic matrices, and
row-stochastic Markov objects used in Section 3 are all genuinely nonempty and well-typed. -/
theorem probabilisticCategory_nonvacuous :
    ptCounterText.length = 7 ∧ ptCounterX.Nonempty ∧ ptCounterY.Nonempty ∧ ptCounterZ.Nonempty ∧
      (∀ i j, 0 ≤ ptNonIdMatrix.toMatrix i j ∧ ptNonIdMatrix.toMatrix i j ≤ 1) ∧
      Nonempty (gradedPieceObj ptCounterText 1 ⟶ gradedPieceObj ptCounterText 1) :=
  ⟨rfl, ⟨ptExpr0, Or.inl rfl⟩, ⟨ptExpr2, rfl⟩, ⟨ptExpr4, rfl⟩,
    fun i j => ⟨ptNonIdMatrix.nonneg i j, ptNonIdMatrix.le_one i j⟩,
    ⟨𝟙 (gradedPieceObj ptCounterText 1)⟩⟩

end PTAndRefutations

end Papers.arxiv_2508_20701
