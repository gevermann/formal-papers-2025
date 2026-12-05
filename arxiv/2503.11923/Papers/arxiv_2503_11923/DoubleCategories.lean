module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis J. Diaz-Diaz, Isaías F.
   de-la-Fuente-Jimenez, Teresa I. Hoekstra-Mendoza, Miguel E. Licona-Velázquez, Victoria
   Terrones-Segura, "Bikernels by monochromatic paths", arXiv:2503.11923 (v1),
   https://arxiv.org/abs/2503.11923. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11923.Basic
public import Mathlib.CategoryTheory.Category.Basic
public import PaperLib.CategoryTheory.HigherDimensional.DoubleCategory

/-!
# Double Categories, Augmentations, and Bikernels (Section 2)

This module formalizes Section 2 (`\label{cat}`) of *Bikernels by monochromatic paths* by
Dennis J. Diaz-Diaz, Isaías F. de-la-Fuente-Jimenez, Teresa I. Hoekstra-Mendoza, Miguel E.
Licona-Velázquez, and Victoria Terrones-Segura (`arXiv:2503.11923v1`), proving every claim under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib` and
`PaperLib` carriers:

1. **Categories and the category `BiGra` (Definition 7, `\label{deficat}`)**:
   - Reuses canonical `CategoryTheory.Category` and `CategoryTheory.SmallCategory`, proving that
     every category induces a reflexive and transitive reachability digraph `catToDigraph`.
   - Defines color-preserving bicolored digraph morphisms `BicoloredDigraph.Hom` and equips `BiGra`
     with `CategoryTheory.Category BiGra`, instantiated with concrete morphisms on `fig1Digraph`,
     `noBikernelFig3Digraph`, and explicit bicolored grids.
2. **Small double categories and their four underlying categories (Definition 8,
   `\label{doblesmall}`)**:
   - Reuses canonical `CategoryTheory.StrictDoubleCategory` and constructs all four category
     structures of Definition 8: the vertical category `D`, the horizontal category `HorCat D`,
     the vertical square category `HorSqObj D` (under `vCompSq`), and the horizontal square
     category `VerSqObj D` (under `hCompSq`), all specializing to `SmallCategory` on
     `SquareDouble C` for `[SmallCategory C]`.
   - Defines `strictDoubleToBicoloredDigraph D` matching the TikZ diagram of Definition 8 (blue =
     color `1` = vertical morphisms `x ⟶ y`, red = color `2` = horizontal proarrows `Pro x y`)
     and proves reflexivity and transitivity of both color subdigraphs and both square digraphs.
3. **Augmentations, pointed categories, and Theorem 10**:
   - Formalizes the intended unique-pair augmentation (`IsUniquePairAugmentation`), pointed
     augmentations (`IsPointedAugmentation`), and the literal reading (`IsLiteralAugmentation`),
     proving Theorem 10 under both readings and separating all variants on `SquareDouble`.

## Main declarations

- `Papers.«arxiv-2503.11923».catToDigraph`, `Papers.«arxiv-2503.11923».BicoloredDigraph.Hom`,
  `Papers.«arxiv-2503.11923».BiGra`, `Papers.«arxiv-2503.11923».instCategoryBiGra`
- `Papers.«arxiv-2503.11923».HorCat`, `Papers.«arxiv-2503.11923».HorSqObj`,
  `Papers.«arxiv-2503.11923».HorSqHom`, `Papers.«arxiv-2503.11923».VerSqObj`,
  `Papers.«arxiv-2503.11923».VerSqHom`
- `Papers.«arxiv-2503.11923».strictDoubleToBicoloredDigraph`
- `Papers.«arxiv-2503.11923».IsUniquePairAugmentation`,
  `Papers.«arxiv-2503.11923».IsPointedAugmentation`,
  `Papers.«arxiv-2503.11923».IsLiteralAugmentation`
- `Papers.«arxiv-2503.11923».IsUniquePairAugmentation.isBikernel`,
  `Papers.«arxiv-2503.11923».IsUniquePairAugmentation.hasBikernel`,
  `Papers.«arxiv-2503.11923».IsPointedAugmentation.hasBikernel`,
  `Papers.«arxiv-2503.11923».IsLiteralAugmentation.isBikernel_singleton`,
  `Papers.«arxiv-2503.11923».IsLiteralAugmentation.hasBikernel`

## Source correspondence

- Formalized version: `arXiv:2503.11923v1` (`main.tex`).
- Section 2, Definition 7 (`\label{deficat}`, lines 632–642): `catToDigraph`,
  `BicoloredDigraph.Hom`, `BiGra`, `instCategoryBiGra`, `fig1BiGra`, `fig3BiGra`,
  `biGra_witness_laws`.
- Section 2, Definition 8 (`\label{doblesmall}`, lines 644–667): `HorCat`, `HorSqObj`, `HorSqHom`,
  `VerSqObj`, `VerSqHom`, `strictDoubleToBicoloredDigraph`.
- Section 2, Definition 9 (lines 670–676): `IsUniquePairAugmentation`, `IsPointedAugmentation`,
  `IsLiteralAugmentation`.
- Section 2, Theorem 10 (lines 680–684): `IsUniquePairAugmentation.isBikernel`,
  `IsUniquePairAugmentation.hasBikernel`, `IsPointedAugmentation.hasBikernel`,
  `IsLiteralAugmentation.isBikernel_singleton`, `IsLiteralAugmentation.hasBikernel`.
-/

public section

namespace Papers.arxiv_2503_11923

open CategoryTheory

universe w v₁ v₂ u v u'

/-! ### 1. Categories, `BiGra`, and Color-Preserving Morphisms (Definition 7) -/

section CategoryDigraph

/-- The underlying reachability digraph of a category `C`, having an arc `x → y` whenever
`Nonempty (x ⟶ y)`. -/
def catToDigraph (C : Type u) [Category.{v₁} C] : Digraph C where
  Adj x y := Nonempty (x ⟶ y)

theorem catToDigraph_def (C : Type u) [Category.{v₁} C] :
    catToDigraph C = ⟨fun x y ↦ Nonempty (x ⟶ y)⟩ := by
  unfold catToDigraph; rfl

@[simp]
theorem catToDigraph_adj {C : Type u} [Category.{v₁} C] (x y : C) :
    (catToDigraph C).Adj x y ↔ Nonempty (x ⟶ y) := by
  rw [catToDigraph_def]

/-- Every vertex of `catToDigraph C` has a self-loop induced by `𝟙 x`. -/
theorem catToDigraph_refl {C : Type u} [Category.{v₁} C] (x : C) :
    (catToDigraph C).Adj x x := by
  rw [catToDigraph_adj]; exact ⟨𝟙 x⟩

/-- Adjacency in `catToDigraph C` is transitive via categorical composition. -/
theorem catToDigraph_trans {C : Type u} [Category.{v₁} C] {x y z : C}
    (hxy : (catToDigraph C).Adj x y) (hyz : (catToDigraph C).Adj y z) :
    (catToDigraph C).Adj x z := by
  rw [catToDigraph_adj] at hxy hyz ⊢
  rcases hxy with ⟨f⟩; rcases hyz with ⟨g⟩; exact ⟨f ≫ g⟩

/-- Positive-length reachability in `catToDigraph C` coincides with single-arc adjacency. -/
theorem transGen_catToDigraph_iff {C : Type u} [Category.{v₁} C] {x y : C} :
    Relation.TransGen (catToDigraph C).Adj x y ↔ Nonempty (x ⟶ y) := by
  constructor
  · intro h
    induction h with
    | single hxy => exact (catToDigraph_adj x _).mp hxy
    | tail _ hyz ih => exact (catToDigraph_adj x _).mp (catToDigraph_trans ih hyz)
  · intro h; exact Relation.TransGen.single ((catToDigraph_adj x y).mpr h)

/-- A small category induces a reflexive and transitive digraph on its set of objects. -/
theorem smallCategory_catToDigraph_refl_trans {C : Type u} [SmallCategory C] :
    (∀ x : C, (catToDigraph C).Adj x x) ∧
      (∀ ⦃x y z : C⦄, (catToDigraph C).Adj x y → (catToDigraph C).Adj y z →
        (catToDigraph C).Adj x z) :=
  ⟨catToDigraph_refl, fun _ _ _ ↦ catToDigraph_trans⟩

end CategoryDigraph

namespace BicoloredDigraph

/-- A morphism of bicolored digraphs `G → H` is a vertex map preserving color-1 and color-2 arcs. -/
@[ext]
structure Hom {V : Type u} {W : Type v} (G : BicoloredDigraph V) (H : BicoloredDigraph W) where
  /-- Underlying function on vertices. -/
  toFun : V → W
  /-- Preservation of color-1 arcs. -/
  map_arc1 : ∀ ⦃u v : V⦄, G.arc1.Adj u v → H.arc1.Adj (toFun u) (toFun v)
  /-- Preservation of color-2 arcs. -/
  map_arc2 : ∀ ⦃u v : V⦄, G.arc2.Adj u v → H.arc2.Adj (toFun u) (toFun v)

namespace Hom

variable {V : Type u} {W : Type v} {U : Type w}
variable {G : BicoloredDigraph V} {H : BicoloredDigraph W} {K : BicoloredDigraph U}

/-- Identity morphism of a bicolored digraph. -/
def id (G : BicoloredDigraph V) : Hom G G where
  toFun := _root_.id
  map_arc1 _ _ h := h
  map_arc2 _ _ h := h

theorem id_def (G : BicoloredDigraph V) :
    id G = ⟨_root_.id, fun _ _ h ↦ h, fun _ _ h ↦ h⟩ := by
  unfold id; rfl

@[simp]
theorem id_toFun (G : BicoloredDigraph V) (v : V) : (id G).toFun v = v := by
  unfold id; rfl

/-- Diagrammatic composition of bicolored digraph morphisms. -/
def comp (f : Hom G H) (g : Hom H K) : Hom G K where
  toFun v := g.toFun (f.toFun v)
  map_arc1 _ _ h := g.map_arc1 (f.map_arc1 h)
  map_arc2 _ _ h := g.map_arc2 (f.map_arc2 h)

theorem comp_def (f : Hom G H) (g : Hom H K) :
    comp f g = ⟨fun v ↦ g.toFun (f.toFun v),
      fun _ _ h ↦ g.map_arc1 (f.map_arc1 h),
      fun _ _ h ↦ g.map_arc2 (f.map_arc2 h)⟩ := by
  unfold comp; rfl

@[simp]
theorem comp_toFun (f : Hom G H) (g : Hom H K) (v : V) :
    (comp f g).toFun v = g.toFun (f.toFun v) := by
  unfold comp; rfl

theorem id_comp (f : Hom G H) : comp (id G) f = f := by ext v; simp
theorem comp_id (f : Hom G H) : comp f (id H) = f := by ext v; simp
theorem comp_assoc {Z : Type u'} {L : BicoloredDigraph Z}
    (f : Hom G H) (g : Hom H K) (h : Hom K L) :
    comp (comp f g) h = comp f (comp g h) := by ext v; simp

/-- Every morphism of bicolored digraphs preserves arcs of any `ArcColor`. -/
theorem map_colorDigraph (f : Hom G H) (c : ArcColor) {u v : V}
    (hadj : (G.colorDigraph c).Adj u v) :
    (H.colorDigraph c).Adj (f.toFun u) (f.toFun v) := by
  cases c
  · simp only [colorDigraph_one] at hadj ⊢; exact f.map_arc1 hadj
  · simp only [colorDigraph_two] at hadj ⊢; exact f.map_arc2 hadj

/-- Every morphism of bicolored digraphs preserves underlying uncolored arcs. -/
theorem map_toDigraph (f : Hom G H) {u v : V} (hadj : G.toDigraph.Adj u v) :
    H.toDigraph.Adj (f.toFun u) (f.toFun v) := by
  rw [toDigraph_adj] at hadj ⊢
  exact hadj.imp (fun h ↦ f.map_arc1 h) (fun h ↦ f.map_arc2 h)

/-- Induced `Digraph.Hom` on the monochromatic subdigraph of color `c`. -/
def toColorDigraphHom (f : Hom G H) (c : ArcColor) :
    (G.colorDigraph c).Hom (H.colorDigraph c) where
  toFun := f.toFun
  map_rel' h := f.map_colorDigraph c h

theorem toColorDigraphHom_def (f : Hom G H) (c : ArcColor) :
    f.toColorDigraphHom c = ⟨f.toFun, fun h ↦ f.map_colorDigraph c h⟩ := by
  unfold toColorDigraphHom; rfl

@[simp]
theorem toColorDigraphHom_apply (f : Hom G H) (c : ArcColor) (v : V) :
    f.toColorDigraphHom c v = f.toFun v := by
  unfold toColorDigraphHom; rfl

/-- Induced `Digraph.Hom` on the underlying uncolored digraphs. -/
def toDigraphHom (f : Hom G H) : G.toDigraph.Hom H.toDigraph where
  toFun := f.toFun
  map_rel' h := f.map_toDigraph h

theorem toDigraphHom_def (f : Hom G H) :
    f.toDigraphHom = ⟨f.toFun, fun h ↦ f.map_toDigraph h⟩ := by
  unfold toDigraphHom; rfl

@[simp]
theorem toDigraphHom_apply (f : Hom G H) (v : V) : f.toDigraphHom v = f.toFun v := by
  unfold toDigraphHom; rfl

/-- Monochromatic reachability pushes forward along color-preserving morphisms. -/
theorem map_transGen (f : Hom G H) (c : ArcColor) {u v : V}
    (h : Relation.TransGen (G.colorDigraph c).Adj u v) :
    Relation.TransGen (H.colorDigraph c).Adj (f.toFun u) (f.toFun v) := by
  induction h with
  | single hxy => exact Relation.TransGen.single (f.map_colorDigraph c hxy)
  | tail _ hyz ih => exact ih.tail (f.map_colorDigraph c hyz)

end Hom

end BicoloredDigraph

/-- Object of the category `BiGra` of bicolored digraphs and color-preserving morphisms
(Definition 7). -/
structure BiGra.{u₀} where
  /-- Underlying vertex set of the bicolored digraph. -/
  carrier : Type u₀
  /-- Bicolored digraph on `carrier`. -/
  graph : BicoloredDigraph carrier

namespace BiGra

/-- Construct an object of `BiGra` from a bicolored digraph. -/
abbrev of {V : Type u} (G : BicoloredDigraph V) : BiGra.{u} := ⟨V, G⟩

@[simp] theorem of_carrier {V : Type u} (G : BicoloredDigraph V) : (of G).carrier = V := rfl
@[simp] theorem of_graph {V : Type u} (G : BicoloredDigraph V) : (of G).graph = G := rfl

end BiGra

/-- Category structure on `BiGra.{u}` with color-preserving bicolored digraph morphisms. -/
instance instCategoryBiGra : Category.{u} BiGra.{u} where
  Hom G H := BicoloredDigraph.Hom G.graph H.graph
  id G := BicoloredDigraph.Hom.id G.graph
  comp f g := BicoloredDigraph.Hom.comp f g
  id_comp f := BicoloredDigraph.Hom.id_comp f
  comp_id f := BicoloredDigraph.Hom.comp_id f
  assoc f g h := BicoloredDigraph.Hom.comp_assoc f g h

namespace BiGra

@[simp]
theorem id_toFun (G : BiGra.{u}) (v : G.carrier) : (𝟙 G : G ⟶ G).toFun v = v := by
  change (BicoloredDigraph.Hom.id G.graph).toFun v = v; simp

@[simp]
theorem comp_toFun {G H K : BiGra.{u}} (f : G ⟶ H) (g : H ⟶ K) (v : G.carrier) :
    (f ≫ g).toFun v = g.toFun (f.toFun v) := by
  change (BicoloredDigraph.Hom.comp f g).toFun v = g.toFun (f.toFun v); simp

theorem hom_ext {G H : BiGra.{u}} {f g : G ⟶ H} (h : ∀ v : G.carrier, f.toFun v = g.toFun v) :
    f = g :=
  BicoloredDigraph.Hom.ext (funext h)

end BiGra

section BiGraWitnesses

/-- The `BiGra` object associated to Figure 1 (`fig1Digraph`). -/
def fig1BiGra : BiGra.{0} := BiGra.of fig1Digraph
theorem fig1BiGra_def : fig1BiGra = BiGra.of fig1Digraph := by unfold fig1BiGra; rfl

/-- The `BiGra` object associated to Figure 3 (`noBikernelFig3Digraph`). -/
def fig3BiGra : BiGra.{0} := BiGra.of noBikernelFig3Digraph
theorem fig3BiGra_def : fig3BiGra = BiGra.of noBikernelFig3Digraph := by unfold fig3BiGra; rfl

/-- Initial empty bicolored digraph on `Empty`. -/
def emptyBicoloredDigraph : BicoloredDigraph Empty where
  arc1 := ⊥
  arc2 := ⊥

/-- Terminal 1-vertex bicolored digraph with loops of both colors. -/
def completeLoopDigraph : BicoloredDigraph Unit where
  arc1 := { Adj := fun _ _ ↦ True }
  arc2 := { Adj := fun _ _ ↦ True }

/-- Canonical morphism from the empty bicolored digraph to any bicolored digraph `G`. -/
def fromEmptyBiGra {V : Type} (G : BicoloredDigraph V) :
    BiGra.of emptyBicoloredDigraph ⟶ BiGra.of G where
  toFun := Empty.elim
  map_arc1 u _ _ := Empty.elim u
  map_arc2 u _ _ := Empty.elim u

/-- Canonical morphism from any bicolored digraph `G` to the 1-vertex looped digraph. -/
def toCompleteLoopBiGra {V : Type} (G : BicoloredDigraph V) :
    BiGra.of G ⟶ BiGra.of completeLoopDigraph where
  toFun _ := ()
  map_arc1 _ _ _ := trivial
  map_arc2 _ _ _ := trivial

/-- Explicit `2 × 2` bicolored grid torus with blue (`arc1`) steps in the first coordinate and red
(`arc2`) steps in the second coordinate. -/
def torus2x2Digraph : BicoloredDigraph (Fin 2 × Fin 2) where
  arc1 := { Adj := fun x y ↦ y.1 = x.1 + 1 ∧ y.2 = x.2 }
  arc2 := { Adj := fun x y ↦ y.1 = x.1 ∧ y.2 = x.2 + 1 }

/-- Explicit `3 × 3` acyclic bicolored grid mirroring Figure 1's blue/red grid. -/
def grid3x3Digraph : BicoloredDigraph (Fin 3 × Fin 3) where
  arc1 := { Adj := fun x y ↦ x.1.val + 1 = y.1.val ∧ x.2 = y.2 }
  arc2 := { Adj := fun x y ↦ x.1 = y.1 ∧ x.2.val + 1 = y.2.val }

/-- Non-trivial surjective `BiGra` morphism folding `grid3x3Digraph` onto `torus2x2Digraph`. -/
def grid3x3ToTorusHom : BiGra.of grid3x3Digraph ⟶ BiGra.of torus2x2Digraph where
  toFun p := (⟨p.1.val % 2, Nat.mod_lt _ (by decide)⟩, ⟨p.2.val % 2, Nat.mod_lt _ (by decide)⟩)
  map_arc1 := by
    intro ⟨a, b⟩ ⟨c, d⟩ h
    unfold grid3x3Digraph at h; unfold torus2x2Digraph; dsimp only at h ⊢
    rcases h with ⟨h1, rfl⟩; refine ⟨?_, rfl⟩
    fin_cases a <;> fin_cases c <;> simp_all
  map_arc2 := by
    intro ⟨a, b⟩ ⟨c, d⟩ h
    unfold grid3x3Digraph at h; unfold torus2x2Digraph; dsimp only at h ⊢
    rcases h with ⟨rfl, h2⟩; refine ⟨rfl, ?_⟩
    fin_cases b <;> fin_cases d <;> simp_all

/-- Verification of `BiGra` categorical laws and bikernel status on `fig1BiGra`, `fig3BiGra`,
and `grid3x3ToTorusHom`. -/
theorem biGra_witness_laws :
    (𝟙 (BiGra.of fig1Digraph) ≫ toCompleteLoopBiGra fig1Digraph =
        toCompleteLoopBiGra fig1Digraph) ∧
      (fromEmptyBiGra noBikernelFig3Digraph ≫ toCompleteLoopBiGra noBikernelFig3Digraph =
        fromEmptyBiGra completeLoopDigraph) ∧
      fig1BiGra.graph.HasBikernel ∧
      ¬ fig3BiGra.graph.HasBikernel ∧
      ((grid3x3ToTorusHom ≫ toCompleteLoopBiGra torus2x2Digraph).toFun (1, 2) = ()) ∧
      (grid3x3ToTorusHom.toFun (1, 2) = (1, 0)) := by
  refine ⟨Category.id_comp _, ?_, ?_, ?_, rfl, ?_⟩
  · apply BiGra.hom_ext; intro v; exact Empty.elim v
  · rw [fig1BiGra_def, BiGra.of_graph, BicoloredDigraph.hasBikernel_iff]
    exact ⟨fig1Bikernel, fig1Digraph_isProperlyBicolored_and_isBikernel.2⟩
  · rw [fig3BiGra_def, BiGra.of_graph]; exact noBikernelFig3Digraph_not_hasBikernel
  · unfold grid3x3ToTorusHom; decide

end BiGraWitnesses

/-! ### 2. Strict Double Categories and the Four Underlying Categories (Definition 8) -/

section DoubleCategoryCategories

/-- Object wrapper for the horizontal category `(Ob(D), Hor(D))` of a strict double category `D`,
whose morphisms are horizontal proarrows `StrictDoubleCategory.Pro a.as b.as`. -/
@[ext]
structure HorCat (D : Type u) where
  /-- Wrap an object of `D` as an object of `HorCat D`. -/
  mk ::
  /-- Underlying object in `D`. -/
  as : D

namespace HorCat

@[simp] theorem mk_as {D : Type u} (a : HorCat D) : mk a.as = a := rfl

section Category

variable {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]

/-- Horizontal category structure `(Ob(D), Hor(D))` on `HorCat D`. -/
instance instCategory : Category.{v₂} (HorCat D) where
  Hom a b := StrictDoubleCategory.Pro a.as b.as
  id a := StrictDoubleCategory.hId a.as
  comp M N := StrictDoubleCategory.hComp M N
  id_comp M := StrictDoubleCategory.hId_hComp M
  comp_id M := StrictDoubleCategory.hComp_hId M
  assoc M N P := StrictDoubleCategory.hComp_assoc M N P

/-- View a proarrow `M : Pro a b` as a morphism `mk a ⟶ mk b` in `HorCat D`. -/
def ofPro {a b : D} (M : StrictDoubleCategory.Pro a b) : mk a ⟶ mk b := M

theorem ofPro_def {a b : D} (M : StrictDoubleCategory.Pro a b) : ofPro M = M := by
  unfold ofPro; rfl

@[simp] theorem id_eq (a : HorCat D) : (𝟙 a : a ⟶ a) = StrictDoubleCategory.hId a.as := rfl
@[simp] theorem comp_eq {a b c : HorCat D} (M : a ⟶ b) (N : b ⟶ c) :
    M ≫ N = StrictDoubleCategory.hComp (D := D) M N := rfl
@[simp] theorem ofPro_hId (a : D) : ofPro (StrictDoubleCategory.hId a) = 𝟙 (mk a) := by
  unfold ofPro; rfl
@[simp] theorem ofPro_hComp {a b c : D} (M : StrictDoubleCategory.Pro a b)
    (N : StrictDoubleCategory.Pro b c) :
    ofPro (StrictDoubleCategory.hComp M N) = ofPro M ≫ ofPro N := by
  unfold ofPro; rfl

end Category

end HorCat

/-- Object of the vertical category `(Hor(D), Sq(D))` of squares: a horizontal proarrow `pro`
between objects `src` and `tgt`. -/
structure HorSqObj (D : Type u) [StrictDoubleCategory.{w, v₁, v₂} D] where
  /-- Source object of the proarrow. -/
  src : D
  /-- Target object of the proarrow. -/
  tgt : D
  /-- Horizontal proarrow `src ↛ tgt`. -/
  pro : StrictDoubleCategory.Pro src tgt

/-- Morphism in `(Hor(D), Sq(D))` from `M₁` to `M₂`: a square whose top is `M₁.pro`, bottom is
`M₂.pro`, and vertical sides are `left : M₁.src ⟶ M₂.src` and `right : M₁.tgt ⟶ M₂.tgt`. -/
structure HorSqHom {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D] (M₁ M₂ : HorSqObj D) where
  /-- Left vertical boundary morphism. -/
  left : M₁.src ⟶ M₂.src
  /-- Right vertical boundary morphism. -/
  right : M₁.tgt ⟶ M₂.tgt
  /-- Square cell between `M₁.pro` and `M₂.pro` along `left` and `right`. -/
  sq : StrictDoubleCategory.Sq M₁.pro left right M₂.pro

namespace HorSqHom

variable {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]

/-- Extensionality for `HorSqHom` using heterogeneous equality on the dependent `sq` field. -/
theorem ext_heq {M₁ M₂ : HorSqObj D} {φ₁ φ₂ : HorSqHom M₁ M₂}
    (hl : φ₁.left = φ₂.left) (hr : φ₁.right = φ₂.right) (hs : HEq φ₁.sq φ₂.sq) :
    φ₁ = φ₂ := by
  cases φ₁; cases φ₂; dsimp only at hl hr; subst hl hr; cases hs; rfl

/-- Vertical category structure `(Hor(D), Sq(D))` with vertical square composition `vCompSq`. -/
instance instCategory : Category.{max v₁ w} (HorSqObj D) where
  Hom M₁ M₂ := HorSqHom M₁ M₂
  id M := ⟨𝟙 M.src, 𝟙 M.tgt, StrictDoubleCategory.vIdSq M.pro⟩
  comp φ ψ := ⟨φ.left ≫ ψ.left, φ.right ≫ ψ.right, StrictDoubleCategory.vCompSq φ.sq ψ.sq⟩
  id_comp φ := ext_heq (Category.id_comp φ.left) (Category.id_comp φ.right)
    (StrictDoubleCategory.vIdSq_vCompSq φ.sq)
  comp_id φ := ext_heq (Category.comp_id φ.left) (Category.comp_id φ.right)
    (StrictDoubleCategory.vCompSq_vIdSq φ.sq)
  assoc φ ψ χ := ext_heq (Category.assoc φ.left ψ.left χ.left)
    (Category.assoc φ.right ψ.right χ.right)
    (StrictDoubleCategory.vCompSq_assoc φ.sq ψ.sq χ.sq)

@[simp] theorem id_left (M : HorSqObj D) : (𝟙 M : HorSqHom M M).left = 𝟙 M.src := rfl
@[simp] theorem id_right (M : HorSqObj D) : (𝟙 M : HorSqHom M M).right = 𝟙 M.tgt := rfl
@[simp] theorem id_sq (M : HorSqObj D) :
    (𝟙 M : HorSqHom M M).sq = StrictDoubleCategory.vIdSq M.pro := rfl
@[simp] theorem comp_left {M₁ M₂ M₃ : HorSqObj D} (φ : M₁ ⟶ M₂) (ψ : M₂ ⟶ M₃) :
    (φ ≫ ψ).left = φ.left ≫ ψ.left := rfl
@[simp] theorem comp_right {M₁ M₂ M₃ : HorSqObj D} (φ : M₁ ⟶ M₂) (ψ : M₂ ⟶ M₃) :
    (φ ≫ ψ).right = φ.right ≫ ψ.right := rfl
@[simp] theorem comp_sq {M₁ M₂ M₃ : HorSqObj D} (φ : M₁ ⟶ M₂) (ψ : M₂ ⟶ M₃) :
    (φ ≫ ψ).sq = StrictDoubleCategory.vCompSq φ.sq ψ.sq := rfl

end HorSqHom

/-- Object of the horizontal category `(Ver(D), Sq(D))` of squares: a vertical morphism `hom` from
`top` to `bot`. -/
structure VerSqObj (D : Type u) [StrictDoubleCategory.{w, v₁, v₂} D] where
  /-- Top domain object of the vertical morphism. -/
  top : D
  /-- Bottom codomain object of the vertical morphism. -/
  bot : D
  /-- Vertical morphism `top ⟶ bot`. -/
  hom : top ⟶ bot

/-- Morphism in `(Ver(D), Sq(D))` from `u₁` to `u₂`: a square whose left vertical edge is `u₁.hom`,
right vertical edge is `u₂.hom`, and horizontal edges are `topPro` and `botPro`. -/
structure VerSqHom {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D] (u₁ u₂ : VerSqObj D) where
  /-- Top horizontal proarrow. -/
  topPro : StrictDoubleCategory.Pro u₁.top u₂.top
  /-- Bottom horizontal proarrow. -/
  botPro : StrictDoubleCategory.Pro u₁.bot u₂.bot
  /-- Square cell between `u₁.hom` and `u₂.hom` with horizontal proarrows `topPro` and `botPro`. -/
  sq : StrictDoubleCategory.Sq topPro u₁.hom u₂.hom botPro

namespace VerSqHom

variable {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]

/-- Extensionality for `VerSqHom` using heterogeneous equality on the dependent `sq` field. -/
theorem ext_heq {u₁ u₂ : VerSqObj D} {ψ₁ ψ₂ : VerSqHom u₁ u₂}
    (ht : ψ₁.topPro = ψ₂.topPro) (hb : ψ₁.botPro = ψ₂.botPro) (hs : HEq ψ₁.sq ψ₂.sq) :
    ψ₁ = ψ₂ := by
  cases ψ₁; cases ψ₂; dsimp only at ht hb; subst ht hb; cases hs; rfl

/-- Horizontal category structure `(Ver(D), Sq(D))` with horizontal square composition
`hCompSq`. -/
instance instCategory : Category.{max v₂ w} (VerSqObj D) where
  Hom u₁ u₂ := VerSqHom u₁ u₂
  id u := ⟨StrictDoubleCategory.hId u.top, StrictDoubleCategory.hId u.bot,
    StrictDoubleCategory.hIdSq u.hom⟩
  comp ψ₁ ψ₂ := ⟨StrictDoubleCategory.hComp ψ₁.topPro ψ₂.topPro,
    StrictDoubleCategory.hComp ψ₁.botPro ψ₂.botPro,
    StrictDoubleCategory.hCompSq ψ₁.sq ψ₂.sq⟩
  id_comp ψ := ext_heq (StrictDoubleCategory.hId_hComp ψ.topPro)
    (StrictDoubleCategory.hId_hComp ψ.botPro)
    (StrictDoubleCategory.hIdSq_hCompSq ψ.sq)
  comp_id ψ := ext_heq (StrictDoubleCategory.hComp_hId ψ.topPro)
    (StrictDoubleCategory.hComp_hId ψ.botPro)
    (StrictDoubleCategory.hCompSq_hIdSq ψ.sq)
  assoc ψ₁ ψ₂ ψ₃ := ext_heq
    (StrictDoubleCategory.hComp_assoc ψ₁.topPro ψ₂.topPro ψ₃.topPro)
    (StrictDoubleCategory.hComp_assoc ψ₁.botPro ψ₂.botPro ψ₃.botPro)
    (StrictDoubleCategory.hCompSq_assoc ψ₁.sq ψ₂.sq ψ₃.sq)

@[simp] theorem id_topPro (u : VerSqObj D) :
    (𝟙 u : VerSqHom u u).topPro = StrictDoubleCategory.hId u.top := rfl
@[simp] theorem id_botPro (u : VerSqObj D) :
    (𝟙 u : VerSqHom u u).botPro = StrictDoubleCategory.hId u.bot := rfl
@[simp] theorem id_sq (u : VerSqObj D) :
    (𝟙 u : VerSqHom u u).sq = StrictDoubleCategory.hIdSq u.hom := rfl
@[simp] theorem comp_topPro {u₁ u₂ u₃ : VerSqObj D} (ψ₁ : u₁ ⟶ u₂) (ψ₂ : u₂ ⟶ u₃) :
    (ψ₁ ≫ ψ₂).topPro = StrictDoubleCategory.hComp ψ₁.topPro ψ₂.topPro := rfl
@[simp] theorem comp_botPro {u₁ u₂ u₃ : VerSqObj D} (ψ₁ : u₁ ⟶ u₂) (ψ₂ : u₂ ⟶ u₃) :
    (ψ₁ ≫ ψ₂).botPro = StrictDoubleCategory.hComp ψ₁.botPro ψ₂.botPro := rfl
@[simp] theorem comp_sq {u₁ u₂ u₃ : VerSqObj D} (ψ₁ : u₁ ⟶ u₂) (ψ₂ : u₂ ⟶ u₃) :
    (ψ₁ ≫ ψ₂).sq = StrictDoubleCategory.hCompSq ψ₁.sq ψ₂.sq := rfl

end VerSqHom

/-- The four categories `(Ob, Ver)`, `(Ob, Hor)`, `(Hor, Sq)`, and `(Ver, Sq)` of Definition 8
on any strict double category `D` are explicitly inhabited. -/
theorem strictDouble_four_categories (D : Type u) [StrictDoubleCategory.{w, v₁, v₂} D] :
    Nonempty (Category.{v₁} D) ∧ Nonempty (Category.{v₂} (HorCat D)) ∧
      Nonempty (Category.{max v₁ w} (HorSqObj D)) ∧
      Nonempty (Category.{max v₂ w} (VerSqObj D)) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩⟩

/-- For any small category `C`, all four categories of `SquareDouble C` are small categories. -/
theorem squareDouble_four_smallCategories (C : Type u) [SmallCategory C] :
    Nonempty (SmallCategory (SquareDouble C)) ∧
      Nonempty (SmallCategory (HorCat (SquareDouble C))) ∧
      Nonempty (SmallCategory (HorSqObj (SquareDouble C))) ∧
      Nonempty (SmallCategory (VerSqObj (SquareDouble C))) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩⟩

end DoubleCategoryCategories

section StrictDoubleDigraph

variable {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]

/-- The bicolored digraph associated to a strict double category `D` (Definition 8, TikZ diagram):
color `1` (blue, absorbent) encodes vertical morphisms `x ⟶ y`, and color `2` (red, dominant)
encodes horizontal proarrows `StrictDoubleCategory.Pro x y`. -/
def strictDoubleToBicoloredDigraph (D : Type u) [StrictDoubleCategory.{w, v₁, v₂} D] :
    BicoloredDigraph D where
  arc1 := { Adj := fun x y ↦ Nonempty (x ⟶ y) }
  arc2 := { Adj := fun x y ↦ Nonempty (StrictDoubleCategory.Pro x y) }

theorem strictDoubleToBicoloredDigraph_def (D : Type u) [StrictDoubleCategory.{w, v₁, v₂} D] :
    strictDoubleToBicoloredDigraph D =
      ⟨{ Adj := fun x y ↦ Nonempty (x ⟶ y) },
        { Adj := fun x y ↦ Nonempty (StrictDoubleCategory.Pro x y) }⟩ := by
  unfold strictDoubleToBicoloredDigraph; rfl

@[simp]
theorem strictDoubleToBicoloredDigraph_arc1_adj (x y : D) :
    (strictDoubleToBicoloredDigraph D).arc1.Adj x y ↔ Nonempty (x ⟶ y) := by
  rw [strictDoubleToBicoloredDigraph_def]

@[simp]
theorem strictDoubleToBicoloredDigraph_arc2_adj (x y : D) :
    (strictDoubleToBicoloredDigraph D).arc2.Adj x y ↔
      Nonempty (StrictDoubleCategory.Pro x y) := by
  rw [strictDoubleToBicoloredDigraph_def]

theorem strictDoubleToBicoloredDigraph_arc1_eq_catToDigraph :
    (strictDoubleToBicoloredDigraph D).arc1 = catToDigraph D := by
  rw [strictDoubleToBicoloredDigraph_def, catToDigraph_def]

/-- Color `1` (vertical morphisms) is reflexive in `strictDoubleToBicoloredDigraph D`. -/
theorem strictDoubleToBicoloredDigraph_arc1_refl (x : D) :
    (strictDoubleToBicoloredDigraph D).arc1.Adj x x := by
  rw [strictDoubleToBicoloredDigraph_arc1_adj]; exact ⟨𝟙 x⟩

/-- Color `2` (horizontal proarrows) is reflexive in `strictDoubleToBicoloredDigraph D`. -/
theorem strictDoubleToBicoloredDigraph_arc2_refl (x : D) :
    (strictDoubleToBicoloredDigraph D).arc2.Adj x x := by
  rw [strictDoubleToBicoloredDigraph_arc2_adj]; exact ⟨StrictDoubleCategory.hId x⟩

/-- Color `1` (vertical morphisms) is transitive in `strictDoubleToBicoloredDigraph D`. -/
theorem strictDoubleToBicoloredDigraph_arc1_trans {x y z : D}
    (hxy : (strictDoubleToBicoloredDigraph D).arc1.Adj x y)
    (hyz : (strictDoubleToBicoloredDigraph D).arc1.Adj y z) :
    (strictDoubleToBicoloredDigraph D).arc1.Adj x z := by
  rw [strictDoubleToBicoloredDigraph_arc1_adj] at hxy hyz ⊢
  rcases hxy with ⟨u⟩; rcases hyz with ⟨v⟩; exact ⟨u ≫ v⟩

/-- Color `2` (horizontal proarrows) is transitive in `strictDoubleToBicoloredDigraph D`. -/
theorem strictDoubleToBicoloredDigraph_arc2_trans {x y z : D}
    (hxy : (strictDoubleToBicoloredDigraph D).arc2.Adj x y)
    (hyz : (strictDoubleToBicoloredDigraph D).arc2.Adj y z) :
    (strictDoubleToBicoloredDigraph D).arc2.Adj x z := by
  rw [strictDoubleToBicoloredDigraph_arc2_adj] at hxy hyz ⊢
  rcases hxy with ⟨M⟩; rcases hyz with ⟨N⟩; exact ⟨StrictDoubleCategory.hComp M N⟩

/-- Every color subdigraph of `strictDoubleToBicoloredDigraph D` is reflexive. -/
theorem strictDoubleToBicoloredDigraph_color_refl (c : ArcColor) (x : D) :
    ((strictDoubleToBicoloredDigraph D).colorDigraph c).Adj x x := by
  cases c
  · rw [BicoloredDigraph.colorDigraph_one]; exact strictDoubleToBicoloredDigraph_arc1_refl x
  · rw [BicoloredDigraph.colorDigraph_two]; exact strictDoubleToBicoloredDigraph_arc2_refl x

/-- Every color subdigraph of `strictDoubleToBicoloredDigraph D` is transitive. -/
theorem strictDoubleToBicoloredDigraph_color_trans (c : ArcColor) {x y z : D}
    (hxy : ((strictDoubleToBicoloredDigraph D).colorDigraph c).Adj x y)
    (hyz : ((strictDoubleToBicoloredDigraph D).colorDigraph c).Adj y z) :
    ((strictDoubleToBicoloredDigraph D).colorDigraph c).Adj x z := by
  cases c
  · simp only [BicoloredDigraph.colorDigraph_one] at hxy hyz ⊢
    exact strictDoubleToBicoloredDigraph_arc1_trans hxy hyz
  · simp only [BicoloredDigraph.colorDigraph_two] at hxy hyz ⊢
    exact strictDoubleToBicoloredDigraph_arc2_trans hxy hyz

/-- Positive-length reachability in color `1` coincides with existence of a vertical morphism. -/
theorem transGen_strictDoubleToBicoloredDigraph_arc1_iff {x y : D} :
    Relation.TransGen (strictDoubleToBicoloredDigraph D).arc1.Adj x y ↔ Nonempty (x ⟶ y) := by
  constructor
  · intro h
    induction h with
    | single hxy => exact (strictDoubleToBicoloredDigraph_arc1_adj x _).mp hxy
    | tail _ hyz ih =>
      exact (strictDoubleToBicoloredDigraph_arc1_adj x _).mp
        (strictDoubleToBicoloredDigraph_arc1_trans
          ((strictDoubleToBicoloredDigraph_arc1_adj x _).mpr ih) hyz)
  · intro h; exact Relation.TransGen.single ((strictDoubleToBicoloredDigraph_arc1_adj x y).mpr h)

/-- Positive-length reachability in color `2` coincides with existence of a horizontal proarrow. -/
theorem transGen_strictDoubleToBicoloredDigraph_arc2_iff {x y : D} :
    Relation.TransGen (strictDoubleToBicoloredDigraph D).arc2.Adj x y ↔
      Nonempty (StrictDoubleCategory.Pro x y) := by
  constructor
  · intro h
    induction h with
    | single hxy => exact (strictDoubleToBicoloredDigraph_arc2_adj x _).mp hxy
    | tail _ hyz ih =>
      exact (strictDoubleToBicoloredDigraph_arc2_adj x _).mp
        (strictDoubleToBicoloredDigraph_arc2_trans
          ((strictDoubleToBicoloredDigraph_arc2_adj x _).mpr ih) hyz)
  · intro h; exact Relation.TransGen.single ((strictDoubleToBicoloredDigraph_arc2_adj x y).mpr h)

/-- Both square digraphs `catToDigraph (HorSqObj D)` and `catToDigraph (VerSqObj D)` are
reflexive and transitive (second condition of Definition 8). -/
theorem strictDouble_square_digraphs_refl_trans :
    (∀ M : HorSqObj D, (catToDigraph (HorSqObj D)).Adj M M) ∧
      (∀ ⦃M₁ M₂ M₃ : HorSqObj D⦄, (catToDigraph (HorSqObj D)).Adj M₁ M₂ →
        (catToDigraph (HorSqObj D)).Adj M₂ M₃ → (catToDigraph (HorSqObj D)).Adj M₁ M₃) ∧
      (∀ u : VerSqObj D, (catToDigraph (VerSqObj D)).Adj u u) ∧
      (∀ ⦃u₁ u₂ u₃ : VerSqObj D⦄, (catToDigraph (VerSqObj D)).Adj u₁ u₂ →
        (catToDigraph (VerSqObj D)).Adj u₂ u₃ → (catToDigraph (VerSqObj D)).Adj u₁ u₃) :=
  ⟨catToDigraph_refl, fun _ _ _ ↦ catToDigraph_trans,
   catToDigraph_refl, fun _ _ _ ↦ catToDigraph_trans⟩

/-- In `SquareDouble C`, both color subdigraphs coincide with `Nonempty (x.as ⟶ y.as)`. -/
theorem squareDouble_bicoloredDigraph_adj {C : Type u} [Category.{v₁} C]
    (x y : SquareDouble C) :
    ((strictDoubleToBicoloredDigraph (SquareDouble C)).arc1.Adj x y ↔ Nonempty (x.as ⟶ y.as)) ∧
      ((strictDoubleToBicoloredDigraph (SquareDouble C)).arc2.Adj x y ↔
        Nonempty (x.as ⟶ y.as)) := by
  simp only [strictDoubleToBicoloredDigraph_arc1_adj, strictDoubleToBicoloredDigraph_arc2_adj]
  exact ⟨Iff.rfl, Iff.rfl⟩

end StrictDoubleDigraph

/-! ### 3. Augmentations (Definition 9) and Theorem 10 -/

section Augmentations

variable {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]

private theorem sigma_nonempty_subsingleton_iff {α : Type*} {A : Set α}
    (F : α → Type*) :
    (Nonempty (Σ a : A, F a.1) ∧ Subsingleton (Σ a : A, F a.1)) ↔
      (∃ a ∈ A, Nonempty (F a) ∧ Subsingleton (F a) ∧
        ∀ b ∈ A, Nonempty (F b) → b = a) := by
  constructor
  · rintro ⟨⟨⟨⟨a, ha⟩, M⟩⟩, hsub⟩
    refine ⟨a, ha, ⟨M⟩, ⟨fun M₁ M₂ ↦ ?_⟩, fun b hb ⟨N⟩ ↦ ?_⟩
    · have heq := hsub.elim (⟨⟨a, ha⟩, M₁⟩ : Σ x : A, F x.1) ⟨⟨a, ha⟩, M₂⟩
      cases heq; rfl
    · have heq := hsub.elim (⟨⟨b, hb⟩, N⟩ : Σ x : A, F x.1) ⟨⟨a, ha⟩, M⟩
      exact congrArg (fun p ↦ p.1.1) heq
  · rintro ⟨a, ha, ⟨M⟩, hsub, huniq⟩
    refine ⟨⟨⟨⟨a, ha⟩, M⟩⟩, ⟨fun ⟨⟨b₁, hb₁⟩, M₁⟩ ⟨⟨b₂, hb₂⟩, M₂⟩ ↦ ?_⟩⟩
    have hb₁a : b₁ = a := huniq b₁ hb₁ ⟨M₁⟩
    have hb₂a : b₂ = a := huniq b₂ hb₂ ⟨M₂⟩
    subst hb₁a hb₂a; cases hsub.elim M₁ M₂; rfl

/-- Intended unique-pair augmentation of a strict double category `D` (Definition 9, matching the
uniquely dominant/absorbent characterization and proof of Theorem 10): for every object `d : D`,
there is a unique pair `(a, M)` with `a ∈ A` and `M : Pro a d`, and a unique pair `(a', u)` with
`a' ∈ A` and `u : d ⟶ a'`. -/
def IsUniquePairAugmentation (A : Set D) : Prop :=
  ∀ d : D,
    (∃! _p : Σ a : A, StrictDoubleCategory.Pro a.1 d, True) ∧
    (∃! _q : Σ a' : A, d ⟶ a'.1, True)

theorem isUniquePairAugmentation_def (A : Set D) :
    IsUniquePairAugmentation A =
      (∀ d : D,
        (∃! _p : Σ a : A, StrictDoubleCategory.Pro a.1 d, True) ∧
        (∃! _q : Σ a' : A, d ⟶ a'.1, True)) := by
  unfold IsUniquePairAugmentation; rfl

/-- Equivalent `Nonempty ∧ Subsingleton` formulation of `IsUniquePairAugmentation`. -/
theorem isUniquePairAugmentation_iff_nonempty_subsingleton (A : Set D) :
    IsUniquePairAugmentation A ↔
      ∀ d : D,
        (Nonempty (Σ a : A, StrictDoubleCategory.Pro a.1 d) ∧
          Subsingleton (Σ a : A, StrictDoubleCategory.Pro a.1 d)) ∧
        (Nonempty (Σ a' : A, d ⟶ a'.1) ∧
          Subsingleton (Σ a' : A, d ⟶ a'.1)) := by
  rw [isUniquePairAugmentation_def]
  refine forall_congr' fun d ↦ ?_
  constructor
  · rintro ⟨⟨p, -, hp⟩, ⟨q, -, hq⟩⟩
    exact ⟨⟨⟨p⟩, ⟨fun x y ↦ (hp x trivial).trans (hp y trivial).symm⟩⟩,
      ⟨⟨q⟩, ⟨fun x y ↦ (hq x trivial).trans (hq y trivial).symm⟩⟩⟩
  · rintro ⟨⟨⟨p⟩, hp⟩, ⟨⟨q⟩, hq⟩⟩
    exact ⟨⟨p, trivial, fun x _ ↦ hp.elim x p⟩, ⟨q, trivial, fun x _ ↦ hq.elim x q⟩⟩

/-- Unpacked object-and-morphism characterization of `IsUniquePairAugmentation`. -/
theorem isUniquePairAugmentation_iff (A : Set D) :
    IsUniquePairAugmentation A ↔
      ∀ d : D,
        (∃ a ∈ A, Nonempty (StrictDoubleCategory.Pro a d) ∧
          Subsingleton (StrictDoubleCategory.Pro a d) ∧
          ∀ b ∈ A, Nonempty (StrictDoubleCategory.Pro b d) → b = a) ∧
        (∃ a' ∈ A, Nonempty (d ⟶ a') ∧ Subsingleton (d ⟶ a') ∧
          ∀ b' ∈ A, Nonempty (d ⟶ b') → b' = a') := by
  rw [isUniquePairAugmentation_iff_nonempty_subsingleton]
  exact forall_congr' fun d ↦
    and_congr (sigma_nonempty_subsingleton_iff (fun a ↦ StrictDoubleCategory.Pro a d))
      (sigma_nonempty_subsingleton_iff (fun a' ↦ d ⟶ a'))

/-- Any unique-pair augmentation of a nonempty double category is nonempty. -/
theorem IsUniquePairAugmentation.nonempty [Nonempty D] {A : Set D}
    (hA : IsUniquePairAugmentation A) : A.Nonempty := by
  obtain ⟨d⟩ := ‹Nonempty D›
  obtain ⟨⟨⟨⟨a, ha⟩, _⟩⟩, -⟩ :=
    ((isUniquePairAugmentation_iff_nonempty_subsingleton A).mp hA d).1
  exact ⟨a, ha⟩

/-- Theorem 10 (strong form): in any nonempty strict double category `D`, a unique-pair
augmentation `A` is itself a bikernel of `strictDoubleToBicoloredDigraph D`. -/
theorem IsUniquePairAugmentation.isBikernel [Nonempty D] {A : Set D}
    (hA : IsUniquePairAugmentation A) :
    (strictDoubleToBicoloredDigraph D).IsBikernel A := by
  have hns := (isUniquePairAugmentation_iff_nonempty_subsingleton A).mp hA
  rw [BicoloredDigraph.isBikernel_iff]
  refine ⟨hA.nonempty, ?_, ?_, ?_⟩
  · rw [BicoloredDigraph.isIndependentByMonochromaticPaths_iff_not_transGen]
    intro u hu v hv hne c htr
    cases c
    · simp only [BicoloredDigraph.colorDigraph_one] at htr
      obtain ⟨f⟩ := transGen_strictDoubleToBicoloredDigraph_arc1_iff.mp htr
      have hsub : Subsingleton (Σ a' : A, u ⟶ a'.1) := (hns u).2.2
      have heq := hsub.elim (⟨⟨u, hu⟩, 𝟙 u⟩ : Σ a' : A, u ⟶ a'.1) ⟨⟨v, hv⟩, f⟩
      exact hne (congrArg (fun q ↦ q.1.1) heq)
    · simp only [BicoloredDigraph.colorDigraph_two] at htr
      obtain ⟨M⟩ := transGen_strictDoubleToBicoloredDigraph_arc2_iff.mp htr
      have hsub : Subsingleton (Σ a : A, StrictDoubleCategory.Pro a.1 v) := (hns v).1.2
      have heq := hsub.elim (⟨⟨v, hv⟩, StrictDoubleCategory.hId v⟩ :
        Σ a : A, StrictDoubleCategory.Pro a.1 v) ⟨⟨u, hu⟩, M⟩
      exact hne (congrArg (fun p ↦ p.1.1) heq).symm
  · rw [BicoloredDigraph.isAbsorbentColor1_iff_transGen]
    intro d _
    obtain ⟨⟨⟨a', ha'⟩, u⟩⟩ := (hns d).2.1
    exact ⟨a', ha', Relation.TransGen.single
      ((strictDoubleToBicoloredDigraph_arc1_adj d a').mpr ⟨u⟩)⟩
  · rw [BicoloredDigraph.isDominantColor2_iff_transGen]
    intro d _
    obtain ⟨⟨⟨a, ha⟩, M⟩⟩ := (hns d).1.1
    exact ⟨a, ha, Relation.TransGen.single
      ((strictDoubleToBicoloredDigraph_arc2_adj a d).mpr ⟨M⟩)⟩

/-- Theorem 10 (strong form): any nonempty strict double category admitting a unique-pair
augmentation has a bikernel. -/
theorem IsUniquePairAugmentation.hasBikernel [Nonempty D] {A : Set D}
    (hA : IsUniquePairAugmentation A) :
    (strictDoubleToBicoloredDigraph D).HasBikernel := by
  rw [BicoloredDigraph.hasBikernel_iff]; exact ⟨A, hA.isBikernel⟩

/-- A strict double category `D` is pointed (Definition 9) if it admits an augmentation consisting
of a single object `a₀`. -/
def IsPointedAugmentation (D : Type u) [StrictDoubleCategory.{w, v₁, v₂} D] : Prop :=
  ∃ a₀ : D, IsUniquePairAugmentation ({a₀} : Set D)

theorem isPointedAugmentation_def (D : Type u) [StrictDoubleCategory.{w, v₁, v₂} D] :
    IsPointedAugmentation D = ∃ a₀ : D, IsUniquePairAugmentation ({a₀} : Set D) := by
  unfold IsPointedAugmentation; rfl

/-- Characterization of a pointed augmentation `{a₀}` in terms of initiality in `Hor(D)` and
terminality in `Ver(D)`. -/
theorem isPointedAugmentation_iff (D : Type u) [StrictDoubleCategory.{w, v₁, v₂} D] :
    IsPointedAugmentation D ↔
      ∃ a₀ : D, ∀ d : D,
        (Nonempty (StrictDoubleCategory.Pro a₀ d) ∧
          Subsingleton (StrictDoubleCategory.Pro a₀ d)) ∧
        (Nonempty (d ⟶ a₀) ∧ Subsingleton (d ⟶ a₀)) := by
  rw [isPointedAugmentation_def]
  refine exists_congr fun a₀ ↦ ?_
  rw [isUniquePairAugmentation_iff]
  constructor
  · intro h d
    rcases h d with ⟨⟨a, ha, hM, hsubM, _⟩, ⟨a', ha', hu, hsubu, _⟩⟩
    rw [Set.mem_singleton_iff] at ha ha'; subst ha ha'
    exact ⟨⟨hM, hsubM⟩, ⟨hu, hsubu⟩⟩
  · intro h d
    rcases h d with ⟨⟨hM, hsubM⟩, ⟨hu, hsubu⟩⟩
    exact ⟨⟨a₀, rfl, hM, hsubM, fun b hb _ ↦ hb⟩,
      ⟨a₀, rfl, hu, hsubu, fun b' hb' _ ↦ hb'⟩⟩

/-- Every pointed double category is nonempty. -/
theorem IsPointedAugmentation.nonempty (hD : IsPointedAugmentation D) : Nonempty D := by
  rw [isPointedAugmentation_def] at hD
  obtain ⟨a₀, _⟩ := hD; exact ⟨a₀⟩

/-- A singleton augmentation `{a₀}` is always a bikernel of `strictDoubleToBicoloredDigraph D`. -/
theorem IsPointedAugmentation.isBikernel_singleton {a₀ : D}
    (h : IsUniquePairAugmentation ({a₀} : Set D)) :
    (strictDoubleToBicoloredDigraph D).IsBikernel {a₀} := by
  have : Nonempty D := ⟨a₀⟩
  exact h.isBikernel

/-- Every pointed double category has a bikernel. -/
theorem IsPointedAugmentation.hasBikernel (hD : IsPointedAugmentation D) :
    (strictDoubleToBicoloredDigraph D).HasBikernel := by
  rw [isPointedAugmentation_def] at hD
  rw [BicoloredDigraph.hasBikernel_iff]
  obtain ⟨a₀, ha₀⟩ := hD
  exact ⟨{a₀}, IsPointedAugmentation.isBikernel_singleton ha₀⟩

/-- Literal reading of Definition 9 (`main.tex:670–671`): for every `d : D` and all `a, a' ∈ A`,
there is a unique horizontal proarrow `Pro a d` and a unique vertical morphism `d ⟶ a'`. -/
def IsLiteralAugmentation (A : Set D) : Prop :=
  ∀ d : D, ∀ a ∈ A, ∀ a' ∈ A,
    (Nonempty (StrictDoubleCategory.Pro a d) ∧
      Subsingleton (StrictDoubleCategory.Pro a d)) ∧
    (Nonempty (d ⟶ a') ∧ Subsingleton (d ⟶ a'))

theorem isLiteralAugmentation_def (A : Set D) :
    IsLiteralAugmentation A =
      (∀ d : D, ∀ a ∈ A, ∀ a' ∈ A,
        (Nonempty (StrictDoubleCategory.Pro a d) ∧
          Subsingleton (StrictDoubleCategory.Pro a d)) ∧
        (Nonempty (d ⟶ a') ∧ Subsingleton (d ⟶ a'))) := by
  unfold IsLiteralAugmentation; rfl

theorem isLiteralAugmentation_iff (A : Set D) :
    IsLiteralAugmentation A ↔
      ∀ d : D, ∀ a ∈ A, ∀ a' ∈ A,
        (Nonempty (StrictDoubleCategory.Pro a d) ∧
          Subsingleton (StrictDoubleCategory.Pro a d)) ∧
        (Nonempty (d ⟶ a') ∧ Subsingleton (d ⟶ a')) := by
  rw [isLiteralAugmentation_def]

/-- For a singleton `{a₀}`, `IsUniquePairAugmentation` and `IsLiteralAugmentation` coincide. -/
theorem isUniquePairAugmentation_singleton_iff_isLiteralAugmentation (a₀ : D) :
    IsUniquePairAugmentation ({a₀} : Set D) ↔ IsLiteralAugmentation ({a₀} : Set D) := by
  rw [isUniquePairAugmentation_iff, isLiteralAugmentation_iff]
  constructor
  · intro h d a ha a' ha'
    rw [Set.mem_singleton_iff] at ha ha'; rw [ha, ha']
    rcases h d with ⟨⟨x, hx, hM, hsubM, _⟩, ⟨y, hy, hu, hsubu, _⟩⟩
    rw [Set.mem_singleton_iff] at hx hy; subst hx hy
    exact ⟨⟨hM, hsubM⟩, ⟨hu, hsubu⟩⟩
  · intro h d
    rcases h d a₀ rfl a₀ rfl with ⟨⟨hM, hsubM⟩, ⟨hu, hsubu⟩⟩
    exact ⟨⟨a₀, rfl, hM, hsubM, fun b hb _ ↦ hb⟩,
      ⟨a₀, rfl, hu, hsubu, fun b' hb' _ ↦ hb'⟩⟩

/-- From a nonempty literal augmentation `A` and any member `a₀ ∈ A`, the singleton `{a₀}` is a
unique-pair augmentation (so `D` is pointed). -/
theorem IsLiteralAugmentation.isUniquePairAugmentation_singleton {A : Set D}
    (hA : IsLiteralAugmentation A) {a₀ : D} (ha₀ : a₀ ∈ A) :
    IsUniquePairAugmentation ({a₀} : Set D) := by
  rw [isUniquePairAugmentation_singleton_iff_isLiteralAugmentation, isLiteralAugmentation_iff]
  intro d a ha a' ha'
  rw [Set.mem_singleton_iff] at ha ha'; rw [ha, ha']
  exact ((isLiteralAugmentation_iff A).mp hA) d a₀ ha₀ a₀ ha₀

/-- Theorem 10 (literal reading): for any literal augmentation `A` and any `a₀ ∈ A`, the singleton
`{a₀}` is a bikernel of `strictDoubleToBicoloredDigraph D`. -/
theorem IsLiteralAugmentation.isBikernel_singleton {A : Set D}
    (hA : IsLiteralAugmentation A) {a₀ : D} (ha₀ : a₀ ∈ A) :
    (strictDoubleToBicoloredDigraph D).IsBikernel {a₀} :=
  IsPointedAugmentation.isBikernel_singleton (hA.isUniquePairAugmentation_singleton ha₀)

/-- Theorem 10 (literal reading): every strict double category admitting a nonempty literal
augmentation has a bikernel. -/
theorem IsLiteralAugmentation.hasBikernel {A : Set D} (hne : A.Nonempty)
    (hA : IsLiteralAugmentation A) :
    (strictDoubleToBicoloredDigraph D).HasBikernel := by
  rw [BicoloredDigraph.hasBikernel_iff]
  obtain ⟨a₀, ha₀⟩ := hne
  exact ⟨{a₀}, hA.isBikernel_singleton ha₀⟩

/-- Under `IsLiteralAugmentation`, any set `A` with at least two distinct elements cannot itself be
independent (and hence fails `IsBikernel A`). -/
theorem IsLiteralAugmentation.not_isBikernel_of_nontrivial {A : Set D}
    (hA : IsLiteralAugmentation A) {a₁ a₂ : D} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (hne : a₁ ≠ a₂) :
    ¬ (strictDoubleToBicoloredDigraph D).IsBikernel A := by
  intro hB
  obtain ⟨u⟩ := (((isLiteralAugmentation_iff A).mp hA) a₁ a₁ ha₁ a₂ ha₂).2.1
  have hadj : ((strictDoubleToBicoloredDigraph D).colorDigraph .one).Adj a₁ a₂ := by
    rw [BicoloredDigraph.colorDigraph_one, strictDoubleToBicoloredDigraph_arc1_adj]
    exact ⟨u⟩
  exact hB.not_adj ha₁ ha₂ hne .one hadj

end Augmentations

/-! ### 4. Separation and Non-Vacuity Witnesses on Canonical `SquareDouble` -/

section Witnesses

/-- Multi-object (`#A = 2`) unique-pair augmentation witness on `SquareDouble (Discrete (Fin 2))`
with `A = Set.univ`, showing `IsUniquePairAugmentation A` and `IsBikernel A` while `A` is not a
literal augmentation. -/
theorem squareDouble_discrete2_uniquePairAugmentation_and_isBikernel :
    let A : Set (SquareDouble (Discrete (Fin 2))) := Set.univ
    IsUniquePairAugmentation A ∧
      (strictDoubleToBicoloredDigraph (SquareDouble (Discrete (Fin 2)))).IsBikernel A ∧
      (∃ x ∈ A, ∃ y ∈ A, x ≠ y) ∧
      ¬ IsLiteralAugmentation A := by
  intro A
  have hU : IsUniquePairAugmentation A := by
    rw [isUniquePairAugmentation_iff]
    intro d
    have hsub : Subsingleton (d.as ⟶ d.as) :=
      ⟨fun f g ↦ by cases f; cases g; rfl⟩
    refine ⟨⟨d, trivial, ⟨𝟙 d.as⟩, hsub, ?_⟩, ⟨d, trivial, ⟨𝟙 d⟩, hsub, ?_⟩⟩
    · intro b _ ⟨M⟩; exact SquareDouble.ext (Discrete.ext (Discrete.eq_of_hom M))
    · intro b' _ ⟨u⟩; exact SquareDouble.ext (Discrete.ext (Discrete.eq_of_hom u)).symm
  have : Nonempty (SquareDouble (Discrete (Fin 2))) := ⟨SquareDouble.mk ⟨0⟩⟩
  have hB : (strictDoubleToBicoloredDigraph (SquareDouble (Discrete (Fin 2)))).IsBikernel A :=
    hU.isBikernel
  have h2 : ∃ x ∈ A, ∃ y ∈ A, x ≠ y := by
    refine ⟨SquareDouble.mk ⟨0⟩, trivial, SquareDouble.mk ⟨1⟩, trivial, fun h ↦ ?_⟩
    have h01 : (0 : Fin 2) = 1 := congrArg (fun x ↦ x.as.as) h; cases h01
  have hnotLit : ¬ IsLiteralAugmentation A := by
    intro hLit
    obtain ⟨u⟩ := (((isLiteralAugmentation_iff A).mp hLit) (SquareDouble.mk ⟨0⟩)
      (SquareDouble.mk ⟨0⟩) trivial (SquareDouble.mk ⟨1⟩) trivial).2.1
    let u' : Discrete.mk (0 : Fin 2) ⟶ Discrete.mk 1 := u
    have h01 : (0 : Fin 2) = 1 := Discrete.eq_of_hom u'
    cases h01
  exact ⟨hU, hB, h2, hnotLit⟩

/-- Two-object indiscrete category where every ordered pair has a unique morphism. -/
inductive Indiscrete2 : Type
  | zero : Indiscrete2
  | one : Indiscrete2
  deriving DecidableEq

/-- Small category structure on `Indiscrete2`. -/
instance instSmallCategoryIndiscrete2 : SmallCategory Indiscrete2 where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

/-- Witness on `SquareDouble Indiscrete2`: `IsPointedAugmentation` holds (via `{mk .zero}`),
`Set.univ` satisfies `IsLiteralAugmentation` and `HasBikernel` holds, while `Set.univ` fails both
`IsUniquePairAugmentation` and `IsBikernel`. -/
theorem squareDouble_indiscrete2_separation :
    IsPointedAugmentation (SquareDouble Indiscrete2) ∧
      (strictDoubleToBicoloredDigraph (SquareDouble Indiscrete2)).IsBikernel
        {SquareDouble.mk Indiscrete2.zero} ∧
      IsLiteralAugmentation (Set.univ : Set (SquareDouble Indiscrete2)) ∧
      ¬ IsUniquePairAugmentation (Set.univ : Set (SquareDouble Indiscrete2)) ∧
      ¬ (strictDoubleToBicoloredDigraph (SquareDouble Indiscrete2)).IsBikernel Set.univ ∧
      (strictDoubleToBicoloredDigraph (SquareDouble Indiscrete2)).HasBikernel := by
  have hP : IsPointedAugmentation (SquareDouble Indiscrete2) := by
    rw [isPointedAugmentation_iff]
    exact ⟨SquareDouble.mk Indiscrete2.zero, fun _ ↦
      ⟨⟨⟨PUnit.unit⟩, ⟨fun _ _ ↦ rfl⟩⟩, ⟨⟨PUnit.unit⟩, ⟨fun _ _ ↦ rfl⟩⟩⟩⟩
  have hU0 : IsUniquePairAugmentation ({SquareDouble.mk Indiscrete2.zero} :
      Set (SquareDouble Indiscrete2)) := by
    rw [isUniquePairAugmentation_iff]
    intro _
    exact ⟨⟨SquareDouble.mk Indiscrete2.zero, rfl, ⟨PUnit.unit⟩, ⟨fun _ _ ↦ rfl⟩,
        fun _ hb _ ↦ hb⟩,
      ⟨SquareDouble.mk Indiscrete2.zero, rfl, ⟨PUnit.unit⟩, ⟨fun _ _ ↦ rfl⟩,
        fun _ hb' _ ↦ hb'⟩⟩
  have hB0 : (strictDoubleToBicoloredDigraph (SquareDouble Indiscrete2)).IsBikernel
      {SquareDouble.mk Indiscrete2.zero} :=
    IsPointedAugmentation.isBikernel_singleton hU0
  have hLit : IsLiteralAugmentation (Set.univ : Set (SquareDouble Indiscrete2)) := by
    rw [isLiteralAugmentation_iff]
    intro _ _ _ _ _
    exact ⟨⟨⟨PUnit.unit⟩, ⟨fun _ _ ↦ rfl⟩⟩, ⟨⟨PUnit.unit⟩, ⟨fun _ _ ↦ rfl⟩⟩⟩
  have hne01 : (SquareDouble.mk Indiscrete2.zero : SquareDouble Indiscrete2) ≠
      SquareDouble.mk Indiscrete2.one := fun h ↦ by cases congrArg SquareDouble.as h
  have hnotB :
      ¬ (strictDoubleToBicoloredDigraph (SquareDouble Indiscrete2)).IsBikernel Set.univ :=
    hLit.not_isBikernel_of_nontrivial (Set.mem_univ _) (Set.mem_univ _) hne01
  have hnotU : ¬ IsUniquePairAugmentation (Set.univ : Set (SquareDouble Indiscrete2)) := by
    intro hU
    have : Nonempty (SquareDouble Indiscrete2) := ⟨SquareDouble.mk Indiscrete2.zero⟩
    exact hnotB hU.isBikernel
  have hHas : (strictDoubleToBicoloredDigraph (SquareDouble Indiscrete2)).HasBikernel := by
    rw [BicoloredDigraph.hasBikernel_iff]
    exact ⟨{SquareDouble.mk Indiscrete2.zero}, hB0⟩
  exact ⟨hP, hB0, hLit, hnotU, hnotB, hHas⟩

/-- Two-object pointed category with zero object `zero` and two endomorphisms on `one`. -/
inductive PointedEndo2 : Type
  | zero : PointedEndo2
  | one : PointedEndo2
  deriving DecidableEq

/-- Explicit morphism type for `PointedEndo2`. -/
inductive PointedEndo2Hom : PointedEndo2 → PointedEndo2 → Type
  | zeroZero : PointedEndo2Hom .zero .zero
  | zeroOne : PointedEndo2Hom .zero .one
  | oneZero : PointedEndo2Hom .one .zero
  | oneOneId : PointedEndo2Hom .one .one
  | oneOneZero : PointedEndo2Hom .one .one
  deriving DecidableEq

/-- Identity morphism in `PointedEndo2`. -/
def pointedEndo2Id : (x : PointedEndo2) → PointedEndo2Hom x x
  | .zero => .zeroZero
  | .one => .oneOneId

/-- Composition of morphisms in `PointedEndo2`. -/
def pointedEndo2Comp :
    {x y z : PointedEndo2} → PointedEndo2Hom x y → PointedEndo2Hom y z → PointedEndo2Hom x z
  | .zero, _, .zero, _, _ => .zeroZero
  | .zero, _, .one, _, _ => .zeroOne
  | .one, _, .zero, _, _ => .oneZero
  | .one, .zero, .one, _, _ => .oneOneZero
  | .one, .one, .one, .oneOneId, g => g
  | .one, .one, .one, .oneOneZero, _ => .oneOneZero

/-- Small category structure on `PointedEndo2`. -/
instance instSmallCategoryPointedEndo2 : SmallCategory PointedEndo2 where
  Hom := PointedEndo2Hom
  id := pointedEndo2Id
  comp := pointedEndo2Comp
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

/-- `SquareDouble PointedEndo2` is a non-degenerate pointed double category whose hom-type on `one`
has two distinct morphisms. -/
theorem squareDouble_pointedEndo2_witness :
    IsPointedAugmentation (SquareDouble PointedEndo2) ∧
      ¬ Subsingleton (PointedEndo2.one ⟶ PointedEndo2.one) := by
  refine ⟨?_, ?_⟩
  · rw [isPointedAugmentation_iff]
    refine ⟨SquareDouble.mk PointedEndo2.zero, fun d ↦ ?_⟩
    rcases d with ⟨_ | _⟩
    · refine ⟨⟨⟨PointedEndo2Hom.zeroZero⟩, ⟨fun f g ↦ by cases f; cases g; rfl⟩⟩,
        ⟨⟨PointedEndo2Hom.zeroZero⟩, ⟨fun f g ↦ by cases f; cases g; rfl⟩⟩⟩
    · refine ⟨⟨⟨PointedEndo2Hom.zeroOne⟩, ⟨fun f g ↦ by cases f; cases g; rfl⟩⟩,
        ⟨⟨PointedEndo2Hom.oneZero⟩, ⟨fun f g ↦ by cases f; cases g; rfl⟩⟩⟩
  · intro hsub
    have heq : (PointedEndo2Hom.oneOneId : PointedEndo2.one ⟶ PointedEndo2.one) =
        PointedEndo2Hom.oneOneZero :=
      hsub.elim PointedEndo2Hom.oneOneId PointedEndo2Hom.oneOneZero
    cases heq

/-- Two-object poset category `zero ≤ one` (`zero ⟶ one`, no morphism `one ⟶ zero`). -/
inductive Poset2 : Type
  | zero : Poset2
  | one : Poset2
  deriving DecidableEq

/-- Integer rank of `Poset2` (`zero ↦ 0`, `one ↦ 1`). -/
def Poset2.toNat : Poset2 → ℕ
  | .zero => 0
  | .one => 1

/-- Small category structure on `Poset2` (`0 ≤ 1`). -/
instance instSmallCategoryPoset2 : SmallCategory Poset2 where
  Hom x y := PLift (x.toNat ≤ y.toNat)
  id _ := ⟨le_rfl⟩
  comp f g := ⟨le_trans f.down g.down⟩

private theorem poset2_transGen_le {c : ArcColor} {u v : SquareDouble Poset2}
    (h : Relation.TransGen ((strictDoubleToBicoloredDigraph (SquareDouble Poset2)).colorDigraph
      c).Adj u v) :
    u.as.toNat ≤ v.as.toNat := by
  induction h with
  | single hadj =>
    cases c
    · rw [BicoloredDigraph.colorDigraph_one, strictDoubleToBicoloredDigraph_arc1_adj] at hadj
      rcases hadj with ⟨f⟩; exact f.down
    · rw [BicoloredDigraph.colorDigraph_two, strictDoubleToBicoloredDigraph_arc2_adj] at hadj
      rcases hadj with ⟨M⟩; exact M.down
  | tail _ hadj ih =>
    cases c
    · rw [BicoloredDigraph.colorDigraph_one, strictDoubleToBicoloredDigraph_arc1_adj] at hadj
      rcases hadj with ⟨f⟩; exact le_trans ih f.down
    · rw [BicoloredDigraph.colorDigraph_two, strictDoubleToBicoloredDigraph_arc2_adj] at hadj
      rcases hadj with ⟨M⟩; exact le_trans ih M.down

/-- Negative witness: `SquareDouble Poset2` has NO bikernel, and `∅` satisfies
`IsLiteralAugmentation ∅` vacuously without `HasBikernel`, proving `A.Nonempty` is strictly
necessary for Theorem 10 under `IsLiteralAugmentation`. -/
theorem squareDouble_poset2_not_hasBikernel :
    ¬ (strictDoubleToBicoloredDigraph (SquareDouble Poset2)).HasBikernel ∧
      IsLiteralAugmentation (∅ : Set (SquareDouble Poset2)) := by
  refine ⟨?_, fun _ _ ha ↦ ha.elim⟩
  rw [BicoloredDigraph.hasBikernel_iff]
  rintro ⟨B, hB⟩
  rw [BicoloredDigraph.isBikernel_iff] at hB
  rcases hB with ⟨⟨b, hb⟩, hind, habs, hdom⟩
  have h01 : ((strictDoubleToBicoloredDigraph (SquareDouble Poset2)).colorDigraph .one).Adj
      (SquareDouble.mk Poset2.zero) (SquareDouble.mk Poset2.one) := by
    rw [BicoloredDigraph.colorDigraph_one, strictDoubleToBicoloredDigraph_arc1_adj]
    exact ⟨⟨Nat.zero_le 1⟩⟩
  have hne : (SquareDouble.mk Poset2.zero : SquareDouble Poset2) ≠
      SquareDouble.mk Poset2.one := fun h ↦ by cases congrArg SquareDouble.as h
  rcases b with ⟨_ | _⟩
  · have h1not : (SquareDouble.mk Poset2.one : SquareDouble Poset2) ∉ B := fun h1 ↦
      (BicoloredDigraph.isIndependentByMonochromaticPaths_iff_not_transGen _ _).mp
        hind hb h1 hne .one (.single h01)
    obtain ⟨x, hx, htr⟩ := (BicoloredDigraph.isAbsorbentColor1_iff_transGen _ _).mp habs h1not
    rcases x with ⟨_ | _⟩
    · have htr' : Relation.TransGen
          ((strictDoubleToBicoloredDigraph (SquareDouble Poset2)).colorDigraph .one).Adj
          (SquareDouble.mk Poset2.one) (SquareDouble.mk Poset2.zero) := by
        simpa [BicoloredDigraph.colorDigraph_one] using htr
      have hbad := poset2_transGen_le htr'
      simp [Poset2.toNat] at hbad
    · exact (BicoloredDigraph.isIndependentByMonochromaticPaths_iff_not_transGen _ _).mp
        hind hb hx hne .one (.single h01)
  · have h0not : (SquareDouble.mk Poset2.zero : SquareDouble Poset2) ∉ B := fun h0 ↦
      (BicoloredDigraph.isIndependentByMonochromaticPaths_iff_not_transGen _ _).mp
        hind h0 hb hne .one (.single h01)
    obtain ⟨x, hx, htr⟩ := (BicoloredDigraph.isDominantColor2_iff_transGen _ _).mp hdom h0not
    rcases x with ⟨_ | _⟩
    · exact (BicoloredDigraph.isIndependentByMonochromaticPaths_iff_not_transGen _ _).mp
        hind hx hb hne .one (.single h01)
    · have htr' : Relation.TransGen
          ((strictDoubleToBicoloredDigraph (SquareDouble Poset2)).colorDigraph .two).Adj
          (SquareDouble.mk Poset2.one) (SquareDouble.mk Poset2.zero) := by
        simpa [BicoloredDigraph.colorDigraph_two] using htr
      have hbad := poset2_transGen_le htr'
      simp [Poset2.toNat] at hbad

/-- Empty category with no objects, used to verify necessity of `[Nonempty D]` in Theorem 10. -/
inductive EmptyCat : Type

/-- Small category structure on `EmptyCat`. -/
instance instSmallCategoryEmptyCat : SmallCategory EmptyCat where
  Hom x _ := nomatch x
  id x := nomatch x
  comp {x} _ _ := nomatch x

/-- Empty double category witness: `SquareDouble EmptyCat` satisfies `IsUniquePairAugmentation ∅`
vacuously yet has no bikernel, showing `[Nonempty D]` is strictly necessary in Theorem 10. -/
theorem squareDouble_empty_uniquePairAugmentation_not_hasBikernel :
    IsUniquePairAugmentation (∅ : Set (SquareDouble EmptyCat)) ∧
      ¬ (strictDoubleToBicoloredDigraph (SquareDouble EmptyCat)).HasBikernel := by
  constructor
  · rw [isUniquePairAugmentation_iff]
    intro d
    exact nomatch d.as
  · rw [BicoloredDigraph.hasBikernel_iff]
    rintro ⟨B, hB⟩
    rw [BicoloredDigraph.isBikernel_iff] at hB
    rcases hB with ⟨⟨d, _⟩, -⟩
    exact nomatch d.as

end Witnesses

end Papers.arxiv_2503_11923
