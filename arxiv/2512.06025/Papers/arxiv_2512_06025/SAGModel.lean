module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thierry Coquand, Jonas Hofer, Christian
   Sattler, "A Note About Models of Synthetic Algebraic Geometry", arXiv:2512.06025,
   https://arxiv.org/abs/2512.06025. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06025.CobarModality
public import Papers.arxiv_2512_06025.QuotientAlgebras
public import Mathlib.CategoryTheory.Yoneda

import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Section 2.2 (Part II): Cobar-Modal Models of Synthetic Algebraic Geometry

This module completes Subsection 2.2 (*A model*, `note.tex`, lines 246–252 and 300–320) of
Coquand–Höfer–Sattler, *A Note About Models of Synthetic Algebraic Geometry* (`arXiv:2512.06025`),
under standard Lean axioms.

Combining Corollary 2.3 (`quotAlgCubicalRingHom` / `corollary_2_3_cubicalRingHom_universal`) with
cobar strictification (`strictify_cubicalPresheafRingHom`), we construct the cobar-modal presheaf
of finite presentations `fpPresheaf`, the modal presented `R`-algebra presheaves
`presentedAlgPresheaf ξ`, their strictified universal property into all cobar-modal Kan h-set
presheaf rings (`presentedAlgPresheaf_modal_universal`, specialized to discrete fields and `ℤ`),
and verify the Synthetic Algebraic Geometry axioms 1–4 (`sag_axiom1_nontriviality` through
`sag_axiom4_zariski_local_epimorphism`).

## Main declarations

* `FpDatum`, `fpPresheaf`, `fpPresheafLevelEquiv`, `isModalPresheaf_fpPresheaf`:
  external presheaf `FP(L) = Σ_{n, m : ℕ} Δ(L[X_1, ..., X_n]^m)` and its cobar modality.
* `fiberPresentedAlg`, `presentedAlgPresheaf`, `presentedAlgPresheafRing`,
  `isModalPresheaf_presentedAlgPresheaf`:
  presented `R`-algebra presheaf `A(L, ξ) = Δ(L[X_1, ..., X_n] / (q_1, ..., q_m))` and its cobar
  modality.
* `presentedAlgPresheaf_modal_universal`, `presentedAlgPresheaf_modal_universal_field`,
  `presentedAlgPresheaf_modal_universal_int`:
  strictified homotopy universal property of `A(ξ)` into all cobar-modal Kan h-set presheaf rings.
* `sag_axiom1_nontriviality`, `specPresheaf`, `isModalPresheaf_specPresheaf`,
  `specPresheafIsoCoyoneda`, `sag_axiom2_synthetic_quasi_coherence`,
  `sag_axiom3_spec_internal_choice`, `sag_axiom4_zariski_local_epimorphism`:
  verification of Synthetic Algebraic Geometry axioms 1–4 in the cobar-modal presheaf model.

## Source correspondence

* `note.tex`, Subsection 2.2 (`lines 246–252` and `300–320`,
  `arXiv:2512.06025`).

## Formalization Notes

None.
-/

public section

universe v u

namespace Papers.arxiv_2512_06025

open CategoryTheory Opposite

/-! ### 1. Presheaf of Finite Presentations `FP` and Cobar-Modal Algebras `A(ξ)` -/

/-- External datum of a finite presentation over a commutative ring `L`: numbers of generators `n`
and relations `m` together with `m` polynomials in `L[X_1, ..., X_n]` (`note.tex`, line 308). -/
structure FpDatum (L : Type u) [CommRing L] : Type u where
  /-- Number of polynomial generators `n`. -/
  numVars : ℕ
  /-- Number of defining polynomial relations `m`. -/
  numRels : ℕ
  /-- Defining polynomial relations `(q_1, ..., q_m)`. -/
  rels : Fin numRels → MvPolynomial (Fin numVars) L

/-- Functorial action on `FpDatum` along a ring homomorphism `f : L →+* M`. -/
@[expose] noncomputable def FpDatum.map {L M : Type u} [CommRing L] [CommRing M] (f : L →+* M)
    (ξ : FpDatum L) : FpDatum M where
  numVars := ξ.numVars
  numRels := ξ.numRels
  rels j := MvPolynomial.map f (ξ.rels j)

/-- Set-valued presheaf of finite presentations `L ↦ FpDatum L.obj`. -/
noncomputable abbrev fpSetFunctor (k : Type u) [CommRing k] : FpCommAlgCat k ⥤ Type u where
  obj L := FpDatum L.obj
  map f := TypeCat.ofHom (FpDatum.map f.hom.hom.toRingHom)
  map_id _ := by
    ext ξ; rcases ξ with ⟨n, m, q⟩
    change FpDatum.map (RingHom.id _) ⟨n, m, q⟩ = ⟨n, m, q⟩
    dsimp only [FpDatum.map]
    congr; funext j; exact MvPolynomial.map_id (q j)
  map_comp f g := by
    ext ξ; rcases ξ with ⟨n, m, q⟩
    change FpDatum.map (g.hom.hom.toRingHom.comp f.hom.hom.toRingHom) ⟨n, m, q⟩ =
      FpDatum.map g.hom.hom.toRingHom (FpDatum.map f.hom.hom.toRingHom ⟨n, m, q⟩)
    dsimp only [FpDatum.map]
    congr; funext j
    exact (MvPolynomial.map_map f.hom.hom.toRingHom g.hom.hom.toRingHom (q j)).symm

/-- The presheaf `FP` of finite presentations:
`FP(L) = Δ(Σ_{n, m : ℕ} L[X_1, ..., X_n]^m) ≅ Σ_{n, m : ℕ} Δ(L[X_1, ..., X_n])^m`
(`note.tex`, lines 306–310). -/
noncomputable abbrev fpPresheaf (k : Type u) [CommRing k] : CubicalPresheaf k :=
  constPresheaf (fpSetFunctor k)

/-- Levelwise isomorphism identifying `FP(L)` at every cube dimension with the dependent sum
`Σ (n m : ℕ), ((Δ(L[X_1, ..., X_n])).power m)`. -/
@[expose] def fpPresheafLevelEquiv {k : Type u} [CommRing k] (L : FpCommAlgCat k) (c : Cubeᵒᵖ) :
    ((fpPresheaf k).obj L).obj c ≃
      Σ (n m : ℕ), ((CubeSet.const.obj (MvPolynomial (Fin n) L.obj)).power m).obj c where
  toFun ξ := ⟨ξ.numVars, ξ.numRels, ξ.rels⟩
  invFun := fun ⟨n, m, q⟩ ↦ ⟨n, m, q⟩
  left_inv ξ := by cases ξ; rfl
  right_inv := fun ⟨_, _, _⟩ ↦ rfl

/-- `fpPresheaf k` (`FP`) is cobar modal (`note.tex`, line 310). -/
theorem isModalPresheaf_fpPresheaf (k : Type u) [CommRing k] :
    IsModalPresheaf (fpPresheaf k) :=
  lemma_2_1_2_constPresheaf_is_modal (fpSetFunctor k)

/-- Fiber cubical set `A(L, ξ) = Δ(L[X_1, ..., X_n] / (q_1, ..., q_m))` associated to any local
presentation `ξ : FpDatum L.obj` (`note.tex`, line 316). -/
noncomputable abbrev fiberPresentedAlg {k : Type u} [CommRing k] (L : FpCommAlgCat k)
    (ξ : FpDatum L.obj) : CubeSet.{u} :=
  CubeSet.const.obj (QuotAlg L.obj ξ.numVars ξ.numRels ξ.rels)

/-- Base-change of a global presentation `ξ : FpAlgSite k` to `FpDatum L.obj`. -/
noncomputable abbrev siteToFpDatum {k : Type u} [CommRing k] (ξ : FpAlgSite k)
    (L : FpCommAlgCat k) : FpDatum L.obj where
  numVars := ξ.numVars
  numRels := ξ.numRels
  rels j := MvPolynomial.map (algebraMap k L.obj) (ξ.rels j)

lemma map_rels_mem_span {k : Type u} [CommRing k] (ξ : FpAlgSite k)
    {L M : FpCommAlgCat k} (f : L ⟶ M) :
    Ideal.span (Set.range (siteToFpDatum ξ L).rels) ≤
      (Ideal.span (Set.range (siteToFpDatum ξ M).rels)).comap
        (MvPolynomial.map f.hom.hom.toRingHom) := by
  rw [Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  change MvPolynomial.map f.hom.hom.toRingHom
      (MvPolynomial.map (algebraMap k L.obj) (ξ.rels j)) ∈
    Ideal.span (Set.range (siteToFpDatum ξ M).rels)
  have halg : f.hom.hom.toRingHom.comp (algebraMap k L.obj) = algebraMap k M.obj :=
    RingHom.ext fun r ↦ f.hom.hom.commutes r
  rw [MvPolynomial.map_map, halg]
  exact Ideal.subset_span ⟨j, rfl⟩

/-- Stage-`L` quotient algebra `L[X_1, ..., X_n] / (q_1, ..., q_m)` for `ξ : FpAlgSite k`. -/
noncomputable abbrev PresentedAlgObj {k : Type u} [CommRing k] (ξ : FpAlgSite k)
    (L : FpCommAlgCat k) : Type u :=
  QuotAlg L.obj ξ.numVars ξ.numRels (siteToFpDatum ξ L).rels

/-- Induced ring homomorphism `PresentedAlgObj ξ L →+* PresentedAlgObj ξ M` along `f : L ⟶ M`. -/
@[expose] noncomputable def presentedAlgMap {k : Type u} [CommRing k] (ξ : FpAlgSite k)
    {L M : FpCommAlgCat k} (f : L ⟶ M) : PresentedAlgObj ξ L →+* PresentedAlgObj ξ M :=
  Ideal.quotientMap (Ideal.span (Set.range (siteToFpDatum ξ M).rels))
    (MvPolynomial.map f.hom.hom.toRingHom) (map_rels_mem_span ξ f)

@[simp]
lemma presentedAlgMap_mk {k : Type u} [CommRing k] (ξ : FpAlgSite k) {L M : FpCommAlgCat k}
    (f : L ⟶ M) (p : MvPolynomial (Fin ξ.numVars) L.obj) :
    presentedAlgMap ξ f (Ideal.Quotient.mk (Ideal.span (Set.range (siteToFpDatum ξ L).rels)) p) =
      Ideal.Quotient.mk (Ideal.span (Set.range (siteToFpDatum ξ M).rels))
        (MvPolynomial.map f.hom.hom.toRingHom p) :=
  Ideal.quotientMap_mk

/-- Set-valued presheaf `L ↦ L[X_1, ..., X_n] / (q_1, ..., q_m)` for a presentation
`ξ : FpAlgSite k`. -/
noncomputable abbrev presentedAlgSetFunctor {k : Type u} [CommRing k]
    (ξ : FpAlgSite k) : FpCommAlgCat k ⥤ Type u where
  obj L := PresentedAlgObj ξ L
  map f := TypeCat.ofHom (presentedAlgMap ξ f)
  map_id L := by
    refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    simp only [types_id_apply, TypeCat.hom_ofHom]
    exact congrArg (Ideal.Quotient.mk (Ideal.span (Set.range (siteToFpDatum ξ L).rels)))
      (MvPolynomial.map_id p)
  map_comp {L M N} f g := by
    refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    simp only [types_comp_apply, TypeCat.hom_ofHom]
    exact congrArg (Ideal.Quotient.mk (Ideal.span (Set.range (siteToFpDatum ξ N).rels)))
      (MvPolynomial.map_map f.hom.hom.toRingHom g.hom.hom.toRingHom p).symm

/-- External cubical presheaf `A(ξ)` sending `L ↦ Δ(L[X_1, ..., X_n] / (q_1, ..., q_m))`
(`note.tex`, lines 314–319). -/
noncomputable abbrev presentedAlgPresheaf {k : Type u} [CommRing k] (ξ : FpAlgSite k) :
    CubicalPresheaf k :=
  constPresheaf (presentedAlgSetFunctor ξ)

/-- Strict cubical presheaf ring structure on `presentedAlgPresheaf ξ`. -/
noncomputable def presentedAlgStrictRing {k : Type u} [CommRing k] (ξ : FpAlgSite k) :
    StrictCubicalPresheafRing (presentedAlgPresheaf ξ) where
  toCubicalPresheafRing :=
    { level := fun L ↦ constCubicalRingObj (PresentedAlgObj ξ L)
      zero_nat := fun f ↦ by ext _ _; exact map_zero (presentedAlgMap ξ f)
      one_nat := fun f ↦ by ext _ _; exact map_one (presentedAlgMap ξ f)
      add_nat := fun f ↦ by
        ext _ (p : Fin 2 → PresentedAlgObj ξ _)
        exact (map_add (presentedAlgMap ξ f) (p 0) (p 1)).symm
      neg_nat := fun f ↦ by
        ext _ (x : PresentedAlgObj ξ _)
        exact (map_neg (presentedAlgMap ξ f) x).symm
      mul_nat := fun f ↦ by
        ext _ (p : Fin 2 → PresentedAlgObj ξ _)
        exact (map_mul (presentedAlgMap ξ f) (p 0) (p 1)).symm }
  levelStrict L :=
    { add_assoc := fun (x y z : PresentedAlgObj ξ L) ↦ add_assoc x y z
      zero_add := fun (x : PresentedAlgObj ξ L) ↦ zero_add x
      add_comm := fun (x y : PresentedAlgObj ξ L) ↦ add_comm x y
      neg_add_cancel := fun (x : PresentedAlgObj ξ L) ↦ neg_add_cancel x
      mul_assoc := fun (x y z : PresentedAlgObj ξ L) ↦ mul_assoc x y z
      one_mul := fun (x : PresentedAlgObj ξ L) ↦ one_mul x
      mul_comm := fun (x y : PresentedAlgObj ξ L) ↦ mul_comm x y
      left_distrib := fun (x y z : PresentedAlgObj ξ L) ↦ left_distrib x y z }

/-- Cubical presheaf ring structure on `presentedAlgPresheaf ξ`. -/
noncomputable def presentedAlgPresheafRing {k : Type u} [CommRing k] (ξ : FpAlgSite k) :
    CubicalPresheafRing (presentedAlgPresheaf ξ) :=
  (presentedAlgStrictRing ξ).toCubicalPresheafRing

/-- `presentedAlgPresheaf ξ` is cobar modal for every presentation `ξ : FpAlgSite k`. -/
theorem isModalPresheaf_presentedAlgPresheaf {k : Type u} [CommRing k] (ξ : FpAlgSite k) :
    IsModalPresheaf (presentedAlgPresheaf ξ) :=
  lemma_2_1_2_constPresheaf_is_modal (presentedAlgSetFunctor ξ)

/-- Canonical `R`-algebra structure map `R ⟶ A(ξ)` in `CubicalPresheaf k`. -/
noncomputable def ringToPresentedAlg {k : Type u} [CommRing k] (ξ : FpAlgSite k) :
    CubicalPresheafRingHom (ringPresheafRing k) (presentedAlgPresheafRing ξ) where
  toNatTrans :=
    { app := fun L ↦
        { app := fun _ ↦ TypeCat.ofHom (algebraMap L.obj (PresentedAlgObj ξ L)) }
      naturality := fun L M f ↦ by
        ext _ (l : L.obj)
        change Ideal.Quotient.mk (Ideal.span (Set.range (siteToFpDatum ξ M).rels))
            (MvPolynomial.C (f.hom.hom l)) =
          presentedAlgMap ξ f
            (Ideal.Quotient.mk (Ideal.span (Set.range (siteToFpDatum ξ L).rels))
              (MvPolynomial.C l))
        rw [presentedAlgMap_mk, MvPolynomial.map_C]; rfl }
  map_zero L := ⟨constPathOfEq (map_zero (algebraMap L.obj (PresentedAlgObj ξ L)))⟩
  map_one L := ⟨constPathOfEq (map_one (algebraMap L.obj (PresentedAlgObj ξ L)))⟩
  map_add L (x y : L.obj) :=
    ⟨constPathOfEq (map_add (algebraMap L.obj (PresentedAlgObj ξ L)) x y)⟩
  map_neg L (x : L.obj) :=
    ⟨constPathOfEq (map_neg (algebraMap L.obj (PresentedAlgObj ξ L)) x)⟩
  map_mul L (x y : L.obj) :=
    ⟨constPathOfEq (map_mul (algebraMap L.obj (PresentedAlgObj ξ L)) x y)⟩

/-- Distinguished `i`-th generator global section `X_i : 1 ⟶ A(ξ)`. -/
noncomputable def presentedAlgGen {k : Type u} [CommRing k] (ξ : FpAlgSite k)
    (i : Fin ξ.numVars) : ptPresheaf k ⟶ presentedAlgPresheaf ξ where
  app L :=
    { app := fun _ ↦ TypeCat.ofHom fun _ ↦
        (Ideal.Quotient.mk (Ideal.span (Set.range (siteToFpDatum ξ L).rels))
          (MvPolynomial.X i) : PresentedAlgObj ξ L) }
  naturality {L M} f := by
    ext _ _
    change Ideal.Quotient.mk (Ideal.span (Set.range (siteToFpDatum ξ M).rels))
        (MvPolynomial.X i) =
      presentedAlgMap ξ f
        (Ideal.Quotient.mk (Ideal.span (Set.range (siteToFpDatum ξ L).rels))
          (MvPolynomial.X i))
    rw [presentedAlgMap_mk, MvPolynomial.map_X]

private def evalHomotopyPath {X Y : CubeSet.{u}} {f g : X ⟶ Y} (H : CubeSet.Homotopy f g)
    (x : X.obj (op (Cube.mk 0))) :
    CubeSet.Path Y (f.app (op (Cube.mk 0)) x) (g.app (op (Cube.mk 0)) x) where
  val := H.hom.app (op (Cube.mk 0)) x
  src := ConcreteCategory.congr_hom (NatTrans.congr_app H.hom_d₀ (op (Cube.mk 0))) x
  tgt := ConcreteCategory.congr_hom (NatTrans.congr_app H.hom_d₁ (op (Cube.mk 0))) x

/-- **Main Cobar-Modal Universal Property of `A(ξ)` (`note.tex`, lines 314–319)**:
When `k` is a finitely presented algebra over a commutative principal ideal ring `R` (covering
both discrete fields and `ℤ`), `presentedAlgPresheaf ξ` (`A(L, ξ) = Δ(L[X_1, ..., X_n] / (q_j))`)
satisfies the **strictly natural** homotopy universal property of
`R[X_1, ..., X_n] / (q_1, ..., q_m)` with respect to every **cobar-modal** Kan h-set cubical
presheaf ring `(B, RB)`: given `u : R ⟶ B` and global elements `x : Fin ξ.numVars → (1 ⟶ B)`
annihilating `ξ.rels` up to path at every stage `L`, there exists a strictly natural
`CubicalPresheafRingHom` `w : presentedAlgPresheafRing ξ ⟶ RB` extending `u` up to path and
sending `presentedAlgGen ξ i` to `x i` up to path, unique up to levelwise cubical `Homotopy`. -/
theorem presentedAlgPresheaf_modal_universal {R : Type v} [CommRing R] [IsPrincipalIdealRing R]
    {k : Type u} [CommRing k] [Algebra R k] [Algebra.FinitePresentation R k]
    (ξ : FpAlgSite k)
    {B : CubicalPresheaf k} [∀ N, CubeSet.IsKan (B.obj N)] [∀ N, CubeSet.IsHSet (B.obj N)]
    (RB : CubicalPresheafRing B) (hB : IsModalPresheaf B)
    (u : CubicalPresheafRingHom (ringPresheafRing k) RB)
    (x : Fin ξ.numVars → (ptPresheaf k ⟶ B))
    (hq : ∀ (L : FpCommAlgCat k) (j : Fin ξ.numRels),
      Nonempty (CubeSet.Path (B.obj L)
        (evalFpClosedTerm (RB.level L)
          (fun l : L.obj ↦ (u.toNatTrans.app L).app (op (Cube.mk 0)) l)
          (fun i ↦ ((x i).app L).app (op (Cube.mk 0)) PUnit.unit)
          (FpAlgTerm.mvPolyToClosedTerm ((siteToFpDatum ξ L).rels j)))
        (RB.level L).zeroPt)) :
    (∃ w : CubicalPresheafRingHom (presentedAlgPresheafRing ξ) RB,
      (∀ (L : FpCommAlgCat k) (l : L.obj),
        Nonempty (CubeSet.Path (B.obj L)
          ((w.toNatTrans.app L).app (op (Cube.mk 0))
            (((ringToPresentedAlg ξ).toNatTrans.app L).app (op (Cube.mk 0)) l))
          ((u.toNatTrans.app L).app (op (Cube.mk 0)) l))) ∧
      (∀ (L : FpCommAlgCat k) (i : Fin ξ.numVars),
        Nonempty (CubeSet.Path (B.obj L)
          ((w.toNatTrans.app L).app (op (Cube.mk 0))
            (((presentedAlgGen ξ i).app L).app (op (Cube.mk 0)) PUnit.unit))
          (((x i).app L).app (op (Cube.mk 0)) PUnit.unit)))) ∧
    (∀ w₁ w₂ : CubicalPresheafRingHom (presentedAlgPresheafRing ξ) RB,
      (∀ (L : FpCommAlgCat k) (l : L.obj),
        Nonempty (CubeSet.Path (B.obj L)
          ((w₁.toNatTrans.app L).app (op (Cube.mk 0))
            (((ringToPresentedAlg ξ).toNatTrans.app L).app (op (Cube.mk 0)) l))
          ((u.toNatTrans.app L).app (op (Cube.mk 0)) l))) →
      (∀ (L : FpCommAlgCat k) (i : Fin ξ.numVars),
        Nonempty (CubeSet.Path (B.obj L)
          ((w₁.toNatTrans.app L).app (op (Cube.mk 0))
            (((presentedAlgGen ξ i).app L).app (op (Cube.mk 0)) PUnit.unit))
          (((x i).app L).app (op (Cube.mk 0)) PUnit.unit))) →
      (∀ (L : FpCommAlgCat k) (l : L.obj),
        Nonempty (CubeSet.Path (B.obj L)
          ((w₂.toNatTrans.app L).app (op (Cube.mk 0))
            (((ringToPresentedAlg ξ).toNatTrans.app L).app (op (Cube.mk 0)) l))
          ((u.toNatTrans.app L).app (op (Cube.mk 0)) l))) →
      (∀ (L : FpCommAlgCat k) (i : Fin ξ.numVars),
        Nonempty (CubeSet.Path (B.obj L)
          ((w₂.toNatTrans.app L).app (op (Cube.mk 0))
            (((presentedAlgGen ξ i).app L).app (op (Cube.mk 0)) PUnit.unit))
          (((x i).app L).app (op (Cube.mk 0)) PUnit.unit))) →
      ∀ L : FpCommAlgCat k,
        Nonempty (CubeSet.Homotopy (w₁.toNatTrans.app L) (w₂.toNatTrans.app L))) := by
  let algRL : ∀ L : FpCommAlgCat k, Algebra R L.obj :=
    fun L ↦ RingHom.toAlgebra ((algebraMap k L.obj).comp (algebraMap R k))
  have hfpL : ∀ L : FpCommAlgCat k, @Algebra.FinitePresentation R L.obj _ _ (algRL L) :=
    fun L ↦ by
      let _ : Algebra R L.obj := algRL L
      have : IsScalarTower R k L.obj := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have : Algebra.FinitePresentation k L.obj := L.property
      exact Algebra.FinitePresentation.trans R k L.obj
  let x₀ : ∀ L : FpCommAlgCat k, Fin ξ.numVars → (B.obj L).obj (op (Cube.mk 0)) :=
    fun L i ↦ ((x i).app L).app (op (Cube.mk 0)) PUnit.unit
  let v : ∀ L : FpCommAlgCat k,
      CubicalRingHom ((presentedAlgPresheafRing ξ).level L) (RB.level L) :=
    fun L ↦ @quotAlgCubicalRingHom R _ _ L.obj _ (algRL L) (hfpL L) ξ.numVars ξ.numRels
      (siteToFpDatum ξ L).rels (B.obj L) _ (RB.level L) (u.level L) (x₀ L) (hq L)
  have hv_alg : ∀ (L : FpCommAlgCat k) (l : L.obj),
      Nonempty (CubeSet.Path (B.obj L)
        ((v L).toHom.app (op (Cube.mk 0))
          (algebraMap L.obj (PresentedAlgObj ξ L) l))
        ((u.toNatTrans.app L).app (op (Cube.mk 0)) l)) :=
    fun L l ↦ @quotAlgCubicalRingHom_algebraMap R _ _ L.obj _ (algRL L) (hfpL L) ξ.numVars ξ.numRels
      (siteToFpDatum ξ L).rels (B.obj L) _ (RB.level L) (u.level L) (x₀ L) (hq L) l
  have hv_gen : ∀ (L : FpCommAlgCat k) (i : Fin ξ.numVars),
      Nonempty (CubeSet.Path (B.obj L)
        ((v L).toHom.app (op (Cube.mk 0))
          (Ideal.Quotient.mk (Ideal.span (Set.range (siteToFpDatum ξ L).rels))
            (MvPolynomial.X i)))
        (x₀ L i)) :=
    fun L i ↦ @quotAlgCubicalRingHom_X R _ _ L.obj _ (algRL L) (hfpL L) ξ.numVars ξ.numRels
      (siteToFpDatum ξ L).rels (B.obj L) _ (RB.level L) (u.level L) (x₀ L) (hq L) i
  have hv_coh : ∀ {L M : FpCommAlgCat k} (f : L ⟶ M),
      Nonempty (CubeSet.Homotopy ((v L).toHom ≫ B.map f)
        ((presentedAlgPresheaf ξ).map f ≫ (v M).toHom)) := by
    intro L M f
    refine ⟨constHomotopyOfPath fun (z : PresentedAlgObj ξ L) ↦ Classical.choice ?_⟩
    change Nonempty (CubeSet.Path (B.obj M)
      ((B.map f).app (op (Cube.mk 0)) ((v L).toHom.app (op (Cube.mk 0)) z))
      ((v M).toHom.app (op (Cube.mk 0)) (presentedAlgMap ξ f z)))
    rw [← pathSetoid_r_iff, ← Quotient.eq]
    let _ : CommRing (Quotient (pathSetoid (B.obj L))) := (RB.level L).pathQuotientCommRing
    let _ : CommRing (Quotient (pathSetoid (B.obj M))) := (RB.level M).pathQuotientCommRing
    let mapB : Quotient (pathSetoid (B.obj L)) →+* Quotient (pathSetoid (B.obj M)) :=
      { toFun := Quotient.lift
          (fun b ↦ Quotient.mk (pathSetoid (B.obj M)) ((B.map f).app (op (Cube.mk 0)) b))
          fun _ _ ⟨p⟩ ↦ Quotient.sound ⟨CubeSet.Path.map (B.map f) p⟩
        map_one' := by
          have h := ConcreteCategory.congr_hom
            (NatTrans.congr_app (RB.one_nat f) (op (Cube.mk 0))) PUnit.unit
          exact congrArg (Quotient.mk (pathSetoid (B.obj M))) h
        map_mul' := fun a b ↦ Quotient.inductionOn₂ a b fun b₁ b₂ ↦ by
          have hmul := ConcreteCategory.congr_hom
            (NatTrans.congr_app (RB.mul_nat f) (op (Cube.mk 0))) (pairCube b₁ b₂)
          have hp : (powerMap 2 (B.map f)).app (op (Cube.mk 0)) (pairCube b₁ b₂) =
              pairCube ((B.map f).app (op (Cube.mk 0)) b₁)
                ((B.map f).app (op (Cube.mk 0)) b₂) := by
            ext j; fin_cases j <;> rfl
          exact congrArg (Quotient.mk (pathSetoid (B.obj M)))
            (hmul.symm.trans (congrArg ((RB.level M).mul.app _) hp))
        map_zero' := by
          have h := ConcreteCategory.congr_hom
            (NatTrans.congr_app (RB.zero_nat f) (op (Cube.mk 0))) PUnit.unit
          exact congrArg (Quotient.mk (pathSetoid (B.obj M))) h
        map_add' := fun a b ↦ Quotient.inductionOn₂ a b fun b₁ b₂ ↦ by
          have hadd := ConcreteCategory.congr_hom
            (NatTrans.congr_app (RB.add_nat f) (op (Cube.mk 0))) (pairCube b₁ b₂)
          have hp : (powerMap 2 (B.map f)).app (op (Cube.mk 0)) (pairCube b₁ b₂) =
              pairCube ((B.map f).app (op (Cube.mk 0)) b₁)
                ((B.map f).app (op (Cube.mk 0)) b₂) := by
            ext j; fin_cases j <;> rfl
          exact congrArg (Quotient.mk (pathSetoid (B.obj M)))
            (hadd.symm.trans (congrArg ((RB.level M).add.app _) hp)) }
    let _ : Algebra L.obj (Quotient (pathSetoid (B.obj M))) :=
      @RingHom.toAlgebra L.obj (Quotient (pathSetoid (B.obj M))) _
        (RB.level M).pathQuotientCommRing.toCommSemiring
        ((quotCubicalRingBaseHom (RB.level M) (u.level M)).comp f.hom.hom.toRingHom)
    let ψ₁ : PresentedAlgObj ξ L →ₐ[L.obj] Quotient (pathSetoid (B.obj M)) :=
      { toRingHom := mapB.comp
          { toFun := fun w ↦ Quotient.mk (pathSetoid (B.obj L))
              ((v L).toHom.app (op (Cube.mk 0)) w)
            map_one' := Quotient.sound (v L).map_one
            map_mul' := fun a b ↦ Quotient.sound ((v L).map_mul a b)
            map_zero' := Quotient.sound (v L).map_zero
            map_add' := fun a b ↦ Quotient.sound ((v L).map_add a b) }
        commutes' := fun l ↦ by
          obtain ⟨pl⟩ := hv_alg L l
          have h1 : Quotient.mk (pathSetoid (B.obj M))
              ((B.map f).app (op (Cube.mk 0))
                ((v L).toHom.app (op (Cube.mk 0)) (algebraMap L.obj (PresentedAlgObj ξ L) l))) =
              Quotient.mk (pathSetoid (B.obj M))
                ((B.map f).app (op (Cube.mk 0)) ((u.toNatTrans.app L).app (op (Cube.mk 0)) l)) :=
            Quotient.sound ⟨CubeSet.Path.map (B.map f) pl⟩
          have hnat := ConcreteCategory.congr_hom
            (NatTrans.congr_app (u.toNatTrans.naturality f) (op (Cube.mk 0))) l
          exact h1.trans (congrArg (Quotient.mk _) hnat.symm) }
    let ψ₂ : PresentedAlgObj ξ L →ₐ[L.obj] Quotient (pathSetoid (B.obj M)) :=
      { toRingHom :=
          ({ toFun := fun w ↦ Quotient.mk (pathSetoid (B.obj M))
               ((v M).toHom.app (op (Cube.mk 0)) w)
             map_one' := Quotient.sound (v M).map_one
             map_mul' := fun a b ↦ Quotient.sound ((v M).map_mul a b)
             map_zero' := Quotient.sound (v M).map_zero
             map_add' := fun a b ↦ Quotient.sound ((v M).map_add a b) } :
            PresentedAlgObj ξ M →+* Quotient (pathSetoid (B.obj M))).comp (presentedAlgMap ξ f)
        commutes' := fun l ↦ by
          have halg : presentedAlgMap ξ f (algebraMap L.obj (PresentedAlgObj ξ L) l) =
              algebraMap M.obj (PresentedAlgObj ξ M) (f.hom.hom l) := by
            dsimp only [presentedAlgMap]
            change Ideal.quotientMap _ _ _ (Ideal.Quotient.mk _ (MvPolynomial.C l)) =
              Ideal.Quotient.mk _ (MvPolynomial.C (f.hom.hom l))
            rw [Ideal.quotientMap_mk, MvPolynomial.map_C]; rfl
          change Quotient.mk (pathSetoid (B.obj M))
              ((v M).toHom.app (op (Cube.mk 0))
                (presentedAlgMap ξ f (algebraMap L.obj (PresentedAlgObj ξ L) l))) = _
          rw [halg]
          exact Quotient.sound (hv_alg M (f.hom.hom l)) }
    have hψ : ψ₁ = ψ₂ := by
      apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      intro i
      obtain ⟨pxL⟩ := hv_gen L i
      obtain ⟨pxM⟩ := hv_gen M i
      have h1 : ψ₁ (Ideal.Quotient.mk _ (MvPolynomial.X i)) =
          Quotient.mk (pathSetoid (B.obj M)) ((B.map f).app (op (Cube.mk 0)) (x₀ L i)) :=
        Quotient.sound ⟨CubeSet.Path.map (B.map f) pxL⟩
      have hnatx := ConcreteCategory.congr_hom
        (NatTrans.congr_app ((x i).naturality f) (op (Cube.mk 0))) PUnit.unit
      have hgen_map : presentedAlgMap ξ f (Ideal.Quotient.mk _ (MvPolynomial.X i)) =
          Ideal.Quotient.mk _ (MvPolynomial.X i) := by
        dsimp only [presentedAlgMap]
        rw [Ideal.quotientMap_mk, MvPolynomial.map_X]
      have h2 : ψ₂ (Ideal.Quotient.mk _ (MvPolynomial.X i)) =
          Quotient.mk (pathSetoid (B.obj M)) (x₀ M i) := by
        change Quotient.mk (pathSetoid (B.obj M))
          ((v M).toHom.app (op (Cube.mk 0))
            (presentedAlgMap ξ f (Ideal.Quotient.mk _ (MvPolynomial.X i)))) = _
        rw [hgen_map]
        exact Quotient.sound ⟨pxM⟩
      exact h1.trans ((congrArg (Quotient.mk _) hnatx.symm).trans h2.symm)
    exact AlgHom.congr_fun hψ z
  obtain ⟨w, hw⟩ := strictify_cubicalPresheafRingHom (presentedAlgPresheafRing ξ) RB hB v hv_coh
  refine ⟨⟨w, fun L l ↦ ?_, fun L i ↦ ?_⟩, fun w₁ w₂ hl₁ hx₁ hl₂ hx₂ L ↦ ?_⟩
  · obtain ⟨H⟩ := hw L
    obtain ⟨pl⟩ := hv_alg L l
    exact ⟨(evalHomotopyPath H _).symm.trans pl⟩
  · obtain ⟨H⟩ := hw L
    obtain ⟨pi⟩ := hv_gen L i
    exact ⟨(evalHomotopyPath H _).symm.trans pi⟩
  · have := @corollary_2_3_cubicalRingHom_universal R _ _ L.obj _ (algRL L) (hfpL L) ξ.numVars
      ξ.numRels (siteToFpDatum ξ L).rels (B.obj L) _ (RB.level L) (u.level L) (x₀ L) (hq L)
    exact this.2 (w₁.level L) (w₂.level L) (hl₁ L) (hx₁ L) (hl₂ L) (hx₂ L)

/-- Specialization of `presentedAlgPresheaf_modal_universal` when `k` is a finitely presented
algebra over a discrete field `F` (`note.tex`, line 249). -/
theorem presentedAlgPresheaf_modal_universal_field {F : Type v} [Field F]
    {k : Type u} [CommRing k] [Algebra F k] [Algebra.FinitePresentation F k]
    (ξ : FpAlgSite k)
    {B : CubicalPresheaf k} [∀ N, CubeSet.IsKan (B.obj N)] [∀ N, CubeSet.IsHSet (B.obj N)]
    (RB : CubicalPresheafRing B) (hB : IsModalPresheaf B)
    (u : CubicalPresheafRingHom (ringPresheafRing k) RB)
    (x : Fin ξ.numVars → (ptPresheaf k ⟶ B))
    (hq : ∀ (L : FpCommAlgCat k) (j : Fin ξ.numRels),
      Nonempty (CubeSet.Path (B.obj L)
        (evalFpClosedTerm (RB.level L)
          (fun l : L.obj ↦ (u.toNatTrans.app L).app (op (Cube.mk 0)) l)
          (fun i ↦ ((x i).app L).app (op (Cube.mk 0)) PUnit.unit)
          (FpAlgTerm.mvPolyToClosedTerm ((siteToFpDatum ξ L).rels j)))
        (RB.level L).zeroPt)) :
    ∃ w : CubicalPresheafRingHom (presentedAlgPresheafRing ξ) RB,
      (∀ (L : FpCommAlgCat k) (l : L.obj),
        Nonempty (CubeSet.Path (B.obj L)
          ((w.toNatTrans.app L).app (op (Cube.mk 0))
            (((ringToPresentedAlg ξ).toNatTrans.app L).app (op (Cube.mk 0)) l))
          ((u.toNatTrans.app L).app (op (Cube.mk 0)) l))) ∧
      (∀ (L : FpCommAlgCat k) (i : Fin ξ.numVars),
        Nonempty (CubeSet.Path (B.obj L)
          ((w.toNatTrans.app L).app (op (Cube.mk 0))
            (((presentedAlgGen ξ i).app L).app (op (Cube.mk 0)) PUnit.unit))
          (((x i).app L).app (op (Cube.mk 0)) PUnit.unit))) :=
  (presentedAlgPresheaf_modal_universal (R := F) ξ RB hB u x hq).1

/-- Specialization of `presentedAlgPresheaf_modal_universal` when `k` is a finitely presented
`ℤ`-algebra (`note.tex`, line 249). -/
theorem presentedAlgPresheaf_modal_universal_int {k : Type u} [CommRing k]
    [Algebra.FinitePresentation ℤ k] (ξ : FpAlgSite k)
    {B : CubicalPresheaf k} [∀ N, CubeSet.IsKan (B.obj N)] [∀ N, CubeSet.IsHSet (B.obj N)]
    (RB : CubicalPresheafRing B) (hB : IsModalPresheaf B)
    (u : CubicalPresheafRingHom (ringPresheafRing k) RB)
    (x : Fin ξ.numVars → (ptPresheaf k ⟶ B))
    (hq : ∀ (L : FpCommAlgCat k) (j : Fin ξ.numRels),
      Nonempty (CubeSet.Path (B.obj L)
        (evalFpClosedTerm (RB.level L)
          (fun l : L.obj ↦ (u.toNatTrans.app L).app (op (Cube.mk 0)) l)
          (fun i ↦ ((x i).app L).app (op (Cube.mk 0)) PUnit.unit)
          (FpAlgTerm.mvPolyToClosedTerm ((siteToFpDatum ξ L).rels j)))
        (RB.level L).zeroPt)) :
    ∃ w : CubicalPresheafRingHom (presentedAlgPresheafRing ξ) RB,
      (∀ (L : FpCommAlgCat k) (l : L.obj),
        Nonempty (CubeSet.Path (B.obj L)
          ((w.toNatTrans.app L).app (op (Cube.mk 0))
            (((ringToPresentedAlg ξ).toNatTrans.app L).app (op (Cube.mk 0)) l))
          ((u.toNatTrans.app L).app (op (Cube.mk 0)) l))) ∧
      (∀ (L : FpCommAlgCat k) (i : Fin ξ.numVars),
        Nonempty (CubeSet.Path (B.obj L)
          ((w.toNatTrans.app L).app (op (Cube.mk 0))
            (((presentedAlgGen ξ i).app L).app (op (Cube.mk 0)) PUnit.unit))
          (((x i).app L).app (op (Cube.mk 0)) PUnit.unit))) :=
  (presentedAlgPresheaf_modal_universal (R := ℤ) ξ RB hB u x hq).1

/-! ### 2. Verification of Synthetic Algebraic Geometry Axioms 1–4 (`note.tex`, lines 248, 319) -/

/-- **SAG Axiom 1 (Local / Global Nontriviality of `R`)**:
At stage `L`, `0 = 1` up to path in `ringPresheaf k` iff `Subsingleton L.obj`, and globally `0 ≠ 1`
in `ringPresheaf k` whenever `k` is nontrivial. -/
theorem sag_axiom1_nontriviality (k : Type u) [CommRing k] :
    (∀ L : FpCommAlgCat k,
      Nonempty (CubeSet.Path ((ringPresheaf k).obj L)
        ((ringPresheafRing k).level L).zeroPt ((ringPresheafRing k).level L).onePt) ↔
      Subsingleton L.obj) ∧
    (Nontrivial k →
      (ringPresheafRing k).zero ≠ (ringPresheafRing k).one) := by
  refine ⟨fun L ↦ ⟨fun ⟨p⟩ ↦ ?_, fun hsub ↦ ?_⟩, fun _ heq ↦ ?_⟩
  · have h01 : (0 : L.obj) = (1 : L.obj) := by
      have hs : ((ringPresheaf k).obj L).map (op (Cube.face 0 0 false)) p.val = (0 : L.obj) := p.src
      have ht : ((ringPresheaf k).obj L).map (op (Cube.face 0 0 true)) p.val = (1 : L.obj) := p.tgt
      exact hs.symm.trans ht
    exact subsingleton_of_zero_eq_one h01
  · exact ⟨constPathOfEq (hsub.elim _ _)⟩
  · let K₀ : FpCommAlgCat k := FpCommAlgCat.of k k
    have h01 : (0 : k) = (1 : k) :=
      ConcreteCategory.congr_hom
        (NatTrans.congr_app (NatTrans.congr_app heq K₀) (op (Cube.mk 0))) PUnit.unit
    exact zero_ne_one h01

/-- Set-valued affine spectrum functor `L ↦ (presentedAlg ξ →ₐ[k] L.obj)` associated to a finite
presentation `ξ : FpAlgSite k`. -/
noncomputable abbrev specSetFunctor {k : Type u} [CommRing k] (ξ : FpAlgSite k) :
    FpCommAlgCat k ⥤ Type u where
  obj L := presentedAlg ξ →ₐ[k] L.obj
  map f := TypeCat.ofHom fun x ↦ f.hom.hom.comp x
  map_id _ := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact AlgHom.id_comp x
  map_comp _ _ := rfl

/-- Modal affine spectrum presheaf `Spec(A(ξ))(L) = Δ(AlgHom_k(presentedAlg ξ, L))`. -/
noncomputable abbrev specPresheaf {k : Type u} [CommRing k] (ξ : FpAlgSite k) :
    CubicalPresheaf k :=
  specSetFunctor ξ ⋙ CubeSet.const

/-- `specPresheaf ξ` is cobar modal for every presentation `ξ : FpAlgSite k`. -/
theorem isModalPresheaf_specPresheaf {k : Type u} [CommRing k] (ξ : FpAlgSite k) :
    IsModalPresheaf (specPresheaf ξ) :=
  CubeSet.isCobarModal_constPresheaf (fpAlgSiteFunctor k) (specSetFunctor ξ)

private noncomputable def specPtHom {k : Type u} [CommRing k] {ξ : FpAlgSite k}
    {L : FpCommAlgCat k} (x : presentedAlg ξ →ₐ[k] L.obj) :
    (fpAlgSiteFunctor k).obj ξ ⟶ L :=
  FpCommAlgCat.ofHom (L := (fpAlgSiteFunctor k).obj ξ) (M := L) x

private lemma specPtHom_hom {k : Type u} [CommRing k] {ξ : FpAlgSite k}
    {L : FpCommAlgCat k} (x : presentedAlg ξ →ₐ[k] L.obj) :
    (specPtHom x).hom.hom = x := rfl

/-- Natural isomorphism identifying `specPresheaf ξ` with the constant corepresentable presheaf
`coyoneda.obj (op ((fpAlgSiteFunctor k).obj ξ)) ⋙ CubeSet.const`. -/
noncomputable def specPresheafIsoCoyoneda {k : Type u} [CommRing k] (ξ : FpAlgSite k) :
    specPresheaf ξ ≅ coyoneda.obj (op ((fpAlgSiteFunctor k).obj ξ)) ⋙ CubeSet.const :=
  NatIso.ofComponents
    (fun L ↦
      { hom := { app := fun _ ↦ TypeCat.ofHom fun x ↦ specPtHom x }
        inv := { app := fun _ ↦ TypeCat.ofHom fun g ↦ g.hom.hom }
        hom_inv_id := by ext _ _; rfl
        inv_hom_id := by
          ext _ g
          apply ObjectProperty.hom_ext
          apply CommAlgCat.hom_ext
          rfl })
    fun _ ↦ by
      ext _ _
      apply ObjectProperty.hom_ext
      apply CommAlgCat.hom_ext
      rfl

/-- Evaluation morphism `specPresheaf ξ ⟶ ringPresheaf k` attached to an element
`a : presentedAlg ξ`. -/
@[expose] noncomputable def specEvalHom {k : Type u} [CommRing k] (ξ : FpAlgSite k)
    (a : presentedAlg ξ) : specPresheaf ξ ⟶ ringPresheaf k where
  app L := { app := fun _ ↦ TypeCat.ofHom fun (x : presentedAlg ξ →ₐ[k] L.obj) ↦ x a }
  naturality _ _ _ := rfl

/-- **SAG Axiom 2 (Synthetic Quasi-Coherence / Duality `A(ξ) ≃ (Spec(A(ξ)) ⟶ R)`)**:
Evaluation at the universal point `id : presentedAlg ξ →ₐ[k] presentedAlg ξ` yields a canonical
bijection (preserving `0, 1, +, *` of `ringPresheafRing k`) between `presentedAlg ξ` and natural
transformations `specPresheaf ξ ⟶ ringPresheaf k`. -/
theorem sag_axiom2_synthetic_quasi_coherence {k : Type u} [CommRing k] (ξ : FpAlgSite k) :
    Function.Bijective (specEvalHom ξ) ∧
    (∀ (L : FpCommAlgCat k) (x : presentedAlg ξ →ₐ[k] L.obj),
      ((specEvalHom ξ 0).app L).app (op (Cube.mk 0)) x = ((ringPresheafRing k).level L).zeroPt ∧
      ((specEvalHom ξ 1).app L).app (op (Cube.mk 0)) x = ((ringPresheafRing k).level L).onePt) ∧
    ∀ (a b : presentedAlg ξ) (L : FpCommAlgCat k) (x : presentedAlg ξ →ₐ[k] L.obj),
      ((specEvalHom ξ (a + b)).app L).app (op (Cube.mk 0)) x =
        ((ringPresheafRing k).level L).addPt
          (((specEvalHom ξ a).app L).app (op (Cube.mk 0)) x)
          (((specEvalHom ξ b).app L).app (op (Cube.mk 0)) x) ∧
      ((specEvalHom ξ (a * b)).app L).app (op (Cube.mk 0)) x =
        ((ringPresheafRing k).level L).mulPt
          (((specEvalHom ξ a).app L).app (op (Cube.mk 0)) x)
          (((specEvalHom ξ b).app L).app (op (Cube.mk 0)) x) := by
  let U : FpCommAlgCat k := (fpAlgSiteFunctor k).obj ξ
  let idPt : presentedAlg ξ →ₐ[k] U.obj := AlgHom.id k (presentedAlg ξ)
  refine ⟨⟨fun a b hab ↦ ?_, fun φ ↦ ?_⟩, fun _ x ↦ ⟨map_zero x, map_one x⟩,
    fun a b _ x ↦ ⟨map_add x a b, map_mul x a b⟩⟩
  · exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app hab U) (op (Cube.mk 0))) idPt
  · let a₀ : presentedAlg ξ := (φ.app U).app (op (Cube.mk 0)) idPt
    refine ⟨a₀, ?_⟩
    ext L m (x : presentedAlg ξ →ₐ[k] L.obj)
    rcases m with ⟨⟨d⟩⟩
    change ((specEvalHom ξ a₀).app L).app (op (Cube.mk d)) x =
      (φ.app L).app (op (Cube.mk d)) x
    have hproj : (φ.app L).app (op (Cube.mk d)) x = (φ.app L).app (op (Cube.mk 0)) x :=
      ConcreteCategory.congr_hom ((φ.app L).naturality (op (Cube.proj d))) x
    rw [hproj]
    have hnat := ConcreteCategory.congr_hom
      (NatTrans.congr_app (φ.naturality (specPtHom x)) (op (Cube.mk 0))) idPt
    exact hnat.symm

/-- **SAG Axiom 3 (Internal Choice / Projectivity of `Spec(A(ξ))`)**:
Every morphism `p : E ⟶ specPresheaf ξ` in `CubicalPresheaf k` that is levelwise surjective on
`0`-cubes admits a strict natural section `s : specPresheaf ξ ⟶ E` satisfying
`s ≫ p = 𝟙 (specPresheaf ξ)`. -/
theorem sag_axiom3_spec_internal_choice {k : Type u} [CommRing k] (ξ : FpAlgSite k)
    {E : CubicalPresheaf k} (p : E ⟶ specPresheaf ξ)
    (hsurj : ∀ (L : FpCommAlgCat k) (x : presentedAlg ξ →ₐ[k] L.obj),
      ∃ e : (E.obj L).obj (op (Cube.mk 0)), (p.app L).app (op (Cube.mk 0)) e = x) :
    ∃ s : specPresheaf ξ ⟶ E, s ≫ p = 𝟙 (specPresheaf ξ) := by
  let U : FpCommAlgCat k := (fpAlgSiteFunctor k).obj ξ
  let idPt : presentedAlg ξ →ₐ[k] U.obj := AlgHom.id k (presentedAlg ξ)
  obtain ⟨e₀, he₀⟩ := hsurj U idPt
  let s : specPresheaf ξ ⟶ E :=
    { app := fun L ↦ constCubeHom fun (x : presentedAlg ξ →ₐ[k] L.obj) ↦
        (E.map (specPtHom x)).app (op (Cube.mk 0)) e₀
      naturality := fun L M f ↦ by
        ext m (x : presentedAlg ξ →ₐ[k] L.obj)
        rcases m with ⟨⟨d⟩⟩
        dsimp only [NatTrans.comp_app, types_comp_apply, TypeCat.Fun.toFun_apply,
          TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, unop_op, Cube.mk_dim]
        rw [constCubeHom_app, constCubeHom_app]
        dsimp only [unop_op, Cube.mk_dim]
        have hnat := ConcreteCategory.congr_hom
          ((E.map f).naturality (op (Cube.proj d)))
          ((E.map (specPtHom x)).app (op (Cube.mk 0)) e₀)
        refine (hnat.trans ?_).symm
        apply congrArg ((E.obj M).map (op (Cube.proj d)))
        have hcomp : specPtHom x ≫ f = specPtHom (f.hom.hom.comp x) := by
          apply ObjectProperty.hom_ext
          apply CommAlgCat.hom_ext
          rfl
        have hmap := ConcreteCategory.congr_hom
          (NatTrans.congr_app (E.map_comp (specPtHom x) f) (op (Cube.mk 0))) e₀
        exact hmap.symm.trans (by rw [hcomp]; rfl) }
  refine ⟨s, ?_⟩
  ext L m (x : presentedAlg ξ →ₐ[k] L.obj)
  rcases m with ⟨⟨d⟩⟩
  dsimp only [NatTrans.comp_app, NatTrans.id_app, types_comp_apply, types_id_apply,
    TypeCat.Fun.toFun_apply, s, unop_op, Cube.mk_dim]
  rw [constCubeHom_app]
  dsimp only [unop_op, Cube.mk_dim]
  have h1 := ConcreteCategory.congr_hom ((p.app L).naturality (op (Cube.proj d)))
    ((E.map (specPtHom x)).app (op (Cube.mk 0)) e₀)
  refine h1.trans ?_
  change (p.app L).app (op (Cube.mk 0))
    ((E.map (specPtHom x)).app (op (Cube.mk 0)) e₀) = x
  have h2 := ConcreteCategory.congr_hom
    (NatTrans.congr_app (p.naturality (specPtHom x)) (op (Cube.mk 0))) e₀
  dsimp only [NatTrans.comp_app, types_comp_apply] at h2
  refine h2.trans ?_
  change (specPtHom x).hom.hom.comp ((p.app U).app (op (Cube.mk 0)) e₀) = x
  rw [he₀, specPtHom_hom]
  exact AlgHom.comp_id x

private lemma span_range_comp_eq_top {A : Type u} [CommRing A] {S : Type*} [CommRing S]
    {r : ℕ} {f : Fin r → A} (hcov : Ideal.span (Set.range f) = ⊤) (g : A →+* S) :
    Ideal.span (Set.range (fun j ↦ g (f j))) = (⊤ : Ideal S) := by
  have h1 : Set.range (fun j ↦ g (f j)) = g '' Set.range f := Set.range_comp g f
  rw [h1, ← Ideal.map_span, hcov, Ideal.map_top]

/-- **SAG Axiom 4 (Zariski Local Epimorphism / Standard Open Cover Property)**:
Given elements `f : Fin r → presentedAlg ξ` generating the unit ideal
`Ideal.span (Set.range f) = ⊤` (defining a standard Zariski open cover of `Spec(A(ξ))`), at every
stage `L` and point `x : presentedAlg ξ →ₐ[k] L.obj` the images `x ∘ f` generate the unit ideal of
`L.obj`, and for every field-valued `k`-point `y : presentedAlg ξ →ₐ[k] F` (`[Field F]`), at least
one `y (f j)` is invertible. -/
theorem sag_axiom4_zariski_local_epimorphism {k : Type u} [CommRing k] (ξ : FpAlgSite k)
    {r : ℕ} (f : Fin r → presentedAlg ξ) (hcov : Ideal.span (Set.range f) = ⊤) :
    (∀ (L : FpCommAlgCat k) (x : presentedAlg ξ →ₐ[k] L.obj),
      Ideal.span (Set.range (fun j ↦ x (f j))) = (⊤ : Ideal L.obj)) ∧
    (∀ {F : Type v} [Field F] [Algebra k F] (y : presentedAlg ξ →ₐ[k] F),
      ∃ j : Fin r, IsUnit (y (f j))) := by
  refine ⟨fun _ x ↦ span_range_comp_eq_top hcov x.toRingHom, fun {F} _ _ y ↦ ?_⟩
  by_contra! hnonunit
  have hzero : ∀ j : Fin r, y (f j) = 0 := fun j ↦ by
    by_cases hz : y (f j) = 0
    · exact hz
    · exact False.elim (hnonunit j (IsUnit.mk0 _ hz))
  have hbot : Ideal.span (Set.range (fun j ↦ y.toRingHom (f j))) ≤ (⊥ : Ideal F) := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact Ideal.mem_bot.mpr (hzero j)
  rw [span_range_comp_eq_top hcov y.toRingHom] at hbot
  exact bot_ne_top (top_le_iff.mp hbot)

end Papers.arxiv_2512_06025
