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

public import Papers.arxiv_2512_06025.Defs
public import PaperLib.AlgebraicTopology.CubeCategory.CobarModality

/-!
# Section 2.1: The Cobar Modality on Cubical Presheaves over the Affine Site

This module formalizes Subsection 2.1 (*The cobar modality*, Lemma 2.1) of Coquand–Höfer–Sattler,
*A Note About Models of Synthetic Algebraic Geometry* (`arXiv:2512.06025`), under standard Lean
axioms, by specializing the site-indexed cobar construction `CategoryTheory.CubeSet.cobar` along
the full, faithful, essentially surjective comparison functor
`fpAlgSiteFunctor k : FpAlgSite k ⥤ FpCommAlgCat k`.

## Main declarations

* `cobarModality`, `cobarModalityUnit`, `IsModalPresheaf`:
  the cobar endofunctor `D`, its natural unit `η_F : F ⟶ DF`, and the cobar modality predicate on
  `CubicalPresheaf k`.
* `instIsKanCobarModality`, `instIsHSetCobarModality`, `isModalPresheaf_cobarModality`:
  Kan and h-set preservation and modality idempotence (`DF` is cobar modal for every levelwise Kan
  h-set presheaf `F`).
* `lemma_2_1_1_cobar_strictify`: **Lemma 2.1(1)** — strictification of homotopy-coherent levelwise
  maps `v_L : F(L) ⟶ G(L)` into a strict natural transformation `w : F ⟶ DG` with `v_L ≫ η_{G,L}`
  homotopic (and hence path-equal on every cell) to `w_L`.
* `lemma_2_1_2_constPresheaf_is_modal` and `constPresheafModalityIso`: **Lemma 2.1(2)** — every
  constant cubical presheaf `Δ ∘ F` associated to a set-valued presheaf `F` is cobar modal (with
  natural isomorphism `Δ ∘ F ≅ D(Δ ∘ F)`), including `isModalPresheaf_ringPresheaf` for `R`.
* `strictify_into_modal_presheaf` and `strictify_cubicalPresheafRingHom`: direct strictification
  into any cobar-modal Kan h-set presheaf (and presheaf ring).

## Source correspondence

* `note.tex`, Subsection 2.1, Lemma 2.1 (`lines 229–245`,
  `arXiv:2512.06025`).

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2512_06025

open CategoryTheory Opposite

/-- The cobar endofunctor `D` on `CubicalPresheaf k`, indexed by the small presentation site
`fpAlgSiteFunctor k : FpAlgSite k ⥤ FpCommAlgCat k`. -/
noncomputable abbrev cobarModality (k : Type u) [CommRing k] :
    CubicalPresheaf k ⥤ CubicalPresheaf k :=
  CubeSet.cobar (fpAlgSiteFunctor k)

/-- The natural unit `η_F : F ⟶ DF` of the cobar modality on `CubicalPresheaf k`. -/
@[expose] noncomputable def cobarModalityUnit (k : Type u) [CommRing k] (F : CubicalPresheaf k) :
    F ⟶ (cobarModality k).obj F :=
  CubeSet.cobarUnit (fpAlgSiteFunctor k) F

/-- Naturality of `cobarModalityUnit k` with respect to morphisms `τ : F ⟶ G`. -/
theorem cobarModalityUnit_naturality {k : Type u} [CommRing k] {F G : CubicalPresheaf k}
    (τ : F ⟶ G) :
    τ ≫ cobarModalityUnit k G = cobarModalityUnit k F ≫ (cobarModality k).map τ :=
  CubeSet.cobarUnit_naturality (fpAlgSiteFunctor k) τ

/-- A cubical presheaf `G : CubicalPresheaf k` is cobar modal (`IsModalPresheaf G`) if its cobar
unit `η_G : G ⟶ DG` is a presheaf homotopy equivalence. -/
@[expose] def IsModalPresheaf {k : Type u} [CommRing k] (G : CubicalPresheaf k) : Prop :=
  CubeSet.IsCobarModal (fpAlgSiteFunctor k) G

/-- `cobarModality k` preserves levelwise Kan fibrancy. -/
instance instIsKanCobarModality {k : Type u} [CommRing k] (G : CubicalPresheaf k)
    [∀ M, CubeSet.IsKan (G.obj M)] (L : FpCommAlgCat k) :
    CubeSet.IsKan (((cobarModality k).obj G).obj L) :=
  CubeSet.instIsKanCobar (fpAlgSiteFunctor k) G L

/-- `cobarModality k` preserves levelwise Kan homotopy sets (`0`-types). -/
instance instIsHSetCobarModality {k : Type u} [CommRing k] (G : CubicalPresheaf k)
    [∀ M, CubeSet.IsHSet (G.obj M)] (L : FpCommAlgCat k) :
    CubeSet.IsHSet (((cobarModality k).obj G).obj L) :=
  CubeSet.instIsHSetCobar (fpAlgSiteFunctor k) G L

/-- For every levelwise Kan h-set presheaf `G`, `DG` is cobar modal. -/
theorem isModalPresheaf_cobarModality {k : Type u} [CommRing k] (G : CubicalPresheaf k)
    [∀ M, CubeSet.IsKan (G.obj M)] [∀ M, CubeSet.IsHSet (G.obj M)] :
    IsModalPresheaf ((cobarModality k).obj G) :=
  CubeSet.isCobarModal_cobar (fpAlgSiteFunctor k) G

/-- **Lemma 2.1(1)** (`note.tex`, lines 237–238): Given two cubical presheaves `F` and `G` such
that each `G(L)` is a Kan h-set, and a family of cubical maps `v L : F(L) ⟶ G(L)` commuting with
restriction up to cubical homotopy (`hv`), there exists a **strict** natural transformation
`w : F ⟶ DG` such that `v L ≫ η_{G,L}` is homotopic (and in particular path-equal on every `0`-cube)
to `w.app L` for all `L`. -/
theorem lemma_2_1_1_cobar_strictify {k : Type u} [CommRing k]
    {F G : CubicalPresheaf k} [∀ M, CubeSet.IsHSet (G.obj M)]
    (v : ∀ L : FpCommAlgCat k, F.obj L ⟶ G.obj L)
    (hv : ∀ {L M : FpCommAlgCat k} (f : L ⟶ M),
      Nonempty (CubeSet.Homotopy (v L ≫ G.map f) (F.map f ≫ v M))) :
    ∃ w : F ⟶ (cobarModality k).obj G,
      (∀ L : FpCommAlgCat k,
        Nonempty (CubeSet.Homotopy (v L ≫ (cobarModalityUnit k G).app L) (w.app L))) ∧
      (∀ (L : FpCommAlgCat k) (x : (F.obj L).obj (op (Cube.mk 0))),
        Nonempty (CubeSet.Path (((cobarModality k).obj G).obj L)
          ((cobarModalityUnit k G).app L |>.app (op (Cube.mk 0)) (v L |>.app (op (Cube.mk 0)) x))
          ((w.app L).app (op (Cube.mk 0)) x))) := by
  let hv' : ∀ {L M : FpCommAlgCat k} (f : L ⟶ M),
      CubeSet.Homotopy (v L ≫ G.map f) (F.map f ≫ v M) :=
    fun f ↦ Classical.choice (hv f)
  refine ⟨CubeSet.cobarStrictifyMap (fpAlgSiteFunctor k) v hv', fun L ↦ ?_, fun L x ↦ ?_⟩
  · exact ⟨CubeSet.cobarStrictifyMapHomotopy (fpAlgSiteFunctor k) v hv' L⟩
  · let H := CubeSet.cobarStrictifyMapHomotopy (fpAlgSiteFunctor k) v hv' L
    exact ⟨{
      val := H.hom.app (op (Cube.mk 0)) x
      src := ConcreteCategory.congr_hom (NatTrans.congr_app H.hom_d₀ (op (Cube.mk 0))) x
      tgt := ConcreteCategory.congr_hom (NatTrans.congr_app H.hom_d₁ (op (Cube.mk 0))) x }⟩

/-- Natural isomorphism `Δ ∘ F ≅ D(Δ ∘ F)` for any set-valued presheaf `F` on `FpCommAlgCat k`. -/
noncomputable def constPresheafModalityIso {k : Type u} [CommRing k]
    (F : FpCommAlgCat k ⥤ Type u) :
    constPresheaf F ≅ (cobarModality k).obj (constPresheaf F) :=
  CubeSet.constPresheafCobarIso (fpAlgSiteFunctor k) F

/-- **Lemma 2.1(2)** (`note.tex`, line 239): For every set-valued presheaf `F`, the associated
constant cubical presheaf `constPresheaf F` (`Δ ∘ F`) is cobar modal. -/
theorem lemma_2_1_2_constPresheaf_is_modal {k : Type u} [CommRing k]
    (F : FpCommAlgCat k ⥤ Type u) :
    IsModalPresheaf (constPresheaf F) :=
  CubeSet.isCobarModal_constPresheaf (fpAlgSiteFunctor k) F

/-- In particular, the affine line ring presheaf `ringPresheaf k` (`R(L) = Δ(L)`) is cobar modal. -/
theorem isModalPresheaf_ringPresheaf (k : Type u) [CommRing k] :
    IsModalPresheaf (ringPresheaf k) :=
  lemma_2_1_2_constPresheaf_is_modal _

/-- Strictification directly into any cobar-modal levelwise Kan h-set presheaf `G`. -/
theorem strictify_into_modal_presheaf {k : Type u} [CommRing k]
    {F G : CubicalPresheaf k} [∀ M, CubeSet.IsKan (G.obj M)] [∀ M, CubeSet.IsHSet (G.obj M)]
    (hG : IsModalPresheaf G)
    (v : ∀ L : FpCommAlgCat k, F.obj L ⟶ G.obj L)
    (hv : ∀ {L M : FpCommAlgCat k} (f : L ⟶ M),
      Nonempty (CubeSet.Homotopy (v L ≫ G.map f) (F.map f ≫ v M))) :
    ∃ w : F ⟶ G, ∀ L : FpCommAlgCat k, Nonempty (CubeSet.Homotopy (v L) (w.app L)) :=
  CubeSet.strictify_into_modal (fpAlgSiteFunctor k) hG v (fun f ↦ Classical.choice (hv f))

private def homotopyEvalPath {X Y : CubeSet.{u}} {f g : X ⟶ Y} (H : CubeSet.Homotopy f g)
    (x : X.obj (op (Cube.mk 0))) :
    CubeSet.Path Y (f.app (op (Cube.mk 0)) x) (g.app (op (Cube.mk 0)) x) where
  val := H.hom.app (op (Cube.mk 0)) x
  src := ConcreteCategory.congr_hom (NatTrans.congr_app H.hom_d₀ (op (Cube.mk 0))) x
  tgt := ConcreteCategory.congr_hom (NatTrans.congr_app H.hom_d₁ (op (Cube.mk 0))) x

/-- Strictify a homotopy-coherent family of levelwise `CubicalRingHom`s into a strictly natural
`CubicalPresheafRingHom` whenever the target cubical presheaf ring `(B, RB)` is cobar modal and
levelwise a Kan h-set. -/
theorem strictify_cubicalPresheafRingHom {k : Type u} [CommRing k]
    {A B : CubicalPresheaf k} [∀ M, CubeSet.IsKan (B.obj M)] [∀ M, CubeSet.IsHSet (B.obj M)]
    (RA : CubicalPresheafRing A) (RB : CubicalPresheafRing B)
    (hB : IsModalPresheaf B)
    (v : ∀ L : FpCommAlgCat k, CubicalRingHom (RA.level L) (RB.level L))
    (hv : ∀ {L M : FpCommAlgCat k} (f : L ⟶ M),
      Nonempty (CubeSet.Homotopy ((v L).toHom ≫ B.map f) (A.map f ≫ (v M).toHom))) :
    ∃ w : CubicalPresheafRingHom RA RB,
      ∀ L : FpCommAlgCat k, Nonempty (CubeSet.Homotopy (v L).toHom (w.toNatTrans.app L)) := by
  obtain ⟨wNat, hw⟩ := strictify_into_modal_presheaf hB (fun L ↦ (v L).toHom) hv
  let H : ∀ L, CubeSet.Homotopy (v L).toHom (wNat.app L) := fun L ↦ Classical.choice (hw L)
  refine ⟨{
    toNatTrans := wNat
    map_zero := fun L ↦
      let ⟨p₀⟩ := (v L).map_zero
      ⟨(homotopyEvalPath (H L) (RA.level L).zeroPt).symm.trans p₀⟩
    map_one := fun L ↦
      let ⟨p₁⟩ := (v L).map_one
      ⟨(homotopyEvalPath (H L) (RA.level L).onePt).symm.trans p₁⟩
    map_add := fun L x y ↦
      let ⟨padd⟩ := (v L).map_add x y
      let pxy := CubeSet.Path.map (RB.level L).add
        (pairPath (homotopyEvalPath (H L) x) (homotopyEvalPath (H L) y))
      ⟨((homotopyEvalPath (H L) ((RA.level L).addPt x y)).symm.trans padd).trans pxy⟩
    map_neg := fun L x ↦
      let ⟨pneg⟩ := (v L).map_neg x
      let px := CubeSet.Path.map (RB.level L).neg (homotopyEvalPath (H L) x)
      ⟨((homotopyEvalPath (H L) ((RA.level L).negPt x)).symm.trans pneg).trans px⟩
    map_mul := fun L x y ↦
      let ⟨pmul⟩ := (v L).map_mul x y
      let pxy := CubeSet.Path.map (RB.level L).mul
        (pairPath (homotopyEvalPath (H L) x) (homotopyEvalPath (H L) y))
      ⟨((homotopyEvalPath (H L) ((RA.level L).mulPt x y)).symm.trans pmul).trans pxy⟩ }, hw⟩

end Papers.arxiv_2512_06025
