module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Erik Bradley, Ángel Morán
   Ledezma, "Hearing the Serre invariant of a compact $p$-adic analytic manifold",
   arXiv:2511.20631, https://arxiv.org/abs/2511.20631, DOI: https://doi.org/10.1002/mana.70232.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.GroupLaw
public import TauCeti.AlgebraicGeometry.Fibers
public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange

import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Smooth

/-!
# Néron Models of Elliptic Curves over Local Fields

Formalizes the Néron model mapping property (`HasNeronMappingProperty`, `IsNeronModel`) and the
canonical integral-point isomorphism $\mathcal{E}(\mathcal{O}_K) \simeq+ E(K)$
(`SerreNumber.tex`, Section 4.2, lines 549–561, `arXiv:2511.20631`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_20631

/-! ### 1. Néron Model Universal Property (`SerreNumber.tex:549-561`) -/

section NeronModelDef

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj

universe u

/-- Underlying `Over (Spec K)` isomorphism from a generic-fibre group-scheme isomorphism. -/
@[expose] noncomputable def grpGenericFiberIsoOver {R K : Type u} [CommRing R] [Field K]
    [Algebra R K] {G : Grp (Over (Spec (.of K)))} {𝓜 : Grp (Over (Spec (.of R)))}
    (e : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).mapGrp.obj 𝓜 ≅ G) :
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj 𝓜.X ≅ G.X :=
  (Grp.forget _).mapIso e

/-- A group scheme `𝓜 : Grp (Over (Spec R))` equipped with `e : 𝓜 ×_{Spec R} Spec K ≅ G`
satisfies the **Néron model universal property** (`SerreNumber.tex:550-552`) if `𝓜` is smooth
over `Spec R` and every `K`-morphism `uK : X_K ⟶ G` from a smooth `R`-scheme extends uniquely. -/
def HasNeronMappingProperty (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    (G : Grp (Over (Spec (.of K)))) (𝓜 : Grp (Over (Spec (.of R))))
    (e : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).mapGrp.obj 𝓜 ≅ G) :
    Prop :=
  Smooth 𝓜.X.hom ∧ ∀ (𝓧 : Over (Spec (.of R))) [Smooth 𝓧.hom]
    (uK : TauCeti.genericFiber R K 𝓧.hom ⟶ G.X), ∃! u : 𝓧 ⟶ 𝓜.X,
      ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map u) ≫
        (grpGenericFiberIsoOver e).hom = uK

/-- A smooth `R`-group scheme `𝓜` is a **Néron model** of `G` (`SerreNumber.tex:550-552`) if its
generic fibre is isomorphic to `G` and satisfies the Néron mapping property. -/
@[expose] def IsNeronModel (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    (G : Grp (Over (Spec (.of K)))) (𝓜 : Grp (Over (Spec (.of R)))) : Prop :=
  ∃ e : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).mapGrp.obj 𝓜 ≅ G,
    HasNeronMappingProperty R K G 𝓜 e

/-- Logical characterization of `IsNeronModel`. -/
@[grind =] theorem isNeronModel_iff (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    (G : Grp (Over (Spec (.of K)))) (𝓜 : Grp (Over (Spec (.of R)))) :
    IsNeronModel R K G 𝓜 ↔ ∃ e, HasNeronMappingProperty R K G 𝓜 e := Iff.rfl

/-- Every Néron model is smooth over `Spec R` and has generic fibre isomorphic to `G.X`. -/
theorem IsNeronModel.smooth_and_genericFiber {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    {G : Grp (Over (Spec (.of K)))} {𝓜 : Grp (Over (Spec (.of R)))} (h : IsNeronModel R K G 𝓜) :
    Smooth 𝓜.X.hom ∧ Nonempty (TauCeti.genericFiber R K 𝓜.X.hom ≅ G.X) :=
  let ⟨e, hS, _⟩ := h; ⟨hS, ⟨grpGenericFiberIsoOver e⟩⟩

/-- Canonical `R`-morphism `𝓧 ⟶ 𝓜.X` extending `uK` for a smooth `R`-scheme `𝓧`. -/
noncomputable def HasNeronMappingProperty.lift {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    {G : Grp (Over (Spec (.of K)))} {𝓜 : Grp (Over (Spec (.of R)))} {e}
    (h : HasNeronMappingProperty R K G 𝓜 e) (𝓧 : Over (Spec (.of R))) [Smooth 𝓧.hom]
    (uK : TauCeti.genericFiber R K 𝓧.hom ⟶ G.X) : 𝓧 ⟶ 𝓜.X := (h.2 𝓧 uK).choose

@[simp] theorem HasNeronMappingProperty.lift_genericFiber {R K : Type u} [CommRing R] [Field K]
    [Algebra R K] {G : Grp (Over (Spec (.of K)))} {𝓜 : Grp (Over (Spec (.of R)))} {e}
    (h : HasNeronMappingProperty R K G 𝓜 e) (𝓧 : Over (Spec (.of R))) [Smooth 𝓧.hom]
    (uK : TauCeti.genericFiber R K 𝓧.hom ⟶ G.X) :
    ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map (h.lift 𝓧 uK)) ≫
        (grpGenericFiberIsoOver e).hom = uK := (h.2 𝓧 uK).choose_spec.1

theorem HasNeronMappingProperty.hom_ext {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    {G : Grp (Over (Spec (.of K)))} {𝓜 : Grp (Over (Spec (.of R)))} {e}
    (h : HasNeronMappingProperty R K G 𝓜 e) {𝓧 : Over (Spec (.of R))} [Smooth 𝓧.hom]
    {u₁ u₂ : 𝓧 ⟶ 𝓜.X}
    (heq : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map u₁ =
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map u₂) : u₁ = u₂ := by
  let uK := (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map u₂ ≫
    (grpGenericFiberIsoOver e).hom
  exact ((h.2 𝓧 uK).unique (by dsimp only [uK]; rw [heq]) (h.lift_genericFiber 𝓧 uK)).trans
    ((h.2 𝓧 uK).unique rfl (h.lift_genericFiber 𝓧 uK)).symm

private instance instSmoothUnitOverNeron (S : Scheme.{u}) : Smooth (𝟙_ (Over S)).hom := by
  change Smooth (𝟙 S); exact @instSmoothOfIsOpenImmersion _ _ (𝟙 S) (IsOpenImmersion.of_isIso _)

/-- Néron integral-point isomorphism $\mathcal{E}(R) \simeq+ G(K)$ (`SerreNumber.tex:555-561`). -/
noncomputable def neronIntegralPointsAddEquiv {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    {G : Grp (Over (Spec (.of K)))} {𝓜 : Grp (Over (Spec (.of R)))} {e}
    (h : HasNeronMappingProperty R K G 𝓜 e) :
    Additive (𝟙_ (Over (Spec (.of R))) ⟶ 𝓜.X) ≃+ Additive (𝟙_ (Over (Spec (.of K))) ⟶ G.X) := by
  let F := Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))
  let eε : 𝟙_ (Over (Spec (.of K))) ≅ F.obj (𝟙_ (Over (Spec (.of R)))) := Functor.Monoidal.εIso F
  let toFun : (𝟙_ (Over (Spec (.of R))) ⟶ 𝓜.X) → (𝟙_ (Over (Spec (.of K))) ⟶ G.X) :=
    fun s ↦ eε.hom ≫ (F.map s ≫ (grpGenericFiberIsoOver e).hom)
  let invFun : (𝟙_ (Over (Spec (.of K))) ⟶ G.X) → (𝟙_ (Over (Spec (.of R))) ⟶ 𝓜.X) :=
    fun x ↦ h.lift (𝟙_ (Over (Spec (.of R)))) (eε.inv ≫ x)
  have hleft : Function.LeftInverse invFun toFun := fun s ↦ h.hom_ext <|
    (cancel_mono (grpGenericFiberIsoOver e).hom).mp <|
      (h.lift_genericFiber (𝟙_ (Over (Spec (.of R)))) _).trans (Iso.inv_hom_id_assoc eε _)
  have hright : Function.RightInverse invFun toFun := fun x ↦ by
    change eε.hom ≫ (F.map (invFun x) ≫ (grpGenericFiberIsoOver e).hom) = x
    rw [h.lift_genericFiber (𝟙_ (Over (Spec (.of R)))) (eε.inv ≫ x), Iso.hom_inv_id_assoc]
  have hmul : ∀ s₁ s₂ : 𝟙_ (Over (Spec (.of R))) ⟶ 𝓜.X,
      toFun (s₁ * s₂) = toFun s₁ * toFun s₂ := fun s₁ s₂ ↦ by
    let G' : Grp (Over (Spec (.of K))) := F.mapGrp.obj 𝓜; let φ' : G'.X ⟶ G.X := e.hom.hom.hom
    have h1 : (eε.hom ≫ F.map (s₁ * s₂) : 𝟙_ _ ⟶ G'.X) =
        (eε.hom ≫ F.map s₁ : 𝟙_ _ ⟶ G'.X) * (eε.hom ≫ F.map s₂ : 𝟙_ _ ⟶ G'.X) := by
      change Functor.LaxMonoidal.ε F ≫ F.map (lift s₁ s₂ ≫ μ[𝓜.X]) =
        lift (Functor.LaxMonoidal.ε F ≫ F.map s₁) (Functor.LaxMonoidal.ε F ≫ F.map s₂) ≫
          (Functor.LaxMonoidal.μ F 𝓜.X 𝓜.X ≫ F.map μ[𝓜.X])
      rw [Functor.map_comp, ← Category.assoc, ← Category.assoc]
      congr 1; rw [← comp_lift, Category.assoc, Functor.Monoidal.lift_μ]
    have hassoc (t : 𝟙_ (Over (Spec (.of R))) ⟶ 𝓜.X) :
        toFun t = (eε.hom ≫ F.map t : 𝟙_ _ ⟶ G'.X) ≫ φ' := (Category.assoc _ _ _).symm
    have _ : IsMonHom φ' := inferInstanceAs (IsMonHom e.hom.hom.hom)
    rw [hassoc (s₁ * s₂), hassoc s₁, hassoc s₂, h1]
    exact (IsMonHom.monoidHom φ' (𝟙_ (Over (Spec (.of K))))).map_mul _ _
  exact MulEquiv.toAdditive ⟨⟨toFun, invFun, hleft, hright⟩, hmul⟩

/-- The canonical injective map $\iota : \mathcal{E}(R) \to+ E(K)$ from integral points of a
Néron model to $K$-rational points of `E` (`SerreNumber.tex:555-561`). -/
noncomputable def neronEllipticPointsAddEquiv {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    [DecidableEq K] (E : WeierstrassCurve K) [E.IsElliptic] {𝓜 : Grp (Over (Spec (.of R)))} {e}
    (h : HasNeronMappingProperty R K (Grp.mk (Over.mk E.projModelOver)) 𝓜 e) :
    Additive (𝟙_ (Over (Spec (.of R))) ⟶ 𝓜.X) ≃+ E.toAffine.Point :=
  (neronIntegralPointsAddEquiv h).trans (MulEquiv.toAdditive E.projModelPointsMulEquiv)

/-- The canonical map $\iota : \mathcal{E}(R) \to+ E(K)$ is injective (`SerreNumber.tex:556`). -/
theorem neronEllipticPointsAddEquiv_injective {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    [DecidableEq K] (E : WeierstrassCurve K) [E.IsElliptic] {𝓜 : Grp (Over (Spec (.of R)))} {e}
    (h : HasNeronMappingProperty R K (Grp.mk (Over.mk E.projModelOver)) 𝓜 e) :
    Function.Injective (neronEllipticPointsAddEquiv E h) :=
  (neronEllipticPointsAddEquiv E h).injective

private lemma isMonHom_pullbackId_hom {X : Scheme.{u}} (G : Grp (Over X)) :
    IsMonHom ((Over.pullbackId (X := X)).hom.app G.X) := by
  let H : Grp (Over X) := (Over.pullback (𝟙 X)).mapGrp.obj G
  let φ : H.X ⟶ G.X := (Over.pullbackId (X := X)).hom.app G.X
  have hcomp : ∀ (T : Over X) (p : T ⟶ H.X),
      p ≫ φ = (Over.mapId X).inv.app T ≫
        TauCeti.GroupScheme.baseChangePointMulEquiv (𝟙 X) G T p := by
    intro T p
    have h1 := TauCeti.GroupScheme.baseChangePointMulEquiv_apply (𝟙 X) G T p
    have h2 := Adjunction.homEquiv_counit (Over.mapPullbackAdj (𝟙 X)) T G.X p
    have hconj : φ = (Over.mapId X).inv.app ((Over.pullback (𝟙 X)).obj G.X) ≫
        (Over.mapPullbackAdj (𝟙 X)).counit.app G.X := by
      have h := conjugateEquiv_counit (Over.mapPullbackAdj (𝟙 X))
        (Adjunction.id (C := Over X)) (Over.mapId X).inv G.X
      rw [← Category.comp_id φ]
      exact h
    have hnat : (Over.mapId X).inv.app T ≫ (Over.map (𝟙 X)).map p =
        p ≫ (Over.mapId X).inv.app ((Over.pullback (𝟙 X)).obj G.X) :=
      (Over.mapId X).inv.naturality p
    erw [h1, h2, hconj, ← Category.assoc, hnat, Category.assoc]
  have hcomp_mul : ∀ (T : Over X) (p q : T ⟶ H.X),
      (p * q) ≫ φ = (p ≫ φ) * (q ≫ φ) := fun T p q ↦ by
    rw [hcomp T (p * q), map_mul]
    have hmul' : ∀ (a b : (Over.map (𝟙 X)).obj T ⟶ G.X),
        ((Over.mapId X).inv.app T ≫ (a * b)) =
          ((Over.mapId X).inv.app T ≫ a) * ((Over.mapId X).inv.app T ≫ b) := by
      intro a b
      change (Over.mapId X).inv.app T ≫ (lift a b ≫ μ[G.X]) =
        lift ((Over.mapId X).inv.app T ≫ a) ((Over.mapId X).inv.app T ≫ b) ≫ μ[G.X]
      rw [← Category.assoc, comp_lift]
    rw [hmul', ← hcomp T p, ← hcomp T q]
  refine ⟨?_, ?_⟩
  · have h1 : (1 : 𝟙_ (Over X) ⟶ H.X) ≫ φ = (1 : 𝟙_ (Over X) ⟶ G.X) := by
      rw [hcomp (𝟙_ (Over X)) 1, map_one]
      exact MonObj.comp_one _
    have hη (M : Over X) [MonObj M] : (1 : 𝟙_ (Over X) ⟶ M) = η[M] := by
      change toUnit (𝟙_ (Over X)) ≫ η[M] = η[M]
      rw [toUnit_unique (toUnit (𝟙_ (Over X))) (𝟙 (𝟙_ (Over X))), Category.id_comp]
    change η[H.X] ≫ φ = η[G.X]
    rwa [hη H.X, hη G.X] at h1
  · have hmul := hcomp_mul (H.X ⊗ H.X) (fst H.X H.X) (snd H.X H.X)
    have hleft : (fst H.X H.X * snd H.X H.X : H.X ⊗ H.X ⟶ H.X) = μ[H.X] := by
      change lift (fst H.X H.X) (snd H.X H.X) ≫ μ[H.X] = μ[H.X]
      rw [lift_fst_snd, Category.id_comp]
    have hright : (fst H.X H.X ≫ φ) * (snd H.X H.X ≫ φ) = (φ ⊗ₘ φ) ≫ μ[G.X] := by
      change lift (fst H.X H.X ≫ φ) (snd H.X H.X ≫ φ) ≫ μ[G.X] = (φ ⊗ₘ φ) ≫ μ[G.X]
      rfl
    change μ[H.X] ≫ φ = (φ ⊗ₘ φ) ≫ μ[G.X]
    rwa [hleft, hright] at hmul

private lemma hasNeronMappingProperty_id {K : Type u} [Field K]
    (G : Grp (Over (Spec (.of K)))) [Smooth G.X.hom] :
    ∃ e : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K)))).mapGrp.obj G ≅ G,
      HasNeronMappingProperty K K G G e := by
  have hs : Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 (Spec (.of K)) :=
    Scheme.Spec.map_id (Opposite.op (CommRingCat.of K))
  suffices h : ∃ e : (Over.pullback (𝟙 (Spec (.of K)))).mapGrp.obj G ≅ G,
      Smooth G.X.hom ∧ ∀ (𝓧 : Over (Spec (.of K))) [Smooth 𝓧.hom]
        (uK : (Over.pullback (𝟙 (Spec (.of K)))).obj 𝓧 ⟶ G.X), ∃! u : 𝓧 ⟶ G.X,
          (Over.pullback (𝟙 (Spec (.of K)))).map u ≫ ((Grp.forget _).mapIso e).hom = uK by
    rw [← hs] at h
    exact h
  have hmon := isMonHom_pullbackId_hom G
  let e : (Over.pullback (𝟙 (Spec (.of K)))).mapGrp.obj G ≅ G :=
    Grp.mkIso ((Over.pullbackId (X := Spec (.of K))).app G.X) hmon.one_hom hmon.mul_hom
  refine ⟨e, ‹Smooth G.X.hom›, fun 𝓧 _ uK ↦ ?_⟩
  let u₀ : 𝓧 ⟶ G.X := (Over.pullbackId (X := Spec (.of K))).inv.app 𝓧 ≫ uK
  refine ⟨u₀, ?_, fun v hv ↦ ?_⟩
  · have hnat1 : (Over.pullback (𝟙 (Spec (.of K)))).map uK ≫
        (Over.pullbackId (X := Spec (.of K))).hom.app G.X =
        (Over.pullbackId (X := Spec (.of K))).hom.app ((Over.pullback (𝟙 _)).obj 𝓧) ≫ uK :=
      (Over.pullbackId (X := Spec (.of K))).hom.naturality uK
    have hnat2 : (Over.pullback (𝟙 (Spec (.of K)))).map
        ((Over.pullbackId (X := Spec (.of K))).inv.app 𝓧) ≫
        (Over.pullbackId (X := Spec (.of K))).hom.app ((Over.pullback (𝟙 _)).obj 𝓧) =
        (Over.pullbackId (X := Spec (.of K))).hom.app 𝓧 ≫
          (Over.pullbackId (X := Spec (.of K))).inv.app 𝓧 :=
      (Over.pullbackId (X := Spec (.of K))).hom.naturality
        ((Over.pullbackId (X := Spec (.of K))).inv.app 𝓧)
    change (Over.pullback (𝟙 _)).map ((Over.pullbackId (X := Spec (.of K))).inv.app 𝓧 ≫ uK) ≫
      (Over.pullbackId (X := Spec (.of K))).hom.app G.X = uK
    rw [Functor.map_comp, Category.assoc, hnat1, ← Category.assoc, hnat2,
      (Over.pullbackId (X := Spec (.of K))).hom_inv_id_app]
    exact Category.id_comp uK
  · have hnat : (Over.pullback (𝟙 (Spec (.of K)))).map v ≫
        (Over.pullbackId (X := Spec (.of K))).hom.app G.X =
        (Over.pullbackId (X := Spec (.of K))).hom.app 𝓧 ≫ v :=
      (Over.pullbackId (X := Spec (.of K))).hom.naturality v
    change (Over.pullback (𝟙 _)).map v ≫
      (Over.pullbackId (X := Spec (.of K))).hom.app G.X = uK at hv
    rw [hnat] at hv
    dsimp only [u₀]
    rw [← hv, ← Category.assoc, (Over.pullbackId (X := Spec (.of K))).inv_hom_id_app]
    exact (Category.id_comp v).symm

/-- Unconditional non-degenerate witness for `HasNeronMappingProperty`, `IsNeronModel`, and
`neronEllipticPointsAddEquiv`: the smooth elliptic curve $E : y^2 = x^3 + x$ over $\mathbb{Q}$
satisfies `IsNeronModel ℚ ℚ` with a nontrivial rational point `(0, 0) ≠ 0` in the image of
`neronEllipticPointsAddEquiv`. -/
theorem neronModel_ellipticQ_nonvacuity_witness :
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, 1, 0⟩
    ∃ (_ : E.IsElliptic)
      (e : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ)))).mapGrp.obj
          (Grp.mk (Over.mk E.projModelOver)) ≅ Grp.mk (Over.mk E.projModelOver))
      (h : HasNeronMappingProperty ℚ ℚ (Grp.mk (Over.mk E.projModelOver))
        (Grp.mk (Over.mk E.projModelOver)) e),
      IsNeronModel ℚ ℚ (Grp.mk (Over.mk E.projModelOver))
          (Grp.mk (Over.mk E.projModelOver)) ∧
        ∃ P : Additive (𝟙_ (Over (Spec (.of ℚ))) ⟶ (Grp.mk (Over.mk E.projModelOver)).X),
          neronEllipticPointsAddEquiv E h P ≠ 0 := by
  let E : WeierstrassCurve ℚ := ⟨0, 0, 0, 1, 0⟩
  have hΔ : IsUnit E.Δ := by
    have hval : E.Δ = -64 := by
      simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      norm_num
    rw [hval]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  have _ : E.IsElliptic := WeierstrassCurve.IsElliptic.mk hΔ
  obtain ⟨e, he⟩ := @hasNeronMappingProperty_id ℚ _ (Grp.mk (Over.mk E.projModelOver))
    (WeierstrassCurve.smooth_projModelOver E)
  have hns : E.toAffine.Nonsingular 0 0 := by
    rw [WeierstrassCurve.Affine.nonsingular_iff]
    refine ⟨?_, Or.inl ?_⟩
    · simp [E, WeierstrassCurve.Affine.equation_iff]
    · simp [E]
  obtain ⟨P, hP⟩ := (neronEllipticPointsAddEquiv E he).surjective
    (WeierstrassCurve.Affine.Point.some 0 0 hns)
  exact ⟨‹E.IsElliptic›, e, he, ⟨e, he⟩, P, hP ▸ WeierstrassCurve.Affine.Point.some_ne_zero hns⟩

end NeronModelDef

end Papers.arxiv_2511_20631
