module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquim Reizi Higuchi, "The Strict
   2-Category Structure of Distorted Monoidal Categories", arXiv:2511.17544,
   https://arxiv.org/abs/2511.17544. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.HigherDimensional.Biequivalence
public import Papers.arxiv_2511_17544.TwoMonadLocalEquiv
public import Papers.arxiv_2511_17544.TwoMonadUnpack

/-!
# `2`-Monad Presentation of Distorted Monoidal Categories

This module completes Section 6.1 (`T1.tex:1077-1110`) of Joaquim Reizi Higuchi, *The Strict
2-Category Structure of Distorted Monoidal Categories* (`arXiv:2511.17544`), over standard Lean
axioms:

* **Proposition 6.1**: the strict `2`-functor
  `distMonToPseudoAlgebra : StrictPseudofunctor DistMon.{u, u} tsigmaTwoMonad.{u}.PseudoAlgebra`
  is a biequivalence (`distMonPseudoAlgebraBiequiv`, `isBiequivalence_distMonToPseudoAlgebra`),
  combining local equivalence from `Papers.arxiv_2511_17544.TwoMonadLocalEquiv` with biessential
  surjectivity witnessed by the roundtrip internal equivalence `pseudoAlgebraRoundtripEquiv`.
* **Corollary 6.2**: recovery of the strict `2`-category
  composition, composite laxators, strict associativity, and interchange law of `DistMon.{u, u}`
  from the strict `2`-category `tsigmaTwoMonad.{u}.PseudoAlgebra`.

## Main declarations

* `Papers.arxiv_2511_17544.pseudoAlgebraPsiNatIso`: natural isomorphism comparing the free-algebra
  action on `pseudoAlgebraToDistMonObj A` with `A.act`.
* `Papers.arxiv_2511_17544.pseudoAlgebraRoundtripEquiv`: internal equivalence
  `distMonToPseudoAlgebraObj (pseudoAlgebraToDistMonObj A) ≌ A` in `tsigmaTwoMonad.PseudoAlgebra`.
* `Papers.arxiv_2511_17544.distMonPseudoAlgebraBiequiv`,
  `Papers.arxiv_2511_17544.isBiequivalence_distMonToPseudoAlgebra`: Proposition 6.1 biequivalence.
* `Papers.arxiv_2511_17544.tsigmaPseudoAlgebra_strict`,
  `Papers.arxiv_2511_17544.cor_strict2cat_comp_laxators`,
  `Papers.arxiv_2511_17544.cor_strict2cat_assoc_laxators`,
  `Papers.arxiv_2511_17544.cor_strict2cat_interchange`: Corollary 6.2 recovery statements.

## Source correspondence

`T1.tex`, Section 6.1 (`\label{sec:2monad-presentation}`,
`T1.tex:1077-1110`), Proposition 6.1 and Corollary 6.2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_17544

open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal DistortedMonoidalCategory

universe u

section RoundtripIso

private noncomputable def roundtripLift (A : tsigmaTwoMonad.{u}.PseudoAlgebra) :
    FreeDistorted A.carrier ⥤ A.carrier :=
  (distMonToPseudoAlgebraObj (pseudoAlgebraToDistMonObj A)).act.toFunctor

private lemma liftObj_roundtrip_eq_liftObjA (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (W : FreeDistorted A.carrier) :
    (roundtripLift A).obj W = liftObjA A W := by
  induction W using FreeDistorted.induction with
  | of _ => rfl
  | unit => rfl
  | tensor U V hU hV =>
      change tensorObjA A ((roundtripLift A).obj U) ((roundtripLift A).obj V) =
        tensorObjA A (liftObjA A U) (liftObjA A V)
      rw [hU, hV]

private lemma roundtripLift_map_ofHom (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    {X Y : A.carrier} (f : X ⟶ Y) : (roundtripLift A).map (ofHomA A f) = f :=
  let _ := pseudoAlgebraMonoidal A; let _ := pseudoAlgebraDistorted A
  FreeDistorted.lift_map_ofHom (𝟭 A.carrier) f

private lemma roundtripLift_map_α_hom (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (U V W : FreeDistorted A.carrier) :
    (roundtripLift A).map (α_ U V W).hom = (associatorA A
      ((roundtripLift A).obj U) ((roundtripLift A).obj V) ((roundtripLift A).obj W)).hom :=
  let _ := pseudoAlgebraMonoidal A; let _ := pseudoAlgebraDistorted A
  FreeDistorted.lift_map_α_hom (𝟭 A.carrier) U V W

private lemma roundtripLift_map_α_inv (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (U V W : FreeDistorted A.carrier) :
    (roundtripLift A).map (α_ U V W).inv = (associatorA A
      ((roundtripLift A).obj U) ((roundtripLift A).obj V) ((roundtripLift A).obj W)).inv :=
  let _ := pseudoAlgebraMonoidal A; let _ := pseudoAlgebraDistorted A
  FreeDistorted.lift_map_α_inv (𝟭 A.carrier) U V W

private lemma roundtripLift_map_l_hom (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (U : FreeDistorted A.carrier) :
    (roundtripLift A).map (λ_ U).hom = (leftUnitorA A ((roundtripLift A).obj U)).hom :=
  let _ := pseudoAlgebraMonoidal A; let _ := pseudoAlgebraDistorted A
  FreeDistorted.lift_map_l_hom (𝟭 A.carrier) U

private lemma roundtripLift_map_l_inv (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (U : FreeDistorted A.carrier) :
    (roundtripLift A).map (λ_ U).inv = (leftUnitorA A ((roundtripLift A).obj U)).inv :=
  let _ := pseudoAlgebraMonoidal A; let _ := pseudoAlgebraDistorted A
  FreeDistorted.lift_map_l_inv (𝟭 A.carrier) U

private lemma roundtripLift_map_ρ_hom (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (U : FreeDistorted A.carrier) :
    (roundtripLift A).map (ρ_ U).hom = (rightUnitorA A ((roundtripLift A).obj U)).hom :=
  let _ := pseudoAlgebraMonoidal A; let _ := pseudoAlgebraDistorted A
  FreeDistorted.lift_map_ρ_hom (𝟭 A.carrier) U

private lemma roundtripLift_map_ρ_inv (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (U : FreeDistorted A.carrier) :
    (roundtripLift A).map (ρ_ U).inv = (rightUnitorA A ((roundtripLift A).obj U)).inv :=
  let _ := pseudoAlgebraMonoidal A; let _ := pseudoAlgebraDistorted A
  FreeDistorted.lift_map_ρ_inv (𝟭 A.carrier) U

private lemma roundtripLift_map_unitDist (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (U : FreeDistorted A.carrier) :
    (roundtripLift A).map ((unitDistortion (FreeDistorted A.carrier)).app U) =
      unitDistortionAppA A ((roundtripLift A).obj U) :=
  let _ := pseudoAlgebraMonoidal A; let _ := pseudoAlgebraDistorted A
  FreeDistorted.lift_map_unitDistortion (𝟭 A.carrier) U

private lemma roundtripLift_map_dist (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (U V : FreeDistorted A.carrier) :
    (roundtripLift A).map (distortion U V) =
      distortionA A ((roundtripLift A).obj U) ((roundtripLift A).obj V) :=
  let _ := pseudoAlgebraMonoidal A; let _ := pseudoAlgebraDistorted A
  FreeDistorted.lift_map_distortion (𝟭 A.carrier) U V

private lemma roundtripLift_map_whiskerLeft (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (U : FreeDistorted A.carrier) {V₁ V₂ : FreeDistorted A.carrier} (f : V₁ ⟶ V₂) :
    (roundtripLift A).map (U ◁ f) =
      whiskerLeftA A ((roundtripLift A).obj U) ((roundtripLift A).map f) :=
  let _ := pseudoAlgebraMonoidal A; let _ := pseudoAlgebraDistorted A
  FreeDistorted.lift_map_whiskerLeft (𝟭 A.carrier) U f

private lemma roundtripLift_map_whiskerRight (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    {U₁ U₂ : FreeDistorted A.carrier} (f : U₁ ⟶ U₂) (V : FreeDistorted A.carrier) :
    (roundtripLift A).map (f ▷ V) =
      whiskerRightA A ((roundtripLift A).map f) ((roundtripLift A).obj V) :=
  let _ := pseudoAlgebraMonoidal A; let _ := pseudoAlgebraDistorted A
  FreeDistorted.lift_map_whiskerRight (𝟭 A.carrier) f V

private lemma roundtripLift_map_tensor (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    {U₁ U₂ V₁ V₂ : FreeDistorted A.carrier} (f : U₁ ⟶ U₂) (g : V₁ ⟶ V₂) :
    (roundtripLift A).map (f ⊗ₘ g) =
      tensorHomA A ((roundtripLift A).map f) ((roundtripLift A).map g) :=
  let _ := pseudoAlgebraMonoidal A; let _ := pseudoAlgebraDistorted A
  FreeDistorted.lift_map_tensor (𝟭 A.carrier) f g

private noncomputable def psiLiftIso (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (W : FreeDistorted A.carrier) : (roundtripLift A).obj W ≅ (actFunctor A).obj W :=
  eqToIso (liftObj_roundtrip_eq_liftObjA A W) ≪≫ psiIso A W

private lemma psiLiftIso_hom_heq (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (W : FreeDistorted A.carrier) : HEq (psiLiftIso A W).hom (psiIso A W).hom :=
  eqToHom_comp_heq (psiIso A W).hom (liftObj_roundtrip_eq_liftObjA A W)

private lemma psiLiftIso_hom_of (A : tsigmaTwoMonad.{u}.PseudoAlgebra) (X : A.carrier) :
    (psiLiftIso A (FreeDistorted.of X)).hom = ηApp A X :=
  eq_of_heq ((psiLiftIso_hom_heq A (FreeDistorted.of X)).trans
    (heq_of_eq (by rw [psiIso_of]; rfl)))

private lemma psiLiftIso_hom_unit (A : tsigmaTwoMonad.{u}.PseudoAlgebra) :
    (psiLiftIso A (𝟙_ (FreeDistorted A.carrier))).hom = 𝟙 (tensorUnitA A) :=
  eq_of_heq ((psiLiftIso_hom_heq A (𝟙_ (FreeDistorted A.carrier))).trans
    (heq_of_eq (by rw [psiIso_tensorUnit, Iso.refl_hom])))

private lemma heq_tensorHomA_comp_mu (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    {a₁ a₁' a₂ a₂' b₁ b₂ z : A.carrier}
    {u₁ : a₁ ⟶ b₁} {v₁ : a₁' ⟶ b₁} {u₂ : a₂ ⟶ b₂} {v₂ : a₂' ⟶ b₂}
    (ha₁ : a₁ = a₁') (ha₂ : a₂ = a₂') (hu₁ : HEq u₁ v₁) (hu₂ : HEq u₂ v₂)
    (m : tensorObjA A b₁ b₂ ⟶ z) :
    HEq (tensorHomA A u₁ u₂ ≫ m) (tensorHomA A v₁ v₂ ≫ m) := by
  subst ha₁ ha₂; rw [eq_of_heq hu₁, eq_of_heq hu₂]

private lemma psiLiftIso_hom_tensor_heq (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (U V : FreeDistorted A.carrier) :
    HEq (psiLiftIso A (U ⊗ V)).hom
      (tensorHomA A (psiLiftIso A U).hom (psiLiftIso A V).hom ≫ μApp2 A U V) := by
  refine (psiLiftIso_hom_heq A (U ⊗ V)).trans ?_
  rw [psiIso_tensor_hom]
  exact (heq_tensorHomA_comp_mu A (liftObj_roundtrip_eq_liftObjA A U)
    (liftObj_roundtrip_eq_liftObjA A V) (psiLiftIso_hom_heq A U) (psiLiftIso_hom_heq A V)
    (μApp2 A U V)).symm

private lemma eqToHom_conj {C : Type*} [Category C] {a b c d : C}
    (h₁ : a = b) (h₂ : c = d) {f : a ⟶ c} {g : b ⟶ d} (h : HEq f g) :
    f ≫ eqToHom h₂ = eqToHom h₁ ≫ g := by
  subst h₁ h₂; simp [eq_of_heq h]

private lemma psiLiftIso_nat_step (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    {U V : FreeDistorted A.carrier} (k : U ⟶ V)
    {f : (roundtripLift A).obj U ⟶ (roundtripLift A).obj V}
    (g : liftObjA A U ⟶ liftObjA A V)
    (hfg : HEq f g)
    (hpsi : g ≫ (psiIso A V).hom = (psiIso A U).hom ≫ (actFunctor A).map k) :
    f ≫ (psiLiftIso A V).hom = (psiLiftIso A U).hom ≫ (actFunctor A).map k := by
  dsimp only [psiLiftIso, Iso.trans_hom]
  rw [eqToIso.hom, eqToIso.hom, ← Category.assoc, eqToHom_conj _ _ hfg, Category.assoc,
    hpsi, Category.assoc]

private lemma psiLiftIso_whisker_step (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    {U₁ U₂ V₁ V₂ : FreeDistorted A.carrier} (k : U₁ ⊗ V₁ ⟶ U₂ ⊗ V₂)
    {m₁ : (roundtripLift A).obj U₁ ⟶ (roundtripLift A).obj U₂}
    {m₂ : (roundtripLift A).obj V₁ ⟶ (roundtripLift A).obj V₂}
    {n₁ : (actFunctor A).obj U₁ ⟶ (actFunctor A).obj U₂}
    {n₂ : (actFunctor A).obj V₁ ⟶ (actFunctor A).obj V₂}
    (hmap : (roundtripLift A).map k = tensorHomA A m₁ m₂)
    (hm₁ : m₁ ≫ (psiLiftIso A U₂).hom = (psiLiftIso A U₁).hom ≫ n₁)
    (hm₂ : m₂ ≫ (psiLiftIso A V₂).hom = (psiLiftIso A V₁).hom ≫ n₂)
    (hmul : tensorHomA A n₁ n₂ ≫ μApp2 A U₂ V₂ = μApp2 A U₁ V₁ ≫ (actFunctor A).map k) :
    (roundtripLift A).map k ≫ (psiLiftIso A (U₂ ⊗ V₂)).hom =
      (psiLiftIso A (U₁ ⊗ V₁)).hom ≫ (actFunctor A).map k := by
  apply eq_of_heq
  have h1 := heq_comp rfl rfl rfl (heq_of_eq hmap) (psiLiftIso_hom_tensor_heq A U₂ V₂)
  have h2 :
      (tensorHomA A m₁ m₂ ≫ tensorHomA A (psiLiftIso A U₂).hom (psiLiftIso A V₂).hom ≫
          μApp2 A U₂ V₂) =
        (tensorHomA A (psiLiftIso A U₁).hom (psiLiftIso A V₁).hom ≫ μApp2 A U₁ V₁) ≫
          (actFunctor A).map k := by
    rw [← Category.assoc, tensorHomA_comp, hm₁, hm₂, ← tensorHomA_comp, Category.assoc, hmul,
      ← Category.assoc]
  have h3 := heq_comp rfl rfl rfl (psiLiftIso_hom_tensor_heq A U₁ V₁).symm
    (HEq.rfl (a := (actFunctor A).map k))
  exact h1.trans ((heq_of_eq h2).trans h3)

private lemma heq_congr₁ {α : Type*} {F : α → Type*} (f : ∀ a, F a) {a b : α} (h : a = b) :
    HEq (f a) (f b) := by
  subst h; rfl

private lemma heq_congr₂ {α : Type*} {F : α → α → Type*} (f : ∀ a b, F a b)
    {a₁ a₂ b₁ b₂ : α} (h₁ : a₁ = a₂) (h₂ : b₁ = b₂) :
    HEq (f a₁ b₁) (f a₂ b₂) := by
  subst h₁ h₂; rfl

private lemma heq_congr₃ {α : Type*} {F : α → α → α → Type*} (f : ∀ a b c, F a b c)
    {a₁ a₂ b₁ b₂ c₁ c₂ : α} (h₁ : a₁ = a₂) (h₂ : b₁ = b₂) (h₃ : c₁ = c₂) :
    HEq (f a₁ b₁ c₁) (f a₂ b₂ c₂) := by
  subst h₁ h₂ h₃; rfl

private lemma psiLiftIso_naturality (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    {U V : FreeDistorted A.carrier} (f : U ⟶ V) :
    (roundtripLift A).map f ≫ (psiLiftIso A V).hom =
      (psiLiftIso A U).hom ≫ (actFunctor A).map f := by
  induction f using FreeDistorted.hom_inductionOn with
  | ofHom g =>
      rw [roundtripLift_map_ofHom, psiLiftIso_hom_of, psiLiftIso_hom_of]
      exact (ηIso A).hom.naturality g
  | id X =>
      rw [(roundtripLift A).map_id, Category.id_comp, (actFunctor A).map_id, Category.comp_id]
  | α_hom U V W =>
      rw [roundtripLift_map_α_hom]
      exact psiLiftIso_nat_step A (α_ U V W).hom
        (associatorA A (liftObjA A U) (liftObjA A V) (liftObjA A W)).hom
        (heq_congr₃ (fun x y z ↦ (associatorA A x y z).hom)
          (liftObj_roundtrip_eq_liftObjA A U) (liftObj_roundtrip_eq_liftObjA A V)
          (liftObj_roundtrip_eq_liftObjA A W))
        (assoc_psi_hom A U V W)
  | α_inv U V W =>
      rw [roundtripLift_map_α_inv]
      exact psiLiftIso_nat_step A (α_ U V W).inv
        (associatorA A (liftObjA A U) (liftObjA A V) (liftObjA A W)).inv
        (heq_congr₃ (fun x y z ↦ (associatorA A x y z).inv)
          (liftObj_roundtrip_eq_liftObjA A U) (liftObj_roundtrip_eq_liftObjA A V)
          (liftObj_roundtrip_eq_liftObjA A W))
        (assoc_psi_inv A U V W)
  | l_hom U =>
      rw [roundtripLift_map_l_hom]
      exact psiLiftIso_nat_step A (λ_ U).hom (leftUnitorA A (liftObjA A U)).hom
        (heq_congr₁ (fun x ↦ (leftUnitorA A x).hom) (liftObj_roundtrip_eq_liftObjA A U))
        (leftUnitor_psi_hom A U)
  | l_inv U =>
      rw [roundtripLift_map_l_inv]
      exact psiLiftIso_nat_step A (λ_ U).inv (leftUnitorA A (liftObjA A U)).inv
        (heq_congr₁ (fun x ↦ (leftUnitorA A x).inv) (liftObj_roundtrip_eq_liftObjA A U))
        (leftUnitor_psi_inv A U)
  | ρ_hom U =>
      rw [roundtripLift_map_ρ_hom]
      exact psiLiftIso_nat_step A (ρ_ U).hom (rightUnitorA A (liftObjA A U)).hom
        (heq_congr₁ (fun x ↦ (rightUnitorA A x).hom) (liftObj_roundtrip_eq_liftObjA A U))
        (rightUnitor_psi_hom A U)
  | ρ_inv U =>
      rw [roundtripLift_map_ρ_inv]
      exact psiLiftIso_nat_step A (ρ_ U).inv (rightUnitorA A (liftObjA A U)).inv
        (heq_congr₁ (fun x ↦ (rightUnitorA A x).inv) (liftObj_roundtrip_eq_liftObjA A U))
        (rightUnitor_psi_inv A U)
  | unitDist U =>
      rw [roundtripLift_map_unitDist]
      exact psiLiftIso_nat_step A ((unitDistortion (FreeDistorted A.carrier)).app U)
        (unitDistortionAppA A (liftObjA A U))
        (heq_congr₁ (fun x ↦ unitDistortionAppA A x) (liftObj_roundtrip_eq_liftObjA A U))
        (unitDist_psi_hom A U)
  | dist U V =>
      rw [roundtripLift_map_dist]
      exact psiLiftIso_nat_step A (distortion U V)
        (distortionA A (liftObjA A U) (liftObjA A V))
        (heq_congr₂ (fun x y ↦ distortionA A x y)
          (liftObj_roundtrip_eq_liftObjA A U) (liftObj_roundtrip_eq_liftObjA A V))
        (distortion_psi_hom A U V)
  | comp f g hf hg =>
      rw [(roundtripLift A).map_comp, Category.assoc, hg, ← Category.assoc, hf, Category.assoc,
        (actFunctor A).map_comp]
  | whiskerLeft U f hf =>
      refine psiLiftIso_whisker_step A (U ◁ f) (n₁ := 𝟙 ((actFunctor A).obj U))
        ((roundtripLift_map_whiskerLeft A U f).trans (whiskerLeftA_eq A _ _))
        (by simp) hf ?_
      have hn := mul_nat_tensor A (𝟙 U) f
      rwa [(actFunctor A).map_id, MonoidalCategory.id_tensorHom] at hn
  | whiskerRight f V hf =>
      refine psiLiftIso_whisker_step A (f ▷ V) (n₂ := 𝟙 ((actFunctor A).obj V))
        ((roundtripLift_map_whiskerRight A f V).trans (whiskerRightA_eq A _ _))
        hf (by simp) ?_
      have hn := mul_nat_tensor A f (𝟙 V)
      rwa [(actFunctor A).map_id, MonoidalCategory.tensorHom_id] at hn

private noncomputable def psiNatAux (A : tsigmaTwoMonad.{u}.PseudoAlgebra) :
    roundtripLift A ≅ actFunctor A :=
  NatIso.ofComponents (psiLiftIso A) (fun f ↦ psiLiftIso_naturality A f)

/-- Natural isomorphism comparing the free-algebra action on `pseudoAlgebraToDistMonObj A` with
`A.act`. -/
noncomputable def pseudoAlgebraPsiNatIso (A : tsigmaTwoMonad.{u}.PseudoAlgebra) :
    (distMonToPseudoAlgebraObj (pseudoAlgebraToDistMonObj A)).act.toFunctor ≅ A.act.toFunctor :=
  psiNatAux A

/-- Generator component of `pseudoAlgebraPsiNatIso A` equals the unit isomorphism `A.unit`. -/
@[simp]
theorem pseudoAlgebraPsiNatIso_hom_app_of (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (X : A.carrier) :
    (pseudoAlgebraPsiNatIso A).hom.app (FreeDistorted.of X) =
      (Cat.Hom.toNatIso A.unit).hom.app X :=
  psiLiftIso_hom_of A X

private lemma pseudoAlgebraPsi_mul_coh_heq_aux (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (Z : FreeDistorted (FreeDistorted A.carrier)) :
    HEq ((psiNatAux A).hom.app ((muFunctor A.carrier).obj Z))
      ((roundtripLift A).map ((mapNatTrans (psiNatAux A).hom).app Z) ≫
        (psiNatAux A).hom.app ((mapFunctor (actFunctor A)).obj Z) ≫
        (μIso A).hom.app Z) := by
  induction Z using FreeDistorted.induction with
  | of U =>
      rw [muFunctor_obj_of]
      have h1 : HEq ((roundtripLift A).map ((mapNatTrans (psiNatAux A).hom).app
          (FreeDistorted.of U))) (psiLiftIso A U).hom :=
        heq_of_eq ((congrArg (roundtripLift A).map
          (mapNatTrans_app_of (psiNatAux A).hom U)).trans (roundtripLift_map_ofHom A _))
      have h2 : HEq ((psiNatAux A).hom.app ((mapFunctor (actFunctor A)).obj (FreeDistorted.of U)))
          (ηApp A ((actFunctor A).obj U)) := by
        rw [mapFunctor_obj_of (actFunctor A) U]; exact heq_of_eq (psiLiftIso_hom_of A _)
      have hR := heq_comp rfl
        (congrArg (roundtripLift A).obj (mapFunctor_obj_of (actFunctor A) U))
        rfl h1
        (heq_comp (congrArg (roundtripLift A).obj (mapFunctor_obj_of (actFunctor A) U))
          rfl rfl h2 (HEq.rfl (a := (μIso A).hom.app (FreeDistorted.of U))))
      have heq0 : (psiLiftIso A U).hom ≫ ηApp A ((actFunctor A).obj U) ≫
          (μIso A).hom.app (FreeDistorted.of U) = (psiLiftIso A U).hom := by
        erw [unit_left_app A U, Category.comp_id]
      exact (heq_of_eq heq0.symm).trans hR.symm
  | unit =>
      rw [FreeDistorted.unit_eq_unit, muFunctor_obj_tensorUnit]
      have h1 : HEq ((roundtripLift A).map ((mapNatTrans (psiNatAux A).hom).app
          (𝟙_ (FreeDistorted (FreeDistorted A.carrier))))) (𝟙 (tensorUnitA A)) :=
        heq_of_eq ((congrArg (roundtripLift A).map
          (mapNatTrans_app_tensorUnit (psiNatAux A).hom)).trans ((roundtripLift A).map_id _))
      have h2 : HEq ((psiNatAux A).hom.app ((mapFunctor (actFunctor A)).obj
          (𝟙_ (FreeDistorted (FreeDistorted A.carrier))))) (𝟙 (tensorUnitA A)) := by
        rw [mapFunctor_obj_tensorUnit (actFunctor A)]; exact heq_of_eq (psiLiftIso_hom_unit A)
      have hR := heq_comp rfl (congrArg (roundtripLift A).obj
        (mapFunctor_obj_tensorUnit (actFunctor A))) rfl h1
        (heq_comp (congrArg (roundtripLift A).obj (mapFunctor_obj_tensorUnit (actFunctor A)))
          rfl rfl h2
          (HEq.rfl (a := (μIso A).hom.app (𝟙_ (FreeDistorted (FreeDistorted A.carrier))))))
      have heq0 : 𝟙 (tensorUnitA A) ≫ 𝟙 (tensorUnitA A) ≫
          (μIso A).hom.app (𝟙_ (FreeDistorted (FreeDistorted A.carrier))) =
          (psiLiftIso A (𝟙_ (FreeDistorted A.carrier))).hom := by
        erw [unit_right_tensorUnit A, Category.comp_id, Category.comp_id, psiLiftIso_hom_unit]
      exact (heq_of_eq heq0.symm).trans hR.symm
  | tensor U V hU hV =>
      have hobj : ∀ W : FreeDistorted (FreeDistorted A.carrier),
          (roundtripLift A).obj ((muFunctor A.carrier).obj W) =
            (roundtripLift A).obj ((mapFunctor (roundtripLift A)).obj W) := by
        intro W
        induction W using FreeDistorted.induction with
        | of _ => rfl
        | unit => rfl
        | tensor X Y hX hY =>
            change tensorObjA A ((roundtripLift A).obj ((muFunctor A.carrier).obj X))
                ((roundtripLift A).obj ((muFunctor A.carrier).obj Y)) =
              tensorObjA A ((roundtripLift A).obj ((mapFunctor (roundtripLift A)).obj X))
                ((roundtripLift A).obj ((mapFunctor (roundtripLift A)).obj Y))
            rw [hX, hY]
      rw [FreeDistorted.tensor_eq_tensor, muFunctor_obj_tensor]
      have hmap : HEq
          ((roundtripLift A).map ((mapNatTrans (psiNatAux A).hom).app (U ⊗ V)))
          (tensorHomA A
            ((roundtripLift A).map ((mapNatTrans (psiNatAux A).hom).app U))
            ((roundtripLift A).map ((mapNatTrans (psiNatAux A).hom).app V))) :=
        heq_of_eq ((congrArg (roundtripLift A).map
          (mapNatTrans_app_tensor (psiNatAux A).hom U V)).trans (roundtripLift_map_tensor A _ _))
      have hpsi : HEq ((psiNatAux A).hom.app ((mapFunctor (actFunctor A)).obj (U ⊗ V)))
          (tensorHomA A (psiLiftIso A ((mapFunctor (actFunctor A)).obj U)).hom
              (psiLiftIso A ((mapFunctor (actFunctor A)).obj V)).hom ≫
            μApp2 A ((mapFunctor (actFunctor A)).obj U) ((mapFunctor (actFunctor A)).obj V)) := by
        rw [mapFunctor_obj_tensor (actFunctor A) U V]; exact psiLiftIso_hom_tensor_heq A _ _
      have hL := psiLiftIso_hom_tensor_heq A ((muFunctor A.carrier).obj U)
        ((muFunctor A.carrier).obj V)
      have hR := heq_comp rfl
        (congrArg (roundtripLift A).obj (mapFunctor_obj_tensor (actFunctor A) U V)) rfl hmap
        (heq_comp (congrArg (roundtripLift A).obj (mapFunctor_obj_tensor (actFunctor A) U V))
          rfl rfl hpsi (HEq.rfl (a := (μIso A).hom.app (U ⊗ V))))
      have hmid :
          (tensorHomA A
              ((roundtripLift A).map ((mapNatTrans (psiNatAux A).hom).app U))
              ((roundtripLift A).map ((mapNatTrans (psiNatAux A).hom).app V)) ≫
            (tensorHomA A (psiLiftIso A ((mapFunctor (actFunctor A)).obj U)).hom
                (psiLiftIso A ((mapFunctor (actFunctor A)).obj V)).hom ≫
              μApp2 A ((mapFunctor (actFunctor A)).obj U) ((mapFunctor (actFunctor A)).obj V)) ≫
            (μIso A).hom.app (U ⊗ V)) =
          tensorHomA A
              ((roundtripLift A).map ((mapNatTrans (psiNatAux A).hom).app U) ≫
                (psiLiftIso A ((mapFunctor (actFunctor A)).obj U)).hom ≫
                (μIso A).hom.app U)
              ((roundtripLift A).map ((mapNatTrans (psiNatAux A).hom).app V) ≫
                (psiLiftIso A ((mapFunctor (actFunctor A)).obj V)).hom ≫
                (μIso A).hom.app V) ≫
            μApp2 A ((muFunctor A.carrier).obj U) ((muFunctor A.carrier).obj V) := by
        erw [Category.assoc, ← Category.assoc (tensorHomA A _ _), tensorHomA_comp,
          Category.assoc, assoc_mul_tensor A U V, ← Category.assoc, ← tensorHomA_def,
          tensorHomA_comp]
        simp only [psiLiftIso, Iso.trans_hom, Category.assoc]
        rfl
      exact hL.trans ((heq_tensorHomA_comp_mu A (hobj U) (hobj V) hU hV
        (μApp2 A ((muFunctor A.carrier).obj U) ((muFunctor A.carrier).obj V))).trans
        ((heq_of_eq hmid.symm).trans hR.symm))

private lemma pseudoAlgebraPsi_mul_coh_heq (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (Z : FreeDistorted (FreeDistorted A.carrier)) :
    HEq ((pseudoAlgebraPsiNatIso A).hom.app ((muFunctor A.carrier).obj Z))
      ((distMonToPseudoAlgebraObj (pseudoAlgebraToDistMonObj A)).act.toFunctor.map
          ((mapNatTrans (pseudoAlgebraPsiNatIso A).hom).app Z) ≫
        (pseudoAlgebraPsiNatIso A).hom.app ((mapFunctor A.act.toFunctor).obj Z) ≫
        (Cat.Hom.toNatIso A.mul).hom.app Z) :=
  pseudoAlgebraPsi_mul_coh_heq_aux A Z

/-- Multiplication coherence relating `pseudoAlgebraPsiNatIso A` to `A.mul`. -/
theorem pseudoAlgebraPsi_mul_coh (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (Z : FreeDistorted (FreeDistorted A.carrier))
    (hp :
      (distMonToPseudoAlgebraObj (pseudoAlgebraToDistMonObj A)).act.toFunctor.obj
          ((mapFunctor
            (distMonToPseudoAlgebraObj (pseudoAlgebraToDistMonObj A)).act.toFunctor).obj Z) =
        (distMonToPseudoAlgebraObj (pseudoAlgebraToDistMonObj A)).act.toFunctor.obj
          ((muFunctor A.carrier).obj Z)) :
    eqToHom hp ≫ (pseudoAlgebraPsiNatIso A).hom.app ((muFunctor A.carrier).obj Z) =
      (distMonToPseudoAlgebraObj (pseudoAlgebraToDistMonObj A)).act.toFunctor.map
          ((mapNatTrans (pseudoAlgebraPsiNatIso A).hom).app Z) ≫
        (pseudoAlgebraPsiNatIso A).hom.app ((mapFunctor A.act.toFunctor).obj Z) ≫
        (Cat.Hom.toNatIso A.mul).hom.app Z :=
  eq_of_heq ((eqToHom_comp_heq _ hp).trans (pseudoAlgebraPsi_mul_coh_heq A Z))

end RoundtripIso

section BiessSurj

open Bicategory

private lemma whiskerLeft_eqToIso_hom_eq {B : Type*} [Bicategory B]
    {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (e : g ≅ h) (p : g = h) (he : e = eqToIso p) :
    f ◁ e.hom = eqToHom (congrArg (f ≫ ·) p) := by
  subst he; subst p; simp

private lemma eqToIso_hom_whiskerRight_eq {B : Type*} [Bicategory B]
    {a b c : B} {f g : a ⟶ b} (e : f ≅ g) (p : f = g) (he : e = eqToIso p) (h : b ⟶ c) :
    e.hom ▷ h = eqToHom (congrArg (· ≫ h) p) := by
  subst he; subst p; simp

private lemma heq_comp_eqToHom_comp {E : Type*} [Category E] {a b c d : E}
    {f : a ⟶ b} (p : b = c) {g : c ⟶ d} {a' b' c' : E} {f' : a' ⟶ b'} {g' : b' ⟶ c'}
    (ha : a = a') (hb : b = b') (hd : d = c') (hf : HEq f f') (hg : HEq g g') :
    HEq (f ≫ eqToHom p ≫ g) (f' ≫ g') := by
  subst p ha hb hd; rw [eqToHom_refl, Category.id_comp, eq_of_heq hf, eq_of_heq hg]

private lemma heq_strip2_left {E : Type*} [Category E] {a₀ a₁ a₂ b : E}
    (p₁ : a₀ = a₁) (p₂ : a₁ = a₂) (f : a₂ ⟶ b) :
    HEq (eqToHom p₁ ≫ eqToHom p₂ ≫ f) f := by
  subst p₁ p₂; simp

private lemma heq_strip3_left {E : Type*} [Category E] {a₀ a₁ a₂ a₃ b : E}
    (p₁ : a₀ = a₁) (p₂ : a₁ = a₂) (p₃ : a₂ = a₃) (f : a₃ ⟶ b) :
    HEq (eqToHom p₁ ≫ eqToHom p₂ ≫ eqToHom p₃ ≫ f) f := by
  subst p₁ p₂ p₃; simp

private lemma heq_strip_outer1 {E : Type*} [Category E] {a₀ a₁ b₁ b₂ : E}
    (p : a₀ = a₁) (f : a₁ ⟶ b₁) (q : b₁ = b₂) :
    HEq (eqToHom p ≫ f ≫ eqToHom q) f := by
  subst p q; simp

private lemma heq_strip_outer_eqToHom {E : Type*} [Category E] {a₀ a₁ b₁ b₂ c₁ c₂ : E}
    (p : a₀ = a₁) (f : a₁ ⟶ b₁) (q : b₁ = b₂) (g : b₂ ⟶ c₁) (r : c₁ = c₂) :
    HEq (eqToHom p ≫ f ≫ eqToHom q ≫ g ≫ eqToHom r) (f ≫ eqToHom q ≫ g) := by
  subst p q r; simp

private lemma heq_strip_outer3 {E : Type*} [Category E] {a₀ a₁ b₁ b₂ c₁ c₂ d₁ d₂ : E}
    (p₁ : a₀ = a₁) (f : a₁ ⟶ b₁) (p₂ : b₁ = b₂) (g : b₂ ⟶ c₁) (p₃ : c₁ = c₂) (h : c₂ ⟶ d₁)
    (p₄ : d₁ = d₂) :
    HEq (eqToHom p₁ ≫ f ≫ eqToHom p₂ ≫ g ≫ eqToHom p₃ ≫ h ≫ eqToHom p₄)
      (f ≫ eqToHom p₂ ≫ g ≫ eqToHom p₃ ≫ h) := by
  subst p₁ p₂ p₃ p₄; simp

private lemma heq_strip_outer2_tail3 {E : Type*} [Category E] {a₀ a₁ b₁ b₂ c₁ c₂ c₃ c₄ : E}
    (p₁ : a₀ = a₁) (f : a₁ ⟶ b₁) (p₂ : b₁ = b₂) (g : b₂ ⟶ c₁)
    (q₁ : c₁ = c₂) (q₂ : c₂ = c₃) (q₃ : c₃ = c₄) :
    HEq (eqToHom p₁ ≫ f ≫ eqToHom p₂ ≫ g ≫ eqToHom q₁ ≫ eqToHom q₂ ≫ eqToHom q₃)
      (f ≫ eqToHom p₂ ≫ g) := by
  subst p₁ p₂ q₁ q₂ q₃; simp

private lemma heq_eqToHom3_id_left {E : Type*} [Category E] {a₀ a₁ a₂ a₃ : E}
    (p₁ : a₀ = a₁) (p₂ : a₁ = a₂) (p₃ : a₂ = a₃) :
    HEq (eqToHom p₁ ≫ eqToHom p₂ ≫ eqToHom p₃) (𝟙 a₀) := by
  subst p₁ p₂ p₃; simp

private lemma inv_mul_coh_diagram {E : Type*} [Category E] {x y z z' w v : E}
    (ψ_inv_1 : x ⟶ y) (ψ_hom_1 : y ⟶ x) (m_inv : y ⟶ z) (m_hom : z ⟶ y)
    (a_inv : x ⟶ w) (ψ_inv_2 : w ⟶ z) (mul : x ⟶ v) (ψ_inv_3 : v ⟶ z') (ψ_hom_3 : z' ⟶ v)
    (p : z ⟶ z')
    (h_ih1 : ψ_inv_1 ≫ ψ_hom_1 = 𝟙 x)
    (h_ih_m : m_inv ≫ m_hom = 𝟙 y)
    (h_hi3 : ψ_hom_3 ≫ ψ_inv_3 = 𝟙 z')
    (h_nat : ψ_inv_1 ≫ m_inv = a_inv ≫ ψ_inv_2)
    (h_mul : p ≫ ψ_hom_3 = m_hom ≫ ψ_hom_1 ≫ mul) :
    mul ≫ ψ_inv_3 = (a_inv ≫ ψ_inv_2) ≫ p := by
  calc
    mul ≫ ψ_inv_3 = (ψ_inv_1 ≫ ψ_hom_1) ≫ mul ≫ ψ_inv_3 := by rw [h_ih1, Category.id_comp]
    _ = ψ_inv_1 ≫ (m_inv ≫ m_hom) ≫ ψ_hom_1 ≫ mul ≫ ψ_inv_3 := by
      rw [h_ih_m, Category.id_comp, Category.assoc]
    _ = (ψ_inv_1 ≫ m_inv) ≫ (m_hom ≫ ψ_hom_1 ≫ mul) ≫ ψ_inv_3 := by simp only [Category.assoc]
    _ = (a_inv ≫ ψ_inv_2) ≫ (p ≫ ψ_hom_3) ≫ ψ_inv_3 := by rw [h_nat, ← h_mul]
    _ = (a_inv ≫ ψ_inv_2) ≫ p := by simp only [Category.assoc, h_hi3, Category.comp_id]

private lemma cat_hom₂_comp2_eqToHom_app_heq {C D : Cat.{u, u}}
    {F₁ F₂ F₃ F₄ : C ⟶ D} (α : F₁ ⟶ F₂) (p : F₂ = F₃) (β : F₃ ⟶ F₄)
    (X : C) {a b c : D} {f' : a ⟶ b} {g' : b ⟶ c}
    (ha : F₁.toFunctor.obj X = a) (hb : F₂.toFunctor.obj X = b) (hd : F₄.toFunctor.obj X = c)
    (hα : HEq (α.toNatTrans.app X) f') (hβ : HEq (β.toNatTrans.app X) g') :
    HEq ((α ≫ eqToHom p ≫ β).toNatTrans.app X) (f' ≫ g') := by
  subst p
  simp only [eqToHom_refl, Category.id_comp, Cat.Hom₂.comp_app]
  exact heq_comp ha hb hd hα hβ

private lemma cat_hom₂_comp3_eqToHom_app_heq {C D : Cat.{u, u}}
    {F₁ F₂ F₃ F₄ F₅ F₆ : C ⟶ D}
    (α : F₁ ⟶ F₂) (p₁ : F₂ = F₃) (β : F₃ ⟶ F₄) (p₂ : F₄ = F₅) (γ : F₅ ⟶ F₆)
    (X : C) {a b c d : D} {f' : a ⟶ b} {g' : b ⟶ c} {h' : c ⟶ d}
    (ha : F₁.toFunctor.obj X = a) (hb : F₂.toFunctor.obj X = b)
    (hc : F₄.toFunctor.obj X = c) (hd : F₆.toFunctor.obj X = d)
    (hα : HEq (α.toNatTrans.app X) f') (hβ : HEq (β.toNatTrans.app X) g')
    (hγ : HEq (γ.toNatTrans.app X) h') :
    HEq ((α ≫ eqToHom p₁ ≫ β ≫ eqToHom p₂ ≫ γ).toNatTrans.app X) (f' ≫ g' ≫ h') := by
  subst p₁ p₂
  simp only [eqToHom_refl, Category.id_comp, Cat.Hom₂.comp_app]
  exact heq_comp ha hb hd hα (heq_comp hb hc hd hβ hγ)

private lemma eqToHom_heq_id {E : Type*} [Category E] {a b : E} (p : a = b) :
    HEq (eqToHom p) (𝟙 b) := by
  subst p; rfl

private lemma cat_hom₂_conj_app_heq {C D : Cat.{u, u}} {F₁ F₂ G₁ G₂ : C ⟶ D}
    (p : F₁ = F₂) (α : F₂ ⟶ G₁) (q : G₁ = G₂) (X : C) :
    HEq ((eqToHom p ≫ α ≫ eqToHom q).toNatTrans.app X) (α.toNatTrans.app X) := by
  subst p q; simp

private lemma whiskerRight_map₂_conj_app_heq {C D E : Cat.{u, u}} {F₁ F₂ G₁ G₂ : C ⟶ D}
    (p : F₁ = F₂) (α : F₂ ⟶ G₁) (q : G₁ = G₂)
    (H : tsigmaTwoMonad.{u}.obj D ⟶ E) (Z : FreeDistorted C) :
    HEq ((tsigmaTwoMonad.{u}.map₂ (eqToHom p ≫ α ≫ eqToHom q) ▷ H).toNatTrans.app Z)
      (H.toFunctor.map ((mapNatTrans α.toNatTrans).app Z)) := by
  subst p q
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact heq_of_eq (Cat.whiskerRight_app H (tsigmaTwoMonad.{u}.map₂ α) Z)

private lemma whiskerLeft_conj_app_heq {B C D : Cat.{u, u}} (K : B ⟶ C)
    {F₁ F₂ G₁ G₂ : C ⟶ D} (p : F₁ = F₂) (α : F₂ ⟶ G₁) (q : G₁ = G₂) (X : B) :
    HEq ((K ◁ (eqToHom p ≫ α ≫ eqToHom q)).toNatTrans.app X)
      (α.toNatTrans.app (K.toFunctor.obj X)) := by
  subst p q
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact heq_of_eq (Cat.whiskerLeft_app K α X)

private lemma whiskerRight_id_app_heq {C D : Cat.{u, u}} {F G : C ⟶ D} (α : F ⟶ G) (X : C) :
    HEq ((α ▷ 𝟙 D).toNatTrans.app X) (α.toNatTrans.app X) :=
  heq_of_eq ((Cat.whiskerRight_app (𝟙 D) α X).trans (Functor.id_map _))

private lemma roundtrip_id_src (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (a : tsigmaTwoMonad.{u}.obj A.carrier ⟶ A.carrier) :
    tsigmaTwoMonad.{u}.map (𝟙 A.carrier) ≫ a = a :=
  (congrArg (· ≫ a) (tsigmaTwoMonad.{u}.map_id A.carrier)).trans (Bicategory.Strict.id_comp a)

private lemma roundtrip_id_tgt (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (a : tsigmaTwoMonad.{u}.obj A.carrier ⟶ A.carrier) :
    a = a ≫ 𝟙 A.carrier :=
  (Bicategory.Strict.comp_id a).symm

/-- Backward roundtrip lax `T_σ`-morphism
`A ⟶ distMonToPseudoAlgebraObj (pseudoAlgebraToDistMonObj A)` whose lax `2`-cell is given by
`(pseudoAlgebraPsiNatIso A).hom`. -/
noncomputable def pseudoAlgebraRoundtripInv (A : tsigmaTwoMonad.{u}.PseudoAlgebra) :
    A ⟶ distMonToPseudoAlgebraObj (pseudoAlgebraToDistMonObj A) where
  hom := 𝟙 A.carrier
  lax :=
    eqToHom (roundtrip_id_src A (distMonToPseudoAlgebraObj (pseudoAlgebraToDistMonObj A)).act) ≫
      (pseudoAlgebraPsiNatIso A).hom.toCatHom₂ ≫
      eqToHom (roundtrip_id_tgt A A.act)
  unit_coh := by
    let A' := distMonToPseudoAlgebraObj (pseudoAlgebraToDistMonObj A)
    let lax : tsigmaTwoMonad.{u}.map (𝟙 A.carrier) ≫ A'.act ⟶ A.act ≫ 𝟙 A.carrier :=
      eqToHom (roundtrip_id_src A A'.act) ≫
        (pseudoAlgebraPsiNatIso A).hom.toCatHom₂ ≫ eqToHom (roundtrip_id_tgt A A.act)
    change eqToHom (Bicategory.Strict.comp_id (𝟙 A.carrier)).symm ≫
        𝟙 A.carrier ◁ A'.unit.hom ≫ eqToHom _ ≫ tsigmaTwoMonad.{u}.η.app A.carrier ◁ lax =
      eqToHom (Bicategory.Strict.id_comp (𝟙 A.carrier)).symm ≫
        A.unit.hom ▷ 𝟙 A.carrier ≫
        eqToHom (Bicategory.Strict.assoc (tsigmaTwoMonad.{u}.η.app A.carrier) A.act (𝟙 A.carrier))
    have hunitA' : 𝟙 A.carrier ◁ A'.unit.hom = eqToHom _ :=
      whiskerLeft_eqToIso_hom_eq (𝟙 A.carrier) A'.unit
        (distMonToPseudoAlgebraObj_unit_eq_raw (pseudoAlgebraToDistMonObj A)).symm
        (distMonToPseudoAlgebraObj_unit_eq (pseudoAlgebraToDistMonObj A))
    erw [hunitA']
    refine eq_of_heq ((heq_strip3_left _ _ _ _).trans
      ((cat_hom₂_heq_of_app _ _ ?_ ?_ fun X ↦ ?_).trans (heq_strip_outer1 _ _ _).symm))
    · erw [roundtrip_id_src A A'.act,
        distMonToPseudoAlgebraObj_unit_eq_raw (pseudoAlgebraToDistMonObj A), Category.id_comp]
      rfl
    · exact (Bicategory.Strict.assoc _ _ _).symm
    · have h1 := whiskerLeft_conj_app_heq (tsigmaTwoMonad.{u}.η.app A.carrier)
        (roundtrip_id_src A A'.act) (pseudoAlgebraPsiNatIso A).hom.toCatHom₂
        (roundtrip_id_tgt A A.act) X
      have h2 := whiskerRight_id_app_heq A.unit.hom X
      refine h1.trans ((heq_of_eq ?_).trans h2.symm)
      exact pseudoAlgebraPsiNatIso_hom_app_of A X
  mul_coh := by
    let A' := distMonToPseudoAlgebraObj (pseudoAlgebraToDistMonObj A)
    let lax : tsigmaTwoMonad.{u}.map (𝟙 A.carrier) ≫ A'.act ⟶ A.act ≫ 𝟙 A.carrier :=
      eqToHom (roundtrip_id_src A A'.act) ≫
        (pseudoAlgebraPsiNatIso A).hom.toCatHom₂ ≫ eqToHom (roundtrip_id_tgt A A.act)
    change tsigmaTwoMonad.{u}.map (tsigmaTwoMonad.{u}.map (𝟙 A.carrier)) ◁ A'.mul.hom ≫
        eqToHom _ ≫ tsigmaTwoMonad.{u}.μ.app A.carrier ◁ lax =
      eqToHom _ ≫ tsigmaTwoMonad.{u}.map₂ lax ▷ A'.act ≫ eqToHom _ ≫
        tsigmaTwoMonad.{u}.map A.act ◁ lax ≫ eqToHom _ ≫
        A.mul.hom ▷ 𝟙 A.carrier ≫ eqToHom _
    have hmulA' : tsigmaTwoMonad.{u}.map (tsigmaTwoMonad.{u}.map (𝟙 A.carrier)) ◁ A'.mul.hom =
        eqToHom _ :=
      whiskerLeft_eqToIso_hom_eq _ A'.mul
        (distMonToPseudoAlgebraObj_mul_eq_raw (pseudoAlgebraToDistMonObj A))
        (distMonToPseudoAlgebraObj_mul_eq (pseudoAlgebraToDistMonObj A))
    erw [hmulA']
    have hsrc :
        tsigmaTwoMonad.{u}.μ.app A.carrier ≫ tsigmaTwoMonad.{u}.map (𝟙 A.carrier) ≫ A'.act =
          tsigmaTwoMonad.{u}.map (tsigmaTwoMonad.{u}.map (𝟙 A.carrier) ≫ A'.act) ≫ A'.act := by
      erw [roundtrip_id_src A A'.act]
      exact (distMonToPseudoAlgebraObj_mul_eq_raw (pseudoAlgebraToDistMonObj A)).symm
    have htgt :
        tsigmaTwoMonad.{u}.μ.app A.carrier ≫ A.act ≫ 𝟙 A.carrier =
          (tsigmaTwoMonad.{u}.μ.app A.carrier ≫ A.act) ≫ 𝟙 A.carrier :=
      (Bicategory.Strict.assoc _ _ _).symm
    refine eq_of_heq ((heq_strip2_left _ _ _).trans
      ((cat_hom₂_heq_of_app _ _ hsrc htgt fun Z ↦ ?_).trans
        (heq_strip_outer3 _ _ _ _ _ _ _).symm))
    have hLapp := whiskerLeft_conj_app_heq (tsigmaTwoMonad.{u}.μ.app A.carrier)
      (roundtrip_id_src A A'.act) (pseudoAlgebraPsiNatIso A).hom.toCatHom₂
      (roundtrip_id_tgt A A.act) Z
    have hR1 := whiskerRight_map₂_conj_app_heq (roundtrip_id_src A A'.act)
      (pseudoAlgebraPsiNatIso A).hom.toCatHom₂ (roundtrip_id_tgt A A.act) A'.act Z
    have hR2 := whiskerLeft_conj_app_heq (tsigmaTwoMonad.{u}.map A.act)
      (roundtrip_id_src A A'.act) (pseudoAlgebraPsiNatIso A).hom.toCatHom₂
      (roundtrip_id_tgt A A.act) Z
    have hR3 := whiskerRight_id_app_heq A.mul.hom Z
    refine hLapp.trans ((pseudoAlgebraPsi_mul_coh_heq A Z).trans ?_)
    symm
    refine cat_hom₂_comp3_eqToHom_app_heq _ _ _ _ _ Z ?_ ?_ ?_ rfl hR1 hR2 hR3
    · exact congrArg (fun (F : tsigmaTwoMonad.{u}.obj (tsigmaTwoMonad.{u}.obj A.carrier) ⟶
          A.carrier) ↦ F.toFunctor.obj Z)
        (congrArg (fun g ↦ tsigmaTwoMonad.{u}.map g ≫ A'.act) (roundtrip_id_src A A'.act))
    · exact congrArg (fun (F : tsigmaTwoMonad.{u}.obj (tsigmaTwoMonad.{u}.obj A.carrier) ⟶
          A.carrier) ↦ F.toFunctor.obj Z)
        (congrArg (fun g ↦ tsigmaTwoMonad.{u}.map g ≫ A'.act) (roundtrip_id_tgt A A.act).symm)
    · exact congrArg (fun (F : tsigmaTwoMonad.{u}.obj (tsigmaTwoMonad.{u}.obj A.carrier) ⟶
          A.carrier) ↦ F.toFunctor.obj Z)
        (congrArg (tsigmaTwoMonad.{u}.map A.act ≫ ·) (roundtrip_id_tgt A A.act).symm)

private lemma pseudoAlgebraPsi_inv_mul_coh_heq (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (Z : FreeDistorted (FreeDistorted A.carrier)) :
    HEq ((Cat.Hom.toNatIso A.mul).hom.app Z ≫
        (pseudoAlgebraPsiNatIso A).inv.app ((muFunctor A.carrier).obj Z))
      (A.act.toFunctor.map ((mapNatTrans (pseudoAlgebraPsiNatIso A).inv).app Z) ≫
        (pseudoAlgebraPsiNatIso A).inv.app
          ((mapFunctor (distMonToPseudoAlgebraObj
            (pseudoAlgebraToDistMonObj A)).act.toFunctor).obj Z)) := by
  let A' := distMonToPseudoAlgebraObj (pseudoAlgebraToDistMonObj A)
  let ψ := pseudoAlgebraPsiNatIso A
  have hp : A'.act.toFunctor.obj ((mapFunctor A'.act.toFunctor).obj Z) =
      A'.act.toFunctor.obj ((muFunctor A.carrier).obj Z) :=
    congrArg (fun (F : tsigmaTwoMonad.{u}.obj (tsigmaTwoMonad.{u}.obj A.carrier) ⟶ A.carrier) ↦
        F.toFunctor.obj Z)
      (distMonToPseudoAlgebraObj_mul_eq_raw (pseudoAlgebraToDistMonObj A))
  refine (heq_of_eq ?_).trans (comp_eqToHom_heq _ hp)
  have hmul := pseudoAlgebraPsi_mul_coh A Z hp
  have hinv_hom_map :
      A'.act.toFunctor.map ((mapNatTrans ψ.inv).app Z) ≫
        A'.act.toFunctor.map ((mapNatTrans ψ.hom).app Z) =
      𝟙 (A'.act.toFunctor.obj ((mapFunctor A.act.toFunctor).obj Z)) := by
    have h0 : (mapNatTrans ψ.inv).app Z ≫ (mapNatTrans ψ.hom).app Z = 𝟙 _ := by
      erw [← NatTrans.comp_app, ← mapNatTrans_comp, ψ.inv_hom_id, mapNatTrans_id]
      rfl
    erw [← Functor.map_comp, h0]
    exact CategoryTheory.Functor.map_id A'.act.toFunctor _
  have hnat_inv :
      ψ.inv.app ((mapFunctor A.act.toFunctor).obj Z) ≫
        A'.act.toFunctor.map ((mapNatTrans ψ.inv).app Z) =
      A.act.toFunctor.map ((mapNatTrans ψ.inv).app Z) ≫
        ψ.inv.app ((mapFunctor A'.act.toFunctor).obj Z) :=
    (ψ.inv.naturality ((mapNatTrans ψ.inv).app Z)).symm
  exact inv_mul_coh_diagram
    (ψ.inv.app ((mapFunctor A.act.toFunctor).obj Z))
    (ψ.hom.app ((mapFunctor A.act.toFunctor).obj Z))
    (A'.act.toFunctor.map ((mapNatTrans ψ.inv).app Z))
    (A'.act.toFunctor.map ((mapNatTrans ψ.hom).app Z))
    (A.act.toFunctor.map ((mapNatTrans ψ.inv).app Z))
    (ψ.inv.app ((mapFunctor A'.act.toFunctor).obj Z))
    ((Cat.Hom.toNatIso A.mul).hom.app Z)
    (ψ.inv.app ((muFunctor A.carrier).obj Z))
    (ψ.hom.app ((muFunctor A.carrier).obj Z))
    (eqToHom hp)
    (ψ.inv_hom_id_app ((mapFunctor A.act.toFunctor).obj Z))
    hinv_hom_map
    (ψ.hom_inv_id_app ((muFunctor A.carrier).obj Z))
    hnat_inv
    hmul

/-- Forward roundtrip lax `T_σ`-morphism
`distMonToPseudoAlgebraObj (pseudoAlgebraToDistMonObj A) ⟶ A` whose lax `2`-cell is given by
`(pseudoAlgebraPsiNatIso A).inv`. -/
noncomputable def pseudoAlgebraRoundtripHom (A : tsigmaTwoMonad.{u}.PseudoAlgebra) :
    distMonToPseudoAlgebraObj (pseudoAlgebraToDistMonObj A) ⟶ A where
  hom := 𝟙 A.carrier
  lax :=
    eqToHom (roundtrip_id_src A A.act) ≫
      (pseudoAlgebraPsiNatIso A).inv.toCatHom₂ ≫
      eqToHom (roundtrip_id_tgt A (distMonToPseudoAlgebraObj (pseudoAlgebraToDistMonObj A)).act)
  unit_coh := by
    let A' := distMonToPseudoAlgebraObj (pseudoAlgebraToDistMonObj A)
    let lax : tsigmaTwoMonad.{u}.map (𝟙 A.carrier) ≫ A.act ⟶ A'.act ≫ 𝟙 A.carrier :=
      eqToHom (roundtrip_id_src A A.act) ≫
        (pseudoAlgebraPsiNatIso A).inv.toCatHom₂ ≫ eqToHom (roundtrip_id_tgt A A'.act)
    change eqToHom (Bicategory.Strict.comp_id (𝟙 A.carrier)).symm ≫
        𝟙 A.carrier ◁ A.unit.hom ≫ eqToHom _ ≫ tsigmaTwoMonad.{u}.η.app A.carrier ◁ lax =
      eqToHom (Bicategory.Strict.id_comp (𝟙 A.carrier)).symm ≫
        A'.unit.hom ▷ 𝟙 A.carrier ≫
        eqToHom (Bicategory.Strict.assoc (tsigmaTwoMonad.{u}.η.app A.carrier) A'.act (𝟙 A.carrier))
    have hunitA' : A'.unit.hom ▷ 𝟙 A.carrier = eqToHom _ :=
      eqToIso_hom_whiskerRight_eq A'.unit
        (distMonToPseudoAlgebraObj_unit_eq_raw (pseudoAlgebraToDistMonObj A)).symm
        (distMonToPseudoAlgebraObj_unit_eq (pseudoAlgebraToDistMonObj A)) (𝟙 A.carrier)
    erw [hunitA']
    have hsrc : 𝟙 A.carrier ≫ 𝟙 A.carrier = 𝟙 A.carrier := Bicategory.Strict.id_comp _
    have htgt : tsigmaTwoMonad.{u}.η.app A.carrier ≫ A'.act ≫ 𝟙 A.carrier = 𝟙 A.carrier := by
      erw [Category.comp_id, distMonToPseudoAlgebraObj_unit_eq_raw (pseudoAlgebraToDistMonObj A)]
      rfl
    refine eq_of_heq ((eqToHom_comp_heq _ _).trans
      ((cat_hom₂_heq_of_app _ _ hsrc htgt fun X ↦ ?_).trans
        (heq_eqToHom3_id_left _ _ _).symm))
    have h1 : HEq ((𝟙 A.carrier ◁ A.unit.hom).toNatTrans.app X)
        ((Cat.Hom.toNatIso A.unit).hom.app X) :=
      heq_of_eq (Cat.whiskerLeft_app (𝟙 A.carrier) A.unit.hom X)
    have h2 := whiskerLeft_conj_app_heq (tsigmaTwoMonad.{u}.η.app A.carrier)
      (roundtrip_id_src A A.act) (pseudoAlgebraPsiNatIso A).inv.toCatHom₂
      (roundtrip_id_tgt A A'.act) X
    have hX : A'.act.toFunctor.obj (FreeDistorted.of X) = X :=
      congrArg (fun (F : A.carrier ⟶ A.carrier) ↦ F.toFunctor.obj X)
        (distMonToPseudoAlgebraObj_unit_eq_raw (pseudoAlgebraToDistMonObj A))
    have hcancel :
        HEq ((Cat.Hom.toNatIso A.unit).hom.app X ≫
              (pseudoAlgebraPsiNatIso A).inv.app (FreeDistorted.of X))
          (𝟙 X) := by
      have heq1 :
          (Cat.Hom.toNatIso A.unit).hom.app X ≫
              (pseudoAlgebraPsiNatIso A).inv.app (FreeDistorted.of X) =
            𝟙 (A'.act.toFunctor.obj (FreeDistorted.of X)) := by
        erw [← pseudoAlgebraPsiNatIso_hom_app_of A X, (pseudoAlgebraPsiNatIso A).hom_inv_id_app]
      refine (heq_of_eq heq1).trans ?_
      exact heq_congr₁ (fun Y : A.carrier ↦ 𝟙 Y) hX
    rw [Cat.Hom₂.id_app]
    exact (cat_hom₂_comp2_eqToHom_app_heq _ _ _ X rfl rfl rfl h1 h2).trans hcancel
  mul_coh := by
    let A' := distMonToPseudoAlgebraObj (pseudoAlgebraToDistMonObj A)
    let lax : tsigmaTwoMonad.{u}.map (𝟙 A.carrier) ≫ A.act ⟶ A'.act ≫ 𝟙 A.carrier :=
      eqToHom (roundtrip_id_src A A.act) ≫
        (pseudoAlgebraPsiNatIso A).inv.toCatHom₂ ≫ eqToHom (roundtrip_id_tgt A A'.act)
    change tsigmaTwoMonad.{u}.map (tsigmaTwoMonad.{u}.map (𝟙 A.carrier)) ◁ A.mul.hom ≫
        eqToHom _ ≫ tsigmaTwoMonad.{u}.μ.app A.carrier ◁ lax =
      eqToHom _ ≫ tsigmaTwoMonad.{u}.map₂ lax ▷ A.act ≫ eqToHom _ ≫
        tsigmaTwoMonad.{u}.map A'.act ◁ lax ≫ eqToHom _ ≫
        A'.mul.hom ▷ 𝟙 A.carrier ≫ eqToHom _
    have hmulA' : A'.mul.hom ▷ 𝟙 A.carrier = eqToHom _ :=
      eqToIso_hom_whiskerRight_eq A'.mul
        (distMonToPseudoAlgebraObj_mul_eq_raw (pseudoAlgebraToDistMonObj A))
        (distMonToPseudoAlgebraObj_mul_eq (pseudoAlgebraToDistMonObj A)) (𝟙 A.carrier)
    erw [hmulA']
    have hmul_id :
        tsigmaTwoMonad.{u}.map (tsigmaTwoMonad.{u}.map (𝟙 A.carrier)) =
          𝟙 (tsigmaTwoMonad.{u}.obj (tsigmaTwoMonad.{u}.obj A.carrier)) := by
      rw [tsigmaTwoMonad.{u}.map_id A.carrier, tsigmaTwoMonad.{u}.map_id]
    have hmul_tail :
        tsigmaTwoMonad.{u}.map A'.act ≫ A'.act ≫ 𝟙 A.carrier =
          tsigmaTwoMonad.{u}.μ.app A.carrier ≫ A'.act ≫ 𝟙 A.carrier := by
      erw [Category.comp_id]
      exact distMonToPseudoAlgebraObj_mul_eq_raw (pseudoAlgebraToDistMonObj A)
    have hsrc :
        tsigmaTwoMonad.{u}.map (tsigmaTwoMonad.{u}.map (𝟙 A.carrier)) ≫
            tsigmaTwoMonad.{u}.map A.act ≫ A.act =
          tsigmaTwoMonad.{u}.map (tsigmaTwoMonad.{u}.map (𝟙 A.carrier) ≫ A.act) ≫ A.act := by
      rw [hmul_id, Category.id_comp, roundtrip_id_src A A.act]
    refine eq_of_heq ((cat_hom₂_heq_of_app _ _ hsrc hmul_tail.symm fun Z ↦ ?_).trans
      (heq_strip_outer2_tail3 _ _ _ _ _ _ _).symm)
    have hL1 : HEq ((tsigmaTwoMonad.{u}.map (tsigmaTwoMonad.{u}.map (𝟙 A.carrier)) ◁
          A.mul.hom).toNatTrans.app Z) ((Cat.Hom.toNatIso A.mul).hom.app Z) := by
      rw [Cat.whiskerLeft_app]
      have hid : (tsigmaTwoMonad.{u}.map (tsigmaTwoMonad.{u}.map (𝟙 A.carrier))).toFunctor.obj Z =
          Z := by
        rw [hmul_id]; rfl
      exact heq_congr₁ (fun W ↦ (Cat.Hom.toNatIso A.mul).hom.app W) hid
    have hL2 := whiskerLeft_conj_app_heq (tsigmaTwoMonad.{u}.μ.app A.carrier)
      (roundtrip_id_src A A.act) (pseudoAlgebraPsiNatIso A).inv.toCatHom₂
      (roundtrip_id_tgt A A'.act) Z
    have hR1 := whiskerRight_map₂_conj_app_heq (roundtrip_id_src A A.act)
      (pseudoAlgebraPsiNatIso A).inv.toCatHom₂ (roundtrip_id_tgt A A'.act) A.act Z
    have hR2 := whiskerLeft_conj_app_heq (tsigmaTwoMonad.{u}.map A'.act)
      (roundtrip_id_src A A.act) (pseudoAlgebraPsiNatIso A).inv.toCatHom₂
      (roundtrip_id_tgt A A'.act) Z
    refine HEq.trans ?_ ((pseudoAlgebraPsi_inv_mul_coh_heq A Z).trans ?_)
    · refine cat_hom₂_comp2_eqToHom_app_heq _ _ _ Z ?_ ?_ rfl hL1 hL2
      · exact congrArg (fun (F : tsigmaTwoMonad.{u}.obj (tsigmaTwoMonad.{u}.obj A.carrier) ⟶
            A.carrier) ↦ F.toFunctor.obj Z) (by rw [hmul_id, Category.id_comp])
      · exact congrArg (fun (F : tsigmaTwoMonad.{u}.obj (tsigmaTwoMonad.{u}.obj A.carrier) ⟶
            A.carrier) ↦ F.toFunctor.obj Z) (by rw [hmul_id, Category.id_comp])
    · symm
      refine cat_hom₂_comp2_eqToHom_app_heq _ _ _ Z ?_ ?_ rfl hR1 hR2
      · exact congrArg (fun (F : tsigmaTwoMonad.{u}.obj (tsigmaTwoMonad.{u}.obj A.carrier) ⟶
            A.carrier) ↦ F.toFunctor.obj Z)
          (congrArg (fun g ↦ tsigmaTwoMonad.{u}.map g ≫ A.act) (roundtrip_id_src A A.act))
      · exact congrArg (fun (F : tsigmaTwoMonad.{u}.obj (tsigmaTwoMonad.{u}.obj A.carrier) ⟶
            A.carrier) ↦ F.toFunctor.obj Z)
          (congrArg (fun g ↦ tsigmaTwoMonad.{u}.map g ≫ A.act) (roundtrip_id_tgt A A'.act).symm)

/-- Strict roundtrip inverse law
`pseudoAlgebraRoundtripHom A ≫ pseudoAlgebraRoundtripInv A = 𝟙`. -/
theorem pseudoAlgebraRoundtripHom_comp_inv (A : tsigmaTwoMonad.{u}.PseudoAlgebra) :
    (pseudoAlgebraRoundtripHom A).comp (pseudoAlgebraRoundtripInv A) =
      TwoMonad.LaxHom.id (distMonToPseudoAlgebraObj (pseudoAlgebraToDistMonObj A)) := by
  let A' := distMonToPseudoAlgebraObj (pseudoAlgebraToDistMonObj A)
  refine TwoMonad.LaxHom.ext (Bicategory.Strict.id_comp (𝟙 A.carrier)) ?_
  rw [TwoMonad.LaxHom.comp_lax, TwoMonad.LaxHom.id_lax]
  have hR : HEq (eqToHom (((congrArg (· ≫ A'.act)
      (tsigmaTwoMonad.{u}.map_id A'.carrier)).trans (Bicategory.Strict.id_comp A'.act)).trans
      (Bicategory.Strict.comp_id A'.act).symm)) (𝟙 A'.act) :=
    eqToHom_heq_id _
  have hsrc :
      tsigmaTwoMonad.{u}.map (pseudoAlgebraRoundtripHom A).hom ≫
          tsigmaTwoMonad.{u}.map (pseudoAlgebraRoundtripInv A).hom ≫ A'.act = A'.act := by
    change tsigmaTwoMonad.{u}.map (𝟙 A.carrier) ≫
      tsigmaTwoMonad.{u}.map (𝟙 A.carrier) ≫ A'.act = A'.act
    erw [roundtrip_id_src A A'.act, roundtrip_id_src A A'.act]
  have htgt :
      (A'.act ≫ (pseudoAlgebraRoundtripHom A).hom) ≫ (pseudoAlgebraRoundtripInv A).hom =
        A'.act := by
    change (A'.act ≫ 𝟙 A.carrier) ≫ 𝟙 A.carrier = A'.act
    erw [Category.comp_id, Category.comp_id]
  refine (heq_strip_outer_eqToHom _ _ _ _ _).trans
    ((cat_hom₂_heq_of_app _ _ hsrc htgt fun W ↦ ?_).trans hR.symm)
  simp only [Cat.Hom₂.comp_app, Cat.eqToHom_app, Cat.Hom₂.id_app]
  have h1 : HEq ((tsigmaTwoMonad.{u}.map (pseudoAlgebraRoundtripHom A).hom ◁
        (pseudoAlgebraRoundtripInv A).lax).toNatTrans.app W)
      ((pseudoAlgebraPsiNatIso A).hom.app W) := by
    have hw := whiskerLeft_conj_app_heq (tsigmaTwoMonad.{u}.map (𝟙 A.carrier))
      (roundtrip_id_src A A'.act) (pseudoAlgebraPsiNatIso A).hom.toCatHom₂
      (roundtrip_id_tgt A A.act) W
    have hid : (tsigmaTwoMonad.{u}.map (𝟙 A.carrier)).toFunctor.obj W = W := by
      rw [tsigmaTwoMonad.{u}.map_id A.carrier]; rfl
    exact hw.trans (heq_congr₁ (fun X ↦ (pseudoAlgebraPsiNatIso A).hom.app X) hid)
  have h2 : HEq (((pseudoAlgebraRoundtripHom A).lax ▷
        (pseudoAlgebraRoundtripInv A).hom).toNatTrans.app W)
      ((pseudoAlgebraPsiNatIso A).inv.app W) :=
    (whiskerRight_id_app_heq (pseudoAlgebraRoundtripHom A).lax W).trans
      (cat_hom₂_conj_app_heq (roundtrip_id_src A A.act)
        (pseudoAlgebraPsiNatIso A).inv.toCatHom₂ (roundtrip_id_tgt A A'.act) W)
  refine (heq_comp_eqToHom_comp _ ?_ ?_ rfl h1 h2).trans (heq_of_eq ?_)
  · exact congrArg (fun (F : tsigmaTwoMonad.{u}.obj A.carrier ⟶ A.carrier) ↦ F.toFunctor.obj W) hsrc
  · exact congrArg (fun (F : tsigmaTwoMonad.{u}.obj A.carrier ⟶ A.carrier) ↦ F.toFunctor.obj W)
      (by change tsigmaTwoMonad.{u}.map (𝟙 A.carrier) ≫ A.act ≫ 𝟙 A.carrier = A.act
          erw [roundtrip_id_src A (A.act ≫ 𝟙 A.carrier), Category.comp_id])
  · exact (pseudoAlgebraPsiNatIso A).hom_inv_id_app W

/-- Strict roundtrip inverse law
`pseudoAlgebraRoundtripInv A ≫ pseudoAlgebraRoundtripHom A = 𝟙`. -/
theorem pseudoAlgebraRoundtripInv_comp_hom (A : tsigmaTwoMonad.{u}.PseudoAlgebra) :
    (pseudoAlgebraRoundtripInv A).comp (pseudoAlgebraRoundtripHom A) =
      TwoMonad.LaxHom.id A := by
  let A' := distMonToPseudoAlgebraObj (pseudoAlgebraToDistMonObj A)
  refine TwoMonad.LaxHom.ext (Bicategory.Strict.id_comp (𝟙 A.carrier)) ?_
  rw [TwoMonad.LaxHom.comp_lax, TwoMonad.LaxHom.id_lax]
  have hR : HEq (eqToHom (((congrArg (· ≫ A.act)
      (tsigmaTwoMonad.{u}.map_id A.carrier)).trans (Bicategory.Strict.id_comp A.act)).trans
      (Bicategory.Strict.comp_id A.act).symm)) (𝟙 A.act) :=
    eqToHom_heq_id _
  have hsrc :
      tsigmaTwoMonad.{u}.map (pseudoAlgebraRoundtripInv A).hom ≫
          tsigmaTwoMonad.{u}.map (pseudoAlgebraRoundtripHom A).hom ≫ A.act = A.act := by
    change tsigmaTwoMonad.{u}.map (𝟙 A.carrier) ≫
      tsigmaTwoMonad.{u}.map (𝟙 A.carrier) ≫ A.act = A.act
    erw [roundtrip_id_src A A.act, roundtrip_id_src A A.act]
  have htgt :
      (A.act ≫ (pseudoAlgebraRoundtripInv A).hom) ≫ (pseudoAlgebraRoundtripHom A).hom =
        A.act := by
    change (A.act ≫ 𝟙 A.carrier) ≫ 𝟙 A.carrier = A.act
    erw [Category.comp_id, Category.comp_id]
  refine (heq_strip_outer_eqToHom _ _ _ _ _).trans
    ((cat_hom₂_heq_of_app _ _ hsrc htgt fun W ↦ ?_).trans hR.symm)
  simp only [Cat.Hom₂.comp_app, Cat.eqToHom_app, Cat.Hom₂.id_app]
  have h1 : HEq ((tsigmaTwoMonad.{u}.map (pseudoAlgebraRoundtripInv A).hom ◁
        (pseudoAlgebraRoundtripHom A).lax).toNatTrans.app W)
      ((pseudoAlgebraPsiNatIso A).inv.app W) := by
    have hw := whiskerLeft_conj_app_heq (tsigmaTwoMonad.{u}.map (𝟙 A.carrier))
      (roundtrip_id_src A A.act) (pseudoAlgebraPsiNatIso A).inv.toCatHom₂
      (roundtrip_id_tgt A A'.act) W
    have hid : (tsigmaTwoMonad.{u}.map (𝟙 A.carrier)).toFunctor.obj W = W := by
      rw [tsigmaTwoMonad.{u}.map_id A.carrier]; rfl
    exact hw.trans (heq_congr₁ (fun X ↦ (pseudoAlgebraPsiNatIso A).inv.app X) hid)
  have h2 : HEq (((pseudoAlgebraRoundtripInv A).lax ▷
        (pseudoAlgebraRoundtripHom A).hom).toNatTrans.app W)
      ((pseudoAlgebraPsiNatIso A).hom.app W) :=
    (whiskerRight_id_app_heq (pseudoAlgebraRoundtripInv A).lax W).trans
      (cat_hom₂_conj_app_heq (roundtrip_id_src A A'.act)
        (pseudoAlgebraPsiNatIso A).hom.toCatHom₂ (roundtrip_id_tgt A A.act) W)
  refine (heq_comp_eqToHom_comp _ ?_ ?_ rfl h1 h2).trans (heq_of_eq ?_)
  · exact congrArg (fun (F : tsigmaTwoMonad.{u}.obj A.carrier ⟶ A.carrier) ↦ F.toFunctor.obj W) hsrc
  · exact congrArg (fun (F : tsigmaTwoMonad.{u}.obj A.carrier ⟶ A.carrier) ↦ F.toFunctor.obj W)
      (by change tsigmaTwoMonad.{u}.map (𝟙 A.carrier) ≫ A'.act ≫ 𝟙 A.carrier = A'.act
          erw [roundtrip_id_src A (A'.act ≫ 𝟙 A.carrier), Category.comp_id])
  · exact (pseudoAlgebraPsiNatIso A).inv_hom_id_app W

/-- Internal equivalence in `tsigmaTwoMonad.{u}.PseudoAlgebra` witnessing that every
`T_σ`-pseudo-algebra `A` is equivalent to `distMonToPseudoAlgebraObj (pseudoAlgebraToDistMonObj A)`.
-/
noncomputable def pseudoAlgebraRoundtripEquiv (A : tsigmaTwoMonad.{u}.PseudoAlgebra) :
    distMonToPseudoAlgebraObj (pseudoAlgebraToDistMonObj A) ≌ A :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (eqToIso (pseudoAlgebraRoundtripHom_comp_inv A).symm)
    (eqToIso (pseudoAlgebraRoundtripInv_comp_hom A))

/-- `distMonToPseudoAlgebra` is biessentially surjective on objects. -/
instance instIsBiessSurjDistMonToPseudoAlgebra :
    (distMonToPseudoAlgebra.{u}.toPseudofunctor).IsBiessSurj where
  exists_equivalence A := ⟨pseudoAlgebraToDistMonObj A, ⟨pseudoAlgebraRoundtripEquiv A⟩⟩

/-- Biequivalence between `DistMon.{u, u}` and `tsigmaTwoMonad.{u}.PseudoAlgebra`. -/
noncomputable def distMonPseudoAlgebraBiequiv :
    TauCeti.Biequivalence DistMon.{u, u} tsigmaTwoMonad.{u}.PseudoAlgebra :=
  (distMonToPseudoAlgebra.{u}.toPseudofunctor).biequivalenceOfBiessSurjOfLocalEquivalence

/-- The forward pseudofunctor of `distMonPseudoAlgebraBiequiv` is `distMonToPseudoAlgebra`. -/
@[simp]
theorem distMonPseudoAlgebraBiequiv_functor :
    distMonPseudoAlgebraBiequiv.{u}.functor = distMonToPseudoAlgebra.{u}.toPseudofunctor :=
  (distMonToPseudoAlgebra.{u}.toPseudofunctor).biequivalenceOfBiessSurjOfLocalEquivalence_functor

/-- `distMonToPseudoAlgebra.toPseudofunctor` is a biequivalence. -/
theorem isBiequivalence_distMonToPseudoAlgebra :
    (distMonToPseudoAlgebra.{u}.toPseudofunctor).IsBiequivalence :=
  ⟨distMonPseudoAlgebraBiequiv.{u}, distMonPseudoAlgebraBiequiv_functor.{u}⟩

end BiessSurj

section CorStrict2Cat

open Bicategory

/-- The `2`-category `tsigmaTwoMonad.{u}.PseudoAlgebra` of `T_σ`-pseudo-algebras, lax
`T_σ`-morphisms, and `T_σ`-transformations is strict. -/
theorem tsigmaPseudoAlgebra_strict :
    Bicategory.Strict tsigmaTwoMonad.{u}.PseudoAlgebra :=
  inferInstance

/-- Composition of `1`-cells in `tsigmaTwoMonad.{u}.PseudoAlgebra` recovers composite `σ`-lax
monoidal functors and their exact tensorator and unit laxator formulas. -/
theorem cor_strict2cat_comp_laxators {C D E : DistMon.{u, u}} (F : C ⟶ D) (G : D ⟶ E) :
    pseudoAlgebraHomToDistMon
        ((distMonToPseudoAlgebra.{u}.map F) ≫ (distMonToPseudoAlgebra.{u}.map G)) = F.comp G ∧
      (∀ X Y : C,
        (pseudoAlgebraHomToDistMon
            ((distMonToPseudoAlgebra.{u}.map F) ≫ (distMonToPseudoAlgebra.{u}.map G))).μ X Y =
          G.μ (F.obj X) (F.obj Y) ≫ G.map (F.μ X Y)) ∧
      (pseudoAlgebraHomToDistMon
          ((distMonToPseudoAlgebra.{u}.map F) ≫ (distMonToPseudoAlgebra.{u}.map G))).ε =
        G.ε ≫ G.map F.ε := by
  have hcomp :
      pseudoAlgebraHomToDistMon
          ((distMonToPseudoAlgebra.{u}.map F) ≫ (distMonToPseudoAlgebra.{u}.map G)) =
        F.comp G := by
    erw [← distMonToPseudoAlgebra.{u}.map_comp F G, distMonToPseudoAlgebra_map]
    exact pseudoAlgebraHomToDistMon_distMonToPseudoAlgebraMap (F.comp G)
  refine ⟨hcomp, fun X Y ↦ ?_, ?_⟩
  · exact eq_of_heq ((heq_congr₁ (fun H : C ⟶ E ↦ H.μ X Y) hcomp).trans
      (heq_of_eq (LaxDistortedFunctor.comp_μ F G X Y)))
  · exact eq_of_heq ((heq_congr₁ (fun H : C ⟶ E ↦ H.ε) hcomp).trans
      (heq_of_eq (LaxDistortedFunctor.comp_ε F G)))

/-- Strict associativity of `1`-cell composition and composite laxators in `DistMon.{u, u}`
recovered from `Bicategory.Strict.assoc` in `tsigmaTwoMonad.{u}.PseudoAlgebra`. -/
theorem cor_strict2cat_assoc_laxators {C D E K : DistMon.{u, u}}
    (F : C ⟶ D) (G : D ⟶ E) (H : E ⟶ K) :
    ((F ≫ G) ≫ H = F ≫ (G ≫ H)) ∧
      (∀ X Y : C, ((F ≫ G) ≫ H).μ X Y = (F ≫ (G ≫ H)).μ X Y) ∧
      ((F ≫ G) ≫ H).ε = (F ≫ (G ≫ H)).ε := by
  have hstrict :
      ((distMonToPseudoAlgebra.{u}.map F) ≫ (distMonToPseudoAlgebra.{u}.map G)) ≫
          (distMonToPseudoAlgebra.{u}.map H) =
        (distMonToPseudoAlgebra.{u}.map F) ≫
          ((distMonToPseudoAlgebra.{u}.map G) ≫ (distMonToPseudoAlgebra.{u}.map H)) :=
    Bicategory.Strict.assoc _ _ _
  rw [← distMonToPseudoAlgebra.{u}.map_comp, ← distMonToPseudoAlgebra.{u}.map_comp,
    ← distMonToPseudoAlgebra.{u}.map_comp, ← distMonToPseudoAlgebra.{u}.map_comp,
    distMonToPseudoAlgebra_map, distMonToPseudoAlgebra_map] at hstrict
  have hassoc : (F ≫ G) ≫ H = F ≫ (G ≫ H) := by
    have h := congrArg pseudoAlgebraHomToDistMon hstrict
    rwa [pseudoAlgebraHomToDistMon_distMonToPseudoAlgebraMap,
      pseudoAlgebraHomToDistMon_distMonToPseudoAlgebraMap] at h
  refine ⟨hassoc, fun X Y ↦ ?_, ?_⟩
  · exact eq_of_heq (heq_congr₁ (fun (L : C ⟶ K) ↦ L.μ X Y) hassoc)
  · exact eq_of_heq (heq_congr₁ (fun (L : C ⟶ K) ↦ L.ε) hassoc)

/-- Strict interchange law for `2`-cells in `DistMon.{u, u}` recovered from horizontal/vertical
interchange in `tsigmaTwoMonad.{u}.PseudoAlgebra` via the local equivalence
`pseudoAlgebraHomCatEquiv`. -/
theorem cor_strict2cat_interchange {C D E : DistMon.{u, u}}
    {F₀ F₁ F₂ : C ⟶ D} {G₀ G₁ G₂ : D ⟶ E}
    (η : F₀ ⟶ F₁) (θ : F₁ ⟶ F₂) (φ : G₀ ⟶ G₁) (ψ : G₁ ⟶ G₂) :
    ((η ≫ θ) ▷ G₀ ≫ F₂ ◁ (φ ≫ ψ)) =
      (η ▷ G₀ ≫ F₁ ◁ φ) ≫ (θ ▷ G₁ ≫ F₂ ◁ ψ) := by
  have hfaith : ((distMonToPseudoAlgebra.{u}.toPseudofunctor).mapFunctor C E).Faithful := by
    rw [← pseudoAlgebraHomCatEquiv_functor C E]
    exact (pseudoAlgebraHomCatEquiv C E).faithful_functor
  apply ((distMonToPseudoAlgebra.{u}.toPseudofunctor).mapFunctor C E).map_injective
  change distMonToPseudoAlgebra.{u}.map₂ ((η ≫ θ) ▷ G₀ ≫ F₂ ◁ (φ ≫ ψ)) =
    distMonToPseudoAlgebra.{u}.map₂ ((η ▷ G₀ ≫ F₁ ◁ φ) ≫ (θ ▷ G₁ ≫ F₂ ◁ ψ))
  have hm : ∀ {X Y : DistMon.{u, u}} {P Q : X ⟶ Y} (α : P ⟶ Q),
      (distMonToPseudoAlgebra.{u}.map₂ α).cell₂ = α.hom.toCatHom₂ := fun α ↦ by
    rw [distMonToPseudoAlgebra_map₂]; exact distMonToPseudoAlgebraMap₂_cell₂ α
  apply TwoMonad.LaxHom.Hom₂.ext
  have h1 :
      (distMonToPseudoAlgebra.{u}.map₂ ((η ≫ θ) ▷ G₀ ≫ F₂ ◁ (φ ≫ ψ))).cell₂ =
        ((distMonToPseudoAlgebra.{u}.map₂ η ≫ distMonToPseudoAlgebra.{u}.map₂ θ) ▷
              distMonToPseudoAlgebra.{u}.map G₀ ≫
            distMonToPseudoAlgebra.{u}.map F₂ ◁
              (distMonToPseudoAlgebra.{u}.map₂ φ ≫ distMonToPseudoAlgebra.{u}.map₂ ψ)).cell₂ := by
    erw [TwoMonad.LaxHom.comp_cell₂, TwoMonad.LaxHom.whiskerRight_cell₂,
      TwoMonad.LaxHom.whiskerLeft_cell₂, TwoMonad.LaxHom.comp_cell₂,
      TwoMonad.LaxHom.comp_cell₂, hm, hm, hm, hm, hm]
    apply Cat.Hom₂.ext; ext X
    change (((η ≫ θ) ▷ G₀ ≫ F₂ ◁ (φ ≫ ψ)).hom).app X = _
    erw [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.whiskerLeft_app,
      Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
    erw [LaxDistortedFunctor.comp_hom_app, LaxDistortedFunctor.Hom.whiskerRight_hom_app,
      LaxDistortedFunctor.Hom.whiskerLeft_hom_app, LaxDistortedFunctor.comp_hom_app,
      LaxDistortedFunctor.comp_hom_app]
    rfl
  have h2 :
      (distMonToPseudoAlgebra.{u}.map₂ ((η ▷ G₀ ≫ F₁ ◁ φ) ≫ (θ ▷ G₁ ≫ F₂ ◁ ψ))).cell₂ =
        ((distMonToPseudoAlgebra.{u}.map₂ η ▷ distMonToPseudoAlgebra.{u}.map G₀ ≫
              distMonToPseudoAlgebra.{u}.map F₁ ◁ distMonToPseudoAlgebra.{u}.map₂ φ) ≫
            (distMonToPseudoAlgebra.{u}.map₂ θ ▷ distMonToPseudoAlgebra.{u}.map G₁ ≫
              distMonToPseudoAlgebra.{u}.map F₂ ◁ distMonToPseudoAlgebra.{u}.map₂ ψ)).cell₂ := by
    erw [TwoMonad.LaxHom.comp_cell₂, TwoMonad.LaxHom.comp_cell₂, TwoMonad.LaxHom.comp_cell₂,
      TwoMonad.LaxHom.whiskerRight_cell₂, TwoMonad.LaxHom.whiskerLeft_cell₂,
      TwoMonad.LaxHom.whiskerRight_cell₂, TwoMonad.LaxHom.whiskerLeft_cell₂,
      hm, hm, hm, hm, hm]
    apply Cat.Hom₂.ext; ext X
    change (((η ▷ G₀ ≫ F₁ ◁ φ) ≫ (θ ▷ G₁ ≫ F₂ ◁ ψ)).hom).app X = _
    erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
      Cat.whiskerRight_app, Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.whiskerLeft_app]
    erw [LaxDistortedFunctor.comp_hom_app, LaxDistortedFunctor.comp_hom_app,
      LaxDistortedFunctor.comp_hom_app, LaxDistortedFunctor.Hom.whiskerRight_hom_app,
      LaxDistortedFunctor.Hom.whiskerLeft_hom_app, LaxDistortedFunctor.Hom.whiskerRight_hom_app,
      LaxDistortedFunctor.Hom.whiskerLeft_hom_app]
    rfl
  rw [h1, h2]
  have hinter :
      ((distMonToPseudoAlgebra.{u}.map₂ η ≫ distMonToPseudoAlgebra.{u}.map₂ θ) ▷
            distMonToPseudoAlgebra.{u}.map G₀ ≫
          distMonToPseudoAlgebra.{u}.map F₂ ◁
            (distMonToPseudoAlgebra.{u}.map₂ φ ≫ distMonToPseudoAlgebra.{u}.map₂ ψ)) =
        (distMonToPseudoAlgebra.{u}.map₂ η ▷ distMonToPseudoAlgebra.{u}.map G₀ ≫
            distMonToPseudoAlgebra.{u}.map F₁ ◁ distMonToPseudoAlgebra.{u}.map₂ φ) ≫
          (distMonToPseudoAlgebra.{u}.map₂ θ ▷ distMonToPseudoAlgebra.{u}.map G₁ ≫
            distMonToPseudoAlgebra.{u}.map F₂ ◁ distMonToPseudoAlgebra.{u}.map₂ ψ) := by
    simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
    congr 1
    rw [← Category.assoc, ← Category.assoc, Bicategory.whisker_exchange]
  exact congrArg TwoMonad.LaxHom.Hom₂.cell₂ hinter

end CorStrict2Cat

end Papers.arxiv_2511_17544
