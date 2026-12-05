module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yee-Jian Tan, Andreas Nuyts, Dominique
   Devriese, "Towards Computational UIP in Cubical Agda", arXiv:2511.21209,
   https://arxiv.org/abs/2511.21209. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_21209.SqFill
public import Papers.arxiv_2511_21209.SqPAlign

/-!
# Heterogeneous Square-Filling (`SqPFill`), Sigma, and Coproducts: Section 4.4

This module formalizes Definition 4.12 (`SqPFill` and dependent `SqPFillFamily`), the comparison
with homogeneous `SqFill` on constant squares, Theorem 4.14 (`SqPFill-Sigma`, direct without Kan
operations), and Theorem 4.15 (`SqPFill-Coproduct`) of `arXiv:2511.21209`.

## Main definitions

* `Papers.arxiv_2511_21209.SqPFill` (**Definition 4.12**): natural heterogeneous square-filling
  property for a square of types `A : DepPresheaf Γ.timesI2`.
* `Papers.arxiv_2511_21209.SqPFillFamily`: dependent `SqPFill` assumption on a family
  `B : DepPresheaf A.ext` over a square of types `A`.

## Main results

* `Papers.arxiv_2511_21209.sqPFill_of_const_sqFill`, `sqFill_of_sqPFill_const`: `SqPFill` on
  a constant square `A.reindex (CubicalSet.timesI2Fst Γ)` is equivalent to `SqFill A`.
* `Papers.arxiv_2511_21209.sqPFill_sigma` (**Theorem 4.14**, `SqPFill-Sigma`): direct filling
  for `Σ`-types with zero Kan operations.
* `Papers.arxiv_2511_21209.sqPFill_sum` (**Theorem 4.15**, `SqPFill-Coproduct`): `SqPFill` for
  coproducts `A ⊎ B`.
-/

public section

namespace Papers.arxiv_2511_21209

open CategoryTheory Opposite KanType

universe u v w

/-! ### Definition 4.12: Heterogeneous Square-Filling (`SqPFill`) -/

/-- **Definition 4.12** (`SqPFill`, `paper.md` line 539):
A square of types `A : DepPresheaf Γ.timesI2` (`I → I → Type` in context `Γ`) has the
heterogeneous square-filling property `SqPFill A` if every hollow square over `CubicalSet.sqCtx γ`
has a natural filling `FilledSquare A sq`. -/
structure SqPFill {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ.timesI2) :
    Type (max u v) where
  /-- Natural filler of any hollow square in `A` over `CubicalSet.sqCtx γ`. -/
  fill : ∀ {n : ℕ} {γ : Γ.obj (op ⟨n⟩)} (sq : HollowSquare A (CubicalSet.sqCtx γ)),
    FilledSquare A sq
  /-- Naturality of the filler under cube substitutions `σ : m ⟶ n`. -/
  natural : ∀ {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) {γ : Γ.obj (op ⟨n⟩)}
    (sq : HollowSquare A (CubicalSet.sqCtx γ)),
    A.subst (CubeHom.lift2 σ) (fill sq).val ≍
      (fill ((sq.subst σ).castCtx (CubicalSet.map_lift2_sqCtx σ γ))).val

/-- Heterogeneous congruence for `SqPFill.fill`. -/
theorem SqPFill.fill_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ.timesI2}
    (hA : SqPFill A) {n : ℕ} {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂)
    {sq₁ : HollowSquare A (CubicalSet.sqCtx γ₁)} {sq₂ : HollowSquare A (CubicalSet.sqCtx γ₂)}
    (hsq : sq₁ ≍ sq₂) : (hA.fill sq₁).val ≍ (hA.fill sq₂).val := by
  subst hγ; cases hsq; exact HEq.rfl

/-- Dependent heterogeneous square-filling assumption for `B : DepPresheaf A.ext` over a square
of types `A : DepPresheaf Γ.timesI2` (hypotheses of Theorems 4.13 and 4.14): for every square
section `a : A.obj (CubicalSet.sqCtx γ)`, the square `λ i j ↦ B i j (a i j)` satisfies `SqPFill`
naturally in `(γ, a)`. -/
structure SqPFillFamily {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ.timesI2)
    (B : DepPresheaf.{max u v, w} A.ext) : Type (max u v w) where
  /-- Natural filler for `B` over `⟨CubicalSet.sqCtx γ, a⟩`. -/
  fill : ∀ {n : ℕ} {γ : Γ.obj (op ⟨n⟩)} (a : A.obj (CubicalSet.sqCtx γ))
    (sq : HollowSquare B ⟨CubicalSet.sqCtx γ, a⟩), FilledSquare B sq
  /-- Naturality of the family filler under cube substitutions `σ : m ⟶ n`. -/
  natural : ∀ {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) {γ : Γ.obj (op ⟨n⟩)}
    (a : A.obj (CubicalSet.sqCtx γ)) (sq : HollowSquare B ⟨CubicalSet.sqCtx γ, a⟩),
    B.subst (CubeHom.lift2 σ) (fill a sq).val ≍
      (fill (A.castObj (CubicalSet.map_lift2_sqCtx σ γ) (A.subst (CubeHom.lift2 σ) a))
        ((sq.subst σ).castCtx (by
          rw [DepPresheaf.restrict_ext]
          exact Sigma.ext (CubicalSet.map_lift2_sqCtx σ γ) (A.castObj_heq _ _).symm))).val

/-- Heterogeneous congruence for `SqPFillFamily.fill`. -/
theorem SqPFillFamily.fill_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ.timesI2}
    {B : DepPresheaf.{max u v, w} A.ext} (hB : SqPFillFamily A B) {n : ℕ}
    {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂)
    {a₁ : A.obj (CubicalSet.sqCtx γ₁)} {a₂ : A.obj (CubicalSet.sqCtx γ₂)} (ha : a₁ ≍ a₂)
    {sq₁ : HollowSquare B ⟨CubicalSet.sqCtx γ₁, a₁⟩}
    {sq₂ : HollowSquare B ⟨CubicalSet.sqCtx γ₂, a₂⟩} (hsq : sq₁ ≍ sq₂) :
    (hB.fill a₁ sq₁).val ≍ (hB.fill a₂ sq₂).val := by
  subst hγ; cases ha; cases hsq; exact HEq.rfl

/-! ### Comparison Between `SqPFill` on Constant Squares and Homogeneous `SqFill` -/

private theorem reindex_subst_heq {Δ Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ)
    (f : Δ ⟶ Γ) {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n)
    {δ : Δ.obj (op ⟨n⟩)} (a : (A.reindex f).obj δ) :
    (A.reindex f).subst σ a ≍ A.subst σ a :=
  cast_heq _ _

private theorem timesI2Fst_sqCtx {Γ : CubicalSet.{u}} {n : ℕ} (γ : Γ.obj (op ⟨n⟩)) :
    (CubicalSet.timesI2Fst Γ).app (op ⟨n + 2⟩) (CubicalSet.sqCtx γ) =
      CubicalSet.restrict (CubeHom.weaken2 n) γ := rfl

private theorem timesI2Fst_restrict {Γ : CubicalSet.{u}} {m n : ℕ}
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) (δ : Γ.timesI2.obj (op ⟨n⟩)) :
    (CubicalSet.timesI2Fst Γ).app (op ⟨m⟩) (CubicalSet.restrict σ δ) =
      CubicalSet.restrict σ ((CubicalSet.timesI2Fst Γ).app (op ⟨n⟩) δ) :=
  DepPresheaf.natTrans_naturality_apply (CubicalSet.timesI2Fst Γ) σ δ

private theorem timesI2Fst_inst2_sqCtx {Γ : CubicalSet.{u}} {n : ℕ}
    (r s : FreeDeMorgan n) (γ : Γ.obj (op ⟨n⟩)) :
    (CubicalSet.timesI2Fst Γ).app (op ⟨n⟩)
        (CubicalSet.restrict (CubeHom.inst2 r s) (CubicalSet.sqCtx γ)) = γ := by
  rw [timesI2Fst_restrict, timesI2Fst_sqCtx, ← CubicalSet.restrict_comp,
    CubeHom.inst2_comp_weaken2, CubicalSet.restrict_id]

private theorem timesI2Fst_face_sqCtx {Γ : CubicalSet.{u}} {n : ℕ}
    (f : CubeCat.mk (n + 1) ⟶ CubeCat.mk (n + 2))
    (hf : f ≫ CubeHom.weaken2 n = CubeHom.weaken n) (γ : Γ.obj (op ⟨n⟩)) :
    (CubicalSet.timesI2Fst Γ).app (op ⟨n + 1⟩)
        (CubicalSet.restrict f (CubicalSet.sqCtx γ)) =
      CubicalSet.restrict (CubeHom.weaken n) γ := by
  rw [timesI2Fst_restrict, timesI2Fst_sqCtx, ← CubicalSet.restrict_comp, hf]

/-- A constant square `A.reindex (CubicalSet.timesI2Fst Γ)` inherits `SqPFill` from `SqFill A`. -/
def sqPFill_of_const_sqFill {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    (hA : SqFill A) : SqPFill (A.reindex (CubicalSet.timesI2Fst Γ)) where
  fill {n γ} sq :=
    let lu := A.castObj (timesI2Fst_inst2_sqCtx ⊥ ⊥ γ) sq.lu
    let ru := A.castObj (timesI2Fst_inst2_sqCtx ⊤ ⊥ γ) sq.ru
    let ld := A.castObj (timesI2Fst_inst2_sqCtx ⊥ ⊤ γ) sq.ld
    let rd := A.castObj (timesI2Fst_inst2_sqCtx ⊤ ⊤ γ) sq.rd
    let mkEdge : ∀ (f : CubeCat.mk (n + 1) ⟶ CubeCat.mk (n + 2))
        (hf : f ≫ CubeHom.weaken2 n = CubeHom.weaken n)
        {e : A.obj ((CubicalSet.timesI2Fst Γ).app (op ⟨n + 1⟩)
          (CubicalSet.restrict f (CubicalSet.sqCtx γ)))}
        {x y : A.obj γ}
        (h0 : (A.reindex (CubicalSet.timesI2Fst Γ)).subst (CubeHom.inst0 n) e ≍ x)
        (h1 : (A.reindex (CubicalSet.timesI2Fst Γ)).subst (CubeHom.inst1 n) e ≍ y),
        Path A x y := fun f hf {e x y} h0 h1 ↦
      { val := A.castObj (timesI2Fst_face_sqCtx f hf γ) e
        at0 := HEq.trans (A.subst_castObj_heq (CubeHom.inst0 n) _ _)
          (HEq.trans (reindex_subst_heq A (CubicalSet.timesI2Fst Γ) (CubeHom.inst0 n) e).symm h0)
        at1 := HEq.trans (A.subst_castObj_heq (CubeHom.inst1 n) _ _)
          (HEq.trans (reindex_subst_heq A (CubicalSet.timesI2Fst Γ) (CubeHom.inst1 n) e).symm h1) }
    let hsq : HomogHollowSquare A γ :=
      { lu := lu, ru := ru, ld := ld, rd := rd
        l := mkEdge (CubeHom.faceL n) (CubeHom.faceL_comp_weaken2 n)
          (HEq.trans sq.l_at0 (A.castObj_heq _ _).symm)
          (HEq.trans sq.l_at1 (A.castObj_heq _ _).symm)
        r := mkEdge (CubeHom.faceR n) (CubeHom.faceR_comp_weaken2 n)
          (HEq.trans sq.r_at0 (A.castObj_heq _ _).symm)
          (HEq.trans sq.r_at1 (A.castObj_heq _ _).symm)
        u := mkEdge (CubeHom.faceU n) (CubeHom.faceU_comp_weaken2 n)
          (HEq.trans sq.u_at0 (A.castObj_heq _ _).symm)
          (HEq.trans sq.u_at1 (A.castObj_heq _ _).symm)
        d := mkEdge (CubeHom.faceD n) (CubeHom.faceD_comp_weaken2 n)
          (HEq.trans sq.d_at0 (A.castObj_heq _ _).symm)
          (HEq.trans sq.d_at1 (A.castObj_heq _ _).symm) }
    let f := hA.fill hsq
    { val := f.val
      atL := eq_of_heq (HEq.trans (reindex_subst_heq A (CubicalSet.timesI2Fst Γ) _ _)
        (HEq.trans f.atL (A.castObj_heq _ _)))
      atR := eq_of_heq (HEq.trans (reindex_subst_heq A (CubicalSet.timesI2Fst Γ) _ _)
        (HEq.trans f.atR (A.castObj_heq _ _)))
      atU := eq_of_heq (HEq.trans (reindex_subst_heq A (CubicalSet.timesI2Fst Γ) _ _)
        (HEq.trans f.atU (A.castObj_heq _ _)))
      atD := eq_of_heq (HEq.trans (reindex_subst_heq A (CubicalSet.timesI2Fst Γ) _ _)
        (HEq.trans f.atD (A.castObj_heq _ _))) }
  natural {m n} σ {γ} sq := by
    refine HEq.trans (reindex_subst_heq A (CubicalSet.timesI2Fst Γ) (CubeHom.lift2 σ) _) ?_
    refine HEq.trans (hA.natural σ _) (hA.fill_heq rfl ?_)
    have hc : ∀ {r₁ s₁ : FreeDeMorgan n} {r₂ s₂ : FreeDeMorgan m}
        {a : (A.reindex (CubicalSet.timesI2Fst Γ)).obj
          (CubicalSet.restrict (CubeHom.inst2 r₁ s₁) (CubicalSet.sqCtx γ))}
        {a' : (A.reindex (CubicalSet.timesI2Fst Γ)).obj
          (CubicalSet.restrict (CubeHom.inst2 r₂ s₂)
            (CubicalSet.sqCtx (CubicalSet.restrict σ γ)))}
        (ha : (A.reindex (CubicalSet.timesI2Fst Γ)).subst σ a ≍ a'),
        A.subst σ (A.castObj (timesI2Fst_inst2_sqCtx r₁ s₁ γ) a) ≍
          A.castObj (timesI2Fst_inst2_sqCtx r₂ s₂ (CubicalSet.restrict σ γ)) a' := fun ha ↦
      HEq.trans (A.subst_castObj_heq σ _ _)
        (HEq.trans (reindex_subst_heq A (CubicalSet.timesI2Fst Γ) σ _).symm
          (HEq.trans ha (A.castObj_heq _ _).symm))
    have he : ∀ {fn : CubeCat.mk (n + 1) ⟶ CubeCat.mk (n + 2)}
        (hfn : fn ≫ CubeHom.weaken2 n = CubeHom.weaken n)
        {fm : CubeCat.mk (m + 1) ⟶ CubeCat.mk (m + 2)}
        (hfm : fm ≫ CubeHom.weaken2 m = CubeHom.weaken m)
        {e : (A.reindex (CubicalSet.timesI2Fst Γ)).obj
          (CubicalSet.restrict fn (CubicalSet.sqCtx γ))}
        {e' : (A.reindex (CubicalSet.timesI2Fst Γ)).obj
          (CubicalSet.restrict fm (CubicalSet.sqCtx (CubicalSet.restrict σ γ)))}
        (heq : (A.reindex (CubicalSet.timesI2Fst Γ)).subst (CubeHom.lift σ) e ≍ e')
        {x y : A.obj γ} (p : Path A x y)
        (hp : p.val = A.castObj (timesI2Fst_face_sqCtx fn hfn γ) e),
        (p.subst σ).val ≍
          A.castObj (timesI2Fst_face_sqCtx fm hfm (CubicalSet.restrict σ γ)) e' := by
      intro fn hfn fm hfm e e' heq x y p hp
      refine HEq.trans (p.subst_val_heq σ) ?_
      rw [hp]
      exact HEq.trans (A.subst_castObj_heq (CubeHom.lift σ) _ _)
        (HEq.trans (reindex_subst_heq A (CubicalSet.timesI2Fst Γ) (CubeHom.lift σ) _).symm
          (HEq.trans heq (A.castObj_heq _ _).symm))
    refine HomogHollowSquare.heq_of_fields rfl
      (hc (HEq.trans (sq.subst_lu_heq σ).symm (HollowSquare.castCtx_lu_heq _ _).symm))
      (hc (HEq.trans (sq.subst_ru_heq σ).symm (HollowSquare.castCtx_ru_heq _ _).symm))
      (hc (HEq.trans (sq.subst_ld_heq σ).symm (HollowSquare.castCtx_ld_heq _ _).symm))
      (hc (HEq.trans (sq.subst_rd_heq σ).symm (HollowSquare.castCtx_rd_heq _ _).symm))
      (he (CubeHom.faceL_comp_weaken2 n) (CubeHom.faceL_comp_weaken2 m)
        (HEq.trans (sq.subst_l_heq σ).symm (HollowSquare.castCtx_l_heq _ _).symm) _ rfl)
      (he (CubeHom.faceR_comp_weaken2 n) (CubeHom.faceR_comp_weaken2 m)
        (HEq.trans (sq.subst_r_heq σ).symm (HollowSquare.castCtx_r_heq _ _).symm) _ rfl)
      (he (CubeHom.faceU_comp_weaken2 n) (CubeHom.faceU_comp_weaken2 m)
        (HEq.trans (sq.subst_u_heq σ).symm (HollowSquare.castCtx_u_heq _ _).symm) _ rfl)
      (he (CubeHom.faceD_comp_weaken2 n) (CubeHom.faceD_comp_weaken2 m)
        (HEq.trans (sq.subst_d_heq σ).symm (HollowSquare.castCtx_d_heq _ _).symm) _ rfl)

/-- Conversely, `SqPFill` on a constant square `A.reindex (CubicalSet.timesI2Fst Γ)` recovers
homogeneous `SqFill A`. -/
def sqFill_of_sqPFill_const {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    (hA : SqPFill (A.reindex (CubicalSet.timesI2Fst Γ))) : SqFill A where
  fill {n γ} sq :=
    let hsq : HollowSquare (A.reindex (CubicalSet.timesI2Fst Γ)) (CubicalSet.sqCtx γ) :=
      { lu := A.castObj (timesI2Fst_inst2_sqCtx ⊥ ⊥ γ).symm sq.lu
        ru := A.castObj (timesI2Fst_inst2_sqCtx ⊤ ⊥ γ).symm sq.ru
        ld := A.castObj (timesI2Fst_inst2_sqCtx ⊥ ⊤ γ).symm sq.ld
        rd := A.castObj (timesI2Fst_inst2_sqCtx ⊤ ⊤ γ).symm sq.rd
        l := A.castObj (timesI2Fst_face_sqCtx _ (CubeHom.faceL_comp_weaken2 n) γ).symm sq.l.val
        r := A.castObj (timesI2Fst_face_sqCtx _ (CubeHom.faceR_comp_weaken2 n) γ).symm sq.r.val
        u := A.castObj (timesI2Fst_face_sqCtx _ (CubeHom.faceU_comp_weaken2 n) γ).symm sq.u.val
        d := A.castObj (timesI2Fst_face_sqCtx _ (CubeHom.faceD_comp_weaken2 n) γ).symm sq.d.val
        l_at0 := HEq.trans (reindex_subst_heq A (CubicalSet.timesI2Fst Γ) _ _)
          (HEq.trans (A.subst_castObj_heq _ _ _) (HEq.trans sq.l.at0 (A.castObj_heq _ _).symm))
        l_at1 := HEq.trans (reindex_subst_heq A (CubicalSet.timesI2Fst Γ) _ _)
          (HEq.trans (A.subst_castObj_heq _ _ _) (HEq.trans sq.l.at1 (A.castObj_heq _ _).symm))
        r_at0 := HEq.trans (reindex_subst_heq A (CubicalSet.timesI2Fst Γ) _ _)
          (HEq.trans (A.subst_castObj_heq _ _ _) (HEq.trans sq.r.at0 (A.castObj_heq _ _).symm))
        r_at1 := HEq.trans (reindex_subst_heq A (CubicalSet.timesI2Fst Γ) _ _)
          (HEq.trans (A.subst_castObj_heq _ _ _) (HEq.trans sq.r.at1 (A.castObj_heq _ _).symm))
        u_at0 := HEq.trans (reindex_subst_heq A (CubicalSet.timesI2Fst Γ) _ _)
          (HEq.trans (A.subst_castObj_heq _ _ _) (HEq.trans sq.u.at0 (A.castObj_heq _ _).symm))
        u_at1 := HEq.trans (reindex_subst_heq A (CubicalSet.timesI2Fst Γ) _ _)
          (HEq.trans (A.subst_castObj_heq _ _ _) (HEq.trans sq.u.at1 (A.castObj_heq _ _).symm))
        d_at0 := HEq.trans (reindex_subst_heq A (CubicalSet.timesI2Fst Γ) _ _)
          (HEq.trans (A.subst_castObj_heq _ _ _) (HEq.trans sq.d.at0 (A.castObj_heq _ _).symm))
        d_at1 := HEq.trans (reindex_subst_heq A (CubicalSet.timesI2Fst Γ) _ _)
          (HEq.trans (A.subst_castObj_heq _ _ _) (HEq.trans sq.d.at1 (A.castObj_heq _ _).symm)) }
    let f := hA.fill hsq
    { val := f.val
      atL := HEq.trans (reindex_subst_heq A (CubicalSet.timesI2Fst Γ) _ _).symm
        (HEq.trans (heq_of_eq f.atL) (A.castObj_heq _ _))
      atR := HEq.trans (reindex_subst_heq A (CubicalSet.timesI2Fst Γ) _ _).symm
        (HEq.trans (heq_of_eq f.atR) (A.castObj_heq _ _))
      atU := HEq.trans (reindex_subst_heq A (CubicalSet.timesI2Fst Γ) _ _).symm
        (HEq.trans (heq_of_eq f.atU) (A.castObj_heq _ _))
      atD := HEq.trans (reindex_subst_heq A (CubicalSet.timesI2Fst Γ) _ _).symm
        (HEq.trans (heq_of_eq f.atD) (A.castObj_heq _ _)) }
  natural {m n} σ {γ} sq := by
    refine HEq.trans (reindex_subst_heq A (CubicalSet.timesI2Fst Γ) (CubeHom.lift2 σ) _).symm ?_
    refine HEq.trans (hA.natural σ _) (hA.fill_heq rfl ?_)
    refine HollowSquare.heq_of_fields rfl
      (HEq.trans (HollowSquare.castCtx_lu_heq _ _) (HEq.trans (HollowSquare.subst_lu_heq σ _)
        (HEq.trans (reindex_subst_heq A (CubicalSet.timesI2Fst Γ) _ _)
          (HEq.trans (A.subst_castObj_heq σ _ _) (A.castObj_heq _ _).symm))))
      (HEq.trans (HollowSquare.castCtx_ru_heq _ _) (HEq.trans (HollowSquare.subst_ru_heq σ _)
        (HEq.trans (reindex_subst_heq A (CubicalSet.timesI2Fst Γ) _ _)
          (HEq.trans (A.subst_castObj_heq σ _ _) (A.castObj_heq _ _).symm))))
      (HEq.trans (HollowSquare.castCtx_ld_heq _ _) (HEq.trans (HollowSquare.subst_ld_heq σ _)
        (HEq.trans (reindex_subst_heq A (CubicalSet.timesI2Fst Γ) _ _)
          (HEq.trans (A.subst_castObj_heq σ _ _) (A.castObj_heq _ _).symm))))
      (HEq.trans (HollowSquare.castCtx_rd_heq _ _) (HEq.trans (HollowSquare.subst_rd_heq σ _)
        (HEq.trans (reindex_subst_heq A (CubicalSet.timesI2Fst Γ) _ _)
          (HEq.trans (A.subst_castObj_heq σ _ _) (A.castObj_heq _ _).symm))))
      (HEq.trans (HollowSquare.castCtx_l_heq _ _) (HEq.trans (HollowSquare.subst_l_heq σ _)
        (HEq.trans (reindex_subst_heq A (CubicalSet.timesI2Fst Γ) _ _)
          (HEq.trans (A.subst_castObj_heq (CubeHom.lift σ) _ _)
            (HEq.trans (sq.l.subst_val_heq σ).symm (A.castObj_heq _ _).symm)))))
      (HEq.trans (HollowSquare.castCtx_r_heq _ _) (HEq.trans (HollowSquare.subst_r_heq σ _)
        (HEq.trans (reindex_subst_heq A (CubicalSet.timesI2Fst Γ) _ _)
          (HEq.trans (A.subst_castObj_heq (CubeHom.lift σ) _ _)
            (HEq.trans (sq.r.subst_val_heq σ).symm (A.castObj_heq _ _).symm)))))
      (HEq.trans (HollowSquare.castCtx_u_heq _ _) (HEq.trans (HollowSquare.subst_u_heq σ _)
        (HEq.trans (reindex_subst_heq A (CubicalSet.timesI2Fst Γ) _ _)
          (HEq.trans (A.subst_castObj_heq (CubeHom.lift σ) _ _)
            (HEq.trans (sq.u.subst_val_heq σ).symm (A.castObj_heq _ _).symm)))))
      (HEq.trans (HollowSquare.castCtx_d_heq _ _) (HEq.trans (HollowSquare.subst_d_heq σ _)
        (HEq.trans (reindex_subst_heq A (CubicalSet.timesI2Fst Γ) _ _)
          (HEq.trans (A.subst_castObj_heq (CubeHom.lift σ) _ _)
            (HEq.trans (sq.d.subst_val_heq σ).symm (A.castObj_heq _ _).symm)))))

/-! ### Theorem 4.14: `SqPFill` for Sigma Types (`SqPFill-Sigma`, 0 Kan Operations) -/

private theorem sigma_fst_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{max u v, w} A.ext} {n : ℕ} {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂)
    {p₁ : (sigmaDep A B).obj γ₁} {p₂ : (sigmaDep A B).obj γ₂} (hp : p₁ ≍ p₂) :
    p₁.1 ≍ p₂.1 := by
  subst hγ; cases hp; exact HEq.rfl

private theorem sigma_snd_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{max u v, w} A.ext} {n : ℕ} {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂)
    {p₁ : (sigmaDep A B).obj γ₁} {p₂ : (sigmaDep A B).obj γ₂} (hp : p₁ ≍ p₂) :
    p₁.2 ≍ p₂.2 := by
  subst hγ; cases hp; exact HEq.rfl

private theorem sigma_mk_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{max u v, w} A.ext} {n : ℕ} {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂)
    {a₁ : A.obj γ₁} {a₂ : A.obj γ₂} (ha : a₁ ≍ a₂)
    {b₁ : B.obj ⟨γ₁, a₁⟩} {b₂ : B.obj ⟨γ₂, a₂⟩} (hb : b₁ ≍ b₂) :
    (⟨a₁, b₁⟩ : (sigmaDep A B).obj γ₁) ≍ (⟨a₂, b₂⟩ : (sigmaDep A B).obj γ₂) := by
  subst hγ; cases ha; cases hb; exact HEq.rfl

private def sigmaHollowFst {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{max u v, w} A.ext} {n : ℕ} {γ : Γ.obj (op ⟨n + 2⟩)}
    (sq : HollowSquare (sigmaDep A B) γ) : HollowSquare A γ where
  lu := sq.lu.1
  ru := sq.ru.1
  ld := sq.ld.1
  rd := sq.rd.1
  l := sq.l.1
  r := sq.r.1
  u := sq.u.1
  d := sq.d.1
  l_at0 := sigma_fst_heq (by rw [← CubicalSet.restrict_comp, CubeHom.inst0_comp_faceL]) sq.l_at0
  l_at1 := sigma_fst_heq (by rw [← CubicalSet.restrict_comp, CubeHom.inst1_comp_faceL]) sq.l_at1
  r_at0 := sigma_fst_heq (by rw [← CubicalSet.restrict_comp, CubeHom.inst0_comp_faceR]) sq.r_at0
  r_at1 := sigma_fst_heq (by rw [← CubicalSet.restrict_comp, CubeHom.inst1_comp_faceR]) sq.r_at1
  u_at0 := sigma_fst_heq (by rw [← CubicalSet.restrict_comp, CubeHom.inst0_comp_faceU]) sq.u_at0
  u_at1 := sigma_fst_heq (by rw [← CubicalSet.restrict_comp, CubeHom.inst1_comp_faceU]) sq.u_at1
  d_at0 := sigma_fst_heq (by rw [← CubicalSet.restrict_comp, CubeHom.inst0_comp_faceD]) sq.d_at0
  d_at1 := sigma_fst_heq (by rw [← CubicalSet.restrict_comp, CubeHom.inst1_comp_faceD]) sq.d_at1

private def sigmaHollowSnd {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{max u v, w} A.ext} {n : ℕ} {γ : Γ.obj (op ⟨n + 2⟩)}
    (sq : HollowSquare (sigmaDep A B) γ) (fA : FilledSquare A (sigmaHollowFst sq)) :
    HollowSquare B ⟨γ, fA.val⟩ :=
  have hlu : A.subst (CubeHom.inst2 ⊥ ⊥) fA.val = sq.lu.1 := eq_of_heq (by
    refine HEq.trans (A.subst_heq (CubeHom.inst0_comp_faceL n).symm rfl HEq.rfl) ?_
    refine HEq.trans (A.subst_comp (CubeHom.inst0 n) (CubeHom.faceL n) fA.val) ?_
    rw [fA.atL]
    exact (sigmaHollowFst sq).l_at0)
  have hru : A.subst (CubeHom.inst2 ⊤ ⊥) fA.val = sq.ru.1 := eq_of_heq (by
    refine HEq.trans (A.subst_heq (CubeHom.inst0_comp_faceR n).symm rfl HEq.rfl) ?_
    refine HEq.trans (A.subst_comp (CubeHom.inst0 n) (CubeHom.faceR n) fA.val) ?_
    rw [fA.atR]
    exact (sigmaHollowFst sq).r_at0)
  have hld : A.subst (CubeHom.inst2 ⊥ ⊤) fA.val = sq.ld.1 := eq_of_heq (by
    refine HEq.trans (A.subst_heq (CubeHom.inst1_comp_faceL n).symm rfl HEq.rfl) ?_
    refine HEq.trans (A.subst_comp (CubeHom.inst1 n) (CubeHom.faceL n) fA.val) ?_
    rw [fA.atL]
    exact (sigmaHollowFst sq).l_at1)
  have hrd : A.subst (CubeHom.inst2 ⊤ ⊤) fA.val = sq.rd.1 := eq_of_heq (by
    refine HEq.trans (A.subst_heq (CubeHom.inst1_comp_faceR n).symm rfl HEq.rfl) ?_
    refine HEq.trans (A.subst_comp (CubeHom.inst1 n) (CubeHom.faceR n) fA.val) ?_
    rw [fA.atR]
    exact (sigmaHollowFst sq).r_at1)
  { lu := B.castObj (by rw [DepPresheaf.restrict_ext, hlu]) sq.lu.2
    ru := B.castObj (by rw [DepPresheaf.restrict_ext, hru]) sq.ru.2
    ld := B.castObj (by rw [DepPresheaf.restrict_ext, hld]) sq.ld.2
    rd := B.castObj (by rw [DepPresheaf.restrict_ext, hrd]) sq.rd.2
    l := B.castObj (by rw [DepPresheaf.restrict_ext, fA.atL]; rfl) sq.l.2
    r := B.castObj (by rw [DepPresheaf.restrict_ext, fA.atR]; rfl) sq.r.2
    u := B.castObj (by rw [DepPresheaf.restrict_ext, fA.atU]; rfl) sq.u.2
    d := B.castObj (by rw [DepPresheaf.restrict_ext, fA.atD]; rfl) sq.d.2
    l_at0 := HEq.trans (B.subst_castObj_heq (CubeHom.inst0 n) _ _)
      (HEq.trans (sigma_snd_heq (by rw [← CubicalSet.restrict_comp, CubeHom.inst0_comp_faceL])
        sq.l_at0) (B.castObj_heq _ _).symm)
    l_at1 := HEq.trans (B.subst_castObj_heq (CubeHom.inst1 n) _ _)
      (HEq.trans (sigma_snd_heq (by rw [← CubicalSet.restrict_comp, CubeHom.inst1_comp_faceL])
        sq.l_at1) (B.castObj_heq _ _).symm)
    r_at0 := HEq.trans (B.subst_castObj_heq (CubeHom.inst0 n) _ _)
      (HEq.trans (sigma_snd_heq (by rw [← CubicalSet.restrict_comp, CubeHom.inst0_comp_faceR])
        sq.r_at0) (B.castObj_heq _ _).symm)
    r_at1 := HEq.trans (B.subst_castObj_heq (CubeHom.inst1 n) _ _)
      (HEq.trans (sigma_snd_heq (by rw [← CubicalSet.restrict_comp, CubeHom.inst1_comp_faceR])
        sq.r_at1) (B.castObj_heq _ _).symm)
    u_at0 := HEq.trans (B.subst_castObj_heq (CubeHom.inst0 n) _ _)
      (HEq.trans (sigma_snd_heq (by rw [← CubicalSet.restrict_comp, CubeHom.inst0_comp_faceU])
        sq.u_at0) (B.castObj_heq _ _).symm)
    u_at1 := HEq.trans (B.subst_castObj_heq (CubeHom.inst1 n) _ _)
      (HEq.trans (sigma_snd_heq (by rw [← CubicalSet.restrict_comp, CubeHom.inst1_comp_faceU])
        sq.u_at1) (B.castObj_heq _ _).symm)
    d_at0 := HEq.trans (B.subst_castObj_heq (CubeHom.inst0 n) _ _)
      (HEq.trans (sigma_snd_heq (by rw [← CubicalSet.restrict_comp, CubeHom.inst0_comp_faceD])
        sq.d_at0) (B.castObj_heq _ _).symm)
    d_at1 := HEq.trans (B.subst_castObj_heq (CubeHom.inst1 n) _ _)
      (HEq.trans (sigma_snd_heq (by rw [← CubicalSet.restrict_comp, CubeHom.inst1_comp_faceD])
        sq.d_at1) (B.castObj_heq _ _).symm) }

/-- **Theorem 4.14** (`SqPFill-Sigma`, `paper.md` line 600):
If a square of types `A` satisfies `SqPFill` and a dependent family `B` over `A` satisfies
`SqPFillFamily`, then the dependent pair square `Σ A B` satisfies `SqPFill` directly with zero
Kan operations. -/
def sqPFill_sigma {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ.timesI2)
    (B : DepPresheaf.{max u v, w} A.ext) (hA : SqPFill A) (hB : SqPFillFamily A B) :
    SqPFill (sigmaDep A B) where
  fill {n γ} sq :=
    let fA := hA.fill (sigmaHollowFst sq)
    let fB := hB.fill fA.val (sigmaHollowSnd sq fA)
    { val := ⟨fA.val, fB.val⟩
      atL := Sigma.ext fA.atL (HEq.trans (heq_of_eq fB.atL) (B.castObj_heq _ _))
      atR := Sigma.ext fA.atR (HEq.trans (heq_of_eq fB.atR) (B.castObj_heq _ _))
      atU := Sigma.ext fA.atU (HEq.trans (heq_of_eq fB.atU) (B.castObj_heq _ _))
      atD := Sigma.ext fA.atD (HEq.trans (heq_of_eq fB.atD) (B.castObj_heq _ _)) }
  natural {m n} σ {γ} sq := by
    let sq' := (sq.subst σ).castCtx (CubicalSet.map_lift2_sqCtx σ γ)
    have hctx_c : ∀ (r s : FreeDeMorgan n),
        CubicalSet.restrict σ (CubicalSet.restrict (CubeHom.inst2 r s) (CubicalSet.sqCtx γ)) =
          CubicalSet.restrict (CubeHom.inst2 (CubeHom.eval σ r) (CubeHom.eval σ s))
            (CubicalSet.sqCtx (CubicalSet.restrict σ γ)) := fun r s ↦ by
      rw [← CubicalSet.restrict_comp, CubeHom.comp_inst2, ← CubeHom.inst2_comp_lift2,
        CubicalSet.restrict_comp, CubicalSet.map_lift2_sqCtx]
    have hctx_lu := hctx_c ⊥ ⊥
    rw [CubeHom.eval_bot] at hctx_lu
    have hctx_ru := hctx_c ⊤ ⊥
    rw [CubeHom.eval_top, CubeHom.eval_bot] at hctx_ru
    have hctx_ld := hctx_c ⊥ ⊤
    rw [CubeHom.eval_bot, CubeHom.eval_top] at hctx_ld
    have hctx_rd := hctx_c ⊤ ⊤
    rw [CubeHom.eval_top] at hctx_rd
    have hsqA : ((sigmaHollowFst sq).subst σ).castCtx (CubicalSet.map_lift2_sqCtx σ γ) ≍
        sigmaHollowFst sq' :=
      HollowSquare.heq_of_fields rfl
        (HEq.trans (HollowSquare.castCtx_lu_heq _ _) (HEq.trans (HollowSquare.subst_lu_heq σ _)
          (sigma_fst_heq hctx_lu
            (HEq.trans (sq.subst_lu_heq σ).symm (HollowSquare.castCtx_lu_heq _ _).symm))))
        (HEq.trans (HollowSquare.castCtx_ru_heq _ _) (HEq.trans (HollowSquare.subst_ru_heq σ _)
          (sigma_fst_heq hctx_ru
            (HEq.trans (sq.subst_ru_heq σ).symm (HollowSquare.castCtx_ru_heq _ _).symm))))
        (HEq.trans (HollowSquare.castCtx_ld_heq _ _) (HEq.trans (HollowSquare.subst_ld_heq σ _)
          (sigma_fst_heq hctx_ld
            (HEq.trans (sq.subst_ld_heq σ).symm (HollowSquare.castCtx_ld_heq _ _).symm))))
        (HEq.trans (HollowSquare.castCtx_rd_heq _ _) (HEq.trans (HollowSquare.subst_rd_heq σ _)
          (sigma_fst_heq hctx_rd
            (HEq.trans (sq.subst_rd_heq σ).symm (HollowSquare.castCtx_rd_heq _ _).symm))))
        (HEq.trans (HollowSquare.castCtx_l_heq _ _) (HEq.trans (HollowSquare.subst_l_heq σ _)
          (sigma_fst_heq (by
            rw [← CubicalSet.restrict_comp, ← CubeHom.faceL_comp_lift2,
              CubicalSet.restrict_comp, CubicalSet.map_lift2_sqCtx])
            (HEq.trans (sq.subst_l_heq σ).symm (HollowSquare.castCtx_l_heq _ _).symm))))
        (HEq.trans (HollowSquare.castCtx_r_heq _ _) (HEq.trans (HollowSquare.subst_r_heq σ _)
          (sigma_fst_heq (by
            rw [← CubicalSet.restrict_comp, ← CubeHom.faceR_comp_lift2,
              CubicalSet.restrict_comp, CubicalSet.map_lift2_sqCtx])
            (HEq.trans (sq.subst_r_heq σ).symm (HollowSquare.castCtx_r_heq _ _).symm))))
        (HEq.trans (HollowSquare.castCtx_u_heq _ _) (HEq.trans (HollowSquare.subst_u_heq σ _)
          (sigma_fst_heq (by
            rw [← CubicalSet.restrict_comp, ← CubeHom.faceU_comp_lift2,
              CubicalSet.restrict_comp, CubicalSet.map_lift2_sqCtx])
            (HEq.trans (sq.subst_u_heq σ).symm (HollowSquare.castCtx_u_heq _ _).symm))))
        (HEq.trans (HollowSquare.castCtx_d_heq _ _) (HEq.trans (HollowSquare.subst_d_heq σ _)
          (sigma_fst_heq (by
            rw [← CubicalSet.restrict_comp, ← CubeHom.faceD_comp_lift2,
              CubicalSet.restrict_comp, CubicalSet.map_lift2_sqCtx])
            (HEq.trans (sq.subst_d_heq σ).symm (HollowSquare.castCtx_d_heq _ _).symm))))
    have hfA : A.subst (CubeHom.lift2 σ) (hA.fill (sigmaHollowFst sq)).val ≍
        (hA.fill (sigmaHollowFst sq')).val :=
      HEq.trans (hA.natural σ (sigmaHollowFst sq)) (hA.fill_heq rfl hsqA)
    refine sigma_mk_heq (CubicalSet.map_lift2_sqCtx σ γ) hfA ?_
    refine HEq.trans (hB.natural σ (hA.fill (sigmaHollowFst sq)).val
      (sigmaHollowSnd sq (hA.fill (sigmaHollowFst sq)))) ?_
    refine hB.fill_heq rfl (HEq.trans (A.castObj_heq _ _) hfA) ?_
    have hsig : (⟨CubicalSet.sqCtx (CubicalSet.restrict σ γ),
        A.castObj (CubicalSet.map_lift2_sqCtx σ γ)
          (A.subst (CubeHom.lift2 σ) (hA.fill (sigmaHollowFst sq)).val)⟩ :
          A.ext.obj (op ⟨m + 2⟩)) =
        ⟨CubicalSet.sqCtx (CubicalSet.restrict σ γ), (hA.fill (sigmaHollowFst sq')).val⟩ :=
      Sigma.ext rfl (HEq.trans (A.castObj_heq _ _) hfA)
    refine HollowSquare.heq_of_fields hsig
      (HEq.trans (HollowSquare.castCtx_lu_heq _ _) (HEq.trans (HollowSquare.subst_lu_heq σ _)
        (HEq.trans (B.subst_castObj_heq σ _ _) (HEq.trans (sigma_snd_heq hctx_lu
          (HEq.trans (sq.subst_lu_heq σ).symm (HollowSquare.castCtx_lu_heq _ _).symm))
          (B.castObj_heq _ _).symm))))
      (HEq.trans (HollowSquare.castCtx_ru_heq _ _) (HEq.trans (HollowSquare.subst_ru_heq σ _)
        (HEq.trans (B.subst_castObj_heq σ _ _) (HEq.trans (sigma_snd_heq hctx_ru
          (HEq.trans (sq.subst_ru_heq σ).symm (HollowSquare.castCtx_ru_heq _ _).symm))
          (B.castObj_heq _ _).symm))))
      (HEq.trans (HollowSquare.castCtx_ld_heq _ _) (HEq.trans (HollowSquare.subst_ld_heq σ _)
        (HEq.trans (B.subst_castObj_heq σ _ _) (HEq.trans (sigma_snd_heq hctx_ld
          (HEq.trans (sq.subst_ld_heq σ).symm (HollowSquare.castCtx_ld_heq _ _).symm))
          (B.castObj_heq _ _).symm))))
      (HEq.trans (HollowSquare.castCtx_rd_heq _ _) (HEq.trans (HollowSquare.subst_rd_heq σ _)
        (HEq.trans (B.subst_castObj_heq σ _ _) (HEq.trans (sigma_snd_heq hctx_rd
          (HEq.trans (sq.subst_rd_heq σ).symm (HollowSquare.castCtx_rd_heq _ _).symm))
          (B.castObj_heq _ _).symm))))
      (HEq.trans (HollowSquare.castCtx_l_heq _ _) (HEq.trans (HollowSquare.subst_l_heq σ _)
        (HEq.trans (B.subst_castObj_heq (CubeHom.lift σ) _ _) (HEq.trans (sigma_snd_heq (by
          rw [← CubicalSet.restrict_comp, ← CubeHom.faceL_comp_lift2,
            CubicalSet.restrict_comp, CubicalSet.map_lift2_sqCtx])
          (HEq.trans (sq.subst_l_heq σ).symm (HollowSquare.castCtx_l_heq _ _).symm))
          (B.castObj_heq _ _).symm))))
      (HEq.trans (HollowSquare.castCtx_r_heq _ _) (HEq.trans (HollowSquare.subst_r_heq σ _)
        (HEq.trans (B.subst_castObj_heq (CubeHom.lift σ) _ _) (HEq.trans (sigma_snd_heq (by
          rw [← CubicalSet.restrict_comp, ← CubeHom.faceR_comp_lift2,
            CubicalSet.restrict_comp, CubicalSet.map_lift2_sqCtx])
          (HEq.trans (sq.subst_r_heq σ).symm (HollowSquare.castCtx_r_heq _ _).symm))
          (B.castObj_heq _ _).symm))))
      (HEq.trans (HollowSquare.castCtx_u_heq _ _) (HEq.trans (HollowSquare.subst_u_heq σ _)
        (HEq.trans (B.subst_castObj_heq (CubeHom.lift σ) _ _) (HEq.trans (sigma_snd_heq (by
          rw [← CubicalSet.restrict_comp, ← CubeHom.faceU_comp_lift2,
            CubicalSet.restrict_comp, CubicalSet.map_lift2_sqCtx])
          (HEq.trans (sq.subst_u_heq σ).symm (HollowSquare.castCtx_u_heq _ _).symm))
          (B.castObj_heq _ _).symm))))
      (HEq.trans (HollowSquare.castCtx_d_heq _ _) (HEq.trans (HollowSquare.subst_d_heq σ _)
        (HEq.trans (B.subst_castObj_heq (CubeHom.lift σ) _ _) (HEq.trans (sigma_snd_heq (by
          rw [← CubicalSet.restrict_comp, ← CubeHom.faceD_comp_lift2,
            CubicalSet.restrict_comp, CubicalSet.map_lift2_sqCtx])
          (HEq.trans (sq.subst_d_heq σ).symm (HollowSquare.castCtx_d_heq _ _).symm))
          (B.castObj_heq _ _).symm))))

/-! ### Theorem 4.15: `SqPFill` for Coproduct Types (`SqPFill-Coproduct`) -/

private theorem sum_inl_ne_inr_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {n : ℕ} {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂)
    {a : A.obj γ₁} {b : B.obj γ₂}
    (h : (Sum.inl a : (sumDep A B).obj γ₁) ≍ (Sum.inr b : (sumDep A B).obj γ₂)) : False := by
  subst hγ; cases eq_of_heq h

private theorem sum_inl_inj_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {n : ℕ} {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂)
    {a₁ : A.obj γ₁} {a₂ : A.obj γ₂}
    (h : (Sum.inl a₁ : (sumDep A B).obj γ₁) ≍ (Sum.inl a₂ : (sumDep A B).obj γ₂)) : a₁ ≍ a₂ := by
  subst hγ; cases eq_of_heq h; exact HEq.rfl

private theorem sum_inr_inj_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {n : ℕ} {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂)
    {b₁ : B.obj γ₁} {b₂ : B.obj γ₂}
    (h : (Sum.inr b₁ : (sumDep A B).obj γ₁) ≍ (Sum.inr b₂ : (sumDep A B).obj γ₂)) : b₁ ≍ b₂ := by
  subst hγ; cases eq_of_heq h; exact HEq.rfl

private theorem sum_inl_congr_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {n : ℕ} {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂)
    {a₁ : A.obj γ₁} {a₂ : A.obj γ₂} (ha : a₁ ≍ a₂) :
    (Sum.inl a₁ : (sumDep A B).obj γ₁) ≍ (Sum.inl a₂ : (sumDep A B).obj γ₂) := by
  subst hγ; cases ha; exact HEq.rfl

private theorem sum_inr_congr_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {n : ℕ} {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂)
    {b₁ : B.obj γ₁} {b₂ : B.obj γ₂} (hb : b₁ ≍ b₂) :
    (Sum.inr b₁ : (sumDep A B).obj γ₁) ≍ (Sum.inr b₂ : (sumDep A B).obj γ₂) := by
  subst hγ; cases hb; exact HEq.rfl

private theorem sum_subst_inl_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n)
    {γ : Γ.obj (op ⟨n⟩)} {x : (sumDep A B).obj γ} {a : A.obj γ} (h : x = Sum.inl a) :
    (Sum.inl (A.subst σ a) : (sumDep A B).obj (CubicalSet.restrict σ γ)) ≍
      (sumDep A B).subst σ x := by
  subst h; exact HEq.rfl

private theorem sum_subst_inr_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n)
    {γ : Γ.obj (op ⟨n⟩)} {x : (sumDep A B).obj γ} {b : B.obj γ} (h : x = Sum.inr b) :
    (Sum.inr (B.subst σ b) : (sumDep A B).obj (CubicalSet.restrict σ γ)) ≍
      (sumDep A B).subst σ x := by
  subst h; exact HEq.rfl

/-- Extract the `A`-valued hollow square from a `HollowSquare (sumDep A B) γ` whose `lu` corner
lies in the left summand. -/
private def sumHollowInl {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {n : ℕ} {γ : Γ.obj (op ⟨n + 2⟩)}
    (sq : HollowSquare (sumDep A B) γ) {luA : A.obj (CubicalSet.restrict (CubeHom.inst2 ⊥ ⊥) γ)}
    (hlu : sq.lu = Sum.inl luA) :
    { sqA : HollowSquare A γ //
      sq.lu = Sum.inl sqA.lu ∧ sq.ru = Sum.inl sqA.ru ∧
      sq.ld = Sum.inl sqA.ld ∧ sq.rd = Sum.inl sqA.rd ∧
      sq.l = Sum.inl sqA.l ∧ sq.r = Sum.inl sqA.r ∧
      sq.u = Sum.inl sqA.u ∧ sq.d = Sum.inl sqA.d } :=
  let hL : { x : A.obj _ // sq.l = Sum.inl x } :=
    match h : sq.l with
    | Sum.inl x => ⟨x, rfl⟩
    | Sum.inr _ => False.elim (sum_inl_ne_inr_heq (by
        rw [← CubicalSet.restrict_comp, CubeHom.inst0_comp_faceL])
        (HEq.trans (heq_of_eq hlu).symm
          (HEq.trans sq.l_at0.symm (sum_subst_inr_heq (CubeHom.inst0 n) h).symm)))
  let hU : { x : A.obj _ // sq.u = Sum.inl x } :=
    match h : sq.u with
    | Sum.inl x => ⟨x, rfl⟩
    | Sum.inr _ => False.elim (sum_inl_ne_inr_heq (by
        rw [← CubicalSet.restrict_comp, CubeHom.inst0_comp_faceU])
        (HEq.trans (heq_of_eq hlu).symm
          (HEq.trans sq.u_at0.symm (sum_subst_inr_heq (CubeHom.inst0 n) h).symm)))
  let hld : { x : A.obj _ // sq.ld = Sum.inl x } :=
    match h : sq.ld with
    | Sum.inl x => ⟨x, rfl⟩
    | Sum.inr _ => False.elim (sum_inl_ne_inr_heq (by
        rw [← CubicalSet.restrict_comp, CubeHom.inst1_comp_faceL])
        (HEq.trans (sum_subst_inl_heq (CubeHom.inst1 n) hL.2)
          (HEq.trans sq.l_at1 (heq_of_eq h))))
  let hru : { x : A.obj _ // sq.ru = Sum.inl x } :=
    match h : sq.ru with
    | Sum.inl x => ⟨x, rfl⟩
    | Sum.inr _ => False.elim (sum_inl_ne_inr_heq (by
        rw [← CubicalSet.restrict_comp, CubeHom.inst1_comp_faceU])
        (HEq.trans (sum_subst_inl_heq (CubeHom.inst1 n) hU.2)
          (HEq.trans sq.u_at1 (heq_of_eq h))))
  let hR : { x : A.obj _ // sq.r = Sum.inl x } :=
    match h : sq.r with
    | Sum.inl x => ⟨x, rfl⟩
    | Sum.inr _ => False.elim (sum_inl_ne_inr_heq (by
        rw [← CubicalSet.restrict_comp, CubeHom.inst0_comp_faceR])
        (HEq.trans (heq_of_eq hru.2).symm
          (HEq.trans sq.r_at0.symm (sum_subst_inr_heq (CubeHom.inst0 n) h).symm)))
  let hD : { x : A.obj _ // sq.d = Sum.inl x } :=
    match h : sq.d with
    | Sum.inl x => ⟨x, rfl⟩
    | Sum.inr _ => False.elim (sum_inl_ne_inr_heq (by
        rw [← CubicalSet.restrict_comp, CubeHom.inst0_comp_faceD])
        (HEq.trans (heq_of_eq hld.2).symm
          (HEq.trans sq.d_at0.symm (sum_subst_inr_heq (CubeHom.inst0 n) h).symm)))
  let hrd : { x : A.obj _ // sq.rd = Sum.inl x } :=
    match h : sq.rd with
    | Sum.inl x => ⟨x, rfl⟩
    | Sum.inr _ => False.elim (sum_inl_ne_inr_heq (by
        rw [← CubicalSet.restrict_comp, CubeHom.inst1_comp_faceR])
        (HEq.trans (sum_subst_inl_heq (CubeHom.inst1 n) hR.2)
          (HEq.trans sq.r_at1 (heq_of_eq h))))
  ⟨{ lu := luA, ru := hru.1, ld := hld.1, rd := hrd.1
     l := hL.1, r := hR.1, u := hU.1, d := hD.1
     l_at0 := sum_inl_inj_heq (by rw [← CubicalSet.restrict_comp, CubeHom.inst0_comp_faceL])
       (HEq.trans (sum_subst_inl_heq (CubeHom.inst0 n) hL.2) (HEq.trans sq.l_at0 (heq_of_eq hlu)))
     l_at1 := sum_inl_inj_heq (by rw [← CubicalSet.restrict_comp, CubeHom.inst1_comp_faceL])
       (HEq.trans (sum_subst_inl_heq (CubeHom.inst1 n) hL.2) (HEq.trans sq.l_at1 (heq_of_eq hld.2)))
     r_at0 := sum_inl_inj_heq (by rw [← CubicalSet.restrict_comp, CubeHom.inst0_comp_faceR])
       (HEq.trans (sum_subst_inl_heq (CubeHom.inst0 n) hR.2) (HEq.trans sq.r_at0 (heq_of_eq hru.2)))
     r_at1 := sum_inl_inj_heq (by rw [← CubicalSet.restrict_comp, CubeHom.inst1_comp_faceR])
       (HEq.trans (sum_subst_inl_heq (CubeHom.inst1 n) hR.2) (HEq.trans sq.r_at1 (heq_of_eq hrd.2)))
     u_at0 := sum_inl_inj_heq (by rw [← CubicalSet.restrict_comp, CubeHom.inst0_comp_faceU])
       (HEq.trans (sum_subst_inl_heq (CubeHom.inst0 n) hU.2) (HEq.trans sq.u_at0 (heq_of_eq hlu)))
     u_at1 := sum_inl_inj_heq (by rw [← CubicalSet.restrict_comp, CubeHom.inst1_comp_faceU])
       (HEq.trans (sum_subst_inl_heq (CubeHom.inst1 n) hU.2) (HEq.trans sq.u_at1 (heq_of_eq hru.2)))
     d_at0 := sum_inl_inj_heq (by rw [← CubicalSet.restrict_comp, CubeHom.inst0_comp_faceD])
       (HEq.trans (sum_subst_inl_heq (CubeHom.inst0 n) hD.2) (HEq.trans sq.d_at0 (heq_of_eq hld.2)))
     d_at1 := sum_inl_inj_heq (by rw [← CubicalSet.restrict_comp, CubeHom.inst1_comp_faceD])
       (HEq.trans (sum_subst_inl_heq (CubeHom.inst1 n) hD.2)
         (HEq.trans sq.d_at1 (heq_of_eq hrd.2))) },
   ⟨hlu, hru.2, hld.2, hrd.2, hL.2, hR.2, hU.2, hD.2⟩⟩

/-- Extract the `B`-valued hollow square from a `HollowSquare (sumDep A B) γ` whose `lu` corner
lies in the right summand. -/
private def sumHollowInr {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {n : ℕ} {γ : Γ.obj (op ⟨n + 2⟩)}
    (sq : HollowSquare (sumDep A B) γ) {luB : B.obj (CubicalSet.restrict (CubeHom.inst2 ⊥ ⊥) γ)}
    (hlu : sq.lu = Sum.inr luB) :
    { sqB : HollowSquare B γ //
      sq.lu = Sum.inr sqB.lu ∧ sq.ru = Sum.inr sqB.ru ∧
      sq.ld = Sum.inr sqB.ld ∧ sq.rd = Sum.inr sqB.rd ∧
      sq.l = Sum.inr sqB.l ∧ sq.r = Sum.inr sqB.r ∧
      sq.u = Sum.inr sqB.u ∧ sq.d = Sum.inr sqB.d } :=
  let hL : { x : B.obj _ // sq.l = Sum.inr x } :=
    match h : sq.l with
    | Sum.inr x => ⟨x, rfl⟩
    | Sum.inl _ => False.elim (sum_inl_ne_inr_heq (by
        rw [← CubicalSet.restrict_comp, CubeHom.inst0_comp_faceL])
        (HEq.trans (sum_subst_inl_heq (CubeHom.inst0 n) h)
          (HEq.trans sq.l_at0 (heq_of_eq hlu))))
  let hU : { x : B.obj _ // sq.u = Sum.inr x } :=
    match h : sq.u with
    | Sum.inr x => ⟨x, rfl⟩
    | Sum.inl _ => False.elim (sum_inl_ne_inr_heq (by
        rw [← CubicalSet.restrict_comp, CubeHom.inst0_comp_faceU])
        (HEq.trans (sum_subst_inl_heq (CubeHom.inst0 n) h)
          (HEq.trans sq.u_at0 (heq_of_eq hlu))))
  let hld : { x : B.obj _ // sq.ld = Sum.inr x } :=
    match h : sq.ld with
    | Sum.inr x => ⟨x, rfl⟩
    | Sum.inl _ => False.elim (sum_inl_ne_inr_heq (by
        rw [← CubicalSet.restrict_comp, CubeHom.inst1_comp_faceL])
        (HEq.trans (heq_of_eq h).symm
          (HEq.trans sq.l_at1.symm (sum_subst_inr_heq (CubeHom.inst1 n) hL.2).symm)))
  let hru : { x : B.obj _ // sq.ru = Sum.inr x } :=
    match h : sq.ru with
    | Sum.inr x => ⟨x, rfl⟩
    | Sum.inl _ => False.elim (sum_inl_ne_inr_heq (by
        rw [← CubicalSet.restrict_comp, CubeHom.inst1_comp_faceU])
        (HEq.trans (heq_of_eq h).symm
          (HEq.trans sq.u_at1.symm (sum_subst_inr_heq (CubeHom.inst1 n) hU.2).symm)))
  let hR : { x : B.obj _ // sq.r = Sum.inr x } :=
    match h : sq.r with
    | Sum.inr x => ⟨x, rfl⟩
    | Sum.inl _ => False.elim (sum_inl_ne_inr_heq (by
        rw [← CubicalSet.restrict_comp, CubeHom.inst0_comp_faceR])
        (HEq.trans (sum_subst_inl_heq (CubeHom.inst0 n) h)
          (HEq.trans sq.r_at0 (heq_of_eq hru.2))))
  let hD : { x : B.obj _ // sq.d = Sum.inr x } :=
    match h : sq.d with
    | Sum.inr x => ⟨x, rfl⟩
    | Sum.inl _ => False.elim (sum_inl_ne_inr_heq (by
        rw [← CubicalSet.restrict_comp, CubeHom.inst0_comp_faceD])
        (HEq.trans (sum_subst_inl_heq (CubeHom.inst0 n) h)
          (HEq.trans sq.d_at0 (heq_of_eq hld.2))))
  let hrd : { x : B.obj _ // sq.rd = Sum.inr x } :=
    match h : sq.rd with
    | Sum.inr x => ⟨x, rfl⟩
    | Sum.inl _ => False.elim (sum_inl_ne_inr_heq (by
        rw [← CubicalSet.restrict_comp, CubeHom.inst1_comp_faceR])
        (HEq.trans (heq_of_eq h).symm
          (HEq.trans sq.r_at1.symm (sum_subst_inr_heq (CubeHom.inst1 n) hR.2).symm)))
  ⟨{ lu := luB, ru := hru.1, ld := hld.1, rd := hrd.1
     l := hL.1, r := hR.1, u := hU.1, d := hD.1
     l_at0 := sum_inr_inj_heq (by rw [← CubicalSet.restrict_comp, CubeHom.inst0_comp_faceL])
       (HEq.trans (sum_subst_inr_heq (CubeHom.inst0 n) hL.2) (HEq.trans sq.l_at0 (heq_of_eq hlu)))
     l_at1 := sum_inr_inj_heq (by rw [← CubicalSet.restrict_comp, CubeHom.inst1_comp_faceL])
       (HEq.trans (sum_subst_inr_heq (CubeHom.inst1 n) hL.2) (HEq.trans sq.l_at1 (heq_of_eq hld.2)))
     r_at0 := sum_inr_inj_heq (by rw [← CubicalSet.restrict_comp, CubeHom.inst0_comp_faceR])
       (HEq.trans (sum_subst_inr_heq (CubeHom.inst0 n) hR.2) (HEq.trans sq.r_at0 (heq_of_eq hru.2)))
     r_at1 := sum_inr_inj_heq (by rw [← CubicalSet.restrict_comp, CubeHom.inst1_comp_faceR])
       (HEq.trans (sum_subst_inr_heq (CubeHom.inst1 n) hR.2) (HEq.trans sq.r_at1 (heq_of_eq hrd.2)))
     u_at0 := sum_inr_inj_heq (by rw [← CubicalSet.restrict_comp, CubeHom.inst0_comp_faceU])
       (HEq.trans (sum_subst_inr_heq (CubeHom.inst0 n) hU.2) (HEq.trans sq.u_at0 (heq_of_eq hlu)))
     u_at1 := sum_inr_inj_heq (by rw [← CubicalSet.restrict_comp, CubeHom.inst1_comp_faceU])
       (HEq.trans (sum_subst_inr_heq (CubeHom.inst1 n) hU.2) (HEq.trans sq.u_at1 (heq_of_eq hru.2)))
     d_at0 := sum_inr_inj_heq (by rw [← CubicalSet.restrict_comp, CubeHom.inst0_comp_faceD])
       (HEq.trans (sum_subst_inr_heq (CubeHom.inst0 n) hD.2) (HEq.trans sq.d_at0 (heq_of_eq hld.2)))
     d_at1 := sum_inr_inj_heq (by rw [← CubicalSet.restrict_comp, CubeHom.inst1_comp_faceD])
       (HEq.trans (sum_subst_inr_heq (CubeHom.inst1 n) hD.2)
         (HEq.trans sq.d_at1 (heq_of_eq hrd.2))) },
   ⟨hlu, hru.2, hld.2, hrd.2, hL.2, hR.2, hU.2, hD.2⟩⟩

/-- **Theorem 4.15** (`SqPFill-Coproduct`, `paper.md` line 618):
If two squares of types `A` and `B` satisfy `SqPFill`, then their coproduct `A ⊎ B` satisfies
`SqPFill`. (In our cubical presheaf semantics, every cube of `sumDep A B` decomposes pointwise
into `Sum.inl` or `Sum.inr`, so the theorem holds unconditionally for any dependent presheaves
`A` and `B` without extra Kan hypotheses; the full syntactic encode-decode construction without
regularity is formalized in `Papers.arxiv_2511_21209.SumEncodeDecode` and `SqFillSum`.) -/
def sqPFill_sum {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ.timesI2)
    (B : DepPresheaf.{u, w} Γ.timesI2) (hA : SqPFill A) (hB : SqPFill B) :
    SqPFill (sumDep A B) where
  fill {n γ} sq :=
    match h : sq.lu with
    | Sum.inl _ =>
      let sA := sumHollowInl sq h
      let fA := hA.fill sA.1
      { val := Sum.inl fA.val
        atL := Eq.trans (congrArg Sum.inl fA.atL) sA.2.2.2.2.2.1.symm
        atR := Eq.trans (congrArg Sum.inl fA.atR) sA.2.2.2.2.2.2.1.symm
        atU := Eq.trans (congrArg Sum.inl fA.atU) sA.2.2.2.2.2.2.2.1.symm
        atD := Eq.trans (congrArg Sum.inl fA.atD) sA.2.2.2.2.2.2.2.2.symm }
    | Sum.inr _ =>
      let sB := sumHollowInr sq h
      let fB := hB.fill sB.1
      { val := Sum.inr fB.val
        atL := Eq.trans (congrArg Sum.inr fB.atL) sB.2.2.2.2.2.1.symm
        atR := Eq.trans (congrArg Sum.inr fB.atR) sB.2.2.2.2.2.2.1.symm
        atU := Eq.trans (congrArg Sum.inr fB.atU) sB.2.2.2.2.2.2.2.1.symm
        atD := Eq.trans (congrArg Sum.inr fB.atD) sB.2.2.2.2.2.2.2.2.symm }
  natural {m n} σ {γ} sq := by
    let sq' := (sq.subst σ).castCtx (CubicalSet.map_lift2_sqCtx σ γ)
    have hlu_nat : (sumDep A B).subst σ sq.lu ≍ sq'.lu :=
      HEq.trans (sq.subst_lu_heq σ).symm (HollowSquare.castCtx_lu_heq _ _).symm
    have hru_nat : (sumDep A B).subst σ sq.ru ≍ sq'.ru :=
      HEq.trans (sq.subst_ru_heq σ).symm (HollowSquare.castCtx_ru_heq _ _).symm
    have hld_nat : (sumDep A B).subst σ sq.ld ≍ sq'.ld :=
      HEq.trans (sq.subst_ld_heq σ).symm (HollowSquare.castCtx_ld_heq _ _).symm
    have hrd_nat : (sumDep A B).subst σ sq.rd ≍ sq'.rd :=
      HEq.trans (sq.subst_rd_heq σ).symm (HollowSquare.castCtx_rd_heq _ _).symm
    have hl_nat : (sumDep A B).subst (CubeHom.lift σ) sq.l ≍ sq'.l :=
      HEq.trans (sq.subst_l_heq σ).symm (HollowSquare.castCtx_l_heq _ _).symm
    have hr_nat : (sumDep A B).subst (CubeHom.lift σ) sq.r ≍ sq'.r :=
      HEq.trans (sq.subst_r_heq σ).symm (HollowSquare.castCtx_r_heq _ _).symm
    have hu_nat : (sumDep A B).subst (CubeHom.lift σ) sq.u ≍ sq'.u :=
      HEq.trans (sq.subst_u_heq σ).symm (HollowSquare.castCtx_u_heq _ _).symm
    have hd_nat : (sumDep A B).subst (CubeHom.lift σ) sq.d ≍ sq'.d :=
      HEq.trans (sq.subst_d_heq σ).symm (HollowSquare.castCtx_d_heq _ _).symm
    have hctx_c : ∀ (r s : FreeDeMorgan n),
        CubicalSet.restrict σ (CubicalSet.restrict (CubeHom.inst2 r s) (CubicalSet.sqCtx γ)) =
          CubicalSet.restrict (CubeHom.inst2 (CubeHom.eval σ r) (CubeHom.eval σ s))
            (CubicalSet.sqCtx (CubicalSet.restrict σ γ)) := fun r s ↦ by
      rw [← CubicalSet.restrict_comp, CubeHom.comp_inst2, ← CubeHom.inst2_comp_lift2,
        CubicalSet.restrict_comp, CubicalSet.map_lift2_sqCtx]
    have hctx_lu := hctx_c ⊥ ⊥
    rw [CubeHom.eval_bot] at hctx_lu
    have hctx_ru := hctx_c ⊤ ⊥
    rw [CubeHom.eval_top, CubeHom.eval_bot] at hctx_ru
    have hctx_ld := hctx_c ⊥ ⊤
    rw [CubeHom.eval_bot, CubeHom.eval_top] at hctx_ld
    have hctx_rd := hctx_c ⊤ ⊤
    rw [CubeHom.eval_top] at hctx_rd
    split
    · rename_i a₁ h₁
      split
      · rename_i a₂ h₂
        let s₁ := sumHollowInl sq h₁
        let s₂ := sumHollowInl sq' h₂
        refine sum_inl_congr_heq (CubicalSet.map_lift2_sqCtx σ γ)
          (HEq.trans (hA.natural σ s₁.1) (hA.fill_heq rfl ?_))
        refine HollowSquare.heq_of_fields rfl
          (HEq.trans (HollowSquare.castCtx_lu_heq _ _) (HEq.trans (HollowSquare.subst_lu_heq σ _)
            (sum_inl_inj_heq hctx_lu (HEq.trans (sum_subst_inl_heq σ s₁.2.1)
              (HEq.trans hlu_nat (heq_of_eq s₂.2.1))))))
          (HEq.trans (HollowSquare.castCtx_ru_heq _ _) (HEq.trans (HollowSquare.subst_ru_heq σ _)
            (sum_inl_inj_heq hctx_ru (HEq.trans (sum_subst_inl_heq σ s₁.2.2.1)
              (HEq.trans hru_nat (heq_of_eq s₂.2.2.1))))))
          (HEq.trans (HollowSquare.castCtx_ld_heq _ _) (HEq.trans (HollowSquare.subst_ld_heq σ _)
            (sum_inl_inj_heq hctx_ld (HEq.trans (sum_subst_inl_heq σ s₁.2.2.2.1)
              (HEq.trans hld_nat (heq_of_eq s₂.2.2.2.1))))))
          (HEq.trans (HollowSquare.castCtx_rd_heq _ _) (HEq.trans (HollowSquare.subst_rd_heq σ _)
            (sum_inl_inj_heq hctx_rd (HEq.trans (sum_subst_inl_heq σ s₁.2.2.2.2.1)
              (HEq.trans hrd_nat (heq_of_eq s₂.2.2.2.2.1))))))
          (HEq.trans (HollowSquare.castCtx_l_heq _ _) (HEq.trans (HollowSquare.subst_l_heq σ _)
            (sum_inl_inj_heq (by
              rw [← CubicalSet.restrict_comp, ← CubeHom.faceL_comp_lift2,
                CubicalSet.restrict_comp, CubicalSet.map_lift2_sqCtx])
              (HEq.trans (sum_subst_inl_heq (CubeHom.lift σ) s₁.2.2.2.2.2.1)
                (HEq.trans hl_nat (heq_of_eq s₂.2.2.2.2.2.1))))))
          (HEq.trans (HollowSquare.castCtx_r_heq _ _) (HEq.trans (HollowSquare.subst_r_heq σ _)
            (sum_inl_inj_heq (by
              rw [← CubicalSet.restrict_comp, ← CubeHom.faceR_comp_lift2,
                CubicalSet.restrict_comp, CubicalSet.map_lift2_sqCtx])
              (HEq.trans (sum_subst_inl_heq (CubeHom.lift σ) s₁.2.2.2.2.2.2.1)
                (HEq.trans hr_nat (heq_of_eq s₂.2.2.2.2.2.2.1))))))
          (HEq.trans (HollowSquare.castCtx_u_heq _ _) (HEq.trans (HollowSquare.subst_u_heq σ _)
            (sum_inl_inj_heq (by
              rw [← CubicalSet.restrict_comp, ← CubeHom.faceU_comp_lift2,
                CubicalSet.restrict_comp, CubicalSet.map_lift2_sqCtx])
              (HEq.trans (sum_subst_inl_heq (CubeHom.lift σ) s₁.2.2.2.2.2.2.2.1)
                (HEq.trans hu_nat (heq_of_eq s₂.2.2.2.2.2.2.2.1))))))
          (HEq.trans (HollowSquare.castCtx_d_heq _ _) (HEq.trans (HollowSquare.subst_d_heq σ _)
            (sum_inl_inj_heq (by
              rw [← CubicalSet.restrict_comp, ← CubeHom.faceD_comp_lift2,
                CubicalSet.restrict_comp, CubicalSet.map_lift2_sqCtx])
              (HEq.trans (sum_subst_inl_heq (CubeHom.lift σ) s₁.2.2.2.2.2.2.2.2)
                (HEq.trans hd_nat (heq_of_eq s₂.2.2.2.2.2.2.2.2))))))
      · rename_i b₂ h₂
        exact False.elim (sum_inl_ne_inr_heq hctx_lu
          (HEq.trans (sum_subst_inl_heq σ h₁) (HEq.trans hlu_nat (heq_of_eq h₂))))
    · rename_i b₁ h₁
      split
      · rename_i a₂ h₂
        exact False.elim (sum_inl_ne_inr_heq hctx_lu.symm
          (HEq.trans (heq_of_eq h₂).symm
            (HEq.trans hlu_nat.symm (sum_subst_inr_heq σ h₁).symm)))
      · rename_i b₂ h₂
        let s₁ := sumHollowInr sq h₁
        let s₂ := sumHollowInr sq' h₂
        refine sum_inr_congr_heq (CubicalSet.map_lift2_sqCtx σ γ)
          (HEq.trans (hB.natural σ s₁.1) (hB.fill_heq rfl ?_))
        refine HollowSquare.heq_of_fields rfl
          (HEq.trans (HollowSquare.castCtx_lu_heq _ _) (HEq.trans (HollowSquare.subst_lu_heq σ _)
            (sum_inr_inj_heq hctx_lu (HEq.trans (sum_subst_inr_heq σ s₁.2.1)
              (HEq.trans hlu_nat (heq_of_eq s₂.2.1))))))
          (HEq.trans (HollowSquare.castCtx_ru_heq _ _) (HEq.trans (HollowSquare.subst_ru_heq σ _)
            (sum_inr_inj_heq hctx_ru (HEq.trans (sum_subst_inr_heq σ s₁.2.2.1)
              (HEq.trans hru_nat (heq_of_eq s₂.2.2.1))))))
          (HEq.trans (HollowSquare.castCtx_ld_heq _ _) (HEq.trans (HollowSquare.subst_ld_heq σ _)
            (sum_inr_inj_heq hctx_ld (HEq.trans (sum_subst_inr_heq σ s₁.2.2.2.1)
              (HEq.trans hld_nat (heq_of_eq s₂.2.2.2.1))))))
          (HEq.trans (HollowSquare.castCtx_rd_heq _ _) (HEq.trans (HollowSquare.subst_rd_heq σ _)
            (sum_inr_inj_heq hctx_rd (HEq.trans (sum_subst_inr_heq σ s₁.2.2.2.2.1)
              (HEq.trans hrd_nat (heq_of_eq s₂.2.2.2.2.1))))))
          (HEq.trans (HollowSquare.castCtx_l_heq _ _) (HEq.trans (HollowSquare.subst_l_heq σ _)
            (sum_inr_inj_heq (by
              rw [← CubicalSet.restrict_comp, ← CubeHom.faceL_comp_lift2,
                CubicalSet.restrict_comp, CubicalSet.map_lift2_sqCtx])
              (HEq.trans (sum_subst_inr_heq (CubeHom.lift σ) s₁.2.2.2.2.2.1)
                (HEq.trans hl_nat (heq_of_eq s₂.2.2.2.2.2.1))))))
          (HEq.trans (HollowSquare.castCtx_r_heq _ _) (HEq.trans (HollowSquare.subst_r_heq σ _)
            (sum_inr_inj_heq (by
              rw [← CubicalSet.restrict_comp, ← CubeHom.faceR_comp_lift2,
                CubicalSet.restrict_comp, CubicalSet.map_lift2_sqCtx])
              (HEq.trans (sum_subst_inr_heq (CubeHom.lift σ) s₁.2.2.2.2.2.2.1)
                (HEq.trans hr_nat (heq_of_eq s₂.2.2.2.2.2.2.1))))))
          (HEq.trans (HollowSquare.castCtx_u_heq _ _) (HEq.trans (HollowSquare.subst_u_heq σ _)
            (sum_inr_inj_heq (by
              rw [← CubicalSet.restrict_comp, ← CubeHom.faceU_comp_lift2,
                CubicalSet.restrict_comp, CubicalSet.map_lift2_sqCtx])
              (HEq.trans (sum_subst_inr_heq (CubeHom.lift σ) s₁.2.2.2.2.2.2.2.1)
                (HEq.trans hu_nat (heq_of_eq s₂.2.2.2.2.2.2.2.1))))))
          (HEq.trans (HollowSquare.castCtx_d_heq _ _) (HEq.trans (HollowSquare.subst_d_heq σ _)
            (sum_inr_inj_heq (by
              rw [← CubicalSet.restrict_comp, ← CubeHom.faceD_comp_lift2,
                CubicalSet.restrict_comp, CubicalSet.map_lift2_sqCtx])
              (HEq.trans (sum_subst_inr_heq (CubeHom.lift σ) s₁.2.2.2.2.2.2.2.2)
                (HEq.trans hd_nat (heq_of_eq s₂.2.2.2.2.2.2.2.2))))))

end Papers.arxiv_2511_21209
