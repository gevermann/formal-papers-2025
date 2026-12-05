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

/-!
# Homogeneous `SqFill` for Π-Types: Section 4.3.1

This module formalizes Theorem 4.7 (`SqFill-Pi`) of `arXiv:2511.21209`.

## Main results

* `Papers.arxiv_2511_21209.sqFill_pi` (**Theorem 4.7**, `SqFill-Pi`): direct pointwise filling
  for dependent function types `(a : A) → B a` with zero Kan operations (generalized by omitting
  the unused `SqFill A` domain hypothesis).
-/

public section

namespace Papers.arxiv_2511_21209

open CategoryTheory Opposite KanType

universe u v w

/-! ### Theorem 4.7: `SqFill` for Π-Types (`SqFill-Pi`) -/

private theorem restrict_comp_ext {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {k m n : ℕ}
    (τ : CubeCat.mk k ⟶ CubeCat.mk m) (σ : CubeCat.mk m ⟶ CubeCat.mk n)
    (γ : Γ.obj (op ⟨n⟩)) (a : A.obj γ) :
    CubicalSet.restrict (Γ := A.ext) (τ ≫ σ) ⟨γ, a⟩ =
      CubicalSet.restrict (Γ := A.ext) τ (CubicalSet.restrict (Γ := A.ext) σ ⟨γ, a⟩) :=
  CubicalSet.restrict_comp (Γ := A.ext) τ σ ⟨γ, a⟩

private def piApplyPath {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{max u v, w} A.ext} {m n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} {f₀ f₁ : PiEl A B γ}
    (p : Path (piDep A B) f₀ f₁)
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) (a : A.obj (CubicalSet.restrict σ γ)) :
    Path B (f₀.app σ a) (f₁.app σ a) where
  val := B.castObj (by
    rw [DepPresheaf.restrict_ext]
    apply Sigma.ext
    · dsimp only
      rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.lift_comp_weaken]
    · dsimp only
      exact A.castObj_heq _ _)
    (p.val.app (CubeHom.lift σ)
      (A.castObj (by
        rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.lift_comp_weaken])
        (A.subst (CubeHom.weaken m) a)))
  at0 := by
    refine HEq.trans (B.subst_castObj_heq (CubeHom.inst0 m) _ _) ?_
    refine HEq.trans (p.val.natural (CubeHom.inst0 m) (CubeHom.lift σ) _) ?_
    have hcomp : CubeHom.inst0 m ≫ CubeHom.lift σ = σ ≫ CubeHom.inst0 n := by
      rw [CubeHom.inst_comp_lift, CubeHom.comp_inst, CubeHom.eval_bot]
    have ha0 : A.castObj (CubicalSet.restrict_comp (CubeHom.inst0 m) (CubeHom.lift σ) _).symm
        (A.subst (CubeHom.inst0 m) (A.castObj (by
          rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.lift_comp_weaken])
          (A.subst (CubeHom.weaken m) a))) ≍
        A.castObj (γ₂ := CubicalSet.restrict (σ ≫ CubeHom.inst0 n)
          (CubicalSet.restrict (CubeHom.weaken n) γ)) (by
          rw [← CubicalSet.restrict_comp, Category.assoc, CubeHom.inst_comp_weaken,
            Category.comp_id]) a := by
      refine HEq.trans (A.castObj_heq _ _) ?_
      refine HEq.trans (A.subst_castObj_heq (CubeHom.inst0 m) _ _) ?_
      refine HEq.trans (A.subst_comp (CubeHom.inst0 m) (CubeHom.weaken m) a).symm ?_
      refine HEq.trans (A.subst_heq (CubeHom.inst_comp_weaken ⊥) rfl HEq.rfl) ?_
      exact HEq.trans (A.subst_id a) (A.castObj_heq _ _).symm
    refine HEq.trans (p.val.app_heq hcomp ha0) ?_
    have happ : ∀ {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂)
        {g₁ : PiEl A B γ₁} {g₂ : PiEl A B γ₂} (hg : g₁ ≍ g₂)
        {x₁ : A.obj (CubicalSet.restrict σ γ₁)}
        {x₂ : A.obj (CubicalSet.restrict σ γ₂)} (hx : x₁ ≍ x₂),
        g₁.app σ x₁ ≍ g₂.app σ x₂ := by
      rintro _ _ rfl _ _ hg _ _ hx; cases hg; cases hx; exact HEq.rfl
    have hstep := happ (by
      rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id])
      p.at0 (x₁ := A.castObj (by
        rw [← CubicalSet.restrict_comp (CubeHom.inst0 n), CubeHom.inst_comp_weaken,
          CubicalSet.restrict_id]) a)
      (x₂ := a) (A.castObj_heq _ _)
    refine HEq.trans ?_ hstep
    dsimp only [piDep]
    refine HEq.symm (HEq.trans (B.castObj_heq _ _) ?_)
    exact p.val.app_heq rfl (HEq.trans (A.castObj_heq _ _)
      (HEq.trans (A.castObj_heq _ _) (A.castObj_heq _ _).symm))
  at1 := by
    refine HEq.trans (B.subst_castObj_heq (CubeHom.inst1 m) _ _) ?_
    refine HEq.trans (p.val.natural (CubeHom.inst1 m) (CubeHom.lift σ) _) ?_
    have hcomp : CubeHom.inst1 m ≫ CubeHom.lift σ = σ ≫ CubeHom.inst1 n := by
      rw [CubeHom.inst_comp_lift, CubeHom.comp_inst, CubeHom.eval_top]
    have ha1 : A.castObj (CubicalSet.restrict_comp (CubeHom.inst1 m) (CubeHom.lift σ) _).symm
        (A.subst (CubeHom.inst1 m) (A.castObj (by
          rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.lift_comp_weaken])
          (A.subst (CubeHom.weaken m) a))) ≍
        A.castObj (γ₂ := CubicalSet.restrict (σ ≫ CubeHom.inst1 n)
          (CubicalSet.restrict (CubeHom.weaken n) γ)) (by
          rw [← CubicalSet.restrict_comp, Category.assoc, CubeHom.inst_comp_weaken,
            Category.comp_id]) a := by
      refine HEq.trans (A.castObj_heq _ _) ?_
      refine HEq.trans (A.subst_castObj_heq (CubeHom.inst1 m) _ _) ?_
      refine HEq.trans (A.subst_comp (CubeHom.inst1 m) (CubeHom.weaken m) a).symm ?_
      refine HEq.trans (A.subst_heq (CubeHom.inst_comp_weaken ⊤) rfl HEq.rfl) ?_
      exact HEq.trans (A.subst_id a) (A.castObj_heq _ _).symm
    refine HEq.trans (p.val.app_heq hcomp ha1) ?_
    have happ : ∀ {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂)
        {g₁ : PiEl A B γ₁} {g₂ : PiEl A B γ₂} (hg : g₁ ≍ g₂)
        {x₁ : A.obj (CubicalSet.restrict σ γ₁)}
        {x₂ : A.obj (CubicalSet.restrict σ γ₂)} (hx : x₁ ≍ x₂),
        g₁.app σ x₁ ≍ g₂.app σ x₂ := by
      rintro _ _ rfl _ _ hg _ _ hx; cases hg; cases hx; exact HEq.rfl
    have hstep := happ (by
      rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id])
      p.at1 (x₁ := A.castObj (by
        rw [← CubicalSet.restrict_comp (CubeHom.inst1 n), CubeHom.inst_comp_weaken,
          CubicalSet.restrict_id]) a)
      (x₂ := a) (A.castObj_heq _ _)
    refine HEq.trans ?_ hstep
    dsimp only [piDep]
    refine HEq.symm (HEq.trans (B.castObj_heq _ _) ?_)
    exact p.val.app_heq rfl (HEq.trans (A.castObj_heq _ _)
      (HEq.trans (A.castObj_heq _ _) (A.castObj_heq _ _).symm))

private theorem piApplyPath_subst_val {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{max u v, w} A.ext} {k m n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} {f₀ f₁ : PiEl A B γ} (p : Path (piDep A B) f₀ f₁)
    (τ : CubeCat.mk k ⟶ CubeCat.mk m) (σ : CubeCat.mk m ⟶ CubeCat.mk n)
    (a : A.obj (CubicalSet.restrict σ γ)) :
    ((piApplyPath p σ a).subst τ).val ≍
      (piApplyPath p (τ ≫ σ) (A.castObj (CubicalSet.restrict_comp τ σ γ).symm (A.subst τ a))).val :=
  by
  refine HEq.trans (Path.subst_val_heq τ _) ?_
  dsimp only [piApplyPath]
  refine HEq.trans (B.subst_castObj_heq (CubeHom.lift τ) _ _) ?_
  refine HEq.trans (p.val.natural (CubeHom.lift τ) (CubeHom.lift σ) _) ?_
  refine HEq.symm (HEq.trans (B.castObj_heq _ _) ?_)
  refine p.val.app_heq (CubeHom.lift_comp τ σ) ?_
  refine HEq.trans (A.castObj_heq _ _) ?_
  refine HEq.trans (A.subst_castObj_heq (CubeHom.weaken k) _ _) ?_
  refine HEq.symm (HEq.trans (A.castObj_heq _ _) ?_)
  refine HEq.trans (A.subst_castObj_heq (CubeHom.lift τ) _ _) ?_
  refine HEq.trans (A.subst_comp (CubeHom.lift τ) (CubeHom.weaken m) a).symm ?_
  refine HEq.trans (A.subst_heq (CubeHom.lift_comp_weaken τ) rfl HEq.rfl) ?_
  exact A.subst_comp (CubeHom.weaken k) τ a

private theorem piApplyPath_reindex_val {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{max u v, w} A.ext} {k m n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} {f₀ f₁ : PiEl A B γ} (p : Path (piDep A B) f₀ f₁)
    (τ : CubeCat.mk m ⟶ CubeCat.mk n) (σ : CubeCat.mk k ⟶ CubeCat.mk (m + 2))
    {a₁ : A.obj (CubicalSet.restrict σ
      (CubicalSet.restrict (CubeHom.lift2 τ) (CubicalSet.restrict (CubeHom.weaken2 n) γ)))}
    {a₂ : A.obj (CubicalSet.restrict σ
      (CubicalSet.restrict (CubeHom.weaken2 m) (CubicalSet.restrict τ γ)))}
    (ha : a₁ ≍ a₂) :
    (piApplyPath p ((σ ≫ CubeHom.lift2 τ) ≫ CubeHom.weaken2 n)
      (A.castObj (CubicalSet.restrict_comp (σ ≫ CubeHom.lift2 τ) (CubeHom.weaken2 n) γ).symm
        (A.castObj (CubicalSet.restrict_comp σ (CubeHom.lift2 τ) _).symm a₁))).val ≍
    (piApplyPath (p.subst τ) (σ ≫ CubeHom.weaken2 m)
      (A.castObj (CubicalSet.restrict_comp σ (CubeHom.weaken2 m) _).symm a₂)).val := by
  dsimp only [piApplyPath]
  refine HEq.trans (B.castObj_heq _ _) ?_
  refine HEq.symm (HEq.trans (B.castObj_heq _ _) ?_)
  have hv := p.subst_val_heq τ
  have happ : ∀ {γ₁ γ₂ : Γ.obj (op ⟨m + 1⟩)} (hγ : γ₁ = γ₂)
      {g₁ : PiEl A B γ₁} {g₂ : PiEl A B γ₂} (hg : g₁ ≍ g₂)
      {x₁ : A.obj (CubicalSet.restrict (CubeHom.lift (σ ≫ CubeHom.weaken2 m)) γ₁)}
      {x₂ : A.obj (CubicalSet.restrict (CubeHom.lift (σ ≫ CubeHom.weaken2 m)) γ₂)}
      (hx : x₁ ≍ x₂),
      g₁.app (CubeHom.lift (σ ≫ CubeHom.weaken2 m)) x₁ ≍
        g₂.app (CubeHom.lift (σ ≫ CubeHom.weaken2 m)) x₂ := by
    rintro _ _ rfl _ _ hg _ _ hx; cases hg; cases hx; exact HEq.rfl
  refine HEq.trans (happ (by
    rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.lift_comp_weaken])
    hv (x₂ := A.castObj (by
      rw [← CubicalSet.restrict_comp (CubeHom.weaken k),
        ← CubicalSet.restrict_comp (CubeHom.weaken k ≫ σ ≫ CubeHom.weaken2 m),
        ← CubicalSet.restrict_comp (CubeHom.lift τ),
        ← CubicalSet.restrict_comp (CubeHom.lift (σ ≫ CubeHom.weaken2 m)),
        CubeHom.lift_comp_weaken, ← Category.assoc (CubeHom.lift (σ ≫ CubeHom.weaken2 m)),
        CubeHom.lift_comp_weaken])
      (A.subst (CubeHom.weaken k)
        (A.castObj (CubicalSet.restrict_comp σ (CubeHom.weaken2 m) _).symm a₂)))
    (HEq.trans (A.castObj_heq _ _) (A.castObj_heq _ _).symm)) ?_
  dsimp only [piDep]
  refine HEq.trans (B.castObj_heq _ _) ?_
  refine p.val.app_heq (by
    rw [← CubeHom.lift_comp]
    congr 1
    rw [Category.assoc, ← CubeHom.lift2_comp_weaken2, ← Category.assoc]) ?_
  refine HEq.trans (A.castObj_heq _ _) ?_
  refine HEq.trans (A.castObj_heq _ _) ?_
  refine HEq.trans (A.subst_castObj_heq (CubeHom.weaken k) _ _) ?_
  refine HEq.symm (HEq.trans (A.castObj_heq _ _) ?_)
  refine HEq.trans (A.subst_castObj_heq (CubeHom.weaken k) _ _) ?_
  refine HEq.trans (A.subst_castObj_heq (CubeHom.weaken k) _ _) ?_
  exact A.subst_heq rfl (by
    rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, Category.assoc,
      CubeHom.lift2_comp_weaken2, ← Category.assoc, CubicalSet.restrict_comp,
      CubicalSet.restrict_comp]) ha

private def piApplySquare {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{max u v, w} A.ext} {m n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} (sq : HomogHollowSquare (piDep A B) γ)
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) (a : A.obj (CubicalSet.restrict σ γ)) :
    HomogHollowSquare B ⟨CubicalSet.restrict σ γ, a⟩ where
  lu := sq.lu.app σ a
  ru := sq.ru.app σ a
  ld := sq.ld.app σ a
  rd := sq.rd.app σ a
  l := piApplyPath sq.l σ a
  r := piApplyPath sq.r σ a
  u := piApplyPath sq.u σ a
  d := piApplyPath sq.d σ a

private theorem piApplySquare_subst {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{max u v, w} A.ext} {k m n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} (sq : HomogHollowSquare (piDep A B) γ)
    (τ : CubeCat.mk k ⟶ CubeCat.mk m) (σ : CubeCat.mk m ⟶ CubeCat.mk n)
    (a : A.obj (CubicalSet.restrict σ γ)) :
    (piApplySquare sq σ a).subst τ ≍
      piApplySquare sq (τ ≫ σ) (A.castObj (CubicalSet.restrict_comp τ σ γ).symm (A.subst τ a)) := by
  have hctx : CubicalSet.restrict (Γ := A.ext) τ ⟨CubicalSet.restrict σ γ, a⟩ =
      ⟨CubicalSet.restrict (τ ≫ σ) γ,
        A.castObj (CubicalSet.restrict_comp τ σ γ).symm (A.subst τ a)⟩ := by
    rw [DepPresheaf.restrict_ext]
    apply Sigma.ext
    · exact (CubicalSet.restrict_comp τ σ γ).symm
    · exact (A.castObj_heq _ _).symm
  exact HomogHollowSquare.heq_of_fields hctx
    (sq.lu.natural τ σ a) (sq.ru.natural τ σ a) (sq.ld.natural τ σ a) (sq.rd.natural τ σ a)
    (piApplyPath_subst_val sq.l τ σ a) (piApplyPath_subst_val sq.r τ σ a)
    (piApplyPath_subst_val sq.u τ σ a) (piApplyPath_subst_val sq.d τ σ a)

private theorem piCorner_reindex_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{max u v, w} A.ext} {k m n : ℕ}
    (τ : CubeCat.mk m ⟶ CubeCat.mk n) (σ : CubeCat.mk k ⟶ CubeCat.mk (m + 2))
    {γ : Γ.obj (op ⟨n⟩)}
    {a₁ : A.obj (CubicalSet.restrict σ (CubicalSet.restrict (CubeHom.lift2 τ)
      (CubicalSet.restrict (CubeHom.weaken2 n) γ)))}
    {a₂ : A.obj (CubicalSet.restrict σ (CubicalSet.restrict (CubeHom.weaken2 m)
      (CubicalSet.restrict τ γ)))}
    (ha : a₁ ≍ a₂) (c : PiEl A B γ) :
    c.app ((σ ≫ CubeHom.lift2 τ) ≫ CubeHom.weaken2 n)
        (A.castObj (CubicalSet.restrict_comp _ _ _).symm
          (A.castObj (CubicalSet.restrict_comp _ _ _).symm a₁)) ≍
      ((piDep A B).subst τ c).app (σ ≫ CubeHom.weaken2 m)
        (A.castObj (CubicalSet.restrict_comp _ _ _).symm a₂) := by
  dsimp only [piDep]
  refine HEq.symm (HEq.trans (B.castObj_heq _ _) ?_)
  refine (c.app_heq (by rw [Category.assoc, CubeHom.lift2_comp_weaken2, ← Category.assoc])
    ?_).symm
  refine HEq.trans (A.castObj_heq _ _) ?_
  refine HEq.trans (A.castObj_heq _ _) ?_
  exact HEq.trans ha (HEq.trans (A.castObj_heq _ _).symm (A.castObj_heq _ _).symm)

/-- **Theorem 4.7** (`SqFill-Pi`, `paper.md` line 372):
If every fiber `B a` satisfies `SqFill`, then the dependent function type `(a : A) → B a`
satisfies `SqFill` directly without any Kan operations. (This generalizes the paper statement by
omitting the unused `SqFill A` domain hypothesis.) -/
def sqFill_pi {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{max u v, w} A.ext} (hB : SqFill B) :
    SqFill (piDep A B) where
  fill {n γ} sq :=
    { val :=
        { app := fun {m} σ a ↦
            let a' : A.obj (CubicalSet.restrict (σ ≫ CubeHom.weaken2 n) γ) :=
              A.castObj (CubicalSet.restrict_comp σ (CubeHom.weaken2 n) γ).symm a
            let fb := hB.fill (piApplySquare sq (σ ≫ CubeHom.weaken2 n) a')
            B.castObj (by
              rw [DepPresheaf.restrict_ext, DepPresheaf.restrict_ext]
              apply Sigma.ext
              · dsimp only
                rw [← CubicalSet.restrict_comp, CubeHom.inst2_comp_weaken2, CubicalSet.restrict_id,
                  CubicalSet.restrict_comp]
              · refine HEq.trans (A.subst_comp _ (CubeHom.weaken2 m) a').symm ?_
                refine HEq.trans (A.subst_heq (CubeHom.inst2_comp_weaken2 _ _) rfl HEq.rfl) ?_
                exact HEq.trans (A.subst_id a') (A.castObj_heq _ _))
              (B.subst (CubeHom.inst2 (σ.toFun (Fin.last n).castSucc)
                (σ.toFun (Fin.last (n + 1)))) fb.val)
          natural := fun {k m} τ σ a ↦ by
            dsimp only
            refine HEq.trans (B.subst_castObj_heq τ _ _) ?_
            refine HEq.symm (HEq.trans (B.castObj_heq _ _) ?_)
            refine HEq.symm (HEq.trans (B.subst_comp τ _ _).symm ?_)
            have hc : τ ≫ CubeHom.inst2 (σ.toFun (Fin.last n).castSucc)
                (σ.toFun (Fin.last (n + 1))) =
                CubeHom.inst2 ((τ ≫ σ).toFun (Fin.last n).castSucc)
                  ((τ ≫ σ).toFun (Fin.last (n + 1))) ≫ CubeHom.lift2 τ := by
              rw [CubeHom.comp_inst2, CubeHom.inst2_comp_lift2, CubeHom.comp_toFun,
                CubeHom.comp_toFun]
            refine HEq.trans (B.subst_heq hc rfl HEq.rfl) ?_
            refine HEq.trans (B.subst_comp _ (CubeHom.lift2 τ) _) ?_
            have hnat := hB.natural τ (piApplySquare sq (σ ≫ CubeHom.weaken2 n)
              (A.castObj (CubicalSet.restrict_comp σ (CubeHom.weaken2 n) γ).symm a))
            have hctx : CubicalSet.restrict (Γ := A.ext) (CubeHom.weaken2 k)
                (CubicalSet.restrict τ ⟨CubicalSet.restrict (σ ≫ CubeHom.weaken2 n) γ,
                  A.castObj (CubicalSet.restrict_comp σ (CubeHom.weaken2 n) γ).symm a⟩) =
                CubicalSet.restrict (Γ := A.ext) (CubeHom.weaken2 k)
                  ⟨CubicalSet.restrict ((τ ≫ σ) ≫ CubeHom.weaken2 n) γ,
                    A.castObj (CubicalSet.restrict_comp (τ ≫ σ) (CubeHom.weaken2 n) γ).symm
                      (A.castObj (CubicalSet.restrict_comp τ σ _).symm (A.subst τ a))⟩ := by
              congr 1
              rw [DepPresheaf.restrict_ext]
              apply Sigma.ext
              · dsimp only
                rw [← CubicalSet.restrict_comp, Category.assoc]
              · refine HEq.trans (A.subst_castObj_heq τ _ _) ?_
                exact HEq.symm (HEq.trans (A.castObj_heq _ _) (A.castObj_heq _ _))
            refine B.subst_heq rfl (by
              rw [← restrict_comp_ext, CubeHom.lift2_comp_weaken2, restrict_comp_ext, hctx]) ?_
            refine HEq.trans hnat ?_
            refine HEq.trans (hB.fill_heq (by
              rw [DepPresheaf.restrict_ext]
              apply Sigma.ext
              · exact (CubicalSet.restrict_comp τ _ γ).symm
              · exact (A.castObj_heq _ _).symm)
              (piApplySquare_subst sq τ (σ ≫ CubeHom.weaken2 n) _)) ?_
            refine hB.fill_heq (by
              apply Sigma.ext
              · dsimp only; rw [Category.assoc]
              · refine HEq.trans (A.castObj_heq _ _) ?_
                refine HEq.trans (A.subst_castObj_heq τ _ _) ?_
                exact HEq.symm (HEq.trans (A.castObj_heq _ _) (A.castObj_heq _ _))) ?_
            have hpa : ∀ {σ₁ σ₂ : CubeCat.mk k ⟶ CubeCat.mk n} (hσ : σ₁ = σ₂)
                {x₁ : A.obj (CubicalSet.restrict σ₁ γ)} {x₂ : A.obj (CubicalSet.restrict σ₂ γ)},
                x₁ ≍ x₂ → piApplySquare sq σ₁ x₁ ≍ piApplySquare sq σ₂ x₂ := by
              rintro _ _ rfl _ _ hx; cases hx; exact HEq.rfl
            exact hpa (Category.assoc τ σ (CubeHom.weaken2 n)).symm (by
              refine HEq.trans (A.castObj_heq _ _) ?_
              refine HEq.trans (A.subst_castObj_heq τ _ _) ?_
              exact HEq.symm (HEq.trans (A.castObj_heq _ _) (A.castObj_heq _ _))) }
      atL := by
        refine piEl_heq_of_app (by
          rw [← CubicalSet.restrict_comp, CubeHom.faceL_comp_weaken2]) (fun {m} σ a₁ a₂ ha ↦ ?_)
        dsimp only [piDep]
        refine HEq.trans (B.castObj_heq _ _) ?_
        refine HEq.trans (B.castObj_heq _ _) ?_
        have hcomp : CubeHom.inst2 ((σ ≫ CubeHom.faceL n).toFun (Fin.last n).castSucc)
            ((σ ≫ CubeHom.faceL n).toFun (Fin.last (n + 1))) =
            CubeHom.snoc (𝟙 (CubeCat.mk m)) (σ.toFun (Fin.last n)) ≫ CubeHom.faceL m := by
          rw [CubeHom.snoc_comp_faceL, CubeHom.inst2_eq_snoc2]
          congr 1
          · rw [← CubeHom.eval_var, CubeHom.eval_comp, CubeHom.faceL_eval_penult, CubeHom.eval_bot]
          · rw [← CubeHom.eval_var, CubeHom.eval_comp, CubeHom.faceL_eval_last, CubeHom.eval_var]
        refine HEq.trans (B.subst_heq hcomp rfl HEq.rfl) ?_
        refine HEq.trans (B.subst_comp (CubeHom.snoc (𝟙 (CubeCat.mk m)) (σ.toFun (Fin.last n)))
          (CubeHom.faceL m) _) ?_
        refine HEq.trans (B.subst_heq rfl (by
          rw [← restrict_comp_ext, CubeHom.faceL_comp_weaken2]) (hB.fill _).atL) ?_
        dsimp only [piApplySquare, piApplyPath]
        refine HEq.trans (B.subst_castObj_heq _ _ _) ?_
        refine HEq.trans (sq.l.val.natural _ _ _) ?_
        refine sq.l.val.app_heq (by
          rw [CubeHom.snoc_comp_lift, Category.id_comp, Category.assoc, CubeHom.faceL_comp_weaken2,
            ← CubeHom.eq_snoc_weaken σ]) ?_
        refine HEq.trans (A.castObj_heq _ _) ?_
        refine HEq.trans (A.subst_castObj_heq _ _ _) ?_
        refine HEq.trans (A.subst_comp _ (CubeHom.weaken m) _).symm ?_
        refine HEq.trans (A.subst_heq (CubeHom.snoc_comp_weaken _ _) rfl HEq.rfl) ?_
        refine HEq.trans (A.subst_id _) ?_
        exact HEq.trans (A.castObj_heq _ _) (HEq.trans (A.castObj_heq _ _) ha)
      atR := by
        refine piEl_heq_of_app (by
          rw [← CubicalSet.restrict_comp, CubeHom.faceR_comp_weaken2]) (fun {m} σ a₁ a₂ ha ↦ ?_)
        dsimp only [piDep]
        refine HEq.trans (B.castObj_heq _ _) ?_
        refine HEq.trans (B.castObj_heq _ _) ?_
        have hcomp : CubeHom.inst2 ((σ ≫ CubeHom.faceR n).toFun (Fin.last n).castSucc)
            ((σ ≫ CubeHom.faceR n).toFun (Fin.last (n + 1))) =
            CubeHom.snoc (𝟙 (CubeCat.mk m)) (σ.toFun (Fin.last n)) ≫ CubeHom.faceR m := by
          rw [CubeHom.snoc_comp_faceR, CubeHom.inst2_eq_snoc2]
          congr 1
          · rw [← CubeHom.eval_var, CubeHom.eval_comp, CubeHom.faceR_eval_penult, CubeHom.eval_top]
          · rw [← CubeHom.eval_var, CubeHom.eval_comp, CubeHom.faceR_eval_last, CubeHom.eval_var]
        refine HEq.trans (B.subst_heq hcomp rfl HEq.rfl) ?_
        refine HEq.trans (B.subst_comp (CubeHom.snoc (𝟙 (CubeCat.mk m)) (σ.toFun (Fin.last n)))
          (CubeHom.faceR m) _) ?_
        refine HEq.trans (B.subst_heq rfl (by
          rw [← restrict_comp_ext, CubeHom.faceR_comp_weaken2]) (hB.fill _).atR) ?_
        dsimp only [piApplySquare, piApplyPath]
        refine HEq.trans (B.subst_castObj_heq _ _ _) ?_
        refine HEq.trans (sq.r.val.natural _ _ _) ?_
        refine sq.r.val.app_heq (by
          rw [CubeHom.snoc_comp_lift, Category.id_comp, Category.assoc, CubeHom.faceR_comp_weaken2,
            ← CubeHom.eq_snoc_weaken σ]) ?_
        refine HEq.trans (A.castObj_heq _ _) ?_
        refine HEq.trans (A.subst_castObj_heq _ _ _) ?_
        refine HEq.trans (A.subst_comp _ (CubeHom.weaken m) _).symm ?_
        refine HEq.trans (A.subst_heq (CubeHom.snoc_comp_weaken _ _) rfl HEq.rfl) ?_
        refine HEq.trans (A.subst_id _) ?_
        exact HEq.trans (A.castObj_heq _ _) (HEq.trans (A.castObj_heq _ _) ha)
      atU := by
        refine piEl_heq_of_app (by
          rw [← CubicalSet.restrict_comp, CubeHom.faceU_comp_weaken2]) (fun {m} σ a₁ a₂ ha ↦ ?_)
        dsimp only [piDep]
        refine HEq.trans (B.castObj_heq _ _) ?_
        refine HEq.trans (B.castObj_heq _ _) ?_
        have hcomp : CubeHom.inst2 ((σ ≫ CubeHom.faceU n).toFun (Fin.last n).castSucc)
            ((σ ≫ CubeHom.faceU n).toFun (Fin.last (n + 1))) =
            CubeHom.snoc (𝟙 (CubeCat.mk m)) (σ.toFun (Fin.last n)) ≫ CubeHom.faceU m := by
          rw [CubeHom.snoc_comp_faceU, CubeHom.inst2_eq_snoc2]
          congr 1
          · rw [← CubeHom.eval_var, CubeHom.eval_comp, CubeHom.faceU_eval_penult, CubeHom.eval_var]
          · rw [← CubeHom.eval_var, CubeHom.eval_comp, CubeHom.faceU_eval_last, CubeHom.eval_bot]
        refine HEq.trans (B.subst_heq hcomp rfl HEq.rfl) ?_
        refine HEq.trans (B.subst_comp (CubeHom.snoc (𝟙 (CubeCat.mk m)) (σ.toFun (Fin.last n)))
          (CubeHom.faceU m) _) ?_
        refine HEq.trans (B.subst_heq rfl (by
          rw [← restrict_comp_ext, CubeHom.faceU_comp_weaken2]) (hB.fill _).atU) ?_
        dsimp only [piApplySquare, piApplyPath]
        refine HEq.trans (B.subst_castObj_heq _ _ _) ?_
        refine HEq.trans (sq.u.val.natural _ _ _) ?_
        refine sq.u.val.app_heq (by
          rw [CubeHom.snoc_comp_lift, Category.id_comp, Category.assoc, CubeHom.faceU_comp_weaken2,
            ← CubeHom.eq_snoc_weaken σ]) ?_
        refine HEq.trans (A.castObj_heq _ _) ?_
        refine HEq.trans (A.subst_castObj_heq _ _ _) ?_
        refine HEq.trans (A.subst_comp _ (CubeHom.weaken m) _).symm ?_
        refine HEq.trans (A.subst_heq (CubeHom.snoc_comp_weaken _ _) rfl HEq.rfl) ?_
        refine HEq.trans (A.subst_id _) ?_
        exact HEq.trans (A.castObj_heq _ _) (HEq.trans (A.castObj_heq _ _) ha)
      atD := by
        refine piEl_heq_of_app (by
          rw [← CubicalSet.restrict_comp, CubeHom.faceD_comp_weaken2]) (fun {m} σ a₁ a₂ ha ↦ ?_)
        dsimp only [piDep]
        refine HEq.trans (B.castObj_heq _ _) ?_
        refine HEq.trans (B.castObj_heq _ _) ?_
        have hcomp : CubeHom.inst2 ((σ ≫ CubeHom.faceD n).toFun (Fin.last n).castSucc)
            ((σ ≫ CubeHom.faceD n).toFun (Fin.last (n + 1))) =
            CubeHom.snoc (𝟙 (CubeCat.mk m)) (σ.toFun (Fin.last n)) ≫ CubeHom.faceD m := by
          rw [CubeHom.snoc_comp_faceD, CubeHom.inst2_eq_snoc2]
          congr 1
          · rw [← CubeHom.eval_var, CubeHom.eval_comp, CubeHom.faceD_eval_penult, CubeHom.eval_var]
          · rw [← CubeHom.eval_var, CubeHom.eval_comp, CubeHom.faceD_eval_last, CubeHom.eval_top]
        refine HEq.trans (B.subst_heq hcomp rfl HEq.rfl) ?_
        refine HEq.trans (B.subst_comp (CubeHom.snoc (𝟙 (CubeCat.mk m)) (σ.toFun (Fin.last n)))
          (CubeHom.faceD m) _) ?_
        refine HEq.trans (B.subst_heq rfl (by
          rw [← restrict_comp_ext, CubeHom.faceD_comp_weaken2]) (hB.fill _).atD) ?_
        dsimp only [piApplySquare, piApplyPath]
        refine HEq.trans (B.subst_castObj_heq _ _ _) ?_
        refine HEq.trans (sq.d.val.natural _ _ _) ?_
        refine sq.d.val.app_heq (by
          rw [CubeHom.snoc_comp_lift, Category.id_comp, Category.assoc, CubeHom.faceD_comp_weaken2,
            ← CubeHom.eq_snoc_weaken σ]) ?_
        refine HEq.trans (A.castObj_heq _ _) ?_
        refine HEq.trans (A.subst_castObj_heq _ _ _) ?_
        refine HEq.trans (A.subst_comp _ (CubeHom.weaken m) _).symm ?_
        refine HEq.trans (A.subst_heq (CubeHom.snoc_comp_weaken _ _) rfl HEq.rfl) ?_
        refine HEq.trans (A.subst_id _) ?_
        exact HEq.trans (A.castObj_heq _ _) (HEq.trans (A.castObj_heq _ _) ha) }
  natural {m n} τ {γ} sq := by
    refine piEl_heq_of_app (by
      rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.lift2_comp_weaken2])
      (fun {k} σ a₁ a₂ ha ↦ ?_)
    dsimp only [piDep]
    refine HEq.trans (B.castObj_heq _ _) ?_
    refine HEq.trans (B.castObj_heq _ _) ?_
    refine HEq.symm (HEq.trans (B.castObj_heq _ _) ?_)
    have hpen : (σ ≫ CubeHom.lift2 τ).toFun (Fin.last n).castSucc =
        σ.toFun (Fin.last m).castSucc := by
      rw [← CubeHom.eval_var, CubeHom.eval_comp, CubeHom.lift2_eval_penult, CubeHom.eval_var]
    have hlst : (σ ≫ CubeHom.lift2 τ).toFun (Fin.last (n + 1)) = σ.toFun (Fin.last (m + 1)) := by
      rw [← CubeHom.eval_var, CubeHom.eval_comp, CubeHom.lift2_eval_last, CubeHom.eval_var]
    have hctx : (⟨CubicalSet.restrict ((σ ≫ CubeHom.lift2 τ) ≫ CubeHom.weaken2 n) γ,
        A.castObj (CubicalSet.restrict_comp (σ ≫ CubeHom.lift2 τ) (CubeHom.weaken2 n) γ).symm
          (A.castObj (CubicalSet.restrict_comp σ (CubeHom.lift2 τ) _).symm a₁)⟩ :
          A.ext.obj (op ⟨k⟩)) =
        ⟨CubicalSet.restrict (σ ≫ CubeHom.weaken2 m) (CubicalSet.restrict τ γ),
          A.castObj (CubicalSet.restrict_comp σ (CubeHom.weaken2 m) _).symm a₂⟩ := by
      apply Sigma.ext
      · dsimp only
        rw [← CubicalSet.restrict_comp, Category.assoc, CubeHom.lift2_comp_weaken2,
          ← Category.assoc]
      · refine HEq.trans (A.castObj_heq _ _) ?_
        refine HEq.trans (A.castObj_heq _ _) ?_
        exact HEq.trans ha (A.castObj_heq _ _).symm
    refine (B.subst_heq (by rw [hpen, hlst]) (by rw [hctx]) ?_).symm
    refine hB.fill_heq hctx ?_
    refine HomogHollowSquare.heq_of_fields hctx ?_ ?_ ?_ ?_
      (piApplyPath_reindex_val sq.l τ σ ha) (piApplyPath_reindex_val sq.r τ σ ha)
      (piApplyPath_reindex_val sq.u τ σ ha) (piApplyPath_reindex_val sq.d τ σ ha)
    · exact piCorner_reindex_heq τ σ ha sq.lu
    · exact piCorner_reindex_heq τ σ ha sq.ru
    · exact piCorner_reindex_heq τ σ ha sq.ld
    · exact piCorner_reindex_heq τ σ ha sq.rd

end Papers.arxiv_2511_21209
