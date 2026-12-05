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

public import Papers.arxiv_2511_21209.QuadFill

/-!
# Heterogeneous `SqPFill` for Path Types: Section 4.4.4

This module formalizes Theorem 4.16 (`SqPFill-Path`) of `arXiv:2511.21209` (Figures 24–25):
given a Kan square of types `A` satisfying `SqPFill` and global sections `a₀, a₁ : Tm A`,
the square of path types `Path A a₀ a₁` satisfies `SqPFill`. The four vertical side faces of
Figure 24 are constructed via `quadFill` (Lemma 4.17) on vertically constant quadrilaterals
`quadMap ⊥ ⊥ i j ⊥ ⊥ i j = weaken (n + 1) ≫ coeLine ⊥ ⊥ i j`, and the top face is obtained by a
single `KanType.compSquare` on top of the constant bottom square `lu`.

## Main results

* `Papers.arxiv_2511_21209.sqPFill_path` (**Theorem 4.16**, `SqPFill-Path`): `SqPFill` for
  path types `pathDep A a₀ a₁`.
-/

public section

namespace Papers.arxiv_2511_21209

open CategoryTheory Opposite KanType

universe u v

/-! ### Face-Weakening and Constant-to-Identity Homotopy Identities -/

private theorem faceL_comp_weaken_succ (n : ℕ) :
    CubeHom.faceL n ≫ CubeHom.weaken (n + 1) = CubeHom.weaken n ≫ CubeHom.inst0 n := by
  rw [CubeHom.faceL_eq_lift_inst0, CubeHom.lift_comp_weaken]

private theorem faceR_comp_weaken_succ (n : ℕ) :
    CubeHom.faceR n ≫ CubeHom.weaken (n + 1) = CubeHom.weaken n ≫ CubeHom.inst1 n := by
  rw [CubeHom.faceR_eq_lift_inst1, CubeHom.lift_comp_weaken]

private theorem faceU_comp_weaken_succ (n : ℕ) :
    CubeHom.faceU n ≫ CubeHom.weaken (n + 1) = 𝟙 (CubeCat.mk (n + 1)) := by
  rw [CubeHom.faceU_eq_inst0, CubeHom.inst_comp_weaken]

private theorem faceD_comp_weaken_succ (n : ℕ) :
    CubeHom.faceD n ≫ CubeHom.weaken (n + 1) = 𝟙 (CubeCat.mk (n + 1)) := by
  rw [CubeHom.faceD_eq_inst1, CubeHom.inst_comp_weaken]

private theorem inst2_comp_weaken_succ {n : ℕ} (r s : FreeDeMorgan n) :
    CubeHom.inst2 r s ≫ CubeHom.weaken (n + 1) = CubeHom.inst r := by
  rw [CubeHom.inst2_eq_snoc2, ← CubeHom.snoc_snoc_eq_snoc2, CubeHom.snoc_comp_weaken,
    ← CubeHom.inst_comp_lift, CubeHom.lift_id, Category.comp_id]

/-- Constant-at-`(⊥, ⊥)` to identity homotopy for Figure 24. -/
private abbrev constToId (n : ℕ) : CubeCat.mk (n + 3) ⟶ CubeCat.mk (n + 2) :=
  quadToId (⊥ : FreeDeMorgan n) ⊥ ⊥ ⊥ ⊥ ⊥ ⊥ ⊥

private theorem constToId_inst0 (n : ℕ) :
    CubeHom.inst0 (n + 2) ≫ constToId n =
      CubeHom.weaken2 n ≫ CubeHom.inst2 (⊥ : FreeDeMorgan n) ⊥ := by
  rw [constToId, inst0_comp_quadToId, CubeHom.quadMap_const]

private theorem constToId_inst1 (n : ℕ) :
    CubeHom.inst1 (n + 2) ≫ constToId n = 𝟙 (CubeCat.mk (n + 2)) :=
  inst1_comp_quadToId ⊥ ⊥ ⊥ ⊥ ⊥ ⊥ ⊥ ⊥

private theorem lift_lift2_comp_constToId {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) :
    CubeHom.lift (CubeHom.lift2 σ) ≫ constToId n = constToId m ≫ CubeHom.lift2 σ := by
  have h := lift_lift2_comp_quadToId σ (⊥ : FreeDeMorgan n) ⊥ ⊥ ⊥ ⊥ ⊥ ⊥ ⊥
  rw [CubeHom.eval_bot] at h
  exact h

private theorem lift_face_comp_constToId {n : ℕ}
    (f : CubeCat.mk (n + 1) ⟶ CubeCat.mk (n + 2))
    (hf : f ≫ CubeHom.weaken2 n = CubeHom.weaken n) :
    CubeHom.lift f ≫ constToId n =
      CubeHom.coeLine ⊥ ⊥ (f.toFun (Fin.last n).castSucc) (f.toFun (Fin.last (n + 1))) ≫
        CubeHom.lift2 (CubeHom.weaken n) :=
  lift_face_comp_quadToId_bot f hf

private theorem restrict_lift_face_constToId {Γ : CubicalSet.{u}} {n : ℕ}
    (γ : Γ.obj (op ⟨n⟩)) (f : CubeCat.mk (n + 1) ⟶ CubeCat.mk (n + 2))
    (hf : f ≫ CubeHom.weaken2 n = CubeHom.weaken n) :
    CubicalSet.restrict (CubeHom.coeLine ⊥ ⊥
        (f.toFun (Fin.last n).castSucc) (f.toFun (Fin.last (n + 1))))
        (CubicalSet.sqCtx (CubicalSet.restrict (CubeHom.weaken n) γ)) =
      CubicalSet.restrict (CubeHom.lift f)
        (CubicalSet.restrict (constToId n) (CubicalSet.sqCtx γ)) := by
  rw [← CubicalSet.map_lift2_sqCtx, ← CubicalSet.restrict_comp, ← lift_face_comp_constToId f hf,
    CubicalSet.restrict_comp]

/-! ### Vertical Side Bridge via `QuadFill` (Figure 25) -/

private theorem tm_app_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    (a : DepPresheaf.Tm A) {n : ℕ} {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂) :
    a.app γ₁ ≍ a.app γ₂ := by
  subst hγ; exact HEq.rfl

private theorem path_val_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {a₀ a₁ : DepPresheaf.Tm A} {n : ℕ} {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂)
    {p₁ : (pathDep A a₀ a₁).obj γ₁} {p₂ : (pathDep A a₀ a₁).obj γ₂} (hp : p₁ ≍ p₂) :
    p₁.val ≍ p₂.val := by
  subst hγ; cases hp; exact HEq.rfl

private theorem quad_vert_inst2_bot {Γ : CubicalSet.{u}} {m : ℕ}
    (γ : Γ.obj (op ⟨m⟩)) (i j s : FreeDeMorgan m) :
    CubicalSet.restrict (CubeHom.inst2 ⊥ s)
        (CubicalSet.restrict (CubeHom.quadMap ⊥ ⊥ i j ⊥ ⊥ i j) (CubicalSet.sqCtx γ)) =
      CubicalSet.restrict (CubeHom.inst2 ⊥ ⊥) (CubicalSet.sqCtx γ) := by
  rw [← CubicalSet.restrict_comp, CubeHom.quadMap_const_vert, ← Category.assoc,
    inst2_comp_weaken_succ, CubeHom.inst0_comp_coeLine]

private theorem quad_vert_inst2_top {Γ : CubicalSet.{u}} {m : ℕ}
    (γ : Γ.obj (op ⟨m⟩)) (i j s : FreeDeMorgan m) :
    CubicalSet.restrict (CubeHom.inst2 ⊤ s)
        (CubicalSet.restrict (CubeHom.quadMap ⊥ ⊥ i j ⊥ ⊥ i j) (CubicalSet.sqCtx γ)) =
      CubicalSet.restrict (CubeHom.inst2 i j) (CubicalSet.sqCtx γ) := by
  rw [← CubicalSet.restrict_comp, CubeHom.quadMap_const_vert, ← Category.assoc,
    inst2_comp_weaken_succ, CubeHom.inst1_comp_coeLine]

private theorem quad_vert_faceL {Γ : CubicalSet.{u}} {m : ℕ}
    (γ : Γ.obj (op ⟨m⟩)) (i j : FreeDeMorgan m) :
    CubicalSet.restrict (CubeHom.weaken m)
        (CubicalSet.restrict (CubeHom.inst2 ⊥ ⊥) (CubicalSet.sqCtx γ)) =
      CubicalSet.restrict (CubeHom.faceL m)
        (CubicalSet.restrict (CubeHom.quadMap ⊥ ⊥ i j ⊥ ⊥ i j) (CubicalSet.sqCtx γ)) := by
  rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.quadMap_const_vert,
    ← Category.assoc, faceL_comp_weaken_succ, Category.assoc, CubeHom.inst0_comp_coeLine]

private theorem quad_vert_faceR {Γ : CubicalSet.{u}} {m : ℕ}
    (γ : Γ.obj (op ⟨m⟩)) (i j : FreeDeMorgan m) :
    CubicalSet.restrict (CubeHom.weaken m)
        (CubicalSet.restrict (CubeHom.inst2 i j) (CubicalSet.sqCtx γ)) =
      CubicalSet.restrict (CubeHom.faceR m)
        (CubicalSet.restrict (CubeHom.quadMap ⊥ ⊥ i j ⊥ ⊥ i j) (CubicalSet.sqCtx γ)) := by
  rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.quadMap_const_vert,
    ← Category.assoc, faceR_comp_weaken_succ, Category.assoc, CubeHom.inst1_comp_coeLine]

private theorem quad_vert_faceU {Γ : CubicalSet.{u}} {m : ℕ}
    (γ : Γ.obj (op ⟨m⟩)) (i j : FreeDeMorgan m) :
    CubicalSet.restrict (CubeHom.faceU m)
        (CubicalSet.restrict (CubeHom.quadMap ⊥ ⊥ i j ⊥ ⊥ i j) (CubicalSet.sqCtx γ)) =
      CubicalSet.restrict (CubeHom.coeLine ⊥ ⊥ i j) (CubicalSet.sqCtx γ) := by
  rw [← CubicalSet.restrict_comp, CubeHom.quadMap_const_vert, ← Category.assoc,
    faceU_comp_weaken_succ, Category.id_comp]

private theorem quad_vert_faceD {Γ : CubicalSet.{u}} {m : ℕ}
    (γ : Γ.obj (op ⟨m⟩)) (i j : FreeDeMorgan m) :
    CubicalSet.restrict (CubeHom.faceD m)
        (CubicalSet.restrict (CubeHom.quadMap ⊥ ⊥ i j ⊥ ⊥ i j) (CubicalSet.sqCtx γ)) =
      CubicalSet.restrict (CubeHom.coeLine ⊥ ⊥ i j) (CubicalSet.sqCtx γ) := by
  rw [← CubicalSet.restrict_comp, CubeHom.quadMap_const_vert, ← Category.assoc,
    faceD_comp_weaken_succ, Category.id_comp]

private theorem quad_vert_body {Γ : CubicalSet.{u}} {m : ℕ}
    (γ : Γ.obj (op ⟨m⟩)) (i j : FreeDeMorgan m) :
    CubicalSet.restrict (CubeHom.quadMap ⊥ ⊥ i j ⊥ ⊥ i j) (CubicalSet.sqCtx γ) =
      CubicalSet.restrict (CubeHom.weaken (m + 1))
        (CubicalSet.restrict (CubeHom.coeLine ⊥ ⊥ i j) (CubicalSet.sqCtx γ)) := by
  rw [← CubicalSet.restrict_comp, CubeHom.quadMap_const_vert]

/-- Hollow quadrilateral in `A` representing Figure 25 between two paths `p₀` at `(⊥, ⊥)` and
`p₁` at `(i, j)`. -/
private def pathBridgeQuad {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ.timesI2)
    (a₀ a₁ : DepPresheaf.Tm A) {m : ℕ} (γ : Γ.obj (op ⟨m⟩)) (i j : FreeDeMorgan m)
    (p₀ : (pathDep A a₀ a₁).obj (CubicalSet.restrict (CubeHom.inst2 ⊥ ⊥) (CubicalSet.sqCtx γ)))
    (p₁ : (pathDep A a₀ a₁).obj (CubicalSet.restrict (CubeHom.inst2 i j) (CubicalSet.sqCtx γ))) :
    HollowSquare A
      (CubicalSet.restrict (CubeHom.quadMap ⊥ ⊥ i j ⊥ ⊥ i j) (CubicalSet.sqCtx γ)) where
  lu := a₀.app _
  ru := a₀.app _
  ld := a₁.app _
  rd := a₁.app _
  l := A.castObj (quad_vert_faceL γ i j) p₀.val
  r := A.castObj (quad_vert_faceR γ i j) p₁.val
  u := a₀.app _
  d := a₁.app _
  l_at0 := HEq.trans (A.subst_castObj_heq (CubeHom.inst0 m) _ _)
    (HEq.trans p₀.at0 (tm_app_heq a₀ (quad_vert_inst2_bot γ i j ⊥).symm))
  l_at1 := HEq.trans (A.subst_castObj_heq (CubeHom.inst1 m) _ _)
    (HEq.trans p₀.at1 (tm_app_heq a₁ (quad_vert_inst2_bot γ i j ⊤).symm))
  r_at0 := HEq.trans (A.subst_castObj_heq (CubeHom.inst0 m) _ _)
    (HEq.trans p₁.at0 (tm_app_heq a₀ (quad_vert_inst2_top γ i j ⊥).symm))
  r_at1 := HEq.trans (A.subst_castObj_heq (CubeHom.inst1 m) _ _)
    (HEq.trans p₁.at1 (tm_app_heq a₁ (quad_vert_inst2_top γ i j ⊤).symm))
  u_at0 := by rw [a₀.natural]; exact tm_app_heq a₀ (by
    rw [← CubicalSet.restrict_comp, CubeHom.inst0_comp_faceU])
  u_at1 := by rw [a₀.natural]; exact tm_app_heq a₀ (by
    rw [← CubicalSet.restrict_comp, CubeHom.inst1_comp_faceU])
  d_at0 := by rw [a₁.natural]; exact tm_app_heq a₁ (by
    rw [← CubicalSet.restrict_comp, CubeHom.inst0_comp_faceD])
  d_at1 := by rw [a₁.natural]; exact tm_app_heq a₁ (by
    rw [← CubicalSet.restrict_comp, CubeHom.inst1_comp_faceD])

/-- Constructing a heterogeneous path in `pathDep A a₀ a₁` along `coeLine ⊥ ⊥ i j` via `quadFill`
(Figure 25 of `arXiv:2511.21209`). -/
private def pathPBridge {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ.timesI2)
    (a₀ a₁ : DepPresheaf.Tm A.toDepPresheaf) (hA : SqPFill A.toDepPresheaf) {m : ℕ}
    (γ : Γ.obj (op ⟨m⟩)) (i j : FreeDeMorgan m)
    (p₀ : (pathDep A.toDepPresheaf a₀ a₁).obj
      (CubicalSet.restrict (CubeHom.inst2 ⊥ ⊥) (CubicalSet.sqCtx γ)))
    (p₁ : (pathDep A.toDepPresheaf a₀ a₁).obj
      (CubicalSet.restrict (CubeHom.inst2 i j) (CubicalSet.sqCtx γ))) :
    PathP (pathDep A.toDepPresheaf a₀ a₁)
      (CubicalSet.restrict (CubeHom.coeLine ⊥ ⊥ i j) (CubicalSet.sqCtx γ))
      ((pathDep A.toDepPresheaf a₀ a₁).castObj (by
        rw [← CubicalSet.restrict_comp, CubeHom.inst0_comp_coeLine]) p₀)
      ((pathDep A.toDepPresheaf a₀ a₁).castObj (by
        rw [← CubicalSet.restrict_comp, CubeHom.inst1_comp_coeLine]) p₁) :=
  let qsq := pathBridgeQuad A.toDepPresheaf a₀ a₁ γ i j p₀ p₁
  let f := quadFill A hA γ ⊥ ⊥ i j ⊥ ⊥ i j qsq
  let valPath : (pathDep A.toDepPresheaf a₀ a₁).obj
      (CubicalSet.restrict (CubeHom.coeLine ⊥ ⊥ i j) (CubicalSet.sqCtx γ)) :=
    { val := A.toDepPresheaf.castObj (quad_vert_body γ i j) f.val
      at0 := by
        refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.inst0 (m + 1)) _ _) ?_
        refine HEq.trans (A.subst_heq (CubeHom.faceU_eq_inst0 m).symm rfl HEq.rfl) ?_
        rw [f.atU]
        exact tm_app_heq a₀ (quad_vert_faceU γ i j)
      at1 := by
        refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.inst1 (m + 1)) _ _) ?_
        refine HEq.trans (A.subst_heq (CubeHom.faceD_eq_inst1 m).symm rfl HEq.rfl) ?_
        rw [f.atD]
        exact tm_app_heq a₁ (quad_vert_faceD γ i j) }
  { val := valPath
    at0 := eq_of_heq (by
      refine HEq.symm (HEq.trans ((pathDep A.toDepPresheaf a₀ a₁).castObj_heq _ _) ?_)
      refine HEq.symm (Path.heq_of_val_heq (by
        rw [← CubicalSet.restrict_comp, CubeHom.inst0_comp_coeLine])
        (tm_app_heq a₀ (by rw [← CubicalSet.restrict_comp, CubeHom.inst0_comp_coeLine]))
        (tm_app_heq a₁ (by rw [← CubicalSet.restrict_comp, CubeHom.inst0_comp_coeLine])) ?_)
      refine HEq.trans (valPath.subst_val_heq (CubeHom.inst0 m)) ?_
      refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.lift (CubeHom.inst0 m)) _ _) ?_
      refine HEq.trans (A.subst_heq (CubeHom.faceL_eq_lift_inst0 m).symm rfl HEq.rfl) ?_
      rw [f.atL]
      exact A.toDepPresheaf.castObj_heq _ _)
    at1 := eq_of_heq (by
      refine HEq.symm (HEq.trans ((pathDep A.toDepPresheaf a₀ a₁).castObj_heq _ _) ?_)
      refine HEq.symm (Path.heq_of_val_heq (by
        rw [← CubicalSet.restrict_comp, CubeHom.inst1_comp_coeLine])
        (tm_app_heq a₀ (by rw [← CubicalSet.restrict_comp, CubeHom.inst1_comp_coeLine]))
        (tm_app_heq a₁ (by rw [← CubicalSet.restrict_comp, CubeHom.inst1_comp_coeLine])) ?_)
      refine HEq.trans (valPath.subst_val_heq (CubeHom.inst1 m)) ?_
      refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.lift (CubeHom.inst1 m)) _ _) ?_
      refine HEq.trans (A.subst_heq (CubeHom.faceR_eq_lift_inst1 m).symm rfl HEq.rfl) ?_
      rw [f.atR]
      exact A.toDepPresheaf.castObj_heq _ _) }

/-- Naturality of `pathPBridge` under cube substitutions `σ : k ⟶ m`. -/
private theorem subst_pathPBridge {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ.timesI2)
    (a₀ a₁ : DepPresheaf.Tm A.toDepPresheaf) (hA : SqPFill A.toDepPresheaf) {k m : ℕ}
    (σ : CubeCat.mk k ⟶ CubeCat.mk m) (γ : Γ.obj (op ⟨m⟩)) (i j : FreeDeMorgan m)
    (p₀ : (pathDep A.toDepPresheaf a₀ a₁).obj
      (CubicalSet.restrict (CubeHom.inst2 ⊥ ⊥) (CubicalSet.sqCtx γ)))
    (p₁ : (pathDep A.toDepPresheaf a₀ a₁).obj
      (CubicalSet.restrict (CubeHom.inst2 i j) (CubicalSet.sqCtx γ)))
    (p₀' : (pathDep A.toDepPresheaf a₀ a₁).obj
      (CubicalSet.restrict (CubeHom.inst2 ⊥ ⊥) (CubicalSet.sqCtx (CubicalSet.restrict σ γ))))
    (p₁' : (pathDep A.toDepPresheaf a₀ a₁).obj
      (CubicalSet.restrict (CubeHom.inst2 (CubeHom.eval σ i) (CubeHom.eval σ j))
        (CubicalSet.sqCtx (CubicalSet.restrict σ γ))))
    (hp₀ : (pathDep A.toDepPresheaf a₀ a₁).subst σ p₀ ≍ p₀')
    (hp₁ : (pathDep A.toDepPresheaf a₀ a₁).subst σ p₁ ≍ p₁') :
    (pathDep A.toDepPresheaf a₀ a₁).subst (CubeHom.lift σ)
        (pathPBridge A a₀ a₁ hA γ i j p₀ p₁).val ≍
      (pathPBridge A a₀ a₁ hA (CubicalSet.restrict σ γ)
        (CubeHom.eval σ i) (CubeHom.eval σ j) p₀' p₁').val := by
  have hctx : CubicalSet.restrict (CubeHom.lift σ)
      (CubicalSet.restrict (CubeHom.coeLine ⊥ ⊥ i j) (CubicalSet.sqCtx γ)) =
      CubicalSet.restrict (CubeHom.coeLine ⊥ ⊥ (CubeHom.eval σ i) (CubeHom.eval σ j))
        (CubicalSet.sqCtx (CubicalSet.restrict σ γ)) := by
    rw [← CubicalSet.restrict_comp, CubeHom.lift_comp_coeLine, CubeHom.eval_bot,
      CubicalSet.restrict_comp, CubicalSet.map_lift2_sqCtx]
  refine Path.heq_of_val_heq hctx (tm_app_heq a₀ hctx) (tm_app_heq a₁ hctx) ?_
  unfold pathPBridge
  dsimp only
  refine HEq.trans (Path.subst_val_heq (CubeHom.lift σ) _) ?_
  refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.lift (CubeHom.lift σ)) _ _) ?_
  refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
  refine HEq.symm ?_
  have hq := subst_quadFill A hA σ γ ⊥ ⊥ i j ⊥ ⊥ i j
    (pathBridgeQuad A.toDepPresheaf a₀ a₁ γ i j p₀ p₁) _ rfl
  have hq' : A.subst (CubeHom.lift2 σ)
      (quadFill A hA γ ⊥ ⊥ i j ⊥ ⊥ i j
        (pathBridgeQuad A.toDepPresheaf a₀ a₁ γ i j p₀ p₁)).val ≍
      (quadFill A hA (CubicalSet.restrict σ γ) ⊥ ⊥ (CubeHom.eval σ i) (CubeHom.eval σ j)
        ⊥ ⊥ (CubeHom.eval σ i) (CubeHom.eval σ j)
        (pathBridgeQuad A.toDepPresheaf a₀ a₁ (CubicalSet.restrict σ γ)
          (CubeHom.eval σ i) (CubeHom.eval σ j) p₀' p₁')).val := by
    refine HEq.trans hq ?_
    have hcongr : ∀ {b₁ b₂ : FreeDeMorgan k} (hb : b₁ = b₂)
        {sq₁ : HollowSquare A.toDepPresheaf (CubicalSet.restrict
          (CubeHom.quadMap b₁ b₁ (CubeHom.eval σ i) (CubeHom.eval σ j)
            b₁ b₁ (CubeHom.eval σ i) (CubeHom.eval σ j))
          (CubicalSet.sqCtx (CubicalSet.restrict σ γ)))}
        {sq₂ : HollowSquare A.toDepPresheaf (CubicalSet.restrict
          (CubeHom.quadMap b₂ b₂ (CubeHom.eval σ i) (CubeHom.eval σ j)
            b₂ b₂ (CubeHom.eval σ i) (CubeHom.eval σ j))
          (CubicalSet.sqCtx (CubicalSet.restrict σ γ)))}
        (hsq : sq₁ ≍ sq₂),
        (quadFill A hA (CubicalSet.restrict σ γ) b₁ b₁ (CubeHom.eval σ i) (CubeHom.eval σ j)
          b₁ b₁ (CubeHom.eval σ i) (CubeHom.eval σ j) sq₁).val ≍
        (quadFill A hA (CubicalSet.restrict σ γ) b₂ b₂ (CubeHom.eval σ i) (CubeHom.eval σ j)
          b₂ b₂ (CubeHom.eval σ i) (CubeHom.eval σ j) sq₂).val := by
      rintro _ _ rfl _ _ hsq; cases hsq; exact HEq.rfl
    refine hcongr (CubeHom.eval_bot σ) ?_
    have hqctx : CubicalSet.restrict
        (CubeHom.quadMap (CubeHom.eval σ ⊥) (CubeHom.eval σ ⊥)
          (CubeHom.eval σ i) (CubeHom.eval σ j)
          (CubeHom.eval σ ⊥) (CubeHom.eval σ ⊥)
          (CubeHom.eval σ i) (CubeHom.eval σ j))
        (CubicalSet.sqCtx (CubicalSet.restrict σ γ)) =
        CubicalSet.restrict
          (CubeHom.quadMap ⊥ ⊥ (CubeHom.eval σ i) (CubeHom.eval σ j)
            ⊥ ⊥ (CubeHom.eval σ i) (CubeHom.eval σ j))
          (CubicalSet.sqCtx (CubicalSet.restrict σ γ)) := by
      rw [CubeHom.eval_bot]
    refine HollowSquare.heq_of_fields hqctx
      (HEq.trans (HollowSquare.castCtx_lu_heq _ _) (HEq.trans (HollowSquare.subst_lu_heq σ _) (by
        dsimp only [pathBridgeQuad]; rw [a₀.natural]; exact tm_app_heq a₀ (by
          rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp,
            CubeHom.comp_inst2, CubeHom.eval_bot, ← CubeHom.inst2_comp_lift2, Category.assoc,
            CubeHom.lift2_comp_quadMap, CubeHom.eval_bot, ← Category.assoc,
            CubicalSet.restrict_comp, CubicalSet.restrict_comp, CubicalSet.map_lift2_sqCtx]))))
      (HEq.trans (HollowSquare.castCtx_ru_heq _ _) (HEq.trans (HollowSquare.subst_ru_heq σ _) (by
        dsimp only [pathBridgeQuad]; rw [a₀.natural]; exact tm_app_heq a₀ (by
          rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp,
            CubeHom.comp_inst2, CubeHom.eval_top, CubeHom.eval_bot, ← CubeHom.inst2_comp_lift2,
            Category.assoc, CubeHom.lift2_comp_quadMap, CubeHom.eval_bot, ← Category.assoc,
            CubicalSet.restrict_comp, CubicalSet.restrict_comp, CubicalSet.map_lift2_sqCtx]))))
      (HEq.trans (HollowSquare.castCtx_ld_heq _ _) (HEq.trans (HollowSquare.subst_ld_heq σ _) (by
        dsimp only [pathBridgeQuad]; rw [a₁.natural]; exact tm_app_heq a₁ (by
          rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp,
            CubeHom.comp_inst2, CubeHom.eval_bot, CubeHom.eval_top, ← CubeHom.inst2_comp_lift2,
            Category.assoc, CubeHom.lift2_comp_quadMap, CubeHom.eval_bot, ← Category.assoc,
            CubicalSet.restrict_comp, CubicalSet.restrict_comp, CubicalSet.map_lift2_sqCtx]))))
      (HEq.trans (HollowSquare.castCtx_rd_heq _ _) (HEq.trans (HollowSquare.subst_rd_heq σ _) (by
        dsimp only [pathBridgeQuad]; rw [a₁.natural]; exact tm_app_heq a₁ (by
          rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp,
            CubeHom.comp_inst2, CubeHom.eval_top, ← CubeHom.inst2_comp_lift2, Category.assoc,
            CubeHom.lift2_comp_quadMap, CubeHom.eval_bot, ← Category.assoc,
            CubicalSet.restrict_comp, CubicalSet.restrict_comp, CubicalSet.map_lift2_sqCtx]))))
      (HEq.trans (HollowSquare.castCtx_l_heq _ _) (HEq.trans (HollowSquare.subst_l_heq σ _)
        (HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.lift σ) _ _)
          (HEq.trans (p₀.subst_val_heq σ).symm
            (HEq.trans (path_val_heq (by
              rw [← CubicalSet.restrict_comp, CubeHom.comp_inst2, CubeHom.eval_bot,
                ← CubeHom.inst2_comp_lift2, CubicalSet.restrict_comp, CubicalSet.map_lift2_sqCtx])
              hp₀) (A.toDepPresheaf.castObj_heq _ _).symm)))))
      (HEq.trans (HollowSquare.castCtx_r_heq _ _) (HEq.trans (HollowSquare.subst_r_heq σ _)
        (HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.lift σ) _ _)
          (HEq.trans (p₁.subst_val_heq σ).symm
            (HEq.trans (path_val_heq (by
              rw [← CubicalSet.restrict_comp, CubeHom.comp_inst2,
                ← CubeHom.inst2_comp_lift2, CubicalSet.restrict_comp, CubicalSet.map_lift2_sqCtx])
              hp₁) (A.toDepPresheaf.castObj_heq _ _).symm)))))
      (HEq.trans (HollowSquare.castCtx_u_heq _ _) (HEq.trans (HollowSquare.subst_u_heq σ _) (by
        dsimp only [pathBridgeQuad]; rw [a₀.natural]; exact tm_app_heq a₀ (by
          rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp,
            ← CubeHom.faceU_comp_lift2, Category.assoc, CubeHom.lift2_comp_quadMap,
            CubeHom.eval_bot, ← Category.assoc, CubicalSet.restrict_comp, CubicalSet.restrict_comp,
            CubicalSet.map_lift2_sqCtx]))))
      (HEq.trans (HollowSquare.castCtx_d_heq _ _) (HEq.trans (HollowSquare.subst_d_heq σ _) (by
        dsimp only [pathBridgeQuad]; rw [a₁.natural]; exact tm_app_heq a₁ (by
          rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp,
            ← CubeHom.faceD_comp_lift2, Category.assoc, CubeHom.lift2_comp_quadMap,
            CubeHom.eval_bot, ← Category.assoc, CubicalSet.restrict_comp, CubicalSet.restrict_comp,
            CubicalSet.map_lift2_sqCtx]))))
  exact HEq.trans (A.subst_heq (CubeHom.lift2_eq σ).symm rfl HEq.rfl) hq'

/-- Casting a `PathP` along an equality of context lines. -/
private def pathPCastCtx {Γ : CubicalSet.{u}} {B : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ₁ γ₂ : Γ.obj (op ⟨n + 1⟩)} (hγ : γ₁ = γ₂)
    {x : B.obj (CubicalSet.restrict (CubeHom.inst0 n) γ₁)}
    {y : B.obj (CubicalSet.restrict (CubeHom.inst1 n) γ₁)}
    (p : PathP B γ₁ x y) :
    PathP B γ₂
      (B.castObj (congrArg (CubicalSet.restrict (CubeHom.inst0 n)) hγ) x)
      (B.castObj (congrArg (CubicalSet.restrict (CubeHom.inst1 n)) hγ) y) where
  val := B.castObj hγ p.val
  at0 := eq_of_heq (HEq.trans (B.subst_castObj_heq (CubeHom.inst0 n) hγ p.val)
    (HEq.trans (heq_of_eq p.at0) (B.castObj_heq _ _).symm))
  at1 := eq_of_heq (HEq.trans (B.subst_castObj_heq (CubeHom.inst1 n) hγ p.val)
    (HEq.trans (heq_of_eq p.at1) (B.castObj_heq _ _).symm))

private theorem restrict_weaken_inst2_bot {Γ : CubicalSet.{u}} {n : ℕ} (γ : Γ.obj (op ⟨n⟩)) :
    CubicalSet.restrict (CubeHom.weaken n)
        (CubicalSet.restrict (CubeHom.inst2 ⊥ ⊥) (CubicalSet.sqCtx γ)) =
      CubicalSet.restrict (CubeHom.inst2 ⊥ ⊥)
        (CubicalSet.sqCtx (CubicalSet.restrict (CubeHom.weaken n) γ)) := by
  rw [← CubicalSet.restrict_comp, CubeHom.comp_inst2, CubeHom.eval_bot,
    ← CubeHom.inst2_comp_lift2, CubicalSet.restrict_comp, CubicalSet.map_lift2_sqCtx]

private theorem restrict_face_eq_inst2_weaken {Γ : CubicalSet.{u}} {n : ℕ} (γ : Γ.obj (op ⟨n⟩))
    (f : CubeCat.mk (n + 1) ⟶ CubeCat.mk (n + 2))
    (hf : f ≫ CubeHom.weaken2 n = CubeHom.weaken n) :
    CubicalSet.restrict f (CubicalSet.sqCtx γ) =
      CubicalSet.restrict (CubeHom.inst2 (f.toFun (Fin.last n).castSucc)
          (f.toFun (Fin.last (n + 1))))
        (CubicalSet.sqCtx (CubicalSet.restrict (CubeHom.weaken n) γ)) := by
  rw [← CubicalSet.map_lift2_sqCtx, ← CubicalSet.restrict_comp, CubeHom.inst2_comp_lift2, ← hf,
    ← CubeHom.eq_snoc2_weaken2 f]

private theorem restrict_inst0_lift_face_constToId {Γ : CubicalSet.{u}} {n : ℕ}
    (γ : Γ.obj (op ⟨n⟩)) (f : CubeCat.mk (n + 1) ⟶ CubeCat.mk (n + 2))
    (hf : f ≫ CubeHom.weaken2 n = CubeHom.weaken n) :
    CubicalSet.restrict (CubeHom.weaken n)
        (CubicalSet.restrict (CubeHom.inst2 ⊥ ⊥) (CubicalSet.sqCtx γ)) =
      CubicalSet.restrict (CubeHom.inst0 (n + 1))
        (CubicalSet.restrict (CubeHom.lift f)
          (CubicalSet.restrict (constToId n) (CubicalSet.sqCtx γ))) := by
  conv_rhs =>
    rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.inst_comp_lift,
      ← CubeHom.eval_bot f, ← CubeHom.comp_inst, Category.assoc, constToId_inst0,
      ← Category.assoc, hf, CubicalSet.restrict_comp]

private theorem restrict_inst1_lift_face_constToId {Γ : CubicalSet.{u}} {n : ℕ}
    (γ : Γ.obj (op ⟨n⟩)) (f : CubeCat.mk (n + 1) ⟶ CubeCat.mk (n + 2)) :
    CubicalSet.restrict f (CubicalSet.sqCtx γ) =
      CubicalSet.restrict (CubeHom.inst1 (n + 1))
        (CubicalSet.restrict (CubeHom.lift f)
          (CubicalSet.restrict (constToId n) (CubicalSet.sqCtx γ))) := by
  rw [← CubicalSet.restrict_comp (CubeHom.inst1 (n + 1)), ← CubicalSet.restrict_comp,
    CubeHom.inst_comp_lift, ← CubeHom.eval_top f, ← CubeHom.comp_inst, Category.assoc,
    constToId_inst1, Category.comp_id]

/-- Constructing one vertical side wall of Figure 24 for a face `f ∈ {faceL, faceR, faceU, faceD}`
using `pathPBridge` (`quadFill`). -/
private def pathSqSide {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ.timesI2)
    (a₀ a₁ : DepPresheaf.Tm A.toDepPresheaf) (hA : SqPFill A.toDepPresheaf) {n : ℕ}
    (γ : Γ.obj (op ⟨n⟩)) (f : CubeCat.mk (n + 1) ⟶ CubeCat.mk (n + 2))
    (hf : f ≫ CubeHom.weaken2 n = CubeHom.weaken n)
    (lu : (pathDep A.toDepPresheaf a₀ a₁).obj
      (CubicalSet.restrict (CubeHom.inst2 ⊥ ⊥) (CubicalSet.sqCtx γ)))
    (e : (pathDep A.toDepPresheaf a₀ a₁).obj (CubicalSet.restrict f (CubicalSet.sqCtx γ))) :
    PathP (pathDep A.toDepPresheaf a₀ a₁)
      (CubicalSet.restrict (CubeHom.lift f)
        (CubicalSet.restrict (constToId n) (CubicalSet.sqCtx γ)))
      ((pathDep A.toDepPresheaf a₀ a₁).castObj (restrict_inst0_lift_face_constToId γ f hf)
        ((pathDep A.toDepPresheaf a₀ a₁).subst (CubeHom.weaken n) lu))
      ((pathDep A.toDepPresheaf a₀ a₁).castObj (restrict_inst1_lift_face_constToId γ f) e) :=
  let P := pathDep A.toDepPresheaf a₀ a₁
  let γ' := CubicalSet.restrict (CubeHom.weaken n) γ
  let i := f.toFun (Fin.last n).castSucc
  let j := f.toFun (Fin.last (n + 1))
  let p₀ : P.obj (CubicalSet.restrict (CubeHom.inst2 ⊥ ⊥) (CubicalSet.sqCtx γ')) :=
    P.castObj (restrict_weaken_inst2_bot γ) (P.subst (CubeHom.weaken n) lu)
  let p₁ : P.obj (CubicalSet.restrict (CubeHom.inst2 i j) (CubicalSet.sqCtx γ')) :=
    P.castObj (restrict_face_eq_inst2_weaken γ f hf) e
  let q := pathPCastCtx (restrict_lift_face_constToId γ f hf)
    (pathPBridge A a₀ a₁ hA γ' i j p₀ p₁)
  { val := q.val
    at0 := eq_of_heq (HEq.trans (heq_of_eq q.at0) (HEq.trans (P.castObj_heq _ _)
      (HEq.trans (P.castObj_heq _ _) (HEq.trans (P.castObj_heq _ _) (P.castObj_heq _ _).symm))))
    at1 := eq_of_heq (HEq.trans (heq_of_eq q.at1) (HEq.trans (P.castObj_heq _ _)
      (HEq.trans (P.castObj_heq _ _) (HEq.trans (P.castObj_heq _ _) (P.castObj_heq _ _).symm)))) }

private theorem pathSqSide_corner {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ.timesI2)
    (a₀ a₁ : DepPresheaf.Tm A.toDepPresheaf) (hA : SqPFill A.toDepPresheaf) {n : ℕ}
    (γ : Γ.obj (op ⟨n⟩)) (f : CubeCat.mk (n + 1) ⟶ CubeCat.mk (n + 2))
    (hf : f ≫ CubeHom.weaken2 n = CubeHom.weaken n)
    (τ : CubeCat.mk n ⟶ CubeCat.mk (n + 1)) (hτw : τ ≫ CubeHom.weaken n = 𝟙 (CubeCat.mk n))
    (r s : FreeDeMorgan n) (hcomp : τ ≫ f = CubeHom.inst2 r s)
    (lu : (pathDep A.toDepPresheaf a₀ a₁).obj
      (CubicalSet.restrict (CubeHom.inst2 ⊥ ⊥) (CubicalSet.sqCtx γ)))
    (e : (pathDep A.toDepPresheaf a₀ a₁).obj (CubicalSet.restrict f (CubicalSet.sqCtx γ)))
    (x : (pathDep A.toDepPresheaf a₀ a₁).obj
      (CubicalSet.restrict (CubeHom.inst2 r s) (CubicalSet.sqCtx γ)))
    (he : (pathDep A.toDepPresheaf a₀ a₁).subst τ e ≍ x) :
    (pathDep A.toDepPresheaf a₀ a₁).subst (CubeHom.lift τ)
        (pathSqSide A a₀ a₁ hA γ f hf lu e).val ≍
      (pathPBridge A a₀ a₁ hA γ r s lu x).val := by
  let P := pathDep A.toDepPresheaf a₀ a₁
  unfold pathSqSide pathPCastCtx
  dsimp only
  refine HEq.trans (P.subst_castObj_heq (CubeHom.lift τ) _ _) ?_
  have hγ' : CubicalSet.restrict τ (CubicalSet.restrict (CubeHom.weaken n) γ) = γ := by
    rw [← CubicalSet.restrict_comp, hτw, CubicalSet.restrict_id]
  have hr : CubeHom.eval τ (f.toFun (Fin.last n).castSucc) = r := by
    rw [← CubeHom.comp_toFun, hcomp, ← CubeHom.eval_var, CubeHom.inst2_eq_snoc2,
      CubeHom.snoc2_eval_penult]
  have hs : CubeHom.eval τ (f.toFun (Fin.last (n + 1))) = s := by
    rw [← CubeHom.comp_toFun, hcomp, ← CubeHom.eval_var, CubeHom.inst2_eq_snoc2,
      CubeHom.snoc2_eval_last]
  have hbridge := subst_pathPBridge A a₀ a₁ hA τ (CubicalSet.restrict (CubeHom.weaken n) γ)
    (f.toFun (Fin.last n).castSucc) (f.toFun (Fin.last (n + 1)))
    (P.castObj (restrict_weaken_inst2_bot γ) (P.subst (CubeHom.weaken n) lu))
    (P.castObj (restrict_face_eq_inst2_weaken γ f hf) e)
    (P.castObj (by rw [hγ']) lu)
    (P.castObj (by rw [hγ', hr, hs]) x)
    (by
      refine HEq.trans (P.subst_castObj_heq τ _ _) ?_
      refine HEq.trans (P.subst_comp τ (CubeHom.weaken n) lu).symm ?_
      refine HEq.trans (P.subst_heq hτw rfl HEq.rfl) ?_
      exact HEq.trans (P.subst_id lu) (P.castObj_heq _ _).symm)
    (by
      refine HEq.trans (P.subst_castObj_heq τ _ _) ?_
      exact HEq.trans he (P.castObj_heq _ _).symm)
  refine HEq.trans hbridge ?_
  have hcongr : ∀ {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂) {r₁ r₂ s₁ s₂ : FreeDeMorgan n}
      (hr' : r₁ = r₂) (hs' : s₁ = s₂)
      {q₀ : P.obj (CubicalSet.restrict (CubeHom.inst2 ⊥ ⊥) (CubicalSet.sqCtx γ₁))}
      {q₀' : P.obj (CubicalSet.restrict (CubeHom.inst2 ⊥ ⊥) (CubicalSet.sqCtx γ₂))}
      (hq₀ : q₀ ≍ q₀')
      {q₁ : P.obj (CubicalSet.restrict (CubeHom.inst2 r₁ s₁) (CubicalSet.sqCtx γ₁))}
      {q₁' : P.obj (CubicalSet.restrict (CubeHom.inst2 r₂ s₂) (CubicalSet.sqCtx γ₂))}
      (hq₁ : q₁ ≍ q₁'),
      (pathPBridge A a₀ a₁ hA γ₁ r₁ s₁ q₀ q₁).val ≍
        (pathPBridge A a₀ a₁ hA γ₂ r₂ s₂ q₀' q₁').val := by
    rintro _ _ rfl _ _ _ _ rfl rfl _ _ hq₀ _ _ hq₁; cases hq₀; cases hq₁; exact HEq.rfl
  exact hcongr hγ' hr hs (P.castObj_heq _ _) (P.castObj_heq _ _)

/-! ### Theorem 4.16: `SqPFill` for Path Types (`SqPFill-Path`) -/

/-- **Theorem 4.16** (`SqPFill-Path`, `paper.md` line 624):
If a Kan square of types `A` satisfies `SqPFill`, then for any global sections
`a₀ a₁ : DepPresheaf.Tm A`, the square of path types `pathDep A a₀ a₁` satisfies `SqPFill`. -/
def sqPFill_path {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ.timesI2)
    (a₀ a₁ : DepPresheaf.Tm A.toDepPresheaf) (hA : SqPFill A.toDepPresheaf) :
    SqPFill (pathDep A.toDepPresheaf a₀ a₁) where
  fill {n γ} sq :=
    let P := pathType A a₀ a₁
    let base : P.obj (CubicalSet.restrict (CubeHom.inst0 (n + 2))
        (CubicalSet.restrict (constToId n) (CubicalSet.sqCtx γ))) :=
      P.toDepPresheaf.castObj (by
        rw [← CubicalSet.restrict_comp (CubeHom.inst0 (n + 2)), constToId_inst0,
          CubicalSet.restrict_comp])
        (P.subst (CubeHom.weaken2 n) sq.lu)
    let pl := pathSqSide A a₀ a₁ hA γ (CubeHom.faceL n) (CubeHom.faceL_comp_weaken2 n) sq.lu sq.l
    let pr := pathSqSide A a₀ a₁ hA γ (CubeHom.faceR n) (CubeHom.faceR_comp_weaken2 n) sq.lu sq.r
    let pu := pathSqSide A a₀ a₁ hA γ (CubeHom.faceU n) (CubeHom.faceU_comp_weaken2 n) sq.lu sq.u
    let pd := pathSqSide A a₀ a₁ hA γ (CubeHom.faceD n) (CubeHom.faceD_comp_weaken2 n) sq.lu sq.d
    let mkBase (f : CubeCat.mk (n + 1) ⟶ CubeCat.mk (n + 2))
        (hf : f ≫ CubeHom.weaken2 n = CubeHom.weaken n) :
        P.subst f base ≍ P.toDepPresheaf.castObj (restrict_inst0_lift_face_constToId γ f hf)
          (P.subst (CubeHom.weaken n) sq.lu) :=
      HEq.trans (P.toDepPresheaf.subst_castObj_heq f _ _)
        (HEq.trans (P.subst_comp f (CubeHom.weaken2 n) sq.lu).symm
          (HEq.trans (P.subst_heq hf rfl HEq.rfl) (P.toDepPresheaf.castObj_heq _ _).symm))
    let hbL := mkBase (CubeHom.faceL n) (CubeHom.faceL_comp_weaken2 n)
    let hbR := mkBase (CubeHom.faceR n) (CubeHom.faceR_comp_weaken2 n)
    let hbU := mkBase (CubeHom.faceU n) (CubeHom.faceU_comp_weaken2 n)
    let hbD := mkBase (CubeHom.faceD n) (CubeHom.faceD_comp_weaken2 n)
    let hLU := HEq.trans
      (pathSqSide_corner A a₀ a₁ hA γ (CubeHom.faceL n) (CubeHom.faceL_comp_weaken2 n)
        (CubeHom.inst0 n) (CubeHom.inst_comp_weaken ⊥) ⊥ ⊥ (CubeHom.inst0_comp_faceL n)
        sq.lu sq.l sq.lu sq.l_at0)
      (pathSqSide_corner A a₀ a₁ hA γ (CubeHom.faceU n) (CubeHom.faceU_comp_weaken2 n)
        (CubeHom.inst0 n) (CubeHom.inst_comp_weaken ⊥) ⊥ ⊥ (CubeHom.inst0_comp_faceU n)
        sq.lu sq.u sq.lu sq.u_at0).symm
    let hRU := HEq.trans
      (pathSqSide_corner A a₀ a₁ hA γ (CubeHom.faceR n) (CubeHom.faceR_comp_weaken2 n)
        (CubeHom.inst0 n) (CubeHom.inst_comp_weaken ⊥) ⊤ ⊥ (CubeHom.inst0_comp_faceR n)
        sq.lu sq.r sq.ru sq.r_at0)
      (pathSqSide_corner A a₀ a₁ hA γ (CubeHom.faceU n) (CubeHom.faceU_comp_weaken2 n)
        (CubeHom.inst1 n) (CubeHom.inst_comp_weaken ⊤) ⊤ ⊥ (CubeHom.inst1_comp_faceU n)
        sq.lu sq.u sq.ru sq.u_at1).symm
    let hLD := HEq.trans
      (pathSqSide_corner A a₀ a₁ hA γ (CubeHom.faceL n) (CubeHom.faceL_comp_weaken2 n)
        (CubeHom.inst1 n) (CubeHom.inst_comp_weaken ⊤) ⊥ ⊤ (CubeHom.inst1_comp_faceL n)
        sq.lu sq.l sq.ld sq.l_at1)
      (pathSqSide_corner A a₀ a₁ hA γ (CubeHom.faceD n) (CubeHom.faceD_comp_weaken2 n)
        (CubeHom.inst0 n) (CubeHom.inst_comp_weaken ⊥) ⊥ ⊤ (CubeHom.inst0_comp_faceD n)
        sq.lu sq.d sq.ld sq.d_at0).symm
    let hRD := HEq.trans
      (pathSqSide_corner A a₀ a₁ hA γ (CubeHom.faceR n) (CubeHom.faceR_comp_weaken2 n)
        (CubeHom.inst1 n) (CubeHom.inst_comp_weaken ⊤) ⊤ ⊤ (CubeHom.inst1_comp_faceR n)
        sq.lu sq.r sq.rd sq.r_at1)
      (pathSqSide_corner A a₀ a₁ hA γ (CubeHom.faceD n) (CubeHom.faceD_comp_weaken2 n)
        (CubeHom.inst1 n) (CubeHom.inst_comp_weaken ⊤) ⊤ ⊤ (CubeHom.inst1_comp_faceD n)
        sq.lu sq.d sq.rd sq.d_at1).symm
    { val := P.toDepPresheaf.castObj (by
        rw [← CubicalSet.restrict_comp, constToId_inst1, CubicalSet.restrict_id])
        (P.compSquare base pl pr pu pd hbL hbR hbU hbD hLU hRU hLD hRD)
      atL := eq_of_heq (HEq.trans (P.toDepPresheaf.subst_castObj_heq (CubeHom.faceL n) _ _)
        (HEq.trans (P.compSquare_atL base pl pr pu pd hbL hbR hbU hbD hLU hRU hLD hRD)
          (P.toDepPresheaf.castObj_heq _ _)))
      atR := eq_of_heq (HEq.trans (P.toDepPresheaf.subst_castObj_heq (CubeHom.faceR n) _ _)
        (HEq.trans (P.compSquare_atR base pl pr pu pd hbL hbR hbU hbD hLU hRU hLD hRD)
          (P.toDepPresheaf.castObj_heq _ _)))
      atU := eq_of_heq (HEq.trans (P.toDepPresheaf.subst_castObj_heq (CubeHom.faceU n) _ _)
        (HEq.trans (P.compSquare_atU base pl pr pu pd hbL hbR hbU hbD hLU hRU hLD hRD)
          (P.toDepPresheaf.castObj_heq _ _)))
      atD := eq_of_heq (HEq.trans (P.toDepPresheaf.subst_castObj_heq (CubeHom.faceD n) _ _)
        (HEq.trans (P.compSquare_atD base pl pr pu pd hbL hbR hbU hbD hLU hRU hLD hRD)
          (P.toDepPresheaf.castObj_heq _ _))) }
  natural {m n} σ {γ} sq := by
    let P := pathType A a₀ a₁
    let sq' := (sq.subst σ).castCtx (CubicalSet.map_lift2_sqCtx σ γ)
    have hH : CubicalSet.restrict (CubeHom.lift (CubeHom.lift2 σ))
        (CubicalSet.restrict (constToId n) (CubicalSet.sqCtx γ)) =
        CubicalSet.restrict (constToId m) (CubicalSet.sqCtx (CubicalSet.restrict σ γ)) := by
      rw [← CubicalSet.restrict_comp, lift_lift2_comp_constToId,
        CubicalSet.restrict_comp, CubicalSet.map_lift2_sqCtx]
    have hside : ∀ (fn : CubeCat.mk (n + 1) ⟶ CubeCat.mk (n + 2))
        (hfn : fn ≫ CubeHom.weaken2 n = CubeHom.weaken n)
        (fm : CubeCat.mk (m + 1) ⟶ CubeCat.mk (m + 2))
        (hfm : fm ≫ CubeHom.weaken2 m = CubeHom.weaken m)
        (hf : fm ≫ CubeHom.lift2 σ = CubeHom.lift σ ≫ fn)
        {e₁ : P.obj (CubicalSet.restrict fn (CubicalSet.sqCtx γ))}
        {e₂ : P.obj (CubicalSet.restrict fm (CubicalSet.sqCtx (CubicalSet.restrict σ γ)))}
        (he : P.subst (CubeHom.lift σ) e₁ ≍ e₂),
        P.subst (CubeHom.lift (CubeHom.lift σ))
            (pathSqSide A a₀ a₁ hA γ fn hfn sq.lu e₁).val ≍
          (pathSqSide A a₀ a₁ hA (CubicalSet.restrict σ γ) fm hfm sq'.lu e₂).val := by
      intro fn hfn fm hfm hf e₁ e₂ he
      unfold pathSqSide pathPCastCtx
      dsimp only
      refine HEq.trans (P.toDepPresheaf.subst_castObj_heq (CubeHom.lift (CubeHom.lift σ)) _ _) ?_
      refine HEq.symm (HEq.trans (P.toDepPresheaf.castObj_heq _ _) ?_)
      have hγ' : CubicalSet.restrict (CubeHom.lift σ) (CubicalSet.restrict (CubeHom.weaken n) γ) =
          CubicalSet.restrict (CubeHom.weaken m) (CubicalSet.restrict σ γ) := by
        rw [← CubicalSet.restrict_comp, CubeHom.lift_comp_weaken, CubicalSet.restrict_comp]
      have hpen : CubeHom.eval (CubeHom.lift σ) (fn.toFun (Fin.last n).castSucc) =
          fm.toFun (Fin.last m).castSucc := by
        rw [← CubeHom.comp_toFun, ← hf, CubeHom.comp_toFun, ← CubeHom.eval_var,
          CubeHom.lift2_eval_penult, CubeHom.eval_var]
      have hlst : CubeHom.eval (CubeHom.lift σ) (fn.toFun (Fin.last (n + 1))) =
          fm.toFun (Fin.last (m + 1)) := by
        rw [← CubeHom.comp_toFun, ← hf, CubeHom.comp_toFun, ← CubeHom.eval_var,
          CubeHom.lift2_eval_last, CubeHom.eval_var]
      have hbr := subst_pathPBridge A a₀ a₁ hA (CubeHom.lift σ)
        (CubicalSet.restrict (CubeHom.weaken n) γ)
        (fn.toFun (Fin.last n).castSucc) (fn.toFun (Fin.last (n + 1)))
        (P.toDepPresheaf.castObj (restrict_weaken_inst2_bot γ) (P.subst (CubeHom.weaken n) sq.lu))
        (P.toDepPresheaf.castObj (restrict_face_eq_inst2_weaken γ fn hfn) e₁)
        (P.toDepPresheaf.castObj (by rw [hγ'])
          (P.toDepPresheaf.castObj (restrict_weaken_inst2_bot (CubicalSet.restrict σ γ))
            (P.subst (CubeHom.weaken m) sq'.lu)))
        (P.toDepPresheaf.castObj (by rw [hγ', hpen, hlst])
          (P.toDepPresheaf.castObj (restrict_face_eq_inst2_weaken (CubicalSet.restrict σ γ) fm hfm)
            e₂))
        (by
          refine HEq.trans (P.toDepPresheaf.subst_castObj_heq (CubeHom.lift σ) _ _) ?_
          refine HEq.trans (P.subst_comp (CubeHom.lift σ) (CubeHom.weaken n) sq.lu).symm ?_
          refine HEq.trans (P.subst_heq (CubeHom.lift_comp_weaken σ) rfl HEq.rfl) ?_
          refine HEq.trans (P.subst_comp (CubeHom.weaken m) σ sq.lu) ?_
          refine HEq.trans (P.subst_heq rfl (by
            rw [← CubicalSet.restrict_comp, CubeHom.comp_inst2, CubeHom.eval_bot,
              ← CubeHom.inst2_comp_lift2, CubicalSet.restrict_comp, CubicalSet.map_lift2_sqCtx])
            (HEq.trans (sq.subst_lu_heq σ).symm
              (HollowSquare.castCtx_lu_heq (CubicalSet.map_lift2_sqCtx σ γ) (sq.subst σ)).symm)) ?_
          exact HEq.trans (P.toDepPresheaf.castObj_heq _ _).symm
            (P.toDepPresheaf.castObj_heq _ _).symm)
        (by
          refine HEq.trans (P.toDepPresheaf.subst_castObj_heq (CubeHom.lift σ) _ _) ?_
          exact HEq.trans he (HEq.trans (P.toDepPresheaf.castObj_heq _ _).symm
            (P.toDepPresheaf.castObj_heq _ _).symm))
      refine HEq.symm (HEq.trans hbr ?_)
      have hcongr : ∀ {γ₁ γ₂ : Γ.obj (op ⟨m + 1⟩)} (hγ : γ₁ = γ₂)
          {r₁ r₂ s₁ s₂ : FreeDeMorgan (m + 1)} (hr' : r₁ = r₂) (hs' : s₁ = s₂)
          {q₀ : P.obj (CubicalSet.restrict (CubeHom.inst2 ⊥ ⊥) (CubicalSet.sqCtx γ₁))}
          {q₀' : P.obj (CubicalSet.restrict (CubeHom.inst2 ⊥ ⊥) (CubicalSet.sqCtx γ₂))}
          (hq₀ : q₀ ≍ q₀')
          {q₁ : P.obj (CubicalSet.restrict (CubeHom.inst2 r₁ s₁) (CubicalSet.sqCtx γ₁))}
          {q₁' : P.obj (CubicalSet.restrict (CubeHom.inst2 r₂ s₂) (CubicalSet.sqCtx γ₂))}
          (hq₁ : q₁ ≍ q₁'),
          (pathPBridge A a₀ a₁ hA γ₁ r₁ s₁ q₀ q₁).val ≍
            (pathPBridge A a₀ a₁ hA γ₂ r₂ s₂ q₀' q₁').val := by
        rintro _ _ rfl _ _ _ _ rfl rfl _ _ hq₀ _ _ hq₁; cases hq₀; cases hq₁; exact HEq.rfl
      exact hcongr hγ' hpen hlst (P.toDepPresheaf.castObj_heq _ _) (P.toDepPresheaf.castObj_heq _ _)
    dsimp only
    refine HEq.trans (P.toDepPresheaf.subst_castObj_heq (CubeHom.lift2 σ) _ _) ?_
    refine HEq.symm (HEq.trans (P.toDepPresheaf.castObj_heq _ _) ?_)
    refine HEq.symm (P.subst_compSquare σ hH ?_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (hside (CubeHom.faceL n) (CubeHom.faceL_comp_weaken2 n)
        (CubeHom.faceL m) (CubeHom.faceL_comp_weaken2 m) (CubeHom.faceL_comp_lift2 σ)
        (HEq.trans (sq.subst_l_heq σ).symm (HollowSquare.castCtx_l_heq _ _).symm))
      (hside (CubeHom.faceR n) (CubeHom.faceR_comp_weaken2 n)
        (CubeHom.faceR m) (CubeHom.faceR_comp_weaken2 m) (CubeHom.faceR_comp_lift2 σ)
        (HEq.trans (sq.subst_r_heq σ).symm (HollowSquare.castCtx_r_heq _ _).symm))
      (hside (CubeHom.faceU n) (CubeHom.faceU_comp_weaken2 n)
        (CubeHom.faceU m) (CubeHom.faceU_comp_weaken2 m) (CubeHom.faceU_comp_lift2 σ)
        (HEq.trans (sq.subst_u_heq σ).symm (HollowSquare.castCtx_u_heq _ _).symm))
      (hside (CubeHom.faceD n) (CubeHom.faceD_comp_weaken2 n)
        (CubeHom.faceD m) (CubeHom.faceD_comp_weaken2 m) (CubeHom.faceD_comp_lift2 σ)
        (HEq.trans (sq.subst_d_heq σ).symm (HollowSquare.castCtx_d_heq _ _).symm)))
    refine HEq.trans (P.toDepPresheaf.subst_castObj_heq (CubeHom.lift2 σ) _ _) ?_
    refine HEq.trans (P.subst_comp (CubeHom.lift2 σ) (CubeHom.weaken2 n) sq.lu).symm ?_
    refine HEq.trans (P.subst_heq (CubeHom.lift2_comp_weaken2 σ) rfl HEq.rfl) ?_
    refine HEq.trans (P.subst_comp (CubeHom.weaken2 m) σ sq.lu) ?_
    refine HEq.trans (P.subst_heq rfl (by
      rw [← CubicalSet.restrict_comp, CubeHom.comp_inst2, CubeHom.eval_bot,
        ← CubeHom.inst2_comp_lift2, CubicalSet.restrict_comp, CubicalSet.map_lift2_sqCtx])
      (HEq.trans (sq.subst_lu_heq σ).symm
        (HollowSquare.castCtx_lu_heq (CubicalSet.map_lift2_sqCtx σ γ) (sq.subst σ)).symm)) ?_
    exact (P.toDepPresheaf.castObj_heq _ _).symm

end Papers.arxiv_2511_21209
