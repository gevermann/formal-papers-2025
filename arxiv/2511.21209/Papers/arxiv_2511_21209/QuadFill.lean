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

public import Papers.arxiv_2511_21209.SqPFill

/-!
# Quadrilateral Filling (`QuadFill`): Lemma 4.17

This module formalizes Lemma 4.17 (`QuadFill`) of `arXiv:2511.21209` using the
"transport-fill-align" strategy: given a Kan square of types `A` satisfying `SqPFill` and any
hollow quadrilateral with corners `(i_lu, j_lu)`, `(i_ru, j_ru)`, `(i_ld, j_ld)`, `(i_rd, j_rd)`
whose boundary edges are `dmCoe`-interpolated (`CubeHom.quadMap`), we transport the quadrilateral
to the canonical square `CubicalSet.sqCtx γ` along the `dmCoe` homotopy `quadToId`, fill via
`SqPFill`, and align back using `KanType.compSquare` and `KanType.transpFill`.

## Main definitions

* `Papers.arxiv_2511_21209.quadToId`: `dmCoe` homotopy from `CubeHom.quadMap` to the identity
  on `CubeCat.mk (n + 2)`.
* `Papers.arxiv_2511_21209.quadFill` (**Lemma 4.17**, `QuadFill`): natural filler for any hollow
  quadrilateral in a Kan square of types satisfying `SqPFill`.

## Main results

* `Papers.arxiv_2511_21209.inst0_comp_quadToId`, `inst1_comp_quadToId`,
  `lift_lift2_comp_quadToId`: endpoint and naturality laws for `quadToId`.
* `Papers.arxiv_2511_21209.subst_quadFill`: naturality of `quadFill` under cube substitutions.
-/

public section

namespace Papers.arxiv_2511_21209

open CategoryTheory Opposite KanType

universe u v

/-! ### Homotopy `quadToId` from `quadMap` to `𝟙` -/

/-- Homotopy morphism `I^{n+3} ⟶ I^{n+2}` interpolating via `dmCoe` from
`CubeHom.quadMap i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd` at `k = ⊥` to
`𝟙 (CubeCat.mk (n + 2))` at `k = ⊤`. -/
def quadToId {n : ℕ} (i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd : FreeDeMorgan n) :
    CubeCat.mk (n + 3) ⟶ CubeCat.mk (n + 2) :=
  let q := CubeHom.quadMap i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd
  CubeHom.coeLine (q.toFun (Fin.last n).castSucc) (q.toFun (Fin.last (n + 1)))
    (FreeDeMorgan.var (Fin.last n).castSucc) (FreeDeMorgan.var (Fin.last (n + 1))) ≫
    CubeHom.lift2 (CubeHom.weaken2 n)

/-- At `k = ⊥`, `quadToId` restricts to `CubeHom.quadMap`. -/
@[simp]
theorem inst0_comp_quadToId {n : ℕ}
    (i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd : FreeDeMorgan n) :
    CubeHom.inst0 (n + 2) ≫ quadToId i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd =
      CubeHom.quadMap i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd := by
  let q := CubeHom.quadMap i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd
  change CubeHom.inst0 (n + 2) ≫ quadToId i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd = q
  rw [quadToId, ← Category.assoc, CubeHom.inst0_comp_coeLine, CubeHom.inst2_comp_lift2]
  have hq := CubeHom.eq_snoc2_weaken2 q
  rw [CubeHom.quadMap_comp_weaken2] at hq
  exact hq.symm

/-- At `k = ⊤`, `quadToId` restricts to `𝟙 (CubeCat.mk (n + 2))`. -/
@[simp]
theorem inst1_comp_quadToId {n : ℕ}
    (i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd : FreeDeMorgan n) :
    CubeHom.inst1 (n + 2) ≫ quadToId i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd =
      𝟙 (CubeCat.mk (n + 2)) := by
  rw [quadToId, ← Category.assoc, CubeHom.inst1_comp_coeLine, CubeHom.inst2_comp_lift2]
  have hid := CubeHom.eq_snoc2_weaken2 (𝟙 (CubeCat.mk (n + 2)))
  rw [Category.id_comp, CubeHom.id_toFun, CubeHom.id_toFun] at hid
  exact hid.symm

/-- Naturality of `quadToId` under `CubeHom.lift (CubeHom.lift2 σ)`. -/
theorem lift_lift2_comp_quadToId {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n)
    (i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd : FreeDeMorgan n) :
    CubeHom.lift (CubeHom.lift2 σ) ≫ quadToId i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd =
      quadToId (CubeHom.eval σ i_lu) (CubeHom.eval σ j_lu)
        (CubeHom.eval σ i_ru) (CubeHom.eval σ j_ru)
        (CubeHom.eval σ i_ld) (CubeHom.eval σ j_ld)
        (CubeHom.eval σ i_rd) (CubeHom.eval σ j_rd) ≫ CubeHom.lift2 σ := by
  let q := CubeHom.quadMap i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd
  let q' := CubeHom.quadMap (CubeHom.eval σ i_lu) (CubeHom.eval σ j_lu)
    (CubeHom.eval σ i_ru) (CubeHom.eval σ j_ru) (CubeHom.eval σ i_ld) (CubeHom.eval σ j_ld)
    (CubeHom.eval σ i_rd) (CubeHom.eval σ j_rd)
  have hpen : CubeHom.eval (CubeHom.lift2 σ) (q.toFun (Fin.last n).castSucc) =
      q'.toFun (Fin.last m).castSucc := by
    rw [← CubeHom.comp_toFun, CubeHom.lift2_comp_quadMap, CubeHom.comp_toFun,
      ← CubeHom.eval_var, CubeHom.lift2_eval_penult, CubeHom.eval_var]
  have hlst : CubeHom.eval (CubeHom.lift2 σ) (q.toFun (Fin.last (n + 1))) =
      q'.toFun (Fin.last (m + 1)) := by
    rw [← CubeHom.comp_toFun, CubeHom.lift2_comp_quadMap, CubeHom.comp_toFun,
      ← CubeHom.eval_var, CubeHom.lift2_eval_last, CubeHom.eval_var]
  rw [quadToId, quadToId, ← Category.assoc, CubeHom.lift_comp_coeLine, Category.assoc,
    ← CubeHom.lift2_comp, CubeHom.lift2_comp_weaken2, CubeHom.lift2_comp, ← Category.assoc,
    CubeHom.lift2_eval_penult, CubeHom.lift2_eval_last, hpen, hlst]

/-- Appendix A.1 diagonal collapse (`dmCoe_self`): restricting `quadToId` on a constant
quadrilateral `(i, j)` along `lift (inst2 i j)` yields the constant line `weaken n ≫ inst2 i j`. -/
theorem lift_inst2_comp_quadToId_const {n : ℕ} (i j : FreeDeMorgan n) :
    CubeHom.lift (CubeHom.inst2 i j) ≫ quadToId i j i j i j i j =
      CubeHom.weaken n ≫ CubeHom.inst2 i j := by
  have hq : CubeHom.quadMap i j i j i j i j = CubeHom.weaken2 n ≫ CubeHom.inst2 i j :=
    CubeHom.quadMap_const i j
  have hpen : (CubeHom.quadMap i j i j i j i j).toFun (Fin.last n).castSucc =
      CubeHom.eval (CubeHom.weaken2 n) i := by
    rw [hq, CubeHom.comp_toFun, ← CubeHom.eval_var, CubeHom.inst2_eq_snoc2,
      CubeHom.snoc2_eval_penult]
  have hlst : (CubeHom.quadMap i j i j i j i j).toFun (Fin.last (n + 1)) =
      CubeHom.eval (CubeHom.weaken2 n) j := by
    rw [hq, CubeHom.comp_toFun, ← CubeHom.eval_var, CubeHom.inst2_eq_snoc2,
      CubeHom.snoc2_eval_last]
  rw [quadToId, ← Category.assoc, CubeHom.lift_comp_coeLine, Category.assoc, ← CubeHom.lift2_comp,
    CubeHom.inst2_comp_weaken2, CubeHom.lift2_id, Category.comp_id, hpen, hlst, ← CubeHom.eval_comp,
    ← CubeHom.eval_comp, CubeHom.inst2_comp_weaken2, CubeHom.eval_id, CubeHom.eval_id,
    CubeHom.inst2_eq_snoc2, CubeHom.snoc2_eval_penult, CubeHom.snoc2_eval_last,
    CubeHom.coeLine_self, CubeHom.inst2_eq_snoc2]

/-- Restricting the constant-at-`(⊥, ⊥)` homotopy along a lifted face `f` factors through
`coeLine` and `lift2 (weaken n)`. -/
theorem lift_face_comp_quadToId_bot {n : ℕ} (f : CubeCat.mk (n + 1) ⟶ CubeCat.mk (n + 2))
    (hf : f ≫ CubeHom.weaken2 n = CubeHom.weaken n) :
    CubeHom.lift f ≫ quadToId (⊥ : FreeDeMorgan n) ⊥ ⊥ ⊥ ⊥ ⊥ ⊥ ⊥ =
      CubeHom.coeLine ⊥ ⊥ (f.toFun (Fin.last n).castSucc) (f.toFun (Fin.last (n + 1))) ≫
        CubeHom.lift2 (CubeHom.weaken n) := by
  have hq : CubeHom.quadMap (⊥ : FreeDeMorgan n) ⊥ ⊥ ⊥ ⊥ ⊥ ⊥ ⊥ =
      CubeHom.weaken2 n ≫ CubeHom.inst2 ⊥ ⊥ := CubeHom.quadMap_const ⊥ ⊥
  have hpen : (CubeHom.quadMap (⊥ : FreeDeMorgan n) ⊥ ⊥ ⊥ ⊥ ⊥ ⊥ ⊥).toFun (Fin.last n).castSucc =
      ⊥ := by
    rw [hq, CubeHom.comp_toFun, ← CubeHom.eval_var, CubeHom.inst2_eq_snoc2,
      CubeHom.snoc2_eval_penult, CubeHom.eval_bot]
  have hlst : (CubeHom.quadMap (⊥ : FreeDeMorgan n) ⊥ ⊥ ⊥ ⊥ ⊥ ⊥ ⊥).toFun (Fin.last (n + 1)) =
      ⊥ := by
    rw [hq, CubeHom.comp_toFun, ← CubeHom.eval_var, CubeHom.inst2_eq_snoc2,
      CubeHom.snoc2_eval_last, CubeHom.eval_bot]
  rw [quadToId, ← Category.assoc, CubeHom.lift_comp_coeLine, Category.assoc, ← CubeHom.lift2_comp,
    hf, hpen, hlst, CubeHom.eval_bot, CubeHom.eval_var, CubeHom.eval_var]

/-! ### Helper Context Equalities and Transported Hollow Square -/

private theorem quadH_inst0 {Γ : CubicalSet.{u}} {n : ℕ} (γ : Γ.obj (op ⟨n⟩))
    (i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd : FreeDeMorgan n) :
    CubicalSet.restrict (CubeHom.inst0 (n + 2))
        (CubicalSet.restrict (quadToId i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd)
          (CubicalSet.sqCtx γ)) =
      CubicalSet.restrict (CubeHom.quadMap i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd)
        (CubicalSet.sqCtx γ) := by
  rw [← CubicalSet.restrict_comp, inst0_comp_quadToId]

private theorem quadH_inst1 {Γ : CubicalSet.{u}} {n : ℕ} (γ : Γ.obj (op ⟨n⟩))
    (i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd : FreeDeMorgan n) :
    CubicalSet.restrict (CubeHom.inst1 (n + 2))
        (CubicalSet.restrict (quadToId i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd)
          (CubicalSet.sqCtx γ)) =
      CubicalSet.sqCtx γ := by
  rw [← CubicalSet.restrict_comp, inst1_comp_quadToId, CubicalSet.restrict_id]

private theorem quadH_corner_inst0 {Γ : CubicalSet.{u}} {n : ℕ} (γ : Γ.obj (op ⟨n⟩))
    (i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd r s : FreeDeMorgan n) :
    CubicalSet.restrict (CubeHom.inst0 n)
        (CubicalSet.restrict (CubeHom.lift (CubeHom.inst2 r s))
          (CubicalSet.restrict (quadToId i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd)
            (CubicalSet.sqCtx γ))) =
      CubicalSet.restrict (CubeHom.inst2 r s)
        (CubicalSet.restrict (CubeHom.quadMap i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd)
          (CubicalSet.sqCtx γ)) := by
  rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.inst_comp_lift,
    ← CubeHom.eval_bot (CubeHom.inst2 r s), ← CubeHom.comp_inst, Category.assoc,
    inst0_comp_quadToId, CubicalSet.restrict_comp]

private theorem quadH_corner_inst1 {Γ : CubicalSet.{u}} {n : ℕ} (γ : Γ.obj (op ⟨n⟩))
    (i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd r s : FreeDeMorgan n) :
    CubicalSet.restrict (CubeHom.inst1 n)
        (CubicalSet.restrict (CubeHom.lift (CubeHom.inst2 r s))
          (CubicalSet.restrict (quadToId i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd)
            (CubicalSet.sqCtx γ))) =
      CubicalSet.restrict (CubeHom.inst2 r s) (CubicalSet.sqCtx γ) := by
  rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.inst_comp_lift,
    ← CubeHom.eval_top (CubeHom.inst2 r s), ← CubeHom.comp_inst, Category.assoc,
    inst1_comp_quadToId, Category.comp_id]

private theorem quadH_face_inst0 {Γ : CubicalSet.{u}} {n : ℕ} (γ : Γ.obj (op ⟨n⟩))
    (i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd : FreeDeMorgan n)
    (f : CubeCat.mk (n + 1) ⟶ CubeCat.mk (n + 2)) :
    CubicalSet.restrict (CubeHom.inst0 (n + 1))
        (CubicalSet.restrict (CubeHom.lift f)
          (CubicalSet.restrict (quadToId i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd)
            (CubicalSet.sqCtx γ))) =
      CubicalSet.restrict f
        (CubicalSet.restrict (CubeHom.quadMap i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd)
          (CubicalSet.sqCtx γ)) := by
  rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.inst_comp_lift,
    ← CubeHom.eval_bot f, ← CubeHom.comp_inst, Category.assoc, inst0_comp_quadToId,
    CubicalSet.restrict_comp]

private theorem quadH_face_inst1 {Γ : CubicalSet.{u}} {n : ℕ} (γ : Γ.obj (op ⟨n⟩))
    (i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd : FreeDeMorgan n)
    (f : CubeCat.mk (n + 1) ⟶ CubeCat.mk (n + 2)) :
    CubicalSet.restrict (CubeHom.inst1 (n + 1))
        (CubicalSet.restrict (CubeHom.lift f)
          (CubicalSet.restrict (quadToId i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd)
            (CubicalSet.sqCtx γ))) =
      CubicalSet.restrict f (CubicalSet.sqCtx γ) := by
  rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.inst_comp_lift,
    ← CubeHom.eval_top f, ← CubeHom.comp_inst, Category.assoc, inst1_comp_quadToId,
    Category.comp_id]

private theorem quadH_rev_inst0 {Γ : CubicalSet.{u}} {n : ℕ} (γ : Γ.obj (op ⟨n⟩))
    (i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd : FreeDeMorgan n) :
    CubicalSet.restrict (CubeHom.inst0 (n + 2))
        (CubicalSet.restrict (CubeHom.revLast (n + 2))
          (CubicalSet.restrict (quadToId i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd)
            (CubicalSet.sqCtx γ))) =
      CubicalSet.sqCtx γ := by
  rw [← CubicalSet.restrict_comp, CubeHom.inst0_comp_revLast, quadH_inst1]

private theorem quadH_rev_inst1 {Γ : CubicalSet.{u}} {n : ℕ} (γ : Γ.obj (op ⟨n⟩))
    (i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd : FreeDeMorgan n) :
    CubicalSet.restrict (CubeHom.inst1 (n + 2))
        (CubicalSet.restrict (CubeHom.revLast (n + 2))
          (CubicalSet.restrict (quadToId i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd)
            (CubicalSet.sqCtx γ))) =
      CubicalSet.restrict (CubeHom.quadMap i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd)
        (CubicalSet.sqCtx γ) := by
  rw [← CubicalSet.restrict_comp, CubeHom.inst1_comp_revLast, quadH_inst0]

private theorem quadH_rev_face {Γ : CubicalSet.{u}} {n : ℕ} (γ : Γ.obj (op ⟨n⟩))
    (i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd : FreeDeMorgan n)
    (f : CubeCat.mk (n + 1) ⟶ CubeCat.mk (n + 2)) :
    CubicalSet.restrict (CubeHom.revLast (n + 1))
        (CubicalSet.restrict (CubeHom.lift f)
          (CubicalSet.restrict (quadToId i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd)
            (CubicalSet.sqCtx γ))) =
      CubicalSet.restrict (CubeHom.lift f)
        (CubicalSet.restrict (CubeHom.revLast (n + 2))
          (CubicalSet.restrict (quadToId i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd)
            (CubicalSet.sqCtx γ))) := by
  rw [← CubicalSet.restrict_comp (CubeHom.revLast (n + 1)),
    ← CubicalSet.restrict_comp (CubeHom.lift f), CubeHom.lift_comp_revLast]

/-- Step 1 of Lemma 4.17: transport a hollow quadrilateral along `quadToId` to a hollow square
over `CubicalSet.sqCtx γ`. -/
private def quadTransportedSq {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ.timesI2) {n : ℕ}
    (γ : Γ.obj (op ⟨n⟩)) (i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd : FreeDeMorgan n)
    (sq : HollowSquare A.toDepPresheaf
      (CubicalSet.restrict (CubeHom.quadMap i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd)
        (CubicalSet.sqCtx γ))) :
    HollowSquare A.toDepPresheaf (CubicalSet.sqCtx γ) :=
  let H := CubicalSet.restrict (quadToId i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd)
    (CubicalSet.sqCtx γ)
  let trCorner (r s : FreeDeMorgan n)
      (x : A.obj (CubicalSet.restrict (CubeHom.inst2 r s)
        (CubicalSet.restrict (CubeHom.quadMap i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd)
          (CubicalSet.sqCtx γ)))) :
      A.obj (CubicalSet.restrict (CubeHom.inst2 r s) (CubicalSet.sqCtx γ)) :=
    A.toDepPresheaf.castObj (quadH_corner_inst1 γ i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd r s)
      (A.transport (CubicalSet.restrict (CubeHom.lift (CubeHom.inst2 r s)) H)
        (A.toDepPresheaf.castObj
          (quadH_corner_inst0 γ i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd r s).symm x))
  let trEdge (f : CubeCat.mk (n + 1) ⟶ CubeCat.mk (n + 2))
      (e : A.obj (CubicalSet.restrict f
        (CubicalSet.restrict (CubeHom.quadMap i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd)
          (CubicalSet.sqCtx γ)))) :
      A.obj (CubicalSet.restrict f (CubicalSet.sqCtx γ)) :=
    A.toDepPresheaf.castObj (quadH_face_inst1 γ i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd f)
      (A.transport (CubicalSet.restrict (CubeHom.lift f) H)
        (A.toDepPresheaf.castObj
          (quadH_face_inst0 γ i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd f).symm e))
  have hEdgeEnd : ∀ (τ : CubeCat.mk n ⟶ CubeCat.mk (n + 1))
      (f : CubeCat.mk (n + 1) ⟶ CubeCat.mk (n + 2)) (r s : FreeDeMorgan n)
      (hcomp : τ ≫ f = CubeHom.inst2 r s)
      (e : A.obj (CubicalSet.restrict f
        (CubicalSet.restrict (CubeHom.quadMap i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd)
          (CubicalSet.sqCtx γ))))
      (x : A.obj (CubicalSet.restrict (CubeHom.inst2 r s)
        (CubicalSet.restrict (CubeHom.quadMap i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd)
          (CubicalSet.sqCtx γ))))
      (h : A.subst τ e ≍ x),
      A.subst τ (trEdge f e) ≍ trCorner r s x := by
    intro τ f r s hcomp e x h
    refine HEq.trans (A.toDepPresheaf.subst_castObj_heq τ _ _) ?_
    refine HEq.trans (A.subst_transport τ _ _) ?_
    refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
    refine A.transport_heq (by
      rw [← CubicalSet.restrict_comp (CubeHom.lift τ), ← CubeHom.lift_comp, hcomp]) ?_
    refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
    refine HEq.trans (A.toDepPresheaf.subst_castObj_heq τ _ _) ?_
    exact HEq.trans h (A.toDepPresheaf.castObj_heq _ _).symm
  { lu := trCorner ⊥ ⊥ sq.lu
    ru := trCorner ⊤ ⊥ sq.ru
    ld := trCorner ⊥ ⊤ sq.ld
    rd := trCorner ⊤ ⊤ sq.rd
    l := trEdge (CubeHom.faceL n) sq.l
    r := trEdge (CubeHom.faceR n) sq.r
    u := trEdge (CubeHom.faceU n) sq.u
    d := trEdge (CubeHom.faceD n) sq.d
    l_at0 := hEdgeEnd (CubeHom.inst0 n) (CubeHom.faceL n) ⊥ ⊥ (CubeHom.inst0_comp_faceL n)
      sq.l sq.lu sq.l_at0
    l_at1 := hEdgeEnd (CubeHom.inst1 n) (CubeHom.faceL n) ⊥ ⊤ (CubeHom.inst1_comp_faceL n)
      sq.l sq.ld sq.l_at1
    r_at0 := hEdgeEnd (CubeHom.inst0 n) (CubeHom.faceR n) ⊤ ⊥ (CubeHom.inst0_comp_faceR n)
      sq.r sq.ru sq.r_at0
    r_at1 := hEdgeEnd (CubeHom.inst1 n) (CubeHom.faceR n) ⊤ ⊤ (CubeHom.inst1_comp_faceR n)
      sq.r sq.rd sq.r_at1
    u_at0 := hEdgeEnd (CubeHom.inst0 n) (CubeHom.faceU n) ⊥ ⊥ (CubeHom.inst0_comp_faceU n)
      sq.u sq.lu sq.u_at0
    u_at1 := hEdgeEnd (CubeHom.inst1 n) (CubeHom.faceU n) ⊤ ⊥ (CubeHom.inst1_comp_faceU n)
      sq.u sq.ru sq.u_at1
    d_at0 := hEdgeEnd (CubeHom.inst0 n) (CubeHom.faceD n) ⊥ ⊤ (CubeHom.inst0_comp_faceD n)
      sq.d sq.ld sq.d_at0
    d_at1 := hEdgeEnd (CubeHom.inst1 n) (CubeHom.faceD n) ⊤ ⊤ (CubeHom.inst1_comp_faceD n)
      sq.d sq.rd sq.d_at1 }

/-- Reversed `transpFill` path along a face of `quadToId`, forming one side wall of the
`compSquare` alignment cube in Lemma 4.17. -/
private def quadSidePath {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ.timesI2) {n : ℕ}
    (γ : Γ.obj (op ⟨n⟩)) (i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd : FreeDeMorgan n)
    (f : CubeCat.mk (n + 1) ⟶ CubeCat.mk (n + 2))
    (e : A.obj (CubicalSet.restrict f
      (CubicalSet.restrict (CubeHom.quadMap i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd)
        (CubicalSet.sqCtx γ)))) :
    PathP A.toDepPresheaf
      (CubicalSet.restrict (CubeHom.lift f)
        (CubicalSet.restrict (CubeHom.revLast (n + 2))
          (CubicalSet.restrict (quadToId i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd)
            (CubicalSet.sqCtx γ))))
      (A.toDepPresheaf.castObj (by
        rw [← quadH_rev_face, ← CubicalSet.restrict_comp (CubeHom.inst0 (n + 1)),
          CubeHom.inst0_comp_revLast])
        (A.transport
          (CubicalSet.restrict (CubeHom.lift f)
            (CubicalSet.restrict (quadToId i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd)
              (CubicalSet.sqCtx γ)))
          (A.toDepPresheaf.castObj
            (quadH_face_inst0 γ i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd f).symm e)))
      (A.toDepPresheaf.castObj (by
        rw [← quadH_rev_face, ← CubicalSet.restrict_comp (CubeHom.inst1 (n + 1)),
          CubeHom.inst1_comp_revLast, quadH_face_inst0]) e) :=
  let H := CubicalSet.restrict (quadToId i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd)
    (CubicalSet.sqCtx γ)
  let pf := A.transpFill (CubicalSet.restrict (CubeHom.lift f) H) ⊥ (LineConst.bot _)
    (A.toDepPresheaf.castObj
      (quadH_face_inst0 γ i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd f).symm e)
  { val := A.toDepPresheaf.castObj
      (quadH_rev_face γ i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd f)
      (A.subst (CubeHom.revLast (n + 1)) pf.val)
    at0 := eq_of_heq (by
      refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.inst0 (n + 1)) _ _) ?_
      refine HEq.trans (A.subst_comp (CubeHom.inst0 (n + 1)) (CubeHom.revLast (n + 1)) pf.val).symm
        ?_
      refine HEq.trans (A.subst_heq (CubeHom.inst0_comp_revLast (n + 1)) rfl HEq.rfl) ?_
      rw [pf.at1, ← A.transport_eq_transp]
      exact (A.toDepPresheaf.castObj_heq _ _).symm)
    at1 := eq_of_heq (by
      refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.inst1 (n + 1)) _ _) ?_
      refine HEq.trans (A.subst_comp (CubeHom.inst1 (n + 1)) (CubeHom.revLast (n + 1)) pf.val).symm
        ?_
      refine HEq.trans (A.subst_heq (CubeHom.inst1_comp_revLast (n + 1)) rfl HEq.rfl) ?_
      rw [pf.at0]
      exact HEq.trans (A.toDepPresheaf.castObj_heq _ _) (A.toDepPresheaf.castObj_heq _ _).symm) }

private theorem quadSidePath_corner {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ.timesI2) {n : ℕ}
    (γ : Γ.obj (op ⟨n⟩)) (i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd r s : FreeDeMorgan n)
    (τ : CubeCat.mk n ⟶ CubeCat.mk (n + 1)) (f : CubeCat.mk (n + 1) ⟶ CubeCat.mk (n + 2))
    (hcomp : τ ≫ f = CubeHom.inst2 r s)
    (e : A.obj (CubicalSet.restrict f
      (CubicalSet.restrict (CubeHom.quadMap i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd)
        (CubicalSet.sqCtx γ))))
    (x : A.obj (CubicalSet.restrict (CubeHom.inst2 r s)
      (CubicalSet.restrict (CubeHom.quadMap i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd)
        (CubicalSet.sqCtx γ))))
    (h : A.subst τ e ≍ x) :
    A.subst (CubeHom.lift τ)
        (quadSidePath A γ i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd f e).val ≍
      A.subst (CubeHom.revLast n)
        (A.transpFill
          (CubicalSet.restrict (CubeHom.lift (CubeHom.inst2 r s))
            (CubicalSet.restrict (quadToId i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd)
              (CubicalSet.sqCtx γ)))
          ⊥ (LineConst.bot _)
          (A.toDepPresheaf.castObj
            (quadH_corner_inst0 γ i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd r s).symm x)).val := by
  unfold quadSidePath
  dsimp only
  refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.lift τ) _ _) ?_
  refine HEq.trans (A.subst_comp (CubeHom.lift τ) (CubeHom.revLast (n + 1)) _).symm ?_
  refine HEq.trans (A.subst_heq (CubeHom.lift_comp_revLast τ) rfl HEq.rfl) ?_
  refine HEq.trans (A.subst_comp (CubeHom.revLast n) (CubeHom.lift τ) _) ?_
  have hline : CubicalSet.restrict (CubeHom.lift τ)
      (CubicalSet.restrict (CubeHom.lift f)
        (CubicalSet.restrict (quadToId i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd)
          (CubicalSet.sqCtx γ))) =
      CubicalSet.restrict (CubeHom.lift (CubeHom.inst2 r s))
        (CubicalSet.restrict (quadToId i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd)
          (CubicalSet.sqCtx γ)) := by
    rw [← CubicalSet.restrict_comp, ← CubeHom.lift_comp, hcomp]
  refine A.subst_heq rfl hline ?_
  refine HEq.trans (A.subst_transpFill τ _ ⊥ _ _) ?_
  refine A.transpFill_val_heq hline (CubeHom.eval_bot τ) _ _ ?_
  refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
  refine HEq.trans (A.toDepPresheaf.subst_castObj_heq τ _ _) ?_
  exact HEq.trans h (A.toDepPresheaf.castObj_heq _ _).symm

/-! ### Lemma 4.17 (`QuadFill`) and Its Naturality -/

/-- **Lemma 4.17** (`QuadFill`, `paper.md` line 628):
Given a Kan square of types `A` satisfying `SqPFill`, any hollow quadrilateral in `A` with corners
`(i_lu, j_lu)`, `(i_ru, j_ru)`, `(i_ld, j_ld)`, `(i_rd, j_rd)` and `dmCoe`-interpolated edges
(`CubeHom.quadMap`) has a filling via transport-fill-align. -/
def quadFill {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ.timesI2)
    (hA : SqPFill A.toDepPresheaf) {n : ℕ} (γ : Γ.obj (op ⟨n⟩))
    (i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd : FreeDeMorgan n)
    (sq : HollowSquare A.toDepPresheaf
      (CubicalSet.restrict (CubeHom.quadMap i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd)
        (CubicalSet.sqCtx γ))) :
    FilledSquare A.toDepPresheaf sq :=
  let sq' := quadTransportedSq A γ i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd sq
  let f' := hA.fill sq'
  let base := A.toDepPresheaf.castObj
    (quadH_rev_inst0 γ i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd).symm f'.val
  let pl := quadSidePath A γ i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd (CubeHom.faceL n) sq.l
  let pr := quadSidePath A γ i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd (CubeHom.faceR n) sq.r
  let pu := quadSidePath A γ i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd (CubeHom.faceU n) sq.u
  let pd := quadSidePath A γ i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd (CubeHom.faceD n) sq.d
  let hbL : A.subst (CubeHom.faceL n) base ≍ _ :=
    HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.faceL n) _ _)
      (HEq.trans (heq_of_eq f'.atL)
        (HEq.trans (A.toDepPresheaf.castObj_heq _ _) (A.toDepPresheaf.castObj_heq _ _).symm))
  let hbR : A.subst (CubeHom.faceR n) base ≍ _ :=
    HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.faceR n) _ _)
      (HEq.trans (heq_of_eq f'.atR)
        (HEq.trans (A.toDepPresheaf.castObj_heq _ _) (A.toDepPresheaf.castObj_heq _ _).symm))
  let hbU : A.subst (CubeHom.faceU n) base ≍ _ :=
    HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.faceU n) _ _)
      (HEq.trans (heq_of_eq f'.atU)
        (HEq.trans (A.toDepPresheaf.castObj_heq _ _) (A.toDepPresheaf.castObj_heq _ _).symm))
  let hbD : A.subst (CubeHom.faceD n) base ≍ _ :=
    HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.faceD n) _ _)
      (HEq.trans (heq_of_eq f'.atD)
        (HEq.trans (A.toDepPresheaf.castObj_heq _ _) (A.toDepPresheaf.castObj_heq _ _).symm))
  let hLU : A.subst (CubeHom.lift (CubeHom.inst0 n)) pl.val ≍
      A.subst (CubeHom.lift (CubeHom.inst0 n)) pu.val :=
    HEq.trans (quadSidePath_corner A γ i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd ⊥ ⊥
        (CubeHom.inst0 n) (CubeHom.faceL n) (CubeHom.inst0_comp_faceL n) sq.l sq.lu sq.l_at0)
      (quadSidePath_corner A γ i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd ⊥ ⊥
        (CubeHom.inst0 n) (CubeHom.faceU n) (CubeHom.inst0_comp_faceU n) sq.u sq.lu sq.u_at0).symm
  let hRU : A.subst (CubeHom.lift (CubeHom.inst0 n)) pr.val ≍
      A.subst (CubeHom.lift (CubeHom.inst1 n)) pu.val :=
    HEq.trans (quadSidePath_corner A γ i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd ⊤ ⊥
        (CubeHom.inst0 n) (CubeHom.faceR n) (CubeHom.inst0_comp_faceR n) sq.r sq.ru sq.r_at0)
      (quadSidePath_corner A γ i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd ⊤ ⊥
        (CubeHom.inst1 n) (CubeHom.faceU n) (CubeHom.inst1_comp_faceU n) sq.u sq.ru sq.u_at1).symm
  let hLD : A.subst (CubeHom.lift (CubeHom.inst1 n)) pl.val ≍
      A.subst (CubeHom.lift (CubeHom.inst0 n)) pd.val :=
    HEq.trans (quadSidePath_corner A γ i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd ⊥ ⊤
        (CubeHom.inst1 n) (CubeHom.faceL n) (CubeHom.inst1_comp_faceL n) sq.l sq.ld sq.l_at1)
      (quadSidePath_corner A γ i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd ⊥ ⊤
        (CubeHom.inst0 n) (CubeHom.faceD n) (CubeHom.inst0_comp_faceD n) sq.d sq.ld sq.d_at0).symm
  let hRD : A.subst (CubeHom.lift (CubeHom.inst1 n)) pr.val ≍
      A.subst (CubeHom.lift (CubeHom.inst1 n)) pd.val :=
    HEq.trans (quadSidePath_corner A γ i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd ⊤ ⊤
        (CubeHom.inst1 n) (CubeHom.faceR n) (CubeHom.inst1_comp_faceR n) sq.r sq.rd sq.r_at1)
      (quadSidePath_corner A γ i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd ⊤ ⊤
        (CubeHom.inst1 n) (CubeHom.faceD n) (CubeHom.inst1_comp_faceD n) sq.d sq.rd sq.d_at1).symm
  { val := A.toDepPresheaf.castObj
      (quadH_rev_inst1 γ i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd)
      (A.compSquare base pl pr pu pd hbL hbR hbU hbD hLU hRU hLD hRD)
    atL := eq_of_heq (HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.faceL n) _ _)
      (HEq.trans (A.compSquare_atL base pl pr pu pd hbL hbR hbU hbD hLU hRU hLD hRD)
        (A.toDepPresheaf.castObj_heq _ _)))
    atR := eq_of_heq (HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.faceR n) _ _)
      (HEq.trans (A.compSquare_atR base pl pr pu pd hbL hbR hbU hbD hLU hRU hLD hRD)
        (A.toDepPresheaf.castObj_heq _ _)))
    atU := eq_of_heq (HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.faceU n) _ _)
      (HEq.trans (A.compSquare_atU base pl pr pu pd hbL hbR hbU hbD hLU hRU hLD hRD)
        (A.toDepPresheaf.castObj_heq _ _)))
    atD := eq_of_heq (HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.faceD n) _ _)
      (HEq.trans (A.compSquare_atD base pl pr pu pd hbL hbR hbU hbD hLU hRU hLD hRD)
        (A.toDepPresheaf.castObj_heq _ _))) }

/-- Naturality of `quadFill` under cube substitutions `σ : m ⟶ n`. -/
theorem subst_quadFill {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ.timesI2)
    (hA : SqPFill A.toDepPresheaf) {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n)
    (γ : Γ.obj (op ⟨n⟩)) (i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd : FreeDeMorgan n)
    (sq : HollowSquare A.toDepPresheaf
      (CubicalSet.restrict (CubeHom.quadMap i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd)
        (CubicalSet.sqCtx γ)))
    (sq₂ : HollowSquare A.toDepPresheaf
      (CubicalSet.restrict
        (CubeHom.quadMap (CubeHom.eval σ i_lu) (CubeHom.eval σ j_lu)
          (CubeHom.eval σ i_ru) (CubeHom.eval σ j_ru)
          (CubeHom.eval σ i_ld) (CubeHom.eval σ j_ld)
          (CubeHom.eval σ i_rd) (CubeHom.eval σ j_rd))
        (CubicalSet.sqCtx (CubicalSet.restrict σ γ))))
    (hsq : (sq.subst σ).castCtx (by
      rw [← CubicalSet.restrict_comp, CubeHom.lift2_comp_quadMap,
        CubicalSet.restrict_comp, CubicalSet.map_lift2_sqCtx]) = sq₂) :
    A.subst (CubeHom.lift2 σ)
        (quadFill A hA γ i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd sq).val ≍
      (quadFill A hA (CubicalSet.restrict σ γ)
        (CubeHom.eval σ i_lu) (CubeHom.eval σ j_lu)
        (CubeHom.eval σ i_ru) (CubeHom.eval σ j_ru)
        (CubeHom.eval σ i_ld) (CubeHom.eval σ j_ld)
        (CubeHom.eval σ i_rd) (CubeHom.eval σ j_rd) sq₂).val := by
  subst hsq
  let H₁ := CubicalSet.restrict (quadToId i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd)
    (CubicalSet.sqCtx γ)
  let H₂ := CubicalSet.restrict
    (quadToId (CubeHom.eval σ i_lu) (CubeHom.eval σ j_lu)
      (CubeHom.eval σ i_ru) (CubeHom.eval σ j_ru)
      (CubeHom.eval σ i_ld) (CubeHom.eval σ j_ld)
      (CubeHom.eval σ i_rd) (CubeHom.eval σ j_rd))
    (CubicalSet.sqCtx (CubicalSet.restrict σ γ))
  have hH : CubicalSet.restrict (CubeHom.lift (CubeHom.lift2 σ)) H₁ = H₂ := by
    rw [← CubicalSet.restrict_comp, lift_lift2_comp_quadToId,
      CubicalSet.restrict_comp, CubicalSet.map_lift2_sqCtx]
  have hHrev : CubicalSet.restrict (CubeHom.lift (CubeHom.lift2 σ))
      (CubicalSet.restrict (CubeHom.revLast (n + 2)) H₁) =
      CubicalSet.restrict (CubeHom.revLast (m + 2)) H₂ := by
    rw [← CubicalSet.restrict_comp, CubeHom.lift_comp_revLast, CubicalSet.restrict_comp, hH]
  have htr_c : ∀ (r₁ s₁ : FreeDeMorgan n) (r₂ s₂ : FreeDeMorgan m)
      (hr : CubeHom.eval σ r₁ = r₂) (hs : CubeHom.eval σ s₁ = s₂)
      {x₁ : A.obj (CubicalSet.restrict (CubeHom.inst2 r₁ s₁)
        (CubicalSet.restrict (CubeHom.quadMap i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd)
          (CubicalSet.sqCtx γ)))}
      {x₂ : A.obj (CubicalSet.restrict (CubeHom.inst2 r₂ s₂)
        (CubicalSet.restrict
          (CubeHom.quadMap (CubeHom.eval σ i_lu) (CubeHom.eval σ j_lu)
            (CubeHom.eval σ i_ru) (CubeHom.eval σ j_ru)
            (CubeHom.eval σ i_ld) (CubeHom.eval σ j_ld)
            (CubeHom.eval σ i_rd) (CubeHom.eval σ j_rd))
          (CubicalSet.sqCtx (CubicalSet.restrict σ γ))))}
      (hx : A.subst σ x₁ ≍ x₂),
      A.subst σ (A.toDepPresheaf.castObj
        (quadH_corner_inst1 γ i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd r₁ s₁)
        (A.transport (CubicalSet.restrict (CubeHom.lift (CubeHom.inst2 r₁ s₁)) H₁)
          (A.toDepPresheaf.castObj
            (quadH_corner_inst0 γ i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd r₁ s₁).symm x₁))) ≍
      A.toDepPresheaf.castObj
        (quadH_corner_inst1 (CubicalSet.restrict σ γ) _ _ _ _ _ _ _ _ r₂ s₂)
        (A.transport (CubicalSet.restrict (CubeHom.lift (CubeHom.inst2 r₂ s₂)) H₂)
          (A.toDepPresheaf.castObj
            (quadH_corner_inst0 (CubicalSet.restrict σ γ) _ _ _ _ _ _ _ _ r₂ s₂).symm x₂)) := by
    intro r₁ s₁ r₂ s₂ hr hs x₁ x₂ hx
    subst hr; subst hs
    refine HEq.trans (A.toDepPresheaf.subst_castObj_heq σ _ _) ?_
    refine HEq.trans (A.subst_transport σ _ _) ?_
    refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
    refine HEq.symm (A.transport_heq (by
      rw [← CubicalSet.restrict_comp, ← CubeHom.lift_comp, CubeHom.comp_inst2,
        ← CubeHom.inst2_comp_lift2, CubeHom.lift_comp, CubicalSet.restrict_comp, hH]) ?_)
    refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
    refine HEq.trans (A.toDepPresheaf.subst_castObj_heq σ _ _) ?_
    exact HEq.trans hx (A.toDepPresheaf.castObj_heq _ _).symm
  have htr_e : ∀ (fn : CubeCat.mk (n + 1) ⟶ CubeCat.mk (n + 2))
      (fm : CubeCat.mk (m + 1) ⟶ CubeCat.mk (m + 2))
      (hf : fm ≫ CubeHom.lift2 σ = CubeHom.lift σ ≫ fn)
      {e₁ : A.obj (CubicalSet.restrict fn
        (CubicalSet.restrict (CubeHom.quadMap i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd)
          (CubicalSet.sqCtx γ)))}
      {e₂ : A.obj (CubicalSet.restrict fm
        (CubicalSet.restrict
          (CubeHom.quadMap (CubeHom.eval σ i_lu) (CubeHom.eval σ j_lu)
            (CubeHom.eval σ i_ru) (CubeHom.eval σ j_ru)
            (CubeHom.eval σ i_ld) (CubeHom.eval σ j_ld)
            (CubeHom.eval σ i_rd) (CubeHom.eval σ j_rd))
          (CubicalSet.sqCtx (CubicalSet.restrict σ γ))))}
      (he : A.subst (CubeHom.lift σ) e₁ ≍ e₂),
      A.subst (CubeHom.lift σ) (A.toDepPresheaf.castObj
        (quadH_face_inst1 γ i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd fn)
        (A.transport (CubicalSet.restrict (CubeHom.lift fn) H₁)
          (A.toDepPresheaf.castObj
            (quadH_face_inst0 γ i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd fn).symm e₁))) ≍
      A.toDepPresheaf.castObj
        (quadH_face_inst1 (CubicalSet.restrict σ γ) _ _ _ _ _ _ _ _ fm)
        (A.transport (CubicalSet.restrict (CubeHom.lift fm) H₂)
          (A.toDepPresheaf.castObj
            (quadH_face_inst0 (CubicalSet.restrict σ γ) _ _ _ _ _ _ _ _ fm).symm e₂)) := by
    intro fn fm hf e₁ e₂ he
    refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.lift σ) _ _) ?_
    refine HEq.trans (A.subst_transport (CubeHom.lift σ) _ _) ?_
    refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
    refine HEq.symm (A.transport_heq (by
      rw [← CubicalSet.restrict_comp, ← CubeHom.lift_comp, ← hf, CubeHom.lift_comp,
        CubicalSet.restrict_comp, hH]) ?_)
    refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
    refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.lift σ) _ _) ?_
    exact HEq.trans he (A.toDepPresheaf.castObj_heq _ _).symm
  have hsq' : ((quadTransportedSq A γ i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd sq).subst σ).castCtx
      (CubicalSet.map_lift2_sqCtx σ γ) ≍
      quadTransportedSq A (CubicalSet.restrict σ γ)
        (CubeHom.eval σ i_lu) (CubeHom.eval σ j_lu)
        (CubeHom.eval σ i_ru) (CubeHom.eval σ j_ru)
        (CubeHom.eval σ i_ld) (CubeHom.eval σ j_ld)
        (CubeHom.eval σ i_rd) (CubeHom.eval σ j_rd)
        ((sq.subst σ).castCtx (by
          rw [← CubicalSet.restrict_comp, CubeHom.lift2_comp_quadMap,
            CubicalSet.restrict_comp, CubicalSet.map_lift2_sqCtx])) := by
    refine HollowSquare.heq_of_fields rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact HEq.trans (HollowSquare.castCtx_lu_heq _ _) (HEq.trans (HollowSquare.subst_lu_heq σ _)
        (htr_c ⊥ ⊥ ⊥ ⊥ (CubeHom.eval_bot σ) (CubeHom.eval_bot σ)
          (HEq.trans (sq.subst_lu_heq σ).symm (HollowSquare.castCtx_lu_heq _ _).symm)))
    · exact HEq.trans (HollowSquare.castCtx_ru_heq _ _) (HEq.trans (HollowSquare.subst_ru_heq σ _)
        (htr_c ⊤ ⊥ ⊤ ⊥ (CubeHom.eval_top σ) (CubeHom.eval_bot σ)
          (HEq.trans (sq.subst_ru_heq σ).symm (HollowSquare.castCtx_ru_heq _ _).symm)))
    · exact HEq.trans (HollowSquare.castCtx_ld_heq _ _) (HEq.trans (HollowSquare.subst_ld_heq σ _)
        (htr_c ⊥ ⊤ ⊥ ⊤ (CubeHom.eval_bot σ) (CubeHom.eval_top σ)
          (HEq.trans (sq.subst_ld_heq σ).symm (HollowSquare.castCtx_ld_heq _ _).symm)))
    · exact HEq.trans (HollowSquare.castCtx_rd_heq _ _) (HEq.trans (HollowSquare.subst_rd_heq σ _)
        (htr_c ⊤ ⊤ ⊤ ⊤ (CubeHom.eval_top σ) (CubeHom.eval_top σ)
          (HEq.trans (sq.subst_rd_heq σ).symm (HollowSquare.castCtx_rd_heq _ _).symm)))
    · exact HEq.trans (HollowSquare.castCtx_l_heq _ _) (HEq.trans (HollowSquare.subst_l_heq σ _)
        (htr_e (CubeHom.faceL n) (CubeHom.faceL m) (CubeHom.faceL_comp_lift2 σ)
          (HEq.trans (sq.subst_l_heq σ).symm (HollowSquare.castCtx_l_heq _ _).symm)))
    · exact HEq.trans (HollowSquare.castCtx_r_heq _ _) (HEq.trans (HollowSquare.subst_r_heq σ _)
        (htr_e (CubeHom.faceR n) (CubeHom.faceR m) (CubeHom.faceR_comp_lift2 σ)
          (HEq.trans (sq.subst_r_heq σ).symm (HollowSquare.castCtx_r_heq _ _).symm)))
    · exact HEq.trans (HollowSquare.castCtx_u_heq _ _) (HEq.trans (HollowSquare.subst_u_heq σ _)
        (htr_e (CubeHom.faceU n) (CubeHom.faceU m) (CubeHom.faceU_comp_lift2 σ)
          (HEq.trans (sq.subst_u_heq σ).symm (HollowSquare.castCtx_u_heq _ _).symm)))
    · exact HEq.trans (HollowSquare.castCtx_d_heq _ _) (HEq.trans (HollowSquare.subst_d_heq σ _)
        (htr_e (CubeHom.faceD n) (CubeHom.faceD m) (CubeHom.faceD_comp_lift2 σ)
          (HEq.trans (sq.subst_d_heq σ).symm (HollowSquare.castCtx_d_heq _ _).symm)))
  have hside : ∀ (fn : CubeCat.mk (n + 1) ⟶ CubeCat.mk (n + 2))
      (fm : CubeCat.mk (m + 1) ⟶ CubeCat.mk (m + 2))
      (hf : fm ≫ CubeHom.lift2 σ = CubeHom.lift σ ≫ fn)
      {e₁ : A.obj (CubicalSet.restrict fn
        (CubicalSet.restrict (CubeHom.quadMap i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd)
          (CubicalSet.sqCtx γ)))}
      {e₂ : A.obj (CubicalSet.restrict fm
        (CubicalSet.restrict
          (CubeHom.quadMap (CubeHom.eval σ i_lu) (CubeHom.eval σ j_lu)
            (CubeHom.eval σ i_ru) (CubeHom.eval σ j_ru)
            (CubeHom.eval σ i_ld) (CubeHom.eval σ j_ld)
            (CubeHom.eval σ i_rd) (CubeHom.eval σ j_rd))
          (CubicalSet.sqCtx (CubicalSet.restrict σ γ))))}
      (he : A.subst (CubeHom.lift σ) e₁ ≍ e₂),
      A.subst (CubeHom.lift (CubeHom.lift σ))
          (quadSidePath A γ i_lu j_lu i_ru j_ru i_ld j_ld i_rd j_rd fn e₁).val ≍
        (quadSidePath A (CubicalSet.restrict σ γ) _ _ _ _ _ _ _ _ fm e₂).val := by
    intro fn fm hf e₁ e₂ he
    unfold quadSidePath
    dsimp only
    refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.lift (CubeHom.lift σ)) _ _) ?_
    refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
    refine HEq.symm (HEq.trans (A.subst_comp (CubeHom.lift (CubeHom.lift σ))
      (CubeHom.revLast (n + 1)) _).symm ?_)
    refine HEq.trans (A.subst_heq (CubeHom.lift_comp_revLast (CubeHom.lift σ)) rfl HEq.rfl) ?_
    refine HEq.trans (A.subst_comp (CubeHom.revLast (m + 1)) (CubeHom.lift (CubeHom.lift σ)) _) ?_
    have hline : CubicalSet.restrict (CubeHom.lift (CubeHom.lift σ))
        (CubicalSet.restrict (CubeHom.lift fn) H₁) =
        CubicalSet.restrict (CubeHom.lift fm) H₂ := by
      rw [← CubicalSet.restrict_comp, ← CubeHom.lift_comp, ← hf, CubeHom.lift_comp,
        CubicalSet.restrict_comp, hH]
    refine A.subst_heq rfl hline ?_
    refine HEq.trans (A.subst_transpFill (CubeHom.lift σ) _ ⊥ _ _) ?_
    refine A.transpFill_val_heq hline (CubeHom.eval_bot (CubeHom.lift σ)) _ _ ?_
    refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
    refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.lift σ) _ _) ?_
    exact HEq.trans he (A.toDepPresheaf.castObj_heq _ _).symm
  unfold quadFill
  dsimp only
  refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.lift2 σ) _ _) ?_
  refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
  refine HEq.symm (A.subst_compSquare σ hHrev ?_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (hside (CubeHom.faceL n) (CubeHom.faceL m) (CubeHom.faceL_comp_lift2 σ)
      (HEq.trans (sq.subst_l_heq σ).symm (HollowSquare.castCtx_l_heq _ _).symm))
    (hside (CubeHom.faceR n) (CubeHom.faceR m) (CubeHom.faceR_comp_lift2 σ)
      (HEq.trans (sq.subst_r_heq σ).symm (HollowSquare.castCtx_r_heq _ _).symm))
    (hside (CubeHom.faceU n) (CubeHom.faceU m) (CubeHom.faceU_comp_lift2 σ)
      (HEq.trans (sq.subst_u_heq σ).symm (HollowSquare.castCtx_u_heq _ _).symm))
    (hside (CubeHom.faceD n) (CubeHom.faceD m) (CubeHom.faceD_comp_lift2 σ)
      (HEq.trans (sq.subst_d_heq σ).symm (HollowSquare.castCtx_d_heq _ _).symm)))
  refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.lift2 σ) _ _) ?_
  exact HEq.trans (hA.natural σ _) (HEq.trans (hA.fill_heq rfl hsq')
    (A.toDepPresheaf.castObj_heq _ _).symm)

end Papers.arxiv_2511_21209
