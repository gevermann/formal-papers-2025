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
# Homogeneous `SqFill` for Σ-Types: Section 4.3.2

This module formalizes Theorem 4.8 (`SqFill-Sigma`) of `arXiv:2511.21209`.

## Main results

* `Papers.arxiv_2511_21209.sqFill_sigma` (**Theorem 4.8**, `SqFill-Sigma`): dependent pair
  filling via the transport-fill-align method using Lemma 4.9 (`squareLine`), Appendix A.1
  (`dmCoe_self`), Proposition 2.1 (`transportRefl`), and `hcompSquare`.
-/

public section

namespace Papers.arxiv_2511_21209

open CategoryTheory Opposite KanType

universe u v w

/-! ### Theorem 4.8: `SqFill` for Σ-Types (`SqFill-Sigma`, Transport-Fill-Align) -/

private theorem restrict_comp_ext {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {k m n : ℕ}
    (τ : CubeCat.mk k ⟶ CubeCat.mk m) (σ : CubeCat.mk m ⟶ CubeCat.mk n)
    (γ : Γ.obj (op ⟨n⟩)) (a : A.obj γ) :
    CubicalSet.restrict (Γ := A.ext) (τ ≫ σ) ⟨γ, a⟩ =
      CubicalSet.restrict (Γ := A.ext) τ (CubicalSet.restrict (Γ := A.ext) σ ⟨γ, a⟩) :=
  CubicalSet.restrict_comp (Γ := A.ext) τ σ ⟨γ, a⟩

private theorem restrict_id_ext {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    (γ : Γ.obj (op ⟨n⟩)) (a : A.obj γ) :
    CubicalSet.restrict (Γ := A.ext) (𝟙 (CubeCat.mk n)) ⟨γ, a⟩ = ⟨γ, a⟩ :=
  CubicalSet.restrict_id (Γ := A.ext) ⟨γ, a⟩

private theorem restrict_inst2_lift2_weaken2_ext {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {n : ℕ} (γ : Γ.obj (op ⟨n + 2⟩)) (a : A.obj γ) (r s : FreeDeMorgan n) :
    CubicalSet.restrict (Γ := A.ext)
      (CubeHom.inst2 (CubeHom.eval (CubeHom.weaken2 n) r) (CubeHom.eval (CubeHom.weaken2 n) s))
      (CubicalSet.restrict (Γ := A.ext) (CubeHom.lift2 (CubeHom.weaken2 n)) ⟨γ, a⟩) =
      CubicalSet.restrict (Γ := A.ext) (CubeHom.weaken2 n)
        (CubicalSet.restrict (Γ := A.ext) (CubeHom.inst2 r s) ⟨γ, a⟩) := by
  rw [← restrict_comp_ext, ← restrict_comp_ext, CubeHom.inst2_comp_lift2, CubeHom.comp_inst2]

private def sigmaFstPath {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{max u v, w} A.ext} {n : ℕ} {γ : Γ.obj (op ⟨n⟩)}
    {p₀ p₁ : Σ a : A.obj γ, B.obj ⟨γ, a⟩}
    (p : Path (sigmaDep A B) p₀ p₁) : Path A p₀.1 p₁.1 where
  val := p.val.1
  at0 := by
    have h := p.at0
    have hfst : ∀ {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂)
        {x₁ : Σ a : A.obj γ₁, B.obj ⟨γ₁, a⟩} {x₂ : Σ a : A.obj γ₂, B.obj ⟨γ₂, a⟩},
        x₁ ≍ x₂ → x₁.1 ≍ x₂.1 := by
      rintro _ _ rfl _ _ hx; cases hx; exact HEq.rfl
    exact hfst (by
      rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]) h
  at1 := by
    have h := p.at1
    have hfst : ∀ {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂)
        {x₁ : Σ a : A.obj γ₁, B.obj ⟨γ₁, a⟩} {x₂ : Σ a : A.obj γ₂, B.obj ⟨γ₂, a⟩},
        x₁ ≍ x₂ → x₁.1 ≍ x₂.1 := by
      rintro _ _ rfl _ _ hx; cases hx; exact HEq.rfl
    exact hfst (by
      rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]) h

private def sigmaFstSq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{max u v, w} A.ext} {n : ℕ} {γ : Γ.obj (op ⟨n⟩)}
    (sq : HomogHollowSquare (sigmaDep A B) γ) : HomogHollowSquare A γ where
  lu := sq.lu.1
  ru := sq.ru.1
  ld := sq.ld.1
  rd := sq.rd.1
  l := sigmaFstPath sq.l
  r := sigmaFstPath sq.r
  u := sigmaFstPath sq.u
  d := sigmaFstPath sq.d

private theorem sigmaFstSq_subst {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{max u v, w} A.ext} {m n : ℕ}
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) {γ : Γ.obj (op ⟨n⟩)}
    (sq : HomogHollowSquare (sigmaDep A B) γ) :
    (sigmaFstSq sq).subst σ = sigmaFstSq (sq.subst σ) := by
  have hfst : ∀ {γ₁ γ₂ : Γ.obj (op ⟨m + 1⟩)} (hγ : γ₁ = γ₂)
      {x₁ : Σ a : A.obj γ₁, B.obj ⟨γ₁, a⟩} {x₂ : Σ a : A.obj γ₂, B.obj ⟨γ₂, a⟩},
      x₁ ≍ x₂ → x₁.1 ≍ x₂.1 := by
    rintro _ _ rfl _ _ hx; cases hx; exact HEq.rfl
  have hγ : CubicalSet.restrict (CubeHom.lift σ) (CubicalSet.restrict (CubeHom.weaken n) γ) =
      CubicalSet.restrict (CubeHom.weaken m) (CubicalSet.restrict σ γ) := by
    rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.lift_comp_weaken]
  apply eq_of_heq
  refine HomogHollowSquare.heq_of_fields rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl ?_ ?_ ?_ ?_
  · exact HEq.trans (Path.subst_val_heq σ (sigmaFstPath sq.l))
      (hfst hγ (sq.l.subst_val_heq σ).symm)
  · exact HEq.trans (Path.subst_val_heq σ (sigmaFstPath sq.r))
      (hfst hγ (sq.r.subst_val_heq σ).symm)
  · exact HEq.trans (Path.subst_val_heq σ (sigmaFstPath sq.u))
      (hfst hγ (sq.u.subst_val_heq σ).symm)
  · exact HEq.trans (Path.subst_val_heq σ (sigmaFstPath sq.d))
      (hfst hγ (sq.d.subst_val_heq σ).symm)

private theorem sigmaDelta_faceL {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{max u v, w} A.ext} {n : ℕ} {γ : Γ.obj (op ⟨n⟩)}
    (sq : HomogHollowSquare (sigmaDep A B) γ) (fA : FilledHomogSquare A (sigmaFstSq sq)) :
    CubicalSet.restrict (Γ := A.ext) (CubeHom.faceL n)
      ⟨CubicalSet.restrict (CubeHom.weaken2 n) γ, fA.val⟩ =
      ⟨CubicalSet.restrict (CubeHom.weaken n) γ, sq.l.val.1⟩ := by
  rw [DepPresheaf.restrict_ext]
  apply Sigma.ext
  · dsimp only; rw [← CubicalSet.restrict_comp, CubeHom.faceL_comp_weaken2]
  · exact fA.atL

private theorem sigmaDelta_faceR {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{max u v, w} A.ext} {n : ℕ} {γ : Γ.obj (op ⟨n⟩)}
    (sq : HomogHollowSquare (sigmaDep A B) γ) (fA : FilledHomogSquare A (sigmaFstSq sq)) :
    CubicalSet.restrict (Γ := A.ext) (CubeHom.faceR n)
      ⟨CubicalSet.restrict (CubeHom.weaken2 n) γ, fA.val⟩ =
      ⟨CubicalSet.restrict (CubeHom.weaken n) γ, sq.r.val.1⟩ := by
  rw [DepPresheaf.restrict_ext]
  apply Sigma.ext
  · dsimp only; rw [← CubicalSet.restrict_comp, CubeHom.faceR_comp_weaken2]
  · exact fA.atR

private theorem sigmaDelta_faceU {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{max u v, w} A.ext} {n : ℕ} {γ : Γ.obj (op ⟨n⟩)}
    (sq : HomogHollowSquare (sigmaDep A B) γ) (fA : FilledHomogSquare A (sigmaFstSq sq)) :
    CubicalSet.restrict (Γ := A.ext) (CubeHom.faceU n)
      ⟨CubicalSet.restrict (CubeHom.weaken2 n) γ, fA.val⟩ =
      ⟨CubicalSet.restrict (CubeHom.weaken n) γ, sq.u.val.1⟩ := by
  rw [DepPresheaf.restrict_ext]
  apply Sigma.ext
  · dsimp only; rw [← CubicalSet.restrict_comp, CubeHom.faceU_comp_weaken2]
  · exact fA.atU

private theorem sigmaDelta_faceD {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{max u v, w} A.ext} {n : ℕ} {γ : Γ.obj (op ⟨n⟩)}
    (sq : HomogHollowSquare (sigmaDep A B) γ) (fA : FilledHomogSquare A (sigmaFstSq sq)) :
    CubicalSet.restrict (Γ := A.ext) (CubeHom.faceD n)
      ⟨CubicalSet.restrict (CubeHom.weaken2 n) γ, fA.val⟩ =
      ⟨CubicalSet.restrict (CubeHom.weaken n) γ, sq.d.val.1⟩ := by
  rw [DepPresheaf.restrict_ext]
  apply Sigma.ext
  · dsimp only; rw [← CubicalSet.restrict_comp, CubeHom.faceD_comp_weaken2]
  · exact fA.atD

private theorem sigmaDelta_corner {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{max u v, w} A.ext} {n : ℕ} {γ : Γ.obj (op ⟨n⟩)}
    (sq : HomogHollowSquare (sigmaDep A B) γ) (fA : FilledHomogSquare A (sigmaFstSq sq)) :
    CubicalSet.restrict (Γ := A.ext) (CubeHom.inst2 ⊥ ⊥)
      ⟨CubicalSet.restrict (CubeHom.weaken2 n) γ, fA.val⟩ = ⟨γ, sq.lu.1⟩ ∧
    CubicalSet.restrict (Γ := A.ext) (CubeHom.inst2 ⊤ ⊥)
      ⟨CubicalSet.restrict (CubeHom.weaken2 n) γ, fA.val⟩ = ⟨γ, sq.ru.1⟩ ∧
    CubicalSet.restrict (Γ := A.ext) (CubeHom.inst2 ⊥ ⊤)
      ⟨CubicalSet.restrict (CubeHom.weaken2 n) γ, fA.val⟩ = ⟨γ, sq.ld.1⟩ ∧
    CubicalSet.restrict (Γ := A.ext) (CubeHom.inst2 ⊤ ⊤)
      ⟨CubicalSet.restrict (CubeHom.weaken2 n) γ, fA.val⟩ = ⟨γ, sq.rd.1⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← CubeHom.inst0_comp_faceL, restrict_comp_ext, sigmaDelta_faceL sq fA,
      DepPresheaf.restrict_ext]
    apply Sigma.ext
    · dsimp only; rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]
    · exact (sigmaFstPath sq.l).at0
  · rw [← CubeHom.inst0_comp_faceR, restrict_comp_ext, sigmaDelta_faceR sq fA,
      DepPresheaf.restrict_ext]
    apply Sigma.ext
    · dsimp only; rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]
    · exact (sigmaFstPath sq.r).at0
  · rw [← CubeHom.inst1_comp_faceL, restrict_comp_ext, sigmaDelta_faceL sq fA,
      DepPresheaf.restrict_ext]
    apply Sigma.ext
    · dsimp only; rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]
    · exact (sigmaFstPath sq.l).at1
  · rw [← CubeHom.inst1_comp_faceR, restrict_comp_ext, sigmaDelta_faceR sq fA,
      DepPresheaf.restrict_ext]
    apply Sigma.ext
    · dsimp only; rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]
    · exact (sigmaFstPath sq.r).at1

private def sigmaTranspCorner {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    (B : KanType.{max u v, w} A.ext) {n : ℕ}
    (δ : A.ext.obj (op ⟨n + 2⟩)) (r s : FreeDeMorgan (n + 2))
    (c : B.obj (CubicalSet.restrict (CubeHom.inst2 r s)
      (CubicalSet.restrict (CubeHom.lift2 (CubeHom.weaken2 n)) δ))) : B.obj δ :=
  let δ₂ := CubicalSet.restrict (CubeHom.lift2 (CubeHom.weaken2 n)) δ
  let iV : FreeDeMorgan (n + 2) := FreeDeMorgan.var (Fin.last n).castSucc
  let jV : FreeDeMorgan (n + 2) := FreeDeMorgan.var (Fin.last (n + 1))
  B.toDepPresheaf.castObj (by
    rw [KanType.restrict_inst1_squareLine, ← CubicalSet.restrict_comp,
      CubeHom.inst2_diag_comp_lift2_weaken2, CubicalSet.restrict_id])
    (B.transport (KanType.squareLine δ₂ r s iV jV)
      (B.toDepPresheaf.castObj (KanType.restrict_inst0_squareLine δ₂ r s iV jV).symm c))

private abbrev sigmaTranspEdgeVal {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    (B : KanType.{max u v, w} A.ext) {n : ℕ}
    (δ : A.ext.obj (op ⟨n + 2⟩)) (r s : FreeDeMorgan (n + 3))
    (edge : B.obj (CubicalSet.restrict (CubeHom.inst2 r s)
      (CubicalSet.restrict (CubeHom.lift2 (CubeHom.weaken (n + 2)))
        (CubicalSet.restrict (CubeHom.lift2 (CubeHom.weaken2 n)) δ)))) :
    B.obj (CubicalSet.restrict (CubeHom.weaken (n + 2)) δ) :=
  let δ₂ := CubicalSet.restrict (CubeHom.lift2 (CubeHom.weaken2 n)) δ
  let δ₂' := CubicalSet.restrict (CubeHom.lift2 (CubeHom.weaken (n + 2))) δ₂
  let iw : FreeDeMorgan (n + 3) :=
    CubeHom.eval (CubeHom.weaken (n + 2)) (FreeDeMorgan.var (Fin.last n).castSucc)
  let jw : FreeDeMorgan (n + 3) :=
    CubeHom.eval (CubeHom.weaken (n + 2)) (FreeDeMorgan.var (Fin.last (n + 1)))
  B.toDepPresheaf.castObj (by
    rw [KanType.restrict_inst1_squareLine, ← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp,
      CubeHom.inst2_comp_lift2, ← CubeHom.comp_inst2, Category.assoc,
      CubeHom.inst2_diag_comp_lift2_weaken2, Category.comp_id])
    (B.transport (KanType.squareLine δ₂' r s iw jw)
      (B.toDepPresheaf.castObj (KanType.restrict_inst0_squareLine δ₂' r s iw jw).symm edge))

private def sigmaTranspEdge {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    (B : KanType.{max u v, w} A.ext) {n : ℕ}
    (δ : A.ext.obj (op ⟨n + 2⟩))
    (r s : FreeDeMorgan (n + 3))
    {c₀ : B.obj (CubicalSet.restrict (CubeHom.inst2 (CubeHom.eval (CubeHom.inst0 (n + 2)) r)
      (CubeHom.eval (CubeHom.inst0 (n + 2)) s))
      (CubicalSet.restrict (CubeHom.lift2 (CubeHom.weaken2 n)) δ))}
    {c₁ : B.obj (CubicalSet.restrict (CubeHom.inst2 (CubeHom.eval (CubeHom.inst1 (n + 2)) r)
      (CubeHom.eval (CubeHom.inst1 (n + 2)) s))
      (CubicalSet.restrict (CubeHom.lift2 (CubeHom.weaken2 n)) δ))}
    (edge : B.obj (CubicalSet.restrict (CubeHom.inst2 r s)
      (CubicalSet.restrict (CubeHom.lift2 (CubeHom.weaken (n + 2)))
        (CubicalSet.restrict (CubeHom.lift2 (CubeHom.weaken2 n)) δ))))
    (h0 : B.subst (CubeHom.inst0 (n + 2)) edge ≍ c₀)
    (h1 : B.subst (CubeHom.inst1 (n + 2)) edge ≍ c₁) :
    Path B.toDepPresheaf
      (sigmaTranspCorner B δ (CubeHom.eval (CubeHom.inst0 (n + 2)) r)
        (CubeHom.eval (CubeHom.inst0 (n + 2)) s) c₀)
      (sigmaTranspCorner B δ (CubeHom.eval (CubeHom.inst1 (n + 2)) r)
        (CubeHom.eval (CubeHom.inst1 (n + 2)) s) c₁) where
  val := sigmaTranspEdgeVal B δ r s edge
  at0 := by
    refine HEq.trans (B.toDepPresheaf.subst_castObj_heq (CubeHom.inst0 (n + 2)) _ _) ?_
    refine HEq.trans (B.subst_transport (CubeHom.inst0 (n + 2)) _ _) ?_
    unfold sigmaTranspCorner
    refine HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_)
    refine (B.transport_heq ?_ ?_).symm
    · rw [KanType.restrict_lift_squareLine, ← CubicalSet.restrict_comp, ← CubeHom.lift2_comp,
        CubeHom.inst_comp_weaken, CubeHom.lift2_id, CubicalSet.restrict_id,
        CubeHom.inst_eval_weaken, CubeHom.inst_eval_weaken]
    · refine HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_
      refine HEq.trans (B.toDepPresheaf.subst_castObj_heq (CubeHom.inst0 (n + 2)) _ _) ?_
      exact HEq.trans h0 (B.toDepPresheaf.castObj_heq _ _).symm
  at1 := by
    refine HEq.trans (B.toDepPresheaf.subst_castObj_heq (CubeHom.inst1 (n + 2)) _ _) ?_
    refine HEq.trans (B.subst_transport (CubeHom.inst1 (n + 2)) _ _) ?_
    unfold sigmaTranspCorner
    refine HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_)
    refine (B.transport_heq ?_ ?_).symm
    · rw [KanType.restrict_lift_squareLine, ← CubicalSet.restrict_comp, ← CubeHom.lift2_comp,
        CubeHom.inst_comp_weaken, CubeHom.lift2_id, CubicalSet.restrict_id,
        CubeHom.inst_eval_weaken, CubeHom.inst_eval_weaken]
    · refine HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_
      refine HEq.trans (B.toDepPresheaf.subst_castObj_heq (CubeHom.inst1 (n + 2)) _ _) ?_
      exact HEq.trans h1 (B.toDepPresheaf.castObj_heq _ _).symm

private theorem restrict_inst2_lift2_weaken2 {Γ : CubicalSet.{u}} {n : ℕ}
    (δ : Γ.obj (op ⟨n + 2⟩)) (r s : FreeDeMorgan n) :
    CubicalSet.restrict (CubeHom.inst2 (CubeHom.eval (CubeHom.weaken2 n) r)
        (CubeHom.eval (CubeHom.weaken2 n) s))
      (CubicalSet.restrict (CubeHom.lift2 (CubeHom.weaken2 n)) δ) =
      CubicalSet.restrict (CubeHom.weaken2 n) (CubicalSet.restrict (CubeHom.inst2 r s) δ) := by
  rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.inst2_comp_lift2,
    CubeHom.comp_inst2]

private def sigmaSndTranspSq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    (B : KanType.{max u v, w} A.ext) {n : ℕ} {γ : Γ.obj (op ⟨n⟩)}
    (sq : HomogHollowSquare (sigmaDep A B.toDepPresheaf) γ)
    (fA : FilledHomogSquare A (sigmaFstSq sq)) :
    HomogHollowSquare B.toDepPresheaf
      ⟨CubicalSet.restrict (CubeHom.weaken2 n) γ, fA.val⟩ :=
  let δ : A.ext.obj (op ⟨n + 2⟩) := ⟨CubicalSet.restrict (CubeHom.weaken2 n) γ, fA.val⟩
  let hcs := sigmaDelta_corner sq fA
  let cLU : B.obj (CubicalSet.restrict (CubeHom.inst2 ⊥ ⊥)
      (CubicalSet.restrict (CubeHom.lift2 (CubeHom.weaken2 n)) δ)) :=
    B.toDepPresheaf.castObj (by
      rw [← CubeHom.eval_bot (CubeHom.weaken2 n), restrict_inst2_lift2_weaken2, hcs.1])
      (B.subst (CubeHom.weaken2 n) sq.lu.2)
  let cRU : B.obj (CubicalSet.restrict (CubeHom.inst2 ⊤ ⊥)
      (CubicalSet.restrict (CubeHom.lift2 (CubeHom.weaken2 n)) δ)) :=
    B.toDepPresheaf.castObj (by
      rw [← CubeHom.eval_top (CubeHom.weaken2 n), ← CubeHom.eval_bot (CubeHom.weaken2 n),
        restrict_inst2_lift2_weaken2, hcs.2.1])
      (B.subst (CubeHom.weaken2 n) sq.ru.2)
  let cLD : B.obj (CubicalSet.restrict (CubeHom.inst2 ⊥ ⊤)
      (CubicalSet.restrict (CubeHom.lift2 (CubeHom.weaken2 n)) δ)) :=
    B.toDepPresheaf.castObj (by
      rw [← CubeHom.eval_bot (CubeHom.weaken2 n), ← CubeHom.eval_top (CubeHom.weaken2 n),
        restrict_inst2_lift2_weaken2, hcs.2.2.1])
      (B.subst (CubeHom.weaken2 n) sq.ld.2)
  let cRD : B.obj (CubicalSet.restrict (CubeHom.inst2 ⊤ ⊤)
      (CubicalSet.restrict (CubeHom.lift2 (CubeHom.weaken2 n)) δ)) :=
    B.toDepPresheaf.castObj (by
      rw [← CubeHom.eval_top (CubeHom.weaken2 n), restrict_inst2_lift2_weaken2, hcs.2.2.2])
      (B.subst (CubeHom.weaken2 n) sq.rd.2)
  let tV : FreeDeMorgan (n + 3) := FreeDeMorgan.var (Fin.last (n + 2))
  let hsnd : ∀ {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂)
      {x₁ : Σ a : A.obj γ₁, B.obj ⟨γ₁, a⟩} {x₂ : Σ a : A.obj γ₂, B.obj ⟨γ₂, a⟩},
      x₁ ≍ x₂ → x₁.2 ≍ x₂.2 := by
    rintro _ _ rfl _ _ hx; cases hx; exact HEq.rfl
  let hγ0 : CubicalSet.restrict (CubeHom.inst0 n) (CubicalSet.restrict (CubeHom.weaken n) γ) =
      γ := by
    rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]
  let hγ1 : CubicalSet.restrict (CubeHom.inst1 n) (CubicalSet.restrict (CubeHom.weaken n) γ) =
      γ := by
    rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]
  let eL := B.toDepPresheaf.castObj (by
    dsimp only [tV]
    rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.inst2_comp_lift2,
      CubeHom.snoc2_comp_lift2, ← CubeHom.lift_comp_weaken, ← CubeHom.snoc_comp_faceL,
      ← CubeHom.lift_eval_last (CubeHom.weaken2 n), CubeHom.eval_var,
      ← CubeHom.eq_snoc_weaken (CubeHom.lift (CubeHom.weaken2 n)),
      CubicalSet.restrict_comp, sigmaDelta_faceL sq fA])
    (B.subst (CubeHom.lift (CubeHom.weaken2 n)) sq.l.val.2)
  let eR := B.toDepPresheaf.castObj (by
    dsimp only [tV]
    rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.inst2_comp_lift2,
      CubeHom.snoc2_comp_lift2, ← CubeHom.lift_comp_weaken, ← CubeHom.snoc_comp_faceR,
      ← CubeHom.lift_eval_last (CubeHom.weaken2 n), CubeHom.eval_var,
      ← CubeHom.eq_snoc_weaken (CubeHom.lift (CubeHom.weaken2 n)),
      CubicalSet.restrict_comp, sigmaDelta_faceR sq fA])
    (B.subst (CubeHom.lift (CubeHom.weaken2 n)) sq.r.val.2)
  let eU := B.toDepPresheaf.castObj (by
    dsimp only [tV]
    rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.inst2_comp_lift2,
      CubeHom.snoc2_comp_lift2, ← CubeHom.lift_comp_weaken, ← CubeHom.snoc_comp_faceU,
      ← CubeHom.lift_eval_last (CubeHom.weaken2 n), CubeHom.eval_var,
      ← CubeHom.eq_snoc_weaken (CubeHom.lift (CubeHom.weaken2 n)),
      CubicalSet.restrict_comp, sigmaDelta_faceU sq fA])
    (B.subst (CubeHom.lift (CubeHom.weaken2 n)) sq.u.val.2)
  let eD := B.toDepPresheaf.castObj (by
    dsimp only [tV]
    rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.inst2_comp_lift2,
      CubeHom.snoc2_comp_lift2, ← CubeHom.lift_comp_weaken, ← CubeHom.snoc_comp_faceD,
      ← CubeHom.lift_eval_last (CubeHom.weaken2 n), CubeHom.eval_var,
      ← CubeHom.eq_snoc_weaken (CubeHom.lift (CubeHom.weaken2 n)),
      CubicalSet.restrict_comp, sigmaDelta_faceD sq fA])
    (B.subst (CubeHom.lift (CubeHom.weaken2 n)) sq.d.val.2)
  { lu := sigmaTranspCorner B δ ⊥ ⊥ cLU
    ru := sigmaTranspCorner B δ ⊤ ⊥ cRU
    ld := sigmaTranspCorner B δ ⊥ ⊤ cLD
    rd := sigmaTranspCorner B δ ⊤ ⊤ cRD
    l :=
      have hev0 : CubeHom.eval (CubeHom.inst0 (n + 2)) ⊥ = ⊥ ∧
          CubeHom.eval (CubeHom.inst0 (n + 2)) tV = ⊥ :=
        ⟨CubeHom.eval_bot _, CubeHom.inst_eval_last _⟩
      have hev1 : CubeHom.eval (CubeHom.inst1 (n + 2)) ⊥ = ⊥ ∧
          CubeHom.eval (CubeHom.inst1 (n + 2)) tV = ⊤ :=
        ⟨CubeHom.eval_bot _, CubeHom.inst_eval_last _⟩
      have hp := sigmaTranspEdge B δ ⊥ tV
        (c₀ := B.toDepPresheaf.castObj (by rw [hev0.1, hev0.2]) cLU)
        (c₁ := B.toDepPresheaf.castObj (by rw [hev1.1, hev1.2]) cLD) eL
        (by
          refine HEq.trans (B.toDepPresheaf.subst_castObj_heq (CubeHom.inst0 (n + 2)) _ _) ?_
          refine HEq.trans (B.subst_comp (CubeHom.inst0 (n + 2))
            (CubeHom.lift (CubeHom.weaken2 n)) sq.l.val.2).symm ?_
          refine HEq.trans (B.subst_heq (by
            rw [CubeHom.inst_comp_lift, ← CubeHom.eval_bot (CubeHom.weaken2 n),
              ← CubeHom.comp_inst]) rfl HEq.rfl) ?_
          refine HEq.trans (B.subst_comp (CubeHom.weaken2 n) (CubeHom.inst0 n) sq.l.val.2) ?_
          refine HEq.trans (B.subst_heq rfl (by
            rw [DepPresheaf.restrict_ext]
            apply Sigma.ext
            · exact hγ0
            · exact (sigmaFstPath sq.l).at0) (hsnd hγ0 sq.l.at0)) ?_
          exact HEq.trans (B.toDepPresheaf.castObj_heq _ _).symm
            (B.toDepPresheaf.castObj_heq _ _).symm)
        (by
          refine HEq.trans (B.toDepPresheaf.subst_castObj_heq (CubeHom.inst1 (n + 2)) _ _) ?_
          refine HEq.trans (B.subst_comp (CubeHom.inst1 (n + 2))
            (CubeHom.lift (CubeHom.weaken2 n)) sq.l.val.2).symm ?_
          refine HEq.trans (B.subst_heq (by
            rw [CubeHom.inst_comp_lift, ← CubeHom.eval_top (CubeHom.weaken2 n),
              ← CubeHom.comp_inst]) rfl HEq.rfl) ?_
          refine HEq.trans (B.subst_comp (CubeHom.weaken2 n) (CubeHom.inst1 n) sq.l.val.2) ?_
          refine HEq.trans (B.subst_heq rfl (by
            rw [DepPresheaf.restrict_ext]
            apply Sigma.ext
            · exact hγ1
            · exact (sigmaFstPath sq.l).at1) (hsnd hγ1 sq.l.at1)) ?_
          exact HEq.trans (B.toDepPresheaf.castObj_heq _ _).symm
            (B.toDepPresheaf.castObj_heq _ _).symm)
      { val := hp.val
        at0 := HEq.trans hp.at0 (by
          unfold sigmaTranspCorner
          refine HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_
          refine HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_)
          refine (B.transport_heq (by rw [hev0.1, hev0.2]) ?_).symm
          exact HEq.trans (B.toDepPresheaf.castObj_heq _ _)
            (HEq.trans (B.toDepPresheaf.castObj_heq _ _)
              (B.toDepPresheaf.castObj_heq _ _).symm))
        at1 := HEq.trans hp.at1 (by
          unfold sigmaTranspCorner
          refine HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_
          refine HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_)
          refine (B.transport_heq (by rw [hev1.1, hev1.2]) ?_).symm
          exact HEq.trans (B.toDepPresheaf.castObj_heq _ _)
            (HEq.trans (B.toDepPresheaf.castObj_heq _ _)
              (B.toDepPresheaf.castObj_heq _ _).symm)) }
    r :=
      have hev0 : CubeHom.eval (CubeHom.inst0 (n + 2)) ⊤ = ⊤ ∧
          CubeHom.eval (CubeHom.inst0 (n + 2)) tV = ⊥ :=
        ⟨CubeHom.eval_top _, CubeHom.inst_eval_last _⟩
      have hev1 : CubeHom.eval (CubeHom.inst1 (n + 2)) ⊤ = ⊤ ∧
          CubeHom.eval (CubeHom.inst1 (n + 2)) tV = ⊤ :=
        ⟨CubeHom.eval_top _, CubeHom.inst_eval_last _⟩
      have hp := sigmaTranspEdge B δ ⊤ tV
        (c₀ := B.toDepPresheaf.castObj (by rw [hev0.1, hev0.2]) cRU)
        (c₁ := B.toDepPresheaf.castObj (by rw [hev1.1, hev1.2]) cRD) eR
        (by
          refine HEq.trans (B.toDepPresheaf.subst_castObj_heq (CubeHom.inst0 (n + 2)) _ _) ?_
          refine HEq.trans (B.subst_comp (CubeHom.inst0 (n + 2))
            (CubeHom.lift (CubeHom.weaken2 n)) sq.r.val.2).symm ?_
          refine HEq.trans (B.subst_heq (by
            rw [CubeHom.inst_comp_lift, ← CubeHom.eval_bot (CubeHom.weaken2 n),
              ← CubeHom.comp_inst]) rfl HEq.rfl) ?_
          refine HEq.trans (B.subst_comp (CubeHom.weaken2 n) (CubeHom.inst0 n) sq.r.val.2) ?_
          refine HEq.trans (B.subst_heq rfl (by
            rw [DepPresheaf.restrict_ext]
            apply Sigma.ext
            · exact hγ0
            · exact (sigmaFstPath sq.r).at0) (hsnd hγ0 sq.r.at0)) ?_
          exact HEq.trans (B.toDepPresheaf.castObj_heq _ _).symm
            (B.toDepPresheaf.castObj_heq _ _).symm)
        (by
          refine HEq.trans (B.toDepPresheaf.subst_castObj_heq (CubeHom.inst1 (n + 2)) _ _) ?_
          refine HEq.trans (B.subst_comp (CubeHom.inst1 (n + 2))
            (CubeHom.lift (CubeHom.weaken2 n)) sq.r.val.2).symm ?_
          refine HEq.trans (B.subst_heq (by
            rw [CubeHom.inst_comp_lift, ← CubeHom.eval_top (CubeHom.weaken2 n),
              ← CubeHom.comp_inst]) rfl HEq.rfl) ?_
          refine HEq.trans (B.subst_comp (CubeHom.weaken2 n) (CubeHom.inst1 n) sq.r.val.2) ?_
          refine HEq.trans (B.subst_heq rfl (by
            rw [DepPresheaf.restrict_ext]
            apply Sigma.ext
            · exact hγ1
            · exact (sigmaFstPath sq.r).at1) (hsnd hγ1 sq.r.at1)) ?_
          exact HEq.trans (B.toDepPresheaf.castObj_heq _ _).symm
            (B.toDepPresheaf.castObj_heq _ _).symm)
      { val := hp.val
        at0 := HEq.trans hp.at0 (by
          unfold sigmaTranspCorner
          refine HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_
          refine HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_)
          refine (B.transport_heq (by rw [hev0.1, hev0.2]) ?_).symm
          exact HEq.trans (B.toDepPresheaf.castObj_heq _ _)
            (HEq.trans (B.toDepPresheaf.castObj_heq _ _)
              (B.toDepPresheaf.castObj_heq _ _).symm))
        at1 := HEq.trans hp.at1 (by
          unfold sigmaTranspCorner
          refine HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_
          refine HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_)
          refine (B.transport_heq (by rw [hev1.1, hev1.2]) ?_).symm
          exact HEq.trans (B.toDepPresheaf.castObj_heq _ _)
            (HEq.trans (B.toDepPresheaf.castObj_heq _ _)
              (B.toDepPresheaf.castObj_heq _ _).symm)) }
    u :=
      have hev0 : CubeHom.eval (CubeHom.inst0 (n + 2)) tV = ⊥ ∧
          CubeHom.eval (CubeHom.inst0 (n + 2)) ⊥ = ⊥ :=
        ⟨CubeHom.inst_eval_last _, CubeHom.eval_bot _⟩
      have hev1 : CubeHom.eval (CubeHom.inst1 (n + 2)) tV = ⊤ ∧
          CubeHom.eval (CubeHom.inst1 (n + 2)) ⊥ = ⊥ :=
        ⟨CubeHom.inst_eval_last _, CubeHom.eval_bot _⟩
      have hp := sigmaTranspEdge B δ tV ⊥
        (c₀ := B.toDepPresheaf.castObj (by rw [hev0.1, hev0.2]) cLU)
        (c₁ := B.toDepPresheaf.castObj (by rw [hev1.1, hev1.2]) cRU) eU
        (by
          refine HEq.trans (B.toDepPresheaf.subst_castObj_heq (CubeHom.inst0 (n + 2)) _ _) ?_
          refine HEq.trans (B.subst_comp (CubeHom.inst0 (n + 2))
            (CubeHom.lift (CubeHom.weaken2 n)) sq.u.val.2).symm ?_
          refine HEq.trans (B.subst_heq (by
            rw [CubeHom.inst_comp_lift, ← CubeHom.eval_bot (CubeHom.weaken2 n),
              ← CubeHom.comp_inst]) rfl HEq.rfl) ?_
          refine HEq.trans (B.subst_comp (CubeHom.weaken2 n) (CubeHom.inst0 n) sq.u.val.2) ?_
          refine HEq.trans (B.subst_heq rfl (by
            rw [DepPresheaf.restrict_ext]
            apply Sigma.ext
            · exact hγ0
            · exact (sigmaFstPath sq.u).at0) (hsnd hγ0 sq.u.at0)) ?_
          exact HEq.trans (B.toDepPresheaf.castObj_heq _ _).symm
            (B.toDepPresheaf.castObj_heq _ _).symm)
        (by
          refine HEq.trans (B.toDepPresheaf.subst_castObj_heq (CubeHom.inst1 (n + 2)) _ _) ?_
          refine HEq.trans (B.subst_comp (CubeHom.inst1 (n + 2))
            (CubeHom.lift (CubeHom.weaken2 n)) sq.u.val.2).symm ?_
          refine HEq.trans (B.subst_heq (by
            rw [CubeHom.inst_comp_lift, ← CubeHom.eval_top (CubeHom.weaken2 n),
              ← CubeHom.comp_inst]) rfl HEq.rfl) ?_
          refine HEq.trans (B.subst_comp (CubeHom.weaken2 n) (CubeHom.inst1 n) sq.u.val.2) ?_
          refine HEq.trans (B.subst_heq rfl (by
            rw [DepPresheaf.restrict_ext]
            apply Sigma.ext
            · exact hγ1
            · exact (sigmaFstPath sq.u).at1) (hsnd hγ1 sq.u.at1)) ?_
          exact HEq.trans (B.toDepPresheaf.castObj_heq _ _).symm
            (B.toDepPresheaf.castObj_heq _ _).symm)
      { val := hp.val
        at0 := HEq.trans hp.at0 (by
          unfold sigmaTranspCorner
          refine HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_
          refine HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_)
          refine (B.transport_heq (by rw [hev0.1, hev0.2]) ?_).symm
          exact HEq.trans (B.toDepPresheaf.castObj_heq _ _)
            (HEq.trans (B.toDepPresheaf.castObj_heq _ _)
              (B.toDepPresheaf.castObj_heq _ _).symm))
        at1 := HEq.trans hp.at1 (by
          unfold sigmaTranspCorner
          refine HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_
          refine HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_)
          refine (B.transport_heq (by rw [hev1.1, hev1.2]) ?_).symm
          exact HEq.trans (B.toDepPresheaf.castObj_heq _ _)
            (HEq.trans (B.toDepPresheaf.castObj_heq _ _)
              (B.toDepPresheaf.castObj_heq _ _).symm)) }
    d :=
      have hev0 : CubeHom.eval (CubeHom.inst0 (n + 2)) tV = ⊥ ∧
          CubeHom.eval (CubeHom.inst0 (n + 2)) ⊤ = ⊤ :=
        ⟨CubeHom.inst_eval_last _, CubeHom.eval_top _⟩
      have hev1 : CubeHom.eval (CubeHom.inst1 (n + 2)) tV = ⊤ ∧
          CubeHom.eval (CubeHom.inst1 (n + 2)) ⊤ = ⊤ :=
        ⟨CubeHom.inst_eval_last _, CubeHom.eval_top _⟩
      have hp := sigmaTranspEdge B δ tV ⊤
        (c₀ := B.toDepPresheaf.castObj (by rw [hev0.1, hev0.2]) cLD)
        (c₁ := B.toDepPresheaf.castObj (by rw [hev1.1, hev1.2]) cRD) eD
        (by
          refine HEq.trans (B.toDepPresheaf.subst_castObj_heq (CubeHom.inst0 (n + 2)) _ _) ?_
          refine HEq.trans (B.subst_comp (CubeHom.inst0 (n + 2))
            (CubeHom.lift (CubeHom.weaken2 n)) sq.d.val.2).symm ?_
          refine HEq.trans (B.subst_heq (by
            rw [CubeHom.inst_comp_lift, ← CubeHom.eval_bot (CubeHom.weaken2 n),
              ← CubeHom.comp_inst]) rfl HEq.rfl) ?_
          refine HEq.trans (B.subst_comp (CubeHom.weaken2 n) (CubeHom.inst0 n) sq.d.val.2) ?_
          refine HEq.trans (B.subst_heq rfl (by
            rw [DepPresheaf.restrict_ext]
            apply Sigma.ext
            · exact hγ0
            · exact (sigmaFstPath sq.d).at0) (hsnd hγ0 sq.d.at0)) ?_
          exact HEq.trans (B.toDepPresheaf.castObj_heq _ _).symm
            (B.toDepPresheaf.castObj_heq _ _).symm)
        (by
          refine HEq.trans (B.toDepPresheaf.subst_castObj_heq (CubeHom.inst1 (n + 2)) _ _) ?_
          refine HEq.trans (B.subst_comp (CubeHom.inst1 (n + 2))
            (CubeHom.lift (CubeHom.weaken2 n)) sq.d.val.2).symm ?_
          refine HEq.trans (B.subst_heq (by
            rw [CubeHom.inst_comp_lift, ← CubeHom.eval_top (CubeHom.weaken2 n),
              ← CubeHom.comp_inst]) rfl HEq.rfl) ?_
          refine HEq.trans (B.subst_comp (CubeHom.weaken2 n) (CubeHom.inst1 n) sq.d.val.2) ?_
          refine HEq.trans (B.subst_heq rfl (by
            rw [DepPresheaf.restrict_ext]
            apply Sigma.ext
            · exact hγ1
            · exact (sigmaFstPath sq.d).at1) (hsnd hγ1 sq.d.at1)) ?_
          exact HEq.trans (B.toDepPresheaf.castObj_heq _ _).symm
            (B.toDepPresheaf.castObj_heq _ _).symm)
      { val := hp.val
        at0 := HEq.trans hp.at0 (by
          unfold sigmaTranspCorner
          refine HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_
          refine HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_)
          refine (B.transport_heq (by rw [hev0.1, hev0.2]) ?_).symm
          exact HEq.trans (B.toDepPresheaf.castObj_heq _ _)
            (HEq.trans (B.toDepPresheaf.castObj_heq _ _)
              (B.toDepPresheaf.castObj_heq _ _).symm))
        at1 := HEq.trans hp.at1 (by
          unfold sigmaTranspCorner
          refine HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_
          refine HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_)
          refine (B.transport_heq (by rw [hev1.1, hev1.2]) ?_).symm
          exact HEq.trans (B.toDepPresheaf.castObj_heq _ _)
            (HEq.trans (B.toDepPresheaf.castObj_heq _ _)
              (B.toDepPresheaf.castObj_heq _ _).symm)) } }

private def sigmaSndMid {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    (B : KanType.{max u v, w} A.ext) (hB : SqFill B.toDepPresheaf)
    {n : ℕ} {γ : Γ.obj (op ⟨n⟩)}
    (sq : HomogHollowSquare (sigmaDep A B.toDepPresheaf) γ)
    (fA : FilledHomogSquare A (sigmaFstSq sq)) :
    B.obj ⟨CubicalSet.restrict (CubeHom.weaken2 n) γ, fA.val⟩ :=
  let iV : FreeDeMorgan (n + 2) := FreeDeMorgan.var (Fin.last n).castSucc
  let jV : FreeDeMorgan (n + 2) := FreeDeMorgan.var (Fin.last (n + 1))
  B.toDepPresheaf.castObj (by
    rw [← restrict_comp_ext, CubeHom.inst2_comp_weaken2, restrict_id_ext])
    (B.subst (CubeHom.inst2 iV jV) (hB.fill (sigmaSndTranspSq B sq fA)).val)

private theorem sigmaSndMid_atFace {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    (B : KanType.{max u v, w} A.ext) (hB : SqFill B.toDepPresheaf)
    {n : ℕ} {γ : Γ.obj (op ⟨n⟩)}
    (sq : HomogHollowSquare (sigmaDep A B.toDepPresheaf) γ)
    (fA : FilledHomogSquare A (sigmaFstSq sq))
    (f : CubeCat.mk (n + 1) ⟶ CubeCat.mk (n + 2))
    (f2 : CubeCat.mk (n + 3) ⟶ CubeCat.mk (n + 4))
    (r s : FreeDeMorgan (n + 3))
    {γ₀ : A.ext.obj (op ⟨n + 1⟩)} {e₀ : B.obj γ₀}
    (hγ₀ : CubicalSet.restrict f
      (⟨CubicalSet.restrict (CubeHom.weaken2 n) γ, fA.val⟩ : A.ext.obj (op ⟨n + 2⟩)) = γ₀)
    {he_ctx : CubicalSet.restrict (CubeHom.lift (CubeHom.weaken2 n)) γ₀ =
      CubicalSet.restrict (CubeHom.inst2 r s)
        (CubicalSet.restrict (CubeHom.lift2 (CubeHom.weaken (n + 2)))
          (CubicalSet.restrict (CubeHom.lift2 (CubeHom.weaken2 n))
            (⟨CubicalSet.restrict (CubeHom.weaken2 n) γ, fA.val⟩ : A.ext.obj (op ⟨n + 2⟩))))}
    (hcomp : f ≫ CubeHom.inst2 (FreeDeMorgan.var (Fin.last n).castSucc)
        (FreeDeMorgan.var (Fin.last (n + 1))) =
      CubeHom.snoc f (FreeDeMorgan.var (Fin.last n)) ≫ f2)
    (hf_w : f ≫ CubeHom.weaken2 n = CubeHom.weaken n)
    (hf2_w : f2 ≫ CubeHom.weaken2 (n + 2) = CubeHom.weaken (n + 2))
    (hr : CubeHom.eval (CubeHom.snoc f (FreeDeMorgan.var (Fin.last n))) r =
      CubeHom.eval f (FreeDeMorgan.var (Fin.last n).castSucc))
    (hs : CubeHom.eval (CubeHom.snoc f (FreeDeMorgan.var (Fin.last n))) s =
      CubeHom.eval f (FreeDeMorgan.var (Fin.last (n + 1))))
    (hat : B.subst f2 (hB.fill (sigmaSndTranspSq B sq fA)).val ≍
      sigmaTranspEdgeVal B ⟨CubicalSet.restrict (CubeHom.weaken2 n) γ, fA.val⟩ r s
        (B.toDepPresheaf.castObj he_ctx (B.subst (CubeHom.lift (CubeHom.weaken2 n)) e₀))) :
    let δ : A.ext.obj (op ⟨n + 2⟩) := ⟨CubicalSet.restrict (CubeHom.weaken2 n) γ, fA.val⟩
    let b : B.obj (CubicalSet.restrict f δ) := B.toDepPresheaf.castObj hγ₀.symm e₀
    B.subst f (sigmaSndMid B hB sq fA) =
      B.toDepPresheaf.castObj (by
        rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id])
        (B.transport (CubicalSet.restrict (CubeHom.weaken (n + 1))
          (CubicalSet.restrict f δ))
          (B.toDepPresheaf.castObj (by
            rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id])
            b)) := by
  intro δ b
  apply eq_of_heq
  unfold sigmaSndMid
  refine HEq.trans (B.toDepPresheaf.subst_castObj_heq f _ _) ?_
  refine HEq.trans (B.subst_comp f _ _).symm ?_
  refine HEq.trans (B.subst_heq hcomp rfl HEq.rfl) ?_
  refine HEq.trans (B.subst_comp (CubeHom.snoc f (FreeDeMorgan.var (Fin.last n))) f2 _) ?_
  refine HEq.trans (B.subst_heq rfl (by rw [← restrict_comp_ext, hf2_w]) hat) ?_
  dsimp only [sigmaTranspEdgeVal]
  refine HEq.trans (B.toDepPresheaf.subst_castObj_heq _ _ _) ?_
  refine HEq.trans (B.subst_transport _ _ _) ?_
  refine HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_)
  have hsq_eq : CubicalSet.restrict
      (CubeHom.lift (CubeHom.snoc f (FreeDeMorgan.var (Fin.last n))))
      (KanType.squareLine
        (CubicalSet.restrict (CubeHom.lift2 (CubeHom.weaken (n + 2)))
          (CubicalSet.restrict (CubeHom.lift2 (CubeHom.weaken2 n)) δ))
        r s
        (CubeHom.eval (CubeHom.weaken (n + 2)) (FreeDeMorgan.var (Fin.last n).castSucc))
        (CubeHom.eval (CubeHom.weaken (n + 2)) (FreeDeMorgan.var (Fin.last (n + 1))))) =
      CubicalSet.restrict (CubeHom.weaken (n + 1)) (CubicalSet.restrict f δ) := by
    have hmerge :
        CubeHom.inst2 (CubeHom.eval f (FreeDeMorgan.var (Fin.last n).castSucc))
            (CubeHom.eval f (FreeDeMorgan.var (Fin.last (n + 1)))) ≫
          CubeHom.lift2 (CubeHom.snoc f (FreeDeMorgan.var (Fin.last n))) ≫
          CubeHom.lift2 (CubeHom.weaken (n + 2)) ≫ CubeHom.lift2 (CubeHom.weaken2 n) = f := by
      rw [← CubeHom.lift2_comp, ← CubeHom.lift2_comp, ← Category.assoc,
        CubeHom.snoc_comp_weaken, hf_w, CubeHom.inst2_eq_snoc2,
        CubeHom.snoc2_comp_lift2, Category.id_comp, ← hf_w, CubeHom.eval_var, CubeHom.eval_var,
        ← CubeHom.eq_snoc2_weaken2 f]
    rw [KanType.restrict_lift_squareLine, hr, hs, ← CubeHom.eval_comp, ← CubeHom.eval_comp,
      CubeHom.snoc_comp_weaken, KanType.squareLine_self]
    congr 1
    rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp,
      Category.assoc, Category.assoc, hmerge]
  refine (B.transport_heq hsq_eq ?_).symm
  refine HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_
  refine HEq.trans (B.toDepPresheaf.subst_castObj_heq _ _ _) ?_
  refine HEq.trans (B.toDepPresheaf.subst_castObj_heq _ _ _) ?_
  refine HEq.trans (B.subst_comp _ (CubeHom.lift (CubeHom.weaken2 n)) e₀).symm ?_
  have hid : CubeHom.snoc f (FreeDeMorgan.var (Fin.last n)) ≫
      CubeHom.lift (CubeHom.weaken2 n) = 𝟙 (CubeCat.mk (n + 1)) := by
    rw [CubeHom.snoc_comp_lift, hf_w]
    have h := CubeHom.eq_snoc_weaken (𝟙 (CubeCat.mk (n + 1)))
    rw [Category.id_comp, CubeHom.id_toFun] at h
    exact h.symm
  refine HEq.trans (B.subst_heq hid rfl HEq.rfl) ?_
  exact HEq.trans (B.subst_id e₀)
    (HEq.trans (B.toDepPresheaf.castObj_heq _ _).symm (B.toDepPresheaf.castObj_heq _ _).symm)

private theorem sigmaSndMid_atL {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    (B : KanType.{max u v, w} A.ext) (hB : SqFill B.toDepPresheaf)
    {n : ℕ} {γ : Γ.obj (op ⟨n⟩)}
    (sq : HomogHollowSquare (sigmaDep A B.toDepPresheaf) γ)
    (fA : FilledHomogSquare A (sigmaFstSq sq)) :
    let δ : A.ext.obj (op ⟨n + 2⟩) := ⟨CubicalSet.restrict (CubeHom.weaken2 n) γ, fA.val⟩
    let bL : B.obj (CubicalSet.restrict (CubeHom.faceL n) δ) :=
      B.toDepPresheaf.castObj (sigmaDelta_faceL sq fA).symm sq.l.val.2
    B.subst (CubeHom.faceL n) (sigmaSndMid B hB sq fA) =
      B.toDepPresheaf.castObj (by
        rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id])
        (B.transport (CubicalSet.restrict (CubeHom.weaken (n + 1))
          (CubicalSet.restrict (CubeHom.faceL n) δ))
          (B.toDepPresheaf.castObj (by
            rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id])
            bL)) :=
  sigmaSndMid_atFace B hB sq fA (CubeHom.faceL n) (CubeHom.faceL (n + 2))
    ⊥ (FreeDeMorgan.var (Fin.last (n + 2))) (sigmaDelta_faceL sq fA)
    (by rw [CubeHom.comp_inst2, CubeHom.faceL_eval_penult, CubeHom.faceL_eval_last,
      CubeHom.snoc_comp_faceL])
    (CubeHom.faceL_comp_weaken2 n) (CubeHom.faceL_comp_weaken2 (n + 2))
    (by rw [CubeHom.eval_bot, CubeHom.faceL_eval_penult])
    (by rw [CubeHom.eval_var, CubeHom.snoc_toFun_last, CubeHom.faceL_eval_last])
    (hB.fill (sigmaSndTranspSq B sq fA)).atL

private theorem sigmaSndMid_atR {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    (B : KanType.{max u v, w} A.ext) (hB : SqFill B.toDepPresheaf)
    {n : ℕ} {γ : Γ.obj (op ⟨n⟩)}
    (sq : HomogHollowSquare (sigmaDep A B.toDepPresheaf) γ)
    (fA : FilledHomogSquare A (sigmaFstSq sq)) :
    let δ : A.ext.obj (op ⟨n + 2⟩) := ⟨CubicalSet.restrict (CubeHom.weaken2 n) γ, fA.val⟩
    let bR : B.obj (CubicalSet.restrict (CubeHom.faceR n) δ) :=
      B.toDepPresheaf.castObj (sigmaDelta_faceR sq fA).symm sq.r.val.2
    B.subst (CubeHom.faceR n) (sigmaSndMid B hB sq fA) =
      B.toDepPresheaf.castObj (by
        rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id])
        (B.transport (CubicalSet.restrict (CubeHom.weaken (n + 1))
          (CubicalSet.restrict (CubeHom.faceR n) δ))
          (B.toDepPresheaf.castObj (by
            rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id])
            bR)) :=
  sigmaSndMid_atFace B hB sq fA (CubeHom.faceR n) (CubeHom.faceR (n + 2))
    ⊤ (FreeDeMorgan.var (Fin.last (n + 2))) (sigmaDelta_faceR sq fA)
    (by rw [CubeHom.comp_inst2, CubeHom.faceR_eval_penult, CubeHom.faceR_eval_last,
      CubeHom.snoc_comp_faceR])
    (CubeHom.faceR_comp_weaken2 n) (CubeHom.faceR_comp_weaken2 (n + 2))
    (by rw [CubeHom.eval_top, CubeHom.faceR_eval_penult])
    (by rw [CubeHom.eval_var, CubeHom.snoc_toFun_last, CubeHom.faceR_eval_last])
    (hB.fill (sigmaSndTranspSq B sq fA)).atR

private theorem sigmaSndMid_atU {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    (B : KanType.{max u v, w} A.ext) (hB : SqFill B.toDepPresheaf)
    {n : ℕ} {γ : Γ.obj (op ⟨n⟩)}
    (sq : HomogHollowSquare (sigmaDep A B.toDepPresheaf) γ)
    (fA : FilledHomogSquare A (sigmaFstSq sq)) :
    let δ : A.ext.obj (op ⟨n + 2⟩) := ⟨CubicalSet.restrict (CubeHom.weaken2 n) γ, fA.val⟩
    let bU : B.obj (CubicalSet.restrict (CubeHom.faceU n) δ) :=
      B.toDepPresheaf.castObj (sigmaDelta_faceU sq fA).symm sq.u.val.2
    B.subst (CubeHom.faceU n) (sigmaSndMid B hB sq fA) =
      B.toDepPresheaf.castObj (by
        rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id])
        (B.transport (CubicalSet.restrict (CubeHom.weaken (n + 1))
          (CubicalSet.restrict (CubeHom.faceU n) δ))
          (B.toDepPresheaf.castObj (by
            rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id])
            bU)) :=
  sigmaSndMid_atFace B hB sq fA (CubeHom.faceU n) (CubeHom.faceU (n + 2))
    (FreeDeMorgan.var (Fin.last (n + 2))) ⊥ (sigmaDelta_faceU sq fA)
    (by rw [CubeHom.comp_inst2, CubeHom.faceU_eval_penult, CubeHom.faceU_eval_last,
      CubeHom.snoc_comp_faceU])
    (CubeHom.faceU_comp_weaken2 n) (CubeHom.faceU_comp_weaken2 (n + 2))
    (by rw [CubeHom.eval_var, CubeHom.snoc_toFun_last, CubeHom.faceU_eval_penult])
    (by rw [CubeHom.eval_bot, CubeHom.faceU_eval_last])
    (hB.fill (sigmaSndTranspSq B sq fA)).atU

private theorem sigmaSndMid_atD {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    (B : KanType.{max u v, w} A.ext) (hB : SqFill B.toDepPresheaf)
    {n : ℕ} {γ : Γ.obj (op ⟨n⟩)}
    (sq : HomogHollowSquare (sigmaDep A B.toDepPresheaf) γ)
    (fA : FilledHomogSquare A (sigmaFstSq sq)) :
    let δ : A.ext.obj (op ⟨n + 2⟩) := ⟨CubicalSet.restrict (CubeHom.weaken2 n) γ, fA.val⟩
    let bD : B.obj (CubicalSet.restrict (CubeHom.faceD n) δ) :=
      B.toDepPresheaf.castObj (sigmaDelta_faceD sq fA).symm sq.d.val.2
    B.subst (CubeHom.faceD n) (sigmaSndMid B hB sq fA) =
      B.toDepPresheaf.castObj (by
        rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id])
        (B.transport (CubicalSet.restrict (CubeHom.weaken (n + 1))
          (CubicalSet.restrict (CubeHom.faceD n) δ))
          (B.toDepPresheaf.castObj (by
            rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id])
            bD)) :=
  sigmaSndMid_atFace B hB sq fA (CubeHom.faceD n) (CubeHom.faceD (n + 2))
    (FreeDeMorgan.var (Fin.last (n + 2))) ⊤ (sigmaDelta_faceD sq fA)
    (by rw [CubeHom.comp_inst2, CubeHom.faceD_eval_penult, CubeHom.faceD_eval_last,
      CubeHom.snoc_comp_faceD])
    (CubeHom.faceD_comp_weaken2 n) (CubeHom.faceD_comp_weaken2 (n + 2))
    (by rw [CubeHom.eval_var, CubeHom.snoc_toFun_last, CubeHom.faceD_eval_penult])
    (by rw [CubeHom.eval_top, CubeHom.faceD_eval_last])
    (hB.fill (sigmaSndTranspSq B sq fA)).atD

private def sigmaAlignPath {Γ : CubicalSet.{u}} (B : KanType.{u, w} Γ) {n : ℕ}
    {δ : Γ.obj (op ⟨n⟩)} {lhs b : B.obj δ}
    (hlhs : lhs = B.toDepPresheaf.castObj (by
      rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id])
      (B.transport (CubicalSet.restrict (CubeHom.weaken n) δ)
        (B.toDepPresheaf.castObj (by
          rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]) b))) :
    Path B.toDepPresheaf lhs b where
  val := (B.transportRefl b).val
  at0 := by rw [hlhs]; exact (B.transportRefl b).at0
  at1 := (B.transportRefl b).at1

private def sigmaSndFill {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    (B : KanType.{max u v, w} A.ext) (hB : SqFill B.toDepPresheaf)
    {n : ℕ} {γ : Γ.obj (op ⟨n⟩)}
    (sq : HomogHollowSquare (sigmaDep A B.toDepPresheaf) γ)
    (fA : FilledHomogSquare A (sigmaFstSq sq)) :
    B.obj ⟨CubicalSet.restrict (CubeHom.weaken2 n) γ, fA.val⟩ :=
  let δ : A.ext.obj (op ⟨n + 2⟩) := ⟨CubicalSet.restrict (CubeHom.weaken2 n) γ, fA.val⟩
  let bL : B.obj (CubicalSet.restrict (CubeHom.faceL n) δ) :=
    B.toDepPresheaf.castObj (sigmaDelta_faceL sq fA).symm sq.l.val.2
  let bR : B.obj (CubicalSet.restrict (CubeHom.faceR n) δ) :=
    B.toDepPresheaf.castObj (sigmaDelta_faceR sq fA).symm sq.r.val.2
  let bU : B.obj (CubicalSet.restrict (CubeHom.faceU n) δ) :=
    B.toDepPresheaf.castObj (sigmaDelta_faceU sq fA).symm sq.u.val.2
  let bD : B.obj (CubicalSet.restrict (CubeHom.faceD n) δ) :=
    B.toDepPresheaf.castObj (sigmaDelta_faceD sq fA).symm sq.d.val.2
  let pl := sigmaAlignPath B (sigmaSndMid_atL B hB sq fA)
  let pr := sigmaAlignPath B (sigmaSndMid_atR B hB sq fA)
  let pu := sigmaAlignPath B (sigmaSndMid_atU B hB sq fA)
  let pd := sigmaAlignPath B (sigmaSndMid_atD B hB sq fA)
  let hsnd : ∀ {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂)
      {x₁ : Σ a : A.obj γ₁, B.obj ⟨γ₁, a⟩} {x₂ : Σ a : A.obj γ₂, B.obj ⟨γ₂, a⟩},
      x₁ ≍ x₂ → x₁.2 ≍ x₂.2 := by
    rintro _ _ rfl _ _ hx; cases hx; exact HEq.rfl
  let hγ0 : CubicalSet.restrict (CubeHom.inst0 n) (CubicalSet.restrict (CubeHom.weaken n) γ) =
      γ := by
    rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]
  let hγ1 : CubicalSet.restrict (CubeHom.inst1 n) (CubicalSet.restrict (CubeHom.weaken n) γ) =
      γ := by
    rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]
  let hcs := sigmaDelta_corner sq fA
  B.hcompSquare (sigmaSndMid B hB sq fA) pl pr pu pd
    (HEq.trans (B.subst_transportRefl (CubeHom.inst0 n) (by
        rw [← restrict_comp_ext, CubeHom.inst0_comp_faceL, hcs.1])
        (HEq.trans (B.toDepPresheaf.subst_castObj_heq (CubeHom.inst0 n) _ _) (hsnd hγ0 sq.l.at0)))
      (B.subst_transportRefl (CubeHom.inst0 n) (by
        rw [← restrict_comp_ext, CubeHom.inst0_comp_faceU, hcs.1])
        (HEq.trans (B.toDepPresheaf.subst_castObj_heq (CubeHom.inst0 n) _ _)
          (hsnd hγ0 sq.u.at0))).symm)
    (HEq.trans (B.subst_transportRefl (CubeHom.inst0 n) (by
        rw [← restrict_comp_ext, CubeHom.inst0_comp_faceR, hcs.2.1])
        (HEq.trans (B.toDepPresheaf.subst_castObj_heq (CubeHom.inst0 n) _ _) (hsnd hγ0 sq.r.at0)))
      (B.subst_transportRefl (CubeHom.inst1 n) (by
        rw [← restrict_comp_ext, CubeHom.inst1_comp_faceU, hcs.2.1])
        (HEq.trans (B.toDepPresheaf.subst_castObj_heq (CubeHom.inst1 n) _ _)
          (hsnd hγ1 sq.u.at1))).symm)
    (HEq.trans (B.subst_transportRefl (CubeHom.inst1 n) (by
        rw [← restrict_comp_ext, CubeHom.inst1_comp_faceL, hcs.2.2.1])
        (HEq.trans (B.toDepPresheaf.subst_castObj_heq (CubeHom.inst1 n) _ _) (hsnd hγ1 sq.l.at1)))
      (B.subst_transportRefl (CubeHom.inst0 n) (by
        rw [← restrict_comp_ext, CubeHom.inst0_comp_faceD, hcs.2.2.1])
        (HEq.trans (B.toDepPresheaf.subst_castObj_heq (CubeHom.inst0 n) _ _)
          (hsnd hγ0 sq.d.at0))).symm)
    (HEq.trans (B.subst_transportRefl (CubeHom.inst1 n) (by
        rw [← restrict_comp_ext, CubeHom.inst1_comp_faceR, hcs.2.2.2])
        (HEq.trans (B.toDepPresheaf.subst_castObj_heq (CubeHom.inst1 n) _ _) (hsnd hγ1 sq.r.at1)))
      (B.subst_transportRefl (CubeHom.inst1 n) (by
        rw [← restrict_comp_ext, CubeHom.inst1_comp_faceD, hcs.2.2.2])
        (HEq.trans (B.toDepPresheaf.subst_castObj_heq (CubeHom.inst1 n) _ _)
          (hsnd hγ1 sq.d.at1))).symm)

private theorem sigmaTranspCorner_subst {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    (B : KanType.{max u v, w} A.ext) {m n : ℕ} (τ : CubeCat.mk m ⟶ CubeCat.mk n)
    {δ₁ : A.ext.obj (op ⟨n + 2⟩)} {δ₂ : A.ext.obj (op ⟨m + 2⟩)}
    (hδ : CubicalSet.restrict (CubeHom.lift2 τ) δ₁ = δ₂)
    (r s : FreeDeMorgan (n + 2))
    {c₁ : B.obj (CubicalSet.restrict (CubeHom.inst2 r s)
      (CubicalSet.restrict (CubeHom.lift2 (CubeHom.weaken2 n)) δ₁))}
    {c₂ : B.obj (CubicalSet.restrict
      (CubeHom.inst2 (CubeHom.eval (CubeHom.lift2 τ) r) (CubeHom.eval (CubeHom.lift2 τ) s))
      (CubicalSet.restrict (CubeHom.lift2 (CubeHom.weaken2 m)) δ₂))}
    (hc : B.subst (CubeHom.lift2 τ) c₁ ≍ c₂) :
    B.subst (CubeHom.lift2 τ) (sigmaTranspCorner B δ₁ r s c₁) ≍
      sigmaTranspCorner B δ₂ (CubeHom.eval (CubeHom.lift2 τ) r)
        (CubeHom.eval (CubeHom.lift2 τ) s) c₂ := by
  unfold sigmaTranspCorner
  refine HEq.trans (B.toDepPresheaf.subst_castObj_heq (CubeHom.lift2 τ) _ _) ?_
  refine HEq.trans (B.subst_transport (CubeHom.lift2 τ) _ _) ?_
  refine HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_)
  refine (B.transport_heq ?_ ?_).symm
  · rw [KanType.restrict_lift_squareLine, CubeHom.lift2_eval_penult, CubeHom.lift2_eval_last,
      ← CubicalSet.restrict_comp, ← CubeHom.lift2_comp, CubeHom.lift2_comp_weaken2,
      CubeHom.lift2_comp, CubicalSet.restrict_comp, hδ]
  · refine HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_
    refine HEq.trans (B.toDepPresheaf.subst_castObj_heq (CubeHom.lift2 τ) _ _) ?_
    exact HEq.trans hc (B.toDepPresheaf.castObj_heq _ _).symm

private theorem sigmaTranspEdge_subst {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    (B : KanType.{max u v, w} A.ext) {m n : ℕ} (τ : CubeCat.mk m ⟶ CubeCat.mk n)
    {δ₁ : A.ext.obj (op ⟨n + 2⟩)} {δ₂ : A.ext.obj (op ⟨m + 2⟩)}
    (hδ : CubicalSet.restrict (CubeHom.lift2 τ) δ₁ = δ₂)
    {r₁ s₁ : FreeDeMorgan (n + 3)} {r₂ s₂ : FreeDeMorgan (m + 3)}
    (hr : CubeHom.eval (CubeHom.lift (CubeHom.lift2 τ)) r₁ = r₂)
    (hs : CubeHom.eval (CubeHom.lift (CubeHom.lift2 τ)) s₁ = s₂)
    {c₀₁ c₁₁ c₀₂ c₁₂} {edge₁ edge₂} {h0₁ h1₁ h0₂ h1₂}
    (hedge : B.subst (CubeHom.lift (CubeHom.lift2 τ)) edge₁ ≍ edge₂) :
    B.subst (CubeHom.lift (CubeHom.lift2 τ))
      (sigmaTranspEdge B δ₁ r₁ s₁ (c₀ := c₀₁) (c₁ := c₁₁) edge₁ h0₁ h1₁).val ≍
    (sigmaTranspEdge B δ₂ r₂ s₂ (c₀ := c₀₂) (c₁ := c₁₂) edge₂ h0₂ h1₂).val := by
  subst hr; subst hs
  unfold sigmaTranspEdge
  dsimp only
  refine HEq.trans (B.toDepPresheaf.subst_castObj_heq (CubeHom.lift (CubeHom.lift2 τ)) _ _) ?_
  refine HEq.trans (B.subst_transport (CubeHom.lift (CubeHom.lift2 τ)) _ _) ?_
  refine HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_)
  refine (B.transport_heq ?_ ?_).symm
  · rw [KanType.restrict_lift_squareLine, CubeHom.lift_eval_weaken, CubeHom.lift_eval_weaken,
      CubeHom.lift2_eval_penult, CubeHom.lift2_eval_last, ← CubicalSet.restrict_comp,
      ← CubicalSet.restrict_comp, ← CubeHom.lift2_comp, ← CubeHom.lift2_comp,
      CubeHom.lift_comp_weaken, Category.assoc, CubeHom.lift2_comp_weaken2,
      ← Category.assoc, CubeHom.lift2_comp, CubeHom.lift2_comp, CubicalSet.restrict_comp,
      CubicalSet.restrict_comp, hδ]
  · refine HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_
    refine HEq.trans (B.toDepPresheaf.subst_castObj_heq (CubeHom.lift (CubeHom.lift2 τ)) _ _) ?_
    exact HEq.trans hedge (B.toDepPresheaf.castObj_heq _ _).symm

/-- **Theorem 4.8** (`SqFill-Sigma`, `paper.md` line 403):
If `A` and every fiber `B a` satisfy `SqFill` (with `B` a Kan family over `A.ext`), then the
dependent pair type `Σ (a : A), B a` satisfies `SqFill` via the transport-fill-align proof. -/
def sqFill_sigma {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    (B : KanType.{max u v, w} A.ext) (hA : SqFill A) (hB : SqFill B.toDepPresheaf) :
    SqFill (sigmaDep A B.toDepPresheaf) where
  fill {n γ} sq :=
    let fA := hA.fill (sigmaFstSq sq)
    let valB := sigmaSndFill B hB sq fA
    { val := ⟨fA.val, valB⟩
      atL := by
        dsimp only [sigmaDep]
        have hγ : CubicalSet.restrict (CubeHom.faceL n)
            (CubicalSet.restrict (CubeHom.weaken2 n) γ) =
            CubicalSet.restrict (CubeHom.weaken n) γ := by
          rw [← CubicalSet.restrict_comp, CubeHom.faceL_comp_weaken2]
        have hsig : ∀ {γ₁ γ₂ : Γ.obj (op ⟨n + 1⟩)} (h : γ₁ = γ₂)
            {a₁ : A.obj γ₁} {a₂ : A.obj γ₂} (ha : a₁ ≍ a₂)
            {b₁ : B.obj ⟨γ₁, a₁⟩} {b₂ : B.obj ⟨γ₂, a₂⟩} (hb : b₁ ≍ b₂),
            (⟨a₁, b₁⟩ : Σ a : A.obj γ₁, B.obj ⟨γ₁, a⟩) ≍
              (⟨a₂, b₂⟩ : Σ a : A.obj γ₂, B.obj ⟨γ₂, a⟩) := by
          rintro _ _ rfl _ _ ha _ _ hb; cases ha; cases hb; exact HEq.rfl
        refine hsig hγ fA.atL ?_
        dsimp only [valB, sigmaSndFill]
        exact HEq.trans (heq_of_eq (B.hcompSquare_atL _ _ _ _ _ _ _ _ _))
          (B.toDepPresheaf.castObj_heq _ _)
      atR := by
        dsimp only [sigmaDep]
        have hγ : CubicalSet.restrict (CubeHom.faceR n)
            (CubicalSet.restrict (CubeHom.weaken2 n) γ) =
            CubicalSet.restrict (CubeHom.weaken n) γ := by
          rw [← CubicalSet.restrict_comp, CubeHom.faceR_comp_weaken2]
        have hsig : ∀ {γ₁ γ₂ : Γ.obj (op ⟨n + 1⟩)} (h : γ₁ = γ₂)
            {a₁ : A.obj γ₁} {a₂ : A.obj γ₂} (ha : a₁ ≍ a₂)
            {b₁ : B.obj ⟨γ₁, a₁⟩} {b₂ : B.obj ⟨γ₂, a₂⟩} (hb : b₁ ≍ b₂),
            (⟨a₁, b₁⟩ : Σ a : A.obj γ₁, B.obj ⟨γ₁, a⟩) ≍
              (⟨a₂, b₂⟩ : Σ a : A.obj γ₂, B.obj ⟨γ₂, a⟩) := by
          rintro _ _ rfl _ _ ha _ _ hb; cases ha; cases hb; exact HEq.rfl
        refine hsig hγ fA.atR ?_
        dsimp only [valB, sigmaSndFill]
        exact HEq.trans (heq_of_eq (B.hcompSquare_atR _ _ _ _ _ _ _ _ _))
          (B.toDepPresheaf.castObj_heq _ _)
      atU := by
        dsimp only [sigmaDep]
        have hγ : CubicalSet.restrict (CubeHom.faceU n)
            (CubicalSet.restrict (CubeHom.weaken2 n) γ) =
            CubicalSet.restrict (CubeHom.weaken n) γ := by
          rw [← CubicalSet.restrict_comp, CubeHom.faceU_comp_weaken2]
        have hsig : ∀ {γ₁ γ₂ : Γ.obj (op ⟨n + 1⟩)} (h : γ₁ = γ₂)
            {a₁ : A.obj γ₁} {a₂ : A.obj γ₂} (ha : a₁ ≍ a₂)
            {b₁ : B.obj ⟨γ₁, a₁⟩} {b₂ : B.obj ⟨γ₂, a₂⟩} (hb : b₁ ≍ b₂),
            (⟨a₁, b₁⟩ : Σ a : A.obj γ₁, B.obj ⟨γ₁, a⟩) ≍
              (⟨a₂, b₂⟩ : Σ a : A.obj γ₂, B.obj ⟨γ₂, a⟩) := by
          rintro _ _ rfl _ _ ha _ _ hb; cases ha; cases hb; exact HEq.rfl
        refine hsig hγ fA.atU ?_
        dsimp only [valB, sigmaSndFill]
        exact HEq.trans (heq_of_eq (B.hcompSquare_atU _ _ _ _ _ _ _ _ _))
          (B.toDepPresheaf.castObj_heq _ _)
      atD := by
        dsimp only [sigmaDep]
        have hγ : CubicalSet.restrict (CubeHom.faceD n)
            (CubicalSet.restrict (CubeHom.weaken2 n) γ) =
            CubicalSet.restrict (CubeHom.weaken n) γ := by
          rw [← CubicalSet.restrict_comp, CubeHom.faceD_comp_weaken2]
        have hsig : ∀ {γ₁ γ₂ : Γ.obj (op ⟨n + 1⟩)} (h : γ₁ = γ₂)
            {a₁ : A.obj γ₁} {a₂ : A.obj γ₂} (ha : a₁ ≍ a₂)
            {b₁ : B.obj ⟨γ₁, a₁⟩} {b₂ : B.obj ⟨γ₂, a₂⟩} (hb : b₁ ≍ b₂),
            (⟨a₁, b₁⟩ : Σ a : A.obj γ₁, B.obj ⟨γ₁, a⟩) ≍
              (⟨a₂, b₂⟩ : Σ a : A.obj γ₂, B.obj ⟨γ₂, a⟩) := by
          rintro _ _ rfl _ _ ha _ _ hb; cases ha; cases hb; exact HEq.rfl
        refine hsig hγ fA.atD ?_
        dsimp only [valB, sigmaSndFill]
        exact HEq.trans (heq_of_eq (B.hcompSquare_atD _ _ _ _ _ _ _ _ _))
          (B.toDepPresheaf.castObj_heq _ _) }
  natural {m n} τ {γ} sq := by
    dsimp only [sigmaDep]
    have hγ : CubicalSet.restrict (CubeHom.lift2 τ) (CubicalSet.restrict (CubeHom.weaken2 n) γ) =
        CubicalSet.restrict (CubeHom.weaken2 m) (CubicalSet.restrict τ γ) := by
      rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.lift2_comp_weaken2]
    have hA_nat : A.subst (CubeHom.lift2 τ) (hA.fill (sigmaFstSq sq)).val ≍
        (hA.fill (sigmaFstSq (sq.subst τ))).val := by
      refine HEq.trans (hA.natural τ (sigmaFstSq sq)) ?_
      rw [sigmaFstSq_subst τ sq]
    have hδ : CubicalSet.restrict (Γ := A.ext) (CubeHom.lift2 τ)
        ⟨CubicalSet.restrict (CubeHom.weaken2 n) γ, (hA.fill (sigmaFstSq sq)).val⟩ =
        ⟨CubicalSet.restrict (CubeHom.weaken2 m) (CubicalSet.restrict τ γ),
          (hA.fill (sigmaFstSq (sq.subst τ))).val⟩ := by
      rw [DepPresheaf.restrict_ext]
      exact Sigma.ext hγ hA_nat
    have hsig : ∀ {γ₁ γ₂ : Γ.obj (op ⟨m + 2⟩)} (h : γ₁ = γ₂)
        {a₁ : A.obj γ₁} {a₂ : A.obj γ₂} (ha : a₁ ≍ a₂)
        {b₁ : B.obj ⟨γ₁, a₁⟩} {b₂ : B.obj ⟨γ₂, a₂⟩} (hb : b₁ ≍ b₂),
        (⟨a₁, b₁⟩ : Σ a : A.obj γ₁, B.obj ⟨γ₁, a⟩) ≍
          (⟨a₂, b₂⟩ : Σ a : A.obj γ₂, B.obj ⟨γ₂, a⟩) := by
      rintro _ _ rfl _ _ ha _ _ hb; cases ha; cases hb; exact HEq.rfl
    refine hsig hγ hA_nat ?_
    have hmid : B.subst (CubeHom.lift2 τ) (sigmaSndMid B hB sq (hA.fill (sigmaFstSq sq))) ≍
        sigmaSndMid B hB (sq.subst τ) (hA.fill (sigmaFstSq (sq.subst τ))) := by
      unfold sigmaSndMid
      refine HEq.trans (B.toDepPresheaf.subst_castObj_heq (CubeHom.lift2 τ) _ _) ?_
      refine HEq.trans (B.subst_comp (CubeHom.lift2 τ) _ _).symm ?_
      refine HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_)
      have hcomm : CubeHom.lift2 τ ≫
          CubeHom.inst2 (FreeDeMorgan.var (Fin.last n).castSucc)
            (FreeDeMorgan.var (Fin.last (n + 1))) =
          CubeHom.inst2 (FreeDeMorgan.var (Fin.last m).castSucc)
            (FreeDeMorgan.var (Fin.last (m + 1))) ≫ CubeHom.lift2 (CubeHom.lift2 τ) := by
        rw [CubeHom.comp_inst2, CubeHom.lift2_eval_penult, CubeHom.lift2_eval_last,
          CubeHom.inst2_comp_lift2]
      refine HEq.symm (HEq.trans (B.subst_heq hcomm rfl HEq.rfl) ?_)
      refine HEq.trans (B.subst_comp _ (CubeHom.lift2 (CubeHom.lift2 τ)) _) ?_
      have hnatB := hB.natural (CubeHom.lift2 τ) (sigmaSndTranspSq B sq (hA.fill (sigmaFstSq sq)))
      refine B.subst_heq rfl (by
        rw [← restrict_comp_ext, CubeHom.lift2_comp_weaken2, restrict_comp_ext, hδ]) ?_
      refine HEq.trans hnatB ?_
      refine hB.fill_heq hδ ?_
      have hsnd1 : ∀ {γ₁ γ₂ : Γ.obj (op ⟨m + 1⟩)} (h : γ₁ = γ₂)
          {x₁ : Σ a : A.obj γ₁, B.obj ⟨γ₁, a⟩} {x₂ : Σ a : A.obj γ₂, B.obj ⟨γ₂, a⟩},
          x₁ ≍ x₂ → x₁.2 ≍ x₂.2 := by
        rintro _ _ rfl _ _ hx; cases hx; exact HEq.rfl
      have hγ_l : CubicalSet.restrict (CubeHom.lift τ) (CubicalSet.restrict (CubeHom.weaken n) γ) =
          CubicalSet.restrict (CubeHom.weaken m) (CubicalSet.restrict τ γ) := by
        rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.lift_comp_weaken]
      have hedge_sub : ∀ {a₁ : A.obj (CubicalSet.restrict (CubeHom.weaken n) γ)}
          {a₂ : A.obj (CubicalSet.restrict (CubeHom.weaken m) (CubicalSet.restrict τ γ))}
          (ha : A.subst (CubeHom.lift τ) a₁ ≍ a₂)
          {x : B.obj ⟨CubicalSet.restrict (CubeHom.weaken n) γ, a₁⟩}
          {y : B.obj ⟨CubicalSet.restrict (CubeHom.weaken m) (CubicalSet.restrict τ γ), a₂⟩},
          B.subst (CubeHom.lift τ) x ≍ y →
          B.subst (CubeHom.lift (CubeHom.lift2 τ)) (B.subst (CubeHom.lift (CubeHom.weaken2 n)) x) ≍
            B.subst (CubeHom.lift (CubeHom.weaken2 m)) y := fun {a₁ a₂} ha {x y} hxy ↦ by
        refine HEq.trans (B.subst_comp (CubeHom.lift (CubeHom.lift2 τ))
          (CubeHom.lift (CubeHom.weaken2 n)) x).symm ?_
        refine HEq.trans (B.subst_heq (by
          rw [← CubeHom.lift_comp, CubeHom.lift2_comp_weaken2, CubeHom.lift_comp]) rfl HEq.rfl) ?_
        refine HEq.trans (B.subst_comp (CubeHom.lift (CubeHom.weaken2 m)) (CubeHom.lift τ) x) ?_
        exact B.subst_heq rfl (by
          rw [DepPresheaf.restrict_ext]; exact Sigma.ext hγ_l ha) hxy
      refine HomogHollowSquare.heq_of_fields hδ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · have htr := sigmaTranspCorner_subst B τ hδ ⊥ ⊥
          (c₁ := B.toDepPresheaf.castObj (by
            rw [← CubeHom.eval_bot (CubeHom.weaken2 n),
              restrict_inst2_lift2_weaken2_ext, (sigmaDelta_corner sq _).1])
            (B.subst (CubeHom.weaken2 n) sq.lu.2))
          (c₂ := B.toDepPresheaf.castObj (by
            rw [CubeHom.eval_bot, ← CubeHom.eval_bot (CubeHom.weaken2 m),
              restrict_inst2_lift2_weaken2_ext, (sigmaDelta_corner (sq.subst τ) _).1])
            (B.subst (CubeHom.weaken2 m) (sq.subst τ).lu.2))
          (by
            refine HEq.trans (B.toDepPresheaf.subst_castObj_heq (CubeHom.lift2 τ) _ _) ?_
            refine HEq.trans (B.subst_comp (CubeHom.lift2 τ) (CubeHom.weaken2 n) sq.lu.2).symm ?_
            refine HEq.trans (B.subst_heq (CubeHom.lift2_comp_weaken2 τ) rfl HEq.rfl) ?_
            refine HEq.trans (B.subst_comp (CubeHom.weaken2 m) τ sq.lu.2) ?_
            exact (B.toDepPresheaf.castObj_heq _ _).symm)
        refine HEq.trans htr ?_
        unfold sigmaTranspCorner
        refine HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_
        refine HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_)
        refine (B.transport_heq (by rw [CubeHom.eval_bot]) ?_).symm
        exact HEq.trans (B.toDepPresheaf.castObj_heq _ _)
          (HEq.trans (B.toDepPresheaf.castObj_heq _ _)
            (HEq.trans (B.toDepPresheaf.castObj_heq _ _).symm
              (B.toDepPresheaf.castObj_heq _ _).symm))
      · have htr := sigmaTranspCorner_subst B τ hδ ⊤ ⊥
          (c₁ := B.toDepPresheaf.castObj (by
            rw [← CubeHom.eval_top (CubeHom.weaken2 n), ← CubeHom.eval_bot (CubeHom.weaken2 n),
              restrict_inst2_lift2_weaken2_ext, (sigmaDelta_corner sq _).2.1])
            (B.subst (CubeHom.weaken2 n) sq.ru.2))
          (c₂ := B.toDepPresheaf.castObj (by
            rw [CubeHom.eval_top, CubeHom.eval_bot, ← CubeHom.eval_top (CubeHom.weaken2 m),
              ← CubeHom.eval_bot (CubeHom.weaken2 m), restrict_inst2_lift2_weaken2_ext,
              (sigmaDelta_corner (sq.subst τ) _).2.1])
            (B.subst (CubeHom.weaken2 m) (sq.subst τ).ru.2))
          (by
            refine HEq.trans (B.toDepPresheaf.subst_castObj_heq (CubeHom.lift2 τ) _ _) ?_
            refine HEq.trans (B.subst_comp (CubeHom.lift2 τ) (CubeHom.weaken2 n) sq.ru.2).symm ?_
            refine HEq.trans (B.subst_heq (CubeHom.lift2_comp_weaken2 τ) rfl HEq.rfl) ?_
            refine HEq.trans (B.subst_comp (CubeHom.weaken2 m) τ sq.ru.2) ?_
            exact (B.toDepPresheaf.castObj_heq _ _).symm)
        refine HEq.trans htr ?_
        unfold sigmaTranspCorner
        refine HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_
        refine HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_)
        refine (B.transport_heq (by rw [CubeHom.eval_top, CubeHom.eval_bot]) ?_).symm
        exact HEq.trans (B.toDepPresheaf.castObj_heq _ _)
          (HEq.trans (B.toDepPresheaf.castObj_heq _ _)
            (HEq.trans (B.toDepPresheaf.castObj_heq _ _).symm
              (B.toDepPresheaf.castObj_heq _ _).symm))
      · have htr := sigmaTranspCorner_subst B τ hδ ⊥ ⊤
          (c₁ := B.toDepPresheaf.castObj (by
            rw [← CubeHom.eval_bot (CubeHom.weaken2 n), ← CubeHom.eval_top (CubeHom.weaken2 n),
              restrict_inst2_lift2_weaken2_ext, (sigmaDelta_corner sq _).2.2.1])
            (B.subst (CubeHom.weaken2 n) sq.ld.2))
          (c₂ := B.toDepPresheaf.castObj (by
            rw [CubeHom.eval_bot, CubeHom.eval_top, ← CubeHom.eval_bot (CubeHom.weaken2 m),
              ← CubeHom.eval_top (CubeHom.weaken2 m), restrict_inst2_lift2_weaken2_ext,
              (sigmaDelta_corner (sq.subst τ) _).2.2.1])
            (B.subst (CubeHom.weaken2 m) (sq.subst τ).ld.2))
          (by
            refine HEq.trans (B.toDepPresheaf.subst_castObj_heq (CubeHom.lift2 τ) _ _) ?_
            refine HEq.trans (B.subst_comp (CubeHom.lift2 τ) (CubeHom.weaken2 n) sq.ld.2).symm ?_
            refine HEq.trans (B.subst_heq (CubeHom.lift2_comp_weaken2 τ) rfl HEq.rfl) ?_
            refine HEq.trans (B.subst_comp (CubeHom.weaken2 m) τ sq.ld.2) ?_
            exact (B.toDepPresheaf.castObj_heq _ _).symm)
        refine HEq.trans htr ?_
        unfold sigmaTranspCorner
        refine HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_
        refine HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_)
        refine (B.transport_heq (by rw [CubeHom.eval_bot, CubeHom.eval_top]) ?_).symm
        exact HEq.trans (B.toDepPresheaf.castObj_heq _ _)
          (HEq.trans (B.toDepPresheaf.castObj_heq _ _)
            (HEq.trans (B.toDepPresheaf.castObj_heq _ _).symm
              (B.toDepPresheaf.castObj_heq _ _).symm))
      · have htr := sigmaTranspCorner_subst B τ hδ ⊤ ⊤
          (c₁ := B.toDepPresheaf.castObj (by
            rw [← CubeHom.eval_top (CubeHom.weaken2 n),
              restrict_inst2_lift2_weaken2_ext, (sigmaDelta_corner sq _).2.2.2])
            (B.subst (CubeHom.weaken2 n) sq.rd.2))
          (c₂ := B.toDepPresheaf.castObj (by
            rw [CubeHom.eval_top, ← CubeHom.eval_top (CubeHom.weaken2 m),
              restrict_inst2_lift2_weaken2_ext, (sigmaDelta_corner (sq.subst τ) _).2.2.2])
            (B.subst (CubeHom.weaken2 m) (sq.subst τ).rd.2))
          (by
            refine HEq.trans (B.toDepPresheaf.subst_castObj_heq (CubeHom.lift2 τ) _ _) ?_
            refine HEq.trans (B.subst_comp (CubeHom.lift2 τ) (CubeHom.weaken2 n) sq.rd.2).symm ?_
            refine HEq.trans (B.subst_heq (CubeHom.lift2_comp_weaken2 τ) rfl HEq.rfl) ?_
            refine HEq.trans (B.subst_comp (CubeHom.weaken2 m) τ sq.rd.2) ?_
            exact (B.toDepPresheaf.castObj_heq _ _).symm)
        refine HEq.trans htr ?_
        unfold sigmaTranspCorner
        refine HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_
        refine HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_)
        refine (B.transport_heq (by rw [CubeHom.eval_top]) ?_).symm
        exact HEq.trans (B.toDepPresheaf.castObj_heq _ _)
          (HEq.trans (B.toDepPresheaf.castObj_heq _ _)
            (HEq.trans (B.toDepPresheaf.castObj_heq _ _).symm
              (B.toDepPresheaf.castObj_heq _ _).symm))
      · refine HEq.trans (Path.subst_val_heq (CubeHom.lift2 τ) _) ?_
        dsimp only [sigmaSndTranspSq]
        have hfst : ∀ {γ₁ γ₂ : Γ.obj (op ⟨m + 1⟩)} (h : γ₁ = γ₂)
            {x₁ : Σ a : A.obj γ₁, B.obj ⟨γ₁, a⟩} {x₂ : Σ a : A.obj γ₂, B.obj ⟨γ₂, a⟩},
            x₁ ≍ x₂ → x₁.1 ≍ x₂.1 := by rintro _ _ rfl _ _ hx; cases hx; exact HEq.rfl
        refine sigmaTranspEdge_subst B τ hδ (CubeHom.eval_bot _) (CubeHom.lift_eval_last _) ?_
        refine HEq.trans (B.toDepPresheaf.subst_castObj_heq _ _ _) ?_
        exact HEq.trans (hedge_sub (hfst hγ_l (sq.l.subst_val_heq τ).symm)
          (hsnd1 hγ_l (sq.l.subst_val_heq τ).symm)) (B.toDepPresheaf.castObj_heq _ _).symm
      · refine HEq.trans (Path.subst_val_heq (CubeHom.lift2 τ) _) ?_
        dsimp only [sigmaSndTranspSq]
        have hfst : ∀ {γ₁ γ₂ : Γ.obj (op ⟨m + 1⟩)} (h : γ₁ = γ₂)
            {x₁ : Σ a : A.obj γ₁, B.obj ⟨γ₁, a⟩} {x₂ : Σ a : A.obj γ₂, B.obj ⟨γ₂, a⟩},
            x₁ ≍ x₂ → x₁.1 ≍ x₂.1 := by rintro _ _ rfl _ _ hx; cases hx; exact HEq.rfl
        refine sigmaTranspEdge_subst B τ hδ (CubeHom.eval_top _) (CubeHom.lift_eval_last _) ?_
        refine HEq.trans (B.toDepPresheaf.subst_castObj_heq _ _ _) ?_
        exact HEq.trans (hedge_sub (hfst hγ_l (sq.r.subst_val_heq τ).symm)
          (hsnd1 hγ_l (sq.r.subst_val_heq τ).symm)) (B.toDepPresheaf.castObj_heq _ _).symm
      · refine HEq.trans (Path.subst_val_heq (CubeHom.lift2 τ) _) ?_
        dsimp only [sigmaSndTranspSq]
        have hfst : ∀ {γ₁ γ₂ : Γ.obj (op ⟨m + 1⟩)} (h : γ₁ = γ₂)
            {x₁ : Σ a : A.obj γ₁, B.obj ⟨γ₁, a⟩} {x₂ : Σ a : A.obj γ₂, B.obj ⟨γ₂, a⟩},
            x₁ ≍ x₂ → x₁.1 ≍ x₂.1 := by rintro _ _ rfl _ _ hx; cases hx; exact HEq.rfl
        refine sigmaTranspEdge_subst B τ hδ (CubeHom.lift_eval_last _) (CubeHom.eval_bot _) ?_
        refine HEq.trans (B.toDepPresheaf.subst_castObj_heq _ _ _) ?_
        exact HEq.trans (hedge_sub (hfst hγ_l (sq.u.subst_val_heq τ).symm)
          (hsnd1 hγ_l (sq.u.subst_val_heq τ).symm)) (B.toDepPresheaf.castObj_heq _ _).symm
      · refine HEq.trans (Path.subst_val_heq (CubeHom.lift2 τ) _) ?_
        dsimp only [sigmaSndTranspSq]
        have hfst : ∀ {γ₁ γ₂ : Γ.obj (op ⟨m + 1⟩)} (h : γ₁ = γ₂)
            {x₁ : Σ a : A.obj γ₁, B.obj ⟨γ₁, a⟩} {x₂ : Σ a : A.obj γ₂, B.obj ⟨γ₂, a⟩},
            x₁ ≍ x₂ → x₁.1 ≍ x₂.1 := by rintro _ _ rfl _ _ hx; cases hx; exact HEq.rfl
        refine sigmaTranspEdge_subst B τ hδ (CubeHom.lift_eval_last _) (CubeHom.eval_top _) ?_
        refine HEq.trans (B.toDepPresheaf.subst_castObj_heq _ _ _) ?_
        exact HEq.trans (hedge_sub (hfst hγ_l (sq.d.subst_val_heq τ).symm)
          (hsnd1 hγ_l (sq.d.subst_val_heq τ).symm)) (B.toDepPresheaf.castObj_heq _ _).symm
    have hsnd1 : ∀ {γ₁ γ₂ : Γ.obj (op ⟨m + 1⟩)} (h : γ₁ = γ₂)
        {x₁ : Σ a : A.obj γ₁, B.obj ⟨γ₁, a⟩} {x₂ : Σ a : A.obj γ₂, B.obj ⟨γ₂, a⟩},
        x₁ ≍ x₂ → x₁.2 ≍ x₂.2 := by
      rintro _ _ rfl _ _ hx; cases hx; exact HEq.rfl
    have hγ_l : CubicalSet.restrict (CubeHom.lift τ) (CubicalSet.restrict (CubeHom.weaken n) γ) =
        CubicalSet.restrict (CubeHom.weaken m) (CubicalSet.restrict τ γ) := by
      rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.lift_comp_weaken]
    unfold sigmaSndFill
    exact B.subst_hcompSquare τ hδ hmid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (B.subst_transportRefl (CubeHom.lift τ) (by
        rw [← restrict_comp_ext, ← CubeHom.faceL_comp_lift2, restrict_comp_ext, hδ]; rfl)
        (HEq.trans (B.toDepPresheaf.subst_castObj_heq (CubeHom.lift τ) _ _)
          (HEq.trans (hsnd1 hγ_l (sq.l.subst_val_heq τ).symm)
            (B.toDepPresheaf.castObj_heq _ _).symm)))
      (B.subst_transportRefl (CubeHom.lift τ) (by
        rw [← restrict_comp_ext, ← CubeHom.faceR_comp_lift2, restrict_comp_ext, hδ]; rfl)
        (HEq.trans (B.toDepPresheaf.subst_castObj_heq (CubeHom.lift τ) _ _)
          (HEq.trans (hsnd1 hγ_l (sq.r.subst_val_heq τ).symm)
            (B.toDepPresheaf.castObj_heq _ _).symm)))
      (B.subst_transportRefl (CubeHom.lift τ) (by
        rw [← restrict_comp_ext, ← CubeHom.faceU_comp_lift2, restrict_comp_ext, hδ]; rfl)
        (HEq.trans (B.toDepPresheaf.subst_castObj_heq (CubeHom.lift τ) _ _)
          (HEq.trans (hsnd1 hγ_l (sq.u.subst_val_heq τ).symm)
            (B.toDepPresheaf.castObj_heq _ _).symm)))
      (B.subst_transportRefl (CubeHom.lift τ) (by
        rw [← restrict_comp_ext, ← CubeHom.faceD_comp_lift2, restrict_comp_ext, hδ]; rfl)
        (HEq.trans (B.toDepPresheaf.subst_castObj_heq (CubeHom.lift τ) _ _)
          (HEq.trans (hsnd1 hγ_l (sq.d.subst_val_heq τ).symm)
            (B.toDepPresheaf.castObj_heq _ _).symm)))

end Papers.arxiv_2511_21209
