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
# Heterogeneous `SqPFill` for Π-Types: Section 4.4.1

This module formalizes Theorem 4.13 (`SqPFill-Pi`, Figure 23) of `arXiv:2511.21209` via the
"transport-fill-align" strategy:
1. Given `(τ, a)` at coordinate `(i, j)`, spread `a : A(i, j)` across the square to
   `spread a : A(i', j')` via `KanType.transport` along `spreadMap i j := quadToId i j i j i j i j`
   (Lemma 4.9). Because `dmCoe_self` holds definitionally (Appendix A.1), `spread a` at `(i, j)`
   reduces to a transport along the constant line, connected to `a` by `A.transportRefl a`
   (Proposition 2.1).
2. Apply the hollow square of functions `sq` pointwise to `spread a` and fill via `SqPFillFamily`.
3. Align the diagonal value back from `B(i, j, spread a i j)` to `B(i, j, a)` by a single
   `B.comp` along `A.transportRefl a` over `CubeHom.eval τ (CubeHom.sqBoundary n)`
   (Figure 23).

As in Theorem 4.7 (`SqFill-Pi`), the `SqPFill A` assumption on the domain square is unused in the
proof and is omitted for maximal generality.

## Main results

* `Papers.arxiv_2511_21209.sqPFill_pi` (**Theorem 4.13**, `SqPFill-Pi`): heterogeneous
  square-filling for dependent function squares `piDep A B`.
-/

public section

namespace Papers.arxiv_2511_21209

open CategoryTheory Opposite KanType

universe u v w

/-! ### Spreading an Argument Across a Square (`spread`) -/

private abbrev spreadMap {m : ℕ} (i j : FreeDeMorgan m) :
    CubeCat.mk (m + 3) ⟶ CubeCat.mk (m + 2) :=
  quadToId i j i j i j i j

private theorem spreadMap_inst0 {m : ℕ} (i j : FreeDeMorgan m) :
    CubeHom.inst0 (m + 2) ≫ spreadMap i j = CubeHom.weaken2 m ≫ CubeHom.inst2 i j := by
  rw [spreadMap, inst0_comp_quadToId, CubeHom.quadMap_const]

private theorem spreadMap_inst1 {m : ℕ} (i j : FreeDeMorgan m) :
    CubeHom.inst1 (m + 2) ≫ spreadMap i j = 𝟙 (CubeCat.mk (m + 2)) :=
  inst1_comp_quadToId i j i j i j i j

private theorem lift_lift2_comp_spreadMap {k m : ℕ} (ρ : CubeCat.mk k ⟶ CubeCat.mk m)
    (i j : FreeDeMorgan m) :
    CubeHom.lift (CubeHom.lift2 ρ) ≫ spreadMap i j =
      spreadMap (CubeHom.eval ρ i) (CubeHom.eval ρ j) ≫ CubeHom.lift2 ρ :=
  lift_lift2_comp_quadToId ρ i j i j i j i j

/-- Key Appendix A.1 identity (`dmCoe_self`): along the diagonal `(i', j') = (i, j)`,
`spreadMap i j` collapses to the constant line `weaken m ≫ inst2 i j`. -/
private theorem lift_inst2_comp_spreadMap {m : ℕ} (i j : FreeDeMorgan m) :
    CubeHom.lift (CubeHom.inst2 i j) ≫ spreadMap i j =
      CubeHom.weaken m ≫ CubeHom.inst2 i j :=
  lift_inst2_comp_quadToId_const i j

/-- Spreading `a : A(i, j)` across the entire square `CubicalSet.sqCtx γ` (`paper.md` line 581). -/
private def spread {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ.timesI2) {m : ℕ}
    (γ : Γ.obj (op ⟨m⟩)) (i j : FreeDeMorgan m)
    (a : A.obj (CubicalSet.restrict (CubeHom.inst2 i j) (CubicalSet.sqCtx γ))) :
    A.obj (CubicalSet.sqCtx γ) :=
  A.toDepPresheaf.castObj (by
    rw [← CubicalSet.restrict_comp, spreadMap_inst1, CubicalSet.restrict_id])
    (A.transport (CubicalSet.restrict (spreadMap i j) (CubicalSet.sqCtx γ))
      (A.toDepPresheaf.castObj (by
        rw [← CubicalSet.restrict_comp (CubeHom.inst0 (m + 2)), spreadMap_inst0,
          CubicalSet.restrict_comp])
        (A.subst (CubeHom.weaken2 m) a)))

/-- Evaluating `spread A γ i j a` at the diagonal `(i, j)` reduces to transporting `a` along the
constant line (uses `dmCoe_self`). -/
private theorem subst_inst2_spread {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ.timesI2) {m : ℕ}
    (γ : Γ.obj (op ⟨m⟩)) (i j : FreeDeMorgan m)
    (a : A.obj (CubicalSet.restrict (CubeHom.inst2 i j) (CubicalSet.sqCtx γ))) :
    A.subst (CubeHom.inst2 i j) (spread A γ i j a) ≍
      A.transport
        (CubicalSet.restrict (CubeHom.weaken m)
          (CubicalSet.restrict (CubeHom.inst2 i j) (CubicalSet.sqCtx γ)))
        (A.toDepPresheaf.castObj (by
          rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id])
          a) := by
  unfold spread
  refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.inst2 i j) _ _) ?_
  refine HEq.trans (A.subst_transport (CubeHom.inst2 i j) _ _) ?_
  refine A.transport_heq (by
    rw [← CubicalSet.restrict_comp, lift_inst2_comp_spreadMap, CubicalSet.restrict_comp]) ?_
  refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
  refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.inst2 i j) _ _) ?_
  refine HEq.trans (A.subst_comp (CubeHom.inst2 i j) (CubeHom.weaken2 m) a).symm ?_
  refine HEq.trans (A.subst_heq (CubeHom.inst2_comp_weaken2 i j) rfl HEq.rfl) ?_
  exact HEq.trans (A.subst_id a) (A.toDepPresheaf.castObj_heq _ _).symm

/-- Naturality of `spread` under cube substitutions `ρ : k ⟶ m`. -/
private theorem subst_spread {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ.timesI2) {k m : ℕ}
    (ρ : CubeCat.mk k ⟶ CubeCat.mk m) (γ : Γ.obj (op ⟨m⟩)) (i j : FreeDeMorgan m)
    (a : A.obj (CubicalSet.restrict (CubeHom.inst2 i j) (CubicalSet.sqCtx γ)))
    (a' : A.obj (CubicalSet.restrict (CubeHom.inst2 (CubeHom.eval ρ i) (CubeHom.eval ρ j))
      (CubicalSet.sqCtx (CubicalSet.restrict ρ γ))))
    (ha : A.subst ρ a ≍ a') :
    A.subst (CubeHom.lift2 ρ) (spread A γ i j a) ≍
      spread A (CubicalSet.restrict ρ γ) (CubeHom.eval ρ i) (CubeHom.eval ρ j) a' := by
  unfold spread
  refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.lift2 ρ) _ _) ?_
  refine HEq.trans (A.subst_transport (CubeHom.lift2 ρ) _ _) ?_
  refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
  refine HEq.symm (A.transport_heq (by
    rw [← CubicalSet.restrict_comp, lift_lift2_comp_spreadMap,
      CubicalSet.restrict_comp, CubicalSet.map_lift2_sqCtx]) ?_)
  refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
  refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.lift2 ρ) _ _) ?_
  refine HEq.trans (A.subst_comp (CubeHom.lift2 ρ) (CubeHom.weaken2 m) a).symm ?_
  refine HEq.trans (A.subst_heq (CubeHom.lift2_comp_weaken2 ρ) rfl HEq.rfl) ?_
  refine HEq.trans (A.subst_comp (CubeHom.weaken2 k) ρ a) ?_
  refine HEq.trans (A.subst_heq rfl (by
    rw [← CubicalSet.restrict_comp, CubeHom.comp_inst2, ← CubeHom.inst2_comp_lift2,
      CubicalSet.restrict_comp, CubicalSet.map_lift2_sqCtx]) ha) ?_
  exact (A.toDepPresheaf.castObj_heq _ _).symm

/-! ### Applying a Hollow Square of `PiEl`s to a Section `s` -/

private theorem piEl_app_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{max u v, w} A.ext} {k m : ℕ} {γ₁ γ₂ : Γ.obj (op ⟨m⟩)} (hγ : γ₁ = γ₂)
    {σ₁ σ₂ : CubeCat.mk k ⟶ CubeCat.mk m} (hσ : σ₁ = σ₂)
    {f₁ : PiEl A B γ₁} {f₂ : PiEl A B γ₂} (hf : f₁ ≍ f₂)
    {x₁ : A.obj (CubicalSet.restrict σ₁ γ₁)} {x₂ : A.obj (CubicalSet.restrict σ₂ γ₂)}
    (hx : x₁ ≍ x₂) :
    f₁.app σ₁ x₁ ≍ f₂.app σ₂ x₂ := by
  subst hγ; subst hσ; cases hf; cases hx; exact HEq.rfl

private theorem piEl_subst_app_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{max u v, w} A.ext} {k m n : ℕ}
    (τ : CubeCat.mk k ⟶ CubeCat.mk m) (σ : CubeCat.mk m ⟶ CubeCat.mk n)
    {γ : Γ.obj (op ⟨n⟩)} (f : PiEl A B γ)
    (x : A.obj (CubicalSet.restrict τ (CubicalSet.restrict σ γ))) :
    ((piDep A B).subst σ f).app τ x ≍
      f.app (τ ≫ σ) (A.castObj (CubicalSet.restrict_comp τ σ γ).symm x) :=
  B.castObj_heq _ _

/-- Applying a hollow square of functions `sq : HollowSquare (piDep A B) (CubicalSet.sqCtx γ)`
pointwise to a section `s : A.obj (CubicalSet.sqCtx γ)`. -/
private def piAppliedSq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ.timesI2}
    {B : DepPresheaf.{max u v, w} A.ext} {m : ℕ} {γ : Γ.obj (op ⟨m⟩)}
    (sq : HollowSquare (piDep A B) (CubicalSet.sqCtx γ)) (s : A.obj (CubicalSet.sqCtx γ)) :
    HollowSquare B ⟨CubicalSet.sqCtx γ, s⟩ :=
  let appAt : ∀ {k : ℕ} (μ : CubeCat.mk k ⟶ CubeCat.mk (m + 2))
      (f : PiEl A B (CubicalSet.restrict μ (CubicalSet.sqCtx γ))),
      B.obj (CubicalSet.restrict (Γ := A.ext) μ ⟨CubicalSet.sqCtx γ, s⟩) :=
    fun μ f ↦
      B.castObj (by
        rw [DepPresheaf.restrict_ext]
        exact Sigma.ext (CubicalSet.restrict_id _) (A.castObj_heq _ _))
        (f.app (𝟙 _) (A.castObj (CubicalSet.restrict_id _).symm (A.subst μ s)))
  have hEnd : ∀ (τ : CubeCat.mk m ⟶ CubeCat.mk (m + 1))
      (μ : CubeCat.mk (m + 1) ⟶ CubeCat.mk (m + 2)) (r s' : FreeDeMorgan m)
      (hcomp : τ ≫ μ = CubeHom.inst2 r s')
      (fe : PiEl A B (CubicalSet.restrict μ (CubicalSet.sqCtx γ)))
      (fc : PiEl A B (CubicalSet.restrict (CubeHom.inst2 r s') (CubicalSet.sqCtx γ)))
      (hf : (piDep A B).subst τ fe ≍ fc),
      B.subst τ (appAt μ fe) ≍ appAt (CubeHom.inst2 r s') fc := by
    intro τ μ r s' hcomp fe fc hf
    refine HEq.trans (B.subst_castObj_heq τ _ _) ?_
    refine HEq.trans (fe.natural τ (𝟙 _) _) ?_
    refine HEq.symm (HEq.trans (B.castObj_heq _ _) ?_)
    have h1 := piEl_subst_app_heq (𝟙 (CubeCat.mk m)) τ fe
      (A.castObj (CubicalSet.restrict_id _).symm
        (A.castObj (by
          rw [← CubicalSet.restrict_comp, hcomp]) (A.subst (CubeHom.inst2 r s') s)))
    have h2 : fe.app (τ ≫ 𝟙 (CubeCat.mk (m + 1)))
        (A.castObj (CubicalSet.restrict_comp τ (𝟙 _) _).symm
          (A.subst τ (A.castObj (CubicalSet.restrict_id _).symm (A.subst μ s)))) ≍
        ((piDep A B).subst τ fe).app (𝟙 (CubeCat.mk m))
          (A.castObj (CubicalSet.restrict_id _).symm
            (A.castObj (by rw [← CubicalSet.restrict_comp, hcomp])
              (A.subst (CubeHom.inst2 r s') s))) := by
      refine HEq.trans ?_ h1.symm
      refine piEl_app_heq rfl (by rw [Category.comp_id, Category.id_comp]) HEq.rfl ?_
      refine HEq.trans (A.castObj_heq _ _) ?_
      refine HEq.trans (A.subst_castObj_heq τ _ _) ?_
      refine HEq.trans (A.subst_comp τ μ s).symm ?_
      refine HEq.trans (A.subst_heq hcomp rfl HEq.rfl) ?_
      exact HEq.trans (A.castObj_heq _ _).symm
        (HEq.trans (A.castObj_heq _ _).symm (A.castObj_heq _ _).symm)
    refine HEq.symm (HEq.trans h2 ?_)
    refine piEl_app_heq (by rw [← CubicalSet.restrict_comp, hcomp]) rfl hf ?_
    exact HEq.trans (A.castObj_heq _ _)
      (HEq.trans (A.castObj_heq _ _) (A.castObj_heq _ _).symm)
  { lu := appAt (CubeHom.inst2 ⊥ ⊥) sq.lu
    ru := appAt (CubeHom.inst2 ⊤ ⊥) sq.ru
    ld := appAt (CubeHom.inst2 ⊥ ⊤) sq.ld
    rd := appAt (CubeHom.inst2 ⊤ ⊤) sq.rd
    l := appAt (CubeHom.faceL m) sq.l
    r := appAt (CubeHom.faceR m) sq.r
    u := appAt (CubeHom.faceU m) sq.u
    d := appAt (CubeHom.faceD m) sq.d
    l_at0 := hEnd (CubeHom.inst0 m) (CubeHom.faceL m) ⊥ ⊥ (CubeHom.inst0_comp_faceL m)
      sq.l sq.lu sq.l_at0
    l_at1 := hEnd (CubeHom.inst1 m) (CubeHom.faceL m) ⊥ ⊤ (CubeHom.inst1_comp_faceL m)
      sq.l sq.ld sq.l_at1
    r_at0 := hEnd (CubeHom.inst0 m) (CubeHom.faceR m) ⊤ ⊥ (CubeHom.inst0_comp_faceR m)
      sq.r sq.ru sq.r_at0
    r_at1 := hEnd (CubeHom.inst1 m) (CubeHom.faceR m) ⊤ ⊤ (CubeHom.inst1_comp_faceR m)
      sq.r sq.rd sq.r_at1
    u_at0 := hEnd (CubeHom.inst0 m) (CubeHom.faceU m) ⊥ ⊥ (CubeHom.inst0_comp_faceU m)
      sq.u sq.lu sq.u_at0
    u_at1 := hEnd (CubeHom.inst1 m) (CubeHom.faceU m) ⊤ ⊥ (CubeHom.inst1_comp_faceU m)
      sq.u sq.ru sq.u_at1
    d_at0 := hEnd (CubeHom.inst0 m) (CubeHom.faceD m) ⊥ ⊤ (CubeHom.inst0_comp_faceD m)
      sq.d sq.ld sq.d_at0
    d_at1 := hEnd (CubeHom.inst1 m) (CubeHom.faceD m) ⊤ ⊤ (CubeHom.inst1_comp_faceD m)
      sq.d sq.rd sq.d_at1 }

private theorem subst_piAppliedSq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ.timesI2}
    {B : DepPresheaf.{max u v, w} A.ext} {k m : ℕ} (ρ : CubeCat.mk k ⟶ CubeCat.mk m)
    {γ : Γ.obj (op ⟨m⟩)} (sq : HollowSquare (piDep A B) (CubicalSet.sqCtx γ))
    (s : A.obj (CubicalSet.sqCtx γ))
    (s' : A.obj (CubicalSet.sqCtx (CubicalSet.restrict ρ γ)))
    (hs : A.subst (CubeHom.lift2 ρ) s ≍ s') :
    ((piAppliedSq sq s).subst ρ).castCtx
      (γ₂ := Sigma.mk (CubicalSet.sqCtx (CubicalSet.restrict ρ γ)) s') (by
        rw [DepPresheaf.restrict_ext]
        exact Sigma.ext (by dsimp only; exact CubicalSet.map_lift2_sqCtx ρ γ) hs) ≍
      piAppliedSq ((sq.subst ρ).castCtx (CubicalSet.map_lift2_sqCtx ρ γ)) s' := by
  have hstep : ∀ {d₁ d₂ : ℕ} (ν : CubeCat.mk d₁ ⟶ CubeCat.mk d₂)
      (μ₁ : CubeCat.mk d₂ ⟶ CubeCat.mk (m + 2)) (μ₂ : CubeCat.mk d₁ ⟶ CubeCat.mk (k + 2))
      (hμ : μ₂ ≫ CubeHom.lift2 ρ = ν ≫ μ₁)
      (f₁ : PiEl A B (CubicalSet.restrict μ₁ (CubicalSet.sqCtx γ)))
      (f₂ : PiEl A B (CubicalSet.restrict μ₂ (CubicalSet.sqCtx (CubicalSet.restrict ρ γ))))
      (hf : (piDep A B).subst ν f₁ ≍ f₂),
      B.subst ν (B.castObj (γ₂ := CubicalSet.restrict (Γ := A.ext) μ₁ ⟨CubicalSet.sqCtx γ, s⟩) (by
        rw [DepPresheaf.restrict_ext]
        exact Sigma.ext (CubicalSet.restrict_id _) (A.castObj_heq _ _))
        (f₁.app (𝟙 _) (A.castObj (CubicalSet.restrict_id _).symm (A.subst μ₁ s)))) ≍
      B.castObj (γ₂ := CubicalSet.restrict (Γ := A.ext) μ₂
          ⟨CubicalSet.sqCtx (CubicalSet.restrict ρ γ), s'⟩) (by
        rw [DepPresheaf.restrict_ext]
        exact Sigma.ext (CubicalSet.restrict_id _) (A.castObj_heq _ _))
        (f₂.app (𝟙 _) (A.castObj (CubicalSet.restrict_id _).symm (A.subst μ₂ s'))) := by
    intro d₁ d₂ ν μ₁ μ₂ hμ f₁ f₂ hf
    have hγ : CubicalSet.restrict ν (CubicalSet.restrict μ₁ (CubicalSet.sqCtx γ)) =
        CubicalSet.restrict μ₂ (CubicalSet.sqCtx (CubicalSet.restrict ρ γ)) := by
      rw [← CubicalSet.restrict_comp, ← hμ, CubicalSet.restrict_comp, CubicalSet.map_lift2_sqCtx]
    refine HEq.trans (B.subst_castObj_heq ν _ _) ?_
    refine HEq.trans (f₁.natural ν (𝟙 _) _) ?_
    refine HEq.symm (HEq.trans (B.castObj_heq _ _) ?_)
    have h1 := piEl_subst_app_heq (𝟙 (CubeCat.mk d₁)) ν f₁
      (A.castObj (CubicalSet.restrict_id _).symm (A.castObj hγ.symm (A.subst μ₂ s')))
    refine HEq.symm (HEq.trans (HEq.trans ?_ h1.symm) ?_)
    · refine piEl_app_heq rfl (by rw [Category.comp_id, Category.id_comp]) HEq.rfl ?_
      refine HEq.trans (A.castObj_heq _ _) ?_
      refine HEq.trans (A.subst_castObj_heq ν _ _) ?_
      refine HEq.trans (A.subst_comp ν μ₁ s).symm ?_
      refine HEq.trans (A.subst_heq hμ.symm rfl HEq.rfl) ?_
      refine HEq.trans (A.subst_comp μ₂ (CubeHom.lift2 ρ) s) ?_
      refine HEq.trans (A.subst_heq rfl (CubicalSet.map_lift2_sqCtx ρ γ) hs) ?_
      exact HEq.trans (A.castObj_heq _ _).symm
        (HEq.trans (A.castObj_heq _ _).symm (A.castObj_heq _ _).symm)
    · refine piEl_app_heq hγ rfl hf ?_
      exact HEq.trans (A.castObj_heq _ _) (HEq.trans (A.castObj_heq _ _) (A.castObj_heq _ _).symm)
  refine HollowSquare.heq_of_fields rfl
    (HEq.trans (HollowSquare.castCtx_lu_heq _ _) (HEq.trans (HollowSquare.subst_lu_heq ρ _)
      (hstep ρ (CubeHom.inst2 ⊥ ⊥) (CubeHom.inst2 ⊥ ⊥) (by
        rw [CubeHom.inst2_comp_lift2, CubeHom.comp_inst2, CubeHom.eval_bot]) _ _
        (HEq.trans (sq.subst_lu_heq ρ).symm (HollowSquare.castCtx_lu_heq _ _).symm))))
    (HEq.trans (HollowSquare.castCtx_ru_heq _ _) (HEq.trans (HollowSquare.subst_ru_heq ρ _)
      (hstep ρ (CubeHom.inst2 ⊤ ⊥) (CubeHom.inst2 ⊤ ⊥) (by
        rw [CubeHom.inst2_comp_lift2, CubeHom.comp_inst2, CubeHom.eval_top, CubeHom.eval_bot]) _ _
        (HEq.trans (sq.subst_ru_heq ρ).symm (HollowSquare.castCtx_ru_heq _ _).symm))))
    (HEq.trans (HollowSquare.castCtx_ld_heq _ _) (HEq.trans (HollowSquare.subst_ld_heq ρ _)
      (hstep ρ (CubeHom.inst2 ⊥ ⊤) (CubeHom.inst2 ⊥ ⊤) (by
        rw [CubeHom.inst2_comp_lift2, CubeHom.comp_inst2, CubeHom.eval_bot, CubeHom.eval_top]) _ _
        (HEq.trans (sq.subst_ld_heq ρ).symm (HollowSquare.castCtx_ld_heq _ _).symm))))
    (HEq.trans (HollowSquare.castCtx_rd_heq _ _) (HEq.trans (HollowSquare.subst_rd_heq ρ _)
      (hstep ρ (CubeHom.inst2 ⊤ ⊤) (CubeHom.inst2 ⊤ ⊤) (by
        rw [CubeHom.inst2_comp_lift2, CubeHom.comp_inst2, CubeHom.eval_top]) _ _
        (HEq.trans (sq.subst_rd_heq ρ).symm (HollowSquare.castCtx_rd_heq _ _).symm))))
    (HEq.trans (HollowSquare.castCtx_l_heq _ _) (HEq.trans (HollowSquare.subst_l_heq ρ _)
      (hstep (CubeHom.lift ρ) (CubeHom.faceL m) (CubeHom.faceL k) (CubeHom.faceL_comp_lift2 ρ) _ _
        (HEq.trans (sq.subst_l_heq ρ).symm (HollowSquare.castCtx_l_heq _ _).symm))))
    (HEq.trans (HollowSquare.castCtx_r_heq _ _) (HEq.trans (HollowSquare.subst_r_heq ρ _)
      (hstep (CubeHom.lift ρ) (CubeHom.faceR m) (CubeHom.faceR k) (CubeHom.faceR_comp_lift2 ρ) _ _
        (HEq.trans (sq.subst_r_heq ρ).symm (HollowSquare.castCtx_r_heq _ _).symm))))
    (HEq.trans (HollowSquare.castCtx_u_heq _ _) (HEq.trans (HollowSquare.subst_u_heq ρ _)
      (hstep (CubeHom.lift ρ) (CubeHom.faceU m) (CubeHom.faceU k) (CubeHom.faceU_comp_lift2 ρ) _ _
        (HEq.trans (sq.subst_u_heq ρ).symm (HollowSquare.castCtx_u_heq _ _).symm))))
    (HEq.trans (HollowSquare.castCtx_d_heq _ _) (HEq.trans (HollowSquare.subst_d_heq ρ _)
      (hstep (CubeHom.lift ρ) (CubeHom.faceD m) (CubeHom.faceD k) (CubeHom.faceD_comp_lift2 ρ) _ _
        (HEq.trans (sq.subst_d_heq ρ).symm (HollowSquare.castCtx_d_heq _ _).symm))))

/-! ### Alignment Tube Along `A.transportRefl a` (Figure 23) -/

private def reflLine {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ.timesI2) {m n : ℕ}
    (τ : CubeCat.mk m ⟶ CubeCat.mk (n + 2)) (γ : Γ.obj (op ⟨n⟩))
    (a : A.obj (CubicalSet.restrict τ (CubicalSet.sqCtx γ))) :
    A.toDepPresheaf.ext.obj (op ⟨m + 1⟩) :=
  ⟨CubicalSet.restrict (CubeHom.weaken m) (CubicalSet.restrict τ (CubicalSet.sqCtx γ)),
    (A.transportRefl a).val⟩

private theorem restrict_snoc_reflLine {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ.timesI2)
    {k m n : ℕ} (σ : CubeCat.mk k ⟶ CubeCat.mk m) (r : FreeDeMorgan k)
    (τ : CubeCat.mk m ⟶ CubeCat.mk (n + 2)) (γ : Γ.obj (op ⟨n⟩))
    (a : A.obj (CubicalSet.restrict τ (CubicalSet.sqCtx γ))) :
    CubicalSet.restrict (Γ := A.toDepPresheaf.ext) (CubeHom.snoc σ r) (reflLine A τ γ a) =
      ⟨CubicalSet.restrict (σ ≫ τ) (CubicalSet.sqCtx γ),
        A.toDepPresheaf.castObj (by
          rw [← CubicalSet.restrict_comp, CubeHom.snoc_comp_weaken, ← CubicalSet.restrict_comp])
          (A.subst (CubeHom.snoc σ r) (A.transportRefl a).val)⟩ := by
  unfold reflLine
  rw [DepPresheaf.restrict_ext]
  exact Sigma.ext (by
    dsimp only
    rw [← CubicalSet.restrict_comp, CubeHom.snoc_comp_weaken, ← CubicalSet.restrict_comp])
    (A.toDepPresheaf.castObj_heq _ _).symm

private theorem eval_sqBoundary_eq {m n : ℕ} (τ : CubeCat.mk m ⟶ CubeCat.mk (n + 2)) :
    CubeHom.eval τ (CubeHom.sqBoundary n) =
      (CubeHom.eval τ (FreeDeMorgan.var (Fin.last n).castSucc)ᶜ ⊔
        CubeHom.eval τ (FreeDeMorgan.var (Fin.last n).castSucc)) ⊔
      (CubeHom.eval τ (FreeDeMorgan.var (Fin.last (n + 1)))ᶜ ⊔
        CubeHom.eval τ (FreeDeMorgan.var (Fin.last (n + 1)))) :=
  CubeHom.eval_sqBoundary τ

private theorem eval_comp_assoc {l k m n : ℕ} (σ : CubeCat.mk l ⟶ CubeCat.mk k)
    (ρ : CubeCat.mk k ⟶ CubeCat.mk m) (τ : CubeCat.mk m ⟶ CubeCat.mk n) (f : FreeDeMorgan n) :
    CubeHom.eval (σ ≫ ρ) (CubeHom.eval τ f) = CubeHom.eval σ (CubeHom.eval (ρ ≫ τ) f) := by
  rw [← CubeHom.eval_comp, ← CubeHom.eval_comp, Category.assoc]

private def piFaceTube {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ.timesI2)
    (B : DepPresheaf.{max u v, w} A.toDepPresheaf.ext) {m n : ℕ}
    (γ : Γ.obj (op ⟨n⟩)) (τ : CubeCat.mk m ⟶ CubeCat.mk (n + 2))
    (a : A.obj (CubicalSet.restrict τ (CubicalSet.sqCtx γ)))
    (f : CubeCat.mk (n + 1) ⟶ CubeCat.mk (n + 2))
    (fe : PiEl A.toDepPresheaf B (CubicalSet.restrict f (CubicalSet.sqCtx γ)))
    (ψ : FreeDeMorgan (n + 2))
    (hcoord : ∀ {k : ℕ} (σ : CubeCat.mk k ⟶ CubeCat.mk m),
      CubeHom.eval σ (CubeHom.eval τ ψ) = ⊤ → (CubeCat.mk k ⟶ CubeCat.mk (n + 1)))
    (hfac : ∀ {k : ℕ} (σ : CubeCat.mk k ⟶ CubeCat.mk m) (h : CubeHom.eval σ (CubeHom.eval τ ψ) = ⊤),
      hcoord σ h ≫ f = σ ≫ τ)
    (hnat : ∀ {l k : ℕ} (ρ : CubeCat.mk l ⟶ CubeCat.mk k) (σ : CubeCat.mk k ⟶ CubeCat.mk m)
      (h : CubeHom.eval σ (CubeHom.eval τ ψ) = ⊤),
      ρ ≫ hcoord σ h = hcoord (ρ ≫ σ) (by rw [CubeHom.eval_comp, h, CubeHom.eval_top])) :
    PartialHetTube B (reflLine A τ γ a) (CubeHom.eval τ ψ) where
  app {k} σ r h :=
    let x : A.obj (CubicalSet.restrict (hcoord σ h)
        (CubicalSet.restrict f (CubicalSet.sqCtx γ))) :=
      A.toDepPresheaf.castObj (by
        rw [← CubicalSet.restrict_comp, CubeHom.snoc_comp_weaken, ← CubicalSet.restrict_comp,
          ← hfac σ h, CubicalSet.restrict_comp])
        (A.subst (CubeHom.snoc σ r) (A.transportRefl a).val)
    B.castObj (by
      rw [restrict_snoc_reflLine A σ r τ γ a]
      refine Sigma.ext (by dsimp only; rw [← CubicalSet.restrict_comp, hfac σ h]) ?_
      exact HEq.trans (A.toDepPresheaf.castObj_heq _ _) (A.toDepPresheaf.castObj_heq _ _).symm)
      (fe.app (hcoord σ h) x)
  natural {l k} ρ σ r h := by
    refine HEq.trans (B.subst_castObj_heq ρ _ _) ?_
    refine HEq.trans (fe.natural ρ (hcoord σ h) _) ?_
    refine HEq.symm (HEq.trans (B.castObj_heq _ _) ?_)
    refine piEl_app_heq rfl (hnat ρ σ h).symm HEq.rfl ?_
    refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
    refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
    refine HEq.trans (A.toDepPresheaf.subst_castObj_heq ρ _ _) ?_
    refine HEq.trans (A.subst_comp ρ (CubeHom.snoc σ r) _).symm ?_
    exact A.subst_heq (CubeHom.comp_snoc ρ σ r) rfl HEq.rfl

private def piAlignTubeLR {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ.timesI2)
    (B : DepPresheaf.{max u v, w} A.toDepPresheaf.ext) {m n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} (sq : HollowSquare (piDep A.toDepPresheaf B) (CubicalSet.sqCtx γ))
    (τ : CubeCat.mk m ⟶ CubeCat.mk (n + 2))
    (a : A.obj (CubicalSet.restrict τ (CubicalSet.sqCtx γ))) :
    PartialHetTube B (reflLine A τ γ a)
      (CubeHom.eval τ (FreeDeMorgan.var (Fin.last n).castSucc)ᶜ ⊔
        CubeHom.eval τ (FreeDeMorgan.var (Fin.last n).castSucc)) :=
  PartialHetTube.or
    (piFaceTube A B γ τ a (CubeHom.faceL n) sq.l (FreeDeMorgan.var (Fin.last n).castSucc)ᶜ
      (fun σ _ ↦ CubeHom.snoc (σ ≫ τ ≫ CubeHom.weaken2 n) ((σ ≫ τ).toFun (Fin.last (n + 1))))
      (fun σ h ↦ by
        rw [← CubeHom.eval_comp, CubeHom.eval_compl, CubeHom.eval_var,
          DeMorganAlgebra.compl_eq_top_iff] at h
        rw [CubeHom.snoc_comp_faceL, ← h, ← Category.assoc, ← CubeHom.eq_snoc2_weaken2 (σ ≫ τ)])
      (fun ρ σ _ ↦ by
        rw [CubeHom.comp_snoc, Category.assoc, ← CubeHom.comp_toFun, Category.assoc]))
    (piFaceTube A B γ τ a (CubeHom.faceR n) sq.r (FreeDeMorgan.var (Fin.last n).castSucc)
      (fun σ _ ↦ CubeHom.snoc (σ ≫ τ ≫ CubeHom.weaken2 n) ((σ ≫ τ).toFun (Fin.last (n + 1))))
      (fun σ h ↦ by
        rw [← CubeHom.eval_comp, CubeHom.eval_var] at h
        rw [CubeHom.snoc_comp_faceR, ← h, ← Category.assoc, ← CubeHom.eq_snoc2_weaken2 (σ ≫ τ)])
      (fun ρ σ _ ↦ by
        rw [CubeHom.comp_snoc, Category.assoc, ← CubeHom.comp_toFun, Category.assoc]))
    (fun σ _ h₁ h₂ ↦ by
      rw [← CubeHom.eval_comp, CubeHom.eval_compl, CubeHom.eval_var,
        DeMorganAlgebra.compl_eq_top_iff] at h₁
      rw [← CubeHom.eval_comp, CubeHom.eval_var] at h₂
      exact absurd (h₁.symm.trans h₂) (FreeDeMorgan.bot_ne_top _))

private def piAlignTubeUD {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ.timesI2)
    (B : DepPresheaf.{max u v, w} A.toDepPresheaf.ext) {m n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} (sq : HollowSquare (piDep A.toDepPresheaf B) (CubicalSet.sqCtx γ))
    (τ : CubeCat.mk m ⟶ CubeCat.mk (n + 2))
    (a : A.obj (CubicalSet.restrict τ (CubicalSet.sqCtx γ))) :
    PartialHetTube B (reflLine A τ γ a)
      (CubeHom.eval τ (FreeDeMorgan.var (Fin.last (n + 1)))ᶜ ⊔
        CubeHom.eval τ (FreeDeMorgan.var (Fin.last (n + 1)))) :=
  PartialHetTube.or
    (piFaceTube A B γ τ a (CubeHom.faceU n) sq.u (FreeDeMorgan.var (Fin.last (n + 1)))ᶜ
      (fun σ _ ↦ CubeHom.snoc (σ ≫ τ ≫ CubeHom.weaken2 n) ((σ ≫ τ).toFun (Fin.last n).castSucc))
      (fun σ h ↦ by
        rw [← CubeHom.eval_comp, CubeHom.eval_compl, CubeHom.eval_var,
          DeMorganAlgebra.compl_eq_top_iff] at h
        rw [CubeHom.snoc_comp_faceU, ← h, ← Category.assoc, ← CubeHom.eq_snoc2_weaken2 (σ ≫ τ)])
      (fun ρ σ _ ↦ by
        rw [CubeHom.comp_snoc, Category.assoc, ← CubeHom.comp_toFun, Category.assoc]))
    (piFaceTube A B γ τ a (CubeHom.faceD n) sq.d (FreeDeMorgan.var (Fin.last (n + 1)))
      (fun σ _ ↦ CubeHom.snoc (σ ≫ τ ≫ CubeHom.weaken2 n) ((σ ≫ τ).toFun (Fin.last n).castSucc))
      (fun σ h ↦ by
        rw [← CubeHom.eval_comp, CubeHom.eval_var] at h
        rw [CubeHom.snoc_comp_faceD, ← h, ← Category.assoc, ← CubeHom.eq_snoc2_weaken2 (σ ≫ τ)])
      (fun ρ σ _ ↦ by
        rw [CubeHom.comp_snoc, Category.assoc, ← CubeHom.comp_toFun, Category.assoc]))
    (fun σ _ h₁ h₂ ↦ by
      rw [← CubeHom.eval_comp, CubeHom.eval_compl, CubeHom.eval_var,
        DeMorganAlgebra.compl_eq_top_iff] at h₁
      rw [← CubeHom.eval_comp, CubeHom.eval_var] at h₂
      exact absurd (h₁.symm.trans h₂) (FreeDeMorgan.bot_ne_top _))

private theorem piFace_corner_agree {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{max u v, w} A.ext} {k n : ℕ} {γ : Γ.obj (op ⟨n + 2⟩)}
    (μ : CubeCat.mk (n + 1) ⟶ CubeCat.mk (n + 2)) (ι : CubeCat.mk n ⟶ CubeCat.mk (n + 1))
    (r s : FreeDeMorgan n) (hcomp : ι ≫ μ = CubeHom.inst2 r s)
    (fe : PiEl A B (CubicalSet.restrict μ γ))
    (fc : PiEl A B (CubicalSet.restrict (CubeHom.inst2 r s) γ))
    (hfe : (piDep A B).subst ι fe ≍ fc)
    (σ₀ : CubeCat.mk k ⟶ CubeCat.mk n)
    (xe : A.obj (CubicalSet.restrict (σ₀ ≫ ι) (CubicalSet.restrict μ γ)))
    (xc : A.obj (CubicalSet.restrict σ₀ (CubicalSet.restrict (CubeHom.inst2 r s) γ)))
    (hx : xe ≍ xc) :
    fe.app (σ₀ ≫ ι) xe ≍ fc.app σ₀ xc := by
  have h1 := piEl_subst_app_heq σ₀ ι fe
    (A.castObj (by rw [← CubicalSet.restrict_comp ι μ, hcomp]) xc)
  have h2 : fe.app (σ₀ ≫ ι) xe ≍
      ((piDep A B).subst ι fe).app σ₀
        (A.castObj (by rw [← CubicalSet.restrict_comp ι μ, hcomp]) xc) :=
    HEq.trans (piEl_app_heq rfl rfl HEq.rfl
      (HEq.trans hx (HEq.trans (A.castObj_heq _ _).symm (A.castObj_heq _ _).symm))) h1.symm
  refine HEq.trans h2 ?_
  exact piEl_app_heq (by rw [← CubicalSet.restrict_comp, hcomp]) rfl hfe (A.castObj_heq _ _)

/-- The full boundary alignment tube for Figure 23 over `CubeHom.eval τ (CubeHom.sqBoundary n)`. -/
private def piAlignTube {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ.timesI2)
    (B : DepPresheaf.{max u v, w} A.toDepPresheaf.ext) {m n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} (sq : HollowSquare (piDep A.toDepPresheaf B) (CubicalSet.sqCtx γ))
    (τ : CubeCat.mk m ⟶ CubeCat.mk (n + 2))
    (a : A.obj (CubicalSet.restrict τ (CubicalSet.sqCtx γ))) :
    PartialHetTube B (reflLine A τ γ a) (CubeHom.eval τ (CubeHom.sqBoundary n)) :=
  congrArg (PartialHetTube B (reflLine A τ γ a)) (eval_sqBoundary_eq τ).symm ▸
    PartialHetTube.or (piAlignTubeLR A B sq τ a) (piAlignTubeUD A B sq τ a)
    (fun {k} σ r hLR hUD ↦ by
      apply eq_of_heq
      let σ₀ := σ ≫ τ ≫ CubeHom.weaken2 n
      have hface : ∀ {μ₁ μ₂ : CubeCat.mk (n + 1) ⟶ CubeCat.mk (n + 2)}
          {ι₁ ι₂ : CubeCat.mk n ⟶ CubeCat.mk (n + 1)} {rc sc : FreeDeMorgan n}
          (hc₁ : ι₁ ≫ μ₁ = CubeHom.inst2 rc sc) (hc₂ : ι₂ ≫ μ₂ = CubeHom.inst2 rc sc)
          (f₁ : PiEl A.toDepPresheaf B (CubicalSet.restrict μ₁ (CubicalSet.sqCtx γ)))
          (f₂ : PiEl A.toDepPresheaf B (CubicalSet.restrict μ₂ (CubicalSet.sqCtx γ)))
          (fc : PiEl A.toDepPresheaf B
            (CubicalSet.restrict (CubeHom.inst2 rc sc) (CubicalSet.sqCtx γ)))
          (hf₁ : (piDep A.toDepPresheaf B).subst ι₁ f₁ ≍ fc)
          (hf₂ : (piDep A.toDepPresheaf B).subst ι₂ f₂ ≍ fc)
          {ν₁ ν₂ : CubeCat.mk k ⟶ CubeCat.mk (n + 1)}
          (hν₁ : ν₁ = σ₀ ≫ ι₁) (hν₂ : ν₂ = σ₀ ≫ ι₂)
          (x₁ : A.obj (CubicalSet.restrict ν₁ (CubicalSet.restrict μ₁ (CubicalSet.sqCtx γ))))
          (x₂ : A.obj (CubicalSet.restrict ν₂ (CubicalSet.restrict μ₂ (CubicalSet.sqCtx γ))))
          (hx : x₁ ≍ x₂),
          f₁.app ν₁ x₁ ≍ f₂.app ν₂ x₂ := by
        intro μ₁ μ₂ ι₁ ι₂ rc sc hc₁ hc₂ f₁ f₂ fc hf₁ hf₂ ν₁ ν₂ hν₁ hν₂ x₁ x₂ hx
        subst hν₁; subst hν₂
        let xc : A.obj (CubicalSet.restrict σ₀
            (CubicalSet.restrict (CubeHom.inst2 rc sc) (CubicalSet.sqCtx γ))) :=
          A.toDepPresheaf.castObj (by
            rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, Category.assoc, hc₁]) x₁
        exact HEq.trans
          (piFace_corner_agree μ₁ ι₁ rc sc hc₁ f₁ fc hf₁ σ₀ x₁ xc
            (A.toDepPresheaf.castObj_heq _ _).symm)
          (piFace_corner_agree μ₂ ι₂ rc sc hc₂ f₂ fc hf₂ σ₀ x₂ xc
            (HEq.trans hx.symm (A.toDepPresheaf.castObj_heq _ _).symm)).symm
      by_cases hL : CubeHom.eval σ (CubeHom.eval τ (FreeDeMorgan.var (Fin.last n).castSucc)ᶜ) = ⊤
      · unfold piAlignTubeLR
        rw [PartialHetTube.or_left _ _ _ _ _ hLR hL]
        have hpen : (σ ≫ τ).toFun (Fin.last n).castSucc = ⊥ := by
          rwa [← CubeHom.eval_comp, CubeHom.eval_compl, CubeHom.eval_var,
            DeMorganAlgebra.compl_eq_top_iff] at hL
        by_cases hU : CubeHom.eval σ (CubeHom.eval τ (FreeDeMorgan.var (Fin.last (n + 1)))ᶜ) = ⊤
        · unfold piAlignTubeUD
          rw [PartialHetTube.or_left _ _ _ _ _ hUD hU]
          have hlst : (σ ≫ τ).toFun (Fin.last (n + 1)) = ⊥ := by
            rwa [← CubeHom.eval_comp, CubeHom.eval_compl, CubeHom.eval_var,
              DeMorganAlgebra.compl_eq_top_iff] at hU
          refine HEq.trans (B.castObj_heq _ _) (HEq.symm (HEq.trans (B.castObj_heq _ _) ?_))
          exact (hface (CubeHom.inst0_comp_faceL n) (CubeHom.inst0_comp_faceU n)
            sq.l sq.u sq.lu sq.l_at0 sq.u_at0
            (by dsimp only; rw [hlst, CubeHom.comp_inst, CubeHom.eval_bot])
            (by dsimp only; rw [hpen, CubeHom.comp_inst, CubeHom.eval_bot]) _ _
            (HEq.trans (A.toDepPresheaf.castObj_heq _ _)
              (A.toDepPresheaf.castObj_heq _ _).symm)).symm
        · have hD : CubeHom.eval σ (CubeHom.eval τ (FreeDeMorgan.var (Fin.last (n + 1)))) = ⊤ :=
            ((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left hU
          unfold piAlignTubeUD
          rw [PartialHetTube.or_right _ _ _ _ _ hUD hD]
          have hlst : (σ ≫ τ).toFun (Fin.last (n + 1)) = ⊤ := by
            rwa [← CubeHom.eval_comp, CubeHom.eval_var] at hD
          refine HEq.trans (B.castObj_heq _ _) (HEq.symm (HEq.trans (B.castObj_heq _ _) ?_))
          exact (hface (CubeHom.inst1_comp_faceL n) (CubeHom.inst0_comp_faceD n)
            sq.l sq.d sq.ld sq.l_at1 sq.d_at0
            (by dsimp only; rw [hlst, CubeHom.comp_inst, CubeHom.eval_top])
            (by dsimp only; rw [hpen, CubeHom.comp_inst, CubeHom.eval_bot]) _ _
            (HEq.trans (A.toDepPresheaf.castObj_heq _ _)
              (A.toDepPresheaf.castObj_heq _ _).symm)).symm
      · have hR : CubeHom.eval σ (CubeHom.eval τ (FreeDeMorgan.var (Fin.last n).castSucc)) = ⊤ :=
          ((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left hL
        unfold piAlignTubeLR
        rw [PartialHetTube.or_right _ _ _ _ _ hLR hR]
        have hpen : (σ ≫ τ).toFun (Fin.last n).castSucc = ⊤ := by
          rwa [← CubeHom.eval_comp, CubeHom.eval_var] at hR
        by_cases hU : CubeHom.eval σ (CubeHom.eval τ (FreeDeMorgan.var (Fin.last (n + 1)))ᶜ) = ⊤
        · unfold piAlignTubeUD
          rw [PartialHetTube.or_left _ _ _ _ _ hUD hU]
          have hlst : (σ ≫ τ).toFun (Fin.last (n + 1)) = ⊥ := by
            rwa [← CubeHom.eval_comp, CubeHom.eval_compl, CubeHom.eval_var,
              DeMorganAlgebra.compl_eq_top_iff] at hU
          refine HEq.trans (B.castObj_heq _ _) (HEq.symm (HEq.trans (B.castObj_heq _ _) ?_))
          exact (hface (CubeHom.inst0_comp_faceR n) (CubeHom.inst1_comp_faceU n)
            sq.r sq.u sq.ru sq.r_at0 sq.u_at1
            (by dsimp only; rw [hlst, CubeHom.comp_inst, CubeHom.eval_bot])
            (by dsimp only; rw [hpen, CubeHom.comp_inst, CubeHom.eval_top]) _ _
            (HEq.trans (A.toDepPresheaf.castObj_heq _ _)
              (A.toDepPresheaf.castObj_heq _ _).symm)).symm
        · have hD : CubeHom.eval σ (CubeHom.eval τ (FreeDeMorgan.var (Fin.last (n + 1)))) = ⊤ :=
            ((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left hU
          unfold piAlignTubeUD
          rw [PartialHetTube.or_right _ _ _ _ _ hUD hD]
          have hlst : (σ ≫ τ).toFun (Fin.last (n + 1)) = ⊤ := by
            rwa [← CubeHom.eval_comp, CubeHom.eval_var] at hD
          refine HEq.trans (B.castObj_heq _ _) (HEq.symm (HEq.trans (B.castObj_heq _ _) ?_))
          exact (hface (CubeHom.inst1_comp_faceR n) (CubeHom.inst1_comp_faceD n)
            sq.r sq.d sq.rd sq.r_at1 sq.d_at1
            (by dsimp only; rw [hlst, CubeHom.comp_inst, CubeHom.eval_top])
            (by dsimp only; rw [hpen, CubeHom.comp_inst, CubeHom.eval_top]) _ _
            (HEq.trans (A.toDepPresheaf.castObj_heq _ _)
              (A.toDepPresheaf.castObj_heq _ _).symm)).symm)

private theorem piAlignTube_left {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ.timesI2)
    (B : DepPresheaf.{max u v, w} A.toDepPresheaf.ext) {k m n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} (sq : HollowSquare (piDep A.toDepPresheaf B) (CubicalSet.sqCtx γ))
    (τ : CubeCat.mk m ⟶ CubeCat.mk (n + 2))
    (a : A.obj (CubicalSet.restrict τ (CubicalSet.sqCtx γ)))
    (σ : CubeCat.mk k ⟶ CubeCat.mk m) (r : FreeDeMorgan k)
    (h : CubeHom.eval σ (CubeHom.eval τ (CubeHom.sqBoundary n)) = ⊤)
    (hLR : CubeHom.eval σ
      (CubeHom.eval τ (FreeDeMorgan.var (Fin.last n).castSucc)ᶜ ⊔
        CubeHom.eval τ (FreeDeMorgan.var (Fin.last n).castSucc)) = ⊤) :
    (piAlignTube A B sq τ a).app σ r h = (piAlignTubeLR A B sq τ a).app σ r hLR := by
  have hrec : ∀ {ψ₁ ψ₂ : FreeDeMorgan m} (heq : ψ₁ = ψ₂)
      (v : PartialHetTube B (reflLine A τ γ a) ψ₁) (hp : CubeHom.eval σ ψ₂ = ⊤),
      (congrArg (PartialHetTube B (reflLine A τ γ a)) heq ▸ v).app σ r hp =
        v.app σ r (by rwa [heq]) := by
    rintro _ _ rfl _ _; rfl
  unfold piAlignTube
  rw [hrec (eval_sqBoundary_eq τ).symm _ h, PartialHetTube.or_left _ _ _ _ _ _ hLR]

private theorem piAlignTube_right {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ.timesI2)
    (B : DepPresheaf.{max u v, w} A.toDepPresheaf.ext) {k m n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} (sq : HollowSquare (piDep A.toDepPresheaf B) (CubicalSet.sqCtx γ))
    (τ : CubeCat.mk m ⟶ CubeCat.mk (n + 2))
    (a : A.obj (CubicalSet.restrict τ (CubicalSet.sqCtx γ)))
    (σ : CubeCat.mk k ⟶ CubeCat.mk m) (r : FreeDeMorgan k)
    (h : CubeHom.eval σ (CubeHom.eval τ (CubeHom.sqBoundary n)) = ⊤)
    (hUD : CubeHom.eval σ
      (CubeHom.eval τ (FreeDeMorgan.var (Fin.last (n + 1)))ᶜ ⊔
        CubeHom.eval τ (FreeDeMorgan.var (Fin.last (n + 1)))) = ⊤) :
    (piAlignTube A B sq τ a).app σ r h = (piAlignTubeUD A B sq τ a).app σ r hUD := by
  have hrec : ∀ {ψ₁ ψ₂ : FreeDeMorgan m} (heq : ψ₁ = ψ₂)
      (v : PartialHetTube B (reflLine A τ γ a) ψ₁) (hp : CubeHom.eval σ ψ₂ = ⊤),
      (congrArg (PartialHetTube B (reflLine A τ γ a)) heq ▸ v).app σ r hp =
        v.app σ r (by rwa [heq]) := by
    rintro _ _ rfl _ _; rfl
  unfold piAlignTube
  rw [hrec (eval_sqBoundary_eq τ).symm _ h, PartialHetTube.or_right _ _ _ _ _ _ hUD]

/-! ### Pointwise Aligned Value and Theorem 4.13 (`SqPFill-Pi`) -/

private theorem restrict_tau_eq_inst2 {Γ : CubicalSet.{u}} {m n : ℕ}
    (τ : CubeCat.mk m ⟶ CubeCat.mk (n + 2)) (γ : Γ.obj (op ⟨n⟩)) :
    CubicalSet.restrict τ (CubicalSet.sqCtx γ) =
      CubicalSet.restrict (CubeHom.inst2 (τ.toFun (Fin.last n).castSucc)
          (τ.toFun (Fin.last (n + 1))))
        (CubicalSet.sqCtx (CubicalSet.restrict (τ ≫ CubeHom.weaken2 n) γ)) := by
  rw [← CubicalSet.map_lift2_sqCtx, ← CubicalSet.restrict_comp, CubeHom.inst2_comp_lift2,
    ← CubeHom.eq_snoc2_weaken2 τ]

/-- Step 2 diagonal base value `fB(i, j)` in `B` over `inst0 m` of the `transportRefl` line. -/
private def piFillBase {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ.timesI2)
    (B : KanType.{max u v, w} A.toDepPresheaf.ext)
    (hB : SqPFillFamily A.toDepPresheaf B.toDepPresheaf) {m n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)}
    (sq : HollowSquare (piDep A.toDepPresheaf B.toDepPresheaf) (CubicalSet.sqCtx γ))
    (τ : CubeCat.mk m ⟶ CubeCat.mk (n + 2))
    (a : A.obj (CubicalSet.restrict τ (CubicalSet.sqCtx γ))) :
    B.obj (CubicalSet.restrict (Γ := A.toDepPresheaf.ext) (CubeHom.inst0 m)
      (reflLine A τ γ a)) :=
  let τ₀ := τ ≫ CubeHom.weaken2 n
  let i := τ.toFun (Fin.last n).castSucc
  let j := τ.toFun (Fin.last (n + 1))
  let γ' := CubicalSet.restrict τ₀ γ
  let a' := A.toDepPresheaf.castObj (restrict_tau_eq_inst2 τ γ) a
  let s := spread A γ' i j a'
  let sq' := (sq.subst τ₀).castCtx (CubicalSet.map_lift2_sqCtx τ₀ γ)
  let fB := hB.fill s (piAppliedSq sq' s)
  B.toDepPresheaf.castObj (by
    unfold reflLine
    rw [DepPresheaf.restrict_ext, DepPresheaf.restrict_ext]
    refine Sigma.ext (by
      dsimp only
      rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id,
        restrict_tau_eq_inst2 τ γ]) ?_
    refine HEq.trans (subst_inst2_spread A γ' i j a') ?_
    refine HEq.symm (HEq.trans (A.transportRefl a).at0 ?_)
    refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
    refine A.transport_heq (by rw [restrict_tau_eq_inst2 τ γ]) ?_
    exact HEq.trans (A.toDepPresheaf.castObj_heq _ _)
      (HEq.trans (A.toDepPresheaf.castObj_heq _ _).symm (A.toDepPresheaf.castObj_heq _ _).symm))
    (B.subst (CubeHom.inst2 i j) fB.val)

private theorem piFillBase_agree {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ.timesI2)
    (B : KanType.{max u v, w} A.toDepPresheaf.ext)
    (hB : SqPFillFamily A.toDepPresheaf B.toDepPresheaf) {m n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)}
    (sq : HollowSquare (piDep A.toDepPresheaf B.toDepPresheaf) (CubicalSet.sqCtx γ))
    (τ : CubeCat.mk m ⟶ CubeCat.mk (n + 2))
    (a : A.obj (CubicalSet.restrict τ (CubicalSet.sqCtx γ)))
    {k : ℕ} (σ : CubeCat.mk k ⟶ CubeCat.mk m)
    (h : CubeHom.eval σ (CubeHom.eval τ (CubeHom.sqBoundary n)) = ⊤) :
    B.subst σ (piFillBase A B hB sq τ a) ≍
      (piAlignTube A B.toDepPresheaf sq τ a).app σ ⊥ h := by
  let τ₀ := τ ≫ CubeHom.weaken2 n
  let i := τ.toFun (Fin.last n).castSucc
  let j := τ.toFun (Fin.last (n + 1))
  let γ' := CubicalSet.restrict τ₀ γ
  let a' := A.toDepPresheaf.castObj (restrict_tau_eq_inst2 τ γ) a
  let s := spread A γ' i j a'
  let sq' := (sq.subst τ₀).castCtx (CubicalSet.map_lift2_sqCtx τ₀ γ)
  let fB := hB.fill s (piAppliedSq sq' s)
  have harg : A.subst (σ ≫ CubeHom.inst2 i j) s ≍
      A.subst (CubeHom.snoc σ ⊥) (A.transportRefl a).val := by
    refine HEq.trans (A.subst_comp σ (CubeHom.inst2 i j) s) ?_
    have hdiag : A.subst (CubeHom.inst2 i j) s ≍
        A.subst (CubeHom.inst0 m) (A.transportRefl a).val := by
      refine HEq.trans (subst_inst2_spread A γ' i j a') ?_
      refine HEq.symm (HEq.trans (A.transportRefl a).at0 ?_)
      refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
      refine A.transport_heq (by rw [restrict_tau_eq_inst2 τ γ]) ?_
      exact HEq.trans (A.toDepPresheaf.castObj_heq _ _)
        (HEq.trans (A.toDepPresheaf.castObj_heq _ _).symm (A.toDepPresheaf.castObj_heq _ _).symm)
    refine HEq.trans (A.subst_heq rfl (by
      rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id,
        restrict_tau_eq_inst2 τ γ]) hdiag) ?_
    refine HEq.trans (A.subst_comp σ (CubeHom.inst0 m) (A.transportRefl a).val).symm ?_
    exact A.subst_heq (by rw [CubeHom.comp_inst, CubeHom.eval_bot]) rfl HEq.rfl
  have hface_step : ∀ (fm : CubeCat.mk (m + 1) ⟶ CubeCat.mk (m + 2))
      (fn : CubeCat.mk (n + 1) ⟶ CubeCat.mk (n + 2))
      (hfl : fm ≫ CubeHom.lift2 τ₀ = CubeHom.lift τ₀ ≫ fn)
      (ν : CubeCat.mk k ⟶ CubeCat.mk (m + 1))
      (hν : ν ≫ fm = σ ≫ CubeHom.inst2 i j)
      (fe' : PiEl A.toDepPresheaf B.toDepPresheaf (CubicalSet.restrict fm (CubicalSet.sqCtx γ')))
      (fe : PiEl A.toDepPresheaf B.toDepPresheaf (CubicalSet.restrict fn (CubicalSet.sqCtx γ)))
      (hfe : (piDep A.toDepPresheaf B.toDepPresheaf).subst (CubeHom.lift τ₀) fe ≍ fe')
      (hat : B.subst fm fB.val = B.toDepPresheaf.castObj (by
        rw [DepPresheaf.restrict_ext]
        exact Sigma.ext (CubicalSet.restrict_id _) (A.toDepPresheaf.castObj_heq _ _))
        (fe'.app (𝟙 _) (A.toDepPresheaf.castObj (CubicalSet.restrict_id _).symm (A.subst fm s))))
      (μ : CubeCat.mk k ⟶ CubeCat.mk (n + 1))
      (hμ : μ = ν ≫ CubeHom.lift τ₀)
      (x : A.obj (CubicalSet.restrict μ (CubicalSet.restrict fn (CubicalSet.sqCtx γ))))
      (hx : x ≍ A.subst (CubeHom.snoc σ ⊥) (A.transportRefl a).val),
      B.subst σ (piFillBase A B hB sq τ a) ≍ fe.app μ x := by
    intro fm fn hfl ν hν fe' fe hfe hat μ hμ x hx
    unfold piFillBase
    dsimp only
    refine HEq.trans (B.toDepPresheaf.subst_castObj_heq σ _ _) ?_
    refine HEq.trans (B.subst_comp σ (CubeHom.inst2 i j) fB.val).symm ?_
    refine HEq.trans (B.subst_heq hν.symm rfl HEq.rfl) ?_
    refine HEq.trans (B.subst_comp ν fm fB.val) ?_
    rw [hat]
    refine HEq.trans (B.toDepPresheaf.subst_castObj_heq ν _ _) ?_
    refine HEq.trans (fe'.natural ν (𝟙 _) _) ?_
    have hγf : CubicalSet.restrict (CubeHom.lift τ₀) (CubicalSet.restrict fn (CubicalSet.sqCtx γ)) =
        CubicalSet.restrict fm (CubicalSet.sqCtx γ') := by
      rw [← CubicalSet.restrict_comp, ← hfl, CubicalSet.restrict_comp, CubicalSet.map_lift2_sqCtx]
    have happ1 : fe'.app (ν ≫ 𝟙 _)
        (A.toDepPresheaf.castObj (CubicalSet.restrict_comp ν (𝟙 _) _).symm
          (A.subst ν (A.toDepPresheaf.castObj (CubicalSet.restrict_id _).symm (A.subst fm s)))) ≍
        ((piDep A.toDepPresheaf B.toDepPresheaf).subst (CubeHom.lift τ₀) fe).app ν
          (A.toDepPresheaf.castObj (by rw [hγf, ← CubicalSet.restrict_comp, hν])
            (A.subst (σ ≫ CubeHom.inst2 i j) s)) := by
      refine piEl_app_heq hγf.symm (Category.comp_id ν) hfe.symm ?_
      refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
      refine HEq.trans (A.toDepPresheaf.subst_castObj_heq ν _ _) ?_
      refine HEq.trans (A.subst_comp ν fm s).symm ?_
      exact HEq.trans (A.subst_heq hν rfl HEq.rfl) (A.toDepPresheaf.castObj_heq _ _).symm
    refine HEq.trans happ1 ?_
    refine HEq.trans (piEl_subst_app_heq ν (CubeHom.lift τ₀) fe _) ?_
    refine piEl_app_heq rfl hμ.symm HEq.rfl ?_
    exact HEq.trans (A.toDepPresheaf.castObj_heq _ _)
      (HEq.trans (A.toDepPresheaf.castObj_heq _ _) (HEq.trans harg hx.symm))
  have hφ : CubeHom.eval σ (CubeHom.eval τ (CubeHom.sqBoundary n)) =
      CubeHom.eval σ
        ((CubeHom.eval τ (FreeDeMorgan.var (Fin.last n).castSucc)ᶜ ⊔
          CubeHom.eval τ (FreeDeMorgan.var (Fin.last n).castSucc)) ⊔
        (CubeHom.eval τ (FreeDeMorgan.var (Fin.last (n + 1)))ᶜ ⊔
          CubeHom.eval τ (FreeDeMorgan.var (Fin.last (n + 1))))) := by
    rw [eval_sqBoundary_eq]
  by_cases hLR : CubeHom.eval σ
      (CubeHom.eval τ (FreeDeMorgan.var (Fin.last n).castSucc)ᶜ ⊔
        CubeHom.eval τ (FreeDeMorgan.var (Fin.last n).castSucc)) = ⊤
  · rw [piAlignTube_left A B.toDepPresheaf sq τ a σ ⊥ h hLR]
    by_cases hL : CubeHom.eval σ (CubeHom.eval τ (FreeDeMorgan.var (Fin.last n).castSucc)ᶜ) = ⊤
    · unfold piAlignTubeLR
      rw [PartialHetTube.or_left _ _ _ _ _ hLR hL]
      refine HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_)
      have hi : CubeHom.eval σ i = ⊥ := by
        rwa [CubeHom.eval_compl, CubeHom.eval_var, CubeHom.eval_compl,
          DeMorganAlgebra.compl_eq_top_iff] at hL
      exact (hface_step (CubeHom.faceL m) (CubeHom.faceL n) (CubeHom.faceL_comp_lift2 τ₀)
        (CubeHom.snoc σ (CubeHom.eval σ j))
        (by rw [CubeHom.snoc_comp_faceL, CubeHom.comp_inst2, hi])
        sq'.l sq.l (HEq.trans (sq.subst_l_heq τ₀).symm (HollowSquare.castCtx_l_heq _ _).symm)
        fB.atL _ (by
          dsimp only [τ₀, i, j]
          simp only [CubeHom.snoc_comp_lift, CubeHom.comp_toFun]) _
        (A.toDepPresheaf.castObj_heq _ _)).symm
    · have hR : CubeHom.eval σ (CubeHom.eval τ (FreeDeMorgan.var (Fin.last n).castSucc)) = ⊤ :=
        ((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left hL
      unfold piAlignTubeLR
      rw [PartialHetTube.or_right _ _ _ _ _ hLR hR]
      refine HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_)
      have hi : CubeHom.eval σ i = ⊤ := by rwa [CubeHom.eval_var] at hR
      exact (hface_step (CubeHom.faceR m) (CubeHom.faceR n) (CubeHom.faceR_comp_lift2 τ₀)
        (CubeHom.snoc σ (CubeHom.eval σ j))
        (by rw [CubeHom.snoc_comp_faceR, CubeHom.comp_inst2, hi])
        sq'.r sq.r (HEq.trans (sq.subst_r_heq τ₀).symm (HollowSquare.castCtx_r_heq _ _).symm)
        fB.atR _ (by
          dsimp only [τ₀, i, j]
          simp only [CubeHom.snoc_comp_lift, CubeHom.comp_toFun]) _
        (A.toDepPresheaf.castObj_heq _ _)).symm
  · have hUD : CubeHom.eval σ
        (CubeHom.eval τ (FreeDeMorgan.var (Fin.last (n + 1)))ᶜ ⊔
          CubeHom.eval τ (FreeDeMorgan.var (Fin.last (n + 1)))) = ⊤ :=
      ((FreeDeMorgan.sup_eq_top_iff _ _).mp (by
        rw [← CubeHom.eval_sup, ← hφ]; exact h)).resolve_left hLR
    rw [piAlignTube_right A B.toDepPresheaf sq τ a σ ⊥ h hUD]
    by_cases hU : CubeHom.eval σ (CubeHom.eval τ (FreeDeMorgan.var (Fin.last (n + 1)))ᶜ) = ⊤
    · unfold piAlignTubeUD
      rw [PartialHetTube.or_left _ _ _ _ _ hUD hU]
      refine HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_)
      have hj : CubeHom.eval σ j = ⊥ := by
        rwa [CubeHom.eval_compl, CubeHom.eval_var, CubeHom.eval_compl,
          DeMorganAlgebra.compl_eq_top_iff] at hU
      exact (hface_step (CubeHom.faceU m) (CubeHom.faceU n) (CubeHom.faceU_comp_lift2 τ₀)
        (CubeHom.snoc σ (CubeHom.eval σ i))
        (by rw [CubeHom.snoc_comp_faceU, CubeHom.comp_inst2, hj])
        sq'.u sq.u (HEq.trans (sq.subst_u_heq τ₀).symm (HollowSquare.castCtx_u_heq _ _).symm)
        fB.atU _ (by
          dsimp only [τ₀, i, j]
          simp only [CubeHom.snoc_comp_lift, CubeHom.comp_toFun]) _
        (A.toDepPresheaf.castObj_heq _ _)).symm
    · have hD : CubeHom.eval σ (CubeHom.eval τ (FreeDeMorgan.var (Fin.last (n + 1)))) = ⊤ :=
        ((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left hU
      unfold piAlignTubeUD
      rw [PartialHetTube.or_right _ _ _ _ _ hUD hD]
      refine HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_)
      have hj : CubeHom.eval σ j = ⊤ := by rwa [CubeHom.eval_var] at hD
      exact (hface_step (CubeHom.faceD m) (CubeHom.faceD n) (CubeHom.faceD_comp_lift2 τ₀)
        (CubeHom.snoc σ (CubeHom.eval σ i))
        (by rw [CubeHom.snoc_comp_faceD, CubeHom.comp_inst2, hj])
        sq'.d sq.d (HEq.trans (sq.subst_d_heq τ₀).symm (HollowSquare.castCtx_d_heq _ _).symm)
        fB.atD _ (by
          dsimp only [τ₀, i, j]
          simp only [CubeHom.snoc_comp_lift, CubeHom.comp_toFun]) _
        (A.toDepPresheaf.castObj_heq _ _)).symm

private theorem restrict_inst1_reflLine {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ.timesI2)
    {m n : ℕ} (τ : CubeCat.mk m ⟶ CubeCat.mk (n + 2)) (γ : Γ.obj (op ⟨n⟩))
    (a : A.obj (CubicalSet.restrict τ (CubicalSet.sqCtx γ))) :
    CubicalSet.restrict (Γ := A.toDepPresheaf.ext) (CubeHom.inst1 m) (reflLine A τ γ a) =
      ⟨CubicalSet.restrict τ (CubicalSet.sqCtx γ), a⟩ := by
  unfold reflLine
  rw [DepPresheaf.restrict_ext]
  exact Sigma.ext (by
    dsimp only
    rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id])
    (A.transportRefl a).at1

/-- Aligned value of the filled `PiEl` at `(τ, a)` via `B.comp` (Figure 23). -/
private def piFillApp {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ.timesI2)
    (B : KanType.{max u v, w} A.toDepPresheaf.ext)
    (hB : SqPFillFamily A.toDepPresheaf B.toDepPresheaf) {m n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)}
    (sq : HollowSquare (piDep A.toDepPresheaf B.toDepPresheaf) (CubicalSet.sqCtx γ))
    (τ : CubeCat.mk m ⟶ CubeCat.mk (n + 2))
    (a : A.obj (CubicalSet.restrict τ (CubicalSet.sqCtx γ))) :
    B.obj ⟨CubicalSet.restrict τ (CubicalSet.sqCtx γ), a⟩ :=
  B.toDepPresheaf.castObj (restrict_inst1_reflLine A τ γ a)
    (B.comp (reflLine A τ γ a) (CubeHom.eval τ (CubeHom.sqBoundary n))
      (piAlignTube A B.toDepPresheaf sq τ a)
      (piFillBase A B hB sq τ a)
      (piFillBase_agree A B hB sq τ a))

/-- Functoriality of `HollowSquare.subst` combined with `CubicalSet.map_lift2_sqCtx`. -/
private theorem hollowSquare_subst_comp_sqCtx {Γ : CubicalSet.{u}}
    {C : DepPresheaf.{u, v} Γ.timesI2} {k m n : ℕ}
    (ρ : CubeCat.mk k ⟶ CubeCat.mk m) (σ : CubeCat.mk m ⟶ CubeCat.mk n)
    (ν : CubeCat.mk k ⟶ CubeCat.mk n) (hν : ρ ≫ σ = ν) {γ : Γ.obj (op ⟨n⟩)}
    (sq : HollowSquare C (CubicalSet.sqCtx γ)) :
    ((((sq.subst σ).castCtx (CubicalSet.map_lift2_sqCtx σ γ)).subst ρ).castCtx
        (CubicalSet.map_lift2_sqCtx ρ (CubicalSet.restrict σ γ))) ≍
      ((sq.subst ν).castCtx (CubicalSet.map_lift2_sqCtx ν γ)) := by
  have hγ : CubicalSet.restrict ρ (CubicalSet.restrict σ γ) = CubicalSet.restrict ν γ := by
    rw [← CubicalSet.restrict_comp, hν]
  refine HollowSquare.heq_of_fields (by rw [hγ])
    (HEq.trans (HollowSquare.castCtx_lu_heq _ _) (HEq.trans (HollowSquare.subst_lu_heq ρ _)
      (HEq.trans (C.subst_heq rfl (by
        rw [← CubicalSet.restrict_comp, CubeHom.comp_inst2, CubeHom.eval_bot,
          ← CubeHom.inst2_comp_lift2, CubicalSet.restrict_comp, CubicalSet.map_lift2_sqCtx])
        (HEq.trans (HollowSquare.castCtx_lu_heq _ _) (HollowSquare.subst_lu_heq σ _)))
        (HEq.trans (C.subst_comp ρ σ sq.lu).symm
          (HEq.trans (C.subst_heq hν rfl HEq.rfl)
            (HEq.trans (sq.subst_lu_heq ν).symm (HollowSquare.castCtx_lu_heq _ _).symm))))))
    (HEq.trans (HollowSquare.castCtx_ru_heq _ _) (HEq.trans (HollowSquare.subst_ru_heq ρ _)
      (HEq.trans (C.subst_heq rfl (by
        rw [← CubicalSet.restrict_comp, CubeHom.comp_inst2, CubeHom.eval_top, CubeHom.eval_bot,
          ← CubeHom.inst2_comp_lift2, CubicalSet.restrict_comp, CubicalSet.map_lift2_sqCtx])
        (HEq.trans (HollowSquare.castCtx_ru_heq _ _) (HollowSquare.subst_ru_heq σ _)))
        (HEq.trans (C.subst_comp ρ σ sq.ru).symm
          (HEq.trans (C.subst_heq hν rfl HEq.rfl)
            (HEq.trans (sq.subst_ru_heq ν).symm (HollowSquare.castCtx_ru_heq _ _).symm))))))
    (HEq.trans (HollowSquare.castCtx_ld_heq _ _) (HEq.trans (HollowSquare.subst_ld_heq ρ _)
      (HEq.trans (C.subst_heq rfl (by
        rw [← CubicalSet.restrict_comp, CubeHom.comp_inst2, CubeHom.eval_bot, CubeHom.eval_top,
          ← CubeHom.inst2_comp_lift2, CubicalSet.restrict_comp, CubicalSet.map_lift2_sqCtx])
        (HEq.trans (HollowSquare.castCtx_ld_heq _ _) (HollowSquare.subst_ld_heq σ _)))
        (HEq.trans (C.subst_comp ρ σ sq.ld).symm
          (HEq.trans (C.subst_heq hν rfl HEq.rfl)
            (HEq.trans (sq.subst_ld_heq ν).symm (HollowSquare.castCtx_ld_heq _ _).symm))))))
    (HEq.trans (HollowSquare.castCtx_rd_heq _ _) (HEq.trans (HollowSquare.subst_rd_heq ρ _)
      (HEq.trans (C.subst_heq rfl (by
        rw [← CubicalSet.restrict_comp, CubeHom.comp_inst2, CubeHom.eval_top,
          ← CubeHom.inst2_comp_lift2, CubicalSet.restrict_comp, CubicalSet.map_lift2_sqCtx])
        (HEq.trans (HollowSquare.castCtx_rd_heq _ _) (HollowSquare.subst_rd_heq σ _)))
        (HEq.trans (C.subst_comp ρ σ sq.rd).symm
          (HEq.trans (C.subst_heq hν rfl HEq.rfl)
            (HEq.trans (sq.subst_rd_heq ν).symm (HollowSquare.castCtx_rd_heq _ _).symm))))))
    (HEq.trans (HollowSquare.castCtx_l_heq _ _) (HEq.trans (HollowSquare.subst_l_heq ρ _)
      (HEq.trans (C.subst_heq rfl (by
        rw [← CubicalSet.restrict_comp, ← CubeHom.faceL_comp_lift2, CubicalSet.restrict_comp,
          CubicalSet.map_lift2_sqCtx])
        (HEq.trans (HollowSquare.castCtx_l_heq _ _) (HollowSquare.subst_l_heq σ _)))
        (HEq.trans (C.subst_comp (CubeHom.lift ρ) (CubeHom.lift σ) sq.l).symm
          (HEq.trans (C.subst_heq (by rw [← CubeHom.lift_comp, hν]) rfl HEq.rfl)
            (HEq.trans (sq.subst_l_heq ν).symm (HollowSquare.castCtx_l_heq _ _).symm))))))
    (HEq.trans (HollowSquare.castCtx_r_heq _ _) (HEq.trans (HollowSquare.subst_r_heq ρ _)
      (HEq.trans (C.subst_heq rfl (by
        rw [← CubicalSet.restrict_comp, ← CubeHom.faceR_comp_lift2, CubicalSet.restrict_comp,
          CubicalSet.map_lift2_sqCtx])
        (HEq.trans (HollowSquare.castCtx_r_heq _ _) (HollowSquare.subst_r_heq σ _)))
        (HEq.trans (C.subst_comp (CubeHom.lift ρ) (CubeHom.lift σ) sq.r).symm
          (HEq.trans (C.subst_heq (by rw [← CubeHom.lift_comp, hν]) rfl HEq.rfl)
            (HEq.trans (sq.subst_r_heq ν).symm (HollowSquare.castCtx_r_heq _ _).symm))))))
    (HEq.trans (HollowSquare.castCtx_u_heq _ _) (HEq.trans (HollowSquare.subst_u_heq ρ _)
      (HEq.trans (C.subst_heq rfl (by
        rw [← CubicalSet.restrict_comp, ← CubeHom.faceU_comp_lift2, CubicalSet.restrict_comp,
          CubicalSet.map_lift2_sqCtx])
        (HEq.trans (HollowSquare.castCtx_u_heq _ _) (HollowSquare.subst_u_heq σ _)))
        (HEq.trans (C.subst_comp (CubeHom.lift ρ) (CubeHom.lift σ) sq.u).symm
          (HEq.trans (C.subst_heq (by rw [← CubeHom.lift_comp, hν]) rfl HEq.rfl)
            (HEq.trans (sq.subst_u_heq ν).symm (HollowSquare.castCtx_u_heq _ _).symm))))))
    (HEq.trans (HollowSquare.castCtx_d_heq _ _) (HEq.trans (HollowSquare.subst_d_heq ρ _)
      (HEq.trans (C.subst_heq rfl (by
        rw [← CubicalSet.restrict_comp, ← CubeHom.faceD_comp_lift2, CubicalSet.restrict_comp,
          CubicalSet.map_lift2_sqCtx])
        (HEq.trans (HollowSquare.castCtx_d_heq _ _) (HollowSquare.subst_d_heq σ _)))
        (HEq.trans (C.subst_comp (CubeHom.lift ρ) (CubeHom.lift σ) sq.d).symm
          (HEq.trans (C.subst_heq (by rw [← CubeHom.lift_comp, hν]) rfl HEq.rfl)
            (HEq.trans (sq.subst_d_heq ν).symm (HollowSquare.castCtx_d_heq _ _).symm))))))

/-- Naturality of `piFillApp` under cube substitutions `ρ : k ⟶ m`. -/
private theorem subst_piFillApp {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ.timesI2)
    (B : KanType.{max u v, w} A.toDepPresheaf.ext)
    (hB : SqPFillFamily A.toDepPresheaf B.toDepPresheaf) {k m n : ℕ}
    (ρ : CubeCat.mk k ⟶ CubeCat.mk m) {γ : Γ.obj (op ⟨n⟩)}
    (sq : HollowSquare (piDep A.toDepPresheaf B.toDepPresheaf) (CubicalSet.sqCtx γ))
    (τ : CubeCat.mk m ⟶ CubeCat.mk (n + 2))
    (a : A.obj (CubicalSet.restrict τ (CubicalSet.sqCtx γ))) :
    B.subst ρ (piFillApp A B hB sq τ a) ≍
      piFillApp A B hB sq (ρ ≫ τ)
        (A.toDepPresheaf.castObj (CubicalSet.restrict_comp ρ τ _).symm (A.subst ρ a)) := by
  let a₂ : A.obj (CubicalSet.restrict (ρ ≫ τ) (CubicalSet.sqCtx γ)) :=
    A.toDepPresheaf.castObj (CubicalSet.restrict_comp ρ τ _).symm (A.subst ρ a)
  have hL : CubicalSet.restrict (Γ := A.toDepPresheaf.ext) (CubeHom.lift ρ) (reflLine A τ γ a) =
      reflLine A (ρ ≫ τ) γ a₂ := by
    unfold reflLine
    rw [DepPresheaf.restrict_ext]
    refine Sigma.ext (by
      dsimp only
      rw [← CubicalSet.restrict_comp (CubeHom.lift ρ), CubeHom.lift_comp_weaken,
        CubicalSet.restrict_comp, ← CubicalSet.restrict_comp ρ τ]) ?_
    exact A.subst_transportRefl ρ (CubicalSet.restrict_comp ρ τ _).symm
      (A.toDepPresheaf.castObj_heq _ _).symm
  have hφ : CubeHom.eval ρ (CubeHom.eval τ (CubeHom.sqBoundary n)) =
      CubeHom.eval (ρ ≫ τ) (CubeHom.sqBoundary n) := (CubeHom.eval_comp ρ τ _).symm
  have hbase : B.subst ρ (piFillBase A B hB sq τ a) ≍ piFillBase A B hB sq (ρ ≫ τ) a₂ := by
    unfold piFillBase
    dsimp only
    let τ₀ := τ ≫ CubeHom.weaken2 n
    let i := τ.toFun (Fin.last n).castSucc
    let j := τ.toFun (Fin.last (n + 1))
    let γ₁ := CubicalSet.restrict τ₀ γ
    let a₁' := A.toDepPresheaf.castObj (restrict_tau_eq_inst2 τ γ) a
    let s₁ := spread A γ₁ i j a₁'
    let sq₁ := (sq.subst τ₀).castCtx (CubicalSet.map_lift2_sqCtx τ₀ γ)
    let γ₂ := CubicalSet.restrict ((ρ ≫ τ) ≫ CubeHom.weaken2 n) γ
    let a₂' := A.toDepPresheaf.castObj (restrict_tau_eq_inst2 (ρ ≫ τ) γ) a₂
    let s₂ := spread A γ₂ ((ρ ≫ τ).toFun (Fin.last n).castSucc)
      ((ρ ≫ τ).toFun (Fin.last (n + 1))) a₂'
    let sq₂ := (sq.subst ((ρ ≫ τ) ≫ CubeHom.weaken2 n)).castCtx
      (CubicalSet.map_lift2_sqCtx ((ρ ≫ τ) ≫ CubeHom.weaken2 n) γ)
    have hγ12 : CubicalSet.restrict ρ γ₁ = γ₂ := by
      dsimp only [τ₀, γ₁, γ₂]
      rw [← CubicalSet.restrict_comp, Category.assoc]
    have hs12 : A.subst (CubeHom.lift2 ρ) s₁ ≍ s₂ := by
      have hs := subst_spread A ρ γ₁ i j a₁'
        (A.toDepPresheaf.castObj (by rw [hγ12, CubeHom.comp_toFun, CubeHom.comp_toFun]) a₂')
        (by
          refine HEq.trans (A.toDepPresheaf.subst_castObj_heq ρ _ _) ?_
          exact HEq.trans (A.toDepPresheaf.castObj_heq _ _).symm
            (HEq.trans (A.toDepPresheaf.castObj_heq _ _).symm
              (A.toDepPresheaf.castObj_heq _ _).symm))
      refine HEq.trans hs ?_
      have hcongr : ∀ {g₁ g₂ : Γ.obj (op ⟨k⟩)} (hg : g₁ = g₂)
          {r₁ r₂ t₁ t₂ : FreeDeMorgan k} (hr : r₁ = r₂) (ht : t₁ = t₂)
          {x₁ : A.obj (CubicalSet.restrict (CubeHom.inst2 r₁ t₁) (CubicalSet.sqCtx g₁))}
          {x₂ : A.obj (CubicalSet.restrict (CubeHom.inst2 r₂ t₂) (CubicalSet.sqCtx g₂))}
          (hx : x₁ ≍ x₂),
          spread A g₁ r₁ t₁ x₁ ≍ spread A g₂ r₂ t₂ x₂ := by
        rintro _ _ rfl _ _ _ _ rfl rfl _ _ hx; cases hx; exact HEq.rfl
      exact hcongr hγ12 (CubeHom.comp_toFun ρ τ _).symm (CubeHom.comp_toFun ρ τ _).symm
        (A.toDepPresheaf.castObj_heq _ _)
    have hsq12 : ((sq₁.subst ρ).castCtx (CubicalSet.map_lift2_sqCtx ρ γ₁)) ≍ sq₂ :=
      hollowSquare_subst_comp_sqCtx ρ τ₀ ((ρ ≫ τ) ≫ CubeHom.weaken2 n)
        (Category.assoc ρ τ (CubeHom.weaken2 n)).symm sq
    have hf12 : B.subst (CubeHom.lift2 ρ) (hB.fill s₁ (piAppliedSq sq₁ s₁)).val ≍
        (hB.fill s₂ (piAppliedSq sq₂ s₂)).val := by
      refine HEq.trans (hB.natural ρ s₁ (piAppliedSq sq₁ s₁)) ?_
      refine hB.fill_heq hγ12 (HEq.trans (A.toDepPresheaf.castObj_heq _ _) hs12) ?_
      have hpa := subst_piAppliedSq ρ sq₁ s₁
        (A.toDepPresheaf.castObj (CubicalSet.map_lift2_sqCtx ρ γ₁)
          (A.subst (CubeHom.lift2 ρ) s₁)) (A.toDepPresheaf.castObj_heq _ _).symm
      refine HEq.trans ?_ (HEq.trans hpa ?_)
      · exact HEq.trans (HollowSquare.castCtx_heq _ _) (HollowSquare.castCtx_heq _ _).symm
      · have hcongr : ∀ {g₁ g₂ : Γ.obj (op ⟨k⟩)} (hg : g₁ = g₂)
            {q₁ : HollowSquare (piDep A.toDepPresheaf B.toDepPresheaf) (CubicalSet.sqCtx g₁)}
            {q₂ : HollowSquare (piDep A.toDepPresheaf B.toDepPresheaf) (CubicalSet.sqCtx g₂)}
            (hq : q₁ ≍ q₂)
            {t₁ : A.obj (CubicalSet.sqCtx g₁)} {t₂ : A.obj (CubicalSet.sqCtx g₂)} (ht : t₁ ≍ t₂),
            piAppliedSq q₁ t₁ ≍ piAppliedSq q₂ t₂ := by
          rintro _ _ rfl _ _ hq _ _ ht; cases hq; cases ht; exact HEq.rfl
        exact hcongr hγ12 hsq12 (HEq.trans (A.toDepPresheaf.castObj_heq _ _) hs12)
    refine HEq.trans (B.toDepPresheaf.subst_castObj_heq ρ _ _) ?_
    refine HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_)
    refine HEq.symm (HEq.trans (B.subst_comp ρ (CubeHom.inst2 i j) _).symm ?_)
    refine HEq.trans (B.subst_heq (by
      rw [CubeHom.comp_inst2, ← CubeHom.inst2_comp_lift2]) rfl HEq.rfl) ?_
    refine HEq.trans (B.subst_comp _ (CubeHom.lift2 ρ) _) ?_
    exact B.subst_heq
      (congrArg₂ CubeHom.inst2 (CubeHom.comp_toFun ρ τ _).symm (CubeHom.comp_toFun ρ τ _).symm) (by
        rw [DepPresheaf.restrict_ext]
        exact Sigma.ext (by dsimp only; rw [CubicalSet.map_lift2_sqCtx, hγ12]) hs12) hf12
  unfold piFillApp
  refine HEq.trans (B.toDepPresheaf.subst_castObj_heq ρ _ _) ?_
  refine HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_)
  refine HEq.symm (HEq.trans (B.subst_comp_nat ρ _ _ (piAlignTube A B.toDepPresheaf sq τ a)
    (piFillBase A B hB sq τ a) (piFillBase_agree A B hB sq τ a)) ?_)
  refine B.comp_heq hL hφ ?_ (HEq.trans (B.toDepPresheaf.castObj_heq _ _) hbase) _
    (piFillBase_agree A B hB sq (ρ ≫ τ) a₂)
  have hty : PartialHetTube B.toDepPresheaf
      (CubicalSet.restrict (Γ := A.toDepPresheaf.ext) (CubeHom.lift ρ) (reflLine A τ γ a))
      (CubeHom.eval ρ (CubeHom.eval τ (CubeHom.sqBoundary n))) =
      PartialHetTube B.toDepPresheaf (reflLine A (ρ ≫ τ) γ a₂)
        (CubeHom.eval (ρ ≫ τ) (CubeHom.sqBoundary n)) := by
    rw [hL, hφ]
  apply heq_of_eqRec_eq hty
  apply PartialHetTube.ext
  funext l σ r h
  apply eq_of_heq
  have hrec : ∀ {δ₁ δ₂ : A.toDepPresheaf.ext.obj (op ⟨k + 1⟩)} {ψ₁ ψ₂ : FreeDeMorgan k}
      (h1 : δ₁ = δ₂) (h2 : ψ₁ = ψ₂) (v : PartialHetTube B.toDepPresheaf δ₁ ψ₁)
      (hp : CubeHom.eval σ ψ₂ = ⊤),
      ((by rw [h1, h2] : PartialHetTube B.toDepPresheaf δ₁ ψ₁ =
        PartialHetTube B.toDepPresheaf δ₂ ψ₂) ▸ v).app σ r hp ≍ v.app σ r (by rwa [h2]) := by
    rintro _ _ _ _ rfl rfl _ _; exact HEq.rfl
  refine HEq.trans (hrec hL hφ _ h) ?_
  refine HEq.trans (PartialHetTube.reindex_app_heq _ ρ σ r _) ?_
  have hrefl_arg : A.subst (CubeHom.snoc (σ ≫ ρ) r) (A.transportRefl a).val ≍
      A.subst (CubeHom.snoc σ r) (A.transportRefl a₂).val := by
    refine HEq.trans (A.subst_heq (CubeHom.snoc_comp_lift σ r ρ).symm rfl HEq.rfl) ?_
    refine HEq.trans (A.subst_comp (CubeHom.snoc σ r) (CubeHom.lift ρ) _) ?_
    exact A.subst_heq rfl (by
      rw [← CubicalSet.restrict_comp (CubeHom.lift ρ), CubeHom.lift_comp_weaken,
        CubicalSet.restrict_comp, ← CubicalSet.restrict_comp ρ τ])
      (A.subst_transportRefl ρ (CubicalSet.restrict_comp ρ τ _).symm
        (A.toDepPresheaf.castObj_heq _ _).symm)
  have hφ' : CubeHom.eval σ (CubeHom.eval (ρ ≫ τ) (CubeHom.sqBoundary n)) =
      CubeHom.eval σ
        ((CubeHom.eval (ρ ≫ τ) (FreeDeMorgan.var (Fin.last n).castSucc)ᶜ ⊔
          CubeHom.eval (ρ ≫ τ) (FreeDeMorgan.var (Fin.last n).castSucc)) ⊔
        (CubeHom.eval (ρ ≫ τ) (FreeDeMorgan.var (Fin.last (n + 1)))ᶜ ⊔
          CubeHom.eval (ρ ≫ τ) (FreeDeMorgan.var (Fin.last (n + 1))))) := by
    rw [eval_sqBoundary_eq]
  by_cases hLR : CubeHom.eval σ
      (CubeHom.eval (ρ ≫ τ) (FreeDeMorgan.var (Fin.last n).castSucc)ᶜ ⊔
        CubeHom.eval (ρ ≫ τ) (FreeDeMorgan.var (Fin.last n).castSucc)) = ⊤
  · have hLR' : CubeHom.eval (σ ≫ ρ)
        (CubeHom.eval τ (FreeDeMorgan.var (Fin.last n).castSucc)ᶜ ⊔
          CubeHom.eval τ (FreeDeMorgan.var (Fin.last n).castSucc)) = ⊤ := by
      rwa [CubeHom.eval_sup, eval_comp_assoc, eval_comp_assoc, ← CubeHom.eval_sup]
    rw [piAlignTube_left _ _ _ _ _ _ _ _ hLR', piAlignTube_left _ _ _ _ _ _ _ _ hLR]
    by_cases hL1 : CubeHom.eval σ
        (CubeHom.eval (ρ ≫ τ) (FreeDeMorgan.var (Fin.last n).castSucc)ᶜ) = ⊤
    · have hL1' : CubeHom.eval (σ ≫ ρ)
          (CubeHom.eval τ (FreeDeMorgan.var (Fin.last n).castSucc)ᶜ) = ⊤ := by
        rwa [eval_comp_assoc]
      unfold piAlignTubeLR
      rw [PartialHetTube.or_left _ _ _ _ _ _ hL1', PartialHetTube.or_left _ _ _ _ _ _ hL1]
      refine HEq.trans (B.toDepPresheaf.castObj_heq _ _)
        (HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_))
      exact (piEl_app_heq rfl (by dsimp only; simp only [Category.assoc]) HEq.rfl
        (HEq.trans (A.toDepPresheaf.castObj_heq _ _)
          (HEq.trans hrefl_arg (A.toDepPresheaf.castObj_heq _ _).symm))).symm
    · have hR1 : CubeHom.eval σ
          (CubeHom.eval (ρ ≫ τ) (FreeDeMorgan.var (Fin.last n).castSucc)) = ⊤ :=
        ((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left hL1
      have hR1' : CubeHom.eval (σ ≫ ρ)
          (CubeHom.eval τ (FreeDeMorgan.var (Fin.last n).castSucc)) = ⊤ := by
        rwa [eval_comp_assoc]
      unfold piAlignTubeLR
      rw [PartialHetTube.or_right _ _ _ _ _ _ hR1', PartialHetTube.or_right _ _ _ _ _ _ hR1]
      refine HEq.trans (B.toDepPresheaf.castObj_heq _ _)
        (HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_))
      exact (piEl_app_heq rfl (by dsimp only; simp only [Category.assoc]) HEq.rfl
        (HEq.trans (A.toDepPresheaf.castObj_heq _ _)
          (HEq.trans hrefl_arg (A.toDepPresheaf.castObj_heq _ _).symm))).symm
  · have hUD : CubeHom.eval σ
        (CubeHom.eval (ρ ≫ τ) (FreeDeMorgan.var (Fin.last (n + 1)))ᶜ ⊔
          CubeHom.eval (ρ ≫ τ) (FreeDeMorgan.var (Fin.last (n + 1)))) = ⊤ :=
      ((FreeDeMorgan.sup_eq_top_iff _ _).mp
        (by rw [← CubeHom.eval_sup, ← hφ']; exact h)).resolve_left hLR
    have hUD' : CubeHom.eval (σ ≫ ρ)
        (CubeHom.eval τ (FreeDeMorgan.var (Fin.last (n + 1)))ᶜ ⊔
          CubeHom.eval τ (FreeDeMorgan.var (Fin.last (n + 1)))) = ⊤ := by
      rwa [CubeHom.eval_sup, eval_comp_assoc, eval_comp_assoc, ← CubeHom.eval_sup]
    rw [piAlignTube_right _ _ _ _ _ _ _ _ hUD', piAlignTube_right _ _ _ _ _ _ _ _ hUD]
    by_cases hU1 : CubeHom.eval σ
        (CubeHom.eval (ρ ≫ τ) (FreeDeMorgan.var (Fin.last (n + 1)))ᶜ) = ⊤
    · have hU1' : CubeHom.eval (σ ≫ ρ)
          (CubeHom.eval τ (FreeDeMorgan.var (Fin.last (n + 1)))ᶜ) = ⊤ := by
        rwa [eval_comp_assoc]
      unfold piAlignTubeUD
      rw [PartialHetTube.or_left _ _ _ _ _ _ hU1', PartialHetTube.or_left _ _ _ _ _ _ hU1]
      refine HEq.trans (B.toDepPresheaf.castObj_heq _ _)
        (HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_))
      exact (piEl_app_heq rfl (by dsimp only; simp only [Category.assoc]) HEq.rfl
        (HEq.trans (A.toDepPresheaf.castObj_heq _ _)
          (HEq.trans hrefl_arg (A.toDepPresheaf.castObj_heq _ _).symm))).symm
    · have hD1 : CubeHom.eval σ
          (CubeHom.eval (ρ ≫ τ) (FreeDeMorgan.var (Fin.last (n + 1)))) = ⊤ :=
        ((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left hU1
      have hD1' : CubeHom.eval (σ ≫ ρ)
          (CubeHom.eval τ (FreeDeMorgan.var (Fin.last (n + 1)))) = ⊤ := by
        rwa [eval_comp_assoc]
      unfold piAlignTubeUD
      rw [PartialHetTube.or_right _ _ _ _ _ _ hD1', PartialHetTube.or_right _ _ _ _ _ _ hD1]
      refine HEq.trans (B.toDepPresheaf.castObj_heq _ _)
        (HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_))
      exact (piEl_app_heq rfl (by dsimp only; simp only [Category.assoc]) HEq.rfl
        (HEq.trans (A.toDepPresheaf.castObj_heq _ _)
          (HEq.trans hrefl_arg (A.toDepPresheaf.castObj_heq _ _).symm))).symm

/-- **Theorem 4.13** (`SqPFill-Pi`, `paper.md` line 562):
Given a Kan square of types `A` and a dependent Kan family `B` over `A` satisfying `SqPFillFamily`,
the square of dependent function types `piDep A B` satisfies `SqPFill`. (The domain `SqPFill A`
hypothesis from the paper is unused in the proof and omitted for maximal generality.) -/
def sqPFill_pi {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ.timesI2)
    (B : KanType.{max u v, w} A.toDepPresheaf.ext)
    (hB : SqPFillFamily A.toDepPresheaf B.toDepPresheaf) :
    SqPFill (piDep A.toDepPresheaf B.toDepPresheaf) where
  fill {n γ} sq :=
    let val : PiEl A.toDepPresheaf B.toDepPresheaf (CubicalSet.sqCtx γ) :=
      { app := fun τ a ↦ piFillApp A B hB sq τ a
        natural := fun ρ τ a ↦ subst_piFillApp A B hB ρ sq τ a }
    let mkFace (f : CubeCat.mk (n + 1) ⟶ CubeCat.mk (n + 2))
        (fe : PiEl A.toDepPresheaf B.toDepPresheaf (CubicalSet.restrict f (CubicalSet.sqCtx γ)))
        (heval : ∀ {k : ℕ} (ρ : CubeCat.mk k ⟶ CubeCat.mk (n + 1))
          (a : A.obj (CubicalSet.restrict (ρ ≫ f) (CubicalSet.sqCtx γ))),
          piFillApp A B hB sq (ρ ≫ f) a ≍
            fe.app ρ (A.toDepPresheaf.castObj (CubicalSet.restrict_comp ρ f _) a)) :
        (piDep A.toDepPresheaf B.toDepPresheaf).subst f val = fe :=
      eq_of_heq (piEl_heq_of_app rfl (fun {k} ρ a₁ a₂ ha ↦ by
        refine HEq.trans (piEl_subst_app_heq ρ f val a₁) ?_
        refine HEq.trans (heval ρ _) ?_
        exact piEl_app_heq rfl rfl HEq.rfl
          (HEq.trans (A.toDepPresheaf.castObj_heq _ _)
            (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ha))))
    have hcomp_face : ∀ {k : ℕ} (τ : CubeCat.mk k ⟶ CubeCat.mk (n + 2))
        (a : A.obj (CubicalSet.restrict τ (CubicalSet.sqCtx γ)))
        (h : CubeHom.eval (𝟙 (CubeCat.mk k)) (CubeHom.eval τ (CubeHom.sqBoundary n)) = ⊤),
        piFillApp A B hB sq τ a ≍ (piAlignTube A B.toDepPresheaf sq τ a).app (𝟙 _) ⊤ h := by
      intro k τ a h
      unfold piFillApp
      refine HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_
      refine HEq.trans (B.subst_id _).symm ?_
      exact B.subst_comp_of_holds (𝟙 _) _ _ (piAlignTube A B.toDepPresheaf sq τ a)
        (piFillBase A B hB sq τ a) (piFillBase_agree A B hB sq τ a) h
    have hrefl_top : ∀ {k : ℕ} (τ : CubeCat.mk k ⟶ CubeCat.mk (n + 2))
        (a : A.obj (CubicalSet.restrict τ (CubicalSet.sqCtx γ))),
        A.subst (CubeHom.snoc (𝟙 (CubeCat.mk k)) ⊤) (A.transportRefl a).val ≍ a := fun {k} τ a ↦
      HEq.trans (A.subst_heq (CubeHom.inst1_eq_snoc k).symm rfl HEq.rfl) (A.transportRefl a).at1
    { val := val
      atL := mkFace (CubeHom.faceL n) sq.l (fun {k} ρ a ↦ by
        have hL : CubeHom.eval (𝟙 (CubeCat.mk k))
            (CubeHom.eval (ρ ≫ CubeHom.faceL n) (FreeDeMorgan.var (Fin.last n).castSucc)ᶜ) = ⊤ := by
          rw [CubeHom.eval_id, CubeHom.eval_comp, CubeHom.eval_compl, CubeHom.faceL_eval_penult,
            DeMorganAlgebra.compl_bot, CubeHom.eval_top]
        have hLR : CubeHom.eval (𝟙 (CubeCat.mk k))
            (CubeHom.eval (ρ ≫ CubeHom.faceL n) (FreeDeMorgan.var (Fin.last n).castSucc)ᶜ ⊔
              CubeHom.eval (ρ ≫ CubeHom.faceL n) (FreeDeMorgan.var (Fin.last n).castSucc)) = ⊤ := by
          rw [CubeHom.eval_sup, hL, top_sup_eq]
        have hB' : CubeHom.eval (𝟙 (CubeCat.mk k))
            (CubeHom.eval (ρ ≫ CubeHom.faceL n) (CubeHom.sqBoundary n)) = ⊤ := by
          rw [eval_sqBoundary_eq, CubeHom.eval_sup, hLR, top_sup_eq]
        refine HEq.trans (hcomp_face (ρ ≫ CubeHom.faceL n) a hB') ?_
        rw [piAlignTube_left _ _ _ _ _ _ _ hB' hLR]
        unfold piAlignTubeLR
        rw [PartialHetTube.or_left _ _ _ _ _ hLR hL]
        refine HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_
        have hcoord : CubeHom.snoc (𝟙 (CubeCat.mk k) ≫ (ρ ≫ CubeHom.faceL n) ≫ CubeHom.weaken2 n)
            ((𝟙 (CubeCat.mk k) ≫ ρ ≫ CubeHom.faceL n).toFun (Fin.last (n + 1))) = ρ := by
          rw [Category.id_comp, Category.assoc, CubeHom.faceL_comp_weaken2, ← CubeHom.eval_var,
            CubeHom.eval_comp, CubeHom.eval_id, CubeHom.eval_comp, CubeHom.faceL_eval_last,
            CubeHom.eval_var, ← CubeHom.eq_snoc_weaken ρ]
        exact piEl_app_heq rfl hcoord HEq.rfl
          (HEq.trans (A.toDepPresheaf.castObj_heq _ _)
            (HEq.trans (hrefl_top _ a) (A.toDepPresheaf.castObj_heq _ _).symm)))
      atR := mkFace (CubeHom.faceR n) sq.r (fun {k} ρ a ↦ by
        have hR : CubeHom.eval (𝟙 (CubeCat.mk k))
            (CubeHom.eval (ρ ≫ CubeHom.faceR n) (FreeDeMorgan.var (Fin.last n).castSucc)) = ⊤ := by
          rw [CubeHom.eval_id, CubeHom.eval_comp, CubeHom.faceR_eval_penult, CubeHom.eval_top]
        have hLR : CubeHom.eval (𝟙 (CubeCat.mk k))
            (CubeHom.eval (ρ ≫ CubeHom.faceR n) (FreeDeMorgan.var (Fin.last n).castSucc)ᶜ ⊔
              CubeHom.eval (ρ ≫ CubeHom.faceR n) (FreeDeMorgan.var (Fin.last n).castSucc)) = ⊤ := by
          rw [CubeHom.eval_sup, hR, sup_top_eq]
        have hB' : CubeHom.eval (𝟙 (CubeCat.mk k))
            (CubeHom.eval (ρ ≫ CubeHom.faceR n) (CubeHom.sqBoundary n)) = ⊤ := by
          rw [eval_sqBoundary_eq, CubeHom.eval_sup, hLR, top_sup_eq]
        refine HEq.trans (hcomp_face (ρ ≫ CubeHom.faceR n) a hB') ?_
        rw [piAlignTube_left _ _ _ _ _ _ _ hB' hLR]
        unfold piAlignTubeLR
        rw [PartialHetTube.or_right _ _ _ _ _ hLR hR]
        refine HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_
        have hcoord : CubeHom.snoc (𝟙 (CubeCat.mk k) ≫ (ρ ≫ CubeHom.faceR n) ≫ CubeHom.weaken2 n)
            ((𝟙 (CubeCat.mk k) ≫ ρ ≫ CubeHom.faceR n).toFun (Fin.last (n + 1))) = ρ := by
          rw [Category.id_comp, Category.assoc, CubeHom.faceR_comp_weaken2, ← CubeHom.eval_var,
            CubeHom.eval_comp, CubeHom.eval_id, CubeHom.eval_comp, CubeHom.faceR_eval_last,
            CubeHom.eval_var, ← CubeHom.eq_snoc_weaken ρ]
        exact piEl_app_heq rfl hcoord HEq.rfl
          (HEq.trans (A.toDepPresheaf.castObj_heq _ _)
            (HEq.trans (hrefl_top _ a) (A.toDepPresheaf.castObj_heq _ _).symm)))
      atU := mkFace (CubeHom.faceU n) sq.u (fun {k} ρ a ↦ by
        have hU : CubeHom.eval (𝟙 (CubeCat.mk k))
            (CubeHom.eval (ρ ≫ CubeHom.faceU n) (FreeDeMorgan.var (Fin.last (n + 1)))ᶜ) = ⊤ := by
          rw [CubeHom.eval_id, CubeHom.eval_comp, CubeHom.eval_compl, CubeHom.faceU_eval_last,
            DeMorganAlgebra.compl_bot, CubeHom.eval_top]
        have hUD : CubeHom.eval (𝟙 (CubeCat.mk k))
            (CubeHom.eval (ρ ≫ CubeHom.faceU n) (FreeDeMorgan.var (Fin.last (n + 1)))ᶜ ⊔
              CubeHom.eval (ρ ≫ CubeHom.faceU n) (FreeDeMorgan.var (Fin.last (n + 1)))) = ⊤ := by
          rw [CubeHom.eval_sup, hU, top_sup_eq]
        have hB' : CubeHom.eval (𝟙 (CubeCat.mk k))
            (CubeHom.eval (ρ ≫ CubeHom.faceU n) (CubeHom.sqBoundary n)) = ⊤ := by
          rw [eval_sqBoundary_eq, CubeHom.eval_sup, hUD, sup_top_eq]
        refine HEq.trans (hcomp_face (ρ ≫ CubeHom.faceU n) a hB') ?_
        rw [piAlignTube_right _ _ _ _ _ _ _ hB' hUD]
        unfold piAlignTubeUD
        rw [PartialHetTube.or_left _ _ _ _ _ hUD hU]
        refine HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_
        have hcoord : CubeHom.snoc (𝟙 (CubeCat.mk k) ≫ (ρ ≫ CubeHom.faceU n) ≫ CubeHom.weaken2 n)
            ((𝟙 (CubeCat.mk k) ≫ ρ ≫ CubeHom.faceU n).toFun (Fin.last n).castSucc) = ρ := by
          rw [Category.id_comp, Category.assoc, CubeHom.faceU_comp_weaken2, ← CubeHom.eval_var,
            CubeHom.eval_comp, CubeHom.eval_id, CubeHom.eval_comp, CubeHom.faceU_eval_penult,
            CubeHom.eval_var, ← CubeHom.eq_snoc_weaken ρ]
        exact piEl_app_heq rfl hcoord HEq.rfl
          (HEq.trans (A.toDepPresheaf.castObj_heq _ _)
            (HEq.trans (hrefl_top _ a) (A.toDepPresheaf.castObj_heq _ _).symm)))
      atD := mkFace (CubeHom.faceD n) sq.d (fun {k} ρ a ↦ by
        have hD : CubeHom.eval (𝟙 (CubeCat.mk k))
            (CubeHom.eval (ρ ≫ CubeHom.faceD n) (FreeDeMorgan.var (Fin.last (n + 1)))) = ⊤ := by
          rw [CubeHom.eval_id, CubeHom.eval_comp, CubeHom.faceD_eval_last, CubeHom.eval_top]
        have hUD : CubeHom.eval (𝟙 (CubeCat.mk k))
            (CubeHom.eval (ρ ≫ CubeHom.faceD n) (FreeDeMorgan.var (Fin.last (n + 1)))ᶜ ⊔
              CubeHom.eval (ρ ≫ CubeHom.faceD n) (FreeDeMorgan.var (Fin.last (n + 1)))) = ⊤ := by
          rw [CubeHom.eval_sup, hD, sup_top_eq]
        have hB' : CubeHom.eval (𝟙 (CubeCat.mk k))
            (CubeHom.eval (ρ ≫ CubeHom.faceD n) (CubeHom.sqBoundary n)) = ⊤ := by
          rw [eval_sqBoundary_eq, CubeHom.eval_sup, hUD, sup_top_eq]
        refine HEq.trans (hcomp_face (ρ ≫ CubeHom.faceD n) a hB') ?_
        rw [piAlignTube_right _ _ _ _ _ _ _ hB' hUD]
        unfold piAlignTubeUD
        rw [PartialHetTube.or_right _ _ _ _ _ hUD hD]
        refine HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_
        have hcoord : CubeHom.snoc (𝟙 (CubeCat.mk k) ≫ (ρ ≫ CubeHom.faceD n) ≫ CubeHom.weaken2 n)
            ((𝟙 (CubeCat.mk k) ≫ ρ ≫ CubeHom.faceD n).toFun (Fin.last n).castSucc) = ρ := by
          rw [Category.id_comp, Category.assoc, CubeHom.faceD_comp_weaken2, ← CubeHom.eval_var,
            CubeHom.eval_comp, CubeHom.eval_id, CubeHom.eval_comp, CubeHom.faceD_eval_penult,
            CubeHom.eval_var, ← CubeHom.eq_snoc_weaken ρ]
        exact piEl_app_heq rfl hcoord HEq.rfl
          (HEq.trans (A.toDepPresheaf.castObj_heq _ _)
            (HEq.trans (hrefl_top _ a) (A.toDepPresheaf.castObj_heq _ _).symm))) }
  natural {m n} σ {γ} sq := by
    let sq' := (sq.subst σ).castCtx (CubicalSet.map_lift2_sqCtx σ γ)
    refine piEl_heq_of_app (CubicalSet.map_lift2_sqCtx σ γ) (fun {k} τ a₁ a₂ ha ↦ ?_)
    refine HEq.trans (piEl_subst_app_heq τ (CubeHom.lift2 σ) _ a₁) ?_
    let a₁' := A.toDepPresheaf.castObj (CubicalSet.restrict_comp τ (CubeHom.lift2 σ) _).symm a₁
    have ha' : a₁' ≍ a₂ := HEq.trans (A.toDepPresheaf.castObj_heq _ _) ha
    have hctx : CubicalSet.restrict (τ ≫ CubeHom.lift2 σ) (CubicalSet.sqCtx γ) =
        CubicalSet.restrict τ (CubicalSet.sqCtx (CubicalSet.restrict σ γ)) := by
      rw [CubicalSet.restrict_comp, CubicalSet.map_lift2_sqCtx]
    have hL : reflLine A (τ ≫ CubeHom.lift2 σ) γ a₁' =
        reflLine A τ (CubicalSet.restrict σ γ) a₂ := by
      unfold reflLine
      refine Sigma.ext (by dsimp only; rw [hctx]) ?_
      have hcongr : ∀ {δ₁ δ₂ : Γ.timesI2.obj (op ⟨k⟩)} (hδ : δ₁ = δ₂)
          {x₁ : A.obj δ₁} {x₂ : A.obj δ₂} (hx : x₁ ≍ x₂),
          (A.transportRefl x₁).val ≍ (A.transportRefl x₂).val := by
        rintro _ _ rfl _ _ hx; cases hx; exact HEq.rfl
      exact hcongr hctx ha'
    have hφ : CubeHom.eval (τ ≫ CubeHom.lift2 σ) (CubeHom.sqBoundary n) =
        CubeHom.eval τ (CubeHom.sqBoundary m) := by
      rw [CubeHom.eval_comp, CubeHom.lift2_eval_sqBoundary]
    have hpen : (τ ≫ CubeHom.lift2 σ).toFun (Fin.last n).castSucc =
        τ.toFun (Fin.last m).castSucc := by
      rw [← CubeHom.eval_var, CubeHom.eval_comp, CubeHom.lift2_eval_penult, CubeHom.eval_var]
    have hlst : (τ ≫ CubeHom.lift2 σ).toFun (Fin.last (n + 1)) =
        τ.toFun (Fin.last (m + 1)) := by
      rw [← CubeHom.eval_var, CubeHom.eval_comp, CubeHom.lift2_eval_last, CubeHom.eval_var]
    have hbase : piFillBase A B hB sq (τ ≫ CubeHom.lift2 σ) a₁' ≍
        piFillBase A B hB sq' τ a₂ := by
      unfold piFillBase
      dsimp only
      have hτ0 : (τ ≫ CubeHom.lift2 σ) ≫ CubeHom.weaken2 n = (τ ≫ CubeHom.weaken2 m) ≫ σ := by
        rw [Category.assoc, CubeHom.lift2_comp_weaken2, ← Category.assoc]
      have hγ' : CubicalSet.restrict ((τ ≫ CubeHom.lift2 σ) ≫ CubeHom.weaken2 n) γ =
          CubicalSet.restrict (τ ≫ CubeHom.weaken2 m) (CubicalSet.restrict σ γ) := by
        rw [hτ0, CubicalSet.restrict_comp]
      have hs : spread A _ ((τ ≫ CubeHom.lift2 σ).toFun (Fin.last n).castSucc)
          ((τ ≫ CubeHom.lift2 σ).toFun (Fin.last (n + 1)))
          (A.toDepPresheaf.castObj (restrict_tau_eq_inst2 (τ ≫ CubeHom.lift2 σ) γ) a₁') ≍
          spread A _ (τ.toFun (Fin.last m).castSucc) (τ.toFun (Fin.last (m + 1)))
          (A.toDepPresheaf.castObj (restrict_tau_eq_inst2 τ (CubicalSet.restrict σ γ)) a₂) := by
        have hcongr : ∀ {g₁ g₂ : Γ.obj (op ⟨k⟩)} (hg : g₁ = g₂)
            {r₁ r₂ t₁ t₂ : FreeDeMorgan k} (hr : r₁ = r₂) (ht : t₁ = t₂)
            {x₁ : A.obj (CubicalSet.restrict (CubeHom.inst2 r₁ t₁) (CubicalSet.sqCtx g₁))}
            {x₂ : A.obj (CubicalSet.restrict (CubeHom.inst2 r₂ t₂) (CubicalSet.sqCtx g₂))}
            (hx : x₁ ≍ x₂),
            spread A g₁ r₁ t₁ x₁ ≍ spread A g₂ r₂ t₂ x₂ := by
          rintro _ _ rfl _ _ _ _ rfl rfl _ _ hx; cases hx; exact HEq.rfl
        exact hcongr hγ' hpen hlst
          (HEq.trans (A.toDepPresheaf.castObj_heq _ _)
            (HEq.trans ha' (A.toDepPresheaf.castObj_heq _ _).symm))
      have hsq'' : (sq.subst ((τ ≫ CubeHom.lift2 σ) ≫ CubeHom.weaken2 n)).castCtx
          (CubicalSet.map_lift2_sqCtx _ γ) ≍
          (sq'.subst (τ ≫ CubeHom.weaken2 m)).castCtx
            (CubicalSet.map_lift2_sqCtx _ (CubicalSet.restrict σ γ)) :=
        (hollowSquare_subst_comp_sqCtx (τ ≫ CubeHom.weaken2 m) σ
          ((τ ≫ CubeHom.lift2 σ) ≫ CubeHom.weaken2 n) hτ0.symm sq).symm
      have hpa : ∀ {g₁ g₂ : Γ.obj (op ⟨k⟩)} (hg : g₁ = g₂)
          {q₁ : HollowSquare (piDep A.toDepPresheaf B.toDepPresheaf) (CubicalSet.sqCtx g₁)}
          {q₂ : HollowSquare (piDep A.toDepPresheaf B.toDepPresheaf) (CubicalSet.sqCtx g₂)}
          (hq : q₁ ≍ q₂)
          {t₁ : A.obj (CubicalSet.sqCtx g₁)} {t₂ : A.obj (CubicalSet.sqCtx g₂)} (ht : t₁ ≍ t₂),
          piAppliedSq q₁ t₁ ≍ piAppliedSq q₂ t₂ := by
        rintro _ _ rfl _ _ hq _ _ ht; cases hq; cases ht; exact HEq.rfl
      refine HEq.trans (B.toDepPresheaf.castObj_heq _ _)
        (HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_))
      exact (B.subst_heq (by rw [hpen, hlst]) (Sigma.ext (by dsimp only; rw [hγ']) hs)
        (hB.fill_heq hγ' hs (hpa hγ' hsq'' hs))).symm
    unfold piFillApp
    dsimp only
    refine HEq.trans (B.toDepPresheaf.castObj_heq _ _)
      (HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_))
    refine HEq.symm (B.comp_heq hL hφ ?_ hbase
      (piFillBase_agree A B hB sq (τ ≫ CubeHom.lift2 σ) a₁')
      (piFillBase_agree A B hB sq' τ a₂))
    have hty : PartialHetTube B.toDepPresheaf (reflLine A (τ ≫ CubeHom.lift2 σ) γ a₁')
        (CubeHom.eval (τ ≫ CubeHom.lift2 σ) (CubeHom.sqBoundary n)) =
        PartialHetTube B.toDepPresheaf (reflLine A τ (CubicalSet.restrict σ γ) a₂)
          (CubeHom.eval τ (CubeHom.sqBoundary m)) := by
      rw [hL, hφ]
    apply heq_of_eqRec_eq hty
    apply PartialHetTube.ext
    funext l ρ r h
    apply eq_of_heq
    have hrec : ∀ {δ₁ δ₂ : A.toDepPresheaf.ext.obj (op ⟨k + 1⟩)} {ψ₁ ψ₂ : FreeDeMorgan k}
        (h1 : δ₁ = δ₂) (h2 : ψ₁ = ψ₂) (v : PartialHetTube B.toDepPresheaf δ₁ ψ₁)
        (hp : CubeHom.eval ρ ψ₂ = ⊤),
        ((by rw [h1, h2] : PartialHetTube B.toDepPresheaf δ₁ ψ₁ =
          PartialHetTube B.toDepPresheaf δ₂ ψ₂) ▸ v).app ρ r hp ≍ v.app ρ r (by rwa [h2]) := by
      rintro _ _ _ _ rfl rfl _ _; exact HEq.rfl
    refine HEq.trans (hrec hL hφ _ h) ?_
    have harg_eq : A.subst (CubeHom.snoc ρ r) (A.transportRefl a₁').val ≍
        A.subst (CubeHom.snoc ρ r) (A.transportRefl a₂).val := by
      have hcongr : ∀ {δ₁ δ₂ : Γ.timesI2.obj (op ⟨k⟩)} (hδ : δ₁ = δ₂)
          {x₁ : A.obj δ₁} {x₂ : A.obj δ₂} (hx : x₁ ≍ x₂),
          (A.transportRefl x₁).val ≍ (A.transportRefl x₂).val := by
        rintro _ _ rfl _ _ hx; cases hx; exact HEq.rfl
      exact A.subst_heq rfl (by rw [hctx]) (hcongr hctx ha')
    have hface_nat : ∀ (fn : CubeCat.mk (n + 1) ⟶ CubeCat.mk (n + 2))
        (fm : CubeCat.mk (m + 1) ⟶ CubeCat.mk (m + 2))
        (hfl : fm ≫ CubeHom.lift2 σ = CubeHom.lift σ ≫ fn)
        (fe : PiEl A.toDepPresheaf B.toDepPresheaf (CubicalSet.restrict fn (CubicalSet.sqCtx γ)))
        (fe' : PiEl A.toDepPresheaf B.toDepPresheaf
          (CubicalSet.restrict fm (CubicalSet.sqCtx (CubicalSet.restrict σ γ))))
        (hfe : (piDep A.toDepPresheaf B.toDepPresheaf).subst (CubeHom.lift σ) fe ≍ fe')
        (ν₁ : CubeCat.mk l ⟶ CubeCat.mk (n + 1)) (ν₂ : CubeCat.mk l ⟶ CubeCat.mk (m + 1))
        (hν : ν₁ = ν₂ ≫ CubeHom.lift σ)
        (x₁ : A.obj (CubicalSet.restrict ν₁ (CubicalSet.restrict fn (CubicalSet.sqCtx γ))))
        (x₂ : A.obj (CubicalSet.restrict ν₂
          (CubicalSet.restrict fm (CubicalSet.sqCtx (CubicalSet.restrict σ γ)))))
        (hx : x₁ ≍ x₂),
        fe.app ν₁ x₁ ≍ fe'.app ν₂ x₂ := by
      intro fn fm hfl fe fe' hfe ν₁ ν₂ hν x₁ x₂ hx
      subst hν
      have hγf : CubicalSet.restrict (CubeHom.lift σ)
          (CubicalSet.restrict fn (CubicalSet.sqCtx γ)) =
          CubicalSet.restrict fm (CubicalSet.sqCtx (CubicalSet.restrict σ γ)) := by
        rw [← CubicalSet.restrict_comp, ← hfl, CubicalSet.restrict_comp, CubicalSet.map_lift2_sqCtx]
      have h1 := piEl_subst_app_heq ν₂ (CubeHom.lift σ) fe
        (A.toDepPresheaf.castObj (by rw [hγf]) x₂)
      refine HEq.trans (HEq.trans (piEl_app_heq rfl rfl HEq.rfl
        (HEq.trans hx (HEq.trans (A.toDepPresheaf.castObj_heq _ _).symm
          (A.toDepPresheaf.castObj_heq _ _).symm))) h1.symm) ?_
      exact piEl_app_heq hγf rfl hfe (A.toDepPresheaf.castObj_heq _ _)
    have hφ' : CubeHom.eval ρ (CubeHom.eval τ (CubeHom.sqBoundary m)) =
        CubeHom.eval ρ
          ((CubeHom.eval τ (FreeDeMorgan.var (Fin.last m).castSucc)ᶜ ⊔
            CubeHom.eval τ (FreeDeMorgan.var (Fin.last m).castSucc)) ⊔
          (CubeHom.eval τ (FreeDeMorgan.var (Fin.last (m + 1)))ᶜ ⊔
            CubeHom.eval τ (FreeDeMorgan.var (Fin.last (m + 1))))) := by
      rw [eval_sqBoundary_eq]
    by_cases hLR : CubeHom.eval ρ
        (CubeHom.eval τ (FreeDeMorgan.var (Fin.last m).castSucc)ᶜ ⊔
          CubeHom.eval τ (FreeDeMorgan.var (Fin.last m).castSucc)) = ⊤
    · have hLR' : CubeHom.eval ρ
          (CubeHom.eval (τ ≫ CubeHom.lift2 σ) (FreeDeMorgan.var (Fin.last n).castSucc)ᶜ ⊔
            CubeHom.eval (τ ≫ CubeHom.lift2 σ) (FreeDeMorgan.var (Fin.last n).castSucc)) = ⊤ := by
        rwa [CubeHom.eval_comp, CubeHom.eval_comp, CubeHom.eval_compl, CubeHom.lift2_eval_penult]
      rw [piAlignTube_left _ _ _ _ _ _ _ _ hLR', piAlignTube_left _ _ _ _ _ _ _ _ hLR]
      by_cases hL1 : CubeHom.eval ρ (CubeHom.eval τ (FreeDeMorgan.var (Fin.last m).castSucc)ᶜ) = ⊤
      · have hL1' : CubeHom.eval ρ
            (CubeHom.eval (τ ≫ CubeHom.lift2 σ) (FreeDeMorgan.var (Fin.last n).castSucc)ᶜ) = ⊤ := by
          rwa [CubeHom.eval_comp, CubeHom.eval_compl, CubeHom.lift2_eval_penult]
        unfold piAlignTubeLR
        rw [PartialHetTube.or_left _ _ _ _ _ _ hL1', PartialHetTube.or_left _ _ _ _ _ _ hL1]
        refine HEq.trans (B.toDepPresheaf.castObj_heq _ _)
          (HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_))
        exact (hface_nat (CubeHom.faceL n) (CubeHom.faceL m) (CubeHom.faceL_comp_lift2 σ) sq.l sq'.l
          (HEq.trans (sq.subst_l_heq σ).symm (HollowSquare.castCtx_l_heq _ _).symm) _ _
          (by
            dsimp only
            rw [CubeHom.snoc_comp_lift, CubeHom.comp_toFun, hlst, ← CubeHom.comp_toFun]
            simp only [Category.assoc, CubeHom.lift2_comp_weaken2]) _ _
          (HEq.trans (A.toDepPresheaf.castObj_heq _ _)
            (HEq.trans harg_eq (A.toDepPresheaf.castObj_heq _ _).symm))).symm
      · have hR1 : CubeHom.eval ρ (CubeHom.eval τ (FreeDeMorgan.var (Fin.last m).castSucc)) = ⊤ :=
          ((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left hL1
        have hR1' : CubeHom.eval ρ
            (CubeHom.eval (τ ≫ CubeHom.lift2 σ) (FreeDeMorgan.var (Fin.last n).castSucc)) = ⊤ := by
          rwa [CubeHom.eval_comp, CubeHom.lift2_eval_penult]
        unfold piAlignTubeLR
        rw [PartialHetTube.or_right _ _ _ _ _ _ hR1', PartialHetTube.or_right _ _ _ _ _ _ hR1]
        refine HEq.trans (B.toDepPresheaf.castObj_heq _ _)
          (HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_))
        exact (hface_nat (CubeHom.faceR n) (CubeHom.faceR m) (CubeHom.faceR_comp_lift2 σ) sq.r sq'.r
          (HEq.trans (sq.subst_r_heq σ).symm (HollowSquare.castCtx_r_heq _ _).symm) _ _
          (by
            dsimp only
            rw [CubeHom.snoc_comp_lift, CubeHom.comp_toFun, hlst, ← CubeHom.comp_toFun]
            simp only [Category.assoc, CubeHom.lift2_comp_weaken2]) _ _
          (HEq.trans (A.toDepPresheaf.castObj_heq _ _)
            (HEq.trans harg_eq (A.toDepPresheaf.castObj_heq _ _).symm))).symm
    · have hUD : CubeHom.eval ρ
          (CubeHom.eval τ (FreeDeMorgan.var (Fin.last (m + 1)))ᶜ ⊔
            CubeHom.eval τ (FreeDeMorgan.var (Fin.last (m + 1)))) = ⊤ :=
        ((FreeDeMorgan.sup_eq_top_iff _ _).mp
        (by rw [← CubeHom.eval_sup, ← hφ']; exact h)).resolve_left hLR
      have hUD' : CubeHom.eval ρ
          (CubeHom.eval (τ ≫ CubeHom.lift2 σ) (FreeDeMorgan.var (Fin.last (n + 1)))ᶜ ⊔
            CubeHom.eval (τ ≫ CubeHom.lift2 σ) (FreeDeMorgan.var (Fin.last (n + 1)))) = ⊤ := by
        rwa [CubeHom.eval_comp, CubeHom.eval_comp, CubeHom.eval_compl, CubeHom.lift2_eval_last]
      rw [piAlignTube_right _ _ _ _ _ _ _ _ hUD', piAlignTube_right _ _ _ _ _ _ _ _ hUD]
      by_cases hU1 : CubeHom.eval ρ (CubeHom.eval τ (FreeDeMorgan.var (Fin.last (m + 1)))ᶜ) = ⊤
      · have hU1' : CubeHom.eval ρ
            (CubeHom.eval (τ ≫ CubeHom.lift2 σ) (FreeDeMorgan.var (Fin.last (n + 1)))ᶜ) = ⊤ := by
          rwa [CubeHom.eval_comp, CubeHom.eval_compl, CubeHom.lift2_eval_last]
        unfold piAlignTubeUD
        rw [PartialHetTube.or_left _ _ _ _ _ _ hU1', PartialHetTube.or_left _ _ _ _ _ _ hU1]
        refine HEq.trans (B.toDepPresheaf.castObj_heq _ _)
          (HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_))
        exact (hface_nat (CubeHom.faceU n) (CubeHom.faceU m) (CubeHom.faceU_comp_lift2 σ) sq.u sq'.u
          (HEq.trans (sq.subst_u_heq σ).symm (HollowSquare.castCtx_u_heq _ _).symm) _ _
          (by
            dsimp only
            rw [CubeHom.snoc_comp_lift, CubeHom.comp_toFun, hpen, ← CubeHom.comp_toFun]
            simp only [Category.assoc, CubeHom.lift2_comp_weaken2]) _ _
          (HEq.trans (A.toDepPresheaf.castObj_heq _ _)
            (HEq.trans harg_eq (A.toDepPresheaf.castObj_heq _ _).symm))).symm
      · have hD1 : CubeHom.eval ρ (CubeHom.eval τ (FreeDeMorgan.var (Fin.last (m + 1)))) = ⊤ :=
          ((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left hU1
        have hD1' : CubeHom.eval ρ
            (CubeHom.eval (τ ≫ CubeHom.lift2 σ) (FreeDeMorgan.var (Fin.last (n + 1)))) = ⊤ := by
          rwa [CubeHom.eval_comp, CubeHom.lift2_eval_last]
        unfold piAlignTubeUD
        rw [PartialHetTube.or_right _ _ _ _ _ _ hD1', PartialHetTube.or_right _ _ _ _ _ _ hD1]
        refine HEq.trans (B.toDepPresheaf.castObj_heq _ _)
          (HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_))
        exact (hface_nat (CubeHom.faceD n) (CubeHom.faceD m) (CubeHom.faceD_comp_lift2 σ) sq.d sq'.d
          (HEq.trans (sq.subst_d_heq σ).symm (HollowSquare.castCtx_d_heq _ _).symm) _ _
          (by
            dsimp only
            rw [CubeHom.snoc_comp_lift, CubeHom.comp_toFun, hpen, ← CubeHom.comp_toFun]
            simp only [Category.assoc, CubeHom.lift2_comp_weaken2]) _ _
          (HEq.trans (A.toDepPresheaf.castObj_heq _ _)
            (HEq.trans harg_eq (A.toDepPresheaf.castObj_heq _ _).symm))).symm

end Papers.arxiv_2511_21209
