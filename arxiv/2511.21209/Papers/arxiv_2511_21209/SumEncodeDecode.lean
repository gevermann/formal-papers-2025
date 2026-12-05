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
# Encode-Decode for Coproduct Paths Without Regularity: Section 4.3.3

This module formalizes the encode-decode characterization of paths in coproduct types `A ⊎ B`
without assuming regularity (`SumCover`, `sumReflCode`, `sumEncode`, `sumDecode`, and
`sumDecodeEncode` with cube naturality) from Section 4.3.3 of `arXiv:2511.21209`.

## Main definitions

* `Papers.arxiv_2511_21209.SumCover`: code family characterizing paths in `A ⊎ B`.
* `Papers.arxiv_2511_21209.sumReflCode`, `sumEncode`, `sumDecode`, `sumDecodeEncode`:
  encode-decode maps and homotopy defined via path induction `J` and `transportRefl`.

## Main results

* `Papers.arxiv_2511_21209.subst_sumEncode`, `subst_sumDecode`, `subst_sumDecodeEncode`:
  naturality of `sumEncode`, `sumDecode`, and `sumDecodeEncode` under cube substitutions.
-/

public section

namespace Papers.arxiv_2511_21209

open CategoryTheory Opposite KanType

universe u v w

/-! ### Private `HEq` Congruence Helpers -/

private theorem pair_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂) {x₁ y₁ : A.obj γ₁} {x₂ y₂ : A.obj γ₂}
    (hx : x₁ ≍ x₂) (hy : y₁ ≍ y₂) : (x₁, y₁) ≍ (x₂, y₂) := by
  subst hγ; cases hx; cases hy; exact HEq.rfl

private theorem pair_heq_proj {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂) {p₁ : A.obj γ₁ × A.obj γ₁}
    {p₂ : A.obj γ₂ × A.obj γ₂} (hp : p₁ ≍ p₂) : p₁.1 ≍ p₂.1 ∧ p₁.2 ≍ p₂.2 := by
  subst hγ; cases hp; exact ⟨HEq.rfl, HEq.rfl⟩

private theorem sum_inl_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {n : ℕ} {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂)
    {x₁ : A.obj γ₁} {x₂ : A.obj γ₂} (hx : x₁ ≍ x₂) :
    (Sum.inl x₁ : (sumDep A B).obj γ₁) ≍ (Sum.inl x₂ : (sumDep A B).obj γ₂) := by
  subst hγ; cases hx; exact HEq.rfl

private theorem sum_inl_heq_inj {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {n : ℕ} {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂)
    {x₁ : A.obj γ₁} {x₂ : A.obj γ₂}
    (hs : (Sum.inl x₁ : A.obj γ₁ ⊕ B.obj γ₁) ≍ (Sum.inl x₂ : A.obj γ₂ ⊕ B.obj γ₂)) :
    x₁ ≍ x₂ := by
  subst hγ; cases eq_of_heq hs; exact HEq.rfl

private theorem sum_inr_heq_inj {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {n : ℕ} {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂)
    {x₁ : B.obj γ₁} {x₂ : B.obj γ₂}
    (hs : (Sum.inr x₁ : A.obj γ₁ ⊕ B.obj γ₁) ≍ (Sum.inr x₂ : A.obj γ₂ ⊕ B.obj γ₂)) :
    x₁ ≍ x₂ := by
  subst hγ; cases eq_of_heq hs; exact HEq.rfl

private theorem ulift_path_down_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂) {x₁ y₁ : A.obj γ₁} {x₂ y₂ : A.obj γ₂}
    (hx : x₁ ≍ x₂) (hy : y₁ ≍ y₂)
    {q₁ : ULift.{w} (Path A x₁ y₁)} {q₂ : ULift.{w} (Path A x₂ y₂)} (hq : q₁ ≍ q₂) :
    q₁.down ≍ q₂.down := by
  subst hγ; cases hx; cases hy; cases hq; exact HEq.rfl

/-! ### Auxiliary Uniform Path Family Over Pairs -/

private abbrev coverPairCtx {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ) :
    CubicalSet.{max u v} where
  obj n := Σ γ : Γ.obj (op ⟨(unop n).dim⟩), A.obj γ × A.obj γ
  map f := TypeCat.ofHom fun p ↦
    ⟨CubicalSet.restrict f.unop p.1, (A.subst f.unop p.2.1, A.subst f.unop p.2.2)⟩
  map_id _ := TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun ⟨γ, a₀, a₁⟩ ↦
    Sigma.ext (CubicalSet.restrict_id γ)
      (pair_heq (CubicalSet.restrict_id γ) (A.subst_id a₀) (A.subst_id a₁))))
  map_comp f g := TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun ⟨γ, a₀, a₁⟩ ↦
    Sigma.ext (CubicalSet.restrict_comp g.unop f.unop γ)
      (pair_heq (CubicalSet.restrict_comp g.unop f.unop γ)
        (A.subst_comp g.unop f.unop a₀) (A.subst_comp g.unop f.unop a₁))))

private abbrev coverPairDep {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ) :
    DepPresheaf.{max u v, v} (coverPairCtx A) where
  obj p := A.obj p.1
  subst {_ _} σ {_} a := A.subst σ a
  subst_id {_} {_} a := A.subst_id a
  subst_comp {_ _ _} τ σ {_} a := A.subst_comp τ σ a

private abbrev coverPairKanBase {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) :
    KanType.{max u v, v} (coverPairCtx A.toDepPresheaf) where
  toDepPresheaf := coverPairDep A.toDepPresheaf
  hcomp p φ u a₀ hagree :=
    A.hcomp p.1 φ
      { app := fun σ r h ↦ u.app σ r h
        natural := fun τ σ r h ↦ u.natural τ σ r h } a₀ hagree
  hcomp_eq p φ u a₀ hagree hφ := A.hcomp_eq p.1 φ _ a₀ hagree hφ
  subst_hcomp τ p φ u a₀ hagree := by
    refine Eq.trans (A.subst_hcomp τ p.1 φ _ a₀ hagree) ?_
    refine eq_of_heq (A.hcomp_heq rfl rfl (heq_of_eq (PartialTube.ext ?_)) HEq.rfl _ _)
    funext m σ r h
    apply eq_of_heq
    exact HEq.trans (PartialTube.reindex_app_heq _ τ σ r h)
      (PartialTube.reindex_app_heq u τ σ r h).symm
  transp p φ hconst a₀ :=
    A.transp p.1 φ (LineConst.mk fun σ r h ↦ congrArg Sigma.fst (hconst.apply σ r h)) a₀
  transp_eq p φ hconst a₀ hφ := A.transp_eq p.1 φ _ a₀ hφ
  subst_transp τ p φ hconst a₀ := by
    refine HEq.trans (A.subst_transp τ p.1 φ _ a₀) ?_
    refine A.transp_heq rfl rfl _ _ ?_
    refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
    exact (DepPresheaf.castObj_heq (coverPairDep A.toDepPresheaf) _
      ((coverPairDep A.toDepPresheaf).subst τ a₀)).symm

private abbrev coverPairTm0 {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ) :
    DepPresheaf.Tm (coverPairDep A) where
  app p := p.2.1
  natural _ _ := rfl

private abbrev coverPairTm1 {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ) :
    DepPresheaf.Tm (coverPairDep A) where
  app p := p.2.2
  natural _ _ := rfl

private abbrev coverPathKan {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) :
    KanType.{max u v, v} (coverPairCtx A.toDepPresheaf) :=
  KanType.pathType (coverPairKanBase A)
    (coverPairTm0 A.toDepPresheaf) (coverPairTm1 A.toDepPresheaf)

/-! ### Section 4.3.3: Encode-Decode (`Cover`, `reflCode`, `encode`, `decode`, `decodeEncode`) -/

/-- Code family `SumCover` characterizing paths in `A ⊎ B` (Section 4.3.3, lines 478–481):
maps `(inl x, inl y)` to `Path A x y`, `(inr x, inr y)` to `Path B x y`, and mixed tags to
`PEmpty`. -/
@[expose]
def SumCover {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ) (B : DepPresheaf.{u, w} Γ)
    {n : ℕ} {γ : Γ.obj (op ⟨n⟩)} :
    (sumDep A B).obj γ → (sumDep A B).obj γ → Type (max v w)
  | Sum.inl x, Sum.inl y => ULift.{w} (Path A x y)
  | Sum.inr x, Sum.inr y => ULift.{v} (Path B x y)
  | Sum.inl _, Sum.inr _ => PEmpty
  | Sum.inr _, Sum.inl _ => PEmpty

/-- Cube substitution on `SumCover A B c c'`. -/
@[expose]
def sumCoverSubst {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n)
    {γ : Γ.obj (op ⟨n⟩)} {c c' : (sumDep A B).obj γ} :
    SumCover A B c c' → SumCover A B ((sumDep A B).subst σ c) ((sumDep A B).subst σ c') :=
  match c, c' with
  | Sum.inl _, Sum.inl _ => fun q ↦ ULift.up (q.down.subst σ)
  | Sum.inr _, Sum.inr _ => fun q ↦ ULift.up (q.down.subst σ)
  | Sum.inl _, Sum.inr _ => fun e ↦ e.elim
  | Sum.inr _, Sum.inl _ => fun e ↦ e.elim

private abbrev sumCtx1 {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ)
    (B : DepPresheaf.{u, w} Γ) : CubicalSet.{max u v w} :=
  (sumDep A B).ext

private abbrev sumSecondDep {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ)
    (B : DepPresheaf.{u, w} Γ) : DepPresheaf.{max u v w, max v w} (sumCtx1 A B) where
  obj p := (sumDep A B).obj p.1
  subst {_ _} σ {_} c := (sumDep A B).subst σ c
  subst_id {_} {_} c := (sumDep A B).subst_id c
  subst_comp {_ _ _} τ σ {_} c := (sumDep A B).subst_comp τ σ c

private abbrev sumCtx2 {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ)
    (B : DepPresheaf.{u, w} Γ) : CubicalSet.{max u v w} :=
  (sumSecondDep A B).ext

private theorem sumCover_heq_inl {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {n : ℕ} {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂)
    {x₁ y₁ : A.obj γ₁} {x₂ y₂ : A.obj γ₂} (hx : x₁ ≍ x₂) (hy : y₁ ≍ y₂)
    {p₁ : Path A x₁ y₁} {p₂ : Path A x₂ y₂} (hp : p₁.val ≍ p₂.val) :
    (ULift.up.{w} p₁) ≍ (ULift.up.{w} p₂) := by
  subst hγ; cases hx; cases hy
  have : p₁ = p₂ := Path.ext (eq_of_heq hp)
  rw [this]

private theorem sumCover_heq_inr {Γ : CubicalSet.{u}}
    {B : DepPresheaf.{u, w} Γ} {n : ℕ} {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂)
    {x₁ y₁ : B.obj γ₁} {x₂ y₂ : B.obj γ₂} (hx : x₁ ≍ x₂) (hy : y₁ ≍ y₂)
    {p₁ : Path B x₁ y₁} {p₂ : Path B x₂ y₂} (hp : p₁.val ≍ p₂.val) :
    (ULift.up.{v} p₁) ≍ (ULift.up.{v} p₂) := by
  subst hγ; cases hx; cases hy
  have : p₁ = p₂ := Path.ext (eq_of_heq hp)
  rw [this]

private theorem sumCover_up_heq_inl {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {n : ℕ} {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂)
    {x₁ y₁ : A.obj γ₁} {x₂ y₂ : A.obj γ₂} (hx : x₁ ≍ x₂) (hy : y₁ ≍ y₂)
    {p₁ : Path A x₁ y₁} {p₂ : Path A x₂ y₂} (hp : p₁ ≍ p₂) :
    (ULift.up.{w} p₁) ≍ (ULift.up.{w} p₂) := by
  subst hγ; cases hx; cases hy; cases hp; exact HEq.rfl

private theorem sumCover_up_heq_inr {Γ : CubicalSet.{u}}
    {B : DepPresheaf.{u, w} Γ} {n : ℕ} {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂)
    {x₁ y₁ : B.obj γ₁} {x₂ y₂ : B.obj γ₂} (hx : x₁ ≍ x₂) (hy : y₁ ≍ y₂)
    {p₁ : Path B x₁ y₁} {p₂ : Path B x₂ y₂} (hp : p₁ ≍ p₂) :
    (ULift.up.{v} p₁) ≍ (ULift.up.{v} p₂) := by
  subst hγ; cases hx; cases hy; cases hp; exact HEq.rfl

private abbrev sumCoverDep {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ)
    (B : DepPresheaf.{u, w} Γ) : DepPresheaf.{max u v w, max v w} (sumCtx2 A B) where
  obj p := SumCover A B p.1.2 p.2
  subst {_ _} σ {_} q := sumCoverSubst σ q
  subst_id {n} {p} q := by
    rcases p with ⟨⟨γ, c⟩, c'⟩
    cases c with
    | inl x =>
      cases c' with
      | inl y =>
        refine sumCover_heq_inl (CubicalSet.restrict_id γ) (A.subst_id x) (A.subst_id y) ?_
        refine HEq.trans (q.down.subst_val_heq (𝟙 (CubeCat.mk n))) ?_
        exact HEq.trans (A.subst_heq (CubeHom.lift_id n) rfl HEq.rfl) (A.subst_id q.down.val)
      | inr _ => exact q.elim
    | inr x =>
      cases c' with
      | inl _ => exact q.elim
      | inr y =>
        refine sumCover_heq_inr (CubicalSet.restrict_id γ) (B.subst_id x) (B.subst_id y) ?_
        refine HEq.trans (q.down.subst_val_heq (𝟙 (CubeCat.mk n))) ?_
        exact HEq.trans (B.subst_heq (CubeHom.lift_id n) rfl HEq.rfl) (B.subst_id q.down.val)
  subst_comp {k m n} τ σ {p} q := by
    rcases p with ⟨⟨γ, c⟩, c'⟩
    cases c with
    | inl x =>
      cases c' with
      | inl y =>
        refine sumCover_heq_inl (CubicalSet.restrict_comp τ σ γ)
          (A.subst_comp τ σ x) (A.subst_comp τ σ y) ?_
        refine HEq.trans (q.down.subst_val_heq (τ ≫ σ)) ?_
        refine HEq.symm (HEq.trans ((q.down.subst σ).subst_val_heq τ) ?_)
        refine HEq.trans (A.subst_heq rfl (by
          rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.lift_comp_weaken])
          (q.down.subst_val_heq σ)) ?_
        refine HEq.trans (A.subst_comp (CubeHom.lift τ) (CubeHom.lift σ) q.down.val).symm ?_
        exact A.subst_heq (CubeHom.lift_comp τ σ).symm rfl HEq.rfl
      | inr _ => exact q.elim
    | inr x =>
      cases c' with
      | inl _ => exact q.elim
      | inr y =>
        refine sumCover_heq_inr (CubicalSet.restrict_comp τ σ γ)
          (B.subst_comp τ σ x) (B.subst_comp τ σ y) ?_
        refine HEq.trans (q.down.subst_val_heq (τ ≫ σ)) ?_
        refine HEq.symm (HEq.trans ((q.down.subst σ).subst_val_heq τ) ?_)
        refine HEq.trans (B.subst_heq rfl (by
          rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.lift_comp_weaken])
          (q.down.subst_val_heq σ)) ?_
        refine HEq.trans (B.subst_comp (CubeHom.lift τ) (CubeHom.lift σ) q.down.val).symm ?_
        exact B.subst_heq (CubeHom.lift_comp τ σ).symm rfl HEq.rfl

private def pathToCoverPath {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} {x y : A.obj γ} (p : Path A x y) :
    Path (coverPairDep A) (γ := ⟨γ, (x, y)⟩) x y where
  val := p.val
  at0 := p.at0
  at1 := p.at1

private def coverPathToPath {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} {x y : A.obj γ}
    (p : Path (coverPairDep A) (γ := ⟨γ, (x, y)⟩) x y) : Path A x y where
  val := p.val
  at0 := p.at0
  at1 := p.at1

private theorem pathToCoverPath_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂) {x₁ y₁ : A.obj γ₁} {x₂ y₂ : A.obj γ₂}
    (hx : x₁ ≍ x₂) (hy : y₁ ≍ y₂) {p₁ : Path A x₁ y₁} {p₂ : Path A x₂ y₂}
    (hp : p₁ ≍ p₂) : pathToCoverPath p₁ ≍ pathToCoverPath p₂ := by
  subst hγ; cases hx; cases hy; cases hp; exact HEq.rfl

private theorem coverPathToPath_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂) {x₁ y₁ : A.obj γ₁} {x₂ y₂ : A.obj γ₂}
    (hx : x₁ ≍ x₂) (hy : y₁ ≍ y₂)
    {p₁ : Path (coverPairDep A) (γ := ⟨γ₁, (x₁, y₁)⟩) x₁ y₁}
    {p₂ : Path (coverPairDep A) (γ := ⟨γ₂, (x₂, y₂)⟩) x₂ y₂}
    (hp : p₁ ≍ p₂) : coverPathToPath p₁ ≍ coverPathToPath p₂ := by
  subst hγ; cases hx; cases hy; cases hp; exact HEq.rfl

private theorem coverPathToPath_subst {Γ : CubicalSet.{u}} {A : KanType.{u, v} Γ}
    {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) {γ : Γ.obj (op ⟨n⟩)} {x y : A.obj γ}
    (p : (coverPathKan A).obj ⟨γ, (x, y)⟩) :
    (coverPathToPath p).subst σ = coverPathToPath ((coverPathKan A).subst σ p) := by
  apply Path.ext
  apply eq_of_heq
  exact HEq.trans ((coverPathToPath p).subst_val_heq σ) (p.subst_val_heq σ).symm

private theorem pathToCoverPath_subst {Γ : CubicalSet.{u}} {A : KanType.{u, v} Γ}
    {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) {γ : Γ.obj (op ⟨n⟩)} {x y : A.obj γ}
    (p : Path A.toDepPresheaf x y) :
    (coverPathKan A).subst σ (pathToCoverPath p) = pathToCoverPath (p.subst σ) := by
  apply Path.ext
  apply eq_of_heq
  exact HEq.trans ((pathToCoverPath p).subst_val_heq σ) (p.subst_val_heq σ).symm

private def sumCoverToPairTubeL {Γ : CubicalSet.{u}} {A : KanType.{u, v} Γ}
    {B : KanType.{u, w} Γ} {n : ℕ} {γ : Γ.obj (op ⟨n⟩)} {x y : A.obj γ} {φ : FreeDeMorgan n}
    (u : PartialTube (sumCoverDep A.toDepPresheaf B.toDepPresheaf)
      ⟨⟨γ, Sum.inl x⟩, Sum.inl y⟩ φ) :
    PartialTube (coverPathKan A).toDepPresheaf ⟨γ, (x, y)⟩ φ where
  app σ r h := pathToCoverPath (u.app σ r h).down
  natural τ σ r h :=
    HEq.trans (heq_of_eq (pathToCoverPath_subst τ (u.app σ r h).down))
      (pathToCoverPath_heq (CubicalSet.restrict_comp τ σ γ).symm
        (A.subst_comp τ σ x).symm (A.subst_comp τ σ y).symm
        (ulift_path_down_heq (CubicalSet.restrict_comp τ σ γ).symm
          (A.subst_comp τ σ x).symm (A.subst_comp τ σ y).symm (u.natural τ σ r h)))

private def sumCoverToPairTubeR {Γ : CubicalSet.{u}} {A : KanType.{u, v} Γ}
    {B : KanType.{u, w} Γ} {n : ℕ} {γ : Γ.obj (op ⟨n⟩)} {x y : B.obj γ} {φ : FreeDeMorgan n}
    (u : PartialTube (sumCoverDep A.toDepPresheaf B.toDepPresheaf)
      ⟨⟨γ, Sum.inr x⟩, Sum.inr y⟩ φ) :
    PartialTube (coverPathKan B).toDepPresheaf ⟨γ, (x, y)⟩ φ where
  app σ r h := pathToCoverPath (u.app σ r h).down
  natural τ σ r h :=
    HEq.trans (heq_of_eq (pathToCoverPath_subst τ (u.app σ r h).down))
      (pathToCoverPath_heq (CubicalSet.restrict_comp τ σ γ).symm
        (B.subst_comp τ σ x).symm (B.subst_comp τ σ y).symm
        (ulift_path_down_heq (CubicalSet.restrict_comp τ σ γ).symm
          (B.subst_comp τ σ x).symm (B.subst_comp τ σ y).symm (u.natural τ σ r h)))

private theorem sumCoverLineConstL {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {n : ℕ} {γ : Γ.obj (op ⟨n + 1⟩)} {x y : A.obj γ}
    {φ : FreeDeMorgan n}
    (hconst : LineConst (sumCtx2 A B) ⟨⟨γ, Sum.inl x⟩, Sum.inl y⟩ φ) :
    LineConst (coverPairCtx A) ⟨γ, (x, y)⟩ φ :=
  LineConst.mk fun {_} σ r h ↦ by
    have hc := hconst.apply σ r h
    have hγ : CubicalSet.restrict (CubeHom.snoc σ r) γ =
        CubicalSet.restrict (CubeHom.snoc σ ⊥) γ :=
      congrArg (fun p ↦ p.1.1) hc
    have h1 : (sumDep A B).subst (CubeHom.snoc σ r) (Sum.inl x) ≍
        (sumDep A B).subst (CubeHom.snoc σ ⊥) (Sum.inl x) :=
      (Sigma.ext_iff.mp (congrArg Sigma.fst hc)).2
    have h2 : (sumDep A B).subst (CubeHom.snoc σ r) (Sum.inl y) ≍
        (sumDep A B).subst (CubeHom.snoc σ ⊥) (Sum.inl y) :=
      (Sigma.ext_iff.mp hc).2
    exact Sigma.ext hγ (pair_heq hγ (sum_inl_heq_inj hγ h1) (sum_inl_heq_inj hγ h2))

private theorem sumCoverLineConstR {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {n : ℕ} {γ : Γ.obj (op ⟨n + 1⟩)} {x y : B.obj γ}
    {φ : FreeDeMorgan n}
    (hconst : LineConst (sumCtx2 A B) ⟨⟨γ, Sum.inr x⟩, Sum.inr y⟩ φ) :
    LineConst (coverPairCtx B) ⟨γ, (x, y)⟩ φ :=
  LineConst.mk fun {_} σ r h ↦ by
    have hc := hconst.apply σ r h
    have hγ : CubicalSet.restrict (CubeHom.snoc σ r) γ =
        CubicalSet.restrict (CubeHom.snoc σ ⊥) γ :=
      congrArg (fun p ↦ p.1.1) hc
    have h1 : (sumDep A B).subst (CubeHom.snoc σ r) (Sum.inr x) ≍
        (sumDep A B).subst (CubeHom.snoc σ ⊥) (Sum.inr x) :=
      (Sigma.ext_iff.mp (congrArg Sigma.fst hc)).2
    have h2 : (sumDep A B).subst (CubeHom.snoc σ r) (Sum.inr y) ≍
        (sumDep A B).subst (CubeHom.snoc σ ⊥) (Sum.inr y) :=
      (Sigma.ext_iff.mp hc).2
    exact Sigma.ext hγ (pair_heq hγ (sum_inr_heq_inj hγ h1) (sum_inr_heq_inj hγ h2))

private theorem coverPair_const_endpoints {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {n : ℕ} {γ : Γ.obj (op ⟨n + 1⟩)} {x y : A.obj γ} {φ : FreeDeMorgan n}
    (hconst : LineConst (coverPairCtx A) ⟨γ, (x, y)⟩ φ) (hφ : φ = ⊤) :
    CubicalSet.restrict (CubeHom.inst1 n) γ = CubicalSet.restrict (CubeHom.inst0 n) γ ∧
      A.subst (CubeHom.inst1 n) x ≍ A.subst (CubeHom.inst0 n) x ∧
      A.subst (CubeHom.inst1 n) y ≍ A.subst (CubeHom.inst0 n) y := by
  have h01 := hconst.apply (𝟙 _) ⊤ (by rwa [CubeHom.eval_id])
  have hγ : CubicalSet.restrict (CubeHom.inst1 n) γ = CubicalSet.restrict (CubeHom.inst0 n) γ := by
    have := congrArg Sigma.fst h01
    rwa [← CubeHom.inst1_eq_snoc, ← CubeHom.inst0_eq_snoc] at this
  have hxy := pair_heq_proj (congrArg Sigma.fst h01) (Sigma.ext_iff.mp h01).2
  refine ⟨hγ, ?_, ?_⟩
  · exact HEq.trans (A.subst_heq (CubeHom.inst1_eq_snoc n) rfl HEq.rfl)
      (HEq.trans hxy.1 (A.subst_heq (CubeHom.inst0_eq_snoc n).symm rfl HEq.rfl))
  · exact HEq.trans (A.subst_heq (CubeHom.inst1_eq_snoc n) rfl HEq.rfl)
      (HEq.trans hxy.2 (A.subst_heq (CubeHom.inst0_eq_snoc n).symm rfl HEq.rfl))

private theorem subst_inst0_comm {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ)
    {m n : ℕ} (τ : CubeCat.mk m ⟶ CubeCat.mk n) {γ : Γ.obj (op ⟨n + 1⟩)} (x : A.obj γ) :
    CubicalSet.restrict τ (CubicalSet.restrict (CubeHom.inst0 n) γ) =
        CubicalSet.restrict (CubeHom.inst0 m) (CubicalSet.restrict (CubeHom.lift τ) γ) ∧
      A.subst τ (A.subst (CubeHom.inst0 n) x) ≍
        A.subst (CubeHom.inst0 m) (A.subst (CubeHom.lift τ) x) := by
  have hcomp : τ ≫ CubeHom.inst0 n = CubeHom.inst0 m ≫ CubeHom.lift τ := by
    rw [CubeHom.comp_inst0, CubeHom.inst0_comp_lift]
  refine ⟨by rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, hcomp], ?_⟩
  exact HEq.trans (A.subst_comp τ (CubeHom.inst0 n) x).symm
    (HEq.trans (A.subst_heq hcomp rfl HEq.rfl) (A.subst_comp (CubeHom.inst0 m) (CubeHom.lift τ) x))

private theorem subst_inst1_comm {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ)
    {m n : ℕ} (τ : CubeCat.mk m ⟶ CubeCat.mk n) {γ : Γ.obj (op ⟨n + 1⟩)} (x : A.obj γ) :
    CubicalSet.restrict τ (CubicalSet.restrict (CubeHom.inst1 n) γ) =
        CubicalSet.restrict (CubeHom.inst1 m) (CubicalSet.restrict (CubeHom.lift τ) γ) ∧
      A.subst τ (A.subst (CubeHom.inst1 n) x) ≍
        A.subst (CubeHom.inst1 m) (A.subst (CubeHom.lift τ) x) := by
  have hcomp : τ ≫ CubeHom.inst1 n = CubeHom.inst1 m ≫ CubeHom.lift τ := by
    rw [CubeHom.comp_inst1, CubeHom.inst1_comp_lift]
  refine ⟨by rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, hcomp], ?_⟩
  exact HEq.trans (A.subst_comp τ (CubeHom.inst1 n) x).symm
    (HEq.trans (A.subst_heq hcomp rfl HEq.rfl) (A.subst_comp (CubeHom.inst1 m) (CubeHom.lift τ) x))

private def sumCoverHcomp {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) (B : KanType.{u, w} Γ)
    {n : ℕ} {γ : Γ.obj (op ⟨n⟩)} {c c' : (sumDep A.toDepPresheaf B.toDepPresheaf).obj γ}
    (φ : FreeDeMorgan n)
    (u : PartialTube (sumCoverDep A.toDepPresheaf B.toDepPresheaf) ⟨⟨γ, c⟩, c'⟩ φ)
    (a₀ : SumCover A.toDepPresheaf B.toDepPresheaf c c')
    (hagree : ∀ {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤),
      (sumCoverDep A.toDepPresheaf B.toDepPresheaf).subst σ a₀ = u.app σ ⊥ h) :
    SumCover A.toDepPresheaf B.toDepPresheaf c c' := by
  cases c with
  | inl x =>
    cases c' with
    | inl y =>
      exact ULift.up (coverPathToPath ((coverPathKan A).hcomp ⟨γ, (x, y)⟩ φ
        (sumCoverToPairTubeL u) (pathToCoverPath a₀.down)
        (fun σ h ↦
          Eq.trans (pathToCoverPath_subst σ a₀.down)
            (congrArg pathToCoverPath (congrArg ULift.down (hagree σ h))))))
    | inr _ => exact a₀.elim
  | inr x =>
    cases c' with
    | inl _ => exact a₀.elim
    | inr y =>
      exact ULift.up (coverPathToPath ((coverPathKan B).hcomp ⟨γ, (x, y)⟩ φ
        (sumCoverToPairTubeR u) (pathToCoverPath a₀.down)
        (fun σ h ↦
          Eq.trans (pathToCoverPath_subst σ a₀.down)
            (congrArg pathToCoverPath (congrArg ULift.down (hagree σ h))))))

private abbrev sumCoverKan {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) (B : KanType.{u, w} Γ) :
    KanType.{max u v w, max v w} (sumCtx2 A.toDepPresheaf B.toDepPresheaf) where
  toDepPresheaf := sumCoverDep A.toDepPresheaf B.toDepPresheaf
  hcomp p φ u a₀ hagree := sumCoverHcomp A B φ u a₀ hagree
  hcomp_eq p φ u a₀ hagree hφ := by
    rcases p with ⟨⟨γ, c⟩, c'⟩
    cases c with
    | inl x =>
      cases c' with
      | inl y =>
        dsimp only [sumCoverHcomp]
        exact sumCover_up_heq_inl (CubicalSet.restrict_id γ).symm
          (A.subst_id x).symm (A.subst_id y).symm
          (coverPathToPath_heq (CubicalSet.restrict_id γ).symm
            (A.subst_id x).symm (A.subst_id y).symm
            ((coverPathKan A).hcomp_eq ⟨γ, (x, y)⟩ φ (sumCoverToPairTubeL u)
              (pathToCoverPath a₀.down)
              (fun σ h ↦ Eq.trans (pathToCoverPath_subst σ a₀.down)
                (congrArg pathToCoverPath (congrArg ULift.down (hagree σ h)))) hφ))
      | inr _ => exact a₀.elim
    | inr x =>
      cases c' with
      | inl _ => exact a₀.elim
      | inr y =>
        dsimp only [sumCoverHcomp]
        exact sumCover_up_heq_inr (CubicalSet.restrict_id γ).symm
          (B.subst_id x).symm (B.subst_id y).symm
          (coverPathToPath_heq (CubicalSet.restrict_id γ).symm
            (B.subst_id x).symm (B.subst_id y).symm
            ((coverPathKan B).hcomp_eq ⟨γ, (x, y)⟩ φ (sumCoverToPairTubeR u)
              (pathToCoverPath a₀.down)
              (fun σ h ↦ Eq.trans (pathToCoverPath_subst σ a₀.down)
                (congrArg pathToCoverPath (congrArg ULift.down (hagree σ h)))) hφ))
  subst_hcomp τ p φ u a₀ hagree := by
    rcases p with ⟨⟨γ, c⟩, c'⟩
    cases c with
    | inl x =>
      cases c' with
      | inl y =>
        dsimp only [sumCoverHcomp]
        apply congrArg ULift.up
        refine Eq.trans (coverPathToPath_subst τ _) ?_
        apply congrArg coverPathToPath
        refine Eq.trans ((coverPathKan A).subst_hcomp τ ⟨γ, (x, y)⟩ φ (sumCoverToPairTubeL u)
          (pathToCoverPath a₀.down)
          (fun σ h ↦ Eq.trans (pathToCoverPath_subst σ a₀.down)
            (congrArg pathToCoverPath (congrArg ULift.down (hagree σ h))))) ?_
        refine eq_of_heq ((coverPathKan A).hcomp_heq rfl rfl (heq_of_eq (PartialTube.ext ?_))
          (heq_of_eq (pathToCoverPath_subst τ a₀.down)) _ _)
        funext m σ r h
        apply eq_of_heq
        refine HEq.trans (PartialTube.reindex_app_heq _ τ σ r h) ?_
        exact (pathToCoverPath_heq (CubicalSet.restrict_comp σ τ γ).symm
          (A.subst_comp σ τ x).symm (A.subst_comp σ τ y).symm
          (ulift_path_down_heq (CubicalSet.restrict_comp σ τ γ).symm
            (A.subst_comp σ τ x).symm (A.subst_comp σ τ y).symm
            (PartialTube.reindex_app_heq u τ σ r h))).symm
      | inr _ => exact a₀.elim
    | inr x =>
      cases c' with
      | inl _ => exact a₀.elim
      | inr y =>
        dsimp only [sumCoverHcomp]
        apply congrArg ULift.up
        refine Eq.trans (coverPathToPath_subst τ _) ?_
        apply congrArg coverPathToPath
        refine Eq.trans ((coverPathKan B).subst_hcomp τ ⟨γ, (x, y)⟩ φ (sumCoverToPairTubeR u)
          (pathToCoverPath a₀.down)
          (fun σ h ↦ Eq.trans (pathToCoverPath_subst σ a₀.down)
            (congrArg pathToCoverPath (congrArg ULift.down (hagree σ h))))) ?_
        refine eq_of_heq ((coverPathKan B).hcomp_heq rfl rfl (heq_of_eq (PartialTube.ext ?_))
          (heq_of_eq (pathToCoverPath_subst τ a₀.down)) _ _)
        funext m σ r h
        apply eq_of_heq
        refine HEq.trans (PartialTube.reindex_app_heq _ τ σ r h) ?_
        exact (pathToCoverPath_heq (CubicalSet.restrict_comp σ τ γ).symm
          (B.subst_comp σ τ x).symm (B.subst_comp σ τ y).symm
          (ulift_path_down_heq (CubicalSet.restrict_comp σ τ γ).symm
            (B.subst_comp σ τ x).symm (B.subst_comp σ τ y).symm
            (PartialTube.reindex_app_heq u τ σ r h))).symm
  transp p φ hconst a₀ :=
    match p, hconst, a₀ with
    | ⟨⟨γ, Sum.inl x⟩, Sum.inl y⟩, hconst, a₀ =>
      ULift.up (coverPathToPath ((coverPathKan A).transp ⟨γ, (x, y)⟩ φ
        (sumCoverLineConstL hconst) (pathToCoverPath a₀.down)))
    | ⟨⟨γ, Sum.inr x⟩, Sum.inr y⟩, hconst, a₀ =>
      ULift.up (coverPathToPath ((coverPathKan B).transp ⟨γ, (x, y)⟩ φ
        (sumCoverLineConstR hconst) (pathToCoverPath a₀.down)))
    | ⟨⟨_, Sum.inl _⟩, Sum.inr _⟩, _, e => e.elim
    | ⟨⟨_, Sum.inr _⟩, Sum.inl _⟩, _, e => e.elim
  transp_eq p φ hconst a₀ hφ := by
    rcases p with ⟨⟨γ, c⟩, c'⟩
    cases c with
    | inl x =>
      cases c' with
      | inl y =>
        obtain ⟨hγ', hx', hy'⟩ := coverPair_const_endpoints (sumCoverLineConstL hconst) hφ
        exact sumCover_up_heq_inl hγ' hx' hy'
          (coverPathToPath_heq hγ' hx' hy'
            ((coverPathKan A).transp_eq ⟨γ, (x, y)⟩ φ (sumCoverLineConstL hconst)
              (pathToCoverPath a₀.down) hφ))
      | inr _ => exact a₀.elim
    | inr x =>
      cases c' with
      | inl _ => exact a₀.elim
      | inr y =>
        obtain ⟨hγ', hx', hy'⟩ := coverPair_const_endpoints (sumCoverLineConstR hconst) hφ
        exact sumCover_up_heq_inr hγ' hx' hy'
          (coverPathToPath_heq hγ' hx' hy'
            ((coverPathKan B).transp_eq ⟨γ, (x, y)⟩ φ (sumCoverLineConstR hconst)
              (pathToCoverPath a₀.down) hφ))
  subst_transp τ p φ hconst a₀ := by
    rcases p with ⟨⟨γ, c⟩, c'⟩
    cases c with
    | inl x =>
      cases c' with
      | inl y =>
        obtain ⟨hγ1, hx1⟩ := subst_inst1_comm A.toDepPresheaf τ x
        obtain ⟨_, hy1⟩ := subst_inst1_comm A.toDepPresheaf τ y
        obtain ⟨hγ0, hx0⟩ := subst_inst0_comm A.toDepPresheaf τ x
        obtain ⟨_, hy0⟩ := subst_inst0_comm A.toDepPresheaf τ y
        refine sumCover_up_heq_inl hγ1 hx1 hy1 ?_
        refine HEq.trans (heq_of_eq (coverPathToPath_subst τ _)) ?_
        refine coverPathToPath_heq hγ1 hx1 hy1
          (HEq.trans ((coverPathKan A).subst_transp τ ⟨γ, (x, y)⟩ φ
            (sumCoverLineConstL hconst) (pathToCoverPath a₀.down)) ?_)
        refine (coverPathKan A).transp_heq rfl rfl _ _ ?_
        refine HEq.trans ((coverPathKan A).toDepPresheaf.castObj_heq _ _) ?_
        refine HEq.trans (heq_of_eq (pathToCoverPath_subst τ a₀.down)) ?_
        exact (pathToCoverPath_heq hγ0.symm hx0.symm hy0.symm
          (ulift_path_down_heq hγ0.symm hx0.symm hy0.symm
            ((sumCoverDep A.toDepPresheaf B.toDepPresheaf).castObj_heq _ _))).symm
      | inr _ => exact a₀.elim
    | inr x =>
      cases c' with
      | inl _ => exact a₀.elim
      | inr y =>
        obtain ⟨hγ1, hx1⟩ := subst_inst1_comm B.toDepPresheaf τ x
        obtain ⟨_, hy1⟩ := subst_inst1_comm B.toDepPresheaf τ y
        obtain ⟨hγ0, hx0⟩ := subst_inst0_comm B.toDepPresheaf τ x
        obtain ⟨_, hy0⟩ := subst_inst0_comm B.toDepPresheaf τ y
        refine sumCover_up_heq_inr hγ1 hx1 hy1 ?_
        refine HEq.trans (heq_of_eq (coverPathToPath_subst τ _)) ?_
        refine coverPathToPath_heq hγ1 hx1 hy1
          (HEq.trans ((coverPathKan B).subst_transp τ ⟨γ, (x, y)⟩ φ
            (sumCoverLineConstR hconst) (pathToCoverPath a₀.down)) ?_)
        refine (coverPathKan B).transp_heq rfl rfl _ _ ?_
        refine HEq.trans ((coverPathKan B).toDepPresheaf.castObj_heq _ _) ?_
        refine HEq.trans (heq_of_eq (pathToCoverPath_subst τ a₀.down)) ?_
        exact (pathToCoverPath_heq hγ0.symm hx0.symm hy0.symm
          (ulift_path_down_heq hγ0.symm hx0.symm hy0.symm
            ((sumCoverDep A.toDepPresheaf B.toDepPresheaf).castObj_heq _ _))).symm

/-- Reflexivity code `reflCode : (c : A ⊎ B) → SumCover A B c c` (Section 4.3.3, lines 485–487). -/
def sumReflCode {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {B : DepPresheaf.{u, w} Γ}
    {n : ℕ} {γ : Γ.obj (op ⟨n⟩)} : (c : (sumDep A B).obj γ) → SumCover A B c c
  | Sum.inl x => ULift.up (Path.refl A x)
  | Sum.inr x => ULift.up (Path.refl B x)

private theorem subst_sumReflCode {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n)
    {γ : Γ.obj (op ⟨n⟩)} (c : (sumDep A B).obj γ) :
    sumCoverSubst σ (sumReflCode c) = sumReflCode ((sumDep A B).subst σ c) := by
  cases c with
  | inl x =>
    apply congrArg ULift.up
    apply Path.ext
    apply eq_of_heq
    refine HEq.trans ((Path.refl A x).subst_val_heq σ) ?_
    rw [Path.refl_val, Path.refl_val]
    refine HEq.trans (A.subst_comp (CubeHom.lift σ) (CubeHom.weaken n) x).symm ?_
    refine HEq.trans (A.subst_heq (CubeHom.lift_comp_weaken σ) rfl HEq.rfl) ?_
    exact A.subst_comp (CubeHom.weaken m) σ x
  | inr x =>
    apply congrArg ULift.up
    apply Path.ext
    apply eq_of_heq
    refine HEq.trans ((Path.refl B x).subst_val_heq σ) ?_
    rw [Path.refl_val, Path.refl_val]
    refine HEq.trans (B.subst_comp (CubeHom.lift σ) (CubeHom.weaken n) x).symm ?_
    refine HEq.trans (B.subst_heq (CubeHom.lift_comp_weaken σ) rfl HEq.rfl) ?_
    exact B.subst_comp (CubeHom.weaken m) σ x

/-- `encode : Path (A ⊎ B) c c' → SumCover A B c c'` defined via path induction `J`
(Section 4.3.3, lines 488–489). -/
def sumEncode {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) (B : KanType.{u, w} Γ)
    {n : ℕ} {γ : Γ.obj (op ⟨n⟩)} {c c' : (sumDep A.toDepPresheaf B.toDepPresheaf).obj γ}
    (p : Path (sumDep A.toDepPresheaf B.toDepPresheaf) c c') :
    SumCover A.toDepPresheaf B.toDepPresheaf c c' :=
  KanType.pathJ (A := sumSecondDep A.toDepPresheaf B.toDepPresheaf)
    (sumCoverKan A B) (γ := ⟨γ, c⟩) (sumReflCode c)
    { val := p.val
      at0 := p.at0
      at1 := p.at1 }

/-- Naturality of `sumEncode` under cube substitutions `σ`. -/
theorem subst_sumEncode {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) (B : KanType.{u, w} Γ)
    {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) {γ : Γ.obj (op ⟨n⟩)}
    {c c' : (sumDep A.toDepPresheaf B.toDepPresheaf).obj γ}
    (p : Path (sumDep A.toDepPresheaf B.toDepPresheaf) c c') :
    sumCoverSubst σ (sumEncode A B p) = sumEncode A B (p.subst σ) := by
  unfold sumEncode
  refine Eq.trans (KanType.subst_pathJ (sumCoverKan A B) σ (sumReflCode c)
    ({ val := p.val, at0 := p.at0, at1 := p.at1 } :
      Path (sumSecondDep A.toDepPresheaf B.toDepPresheaf) (γ := ⟨γ, c⟩) c c')) ?_
  have hr : (sumCoverKan A B).subst σ (γ := ⟨⟨γ, c⟩, c⟩) (sumReflCode c) =
      sumReflCode ((sumDep A.toDepPresheaf B.toDepPresheaf).subst σ c) :=
    subst_sumReflCode σ c
  have hpeq : (Path.subst σ ({ val := p.val, at0 := p.at0, at1 := p.at1 } :
      Path (sumSecondDep A.toDepPresheaf B.toDepPresheaf) (γ := ⟨γ, c⟩) c c')) =
      { val := (p.subst σ).val, at0 := (p.subst σ).at0, at1 := (p.subst σ).at1 } := by
    apply Path.ext
    apply eq_of_heq
    exact HEq.trans (Path.subst_val_heq σ _) (p.subst_val_heq σ).symm
  rw [hr, hpeq]
  rfl

private def mapPathInl {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    (B : DepPresheaf.{u, w} Γ) {n : ℕ} {γ : Γ.obj (op ⟨n⟩)} {x y : A.obj γ}
    (p : Path A x y) : Path (sumDep A B) (Sum.inl x) (Sum.inl y) where
  val := Sum.inl p.val
  at0 := sum_inl_heq (by
    rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]) p.at0
  at1 := sum_inl_heq (by
    rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]) p.at1

private def mapPathInr {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ)
    {B : DepPresheaf.{u, w} Γ} {n : ℕ} {γ : Γ.obj (op ⟨n⟩)} {x y : B.obj γ}
    (p : Path B x y) : Path (sumDep A B) (Sum.inr x) (Sum.inr y) where
  val := Sum.inr p.val
  at0 := by
    have hinr : ∀ {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (h : γ₁ = γ₂) {b₁ : B.obj γ₁} {b₂ : B.obj γ₂},
        b₁ ≍ b₂ → (Sum.inr b₁ : (sumDep A B).obj γ₁) ≍ (Sum.inr b₂ : (sumDep A B).obj γ₂) := by
      rintro _ _ rfl _ _ hb; cases hb; exact HEq.rfl
    exact hinr (by
      rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]) p.at0
  at1 := by
    have hinr : ∀ {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (h : γ₁ = γ₂) {b₁ : B.obj γ₁} {b₂ : B.obj γ₂},
        b₁ ≍ b₂ → (Sum.inr b₁ : (sumDep A B).obj γ₁) ≍ (Sum.inr b₂ : (sumDep A B).obj γ₂) := by
      rintro _ _ rfl _ _ hb; cases hb; exact HEq.rfl
    exact hinr (by
      rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]) p.at1

/-- `decode : SumCover A B c c' → Path (A ⊎ B) c c'` via `inl`/`inr` congruence
(Section 4.3.3, lines 494–496). -/
def sumDecode {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {B : DepPresheaf.{u, w} Γ}
    {n : ℕ} {γ : Γ.obj (op ⟨n⟩)} {c c' : (sumDep A B).obj γ} :
    SumCover A B c c' → Path (sumDep A B) c c' :=
  match c, c' with
  | Sum.inl _, Sum.inl _ => fun q ↦ mapPathInl B q.down
  | Sum.inr _, Sum.inr _ => fun q ↦ mapPathInr A q.down
  | Sum.inl _, Sum.inr _ => fun e ↦ e.elim
  | Sum.inr _, Sum.inl _ => fun e ↦ e.elim

/-- Underlying 1-cube of `sumDecode` on `Sum.inl` endpoints. -/
theorem sumDecode_inl_val {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {n : ℕ} {γ : Γ.obj (op ⟨n⟩)} {x y : A.obj γ}
    (q : SumCover A B (Sum.inl x) (Sum.inl y)) :
    (sumDecode q).val = (Sum.inl q.down.val :
      (sumDep A B).obj (CubicalSet.restrict (CubeHom.weaken n) γ)) := by rfl

/-- Underlying 1-cube of `sumDecode` on `Sum.inr` endpoints. -/
theorem sumDecode_inr_val {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {n : ℕ} {γ : Γ.obj (op ⟨n⟩)} {x y : B.obj γ}
    (q : SumCover A B (Sum.inr x) (Sum.inr y)) :
    (sumDecode q).val = (Sum.inr q.down.val :
      (sumDep A B).obj (CubicalSet.restrict (CubeHom.weaken n) γ)) := by rfl

/-- Naturality of `sumDecode` under cube substitutions `σ`. -/
theorem subst_sumDecode {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {B : DepPresheaf.{u, w} Γ}
    {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) {γ : Γ.obj (op ⟨n⟩)}
    {c c' : (sumDep A B).obj γ} (q : SumCover A B c c') :
    (sumDecode q).subst σ = sumDecode (sumCoverSubst σ q) := by
  have hγ : CubicalSet.restrict (CubeHom.lift σ) (CubicalSet.restrict (CubeHom.weaken n) γ) =
      CubicalSet.restrict (CubeHom.weaken m) (CubicalSet.restrict σ γ) := by
    rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.lift_comp_weaken]
  apply Path.ext
  apply eq_of_heq
  cases c with
  | inl x =>
    cases c' with
    | inl y =>
      refine HEq.trans ((mapPathInl B q.down).subst_val_heq σ) ?_
      exact sum_inl_heq hγ (q.down.subst_val_heq σ).symm
    | inr _ => exact q.elim
  | inr x =>
    cases c' with
    | inl _ => exact q.elim
    | inr y =>
      refine HEq.trans ((mapPathInr A q.down).subst_val_heq σ) ?_
      have hinr : ∀ {γ₁ γ₂ : Γ.obj (op ⟨m + 1⟩)} (h : γ₁ = γ₂) {b₁ : B.obj γ₁} {b₂ : B.obj γ₂},
          b₁ ≍ b₂ → (Sum.inr b₁ : (sumDep A B).obj γ₁) ≍ (Sum.inr b₂ : (sumDep A B).obj γ₂) := by
        rintro _ _ rfl _ _ hb; cases hb; exact HEq.rfl
      exact hinr hγ (q.down.subst_val_heq σ).symm

/-- `sumDecode (sumReflCode c) = Path.refl (sumDep A B) c`. -/
theorem sumDecode_reflCode {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {n : ℕ} {γ : Γ.obj (op ⟨n⟩)} (c : (sumDep A B).obj γ) :
    sumDecode (sumReflCode c) = Path.refl (sumDep A B) c := by
  cases c with
  | inl x =>
    apply Path.ext
    exact Eq.trans (congrArg Sum.inl (Path.refl_val A x))
      (Path.refl_val (sumDep A B) (Sum.inl x)).symm
  | inr x =>
    apply Path.ext
    exact Eq.trans (congrArg Sum.inr (Path.refl_val B x))
      (Path.refl_val (sumDep A B) (Sum.inr x)).symm

/-- Context of based paths `(γ, (c, c'), p : Path (A ⊎ B) c c')` for based path induction in
`sumDecodeEncode`. -/
private abbrev basedSumPathCtx {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ)
    (B : DepPresheaf.{u, w} Γ) : CubicalSet.{max u v w} where
  obj n :=
    Σ p : (coverPairCtx (sumDep A B)).obj n,
      Path (sumDep A B) p.2.1 p.2.2
  map f := TypeCat.ofHom fun x ↦
    ⟨CubicalSet.restrict (Γ := coverPairCtx (sumDep A B)) f.unop x.1, x.2.subst f.unop⟩
  map_id _ := TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun ⟨⟨γ, c, c'⟩, p⟩ ↦ by
    apply Sigma.ext
    · exact CubicalSet.restrict_id (Γ := coverPairCtx (sumDep A B)) ⟨γ, (c, c')⟩
    · refine Path.heq_of_val_heq (CubicalSet.restrict_id γ)
        ((sumDep A B).subst_id c) ((sumDep A B).subst_id c') ?_
      refine HEq.trans (p.subst_val_heq (𝟙 (CubeCat.mk _))) ?_
      exact HEq.trans ((sumDep A B).subst_heq (CubeHom.lift_id _) rfl HEq.rfl)
        ((sumDep A B).subst_id p.val)))
  map_comp f g := TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun ⟨⟨γ, c, c'⟩, p⟩ ↦ by
    apply Sigma.ext
    · exact CubicalSet.restrict_comp (Γ := coverPairCtx (sumDep A B)) g.unop f.unop ⟨γ, (c, c')⟩
    · refine Path.heq_of_val_heq (CubicalSet.restrict_comp g.unop f.unop γ)
        ((sumDep A B).subst_comp g.unop f.unop c) ((sumDep A B).subst_comp g.unop f.unop c') ?_
      refine HEq.trans (p.subst_val_heq (g.unop ≫ f.unop)) ?_
      refine HEq.symm (HEq.trans ((p.subst f.unop).subst_val_heq g.unop) ?_)
      refine HEq.trans ((sumDep A B).subst_heq rfl (by
        rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.lift_comp_weaken])
        (p.subst_val_heq f.unop)) ?_
      refine HEq.trans ((sumDep A B).subst_comp (CubeHom.lift g.unop) (CubeHom.lift f.unop)
        p.val).symm ?_
      exact (sumDep A B).subst_heq (CubeHom.lift_comp g.unop f.unop).symm rfl HEq.rfl))

private abbrev basedPathDep {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ)
    (B : KanType.{u, w} Γ) :
    DepPresheaf.{max u v w, max v w} (basedSumPathCtx A.toDepPresheaf B.toDepPresheaf) where
  obj x := (coverPathKan (A.sum B)).obj x.1
  subst {_ _} σ {_} q := (coverPathKan (A.sum B)).subst σ q
  subst_id {_} {_} q := (coverPathKan (A.sum B)).subst_id q
  subst_comp {_ _ _} τ σ {_} q := (coverPathKan (A.sum B)).subst_comp τ σ q

private abbrev basedPathKanBase {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ)
    (B : KanType.{u, w} Γ) :
    KanType.{max u v w, max v w} (basedSumPathCtx A.toDepPresheaf B.toDepPresheaf) where
  toDepPresheaf := basedPathDep A B
  hcomp x φ u a₀ hagree :=
    (coverPathKan (A.sum B)).hcomp x.1 φ
      { app := fun σ r h ↦ u.app σ r h
        natural := fun τ σ r h ↦ u.natural τ σ r h } a₀ hagree
  hcomp_eq x φ u a₀ hagree hφ := (coverPathKan (A.sum B)).hcomp_eq x.1 φ _ a₀ hagree hφ
  subst_hcomp τ x φ u a₀ hagree := by
    refine Eq.trans ((coverPathKan (A.sum B)).subst_hcomp τ x.1 φ _ a₀ hagree) ?_
    refine eq_of_heq ((coverPathKan (A.sum B)).hcomp_heq rfl rfl
      (heq_of_eq (PartialTube.ext ?_)) HEq.rfl _ _)
    funext m σ r h
    apply eq_of_heq
    exact HEq.trans (PartialTube.reindex_app_heq _ τ σ r h)
      (PartialTube.reindex_app_heq u τ σ r h).symm
  transp x φ hconst a₀ :=
    (coverPathKan (A.sum B)).transp x.1 φ
      (LineConst.mk fun σ r h ↦ congrArg Sigma.fst (hconst.apply σ r h)) a₀
  transp_eq x φ hconst a₀ hφ := (coverPathKan (A.sum B)).transp_eq x.1 φ _ a₀ hφ
  subst_transp τ x φ hconst a₀ := by
    refine HEq.trans ((coverPathKan (A.sum B)).subst_transp τ x.1 φ _ a₀) ?_
    refine (coverPathKan (A.sum B)).transp_heq rfl rfl _ _ ?_
    refine HEq.trans ((coverPathKan (A.sum B)).toDepPresheaf.castObj_heq _ _) ?_
    exact (DepPresheaf.castObj_heq (basedPathDep A B) _
      ((basedPathDep A B).subst τ a₀)).symm

private def basedDecodeEncodeTm {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ)
    (B : KanType.{u, w} Γ) : DepPresheaf.Tm (basedPathKanBase A B).toDepPresheaf where
  app x :=
    { val := (sumDecode (sumEncode A B x.2)).val
      at0 := (sumDecode (sumEncode A B x.2)).at0
      at1 := (sumDecode (sumEncode A B x.2)).at1 }
  natural σ x := by
    apply Path.ext
    apply eq_of_heq
    refine HEq.trans (Path.subst_val_heq σ _) ?_
    refine HEq.trans ((sumDecode (sumEncode A B x.2)).subst_val_heq σ).symm ?_
    rw [subst_sumDecode σ _, subst_sumEncode A B σ x.2]
    exact HEq.rfl

private def basedIdTm {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ)
    (B : KanType.{u, w} Γ) : DepPresheaf.Tm (basedPathKanBase A B).toDepPresheaf where
  app x := { val := x.2.val, at0 := x.2.at0, at1 := x.2.at1 }
  natural σ x := by
    apply Path.ext
    apply eq_of_heq
    exact HEq.trans (Path.subst_val_heq σ _) (x.2.subst_val_heq σ).symm

/-- Kan family `(γ, c, c', p) ↦ Path (Path (A ⊎ B) c c') (decode (encode p)) p`. -/
private abbrev decodeEncodeKan {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ)
    (B : KanType.{u, w} Γ) :
    KanType.{max u v w, max v w} (basedSumPathCtx A.toDepPresheaf B.toDepPresheaf) :=
  (basedPathKanBase A B).pathType (basedDecodeEncodeTm A B) (basedIdTm A B)

/-- Connection line `j ↦ (γ, c, p j, λ i. p (i ∧ j))` in `basedSumPathCtx` from `refl c` to `p`. -/
private def connBasedLine {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {n : ℕ} {γ : Γ.obj (op ⟨n⟩)}
    {c c' : (sumDep A B).obj γ} (p : Path (sumDep A B) c c') :
    (basedSumPathCtx A B).obj (op ⟨n + 1⟩) :=
  ⟨⟨CubicalSet.restrict (CubeHom.weaken n) γ,
    ((sumDep A B).subst (CubeHom.weaken n) c, p.val)⟩,
    { val := (sumDep A B).castObj (by
        have hm : CubeHom.meetLast n ≫ CubeHom.weaken n =
            CubeHom.weaken (n + 1) ≫ CubeHom.weaken n := by
          have h1 := CubeHom.eq_snoc2_weaken2 (𝟙 (CubeCat.mk (n + 2)))
          rw [← Category.id_comp (CubeHom.meetLast n), h1, Category.assoc, ← Category.assoc,
            CubeHom.snoc2_comp_meetLast, CubeHom.snoc_comp_weaken, Category.id_comp,
            CubeHom.weaken2_eq]
        rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, hm])
        ((sumDep A B).subst (CubeHom.meetLast n) p.val)
      at0 := by
        refine HEq.trans ((sumDep A B).subst_castObj_heq (CubeHom.inst0 (n + 1)) _ _) ?_
        refine HEq.trans ((sumDep A B).subst_comp (CubeHom.inst0 (n + 1))
          (CubeHom.meetLast n) p.val).symm ?_
        refine HEq.trans ((sumDep A B).subst_heq (CubeHom.inst0_comp_meetLast n) rfl HEq.rfl) ?_
        refine HEq.trans ((sumDep A B).subst_comp (CubeHom.weaken n) (CubeHom.inst0 n) p.val) ?_
        exact (sumDep A B).subst_heq rfl (by
          rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]) p.at0
      at1 := by
        refine HEq.trans ((sumDep A B).subst_castObj_heq (CubeHom.inst1 (n + 1)) _ _) ?_
        refine HEq.trans ((sumDep A B).subst_comp (CubeHom.inst1 (n + 1))
          (CubeHom.meetLast n) p.val).symm ?_
        refine HEq.trans ((sumDep A B).subst_heq (CubeHom.inst1_comp_meetLast n) rfl HEq.rfl) ?_
        exact (sumDep A B).subst_id p.val }⟩

private theorem restrict_inst0_connBasedLine {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {n : ℕ} {γ : Γ.obj (op ⟨n⟩)}
    {c c' : (sumDep A B).obj γ} (p : Path (sumDep A B) c c') :
    CubicalSet.restrict (Γ := basedSumPathCtx A B) (CubeHom.inst0 n) (connBasedLine p) =
      ⟨⟨γ, (c, c)⟩, Path.refl (sumDep A B) c⟩ := by
  have hγ : CubicalSet.restrict (CubeHom.inst0 n) (CubicalSet.restrict (CubeHom.weaken n) γ) =
      γ := by
    rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]
  have hc : (sumDep A B).subst (CubeHom.inst0 n) ((sumDep A B).subst (CubeHom.weaken n) c) ≍ c :=
    HEq.trans ((sumDep A B).subst_comp (CubeHom.inst0 n) (CubeHom.weaken n) c).symm
      (HEq.trans ((sumDep A B).subst_heq (CubeHom.inst_comp_weaken ⊥) rfl HEq.rfl)
        ((sumDep A B).subst_id c))
  apply Sigma.ext
  · exact Sigma.ext hγ (pair_heq hγ hc p.at0)
  · refine Path.heq_of_val_heq hγ hc p.at0 ?_
    refine HEq.trans (Path.subst_val_heq (CubeHom.inst0 n) _) ?_
    dsimp only [connBasedLine]
    refine HEq.trans ((sumDep A B).subst_castObj_heq (CubeHom.lift (CubeHom.inst0 n)) _ _) ?_
    refine HEq.trans ((sumDep A B).subst_comp (CubeHom.lift (CubeHom.inst0 n))
      (CubeHom.meetLast n) p.val).symm ?_
    refine HEq.trans ((sumDep A B).subst_heq (CubeHom.lift_inst0_comp_meetLast n) rfl HEq.rfl) ?_
    refine HEq.trans ((sumDep A B).subst_comp (CubeHom.weaken n) (CubeHom.inst0 n) p.val) ?_
    rw [Path.refl_val]
    exact (sumDep A B).subst_heq rfl hγ p.at0

private theorem restrict_inst1_connBasedLine {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {n : ℕ} {γ : Γ.obj (op ⟨n⟩)}
    {c c' : (sumDep A B).obj γ} (p : Path (sumDep A B) c c') :
    CubicalSet.restrict (Γ := basedSumPathCtx A B) (CubeHom.inst1 n) (connBasedLine p) =
      ⟨⟨γ, (c, c')⟩, p⟩ := by
  have hγ : CubicalSet.restrict (CubeHom.inst1 n) (CubicalSet.restrict (CubeHom.weaken n) γ) =
      γ := by
    rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]
  have hc : (sumDep A B).subst (CubeHom.inst1 n) ((sumDep A B).subst (CubeHom.weaken n) c) ≍ c :=
    HEq.trans ((sumDep A B).subst_comp (CubeHom.inst1 n) (CubeHom.weaken n) c).symm
      (HEq.trans ((sumDep A B).subst_heq (CubeHom.inst_comp_weaken ⊤) rfl HEq.rfl)
        ((sumDep A B).subst_id c))
  apply Sigma.ext
  · exact Sigma.ext hγ (pair_heq hγ hc p.at1)
  · refine Path.heq_of_val_heq hγ hc p.at1 ?_
    refine HEq.trans (Path.subst_val_heq (CubeHom.inst1 n) _) ?_
    dsimp only [connBasedLine]
    refine HEq.trans ((sumDep A B).subst_castObj_heq (CubeHom.lift (CubeHom.inst1 n)) _ _) ?_
    refine HEq.trans ((sumDep A B).subst_comp (CubeHom.lift (CubeHom.inst1 n))
      (CubeHom.meetLast n) p.val).symm ?_
    refine HEq.trans ((sumDep A B).subst_heq (CubeHom.lift_inst1_comp_meetLast n) rfl HEq.rfl) ?_
    exact (sumDep A B).subst_id p.val

private theorem restrict_lift_connBasedLine {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n)
    {γ : Γ.obj (op ⟨n⟩)} {c c' : (sumDep A B).obj γ} (p : Path (sumDep A B) c c') :
    CubicalSet.restrict (Γ := basedSumPathCtx A B) (CubeHom.lift σ) (connBasedLine p) =
      connBasedLine (p.subst σ) := by
  have hγ : CubicalSet.restrict (CubeHom.lift σ) (CubicalSet.restrict (CubeHom.weaken n) γ) =
      CubicalSet.restrict (CubeHom.weaken m) (CubicalSet.restrict σ γ) := by
    rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.lift_comp_weaken]
  have hc : (sumDep A B).subst (CubeHom.lift σ) ((sumDep A B).subst (CubeHom.weaken n) c) ≍
      (sumDep A B).subst (CubeHom.weaken m) ((sumDep A B).subst σ c) :=
    HEq.trans ((sumDep A B).subst_comp (CubeHom.lift σ) (CubeHom.weaken n) c).symm
      (HEq.trans ((sumDep A B).subst_heq (CubeHom.lift_comp_weaken σ) rfl HEq.rfl)
        ((sumDep A B).subst_comp (CubeHom.weaken m) σ c))
  apply Sigma.ext
  · exact Sigma.ext hγ (pair_heq hγ hc (p.subst_val_heq σ).symm)
  · refine Path.heq_of_val_heq hγ hc (p.subst_val_heq σ).symm ?_
    refine HEq.trans (Path.subst_val_heq (CubeHom.lift σ) _) ?_
    dsimp only [connBasedLine]
    refine HEq.trans ((sumDep A B).subst_castObj_heq (CubeHom.lift (CubeHom.lift σ)) _ _) ?_
    refine HEq.symm (HEq.trans ((sumDep A B).castObj_heq _ _) ?_)
    refine HEq.symm (HEq.trans ((sumDep A B).subst_comp (CubeHom.lift (CubeHom.lift σ))
      (CubeHom.meetLast n) p.val).symm ?_)
    refine HEq.trans ((sumDep A B).subst_heq (by
      rw [← CubeHom.lift2_eq, CubeHom.lift2_comp_meetLast]) rfl HEq.rfl) ?_
    refine HEq.trans ((sumDep A B).subst_comp (CubeHom.meetLast m) (CubeHom.lift σ) p.val) ?_
    exact (sumDep A B).subst_heq rfl hγ (p.subst_val_heq σ).symm

/-- Base case `decode (encode (refl c)) ≡ refl c` via `pathJRefl` and `sumDecode`
(Section 4.3.3, lines 498–499). -/
private def decodeEncodeBase {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) (B : KanType.{u, w} Γ)
    {n : ℕ} {γ : Γ.obj (op ⟨n⟩)} (c : (sumDep A.toDepPresheaf B.toDepPresheaf).obj γ) :
    (decodeEncodeKan A B).obj ⟨⟨γ, (c, c)⟩, Path.refl (sumDep A.toDepPresheaf B.toDepPresheaf) c⟩ :=
  let qRefl := KanType.pathJRefl (A := sumSecondDep A.toDepPresheaf B.toDepPresheaf)
    (sumCoverKan A B) (γ := ⟨γ, c⟩) (sumReflCode c)
  { val :=
      { val := (sumDecode qRefl.val).val
        at0 := (sumDecode qRefl.val).at0
        at1 := (sumDecode qRefl.val).at1 }
    at0 := by
      have hγ : CubicalSet.restrict (CubeHom.inst0 n) (CubicalSet.restrict (CubeHom.weaken n) γ) =
          γ := by
        rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]
      have hc : (sumDep A.toDepPresheaf B.toDepPresheaf).subst (CubeHom.inst0 n)
          ((sumDep A.toDepPresheaf B.toDepPresheaf).subst (CubeHom.weaken n) c) ≍ c :=
        HEq.trans ((sumDep A.toDepPresheaf B.toDepPresheaf).subst_comp (CubeHom.inst0 n)
          (CubeHom.weaken n) c).symm
          (HEq.trans ((sumDep A.toDepPresheaf B.toDepPresheaf).subst_heq
            (CubeHom.inst_comp_weaken ⊥) rfl HEq.rfl)
            ((sumDep A.toDepPresheaf B.toDepPresheaf).subst_id c))
      refine Path.heq_of_val_heq (A := coverPairDep (sumDep A.toDepPresheaf B.toDepPresheaf))
        (Sigma.ext hγ (pair_heq hγ hc hc)) hc hc ?_
      refine HEq.trans (Path.subst_val_heq (CubeHom.inst0 n) _) ?_
      refine HEq.trans ((sumDecode qRefl.val).subst_val_heq (CubeHom.inst0 n)).symm ?_
      refine HEq.trans (heq_of_eq (congrArg Path.val (subst_sumDecode (CubeHom.inst0 n) qRefl.val)))
        ?_
      have hdec : ∀ {p₁ p₂ : (sumCtx2 A.toDepPresheaf B.toDepPresheaf).obj (op ⟨n⟩)} (h : p₁ = p₂)
          {w₁ : (sumCoverDep A.toDepPresheaf B.toDepPresheaf).obj p₁}
          {w₂ : (sumCoverDep A.toDepPresheaf B.toDepPresheaf).obj p₂},
          w₁ ≍ w₂ → (sumDecode w₁).val ≍ (sumDecode w₂).val := by
        rintro _ _ rfl _ _ hw; cases hw; exact HEq.rfl
      refine HEq.trans (hdec (Sigma.ext (Sigma.ext hγ hc) hc) qRefl.at0) ?_
      have hrefl : Path.refl (sumSecondDep A.toDepPresheaf B.toDepPresheaf) (γ := ⟨γ, c⟩) c =
          { val := (Path.refl (sumDep A.toDepPresheaf B.toDepPresheaf) c).val
            at0 := (Path.refl (sumDep A.toDepPresheaf B.toDepPresheaf) c).at0
            at1 := (Path.refl (sumDep A.toDepPresheaf B.toDepPresheaf) c).at1 } :=
        Path.ext (Eq.trans
          (Path.refl_val (sumSecondDep A.toDepPresheaf B.toDepPresheaf) (γ := ⟨γ, c⟩) c)
          (Path.refl_val (sumDep A.toDepPresheaf B.toDepPresheaf) c).symm)
      exact heq_of_eq (by unfold basedDecodeEncodeTm sumEncode; dsimp only; rw [hrefl])
    at1 := by
      have hγ : CubicalSet.restrict (CubeHom.inst1 n) (CubicalSet.restrict (CubeHom.weaken n) γ) =
          γ := by
        rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]
      have hc : (sumDep A.toDepPresheaf B.toDepPresheaf).subst (CubeHom.inst1 n)
          ((sumDep A.toDepPresheaf B.toDepPresheaf).subst (CubeHom.weaken n) c) ≍ c :=
        HEq.trans ((sumDep A.toDepPresheaf B.toDepPresheaf).subst_comp (CubeHom.inst1 n)
          (CubeHom.weaken n) c).symm
          (HEq.trans ((sumDep A.toDepPresheaf B.toDepPresheaf).subst_heq
            (CubeHom.inst_comp_weaken ⊤) rfl HEq.rfl)
            ((sumDep A.toDepPresheaf B.toDepPresheaf).subst_id c))
      refine Path.heq_of_val_heq (A := coverPairDep (sumDep A.toDepPresheaf B.toDepPresheaf))
        (Sigma.ext hγ (pair_heq hγ hc hc)) hc hc ?_
      refine HEq.trans (Path.subst_val_heq (CubeHom.inst1 n) _) ?_
      refine HEq.trans ((sumDecode qRefl.val).subst_val_heq (CubeHom.inst1 n)).symm ?_
      refine HEq.trans (heq_of_eq (congrArg Path.val (subst_sumDecode (CubeHom.inst1 n) qRefl.val)))
        ?_
      have hdec : ∀ {p₁ p₂ : (sumCtx2 A.toDepPresheaf B.toDepPresheaf).obj (op ⟨n⟩)} (h : p₁ = p₂)
          {w₁ : (sumCoverKan A B).obj p₁} {w₂ : (sumCoverKan A B).obj p₂},
          w₁ ≍ w₂ → (sumDecode w₁).val ≍ (sumDecode w₂).val := by
        rintro _ _ rfl _ _ hw; cases hw; exact HEq.rfl
      have hp1 : CubicalSet.restrict (Γ := sumCtx2 A.toDepPresheaf B.toDepPresheaf)
          (CubeHom.inst1 n)
          (CubicalSet.restrict (Γ := sumCtx2 A.toDepPresheaf B.toDepPresheaf)
            (CubeHom.weaken n) ⟨⟨γ, c⟩, c⟩) = ⟨⟨γ, c⟩, c⟩ :=
        Sigma.ext (Sigma.ext hγ hc) hc
      have h1 := hdec hp1 qRefl.at1
      exact HEq.trans h1 (heq_of_eq (congrArg Path.val (sumDecode_reflCode c))) }

/-- `decodeEncode : (p : Path (A ⊎ B) c c') → Path2 (A ⊎ B) (sumDecode (sumEncode p)) p`
via based path induction along `connBasedLine p` and `transportRefl` without regularity
(Section 4.3.3, lines 497–499). -/
def sumDecodeEncode {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) (B : KanType.{u, w} Γ)
    {n : ℕ} {γ : Γ.obj (op ⟨n⟩)} {c c' : (sumDep A.toDepPresheaf B.toDepPresheaf).obj γ}
    (p : Path (sumDep A.toDepPresheaf B.toDepPresheaf) c c') :
    Path2 (sumDep A.toDepPresheaf B.toDepPresheaf) (sumDecode (sumEncode A B p)) p :=
  let res : (decodeEncodeKan A B).obj ⟨⟨γ, (c, c')⟩, p⟩ :=
    (decodeEncodeKan A B).toDepPresheaf.castObj (restrict_inst1_connBasedLine p)
      ((decodeEncodeKan A B).transport (connBasedLine p)
        ((decodeEncodeKan A B).toDepPresheaf.castObj (restrict_inst0_connBasedLine p).symm
          (decodeEncodeBase A B c)))
  { val := (sumDep A.toDepPresheaf B.toDepPresheaf).castObj (by
      change CubicalSet.restrict (CubeHom.weaken (n + 1))
          (CubicalSet.restrict (CubeHom.weaken n) γ) =
        CubicalSet.restrict (CubeHom.weaken2 n) γ
      rw [← CubicalSet.restrict_comp, ← CubeHom.weaken2_eq]) res.val.val
    atL := by
      refine HEq.trans ((sumDep A.toDepPresheaf B.toDepPresheaf).subst_castObj_heq
        (CubeHom.faceL n) _ _) ?_
      refine HEq.trans ((sumDep A.toDepPresheaf B.toDepPresheaf).subst_heq
        (CubeHom.faceL_eq_lift_inst0 n) rfl HEq.rfl) ?_
      refine HEq.trans (Path.subst_val_heq (CubeHom.inst0 n) res.val).symm ?_
      have hval : ∀ {x y : (basedSumPathCtx A.toDepPresheaf B.toDepPresheaf).obj (op ⟨n⟩)}
          (h : x = y) {q₁ : (basedPathKanBase A B).obj x} {q₂ : (basedPathKanBase A B).obj y},
          q₁ ≍ q₂ → q₁.val ≍ q₂.val := by
        rintro _ _ rfl _ _ hq; cases hq; exact HEq.rfl
      exact hval (by
        rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]) res.at0
    atR := by
      refine HEq.trans ((sumDep A.toDepPresheaf B.toDepPresheaf).subst_castObj_heq
        (CubeHom.faceR n) _ _) ?_
      refine HEq.trans ((sumDep A.toDepPresheaf B.toDepPresheaf).subst_heq
        (CubeHom.faceR_eq_lift_inst1 n) rfl HEq.rfl) ?_
      refine HEq.trans (Path.subst_val_heq (CubeHom.inst1 n) res.val).symm ?_
      have hval : ∀ {x y : (basedSumPathCtx A.toDepPresheaf B.toDepPresheaf).obj (op ⟨n⟩)}
          (h : x = y) {q₁ : (basedPathKanBase A B).obj x} {q₂ : (basedPathKanBase A B).obj y},
          q₁ ≍ q₂ → q₁.val ≍ q₂.val := by
        rintro _ _ rfl _ _ hq; cases hq; exact HEq.rfl
      exact hval (by
        rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]) res.at1
    atU := by
      refine HEq.trans ((sumDep A.toDepPresheaf B.toDepPresheaf).subst_castObj_heq
        (CubeHom.faceU n) _ _) ?_
      refine HEq.trans ((sumDep A.toDepPresheaf B.toDepPresheaf).subst_heq
        (CubeHom.faceU_eq_inst0 n) rfl HEq.rfl) ?_
      rw [Path.refl_val]
      exact res.val.at0
    atD := by
      refine HEq.trans ((sumDep A.toDepPresheaf B.toDepPresheaf).subst_castObj_heq
        (CubeHom.faceD n) _ _) ?_
      refine HEq.trans ((sumDep A.toDepPresheaf B.toDepPresheaf).subst_heq
        (CubeHom.faceD_eq_inst1 n) rfl HEq.rfl) ?_
      rw [Path.refl_val]
      exact res.val.at1 }

/-- Naturality of `sumDecodeEncode` under cube substitutions `σ`. -/
theorem subst_sumDecodeEncode {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) (B : KanType.{u, w} Γ)
    {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) {γ : Γ.obj (op ⟨n⟩)}
    {c c' : (sumDep A.toDepPresheaf B.toDepPresheaf).obj γ}
    (p : Path (sumDep A.toDepPresheaf B.toDepPresheaf) c c') :
    (sumDep A.toDepPresheaf B.toDepPresheaf).subst (CubeHom.lift2 σ)
        (sumDecodeEncode A B p).val ≍
      (sumDecodeEncode A B (p.subst σ)).val := by
  unfold sumDecodeEncode
  dsimp only
  refine HEq.trans ((sumDep A.toDepPresheaf B.toDepPresheaf).subst_castObj_heq
    (CubeHom.lift2 σ) _ _) ?_
  refine HEq.symm (HEq.trans ((sumDep A.toDepPresheaf B.toDepPresheaf).castObj_heq _ _) ?_)
  have hval2 : ∀ {x y : (basedSumPathCtx A.toDepPresheaf B.toDepPresheaf).obj (op ⟨m⟩)}
      (h : x = y) {q₁ : (decodeEncodeKan A B).obj x} {q₂ : (decodeEncodeKan A B).obj y},
      q₁ ≍ q₂ → q₁.val.val ≍ q₂.val.val := by
    rintro _ _ rfl _ _ hq; cases hq; exact HEq.rfl
  let res₁ := (decodeEncodeKan A B).toDepPresheaf.castObj (restrict_inst1_connBasedLine p)
    ((decodeEncodeKan A B).transport (connBasedLine p)
      ((decodeEncodeKan A B).toDepPresheaf.castObj (restrict_inst0_connBasedLine p).symm
        (decodeEncodeBase A B c)))
  have hstep : (sumDep A.toDepPresheaf B.toDepPresheaf).subst (CubeHom.lift2 σ) res₁.val.val ≍
      ((decodeEncodeKan A B).subst σ res₁).val.val := by
    have hval1 : ∀ {x y : (basedSumPathCtx A.toDepPresheaf B.toDepPresheaf).obj (op ⟨m + 1⟩)}
        (h : x = y) {q₁ : (basedPathKanBase A B).obj x} {q₂ : (basedPathKanBase A B).obj y},
        q₁ ≍ q₂ → q₁.val ≍ q₂.val := by
      rintro _ _ rfl _ _ hq; cases hq; exact HEq.rfl
    have h1 := hval1 (by
      rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.lift_comp_weaken])
      (Path.subst_val_heq σ res₁)
    refine HEq.symm (HEq.trans h1 ?_)
    refine HEq.trans (Path.subst_val_heq (CubeHom.lift σ) res₁.val) ?_
    exact (sumDep A.toDepPresheaf B.toDepPresheaf).subst_heq (CubeHom.lift2_eq σ).symm rfl HEq.rfl
  refine (HEq.trans hstep ?_).symm
  refine hval2 rfl ?_
  refine HEq.trans ((decodeEncodeKan A B).toDepPresheaf.subst_castObj_heq σ _ _) ?_
  refine HEq.trans ((decodeEncodeKan A B).subst_transport σ (connBasedLine p) _) ?_
  refine HEq.symm (HEq.trans ((decodeEncodeKan A B).toDepPresheaf.castObj_heq _ _) ?_)
  refine ((decodeEncodeKan A B).transport_heq (restrict_lift_connBasedLine σ p) ?_).symm
  refine HEq.trans ((decodeEncodeKan A B).toDepPresheaf.castObj_heq _ _) ?_
  refine HEq.trans ((decodeEncodeKan A B).toDepPresheaf.subst_castObj_heq σ _ _) ?_
  refine HEq.symm (HEq.trans ((decodeEncodeKan A B).toDepPresheaf.castObj_heq _ _) ?_)
  have hctx0 : CubicalSet.restrict (Γ := basedSumPathCtx A.toDepPresheaf B.toDepPresheaf) σ
      ⟨⟨γ, (c, c)⟩, Path.refl (sumDep A.toDepPresheaf B.toDepPresheaf) c⟩ =
      ⟨⟨CubicalSet.restrict σ γ,
        ((sumDep A.toDepPresheaf B.toDepPresheaf).subst σ c,
          (sumDep A.toDepPresheaf B.toDepPresheaf).subst σ c)⟩,
        Path.refl (sumDep A.toDepPresheaf B.toDepPresheaf)
          ((sumDep A.toDepPresheaf B.toDepPresheaf).subst σ c)⟩ := by
    apply Sigma.ext
    · rfl
    · apply Path.heq_of_val_heq rfl HEq.rfl HEq.rfl
      refine HEq.trans ((Path.refl _ c).subst_val_heq σ) ?_
      rw [Path.refl_val, Path.refl_val]
      refine HEq.trans ((sumDep A.toDepPresheaf B.toDepPresheaf).subst_comp
        (CubeHom.lift σ) (CubeHom.weaken n) c).symm ?_
      refine HEq.trans ((sumDep A.toDepPresheaf B.toDepPresheaf).subst_heq
        (CubeHom.lift_comp_weaken σ) rfl HEq.rfl) ?_
      exact (sumDep A.toDepPresheaf B.toDepPresheaf).subst_comp (CubeHom.weaken m) σ c
  refine (Path.heq_of_val_heq (A := basedPathDep A B) hctx0
    (by
      have hc : ∀ {x y : (basedSumPathCtx A.toDepPresheaf B.toDepPresheaf).obj (op ⟨m⟩)}
          (h : x = y), (basedDecodeEncodeTm A B).app x ≍ (basedDecodeEncodeTm A B).app y := by
        rintro _ _ rfl; exact HEq.rfl
      exact hc hctx0)
    (by
      have hc : ∀ {x y : (basedSumPathCtx A.toDepPresheaf B.toDepPresheaf).obj (op ⟨m⟩)}
          (h : x = y), (basedIdTm A B).app x ≍ (basedIdTm A B).app y := by
        rintro _ _ rfl; exact HEq.rfl
      exact hc hctx0) ?_).symm
  refine HEq.trans (Path.subst_val_heq σ _) ?_
  dsimp only [decodeEncodeBase]
  have hcp : CubicalSet.restrict (Γ := coverPairCtx (sumDep A.toDepPresheaf B.toDepPresheaf))
      (CubeHom.lift σ)
      (CubicalSet.restrict (Γ := coverPairCtx (sumDep A.toDepPresheaf B.toDepPresheaf))
        (CubeHom.weaken n) ⟨γ, (c, c)⟩) =
      CubicalSet.restrict (Γ := coverPairCtx (sumDep A.toDepPresheaf B.toDepPresheaf))
        (CubeHom.weaken m)
        ⟨CubicalSet.restrict σ γ,
          ((sumDep A.toDepPresheaf B.toDepPresheaf).subst σ c,
            (sumDep A.toDepPresheaf B.toDepPresheaf).subst σ c)⟩ := by
    rw [← CubicalSet.restrict_comp, CubeHom.lift_comp_weaken, CubicalSet.restrict_comp]; rfl
  refine Path.heq_of_val_heq (A := coverPairDep (sumDep A.toDepPresheaf B.toDepPresheaf)) hcp
    (by
      refine HEq.trans ((sumDep A.toDepPresheaf B.toDepPresheaf).subst_comp
        (CubeHom.lift σ) (CubeHom.weaken n) c).symm ?_
      refine HEq.trans ((sumDep A.toDepPresheaf B.toDepPresheaf).subst_heq
        (CubeHom.lift_comp_weaken σ) rfl HEq.rfl) ?_
      exact (sumDep A.toDepPresheaf B.toDepPresheaf).subst_comp (CubeHom.weaken m) σ c)
    (by
      refine HEq.trans ((sumDep A.toDepPresheaf B.toDepPresheaf).subst_comp
        (CubeHom.lift σ) (CubeHom.weaken n) c).symm ?_
      refine HEq.trans ((sumDep A.toDepPresheaf B.toDepPresheaf).subst_heq
        (CubeHom.lift_comp_weaken σ) rfl HEq.rfl) ?_
      exact (sumDep A.toDepPresheaf B.toDepPresheaf).subst_comp (CubeHom.weaken m) σ c) ?_
  refine HEq.trans (Path.subst_val_heq (CubeHom.lift σ) _) ?_
  refine HEq.trans ((sumDecode _).subst_val_heq (CubeHom.lift σ)).symm ?_
  refine HEq.trans (heq_of_eq (congrArg Path.val (subst_sumDecode (CubeHom.lift σ) _))) ?_
  have hdec : ∀ {p₁ p₂ : (sumCtx2 A.toDepPresheaf B.toDepPresheaf).obj (op ⟨m + 1⟩)}
      (h : p₁ = p₂)
      {w₁ : (sumCoverDep A.toDepPresheaf B.toDepPresheaf).obj p₁}
      {w₂ : (sumCoverDep A.toDepPresheaf B.toDepPresheaf).obj p₂},
      w₁ ≍ w₂ → (sumDecode w₁).val ≍ (sumDecode w₂).val := by
    rintro _ _ rfl _ _ hw; cases hw; exact HEq.rfl
  let x₀ : (sumCtx2 A.toDepPresheaf B.toDepPresheaf).obj (op ⟨n⟩) := ⟨⟨γ, c⟩, c⟩
  have hp2 : CubicalSet.restrict (Γ := sumCtx2 A.toDepPresheaf B.toDepPresheaf) (CubeHom.lift σ)
      (CubicalSet.restrict (Γ := sumCtx2 A.toDepPresheaf B.toDepPresheaf) (CubeHom.weaken n) x₀) =
      CubicalSet.restrict (Γ := sumCtx2 A.toDepPresheaf B.toDepPresheaf) (CubeHom.weaken m)
        (CubicalSet.restrict (Γ := sumCtx2 A.toDepPresheaf B.toDepPresheaf) σ x₀) :=
    Eq.trans (CubicalSet.restrict_comp (CubeHom.lift σ) (CubeHom.weaken n) x₀).symm
      (Eq.trans (congrArg (fun f ↦ CubicalSet.restrict f x₀) (CubeHom.lift_comp_weaken σ))
        (CubicalSet.restrict_comp (CubeHom.weaken m) σ x₀))
  refine hdec hp2 ?_
  exact (sumCoverKan A B).subst_pathJRefl σ (γ := ⟨γ, c⟩) (a := c) (sumReflCode c)
    (d' := sumReflCode ((sumDep A.toDepPresheaf B.toDepPresheaf).subst σ c))
    (heq_of_eq (subst_sumReflCode σ c))

end Papers.arxiv_2511_21209
