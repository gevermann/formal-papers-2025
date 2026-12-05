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

public import Papers.arxiv_2511_21209.TypeFormers

/-!
# Coproduct and Path Kan Type Formers

This module formalizes the remaining two cubical Kan type formers required for Sections 4.2–4.4
of `arXiv:2511.21209`:

## Main definitions

* `Papers.arxiv_2511_21209.KanType.sum`: disjoint union (coproduct) `A ⊎ B` with Yoneda
  tag-constancy `hcomp` and componentwise `transp`.
* `Papers.arxiv_2511_21209.KanType.pathType`: homogeneous path type `Path A a₀ a₁` for
  semantic terms `a₀ a₁ : DepPresheaf.Tm A.toDepPresheaf`, with Kan `hcomp` (on `φ ⊔ ~i ⊔ i`)
  and `transp` (via `A.comp` along `lift (weaken n)`).

## Main results

* `Papers.arxiv_2511_21209.KanType.sum_inl_ne_inr_path` and `sum_inr_ne_inl_path`:
  disjointness of `Sum.inl` and `Sum.inr` in `Path (A.sum B)`.
* `Papers.arxiv_2511_21209.KanType.sum_inl_ne_inr_pathP` and `sum_inr_ne_inl_pathP`:
  disjointness of `Sum.inl` and `Sum.inr` in heterogeneous `PathP (A.sum B)`.
-/

public section

namespace Papers.arxiv_2511_21209

open CategoryTheory Opposite

universe u v w

namespace Path

/-- Two homogeneous paths over equal contexts with heterogeneously equal endpoints and
underlying 1-cubes are heterogeneously equal. -/
theorem heq_of_val_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂)
    {x₁ y₁ : A.obj γ₁} {x₂ y₂ : A.obj γ₂} (hx : x₁ ≍ x₂) (hy : y₁ ≍ y₂)
    {p₁ : Path A x₁ y₁} {p₂ : Path A x₂ y₂} (hval : p₁.val ≍ p₂.val) :
    p₁ ≍ p₂ := by
  subst hγ; cases hx; cases hy
  apply heq_of_eq
  cases p₁; cases p₂
  congr
  exact eq_of_heq hval

end Path

namespace KanType

/-! ### Coproduct Type (`A ⊎ B`) -/

/-- Underlying dependent presheaf of the coproduct `A ⊎ B`. -/
@[expose]
def sumDep {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ)
    (B : DepPresheaf.{u, w} Γ) : DepPresheaf.{u, max v w} Γ where
  obj γ := A.obj γ ⊕ B.obj γ
  subst {_ _} σ {_}
    | Sum.inl a => Sum.inl (A.subst σ a)
    | Sum.inr b => Sum.inr (B.subst σ b)
  subst_id {n} {γ} x := by
    refine heq_of_eqRec_eq (congrArg (fun g ↦ A.obj g ⊕ B.obj g) (CubicalSet.restrict_id γ)) ?_
    have h1 : ∀ {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂) (a₁ : A.obj γ₁) (a₂ : A.obj γ₂),
        a₁ ≍ a₂ →
        (congrArg (fun g ↦ A.obj g ⊕ B.obj g) hγ ▸ (Sum.inl a₁ : A.obj γ₁ ⊕ B.obj γ₁)) =
          Sum.inl a₂ := by
      rintro _ _ rfl _ _ ha; cases eq_of_heq ha; rfl
    have h2 : ∀ {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂) (b₁ : B.obj γ₁) (b₂ : B.obj γ₂),
        b₁ ≍ b₂ →
        (congrArg (fun g ↦ A.obj g ⊕ B.obj g) hγ ▸ (Sum.inr b₁ : A.obj γ₁ ⊕ B.obj γ₁)) =
          Sum.inr b₂ := by
      rintro _ _ rfl _ _ hb; cases eq_of_heq hb; rfl
    cases x with
    | inl a => exact h1 (CubicalSet.restrict_id γ) _ _ (A.subst_id a)
    | inr b => exact h2 (CubicalSet.restrict_id γ) _ _ (B.subst_id b)
  subst_comp {k m n} τ σ {γ} x := by
    refine heq_of_eqRec_eq
      (congrArg (fun g ↦ A.obj g ⊕ B.obj g) (CubicalSet.restrict_comp τ σ γ)) ?_
    have h1 : ∀ {γ₁ γ₂ : Γ.obj (op ⟨k⟩)} (hγ : γ₁ = γ₂) (a₁ : A.obj γ₁) (a₂ : A.obj γ₂),
        a₁ ≍ a₂ →
        (congrArg (fun g ↦ A.obj g ⊕ B.obj g) hγ ▸ (Sum.inl a₁ : A.obj γ₁ ⊕ B.obj γ₁)) =
          Sum.inl a₂ := by
      rintro _ _ rfl _ _ ha; cases eq_of_heq ha; rfl
    have h2 : ∀ {γ₁ γ₂ : Γ.obj (op ⟨k⟩)} (hγ : γ₁ = γ₂) (b₁ : B.obj γ₁) (b₂ : B.obj γ₂),
        b₁ ≍ b₂ →
        (congrArg (fun g ↦ A.obj g ⊕ B.obj g) hγ ▸ (Sum.inr b₁ : A.obj γ₁ ⊕ B.obj γ₁)) =
          Sum.inr b₂ := by
      rintro _ _ rfl _ _ hb; cases eq_of_heq hb; rfl
    cases x with
    | inl a => exact h1 (CubicalSet.restrict_comp τ σ γ) _ _ (A.subst_comp τ σ a)
    | inr b => exact h2 (CubicalSet.restrict_comp τ σ γ) _ _ (B.subst_comp τ σ b)

private def sumTag {α : Type v} {β : Type w} : α ⊕ β → Bool
  | Sum.inl _ => false
  | Sum.inr _ => true

private theorem sumTag_subst {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n)
    {γ : Γ.obj (op ⟨n⟩)} (x : (sumDep A B).obj γ) :
    sumTag ((sumDep A B).subst σ x) = sumTag x := by
  cases x <;> rfl

private theorem sumTag_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {n : ℕ} {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂)
    {x₁ : (sumDep A B).obj γ₁} {x₂ : (sumDep A B).obj γ₂} (hx : x₁ ≍ x₂) :
    sumTag x₁ = sumTag x₂ := by
  subst hγ; cases hx; rfl

private theorem sumTube_tag_eq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {n : ℕ} {γ : Γ.obj (op ⟨n⟩)} {φ : FreeDeMorgan n}
    (u : PartialTube (sumDep A B) γ φ) (x₀ : (sumDep A B).obj γ)
    (hagree : ∀ {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤),
      (sumDep A B).subst σ x₀ = u.app σ ⊥ h)
    {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (r : FreeDeMorgan m)
    (h : CubeHom.eval σ φ = ⊤) :
    sumTag (u.app σ r h) = sumTag x₀ := by
  have hw : CubeHom.eval (CubeHom.weaken m ≫ σ) φ = ⊤ := by
    rw [CubeHom.eval_comp, h, CubeHom.eval_top]
  let y := u.app (CubeHom.weaken m ≫ σ) (FreeDeMorgan.var (Fin.last m)) hw
  have hy_r : sumTag y = sumTag (u.app σ r h) := by
    have hn := u.natural (CubeHom.inst r) (CubeHom.weaken m ≫ σ) (FreeDeMorgan.var (Fin.last m)) hw
    have hcomp : CubeHom.inst r ≫ CubeHom.weaken m ≫ σ = σ := by
      rw [← Category.assoc, CubeHom.inst_comp_weaken, Category.id_comp]
    have h1 := HEq.trans hn (u.app_heq hcomp (CubeHom.inst_eval_last r) _ h)
    rw [← sumTag_subst (CubeHom.inst r) y]
    exact sumTag_heq (by rw [← CubicalSet.restrict_comp, hcomp]) h1
  have hy_0 : sumTag y = sumTag (u.app σ ⊥ h) := by
    have hn := u.natural (CubeHom.inst0 m) (CubeHom.weaken m ≫ σ)
      (FreeDeMorgan.var (Fin.last m)) hw
    have hcomp : CubeHom.inst0 m ≫ CubeHom.weaken m ≫ σ = σ := by
      rw [← Category.assoc, CubeHom.inst_comp_weaken, Category.id_comp]
    have h1 := HEq.trans hn (u.app_heq hcomp (CubeHom.inst_eval_last ⊥) _ h)
    rw [← sumTag_subst (CubeHom.inst0 m) y]
    exact sumTag_heq (by rw [← CubicalSet.restrict_comp, hcomp]) h1
  rw [← hy_r, hy_0, ← hagree σ h, sumTag_subst]

private def sumUnwrapLeft {α : Type v} {β : Type w} : (x : α ⊕ β) → sumTag x = false → α
  | Sum.inl a, _ => a
  | Sum.inr _, h => absurd h.symm Bool.false_ne_true

private def sumUnwrapRight {α : Type v} {β : Type w} : (x : α ⊕ β) → sumTag x = true → β
  | Sum.inl _, h => absurd h Bool.false_ne_true
  | Sum.inr b, _ => b

private theorem sum_inl_unwrapLeft {α : Type v} {β : Type w} (x : α ⊕ β) (h : sumTag x = false) :
    Sum.inl (sumUnwrapLeft x h) = x := by
  cases x with
  | inl a => rfl
  | inr _ => exact absurd h.symm Bool.false_ne_true

private theorem sum_inr_unwrapRight {α : Type v} {β : Type w} (x : α ⊕ β) (h : sumTag x = true) :
    Sum.inr (sumUnwrapRight x h) = x := by
  cases x with
  | inl _ => exact absurd h Bool.false_ne_true
  | inr b => rfl

private theorem sum_inl_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {n : ℕ} {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂)
    {a₁ : A.obj γ₁} {a₂ : A.obj γ₂} (ha : a₁ ≍ a₂) :
    (Sum.inl a₁ : (sumDep A B).obj γ₁) ≍ (Sum.inl a₂ : (sumDep A B).obj γ₂) := by
  subst hγ; cases ha; exact HEq.rfl

private theorem sum_inr_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {n : ℕ} {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂)
    {b₁ : B.obj γ₁} {b₂ : B.obj γ₂} (hb : b₁ ≍ b₂) :
    (Sum.inr b₁ : (sumDep A B).obj γ₁) ≍ (Sum.inr b₂ : (sumDep A B).obj γ₂) := by
  subst hγ; cases hb; exact HEq.rfl

private theorem sumUnwrapLeft_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {n : ℕ} {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂)
    {x₁ : (sumDep A B).obj γ₁} {x₂ : (sumDep A B).obj γ₂} (hx : x₁ ≍ x₂)
    (h₁ : sumTag x₁ = false) (h₂ : sumTag x₂ = false) :
    sumUnwrapLeft x₁ h₁ ≍ sumUnwrapLeft x₂ h₂ := by
  subst hγ; cases hx; exact HEq.rfl

private theorem sumUnwrapRight_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {n : ℕ} {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂)
    {x₁ : (sumDep A B).obj γ₁} {x₂ : (sumDep A B).obj γ₂} (hx : x₁ ≍ x₂)
    (h₁ : sumTag x₁ = true) (h₂ : sumTag x₂ = true) :
    sumUnwrapRight x₁ h₁ ≍ sumUnwrapRight x₂ h₂ := by
  subst hγ; cases hx; exact HEq.rfl

private def sumLeftTube {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {n : ℕ} {γ : Γ.obj (op ⟨n⟩)} {φ : FreeDeMorgan n}
    (u : PartialTube (sumDep A B) γ φ) (a₀ : A.obj γ)
    (hagree : ∀ {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤),
      (sumDep A B).subst σ (Sum.inl a₀) = u.app σ ⊥ h) :
    PartialTube A γ φ where
  app σ r h := sumUnwrapLeft (u.app σ r h) (sumTube_tag_eq u (Sum.inl a₀) hagree σ r h)
  natural τ σ r h := by
    have htag := sumTube_tag_eq u (Sum.inl a₀) hagree σ r h
    have hinl := sum_inl_unwrapLeft (u.app σ r h) htag
    have hn := u.natural τ σ r h
    rw [← hinl] at hn
    have hsub : (sumDep A B).subst τ (Sum.inl (sumUnwrapLeft (u.app σ r h) htag)) =
        Sum.inl (A.subst τ (sumUnwrapLeft (u.app σ r h) htag)) := rfl
    rw [hsub] at hn
    exact sumUnwrapLeft_heq (CubicalSet.restrict_comp τ σ γ).symm hn rfl _

private def sumRightTube {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {n : ℕ} {γ : Γ.obj (op ⟨n⟩)} {φ : FreeDeMorgan n}
    (u : PartialTube (sumDep A B) γ φ) (b₀ : B.obj γ)
    (hagree : ∀ {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤),
      (sumDep A B).subst σ (Sum.inr b₀) = u.app σ ⊥ h) :
    PartialTube B γ φ where
  app σ r h := sumUnwrapRight (u.app σ r h) (sumTube_tag_eq u (Sum.inr b₀) hagree σ r h)
  natural τ σ r h := by
    have htag := sumTube_tag_eq u (Sum.inr b₀) hagree σ r h
    have hinr := sum_inr_unwrapRight (u.app σ r h) htag
    have hn := u.natural τ σ r h
    rw [← hinr] at hn
    have hsub : (sumDep A B).subst τ (Sum.inr (sumUnwrapRight (u.app σ r h) htag)) =
        Sum.inr (B.subst τ (sumUnwrapRight (u.app σ r h) htag)) := rfl
    rw [hsub] at hn
    exact sumUnwrapRight_heq (CubicalSet.restrict_comp τ σ γ).symm hn rfl _

private theorem sumLeftTube_agree {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {n : ℕ} {γ : Γ.obj (op ⟨n⟩)} {φ : FreeDeMorgan n}
    (u : PartialTube (sumDep A B) γ φ) (a₀ : A.obj γ)
    (hagree : ∀ {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤),
      (sumDep A B).subst σ (Sum.inl a₀) = u.app σ ⊥ h)
    {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤) :
    A.subst σ a₀ = (sumLeftTube u a₀ hagree).app σ ⊥ h :=
  eq_of_heq (sumUnwrapLeft_heq rfl (heq_of_eq (hagree σ h)) rfl _)

private theorem sumRightTube_agree {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {n : ℕ} {γ : Γ.obj (op ⟨n⟩)} {φ : FreeDeMorgan n}
    (u : PartialTube (sumDep A B) γ φ) (b₀ : B.obj γ)
    (hagree : ∀ {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤),
      (sumDep A B).subst σ (Sum.inr b₀) = u.app σ ⊥ h)
    {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤) :
    B.subst σ b₀ = (sumRightTube u b₀ hagree).app σ ⊥ h :=
  eq_of_heq (sumUnwrapRight_heq rfl (heq_of_eq (hagree σ h)) rfl _)

/-- Homogeneous composition `hcomp` for `A ⊎ B`. -/
def sumHcomp {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) (B : KanType.{u, w} Γ) {n : ℕ}
    (γ : Γ.obj (op ⟨n⟩)) (φ : FreeDeMorgan n)
    (u : PartialTube (sumDep A.toDepPresheaf B.toDepPresheaf) γ φ) :
    (x₀ : (sumDep A.toDepPresheaf B.toDepPresheaf).obj γ) →
    (∀ {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤),
      (sumDep A.toDepPresheaf B.toDepPresheaf).subst σ x₀ = u.app σ ⊥ h) →
    (sumDep A.toDepPresheaf B.toDepPresheaf).obj γ
  | Sum.inl a₀, hagree =>
      Sum.inl (A.hcomp γ φ (sumLeftTube u a₀ hagree) a₀ (sumLeftTube_agree u a₀ hagree))
  | Sum.inr b₀, hagree =>
      Sum.inr (B.hcomp γ φ (sumRightTube u b₀ hagree) b₀ (sumRightTube_agree u b₀ hagree))

/-- Boundary law for `sumHcomp` when `φ = ⊤`. -/
theorem sumHcomp_eq {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) (B : KanType.{u, w} Γ) {n : ℕ}
    (γ : Γ.obj (op ⟨n⟩)) (φ : FreeDeMorgan n)
    (u : PartialTube (sumDep A.toDepPresheaf B.toDepPresheaf) γ φ)
    (x₀ : (sumDep A.toDepPresheaf B.toDepPresheaf).obj γ)
    (hagree : ∀ {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤),
      (sumDep A.toDepPresheaf B.toDepPresheaf).subst σ x₀ = u.app σ ⊥ h)
    (hφ : φ = ⊤) :
    sumHcomp A B γ φ u x₀ hagree ≍
      u.app (𝟙 (CubeCat.mk n)) ⊤ (by rw [CubeHom.eval_id, hφ]) := by
  cases x₀ with
  | inl a₀ =>
      unfold sumHcomp
      have h1 := A.hcomp_eq γ φ (sumLeftTube u a₀ hagree) a₀ (sumLeftTube_agree u a₀ hagree) hφ
      refine HEq.trans (sum_inl_heq (CubicalSet.restrict_id γ).symm h1) ?_
      exact heq_of_eq (sum_inl_unwrapLeft _ _)
  | inr b₀ =>
      unfold sumHcomp
      have h1 := B.hcomp_eq γ φ (sumRightTube u b₀ hagree) b₀ (sumRightTube_agree u b₀ hagree) hφ
      refine HEq.trans (sum_inr_heq (CubicalSet.restrict_id γ).symm h1) ?_
      exact heq_of_eq (sum_inr_unwrapRight _ _)

/-- Naturality of `sumHcomp` under cube substitutions `τ`. -/
theorem subst_sumHcomp {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) (B : KanType.{u, w} Γ)
    {m n : ℕ} (τ : CubeCat.mk m ⟶ CubeCat.mk n) (γ : Γ.obj (op ⟨n⟩)) (φ : FreeDeMorgan n)
    (u : PartialTube (sumDep A.toDepPresheaf B.toDepPresheaf) γ φ)
    (x₀ : (sumDep A.toDepPresheaf B.toDepPresheaf).obj γ)
    (hagree : ∀ {k : ℕ} (σ : CubeCat.mk k ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤),
      (sumDep A.toDepPresheaf B.toDepPresheaf).subst σ x₀ = u.app σ ⊥ h) :
    (sumDep A.toDepPresheaf B.toDepPresheaf).subst τ (sumHcomp A B γ φ u x₀ hagree) =
      sumHcomp A B (CubicalSet.restrict τ γ) (CubeHom.eval τ φ) (u.reindex τ)
        ((sumDep A.toDepPresheaf B.toDepPresheaf).subst τ x₀)
        (fun {k} σ h ↦ eq_of_heq (by
          refine HEq.trans ((sumDep A.toDepPresheaf B.toDepPresheaf).subst_comp σ τ x₀).symm ?_
          refine HEq.trans (heq_of_eq (hagree (σ ≫ τ) (by rwa [CubeHom.eval_comp]))) ?_
          exact (PartialTube.reindex_app_heq u τ σ ⊥ h).symm)) := by
  cases x₀ with
  | inl a₀ =>
      dsimp only [sumDep, sumHcomp]
      apply congrArg Sum.inl
      rw [A.subst_hcomp τ γ φ (sumLeftTube u a₀ hagree) a₀ (sumLeftTube_agree u a₀ hagree)]
      apply eq_of_heq
      refine A.hcomp_heq rfl rfl ?_ HEq.rfl _ _
      apply heq_of_eq
      apply PartialTube.ext
      funext k σ r h
      apply eq_of_heq
      refine HEq.trans (PartialTube.reindex_app_heq (sumLeftTube u a₀ hagree) τ σ r h) ?_
      exact sumUnwrapLeft_heq (CubicalSet.restrict_comp σ τ γ)
        (PartialTube.reindex_app_heq u τ σ r h).symm _ _
  | inr b₀ =>
      dsimp only [sumDep, sumHcomp]
      apply congrArg Sum.inr
      rw [B.subst_hcomp τ γ φ (sumRightTube u b₀ hagree) b₀ (sumRightTube_agree u b₀ hagree)]
      apply eq_of_heq
      refine B.hcomp_heq rfl rfl ?_ HEq.rfl _ _
      apply heq_of_eq
      apply PartialTube.ext
      funext k σ r h
      apply eq_of_heq
      refine HEq.trans (PartialTube.reindex_app_heq (sumRightTube u b₀ hagree) τ σ r h) ?_
      exact sumUnwrapRight_heq (CubicalSet.restrict_comp σ τ γ)
        (PartialTube.reindex_app_heq u τ σ r h).symm _ _

/-- Transport `transp` for `A ⊎ B` (componentwise). -/
def sumTransp {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) (B : KanType.{u, w} Γ) {n : ℕ}
    (γ : Γ.obj (op ⟨n + 1⟩)) (φ : FreeDeMorgan n) (hconst : LineConst Γ γ φ) :
    (sumDep A.toDepPresheaf B.toDepPresheaf).obj (CubicalSet.restrict (CubeHom.inst0 n) γ) →
    (sumDep A.toDepPresheaf B.toDepPresheaf).obj (CubicalSet.restrict (CubeHom.inst1 n) γ)
  | Sum.inl a₀ => Sum.inl (A.transp γ φ hconst a₀)
  | Sum.inr b₀ => Sum.inr (B.transp γ φ hconst b₀)

/-- Boundary law for `sumTransp` when `φ = ⊤`. -/
theorem sumTransp_eq {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) (B : KanType.{u, w} Γ) {n : ℕ}
    (γ : Γ.obj (op ⟨n + 1⟩)) (φ : FreeDeMorgan n) (hconst : LineConst Γ γ φ)
    (x₀ : (sumDep A.toDepPresheaf B.toDepPresheaf).obj (CubicalSet.restrict (CubeHom.inst0 n) γ))
    (hφ : φ = ⊤) :
    sumTransp A B γ φ hconst x₀ ≍ x₀ := by
  cases x₀ with
  | inl a₀ => exact sum_inl_heq (hconst.inst1_eq_inst0 hφ) (A.transp_eq γ φ hconst a₀ hφ)
  | inr b₀ => exact sum_inr_heq (hconst.inst1_eq_inst0 hφ) (B.transp_eq γ φ hconst b₀ hφ)

/-- Naturality of `sumTransp` under cube substitutions `τ`. -/
theorem subst_sumTransp {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) (B : KanType.{u, w} Γ)
    {m n : ℕ} (τ : CubeCat.mk m ⟶ CubeCat.mk n) (γ : Γ.obj (op ⟨n + 1⟩)) (φ : FreeDeMorgan n)
    (hconst : LineConst Γ γ φ)
    (x₀ : (sumDep A.toDepPresheaf B.toDepPresheaf).obj (CubicalSet.restrict (CubeHom.inst0 n) γ)) :
    (sumDep A.toDepPresheaf B.toDepPresheaf).subst τ (sumTransp A B γ φ hconst x₀) ≍
      sumTransp A B (CubicalSet.restrict (CubeHom.lift τ) γ) (CubeHom.eval τ φ)
        (hconst.reindex τ)
        ((sumDep A.toDepPresheaf B.toDepPresheaf).castObj (by
          rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.inst_comp_lift,
            CubeHom.comp_inst, CubeHom.eval_bot])
          ((sumDep A.toDepPresheaf B.toDepPresheaf).subst τ x₀)) := by
  have hctx1 : CubicalSet.restrict τ (CubicalSet.restrict (CubeHom.inst1 n) γ) =
      CubicalSet.restrict (CubeHom.inst1 m) (CubicalSet.restrict (CubeHom.lift τ) γ) := by
    rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.inst_comp_lift,
      CubeHom.comp_inst, CubeHom.eval_top]
  have hcast_inl : ∀ {γ₁ γ₂ : Γ.obj (op ⟨m⟩)} (hγ : γ₁ = γ₂) (a : A.obj γ₁),
      (sumDep A.toDepPresheaf B.toDepPresheaf).castObj hγ (Sum.inl a) =
        Sum.inl (A.toDepPresheaf.castObj hγ a) := by
    rintro _ _ rfl a
    rw [eq_of_heq ((sumDep A.toDepPresheaf B.toDepPresheaf).castObj_heq rfl (Sum.inl a)),
      eq_of_heq (A.toDepPresheaf.castObj_heq rfl a)]
  have hcast_inr : ∀ {γ₁ γ₂ : Γ.obj (op ⟨m⟩)} (hγ : γ₁ = γ₂) (b : B.obj γ₁),
      (sumDep A.toDepPresheaf B.toDepPresheaf).castObj hγ (Sum.inr b) =
        Sum.inr (B.toDepPresheaf.castObj hγ b) := by
    rintro _ _ rfl b
    rw [eq_of_heq ((sumDep A.toDepPresheaf B.toDepPresheaf).castObj_heq rfl (Sum.inr b)),
      eq_of_heq (B.toDepPresheaf.castObj_heq rfl b)]
  cases x₀ with
  | inl a₀ =>
      change Sum.inl (A.subst τ (A.transp γ φ hconst a₀)) ≍
        sumTransp A B (CubicalSet.restrict (CubeHom.lift τ) γ) (CubeHom.eval τ φ)
          (hconst.reindex τ)
          ((sumDep A.toDepPresheaf B.toDepPresheaf).castObj _ (Sum.inl (A.subst τ a₀)))
      rw [hcast_inl]
      exact sum_inl_heq hctx1 (A.subst_transp τ γ φ hconst a₀)
  | inr b₀ =>
      change Sum.inr (B.subst τ (B.transp γ φ hconst b₀)) ≍
        sumTransp A B (CubicalSet.restrict (CubeHom.lift τ) γ) (CubeHom.eval τ φ)
          (hconst.reindex τ)
          ((sumDep A.toDepPresheaf B.toDepPresheaf).castObj _ (Sum.inr (B.subst τ b₀)))
      rw [hcast_inr]
      exact sum_inr_heq hctx1 (B.subst_transp τ γ φ hconst b₀)

/-- Coproduct (disjoint union) Kan type `A ⊎ B`. -/
@[expose]
def sum {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) (B : KanType.{u, w} Γ) :
    KanType.{u, max v w} Γ where
  toDepPresheaf := sumDep A.toDepPresheaf B.toDepPresheaf
  hcomp := sumHcomp A B
  hcomp_eq := sumHcomp_eq A B
  subst_hcomp := subst_sumHcomp A B
  transp := sumTransp A B
  transp_eq := sumTransp_eq A B
  subst_transp := subst_sumTransp A B

/-- Disjointness of coproduct constructors: there is no path from `Sum.inl a` to `Sum.inr b`. -/
theorem sum_inl_ne_inr_path {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {n : ℕ} {γ : Γ.obj (op ⟨n⟩)}
    {a : A.obj γ} {b : B.obj γ} (p : Path (sumDep A B) (Sum.inl a) (Sum.inr b)) : False := by
  have hγ0 : CubicalSet.restrict (CubeHom.inst0 n) (CubicalSet.restrict (CubeHom.weaken n) γ) =
      γ := by
    rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]
  have hγ1 : CubicalSet.restrict (CubeHom.inst1 n) (CubicalSet.restrict (CubeHom.weaken n) γ) =
      γ := by
    rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]
  have h0 : sumTag p.val = false := by
    rw [← sumTag_subst (CubeHom.inst0 n) p.val]
    exact sumTag_heq hγ0 p.at0
  have h1 : sumTag p.val = true := by
    rw [← sumTag_subst (CubeHom.inst1 n) p.val]
    exact sumTag_heq hγ1 p.at1
  exact Bool.false_ne_true (h0.symm.trans h1)

/-- Disjointness of coproduct constructors: there is no path from `Sum.inr b` to `Sum.inl a`. -/
theorem sum_inr_ne_inl_path {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {n : ℕ} {γ : Γ.obj (op ⟨n⟩)}
    {b : B.obj γ} {a : A.obj γ} (p : Path (sumDep A B) (Sum.inr b) (Sum.inl a)) : False :=
  sum_inl_ne_inr_path p.symm

/-- Disjointness of coproduct constructors for heterogeneous paths `PathP` as well. -/
theorem sum_inl_ne_inr_pathP {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {n : ℕ} {γ : Γ.obj (op ⟨n + 1⟩)}
    {a : A.obj (CubicalSet.restrict (CubeHom.inst0 n) γ)}
    {b : B.obj (CubicalSet.restrict (CubeHom.inst1 n) γ)}
    (p : PathP (sumDep A B) γ (Sum.inl a) (Sum.inr b)) : False := by
  have h0 : sumTag p.val = false := by
    rw [← sumTag_subst (CubeHom.inst0 n) p.val, p.at0]; rfl
  have h1 : sumTag p.val = true := by
    rw [← sumTag_subst (CubeHom.inst1 n) p.val, p.at1]; rfl
  exact Bool.false_ne_true (h0.symm.trans h1)

/-- Disjointness of coproduct constructors for heterogeneous paths `PathP` (`inr` to `inl`). -/
theorem sum_inr_ne_inl_pathP {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{u, w} Γ} {n : ℕ} {γ : Γ.obj (op ⟨n + 1⟩)}
    {b : B.obj (CubicalSet.restrict (CubeHom.inst0 n) γ)}
    {a : A.obj (CubicalSet.restrict (CubeHom.inst1 n) γ)}
    (p : PathP (sumDep A B) γ (Sum.inr b) (Sum.inl a)) : False := by
  have h0 : sumTag p.val = true := by
    rw [← sumTag_subst (CubeHom.inst0 n) p.val, p.at0]; rfl
  have h1 : sumTag p.val = false := by
    rw [← sumTag_subst (CubeHom.inst1 n) p.val, p.at1]; rfl
  exact Bool.false_ne_true (h1.symm.trans h0)

/-! ### Path Kan Type (`Path A a₀ a₁`) -/

/-- Underlying dependent presheaf of `Path A a₀ a₁` for semantic terms `a₀ a₁ : Tm A`. -/
@[expose]
def pathDep {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ)
    (a₀ a₁ : DepPresheaf.Tm A) : DepPresheaf.{u, v} Γ where
  obj γ := Path A (a₀.app γ) (a₁.app γ)
  subst {_ _} σ {γ} p :=
    { val := (p.subst σ).val
      at0 := by rw [← a₀.natural σ γ]; exact (p.subst σ).at0
      at1 := by rw [← a₁.natural σ γ]; exact (p.subst σ).at1 }
  subst_id {n} {γ} p := by
    refine Path.heq_of_val_heq (CubicalSet.restrict_id γ) ?_ ?_ ?_
    · rw [← a₀.natural (𝟙 (CubeCat.mk n)) γ]; exact A.subst_id (a₀.app γ)
    · rw [← a₁.natural (𝟙 (CubeCat.mk n)) γ]; exact A.subst_id (a₁.app γ)
    · refine HEq.trans (p.subst_val_heq (𝟙 (CubeCat.mk n))) ?_
      exact HEq.trans (A.subst_heq (CubeHom.lift_id n) rfl HEq.rfl) (A.subst_id p.val)
  subst_comp {k m n} τ σ {γ} p := by
    refine Path.heq_of_val_heq (CubicalSet.restrict_comp τ σ γ) ?_ ?_ ?_
    · rw [← a₀.natural (τ ≫ σ) γ, ← a₀.natural τ (CubicalSet.restrict σ γ), ← a₀.natural σ γ]
      exact A.subst_comp τ σ (a₀.app γ)
    · rw [← a₁.natural (τ ≫ σ) γ, ← a₁.natural τ (CubicalSet.restrict σ γ), ← a₁.natural σ γ]
      exact A.subst_comp τ σ (a₁.app γ)
    · refine HEq.trans (p.subst_val_heq (τ ≫ σ)) ?_
      refine HEq.trans (A.subst_heq (CubeHom.lift_comp τ σ) rfl HEq.rfl) ?_
      refine HEq.trans (A.subst_comp (CubeHom.lift τ) (CubeHom.lift σ) p.val) ?_
      refine HEq.symm (HEq.trans (Path.subst_val_heq τ _) ?_)
      have hγ' : CubicalSet.restrict (CubeHom.weaken m) (CubicalSet.restrict σ γ) =
          CubicalSet.restrict (CubeHom.lift σ) (CubicalSet.restrict (CubeHom.weaken n) γ) := by
        rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.lift_comp_weaken]
      exact A.subst_heq rfl hγ' (p.subst_val_heq σ)

private def pathEndpointsTube {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ)
    (a₀ a₁ : DepPresheaf.Tm A) {n : ℕ} (γ : Γ.obj (op ⟨n⟩)) :
    PartialTube A (CubicalSet.restrict (CubeHom.weaken n) γ)
      ((FreeDeMorgan.var (Fin.last n))ᶜ ⊔ FreeDeMorgan.var (Fin.last n)) :=
  PartialTube.or
    { app := fun σ _ _ ↦
        A.castObj (CubicalSet.restrict_comp σ (CubeHom.weaken n) γ)
          (A.subst (σ ≫ CubeHom.weaken n) (a₀.app γ))
      natural := fun τ σ _ _ ↦ by
        refine HEq.trans (A.subst_castObj_heq τ _ _) ?_
        refine HEq.trans (A.subst_comp τ (σ ≫ CubeHom.weaken n) (a₀.app γ)).symm ?_
        refine HEq.symm (HEq.trans (A.castObj_heq _ _) ?_)
        exact A.subst_heq (Category.assoc τ σ (CubeHom.weaken n)) rfl HEq.rfl }
    { app := fun σ _ _ ↦
        A.castObj (CubicalSet.restrict_comp σ (CubeHom.weaken n) γ)
          (A.subst (σ ≫ CubeHom.weaken n) (a₁.app γ))
      natural := fun τ σ _ _ ↦ by
        refine HEq.trans (A.subst_castObj_heq τ _ _) ?_
        refine HEq.trans (A.subst_comp τ (σ ≫ CubeHom.weaken n) (a₁.app γ)).symm ?_
        refine HEq.symm (HEq.trans (A.castObj_heq _ _) ?_)
        exact A.subst_heq (Category.assoc τ σ (CubeHom.weaken n)) rfl HEq.rfl }
    (fun σ _ h₁ h₂ ↦ by
      rw [CubeHom.eval_compl, CubeHom.eval_var, DeMorganAlgebra.compl_eq_top_iff] at h₁
      rw [CubeHom.eval_var] at h₂
      exact absurd (h₁.symm.trans h₂) (FreeDeMorgan.bot_ne_top _))

private def pathHcompTube {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ)
    (a₀ a₁ : DepPresheaf.Tm A) {n : ℕ} (γ : Γ.obj (op ⟨n⟩)) (φ : FreeDeMorgan n)
    (u : PartialTube (pathDep A a₀ a₁) γ φ) :
    PartialTube A (CubicalSet.restrict (CubeHom.weaken n) γ)
      (CubeHom.eval (CubeHom.weaken n) φ ⊔
        ((FreeDeMorgan.var (Fin.last n))ᶜ ⊔ FreeDeMorgan.var (Fin.last n))) :=
  PartialTube.or
    { app := fun {m} σ r h ↦
        A.castObj (by rw [CubicalSet.restrict_id, CubicalSet.restrict_comp])
          ((u.app (σ ≫ CubeHom.weaken n) r (by rwa [CubeHom.eval_comp])).evalAt
            (𝟙 (CubeCat.mk m)) (σ.toFun (Fin.last n)))
      natural := fun {k m} τ σ r h ↦ by
        refine HEq.trans (A.subst_castObj_heq τ _ _) ?_
        refine HEq.trans (Path.subst_evalAt _ τ (𝟙 (CubeCat.mk m)) (σ.toFun (Fin.last n))) ?_
        refine HEq.symm (HEq.trans (A.castObj_heq _ _) ?_)
        refine HEq.trans (Path.evalAt_heq_subst _ _ _) ?_
        refine HEq.symm (HEq.trans (Path.evalAt_heq_subst _ _ _) ?_)
        have hσw : CubeHom.eval (σ ≫ CubeHom.weaken n) φ = ⊤ := by rwa [CubeHom.eval_comp]
        have hτσw : CubeHom.eval ((τ ≫ σ) ≫ CubeHom.weaken n) φ = ⊤ := by
          rw [Category.assoc, CubeHom.eval_comp, hσw, CubeHom.eval_top]
        have hn := u.natural τ (σ ≫ CubeHom.weaken n) r hσw
        have hval : ∀ {γ₁ γ₂ : Γ.obj (op ⟨k⟩)} (hγ : γ₁ = γ₂)
            {p₁ : Path A (a₀.app γ₁) (a₁.app γ₁)} {p₂ : Path A (a₀.app γ₂) (a₁.app γ₂)},
            p₁ ≍ p₂ → p₁.val ≍ p₂.val := by
          rintro _ _ rfl _ _ hp; cases hp; exact HEq.rfl
        have hv := hval (CubicalSet.restrict_comp τ (σ ≫ CubeHom.weaken n) γ).symm hn
        have hv' : A.subst (CubeHom.lift τ) (u.app (σ ≫ CubeHom.weaken n) r hσw).val ≍
            (u.app ((τ ≫ σ) ≫ CubeHom.weaken n) (CubeHom.eval τ r) hτσw).val := by
          refine HEq.trans (Path.subst_val_heq τ (u.app (σ ≫ CubeHom.weaken n) r hσw)).symm ?_
          refine HEq.trans hv ?_
          exact hval (by rw [Category.assoc])
            (u.app_heq (Category.assoc τ σ (CubeHom.weaken n)).symm rfl _ _)
        have hsnoc : CubeHom.snoc (τ ≫ 𝟙 (CubeCat.mk m))
            (CubeHom.eval τ (σ.toFun (Fin.last n))) =
            CubeHom.snoc (𝟙 (CubeCat.mk k)) ((τ ≫ σ).toFun (Fin.last n)) ≫ CubeHom.lift τ := by
          rw [CubeHom.snoc_comp_lift, Category.id_comp, Category.comp_id, CubeHom.comp_toFun]
        refine HEq.trans (A.subst_heq hsnoc rfl HEq.rfl) ?_
        refine HEq.trans (A.subst_comp
          (CubeHom.snoc (𝟙 (CubeCat.mk k)) ((τ ≫ σ).toFun (Fin.last n)))
          (CubeHom.lift τ) _) ?_
        exact A.subst_heq rfl (by
          rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.lift_comp_weaken,
            ← CubicalSet.restrict_comp, Category.assoc, Category.assoc]) hv' }
    (pathEndpointsTube A a₀ a₁ γ)
    (fun {m} σ r h₁ h₂ ↦ by
      unfold pathEndpointsTube
      by_cases h0 : CubeHom.eval σ (FreeDeMorgan.var (Fin.last n))ᶜ = ⊤
      · rw [PartialTube.or_left _ _ _ _ _ h₂ h0]
        have hbot : σ.toFun (Fin.last n) = ⊥ := by
          rwa [CubeHom.eval_compl, CubeHom.eval_var, DeMorganAlgebra.compl_eq_top_iff] at h0
        apply eq_of_heq
        refine HEq.trans (A.castObj_heq _ _) ?_
        refine HEq.symm (HEq.trans (A.castObj_heq _ _) ?_)
        have hσw : CubeHom.eval (σ ≫ CubeHom.weaken n) φ = ⊤ := by rwa [CubeHom.eval_comp]
        have hev : Path.evalAt (A := A) (u.app (σ ≫ CubeHom.weaken n) r hσw)
            (𝟙 (CubeCat.mk m)) (σ.toFun (Fin.last n)) = A.subst (𝟙 (CubeCat.mk m)) (a₀.app _) := by
          rw [hbot]
          exact Path.evalAt_bot (A := A) _ (𝟙 (CubeCat.mk m))
        refine HEq.symm (HEq.trans (heq_of_eq hev) ?_)
        rw [a₀.natural (σ ≫ CubeHom.weaken n) γ]
        exact A.subst_id _
      · have htop : CubeHom.eval σ (FreeDeMorgan.var (Fin.last n)) = ⊤ :=
          ((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left h0
        rw [PartialTube.or_right _ _ _ _ _ h₂ htop]
        have ht : σ.toFun (Fin.last n) = ⊤ := by rwa [CubeHom.eval_var] at htop
        apply eq_of_heq
        refine HEq.trans (A.castObj_heq _ _) ?_
        refine HEq.symm (HEq.trans (A.castObj_heq _ _) ?_)
        have hσw : CubeHom.eval (σ ≫ CubeHom.weaken n) φ = ⊤ := by rwa [CubeHom.eval_comp]
        have hev : Path.evalAt (A := A) (u.app (σ ≫ CubeHom.weaken n) r hσw)
            (𝟙 (CubeCat.mk m)) (σ.toFun (Fin.last n)) = A.subst (𝟙 (CubeCat.mk m)) (a₁.app _) := by
          rw [ht]
          exact Path.evalAt_top (A := A) _ (𝟙 (CubeCat.mk m))
        refine HEq.symm (HEq.trans (heq_of_eq hev) ?_)
        rw [a₁.natural (σ ≫ CubeHom.weaken n) γ]
        exact A.subst_id _)

private theorem pathHcompTube_agree {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ)
    (a₀ a₁ : DepPresheaf.Tm A) {n : ℕ} (γ : Γ.obj (op ⟨n⟩)) (φ : FreeDeMorgan n)
    (u : PartialTube (pathDep A a₀ a₁) γ φ) (p₀ : Path A (a₀.app γ) (a₁.app γ))
    (hagree : ∀ {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤),
      (pathDep A a₀ a₁).subst σ p₀ = u.app σ ⊥ h)
    {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk (n + 1))
    (h : CubeHom.eval σ (CubeHom.eval (CubeHom.weaken n) φ ⊔
      ((FreeDeMorgan.var (Fin.last n))ᶜ ⊔ FreeDeMorgan.var (Fin.last n))) = ⊤) :
    A.subst σ p₀.val = (pathHcompTube A a₀ a₁ γ φ u).app σ ⊥ h := by
  unfold pathHcompTube
  by_cases h₁ : CubeHom.eval σ (CubeHom.eval (CubeHom.weaken n) φ) = ⊤
  · rw [PartialTube.or_left _ _ _ _ _ h h₁]
    apply eq_of_heq
    refine HEq.symm (HEq.trans (A.castObj_heq _ _) ?_)
    have ha := hagree (σ ≫ CubeHom.weaken n) (by rwa [CubeHom.eval_comp])
    rw [← ha]
    refine HEq.trans (Path.evalAt_heq_subst _ _ _) ?_
    refine HEq.trans (A.subst_heq rfl (by
      rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.lift_comp_weaken])
      (p₀.subst_val_heq (σ ≫ CubeHom.weaken n))) ?_
    refine HEq.trans (A.subst_comp _ _ p₀.val).symm ?_
    exact A.subst_heq (by
      rw [CubeHom.snoc_comp_lift, Category.id_comp, ← CubeHom.eq_snoc_weaken σ]) rfl HEq.rfl
  · have h₂ : CubeHom.eval σ
        ((FreeDeMorgan.var (Fin.last n))ᶜ ⊔ FreeDeMorgan.var (Fin.last n)) = ⊤ :=
      ((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left h₁
    rw [PartialTube.or_right _ _ _ _ _ h h₂]
    unfold pathEndpointsTube
    by_cases h0 : CubeHom.eval σ (FreeDeMorgan.var (Fin.last n))ᶜ = ⊤
    · rw [PartialTube.or_left _ _ _ _ _ h₂ h0]
      apply eq_of_heq
      have hbot : σ.toFun (Fin.last n) = ⊥ := by
        rwa [CubeHom.eval_compl, CubeHom.eval_var, DeMorganAlgebra.compl_eq_top_iff] at h0
      have hσ : σ = (σ ≫ CubeHom.weaken n) ≫ CubeHom.inst0 n := by
        rw [CubeHom.comp_inst, CubeHom.eval_bot, ← hbot, ← CubeHom.eq_snoc_weaken σ]
      refine HEq.trans (A.subst_heq hσ rfl HEq.rfl) ?_
      refine HEq.trans (A.subst_comp (σ ≫ CubeHom.weaken n) (CubeHom.inst0 n) p₀.val) ?_
      refine HEq.trans (A.subst_heq rfl (by
        rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id])
        p₀.at0) ?_
      exact (A.castObj_heq _ _).symm
    · have htop : CubeHom.eval σ (FreeDeMorgan.var (Fin.last n)) = ⊤ :=
        ((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left h0
      rw [PartialTube.or_right _ _ _ _ _ h₂ htop]
      apply eq_of_heq
      have ht : σ.toFun (Fin.last n) = ⊤ := by rwa [CubeHom.eval_var] at htop
      have hσ : σ = (σ ≫ CubeHom.weaken n) ≫ CubeHom.inst1 n := by
        rw [CubeHom.comp_inst, CubeHom.eval_top, ← ht, ← CubeHom.eq_snoc_weaken σ]
      refine HEq.trans (A.subst_heq hσ rfl HEq.rfl) ?_
      refine HEq.trans (A.subst_comp (σ ≫ CubeHom.weaken n) (CubeHom.inst1 n) p₀.val) ?_
      refine HEq.trans (A.subst_heq rfl (by
        rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id])
        p₀.at1) ?_
      exact (A.castObj_heq _ _).symm

/-- Homogeneous composition `hcomp` for `Path A a₀ a₁`. -/
def pathHcomp {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ)
    (a₀ a₁ : DepPresheaf.Tm A.toDepPresheaf) {n : ℕ}
    (γ : Γ.obj (op ⟨n⟩)) (φ : FreeDeMorgan n)
    (u : PartialTube (pathDep A.toDepPresheaf a₀ a₁) γ φ)
    (p₀ : Path A.toDepPresheaf (a₀.app γ) (a₁.app γ))
    (hagree : ∀ {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤),
      (pathDep A.toDepPresheaf a₀ a₁).subst σ p₀ = u.app σ ⊥ h) :
    Path A.toDepPresheaf (a₀.app γ) (a₁.app γ) where
  val :=
    A.hcomp (CubicalSet.restrict (CubeHom.weaken n) γ)
      (CubeHom.eval (CubeHom.weaken n) φ ⊔
        ((FreeDeMorgan.var (Fin.last n))ᶜ ⊔ FreeDeMorgan.var (Fin.last n)))
      (pathHcompTube A.toDepPresheaf a₀ a₁ γ φ u)
      p₀.val
      (pathHcompTube_agree A.toDepPresheaf a₀ a₁ γ φ u p₀ hagree)
  at0 := by
    have h0 : CubeHom.eval (CubeHom.inst0 n) (FreeDeMorgan.var (Fin.last n))ᶜ = ⊤ := by
      rw [CubeHom.eval_compl, CubeHom.inst_eval_last, DeMorganAlgebra.compl_bot]
    have h₂ : CubeHom.eval (CubeHom.inst0 n)
        ((FreeDeMorgan.var (Fin.last n))ᶜ ⊔ FreeDeMorgan.var (Fin.last n)) = ⊤ := by
      rw [CubeHom.eval_sup, h0, top_sup_eq]
    have hsup : CubeHom.eval (CubeHom.inst0 n)
        (CubeHom.eval (CubeHom.weaken n) φ ⊔
          ((FreeDeMorgan.var (Fin.last n))ᶜ ⊔ FreeDeMorgan.var (Fin.last n))) = ⊤ := by
      rw [CubeHom.eval_sup, h₂, sup_top_eq]
    rw [A.subst_hcomp_of_holds (CubeHom.inst0 n) _ _ (pathHcompTube A.toDepPresheaf a₀ a₁ γ φ u)
      p₀.val (pathHcompTube_agree A.toDepPresheaf a₀ a₁ γ φ u p₀ hagree) hsup]
    unfold pathHcompTube
    rw [PartialTube.or_right _ _ _ _ _ hsup h₂]
    unfold pathEndpointsTube
    rw [PartialTube.or_left _ _ _ _ _ h₂ h0]
    refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
    exact HEq.trans (A.subst_heq (CubeHom.inst_comp_weaken ⊥) rfl HEq.rfl) (A.subst_id (a₀.app γ))
  at1 := by
    have h1 : CubeHom.eval (CubeHom.inst1 n) (FreeDeMorgan.var (Fin.last n)) = ⊤ := by
      rw [CubeHom.inst_eval_last]
    have h₂ : CubeHom.eval (CubeHom.inst1 n)
        ((FreeDeMorgan.var (Fin.last n))ᶜ ⊔ FreeDeMorgan.var (Fin.last n)) = ⊤ := by
      rw [CubeHom.eval_sup, h1, sup_top_eq]
    have hsup : CubeHom.eval (CubeHom.inst1 n)
        (CubeHom.eval (CubeHom.weaken n) φ ⊔
          ((FreeDeMorgan.var (Fin.last n))ᶜ ⊔ FreeDeMorgan.var (Fin.last n))) = ⊤ := by
      rw [CubeHom.eval_sup, h₂, sup_top_eq]
    rw [A.subst_hcomp_of_holds (CubeHom.inst1 n) _ _ (pathHcompTube A.toDepPresheaf a₀ a₁ γ φ u)
      p₀.val (pathHcompTube_agree A.toDepPresheaf a₀ a₁ γ φ u p₀ hagree) hsup]
    unfold pathHcompTube
    rw [PartialTube.or_right _ _ _ _ _ hsup h₂]
    unfold pathEndpointsTube
    rw [PartialTube.or_right _ _ _ _ _ h₂ h1]
    refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
    exact HEq.trans (A.subst_heq (CubeHom.inst_comp_weaken ⊤) rfl HEq.rfl) (A.subst_id (a₁.app γ))

/-- Boundary law for `pathHcomp` when `φ = ⊤`. -/
theorem pathHcomp_eq {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ)
    (a₀ a₁ : DepPresheaf.Tm A.toDepPresheaf) {n : ℕ}
    (γ : Γ.obj (op ⟨n⟩)) (φ : FreeDeMorgan n)
    (u : PartialTube (pathDep A.toDepPresheaf a₀ a₁) γ φ)
    (p₀ : Path A.toDepPresheaf (a₀.app γ) (a₁.app γ))
    (hagree : ∀ {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤),
      (pathDep A.toDepPresheaf a₀ a₁).subst σ p₀ = u.app σ ⊥ h)
    (hφ : φ = ⊤) :
    pathHcomp A a₀ a₁ γ φ u p₀ hagree ≍
      u.app (𝟙 (CubeCat.mk n)) ⊤ (by rw [CubeHom.eval_id, hφ]) := by
  refine Path.heq_of_val_heq (CubicalSet.restrict_id γ).symm ?_ ?_ ?_
  · rw [← a₀.natural (𝟙 (CubeCat.mk n)) γ]; exact (A.subst_id (a₀.app γ)).symm
  · rw [← a₁.natural (𝟙 (CubeCat.mk n)) γ]; exact (A.subst_id (a₁.app γ)).symm
  · unfold pathHcomp
    dsimp only
    have hψ : CubeHom.eval (CubeHom.weaken n) φ ⊔
        ((FreeDeMorgan.var (Fin.last n))ᶜ ⊔ FreeDeMorgan.var (Fin.last n)) = ⊤ := by
      rw [hφ, CubeHom.eval_top, top_sup_eq]
    refine HEq.trans (A.hcomp_eq _ _ (pathHcompTube A.toDepPresheaf a₀ a₁ γ φ u) p₀.val
      (pathHcompTube_agree A.toDepPresheaf a₀ a₁ γ φ u p₀ hagree) hψ) ?_
    unfold pathHcompTube
    have h₁ : CubeHom.eval (𝟙 (CubeCat.mk (n + 1))) (CubeHom.eval (CubeHom.weaken n) φ) = ⊤ := by
      rw [CubeHom.eval_id, hφ, CubeHom.eval_top]
    rw [PartialTube.or_left _ _ _ _ _ _ h₁]
    refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
    refine HEq.trans (Path.evalAt_heq_subst _ _ _) ?_
    have h1w : CubeHom.eval (𝟙 (CubeCat.mk (n + 1)) ≫ CubeHom.weaken n) φ = ⊤ := by
      rw [Category.id_comp, hφ, CubeHom.eval_top]
    have hn := u.natural (CubeHom.weaken n) (𝟙 (CubeCat.mk n)) ⊤ (by rw [CubeHom.eval_id, hφ])
    have hn' : (pathDep A.toDepPresheaf a₀ a₁).subst (CubeHom.weaken n)
        (u.app (𝟙 (CubeCat.mk n)) ⊤ (by rw [CubeHom.eval_id, hφ])) ≍
        u.app (𝟙 (CubeCat.mk (n + 1)) ≫ CubeHom.weaken n) ⊤ h1w := by
      refine HEq.trans hn ?_
      exact u.app_heq (by rw [Category.comp_id, Category.id_comp]) (CubeHom.eval_top _) _ _
    have hval : ∀ {γ₁ γ₂ : Γ.obj (op ⟨n + 1⟩)} (hγ : γ₁ = γ₂)
        {q₁ : Path A.toDepPresheaf (a₀.app γ₁) (a₁.app γ₁)}
        {q₂ : Path A.toDepPresheaf (a₀.app γ₂) (a₁.app γ₂)},
        q₁ ≍ q₂ → q₁.val ≍ q₂.val := by
      rintro _ _ rfl _ _ hq; cases hq; exact HEq.rfl
    have hv := hval (by rw [CubicalSet.restrict_id, Category.id_comp]) hn'
    have hsub : A.subst (CubeHom.lift (CubeHom.weaken n))
        (u.app (𝟙 (CubeCat.mk n)) ⊤ (by rw [CubeHom.eval_id, hφ])).val ≍
        (u.app (𝟙 (CubeCat.mk (n + 1)) ≫ CubeHom.weaken n) ⊤ h1w).val :=
      HEq.trans (Path.subst_val_heq (CubeHom.weaken n) _).symm hv
    refine HEq.trans (A.subst_heq rfl (by
      rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.lift_comp_weaken,
        Category.id_comp, CubicalSet.restrict_id]) hsub.symm) ?_
    refine HEq.trans (A.subst_comp _ _ _).symm ?_
    have hid : CubeHom.snoc (𝟙 (CubeCat.mk (n + 1))) ((𝟙 (CubeCat.mk (n + 1))).toFun (Fin.last n)) ≫
        CubeHom.lift (CubeHom.weaken n) = 𝟙 (CubeCat.mk (n + 1)) := by
      rw [CubeHom.snoc_comp_lift, Category.id_comp, CubeHom.id_toFun]
      have he := CubeHom.eq_snoc_weaken (𝟙 (CubeCat.mk (n + 1)))
      rw [Category.id_comp, CubeHom.id_toFun] at he
      exact he.symm
    exact HEq.trans (A.subst_heq hid rfl HEq.rfl) (A.subst_id _)

/-- Naturality of `pathHcomp` under cube substitutions `τ`. -/
theorem subst_pathHcomp {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ)
    (a₀ a₁ : DepPresheaf.Tm A.toDepPresheaf) {m n : ℕ}
    (τ : CubeCat.mk m ⟶ CubeCat.mk n) (γ : Γ.obj (op ⟨n⟩)) (φ : FreeDeMorgan n)
    (u : PartialTube (pathDep A.toDepPresheaf a₀ a₁) γ φ)
    (p₀ : Path A.toDepPresheaf (a₀.app γ) (a₁.app γ))
    (hagree : ∀ {k : ℕ} (σ : CubeCat.mk k ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤),
      (pathDep A.toDepPresheaf a₀ a₁).subst σ p₀ = u.app σ ⊥ h) :
    (pathDep A.toDepPresheaf a₀ a₁).subst τ (pathHcomp A a₀ a₁ γ φ u p₀ hagree) =
      pathHcomp A a₀ a₁ (CubicalSet.restrict τ γ) (CubeHom.eval τ φ) (u.reindex τ)
        ((pathDep A.toDepPresheaf a₀ a₁).subst τ p₀)
        (fun {k} σ h ↦ eq_of_heq (by
          refine HEq.trans ((pathDep A.toDepPresheaf a₀ a₁).subst_comp σ τ p₀).symm ?_
          refine HEq.trans (heq_of_eq (hagree (σ ≫ τ) (by rwa [CubeHom.eval_comp]))) ?_
          exact (PartialTube.reindex_app_heq u τ σ ⊥ h).symm)) := by
  apply eq_of_heq
  refine Path.heq_of_val_heq rfl HEq.rfl HEq.rfl ?_
  refine HEq.trans (Path.subst_val_heq τ (pathHcomp A a₀ a₁ γ φ u p₀ hagree)) ?_
  unfold pathHcomp
  dsimp only
  rw [A.subst_hcomp (CubeHom.lift τ) _ _ (pathHcompTube A.toDepPresheaf a₀ a₁ γ φ u) p₀.val
    (pathHcompTube_agree A.toDepPresheaf a₀ a₁ γ φ u p₀ hagree)]
  have hγ : CubicalSet.restrict (CubeHom.lift τ) (CubicalSet.restrict (CubeHom.weaken n) γ) =
      CubicalSet.restrict (CubeHom.weaken m) (CubicalSet.restrict τ γ) := by
    rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.lift_comp_weaken]
  have hφ : CubeHom.eval (CubeHom.lift τ)
      (CubeHom.eval (CubeHom.weaken n) φ ⊔
        ((FreeDeMorgan.var (Fin.last n))ᶜ ⊔ FreeDeMorgan.var (Fin.last n))) =
      CubeHom.eval (CubeHom.weaken m) (CubeHom.eval τ φ) ⊔
        ((FreeDeMorgan.var (Fin.last m))ᶜ ⊔ FreeDeMorgan.var (Fin.last m)) := by
    rw [CubeHom.eval_sup, CubeHom.eval_sup, CubeHom.eval_compl, CubeHom.lift_eval_weaken,
      CubeHom.lift_eval_last]
  refine A.hcomp_heq hγ hφ ?_ (p₀.subst_val_heq τ).symm _ _
  have hty : PartialTube A.toDepPresheaf
      (CubicalSet.restrict (CubeHom.lift τ) (CubicalSet.restrict (CubeHom.weaken n) γ))
      (CubeHom.eval (CubeHom.lift τ)
        (CubeHom.eval (CubeHom.weaken n) φ ⊔
          ((FreeDeMorgan.var (Fin.last n))ᶜ ⊔ FreeDeMorgan.var (Fin.last n)))) =
      PartialTube A.toDepPresheaf
        (CubicalSet.restrict (CubeHom.weaken m) (CubicalSet.restrict τ γ))
        (CubeHom.eval (CubeHom.weaken m) (CubeHom.eval τ φ) ⊔
          ((FreeDeMorgan.var (Fin.last m))ᶜ ⊔ FreeDeMorgan.var (Fin.last m))) := by
    rw [hγ, hφ]
  apply heq_of_eqRec_eq hty
  apply PartialTube.ext
  funext k σ r h
  apply eq_of_heq
  have hrec : ∀ {γ₁ γ₂ : Γ.obj (op ⟨m + 1⟩)} {ψ₁ ψ₂ : FreeDeMorgan (m + 1)}
      (h1 : γ₁ = γ₂) (h2 : ψ₁ = ψ₂) (v : PartialTube A.toDepPresheaf γ₁ ψ₁)
      (hp : CubeHom.eval σ ψ₂ = ⊤),
      ((by rw [h1, h2] : PartialTube A.toDepPresheaf γ₁ ψ₁ =
        PartialTube A.toDepPresheaf γ₂ ψ₂) ▸ v).app σ r hp ≍
        v.app σ r (by rwa [h2]) := by
    rintro _ _ _ _ rfl rfl _ _; exact HEq.rfl
  refine HEq.trans (hrec hγ hφ _ h) ?_
  refine HEq.trans (PartialTube.reindex_app_heq _ (CubeHom.lift τ) σ r _) ?_
  unfold pathHcompTube
  by_cases h₁ : CubeHom.eval σ (CubeHom.eval (CubeHom.weaken m) (CubeHom.eval τ φ)) = ⊤
  · have h₁' : CubeHom.eval (σ ≫ CubeHom.lift τ) (CubeHom.eval (CubeHom.weaken n) φ) = ⊤ := by
      rwa [CubeHom.eval_comp, CubeHom.lift_eval_weaken]
    rw [PartialTube.or_left _ _ _ _ _ _ h₁', PartialTube.or_left _ _ _ _ _ _ h₁]
    refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
    refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
    refine HEq.trans (Path.evalAt_heq_subst _ _ _) ?_
    refine HEq.symm (HEq.trans (Path.evalAt_heq_subst _ _ _) ?_)
    have hre := PartialTube.reindex_app_heq u τ (σ ≫ CubeHom.weaken m) r
      (by rwa [CubeHom.eval_comp])
    have hre' : (u.reindex τ).app (σ ≫ CubeHom.weaken m) r (by rwa [CubeHom.eval_comp]) ≍
        u.app ((σ ≫ CubeHom.lift τ) ≫ CubeHom.weaken n) r (by rwa [CubeHom.eval_comp]) := by
      refine HEq.trans hre ?_
      exact u.app_heq (by rw [Category.assoc, ← CubeHom.lift_comp_weaken, ← Category.assoc]) rfl _ _
    have hval : ∀ {γ₁ γ₂ : Γ.obj (op ⟨k⟩)} (hγ : γ₁ = γ₂)
        {q₁ : Path A.toDepPresheaf (a₀.app γ₁) (a₁.app γ₁)}
        {q₂ : Path A.toDepPresheaf (a₀.app γ₂) (a₁.app γ₂)},
        q₁ ≍ q₂ → q₁.val ≍ q₂.val := by
      rintro _ _ rfl _ _ hq; cases hq; exact HEq.rfl
    have hv := hval (by
      rw [← CubicalSet.restrict_comp, Category.assoc, Category.assoc, CubeHom.lift_comp_weaken])
      hre'
    exact A.subst_heq (by
      rw [← CubeHom.eval_var, ← CubeHom.eval_var, CubeHom.eval_comp, CubeHom.lift_eval_last])
      (by rw [Category.assoc σ (CubeHom.lift τ), CubeHom.lift_comp_weaken,
        ← CubicalSet.restrict_comp (σ ≫ CubeHom.weaken m), Category.assoc]) hv.symm
  · have h₂ : CubeHom.eval σ
        ((FreeDeMorgan.var (Fin.last m))ᶜ ⊔ FreeDeMorgan.var (Fin.last m)) = ⊤ :=
      ((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left h₁
    have h₂' : CubeHom.eval (σ ≫ CubeHom.lift τ)
        ((FreeDeMorgan.var (Fin.last n))ᶜ ⊔ FreeDeMorgan.var (Fin.last n)) = ⊤ := by
      rwa [CubeHom.eval_comp, CubeHom.eval_sup, CubeHom.eval_compl, CubeHom.lift_eval_last]
    rw [PartialTube.or_right _ _ _ _ _ _ h₂', PartialTube.or_right _ _ _ _ _ _ h₂]
    unfold pathEndpointsTube
    by_cases h0 : CubeHom.eval σ (FreeDeMorgan.var (Fin.last m))ᶜ = ⊤
    · have h0' : CubeHom.eval (σ ≫ CubeHom.lift τ) (FreeDeMorgan.var (Fin.last n))ᶜ = ⊤ := by
        rwa [CubeHom.eval_comp, CubeHom.eval_compl, CubeHom.lift_eval_last]
      rw [PartialTube.or_left _ _ _ _ _ _ h0', PartialTube.or_left _ _ _ _ _ _ h0]
      refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
      refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
      rw [← a₀.natural τ γ]
      refine HEq.trans (A.subst_comp (σ ≫ CubeHom.weaken m) τ (a₀.app γ)).symm ?_
      exact A.subst_heq (by rw [Category.assoc, ← CubeHom.lift_comp_weaken, ← Category.assoc])
        rfl HEq.rfl
    · have ht : CubeHom.eval σ (FreeDeMorgan.var (Fin.last m)) = ⊤ :=
        ((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left h0
      have ht' : CubeHom.eval (σ ≫ CubeHom.lift τ) (FreeDeMorgan.var (Fin.last n)) = ⊤ := by
        rwa [CubeHom.eval_comp, CubeHom.lift_eval_last]
      rw [PartialTube.or_right _ _ _ _ _ _ ht', PartialTube.or_right _ _ _ _ _ _ ht]
      refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
      refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
      rw [← a₁.natural τ γ]
      refine HEq.trans (A.subst_comp (σ ≫ CubeHom.weaken m) τ (a₁.app γ)).symm ?_
      exact A.subst_heq (by rw [Category.assoc, ← CubeHom.lift_comp_weaken, ← Category.assoc])
        rfl HEq.rfl

private def pathTranspEndpointsTube {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ)
    (a₀ a₁ : DepPresheaf.Tm A) {n : ℕ} (γ : Γ.obj (op ⟨n + 1⟩)) :
    PartialHetTube A (CubicalSet.restrict (CubeHom.lift (CubeHom.weaken n)) γ)
      ((FreeDeMorgan.var (Fin.last n))ᶜ ⊔ FreeDeMorgan.var (Fin.last n)) :=
  PartialHetTube.or
    { app := fun σ r _ ↦ a₀.app _
      natural := fun {k _} τ σ r _ ↦ by
        rw [a₀.natural τ _]
        have hγ : CubicalSet.restrict τ
            (CubicalSet.restrict (CubeHom.snoc σ r)
              (CubicalSet.restrict (CubeHom.lift (CubeHom.weaken n)) γ)) =
            CubicalSet.restrict (CubeHom.snoc (τ ≫ σ) (CubeHom.eval τ r))
              (CubicalSet.restrict (CubeHom.lift (CubeHom.weaken n)) γ) := by
          rw [← CubicalSet.restrict_comp, CubeHom.comp_snoc]
        have hcongr : ∀ {γ₁ γ₂ : Γ.obj (op ⟨k⟩)} (h : γ₁ = γ₂), a₀.app γ₁ ≍ a₀.app γ₂ := by
          rintro _ _ rfl; exact HEq.rfl
        exact hcongr hγ }
    { app := fun σ r _ ↦ a₁.app _
      natural := fun {k _} τ σ r _ ↦ by
        rw [a₁.natural τ _]
        have hγ : CubicalSet.restrict τ
            (CubicalSet.restrict (CubeHom.snoc σ r)
              (CubicalSet.restrict (CubeHom.lift (CubeHom.weaken n)) γ)) =
            CubicalSet.restrict (CubeHom.snoc (τ ≫ σ) (CubeHom.eval τ r))
              (CubicalSet.restrict (CubeHom.lift (CubeHom.weaken n)) γ) := by
          rw [← CubicalSet.restrict_comp, CubeHom.comp_snoc]
        have hcongr : ∀ {γ₁ γ₂ : Γ.obj (op ⟨k⟩)} (h : γ₁ = γ₂), a₁.app γ₁ ≍ a₁.app γ₂ := by
          rintro _ _ rfl; exact HEq.rfl
        exact hcongr hγ }
    (fun σ _ h₁ h₂ ↦ by
      rw [CubeHom.eval_compl, CubeHom.eval_var, DeMorganAlgebra.compl_eq_top_iff] at h₁
      rw [CubeHom.eval_var] at h₂
      exact absurd (h₁.symm.trans h₂) (FreeDeMorgan.bot_ne_top _))

private def pathTranspTube {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ)
    (a₀ a₁ : DepPresheaf.Tm A) {n : ℕ} (γ : Γ.obj (op ⟨n + 1⟩)) (φ : FreeDeMorgan n)
    (hconst : LineConst Γ γ φ)
    (p₀ : Path A (a₀.app (CubicalSet.restrict (CubeHom.inst0 n) γ))
      (a₁.app (CubicalSet.restrict (CubeHom.inst0 n) γ))) :
    PartialHetTube A (CubicalSet.restrict (CubeHom.lift (CubeHom.weaken n)) γ)
      (CubeHom.eval (CubeHom.weaken n) φ ⊔
        ((FreeDeMorgan.var (Fin.last n))ᶜ ⊔ FreeDeMorgan.var (Fin.last n))) :=
  PartialHetTube.or
    { app := fun σ r h ↦
        A.castObj (by
          have h' : CubeHom.eval (σ ≫ CubeHom.weaken n) φ = ⊤ := by rwa [CubeHom.eval_comp]
          have hc := hconst.apply (σ ≫ CubeHom.weaken n) r h'
          rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp,
            CubeHom.snoc_comp_lift, hc, ← CubeHom.eval_bot (σ ≫ CubeHom.weaken n),
            ← CubeHom.comp_inst, Category.assoc])
          (A.subst σ p₀.val)
      natural := fun τ σ r _ ↦ by
        refine HEq.trans (A.subst_castObj_heq τ _ _) ?_
        refine HEq.trans (A.subst_comp τ σ p₀.val).symm ?_
        exact (A.castObj_heq _ _).symm }
    (pathTranspEndpointsTube A a₀ a₁ γ)
    (fun {m} σ r h₁ h₂ ↦ by
      unfold pathTranspEndpointsTube
      have h' : CubeHom.eval (σ ≫ CubeHom.weaken n) φ = ⊤ := by rwa [CubeHom.eval_comp]
      have hc := hconst.apply (σ ≫ CubeHom.weaken n) r h'
      by_cases h0 : CubeHom.eval σ (FreeDeMorgan.var (Fin.last n))ᶜ = ⊤
      · rw [PartialHetTube.or_left _ _ _ _ _ h₂ h0]
        apply eq_of_heq
        refine HEq.trans (A.castObj_heq _ _) ?_
        have hbot : σ.toFun (Fin.last n) = ⊥ := by
          rwa [CubeHom.eval_compl, CubeHom.eval_var, DeMorganAlgebra.compl_eq_top_iff] at h0
        have hσ : σ = (σ ≫ CubeHom.weaken n) ≫ CubeHom.inst0 n := by
          rw [CubeHom.comp_inst, CubeHom.eval_bot, ← hbot, ← CubeHom.eq_snoc_weaken σ]
        refine HEq.trans (A.subst_heq hσ rfl HEq.rfl) ?_
        refine HEq.trans (A.subst_comp (σ ≫ CubeHom.weaken n) (CubeHom.inst0 n) p₀.val) ?_
        refine HEq.trans (A.subst_heq rfl (by
          rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id])
          p₀.at0) ?_
        rw [a₀.natural]
        have hγ : CubicalSet.restrict (σ ≫ CubeHom.weaken n)
            (CubicalSet.restrict (CubeHom.inst0 n) γ) =
            CubicalSet.restrict (CubeHom.snoc σ r)
              (CubicalSet.restrict (CubeHom.lift (CubeHom.weaken n)) γ) := by
          rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.snoc_comp_lift,
            hc, CubeHom.comp_inst, CubeHom.eval_bot]
        have hcongr : ∀ {γ₁ γ₂ : Γ.obj (op ⟨m⟩)} (h : γ₁ = γ₂), a₀.app γ₁ ≍ a₀.app γ₂ := by
          rintro _ _ rfl; exact HEq.rfl
        exact hcongr hγ
      · have htop : CubeHom.eval σ (FreeDeMorgan.var (Fin.last n)) = ⊤ :=
          ((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left h0
        rw [PartialHetTube.or_right _ _ _ _ _ h₂ htop]
        apply eq_of_heq
        refine HEq.trans (A.castObj_heq _ _) ?_
        have ht : σ.toFun (Fin.last n) = ⊤ := by rwa [CubeHom.eval_var] at htop
        have hσ : σ = (σ ≫ CubeHom.weaken n) ≫ CubeHom.inst1 n := by
          rw [CubeHom.comp_inst, CubeHom.eval_top, ← ht, ← CubeHom.eq_snoc_weaken σ]
        refine HEq.trans (A.subst_heq hσ rfl HEq.rfl) ?_
        refine HEq.trans (A.subst_comp (σ ≫ CubeHom.weaken n) (CubeHom.inst1 n) p₀.val) ?_
        refine HEq.trans (A.subst_heq rfl (by
          rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id])
          p₀.at1) ?_
        rw [a₁.natural]
        have hγ : CubicalSet.restrict (σ ≫ CubeHom.weaken n)
            (CubicalSet.restrict (CubeHom.inst0 n) γ) =
            CubicalSet.restrict (CubeHom.snoc σ r)
              (CubicalSet.restrict (CubeHom.lift (CubeHom.weaken n)) γ) := by
          rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.snoc_comp_lift,
            hc, CubeHom.comp_inst, CubeHom.eval_bot]
        have hcongr : ∀ {γ₁ γ₂ : Γ.obj (op ⟨m⟩)} (h : γ₁ = γ₂), a₁.app γ₁ ≍ a₁.app γ₂ := by
          rintro _ _ rfl; exact HEq.rfl
        exact hcongr hγ)

private theorem pathTransp_inst0 {Γ : CubicalSet.{u}} {n : ℕ} (γ : Γ.obj (op ⟨n + 1⟩)) :
    CubicalSet.restrict (CubeHom.weaken n) (CubicalSet.restrict (CubeHom.inst0 n) γ) =
      CubicalSet.restrict (CubeHom.inst0 (n + 1))
        (CubicalSet.restrict (CubeHom.lift (CubeHom.weaken n)) γ) := by
  rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.inst_comp_lift,
    CubeHom.comp_inst, CubeHom.eval_bot]

private theorem pathTransp_inst1 {Γ : CubicalSet.{u}} {n : ℕ} (γ : Γ.obj (op ⟨n + 1⟩)) :
    CubicalSet.restrict (CubeHom.inst1 (n + 1))
        (CubicalSet.restrict (CubeHom.lift (CubeHom.weaken n)) γ) =
      CubicalSet.restrict (CubeHom.weaken n) (CubicalSet.restrict (CubeHom.inst1 n) γ) := by
  rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.inst_comp_lift,
    CubeHom.comp_inst, CubeHom.eval_top]

private theorem pathTranspTube_agree {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ)
    (a₀ a₁ : DepPresheaf.Tm A) {n : ℕ} (γ : Γ.obj (op ⟨n + 1⟩)) (φ : FreeDeMorgan n)
    (hconst : LineConst Γ γ φ)
    (p₀ : Path A (a₀.app (CubicalSet.restrict (CubeHom.inst0 n) γ))
      (a₁.app (CubicalSet.restrict (CubeHom.inst0 n) γ)))
    {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk (n + 1))
    (h : CubeHom.eval σ (CubeHom.eval (CubeHom.weaken n) φ ⊔
      ((FreeDeMorgan.var (Fin.last n))ᶜ ⊔ FreeDeMorgan.var (Fin.last n))) = ⊤) :
    A.subst σ (A.castObj (pathTransp_inst0 γ) p₀.val) ≍
      (pathTranspTube A a₀ a₁ γ φ hconst p₀).app σ ⊥ h := by
  refine HEq.trans (A.subst_castObj_heq σ _ _) ?_
  unfold pathTranspTube
  by_cases h₁ : CubeHom.eval σ (CubeHom.eval (CubeHom.weaken n) φ) = ⊤
  · rw [PartialHetTube.or_left _ _ _ _ _ h h₁]
    exact (A.castObj_heq _ _).symm
  · have h₂ : CubeHom.eval σ
        ((FreeDeMorgan.var (Fin.last n))ᶜ ⊔ FreeDeMorgan.var (Fin.last n)) = ⊤ :=
      ((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left h₁
    rw [PartialHetTube.or_right _ _ _ _ _ h h₂]
    unfold pathTranspEndpointsTube
    by_cases h0 : CubeHom.eval σ (FreeDeMorgan.var (Fin.last n))ᶜ = ⊤
    · rw [PartialHetTube.or_left _ _ _ _ _ h₂ h0]
      have hbot : σ.toFun (Fin.last n) = ⊥ := by
        rwa [CubeHom.eval_compl, CubeHom.eval_var, DeMorganAlgebra.compl_eq_top_iff] at h0
      have hσ : σ = (σ ≫ CubeHom.weaken n) ≫ CubeHom.inst0 n := by
        rw [CubeHom.comp_inst, CubeHom.eval_bot, ← hbot, ← CubeHom.eq_snoc_weaken σ]
      refine HEq.trans (A.subst_heq hσ rfl HEq.rfl) ?_
      refine HEq.trans (A.subst_comp (σ ≫ CubeHom.weaken n) (CubeHom.inst0 n) p₀.val) ?_
      refine HEq.trans (A.subst_heq rfl (by
        rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id])
        p₀.at0) ?_
      rw [a₀.natural]
      have hγ : CubicalSet.restrict (σ ≫ CubeHom.weaken n)
          (CubicalSet.restrict (CubeHom.inst0 n) γ) =
          CubicalSet.restrict (CubeHom.snoc σ ⊥)
            (CubicalSet.restrict (CubeHom.lift (CubeHom.weaken n)) γ) := by
        rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.snoc_comp_lift,
          CubeHom.comp_inst, CubeHom.eval_bot]
      have hcongr : ∀ {γ₁ γ₂ : Γ.obj (op ⟨m⟩)} (h : γ₁ = γ₂), a₀.app γ₁ ≍ a₀.app γ₂ := by
        rintro _ _ rfl; exact HEq.rfl
      exact hcongr hγ
    · have htop : CubeHom.eval σ (FreeDeMorgan.var (Fin.last n)) = ⊤ :=
        ((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left h0
      rw [PartialHetTube.or_right _ _ _ _ _ h₂ htop]
      have ht : σ.toFun (Fin.last n) = ⊤ := by rwa [CubeHom.eval_var] at htop
      have hσ : σ = (σ ≫ CubeHom.weaken n) ≫ CubeHom.inst1 n := by
        rw [CubeHom.comp_inst, CubeHom.eval_top, ← ht, ← CubeHom.eq_snoc_weaken σ]
      refine HEq.trans (A.subst_heq hσ rfl HEq.rfl) ?_
      refine HEq.trans (A.subst_comp (σ ≫ CubeHom.weaken n) (CubeHom.inst1 n) p₀.val) ?_
      refine HEq.trans (A.subst_heq rfl (by
        rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id])
        p₀.at1) ?_
      rw [a₁.natural]
      have hγ : CubicalSet.restrict (σ ≫ CubeHom.weaken n)
          (CubicalSet.restrict (CubeHom.inst0 n) γ) =
          CubicalSet.restrict (CubeHom.snoc σ ⊥)
            (CubicalSet.restrict (CubeHom.lift (CubeHom.weaken n)) γ) := by
        rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.snoc_comp_lift,
          CubeHom.comp_inst, CubeHom.eval_bot]
      have hcongr : ∀ {γ₁ γ₂ : Γ.obj (op ⟨m⟩)} (h : γ₁ = γ₂), a₁.app γ₁ ≍ a₁.app γ₂ := by
        rintro _ _ rfl; exact HEq.rfl
      exact hcongr hγ

/-- Transport `transp` for `Path A a₀ a₁` via heterogeneous composition `A.comp`. -/
def pathTransp {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ)
    (a₀ a₁ : DepPresheaf.Tm A.toDepPresheaf) {n : ℕ}
    (γ : Γ.obj (op ⟨n + 1⟩)) (φ : FreeDeMorgan n) (hconst : LineConst Γ γ φ)
    (p₀ : Path A.toDepPresheaf (a₀.app (CubicalSet.restrict (CubeHom.inst0 n) γ))
      (a₁.app (CubicalSet.restrict (CubeHom.inst0 n) γ))) :
    Path A.toDepPresheaf (a₀.app (CubicalSet.restrict (CubeHom.inst1 n) γ))
      (a₁.app (CubicalSet.restrict (CubeHom.inst1 n) γ)) where
  val :=
    A.toDepPresheaf.castObj (pathTransp_inst1 γ)
      (A.comp (CubicalSet.restrict (CubeHom.lift (CubeHom.weaken n)) γ)
        (CubeHom.eval (CubeHom.weaken n) φ ⊔
          ((FreeDeMorgan.var (Fin.last n))ᶜ ⊔ FreeDeMorgan.var (Fin.last n)))
        (pathTranspTube A.toDepPresheaf a₀ a₁ γ φ hconst p₀)
        (A.toDepPresheaf.castObj (pathTransp_inst0 γ) p₀.val)
        (pathTranspTube_agree A.toDepPresheaf a₀ a₁ γ φ hconst p₀))
  at0 := by
    refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.inst0 n) _ _) ?_
    have h0 : CubeHom.eval (CubeHom.inst0 n) (FreeDeMorgan.var (Fin.last n))ᶜ = ⊤ := by
      rw [CubeHom.eval_compl, CubeHom.inst_eval_last, DeMorganAlgebra.compl_bot]
    have h₂ : CubeHom.eval (CubeHom.inst0 n)
        ((FreeDeMorgan.var (Fin.last n))ᶜ ⊔ FreeDeMorgan.var (Fin.last n)) = ⊤ := by
      rw [CubeHom.eval_sup, h0, top_sup_eq]
    have hsup : CubeHom.eval (CubeHom.inst0 n)
        (CubeHom.eval (CubeHom.weaken n) φ ⊔
          ((FreeDeMorgan.var (Fin.last n))ᶜ ⊔ FreeDeMorgan.var (Fin.last n))) = ⊤ := by
      rw [CubeHom.eval_sup, h₂, sup_top_eq]
    refine HEq.trans (A.subst_comp_of_holds (CubeHom.inst0 n) _ _
      (pathTranspTube A.toDepPresheaf a₀ a₁ γ φ hconst p₀) _
      (pathTranspTube_agree A.toDepPresheaf a₀ a₁ γ φ hconst p₀) hsup) ?_
    unfold pathTranspTube
    rw [PartialHetTube.or_right _ _ _ _ _ hsup h₂]
    unfold pathTranspEndpointsTube
    rw [PartialHetTube.or_left _ _ _ _ _ h₂ h0]
    have hγ : CubicalSet.restrict (CubeHom.snoc (CubeHom.inst0 n) ⊤)
        (CubicalSet.restrict (CubeHom.lift (CubeHom.weaken n)) γ) =
        CubicalSet.restrict (CubeHom.inst1 n) γ := by
      rw [← CubicalSet.restrict_comp, CubeHom.snoc_comp_lift, CubeHom.inst_comp_weaken,
        ← CubeHom.inst1_eq_snoc]
    have hcongr : ∀ {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (h : γ₁ = γ₂), a₀.app γ₁ ≍ a₀.app γ₂ := by
      rintro _ _ rfl; exact HEq.rfl
    exact hcongr hγ
  at1 := by
    refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.inst1 n) _ _) ?_
    have h1 : CubeHom.eval (CubeHom.inst1 n) (FreeDeMorgan.var (Fin.last n)) = ⊤ := by
      rw [CubeHom.inst_eval_last]
    have h₂ : CubeHom.eval (CubeHom.inst1 n)
        ((FreeDeMorgan.var (Fin.last n))ᶜ ⊔ FreeDeMorgan.var (Fin.last n)) = ⊤ := by
      rw [CubeHom.eval_sup, h1, sup_top_eq]
    have hsup : CubeHom.eval (CubeHom.inst1 n)
        (CubeHom.eval (CubeHom.weaken n) φ ⊔
          ((FreeDeMorgan.var (Fin.last n))ᶜ ⊔ FreeDeMorgan.var (Fin.last n))) = ⊤ := by
      rw [CubeHom.eval_sup, h₂, sup_top_eq]
    refine HEq.trans (A.subst_comp_of_holds (CubeHom.inst1 n) _ _
      (pathTranspTube A.toDepPresheaf a₀ a₁ γ φ hconst p₀) _
      (pathTranspTube_agree A.toDepPresheaf a₀ a₁ γ φ hconst p₀) hsup) ?_
    unfold pathTranspTube
    rw [PartialHetTube.or_right _ _ _ _ _ hsup h₂]
    unfold pathTranspEndpointsTube
    rw [PartialHetTube.or_right _ _ _ _ _ h₂ h1]
    have hγ : CubicalSet.restrict (CubeHom.snoc (CubeHom.inst1 n) ⊤)
        (CubicalSet.restrict (CubeHom.lift (CubeHom.weaken n)) γ) =
        CubicalSet.restrict (CubeHom.inst1 n) γ := by
      rw [← CubicalSet.restrict_comp, CubeHom.snoc_comp_lift, CubeHom.inst_comp_weaken,
        ← CubeHom.inst1_eq_snoc]
    have hcongr : ∀ {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (h : γ₁ = γ₂), a₁.app γ₁ ≍ a₁.app γ₂ := by
      rintro _ _ rfl; exact HEq.rfl
    exact hcongr hγ

/-- Boundary law for `pathTransp` when `φ = ⊤`. -/
theorem pathTransp_eq {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ)
    (a₀ a₁ : DepPresheaf.Tm A.toDepPresheaf) {n : ℕ}
    (γ : Γ.obj (op ⟨n + 1⟩)) (φ : FreeDeMorgan n) (hconst : LineConst Γ γ φ)
    (p₀ : Path A.toDepPresheaf (a₀.app (CubicalSet.restrict (CubeHom.inst0 n) γ))
      (a₁.app (CubicalSet.restrict (CubeHom.inst0 n) γ)))
    (hφ : φ = ⊤) :
    pathTransp A a₀ a₁ γ φ hconst p₀ ≍ p₀ := by
  have heq := hconst.inst1_eq_inst0 hφ
  have hcongr0 : ∀ {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (h : γ₁ = γ₂), a₀.app γ₁ ≍ a₀.app γ₂ := by
    rintro _ _ rfl; exact HEq.rfl
  have hcongr1 : ∀ {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (h : γ₁ = γ₂), a₁.app γ₁ ≍ a₁.app γ₂ := by
    rintro _ _ rfl; exact HEq.rfl
  refine Path.heq_of_val_heq heq (hcongr0 heq) (hcongr1 heq) ?_
  unfold pathTransp
  dsimp only
  refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
  refine HEq.trans (A.subst_id _).symm ?_
  have h₁ : CubeHom.eval (𝟙 (CubeCat.mk (n + 1))) (CubeHom.eval (CubeHom.weaken n) φ) = ⊤ := by
    rw [CubeHom.eval_id, hφ, CubeHom.eval_top]
  have hsup : CubeHom.eval (𝟙 (CubeCat.mk (n + 1)))
      (CubeHom.eval (CubeHom.weaken n) φ ⊔
        ((FreeDeMorgan.var (Fin.last n))ᶜ ⊔ FreeDeMorgan.var (Fin.last n))) = ⊤ := by
    rw [CubeHom.eval_sup, h₁, top_sup_eq]
  refine HEq.trans (A.subst_comp_of_holds (𝟙 (CubeCat.mk (n + 1))) _ _
    (pathTranspTube A.toDepPresheaf a₀ a₁ γ φ hconst p₀) _
    (pathTranspTube_agree A.toDepPresheaf a₀ a₁ γ φ hconst p₀) hsup) ?_
  unfold pathTranspTube
  rw [PartialHetTube.or_left _ _ _ _ _ hsup h₁]
  exact HEq.trans (A.toDepPresheaf.castObj_heq _ _) (A.subst_id p₀.val)

/-- Naturality of `pathTransp` under cube substitutions `τ`. -/
theorem subst_pathTransp {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ)
    (a₀ a₁ : DepPresheaf.Tm A.toDepPresheaf) {m n : ℕ}
    (τ : CubeCat.mk m ⟶ CubeCat.mk n) (γ : Γ.obj (op ⟨n + 1⟩)) (φ : FreeDeMorgan n)
    (hconst : LineConst Γ γ φ)
    (p₀ : Path A.toDepPresheaf (a₀.app (CubicalSet.restrict (CubeHom.inst0 n) γ))
      (a₁.app (CubicalSet.restrict (CubeHom.inst0 n) γ))) :
    (pathDep A.toDepPresheaf a₀ a₁).subst τ (pathTransp A a₀ a₁ γ φ hconst p₀) ≍
      pathTransp A a₀ a₁ (CubicalSet.restrict (CubeHom.lift τ) γ) (CubeHom.eval τ φ)
        (hconst.reindex τ)
        ((pathDep A.toDepPresheaf a₀ a₁).castObj (by
          rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.inst_comp_lift,
            CubeHom.comp_inst, CubeHom.eval_bot])
          ((pathDep A.toDepPresheaf a₀ a₁).subst τ p₀)) := by
  have hctx1 : CubicalSet.restrict τ (CubicalSet.restrict (CubeHom.inst1 n) γ) =
      CubicalSet.restrict (CubeHom.inst1 m) (CubicalSet.restrict (CubeHom.lift τ) γ) := by
    rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.inst_comp_lift,
      CubeHom.comp_inst, CubeHom.eval_top]
  have hcongr0 : ∀ {γ₁ γ₂ : Γ.obj (op ⟨m⟩)} (h : γ₁ = γ₂), a₀.app γ₁ ≍ a₀.app γ₂ := by
    rintro _ _ rfl; exact HEq.rfl
  have hcongr1 : ∀ {γ₁ γ₂ : Γ.obj (op ⟨m⟩)} (h : γ₁ = γ₂), a₁.app γ₁ ≍ a₁.app γ₂ := by
    rintro _ _ rfl; exact HEq.rfl
  refine Path.heq_of_val_heq hctx1 (hcongr0 hctx1) (hcongr1 hctx1) ?_
  refine HEq.trans (Path.subst_val_heq τ (pathTransp A a₀ a₁ γ φ hconst p₀)) ?_
  unfold pathTransp
  dsimp only
  refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.lift τ) _ _) ?_
  refine HEq.trans (A.subst_comp_nat (CubeHom.lift τ) _ _
    (pathTranspTube A.toDepPresheaf a₀ a₁ γ φ hconst p₀) _
    (pathTranspTube_agree A.toDepPresheaf a₀ a₁ γ φ hconst p₀)) ?_
  refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
  have hγ : CubicalSet.restrict (CubeHom.lift (CubeHom.lift τ))
      (CubicalSet.restrict (CubeHom.lift (CubeHom.weaken n)) γ) =
      CubicalSet.restrict (CubeHom.lift (CubeHom.weaken m))
        (CubicalSet.restrict (CubeHom.lift τ) γ) := by
    rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, ← CubeHom.lift_comp,
      ← CubeHom.lift_comp, CubeHom.lift_comp_weaken]
  have hφ : CubeHom.eval (CubeHom.lift τ)
      (CubeHom.eval (CubeHom.weaken n) φ ⊔
        ((FreeDeMorgan.var (Fin.last n))ᶜ ⊔ FreeDeMorgan.var (Fin.last n))) =
      CubeHom.eval (CubeHom.weaken m) (CubeHom.eval τ φ) ⊔
        ((FreeDeMorgan.var (Fin.last m))ᶜ ⊔ FreeDeMorgan.var (Fin.last m)) := by
    rw [CubeHom.eval_sup, CubeHom.eval_sup, CubeHom.eval_compl, CubeHom.lift_eval_weaken,
      CubeHom.lift_eval_last]
  have hcomp_heq : ∀ {γ₁ γ₂ : Γ.obj (op ⟨m + 2⟩)} (h1 : γ₁ = γ₂)
      {ψ₁ ψ₂ : FreeDeMorgan (m + 1)} (h2 : ψ₁ = ψ₂)
      {v₁ : PartialHetTube A.toDepPresheaf γ₁ ψ₁} {v₂ : PartialHetTube A.toDepPresheaf γ₂ ψ₂}
      (hv : v₁ ≍ v₂)
      {b₁ : A.obj (CubicalSet.restrict (CubeHom.inst0 (m + 1)) γ₁)}
      {b₂ : A.obj (CubicalSet.restrict (CubeHom.inst0 (m + 1)) γ₂)} (hb : b₁ ≍ b₂)
      (ha₁) (ha₂),
      A.comp γ₁ ψ₁ v₁ b₁ ha₁ ≍ A.comp γ₂ ψ₂ v₂ b₂ ha₂ := by
    rintro _ _ rfl _ _ rfl _ _ hv _ _ hb _ _; cases hv; cases hb; exact HEq.rfl
  have hcast_val : ∀ {γ₁ γ₂ : Γ.obj (op ⟨m⟩)} (heq : γ₁ = γ₂)
      (q : Path A.toDepPresheaf (a₀.app γ₁) (a₁.app γ₁)),
      ((pathDep A.toDepPresheaf a₀ a₁).castObj heq q).val ≍ q.val := by
    rintro _ _ rfl q
    rw [eq_of_heq ((pathDep A.toDepPresheaf a₀ a₁).castObj_heq rfl q)]
  refine (hcomp_heq hγ hφ ?_ ?_ _ _).symm
  · have hty : PartialHetTube A.toDepPresheaf
        (CubicalSet.restrict (CubeHom.lift (CubeHom.lift τ))
          (CubicalSet.restrict (CubeHom.lift (CubeHom.weaken n)) γ))
        (CubeHom.eval (CubeHom.lift τ)
          (CubeHom.eval (CubeHom.weaken n) φ ⊔
            ((FreeDeMorgan.var (Fin.last n))ᶜ ⊔ FreeDeMorgan.var (Fin.last n)))) =
        PartialHetTube A.toDepPresheaf
          (CubicalSet.restrict (CubeHom.lift (CubeHom.weaken m))
            (CubicalSet.restrict (CubeHom.lift τ) γ))
          (CubeHom.eval (CubeHom.weaken m) (CubeHom.eval τ φ) ⊔
            ((FreeDeMorgan.var (Fin.last m))ᶜ ⊔ FreeDeMorgan.var (Fin.last m))) := by
      rw [hγ, hφ]
    apply heq_of_eqRec_eq hty
    apply PartialHetTube.ext
    funext k σ r h
    apply eq_of_heq
    have hrec : ∀ {γ₁ γ₂ : Γ.obj (op ⟨m + 2⟩)} {ψ₁ ψ₂ : FreeDeMorgan (m + 1)}
        (h1 : γ₁ = γ₂) (h2 : ψ₁ = ψ₂) (v : PartialHetTube A.toDepPresheaf γ₁ ψ₁)
        (hp : CubeHom.eval σ ψ₂ = ⊤),
        ((by rw [h1, h2] : PartialHetTube A.toDepPresheaf γ₁ ψ₁ =
          PartialHetTube A.toDepPresheaf γ₂ ψ₂) ▸ v).app σ r hp ≍
          v.app σ r (by rwa [h2]) := by
      rintro _ _ _ _ rfl rfl _ _; exact HEq.rfl
    refine HEq.trans (hrec hγ hφ _ h) ?_
    refine HEq.trans (PartialHetTube.reindex_app_heq _ (CubeHom.lift τ) σ r _) ?_
    unfold pathTranspTube
    by_cases h₁ : CubeHom.eval σ (CubeHom.eval (CubeHom.weaken m) (CubeHom.eval τ φ)) = ⊤
    · have h₁' : CubeHom.eval (σ ≫ CubeHom.lift τ) (CubeHom.eval (CubeHom.weaken n) φ) = ⊤ := by
        rwa [CubeHom.eval_comp, CubeHom.lift_eval_weaken]
      rw [PartialHetTube.or_left _ _ _ _ _ _ h₁', PartialHetTube.or_left _ _ _ _ _ _ h₁]
      refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
      refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
      refine HEq.trans (A.subst_heq rfl (by
        rw [← CubicalSet.restrict_comp (CubeHom.inst0 m),
          ← CubicalSet.restrict_comp (CubeHom.weaken m),
          ← CubicalSet.restrict_comp (CubeHom.weaken n),
          ← CubicalSet.restrict_comp (CubeHom.lift τ),
          CubeHom.inst_comp_lift,
          ← Category.assoc (CubeHom.lift τ), CubeHom.lift_comp_weaken,
          Category.assoc, CubeHom.comp_inst, CubeHom.eval_bot])
        (HEq.trans (hcast_val _ ((pathDep A.toDepPresheaf a₀ a₁).subst τ p₀))
          (p₀.subst_val_heq τ))) ?_
      exact (A.subst_comp σ (CubeHom.lift τ) p₀.val).symm
    · have h₂ : CubeHom.eval σ
          ((FreeDeMorgan.var (Fin.last m))ᶜ ⊔ FreeDeMorgan.var (Fin.last m)) = ⊤ :=
        ((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left h₁
      have h₂' : CubeHom.eval (σ ≫ CubeHom.lift τ)
          ((FreeDeMorgan.var (Fin.last n))ᶜ ⊔ FreeDeMorgan.var (Fin.last n)) = ⊤ := by
        rwa [CubeHom.eval_comp, CubeHom.eval_sup, CubeHom.eval_compl, CubeHom.lift_eval_last]
      rw [PartialHetTube.or_right _ _ _ _ _ _ h₂', PartialHetTube.or_right _ _ _ _ _ _ h₂]
      unfold pathTranspEndpointsTube
      have hγ_pt : CubicalSet.restrict (CubeHom.snoc (σ ≫ CubeHom.lift τ) r)
          (CubicalSet.restrict (CubeHom.lift (CubeHom.weaken n)) γ) =
          CubicalSet.restrict (CubeHom.snoc σ r)
            (CubicalSet.restrict (CubeHom.lift (CubeHom.weaken m))
              (CubicalSet.restrict (CubeHom.lift τ) γ)) := by
        rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp,
          CubeHom.snoc_comp_lift, CubeHom.snoc_comp_lift, Category.assoc, CubeHom.lift_comp_weaken,
          ← Category.assoc, CubeHom.snoc_comp_lift]
      by_cases h0 : CubeHom.eval σ (FreeDeMorgan.var (Fin.last m))ᶜ = ⊤
      · have h0' : CubeHom.eval (σ ≫ CubeHom.lift τ) (FreeDeMorgan.var (Fin.last n))ᶜ = ⊤ := by
          rwa [CubeHom.eval_comp, CubeHom.eval_compl, CubeHom.lift_eval_last]
        rw [PartialHetTube.or_left _ _ _ _ _ _ h0', PartialHetTube.or_left _ _ _ _ _ _ h0]
        have hcongr : ∀ {γ₁ γ₂ : Γ.obj (op ⟨k⟩)} (h : γ₁ = γ₂), a₀.app γ₁ ≍ a₀.app γ₂ := by
          rintro _ _ rfl; exact HEq.rfl
        exact hcongr hγ_pt
      · have ht : CubeHom.eval σ (FreeDeMorgan.var (Fin.last m)) = ⊤ :=
          ((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left h0
        have ht' : CubeHom.eval (σ ≫ CubeHom.lift τ) (FreeDeMorgan.var (Fin.last n)) = ⊤ := by
          rwa [CubeHom.eval_comp, CubeHom.lift_eval_last]
        rw [PartialHetTube.or_right _ _ _ _ _ _ ht', PartialHetTube.or_right _ _ _ _ _ _ ht]
        have hcongr : ∀ {γ₁ γ₂ : Γ.obj (op ⟨k⟩)} (h : γ₁ = γ₂), a₁.app γ₁ ≍ a₁.app γ₂ := by
          rintro _ _ rfl; exact HEq.rfl
        exact hcongr hγ_pt
  · refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
    refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.lift τ) _ _) ?_
    refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
    exact HEq.trans (hcast_val _ ((pathDep A.toDepPresheaf a₀ a₁).subst τ p₀)) (p₀.subst_val_heq τ)

/-- Homogeneous path Kan type `Path A a₀ a₁` for semantic terms `a₀ a₁ : DepPresheaf.Tm A`. -/
@[expose]
def pathType {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ)
    (a₀ a₁ : DepPresheaf.Tm A.toDepPresheaf) : KanType.{u, v} Γ where
  toDepPresheaf := pathDep A.toDepPresheaf a₀ a₁
  hcomp := pathHcomp A a₀ a₁
  hcomp_eq := pathHcomp_eq A a₀ a₁
  subst_hcomp := subst_pathHcomp A a₀ a₁
  transp := pathTransp A a₀ a₁
  transp_eq := pathTransp_eq A a₀ a₁
  subst_transp := subst_pathTransp A a₀ a₁

end KanType

end Papers.arxiv_2511_21209
