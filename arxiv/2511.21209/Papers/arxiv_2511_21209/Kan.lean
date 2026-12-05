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

public import Papers.arxiv_2511_21209.CubeCat

/-!
# Kan Cubical Types, Transport-Filler, Composition, and Paths

This module formalizes Kan cubical types (`hcomp` and `transp` without regularity, Section 2.3.2),
homogeneous and heterogeneous path types (`Path`, `PathP`), and the core derived Kan operations
of `arXiv:2511.21209`.

## Main definitions

* `Papers.arxiv_2511_21209.PartialTube`: homogeneous partial tube over a face formula `φ`.
* `Papers.arxiv_2511_21209.PartialHetTube`: heterogeneous partial tube over a line `γ` and `φ`.
* `Papers.arxiv_2511_21209.LineConst`: constancy of a line of contexts on a formula `φ`.
* `Papers.arxiv_2511_21209.KanType`: dependent presheaf equipped with natural `hcomp` and
  `transp` (without assuming regularity).
* `Papers.arxiv_2511_21209.PathP` and `Papers.arxiv_2511_21209.Path`: heterogeneous and
  homogeneous cubical path spaces.
* `Papers.arxiv_2511_21209.KanType.comp`, `KanType.hfill`: derived heterogeneous composition
  and homogeneous filling from `hcomp` and `transp`.

## Main results

* `Papers.arxiv_2511_21209.KanType.transpFill` (**Proposition 2.1**): `transp-fill`,
  constructing `PathP A γ a (A.transp γ φ hconst a)` via `transp` along `i ∧ j` with `~i ∨ φ`.
* `Papers.arxiv_2511_21209.KanType.transportRefl`: propositional identity law for
  transport along a constant line without regularity (Section 2.3.2 & Section 4.3.3).
-/

public section

namespace Papers.arxiv_2511_21209

open CategoryTheory Opposite

universe u v

/-! ### Fiber Transport Helper -/

namespace DepPresheaf

/-- Fiber cast along an equality `γ₁ = γ₂` in the base context. -/
def castObj {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ) {n : ℕ}
    {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (h : γ₁ = γ₂) (a : A.obj γ₁) : A.obj γ₂ :=
  h ▸ a

/-- `castObj h a` is heterogeneously equal to `a`. -/
theorem castObj_heq {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ) {n : ℕ}
    {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (h : γ₁ = γ₂) (a : A.obj γ₁) :
    A.castObj h a ≍ a := by
  subst h; exact HEq.rfl

/-- `subst` commutes heterogeneously with `castObj`. -/
theorem subst_castObj_heq {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ) {m n : ℕ}
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (h : γ₁ = γ₂)
    (a : A.obj γ₁) :
    A.subst σ (A.castObj h a) ≍ A.subst σ a :=
  A.subst_heq rfl h.symm (A.castObj_heq h a)

end DepPresheaf

/-! ### Partial Tubes, Context Constancy, and Kan Types -/

/-- A homogeneous partial tube in `A` over `γ` on a face formula `φ : FreeDeMorgan n`. -/
@[ext]
structure PartialTube {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ) {n : ℕ}
    (γ : Γ.obj (op ⟨n⟩)) (φ : FreeDeMorgan n) : Type v where
  /-- Component at substitution `σ` and tube coordinate `r` whenever `φ[σ] = ⊤`. -/
  app : ∀ {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n), FreeDeMorgan m →
    CubeHom.eval σ φ = ⊤ → A.obj (CubicalSet.restrict σ γ)
  /-- Naturality in `(σ, r)`. -/
  natural : ∀ {k m : ℕ} (τ : CubeCat.mk k ⟶ CubeCat.mk m) (σ : CubeCat.mk m ⟶ CubeCat.mk n)
    (r : FreeDeMorgan m) (h : CubeHom.eval σ φ = ⊤),
    A.subst τ (app σ r h) ≍
      app (τ ≫ σ) (CubeHom.eval τ r) (by rw [CubeHom.eval_comp, h, CubeHom.eval_top])

namespace PartialTube

/-- Heterogeneous congruence for `PartialTube.app`. -/
theorem app_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} {φ : FreeDeMorgan n} (u : PartialTube A γ φ)
    {m : ℕ} {σ₁ σ₂ : CubeCat.mk m ⟶ CubeCat.mk n} (hσ : σ₁ = σ₂)
    {r₁ r₂ : FreeDeMorgan m} (hr : r₁ = r₂)
    (h₁ : CubeHom.eval σ₁ φ = ⊤) (h₂ : CubeHom.eval σ₂ φ = ⊤) :
    u.app σ₁ r₁ h₁ ≍ u.app σ₂ r₂ h₂ := by
  subst hσ; subst hr; exact HEq.rfl

/-- Reindexing a partial tube along a cube substitution `τ`. -/
def reindex {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {m n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} {φ : FreeDeMorgan n}
    (u : PartialTube A γ φ) (τ : CubeCat.mk m ⟶ CubeCat.mk n) :
    PartialTube A (CubicalSet.restrict τ γ) (CubeHom.eval τ φ) where
  app σ r h :=
    A.castObj (CubicalSet.restrict_comp σ τ γ)
      (u.app (σ ≫ τ) r (by rwa [CubeHom.eval_comp]))
  natural ρ σ r h := by
    refine HEq.trans (A.subst_castObj_heq ρ _ _) ?_
    refine HEq.trans (u.natural ρ (σ ≫ τ) r _) ?_
    refine HEq.symm (HEq.trans (A.castObj_heq _ _) ?_)
    exact u.app_heq (Category.assoc ρ σ τ) rfl _ _

/-- Evaluating a reindexed partial tube recovers the original tube up to heterogeneous equality. -/
theorem reindex_app_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {k m n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} {φ : FreeDeMorgan n} (u : PartialTube A γ φ)
    (τ : CubeCat.mk m ⟶ CubeCat.mk n) (σ : CubeCat.mk k ⟶ CubeCat.mk m) (r : FreeDeMorgan k)
    (h : CubeHom.eval σ (CubeHom.eval τ φ) = ⊤) :
    (u.reindex τ).app σ r h ≍ u.app (σ ≫ τ) r (by rwa [CubeHom.eval_comp]) :=
  A.castObj_heq _ _

/-- Empty partial tube on `φ = ⊥`. -/
def empty {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ) {n : ℕ}
    (γ : Γ.obj (op ⟨n⟩)) : PartialTube A γ ⊥ where
  app _ _ h := by
    rw [CubeHom.eval_bot] at h
    exact absurd h (FreeDeMorgan.bot_ne_top _)
  natural _ _ _ h := by
    rw [CubeHom.eval_bot] at h
    exact absurd h (FreeDeMorgan.bot_ne_top _)

/-- Constant partial tube on any formula `φ`, returning `A.subst σ a` at every coordinate `r`. -/
def const {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ) {n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} (φ : FreeDeMorgan n) (a : A.obj γ) : PartialTube A γ φ where
  app σ _ _ := A.subst σ a
  natural τ σ _ _ := (A.subst_comp τ σ a).symm

/-- Gluing two partial tubes on `φ₁` and `φ₂` that agree on `φ₁ ⊓ φ₂`, using join-primeness of `⊤`
in `FreeDeMorgan`. -/
def or {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} {φ₁ φ₂ : FreeDeMorgan n}
    (u₁ : PartialTube A γ φ₁) (u₂ : PartialTube A γ φ₂)
    (hcompat : ∀ {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (r : FreeDeMorgan m)
      (h₁ : CubeHom.eval σ φ₁ = ⊤) (h₂ : CubeHom.eval σ φ₂ = ⊤),
      u₁.app σ r h₁ = u₂.app σ r h₂) :
    PartialTube A γ (φ₁ ⊔ φ₂) where
  app σ r h :=
    if h₁ : CubeHom.eval σ φ₁ = ⊤ then
      u₁.app σ r h₁
    else
      u₂.app σ r (((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left
        h₁)
  natural τ σ r h := by
    by_cases h₁ : CubeHom.eval σ φ₁ = ⊤
    · have h₁' : CubeHom.eval (τ ≫ σ) φ₁ = ⊤ := by
        rw [CubeHom.eval_comp, h₁, CubeHom.eval_top]
      simp only [h₁, h₁', ↓reduceDIte]
      exact u₁.natural τ σ r h₁
    · have h₂ : CubeHom.eval σ φ₂ = ⊤ :=
        ((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left h₁
      have h₂' : CubeHom.eval (τ ≫ σ) φ₂ = ⊤ := by
        rw [CubeHom.eval_comp, h₂, CubeHom.eval_top]
      simp only [h₁, ↓reduceDIte]
      by_cases h₁' : CubeHom.eval (τ ≫ σ) φ₁ = ⊤
      · simp only [h₁', ↓reduceDIte]
        exact (u₂.natural τ σ r h₂).trans (heq_of_eq (hcompat (τ ≫ σ) _ h₁' h₂').symm)
      · simp only [h₁', ↓reduceDIte]
        exact u₂.natural τ σ r h₂

/-- Evaluating `u₁.or u₂` when `φ₁` holds yields `u₁`. -/
@[simp]
theorem or_left {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} {φ₁ φ₂ : FreeDeMorgan n}
    (u₁ : PartialTube A γ φ₁) (u₂ : PartialTube A γ φ₂) (hcompat)
    {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (r : FreeDeMorgan m)
    (h : CubeHom.eval σ (φ₁ ⊔ φ₂) = ⊤) (h₁ : CubeHom.eval σ φ₁ = ⊤) :
    (u₁.or u₂ hcompat).app σ r h = u₁.app σ r h₁ := by
  simp only [or, h₁, ↓reduceDIte]

/-- Evaluating `u₁.or u₂` when `φ₂` holds yields `u₂`. -/
@[simp]
theorem or_right {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} {φ₁ φ₂ : FreeDeMorgan n}
    (u₁ : PartialTube A γ φ₁) (u₂ : PartialTube A γ φ₂) (hcompat)
    {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (r : FreeDeMorgan m)
    (h : CubeHom.eval σ (φ₁ ⊔ φ₂) = ⊤) (h₂ : CubeHom.eval σ φ₂ = ⊤) :
    (u₁.or u₂ hcompat).app σ r h = u₂.app σ r h₂ := by
  simp only [or]
  by_cases h₁ : CubeHom.eval σ φ₁ = ⊤
  · simp only [h₁, ↓reduceDIte]
    exact hcompat σ r h₁ h₂
  · simp only [h₁, ↓reduceDIte]

end PartialTube

/-- A heterogeneous partial tube over a line `γ : Γ.obj (op ⟨n + 1⟩)` on a formula `φ`. -/
@[ext]
structure PartialHetTube {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ) {n : ℕ}
    (γ : Γ.obj (op ⟨n + 1⟩)) (φ : FreeDeMorgan n) : Type v where
  /-- Component at substitution `σ` and tube coordinate `r` whenever `φ[σ] = ⊤`. -/
  app : ∀ {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (r : FreeDeMorgan m),
    CubeHom.eval σ φ = ⊤ → A.obj (CubicalSet.restrict (CubeHom.snoc σ r) γ)
  /-- Naturality in `(σ, r)`. -/
  natural : ∀ {k m : ℕ} (τ : CubeCat.mk k ⟶ CubeCat.mk m) (σ : CubeCat.mk m ⟶ CubeCat.mk n)
    (r : FreeDeMorgan m) (h : CubeHom.eval σ φ = ⊤),
    A.subst τ (app σ r h) ≍
      app (τ ≫ σ) (CubeHom.eval τ r) (by rw [CubeHom.eval_comp, h, CubeHom.eval_top])

namespace PartialHetTube

/-- Heterogeneous congruence for `PartialHetTube.app`. -/
theorem app_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ : Γ.obj (op ⟨n + 1⟩)} {φ : FreeDeMorgan n} (u : PartialHetTube A γ φ)
    {m : ℕ} {σ₁ σ₂ : CubeCat.mk m ⟶ CubeCat.mk n} (hσ : σ₁ = σ₂)
    {r₁ r₂ : FreeDeMorgan m} (hr : r₁ = r₂)
    (h₁ : CubeHom.eval σ₁ φ = ⊤) (h₂ : CubeHom.eval σ₂ φ = ⊤) :
    u.app σ₁ r₁ h₁ ≍ u.app σ₂ r₂ h₂ := by
  subst hσ; subst hr; exact HEq.rfl

/-- Reindexing a heterogeneous partial tube along `τ`. -/
def reindex {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {m n : ℕ}
    {γ : Γ.obj (op ⟨n + 1⟩)} {φ : FreeDeMorgan n}
    (u : PartialHetTube A γ φ) (τ : CubeCat.mk m ⟶ CubeCat.mk n) :
    PartialHetTube A (CubicalSet.restrict (CubeHom.lift τ) γ) (CubeHom.eval τ φ) where
  app σ r h :=
    A.castObj (by rw [← CubicalSet.restrict_comp, CubeHom.snoc_comp_lift])
      (u.app (σ ≫ τ) r (by rwa [CubeHom.eval_comp]))
  natural ρ σ r h := by
    refine HEq.trans (A.subst_castObj_heq ρ _ _) ?_
    refine HEq.trans (u.natural ρ (σ ≫ τ) r _) ?_
    refine HEq.symm (HEq.trans (A.castObj_heq _ _) ?_)
    exact u.app_heq (Category.assoc ρ σ τ) rfl _ _

/-- Evaluating a reindexed heterogeneous partial tube recovers the original tube up to `HEq`. -/
theorem reindex_app_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {k m n : ℕ}
    {γ : Γ.obj (op ⟨n + 1⟩)} {φ : FreeDeMorgan n} (u : PartialHetTube A γ φ)
    (τ : CubeCat.mk m ⟶ CubeCat.mk n) (σ : CubeCat.mk k ⟶ CubeCat.mk m) (r : FreeDeMorgan k)
    (h : CubeHom.eval σ (CubeHom.eval τ φ) = ⊤) :
    (u.reindex τ).app σ r h ≍ u.app (σ ≫ τ) r (by rwa [CubeHom.eval_comp]) :=
  A.castObj_heq _ _

/-- Gluing two heterogeneous partial tubes on `φ₁` and `φ₂` that agree on `φ₁ ⊓ φ₂`. -/
def or {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ : Γ.obj (op ⟨n + 1⟩)} {φ₁ φ₂ : FreeDeMorgan n}
    (u₁ : PartialHetTube A γ φ₁) (u₂ : PartialHetTube A γ φ₂)
    (hcompat : ∀ {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (r : FreeDeMorgan m)
      (h₁ : CubeHom.eval σ φ₁ = ⊤) (h₂ : CubeHom.eval σ φ₂ = ⊤),
      u₁.app σ r h₁ = u₂.app σ r h₂) :
    PartialHetTube A γ (φ₁ ⊔ φ₂) where
  app σ r h :=
    if h₁ : CubeHom.eval σ φ₁ = ⊤ then
      u₁.app σ r h₁
    else
      u₂.app σ r (((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left
        h₁)
  natural τ σ r h := by
    by_cases h₁ : CubeHom.eval σ φ₁ = ⊤
    · have h₁' : CubeHom.eval (τ ≫ σ) φ₁ = ⊤ := by
        rw [CubeHom.eval_comp, h₁, CubeHom.eval_top]
      simp only [h₁, h₁', ↓reduceDIte]
      exact u₁.natural τ σ r h₁
    · have h₂ : CubeHom.eval σ φ₂ = ⊤ :=
        ((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left h₁
      have h₂' : CubeHom.eval (τ ≫ σ) φ₂ = ⊤ := by
        rw [CubeHom.eval_comp, h₂, CubeHom.eval_top]
      simp only [h₁, ↓reduceDIte]
      by_cases h₁' : CubeHom.eval (τ ≫ σ) φ₁ = ⊤
      · simp only [h₁', ↓reduceDIte]
        exact (u₂.natural τ σ r h₂).trans (heq_of_eq (hcompat (τ ≫ σ) _ h₁' h₂').symm)
      · simp only [h₁', ↓reduceDIte]
        exact u₂.natural τ σ r h₂

/-- Evaluating `u₁.or u₂` when `φ₁` holds yields `u₁`. -/
@[simp]
theorem or_left {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ : Γ.obj (op ⟨n + 1⟩)} {φ₁ φ₂ : FreeDeMorgan n}
    (u₁ : PartialHetTube A γ φ₁) (u₂ : PartialHetTube A γ φ₂) (hcompat)
    {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (r : FreeDeMorgan m)
    (h : CubeHom.eval σ (φ₁ ⊔ φ₂) = ⊤) (h₁ : CubeHom.eval σ φ₁ = ⊤) :
    (u₁.or u₂ hcompat).app σ r h = u₁.app σ r h₁ := by
  simp only [or, h₁, ↓reduceDIte]

/-- Evaluating `u₁.or u₂` when `φ₂` holds yields `u₂`. -/
@[simp]
theorem or_right {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ : Γ.obj (op ⟨n + 1⟩)} {φ₁ φ₂ : FreeDeMorgan n}
    (u₁ : PartialHetTube A γ φ₁) (u₂ : PartialHetTube A γ φ₂) (hcompat)
    {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (r : FreeDeMorgan m)
    (h : CubeHom.eval σ (φ₁ ⊔ φ₂) = ⊤) (h₂ : CubeHom.eval σ φ₂ = ⊤) :
    (u₁.or u₂ hcompat).app σ r h = u₂.app σ r h₂ := by
  simp only [or]
  by_cases h₁ : CubeHom.eval σ φ₁ = ⊤
  · simp only [h₁, ↓reduceDIte]
    exact hcompat σ r h₁ h₂
  · simp only [h₁, ↓reduceDIte]

end PartialHetTube

/-- Context constancy along a line `γ : Γ.obj (op ⟨n + 1⟩)` on a face formula `φ : FreeDeMorgan n`:
whenever `φ[σ] = ⊤`, restricting `γ` along `snoc σ r` is independent of `r`. -/
def LineConst (Γ : CubicalSet.{u}) {n : ℕ} (γ : Γ.obj (op ⟨n + 1⟩))
    (φ : FreeDeMorgan n) : Prop :=
  ∀ {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (r : FreeDeMorgan m),
    CubeHom.eval σ φ = ⊤ →
    CubicalSet.restrict (CubeHom.snoc σ r) γ = CubicalSet.restrict (CubeHom.snoc σ ⊥) γ

namespace LineConst

/-- Construct a `LineConst` witness. -/
theorem mk {Γ : CubicalSet.{u}} {n : ℕ} {γ : Γ.obj (op ⟨n + 1⟩)} {φ : FreeDeMorgan n}
    (h : ∀ {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (r : FreeDeMorgan m),
      CubeHom.eval σ φ = ⊤ →
      CubicalSet.restrict (CubeHom.snoc σ r) γ = CubicalSet.restrict (CubeHom.snoc σ ⊥) γ) :
    LineConst Γ γ φ := h

/-- Apply a `LineConst` witness at `(σ, r)`. -/
theorem apply {Γ : CubicalSet.{u}} {n : ℕ} {γ : Γ.obj (op ⟨n + 1⟩)} {φ : FreeDeMorgan n}
    (hconst : LineConst Γ γ φ) {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (r : FreeDeMorgan m)
    (h : CubeHom.eval σ φ = ⊤) :
    CubicalSet.restrict (CubeHom.snoc σ r) γ = CubicalSet.restrict (CubeHom.snoc σ ⊥) γ :=
  hconst σ r h

/-- Every line is vacuously constant on `φ = ⊥`. -/
theorem bot {Γ : CubicalSet.{u}} {n : ℕ} (γ : Γ.obj (op ⟨n + 1⟩)) :
    LineConst Γ γ ⊥ := by
  intro m σ r h
  rw [CubeHom.eval_bot] at h
  exact absurd h (FreeDeMorgan.bot_ne_top m)

/-- A weakened (constant) line is constant on every formula `φ`. -/
theorem const {Γ : CubicalSet.{u}} {n : ℕ} (γ₀ : Γ.obj (op ⟨n⟩)) (φ : FreeDeMorgan n) :
    LineConst Γ (CubicalSet.restrict (CubeHom.weaken n) γ₀) φ := by
  intro m σ r _
  rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp,
    CubeHom.snoc_comp_weaken, CubeHom.snoc_comp_weaken]

/-- Constancy is preserved under reindexing along `τ`. -/
theorem reindex {Γ : CubicalSet.{u}} {m n : ℕ} {γ : Γ.obj (op ⟨n + 1⟩)} {φ : FreeDeMorgan n}
    (h : LineConst Γ γ φ) (τ : CubeCat.mk m ⟶ CubeCat.mk n) :
    LineConst Γ (CubicalSet.restrict (CubeHom.lift τ) γ) (CubeHom.eval τ φ) := by
  intro k σ r hσ
  rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp,
    CubeHom.snoc_comp_lift, CubeHom.snoc_comp_lift]
  exact h (σ ≫ τ) r (by rwa [CubeHom.eval_comp])

/-- Constancy of the `meetLast` line `(i, j) ↦ γ(i ∧ j)` on `~i ∨ φ` (Proposition 2.1). -/
theorem meetLast {Γ : CubicalSet.{u}} {n : ℕ} {γ : Γ.obj (op ⟨n + 1⟩)} {φ : FreeDeMorgan n}
    (h : LineConst Γ γ φ) :
    LineConst Γ (CubicalSet.restrict (CubeHom.meetLast n) γ)
      ((FreeDeMorgan.var (Fin.last n))ᶜ ⊔ CubeHom.eval (CubeHom.weaken n) φ) := by
  intro m σ r hσ
  have hsplit := CubeHom.eq_snoc_weaken σ
  set σ₀ := σ ≫ CubeHom.weaken n
  set s := σ.toFun (Fin.last n)
  rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, hsplit,
    CubeHom.snoc_snoc_eq_snoc2, CubeHom.snoc_snoc_eq_snoc2,
    CubeHom.snoc2_comp_meetLast, CubeHom.snoc2_comp_meetLast, inf_bot_eq]
  rw [CubeHom.eval_sup, CubeHom.eval_compl, CubeHom.eval_var, ← CubeHom.eval_comp,
    FreeDeMorgan.sup_eq_top_iff, DeMorganAlgebra.compl_eq_top_iff] at hσ
  rcases hσ with hs | hφ
  · change s = ⊥ at hs
    rw [hs, bot_inf_eq]
  · exact h σ₀ (s ⊓ r) hφ

/-- Constancy of the `joinLast` line `(i, j) ↦ γ(i ∨ j)` on `i` (used in `comp`). -/
theorem joinLast {Γ : CubicalSet.{u}} {n : ℕ} (γ : Γ.obj (op ⟨n + 1⟩)) :
    LineConst Γ (CubicalSet.restrict (CubeHom.joinLast n) γ)
      (FreeDeMorgan.var (Fin.last n)) := by
  intro m σ r hσ
  have hsplit := CubeHom.eq_snoc_weaken σ
  set σ₀ := σ ≫ CubeHom.weaken n
  set s := σ.toFun (Fin.last n)
  rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, hsplit,
    CubeHom.snoc_snoc_eq_snoc2, CubeHom.snoc_snoc_eq_snoc2,
    CubeHom.snoc2_comp_joinLast, CubeHom.snoc2_comp_joinLast]
  rw [CubeHom.eval_var] at hσ
  change s = ⊤ at hσ
  rw [hσ, top_sup_eq, top_sup_eq]

/-- Constancy is preserved under reversing the line (`revLast`). -/
theorem revLast {Γ : CubicalSet.{u}} {n : ℕ} {γ : Γ.obj (op ⟨n + 1⟩)} {φ : FreeDeMorgan n}
    (h : LineConst Γ γ φ) :
    LineConst Γ (CubicalSet.restrict (CubeHom.revLast n) γ) φ := by
  intro m σ r hσ
  rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp,
    CubeHom.snoc_comp_revLast, CubeHom.snoc_comp_revLast]
  exact (h σ rᶜ hσ).trans (h σ ⊥ᶜ hσ).symm

/-- Endpoints `inst0` and `inst1` coincide when `φ = ⊤`. -/
theorem inst1_eq_inst0 {Γ : CubicalSet.{u}} {n : ℕ} {γ : Γ.obj (op ⟨n + 1⟩)} {φ : FreeDeMorgan n}
    (h : LineConst Γ γ φ) (hφ : φ = ⊤) :
    CubicalSet.restrict (CubeHom.inst1 n) γ = CubicalSet.restrict (CubeHom.inst0 n) γ := by
  rw [CubeHom.inst1_eq_snoc, CubeHom.inst0_eq_snoc]
  exact h (𝟙 (CubeCat.mk n)) ⊤ (by rw [CubeHom.eval_id, hφ])

end LineConst

/-- A Kan cubical type over `Γ`: a dependent presheaf equipped with natural homogeneous
composition `hcomp` and transport `transp` (without assuming regularity, Section 2.3.2). -/
structure KanType (Γ : CubicalSet.{u}) : Type (max u (v + 1)) extends DepPresheaf.{u, v} Γ where
  /-- Homogeneous composition `hcomp` of a partial tube `u` over `φ` with base `a₀`. -/
  hcomp : ∀ {n : ℕ} (γ : Γ.obj (op ⟨n⟩)) (φ : FreeDeMorgan n)
    (u : PartialTube toDepPresheaf γ φ) (a₀ : toDepPresheaf.obj γ),
    (∀ {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤),
      toDepPresheaf.subst σ a₀ = u.app σ ⊥ h) →
    toDepPresheaf.obj γ
  /-- Boundary computation law for `hcomp` when `φ = ⊤`. -/
  hcomp_eq : ∀ {n : ℕ} (γ : Γ.obj (op ⟨n⟩)) (φ : FreeDeMorgan n)
    (u : PartialTube toDepPresheaf γ φ) (a₀ : toDepPresheaf.obj γ)
    (hagree : ∀ {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤),
      toDepPresheaf.subst σ a₀ = u.app σ ⊥ h)
    (hφ : φ = ⊤),
    hcomp γ φ u a₀ hagree ≍ u.app (𝟙 (CubeCat.mk n)) ⊤ (by rw [CubeHom.eval_id, hφ])
  /-- Strict naturality of `hcomp` under cube substitutions. -/
  subst_hcomp : ∀ {m n : ℕ} (τ : CubeCat.mk m ⟶ CubeCat.mk n) (γ : Γ.obj (op ⟨n⟩))
    (φ : FreeDeMorgan n) (u : PartialTube toDepPresheaf γ φ) (a₀ : toDepPresheaf.obj γ)
    (hagree : ∀ {k : ℕ} (σ : CubeCat.mk k ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤),
      toDepPresheaf.subst σ a₀ = u.app σ ⊥ h),
    toDepPresheaf.subst τ (hcomp γ φ u a₀ hagree) =
      hcomp (CubicalSet.restrict τ γ) (CubeHom.eval τ φ) (u.reindex τ) (toDepPresheaf.subst τ a₀)
        (fun {k} σ h ↦ eq_of_heq (by
          refine HEq.trans (toDepPresheaf.subst_comp σ τ a₀).symm ?_
          refine HEq.trans (heq_of_eq (hagree (σ ≫ τ) (by rwa [CubeHom.eval_comp]))) ?_
          exact (toDepPresheaf.castObj_heq _ _).symm))
  /-- Transport `transp` along a line `γ` that is constant on `φ`. -/
  transp : ∀ {n : ℕ} (γ : Γ.obj (op ⟨n + 1⟩)) (φ : FreeDeMorgan n),
    LineConst Γ γ φ →
    toDepPresheaf.obj (CubicalSet.restrict (CubeHom.inst0 n) γ) →
    toDepPresheaf.obj (CubicalSet.restrict (CubeHom.inst1 n) γ)
  /-- Boundary identity law for `transp` when `φ = ⊤`. -/
  transp_eq : ∀ {n : ℕ} (γ : Γ.obj (op ⟨n + 1⟩)) (φ : FreeDeMorgan n)
    (hconst : LineConst Γ γ φ)
    (a₀ : toDepPresheaf.obj (CubicalSet.restrict (CubeHom.inst0 n) γ)),
    φ = ⊤ →
    transp γ φ hconst a₀ ≍ a₀
  /-- Naturality of `transp` under cube substitutions. -/
  subst_transp : ∀ {m n : ℕ} (τ : CubeCat.mk m ⟶ CubeCat.mk n) (γ : Γ.obj (op ⟨n + 1⟩))
    (φ : FreeDeMorgan n) (hconst : LineConst Γ γ φ)
    (a₀ : toDepPresheaf.obj (CubicalSet.restrict (CubeHom.inst0 n) γ)),
    toDepPresheaf.subst τ (transp γ φ hconst a₀) ≍
      transp (CubicalSet.restrict (CubeHom.lift τ) γ) (CubeHom.eval τ φ) (hconst.reindex τ)
        (toDepPresheaf.castObj (by
          rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.inst_comp_lift,
            CubeHom.comp_inst, CubeHom.eval_bot]) (toDepPresheaf.subst τ a₀))

namespace KanType

/-- Substituting `hcomp` along any `σ` satisfying `φ[σ] = ⊤` yields the tube top `u.app σ ⊤ h`. -/
theorem subst_hcomp_of_holds {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {m n : ℕ}
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) (γ : Γ.obj (op ⟨n⟩)) (φ : FreeDeMorgan n)
    (u : PartialTube A.toDepPresheaf γ φ) (a₀ : A.obj γ)
    (hagree : ∀ {k : ℕ} (τ : CubeCat.mk k ⟶ CubeCat.mk n) (h : CubeHom.eval τ φ = ⊤),
      A.subst τ a₀ = u.app τ ⊥ h)
    (h : CubeHom.eval σ φ = ⊤) :
    A.subst σ (A.hcomp γ φ u a₀ hagree) = u.app σ ⊤ h := by
  rw [A.subst_hcomp]
  apply eq_of_heq
  refine HEq.trans (A.hcomp_eq _ _ _ _ _ h) ?_
  refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
  exact u.app_heq (Category.id_comp σ) rfl _ _

/-- Heterogeneous congruence for `KanType.transp`. -/
theorem transp_heq {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {n : ℕ}
    {γ₁ γ₂ : Γ.obj (op ⟨n + 1⟩)} (hγ : γ₁ = γ₂)
    {φ₁ φ₂ : FreeDeMorgan n} (hφ : φ₁ = φ₂)
    (h₁ : LineConst Γ γ₁ φ₁) (h₂ : LineConst Γ γ₂ φ₂)
    {a₁ : A.obj (CubicalSet.restrict (CubeHom.inst0 n) γ₁)}
    {a₂ : A.obj (CubicalSet.restrict (CubeHom.inst0 n) γ₂)} (ha : a₁ ≍ a₂) :
    A.transp γ₁ φ₁ h₁ a₁ ≍ A.transp γ₂ φ₂ h₂ a₂ := by
  subst hγ; subst hφ; cases ha; exact HEq.rfl

/-- Heterogeneous congruence for `KanType.hcomp`. -/
theorem hcomp_heq {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {n : ℕ}
    {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂)
    {φ₁ φ₂ : FreeDeMorgan n} (hφ : φ₁ = φ₂)
    {u₁ : PartialTube A.toDepPresheaf γ₁ φ₁} {u₂ : PartialTube A.toDepPresheaf γ₂ φ₂}
    (hu : u₁ ≍ u₂)
    {a₁ : A.obj γ₁} {a₂ : A.obj γ₂} (ha : a₁ ≍ a₂)
    (hagree₁) (hagree₂) :
    A.hcomp γ₁ φ₁ u₁ a₁ hagree₁ ≍ A.hcomp γ₂ φ₂ u₂ a₂ hagree₂ := by
  subst hγ; subst hφ; cases hu; cases ha; exact HEq.rfl

/-- Special case `transport A γ a := transp A γ ⊥ a` (Section 2.3.2, line 185). -/
def transport {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {n : ℕ}
    (γ : Γ.obj (op ⟨n + 1⟩))
    (a₀ : A.obj (CubicalSet.restrict (CubeHom.inst0 n) γ)) :
    A.obj (CubicalSet.restrict (CubeHom.inst1 n) γ) :=
  A.transp γ ⊥ (LineConst.bot γ) a₀

/-- `transport` equals `transp` on `⊥`. -/
theorem transport_eq_transp {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {n : ℕ}
    (γ : Γ.obj (op ⟨n + 1⟩))
    (a₀ : A.obj (CubicalSet.restrict (CubeHom.inst0 n) γ)) :
    A.transport γ a₀ = A.transp γ ⊥ (LineConst.bot γ) a₀ := by rfl

/-- Heterogeneous congruence for `KanType.transport`. -/
theorem transport_heq {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {n : ℕ}
    {γ₁ γ₂ : Γ.obj (op ⟨n + 1⟩)} (hγ : γ₁ = γ₂)
    {a₁ : A.obj (CubicalSet.restrict (CubeHom.inst0 n) γ₁)}
    {a₂ : A.obj (CubicalSet.restrict (CubeHom.inst0 n) γ₂)} (ha : a₁ ≍ a₂) :
    A.transport γ₁ a₁ ≍ A.transport γ₂ a₂ :=
  A.transp_heq hγ rfl _ _ ha

/-- Naturality of `transport` under cube substitutions. -/
theorem subst_transport {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {m n : ℕ}
    (τ : CubeCat.mk m ⟶ CubeCat.mk n) (γ : Γ.obj (op ⟨n + 1⟩))
    (a₀ : A.obj (CubicalSet.restrict (CubeHom.inst0 n) γ)) :
    A.subst τ (A.transport γ a₀) ≍
      A.transport (CubicalSet.restrict (CubeHom.lift τ) γ)
        (A.toDepPresheaf.castObj (by
          rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.inst_comp_lift,
            CubeHom.comp_inst, CubeHom.eval_bot]) (A.subst τ a₀)) := by
  refine HEq.trans (A.subst_transp τ γ ⊥ (LineConst.bot γ) a₀) ?_
  exact A.transp_heq rfl (CubeHom.eval_bot τ) _ _ HEq.rfl

/-- Reindexing a `KanType` along a context morphism `f : Δ ⟶ Γ`. -/
@[expose]
def reindex {Δ Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) (f : Δ ⟶ Γ) : KanType.{u, v} Δ where
  toDepPresheaf := A.toDepPresheaf.reindex f
  hcomp {n} δ φ u a₀ hagree :=
    A.hcomp (f.app (op ⟨n⟩) δ) φ
      { app := fun σ r h ↦
          A.toDepPresheaf.castObj (DepPresheaf.natTrans_naturality_apply f σ δ) (u.app σ r h)
        natural := fun τ σ r h ↦ by
          refine HEq.trans (A.toDepPresheaf.subst_castObj_heq τ _ _) ?_
          have hnat := u.natural τ σ r h
          change cast _ (A.subst τ (u.app σ r h)) ≍ _ at hnat
          exact HEq.trans (cast_heq _ _).symm
            (HEq.trans hnat (A.toDepPresheaf.castObj_heq _ _).symm) }
      a₀
      (fun {m} σ h ↦ eq_of_heq (by
        have ha := hagree σ h
        change cast _ (A.subst σ a₀) = u.app σ ⊥ h at ha
        exact HEq.trans (cast_heq _ _).symm
          (HEq.trans (heq_of_eq ha) (A.toDepPresheaf.castObj_heq _ _).symm)))
  hcomp_eq {n} δ φ u a₀ hagree hφ :=
    HEq.trans (A.hcomp_eq _ _ _ _ _ hφ) (A.toDepPresheaf.castObj_heq _ _)
  subst_hcomp {m n} τ δ φ u a₀ hagree := by
    apply eq_of_heq
    change cast _ (A.subst τ _) ≍ _
    refine HEq.trans (cast_heq _ _) ?_
    refine HEq.trans (heq_of_eq (A.subst_hcomp τ (f.app (op ⟨n⟩) δ) φ _ a₀ _)) ?_
    refine A.hcomp_heq (DepPresheaf.natTrans_naturality_apply f τ δ).symm rfl ?_
      (cast_heq _ _).symm _ _
    have hnat := (DepPresheaf.natTrans_naturality_apply f τ δ).symm
    apply heq_of_eqRec_eq
      (congrArg (fun x ↦ PartialTube A.toDepPresheaf x (CubeHom.eval τ φ)) hnat)
    apply PartialTube.ext
    funext k σ r h
    apply eq_of_heq
    have hrec : ∀ {γ₁ γ₂ : Γ.obj (op ⟨m⟩)} (heq : γ₁ = γ₂)
        (v : PartialTube A.toDepPresheaf γ₁ (CubeHom.eval τ φ)),
        (congrArg (fun x ↦ PartialTube A.toDepPresheaf x (CubeHom.eval τ φ)) heq ▸ v).app σ r h ≍
          v.app σ r h := by
      rintro _ _ rfl _; exact HEq.rfl
    refine HEq.trans (hrec hnat _) ?_
    refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
    refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
    refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
    exact (A.toDepPresheaf.reindex f).castObj_heq _ _
  transp {n} δ φ hconst a₀ :=
    A.toDepPresheaf.castObj (DepPresheaf.natTrans_naturality_apply f (CubeHom.inst1 n) δ).symm
      (A.transp (f.app (op ⟨n + 1⟩) δ) φ
        (LineConst.mk fun σ r h ↦ by
          have h1 := DepPresheaf.natTrans_naturality_apply f (CubeHom.snoc σ r) δ
          have h2 := DepPresheaf.natTrans_naturality_apply f (CubeHom.snoc σ ⊥) δ
          exact h1.symm.trans ((congrArg (f.app _) (hconst.apply σ r h)).trans h2))
        (A.toDepPresheaf.castObj
          (DepPresheaf.natTrans_naturality_apply f (CubeHom.inst0 n) δ) a₀))
  transp_eq {n} δ φ hconst a₀ hφ :=
    HEq.trans (A.toDepPresheaf.castObj_heq _ _)
      (HEq.trans (A.transp_eq _ _ _ _ hφ) (A.toDepPresheaf.castObj_heq _ _))
  subst_transp {m n} τ δ φ hconst a₀ := by
    change cast _ (A.subst τ _) ≍ _
    refine HEq.trans (cast_heq _ _) ?_
    refine HEq.trans (A.toDepPresheaf.subst_castObj_heq τ _ _) ?_
    refine HEq.trans (A.subst_transp τ _ _ _ _) ?_
    refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
    refine A.transp_heq (DepPresheaf.natTrans_naturality_apply f (CubeHom.lift τ) δ) rfl _ _ ?_
    refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
    refine HEq.trans ((A.toDepPresheaf.reindex f).castObj_heq _ _) ?_
    change cast _ (A.subst τ a₀) ≍ _
    refine HEq.trans (cast_heq _ _) ?_
    refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
    exact A.toDepPresheaf.subst_castObj_heq τ _ _

end KanType

/-! ### Heterogeneous and Homogeneous Cubical Path Types -/

/-- A heterogeneous path `PathP A γ a₀ a₁` along a line `γ : Γ.obj (op ⟨n + 1⟩)`
(Section 2.3.1). -/
@[ext]
structure PathP {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ) {n : ℕ}
    (γ : Γ.obj (op ⟨n + 1⟩))
    (a₀ : A.obj (CubicalSet.restrict (CubeHom.inst0 n) γ))
    (a₁ : A.obj (CubicalSet.restrict (CubeHom.inst1 n) γ)) : Type v where
  /-- Underlying 1-cube in `A.obj γ`. -/
  val : A.obj γ
  /-- Left endpoint at `i = 0`. -/
  at0 : A.subst (CubeHom.inst0 n) val = a₀
  /-- Right endpoint at `i = 1`. -/
  at1 : A.subst (CubeHom.inst1 n) val = a₁

/-- A homogeneous path `Path A a₀ a₁` at a fixed stage `γ : Γ.obj (op ⟨n⟩)`
(Section 2.3.1). -/
@[ext]
structure Path {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ) {n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} (a₀ a₁ : A.obj γ) : Type v where
  /-- Underlying 1-cube over the constant line `restrict (weaken n) γ`. -/
  val : A.obj (CubicalSet.restrict (CubeHom.weaken n) γ)
  /-- Left endpoint at `i = 0`. -/
  at0 : A.subst (CubeHom.inst0 n) val ≍ a₀
  /-- Right endpoint at `i = 1`. -/
  at1 : A.subst (CubeHom.inst1 n) val ≍ a₁

namespace Path

/-- Constant reflexivity path `refl a : Path A a a`. -/
def refl {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ) {n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} (a : A.obj γ) : Path A a a where
  val := A.subst (CubeHom.weaken n) a
  at0 := HEq.trans (A.subst_comp (CubeHom.inst0 n) (CubeHom.weaken n) a).symm
    (HEq.trans (A.subst_heq (CubeHom.inst_comp_weaken ⊥) rfl HEq.rfl) (A.subst_id a))
  at1 := HEq.trans (A.subst_comp (CubeHom.inst1 n) (CubeHom.weaken n) a).symm
    (HEq.trans (A.subst_heq (CubeHom.inst_comp_weaken ⊤) rfl HEq.rfl) (A.subst_id a))

/-- Path reversal `symm p : Path A a₁ a₀` via interval negation `revLast` (Section 2.3.2). -/
def symm {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} {a₀ a₁ : A.obj γ} (p : Path A a₀ a₁) : Path A a₁ a₀ where
  val := A.castObj (by rw [← CubicalSet.restrict_comp, CubeHom.revLast_comp_weaken])
    (A.subst (CubeHom.revLast n) p.val)
  at0 := by
    refine HEq.trans (A.subst_castObj_heq (CubeHom.inst0 n) _ _) ?_
    refine HEq.trans (A.subst_comp (CubeHom.inst0 n) (CubeHom.revLast n) p.val).symm ?_
    exact HEq.trans (A.subst_heq (CubeHom.inst0_comp_revLast n) rfl HEq.rfl) p.at1
  at1 := by
    refine HEq.trans (A.subst_castObj_heq (CubeHom.inst1 n) _ _) ?_
    refine HEq.trans (A.subst_comp (CubeHom.inst1 n) (CubeHom.revLast n) p.val).symm ?_
    exact HEq.trans (A.subst_heq (CubeHom.inst1_comp_revLast n) rfl HEq.rfl) p.at0

/-- Reindexing a homogeneous path along a cube substitution `σ`. -/
def subst {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {m n : ℕ}
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) {γ : Γ.obj (op ⟨n⟩)} {a₀ a₁ : A.obj γ}
    (p : Path A a₀ a₁) : Path A (A.subst σ a₀) (A.subst σ a₁) where
  val := A.castObj (by
    rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.lift_comp_weaken])
    (A.subst (CubeHom.lift σ) p.val)
  at0 := by
    refine HEq.trans (A.subst_castObj_heq (CubeHom.inst0 m) _ _) ?_
    refine HEq.trans (A.subst_comp (CubeHom.inst0 m) (CubeHom.lift σ) p.val).symm ?_
    refine HEq.trans (A.subst_heq (by
      rw [CubeHom.inst_comp_lift, ← CubeHom.eval_bot σ, ← CubeHom.comp_inst]) rfl HEq.rfl) ?_
    refine HEq.trans (A.subst_comp σ (CubeHom.inst0 n) p.val) ?_
    exact A.subst_heq rfl (by
      rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]) p.at0
  at1 := by
    refine HEq.trans (A.subst_castObj_heq (CubeHom.inst1 m) _ _) ?_
    refine HEq.trans (A.subst_comp (CubeHom.inst1 m) (CubeHom.lift σ) p.val).symm ?_
    refine HEq.trans (A.subst_heq (by
      rw [CubeHom.inst_comp_lift, ← CubeHom.eval_top σ, ← CubeHom.comp_inst]) rfl HEq.rfl) ?_
    refine HEq.trans (A.subst_comp σ (CubeHom.inst1 n) p.val) ?_
    exact A.subst_heq rfl (by
      rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]) p.at1

/-- The underlying 1-cube of `p.symm` equals `A.subst (CubeHom.revLast n) p.val` up to `HEq`. -/
theorem symm_val_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} {a₀ a₁ : A.obj γ} (p : Path A a₀ a₁) :
    p.symm.val ≍ A.subst (CubeHom.revLast n) p.val :=
  A.castObj_heq _ _

/-- The underlying 1-cube of `p.subst σ` equals `A.subst (CubeHom.lift σ) p.val` up to `HEq`. -/
theorem subst_val_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {m n : ℕ}
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) {γ : Γ.obj (op ⟨n⟩)} {a₀ a₁ : A.obj γ}
    (p : Path A a₀ a₁) :
    (p.subst σ).val ≍ A.subst (CubeHom.lift σ) p.val :=
  A.castObj_heq _ _

/-- The underlying 1-cube of `Path.refl A a` is `A.subst (CubeHom.weaken n) a`. -/
theorem refl_val {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ) {n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} (a : A.obj γ) :
    (Path.refl A a).val = A.subst (CubeHom.weaken n) a := by rfl

/-- Evaluating a homogeneous path at `σ : CubeCat.mk m ⟶ CubeCat.mk n` and `r : FreeDeMorgan m`. -/
def evalAt {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {m n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} {a₀ a₁ : A.obj γ}
    (p : Path A a₀ a₁) (σ : CubeCat.mk m ⟶ CubeCat.mk n) (r : FreeDeMorgan m) :
    A.obj (CubicalSet.restrict σ γ) :=
  A.castObj (by rw [← CubicalSet.restrict_comp, CubeHom.snoc_comp_weaken])
    (A.subst (CubeHom.snoc σ r) p.val)

/-- `evalAt` at `r = ⊥` recovers `A.subst σ a₀`. -/
@[simp]
theorem evalAt_bot {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {m n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} {a₀ a₁ : A.obj γ}
    (p : Path A a₀ a₁) (σ : CubeCat.mk m ⟶ CubeCat.mk n) :
    p.evalAt σ ⊥ = A.subst σ a₀ := by
  apply eq_of_heq
  refine HEq.trans (A.castObj_heq _ _) ?_
  refine HEq.trans (A.subst_heq (by rw [← CubeHom.eval_bot σ, ← CubeHom.comp_inst]) rfl HEq.rfl) ?_
  refine HEq.trans (A.subst_comp σ (CubeHom.inst0 n) p.val) ?_
  exact A.subst_heq rfl (by
    rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]) p.at0

/-- `evalAt` at `r = ⊤` recovers `A.subst σ a₁`. -/
@[simp]
theorem evalAt_top {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {m n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} {a₀ a₁ : A.obj γ}
    (p : Path A a₀ a₁) (σ : CubeCat.mk m ⟶ CubeCat.mk n) :
    p.evalAt σ ⊤ = A.subst σ a₁ := by
  apply eq_of_heq
  refine HEq.trans (A.castObj_heq _ _) ?_
  refine HEq.trans (A.subst_heq (by rw [← CubeHom.eval_top σ, ← CubeHom.comp_inst]) rfl HEq.rfl) ?_
  refine HEq.trans (A.subst_comp σ (CubeHom.inst1 n) p.val) ?_
  exact A.subst_heq rfl (by
    rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]) p.at1

/-- Naturality of `evalAt`. -/
theorem subst_evalAt {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {k m n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} {a₀ a₁ : A.obj γ} (p : Path A a₀ a₁)
    (τ : CubeCat.mk k ⟶ CubeCat.mk m) (σ : CubeCat.mk m ⟶ CubeCat.mk n) (r : FreeDeMorgan m) :
    A.subst τ (p.evalAt σ r) ≍ p.evalAt (τ ≫ σ) (CubeHom.eval τ r) := by
  refine HEq.trans (A.subst_castObj_heq τ _ _) ?_
  refine HEq.trans (A.subst_comp τ (CubeHom.snoc σ r) p.val).symm ?_
  refine HEq.trans (A.subst_heq (CubeHom.comp_snoc τ σ r) rfl HEq.rfl) ?_
  exact (A.castObj_heq _ _).symm

/-- Converting a homogeneous path into a partial tube on any formula `φ`. -/
def toPartialTube {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} {a₀ a₁ : A.obj γ}
    (p : Path A a₀ a₁) (φ : FreeDeMorgan n) : PartialTube A γ φ where
  app σ r _ := p.evalAt σ r
  natural τ σ r _ := p.subst_evalAt τ σ r

/-- `p.evalAt σ r` is heterogeneously equal to `A.subst (CubeHom.snoc σ r) p.val`. -/
theorem evalAt_heq_subst {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {m n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} {a₀ a₁ : A.obj γ} (p : Path A a₀ a₁)
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) (r : FreeDeMorgan m) :
    p.evalAt σ r ≍ A.subst (CubeHom.snoc σ r) p.val :=
  A.castObj_heq _ _

/-- Converting a `PathP` over a constant line into a `Path`. -/
def ofPathPConst {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)}
    {a₀ : A.obj (CubicalSet.restrict (CubeHom.inst0 n) (CubicalSet.restrict (CubeHom.weaken n) γ))}
    {a₁ : A.obj (CubicalSet.restrict (CubeHom.inst1 n) (CubicalSet.restrict (CubeHom.weaken n) γ))}
    (p : PathP A (CubicalSet.restrict (CubeHom.weaken n) γ) a₀ a₁) :
    Path A
      (A.castObj (γ₂ := γ) (by
        rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]) a₀)
      (A.castObj (γ₂ := γ) (by
        rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]) a₁)
    where
  val := p.val
  at0 := HEq.trans (heq_of_eq p.at0) (A.castObj_heq _ _).symm
  at1 := HEq.trans (heq_of_eq p.at1) (A.castObj_heq _ _).symm

/-- Converting a `Path` into a `PathP` over the constant line. -/
def toPathP {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} {a₀ a₁ : A.obj γ} (p : Path A a₀ a₁) :
    PathP A (CubicalSet.restrict (CubeHom.weaken n) γ)
      (A.castObj (γ₂ := CubicalSet.restrict (CubeHom.inst0 n)
        (CubicalSet.restrict (CubeHom.weaken n) γ)) (by
        rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]) a₀)
      (A.castObj (γ₂ := CubicalSet.restrict (CubeHom.inst1 n)
        (CubicalSet.restrict (CubeHom.weaken n) γ)) (by
        rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]) a₁)
    where
  val := p.val
  at0 := eq_of_heq (HEq.trans p.at0 (A.castObj_heq _ _).symm)
  at1 := eq_of_heq (HEq.trans p.at1 (A.castObj_heq _ _).symm)

end Path

namespace PathP

/-- Reindexing a heterogeneous path along a cube substitution `σ`. -/
def subst {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {m n : ℕ}
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) {γ : Γ.obj (op ⟨n + 1⟩)}
    {a₀ : A.obj (CubicalSet.restrict (CubeHom.inst0 n) γ)}
    {a₁ : A.obj (CubicalSet.restrict (CubeHom.inst1 n) γ)}
    (p : PathP A γ a₀ a₁) :
    PathP A (CubicalSet.restrict (CubeHom.lift σ) γ)
      (A.castObj (by
        rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.inst_comp_lift,
          CubeHom.comp_inst, CubeHom.eval_bot]) (A.subst σ a₀))
      (A.castObj (by
        rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.inst_comp_lift,
          CubeHom.comp_inst, CubeHom.eval_top]) (A.subst σ a₁)) where
  val := A.subst (CubeHom.lift σ) p.val
  at0 := eq_of_heq (by
    refine HEq.trans (A.subst_comp (CubeHom.inst0 m) (CubeHom.lift σ) p.val).symm ?_
    refine HEq.trans (A.subst_heq (by
      rw [CubeHom.inst_comp_lift, ← CubeHom.eval_bot σ, ← CubeHom.comp_inst]) rfl HEq.rfl) ?_
    refine HEq.trans (A.subst_comp σ (CubeHom.inst0 n) p.val) ?_
    rw [p.at0]
    exact (A.castObj_heq _ _).symm)
  at1 := eq_of_heq (by
    refine HEq.trans (A.subst_comp (CubeHom.inst1 m) (CubeHom.lift σ) p.val).symm ?_
    refine HEq.trans (A.subst_heq (by
      rw [CubeHom.inst_comp_lift, ← CubeHom.eval_top σ, ← CubeHom.comp_inst]) rfl HEq.rfl) ?_
    refine HEq.trans (A.subst_comp σ (CubeHom.inst1 n) p.val) ?_
    rw [p.at1]
    exact (A.castObj_heq _ _).symm)

/-- Reversing a heterogeneous path along `revLast`. -/
def symm {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ : Γ.obj (op ⟨n + 1⟩)}
    {a₀ : A.obj (CubicalSet.restrict (CubeHom.inst0 n) γ)}
    {a₁ : A.obj (CubicalSet.restrict (CubeHom.inst1 n) γ)}
    (p : PathP A γ a₀ a₁) :
    PathP A (CubicalSet.restrict (CubeHom.revLast n) γ)
      (A.castObj (by rw [← CubicalSet.restrict_comp, CubeHom.inst0_comp_revLast]) a₁)
      (A.castObj (by rw [← CubicalSet.restrict_comp, CubeHom.inst1_comp_revLast]) a₀) where
  val := A.subst (CubeHom.revLast n) p.val
  at0 := eq_of_heq (by
    refine HEq.trans (A.subst_comp (CubeHom.inst0 n) (CubeHom.revLast n) p.val).symm ?_
    refine HEq.trans (A.subst_heq (CubeHom.inst0_comp_revLast n) rfl HEq.rfl) ?_
    rw [p.at1]
    exact (A.castObj_heq _ _).symm)
  at1 := eq_of_heq (by
    refine HEq.trans (A.subst_comp (CubeHom.inst1 n) (CubeHom.revLast n) p.val).symm ?_
    refine HEq.trans (A.subst_heq (CubeHom.inst1_comp_revLast n) rfl HEq.rfl) ?_
    rw [p.at0]
    exact (A.castObj_heq _ _).symm)

end PathP

/-! ### Proposition 2.1 (`transp-fill`), `transportRefl`, `hfill`, and `comp` -/

namespace KanType

/-- **Proposition 2.1** (`transp-fill`, `paper.md` line 189):
Given a line of types `γ` constant on `φ` and `a : A(γ 0)`, constructs a heterogeneous path
`PathP A γ a (A.transp γ φ hconst a)` by the exact formula
`p i := transp (λ j. A (i ∧ j)) (~i ∨ φ) a`. -/
def transpFill {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {n : ℕ}
    (γ : Γ.obj (op ⟨n + 1⟩)) (φ : FreeDeMorgan n) (hconst : LineConst Γ γ φ)
    (a : A.obj (CubicalSet.restrict (CubeHom.inst0 n) γ)) :
    PathP A.toDepPresheaf γ a (A.transp γ φ hconst a) where
  val :=
    A.toDepPresheaf.castObj (by
      rw [← CubicalSet.restrict_comp, CubeHom.inst1_comp_meetLast, CubicalSet.restrict_id])
      (A.transp (CubicalSet.restrict (CubeHom.meetLast n) γ)
        ((FreeDeMorgan.var (Fin.last n))ᶜ ⊔ CubeHom.eval (CubeHom.weaken n) φ)
        hconst.meetLast
        (A.toDepPresheaf.castObj (by
          rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp,
            CubeHom.inst0_comp_meetLast])
          (A.subst (CubeHom.weaken n) a)))
  at0 := eq_of_heq (by
    refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.inst0 n) _ _) ?_
    refine HEq.trans (A.subst_transp (CubeHom.inst0 n) _ _ _ _) ?_
    have htop : CubeHom.eval (CubeHom.inst0 n)
        ((FreeDeMorgan.var (Fin.last n))ᶜ ⊔ CubeHom.eval (CubeHom.weaken n) φ) = ⊤ := by
      rw [CubeHom.eval_sup, CubeHom.eval_compl, CubeHom.inst_eval_last,
        DeMorganAlgebra.compl_bot, top_sup_eq]
    refine HEq.trans (A.transp_eq _ _ _ _ htop) ?_
    refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
    refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.inst0 n) _ _) ?_
    refine HEq.trans (A.subst_comp (CubeHom.inst0 n) (CubeHom.weaken n) a).symm ?_
    exact HEq.trans (A.subst_heq (CubeHom.inst_comp_weaken ⊥) rfl HEq.rfl) (A.subst_id a))
  at1 := eq_of_heq (by
    refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.inst1 n) _ _) ?_
    refine HEq.trans (A.subst_transp (CubeHom.inst1 n) _ _ _ _) ?_
    refine A.transp_heq (by
      rw [← CubicalSet.restrict_comp, CubeHom.lift_inst1_comp_meetLast, CubicalSet.restrict_id])
      (by
        rw [CubeHom.eval_sup, CubeHom.eval_compl, CubeHom.inst_eval_last,
          DeMorganAlgebra.compl_top, bot_sup_eq, CubeHom.inst_eval_weaken]) _ _ ?_
    refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
    refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.inst1 n) _ _) ?_
    refine HEq.trans (A.subst_comp (CubeHom.inst1 n) (CubeHom.weaken n) a).symm ?_
    exact HEq.trans (A.subst_heq (CubeHom.inst_comp_weaken ⊤) rfl HEq.rfl) (A.subst_id a))

/-- When `φ = ⊤`, `transpFill` is definitionally the constant path `A.subst (weaken n) a`. -/
theorem transpFill_eq_const_of_top {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {n : ℕ}
    (γ : Γ.obj (op ⟨n + 1⟩)) (φ : FreeDeMorgan n) (hconst : LineConst Γ γ φ)
    (a : A.obj (CubicalSet.restrict (CubeHom.inst0 n) γ)) (hφ : φ = ⊤) :
    (A.transpFill γ φ hconst a).val ≍ A.subst (CubeHom.weaken n) a := by
  unfold transpFill
  refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
  have htop : (FreeDeMorgan.var (Fin.last n))ᶜ ⊔ CubeHom.eval (CubeHom.weaken n) φ = ⊤ := by
    rw [hφ, CubeHom.eval_top, sup_top_eq]
  refine HEq.trans (A.transp_eq _ _ _ _ htop) ?_
  exact A.toDepPresheaf.castObj_heq _ _

/-- Heterogeneous congruence for `(A.transpFill ...).val`. -/
theorem transpFill_val_heq {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {n : ℕ}
    {γ₁ γ₂ : Γ.obj (op ⟨n + 1⟩)} (hγ : γ₁ = γ₂)
    {φ₁ φ₂ : FreeDeMorgan n} (hφ : φ₁ = φ₂)
    (h₁ : LineConst Γ γ₁ φ₁) (h₂ : LineConst Γ γ₂ φ₂)
    {a₁ : A.obj (CubicalSet.restrict (CubeHom.inst0 n) γ₁)}
    {a₂ : A.obj (CubicalSet.restrict (CubeHom.inst0 n) γ₂)} (ha : a₁ ≍ a₂) :
    (A.transpFill γ₁ φ₁ h₁ a₁).val ≍ (A.transpFill γ₂ φ₂ h₂ a₂).val := by
  subst hγ; subst hφ; cases ha; exact HEq.rfl

/-- Naturality of `transpFill` under cube substitutions `τ`. -/
theorem subst_transpFill {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {m n : ℕ}
    (τ : CubeCat.mk m ⟶ CubeCat.mk n) (γ : Γ.obj (op ⟨n + 1⟩)) (φ : FreeDeMorgan n)
    (hconst : LineConst Γ γ φ) (a : A.obj (CubicalSet.restrict (CubeHom.inst0 n) γ)) :
    A.subst (CubeHom.lift τ) (A.transpFill γ φ hconst a).val ≍
      (A.transpFill (CubicalSet.restrict (CubeHom.lift τ) γ) (CubeHom.eval τ φ)
        (hconst.reindex τ)
        (A.toDepPresheaf.castObj (by
          rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.inst_comp_lift,
            CubeHom.comp_inst, CubeHom.eval_bot]) (A.subst τ a))).val := by
  unfold transpFill
  dsimp only
  have hγ' : CubicalSet.restrict (CubeHom.lift (CubeHom.lift τ))
      (CubicalSet.restrict (CubeHom.meetLast n) γ) =
      CubicalSet.restrict (CubeHom.meetLast m) (CubicalSet.restrict (CubeHom.lift τ) γ) := by
    rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, ← CubeHom.lift2_eq,
      CubeHom.lift2_comp_meetLast]
  have hφ' : CubeHom.eval (CubeHom.lift τ)
      ((FreeDeMorgan.var (Fin.last n))ᶜ ⊔ CubeHom.eval (CubeHom.weaken n) φ) =
      (FreeDeMorgan.var (Fin.last m))ᶜ ⊔ CubeHom.eval (CubeHom.weaken m) (CubeHom.eval τ φ) := by
    rw [CubeHom.eval_sup, CubeHom.eval_compl, CubeHom.lift_eval_last, CubeHom.lift_eval_weaken]
  refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.lift τ) _ _) ?_
  refine HEq.trans (A.subst_transp (CubeHom.lift τ) _ _ _ _) ?_
  refine HEq.trans (A.transp_heq hγ' hφ' _ _ ?_) (A.toDepPresheaf.castObj_heq _ _).symm
  refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
  refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.lift τ) _ _) ?_
  refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
  refine HEq.symm ?_
  refine HEq.trans (A.subst_comp (CubeHom.lift τ) (CubeHom.weaken n) a).symm ?_
  refine HEq.trans (A.subst_heq (CubeHom.lift_comp_weaken τ) rfl HEq.rfl) ?_
  refine HEq.trans (A.subst_comp (CubeHom.weaken m) τ a) ?_
  exact A.subst_heq rfl (by
    rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.inst_comp_lift,
      CubeHom.comp_inst, CubeHom.eval_bot]) (A.toDepPresheaf.castObj_heq _ _).symm

/-- Whenever `φ[σ] = ⊤`, evaluating `transpFill` at `(σ, r)` yields `A.subst σ a`,
independent of `r`. -/
theorem subst_snoc_transpFill_of_holds {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {m n : ℕ}
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) (r : FreeDeMorgan m)
    (γ : Γ.obj (op ⟨n + 1⟩)) (φ : FreeDeMorgan n) (hconst : LineConst Γ γ φ)
    (a : A.obj (CubicalSet.restrict (CubeHom.inst0 n) γ))
    (h : CubeHom.eval σ φ = ⊤) :
    A.subst (CubeHom.snoc σ r) (A.transpFill γ φ hconst a).val ≍ A.subst σ a := by
  refine HEq.trans (A.subst_heq (CubeHom.inst_comp_lift σ r).symm rfl HEq.rfl) ?_
  refine HEq.trans (A.subst_comp (CubeHom.inst r) (CubeHom.lift σ) _) ?_
  have hconst' : LineConst Γ (CubicalSet.restrict (CubeHom.lift σ) γ) (CubeHom.eval σ φ) :=
    hconst.reindex σ
  have hγeq : CubicalSet.restrict (CubeHom.lift σ) γ =
      CubicalSet.restrict (CubeHom.weaken m)
        (CubicalSet.restrict (CubeHom.inst0 m) (CubicalSet.restrict (CubeHom.lift σ) γ)) := by
    have h1' : 𝟙 (CubeCat.mk (m + 1)) =
        CubeHom.snoc (CubeHom.weaken m) (FreeDeMorgan.var (Fin.last m)) := by
      have he := CubeHom.eq_snoc_weaken (𝟙 (CubeCat.mk (m + 1)))
      rw [Category.id_comp, CubeHom.id_toFun] at he
      exact he
    calc
      CubicalSet.restrict (CubeHom.lift σ) γ
          = CubicalSet.restrict (𝟙 (CubeCat.mk (m + 1))) (CubicalSet.restrict (CubeHom.lift σ) γ) :=
        (CubicalSet.restrict_id _).symm
      _ = CubicalSet.restrict (CubeHom.snoc (CubeHom.weaken m) (FreeDeMorgan.var (Fin.last m)))
            (CubicalSet.restrict (CubeHom.lift σ) γ) := by rw [← h1']
      _ = CubicalSet.restrict (CubeHom.snoc (CubeHom.weaken m) ⊥)
            (CubicalSet.restrict (CubeHom.lift σ) γ) :=
        hconst' (CubeHom.weaken m) (FreeDeMorgan.var (Fin.last m))
          (by rw [h, CubeHom.eval_top])
      _ = CubicalSet.restrict (CubeHom.weaken m)
            (CubicalSet.restrict (CubeHom.inst0 m) (CubicalSet.restrict (CubeHom.lift σ) γ)) := by
        rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp,
          CubeHom.comp_inst, CubeHom.eval_bot]
  have h1 := A.subst_transpFill σ γ φ hconst a
  have h2 := A.transpFill_eq_const_of_top (CubicalSet.restrict (CubeHom.lift σ) γ)
    (CubeHom.eval σ φ) hconst'
    (A.toDepPresheaf.castObj (by
      rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.inst_comp_lift,
        CubeHom.comp_inst, CubeHom.eval_bot]) (A.subst σ a)) h
  refine HEq.trans (A.subst_heq rfl hγeq (HEq.trans h1 h2)) ?_
  refine HEq.trans (A.subst_comp (CubeHom.inst r) (CubeHom.weaken m) _).symm ?_
  refine HEq.trans (A.subst_heq (CubeHom.inst_comp_weaken r) rfl HEq.rfl) ?_
  exact HEq.trans (A.subst_id _) (A.toDepPresheaf.castObj_heq _ _)

/-- Transporting along a constant line is propositionally equal to the identity, without
assuming regularity (Section 2.3.2 & Section 4.3.3, derived from Proposition 2.1). -/
def transportRefl {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} (a : A.obj γ) :
    Path A.toDepPresheaf
      (A.toDepPresheaf.castObj (by
        rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id])
        (A.transport (CubicalSet.restrict (CubeHom.weaken n) γ)
          (A.toDepPresheaf.castObj (by
            rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]) a)))
      a :=
  let a' : A.obj (CubicalSet.restrict (CubeHom.inst0 n)
      (CubicalSet.restrict (CubeHom.weaken n) γ)) :=
    A.toDepPresheaf.castObj (by
      rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]) a
  let p := (A.transpFill (CubicalSet.restrict (CubeHom.weaken n) γ) ⊥ (LineConst.bot _) a').symm
  { val := A.toDepPresheaf.castObj (by
      rw [← CubicalSet.restrict_comp, CubeHom.revLast_comp_weaken]) p.val
    at0 := by
      refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.inst0 n) _ _) ?_
      rw [p.at0]
      exact HEq.trans (A.toDepPresheaf.castObj_heq _ _) (A.toDepPresheaf.castObj_heq _ _).symm
    at1 := by
      refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.inst1 n) _ _) ?_
      rw [p.at1]
      exact HEq.trans (A.toDepPresheaf.castObj_heq _ _) (A.toDepPresheaf.castObj_heq _ _) }

/-- Naturality of `transportRefl` under cube substitutions `σ`. -/
theorem subst_transportRefl {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {m n : ℕ}
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) {γ₁ : Γ.obj (op ⟨n⟩)} {γ₂ : Γ.obj (op ⟨m⟩)}
    (hγ : CubicalSet.restrict σ γ₁ = γ₂) {a₁ : A.obj γ₁} {a₂ : A.obj γ₂}
    (ha : A.subst σ a₁ ≍ a₂) :
    A.subst (CubeHom.lift σ) (A.transportRefl a₁).val ≍ (A.transportRefl a₂).val := by
  unfold transportRefl
  dsimp only
  refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.lift σ) _ _) ?_
  refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
  change A.subst (CubeHom.revLast m) _ ≍ A.subst (CubeHom.lift σ) (A.subst (CubeHom.revLast n) _)
  refine HEq.symm (HEq.trans (A.subst_comp (CubeHom.lift σ) (CubeHom.revLast n) _).symm ?_)
  refine HEq.trans (A.subst_heq (CubeHom.lift_comp_revLast σ) rfl HEq.rfl) ?_
  refine HEq.trans (A.subst_comp (CubeHom.revLast m) (CubeHom.lift σ) _) ?_
  have hline : CubicalSet.restrict (CubeHom.lift σ) (CubicalSet.restrict (CubeHom.weaken n) γ₁) =
      CubicalSet.restrict (CubeHom.weaken m) γ₂ := by
    rw [← CubicalSet.restrict_comp, CubeHom.lift_comp_weaken, CubicalSet.restrict_comp, hγ]
  refine A.subst_heq rfl hline ?_
  refine HEq.trans (A.subst_transpFill σ _ _ _ _) ?_
  refine A.transpFill_val_heq hline (CubeHom.eval_bot σ) _ _ ?_
  refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
  refine HEq.trans (A.toDepPresheaf.subst_castObj_heq σ _ _) ?_
  exact HEq.trans ha (A.toDepPresheaf.castObj_heq _ _).symm

private def compTube {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {n : ℕ}
    (γ : Γ.obj (op ⟨n + 1⟩)) (φ : FreeDeMorgan n)
    (u : PartialHetTube A.toDepPresheaf γ φ) :
    PartialTube A.toDepPresheaf (CubicalSet.restrict (CubeHom.inst1 n) γ) φ where
  app {m} σ r h :=
    A.toDepPresheaf.castObj (by
      rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp,
        Category.assoc, CubeHom.inst1_lift_snoc_joinLast, CubeHom.comp_inst, CubeHom.eval_top])
      (A.transp
        (CubicalSet.restrict (CubeHom.lift (CubeHom.snoc σ r))
          (CubicalSet.restrict (CubeHom.joinLast n) γ))
        r
        (fun {k} τ s hs ↦
          LineConst.reindex (LineConst.joinLast γ) (CubeHom.snoc σ r) τ s
            (by rwa [CubeHom.eval_var, CubeHom.snoc_toFun_last]))
        (A.toDepPresheaf.castObj (by
          rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp,
            Category.assoc, CubeHom.inst0_lift_snoc_joinLast]) (u.app σ r h)))
  natural {k m} τ σ r h := by
    refine HEq.trans (A.toDepPresheaf.subst_castObj_heq τ _ _) ?_
    refine HEq.trans (A.subst_transp τ _ _ _ _) ?_
    refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
    refine A.transp_heq (by
      rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp,
        ← CubicalSet.restrict_comp, ← CubeHom.lift_comp,
        CubeHom.comp_snoc]) rfl _ _ ?_
    refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
    refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
    refine HEq.trans (A.toDepPresheaf.subst_castObj_heq τ _ _) ?_
    exact u.natural τ σ r h

private theorem compTube_agree {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {n : ℕ}
    (γ : Γ.obj (op ⟨n + 1⟩)) (φ : FreeDeMorgan n)
    (u : PartialHetTube A.toDepPresheaf γ φ)
    (a₀ : A.obj (CubicalSet.restrict (CubeHom.inst0 n) γ))
    (hagree : ∀ {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤),
      A.subst σ a₀ ≍ u.app σ ⊥ h)
    {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤) :
    A.subst σ (A.transport γ a₀) = (compTube A γ φ u).app σ ⊥ h := by
  apply eq_of_heq
  refine HEq.trans (A.subst_transport σ γ a₀) ?_
  refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
  refine A.transp_heq (by
    rw [← CubicalSet.restrict_comp, CubeHom.lift_snoc_bot_joinLast]) rfl _ _ ?_
  refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
  refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
  exact hagree σ h

/-- Derived heterogeneous composition `comp` from `hcomp` and `transp` (Section 2.3.2):
transports each tube slice `u(r)` forward along `k ↦ γ(r ∨ k)` with constancy formula `r`,
then performs `hcomp` in the fiber `A(γ 1)`. -/
def comp {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {n : ℕ}
    (γ : Γ.obj (op ⟨n + 1⟩)) (φ : FreeDeMorgan n)
    (u : PartialHetTube A.toDepPresheaf γ φ)
    (a₀ : A.obj (CubicalSet.restrict (CubeHom.inst0 n) γ))
    (hagree : ∀ {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤),
      A.subst σ a₀ ≍ u.app σ ⊥ h) :
    A.obj (CubicalSet.restrict (CubeHom.inst1 n) γ) :=
  A.hcomp (CubicalSet.restrict (CubeHom.inst1 n) γ) φ
    (compTube A γ φ u) (A.transport γ a₀) (compTube_agree A γ φ u a₀ hagree)

/-- Heterogeneous congruence for `comp`. -/
theorem comp_heq {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {n : ℕ}
    {γ₁ γ₂ : Γ.obj (op ⟨n + 1⟩)} (hγ : γ₁ = γ₂) {φ₁ φ₂ : FreeDeMorgan n} (hφ : φ₁ = φ₂)
    {u₁ : PartialHetTube A.toDepPresheaf γ₁ φ₁} {u₂ : PartialHetTube A.toDepPresheaf γ₂ φ₂}
    (hu : u₁ ≍ u₂)
    {a₁ : A.obj (CubicalSet.restrict (CubeHom.inst0 n) γ₁)}
    {a₂ : A.obj (CubicalSet.restrict (CubeHom.inst0 n) γ₂)} (ha : a₁ ≍ a₂)
    (hagree₁ : ∀ {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ₁ = ⊤),
      A.subst σ a₁ ≍ u₁.app σ ⊥ h)
    (hagree₂ : ∀ {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ₂ = ⊤),
      A.subst σ a₂ ≍ u₂.app σ ⊥ h) :
    A.comp γ₁ φ₁ u₁ a₁ hagree₁ ≍ A.comp γ₂ φ₂ u₂ a₂ hagree₂ := by
  subst hγ; subst hφ; cases hu; cases ha; exact HEq.rfl

/-- Boundary computation law for `comp`: whenever `φ[σ] = ⊤`, substituting `comp` along `σ`
yields the tube top `u.app σ ⊤ h`. -/
theorem subst_comp_of_holds {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {m n : ℕ}
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) (γ : Γ.obj (op ⟨n + 1⟩)) (φ : FreeDeMorgan n)
    (u : PartialHetTube A.toDepPresheaf γ φ)
    (a₀ : A.obj (CubicalSet.restrict (CubeHom.inst0 n) γ))
    (hagree : ∀ {k : ℕ} (τ : CubeCat.mk k ⟶ CubeCat.mk n) (h : CubeHom.eval τ φ = ⊤),
      A.subst τ a₀ ≍ u.app τ ⊥ h)
    (h : CubeHom.eval σ φ = ⊤) :
    A.subst σ (A.comp γ φ u a₀ hagree) ≍ u.app σ ⊤ h := by
  unfold comp
  rw [A.subst_hcomp_of_holds σ _ φ (compTube A γ φ u) (A.transport γ a₀)
    (compTube_agree A γ φ u a₀ hagree) h]
  refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
  refine HEq.trans (A.transp_eq _ _ _ _ rfl) ?_
  exact A.toDepPresheaf.castObj_heq _ _

/-- Naturality of `comp` under cube substitutions `τ`. -/
theorem subst_comp_nat {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {m n : ℕ}
    (τ : CubeCat.mk m ⟶ CubeCat.mk n) (γ : Γ.obj (op ⟨n + 1⟩)) (φ : FreeDeMorgan n)
    (u : PartialHetTube A.toDepPresheaf γ φ)
    (a₀ : A.obj (CubicalSet.restrict (CubeHom.inst0 n) γ))
    (hagree : ∀ {k : ℕ} (ρ : CubeCat.mk k ⟶ CubeCat.mk n) (h : CubeHom.eval ρ φ = ⊤),
      A.subst ρ a₀ ≍ u.app ρ ⊥ h) :
    A.subst τ (A.comp γ φ u a₀ hagree) ≍
      A.comp (CubicalSet.restrict (CubeHom.lift τ) γ) (CubeHom.eval τ φ) (u.reindex τ)
        (A.toDepPresheaf.castObj (by
          rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.inst_comp_lift,
            CubeHom.comp_inst, CubeHom.eval_bot]) (A.subst τ a₀))
        (fun σ h ↦ by
          refine HEq.trans (A.toDepPresheaf.subst_castObj_heq σ _ _) ?_
          refine HEq.trans (A.subst_comp σ τ a₀).symm ?_
          exact HEq.trans (hagree (σ ≫ τ) (by rwa [CubeHom.eval_comp]))
            (A.toDepPresheaf.castObj_heq _ _).symm) := by
  unfold comp
  rw [A.subst_hcomp τ _ φ (compTube A γ φ u) (A.transport γ a₀)
    (compTube_agree A γ φ u a₀ hagree)]
  refine A.hcomp_heq (by
    rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.inst_comp_lift,
      CubeHom.comp_inst, CubeHom.eval_top]) rfl ?_ (A.subst_transport τ γ a₀) _ _
  have hctx : CubicalSet.restrict τ (CubicalSet.restrict (CubeHom.inst1 n) γ) =
      CubicalSet.restrict (CubeHom.inst1 m) (CubicalSet.restrict (CubeHom.lift τ) γ) := by
    rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.inst_comp_lift,
      CubeHom.comp_inst, CubeHom.eval_top]
  apply heq_of_eqRec_eq (congrArg (fun x ↦ PartialTube A.toDepPresheaf x (CubeHom.eval τ φ)) hctx)
  apply PartialTube.ext
  funext k σ r h
  apply eq_of_heq
  have hrec : ∀ {γ₁ γ₂ : Γ.obj (op ⟨m⟩)} (heq : γ₁ = γ₂)
      (v : PartialTube A.toDepPresheaf γ₁ (CubeHom.eval τ φ)),
      (congrArg (fun x ↦ PartialTube A.toDepPresheaf x (CubeHom.eval τ φ)) heq ▸ v).app σ r h ≍
        v.app σ r h := by
    rintro _ _ rfl _; exact HEq.rfl
  refine HEq.trans (hrec hctx _) ?_
  refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
  refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
  refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
  refine A.transp_heq (by
    rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp,
      Category.assoc, ← CubeHom.lift2_comp_joinLast, CubeHom.lift2_eq,
      ← Category.assoc, ← CubeHom.lift_comp, CubeHom.snoc_comp_lift]) rfl _ _ ?_
  refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
  refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
  exact (A.toDepPresheaf.castObj_heq _ _).symm

private def hfillTube {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {n : ℕ}
    (γ : Γ.obj (op ⟨n⟩)) (φ : FreeDeMorgan n)
    (u : PartialTube A.toDepPresheaf γ φ) (a₀ : A.obj γ)
    (hagree : ∀ {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤),
      A.subst σ a₀ = u.app σ ⊥ h) :
    PartialTube A.toDepPresheaf (CubicalSet.restrict (CubeHom.weaken n) γ)
      (CubeHom.eval (CubeHom.weaken n) φ ⊔ (FreeDeMorgan.var (Fin.last n))ᶜ) :=
  PartialTube.or
    { app := fun σ r h ↦
        A.toDepPresheaf.castObj (CubicalSet.restrict_comp σ (CubeHom.weaken n) γ)
          (u.app (σ ≫ CubeHom.weaken n) (σ.toFun (Fin.last n) ⊓ r)
            (by rwa [CubeHom.eval_comp]))
      natural := fun τ σ r h ↦ by
        refine HEq.trans (A.toDepPresheaf.subst_castObj_heq τ _ _) ?_
        refine HEq.trans (u.natural τ (σ ≫ CubeHom.weaken n) _ _) ?_
        refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
        exact u.app_heq (Category.assoc τ σ (CubeHom.weaken n))
          (by rw [CubeHom.eval_inf, CubeHom.comp_toFun]) _ _ }
    (PartialTube.const A.toDepPresheaf (FreeDeMorgan.var (Fin.last n))ᶜ
      (A.subst (CubeHom.weaken n) a₀))
    (fun σ r h₁ h₂ ↦ eq_of_heq (by
      rw [CubeHom.eval_compl, CubeHom.eval_var, DeMorganAlgebra.compl_eq_top_iff] at h₂
      refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
      refine HEq.trans (u.app_heq rfl (by rw [h₂, bot_inf_eq]) _
        (by rwa [CubeHom.eval_comp])) ?_
      rw [← hagree (σ ≫ CubeHom.weaken n) (by rwa [CubeHom.eval_comp])]
      exact A.subst_comp σ (CubeHom.weaken n) a₀))

private theorem hfillTube_agree {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {n : ℕ}
    (γ : Γ.obj (op ⟨n⟩)) (φ : FreeDeMorgan n)
    (u : PartialTube A.toDepPresheaf γ φ) (a₀ : A.obj γ)
    (hagree : ∀ {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤),
      A.subst σ a₀ = u.app σ ⊥ h)
    {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk (n + 1))
    (h : CubeHom.eval σ
      (CubeHom.eval (CubeHom.weaken n) φ ⊔ (FreeDeMorgan.var (Fin.last n))ᶜ) = ⊤) :
    A.subst σ (A.subst (CubeHom.weaken n) a₀) = (hfillTube A γ φ u a₀ hagree).app σ ⊥ h := by
  unfold hfillTube
  by_cases h₁ : CubeHom.eval σ (CubeHom.eval (CubeHom.weaken n) φ) = ⊤
  · rw [PartialTube.or_left _ _ _ _ _ h h₁]
    apply eq_of_heq
    refine HEq.trans (A.subst_comp σ (CubeHom.weaken n) a₀).symm ?_
    rw [hagree (σ ≫ CubeHom.weaken n) (by rwa [CubeHom.eval_comp])]
    have h₁' : CubeHom.eval (σ ≫ CubeHom.weaken n) φ = ⊤ := by rwa [CubeHom.eval_comp]
    refine HEq.trans (u.app_heq rfl (r₂ := σ.toFun (Fin.last n) ⊓ ⊥)
      (inf_bot_eq _).symm h₁' h₁') ?_
    exact (A.toDepPresheaf.castObj_heq _ _).symm
  · have h₂ : CubeHom.eval σ (FreeDeMorgan.var (Fin.last n))ᶜ = ⊤ :=
      ((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left h₁
    rw [PartialTube.or_right _ _ _ _ _ h h₂]
    rfl

/-- Derived homogeneous filling `hfill` from `hcomp` (Section 2.3.2): produces a 1-cube in `A`
connecting `a₀` (at `0`) to `A.hcomp γ φ u a₀ hagree` (at `1`), agreeing with `u` on `φ`. -/
def hfill {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {n : ℕ}
    (γ : Γ.obj (op ⟨n⟩)) (φ : FreeDeMorgan n)
    (u : PartialTube A.toDepPresheaf γ φ) (a₀ : A.obj γ)
    (hagree : ∀ {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤),
      A.subst σ a₀ = u.app σ ⊥ h) :
    Path A.toDepPresheaf a₀ (A.hcomp γ φ u a₀ hagree) where
  val :=
    A.hcomp (CubicalSet.restrict (CubeHom.weaken n) γ)
      (CubeHom.eval (CubeHom.weaken n) φ ⊔ (FreeDeMorgan.var (Fin.last n))ᶜ)
      (hfillTube A γ φ u a₀ hagree)
      (A.subst (CubeHom.weaken n) a₀)
      (hfillTube_agree A γ φ u a₀ hagree)
  at0 := by
    have h0 : CubeHom.eval (CubeHom.inst0 n)
        (CubeHom.eval (CubeHom.weaken n) φ ⊔ (FreeDeMorgan.var (Fin.last n))ᶜ) = ⊤ := by
      rw [CubeHom.eval_sup, CubeHom.eval_compl, CubeHom.inst_eval_last,
        DeMorganAlgebra.compl_bot, sup_top_eq]
    rw [A.subst_hcomp_of_holds (CubeHom.inst0 n) _ _ (hfillTube A γ φ u a₀ hagree) _
      (hfillTube_agree A γ φ u a₀ hagree) h0]
    have h2 : CubeHom.eval (CubeHom.inst0 n) (FreeDeMorgan.var (Fin.last n))ᶜ = ⊤ := by
      rw [CubeHom.eval_compl, CubeHom.inst_eval_last, DeMorganAlgebra.compl_bot]
    unfold hfillTube
    rw [PartialTube.or_right _ _ _ _ _ h0 h2]
    change A.subst (CubeHom.inst0 n) (A.subst (CubeHom.weaken n) a₀) ≍ a₀
    exact HEq.trans (A.subst_comp (CubeHom.inst0 n) (CubeHom.weaken n) a₀).symm
      (HEq.trans (A.subst_heq (CubeHom.inst_comp_weaken ⊥) rfl HEq.rfl) (A.subst_id a₀))
  at1 := by
    rw [A.subst_hcomp (CubeHom.inst1 n) _ _ (hfillTube A γ φ u a₀ hagree) _
      (hfillTube_agree A γ φ u a₀ hagree)]
    refine A.hcomp_heq (by
      rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id])
      (by
        rw [CubeHom.eval_sup, CubeHom.inst_eval_weaken, CubeHom.eval_compl,
          CubeHom.inst_eval_last, DeMorganAlgebra.compl_top, sup_bot_eq]) ?_
      (HEq.trans (A.subst_comp (CubeHom.inst1 n) (CubeHom.weaken n) a₀).symm
        (HEq.trans (A.subst_heq (CubeHom.inst_comp_weaken ⊤) rfl HEq.rfl) (A.subst_id a₀))) _ _
    have hγ : CubicalSet.restrict (CubeHom.inst1 n) (CubicalSet.restrict (CubeHom.weaken n) γ) =
        γ := by
      rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]
    have hφ : CubeHom.eval (CubeHom.inst1 n)
        (CubeHom.eval (CubeHom.weaken n) φ ⊔ (FreeDeMorgan.var (Fin.last n))ᶜ) = φ := by
      rw [CubeHom.eval_sup, CubeHom.inst_eval_weaken, CubeHom.eval_compl,
        CubeHom.inst_eval_last, DeMorganAlgebra.compl_top, sup_bot_eq]
    have hty : PartialTube A.toDepPresheaf
        (CubicalSet.restrict (CubeHom.inst1 n) (CubicalSet.restrict (CubeHom.weaken n) γ))
        (CubeHom.eval (CubeHom.inst1 n)
          (CubeHom.eval (CubeHom.weaken n) φ ⊔ (FreeDeMorgan.var (Fin.last n))ᶜ)) =
        PartialTube A.toDepPresheaf γ φ := by
      rw [hγ, hφ]
    apply heq_of_eqRec_eq hty
    apply PartialTube.ext
    funext m σ r h
    apply eq_of_heq
    have hrec : ∀ {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} {ψ₁ ψ₂ : FreeDeMorgan n}
        (h1 : γ₁ = γ₂) (h2 : ψ₁ = ψ₂) (v : PartialTube A.toDepPresheaf γ₁ ψ₁)
        (hp : CubeHom.eval σ ψ₂ = ⊤),
        ((by rw [h1, h2] : PartialTube A.toDepPresheaf γ₁ ψ₁ =
          PartialTube A.toDepPresheaf γ₂ ψ₂) ▸ v).app σ r hp ≍
          v.app σ r (by rwa [h2]) := by
      rintro _ _ _ _ rfl rfl _ _; exact HEq.rfl
    refine HEq.trans (hrec hγ hφ _ h) ?_
    refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
    have h₁ : CubeHom.eval (σ ≫ CubeHom.inst1 n) (CubeHom.eval (CubeHom.weaken n) φ) = ⊤ := by
      rwa [← CubeHom.eval_comp, Category.assoc, CubeHom.inst_comp_weaken, Category.comp_id]
    unfold hfillTube
    rw [PartialTube.or_left _ _ _ _ _ _ h₁]
    refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
    exact u.app_heq (by rw [Category.assoc, CubeHom.inst_comp_weaken, Category.comp_id])
      (by rw [CubeHom.comp_inst, CubeHom.snoc_toFun_last, CubeHom.eval_top, top_inf_eq]) _ _

/-- Agreement of `hfill` with `u` whenever `φ[σ] = ⊤`. -/
theorem hfill_of_holds {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {m n : ℕ}
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) (r : FreeDeMorgan m)
    (γ : Γ.obj (op ⟨n⟩)) (φ : FreeDeMorgan n)
    (u : PartialTube A.toDepPresheaf γ φ) (a₀ : A.obj γ)
    (hagree : ∀ {k : ℕ} (τ : CubeCat.mk k ⟶ CubeCat.mk n) (h : CubeHom.eval τ φ = ⊤),
      A.subst τ a₀ = u.app τ ⊥ h)
    (h : CubeHom.eval σ φ = ⊤) :
    (A.hfill γ φ u a₀ hagree).evalAt σ r = u.app σ r h := by
  apply eq_of_heq
  refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
  unfold hfill
  dsimp only
  have h₁ : CubeHom.eval (CubeHom.snoc σ r) (CubeHom.eval (CubeHom.weaken n) φ) = ⊤ := by
    rwa [← CubeHom.eval_comp, CubeHom.snoc_comp_weaken]
  have hsup : CubeHom.eval (CubeHom.snoc σ r)
      (CubeHom.eval (CubeHom.weaken n) φ ⊔ (FreeDeMorgan.var (Fin.last n))ᶜ) = ⊤ := by
    rw [CubeHom.eval_sup, h₁, top_sup_eq]
  rw [A.subst_hcomp_of_holds (CubeHom.snoc σ r) _ _ (hfillTube A γ φ u a₀ hagree) _
    (hfillTube_agree A γ φ u a₀ hagree) hsup]
  unfold hfillTube
  rw [PartialTube.or_left _ _ _ _ _ hsup h₁]
  refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
  exact u.app_heq (CubeHom.snoc_comp_weaken σ r)
    (by rw [CubeHom.snoc_toFun_last, inf_top_eq]) _ _

/-- Naturality of `hfill` under cube substitutions `τ`. -/
theorem subst_hfill {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {m n : ℕ}
    (τ : CubeCat.mk m ⟶ CubeCat.mk n) (γ : Γ.obj (op ⟨n⟩)) (φ : FreeDeMorgan n)
    (u : PartialTube A.toDepPresheaf γ φ) (a₀ : A.obj γ)
    (hagree : ∀ {k : ℕ} (σ : CubeCat.mk k ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤),
      A.subst σ a₀ = u.app σ ⊥ h) :
    A.subst (CubeHom.lift τ) (A.hfill γ φ u a₀ hagree).val ≍
      (A.hfill (CubicalSet.restrict τ γ) (CubeHom.eval τ φ) (u.reindex τ) (A.subst τ a₀)
        (fun σ h ↦ eq_of_heq (by
          refine HEq.trans (A.subst_comp σ τ a₀).symm ?_
          refine HEq.trans (heq_of_eq (hagree (σ ≫ τ) (by rwa [CubeHom.eval_comp]))) ?_
          exact (A.toDepPresheaf.castObj_heq _ _).symm))).val := by
  unfold hfill
  dsimp only
  rw [A.subst_hcomp (CubeHom.lift τ) _ _ (hfillTube A γ φ u a₀ hagree) _
    (hfillTube_agree A γ φ u a₀ hagree)]
  have hγ : CubicalSet.restrict (CubeHom.lift τ) (CubicalSet.restrict (CubeHom.weaken n) γ) =
      CubicalSet.restrict (CubeHom.weaken m) (CubicalSet.restrict τ γ) := by
    rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.lift_comp_weaken]
  have hφ : CubeHom.eval (CubeHom.lift τ)
      (CubeHom.eval (CubeHom.weaken n) φ ⊔ (FreeDeMorgan.var (Fin.last n))ᶜ) =
      CubeHom.eval (CubeHom.weaken m) (CubeHom.eval τ φ) ⊔ (FreeDeMorgan.var (Fin.last m))ᶜ := by
    rw [CubeHom.eval_sup, CubeHom.eval_compl, CubeHom.lift_eval_weaken, CubeHom.lift_eval_last]
  refine A.hcomp_heq hγ hφ ?_ (by
    refine HEq.trans (A.subst_comp (CubeHom.lift τ) (CubeHom.weaken n) a₀).symm ?_
    refine HEq.trans (A.subst_heq (CubeHom.lift_comp_weaken τ) rfl HEq.rfl) ?_
    exact A.subst_comp (CubeHom.weaken m) τ a₀) _ _
  have hty : PartialTube A.toDepPresheaf
      (CubicalSet.restrict (CubeHom.lift τ) (CubicalSet.restrict (CubeHom.weaken n) γ))
      (CubeHom.eval (CubeHom.lift τ)
        (CubeHom.eval (CubeHom.weaken n) φ ⊔ (FreeDeMorgan.var (Fin.last n))ᶜ)) =
      PartialTube A.toDepPresheaf
        (CubicalSet.restrict (CubeHom.weaken m) (CubicalSet.restrict τ γ))
        (CubeHom.eval (CubeHom.weaken m) (CubeHom.eval τ φ) ⊔ (FreeDeMorgan.var (Fin.last m))ᶜ) :=
    by rw [hγ, hφ]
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
  refine HEq.trans (PartialTube.reindex_app_heq _ _ _ _ _) ?_
  unfold hfillTube
  by_cases h₁ : CubeHom.eval σ (CubeHom.eval (CubeHom.weaken m) (CubeHom.eval τ φ)) = ⊤
  · have h₁' : CubeHom.eval (σ ≫ CubeHom.lift τ) (CubeHom.eval (CubeHom.weaken n) φ) = ⊤ := by
      rwa [CubeHom.eval_comp, CubeHom.lift_eval_weaken]
    rw [PartialTube.or_left _ _ _ _ _ _ h₁', PartialTube.or_left _ _ _ _ _ _ h₁]
    refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
    refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
    refine HEq.trans (PartialTube.reindex_app_heq _ _ _ _ _) ?_
    exact u.app_heq (by rw [Category.assoc, ← CubeHom.lift_comp_weaken, ← Category.assoc])
      (by rw [← CubeHom.eval_var, ← CubeHom.eval_var, CubeHom.eval_comp,
        CubeHom.lift_eval_last]) _ _
  · have h₂ : CubeHom.eval σ (FreeDeMorgan.var (Fin.last m))ᶜ = ⊤ :=
      ((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left h₁
    have h₂' : CubeHom.eval (σ ≫ CubeHom.lift τ) (FreeDeMorgan.var (Fin.last n))ᶜ = ⊤ := by
      rwa [CubeHom.eval_comp, CubeHom.eval_compl, CubeHom.lift_eval_last]
    rw [PartialTube.or_right _ _ _ _ _ _ h₂', PartialTube.or_right _ _ _ _ _ _ h₂]
    change A.subst (σ ≫ CubeHom.lift τ) (A.subst (CubeHom.weaken n) a₀) ≍
      A.subst σ (A.subst (CubeHom.weaken m) (A.subst τ a₀))
    refine HEq.trans (A.subst_comp (σ ≫ CubeHom.lift τ) (CubeHom.weaken n) a₀).symm ?_
    refine HEq.symm (HEq.trans (A.subst_comp σ (CubeHom.weaken m) (A.subst τ a₀)).symm ?_)
    refine HEq.trans (A.subst_comp (σ ≫ CubeHom.weaken m) τ a₀).symm ?_
    exact A.subst_heq (by rw [Category.assoc, ← CubeHom.lift_comp_weaken, ← Category.assoc])
      rfl HEq.rfl

end KanType

end Papers.arxiv_2511_21209
