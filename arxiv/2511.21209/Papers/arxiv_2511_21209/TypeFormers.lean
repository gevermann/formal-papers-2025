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

public import Papers.arxiv_2511_21209.KanDerived

/-!
# Cubical Type Formers: Discrete, Empty, Dependent Pair, and Dependent Function

This module constructs the discrete, empty, dependent pair (`Σ`), and dependent function (`Π`)
Kan cubical type formers used in Sections 2.3–2.5 and 4.3–4.4 of `arXiv:2511.21209` in the
De Morgan cubical set model. Coproduct and path Kan types live in
`Papers.arxiv_2511_21209.SumPathTypes`.

## Main definitions

* `Papers.arxiv_2511_21209.KanType.discrete` and `KanType.empty`: discrete Kan types
  (constant presheaves) and the empty type `⊥`.
* `Papers.arxiv_2511_21209.KanType.sigma`: dependent pair type `Σ x : A, B x` with Kan
  `hcomp` (via `hfill` and `comp`) and `transp` (via `transpFill`).
* `Papers.arxiv_2511_21209.PiEl` and `KanType.pi`: dependent function type `(x : A) → B x`
  with pointwise `hcomp` and backward/forward `transp`.
-/

public section

namespace Papers.arxiv_2511_21209

open CategoryTheory Opposite

universe u v w

namespace KanType

/-! ### Discrete and Empty Kan Types -/

/-- The discrete dependent presheaf with constant fiber `X`. -/
@[expose]
def discreteDep (Γ : CubicalSet.{u}) (X : Type v) : DepPresheaf.{u, v} Γ where
  obj _ := X
  subst {_ _} _ {_} x := x
  subst_id _ := HEq.rfl
  subst_comp {_ _ _} _ _ {_} _ := HEq.rfl

/-- Homogeneous composition on a discrete type is constant (`a₀`). -/
def discreteHcomp (Γ : CubicalSet.{u}) (X : Type v) {n : ℕ}
    (γ : Γ.obj (op ⟨n⟩)) (φ : FreeDeMorgan n)
    (_u : PartialTube (discreteDep Γ X) γ φ) (a₀ : X)
    (_hagree : ∀ {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤),
      a₀ = _u.app σ ⊥ h) : X :=
  a₀

/-- Boundary law for `discreteHcomp` via Yoneda constancy along the fresh interval variable. -/
theorem discreteHcomp_eq (Γ : CubicalSet.{u}) (X : Type v) {n : ℕ}
    (γ : Γ.obj (op ⟨n⟩)) (φ : FreeDeMorgan n)
    (u : PartialTube (discreteDep Γ X) γ φ) (a₀ : X)
    (hagree : ∀ {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤),
      a₀ = u.app σ ⊥ h)
    (hφ : φ = ⊤) :
    discreteHcomp Γ X γ φ u a₀ hagree ≍
      u.app (𝟙 (CubeCat.mk n)) ⊤ (by rw [CubeHom.eval_id, hφ]) := by
  apply heq_of_eq
  unfold discreteHcomp
  have hw : CubeHom.eval (CubeHom.weaken n) φ = ⊤ := by rw [hφ, CubeHom.eval_top]
  let y : X := u.app (CubeHom.weaken n) (FreeDeMorgan.var (Fin.last n)) hw
  have h0 : y = u.app (𝟙 (CubeCat.mk n)) ⊥ (by rw [CubeHom.eval_id, hφ]) := by
    apply eq_of_heq
    have hn := u.natural (CubeHom.inst0 n) (CubeHom.weaken n) (FreeDeMorgan.var (Fin.last n)) hw
    refine HEq.trans hn ?_
    exact u.app_heq (CubeHom.inst_comp_weaken ⊥) (CubeHom.inst_eval_last ⊥) _ _
  have h1 : y = u.app (𝟙 (CubeCat.mk n)) ⊤ (by rw [CubeHom.eval_id, hφ]) := by
    apply eq_of_heq
    have hn := u.natural (CubeHom.inst1 n) (CubeHom.weaken n) (FreeDeMorgan.var (Fin.last n)) hw
    refine HEq.trans hn ?_
    exact u.app_heq (CubeHom.inst_comp_weaken ⊤) (CubeHom.inst_eval_last ⊤) _ _
  exact (hagree (𝟙 (CubeCat.mk n)) (by rw [CubeHom.eval_id, hφ])).trans (h0.symm.trans h1)

/-- Naturality of `discreteHcomp`. -/
theorem subst_discreteHcomp (Γ : CubicalSet.{u}) (X : Type v) {m n : ℕ}
    (τ : CubeCat.mk m ⟶ CubeCat.mk n) (γ : Γ.obj (op ⟨n⟩)) (φ : FreeDeMorgan n)
    (u : PartialTube (discreteDep Γ X) γ φ) (a₀ : X)
    (hagree : ∀ {k : ℕ} (σ : CubeCat.mk k ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤),
      a₀ = u.app σ ⊥ h) :
    (discreteDep Γ X).subst (γ := γ) τ (discreteHcomp Γ X γ φ u a₀ hagree) =
      discreteHcomp Γ X (CubicalSet.restrict τ γ) (CubeHom.eval τ φ) (u.reindex τ) a₀
        (fun σ h ↦ eq_of_heq (HEq.trans (heq_of_eq (hagree (σ ≫ τ) (by rwa [CubeHom.eval_comp])))
          (PartialTube.reindex_app_heq u τ σ ⊥ h).symm)) := by rfl

/-- Discrete Kan type over `Γ` with constant fiber `X`. -/
@[expose]
def discrete (Γ : CubicalSet.{u}) (X : Type v) : KanType.{u, v} Γ where
  toDepPresheaf := discreteDep Γ X
  hcomp := discreteHcomp Γ X
  hcomp_eq := discreteHcomp_eq Γ X
  subst_hcomp := subst_discreteHcomp Γ X
  transp _ _ _ a₀ := a₀
  transp_eq _ _ _ _ _ := HEq.rfl
  subst_transp τ _ _ _ a₀ := ((discreteDep Γ X).castObj_heq _ ((discreteDep Γ X).subst τ a₀)).symm

/-- The empty Kan type `⊥` over `Γ`. -/
@[expose]
def empty (Γ : CubicalSet.{u}) : KanType.{u, v} Γ :=
  discrete Γ PEmpty.{v + 1}

/-! ### Dependent Pair Type (`Σ x : A, B x`) -/

/-- Underlying dependent presheaf of `Σ x : A, B x`. -/
@[expose]
def sigmaDep {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ)
    (B : DepPresheaf.{max u v, w} A.ext) : DepPresheaf.{u, max v w} Γ where
  obj γ := Σ a : A.obj γ, B.obj ⟨γ, a⟩
  subst {_ _} σ {_} p := ⟨A.subst σ p.1, B.subst σ p.2⟩
  subst_id {n} {γ} p := by
    refine heq_of_eqRec_eq (congrArg (fun x ↦ Σ a : A.obj x, B.obj ⟨x, a⟩)
      (CubicalSet.restrict_id γ)) ?_
    have h1 : ∀ {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂) (p : Σ a : A.obj γ₁, B.obj ⟨γ₁, a⟩)
        (q : Σ a : A.obj γ₂, B.obj ⟨γ₂, a⟩), p.1 ≍ q.1 → p.2 ≍ q.2 →
        (congrArg (fun x ↦ Σ a : A.obj x, B.obj ⟨x, a⟩) hγ ▸ p) = q := by
      rintro _ _ rfl ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h₁ h₂
      cases eq_of_heq h₁
      cases eq_of_heq h₂
      rfl
    exact h1 (CubicalSet.restrict_id γ) _ _ (A.subst_id p.1) (B.subst_id p.2)
  subst_comp {k m n} τ σ {γ} p := by
    refine heq_of_eqRec_eq (congrArg (fun x ↦ Σ a : A.obj x, B.obj ⟨x, a⟩)
      (CubicalSet.restrict_comp τ σ γ)) ?_
    have h1 : ∀ {γ₁ γ₂ : Γ.obj (op ⟨k⟩)} (hγ : γ₁ = γ₂) (p : Σ a : A.obj γ₁, B.obj ⟨γ₁, a⟩)
        (q : Σ a : A.obj γ₂, B.obj ⟨γ₂, a⟩), p.1 ≍ q.1 → p.2 ≍ q.2 →
        (congrArg (fun x ↦ Σ a : A.obj x, B.obj ⟨x, a⟩) hγ ▸ p) = q := by
      rintro _ _ rfl ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h₁ h₂
      cases eq_of_heq h₁
      cases eq_of_heq h₂
      rfl
    exact h1 (CubicalSet.restrict_comp τ σ γ) _ _ (A.subst_comp τ σ p.1) (B.subst_comp τ σ p.2)

private theorem sigma_heq_mk {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{max u v, w} A.ext} {n : ℕ}
    {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂)
    {a₁ : A.obj γ₁} {a₂ : A.obj γ₂} (ha : a₁ ≍ a₂)
    {b₁ : B.obj ⟨γ₁, a₁⟩} {b₂ : B.obj ⟨γ₂, a₂⟩} (hb : b₁ ≍ b₂) :
    (⟨a₁, b₁⟩ : (sigmaDep A B).obj γ₁) ≍ (⟨a₂, b₂⟩ : (sigmaDep A B).obj γ₂) := by
  subst hγ; cases ha; cases hb; exact HEq.rfl

private def sigmaFstTube {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{max u v, w} A.ext} {n : ℕ} {γ : Γ.obj (op ⟨n⟩)} {φ : FreeDeMorgan n}
    (u : PartialTube (sigmaDep A B) γ φ) : PartialTube A γ φ where
  app σ r h := (u.app σ r h).1
  natural {k m} τ σ r h := by
    have hn := u.natural τ σ r h
    have hproj : ∀ {γ₁ γ₂ : Γ.obj (op ⟨k⟩)} (hγ : γ₁ = γ₂)
        {p₁ : (sigmaDep A B).obj γ₁} {p₂ : (sigmaDep A B).obj γ₂},
        p₁ ≍ p₂ → p₁.1 ≍ p₂.1 := by
      rintro _ _ rfl _ _ hp; cases hp; exact HEq.rfl
    exact hproj (CubicalSet.restrict_comp τ σ γ).symm hn

private theorem sigmaFstTube_agree {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{max u v, w} A.ext} {n : ℕ} {γ : Γ.obj (op ⟨n⟩)} {φ : FreeDeMorgan n}
    (u : PartialTube (sigmaDep A B) γ φ) (p₀ : (sigmaDep A B).obj γ)
    (hagree : ∀ {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤),
      (sigmaDep A B).subst σ p₀ = u.app σ ⊥ h)
    {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤) :
    A.subst σ p₀.1 = (sigmaFstTube u).app σ ⊥ h :=
  congrArg Sigma.fst (hagree σ h)

private theorem ext_path_inst0 {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} {a₀ a₁ : A.obj γ} (p : Path A a₀ a₁) :
    CubicalSet.restrict (Γ := A.ext) (CubeHom.inst0 n)
      ⟨CubicalSet.restrict (CubeHom.weaken n) γ, p.val⟩ = ⟨γ, a₀⟩ := by
  rw [DepPresheaf.restrict_ext]
  apply Sigma.ext
  · dsimp only
    rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]
  · exact p.at0

private theorem ext_path_inst1 {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} {a₀ a₁ : A.obj γ} (p : Path A a₀ a₁) :
    CubicalSet.restrict (Γ := A.ext) (CubeHom.inst1 n)
      ⟨CubicalSet.restrict (CubeHom.weaken n) γ, p.val⟩ = ⟨γ, a₁⟩ := by
  rw [DepPresheaf.restrict_ext]
  apply Sigma.ext
  · dsimp only
    rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]
  · exact p.at1

private def sigmaSndTube {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ)
    (B : KanType.{max u v, w} A.toDepPresheaf.ext) {n : ℕ}
    (γ : Γ.obj (op ⟨n⟩)) (φ : FreeDeMorgan n)
    (u : PartialTube (sigmaDep A.toDepPresheaf B.toDepPresheaf) γ φ)
    (p₀ : (sigmaDep A.toDepPresheaf B.toDepPresheaf).obj γ)
    (hagree : ∀ {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤),
      (sigmaDep A.toDepPresheaf B.toDepPresheaf).subst σ p₀ = u.app σ ⊥ h) :
    PartialHetTube B.toDepPresheaf
      ⟨CubicalSet.restrict (CubeHom.weaken n) γ,
        (A.hfill γ φ (sigmaFstTube u) p₀.1 (sigmaFstTube_agree u p₀ hagree)).val⟩ φ where
  app {m} σ r h :=
    B.toDepPresheaf.castObj (by
      rw [DepPresheaf.restrict_ext]
      apply Sigma.ext
      · dsimp only
        rw [← CubicalSet.restrict_comp, CubeHom.snoc_comp_weaken]
      · refine HEq.trans (heq_of_eq (A.hfill_of_holds σ r γ φ (sigmaFstTube u) p₀.1
          (sigmaFstTube_agree u p₀ hagree) h)).symm ?_
        exact Path.evalAt_heq_subst _ _ _)
      (u.app σ r h).2
  natural {k m} τ σ r h := by
    refine HEq.trans (B.toDepPresheaf.subst_castObj_heq τ _ _) ?_
    refine HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_)
    have hn := u.natural τ σ r h
    have hproj : ∀ {γ₁ γ₂ : Γ.obj (op ⟨k⟩)} (hγ : γ₁ = γ₂)
        {p₁ : (sigmaDep A.toDepPresheaf B.toDepPresheaf).obj γ₁}
        {p₂ : (sigmaDep A.toDepPresheaf B.toDepPresheaf).obj γ₂},
        p₁ ≍ p₂ → p₁.2 ≍ p₂.2 := by
      rintro _ _ rfl _ _ hp; cases hp; exact HEq.rfl
    exact (hproj (CubicalSet.restrict_comp τ σ γ).symm hn).symm

private theorem sigmaSndTube_agree {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ)
    (B : KanType.{max u v, w} A.toDepPresheaf.ext) {n : ℕ}
    (γ : Γ.obj (op ⟨n⟩)) (φ : FreeDeMorgan n)
    (u : PartialTube (sigmaDep A.toDepPresheaf B.toDepPresheaf) γ φ)
    (p₀ : (sigmaDep A.toDepPresheaf B.toDepPresheaf).obj γ)
    (hagree : ∀ {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤),
      (sigmaDep A.toDepPresheaf B.toDepPresheaf).subst σ p₀ = u.app σ ⊥ h)
    {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤) :
    B.subst σ (B.toDepPresheaf.castObj
        (ext_path_inst0 (A.hfill γ φ (sigmaFstTube u) p₀.1 (sigmaFstTube_agree u p₀ hagree))).symm
        p₀.2) ≍
      (sigmaSndTube A B γ φ u p₀ hagree).app σ ⊥ h := by
  refine HEq.trans (B.toDepPresheaf.subst_castObj_heq σ _ _) ?_
  unfold sigmaSndTube
  dsimp only
  refine HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_)
  have ha := hagree σ h
  have hproj : ∀ {p₁ p₂ : (sigmaDep A.toDepPresheaf B.toDepPresheaf).obj
      (CubicalSet.restrict σ γ)}, p₁ = p₂ → p₁.2 ≍ p₂.2 := by
    rintro _ _ rfl; exact HEq.rfl
  exact (hproj ha).symm

/-- Homogeneous composition `hcomp` for `Σ x : A, B x`. -/
def sigmaHcomp {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ)
    (B : KanType.{max u v, w} A.toDepPresheaf.ext) {n : ℕ}
    (γ : Γ.obj (op ⟨n⟩)) (φ : FreeDeMorgan n)
    (u : PartialTube (sigmaDep A.toDepPresheaf B.toDepPresheaf) γ φ)
    (p₀ : (sigmaDep A.toDepPresheaf B.toDepPresheaf).obj γ)
    (hagree : ∀ {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤),
      (sigmaDep A.toDepPresheaf B.toDepPresheaf).subst σ p₀ = u.app σ ⊥ h) :
    (sigmaDep A.toDepPresheaf B.toDepPresheaf).obj γ :=
  let fa := A.hfill γ φ (sigmaFstTube u) p₀.1 (sigmaFstTube_agree u p₀ hagree)
  ⟨A.hcomp γ φ (sigmaFstTube u) p₀.1 (sigmaFstTube_agree u p₀ hagree),
    B.toDepPresheaf.castObj (ext_path_inst1 fa)
      (B.comp ⟨CubicalSet.restrict (CubeHom.weaken n) γ, fa.val⟩ φ
        (sigmaSndTube A B γ φ u p₀ hagree)
        (B.toDepPresheaf.castObj (ext_path_inst0 fa).symm p₀.2)
        (sigmaSndTube_agree A B γ φ u p₀ hagree))⟩

/-- Boundary law for `sigmaHcomp` when `φ = ⊤`. -/
theorem sigmaHcomp_eq {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ)
    (B : KanType.{max u v, w} A.toDepPresheaf.ext) {n : ℕ}
    (γ : Γ.obj (op ⟨n⟩)) (φ : FreeDeMorgan n)
    (u : PartialTube (sigmaDep A.toDepPresheaf B.toDepPresheaf) γ φ)
    (p₀ : (sigmaDep A.toDepPresheaf B.toDepPresheaf).obj γ)
    (hagree : ∀ {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤),
      (sigmaDep A.toDepPresheaf B.toDepPresheaf).subst σ p₀ = u.app σ ⊥ h)
    (hφ : φ = ⊤) :
    sigmaHcomp A B γ φ u p₀ hagree ≍
      u.app (𝟙 (CubeCat.mk n)) ⊤ (by rw [CubeHom.eval_id, hφ]) := by
  unfold sigmaHcomp
  dsimp only
  refine sigma_heq_mk (CubicalSet.restrict_id γ).symm
    (A.hcomp_eq γ φ (sigmaFstTube u) p₀.1 (sigmaFstTube_agree u p₀ hagree) hφ) ?_
  refine HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_
  refine HEq.trans (B.subst_id _).symm ?_
  have hid : CubeHom.eval (𝟙 (CubeCat.mk n)) φ = ⊤ := by rw [CubeHom.eval_id, hφ]
  refine HEq.trans (B.subst_comp_of_holds (𝟙 (CubeCat.mk n)) _ φ
    (sigmaSndTube A B γ φ u p₀ hagree) _ (sigmaSndTube_agree A B γ φ u p₀ hagree) hid) ?_
  unfold sigmaSndTube
  exact B.toDepPresheaf.castObj_heq _ _

/-- Naturality of `sigmaHcomp` under cube substitutions `τ`. -/
theorem subst_sigmaHcomp {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ)
    (B : KanType.{max u v, w} A.toDepPresheaf.ext) {m n : ℕ}
    (τ : CubeCat.mk m ⟶ CubeCat.mk n) (γ : Γ.obj (op ⟨n⟩)) (φ : FreeDeMorgan n)
    (u : PartialTube (sigmaDep A.toDepPresheaf B.toDepPresheaf) γ φ)
    (p₀ : (sigmaDep A.toDepPresheaf B.toDepPresheaf).obj γ)
    (hagree : ∀ {k : ℕ} (σ : CubeCat.mk k ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤),
      (sigmaDep A.toDepPresheaf B.toDepPresheaf).subst σ p₀ = u.app σ ⊥ h) :
    (sigmaDep A.toDepPresheaf B.toDepPresheaf).subst τ (sigmaHcomp A B γ φ u p₀ hagree) =
      sigmaHcomp A B (CubicalSet.restrict τ γ) (CubeHom.eval τ φ) (u.reindex τ)
        ((sigmaDep A.toDepPresheaf B.toDepPresheaf).subst τ p₀)
        (fun {k} σ h ↦ eq_of_heq (by
          refine HEq.trans ((sigmaDep A.toDepPresheaf B.toDepPresheaf).subst_comp σ τ p₀).symm ?_
          refine HEq.trans (heq_of_eq (hagree (σ ≫ τ) (by rwa [CubeHom.eval_comp]))) ?_
          exact (PartialTube.reindex_app_heq u τ σ ⊥ h).symm)) := by
  have hagree' : ∀ {k : ℕ} (σ : CubeCat.mk k ⟶ CubeCat.mk m)
      (h : CubeHom.eval σ (CubeHom.eval τ φ) = ⊤),
      (sigmaDep A.toDepPresheaf B.toDepPresheaf).subst σ
        ((sigmaDep A.toDepPresheaf B.toDepPresheaf).subst τ p₀) = (u.reindex τ).app σ ⊥ h :=
    fun {k} σ h ↦ eq_of_heq (by
      refine HEq.trans ((sigmaDep A.toDepPresheaf B.toDepPresheaf).subst_comp σ τ p₀).symm ?_
      refine HEq.trans (heq_of_eq (hagree (σ ≫ τ) (by rwa [CubeHom.eval_comp]))) ?_
      exact (PartialTube.reindex_app_heq u τ σ ⊥ h).symm)
  have h1 : A.subst τ (A.hcomp γ φ (sigmaFstTube u) p₀.1 (sigmaFstTube_agree u p₀ hagree)) =
      A.hcomp (CubicalSet.restrict τ γ) (CubeHom.eval τ φ) (sigmaFstTube (u.reindex τ))
        (A.subst τ p₀.1)
        (sigmaFstTube_agree (u.reindex τ)
          ((sigmaDep A.toDepPresheaf B.toDepPresheaf).subst τ p₀) hagree') := by
    rw [A.subst_hcomp τ γ φ (sigmaFstTube u) p₀.1 (sigmaFstTube_agree u p₀ hagree)]
    apply eq_of_heq
    refine A.hcomp_heq rfl rfl ?_ HEq.rfl _ _
    apply heq_of_eq
    apply PartialTube.ext
    funext k σ r h
    apply eq_of_heq
    refine HEq.trans (PartialTube.reindex_app_heq (sigmaFstTube u) τ σ r h) ?_
    have hre := PartialTube.reindex_app_heq u τ σ r h
    have hproj : ∀ {γ₁ γ₂ : Γ.obj (op ⟨k⟩)} (hγ : γ₁ = γ₂)
        {q₁ : (sigmaDep A.toDepPresheaf B.toDepPresheaf).obj γ₁}
        {q₂ : (sigmaDep A.toDepPresheaf B.toDepPresheaf).obj γ₂},
        q₁ ≍ q₂ → q₁.1 ≍ q₂.1 := by
      rintro _ _ rfl _ _ hq; cases hq; exact HEq.rfl
    exact (hproj (CubicalSet.restrict_comp σ τ γ).symm hre).symm
  apply Sigma.ext
  · exact h1
  · dsimp only [sigmaDep, sigmaHcomp]
    refine HEq.trans (B.toDepPresheaf.subst_castObj_heq τ _ _) ?_
    refine HEq.trans (B.subst_comp_nat τ _ φ (sigmaSndTube A B γ φ u p₀ hagree) _
      (sigmaSndTube_agree A B γ φ u p₀ hagree)) ?_
    refine HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_)
    have hline : CubicalSet.restrict (Γ := A.toDepPresheaf.ext) (CubeHom.lift τ)
        ⟨CubicalSet.restrict (CubeHom.weaken n) γ,
          (A.hfill γ φ (sigmaFstTube u) p₀.1 (sigmaFstTube_agree u p₀ hagree)).val⟩ =
        ⟨CubicalSet.restrict (CubeHom.weaken m) (CubicalSet.restrict τ γ),
          (A.hfill (CubicalSet.restrict τ γ) (CubeHom.eval τ φ) (sigmaFstTube (u.reindex τ))
            (A.subst τ p₀.1)
            (sigmaFstTube_agree (u.reindex τ)
              ((sigmaDep A.toDepPresheaf B.toDepPresheaf).subst τ p₀) hagree')).val⟩ := by
      rw [DepPresheaf.restrict_ext]
      apply Sigma.ext
      · dsimp only
        rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.lift_comp_weaken]
      · refine HEq.trans (A.subst_hfill τ γ φ (sigmaFstTube u) p₀.1 _) ?_
        have htube : (sigmaFstTube u).reindex τ = sigmaFstTube (u.reindex τ) := by
          apply PartialTube.ext
          funext k σ r h
          apply eq_of_heq
          refine HEq.trans (PartialTube.reindex_app_heq (sigmaFstTube u) τ σ r h) ?_
          have hre := PartialTube.reindex_app_heq u τ σ r h
          have hproj : ∀ {γ₁ γ₂ : Γ.obj (op ⟨k⟩)} (hγ : γ₁ = γ₂)
              {q₁ : (sigmaDep A.toDepPresheaf B.toDepPresheaf).obj γ₁}
              {q₂ : (sigmaDep A.toDepPresheaf B.toDepPresheaf).obj γ₂},
              q₁ ≍ q₂ → q₁.1 ≍ q₂.1 := by
            rintro _ _ rfl _ _ hq; cases hq; exact HEq.rfl
          exact (hproj (CubicalSet.restrict_comp σ τ γ).symm hre).symm
        have hfill_heq : ∀ {v₁ v₂ : PartialTube A.toDepPresheaf (CubicalSet.restrict τ γ)
            (CubeHom.eval τ φ)} (hv : v₁ = v₂) (ha₁) (ha₂),
            (A.hfill (CubicalSet.restrict τ γ) (CubeHom.eval τ φ) v₁ (A.subst τ p₀.1) ha₁).val ≍
              (A.hfill (CubicalSet.restrict τ γ) (CubeHom.eval τ φ) v₂ (A.subst τ p₀.1)
                ha₂).val := by
          rintro _ _ rfl _ _; exact HEq.rfl
        exact hfill_heq htube _ _
    have hcomp_heq : ∀ {δ₁ δ₂ : A.toDepPresheaf.ext.obj (op ⟨m + 1⟩)} (hδ : δ₁ = δ₂)
        {v₁ : PartialHetTube B.toDepPresheaf δ₁ (CubeHom.eval τ φ)}
        {v₂ : PartialHetTube B.toDepPresheaf δ₂ (CubeHom.eval τ φ)} (hv : v₁ ≍ v₂)
        {b₁ : B.obj (CubicalSet.restrict (CubeHom.inst0 m) δ₁)}
        {b₂ : B.obj (CubicalSet.restrict (CubeHom.inst0 m) δ₂)} (hb : b₁ ≍ b₂)
        (ha₁) (ha₂),
        B.comp δ₁ (CubeHom.eval τ φ) v₁ b₁ ha₁ ≍ B.comp δ₂ (CubeHom.eval τ φ) v₂ b₂ ha₂ := by
      rintro _ _ rfl _ _ hv _ _ hb _ _; cases hv; cases hb; exact HEq.rfl
    refine (hcomp_heq hline ?_ ?_ _ _).symm
    · apply heq_of_eqRec_eq
        (congrArg (fun x ↦ PartialHetTube B.toDepPresheaf x (CubeHom.eval τ φ)) hline)
      apply PartialHetTube.ext
      funext k σ r h
      apply eq_of_heq
      have hrec : ∀ {δ₁ δ₂ : A.toDepPresheaf.ext.obj (op ⟨m + 1⟩)} (heq : δ₁ = δ₂)
          (v : PartialHetTube B.toDepPresheaf δ₁ (CubeHom.eval τ φ)),
          (congrArg (fun x ↦ PartialHetTube B.toDepPresheaf x (CubeHom.eval τ φ)) heq ▸
            v).app σ r h ≍ v.app σ r h := by
        rintro _ _ rfl _; exact HEq.rfl
      refine HEq.trans (hrec hline _) ?_
      refine HEq.trans (PartialHetTube.reindex_app_heq _ τ σ r h) ?_
      unfold sigmaSndTube
      dsimp only
      refine HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_
      refine HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_)
      have hre := PartialTube.reindex_app_heq u τ σ r h
      have hproj : ∀ {γ₁ γ₂ : Γ.obj (op ⟨k⟩)} (hγ : γ₁ = γ₂)
          {q₁ : (sigmaDep A.toDepPresheaf B.toDepPresheaf).obj γ₁}
          {q₂ : (sigmaDep A.toDepPresheaf B.toDepPresheaf).obj γ₂},
          q₁ ≍ q₂ → q₁.2 ≍ q₂.2 := by
        rintro _ _ rfl _ _ hq; cases hq; exact HEq.rfl
      exact hproj (CubicalSet.restrict_comp σ τ γ).symm hre
    · refine HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_
      refine HEq.trans (B.toDepPresheaf.subst_castObj_heq τ _ _) ?_
      exact (B.toDepPresheaf.castObj_heq _ _).symm

private theorem sigmaTransp_lineConst {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {n : ℕ}
    (γ : Γ.obj (op ⟨n + 1⟩)) (φ : FreeDeMorgan n) (hconst : LineConst Γ γ φ)
    (a₀ : A.obj (CubicalSet.restrict (CubeHom.inst0 n) γ)) :
    LineConst A.toDepPresheaf.ext ⟨γ, (A.transpFill γ φ hconst a₀).val⟩ φ :=
  LineConst.mk fun {m} σ r h ↦ by
    rw [DepPresheaf.restrict_ext, DepPresheaf.restrict_ext]
    apply Sigma.ext
    · exact hconst.apply σ r h
    · exact HEq.trans (A.subst_snoc_transpFill_of_holds σ r γ φ hconst a₀ h)
        (A.subst_snoc_transpFill_of_holds σ ⊥ γ φ hconst a₀ h).symm

private theorem sigmaTransp_inst0 {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {n : ℕ}
    (γ : Γ.obj (op ⟨n + 1⟩)) (φ : FreeDeMorgan n) (hconst : LineConst Γ γ φ)
    (a₀ : A.obj (CubicalSet.restrict (CubeHom.inst0 n) γ)) :
    CubicalSet.restrict (Γ := A.toDepPresheaf.ext) (CubeHom.inst0 n)
      ⟨γ, (A.transpFill γ φ hconst a₀).val⟩ =
      ⟨CubicalSet.restrict (CubeHom.inst0 n) γ, a₀⟩ := by
  rw [DepPresheaf.restrict_ext, (A.transpFill γ φ hconst a₀).at0]

private theorem sigmaTransp_inst1 {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {n : ℕ}
    (γ : Γ.obj (op ⟨n + 1⟩)) (φ : FreeDeMorgan n) (hconst : LineConst Γ γ φ)
    (a₀ : A.obj (CubicalSet.restrict (CubeHom.inst0 n) γ)) :
    CubicalSet.restrict (Γ := A.toDepPresheaf.ext) (CubeHom.inst1 n)
      ⟨γ, (A.transpFill γ φ hconst a₀).val⟩ =
      ⟨CubicalSet.restrict (CubeHom.inst1 n) γ, A.transp γ φ hconst a₀⟩ := by
  rw [DepPresheaf.restrict_ext, (A.transpFill γ φ hconst a₀).at1]

/-- Transport `transp` for `Σ x : A, B x`. -/
def sigmaTransp {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ)
    (B : KanType.{max u v, w} A.toDepPresheaf.ext) {n : ℕ}
    (γ : Γ.obj (op ⟨n + 1⟩)) (φ : FreeDeMorgan n) (hconst : LineConst Γ γ φ)
    (p₀ : (sigmaDep A.toDepPresheaf B.toDepPresheaf).obj
      (CubicalSet.restrict (CubeHom.inst0 n) γ)) :
    (sigmaDep A.toDepPresheaf B.toDepPresheaf).obj
      (CubicalSet.restrict (CubeHom.inst1 n) γ) :=
  ⟨A.transp γ φ hconst p₀.1,
    B.toDepPresheaf.castObj (sigmaTransp_inst1 A γ φ hconst p₀.1)
      (B.transp ⟨γ, (A.transpFill γ φ hconst p₀.1).val⟩ φ
        (sigmaTransp_lineConst A γ φ hconst p₀.1)
        (B.toDepPresheaf.castObj (sigmaTransp_inst0 A γ φ hconst p₀.1).symm p₀.2))⟩

/-- Boundary law for `sigmaTransp` when `φ = ⊤`. -/
theorem sigmaTransp_eq {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ)
    (B : KanType.{max u v, w} A.toDepPresheaf.ext) {n : ℕ}
    (γ : Γ.obj (op ⟨n + 1⟩)) (φ : FreeDeMorgan n) (hconst : LineConst Γ γ φ)
    (p₀ : (sigmaDep A.toDepPresheaf B.toDepPresheaf).obj
      (CubicalSet.restrict (CubeHom.inst0 n) γ))
    (hφ : φ = ⊤) :
    sigmaTransp A B γ φ hconst p₀ ≍ p₀ := by
  unfold sigmaTransp
  refine sigma_heq_mk (hconst.inst1_eq_inst0 hφ) (A.transp_eq γ φ hconst p₀.1 hφ) ?_
  refine HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_
  refine HEq.trans (B.transp_eq _ φ _ _ hφ) ?_
  exact B.toDepPresheaf.castObj_heq _ _

/-- Naturality of `sigmaTransp` under cube substitutions `τ`. -/
theorem subst_sigmaTransp {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ)
    (B : KanType.{max u v, w} A.toDepPresheaf.ext) {m n : ℕ}
    (τ : CubeCat.mk m ⟶ CubeCat.mk n) (γ : Γ.obj (op ⟨n + 1⟩)) (φ : FreeDeMorgan n)
    (hconst : LineConst Γ γ φ)
    (p₀ : (sigmaDep A.toDepPresheaf B.toDepPresheaf).obj
      (CubicalSet.restrict (CubeHom.inst0 n) γ)) :
    (sigmaDep A.toDepPresheaf B.toDepPresheaf).subst τ (sigmaTransp A B γ φ hconst p₀) ≍
      sigmaTransp A B (CubicalSet.restrict (CubeHom.lift τ) γ) (CubeHom.eval τ φ)
        (hconst.reindex τ)
        ((sigmaDep A.toDepPresheaf B.toDepPresheaf).castObj (by
          rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.inst_comp_lift,
            CubeHom.comp_inst, CubeHom.eval_bot])
          ((sigmaDep A.toDepPresheaf B.toDepPresheaf).subst τ p₀)) := by
  have hcast_fst : ∀ {γ₁ γ₂ : Γ.obj (op ⟨m⟩)} (hγ : γ₁ = γ₂)
      (q : (sigmaDep A.toDepPresheaf B.toDepPresheaf).obj γ₁),
      ((sigmaDep A.toDepPresheaf B.toDepPresheaf).castObj hγ q).1 ≍ q.1 := by
    rintro _ _ rfl q
    rw [eq_of_heq ((sigmaDep A.toDepPresheaf B.toDepPresheaf).castObj_heq rfl q)]
  have hcast_snd : ∀ {γ₁ γ₂ : Γ.obj (op ⟨m⟩)} (hγ : γ₁ = γ₂)
      (q : (sigmaDep A.toDepPresheaf B.toDepPresheaf).obj γ₁),
      ((sigmaDep A.toDepPresheaf B.toDepPresheaf).castObj hγ q).2 ≍ q.2 := by
    rintro _ _ rfl q
    rw [eq_of_heq ((sigmaDep A.toDepPresheaf B.toDepPresheaf).castObj_heq rfl q)]
  unfold sigmaTransp
  have hctx1 : CubicalSet.restrict τ (CubicalSet.restrict (CubeHom.inst1 n) γ) =
      CubicalSet.restrict (CubeHom.inst1 m) (CubicalSet.restrict (CubeHom.lift τ) γ) := by
    rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.inst_comp_lift,
      CubeHom.comp_inst, CubeHom.eval_top]
  refine sigma_heq_mk hctx1 ?_ ?_
  · refine HEq.trans (A.subst_transp τ γ φ hconst p₀.1) ?_
    refine A.transp_heq rfl rfl _ _ ?_
    exact HEq.trans (A.toDepPresheaf.castObj_heq _ _)
      (hcast_fst _ ((sigmaDep A.toDepPresheaf B.toDepPresheaf).subst τ p₀)).symm
  · refine HEq.trans (B.toDepPresheaf.subst_castObj_heq τ _ _) ?_
    refine HEq.trans (B.subst_transp τ _ φ _ _) ?_
    refine HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_)
    refine (B.transp_heq ?_ rfl _ _ ?_).symm
    · rw [DepPresheaf.restrict_ext]
      apply Sigma.ext
      · rfl
      · refine HEq.trans (A.subst_transpFill τ γ φ hconst p₀.1) ?_
        refine A.transpFill_val_heq rfl rfl _ _ ?_
        exact HEq.trans (A.toDepPresheaf.castObj_heq _ _)
          (hcast_fst _ ((sigmaDep A.toDepPresheaf B.toDepPresheaf).subst τ p₀)).symm
    · refine HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_
      refine HEq.trans (B.toDepPresheaf.subst_castObj_heq τ _ _) ?_
      refine HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_)
      exact hcast_snd _ ((sigmaDep A.toDepPresheaf B.toDepPresheaf).subst τ p₀)

/-- Dependent pair Kan type `Σ x : A, B x`. -/
@[expose]
def sigma {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ)
    (B : KanType.{max u v, w} A.toDepPresheaf.ext) : KanType.{u, max v w} Γ where
  toDepPresheaf := sigmaDep A.toDepPresheaf B.toDepPresheaf
  hcomp := sigmaHcomp A B
  hcomp_eq := sigmaHcomp_eq A B
  subst_hcomp := subst_sigmaHcomp A B
  transp := sigmaTransp A B
  transp_eq := sigmaTransp_eq A B
  subst_transp := subst_sigmaTransp A B

/-! ### Dependent Function Type (`(x : A) → B x`) -/

/-- Elements of the dependent function type `(x : A) → B x` at stage `(n, γ)`:
natural families of maps `a : A(γ[σ]) ↦ B(γ[σ], a)` over all substitutions `σ : m ⟶ n`. -/
@[ext]
structure PiEl {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ)
    (B : DepPresheaf.{max u v, w} A.ext) {n : ℕ} (γ : Γ.obj (op ⟨n⟩)) : Type (max v w) where
  /-- Application at stage `m`, substitution `σ : m ⟶ n`, and argument `a : A(γ[σ])`. -/
  app : ∀ {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (a : A.obj (CubicalSet.restrict σ γ)),
    B.obj ⟨CubicalSet.restrict σ γ, a⟩
  /-- Naturality of application under further cube substitutions `τ : k ⟶ m`. -/
  natural : ∀ {k m : ℕ} (τ : CubeCat.mk k ⟶ CubeCat.mk m) (σ : CubeCat.mk m ⟶ CubeCat.mk n)
    (a : A.obj (CubicalSet.restrict σ γ)),
    B.subst τ (app σ a) ≍
      app (τ ≫ σ) (A.castObj (CubicalSet.restrict_comp τ σ γ).symm (A.subst τ a))

/-- Heterogeneous congruence for `PiEl.app`. -/
theorem PiEl.app_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{max u v, w} A.ext} {n : ℕ} {γ : Γ.obj (op ⟨n⟩)} (f : PiEl A B γ)
    {m : ℕ} {σ₁ σ₂ : CubeCat.mk m ⟶ CubeCat.mk n} (hσ : σ₁ = σ₂)
    {a₁ : A.obj (CubicalSet.restrict σ₁ γ)} {a₂ : A.obj (CubicalSet.restrict σ₂ γ)}
    (ha : a₁ ≍ a₂) :
    f.app σ₁ a₁ ≍ f.app σ₂ a₂ := by
  subst hσ; cases ha; exact HEq.rfl

/-- Two elements of `PiEl` over equal contexts with heterogeneously equal applications are
heterogeneously equal. -/
theorem piEl_heq_of_app {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{max u v, w} A.ext} {n : ℕ}
    {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (hγ : γ₁ = γ₂)
    {f₁ : PiEl A B γ₁} {f₂ : PiEl A B γ₂}
    (happ : ∀ {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n)
      (a₁ : A.obj (CubicalSet.restrict σ γ₁)) (a₂ : A.obj (CubicalSet.restrict σ γ₂)),
      a₁ ≍ a₂ → f₁.app σ a₁ ≍ f₂.app σ a₂) :
    f₁ ≍ f₂ := by
  subst hγ
  apply heq_of_eq
  apply PiEl.ext
  funext m σ a
  exact eq_of_heq (happ σ a a HEq.rfl)

/-- Underlying dependent presheaf of `(x : A) → B x`. -/
@[expose]
def piDep {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ)
    (B : DepPresheaf.{max u v, w} A.ext) : DepPresheaf.{u, max v w} Γ where
  obj γ := PiEl A B γ
  subst {_ _} τ {γ} f :=
    { app := fun σ a ↦
        B.castObj (by
          apply Sigma.ext
          · exact CubicalSet.restrict_comp σ τ γ
          · exact A.castObj_heq _ _)
          (f.app (σ ≫ τ) (A.castObj (CubicalSet.restrict_comp σ τ γ).symm a))
      natural := fun ρ σ a ↦ by
        refine HEq.trans (B.subst_castObj_heq ρ _ _) ?_
        refine HEq.trans (f.natural ρ (σ ≫ τ) _) ?_
        refine HEq.symm (HEq.trans (B.castObj_heq _ _) ?_)
        refine f.app_heq (Category.assoc ρ σ τ) ?_
        refine HEq.trans (A.castObj_heq _ _) ?_
        refine HEq.trans (A.castObj_heq _ _) ?_
        refine HEq.symm (HEq.trans (A.castObj_heq _ _) ?_)
        exact A.subst_castObj_heq ρ _ _ }
  subst_id {n} {γ} f :=
    piEl_heq_of_app (CubicalSet.restrict_id γ) fun σ a₁ a₂ ha ↦ by
      refine HEq.trans (B.castObj_heq _ _) ?_
      exact f.app_heq (Category.comp_id σ) (HEq.trans (A.castObj_heq _ _) ha)
  subst_comp {k m n} ρ τ {γ} f :=
    piEl_heq_of_app (CubicalSet.restrict_comp ρ τ γ) fun σ a₁ a₂ ha ↦ by
      refine HEq.trans (B.castObj_heq _ _) ?_
      refine HEq.symm (HEq.trans (B.castObj_heq _ _) ?_)
      refine HEq.trans (B.castObj_heq _ _) ?_
      refine (f.app_heq (Category.assoc σ ρ τ).symm ?_).symm
      refine HEq.trans (A.castObj_heq _ _) ?_
      exact HEq.trans ha (HEq.symm (HEq.trans (A.castObj_heq _ _) (A.castObj_heq _ _)))

private def piAppTube {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{max u v, w} A.ext} {m n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} {φ : FreeDeMorgan n}
    (u : PartialTube (piDep A B) γ φ)
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) (a : A.obj (CubicalSet.restrict σ γ)) :
    PartialTube B ⟨CubicalSet.restrict σ γ, a⟩ (CubeHom.eval σ φ) where
  app {k} ρ r h :=
    B.castObj (by
      rw [DepPresheaf.restrict_ext]
      apply Sigma.ext
      · dsimp only
        rw [CubicalSet.restrict_id, ← CubicalSet.restrict_comp]
      · exact A.castObj_heq _ _)
      ((u.app (ρ ≫ σ) r (by rwa [CubeHom.eval_comp])).app (𝟙 (CubeCat.mk k))
        (A.castObj (by rw [CubicalSet.restrict_id, ← CubicalSet.restrict_comp]) (A.subst ρ a)))
  natural {j k} η ρ r h := by
    refine HEq.trans (B.subst_castObj_heq η _ _) ?_
    refine HEq.trans ((u.app (ρ ≫ σ) r _).natural η (𝟙 (CubeCat.mk k)) _) ?_
    refine HEq.symm (HEq.trans (B.castObj_heq _ _) ?_)
    have hn := u.natural η (ρ ≫ σ) r (by rwa [CubeHom.eval_comp])
    have hn' : (piDep A B).subst η (u.app (ρ ≫ σ) r _) ≍
        u.app ((η ≫ ρ) ≫ σ) (CubeHom.eval η r)
          (by rw [Category.assoc, CubeHom.eval_comp, CubeHom.eval_comp, h, CubeHom.eval_top]) :=
      HEq.trans hn (u.app_heq (Category.assoc η ρ σ).symm rfl _ _)
    have happ_heq : ∀ {γ₁ γ₂ : Γ.obj (op ⟨j⟩)} (hγ : γ₁ = γ₂)
        {f₁ : PiEl A B γ₁} {f₂ : PiEl A B γ₂} (hf : f₁ ≍ f₂)
        {x₁ : A.obj (CubicalSet.restrict (𝟙 (CubeCat.mk j)) γ₁)}
        {x₂ : A.obj (CubicalSet.restrict (𝟙 (CubeCat.mk j)) γ₂)} (hx : x₁ ≍ x₂),
        f₁.app (𝟙 (CubeCat.mk j)) x₁ ≍ f₂.app (𝟙 (CubeCat.mk j)) x₂ := by
      rintro _ _ rfl _ _ hf _ _ hx; cases hf; cases hx; exact HEq.rfl
    have hstep := happ_heq (by rw [← CubicalSet.restrict_comp, ← Category.assoc]) hn'
      (x₁ := A.castObj (by rw [CubicalSet.restrict_id, CubicalSet.restrict_comp ρ σ γ])
        (A.subst η (A.subst ρ a)))
      (x₂ := A.castObj (by rw [CubicalSet.restrict_id, ← CubicalSet.restrict_comp])
        (A.subst (η ≫ ρ) a))
      (by
        refine HEq.trans (A.castObj_heq _ _) ?_
        exact HEq.trans (A.subst_comp η ρ a).symm (A.castObj_heq _ _).symm)
    refine HEq.trans hstep.symm ?_
    have hρσ : CubeHom.eval (ρ ≫ σ) φ = ⊤ := by rwa [CubeHom.eval_comp]
    have hcomp : ((piDep A B).subst η (u.app (ρ ≫ σ) r hρσ)).app (𝟙 (CubeCat.mk j))
        (A.castObj (by rw [CubicalSet.restrict_id, CubicalSet.restrict_comp ρ σ γ])
          (A.subst η (A.subst ρ a))) =
        B.castObj _ ((u.app (ρ ≫ σ) r hρσ).app (𝟙 (CubeCat.mk j) ≫ η) _) := rfl
    refine HEq.trans (heq_of_eq hcomp) ?_
    refine HEq.trans (B.castObj_heq _ _) ?_
    refine (u.app (ρ ≫ σ) r hρσ).app_heq (by rw [Category.id_comp, Category.comp_id]) ?_
    refine HEq.trans (A.castObj_heq _ _) ?_
    refine HEq.trans (A.castObj_heq _ _) ?_
    refine HEq.symm (HEq.trans (A.castObj_heq _ _) ?_)
    exact A.subst_castObj_heq η _ _

private theorem piAppTube_agree {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    {B : DepPresheaf.{max u v, w} A.ext} {m n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} {φ : FreeDeMorgan n}
    (u : PartialTube (piDep A B) γ φ) (f₀ : PiEl A B γ)
    (hagree : ∀ {k : ℕ} (σ : CubeCat.mk k ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤),
      (piDep A B).subst σ f₀ = u.app σ ⊥ h)
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) (a : A.obj (CubicalSet.restrict σ γ))
    {k : ℕ} (ρ : CubeCat.mk k ⟶ CubeCat.mk m) (h : CubeHom.eval ρ (CubeHom.eval σ φ) = ⊤) :
    B.subst ρ (f₀.app σ a) = (piAppTube u σ a).app ρ ⊥ h := by
  apply eq_of_heq
  unfold piAppTube
  dsimp only
  refine HEq.symm (HEq.trans (B.castObj_heq _ _) ?_)
  have ha := hagree (ρ ≫ σ) (by rwa [CubeHom.eval_comp])
  rw [← ha]
  dsimp only [piDep]
  refine HEq.trans (B.castObj_heq _ _) ?_
  refine HEq.symm (HEq.trans (f₀.natural ρ σ a) ?_)
  refine f₀.app_heq (Category.id_comp (ρ ≫ σ)).symm ?_
  refine HEq.trans (A.castObj_heq _ _) ?_
  exact HEq.symm (HEq.trans (A.castObj_heq _ _) (A.castObj_heq _ _))

/-- Homogeneous composition `hcomp` for `(x : A) → B x` (pointwise via `B.hcomp`). -/
def piHcomp {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ)
    (B : KanType.{max u v, w} A.ext) {n : ℕ}
    (γ : Γ.obj (op ⟨n⟩)) (φ : FreeDeMorgan n)
    (u : PartialTube (piDep A B.toDepPresheaf) γ φ) (f₀ : PiEl A B.toDepPresheaf γ)
    (hagree : ∀ {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤),
      (piDep A B.toDepPresheaf).subst σ f₀ = u.app σ ⊥ h) :
    PiEl A B.toDepPresheaf γ where
  app σ a :=
    B.hcomp ⟨CubicalSet.restrict σ γ, a⟩ (CubeHom.eval σ φ) (piAppTube u σ a)
      (f₀.app σ a) (piAppTube_agree u f₀ hagree σ a)
  natural {k m} τ σ a := by
    rw [B.subst_hcomp τ _ _ (piAppTube u σ a) (f₀.app σ a) (piAppTube_agree u f₀ hagree σ a)]
    have hctx : CubicalSet.restrict (Γ := A.ext) τ ⟨CubicalSet.restrict σ γ, a⟩ =
        ⟨CubicalSet.restrict (τ ≫ σ) γ,
          A.castObj (CubicalSet.restrict_comp τ σ γ).symm (A.subst τ a)⟩ := by
      rw [DepPresheaf.restrict_ext]
      apply Sigma.ext
      · exact (CubicalSet.restrict_comp τ σ γ).symm
      · exact (A.castObj_heq _ _).symm
    refine B.hcomp_heq hctx (CubeHom.eval_comp τ σ φ).symm ?_ (f₀.natural τ σ a) _ _
    have hty : PartialTube B.toDepPresheaf
        (CubicalSet.restrict (Γ := A.ext) τ ⟨CubicalSet.restrict σ γ, a⟩)
        (CubeHom.eval τ (CubeHom.eval σ φ)) =
        PartialTube B.toDepPresheaf
          ⟨CubicalSet.restrict (τ ≫ σ) γ,
            A.castObj (CubicalSet.restrict_comp τ σ γ).symm (A.subst τ a)⟩
          (CubeHom.eval (τ ≫ σ) φ) := by
      rw [hctx, CubeHom.eval_comp]
    apply heq_of_eqRec_eq hty
    apply PartialTube.ext
    funext j ρ r h
    apply eq_of_heq
    have hrec : ∀ {δ₁ δ₂ : A.ext.obj (op ⟨k⟩)} {ψ₁ ψ₂ : FreeDeMorgan k}
        (h1 : δ₁ = δ₂) (h2 : ψ₁ = ψ₂) (v : PartialTube B.toDepPresheaf δ₁ ψ₁)
        (hp : CubeHom.eval ρ ψ₂ = ⊤),
        ((by rw [h1, h2] : PartialTube B.toDepPresheaf δ₁ ψ₁ =
          PartialTube B.toDepPresheaf δ₂ ψ₂) ▸ v).app ρ r hp ≍
          v.app ρ r (by rwa [h2]) := by
      rintro _ _ _ _ rfl rfl _ _; exact HEq.rfl
    refine HEq.trans (hrec hctx (CubeHom.eval_comp τ σ φ).symm _ h) ?_
    refine HEq.trans (PartialTube.reindex_app_heq (piAppTube u σ a) τ ρ r _) ?_
    unfold piAppTube
    dsimp only
    refine HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_
    refine HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_)
    have happ_heq : ∀ {σ₁ σ₂ : CubeCat.mk j ⟶ CubeCat.mk n} (hσ : σ₁ = σ₂)
        (h₁ : CubeHom.eval σ₁ φ = ⊤) (h₂ : CubeHom.eval σ₂ φ = ⊤)
        {x₁ : A.obj (CubicalSet.restrict (𝟙 (CubeCat.mk j)) (CubicalSet.restrict σ₁ γ))}
        {x₂ : A.obj (CubicalSet.restrict (𝟙 (CubeCat.mk j)) (CubicalSet.restrict σ₂ γ))},
        x₁ ≍ x₂ →
        (u.app σ₁ r h₁).app (𝟙 (CubeCat.mk j)) x₁ ≍
          (u.app σ₂ r h₂).app (𝟙 (CubeCat.mk j)) x₂ := by
      rintro _ _ rfl _ _ _ _ hx; cases hx; exact HEq.rfl
    refine happ_heq (Category.assoc ρ τ σ).symm _ _ ?_
    refine HEq.trans (A.castObj_heq _ _) ?_
    refine HEq.trans (A.subst_castObj_heq ρ _ _) ?_
    refine HEq.trans (A.subst_comp ρ τ a).symm ?_
    exact (A.castObj_heq _ _).symm

/-- Boundary law for `piHcomp` when `φ = ⊤`. -/
theorem piHcomp_eq {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ)
    (B : KanType.{max u v, w} A.ext) {n : ℕ}
    (γ : Γ.obj (op ⟨n⟩)) (φ : FreeDeMorgan n)
    (u : PartialTube (piDep A B.toDepPresheaf) γ φ) (f₀ : PiEl A B.toDepPresheaf γ)
    (hagree : ∀ {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤),
      (piDep A B.toDepPresheaf).subst σ f₀ = u.app σ ⊥ h)
    (hφ : φ = ⊤) :
    piHcomp A B γ φ u f₀ hagree ≍
      u.app (𝟙 (CubeCat.mk n)) ⊤ (by rw [CubeHom.eval_id, hφ]) := by
  refine piEl_heq_of_app (CubicalSet.restrict_id γ).symm (fun {m} σ a₁ a₂ ha ↦ ?_)
  unfold piHcomp
  dsimp only
  have hσ : CubeHom.eval σ φ = ⊤ := by rw [hφ, CubeHom.eval_top]
  refine HEq.trans (B.hcomp_eq _ _ (piAppTube u σ a₁) (f₀.app σ a₁)
    (piAppTube_agree u f₀ hagree σ a₁) hσ) ?_
  unfold piAppTube
  dsimp only
  refine HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_
  have hn := u.natural σ (𝟙 (CubeCat.mk n)) ⊤ (by rw [CubeHom.eval_id, hφ])
  have hstep : ∀ {γ₁ γ₂ : Γ.obj (op ⟨m⟩)} (hγ : γ₁ = γ₂)
      {g₁ : PiEl A B.toDepPresheaf γ₁} {g₂ : PiEl A B.toDepPresheaf γ₂} (hg : g₁ ≍ g₂)
      {x₁ : A.obj (CubicalSet.restrict (𝟙 (CubeCat.mk m)) γ₁)}
      {x₂ : A.obj (CubicalSet.restrict (𝟙 (CubeCat.mk m)) γ₂)} (hx : x₁ ≍ x₂),
      g₁.app (𝟙 (CubeCat.mk m)) x₁ ≍ g₂.app (𝟙 (CubeCat.mk m)) x₂ := by
    rintro _ _ rfl _ _ hg _ _ hx; cases hg; cases hx; exact HEq.rfl
  have hcomp : ((piDep A B.toDepPresheaf).subst σ
      (u.app (𝟙 (CubeCat.mk n)) ⊤ (by rw [CubeHom.eval_id, hφ]))).app (𝟙 (CubeCat.mk m))
      (A.castObj (CubicalSet.restrict_id _).symm a₂) ≍
      (u.app (𝟙 (CubeCat.mk n)) ⊤ (by rw [CubeHom.eval_id, hφ])).app σ a₂ := by
    dsimp only [piDep]
    refine HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_
    refine (u.app (𝟙 (CubeCat.mk n)) ⊤ _).app_heq (Category.id_comp σ) ?_
    exact HEq.trans (A.castObj_heq _ _) (A.castObj_heq _ _)
  refine HEq.trans ?_ hcomp
  have hn' : (piDep A B.toDepPresheaf).subst σ
      (u.app (𝟙 (CubeCat.mk n)) ⊤ (by rw [CubeHom.eval_id, hφ])) ≍
      u.app (𝟙 (CubeCat.mk m) ≫ σ) ⊤ (by rw [Category.id_comp, hφ, CubeHom.eval_top]) := by
    refine HEq.trans hn ?_
    exact u.app_heq (by rw [Category.comp_id, Category.id_comp]) (CubeHom.eval_top σ) _ _
  refine (hstep (by rw [CubicalSet.restrict_id, Category.id_comp]) hn' ?_).symm
  refine HEq.trans (A.castObj_heq _ _) ?_
  refine HEq.symm (HEq.trans (A.castObj_heq _ _) ?_)
  exact HEq.trans (A.subst_id a₁) ha

/-- Naturality of `piHcomp` under cube substitutions `τ`. -/
theorem subst_piHcomp {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ)
    (B : KanType.{max u v, w} A.ext) {m n : ℕ}
    (τ : CubeCat.mk m ⟶ CubeCat.mk n) (γ : Γ.obj (op ⟨n⟩)) (φ : FreeDeMorgan n)
    (u : PartialTube (piDep A B.toDepPresheaf) γ φ) (f₀ : PiEl A B.toDepPresheaf γ)
    (hagree : ∀ {k : ℕ} (σ : CubeCat.mk k ⟶ CubeCat.mk n) (h : CubeHom.eval σ φ = ⊤),
      (piDep A B.toDepPresheaf).subst σ f₀ = u.app σ ⊥ h) :
    (piDep A B.toDepPresheaf).subst τ (piHcomp A B γ φ u f₀ hagree) =
      piHcomp A B (CubicalSet.restrict τ γ) (CubeHom.eval τ φ) (u.reindex τ)
        ((piDep A B.toDepPresheaf).subst τ f₀)
        (fun {k} σ h ↦ eq_of_heq (by
          refine HEq.trans ((piDep A B.toDepPresheaf).subst_comp σ τ f₀).symm ?_
          refine HEq.trans (heq_of_eq (hagree (σ ≫ τ) (by rwa [CubeHom.eval_comp]))) ?_
          exact (PartialTube.reindex_app_heq u τ σ ⊥ h).symm)) := by
  apply PiEl.ext
  funext k σ a
  apply eq_of_heq
  dsimp only [piDep, piHcomp]
  refine HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_
  have hctx : (⟨CubicalSet.restrict (σ ≫ τ) γ,
      A.castObj (CubicalSet.restrict_comp σ τ γ).symm a⟩ : A.ext.obj (op ⟨k⟩)) =
      ⟨CubicalSet.restrict σ (CubicalSet.restrict τ γ), a⟩ := by
    apply Sigma.ext
    · exact CubicalSet.restrict_comp σ τ γ
    · exact A.castObj_heq _ _
  refine B.hcomp_heq hctx (CubeHom.eval_comp σ τ φ) ?_ (B.toDepPresheaf.castObj_heq _ _).symm _ _
  have hty : PartialTube B.toDepPresheaf
      ⟨CubicalSet.restrict (σ ≫ τ) γ, A.castObj (CubicalSet.restrict_comp σ τ γ).symm a⟩
      (CubeHom.eval (σ ≫ τ) φ) =
      PartialTube B.toDepPresheaf
        ⟨CubicalSet.restrict σ (CubicalSet.restrict τ γ), a⟩
        (CubeHom.eval σ (CubeHom.eval τ φ)) := by
    rw [hctx, CubeHom.eval_comp]
  apply heq_of_eqRec_eq hty
  apply PartialTube.ext
  funext j ρ r h
  apply eq_of_heq
  have hrec : ∀ {δ₁ δ₂ : A.ext.obj (op ⟨k⟩)} {ψ₁ ψ₂ : FreeDeMorgan k}
      (h1 : δ₁ = δ₂) (h2 : ψ₁ = ψ₂) (v : PartialTube B.toDepPresheaf δ₁ ψ₁)
      (hp : CubeHom.eval ρ ψ₂ = ⊤),
      ((by rw [h1, h2] : PartialTube B.toDepPresheaf δ₁ ψ₁ =
        PartialTube B.toDepPresheaf δ₂ ψ₂) ▸ v).app ρ r hp ≍
        v.app ρ r (by rwa [h2]) := by
    rintro _ _ _ _ rfl rfl _ _; exact HEq.rfl
  refine HEq.trans (hrec hctx (CubeHom.eval_comp σ τ φ) _ h) ?_
  unfold piAppTube
  dsimp only
  refine HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_
  refine HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_)
  have hre := PartialTube.reindex_app_heq u τ (ρ ≫ σ) r (by rwa [CubeHom.eval_comp])
  have hre' : (u.reindex τ).app (ρ ≫ σ) r (by rwa [CubeHom.eval_comp]) ≍
      u.app (ρ ≫ σ ≫ τ) r (by rwa [← Category.assoc, CubeHom.eval_comp, CubeHom.eval_comp]) := by
    refine HEq.trans hre ?_
    exact u.app_heq (Category.assoc ρ σ τ) rfl _ _
  have happ : ∀ {γ₁ γ₂ : Γ.obj (op ⟨j⟩)} (hγ : γ₁ = γ₂)
      {g₁ : PiEl A B.toDepPresheaf γ₁} {g₂ : PiEl A B.toDepPresheaf γ₂} (hg : g₁ ≍ g₂)
      {x₁ : A.obj (CubicalSet.restrict (𝟙 (CubeCat.mk j)) γ₁)}
      {x₂ : A.obj (CubicalSet.restrict (𝟙 (CubeCat.mk j)) γ₂)} (hx : x₁ ≍ x₂),
      g₁.app (𝟙 (CubeCat.mk j)) x₁ ≍ g₂.app (𝟙 (CubeCat.mk j)) x₂ := by
    rintro _ _ rfl _ _ hg _ _ hx; cases hg; cases hx; exact HEq.rfl
  refine happ (by rw [← CubicalSet.restrict_comp, Category.assoc])
    hre' ?_
  refine HEq.trans (A.castObj_heq _ _) ?_
  refine HEq.symm (HEq.trans (A.castObj_heq _ _) ?_)
  exact A.subst_castObj_heq ρ _ _

private theorem piTransp_rev0 {Γ : CubicalSet.{u}} {m n : ℕ}
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) (γ : Γ.obj (op ⟨n + 1⟩)) :
    CubicalSet.restrict (CubeHom.inst0 m)
      (CubicalSet.restrict (CubeHom.revLast m) (CubicalSet.restrict (CubeHom.lift σ) γ)) =
      CubicalSet.restrict σ (CubicalSet.restrict (CubeHom.inst1 n) γ) := by
  rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp,
    CubeHom.inst0_comp_revLast, CubeHom.inst_comp_lift, CubeHom.comp_inst, CubeHom.eval_top]

private theorem piTransp_rev1 {Γ : CubicalSet.{u}} {m n : ℕ}
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) (γ : Γ.obj (op ⟨n + 1⟩)) :
    CubicalSet.restrict (CubeHom.inst1 m)
      (CubicalSet.restrict (CubeHom.revLast m) (CubicalSet.restrict (CubeHom.lift σ) γ)) =
      CubicalSet.restrict σ (CubicalSet.restrict (CubeHom.inst0 n) γ) := by
  rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp,
    CubeHom.inst1_comp_revLast, CubeHom.inst_comp_lift, CubeHom.comp_inst, CubeHom.eval_bot]

private def piTranspBackFill {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {m n : ℕ}
    (γ : Γ.obj (op ⟨n + 1⟩)) (φ : FreeDeMorgan n) (hconst : LineConst Γ γ φ)
    (σ : CubeCat.mk m ⟶ CubeCat.mk n)
    (a₁ : A.obj (CubicalSet.restrict σ (CubicalSet.restrict (CubeHom.inst1 n) γ))) :
    A.obj (CubicalSet.restrict (CubeHom.lift σ) γ) :=
  A.toDepPresheaf.castObj (by
    rw [← CubicalSet.restrict_comp, CubeHom.revLast_comp_revLast, CubicalSet.restrict_id])
    (A.subst (CubeHom.revLast m)
      (A.transpFill
        (CubicalSet.restrict (CubeHom.revLast m) (CubicalSet.restrict (CubeHom.lift σ) γ))
        (CubeHom.eval σ φ) ((hconst.reindex σ).revLast)
        (A.toDepPresheaf.castObj (piTransp_rev0 σ γ).symm a₁)).val)

private theorem piTranspBackFill_inst0 {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {m n : ℕ}
    (γ : Γ.obj (op ⟨n + 1⟩)) (φ : FreeDeMorgan n) (hconst : LineConst Γ γ φ)
    (σ : CubeCat.mk m ⟶ CubeCat.mk n)
    (a₁ : A.obj (CubicalSet.restrict σ (CubicalSet.restrict (CubeHom.inst1 n) γ))) :
    CubicalSet.restrict (Γ := A.toDepPresheaf.ext) (CubeHom.inst0 m)
      ⟨CubicalSet.restrict (CubeHom.lift σ) γ, piTranspBackFill A γ φ hconst σ a₁⟩ =
      ⟨CubicalSet.restrict σ (CubicalSet.restrict (CubeHom.inst0 n) γ),
        A.toDepPresheaf.castObj (piTransp_rev1 σ γ)
          (A.transp
            (CubicalSet.restrict (CubeHom.revLast m) (CubicalSet.restrict (CubeHom.lift σ) γ))
            (CubeHom.eval σ φ) ((hconst.reindex σ).revLast)
            (A.toDepPresheaf.castObj (piTransp_rev0 σ γ).symm a₁))⟩ := by
  rw [DepPresheaf.restrict_ext]
  apply Sigma.ext
  · dsimp only
    rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.inst_comp_lift,
      CubeHom.comp_inst, CubeHom.eval_bot]
  · unfold piTranspBackFill
    refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.inst0 m) _ _) ?_
    refine HEq.trans (A.subst_comp (CubeHom.inst0 m) (CubeHom.revLast m) _).symm ?_
    refine HEq.trans (A.subst_heq (CubeHom.inst0_comp_revLast m) rfl HEq.rfl) ?_
    rw [(A.transpFill _ _ _ _).at1]
    exact (A.toDepPresheaf.castObj_heq _ _).symm

private theorem piTranspBackFill_inst1 {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {m n : ℕ}
    (γ : Γ.obj (op ⟨n + 1⟩)) (φ : FreeDeMorgan n) (hconst : LineConst Γ γ φ)
    (σ : CubeCat.mk m ⟶ CubeCat.mk n)
    (a₁ : A.obj (CubicalSet.restrict σ (CubicalSet.restrict (CubeHom.inst1 n) γ))) :
    CubicalSet.restrict (Γ := A.toDepPresheaf.ext) (CubeHom.inst1 m)
      ⟨CubicalSet.restrict (CubeHom.lift σ) γ, piTranspBackFill A γ φ hconst σ a₁⟩ =
      ⟨CubicalSet.restrict σ (CubicalSet.restrict (CubeHom.inst1 n) γ), a₁⟩ := by
  rw [DepPresheaf.restrict_ext]
  apply Sigma.ext
  · dsimp only
    rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.inst_comp_lift,
      CubeHom.comp_inst, CubeHom.eval_top]
  · unfold piTranspBackFill
    refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.inst1 m) _ _) ?_
    refine HEq.trans (A.subst_comp (CubeHom.inst1 m) (CubeHom.revLast m) _).symm ?_
    refine HEq.trans (A.subst_heq (CubeHom.inst1_comp_revLast m) rfl HEq.rfl) ?_
    rw [(A.transpFill _ _ _ _).at0]
    exact A.toDepPresheaf.castObj_heq _ _

private theorem piTranspBackFill_lineConst {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {m n : ℕ}
    (γ : Γ.obj (op ⟨n + 1⟩)) (φ : FreeDeMorgan n) (hconst : LineConst Γ γ φ)
    (σ : CubeCat.mk m ⟶ CubeCat.mk n)
    (a₁ : A.obj (CubicalSet.restrict σ (CubicalSet.restrict (CubeHom.inst1 n) γ))) :
    LineConst A.toDepPresheaf.ext
      ⟨CubicalSet.restrict (CubeHom.lift σ) γ, piTranspBackFill A γ φ hconst σ a₁⟩
      (CubeHom.eval σ φ) :=
  LineConst.mk fun {k} ρ r h ↦ by
    rw [DepPresheaf.restrict_ext, DepPresheaf.restrict_ext]
    apply Sigma.ext
    · exact (hconst.reindex σ).apply ρ r h
    · unfold piTranspBackFill
      have heval : ∀ s : FreeDeMorgan k,
          A.subst (CubeHom.snoc ρ s)
            (A.toDepPresheaf.castObj (by
              rw [← CubicalSet.restrict_comp, CubeHom.revLast_comp_revLast, CubicalSet.restrict_id])
              (A.subst (CubeHom.revLast m)
                (A.transpFill
                  (CubicalSet.restrict (CubeHom.revLast m) (CubicalSet.restrict (CubeHom.lift σ) γ))
                  (CubeHom.eval σ φ) ((hconst.reindex σ).revLast)
                  (A.toDepPresheaf.castObj (piTransp_rev0 σ γ).symm a₁)).val)) ≍
            A.subst ρ (A.toDepPresheaf.castObj (piTransp_rev0 σ γ).symm a₁) := fun s ↦ by
        refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.snoc ρ s) _ _) ?_
        refine HEq.trans (A.subst_comp (CubeHom.snoc ρ s) (CubeHom.revLast m) _).symm ?_
        refine HEq.trans (A.subst_heq (CubeHom.snoc_comp_revLast ρ s) rfl HEq.rfl) ?_
        exact A.subst_snoc_transpFill_of_holds ρ sᶜ _ _ _ _ h
      exact HEq.trans (heval r) (heval ⊥).symm

private theorem subst_piTranspBackFill {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {k m n : ℕ}
    (τ : CubeCat.mk k ⟶ CubeCat.mk m) (σ : CubeCat.mk m ⟶ CubeCat.mk n)
    (γ : Γ.obj (op ⟨n + 1⟩)) (φ : FreeDeMorgan n) (hconst : LineConst Γ γ φ)
    (a₁ : A.obj (CubicalSet.restrict σ (CubicalSet.restrict (CubeHom.inst1 n) γ))) :
    A.subst (CubeHom.lift τ) (piTranspBackFill A γ φ hconst σ a₁) ≍
      piTranspBackFill A γ φ hconst (τ ≫ σ)
        (A.toDepPresheaf.castObj (CubicalSet.restrict_comp τ σ _).symm (A.subst τ a₁)) := by
  unfold piTranspBackFill
  refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.lift τ) _ _) ?_
  refine HEq.trans (A.subst_comp (CubeHom.lift τ) (CubeHom.revLast m) _).symm ?_
  refine HEq.trans (A.subst_heq (CubeHom.lift_comp_revLast τ) rfl HEq.rfl) ?_
  refine HEq.trans (A.subst_comp (CubeHom.revLast k) (CubeHom.lift τ) _) ?_
  refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
  have hγ : CubicalSet.restrict (CubeHom.lift τ)
      (CubicalSet.restrict (CubeHom.revLast m) (CubicalSet.restrict (CubeHom.lift σ) γ)) =
      CubicalSet.restrict (CubeHom.revLast k) (CubicalSet.restrict (CubeHom.lift (τ ≫ σ)) γ) := by
    rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp,
      CubeHom.lift_comp_revLast, Category.assoc, ← CubeHom.lift_comp]
  refine (A.subst_heq rfl hγ ?_).symm
  refine HEq.trans (A.subst_transpFill τ _ _ _ _) ?_
  refine A.transpFill_val_heq hγ (CubeHom.eval_comp τ σ φ).symm _ _ ?_
  refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
  refine HEq.trans (A.toDepPresheaf.subst_castObj_heq τ _ _) ?_
  refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
  exact A.toDepPresheaf.castObj_heq _ _

/-- Transport `transp` for `(x : A) → B x`: transports the argument backwards along `A`,
applies `f₀`, and transports the result forwards along `B`. -/
def piTransp {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ)
    (B : KanType.{max u v, w} A.toDepPresheaf.ext) {n : ℕ}
    (γ : Γ.obj (op ⟨n + 1⟩)) (φ : FreeDeMorgan n) (hconst : LineConst Γ γ φ)
    (f₀ : PiEl A.toDepPresheaf B.toDepPresheaf (CubicalSet.restrict (CubeHom.inst0 n) γ)) :
    PiEl A.toDepPresheaf B.toDepPresheaf (CubicalSet.restrict (CubeHom.inst1 n) γ) where
  app {m} σ a₁ :=
    B.toDepPresheaf.castObj (piTranspBackFill_inst1 A γ φ hconst σ a₁)
      (B.transp ⟨CubicalSet.restrict (CubeHom.lift σ) γ, piTranspBackFill A γ φ hconst σ a₁⟩
        (CubeHom.eval σ φ) (piTranspBackFill_lineConst A γ φ hconst σ a₁)
        (B.toDepPresheaf.castObj (piTranspBackFill_inst0 A γ φ hconst σ a₁).symm
          (f₀.app σ (A.toDepPresheaf.castObj (piTransp_rev1 σ γ)
            (A.transp
              (CubicalSet.restrict (CubeHom.revLast m) (CubicalSet.restrict (CubeHom.lift σ) γ))
              (CubeHom.eval σ φ) ((hconst.reindex σ).revLast)
              (A.toDepPresheaf.castObj (piTransp_rev0 σ γ).symm a₁))))))
  natural {k m} τ σ a₁ := by
    refine HEq.trans (B.toDepPresheaf.subst_castObj_heq τ _ _) ?_
    refine HEq.trans (B.subst_transp τ _ _ _ _) ?_
    refine HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_)
    refine (B.transp_heq ?_ (CubeHom.eval_comp τ σ φ).symm _ _ ?_).symm
    · rw [DepPresheaf.restrict_ext]
      apply Sigma.ext
      · dsimp only
        rw [← CubicalSet.restrict_comp, ← CubeHom.lift_comp]
      · exact subst_piTranspBackFill A τ σ γ φ hconst a₁
    · refine HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_
      refine HEq.trans (B.toDepPresheaf.subst_castObj_heq τ _ _) ?_
      refine HEq.trans (f₀.natural τ σ _) ?_
      refine HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_)
      refine (f₀.app_heq rfl ?_).symm
      refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
      refine HEq.trans (A.toDepPresheaf.subst_castObj_heq τ _ _) ?_
      refine HEq.trans (A.subst_transp τ _ _ _ _) ?_
      refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
      refine (A.transp_heq (by
        rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp,
          CubeHom.lift_comp_revLast, Category.assoc, ← CubeHom.lift_comp])
        (CubeHom.eval_comp τ σ φ).symm _ _ ?_).symm
      refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
      refine HEq.trans (A.toDepPresheaf.subst_castObj_heq τ _ _) ?_
      refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
      exact A.toDepPresheaf.castObj_heq _ _

/-- Boundary law for `piTransp` when `φ = ⊤`. -/
theorem piTransp_eq {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ)
    (B : KanType.{max u v, w} A.toDepPresheaf.ext) {n : ℕ}
    (γ : Γ.obj (op ⟨n + 1⟩)) (φ : FreeDeMorgan n) (hconst : LineConst Γ γ φ)
    (f₀ : PiEl A.toDepPresheaf B.toDepPresheaf (CubicalSet.restrict (CubeHom.inst0 n) γ))
    (hφ : φ = ⊤) :
    piTransp A B γ φ hconst f₀ ≍ f₀ := by
  refine piEl_heq_of_app (hconst.inst1_eq_inst0 hφ) (fun {m} σ a₁ a₂ ha ↦ ?_)
  unfold piTransp
  dsimp only
  have hσ : CubeHom.eval σ φ = ⊤ := by rw [hφ, CubeHom.eval_top]
  refine HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_
  refine HEq.trans (B.transp_eq _ _ _ _ hσ) ?_
  refine HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_
  refine f₀.app_heq rfl ?_
  refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
  refine HEq.trans (A.transp_eq _ _ _ _ hσ) ?_
  exact HEq.trans (A.toDepPresheaf.castObj_heq _ _) ha

/-- Naturality of `piTransp` under cube substitutions `τ`. -/
theorem subst_piTransp {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ)
    (B : KanType.{max u v, w} A.toDepPresheaf.ext) {m n : ℕ}
    (τ : CubeCat.mk m ⟶ CubeCat.mk n) (γ : Γ.obj (op ⟨n + 1⟩)) (φ : FreeDeMorgan n)
    (hconst : LineConst Γ γ φ)
    (f₀ : PiEl A.toDepPresheaf B.toDepPresheaf (CubicalSet.restrict (CubeHom.inst0 n) γ)) :
    (piDep A.toDepPresheaf B.toDepPresheaf).subst τ (piTransp A B γ φ hconst f₀) ≍
      piTransp A B (CubicalSet.restrict (CubeHom.lift τ) γ) (CubeHom.eval τ φ)
        (hconst.reindex τ)
        ((piDep A.toDepPresheaf B.toDepPresheaf).castObj (by
          rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.inst_comp_lift,
            CubeHom.comp_inst, CubeHom.eval_bot])
          ((piDep A.toDepPresheaf B.toDepPresheaf).subst τ f₀)) := by
  have hctx1 : CubicalSet.restrict τ (CubicalSet.restrict (CubeHom.inst1 n) γ) =
      CubicalSet.restrict (CubeHom.inst1 m) (CubicalSet.restrict (CubeHom.lift τ) γ) := by
    rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.inst_comp_lift,
      CubeHom.comp_inst, CubeHom.eval_top]
  refine piEl_heq_of_app hctx1 (fun {k} σ a₁ a₂ ha ↦ ?_)
  dsimp only [piDep, piTransp]
  refine HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_
  refine HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_
  refine HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_)
  have hline : (⟨CubicalSet.restrict (CubeHom.lift (σ ≫ τ)) γ,
      piTranspBackFill A γ φ hconst (σ ≫ τ)
        (A.toDepPresheaf.castObj (CubicalSet.restrict_comp σ τ _).symm a₁)⟩ :
        A.toDepPresheaf.ext.obj (op ⟨k + 1⟩)) =
      ⟨CubicalSet.restrict (CubeHom.lift σ) (CubicalSet.restrict (CubeHom.lift τ) γ),
        piTranspBackFill A (CubicalSet.restrict (CubeHom.lift τ) γ) (CubeHom.eval τ φ)
          (hconst.reindex τ) σ a₂⟩ := by
    apply Sigma.ext
    · dsimp only
      rw [← CubicalSet.restrict_comp, ← CubeHom.lift_comp]
    · unfold piTranspBackFill
      refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
      refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
      have hγ' : CubicalSet.restrict (CubeHom.revLast k)
          (CubicalSet.restrict (CubeHom.lift (σ ≫ τ)) γ) =
          CubicalSet.restrict (CubeHom.revLast k)
            (CubicalSet.restrict (CubeHom.lift σ) (CubicalSet.restrict (CubeHom.lift τ) γ)) := by
        rw [← CubicalSet.restrict_comp (CubeHom.lift σ), ← CubeHom.lift_comp]
      refine (A.subst_heq rfl hγ' ?_).symm
      refine A.transpFill_val_heq hγ' (CubeHom.eval_comp σ τ φ) _ _ ?_
      refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
      exact HEq.trans (A.toDepPresheaf.castObj_heq _ _)
        (HEq.trans ha (A.toDepPresheaf.castObj_heq _ _).symm)
  refine (B.transp_heq hline (CubeHom.eval_comp σ τ φ) _ _ ?_).symm
  refine HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_
  refine HEq.symm (HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_)
  have hcast_app : ∀ {γ₁ γ₂ : Γ.obj (op ⟨m⟩)} (hγ : γ₁ = γ₂)
      (g : PiEl A.toDepPresheaf B.toDepPresheaf γ₁)
      (x : A.obj (CubicalSet.restrict σ γ₂)),
      ((piDep A.toDepPresheaf B.toDepPresheaf).castObj hγ g).app σ x ≍
        g.app σ (A.toDepPresheaf.castObj (by rw [hγ]) x) := by
    rintro _ _ rfl g x
    rw [eq_of_heq ((piDep A.toDepPresheaf B.toDepPresheaf).castObj_heq rfl g),
      eq_of_heq (A.toDepPresheaf.castObj_heq rfl x)]
  refine HEq.trans (hcast_app _ _ _) ?_
  dsimp only [piDep]
  refine HEq.trans (B.toDepPresheaf.castObj_heq _ _) ?_
  refine f₀.app_heq rfl ?_
  refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
  refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
  refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
  refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
  have hγ' : CubicalSet.restrict (CubeHom.revLast k)
      (CubicalSet.restrict (CubeHom.lift (σ ≫ τ)) γ) =
      CubicalSet.restrict (CubeHom.revLast k)
        (CubicalSet.restrict (CubeHom.lift σ) (CubicalSet.restrict (CubeHom.lift τ) γ)) := by
    rw [← CubicalSet.restrict_comp (CubeHom.lift σ), ← CubeHom.lift_comp]
  refine A.transp_heq hγ' (CubeHom.eval_comp σ τ φ) _ _ ?_
  refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
  exact HEq.trans (A.toDepPresheaf.castObj_heq _ _)
    (HEq.trans ha (A.toDepPresheaf.castObj_heq _ _).symm)

/-- Dependent function Kan type `(x : A) → B x`. -/
@[expose]
def pi {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ)
    (B : KanType.{max u v, w} A.toDepPresheaf.ext) : KanType.{u, max v w} Γ where
  toDepPresheaf := piDep A.toDepPresheaf B.toDepPresheaf
  hcomp := piHcomp A.toDepPresheaf B
  hcomp_eq := piHcomp_eq A.toDepPresheaf B
  subst_hcomp := subst_piHcomp A.toDepPresheaf B
  transp := piTransp A B
  transp_eq := piTransp_eq A B
  subst_transp := subst_piTransp A B

end KanType

end Papers.arxiv_2511_21209
