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

public import Papers.arxiv_2511_21209.Kan

/-!
# Derived Path Operations, Lemma 4.6, Lemma 4.9, and Path Induction

This module builds the derived path combinators used throughout Sections 4.1–4.4 of
`arXiv:2511.21209` on top of the Kan operations in `Papers.arxiv_2511_21209.Kan`.

## Main definitions

* `Papers.arxiv_2511_21209.Path.cong`, `PathP.cong`: functorial action of natural maps on paths.
* `Papers.arxiv_2511_21209.KanType.pathJ`: path induction defined via `transport`
  (Section 4.3.3).

## Main results

* `Papers.arxiv_2511_21209.KanType.pathToPathP` (**Lemma 4.6**): constructing a
  heterogeneous path `PathP A γ x y` from a homogeneous path `Path A (transport γ x) y`.
* `Papers.arxiv_2511_21209.KanType.squareLine` (**Lemma 4.9**): connecting any two
  coordinates `(i₀, j₀)` and `(i₁, j₁)` in a square of types via `dmCoe`.
* `Papers.arxiv_2511_21209.KanType.pathJRefl`: propositional computation rule for `pathJ`
  via `transportRefl` without regularity.
-/

public section

namespace Papers.arxiv_2511_21209

open CategoryTheory Opposite

universe u v w

/-! ### Path Congruence (`cong`) -/

namespace Path

/-- Functorial action `cong` of a natural fiberwise map on homogeneous paths. -/
def cong {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {B : DepPresheaf.{u, w} Γ}
    (f : ∀ {n : ℕ} {γ : Γ.obj (op ⟨n⟩)}, A.obj γ → B.obj γ)
    (hf : ∀ {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) {γ : Γ.obj (op ⟨n⟩)} (a : A.obj γ),
      B.subst σ (f a) = f (A.subst σ a))
    {n : ℕ} {γ : Γ.obj (op ⟨n⟩)} {a₀ a₁ : A.obj γ} (p : Path A a₀ a₁) :
    Path B (f a₀) (f a₁) where
  val := f p.val
  at0 := by
    rw [hf (CubeHom.inst0 n) p.val]
    have hγ : CubicalSet.restrict (CubeHom.inst0 n) (CubicalSet.restrict (CubeHom.weaken n) γ) =
        γ := by
      rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]
    have hcongr : ∀ {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (h : γ₁ = γ₂) {x : A.obj γ₁} {y : A.obj γ₂},
        x ≍ y → f x ≍ f y := by
      rintro _ _ rfl _ _ h; cases h; exact HEq.rfl
    exact hcongr hγ p.at0
  at1 := by
    rw [hf (CubeHom.inst1 n) p.val]
    have hγ : CubicalSet.restrict (CubeHom.inst1 n) (CubicalSet.restrict (CubeHom.weaken n) γ) =
        γ := by
      rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]
    have hcongr : ∀ {γ₁ γ₂ : Γ.obj (op ⟨n⟩)} (h : γ₁ = γ₂) {x : A.obj γ₁} {y : A.obj γ₂},
        x ≍ y → f x ≍ f y := by
      rintro _ _ rfl _ _ h; cases h; exact HEq.rfl
    exact hcongr hγ p.at1

/-- Naturality of `Path.cong` under cube substitutions. -/
theorem subst_cong {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {B : DepPresheaf.{u, w} Γ}
    (f : ∀ {n : ℕ} {γ : Γ.obj (op ⟨n⟩)}, A.obj γ → B.obj γ)
    (hf : ∀ {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) {γ : Γ.obj (op ⟨n⟩)} (a : A.obj γ),
      B.subst σ (f a) = f (A.subst σ a))
    {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n)
    {γ : Γ.obj (op ⟨n⟩)} {a₀ a₁ : A.obj γ} (p : Path A a₀ a₁) :
    ((p.cong f hf).subst σ).val ≍ ((p.subst σ).cong f hf).val := by
  refine HEq.trans (Path.subst_val_heq σ (p.cong f hf)) ?_
  rw [show (p.cong f hf).val = f p.val from rfl, hf (CubeHom.lift σ) p.val]
  have hγ : CubicalSet.restrict (CubeHom.lift σ) (CubicalSet.restrict (CubeHom.weaken n) γ) =
      CubicalSet.restrict (CubeHom.weaken m) (CubicalSet.restrict σ γ) := by
    rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.lift_comp_weaken]
  have hcongr : ∀ {γ₁ γ₂ : Γ.obj (op ⟨m + 1⟩)} (h : γ₁ = γ₂) {x : A.obj γ₁} {y : A.obj γ₂},
      x ≍ y → f x ≍ f y := by
    rintro _ _ rfl _ _ h; cases h; exact HEq.rfl
  exact hcongr hγ (p.subst_val_heq σ).symm

end Path

namespace PathP

/-- Functorial action `cong` of a natural fiberwise map on heterogeneous paths. -/
def cong {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {B : DepPresheaf.{u, w} Γ}
    (f : ∀ {n : ℕ} {γ : Γ.obj (op ⟨n⟩)}, A.obj γ → B.obj γ)
    (hf : ∀ {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) {γ : Γ.obj (op ⟨n⟩)} (a : A.obj γ),
      B.subst σ (f a) = f (A.subst σ a))
    {n : ℕ} {γ : Γ.obj (op ⟨n + 1⟩)}
    {a₀ : A.obj (CubicalSet.restrict (CubeHom.inst0 n) γ)}
    {a₁ : A.obj (CubicalSet.restrict (CubeHom.inst1 n) γ)}
    (p : PathP A γ a₀ a₁) : PathP B γ (f a₀) (f a₁) where
  val := f p.val
  at0 := by rw [hf (CubeHom.inst0 n) p.val, p.at0]
  at1 := by rw [hf (CubeHom.inst1 n) p.val, p.at1]

end PathP

/-! ### Lemma 4.6 (`Path to PathP`), Lemma 4.9 (`squareLine`), and Path Induction `J` -/

namespace KanType

private def pathToPathPTube {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {n : ℕ}
    (γ : Γ.obj (op ⟨n + 1⟩))
    (x : A.obj (CubicalSet.restrict (CubeHom.inst0 n) γ))
    (y : A.obj (CubicalSet.restrict (CubeHom.inst1 n) γ))
    (p : Path A.toDepPresheaf (A.transport γ x) y) :
    PartialTube A.toDepPresheaf γ
      ((FreeDeMorgan.var (Fin.last n))ᶜ ⊔ FreeDeMorgan.var (Fin.last n)) :=
  PartialTube.or
    { app := fun σ _ h ↦
        A.toDepPresheaf.castObj (by
          rw [CubeHom.eval_compl, CubeHom.eval_var, DeMorganAlgebra.compl_eq_top_iff] at h
          rw [← CubicalSet.restrict_comp, CubeHom.comp_inst, CubeHom.eval_bot, ← h,
            ← CubeHom.eq_snoc_weaken σ])
          (A.subst (σ ≫ CubeHom.weaken n) x)
      natural := fun τ σ _ h ↦ by
        refine HEq.trans (A.toDepPresheaf.subst_castObj_heq τ _ _) ?_
        refine HEq.trans (A.subst_comp τ (σ ≫ CubeHom.weaken n) x).symm ?_
        refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
        exact A.subst_heq (Category.assoc τ σ (CubeHom.weaken n)) rfl HEq.rfl }
    { app := fun σ r h ↦
        A.toDepPresheaf.castObj (by
          rw [CubeHom.eval_var] at h
          rw [← CubicalSet.restrict_comp, CubeHom.comp_inst, CubeHom.eval_top, ← h,
            ← CubeHom.eq_snoc_weaken σ])
          (p.evalAt (σ ≫ CubeHom.weaken n) r)
      natural := fun τ σ r h ↦ by
        refine HEq.trans (A.toDepPresheaf.subst_castObj_heq τ _ _) ?_
        refine HEq.trans (p.subst_evalAt τ (σ ≫ CubeHom.weaken n) r) ?_
        refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
        have hassoc : (τ ≫ σ) ≫ CubeHom.weaken n = τ ≫ σ ≫ CubeHom.weaken n :=
          Category.assoc τ σ (CubeHom.weaken n)
        refine HEq.trans (p.evalAt_heq_subst _ _) ?_
        refine HEq.symm (HEq.trans (p.evalAt_heq_subst _ _) ?_)
        exact A.subst_heq (by rw [hassoc]) rfl HEq.rfl }
    (fun σ _ h₁ h₂ ↦ by
      rw [CubeHom.eval_compl, CubeHom.eval_var, DeMorganAlgebra.compl_eq_top_iff] at h₁
      rw [CubeHom.eval_var] at h₂
      exact absurd (h₁.symm.trans h₂) (FreeDeMorgan.bot_ne_top _))

private theorem pathToPathPTube_agree {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {n : ℕ}
    (γ : Γ.obj (op ⟨n + 1⟩))
    (x : A.obj (CubicalSet.restrict (CubeHom.inst0 n) γ))
    (y : A.obj (CubicalSet.restrict (CubeHom.inst1 n) γ))
    (p : Path A.toDepPresheaf (A.transport γ x) y)
    {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk (n + 1))
    (h : CubeHom.eval σ
      ((FreeDeMorgan.var (Fin.last n))ᶜ ⊔ FreeDeMorgan.var (Fin.last n)) = ⊤) :
    A.subst σ (A.transpFill γ ⊥ (LineConst.bot γ) x).val =
      (pathToPathPTube A γ x y p).app σ ⊥ h := by
  unfold pathToPathPTube
  by_cases h₁ : CubeHom.eval σ (FreeDeMorgan.var (Fin.last n))ᶜ = ⊤
  · rw [PartialTube.or_left _ _ _ _ _ h h₁]
    apply eq_of_heq
    have h0 : σ.toFun (Fin.last n) = ⊥ := by
      rwa [CubeHom.eval_compl, CubeHom.eval_var, DeMorganAlgebra.compl_eq_top_iff] at h₁
    have hσ : σ = (σ ≫ CubeHom.weaken n) ≫ CubeHom.inst0 n := by
      rw [CubeHom.comp_inst, CubeHom.eval_bot, ← h0, ← CubeHom.eq_snoc_weaken σ]
    refine HEq.trans (A.subst_heq hσ rfl HEq.rfl) ?_
    refine HEq.trans (A.subst_comp (σ ≫ CubeHom.weaken n) (CubeHom.inst0 n) _) ?_
    rw [(A.transpFill γ ⊥ (LineConst.bot γ) x).at0]
    exact (A.toDepPresheaf.castObj_heq _ _).symm
  · have h₂ : CubeHom.eval σ (FreeDeMorgan.var (Fin.last n)) = ⊤ :=
      ((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left h₁
    rw [PartialTube.or_right _ _ _ _ _ h h₂]
    apply eq_of_heq
    have h1 : σ.toFun (Fin.last n) = ⊤ := by rwa [CubeHom.eval_var] at h₂
    have hσ : σ = (σ ≫ CubeHom.weaken n) ≫ CubeHom.inst1 n := by
      rw [CubeHom.comp_inst, CubeHom.eval_top, ← h1, ← CubeHom.eq_snoc_weaken σ]
    refine HEq.trans (A.subst_heq hσ rfl HEq.rfl) ?_
    refine HEq.trans (A.subst_comp (σ ≫ CubeHom.weaken n) (CubeHom.inst1 n) _) ?_
    have hat1 := (A.transpFill γ ⊥ (LineConst.bot γ) x).at1
    refine HEq.trans (heq_of_eq (congrArg (A.subst (σ ≫ CubeHom.weaken n)) hat1)) ?_
    dsimp only
    rw [← A.transport_eq_transp γ x, ← p.evalAt_bot (σ ≫ CubeHom.weaken n)]
    exact (A.toDepPresheaf.castObj_heq _ _).symm

/-- **Lemma 4.6** (`Path to PathP`, `paper.md` line 335):
Given a line of types `γ : Γ.obj (op ⟨n + 1⟩)`, `x : A(γ 0)`, `y : A(γ 1)`, and a homogeneous
path `p : Path A (A.transport γ x) y` in `A(γ 1)`, constructs a heterogeneous path
`PathP A γ x y` by a single `hcomp` on top of `transpFill` (Proposition 2.1). -/
def pathToPathP {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {n : ℕ}
    (γ : Γ.obj (op ⟨n + 1⟩))
    (x : A.obj (CubicalSet.restrict (CubeHom.inst0 n) γ))
    (y : A.obj (CubicalSet.restrict (CubeHom.inst1 n) γ))
    (p : Path A.toDepPresheaf (A.transport γ x) y) :
    PathP A.toDepPresheaf γ x y where
  val :=
    A.hcomp γ ((FreeDeMorgan.var (Fin.last n))ᶜ ⊔ FreeDeMorgan.var (Fin.last n))
      (pathToPathPTube A γ x y p)
      (A.transpFill γ ⊥ (LineConst.bot γ) x).val
      (pathToPathPTube_agree A γ x y p)
  at0 := eq_of_heq (by
    have h₁ : CubeHom.eval (CubeHom.inst0 n) (FreeDeMorgan.var (Fin.last n))ᶜ = ⊤ := by
      rw [CubeHom.eval_compl, CubeHom.inst_eval_last, DeMorganAlgebra.compl_bot]
    have hsup : CubeHom.eval (CubeHom.inst0 n)
        ((FreeDeMorgan.var (Fin.last n))ᶜ ⊔ FreeDeMorgan.var (Fin.last n)) = ⊤ := by
      rw [CubeHom.eval_sup, h₁, top_sup_eq]
    rw [A.subst_hcomp_of_holds (CubeHom.inst0 n) _ _ (pathToPathPTube A γ x y p) _
      (pathToPathPTube_agree A γ x y p) hsup]
    unfold pathToPathPTube
    rw [PartialTube.or_left _ _ _ _ _ hsup h₁]
    refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
    exact HEq.trans (A.subst_heq (CubeHom.inst_comp_weaken ⊥) rfl HEq.rfl) (A.subst_id x))
  at1 := eq_of_heq (by
    have h₂ : CubeHom.eval (CubeHom.inst1 n) (FreeDeMorgan.var (Fin.last n)) = ⊤ := by
      rw [CubeHom.inst_eval_last]
    have hsup : CubeHom.eval (CubeHom.inst1 n)
        ((FreeDeMorgan.var (Fin.last n))ᶜ ⊔ FreeDeMorgan.var (Fin.last n)) = ⊤ := by
      rw [CubeHom.eval_sup, h₂, sup_top_eq]
    rw [A.subst_hcomp_of_holds (CubeHom.inst1 n) _ _ (pathToPathPTube A γ x y p) _
      (pathToPathPTube_agree A γ x y p) hsup]
    unfold pathToPathPTube
    rw [PartialTube.or_right _ _ _ _ _ hsup h₂]
    refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
    rw [p.evalAt_top]
    exact HEq.trans (A.subst_heq (CubeHom.inst_comp_weaken ⊤) rfl HEq.rfl) (A.subst_id y))

/-- Naturality of `pathToPathP` under cube substitutions `τ`. -/
theorem subst_pathToPathP {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {m n : ℕ}
    (τ : CubeCat.mk m ⟶ CubeCat.mk n) (γ : Γ.obj (op ⟨n + 1⟩))
    (x : A.obj (CubicalSet.restrict (CubeHom.inst0 n) γ))
    (y : A.obj (CubicalSet.restrict (CubeHom.inst1 n) γ))
    (p : Path A.toDepPresheaf (A.transport γ x) y) :
    A.subst (CubeHom.lift τ) (A.pathToPathP γ x y p).val ≍
      (A.pathToPathP (CubicalSet.restrict (CubeHom.lift τ) γ)
        (A.toDepPresheaf.castObj (by
          rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.inst_comp_lift,
            CubeHom.comp_inst, CubeHom.eval_bot]) (A.subst τ x))
        (A.toDepPresheaf.castObj (by
          rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.inst_comp_lift,
            CubeHom.comp_inst, CubeHom.eval_top]) (A.subst τ y))
        { val := A.toDepPresheaf.castObj (by
            rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.lift_comp_weaken,
              ← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, Category.assoc,
              CubeHom.comp_inst, CubeHom.eval_top, ← CubeHom.inst_comp_lift, ← Category.assoc])
            (A.subst (CubeHom.lift τ) p.val)
          at0 := by
            refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.inst0 m) _ _) ?_
            refine HEq.trans (A.subst_comp (CubeHom.inst0 m) (CubeHom.lift τ) p.val).symm ?_
            refine HEq.trans (A.subst_heq (by
              rw [CubeHom.inst_comp_lift, ← CubeHom.eval_bot τ, ← CubeHom.comp_inst])
              rfl HEq.rfl) ?_
            refine HEq.trans (A.subst_comp τ (CubeHom.inst0 n) p.val) ?_
            refine HEq.trans (A.subst_heq rfl (by
              rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken,
                CubicalSet.restrict_id]) p.at0) ?_
            exact A.subst_transport τ γ x
          at1 := by
            refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (CubeHom.inst1 m) _ _) ?_
            refine HEq.trans (A.subst_comp (CubeHom.inst1 m) (CubeHom.lift τ) p.val).symm ?_
            refine HEq.trans (A.subst_heq (by
              rw [CubeHom.inst_comp_lift, ← CubeHom.eval_top τ, ← CubeHom.comp_inst])
              rfl HEq.rfl) ?_
            refine HEq.trans (A.subst_comp τ (CubeHom.inst1 n) p.val) ?_
            refine HEq.trans (A.subst_heq rfl (by
              rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken,
                CubicalSet.restrict_id]) p.at1) ?_
            exact (A.toDepPresheaf.castObj_heq _ _).symm }).val := by
  unfold pathToPathP
  dsimp only
  rw [A.subst_hcomp (CubeHom.lift τ) _ _ (pathToPathPTube A γ x y p) _
    (pathToPathPTube_agree A γ x y p)]
  have hφ : CubeHom.eval (CubeHom.lift τ)
      ((FreeDeMorgan.var (Fin.last n))ᶜ ⊔ FreeDeMorgan.var (Fin.last n)) =
      (FreeDeMorgan.var (Fin.last m))ᶜ ⊔ FreeDeMorgan.var (Fin.last m) := by
    rw [CubeHom.eval_sup, CubeHom.eval_compl, CubeHom.lift_eval_last]
  refine A.hcomp_heq rfl hφ ?_
    (HEq.trans (A.subst_transpFill τ γ ⊥ (LineConst.bot γ) x)
      (A.transpFill_val_heq rfl (CubeHom.eval_bot τ) _ _ HEq.rfl)) _ _
  apply heq_of_eqRec_eq
    (congrArg (PartialTube A.toDepPresheaf (CubicalSet.restrict (CubeHom.lift τ) γ)) hφ)
  apply PartialTube.ext
  funext k σ r h
  apply eq_of_heq
  have hrec : ∀ {ψ₁ ψ₂ : FreeDeMorgan (m + 1)} (heq : ψ₁ = ψ₂)
      (v : PartialTube A.toDepPresheaf (CubicalSet.restrict (CubeHom.lift τ) γ) ψ₁)
      (hp : CubeHom.eval σ ψ₂ = ⊤),
      (congrArg (PartialTube A.toDepPresheaf (CubicalSet.restrict (CubeHom.lift τ) γ)) heq ▸
        v).app σ r hp ≍ v.app σ r (by rwa [heq]) := by
    rintro _ _ rfl _ _; exact HEq.rfl
  refine HEq.trans (hrec hφ _ h) ?_
  refine HEq.trans (PartialTube.reindex_app_heq _ _ _ _ _) ?_
  unfold pathToPathPTube
  by_cases h₁ : CubeHom.eval σ (FreeDeMorgan.var (Fin.last m))ᶜ = ⊤
  · have h₁' : CubeHom.eval (σ ≫ CubeHom.lift τ) (FreeDeMorgan.var (Fin.last n))ᶜ = ⊤ := by
      rwa [CubeHom.eval_comp, CubeHom.eval_compl, CubeHom.lift_eval_last]
    rw [PartialTube.or_left _ _ _ _ _ _ h₁', PartialTube.or_left _ _ _ _ _ _ h₁]
    refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
    refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
    refine HEq.trans (A.toDepPresheaf.subst_castObj_heq (σ ≫ CubeHom.weaken m) _ _) ?_
    refine HEq.trans (A.subst_comp (σ ≫ CubeHom.weaken m) τ x).symm ?_
    exact A.subst_heq (by rw [Category.assoc, ← CubeHom.lift_comp_weaken, ← Category.assoc]) rfl
      HEq.rfl
  · have h₂ : CubeHom.eval σ (FreeDeMorgan.var (Fin.last m)) = ⊤ :=
      ((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left h₁
    have h₂' : CubeHom.eval (σ ≫ CubeHom.lift τ) (FreeDeMorgan.var (Fin.last n)) = ⊤ := by
      rwa [CubeHom.eval_comp, CubeHom.lift_eval_last]
    rw [PartialTube.or_right _ _ _ _ _ _ h₂', PartialTube.or_right _ _ _ _ _ _ h₂]
    refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
    refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
    refine HEq.trans (Path.evalAt_heq_subst _ _ _) ?_
    refine HEq.trans (A.toDepPresheaf.subst_castObj_heq _ _ _) ?_
    refine HEq.trans (A.subst_comp (CubeHom.snoc (σ ≫ CubeHom.weaken m) r) (CubeHom.lift τ)
      p.val).symm ?_
    refine HEq.symm (HEq.trans (p.evalAt_heq_subst _ _) ?_)
    exact A.subst_heq (by
      rw [CubeHom.snoc_comp_lift, Category.assoc, CubeHom.lift_comp_weaken, ← Category.assoc])
      rfl HEq.rfl

/-- **Lemma 4.9** (`paper.md` line 414):
Given a square `γ : Γ.obj (op ⟨n + 2⟩)` and any two coordinates `(i₀, j₀)` and `(i₁, j₁)`
in `FreeDeMorgan n`, the coerced line `squareLine γ i₀ j₀ i₁ j₁ := restrict (coeLine i₀ j₀ i₁ j₁) γ`
connects `restrict (inst2 i₀ j₀) γ` to `restrict (inst2 i₁ j₁) γ`. -/
def squareLine {Γ : CubicalSet.{u}} {n : ℕ} (γ : Γ.obj (op ⟨n + 2⟩))
    (i₀ j₀ i₁ j₁ : FreeDeMorgan n) : Γ.obj (op ⟨n + 1⟩) :=
  CubicalSet.restrict (CubeHom.coeLine i₀ j₀ i₁ j₁) γ

/-- Starting endpoint of `squareLine` at `k = ⊥` is `(i₀, j₀)` (Lemma 4.9). -/
@[simp]
theorem restrict_inst0_squareLine {Γ : CubicalSet.{u}} {n : ℕ} (γ : Γ.obj (op ⟨n + 2⟩))
    (i₀ j₀ i₁ j₁ : FreeDeMorgan n) :
    CubicalSet.restrict (CubeHom.inst0 n) (squareLine γ i₀ j₀ i₁ j₁) =
      CubicalSet.restrict (CubeHom.inst2 i₀ j₀) γ := by
  rw [squareLine, ← CubicalSet.restrict_comp, CubeHom.inst0_comp_coeLine]

/-- Ending endpoint of `squareLine` at `k = ⊤` is `(i₁, j₁)` (Lemma 4.9). -/
@[simp]
theorem restrict_inst1_squareLine {Γ : CubicalSet.{u}} {n : ℕ} (γ : Γ.obj (op ⟨n + 2⟩))
    (i₀ j₀ i₁ j₁ : FreeDeMorgan n) :
    CubicalSet.restrict (CubeHom.inst1 n) (squareLine γ i₀ j₀ i₁ j₁) =
      CubicalSet.restrict (CubeHom.inst2 i₁ j₁) γ := by
  rw [squareLine, ← CubicalSet.restrict_comp, CubeHom.inst1_comp_coeLine]

/-- On equal coordinates `(i, j)`, `squareLine` is definitionally constant (Appendix A.1). -/
@[simp]
theorem squareLine_self {Γ : CubicalSet.{u}} {n : ℕ} (γ : Γ.obj (op ⟨n + 2⟩))
    (i j : FreeDeMorgan n) :
    squareLine γ i j i j =
      CubicalSet.restrict (CubeHom.weaken n) (CubicalSet.restrict (CubeHom.inst2 i j) γ) := by
  rw [squareLine, CubeHom.coeLine_self, CubicalSet.restrict_comp]

/-- Naturality of `squareLine` under substitution `σ`. -/
theorem restrict_lift_squareLine {Γ : CubicalSet.{u}} {m n : ℕ}
    (σ : CubeCat.mk m ⟶ CubeCat.mk n) (γ : Γ.obj (op ⟨n + 2⟩))
    (i₀ j₀ i₁ j₁ : FreeDeMorgan n) :
    CubicalSet.restrict (CubeHom.lift σ) (squareLine γ i₀ j₀ i₁ j₁) =
      squareLine (CubicalSet.restrict (CubeHom.lift2 σ) γ)
        (CubeHom.eval σ i₀) (CubeHom.eval σ j₀) (CubeHom.eval σ i₁) (CubeHom.eval σ j₁) := by
  rw [squareLine, squareLine, ← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp,
    CubeHom.lift_comp_coeLine]

private theorem ext_inst0_path {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} {a y : A.obj γ} (p : Path A a y) :
    CubicalSet.restrict (Γ := A.ext) (CubeHom.inst0 n)
      ⟨CubicalSet.restrict (CubeHom.weaken n) γ, p.val⟩ = ⟨γ, a⟩ := by
  rw [DepPresheaf.restrict_ext]
  apply Sigma.ext
  · dsimp only
    rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]
  · exact p.at0

private theorem ext_inst1_path {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {n : ℕ}
    {γ : Γ.obj (op ⟨n⟩)} {a y : A.obj γ} (p : Path A a y) :
    CubicalSet.restrict (Γ := A.ext) (CubeHom.inst1 n)
      ⟨CubicalSet.restrict (CubeHom.weaken n) γ, p.val⟩ = ⟨γ, y⟩ := by
  rw [DepPresheaf.restrict_ext]
  apply Sigma.ext
  · dsimp only
    rw [← CubicalSet.restrict_comp, CubeHom.inst_comp_weaken, CubicalSet.restrict_id]
  · exact p.at1

/-- Path induction `J` defined via `transport` along the path `i ↦ (p i)` (Section 4.3.3,
line 489–492). Given a Kan family `P` over `A.ext`, a point `a : A.obj γ`, a base element
`d : P.obj ⟨γ, a⟩`, and any path `p : Path A a y`, produces an element of `P.obj ⟨γ, y⟩`. -/
def pathJ {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    (P : KanType.{max u v, v} A.ext) {n : ℕ} {γ : Γ.obj (op ⟨n⟩)}
    {a y : A.obj γ} (d : P.obj ⟨γ, a⟩) (p : Path A a y) : P.obj ⟨γ, y⟩ :=
  P.toDepPresheaf.castObj (ext_inst1_path p)
    (P.transport ⟨CubicalSet.restrict (CubeHom.weaken n) γ, p.val⟩
      (P.toDepPresheaf.castObj (ext_inst0_path p).symm d))

/-- Propositional computation rule `pathJ d (Path.refl a) ≡ d` via `transportRefl`
(Section 4.3.3, line 492: holds propositionally without regularity). -/
def pathJRefl {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    (P : KanType.{max u v, v} A.ext) {n : ℕ} {γ : Γ.obj (op ⟨n⟩)}
    {a : A.obj γ} (d : P.obj ⟨γ, a⟩) :
    Path P.toDepPresheaf (pathJ P d (Path.refl A a)) d where
  val := (P.transportRefl d).val
  at0 := by
    refine HEq.trans (P.transportRefl d).at0 ?_
    unfold pathJ
    refine HEq.trans (P.toDepPresheaf.castObj_heq _ _) ?_
    refine HEq.symm (HEq.trans (P.toDepPresheaf.castObj_heq _ _) ?_)
    refine P.transport_heq (by rw [DepPresheaf.restrict_ext, Path.refl_val]) ?_
    exact HEq.trans (P.toDepPresheaf.castObj_heq _ _) (P.toDepPresheaf.castObj_heq _ _).symm
  at1 := (P.transportRefl d).at1

/-- Naturality of `pathJ` under cube substitutions `σ`. -/
theorem subst_pathJ {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    (P : KanType.{max u v, v} A.ext) {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n)
    {γ : Γ.obj (op ⟨n⟩)} {a y : A.obj γ} (d : P.obj ⟨γ, a⟩) (p : Path A a y) :
    P.subst σ (pathJ P d p) = pathJ P (P.subst σ d) (p.subst σ) := by
  apply eq_of_heq
  unfold pathJ
  refine HEq.trans (P.toDepPresheaf.subst_castObj_heq σ _ _) ?_
  refine HEq.trans (P.subst_transport σ _ _) ?_
  refine HEq.symm (HEq.trans (P.toDepPresheaf.castObj_heq _ _) ?_)
  refine P.transport_heq ?_ ?_
  · rw [DepPresheaf.restrict_ext]
    apply Sigma.ext
    · dsimp only
      rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.lift_comp_weaken]
      rfl
    · exact p.subst_val_heq σ
  · refine HEq.trans (P.toDepPresheaf.castObj_heq _ _) ?_
    refine HEq.symm (HEq.trans (P.toDepPresheaf.castObj_heq _ _) ?_)
    exact P.toDepPresheaf.subst_castObj_heq σ _ _

/-- Naturality of `pathJRefl` under cube substitutions `σ`. -/
theorem subst_pathJRefl {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ}
    (P : KanType.{max u v, v} A.ext) {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n)
    {γ : Γ.obj (op ⟨n⟩)} {a : A.obj γ} (d : P.obj ⟨γ, a⟩)
    {d' : P.obj ⟨CubicalSet.restrict σ γ, A.subst σ a⟩} (hd : P.subst σ d ≍ d') :
    P.subst (CubeHom.lift σ) (pathJRefl P d).val ≍ (pathJRefl P d').val :=
  P.subst_transportRefl σ rfl hd

end KanType

end Papers.arxiv_2511_21209
