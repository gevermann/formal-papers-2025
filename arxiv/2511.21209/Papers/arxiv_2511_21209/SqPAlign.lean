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

public import Papers.arxiv_2511_21209.SumPathTypes

/-!
# Reusable Heterogeneous 4-Sided Square Boundary Alignment (`compSquare`)

This module provides `KanType.compSquare`, the heterogeneous counterpart to `KanType.hcompSquare`
in `Papers.arxiv_2511_21209.SqAlign`. Given a 3-cube context `γ : Γ.obj (op ⟨n + 3⟩)`, a bottom
square `base : A.obj (restrict (inst0 (n + 2)) γ)`, and four corner-compatible heterogeneous
alignment paths `pl, pr, pu, pd` over the lifted side faces of `γ`, `A.compSquare` produces a top
square in `A.obj (restrict (inst1 (n + 2)) γ)` via a single `A.comp`. It is used in Section 4.4
(Theorems 4.13, 4.15, 4.16, and Lemma 4.17).

## Main definitions

* `Papers.arxiv_2511_21209.KanType.compSquare`: aligns all four boundaries of a 2-cube along
  corner-compatible heterogeneous paths in a single `A.comp`.

## Main results

* `Papers.arxiv_2511_21209.KanType.compSquare_atL`, `compSquare_atR`, `compSquare_atU`,
  `compSquare_atD`: boundary computation laws on all four faces.
* `Papers.arxiv_2511_21209.KanType.subst_compSquare`: naturality under `CubeHom.lift2 τ`.
-/

public section

namespace Papers.arxiv_2511_21209

open CategoryTheory Opposite

universe u v

namespace KanType

private theorem lift_face_comp_inst0 {n : ℕ} (f : CubeCat.mk (n + 1) ⟶ CubeCat.mk (n + 2)) :
    CubeHom.inst0 (n + 1) ≫ CubeHom.lift f = f ≫ CubeHom.inst0 (n + 2) := by
  rw [CubeHom.inst0_comp_lift, CubeHom.comp_inst0]

private theorem lift_face_comp_inst1 {n : ℕ} (f : CubeCat.mk (n + 1) ⟶ CubeCat.mk (n + 2)) :
    CubeHom.inst1 (n + 1) ≫ CubeHom.lift f = f ≫ CubeHom.inst1 (n + 2) := by
  rw [CubeHom.inst1_comp_lift, CubeHom.comp_inst1]

private theorem snoc_bot_eq_comp_inst0 {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) :
    CubeHom.snoc σ ⊥ = σ ≫ CubeHom.inst0 n :=
  (CubeHom.comp_inst0 σ).symm

private theorem snoc_top_eq_comp_inst1 {m n : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk n) :
    CubeHom.snoc σ ⊤ = σ ≫ CubeHom.inst1 n :=
  (CubeHom.comp_inst1 σ).symm

private def compSquareTubeLR {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ) {n : ℕ}
    {γ : Γ.obj (op ⟨n + 3⟩)}
    {bL : A.obj (CubicalSet.restrict (CubeHom.inst0 (n + 1))
      (CubicalSet.restrict (CubeHom.lift (CubeHom.faceL n)) γ))}
    {l : A.obj (CubicalSet.restrict (CubeHom.inst1 (n + 1))
      (CubicalSet.restrict (CubeHom.lift (CubeHom.faceL n)) γ))}
    {bR : A.obj (CubicalSet.restrict (CubeHom.inst0 (n + 1))
      (CubicalSet.restrict (CubeHom.lift (CubeHom.faceR n)) γ))}
    {r : A.obj (CubicalSet.restrict (CubeHom.inst1 (n + 1))
      (CubicalSet.restrict (CubeHom.lift (CubeHom.faceR n)) γ))}
    (pl : PathP A (CubicalSet.restrict (CubeHom.lift (CubeHom.faceL n)) γ) bL l)
    (pr : PathP A (CubicalSet.restrict (CubeHom.lift (CubeHom.faceR n)) γ) bR r) :
    PartialHetTube A γ
      ((FreeDeMorgan.var (Fin.last n).castSucc)ᶜ ⊔ FreeDeMorgan.var (Fin.last n).castSucc) :=
  PartialHetTube.or
    { app := fun σ s h ↦
        A.castObj (by
          rw [CubeHom.eval_compl, CubeHom.eval_var, DeMorganAlgebra.compl_eq_top_iff] at h
          rw [← CubicalSet.restrict_comp, CubeHom.snoc_comp_lift, CubeHom.snoc_comp_faceL, ← h,
            ← CubeHom.eq_snoc2_weaken2 σ])
          (A.subst (CubeHom.snoc
            (CubeHom.snoc (σ ≫ CubeHom.weaken2 n) (σ.toFun (Fin.last (n + 1)))) s) pl.val)
      natural := fun τ σ s _ ↦ by
        refine HEq.trans (A.subst_castObj_heq τ _ _) ?_
        refine HEq.trans (A.subst_comp τ _ pl.val).symm ?_
        refine HEq.symm (HEq.trans (A.castObj_heq _ _) ?_)
        exact A.subst_heq (by
          rw [CubeHom.comp_snoc, CubeHom.comp_snoc, Category.assoc, CubeHom.comp_toFun])
          rfl HEq.rfl }
    { app := fun σ s h ↦
        A.castObj (by
          rw [CubeHom.eval_var] at h
          rw [← CubicalSet.restrict_comp, CubeHom.snoc_comp_lift, CubeHom.snoc_comp_faceR, ← h,
            ← CubeHom.eq_snoc2_weaken2 σ])
          (A.subst (CubeHom.snoc
            (CubeHom.snoc (σ ≫ CubeHom.weaken2 n) (σ.toFun (Fin.last (n + 1)))) s) pr.val)
      natural := fun τ σ s _ ↦ by
        refine HEq.trans (A.subst_castObj_heq τ _ _) ?_
        refine HEq.trans (A.subst_comp τ _ pr.val).symm ?_
        refine HEq.symm (HEq.trans (A.castObj_heq _ _) ?_)
        exact A.subst_heq (by
          rw [CubeHom.comp_snoc, CubeHom.comp_snoc, Category.assoc, CubeHom.comp_toFun])
          rfl HEq.rfl }
    (fun σ _ h₁ h₂ ↦ by
      rw [CubeHom.eval_compl, CubeHom.eval_var, DeMorganAlgebra.compl_eq_top_iff] at h₁
      rw [CubeHom.eval_var] at h₂
      exact absurd (h₁.symm.trans h₂) (FreeDeMorgan.bot_ne_top _))

private def compSquareTubeUD {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ) {n : ℕ}
    {γ : Γ.obj (op ⟨n + 3⟩)}
    {bU : A.obj (CubicalSet.restrict (CubeHom.inst0 (n + 1))
      (CubicalSet.restrict (CubeHom.lift (CubeHom.faceU n)) γ))}
    {u : A.obj (CubicalSet.restrict (CubeHom.inst1 (n + 1))
      (CubicalSet.restrict (CubeHom.lift (CubeHom.faceU n)) γ))}
    {bD : A.obj (CubicalSet.restrict (CubeHom.inst0 (n + 1))
      (CubicalSet.restrict (CubeHom.lift (CubeHom.faceD n)) γ))}
    {d : A.obj (CubicalSet.restrict (CubeHom.inst1 (n + 1))
      (CubicalSet.restrict (CubeHom.lift (CubeHom.faceD n)) γ))}
    (pu : PathP A (CubicalSet.restrict (CubeHom.lift (CubeHom.faceU n)) γ) bU u)
    (pd : PathP A (CubicalSet.restrict (CubeHom.lift (CubeHom.faceD n)) γ) bD d) :
    PartialHetTube A γ
      ((FreeDeMorgan.var (Fin.last (n + 1)))ᶜ ⊔ FreeDeMorgan.var (Fin.last (n + 1))) :=
  PartialHetTube.or
    { app := fun σ s h ↦
        A.castObj (by
          rw [CubeHom.eval_compl, CubeHom.eval_var, DeMorganAlgebra.compl_eq_top_iff] at h
          rw [← CubicalSet.restrict_comp, CubeHom.snoc_comp_lift, CubeHom.snoc_comp_faceU, ← h,
            ← CubeHom.eq_snoc2_weaken2 σ])
          (A.subst (CubeHom.snoc
            (CubeHom.snoc (σ ≫ CubeHom.weaken2 n) (σ.toFun (Fin.last n).castSucc)) s) pu.val)
      natural := fun τ σ s _ ↦ by
        refine HEq.trans (A.subst_castObj_heq τ _ _) ?_
        refine HEq.trans (A.subst_comp τ _ pu.val).symm ?_
        refine HEq.symm (HEq.trans (A.castObj_heq _ _) ?_)
        exact A.subst_heq (by
          rw [CubeHom.comp_snoc, CubeHom.comp_snoc, Category.assoc, CubeHom.comp_toFun])
          rfl HEq.rfl }
    { app := fun σ s h ↦
        A.castObj (by
          rw [CubeHom.eval_var] at h
          rw [← CubicalSet.restrict_comp, CubeHom.snoc_comp_lift, CubeHom.snoc_comp_faceD, ← h,
            ← CubeHom.eq_snoc2_weaken2 σ])
          (A.subst (CubeHom.snoc
            (CubeHom.snoc (σ ≫ CubeHom.weaken2 n) (σ.toFun (Fin.last n).castSucc)) s) pd.val)
      natural := fun τ σ s _ ↦ by
        refine HEq.trans (A.subst_castObj_heq τ _ _) ?_
        refine HEq.trans (A.subst_comp τ _ pd.val).symm ?_
        refine HEq.symm (HEq.trans (A.castObj_heq _ _) ?_)
        exact A.subst_heq (by
          rw [CubeHom.comp_snoc, CubeHom.comp_snoc, Category.assoc, CubeHom.comp_toFun])
          rfl HEq.rfl }
    (fun σ _ h₁ h₂ ↦ by
      rw [CubeHom.eval_compl, CubeHom.eval_var, DeMorganAlgebra.compl_eq_top_iff] at h₁
      rw [CubeHom.eval_var] at h₂
      exact absurd (h₁.symm.trans h₂) (FreeDeMorgan.bot_ne_top _))

private theorem het_corner_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {m n : ℕ}
    {γ₁ γ₂ : Γ.obj (op ⟨n + 2⟩)} {x₁ : A.obj (CubicalSet.restrict (CubeHom.inst0 (n + 1)) γ₁)}
    {y₁ : A.obj (CubicalSet.restrict (CubeHom.inst1 (n + 1)) γ₁)}
    {x₂ : A.obj (CubicalSet.restrict (CubeHom.inst0 (n + 1)) γ₂)}
    {y₂ : A.obj (CubicalSet.restrict (CubeHom.inst1 (n + 1)) γ₂)}
    (p₁ : PathP A γ₁ x₁ y₁) (p₂ : PathP A γ₂ x₂ y₂) (e₁ e₂ : FreeDeMorgan n)
    (hγ : CubicalSet.restrict (CubeHom.lift (CubeHom.inst e₁)) γ₁ =
      CubicalSet.restrict (CubeHom.lift (CubeHom.inst e₂)) γ₂)
    (hc : A.subst (CubeHom.lift (CubeHom.inst e₁)) p₁.val ≍
      A.subst (CubeHom.lift (CubeHom.inst e₂)) p₂.val)
    (σ₀ : CubeCat.mk m ⟶ CubeCat.mk n) (s : FreeDeMorgan m) :
    A.subst (CubeHom.snoc (CubeHom.snoc σ₀ (CubeHom.eval σ₀ e₁)) s) p₁.val ≍
      A.subst (CubeHom.snoc (CubeHom.snoc σ₀ (CubeHom.eval σ₀ e₂)) s) p₂.val := by
  have h1 : CubeHom.snoc (CubeHom.snoc σ₀ (CubeHom.eval σ₀ e₁)) s =
      CubeHom.snoc σ₀ s ≫ CubeHom.lift (CubeHom.inst e₁) := by
    rw [CubeHom.snoc_comp_lift, CubeHom.comp_inst]
  have h2 : CubeHom.snoc (CubeHom.snoc σ₀ (CubeHom.eval σ₀ e₂)) s =
      CubeHom.snoc σ₀ s ≫ CubeHom.lift (CubeHom.inst e₂) := by
    rw [CubeHom.snoc_comp_lift, CubeHom.comp_inst]
  refine HEq.trans (A.subst_heq h1 rfl HEq.rfl) ?_
  refine HEq.trans (A.subst_comp (CubeHom.snoc σ₀ s) (CubeHom.lift (CubeHom.inst e₁)) p₁.val) ?_
  refine HEq.symm (HEq.trans (A.subst_heq h2 rfl HEq.rfl) ?_)
  refine HEq.trans (A.subst_comp (CubeHom.snoc σ₀ s) (CubeHom.lift (CubeHom.inst e₂)) p₂.val) ?_
  exact A.subst_heq rfl hγ.symm hc.symm

private def compSquareTube {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ) {n : ℕ}
    {γ : Γ.obj (op ⟨n + 3⟩)}
    {bL : A.obj (CubicalSet.restrict (CubeHom.inst0 (n + 1))
      (CubicalSet.restrict (CubeHom.lift (CubeHom.faceL n)) γ))}
    {l : A.obj (CubicalSet.restrict (CubeHom.inst1 (n + 1))
      (CubicalSet.restrict (CubeHom.lift (CubeHom.faceL n)) γ))}
    {bR : A.obj (CubicalSet.restrict (CubeHom.inst0 (n + 1))
      (CubicalSet.restrict (CubeHom.lift (CubeHom.faceR n)) γ))}
    {r : A.obj (CubicalSet.restrict (CubeHom.inst1 (n + 1))
      (CubicalSet.restrict (CubeHom.lift (CubeHom.faceR n)) γ))}
    {bU : A.obj (CubicalSet.restrict (CubeHom.inst0 (n + 1))
      (CubicalSet.restrict (CubeHom.lift (CubeHom.faceU n)) γ))}
    {u : A.obj (CubicalSet.restrict (CubeHom.inst1 (n + 1))
      (CubicalSet.restrict (CubeHom.lift (CubeHom.faceU n)) γ))}
    {bD : A.obj (CubicalSet.restrict (CubeHom.inst0 (n + 1))
      (CubicalSet.restrict (CubeHom.lift (CubeHom.faceD n)) γ))}
    {d : A.obj (CubicalSet.restrict (CubeHom.inst1 (n + 1))
      (CubicalSet.restrict (CubeHom.lift (CubeHom.faceD n)) γ))}
    (pl : PathP A (CubicalSet.restrict (CubeHom.lift (CubeHom.faceL n)) γ) bL l)
    (pr : PathP A (CubicalSet.restrict (CubeHom.lift (CubeHom.faceR n)) γ) bR r)
    (pu : PathP A (CubicalSet.restrict (CubeHom.lift (CubeHom.faceU n)) γ) bU u)
    (pd : PathP A (CubicalSet.restrict (CubeHom.lift (CubeHom.faceD n)) γ) bD d)
    (hLU : A.subst (CubeHom.lift (CubeHom.inst0 n)) pl.val ≍
      A.subst (CubeHom.lift (CubeHom.inst0 n)) pu.val)
    (hRU : A.subst (CubeHom.lift (CubeHom.inst0 n)) pr.val ≍
      A.subst (CubeHom.lift (CubeHom.inst1 n)) pu.val)
    (hLD : A.subst (CubeHom.lift (CubeHom.inst1 n)) pl.val ≍
      A.subst (CubeHom.lift (CubeHom.inst0 n)) pd.val)
    (hRD : A.subst (CubeHom.lift (CubeHom.inst1 n)) pr.val ≍
      A.subst (CubeHom.lift (CubeHom.inst1 n)) pd.val) :
    PartialHetTube A γ (CubeHom.sqBoundary n) :=
  PartialHetTube.or (compSquareTubeLR A pl pr) (compSquareTubeUD A pu pd) (fun σ s hLR hUD ↦ by
    unfold compSquareTubeLR compSquareTubeUD
    by_cases hL : CubeHom.eval σ (FreeDeMorgan.var (Fin.last n).castSucc)ᶜ = ⊤
    · rw [PartialHetTube.or_left _ _ _ _ _ hLR hL]
      have hi : σ.toFun (Fin.last n).castSucc = ⊥ := by
        rwa [CubeHom.eval_compl, CubeHom.eval_var, DeMorganAlgebra.compl_eq_top_iff] at hL
      by_cases hU : CubeHom.eval σ (FreeDeMorgan.var (Fin.last (n + 1)))ᶜ = ⊤
      · rw [PartialHetTube.or_left _ _ _ _ _ hUD hU]
        have hj : σ.toFun (Fin.last (n + 1)) = ⊥ := by
          rwa [CubeHom.eval_compl, CubeHom.eval_var, DeMorganAlgebra.compl_eq_top_iff] at hU
        apply eq_of_heq
        refine HEq.trans (A.castObj_heq _ _) ?_
        refine HEq.symm (HEq.trans (A.castObj_heq _ _) ?_)
        rw [hi, hj, ← CubeHom.eval_bot (σ ≫ CubeHom.weaken2 n)]
        exact (het_corner_heq pl pu ⊥ ⊥ (by
          rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, ← CubeHom.lift_comp,
            ← CubeHom.lift_comp]
          change CubicalSet.restrict (CubeHom.lift (CubeHom.inst0 n ≫ CubeHom.faceL n)) γ =
            CubicalSet.restrict (CubeHom.lift (CubeHom.inst0 n ≫ CubeHom.faceU n)) γ
          rw [CubeHom.inst0_comp_faceL, CubeHom.inst0_comp_faceU]) hLU _ s).symm
      · have hD : CubeHom.eval σ (FreeDeMorgan.var (Fin.last (n + 1))) = ⊤ :=
          ((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left hU
        rw [PartialHetTube.or_right _ _ _ _ _ hUD hD]
        have hj : σ.toFun (Fin.last (n + 1)) = ⊤ := by rwa [CubeHom.eval_var] at hD
        apply eq_of_heq
        refine HEq.trans (A.castObj_heq _ _) ?_
        refine HEq.symm (HEq.trans (A.castObj_heq _ _) ?_)
        rw [hi, hj, ← CubeHom.eval_bot (σ ≫ CubeHom.weaken2 n),
          ← CubeHom.eval_top (σ ≫ CubeHom.weaken2 n)]
        exact (het_corner_heq pl pd ⊤ ⊥ (by
          rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, ← CubeHom.lift_comp,
            ← CubeHom.lift_comp]
          change CubicalSet.restrict (CubeHom.lift (CubeHom.inst1 n ≫ CubeHom.faceL n)) γ =
            CubicalSet.restrict (CubeHom.lift (CubeHom.inst0 n ≫ CubeHom.faceD n)) γ
          rw [CubeHom.inst1_comp_faceL, CubeHom.inst0_comp_faceD]) hLD _ s).symm
    · have hR : CubeHom.eval σ (FreeDeMorgan.var (Fin.last n).castSucc) = ⊤ :=
        ((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left hL
      rw [PartialHetTube.or_right _ _ _ _ _ hLR hR]
      have hi : σ.toFun (Fin.last n).castSucc = ⊤ := by rwa [CubeHom.eval_var] at hR
      by_cases hU : CubeHom.eval σ (FreeDeMorgan.var (Fin.last (n + 1)))ᶜ = ⊤
      · rw [PartialHetTube.or_left _ _ _ _ _ hUD hU]
        have hj : σ.toFun (Fin.last (n + 1)) = ⊥ := by
          rwa [CubeHom.eval_compl, CubeHom.eval_var, DeMorganAlgebra.compl_eq_top_iff] at hU
        apply eq_of_heq
        refine HEq.trans (A.castObj_heq _ _) ?_
        refine HEq.symm (HEq.trans (A.castObj_heq _ _) ?_)
        rw [hi, hj, ← CubeHom.eval_bot (σ ≫ CubeHom.weaken2 n),
          ← CubeHom.eval_top (σ ≫ CubeHom.weaken2 n)]
        exact (het_corner_heq pr pu ⊥ ⊤ (by
          rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, ← CubeHom.lift_comp,
            ← CubeHom.lift_comp]
          change CubicalSet.restrict (CubeHom.lift (CubeHom.inst0 n ≫ CubeHom.faceR n)) γ =
            CubicalSet.restrict (CubeHom.lift (CubeHom.inst1 n ≫ CubeHom.faceU n)) γ
          rw [CubeHom.inst0_comp_faceR, CubeHom.inst1_comp_faceU]) hRU _ s).symm
      · have hD : CubeHom.eval σ (FreeDeMorgan.var (Fin.last (n + 1))) = ⊤ :=
          ((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left hU
        rw [PartialHetTube.or_right _ _ _ _ _ hUD hD]
        have hj : σ.toFun (Fin.last (n + 1)) = ⊤ := by rwa [CubeHom.eval_var] at hD
        apply eq_of_heq
        refine HEq.trans (A.castObj_heq _ _) ?_
        refine HEq.symm (HEq.trans (A.castObj_heq _ _) ?_)
        rw [hi, hj, ← CubeHom.eval_top (σ ≫ CubeHom.weaken2 n)]
        exact (het_corner_heq pr pd ⊤ ⊤ (by
          rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, ← CubeHom.lift_comp,
            ← CubeHom.lift_comp]
          change CubicalSet.restrict (CubeHom.lift (CubeHom.inst1 n ≫ CubeHom.faceR n)) γ =
            CubicalSet.restrict (CubeHom.lift (CubeHom.inst1 n ≫ CubeHom.faceD n)) γ
          rw [CubeHom.inst1_comp_faceR, CubeHom.inst1_comp_faceD]) hRD _ s).symm)

private theorem compSquareTube_left {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ) {n m : ℕ}
    {γ : Γ.obj (op ⟨n + 3⟩)} {bL l bR r bU u bD d}
    (pl : PathP A (CubicalSet.restrict (CubeHom.lift (CubeHom.faceL n)) γ) bL l)
    (pr : PathP A (CubicalSet.restrict (CubeHom.lift (CubeHom.faceR n)) γ) bR r)
    (pu : PathP A (CubicalSet.restrict (CubeHom.lift (CubeHom.faceU n)) γ) bU u)
    (pd : PathP A (CubicalSet.restrict (CubeHom.lift (CubeHom.faceD n)) γ) bD d)
    (hLU hRU hLD hRD) (σ : CubeCat.mk m ⟶ CubeCat.mk (n + 2)) (s : FreeDeMorgan m)
    (h : CubeHom.eval σ (CubeHom.sqBoundary n) = ⊤)
    (hLR : CubeHom.eval σ
      ((FreeDeMorgan.var (Fin.last n).castSucc)ᶜ ⊔ FreeDeMorgan.var (Fin.last n).castSucc) = ⊤) :
    (compSquareTube A pl pr pu pd hLU hRU hLD hRD).app σ s h =
      (compSquareTubeLR A pl pr).app σ s hLR :=
  PartialHetTube.or_left _ _ _ σ s h hLR

private theorem compSquareTube_right {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ) {n m : ℕ}
    {γ : Γ.obj (op ⟨n + 3⟩)} {bL l bR r bU u bD d}
    (pl : PathP A (CubicalSet.restrict (CubeHom.lift (CubeHom.faceL n)) γ) bL l)
    (pr : PathP A (CubicalSet.restrict (CubeHom.lift (CubeHom.faceR n)) γ) bR r)
    (pu : PathP A (CubicalSet.restrict (CubeHom.lift (CubeHom.faceU n)) γ) bU u)
    (pd : PathP A (CubicalSet.restrict (CubeHom.lift (CubeHom.faceD n)) γ) bD d)
    (hLU hRU hLD hRD) (σ : CubeCat.mk m ⟶ CubeCat.mk (n + 2)) (s : FreeDeMorgan m)
    (h : CubeHom.eval σ (CubeHom.sqBoundary n) = ⊤)
    (hUD : CubeHom.eval σ
      ((FreeDeMorgan.var (Fin.last (n + 1)))ᶜ ⊔ FreeDeMorgan.var (Fin.last (n + 1))) = ⊤) :
    (compSquareTube A pl pr pu pd hLU hRU hLD hRD).app σ s h =
      (compSquareTubeUD A pu pd).app σ s hUD :=
  PartialHetTube.or_right _ _ _ σ s h hUD

private theorem compSquareTube_agree {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ) {n : ℕ}
    {γ : Γ.obj (op ⟨n + 3⟩)} (base : A.obj (CubicalSet.restrict (CubeHom.inst0 (n + 2)) γ))
    {bL : A.obj (CubicalSet.restrict (CubeHom.inst0 (n + 1))
      (CubicalSet.restrict (CubeHom.lift (CubeHom.faceL n)) γ))}
    {l : A.obj (CubicalSet.restrict (CubeHom.inst1 (n + 1))
      (CubicalSet.restrict (CubeHom.lift (CubeHom.faceL n)) γ))}
    {bR : A.obj (CubicalSet.restrict (CubeHom.inst0 (n + 1))
      (CubicalSet.restrict (CubeHom.lift (CubeHom.faceR n)) γ))}
    {r : A.obj (CubicalSet.restrict (CubeHom.inst1 (n + 1))
      (CubicalSet.restrict (CubeHom.lift (CubeHom.faceR n)) γ))}
    {bU : A.obj (CubicalSet.restrict (CubeHom.inst0 (n + 1))
      (CubicalSet.restrict (CubeHom.lift (CubeHom.faceU n)) γ))}
    {u : A.obj (CubicalSet.restrict (CubeHom.inst1 (n + 1))
      (CubicalSet.restrict (CubeHom.lift (CubeHom.faceU n)) γ))}
    {bD : A.obj (CubicalSet.restrict (CubeHom.inst0 (n + 1))
      (CubicalSet.restrict (CubeHom.lift (CubeHom.faceD n)) γ))}
    {d : A.obj (CubicalSet.restrict (CubeHom.inst1 (n + 1))
      (CubicalSet.restrict (CubeHom.lift (CubeHom.faceD n)) γ))}
    (pl : PathP A (CubicalSet.restrict (CubeHom.lift (CubeHom.faceL n)) γ) bL l)
    (pr : PathP A (CubicalSet.restrict (CubeHom.lift (CubeHom.faceR n)) γ) bR r)
    (pu : PathP A (CubicalSet.restrict (CubeHom.lift (CubeHom.faceU n)) γ) bU u)
    (pd : PathP A (CubicalSet.restrict (CubeHom.lift (CubeHom.faceD n)) γ) bD d)
    (hbL : A.subst (CubeHom.faceL n) base ≍ bL)
    (hbR : A.subst (CubeHom.faceR n) base ≍ bR)
    (hbU : A.subst (CubeHom.faceU n) base ≍ bU)
    (hbD : A.subst (CubeHom.faceD n) base ≍ bD)
    (hLU : A.subst (CubeHom.lift (CubeHom.inst0 n)) pl.val ≍
      A.subst (CubeHom.lift (CubeHom.inst0 n)) pu.val)
    (hRU : A.subst (CubeHom.lift (CubeHom.inst0 n)) pr.val ≍
      A.subst (CubeHom.lift (CubeHom.inst1 n)) pu.val)
    (hLD : A.subst (CubeHom.lift (CubeHom.inst1 n)) pl.val ≍
      A.subst (CubeHom.lift (CubeHom.inst0 n)) pd.val)
    (hRD : A.subst (CubeHom.lift (CubeHom.inst1 n)) pr.val ≍
      A.subst (CubeHom.lift (CubeHom.inst1 n)) pd.val)
    {m : ℕ} (σ : CubeCat.mk m ⟶ CubeCat.mk (n + 2))
    (h : CubeHom.eval σ (CubeHom.sqBoundary n) = ⊤) :
    A.subst σ base ≍
      (compSquareTube A pl pr pu pd hLU hRU hLD hRD).app σ ⊥ h := by
  have hstep : ∀ (f : CubeCat.mk (n + 1) ⟶ CubeCat.mk (n + 2))
      (σ' : CubeCat.mk m ⟶ CubeCat.mk (n + 1)) (hσ : σ' ≫ f = σ)
      {b : A.obj (CubicalSet.restrict (CubeHom.inst0 (n + 1))
        (CubicalSet.restrict (CubeHom.lift f) γ))}
      {e : A.obj (CubicalSet.restrict (CubeHom.inst1 (n + 1))
        (CubicalSet.restrict (CubeHom.lift f) γ))}
      (p : PathP A (CubicalSet.restrict (CubeHom.lift f) γ) b e)
      (hb : A.subst f base ≍ b),
      A.subst σ base ≍ A.subst (CubeHom.snoc σ' ⊥) p.val := by
    intro f σ' hσ b e p hb
    refine HEq.symm (HEq.trans (A.subst_heq (snoc_bot_eq_comp_inst0 σ') rfl HEq.rfl) ?_)
    refine HEq.trans (A.subst_comp σ' (CubeHom.inst0 (n + 1)) p.val) ?_
    rw [p.at0]
    refine HEq.trans (A.subst_heq rfl (by
      rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, lift_face_comp_inst0])
      hb.symm) ?_
    refine HEq.trans (A.subst_comp σ' f base).symm ?_
    exact A.subst_heq hσ rfl HEq.rfl
  unfold compSquareTube
  by_cases hLR : CubeHom.eval σ
      ((FreeDeMorgan.var (Fin.last n).castSucc)ᶜ ⊔ FreeDeMorgan.var (Fin.last n).castSucc) = ⊤
  · rw [PartialHetTube.or_left _ _ _ _ _ h hLR]
    unfold compSquareTubeLR
    by_cases hL : CubeHom.eval σ (FreeDeMorgan.var (Fin.last n).castSucc)ᶜ = ⊤
    · rw [PartialHetTube.or_left _ _ _ _ _ hLR hL]
      have hi : σ.toFun (Fin.last n).castSucc = ⊥ := by
        rwa [CubeHom.eval_compl, CubeHom.eval_var, DeMorganAlgebra.compl_eq_top_iff] at hL
      refine HEq.trans (hstep (CubeHom.faceL n) _ (by
        rw [CubeHom.snoc_comp_faceL, ← hi, ← CubeHom.eq_snoc2_weaken2 σ]) pl hbL)
        (A.castObj_heq _ _).symm
    · have hR : CubeHom.eval σ (FreeDeMorgan.var (Fin.last n).castSucc) = ⊤ :=
        ((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left hL
      rw [PartialHetTube.or_right _ _ _ _ _ hLR hR]
      have hi : σ.toFun (Fin.last n).castSucc = ⊤ := by rwa [CubeHom.eval_var] at hR
      refine HEq.trans (hstep (CubeHom.faceR n) _ (by
        rw [CubeHom.snoc_comp_faceR, ← hi, ← CubeHom.eq_snoc2_weaken2 σ]) pr hbR)
        (A.castObj_heq _ _).symm
  · have hUD : CubeHom.eval σ
        ((FreeDeMorgan.var (Fin.last (n + 1)))ᶜ ⊔ FreeDeMorgan.var (Fin.last (n + 1))) = ⊤ :=
      ((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left hLR
    rw [PartialHetTube.or_right _ _ _ _ _ h hUD]
    unfold compSquareTubeUD
    by_cases hU : CubeHom.eval σ (FreeDeMorgan.var (Fin.last (n + 1)))ᶜ = ⊤
    · rw [PartialHetTube.or_left _ _ _ _ _ hUD hU]
      have hj : σ.toFun (Fin.last (n + 1)) = ⊥ := by
        rwa [CubeHom.eval_compl, CubeHom.eval_var, DeMorganAlgebra.compl_eq_top_iff] at hU
      refine HEq.trans (hstep (CubeHom.faceU n) _ (by
        rw [CubeHom.snoc_comp_faceU, ← hj, ← CubeHom.eq_snoc2_weaken2 σ]) pu hbU)
        (A.castObj_heq _ _).symm
    · have hD : CubeHom.eval σ (FreeDeMorgan.var (Fin.last (n + 1))) = ⊤ :=
        ((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left hU
      rw [PartialHetTube.or_right _ _ _ _ _ hUD hD]
      have hj : σ.toFun (Fin.last (n + 1)) = ⊤ := by rwa [CubeHom.eval_var] at hD
      refine HEq.trans (hstep (CubeHom.faceD n) _ (by
        rw [CubeHom.snoc_comp_faceD, ← hj, ← CubeHom.eq_snoc2_weaken2 σ]) pd hbD)
        (A.castObj_heq _ _).symm

/-- Aligning all four boundaries of a bottom 2-cube `base : A.obj (restrict (inst0 (n + 2)) γ)`
along corner-compatible heterogeneous paths `pl, pr, pu, pd` over the lifted side faces of `γ`
via a single `A.comp`. -/
def compSquare {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {n : ℕ}
    {γ : Γ.obj (op ⟨n + 3⟩)} (base : A.obj (CubicalSet.restrict (CubeHom.inst0 (n + 2)) γ))
    {bL : A.obj (CubicalSet.restrict (CubeHom.inst0 (n + 1))
      (CubicalSet.restrict (CubeHom.lift (CubeHom.faceL n)) γ))}
    {l : A.obj (CubicalSet.restrict (CubeHom.inst1 (n + 1))
      (CubicalSet.restrict (CubeHom.lift (CubeHom.faceL n)) γ))}
    {bR : A.obj (CubicalSet.restrict (CubeHom.inst0 (n + 1))
      (CubicalSet.restrict (CubeHom.lift (CubeHom.faceR n)) γ))}
    {r : A.obj (CubicalSet.restrict (CubeHom.inst1 (n + 1))
      (CubicalSet.restrict (CubeHom.lift (CubeHom.faceR n)) γ))}
    {bU : A.obj (CubicalSet.restrict (CubeHom.inst0 (n + 1))
      (CubicalSet.restrict (CubeHom.lift (CubeHom.faceU n)) γ))}
    {u : A.obj (CubicalSet.restrict (CubeHom.inst1 (n + 1))
      (CubicalSet.restrict (CubeHom.lift (CubeHom.faceU n)) γ))}
    {bD : A.obj (CubicalSet.restrict (CubeHom.inst0 (n + 1))
      (CubicalSet.restrict (CubeHom.lift (CubeHom.faceD n)) γ))}
    {d : A.obj (CubicalSet.restrict (CubeHom.inst1 (n + 1))
      (CubicalSet.restrict (CubeHom.lift (CubeHom.faceD n)) γ))}
    (pl : PathP A.toDepPresheaf (CubicalSet.restrict (CubeHom.lift (CubeHom.faceL n)) γ) bL l)
    (pr : PathP A.toDepPresheaf (CubicalSet.restrict (CubeHom.lift (CubeHom.faceR n)) γ) bR r)
    (pu : PathP A.toDepPresheaf (CubicalSet.restrict (CubeHom.lift (CubeHom.faceU n)) γ) bU u)
    (pd : PathP A.toDepPresheaf (CubicalSet.restrict (CubeHom.lift (CubeHom.faceD n)) γ) bD d)
    (hbL : A.subst (CubeHom.faceL n) base ≍ bL)
    (hbR : A.subst (CubeHom.faceR n) base ≍ bR)
    (hbU : A.subst (CubeHom.faceU n) base ≍ bU)
    (hbD : A.subst (CubeHom.faceD n) base ≍ bD)
    (hLU : A.subst (CubeHom.lift (CubeHom.inst0 n)) pl.val ≍
      A.subst (CubeHom.lift (CubeHom.inst0 n)) pu.val)
    (hRU : A.subst (CubeHom.lift (CubeHom.inst0 n)) pr.val ≍
      A.subst (CubeHom.lift (CubeHom.inst1 n)) pu.val)
    (hLD : A.subst (CubeHom.lift (CubeHom.inst1 n)) pl.val ≍
      A.subst (CubeHom.lift (CubeHom.inst0 n)) pd.val)
    (hRD : A.subst (CubeHom.lift (CubeHom.inst1 n)) pr.val ≍
      A.subst (CubeHom.lift (CubeHom.inst1 n)) pd.val) :
    A.obj (CubicalSet.restrict (CubeHom.inst1 (n + 2)) γ) :=
  A.comp γ (CubeHom.sqBoundary n)
    (compSquareTube A.toDepPresheaf pl pr pu pd hLU hRU hLD hRD) base
    (compSquareTube_agree A.toDepPresheaf base pl pr pu pd hbL hbR hbU hbD hLU hRU hLD hRD)

private theorem subst_snoc_id_top_at1 {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ)
    {n : ℕ} {γ₁ : Γ.obj (op ⟨n + 2⟩)} {γ₂ : Γ.obj (op ⟨n + 1⟩)}
    {b : A.obj (CubicalSet.restrict (CubeHom.inst0 (n + 1)) γ₁)}
    {x : A.obj (CubicalSet.restrict (CubeHom.inst1 (n + 1)) γ₁)}
    (p : PathP A γ₁ b x)
    {σ : CubeCat.mk (n + 1) ⟶ CubeCat.mk n} {e : FreeDeMorgan (n + 1)}
    (hσ : σ = CubeHom.weaken n) (he : e = FreeDeMorgan.var (Fin.last n))
    (hγ : CubicalSet.restrict (CubeHom.snoc (CubeHom.snoc σ e) ⊤) γ₁ = γ₂) :
    A.castObj hγ (A.subst (CubeHom.snoc (CubeHom.snoc σ e) ⊤) p.val) ≍ x := by
  refine HEq.trans (A.castObj_heq _ _) ?_
  have hid : CubeHom.snoc σ e = 𝟙 (CubeCat.mk (n + 1)) := by
    rw [hσ, he]
    have h := CubeHom.eq_snoc_weaken (𝟙 (CubeCat.mk (n + 1)))
    rw [Category.id_comp, CubeHom.id_toFun] at h
    exact h.symm
  refine HEq.trans (A.subst_heq (by
    rw [hid, snoc_top_eq_comp_inst1, Category.id_comp]) rfl HEq.rfl) ?_
  exact heq_of_eq p.at1

/-- Left boundary of `compSquare` agrees with `l`. -/
theorem compSquare_atL {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {n : ℕ}
    {γ : Γ.obj (op ⟨n + 3⟩)} (base : A.obj (CubicalSet.restrict (CubeHom.inst0 (n + 2)) γ))
    {bL l bR r bU u bD d}
    (pl : PathP A.toDepPresheaf (CubicalSet.restrict (CubeHom.lift (CubeHom.faceL n)) γ) bL l)
    (pr : PathP A.toDepPresheaf (CubicalSet.restrict (CubeHom.lift (CubeHom.faceR n)) γ) bR r)
    (pu : PathP A.toDepPresheaf (CubicalSet.restrict (CubeHom.lift (CubeHom.faceU n)) γ) bU u)
    (pd : PathP A.toDepPresheaf (CubicalSet.restrict (CubeHom.lift (CubeHom.faceD n)) γ) bD d)
    (hbL hbR hbU hbD hLU hRU hLD hRD) :
    A.subst (CubeHom.faceL n)
        (A.compSquare base pl pr pu pd hbL hbR hbU hbD hLU hRU hLD hRD) ≍ l := by
  have hL : CubeHom.eval (CubeHom.faceL n) (FreeDeMorgan.var (Fin.last n).castSucc)ᶜ = ⊤ := by
    rw [CubeHom.eval_compl, CubeHom.faceL_eval_penult, DeMorganAlgebra.compl_bot]
  have hLR : CubeHom.eval (CubeHom.faceL n)
      ((FreeDeMorgan.var (Fin.last n).castSucc)ᶜ ⊔ FreeDeMorgan.var (Fin.last n).castSucc) = ⊤ := by
    rw [CubeHom.eval_sup, hL, top_sup_eq]
  have hB : CubeHom.eval (CubeHom.faceL n) (CubeHom.sqBoundary n) = ⊤ := by
    rw [CubeHom.eval_sqBoundary, hL, top_sup_eq, top_sup_eq]
  unfold compSquare
  refine HEq.trans (A.subst_comp_of_holds (CubeHom.faceL n) γ _
    (compSquareTube A.toDepPresheaf pl pr pu pd hLU hRU hLD hRD) base
    (compSquareTube_agree A.toDepPresheaf base pl pr pu pd hbL hbR hbU hbD hLU hRU hLD hRD) hB) ?_
  unfold compSquareTube
  rw [PartialHetTube.or_left _ _ _ _ _ hB hLR]
  unfold compSquareTubeLR
  rw [PartialHetTube.or_left _ _ _ _ _ hLR hL]
  exact subst_snoc_id_top_at1 A.toDepPresheaf pl (CubeHom.faceL_comp_weaken2 n)
    (by rw [← CubeHom.eval_var, CubeHom.faceL_eval_last]) _

/-- Right boundary of `compSquare` agrees with `r`. -/
theorem compSquare_atR {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {n : ℕ}
    {γ : Γ.obj (op ⟨n + 3⟩)} (base : A.obj (CubicalSet.restrict (CubeHom.inst0 (n + 2)) γ))
    {bL l bR r bU u bD d}
    (pl : PathP A.toDepPresheaf (CubicalSet.restrict (CubeHom.lift (CubeHom.faceL n)) γ) bL l)
    (pr : PathP A.toDepPresheaf (CubicalSet.restrict (CubeHom.lift (CubeHom.faceR n)) γ) bR r)
    (pu : PathP A.toDepPresheaf (CubicalSet.restrict (CubeHom.lift (CubeHom.faceU n)) γ) bU u)
    (pd : PathP A.toDepPresheaf (CubicalSet.restrict (CubeHom.lift (CubeHom.faceD n)) γ) bD d)
    (hbL hbR hbU hbD hLU hRU hLD hRD) :
    A.subst (CubeHom.faceR n)
        (A.compSquare base pl pr pu pd hbL hbR hbU hbD hLU hRU hLD hRD) ≍ r := by
  have hR : CubeHom.eval (CubeHom.faceR n) (FreeDeMorgan.var (Fin.last n).castSucc) = ⊤ :=
    CubeHom.faceR_eval_penult n
  have hLR : CubeHom.eval (CubeHom.faceR n)
      ((FreeDeMorgan.var (Fin.last n).castSucc)ᶜ ⊔ FreeDeMorgan.var (Fin.last n).castSucc) = ⊤ := by
    rw [CubeHom.eval_sup, hR, sup_top_eq]
  have hB : CubeHom.eval (CubeHom.faceR n) (CubeHom.sqBoundary n) = ⊤ := by
    rw [CubeHom.eval_sqBoundary, hR, sup_top_eq, top_sup_eq]
  unfold compSquare
  refine HEq.trans (A.subst_comp_of_holds (CubeHom.faceR n) γ _
    (compSquareTube A.toDepPresheaf pl pr pu pd hLU hRU hLD hRD) base
    (compSquareTube_agree A.toDepPresheaf base pl pr pu pd hbL hbR hbU hbD hLU hRU hLD hRD) hB) ?_
  unfold compSquareTube
  rw [PartialHetTube.or_left _ _ _ _ _ hB hLR]
  unfold compSquareTubeLR
  rw [PartialHetTube.or_right _ _ _ _ _ hLR hR]
  exact subst_snoc_id_top_at1 A.toDepPresheaf pr (CubeHom.faceR_comp_weaken2 n)
    (by rw [← CubeHom.eval_var, CubeHom.faceR_eval_last]) _

/-- Upper boundary of `compSquare` agrees with `u`. -/
theorem compSquare_atU {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {n : ℕ}
    {γ : Γ.obj (op ⟨n + 3⟩)} (base : A.obj (CubicalSet.restrict (CubeHom.inst0 (n + 2)) γ))
    {bL l bR r bU u bD d}
    (pl : PathP A.toDepPresheaf (CubicalSet.restrict (CubeHom.lift (CubeHom.faceL n)) γ) bL l)
    (pr : PathP A.toDepPresheaf (CubicalSet.restrict (CubeHom.lift (CubeHom.faceR n)) γ) bR r)
    (pu : PathP A.toDepPresheaf (CubicalSet.restrict (CubeHom.lift (CubeHom.faceU n)) γ) bU u)
    (pd : PathP A.toDepPresheaf (CubicalSet.restrict (CubeHom.lift (CubeHom.faceD n)) γ) bD d)
    (hbL hbR hbU hbD hLU hRU hLD hRD) :
    A.subst (CubeHom.faceU n)
        (A.compSquare base pl pr pu pd hbL hbR hbU hbD hLU hRU hLD hRD) ≍ u := by
  have hU : CubeHom.eval (CubeHom.faceU n) (FreeDeMorgan.var (Fin.last (n + 1)))ᶜ = ⊤ := by
    rw [CubeHom.eval_compl, CubeHom.faceU_eval_last, DeMorganAlgebra.compl_bot]
  have hUD : CubeHom.eval (CubeHom.faceU n)
      ((FreeDeMorgan.var (Fin.last (n + 1)))ᶜ ⊔ FreeDeMorgan.var (Fin.last (n + 1))) = ⊤ := by
    rw [CubeHom.eval_sup, hU, top_sup_eq]
  have hB : CubeHom.eval (CubeHom.faceU n) (CubeHom.sqBoundary n) = ⊤ := by
    rw [CubeHom.eval_sqBoundary, hU, top_sup_eq, sup_top_eq]
  unfold compSquare
  refine HEq.trans (A.subst_comp_of_holds (CubeHom.faceU n) γ _
    (compSquareTube A.toDepPresheaf pl pr pu pd hLU hRU hLD hRD) base
    (compSquareTube_agree A.toDepPresheaf base pl pr pu pd hbL hbR hbU hbD hLU hRU hLD hRD) hB) ?_
  unfold compSquareTube
  rw [PartialHetTube.or_right _ _ _ _ _ hB hUD]
  unfold compSquareTubeUD
  rw [PartialHetTube.or_left _ _ _ _ _ hUD hU]
  exact subst_snoc_id_top_at1 A.toDepPresheaf pu (CubeHom.faceU_comp_weaken2 n)
    (by rw [← CubeHom.eval_var, CubeHom.faceU_eval_penult]) _

/-- Lower boundary of `compSquare` agrees with `d`. -/
theorem compSquare_atD {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {n : ℕ}
    {γ : Γ.obj (op ⟨n + 3⟩)} (base : A.obj (CubicalSet.restrict (CubeHom.inst0 (n + 2)) γ))
    {bL l bR r bU u bD d}
    (pl : PathP A.toDepPresheaf (CubicalSet.restrict (CubeHom.lift (CubeHom.faceL n)) γ) bL l)
    (pr : PathP A.toDepPresheaf (CubicalSet.restrict (CubeHom.lift (CubeHom.faceR n)) γ) bR r)
    (pu : PathP A.toDepPresheaf (CubicalSet.restrict (CubeHom.lift (CubeHom.faceU n)) γ) bU u)
    (pd : PathP A.toDepPresheaf (CubicalSet.restrict (CubeHom.lift (CubeHom.faceD n)) γ) bD d)
    (hbL hbR hbU hbD hLU hRU hLD hRD) :
    A.subst (CubeHom.faceD n)
        (A.compSquare base pl pr pu pd hbL hbR hbU hbD hLU hRU hLD hRD) ≍ d := by
  have hD : CubeHom.eval (CubeHom.faceD n) (FreeDeMorgan.var (Fin.last (n + 1))) = ⊤ :=
    CubeHom.faceD_eval_last n
  have hUD : CubeHom.eval (CubeHom.faceD n)
      ((FreeDeMorgan.var (Fin.last (n + 1)))ᶜ ⊔ FreeDeMorgan.var (Fin.last (n + 1))) = ⊤ := by
    rw [CubeHom.eval_sup, hD, sup_top_eq]
  have hB : CubeHom.eval (CubeHom.faceD n) (CubeHom.sqBoundary n) = ⊤ := by
    rw [CubeHom.eval_sqBoundary, hD, sup_top_eq, sup_top_eq]
  unfold compSquare
  refine HEq.trans (A.subst_comp_of_holds (CubeHom.faceD n) γ _
    (compSquareTube A.toDepPresheaf pl pr pu pd hLU hRU hLD hRD) base
    (compSquareTube_agree A.toDepPresheaf base pl pr pu pd hbL hbR hbU hbD hLU hRU hLD hRD) hB) ?_
  unfold compSquareTube
  rw [PartialHetTube.or_right _ _ _ _ _ hB hUD]
  unfold compSquareTubeUD
  rw [PartialHetTube.or_right _ _ _ _ _ hUD hD]
  exact subst_snoc_id_top_at1 A.toDepPresheaf pd (CubeHom.faceD_comp_weaken2 n)
    (by rw [← CubeHom.eval_var, CubeHom.faceD_eval_penult]) _

/-- Naturality of `compSquare` under `CubeHom.lift2 τ`. -/
theorem subst_compSquare {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {m n : ℕ}
    (τ : CubeCat.mk m ⟶ CubeCat.mk n)
    {γ₁ : Γ.obj (op ⟨n + 3⟩)} {γ₂ : Γ.obj (op ⟨m + 3⟩)}
    (hγ : CubicalSet.restrict (CubeHom.lift (CubeHom.lift2 τ)) γ₁ = γ₂)
    {base₁ : A.obj (CubicalSet.restrict (CubeHom.inst0 (n + 2)) γ₁)}
    {base₂ : A.obj (CubicalSet.restrict (CubeHom.inst0 (m + 2)) γ₂)}
    (hbase : A.subst (CubeHom.lift2 τ) base₁ ≍ base₂)
    {bL₁ l₁ bR₁ r₁ bU₁ u₁ bD₁ d₁}
    (pl₁ : PathP A.toDepPresheaf (CubicalSet.restrict (CubeHom.lift (CubeHom.faceL n)) γ₁) bL₁ l₁)
    (pr₁ : PathP A.toDepPresheaf (CubicalSet.restrict (CubeHom.lift (CubeHom.faceR n)) γ₁) bR₁ r₁)
    (pu₁ : PathP A.toDepPresheaf (CubicalSet.restrict (CubeHom.lift (CubeHom.faceU n)) γ₁) bU₁ u₁)
    (pd₁ : PathP A.toDepPresheaf (CubicalSet.restrict (CubeHom.lift (CubeHom.faceD n)) γ₁) bD₁ d₁)
    {bL₂ l₂ bR₂ r₂ bU₂ u₂ bD₂ d₂}
    (pl₂ : PathP A.toDepPresheaf (CubicalSet.restrict (CubeHom.lift (CubeHom.faceL m)) γ₂) bL₂ l₂)
    (pr₂ : PathP A.toDepPresheaf (CubicalSet.restrict (CubeHom.lift (CubeHom.faceR m)) γ₂) bR₂ r₂)
    (pu₂ : PathP A.toDepPresheaf (CubicalSet.restrict (CubeHom.lift (CubeHom.faceU m)) γ₂) bU₂ u₂)
    (pd₂ : PathP A.toDepPresheaf (CubicalSet.restrict (CubeHom.lift (CubeHom.faceD m)) γ₂) bD₂ d₂)
    (hbL₁ hbR₁ hbU₁ hbD₁ hLU₁ hRU₁ hLD₁ hRD₁ hbL₂ hbR₂ hbU₂ hbD₂ hLU₂ hRU₂ hLD₂ hRD₂)
    (hpl : A.subst (CubeHom.lift (CubeHom.lift τ)) pl₁.val ≍ pl₂.val)
    (hpr : A.subst (CubeHom.lift (CubeHom.lift τ)) pr₁.val ≍ pr₂.val)
    (hpu : A.subst (CubeHom.lift (CubeHom.lift τ)) pu₁.val ≍ pu₂.val)
    (hpd : A.subst (CubeHom.lift (CubeHom.lift τ)) pd₁.val ≍ pd₂.val) :
    A.subst (CubeHom.lift2 τ)
        (A.compSquare base₁ pl₁ pr₁ pu₁ pd₁ hbL₁ hbR₁ hbU₁ hbD₁ hLU₁ hRU₁ hLD₁ hRD₁) ≍
      A.compSquare base₂ pl₂ pr₂ pu₂ pd₂ hbL₂ hbR₂ hbU₂ hbD₂ hLU₂ hRU₂ hLD₂ hRD₂ := by
  unfold compSquare
  refine HEq.trans (A.subst_comp_nat (CubeHom.lift2 τ) γ₁ _
    (compSquareTube A.toDepPresheaf pl₁ pr₁ pu₁ pd₁ hLU₁ hRU₁ hLD₁ hRD₁) base₁
    (compSquareTube_agree A.toDepPresheaf base₁ pl₁ pr₁ pu₁ pd₁ hbL₁ hbR₁ hbU₁ hbD₁
      hLU₁ hRU₁ hLD₁ hRD₁)) ?_
  refine A.comp_heq hγ (CubeHom.lift2_eval_sqBoundary τ) ?_
    (HEq.trans (A.toDepPresheaf.castObj_heq _ _) hbase) _
    (compSquareTube_agree A.toDepPresheaf base₂ pl₂ pr₂ pu₂ pd₂ hbL₂ hbR₂ hbU₂ hbD₂
      hLU₂ hRU₂ hLD₂ hRD₂)
  have hty : PartialHetTube A.toDepPresheaf
      (CubicalSet.restrict (CubeHom.lift (CubeHom.lift2 τ)) γ₁)
      (CubeHom.eval (CubeHom.lift2 τ) (CubeHom.sqBoundary n)) =
      PartialHetTube A.toDepPresheaf γ₂ (CubeHom.sqBoundary m) := by
    rw [hγ, CubeHom.lift2_eval_sqBoundary]
  apply heq_of_eqRec_eq hty
  apply PartialHetTube.ext
  funext k σ s h
  apply eq_of_heq
  have hrec : ∀ {δ₁ δ₂ : Γ.obj (op ⟨m + 3⟩)} {ψ₁ ψ₂ : FreeDeMorgan (m + 2)}
      (h1 : δ₁ = δ₂) (h2 : ψ₁ = ψ₂) (v : PartialHetTube A.toDepPresheaf δ₁ ψ₁)
      (hp : CubeHom.eval σ ψ₂ = ⊤),
      ((by rw [h1, h2] : PartialHetTube A.toDepPresheaf δ₁ ψ₁ =
        PartialHetTube A.toDepPresheaf δ₂ ψ₂) ▸ v).app σ s hp ≍ v.app σ s (by rwa [h2]) := by
    rintro _ _ _ _ rfl rfl _ _; exact HEq.rfl
  refine HEq.trans (hrec hγ (CubeHom.lift2_eval_sqBoundary τ) _ h) ?_
  refine HEq.trans (PartialHetTube.reindex_app_heq _ (CubeHom.lift2 τ) σ s _) ?_
  have hpen : (σ ≫ CubeHom.lift2 τ).toFun (Fin.last n).castSucc =
      σ.toFun (Fin.last m).castSucc := by
    rw [← CubeHom.eval_var, CubeHom.eval_comp, CubeHom.lift2_eval_penult, CubeHom.eval_var]
  have hlst : (σ ≫ CubeHom.lift2 τ).toFun (Fin.last (n + 1)) = σ.toFun (Fin.last (m + 1)) := by
    rw [← CubeHom.eval_var, CubeHom.eval_comp, CubeHom.lift2_eval_last, CubeHom.eval_var]
  have hev_step : ∀ {δ₁ : Γ.obj (op ⟨n + 2⟩)} {δ₂ : Γ.obj (op ⟨m + 2⟩)}
      (hd : CubicalSet.restrict (CubeHom.lift (CubeHom.lift τ)) δ₁ = δ₂)
      {x₁ y₁ x₂ y₂} (q₁ : PathP A.toDepPresheaf δ₁ x₁ y₁) (q₂ : PathP A.toDepPresheaf δ₂ x₂ y₂)
      (hq : A.subst (CubeHom.lift (CubeHom.lift τ)) q₁.val ≍ q₂.val)
      (coord : FreeDeMorgan k),
      A.subst (CubeHom.snoc (CubeHom.snoc ((σ ≫ CubeHom.lift2 τ) ≫ CubeHom.weaken2 n) coord) s)
          q₁.val ≍
        A.subst (CubeHom.snoc (CubeHom.snoc (σ ≫ CubeHom.weaken2 m) coord) s) q₂.val := by
    intro δ₁ δ₂ hd x₁ y₁ x₂ y₂ q₁ q₂ hq coord
    have hsn : CubeHom.snoc (CubeHom.snoc ((σ ≫ CubeHom.lift2 τ) ≫ CubeHom.weaken2 n) coord) s =
        CubeHom.snoc (CubeHom.snoc (σ ≫ CubeHom.weaken2 m) coord) s ≫
          CubeHom.lift (CubeHom.lift τ) := by
      rw [CubeHom.snoc_comp_lift, CubeHom.snoc_comp_lift, Category.assoc,
        CubeHom.lift2_comp_weaken2, ← Category.assoc]
    refine HEq.trans (A.subst_heq hsn rfl HEq.rfl) ?_
    refine HEq.trans (A.subst_comp _ (CubeHom.lift (CubeHom.lift τ)) q₁.val) ?_
    exact A.subst_heq rfl hd hq
  by_cases hLR : CubeHom.eval σ
      ((FreeDeMorgan.var (Fin.last m).castSucc)ᶜ ⊔ FreeDeMorgan.var (Fin.last m).castSucc) = ⊤
  · have hLR' : CubeHom.eval (σ ≫ CubeHom.lift2 τ)
        ((FreeDeMorgan.var (Fin.last n).castSucc)ᶜ ⊔
          FreeDeMorgan.var (Fin.last n).castSucc) = ⊤ := by
      rwa [CubeHom.eval_comp, CubeHom.eval_sup, CubeHom.eval_compl, CubeHom.lift2_eval_penult]
    rw [compSquareTube_left _ _ _ _ _ _ _ _ _ _ _ _ hLR',
      compSquareTube_left _ _ _ _ _ _ _ _ _ _ _ _ hLR]
    unfold compSquareTubeLR
    by_cases hL : CubeHom.eval σ (FreeDeMorgan.var (Fin.last m).castSucc)ᶜ = ⊤
    · have hL' : CubeHom.eval (σ ≫ CubeHom.lift2 τ)
          (FreeDeMorgan.var (Fin.last n).castSucc)ᶜ = ⊤ := by
        rwa [CubeHom.eval_comp, CubeHom.eval_compl, CubeHom.lift2_eval_penult]
      rw [PartialHetTube.or_left _ _ _ _ _ _ hL', PartialHetTube.or_left _ _ _ _ _ _ hL]
      refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
      refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
      rw [hlst]
      exact (hev_step (by
        rw [← CubicalSet.restrict_comp, ← CubeHom.lift_comp, ← CubeHom.faceL_comp_lift2,
          CubeHom.lift_comp, CubicalSet.restrict_comp, hγ]) pl₁ pl₂ hpl _).symm
    · have hR : CubeHom.eval σ (FreeDeMorgan.var (Fin.last m).castSucc) = ⊤ :=
        ((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left hL
      have hR' : CubeHom.eval (σ ≫ CubeHom.lift2 τ)
          (FreeDeMorgan.var (Fin.last n).castSucc) = ⊤ := by
        rwa [CubeHom.eval_comp, CubeHom.lift2_eval_penult]
      rw [PartialHetTube.or_right _ _ _ _ _ _ hR', PartialHetTube.or_right _ _ _ _ _ _ hR]
      refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
      refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
      rw [hlst]
      exact (hev_step (by
        rw [← CubicalSet.restrict_comp, ← CubeHom.lift_comp, ← CubeHom.faceR_comp_lift2,
          CubeHom.lift_comp, CubicalSet.restrict_comp, hγ]) pr₁ pr₂ hpr _).symm
  · have hUD : CubeHom.eval σ
        ((FreeDeMorgan.var (Fin.last (m + 1)))ᶜ ⊔ FreeDeMorgan.var (Fin.last (m + 1))) = ⊤ :=
      ((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left hLR
    have hUD' : CubeHom.eval (σ ≫ CubeHom.lift2 τ)
        ((FreeDeMorgan.var (Fin.last (n + 1)))ᶜ ⊔ FreeDeMorgan.var (Fin.last (n + 1))) = ⊤ := by
      rwa [CubeHom.eval_comp, CubeHom.eval_sup, CubeHom.eval_compl, CubeHom.lift2_eval_last]
    rw [compSquareTube_right _ _ _ _ _ _ _ _ _ _ _ _ hUD',
      compSquareTube_right _ _ _ _ _ _ _ _ _ _ _ _ hUD]
    unfold compSquareTubeUD
    by_cases hU : CubeHom.eval σ (FreeDeMorgan.var (Fin.last (m + 1)))ᶜ = ⊤
    · have hU' : CubeHom.eval (σ ≫ CubeHom.lift2 τ)
          (FreeDeMorgan.var (Fin.last (n + 1)))ᶜ = ⊤ := by
        rwa [CubeHom.eval_comp, CubeHom.eval_compl, CubeHom.lift2_eval_last]
      rw [PartialHetTube.or_left _ _ _ _ _ _ hU', PartialHetTube.or_left _ _ _ _ _ _ hU]
      refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
      refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
      rw [hpen]
      exact (hev_step (by
        rw [← CubicalSet.restrict_comp, ← CubeHom.lift_comp, ← CubeHom.faceU_comp_lift2,
          CubeHom.lift_comp, CubicalSet.restrict_comp, hγ]) pu₁ pu₂ hpu _).symm
    · have hD : CubeHom.eval σ (FreeDeMorgan.var (Fin.last (m + 1))) = ⊤ :=
        ((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left hU
      have hD' : CubeHom.eval (σ ≫ CubeHom.lift2 τ)
          (FreeDeMorgan.var (Fin.last (n + 1))) = ⊤ := by
        rwa [CubeHom.eval_comp, CubeHom.lift2_eval_last]
      rw [PartialHetTube.or_right _ _ _ _ _ _ hD', PartialHetTube.or_right _ _ _ _ _ _ hD]
      refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
      refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
      rw [hpen]
      exact (hev_step (by
        rw [← CubicalSet.restrict_comp, ← CubeHom.lift_comp, ← CubeHom.faceD_comp_lift2,
          CubeHom.lift_comp, CubicalSet.restrict_comp, hγ]) pd₁ pd₂ hpd _).symm

end KanType

end Papers.arxiv_2511_21209
