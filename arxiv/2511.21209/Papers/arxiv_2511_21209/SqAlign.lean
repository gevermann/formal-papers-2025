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
# Reusable 4-Sided Square Boundary Alignment (`hcompSquare`)

This module provides `KanType.hcompSquare`, a reusable homogeneous boundary-alignment combinator
that aligns all four sides (`faceL`, `faceR`, `faceU`, `faceD`) of a 2-cube `base : A.obj γ` along
corner-compatible paths via a single `A.hcomp`. It is used in Theorems 4.8 (`SqFill-Sigma`),
4.10 (`SqFill-Coproduct`), and 4.11 (`SqFill-Path`).

## Main definitions

* `Papers.arxiv_2511_21209.KanType.hcompSquare`: aligns all four boundaries of a 2-cube along
  corner-compatible paths in a single `hcomp`.

## Main results

* `Papers.arxiv_2511_21209.KanType.hcompSquare_atL`, `hcompSquare_atR`, `hcompSquare_atU`,
  `hcompSquare_atD`: exact boundary computation equations on all four faces.
* `Papers.arxiv_2511_21209.KanType.subst_hcompSquare`: naturality under `CubeHom.lift2 τ`.
-/

public section

namespace Papers.arxiv_2511_21209

open CategoryTheory Opposite

universe u v

namespace KanType

private def hcompSquareTubeLR {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ) {n : ℕ}
    {γ : Γ.obj (op ⟨n + 2⟩)} {base : A.obj γ}
    {l : A.obj (CubicalSet.restrict (CubeHom.faceL n) γ)}
    {r : A.obj (CubicalSet.restrict (CubeHom.faceR n) γ)}
    (pl : Path A (A.subst (CubeHom.faceL n) base) l)
    (pr : Path A (A.subst (CubeHom.faceR n) base) r) :
    PartialTube A γ
      ((FreeDeMorgan.var (Fin.last n).castSucc)ᶜ ⊔ FreeDeMorgan.var (Fin.last n).castSucc) :=
  PartialTube.or
    { app := fun σ s h ↦
        A.castObj (by
          rw [CubeHom.eval_compl, CubeHom.eval_var, DeMorganAlgebra.compl_eq_top_iff] at h
          rw [← CubicalSet.restrict_comp, CubeHom.snoc_comp_faceL, ← h,
            ← CubeHom.eq_snoc2_weaken2 σ])
          (pl.evalAt (CubeHom.snoc (σ ≫ CubeHom.weaken2 n) (σ.toFun (Fin.last (n + 1)))) s)
      natural := fun τ σ s _ ↦ by
        refine HEq.trans (A.subst_castObj_heq τ _ _) ?_
        refine HEq.trans (pl.subst_evalAt τ _ s) ?_
        refine HEq.symm (HEq.trans (A.castObj_heq _ _) ?_)
        refine HEq.trans (pl.evalAt_heq_subst _ _) ?_
        refine HEq.symm (HEq.trans (pl.evalAt_heq_subst _ _) ?_)
        exact A.subst_heq (by
          rw [CubeHom.comp_snoc, Category.assoc, CubeHom.comp_toFun]) rfl HEq.rfl }
    { app := fun σ s h ↦
        A.castObj (by
          rw [CubeHom.eval_var] at h
          rw [← CubicalSet.restrict_comp, CubeHom.snoc_comp_faceR, ← h,
            ← CubeHom.eq_snoc2_weaken2 σ])
          (pr.evalAt (CubeHom.snoc (σ ≫ CubeHom.weaken2 n) (σ.toFun (Fin.last (n + 1)))) s)
      natural := fun τ σ s _ ↦ by
        refine HEq.trans (A.subst_castObj_heq τ _ _) ?_
        refine HEq.trans (pr.subst_evalAt τ _ s) ?_
        refine HEq.symm (HEq.trans (A.castObj_heq _ _) ?_)
        refine HEq.trans (pr.evalAt_heq_subst _ _) ?_
        refine HEq.symm (HEq.trans (pr.evalAt_heq_subst _ _) ?_)
        exact A.subst_heq (by
          rw [CubeHom.comp_snoc, Category.assoc, CubeHom.comp_toFun]) rfl HEq.rfl }
    (fun σ _ h₁ h₂ ↦ by
      rw [CubeHom.eval_compl, CubeHom.eval_var, DeMorganAlgebra.compl_eq_top_iff] at h₁
      rw [CubeHom.eval_var] at h₂
      exact absurd (h₁.symm.trans h₂) (FreeDeMorgan.bot_ne_top _))

private def hcompSquareTubeUD {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ) {n : ℕ}
    {γ : Γ.obj (op ⟨n + 2⟩)} {base : A.obj γ}
    {u : A.obj (CubicalSet.restrict (CubeHom.faceU n) γ)}
    {d : A.obj (CubicalSet.restrict (CubeHom.faceD n) γ)}
    (pu : Path A (A.subst (CubeHom.faceU n) base) u)
    (pd : Path A (A.subst (CubeHom.faceD n) base) d) :
    PartialTube A γ
      ((FreeDeMorgan.var (Fin.last (n + 1)))ᶜ ⊔ FreeDeMorgan.var (Fin.last (n + 1))) :=
  PartialTube.or
    { app := fun σ s h ↦
        A.castObj (by
          rw [CubeHom.eval_compl, CubeHom.eval_var, DeMorganAlgebra.compl_eq_top_iff] at h
          rw [← CubicalSet.restrict_comp, CubeHom.snoc_comp_faceU, ← h,
            ← CubeHom.eq_snoc2_weaken2 σ])
          (pu.evalAt (CubeHom.snoc (σ ≫ CubeHom.weaken2 n) (σ.toFun (Fin.last n).castSucc)) s)
      natural := fun τ σ s _ ↦ by
        refine HEq.trans (A.subst_castObj_heq τ _ _) ?_
        refine HEq.trans (pu.subst_evalAt τ _ s) ?_
        refine HEq.symm (HEq.trans (A.castObj_heq _ _) ?_)
        refine HEq.trans (pu.evalAt_heq_subst _ _) ?_
        refine HEq.symm (HEq.trans (pu.evalAt_heq_subst _ _) ?_)
        exact A.subst_heq (by
          rw [CubeHom.comp_snoc, Category.assoc, CubeHom.comp_toFun]) rfl HEq.rfl }
    { app := fun σ s h ↦
        A.castObj (by
          rw [CubeHom.eval_var] at h
          rw [← CubicalSet.restrict_comp, CubeHom.snoc_comp_faceD, ← h,
            ← CubeHom.eq_snoc2_weaken2 σ])
          (pd.evalAt (CubeHom.snoc (σ ≫ CubeHom.weaken2 n) (σ.toFun (Fin.last n).castSucc)) s)
      natural := fun τ σ s _ ↦ by
        refine HEq.trans (A.subst_castObj_heq τ _ _) ?_
        refine HEq.trans (pd.subst_evalAt τ _ s) ?_
        refine HEq.symm (HEq.trans (A.castObj_heq _ _) ?_)
        refine HEq.trans (pd.evalAt_heq_subst _ _) ?_
        refine HEq.symm (HEq.trans (pd.evalAt_heq_subst _ _) ?_)
        exact A.subst_heq (by
          rw [CubeHom.comp_snoc, Category.assoc, CubeHom.comp_toFun]) rfl HEq.rfl }
    (fun σ _ h₁ h₂ ↦ by
      rw [CubeHom.eval_compl, CubeHom.eval_var, DeMorganAlgebra.compl_eq_top_iff] at h₁
      rw [CubeHom.eval_var] at h₂
      exact absurd (h₁.symm.trans h₂) (FreeDeMorgan.bot_ne_top _))

private theorem evalAt_corner_heq {Γ : CubicalSet.{u}} {A : DepPresheaf.{u, v} Γ} {m n : ℕ}
    {γ₁ γ₂ : Γ.obj (op ⟨n + 1⟩)} {x₁ y₁ : A.obj γ₁} {x₂ y₂ : A.obj γ₂}
    (p₁ : Path A x₁ y₁) (p₂ : Path A x₂ y₂)
    (e₁ e₂ : FreeDeMorgan n)
    (hγ : CubicalSet.restrict (CubeHom.weaken n) (CubicalSet.restrict (CubeHom.inst e₁) γ₁) =
      CubicalSet.restrict (CubeHom.weaken n) (CubicalSet.restrict (CubeHom.inst e₂) γ₂))
    (hc : A.subst (CubeHom.lift (CubeHom.inst e₁)) p₁.val ≍
      A.subst (CubeHom.lift (CubeHom.inst e₂)) p₂.val)
    (σ₀ : CubeCat.mk m ⟶ CubeCat.mk n) (s : FreeDeMorgan m) :
    p₁.evalAt (CubeHom.snoc σ₀ (CubeHom.eval σ₀ e₁)) s ≍
      p₂.evalAt (CubeHom.snoc σ₀ (CubeHom.eval σ₀ e₂)) s := by
  refine HEq.trans (p₁.evalAt_heq_subst _ s) ?_
  refine HEq.symm (HEq.trans (p₂.evalAt_heq_subst _ s) ?_)
  have h1 : CubeHom.snoc (CubeHom.snoc σ₀ (CubeHom.eval σ₀ e₁)) s =
      CubeHom.snoc σ₀ s ≫ CubeHom.lift (CubeHom.inst e₁) := by
    rw [CubeHom.snoc_comp_lift, CubeHom.comp_inst]
  have h2 : CubeHom.snoc (CubeHom.snoc σ₀ (CubeHom.eval σ₀ e₂)) s =
      CubeHom.snoc σ₀ s ≫ CubeHom.lift (CubeHom.inst e₂) := by
    rw [CubeHom.snoc_comp_lift, CubeHom.comp_inst]
  refine HEq.trans (A.subst_heq h2 rfl HEq.rfl) ?_
  refine HEq.trans (A.subst_comp (CubeHom.snoc σ₀ s) (CubeHom.lift (CubeHom.inst e₂)) p₂.val) ?_
  refine HEq.symm (HEq.trans (A.subst_heq h1 rfl HEq.rfl) ?_)
  refine HEq.trans (A.subst_comp (CubeHom.snoc σ₀ s) (CubeHom.lift (CubeHom.inst e₁)) p₁.val) ?_
  exact A.subst_heq rfl (by
    rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp, CubeHom.lift_comp_weaken,
      CubeHom.lift_comp_weaken, CubicalSet.restrict_comp, CubicalSet.restrict_comp, hγ]) hc

private def hcompSquareTube {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ) {n : ℕ}
    {γ : Γ.obj (op ⟨n + 2⟩)} {base : A.obj γ}
    {l : A.obj (CubicalSet.restrict (CubeHom.faceL n) γ)}
    {r : A.obj (CubicalSet.restrict (CubeHom.faceR n) γ)}
    {u : A.obj (CubicalSet.restrict (CubeHom.faceU n) γ)}
    {d : A.obj (CubicalSet.restrict (CubeHom.faceD n) γ)}
    (pl : Path A (A.subst (CubeHom.faceL n) base) l)
    (pr : Path A (A.subst (CubeHom.faceR n) base) r)
    (pu : Path A (A.subst (CubeHom.faceU n) base) u)
    (pd : Path A (A.subst (CubeHom.faceD n) base) d)
    (hLU : A.subst (CubeHom.lift (CubeHom.inst0 n)) pl.val ≍
      A.subst (CubeHom.lift (CubeHom.inst0 n)) pu.val)
    (hRU : A.subst (CubeHom.lift (CubeHom.inst0 n)) pr.val ≍
      A.subst (CubeHom.lift (CubeHom.inst1 n)) pu.val)
    (hLD : A.subst (CubeHom.lift (CubeHom.inst1 n)) pl.val ≍
      A.subst (CubeHom.lift (CubeHom.inst0 n)) pd.val)
    (hRD : A.subst (CubeHom.lift (CubeHom.inst1 n)) pr.val ≍
      A.subst (CubeHom.lift (CubeHom.inst1 n)) pd.val) :
    PartialTube A γ (CubeHom.sqBoundary n) :=
  PartialTube.or (hcompSquareTubeLR A pl pr) (hcompSquareTubeUD A pu pd) (fun σ s hLR hUD ↦ by
    unfold hcompSquareTubeLR hcompSquareTubeUD
    by_cases hL : CubeHom.eval σ (FreeDeMorgan.var (Fin.last n).castSucc)ᶜ = ⊤
    · rw [PartialTube.or_left _ _ _ _ _ hLR hL]
      have hi : σ.toFun (Fin.last n).castSucc = ⊥ := by
        rwa [CubeHom.eval_compl, CubeHom.eval_var, DeMorganAlgebra.compl_eq_top_iff] at hL
      by_cases hU : CubeHom.eval σ (FreeDeMorgan.var (Fin.last (n + 1)))ᶜ = ⊤
      · rw [PartialTube.or_left _ _ _ _ _ hUD hU]
        have hj : σ.toFun (Fin.last (n + 1)) = ⊥ := by
          rwa [CubeHom.eval_compl, CubeHom.eval_var, DeMorganAlgebra.compl_eq_top_iff] at hU
        apply eq_of_heq
        refine HEq.trans (A.castObj_heq _ _) ?_
        refine HEq.symm (HEq.trans (A.castObj_heq _ _) ?_)
        rw [hi, hj, ← CubeHom.eval_bot (σ ≫ CubeHom.weaken2 n)]
        exact (evalAt_corner_heq pl pu ⊥ ⊥ (by
          congr 1
          rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp,
            CubeHom.inst0_comp_faceL, CubeHom.inst0_comp_faceU]) hLU _ s).symm
      · have hD : CubeHom.eval σ (FreeDeMorgan.var (Fin.last (n + 1))) = ⊤ :=
          ((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left hU
        rw [PartialTube.or_right _ _ _ _ _ hUD hD]
        have hj : σ.toFun (Fin.last (n + 1)) = ⊤ := by rwa [CubeHom.eval_var] at hD
        apply eq_of_heq
        refine HEq.trans (A.castObj_heq _ _) ?_
        refine HEq.symm (HEq.trans (A.castObj_heq _ _) ?_)
        rw [hi, hj, ← CubeHom.eval_bot (σ ≫ CubeHom.weaken2 n),
          ← CubeHom.eval_top (σ ≫ CubeHom.weaken2 n)]
        exact (evalAt_corner_heq pl pd ⊤ ⊥ (by
          congr 1
          rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp,
            CubeHom.inst1_comp_faceL, CubeHom.inst0_comp_faceD]) hLD _ s).symm
    · have hR : CubeHom.eval σ (FreeDeMorgan.var (Fin.last n).castSucc) = ⊤ :=
        ((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left hL
      rw [PartialTube.or_right _ _ _ _ _ hLR hR]
      have hi : σ.toFun (Fin.last n).castSucc = ⊤ := by rwa [CubeHom.eval_var] at hR
      by_cases hU : CubeHom.eval σ (FreeDeMorgan.var (Fin.last (n + 1)))ᶜ = ⊤
      · rw [PartialTube.or_left _ _ _ _ _ hUD hU]
        have hj : σ.toFun (Fin.last (n + 1)) = ⊥ := by
          rwa [CubeHom.eval_compl, CubeHom.eval_var, DeMorganAlgebra.compl_eq_top_iff] at hU
        apply eq_of_heq
        refine HEq.trans (A.castObj_heq _ _) ?_
        refine HEq.symm (HEq.trans (A.castObj_heq _ _) ?_)
        rw [hi, hj, ← CubeHom.eval_bot (σ ≫ CubeHom.weaken2 n),
          ← CubeHom.eval_top (σ ≫ CubeHom.weaken2 n)]
        exact (evalAt_corner_heq pr pu ⊥ ⊤ (by
          congr 1
          rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp,
            CubeHom.inst0_comp_faceR, CubeHom.inst1_comp_faceU]) hRU _ s).symm
      · have hD : CubeHom.eval σ (FreeDeMorgan.var (Fin.last (n + 1))) = ⊤ :=
          ((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left hU
        rw [PartialTube.or_right _ _ _ _ _ hUD hD]
        have hj : σ.toFun (Fin.last (n + 1)) = ⊤ := by rwa [CubeHom.eval_var] at hD
        apply eq_of_heq
        refine HEq.trans (A.castObj_heq _ _) ?_
        refine HEq.symm (HEq.trans (A.castObj_heq _ _) ?_)
        rw [hi, hj, ← CubeHom.eval_top (σ ≫ CubeHom.weaken2 n)]
        exact (evalAt_corner_heq pr pd ⊤ ⊤ (by
          congr 1
          rw [← CubicalSet.restrict_comp, ← CubicalSet.restrict_comp,
            CubeHom.inst1_comp_faceR, CubeHom.inst1_comp_faceD]) hRD _ s).symm)

private theorem hcompSquareTube_left {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ) {n m : ℕ}
    {γ : Γ.obj (op ⟨n + 2⟩)} {base : A.obj γ}
    {l : A.obj (CubicalSet.restrict (CubeHom.faceL n) γ)}
    {r : A.obj (CubicalSet.restrict (CubeHom.faceR n) γ)}
    {u : A.obj (CubicalSet.restrict (CubeHom.faceU n) γ)}
    {d : A.obj (CubicalSet.restrict (CubeHom.faceD n) γ)}
    (pl : Path A (A.subst (CubeHom.faceL n) base) l)
    (pr : Path A (A.subst (CubeHom.faceR n) base) r)
    (pu : Path A (A.subst (CubeHom.faceU n) base) u)
    (pd : Path A (A.subst (CubeHom.faceD n) base) d)
    (hLU hRU hLD hRD) (σ : CubeCat.mk m ⟶ CubeCat.mk (n + 2)) (s : FreeDeMorgan m)
    (h : CubeHom.eval σ (CubeHom.sqBoundary n) = ⊤)
    (hLR : CubeHom.eval σ
      ((FreeDeMorgan.var (Fin.last n).castSucc)ᶜ ⊔ FreeDeMorgan.var (Fin.last n).castSucc) = ⊤) :
    (hcompSquareTube A pl pr pu pd hLU hRU hLD hRD).app σ s h =
      (hcompSquareTubeLR A pl pr).app σ s hLR :=
  PartialTube.or_left _ _ _ σ s h hLR

private theorem hcompSquareTube_right {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ) {n m : ℕ}
    {γ : Γ.obj (op ⟨n + 2⟩)} {base : A.obj γ}
    {l : A.obj (CubicalSet.restrict (CubeHom.faceL n) γ)}
    {r : A.obj (CubicalSet.restrict (CubeHom.faceR n) γ)}
    {u : A.obj (CubicalSet.restrict (CubeHom.faceU n) γ)}
    {d : A.obj (CubicalSet.restrict (CubeHom.faceD n) γ)}
    (pl : Path A (A.subst (CubeHom.faceL n) base) l)
    (pr : Path A (A.subst (CubeHom.faceR n) base) r)
    (pu : Path A (A.subst (CubeHom.faceU n) base) u)
    (pd : Path A (A.subst (CubeHom.faceD n) base) d)
    (hLU hRU hLD hRD) (σ : CubeCat.mk m ⟶ CubeCat.mk (n + 2)) (s : FreeDeMorgan m)
    (h : CubeHom.eval σ (CubeHom.sqBoundary n) = ⊤)
    (hUD : CubeHom.eval σ
      ((FreeDeMorgan.var (Fin.last (n + 1)))ᶜ ⊔ FreeDeMorgan.var (Fin.last (n + 1))) = ⊤) :
    (hcompSquareTube A pl pr pu pd hLU hRU hLD hRD).app σ s h =
      (hcompSquareTubeUD A pu pd).app σ s hUD :=
  PartialTube.or_right _ _ _ σ s h hUD

private theorem hcompSquareTube_agree {Γ : CubicalSet.{u}} (A : DepPresheaf.{u, v} Γ) {n : ℕ}
    {γ : Γ.obj (op ⟨n + 2⟩)} {base : A.obj γ}
    {l : A.obj (CubicalSet.restrict (CubeHom.faceL n) γ)}
    {r : A.obj (CubicalSet.restrict (CubeHom.faceR n) γ)}
    {u : A.obj (CubicalSet.restrict (CubeHom.faceU n) γ)}
    {d : A.obj (CubicalSet.restrict (CubeHom.faceD n) γ)}
    (pl : Path A (A.subst (CubeHom.faceL n) base) l)
    (pr : Path A (A.subst (CubeHom.faceR n) base) r)
    (pu : Path A (A.subst (CubeHom.faceU n) base) u)
    (pd : Path A (A.subst (CubeHom.faceD n) base) d)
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
    A.subst σ base =
      (hcompSquareTube A pl pr pu pd hLU hRU hLD hRD).app σ ⊥ h := by
  unfold hcompSquareTube
  by_cases hLR : CubeHom.eval σ
      ((FreeDeMorgan.var (Fin.last n).castSucc)ᶜ ⊔ FreeDeMorgan.var (Fin.last n).castSucc) = ⊤
  · rw [PartialTube.or_left _ _ _ _ _ h hLR]
    unfold hcompSquareTubeLR
    by_cases hL : CubeHom.eval σ (FreeDeMorgan.var (Fin.last n).castSucc)ᶜ = ⊤
    · rw [PartialTube.or_left _ _ _ _ _ hLR hL]
      apply eq_of_heq
      refine HEq.symm (HEq.trans (A.castObj_heq _ _) ?_)
      rw [pl.evalAt_bot]
      refine HEq.trans (A.subst_comp _ (CubeHom.faceL n) base).symm ?_
      have hi : σ.toFun (Fin.last n).castSucc = ⊥ := by
        rwa [CubeHom.eval_compl, CubeHom.eval_var, DeMorganAlgebra.compl_eq_top_iff] at hL
      exact A.subst_heq (by
        rw [CubeHom.snoc_comp_faceL, ← hi, ← CubeHom.eq_snoc2_weaken2 σ]) rfl HEq.rfl
    · have hR : CubeHom.eval σ (FreeDeMorgan.var (Fin.last n).castSucc) = ⊤ :=
        ((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left hL
      rw [PartialTube.or_right _ _ _ _ _ hLR hR]
      apply eq_of_heq
      refine HEq.symm (HEq.trans (A.castObj_heq _ _) ?_)
      rw [pr.evalAt_bot]
      refine HEq.trans (A.subst_comp _ (CubeHom.faceR n) base).symm ?_
      have hi : σ.toFun (Fin.last n).castSucc = ⊤ := by rwa [CubeHom.eval_var] at hR
      exact A.subst_heq (by
        rw [CubeHom.snoc_comp_faceR, ← hi, ← CubeHom.eq_snoc2_weaken2 σ]) rfl HEq.rfl
  · have hUD : CubeHom.eval σ
        ((FreeDeMorgan.var (Fin.last (n + 1)))ᶜ ⊔ FreeDeMorgan.var (Fin.last (n + 1))) = ⊤ :=
      ((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left hLR
    rw [PartialTube.or_right _ _ _ _ _ h hUD]
    unfold hcompSquareTubeUD
    by_cases hU : CubeHom.eval σ (FreeDeMorgan.var (Fin.last (n + 1)))ᶜ = ⊤
    · rw [PartialTube.or_left _ _ _ _ _ hUD hU]
      apply eq_of_heq
      refine HEq.symm (HEq.trans (A.castObj_heq _ _) ?_)
      rw [pu.evalAt_bot]
      refine HEq.trans (A.subst_comp _ (CubeHom.faceU n) base).symm ?_
      have hj : σ.toFun (Fin.last (n + 1)) = ⊥ := by
        rwa [CubeHom.eval_compl, CubeHom.eval_var, DeMorganAlgebra.compl_eq_top_iff] at hU
      exact A.subst_heq (by
        rw [CubeHom.snoc_comp_faceU, ← hj, ← CubeHom.eq_snoc2_weaken2 σ]) rfl HEq.rfl
    · have hD : CubeHom.eval σ (FreeDeMorgan.var (Fin.last (n + 1))) = ⊤ :=
        ((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left hU
      rw [PartialTube.or_right _ _ _ _ _ hUD hD]
      apply eq_of_heq
      refine HEq.symm (HEq.trans (A.castObj_heq _ _) ?_)
      rw [pd.evalAt_bot]
      refine HEq.trans (A.subst_comp _ (CubeHom.faceD n) base).symm ?_
      have hj : σ.toFun (Fin.last (n + 1)) = ⊤ := by rwa [CubeHom.eval_var] at hD
      exact A.subst_heq (by
        rw [CubeHom.snoc_comp_faceD, ← hj, ← CubeHom.eq_snoc2_weaken2 σ]) rfl HEq.rfl

/-- Aligning all four boundaries of a 2-cube `base : A.obj γ` along corner-compatible paths
`pl, pr, pu, pd` via a single `A.hcomp`. -/
def hcompSquare {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {n : ℕ}
    {γ : Γ.obj (op ⟨n + 2⟩)} (base : A.obj γ)
    {l : A.obj (CubicalSet.restrict (CubeHom.faceL n) γ)}
    {r : A.obj (CubicalSet.restrict (CubeHom.faceR n) γ)}
    {u : A.obj (CubicalSet.restrict (CubeHom.faceU n) γ)}
    {d : A.obj (CubicalSet.restrict (CubeHom.faceD n) γ)}
    (pl : Path A.toDepPresheaf (A.subst (CubeHom.faceL n) base) l)
    (pr : Path A.toDepPresheaf (A.subst (CubeHom.faceR n) base) r)
    (pu : Path A.toDepPresheaf (A.subst (CubeHom.faceU n) base) u)
    (pd : Path A.toDepPresheaf (A.subst (CubeHom.faceD n) base) d)
    (hLU : A.subst (CubeHom.lift (CubeHom.inst0 n)) pl.val ≍
      A.subst (CubeHom.lift (CubeHom.inst0 n)) pu.val)
    (hRU : A.subst (CubeHom.lift (CubeHom.inst0 n)) pr.val ≍
      A.subst (CubeHom.lift (CubeHom.inst1 n)) pu.val)
    (hLD : A.subst (CubeHom.lift (CubeHom.inst1 n)) pl.val ≍
      A.subst (CubeHom.lift (CubeHom.inst0 n)) pd.val)
    (hRD : A.subst (CubeHom.lift (CubeHom.inst1 n)) pr.val ≍
      A.subst (CubeHom.lift (CubeHom.inst1 n)) pd.val) : A.obj γ :=
  A.hcomp γ (CubeHom.sqBoundary n)
    (hcompSquareTube A.toDepPresheaf pl pr pu pd hLU hRU hLD hRD) base
    (hcompSquareTube_agree A.toDepPresheaf pl pr pu pd hLU hRU hLD hRD)

/-- Left boundary of `hcompSquare` equals `l`. -/
theorem hcompSquare_atL {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {n : ℕ}
    {γ : Γ.obj (op ⟨n + 2⟩)} (base : A.obj γ)
    {l : A.obj (CubicalSet.restrict (CubeHom.faceL n) γ)}
    {r : A.obj (CubicalSet.restrict (CubeHom.faceR n) γ)}
    {u : A.obj (CubicalSet.restrict (CubeHom.faceU n) γ)}
    {d : A.obj (CubicalSet.restrict (CubeHom.faceD n) γ)}
    (pl : Path A.toDepPresheaf (A.subst (CubeHom.faceL n) base) l)
    (pr : Path A.toDepPresheaf (A.subst (CubeHom.faceR n) base) r)
    (pu : Path A.toDepPresheaf (A.subst (CubeHom.faceU n) base) u)
    (pd : Path A.toDepPresheaf (A.subst (CubeHom.faceD n) base) d)
    (hLU hRU hLD hRD) :
    A.subst (CubeHom.faceL n) (A.hcompSquare base pl pr pu pd hLU hRU hLD hRD) = l := by
  have hL : CubeHom.eval (CubeHom.faceL n) (FreeDeMorgan.var (Fin.last n).castSucc)ᶜ = ⊤ := by
    rw [CubeHom.eval_compl, CubeHom.faceL_eval_penult, DeMorganAlgebra.compl_bot]
  have hLR : CubeHom.eval (CubeHom.faceL n)
      ((FreeDeMorgan.var (Fin.last n).castSucc)ᶜ ⊔ FreeDeMorgan.var (Fin.last n).castSucc) = ⊤ := by
    rw [CubeHom.eval_sup, hL, top_sup_eq]
  have hB : CubeHom.eval (CubeHom.faceL n) (CubeHom.sqBoundary n) = ⊤ := by
    rw [CubeHom.eval_sqBoundary, hL, top_sup_eq, top_sup_eq]
  unfold hcompSquare
  rw [A.subst_hcomp_of_holds (CubeHom.faceL n) γ _
    (hcompSquareTube A.toDepPresheaf pl pr pu pd hLU hRU hLD hRD) base
    (hcompSquareTube_agree A.toDepPresheaf pl pr pu pd hLU hRU hLD hRD) hB]
  unfold hcompSquareTube
  rw [PartialTube.or_left _ _ _ _ _ hB hLR]
  unfold hcompSquareTubeLR
  rw [PartialTube.or_left _ _ _ _ _ hLR hL]
  apply eq_of_heq
  refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
  rw [pl.evalAt_top]
  have hid : CubeHom.snoc (CubeHom.faceL n ≫ CubeHom.weaken2 n)
      ((CubeHom.faceL n).toFun (Fin.last (n + 1))) = 𝟙 (CubeCat.mk (n + 1)) := by
    rw [CubeHom.faceL_comp_weaken2, ← CubeHom.eval_var, CubeHom.faceL_eval_last]
    have h := CubeHom.eq_snoc_weaken (𝟙 (CubeCat.mk (n + 1)))
    rw [Category.id_comp, CubeHom.id_toFun] at h
    exact h.symm
  exact HEq.trans (A.subst_heq hid rfl HEq.rfl) (A.subst_id l)

/-- Right boundary of `hcompSquare` equals `r`. -/
theorem hcompSquare_atR {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {n : ℕ}
    {γ : Γ.obj (op ⟨n + 2⟩)} (base : A.obj γ)
    {l : A.obj (CubicalSet.restrict (CubeHom.faceL n) γ)}
    {r : A.obj (CubicalSet.restrict (CubeHom.faceR n) γ)}
    {u : A.obj (CubicalSet.restrict (CubeHom.faceU n) γ)}
    {d : A.obj (CubicalSet.restrict (CubeHom.faceD n) γ)}
    (pl : Path A.toDepPresheaf (A.subst (CubeHom.faceL n) base) l)
    (pr : Path A.toDepPresheaf (A.subst (CubeHom.faceR n) base) r)
    (pu : Path A.toDepPresheaf (A.subst (CubeHom.faceU n) base) u)
    (pd : Path A.toDepPresheaf (A.subst (CubeHom.faceD n) base) d)
    (hLU hRU hLD hRD) :
    A.subst (CubeHom.faceR n) (A.hcompSquare base pl pr pu pd hLU hRU hLD hRD) = r := by
  have hR : CubeHom.eval (CubeHom.faceR n) (FreeDeMorgan.var (Fin.last n).castSucc) = ⊤ :=
    CubeHom.faceR_eval_penult n
  have hLR : CubeHom.eval (CubeHom.faceR n)
      ((FreeDeMorgan.var (Fin.last n).castSucc)ᶜ ⊔ FreeDeMorgan.var (Fin.last n).castSucc) = ⊤ := by
    rw [CubeHom.eval_sup, hR, sup_top_eq]
  have hB : CubeHom.eval (CubeHom.faceR n) (CubeHom.sqBoundary n) = ⊤ := by
    rw [CubeHom.eval_sqBoundary, hR, sup_top_eq, top_sup_eq]
  unfold hcompSquare
  rw [A.subst_hcomp_of_holds (CubeHom.faceR n) γ _
    (hcompSquareTube A.toDepPresheaf pl pr pu pd hLU hRU hLD hRD) base
    (hcompSquareTube_agree A.toDepPresheaf pl pr pu pd hLU hRU hLD hRD) hB]
  unfold hcompSquareTube
  rw [PartialTube.or_left _ _ _ _ _ hB hLR]
  unfold hcompSquareTubeLR
  rw [PartialTube.or_right _ _ _ _ _ hLR hR]
  apply eq_of_heq
  refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
  rw [pr.evalAt_top]
  have hid : CubeHom.snoc (CubeHom.faceR n ≫ CubeHom.weaken2 n)
      ((CubeHom.faceR n).toFun (Fin.last (n + 1))) = 𝟙 (CubeCat.mk (n + 1)) := by
    rw [CubeHom.faceR_comp_weaken2, ← CubeHom.eval_var, CubeHom.faceR_eval_last]
    have h := CubeHom.eq_snoc_weaken (𝟙 (CubeCat.mk (n + 1)))
    rw [Category.id_comp, CubeHom.id_toFun] at h
    exact h.symm
  exact HEq.trans (A.subst_heq hid rfl HEq.rfl) (A.subst_id r)

/-- Upper boundary of `hcompSquare` equals `u`. -/
theorem hcompSquare_atU {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {n : ℕ}
    {γ : Γ.obj (op ⟨n + 2⟩)} (base : A.obj γ)
    {l : A.obj (CubicalSet.restrict (CubeHom.faceL n) γ)}
    {r : A.obj (CubicalSet.restrict (CubeHom.faceR n) γ)}
    {u : A.obj (CubicalSet.restrict (CubeHom.faceU n) γ)}
    {d : A.obj (CubicalSet.restrict (CubeHom.faceD n) γ)}
    (pl : Path A.toDepPresheaf (A.subst (CubeHom.faceL n) base) l)
    (pr : Path A.toDepPresheaf (A.subst (CubeHom.faceR n) base) r)
    (pu : Path A.toDepPresheaf (A.subst (CubeHom.faceU n) base) u)
    (pd : Path A.toDepPresheaf (A.subst (CubeHom.faceD n) base) d)
    (hLU hRU hLD hRD) :
    A.subst (CubeHom.faceU n) (A.hcompSquare base pl pr pu pd hLU hRU hLD hRD) = u := by
  have hU : CubeHom.eval (CubeHom.faceU n) (FreeDeMorgan.var (Fin.last (n + 1)))ᶜ = ⊤ := by
    rw [CubeHom.eval_compl, CubeHom.faceU_eval_last, DeMorganAlgebra.compl_bot]
  have hUD : CubeHom.eval (CubeHom.faceU n)
      ((FreeDeMorgan.var (Fin.last (n + 1)))ᶜ ⊔ FreeDeMorgan.var (Fin.last (n + 1))) = ⊤ := by
    rw [CubeHom.eval_sup, hU, top_sup_eq]
  have hB : CubeHom.eval (CubeHom.faceU n) (CubeHom.sqBoundary n) = ⊤ := by
    rw [CubeHom.eval_sqBoundary, hU, top_sup_eq, sup_top_eq]
  unfold hcompSquare
  rw [A.subst_hcomp_of_holds (CubeHom.faceU n) γ _
    (hcompSquareTube A.toDepPresheaf pl pr pu pd hLU hRU hLD hRD) base
    (hcompSquareTube_agree A.toDepPresheaf pl pr pu pd hLU hRU hLD hRD) hB]
  unfold hcompSquareTube
  rw [PartialTube.or_right _ _ _ _ _ hB hUD]
  unfold hcompSquareTubeUD
  rw [PartialTube.or_left _ _ _ _ _ hUD hU]
  apply eq_of_heq
  refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
  rw [pu.evalAt_top]
  have hid : CubeHom.snoc (CubeHom.faceU n ≫ CubeHom.weaken2 n)
      ((CubeHom.faceU n).toFun (Fin.last n).castSucc) = 𝟙 (CubeCat.mk (n + 1)) := by
    rw [CubeHom.faceU_comp_weaken2, ← CubeHom.eval_var, CubeHom.faceU_eval_penult]
    have h := CubeHom.eq_snoc_weaken (𝟙 (CubeCat.mk (n + 1)))
    rw [Category.id_comp, CubeHom.id_toFun] at h
    exact h.symm
  exact HEq.trans (A.subst_heq hid rfl HEq.rfl) (A.subst_id u)

/-- Lower boundary of `hcompSquare` equals `d`. -/
theorem hcompSquare_atD {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {n : ℕ}
    {γ : Γ.obj (op ⟨n + 2⟩)} (base : A.obj γ)
    {l : A.obj (CubicalSet.restrict (CubeHom.faceL n) γ)}
    {r : A.obj (CubicalSet.restrict (CubeHom.faceR n) γ)}
    {u : A.obj (CubicalSet.restrict (CubeHom.faceU n) γ)}
    {d : A.obj (CubicalSet.restrict (CubeHom.faceD n) γ)}
    (pl : Path A.toDepPresheaf (A.subst (CubeHom.faceL n) base) l)
    (pr : Path A.toDepPresheaf (A.subst (CubeHom.faceR n) base) r)
    (pu : Path A.toDepPresheaf (A.subst (CubeHom.faceU n) base) u)
    (pd : Path A.toDepPresheaf (A.subst (CubeHom.faceD n) base) d)
    (hLU hRU hLD hRD) :
    A.subst (CubeHom.faceD n) (A.hcompSquare base pl pr pu pd hLU hRU hLD hRD) = d := by
  have hD : CubeHom.eval (CubeHom.faceD n) (FreeDeMorgan.var (Fin.last (n + 1))) = ⊤ :=
    CubeHom.faceD_eval_last n
  have hUD : CubeHom.eval (CubeHom.faceD n)
      ((FreeDeMorgan.var (Fin.last (n + 1)))ᶜ ⊔ FreeDeMorgan.var (Fin.last (n + 1))) = ⊤ := by
    rw [CubeHom.eval_sup, hD, sup_top_eq]
  have hB : CubeHom.eval (CubeHom.faceD n) (CubeHom.sqBoundary n) = ⊤ := by
    rw [CubeHom.eval_sqBoundary, hD, sup_top_eq, sup_top_eq]
  unfold hcompSquare
  rw [A.subst_hcomp_of_holds (CubeHom.faceD n) γ _
    (hcompSquareTube A.toDepPresheaf pl pr pu pd hLU hRU hLD hRD) base
    (hcompSquareTube_agree A.toDepPresheaf pl pr pu pd hLU hRU hLD hRD) hB]
  unfold hcompSquareTube
  rw [PartialTube.or_right _ _ _ _ _ hB hUD]
  unfold hcompSquareTubeUD
  rw [PartialTube.or_right _ _ _ _ _ hUD hD]
  apply eq_of_heq
  refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
  rw [pd.evalAt_top]
  have hid : CubeHom.snoc (CubeHom.faceD n ≫ CubeHom.weaken2 n)
      ((CubeHom.faceD n).toFun (Fin.last n).castSucc) = 𝟙 (CubeCat.mk (n + 1)) := by
    rw [CubeHom.faceD_comp_weaken2, ← CubeHom.eval_var, CubeHom.faceD_eval_penult]
    have h := CubeHom.eq_snoc_weaken (𝟙 (CubeCat.mk (n + 1)))
    rw [Category.id_comp, CubeHom.id_toFun] at h
    exact h.symm
  exact HEq.trans (A.subst_heq hid rfl HEq.rfl) (A.subst_id d)

/-- Naturality of `hcompSquare` under `CubeHom.lift2 τ`. -/
theorem subst_hcompSquare {Γ : CubicalSet.{u}} (A : KanType.{u, v} Γ) {m n : ℕ}
    (τ : CubeCat.mk m ⟶ CubeCat.mk n)
    {γ₁ : Γ.obj (op ⟨n + 2⟩)} {γ₂ : Γ.obj (op ⟨m + 2⟩)}
    (hγ : CubicalSet.restrict (CubeHom.lift2 τ) γ₁ = γ₂)
    {base₁ : A.obj γ₁} {base₂ : A.obj γ₂} (hbase : A.subst (CubeHom.lift2 τ) base₁ ≍ base₂)
    {l₁ : A.obj (CubicalSet.restrict (CubeHom.faceL n) γ₁)}
    {r₁ : A.obj (CubicalSet.restrict (CubeHom.faceR n) γ₁)}
    {u₁ : A.obj (CubicalSet.restrict (CubeHom.faceU n) γ₁)}
    {d₁ : A.obj (CubicalSet.restrict (CubeHom.faceD n) γ₁)}
    (pl₁ : Path A.toDepPresheaf (A.subst (CubeHom.faceL n) base₁) l₁)
    (pr₁ : Path A.toDepPresheaf (A.subst (CubeHom.faceR n) base₁) r₁)
    (pu₁ : Path A.toDepPresheaf (A.subst (CubeHom.faceU n) base₁) u₁)
    (pd₁ : Path A.toDepPresheaf (A.subst (CubeHom.faceD n) base₁) d₁)
    {l₂ : A.obj (CubicalSet.restrict (CubeHom.faceL m) γ₂)}
    {r₂ : A.obj (CubicalSet.restrict (CubeHom.faceR m) γ₂)}
    {u₂ : A.obj (CubicalSet.restrict (CubeHom.faceU m) γ₂)}
    {d₂ : A.obj (CubicalSet.restrict (CubeHom.faceD m) γ₂)}
    (pl₂ : Path A.toDepPresheaf (A.subst (CubeHom.faceL m) base₂) l₂)
    (pr₂ : Path A.toDepPresheaf (A.subst (CubeHom.faceR m) base₂) r₂)
    (pu₂ : Path A.toDepPresheaf (A.subst (CubeHom.faceU m) base₂) u₂)
    (pd₂ : Path A.toDepPresheaf (A.subst (CubeHom.faceD m) base₂) d₂)
    (hLU₁ hRU₁ hLD₁ hRD₁ hLU₂ hRU₂ hLD₂ hRD₂)
    (hpl : A.subst (CubeHom.lift (CubeHom.lift τ)) pl₁.val ≍ pl₂.val)
    (hpr : A.subst (CubeHom.lift (CubeHom.lift τ)) pr₁.val ≍ pr₂.val)
    (hpu : A.subst (CubeHom.lift (CubeHom.lift τ)) pu₁.val ≍ pu₂.val)
    (hpd : A.subst (CubeHom.lift (CubeHom.lift τ)) pd₁.val ≍ pd₂.val) :
    A.subst (CubeHom.lift2 τ) (A.hcompSquare base₁ pl₁ pr₁ pu₁ pd₁ hLU₁ hRU₁ hLD₁ hRD₁) ≍
      A.hcompSquare base₂ pl₂ pr₂ pu₂ pd₂ hLU₂ hRU₂ hLD₂ hRD₂ := by
  unfold hcompSquare
  rw [A.subst_hcomp (CubeHom.lift2 τ) γ₁ _
    (hcompSquareTube A.toDepPresheaf pl₁ pr₁ pu₁ pd₁ hLU₁ hRU₁ hLD₁ hRD₁) base₁
    (hcompSquareTube_agree A.toDepPresheaf pl₁ pr₁ pu₁ pd₁ hLU₁ hRU₁ hLD₁ hRD₁)]
  refine A.hcomp_heq hγ (CubeHom.lift2_eval_sqBoundary τ) ?_ hbase _ _
  have hty : PartialTube A.toDepPresheaf (CubicalSet.restrict (CubeHom.lift2 τ) γ₁)
      (CubeHom.eval (CubeHom.lift2 τ) (CubeHom.sqBoundary n)) =
      PartialTube A.toDepPresheaf γ₂ (CubeHom.sqBoundary m) := by
    rw [hγ, CubeHom.lift2_eval_sqBoundary]
  apply heq_of_eqRec_eq hty
  apply PartialTube.ext
  funext k σ s h
  apply eq_of_heq
  have hrec : ∀ {δ₁ δ₂ : Γ.obj (op ⟨m + 2⟩)} {ψ₁ ψ₂ : FreeDeMorgan (m + 2)}
      (h1 : δ₁ = δ₂) (h2 : ψ₁ = ψ₂) (v : PartialTube A.toDepPresheaf δ₁ ψ₁)
      (hp : CubeHom.eval σ ψ₂ = ⊤),
      ((by rw [h1, h2] : PartialTube A.toDepPresheaf δ₁ ψ₁ =
        PartialTube A.toDepPresheaf δ₂ ψ₂) ▸ v).app σ s hp ≍ v.app σ s (by rwa [h2]) := by
    rintro _ _ _ _ rfl rfl _ _; exact HEq.rfl
  refine HEq.trans (hrec hγ (CubeHom.lift2_eval_sqBoundary τ) _ h) ?_
  refine HEq.trans (PartialTube.reindex_app_heq _ (CubeHom.lift2 τ) σ s _) ?_
  have hpen : (σ ≫ CubeHom.lift2 τ).toFun (Fin.last n).castSucc =
      σ.toFun (Fin.last m).castSucc := by
    rw [← CubeHom.eval_var, CubeHom.eval_comp, CubeHom.lift2_eval_penult, CubeHom.eval_var]
  have hlst : (σ ≫ CubeHom.lift2 τ).toFun (Fin.last (n + 1)) = σ.toFun (Fin.last (m + 1)) := by
    rw [← CubeHom.eval_var, CubeHom.eval_comp, CubeHom.lift2_eval_last, CubeHom.eval_var]
  have hev_step : ∀ {δ₁ : Γ.obj (op ⟨n + 1⟩)} {δ₂ : Γ.obj (op ⟨m + 1⟩)}
      (hd : CubicalSet.restrict (CubeHom.lift τ) δ₁ = δ₂)
      {a₁ b₁ : A.obj δ₁} {a₂ b₂ : A.obj δ₂}
      (q₁ : Path A.toDepPresheaf a₁ b₁) (q₂ : Path A.toDepPresheaf a₂ b₂)
      (hq : A.subst (CubeHom.lift (CubeHom.lift τ)) q₁.val ≍ q₂.val)
      (coord : FreeDeMorgan k),
      q₁.evalAt (CubeHom.snoc ((σ ≫ CubeHom.lift2 τ) ≫ CubeHom.weaken2 n) coord) s ≍
        q₂.evalAt (CubeHom.snoc (σ ≫ CubeHom.weaken2 m) coord) s := by
    intro δ₁ δ₂ hd a₁ b₁ a₂ b₂ q₁ q₂ hq coord
    refine HEq.trans (q₁.evalAt_heq_subst _ s) ?_
    refine HEq.symm (HEq.trans (q₂.evalAt_heq_subst _ s) ?_)
    have hsn : CubeHom.snoc (CubeHom.snoc ((σ ≫ CubeHom.lift2 τ) ≫ CubeHom.weaken2 n) coord) s =
        CubeHom.snoc (CubeHom.snoc (σ ≫ CubeHom.weaken2 m) coord) s ≫
          CubeHom.lift (CubeHom.lift τ) := by
      rw [CubeHom.snoc_comp_lift, CubeHom.snoc_comp_lift, Category.assoc,
        CubeHom.lift2_comp_weaken2, ← Category.assoc]
    refine HEq.symm (HEq.trans (A.subst_heq hsn rfl HEq.rfl) ?_)
    refine HEq.trans (A.subst_comp _ (CubeHom.lift (CubeHom.lift τ)) q₁.val) ?_
    exact A.subst_heq rfl (by
      rw [← CubicalSet.restrict_comp, CubeHom.lift_comp_weaken, CubicalSet.restrict_comp, hd]) hq
  by_cases hLR : CubeHom.eval σ
      ((FreeDeMorgan.var (Fin.last m).castSucc)ᶜ ⊔ FreeDeMorgan.var (Fin.last m).castSucc) = ⊤
  · have hLR' : CubeHom.eval (σ ≫ CubeHom.lift2 τ)
        ((FreeDeMorgan.var (Fin.last n).castSucc)ᶜ ⊔
          FreeDeMorgan.var (Fin.last n).castSucc) = ⊤ := by
      rwa [CubeHom.eval_comp, CubeHom.eval_sup, CubeHom.eval_compl, CubeHom.lift2_eval_penult]
    rw [hcompSquareTube_left _ _ _ _ _ _ _ _ _ _ _ _ hLR',
      hcompSquareTube_left _ _ _ _ _ _ _ _ _ _ _ _ hLR]
    unfold hcompSquareTubeLR
    by_cases hL : CubeHom.eval σ (FreeDeMorgan.var (Fin.last m).castSucc)ᶜ = ⊤
    · have hL' : CubeHom.eval (σ ≫ CubeHom.lift2 τ)
          (FreeDeMorgan.var (Fin.last n).castSucc)ᶜ = ⊤ := by
        rwa [CubeHom.eval_comp, CubeHom.eval_compl, CubeHom.lift2_eval_penult]
      rw [PartialTube.or_left _ _ _ _ _ _ hL', PartialTube.or_left _ _ _ _ _ _ hL]
      refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
      refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
      rw [hlst]
      exact (hev_step (by
        rw [← CubicalSet.restrict_comp, ← CubeHom.faceL_comp_lift2, CubicalSet.restrict_comp, hγ])
        pl₁ pl₂ hpl _).symm
    · have hR : CubeHom.eval σ (FreeDeMorgan.var (Fin.last m).castSucc) = ⊤ :=
        ((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left hL
      have hR' : CubeHom.eval (σ ≫ CubeHom.lift2 τ)
          (FreeDeMorgan.var (Fin.last n).castSucc) = ⊤ := by
        rwa [CubeHom.eval_comp, CubeHom.lift2_eval_penult]
      rw [PartialTube.or_right _ _ _ _ _ _ hR', PartialTube.or_right _ _ _ _ _ _ hR]
      refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
      refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
      rw [hlst]
      exact (hev_step (by
        rw [← CubicalSet.restrict_comp, ← CubeHom.faceR_comp_lift2, CubicalSet.restrict_comp, hγ])
        pr₁ pr₂ hpr _).symm
  · have hUD : CubeHom.eval σ
        ((FreeDeMorgan.var (Fin.last (m + 1)))ᶜ ⊔ FreeDeMorgan.var (Fin.last (m + 1))) = ⊤ :=
      ((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left hLR
    have hUD' : CubeHom.eval (σ ≫ CubeHom.lift2 τ)
        ((FreeDeMorgan.var (Fin.last (n + 1)))ᶜ ⊔ FreeDeMorgan.var (Fin.last (n + 1))) = ⊤ := by
      rwa [CubeHom.eval_comp, CubeHom.eval_sup, CubeHom.eval_compl, CubeHom.lift2_eval_last]
    rw [hcompSquareTube_right _ _ _ _ _ _ _ _ _ _ _ _ hUD',
      hcompSquareTube_right _ _ _ _ _ _ _ _ _ _ _ _ hUD]
    unfold hcompSquareTubeUD
    by_cases hU : CubeHom.eval σ (FreeDeMorgan.var (Fin.last (m + 1)))ᶜ = ⊤
    · have hU' : CubeHom.eval (σ ≫ CubeHom.lift2 τ)
          (FreeDeMorgan.var (Fin.last (n + 1)))ᶜ = ⊤ := by
        rwa [CubeHom.eval_comp, CubeHom.eval_compl, CubeHom.lift2_eval_last]
      rw [PartialTube.or_left _ _ _ _ _ _ hU', PartialTube.or_left _ _ _ _ _ _ hU]
      refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
      refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
      rw [hpen]
      exact (hev_step (by
        rw [← CubicalSet.restrict_comp, ← CubeHom.faceU_comp_lift2, CubicalSet.restrict_comp, hγ])
        pu₁ pu₂ hpu _).symm
    · have hD : CubeHom.eval σ (FreeDeMorgan.var (Fin.last (m + 1))) = ⊤ :=
        ((FreeDeMorgan.sup_eq_top_iff _ _).mp (by rwa [← CubeHom.eval_sup])).resolve_left hU
      have hD' : CubeHom.eval (σ ≫ CubeHom.lift2 τ)
          (FreeDeMorgan.var (Fin.last (n + 1))) = ⊤ := by
        rwa [CubeHom.eval_comp, CubeHom.lift2_eval_last]
      rw [PartialTube.or_right _ _ _ _ _ _ hD', PartialTube.or_right _ _ _ _ _ _ hD]
      refine HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_
      refine HEq.symm (HEq.trans (A.toDepPresheaf.castObj_heq _ _) ?_)
      rw [hpen]
      exact (hev_step (by
        rw [← CubicalSet.restrict_comp, ← CubeHom.faceD_comp_lift2, CubicalSet.restrict_comp, hγ])
        pd₁ pd₂ hpd _).symm

end KanType

end Papers.arxiv_2511_21209
