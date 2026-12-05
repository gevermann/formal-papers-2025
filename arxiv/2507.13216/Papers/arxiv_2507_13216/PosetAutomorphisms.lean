module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Fauvet, Frédéric Menous, David
   Sauzin, "Explicit linearization of multi-dimensional germs and vector fields through Ecalle's
   tree expansions", arXiv:2507.13216, https://arxiv.org/abs/2507.13216v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13216.TreePosets

/-!
# Automorphisms of Arborescent $\mathcal{N}$-Posets and Rigidity

This module defines $\mathcal{N}$-decorated arborescent poset isomorphisms and automorphisms
`NTree.PosetIso`, `NTree.PosetAut`, `NForest.PosetIso`, and `NForest.PosetAut`, establishes
combinatorial rigidity (isomorphic decorated posets represent equal `NTree`/`NForest` values),
and proves the automorphism-count decomposition formula matching the combinatorial symmetry factor
$\mathrm{sym}(F)$ from Appendix A of Fauvet–Menous–Sauzin (`arXiv:2507.13216`).

## Main declarations

- `NTree.PosetIso`, `NTree.PosetAut`: label-preserving order isomorphisms and automorphisms of
  $\mathcal{N}$-trees, with `EquivLike`, `Group`, `DecidableEq`, and `Fintype`.
- `NForest.PosetIso`, `NForest.PosetAut`: label-preserving order isomorphisms and automorphisms of
  $\mathcal{N}$-forests, with `EquivLike`, `Group`, `DecidableEq`, and `Fintype`.
- `NTree.posetIsoEquiv`, `NTree.posetAutEquiv`, `NForest.posetIsoEquiv`, `NForest.posetAutEquiv`:
  recursive decompositions over roots and sorted tree components.
- `NTree.eq_of_posetIso`, `NForest.eq_of_posetIso`: rigidity of $\mathcal{N}$-decorated
  arborescent posets.
- `NForest.card_posetAut_eq_prod`, `NTree.card_posetAut_eq_children`,
  `NForest.card_posetAut_one`, `NForest.card_posetAut_bamboo`: exact automorphism counts.

## Source correspondence

Compiled source: `FMS_ArbolinMulti_2025_07_17.tex`.

- §3.2: `NTree.PosetIso`, `NForest.PosetIso`, `NTree.eq_of_posetIso`,
  `NForest.eq_of_posetIso`.
- Appendix A: `NForest.PosetAut`, `NForest.card_posetAut_eq_prod`,
  `NTree.card_posetAut_eq_children`, `NForest.card_posetAut_one`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2507_13216

namespace NTree

@[expose] public section

/-- Label-preserving order isomorphism between arborescent posets of `𝒩`-trees. -/
@[ext]
structure PosetIso {ν : ℕ} (T₁ T₂ : NTree ν) : Type where
  /-- Underlying order isomorphism on vertex sets. -/
  toOrderIso : Vertex T₁ ≃o Vertex T₂
  /-- Preservation of vertex decorations. -/
  label_eq : ∀ v : Vertex T₁, vertexLabel (toOrderIso v) = vertexLabel v

/-- Group of automorphisms of the `𝒩`-decorated arborescent poset `Vertex T`. -/
abbrev PosetAut {ν : ℕ} (T : NTree ν) : Type := PosetIso T T

instance instEquivLikePosetIso {ν : ℕ} (T₁ T₂ : NTree ν) :
    EquivLike (PosetIso T₁ T₂) (Vertex T₁) (Vertex T₂) where
  coe e := e.toOrderIso
  inv e := e.toOrderIso.symm
  left_inv e := e.toOrderIso.left_inv
  right_inv e := e.toOrderIso.right_inv
  coe_injective' _ _ h _ := PosetIso.ext (RelIso.coe_fn_injective h)

/-- Identity poset isomorphism on `Vertex T`. -/
def PosetIso.refl {ν : ℕ} (T : NTree ν) : PosetIso T T where
  toOrderIso := RelIso.refl _
  label_eq _ := rfl

/-- Inverse poset isomorphism. -/
def PosetIso.symm {ν : ℕ} {T₁ T₂ : NTree ν} (e : PosetIso T₁ T₂) : PosetIso T₂ T₁ where
  toOrderIso := e.toOrderIso.symm
  label_eq w := by simpa using (e.label_eq (e.toOrderIso.symm w)).symm

/-- Composition of poset isomorphisms. -/
def PosetIso.trans {ν : ℕ} {T₁ T₂ T₃ : NTree ν} (e₁ : PosetIso T₁ T₂) (e₂ : PosetIso T₂ T₃) :
    PosetIso T₁ T₃ where
  toOrderIso := e₁.toOrderIso.trans e₂.toOrderIso
  label_eq v := (e₂.label_eq (e₁.toOrderIso v)).trans (e₁.label_eq v)

end

public section

@[simp]
theorem posetIso_map_le_iff {ν : ℕ} {T₁ T₂ : NTree ν} (e : PosetIso T₁ T₂) {u v : Vertex T₁} :
    e u ≤ e v ↔ u ≤ v := e.toOrderIso.map_rel_iff

@[simp]
theorem posetIso_map_label {ν : ℕ} {T₁ T₂ : NTree ν} (e : PosetIso T₁ T₂) (v : Vertex T₁) :
    vertexLabel (e v) = vertexLabel v := e.label_eq v

@[simp]
theorem posetIso_refl_apply {ν : ℕ} (T : NTree ν) (v : Vertex T) : PosetIso.refl T v = v := rfl

theorem posetIso_symm_apply {ν : ℕ} {T₁ T₂ : NTree ν} (e : PosetIso T₁ T₂) (w : Vertex T₂) :
    e.symm w = e.toOrderIso.symm w := rfl

@[simp]
theorem posetIso_trans_apply {ν : ℕ} {T₁ T₂ T₃ : NTree ν} (e₁ : PosetIso T₁ T₂)
    (e₂ : PosetIso T₂ T₃) (v : Vertex T₁) : e₁.trans e₂ v = e₂ (e₁ v) := rfl

@[simp]
theorem posetIso_apply_symm_apply {ν : ℕ} {T₁ T₂ : NTree ν} (e : PosetIso T₁ T₂)
    (w : Vertex T₂) : e (e.symm w) = w := e.toOrderIso.apply_symm_apply w

@[simp]
theorem posetIso_symm_apply_apply {ν : ℕ} {T₁ T₂ : NTree ν} (e : PosetIso T₁ T₂)
    (v : Vertex T₁) : e.symm (e v) = v := e.toOrderIso.symm_apply_apply v

instance instGroupPosetAut {ν : ℕ} (T : NTree ν) : Group (PosetAut T) where
  one := PosetIso.refl T
  mul a b := b.trans a
  inv a := a.symm
  mul_assoc _ _ _ := PosetIso.ext (RelIso.ext fun _ ↦ rfl)
  one_mul _ := PosetIso.ext (RelIso.ext fun _ ↦ rfl)
  mul_one _ := PosetIso.ext (RelIso.ext fun _ ↦ rfl)
  inv_mul_cancel a := PosetIso.ext (RelIso.ext fun v ↦ posetIso_symm_apply_apply a v)

noncomputable instance instDecidableEqPosetIso {ν : ℕ} (T₁ T₂ : NTree ν) :
    DecidableEq (PosetIso T₁ T₂) :=
  fun e₁ e₂ ↦ decidable_of_iff (∀ v : Vertex T₁, e₁ v = e₂ v)
    ⟨fun h ↦ PosetIso.ext (RelIso.ext h), fun h _ ↦ h ▸ rfl⟩

theorem finite_posetIso {ν : ℕ} (T₁ T₂ : NTree ν) : Finite (PosetIso T₁ T₂) :=
  Finite.of_injective (fun e : PosetIso T₁ T₂ ↦ (e.toOrderIso : Vertex T₁ → Vertex T₂))
    fun _ _ h ↦ PosetIso.ext (RelIso.coe_fn_injective h)

noncomputable instance instFintypePosetIso {ν : ℕ} (T₁ T₂ : NTree ν) : Fintype (PosetIso T₁ T₂) :=
  @Fintype.ofFinite (PosetIso T₁ T₂) (finite_posetIso T₁ T₂)

theorem posetIso_rootVertex {ν : ℕ} {T₁ T₂ : NTree ν} (e : PosetIso T₁ T₂) :
    e T₁.rootVertex = T₂.rootVertex := by
  refine le_antisymm ?_ (rootVertex_le _)
  have h : e T₁.rootVertex ≤ e (e.symm T₂.rootVertex) :=
    (posetIso_map_le_iff e).mpr (rootVertex_le _)
  rwa [posetIso_apply_symm_apply] at h

theorem rootLabel_eq_of_posetIso {ν : ℕ} {T₁ T₂ : NTree ν} (e : PosetIso T₁ T₂) :
    T₁.rootLabel = T₂.rootLabel := by
  have h := e.label_eq T₁.rootVertex
  change vertexLabel (e T₁.rootVertex) = vertexLabel T₁.rootVertex at h
  rw [posetIso_rootVertex, vertexLabel_rootVertex, vertexLabel_rootVertex] at h
  exact h.symm

end

end NTree

namespace NForest

@[expose] public section

/-- Label-preserving order isomorphism between arborescent posets of `𝒩`-forests. -/
@[ext]
structure PosetIso {ν : ℕ} (F₁ F₂ : NForest ν) : Type where
  /-- Underlying order isomorphism on vertex sets. -/
  toOrderIso : Vertex F₁ ≃o Vertex F₂
  /-- Preservation of vertex decorations. -/
  label_eq : ∀ σ : Vertex F₁, vertexLabel (toOrderIso σ) = vertexLabel σ

/-- Group of automorphisms `Aut(F)` of the `𝒩`-decorated arborescent poset `Vertex F`. -/
abbrev PosetAut {ν : ℕ} (F : NForest ν) : Type := PosetIso F F

instance instEquivLikePosetIso {ν : ℕ} (F₁ F₂ : NForest ν) :
    EquivLike (PosetIso F₁ F₂) (Vertex F₁) (Vertex F₂) where
  coe e := e.toOrderIso
  inv e := e.toOrderIso.symm
  left_inv e := e.toOrderIso.left_inv
  right_inv e := e.toOrderIso.right_inv
  coe_injective' _ _ h _ := PosetIso.ext (RelIso.coe_fn_injective h)

/-- Identity poset isomorphism on `Vertex F`. -/
def PosetIso.refl {ν : ℕ} (F : NForest ν) : PosetIso F F where
  toOrderIso := RelIso.refl _
  label_eq _ := rfl

/-- Inverse poset isomorphism. -/
def PosetIso.symm {ν : ℕ} {F₁ F₂ : NForest ν} (e : PosetIso F₁ F₂) : PosetIso F₂ F₁ where
  toOrderIso := e.toOrderIso.symm
  label_eq τ := by simpa using (e.label_eq (e.toOrderIso.symm τ)).symm

/-- Composition of poset isomorphisms. -/
def PosetIso.trans {ν : ℕ} {F₁ F₂ F₃ : NForest ν} (e₁ : PosetIso F₁ F₂) (e₂ : PosetIso F₂ F₃) :
    PosetIso F₁ F₃ where
  toOrderIso := e₁.toOrderIso.trans e₂.toOrderIso
  label_eq σ := (e₂.label_eq (e₁.toOrderIso σ)).trans (e₁.label_eq σ)

end

public section

@[simp]
theorem posetIso_map_le_iff {ν : ℕ} {F₁ F₂ : NForest ν} (e : PosetIso F₁ F₂)
    {σ τ : Vertex F₁} : e σ ≤ e τ ↔ σ ≤ τ := e.toOrderIso.map_rel_iff

@[simp]
theorem posetIso_map_label {ν : ℕ} {F₁ F₂ : NForest ν} (e : PosetIso F₁ F₂) (σ : Vertex F₁) :
    vertexLabel (e σ) = vertexLabel σ := e.label_eq σ

@[simp]
theorem posetIso_refl_apply {ν : ℕ} (F : NForest ν) (σ : Vertex F) : PosetIso.refl F σ = σ := rfl

theorem posetIso_symm_apply {ν : ℕ} {F₁ F₂ : NForest ν} (e : PosetIso F₁ F₂) (τ : Vertex F₂) :
    e.symm τ = e.toOrderIso.symm τ := rfl

@[simp]
theorem posetIso_trans_apply {ν : ℕ} {F₁ F₂ F₃ : NForest ν} (e₁ : PosetIso F₁ F₂)
    (e₂ : PosetIso F₂ F₃) (σ : Vertex F₁) : e₁.trans e₂ σ = e₂ (e₁ σ) := rfl

@[simp]
theorem posetIso_apply_symm_apply {ν : ℕ} {F₁ F₂ : NForest ν} (e : PosetIso F₁ F₂)
    (τ : Vertex F₂) : e (e.symm τ) = τ := e.toOrderIso.apply_symm_apply τ

@[simp]
theorem posetIso_symm_apply_apply {ν : ℕ} {F₁ F₂ : NForest ν} (e : PosetIso F₁ F₂)
    (σ : Vertex F₁) : e.symm (e σ) = σ := e.toOrderIso.symm_apply_apply σ

instance instGroupPosetAut {ν : ℕ} (F : NForest ν) : Group (PosetAut F) where
  one := PosetIso.refl F
  mul a b := b.trans a
  inv a := a.symm
  mul_assoc _ _ _ := PosetIso.ext (RelIso.ext fun _ ↦ rfl)
  one_mul _ := PosetIso.ext (RelIso.ext fun _ ↦ rfl)
  mul_one _ := PosetIso.ext (RelIso.ext fun _ ↦ rfl)
  inv_mul_cancel a := PosetIso.ext (RelIso.ext fun σ ↦ posetIso_symm_apply_apply a σ)

noncomputable instance instDecidableEqPosetIso {ν : ℕ} (F₁ F₂ : NForest ν) :
    DecidableEq (PosetIso F₁ F₂) :=
  fun e₁ e₂ ↦ decidable_of_iff (∀ σ : Vertex F₁, e₁ σ = e₂ σ)
    ⟨fun h ↦ PosetIso.ext (RelIso.ext h), fun h _ ↦ h ▸ rfl⟩

theorem finite_posetIso {ν : ℕ} (F₁ F₂ : NForest ν) : Finite (PosetIso F₁ F₂) :=
  Finite.of_injective (fun e : PosetIso F₁ F₂ ↦ (e.toOrderIso : Vertex F₁ → Vertex F₂))
    fun _ _ h ↦ PosetIso.ext (RelIso.coe_fn_injective h)

noncomputable instance instFintypePosetIso {ν : ℕ} (F₁ F₂ : NForest ν) :
    Fintype (PosetIso F₁ F₂) := @Fintype.ofFinite (PosetIso F₁ F₂) (finite_posetIso F₁ F₂)

/-- Equivalence between `PosetAut F` and the subtype of label-preserving order automorphisms. -/
def posetAutEquivSubtype {ν : ℕ} (F : NForest ν) :
    PosetAut F ≃ { e : Vertex F ≃o Vertex F // ∀ σ, vertexLabel (e σ) = vertexLabel σ } where
  toFun a := ⟨a.toOrderIso, a.label_eq⟩
  invFun a := ⟨a.1, a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end

end NForest

namespace NTree

public section

private lemma subtreeAt?_eq_children_of_ne_nil {ν : ℕ} (T : NTree ν) {p : List ℕ}
    (hp : p ≠ []) : T.subtreeAt? p = T.children.subtreeAt? p := by
  cases p with
  | nil => exact absurd rfl hp
  | cons k q => rw [subtreeAt?_cons, NForest.subtreeAt?_cons]

private lemma option_get_congr_tree {α : Type*} {o₁ o₂ : Option α} (h : o₁ = o₂)
    (h₁ : o₁.isSome) (h₂ : o₂.isSome) : o₁.get h₁ = o₂.get h₂ := by
  subst h; rfl

/-- Order isomorphism between `NForest.Vertex T.children` and non-root vertices of `T`. -/
noncomputable def nonRootEquiv {ν : ℕ} (T : NTree ν) :
    NForest.Vertex T.children ≃o { v : Vertex T // v ≠ T.rootVertex } where
  toFun σ :=
    ⟨⟨σ.path, by
        rw [subtreeAt?_eq_children_of_ne_nil T (NForest.vertex_path_ne_nil σ)]
        exact σ.valid⟩,
      fun h ↦ NForest.vertex_path_ne_nil σ ((congrArg Vertex.path h).trans (path_rootVertex T))⟩
  invFun v :=
    ⟨v.1.path, by
      have hne : v.1.path ≠ [] := fun h ↦ v.2 (Vertex.ext (h.trans (path_rootVertex T).symm))
      rw [← subtreeAt?_eq_children_of_ne_nil T hne]
      exact v.1.valid⟩
  left_inv _ := rfl
  right_inv _ := by ext1; ext1; rfl
  map_rel_iff' {σ₁ σ₂} := by simp [Subtype.mk_le_mk, vertex_le_iff, NForest.vertex_le_iff]

theorem vertexLabel_nonRootEquiv {ν : ℕ} (T : NTree ν) (σ : NForest.Vertex T.children) :
    vertexLabel (nonRootEquiv T σ).1 = NForest.vertexLabel σ := by
  simp only [vertexLabel_def, vertexSubtree_def, NForest.vertexLabel_def, NForest.vertexSubtree_def]
  congr 1
  exact option_get_congr_tree
    (subtreeAt?_eq_children_of_ne_nil T (NForest.vertex_path_ne_nil σ)) _ _

private lemma ne_root_of_posetIso {ν : ℕ} {T₁ T₂ : NTree ν} (e : PosetIso T₁ T₂)
    {v : Vertex T₁} (hv : v ≠ T₁.rootVertex) : e v ≠ T₂.rootVertex := by
  intro h; apply hv; apply e.toOrderIso.injective
  change e v = e T₁.rootVertex; rw [h, posetIso_rootVertex]

private lemma ne_root_of_posetIso_symm {ν : ℕ} {T₁ T₂ : NTree ν} (e : PosetIso T₁ T₂)
    {w : Vertex T₂} (hw : w ≠ T₂.rootVertex) : e.symm w ≠ T₁.rootVertex := by
  intro h; apply hw
  have h1 : e (e.symm w) = e T₁.rootVertex := congrArg e h
  rwa [posetIso_apply_symm_apply, posetIso_rootVertex] at h1

/-- Equivalence decomposing `NTree.PosetIso T₁ T₂` into an isomorphism of child forests paired
with equality of root labels. -/
noncomputable def posetIsoEquiv {ν : ℕ} (T₁ T₂ : NTree ν) :
    PosetIso T₁ T₂ ≃
      { _f : NForest.PosetIso T₁.children T₂.children // T₁.rootLabel = T₂.rootLabel } where
  toFun e :=
    ⟨{ toOrderIso :=
         { toFun := fun σ ↦
             (nonRootEquiv T₂).symm
               ⟨e (nonRootEquiv T₁ σ).1, ne_root_of_posetIso e (nonRootEquiv T₁ σ).2⟩
           invFun := fun τ ↦
             (nonRootEquiv T₁).symm
               ⟨e.symm (nonRootEquiv T₂ τ).1, ne_root_of_posetIso_symm e (nonRootEquiv T₂ τ).2⟩
           left_inv := fun σ ↦ by
             apply (nonRootEquiv T₁).injective; apply Subtype.ext
             dsimp only [RelIso.apply_symm_apply]; exact posetIso_symm_apply_apply e _
           right_inv := fun τ ↦ by
             apply (nonRootEquiv T₂).injective; apply Subtype.ext
             dsimp only [RelIso.apply_symm_apply]; exact posetIso_apply_symm_apply e _
           map_rel_iff' := fun {σ₁ σ₂} ↦ by
             dsimp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk]
             rw [OrderIso.le_iff_le, Subtype.mk_le_mk, posetIso_map_le_iff, Subtype.coe_le_coe,
               OrderIso.le_iff_le] }
       label_eq := fun σ ↦ by
         dsimp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk]
         rw [← vertexLabel_nonRootEquiv]
         have hsub : (nonRootEquiv T₂ ((nonRootEquiv T₂).symm ⟨e (nonRootEquiv T₁ σ).1,
             ne_root_of_posetIso e (nonRootEquiv T₁ σ).2⟩)).1 = e (nonRootEquiv T₁ σ).1 := by
           simp
         rw [hsub, posetIso_map_label, vertexLabel_nonRootEquiv] },
      rootLabel_eq_of_posetIso e⟩
  invFun p :=
    { toOrderIso :=
        { toFun := fun v ↦
            if hv : v = T₁.rootVertex then T₂.rootVertex
            else (nonRootEquiv T₂ (p.1 ((nonRootEquiv T₁).symm ⟨v, hv⟩))).1
          invFun := fun w ↦
            if hw : w = T₂.rootVertex then T₁.rootVertex
            else (nonRootEquiv T₁ (p.1.symm ((nonRootEquiv T₂).symm ⟨w, hw⟩))).1
          left_inv := fun v ↦ by
            by_cases hv : v = T₁.rootVertex
            · subst hv; simp
            · have hne : (nonRootEquiv T₂ (p.1 ((nonRootEquiv T₁).symm ⟨v, hv⟩))).1 ≠
                  T₂.rootVertex := (nonRootEquiv T₂ _).2
              simp only [hv, dite_false, hne]
              rw [Subtype.coe_eta, (nonRootEquiv T₂).symm_apply_apply,
                NForest.posetIso_symm_apply_apply]
              exact congrArg Subtype.val ((nonRootEquiv T₁).apply_symm_apply ⟨v, hv⟩)
          right_inv := fun w ↦ by
            by_cases hw : w = T₂.rootVertex
            · subst hw; simp
            · have hne : (nonRootEquiv T₁ (p.1.symm ((nonRootEquiv T₂).symm ⟨w, hw⟩))).1 ≠
                  T₁.rootVertex := (nonRootEquiv T₁ _).2
              simp only [hw, dite_false, hne]
              rw [Subtype.coe_eta, (nonRootEquiv T₁).symm_apply_apply,
                NForest.posetIso_apply_symm_apply]
              exact congrArg Subtype.val ((nonRootEquiv T₂).apply_symm_apply ⟨w, hw⟩)
          map_rel_iff' := fun {u v} ↦ by
            dsimp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk]
            by_cases hu : u = T₁.rootVertex <;> by_cases hv : v = T₁.rootVertex
            · subst hu hv; simp
            · subst hu; simp only [dite_true, dite_false, hv]
              exact ⟨fun _ ↦ rootVertex_le _, fun _ ↦ rootVertex_le _⟩
            · subst hv
              have hu_le : ¬ u ≤ T₁.rootVertex := fun h ↦ hu (le_antisymm h (rootVertex_le u))
              have hne : (nonRootEquiv T₂ (p.1 ((nonRootEquiv T₁).symm ⟨u, hu⟩))).1 ≠
                  T₂.rootVertex := (nonRootEquiv T₂ _).2
              have hw_le : ¬ (nonRootEquiv T₂ (p.1 ((nonRootEquiv T₁).symm ⟨u, hu⟩))).1 ≤
                  T₂.rootVertex := fun h ↦ hne (le_antisymm h (rootVertex_le _))
              simp [hu, hw_le, hu_le]
            · simp only [dite_false, hu, hv]
              rw [Subtype.coe_le_coe, OrderIso.le_iff_le, NForest.posetIso_map_le_iff,
                OrderIso.le_iff_le, Subtype.mk_le_mk] }
      label_eq := fun v ↦ by
        by_cases hv : v = T₁.rootVertex
        · subst hv; simp [p.2]
        · simp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk, dite_false, hv]
          rw [vertexLabel_nonRootEquiv, NForest.posetIso_map_label, ← vertexLabel_nonRootEquiv]
          have hsub : (nonRootEquiv T₁ ((nonRootEquiv T₁).symm ⟨v, hv⟩)).1 = v := by simp
          rw [hsub] }
  left_inv e := by
    apply PosetIso.ext; apply RelIso.ext; intro v
    change (if hv : v = T₁.rootVertex then T₂.rootVertex else (nonRootEquiv T₂
      ((nonRootEquiv T₂).symm ⟨e (nonRootEquiv T₁ ((nonRootEquiv T₁).symm ⟨v, hv⟩)).1, _⟩)).1) =
      e v
    by_cases hv : v = T₁.rootVertex
    · subst hv; simp [posetIso_rootVertex]
    · simp [hv]
  right_inv p := by
    rcases p with ⟨f, hroot⟩
    apply Subtype.ext; apply NForest.PosetIso.ext; apply RelIso.ext; intro σ
    have hne : (nonRootEquiv T₁ σ).1 ≠ T₁.rootVertex := (nonRootEquiv T₁ σ).2
    change (nonRootEquiv T₂).symm ⟨(if h : (nonRootEquiv T₁ σ).1 = T₁.rootVertex then T₂.rootVertex
      else (nonRootEquiv T₂ (f ((nonRootEquiv T₁).symm ⟨(nonRootEquiv T₁ σ).1, h⟩))).1), _⟩ =
      f σ
    simp [hne]

/-- Equivalence between `NTree.PosetAut T` and `NForest.PosetAut T.children`. -/
noncomputable def posetAutEquiv {ν : ℕ} (T : NTree ν) :
    PosetAut T ≃ NForest.PosetAut T.children :=
  (posetIsoEquiv T T).trans
    { toFun := fun p ↦ p.1
      invFun := fun f ↦ ⟨f, rfl⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

end

end NTree

namespace NForest

public section

private lemma path_vertexEquiv_symm {ν : ℕ} (F : NForest ν) (i : Fin F.sortedTrees.length)
    (v : NTree.Vertex (F.sortedTrees[i])) :
    ((vertexEquiv F).symm ⟨i, v⟩).path = i.1 :: v.path := by
  let σ : Vertex F := ⟨i.1 :: v.path, (valid_cons_iff F i.1 v.path).mpr ⟨i.2, v.valid⟩⟩
  have hσ : vertexEquiv F σ = ⟨i, v⟩ := vertexEquiv_cons F i.1 v.path σ.valid
  rw [← hσ, (vertexEquiv F).symm_apply_apply σ]

/-- Monotone embedding of `NTree.Vertex (F.sortedTrees[i])` as the `i`-th component of `F`. -/
noncomputable def compVertex {ν : ℕ} (F : NForest ν) (i : Fin F.sortedTrees.length) :
    NTree.Vertex (F.sortedTrees[i]) →o Vertex F where
  toFun v := (vertexEquiv F).symm ⟨i, v⟩
  monotone' _ _ h := by
    rw [vertex_le_iff, path_vertexEquiv_symm, path_vertexEquiv_symm]
    exact List.cons_prefix_cons.mpr ⟨rfl, h⟩

theorem compVertex_def {ν : ℕ} (F : NForest ν) (i : Fin F.sortedTrees.length)
    (v : NTree.Vertex (F.sortedTrees[i])) :
    compVertex F i v = (vertexEquiv F).symm ⟨i, v⟩ := by rfl

theorem compVertex_path {ν : ℕ} (F : NForest ν) (i : Fin F.sortedTrees.length)
    (v : NTree.Vertex (F.sortedTrees[i])) :
    (compVertex F i v).path = i.1 :: v.path := path_vertexEquiv_symm F i v

theorem compVertex_rootVertex {ν : ℕ} (F : NForest ν) (i : Fin F.sortedTrees.length) :
    compVertex F i (NTree.rootVertex (F.sortedTrees[i])) = rootVertex F i := by
  apply Vertex.ext; rw [compVertex_path, path_rootVertex, NTree.path_rootVertex]

theorem compVertex_le_iff {ν : ℕ} (F : NForest ν) {i j : Fin F.sortedTrees.length}
    {u : NTree.Vertex (F.sortedTrees[i])} {v : NTree.Vertex (F.sortedTrees[j])} :
    compVertex F i u ≤ compVertex F j v ↔ i = j ∧ u.path <+: v.path := by
  rw [vertex_le_iff, compVertex_path, compVertex_path, List.cons_prefix_cons]
  exact and_congr Fin.ext_iff.symm Iff.rfl

theorem compVertex_le_compVertex_iff {ν : ℕ} (F : NForest ν) (i : Fin F.sortedTrees.length)
    {u v : NTree.Vertex (F.sortedTrees[i])} : compVertex F i u ≤ compVertex F i v ↔ u ≤ v := by
  rw [compVertex_le_iff, NTree.vertex_le_iff]; simp

theorem vertexLabel_compVertex {ν : ℕ} (F : NForest ν) (i : Fin F.sortedTrees.length)
    (v : NTree.Vertex (F.sortedTrees[i])) :
    vertexLabel (compVertex F i v) = NTree.vertexLabel v := by
  rw [vertexLabel_def, compVertex_def, vertexSubtree_vertexEquiv_symm, NTree.vertexLabel_def]

theorem compVertex_vertexEquiv {ν : ℕ} (F : NForest ν) (σ : Vertex F) :
    compVertex F (vertexEquiv F σ).1 (vertexEquiv F σ).2 = σ := by
  rw [compVertex_def, (vertexEquiv F).symm_apply_apply]

theorem vertexEquiv_compVertex {ν : ℕ} (F : NForest ν) (i : Fin F.sortedTrees.length)
    (v : NTree.Vertex (F.sortedTrees[i])) : vertexEquiv F (compVertex F i v) = ⟨i, v⟩ := by
  rw [compVertex_def, (vertexEquiv F).apply_symm_apply]

theorem posetIso_mem_roots_iff {ν : ℕ} {F₁ F₂ : NForest ν} (e : PosetIso F₁ F₂)
    {σ : Vertex F₁} : e σ ∈ F₂.roots ↔ σ ∈ F₁.roots := by
  rw [mem_roots_iff_isMin, mem_roots_iff_isMin]
  constructor
  · intro h τ hτ
    exact (posetIso_map_le_iff e).mp (h ((posetIso_map_le_iff e).mpr hτ))
  · intro h τ hτ
    have h1 : e.symm τ ≤ σ := by
      rw [← posetIso_map_le_iff e, posetIso_apply_symm_apply]; exact hτ
    have h2 : σ ≤ e.symm τ := h h1
    have h3 := (posetIso_map_le_iff e).mpr h2
    rwa [posetIso_apply_symm_apply] at h3

private noncomputable def castTreeVertex {ν : ℕ} {T₁ T₂ : NTree ν} (h : T₁ = T₂)
    (v : NTree.Vertex T₁) : NTree.Vertex T₂ := h ▸ v

private lemma castTreeVertex_rfl {ν : ℕ} {T : NTree ν} (h : T = T) (v : NTree.Vertex T) :
    castTreeVertex h v = v := rfl

private lemma compVertex_castTreeVertex {ν : ℕ} (F : NForest ν) {i j : Fin F.sortedTrees.length}
    (hij : i = j) (v : NTree.Vertex (F.sortedTrees[i])) :
    compVertex F j (castTreeVertex (congrArg (fun k ↦ F.sortedTrees[k]) hij) v) =
      compVertex F i v := by subst hij; rfl

private noncomputable def posetIsoRootIdx {ν : ℕ} {F₁ F₂ : NForest ν} (e : PosetIso F₁ F₂)
    (i : Fin F₁.sortedTrees.length) : Fin F₂.sortedTrees.length :=
  (vertexEquiv F₂ (e (rootVertex F₁ i))).1

private lemma posetIso_rootVertex_eq {ν : ℕ} {F₁ F₂ : NForest ν} (e : PosetIso F₁ F₂)
    (i : Fin F₁.sortedTrees.length) :
    e (rootVertex F₁ i) = rootVertex F₂ (posetIsoRootIdx e i) := by
  have hmem : e (rootVertex F₁ i) ∈ F₂.roots :=
    (posetIso_mem_roots_iff e).mpr (roots_eq_image_rootVertex F₁ ▸
      Finset.mem_image_of_mem _ (Finset.mem_univ i))
  rcases mem_roots_iff_exists_rootVertex.mp hmem with ⟨j, hj⟩
  have hj' : posetIsoRootIdx e i = j := by
    rw [posetIsoRootIdx, hj, ← compVertex_rootVertex, vertexEquiv_compVertex]
  rw [hj', hj]

private noncomputable def posetIsoRootEquiv {ν : ℕ} {F₁ F₂ : NForest ν} (e : PosetIso F₁ F₂) :
    Fin F₁.sortedTrees.length ≃ Fin F₂.sortedTrees.length where
  toFun := posetIsoRootIdx e
  invFun := posetIsoRootIdx e.symm
  left_inv i := by
    apply rootVertex_injective F₁
    rw [← posetIso_rootVertex_eq e.symm, ← posetIso_rootVertex_eq e]
    exact posetIso_symm_apply_apply e _
  right_inv j := by
    apply rootVertex_injective F₂
    rw [← posetIso_rootVertex_eq e, ← posetIso_rootVertex_eq e.symm]
    exact posetIso_apply_symm_apply e _

private lemma posetIsoRootEquiv_apply {ν : ℕ} {F₁ F₂ : NForest ν} (e : PosetIso F₁ F₂)
    (i : Fin F₁.sortedTrees.length) : posetIsoRootEquiv e i = posetIsoRootIdx e i := rfl

private lemma posetIsoRootEquiv_symm_apply {ν : ℕ} {F₁ F₂ : NForest ν} (e : PosetIso F₁ F₂)
    (j : Fin F₂.sortedTrees.length) : (posetIsoRootEquiv e).symm j = posetIsoRootEquiv e.symm j :=
  rfl

private lemma posetIso_compVertex_fst {ν : ℕ} {F₁ F₂ : NForest ν} (e : PosetIso F₁ F₂)
    (i : Fin F₁.sortedTrees.length) (v : NTree.Vertex (F₁.sortedTrees[i])) :
    (vertexEquiv F₂ (e (compVertex F₁ i v))).1 = posetIsoRootEquiv e i := by
  have hle : rootVertex F₁ i ≤ compVertex F₁ i v := by
    rw [← compVertex_rootVertex]; exact (compVertex F₁ i).monotone (NTree.rootVertex_le v)
  have hle' : rootVertex F₂ (posetIsoRootEquiv e i) ≤ e (compVertex F₁ i v) := by
    rw [posetIsoRootEquiv_apply, ← posetIso_rootVertex_eq e]
    exact (posetIso_map_le_iff e).mpr hle
  rw [← compVertex_vertexEquiv F₂ (e (compVertex F₁ i v)), ← compVertex_rootVertex,
    compVertex_le_iff] at hle'
  exact hle'.1.symm

private noncomputable def posetIsoCompMap {ν : ℕ} {F₁ F₂ : NForest ν} (e : PosetIso F₁ F₂)
    (i : Fin F₁.sortedTrees.length) (v : NTree.Vertex (F₁.sortedTrees[i])) :
    NTree.Vertex (F₂.sortedTrees[posetIsoRootEquiv e i]) :=
  castTreeVertex (congrArg (fun k ↦ F₂.sortedTrees[k]) (posetIso_compVertex_fst e i v))
    (vertexEquiv F₂ (e (compVertex F₁ i v))).2

private lemma compVertex_posetIsoCompMap {ν : ℕ} {F₁ F₂ : NForest ν} (e : PosetIso F₁ F₂)
    (i : Fin F₁.sortedTrees.length) (v : NTree.Vertex (F₁.sortedTrees[i])) :
    compVertex F₂ (posetIsoRootEquiv e i) (posetIsoCompMap e i v) = e (compVertex F₁ i v) := by
  rw [posetIsoCompMap, compVertex_castTreeVertex F₂ (posetIso_compVertex_fst e i v),
    compVertex_vertexEquiv]

private lemma posetIsoRootEquiv_symm_self {ν : ℕ} {F₁ F₂ : NForest ν} (e : PosetIso F₁ F₂)
    (i : Fin F₁.sortedTrees.length) : posetIsoRootEquiv e.symm (posetIsoRootEquiv e i) = i :=
  (posetIsoRootEquiv_symm_apply e (posetIsoRootEquiv e i)).symm.trans
    ((posetIsoRootEquiv e).left_inv i)

private noncomputable def posetIsoCompTreeIso {ν : ℕ} {F₁ F₂ : NForest ν} (e : PosetIso F₁ F₂)
    (i : Fin F₁.sortedTrees.length) :
    NTree.PosetIso (F₁.sortedTrees[i]) (F₂.sortedTrees[posetIsoRootEquiv e i]) where
  toOrderIso :=
    { toFun := posetIsoCompMap e i
      invFun := fun w ↦ castTreeVertex
        (congrArg (fun k ↦ F₁.sortedTrees[k]) (posetIsoRootEquiv_symm_self e i))
        (posetIsoCompMap e.symm (posetIsoRootEquiv e i) w)
      left_inv := fun v ↦ by
        have h : compVertex F₁ i (castTreeVertex (congrArg (fun k ↦ F₁.sortedTrees[k])
              (posetIsoRootEquiv_symm_self e i))
            (posetIsoCompMap e.symm (posetIsoRootEquiv e i) (posetIsoCompMap e i v))) =
            compVertex F₁ i v := by
          rw [compVertex_castTreeVertex F₁ (posetIsoRootEquiv_symm_self e i),
            compVertex_posetIsoCompMap, compVertex_posetIsoCompMap]
          exact posetIso_symm_apply_apply e _
        have h' := congrArg (vertexEquiv F₁) h
        rw [vertexEquiv_compVertex, vertexEquiv_compVertex] at h'
        exact eq_of_heq (Sigma.mk.inj h').2
      right_inv := fun w ↦ by
        have h : compVertex F₂ (posetIsoRootEquiv e i) (posetIsoCompMap e i (castTreeVertex
            (congrArg (fun k ↦ F₁.sortedTrees[k]) (posetIsoRootEquiv_symm_self e i))
            (posetIsoCompMap e.symm (posetIsoRootEquiv e i) w))) =
            compVertex F₂ (posetIsoRootEquiv e i) w := by
          rw [compVertex_posetIsoCompMap,
            compVertex_castTreeVertex F₁ (posetIsoRootEquiv_symm_self e i),
            compVertex_posetIsoCompMap]
          exact posetIso_apply_symm_apply e _
        have h' := congrArg (vertexEquiv F₂) h
        rw [vertexEquiv_compVertex, vertexEquiv_compVertex] at h'
        exact eq_of_heq (Sigma.mk.inj h').2
      map_rel_iff' := fun {u v} ↦ by
        dsimp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk]
        rw [← compVertex_le_compVertex_iff F₂ (posetIsoRootEquiv e i),
          compVertex_posetIsoCompMap, compVertex_posetIsoCompMap,
          posetIso_map_le_iff, compVertex_le_compVertex_iff] }
  label_eq := fun v ↦ by
    dsimp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk]
    rw [← vertexLabel_compVertex, compVertex_posetIsoCompMap, posetIso_map_label,
      vertexLabel_compVertex]

private noncomputable def posetIsoFunAux {ν : ℕ} (F₁ F₂ : NForest ν)
    (p : (π : Fin F₁.sortedTrees.length ≃ Fin F₂.sortedTrees.length) ×
      (∀ i, NTree.PosetIso (F₁.sortedTrees[i]) (F₂.sortedTrees[π i])))
    (q : (i : Fin F₁.sortedTrees.length) × NTree.Vertex (F₁.sortedTrees[i])) : Vertex F₂ :=
  compVertex F₂ (p.1 q.1) (p.2 q.1 q.2)

private noncomputable def posetIsoFun {ν : ℕ} (F₁ F₂ : NForest ν)
    (p : (π : Fin F₁.sortedTrees.length ≃ Fin F₂.sortedTrees.length) ×
      (∀ i, NTree.PosetIso (F₁.sortedTrees[i]) (F₂.sortedTrees[π i])))
    (σ : Vertex F₁) : Vertex F₂ := posetIsoFunAux F₁ F₂ p (vertexEquiv F₁ σ)

private noncomputable def posetIsoInvFunAux {ν : ℕ} (F₁ F₂ : NForest ν)
    (p : (π : Fin F₁.sortedTrees.length ≃ Fin F₂.sortedTrees.length) ×
      (∀ i, NTree.PosetIso (F₁.sortedTrees[i]) (F₂.sortedTrees[π i])))
    (q : (j : Fin F₂.sortedTrees.length) × NTree.Vertex (F₂.sortedTrees[j])) : Vertex F₁ :=
  compVertex F₁ (p.1.symm q.1) ((p.2 (p.1.symm q.1)).symm (castTreeVertex
    (congrArg (fun k ↦ F₂.sortedTrees[k]) (p.1.apply_symm_apply q.1).symm) q.2))

private noncomputable def posetIsoInvFun {ν : ℕ} (F₁ F₂ : NForest ν)
    (p : (π : Fin F₁.sortedTrees.length ≃ Fin F₂.sortedTrees.length) ×
      (∀ i, NTree.PosetIso (F₁.sortedTrees[i]) (F₂.sortedTrees[π i])))
    (τ : Vertex F₂) : Vertex F₁ := posetIsoInvFunAux F₁ F₂ p (vertexEquiv F₂ τ)

private lemma posetIsoFun_compVertex {ν : ℕ} (F₁ F₂ : NForest ν)
    (p : (π : Fin F₁.sortedTrees.length ≃ Fin F₂.sortedTrees.length) ×
      (∀ i, NTree.PosetIso (F₁.sortedTrees[i]) (F₂.sortedTrees[π i])))
    (i : Fin F₁.sortedTrees.length) (v : NTree.Vertex (F₁.sortedTrees[i])) :
    posetIsoFun F₁ F₂ p (compVertex F₁ i v) = compVertex F₂ (p.1 i) (p.2 i v) := by
  rw [posetIsoFun, vertexEquiv_compVertex]; rfl

private lemma posetIsoInvFun_compVertex {ν : ℕ} (F₁ F₂ : NForest ν)
    (p : (π : Fin F₁.sortedTrees.length ≃ Fin F₂.sortedTrees.length) ×
      (∀ i, NTree.PosetIso (F₁.sortedTrees[i]) (F₂.sortedTrees[π i])))
    (i : Fin F₁.sortedTrees.length) (w : NTree.Vertex (F₂.sortedTrees[p.1 i])) :
    posetIsoInvFun F₁ F₂ p (compVertex F₂ (p.1 i) w) = compVertex F₁ i ((p.2 i).symm w) := by
  rw [posetIsoInvFun, vertexEquiv_compVertex]
  have hsub : ∀ (i₁ i₂ : Fin F₁.sortedTrees.length) (h : i₁ = i₂) (hj : p.1 i₁ = p.1 i₂)
      (w' : NTree.Vertex (F₂.sortedTrees[p.1 i₂])),
      compVertex F₁ i₁ ((p.2 i₁).symm (castTreeVertex
        (congrArg (fun k ↦ F₂.sortedTrees[k]) hj.symm) w')) =
        compVertex F₁ i₂ ((p.2 i₂).symm w') := by
    intro i₁ i₂ h hj w'; subst h; rw [castTreeVertex_rfl]
  exact hsub _ _ (p.1.symm_apply_apply i) (p.1.apply_symm_apply (p.1 i)) w

private noncomputable def posetIsoOfRootAndComps {ν : ℕ} (F₁ F₂ : NForest ν)
    (p : (π : Fin F₁.sortedTrees.length ≃ Fin F₂.sortedTrees.length) ×
      (∀ i, NTree.PosetIso (F₁.sortedTrees[i]) (F₂.sortedTrees[π i]))) :
    PosetIso F₁ F₂ where
  toOrderIso :=
    { toFun := posetIsoFun F₁ F₂ p
      invFun := posetIsoInvFun F₁ F₂ p
      left_inv := fun σ ↦ by
        rw [← compVertex_vertexEquiv F₁ σ, posetIsoFun_compVertex, posetIsoInvFun_compVertex,
          NTree.posetIso_symm_apply_apply, compVertex_vertexEquiv]
      right_inv := fun τ ↦ by
        change posetIsoFun F₁ F₂ p (compVertex F₁ (p.1.symm (vertexEquiv F₂ τ).1)
          ((p.2 _).symm (castTreeVertex (congrArg (fun k ↦ F₂.sortedTrees[k])
            (p.1.apply_symm_apply (vertexEquiv F₂ τ).1).symm) (vertexEquiv F₂ τ).2))) = τ
        rw [posetIsoFun_compVertex, NTree.posetIso_apply_symm_apply,
          compVertex_castTreeVertex F₂ (p.1.apply_symm_apply (vertexEquiv F₂ τ).1).symm,
          compVertex_vertexEquiv]
      map_rel_iff' := fun {σ₁ σ₂} ↦ by
        dsimp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk]
        rw [← compVertex_vertexEquiv F₁ σ₁, ← compVertex_vertexEquiv F₁ σ₂,
          posetIsoFun_compVertex, posetIsoFun_compVertex, compVertex_le_iff, compVertex_le_iff]
        have hsub : ∀ (i₁ i₂ : Fin F₁.sortedTrees.length) (h : i₁ = i₂)
            (v₁ : NTree.Vertex (F₁.sortedTrees[i₁])) (v₂ : NTree.Vertex (F₁.sortedTrees[i₂])),
            ((p.2 i₁ v₁).path <+: (p.2 i₂ v₂).path ↔ v₁.path <+: v₂.path) := by
          intro i₁ i₂ h v₁ v₂; subst h
          rw [← NTree.vertex_le_iff, ← NTree.vertex_le_iff, NTree.posetIso_map_le_iff]
        exact ⟨fun ⟨hpi, hle⟩ ↦ let hi := p.1.injective hpi; ⟨hi, (hsub _ _ hi _ _).mp hle⟩,
          fun ⟨hi, hle⟩ ↦ ⟨congrArg p.1 hi, (hsub _ _ hi _ _).mpr hle⟩⟩ }
  label_eq := fun σ ↦ by
    dsimp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk, posetIsoFun, posetIsoFunAux]
    rw [vertexLabel_compVertex, NTree.posetIso_map_label, ← vertexLabel_compVertex,
      compVertex_vertexEquiv]

private lemma heq_forall_posetIso {ν : ℕ} {F₁ F₂ : NForest ν}
    {π₁ π₂ : Fin F₁.sortedTrees.length ≃ Fin F₂.sortedTrees.length} (hπ : π₁ = π₂)
    (f₁ : ∀ i, NTree.PosetIso (F₁.sortedTrees[i]) (F₂.sortedTrees[π₁ i]))
    (f₂ : ∀ i, NTree.PosetIso (F₁.sortedTrees[i]) (F₂.sortedTrees[π₂ i]))
    (hv : ∀ i (v : NTree.Vertex (F₁.sortedTrees[i])),
      compVertex F₂ (π₁ i) (f₁ i v) = compVertex F₂ (π₂ i) (f₂ i v)) : HEq f₁ f₂ := by
  subst hπ; rw [heq_iff_eq]; funext i
  apply NTree.PosetIso.ext; apply RelIso.ext; intro v
  have h := congrArg (vertexEquiv F₂) (hv i v)
  rw [vertexEquiv_compVertex, vertexEquiv_compVertex] at h
  exact eq_of_heq (Sigma.mk.inj h).2

/-- Equivalence decomposing `NForest.PosetIso F₁ F₂` into a root permutation `π` and a family
of tree isomorphisms `F₁.sortedTrees[i] ≃ F₂.sortedTrees[π i]`. -/
noncomputable def posetIsoEquiv {ν : ℕ} (F₁ F₂ : NForest ν) :
    PosetIso F₁ F₂ ≃
      (π : Fin F₁.sortedTrees.length ≃ Fin F₂.sortedTrees.length) ×
        (∀ i, NTree.PosetIso (F₁.sortedTrees[i]) (F₂.sortedTrees[π i])) where
  toFun e := ⟨posetIsoRootEquiv e, posetIsoCompTreeIso e⟩
  invFun := posetIsoOfRootAndComps F₁ F₂
  left_inv e := by
    apply PosetIso.ext; apply RelIso.ext; intro σ
    change posetIsoFun F₁ F₂ ⟨posetIsoRootEquiv e, posetIsoCompTreeIso e⟩ σ = e σ
    rw [posetIsoFun]
    change compVertex F₂ (posetIsoRootEquiv e (vertexEquiv F₁ σ).1)
      (posetIsoCompMap e (vertexEquiv F₁ σ).1 (vertexEquiv F₁ σ).2) = e σ
    rw [compVertex_posetIsoCompMap, compVertex_vertexEquiv]
  right_inv p := by
    rcases p with ⟨π, f⟩
    have hπ : posetIsoRootEquiv (posetIsoOfRootAndComps F₁ F₂ ⟨π, f⟩) = π := by
      apply Equiv.ext; intro i
      rw [posetIsoRootEquiv_apply, posetIsoRootIdx]
      change (vertexEquiv F₂ (posetIsoFun F₁ F₂ ⟨π, f⟩ (rootVertex F₁ i))).1 = π i
      rw [← compVertex_rootVertex, posetIsoFun_compVertex, vertexEquiv_compVertex]
    refine Sigma.ext hπ (heq_forall_posetIso hπ _ f fun i v ↦ ?_)
    change compVertex F₂ (posetIsoRootEquiv (posetIsoOfRootAndComps F₁ F₂ ⟨π, f⟩) i)
      (posetIsoCompMap (posetIsoOfRootAndComps F₁ F₂ ⟨π, f⟩) i v) = compVertex F₂ (π i) (f i v)
    rw [compVertex_posetIsoCompMap]
    exact posetIsoFun_compVertex F₁ F₂ ⟨π, f⟩ i v

end

end NForest

mutual
  theorem NForest.eq_of_posetIso {ν : ℕ} {F₁ F₂ : NForest ν}
      (h : Nonempty (NForest.PosetIso F₁ F₂)) : F₁ = F₂ := by
    rcases h with ⟨e⟩
    rcases NForest.posetIsoEquiv F₁ F₂ e with ⟨π, f⟩
    rw [← F₁.prod_singleton_sortedTrees, ← F₂.prod_singleton_sortedTrees]
    refine Fintype.prod_equiv π (fun i ↦ NForest.singleton (F₁.sortedTrees[i]))
      (fun j ↦ NForest.singleton (F₂.sortedTrees[j])) (fun i ↦ ?_)
    congr 1; exact NTree.eq_of_posetIso ⟨f i⟩
  termination_by 2 * F₁.size + 1
  decreasing_by
    have hmem : F₁.sortedTrees[i] ∈ F₁.trees := F₁.mem_sortedTrees_iff.mp (List.getElem_mem i.2)
    have := NForest.size_mem_le hmem; omega

  theorem NTree.eq_of_posetIso {ν : ℕ} {T₁ T₂ : NTree ν}
      (h : Nonempty (NTree.PosetIso T₁ T₂)) : T₁ = T₂ := by
    rcases h with ⟨e⟩
    rcases NTree.posetIsoEquiv T₁ T₂ e with ⟨fc, hroot⟩
    have hch : T₁.children = T₂.children := NForest.eq_of_posetIso ⟨fc⟩
    rw [← T₁.attach_rootLabel_children, ← T₂.attach_rootLabel_children, hroot, hch]
  termination_by 2 * T₁.size
  decreasing_by have := NForest.size_children_lt T₁; omega
end

section

private lemma subtype_perm_apply_eq {α β : Type*} [Fintype α] [DecidableEq β]
    {f : α → β} {b₁ b₂ : Finset.univ.image f} (h : b₁ = b₂)
    (g : ∀ b : Finset.univ.image f, Equiv.Perm { a : α // f a = b.1 })
    (x : { a : α // f a = b₁.1 }) (y : { a : α // f a = b₂.1 }) (hxy : x.1 = y.1) :
    (g b₁ x).1 = (g b₂ y).1 := by
  subst h; have : x = y := Subtype.ext hxy; subst this; rfl

/-- Bijection decomposing fiber-preserving permutations of `f : α → β` into products of
permutations of the nonempty fibers of `f`. -/
noncomputable def permPreservingEquiv {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) :
    { π : Equiv.Perm α // ∀ a, f (π a) = f a } ≃
      ∀ b : Finset.univ.image f, Equiv.Perm { a : α // f a = b.1 } where
  toFun p b :=
    { toFun := fun a ↦ ⟨p.1 a.1, (p.2 a.1).trans a.2⟩
      invFun := fun a ↦ ⟨p.1.symm a.1, by
        have h := p.2 (p.1.symm a.1)
        simp only [Equiv.apply_symm_apply] at h; exact h.symm.trans a.2⟩
      left_inv := fun a ↦ Subtype.ext (p.1.symm_apply_apply a.1)
      right_inv := fun a ↦ Subtype.ext (p.1.apply_symm_apply a.1) }
  invFun g :=
    let bOf : α → Finset.univ.image f :=
      fun a ↦ ⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩
    ⟨{ toFun := fun a ↦ (g (bOf a) ⟨a, rfl⟩).1
       invFun := fun a ↦ ((g (bOf a)).symm ⟨a, rfl⟩).1
       left_inv := fun a ↦ by
         dsimp only; let y := g (bOf a) ⟨a, rfl⟩
         rw [subtype_perm_apply_eq (Subtype.ext y.2 : bOf y.1 = bOf a)
           (fun b ↦ (g b).symm) ⟨y.1, rfl⟩ y rfl]
         exact congrArg Subtype.val ((g (bOf a)).symm_apply_apply ⟨a, rfl⟩)
       right_inv := fun a ↦ by
         dsimp only; let y := (g (bOf a)).symm ⟨a, rfl⟩
         rw [subtype_perm_apply_eq (Subtype.ext y.2 : bOf y.1 = bOf a) g ⟨y.1, rfl⟩ y rfl]
         exact congrArg Subtype.val ((g (bOf a)).apply_symm_apply ⟨a, rfl⟩) },
      fun a ↦ (g (bOf a) ⟨a, rfl⟩).2⟩
  left_inv p := by ext a; rfl
  right_inv g := by
    funext b; ext ⟨a, ha⟩; dsimp only [Equiv.coe_fn_mk]
    exact subtype_perm_apply_eq (Subtype.ext ha :
      (⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩ : Finset.univ.image f) = b)
      g ⟨a, rfl⟩ ⟨a, ha⟩ rfl

theorem card_permPreserving {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (f : α → β) :
    Fintype.card { π : Equiv.Perm α // ∀ a, f (π a) = f a } =
      ∏ b ∈ Finset.univ.image f, (Finset.univ.filter (fun a ↦ f a = b)).card.factorial := by
  classical
  rw [Fintype.card_congr (permPreservingEquiv f), Fintype.card_pi]
  simp only [Fintype.card_perm, Fintype.card_subtype]
  exact Finset.prod_coe_sort (Finset.univ.image f)
    (fun b ↦ (Finset.univ.filter (fun a ↦ f a = b)).card.factorial)

private lemma card_filter_list_eq_count {α : Type*} [DecidableEq α] (l : List α) (x : α) :
    (Finset.univ.filter fun i : Fin l.length ↦ l[i] = x).card = l.count x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [Finset.card_filter, List.count_cons, ← ih, Finset.card_filter]
    change (∑ i : Fin (l.length + 1), if (a :: l)[i] = x then 1 else 0) = _
    rw [Fin.sum_univ_succ]
    have h0 : (if (a :: l)[(0 : Fin (l.length + 1))] = x then 1 else 0) =
        if a = x then 1 else 0 := rfl
    have h1 : (∑ i : Fin l.length, if (a :: l)[i.succ] = x then 1 else 0) =
        ∑ i : Fin l.length, if l[i] = x then 1 else 0 := Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [h0, h1]; by_cases h : a = x <;> simp [h, add_comm]

private lemma card_filter_sortedTrees_eq_count {ν : ℕ} (F : NForest ν) (T : NTree ν) :
    (Finset.univ.filter fun i : Fin F.sortedTrees.length ↦ F.sortedTrees[i] = T).card =
      F.trees.count T := by
  rw [← F.multiset_sortedTrees, Multiset.coe_count]
  exact card_filter_list_eq_count F.sortedTrees T

end

namespace NForest

public section

private noncomputable def castTreePosetIso {ν : ℕ} {T₁ T₂ : NTree ν} (h : T₁ = T₂) :
    NTree.PosetIso T₁ T₂ ≃ NTree.PosetAut T₁ := by subst h; exact Equiv.refl _

/-- Decomposition of `NForest.PosetAut F` into component permutations preserving tree types and
independent automorphisms of each sorted tree component. -/
noncomputable def posetAutEquiv {ν : ℕ} (F : NForest ν) :
    PosetAut F ≃
      { π : Equiv.Perm (Fin F.sortedTrees.length) //
        ∀ i, F.sortedTrees[π i] = F.sortedTrees[i] } ×
        (∀ i : Fin F.sortedTrees.length, NTree.PosetAut (F.sortedTrees[i])) where
  toFun e :=
    let p := posetIsoEquiv F F e
    ⟨⟨p.1, fun i ↦ (NTree.eq_of_posetIso ⟨p.2 i⟩).symm⟩,
      fun i ↦ castTreePosetIso (NTree.eq_of_posetIso ⟨p.2 i⟩) (p.2 i)⟩
  invFun q :=
    (posetIsoEquiv F F).symm ⟨q.1.1, fun i ↦ (castTreePosetIso (q.1.2 i).symm).symm (q.2 i)⟩
  left_inv e := by
    dsimp only; conv_lhs => arg 2; arg 2; ext i; rw [Equiv.symm_apply_apply]
    exact (posetIsoEquiv F F).symm_apply_apply e
  right_inv q := by
    rcases q with ⟨⟨π, hπ⟩, g⟩
    have hp := (posetIsoEquiv F F).apply_symm_apply
      ⟨π, fun i ↦ (castTreePosetIso (hπ i).symm).symm (g i)⟩
    have hfst : (posetIsoEquiv F F ((posetIsoEquiv F F).symm
        ⟨π, fun i ↦ (castTreePosetIso (hπ i).symm).symm (g i)⟩)).1 = π := congrArg Sigma.fst hp
    refine Prod.ext (Subtype.ext hfst) (funext fun i ↦ ?_)
    have h2 : HEq (posetIsoEquiv F F ((posetIsoEquiv F F).symm
        ⟨π, fun i ↦ (castTreePosetIso (hπ i).symm).symm (g i)⟩)).2
        (fun i ↦ (castTreePosetIso (hπ i).symm).symm (g i)) := by rw [hp]
    dsimp only
    generalize posetIsoEquiv F F ((posetIsoEquiv F F).symm
      ⟨π, fun i ↦ (castTreePosetIso (hπ i).symm).symm (g i)⟩) = r at h2 hfst ⊢
    rcases r with ⟨π', f'⟩; dsimp only at h2 hfst ⊢; subst hfst
    rw [congrFun (eq_of_heq h2) i]; exact Equiv.apply_symm_apply _ _

theorem card_posetAut_eq_prod {ν : ℕ} (F : NForest ν) :
    Fintype.card (PosetAut F) =
      ∏ T ∈ F.trees.toFinset,
        (F.trees.count T).factorial * (Fintype.card (NTree.PosetAut T)) ^ (F.trees.count T) := by
  rw [Fintype.card_congr (posetAutEquiv F), Fintype.card_prod, Fintype.card_pi]
  have hcard : Fintype.card { π : Equiv.Perm (Fin F.sortedTrees.length) //
        ∀ i, F.sortedTrees[π i] = F.sortedTrees[i] } =
      ∏ T ∈ Finset.univ.image (fun i : Fin F.sortedTrees.length ↦ F.sortedTrees[i]),
        (Finset.univ.filter
          fun i : Fin F.sortedTrees.length ↦ F.sortedTrees[i] = T).card.factorial := by
    convert card_permPreserving (fun i : Fin F.sortedTrees.length ↦ F.sortedTrees[i])
  have himg : Finset.univ.image (fun i : Fin F.sortedTrees.length ↦ F.sortedTrees[i]) =
      F.trees.toFinset := by
    ext T; rw [Finset.mem_image, Multiset.mem_toFinset, ← mem_sortedTrees_iff, List.mem_iff_getElem]
    exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i.1, i.2, hi⟩, fun ⟨k, hk, hk'⟩ ↦ ⟨⟨k, hk⟩, Finset.mem_univ _, hk'⟩⟩
  have hfib : (∏ i : Fin F.sortedTrees.length, Fintype.card (NTree.PosetAut (F.sortedTrees[i]))) =
      ∏ T ∈ F.trees.toFinset, (Fintype.card (NTree.PosetAut T)) ^ (F.trees.count T) := by
    rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := F.trees.toFinset)
      (g := fun i : Fin F.sortedTrees.length ↦ F.sortedTrees[i])
      (fun i _ ↦ Multiset.mem_toFinset.mpr (mem_sortedTrees_iff.mp (List.getElem_mem i.2)))
      (fun i ↦ Fintype.card (NTree.PosetAut (F.sortedTrees[i])))]
    refine Finset.prod_congr rfl fun T _ ↦ ?_
    rw [Finset.prod_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]),
      Finset.prod_const, card_filter_sortedTrees_eq_count]
  rw [hcard, himg, hfib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun T _ ↦ by rw [card_filter_sortedTrees_eq_count]

@[simp]
theorem card_posetAut_one (ν : ℕ) :
    Fintype.card (PosetAut (1 : NForest ν)) = (1 : NForest ν).sym := by
  rw [card_posetAut_eq_prod, sym_one, trees_one, Multiset.toFinset_zero, Finset.prod_empty]

end

end NForest

namespace NTree

public section

theorem card_posetAut_eq_children {ν : ℕ} (T : NTree ν) :
    Fintype.card (PosetAut T) = Fintype.card (NForest.PosetAut T.children) :=
  Fintype.card_congr (posetAutEquiv T)

end

end NTree

namespace NForest

public section

@[simp]
theorem card_posetAut_singleton {ν : ℕ} (T : NTree ν) :
    Fintype.card (PosetAut (singleton T)) = Fintype.card (NTree.PosetAut T) := by
  rw [card_posetAut_eq_prod]; simp

theorem card_posetAut_bamboo {ν : ℕ} (n : NIndex ν) (ms : List (NIndex ν)) :
    Fintype.card (PosetAut (singleton (NTree.bambooTree n ms))) =
      (singleton (NTree.bambooTree n ms)).sym := by
  induction ms generalizing n with
  | nil =>
    rw [NTree.bambooTree_nil, card_posetAut_singleton, NTree.card_posetAut_eq_children,
      NTree.children_attach, card_posetAut_one, sym_singleton, symTree_attach]
  | cons m ms ih =>
    rw [NTree.bambooTree_cons, card_posetAut_singleton, NTree.card_posetAut_eq_children,
      NTree.children_attach, sym_singleton, symTree_attach]
    exact ih m

end

end NForest

end Papers.arxiv_2507_13216
