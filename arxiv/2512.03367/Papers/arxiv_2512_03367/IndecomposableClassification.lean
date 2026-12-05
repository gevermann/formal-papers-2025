module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weixi Chen, Mee Seong Im, Mikhail Khovanov,
   Catherine Lillja, Nicolas Rugo, "Pairs of eventually constant maps and nilpotent pairs",
   arXiv:2512.03367 (v1), https://arxiv.org/abs/2512.03367v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_03367.BalancedBijection
public import Papers.arxiv_2512_03367.FiniteFieldPairCounts

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Indecomposable Nilpotent Representations of the Oriented 2-Cycle Quiver

This module formalizes the classification of finite-dimensional indecomposable nilpotent
representations of the oriented 2-cycle quiver $\Gamma$ from Section 3.3 and Figure 1 of
`arXiv:2512.03367v1` under standard Lean axioms:

- **Equivariant morphisms and indecomposability**: `NilpotentPairIso` and
  `IsIndecomposableNilpotentPair`, together with symmetry under swapping $(V, W)$ and $(f, g)$.
- **The four cyclic indecomposable families**: `isIndecomposable_cyclic_of_isBalanced_left`,
  `isIndecomposable_cyclic_of_isUnbalanced_left`,
  `isIndecomposable_cyclic_of_isBalanced_right`, and
  `isIndecomposable_cyclic_of_isUnbalanced_right`, covering types $(m, m)$, $(m, m - 1)$, and
  $(m - 1, m)$.
- **Canonical models and non-isomorphism**: `standardShift`,
  `isNilpotentPair_id_standardShift`, `isNilpotentPair_standardShift_id`,
  `isIndecomposableNilpotentPair_id_standardShift`,
  `isIndecomposableNilpotentPair_standardShift_id`,
  `isEmpty_nilpotentPairIso_standardBalanced_swap`, `standardUnbalancedLeftF`,
  `standardUnbalancedLeftG`, and the $(m + 1, m)$ / $(m, m + 1)$ model theorems.
- **Full finite-dimensional isomorphism classification**: `exists_cyclic_of_isIndecomposable`,
  `finrank_sub_finrank_abs_le_one_of_isIndecomposable`,
  `nonempty_nilpotentPairIso_balanced_of_finrank_eq`,
  `nonempty_nilpotentPairIso_unbalancedLeft_of_finrank`,
  `nonempty_nilpotentPairIso_unbalancedRight_of_finrank`, and
  `exists_indecomposableNilpotentPair_of_dims_iff`.

## Main declarations

- `Papers.arxiv_2512_03367.NilpotentPairIso`
- `Papers.arxiv_2512_03367.IsIndecomposableNilpotentPair`
- `Papers.arxiv_2512_03367.isIndecomposable_cyclic_of_isBalanced_left`
- `Papers.arxiv_2512_03367.isIndecomposable_cyclic_of_isUnbalanced_left`
- `Papers.arxiv_2512_03367.isIndecomposable_cyclic_of_isBalanced_right`
- `Papers.arxiv_2512_03367.isIndecomposable_cyclic_of_isUnbalanced_right`
- `Papers.arxiv_2512_03367.standardShift`
- `Papers.arxiv_2512_03367.isNilpotent_standardShift`
- `Papers.arxiv_2512_03367.isNilpotentPair_id_standardShift`
- `Papers.arxiv_2512_03367.isNilpotentPair_standardShift_id`
- `Papers.arxiv_2512_03367.isIndecomposableNilpotentPair_id_standardShift`
- `Papers.arxiv_2512_03367.isIndecomposableNilpotentPair_standardShift_id`
- `Papers.arxiv_2512_03367.isEmpty_nilpotentPairIso_standardBalanced_swap`
- `Papers.arxiv_2512_03367.standardUnbalancedLeftF`
- `Papers.arxiv_2512_03367.standardUnbalancedLeftG`
- `Papers.arxiv_2512_03367.isNilpotentPair_standardUnbalancedLeft`
- `Papers.arxiv_2512_03367.isNilpotentPair_standardUnbalancedRight`
- `Papers.arxiv_2512_03367.isIndecomposableNilpotentPair_standardUnbalancedLeft`
- `Papers.arxiv_2512_03367.isIndecomposableNilpotentPair_standardUnbalancedRight`
- `Papers.arxiv_2512_03367.exists_cyclic_of_isIndecomposable`
- `Papers.arxiv_2512_03367.finrank_sub_finrank_abs_le_one_of_isIndecomposable`
- `Papers.arxiv_2512_03367.nonempty_nilpotentPairIso_balanced_of_finrank_eq`
- `Papers.arxiv_2512_03367.nonempty_nilpotentPairIso_unbalancedLeft_of_finrank`
- `Papers.arxiv_2512_03367.nonempty_nilpotentPairIso_unbalancedRight_of_finrank`
- `Papers.arxiv_2512_03367.exists_indecomposableNilpotentPair_of_dims_iff`

## Source correspondence

Corresponds to Section 3.3, Remark 3.20 (lines 937--949) and Figure 1 (`\label{fig_00010}`,
`fig_00010.tex`) of `arXiv:2512.03367v1`
(`main.tex`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_03367

section IndecomposableClassification

/-- Isomorphisms between two 2-cycle quiver representations $(V_1, W_1, f_1, g_1)$ and
$(V_2, W_2, f_2, g_2)$: pairs of linear equivalences $(e_V : V_1 \simeq_K V_2,
e_W : W_1 \simeq_K W_2)$ intertwining $f$ and $g$. -/
abbrev NilpotentPairIso {K V₁ W₁ V₂ W₂ : Type*} [Semiring K]
    [AddCommMonoid V₁] [Module K V₁] [AddCommMonoid W₁] [Module K W₁]
    [AddCommMonoid V₂] [Module K V₂] [AddCommMonoid W₂] [Module K W₂]
    (f₁ : V₁ →ₗ[K] W₁) (g₁ : W₁ →ₗ[K] V₁)
    (f₂ : V₂ →ₗ[K] W₂) (g₂ : W₂ →ₗ[K] V₂) :=
  {e : (V₁ ≃ₗ[K] V₂) × (W₁ ≃ₗ[K] W₂) //
    f₂.comp e.1.toLinearMap = e.2.toLinearMap.comp f₁ ∧
      g₂.comp e.2.toLinearMap = e.1.toLinearMap.comp g₁}

/-- A 2-cycle quiver representation $(V, W, f, g)$ is *indecomposable* if $(V, W)$ is not
trivial (`¬ (Subsingleton V ∧ Subsingleton W)`) and admits no nontrivial direct-sum decomposition
$V = V_1 \oplus V_2$, $W = W_1 \oplus W_2$ with $(V_1, W_1)$ and $(V_2, W_2)$ $(f, g)$-invariant
and neither equal to $(\bot, \bot)$. -/
def IsIndecomposableNilpotentPair {K V W : Type*} [Semiring K]
    [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W]
    (f : V →ₗ[K] W) (g : W →ₗ[K] V) : Prop :=
  ¬ (Subsingleton V ∧ Subsingleton W) ∧
    ∀ (V₁ V₂ : Submodule K V) (W₁ W₂ : Submodule K W),
      IsCompl V₁ V₂ → IsCompl W₁ W₂ →
      (∀ x ∈ V₁, f x ∈ W₁) → (∀ y ∈ W₁, g y ∈ V₁) →
      (∀ x ∈ V₂, f x ∈ W₂) → (∀ y ∈ W₂, g y ∈ V₂) →
      (V₁ = ⊥ ∧ W₁ = ⊥) ∨ (V₂ = ⊥ ∧ W₂ = ⊥)

/-- Definitional unfolding of `IsIndecomposableNilpotentPair`. -/
theorem isIndecomposableNilpotentPair_def {K V W : Type*} [Semiring K]
    [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W]
    (f : V →ₗ[K] W) (g : W →ₗ[K] V) :
    IsIndecomposableNilpotentPair f g ↔
      ¬ (Subsingleton V ∧ Subsingleton W) ∧
        ∀ (V₁ V₂ : Submodule K V) (W₁ W₂ : Submodule K W),
          IsCompl V₁ V₂ → IsCompl W₁ W₂ →
          (∀ x ∈ V₁, f x ∈ W₁) → (∀ y ∈ W₁, g y ∈ V₁) →
          (∀ x ∈ V₂, f x ∈ W₂) → (∀ y ∈ W₂, g y ∈ V₂) →
          (V₁ = ⊥ ∧ W₁ = ⊥) ∨ (V₂ = ⊥ ∧ W₂ = ⊥) := by rfl

/-- Symmetry of indecomposability under swapping $(V, W, f, g)$ and $(W, V, g, f)$. -/
theorem isIndecomposableNilpotentPair_swap {K V W : Type*} [Semiring K]
    [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W]
    (f : V →ₗ[K] W) (g : W →ₗ[K] V) :
    IsIndecomposableNilpotentPair g f ↔ IsIndecomposableNilpotentPair f g := by
  refine ⟨fun ⟨hnt, hdec⟩ ↦ ⟨fun h ↦ hnt h.symm, fun V₁ V₂ W₁ W₂ hV hW hf₁ hg₁ hf₂ hg₂ ↦ ?_⟩,
    fun ⟨hnt, hdec⟩ ↦ ⟨fun h ↦ hnt h.symm, fun W₁ W₂ V₁ V₂ hW hV hg₁ hf₁ hg₂ hf₂ ↦ ?_⟩⟩
  · exact (hdec W₁ W₂ V₁ V₂ hW hV hg₁ hf₁ hg₂ hf₂).imp And.symm And.symm
  · exact (hdec V₁ V₂ W₁ W₂ hV hW hf₁ hg₁ hf₂ hg₂).imp And.symm And.symm

/-- Indecomposability of a 2-cycle representation is preserved under equivariant isomorphism. -/
theorem isIndecomposableNilpotentPair_of_iso {K V₁ W₁ V₂ W₂ : Type*} [Ring K]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup W₁] [Module K W₁]
    [AddCommGroup V₂] [Module K V₂] [AddCommGroup W₂] [Module K W₂]
    {f₁ : V₁ →ₗ[K] W₁} {g₁ : W₁ →ₗ[K] V₁} {f₂ : V₂ →ₗ[K] W₂} {g₂ : W₂ →ₗ[K] V₂}
    (iso : NilpotentPairIso f₁ g₁ f₂ g₂) (h : IsIndecomposableNilpotentPair f₁ g₁) :
    IsIndecomposableNilpotentPair f₂ g₂ := by
  rcases iso with ⟨⟨eV, eW⟩, hf, hg⟩
  refine ⟨fun ⟨_, _⟩ ↦
      h.1 ⟨eV.toEquiv.injective.subsingleton, eW.toEquiv.injective.subsingleton⟩,
    fun A₁ A₂ B₁ B₂ hA hB hfA₁ hgB₁ hfA₂ hgB₂ ↦ ?_⟩
  let oV : Submodule K V₁ ≃o Submodule K V₂ := Submodule.orderIsoMapComap eV
  let oW : Submodule K W₁ ≃o Submodule K W₂ := Submodule.orderIsoMapComap eW
  have hoV_symm : ∀ S : Submodule K V₂, oV (oV.symm S) = S := oV.apply_symm_apply
  have hoW_symm : ∀ S : Submodule K W₂, oW (oW.symm S) = S := oW.apply_symm_apply
  have hf_eq : ∀ x : V₁, eW (f₁ x) = f₂ (eV x) := fun x ↦
    (LinearMap.congr_fun hf x).symm
  have hg_eq : ∀ y : W₁, eV (g₁ y) = g₂ (eW y) := fun y ↦
    (LinearMap.congr_fun hg y).symm
  have hA' : IsCompl (oV (oV.symm A₁)) (oV (oV.symm A₂)) := by
    rw [hoV_symm A₁, hoV_symm A₂]; exact hA
  have hB' : IsCompl (oW (oW.symm B₁)) (oW (oW.symm B₂)) := by
    rw [hoW_symm B₁, hoW_symm B₂]; exact hB
  have hsub := h.2 (oV.symm A₁) (oV.symm A₂) (oW.symm B₁) (oW.symm B₂)
    ((OrderIso.isCompl_iff oV).mpr hA')
    ((OrderIso.isCompl_iff oW).mpr hB')
    (fun x hx ↦ by
      change eW (f₁ x) ∈ B₁
      rw [hf_eq]
      exact hfA₁ _ hx)
    (fun y hy ↦ by
      change eV (g₁ y) ∈ A₁
      rw [hg_eq]
      exact hgB₁ _ hy)
    (fun x hx ↦ by
      change eW (f₁ x) ∈ B₂
      rw [hf_eq]
      exact hfA₂ _ hx)
    (fun y hy ↦ by
      change eV (g₁ y) ∈ A₂
      rw [hg_eq]
      exact hgB₂ _ hy)
  rcases hsub with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨?_, ?_⟩
    · rw [← hoV_symm A₁, h1, map_bot]
    · rw [← hoW_symm B₁, h2, map_bot]
  · refine Or.inr ⟨?_, ?_⟩
    · rw [← hoV_symm A₂, h1, map_bot]
    · rw [← hoW_symm B₂, h2, map_bot]

private lemma not_subsingleton_prod_of_ne_zero {U W : Type*} [AddCommMonoid U] [AddCommMonoid W]
    (h : (∃ u : U, u ≠ 0) ∨ ∃ w : W, w ≠ 0) : ¬ (Subsingleton U ∧ Subsingleton W) := by
  rintro ⟨_, _⟩
  rcases h with ⟨u, hu⟩ | ⟨w, hw⟩
  · exact hu (Subsingleton.elim u 0)
  · exact hw (Subsingleton.elim w 0)

section CyclicIndecomposables

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

private lemma pow_eq_zero_of_ge_nilpotencyLength_ic {U : Type*} [AddCommGroup U] [Module K U]
    {T : Module.End K U} (hT : IsNilpotent T) (v : U) {k : ℕ}
    (hk : nilpotencyLength T v ≤ k) : (T ^ k) v = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm, pow_add]
  change (T ^ d) ((T ^ nilpotencyLength T v) v) = 0
  rw [pow_nilpotencyLength_apply hT v, map_zero]

private lemma cyclicSubspace_eq_span_fin_ic {U : Type*} [AddCommGroup U] [Module K U]
    {T : Module.End K U} (hT : IsNilpotent T) (v : U) :
    cyclicSubspace T v =
      Submodule.span K (Set.range fun i : Fin (nilpotencyLength T v) ↦ (T ^ (i : ℕ)) v) := by
  refine le_antisymm ?_ ?_
  · rw [cyclicSubspace_def, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rcases lt_or_ge k (nilpotencyLength T v) with hk | hk
    · exact Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
    · change (T ^ k) v ∈ _
      rw [pow_eq_zero_of_ge_nilpotencyLength_ic hT v hk]
      exact zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact pow_apply_mem_cyclicSubspace T v i

/-- For any cyclic subspaces $T[v] \le V$ and $T'[f v] \le W$, the restricted maps $(f|_{T[v]},
g|_{T'[f v]})$ preserve $(T[v], T'[f v])$. -/
theorem mapsTo_cyclicSubspace_left (f : V →ₗ[K] W) (g : W →ₗ[K] V) (v : V) :
    (∀ x ∈ cyclicSubspace (g.comp f) v, f x ∈ cyclicSubspace (f.comp g) (f v)) ∧
      (∀ y ∈ cyclicSubspace (f.comp g) (f v), g y ∈ cyclicSubspace (g.comp f) v) := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · rw [← map_cyclicSubspace_comp f g v]
    exact Submodule.mem_map_of_mem hx
  · have hmap : (cyclicSubspace (f.comp g) (f v)).map g ≤ cyclicSubspace (g.comp f) v := by
      rw [map_cyclicSubspace_comp g f (f v)]
      exact cyclicSubspace_le_of_mem (apply_mem_cyclicSubspace (mem_cyclicSubspace_self _ v))
    exact hmap (Submodule.mem_map_of_mem hy)

private lemma isIndecomposable_of_cyclic_generator {U₁ W₁ : Type*}
    [AddCommGroup U₁] [Module K U₁] [AddCommGroup W₁] [Module K W₁]
    (f₁ : U₁ →ₗ[K] W₁) (g₁ : W₁ →ₗ[K] U₁) (hnil : IsNilpotentPair f₁ g₁) (u₁ : U₁) (hu₁ : u₁ ≠ 0)
    (htopU : cyclicSubspace (g₁.comp f₁) u₁ = ⊤)
    (htopW : cyclicSubspace (f₁.comp g₁) (f₁ u₁) = ⊤) :
    IsIndecomposableNilpotentPair f₁ g₁ := by
  refine ⟨not_subsingleton_prod_of_ne_zero (Or.inl ⟨u₁, hu₁⟩),
    fun A₁ A₂ B₁ B₂ hA hB hfA₁ hgB₁ hfA₂ hgB₂ ↦ ?_⟩
  obtain ⟨⟨u₁₁, u₁₂⟩, hu₁_sum⟩ := (Submodule.prodEquivOfIsCompl A₁ A₂ hA).surjective u₁
  have hsum : (u₁₁ : U₁) + (u₁₂ : U₁) = u₁ := hu₁_sum
  have htop_span : cyclicSubspace (g₁.comp f₁) (u₁₁ : U₁) ⊔
      cyclicSubspace (g₁.comp f₁) (u₁₂ : U₁) = ⊤ := by
    refine eq_top_iff.mpr ?_
    rw [← htopU, cyclicSubspace_def, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    change ((g₁.comp f₁) ^ k) u₁ ∈ _
    rw [← hsum, map_add]
    exact add_mem (Submodule.mem_sup_left (pow_apply_mem_cyclicSubspace _ _ k))
      (Submodule.mem_sup_right (pow_apply_mem_cyclicSubspace _ _ k))
  have hA₁_le : cyclicSubspace (g₁.comp f₁) (u₁₁ : U₁) ≤ A₁ :=
    (cyclicSubspace_le_iff fun x hx ↦ hgB₁ (f₁ x) (hfA₁ x hx)).mpr u₁₁.2
  have hA₂_le : cyclicSubspace (g₁.comp f₁) (u₁₂ : U₁) ≤ A₂ :=
    (cyclicSubspace_le_iff fun x hx ↦ hgB₂ (f₁ x) (hfA₂ x hx)).mpr u₁₂.2
  have hbot : cyclicSubspace (g₁.comp f₁) (u₁₁ : U₁) ⊓
      cyclicSubspace (g₁.comp f₁) (u₁₂ : U₁) = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf hA₁_le hA₂_le).trans hA.inf_eq_bot.le)
  have hA₁_eq : cyclicSubspace (g₁.comp f₁) (u₁₁ : U₁) = A₁ := by
    refine le_antisymm hA₁_le fun x hx ↦ ?_
    have hmem : x ∈ cyclicSubspace (g₁.comp f₁) (u₁₁ : U₁) ⊔
        cyclicSubspace (g₁.comp f₁) (u₁₂ : U₁) := by rw [htop_span]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hmem
    have hbA : b ∈ A₁ ⊓ A₂ := ⟨by simpa using sub_mem hx (hA₁_le ha), hA₂_le hb⟩
    rw [hA.inf_eq_bot, Submodule.mem_bot] at hbA; simpa [hbA] using ha
  have hA₂_eq : cyclicSubspace (g₁.comp f₁) (u₁₂ : U₁) = A₂ := by
    refine le_antisymm hA₂_le fun x hx ↦ ?_
    have hmem : x ∈ cyclicSubspace (g₁.comp f₁) (u₁₁ : U₁) ⊔
        cyclicSubspace (g₁.comp f₁) (u₁₂ : U₁) := by rw [htop_span]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hmem
    have haA : a ∈ A₁ ⊓ A₂ := ⟨hA₁_le ha, by simpa using sub_mem hx (hA₂_le hb)⟩
    rw [hA.inf_eq_bot, Submodule.mem_bot] at haA; simpa [haA] using hb
  have hnilT : IsNilpotent (g₁.comp f₁) := (isNilpotentPair_def f₁ g₁).mp hnil
  have hkill_one : (u₁₁ : U₁) = 0 ∨ (u₁₂ : U₁) = 0 := by
    by_contra hne; push Not at hne
    have h1 : (u₁₁ : U₁) ∈ cyclicSubspace (g₁.comp f₁) u₁ := by rw [htopU]; trivial
    have h2 : (u₁₂ : U₁) ∈ cyclicSubspace (g₁.comp f₁) u₁ := by rw [htopU]; trivial
    have hsoc : ((g₁.comp f₁) ^ (nilpotencyLength (g₁.comp f₁) u₁ - 1)) u₁ ∈
        cyclicSubspace (g₁.comp f₁) (u₁₁ : U₁) ⊓ cyclicSubspace (g₁.comp f₁) (u₁₂ : U₁) :=
      ⟨socle_mem_cyclicSubspace_of_mem hnilT h1 hne.1,
        socle_mem_cyclicSubspace_of_mem hnilT h2 hne.2⟩
    rw [hbot, Submodule.mem_bot] at hsoc
    have ha : 0 < nilpotencyLength (g₁.comp f₁) u₁ := (nilpotencyLength_pos_iff hnilT).mpr hu₁
    exact pow_lt_nilpotencyLength_ne_zero (by omega) hsoc
  have hB_bot : ∀ (X₁ X₂ : Submodule K U₁) (Y₁ Y₂ : Submodule K W₁), IsCompl X₁ X₂ →
      IsCompl Y₁ Y₂ → (∀ x ∈ X₂, f₁ x ∈ Y₂) → X₁ = ⊥ → Y₁ = ⊥ := fun X₁ X₂ Y₁ Y₂ hX hY hfX₂ hX1 ↦ by
    refine eq_bot_iff.mpr fun y hy ↦ ?_
    have hmemW : y ∈ cyclicSubspace (f₁.comp g₁) (f₁ u₁) := by rw [htopW]; trivial
    rw [← map_cyclicSubspace_comp f₁ g₁ u₁, htopU, Submodule.map_top] at hmemW
    obtain ⟨x, rfl⟩ := hmemW
    obtain ⟨⟨x₁, x₂⟩, hx⟩ := (Submodule.prodEquivOfIsCompl X₁ X₂ hX).surjective x
    have hx_eq : (x₁ : U₁) + (x₂ : U₁) = x := hx
    have hx₁m : (x₁ : U₁) ∈ (⊥ : Submodule K U₁) := by rw [← hX1]; exact x₁.2
    have hx₁0 : (x₁ : U₁) = 0 := by simpa using hx₁m
    have hx₂ : x ∈ X₂ := by rw [← hx_eq, hx₁0, zero_add]; exact x₂.2
    have hyB : f₁ x ∈ Y₁ ⊓ Y₂ := ⟨hy, hfX₂ x hx₂⟩
    rwa [hY.inf_eq_bot, Submodule.mem_bot] at hyB
  rcases hkill_one with h1 | h2
  · have hA1 : A₁ = ⊥ := by rw [← hA₁_eq, h1, cyclicSubspace_zero]
    exact Or.inl ⟨hA1, hB_bot A₁ A₂ B₁ B₂ hA hB hfA₂ hA1⟩
  · have hA2 : A₂ = ⊥ := by rw [← hA₂_eq, h2, cyclicSubspace_zero]
    exact Or.inr ⟨hA2, hB_bot A₂ A₁ B₂ B₁ hA.symm hB.symm hfA₁ hA2⟩

/-- Restriction of a pair $(f, g)$ to cyclic subspaces $(T[v], T'[f v])$ generated by a nonzero
$v \in V$ is nilpotent and indecomposable. -/
theorem isIndecomposable_cyclicSubspace_left {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) {v : V} (hv0 : v ≠ 0) :
    IsNilpotentPair
        ((f.comp (cyclicSubspace (g.comp f) v).subtype).codRestrict
          (cyclicSubspace (f.comp g) (f v)) fun x ↦
            (mapsTo_cyclicSubspace_left f g v).1 x.1 x.2)
        ((g.comp (cyclicSubspace (f.comp g) (f v)).subtype).codRestrict
          (cyclicSubspace (g.comp f) v) fun y ↦
            (mapsTo_cyclicSubspace_left f g v).2 y.1 y.2) ∧
      IsIndecomposableNilpotentPair
        ((f.comp (cyclicSubspace (g.comp f) v).subtype).codRestrict
          (cyclicSubspace (f.comp g) (f v)) fun x ↦
            (mapsTo_cyclicSubspace_left f g v).1 x.1 x.2)
        ((g.comp (cyclicSubspace (f.comp g) (f v)).subtype).codRestrict
          (cyclicSubspace (g.comp f) v) fun y ↦
            (mapsTo_cyclicSubspace_left f g v).2 y.1 y.2) := by
  let U₁ := cyclicSubspace (g.comp f) v
  let W₁ := cyclicSubspace (f.comp g) (f v)
  let f₁ : U₁ →ₗ[K] W₁ := (f.comp U₁.subtype).codRestrict W₁ fun x ↦
    (mapsTo_cyclicSubspace_left f g v).1 x.1 x.2
  let g₁ : W₁ →ₗ[K] U₁ := (g.comp W₁.subtype).codRestrict U₁ fun y ↦
    (mapsTo_cyclicSubspace_left f g v).2 y.1 y.2
  let u₁ : U₁ := ⟨v, mem_cyclicSubspace_self _ v⟩
  have hu₁ : u₁ ≠ 0 := fun heq ↦ hv0 (congrArg Subtype.val heq)
  have hnilT : IsNilpotent (g.comp f) := (isNilpotentPair_def f g).mp h
  have hpow_coe : ∀ (k : ℕ) (x : U₁),
      (((g₁.comp f₁) ^ k) x : V) = ((g.comp f) ^ k) (x : V) := fun k x ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
      change g (f (((g₁.comp f₁) ^ k) x : V)) = g (f (((g.comp f) ^ k) (x : V)))
      rw [ih]
  have hnil₁ : IsNilpotentPair f₁ g₁ := by
    rw [isNilpotentPair_def]
    obtain ⟨m, hm⟩ := hnilT
    refine ⟨m, ?_⟩
    ext x
    change (((g₁.comp f₁) ^ m) x : V) = 0
    rw [hpow_coe, hm, LinearMap.zero_apply]
  have htopU : cyclicSubspace (g₁.comp f₁) u₁ = ⊤ := by
    refine eq_top_iff.mpr fun ⟨x, hx⟩ _ ↦ ?_
    have hle : U₁ ≤ (cyclicSubspace (g₁.comp f₁) u₁).map U₁.subtype := by
      change cyclicSubspace (g.comp f) v ≤
        (cyclicSubspace (g₁.comp f₁) u₁).map U₁.subtype
      rw [cyclicSubspace_def, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact ⟨((g₁.comp f₁) ^ k) u₁, pow_apply_mem_cyclicSubspace _ _ k, hpow_coe k u₁⟩
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp (hle hx)
    change y ∈ cyclicSubspace (g₁.comp f₁) u₁ at hy
    have heq : y = ⟨x, hx⟩ := Subtype.ext hyx
    rwa [← heq]
  have htopW : cyclicSubspace (f₁.comp g₁) (f₁ u₁) = ⊤ := by
    refine eq_top_iff.mpr fun ⟨y, hy⟩ _ ↦ ?_
    have hpowW : ∀ (k : ℕ) (z : W₁),
        (((f₁.comp g₁) ^ k) z : W) = ((f.comp g) ^ k) (z : W) := fun k z ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
        change f (g (((f₁.comp g₁) ^ k) z : W)) = f (g (((f.comp g) ^ k) (z : W)))
        rw [ih]
    have hle : W₁ ≤ (cyclicSubspace (f₁.comp g₁) (f₁ u₁)).map W₁.subtype := by
      change cyclicSubspace (f.comp g) (f v) ≤
        (cyclicSubspace (f₁.comp g₁) (f₁ u₁)).map W₁.subtype
      rw [cyclicSubspace_def, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact ⟨((f₁.comp g₁) ^ k) (f₁ u₁), pow_apply_mem_cyclicSubspace _ _ k, hpowW k (f₁ u₁)⟩
    obtain ⟨z, hz, hzy⟩ := Submodule.mem_map.mp (hle hy)
    change z ∈ cyclicSubspace (f₁.comp g₁) (f₁ u₁) at hz
    have heq : z = ⟨y, hy⟩ := Subtype.ext hzy
    rwa [← heq]
  exact ⟨hnil₁, isIndecomposable_of_cyclic_generator f₁ g₁ hnil₁ u₁ hu₁ htopU htopW⟩

/-- Balanced cyclic family: if $v \ne 0$ is balanced of length $\ell$ for a
nilpotent pair $(f, g)$, then $(T[v], T'[fv])$ is an indecomposable nilpotent representation of
dimension $(\ell, \ell)$ where $f|_{T[v]}$ is an isomorphism. -/
theorem isIndecomposable_cyclic_of_isBalanced_left {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) {v : V} (hv0 : v ≠ 0) (hb : IsBalanced f g v) :
    IsIndecomposableNilpotentPair
        ((f.comp (cyclicSubspace (g.comp f) v).subtype).codRestrict
          (cyclicSubspace (f.comp g) (f v)) fun x ↦
            (mapsTo_cyclicSubspace_left f g v).1 x.1 x.2)
        ((g.comp (cyclicSubspace (f.comp g) (f v)).subtype).codRestrict
          (cyclicSubspace (g.comp f) v) fun y ↦
            (mapsTo_cyclicSubspace_left f g v).2 y.1 y.2) ∧
      Module.finrank K (cyclicSubspace (g.comp f) v) = nilpotencyLength (g.comp f) v ∧
      Module.finrank K (cyclicSubspace (f.comp g) (f v)) = nilpotencyLength (g.comp f) v ∧
      Function.Bijective
        ((f.comp (cyclicSubspace (g.comp f) v).subtype).codRestrict
          (cyclicSubspace (f.comp g) (f v)) fun x ↦
            (mapsTo_cyclicSubspace_left f g v).1 x.1 x.2) := by
  have hnilT : IsNilpotent (g.comp f) := (isNilpotentPair_def f g).mp h
  have hnilT' : IsNilpotent (f.comp g) := (isNilpotentPair_def g f).mp (isNilpotentPair_comm.mp h)
  refine ⟨(isIndecomposable_cyclicSubspace_left h hv0).2, finrank_cyclicSubspace hnilT v, ?_, ?_⟩
  · rw [← (isBalanced_def f g v).mp hb, finrank_cyclicSubspace hnilT v]
  · have : FiniteDimensional K (cyclicSubspace (g.comp f) v) :=
      finiteDimensional_cyclicSubspace hnilT v
    have : FiniteDimensional K (cyclicSubspace (f.comp g) (f v)) :=
      finiteDimensional_cyclicSubspace hnilT' (f v)
    let f₁ := (f.comp (cyclicSubspace (g.comp f) v).subtype).codRestrict
      (cyclicSubspace (f.comp g) (f v)) fun x ↦
        (mapsTo_cyclicSubspace_left f g v).1 x.1 x.2
    have hsurj : Function.Surjective f₁ := by
      rw [← LinearMap.range_eq_top]
      refine eq_top_iff.mpr fun ⟨y, hy⟩ _ ↦ ?_
      change y ∈ cyclicSubspace (f.comp g) (f v) at hy
      rw [← map_cyclicSubspace_comp f g v, Submodule.mem_map] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨⟨x, hx⟩, rfl⟩
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((isBalanced_def f g v).mp hb)).mpr hsurj, hsurj⟩

/-- Unbalanced cyclic family: if $v \in V$ is unbalanced of length $a \ge 1$ for a
nilpotent pair $(f, g)$, then $(T[v], T'[fv])$ is an indecomposable nilpotent representation of
dimension $(a, a - 1)$ with $f|_{T[v]}$ surjective onto $T'[fv]$. -/
theorem isIndecomposable_cyclic_of_isUnbalanced_left {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) {v : V} (hu : IsUnbalanced f g v) :
    IsIndecomposableNilpotentPair
        ((f.comp (cyclicSubspace (g.comp f) v).subtype).codRestrict
          (cyclicSubspace (f.comp g) (f v)) fun x ↦
            (mapsTo_cyclicSubspace_left f g v).1 x.1 x.2)
        ((g.comp (cyclicSubspace (f.comp g) (f v)).subtype).codRestrict
          (cyclicSubspace (g.comp f) v) fun y ↦
            (mapsTo_cyclicSubspace_left f g v).2 y.1 y.2) ∧
      Module.finrank K (cyclicSubspace (g.comp f) v) = nilpotencyLength (g.comp f) v ∧
      Module.finrank K (cyclicSubspace (f.comp g) (f v)) + 1 = nilpotencyLength (g.comp f) v ∧
      Function.Surjective
        ((f.comp (cyclicSubspace (g.comp f) v).subtype).codRestrict
          (cyclicSubspace (f.comp g) (f v)) fun x ↦
            (mapsTo_cyclicSubspace_left f g v).1 x.1 x.2) := by
  have hnilT : IsNilpotent (g.comp f) := (isNilpotentPair_def f g).mp h
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact not_isBalanced_and_isUnbalanced f g 0 ⟨isBalanced_zero f g, hu⟩
  refine ⟨(isIndecomposable_cyclicSubspace_left h hv0).2, finrank_cyclicSubspace hnilT v, ?_, ?_⟩
  · rw [(isUnbalanced_def f g v).mp hu, finrank_cyclicSubspace hnilT v]
  · rw [← LinearMap.range_eq_top]
    refine eq_top_iff.mpr fun ⟨y, hy⟩ _ ↦ ?_
    change y ∈ cyclicSubspace (f.comp g) (f v) at hy
    rw [← map_cyclicSubspace_comp f g v, Submodule.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨⟨x, hx⟩, rfl⟩

/-- Symmetrized balanced cyclic family starting at $w \ne 0$ balanced in $W$:
$(T[g w], T'[w])$ is indecomposable of dimension $(\ell, \ell)$ with $g|_{T'[w]}$ an isomorphism. -/
theorem isIndecomposable_cyclic_of_isBalanced_right {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) {w : W} (hw0 : w ≠ 0) (hb : IsBalanced g f w) :
    IsIndecomposableNilpotentPair
        ((f.comp (cyclicSubspace (g.comp f) (g w)).subtype).codRestrict
          (cyclicSubspace (f.comp g) w) fun x ↦
            (mapsTo_cyclicSubspace_left g f w).2 x.1 x.2)
        ((g.comp (cyclicSubspace (f.comp g) w).subtype).codRestrict
          (cyclicSubspace (g.comp f) (g w)) fun y ↦
            (mapsTo_cyclicSubspace_left g f w).1 y.1 y.2) ∧
      Module.finrank K (cyclicSubspace (g.comp f) (g w)) = nilpotencyLength (f.comp g) w ∧
      Module.finrank K (cyclicSubspace (f.comp g) w) = nilpotencyLength (f.comp g) w ∧
      Function.Bijective
        ((g.comp (cyclicSubspace (f.comp g) w).subtype).codRestrict
          (cyclicSubspace (g.comp f) (g w)) fun y ↦
            (mapsTo_cyclicSubspace_left g f w).1 y.1 y.2) := by
  have h' := isIndecomposable_cyclic_of_isBalanced_left (isNilpotentPair_comm.mp h) hw0 hb
  refine ⟨(isIndecomposableNilpotentPair_swap _ _).mp h'.1, h'.2.2.1, h'.2.1, h'.2.2.2⟩

/-- Symmetrized unbalanced cyclic family starting at $w \in W$ unbalanced:
$(T[g w], T'[w])$ is indecomposable of dimension $(a - 1, a)$ with $g|_{T'[w]}$ surjective. -/
theorem isIndecomposable_cyclic_of_isUnbalanced_right {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) {w : W} (hu : IsUnbalanced g f w) :
    IsIndecomposableNilpotentPair
        ((f.comp (cyclicSubspace (g.comp f) (g w)).subtype).codRestrict
          (cyclicSubspace (f.comp g) w) fun x ↦
            (mapsTo_cyclicSubspace_left g f w).2 x.1 x.2)
        ((g.comp (cyclicSubspace (f.comp g) w).subtype).codRestrict
          (cyclicSubspace (g.comp f) (g w)) fun y ↦
            (mapsTo_cyclicSubspace_left g f w).1 y.1 y.2) ∧
      Module.finrank K (cyclicSubspace (g.comp f) (g w)) + 1 = nilpotencyLength (f.comp g) w ∧
      Module.finrank K (cyclicSubspace (f.comp g) w) = nilpotencyLength (f.comp g) w ∧
      Function.Surjective
        ((g.comp (cyclicSubspace (f.comp g) w).subtype).codRestrict
          (cyclicSubspace (g.comp f) (g w)) fun y ↦
            (mapsTo_cyclicSubspace_left g f w).1 y.1 y.2) := by
  have h' := isIndecomposable_cyclic_of_isUnbalanced_left (isNilpotentPair_comm.mp h) hu
  refine ⟨(isIndecomposableNilpotentPair_swap _ _).mp h'.1, h'.2.2.1, h'.2.1, h'.2.2.2⟩

end CyclicIndecomposables

/-- Standard $(m, m)$ balanced nilpotent pair on `Fin m → K` where $f = \mathrm{id}$ and $g$ is
the nilpotent shift $e_i \mapsto e_{i+1}$ (with $e_{m-1} \mapsto 0$). -/
def standardShift (K : Type*) [Semiring K] (m : ℕ) : (Fin m → K) →ₗ[K] (Fin m → K) where
  toFun x i := if h : 0 < (i : ℕ) then x ⟨i - 1, by omega⟩ else 0
  map_add' x y := by
    ext i
    dsimp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c x := by
    ext i
    dsimp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

/-- `standardShift` is nilpotent of index $m$. -/
theorem isNilpotent_standardShift (K : Type*) [Field K] (m : ℕ) :
    IsNilpotent (standardShift K m) := by
  refine ⟨m, ?_⟩
  have hpow : ∀ (k : ℕ) (x : Fin m → K) (i : Fin m),
      ((standardShift K m ^ k) x) i =
        if h : k ≤ (i : ℕ) then x ⟨i - k, by omega⟩ else 0 := by
    intro k
    induction k with
    | zero =>
      intro x i
      simp
    | succ k ih =>
      intro x i
      rw [pow_succ']
      change (if _ : 0 < (i : ℕ) then
          ((standardShift K m ^ k) x) ⟨i - 1, by omega⟩ else 0) = _
      split_ifs with h0 hle hle'
      · rw [ih]
        split_ifs with hk1
        · congr 1; ext; dsimp; omega
        · exfalso; dsimp at hk1; omega
      · rw [ih]
        split_ifs with hk1
        · exfalso; dsimp at hk1; omega
        · rfl
      · exfalso; omega
      · rfl
  refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
  change ((standardShift K m ^ m) x) i = 0
  rw [hpow]
  split_ifs with hle
  · exfalso; exact absurd hle (not_le_of_gt i.isLt)
  · rfl

/-- For any $m \ge 1$, the two $(m, m)$ indecomposable nilpotent types —
$(f = \mathrm{id}, g = J_m)$ vs $(f = J_m, g = \mathrm{id})$ — are non-isomorphic (`IsEmpty
NilpotentPairIso`), since one has $f$ bijective and the other has $f$ non-injective ($J_m e_{m-1}
= 0$). -/
theorem isEmpty_nilpotentPairIso_standardBalanced_swap (K : Type*) [Field K] {m : ℕ}
    (hm : 1 ≤ m) :
    IsEmpty (NilpotentPairIso (LinearMap.id : (Fin m → K) →ₗ[K] (Fin m → K))
      (standardShift K m) (standardShift K m) (LinearMap.id : (Fin m → K) →ₗ[K] (Fin m → K))) := by
  refine ⟨fun ⟨⟨eV, eW⟩, hf, _⟩ ↦ ?_⟩
  let x₀ : Fin m → K := fun i ↦ if (i : ℕ) = m - 1 then 1 else 0
  have hx₀ : x₀ ≠ 0 := by
    intro h0
    have hval := congrFun h0 ⟨m - 1, by omega⟩
    simp [x₀] at hval
  have hker : standardShift K m x₀ = 0 := by
    ext i
    dsimp [standardShift, x₀]
    split_ifs with h0 heq
    · exfalso; omega
    · rfl
    · rfl
  have hcomp := LinearMap.congr_fun hf (eV.symm x₀)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    LinearMap.id_apply] at hcomp
  rw [hker] at hcomp
  have hx₀_eq : eV.symm x₀ = 0 := eW.injective (hcomp.symm.trans (map_zero eW).symm)
  exact hx₀ (by simpa using congrArg eV hx₀_eq)

/-- The canonical $(m, m)$ pair `(LinearMap.id, standardShift K m)` is nilpotent. -/
theorem isNilpotentPair_id_standardShift (K : Type*) [Field K] (m : ℕ) :
    IsNilpotentPair (LinearMap.id : (Fin m → K) →ₗ[K] (Fin m → K)) (standardShift K m) :=
  (isNilpotentPair_def _ _).mpr (by simpa using isNilpotent_standardShift K m)

/-- The swapped canonical $(m, m)$ pair `(standardShift K m, LinearMap.id)` is nilpotent. -/
theorem isNilpotentPair_standardShift_id (K : Type*) [Field K] (m : ℕ) :
    IsNilpotentPair (standardShift K m) (LinearMap.id : (Fin m → K) →ₗ[K] (Fin m → K)) :=
  isNilpotentPair_comm.mp (isNilpotentPair_id_standardShift K m)

private lemma standardShift_pow_single_zero (K : Type*) [Field K] {m : ℕ} (hm : 0 < m)
    {k : ℕ} (hk : k < m) :
    ((standardShift K m ^ k) (Pi.single ⟨0, hm⟩ 1)) = Pi.single ⟨k, hk⟩ 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ']
    change standardShift K m ((standardShift K m ^ k) (Pi.single ⟨0, hm⟩ 1)) =
      Pi.single ⟨k + 1, hk⟩ 1
    rw [ih (Nat.lt_of_succ_lt hk)]
    ext i
    dsimp only [standardShift, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with h0
    · simp only [Pi.single_apply, Fin.ext_iff]
      split_ifs <;> first | rfl | (exfalso; omega)
    · simp only [Pi.single_apply, Fin.ext_iff]
      split_ifs with h2
      · exfalso; omega
      · rfl

/-- The canonical $(m, m)$ pair `(LinearMap.id, standardShift K m)` is indecomposable for all
$m \ge 1$. -/
theorem isIndecomposableNilpotentPair_id_standardShift (K : Type*) [Field K] {m : ℕ}
    (hm : 1 ≤ m) :
    IsIndecomposableNilpotentPair
      (LinearMap.id : (Fin m → K) →ₗ[K] (Fin m → K)) (standardShift K m) := by
  let v₀ : Fin m → K := Pi.single ⟨0, hm⟩ 1
  have hv₀ : v₀ ≠ 0 := fun h0 ↦ by simpa [v₀] using congrFun h0 ⟨0, hm⟩
  have htopU : cyclicSubspace
      ((standardShift K m).comp (LinearMap.id : (Fin m → K) →ₗ[K] (Fin m → K))) v₀ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = ∑ i : Fin m, x i • Pi.single i (1 : K) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hx]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    rw [← standardShift_pow_single_zero K hm i.isLt]
    simpa [LinearMap.comp_id] using pow_apply_mem_cyclicSubspace (standardShift K m) v₀ i
  have htopW : cyclicSubspace
      ((LinearMap.id : (Fin m → K) →ₗ[K] (Fin m → K)).comp (standardShift K m))
      ((LinearMap.id : (Fin m → K) →ₗ[K] (Fin m → K)) v₀) = ⊤ := by
    simpa [LinearMap.id_comp, LinearMap.comp_id] using htopU
  exact isIndecomposable_of_cyclic_generator LinearMap.id (standardShift K m)
    (isNilpotentPair_id_standardShift K m) v₀ hv₀ htopU htopW

/-- The swapped canonical $(m, m)$ pair `(standardShift K m, LinearMap.id)` is indecomposable for
all $m \ge 1$. -/
theorem isIndecomposableNilpotentPair_standardShift_id (K : Type*) [Field K] {m : ℕ}
    (hm : 1 ≤ m) :
    IsIndecomposableNilpotentPair
      (standardShift K m) (LinearMap.id : (Fin m → K) →ₗ[K] (Fin m → K)) :=
  (isIndecomposableNilpotentPair_swap _ _).mp
    (isIndecomposableNilpotentPair_id_standardShift K hm)

/-- Canonical $(m + 1, m)$ forward map `Fin (m + 1) → K` to `Fin m → K`, projecting out the
last coordinate (`e_i ↦ e_i` for `i < m` and `e_m ↦ 0`). -/
@[expose] def standardUnbalancedLeftF (K : Type*) [Semiring K] (m : ℕ) :
    (Fin (m + 1) → K) →ₗ[K] (Fin m → K) where
  toFun x i := x i.castSucc
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Canonical $(m + 1, m)$ backward map `Fin m → K` to `Fin (m + 1) → K`, shifting each
coordinate up by one (`e_i ↦ e_{i + 1}`). -/
@[expose] def standardUnbalancedLeftG (K : Type*) [Semiring K] (m : ℕ) :
    (Fin m → K) →ₗ[K] (Fin (m + 1) → K) where
  toFun y j := if h : 0 < (j : ℕ) then y ⟨j - 1, by omega⟩ else 0
  map_add' x y := by ext j; dsimp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c x := by ext j; dsimp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

/-- Evaluation of `standardUnbalancedLeftF` at `i : Fin m`. -/
@[simp, grind =]
theorem standardUnbalancedLeftF_apply {K : Type*} [Semiring K] {m : ℕ}
    (x : Fin (m + 1) → K) (i : Fin m) :
    standardUnbalancedLeftF K m x i = x i.castSucc := rfl

/-- Evaluation of `standardUnbalancedLeftG` at index `0`. -/
@[simp, grind =]
theorem standardUnbalancedLeftG_apply_zero {K : Type*} [Semiring K] {m : ℕ}
    (y : Fin m → K) :
    standardUnbalancedLeftG K m y 0 = 0 := rfl

/-- Evaluation of `standardUnbalancedLeftG` at successor index `i.succ`. -/
@[simp, grind =]
theorem standardUnbalancedLeftG_apply_succ {K : Type*} [Semiring K] {m : ℕ}
    (y : Fin m → K) (i : Fin m) :
    standardUnbalancedLeftG K m y i.succ = y i := rfl

private lemma standardUnbalancedLeft_comp_eq_shift (K : Type*) [Semiring K] (m : ℕ) :
    (standardUnbalancedLeftG K m).comp (standardUnbalancedLeftF K m) = standardShift K (m + 1) := by
  ext x j; rfl

/-- The canonical $(m + 1, m)$ pair `(standardUnbalancedLeftF K m, standardUnbalancedLeftG K m)`
is nilpotent for all $m \in \mathbb{N}$. -/
theorem isNilpotentPair_standardUnbalancedLeft (K : Type*) [Field K] (m : ℕ) :
    IsNilpotentPair (standardUnbalancedLeftF K m) (standardUnbalancedLeftG K m) := by
  rw [isNilpotentPair_def, standardUnbalancedLeft_comp_eq_shift]
  exact isNilpotent_standardShift K (m + 1)

/-- The canonical $(m, m + 1)$ pair `(standardUnbalancedLeftG K m, standardUnbalancedLeftF K m)`
is nilpotent for all $m \in \mathbb{N}$. -/
theorem isNilpotentPair_standardUnbalancedRight (K : Type*) [Field K] (m : ℕ) :
    IsNilpotentPair (standardUnbalancedLeftG K m) (standardUnbalancedLeftF K m) :=
  isNilpotentPair_comm.mp (isNilpotentPair_standardUnbalancedLeft K m)

/-- The canonical $(m + 1, m)$ pair `(standardUnbalancedLeftF K m, standardUnbalancedLeftG K m)`
is indecomposable for all $m \in \mathbb{N}$ (including $m = 0$). -/
theorem isIndecomposableNilpotentPair_standardUnbalancedLeft (K : Type*) [Field K] (m : ℕ) :
    IsIndecomposableNilpotentPair (standardUnbalancedLeftF K m) (standardUnbalancedLeftG K m) := by
  let v₀ : Fin (m + 1) → K := Pi.single ⟨0, Nat.succ_pos m⟩ 1
  have hv₀ : v₀ ≠ 0 := fun h0 ↦ by simpa [v₀] using congrFun h0 ⟨0, Nat.succ_pos m⟩
  have htopU : cyclicSubspace
      ((standardUnbalancedLeftG K m).comp (standardUnbalancedLeftF K m)) v₀ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = ∑ i : Fin (m + 1), x i • Pi.single i (1 : K) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hx]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    rw [standardUnbalancedLeft_comp_eq_shift,
      ← standardShift_pow_single_zero K (Nat.succ_pos m) i.isLt]
    exact pow_apply_mem_cyclicSubspace _ v₀ i
  have htopW : cyclicSubspace
      ((standardUnbalancedLeftF K m).comp (standardUnbalancedLeftG K m))
      (standardUnbalancedLeftF K m v₀) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : y = ∑ i : Fin m, y i • Pi.single i (1 : K) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hy]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    have hmem : Pi.single i (1 : K) =
        standardUnbalancedLeftF K m (Pi.single i.castSucc (1 : K)) := by
      ext j; simp [standardUnbalancedLeftF_apply, Pi.single_apply]
    have hsingle : (Pi.single ⟨(i : ℕ), Nat.lt_succ_of_lt i.isLt⟩ (1 : K) : Fin (m + 1) → K) =
        Pi.single i.castSucc 1 := rfl
    rw [hmem, ← hsingle,
      ← standardShift_pow_single_zero K (Nat.succ_pos m) (Nat.lt_succ_of_lt i.isLt),
      ← standardUnbalancedLeft_comp_eq_shift]
    have hpow_comm :
        standardUnbalancedLeftF K m
          (((standardUnbalancedLeftG K m).comp (standardUnbalancedLeftF K m) ^ (i : ℕ)) v₀) =
          (((standardUnbalancedLeftF K m).comp (standardUnbalancedLeftG K m) ^ (i : ℕ))
            (standardUnbalancedLeftF K m v₀)) :=
      LinearMap.congr_fun (comp_pow_comp (standardUnbalancedLeftF K m)
        (standardUnbalancedLeftG K m) i) v₀
    rw [hpow_comm]
    exact pow_apply_mem_cyclicSubspace _ (standardUnbalancedLeftF K m v₀) i
  exact isIndecomposable_of_cyclic_generator (standardUnbalancedLeftF K m)
    (standardUnbalancedLeftG K m) (isNilpotentPair_standardUnbalancedLeft K m) v₀ hv₀ htopU htopW

/-- The canonical $(m, m + 1)$ pair `(standardUnbalancedLeftG K m, standardUnbalancedLeftF K m)`
is indecomposable for all $m \in \mathbb{N}$ (including $m = 0$). -/
theorem isIndecomposableNilpotentPair_standardUnbalancedRight (K : Type*) [Field K] (m : ℕ) :
    IsIndecomposableNilpotentPair (standardUnbalancedLeftG K m) (standardUnbalancedLeftF K m) :=
  (isIndecomposableNilpotentPair_swap _ _).mp
    (isIndecomposableNilpotentPair_standardUnbalancedLeft K m)

section SplittingLemmaAndClassification

private lemma exists_extend_dual_last {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
    {S : Module.End K X} (hS : IsNilpotent S) (x : X) {n : ℕ}
    (hn : nilpotencyLength S x = n) (hn_pos : 0 < n) :
    ∃ ℓ : X →ₗ[K] K, ∀ r : ℕ, ℓ ((S ^ r) x) = if r = n - 1 then 1 else 0 := by
  let b := cyclicBasis S hS x
  let ℓ₀ : cyclicSubspace S x →ₗ[K] K := b.constr K fun i ↦ if (i : ℕ) = n - 1 then 1 else 0
  obtain ⟨ℓ, hℓ⟩ := ℓ₀.exists_extend
  refine ⟨ℓ, fun r ↦ ?_⟩
  by_cases hr : r < n
  · have hr' : r < nilpotencyLength S x := hn ▸ hr
    have hmem : (S ^ r) x = ((b ⟨r, hr'⟩ : cyclicSubspace S x) : X) := by
      rw [coe_cyclicBasis_apply]
    have h1 : ℓ ((b ⟨r, hr'⟩ : cyclicSubspace S x) : X) = ℓ₀ (b ⟨r, hr'⟩) := by
      simpa using LinearMap.congr_fun hℓ (b ⟨r, hr'⟩)
    rw [hmem, h1]
    exact Module.Basis.constr_basis b _ _ _
  · rw [pow_eq_zero_of_ge_nilpotencyLength_ic hS x (by rw [hn]; exact le_of_not_gt hr),
      map_zero]
    split_ifs with heq
    · exfalso; omega
    · rfl

private lemma cyclic_proj_id {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
    {S : Module.End K X} (hS : IsNilpotent S) (x : X) {n : ℕ}
    (hn : nilpotencyLength S x = n) (c : Fin n → (X →ₗ[K] K))
    (hc : ∀ k j : Fin n, c k ((S ^ (j : ℕ)) x) = if k = j then 1 else 0) :
    ∀ z ∈ cyclicSubspace S x,
      ((∑ k : Fin n, (c k).smulRight
        (⟨(S ^ (k : ℕ)) x, pow_apply_mem_cyclicSubspace S x k⟩ : cyclicSubspace S x)) z : X) =
        z := by
  intro z hz
  have hsp : cyclicSubspace S x =
      Submodule.span K (Set.range fun j : Fin n ↦ (S ^ (j : ℕ)) x) := by
    rw [cyclicSubspace_eq_span_fin_ic hS x, hn]
  rw [hsp, Submodule.mem_span_range_iff_exists_fun] at hz
  obtain ⟨d, rfl⟩ := hz
  let e : Fin n → cyclicSubspace S x := fun k ↦
    ⟨(S ^ (k : ℕ)) x, pow_apply_mem_cyclicSubspace S x k⟩
  have hbasis : ∀ j : Fin n,
      ((∑ k : Fin n, (c k).smulRight (e k)) ((S ^ (j : ℕ)) x) : X) = (S ^ (j : ℕ)) x := fun j ↦ by
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply,
      Submodule.coe_sum, SetLike.val_smul]
    have hsum : (∑ k : Fin n, c k ((S ^ (j : ℕ)) x) • (S ^ (k : ℕ)) x) =
        ∑ k : Fin n, if k = j then (S ^ (j : ℕ)) x else 0 :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [hc k j]; split_ifs with h <;> simp [h]
    change (∑ k : Fin n, c k ((S ^ (j : ℕ)) x) • (S ^ (k : ℕ)) x) = (S ^ (j : ℕ)) x
    rw [hsum, Finset.sum_ite_eq']; simp
  simp only [map_sum, map_smul, Submodule.coe_sum, SetLike.val_smul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hbasis j]

private lemma compl_ker_of_proj_eq {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    {U₁ : Submodule K V} {W₁ : Submodule K W}
    (Φ : V →ₗ[K] U₁) (Ψ : W →ₗ[K] W₁)
    (hΦ : ∀ x ∈ U₁, (Φ x : V) = x) (hΨ : ∀ y ∈ W₁, (Ψ y : W) = y)
    (hf : ∀ x : V, (Ψ (f x) : W) = f (Φ x : V))
    (hg : ∀ y : W, (Φ (g y) : V) = g (Ψ y : W)) :
    ∃ (V₂ : Submodule K V) (W₂ : Submodule K W),
      IsCompl U₁ V₂ ∧ IsCompl W₁ W₂ ∧ (∀ x ∈ V₂, f x ∈ W₂) ∧ (∀ y ∈ W₂, g y ∈ V₂) := by
  refine ⟨LinearMap.ker Φ, LinearMap.ker Ψ,
    LinearMap.isCompl_of_proj (fun x ↦ Subtype.ext (hΦ x.1 x.2)),
    LinearMap.isCompl_of_proj (fun y ↦ Subtype.ext (hΨ y.1 y.2)),
    fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · rw [LinearMap.mem_ker] at hx ⊢
    have hfx := hf x; rw [hx] at hfx
    simp only [ZeroMemClass.coe_zero, map_zero] at hfx
    exact Subtype.ext hfx
  · rw [LinearMap.mem_ker] at hy ⊢
    have hgy := hg y; rw [hy] at hgy
    simp only [ZeroMemClass.coe_zero, map_zero] at hgy
    exact Subtype.ext hgy

private lemma exists_cyclic_summand_left_of_maximal_length {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (g : W →ₗ[K] V) (h : IsNilpotentPair f g)
    (v : V) (hv0 : v ≠ 0)
    (hlen : (nilpotencyLength (g.comp f) v = nilpotencyLength (f.comp g) (f v) ∧
        ∀ y : W, nilpotencyLength (f.comp g) y ≤ nilpotencyLength (g.comp f) v) ∨
      (nilpotencyLength (f.comp g) (f v) + 1 = nilpotencyLength (g.comp f) v ∧
        ∀ y : W, g (((f.comp g) ^ (nilpotencyLength (g.comp f) v - 1)) y) = 0)) :
    ∃ (V₂ : Submodule K V) (W₂ : Submodule K W),
      IsCompl (cyclicSubspace (g.comp f) v) V₂ ∧
      IsCompl (cyclicSubspace (f.comp g) (f v)) W₂ ∧
      (∀ x ∈ V₂, f x ∈ W₂) ∧ (∀ y ∈ W₂, g y ∈ V₂) := by
  classical
  let T := g.comp f
  let T' := f.comp g
  have hnilT : IsNilpotent T := (isNilpotentPair_def f g).mp h
  have hnilT' : IsNilpotent T' := (isNilpotentPair_def g f).mp (isNilpotentPair_comm.mp h)
  let U₁ := cyclicSubspace T v
  let W₁ := cyclicSubspace T' (f v)
  let a := nilpotencyLength T v
  have ha_pos : 0 < a := (nilpotencyLength_pos_iff hnilT).mpr hv0
  have hcomp_pow : ∀ (k : ℕ) (x : V), f ((T ^ k) x) = (T' ^ k) (f x) := fun k x ↦
    LinearMap.congr_fun (comp_pow_comp f g k) x
  have hcomp_pow' : ∀ (k : ℕ) (y : W), g ((T' ^ k) y) = (T ^ k) (g y) := fun k y ↦
    LinearMap.congr_fun (comp_pow_comp g f k) y
  rcases hlen with ⟨hbal, hWmax⟩ | ⟨hunb, hWzero⟩
  · have hlen_fv : nilpotencyLength T' (f v) = a := hbal.symm
    obtain ⟨η, hη_pow⟩ := exists_extend_dual_last hnilT' (f v) hlen_fv ha_pos
    let Φ : V →ₗ[K] U₁ :=
      ∑ k : Fin a, (η.comp (f.comp (T ^ (a - 1 - (k : ℕ))))).smulRight
        ⟨(T ^ (k : ℕ)) v, pow_apply_mem_cyclicSubspace T v k⟩
    let Ψ : W →ₗ[K] W₁ :=
      ∑ k : Fin a, (η.comp (T' ^ (a - 1 - (k : ℕ)))).smulRight
        ⟨(T' ^ (k : ℕ)) (f v), pow_apply_mem_cyclicSubspace T' (f v) k⟩
    have hΦ_id : ∀ x ∈ U₁, (Φ x : V) = x :=
      cyclic_proj_id hnilT v rfl _ fun k j ↦ by
        simp only [LinearMap.comp_apply]
        rw [show (T ^ (a - 1 - (k : ℕ))) ((T ^ (j : ℕ)) v) =
          (T ^ (a - 1 - (k : ℕ) + (j : ℕ))) v from by rw [pow_add]; rfl, hcomp_pow, hη_pow]
        have hidx : (a - 1 - (k : ℕ) + (j : ℕ) = a - 1) ↔ k = j :=
          ⟨fun heq ↦ Fin.ext (by omega), fun heq ↦ by subst heq; omega⟩
        by_cases hk : k = j
        · subst hk; simp [hidx.mpr rfl]
        · simp [hk, mt hidx.mp hk]
    have hΨ_id : ∀ y ∈ W₁, (Ψ y : W) = y :=
      cyclic_proj_id hnilT' (f v) hlen_fv _ fun k j ↦ by
        simp only [LinearMap.comp_apply]
        rw [show (T' ^ (a - 1 - (k : ℕ))) ((T' ^ (j : ℕ)) (f v)) =
          (T' ^ (a - 1 - (k : ℕ) + (j : ℕ))) (f v) from by rw [pow_add]; rfl, hη_pow]
        have hidx : (a - 1 - (k : ℕ) + (j : ℕ) = a - 1) ↔ k = j :=
          ⟨fun heq ↦ Fin.ext (by omega), fun heq ↦ by subst heq; omega⟩
        by_cases hk : k = j
        · subst hk; simp [hidx.mpr rfl]
        · simp [hk, mt hidx.mp hk]
    have hf_eq : ∀ x : V, (Ψ (f x) : W) = f (Φ x : V) := fun x ↦ by
      simp only [Ψ, Φ, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply,
        LinearMap.comp_apply, Submodule.coe_sum, SetLike.val_smul, map_sum, map_smul]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hcomp_pow, hcomp_pow]
    have hg_eq : ∀ y : W, (Φ (g y) : V) = g (Ψ y : W) := fun y ↦ by
      simp only [Ψ, Φ, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply,
        LinearMap.comp_apply, Submodule.coe_sum, SetLike.val_smul, map_sum, map_smul]
      have hlhs : ∑ k : Fin a,
          η (f ((T ^ (a - 1 - (k : ℕ))) (g y))) • (T ^ (k : ℕ)) v =
          ∑ k : Fin a, η ((T' ^ (a - (k : ℕ))) y) • (T ^ (k : ℕ)) v := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hstep : f ((T ^ (a - 1 - (k : ℕ))) (g y)) = (T' ^ (a - (k : ℕ))) y := by
          rw [hcomp_pow]
          change ((T' ^ (a - 1 - (k : ℕ))) * T') y = (T' ^ (a - (k : ℕ))) y
          rw [← pow_succ, show a - 1 - (k : ℕ) + 1 = a - (k : ℕ) by omega]
        rw [hstep]
      have h0 : η ((T' ^ a) y) • v = 0 := by
        rw [pow_eq_zero_of_ge_nilpotencyLength_ic hnilT' y (hWmax y), map_zero, zero_smul]
      have hrhs : ∑ k : Fin a, η ((T' ^ (a - 1 - (k : ℕ))) y) • g ((T' ^ (k : ℕ)) (f v)) =
          ∑ k : Fin a, η ((T' ^ (a - (k : ℕ))) y) • (T ^ (k : ℕ)) v := by
        have hg_term : ∀ k : Fin a, g ((T' ^ (k : ℕ)) (f v)) = (T ^ ((k : ℕ) + 1)) v := fun k ↦ by
          rw [hcomp_pow', pow_succ, mul_apply_eq_comp]; rfl
        simp_rw [hg_term]
        obtain ⟨k₀, hk₀⟩ := Nat.exists_eq_succ_of_ne_zero ha_pos.ne'
        let eFin : Fin a ≃ Fin (k₀ + 1) := finCongr hk₀
        have he1 : (∑ k : Fin a, η ((T' ^ (a - 1 - (k : ℕ))) y) • (T ^ ((k : ℕ) + 1)) v) =
            ∑ x : Fin (k₀ + 1), η ((T' ^ (a - 1 - (x : ℕ))) y) • (T ^ ((x : ℕ) + 1)) v := by
          rw [← eFin.sum_comp]; rfl
        have he2 : (∑ k : Fin a, η ((T' ^ (a - (k : ℕ))) y) • (T ^ (k : ℕ)) v) =
            ∑ x : Fin (k₀ + 1), η ((T' ^ (a - (x : ℕ))) y) • (T ^ (x : ℕ)) v := by
          rw [← eFin.sum_comp]; rfl
        rw [he1, he2, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
        have hlast_eq : (T ^ (k₀ + 1)) v = 0 := by
          rw [show k₀ + 1 = a from hk₀.symm]; exact pow_nilpotencyLength_apply hnilT v
        change (∑ i : Fin k₀, η ((T' ^ (a - 1 - (i : ℕ))) y) • (T ^ ((i : ℕ) + 1)) v) +
            η ((T' ^ (a - 1 - k₀)) y) • (T ^ (k₀ + 1)) v =
          η ((T' ^ a) y) • v +
            ∑ i : Fin k₀, η ((T' ^ (a - ((i : ℕ) + 1))) y) • (T ^ ((i : ℕ) + 1)) v
        rw [hlast_eq, smul_zero, add_zero, h0, zero_add]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show a - 1 - (i : ℕ) = a - ((i : ℕ) + 1) by omega]
      exact hlhs.trans hrhs.symm
    exact compl_ker_of_proj_eq Φ Ψ hΦ_id hΨ_id hf_eq hg_eq
  · have hlen_v : nilpotencyLength T v = a := rfl
    obtain ⟨ξ, hξ_pow⟩ := exists_extend_dual_last hnilT v hlen_v ha_pos
    have hlen_fv : nilpotencyLength T' (f v) = a - 1 := by
      have : nilpotencyLength (f.comp g) (f v) + 1 = nilpotencyLength (g.comp f) v := hunb
      change nilpotencyLength T' (f v) + 1 = a at this; omega
    let Φ : V →ₗ[K] U₁ :=
      ∑ k : Fin a, (ξ.comp (T ^ (a - 1 - (k : ℕ)))).smulRight
        ⟨(T ^ (k : ℕ)) v, pow_apply_mem_cyclicSubspace T v k⟩
    let Ψ : W →ₗ[K] W₁ :=
      ∑ k : Fin (a - 1), (ξ.comp ((T ^ (a - 2 - (k : ℕ))).comp g)).smulRight
        ⟨(T' ^ (k : ℕ)) (f v), pow_apply_mem_cyclicSubspace T' (f v) k⟩
    have hΦ_id : ∀ x ∈ U₁, (Φ x : V) = x :=
      cyclic_proj_id hnilT v rfl _ fun k j ↦ by
        simp only [LinearMap.comp_apply]
        rw [show (T ^ (a - 1 - (k : ℕ))) ((T ^ (j : ℕ)) v) =
          (T ^ (a - 1 - (k : ℕ) + (j : ℕ))) v from by rw [pow_add]; rfl, hξ_pow]
        have hidx : (a - 1 - (k : ℕ) + (j : ℕ) = a - 1) ↔ k = j :=
          ⟨fun heq ↦ Fin.ext (by omega), fun heq ↦ by subst heq; omega⟩
        by_cases hk : k = j
        · subst hk; simp [hidx.mpr rfl]
        · simp [hk, mt hidx.mp hk]
    have hΨ_id : ∀ y ∈ W₁, (Ψ y : W) = y :=
      cyclic_proj_id hnilT' (f v) hlen_fv _ fun k j ↦ by
        simp only [LinearMap.comp_apply]
        have hg_j : g ((T' ^ (j : ℕ)) (f v)) = (T ^ ((j : ℕ) + 1)) v := by
          rw [hcomp_pow', pow_succ, mul_apply_eq_comp]; rfl
        have hadd_pow : (T ^ (a - 2 - (k : ℕ))) ((T ^ ((j : ℕ) + 1)) v) =
            (T ^ (a - 2 - (k : ℕ) + ((j : ℕ) + 1))) v := by
          rw [← mul_apply_eq_comp, ← pow_add]
        rw [hg_j, hadd_pow, hξ_pow]
        have hklt : (k : ℕ) < a - 1 := k.isLt
        have hjlt : (j : ℕ) < a - 1 := j.isLt
        have hidx : (a - 2 - (k : ℕ) + ((j : ℕ) + 1) = a - 1) ↔ k = j :=
          ⟨fun heq ↦ Fin.ext (by omega), fun heq ↦ by subst heq; omega⟩
        by_cases hk : k = j
        · subst hk; simp [hidx.mpr rfl]
        · simp [hk, mt hidx.mp hk]
    have hf_eq : ∀ x : V, (Ψ (f x) : W) = f (Φ x : V) := fun x ↦ by
      simp only [Ψ, Φ, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply,
        LinearMap.comp_apply, Submodule.coe_sum, SetLike.val_smul, map_sum, map_smul]
      obtain ⟨k₀, hk₀⟩ := Nat.exists_eq_succ_of_ne_zero ha_pos.ne'
      let eFin : Fin a ≃ Fin (k₀ + 1) := finCongr hk₀
      let eFin' : Fin (a - 1) ≃ Fin k₀ := finCongr (by omega)
      have heL :
          (∑ k : Fin (a - 1), ξ ((T ^ (a - 2 - (k : ℕ))) (g (f x))) • (T' ^ (k : ℕ)) (f v)) =
            ∑ i : Fin k₀, ξ ((T ^ (a - 2 - (i : ℕ))) (g (f x))) • (T' ^ (i : ℕ)) (f v) := by
        rw [← eFin'.sum_comp]; rfl
      have heR :
          (∑ k : Fin a, ξ ((T ^ (a - 1 - (k : ℕ))) x) • f ((T ^ (k : ℕ)) v)) =
            ∑ i : Fin (k₀ + 1), ξ ((T ^ (a - 1 - (i : ℕ))) x) • f ((T ^ (i : ℕ)) v) := by
        rw [← eFin.sum_comp]; rfl
      rw [heL, heR, Fin.sum_univ_castSucc]
      have hlast_f : f ((T ^ k₀) v) = 0 := by
        rw [hcomp_pow]; exact pow_eq_zero_of_ge_nilpotencyLength_ic hnilT' (f v) (by omega)
      change (∑ i : Fin k₀, ξ ((T ^ (a - 2 - (i : ℕ))) (g (f x))) • (T' ^ (i : ℕ)) (f v)) =
        (∑ i : Fin k₀, ξ ((T ^ (a - 1 - (i : ℕ))) x) • f ((T ^ (i : ℕ)) v)) +
          ξ ((T ^ (a - 1 - k₀)) x) • f ((T ^ k₀) v)
      rw [hlast_f, smul_zero, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show a - 2 - (i : ℕ) = k₀ - 1 - (i : ℕ) by omega,
        show a - 1 - (i : ℕ) = k₀ - (i : ℕ) by omega]
      have hT_step : (T ^ (k₀ - 1 - (i : ℕ))) (g (f x)) = (T ^ (k₀ - (i : ℕ))) x := by
        change ((T ^ (k₀ - 1 - (i : ℕ))) * T) x = (T ^ (k₀ - (i : ℕ))) x
        rw [← pow_succ, show k₀ - 1 - (i : ℕ) + 1 = k₀ - (i : ℕ) by omega]
      rw [hT_step, hcomp_pow]
    have hg_eq : ∀ y : W, (Φ (g y) : V) = g (Ψ y : W) := fun y ↦ by
      simp only [Ψ, Φ, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply,
        LinearMap.comp_apply, Submodule.coe_sum, SetLike.val_smul, map_sum, map_smul]
      obtain ⟨k₀, hk₀⟩ := Nat.exists_eq_succ_of_ne_zero ha_pos.ne'
      let eFin : Fin a ≃ Fin (k₀ + 1) := finCongr hk₀
      let eFin' : Fin (a - 1) ≃ Fin k₀ := finCongr (by omega)
      have heL :
          (∑ k : Fin a, ξ ((T ^ (a - 1 - (k : ℕ))) (g y)) • (T ^ (k : ℕ)) v) =
            ∑ i : Fin (k₀ + 1), ξ ((T ^ (a - 1 - (i : ℕ))) (g y)) • (T ^ (i : ℕ)) v := by
        rw [← eFin.sum_comp]; rfl
      have heR :
          (∑ k : Fin (a - 1), ξ ((T ^ (a - 2 - (k : ℕ))) (g y)) • g ((T' ^ (k : ℕ)) (f v))) =
            ∑ i : Fin k₀, ξ ((T ^ (a - 2 - (i : ℕ))) (g y)) • g ((T' ^ (i : ℕ)) (f v)) := by
        rw [← eFin'.sum_comp]; rfl
      rw [heL, heR, Fin.sum_univ_succ]
      have h0 : ξ ((T ^ (a - 1)) (g y)) • v = 0 := by
        rw [← hcomp_pow', hWzero y, map_zero, zero_smul]
      change ξ ((T ^ (a - 1)) (g y)) • v +
          ∑ i : Fin k₀, ξ ((T ^ (a - 1 - ((i : ℕ) + 1))) (g y)) • (T ^ ((i : ℕ) + 1)) v =
        ∑ i : Fin k₀, ξ ((T ^ (a - 2 - (i : ℕ))) (g y)) • g ((T' ^ (i : ℕ)) (f v))
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show a - 1 - ((i : ℕ) + 1) = a - 2 - (i : ℕ) by omega, hcomp_pow', pow_succ,
        mul_apply_eq_comp]
      rfl
    exact compl_ker_of_proj_eq Φ Ψ hΦ_id hΨ_id hf_eq hg_eq

private lemma exists_max_nilpotencyLength {K U : Type*} [Field K] [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] (T : Module.End K U) (hT : IsNilpotent T) :
    ∃ u : U, ∀ x : U, nilpotencyLength T x ≤ nilpotencyLength T u := by
  have hbnd : ∀ x : U, nilpotencyLength T x ≤ Module.finrank K U := fun x ↦ by
    rw [← finrank_cyclicSubspace hT x]
    exact Submodule.finrank_le _
  let S : Set ℕ := Set.range (nilpotencyLength T)
  have hS_ne : S.Nonempty := Set.range_nonempty _
  have hS_bdd : BddAbove S := ⟨Module.finrank K U, by rintro _ ⟨x, rfl⟩; exact hbnd x⟩
  obtain ⟨u, hu⟩ := Nat.sSup_mem hS_ne hS_bdd
  refine ⟨u, fun x ↦ ?_⟩
  rw [hu]
  exact le_csSup hS_bdd ⟨x, rfl⟩

/-- **Classification of finite-dimensional indecomposable nilpotent pairs**:
every finite-dimensional indecomposable nilpotent pair $(f, g)$ on $(V, W)$ is a cyclic pair —
either $(V, W) = (T[v], T'[fv])$ for some $v \ne 0$ (which is balanced of type $(m, m)$ or
unbalanced of type $(m, m - 1)$), or $(V, W) = (T[gw], T'[w])$ for some $w \ne 0$ (which is
balanced of type $(m, m)$ or unbalanced of type $(m - 1, m)$). -/
theorem exists_cyclic_of_isIndecomposable {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {f : V →ₗ[K] W} {g : W →ₗ[K] V} (hnil : IsNilpotentPair f g)
    (hind : IsIndecomposableNilpotentPair f g) :
    (∃ v : V, v ≠ 0 ∧ cyclicSubspace (g.comp f) v = ⊤ ∧ cyclicSubspace (f.comp g) (f v) = ⊤) ∨
      (∃ w : W, w ≠ 0 ∧ cyclicSubspace (f.comp g) w = ⊤ ∧ cyclicSubspace (g.comp f) (g w) = ⊤) := by
  classical
  have hnilT : IsNilpotent (g.comp f) := (isNilpotentPair_def f g).mp hnil
  have hnilT' : IsNilpotent (f.comp g) :=
    (isNilpotentPair_def g f).mp (isNilpotentPair_comm.mp hnil)
  obtain ⟨v, hvmax⟩ := exists_max_nilpotencyLength (g.comp f) hnilT
  obtain ⟨w, hwmax⟩ := exists_max_nilpotencyLength (f.comp g) hnilT'
  by_cases hcmp : nilpotencyLength (f.comp g) w < nilpotencyLength (g.comp f) v
  · have hv0 : v ≠ 0 := by
      intro hv_zero
      subst hv_zero
      rw [nilpotencyLength_zero] at hcmp
      omega
    have hsplit : (nilpotencyLength (g.comp f) v = nilpotencyLength (f.comp g) (f v) ∧
        ∀ y : W, nilpotencyLength (f.comp g) y ≤ nilpotencyLength (g.comp f) v) ∨
        (nilpotencyLength (f.comp g) (f v) + 1 = nilpotencyLength (g.comp f) v ∧
          ∀ y : W, g (((f.comp g) ^ (nilpotencyLength (g.comp f) v - 1)) y) = 0) := by
      rcases isBalanced_or_isUnbalanced hnil v with hbal | hunb
      · exact Or.inl ⟨(isBalanced_iff_nilpotencyLength_eq hnil v).mp hbal,
          fun y ↦ (hwmax y).trans hcmp.le⟩
      · exact Or.inr ⟨(isUnbalanced_iff_nilpotencyLength_succ_eq hnil v).mp hunb, fun y ↦ by
          have hy : nilpotencyLength (f.comp g) y ≤ nilpotencyLength (g.comp f) v - 1 := by
            have := hwmax y; omega
          rw [pow_eq_zero_of_ge_nilpotencyLength_ic hnilT' y hy, map_zero]⟩
    obtain ⟨V₂, W₂, hV, hW, hf₂, hg₂⟩ :=
      exists_cyclic_summand_left_of_maximal_length f g hnil v hv0 hsplit
    have hmaps := mapsTo_cyclicSubspace_left f g v
    rcases hind.2 (cyclicSubspace (g.comp f) v) V₂ (cyclicSubspace (f.comp g) (f v)) W₂
        hV hW hmaps.1 hmaps.2 hf₂ hg₂ with ⟨hU1, _⟩ | ⟨hV2, hW2⟩
    · exfalso
      exact hv0 (by simpa [hU1] using mem_cyclicSubspace_self (g.comp f) v)
    · refine Or.inl ⟨v, hv0, ?_, ?_⟩
      · exact eq_top_of_isCompl_bot (hV2 ▸ hV)
      · exact eq_top_of_isCompl_bot (hW2 ▸ hW)
  · push Not at hcmp
    have hw0 : w ≠ 0 := by
      intro hw_zero
      subst hw_zero
      rw [nilpotencyLength_zero] at hcmp hwmax
      have hsubV : Subsingleton V := ⟨fun a b ↦ by
        have ha : nilpotencyLength (g.comp f) a = 0 := Nat.le_zero.mp ((hvmax a).trans hcmp)
        have hb : nilpotencyLength (g.comp f) b = 0 := Nat.le_zero.mp ((hvmax b).trans hcmp)
        rw [(nilpotencyLength_eq_zero_iff hnilT).mp ha,
          (nilpotencyLength_eq_zero_iff hnilT).mp hb]⟩
      have hsubW : Subsingleton W := ⟨fun a b ↦ by
        have ha : nilpotencyLength (f.comp g) a = 0 := Nat.le_zero.mp (hwmax a)
        have hb : nilpotencyLength (f.comp g) b = 0 := Nat.le_zero.mp (hwmax b)
        rw [(nilpotencyLength_eq_zero_iff hnilT').mp ha,
          (nilpotencyLength_eq_zero_iff hnilT').mp hb]⟩
      exact hind.1 ⟨hsubV, hsubW⟩
    rcases eq_or_lt_of_le hcmp with htie | hgt
    · by_cases hexV : ∃ v' : V, nilpotencyLength (g.comp f) v' = nilpotencyLength (g.comp f) v ∧
          IsBalanced f g v'
      · obtain ⟨v', hv'len, hbalV⟩ := hexV
        have hv'0 : v' ≠ 0 := fun hz ↦ by
          rw [hz, nilpotencyLength_zero] at hv'len
          exact hw0 ((nilpotencyLength_eq_zero_iff hnilT').mp (htie.symm.trans hv'len.symm))
        have hsplit : (nilpotencyLength (g.comp f) v' = nilpotencyLength (f.comp g) (f v') ∧
            ∀ y : W, nilpotencyLength (f.comp g) y ≤ nilpotencyLength (g.comp f) v') ∨
            (nilpotencyLength (f.comp g) (f v') + 1 = nilpotencyLength (g.comp f) v' ∧
              ∀ y : W, g (((f.comp g) ^ (nilpotencyLength (g.comp f) v' - 1)) y) = 0) :=
          Or.inl ⟨(isBalanced_iff_nilpotencyLength_eq hnil v').mp hbalV,
            fun y ↦ (hwmax y).trans (htie.symm.trans hv'len.symm).le⟩
        obtain ⟨V₂, W₂, hV, hW, hf₂, hg₂⟩ :=
          exists_cyclic_summand_left_of_maximal_length f g hnil v' hv'0 hsplit
        have hmaps := mapsTo_cyclicSubspace_left f g v'
        rcases hind.2 (cyclicSubspace (g.comp f) v') V₂ (cyclicSubspace (f.comp g) (f v')) W₂
            hV hW hmaps.1 hmaps.2 hf₂ hg₂ with ⟨hU1, _⟩ | ⟨hV2, hW2⟩
        · exfalso
          exact hv'0 (by simpa [hU1] using mem_cyclicSubspace_self (g.comp f) v')
        · refine Or.inl ⟨v', hv'0, ?_, ?_⟩
          · exact eq_top_of_isCompl_bot (hV2 ▸ hV)
          · exact eq_top_of_isCompl_bot (hW2 ▸ hW)
      · by_cases hexW : ∃ w' : W, nilpotencyLength (f.comp g) w' = nilpotencyLength (f.comp g) w ∧
            IsBalanced g f w'
        · obtain ⟨w', hw'len, hbalW⟩ := hexW
          have hw'0 : w' ≠ 0 := fun hz ↦ by
            rw [hz, nilpotencyLength_zero] at hw'len
            exact hw0 ((nilpotencyLength_eq_zero_iff hnilT').mp hw'len.symm)
          have hlenW : (nilpotencyLength (f.comp g) w' = nilpotencyLength (g.comp f) (g w') ∧
              ∀ x : V, nilpotencyLength (g.comp f) x ≤ nilpotencyLength (f.comp g) w') ∨
              (nilpotencyLength (g.comp f) (g w') + 1 = nilpotencyLength (f.comp g) w' ∧
                ∀ x : V, f (((g.comp f) ^ (nilpotencyLength (f.comp g) w' - 1)) x) = 0) :=
            Or.inl ⟨(isBalanced_iff_nilpotencyLength_eq (isNilpotentPair_comm.mp hnil) w').mp
              hbalW, fun x ↦ (hvmax x).trans (htie.trans hw'len.symm).le⟩
          obtain ⟨W₂, V₂, hW, hV, hg₂, hf₂⟩ :=
            exists_cyclic_summand_left_of_maximal_length g f (isNilpotentPair_comm.mp hnil)
              w' hw'0 hlenW
          have hmaps := mapsTo_cyclicSubspace_left g f w'
          rcases hind.2 (cyclicSubspace (g.comp f) (g w')) V₂ (cyclicSubspace (f.comp g) w') W₂
              hV hW hmaps.2 hmaps.1 hf₂ hg₂ with ⟨_, hW1⟩ | ⟨hV2, hW2⟩
          · exfalso
            exact hw'0 (by simpa [hW1] using mem_cyclicSubspace_self (f.comp g) w')
          · refine Or.inr ⟨w', hw'0, ?_, ?_⟩
            · exact eq_top_of_isCompl_bot (hW2 ▸ hW)
            · exact eq_top_of_isCompl_bot (hV2 ▸ hV)
        · push Not at hexV hexW
          have hv0 : v ≠ 0 := fun hz ↦ by
            rw [hz, nilpotencyLength_zero] at htie
            exact hw0 ((nilpotencyLength_eq_zero_iff hnilT').mp htie.symm)
          have hunbV : IsUnbalanced f g v :=
            (not_isBalanced_iff_isUnbalanced hnil).mp (hexV v rfl)
          have hWzero : ∀ y : W,
              g (((f.comp g) ^ (nilpotencyLength (g.comp f) v - 1)) y) = 0 := fun y ↦ by
            rcases lt_or_eq_of_le (hwmax y) with hlt | heq
            · rw [pow_eq_zero_of_ge_nilpotencyLength_ic hnilT' y (by omega), map_zero]
            · have hunbY : IsUnbalanced g f y :=
                (not_isBalanced_iff_isUnbalanced (isNilpotentPair_comm.mp hnil)).mp (hexW y heq)
              have hpred := (isUnbalanced_iff_apply_pow_pred_eq_zero
                (isNilpotentPair_comm.mp hnil) y).mp hunbY
              rw [heq, ← htie] at hpred
              exact hpred.2
          have hsplit : (nilpotencyLength (g.comp f) v = nilpotencyLength (f.comp g) (f v) ∧
              ∀ y : W, nilpotencyLength (f.comp g) y ≤ nilpotencyLength (g.comp f) v) ∨
              (nilpotencyLength (f.comp g) (f v) + 1 = nilpotencyLength (g.comp f) v ∧
                ∀ y : W, g (((f.comp g) ^ (nilpotencyLength (g.comp f) v - 1)) y) = 0) :=
            Or.inr ⟨(isUnbalanced_iff_nilpotencyLength_succ_eq hnil v).mp hunbV, hWzero⟩
          obtain ⟨V₂, W₂, hV, hW, hf₂, hg₂⟩ :=
            exists_cyclic_summand_left_of_maximal_length f g hnil v hv0 hsplit
          have hmaps := mapsTo_cyclicSubspace_left f g v
          rcases hind.2 (cyclicSubspace (g.comp f) v) V₂ (cyclicSubspace (f.comp g) (f v)) W₂
              hV hW hmaps.1 hmaps.2 hf₂ hg₂ with ⟨hU1, _⟩ | ⟨hV2, hW2⟩
          · exfalso
            exact hv0 (by simpa [hU1] using mem_cyclicSubspace_self (g.comp f) v)
          · refine Or.inl ⟨v, hv0, ?_, ?_⟩
            · exact eq_top_of_isCompl_bot (hV2 ▸ hV)
            · exact eq_top_of_isCompl_bot (hW2 ▸ hW)
    · have hVzero : ∀ x : V,
          f (((g.comp f) ^ (nilpotencyLength (f.comp g) w - 1)) x) = 0 := fun x ↦ by
        have hx : nilpotencyLength (g.comp f) x ≤ nilpotencyLength (f.comp g) w - 1 := by
          have := hvmax x; omega
        rw [pow_eq_zero_of_ge_nilpotencyLength_ic hnilT x hx, map_zero]
      have hlenW : (nilpotencyLength (f.comp g) w = nilpotencyLength (g.comp f) (g w) ∧
          ∀ x : V, nilpotencyLength (g.comp f) x ≤ nilpotencyLength (f.comp g) w) ∨
          (nilpotencyLength (g.comp f) (g w) + 1 = nilpotencyLength (f.comp g) w ∧
            ∀ x : V, f (((g.comp f) ^ (nilpotencyLength (f.comp g) w - 1)) x) = 0) := by
        rcases isBalanced_or_isUnbalanced (isNilpotentPair_comm.mp hnil) w with hbal | hunb
        · exact Or.inl ⟨(isBalanced_iff_nilpotencyLength_eq (isNilpotentPair_comm.mp hnil) w).mp
            hbal, fun x ↦ (hvmax x).trans hgt.le⟩
        · exact Or.inr ⟨(isUnbalanced_iff_nilpotencyLength_succ_eq
            (isNilpotentPair_comm.mp hnil) w).mp hunb, hVzero⟩
      obtain ⟨W₂, V₂, hW, hV, hg₂, hf₂⟩ :=
        exists_cyclic_summand_left_of_maximal_length g f
          (isNilpotentPair_comm.mp hnil) w hw0 hlenW
      have hmaps := mapsTo_cyclicSubspace_left g f w
      rcases hind.2 (cyclicSubspace (g.comp f) (g w)) V₂ (cyclicSubspace (f.comp g) w) W₂
          hV hW hmaps.2 hmaps.1 hf₂ hg₂ with ⟨_, hW1⟩ | ⟨hV2, hW2⟩
      · exfalso
        exact hw0 (by simpa [hW1] using mem_cyclicSubspace_self (f.comp g) w)
      · refine Or.inr ⟨w, hw0, ?_, ?_⟩
        · exact eq_top_of_isCompl_bot (hW2 ▸ hW)
        · exact eq_top_of_isCompl_bot (hV2 ▸ hV)

/-- Dimension constraint for indecomposable nilpotent pairs: every finite-dimensional
indecomposable nilpotent pair satisfies $|\dim_K V - \dim_K W| \le 1$ (specifically,
$\dim_K V \le \dim_K W + 1$ and $\dim_K W \le \dim_K V + 1$). -/
theorem finrank_sub_finrank_abs_le_one_of_isIndecomposable {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {f : V →ₗ[K] W} {g : W →ₗ[K] V} (hnil : IsNilpotentPair f g)
    (hind : IsIndecomposableNilpotentPair f g) :
    Module.finrank K V ≤ Module.finrank K W + 1 ∧
      Module.finrank K W ≤ Module.finrank K V + 1 := by
  have hnilT : IsNilpotent (g.comp f) := (isNilpotentPair_def f g).mp hnil
  have hnilT' : IsNilpotent (f.comp g) :=
    (isNilpotentPair_def g f).mp (isNilpotentPair_comm.mp hnil)
  rcases exists_cyclic_of_isIndecomposable hnil hind with ⟨v, _, hV, hW⟩ | ⟨w, _, hW, hV⟩
  · have hdimV : Module.finrank K V = nilpotencyLength (g.comp f) v := by
      rw [← finrank_top (R := K) (M := V), ← hV, finrank_cyclicSubspace hnilT v]
    have hdimW : Module.finrank K W = nilpotencyLength (f.comp g) (f v) := by
      rw [← finrank_top (R := K) (M := W), ← hW, finrank_cyclicSubspace hnilT' (f v)]
    rcases isBalanced_or_isUnbalanced hnil v with hbal | hunb
    · have := (isBalanced_iff_nilpotencyLength_eq hnil v).mp hbal
      omega
    · have := (isUnbalanced_iff_nilpotencyLength_succ_eq hnil v).mp hunb
      omega
  · have hdimW : Module.finrank K W = nilpotencyLength (f.comp g) w := by
      rw [← finrank_top (R := K) (M := W), ← hW, finrank_cyclicSubspace hnilT' w]
    have hdimV : Module.finrank K V = nilpotencyLength (g.comp f) (g w) := by
      rw [← finrank_top (R := K) (M := V), ← hV, finrank_cyclicSubspace hnilT (g w)]
    rcases isBalanced_or_isUnbalanced (isNilpotentPair_comm.mp hnil) w with hbal | hunb
    · have := (isBalanced_iff_nilpotencyLength_eq (isNilpotentPair_comm.mp hnil) w).mp hbal
      omega
    · have := (isUnbalanced_iff_nilpotencyLength_succ_eq (isNilpotentPair_comm.mp hnil) w).mp hunb
      omega

private def nilpotentPairIso_swap {K V₁ W₁ V₂ W₂ : Type*} [Semiring K]
    [AddCommMonoid V₁] [Module K V₁] [AddCommMonoid W₁] [Module K W₁]
    [AddCommMonoid V₂] [Module K V₂] [AddCommMonoid W₂] [Module K W₂]
    {f₁ : V₁ →ₗ[K] W₁} {g₁ : W₁ →ₗ[K] V₁} {f₂ : V₂ →ₗ[K] W₂} {g₂ : W₂ →ₗ[K] V₂}
    (iso : NilpotentPairIso g₁ f₁ g₂ f₂) : NilpotentPairIso f₁ g₁ f₂ g₂ :=
  ⟨(iso.1.2, iso.1.1), iso.2.2, iso.2.1⟩

private lemma nonempty_nilpotentPairIso_balanced_left_of_cyclic {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {f : V →ₗ[K] W} {g : W →ₗ[K] V} (hnil : IsNilpotentPair f g) {m : ℕ}
    (hdimV : Module.finrank K V = m) (hdimW : Module.finrank K W = m) {v : V}
    (hV : cyclicSubspace (g.comp f) v = ⊤) (hW : cyclicSubspace (f.comp g) (f v) = ⊤) :
    Nonempty (NilpotentPairIso f g
      (LinearMap.id : (Fin m → K) →ₗ[K] (Fin m → K)) (standardShift K m)) := by
  classical
  have hnilT : IsNilpotent (g.comp f) := (isNilpotentPair_def f g).mp hnil
  have hnilT' : IsNilpotent (f.comp g) :=
    (isNilpotentPair_def g f).mp (isNilpotentPair_comm.mp hnil)
  have hlenV : nilpotencyLength (g.comp f) v = m := by
    rw [← finrank_cyclicSubspace hnilT v, hV, finrank_top, hdimV]
  have hlenW : nilpotencyLength (f.comp g) (f v) = m := by
    rw [← finrank_cyclicSubspace hnilT' (f v), hW, finrank_top, hdimW]
  let bV : Module.Basis (Fin m) K V :=
    ((cyclicBasis (g.comp f) hnilT v).map
      ((LinearEquiv.ofEq _ ⊤ hV).trans Submodule.topEquiv)).reindex (finCongr hlenV)
  let bW : Module.Basis (Fin m) K W :=
    ((cyclicBasis (f.comp g) hnilT' (f v)).map
      ((LinearEquiv.ofEq _ ⊤ hW).trans Submodule.topEquiv)).reindex (finCongr hlenW)
  have hbV : ∀ i : Fin m, bV i = ((g.comp f) ^ (i : ℕ)) v := fun i ↦ by simp [bV]
  have hbW : ∀ i : Fin m, bW i = ((f.comp g) ^ (i : ℕ)) (f v) := fun i ↦ by simp [bW]
  have hbVi : ∀ i : Fin m, bV.equivFun (bV i) = Pi.single i 1 := fun i ↦ by
    ext k; simp [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]
  have hbWi : ∀ i : Fin m, bW.equivFun (bW i) = Pi.single i 1 := fun i ↦ by
    ext k; simp [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]
  have hcomp : ∀ k : ℕ, f (((g.comp f) ^ k) v) = ((f.comp g) ^ k) (f v) := fun k ↦
    LinearMap.congr_fun (comp_pow_comp f g k) v
  refine ⟨⟨(bV.equivFun, bW.equivFun), ?_, ?_⟩⟩
  · refine bV.ext fun i ↦ ?_
    have hfi : f (bV i) = bW i := by rw [hbV, hbW, hcomp]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply, hfi,
      hbVi, hbWi]
  · refine bW.ext fun i ↦ ?_
    have hgi : g (bW i) = ((g.comp f) ^ ((i : ℕ) + 1)) v := by
      rw [hbW, ← hcomp i]; change (g.comp f * (g.comp f) ^ (i : ℕ)) v = _; rw [← pow_succ']
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hbWi, hgi]
    by_cases hi : (i : ℕ) + 1 < m
    · have hpow_bV : ((g.comp f) ^ ((i : ℕ) + 1)) v = bV ⟨(i : ℕ) + 1, hi⟩ :=
        (hbV ⟨(i : ℕ) + 1, hi⟩).symm
      rw [hpow_bV, hbVi]
      ext j; dsimp [standardShift]
      split_ifs with hj
      · simp only [Pi.single_apply, Fin.ext_iff]
        split_ifs <;> first | rfl | (exfalso; omega)
      · simp only [Pi.single_apply, Fin.ext_iff]
        split_ifs with h2
        · exfalso; omega
        · rfl
    · rw [pow_eq_zero_of_ge_nilpotencyLength_ic hnilT v (by omega), map_zero]
      ext j; dsimp [standardShift]
      split_ifs with hj
      · simp only [Pi.single_apply, Fin.ext_iff]
        split_ifs with h1
        · exfalso; omega
        · rfl
      · rfl

private lemma nonempty_nilpotentPairIso_unbalancedLeft_of_cyclic {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {f : V →ₗ[K] W} {g : W →ₗ[K] V} (hnil : IsNilpotentPair f g) {m : ℕ}
    (hdimV : Module.finrank K V = m + 1) (hdimW : Module.finrank K W = m) {v : V}
    (hV : cyclicSubspace (g.comp f) v = ⊤) (hW : cyclicSubspace (f.comp g) (f v) = ⊤) :
    Nonempty (NilpotentPairIso f g
      (standardUnbalancedLeftF K m) (standardUnbalancedLeftG K m)) := by
  classical
  have hnilT : IsNilpotent (g.comp f) := (isNilpotentPair_def f g).mp hnil
  have hnilT' : IsNilpotent (f.comp g) :=
    (isNilpotentPair_def g f).mp (isNilpotentPair_comm.mp hnil)
  have hlenV : nilpotencyLength (g.comp f) v = m + 1 := by
    rw [← finrank_cyclicSubspace hnilT v, hV, finrank_top, hdimV]
  have hlenW : nilpotencyLength (f.comp g) (f v) = m := by
    rw [← finrank_cyclicSubspace hnilT' (f v), hW, finrank_top, hdimW]
  let bV : Module.Basis (Fin (m + 1)) K V :=
    ((cyclicBasis (g.comp f) hnilT v).map
      ((LinearEquiv.ofEq _ ⊤ hV).trans Submodule.topEquiv)).reindex (finCongr hlenV)
  let bW : Module.Basis (Fin m) K W :=
    ((cyclicBasis (f.comp g) hnilT' (f v)).map
      ((LinearEquiv.ofEq _ ⊤ hW).trans Submodule.topEquiv)).reindex (finCongr hlenW)
  have hbV : ∀ i : Fin (m + 1), bV i = ((g.comp f) ^ (i : ℕ)) v := fun i ↦ by simp [bV]
  have hbW : ∀ i : Fin m, bW i = ((f.comp g) ^ (i : ℕ)) (f v) := fun i ↦ by simp [bW]
  have hbVi : ∀ i : Fin (m + 1), bV.equivFun (bV i) = Pi.single i 1 := fun i ↦ by
    ext k; simp [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]
  have hbWi : ∀ i : Fin m, bW.equivFun (bW i) = Pi.single i 1 := fun i ↦ by
    ext k; simp [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]
  have hcomp : ∀ k : ℕ, f (((g.comp f) ^ k) v) = ((f.comp g) ^ k) (f v) := fun k ↦
    LinearMap.congr_fun (comp_pow_comp f g k) v
  refine ⟨⟨(bV.equivFun, bW.equivFun), ?_, ?_⟩⟩
  · refine bV.ext fun i ↦ ?_
    have hfi : f (bV i) = ((f.comp g) ^ (i : ℕ)) (f v) := by rw [hbV, hcomp]
    ext j
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, standardUnbalancedLeftF_apply,
      hbVi, hfi]
    by_cases hi : (i : ℕ) < m
    · have hpow_bW : ((f.comp g) ^ (i : ℕ)) (f v) = bW ⟨(i : ℕ), hi⟩ :=
        (hbW ⟨(i : ℕ), hi⟩).symm
      rw [hpow_bW, hbWi]
      simp only [Pi.single_apply, Fin.ext_iff]
      split_ifs <;> first | rfl | (exfalso; dsimp at *; omega)
    · rw [pow_eq_zero_of_ge_nilpotencyLength_ic hnilT' (f v) (by omega), map_zero]
      simp only [Pi.zero_apply, Pi.single_apply, Fin.ext_iff]
      split_ifs with h1
      · exfalso; have := j.isLt; dsimp at h1; omega
      · rfl
  · refine bW.ext fun i ↦ ?_
    have hgi : g (bW i) = bV i.succ := by
      rw [hbW, hbV, ← hcomp i]; change (g.comp f * (g.comp f) ^ (i : ℕ)) v = _; rw [← pow_succ']
      rfl
    ext j
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hbWi, hgi, hbVi]
    dsimp [standardUnbalancedLeftG]
    split_ifs with hj
    · simp only [Pi.single_apply, Fin.ext_iff]
      split_ifs <;> first | rfl | (exfalso; dsimp at *; omega)
    · simp only [Pi.single_apply, Fin.ext_iff]
      split_ifs with h2
      · exfalso; dsimp at h2 hj; omega
      · rfl

/-- Isomorphism classification of dimension-$(m, m)$ indecomposable nilpotent pairs:
every indecomposable nilpotent pair $(f, g)$ with $\dim_K V = \dim_K W = m$ is isomorphic
to either `(LinearMap.id, standardShift K m)` or `(standardShift K m, LinearMap.id)`. -/
theorem nonempty_nilpotentPairIso_balanced_of_finrank_eq {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {f : V →ₗ[K] W} {g : W →ₗ[K] V} {m : ℕ}
    (hdimV : Module.finrank K V = m) (hdimW : Module.finrank K W = m)
    (hnil : IsNilpotentPair f g) (hind : IsIndecomposableNilpotentPair f g) :
    Nonempty (NilpotentPairIso f g
        (LinearMap.id : (Fin m → K) →ₗ[K] (Fin m → K)) (standardShift K m)) ∨
      Nonempty (NilpotentPairIso f g
        (standardShift K m) (LinearMap.id : (Fin m → K) →ₗ[K] (Fin m → K))) := by
  rcases exists_cyclic_of_isIndecomposable hnil hind with ⟨v, _, hV, hW⟩ | ⟨w, _, hW, hV⟩
  · exact Or.inl (nonempty_nilpotentPairIso_balanced_left_of_cyclic hnil hdimV hdimW hV hW)
  · obtain ⟨iso⟩ := nonempty_nilpotentPairIso_balanced_left_of_cyclic
      (isNilpotentPair_comm.mp hnil) hdimW hdimV hW hV
    exact Or.inr ⟨nilpotentPairIso_swap iso⟩

/-- Isomorphism uniqueness in dimension $(m + 1, m)$: every indecomposable nilpotent pair $(f, g)$
with $\dim_K V = m + 1$ and $\dim_K W = m$ is isomorphic to
`(standardUnbalancedLeftF K m, standardUnbalancedLeftG K m)`. -/
theorem nonempty_nilpotentPairIso_unbalancedLeft_of_finrank {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {f : V →ₗ[K] W} {g : W →ₗ[K] V} {m : ℕ}
    (hdimV : Module.finrank K V = m + 1) (hdimW : Module.finrank K W = m)
    (hnil : IsNilpotentPair f g) (hind : IsIndecomposableNilpotentPair f g) :
    Nonempty (NilpotentPairIso f g
      (standardUnbalancedLeftF K m) (standardUnbalancedLeftG K m)) := by
  have hnilT : IsNilpotent (g.comp f) := (isNilpotentPair_def f g).mp hnil
  have hnilT' : IsNilpotent (f.comp g) :=
    (isNilpotentPair_def g f).mp (isNilpotentPair_comm.mp hnil)
  rcases exists_cyclic_of_isIndecomposable hnil hind with ⟨v, _, hV, hW⟩ | ⟨w, _, hW, hV⟩
  · exact nonempty_nilpotentPairIso_unbalancedLeft_of_cyclic hnil hdimV hdimW hV hW
  · exfalso
    have hlenW : nilpotencyLength (f.comp g) w = m := by
      rw [← finrank_cyclicSubspace hnilT' w, hW, finrank_top, hdimW]
    have hlenV : nilpotencyLength (g.comp f) (g w) = m + 1 := by
      rw [← finrank_cyclicSubspace hnilT (g w), hV, finrank_top, hdimV]
    rcases isBalanced_or_isUnbalanced (isNilpotentPair_comm.mp hnil) w with hb | hu
    · have := (isBalanced_iff_nilpotencyLength_eq (isNilpotentPair_comm.mp hnil) w).mp hb
      omega
    · have := (isUnbalanced_iff_nilpotencyLength_succ_eq (isNilpotentPair_comm.mp hnil) w).mp hu
      omega

/-- Isomorphism uniqueness in dimension $(m, m + 1)$: every indecomposable nilpotent pair $(f, g)$
with $\dim_K V = m$ and $\dim_K W = m + 1$ is isomorphic to
`(standardUnbalancedLeftG K m, standardUnbalancedLeftF K m)`. -/
theorem nonempty_nilpotentPairIso_unbalancedRight_of_finrank {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {f : V →ₗ[K] W} {g : W →ₗ[K] V} {m : ℕ}
    (hdimV : Module.finrank K V = m) (hdimW : Module.finrank K W = m + 1)
    (hnil : IsNilpotentPair f g) (hind : IsIndecomposableNilpotentPair f g) :
    Nonempty (NilpotentPairIso f g
      (standardUnbalancedLeftG K m) (standardUnbalancedLeftF K m)) := by
  obtain ⟨iso⟩ := nonempty_nilpotentPairIso_unbalancedLeft_of_finrank hdimW hdimV
    (isNilpotentPair_comm.mp hnil) ((isIndecomposableNilpotentPair_swap f g).mpr hind)
  exact ⟨nilpotentPairIso_swap iso⟩

/-- Dimension realizability characterization for indecomposable nilpotent pairs: there exists an
indecomposable nilpotent pair on `(Fin m → K, Fin n → K)` iff $(m, n) \ne (0, 0)$ and
$|m - n| \le 1$. -/
theorem exists_indecomposableNilpotentPair_of_dims_iff (K : Type*) [Field K] (m n : ℕ) :
    (∃ (f : (Fin m → K) →ₗ[K] (Fin n → K)) (g : (Fin n → K) →ₗ[K] (Fin m → K)),
      IsNilpotentPair f g ∧ IsIndecomposableNilpotentPair f g) ↔
      ¬ (m = 0 ∧ n = 0) ∧ m ≤ n + 1 ∧ n ≤ m + 1 := by
  constructor
  · rintro ⟨f, g, hnil, hind⟩
    have hdim := finrank_sub_finrank_abs_le_one_of_isIndecomposable hnil hind
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hdim
    refine ⟨?_, hdim⟩
    rintro ⟨rfl, rfl⟩
    exact hind.1 ⟨inferInstance, inferInstance⟩
  · rintro ⟨hne, hmn, hnm⟩
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · have hn : n = m + 1 := by omega
      subst hn
      exact ⟨standardUnbalancedLeftG K m, standardUnbalancedLeftF K m,
        isNilpotentPair_standardUnbalancedRight K m,
        isIndecomposableNilpotentPair_standardUnbalancedRight K m⟩
    · have hm : 1 ≤ m := by omega
      exact ⟨LinearMap.id, standardShift K m, isNilpotentPair_id_standardShift K m,
        isIndecomposableNilpotentPair_id_standardShift K hm⟩
    · have hm : m = n + 1 := by omega
      subst hm
      exact ⟨standardUnbalancedLeftF K n, standardUnbalancedLeftG K n,
        isNilpotentPair_standardUnbalancedLeft K n,
        isIndecomposableNilpotentPair_standardUnbalancedLeft K n⟩

end SplittingLemmaAndClassification

end IndecomposableClassification

end Papers.arxiv_2512_03367
