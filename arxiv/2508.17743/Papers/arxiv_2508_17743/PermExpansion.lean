module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangshuai Dong, Tingzeng Wu, HongJian Lai,
   "Hook immanantal equalities for linear combination matrices of (di)graphs and their
   applications", arXiv:2508.17743v1, https://arxiv.org/abs/2508.17743v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17743.PrincipalSubmatrix

import Mathlib.Tactic.Ring

/-!
# Cycle-Factor Hook Character Splits and Vertex Permutation Expansions

This module develops the general permutation-cycle expansion for hook immanants `hookImmanant`
and hook immanantal polynomials `hookImmanantPoly` of arbitrary matrices and their principal
submatrices over commutative rings $R$.

## Main declarations

- **Permutation cycle-factor recursion**: `hookChar_eq_add_subtypePerm_sameCycle`,
  `hookChar_ofSubtype_compl_singleton`, `hookChar_mul_ofSubtype_compl_support`,
  `cycleOf_mul_ofSubtype_compl_support`, `cycleOfEquiv`, `cycleOfEquiv_apply_coe`, and
  `cycleOfEquiv_symm_apply_coe`.
- **Unified cycle expansion**: `hookImmanant_expand_vertex`, `hookImmanantPoly_expand_vertex`,
  `hookImmanant_principalSubmatrix_expand_vertex`, and
  `hookImmanantPoly_principalSubmatrix_expand_vertex`.
- **Split-2-cycle vertex expansion**: `hookImmanant_principalSubmatrix_expand_vertex_split_two`
  and `hookImmanantPoly_principalSubmatrix_expand_vertex_split_two`.

## Source correspondence

Corresponds to the permutation-cycle expansion framework of `arXiv:2508.17743v1`:
- Section 2 (`\label{lem2.1}`, `\label{equ2.1.1}`–`\label{equ2.1.3}`):
  `hookChar_eq_add_subtypePerm_sameCycle`, `hookChar_ofSubtype_compl_singleton`, and
  `hookChar_mul_ofSubtype_compl_support`.
- Section 2 and Section 3: `cycleOfEquiv`, `hookImmanant_principalSubmatrix_expand_vertex`,
  `hookImmanantPoly_principalSubmatrix_expand_vertex`,
  `hookImmanant_principalSubmatrix_expand_vertex_split_two`, and
  `hookImmanantPoly_principalSubmatrix_expand_vertex_split_two` under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Polynomial

namespace Papers.arxiv_2508_17743

/-- Computable decidability of `Equiv.Perm.IsCycle` on finite types with decidable equality. -/
local instance instDecidablePredIsCycle {V : Type*} [Fintype V] [DecidableEq V] :
    DecidablePred (Equiv.Perm.IsCycle (α := V)) :=
  fun σ ↦ decidable_of_iff (Multiset.card σ.cycleType = 1) Equiv.Perm.card_cycleType_eq_one

section CycleExpansion

private theorem isCycle_ofSubtype_iff {W : Type*} {p : W → Prop} [DecidablePred p]
    (c : Equiv.Perm {w : W // p w}) :
    (Equiv.Perm.ofSubtype c).IsCycle ↔ c.IsCycle := by
  constructor
  · rintro ⟨x, hx, h⟩
    have hpx : p x := by
      by_contra hnx
      exact hx (Equiv.Perm.ofSubtype_apply_of_not_mem c hnx)
    refine ⟨⟨x, hpx⟩, ?_, fun ⟨y, hy⟩ hy_ne ↦ ?_⟩
    · intro heq
      apply hx
      rw [Equiv.Perm.ofSubtype_apply_of_mem c hpx]
      exact congrArg Subtype.val heq
    · have hy' : (Equiv.Perm.ofSubtype c) y ≠ y := by
        rw [Equiv.Perm.ofSubtype_apply_of_mem c hy]
        exact fun hval ↦ hy_ne (Subtype.ext hval)
      obtain ⟨i, hi⟩ := h hy'
      refine ⟨i, Subtype.ext ?_⟩
      have hpow : ((Equiv.Perm.ofSubtype c) ^ i) x =
          ((Equiv.Perm.ofSubtype : Equiv.Perm {w : W // p w} →* Equiv.Perm W) (c ^ i)) x := by
        rw [map_zpow]
      rw [hpow, Equiv.Perm.ofSubtype_apply_of_mem (c ^ i) hpx] at hi
      exact hi
  · exact fun hc ↦ hc.extendDomain (Equiv.refl {w : W // p w})

private theorem isCycle_eq_swap_of_card_support_eq_two {W : Type*} [Fintype W] [DecidableEq W]
    {c : Equiv.Perm W} (hc : c.IsCycle) (hcard : c.support.card = 2) {v : W}
    (hv : v ∈ c.support) :
    c = Equiv.swap v (c v) := by
  have hcv : c v ≠ v := Equiv.Perm.mem_support.mp hv
  have hsub : ({v, c v} : Finset W) ⊆ c.support := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact hv
    · exact Equiv.Perm.apply_mem_support.mpr hv
  have hpair_card : ({v, c v} : Finset W).card = 2 := Finset.card_pair hcv.symm
  have hsupp : ({v, c v} : Finset W) = c.support :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hccv_mem : c (c v) ∈ ({v, c v} : Finset W) := by
    rw [hsupp]
    exact Equiv.Perm.apply_mem_support.mpr (Equiv.Perm.apply_mem_support.mpr hv)
  have hccv_ne : c (c v) ≠ c v := fun h ↦ hcv (c.injective h)
  have hccv : c (c v) = v := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hccv_mem
    exact hccv_mem.resolve_right hccv_ne
  exact hc.eq_swap_of_apply_apply_eq_self hcv hccv

/-- **Cycle-splitting hook-character recursion**: splitting off the cycle of `σ` through `v` of
length `r = Fintype.card {w : V // σ.SameCycle v w}` gives
`hookChar σ k = hookChar τ (k - r) + (-1 : ℤ) ^ (r - 1) * hookChar τ k` for all `k : ℤ`, where `τ`
is the restriction of `σ` to the complement of the cycle through `v`. -/
theorem hookChar_eq_add_subtypePerm_sameCycle {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (v : V) (k : ℤ) :
    hookChar σ k =
      hookChar
        (σ.subtypePerm (p := fun w ↦ ¬ σ.SameCycle v w)
          fun _ ↦ not_congr Equiv.Perm.sameCycle_apply_right)
        (k - Fintype.card {w : V // σ.SameCycle v w}) +
      (-1 : ℤ) ^ (Fintype.card {w : V // σ.SameCycle v w} - 1) *
        hookChar
          (σ.subtypePerm (p := fun w ↦ ¬ σ.SameCycle v w)
            fun _ ↦ not_congr Equiv.Perm.sameCycle_apply_right) k := by
  let p : V → Prop := fun w ↦ σ.SameCycle v w
  let hstab : ∀ w, p (σ w) ↔ p w := fun _ ↦ Equiv.Perm.sameCycle_apply_right
  let σ₁ := σ.subtypePerm hstab
  let τ := σ.subtypePerm (p := fun w ↦ ¬ p w) fun w ↦ not_congr (hstab w)
  have hfull := Equiv.Perm.fullCycleType_eq_add_subtypePerm σ p hstab
  have hc : ∀ y : {w : V // p w}, σ₁.SameCycle ⟨v, Equiv.Perm.SameCycle.refl σ v⟩ y :=
    fun y ↦ Equiv.Perm.sameCycle_subtypePerm.mpr y.2
  have hsub1 : σ₁.fullCycleType = {Fintype.card {w : V // p w}} :=
    Equiv.Perm.fullCycleType_of_forall_sameCycle σ₁ hc
  rw [hsub1, Equiv.Perm.fullCycleType_def, Equiv.Perm.fullCycleType_def] at hfull
  have hparts : σ.partition.parts = Fintype.card {w : V // p w} ::ₘ τ.partition.parts := by
    simpa [Multiset.singleton_add] using hfull
  have : Nonempty V := ⟨v⟩
  exact hookChar_eq_add_of_partition_parts σ τ hparts k

/-- Extending a permutation `τ` off the support of a cycle `c` containing `v₀` preserves `c` as
the cycle through `v₀`. -/
theorem cycleOf_mul_ofSubtype_compl_support {W : Type*} [Fintype W] [DecidableEq W]
    {c : Equiv.Perm W} (hc : c.IsCycle) {v₀ : W} (hv₀ : v₀ ∈ c.support)
    (τ : Equiv.Perm {w : W // w ∉ c.support}) :
    (c * Equiv.Perm.ofSubtype τ).cycleOf v₀ = c := by
  have hdisj : Equiv.Perm.Disjoint c (Equiv.Perm.ofSubtype τ) := by
    rw [Equiv.Perm.disjoint_iff_disjoint_support, Finset.disjoint_left]
    intro x hxc hxτ
    exact ((Equiv.Perm.mem_support_ofSubtype x τ).mp hxτ).1 hxc
  rw [hdisj.cycleOf_mul_distrib, hc.cycleOf_eq (Equiv.Perm.mem_support.mp hv₀)]
  have hfix : (Equiv.Perm.ofSubtype τ) v₀ = v₀ :=
    Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun w : W ↦ w ∉ c.support) τ (not_not.mpr hv₀)
  rw [(Equiv.Perm.cycleOf_eq_one_iff _).mpr hfix, mul_one]

private theorem cycleOf_eq_imp_mem_support_iff {W : Type*} [Fintype W] [DecidableEq W]
    {σ c : Equiv.Perm W} {v₀ : W} (hv₀ : v₀ ∈ c.support) (hσ : σ.cycleOf v₀ = c) (w : W) :
    σ.SameCycle v₀ w ↔ w ∈ c.support := by
  have hσv₀ : σ v₀ ≠ v₀ := by
    rw [← Equiv.Perm.cycleOf_apply_self σ v₀, hσ]
    exact Equiv.Perm.mem_support.mp hv₀
  rw [← hσ, Equiv.Perm.mem_support_cycleOf_iff' hσv₀]

/-- Fiber equivalence between permutations of `W` whose cycle through `v₀` equals a given cycle
`c` containing `v₀`, and permutations of the complement `{w : W // w ∉ c.support}`, with inverse
`τ ↦ c * Equiv.Perm.ofSubtype τ`. -/
def cycleOfEquiv {W : Type*} [Fintype W] [DecidableEq W] (c : Equiv.Perm W) (v₀ : W)
    (hc : c.IsCycle) (hv₀ : v₀ ∈ c.support) :
    {σ : Equiv.Perm W // σ.cycleOf v₀ = c} ≃ Equiv.Perm {w : W // w ∉ c.support} where
  toFun σ := σ.1.subtypePerm fun w ↦ by
    have hmem : ∀ u, u ∈ c.support ↔ σ.1.SameCycle v₀ u :=
      fun u ↦ (cycleOf_eq_imp_mem_support_iff hv₀ σ.2 u).symm
    exact not_congr ((hmem (σ.1 w)).trans
      (Equiv.Perm.sameCycle_apply_right.trans (hmem w).symm))
  invFun τ := ⟨c * Equiv.Perm.ofSubtype τ, cycleOf_mul_ofSubtype_compl_support hc hv₀ τ⟩
  left_inv σ := by
    refine Subtype.ext (Equiv.ext fun x ↦ ?_)
    rw [Equiv.Perm.mul_apply]
    by_cases hx : x ∈ c.support
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun w : W ↦ w ∉ c.support) _
        (not_not.mpr hx)]
      have hsc : σ.1.SameCycle v₀ x := (cycleOf_eq_imp_mem_support_iff hv₀ σ.2 x).mpr hx
      calc c x = (σ.1.cycleOf v₀) x := congrArg (fun p : Equiv.Perm W ↦ p x) σ.2.symm
        _ = σ.1 x := hsc.cycleOf_apply
    · rw [Equiv.Perm.ofSubtype_apply_of_mem (p := fun w : W ↦ w ∉ c.support) _ hx,
        Equiv.Perm.subtypePerm_apply]
      have hσx : σ.1 x ∉ c.support := fun hmem ↦ hx <| by
        have hsc : σ.1.SameCycle v₀ (σ.1 x) :=
          (cycleOf_eq_imp_mem_support_iff hv₀ σ.2 (σ.1 x)).mpr hmem
        exact (cycleOf_eq_imp_mem_support_iff hv₀ σ.2 x).mp
          (Equiv.Perm.sameCycle_apply_right.mp hsc)
      exact Equiv.Perm.notMem_support.mp hσx
  right_inv τ := by
    refine Equiv.ext fun ⟨w, hw⟩ ↦ Subtype.ext ?_
    change (c * Equiv.Perm.ofSubtype τ) w = (τ ⟨w, hw⟩).1
    rw [Equiv.Perm.mul_apply,
      Equiv.Perm.ofSubtype_apply_of_mem (p := fun u : W ↦ u ∉ c.support) τ hw]
    exact Equiv.Perm.notMem_support.mp (τ ⟨w, hw⟩).2

/-- Evaluation of `cycleOfEquiv` on an element of `{w : W // w ∉ c.support}`. -/
@[simp, grind =]
theorem cycleOfEquiv_apply_coe {W : Type*} [Fintype W] [DecidableEq W] (c : Equiv.Perm W)
    (v₀ : W) (hc : c.IsCycle) (hv₀ : v₀ ∈ c.support)
    (σ : {σ : Equiv.Perm W // σ.cycleOf v₀ = c}) (w : {w : W // w ∉ c.support}) :
    ((cycleOfEquiv c v₀ hc hv₀ σ) w : W) = σ.1 w.1 := by
  rfl

/-- Inverse evaluation of `cycleOfEquiv` as `c * Equiv.Perm.ofSubtype τ`. -/
@[simp, grind =]
theorem cycleOfEquiv_symm_apply_coe {W : Type*} [Fintype W] [DecidableEq W] (c : Equiv.Perm W)
    (v₀ : W) (hc : c.IsCycle) (hv₀ : v₀ ∈ c.support)
    (τ : Equiv.Perm {w : W // w ∉ c.support}) :
    ((cycleOfEquiv c v₀ hc hv₀).symm τ : Equiv.Perm W) = c * Equiv.Perm.ofSubtype τ := by
  rfl

/-- Hook-character recursion for a permutation extending `τ` off the support of a cycle `c`. -/
theorem hookChar_mul_ofSubtype_compl_support {W : Type*} [Fintype W] [DecidableEq W]
    {c : Equiv.Perm W} (hc : c.IsCycle) (τ : Equiv.Perm {w : W // w ∉ c.support}) (k : ℤ) :
    hookChar (c * Equiv.Perm.ofSubtype τ) k =
      hookChar τ (k - c.support.card) + (-1 : ℤ) ^ (c.support.card - 1) * hookChar τ k := by
  obtain ⟨v₀, hv₀⟩ := hc.nonempty_support
  let σ : Equiv.Perm W := c * Equiv.Perm.ofSubtype τ
  have hcyc : σ.cycleOf v₀ = c := cycleOf_mul_ofSubtype_compl_support hc hv₀ τ
  have hsc : ∀ w : W, σ.SameCycle v₀ w ↔ w ∈ c.support :=
    cycleOf_eq_imp_mem_support_iff hv₀ hcyc
  have hcard : Fintype.card {w : W // σ.SameCycle v₀ w} = c.support.card := by
    rw [← Fintype.card_coe c.support]
    exact Fintype.card_congr (Equiv.subtypeEquivRight hsc)
  let e : {w : W // ¬ σ.SameCycle v₀ w} ≃ {w : W // w ∉ c.support} :=
    Equiv.subtypeEquivRight fun w ↦ not_congr (hsc w)
  have hperm :
      e.permCongr (σ.subtypePerm (p := fun w ↦ ¬ σ.SameCycle v₀ w)
        fun _ ↦ not_congr Equiv.Perm.sameCycle_apply_right) = τ := by
    refine Equiv.ext fun ⟨w, hw⟩ ↦ Subtype.ext ?_
    simp only [Equiv.permCongr_apply, Equiv.Perm.subtypePerm_apply, e,
      Equiv.subtypeEquivRight_apply]
    change (c * Equiv.Perm.ofSubtype τ) w = (τ ⟨w, hw⟩).1
    rw [Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_mem τ hw]
    exact Equiv.Perm.notMem_support.mp (τ ⟨w, hw⟩).2
  have hrec := hookChar_eq_add_subtypePerm_sameCycle σ v₀ k
  rw [hcard] at hrec
  rw [hrec, ← hookChar_permCongr e _ (k - c.support.card), ← hookChar_permCongr e _ k, hperm]

/-- Hook-character recursion for extending `τ` by fixing a single vertex `v₀`. -/
theorem hookChar_ofSubtype_compl_singleton {W : Type*} [Fintype W] [DecidableEq W]
    (v₀ : W) (τ : Equiv.Perm {w : W // w ∉ ({v₀} : Finset W)}) (k : ℤ) :
    hookChar (Equiv.Perm.ofSubtype τ) k = hookChar τ (k - 1) + hookChar τ k := by
  let σ : Equiv.Perm W := Equiv.Perm.ofSubtype τ
  have hfix : σ v₀ = v₀ := Equiv.Perm.ofSubtype_apply_of_not_mem τ (by simp)
  have hsc : ∀ w : W, σ.SameCycle v₀ w ↔ w = v₀ := fun w ↦
    ⟨fun h ↦ (h.eq_of_left hfix).symm, fun h ↦ h ▸ Equiv.Perm.SameCycle.refl σ v₀⟩
  have hcard : Fintype.card {w : W // σ.SameCycle v₀ w} = 1 := by
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨v₀, Equiv.Perm.SameCycle.refl σ v₀⟩, fun ⟨w, hw⟩ ↦ Subtype.ext ((hsc w).mp hw)⟩
  let e : {w : W // ¬ σ.SameCycle v₀ w} ≃ {w : W // w ∉ ({v₀} : Finset W)} :=
    Equiv.subtypeEquivRight fun w ↦ by simp [hsc w]
  have hperm :
      e.permCongr (σ.subtypePerm (p := fun w ↦ ¬ σ.SameCycle v₀ w)
        fun _ ↦ not_congr Equiv.Perm.sameCycle_apply_right) = τ := by
    refine Equiv.ext fun ⟨w, hw⟩ ↦ Subtype.ext ?_
    simp only [Equiv.permCongr_apply, Equiv.Perm.subtypePerm_apply, e,
      Equiv.subtypeEquivRight_apply]
    exact Equiv.Perm.ofSubtype_apply_of_mem τ hw
  have hrec := hookChar_eq_add_subtypePerm_sameCycle σ v₀ k
  rw [hcard] at hrec
  rw [hrec, ← hookChar_permCongr e _ (k - (1 : ℕ)), ← hookChar_permCongr e _ k, hperm]
  simp

end CycleExpansion

section VertexExpansion

private theorem hookImmanant_charMatrix_principalSubmatrix {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] (m : ℤ) (M : Matrix V V R) (T : Finset V) :
    hookImmanant m
        (principalSubmatrix
          ((Polynomial.X : R[X]) • (1 : Matrix V V R[X]) - M.map Polynomial.C) T) =
      hookImmanantPoly m (principalSubmatrix M T) := by
  rw [hookImmanantPoly_def, principalSubmatrix_sub, principalSubmatrix_smul,
    principalSubmatrix_one, principalSubmatrix_map]

private theorem charMatrix_apply_ne {V R : Type*} [DecidableEq V] [CommRing R]
    (M : Matrix V V R) {i j : V} (hij : i ≠ j) :
    ((Polynomial.X : R[X]) • (1 : Matrix V V R[X]) - M.map Polynomial.C) i j =
      -Polynomial.C (M i j) := by
  simp [hij]

private theorem charMatrix_cycle_term {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (M : Matrix V V R) (S : Finset V) (k : ℤ) (c : Equiv.Perm V) :
    (∏ i ∈ c.support,
        ((Polynomial.X : R[X]) • (1 : Matrix V V R[X]) - M.map Polynomial.C) i (c i)) *
      (hookImmanant (k - c.support.card)
          (principalSubmatrix
            ((Polynomial.X : R[X]) • (1 : Matrix V V R[X]) - M.map Polynomial.C)
            (S ∪ c.support)) +
        (-1 : R[X]) ^ (c.support.card - 1) *
          hookImmanant k
            (principalSubmatrix
              ((Polynomial.X : R[X]) • (1 : Matrix V V R[X]) - M.map Polynomial.C)
              (S ∪ c.support))) =
      (∏ i ∈ c.support, (-Polynomial.C (M i (c i)))) *
        (hookImmanantPoly (k - c.support.card) (principalSubmatrix M (S ∪ c.support)) +
          (-1 : R[X]) ^ (c.support.card - 1) *
            hookImmanantPoly k (principalSubmatrix M (S ∪ c.support))) := by
  have hprod :
      ∏ i ∈ c.support,
          ((Polynomial.X : R[X]) • (1 : Matrix V V R[X]) - M.map Polynomial.C) i (c i) =
        ∏ i ∈ c.support, (-Polynomial.C (M i (c i))) :=
    Finset.prod_congr rfl fun i hi ↦
      charMatrix_apply_ne M (Equiv.Perm.mem_support.mp hi).symm
  rw [hprod, hookImmanant_charMatrix_principalSubmatrix,
    hookImmanant_charMatrix_principalSubmatrix]

private def fixSingletonEquiv {U : Type*} [DecidableEq U] (v₀ : U) :
    {σ : Equiv.Perm U // σ v₀ = v₀} ≃ Equiv.Perm {w : U // w ∉ ({v₀} : Finset U)} where
  toFun σ := σ.1.subtypePerm fun w ↦ by
    have hv₀ : σ.1 v₀ = v₀ := σ.2
    simp only [Finset.mem_singleton, not_iff_not]
    exact ⟨fun heq ↦ σ.1.injective (heq.trans hv₀.symm), fun heq ↦ heq ▸ hv₀⟩
  invFun τ := ⟨Equiv.Perm.ofSubtype τ, Equiv.Perm.ofSubtype_apply_of_not_mem τ (by simp)⟩
  left_inv σ := Subtype.ext (Equiv.Perm.ofSubtype_subtypePerm _ fun w hw heq ↦
    hw (by simp only [Finset.mem_singleton] at heq; rw [heq, σ.2]))
  right_inv τ := Equiv.ext fun ⟨w, hw⟩ ↦ Subtype.ext (Equiv.Perm.ofSubtype_apply_of_mem τ hw)

private theorem sum_filter_fix_eq {U R : Type*} [Fintype U] [DecidableEq U] [CommRing R]
    (A : Matrix U U R) (v₀ : U) (k : ℤ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm U ↦ σ v₀ = v₀),
        (hookChar σ k : R) * ∏ i : U, A i (σ i) =
      A v₀ v₀ *
        (hookImmanant (k - 1) (principalSubmatrix A {v₀}) +
          hookImmanant k (principalSubmatrix A {v₀})) := by
  rw [← Finset.sum_coe_sort (Finset.univ.filter (fun σ : Equiv.Perm U ↦ σ v₀ = v₀))]
  let eSub : Finset.univ.filter (fun σ : Equiv.Perm U ↦ σ v₀ = v₀) ≃
      Equiv.Perm {w : U // w ∉ ({v₀} : Finset U)} :=
    (Equiv.subtypeEquivRight fun σ ↦ by simp).trans (fixSingletonEquiv v₀)
  have hbij :
      ∑ σ : Finset.univ.filter (fun σ : Equiv.Perm U ↦ σ v₀ = v₀),
          (hookChar σ.1 k : R) * ∏ i : U, A i (σ.1 i) =
        ∑ τ : Equiv.Perm {w : U // w ∉ ({v₀} : Finset U)},
          (hookChar (Equiv.Perm.ofSubtype τ) k : R) *
            (A v₀ v₀ *
              ∏ w : {w : U // w ∉ ({v₀} : Finset U)},
                (principalSubmatrix A {v₀}) w (τ w)) := by
    refine (Equiv.sum_comp eSub.symm _).symm.trans (Finset.sum_congr rfl fun τ _ ↦ ?_)
    have hfix : (Equiv.Perm.ofSubtype τ) v₀ = v₀ :=
      Equiv.Perm.ofSubtype_apply_of_not_mem τ (by simp)
    have hprod :
        ∏ i : U, A i ((Equiv.Perm.ofSubtype τ) i) =
          A v₀ v₀ *
            ∏ w : {w : U // w ∉ ({v₀} : Finset U)},
              (principalSubmatrix A {v₀}) w (τ w) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀), hfix]
      congr 1
      refine Finset.prod_bij
        (fun w hw ↦ ⟨w, Finset.notMem_singleton.mpr (Finset.ne_of_mem_erase hw)⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun w _ ↦ ⟨w.1, Finset.mem_erase.mpr ⟨Finset.notMem_singleton.mp w.2, Finset.mem_univ _⟩,
          rfl⟩)
        (fun w hw ↦ by
          have hnot : w ∉ ({v₀} : Finset U) :=
            Finset.notMem_singleton.mpr (Finset.ne_of_mem_erase hw)
          change A w ((Equiv.Perm.ofSubtype τ) w) =
            (principalSubmatrix A {v₀}) ⟨w, hnot⟩ (τ ⟨w, hnot⟩)
          rw [Equiv.Perm.ofSubtype_apply_of_mem τ hnot, principalSubmatrix_apply])
    change (hookChar (Equiv.Perm.ofSubtype τ) k : R) *
        ∏ i : U, A i ((Equiv.Perm.ofSubtype τ) i) = _
    rw [hprod]
  rw [hbij]
  simp_rw [hookChar_ofSubtype_compl_singleton v₀ _ k, Int.cast_add]
  have hsplit : ∀ τ : Equiv.Perm {w : U // w ∉ ({v₀} : Finset U)},
      ((hookChar τ (k - 1) : R) + (hookChar τ k : R)) *
          (A v₀ v₀ * ∏ w, (principalSubmatrix A {v₀}) w (τ w)) =
        A v₀ v₀ * ((hookChar τ (k - 1) : R) * ∏ w, (principalSubmatrix A {v₀}) w (τ w)) +
          A v₀ v₀ * ((hookChar τ k : R) * ∏ w, (principalSubmatrix A {v₀}) w (τ w)) :=
    fun _ ↦ by ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← hookImmanant_eq_sum]
  ring

private theorem sum_filter_cycleOf_eq {U R : Type*} [Fintype U] [DecidableEq U] [CommRing R]
    (A : Matrix U U R) (v₀ : U) {c : Equiv.Perm U} (hc : c.IsCycle) (hv₀ : v₀ ∈ c.support)
    (k : ℤ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm U ↦ σ.cycleOf v₀ = c),
        (hookChar σ k : R) * ∏ i : U, A i (σ i) =
      (∏ i ∈ c.support, A i (c i)) *
        (hookImmanant (k - c.support.card) (principalSubmatrix A c.support) +
          (-1 : R) ^ (c.support.card - 1) *
            hookImmanant k (principalSubmatrix A c.support)) := by
  rw [← Finset.sum_coe_sort (Finset.univ.filter (fun σ : Equiv.Perm U ↦ σ.cycleOf v₀ = c))]
  let eSub : Finset.univ.filter (fun σ : Equiv.Perm U ↦ σ.cycleOf v₀ = c) ≃
      Equiv.Perm {w : U // w ∉ c.support} :=
    (Equiv.subtypeEquivRight fun σ ↦ by simp).trans (cycleOfEquiv c v₀ hc hv₀)
  have hbij :
      ∑ σ : Finset.univ.filter (fun σ : Equiv.Perm U ↦ σ.cycleOf v₀ = c),
          (hookChar σ.1 k : R) * ∏ i : U, A i (σ.1 i) =
        ∑ τ : Equiv.Perm {w : U // w ∉ c.support},
          (hookChar (c * Equiv.Perm.ofSubtype τ) k : R) *
            ((∏ i ∈ c.support, A i (c i)) *
              ∏ w : {w : U // w ∉ c.support},
                (principalSubmatrix A c.support) w (τ w)) := by
    refine (Equiv.sum_comp eSub.symm _).symm.trans (Finset.sum_congr rfl fun τ _ ↦ ?_)
    have hprod :
        ∏ i : U, A i ((c * Equiv.Perm.ofSubtype τ) i) =
          (∏ i ∈ c.support, A i (c i)) *
            ∏ w : {w : U // w ∉ c.support},
              (principalSubmatrix A c.support) w (τ w) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : U ↦ i ∈ c.support)
        (fun i : U ↦ A i ((c * Equiv.Perm.ofSubtype τ) i))]
      congr 1
      · have hfilt : Finset.univ.filter (fun i : U ↦ i ∈ c.support) = c.support := by
          ext i; simp
        rw [hfilt]
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_not_mem τ (not_not.mpr hi)]
      · refine Finset.prod_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun w _ ↦ ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩, rfl⟩)
          (fun i hi ↦ by
            have hnot : i ∉ c.support := (Finset.mem_filter.mp hi).2
            change A i ((c * Equiv.Perm.ofSubtype τ) i) =
              (principalSubmatrix A c.support) ⟨i, hnot⟩ (τ ⟨i, hnot⟩)
            rw [Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_mem τ hnot,
              Equiv.Perm.notMem_support.mp (τ ⟨i, hnot⟩).2, principalSubmatrix_apply])
    change (hookChar ((cycleOfEquiv c v₀ hc hv₀).symm τ : Equiv.Perm U) k : R) *
        ∏ i : U, A i (((cycleOfEquiv c v₀ hc hv₀).symm τ : Equiv.Perm U) i) = _
    rw [cycleOfEquiv_symm_apply_coe, hprod]
  rw [hbij]
  simp_rw [hookChar_mul_ofSubtype_compl_support hc _ k, Int.cast_add, Int.cast_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one]
  set P := ∏ i ∈ c.support, A i (c i)
  have hsplit : ∀ τ : Equiv.Perm {w : U // w ∉ c.support},
      ((hookChar τ (k - c.support.card) : R) +
          (-1 : R) ^ (c.support.card - 1) * (hookChar τ k : R)) *
          (P * ∏ w, (principalSubmatrix A c.support) w (τ w)) =
        P * ((hookChar τ (k - c.support.card) : R) *
            ∏ w, (principalSubmatrix A c.support) w (τ w)) +
          P * ((-1 : R) ^ (c.support.card - 1) *
            ((hookChar τ k : R) * ∏ w, (principalSubmatrix A c.support) w (τ w))) :=
    fun _ ↦ by ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← hookImmanant_eq_sum]
  ring

/-- **Vertex permutation-cycle expansion for `hookImmanant`**: expands `hookImmanant k M` along
the cycle through `v` (separating the fixed-point term `M v v` from nontrivial cycles `c` moving
`v`). -/
theorem hookImmanant_expand_vertex {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (M : Matrix V V R) (v : V) (k : ℤ) :
    hookImmanant k M =
      M v v *
        (hookImmanant (k - 1) (principalSubmatrix M {v}) +
          hookImmanant k (principalSubmatrix M {v})) +
      ∑ c ∈ Finset.univ.filter (fun c : Equiv.Perm V ↦ c.IsCycle ∧ v ∈ c.support),
        (∏ i ∈ c.support, M i (c i)) *
          (hookImmanant (k - c.support.card) (principalSubmatrix M c.support) +
            (-1 : R) ^ (c.support.card - 1) *
              hookImmanant k (principalSubmatrix M c.support)) := by
  rw [hookImmanant_eq_sum,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : Equiv.Perm V ↦ σ v = v),
    sum_filter_fix_eq M v k]
  congr 1
  have hfib :
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm V ↦ σ v ≠ v),
          (hookChar σ k : R) * ∏ i : V, M i (σ i) =
        ∑ c ∈ Finset.univ.filter (fun c : Equiv.Perm V ↦ c.IsCycle ∧ v ∈ c.support),
          ∑ σ ∈ (Finset.univ.filter (fun σ : Equiv.Perm V ↦ σ v ≠ v)).filter
            (fun σ ↦ σ.cycleOf v = c),
            (hookChar σ k : R) * ∏ i : V, M i (σ i) := by
    refine (Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm V ↦ σ.cycleOf v)
      (fun σ hσ ↦ ?_) _).symm
    have hne : σ v ≠ v := (Finset.mem_filter.mp hσ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.isCycle_cycleOf σ hne, ?_⟩
    rw [Equiv.Perm.mem_support, Equiv.Perm.cycleOf_apply_self]
    exact hne
  rw [hfib]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  obtain ⟨hc_cyc, hv_mem⟩ := (Finset.mem_filter.mp hc).2
  have hfilt :
      (Finset.univ.filter (fun σ : Equiv.Perm V ↦ σ v ≠ v)).filter (fun σ ↦ σ.cycleOf v = c) =
        Finset.univ.filter (fun σ : Equiv.Perm V ↦ σ.cycleOf v = c) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hcyc
    rw [← Equiv.Perm.cycleOf_apply_self σ v, hcyc]
    exact Equiv.Perm.mem_support.mp hv_mem
  rw [hfilt, sum_filter_cycleOf_eq M v hc_cyc hv_mem k]

/-- **Master unified cycle expansion for principal submatrices (`hookImmanant`)**: expands
`hookImmanant k (principalSubmatrix M S)` at any vertex `v ∉ S` into the fixed-point minor
`insert v S` plus the sum over all permutation cycles `c` through `v` disjoint from `S`. -/
theorem hookImmanant_principalSubmatrix_expand_vertex {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (M : Matrix V V R) (S : Finset V) {v : V} (hv : v ∉ S) (k : ℤ) :
    hookImmanant k (principalSubmatrix M S) =
      M v v *
        (hookImmanant (k - 1) (principalSubmatrix M (insert v S)) +
          hookImmanant k (principalSubmatrix M (insert v S))) +
      ∑ c ∈ Finset.univ.filter
          (fun c : Equiv.Perm V ↦ c.IsCycle ∧ v ∈ c.support ∧ Disjoint c.support S),
        (∏ i ∈ c.support, M i (c i)) *
          (hookImmanant (k - c.support.card) (principalSubmatrix M (S ∪ c.support)) +
            (-1 : R) ^ (c.support.card - 1) *
              hookImmanant k (principalSubmatrix M (S ∪ c.support))) := by
  let v₀ : {w : V // w ∉ S} := ⟨v, hv⟩
  rw [hookImmanant_expand_vertex (principalSubmatrix M S) v₀ k,
    principalSubmatrix_apply, hookImmanant_principalSubmatrix_insert,
    hookImmanant_principalSubmatrix_insert]
  congr 1
  refine Finset.sum_bij (fun c₀ _ ↦ Equiv.Perm.ofSubtype c₀) ?_ ?_ ?_ ?_
  · intro c₀ hc₀
    obtain ⟨hc₀_cyc, hv₀_mem⟩ := (Finset.mem_filter.mp hc₀).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (isCycle_ofSubtype_iff c₀).mpr hc₀_cyc, ?_, ?_⟩
    · rw [Equiv.Perm.mem_support_ofSubtype]
      exact ⟨hv, hv₀_mem⟩
    · rw [Finset.disjoint_left]
      intro x hx hxS
      exact ((Equiv.Perm.mem_support_ofSubtype x c₀).mp hx).1 hxS
  · intro _ _ _ _ h
    exact Equiv.Perm.ofSubtype_injective h
  · intro c hc
    obtain ⟨hc_cyc, hv_mem, hdisj⟩ := (Finset.mem_filter.mp hc).2
    have hinv : ∀ x : V, c x ∉ S ↔ x ∉ S := fun x ↦ by
      by_cases hx : x ∈ c.support
      · have hcx : c x ∈ c.support := Equiv.Perm.apply_mem_support.mpr hx
        exact ⟨fun _ ↦ Finset.disjoint_left.mp hdisj hx,
          fun _ ↦ Finset.disjoint_left.mp hdisj hcx⟩
      · rw [Equiv.Perm.notMem_support.mp hx]
    let c₀ : Equiv.Perm {w : V // w ∉ S} := c.subtypePerm hinv
    have hof : Equiv.Perm.ofSubtype c₀ = c := by
      refine Equiv.ext fun x ↦ ?_
      by_cases hx : x ∉ S
      · rw [Equiv.Perm.ofSubtype_apply_of_mem c₀ hx, Equiv.Perm.subtypePerm_apply]
      · rw [Equiv.Perm.ofSubtype_apply_of_not_mem c₀ hx]
        have hx_not : x ∉ c.support := fun hmem ↦ hx (Finset.disjoint_left.mp hdisj hmem)
        exact (Equiv.Perm.notMem_support.mp hx_not).symm
    refine ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hof⟩
    · rw [← isCycle_ofSubtype_iff, hof]
      exact hc_cyc
    · rw [Equiv.Perm.mem_support, ne_eq, Subtype.ext_iff, Equiv.Perm.subtypePerm_apply]
      exact Equiv.Perm.mem_support.mp hv_mem
  · intro c₀ _
    have hsupp : (Equiv.Perm.ofSubtype c₀).support =
        c₀.support.map ⟨Subtype.val, Subtype.val_injective⟩ :=
      Equiv.Perm.support_ofSubtype c₀
    have hcard : (Equiv.Perm.ofSubtype c₀).support.card = c₀.support.card := by
      rw [hsupp, Finset.card_map]
    have hprod :
        ∏ i ∈ c₀.support, (principalSubmatrix M S) i (c₀ i) =
          ∏ i ∈ (Equiv.Perm.ofSubtype c₀).support, M i ((Equiv.Perm.ofSubtype c₀) i) := by
      rw [hsupp, Finset.prod_map]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [principalSubmatrix_apply, Function.Embedding.coeFn_mk,
        Equiv.Perm.ofSubtype_apply_of_mem c₀ i.2]
    rw [hprod, hcard, hookImmanant_principalSubmatrix_principalSubmatrix,
      hookImmanant_principalSubmatrix_principalSubmatrix, hsupp]

/-- **Master unified cycle expansion for principal submatrices (`hookImmanantPoly`)**: expands
`hookImmanantPoly k (principalSubmatrix M S)` at any vertex `v ∉ S` into the fixed-point minor
`insert v S` plus the sum over all permutation cycles `c` through `v` disjoint from `S`. -/
theorem hookImmanantPoly_principalSubmatrix_expand_vertex {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] (M : Matrix V V R) (S : Finset V) {v : V} (hv : v ∉ S) (k : ℤ) :
    hookImmanantPoly k (principalSubmatrix M S) =
      (Polynomial.X - Polynomial.C (M v v)) *
        (hookImmanantPoly (k - 1) (principalSubmatrix M (insert v S)) +
          hookImmanantPoly k (principalSubmatrix M (insert v S))) +
      ∑ c ∈ Finset.univ.filter
          (fun c : Equiv.Perm V ↦ c.IsCycle ∧ v ∈ c.support ∧ Disjoint c.support S),
        (∏ i ∈ c.support, (-Polynomial.C (M i (c i)))) *
          (hookImmanantPoly (k - c.support.card) (principalSubmatrix M (S ∪ c.support)) +
            (-1 : R[X]) ^ (c.support.card - 1) *
              hookImmanantPoly k (principalSubmatrix M (S ∪ c.support))) := by
  let A : Matrix V V R[X] := (Polynomial.X : R[X]) • (1 : Matrix V V R[X]) - M.map Polynomial.C
  have hA := hookImmanant_principalSubmatrix_expand_vertex A S hv k
  have hdiag : A v v = Polynomial.X - Polynomial.C (M v v) := by simp [A]
  rw [← hookImmanant_charMatrix_principalSubmatrix k M S]
  change hookImmanant k (principalSubmatrix A S) = _
  rw [hA, hdiag, hookImmanant_charMatrix_principalSubmatrix,
    hookImmanant_charMatrix_principalSubmatrix]
  congr 1
  exact Finset.sum_congr rfl fun c _ ↦ charMatrix_cycle_term M S k c

/-- **Vertex permutation-cycle expansion for `hookImmanantPoly`**: expands `hookImmanantPoly k M`
along the cycle through `v`. -/
theorem hookImmanantPoly_expand_vertex {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (M : Matrix V V R) (v : V) (k : ℤ) :
    hookImmanantPoly k M =
      (Polynomial.X - Polynomial.C (M v v)) *
        (hookImmanantPoly (k - 1) (principalSubmatrix M {v}) +
          hookImmanantPoly k (principalSubmatrix M {v})) +
      ∑ c ∈ Finset.univ.filter (fun c : Equiv.Perm V ↦ c.IsCycle ∧ v ∈ c.support),
        (∏ i ∈ c.support, (-Polynomial.C (M i (c i)))) *
          (hookImmanantPoly (k - c.support.card) (principalSubmatrix M c.support) +
            (-1 : R[X]) ^ (c.support.card - 1) *
              hookImmanantPoly k (principalSubmatrix M c.support)) := by
  have h := hookImmanantPoly_principalSubmatrix_expand_vertex M ∅ (Finset.notMem_empty v) k
  rw [hookImmanantPoly_principalSubmatrix_empty,
    show insert v (∅ : Finset V) = {v} from rfl] at h
  rw [h]
  congr 1
  refine Finset.sum_congr ?_ fun c _ ↦ by rw [Finset.empty_union]
  ext c
  simp

/-- **Split-2-cycle vertex expansion for `hookImmanant`**: separates 2-cycles `Equiv.swap v u`
(`u ≠ v`, `u ∉ S`) from cycles of length `≥ 3` through `v` disjoint from `S`. -/
theorem hookImmanant_principalSubmatrix_expand_vertex_split_two {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] (M : Matrix V V R) (S : Finset V) {v : V} (hv : v ∉ S) (k : ℤ) :
    hookImmanant k (principalSubmatrix M S) =
      M v v *
        (hookImmanant (k - 1) (principalSubmatrix M (insert v S)) +
          hookImmanant k (principalSubmatrix M (insert v S))) +
      ∑ u ∈ Finset.univ.filter (fun u : V ↦ u ≠ v ∧ u ∉ S),
        M v u * M u v *
          (hookImmanant (k - 2) (principalSubmatrix M (insert u (insert v S))) -
            hookImmanant k (principalSubmatrix M (insert u (insert v S)))) +
      ∑ c ∈ Finset.univ.filter
          (fun c : Equiv.Perm V ↦
            c.IsCycle ∧ 3 ≤ c.support.card ∧ v ∈ c.support ∧ Disjoint c.support S),
        (∏ i ∈ c.support, M i (c i)) *
          (hookImmanant (k - c.support.card) (principalSubmatrix M (S ∪ c.support)) +
            (-1 : R) ^ (c.support.card - 1) *
              hookImmanant k (principalSubmatrix M (S ∪ c.support))) := by
  rw [hookImmanant_principalSubmatrix_expand_vertex M S hv k, add_assoc]
  congr 1
  set F := Finset.univ.filter
    (fun c : Equiv.Perm V ↦ c.IsCycle ∧ v ∈ c.support ∧ Disjoint c.support S)
  rw [← Finset.sum_filter_add_sum_filter_not F (fun c ↦ c.support.card = 2)]
  congr 1
  · refine (Finset.sum_bij (fun u _ ↦ Equiv.swap v u) ?_ ?_ ?_ ?_).symm
    · intro u hu
      obtain ⟨huv, huS⟩ := (Finset.mem_filter.mp hu).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Equiv.Perm.isCycle_swap huv.symm, ?_, ?_⟩, Equiv.Perm.card_support_swap huv.symm⟩
      · rw [Equiv.Perm.support_swap huv.symm]
        exact Finset.mem_insert_self v {u}
      · rw [Equiv.Perm.support_swap huv.symm, Finset.disjoint_insert_left,
          Finset.disjoint_singleton_left]
        exact ⟨hv, huS⟩
    · intro u₁ _ u₂ _ h
      have hv_eq := congrArg (fun p : Equiv.Perm V ↦ p v) h
      simpa using hv_eq
    · intro c hc
      obtain ⟨hcF, hcard⟩ := Finset.mem_filter.mp hc
      obtain ⟨hc_cyc, hv_mem, hdisj⟩ := (Finset.mem_filter.mp hcF).2
      have hcv : c v ≠ v := Equiv.Perm.mem_support.mp hv_mem
      have hcv_notS : c v ∉ S :=
        Finset.disjoint_left.mp hdisj (Equiv.Perm.apply_mem_support.mpr hv_mem)
      exact ⟨c v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcv, hcv_notS⟩,
        (isCycle_eq_swap_of_card_support_eq_two hc_cyc hcard hv_mem).symm⟩
    · intro u hu
      obtain ⟨huv, _⟩ := (Finset.mem_filter.mp hu).2
      have hsupp : (Equiv.swap v u).support = {v, u} := Equiv.Perm.support_swap huv.symm
      have hcard : (Equiv.swap v u).support.card = 2 := Equiv.Perm.card_support_swap huv.symm
      have hprod : ∏ i ∈ (Equiv.swap v u).support, M i ((Equiv.swap v u) i) = M v u * M u v := by
        rw [hsupp, Finset.prod_pair huv.symm, Equiv.swap_apply_left, Equiv.swap_apply_right]
      have hset : S ∪ (Equiv.swap v u).support = insert u (insert v S) := by
        rw [hsupp]
        ext w
        simp [or_left_comm]
      rw [hprod, hcard, hookImmanant_principalSubmatrix_congr hset (k - (2 : ℕ)) M,
        hookImmanant_principalSubmatrix_congr hset k M, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
      ring
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext c
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hc_cyc, hv_mem, hdisj⟩, hne⟩
      have h2 : 2 ≤ c.support.card := hc_cyc.two_le_card_support
      exact ⟨hc_cyc, by omega, hv_mem, hdisj⟩
    · rintro ⟨hc_cyc, h3, hv_mem, hdisj⟩
      exact ⟨⟨hc_cyc, hv_mem, hdisj⟩, by omega⟩

/-- **Split-2-cycle vertex expansion for `hookImmanantPoly`**: separates 2-cycles `Equiv.swap v u`
(`u ≠ v`, `u ∉ S`) from cycles of length `≥ 3` through `v` disjoint from `S`, recording
`(-C (M v u)) * (-C (M u v)) = C (M v u * M u v)` and `(-1)^(2-1) = -1`. -/
theorem hookImmanantPoly_principalSubmatrix_expand_vertex_split_two {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] (M : Matrix V V R) (S : Finset V) {v : V} (hv : v ∉ S) (k : ℤ) :
    hookImmanantPoly k (principalSubmatrix M S) =
      (Polynomial.X - Polynomial.C (M v v)) *
        (hookImmanantPoly (k - 1) (principalSubmatrix M (insert v S)) +
          hookImmanantPoly k (principalSubmatrix M (insert v S))) +
      ∑ u ∈ Finset.univ.filter (fun u : V ↦ u ≠ v ∧ u ∉ S),
        Polynomial.C (M v u * M u v) *
          (hookImmanantPoly (k - 2) (principalSubmatrix M (insert u (insert v S))) -
            hookImmanantPoly k (principalSubmatrix M (insert u (insert v S)))) +
      ∑ c ∈ Finset.univ.filter
          (fun c : Equiv.Perm V ↦
            c.IsCycle ∧ 3 ≤ c.support.card ∧ v ∈ c.support ∧ Disjoint c.support S),
        (∏ i ∈ c.support, (-Polynomial.C (M i (c i)))) *
          (hookImmanantPoly (k - c.support.card) (principalSubmatrix M (S ∪ c.support)) +
            (-1 : R[X]) ^ (c.support.card - 1) *
              hookImmanantPoly k (principalSubmatrix M (S ∪ c.support))) := by
  let A : Matrix V V R[X] := (Polynomial.X : R[X]) • (1 : Matrix V V R[X]) - M.map Polynomial.C
  have hA := hookImmanant_principalSubmatrix_expand_vertex_split_two A S hv k
  have hdiag : A v v = Polynomial.X - Polynomial.C (M v v) := by simp [A]
  rw [← hookImmanant_charMatrix_principalSubmatrix k M S]
  change hookImmanant k (principalSubmatrix A S) = _
  rw [hA, hdiag, hookImmanant_charMatrix_principalSubmatrix,
    hookImmanant_charMatrix_principalSubmatrix]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    obtain ⟨huv, _⟩ := (Finset.mem_filter.mp hu).2
    have hvu : A v u = -Polynomial.C (M v u) := charMatrix_apply_ne M huv.symm
    have huv' : A u v = -Polynomial.C (M u v) := charMatrix_apply_ne M huv
    rw [hvu, huv', hookImmanant_charMatrix_principalSubmatrix,
      hookImmanant_charMatrix_principalSubmatrix, neg_mul_neg, ← map_mul]
  · exact Finset.sum_congr rfl fun c _ ↦ charMatrix_cycle_term M S k c

end VertexExpansion

end Papers.arxiv_2508_17743
