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

public import Mathlib.Data.Matrix.Basis
public import Papers.arxiv_2508_17743.HookImmanant

import Mathlib.Tactic.Ring

/-!
# Principal Submatrices, Single-Diagonal Perturbations, and Boundary Collapses

This module develops principal submatrices `principalSubmatrix M S` obtained by deleting rows and
columns in `S : Finset V`, single-diagonal-entry perturbations `Matrix.single u u c`, $k = 2$
principal-minor formulas, and unconditional $k = 1$ (`charpoly` / `det`) and $k = |V|$
(`permanentPoly` / `permanent`) boundary-collapse identities holding across both nonempty and
empty deleted submatrices.

## Main declarations

- **Principal submatrices and nesting/congruence identities**: `principalSubmatrix`,
  `principalSubmatrix_def`, `principalSubmatrix_apply`, `principalSubmatrix_charmatrix`, and
  empty/congruence/nested/insert/pair identities for `hookImmanant`, `hookImmanantPoly`,
  `Matrix.charpoly`, `permanentPoly`, and `Matrix.permanent`.
- **Second hook immanant and polynomial via principal minors**:
  `hookImmanant_two_eq_principalSubmatrix` and `hookImmanantPoly_two_eq_charpoly`.
- **Single-diagonal-entry perturbations**: `hookImmanant_add_single`,
  `hookImmanantPoly_add_single`, `charpoly_add_single`, `det_add_single`,
  `permanentPoly_add_single`, and `permanent_add_single`.
- **Boundary-collapse identities for $k = 1$ and $k = |V|$**: singleton, pair, and arbitrary
  cycle-set collapses reducing `hookImmanantPoly` and `hookImmanant` at $k = 1$ to
  `Matrix.charpoly` / `Matrix.det` and at $k = |V|$ to `permanentPoly` / `Matrix.permanent`.

## Source correspondence

Corresponds to the principal-submatrix, single-diagonal perturbation, and $k \in \{1, 2, n\}$
specialization infrastructure of `arXiv:2508.17743v1`:
- Section 1 & Section 2: `principalSubmatrix`,
  `hookImmanant_add_single`, and `hookImmanantPoly_add_single`.
- Section 4 (`\label{coro4.1}`–`\label{the4.7}`): `hookImmanant_two_eq_principalSubmatrix`,
  `hookImmanantPoly_two_eq_charpoly`, `charpoly_add_single`, and the $k = 1$ and $k = |V|$
  boundary-collapse lemmas under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Polynomial

namespace Papers.arxiv_2508_17743

section PrincipalSubmatrix

variable {V R : Type*}

/-- Principal submatrix of `M : Matrix V V R` obtained by deleting all rows and columns indexed by
vertices in `S : Finset V`. -/
def principalSubmatrix (M : Matrix V V R) (S : Finset V) :
    Matrix {w : V // w ∉ S} {w : V // w ∉ S} R :=
  M.submatrix Subtype.val Subtype.val

/-- Definitional unfolding of `principalSubmatrix`. -/
theorem principalSubmatrix_def (M : Matrix V V R) (S : Finset V) :
    principalSubmatrix M S = M.submatrix Subtype.val Subtype.val := by rfl

/-- Entry evaluation for `principalSubmatrix`. -/
@[simp, grind =]
theorem principalSubmatrix_apply (M : Matrix V V R) (S : Finset V) (i j : {w : V // w ∉ S}) :
    principalSubmatrix M S i j = M i.1 j.1 := by rfl

/-- Principal submatrices distribute over matrix addition. -/
@[simp]
theorem principalSubmatrix_add [Add R] (M N : Matrix V V R) (S : Finset V) :
    principalSubmatrix (M + N) S = principalSubmatrix M S + principalSubmatrix N S := by rfl

/-- Principal submatrices distribute over matrix subtraction. -/
@[simp]
theorem principalSubmatrix_sub [Sub R] (M N : Matrix V V R) (S : Finset V) :
    principalSubmatrix (M - N) S = principalSubmatrix M S - principalSubmatrix N S := by rfl

/-- Principal submatrices commute with scalar multiplication. -/
@[simp]
theorem principalSubmatrix_smul {α : Type*} [SMul α R] (c : α) (M : Matrix V V R) (S : Finset V) :
    principalSubmatrix (c • M) S = c • principalSubmatrix M S := by rfl

/-- Any principal submatrix of the identity matrix is the identity matrix. -/
@[simp]
theorem principalSubmatrix_one [DecidableEq V] [Zero R] [One R] (S : Finset V) :
    principalSubmatrix (1 : Matrix V V R) S = 1 := by
  ext i j; by_cases h : i = j; · subst h; simp
  · simp [h, Subtype.coe_ne_coe.mpr h]

/-- Principal submatrices commute with entrywise maps `Matrix.map`. -/
@[simp]
theorem principalSubmatrix_map {R' : Type*} (M : Matrix V V R) (f : R → R') (S : Finset V) :
    principalSubmatrix (M.map f) S = (principalSubmatrix M S).map f := by rfl

/-- Principal submatrices commute with `Matrix.charmatrix`. -/
@[simp]
theorem principalSubmatrix_charmatrix [Fintype V] [DecidableEq V] [CommRing R] (M : Matrix V V R)
    (S : Finset V) :
    principalSubmatrix M.charmatrix S = (principalSubmatrix M S).charmatrix := by
  refine Matrix.ext fun i j ↦ ?_
  by_cases h : i = j; · subst h; simp
  · simp [h, Subtype.coe_ne_coe.mpr h]

/-- Deleting the empty set of vertices leaves `hookImmanant` invariant. -/
theorem hookImmanant_principalSubmatrix_empty [Fintype V] [DecidableEq V] [CommRing R] (k : ℤ)
    (M : Matrix V V R) :
    hookImmanant k (principalSubmatrix M (∅ : Finset V)) = hookImmanant k M :=
  hookImmanant_submatrix_equiv (Equiv.subtypeUnivEquiv fun w ↦ Finset.notMem_empty w) k M

/-- Deleting the empty set of vertices leaves `hookImmanantPoly` invariant. -/
theorem hookImmanantPoly_principalSubmatrix_empty [Fintype V] [DecidableEq V] [CommRing R] (k : ℤ)
    (M : Matrix V V R) :
    hookImmanantPoly k (principalSubmatrix M (∅ : Finset V)) = hookImmanantPoly k M :=
  hookImmanantPoly_submatrix_equiv (Equiv.subtypeUnivEquiv fun w ↦ Finset.notMem_empty w) k M

/-- Equal deleted vertex sets induce equal `hookImmanant` values. -/
theorem hookImmanant_principalSubmatrix_congr [Fintype V] [DecidableEq V] [CommRing R]
    {S T : Finset V} (hST : S = T) (k : ℤ) (M : Matrix V V R) :
    hookImmanant k (principalSubmatrix M S) = hookImmanant k (principalSubmatrix M T) := by
  subst hST; rfl

/-- Equal deleted vertex sets induce equal `hookImmanantPoly` values. -/
theorem hookImmanantPoly_principalSubmatrix_congr [Fintype V] [DecidableEq V] [CommRing R]
    {S T : Finset V} (hST : S = T) (k : ℤ) (M : Matrix V V R) :
    hookImmanantPoly k (principalSubmatrix M S) =
      hookImmanantPoly k (principalSubmatrix M T) := by
  subst hST; rfl

/-- Equal deleted vertex sets induce equal `Matrix.charpoly` values. -/
theorem charpoly_principalSubmatrix_congr [Fintype V] [DecidableEq V] [CommRing R]
    {S T : Finset V} (hST : S = T) (M : Matrix V V R) :
    (principalSubmatrix M S).charpoly = (principalSubmatrix M T).charpoly := by
  subst hST; rfl

/-- Equal deleted vertex sets induce equal `permanentPoly` values. -/
theorem permanentPoly_principalSubmatrix_congr [Fintype V] [DecidableEq V] [CommRing R]
    {S T : Finset V} (hST : S = T) (M : Matrix V V R) :
    permanentPoly (principalSubmatrix M S) = permanentPoly (principalSubmatrix M T) := by
  subst hST; rfl

/-- Equal deleted vertex sets induce equal `Matrix.permanent` values. -/
theorem permanent_principalSubmatrix_congr [Fintype V] [DecidableEq V] [CommRing R]
    {S T : Finset V} (hST : S = T) (M : Matrix V V R) :
    (principalSubmatrix M S).permanent = (principalSubmatrix M T).permanent := by
  subst hST; rfl

private def principalSubmatrixNestEquiv [DecidableEq V] (S : Finset V)
    (T : Finset {w : V // w ∉ S}) :
    {x : {w : V // w ∉ S} // x ∉ T} ≃
      {w : V // w ∉ S ∪ T.map ⟨Subtype.val, Subtype.val_injective⟩} where
  toFun x := ⟨x.1.1, fun h ↦ by
    rcases Finset.mem_union.mp h with hS | hT
    · exact x.1.2 hS
    · obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp hT; exact x.2 (Subtype.ext hyx ▸ hy)⟩
  invFun w := ⟨⟨w.1, fun h ↦ w.2 (Finset.mem_union_left _ h)⟩, fun h ↦
    w.2 (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨_, h, rfl⟩))⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Nested principal submatrices have the same `hookImmanant` as deleting the union of the two
vertex sets. -/
theorem hookImmanant_principalSubmatrix_principalSubmatrix [Fintype V] [DecidableEq V]
    [CommRing R] (k : ℤ) (M : Matrix V V R) (S : Finset V) (T : Finset {w : V // w ∉ S}) :
    hookImmanant k (principalSubmatrix (principalSubmatrix M S) T) =
      hookImmanant k (principalSubmatrix M (S ∪ T.map ⟨Subtype.val, Subtype.val_injective⟩)) := by
  let e := principalSubmatrixNestEquiv S T
  let U := S ∪ T.map ⟨Subtype.val, Subtype.val_injective⟩
  have hmat : principalSubmatrix (principalSubmatrix M S) T =
      (principalSubmatrix M U).submatrix e e := by
    ext i j; simp [e, U, principalSubmatrixNestEquiv]
  rw [hmat]; exact hookImmanant_submatrix_equiv e k _

/-- Nested principal submatrices have the same `hookImmanantPoly` as deleting the union of the
two vertex sets. -/
theorem hookImmanantPoly_principalSubmatrix_principalSubmatrix [Fintype V] [DecidableEq V]
    [CommRing R] (k : ℤ) (M : Matrix V V R) (S : Finset V) (T : Finset {w : V // w ∉ S}) :
    hookImmanantPoly k (principalSubmatrix (principalSubmatrix M S) T) =
      hookImmanantPoly k
        (principalSubmatrix M (S ∪ T.map ⟨Subtype.val, Subtype.val_injective⟩)) := by
  let e := principalSubmatrixNestEquiv S T
  let U := S ∪ T.map ⟨Subtype.val, Subtype.val_injective⟩
  have hmat : principalSubmatrix (principalSubmatrix M S) T =
      (principalSubmatrix M U).submatrix e e := by
    ext i j; simp [e, U, principalSubmatrixNestEquiv]
  rw [hmat]; exact hookImmanantPoly_submatrix_equiv e k _

/-- Deleting a single vertex `⟨v, hv⟩` from `principalSubmatrix M S` preserves `hookImmanant` up
to replacing `S` by `insert v S`. -/
theorem hookImmanant_principalSubmatrix_insert [Fintype V] [DecidableEq V] [CommRing R] (k : ℤ)
    (M : Matrix V V R) (S : Finset V) {v : V} (hv : v ∉ S) :
    hookImmanant k (principalSubmatrix (principalSubmatrix M S) {(⟨v, hv⟩ : {w : V // w ∉ S})}) =
      hookImmanant k (principalSubmatrix M (insert v S)) := by
  rw [hookImmanant_principalSubmatrix_principalSubmatrix]
  refine hookImmanant_principalSubmatrix_congr ?_ k M
  rw [Finset.map_singleton, Function.Embedding.coeFn_mk, Finset.union_singleton]

/-- Deleting a single vertex `⟨v, hv⟩` from `principalSubmatrix M S` preserves `hookImmanantPoly`
up to replacing `S` by `insert v S`. -/
theorem hookImmanantPoly_principalSubmatrix_insert [Fintype V] [DecidableEq V] [CommRing R]
    (k : ℤ) (M : Matrix V V R) (S : Finset V) {v : V} (hv : v ∉ S) :
    hookImmanantPoly k
        (principalSubmatrix (principalSubmatrix M S) {(⟨v, hv⟩ : {w : V // w ∉ S})}) =
      hookImmanantPoly k (principalSubmatrix M (insert v S)) := by
  rw [hookImmanantPoly_principalSubmatrix_principalSubmatrix]
  refine hookImmanantPoly_principalSubmatrix_congr ?_ k M
  rw [Finset.map_singleton, Function.Embedding.coeFn_mk, Finset.union_singleton]

/-- Deleting two vertices `⟨v, hv⟩, ⟨u, hu⟩` from `principalSubmatrix M S` preserves
`hookImmanant` up to replacing `S` by `insert u (insert v S)`. -/
theorem hookImmanant_principalSubmatrix_pair_insert [Fintype V] [DecidableEq V] [CommRing R]
    (k : ℤ) (M : Matrix V V R) (S : Finset V) {u v : V} (hv : v ∉ S) (hu : u ∉ S) :
    hookImmanant k
        (principalSubmatrix (principalSubmatrix M S) {(⟨v, hv⟩ : {w : V // w ∉ S}), ⟨u, hu⟩}) =
      hookImmanant k (principalSubmatrix M (insert u (insert v S))) := by
  rw [hookImmanant_principalSubmatrix_principalSubmatrix]
  exact hookImmanant_principalSubmatrix_congr (by ext w; simp [or_left_comm]) k M

/-- Deleting two vertices `⟨v, hv⟩, ⟨u, hu⟩` from `principalSubmatrix M S` preserves
`hookImmanantPoly` up to replacing `S` by `insert u (insert v S)`. -/
theorem hookImmanantPoly_principalSubmatrix_pair_insert [Fintype V] [DecidableEq V] [CommRing R]
    (k : ℤ) (M : Matrix V V R) (S : Finset V) {u v : V} (hv : v ∉ S) (hu : u ∉ S) :
    hookImmanantPoly k
        (principalSubmatrix (principalSubmatrix M S) {(⟨v, hv⟩ : {w : V // w ∉ S}), ⟨u, hu⟩}) =
      hookImmanantPoly k (principalSubmatrix M (insert u (insert v S))) := by
  rw [hookImmanantPoly_principalSubmatrix_principalSubmatrix]
  exact hookImmanantPoly_principalSubmatrix_congr (by ext w; simp [or_left_comm]) k M

/-- Deleting `v` from `principalSubmatrix M {u}` gives the same `hookImmanant` as
`principalSubmatrix M {u, v}`. -/
theorem hookImmanant_principalSubmatrix_singleton_singleton [Fintype V] [DecidableEq V]
    [CommRing R] (k : ℤ) (M : Matrix V V R) {u v : V} (hv : v ∉ ({u} : Finset V)) :
    hookImmanant k
        (principalSubmatrix (principalSubmatrix M {u})
          {(⟨v, hv⟩ : {w : V // w ∉ ({u} : Finset V)})}) =
      hookImmanant k (principalSubmatrix M {u, v}) := by
  rw [hookImmanant_principalSubmatrix_insert]
  exact hookImmanant_principalSubmatrix_congr (Finset.pair_comm v u) k M

/-- Deleting `v` from `principalSubmatrix M {u}` gives the same `hookImmanantPoly` as
`principalSubmatrix M {u, v}`. -/
theorem hookImmanantPoly_principalSubmatrix_singleton_singleton [Fintype V] [DecidableEq V]
    [CommRing R] (k : ℤ) (M : Matrix V V R) {u v : V} (hv : v ∉ ({u} : Finset V)) :
    hookImmanantPoly k
        (principalSubmatrix (principalSubmatrix M {u})
          {(⟨v, hv⟩ : {w : V // w ∉ ({u} : Finset V)})}) =
      hookImmanantPoly k (principalSubmatrix M {u, v}) := by
  rw [hookImmanantPoly_principalSubmatrix_insert]
  exact hookImmanantPoly_principalSubmatrix_congr (Finset.pair_comm v u) k M

/-- Swapping the two vertices in `principalSubmatrix M {u, v}` preserves `hookImmanant`. -/
theorem hookImmanant_principalSubmatrix_pair_comm [Fintype V] [DecidableEq V] [CommRing R]
    (k : ℤ) (M : Matrix V V R) (u v : V) :
    hookImmanant k (principalSubmatrix M {u, v}) = hookImmanant k (principalSubmatrix M {v, u}) :=
  hookImmanant_principalSubmatrix_congr (Finset.pair_comm u v) k M

/-- Swapping the two vertices in `principalSubmatrix M {u, v}` preserves `hookImmanantPoly`. -/
theorem hookImmanantPoly_principalSubmatrix_pair_comm [Fintype V] [DecidableEq V] [CommRing R]
    (k : ℤ) (M : Matrix V V R) (u v : V) :
    hookImmanantPoly k (principalSubmatrix M {u, v}) =
      hookImmanantPoly k (principalSubmatrix M {v, u}) :=
  hookImmanantPoly_principalSubmatrix_congr (Finset.pair_comm u v) k M

/-- Swapping the two vertices in `principalSubmatrix M {u, v}` preserves `Matrix.charpoly`. -/
theorem charpoly_principalSubmatrix_pair_comm [Fintype V] [DecidableEq V] [CommRing R]
    (M : Matrix V V R) (u v : V) :
    (principalSubmatrix M {u, v}).charpoly = (principalSubmatrix M {v, u}).charpoly :=
  charpoly_principalSubmatrix_congr (Finset.pair_comm u v) M

/-- Swapping the two vertices in `principalSubmatrix M {u, v}` preserves `permanentPoly`. -/
theorem permanentPoly_principalSubmatrix_pair_comm [Fintype V] [DecidableEq V] [CommRing R]
    (M : Matrix V V R) (u v : V) :
    permanentPoly (principalSubmatrix M {u, v}) = permanentPoly (principalSubmatrix M {v, u}) :=
  permanentPoly_principalSubmatrix_congr (Finset.pair_comm u v) M

/-- Swapping the two vertices in `principalSubmatrix M {u, v}` preserves `Matrix.permanent`. -/
theorem permanent_principalSubmatrix_pair_comm [Fintype V] [DecidableEq V] [CommRing R]
    (M : Matrix V V R) (u v : V) :
    (principalSubmatrix M {u, v}).permanent = (principalSubmatrix M {v, u}).permanent :=
  permanent_principalSubmatrix_congr (Finset.pair_comm u v) M

/-- On a nonempty vertex type, the second hook immanant satisfies
`hookImmanant 2 M = ∑ v : V, M v v * (principalSubmatrix M {v}).det - M.det`. -/
theorem hookImmanant_two_eq_principalSubmatrix [Fintype V] [Nonempty V] [DecidableEq V]
    [CommRing R] (M : Matrix V V R) :
    hookImmanant 2 M = ∑ v : V, M v v * (principalSubmatrix M {v}).det - M.det := by
  rw [hookImmanant_two_eq]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  let e : {w : V // w ∉ ({v} : Finset V)} ≃ {w : V // w ≠ v} :=
    Equiv.subtypeEquivRight fun _ ↦ Finset.notMem_singleton
  have hsub : principalSubmatrix M {v} =
      (M.submatrix (Subtype.val : {w : V // w ≠ v} → V) Subtype.val).submatrix e e := by
    ext i j; simp [e]
  rw [hsub, Matrix.det_submatrix_equiv_self]

/-- On a nonempty vertex type, the second hook immanantal polynomial expands via principal
characteristic polynomials `(principalSubmatrix M {v}).charpoly`. -/
theorem hookImmanantPoly_two_eq_charpoly [Fintype V] [Nonempty V] [DecidableEq V] [CommRing R]
    (M : Matrix V V R) :
    hookImmanantPoly 2 M =
      ∑ v : V, (Polynomial.X - Polynomial.C (M v v)) * (principalSubmatrix M {v}).charpoly -
        M.charpoly := by
  rw [hookImmanantPoly_eq_hookImmanant_charmatrix, hookImmanant_two_eq_principalSubmatrix]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Matrix.charmatrix_apply_eq, principalSubmatrix_charmatrix]
  rfl

end PrincipalSubmatrix

section DiagonalSinglePerturbation

private def fixComplEquiv {V : Type*} [DecidableEq V] (u : V) :
    {σ : Equiv.Perm V // σ u = u} ≃ Equiv.Perm {w : V // w ∉ ({u} : Finset V)} where
  toFun σ := σ.1.subtypePerm fun w ↦ by
    have hu : σ.1 u = u := σ.2
    simp only [Finset.mem_singleton, not_iff_not]
    exact ⟨fun heq ↦ σ.1.injective (heq.trans hu.symm), fun heq ↦ heq ▸ hu⟩
  invFun τ := ⟨Equiv.Perm.ofSubtype τ, Equiv.Perm.ofSubtype_apply_of_not_mem τ (by simp)⟩
  left_inv σ := Subtype.ext (Equiv.Perm.ofSubtype_subtypePerm _ fun w hw heq ↦
    hw (by simp only [Finset.mem_singleton] at heq; rw [heq, σ.2]))
  right_inv τ := Equiv.ext fun ⟨w, hw⟩ ↦ Subtype.ext (Equiv.Perm.ofSubtype_apply_of_mem τ hw)

private theorem hookChar_ofSubtype_compl_singleton_aux {V : Type*} [Fintype V] [DecidableEq V]
    (u : V) (τ : Equiv.Perm {w : V // w ∉ ({u} : Finset V)}) (k : ℤ) :
    hookChar (Equiv.Perm.ofSubtype τ) k = hookChar τ (k - 1) + hookChar τ k := by
  let σ : Equiv.Perm V := Equiv.Perm.ofSubtype τ
  let P : V → Prop := fun w ↦ w ∈ ({u} : Finset V)
  have hfix : σ u = u := Equiv.Perm.ofSubtype_apply_of_not_mem τ (by simp)
  have hstab : ∀ w : V, P (σ w) ↔ P w := fun w ↦ by
    simp only [P, Finset.mem_singleton]
    exact ⟨fun h ↦ σ.injective (h.trans hfix.symm), fun h ↦ h ▸ hfix⟩
  have hfull := Equiv.Perm.fullCycleType_eq_add_subtypePerm σ P hstab
  have hsub1 : (σ.subtypePerm hstab).fullCycleType = {1} := by
    let u₀ : {w : V // P w} := ⟨u, by simp [P]⟩
    have hall : ∀ y : {w : V // P w}, (σ.subtypePerm hstab).SameCycle u₀ y := fun y ↦ by
      have hy : y = u₀ := Subtype.ext (Finset.mem_singleton.mp y.2); rw [hy]
    rw [Equiv.Perm.fullCycleType_of_forall_sameCycle _ hall]
    have hcard : Fintype.card {w : V // P w} = 1 := by
      rw [Fintype.card_eq_one_iff]; exact ⟨u₀, fun y ↦ Subtype.ext (Finset.mem_singleton.mp y.2)⟩
    rw [hcard]
  have hsub2 : σ.subtypePerm (p := fun w : V ↦ ¬ P w) (fun w ↦ not_congr (hstab w)) = τ := by
    ext ⟨w, hw⟩; exact Equiv.Perm.ofSubtype_apply_of_mem τ hw
  have hfull' : σ.fullCycleType = {1} + τ.fullCycleType := by
    rw [hfull]; congr 1
    · convert hsub1 using 2
    · convert congrArg Equiv.Perm.fullCycleType hsub2
  rw [Equiv.Perm.fullCycleType_def, Equiv.Perm.fullCycleType_def] at hfull'
  have hparts : σ.partition.parts = 1 ::ₘ τ.partition.parts := by
    simpa [Multiset.singleton_add] using hfull'
  have : Nonempty V := ⟨u⟩
  simpa using hookChar_eq_add_of_partition_parts σ τ hparts k

/-- Perturbing entry `(u, u)` by `c` adds `c * (d_{k-1}(M_u) + d_k(M_u))` to `d_k(M)`. -/
theorem hookImmanant_add_single {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (M : Matrix V V R) (u : V) (c : R) (k : ℤ) :
    hookImmanant k (M + Matrix.single u u c) =
      hookImmanant k M +
        c * (hookImmanant (k - 1) (principalSubmatrix M {u}) +
          hookImmanant k (principalSubmatrix M {u})) := by
  let rowAdd : V → R := fun j ↦ if j = u then c else 0
  have hmat : M + Matrix.single u u c = M.updateRow u (M u + rowAdd) := by
    ext i j
    by_cases hi : i = u
    · rw [hi]; by_cases hj : j = u
      · rw [hj]; simp [rowAdd]
      · simp [hj, Ne.symm hj, rowAdd]
    · simp [hi, Ne.symm hi]
  have hself : M.updateRow u (M u) = M := by ext i j; by_cases hi : i = u <;> simp [hi]
  have hlin := immanant_updateRow_add (χ := fun σ : Equiv.Perm V ↦ (hookChar σ k : R))
    (fun σ ↦ by simp) M u (M u) rowAdd
  rw [hself] at hlin
  conv_lhs => rw [hmat, hookImmanant_def, hlin]
  rw [← hookImmanant_def, ← hookImmanant_def]; congr 1; rw [hookImmanant_eq_sum]
  have hfilt :
      ∑ σ : Equiv.Perm V, (hookChar σ k : R) * ∏ i : V, (M.updateRow u rowAdd) i (σ i) =
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm V ↦ σ u = u),
          (hookChar σ k : R) * ∏ i : V, (M.updateRow u rowAdd) i (σ i) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases h : σ u = u; · simp [h]
    · have hu : (M.updateRow u rowAdd) u (σ u) = 0 := by simp [rowAdd, h]
      rw [ite_eq_right_of_eq_false _ _ (eq_false h),
        Finset.prod_eq_zero (Finset.mem_univ u) hu, mul_zero]
  rw [hfilt, ← Finset.sum_coe_sort (Finset.univ.filter (fun σ : Equiv.Perm V ↦ σ u = u))]
  let eSub : Finset.univ.filter (fun σ : Equiv.Perm V ↦ σ u = u) ≃
      Equiv.Perm {w : V // w ∉ ({u} : Finset V)} :=
    (Equiv.subtypeEquivRight fun σ ↦ by simp).trans (fixComplEquiv u)
  have hbij :
      ∑ σ : Finset.univ.filter (fun σ : Equiv.Perm V ↦ σ u = u),
          (hookChar σ.1 k : R) * ∏ i : V, (M.updateRow u rowAdd) i (σ.1 i) =
        ∑ τ : Equiv.Perm {w : V // w ∉ ({u} : Finset V)},
          (hookChar (Equiv.Perm.ofSubtype τ) k : R) *
            (c * ∏ w : {w : V // w ∉ ({u} : Finset V)}, (principalSubmatrix M {u}) w (τ w)) := by
    refine (Equiv.sum_comp eSub.symm _).symm.trans (Finset.sum_congr rfl fun τ _ ↦ ?_)
    have hfix : (Equiv.Perm.ofSubtype τ) u = u :=
      Equiv.Perm.ofSubtype_apply_of_not_mem τ (by simp)
    have hprod :
        ∏ i : V, (M.updateRow u rowAdd) i ((Equiv.Perm.ofSubtype τ) i) =
          c * ∏ w : {w : V // w ∉ ({u} : Finset V)}, (principalSubmatrix M {u}) w (τ w) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u)]
      have hfst : (M.updateRow u rowAdd) u ((Equiv.Perm.ofSubtype τ) u) = c := by
        simp [rowAdd, hfix]
      rw [hfst]; congr 1
      refine Finset.prod_bij
        (fun w hw ↦ ⟨w, Finset.notMem_singleton.mpr (Finset.ne_of_mem_erase hw)⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun w _ ↦ ⟨w.1, Finset.mem_erase.mpr ⟨Finset.notMem_singleton.mp w.2, Finset.mem_univ _⟩,
          rfl⟩)
        (fun w hw ↦ by
          have hne : w ≠ u := Finset.ne_of_mem_erase hw
          have hnot : w ∉ ({u} : Finset V) := Finset.notMem_singleton.mpr hne
          change (M.updateRow u rowAdd) w ((Equiv.Perm.ofSubtype τ) w) =
            (principalSubmatrix M {u}) ⟨w, hnot⟩ (τ ⟨w, hnot⟩)
          rw [Matrix.updateRow_ne hne, Equiv.Perm.ofSubtype_apply_of_mem τ hnot,
            principalSubmatrix_apply])
    change (hookChar (Equiv.Perm.ofSubtype τ) k : R) *
        ∏ i : V, (M.updateRow u rowAdd) i ((Equiv.Perm.ofSubtype τ) i) = _
    rw [hprod]
  rw [hbij]
  simp_rw [hookChar_ofSubtype_compl_singleton_aux u _ k, Int.cast_add]
  have hsplit : ∀ τ : Equiv.Perm {w : V // w ∉ ({u} : Finset V)},
      ((hookChar τ (k - 1) : R) + (hookChar τ k : R)) *
          (c * ∏ w, (principalSubmatrix M {u}) w (τ w)) =
        c * ((hookChar τ (k - 1) : R) * ∏ w, (principalSubmatrix M {u}) w (τ w)) +
          c * ((hookChar τ k : R) * ∏ w, (principalSubmatrix M {u}) w (τ w)) := fun τ ↦ by ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← hookImmanant_eq_sum]
  ring

/-- Perturbing entry `(u, u)` by `c` subtracts `C c * (Φ_{k-1}(M_u, x) + Φ_k(M_u, x))` from
`Φ_k(M, x)`. -/
theorem hookImmanantPoly_add_single {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (M : Matrix V V R) (u : V) (c : R) (k : ℤ) :
    hookImmanantPoly k (M + Matrix.single u u c) =
      hookImmanantPoly k M -
        Polynomial.C c * (hookImmanantPoly (k - 1) (principalSubmatrix M {u}) +
          hookImmanantPoly k (principalSubmatrix M {u})) := by
  simp only [hookImmanantPoly_def]
  have hmat :
      (Polynomial.X : R[X]) • (1 : Matrix V V R[X]) -
          (M + Matrix.single u u c).map Polynomial.C =
        ((Polynomial.X : R[X]) • (1 : Matrix V V R[X]) - M.map Polynomial.C) +
          Matrix.single u u (-Polynomial.C c) := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hi : i = u
    · rw [hi]; by_cases hj : j = u
      · rw [hj]; simp; ring
      · simp [Ne.symm hj]
    · simp [Ne.symm hi]
  rw [hmat, hookImmanant_add_single]
  simp only [principalSubmatrix_sub, principalSubmatrix_smul, principalSubmatrix_one,
    principalSubmatrix_map]
  ring

end DiagonalSinglePerturbation

section BoundaryCollapse

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

private theorem card_subtype_notMem_eq (S : Finset V) :
    Fintype.card {w : V // w ∉ S} = Fintype.card V - S.card := by
  have h := Fintype.card_subtype_compl (fun w : V ↦ w ∈ S)
  rw [Fintype.card_coe] at h
  exact h

private theorem neg_one_pow_mul_self_ring {S : Type*} [CommRing S] (n : ℕ) :
    (-1 : S) ^ n * (-1 : S) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private theorem hookImmanant_zero_add_one {W S : Type*} [Fintype W] [DecidableEq W] [CommRing S]
    (A : Matrix W W S) : hookImmanant 0 A + hookImmanant 1 A = A.det := by
  rcases isEmpty_or_nonempty W with hE | hNE; · simp
  · rw [hookImmanant_of_lt_one (by omega), zero_add, hookImmanant_one_eq_det]

private theorem hookImmanantPoly_zero_add_one {W S : Type*} [Fintype W] [DecidableEq W]
    [CommRing S] (A : Matrix W W S) :
    hookImmanantPoly 0 A + hookImmanantPoly 1 A = A.charpoly := by
  rcases isEmpty_or_nonempty W with hE | hNE; · simp
  · rw [hookImmanantPoly_of_lt_one (by omega), zero_add, hookImmanantPoly_one_eq_charpoly]

/-- Singleton-submatrix $k = 1$ polynomial collapse to `(principalSubmatrix M {v}).charpoly`. -/
theorem hookImmanantPoly_zero_add_one_principalSubmatrix_singleton (M : Matrix V V R) (v : V) :
    hookImmanantPoly 0 (principalSubmatrix M {v}) +
        hookImmanantPoly 1 (principalSubmatrix M {v}) =
      (principalSubmatrix M {v}).charpoly := hookImmanantPoly_zero_add_one _

/-- Singleton-submatrix $k = 1$ immanant collapse to `(principalSubmatrix M {v}).det`. -/
theorem hookImmanant_zero_add_one_principalSubmatrix_singleton (M : Matrix V V R) (v : V) :
    hookImmanant 0 (principalSubmatrix M {v}) + hookImmanant 1 (principalSubmatrix M {v}) =
      (principalSubmatrix M {v}).det := hookImmanant_zero_add_one _

/-- Characteristic polynomial perturbation by a single diagonal entry `Matrix.single u u c`. -/
theorem charpoly_add_single (M : Matrix V V R) (u : V) (c : R) :
    (M + Matrix.single u u c).charpoly =
      M.charpoly - Polynomial.C c * (principalSubmatrix M {u}).charpoly := by
  have : Nonempty V := ⟨u⟩
  rw [← hookImmanantPoly_one_eq_charpoly, hookImmanantPoly_add_single,
    hookImmanantPoly_one_eq_charpoly, show (1 : ℤ) - 1 = 0 by rfl,
    hookImmanantPoly_zero_add_one_principalSubmatrix_singleton]

/-- Determinant perturbation by a single diagonal entry `Matrix.single u u c`. -/
theorem det_add_single (M : Matrix V V R) (u : V) (c : R) :
    (M + Matrix.single u u c).det = M.det + c * (principalSubmatrix M {u}).det := by
  have : Nonempty V := ⟨u⟩
  rw [← hookImmanant_one_eq_det, hookImmanant_add_single, hookImmanant_one_eq_det,
    show (1 : ℤ) - 1 = 0 by rfl, hookImmanant_zero_add_one_principalSubmatrix_singleton]

private theorem hookImmanant_neg_one_sub_one {W S : Type*} [Fintype W] [DecidableEq W]
    [CommRing S] (A : Matrix W W S) : hookImmanant (-1) A - hookImmanant 1 A = -A.det := by
  rcases isEmpty_or_nonempty W with hE | hNE; · simp [Int.negOnePow_def]
  · rw [hookImmanant_of_lt_one (by omega), zero_sub, hookImmanant_one_eq_det]

private theorem hookImmanantPoly_neg_one_sub_one {W S : Type*} [Fintype W] [DecidableEq W]
    [CommRing S] (A : Matrix W W S) :
    hookImmanantPoly (-1) A - hookImmanantPoly 1 A = -A.charpoly := by
  rcases isEmpty_or_nonempty W with hE | hNE; · simp [Int.negOnePow_def]
  · rw [hookImmanantPoly_of_lt_one (by omega), zero_sub, hookImmanantPoly_one_eq_charpoly]

private theorem hookImmanant_zero_add_neg_one {W S : Type*} [Fintype W] [CommRing S]
    (A : Matrix W W S) : hookImmanant 0 A + hookImmanant (-1) A = 0 := by
  rcases isEmpty_or_nonempty W with hE | hNE; · simp [Int.negOnePow_def]
  · rw [hookImmanant_of_lt_one (by omega), hookImmanant_of_lt_one (by omega), add_zero]

private theorem hookImmanantPoly_zero_add_neg_one {W S : Type*} [Fintype W] [DecidableEq W]
    [CommRing S] (A : Matrix W W S) : hookImmanantPoly 0 A + hookImmanantPoly (-1) A = 0 := by
  rcases isEmpty_or_nonempty W with hE | hNE; · simp [Int.negOnePow_def]
  · rw [hookImmanantPoly_of_lt_one (by omega), hookImmanantPoly_of_lt_one (by omega), add_zero]

/-- Pair-submatrix $k = 1$ polynomial difference collapse to
`-(principalSubmatrix M {u, v}).charpoly`. -/
theorem hookImmanantPoly_neg_one_sub_one_principalSubmatrix_pair (M : Matrix V V R) (u v : V) :
    hookImmanantPoly (-1) (principalSubmatrix M {u, v}) -
        hookImmanantPoly 1 (principalSubmatrix M {u, v}) =
      -(principalSubmatrix M {u, v}).charpoly := hookImmanantPoly_neg_one_sub_one _

/-- Pair-submatrix $k = 1$ immanant difference collapse to
`-(principalSubmatrix M {u, v}).det`. -/
theorem hookImmanant_neg_one_sub_one_principalSubmatrix_pair (M : Matrix V V R) (u v : V) :
    hookImmanant (-1) (principalSubmatrix M {u, v}) -
        hookImmanant 1 (principalSubmatrix M {u, v}) =
      -(principalSubmatrix M {u, v}).det := hookImmanant_neg_one_sub_one _

/-- Pair-submatrix polynomial vanishing at indices `0` and `-1`. -/
theorem hookImmanantPoly_zero_add_neg_one_principalSubmatrix_pair (M : Matrix V V R) (u v : V) :
    hookImmanantPoly 0 (principalSubmatrix M {u, v}) +
        hookImmanantPoly (-1) (principalSubmatrix M {u, v}) = 0 :=
  hookImmanantPoly_zero_add_neg_one _

/-- Pair-submatrix immanant vanishing at indices `0` and `-1`. -/
theorem hookImmanant_zero_add_neg_one_principalSubmatrix_pair (M : Matrix V V R) (u v : V) :
    hookImmanant 0 (principalSubmatrix M {u, v}) +
        hookImmanant (-1) (principalSubmatrix M {u, v}) = 0 := hookImmanant_zero_add_neg_one _

/-- Cycle-set $k = 1$ immanant collapse with leading sign `(-1) ^ S.card` for `1 ≤ S.card`. -/
theorem hookImmanant_one_sub_card_cycle_sign (M : Matrix V V R) {S : Finset V} (hS : 1 ≤ S.card) :
    (-1 : R) ^ S.card * hookImmanant (1 - S.card) (principalSubmatrix M S) -
        hookImmanant 1 (principalSubmatrix M S) = -(principalSubmatrix M S).det := by
  rcases isEmpty_or_nonempty {w : V // w ∉ S} with hE | hNE
  · rw [hookImmanant_isEmpty, hookImmanant_isEmpty,
      ite_eq_left_of_eq_true _ _ (eq_true (by omega : (1 : ℤ) - S.card ≤ 0)),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬ (1 : ℤ) ≤ 0)),
      Matrix.det_isEmpty, sub_zero]
    have hpow : (((Int.negOnePow (1 - (S.card : ℤ)) : ℤ) : R)) = (-1 : R) ^ (S.card - 1) := by
      rw [show (1 : ℤ) - S.card = -((S.card - 1 : ℕ) : ℤ) by omega, Int.negOnePow_neg,
        Int.coe_negOnePow_natCast, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rw [hpow, ← pow_add, show S.card + (S.card - 1) = 2 * (S.card - 1) + 1 by omega, pow_succ,
      pow_mul, neg_one_sq, one_pow, one_mul]
  · rw [hookImmanant_of_lt_one (by omega), mul_zero, zero_sub, hookImmanant_one_eq_det]

/-- Cycle-set $k = 1$ polynomial collapse with leading sign `(-1) ^ S.card` for `1 ≤ S.card`. -/
theorem hookImmanantPoly_one_sub_card_cycle_sign (M : Matrix V V R) {S : Finset V}
    (hS : 1 ≤ S.card) :
    (-1 : R[X]) ^ S.card * hookImmanantPoly (1 - S.card) (principalSubmatrix M S) -
        hookImmanantPoly 1 (principalSubmatrix M S) = -(principalSubmatrix M S).charpoly := by
  rw [hookImmanantPoly_eq_hookImmanant_charmatrix, hookImmanantPoly_eq_hookImmanant_charmatrix,
    show (principalSubmatrix M S).charpoly = (principalSubmatrix M S).charmatrix.det from rfl,
    ← principalSubmatrix_charmatrix]
  exact hookImmanant_one_sub_card_cycle_sign M.charmatrix hS

/-- Cycle-set $k = 1$ immanant collapse in unscaled `hookImmanant (1 - S.card)` form. -/
theorem hookImmanant_one_sub_card_sub_pow_mul_one (M : Matrix V V R) {S : Finset V}
    (hS : 1 ≤ S.card) :
    hookImmanant (1 - S.card) (principalSubmatrix M S) -
        (-1 : R) ^ S.card * hookImmanant 1 (principalSubmatrix M S) =
      -(-1 : R) ^ S.card * (principalSubmatrix M S).det := by
  have h := hookImmanant_one_sub_card_cycle_sign M hS
  have hsq : (-1 : R) ^ S.card * (-1 : R) ^ S.card = 1 := neg_one_pow_mul_self_ring S.card
  linear_combination (-1 : R) ^ S.card * h -
    hookImmanant (1 - S.card) (principalSubmatrix M S) * hsq

/-- Cycle-set $k = 1$ polynomial collapse in unscaled `hookImmanantPoly (1 - S.card)` form. -/
theorem hookImmanantPoly_one_sub_card_sub_pow_mul_one (M : Matrix V V R) {S : Finset V}
    (hS : 1 ≤ S.card) :
    hookImmanantPoly (1 - S.card) (principalSubmatrix M S) -
        (-1 : R[X]) ^ S.card * hookImmanantPoly 1 (principalSubmatrix M S) =
      -(-1 : R[X]) ^ S.card * (principalSubmatrix M S).charpoly := by
  rw [hookImmanantPoly_eq_hookImmanant_charmatrix, hookImmanantPoly_eq_hookImmanant_charmatrix,
    show (principalSubmatrix M S).charpoly = (principalSubmatrix M S).charmatrix.det from rfl,
    ← principalSubmatrix_charmatrix]
  exact hookImmanant_one_sub_card_sub_pow_mul_one M.charmatrix hS

/-- Cycle-set $k = 1$ immanant collapse in `+ (-1) ^ (S.card - 1) * ...` form. -/
theorem hookImmanant_one_sub_card_add_pow_sub_one (M : Matrix V V R) {S : Finset V}
    (hS : 1 ≤ S.card) :
    hookImmanant (1 - S.card) (principalSubmatrix M S) +
        (-1 : R) ^ (S.card - 1) * hookImmanant 1 (principalSubmatrix M S) =
      (-1 : R) ^ (S.card - 1) * (principalSubmatrix M S).det := by
  have hpow : (-1 : R) ^ S.card = -((-1 : R) ^ (S.card - 1)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hS, pow_succ]
    ring
  have h := hookImmanant_one_sub_card_sub_pow_mul_one M hS
  rw [hpow] at h; linear_combination h

/-- Cycle-set $k = 1$ polynomial collapse in `+ (-1) ^ (S.card - 1) * ...` form. -/
theorem hookImmanantPoly_one_sub_card_add_pow_sub_one (M : Matrix V V R) {S : Finset V}
    (hS : 1 ≤ S.card) :
    hookImmanantPoly (1 - S.card) (principalSubmatrix M S) +
        (-1 : R[X]) ^ (S.card - 1) * hookImmanantPoly 1 (principalSubmatrix M S) =
      (-1 : R[X]) ^ (S.card - 1) * (principalSubmatrix M S).charpoly := by
  rw [hookImmanantPoly_eq_hookImmanant_charmatrix, hookImmanantPoly_eq_hookImmanant_charmatrix,
    show (principalSubmatrix M S).charpoly = (principalSubmatrix M S).charmatrix.det from rfl,
    ← principalSubmatrix_charmatrix]
  exact hookImmanant_one_sub_card_add_pow_sub_one M.charmatrix hS

/-- Unconditional $k = |V|$ submatrix immanant collapse to
`(principalSubmatrix M S).permanent`. -/
theorem hookImmanant_card_sub_principalSubmatrix (M : Matrix V V R) (S : Finset V) :
    hookImmanant (Fintype.card V - S.card) (principalSubmatrix M S) =
      (principalSubmatrix M S).permanent := by
  have hcard := card_subtype_notMem_eq S
  have hle : S.card ≤ Fintype.card V := Finset.card_le_univ S
  rcases isEmpty_or_nonempty {w : V // w ∉ S} with hE | hNE
  · have h0 : Fintype.card {w : V // w ∉ S} = 0 := Fintype.card_eq_zero
    have heq : (Fintype.card V : ℤ) - S.card = 0 := by omega
    rw [heq, hookImmanant_isEmpty, Matrix.permanent_isEmpty]; simp
  · have heq : (Fintype.card V : ℤ) - S.card = Fintype.card {w : V // w ∉ S} := by omega
    rw [heq, hookImmanant_card_eq_permanent]

/-- Unconditional $k = |V|$ submatrix polynomial collapse to
`permanentPoly (principalSubmatrix M S)`. -/
theorem hookImmanantPoly_card_sub_principalSubmatrix (M : Matrix V V R) (S : Finset V) :
    hookImmanantPoly (Fintype.card V - S.card) (principalSubmatrix M S) =
      permanentPoly (principalSubmatrix M S) := by
  rw [hookImmanantPoly_eq_hookImmanant_charmatrix, permanentPoly_def,
    ← principalSubmatrix_charmatrix]
  exact hookImmanant_card_sub_principalSubmatrix M.charmatrix S

/-- Vanishing of `hookImmanant (Fintype.card V) (principalSubmatrix M S)` for `1 ≤ S.card`. -/
theorem hookImmanant_card_principalSubmatrix_eq_zero (M : Matrix V V R) {S : Finset V}
    (hS : 1 ≤ S.card) :
    hookImmanant (Fintype.card V) (principalSubmatrix M S) = 0 := by
  have hcard := card_subtype_notMem_eq S
  have hle : S.card ≤ Fintype.card V := Finset.card_le_univ S
  rcases isEmpty_or_nonempty {w : V // w ∉ S} with hE | hNE
  · rw [hookImmanant_isEmpty, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  · exact hookImmanant_of_card_lt (by omega) _

/-- Vanishing of `hookImmanantPoly (Fintype.card V) (principalSubmatrix M S)` for `1 ≤ S.card`. -/
theorem hookImmanantPoly_card_principalSubmatrix_eq_zero (M : Matrix V V R) {S : Finset V}
    (hS : 1 ≤ S.card) :
    hookImmanantPoly (Fintype.card V) (principalSubmatrix M S) = 0 := by
  rw [hookImmanantPoly_eq_hookImmanant_charmatrix, ← principalSubmatrix_charmatrix]
  exact hookImmanant_card_principalSubmatrix_eq_zero M.charmatrix hS

/-- Cycle-set $k = |V|$ immanant collapse for `1 ≤ S.card`. -/
theorem hookImmanant_card_sub_add_pow_principalSubmatrix (M : Matrix V V R) {S : Finset V}
    (hS : 1 ≤ S.card) :
    hookImmanant (Fintype.card V - S.card) (principalSubmatrix M S) +
        (-1 : R) ^ (S.card - 1) * hookImmanant (Fintype.card V) (principalSubmatrix M S) =
      (principalSubmatrix M S).permanent := by
  rw [hookImmanant_card_sub_principalSubmatrix,
    hookImmanant_card_principalSubmatrix_eq_zero M hS, mul_zero, add_zero]

/-- Cycle-set $k = |V|$ polynomial collapse for `1 ≤ S.card`. -/
theorem hookImmanantPoly_card_sub_add_pow_principalSubmatrix (M : Matrix V V R) {S : Finset V}
    (hS : 1 ≤ S.card) :
    hookImmanantPoly (Fintype.card V - S.card) (principalSubmatrix M S) +
        (-1 : R[X]) ^ (S.card - 1) *
          hookImmanantPoly (Fintype.card V) (principalSubmatrix M S) =
      permanentPoly (principalSubmatrix M S) := by
  rw [hookImmanantPoly_card_sub_principalSubmatrix,
    hookImmanantPoly_card_principalSubmatrix_eq_zero M hS, mul_zero, add_zero]

/-- Singleton-submatrix $k = |V|$ polynomial collapse:
`hookImmanantPoly (|V| - 1) (M_v) + hookImmanantPoly |V| (M_v) = permanentPoly (M_v)`. -/
theorem hookImmanantPoly_card_sub_one_add_card_principalSubmatrix_singleton (M : Matrix V V R)
    (v : V) :
    hookImmanantPoly (Fintype.card V - 1) (principalSubmatrix M {v}) +
        hookImmanantPoly (Fintype.card V) (principalSubmatrix M {v}) =
      permanentPoly (principalSubmatrix M {v}) := by
  have h1 : ({v} : Finset V).card = 1 := Finset.card_singleton v
  simpa [h1] using hookImmanantPoly_card_sub_add_pow_principalSubmatrix M (S := {v}) (by omega)

/-- Singleton-submatrix $k = |V|$ immanant collapse:
`hookImmanant (|V| - 1) (M_v) + hookImmanant |V| (M_v) = (M_v).permanent`. -/
theorem hookImmanant_card_sub_one_add_card_principalSubmatrix_singleton (M : Matrix V V R)
    (v : V) :
    hookImmanant (Fintype.card V - 1) (principalSubmatrix M {v}) +
        hookImmanant (Fintype.card V) (principalSubmatrix M {v}) =
      (principalSubmatrix M {v}).permanent := by
  have h1 : ({v} : Finset V).card = 1 := Finset.card_singleton v
  simpa [h1] using hookImmanant_card_sub_add_pow_principalSubmatrix M (S := {v}) (by omega)

/-- Permanental polynomial perturbation by a single diagonal entry `Matrix.single u u c`. -/
theorem permanentPoly_add_single (M : Matrix V V R) (u : V) (c : R) :
    permanentPoly (M + Matrix.single u u c) =
      permanentPoly M - Polynomial.C c * permanentPoly (principalSubmatrix M {u}) := by
  have : Nonempty V := ⟨u⟩
  rw [← hookImmanantPoly_card_eq_permanentPoly, hookImmanantPoly_add_single,
    hookImmanantPoly_card_eq_permanentPoly,
    hookImmanantPoly_card_sub_one_add_card_principalSubmatrix_singleton]

/-- Permanent perturbation by a single diagonal entry `Matrix.single u u c`. -/
theorem permanent_add_single (M : Matrix V V R) (u : V) (c : R) :
    (M + Matrix.single u u c).permanent =
      M.permanent + c * (principalSubmatrix M {u}).permanent := by
  have : Nonempty V := ⟨u⟩
  rw [← hookImmanant_card_eq_permanent, hookImmanant_add_single,
    hookImmanant_card_eq_permanent,
    hookImmanant_card_sub_one_add_card_principalSubmatrix_singleton]

/-- Pair-submatrix $k = |V|$ two-cycle immanant difference collapse for `u ≠ v`. -/
theorem hookImmanant_card_sub_two_sub_card_principalSubmatrix_pair (M : Matrix V V R)
    {u v : V} (huv : u ≠ v) :
    hookImmanant (Fintype.card V - 2) (principalSubmatrix M {u, v}) -
        hookImmanant (Fintype.card V) (principalSubmatrix M {u, v}) =
      (principalSubmatrix M {u, v}).permanent := by
  have hpair : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
  have h1 := hookImmanant_card_sub_principalSubmatrix M {u, v}
  rw [hpair, show (Fintype.card V : ℤ) - ((2 : ℕ) : ℤ) = Fintype.card V - 2 by rfl] at h1
  rw [h1, hookImmanant_card_principalSubmatrix_eq_zero M (S := {u, v}) (by omega), sub_zero]

/-- Pair-submatrix $k = |V|$ two-cycle polynomial difference collapse for `u ≠ v`. -/
theorem hookImmanantPoly_card_sub_two_sub_card_principalSubmatrix_pair (M : Matrix V V R)
    {u v : V} (huv : u ≠ v) :
    hookImmanantPoly (Fintype.card V - 2) (principalSubmatrix M {u, v}) -
        hookImmanantPoly (Fintype.card V) (principalSubmatrix M {u, v}) =
      permanentPoly (principalSubmatrix M {u, v}) := by
  rw [hookImmanantPoly_eq_hookImmanant_charmatrix, hookImmanantPoly_eq_hookImmanant_charmatrix,
    permanentPoly_def, ← principalSubmatrix_charmatrix]
  exact hookImmanant_card_sub_two_sub_card_principalSubmatrix_pair M.charmatrix huv

/-- Pair-submatrix $k = |V|$ adjacent-index immanant sum collapse for `u ≠ v`. -/
theorem hookImmanant_card_sub_one_add_card_sub_two_principalSubmatrix_pair (M : Matrix V V R)
    {u v : V} (huv : u ≠ v) :
    hookImmanant (Fintype.card V - 1) (principalSubmatrix M {u, v}) +
        hookImmanant (Fintype.card V - 2) (principalSubmatrix M {u, v}) =
      (principalSubmatrix M {u, v}).permanent := by
  have hpair : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
  have hle : ({u, v} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
  have hcard := card_subtype_notMem_eq {u, v}
  have hzero : hookImmanant (Fintype.card V - 1) (principalSubmatrix M {u, v}) = 0 := by
    rcases isEmpty_or_nonempty {w : V // w ∉ ({u, v} : Finset V)} with hE | hNE
    · rw [hookImmanant_isEmpty, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    · exact hookImmanant_of_card_lt (by omega) _
  have htwo := hookImmanant_card_sub_principalSubmatrix M {u, v}
  rw [hpair, show (Fintype.card V : ℤ) - ((2 : ℕ) : ℤ) = Fintype.card V - 2 by rfl] at htwo
  rw [hzero, zero_add, htwo]

/-- Pair-submatrix $k = |V|$ adjacent-index polynomial sum collapse for `u ≠ v`. -/
theorem hookImmanantPoly_card_sub_one_add_card_sub_two_principalSubmatrix_pair (M : Matrix V V R)
    {u v : V} (huv : u ≠ v) :
    hookImmanantPoly (Fintype.card V - 1) (principalSubmatrix M {u, v}) +
        hookImmanantPoly (Fintype.card V - 2) (principalSubmatrix M {u, v}) =
      permanentPoly (principalSubmatrix M {u, v}) := by
  rw [hookImmanantPoly_eq_hookImmanant_charmatrix, hookImmanantPoly_eq_hookImmanant_charmatrix,
    permanentPoly_def, ← principalSubmatrix_charmatrix]
  exact hookImmanant_card_sub_one_add_card_sub_two_principalSubmatrix_pair M.charmatrix huv

end BoundaryCollapse

end Papers.arxiv_2508_17743
