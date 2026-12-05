/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Guterman, Andrey Yurkov, "Linear
   varieties and matroids with applications to the Cullis' determinant", arXiv:2512.21098,
   https://arxiv.org/abs/2512.21098. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.AffineSingular
public import Papers.arxiv_2512_21098.NullVector

import PaperLib.LinearAlgebra.Determinant.LaplaceExpansion
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Order.Hom.PowersetCard

/-!
# Classification of Maximal Varieties Annihilating Cullis's Determinant and Headline Theorems

Formalization of `thm:RowVarDetNKZeroCond` (lines 1726–1851) and the repaired
`thm:MaxDimKEvenAltSumZero` (lines 1853–1975), together with Section 1 headline theorems
(`thm:Dieudonne`, repaired `thm:mainthm1`, and `thm:mainthm2`, lines 214–256) and concrete
intended-domain non-vacuity and impossibility checks, of Alexander Guterman and Andrey Yurkov,
*Linear varieties and matroids with applications to the Cullis' determinant* (`arXiv:2512.21098`,
`LinearSpacesCullistoArXiV.tex`).

## Main declarations

All paper declarations below live inside `namespace Papers.arxiv_2512_21098`.

* **Row-hyperplane annihilation criterion (`thm:RowVarDetNKZeroCond`)**:
  `forall_cullisDet_eq_zero_iff_one_add_sum_eq_zero`.
* **Classification & Section 1 headlines**:
  `eq_altRowSumZeroSubmodule_of_affineCodim_eq`,
  `forall_cullisDet_eq_zero_and_affineCodim_eq_iff`
  (`thm:MaxDimKEvenAltSumZero`, repaired),
  `mk'_forall_cullisDet_eq_zero_and_affineCodim_eq_iff` (`thm:mainthm1`, repaired),
  `mk'_affineCodim_ge_of_forall_cullisDet_eq_zero` (`thm:mainthm2`),
  `lt_affineCodim_of_even_of_forall_cullisDet_eq_zero`,
  `mk'_dieudonne_singular` (`thm:Dieudonne`).
* **Intended-domain non-vacuity & even-`k` impossibility**:
  `nonvacuity_five_three_rat`, `nonvacuity_five_three_zmodTwo`,
  `impossibility_even_four_two`.

## Source correspondence

`LinearSpacesCullistoArXiV.tex`, Sections `\label{sec:intro}` and
`\label{sec:linvarsann}` (lines 214–256 and 1726–1975):
* Theorem `\label{thm:Dieudonne}` (lines 214–219): `mk'_dieudonne_singular` (from
  `PaperLib.LinearAlgebra.Matrix.AffineSingular`).
* Theorem `\label{thm:mainthm1}` (line 236, repaired):
  `mk'_forall_cullisDet_eq_zero_and_affineCodim_eq_iff`,
  `eq_altRowSumZeroSubmodule_of_affineCodim_eq`.
* Theorem `\label{thm:mainthm2}` (line 255):
  `mk'_affineCodim_ge_of_forall_cullisDet_eq_zero`.
* Lemma `\label{thm:RowVarDetNKZeroCond}` (lines 1726–1731):
  `forall_cullisDet_eq_zero_iff_one_add_sum_eq_zero`.
* Theorem `\label{thm:MaxDimKEvenAltSumZero}` (lines 1853–1855, repaired):
  `forall_cullisDet_eq_zero_and_affineCodim_eq_iff`.

## Formalization Notes

* **Statement discrepancy in Theorem `\label{thm:mainthm1}` (`arXiv:2512.21098`, line 236) and
  Theorem `\label{thm:MaxDimKEvenAltSumZero}` (`arXiv:2512.21098`, line 1854)**:
  The backward implication in the compiled statement reads "if $k$ is odd and the alternating row
  sum of every $X \in \mathcal{K}$ is zero, then $\det_{n\,k}(X) = 0$ for all $X \in \mathcal{K}$
  and $\mathrm{codim}(\mathcal{K}) = k$." As written, this fails on proper subvarieties of the
  alternating-row-sum kernel such as $\mathcal{K} = \{0\}$ (where $\mathrm{codim}(\mathcal{K}) =
  n k \neq k$). The sharp repaired equivalence replaces "alternating row sum of every $X \in
  \mathcal{K}$ is zero" with equality $\mathcal{K} = \{X \mid \mathrm{altRowSum}(X) = 0\}$,
  formalized in `forall_cullisDet_eq_zero_and_affineCodim_eq_iff` and
  `mk'_forall_cullisDet_eq_zero_and_affineCodim_eq_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2512_21098

open AffineSubspace Matrix Submodule
open scoped Affine Matrix

/-! ### 1. Row-Hyperplane Annihilation Criterion (`thm:RowVarDetNKZeroCond`) -/


section RowCriterion

private lemma orderEmbOfFin_eq_of_eq' {α : Type*} [LinearOrder α] {m : ℕ}
    {u v : Set.powersetCard α m} (h : u = v) (a : Fin m) :
    u.val.orderEmbOfFin u.prop a = v.val.orderEmbOfFin v.prop a := by
  subst h; rfl

private lemma orderEmbOfFin_insert_symm_apply' {n k : ℕ} (s : Set.powersetCard (Fin n) k)
    {i : Fin n} (hi : i ∈ s.val) :
    s.val.orderEmbOfFin s.prop ((s.val.orderIsoOfFin s.prop).symm ⟨i, hi⟩) = i :=
  (Finset.coe_orderIsoOfFin_apply s.val s.prop _).symm.trans
    (congrArg Subtype.val ((s.val.orderIsoOfFin s.prop).apply_symm_apply ⟨i, hi⟩))

private noncomputable def replaceZeroToFun {n k' : ℕ} [NeZero n] :
    (Σ c' : {c' : Set.powersetCard (Fin n) (k' + 1) // (0 : Fin n) ∈ c'.val},
        {i : Fin n // i ∉ c'.1.val}) →
      ({c : Set.powersetCard (Fin n) (k' + 1) // (0 : Fin n) ∉ c.val} × Fin (k' + 1))
  | ⟨⟨c', hc'⟩, ⟨i, hi⟩⟩ =>
    let c : Set.powersetCard (Fin n) (k' + 1) :=
      ⟨insert i (c'.val.erase 0), by
        rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem
          (fun h ↦ hi (Finset.mem_of_mem_erase h)), Finset.card_erase_of_mem hc', c'.prop]
        rfl⟩
    have hi0 : i ≠ 0 := fun h ↦ by subst h; exact hi hc'
    have hc0 : (0 : Fin n) ∉ c.val := by simp [c, hi0.symm]
    (⟨c, hc0⟩, (c.val.orderIsoOfFin c.prop).symm ⟨i, Finset.mem_insert_self _ _⟩)

private noncomputable def replaceZeroInvFun {n k' : ℕ} [NeZero n] :
    ({c : Set.powersetCard (Fin n) (k' + 1) // (0 : Fin n) ∉ c.val} × Fin (k' + 1)) →
      (Σ c' : {c' : Set.powersetCard (Fin n) (k' + 1) // (0 : Fin n) ∈ c'.val},
          {i : Fin n // i ∉ c'.1.val})
  | ⟨⟨c, hc⟩, α⟩ =>
    let i := c.val.orderEmbOfFin c.prop α
    have hi_mem : i ∈ c.val := Finset.orderEmbOfFin_mem c.val c.prop α
    have h0_not : (0 : Fin n) ∉ c.val.erase i := fun h ↦ hc (Finset.mem_of_mem_erase h)
    let c' : Set.powersetCard (Fin n) (k' + 1) :=
      ⟨insert 0 (c.val.erase i), by
        rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem h0_not,
          Finset.card_erase_of_mem hi_mem, c.prop]
        rfl⟩
    have hi0 : i ≠ 0 := fun h ↦ hc (h ▸ hi_mem)
    ⟨⟨c', Finset.mem_insert_self _ _⟩, ⟨i, by simp [c', hi0]⟩⟩

private noncomputable def replaceZeroEquiv (n k' : ℕ) [NeZero n] :
    (Σ c' : {c' : Set.powersetCard (Fin n) (k' + 1) // (0 : Fin n) ∈ c'.val},
        {i : Fin n // i ∉ c'.1.val}) ≃
      ({c : Set.powersetCard (Fin n) (k' + 1) // (0 : Fin n) ∉ c.val} × Fin (k' + 1)) where
  toFun := replaceZeroToFun
  invFun := replaceZeroInvFun
  left_inv := fun ⟨⟨c', hc'⟩, ⟨i, hi⟩⟩ ↦ by
    dsimp only [replaceZeroToFun, replaceZeroInvFun]
    let c : Set.powersetCard (Fin n) (k' + 1) :=
      ⟨insert i (c'.val.erase 0), by
        rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem
          (fun h ↦ hi (Finset.mem_of_mem_erase h)), Finset.card_erase_of_mem hc', c'.prop]
        rfl⟩
    have hi_eq : c.val.orderEmbOfFin c.prop
        ((c.val.orderIsoOfFin c.prop).symm ⟨i, Finset.mem_insert_self _ _⟩) = i :=
      orderEmbOfFin_insert_symm_apply' c _
    have hc'_val : insert (0 : Fin n)
        (c.val.erase (c.val.orderEmbOfFin c.prop
          ((c.val.orderIsoOfFin c.prop).symm ⟨i, Finset.mem_insert_self _ _⟩))) = c'.val := by
      rw [hi_eq]
      dsimp only [c]
      rw [Finset.erase_insert (fun h ↦ hi (Finset.mem_of_mem_erase h)),
        Finset.insert_erase hc']
    refine Sigma.ext (Subtype.ext (Subtype.ext hc'_val)) ?_
    refine (Subtype.heq_iff_coe_eq ?_).mpr hi_eq
    intro x
    change x ∉ insert (0 : Fin n) (c.val.erase _) ↔ x ∉ c'.val
    rw [hc'_val]
  right_inv := fun ⟨⟨c, hc⟩, α⟩ ↦ by
    dsimp only [replaceZeroToFun, replaceZeroInvFun]
    let i := c.val.orderEmbOfFin c.prop α
    have hi_mem : i ∈ c.val := Finset.orderEmbOfFin_mem c.val c.prop α
    have hc_val : insert i ((insert (0 : Fin n) (c.val.erase i)).erase 0) = c.val := by
      rw [Finset.erase_insert (fun h ↦ hc (Finset.mem_of_mem_erase h)),
        Finset.insert_erase hi_mem]
    have hc_eq : (⟨insert i ((insert (0 : Fin n) (c.val.erase i)).erase 0), by
        rw [Set.powersetCard.mem_iff, hc_val, c.prop]⟩ :
        Set.powersetCard (Fin n) (k' + 1)) = c := Subtype.ext hc_val
    refine Prod.ext (Subtype.ext hc_eq) ?_
    apply (c.val.orderEmbOfFin c.prop).injective
    rw [← orderEmbOfFin_eq_of_eq' hc_eq]
    exact orderEmbOfFin_insert_symm_apply' _ (Finset.mem_insert_self i _)

private lemma det_updateRow_zero_eq_pow_det {R : Type*} [CommRing R] {n k' : ℕ} [NeZero n]
    (X : Matrix (Fin n) (Fin (k' + 1)) R)
    (c' : Set.powersetCard (Fin n) (k' + 1)) (hc'0 : (0 : Fin n) ∈ c'.val)
    {i : Fin n} (hi : i ∉ c'.val) :
    let c : Set.powersetCard (Fin n) (k' + 1) :=
      ⟨insert i (c'.val.erase 0), by
        rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem
          (fun h ↦ hi (Finset.mem_of_mem_erase h)), Finset.card_erase_of_mem hc'0, c'.prop]
        rfl⟩
    let α : Fin (k' + 1) := (c.val.orderIsoOfFin c.prop).symm ⟨i, Finset.mem_insert_self _ _⟩
    ((X.submatrix (c'.val.orderEmbOfFin c'.prop) id).updateRow 0 (X i)).det =
      (-1 : R) ^ (α : ℕ) * (X.submatrix (c.val.orderEmbOfFin c.prop) id).det := by
  intro c α
  have hc'0_first : c'.val.orderEmbOfFin c'.prop 0 = 0 := by
    have hmin : c'.val.min' ⟨0, hc'0⟩ = 0 :=
      le_antisymm (Finset.min'_le _ _ hc'0) (Fin.zero_le _)
    change c'.val.orderEmbOfFin c'.prop ⟨0, Nat.succ_pos k'⟩ = 0
    rw [Finset.orderEmbOfFin_zero c'.prop (Nat.succ_pos k')]
    exact hmin
  have hi_eq : c.val.orderEmbOfFin c.prop α = i :=
    orderEmbOfFin_insert_symm_apply' c _
  have hcomp_erase :
      ⇑(c'.val.orderEmbOfFin c'.prop) ∘ (0 : Fin (k' + 1)).succAbove =
        ⇑(c.val.orderEmbOfFin c.prop) ∘ α.succAbove := by
    have hcard : (c'.val.erase 0).card = k' := by
      rw [Finset.card_erase_of_mem hc'0, c'.prop]; rfl
    have hlhs : ⇑(c'.val.orderEmbOfFin c'.prop) ∘ (0 : Fin (k' + 1)).succAbove =
        ⇑((c'.val.erase 0).orderEmbOfFin hcard) := by
      refine Finset.orderEmbOfFin_unique hcard (fun a ↦ ?_)
        ((c'.val.orderEmbOfFin c'.prop).strictMono.comp (Fin.strictMono_succAbove 0))
      rw [Finset.mem_erase, ← hc'0_first]
      exact ⟨(c'.val.orderEmbOfFin c'.prop).injective.ne (Fin.succAbove_ne 0 a),
        Finset.orderEmbOfFin_mem c'.val c'.prop _⟩
    have hrhs : ⇑(c.val.orderEmbOfFin c.prop) ∘ α.succAbove =
        ⇑((c'.val.erase 0).orderEmbOfFin hcard) := by
      have hc_erase : c.val.erase i = c'.val.erase 0 :=
        Finset.erase_insert (fun h ↦ hi (Finset.mem_of_mem_erase h))
      refine Finset.orderEmbOfFin_unique hcard (fun a ↦ ?_)
        ((c.val.orderEmbOfFin c.prop).strictMono.comp (Fin.strictMono_succAbove α))
      rw [← hc_erase, Finset.mem_erase, ← hi_eq]
      exact ⟨(c.val.orderEmbOfFin c.prop).injective.ne (α.succAbove_ne a),
        Finset.orderEmbOfFin_mem c.val c.prop _⟩
    exact hlhs.trans hrhs.symm
  let M : Matrix (Fin (k' + 1)) (Fin (k' + 1)) R :=
    (X.submatrix (c'.val.orderEmbOfFin c'.prop) id).updateRow 0 (X i)
  let N : Matrix (Fin (k' + 1)) (Fin (k' + 1)) R :=
    X.submatrix (c.val.orderEmbOfFin c.prop) id
  have hlapM := Matrix.det_succ_row M 0
  have hlapN := Matrix.det_succ_row N α
  have hM0 : ∀ j : Fin (k' + 1), M 0 j = N α j := fun j ↦ by
    simp [M, N, hi_eq]
  have hMsub : ∀ j : Fin (k' + 1),
      M.submatrix (0 : Fin (k' + 1)).succAbove j.succAbove =
        N.submatrix α.succAbove j.succAbove := fun j ↦ by
    ext a b
    have ha := congrFun hcomp_erase a
    dsimp only [Function.comp_apply] at ha
    have h0ne : (0 : Fin (k' + 1)).succAbove a ≠ 0 := Fin.succAbove_ne 0 a
    simp only [M, N, Matrix.submatrix_apply, Matrix.updateRow_ne h0ne, id_eq, ha]
  change M.det = (-1 : R) ^ (α : ℕ) * N.det
  rw [hlapM, hlapN, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hM0 j, hMsub j, Fin.val_zero, zero_add]
  have hexp : (-1 : R) ^ (α : ℕ) * (-1 : R) ^ ((α : ℕ) + (j : ℕ)) = (-1 : R) ^ (j : ℕ) := by
    rw [pow_add, ← mul_assoc]
    have hsq : (-1 : R) ^ (α : ℕ) * (-1 : R) ^ (α : ℕ) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; simp
    rw [hsq, one_mul]
  calc
    (-1 : R) ^ (j : ℕ) * N α j * (N.submatrix α.succAbove j.succAbove).det =
      ((-1 : R) ^ (α : ℕ) * (-1 : R) ^ ((α : ℕ) + (j : ℕ))) * N α j *
        (N.submatrix α.succAbove j.succAbove).det := by rw [hexp]
    _ = (-1 : R) ^ (α : ℕ) * ((-1 : R) ^ ((α : ℕ) + (j : ℕ)) * N α j *
        (N.submatrix α.succAbove j.succAbove).det) := by ring

private lemma sign_replaceZero {R : Type*} [CommRing R] {n k' : ℕ} [NeZero n]
    (c' : Set.powersetCard (Fin n) (k' + 1)) (hc'0 : (0 : Fin n) ∈ c'.val)
    {i : Fin n} (hi : i ∉ c'.val) (x : R) :
    let c : Set.powersetCard (Fin n) (k' + 1) :=
      ⟨insert i (c'.val.erase 0), by
        rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem
          (fun h ↦ hi (Finset.mem_of_mem_erase h)), Finset.card_erase_of_mem hc'0, c'.prop]
        rfl⟩
    let α : Fin (k' + 1) := (c.val.orderIsoOfFin c.prop).symm ⟨i, Finset.mem_insert_self _ _⟩
    (Set.powersetCard.sign c' : ℤ) • ((-1 : R) ^ (α : ℕ) * x) =
      ((-1 : R) ^ ((α : ℕ) + (i : ℕ))) * ((Set.powersetCard.sign c : ℤ) • x) := by
  intro c α
  have hsum_c' : ∑ r ∈ c'.val, (r : ℕ) = ∑ r ∈ c'.val.erase 0, (r : ℕ) := by
    rw [← Finset.add_sum_erase c'.val (fun r : Fin n ↦ (r : ℕ)) hc'0, Fin.val_zero, zero_add]
  have hsum_c : ∑ r ∈ c.val, (r : ℕ) = (i : ℕ) + ∑ r ∈ c'.val.erase 0, (r : ℕ) := by
    change ∑ r ∈ insert i (c'.val.erase 0), (r : ℕ) = _
    rw [Finset.sum_insert (fun h ↦ hi (Finset.mem_of_mem_erase h))]
  have hsign : Set.powersetCard.sign c = (-1 : ℤˣ) ^ (i : ℕ) * Set.powersetCard.sign c' := by
    rw [Set.powersetCard.sign_eq_neg_one_pow_sum c, Set.powersetCard.sign_eq_neg_one_pow_sum c',
      hsum_c, hsum_c', add_assoc, pow_add]
  have hsign' : Set.powersetCard.sign c' = (-1 : ℤˣ) ^ (i : ℕ) * Set.powersetCard.sign c := by
    rw [hsign, ← mul_assoc]
    have hsq : (-1 : ℤˣ) ^ (i : ℕ) * (-1 : ℤˣ) ^ (i : ℕ) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; simp
    rw [hsq, one_mul]
  rw [hsign']
  simp only [zsmul_eq_mul, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, pow_add]
  ring

/-- **Row-hyperplane annihilation criterion (`thm:RowVarDetNKZeroCond`)**: for `[NeZero n]` and
`z : Fin n → F` with `z 0 = -1`, `cullisDet` vanishes on `{X | z ᵥ* X = 0}` if and only if
`1 + ∑ α : Fin k, z (c α) * (-1) ^ ((α : ℕ) + (c α : ℕ)) = 0` for every `k`-element row subset `c`
not containing `0`. -/
theorem forall_cullisDet_eq_zero_iff_one_add_sum_eq_zero {n k : ℕ} [NeZero n] {F : Type*} [Field F]
    {z : Fin n → F} (hz0 : z 0 = -1) :
    (∀ X : Matrix (Fin n) (Fin k) F, z ᵥ* X = 0 → X.cullisDet = 0) ↔
      ∀ c : Set.powersetCard (Fin n) k, (0 : Fin n) ∉ c.val →
        1 + ∑ α : Fin k, z (c.val.orderEmbOfFin c.prop α) *
          (-1 : F) ^ ((α : ℕ) + (c.val.orderEmbOfFin c.prop α : ℕ)) = 0 := by
  classical
  cases k with
  | zero =>
    constructor
    · intro h _ _
      have h0 := h 0 (by simp)
      rw [Matrix.cullisDet_zero_cols] at h0
      exact absurd h0 one_ne_zero
    · intro h
      exfalso
      let e0 : Set.powersetCard (Fin n) 0 := ⟨∅, Finset.card_empty⟩
      have h1 := h e0 (Finset.notMem_empty 0)
      simp at h1
  | succ k' =>
    have hformula : ∀ X : Matrix (Fin n) (Fin (k' + 1)) F, z ᵥ* X = 0 →
        X.cullisDet =
          ∑ c : {c : Set.powersetCard (Fin n) (k' + 1) // (0 : Fin n) ∉ c.val},
            (1 + ∑ α : Fin (k' + 1), z (c.1.val.orderEmbOfFin c.1.prop α) *
              (-1 : F) ^ ((α : ℕ) + (c.1.val.orderEmbOfFin c.1.prop α : ℕ))) *
              ((Set.powersetCard.sign c.1 : ℤ) •
                (X.submatrix (c.1.val.orderEmbOfFin c.1.prop) id).det) := by
      intro X hX
      have hrow0 : X.row 0 = ∑ i ∈ Finset.univ.erase (0 : Fin n), z i • X.row i := by
        ext j
        have hj := congrFun hX j
        change (∑ i : Fin n, z i * X i j) = 0 at hj
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n)), hz0, neg_one_mul]
          at hj
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply]
        exact eq_of_neg_add_eq_zero hj
      rw [Matrix.cullisDet_def,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun c : Set.powersetCard (Fin n) (k' + 1) ↦ (0 : Fin n) ∈ c.val)]
      let S_in := {c : Set.powersetCard (Fin n) (k' + 1) // (0 : Fin n) ∈ c.val}
      let S_out := {c : Set.powersetCard (Fin n) (k' + 1) // (0 : Fin n) ∉ c.val}
      have hsum_in :
          (∑ c' ∈ Finset.univ.filter (fun c : Set.powersetCard (Fin n) (k' + 1) ↦
              (0 : Fin n) ∈ c.val),
            (Set.powersetCard.sign c' : ℤ) •
              (X.submatrix (c'.val.orderEmbOfFin c'.prop) id).det) =
          ∑ c' : S_in, (Set.powersetCard.sign c'.1 : ℤ) •
            (X.submatrix (c'.1.val.orderEmbOfFin c'.1.prop) id).det :=
        Finset.sum_subtype _ (fun _ ↦ by simp) _
      have hsum_out :
          (∑ c ∈ Finset.univ.filter (fun c : Set.powersetCard (Fin n) (k' + 1) ↦
              (0 : Fin n) ∉ c.val),
            (Set.powersetCard.sign c : ℤ) •
              (X.submatrix (c.val.orderEmbOfFin c.prop) id).det) =
          ∑ c : S_out, (Set.powersetCard.sign c.1 : ℤ) •
            (X.submatrix (c.1.val.orderEmbOfFin c.1.prop) id).det :=
        Finset.sum_subtype _ (fun _ ↦ by simp) _
      rw [hsum_in, hsum_out]
      have hexpand_c' : ∀ c' : S_in,
          (Set.powersetCard.sign c'.1 : ℤ) •
            (X.submatrix (c'.1.val.orderEmbOfFin c'.1.prop) id).det =
          ∑ i : {i : Fin n // i ∉ c'.1.val},
            let q := replaceZeroEquiv n k' ⟨c', i⟩
            z (q.1.1.val.orderEmbOfFin q.1.1.prop q.2) *
              (-1 : F) ^ ((q.2 : ℕ) + (q.1.1.val.orderEmbOfFin q.1.1.prop q.2 : ℕ)) *
              ((Set.powersetCard.sign q.1.1 : ℤ) •
                (X.submatrix (q.1.1.val.orderEmbOfFin q.1.1.prop) id).det) := by
        intro ⟨c', hc'0⟩
        let M := X.submatrix (c'.val.orderEmbOfFin c'.prop) id
        have hc'0_first : c'.val.orderEmbOfFin c'.prop 0 = 0 := by
          have hmin : c'.val.min' ⟨0, hc'0⟩ = 0 :=
            le_antisymm (Finset.min'_le _ _ hc'0) (Fin.zero_le _)
          change c'.val.orderEmbOfFin c'.prop ⟨0, Nat.succ_pos k'⟩ = 0
          rw [Finset.orderEmbOfFin_zero c'.prop (Nat.succ_pos k')]
          exact hmin
        have hM_upd : M.updateRow 0 (∑ i ∈ Finset.univ.erase (0 : Fin n), z i • X.row i) = M := by
          ext r j
          by_cases hr0 : r = 0
          · subst hr0
            rw [Matrix.updateRow_self, ← hrow0]
            simp [M, hc'0_first]
          · rw [Matrix.updateRow_ne hr0]
        have hdet_sum : M.det = ∑ i ∈ Finset.univ.erase (0 : Fin n),
            z i * (M.updateRow 0 (X.row i)).det := by
          conv_lhs => rw [← hM_upd]
          have hind : ∀ (S : Finset (Fin n)),
              (M.updateRow 0 (∑ i ∈ S, z i • X.row i)).det =
                ∑ i ∈ S, z i * (M.updateRow 0 (X.row i)).det := fun S ↦ by
            induction S using Finset.induction_on with
            | empty =>
              rw [Finset.sum_empty, Finset.sum_empty]
              exact Matrix.det_eq_zero_of_row_eq_zero 0 fun j ↦ by simp
            | @insert a S ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.det_updateRow_add,
                Matrix.det_updateRow_smul, ih]
          exact hind (Finset.univ.erase 0)
        have hkill_mem : ∀ i ∈ Finset.univ.erase (0 : Fin n), i ∈ c'.val →
            z i * (M.updateRow 0 (X.row i)).det = 0 := fun i hi0 hic' ↦ by
          have hne0 : i ≠ 0 := (Finset.mem_erase.mp hi0).1
          let r := (c'.val.orderIsoOfFin c'.prop).symm ⟨i, hic'⟩
          have hr_val : c'.val.orderEmbOfFin c'.prop r = i :=
            orderEmbOfFin_insert_symm_apply' c' hic'
          have hr_ne0 : r ≠ 0 := fun h ↦ hne0 (by rw [← hr_val, h, hc'0_first])
          have hdup : (M.updateRow 0 (X.row i)).det = 0 :=
            Matrix.det_zero_of_row_eq hr_ne0.symm (funext fun j ↦ by
              rw [Matrix.updateRow_self, Matrix.updateRow_ne hr_ne0]
              simp [M, hr_val])
          rw [hdup, mul_zero]
        have hsub_sum : M.det = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ∉ c'.val),
            z i * (M.updateRow 0 (X.row i)).det := by
          rw [hdet_sum]
          symm
          refine Finset.sum_subset (fun i hi ↦ Finset.mem_erase.mpr
            ⟨fun h0 ↦ (Finset.mem_filter.mp hi).2 (h0 ▸ hc'0), Finset.mem_univ i⟩) ?_
          intro i hi hnot
          have hic' : i ∈ c'.val := by
            by_contra hn; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hn⟩)
          exact hkill_mem i hi hic'
        change (Set.powersetCard.sign c' : ℤ) • M.det = _
        have hsub_type : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ∉ c'.val),
            z i * (M.updateRow 0 (X.row i)).det =
            ∑ i : {i : Fin n // i ∉ c'.val}, z i.1 * (M.updateRow 0 (X.row i.1)).det :=
          Finset.sum_subtype _ (fun _ ↦ by simp) _
        rw [hsub_sum, hsub_type, Finset.smul_sum]
        refine Finset.sum_congr rfl fun ⟨i, hi⟩ _ ↦ ?_
        have hdet_rep := det_updateRow_zero_eq_pow_det X c' hc'0 hi
        have hsign_rep := sign_replaceZero c' hc'0 hi
          ((X.submatrix ((replaceZeroEquiv n k' ⟨⟨c', hc'0⟩, ⟨i, hi⟩⟩).1.1.val.orderEmbOfFin
            (replaceZeroEquiv n k' ⟨⟨c', hc'0⟩, ⟨i, hi⟩⟩).1.1.prop) id).det)
        have hi_emb : (replaceZeroEquiv n k' ⟨⟨c', hc'0⟩, ⟨i, hi⟩⟩).1.1.val.orderEmbOfFin
            (replaceZeroEquiv n k' ⟨⟨c', hc'0⟩, ⟨i, hi⟩⟩).1.1.prop
            (replaceZeroEquiv n k' ⟨⟨c', hc'0⟩, ⟨i, hi⟩⟩).2 = i :=
          orderEmbOfFin_insert_symm_apply' _ _
        change (Set.powersetCard.sign c' : ℤ) •
            (z i * ((X.submatrix (c'.val.orderEmbOfFin c'.prop) id).updateRow 0 (X i)).det) = _
        rw [hdet_rep]
        have hsmul : (Set.powersetCard.sign c' : ℤ) •
            (z i * ((-1 : F) ^ ((replaceZeroEquiv n k' ⟨⟨c', hc'0⟩, ⟨i, hi⟩⟩).2 : ℕ) *
              (X.submatrix ((replaceZeroEquiv n k' ⟨⟨c', hc'0⟩, ⟨i, hi⟩⟩).1.1.val.orderEmbOfFin
                (replaceZeroEquiv n k' ⟨⟨c', hc'0⟩, ⟨i, hi⟩⟩).1.1.prop)
                id).det)) =
            z i * ((Set.powersetCard.sign c' : ℤ) •
              ((-1 : F) ^ ((replaceZeroEquiv n k' ⟨⟨c', hc'0⟩, ⟨i, hi⟩⟩).2 : ℕ) *
                (X.submatrix ((replaceZeroEquiv n k' ⟨⟨c', hc'0⟩, ⟨i, hi⟩⟩).1.1.val.orderEmbOfFin
                  (replaceZeroEquiv n k' ⟨⟨c', hc'0⟩, ⟨i, hi⟩⟩).1.1.prop)
                  id).det)) := by
          simp only [zsmul_eq_mul]; ring
        have hsign_rep' : (Set.powersetCard.sign c' : ℤ) •
            ((-1 : F) ^ ((replaceZeroEquiv n k' ⟨⟨c', hc'0⟩, ⟨i, hi⟩⟩).2 : ℕ) *
              (X.submatrix ((replaceZeroEquiv n k' ⟨⟨c', hc'0⟩, ⟨i, hi⟩⟩).1.1.val.orderEmbOfFin
                (replaceZeroEquiv n k' ⟨⟨c', hc'0⟩, ⟨i, hi⟩⟩).1.1.prop) id).det) =
            ((-1 : F) ^ (((replaceZeroEquiv n k' ⟨⟨c', hc'0⟩, ⟨i, hi⟩⟩).2 : ℕ) + (i : ℕ))) *
              ((Set.powersetCard.sign (replaceZeroEquiv n k' ⟨⟨c', hc'0⟩, ⟨i, hi⟩⟩).1.1 : ℤ) •
                (X.submatrix ((replaceZeroEquiv n k' ⟨⟨c', hc'0⟩, ⟨i, hi⟩⟩).1.1.val.orderEmbOfFin
                  (replaceZeroEquiv n k' ⟨⟨c', hc'0⟩, ⟨i, hi⟩⟩).1.1.prop) id).det) :=
          hsign_rep
        change (Set.powersetCard.sign c' : ℤ) •
            (z i * ((-1 : F) ^ ((replaceZeroEquiv n k' ⟨⟨c', hc'0⟩, ⟨i, hi⟩⟩).2 : ℕ) *
              (X.submatrix ((replaceZeroEquiv n k' ⟨⟨c', hc'0⟩, ⟨i, hi⟩⟩).1.1.val.orderEmbOfFin
                (replaceZeroEquiv n k' ⟨⟨c', hc'0⟩, ⟨i, hi⟩⟩).1.1.prop)
                id).det)) = _
        rw [hsmul, hsign_rep']
        dsimp only
        rw [hi_emb]
        ring
      simp_rw [hexpand_c']
      let termFn : S_out → Fin (k' + 1) → F := fun c α ↦
        z (c.1.val.orderEmbOfFin c.1.prop α) *
          (-1 : F) ^ ((α : ℕ) + (c.1.val.orderEmbOfFin c.1.prop α : ℕ)) *
          ((Set.powersetCard.sign c.1 : ℤ) •
            (X.submatrix (c.1.val.orderEmbOfFin c.1.prop) id).det)
      change (∑ c' : S_in, ∑ i : {i : Fin n // i ∉ c'.1.val},
          termFn (replaceZeroEquiv n k' ⟨c', i⟩).1 (replaceZeroEquiv n k' ⟨c', i⟩).2) + _ = _
      rw [← Fintype.sum_sigma (f := fun p ↦
        termFn (replaceZeroEquiv n k' p).1 (replaceZeroEquiv n k' p).2)]
      have hbij : (∑ p : Σ c' : S_in, {i : Fin n // i ∉ c'.1.val},
            termFn (replaceZeroEquiv n k' p).1 (replaceZeroEquiv n k' p).2) =
          ∑ q : S_out × Fin (k' + 1), termFn q.1 q.2 :=
        Equiv.sum_comp (replaceZeroEquiv n k') (fun q ↦ termFn q.1 q.2)
      rw [hbij, Fintype.sum_prod_type]
      dsimp only [termFn]
      simp_rw [← Finset.sum_mul]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      ring
    constructor
    · intro hall c₀ hc₀
      let X₀ : Matrix (Fin n) (Fin (k' + 1)) F := Matrix.of fun i α ↦
        if i = 0 then
          ∑ β : Fin (k' + 1), if β = α then z (c₀.val.orderEmbOfFin c₀.prop β) else 0
        else if c₀.val.orderEmbOfFin c₀.prop α = i then 1 else 0
      have hX₀_row0 : ∀ α : Fin (k' + 1), X₀ 0 α = z (c₀.val.orderEmbOfFin c₀.prop α) := fun α ↦ by
        simp [X₀]
      have hX₀_other : ∀ (i : Fin n), i ≠ 0 → ∀ α : Fin (k' + 1),
          X₀ i α = if c₀.val.orderEmbOfFin c₀.prop α = i then 1 else 0 := fun i hi0 α ↦ by
        simp [X₀, hi0]
      have hX₀_vec : z ᵥ* X₀ = 0 := by
        ext α
        change (∑ i : Fin n, z i * X₀ i α) = 0
        let rα := c₀.val.orderEmbOfFin c₀.prop α
        have hrα_ne0 : rα ≠ 0 := fun h ↦ hc₀ (h ▸ Finset.orderEmbOfFin_mem c₀.val c₀.prop α)
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n)),
          ← Finset.add_sum_erase (Finset.univ.erase 0) _
            (Finset.mem_erase.mpr ⟨hrα_ne0, Finset.mem_univ rα⟩)]
        have hrest : ∑ i ∈ (Finset.univ.erase 0).erase rα, z i * X₀ i α = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have hi0 : i ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            have hir : i ≠ rα := (Finset.mem_erase.mp hi).1
            rw [hX₀_other i hi0 α, ite_eq_right hir.symm, mul_zero]
        rw [hrest, add_zero, hz0, hX₀_row0 α, hX₀_other rα hrα_ne0 α, ite_eq_left rfl]
        ring
      have hdet_c₀ : (X₀.submatrix (c₀.val.orderEmbOfFin c₀.prop) id).det = 1 := by
        have hsub : X₀.submatrix (c₀.val.orderEmbOfFin c₀.prop) id = 1 := by
          ext a b
          have ha0 : c₀.val.orderEmbOfFin c₀.prop a ≠ 0 :=
            fun h ↦ hc₀ (h ▸ Finset.orderEmbOfFin_mem c₀.val c₀.prop a)
          rw [Matrix.submatrix_apply, id_eq, hX₀_other _ ha0 b, Matrix.one_apply]
          simp [(c₀.val.orderEmbOfFin c₀.prop).injective.eq_iff, eq_comm]
        rw [hsub, Matrix.det_one]
      have hdet_other : ∀ c : {c : Set.powersetCard (Fin n) (k' + 1) // (0 : Fin n) ∉ c.val},
          c ≠ ⟨c₀, hc₀⟩ → (X₀.submatrix (c.1.val.orderEmbOfFin c.1.prop) id).det = 0 := by
        rintro ⟨c, hc⟩ hne
        have hnot_sub : ¬ (c.val ⊆ c₀.val) := fun hsub ↦
          hne (Subtype.ext (Subtype.ext
            (Finset.eq_of_subset_of_card_le hsub (by rw [c.prop, c₀.prop]))))
        obtain ⟨i, hic, hic₀⟩ := Finset.not_subset.mp hnot_sub
        have hi0 : i ≠ 0 := fun h ↦ hc (h ▸ hic)
        let r := (c.val.orderIsoOfFin c.prop).symm ⟨i, hic⟩
        have hr : c.val.orderEmbOfFin c.prop r = i := orderEmbOfFin_insert_symm_apply' c hic
        refine Matrix.det_eq_zero_of_row_eq_zero r fun α ↦ ?_
        rw [Matrix.submatrix_apply, id_eq, hr, hX₀_other i hi0 α, ite_eq_right]
        intro h_eq
        exact hic₀ (h_eq ▸ Finset.orderEmbOfFin_mem c₀.val c₀.prop α)
      have hzero := hall X₀ hX₀_vec
      rw [hformula X₀ hX₀_vec, Finset.sum_eq_single ⟨c₀, hc₀⟩
        (fun c _ hc ↦ by rw [hdet_other c hc, smul_zero, mul_zero])
        (fun h ↦ (h (Finset.mem_univ _)).elim)] at hzero
      rw [hdet_c₀, zsmul_eq_mul, mul_one] at hzero
      have hsign_ne : ((Set.powersetCard.sign c₀ : ℤ) : F) ≠ 0 := by
        rcases Int.units_eq_one_or (Set.powersetCard.sign c₀) with hs | hs <;> simp [hs]
      exact (mul_eq_zero.mp hzero).resolve_right hsign_ne
    · intro hcond X hX
      rw [hformula X hX]
      refine Finset.sum_eq_zero fun ⟨c, hc⟩ _ ↦ ?_
      rw [hcond c hc, zero_mul]

end RowCriterion


/-! ### 2. Classification of Maximal Varieties and Section 1 Headlines -/


section Classification

variable {F : Type*} [Field F]

private lemma altRowSumZero_forall_cullisDet_eq_zero {n k : ℕ} (hk : Odd k) (hn : 1 ≤ n) :
    ∀ X ∈ altRowSumZeroSubmodule n k F, X.cullisDet = 0 := by
  have _ : NeZero n := ⟨by omega⟩
  let z : Fin n → F := fun i ↦ -((-1 : F) ^ (i : ℕ))
  have hz0 : z 0 = -1 := by simp [z]
  have hcond : ∀ c : Set.powersetCard (Fin n) k, (0 : Fin n) ∉ c.val →
      1 + ∑ α : Fin k, z (c.val.orderEmbOfFin c.prop α) *
        (-1 : F) ^ ((α : ℕ) + (c.val.orderEmbOfFin c.prop α : ℕ)) = 0 := by
    intro c _
    have hterm : ∀ α : Fin k, z (c.val.orderEmbOfFin c.prop α) *
        (-1 : F) ^ ((α : ℕ) + (c.val.orderEmbOfFin c.prop α : ℕ)) = -((-1 : F) ^ (α : ℕ)) :=
      fun α ↦ by
        dsimp only [z]
        rw [pow_add, neg_mul]
        congr 1
        rw [mul_left_comm, ← pow_add, ← two_mul, pow_mul]
        simp
    simp_rw [hterm, Finset.sum_neg_distrib]
    have hsum_odd : ∀ m : ℕ, Odd m → (∑ α : Fin m, (-1 : F) ^ (α : ℕ)) = 1 := by
      intro m hm
      obtain ⟨t, rfl⟩ := hm
      induction t with
      | zero => simp
      | succ t ih =>
        rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 1 + 1 by ring, Fin.sum_univ_castSucc,
          Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih]
        have h1 : (-1 : F) ^ (2 * t + 1) = -1 := Odd.neg_one_pow ⟨t, rfl⟩
        have h2 : (-1 : F) ^ (2 * t + 1 + 1) = 1 := by
          rw [show 2 * t + 1 + 1 = 2 * (t + 1) by ring, pow_mul]; simp
        rw [h1, h2]; ring
    rw [hsum_odd k hk, add_neg_cancel]
  have hall := (forall_cullisDet_eq_zero_iff_one_add_sum_eq_zero hz0).mpr hcond
  intro X hX
  apply hall X
  rw [mem_altRowSumZeroSubmodule_iff, altRowSum_eq_vecMul] at hX
  have hz_eq : z = -fun i : Fin n ↦ (-1 : F) ^ (i : ℕ) := rfl
  rw [hz_eq, Matrix.neg_vecMul, hX, neg_zero]

private lemma odd_and_altRowSum_of_z0_eq_neg_one {n k : ℕ} (hnk : k + 2 ≤ n)
    {z : Fin n → F} (hz0 : z ⟨0, by omega⟩ = -1)
    (hvan : ∀ X : Matrix (Fin n) (Fin k) F, z ᵥ* X = 0 → X.cullisDet = 0) :
    Odd k ∧ ∀ i : Fin n, z i = -((-1 : F) ^ (i : ℕ)) := by
  have _ : NeZero n := ⟨by omega⟩
  have hcond := (forall_cullisDet_eq_zero_iff_one_add_sum_eq_zero hz0).mp hvan
  have hadj : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmn : m + 1 < n),
      z ⟨m, by omega⟩ + z ⟨m + 1, hmn⟩ = 0 := by
    intro m hm1 hmn
    let u₀ : Fin n := ⟨m, by omega⟩
    let u₁ : Fin n := ⟨m + 1, hmn⟩
    let U : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ 1 ≤ x.1 ∧ x ≠ u₀ ∧ x ≠ u₁
    have hu₀0 : u₀ ≠ 0 := fun h ↦ by
      have hv := congrArg Fin.val h; rw [Fin.val_zero] at hv; change m = 0 at hv; omega
    have hu₁0 : u₁ ≠ 0 := fun h ↦ by
      have hv := congrArg Fin.val h; rw [Fin.val_zero] at hv; change m + 1 = 0 at hv; omega
    have hu_ne : u₀ ≠ u₁ := fun h ↦ by
      have hv := congrArg Fin.val h; change m = m + 1 at hv; omega
    have hU_card : k - 1 ≤ U.card := by
      have hcompl : U = ((Finset.univ.erase (0 : Fin n)).erase u₀).erase u₁ := by
        ext x
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        constructor
        · rintro ⟨hx1, hxu₀, hxu₁⟩
          exact ⟨hxu₁, hxu₀, fun h0 ↦ by rw [h0, Fin.val_zero] at hx1; omega⟩
        · rintro ⟨hxu₁, hxu₀, hx0⟩
          refine ⟨?_, hxu₀, hxu₁⟩
          by_contra hlt
          exact hx0 (Fin.ext (by rw [Fin.val_zero]; omega))
      have hu₀_mem : u₀ ∈ Finset.univ.erase (0 : Fin n) :=
        Finset.mem_erase.mpr ⟨hu₀0, Finset.mem_univ _⟩
      have hu₁_mem : u₁ ∈ (Finset.univ.erase (0 : Fin n)).erase u₀ :=
        Finset.mem_erase.mpr ⟨hu_ne.symm, Finset.mem_erase.mpr ⟨hu₁0, Finset.mem_univ _⟩⟩
      rw [hcompl, Finset.card_erase_of_mem hu₁_mem, Finset.card_erase_of_mem hu₀_mem,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨T, hTU, hTcard⟩ := Finset.exists_subset_card_eq hU_card
    have hm_not : u₀ ∉ T := fun h ↦ (Finset.mem_filter.mp (hTU h)).2.2.1 rfl
    have hm1_not : u₁ ∉ T := fun h ↦ (Finset.mem_filter.mp (hTU h)).2.2.2 rfl
    have h0_not_T : (0 : Fin n) ∉ T := by
      intro h
      have h1 := (Finset.mem_filter.mp (hTU h)).2.1
      simp at h1
    by_cases hk0 : k = 0
    · subst hk0
      exfalso
      let e0 : Set.powersetCard (Fin n) 0 := ⟨∅, Finset.card_empty⟩
      simpa using hcond e0 (Finset.notMem_empty 0)
    have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    let c₁ : Set.powersetCard (Fin n) k :=
      ⟨insert u₀ T, by
        rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem hm_not, hTcard]; omega⟩
    let c₂ : Set.powersetCard (Fin n) k :=
      ⟨insert u₁ T, by
        rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem hm1_not, hTcard]; omega⟩
    have hc₁0 : (0 : Fin n) ∉ c₁.val := by
      simp [c₁, h0_not_T, hu₀0.symm]
    have hc₂0 : (0 : Fin n) ∉ c₂.val := by
      simp [c₂, h0_not_T, hu₁0.symm]
    let Sbig : Finset (Fin n) := insert u₀ (insert u₁ T)
    have hSbig_card : Sbig.card = k + 1 := by
      rw [Finset.card_insert_of_notMem (by simp [hm_not, hu_ne]),
        Finset.card_insert_of_notMem hm1_not, hTcard]
      omega
    let emb := Sbig.orderEmbOfFin hSbig_card
    let l₀ := (Sbig.orderIsoOfFin hSbig_card).symm ⟨u₀, Finset.mem_insert_self _ _⟩
    let l₁ := (Sbig.orderIsoOfFin hSbig_card).symm
      ⟨u₁, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
    have hl₀_emb : emb l₀ = u₀ :=
      (Finset.coe_orderIsoOfFin_apply Sbig hSbig_card l₀).symm.trans
        (congrArg Subtype.val ((Sbig.orderIsoOfFin hSbig_card).apply_symm_apply _))
    have hl₁_emb : emb l₁ = u₁ :=
      (Finset.coe_orderIsoOfFin_apply Sbig hSbig_card l₁).symm.trans
        (congrArg Subtype.val ((Sbig.orderIsoOfFin hSbig_card).apply_symm_apply _))
    have hl_lt : l₀ < l₁ := emb.strictMono.lt_iff_lt.mp (by
      rw [hl₀_emb, hl₁_emb, Fin.lt_def]
      change m < m + 1
      omega)
    have hl_succ : l₁.1 = l₀.1 + 1 := by
      by_contra hne_succ
      have hmid_lt1 : l₀.1 + 1 < k + 1 := by have := l₁.isLt; omega
      let mid : Fin (k + 1) := ⟨l₀.1 + 1, hmid_lt1⟩
      have hlt_a : emb l₀ < emb mid := emb.strictMono (by rw [Fin.lt_def]; dsimp [mid]; omega)
      have hlt_b : emb mid < emb l₁ := emb.strictMono (by
        rw [Fin.lt_def]; dsimp [mid]; have : l₀.1 < l₁.1 := hl_lt; omega)
      rw [hl₀_emb] at hlt_a
      rw [hl₁_emb] at hlt_b
      rw [Fin.lt_def] at hlt_a hlt_b
      change m < (emb mid).1 at hlt_a
      change (emb mid).1 < m + 1 at hlt_b
      omega
    let l : Fin k := ⟨l₀.1, by have := l₁.isLt; omega⟩
    have hc₁_erase : c₁.val = Sbig.erase (emb l₁) := by
      rw [hl₁_emb]
      ext x
      simp only [c₁, Sbig, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (rfl | hxT)
        · exact ⟨hu_ne, Or.inl rfl⟩
        · exact ⟨fun h ↦ hm1_not (h ▸ hxT), Or.inr (Or.inr hxT)⟩
      · rintro ⟨hne, rfl | rfl | hxT⟩
        · exact Or.inl rfl
        · exact (hne rfl).elim
        · exact Or.inr hxT
    have hc₂_erase : c₂.val = Sbig.erase (emb l₀) := by
      rw [hl₀_emb]
      ext x
      simp only [c₂, Sbig, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (rfl | hxT)
        · exact ⟨hu_ne.symm, Or.inr (Or.inl rfl)⟩
        · exact ⟨fun h ↦ hm_not (h ▸ hxT), Or.inr (Or.inr hxT)⟩
      · rintro ⟨hne, rfl | rfl | hxT⟩
        · exact (hne rfl).elim
        · exact Or.inl rfl
        · exact Or.inr hxT
    have hemb₁ : ⇑(c₁.val.orderEmbOfFin c₁.prop) = ⇑emb ∘ l₁.succAbove := by
      symm
      refine Finset.orderEmbOfFin_unique c₁.prop (fun a ↦ ?_)
        (emb.strictMono.comp (Fin.strictMono_succAbove l₁))
      rw [hc₁_erase, Finset.mem_erase]
      exact ⟨emb.injective.ne (l₁.succAbove_ne a), Finset.orderEmbOfFin_mem Sbig hSbig_card _⟩
    have hemb₂ : ⇑(c₂.val.orderEmbOfFin c₂.prop) = ⇑emb ∘ l₀.succAbove := by
      symm
      refine Finset.orderEmbOfFin_unique c₂.prop (fun a ↦ ?_)
        (emb.strictMono.comp (Fin.strictMono_succAbove l₀))
      rw [hc₂_erase, Finset.mem_erase]
      exact ⟨emb.injective.ne (l₀.succAbove_ne a), Finset.orderEmbOfFin_mem Sbig hSbig_card _⟩
    have h_agree : ∀ α : Fin k, α ≠ l →
        c₁.val.orderEmbOfFin c₁.prop α = c₂.val.orderEmbOfFin c₂.prop α := fun α hαl ↦ by
      have h1 := congrFun hemb₁ α
      have h2 := congrFun hemb₂ α
      dsimp only [Function.comp_apply] at h1 h2
      rw [h1, h2]; congr 1
      have hl_val : l.1 = l₀.1 := rfl
      by_cases hlt : α.1 < l.1
      · have hlt1 : α.castSucc < l₁ := by
          rw [Fin.lt_def, Fin.val_castSucc]; omega
        have hlt0 : α.castSucc < l₀ := by
          rw [Fin.lt_def, Fin.val_castSucc]; omega
        rw [Fin.succAbove_of_castSucc_lt l₁ α hlt1, Fin.succAbove_of_castSucc_lt l₀ α hlt0]
      · have hgt : l.1 < α.1 := Nat.lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ hαl (Fin.ext h.symm))
        have hle1 : l₁ ≤ α.castSucc := by
          rw [Fin.le_def, Fin.val_castSucc]; omega
        have hle0 : l₀ ≤ α.castSucc := by
          rw [Fin.le_def, Fin.val_castSucc]; omega
        rw [Fin.succAbove_of_le_castSucc l₁ α hle1, Fin.succAbove_of_le_castSucc l₀ α hle0]
    have h_at_l1 : c₁.val.orderEmbOfFin c₁.prop l = u₀ := by
      have h1 := congrFun hemb₁ l
      dsimp only [Function.comp_apply] at h1
      have hlt : l.castSucc < l₁ := by
        rw [Fin.lt_def, Fin.val_castSucc]; change l₀.1 < l₁.1; omega
      have hcast : l.castSucc = l₀ := by ext; rfl
      rw [h1, Fin.succAbove_of_castSucc_lt l₁ l hlt, hcast, hl₀_emb]
    have h_at_l2 : c₂.val.orderEmbOfFin c₂.prop l = u₁ := by
      have h2 := congrFun hemb₂ l
      dsimp only [Function.comp_apply] at h2
      have hle : l₀ ≤ l.castSucc := by
        rw [Fin.le_def, Fin.val_castSucc]
      have hsucc : l.succ = l₁ := by
        ext; change l₀.1 + 1 = l₁.1; omega
      rw [h2, Fin.succAbove_of_le_castSucc l₀ l hle, hsucc, hl₁_emb]
    have hdiff : (1 + ∑ α : Fin k, z (c₁.val.orderEmbOfFin c₁.prop α) *
          (-1 : F) ^ ((α : ℕ) + (c₁.val.orderEmbOfFin c₁.prop α : ℕ))) -
        (1 + ∑ α : Fin k, z (c₂.val.orderEmbOfFin c₂.prop α) *
          (-1 : F) ^ ((α : ℕ) + (c₂.val.orderEmbOfFin c₂.prop α : ℕ))) = 0 := by
      rw [hcond c₁ hc₁0, hcond c₂ hc₂0, sub_zero]
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single l
        (fun α _ hαl ↦ by rw [h_agree α hαl, sub_self])
        (fun h ↦ (h (Finset.mem_univ l)).elim),
      h_at_l1, h_at_l2] at hdiff
    change z u₀ * (-1 : F) ^ ((l : ℕ) + m) - z u₁ * (-1 : F) ^ ((l : ℕ) + (m + 1)) = 0 at hdiff
    have hfactor : z u₀ * (-1 : F) ^ ((l : ℕ) + m) -
        z u₁ * (-1 : F) ^ ((l : ℕ) + (m + 1)) =
        (-1 : F) ^ ((l : ℕ) + m) * (z u₀ + z u₁) := by
      rw [show (l : ℕ) + (m + 1) = ((l : ℕ) + m) + 1 by ring, pow_succ]
      ring
    rw [hfactor] at hdiff
    exact (mul_eq_zero.mp hdiff).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  have hz_rec : ∀ t : ℕ, (ht : t + 1 < n) →
      z ⟨t + 1, ht⟩ = (-1 : F) ^ (t + 1) * (-z ⟨1, by omega⟩) := by
    intro t
    induction t with
    | zero =>
      intro _
      simp
    | succ t ih =>
      intro ht
      have hstep := hadj (t + 1) (by omega) ht
      have hprev := ih (by omega)
      have h1 : z ⟨t + 2, ht⟩ = -z ⟨t + 1, by omega⟩ := eq_neg_of_add_eq_zero_right hstep
      rw [h1, hprev, show t + 1 + 1 = (t + 1) + 1 from rfl, pow_succ]
      ring
  let c₀ : Set.powersetCard (Fin n) k :=
    ⟨Finset.univ.filter (fun x : Fin n ↦ 1 ≤ x.1 ∧ x.1 ≤ k), by
      rw [Set.powersetCard.mem_iff]
      let f : Fin k ↪ Fin n :=
        ⟨fun a ↦ ⟨a.1 + 1, by have := a.isLt; omega⟩, fun a b h ↦ Fin.ext (by
          have hv := congrArg Fin.val h; dsimp only at hv; omega)⟩
      have heq : Finset.univ.filter (fun x : Fin n ↦ 1 ≤ x.1 ∧ x.1 ≤ k) =
          Finset.univ.map f := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨⟨x.1 - 1, by omega⟩, Fin.ext ?_⟩
          change (x.1 - 1) + 1 = x.1
          omega
        · rintro ⟨a, rfl⟩
          have ha_lt := a.isLt
          change 1 ≤ a.1 + 1 ∧ a.1 + 1 ≤ k
          omega
      rw [heq, Finset.card_map, Finset.card_fin]⟩
  have hc₀_not0 : (0 : Fin n) ∉ c₀.val := by simp [c₀]
  have hc₀_emb : ∀ α : Fin k, (c₀.val.orderEmbOfFin c₀.prop α : ℕ) = α.1 + 1 := by
    let g : Fin k ↪o Fin n :=
      OrderEmbedding.ofStrictMono (fun a : Fin k ↦ (⟨a.1 + 1, by have := a.isLt; omega⟩ : Fin n))
        (fun a b hab ↦ by rw [Fin.lt_def]; exact Nat.add_lt_add_right hab 1)
    have huniq : g = c₀.val.orderEmbOfFin c₀.prop :=
      Finset.orderEmbOfFin_unique' c₀.prop fun a ↦ by
        simp only [c₀, Finset.mem_filter, Finset.mem_univ, true_and]
        have ha_lt := a.isLt
        change 1 ≤ a.1 + 1 ∧ a.1 + 1 ≤ k
        omega
    intro α
    exact (congrArg (fun φ : Fin k ↪o Fin n ↦ (φ α : ℕ)) huniq).symm
  have hc₀_eq := hcond c₀ hc₀_not0
  have hterm : ∀ α : Fin k,
      z (c₀.val.orderEmbOfFin c₀.prop α) *
        (-1 : F) ^ ((α : ℕ) + (c₀.val.orderEmbOfFin c₀.prop α : ℕ)) =
      ((-1 : F) ^ (α : ℕ)) * (-z ⟨1, by omega⟩) := fun α ↦ by
    have hemb_fin : c₀.val.orderEmbOfFin c₀.prop α = ⟨α.1 + 1, by have := α.isLt; omega⟩ :=
      Fin.ext (hc₀_emb α)
    rw [hemb_fin, hz_rec α.1 (by have := α.isLt; omega)]
    have hexp : (α.1 + 1) + (α.1 + (α.1 + 1)) = 2 * (α.1 + 1) + α.1 := by ring
    calc
      ((-1 : F) ^ (α.1 + 1) * -z ⟨1, by omega⟩) * (-1 : F) ^ (α.1 + (α.1 + 1))
          = ((-1 : F) ^ (α.1 + 1) * (-1 : F) ^ (α.1 + (α.1 + 1))) * -z ⟨1, by omega⟩ := by ring
      _ = (-1 : F) ^ (2 * (α.1 + 1) + α.1) * -z ⟨1, by omega⟩ := by rw [← pow_add, hexp]
      _ = ((-1 : F) ^ (2 * (α.1 + 1)) * (-1 : F) ^ α.1) * -z ⟨1, by omega⟩ := by rw [pow_add]
      _ = ((-1 : F) ^ α.1) * (-z ⟨1, by omega⟩) := by rw [pow_mul]; simp
  simp_rw [hterm, ← Finset.sum_mul] at hc₀_eq
  have hsum_alt : ∀ m : ℕ, (∑ α : Fin m, (-1 : F) ^ (α : ℕ)) =
      if Odd m then 1 else 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      rcases Nat.even_or_odd m with hm | hm
      · have hnot : ¬ Odd m := Nat.not_odd_iff_even.mpr hm
        have hm1 : Odd (m + 1) := hm.add_one
        rw [ite_eq_right hnot, ite_eq_left hm1, hm.neg_one_pow, zero_add]
      · have hm1 : ¬ Odd (m + 1) := by
          rw [Nat.not_odd_iff_even]; obtain ⟨t, rfl⟩ := hm; exact ⟨t + 1, by ring⟩
        rw [ite_eq_left hm, ite_eq_right hm1, hm.neg_one_pow, add_neg_cancel]
  rw [hsum_alt k] at hc₀_eq
  have hk_odd : Odd k := by
    by_contra hnot_odd
    rw [ite_eq_right hnot_odd, zero_mul, add_zero] at hc₀_eq
    exact one_ne_zero hc₀_eq
  rw [ite_eq_left hk_odd, one_mul] at hc₀_eq
  have hz1 : z ⟨1, by omega⟩ = 1 :=
    neg_injective ((eq_neg_of_add_eq_zero_right hc₀_eq).trans (rfl : (-1 : F) = -1))
  refine ⟨hk_odd, fun i ↦ ?_⟩
  rcases i with ⟨m, hm⟩
  cases m with
  | zero =>
    simpa using hz0
  | succ t =>
    rw [hz_rec t hm, hz1]
    ring

private def vecMulLeftLinearMap (n k : ℕ) (R : Type*) [CommRing R] (z : Fin n → R) :
    Matrix (Fin n) (Fin k) R →ₗ[R] (Fin k → R) where
  toFun X := z ᵥ* X
  map_add' X Y := by
    ext j
    simp [Matrix.vecMul, dotProduct, mul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    ext j
    simp [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_left_comm]

private lemma affineCodim_ker_vecMulLeft {n k : ℕ} {z : Fin n → F} {i₀ : Fin n}
    (hzi₀ : z i₀ ≠ 0) :
    affineCodim ((LinearMap.ker (vecMulLeftLinearMap n k F z) :
        Submodule F (Matrix (Fin n) (Fin k) F)) :
        AffineSubspace F (Matrix (Fin n) (Fin k) F)) = k := by
  have hsurj : LinearMap.range (vecMulLeftLinearMap n k F z) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    refine ⟨Matrix.of fun i j ↦ if i = i₀ then (z i₀)⁻¹ * y j else 0, ?_⟩
    ext j
    simp only [vecMulLeftLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.vecMul, dotProduct,
      Matrix.of_apply]
    rw [Finset.sum_eq_single i₀
      (fun i _ hi ↦ by simp [hi])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [← mul_assoc, mul_inv_cancel₀ hzi₀]
  have hrk := LinearMap.finrank_range_add_finrank_ker (vecMulLeftLinearMap n k F z)
  rw [hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_matrix, Fintype.card_fin,
    Fintype.card_fin, Module.finrank_self, mul_one] at hrk
  rw [affineCodim_def, Submodule.toAffineSubspace_direction,
    Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one]
  change k + Module.finrank F (LinearMap.ker (vecMulLeftLinearMap n k F z)) = n * k at hrk
  change n * k - Module.finrank F (LinearMap.ker (vecMulLeftLinearMap n k F z)) = k
  omega

/-- **Uniqueness of minimal-codimension varieties annihilating Cullis's determinant**: for
`k + 2 ≤ n`, every nonempty affine subspace `K` of `Matrix (Fin n) (Fin k) F` of codimension `k`
on which `Matrix.cullisDet` vanishes has odd `k` and coincides with the linear subspace
`altRowSumZeroSubmodule n k F` of matrices whose alternating row sum vanishes. -/
theorem eq_altRowSumZeroSubmodule_of_affineCodim_eq {n k : ℕ} (hnk : k + 2 ≤ n)
    {K : AffineSubspace F (Matrix (Fin n) (Fin k) F)}
    (hne : (K : Set (Matrix (Fin n) (Fin k) F)).Nonempty)
    (hcod : affineCodim K = k) (hdet : ∀ X ∈ K, X.cullisDet = 0) :
    Odd k ∧ K = (altRowSumZeroSubmodule n k F :
      AffineSubspace F (Matrix (Fin n) (Fin k) F)) := by
  have _ : NeZero n := ⟨by omega⟩
  obtain ⟨z, hzne, hzK⟩ := exists_ne_zero_vecMul_eq_zero_of_affineCodim_eq hnk hne hcod hdet
  obtain ⟨i₀, hzi₀⟩ : ∃ i₀ : Fin n, z i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hzne (funext hall)
  let L : Submodule F (Matrix (Fin n) (Fin k) F) := LinearMap.ker (vecMulLeftLinearMap n k F z)
  have hKL : K ≤ (L : AffineSubspace F (Matrix (Fin n) (Fin k) F)) := fun X hX ↦
    Submodule.mem_toAffineSubspace.mpr (hzK X hX)
  have hK_eq_L : K = (L : AffineSubspace F (Matrix (Fin n) (Fin k) F)) :=
    eq_of_le_of_affineCodim_eq hne hKL (hcod.trans (affineCodim_ker_vecMulLeft hzi₀).symm)
  let z' : Fin n → F := (-(z i₀)⁻¹) • z
  have hz'i₀ : z' i₀ = -1 := by
    simp [z', inv_mul_cancel₀ hzi₀]
  let z0 : Fin n → F := scsVec n k F i₀ z'
  have hz0_zero : z0 ⟨0, by omega⟩ = -1 := by
    change scsVec n k F i₀ z' 0 = -1
    rw [scsVec_zero, hz'i₀]
  let S := cullisSCS n k F i₀
  have hvan0 : ∀ Y : Matrix (Fin n) (Fin k) F, z0 ᵥ* Y = 0 → Y.cullisDet = 0 := by
    intro Y hY
    let X : Matrix (Fin n) (Fin k) F := S.symm Y
    have hSX : S X = Y := S.apply_symm_apply Y
    have hz'X : z' ᵥ* X = 0 := by
      rw [← cullisSCS_vecMul i₀ z' X, hSX]
      exact hY
    have hzX : z ᵥ* X = 0 := by
      have hscale : z = (-z i₀) • z' := by
        simp [z', smul_smul, mul_inv_cancel₀ hzi₀]
      rw [hscale, Matrix.smul_vecMul, hz'X, smul_zero]
    have hX_mem : X ∈ K := by
      rw [hK_eq_L]
      exact Submodule.mem_toAffineSubspace.mpr hzX
    rw [← hSX]
    exact cullisDet_cullisSCS_eq_zero i₀ (hdet X hX_mem)
  obtain ⟨hk_odd, hz0_form⟩ := odd_and_altRowSum_of_z0_eq_neg_one hnk hz0_zero hvan0
  have hK_le_alt : K ≤ (altRowSumZeroSubmodule n k F :
      AffineSubspace F (Matrix (Fin n) (Fin k) F)) := by
    intro X hX
    rw [Submodule.mem_toAffineSubspace, mem_altRowSumZeroSubmodule_iff]
    have hz'X : z' ᵥ* X = 0 := by
      change ((-(z i₀)⁻¹) • z) ᵥ* X = 0
      rw [Matrix.smul_vecMul, hzK X hX, smul_zero]
    have hz0_SX : z0 ᵥ* (S X) = 0 := by
      rw [cullisSCS_vecMul i₀ z' X]
      exact hz'X
    have halt_SX : altRowSum (S X) = 0 := by
      have hz0_eq : z0 = -fun i : Fin n ↦ (-1 : F) ^ (i : ℕ) := funext hz0_form
      rw [hz0_eq, Matrix.neg_vecMul, neg_eq_zero, ← altRowSum_eq_vecMul] at hz0_SX
      exact hz0_SX
    exact altRowSum_eq_zero_of_cullisSCS hk_odd i₀ halt_SX
  refine ⟨hk_odd, eq_of_le_of_affineCodim_eq hne hK_le_alt ?_⟩
  rw [hcod, affineCodim_altRowSumZeroSubmodule (by omega : 1 ≤ n) F]

/-- **Classification of maximal affine varieties annihilating Cullis's determinant
(`thm:MaxDimKEvenAltSumZero`, repaired)**: for `k + 2 ≤ n` and a nonempty affine subspace `K` of
`Matrix (Fin n) (Fin k) F`, `Matrix.cullisDet` vanishes on `K` with `affineCodim K = k` if and only
if `k` is odd and `K` equals `altRowSumZeroSubmodule n k F`. -/
theorem forall_cullisDet_eq_zero_and_affineCodim_eq_iff {n k : ℕ} (hnk : k + 2 ≤ n)
    {K : AffineSubspace F (Matrix (Fin n) (Fin k) F)}
    (hne : (K : Set (Matrix (Fin n) (Fin k) F)).Nonempty) :
    ((∀ X ∈ K, X.cullisDet = 0) ∧ affineCodim K = k) ↔
      (Odd k ∧ K = (altRowSumZeroSubmodule n k F :
        AffineSubspace F (Matrix (Fin n) (Fin k) F))) := by
  constructor
  · rintro ⟨hdet, hcod⟩
    exact eq_altRowSumZeroSubmodule_of_affineCodim_eq hnk hne hcod hdet
  · rintro ⟨hk_odd, rfl⟩
    exact ⟨altRowSumZero_forall_cullisDet_eq_zero hk_odd (by omega),
      affineCodim_altRowSumZeroSubmodule (by omega) F⟩

/-- **First main theorem (`thm:mainthm1`, repaired)**: for `k + 2 ≤ n`, a subspace
`V : Submodule F (Matrix (Fin n) (Fin k) F)`, and a matrix `A : Matrix (Fin n) (Fin k) F` forming
the linear variety `K = AffineSubspace.mk' A V`, `Matrix.cullisDet` vanishes on `K` with
`affineCodim K = k` if and only if `k` is odd, `V = altRowSumZeroSubmodule n k F`, and
`altRowSum A = 0` (equivalently `K = altRowSumZeroSubmodule n k F`). -/
theorem mk'_forall_cullisDet_eq_zero_and_affineCodim_eq_iff {n k : ℕ} (hnk : k + 2 ≤ n)
    (V : Submodule F (Matrix (Fin n) (Fin k) F)) (A : Matrix (Fin n) (Fin k) F) :
    ((∀ X ∈ AffineSubspace.mk' A V, X.cullisDet = 0) ∧
        affineCodim (AffineSubspace.mk' A V) = k) ↔
      (Odd k ∧ V = altRowSumZeroSubmodule n k F ∧ altRowSum A = 0) := by
  rw [forall_cullisDet_eq_zero_and_affineCodim_eq_iff hnk ⟨A, self_mem_mk' A V⟩]
  refine and_congr_right fun _ ↦ ?_
  let W := altRowSumZeroSubmodule n k F
  constructor
  · intro hEq
    have hdir : V = W := by
      have hd := congrArg AffineSubspace.direction hEq
      rwa [direction_mk', Submodule.toAffineSubspace_direction] at hd
    have hA : A ∈ (W : AffineSubspace F (Matrix (Fin n) (Fin k) F)) :=
      hEq ▸ self_mem_mk' A V
    exact ⟨hdir, hA⟩
  · rintro ⟨rfl, hA⟩
    have hAW : A ∈ W := (mem_altRowSumZeroSubmodule_iff A).mpr hA
    ext X
    simp only [mem_mk', Submodule.mem_toAffineSubspace, vsub_eq_sub]
    constructor
    · intro h
      have hsum := W.add_mem h hAW
      rwa [sub_add_cancel] at hsum
    · intro h
      exact W.sub_mem h hAW

/-- **Second main theorem (`thm:mainthm2`)**: for `k ≤ n`, if `V` is a linear subspace of
`Matrix (Fin n) (Fin k) F` and `A : Matrix (Fin n) (Fin k) F` is such that `X.cullisDet = 0` for
every `X ∈ AffineSubspace.mk' A V`, then `(V : AffineSubspace F (Matrix (Fin n) (Fin k) F))` has
codimension at least `k` (equivalently `n * k - Module.finrank F V ≥ k`). -/
theorem mk'_affineCodim_ge_of_forall_cullisDet_eq_zero {n k : ℕ} (hkn : k ≤ n)
    (V : Submodule F (Matrix (Fin n) (Fin k) F)) (A : Matrix (Fin n) (Fin k) F)
    (hdet : ∀ X ∈ AffineSubspace.mk' A V, X.cullisDet = 0) :
    k ≤ affineCodim ((V : Submodule F (Matrix (Fin n) (Fin k) F)) :
      AffineSubspace F (Matrix (Fin n) (Fin k) F)) := by
  have hcod := affineCodim_ge_of_forall_cullisDet_eq_zero hkn (AffineSubspace.mk' A V)
    ⟨A, self_mem_mk' A V⟩ hdet
  rw [affineCodim_mk'] at hcod
  rw [affineCodim_def, Submodule.toAffineSubspace_direction]
  exact hcod

/-- **Even-`k` strict codimension lower bound**: when `k` is even and `k + 2 ≤ n`, every nonempty
affine subspace `K` of `Matrix (Fin n) (Fin k) F` on which `Matrix.cullisDet` vanishes has
codimension strictly greater than `k` (`k + 1 ≤ affineCodim K`). -/
theorem lt_affineCodim_of_even_of_forall_cullisDet_eq_zero {n k : ℕ} (hk : Even k)
    (hnk : k + 2 ≤ n) {K : AffineSubspace F (Matrix (Fin n) (Fin k) F)}
    (hne : (K : Set (Matrix (Fin n) (Fin k) F)).Nonempty)
    (hdet : ∀ X ∈ K, X.cullisDet = 0) :
    k < affineCodim K := by
  have hge := affineCodim_ge_of_forall_cullisDet_eq_zero (by omega : k ≤ n) K hne hdet
  refine lt_of_le_of_ne hge fun heq ↦ ?_
  have hodd := (eq_altRowSumZeroSubmodule_of_affineCodim_eq hnk hne heq.symm hdet).1
  exact (Nat.not_odd_iff_even.mpr hk) hodd

/-- **Dieudonné's theorem on affine subspaces of singular square matrices (`thm:Dieudonne`)**: for
`V : Submodule F (Matrix (Fin n) (Fin n) F)` and `A : Matrix (Fin n) (Fin n) F` with
`K = AffineSubspace.mk' A V`:
1. Unconditionally (over every field `F` and every `n : ℕ`), if `X.det = 0` for all `X ∈ K`, then
   `Module.finrank F V ≤ n ^ 2 - n`.
2. If moreover `Nat.card F ≠ 2 ∨ n ≠ 2` and `Module.finrank F V = n ^ 2 - n`, then either all
   matrices in `K` share a common nonzero right nullvector or all transposes share a common nonzero
   right nullvector. -/
theorem mk'_dieudonne_singular {n : ℕ} (V : Submodule F (Matrix (Fin n) (Fin n) F))
    (A : Matrix (Fin n) (Fin n) F) (hdet : ∀ X ∈ AffineSubspace.mk' A V, X.det = 0) :
    Module.finrank F V ≤ n ^ 2 - n ∧
      (Nat.card F ≠ 2 ∨ n ≠ 2 → Module.finrank F V = n ^ 2 - n →
        (∃ v : Fin n → F, v ≠ 0 ∧ ∀ X ∈ AffineSubspace.mk' A V, X *ᵥ v = 0) ∨
          (∃ v : Fin n → F, v ≠ 0 ∧ ∀ X ∈ AffineSubspace.mk' A V, Xᵀ *ᵥ v = 0)) := by
  let K := AffineSubspace.mk' A V
  have hKne : (K : Set (Matrix (Fin n) (Fin n) F)).Nonempty := ⟨A, self_mem_mk' A V⟩
  have hdir : K.direction = V := direction_mk' A V
  refine ⟨?_, fun hFn hdim ↦ ?_⟩
  · have hle := Matrix.finrank_direction_le_of_forall_det_eq_zero K hKne hdet
    rwa [hdir] at hle
  · exact Matrix.exists_mulVec_eq_zero_or_transpose_of_forall_det_eq_zero K hKne hdet hFn
      (by rwa [hdir])

end Classification

/-! ### 3. Concrete Intended-Domain Non-Vacuity and Impossibility Witnesses -/

section NonVacuity

/-- Concrete non-vacuity witness at `(n, k) = (5, 3)` over `ℚ`: the `12`-dimensional subspace
`altRowSumZeroSubmodule 5 3 ℚ` inside `15`-dimensional `Matrix (Fin 5) (Fin 3) ℚ` satisfies
`3 + 2 ≤ 5`, `Odd 3`, codimension `3`, dimension `12`, and annihilates `Matrix.cullisDet` on every
element. -/
theorem nonvacuity_five_three_rat :
    let V := altRowSumZeroSubmodule 5 3 ℚ
    let K : AffineSubspace ℚ (Matrix (Fin 5) (Fin 3) ℚ) := V
    (K : Set (Matrix (Fin 5) (Fin 3) ℚ)).Nonempty ∧
      (∀ X ∈ K, X.cullisDet = 0) ∧
      affineCodim K = 3 ∧
      Module.finrank ℚ V = 12 := by
  intro V K
  have hne : (K : Set (Matrix (Fin 5) (Fin 3) ℚ)).Nonempty := ⟨0, V.zero_mem⟩
  have hiff := (forall_cullisDet_eq_zero_and_affineCodim_eq_iff (n := 5) (k := 3) (by omega)
    (K := K) hne).mpr ⟨⟨1, rfl⟩, rfl⟩
  have hsum := finrank_direction_add_affineCodim K
  rw [Submodule.toAffineSubspace_direction, hiff.2, Module.finrank_matrix, Fintype.card_fin,
    Fintype.card_fin, Module.finrank_self, mul_one] at hsum
  exact ⟨hne, hiff.1, hiff.2, by omega⟩

/-- Concrete non-vacuity witness in characteristic `2` at `(n, k) = (5, 3)` over `ZMod 2`: the
`12`-dimensional subspace `altRowSumZeroSubmodule 5 3 (ZMod 2)` satisfies all hypotheses of
the main classification theorem over `𝔽₂`. -/
theorem nonvacuity_five_three_zmodTwo :
    let V := altRowSumZeroSubmodule 5 3 (ZMod 2)
    let K : AffineSubspace (ZMod 2) (Matrix (Fin 5) (Fin 3) (ZMod 2)) := V
    (K : Set (Matrix (Fin 5) (Fin 3) (ZMod 2))).Nonempty ∧
      (∀ X ∈ K, X.cullisDet = 0) ∧
      affineCodim K = 3 ∧
      Module.finrank (ZMod 2) V = 12 := by
  intro V K
  have hne : (K : Set (Matrix (Fin 5) (Fin 3) (ZMod 2))).Nonempty := ⟨0, V.zero_mem⟩
  have hiff := (forall_cullisDet_eq_zero_and_affineCodim_eq_iff (n := 5) (k := 3) (by omega)
    (K := K) hne).mpr ⟨⟨1, rfl⟩, rfl⟩
  have hsum := finrank_direction_add_affineCodim K
  rw [Submodule.toAffineSubspace_direction, hiff.2, Module.finrank_matrix, Fintype.card_fin,
    Fintype.card_fin, Module.finrank_self, mul_one] at hsum
  exact ⟨hne, hiff.1, hiff.2, by omega⟩

/-- Concrete even-`k` impossibility witness at `(n, k) = (4, 2)`: over any field `F`, no nonempty
affine subspace of `Matrix (Fin 4) (Fin 2) F` of codimension `2` (dimension `6`) can annihilate
`Matrix.cullisDet`; every nonempty annihilating variety has codimension at least `3`. -/
theorem impossibility_even_four_two {F : Type*} [Field F]
    {K : AffineSubspace F (Matrix (Fin 4) (Fin 2) F)}
    (hne : (K : Set (Matrix (Fin 4) (Fin 2) F)).Nonempty)
    (hdet : ∀ X ∈ K, X.cullisDet = 0) :
    3 ≤ affineCodim K :=
  lt_affineCodim_of_even_of_forall_cullisDet_eq_zero ⟨1, rfl⟩ (by omega) hne hdet

end NonVacuity


end Papers.arxiv_2512_21098

