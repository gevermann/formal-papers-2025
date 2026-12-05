module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Caleb Koch, Jane Lange, Carmen
   Strassle, Li-Yang Tan, "The power of quantum circuits in sampling", arXiv:2510.03645,
   https://arxiv.org/abs/2510.03645. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.FoldedReedSolomon.LinearAlgebraic
public import Papers.arxiv_2510_03645.DualCode

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pairing Inverse and Guruswami `k = 3` Algebraic Lemmas for the Dual YZ Code

This module provides the two algebraic building blocks of the polynomial-time dual YZ decoder:
1. A computable polynomial-time inverse `bfPairInvCols` / `bfPairInvApply` of the `ZMod 2`-bilinear
   pairing isomorphism `bfPairMap` on `Cslib.BinaryField w`, proved exact via `bfSolveAffine_spec`.
2. Guruswami's `k = 3` linear-algebraic list-decoding theorems (`frsListEvalMap_eq_of_blockHW_le`
   and `finrank_ker_frsListEvalMap_le_two`) specialized to the rate-`1/8` dual folded Reed–Solomon
   code of `yzCode n` up to block error radius `3 n / 5`.

## Main definitions

* `Papers.arxiv_2510_03645.bfPairAugMat`, `bfPairInvCols`, `bfPairInvApply`: computable inverse
  of `bfPairMap`.
* `Papers.arxiv_2510_03645.frsD1`, `frsD0`: degree parameters for Guruswami `k = 3` interpolation.

## Main results

* `Papers.arxiv_2510_03645.fieldOfBits_bfPairInvApply`: exact inverse specification for
  `bfPairMap`.
* `Papers.arxiv_2510_03645.frsListEvalMap_eq_of_blockHW_le`,
  `finrank_ker_frsListEvalMap_le_two`: algebraic decoding equation and kernel dimension bound `≤ 2`.
* `Papers.arxiv_2510_03645.computableInPolyTime_bfPairInvCols`,
  `computableInPolyTime_bfPairInvApply`, `computableInPolyTime_frsD1`, `computableInPolyTime_frsD0`:
  polynomial-time Turing-machine certificates.
-/

public section

namespace Papers.arxiv_2510_03645

open Cslib Cslib.BinaryField Cslib.BitString InformationTheory
open Turing.MultiTapeTM ComputableInPolyTime
open Polynomial

attribute [local irreducible] ComputableInPolyTime

private theorem list_sum_map_range' {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  have h : (List.range n).map f = List.ofFn (fun i : Fin n => f i.val) :=
    List.ext_getElem (by simp) fun i hi _ => by simp
  rw [h, List.sum_ofFn]

/-! ### 1. Computable inverse of the `ZMod 2`-bilinear pairing `bfPairMap` -/

/-- Augmented `w × (w + 1)` matrix over `BinaryField w` representing `P * x = e_u`, where `P` is
the `ZMod 2`-matrix of `bfPairMap` embedded via `{bfZero w, bfOne w}`. -/
def bfPairAugMat (tab : List (List (List Bool))) (u : ℕ) : List (List (List Bool)) :=
  (List.range tab.length).map fun r =>
    ((List.range tab.length).map fun v =>
      if (tableEntry tab r v).getD 0 false then bfOne tab.length else bfZero tab.length) ++
    [if r == u then bfOne tab.length else bfZero tab.length]

/-- Precomputed columns of the inverse matrix `P⁻¹` over `ZMod 2` (stored as `w`-bit words in
`{bfZero w, bfOne w}`). -/
def bfPairInvCols (tab : List (List (List Bool))) : List (List (List Bool)) :=
  (List.range tab.length).map fun u => (bfSolveAffine tab tab.length (bfPairAugMat tab u)).1

/-- Apply `(bfPairMap hw).symm` in power-basis coordinates using precomputed `invCols`. -/
def bfPairInvApply (invCols : List (List (List Bool))) (y : List Bool) : List Bool :=
  (List.range invCols.length).map fun v =>
    ((List.range invCols.length).map fun u =>
      y.getD u false && ((invCols.getD u []).getD v []).getD 0 false).foldl Bool.xor false

theorem length_bfPairInvCols (tab : List (List (List Bool))) :
    (bfPairInvCols tab).length = tab.length := by
  simp [bfPairInvCols]

theorem length_bfPairInvApply (invCols : List (List (List Bool))) (y : List Bool) :
    (bfPairInvApply invCols y).length = invCols.length := by
  simp [bfPairInvApply]

theorem fieldOfBits_bfPairInvApply {w : ℕ} (hw : w ≠ 0) {tab : List (List (List Bool))}
    (htab : IsMulTable (BinaryField.basis hw) tab) (y : List Bool) :
    fieldOfBits (BinaryField.basis hw) (bfPairInvApply (bfPairInvCols tab) y) =
      (bfPairMap hw).symm (fieldOfBits (BinaryField.basis hw) y) := by
  let B := BinaryField.basis hw
  let P : Fin w → Fin w → ZMod 2 := fun r v => bitEquiv.symm ((tableEntry tab r v).getD 0 false)
  have hpair_repr : ∀ (z : BinaryField w) (r : Fin w),
      B.repr (bfPairMap hw z) r = ∑ v : Fin w, P r v * B.repr z v := by
    intro z r
    rw [bfPairMap_apply, repr_bfPairLin]
    conv_lhs => rw [← B.sum_repr z]
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm, htab.2 r v, bfTr0_apply, repr_fieldOfBits]
  have hP_inj : ∀ d : Fin w → BinaryField w,
      (∀ r : Fin w, ∑ v : Fin w, algebraMap (ZMod 2) (BinaryField w) (P r v) * d v = 0) →
      ∀ v : Fin w, d v = 0 := by
    intro d hd
    have hcoord : ∀ k : Fin w, ∀ v : Fin w, B.repr (d v) k = 0 := by
      intro k
      let zk : BinaryField w := ∑ v : Fin w, B.repr (d v) k • B v
      have hzk_repr : ∀ v : Fin w, B.repr zk v = B.repr (d v) k := fun v => by
        simp [zk, Finsupp.single_apply]
      have hpair0 : bfPairMap hw zk = 0 := by
        apply B.repr.injective
        ext r
        rw [map_zero, Finsupp.zero_apply, hpair_repr]
        have hdr := congrArg (fun x => B.repr x k) (hd r)
        rw [map_zero, Finsupp.zero_apply, map_sum, Finset.sum_apply'] at hdr
        rw [← hdr]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul, hzk_repr v]
      have hzk0 : zk = 0 := (bfPairMap hw).injective (hpair0.trans (map_zero _).symm)
      intro v
      rw [← hzk_repr v, hzk0, map_zero, Finsupp.zero_apply]
    intro v
    apply B.repr.injective
    ext k
    rw [map_zero, Finsupp.zero_apply]
    exact hcoord k v
  have hcol_bit : ∀ (u v : Fin w),
      bitEquiv.symm ((((bfPairInvCols tab).getD u.val []).getD v.val []).getD 0 false) =
        B.repr ((bfPairMap hw).symm (B u)) v := by
    intro u
    let M := bfPairAugMat tab u.val
    have hM_len : M.length = w := by simp [M, bfPairAugMat, htab.1]
    have hM_row : ∀ row ∈ M, row.length = w + 1 := by
      intro row hrow
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hrow
      simp [htab.1]
    have hM_entry : ∀ row ∈ M, ∀ e ∈ row, e.length = w := by
      intro row hrow e he
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hrow
      rcases List.mem_append.mp he with he | he
      · obtain ⟨v, _, rfl⟩ := List.mem_map.mp he
        split_ifs <;> simp [length_bfOne, length_bfZero, htab.1]
      · simp only [List.mem_singleton] at he
        subst he
        split_ifs <;> simp [length_bfOne, length_bfZero, htab.1]
    have hM_lhs : ∀ (r v : Fin w),
        matEntry hw M r.val v.val = algebraMap (ZMod 2) (BinaryField w) (P r v) := by
      intro r v
      have hrow : M.getD r.val [] =
          ((List.range w).map fun v' =>
            if (tableEntry tab r.val v').getD 0 false then bfOne w else bfZero w) ++
          [if r.val == u.val then bfOne w else bfZero w] := by
        simp [M, bfPairAugMat, htab.1, List.getD_eq_getElem?_getD, r.isLt]
      have hent : (M.getD r.val []).getD v.val [] =
          if (tableEntry tab r.val v.val).getD 0 false then bfOne w else bfZero w := by
        rw [hrow, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [v.isLt])]
        simp [v.isLt]
      rw [matEntry_eq, hent]
      dsimp only [P]
      cases hb : (tableEntry tab r.val v.val).getD 0 false
      · simp [fieldOfBits_bfZero, bitEquiv_symm_false]
      · simp [fieldOfBits_bfOne hw, bitEquiv_symm_true]
    have hM_rhs : ∀ (r : Fin w),
        matEntry hw M r.val w = algebraMap (ZMod 2) (BinaryField w) (if r = u then 1 else 0) := by
      intro r
      have hrow : M.getD r.val [] =
          ((List.range w).map fun v' =>
            if (tableEntry tab r.val v').getD 0 false then bfOne w else bfZero w) ++
          [if r.val == u.val then bfOne w else bfZero w] := by
        simp [M, bfPairAugMat, htab.1, List.getD_eq_getElem?_getD, r.isLt]
      have hent : (M.getD r.val []).getD w [] =
          if r.val == u.val then bfOne w else bfZero w := by
        rw [hrow, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
        simp
      rw [matEntry_eq, hent]
      by_cases hru : r = u
      · subst hru
        simp [fieldOfBits_bfOne hw]
      · have hne : r.val ≠ u.val := fun h => hru (Fin.ext h)
        simp [hru, hne, fieldOfBits_bfZero]
    let xu : BinaryField w := (bfPairMap hw).symm (B u)
    let Xu : Fin w → BinaryField w := fun v => algebraMap (ZMod 2) (BinaryField w) (B.repr xu v)
    have hXu_sol : ∀ r < M.length,
        (∑ v : Fin w, matEntry hw M r v.val * Xu v) = matEntry hw M r w := by
      intro r hr
      have hr' : r < w := by omega
      let rf : Fin w := ⟨r, hr'⟩
      change (∑ v : Fin w, matEntry hw M rf.val v.val * Xu v) = matEntry hw M rf.val w
      simp_rw [hM_lhs rf, Xu, ← map_mul, ← map_sum, hM_rhs rf]
      congr 1
      rw [← hpair_repr xu rf]
      simp [xu, Finsupp.single_apply, eq_comm]
    have hspec := bfSolveAffine_spec hw htab M hM_row hM_entry
    have hsol := (hspec.2.2.2.2.2 Xu hXu_sol).1
    let sol := (bfSolveAffine tab w M).1
    have hdiff0 : ∀ r : Fin w,
        ∑ v : Fin w, algebraMap (ZMod 2) (BinaryField w) (P r v) *
          (vecEntry hw sol v.val + Xu v) = 0 := by
      intro r
      simp_rw [mul_add, Finset.sum_add_distrib, ← hM_lhs r]
      have hr : r.val < M.length := by rw [hM_len]; exact r.isLt
      rw [hsol r.val hr, hXu_sol r.val hr, CharTwo.add_self_eq_zero]
    have heq_sol : ∀ v : Fin w, vecEntry hw sol v.val = Xu v := fun v =>
      CharTwo.add_eq_zero.mp (hP_inj (fun v => vecEntry hw sol v.val + Xu v) hdiff0 v)
    intro v
    have hcol_get : (bfPairInvCols tab).getD u.val [] = sol := by
      simp [bfPairInvCols, sol, M, htab.1, List.getD_eq_getElem?_getD, u.isLt]
    rw [hcol_get]
    have h0 : B.repr (vecEntry hw sol v.val) ⟨0, Nat.pos_of_ne_zero hw⟩ =
        B.repr (Xu v) ⟨0, Nat.pos_of_ne_zero hw⟩ :=
      congrArg (fun z => B.repr z ⟨0, _⟩) (heq_sol v)
    rw [vecEntry_eq, repr_fieldOfBits] at h0
    have h1 : B.repr (Xu v) ⟨0, Nat.pos_of_ne_zero hw⟩ = B.repr xu v := by
      have hXu_smul : Xu v = B.repr xu v • (1 : BinaryField w) := by
        rw [Algebra.smul_def, mul_one]
      have h1B : (1 : BinaryField w) = B ⟨0, Nat.pos_of_ne_zero hw⟩ := by
        rw [BinaryField.basis_apply, pow_zero]
      rw [hXu_smul, map_smul, h1B, Module.Basis.repr_self, Finsupp.smul_apply,
        Finsupp.single_eq_same, smul_eq_mul, mul_one]
    exact h0.trans h1
  apply B.repr.injective
  ext v
  rw [repr_fieldOfBits]
  have hget : (bfPairInvApply (bfPairInvCols tab) y).getD v.val false =
      ((List.range w).map fun u =>
        y.getD u false && (((bfPairInvCols tab).getD u []).getD v.val []).getD 0 false).foldl
        Bool.xor false := by
    simp [bfPairInvApply, length_bfPairInvCols, htab.1, List.getD_eq_getElem?_getD, v.isLt]
  rw [hget, bitEquiv_symm_foldl_xor, List.map_map, Function.comp_def, list_sum_map_range']
  have hy_exp : fieldOfBits B y = ∑ u : Fin w, bitEquiv.symm (y.getD u.val false) • B u := rfl
  rw [hy_exp, map_sum, map_sum, Finset.sum_apply']
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, ← hcol_bit u v]
  cases y.getD u.val false <;>
    cases (((bfPairInvCols tab).getD u.val []).getD v.val []).getD 0 false <;>
    simp [bitEquiv_symm_false, bitEquiv_symm_true]

/-! ### 2. Guruswami `k = 3` linear-algebraic list-decoding theorems -/

theorem coeff_comp_C_mul_X_dual {R : Type*} [CommRing R] (q : R[X]) (c : R) (k : ℕ) :
    (q.comp (Polynomial.C c * Polynomial.X)).coeff k = q.coeff k * c ^ k := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => simp [Polynomial.add_comp, hp₁, hp₂, add_mul]
  | monomial d a =>
    nth_rw 1 [← Polynomial.C_mul_X_pow_eq_monomial]
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, mul_pow,
      ← Polynomial.C_pow, ← mul_assoc, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    simp only [Finsupp.single_apply]
    split_ifs with h
    · subst h; rfl
    · simp

theorem natDegree_comp_C_mul_X_le_dual {R : Type*} [CommRing R] (q : R[X]) (c : R) :
    (q.comp (Polynomial.C c * Polynomial.X)).natDegree ≤ q.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro d hd
  rw [coeff_comp_C_mul_X_dual, Polynomial.coeff_eq_zero_of_natDegree_lt hd, zero_mul]

theorem natDegree_le_sub_one_of_mem_degreeLT_dual {F : Type*} [Field F] {K : ℕ}
    {f : F[X]} (hf : f ∈ Polynomial.degreeLT F K) : f.natDegree ≤ K - 1 := by
  by_cases hf0 : f = 0
  · simp [hf0]
  · have hlt : f.natDegree < K :=
      (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr (Polynomial.mem_degreeLT.mp hf)
    omega

private theorem injective_block_shift_eval' {F : Type*} [Field F] {γ : F} {m N d : ℕ}
    (hd : 1 ≤ d) (hdm : d ≤ m) (hinj : Function.Injective fun t : Fin (m * N) => γ ^ (t : ℕ)) :
    Function.Injective fun p : Fin N × Fin (m - d + 1) => γ ^ ((p.1 : ℕ) * m + (p.2 : ℕ)) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hp
  have hj₁m : (j₁ : ℕ) < m := by have := j₁.isLt; omega
  have hj₂m : (j₂ : ℕ) < m := by have := j₂.isLt; omega
  have hlt₁ : (i₁ : ℕ) * m + (j₁ : ℕ) < m * N := by nlinarith [i₁.2, hj₁m]
  have hlt₂ : (i₂ : ℕ) * m + (j₂ : ℕ) < m * N := by nlinarith [i₂.2, hj₂m]
  have heq : (i₁ : ℕ) * m + (j₁ : ℕ) = (i₂ : ℕ) * m + (j₂ : ℕ) :=
    Fin.mk.inj (hinj (by simpa using hp :
      γ ^ ((⟨(i₁ : ℕ) * m + (j₁ : ℕ), hlt₁⟩ : Fin (m * N)) : ℕ) =
      γ ^ ((⟨(i₂ : ℕ) * m + (j₂ : ℕ), hlt₂⟩ : Fin (m * N)) : ℕ)))
  have hi : (i₁ : ℕ) = (i₂ : ℕ) := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : ((i₁ : ℕ) + 1) * m ≤ (i₂ : ℕ) * m := Nat.mul_le_mul_right m hlt
      rw [add_mul, one_mul] at h1; omega
    · have h1 : ((i₂ : ℕ) + 1) * m ≤ (i₁ : ℕ) * m := Nat.mul_le_mul_right m hlt
      rw [add_mul, one_mul] at h1; omega
  have hj : (j₁ : ℕ) = (j₂ : ℕ) := by rw [hi] at heq; omega
  exact Prod.ext (Fin.ext hi) (Fin.ext hj)

/-- Degree parameter `D₁ = ⌊((m - 2) * n - K_d + 1) / 4⌋ + 1` for Guruswami `k = 3`
interpolation. -/
def frsD1 (n : ℕ) : ℕ :=
  ((yzFolding n - 2) * n - yzDualDim n + 1) / 4 + 1

/-- Degree parameter `D₀ = D₁ + K_d - 1` for `A₀` in Guruswami `k = 3` interpolation. -/
def frsD0 (n : ℕ) : ℕ :=
  frsD1 n + yzDualDim n - 1

theorem frsD1_eq (n : ℕ) :
    frsD1 n = ((yzFolding n - 2) * n - yzDualDim n + 1) / 4 + 1 := by rfl

theorem frsD0_eq (n : ℕ) :
    frsD0 n = frsD1 n + yzDualDim n - 1 := by rfl

/-- Any polynomial `f` whose FRS encoding agrees with `g` outside `≤ 3 n / 5` blocks satisfies
`frsListEvalMap γ K_d 3 A f = A₀` in characteristic 2. -/
theorem frsListEvalMap_eq_of_blockHW_le {n : ℕ} (hn : 1 ≤ n)
    (g : Fin n → Fin (yzFolding n) → BinaryField (yzFieldDeg n))
    (A₀ : Polynomial.degreeLT (BinaryField (yzFieldDeg n)) (frsD0 n))
    (A : Fin 3 → Polynomial.degreeLT (BinaryField (yzFieldDeg n)) (frsD1 n))
    (hΦ : ∀ (i : Fin n) (j : Fin (yzFolding n - 2)),
      A₀.1.eval ((yzPrimitive n) ^ ((i : ℕ) * yzFolding n + (j : ℕ))) +
        ∑ r : Fin 3, (A r).1.eval ((yzPrimitive n) ^ ((i : ℕ) * yzFolding n + (j : ℕ))) *
          g i ⟨(j : ℕ) + (r : ℕ), by have := j.isLt; rw [yzFolding_eq] at *; omega⟩ = 0)
    (f : Polynomial.degreeLT (BinaryField (yzFieldDeg n)) (yzDualDim n))
    (hdist : (Finset.univ.filter fun i : Fin n =>
        frsEncode (yzPrimitive n) (yzFolding n) n f.1 i ≠ g i).card ≤ 3 * n / 5) :
    frsListEvalMap (yzPrimitive n) (yzDualDim n) 3 (fun r => (A r).1) f = A₀.1 := by
  classical
  let m := yzFolding n
  let K := yzDualDim n
  let M := (m - 2) * n - K
  let d := (M + 1) / 4
  let D₁ := frsD1 n
  let D₀ := frsD0 n
  have hm_eq : m = 32 * n := yzFolding_eq n
  have hK_eq : K = 4 * n ^ 2 := yzDualDim_eq n
  have hK_lt : K < (m - 2) * n := by
    rw [hm_eq, hK_eq]
    have h1 : (32 * n - 2) * n + 2 * n = 32 * n ^ 2 := by
      have : 2 ≤ 32 * n := by omega
      zify [this]; ring
    nlinarith
  have hK1 : 1 ≤ K := by rw [hK_eq]; nlinarith
  have hD₁ : D₁ = d + 1 := rfl
  have hD₀ : D₀ = D₁ + K - 1 := rfl
  let P : Polynomial (BinaryField (yzFieldDeg n)) :=
    A₀.1 + frsListEvalMap (yzPrimitive n) K 3 (fun r => (A r).1) f
  have hP_deg : P.natDegree < D₀ := by
    have hA₀_deg : A₀.1.natDegree ≤ D₀ - 1 := natDegree_le_sub_one_of_mem_degreeLT_dual A₀.2
    have hsum_deg :
        (∑ r : Fin 3, (A r).1 *
          f.1.comp (Polynomial.C ((yzPrimitive n) ^ (r : ℕ)) * Polynomial.X)).natDegree ≤
          D₀ - 1 := by
      refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun r _ => ?_)
      have hAr : (A r).1.natDegree ≤ D₁ - 1 := natDegree_le_sub_one_of_mem_degreeLT_dual (A r).2
      have hfcomp :
          (f.1.comp (Polynomial.C ((yzPrimitive n) ^ (r : ℕ)) * Polynomial.X)).natDegree ≤
            K - 1 :=
        (natDegree_comp_C_mul_X_le_dual _ _).trans (natDegree_le_sub_one_of_mem_degreeLT_dual f.2)
      refine Polynomial.natDegree_mul_le.trans ?_
      omega
    have hle : P.natDegree ≤ D₀ - 1 := by
      dsimp only [P]
      rw [frsListEvalMap_apply]
      exact (Polynomial.natDegree_add_le _ _).trans (max_le hA₀_deg hsum_deg)
    omega
  let I_agree : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n => frsEncode (yzPrimitive n) m n f.1 i = g i
  let t : ℕ := I_agree.card
  have hpart := (Finset.univ : Finset (Fin n)).card_filter_add_card_filter_not
    (fun i : Fin n => frsEncode (yzPrimitive n) m n f.1 i = g i)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  have hpart' : t + (Finset.univ.filter fun i : Fin n =>
      frsEncode (yzPrimitive n) (yzFolding n) n f.1 i ≠ g i).card = n := hpart
  have ht_ge : 2 * n ≤ 5 * t := by omega
  have h_ineq : (m - 2) * n + 3 * K < 4 * (t * (m - 2)) := by
    have h5lhs : 5 * ((m - 2) * n + 3 * K) < 5 * (4 * (t * (m - 2))) := by
      have hm2 : 2 ≤ 32 * n := by omega
      have hsub_eq : (m - 2) * n + 2 * n = 32 * n ^ 2 := by
        rw [hm_eq]; zify [hm2]; ring
      have hstep : 4 * (2 * n) * (m - 2) ≤ 4 * (5 * t) * (m - 2) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 ht_ge)
      have hlhs_val : 5 * ((m - 2) * n + 3 * K) + 10 * n = 220 * n ^ 2 := by
        rw [hK_eq]; linarith
      have hrhs_val : 4 * (2 * n) * (m - 2) + 16 * n = 256 * n ^ 2 := by
        have : 8 * n * (m - 2) = 8 * ((m - 2) * n) := by ring
        linarith
      have hre : 5 * (4 * (t * (m - 2))) = 4 * (5 * t) * (m - 2) := by ring
      nlinarith
    exact Nat.lt_of_mul_lt_mul_left h5lhs
  have hD_le : D₀ ≤ t * (m - 2) := by
    have hdiv_le : 4 * d ≤ M + 1 := Nat.mul_div_le (M + 1) 4
    have hMK : M + K = (m - 2) * n := Nat.sub_add_cancel hK_lt.le
    have hD_mul : 4 * D₀ ≤ (m - 2) * n + 3 * K + 1 := by
      have hD0_eq : D₀ = d + K := by omega
      calc 4 * D₀ = 4 * d + 3 * K + K := by rw [hD0_eq]; ring
        _ ≤ (M + 1) + 3 * K + K := by omega
        _ = (M + K) + 3 * K + 1 := by ring
        _ = (m - 2) * n + 3 * K + 1 := by rw [hMK]
    exact Nat.le_of_mul_le_mul_left (le_trans hD_mul h_ineq) (by norm_num)
  have hP_zero : P = 0 := by
    by_contra hP0
    have hm3 : 3 ≤ m := by rw [hm_eq]; omega
    let φ : Fin n × Fin (m - 2) → BinaryField (yzFieldDeg n) :=
      fun p => (yzPrimitive n) ^ ((p.1 : ℕ) * m + (p.2 : ℕ))
    have hφ : Function.Injective φ := by
      have hraw := injective_block_shift_eval' (d := 3) (by norm_num) hm3
        (injective_yzPrimitive_pow n)
      intro p₁ p₂ hp
      have heq := hraw (a₁ := (p₁.1, Fin.cast (by omega) p₁.2))
        (a₂ := (p₂.1, Fin.cast (by omega) p₂.2)) (by simpa [φ] using hp)
      exact Prod.ext (congrArg (fun q : Fin n × Fin (m - 3 + 1) => q.1) heq)
        (Fin.ext (by simpa using congrArg (fun q : Fin n × Fin (m - 3 + 1) => q.2.val) heq))
    have hsub : (I_agree ×ˢ (Finset.univ : Finset (Fin (m - 2)))).image φ ⊆ P.roots.toFinset := by
      intro a ha
      obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp ha
      rw [Finset.mem_product] at hij
      have hi_agree : frsEncode (yzPrimitive n) m n f.1 i = g i := (Finset.mem_filter.mp hij.1).2
      have heval : P.eval (φ (i, j)) = 0 := by
        dsimp [P, φ]
        rw [frsListEvalMap_apply, Polynomial.eval_add, Polynomial.eval_finsetSum]
        have hterm :
            (∑ r : Fin 3, ((A r).1 *
              f.1.comp (Polynomial.C ((yzPrimitive n) ^ (r : ℕ)) * Polynomial.X)).eval
                ((yzPrimitive n) ^ ((i : ℕ) * m + (j : ℕ)))) =
            ∑ r : Fin 3, (A r).1.eval ((yzPrimitive n) ^ ((i : ℕ) * m + (j : ℕ))) *
              g i ⟨(j : ℕ) + (r : ℕ), by have := j.isLt; omega⟩ := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          congr 1
          have hg_eq : g i ⟨(j : ℕ) + (r : ℕ), by have := j.isLt; omega⟩ =
              frsEncode (yzPrimitive n) m n f.1 i ⟨(j : ℕ) + (r : ℕ), by have := j.isLt; omega⟩ :=
            congrFun hi_agree.symm _
          rw [hg_eq, frsEncode_apply, ← pow_add]
          congr 1
          ring
        rw [hterm]
        exact hΦ i j
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP0).mpr heval)
    have hcard_le : t * (m - 2) ≤ P.natDegree := by
      calc t * (m - 2)
          = I_agree.card * (Finset.univ : Finset (Fin (m - 2))).card := by
            rw [Finset.card_univ, Fintype.card_fin]
        _ = (I_agree ×ˢ (Finset.univ : Finset (Fin (m - 2)))).card :=
            (Finset.card_product _ _).symm
        _ = ((I_agree ×ˢ (Finset.univ : Finset (Fin (m - 2)))).image φ).card :=
            (Finset.card_image_of_injective _ hφ).symm
        _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
    omega
  exact (CharTwo.add_eq_zero.mp hP_zero).symm

/-- Guruswami's kernel dimension bound for `k = 3`: whenever some `A r ≠ 0`, the kernel of
`frsListEvalMap (yzPrimitive n) (yzDualDim n) 3 A` has dimension at most `2`. -/
theorem finrank_ker_frsListEvalMap_le_two {n : ℕ}
    (A : Fin 3 → Polynomial (BinaryField (yzFieldDeg n))) (hA_ne : ∃ r : Fin 3, A r ≠ 0) :
    Module.finrank (BinaryField (yzFieldDeg n))
      (LinearMap.ker (frsListEvalMap (yzPrimitive n) (yzDualDim n) 3 A)) ≤ 2 := by
  classical
  let F := BinaryField (yzFieldDeg n)
  let γ := yzPrimitive n
  let K := yzDualDim n
  let m := yzFolding n
  have hK : K ≤ m * n := by
    change yzDualDim n ≤ yzFolding n * n
    rw [yzDualDim_eq, yzFolding_eq]
    have : 32 * n * n = 32 * n ^ 2 := by ring
    omega
  have hinj : Function.Injective fun t : Fin (m * n) => γ ^ (t : ℕ) := injective_yzPrimitive_pow n
  let R_nz : Finset (Fin 3) := Finset.univ.filter fun r : Fin 3 => A r ≠ 0
  have hR_nz : R_nz.Nonempty := by
    obtain ⟨r, hr⟩ := hA_ne
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
  let s : ℕ := R_nz.inf' hR_nz fun r => (A r).natTrailingDegree
  obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := Finset.exists_mem_eq_inf' hR_nz fun r => (A r).natTrailingDegree
  have hr₀_ne : A r₀ ≠ 0 := (Finset.mem_filter.mp hr₀_mem).2
  have hdvd : ∀ r : Fin 3, Polynomial.X ^ s ∣ A r := by
    intro r
    by_cases hr0 : A r = 0
    · simp [hr0]
    · have hs_le : s ≤ (A r).natTrailingDegree :=
        Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr0⟩)
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le hd hs_le)
  let A_tilde : Fin 3 → F[X] := fun r => Classical.choose (hdvd r)
  have hA_eq : ∀ r : Fin 3, A r = Polynomial.X ^ s * A_tilde r :=
    fun r => Classical.choose_spec (hdvd r)
  have hAtilde_r₀ : (A_tilde r₀).coeff 0 ≠ 0 := by
    have hcoeff_eq : (A_tilde r₀).coeff 0 = (A r₀).coeff (A r₀).natTrailingDegree := by
      have h1 : (A_tilde r₀).coeff 0 = (A_tilde r₀ * Polynomial.X ^ s).coeff (0 + s) :=
        (Polynomial.coeff_mul_X_pow (A_tilde r₀) s 0).symm
      rw [h1, zero_add, mul_comm, ← hA_eq r₀]
      exact congrArg (A r₀).coeff hr₀_eq
    rw [hcoeff_eq]
    exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hr₀_ne
  let B : F[X] := ∑ r : Fin 3, Polynomial.C ((A_tilde r).coeff 0) * Polynomial.X ^ (r : ℕ)
  have hB0 : B ≠ 0 := by
    intro hB
    have hcoeff : B.coeff (r₀ : ℕ) = 0 := by rw [hB, Polynomial.coeff_zero]
    rw [Polynomial.finsetSum_coeff] at hcoeff
    have hsum :
        (∑ r : Fin 3, (Polynomial.C ((A_tilde r).coeff 0) * Polynomial.X ^ (r : ℕ)).coeff
          (r₀ : ℕ)) = (A_tilde r₀).coeff 0 := by
      have hterm : ∀ r : Fin 3,
          (Polynomial.C ((A_tilde r).coeff 0) * Polynomial.X ^ (r : ℕ)).coeff (r₀ : ℕ) =
            if r = r₀ then (A_tilde r).coeff 0 else 0 := by
        intro r
        rw [Polynomial.coeff_C_mul_X_pow]
        split_ifs with hval hrr₀ hrr₀
        · rfl
        · exact False.elim (hrr₀ (Fin.ext hval.symm))
        · subst hrr₀; exact False.elim (hval rfl)
        · rfl
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsum] at hcoeff
    exact hAtilde_r₀ hcoeff
  have hB_deg : B.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun r _ => ?_)
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  let S : Finset (Fin K) := Finset.univ.filter fun d : Fin K => B.eval (γ ^ (d : ℕ)) = 0
  have hS_card : S.card ≤ 2 := by
    let φ : Fin K → F := fun d => γ ^ (d : ℕ)
    have hφ : Function.Injective φ := fun d₁ d₂ hd =>
      Fin.ext (Fin.mk.inj (hinj (by simpa [φ] using hd :
        γ ^ ((Fin.castLE hK d₁ : Fin (m * n)) : ℕ) =
        γ ^ ((Fin.castLE hK d₂ : Fin (m * n)) : ℕ))))
    have hsub : S.image φ ⊆ B.roots.toFinset := by
      intro a ha
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
      exact Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hB0).mpr (Finset.mem_filter.mp hd).2)
    calc S.card
        = (S.image φ).card := (Finset.card_image_of_injective S hφ).symm
      _ ≤ B.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ Multiset.card B.roots := Multiset.toFinset_card_le _
      _ ≤ B.natDegree := Polynomial.card_roots' B
      _ ≤ 2 := hB_deg
  let Θ : LinearMap.ker (frsListEvalMap γ K 3 A) →ₗ[F] (S → F) :=
    { toFun := fun f d => f.1.1.coeff (d : ℕ)
      map_add' := fun f₁ f₂ => by ext d; simp
      map_smul' := fun c f => by ext d; simp }
  have hΘ_inj : Function.Injective Θ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    by_contra hf0
    have hf1 : f.1.1 ≠ 0 := Subtype.coe_injective.ne (Subtype.coe_injective.ne hf0)
    let d₀ : ℕ := f.1.1.natTrailingDegree
    have hd₀_lt : d₀ < K :=
      lt_of_le_of_lt (Polynomial.natTrailingDegree_le_natDegree _)
        ((Polynomial.natDegree_lt_iff_degree_lt hf1).mpr (Polynomial.mem_degreeLT.mp f.1.2))
    have hBeval : B.eval (γ ^ d₀) = 0 := by
      have hker : frsListEvalMap γ K 3 A f.1 = 0 := LinearMap.mem_ker.mp f.2
      rw [frsListEvalMap_apply] at hker
      have hsum_X :
          Polynomial.X ^ s * ∑ r : Fin 3,
            A_tilde r * f.1.1.comp (Polynomial.C (γ ^ (r : ℕ)) * Polynomial.X) = 0 := by
        rw [Finset.mul_sum]
        refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) hker
        rw [← mul_assoc, ← hA_eq r]
      have hsum_zero :
          (∑ r : Fin 3, A_tilde r * f.1.1.comp (Polynomial.C (γ ^ (r : ℕ)) * Polynomial.X)) = 0 :=
        (mul_eq_zero.mp hsum_X).resolve_left (pow_ne_zero s Polynomial.X_ne_zero)
      have hcoeff_d₀ :
          (∑ r : Fin 3,
            A_tilde r * f.1.1.comp (Polynomial.C (γ ^ (r : ℕ)) * Polynomial.X)).coeff d₀ = 0 := by
        rw [hsum_zero, Polynomial.coeff_zero]
      rw [Polynomial.finsetSum_coeff] at hcoeff_d₀
      have hterm_d₀ : ∀ r : Fin 3,
          (A_tilde r * f.1.1.comp (Polynomial.C (γ ^ (r : ℕ)) * Polynomial.X)).coeff d₀ =
            f.1.1.coeff d₀ * ((A_tilde r).coeff 0 * (γ ^ d₀) ^ (r : ℕ)) := by
        intro r
        let q := f.1.1.comp (Polynomial.C (γ ^ (r : ℕ)) * Polynomial.X)
        rw [Polynomial.coeff_mul]
        have hsingle :
            (∑ x ∈ Finset.antidiagonal d₀, (A_tilde r).coeff x.1 * q.coeff x.2) =
              (A_tilde r).coeff 0 * q.coeff d₀ := by
          refine Finset.sum_eq_single (0, d₀) ?_ ?_
          · rintro ⟨x₁, x₂⟩ hx hne
            rw [Finset.mem_antidiagonal] at hx
            have hx₂_lt : x₂ < d₀ := by
              by_contra hx₂_ge
              exact hne (Prod.ext (by omega) (by omega))
            have hq0 : q.coeff x₂ = 0 := by
              rw [coeff_comp_C_mul_X_dual, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hx₂_lt,
                zero_mul]
            rw [hq0, mul_zero]
          · intro hmem
            exact False.elim (hmem (Finset.mem_antidiagonal.mpr (zero_add d₀)))
        rw [hsingle, coeff_comp_C_mul_X_dual, ← pow_mul, ← pow_mul, mul_comm (r : ℕ) d₀]
        ring
      simp_rw [hterm_d₀, ← Finset.mul_sum] at hcoeff_d₀
      have hB_eq : B.eval (γ ^ d₀) = ∑ r : Fin 3, (A_tilde r).coeff 0 * (γ ^ d₀) ^ (r : ℕ) := by
        simp [B, Polynomial.eval_finsetSum]
      rw [← hB_eq] at hcoeff_d₀
      exact (mul_eq_zero.mp hcoeff_d₀).resolve_left
        (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hf1)
    have hd₀_mem : (⟨d₀, hd₀_lt⟩ : Fin K) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBeval⟩
    have hzero : f.1.1.coeff d₀ = 0 := congrFun hf ⟨⟨d₀, hd₀_lt⟩, hd₀_mem⟩
    exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hf1 hzero
  calc Module.finrank F (LinearMap.ker (frsListEvalMap γ K 3 A))
      ≤ Module.finrank F (S → F) := LinearMap.finrank_le_finrank_of_injective hΘ_inj
    _ = Fintype.card S := Module.finrank_fintype_fun_eq_card F
    _ = S.card := Fintype.card_coe S
    _ ≤ 2 := hS_card

/-! ### 3. Polynomial-time certificates -/

@[fun_prop]
theorem computableInPolyTime_bfPairAugMat :
    ComputableInPolyTime
      (fun p : List (List (List Bool)) × ℕ => bfPairAugMat p.1 p.2)
      (encPair encTable encUnary) encMatrix := by
  unfold bfPairAugMat
  fun_prop

@[fun_prop]
theorem computableInPolyTime_bfPairInvCols :
    ComputableInPolyTime bfPairInvCols encTable encMatrix := by
  unfold bfPairInvCols
  fun_prop

@[fun_prop]
theorem computableInPolyTime_bfPairInvApply :
    ComputableInPolyTime
      (fun p : List (List (List Bool)) × List Bool => bfPairInvApply p.1 p.2)
      (encPair encMatrix encBits) encBits := by
  unfold bfPairInvApply
  fun_prop

@[fun_prop]
theorem computableInPolyTime_frsD1 :
    ComputableInPolyTime frsD1 encUnary encUnary := by
  unfold frsD1
  fun_prop

@[fun_prop]
theorem computableInPolyTime_frsD0 :
    ComputableInPolyTime frsD0 encUnary encUnary := by
  unfold frsD0
  fun_prop

end Papers.arxiv_2510_03645
