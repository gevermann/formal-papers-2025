module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bravyi, David Gosset, Vojtech
   Havlicek, Louis Schatzki, "Classical and quantum algorithms for characters of the symmetric
   group", arXiv:2501.12579, https://arxiv.org/abs/2501.12579. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12579.MPO
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Combinatorics.Young.BetaNumbers
import TauCeti.Combinatorics.Young.Interlacing
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.HsymmPart
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Pieri
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

/-!
# Section 7: Classical MPS Algorithm for Kostka Numbers

This module formalizes Section 7 of Bravyi–Gosset–Havlicek–Schatzki (`arXiv:2501.12579`):

* **Unnumbered Lemma (`main.tex:1220`)**: `kostkaMPO L k` represents the non-commuting complete
  symmetric polynomial `ĥ_k` with bond dimension `2k + 1`.
* **Crichigno–Prakash Kostka identity (`main.tex:1127`)**:
  `K_{λ, μ} = ⟨x_{λ+τ} | ĥ_μ | 1^n 0^n⟩`.
* Exact lossless Kostka MPS `kostkaMPS μ` of bond dimension `∏ (2 μ_j + 1)` (`Eq. 1239`) and
  nearest-integer recovery (`Eq. 1245`).
-/

public section

namespace Papers.arxiv_2501_12579

open scoped BigOperators ComplexConjugate
open Finset Matrix

/-! ### Part 3: Section 7 Lemma — Bond-dimension `(2k + 1)` MPO for `ĥ_k` (`main.tex:1220`) -/

/-- Bulk tensor `T` of bond dimension `2k + 1` for the non-commuting complete symmetric
polynomial `ĥ_k` (`Fig. fig:mpo_hk`, `main.tex:1166-1211`). -/
def kostkaMPOTensor (k : ℕ) (a b : Fin (2 * k + 1)) : Matrix Bool Bool ℂ :=
  if a.val % 2 = 0 ∧ b.val = a.val then 1
  else if a.val % 2 = 0 ∧ b.val = a.val + 1 then lowerOp
  else if a.val % 2 = 1 ∧ b.val = a.val + 1 then raiseOp
  else if a.val % 2 = 1 ∧ b.val = a.val + 2 then projZero
  else 0

/-- The translation-invariant Matrix Product Operator of bond dimension `2k + 1` representing
the non-commuting complete symmetric polynomial `ĥ_k` on `L` qubits (`main.tex:1220`). -/
def kostkaMPO (L k : ℕ) : MPO L (2 * k + 1) :=
  MPO.ofUniform L (2 * k + 1) (kostkaMPOTensor k)
    (fun a => if a.val = 0 then 1 else 0)
    (fun b => if b.val = 2 * k then 1 else 0)

/-- Single-site matrix at site `t` arising from contracting the strictly decreasing product
`∏_{i ∈ A} x̂_i`: `I` if neither `t` nor `t - 1` is in `A`, `lowerOp` if only `t ∈ A`,
`raiseOp` if only `t - 1 ∈ A`, and `projZero = lowerOp * raiseOp` if both are in `A`. -/
private def hopSiteMatrix (A : Finset ℕ) (t : ℕ) : Matrix Bool Bool ℂ :=
  if t ∈ A then
    if 0 < t ∧ t - 1 ∈ A then projZero else lowerOp
  else
    if 0 < t ∧ t - 1 ∈ A then raiseOp else 1

private theorem singleSiteOp_mul_prodSiteOps {L : ℕ} (j : Fin L) (N : Matrix Bool Bool ℂ)
    (f : Fin L → Matrix Bool Bool ℂ) (y x : Fin L → Bool) :
    (singleSiteOp j N * Matrix.of fun (u v : Fin L → Bool) => ∏ t : Fin L, f t (u t) (v t)) y x =
      ∏ t : Fin L, Function.update f j (N * f j) t (y t) (x t) := by
  rw [Matrix.mul_apply]
  have hsub :
      (Finset.univ : Finset (Fin L → Bool)) ⊇
        {Function.update y j false, Function.update y j true} := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · have hne : Function.update y j false ≠ Function.update y j true := fun h => by
      have := congrFun h j; simp at this
    rw [Finset.sum_pair hne, singleSiteOp_entry, singleSiteOp_entry,
      Matrix.of_apply, Matrix.of_apply]
    have hf1 : ∀ i, i ≠ j → y i = Function.update y j false i := fun i hi =>
      (Function.update_of_ne hi _ _).symm
    have ht1 : ∀ i, i ≠ j → y i = Function.update y j true i := fun i hi =>
      (Function.update_of_ne hi _ _).symm
    rw [ite_eq_left hf1, ite_eq_left ht1, Function.update_self, Function.update_self]
    have hsplit (b : Bool) :
        ∏ t : Fin L, f t (Function.update y j b t) (x t) =
          f j b (x j) * ∏ t ∈ Finset.univ.erase j, f t (y t) (x t) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun t ht => ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp ht).1]
    rw [hsplit false, hsplit true, ← mul_assoc, ← mul_assoc, ← add_mul]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    · rw [Matrix.mul_apply, Fintype.sum_bool, add_comm]
    · refine Finset.prod_congr rfl fun t ht => ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp ht).1]
  · intro z _ hz
    rw [singleSiteOp_entry]
    by_cases hoff : ∀ i, i ≠ j → y i = z i
    · exfalso
      apply hz
      simp only [mem_insert, mem_singleton]
      cases hzj : z j
      · left; funext i; by_cases hij : i = j
        · subst hij; simp [hzj]
        · rw [Function.update_of_ne hij, hoff i hij]
      · right; funext i; by_cases hij : i = j
        · subst hij; simp [hzj]
        · rw [Function.update_of_ne hij, hoff i hij]
    · rw [ite_eq_right hoff, zero_mul]

private theorem finHopOp_eq_singleSite {L : ℕ} (i : Fin (L - 1)) :
    finHopOp (L := L) i =
      singleSiteOp ⟨i.val, by omega⟩ lowerOp * singleSiteOp ⟨i.val + 1, by omega⟩ raiseOp := by
  rw [finHopOp_eq_mul, finCre_mul_finAnn_eq_pauli_string (Fin.mk_lt_mk.mpr (by omega))]
  have hempty :
      ((List.finRange L).filter fun j : Fin L =>
        (⟨i.val, by omega⟩ : Fin L) < j ∧ j < ⟨i.val + 1, by omega⟩) = [] := by
    rw [List.filter_eq_nil_iff]
    intro j _
    simp only [Fin.lt_def, decide_eq_true_eq]
    omega
  rw [hempty, List.map_nil, List.prod_nil, mul_one]

/-- Exact product factorization of `∏_{i ∈ A} x̂_i` in decreasing order into single-site
matrices `hopSiteMatrix (A.image Fin.val) t`. -/
private theorem hopProd_eq_prod_hopSiteMatrix {L : ℕ} (A : Finset (Fin (L - 1))) :
    ((A.sort (· ≥ ·)).map (finHopOp (L := L))).prod =
      Matrix.of fun y x => ∏ t : Fin L, hopSiteMatrix (A.image Fin.val) t.val (y t) (x t) := by
  induction hcard : A.card generalizing A with
  | zero =>
    have hA : A = ∅ := Finset.card_eq_zero.mp hcard
    subst hA
    ext y x
    simp only [Finset.sort_empty, List.map_nil, List.prod_nil, Finset.image_empty,
      Matrix.one_apply, Matrix.of_apply]
    have hhop (t : Fin L) : hopSiteMatrix ∅ t.val = 1 := by simp [hopSiteMatrix]
    simp_rw [hhop, Matrix.one_apply]
    by_cases h : y = x
    · subst h; simp
    · rw [ite_eq_right h]
      have hex : ∃ t : Fin L, y t ≠ x t := by
        by_contra hall
        push Not at hall
        exact h (funext hall)
      rcases hex with ⟨t₀, ht₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ t₀) (ite_eq_right ht₀)).symm
  | succ k ih =>
    have hne : A.Nonempty := Finset.card_pos.mp (by omega)
    let m : Fin (L - 1) := A.max' hne
    have hmA : m ∈ A := Finset.max'_mem A hne
    let A' : Finset (Fin (L - 1)) := A.erase m
    have hcard' : A'.card = k := by
      rw [Finset.card_erase_of_mem hmA, hcard]; omega
    have hsort : A.sort (· ≥ ·) = m :: A'.sort (· ≥ ·) := by
      have hmax : ∀ x ∈ A', m ≥ x := fun x hx =>
        Finset.le_max' A x (Finset.mem_of_mem_erase hx)
      have hins : A = insert m A' := (Finset.insert_erase hmA).symm
      conv_lhs => rw [hins]
      exact Finset.sort_insert (r := (· ≥ ·)) hmax (Finset.notMem_erase m A)
    rw [hsort, List.map_cons, List.prod_cons, ih A' hcard', finHopOp_eq_singleSite,
      Matrix.mul_assoc]
    ext y x
    have hstep1 :
        (singleSiteOp ⟨m.val + 1, by omega⟩ raiseOp *
          Matrix.of fun u v => ∏ t : Fin L, hopSiteMatrix (A'.image Fin.val) t.val (u t) (v t)) =
        Matrix.of fun u v =>
          ∏ t : Fin L,
            Function.update (fun t : Fin L => hopSiteMatrix (A'.image Fin.val) t.val)
              ⟨m.val + 1, by omega⟩
              (raiseOp * hopSiteMatrix (A'.image Fin.val) (m.val + 1)) t (u t) (v t) := by
      ext u v
      exact singleSiteOp_mul_prodSiteOps ⟨m.val + 1, by omega⟩ raiseOp _ u v
    rw [hstep1, singleSiteOp_mul_prodSiteOps, Matrix.of_apply]
    refine Finset.prod_congr rfl fun t _ => ?_
    have hm_lt : ∀ x ∈ A'.image Fin.val, x < m.val := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      have hle : a ≤ m := Finset.le_max' A a (Finset.mem_of_mem_erase ha)
      have hne_a : a ≠ m := (Finset.mem_erase.mp ha).1
      exact Fin.lt_def.mp (lt_of_le_of_ne hle hne_a)
    have hA_img : A.image Fin.val = insert m.val (A'.image Fin.val) := by
      have hins : A = insert m A' := (Finset.insert_erase hmA).symm
      rw [hins, Finset.image_insert]
    have hmem_iff (u : ℕ) : u ∈ A.image Fin.val ↔ u = m.val ∨ u ∈ A'.image Fin.val := by
      rw [hA_img, Finset.mem_insert]
    have hnot_m : m.val ∉ A'.image Fin.val := fun h => lt_irrefl _ (hm_lt _ h)
    have hnot_msucc : m.val + 1 ∉ A'.image Fin.val := fun h => by have := hm_lt _ h; omega
    by_cases htm : t = ⟨m.val, by omega⟩
    · subst htm
      have hne1 : (⟨m.val, by omega⟩ : Fin L) ≠ ⟨m.val + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [Function.update_self, Function.update_of_ne hne1]
      have hm_in : m.val ∈ A.image Fin.val := (hmem_iff m.val).mpr (Or.inl rfl)
      have hpred : (0 < m.val ∧ m.val - 1 ∈ A.image Fin.val) ↔
          (0 < m.val ∧ m.val - 1 ∈ A'.image Fin.val) := by
        simp only [hmem_iff]
        exact ⟨fun ⟨h0, h⟩ => ⟨h0, h.elim (fun h1 => by omega) id⟩,
          fun ⟨h0, hm⟩ => ⟨h0, Or.inr hm⟩⟩
      have hmEq : lowerOp * hopSiteMatrix (A'.image Fin.val) m.val =
          hopSiteMatrix (A.image Fin.val) m.val := by
        rw [hopSiteMatrix, hopSiteMatrix, ite_eq_right hnot_m, ite_eq_left hm_in]
        by_cases hp : 0 < m.val ∧ m.val - 1 ∈ A'.image Fin.val
        · rw [ite_eq_left hp, ite_eq_left (hpred.mpr hp), lowerOp_mul_raiseOp]
        · rw [ite_eq_right hp, ite_eq_right (mt hpred.mp hp), mul_one]
      exact congrFun (congrFun hmEq _) _
    · rw [Function.update_of_ne htm]
      by_cases htm1 : t = ⟨m.val + 1, by omega⟩
      · subst htm1
        rw [Function.update_self]
        have hnot1 : m.val + 1 ∉ A.image Fin.val := by
          rw [hmem_iff]; push Not; exact ⟨by omega, hnot_msucc⟩
        have hnot2 : ¬(0 < m.val + 1 ∧ m.val + 1 - 1 ∈ A'.image Fin.val) := by
          simp [hnot_m]
        have hyes2 : 0 < m.val + 1 ∧ m.val + 1 - 1 ∈ A.image Fin.val := by
          simp [hmem_iff]
        have hmEq : raiseOp * hopSiteMatrix (A'.image Fin.val) (m.val + 1) =
            hopSiteMatrix (A.image Fin.val) (m.val + 1) := by
          rw [hopSiteMatrix, hopSiteMatrix, ite_eq_right hnot_msucc, ite_eq_right hnot2,
            ite_eq_right hnot1, ite_eq_left hyes2, mul_one]
        exact congrFun (congrFun hmEq _) _
      · rw [Function.update_of_ne htm1]
        have ht_ne : t.val ≠ m.val := fun h => htm (Fin.ext h)
        have ht_ne1 : t.val ≠ m.val + 1 := fun h => htm1 (Fin.ext h)
        have h1 : t.val ∈ A.image Fin.val ↔ t.val ∈ A'.image Fin.val := by
          simp [hmem_iff, ht_ne]
        have h2 : (0 < t.val ∧ t.val - 1 ∈ A.image Fin.val) ↔
            (0 < t.val ∧ t.val - 1 ∈ A'.image Fin.val) := by
          simp only [hmem_iff]
          constructor
          · rintro ⟨h0, heq | hmem⟩
            · omega
            · exact ⟨h0, hmem⟩
          · rintro ⟨h0, hmem⟩
            exact ⟨h0, Or.inr hmem⟩
        have hmEq : hopSiteMatrix (A'.image Fin.val) t.val =
            hopSiteMatrix (A.image Fin.val) t.val := by
          rw [hopSiteMatrix, hopSiteMatrix]
          simp only [h1, h2]
        exact congrFun (congrFun hmEq _) _

private theorem ncCompleteSymm_entry_eq_sum_range (L k : ℕ) (y x : Fin L → Bool) :
    ncCompleteSymm L k y x =
      ∑ A ∈ (Finset.range (L - 1)).powersetCard k,
        ∏ t : Fin L, hopSiteMatrix A t.val (y t) (x t) := by
  rw [ncCompleteSymm_eq_sum, Matrix.sum_apply]
  refine Finset.sum_bij (fun s _ => s.image Fin.val) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_powersetCard] at hs ⊢
    refine ⟨fun u hu => ?_, ?_⟩
    · rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
      exact Finset.mem_range.mpr i.isLt
    · rw [Finset.card_image_of_injective _ Fin.val_injective, hs.2]
  · intro s₁ _ s₂ _ hEq
    ext i
    have hiff : i.val ∈ s₁.image Fin.val ↔ i.val ∈ s₂.image Fin.val := by rw [hEq]
    simpa [Finset.mem_image, Fin.val_injective.eq_iff] using hiff
  · intro A hA
    rw [Finset.mem_powersetCard] at hA
    let s : Finset (Fin (L - 1)) := Finset.univ.filter fun i => i.val ∈ A
    have hs_img : s.image Fin.val = A := by
      ext u
      simp only [s, mem_image, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨i, hi, hEq⟩ => hEq ▸ hi,
        fun hu => ⟨⟨u, Finset.mem_range.mp (hA.1 hu)⟩, hu, rfl⟩⟩
    refine ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hs_img⟩
    rw [← Finset.card_image_of_injective s Fin.val_injective, hs_img, hA.2]
  · intro s _
    rw [hopProd_eq_prod_hopSiteMatrix, Matrix.of_apply]

/-- **Section 7 Lemma (`main.tex:1220-1229`)**: for every chain length `L` and degree `k`,
`kostkaMPO L k` is an MPO of bond dimension `2k + 1` whose contracted `2^L × 2^L` operator
equals the non-commuting complete symmetric polynomial `ĥ_k`. -/
theorem kostkaMPO_toMatrix_eq_ncCompleteSymm (L k : ℕ) :
    (kostkaMPO L k).toMatrix = ncCompleteSymm L k := by
  ext y x
  rw [mpo_toMatrix_eq_mpoPrefixProd_entry (by omega : 0 < 2 * k + 1) (kostkaMPO L k)
    (by simp [kostkaMPO]) (by simp [kostkaMPO])]
  have hinv :
      ∀ (s : ℕ) (hs : s ≤ L) (b : Fin (2 * k + 1)),
        mpoPrefixProd (kostkaMPO L k) y x s hs ⟨0, by omega⟩ b =
          if b.val % 2 = 0 then
            ∑ A ∈ (Finset.range (s - 1)).powersetCard (b.val / 2),
              ∏ t : Fin s, hopSiteMatrix A t.val (y ⟨t.val, by omega⟩) (x ⟨t.val, by omega⟩)
          else
            if 0 < s then
              ∑ A ∈ ((Finset.range s).powersetCard (b.val / 2 + 1)).filter (fun A => s - 1 ∈ A),
                ∏ t : Fin s, hopSiteMatrix A t.val (y ⟨t.val, by omega⟩) (x ⟨t.val, by omega⟩)
            else 0 := by
    intro s
    induction s with
    | zero =>
      intro hs b
      rw [mpoPrefixProd_zero, Matrix.one_apply]
      by_cases hev : b.val % 2 = 0
      · rw [ite_eq_left hev]
        by_cases hb0 : b.val = 0
        · have hbeq : (⟨0, by omega⟩ : Fin (2 * k + 1)) = b := Fin.ext hb0.symm
          simp [hb0, hbeq]
        · have hbne : (⟨0, by omega⟩ : Fin (2 * k + 1)) ≠ b := fun h =>
            hb0 (congrArg Fin.val h).symm
          have hdiv : b.val / 2 ≠ 0 := by omega
          rw [ite_eq_right hbne, Finset.powersetCard_eq_empty.mpr (by simp; omega),
            Finset.sum_empty]
      · have hbne : (⟨0, by omega⟩ : Fin (2 * k + 1)) ≠ b := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [ite_eq_right hbne, ite_eq_right hev, ite_eq_right (by omega : ¬(0 < 0))]
    | succ s ih =>
      intro hs b
      set sFin : Fin L := ⟨s, hs⟩
      rw [mpoPrefixProd_succ, Matrix.mul_apply]
      have hsite (a : Fin (2 * k + 1)) :
          (kostkaMPO L k).siteMatrix sFin (y sFin) (x sFin) a b =
            kostkaMPOTensor k a b (y sFin) (x sFin) := by
        rw [MPO.siteMatrix_entry, kostkaMPO, MPO.ofUniform_tensor]
      simp_rw [show (⟨s, hs⟩ : Fin L) = sFin from rfl, hsite]
      have hprod_split (A : Finset ℕ) :
          (∏ t : Fin (s + 1),
              hopSiteMatrix A t.val (y ⟨t.val, by omega⟩) (x ⟨t.val, by omega⟩)) =
            (∏ t : Fin s, hopSiteMatrix A t.val (y ⟨t.val, by omega⟩) (x ⟨t.val, by omega⟩)) *
              hopSiteMatrix A s (y sFin) (x sFin) := by
        rw [Fin.prod_univ_castSucc]
        rfl
      by_cases hev : b.val % 2 = 0
      · rw [ite_eq_left hev]
        by_cases hb0 : b.val = 0
        · have hsum :
              ∑ a : Fin (2 * k + 1),
                  mpoPrefixProd (kostkaMPO L k) y x s (Nat.le_of_succ_le hs) ⟨0, by omega⟩ a *
                    kostkaMPOTensor k a b (y sFin) (x sFin) =
                mpoPrefixProd (kostkaMPO L k) y x s (Nat.le_of_succ_le hs) ⟨0, by omega⟩ b *
                  (1 : Matrix Bool Bool ℂ) (y sFin) (x sFin) := by
            rw [Finset.sum_eq_single b]
            · simp [kostkaMPOTensor, hev]
            · intro a _ hne
              have ha1 : a.val ≠ b.val := fun h => hne (Fin.ext h)
              have hT : kostkaMPOTensor k a b = 0 := by
                unfold kostkaMPOTensor
                split_ifs <;> first | rfl | omega
              rw [hT, Matrix.zero_apply, mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsum, ih (Nat.le_of_succ_le hs) b, ite_eq_left hev]
          simp only [hb0, Nat.zero_div, Finset.powersetCard_zero, Finset.sum_singleton,
            Nat.add_sub_cancel]
          rw [hprod_split]
          have hhop0 : hopSiteMatrix ∅ s = 1 := by simp [hopSiteMatrix]
          rw [hhop0]
        · let a_odd : Fin (2 * k + 1) := ⟨b.val - 1, by omega⟩
          have hne_ao : b ≠ a_odd := fun h => by
            have := congrArg Fin.val h; dsimp [a_odd] at this; omega
          have hsum :
              ∑ a : Fin (2 * k + 1),
                  mpoPrefixProd (kostkaMPO L k) y x s (Nat.le_of_succ_le hs) ⟨0, by omega⟩ a *
                    kostkaMPOTensor k a b (y sFin) (x sFin) =
                mpoPrefixProd (kostkaMPO L k) y x s (Nat.le_of_succ_le hs) ⟨0, by omega⟩ b *
                  (1 : Matrix Bool Bool ℂ) (y sFin) (x sFin) +
                mpoPrefixProd (kostkaMPO L k) y x s (Nat.le_of_succ_le hs) ⟨0, by omega⟩ a_odd *
                  raiseOp (y sFin) (x sFin) := by
            rw [← Finset.sum_subset (s₁ := {b, a_odd}) (Finset.subset_univ _)]
            · rw [Finset.sum_pair hne_ao]
              congr 1
              · simp [kostkaMPOTensor, hev]
              · congr 1
                unfold kostkaMPOTensor
                dsimp only [a_odd]
                split_ifs <;> first | rfl | omega
            · intro a _ ha
              simp only [mem_insert, mem_singleton, not_or] at ha
              have ha1 : a.val ≠ b.val := fun h => ha.1 (Fin.ext h)
              have ha2 : a.val ≠ b.val - 1 := fun h => ha.2 (Fin.ext (by dsimp [a_odd]; exact h))
              have hT : kostkaMPOTensor k a b = 0 := by
                unfold kostkaMPOTensor
                split_ifs <;> first | rfl | omega
              rw [hT, Matrix.zero_apply, mul_zero]
          rw [hsum, ih (Nat.le_of_succ_le hs) b, ih (Nat.le_of_succ_le hs) a_odd,
            ite_eq_left hev, ite_eq_right (by dsimp [a_odd]; omega : a_odd.val % 2 ≠ 0)]
          simp only [Nat.add_sub_cancel]
          cases s with
          | zero =>
            simp only [lt_self_iff_false, ↓reduceIte, zero_mul, add_zero, Nat.zero_sub,
              Finset.range_zero]
            rw [Finset.powersetCard_eq_empty.mpr (by simp; omega), Finset.sum_empty,
              Finset.sum_empty, zero_mul]
          | succ s' =>
            simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
            have hdiv_eq : a_odd.val / 2 + 1 = b.val / 2 := by dsimp [a_odd]; omega
            rw [hdiv_eq, Finset.sum_mul, Finset.sum_mul]
            have hpart :
                (Finset.range (s' + 1)).powersetCard (b.val / 2) =
                  (Finset.range s').powersetCard (b.val / 2) ∪
                  ((Finset.range (s' + 1)).powersetCard (b.val / 2)).filter (fun A => s' ∈ A) := by
              ext A
              simp only [mem_union, mem_filter, mem_powersetCard, Finset.subset_iff,
                Finset.mem_range]
              constructor
              · rintro ⟨hsub, hcard⟩
                by_cases hmem : s' ∈ A
                · exact Or.inr ⟨⟨hsub, hcard⟩, hmem⟩
                · exact Or.inl ⟨fun u hu => by
                    have := hsub hu; have hne : u ≠ s' := fun h => hmem (h ▸ hu); omega, hcard⟩
              · rintro (⟨hsub, hcard⟩ | ⟨⟨hsub, hcard⟩, _⟩)
                · exact ⟨fun u hu => by have := hsub hu; omega, hcard⟩
                · exact ⟨hsub, hcard⟩
            have hdisj :
                Disjoint ((Finset.range s').powersetCard (b.val / 2))
                  (((Finset.range (s' + 1)).powersetCard (b.val / 2)).filter
                    (fun A => s' ∈ A)) := by
              rw [Finset.disjoint_left]
              intro A h1 h2
              have hsub := (Finset.mem_powersetCard.mp h1).1
              have hmem := (Finset.mem_filter.mp h2).2
              have := Finset.mem_range.mp (hsub hmem)
              omega
            conv_rhs => rw [hpart, Finset.sum_union hdisj]
            congr 1
            · refine Finset.sum_congr rfl fun A hA => ?_
              rw [hprod_split]
              have hsub := (Finset.mem_powersetCard.mp hA).1
              have hnot1 : s' + 1 ∉ A := fun h => by have := Finset.mem_range.mp (hsub h); omega
              have hnot2 : s' ∉ A := fun h => by have := Finset.mem_range.mp (hsub h); omega
              have hhop : hopSiteMatrix A (s' + 1) = 1 := by
                simp [hopSiteMatrix, hnot1, hnot2]
              rw [hhop]
            · refine Finset.sum_congr rfl fun A hA => ?_
              rw [hprod_split]
              have hsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).1
              have hmem := (Finset.mem_filter.mp hA).2
              have hnot1 : s' + 1 ∉ A := fun h => by have := Finset.mem_range.mp (hsub h); omega
              have hhop : hopSiteMatrix A (s' + 1) = raiseOp := by
                simp [hopSiteMatrix, hnot1, hmem]
              rw [hhop]
      · rw [ite_eq_right hev, ite_eq_left (Nat.succ_pos s), Nat.add_sub_cancel]
        let a_even : Fin (2 * k + 1) := ⟨b.val - 1, by omega⟩
        by_cases hb1 : b.val = 1
        · have hsum :
              ∑ a : Fin (2 * k + 1),
                  mpoPrefixProd (kostkaMPO L k) y x s (Nat.le_of_succ_le hs) ⟨0, by omega⟩ a *
                    kostkaMPOTensor k a b (y sFin) (x sFin) =
                mpoPrefixProd (kostkaMPO L k) y x s (Nat.le_of_succ_le hs) ⟨0, by omega⟩ a_even *
                  lowerOp (y sFin) (x sFin) := by
            rw [Finset.sum_eq_single a_even]
            · congr 1
              unfold kostkaMPOTensor
              dsimp only [a_even]
              split_ifs <;> first | rfl | omega
            · intro a _ hne
              have ha1 : a.val ≠ b.val - 1 := fun h => hne (Fin.ext (by dsimp [a_even]; exact h))
              have hT : kostkaMPOTensor k a b = 0 := by
                unfold kostkaMPOTensor
                split_ifs <;> first | rfl | omega
              rw [hT, Matrix.zero_apply, mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsum, ih (Nat.le_of_succ_le hs) a_even,
            ite_eq_left (by dsimp [a_even, hb1]; omega : a_even.val % 2 = 0)]
          simp only [a_even, hb1, Nat.sub_self, Nat.zero_div, Finset.powersetCard_zero,
            Finset.sum_singleton]
          have hfilt_sing :
              ((Finset.range (s + 1)).powersetCard (1 / 2 + 1)).filter (fun A => s ∈ A) =
                {{s}} := by
            ext A
            simp only [mem_filter, mem_powersetCard, Finset.subset_iff, Finset.mem_range,
              mem_singleton]
            constructor
            · rintro ⟨⟨_, hcard⟩, hsA⟩
              have h1 : A.card = 1 := by omega
              rcases Finset.card_eq_one.mp h1 with ⟨u, rfl⟩
              have : u = s := (Finset.mem_singleton.mp hsA).symm
              subst this; rfl
            · rintro rfl
              exact ⟨⟨fun u hu => by rw [Finset.mem_singleton.mp hu]; omega, by simp⟩,
                Finset.mem_singleton_self s⟩
          rw [hfilt_sing, Finset.sum_singleton, hprod_split]
          have hhop_s : hopSiteMatrix {s} s = lowerOp := by
            simp only [hopSiteMatrix, Finset.mem_singleton_self, ↓reduceIte, Finset.mem_singleton]
            rw [ite_eq_right (by omega : ¬(0 < s ∧ s - 1 = s))]
          rw [hhop_s]
          congr 1
          refine Finset.prod_congr rfl fun t _ => ?_
          have ht1 : t.val ∉ ({s} : Finset ℕ) := by simp; omega
          have ht2 : ¬(0 < t.val ∧ t.val - 1 ∈ ({s} : Finset ℕ)) := by simp; omega
          have he1 : hopSiteMatrix ∅ t.val = 1 := by simp [hopSiteMatrix]
          have he2 : hopSiteMatrix {s} t.val = 1 := by
            rw [hopSiteMatrix, ite_eq_right ht1, ite_eq_right ht2]
          rw [he1, he2]
        · let a_odd : Fin (2 * k + 1) := ⟨b.val - 2, by omega⟩
          have hne_eo : a_even ≠ a_odd := fun h => by
            have := congrArg Fin.val h; dsimp [a_even, a_odd] at this; omega
          have hsum :
              ∑ a : Fin (2 * k + 1),
                  mpoPrefixProd (kostkaMPO L k) y x s (Nat.le_of_succ_le hs) ⟨0, by omega⟩ a *
                    kostkaMPOTensor k a b (y sFin) (x sFin) =
                mpoPrefixProd (kostkaMPO L k) y x s (Nat.le_of_succ_le hs) ⟨0, by omega⟩ a_even *
                  lowerOp (y sFin) (x sFin) +
                mpoPrefixProd (kostkaMPO L k) y x s (Nat.le_of_succ_le hs) ⟨0, by omega⟩ a_odd *
                  projZero (y sFin) (x sFin) := by
            rw [← Finset.sum_subset (s₁ := {a_even, a_odd}) (Finset.subset_univ _)]
            · rw [Finset.sum_pair hne_eo]
              congr 1
              · congr 1
                unfold kostkaMPOTensor
                dsimp only [a_even]
                split_ifs <;> first | rfl | omega
              · congr 1
                unfold kostkaMPOTensor
                dsimp only [a_odd]
                split_ifs <;> first | rfl | omega
            · intro a _ ha
              simp only [mem_insert, mem_singleton, not_or] at ha
              have ha1 : a.val ≠ b.val - 1 := fun h => ha.1 (Fin.ext (by dsimp [a_even]; exact h))
              have ha2 : a.val ≠ b.val - 2 := fun h => ha.2 (Fin.ext (by dsimp [a_odd]; exact h))
              have hT : kostkaMPOTensor k a b = 0 := by
                unfold kostkaMPOTensor
                split_ifs <;> first | rfl | omega
              rw [hT, Matrix.zero_apply, mul_zero]
          rw [hsum, ih (Nat.le_of_succ_le hs) a_even, ih (Nat.le_of_succ_le hs) a_odd,
            ite_eq_left (by dsimp [a_even]; omega : a_even.val % 2 = 0),
            ite_eq_right (by dsimp [a_odd]; omega : a_odd.val % 2 ≠ 0)]
          cases s with
          | zero =>
            simp only [lt_self_iff_false, ↓reduceIte, zero_mul, add_zero, Nat.zero_sub,
              Finset.range_zero]
            have hdiv1 : a_even.val / 2 ≠ 0 := by dsimp [a_even]; omega
            have hfilt_empty :
                ((Finset.range 1).powersetCard (b.val / 2 + 1)).filter (fun A => 0 ∈ A) = ∅ := by
              ext A
              simp only [mem_filter, mem_powersetCard, notMem_empty, iff_false]
              rintro ⟨⟨hsub, hcard⟩, _⟩
              have hle := Finset.card_le_card hsub
              rw [Finset.card_range] at hle
              omega
            rw [Finset.powersetCard_eq_empty.mpr (by simp; omega), hfilt_empty,
              Finset.sum_empty, Finset.sum_empty, zero_mul]
          | succ s' =>
            simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
            have hdiv_e : a_even.val / 2 = b.val / 2 := by dsimp [a_even]; omega
            have hdiv_o : a_odd.val / 2 + 1 = b.val / 2 := by dsimp [a_odd]; omega
            rw [hdiv_e, hdiv_o, Finset.sum_mul, Finset.sum_mul]
            have hpart :
                ((Finset.range (s' + 2)).powersetCard (b.val / 2 + 1)).filter
                    (fun A => s' + 1 ∈ A) =
                  (((Finset.range s').powersetCard (b.val / 2)).image (insert (s' + 1))) ∪
                  ((((Finset.range (s' + 1)).powersetCard (b.val / 2)).filter
                    (fun A => s' ∈ A)).image (insert (s' + 1))) := by
              ext A
              simp only [mem_filter, mem_powersetCard, mem_union, mem_image,
                Finset.subset_iff, Finset.mem_range]
              constructor
              · rintro ⟨⟨hsub, hcard⟩, hmem⟩
                let B := A.erase (s' + 1)
                have hBA : insert (s' + 1) B = A := Finset.insert_erase hmem
                have hBcard : B.card = b.val / 2 := by
                  rw [Finset.card_erase_of_mem hmem, hcard]; omega
                have hBsub : ∀ u ∈ B, u < s' + 1 := fun u hu => by
                  have h1 := hsub (Finset.mem_of_mem_erase hu)
                  have h2 := (Finset.mem_erase.mp hu).1
                  omega
                by_cases hs' : s' ∈ B
                · exact Or.inr ⟨B, ⟨⟨hBsub, hBcard⟩, hs'⟩, hBA⟩
                · exact Or.inl ⟨B, ⟨fun u hu => by
                    have := hBsub u hu; have hne : u ≠ s' := fun h => hs' (h ▸ hu); omega, hBcard⟩,
                    hBA⟩
              · rintro (⟨B, ⟨hsub, hcard⟩, rfl⟩ | ⟨B, ⟨⟨hsub, hcard⟩, _⟩, rfl⟩)
                · have hnot : s' + 1 ∉ B := fun h => by have := hsub h; omega
                  refine ⟨⟨fun u hu => ?_, by rw [Finset.card_insert_of_notMem hnot, hcard]⟩,
                    Finset.mem_insert_self _ _⟩
                  rcases Finset.mem_insert.mp hu with rfl | hu'
                  · omega
                  · have := hsub hu'; omega
                · have hnot : s' + 1 ∉ B := fun h => by have := hsub h; omega
                  refine ⟨⟨fun u hu => ?_, by rw [Finset.card_insert_of_notMem hnot, hcard]⟩,
                    Finset.mem_insert_self _ _⟩
                  rcases Finset.mem_insert.mp hu with rfl | hu'
                  · omega
                  · have := hsub hu'; omega
            have hdisj :
                Disjoint (((Finset.range s').powersetCard (b.val / 2)).image (insert (s' + 1)))
                  ((((Finset.range (s' + 1)).powersetCard (b.val / 2)).filter
                    (fun A => s' ∈ A)).image (insert (s' + 1))) := by
              rw [Finset.disjoint_left]
              intro A h1 h2
              rcases Finset.mem_image.mp h1 with ⟨B₁, hB1, rfl⟩
              rcases Finset.mem_image.mp h2 with ⟨B₂, hB2, hEq⟩
              have hs'2 : s' ∈ insert (s' + 1) B₂ :=
                Finset.mem_insert_of_mem (Finset.mem_filter.mp hB2).2
              rw [hEq] at hs'2
              rcases Finset.mem_insert.mp hs'2 with h | h
              · omega
              · have := Finset.mem_range.mp ((Finset.mem_powersetCard.mp hB1).1 h); omega
            have hinj (S : Finset (Finset ℕ)) (hS : ∀ B ∈ S, s' + 1 ∉ B) :
                Set.InjOn (insert (s' + 1)) (S : Set (Finset ℕ)) := by
              intro B₁ h1 B₂ h2 hEq
              have h1' := hS B₁ h1
              have h2' := hS B₂ h2
              have := congrArg (fun C => C.erase (s' + 1)) hEq
              simpa [Finset.erase_insert h1', Finset.erase_insert h2'] using this
            rw [hpart, Finset.sum_union hdisj,
              Finset.sum_image (hinj _ fun B hB h => by
                have := Finset.mem_range.mp ((Finset.mem_powersetCard.mp hB).1 h); omega),
              Finset.sum_image (hinj _ fun B hB h => by
                have := Finset.mem_range.mp
                  ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).1 h); omega)]
            congr 1
            · refine Finset.sum_congr rfl fun B hB => ?_
              rw [hprod_split]
              have hsub := (Finset.mem_powersetCard.mp hB).1
              have hnot_s' : s' ∉ B := fun h => by have := Finset.mem_range.mp (hsub h); omega
              have hhop : hopSiteMatrix (insert (s' + 1) B) (s' + 1) = lowerOp := by
                simp only [hopSiteMatrix, Finset.mem_insert_self, ↓reduceIte, Nat.add_sub_cancel,
                  Finset.mem_insert]
                rw [ite_eq_right (fun ⟨_, h⟩ => h.elim (fun h1 => by omega) hnot_s')]
              rw [hhop]
              congr 1
              refine Finset.prod_congr rfl fun t _ => ?_
              have h1 : t.val ∈ insert (s' + 1) B ↔ t.val ∈ B := by
                simp only [Finset.mem_insert, or_iff_right_iff_imp]; intro h; omega
              have h2 : (0 < t.val ∧ t.val - 1 ∈ insert (s' + 1) B) ↔
                  (0 < t.val ∧ t.val - 1 ∈ B) := by
                simp only [Finset.mem_insert]
                exact ⟨fun ⟨h0, h⟩ => ⟨h0, h.elim (fun h1 => by omega) id⟩,
                  fun ⟨h0, hm⟩ => ⟨h0, Or.inr hm⟩⟩
              simp only [hopSiteMatrix, h1, h2]
            · refine Finset.sum_congr rfl fun B hB => ?_
              rw [hprod_split]
              have hs' : s' ∈ B := (Finset.mem_filter.mp hB).2
              have hhop : hopSiteMatrix (insert (s' + 1) B) (s' + 1) = projZero := by
                simp [hopSiteMatrix, hs']
              rw [hhop]
              congr 1
              refine Finset.prod_congr rfl fun t _ => ?_
              have h1 : t.val ∈ insert (s' + 1) B ↔ t.val ∈ B := by
                simp only [Finset.mem_insert, or_iff_right_iff_imp]; intro h; omega
              have h2 : (0 < t.val ∧ t.val - 1 ∈ insert (s' + 1) B) ↔
                  (0 < t.val ∧ t.val - 1 ∈ B) := by
                simp only [Finset.mem_insert]
                exact ⟨fun ⟨h0, h⟩ => ⟨h0, h.elim (fun h1 => by omega) id⟩,
                  fun ⟨h0, hm⟩ => ⟨h0, Or.inr hm⟩⟩
              simp only [hopSiteMatrix, h1, h2]
  rw [hinv L le_rfl ⟨2 * k + 1 - 1, by omega⟩, ncCompleteSymm_entry_eq_sum_range]
  simp only [Nat.add_sub_cancel, Nat.mul_mod_right, ↓reduceIte, show 2 * k / 2 = k by omega]

/-! ### Part 4: Crichigno–Prakash Kostka identity, exact Kostka MPS, and rounding -/

private theorem rowLen_le_card (ν : YoungDiagram) (r : ℕ) : ν.rowLen r ≤ ν.card := by
  have hsub : (Finset.range (ν.rowLen r)).image (fun c => (r, c)) ⊆ ν.cells := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨c, hc, rfl⟩
    exact (YoungDiagram.mem_cells (r, c)).mpr
      (YoungDiagram.mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hc))
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
    Finset.card_range] at hle
  exact hle

/-- `2n`-qubit computational basis bit string encoding a Young diagram `ν` with `colLen 0 ≤ n`
and `ν.card ≤ n` via its `n` beta numbers `{ν_j + n - 1 - j}`. -/
private def diagBitString (n : ℕ) (ν : YoungDiagram) : Fin (2 * n) → Bool :=
  fun i => decide (∃ j : Fin n, ν.betaNumber n j.val = i.val)

private theorem diagBitString_ofPartition {n : ℕ} (lam : n.Partition) :
    diagBitString n (YoungDiagram.ofPartition lam) = betaBitString lam := by
  funext i
  rw [Bool.eq_iff_iff]
  simp only [diagBitString, betaBitString_eq_true_iff, betaSupport_eq_image,
    decide_eq_true_eq, mem_image, mem_univ, true_and]
  exact ⟨fun ⟨j, hj⟩ => ⟨j, by exact_mod_cast hj⟩,
    fun ⟨j, hj⟩ => ⟨j, Nat.cast_injective hj⟩⟩

private theorem diagBitString_bot (n : ℕ) :
    diagBitString n ⊥ = initBitString n := by
  funext i
  rw [Bool.eq_iff_iff]
  simp only [diagBitString, decide_eq_true_eq, initBitString_eq_true_iff]
  have hbot : ∀ r, (⊥ : YoungDiagram).rowLen r = 0 := fun r =>
    Nat.eq_zero_of_not_pos fun h =>
      YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_rowLen.mpr h)
  constructor
  · rintro ⟨j, hj⟩
    rw [YoungDiagram.betaNumber_def, hbot] at hj
    omega
  · intro hi
    refine ⟨⟨n - 1 - i.val, by omega⟩, ?_⟩
    rw [YoungDiagram.betaNumber_def, hbot]
    dsimp
    omega

private theorem bitStringSupport_diagBitString {n : ℕ} {ν : YoungDiagram}
    (hcard : ν.card ≤ n) :
    bitStringSupport (diagBitString n ν) =
      (Finset.univ : Finset (Fin n)).image fun j => (ν.betaNumber n j.val : ℤ) := by
  ext z
  simp only [mem_bitStringSupport_iff, diagBitString, decide_eq_true_eq, mem_image,
    mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl, j, hj⟩
    exact ⟨j, by exact_mod_cast hj⟩
  · rintro ⟨j, rfl⟩
    have hrow := rowLen_le_card ν j.val
    have hlt : ν.betaNumber n j.val < 2 * n := by
      rw [YoungDiagram.betaNumber_def]; omega
    exact ⟨⟨ν.betaNumber n j.val, hlt⟩, rfl, j, rfl⟩

private theorem diagBitString_eq_iff {n m : ℕ} (hm : m ≤ n) {ν₁ ν₂ : m.Partition}
    (hcol1 : (YoungDiagram.ofPartition ν₁).colLen 0 ≤ n)
    (hcol2 : (YoungDiagram.ofPartition ν₂).colLen 0 ≤ n)
    (hEq : diagBitString n (YoungDiagram.ofPartition ν₁) =
      diagBitString n (YoungDiagram.ofPartition ν₂)) : ν₁ = ν₂ := by
  have hc1 : (YoungDiagram.ofPartition ν₁).card ≤ n := by
    simp [YoungDiagram.card_ofPartition]; omega
  have hc2 : (YoungDiagram.ofPartition ν₂).card ≤ n := by
    simp [YoungDiagram.card_ofPartition]; omega
  have hsupp := congrArg bitStringSupport hEq
  rw [bitStringSupport_diagBitString hc1, bitStringSupport_diagBitString hc2] at hsupp
  have hd1 := descEnum_eq_of_strictAnti
    (YoungDiagram.strictAnti_betaNumber (YoungDiagram.ofPartition ν₁) n)
  have hd2 := descEnum_eq_of_strictAnti
    (YoungDiagram.strictAnti_betaNumber (YoungDiagram.ofPartition ν₂) n)
  have hbeta : (fun j : Fin n => (YoungDiagram.ofPartition ν₁).betaNumber n j.val) =
      (fun j : Fin n => (YoungDiagram.ofPartition ν₂).betaNumber n j.val) := by
    rw [← hd1, ← hd2, hsupp]
  exact YoungDiagram.ofPartition_injective
    (YoungDiagram.eq_of_betaNumber_eq hcol1 hcol2 fun i hi => congrFun hbeta ⟨i, hi⟩)

/-- Single-step Pieri action of `ncCompleteSymm (2 * n) k` on `|x_ν⟩`:
`ĥ_k |x_ν⟩ = ∑_{μ : (ν.card + k).Partition, μ interlaced by ν, ℓ(μ) ≤ n} |x_μ⟩`. -/
private theorem ncCompleteSymm_mulVec_diagBitString {n k : ℕ} {ν : YoungDiagram}
    [DecidablePred fun μ : (ν.card + k).Partition =>
      (YoungDiagram.ofPartition μ).InterlacedBy ν ∧ (YoungDiagram.ofPartition μ).colLen 0 ≤ n]
    (hν : ν.colLen 0 ≤ n) (hcard : ν.card + k ≤ n) (y : Fin (2 * n) → Bool) :
    ncCompleteSymm (2 * n) k y (diagBitString n ν) =
      ∑ μ ∈ Finset.univ.filter (fun μ : (ν.card + k).Partition =>
          (YoungDiagram.ofPartition μ).InterlacedBy ν ∧
            (YoungDiagram.ofPartition μ).colLen 0 ≤ n),
        if y = diagBitString n (YoungDiagram.ofPartition μ) then (1 : ℂ) else 0 := by
  classical
  let x : Fin (2 * n) → Bool := diagBitString n ν
  let κ : Fin n → ℕ := fun j => ν.betaNumber n j.val
  have hκ : StrictAnti κ := YoungDiagram.strictAnti_betaNumber ν n
  have hκ_lt (j : Fin n) : κ j + k < 2 * n := by
    have hrow := rowLen_le_card ν j.val
    dsimp [κ]
    rw [YoungDiagram.betaNumber_def]
    omega
  have hx_iff (t : Fin (2 * n)) : x t = true ↔ ∃ j : Fin n, κ j = t.val := by
    simp [x, diagBitString, κ]
  rw [ncCompleteSymm_entry_eq_sum_range]
  -- Characterize when the product `∏ t, hopSiteMatrix A t (y t) (x t)` is nonzero (then = 1).
  have hfactor (A : Finset ℕ) (t : Fin (2 * n)) :
      hopSiteMatrix A t.val (y t) (x t) =
        if (t.val ∈ A ∧ ¬(0 < t.val ∧ t.val - 1 ∈ A) → y t = false ∧ x t = true) ∧
           (t.val ∈ A ∧ (0 < t.val ∧ t.val - 1 ∈ A) → y t = false ∧ x t = false) ∧
           (t.val ∉ A ∧ (0 < t.val ∧ t.val - 1 ∈ A) → y t = true ∧ x t = false) ∧
           (t.val ∉ A ∧ ¬(0 < t.val ∧ t.val - 1 ∈ A) → y t = x t) then 1 else 0 := by
    simp only [hopSiteMatrix]
    by_cases h1 : t.val ∈ A <;> by_cases h2 : 0 < t.val ∧ t.val - 1 ∈ A <;>
      simp [h1, h2, projZero_entry, lowerOp_entry, raiseOp_entry, Matrix.one_apply]
  have hprod_val (A : Finset ℕ) :
      (∏ t : Fin (2 * n), hopSiteMatrix A t.val (y t) (x t)) =
        if ∀ t : Fin (2 * n),
            (t.val ∈ A ∧ ¬(0 < t.val ∧ t.val - 1 ∈ A) → y t = false ∧ x t = true) ∧
            (t.val ∈ A ∧ (0 < t.val ∧ t.val - 1 ∈ A) → y t = false ∧ x t = false) ∧
            (t.val ∉ A ∧ (0 < t.val ∧ t.val - 1 ∈ A) → y t = true ∧ x t = false) ∧
            (t.val ∉ A ∧ ¬(0 < t.val ∧ t.val - 1 ∈ A) → y t = x t) then 1 else 0 := by
    simp_rw [hfactor]
    by_cases hall : ∀ t : Fin (2 * n),
        (t.val ∈ A ∧ ¬(0 < t.val ∧ t.val - 1 ∈ A) → y t = false ∧ x t = true) ∧
        (t.val ∈ A ∧ (0 < t.val ∧ t.val - 1 ∈ A) → y t = false ∧ x t = false) ∧
        (t.val ∉ A ∧ (0 < t.val ∧ t.val - 1 ∈ A) → y t = true ∧ x t = false) ∧
        (t.val ∉ A ∧ ¬(0 < t.val ∧ t.val - 1 ∈ A) → y t = x t)
    · rw [ite_eq_left hall]
      exact Finset.prod_eq_one fun t _ => ite_eq_left (hall t)
    · rw [ite_eq_right hall]
      obtain ⟨t₀, ht₀⟩ := Classical.not_forall.mp hall
      exact Finset.prod_eq_zero (Finset.mem_univ t₀) (ite_eq_right ht₀)
  rw [Finset.sum_congr rfl fun A _ => hprod_val A]
  -- Define the bijection `μ ↦ A_μ = ⋃_{j : Fin n} Ico (κ j) (μ.betaNumber n j)`.
  let toSet (μ : (ν.card + k).Partition) : Finset ℕ :=
    (Finset.univ : Finset (Fin n)).biUnion fun j =>
      Finset.Ico (κ j) ((YoungDiagram.ofPartition μ).betaNumber n j.val)
  let goodA : Finset (Finset ℕ) :=
    ((Finset.range (2 * n - 1)).powersetCard k).filter fun A =>
      ∀ t : Fin (2 * n),
        (t.val ∈ A ∧ ¬(0 < t.val ∧ t.val - 1 ∈ A) → y t = false ∧ x t = true) ∧
        (t.val ∈ A ∧ (0 < t.val ∧ t.val - 1 ∈ A) → y t = false ∧ x t = false) ∧
        (t.val ∉ A ∧ (0 < t.val ∧ t.val - 1 ∈ A) → y t = true ∧ x t = false) ∧
        (t.val ∉ A ∧ ¬(0 < t.val ∧ t.val - 1 ∈ A) → y t = x t)
  let goodMu : Finset ((ν.card + k).Partition) :=
    (Finset.univ.filter fun μ : (ν.card + k).Partition =>
      (YoungDiagram.ofPartition μ).InterlacedBy ν ∧
        (YoungDiagram.ofPartition μ).colLen 0 ≤ n).filter fun μ =>
      y = diagBitString n (YoungDiagram.ofPartition μ)
  have hlhs_card :
      (∑ A ∈ (Finset.range (2 * n - 1)).powersetCard k,
        if ∀ t : Fin (2 * n),
            (t.val ∈ A ∧ ¬(0 < t.val ∧ t.val - 1 ∈ A) → y t = false ∧ x t = true) ∧
            (t.val ∈ A ∧ (0 < t.val ∧ t.val - 1 ∈ A) → y t = false ∧ x t = false) ∧
            (t.val ∉ A ∧ (0 < t.val ∧ t.val - 1 ∈ A) → y t = true ∧ x t = false) ∧
            (t.val ∉ A ∧ ¬(0 < t.val ∧ t.val - 1 ∈ A) → y t = x t) then (1 : ℂ) else 0) =
      (goodA.card : ℂ) := by
    rw [← Finset.sum_filter]
    simp [goodA]
  have hrhs_card :
      (∑ μ ∈ Finset.univ.filter (fun μ : (ν.card + k).Partition =>
          (YoungDiagram.ofPartition μ).InterlacedBy ν ∧
            (YoungDiagram.ofPartition μ).colLen 0 ≤ n),
        if y = diagBitString n (YoungDiagram.ofPartition μ) then (1 : ℂ) else 0) =
      (goodMu.card : ℂ) := by
    rw [← Finset.sum_filter]
    simp [goodMu]
  rw [hlhs_card, hrhs_card]
  congr 1
  -- Show `goodMu.card = goodA.card` via `Finset.card_bij` with `toSet`.
  symm
  refine Finset.card_bij (fun μ _ => toSet μ) ?_ ?_ ?_
  · intro μ hμ
    simp only [goodMu, mem_filter, mem_univ, true_and] at hμ
    obtain ⟨⟨hinter, hcolμ⟩, hy_eq⟩ := hμ
    let κ' : Fin n → ℕ := fun j => (YoungDiagram.ofPartition μ).betaNumber n j.val
    have hκ' : StrictAnti κ' := YoungDiagram.strictAnti_betaNumber (YoungDiagram.ofPartition μ) n
    have hbeta_iff := (TauCeti.forall_betaNumber_le_iff_interlacedBy hcolμ hν).mpr hinter
    have hle_j (j : Fin n) : κ j ≤ κ' j := (hbeta_iff j j).mpr le_rfl
    have hlt_prev {i j : Fin n} (hij : i < j) : κ' j < κ i := by
      have hnot : ¬(κ i ≤ κ' j) := fun h => not_le_of_gt hij ((hbeta_iff j i).mp h)
      omega
    have hκ'_lt (j : Fin n) : κ' j < 2 * n := by
      have hrow := rowLen_le_card (YoungDiagram.ofPartition μ) j.val
      have hμcard : (YoungDiagram.ofPartition μ).card = ν.card + k := by
        simp [YoungDiagram.card_ofPartition]
      dsimp [κ']
      rw [YoungDiagram.betaNumber_def]
      omega
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n))
        (fun j => Finset.Ico (κ j) (κ' j)) := by
      intro i _ j _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro u hu1 hu2
      rw [Finset.mem_Ico] at hu1 hu2
      rcases lt_or_gt_of_ne hne with hij | hji
      · have := hlt_prev hij; omega
      · have := hlt_prev hji; omega
    have hcard_toSet : (toSet μ).card = k := by
      rw [Finset.card_biUnion
        (fun i _ j _ hne => hdisj (Finset.mem_univ i) (Finset.mem_univ j) hne)]
      simp only [Nat.card_Ico]
      have hsum1 := YoungDiagram.sum_betaNumber ν hν
      have hsum2 := YoungDiagram.sum_betaNumber (YoungDiagram.ofPartition μ) hcolμ
      have hμcard : (YoungDiagram.ofPartition μ).card = ν.card + k := by
        simp [YoungDiagram.card_ofPartition]
      have hadd : (∑ j : Fin n, (κ' j - κ j)) + ∑ j : Fin n, κ j = ∑ j : Fin n, κ' j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hle_j j)
      dsimp only [κ, κ'] at hadd ⊢
      rw [hsum1, hsum2, hμcard] at hadd
      omega
    have hsub_range : toSet μ ⊆ Finset.range (2 * n - 1) := by
      intro u hu
      rcases Finset.mem_biUnion.mp hu with ⟨j, _, huj⟩
      rw [Finset.mem_Ico] at huj
      exact Finset.mem_range.mpr (by have := hκ'_lt j; dsimp [κ'] at this; omega)
    simp only [goodA, mem_filter, mem_powersetCard]
    refine ⟨⟨hsub_range, hcard_toSet⟩, fun t => ?_⟩
    have hy_iff : y t = true ↔ ∃ j : Fin n, κ' j = t.val := by
      rw [hy_eq]; simp [diagBitString, κ']
    have hmem_toSet (u : ℕ) : u ∈ toSet μ ↔ ∃ j : Fin n, κ j ≤ u ∧ u < κ' j := by
      simp [toSet, κ']
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨htA, hnotprev⟩
      rcases (hmem_toSet t.val).mp htA with ⟨j, hj1, hj2⟩
      have hteq : t.val = κ j := by
        by_contra hne
        have hlt : κ j < t.val := lt_of_le_of_ne hj1 (Ne.symm hne)
        exact hnotprev ⟨by omega, (hmem_toSet (t.val - 1)).mpr ⟨j, by omega, by omega⟩⟩
      refine ⟨?_, (hx_iff t).mpr ⟨j, hteq.symm⟩⟩
      cases hy : y t
      · rfl
      · exfalso
        rcases hy_iff.mp hy with ⟨j', hj'⟩
        rcases lt_trichotomy j' j with hlt | rfl | hgt
        · have := hκ'.lt_iff_gt.mpr hlt; omega
        · omega
        · have := hlt_prev hgt; omega
    · rintro ⟨htA, h0, hprev⟩
      rcases (hmem_toSet t.val).mp htA with ⟨j, hj1, hj2⟩
      rcases (hmem_toSet (t.val - 1)).mp hprev with ⟨j', hj'1, hj'2⟩
      have hjeq : j' = j := by
        rcases lt_trichotomy j' j with hlt | heq | hgt
        · have := hlt_prev hlt; omega
        · exact heq
        · have := hlt_prev hgt; omega
      subst j'
      have hstrict : κ j < t.val := by omega
      refine ⟨?_, ?_⟩
      · cases hy : y t
        · rfl
        · exfalso
          rcases hy_iff.mp hy with ⟨i, hi⟩
          rcases lt_trichotomy i j with hlt | rfl | hgt
          · have := hκ' hlt; omega
          · omega
          · have := hlt_prev hgt; omega
      · cases hx' : x t
        · rfl
        · exfalso
          rcases (hx_iff t).mp hx' with ⟨i, hi⟩
          rcases lt_trichotomy i j with hlt | rfl | hgt
          · have := hlt_prev hlt; omega
          · omega
          · have := hκ hgt; omega
    · rintro ⟨htnotA, h0, hprev⟩
      rcases (hmem_toSet (t.val - 1)).mp hprev with ⟨j, hj1, hj2⟩
      have hteq : κ' j = t.val := by
        by_contra hne
        exact htnotA ((hmem_toSet t.val).mpr ⟨j, by omega, by omega⟩)
      refine ⟨hy_iff.mpr ⟨j, hteq⟩, ?_⟩
      cases hx' : x t
      · rfl
      · exfalso
        rcases (hx_iff t).mp hx' with ⟨i, hi⟩
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · have := hlt_prev hlt; omega
        · omega
        · have := hκ hgt; omega
    · rintro ⟨htnotA, hnotprev⟩
      have hiff : y t = true ↔ x t = true := by
        rw [hy_iff, hx_iff]
        constructor
        · rintro ⟨j, hj⟩
          have hκeq : κ j = κ' j := by
            by_contra hne
            have hlt : κ j < κ' j := lt_of_le_of_ne (hle_j j) hne
            exact hnotprev ⟨by omega, (hmem_toSet (t.val - 1)).mpr ⟨j, by omega, by omega⟩⟩
          exact ⟨j, hκeq.trans hj⟩
        · rintro ⟨j, hj⟩
          have hκeq : κ j = κ' j := by
            by_contra hne
            have hlt : κ j < κ' j := lt_of_le_of_ne (hle_j j) hne
            exact htnotA ((hmem_toSet t.val).mpr ⟨j, by omega, by omega⟩)
          exact ⟨j, hκeq.symm.trans hj⟩
      exact Bool.eq_iff_iff.mpr hiff
  · -- Injectivity of `toSet` on `goodMu` (already determined by `y = diagBitString n μ`!).
    intro μ₁ hμ₁ μ₂ hμ₂ _
    simp only [goodMu, mem_filter, mem_univ, true_and] at hμ₁ hμ₂
    exact diagBitString_eq_iff hcard hμ₁.1.2 hμ₂.1.2 (hμ₁.2.symm.trans hμ₂.2)
  · -- Surjectivity of `toSet` onto `goodA`.
    intro A hA
    simp only [goodA, mem_filter, mem_powersetCard] at hA
    obtain ⟨⟨hAsub, hAcard⟩, hcondA⟩ := hA
    have hA_lt (u : ℕ) (hu : u ∈ A) : u < 2 * n - 1 := Finset.mem_range.mp (hAsub hu)
    -- Condition (I): runs of `A` start at occupied sites of `x`, and successors of `A` are empty.
    have hstart (u : ℕ) (hu : u ∈ A) (hprev : ¬(0 < u ∧ u - 1 ∈ A)) :
        ∃ j : Fin n, κ j = u := by
      have hlt : u < 2 * n := by have := hA_lt u hu; omega
      exact (hx_iff ⟨u, hlt⟩).mp ((hcondA ⟨u, hlt⟩).1 ⟨hu, hprev⟩).2
    have hsucc_empty (u : ℕ) (hu : u ∈ A) : ∀ j : Fin n, κ j ≠ u + 1 := by
      have hlt : u + 1 < 2 * n := by have := hA_lt u hu; omega
      have hxfalse : x ⟨u + 1, hlt⟩ = false := by
        by_cases h1 : u + 1 ∈ A
        · exact ((hcondA ⟨u + 1, hlt⟩).2.1 ⟨h1, Nat.succ_pos u, by simpa using hu⟩).2
        · exact ((hcondA ⟨u + 1, hlt⟩).2.2.1 ⟨h1, Nat.succ_pos u, by simpa using hu⟩).2
      intro j hj
      have hxtrue := (hx_iff ⟨u + 1, hlt⟩).mpr ⟨j, hj⟩
      rw [hxfalse] at hxtrue
      cases hxtrue
    -- For each `j : Fin n`, let `κ' j` be the first `m ≥ κ j` not in `A`.
    have hex_out (j : Fin n) : ∃ m : ℕ, κ j ≤ m ∧ m ∉ A := by
      refine ⟨2 * n - 1, ?_, fun h => by have := hA_lt _ h; omega⟩
      have := hκ_lt j; omega
    let κ' : Fin n → ℕ := fun j => Nat.find (hex_out j)
    have hκ'_ge (j : Fin n) : κ j ≤ κ' j := (Nat.find_spec (hex_out j)).1
    have hκ'_notA (j : Fin n) : κ' j ∉ A := (Nat.find_spec (hex_out j)).2
    have hκ'_Ico (j : Fin n) {u : ℕ} (hu1 : κ j ≤ u) (hu2 : u < κ' j) : u ∈ A := by
      by_contra hnot
      exact Nat.find_min (hex_out j) hu2 ⟨hu1, hnot⟩
    have hκ'_lt_prev {i j : Fin n} (hij : i < j) : κ' j < κ i := by
      by_contra hge
      have hle : κ i ≤ κ' j := not_lt.mp hge
      have hlt : κ j < κ i := hκ hij
      have hpred_mem : κ i - 1 ∈ A := hκ'_Ico j (by omega) (by omega)
      exact hsucc_empty (κ i - 1) hpred_mem i (by omega)
    have hκ'_lt_2n (j : Fin n) : κ' j < 2 * n := by
      have hle : κ' j ≤ 2 * n - 1 :=
        Nat.find_min' (hex_out j) ⟨by have := hκ_lt j; omega, fun h => by have := hA_lt _ h; omega⟩
      have := hκ_lt j; omega
    have hκ'_anti : StrictAnti κ' := fun i j hij =>
      lt_of_lt_of_le (hκ'_lt_prev hij) (hκ'_ge i)
    -- Show `A = ⋃_j Ico (κ j) (κ' j)`.
    have hA_eq_union :
        A = (Finset.univ : Finset (Fin n)).biUnion fun j => Finset.Ico (κ j) (κ' j) := by
      ext u
      simp only [mem_biUnion, mem_univ, true_and, mem_Ico]
      constructor
      · intro hu
        -- Walk backward to the start of the contiguous run of `A` containing `u`.
        have hfind_start : ∀ v : ℕ, v ∈ A →
            ∃ a ≤ v, (¬(0 < a ∧ a - 1 ∈ A)) ∧ ∀ w, a ≤ w → w ≤ v → w ∈ A := by
          intro v
          induction v with
          | zero =>
            intro hv
            refine ⟨0, le_rfl, by omega, fun w h1 h2 => ?_⟩
            have hw : w = 0 := by omega
            subst hw; exact hv
          | succ v ihv =>
            intro hv
            by_cases hv' : v ∈ A
            · rcases ihv hv' with ⟨a, hav, ha_start, ha_all⟩
              refine ⟨a, by omega, ha_start, fun w hw1 hw2 => ?_⟩
              rcases lt_or_eq_of_le hw2 with hlt | rfl
              · exact ha_all w hw1 (Nat.lt_succ_iff.mp hlt)
              · exact hv
            · refine ⟨v + 1, le_rfl, by simp [hv'], fun w hw1 hw2 => ?_⟩
              have : w = v + 1 := by omega
              subst this; exact hv
        rcases hfind_start u hu with ⟨a, hau, ha_start, ha_all⟩
        rcases hstart a (ha_all a le_rfl hau) ha_start with ⟨j, rfl⟩
        refine ⟨j, hau, ?_⟩
        by_contra hge
        have hle : κ' j ≤ u := not_lt.mp hge
        exact hκ'_notA j (ha_all (κ' j) (hκ'_ge j) hle)
      · rintro ⟨j, h1, h2⟩
        exact hκ'_Ico j h1 h2
    -- Construct the Young diagram `D` with beta numbers `κ'`.
    obtain ⟨D, hDcol, hDbeta⟩ := YoungDiagram.exists_eq_betaNumber_of_strictAnti hκ'_anti
    have hD_inter : D.InterlacedBy ν := by
      rw [← TauCeti.forall_betaNumber_le_iff_interlacedBy hDcol hν]
      intro i j
      rw [hDbeta i]
      constructor
      · intro hle
        by_contra hnot
        have hji : j < i := not_le.mp hnot
        have := hκ'_lt_prev hji
        dsimp only [κ] at this
        omega
      · intro hij
        rcases hij.lt_or_eq with hlt | rfl
        · exact le_trans (hκ hlt).le (hκ'_ge i)
        · exact hκ'_ge i
    have hD_card : D.card = ν.card + k := by
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n))
          (fun j => Finset.Ico (κ j) (κ' j)) := by
        intro i _ j _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro u hu1 hu2
        rw [Finset.mem_Ico] at hu1 hu2
        rcases lt_or_gt_of_ne hne with hij | hji
        · have := hκ'_lt_prev hij; omega
        · have := hκ'_lt_prev hji; omega
      have hsum_diff : ∑ j : Fin n, (κ' j - κ j) = k := by
        rw [← hAcard, hA_eq_union, Finset.card_biUnion
          (fun i _ j _ hne => hdisj (Finset.mem_univ i) (Finset.mem_univ j) hne)]
        simp [Nat.card_Ico]
      have hadd : (∑ j : Fin n, (κ' j - κ j)) + ∑ j : Fin n, κ j = ∑ j : Fin n, κ' j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hκ'_ge j)
      have hsum1 := YoungDiagram.sum_betaNumber ν hν
      have hsum2 := YoungDiagram.sum_betaNumber D hDcol
      have hfin2 : ∑ j : Fin n, κ' j = ∑ j : Fin n, D.betaNumber n j :=
        Finset.sum_congr rfl fun j _ => (hDbeta j).symm
      dsimp only [κ] at hadd
      rw [hfin2, hsum1, hsum2, hsum_diff] at hadd
      omega
    let μ : (ν.card + k).Partition := D.toPartition hD_card
    have hofμ : YoungDiagram.ofPartition μ = D := YoungDiagram.ofPartition_toPartition hD_card
    have hy_eq : y = diagBitString n D := by
      funext t
      have hiff : y t = true ↔ ∃ j : Fin n, κ' j = t.val := by
        by_cases htA : t.val ∈ A
        · have hyf : y t = false := by
            by_cases hp : 0 < t.val ∧ t.val - 1 ∈ A
            · exact ((hcondA t).2.1 ⟨htA, hp⟩).1
            · exact ((hcondA t).1 ⟨htA, hp⟩).1
          rw [hyf]
          simp only [Bool.false_eq_true, false_iff, not_exists]
          intro j hj
          exact hκ'_notA j (hj ▸ htA)
        · by_cases hp : 0 < t.val ∧ t.val - 1 ∈ A
          · have hyt : y t = true := ((hcondA t).2.2.1 ⟨htA, hp⟩).1
            simp only [hyt, true_iff]
            rw [hA_eq_union, Finset.mem_biUnion] at hp
            rcases hp.2 with ⟨j, _, hj⟩
            rw [Finset.mem_Ico] at hj
            refine ⟨j, ?_⟩
            by_contra hne
            exact htA (hκ'_Ico j (by omega) (by omega))
          · have hytx : y t = x t := (hcondA t).2.2.2 ⟨htA, hp⟩
            rw [hytx, hx_iff]
            constructor
            · rintro ⟨j, hj⟩
              have hκeq : κ' j = κ j := by
                by_contra hne
                exact htA (hκ'_Ico j (by omega) (by have := hκ'_ge j; omega))
              exact ⟨j, hκeq.trans hj⟩
            · rintro ⟨j, hj⟩
              have hκeq : κ' j = κ j := by
                by_contra hne
                have hlt : κ j < κ' j := lt_of_le_of_ne (hκ'_ge j) (Ne.symm hne)
                exact hp ⟨by omega, hκ'_Ico j (by omega) (by omega)⟩
              exact ⟨j, hκeq.symm.trans hj⟩
      exact Bool.eq_iff_iff.mpr (by
        simp only [diagBitString, decide_eq_true_eq]
        rw [hiff]
        exact exists_congr fun j => by rw [hDbeta j])
    refine ⟨μ, ?_, ?_⟩
    · simp only [goodMu, mem_filter, mem_univ, true_and, hofμ]
      exact ⟨⟨hD_inter, hDcol⟩, hy_eq⟩
    · simp only [toSet, hofμ]
      rw [hA_eq_union]
      refine Finset.biUnion_congr rfl fun j _ => ?_
      rw [hDbeta j]

/-- Linear map sending a `2n`-qubit state vector to its `n`-variable Slater polynomial. -/
private noncomputable def qubitsToSlater (n : ℕ) (v : (Fin (2 * n) → Bool) → ℂ) :
    MvPolynomial (Fin n) ℂ :=
  fockToSlater n (∑ x : Fin (2 * n) → Bool, v x • fockKet (bitStringSupport x))

/-- **Crichigno–Prakash Kostka identity (`main.tex:1127`)**:
for every pair of partitions `λ, μ ⊢ n`,
`⟨x_{λ+τ} | ĥ_μ | 1^n 0^n⟩ = K_{λ, μ}`. -/
theorem kostkaState_betaBitString_eq_kostkaNumber {n : ℕ} (lam μ : n.Partition) :
    (kostkaState μ).ofLp (betaBitString lam) = (TauCeti.kostkaNumber lam μ : ℂ) := by
  classical
  -- Induction on prefixes of `μ.parts.sort (· ≥ ·)` tracking support on `diagBitString n ν`
  -- with `ν.card = l.sum` and `ν.colLen 0 ≤ n`, and image under `qubitsToSlater n`.
  have hind :
      ∀ (l : List ℕ), l.sum ≤ n →
        let v := ncCompleteSymmProd (2 * n) l *ᵥ (Cslib.Quantum.ket (initBitString n)).ofLp
        (∀ y : Fin (2 * n) → Bool, v y ≠ 0 →
          ∃ ν : (l.sum).Partition, (YoungDiagram.ofPartition ν).colLen 0 ≤ n ∧
            y = diagBitString n (YoungDiagram.ofPartition ν)) ∧
        qubitsToSlater n v =
          (l.map (MvPolynomial.hsymm (Fin n) ℂ)).prod * slaterDet (tauVec n) := by
    intro l
    induction l with
    | nil =>
      intro _
      dsimp only
      rw [ncCompleteSymmProd_nil, Matrix.one_mulVec]
      refine ⟨?_, ?_⟩
      · intro y hy
        have hy_init : y = initBitString n := by
          by_contra hne
          apply hy
          simp [Cslib.Quantum.ket_apply, hne]
        subst hy_init
        let p0 : Nat.Partition ([] : List ℕ).sum :=
          { parts := 0, parts_pos := by simp, parts_sum := by simp }
        have hbot : YoungDiagram.ofPartition p0 = ⊥ := by
          apply YoungDiagram.ext
          ext ⟨r, c⟩
          rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
            YoungDiagram.rowLen_ofPartition]
          simp [p0]
        refine ⟨p0, ?_, ?_⟩
        · rw [hbot]
          have : (⊥ : YoungDiagram).colLen 0 = 0 :=
            Nat.eq_zero_of_not_pos fun h =>
              YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_colLen.mpr h)
          omega
        · rw [hbot, diagBitString_bot]
      · rw [qubitsToSlater, List.map_nil, List.prod_nil, one_mul]
        have hket (x : Fin (2 * n) → Bool) :
            (Cslib.Quantum.ket (initBitString n)).ofLp x =
              if x = initBitString n then 1 else 0 := by
          simp [Cslib.Quantum.ket_apply]
        simp_rw [hket, ite_smul, one_smul, zero_smul]
        rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), bitStringSupport_initBitString,
          fockToSlater_ket, ite_eq_left ⟨tauSupport_card n,
            fun k hk => (mem_tauSupport_iff n k).mp hk |>.1⟩, descEnum_tauSupport]
    | cons r tl ih =>
      intro hsum
      have htl_sum : tl.sum ≤ n := by simp only [List.sum_cons] at hsum; omega
      obtain ⟨ih_supp, ih_slater⟩ := ih htl_sum
      let v₀ := ncCompleteSymmProd (2 * n) tl *ᵥ (Cslib.Quantum.ket (initBitString n)).ofLp
      let v₁ := ncCompleteSymm (2 * n) r *ᵥ v₀
      have hv₁_eq :
          ncCompleteSymmProd (2 * n) (r :: tl) *ᵥ (Cslib.Quantum.ket (initBitString n)).ofLp =
            v₁ := by
        rw [ncCompleteSymmProd_cons, ← Matrix.mulVec_mulVec]
      dsimp only
      rw [hv₁_eq]
      have hv₁_apply (y : Fin (2 * n) → Bool) :
          v₁ y =
            ∑ ν ∈ Finset.univ.filter (fun ν : (tl.sum).Partition =>
                (YoungDiagram.ofPartition ν).colLen 0 ≤ n),
              v₀ (diagBitString n (YoungDiagram.ofPartition ν)) *
                ncCompleteSymm (2 * n) r y (diagBitString n (YoungDiagram.ofPartition ν)) := by
        rw [show v₁ y = (ncCompleteSymm (2 * n) r *ᵥ v₀) y from rfl, Matrix.mulVec, dotProduct]
        let img : Finset (Fin (2 * n) → Bool) :=
          (Finset.univ.filter fun ν : (tl.sum).Partition =>
            (YoungDiagram.ofPartition ν).colLen 0 ≤ n).image
              fun ν => diagBitString n (YoungDiagram.ofPartition ν)
        rw [← Finset.sum_subset (Finset.subset_univ img)]
        · rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun ν _ => mul_comm _ _
          · intro ν₁ hν₁ ν₂ hν₂ hEq
            exact diagBitString_eq_iff htl_sum (Finset.mem_filter.mp hν₁).2
              (Finset.mem_filter.mp hν₂).2 hEq
        · intro x _ hx
          have hv0 : v₀ x = 0 := by
            by_contra hne
            obtain ⟨ν, hcol, rfl⟩ := ih_supp x hne
            exact hx (Finset.mem_image.mpr
              ⟨ν, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol⟩, rfl⟩)
          rw [hv0, mul_zero]
      refine ⟨?_, ?_⟩
      · intro y hy
        rw [hv₁_apply] at hy
        obtain ⟨ν, hν, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
        have hnc : ncCompleteSymm (2 * n) r y (diagBitString n (YoungDiagram.ofPartition ν)) ≠ 0 :=
          right_ne_zero_of_mul hterm
        have hνcol : (YoungDiagram.ofPartition ν).colLen 0 ≤ n := (Finset.mem_filter.mp hν).2
        have hνcard : (YoungDiagram.ofPartition ν).card + r ≤ n := by
          simp only [YoungDiagram.card_ofPartition, List.sum_cons] at hsum ⊢; omega
        rw [ncCompleteSymm_mulVec_diagBitString hνcol hνcard] at hnc
        obtain ⟨ρ, hρ, hρne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnc
        have hyeq : y = diagBitString n (YoungDiagram.ofPartition ρ) := by
          by_contra hne; exact hρne (ite_eq_right hne)
        have hcast : (YoungDiagram.ofPartition ν).card + r = (r :: tl).sum := by
          simp [YoungDiagram.card_ofPartition, add_comm]
        have hof_cast : ∀ {a b : ℕ} (h : a = b) (p : a.Partition),
            YoungDiagram.ofPartition (h ▸ p) = YoungDiagram.ofPartition p := by
          rintro a _ rfl p; rfl
        let ρ' : (r :: tl).sum.Partition := hcast ▸ ρ
        have hofρ' : YoungDiagram.ofPartition ρ' = YoungDiagram.ofPartition ρ := hof_cast hcast ρ
        exact ⟨ρ', hofρ' ▸ (Finset.mem_filter.mp hρ).2.2, hofρ' ▸ hyeq⟩
      · have hbasis_slater {m : ℕ} (hm : m ≤ n) (ν : m.Partition) :
            fockToSlater n (fockKet (bitStringSupport (diagBitString n
                (YoungDiagram.ofPartition ν)))) = slaterDet (betaVec n ν) := by
          have hc : (YoungDiagram.ofPartition ν).card ≤ n := by
            simp [YoungDiagram.card_ofPartition]; omega
          rw [bitStringSupport_diagBitString hc, fockToSlater_ket]
          have hcard_img :
              ((Finset.univ : Finset (Fin n)).image
                fun j => ((YoungDiagram.ofPartition ν).betaNumber n j.val : ℤ)).card = n := by
            rw [Finset.card_image_of_injective _ (fun i j h =>
              (YoungDiagram.strictAnti_betaNumber _ n).injective (Nat.cast_injective h))]
            simp
          have hnn : ∀ z ∈ (Finset.univ : Finset (Fin n)).image
              (fun j => ((YoungDiagram.ofPartition ν).betaNumber n j.val : ℤ)), 0 ≤ z := by
            intro z hz
            rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
            exact Int.natCast_nonneg _
          rw [ite_eq_left ⟨hcard_img, hnn⟩,
            descEnum_eq_of_strictAnti (YoungDiagram.strictAnti_betaNumber _ n)]
          congr 1
          funext j
          exact (betaVec_apply n ν j).symm
        have hv0_slater :
            qubitsToSlater n v₀ =
              ∑ ν ∈ Finset.univ.filter (fun ν : (tl.sum).Partition =>
                  (YoungDiagram.ofPartition ν).colLen 0 ≤ n),
                v₀ (diagBitString n (YoungDiagram.ofPartition ν)) • slaterDet (betaVec n ν) := by
          rw [qubitsToSlater, map_sum]
          let img : Finset (Fin (2 * n) → Bool) :=
            (Finset.univ.filter fun ν : (tl.sum).Partition =>
              (YoungDiagram.ofPartition ν).colLen 0 ≤ n).image
                fun ν => diagBitString n (YoungDiagram.ofPartition ν)
          rw [← Finset.sum_subset (Finset.subset_univ img)]
          · rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun ν _ => ?_
              rw [map_smul, hbasis_slater htl_sum ν]
            · intro ν₁ hν₁ ν₂ hν₂ hEq
              exact diagBitString_eq_iff htl_sum (Finset.mem_filter.mp hν₁).2
                (Finset.mem_filter.mp hν₂).2 hEq
          · intro x _ hx
            have hv0 : v₀ x = 0 := by
              by_contra hne
              obtain ⟨ν, hcol, rfl⟩ := ih_supp x hne
              exact hx (Finset.mem_image.mpr
                ⟨ν, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol⟩, rfl⟩)
            rw [hv0, zero_smul, map_zero]
        rw [List.map_cons, List.prod_cons, mul_assoc, ← ih_slater, hv0_slater, Finset.mul_sum]
        rw [qubitsToSlater, map_sum]
        simp_rw [hv₁_apply, Finset.sum_smul, map_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν hν => ?_
        have hνcol : (YoungDiagram.ofPartition ν).colLen 0 ≤ n := (Finset.mem_filter.mp hν).2
        have hνcard : (YoungDiagram.ofPartition ν).card + r ≤ n := by
          simp only [YoungDiagram.card_ofPartition, List.sum_cons] at hsum ⊢; omega
        simp_rw [ncCompleteSymm_mulVec_diagBitString hνcol hνcard, Finset.mul_sum, Finset.sum_smul,
          map_sum]
        rw [Finset.sum_comm]
        rw [mul_smul_comm]
        have hpieri := TauCeti.hsymm_mul_alternant_betaNumber (R := ℂ) (N := n)
          (YoungDiagram.ofPartition ν) hνcol r
        have hslater_eq : slaterDet (betaVec n ν) =
            TauCeti.alternant (Fin n) ℂ
              (fun j : Fin n => (YoungDiagram.ofPartition ν).betaNumber n j) := by
          rw [slaterDet_eq_alternant]
          congr 1; funext j; exact betaVec_apply n ν j
        rw [hslater_eq, hpieri, Finset.smul_sum]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [Finset.sum_eq_single (diagBitString n (YoungDiagram.ofPartition ρ))]
        · simp only [↓reduceIte, mul_one, map_smul]
          congr 1
          rw [hbasis_slater hνcard ρ, slaterDet_eq_alternant]
          congr 1; funext j; exact betaVec_apply n ρ j
        · intro y _ hne
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
  have hl_sum : (μ.parts.sort (· ≥ ·)).sum = n := by
    have hcoe : ((μ.parts.sort (· ≥ ·) : List ℕ) : Multiset ℕ) = μ.parts :=
      Multiset.sort_eq μ.parts (· ≥ ·)
    have h1 : ((μ.parts.sort (· ≥ ·) : List ℕ) : Multiset ℕ).sum = μ.parts.sum := by rw [hcoe]
    rw [Multiset.sum_coe, μ.parts_sum] at h1
    exact h1
  obtain ⟨hsupp_v, hslater_v⟩ := hind (μ.parts.sort (· ≥ ·)) (le_of_eq hl_sum)
  have hhsymm_eq :
      ((μ.parts.sort (· ≥ ·)).map (MvPolynomial.hsymm (Fin n) ℂ)).prod =
        MvPolynomial.hsymmPart (Fin n) ℂ μ := by
    rw [MvPolynomial.hsymmPart]
    have hcoe : ((μ.parts.sort (· ≥ ·) : List ℕ) : Multiset ℕ) = μ.parts :=
      Multiset.sort_eq μ.parts (· ≥ ·)
    conv_rhs => rw [← hcoe]
    rw [Multiset.map_coe, Multiset.prod_coe]
  have hpoly :
      qubitsToSlater n (kostkaState μ).ofLp =
        ∑ ρ : n.Partition, (TauCeti.kostkaNumber ρ μ : ℂ) • slaterDet (betaVec n ρ) := by
    rw [kostkaState_ofLp_eq, hslater_v, hhsymm_eq,
      TauCeti.hsymmPart_eq_sum_kostkaNumber_smul_schurPoly (R := ℂ) (Fin n) μ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    have hschur : TauCeti.schurPoly (Fin n) ℂ ρ =
        TauCeti.diagramSchurPoly n ℂ (YoungDiagram.ofPartition ρ) := by
      rw [TauCeti.schurPoly_eq_rename (σ := Fin n) (R := ℂ) ρ,
        TauCeti.rename_diagramSchurPoly (R := ℂ) (YoungDiagram.ofPartition ρ)
          (Fintype.equivFin (Fin n)).symm]
    have hcolρ : (YoungDiagram.ofPartition ρ).colLen 0 ≤ n := by
      rw [YoungDiagram.colLen_zero_ofPartition]
      have hcard : ρ.parts.card ≤ ρ.parts.sum := by
        simpa using Multiset.card_nsmul_le_sum (fun a ha => ρ.parts_pos ha)
      have hsum := ρ.parts_sum
      omega
    rw [hschur, smul_mul_assoc]
    congr 1
    have hbi :=
      TauCeti.diagramSchurPoly_mul_alternant (R := ℂ) n (YoungDiagram.ofPartition ρ) hcolρ
    rw [slaterDet_eq_alternant, slaterDet_eq_alternant]
    have htau : tauVec n = fun j : Fin n => n - 1 - j.val := funext (tauVec_apply n)
    have hbeta : betaVec n ρ = fun j : Fin n => (YoungDiagram.ofPartition ρ).betaNumber n j.val :=
      funext (betaVec_apply n ρ)
    rw [htau, hbeta, hbi]
  have hinner_eq := congrArg (torusInner (slaterDet (betaVec n lam))) hpoly
  have hRHS :
      torusInner (slaterDet (betaVec n lam))
          (∑ ρ : n.Partition, (TauCeti.kostkaNumber ρ μ : ℂ) • slaterDet (betaVec n ρ)) =
        (TauCeti.kostkaNumber lam μ : ℂ) * (n.factorial : ℂ) := by
    rw [torusInner_sum_right, Finset.sum_eq_single lam]
    · rw [torusInner_smul_right,
        torusInner_slaterDet (strictAnti_betaVec n lam) (strictAnti_betaVec n lam),
        ite_eq_left rfl]
    · intro ρ _ hne
      rw [torusInner_smul_right,
        torusInner_slaterDet (strictAnti_betaVec n lam) (strictAnti_betaVec n ρ)]
      have hneq : betaVec n lam ≠ betaVec n ρ := by
        intro h
        have hcol1 : (YoungDiagram.ofPartition lam).colLen 0 ≤ n := by
          rw [YoungDiagram.colLen_zero_ofPartition]
          have hc : lam.parts.card ≤ lam.parts.sum := by
            simpa using Multiset.card_nsmul_le_sum (fun a ha => lam.parts_pos ha)
          have hs := lam.parts_sum; omega
        have hcol2 : (YoungDiagram.ofPartition ρ).colLen 0 ≤ n := by
          rw [YoungDiagram.colLen_zero_ofPartition]
          have hc : ρ.parts.card ≤ ρ.parts.sum := by
            simpa using Multiset.card_nsmul_le_sum (fun a ha => ρ.parts_pos ha)
          have hs := ρ.parts_sum; omega
        exact hne (YoungDiagram.ofPartition_injective
          (YoungDiagram.eq_of_betaNumber_eq hcol1 hcol2 fun i hi => by
            simpa only [betaVec_apply] using congrFun h ⟨i, hi⟩)).symm
      rw [ite_eq_right hneq, mul_zero]
    · intro h; exact absurd (Finset.mem_univ lam) h
  have hLHS :
      torusInner (slaterDet (betaVec n lam)) (qubitsToSlater n (kostkaState μ).ofLp) =
        (kostkaState μ).ofLp (betaBitString lam) * (n.factorial : ℂ) := by
    rw [qubitsToSlater, map_sum, torusInner_sum_right,
      Finset.sum_eq_single (betaBitString lam)]
    · rw [map_smul, bitStringSupport_betaBitString, fockToSlater_ket,
        ite_eq_left ⟨betaSupport_card n lam, fun k hk => (betaSupport_subset_Ico lam k hk).1⟩,
        descEnum_betaSupport, torusInner_smul_right,
        torusInner_slaterDet (strictAnti_betaVec n lam) (strictAnti_betaVec n lam),
        ite_eq_left rfl]
    · intro y _ hne
      by_cases hy0 : (kostkaState μ).ofLp y = 0
      · rw [hy0, zero_smul, map_zero, torusInner_zero_right]
      · rw [kostkaState_ofLp_eq] at hy0
        obtain ⟨ν, _, hy_diag⟩ := hsupp_v y hy0
        have hof_cast : ∀ {a b : ℕ} (h : a = b) (p : a.Partition),
            YoungDiagram.ofPartition (h ▸ p) = YoungDiagram.ofPartition p := by
          rintro a _ rfl p; rfl
        let ν' : n.Partition := hl_sum ▸ ν
        have hofν' : YoungDiagram.ofPartition ν' = YoungDiagram.ofPartition ν := hof_cast hl_sum ν
        have hy_beta : y = betaBitString ν' := by
          rw [hy_diag, ← hofν', diagBitString_ofPartition]
        have hne_ν' : ν' ≠ lam := fun h => hne (hy_beta.trans (congrArg betaBitString h))
        rw [hy_beta, map_smul, bitStringSupport_betaBitString, fockToSlater_ket,
          ite_eq_left ⟨betaSupport_card n ν', fun k hk => (betaSupport_subset_Ico ν' k hk).1⟩,
          descEnum_betaSupport, torusInner_smul_right,
          torusInner_slaterDet (strictAnti_betaVec n lam) (strictAnti_betaVec n ν')]
        have hneq : betaVec n lam ≠ betaVec n ν' := fun h =>
          hne_ν' (betaBitString_injective n (by
            have h1 : betaSupport n lam = betaSupport n ν' := by
              rw [betaSupport_eq_image, betaSupport_eq_image]
              congr 1; funext j; exact congrArg (fun a : ℕ => (a : ℤ))
                (by simpa only [betaVec_apply] using congrFun h j)
            rw [← bitStringSupport_betaBitString lam, ← bitStringSupport_betaBitString ν'] at h1
            exact (bitStringSupport_injective h1).symm))
        rw [ite_eq_right hneq, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hLHS, hRHS] at hinner_eq
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
  exact mul_right_cancel₀ hfac hinner_eq

/-- Inner-product form of the **Crichigno–Prakash Kostka identity (`main.tex:1127`)**:
`⟨x_{λ+τ} | ψ_μ⟩ = K_{λ, μ}`. -/
theorem inner_ket_kostkaState_eq_kostkaNumber {n : ℕ} (lam μ : n.Partition) :
    inner ℂ (Cslib.Quantum.ket (betaBitString lam)) (kostkaState μ) =
      (TauCeti.kostkaNumber lam μ : ℂ) := by
  rw [PiLp.inner_apply]
  simp only [Cslib.Quantum.ket_apply, RCLike.inner_apply, MonoidWithZeroHom.map_ite_one_zero,
    mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  exact kostkaState_betaBitString_eq_kostkaNumber lam μ

/-- Exact lossless Matrix Product State obtained by applying `kostkaMPO L μ_j` sequentially
to a product state `|x₀⟩`, having bond dimension `∏ (2 μ_j + 1)`. -/
def kostkaMPSOfList (L : ℕ) :
    (parts : List ℕ) → (Fin L → Bool) → MPS L (listBondDim (fun k => 2 * k + 1) parts)
  | [], x₀ => MPS.basisState x₀
  | k :: tl, x₀ => (kostkaMPO L k).applyMPS (kostkaMPSOfList L tl x₀)

theorem kostkaMPSOfList_toState (L : ℕ) (parts : List ℕ) (x₀ : Fin L → Bool) :
    (kostkaMPSOfList L parts x₀).toState =
      WithLp.toLp 2 (ncCompleteSymmProd L parts *ᵥ (Cslib.Quantum.ket x₀).ofLp) := by
  induction parts with
  | nil =>
    exact (MPS.basisState_toState x₀).trans (by
      rw [ncCompleteSymmProd_nil, Matrix.one_mulVec])
  | cons k tl ih =>
    exact (MPO.applyMPS_toState (kostkaMPO L k) (kostkaMPSOfList L tl x₀)).trans (by
      rw [ih, kostkaMPO_toMatrix_eq_ncCompleteSymm L k, ncCompleteSymmProd_cons,
        ← Matrix.mulVec_mulVec])

/-- Exact lossless MPS representing `|ψ_μ⟩ = ĥ_μ |1^n 0^n⟩` with bond dimension
`∏_{j=1}^m (2 μ_j + 1)` (`Eq. 1239`). -/
def kostkaMPS {n : ℕ} (μ : n.Partition) :
    MPS (2 * n) (listBondDim (fun k => 2 * k + 1) (μ.parts.sort (· ≥ ·))) :=
  kostkaMPSOfList (2 * n) (μ.parts.sort (· ≥ ·)) (initBitString n)

theorem kostkaMPS_toState {n : ℕ} (μ : n.Partition) :
    (kostkaMPS μ).toState = kostkaState μ := by
  rw [kostkaMPS, kostkaMPSOfList_toState]
  ext y
  rw [kostkaState_ofLp_eq]

theorem kostkaMPS_amp_betaBitString {n : ℕ} (lam μ : n.Partition) :
    (kostkaMPS μ).amp (betaBitString lam) = (TauCeti.kostkaNumber lam μ : ℂ) := by
  have h := congrArg (fun v : Cslib.Quantum.Qubits (2 * n) => v.ofLp (betaBitString lam))
    (kostkaMPS_toState μ)
  rw [MPS.toState_ofLp_eq, kostkaState_betaBitString_eq_kostkaNumber] at h
  exact h

/-- **Kostka MPS bond dimension bound (`Eq. 1239`, `main.tex:1238-1240`)**:
the bond dimension of `kostkaMPS μ` equals `∏_{k ∈ μ} (2k + 1)`. -/
theorem kostkaMPS_bondDim_eq {n : ℕ} (μ : n.Partition) :
    listBondDim (fun k => 2 * k + 1) (μ.parts.sort (· ≥ ·)) =
      (μ.parts.map fun k => 2 * k + 1).prod := by
  rw [listBondDim_eq_prod]
  have hcoe : ((μ.parts.sort (· ≥ ·) : List ℕ) : Multiset ℕ) = μ.parts :=
    Multiset.sort_eq μ.parts (· ≥ ·)
  conv_rhs => rw [← hcoe]
  rw [Multiset.map_coe, Multiset.prod_coe]

/-- **Nearest-integer Kostka recovery (`Eq. 1245`, `main.tex:1244-1246`)**:
if `|K_{λ, μ} - a| < 1/2`, then rounding `Re(a)` to the nearest integer recovers `K_{λ, μ}`. -/
theorem kostkaNumber_eq_round_of_dist_lt_half {n : ℕ} (lam μ : n.Partition) (a : ℂ)
    (h : ‖(TauCeti.kostkaNumber lam μ : ℂ) - a‖ < 1 / 2) :
    round a.re = (TauCeti.kostkaNumber lam μ : ℤ) := by
  have hre : |(TauCeti.kostkaNumber lam μ : ℝ) - a.re| < 1 / 2 := by
    have h1 : |((TauCeti.kostkaNumber lam μ : ℂ) - a).re| ≤
        ‖(TauCeti.kostkaNumber lam μ : ℂ) - a‖ := Complex.abs_re_le_norm _
    have h2 : ((TauCeti.kostkaNumber lam μ : ℂ) - a).re =
        (TauCeti.kostkaNumber lam μ : ℝ) - a.re := by simp
    rw [h2] at h1
    linarith
  have hlt : |a.re - ((TauCeti.kostkaNumber lam μ : ℤ) : ℝ)| < 1 / 2 := by
    simpa [abs_sub_comm] using hre
  exact round_eq_iff.mpr ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩

end Papers.arxiv_2501_12579
