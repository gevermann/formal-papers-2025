module

public import Papers.arxiv_2510_22259.TwentyOneCosets

import PaperLib.InformationTheory.Coding.BinaryHamming
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Chen, Conghui Xie, Cunsheng Ding,
   "Infinitely many families of distance-optimal binary linear codes with respect to the sphere
   packing bound", arXiv:2510.22259 (v1), https://arxiv.org/abs/2510.22259v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_22259/README.md.
-/

/-!
# Optimality of `[21, 12, 5]_2`: `RM(2, 4)` Polarization and Main Nonexistence Theorem

This module completes Stage 6 of the `[21, 12, 5]_2` distance-optimality proof (Section 6 /
Example 6.11 of `arXiv:2510.22259v1`), proving unconditionally under standard Lean axioms that no
binary `[21, 12, ≥ 6]` linear code exists (`not_exists_binaryLinearCode_21_12_six`), and deducing
that every `[21, 12, 5]_2` code is distance-optimal (`isDistanceOptimal_of_21_12_5`).
-/

public section

namespace Papers.arxiv_2510_22259

open Finset TauCeti

section RM24AndMain

private def Q_form (q : Fin 6 → ZMod 2) (x : Fin 4 → ZMod 2) : ZMod 2 :=
  q 0 * x 0 * x 1 + q 1 * x 0 * x 2 + q 2 * x 0 * x 3 +
    q 3 * x 1 * x 2 + q 4 * x 1 * x 3 + q 5 * x 2 * x 3

private def Q_word (q : Fin 6 → ZMod 2) : NonzeroBitVec 4 → ZMod 2 := fun v ↦ Q_form q v.1

private lemma Q_word_add (q₁ q₂ : Fin 6 → ZMod 2) :
    Q_word (q₁ + q₂) = Q_word q₁ + Q_word q₂ := funext fun v ↦ by
  simp only [Q_word, Q_form, Pi.add_apply]; ring

private def pf (q : Fin 6 → ZMod 2) : ZMod 2 := q 0 * q 5 + q 1 * q 4 + q 2 * q 3

private lemma mul_four_polarization (u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄ : ZMod 2) :
    (u₁ + u₂ + u₃ + u₄) * (v₁ + v₂ + v₃ + v₄) =
      (u₁ + u₂) * (v₁ + v₂) + (u₁ + u₃) * (v₁ + v₃) + (u₁ + u₄) * (v₁ + v₄) +
        (u₂ + u₃) * (v₂ + v₃) + (u₂ + u₄) * (v₂ + v₄) + (u₃ + u₄) * (v₃ + v₄) := by
  have h : (u₁ + u₂ + u₃ + u₄) * (v₁ + v₂ + v₃ + v₄) -
      ((u₁ + u₂) * (v₁ + v₂) + (u₁ + u₃) * (v₁ + v₃) + (u₁ + u₄) * (v₁ + v₄) +
        (u₂ + u₃) * (v₂ + v₃) + (u₂ + u₄) * (v₂ + v₄) + (u₃ + u₄) * (v₃ + v₄)) =
      2 * -(u₁ * v₁ + u₂ * v₂ + u₃ * v₃ + u₄ * v₄) := by ring
  rw [show (2 : ZMod 2) = 0 by decide, zero_mul] at h; exact sub_eq_zero.mp h

private lemma pf_add_four (q₁ q₂ q₃ q₄ : Fin 6 → ZMod 2) :
    pf (q₁ + q₂ + q₃ + q₄) =
      pf (q₁ + q₂) + pf (q₁ + q₃) + pf (q₁ + q₄) +
        pf (q₂ + q₃) + pf (q₂ + q₄) + pf (q₃ + q₄) := by
  simp only [pf, Pi.add_apply]
  rw [mul_four_polarization (q₁ 0) (q₂ 0) (q₃ 0) (q₄ 0) (q₁ 5) (q₂ 5) (q₃ 5) (q₄ 5),
    mul_four_polarization (q₁ 1) (q₂ 1) (q₃ 1) (q₄ 1) (q₁ 4) (q₂ 4) (q₃ 4) (q₄ 4),
    mul_four_polarization (q₁ 2) (q₂ 2) (q₃ 2) (q₄ 2) (q₁ 3) (q₂ 3) (q₃ 3) (q₄ 3)]
  ring

private lemma sum_zmod2_eq_zero_of_shift_inv {S : Finset (Fin 4 → ZMod 2)}
    {g : (Fin 4 → ZMod 2) → ZMod 2} {k : Fin 4}
    (hS : ∀ x, x ∈ S ↔ x + Pi.single k 1 ∈ S)
    (hg : ∀ x, g (x + Pi.single k 1) = g x) : ∑ x ∈ S, g x = 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not S (fun x ↦ x k = 0)]
  have hsum : ∑ x ∈ S.filter (fun x ↦ x k = 0), g x =
      ∑ x ∈ S.filter (fun x ↦ ¬ x k = 0), g x := by
    refine Finset.sum_bij (fun x _ ↦ x + Pi.single k 1)
      (fun x hx ↦ let h := Finset.mem_filter.mp hx
        Finset.mem_filter.mpr ⟨(hS x).mp h.1, by simp [h.2]⟩)
      (fun _ _ _ _ h ↦ add_right_cancel h)
      (fun x hx ↦ let h := Finset.mem_filter.mp hx
        ⟨x + Pi.single k 1, Finset.mem_filter.mpr ⟨(hS x).mp h.1, by
          rw [Pi.add_apply, Pi.single_eq_same, zmod2_ne_zero_iff.mp h.2]; decide⟩,
          by ext i; simp [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero]⟩)
      (fun x _ ↦ (hg x).symm)
  rw [hsum, CharTwo.add_self_eq_zero]

private lemma sum_fin4_Q_dot_eq_zero (q : Fin 6 → ZMod 2) (b : Fin 4 → ZMod 2) :
    ∑ x : Fin 4 → ZMod 2, (Q_form q x + b ⬝ᵥ x) = 0 := by
  have h1 : ∀ i : Fin 4, ∑ x : Fin 4 → ZMod 2, x i = 0 := fun i ↦ by
    obtain ⟨k, hki⟩ : ∃ k : Fin 4, k ≠ i := by fin_cases i <;> decide
    exact sum_zmod2_eq_zero_of_shift_inv (k := k) (fun _ ↦ by simp) (fun x ↦ by simp [hki.symm])
  have h2 : ∀ i j : Fin 4, i ≠ j → ∑ x : Fin 4 → ZMod 2, x i * x j = 0 := fun i j hij ↦ by
    obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by
      fin_cases i <;> fin_cases j <;> simp at hij <;> decide
    exact sum_zmod2_eq_zero_of_shift_inv (k := k) (fun _ ↦ by simp)
      (fun x ↦ by simp [hki.symm, hkj.symm])
  simp only [Q_form, dotProduct, Fin.sum_univ_four, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum]
  rw [h2 0 1 (by decide), h2 0 2 (by decide), h2 0 3 (by decide), h2 1 2 (by decide),
    h2 1 3 (by decide), h2 2 3 (by decide), h1 0, h1 1, h1 2, h1 3]
  simp

private lemma sum_fin4_hyper_Q_dot_eq_zero (q : Fin 6 → ZMod 2) (b : Fin 4 → ZMod 2) (l : Fin 4) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin 4 → ZMod 2 ↦ x l = 0), (Q_form q x + b ⬝ᵥ x) = 0 := by
  let S := Finset.univ.filter fun x : Fin 4 → ZMod 2 ↦ x l = 0
  have h1 : ∀ i : Fin 4, ∑ x ∈ S, x i = 0 := fun i ↦ by
    obtain ⟨k, hkl, hki⟩ : ∃ k : Fin 4, k ≠ l ∧ k ≠ i := by fin_cases l <;> fin_cases i <;> decide
    exact sum_zmod2_eq_zero_of_shift_inv (S := S) (k := k)
      (fun x ↦ by simp [S, hkl.symm]) (fun x ↦ by simp [hki.symm])
  have h2 : ∀ i j : Fin 4, ∑ x ∈ S, x i * x j = 0 := fun i j ↦ by
    obtain ⟨k, hkl, hki, hkj⟩ : ∃ k : Fin 4, k ≠ l ∧ k ≠ i ∧ k ≠ j := by
      fin_cases l <;> fin_cases i <;> fin_cases j <;> decide
    exact sum_zmod2_eq_zero_of_shift_inv (S := S) (k := k)
      (fun x ↦ by simp [S, hkl.symm]) (fun x ↦ by simp [hki.symm, hkj.symm])
  change ∑ x ∈ S, (Q_form q x + b ⬝ᵥ x) = 0
  simp only [Q_form, dotProduct, Fin.sum_univ_four, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum]
  rw [h2 0 1, h2 0 2, h2 0 3, h2 1 2, h2 1 3, h2 2 3, h1 0, h1 1, h1 2, h1 3]
  simp

private lemma coset_weights_six_ten_mem_Q (z : NonzeroBitVec 4 → ZMod 2)
    (hz : ∀ a : Fin 4 → ZMod 2,
      hammingNorm (z + dotMap 4 a) = 6 ∨ hammingNorm (z + dotMap 4 a) = 10) :
    ∃ (q : Fin 6 → ZMod 2) (b : Fin 4 → ZMod 2), z = Q_word q + dotMap 4 b := by
  classical
  let zhat : (Fin 4 → ZMod 2) → ZMod 2 := fun x ↦ if hx : x = 0 then 0 else z ⟨x, hx⟩
  have hzhat0 : zhat 0 = 0 := by simp [zhat]
  have hzhat_nz : ∀ v : NonzeroBitVec 4, zhat v.1 = z v := fun v ↦
    dite_eq_right fun h ↦ absurd h v.2
  have hzhat_sum : ∑ x : Fin 4 → ZMod 2, zhat x = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 4 → ZMod 2)), hzhat0, zero_add]
    have hsum :
        ∑ x ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2), zhat x = ∑ v : NonzeroBitVec 4, z v :=
      Finset.sum_bij (fun x hx ↦ (⟨x, (Finset.mem_erase.mp hx).1⟩ : NonzeroBitVec 4))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun v _ ↦ ⟨v.1, Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩, rfl⟩)
        (fun x hx ↦ dite_eq_right fun h ↦ absurd h (Finset.mem_erase.mp hx).1)
    rw [hsum, sum_eq_cast_hammingNorm, ZMod.natCast_eq_zero_iff_even]
    rcases hz 0 with h | h <;> simp only [map_zero, add_zero] at h <;> rw [h] <;> decide
  have hzhat_hyper : ∀ l : Fin 4,
      ∑ x ∈ Finset.univ.filter (fun x : Fin 4 → ZMod 2 ↦ x l = 0), zhat x = 0 := fun l ↦ by
    let e_l : Fin 4 → ZMod 2 := Pi.single l 1
    let S0 := Finset.univ.filter fun v : NonzeroBitVec 4 ↦ v.1 l = 0
    let S1 := Finset.univ.filter fun v : NonzeroBitVec 4 ↦ v.1 l ≠ 0
    have hS1_card : S1.card = 8 := by
      have hbij : S1.card = (Finset.univ.filter fun x : Fin 4 → ZMod 2 ↦ x l ≠ 0).card :=
        Finset.card_bij (fun v _ ↦ v.1)
          (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)
          (fun _ _ _ _ h ↦ NonzeroBitVec.ext h)
          (fun x hx ↦ ⟨⟨x, fun h0 ↦ (Finset.mem_filter.mp hx).2 (by simp [h0])⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩)
      have hhalf := card_filter_half_of_involution (Finset.univ : Finset (Fin 4 → ZMod 2))
        (fun x ↦ x l ≠ 0) (fun x ↦ x + e_l)
        (fun x ↦ by ext j; simp [e_l, Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero])
        (fun _ ↦ by simp) (fun x ↦ by
          have h1 : ∀ a : ZMod 2, a + 1 ≠ 0 ↔ ¬ a ≠ 0 := by decide
          simpa [e_l] using h1 (x l))
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card] at hhalf; omega
    have hdisj : Disjoint (S0.filter fun v ↦ z v ≠ 0) (S1.filter fun v ↦ z v ≠ 0) :=
      Finset.disjoint_left.mpr fun v h0 h1 ↦
        (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
          (Finset.mem_filter.mp (Finset.mem_filter.mp h0).1).2
    have hdisj' : Disjoint (S0.filter fun v ↦ z v ≠ 0) (S1.filter fun v ↦ ¬ z v ≠ 0) :=
      Finset.disjoint_left.mpr fun v h0 h1 ↦
        (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
          (Finset.mem_filter.mp (Finset.mem_filter.mp h0).1).2
    have hwt0 :
        hammingNorm z = (S0.filter fun v ↦ z v ≠ 0).card + (S1.filter fun v ↦ z v ≠ 0).card := by
      rw [hammingNorm, ← Finset.card_union_of_disjoint hdisj]; congr 1; ext v
      simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases hvl : v.1 l = 0 <;> simp [hvl]
    have hwt1 : hammingNorm (z + dotMap 4 e_l) =
        (S0.filter fun v ↦ z v ≠ 0).card + (S1.filter fun v ↦ ¬ z v ≠ 0).card := by
      rw [hammingNorm, ← Finset.card_union_of_disjoint hdisj']; congr 1; ext v
      simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Pi.add_apply, dotMap_apply, e_l, single_dotProduct, one_mul]
      by_cases hvl : v.1 l = 0
      · simp [hvl]
      · have h2 : ∀ a : ZMod 2, a + 1 ≠ 0 ↔ ¬ a ≠ 0 := by decide
        simp [zmod2_ne_zero_iff.mp hvl, h2]
    have hS1_sum := Finset.card_filter_add_card_filter_not (s := S1) (p := fun v ↦ z v ≠ 0)
    have heven_S0 : Even (S0.filter fun v ↦ z v ≠ 0).card := by
      rw [Nat.even_iff]
      rcases hz 0 with h0' | h0' <;> rcases hz e_l with h1' | h1' <;>
        simp only [map_zero, add_zero] at h0' <;> omega
    have hsum_eq : ∑ x ∈ Finset.univ.filter (fun x : Fin 4 → ZMod 2 ↦ x l = 0), zhat x =
        ∑ v ∈ S0, z v := by
      have h0mem :
          (0 : Fin 4 → ZMod 2) ∈ Finset.univ.filter (fun x : Fin 4 → ZMod 2 ↦ x l = 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      rw [← Finset.add_sum_erase _ _ h0mem, hzhat0, zero_add]
      refine Finset.sum_bij (fun x hx ↦ (⟨x, (Finset.mem_erase.mp hx).1⟩ : NonzeroBitVec 4))
        (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun v hv ↦ ⟨v.1, Finset.mem_erase.mpr ⟨v.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hv).2⟩⟩, rfl⟩)
        (fun x hx ↦ dite_eq_right fun h ↦ absurd h (Finset.mem_erase.mp hx).1)
    rw [hsum_eq]
    have hcast : ∑ v ∈ S0, z v = ((S0.filter fun v ↦ z v ≠ 0).card : ZMod 2) := by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by
        rcases zmod2_eq_zero_or_one (z v) with h0 | h0 <;> simp [h0]
    rw [hcast, ZMod.natCast_eq_zero_iff_even]; exact heven_S0
  let b : Fin 4 → ZMod 2 := fun i ↦ zhat (Pi.single i 1)
  let pairs : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
  let q : Fin 6 → ZMod 2 := fun m ↦
    zhat (Pi.single (pairs m).1 1 + Pi.single (pairs m).2 1) + b (pairs m).1 + b (pairs m).2
  let h : (Fin 4 → ZMod 2) → ZMod 2 := fun x ↦ zhat x + Q_form q x + b ⬝ᵥ x
  have hh_zero : h 0 = 0 := by simp [h, hzhat0, Q_form]
  have hh_one : ∀ i : Fin 4, h (Pi.single i 1) = 0 := fun i ↦ by
    have hQ : Q_form q (Pi.single i 1) = 0 := by fin_cases i <;> simp [Q_form]
    simp only [h, hQ, dotProduct_single, mul_one, add_zero]
    exact CharTwo.add_self_eq_zero (b i)
  have hh_pair : ∀ i j : Fin 4, i < j → h (Pi.single i 1 + Pi.single j 1) = 0 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij
    all_goals
      simp only [h, Q_form, q, pairs, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, dotProduct_add, dotProduct_single, mul_one, Pi.add_apply,
        Pi.single_apply, Fin.isValue]
      norm_num; ring_nf; simp [CharTwo.two_eq_zero]
  have hh_le2 : ∀ x : Fin 4 → ZMod 2, hammingNorm x ≤ 2 → h x = 0 := fun x hx ↦ by
    rcases (by omega : hammingNorm x = 0 ∨ hammingNorm x = 1 ∨ hammingNorm x = 2) with
        h0 | h1 | h2
    · rw [hammingNorm_eq_zero.mp h0]; exact hh_zero
    · obtain ⟨i, rfl⟩ := eq_single_of_hammingNorm_eq_one h1; exact hh_one i
    · obtain ⟨i, j, hij, rfl⟩ := eq_single_add_single_of_hammingNorm_eq_two h2
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hh_pair i j hlt
      · rw [add_comm]; exact hh_pair j i hgt
  have hh_three : ∀ x : Fin 4 → ZMod 2, hammingNorm x = 3 → h x = 0 := fun x hx ↦ by
    have hzc : (Finset.univ.filter fun l : Fin 4 ↦ x l = 0).card = 1 := by
      have hs := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4)))
        (p := fun l ↦ x l = 0)
      rw [Finset.card_univ, Fintype.card_fin] at hs; change _ + hammingNorm x = 4 at hs; omega
    obtain ⟨l, hl⟩ := Finset.card_eq_one.mp hzc
    let S := Finset.univ.filter fun y : Fin 4 → ZMod 2 ↦ y l = 0
    have hxl : x l = 0 := by
      have hmem : l ∈ Finset.univ.filter fun l : Fin 4 ↦ x l = 0 := by
        rw [hl]; exact Finset.mem_singleton_self l
      exact (Finset.mem_filter.mp hmem).2
    have hx_nz : ∀ j : Fin 4, j ≠ l → x j ≠ 0 := fun j hj h0 ↦ by
      have hm : j ∈ Finset.univ.filter fun l : Fin 4 ↦ x l = 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, h0⟩
      rw [hl, Finset.mem_singleton] at hm; exact hj hm
    have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxl⟩
    have hsumS : ∑ y ∈ S, h y = 0 := by
      simp only [S, h, add_assoc, Finset.sum_add_distrib, hzhat_hyper l,
        sum_fin4_hyper_Q_dot_eq_zero q b l, add_zero]
    rw [← Finset.add_sum_erase _ _ hxS] at hsumS
    have hrest : ∑ y ∈ S.erase x, h y = 0 := Finset.sum_eq_zero fun y hy ↦ hh_le2 y (by
      have hyS : y ∈ S := Finset.mem_of_mem_erase hy
      have hyx : y ≠ x := Finset.ne_of_mem_erase hy
      have hyl : y l = 0 := (Finset.mem_filter.mp hyS).2
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hyx
      have hjl : j ≠ l := fun h ↦ hj (by rw [h, hyl, hxl])
      have hyj : y j = 0 := not_not.mp fun h ↦ hj (by
        rw [zmod2_ne_zero_iff.mp h, zmod2_ne_zero_iff.mp (hx_nz j hjl)])
      have hsub : (Finset.univ.filter fun k : Fin 4 ↦ y k ≠ 0) ⊆
          (Finset.univ.filter fun k : Fin 4 ↦ x k ≠ 0).erase j := fun k hk ↦ by
        have hk' := (Finset.mem_filter.mp hk).2
        have hkl : k ≠ l := fun h ↦ hk' (by rw [h, hyl])
        exact Finset.mem_erase.mpr ⟨fun h ↦ hk' (by rw [h, hyj]),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_nz k hkl⟩⟩
      have hcard := Finset.card_le_card hsub
      have hj_mem : j ∈ Finset.univ.filter fun k : Fin 4 ↦ x k ≠ 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_nz j hjl⟩
      rw [Finset.card_erase_of_mem hj_mem] at hcard
      change hammingNorm y ≤ hammingNorm x - 1 at hcard; omega)
    rwa [hrest, add_zero] at hsumS
  have hh_le3 : ∀ x : Fin 4 → ZMod 2, hammingNorm x ≤ 3 → h x = 0 := fun x hx ↦ by
    rcases lt_or_eq_of_le hx with hlt | heq
    · exact hh_le2 x (by omega)
    · exact hh_three x heq
  have hh_four : ∀ x : Fin 4 → ZMod 2, hammingNorm x = 4 → h x = 0 := fun x hx ↦ by
    have hsum_all : ∑ y : Fin 4 → ZMod 2, h y = 0 := by
      simp only [h, add_assoc, Finset.sum_add_distrib, hzhat_sum, sum_fin4_Q_dot_eq_zero q b,
        add_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at hsum_all
    have hrest : ∑ y ∈ Finset.univ.erase x, h y = 0 := Finset.sum_eq_zero fun y hy ↦ hh_le3 y (by
      have hyx := Finset.ne_of_mem_erase hy
      have hx_nz : ∀ i : Fin 4, x i ≠ 0 := by
        by_contra hnone; push Not at hnone; obtain ⟨i, hi⟩ := hnone
        have hsub : (Finset.univ.filter fun k : Fin 4 ↦ x k ≠ 0) ⊆ Finset.univ.erase i :=
          fun k hk ↦ Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_filter.mp hk).2 (h ▸ hi),
            Finset.mem_univ _⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hc
        change hammingNorm x ≤ 3 at hc; omega
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hyx
      have hyj : y j = 0 := not_not.mp fun h ↦ hj (by
        rw [zmod2_ne_zero_iff.mp h, zmod2_ne_zero_iff.mp (hx_nz j)])
      have hsub : (Finset.univ.filter fun k : Fin 4 ↦ y k ≠ 0) ⊆ Finset.univ.erase j :=
        fun k hk ↦ Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_filter.mp hk).2 (h ▸ hyj),
          Finset.mem_univ _⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin] at hc
      exact hc)
    rwa [hrest, add_zero] at hsum_all
  have hh_all : ∀ x : Fin 4 → ZMod 2, h x = 0 := fun x ↦ by
    have hle : hammingNorm x ≤ 4 := by
      simpa [Fintype.card_fin] using hammingNorm_le_card_fintype (x := x)
    rcases lt_or_eq_of_le hle with h3 | h4
    · exact hh_le3 x (by omega)
    · exact hh_four x h4
  refine ⟨q, b, funext fun v ↦ ?_⟩
  have hv := hh_all v.1
  rw [show h v.1 = z v + Q_word q v + dotMap 4 b v by simp [h, hzhat_nz, Q_word]] at hv
  have h1 : ∀ a b c : ZMod 2, a + b + c = 0 → a = b + c := by decide
  exact h1 _ _ _ hv

private def zmod2OfBool (b : Bool) : ZMod 2 := if b then 1 else 0
private def boolOfZMod2 (x : ZMod 2) : Bool := decide (x ≠ 0)

private lemma zmod2OfBool_boolOfZMod2 (x : ZMod 2) : zmod2OfBool (boolOfZMod2 x) = x := by
  revert x; decide

private lemma zmod2OfBool_xor (a b : Bool) :
    zmod2OfBool (xor a b) = zmod2OfBool a + zmod2OfBool b := by
  cases a <;> cases b <;> decide

private lemma zmod2OfBool_and (a b : Bool) :
    zmod2OfBool (a && b) = zmod2OfBool a * zmod2OfBool b := by
  cases a <;> cases b <;> decide

private def natOfBits : ∀ {k : ℕ}, (Fin k → ZMod 2) → ℕ
  | 0, _ => 0
  | _ + 1, f => (if f 0 = 0 then 0 else 1) + 2 * natOfBits (fun i ↦ f i.succ)

private lemma natOfBits_lt {k : ℕ} (f : Fin k → ZMod 2) : natOfBits f < 2 ^ k := by
  induction k with
  | zero => simp [natOfBits]
  | succ k ih =>
    simp only [natOfBits, pow_succ']
    have := ih (fun i ↦ f i.succ); split_ifs <;> omega

private lemma testBit_natOfBits {k : ℕ} (f : Fin k → ZMod 2) (i : Fin k) :
    (natOfBits f).testBit i.1 = boolOfZMod2 (f i) := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [natOfBits, Fin.val_zero, Nat.testBit_zero, boolOfZMod2]
      rcases zmod2_eq_zero_or_one (f 0) with h | h <;> simp [h]
    · simp only [natOfBits, Fin.val_succ, Nat.testBit_succ]
      rw [add_comm _ (2 * _), Nat.mul_add_div (by decide : 0 < 2)]
      have hb : (if f 0 = 0 then 0 else 1) / 2 = 0 := by split_ifs <;> decide
      rw [hb, add_zero, ih]

private def bitsToFin (k m : ℕ) : Fin k → ZMod 2 := fun i ↦ zmod2OfBool (m.testBit i.1)

private lemma bitsToFin_natOfBits {k : ℕ} (f : Fin k → ZMod 2) : bitsToFin k (natOfBits f) = f :=
  funext fun i ↦ by simp [bitsToFin, testBit_natOfBits, zmod2OfBool_boolOfZMod2]

private lemma testBit_lt_eq_false {m j : ℕ} (hm : m < 2 ^ j) : m.testBit j = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hm]; decide

private lemma bitsToFin_injOn {k m n : ℕ} (hm : m < 2 ^ k) (hn : n < 2 ^ k)
    (h : bitsToFin k m = bitsToFin k n) : m = n :=
  Nat.eq_of_testBit_eq fun j ↦ by
    by_cases hj : j < k
    · have := congrFun h ⟨j, hj⟩
      simp only [bitsToFin, zmod2OfBool] at this
      cases hm' : m.testBit j <;> cases hn' : n.testBit j <;> simp_all
    · have hjk : k ≤ j := Nat.le_of_not_lt hj
      rw [testBit_lt_eq_false (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hjk)),
        testBit_lt_eq_false (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) hjk))]

private noncomputable def vec4Equiv : Fin 15 ≃ NonzeroBitVec 4 :=
  Equiv.ofBijective
    (fun k ↦ ⟨bitsToFin 4 (k.1 + 1), fun h0 ↦ by
      have heq : bitsToFin 4 (k.1 + 1) = bitsToFin 4 0 := by
        rw [h0]; ext i; simp [bitsToFin, zmod2OfBool]
      exact absurd (bitsToFin_injOn (by omega) (by decide) heq) (Nat.succ_ne_zero _)⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun k₁ k₂ heq ↦ Fin.ext (by
        have h := bitsToFin_injOn (by omega) (by omega) (congrArg Subtype.val heq); omega),
       by rw [Fintype.card_fin, card_nonzeroBitVec]; decide⟩)

private def qEvalB (m x : ℕ) : Bool :=
  xor (xor (xor (xor (xor
    (m.testBit 0 && x.testBit 0 && x.testBit 1)
    (m.testBit 1 && x.testBit 0 && x.testBit 2))
    (m.testBit 2 && x.testBit 0 && x.testBit 3))
    (m.testBit 3 && x.testBit 1 && x.testBit 2))
    (m.testBit 4 && x.testBit 1 && x.testBit 3))
    (m.testBit 5 && x.testBit 2 && x.testBit 3)

private def dotB (a x : ℕ) : Bool :=
  xor (xor (xor (a.testBit 0 && x.testBit 0) (a.testBit 1 && x.testBit 1))
    (a.testBit 2 && x.testBit 2)) (a.testBit 3 && x.testBit 3)

private def pfB (m : ℕ) : Bool :=
  xor (xor (m.testBit 0 && m.testBit 5) (m.testBit 1 && m.testBit 4))
    (m.testBit 2 && m.testBit 3)

private def countBitsAux (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => countBitsAux f n + if f (n + 1) then 1 else 0

private lemma countBitsAux_eq_sum (f : ℕ → Bool) (n : ℕ) :
    countBitsAux f n = ∑ k : Fin n, if f (k.1 + 1) then 1 else 0 := by
  induction n with
  | zero => simp [countBitsAux]
  | succ n ih => rw [countBitsAux, ih, Fin.sum_univ_castSucc]; simp

private lemma hammingNorm_zmod2OfBool_eq_countBitsAux (f : ℕ → Bool) :
    hammingNorm (fun v : NonzeroBitVec 4 ↦ zmod2OfBool (f ((vec4Equiv.symm v).1 + 1))) =
      countBitsAux f 15 := by
  have hfun : (fun v : NonzeroBitVec 4 ↦ zmod2OfBool (f ((vec4Equiv.symm v).1 + 1))) =
      (fun k : Fin 15 ↦ zmod2OfBool (f (k.1 + 1))) ∘ vec4Equiv.symm := rfl
  rw [hfun, vec4Equiv.symm.hammingNorm_comp, hammingNorm, Finset.card_filter, countBitsAux_eq_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by cases f (k.1 + 1) <;> decide

private lemma qEvalB_spec (m : ℕ) (k : Fin 15) :
    zmod2OfBool (qEvalB m (k.1 + 1)) = Q_word (bitsToFin 6 m) (vec4Equiv k) := by
  have hv : (vec4Equiv k).1 = bitsToFin 4 (k.1 + 1) := rfl
  simp only [qEvalB, zmod2OfBool_xor, zmod2OfBool_and, Q_word, Q_form, hv, bitsToFin,
    Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 from rfl,
    show (3 : Fin 6).1 = 3 from rfl, show (4 : Fin 6).1 = 4 from rfl,
    show (5 : Fin 6).1 = 5 from rfl]

private lemma dotB_spec (a : ℕ) (k : Fin 15) :
    zmod2OfBool (dotB a (k.1 + 1)) = dotMap 4 (bitsToFin 4 a) (vec4Equiv k) := by
  have hv : (vec4Equiv k).1 = bitsToFin 4 (k.1 + 1) := rfl
  simp only [dotB, zmod2OfBool_xor, zmod2OfBool_and, dotMap_apply, dotProduct, Fin.sum_univ_four,
    hv, bitsToFin, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 from rfl]

private lemma pfB_spec (m : ℕ) : zmod2OfBool (pfB m) = pf (bitsToFin 6 m) := by
  simp only [pfB, zmod2OfBool_xor, zmod2OfBool_and, pf, bitsToFin,
    Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 6).1 = 3 from rfl,
    show (4 : Fin 6).1 = 4 from rfl, show (5 : Fin 6).1 = 5 from rfl]

private lemma check_rm24_weights_bool :
    ((List.range 64).all fun m ↦ pfB m || !(List.range 16).all fun a ↦
      let w := countBitsAux (fun x ↦ xor (qEvalB m x) (dotB a x)) 15
      w == 6 || w == 10) = true := by decide

private lemma check_rm24_pf0_bool :
    ((List.range 64).all fun m ↦ (m == 0) || pfB m || (List.range 16).any fun a ↦
      countBitsAux (fun x ↦ xor true (xor (qEvalB m x) (dotB a x))) 15 == 3) = true := by decide

private lemma pf_eq_one_of_coset_weights_six_ten {q : Fin 6 → ZMod 2}
    (hq : ∀ a : Fin 4 → ZMod 2,
      hammingNorm (Q_word q + dotMap 4 a) = 6 ∨ hammingNorm (Q_word q + dotMap 4 a) = 10) :
    pf q = 1 := by
  let m := natOfBits q
  have hm_lt : m < 64 := natOfBits_lt q
  have hq_eq : q = bitsToFin 6 m := (bitsToFin_natOfBits q).symm
  have hcheck := List.all_eq_true.mp check_rm24_weights_bool m (List.mem_range.mpr hm_lt)
  have hall : ((List.range 16).all fun a ↦
      let w := countBitsAux (fun x ↦ xor (qEvalB m x) (dotB a x)) 15
      w == 6 || w == 10) = true := by
    rw [List.all_eq_true]; intro a ha
    have hwt : countBitsAux (fun x ↦ xor (qEvalB m x) (dotB a x)) 15 =
        hammingNorm (Q_word q + dotMap 4 (bitsToFin 4 a)) := by
      rw [← hammingNorm_zmod2OfBool_eq_countBitsAux]; congr 1; ext v
      let k := vec4Equiv.symm v
      have hv : v = vec4Equiv k := (vec4Equiv.apply_symm_apply v).symm
      rw [zmod2OfBool_xor, qEvalB_spec m k, dotB_spec a k, ← hq_eq, ← hv]; rfl
    rcases hq (bitsToFin 4 a) with h6 | h10
    · simp [hwt, h6]
    · simp [hwt, h10]
  rw [hall, Bool.not_true, Bool.or_false] at hcheck
  rw [hq_eq, ← pfB_spec, hcheck]; rfl

private lemma exists_weight_three_of_ne_zero_of_pf_eq_zero {q : Fin 6 → ZMod 2}
    (hq0 : q ≠ 0) (hpf : pf q = 0) :
    ∃ a : Fin 4 → ZMod 2, hammingNorm (1 + Q_word q + dotMap 4 a) = 3 := by
  let m := natOfBits q
  have hm_lt : m < 64 := natOfBits_lt q
  have hq_eq : q = bitsToFin 6 m := (bitsToFin_natOfBits q).symm
  have hm0 : m ≠ 0 := fun h0 ↦ hq0 (by rw [hq_eq, h0]; ext i; simp [bitsToFin, zmod2OfBool])
  have hpfB : pfB m = false := by
    by_cases h : pfB m = false
    · exact h
    · exfalso
      have h1 := pfB_spec m
      cases hpf' : pfB m with
      | false => exact absurd hpf' h
      | true =>
        simp only [hpf', zmod2OfBool, ↓reduceIte] at h1
        rw [← hq_eq, hpf] at h1
        exact absurd h1 (by decide)
  have hcheck := List.all_eq_true.mp check_rm24_pf0_bool m (List.mem_range.mpr hm_lt)
  rw [show (m == 0) = false from beq_false_of_ne hm0, hpfB, Bool.or_false, Bool.false_or,
    List.any_eq_true] at hcheck
  obtain ⟨a, _, ha3⟩ := hcheck
  refine ⟨bitsToFin 4 a, ?_⟩
  rw [← beq_iff_eq.mp ha3, ← hammingNorm_zmod2OfBool_eq_countBitsAux]; congr 1; ext v
  let k := vec4Equiv.symm v
  have hv : v = vec4Equiv k := (vec4Equiv.apply_symm_apply v).symm
  rw [zmod2OfBool_xor, zmod2OfBool_xor, qEvalB_spec m k, dotB_spec a k, ← hq_eq, ← hv]
  simp only [zmod2OfBool, ↓reduceIte, Pi.add_apply, Pi.one_apply, add_assoc]

/-- **Section 6 / Example 6.11 (`arXiv:2510.22259v1`)**: There is no `[21, 12, ≥ 6]` binary
linear code. -/
theorem not_exists_binaryLinearCode_21_12_six :
    ¬ ∃ D : LinearCode (ZMod 2) (Fin 21),
      Module.finrank (ZMod 2) D = 12 ∧
      6 ≤ (D : Set (Fin 21 → ZMod 2)).hammingMinDist := by
  rintro ⟨D, hdim, hd6⟩
  obtain ⟨c, hcD, hc0, hcwt, e, hR⟩ := exists_residual_equiv D hdim hd6
  have h1 := one_mem_euclideanDual_of_residual_hamming hcD hcwt hd6 e hR
  have hB_zero : ∀ b, 1 ≤ b → b ≤ 5 →
      (D.euclideanDual : Set (Fin 21 → ZMod 2)).weightDistribution b = 0 :=
    fun _ hb1 hb5 ↦ weightDistribution_euclideanDual_eq_zero_of_one_le_le_five D hdim hd6 hb1 hb5
  have hmac := macWilliams_linear_relation D hdim hd6 h1 hB_zero
  obtain ⟨c', ⟨a_sum, hsum⟩, hc0_range, hpairs⟩ :=
    exists_five_odd_cosets D hdim hd6 hcD hc0 hcwt e hR h1 hB_zero hmac
  have hc_sum_four : ∀ i : Fin 4, ∀ a : Fin 4 → ZMod 2,
      hammingNorm ((c' 0 + c' i.succ) + dotMap 4 a) = 6 ∨
        hammingNorm ((c' 0 + c' i.succ) + dotMap 4 a) = 10 :=
    fun i a ↦ hpairs 0 i.succ (Fin.succ_ne_zero i).symm a
  obtain ⟨q1, b1, hq1⟩ := coset_weights_six_ten_mem_Q (c' 0 + c' 1) (hc_sum_four 0)
  obtain ⟨q2, b2, hq2⟩ := coset_weights_six_ten_mem_Q (c' 0 + c' 2) (hc_sum_four 1)
  obtain ⟨q3, b3, hq3⟩ := coset_weights_six_ten_mem_Q (c' 0 + c' 3) (hc_sum_four 2)
  obtain ⟨q4, b4, hq4⟩ := coset_weights_six_ten_mem_Q (c' 0 + c' 4) (hc_sum_four 3)
  have hpf_pair : ∀ {i j : Fin 5} {qi qj : Fin 6 → ZMod 2} {bi bj : Fin 4 → ZMod 2},
      i ≠ j → c' 0 + c' i = Q_word qi + dotMap 4 bi → c' 0 + c' j = Q_word qj + dotMap 4 bj →
      pf (qi + qj) = 1 := fun {i j qi qj bi bj} hij hi hj ↦ by
    refine pf_eq_one_of_coset_weights_six_ten fun a ↦ ?_
    have hword : Q_word (qi + qj) + dotMap 4 a = (c' i + c' j) + dotMap 4 (a + bi + bj) := by
      have hadd : Q_word (qi + qj) + dotMap 4 (bi + bj) = c' i + c' j := by
        have hsum_ij := congrArg₂ (· + ·) hi hj
        have hz2 : ∀ x y z : ZMod 2, (x + y) + (x + z) = y + z := by decide
        have hL : (c' 0 + c' i) + (c' 0 + c' j) = c' i + c' j :=
          funext fun v ↦ hz2 (c' 0 v) (c' i v) (c' j v)
        have hR' : (Q_word qi + dotMap 4 bi) + (Q_word qj + dotMap 4 bj) =
            Q_word (qi + qj) + dotMap 4 (bi + bj) := by
          rw [Q_word_add, map_add]; ext v; simp [Pi.add_apply]; ring
        rw [hL, hR'] at hsum_ij; exact hsum_ij.symm
      rw [← hadd, map_add, map_add]; ext v
      simp only [Pi.add_apply, dotMap_apply, add_dotProduct]
      have hz2 : ∀ x y z w : ZMod 2, x + y = (x + (z + w)) + ((y + z) + w) := by decide
      exact hz2 (Q_word (qi + qj) v) (a ⬝ᵥ v.1) (bi ⬝ᵥ v.1) (bj ⬝ᵥ v.1)
    rw [hword]; exact hpairs i j hij (a + bi + bj)
  let q₀ := q1 + q2 + q3 + q4
  let b₀ := b1 + b2 + b3 + b4
  have hpf0 : pf q₀ = 0 := by
    rw [show pf q₀ = pf (q1 + q2) + pf (q1 + q3) + pf (q1 + q4) +
        pf (q2 + q3) + pf (q2 + q4) + pf (q3 + q4) from pf_add_four q1 q2 q3 q4,
      hpf_pair (by decide) hq1 hq2, hpf_pair (by decide) hq1 hq3, hpf_pair (by decide) hq1 hq4,
      hpf_pair (by decide) hq2 hq3, hpf_pair (by decide) hq2 hq4, hpf_pair (by decide) hq3 hq4]
    decide
  have hcoset0 : c' 0 + dotMap 4 (a_sum + b₀) = 1 + Q_word q₀ := by
    have hz4 : ∀ x y z w u : ZMod 2,
        (x + y) + (x + z) + (x + w) + (x + u) = x + (x + y + z + w + u) := by decide
    have hL : (c' 0 + c' 1) + (c' 0 + c' 2) + (c' 0 + c' 3) + (c' 0 + c' 4) =
        c' 0 + ∑ k : Fin 5, c' k := by
      rw [Fin.sum_univ_five]
      exact funext fun v ↦ hz4 (c' 0 v) (c' 1 v) (c' 2 v) (c' 3 v) (c' 4 v)
    have hR' : (Q_word q1 + dotMap 4 b1) + (Q_word q2 + dotMap 4 b2) +
        (Q_word q3 + dotMap 4 b3) + (Q_word q4 + dotMap 4 b4) =
        Q_word q₀ + dotMap 4 b₀ := by
      simp only [q₀, b₀, Q_word_add, map_add]; ext v; simp [Pi.add_apply]; ring
    have heq := congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) hq1 hq2) hq3) hq4
    rw [hL, hR', hsum] at heq
    have hzsol : ∀ c q a b : ZMod 2, c + (1 + a) = q + b → c + (a + b) = 1 + q := by decide
    ext v; have hv := congrFun heq v; simp only [Pi.add_apply, Pi.one_apply, map_add] at hv ⊢
    exact hzsol (c' 0 v) (Q_word q₀ v) (dotMap 4 a_sum v) (dotMap 4 b₀ v) hv
  by_cases hq0_zero : q₀ = 0
  · have hQ0 : Q_word q₀ = 0 := by rw [hq0_zero]; ext v; simp [Q_word, Q_form]
    have hc15 : hammingNorm (c' 0 + dotMap 4 (a_sum + b₀)) = 15 := by
      rw [hcoset0, hQ0, add_zero, hammingNorm, show (Finset.univ.filter fun v : NonzeroBitVec 4 ↦
        (1 : NonzeroBitVec 4 → ZMod 2) v ≠ 0) = Finset.univ by ext v; simp, Finset.card_univ,
        card_nonzeroBitVec]; decide
    have := (hc0_range (a_sum + b₀)).2; omega
  · obtain ⟨a', ha'⟩ := exists_weight_three_of_ne_zero_of_pf_eq_zero hq0_zero hpf0
    have heq' : 1 + Q_word q₀ + dotMap 4 a' = c' 0 + dotMap 4 (a_sum + b₀ + a') := by
      rw [← hcoset0, map_add]; ext v; simp [Pi.add_apply]; ring
    rw [heq'] at ha'
    have := (hc0_range (a_sum + b₀ + a')).1; omega

/-- Every `[21, 12, 5]_2` binary linear code is distance-optimal. -/
theorem isDistanceOptimal_of_21_12_5 {ι : Type*} [Fintype ι] (C : LinearCode (ZMod 2) ι)
    (hlen : Fintype.card ι = 21) (hdim : Module.finrank (ZMod 2) C = 12)
    (hd : (C : Set (ι → ZMod 2)).hammingMinDist = 5) : IsDistanceOptimal C := by
  rw [isDistanceOptimal_iff_fin, hlen, hdim, hd]
  intro D hdimD
  by_contra hlt
  push Not at hlt
  exact not_exists_binaryLinearCode_21_12_six ⟨D, hdimD, Nat.succ_le_of_lt hlt⟩

end RM24AndMain

end Papers.arxiv_2510_22259
