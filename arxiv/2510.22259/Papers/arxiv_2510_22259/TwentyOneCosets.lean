module

public import Papers.arxiv_2510_22259.TwentyOneResidual

import PaperLib.InformationTheory.Coding.BinaryHamming
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.Duality
import TauCeti.InformationTheory.Coding.Weight.Enumerator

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
# `[21, 12, 5]_2` Optimality Part II: Coordinate Split and Five Odd Cosets

This module implements Stage 5 of the `[21, 12, 5]_2` distance-optimality proof (Section 6 /
Example 6.11 of `arXiv:2510.22259v1`): restricting `D^⊥` onto the `6`-coordinate support `Zᶜ`
of the weight-6 codeword `c`, computing first and second coset moments on `NonzeroBitVec 4`,
splitting the `21 * B_6 + 5 * B_7 + B_{10} = 120` identity over weight-2 even-weight patterns in
`Zᶜ`, and extracting `5` odd coset representatives `c' k` summing to `1 + dotMap 4 a` whose
pairwise sums have coset weights `{6, 10}`.
-/

public section

namespace Papers.arxiv_2510_22259

open Finset TauCeti

section SplitCosets

private lemma coset_moments_on_nonzeroBitVec (z : NonzeroBitVec 4 → ZMod 2) :
    (∑ a : Fin 4 → ZMod 2, (hammingNorm (z + dotMap 4 a) : ℤ) = 120) ∧
      (∑ a : Fin 4 → ZMod 2, (hammingNorm (z + dotMap 4 a) : ℤ) ^ 2 = 960) := by
  classical
  let f : NonzeroBitVec 4 → (Fin 4 → ZMod 2) → ℤ := fun v a ↦
    if z v + a ⬝ᵥ v.1 ≠ 0 then 1 else 0
  have hwt (a : Fin 4 → ZMod 2) : (hammingNorm (z + dotMap 4 a) : ℤ) =
      ∑ v : NonzeroBitVec 4, f v a := by
    rw [hammingNorm, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by dsimp only [f]; split_ifs <;> simp_all
  have hflip_half (v : NonzeroBitVec 4) (S : Finset (Fin 4 → ZMod 2)) (i₀ : Fin 4)
      (hi₀ : v.1 i₀ ≠ 0) (hS : ∀ a : Fin 4 → ZMod 2, a ∈ S ↔ a + Pi.single i₀ 1 ∈ S) :
      (S.filter fun a ↦ z v + a ⬝ᵥ v.1 ≠ 0).card * 2 = S.card :=
    have h2 : ∀ p q : ZMod 2, p + (q + 1) ≠ 0 ↔ ¬ p + q ≠ 0 := by decide
    card_filter_half_of_involution S (fun a ↦ z v + a ⬝ᵥ v.1 ≠ 0) (fun a ↦ a + Pi.single i₀ 1)
      (fun a ↦ by ext j; simp [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero]) hS
      (fun a ↦ by
        rw [add_dotProduct, single_dotProduct, one_mul, zmod2_ne_zero_iff.mp hi₀]; exact h2 _ _)
  have h1 (v : NonzeroBitVec 4) : ∑ a : Fin 4 → ZMod 2, f v a = 8 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp v.2
    have h := hflip_half v Finset.univ i₀ hi₀ (fun _ ↦ by simp)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card] at h
    have h8 : (Finset.univ.filter fun a : Fin 4 → ZMod 2 ↦ z v + a ⬝ᵥ v.1 ≠ 0).card = 8 := by
      omega
    simp only [f, Finset.sum_boole]; exact_mod_cast h8
  have h2 (v₁ v₂ : NonzeroBitVec 4) (hne : v₁ ≠ v₂) :
      ∑ a : Fin 4 → ZMod 2, f v₁ a * f v₂ a = 4 := by
    have hpair : ∀ (u w : NonzeroBitVec 4) (i : Fin 4), u.1 i ≠ 0 → w.1 i = 0 →
        (Finset.univ.filter fun a : Fin 4 → ZMod 2 ↦
          z u + a ⬝ᵥ u.1 ≠ 0 ∧ z w + a ⬝ᵥ w.1 ≠ 0).card = 4 := by
      intro u w i hui hwi
      let Sw := Finset.univ.filter fun a : Fin 4 → ZMod 2 ↦ z w + a ⬝ᵥ w.1 ≠ 0
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp w.2
      have hSw : Sw.card = 8 := by
        have h := hflip_half w Finset.univ j₀ hj₀ (fun _ ↦ by simp)
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card] at h
        change Sw.card * 2 = 16 at h; omega
      have hhalf := hflip_half u Sw i hui fun a ↦ by
        simp only [Sw, Finset.mem_filter, Finset.mem_univ, true_and]
        have hadd : (a + Pi.single i 1) ⬝ᵥ w.1 = a ⬝ᵥ w.1 := by
          rw [add_dotProduct, single_dotProduct, hwi, one_mul, add_zero]
        rw [hadd]
      rw [hSw] at hhalf
      have heq : (Finset.univ.filter fun a : Fin 4 → ZMod 2 ↦
          z u + a ⬝ᵥ u.1 ≠ 0 ∧ z w + a ⬝ᵥ w.1 ≠ 0) =
          Sw.filter (fun a ↦ z u + a ⬝ᵥ u.1 ≠ 0) := by ext a; simp [Sw, and_comm]
      rw [heq]; omega
    have hcard4 : (Finset.univ.filter fun a : Fin 4 → ZMod 2 ↦
        z v₁ + a ⬝ᵥ v₁.1 ≠ 0 ∧ z v₂ + a ⬝ᵥ v₂.1 ≠ 0).card = 4 := by
      by_cases hex : ∃ i : Fin 4, v₁.1 i ≠ 0 ∧ v₂.1 i = 0
      · obtain ⟨i, hi1, hi2⟩ := hex; exact hpair v₁ v₂ i hi1 hi2
      · push Not at hex
        obtain ⟨i, hi⟩ : ∃ i : Fin 4, v₁.1 i = 0 ∧ v₂.1 i ≠ 0 := by
          by_contra hnone; push Not at hnone
          exact hne (NonzeroBitVec.ext (funext fun i ↦ by
            rcases zmod2_eq_zero_or_one (v₁.1 i) with h1' | h1' <;>
              rcases zmod2_eq_zero_or_one (v₂.1 i) with h2' | h2' <;> simp_all))
        simpa [and_comm] using hpair v₂ v₁ i hi.2 hi.1
    have hcard4z : ((Finset.univ.filter fun a : Fin 4 → ZMod 2 ↦
        z v₁ + a ⬝ᵥ v₁.1 ≠ 0 ∧ z v₂ + a ⬝ᵥ v₂.1 ≠ 0).card : ℤ) = 4 := by
      exact_mod_cast hcard4
    conv_rhs => rw [← hcard4z, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; dsimp only [f]; split_ifs <;> simp_all
  refine ⟨?_, ?_⟩
  · simp_rw [hwt]; rw [Finset.sum_comm]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, card_nonzeroBitVec, nsmul_eq_mul]; decide
  · simp_rw [hwt, sq, Finset.sum_mul_sum]; rw [Finset.sum_comm]
    have hcomm : (∑ v₁ : NonzeroBitVec 4, ∑ a : Fin 4 → ZMod 2, ∑ v₂ : NonzeroBitVec 4,
          f v₁ a * f v₂ a) =
        ∑ v₁ : NonzeroBitVec 4, ∑ v₂ : NonzeroBitVec 4, ∑ a : Fin 4 → ZMod 2,
          f v₁ a * f v₂ a := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hcomm]
    have hdiag : ∀ v : NonzeroBitVec 4, ∑ a : Fin 4 → ZMod 2, f v a * f v a = 8 := fun v ↦ by
      simp_rw [show ∀ a, f v a * f v a = f v a from fun a ↦ by dsimp only [f]; split_ifs <;> simp]
      exact h1 v
    calc ∑ v₁ : NonzeroBitVec 4, ∑ v₂ : NonzeroBitVec 4, ∑ a : Fin 4 → ZMod 2, f v₁ a * f v₂ a
        = ∑ _v₁ : NonzeroBitVec 4, (8 + 14 * 4 : ℤ) :=
          Finset.sum_congr rfl fun v₁ _ ↦ by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₁), hdiag v₁]
            congr 1
            have herase : ∑ v₂ ∈ Finset.univ.erase v₁,
                  ∑ a : Fin 4 → ZMod 2, f v₁ a * f v₂ a =
                ∑ _v₂ ∈ Finset.univ.erase v₁, (4 : ℤ) :=
              Finset.sum_congr rfl fun v₂ hv₂ ↦ h2 v₁ v₂ (Finset.ne_of_mem_erase hv₂).symm
            rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v₁),
              Finset.card_univ, card_nonzeroBitVec]; norm_num
      _ = 960 := by simp [card_nonzeroBitVec]

private lemma odd_coset_lower_bound {z : NonzeroBitVec 4 → ZMod 2}
    (hodd : ∀ a : Fin 4 → ZMod 2, Odd (hammingNorm (z + dotMap 4 a)))
    (hrange : ∀ a : Fin 4 → ZMod 2,
      4 ≤ hammingNorm (z + dotMap 4 a) ∧ hammingNorm (z + dotMap 4 a) ≤ 13) :
    24 ≤ 21 * (Finset.univ.filter fun a : Fin 4 → ZMod 2 ↦
        hammingNorm (z + dotMap 4 a) = 13).card +
      5 * (Finset.univ.filter fun a : Fin 4 → ZMod 2 ↦
        hammingNorm (z + dotMap 4 a) = 5).card +
      (Finset.univ.filter fun a : Fin 4 → ZMod 2 ↦
        hammingNorm (z + dotMap 4 a) = 9).card := by
  classical
  have ⟨hm1, hm2⟩ := coset_moments_on_nonzeroBitVec z
  let n : ℕ → ℕ := fun k ↦
    (Finset.univ.filter fun a : Fin 4 → ZMod 2 ↦ hammingNorm (z + dotMap 4 a) = k).card
  have hpoly_sum : ∑ a : Fin 4 → ZMod 2,
      (3 * (hammingNorm (z + dotMap 4 a) : ℤ) ^ 2 -
        46 * (hammingNorm (z + dotMap 4 a) : ℤ) + 175) = 160 := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hm1, hm2,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      nsmul_eq_mul]; norm_num
  have hterm : ∀ a : Fin 4 → ZMod 2,
      3 * (hammingNorm (z + dotMap 4 a) : ℤ) ^ 2 -
        46 * (hammingNorm (z + dotMap 4 a) : ℤ) + 175 =
      20 * (if hammingNorm (z + dotMap 4 a) = 5 then 1 else 0) +
        4 * (if hammingNorm (z + dotMap 4 a) = 9 then 1 else 0) +
        32 * (if hammingNorm (z + dotMap 4 a) = 11 then 1 else 0) +
        84 * (if hammingNorm (z + dotMap 4 a) = 13 then 1 else 0) := fun a ↦ by
    obtain ⟨hlo, hhi⟩ := hrange a; obtain ⟨k, hk⟩ := hodd a
    set w := hammingNorm (z + dotMap 4 a)
    have hcases : w = 5 ∨ w = 7 ∨ w = 9 ∨ w = 11 ∨ w = 13 := by omega
    rcases hcases with h | h | h | h | h <;> simp [h]
  rw [Finset.sum_congr rfl fun a _ ↦ hterm a] at hpoly_sum
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole] at hpoly_sum
  have hn11_le : n 11 ≤ 2 := by
    by_contra hge
    let S11 := Finset.univ.filter fun a : Fin 4 → ZMod 2 ↦ hammingNorm (z + dotMap 4 a) = 11
    have hS11_ge : 3 ≤ S11.card := by dsimp only [S11, n] at *; omega
    obtain ⟨a₁, ha₁⟩ := Finset.card_pos.mp (by omega : 0 < S11.card)
    obtain ⟨a₂, ha₂⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha₁]; omega)
    obtain ⟨a₃, ha₃⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem ha₂, Finset.card_erase_of_mem ha₁]; omega)
    have h12 : a₁ ≠ a₂ := (Finset.ne_of_mem_erase ha₂).symm
    have h13 : a₁ ≠ a₃ := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha₃)).symm
    have h23 : a₂ ≠ a₃ := (Finset.ne_of_mem_erase ha₃).symm
    let x₁ := z + dotMap 4 a₁; let x₂ := z + dotMap 4 a₂; let x₃ := z + dotMap 4 a₃
    have hw1 : hammingNorm x₁ = 11 := (Finset.mem_filter.mp ha₁).2
    have hw2 : hammingNorm x₂ = 11 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha₂)).2
    have hw3 : hammingNorm x₃ = 11 :=
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha₃))).2
    have hdiff_wt : ∀ {b c : Fin 4 → ZMod 2}, b ≠ c →
        hammingNorm ((z + dotMap 4 b) + (z + dotMap 4 c)) = 8 := fun {b c} hbc ↦ by
      have heq : (z + dotMap 4 b) + (z + dotMap 4 c) = dotMap 4 (b + c) := by
        ext v; simp only [Pi.add_apply, dotMap_apply, add_dotProduct]
        ring_nf; simp [CharTwo.two_eq_zero]
      rw [heq]; exact hammingNorm_dotMap (m := 4) (by decide) fun h0 ↦ hbc (by
        ext i; have hi := congrFun h0 i
        rcases zmod2_eq_zero_or_one (b i) with h1 | h1 <;>
          rcases zmod2_eq_zero_or_one (c i) with h2 | h2 <;> simp_all)
    have hZcard : ∀ x : NonzeroBitVec 4 → ZMod 2, hammingNorm x = 11 →
        (Finset.univ.filter fun v : NonzeroBitVec 4 ↦ x v = 0).card = 4 := fun x hx ↦ by
      have hs := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (NonzeroBitVec 4))) (p := fun v ↦ x v = 0)
      rw [Finset.card_univ, card_nonzeroBitVec] at hs; change _ + hammingNorm x = 15 at hs; omega
    have hZ_disj : ∀ {u w : NonzeroBitVec 4 → ZMod 2},
        hammingNorm u = 11 → hammingNorm w = 11 → hammingNorm (u + w) = 8 →
        Disjoint (Finset.univ.filter fun v : NonzeroBitVec 4 ↦ u v = 0)
          (Finset.univ.filter fun v : NonzeroBitVec 4 ↦ w v = 0) := fun {u w} hu hw huw ↦ by
      rw [Finset.disjoint_left]; intro v hvu hvw
      have hinter := hammingNorm_add_add_two_mul_card_support_inter u w
      have hcu := Finset.card_union_add_card_inter
        (Finset.univ.filter fun t : NonzeroBitVec 4 ↦ u t ≠ 0)
        (Finset.univ.filter fun t : NonzeroBitVec 4 ↦ w t ≠ 0)
      have h2 : Finset.univ.filter (fun t : NonzeroBitVec 4 ↦ u t ≠ 0) ∩
          Finset.univ.filter (fun t ↦ w t ≠ 0) =
          Finset.univ.filter (fun t ↦ u t ≠ 0 ∧ w t ≠ 0) := by ext t; simp
      have hcard_u : (Finset.univ.filter (fun t : NonzeroBitVec 4 ↦ u t ≠ 0) ∪
          Finset.univ.filter (fun t ↦ w t ≠ 0)).card = 15 := by
        change _ + _ = hammingNorm u + hammingNorm w at hcu; rw [h2] at hcu; omega
      have hmem := (Finset.eq_univ_of_card _ (by rw [card_nonzeroBitVec]; exact hcard_u)) ▸
        Finset.mem_univ v
      rcases Finset.mem_union.mp hmem with h | h
      · exact (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp hvu).2
      · exact (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp hvw).2
    let Z1 := Finset.univ.filter fun v : NonzeroBitVec 4 ↦ x₁ v = 0
    let Z2 := Finset.univ.filter fun v : NonzeroBitVec 4 ↦ x₂ v = 0
    let Z3 := Finset.univ.filter fun v : NonzeroBitVec 4 ↦ x₃ v = 0
    have hd12 : Disjoint Z1 Z2 := hZ_disj hw1 hw2 (hdiff_wt h12)
    have hd13 : Disjoint Z1 Z3 := hZ_disj hw1 hw3 (hdiff_wt h13)
    have hd23 : Disjoint Z2 Z3 := hZ_disj hw2 hw3 (hdiff_wt h23)
    let xsum := x₁ + x₂ + x₃
    have hxsum_mem : xsum = z + dotMap 4 (a₁ + a₂ + a₃) := by
      ext v; simp only [xsum, x₁, x₂, x₃, Pi.add_apply, dotMap_apply, add_dotProduct]
      have hz3 : ∀ t a b c : ZMod 2, (t + a) + (t + b) + (t + c) = t + (a + b + c) := by decide
      exact hz3 (z v) (a₁ ⬝ᵥ v.1) (a₂ ⬝ᵥ v.1) (a₃ ⬝ᵥ v.1)
    have hvan : ∀ v ∈ Z1 ∪ Z2 ∪ Z3, xsum v = 0 := fun v hv ↦ by
      have h1_not : ∀ {Zx : Finset (NonzeroBitVec 4)} {x' : NonzeroBitVec 4 → ZMod 2},
          Zx = Finset.univ.filter (fun t : NonzeroBitVec 4 ↦ x' t = 0) →
          v ∉ Zx → x' v = 1 := fun hZ hnm ↦ zmod2_ne_zero_iff.mp fun h0 ↦
        hnm (hZ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
      have hz01 : ∀ a b c : ZMod 2,
          (a = 0 ∧ b = 1 ∧ c = 1) ∨ (a = 1 ∧ b = 0 ∧ c = 1) ∨ (a = 1 ∧ b = 1 ∧ c = 0) →
          a + b + c = 0 := by decide
      apply hz01
      rcases Finset.mem_union.mp hv with hv12 | hv3
      · rcases Finset.mem_union.mp hv12 with hv1 | hv2
        · exact Or.inl ⟨(Finset.mem_filter.mp hv1).2,
            h1_not rfl (Finset.disjoint_left.mp hd12 hv1),
            h1_not rfl (Finset.disjoint_left.mp hd13 hv1)⟩
        · exact Or.inr (Or.inl ⟨h1_not rfl (Finset.disjoint_right.mp hd12 hv2),
            (Finset.mem_filter.mp hv2).2, h1_not rfl (Finset.disjoint_left.mp hd23 hv2)⟩)
      · exact Or.inr (Or.inr ⟨h1_not rfl (Finset.disjoint_right.mp hd13 hv3),
          h1_not rfl (Finset.disjoint_right.mp hd23 hv3), (Finset.mem_filter.mp hv3).2⟩)
    have hcard_union : (Z1 ∪ Z2 ∪ Z3).card = 12 := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
        Finset.card_union_of_disjoint hd12, hZcard x₁ hw1, hZcard x₂ hw2, hZcard x₃ hw3]
    have hsub : (Finset.univ.filter fun v : NonzeroBitVec 4 ↦ xsum v ≠ 0) ⊆ (Z1 ∪ Z2 ∪ Z3)ᶜ :=
      fun v hv ↦ Finset.mem_compl.mpr fun hm ↦ (Finset.mem_filter.mp hv).2 (hvan v hm)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_compl, card_nonzeroBitVec, hcard_union] at hle
    have h4 := (hrange (a₁ + a₂ + a₃)).1
    rw [← hxsum_mem] at h4; change hammingNorm xsum ≤ 3 at hle; omega
  change 20 * (n 5 : ℤ) + 4 * (n 9 : ℤ) + 32 * (n 11 : ℤ) + 84 * (n 13 : ℤ) = 160 at hpoly_sum
  have hbound : 24 ≤ 21 * n 13 + 5 * n 5 + n 9 := by omega
  exact hbound

private lemma card_s2_odd_eq {P : Type*} [Fintype P]
    [Fintype (singleParityCheckCode (ZMod 2) P)] (v : P → ZMod 2) :
    (Finset.univ.filter fun u : singleParityCheckCode (ZMod 2) P ↦
        hammingNorm u.1 = 2 ∧ v ⬝ᵥ u.1 = 1).card =
      (Finset.univ.filter fun p : P ↦ v p ≠ 0).card *
        (Finset.univ.filter fun p : P ↦ v p = 0).card := by
  classical
  let Pv := Finset.univ.filter fun p : P ↦ v p ≠ 0
  let PvC := Finset.univ.filter fun p : P ↦ v p = 0
  symm; rw [← Finset.card_product]
  refine Finset.card_bij
    (fun pq _ ↦ (⟨(Pi.single pq.1 (1 : ZMod 2) : P → ZMod 2) + Pi.single pq.2 (1 : ZMod 2), by
      rw [mem_singleParityCheckCode]
      simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
        Finset.mem_univ, ↓reduceIte]
      decide⟩ : singleParityCheckCode (ZMod 2) P))
    (fun pq hpq ↦ by
      obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
      have hp_ne : v pq.1 ≠ 0 := (Finset.mem_filter.mp hp).2
      have hq0 : v pq.2 = 0 := (Finset.mem_filter.mp hq).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hammingNorm_single_add_single (fun heq ↦ hp_ne (heq ▸ hq0)), ?_⟩
      rw [dotProduct_add, dotProduct_single, dotProduct_single, mul_one, mul_one,
        zmod2_ne_zero_iff.mp hp_ne, hq0, add_zero])
    (fun pq₁ hpq₁ pq₂ hpq₂ heq ↦ by
      obtain ⟨hp₁, hq₁⟩ := Finset.mem_product.mp hpq₁
      obtain ⟨hp₂, hq₂⟩ := Finset.mem_product.mp hpq₂
      have hv1 := (Finset.mem_filter.mp hp₁).2; have hv2 := (Finset.mem_filter.mp hp₂).2
      have hq10 := (Finset.mem_filter.mp hq₁).2; have hq20 := (Finset.mem_filter.mp hq₂).2
      have hfun := congrArg Subtype.val heq
      have hpq1_ne : pq₁.1 ≠ pq₁.2 := fun h ↦ hv1 (h ▸ hq10)
      have h1p : pq₁.1 = pq₂.1 := by
        have hval := congrFun hfun pq₁.1
        change (Pi.single pq₁.1 (1 : ZMod 2) : P → ZMod 2) pq₁.1 +
            (Pi.single pq₁.2 (1 : ZMod 2) : P → ZMod 2) pq₁.1 =
          (Pi.single pq₂.1 (1 : ZMod 2) : P → ZMod 2) pq₁.1 +
            (Pi.single pq₂.2 (1 : ZMod 2) : P → ZMod 2) pq₁.1 at hval
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hpq1_ne, add_zero] at hval
        by_cases h12 : pq₁.1 = pq₂.1
        · exact h12
        · have h1q : pq₁.1 ≠ pq₂.2 := fun h ↦ hv1 (h ▸ hq20)
          simp [h12, h1q] at hval
      have h2q : pq₁.2 = pq₂.2 := by
        have hval := congrFun hfun pq₁.2
        change (Pi.single pq₁.1 (1 : ZMod 2) : P → ZMod 2) pq₁.2 +
            (Pi.single pq₁.2 (1 : ZMod 2) : P → ZMod 2) pq₁.2 =
          (Pi.single pq₂.1 (1 : ZMod 2) : P → ZMod 2) pq₁.2 +
            (Pi.single pq₂.2 (1 : ZMod 2) : P → ZMod 2) pq₁.2 at hval
        rw [Pi.single_eq_of_ne hpq1_ne.symm, Pi.single_eq_same, zero_add] at hval
        have h2p : pq₁.2 ≠ pq₂.1 := fun h ↦ hv2 (h ▸ hq10)
        by_cases h22 : pq₁.2 = pq₂.2
        · exact h22
        · simp [h2p, h22] at hval
      exact Prod.ext h1p h2q)
    (fun u hu ↦ by
      obtain ⟨hu2, huL⟩ := (Finset.mem_filter.mp hu).2
      obtain ⟨p₁, p₂, hp12, hu_eq⟩ := eq_single_add_single_of_hammingNorm_eq_two hu2
      have hdot : v p₁ + v p₂ = 1 := by
        rw [← huL, hu_eq, dotProduct_add, dotProduct_single, dotProduct_single, mul_one, mul_one]
      rcases zmod2_eq_zero_or_one (v p₁) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (v p₂) with h2 | h2
      · simp [h1, h2] at hdot
      · exact ⟨(p₂, p₁), Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h2]⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩,
          Subtype.ext (by dsimp only; rw [hu_eq, add_comm])⟩
      · exact ⟨(p₁, p₂), Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h1]⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩,
          Subtype.ext (by dsimp only; exact hu_eq.symm)⟩
      · rw [h1, h2] at hdot; exact absurd hdot (by decide))

private lemma coset_param_bounds
    {D : LinearCode (ZMod 2) (Fin 21)} {c : Fin 21 → ZMod 2}
    (e : ({i : Fin 21 | c i = 0} : Set (Fin 21)) ≃ NonzeroBitVec 4)
    (hR_dual : (puncture D {i : Fin 21 | c i = 0}).euclideanDual =
      reindex (binaryHammingCode 4).euclideanDual e)
    (h1 : (1 : Fin 21 → ZMod 2) ∈ D.euclideanDual)
    (hB_zero : ∀ b, 1 ≤ b → b ≤ 5 →
      (D.euclideanDual : Set (Fin 21 → ZMod 2)).weightDistribution b = 0)
    (y₀ : D.euclideanDual)
    (hy₀_wt : hammingNorm (({i : Fin 21 | c i = 0} : Set (Fin 21))ᶜ.domRestrict y₀.1) = 2) :
    (∀ k : ℕ, Nat.card {y : D.euclideanDual //
        ({i : Fin 21 | c i = 0} : Set (Fin 21))ᶜ.domRestrict y.1 =
          ({i : Fin 21 | c i = 0} : Set (Fin 21))ᶜ.domRestrict y₀.1 ∧
          hammingNorm (({i : Fin 21 | c i = 0} : Set (Fin 21)).domRestrict y.1) = k} =
        Nat.card {a : Fin 4 → ZMod 2 //
          hammingNorm ((({i : Fin 21 | c i = 0} : Set (Fin 21)).domRestrict y₀.1 ∘ e.symm) +
            dotMap 4 a) = k}) ∧
      (∀ a : Fin 4 → ZMod 2,
        4 ≤ hammingNorm ((({i : Fin 21 | c i = 0} : Set (Fin 21)).domRestrict y₀.1 ∘ e.symm) +
          dotMap 4 a) ∧
        hammingNorm ((({i : Fin 21 | c i = 0} : Set (Fin 21)).domRestrict y₀.1 ∘ e.symm) +
          dotMap 4 a) ≤ 13) := by
  classical
  let Z : Set (Fin 21) := {i : Fin 21 | c i = 0}
  let P : Set (Fin 21) := Zᶜ
  let R := puncture D Z
  have hmem_ext : ∀ a : Fin 4 → ZMod 2,
      Subtype.val.extend ((dotMap 4 a) ∘ e) 0 ∈ D.euclideanDual := fun a ↦ by
    rw [← mem_shorten_iff_extend_mem, ← euclideanDual_puncture, hR_dual, mem_reindex]
    exact ⟨dotMap 4 a, mem_euclideanDual_binaryHammingCode_iff.mpr ⟨a, rfl⟩, fun _ ↦ rfl⟩
  let toWord : (Fin 4 → ZMod 2) → D.euclideanDual := fun a ↦
    y₀ + ⟨Subtype.val.extend ((dotMap 4 a) ∘ e) 0, hmem_ext a⟩
  have htoWord_res : ∀ a, P.domRestrict (toWord a).1 = P.domRestrict y₀.1 := fun a ↦ by
    ext i; change y₀.1 i.1 + Subtype.val.extend ((dotMap 4 a) ∘ e) 0 i.1 = y₀.1 i.1
    rw [Function.extend_val_apply' i.2, Pi.zero_apply, add_zero]
  have htoWord_Z : ∀ a, Z.domRestrict (toWord a).1 ∘ e.symm =
      (Z.domRestrict y₀.1 ∘ e.symm) + dotMap 4 a := fun a ↦ by
    ext w
    change y₀.1 (e.symm w).1 + Subtype.val.extend ((dotMap 4 a) ∘ e) 0 (e.symm w).1 = _
    rw [Subtype.val_injective.extend_apply ((dotMap 4 a) ∘ e) 0 (e.symm w)]; simp
  have htoWord_inj : Function.Injective toWord := fun a₁ a₂ heq ↦ by
    have hsub : Z.domRestrict (toWord a₁).1 ∘ e.symm = Z.domRestrict (toWord a₂).1 ∘ e.symm := by
      rw [heq]
    rw [htoWord_Z, htoWord_Z] at hsub; exact dotMap_injective (add_left_cancel hsub)
  have htoWord_surj : ∀ y : D.euclideanDual, P.domRestrict y.1 = P.domRestrict y₀.1 →
      ∃ a, toWord a = y := fun y hy ↦ by
    have hwR : Z.domRestrict (y - y₀).1 ∈ R.euclideanDual := by
      rw [Submodule.mem_euclideanDual]; intro v hv
      obtain ⟨x, hxD, hxv⟩ := mem_puncture.mp hv
      have hdot := Submodule.mem_euclideanDual.mp (y - y₀).2 x hxD
      have hP0 : ∀ i : P, (y - y₀).1 i.1 = 0 := fun i ↦ by
        have := congrFun hy i; change y.1 i.1 = y₀.1 i.1 at this
        change y.1 i.1 - y₀.1 i.1 = 0; rw [this, sub_self]
      have hsum_eq : x ⬝ᵥ (y - y₀).1 = v ⬝ᵥ Z.domRestrict (y - y₀).1 := by
        rw [dotProduct, ← Fintype.sum_subtype_add_sum_subtype (· ∈ Z)]
        have hP_part : ∑ i : {i : Fin 21 // ¬ i ∈ Z}, x i.1 * (y - y₀).1 i.1 = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by rw [hP0 ⟨i.1, i.2⟩, mul_zero]
        rw [hP_part, add_zero]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hxv j]; rfl
      rwa [← hsum_eq]
    rw [hR_dual, mem_reindex] at hwR; obtain ⟨w', hw', hweq⟩ := hwR
    obtain ⟨a, rfl⟩ := mem_euclideanDual_binaryHammingCode_iff.mp hw'
    refine ⟨a, Subtype.ext (funext fun i ↦ ?_)⟩
    change y₀.1 i + Subtype.val.extend ((dotMap 4 a) ∘ e) 0 i = y.1 i
    by_cases hi : i ∈ Z
    · rw [Subtype.val_injective.extend_apply ((dotMap 4 a) ∘ e) 0 ⟨i, hi⟩]
      change y₀.1 i + dotMap 4 a (e ⟨i, hi⟩) = y.1 i
      rw [hweq ⟨i, hi⟩]; change y₀.1 i + (y.1 i - y₀.1 i) = y.1 i
      rw [CharTwo.sub_eq_add, add_comm (y.1 i), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    · rw [Function.extend_val_apply' hi, Pi.zero_apply, add_zero]
      exact (congrFun hy ⟨i, hi⟩).symm
  refine ⟨fun k ↦ Nat.card_congr (Equiv.ofBijective
    (fun a ↦ ⟨toWord a.1, htoWord_res a.1, by
      rw [← e.symm.hammingNorm_comp (Z.domRestrict (toWord a.1).1), htoWord_Z]
      exact a.2⟩)
    ⟨fun _ _ h ↦ Subtype.ext (htoWord_inj (congrArg Subtype.val h)), fun ⟨y, hy⟩ ↦ by
      obtain ⟨hyP, hyk⟩ := hy
      obtain ⟨a, ha⟩ := htoWord_surj y hyP
      refine ⟨⟨a, ?_⟩, Subtype.ext ha⟩
      rw [← htoWord_Z, e.symm.hammingNorm_comp (Z.domRestrict (toWord a).1), ha]; exact hyk⟩).symm,
    fun a ↦ ?_⟩
  let y := toWord a
  have hy_wt : hammingNorm y.1 =
      2 + hammingNorm ((Z.domRestrict y₀.1 ∘ e.symm) + dotMap 4 a) := by
    have hsp := hammingNorm_eq_domRestrict_add_domRestrict_compl Z y.1
    have hP2 : hammingNorm (Zᶜ.domRestrict y.1) = 2 := by
      change hammingNorm (P.domRestrict y.1) = 2; rw [htoWord_res a]; exact hy₀_wt
    rw [add_comm, hP2] at hsp
    rwa [← e.symm.hammingNorm_comp (Z.domRestrict y.1), htoWord_Z] at hsp
  have hy_nz : ∀ b : ℕ, 1 ≤ b → b ≤ 20 → b ≤ 5 ∨ 16 ≤ b →
      hammingNorm y.1 ≠ b := fun b _ _ hcase hwt ↦ by
    have hB : (D.euclideanDual : Set (Fin 21 → ZMod 2)).weightDistribution b = 0 := by
      rcases hcase with hb5 | hb16
      · exact hB_zero b (by omega) hb5
      · rw [weightDistribution_euclideanDual_symm h1 (by omega)]
        exact hB_zero (21 - b) (by omega) (by omega)
    exact ((Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mpr ⟨y.1, y.2, hwt⟩) hB
  have hle15 : hammingNorm ((Z.domRestrict y₀.1 ∘ e.symm) + dotMap 4 a) ≤ 15 := by
    simpa [card_nonzeroBitVec] using (hammingNorm_le_card_fintype
      (x := (Z.domRestrict y₀.1 ∘ e.symm) + dotMap 4 a))
  by_contra hbad
  change ¬ (4 ≤ hammingNorm ((Z.domRestrict y₀.1 ∘ e.symm) + dotMap 4 a) ∧
    hammingNorm ((Z.domRestrict y₀.1 ∘ e.symm) + dotMap 4 a) ≤ 13) at hbad
  rcases (by omega : hammingNorm y.1 ≤ 5 ∨ 16 ≤ hammingNorm y.1) with h5 | h16
  · exact hy_nz (hammingNorm y.1) (by omega) (by omega) (Or.inl h5) rfl
  · exact hy_nz (hammingNorm y.1) (by omega) (by omega) (Or.inr h16) rfl

private lemma macWilliams_split_s2
    {D : LinearCode (ZMod 2) (Fin 21)} {Z : Set (Fin 21)}
    [Fintype Z] [Fintype (↥Zᶜ)] [Fintype (singleParityCheckCode (ZMod 2) (↥Zᶜ))]
    (hcardZ : Fintype.card Z = 15) (hcardP : Fintype.card (↥Zᶜ) = 6)
    (h1 : (1 : Fin 21 → ZMod 2) ∈ D.euclideanDual)
    (resP : D.euclideanDual →ₗ[ZMod 2] singleParityCheckCode (ZMod 2) (↥Zᶜ))
    (hresP_apply : ∀ y : D.euclideanDual, (resP y).1 = Zᶜ.domRestrict y.1)
    (hresP_1 : resP ⟨1, h1⟩ = ⟨1, by
      rw [mem_singleParityCheckCode]
      simp only [Pi.one_apply, Finset.sum_const, Finset.card_univ, hcardP]; decide⟩)
    (hker_even : ∀ y : D.euclideanDual, resP y = 0 →
      hammingNorm (Z.domRestrict y.1) = 0 ∨ hammingNorm (Z.domRestrict y.1) = 8)
    (L : singleParityCheckCode (ZMod 2) (↥Zᶜ) →ₗ[ZMod 2] ZMod 2)
    (hL_apply : ∀ y : D.euclideanDual, L (resP y) = ∑ j : Z, y.1 j.1)
    (hmac : 21 * (D.euclideanDual : Set (Fin 21 → ZMod 2)).weightDistribution 6 +
      5 * (D.euclideanDual : Set (Fin 21 → ZMod 2)).weightDistribution 7 +
      (D.euclideanDual : Set (Fin 21 → ZMod 2)).weightDistribution 10 = 120) :
    let S2 := (Finset.univ : Finset (singleParityCheckCode (ZMod 2) (↥Zᶜ))).filter
      fun u ↦ hammingNorm u.1 = 2
    let n : singleParityCheckCode (ZMod 2) (↥Zᶜ) → ℕ → ℕ := fun u k ↦
      Nat.card {y : D.euclideanDual // resP y = u ∧ hammingNorm (Z.domRestrict y.1) = k}
    (∀ u ∈ S2.filter (fun u ↦ L u = 1), ∀ k : ℕ, Even k → n u k = 0) ∧
    (∀ u ∈ S2.filter (fun u ↦ L u = 0), ∀ k : ℕ, Odd k → n u k = 0) ∧
    120 = ∑ u ∈ S2.filter (fun u ↦ L u = 1), (21 * n u 13 + 5 * n u 5 + n u 9) +
      ∑ u ∈ S2.filter (fun u ↦ L u = 0), (21 * n u 4 + 5 * n u 12 + n u 8) := by
  classical
  let SPC := singleParityCheckCode (ZMod 2) (↥Zᶜ)
  let S2 := (Finset.univ : Finset SPC).filter fun u ↦ hammingNorm u.1 = 2
  let S4 := (Finset.univ : Finset SPC).filter fun u ↦ hammingNorm u.1 = 4
  let n : SPC → ℕ → ℕ := fun u k ↦
    Nat.card {y : D.euclideanDual // resP y = u ∧ hammingNorm (Z.domRestrict y.1) = k}
  have hn_card : ∀ u k, n u k = (Finset.univ.filter fun y : D.euclideanDual ↦
      resP y = u ∧ hammingNorm (Z.domRestrict y.1) = k).card := fun u k ↦ by
    dsimp only [n]; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h1_SPC : (1 : ↥Zᶜ → ZMod 2) ∈ SPC := by
    rw [mem_singleParityCheckCode]
    simp only [Pi.one_apply, Finset.sum_const, Finset.card_univ, hcardP]; decide
  let u1 : SPC := ⟨1, h1_SPC⟩; let y1 : D.euclideanDual := ⟨1, h1⟩
  have hu1_add : u1 + u1 = 0 := Subtype.ext (funext fun _ ↦ CharTwo.add_self_eq_zero (1 : ZMod 2))
  have hadd_u1 : ∀ u : SPC, u + u1 + u1 = u := fun u ↦ by rw [add_assoc, hu1_add, add_zero]
  have hn_symm : ∀ (u : SPC) {j : ℕ}, j ≤ 15 → n u j = n (u + u1) (15 - j) := fun u j hj ↦
    Nat.card_congr
      { toFun := fun y ↦ ⟨y.1 + y1, by rw [map_add, y.2.1, hresP_1], by
          change hammingNorm (Z.domRestrict y.1.1 + 1) = 15 - j
          rw [hammingNorm_add_one_eq_card_sub, hcardZ, y.2.2]⟩
        invFun := fun y ↦ ⟨y.1 + y1, by
            rw [map_add, y.2.1, hresP_1, add_assoc, hu1_add, add_zero], by
          change hammingNorm (Z.domRestrict y.1.1 + 1) = j
          rw [hammingNorm_add_one_eq_card_sub, hcardZ, y.2.2]; omega⟩
        left_inv := fun y ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
          change y.1.1 i + 1 + 1 = y.1.1 i; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]))
        right_inv := fun y ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
          change y.1.1 i + 1 + 1 = y.1.1 i; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero])) }
  have hn_zero : ∀ j : ℕ, j ≠ 0 → j ≠ 8 → n 0 j = 0 := fun j hj0 hj8 ↦ by
    rw [hn_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; rintro y _ ⟨hyker, hywt⟩
    rcases hker_even y hyker with h0 | h8 <;> omega
  have hS4_bij : ∀ g : SPC → ℕ, ∑ u ∈ S4, g u = ∑ u ∈ S2, g (u + u1) := fun g ↦
    Finset.sum_bij (fun u _ ↦ u + u1)
      (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change hammingNorm (u.1 + 1) = 2
        rw [hammingNorm_add_one_eq_card_sub, hcardP, (Finset.mem_filter.mp hu).2]⟩)
      (fun _ _ _ _ h ↦ add_right_cancel h)
      (fun u hu ↦ ⟨u + u1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change hammingNorm (u.1 + 1) = 4
        rw [hammingNorm_add_one_eq_card_sub, hcardP, (Finset.mem_filter.mp hu).2]⟩, hadd_u1 u⟩)
      (fun u _ ↦ (congrArg g (hadd_u1 u)).symm)
  have hB_S2 : ∀ k : ℕ, k = 6 ∨ k = 7 ∨ k = 10 →
      (D.euclideanDual : Set (Fin 21 → ZMod 2)).weightDistribution k =
        ∑ u ∈ S2, (n u (k - 2) + n u (19 - k)) := fun k hk ↦ by
    rw [Set.weightDistribution_eq_card_filter (Set.toFinite _)]
    have hcard_D : ((Set.toFinite (D.euclideanDual : Set (Fin 21 → ZMod 2))).toFinset.filter
          (fun y ↦ hammingNorm y = k)).card =
        (Finset.univ.filter fun y : D.euclideanDual ↦ hammingNorm y.1 = k).card :=
      Finset.card_bij (fun y hy ↦ ⟨y, (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hy).1⟩)
        (fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun y hy ↦ ⟨y.1, Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr y.2,
          (Finset.mem_filter.mp hy).2⟩, rfl⟩)
    rw [hcard_D, Finset.card_eq_sum_card_fiberwise (f := fun y : D.euclideanDual ↦ resP y)
      (t := (Finset.univ : Finset SPC)) (fun _ _ ↦ Finset.mem_univ _)]
    have hwt_split : ∀ y : D.euclideanDual,
        hammingNorm y.1 = hammingNorm (resP y).1 + hammingNorm (Z.domRestrict y.1) := fun y ↦ by
      have h := hammingNorm_eq_domRestrict_add_domRestrict_compl Z y.1
      rw [add_comm, ← hresP_apply y] at h
      convert h
    have hfiber : ∀ u : SPC, hammingNorm u.1 ≤ k →
        ((Finset.univ.filter fun y : D.euclideanDual ↦ hammingNorm y.1 = k).filter
          fun y ↦ resP y = u).card = n u (k - hammingNorm u.1) := fun u huk ↦ by
      rw [hn_card]; congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hywt, hy⟩ ↦ ⟨hy, by have := hwt_split y; rw [hy] at this; omega⟩,
        fun ⟨hy, hzw⟩ ↦ ⟨by have := hwt_split y; rw [hy] at this; omega, hy⟩⟩
    have hSPC_wt : ∀ u : SPC, hammingNorm u.1 = 0 ∨ hammingNorm u.1 = 2 ∨
        hammingNorm u.1 = 4 ∨ hammingNorm u.1 = 6 := fun u ↦ by
      have hev :=
        (even_hammingNorm_iff_sum_eq_zero u.1).mpr ((mem_singleParityCheckCode _ _).mp u.2)
      have hle : hammingNorm u.1 ≤ 6 := by
        simpa [hcardP] using hammingNorm_le_card_fintype (x := u.1)
      obtain ⟨m, hm⟩ := hev; omega
    have hu1_eq : ∀ u : SPC, hammingNorm u.1 = 6 → u = u1 := fun u hu6 ↦
      Subtype.ext (funext fun p ↦ by
        have h0 : u.1 + 1 = 0 :=
          hammingNorm_eq_zero.mp (by rw [hammingNorm_add_one_eq_card_sub, hcardP, hu6])
        have h1 : ∀ a : ZMod 2, a + 1 = 0 → a = 1 := by decide
        exact h1 (u.1 p) (congrFun h0 p))
    rw [← Finset.sum_subset (Finset.subset_univ (S2 ∪ S4)) (fun u _ hu ↦ by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro y hy hyu
      have hywt : hammingNorm y.1 = k := (Finset.mem_filter.mp hy).2
      have hle : hammingNorm u.1 ≤ k := by have := hwt_split y; rw [hyu] at this; omega
      have hne0 := hfiber u hle
      have hc0 : n u (k - hammingNorm u.1) = 0 := by
        rcases hSPC_wt u with h0 | h2 | h4 | h6
        · have hu0 : u = 0 := Subtype.ext (hammingNorm_eq_zero.mp h0)
          rw [h0, hu0, Nat.sub_zero]
          exact hn_zero k (by rcases hk with rfl | rfl | rfl <;> decide)
            (by rcases hk with rfl | rfl | rfl <;> decide)
        · exact absurd
            (Finset.mem_union_left S4 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)) hu
        · exact absurd
            (Finset.mem_union_right S2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4⟩)) hu
        · rw [h6, hu1_eq u h6, hn_symm u1 (by rcases hk with rfl | rfl | rfl <;> omega), hu1_add]
          exact hn_zero (15 - (k - 6)) (by rcases hk with rfl | rfl | rfl <;> decide)
            (by rcases hk with rfl | rfl | rfl <;> decide)
      rw [← hne0] at hc0
      have hemp := Finset.card_eq_zero.mp hc0
      have hmem : y ∈ (Finset.univ.filter fun y : D.euclideanDual ↦ hammingNorm y.1 = k).filter
          fun y ↦ resP y = u := Finset.mem_filter.mpr ⟨hy, hyu⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty _ hmem)]
    have hdisj : Disjoint S2 S4 := Finset.disjoint_left.mpr fun u h2 h4 ↦ by
      have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp h4).2; omega
    rw [Finset.sum_union hdisj]
    have hS2_eq : ∑ u ∈ S2, ((Finset.univ.filter fun y : D.euclideanDual ↦
          hammingNorm y.1 = k).filter fun y ↦ resP y = u).card = ∑ u ∈ S2, n u (k - 2) :=
      Finset.sum_congr rfl fun u hu ↦ by
        have hu2 := (Finset.mem_filter.mp hu).2
        rw [hfiber u (by rcases hk with rfl | rfl | rfl <;> omega), hu2]
    have hS4_eq : ∑ u ∈ S4, ((Finset.univ.filter fun y : D.euclideanDual ↦
          hammingNorm y.1 = k).filter fun y ↦ resP y = u).card = ∑ u ∈ S2, n u (19 - k) := by
      rw [hS4_bij (fun u ↦ ((Finset.univ.filter fun y : D.euclideanDual ↦
        hammingNorm y.1 = k).filter fun y ↦ resP y = u).card)]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hu4 : hammingNorm (u + u1).1 = 4 := by
        change hammingNorm (u.1 + 1) = 4
        rw [hammingNorm_add_one_eq_card_sub, hcardP, (Finset.mem_filter.mp hu).2]
      rw [hfiber (u + u1) (by rcases hk with rfl | rfl | rfl <;> omega), hu4,
        hn_symm (u + u1) (by rcases hk with rfl | rfl | rfl <;> omega), add_assoc, hu1_add,
        add_zero]
      congr 1; rcases hk with rfl | rfl | rfl <;> omega
    rw [hS2_eq, hS4_eq, Finset.sum_add_distrib]
  have hn_parity : ∀ u : SPC, ∀ k : ℕ, n u k ≠ 0 → (k : ZMod 2) = L u := fun u k hne ↦ by
    rw [hn_card] at hne; obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    obtain ⟨hyu, hywt⟩ := (Finset.mem_filter.mp hy).2
    rw [← hyu, hL_apply, sum_eq_cast_hammingNorm]; exact congrArg Nat.cast hywt.symm
  let S2_odd := S2.filter fun u : SPC ↦ L u = 1
  let S2_even := S2.filter fun u : SPC ↦ L u = 0
  have hz_even : ∀ u ∈ S2_odd, ∀ k : ℕ, Even k → n u k = 0 := fun u hu k hk ↦ by
    by_contra hne; have hp := hn_parity u k hne
    rw [(Finset.mem_filter.mp hu).2, ZMod.natCast_eq_zero_iff_even.mpr hk] at hp
    exact zero_ne_one hp
  have hz_odd : ∀ u ∈ S2_even, ∀ k : ℕ, Odd k → n u k = 0 := fun u hu k hk ↦ by
    by_contra hne; have hp := hn_parity u k hne
    rw [(Finset.mem_filter.mp hu).2] at hp
    exact (Nat.not_even_iff_odd.mpr hk) (ZMod.natCast_eq_zero_iff_even.mp hp)
  refine ⟨hz_even, hz_odd, ?_⟩
  have hS2_split :
      ∀ g : SPC → ℕ, ∑ u ∈ S2, g u = ∑ u ∈ S2_odd, g u + ∑ u ∈ S2_even, g u := fun g ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not S2 (fun u ↦ L u = 1)]
    congr 1; congr 1; ext u; simp only [Finset.mem_filter, S2_even]
    exact and_congr_right fun _ ↦ by rcases zmod2_eq_zero_or_one (L u) with h | h <;> simp [h]
  rw [← hmac, hB_S2 6 (Or.inl rfl), hB_S2 7 (Or.inr (Or.inl rfl)),
    hB_S2 10 (Or.inr (Or.inr rfl))]
  simp only [hS2_split, Finset.sum_add_distrib, Nat.reduceSub]
  have h4z : ∑ u ∈ S2_odd, n u 4 = 0 :=
    Finset.sum_eq_zero fun u hu ↦ hz_even u hu 4 (by decide)
  have h13z : ∑ u ∈ S2_even, n u 13 = 0 :=
    Finset.sum_eq_zero fun u hu ↦ hz_odd u hu 13 (by decide)
  have h12z : ∑ u ∈ S2_odd, n u 12 = 0 :=
    Finset.sum_eq_zero fun u hu ↦ hz_even u hu 12 (by decide)
  have h5z : ∑ u ∈ S2_even, n u 5 = 0 :=
    Finset.sum_eq_zero fun u hu ↦ hz_odd u hu 5 (by decide)
  have h8z : ∑ u ∈ S2_odd, n u 8 = 0 :=
    Finset.sum_eq_zero fun u hu ↦ hz_even u hu 8 (by decide)
  have h9z : ∑ u ∈ S2_even, n u 9 = 0 :=
    Finset.sum_eq_zero fun u hu ↦ hz_odd u hu 9 (by decide)
  rw [h4z, h13z, h12z, h5z, h8z, h9z]
  simp only [zero_add, add_zero, mul_add, Finset.mul_sum]
  dsimp only [n, S2_odd, S2_even, S2]
  ring

/-- Splitting `D^⊥` over the `6`-coordinate support of `c` produces `5` odd cosets on
`NonzeroBitVec 4` summing to `1 + dotMap 4 a` with pairwise coset weights in `{6, 10}`. -/
lemma exists_five_odd_cosets
    (D : LinearCode (ZMod 2) (Fin 21))
    (hdim : Module.finrank (ZMod 2) D = 12)
    (hd6 : 6 ≤ (D : Set (Fin 21 → ZMod 2)).hammingMinDist)
    {c : Fin 21 → ZMod 2} (hcD : c ∈ D) (hc0 : c ≠ 0) (hcwt : hammingNorm c = 6)
    (e : ({i : Fin 21 | c i = 0} : Set (Fin 21)) ≃ NonzeroBitVec 4)
    (hR : puncture D {i : Fin 21 | c i = 0} = reindex (binaryHammingCode 4) e)
    (h1 : (1 : Fin 21 → ZMod 2) ∈ D.euclideanDual)
    (hB_zero : ∀ b, 1 ≤ b → b ≤ 5 →
      (D.euclideanDual : Set (Fin 21 → ZMod 2)).weightDistribution b = 0)
    (hmac : 21 * (D.euclideanDual : Set (Fin 21 → ZMod 2)).weightDistribution 6 +
      5 * (D.euclideanDual : Set (Fin 21 → ZMod 2)).weightDistribution 7 +
      (D.euclideanDual : Set (Fin 21 → ZMod 2)).weightDistribution 10 = 120) :
    ∃ (c' : Fin 5 → NonzeroBitVec 4 → ZMod 2),
      (∃ a : Fin 4 → ZMod 2, ∑ k : Fin 5, c' k = 1 + dotMap 4 a) ∧
      (∀ a : Fin 4 → ZMod 2,
        4 ≤ hammingNorm (c' 0 + dotMap 4 a) ∧ hammingNorm (c' 0 + dotMap 4 a) ≤ 13) ∧
      (∀ i j : Fin 5, i ≠ j → ∀ a : Fin 4 → ZMod 2,
        hammingNorm (c' i + c' j + dotMap 4 a) = 6 ∨
          hammingNorm (c' i + c' j + dotMap 4 a) = 10) := by
  classical
  let Z : Set (Fin 21) := {i : Fin 21 | c i = 0}
  let R : LinearCode (ZMod 2) Z := puncture D Z
  let P : Set (Fin 21) := Zᶜ
  have hcardZ : Fintype.card Z = 15 := (card_zeroLocus_eq c).trans (by rw [Fintype.card_fin, hcwt])
  have hcardP : Fintype.card P = 6 := by
    change Fintype.card {i : Fin 21 // ¬ i ∈ Z} = 6
    rw [Fintype.card_subtype_compl, hcardZ, Fintype.card_fin]
  have hdimR : Module.finrank (ZMod 2) R = 11 := by
    have hsp : Fintype.card (ZMod 2) ^ (Fintype.card (Fin 21) - Module.finrank (ZMod 2) D) <
        hammingBallVolume (Fintype.card (ZMod 2)) (Fintype.card (Fin 21)) 3 := by
      rw [ZMod.card, Fintype.card_fin, hdim, hammingBallVolume_two_three]; decide
    have hd_eq : (D : Set (Fin 21 → ZMod 2)).hammingMinDist = 6 :=
      le_antisymm (hammingMinDist_le_two_mul_of_lt_hammingBallVolume D 3 hsp) hd6
    have h := finrank_puncture_zeroLocus_add_one D hcD hc0 (by rw [hd_eq, hcwt]; decide)
    change Module.finrank (ZMod 2) R + 1 = Module.finrank (ZMod 2) D at h; omega
  have hdim_dual : Module.finrank (ZMod 2) D.euclideanDual = 9 := by
    have h := Submodule.finrank_add_finrank_euclideanDual D; rw [hdim, Fintype.card_fin] at h; omega
  have hdimR_dual : Module.finrank (ZMod 2) R.euclideanDual = 4 := by
    have h := Submodule.finrank_add_finrank_euclideanDual R; rw [hdimR, hcardZ] at h; omega
  have hR_dual_eq : R.euclideanDual = reindex (binaryHammingCode 4).euclideanDual e := by
    dsimp only [R]; rw [hR, euclideanDual_reindex]
  have hR_dual_even : ∀ w ∈ R.euclideanDual, w = 0 ∨ hammingNorm w = 8 := fun w hw ↦ by
    rw [hR_dual_eq, mem_reindex] at hw; obtain ⟨w', hw', hw_eq⟩ := hw
    have hweq : w = w' ∘ e := funext fun j ↦ (hw_eq j).symm
    rcases hammingNorm_mem_euclideanDual_binaryHammingCode_four hw' with rfl | hwt8
    · left; ext j; simp [hweq]
    · right; rwa [hweq, e.hammingNorm_comp]
  let SPC := singleParityCheckCode (ZMod 2) P
  have hP_dot : ∀ y ∈ D.euclideanDual, P.domRestrict y ∈ SPC := fun y hy ↦ by
    rw [mem_singleParityCheckCode]
    have hdot := Submodule.mem_euclideanDual.mp hy c hcD
    have hsum_eq : c ⬝ᵥ y = ∑ i : P, P.domRestrict y i := by
      rw [dotProduct, ← Fintype.sum_subtype_add_sum_subtype (· ∈ P)]
      have hz_part : ∑ i : {i : Fin 21 // ¬ i ∈ P}, c i.1 * y i.1 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [show c i.1 = 0 by simpa [P, Z] using i.2, zero_mul]
      rw [hz_part, add_zero]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [zmod2_ne_zero_iff.mp i.2, one_mul]; rfl
    rwa [← hsum_eq]
  let resP : D.euclideanDual →ₗ[ZMod 2] SPC :=
    { toFun := fun y ↦ ⟨P.domRestrict y.1, hP_dot y.1 y.2⟩
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  have hresP_zero_mem : ∀ y : D.euclideanDual, resP y = 0 →
      Z.domRestrict y.1 ∈ R.euclideanDual := fun y hyker ↦ by
    rw [Submodule.mem_euclideanDual]; intro v hv
    obtain ⟨x, hxD, hxv⟩ := mem_puncture.mp hv
    have hdot := Submodule.mem_euclideanDual.mp y.2 x hxD
    have hP0 : ∀ i : P, y.1 i.1 = 0 := fun i ↦ congrFun (congrArg Subtype.val hyker) i
    have hsum_eq : x ⬝ᵥ y.1 = v ⬝ᵥ Z.domRestrict y.1 := by
      rw [dotProduct, ← Fintype.sum_subtype_add_sum_subtype (· ∈ Z)]
      have hP_part : ∑ i : {i : Fin 21 // ¬ i ∈ Z}, x i.1 * y.1 i.1 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hP0 ⟨i.1, i.2⟩, mul_zero]
      rw [hP_part, add_zero]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hxv j]; rfl
    rwa [← hsum_eq]
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker resP) = 4 := by
    let fromRdual : R.euclideanDual →ₗ[ZMod 2] LinearMap.ker resP :=
      { toFun := fun w ↦ ⟨⟨Subtype.val.extend w.1 0,
          mem_shorten_iff_extend_mem.mp (by simpa [R, euclideanDual_puncture] using w.2)⟩,
          by rw [LinearMap.mem_ker]; ext i; exact Function.extend_val_apply' i.2⟩
        map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
          by_cases hi : i ∈ Z
          · simp [Subtype.val_injective.extend_apply _ _ ⟨i, hi⟩]
          · simp [Function.extend_val_apply' hi]))
        map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
          by_cases hi : i ∈ Z
          · simp [Subtype.val_injective.extend_apply _ _ ⟨i, hi⟩]
          · simp [Function.extend_val_apply' hi])) }
    let eqv : LinearMap.ker resP ≃ₗ[ZMod 2] R.euclideanDual :=
      { toFun := fun y ↦ ⟨Z.domRestrict y.1.1, hresP_zero_mem y.1 (LinearMap.mem_ker.mp y.2)⟩
        map_add' := fun _ _ ↦ Subtype.ext rfl
        map_smul' := fun _ _ ↦ Subtype.ext rfl
        invFun := fromRdual
        left_inv := fun y ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
          change Subtype.val.extend (Z.domRestrict y.1.1) 0 i = y.1.1 i
          by_cases hi : i ∈ Z
          · exact Subtype.val_injective.extend_apply (Z.domRestrict y.1.1) 0 ⟨i, hi⟩
          · have hP0 : y.1.1 i = 0 :=
              congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp y.2)) ⟨i, hi⟩
            rw [Function.extend_val_apply' hi, Pi.zero_apply, hP0]))
        right_inv := fun w ↦ Subtype.ext (funext fun j ↦
          Subtype.val_injective.extend_apply w.1 0 j) }
    rw [eqv.finrank_eq, hdimR_dual]
  have hSPC_dim : Module.finrank (ZMod 2) SPC = 5 := by
    have hnat : Nat.card SPC = 32 := by
      rw [natCard_singleParityCheckCode, Nat.card_zmod, hcardP]; decide
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod] at hnat
    exact Nat.pow_right_injective (by decide : 1 < 2) (hnat.trans (by decide))
  have hresP_surj : Function.Surjective resP := by
    have hrn := resP.finrank_range_add_finrank_ker; rw [hker_dim, hdim_dual] at hrn
    exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by omega))
  let sumZ : D.euclideanDual →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun y ↦ ∑ j : Z, y.1 j.1
      map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }
  have hker_sumZ : LinearMap.ker resP ≤ LinearMap.ker sumZ := fun y hyker ↦ by
    rw [LinearMap.mem_ker]
    have heven : Even (hammingNorm (Z.domRestrict y.1)) := by
      rcases hR_dual_even _ (hresP_zero_mem y (LinearMap.mem_ker.mp hyker)) with h0 | h8
      · rw [h0, hammingNorm_zero]; exact Even.zero
      · rw [h8]; decide
    exact (even_hammingNorm_iff_sum_eq_zero (Z.domRestrict y.1)).mp heven
  let qEquiv := resP.quotKerEquivOfSurjective hresP_surj
  let L : SPC →ₗ[ZMod 2] ZMod 2 :=
    (Submodule.liftQ (LinearMap.ker resP) sumZ hker_sumZ).comp qEquiv.symm.toLinearMap
  have hL_apply : ∀ y : D.euclideanDual, L (resP y) = ∑ j : Z, y.1 j.1 := fun y ↦ by
    have hq : qEquiv (Submodule.Quotient.mk y) = resP y :=
      resP.quotKerEquivOfSurjective_apply_mk hresP_surj y
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← hq,
      LinearEquiv.symm_apply_apply, Submodule.liftQ_apply]
    rfl
  have h1_SPC : (1 : P → ZMod 2) ∈ SPC := by
    rw [mem_singleParityCheckCode]
    simp only [Pi.one_apply, Finset.sum_const, Finset.card_univ, hcardP]; decide
  have hL1 : L ⟨1, h1_SPC⟩ = 1 := by
    have hres1 : resP ⟨1, h1⟩ = ⟨1, h1_SPC⟩ := Subtype.ext rfl
    rw [← hres1, hL_apply]
    simp only [Pi.one_apply, Finset.sum_const, Finset.card_univ, hcardZ]; decide
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl SPC
  let L_ext : (P → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    L.comp (LinearMap.fst (ZMod 2) SPC C' |>.comp
      (Submodule.prodEquivOfIsCompl SPC C' hC').symm.toLinearMap)
  let v : P → ZMod 2 := fun i ↦ L_ext (Pi.single i 1)
  have hL_dot : ∀ u : SPC, L u = v ⬝ᵥ u.1 := fun u ↦ by
    have hp : (Submodule.prodEquivOfIsCompl SPC C' hC').symm u.1 = (u, 0) :=
      (Submodule.prodEquivOfIsCompl SPC C' hC').symm_apply_eq.mpr (by simp)
    have hLu : L_ext u.1 = L u := by
      simp only [L_ext, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hp, LinearMap.fst_apply]
    rw [← hLu]
    have hu_eq : u.1 = ∑ i : P, u.1 i • Pi.single i (1 : ZMod 2) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hu_eq, map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm (u.1 i) (v i)
  have hv_odd : Odd (hammingNorm v) := by
    have hdot1 := hL_dot ⟨1, h1_SPC⟩
    rw [hL1, dotProduct_one_eq_hammingNorm] at hdot1
    rw [← Nat.not_even_iff_odd, ← ZMod.natCast_eq_zero_iff_even]
    intro h0; rw [h0] at hdot1; exact one_ne_zero hdot1
  have hv_le6 : hammingNorm v ≤ 6 := by
    simpa [hcardP] using hammingNorm_le_card_fintype (x := v)
  have hker_even : ∀ y : D.euclideanDual, resP y = 0 →
      hammingNorm (Z.domRestrict y.1) = 0 ∨ hammingNorm (Z.domRestrict y.1) = 8 := fun y hy ↦ by
    rcases hR_dual_even _ (hresP_zero_mem y hy) with h0 | h8
    · left; rw [h0, hammingNorm_zero]
    · right; exact h8
  obtain ⟨hz_even, hz_odd, hmac_split⟩ :=
    macWilliams_split_s2 hcardZ hcardP h1 resP (fun _ ↦ rfl) (Subtype.ext rfl) hker_even L
      hL_apply hmac
  let S2 : Finset SPC := Finset.univ.filter fun u : SPC ↦ hammingNorm u.1 = 2
  let S2_odd := S2.filter fun u : SPC ↦ L u = 1
  let S2_even := S2.filter fun u : SPC ↦ L u = 0
  let n : SPC → ℕ → ℕ := fun u k ↦
    Nat.card {y : D.euclideanDual // resP y = u ∧ hammingNorm (Z.domRestrict y.1) = k}
  have hcoset_param : ∀ {u : SPC} {y₀ : D.euclideanDual}, u ∈ S2 → resP y₀ = u →
      (∀ k : ℕ, n u k = (Finset.univ.filter fun a : Fin 4 → ZMod 2 ↦
        hammingNorm ((Z.domRestrict y₀.1 ∘ e.symm) + dotMap 4 a) = k).card) ∧
      (∀ a : Fin 4 → ZMod 2,
        4 ≤ hammingNorm ((Z.domRestrict y₀.1 ∘ e.symm) + dotMap 4 a) ∧
          hammingNorm ((Z.domRestrict y₀.1 ∘ e.symm) + dotMap 4 a) ≤ 13) := by
    intro u y₀ hu hy₀
    have hcb := coset_param_bounds e hR_dual_eq h1 hB_zero y₀
      (by change hammingNorm (resP y₀).1 = 2; rw [hy₀]; exact (Finset.mem_filter.mp hu).2)
    refine ⟨fun k ↦ ?_, hcb.2⟩
    have hnat : n u k = Nat.card {y : D.euclideanDual //
        P.domRestrict y.1 = P.domRestrict y₀.1 ∧ hammingNorm (Z.domRestrict y.1) = k} := by
      dsimp only [n]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun y ↦ and_congr_left fun _ ↦ ?_)
      simp only [Subtype.ext_iff]
      constructor
      · intro h; exact h.trans (congrArg Subtype.val hy₀).symm
      · intro h; exact h.trans (congrArg Subtype.val hy₀)
    rw [hnat, hcb.1 k, ← Fintype.card_subtype, Nat.card_eq_fintype_card]
  let Pv := Finset.univ.filter fun p : P ↦ v p ≠ 0
  let PvC := Finset.univ.filter fun p : P ↦ v p = 0
  have hPvC_card : Pv.card + PvC.card = 6 := by
    have hs := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset P))
      (p := fun p ↦ v p ≠ 0)
    rw [Finset.card_univ, hcardP] at hs; simpa [Pv, PvC] using hs
  have hS2_odd_card : S2_odd.card = Pv.card * PvC.card := by
    have heq :
        S2_odd = Finset.univ.filter fun u : SPC ↦ hammingNorm u.1 = 2 ∧ v ⬝ᵥ u.1 = 1 := by
      ext u; simp only [S2_odd, S2, Finset.mem_filter, Finset.mem_univ, true_and, hL_dot]
    rw [heq]; exact card_s2_odd_eq v
  have hodd_bound : ∀ u ∈ S2_odd, 24 ≤ 21 * n u 13 + 5 * n u 5 + n u 9 := fun u hu ↦ by
    obtain ⟨y₀, hy₀⟩ := hresP_surj u
    obtain ⟨hn_eq, hrange⟩ := hcoset_param (Finset.mem_filter.mp hu).1 hy₀
    have hodd : ∀ a : Fin 4 → ZMod 2,
        Odd (hammingNorm ((Z.domRestrict y₀.1 ∘ e.symm) + dotMap 4 a)) := fun a ↦ by
      set k := hammingNorm ((Z.domRestrict y₀.1 ∘ e.symm) + dotMap 4 a)
      have hne : n u k ≠ 0 := by
        rw [hn_eq k, Finset.card_ne_zero]; exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      by_contra hev; rw [Nat.not_odd_iff_even] at hev; exact hne (hz_even u hu k hev)
    simpa [hn_eq] using odd_coset_lower_bound hodd hrange
  have hmac_split' : 120 = ∑ u ∈ S2_odd, (21 * n u 13 + 5 * n u 5 + n u 9) +
      ∑ u ∈ S2_even, (21 * n u 4 + 5 * n u 12 + n u 8) := hmac_split
  have hv_ne3 : hammingNorm v ≠ 3 := fun hv3 ↦ by
    have hPv3 : Pv.card = 3 := hv3
    have hPvC3 : PvC.card = 3 := by omega
    have hS9 : S2_odd.card = 9 := by rw [hS2_odd_card, hPv3, hPvC3]
    have hsum_ge : 9 * 24 ≤ ∑ u ∈ S2_odd, (21 * n u 13 + 5 * n u 5 + n u 9) :=
      (by simp [hS9] : 9 * 24 = ∑ _u ∈ S2_odd, 24).trans_le (Finset.sum_le_sum hodd_bound)
    omega
  have hv15 : hammingNorm v = 1 ∨ hammingNorm v = 5 := by obtain ⟨m, hm⟩ := hv_odd; omega
  have hS5 : S2_odd.card = 5 := by
    rw [hS2_odd_card]; rcases hv15 with h1v | h5v
    · have hpv : Pv.card = 1 := h1v
      have hpvc : PvC.card = 5 := by omega
      rw [hpv, hpvc]
    · have hpv : Pv.card = 5 := h5v
      have hpvc : PvC.card = 1 := by omega
      rw [hpv, hpvc]
  have hsum_odd : 120 ≤ ∑ u ∈ S2_odd, (21 * n u 13 + 5 * n u 5 + n u 9) :=
    (by simp [hS5] : 120 = ∑ _u ∈ S2_odd, 24).trans_le (Finset.sum_le_sum hodd_bound)
  have heven_zero : ∑ u ∈ S2_even, (21 * n u 4 + 5 * n u 12 + n u 8) = 0 := by omega
  have hS2_even_wt : ∀ u ∈ S2_even, ∀ y₀ : D.euclideanDual, resP y₀ = u →
      ∀ a : Fin 4 → ZMod 2,
        hammingNorm ((Z.domRestrict y₀.1 ∘ e.symm) + dotMap 4 a) = 6 ∨
          hammingNorm ((Z.domRestrict y₀.1 ∘ e.symm) + dotMap 4 a) = 10 := by
    intro u hu y₀ hy₀ a
    have hterm0 : 21 * n u 4 + 5 * n u 12 + n u 8 = 0 := Finset.sum_eq_zero_iff.mp heven_zero u hu
    obtain ⟨hn_eq, hrange⟩ := hcoset_param (Finset.mem_filter.mp hu).1 hy₀
    set w := hammingNorm ((Z.domRestrict y₀.1 ∘ e.symm) + dotMap 4 a)
    have hne : n u w ≠ 0 := by
      rw [hn_eq w, Finset.card_ne_zero]; exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hev : Even w := by
      by_contra hodd; rw [Nat.not_even_iff_odd] at hodd; exact hne (hz_odd u hu w hodd)
    have ⟨h4, h13⟩ := hrange a; obtain ⟨k, hk⟩ := hev
    have hw4 : w ≠ 4 := fun h ↦ hne (by rw [h]; omega)
    have hw8 : w ≠ 8 := fun h ↦ hne (by rw [h]; omega)
    have hw12 : w ≠ 12 := fun h ↦ hne (by rw [h]; omega)
    omega
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : P, ∀ u : SPC, L u = u.1 i₀ := by
    rcases hv15 with h1v | h5v
    · obtain ⟨i₀, hi₀⟩ := eq_single_of_hammingNorm_eq_one h1v
      exact ⟨i₀, fun u ↦ by rw [hL_dot, hi₀, dotProduct_comm, dotProduct_single, mul_one]⟩
    · have h1c : hammingNorm (v + 1) = 1 := by rw [hammingNorm_add_one_eq_card_sub, hcardP, h5v]
      obtain ⟨i₀, hi₀⟩ := eq_single_of_hammingNorm_eq_one h1c
      have hv_eq : v = 1 + Pi.single i₀ 1 := by
        have hsol : ∀ a b : ZMod 2, a + 1 = b → a = 1 + b := by decide
        ext p
        exact hsol (v p) ((Pi.single i₀ (1 : ZMod 2) : P → ZMod 2) p)
          (by simpa only [Pi.add_apply, Pi.one_apply] using congrFun hi₀ p)
      exact ⟨i₀, fun u ↦ by
        have hu1 : (1 : P → ZMod 2) ⬝ᵥ u.1 = 0 := by
          simp only [dotProduct, Pi.one_apply, one_mul]
          exact (mem_singleParityCheckCode _ _).mp u.2
        rw [hL_dot, hv_eq, add_dotProduct, hu1, zero_add, dotProduct_comm, dotProduct_single,
          mul_one]⟩
  have hcard_compl : Fintype.card {p : P // p ≠ i₀} = 5 := by
    change Fintype.card {p : P // ¬ p ∈ ({i₀} : Set P)} = 5
    rw [Fintype.card_subtype_compl, hcardP, Fintype.card_unique]
  let φ : Fin 5 ≃ {p : P // p ≠ i₀} := (Fintype.equivFinOfCardEq hcard_compl).symm
  let u_k : Fin 5 → SPC := fun k ↦
    ⟨(Pi.single i₀ (1 : ZMod 2) : P → ZMod 2) + Pi.single (φ k).1 1, by
      rw [mem_singleParityCheckCode]
      simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
        Finset.mem_univ, ↓reduceIte]
      decide⟩
  have hu_k_S2 : ∀ k : Fin 5, u_k k ∈ S2 := fun k ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hammingNorm_single_add_single (φ k).2.symm⟩
  have hu_k_sum : ∑ k : Fin 5, u_k k = ⟨1, h1_SPC⟩ := by
    ext p
    rw [Submodule.coe_sum]
    simp only [Finset.sum_apply, u_k, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_fin]
    by_cases hp : p = i₀
    · subst hp
      have hzero : ∑ k : Fin 5, (Pi.single (φ k).1 (1 : ZMod 2) : P → ZMod 2) p = 0 :=
        Finset.sum_eq_zero fun k _ ↦ Pi.single_eq_of_ne (φ k).2.symm _
      rw [hzero, add_zero, Pi.single_eq_same, Pi.one_apply]
      decide
    · have hzero5 : 5 • (Pi.single i₀ (1 : ZMod 2) : P → ZMod 2) p = 0 := by
        rw [Pi.single_eq_of_ne hp, smul_zero]
      have hsingle : ∑ k : Fin 5, (Pi.single (φ k).1 (1 : ZMod 2) : P → ZMod 2) p = 1 := by
        rw [Fintype.sum_eq_single (φ.symm ⟨p, hp⟩) fun k hk ↦ ?_]
        · have happly : (φ (φ.symm ⟨p, hp⟩)).1 = p :=
            congrArg Subtype.val (φ.apply_symm_apply ⟨p, hp⟩)
          rw [happly, Pi.single_eq_same]
        · have hne : p ≠ (φ k).1 := fun h ↦ hk (φ.eq_symm_apply.mpr (Subtype.ext h.symm))
          exact Pi.single_eq_of_ne hne _
      rw [hzero5, zero_add, hsingle, Pi.one_apply]
  have hu_k_pair_even : ∀ i j : Fin 5, i ≠ j → u_k i + u_k j ∈ S2_even := by
    intro i j hij
    have hsum : (u_k i + u_k j).1 = Pi.single (φ i).1 1 + Pi.single (φ j).1 1 := by
      have hz2 : ∀ a b c : ZMod 2, (a + b) + (a + c) = b + c := by decide
      ext p; simp only [Submodule.coe_add, Pi.add_apply, u_k]
      exact hz2 ((Pi.single i₀ (1 : ZMod 2) : P → ZMod 2) p)
        ((Pi.single (φ i).1 (1 : ZMod 2) : P → ZMod 2) p)
        ((Pi.single (φ j).1 (1 : ZMod 2) : P → ZMod 2) p)
    have hφne : (φ i).1 ≠ (φ j).1 := fun h ↦ hij (φ.injective (Subtype.ext h))
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [hsum]; exact hammingNorm_single_add_single hφne⟩, ?_⟩
    rw [hi₀, hsum, Pi.add_apply, Pi.single_eq_of_ne (φ i).2.symm,
      Pi.single_eq_of_ne (φ j).2.symm, add_zero]
  let y_k : Fin 5 → D.euclideanDual := fun k ↦ (hresP_surj (u_k k)).choose
  have hy_res : ∀ k : Fin 5, resP (y_k k) = u_k k := fun k ↦ (hresP_surj (u_k k)).choose_spec
  let c' : Fin 5 → NonzeroBitVec 4 → ZMod 2 := fun k ↦ Z.domRestrict (y_k k).1 ∘ e.symm
  refine ⟨c', ?_, (hcoset_param (hu_k_S2 0) (hy_res 0)).2, fun i j hij a ↦ ?_⟩
  · let y_sum : D.euclideanDual := ∑ k : Fin 5, y_k k
    have hwR : Z.domRestrict (y_sum - ⟨1, h1⟩).1 ∈ R.euclideanDual :=
      hresP_zero_mem (y_sum - ⟨1, h1⟩) (by
        have hres1 : resP ⟨1, h1⟩ = ⟨1, h1_SPC⟩ := Subtype.ext rfl
        simp [y_sum, map_sub, map_sum, hy_res, hu_k_sum, hres1])
    rw [hR_dual_eq, mem_reindex] at hwR; obtain ⟨w', hw', hweq⟩ := hwR
    obtain ⟨a, rfl⟩ := mem_euclideanDual_binaryHammingCode_iff.mp hw'
    refine ⟨a, funext fun v ↦ ?_⟩
    have hv := hweq (e.symm v); simp only [Equiv.apply_symm_apply] at hv
    have hsub : (Z.domRestrict (y_sum - ⟨1, h1⟩).1) (e.symm v) = (∑ k : Fin 5, c' k) v + 1 := by
      change (∑ k : Fin 5, (y_k k).1 (e.symm v).1) - 1 = (∑ k : Fin 5, c' k v) + 1
      rw [CharTwo.sub_eq_add]; rfl
    have hsol : ∀ x y : ZMod 2, y = x + 1 → x = 1 + y := by decide
    exact hsol ((∑ k : Fin 5, c' k) v) (dotMap 4 a v) (hv.trans hsub)
  · have hres_ij : resP (y_k i + y_k j) = u_k i + u_k j := by rw [map_add, hy_res, hy_res]
    have hceq : Z.domRestrict (y_k i + y_k j).1 ∘ e.symm = c' i + c' j := by ext v; rfl
    have h := hS2_even_wt (u_k i + u_k j) (hu_k_pair_even i j hij) (y_k i + y_k j) hres_ij a
    rwa [hceq] at h

end SplitCosets

end Papers.arxiv_2510_22259
