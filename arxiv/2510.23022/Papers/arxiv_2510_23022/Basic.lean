module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Rajagopal, "Possible Sizes of
   Sumsets", arXiv:2510.23022, https://arxiv.org/abs/2510.23022, DOI:
   https://doi.org/10.19086/da.165102. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.SumsetRangeConjecture
public import PaperLib.Combinatorics.Additive.SumsetSizes
public import PaperLib.Combinatorics.Additive.IntegerSumset.Affine

import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Basic Bounds, Missing Sumset Blocks, and Interval Union Cardinality

Elementary setup from Section 1 of Isaac Rajagopal, *Possible Sizes of Sumsets*
(`arXiv:2510.23022`, Discrete Analysis 2026):

* Trivial bounding interval for `Finset.sumsetSizeSet ℤ h k` and explicit endpoint realizations
  via discrete intervals and geometric progressions (`B_h` sets).
* Combinatorial properties of the missing-block set `Finset.rajagopalMissingSet h k`: exact
  evaluation at `h = 3`, total cardinality `Nat.choose (h - 1) 2` for `2 ≤ h ≤ k`, and upper/lower
  bounds on elements.
* Exact cardinality formula for finite unions of closed integer intervals with strictly increasing
  left and right endpoints, used in both dense-component counting and conditional gap arguments.

## Main declarations

* `Papers.arxiv_2510_23022.lower_endpoint_mem_sumsetSizeSet`
* `Papers.arxiv_2510_23022.upper_endpoint_mem_sumsetSizeSet`
* `Papers.arxiv_2510_23022.trivial_bound`
* `Papers.arxiv_2510_23022.rajagopalMissingSet_three`
* `Papers.arxiv_2510_23022.rajagopalMissingSet_card`
* `Papers.arxiv_2510_23022.mem_rajagopalMissingSet_bounds`
* `Papers.arxiv_2510_23022.card_biUnion_Icc_int_of_strictMono`

## Source correspondence

Corresponds to `main.tex` (arXiv:2510.23022), Section 1:
* Definition of `\calr(h,k)` (L215-217): `Finset.sumsetSizeSet ℤ`.
* Equation `\eqref{eqtrivialbound}` (L223-225): `trivial_bound`.
* Definition `\label{defdelta}` (L228-231): `Finset.rajagopalMissingSet`.
* Abstract / Section 1 cardinality count `\binom{h-1}{2}` (L202, L226): `rajagopalMissingSet_card`.
* Remark `\Delta_{3,k} = \{3k-1\}` (L288): `rajagopalMissingSet_three`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Pointwise

namespace Papers.arxiv_2510_23022

section TrivialBound

/-- The lower endpoint `h * (k - 1) + 1 = h * k - h + 1` lies in `Finset.sumsetSizeSet ℤ h k`
for all `h : ℕ+` and `k ≥ 1`, realized by the arithmetic interval `Finset.Icc 0 (k - 1 : ℤ)`. -/
theorem lower_endpoint_mem_sumsetSizeSet {h : ℕ+} {k : ℕ} (hk : 1 ≤ k) :
    (h : ℕ) * k - (h : ℕ) + 1 ∈ Finset.sumsetSizeSet ℤ h k := by
  let A : Finset ℤ := Finset.Icc (0 : ℤ) ((k : ℤ) - 1)
  have hcard : A.card = k := by
    rw [Int.card_Icc]
    omega
  have hsum : ((h : ℕ) • A).card = (h : ℕ) * k - (h : ℕ) + 1 := by
    have hns : (h : ℕ) • A = Finset.Icc (0 : ℤ) ((h : ℤ) * ((k : ℤ) - 1)) := by
      simpa [A] using
        PaperLib.Finset.nsmul_Icc_int (a := (0 : ℤ)) (b := (k : ℤ) - 1) (by omega) (h : ℕ)
    rw [hns, Int.card_Icc]
    have hpos : (h : ℕ) ≤ (h : ℕ) * k := Nat.le_mul_of_pos_right _ hk
    have hnat : (h : ℤ) * ((k : ℤ) - 1) + 1 - 0 = (((h : ℕ) * (k - 1) + 1 : ℕ) : ℤ) := by
      push_cast [hk]
      ring
    rw [hnat, Int.toNat_natCast, Nat.mul_sub_left_distrib, Nat.mul_one]
  exact ⟨A, hcard, by simpa [Finset.pnatSumset_eq_nsmul] using hsum⟩

private lemma base_repr_unique (b : ℕ) (hb : 2 ≤ b) :
    ∀ (k : ℕ) (c d : Fin k → ℕ),
      (∀ i, c i < b) → (∀ i, d i < b) →
      ∑ i : Fin k, (c i : ℤ) * (b : ℤ) ^ i.1 = ∑ i : Fin k, (d i : ℤ) * (b : ℤ) ^ i.1 →
      c = d := by
  intro k
  induction k with
  | zero =>
    intro c d _ _ _
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    intro c d hc hd hsum
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ] at hsum
    have hc0 : (c 0 : ℤ) % (b : ℤ) = (c 0 : ℤ) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (hc 0))
    have hd0 : (d 0 : ℤ) % (b : ℤ) = (d 0 : ℤ) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (hd 0))
    have hpow_succ : ∀ i : Fin n, (b : ℤ) ^ (i.1 + 1) = (b : ℤ) * (b : ℤ) ^ i.1 :=
      fun i ↦ by ring
    have hmod : (c 0 : ℤ) = (d 0 : ℤ) := by
      have h1 : (∑ i : Fin n, (c i.succ : ℤ) * (b : ℤ) ^ (i.1 + 1)) % (b : ℤ) = 0 := by
        have hfact : ∑ i : Fin n, (c i.succ : ℤ) * (b : ℤ) ^ (i.1 + 1) =
            (b : ℤ) * ∑ i : Fin n, (c i.succ : ℤ) * (b : ℤ) ^ i.1 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hpow_succ, mul_left_comm]
        rw [hfact, Int.mul_emod_right]
      have h2 : (∑ i : Fin n, (d i.succ : ℤ) * (b : ℤ) ^ (i.1 + 1)) % (b : ℤ) = 0 := by
        have hfact : ∑ i : Fin n, (d i.succ : ℤ) * (b : ℤ) ^ (i.1 + 1) =
            (b : ℤ) * ∑ i : Fin n, (d i.succ : ℤ) * (b : ℤ) ^ i.1 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hpow_succ, mul_left_comm]
        rw [hfact, Int.mul_emod_right]
      have hcongr := congrArg (· % (b : ℤ)) hsum
      rw [Int.add_emod, h1, add_zero, Int.emod_emod, hc0] at hcongr
      rw [Int.add_emod, h2, add_zero, Int.emod_emod, hd0] at hcongr
      exact hcongr
    have hc0_eq : c 0 = d 0 := Int.ofNat.inj hmod
    have hrest : (b : ℤ) * ∑ i : Fin n, (c i.succ : ℤ) * (b : ℤ) ^ i.1 =
        (b : ℤ) * ∑ i : Fin n, (d i.succ : ℤ) * (b : ℤ) ^ i.1 := by
      simp_rw [Finset.mul_sum]
      have hsum' : ∑ i : Fin n, (c i.succ : ℤ) * (b : ℤ) ^ (i.1 + 1) =
          ∑ i : Fin n, (d i.succ : ℤ) * (b : ℤ) ^ (i.1 + 1) := by linarith
      simpa [hpow_succ, mul_left_comm, mul_comm, mul_assoc] using hsum'
    have hb_ne : (b : ℤ) ≠ 0 := by omega
    have htail := ih (fun i ↦ c i.succ) (fun i ↦ d i.succ)
      (fun i ↦ hc i.succ) (fun i ↦ hd i.succ) (mul_left_cancel₀ hb_ne hrest)
    funext i
    refine Fin.cases hc0_eq (fun j ↦ congrFun htail j) i

private lemma pow_strictMono_int (b : ℕ) (hb : 2 ≤ b) : StrictMono (fun i : ℕ ↦ (b : ℤ) ^ i) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    have hpos : (0 : ℤ) < (b : ℤ) ^ n := pow_pos (by omega) n
    have hb1 : (1 : ℤ) < (b : ℤ) := by omega
    rw [pow_succ]
    nlinarith

/-- The upper endpoint `Nat.choose (h + k - 1) h` lies in `Finset.sumsetSizeSet ℤ h k` for all
`h : ℕ+` and `k ≥ 1`, realized by the `B_h`-set `{(h + 1)^0, (h + 1)^1, ..., (h + 1)^(k - 1)}`.
-/
theorem upper_endpoint_mem_sumsetSizeSet {h : ℕ+} {k : ℕ} :
    Nat.choose ((h : ℕ) + k - 1) h ∈ Finset.sumsetSizeSet ℤ h k := by
  classical
  let b : ℕ := (h : ℕ) + 1
  have hb : 2 ≤ b := by have := h.pos; dsimp [b]; omega
  let p : Fin k → ℤ := fun i ↦ (b : ℤ) ^ i.1
  let A : Finset ℤ := Finset.univ.image p
  have hp_inj : Function.Injective p := by
    intro i j hij
    exact Fin.ext ((pow_strictMono_int b hb).injective hij)
  have hcard : A.card = k := by
    rw [Finset.card_image_of_injective Finset.univ hp_inj, Finset.card_fin]
  let eval : Sym (Fin k) h → ℤ := fun m ↦ (m.1.map p).sum
  have heval_eq : ((h : ℕ) • A) = Finset.univ.image eval := by
    have hrec : ∀ (n : ℕ), n • A =
        (Finset.univ : Finset (Sym (Fin k) n)).image (fun m ↦ (m.1.map p).sum) := by
      intro n
      induction n with
      | zero =>
        rw [zero_nsmul]
        ext z
        simp only [Finset.mem_zero, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro rfl
          exact ⟨Sym.nil, rfl⟩
        · rintro ⟨m, rfl⟩
          rw [Sym.eq_nil_of_card_zero m]
          simp
      | succ t ih =>
        rw [succ_nsmul, ih]
        ext z
        simp only [Finset.mem_add, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨u, ⟨m, rfl⟩, v, hv, rfl⟩
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
          refine ⟨Sym.cons i m, ?_⟩
          simp [Sym.coe_cons, add_comm]
        · rintro ⟨m, rfl⟩
          have hne : m.1 ≠ 0 := fun hem ↦ by
            have hcard0 := m.2
            rw [hem, Multiset.card_zero] at hcard0
            omega
          obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero hne
          let m' : Multiset (Fin k) := m.1.erase i
          have hm' : i ::ₘ m' = m.1 := Multiset.cons_erase hi
          have hm'_card : m'.card = t := by
            have hcard1 := congrArg Multiset.card hm'
            rw [Multiset.card_cons, m.2] at hcard1
            omega
          refine ⟨(m'.map p).sum, ⟨⟨m', hm'_card⟩, rfl⟩, p i, ?_, ?_⟩
          · exact Finset.mem_image_of_mem p (Finset.mem_univ i)
          · rw [← hm', Multiset.map_cons, Multiset.sum_cons, add_comm]
    exact hrec (h : ℕ)
  have hmultiset_sum : ∀ s : Multiset (Fin k),
      (s.map p).sum = ∑ i : Fin k, ((s.count i : ℕ) : ℤ) * (b : ℤ) ^ i.1 := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons a s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih]
      dsimp [p]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      symm
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      have hother : ∑ i ∈ Finset.univ.erase a,
          (((a ::ₘ s).count i : ℕ) : ℤ) * (b : ℤ) ^ i.1 =
          ∑ i ∈ Finset.univ.erase a, ((s.count i : ℕ) : ℤ) * (b : ℤ) ^ i.1 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hi)]
      rw [hother, Multiset.count_cons_self]
      push_cast
      ring
  have heval_sum : ∀ m : Sym (Fin k) h,
      eval m = ∑ i : Fin k, ((m.1.count i : ℕ) : ℤ) * (b : ℤ) ^ i.1 :=
    fun m ↦ hmultiset_sum m.1
  have heval_inj : Function.Injective eval := by
    intro m₁ m₂ hEq
    rw [heval_sum m₁, heval_sum m₂] at hEq
    have hlt₁ : ∀ i : Fin k, m₁.1.count i < b := fun i ↦
      Nat.lt_succ_of_le ((Multiset.count_le_card i m₁.1).trans_eq m₁.2)
    have hlt₂ : ∀ i : Fin k, m₂.1.count i < b := fun i ↦
      Nat.lt_succ_of_le ((Multiset.count_le_card i m₂.1).trans_eq m₂.2)
    have hcounts := base_repr_unique b hb k _ _ hlt₁ hlt₂ hEq
    apply Subtype.ext
    rw [Multiset.ext]
    intro i
    exact congrFun hcounts i
  have hsum_card : ((h : ℕ) • A).card = Nat.choose ((h : ℕ) + k - 1) h := by
    rw [heval_eq, Finset.card_image_of_injective Finset.univ heval_inj, Finset.card_univ,
      Sym.card_sym_eq_choose, Fintype.card_fin, add_comm]
  exact ⟨A, hcard, by simpa [Finset.pnatSumset_eq_nsmul] using hsum_card⟩

/-- Trivial bounding interval for `Finset.sumsetSizeSet ℤ h k` together with realization of both
endpoints for every `h : ℕ+` and `k ≥ 1`. -/
theorem trivial_bound {h : ℕ+} {k : ℕ} (hk : 1 ≤ k) :
    Finset.sumsetSizeSet ℤ h k ⊆
        Set.Icc ((h : ℕ) * k - (h : ℕ) + 1) (Nat.choose ((h : ℕ) + k - 1) h) ∧
      ((h : ℕ) * k - (h : ℕ) + 1) ∈ Finset.sumsetSizeSet ℤ h k ∧
      Nat.choose ((h : ℕ) + k - 1) h ∈ Finset.sumsetSizeSet ℤ h k := by
  have hsub := Finset.sumsetSizeSet_int_subset_Icc h hk
  have hmul : (h : ℕ) * (k - 1) + 1 = (h : ℕ) * k - (h : ℕ) + 1 := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [hmul] at hsub
  exact ⟨hsub, lower_endpoint_mem_sumsetSizeSet hk, upper_endpoint_mem_sumsetSizeSet⟩

end TrivialBound

section MissingDelta

/-- For `k ≥ 3`, the missing-block set `Finset.rajagopalMissingSet 3 k` equals `{3 * k - 1}`. -/
theorem rajagopalMissingSet_three {k : ℕ} (hk : 3 ≤ k) :
    Finset.rajagopalMissingSet 3 k = {3 * k - 1} := by
  ext t
  rw [Finset.mem_rajagopalMissingSet_iff, Finset.mem_singleton]
  have hmin : min 3 k - 2 = 1 := by omega
  rw [hmin]
  constructor
  · rintro ⟨ℓ, hℓ, hlo, hhi⟩
    have hℓ0 : ℓ = 0 := by omega
    subst hℓ0
    omega
  · intro ht
    refine ⟨0, by omega, ?_, ?_⟩ <;> omega

/-- Bounds on any element `t ∈ Finset.rajagopalMissingSet h k`:
`h * (k - 1) + 2 ≤ t` and `t ≤ 2 * h * k - 3 * h - k + 2`. -/
theorem mem_rajagopalMissingSet_bounds {h k t : ℕ} (ht : t ∈ Finset.rajagopalMissingSet h k) :
    h * (k - 1) + 2 ≤ t ∧ t ≤ 2 * h * k - 3 * h - k + 2 := by
  rw [Finset.mem_rajagopalMissingSet_iff] at ht
  obtain ⟨ℓ, hℓ, hlo, hhi⟩ := ht
  have hh3 : 3 ≤ h := by omega
  have hk3 : 3 ≤ k := by omega
  have hℓk : ℓ ≤ k - 3 := by omega
  have hℓh : ℓ ≤ h - 3 := by omega
  constructor
  · omega
  · have hsub_le : 3 * h + k ≤ 2 * h * k := by nlinarith
    have hbound : h * (k - 1) + 1 + ℓ * h + (h - 2 - ℓ) ≤ 2 * h * k - 3 * h - k + 2 := by
      have hℓk_z : (ℓ : ℤ) ≤ (k : ℤ) - 3 := by omega
      have hhh_z : (3 : ℤ) ≤ (h : ℤ) := by omega
      rw [Nat.sub_sub, Nat.sub_sub]
      zify [show 1 ≤ k by omega, show 2 + ℓ ≤ h by omega, hsub_le]
      nlinarith
    exact le_trans hhi hbound

private lemma sum_range_sub_eq_choose (n : ℕ) :
    ∑ ℓ ∈ Finset.range n, (n - ℓ) = Nat.choose (n + 1) 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero]
    have hshift : ∀ ℓ ∈ Finset.range m, m + 1 - (ℓ + 1) = m - ℓ := fun ℓ _ ↦ by omega
    rw [Finset.sum_congr rfl hshift, ih]
    have htri : Nat.choose (m + 2) 2 = Nat.choose (m + 1) 1 + Nat.choose (m + 1) 2 :=
      Nat.choose_succ_succ (m + 1) 1
    rw [Nat.choose_one_right] at htri
    rw [show m + 1 + 1 = m + 2 by omega]
    omega

/-- When `2 ≤ h ≤ k`, the missing-block set `Finset.rajagopalMissingSet h k` has cardinality
`Nat.choose (h - 1) 2`. -/
theorem rajagopalMissingSet_card {h k : ℕ} (hh : 2 ≤ h) (hk : h ≤ k) :
    (Finset.rajagopalMissingSet h k).card = Nat.choose (h - 1) 2 := by
  rw [Finset.rajagopalMissingSet_def, min_eq_left hk]
  let B : ℕ → Finset ℕ := fun ℓ ↦
    Finset.Icc (h * (k - 1) + 1 + ℓ * h + 1) (h * (k - 1) + 1 + ℓ * h + (h - 2 - ℓ))
  have hdisj : (Finset.range (h - 2) : Set ℕ).PairwiseDisjoint B := by
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
    rw [Finset.mem_coe, Finset.mem_range] at hℓ₁ hℓ₂
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    simp only [B, Finset.mem_Icc] at ht₁ ht₂
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : ℓ₁ * h + h ≤ ℓ₂ * h := by simpa [Nat.add_mul, one_mul] using Nat.mul_le_mul_right h hlt
      omega
    · have : ℓ₂ * h + h ≤ ℓ₁ * h := by simpa [Nat.add_mul, one_mul] using Nat.mul_le_mul_right h hlt
      omega
  change ((Finset.range (h - 2)).biUnion B).card = Nat.choose (h - 1) 2
  rw [Finset.card_biUnion hdisj]
  have hterm : ∀ ℓ ∈ Finset.range (h - 2), (B ℓ).card = h - 2 - ℓ := by
    intro ℓ hℓ
    rw [Finset.mem_range] at hℓ
    dsimp [B]
    rw [Nat.card_Icc]
    omega
  rw [Finset.sum_congr rfl hterm, sum_range_sub_eq_choose (h - 2), show h - 2 + 1 = h - 1 by omega]

end MissingDelta

section IntervalUnionCardinality

/-- Exact cardinality of a union of closed integer intervals `[L t, R t]` (`0 ≤ t ≤ n`) whose
left endpoints `L` and right endpoints `R` are both strictly increasing. -/
theorem card_biUnion_Icc_int_of_strictMono {n : ℕ} {L R : ℕ → ℤ}
    (hLR : ∀ t ≤ n, L t ≤ R t)
    (hL_mono : ∀ t < n, L t < L (t + 1))
    (hR_mono : ∀ t < n, R t < R (t + 1)) :
    ((Finset.range (n + 1)).biUnion fun t ↦ Finset.Icc (L t) (R t)).card =
      (R 0 - L 0).toNat + 1 +
        ∑ t ∈ Finset.range n, min (R (t + 1) - R t).toNat ((R (t + 1) - L (t + 1)).toNat + 1) := by
  induction n with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.singleton_biUnion, Finset.range_zero,
      Finset.sum_empty, add_zero]
    rw [Int.card_Icc]
    have h0 := hLR 0 le_rfl
    omega
  | succ m ih =>
    have hLRm : ∀ t ≤ m, L t ≤ R t := fun t ht ↦ hLR t (Nat.le_succ_of_le ht)
    have hLm : ∀ t < m, L t < L (t + 1) := fun t ht ↦ hL_mono t (Nat.lt_succ_of_lt ht)
    have hRm : ∀ t < m, R t < R (t + 1) := fun t ht ↦ hR_mono t (Nat.lt_succ_of_lt ht)
    have hih := ih hLRm hLm hRm
    let U := (Finset.range (m + 1)).biUnion fun t ↦ Finset.Icc (L t) (R t)
    let I := Finset.Icc (L (m + 1)) (R (m + 1))
    have hunion : (Finset.range (m + 2)).biUnion (fun t ↦ Finset.Icc (L t) (R t)) = U ∪ I := by
      rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
    have hU_le : ∀ z ∈ U, z ≤ R m := by
      intro z hz
      rw [Finset.mem_biUnion] at hz
      obtain ⟨t, ht, hzt⟩ := hz
      rw [Finset.mem_range] at ht
      rw [Finset.mem_Icc] at hzt
      have hRt : R t ≤ R m := by
        have hrec : ∀ k ≤ m, ∀ u ≤ k, R u ≤ R k := by
          intro k hk
          induction k with
          | zero =>
            intro u hu
            have hu0 : u = 0 := by omega
            rw [hu0]
          | succ k' ihk =>
            intro u hu
            rcases Nat.eq_or_lt_of_le hu with rfl | hlt
            · exact le_rfl
            · have hle1 := ihk (Nat.le_of_succ_le hk) u (by omega)
              have hlt2 := hRm k' (by omega)
              exact le_trans hle1 hlt2.le
        exact hrec m le_rfl t (by omega)
      exact le_trans hzt.2 hRt
    have hI_in_U : Finset.Icc (L m) (R m) ⊆ U := by
      intro z hz
      exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m), hz⟩
    have hLm_lt : L m < L (m + 1) := hL_mono m (Nat.lt_succ_self m)
    have hRm_lt : R m < R (m + 1) := hR_mono m (Nat.lt_succ_self m)
    have hLR_last : L (m + 1) ≤ R (m + 1) := hLR (m + 1) le_rfl
    have hI_sdiff : I \ U = Finset.Icc (max (L (m + 1)) (R m + 1)) (R (m + 1)) := by
      ext z
      simp only [Finset.mem_sdiff, I, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hzL, hzR⟩, hzU⟩
        refine ⟨max_le_iff.mpr ⟨hzL, ?_⟩, hzR⟩
        by_contra hnot
        push Not at hnot
        have hz_le_Rm : z ≤ R m := by omega
        exact hzU (hI_in_U (Finset.mem_Icc.mpr ⟨by omega, hz_le_Rm⟩))
      · rintro ⟨hzlo, hzR⟩
        refine ⟨⟨le_trans (le_max_left _ _) hzlo, hzR⟩, fun hzU ↦ ?_⟩
        have hz_le := hU_le z hzU
        have := le_trans (le_max_right _ _) hzlo
        omega
    have hcard_split : (U ∪ I).card = U.card + (I \ U).card := by
      have hU_sub : U ∪ I = U ∪ (I \ U) := by
        ext z
        simp only [Finset.mem_union, Finset.mem_sdiff]
        tauto
      rw [hU_sub, Finset.card_union_of_disjoint disjoint_sdiff_self_right]
    have hcard_sdiff : (I \ U).card =
        min (R (m + 1) - R m).toNat ((R (m + 1) - L (m + 1)).toNat + 1) := by
      rw [hI_sdiff, Int.card_Icc]
      rcases le_or_gt (L (m + 1)) (R m + 1) with hov | hgap
      · rw [max_eq_right hov]
        omega
      · rw [max_eq_left hgap.le]
        omega
    rw [hunion, hcard_split, hih, hcard_sdiff, Finset.sum_range_succ, add_assoc]

end IntervalUnionCardinality

end Papers.arxiv_2510_23022
