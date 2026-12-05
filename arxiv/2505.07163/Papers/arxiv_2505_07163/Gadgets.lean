module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia G. Berloff, "Exact Spin Elimination
   for Quadratic and k-Local Ising Optimization", arXiv:2505.07163,
   https://arxiv.org/abs/2505.07163. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_07163.Elimination
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spin-Elimination Gadgets, Symmetric `n`-Spin Formula, and Worked Example

This module formalizes all spin-elimination gadgets in Section 2 (`main.tex:191-418`) and
Appendix A.3 (`main.tex:945-963`) of Natalia G. Berloff, *Exact Spin Elimination for Quadratic
and k-Local Ising Optimization* (`arXiv:2505.07163`).

## Main results

* `Papers.arxiv_2505_07163.twoSpinGadget`: Eq. `2gadget` (`main.tex:195`).
* `Papers.arxiv_2505_07163.twoSpinFieldGadget`: Eq. `2gadgetB` (`main.tex:200-202`).
* `Papers.arxiv_2505_07163.threeSpinGadget`: Eq. `3gadget` (`main.tex:207`).
* `Papers.arxiv_2505_07163.fullyCoupledTripletGadget`: Eq. `kgadget` (`main.tex:214,392`).
* `Papers.arxiv_2505_07163.symSpinCoeff`, `fourierCoeff_neg_abs_sum_eq_symSpinCoeff`, and
  `symmetric_n_spin_gadget`: exact closed-form `n`-spin symmetric multilinear expansion
  (Eqs. `c2k` and `c2k-full`, `main.tex:243-260`), plus the `n = 2, 3, 4` specializations.
* `Papers.arxiv_2505_07163.signed_spin_gadget`: exact expansion for `σ_i ∈ {±1}`
  (`main.tex:280-320`), plus the `n = 3, 4` signed examples (`main.tex:322-371`).
* `Papers.arxiv_2505_07163.signed_zero_coupling_literal_counterexample` and
  `signed_zero_coupling_support_expansion`: Formalization Note 1 documenting that when some
  `σ_i = 0`, the literal `c_{2k}(n)` formula fails, while restricting to the nonzero support
  `U = {i | σ_i ≠ 0}` yields the exact multilinear expansion.
* `Papers.arxiv_2505_07163.twoBodyGadget` and `threeBodyGadget`: Appendix A.3 Eqs.
  `two-body` and `three-body` (`main.tex:952,961`).
* `Papers.arxiv_2505_07163.exampleHI0_elim_s1_gadget`, `exampleHI0_elim_all`, and
  `exampleHI0_unique_groundState`: complete verification of the Section 2 worked example
  `H_I^{(0)}` (`main.tex:399-417`).
-/

public section

namespace Papers.arxiv_2505_07163

open Cslib.BitString

/-! ### Two-spin, three-spin, and fully coupled triplet gadgets (Section 2) -/

/-- Two-spin zero-field elimination gadget (Section 2, Eq. `2gadget`, `main.tex:195`):
`-|b s_b + c s_c| = -(1/2) [|b + c| + |b - c| + s_b s_c (|b + c| - |b - c|)]`. -/
theorem twoSpinGadget (b c : ℝ) {sb sc : ℝ} (hsb : IsSpin sb) (hsc : IsSpin sc) :
    -|b * sb + c * sc| =
      -(1 / 2 : ℝ) * (|b + c| + |b - c| + sb * sc * (|b + c| - |b - c|)) := by
  rcases (isSpin_iff _).mp hsb with rfl | rfl <;> rcases (isSpin_iff _).mp hsc with rfl | rfl
  · ring_nf
  · have h : b * 1 + c * -1 = b - c := by ring
    rw [h]; ring
  · have h : b * -1 + c * 1 = -(b - c) := by ring
    rw [h, abs_neg]; ring
  · have h : b * -1 + c * -1 = -(b + c) := by ring
    rw [h, abs_neg]; ring

/-- Binary-indexed auxiliary weights `h_{σ₁σ₀} = (1/4)|a + σ₁ b + σ₀ c|` with `-1 ↦ 0` and
`+1 ↦ 1`, so `h_0 = |a-b-c|/4`, `h_1 = |a-b+c|/4`, `h_2 = |a+b-c|/4`, `h_3 = |a+b+c|/4`
(Section 2, `main.tex:202`). -/
noncomputable def gadgetH2 (a b c : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => |a - b - c| / 4
  | ⟨1, _⟩ => |a - b + c| / 4
  | ⟨2, _⟩ => |a + b - c| / 4
  | ⟨3, _⟩ => |a + b + c| / 4

/-- Two-spin elimination gadget with external field on `s_a`
(Section 2, Eq. `2gadgetB`, `main.tex:198-202`), valid for all real `a, b, c`. -/
theorem twoSpinFieldGadget (a b c : ℝ) {sb sc : ℝ} (hsb : IsSpin sb) (hsc : IsSpin sc) :
    -|a + b * sb + c * sc| =
      -(gadgetH2 a b c 0 + gadgetH2 a b c 1 + gadgetH2 a b c 2 + gadgetH2 a b c 3) +
      (-gadgetH2 a b c 0 + gadgetH2 a b c 1 + gadgetH2 a b c 2 - gadgetH2 a b c 3) * sb * sc +
      (gadgetH2 a b c 0 + gadgetH2 a b c 1 - gadgetH2 a b c 2 - gadgetH2 a b c 3) * sb +
      (gadgetH2 a b c 0 - gadgetH2 a b c 1 + gadgetH2 a b c 2 - gadgetH2 a b c 3) * sc := by
  simp only [gadgetH2]
  rcases (isSpin_iff _).mp hsb with rfl | rfl <;> rcases (isSpin_iff _).mp hsc with rfl | rfl
  · have h : a + b * 1 + c * 1 = a + b + c := by ring
    rw [h]; ring
  · have h : a + b * 1 + c * -1 = a + b - c := by ring
    rw [h]; ring
  · have h : a + b * -1 + c * 1 = a - b + c := by ring
    rw [h]; ring
  · have h : a + b * -1 + c * -1 = a - b - c := by ring
    rw [h]; ring

/-- Three-spin elimination gadget (Section 2, Eq. `3gadget`, `main.tex:204-208`), valid for all
real `b, c, d`. -/
theorem threeSpinGadget (b c d : ℝ) {sb sc sd : ℝ}
    (hsb : IsSpin sb) (hsc : IsSpin sc) (hsd : IsSpin sd) :
    -|b * sb + c * sc + d * sd| =
      -(gadgetH2 b c d 0 + gadgetH2 b c d 1 + gadgetH2 b c d 2 + gadgetH2 b c d 3) +
      (gadgetH2 b c d 0 + gadgetH2 b c d 1 - gadgetH2 b c d 2 - gadgetH2 b c d 3) * sb * sc +
      (gadgetH2 b c d 0 - gadgetH2 b c d 1 + gadgetH2 b c d 2 - gadgetH2 b c d 3) * sb * sd +
      (-gadgetH2 b c d 0 + gadgetH2 b c d 1 + gadgetH2 b c d 2 - gadgetH2 b c d 3) * sc * sd := by
  have h1 := twoSpinFieldGadget b c d (hsb.mul hsc) (hsb.mul hsd)
  have hsb2 : sb * sb = 1 := hsb.mul_self
  have hlhs : |b * sb + c * sc + d * sd| = |b + c * (sb * sc) + d * (sb * sd)| := by
    have hmul : b * sb + c * sc + d * sd = sb * (b + c * (sb * sc) + d * (sb * sd)) := by
      calc b * sb + c * sc + d * sd
          = b * sb + c * ((sb * sb) * sc) + d * ((sb * sb) * sd) := by rw [hsb2, one_mul, one_mul]
        _ = sb * (b + c * (sb * sc) + d * (sb * sd)) := by ring
    rw [hmul, abs_mul, hsb.abs_eq_one, one_mul]
  rw [hlhs, h1]
  have hprod : sb * sc * (sb * sd) = sc * sd := by
    calc sb * sc * (sb * sd) = (sb * sb) * (sc * sd) := by ring
      _ = sc * sd := by rw [hsb2, one_mul]
  calc -(gadgetH2 b c d 0 + gadgetH2 b c d 1 + gadgetH2 b c d 2 + gadgetH2 b c d 3) +
      (-gadgetH2 b c d 0 + gadgetH2 b c d 1 + gadgetH2 b c d 2 - gadgetH2 b c d 3) *
        (sb * sc) * (sb * sd) +
      (gadgetH2 b c d 0 + gadgetH2 b c d 1 - gadgetH2 b c d 2 - gadgetH2 b c d 3) * (sb * sc) +
      (gadgetH2 b c d 0 - gadgetH2 b c d 1 + gadgetH2 b c d 2 - gadgetH2 b c d 3) * (sb * sd)
      = -(gadgetH2 b c d 0 + gadgetH2 b c d 1 + gadgetH2 b c d 2 + gadgetH2 b c d 3) +
        (-gadgetH2 b c d 0 + gadgetH2 b c d 1 + gadgetH2 b c d 2 - gadgetH2 b c d 3) *
          (sb * sc * (sb * sd)) +
        (gadgetH2 b c d 0 + gadgetH2 b c d 1 - gadgetH2 b c d 2 - gadgetH2 b c d 3) * sb * sc +
        (gadgetH2 b c d 0 - gadgetH2 b c d 1 + gadgetH2 b c d 2 - gadgetH2 b c d 3) * sb * sd := by
          ring
    _ = -(gadgetH2 b c d 0 + gadgetH2 b c d 1 + gadgetH2 b c d 2 + gadgetH2 b c d 3) +
        (gadgetH2 b c d 0 + gadgetH2 b c d 1 - gadgetH2 b c d 2 - gadgetH2 b c d 3) * sb * sc +
        (gadgetH2 b c d 0 - gadgetH2 b c d 1 + gadgetH2 b c d 2 - gadgetH2 b c d 3) * sb * sd +
        (-gadgetH2 b c d 0 + gadgetH2 b c d 1 + gadgetH2 b c d 2 - gadgetH2 b c d 3) * sc * sd := by
          rw [hprod]; ring

/-- `k`-local subgraph / fully coupled triplet gadget
(Section 2, Eq. `kgadget`, `main.tex:212-215` and `main.tex:390-394`). -/
theorem fullyCoupledTripletGadget (a b c : ℝ) {sb sc : ℝ} (hsb : IsSpin sb) (hsc : IsSpin sc) :
    -|a * sb * sc + b * sb + c * sc| =
      -(gadgetH2 a b c 0 + gadgetH2 a b c 1 + gadgetH2 a b c 2 + gadgetH2 a b c 3) +
      (gadgetH2 a b c 0 - gadgetH2 a b c 1 + gadgetH2 a b c 2 - gadgetH2 a b c 3) * sb +
      (gadgetH2 a b c 0 + gadgetH2 a b c 1 - gadgetH2 a b c 2 - gadgetH2 a b c 3) * sc +
      (-gadgetH2 a b c 0 + gadgetH2 a b c 1 + gadgetH2 a b c 2 - gadgetH2 a b c 3) * sb * sc := by
  simp only [gadgetH2]
  rcases (isSpin_iff _).mp hsb with rfl | rfl <;> rcases (isSpin_iff _).mp hsc with rfl | rfl
  · have h : a * 1 * 1 + b * 1 + c * 1 = a + b + c := by ring
    rw [h]; ring
  · have h : a * 1 * -1 + b * 1 + c * -1 = -(a - b + c) := by ring
    rw [h, abs_neg]; ring
  · have h : a * -1 * 1 + b * -1 + c * 1 = -(a + b - c) := by ring
    rw [h, abs_neg]; ring
  · have h : a * -1 * -1 + b * -1 + c * -1 = a - b - c := by ring
    rw [h]; ring

/-! ### Closed-form `n`-spin symmetric gadget (Section 2, Eqs. `c2k` and `c2k-full`) -/

/-- Closed-form Walsh–Hadamard coefficient `c_{2k}` of `F(s_1, ..., s_n) = -|s_1 + ... + s_n|`
for subsets of size `2k` (Section 2, Eq. `c2k`, `main.tex:243-250`). -/
noncomputable def symSpinCoeff (n k : ℕ) : ℝ :=
  (1 / ((2 : ℝ) ^ n * (Nat.choose n (2 * k) : ℝ))) *
    ∑ j ∈ Finset.range (n + 1),
      (Nat.choose n j : ℝ) * (-|(n : ℝ) - 2 * (j : ℝ)|) *
        ∑ r ∈ Finset.range (2 * k + 1),
          (Nat.choose j r : ℝ) * (Nat.choose (n - j) (2 * k - r) : ℝ) * (-1 : ℝ) ^ r

/-- For any subset `A ⊆ Fin n` of size `j`, the sum of `(-1) ^ |S ∩ A|` over all subsets
`S ⊆ Fin n` of size `m` equals `∑_{r=0}^m choose(j, r) choose(n - j, m - r) (-1)^r`. -/
private theorem sum_powersetCard_neg_one_pow_inter {n m : ℕ} (A : Finset (Fin n)) :
    ∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)), (-1 : ℝ) ^ (S ∩ A).card =
      ∑ r ∈ Finset.range (m + 1),
        (Nat.choose A.card r : ℝ) * (Nat.choose (n - A.card) (m - r) : ℝ) * (-1 : ℝ) ^ r := by
  classical
  have hmaps : ∀ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
      (S ∩ A).card ∈ Finset.range (m + 1) := by
    intro S hS
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact (Finset.card_le_card Finset.inter_subset_left).trans (Finset.mem_powersetCard.mp hS).2.le
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hconst : ∑ S ∈ (Finset.powersetCard m Finset.univ).filter (fun S => (S ∩ A).card = r),
      (-1 : ℝ) ^ (S ∩ A).card =
      (((Finset.powersetCard m Finset.univ).filter (fun S => (S ∩ A).card = r)).card : ℝ) *
        (-1 : ℝ) ^ r := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [(Finset.mem_filter.mp hS).2]
  rw [hconst]
  congr 1
  -- Bijection between `{S | |S| = m ∧ |S ∩ A| = r}` and `powersetCard r A × powersetCard (m-r) Aᶜ`.
  have hcard :
      ((Finset.powersetCard m (Finset.univ : Finset (Fin n))).filter
          (fun S => (S ∩ A).card = r)).card =
        (Finset.powersetCard r A ×ˢ Finset.powersetCard (m - r) Aᶜ).card := by
    refine Finset.card_bij (fun S _ => (S ∩ A, S \ A)) ?_ ?_ ?_
    · intro S hS
      obtain ⟨hSm, hSr⟩ := Finset.mem_filter.mp hS
      have hScard : S.card = m := (Finset.mem_powersetCard.mp hSm).2
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
      refine ⟨⟨Finset.inter_subset_right, hSr⟩, ⟨?_, ?_⟩⟩
      · intro x hx
        exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
      · dsimp only
        have hpart := Finset.card_sdiff_add_card_inter S A
        omega
    · intro S₁ _ S₂ _ hEq
      have h1 : S₁ ∩ A = S₂ ∩ A := congrArg Prod.fst hEq
      have h2 : S₁ \ A = S₂ \ A := congrArg Prod.snd hEq
      rw [← Finset.sdiff_union_inter S₁ A, ← Finset.sdiff_union_inter S₂ A, h1, h2]
    · rintro ⟨B, C⟩ hBC
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hBC
      obtain ⟨⟨hBA, hBr⟩, ⟨hCAc, hCmr⟩⟩ := hBC
      have hdisj : Disjoint B C := by
        rw [Finset.disjoint_left]
        intro x hxB hxC
        exact Finset.mem_compl.mp (hCAc hxC) (hBA hxB)
      refine ⟨B ∪ C, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powersetCard]
        have hinter : (B ∪ C) ∩ A = B := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hxB | hxC, hxA⟩
            · exact hxB
            · exact False.elim (Finset.mem_compl.mp (hCAc hxC) hxA)
          · intro hxB
            exact ⟨Or.inl hxB, hBA hxB⟩
        refine ⟨⟨Finset.subset_univ _, ?_⟩, by rw [hinter, hBr]⟩
        rw [Finset.card_union_of_disjoint hdisj, hBr, hCmr]
        omega
      · ext x
        · simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hxB | hxC, hxA⟩
            · exact hxB
            · exact False.elim (Finset.mem_compl.mp (hCAc hxC) hxA)
          · intro hxB
            exact ⟨Or.inl hxB, hBA hxB⟩
        · simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hxB | hxC, hxA⟩
            · exact False.elim (hxA (hBA hxB))
            · exact hxC
          · intro hxC
            exact ⟨Or.inr hxC, Finset.mem_compl.mp (hCAc hxC)⟩
  rw [hcard, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_compl, Fintype.card_fin]
  push_cast
  rfl

/-- Helper: `∑ i : Fin n, signVal (s i) = n - 2 * |{i | s i = true}|`. -/
private theorem sum_signVal_eq_card_sub_two_mul {n : ℕ} (s : Fin n → Bool) :
    ∑ i : Fin n, signVal (s i) =
      (n : ℝ) - 2 * ((Finset.univ.filter (fun i : Fin n => s i = true)).card : ℝ) := by
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
    (fun i => s i = true) (fun i => signVal (s i))
  have ht : ∑ i ∈ Finset.univ.filter (fun i : Fin n => s i = true), signVal (s i) =
      -((Finset.univ.filter (fun i : Fin n => s i = true)).card : ℝ) := by
    trans ∑ _i ∈ Finset.univ.filter (fun i : Fin n => s i = true), (-1 : ℝ)
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2, signVal_true]
    · simp
  have hf : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬s i = true), signVal (s i) =
      ((Finset.univ.filter (fun i : Fin n => ¬s i = true)).card : ℝ) := by
    trans ∑ _i ∈ Finset.univ.filter (fun i : Fin n => ¬s i = true), (1 : ℝ)
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hfalse : s i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
      rw [hfalse, signVal_false]
    · simp
  have hcardsR : ((Finset.univ.filter (fun i : Fin n => s i = true)).card : ℝ) +
      ((Finset.univ.filter (fun i : Fin n => ¬s i = true)).card : ℝ) = (n : ℝ) := by
    have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun i => s i = true) (fun _ => (1 : ℝ))
    simpa [Fintype.card_fin] using h
  linarith

/-- For any two subsets `S₁, S₂ ⊆ Fin n` of the same cardinality, the symmetric function
`s ↦ -|∑ i, signVal (s i)|` has identical Walsh–Hadamard coefficients on `S₁` and `S₂`. -/
private theorem fourierCoeff_neg_abs_sum_eq_of_card_eq {n : ℕ} {S₁ S₂ : Finset (Fin n)}
    (hcard : S₁.card = S₂.card) :
    fourierCoeff (fun s : Fin n → Bool => -|∑ i : Fin n, signVal (s i)|) S₁ =
      fourierCoeff (fun s : Fin n → Bool => -|∑ i : Fin n, signVal (s i)|) S₂ := by
  classical
  have hcard_c : S₁ᶜ.card = S₂ᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hcard]
  obtain ⟨e₁⟩ := Fintype.truncEquivFinOfCardEq (by simp [hcard] : Fintype.card S₁ = S₂.card)
  obtain ⟨e₂⟩ := Fintype.truncEquivFinOfCardEq (by simp : Fintype.card S₂ = S₂.card)
  let eS : {x // x ∈ S₁} ≃ {x // x ∈ S₂} := e₁.trans e₂.symm
  obtain ⟨ec₁⟩ := Fintype.truncEquivFinOfCardEq
    (by rw [Fintype.card_coe, hcard_c] : Fintype.card {x // x ∈ S₁ᶜ} = S₂ᶜ.card)
  obtain ⟨ec₂⟩ := Fintype.truncEquivFinOfCardEq
    (by rw [Fintype.card_coe] : Fintype.card {x // x ∈ S₂ᶜ} = S₂ᶜ.card)
  let eSc : {x // x ∉ S₁} ≃ {x // x ∉ S₂} :=
    (Equiv.subtypeEquivRight fun x => Finset.mem_compl.symm).trans
      (ec₁.trans (ec₂.symm.trans (Equiv.subtypeEquivRight fun x => Finset.mem_compl)))
  let σ : Fin n ≃ Fin n :=
    (Equiv.sumCompl (· ∈ S₁)).symm.trans ((Equiv.sumCongr eS eSc).trans (Equiv.sumCompl (· ∈ S₂)))
  have hmap : S₁.map σ.toEmbedding = S₂ := by
    ext y
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp [σ, hx, eS]
    · intro hy
      refine ⟨(eS.symm ⟨y, hy⟩).1, (eS.symm ⟨y, hy⟩).2, ?_⟩
      simp [σ, (eS.symm ⟨y, hy⟩).2]
  have hinv : (fun y : Fin n → Bool => -|∑ i : Fin n, signVal (y (σ.symm i))|) =
      fun y : Fin n → Bool => -|∑ i : Fin n, signVal (y i)| := by
    funext y
    congr 2
    exact Equiv.sum_comp σ.symm (fun i => signVal (y i))
  have hfc := fourierCoeff_comp_arrowCongr σ
    (fun s : Fin n → Bool => -|∑ i : Fin n, signVal (s i)|) S₁
  rw [hinv, hmap] at hfc
  exact hfc

/-- Exact closed-form Walsh–Hadamard coefficient of `-|s_1 + ... + s_n|` on any subset `S` of
even cardinality `2k` (Section 2, Eq. `c2k`, `main.tex:243-250`). -/
theorem fourierCoeff_neg_abs_sum_eq_symSpinCoeff {n k : ℕ} {S : Finset (Fin n)}
    (hS : S.card = 2 * k) :
    fourierCoeff (fun s : Fin n → Bool => -|∑ i : Fin n, signVal (s i)|) S =
      symSpinCoeff n k := by
  classical
  have h2k_le : 2 * k ≤ n := by
    rw [← hS]
    exact (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  have hchoose_pos : (0 : ℝ) < (Nat.choose n (2 * k) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos h2k_le)
  have hchoose_ne : (Nat.choose n (2 * k) : ℝ) ≠ 0 := ne_of_gt hchoose_pos
  have hsum_const :
      ∑ T ∈ Finset.powersetCard (2 * k) (Finset.univ : Finset (Fin n)),
        fourierCoeff (fun s : Fin n → Bool => -|∑ i : Fin n, signVal (s i)|) T =
      (Nat.choose n (2 * k) : ℝ) *
        fourierCoeff (fun s : Fin n → Bool => -|∑ i : Fin n, signVal (s i)|) S := by
    trans ∑ _T ∈ Finset.powersetCard (2 * k) (Finset.univ : Finset (Fin n)),
        fourierCoeff (fun s : Fin n → Bool => -|∑ i : Fin n, signVal (s i)|) S
    · refine Finset.sum_congr rfl fun T hT => ?_
      exact fourierCoeff_neg_abs_sum_eq_of_card_eq ((Finset.mem_powersetCard.mp hT).2.trans hS.symm)
    · rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
  -- Evaluate the sum over all `T` of size `2k` directly by double counting!
  have hsum_eval :
      ∑ T ∈ Finset.powersetCard (2 * k) (Finset.univ : Finset (Fin n)),
        fourierCoeff (fun s : Fin n → Bool => -|∑ i : Fin n, signVal (s i)|) T =
      (1 / (2 : ℝ) ^ n) *
        ∑ j ∈ Finset.range (n + 1),
          (Nat.choose n j : ℝ) * (-|(n : ℝ) - 2 * (j : ℝ)|) *
            ∑ r ∈ Finset.range (2 * k + 1),
              (Nat.choose j r : ℝ) * (Nat.choose (n - j) (2 * k - r) : ℝ) * (-1 : ℝ) ^ r := by
    simp only [fourierCoeff_eq_sum, Fintype.card_fin, div_eq_mul_inv, ← Finset.sum_mul]
    rw [one_mul, mul_comm ((2 : ℝ) ^ n)⁻¹]
    congr 1
    rw [Finset.sum_comm]
    -- Reindex configurations `s : Fin n → Bool` by the subset `A = {i | s i = true}`!
    let eBool : (Fin n → Bool) ≃ Finset (Fin n) :=
      { toFun := fun s => Finset.univ.filter (fun i => s i = true)
        invFun := fun A i => decide (i ∈ A)
        left_inv := fun s => by funext i; cases hs : s i <;> simp [hs]
        right_inv := fun A => by ext i; simp }
    have hreidx :
        ∑ s : Fin n → Bool,
          ∑ T ∈ Finset.powersetCard (2 * k) (Finset.univ : Finset (Fin n)),
            -|∑ i : Fin n, signVal (s i)| * chi ℝ T s =
        ∑ A : Finset (Fin n),
          (-|(n : ℝ) - 2 * (A.card : ℝ)|) *
            ∑ T ∈ Finset.powersetCard (2 * k) (Finset.univ : Finset (Fin n)),
              (-1 : ℝ) ^ (T ∩ A).card := by
      refine Fintype.sum_equiv eBool _ _ fun s => ?_
      rw [← Finset.mul_sum]
      congr 1
      · rw [sum_signVal_eq_card_sub_two_mul]
        rfl
      · refine Finset.sum_congr rfl fun T _ => ?_
        rw [chi_eq_prod_signVal]
        have hpart := Finset.prod_filter_mul_prod_filter_not T (fun i => s i = true)
          (fun i => signVal (s i))
        have hfilt : T.filter (fun i => s i = true) = T ∩ eBool s := by
          ext i; simp [eBool]
        have hp1 : ∏ i ∈ T.filter (fun i => s i = true), signVal (s i) =
            (-1 : ℝ) ^ (T ∩ eBool s).card := by
          rw [← hfilt]
          trans ∏ _i ∈ T.filter (fun i => s i = true), (-1 : ℝ)
          · refine Finset.prod_congr rfl fun i hi => ?_
            rw [(Finset.mem_filter.mp hi).2, signVal_true]
          · rw [Finset.prod_const]
        have hp2 : ∏ i ∈ T.filter (fun i => ¬s i = true), signVal (s i) = 1 := by
          refine Finset.prod_eq_one fun i hi => ?_
          have hf : s i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
          rw [hf, signVal_false]
        rw [← hpart, hp1, hp2, mul_one]
    rw [hreidx]
    simp_rw [sum_powersetCard_neg_one_pow_inter]
    -- Group subsets `A : Finset (Fin n)` by cardinality `j = A.card`!
    have hmaps : ∀ A ∈ (Finset.univ : Finset (Finset (Fin n))),
        A.card ∈ Finset.range (n + 1) := by
      intro A _
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact (Finset.card_le_univ A).trans_eq (Fintype.card_fin n)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hfilt : (Finset.univ : Finset (Finset (Fin n))).filter (fun A => A.card = j) =
        Finset.powersetCard j (Finset.univ : Finset (Fin n)) := by
      ext A; simp [Finset.mem_powersetCard]
    rw [hfilt]
    trans ∑ _A ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        (-|(n : ℝ) - 2 * (j : ℝ)|) *
          ∑ r ∈ Finset.range (2 * k + 1),
            (Nat.choose j r : ℝ) * (Nat.choose (n - j) (2 * k - r) : ℝ) * (-1 : ℝ) ^ r
    · refine Finset.sum_congr rfl fun A hA => ?_
      rw [(Finset.mem_powersetCard.mp hA).2]
    · rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_assoc]
  rw [hsum_const] at hsum_eval
  unfold symSpinCoeff
  have h2pow : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  field_simp at hsum_eval ⊢
  linarith

/-- General `n`-spin symmetric elimination gadget (Section 2, Eq. `c2k-full`, `main.tex:253-260`):
`-|s_1 + ... + s_n| = ∑_{k=0}^{⌊n/2⌋} c_{2k}(n) ∑_{|S|=2k} ∏_{i ∈ S} s_i`. -/
theorem symmetric_n_spin_gadget (n : ℕ) (s : Fin n → Bool) :
    -|∑ i : Fin n, signVal (s i)| =
      ∑ k ∈ Finset.range (n / 2 + 1),
        symSpinCoeff n k *
          ∑ S ∈ Finset.powersetCard (2 * k) (Finset.univ : Finset (Fin n)), chi ℝ S s := by
  classical
  have hfour := sum_fourierCoeff_mul_chi (fun x : Fin n → Bool => -|∑ i : Fin n, signVal (x i)|) s
  rw [← hfour]
  -- Split the sum over `Finset (Fin n)` by cardinality `m = S.card`
  have hmaps : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))),
      S.card ∈ Finset.range (n + 1) := by
    intro S _
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  -- Odd cardinalities vanish because `s ↦ -|∑ signVal (s i)|` is even!
  have hodd_zero : ∀ m ∈ Finset.range (n + 1), Odd m →
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = m),
        fourierCoeff (fun x : Fin n → Bool => -|∑ i : Fin n, signVal (x i)|) S * chi ℝ S s = 0 := by
    intro m _ hm
    refine Finset.sum_eq_zero fun S hS => ?_
    have hcard : S.card = m := (Finset.mem_filter.mp hS).2
    have hzero : fourierCoeff (fun x : Fin n → Bool => -|∑ i : Fin n, signVal (x i)|) S = 0 := by
      refine fourierCoeff_neg_abs_eq_zero_of_odd_card (Or.inr fun x => ?_) (hcard ▸ hm)
      simp [Finset.sum_neg_distrib]
    rw [hzero, zero_mul]
  -- Keep only even `m = 2 * k` for `k ∈ range (n / 2 + 1)`.
  have hfilt_even :
      ∑ m ∈ Finset.range (n + 1),
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = m),
          fourierCoeff (fun x : Fin n → Bool => -|∑ i : Fin n, signVal (x i)|) S * chi ℝ S s =
      ∑ m ∈ (Finset.range (n + 1)).filter (fun m => Even m),
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = m),
          fourierCoeff (fun x : Fin n → Bool => -|∑ i : Fin n, signVal (x i)|) S * chi ℝ S s := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro m hm hnot
    have hodd : Odd m := Nat.not_even_iff_odd.mp fun hev => hnot (Finset.mem_filter.mpr ⟨hm, hev⟩)
    exact hodd_zero m hm hodd
  rw [hfilt_even]
  symm
  refine Finset.sum_nbij (fun k => 2 * k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range]
    have hkle : k ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact ⟨by omega, ⟨k, by omega⟩⟩
  · intro k₁ _ k₂ _ h; dsimp only at h; omega
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Set.mem_image] at hm ⊢
    rcases hm.2 with ⟨k, rfl⟩
    exact ⟨k, by omega, by omega⟩
  · intro k _
    have hpow : (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = 2 * k) =
        Finset.powersetCard (2 * k) (Finset.univ : Finset (Fin n)) := by
      ext S; simp [Finset.mem_powersetCard]
    rw [hpow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [fourierCoeff_neg_abs_sum_eq_symSpinCoeff (Finset.mem_powersetCard.mp hS).2]

/-! ### Explicit `n = 2, 3, 4` symmetric illustrations (`main.tex:262-276`) -/

/-- `n = 2` symmetric illustration (`main.tex:264`): `-|s_1 + s_2| = -1 - s_1 s_2`. -/
theorem symmetric_two_spin {s1 s2 : ℝ} (h1 : IsSpin s1) (h2 : IsSpin s2) :
    -|s1 + s2| = -1 - s1 * s2 := by
  rcases (isSpin_iff _).mp h1 with rfl | rfl <;>
    rcases (isSpin_iff _).mp h2 with rfl | rfl <;> norm_num

/-- `n = 3` symmetric illustration (`main.tex:268`):
`-|s_1 + s_2 + s_3| = -3/2 - (1/2)(s_1 s_2 + s_2 s_3 + s_1 s_3)`. -/
theorem symmetric_three_spin {s1 s2 s3 : ℝ}
    (h1 : IsSpin s1) (h2 : IsSpin s2) (h3 : IsSpin s3) :
    -|s1 + s2 + s3| = -(3 / 2 : ℝ) - (1 / 2 : ℝ) * (s1 * s2 + s2 * s3 + s1 * s3) := by
  rcases (isSpin_iff _).mp h1 with rfl | rfl <;>
    rcases (isSpin_iff _).mp h2 with rfl | rfl <;>
    rcases (isSpin_iff _).mp h3 with rfl | rfl <;> norm_num

/-- `n = 4` symmetric illustration (`main.tex:272-275`):
`-|s_1 + s_2 + s_3 + s_4| = -3/2 - (1/2) ∑_{i<j} s_i s_j + (1/2) s_1 s_2 s_3 s_4`. -/
theorem symmetric_four_spin {s1 s2 s3 s4 : ℝ}
    (h1 : IsSpin s1) (h2 : IsSpin s2) (h3 : IsSpin s3) (h4 : IsSpin s4) :
    -|s1 + s2 + s3 + s4| =
      -(3 / 2 : ℝ)
        - (1 / 2 : ℝ) * (s1 * s2 + s1 * s3 + s1 * s4 + s2 * s3 + s2 * s4 + s3 * s4)
        + (1 / 2 : ℝ) * (s1 * s2 * s3 * s4) := by
  rcases (isSpin_iff _).mp h1 with rfl | rfl <;>
    rcases (isSpin_iff _).mp h2 with rfl | rfl <;>
    rcases (isSpin_iff _).mp h3 with rfl | rfl <;>
    rcases (isSpin_iff _).mp h4 with rfl | rfl <;> norm_num

/-! ### Signed `{±1}` and `{±1, 0}` coupling gadgets (`main.tex:280-371`) -/

/-- Exact multilinear expansion for signed `{±1}` couplings (Section 2, `main.tex:280-320`):
if `σ_i ∈ {±1}` for all `i`, then
`-|∑ σ_i s_i| = ∑_{k=0}^{⌊n/2⌋} c_{2k}(n) ∑_{|S|=2k} (∏_{i ∈ S} σ_i)(∏_{i ∈ S} s_i)`. -/
theorem signed_spin_gadget (n : ℕ) (σ : Fin n → Bool) (s : Fin n → Bool) :
    -|∑ i : Fin n, signVal (σ i) * signVal (s i)| =
      ∑ k ∈ Finset.range (n / 2 + 1),
        symSpinCoeff n k *
          ∑ S ∈ Finset.powersetCard (2 * k) (Finset.univ : Finset (Fin n)),
            chi ℝ S σ * chi ℝ S s := by
  let t : Fin n → Bool := fun i => σ i ^^ s i
  have hsum : ∑ i : Fin n, signVal (σ i) * signVal (s i) = ∑ i : Fin n, signVal (t i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [t]
  rw [hsum, symmetric_n_spin_gadget n t]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [chi_eq_prod_signVal, t, signVal_xor, Finset.prod_mul_distrib]

/-- Explicit signed `n = 3` example (`main.tex:324-340`):
`-|s_1 - s_2 + s_3| = -3/2 + (1/2)(s_1 s_2 + s_2 s_3 - s_1 s_3)`. -/
theorem signed_three_spin_example {s1 s2 s3 : ℝ}
    (h1 : IsSpin s1) (h2 : IsSpin s2) (h3 : IsSpin s3) :
    -|s1 - s2 + s3| = -(3 / 2 : ℝ) + (1 / 2 : ℝ) * (s1 * s2 + s2 * s3 - s1 * s3) := by
  rcases (isSpin_iff _).mp h1 with rfl | rfl <;>
    rcases (isSpin_iff _).mp h2 with rfl | rfl <;>
    rcases (isSpin_iff _).mp h3 with rfl | rfl <;> norm_num

/-- Explicit signed `n = 4` example (`main.tex:345-370`):
`-|s_1 - s_2 + s_3 - s_4| = -3/2 - (1/2) ∑_{i<j} (σ_i σ_j)(s_i s_j) + (1/2) s_1 s_2 s_3 s_4`
for `σ = (1, -1, 1, -1)`. -/
theorem signed_four_spin_example {s1 s2 s3 s4 : ℝ}
    (h1 : IsSpin s1) (h2 : IsSpin s2) (h3 : IsSpin s3) (h4 : IsSpin s4) :
    -|s1 - s2 + s3 - s4| =
      -(3 / 2 : ℝ)
        - (1 / 2 : ℝ) * (-s1 * s2 + s1 * s3 - s1 * s4 - s2 * s3 + s2 * s4 - s3 * s4)
        + (1 / 2 : ℝ) * (s1 * s2 * s3 * s4) := by
  rcases (isSpin_iff _).mp h1 with rfl | rfl <;>
    rcases (isSpin_iff _).mp h2 with rfl | rfl <;>
    rcases (isSpin_iff _).mp h3 with rfl | rfl <;>
    rcases (isSpin_iff _).mp h4 with rfl | rfl <;> norm_num

/-- **Formalization Note 1 (counterexample for `{±1, 0}` with literal `n`-spin coefficients,
`main.tex:280-319`)**: When `σ = (1, 1, 0)` (so `σ_3 = 0`) and `s = (1, -1, 1)`, the left-hand
side `-|1·1 + 1·(-1) + 0·1|` equals `0`, whereas substituting `σ = (1, 1, 0)` directly into
the `n = 3` expansion `c_0(3) + c_2(3) (σ_1 σ_2 s_1 s_2 + σ_1 σ_3 s_1 s_3 + σ_2 σ_3 s_2 s_3)`
evaluates to `-1 ≠ 0`. -/
theorem signed_zero_coupling_literal_counterexample :
    -|∑ i : Fin 3, (![1, 1, 0] : Fin 3 → ℝ) i *
        signVal ((![false, true, false] : Fin 3 → Bool) i)| ≠
      ∑ k ∈ Finset.range (3 / 2 + 1),
        symSpinCoeff 3 k *
          ∑ S ∈ Finset.powersetCard (2 * k) (Finset.univ : Finset (Fin 3)),
            (∏ i ∈ S, (![1, 1, 0] : Fin 3 → ℝ) i) * chi ℝ S ![false, true, false] := by
  have hlhs : -|∑ i : Fin 3, (![1, 1, 0] : Fin 3 → ℝ) i *
      signVal ((![false, true, false] : Fin 3 → Bool) i)| = 0 := by
    simp [Fin.sum_univ_three]
  have hc0 : symSpinCoeff 3 0 = -(3 / 2 : ℝ) := by
    unfold symSpinCoeff
    simp [Finset.sum_range_succ, Nat.choose]
    norm_num
  have hc1 : symSpinCoeff 3 1 = -(1 / 2 : ℝ) := by
    unfold symSpinCoeff
    simp [Finset.sum_range_succ, Nat.choose]
    norm_num
  have hsum2 :
      ∑ S ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 3)),
        (∏ i ∈ S, (![1, 1, 0] : Fin 3 → ℝ) i) * chi ℝ S ![false, true, false] = -1 := by
    have hsets : Finset.powersetCard 2 (Finset.univ : Finset (Fin 3)) =
        {{(0 : Fin 3), 1}, {(0 : Fin 3), 2}, {(1 : Fin 3), 2}} := by decide
    rw [hsets]
    have h1 : ({(0 : Fin 3), 1} : Finset (Fin 3)) ∉ ({{(0 : Fin 3), 2}, {(1 : Fin 3), 2}} :
        Finset (Finset (Fin 3))) := by decide
    have h2 : ({(0 : Fin 3), 2} : Finset (Fin 3)) ≠ {(1 : Fin 3), 2} := by decide
    rw [Finset.sum_insert h1, Finset.sum_pair h2]
    simp only [chi_eq_prod_signVal]
    rw [Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
      Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
      Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]
    norm_num
  have hrhs :
      ∑ k ∈ Finset.range (3 / 2 + 1),
        symSpinCoeff 3 k *
          ∑ S ∈ Finset.powersetCard (2 * k) (Finset.univ : Finset (Fin 3)),
            (∏ i ∈ S, (![1, 1, 0] : Fin 3 → ℝ) i) * chi ℝ S ![false, true, false] = -1 := by
    rw [show (3 / 2 + 1 : ℕ) = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.mul_zero, Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty,
      chi_empty, mul_one, hc0, hc1, hsum2]
    norm_num
  rw [hlhs, hrhs]
  norm_num

/-- **Formalization Note 1 (sharp repair for `{±1, 0}` couplings, `main.tex:280-320`)**:
For arbitrary `σ : Fin n → ℝ` with `∀ i, σ i = 1 ∨ σ i = -1 ∨ σ i = 0`, restricting to the
nonzero support `U = {i | σ i ≠ 0}` of cardinality `m = U.card` yields the exact multilinear
expansion with coefficients `symSpinCoeff m k`. -/
theorem signed_zero_coupling_support_expansion (n : ℕ) (σ : Fin n → ℝ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1 ∨ σ i = 0) (s : Fin n → Bool)
    (U : Finset (Fin n)) (hU : U = Finset.univ.filter (fun i => σ i ≠ 0)) :
    -|∑ i : Fin n, σ i * signVal (s i)| =
      ∑ k ∈ Finset.range (U.card / 2 + 1),
        symSpinCoeff U.card k *
          ∑ S ∈ Finset.powersetCard (2 * k) U, (∏ i ∈ S, σ i) * chi ℝ S s := by
  classical
  subst hU
  set U : Finset (Fin n) := Finset.univ.filter (fun i => σ i ≠ 0)
  obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq (Fintype.card_coe U)
  let σb : Fin U.card → Bool := fun j => decide (σ (e.symm j).1 = -1)
  let sb : Fin U.card → Bool := fun j => s (e.symm j).1
  have hσ_eq : ∀ j : Fin U.card, signVal (σb j) = σ (e.symm j).1 := by
    intro j
    have hne : σ (e.symm j).1 ≠ 0 := (Finset.mem_filter.mp (e.symm j).2).2
    rcases hσ (e.symm j).1 with h1 | hm1 | h0
    · have hne1 : (1 : ℝ) ≠ -1 := by norm_num
      simp [σb, h1, hne1]
    · simp [σb, hm1]
    · exact False.elim (hne h0)
  have hlhs : ∑ i : Fin n, σ i * signVal (s i) =
      ∑ j : Fin U.card, signVal (σb j) * signVal (sb j) := by
    have hsupp : ∑ i : Fin n, σ i * signVal (s i) = ∑ i ∈ U, σ i * signVal (s i) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ U) ?_
      intro i _ hiU
      have h0 : σ i = 0 := by
        by_contra hne
        exact hiU (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      simp [h0]
    rw [hsupp, ← Finset.sum_coe_sort U]
    refine Fintype.sum_equiv e _ _ fun x => ?_
    have hx : e.symm (e x) = x := e.symm_apply_apply x
    rw [hσ_eq (e x), hx]
    simp [sb, hx]
  rw [hlhs, signed_spin_gadget U.card σb sb]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  -- Reindex `powersetCard (2 * k) univ` on `Fin U.card` to `powersetCard (2 * k) U`.
  let mapSet : Finset (Fin U.card) → Finset (Fin n) :=
    fun T => T.image (fun j => (e.symm j).1)
  refine Finset.sum_nbij mapSet ?_ ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_powersetCard] at hT ⊢
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact (e.symm j).2
    · rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => e.symm.injective (Subtype.ext h)), hT.2]
  · intro T₁ _ T₂ _ hEq
    ext j
    have hinj : Function.Injective (fun j : Fin U.card => (e.symm j).1) :=
      fun j₁ j₂ h => e.symm.injective (Subtype.ext h)
    have hmem : (e.symm j).1 ∈ mapSet T₁ ↔ (e.symm j).1 ∈ mapSet T₂ := by rw [hEq]
    simpa [mapSet, hinj.eq_iff] using hmem
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_powersetCard, Set.mem_image] at hS ⊢
    let T : Finset (Fin U.card) := Finset.univ.filter (fun j => (e.symm j).1 ∈ S)
    refine ⟨T, ?_, ?_⟩
    · refine ⟨Finset.subset_univ _, ?_⟩
      have hmapT : mapSet T = S := by
        ext x
        simp only [mapSet, Finset.mem_image, T, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hjS, rfl⟩; exact hjS
        · intro hxS
          refine ⟨e ⟨x, hS.1 hxS⟩, ?_, ?_⟩
          · simpa using hxS
          · simp
      have hinj : Function.Injective (fun j : Fin U.card => (e.symm j).1) :=
        fun j₁ j₂ h => e.symm.injective (Subtype.ext h)
      have hcard := Finset.card_image_of_injective T hinj
      change (mapSet T).card = T.card at hcard
      rw [hmapT, hS.2] at hcard
      exact hcard.symm
    · ext x
      simp only [mapSet, Finset.mem_image, T, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hjS, rfl⟩; exact hjS
      · intro hxS
        refine ⟨e ⟨x, hS.1 hxS⟩, ?_, ?_⟩
        · simpa using hxS
        · simp
  · intro T _
    have hinj : Function.Injective (fun j : Fin U.card => (e.symm j).1) :=
      fun j₁ j₂ h => e.symm.injective (Subtype.ext h)
    simp only [chi_eq_prod_signVal, mapSet, Finset.prod_image (fun a _ b _ h => hinj h)]
    congr 1
    refine Finset.prod_congr rfl fun j _ => hσ_eq j

/-! ### Appendix A.3 Two-body and three-body gadgets (Eqs. `two-body`, `three-body`) -/

/-- Binary-indexed auxiliary weights `h_{σ₂σ₁σ₀} = (1/4)|a + σ₂ b + σ₁ c + σ₀ d|` with
`-1 ↦ 0` and `+1 ↦ 1` (Appendix A.3, `main.tex:955`). -/
noncomputable def gadgetH3 (a b c d : ℝ) : Fin 8 → ℝ
  | ⟨0, _⟩ => |a - b - c - d| / 4
  | ⟨1, _⟩ => |a - b - c + d| / 4
  | ⟨2, _⟩ => |a - b + c - d| / 4
  | ⟨3, _⟩ => |a - b + c + d| / 4
  | ⟨4, _⟩ => |a + b - c - d| / 4
  | ⟨5, _⟩ => |a + b - c + d| / 4
  | ⟨6, _⟩ => |a + b + c - d| / 4
  | ⟨7, _⟩ => |a + b + c + d| / 4

/-- Two-body gadget (Appendix A.3, Eq. `two-body`, `main.tex:950-955`), valid for all real
`a, b, c, d`. -/
theorem twoBodyGadget (a b c d : ℝ) {s1 s2 s3 : ℝ}
    (h1 : IsSpin s1) (h2 : IsSpin s2) (h3 : IsSpin s3) :
    -|a * s1 * s2 + b * s1 * s3 + c * s2 + d * s3| =
      (-gadgetH3 a b c d 2 - gadgetH3 a b c d 4 - gadgetH3 a b c d 7 - gadgetH3 a b c d 1) +
      (-gadgetH3 a b c d 2 + gadgetH3 a b c d 4 - gadgetH3 a b c d 7 + gadgetH3 a b c d 1) * s1 +
      (gadgetH3 a b c d 2 - gadgetH3 a b c d 4 - gadgetH3 a b c d 7 + gadgetH3 a b c d 1) *
        s2 * s3 +
      (gadgetH3 a b c d 2 + gadgetH3 a b c d 4 - gadgetH3 a b c d 7 - gadgetH3 a b c d 1) *
        s1 * s2 * s3 := by
  simp only [gadgetH3]
  rcases (isSpin_iff _).mp h1 with rfl | rfl <;>
    rcases (isSpin_iff _).mp h2 with rfl | rfl <;>
    rcases (isSpin_iff _).mp h3 with rfl | rfl
  · have h : a * 1 * 1 + b * 1 * 1 + c * 1 + d * 1 = a + b + c + d := by ring
    rw [h]; ring
  · have h : a * 1 * 1 + b * 1 * -1 + c * 1 + d * -1 = a - b + c - d := by ring
    rw [h]; ring
  · have h : a * 1 * -1 + b * 1 * 1 + c * -1 + d * 1 = -(a - b + c - d) := by ring
    rw [h, abs_neg]; ring
  · have h : a * 1 * -1 + b * 1 * -1 + c * -1 + d * -1 = -(a + b + c + d) := by ring
    rw [h, abs_neg]; ring
  · have h : a * -1 * 1 + b * -1 * 1 + c * 1 + d * 1 = -(a + b - c - d) := by ring
    rw [h, abs_neg]; ring
  · have h : a * -1 * 1 + b * -1 * -1 + c * 1 + d * -1 = -(a - b - c + d) := by ring
    rw [h, abs_neg]; ring
  · have h : a * -1 * -1 + b * -1 * 1 + c * -1 + d * 1 = a - b - c + d := by ring
    rw [h]; ring
  · have h : a * -1 * -1 + b * -1 * -1 + c * -1 + d * -1 = a + b - c - d := by ring
    rw [h]; ring

/-- Three-body gadget (Appendix A.3, Eq. `three-body`, `main.tex:958-963`), valid for all real
`a, b, c, d`. -/
theorem threeBodyGadget (a b c d : ℝ) {s1 s2 s3 s4 : ℝ}
    (h1 : IsSpin s1) (h2 : IsSpin s2) (h3 : IsSpin s3) (h4 : IsSpin s4) :
    -|a * s1 * s2 * s3 + b * s1 * s2 * s4 + c * s3 + d * s4| =
      (-gadgetH3 a b c d 2 - gadgetH3 a b c d 4 - gadgetH3 a b c d 7 - gadgetH3 a b c d 1) +
      (-gadgetH3 a b c d 2 + gadgetH3 a b c d 4 - gadgetH3 a b c d 7 + gadgetH3 a b c d 1) *
        s1 * s2 +
      (gadgetH3 a b c d 2 - gadgetH3 a b c d 4 - gadgetH3 a b c d 7 + gadgetH3 a b c d 1) *
        s3 * s4 +
      (gadgetH3 a b c d 2 + gadgetH3 a b c d 4 - gadgetH3 a b c d 7 - gadgetH3 a b c d 1) *
        s1 * s2 * s3 * s4 := by
  have h := twoBodyGadget a b c d (h1.mul h2) h3 h4
  have hEq : a * s1 * s2 * s3 + b * s1 * s2 * s4 + c * s3 + d * s4 =
      a * (s1 * s2) * s3 + b * (s1 * s2) * s4 + c * s3 + d * s4 := by ring
  rw [hEq, h]
  ring

/-! ### Section 2 Worked Example: Finding a Full Solution (`H_I^{(0)}`, `main.tex:399-417`) -/

/-- The 5-spin `k`-local Hamiltonian `H_I^{(0)}` from Section 2 (`main.tex:399-403`). -/
def exampleHI0 (s1 s2 s3 s4 s5 : ℝ) : ℝ :=
  s1 * s2 + 2 * s1 * s3 * s4 - s1 * s4 * s5 + 3 * s2 * s3 * s4 - s3 * s4 * s5 +
    2 * s2 * s4 * s5 - s3 * s5 + 3 * s4 * s5 + s2 * s3 + 2 * s3 * s4 + s1 * s5

/-- The `s_1` multilinear elimination step in Section 2 (`main.tex:409-412`):
`-|s_2 + 2 s_3 s_4 + s_5 - s_4 s_5| = (1/4)(-9 - s_2 s_3 + s_4 - 3 s_2 s_3 s_4 - s_2 s_5 +
3 s_3 s_5 + s_2 s_4 s_5 - 3 s_3 s_4 s_5)`. -/
theorem exampleHI0_elim_s1_gadget {s2 s3 s4 s5 : ℝ}
    (h2 : IsSpin s2) (h3 : IsSpin s3) (h4 : IsSpin s4) (h5 : IsSpin s5) :
    -|s2 + 2 * s3 * s4 + s5 - s4 * s5| =
      (1 / 4 : ℝ) * (-9 - s2 * s3 + s4 - 3 * s2 * s3 * s4 - s2 * s5 +
        3 * s3 * s5 + s2 * s4 * s5 - 3 * s3 * s4 * s5) := by
  rcases (isSpin_iff _).mp h2 with rfl | rfl <;>
    rcases (isSpin_iff _).mp h3 with rfl | rfl <;>
    rcases (isSpin_iff _).mp h4 with rfl | rfl <;>
    rcases (isSpin_iff _).mp h5 with rfl | rfl <;> norm_num

/-- As an `IsingHamiltonian (Fin 5)`, `exampleHI0Hamiltonian` matches `exampleHI0`. -/
noncomputable def exampleHI0Hamiltonian : IsingHamiltonian (Fin 5) :=
  IsingHamiltonian.ofFun fun s =>
    exampleHI0 (signVal (s 0)) (signVal (s 1)) (signVal (s 2)) (signVal (s 3)) (signVal (s 4))

/-- Eliminating `s_1, s_2, s_3, s_4` from `H_I^{(0)}` reduces the Hamiltonian to
`H_I^{(5)}(s_5) = 2 s_5 - 12` (`main.tex:413-416`). -/
theorem exampleHI0_elim_four (s : Fin 5 → Bool) :
    (exampleHI0Hamiltonian.eliminateSet {0, 1, 2, 3}).eval s = 2 * signVal (s 4) - 12 := by
  rw [IsingHamiltonian.eliminateSet_eval]
  have hle : ∀ t : ({0, 1, 2, 3} : Finset (Fin 5)) → Bool,
      2 * signVal (s 4) - 12 ≤
        exampleHI0Hamiltonian.eval
          (fun i => if hi : i ∈ ({0, 1, 2, 3} : Finset (Fin 5)) then t ⟨i, hi⟩ else s i) := by
    intro t
    rw [exampleHI0Hamiltonian, IsingHamiltonian.eval_ofFun]
    simp only [exampleHI0]
    cases hs4 : s 4 <;>
      cases h0 : t ⟨0, by decide⟩ <;> cases h1 : t ⟨1, by decide⟩ <;>
      cases h2 : t ⟨2, by decide⟩ <;> cases h3 : t ⟨3, by decide⟩ <;>
      simp [h0, h1, h2, h3] <;> norm_num
  refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun t _ => hle t)
  cases hs4 : s 4
  · -- `s_5 = +1`: witness `(s1, s2, s3, s4) = (-1, 1, 1, -1)` gives `-10 = 2*(+1) - 12`
    let t : ({0, 1, 2, 3} : Finset (Fin 5)) → Bool := fun x =>
      match x.1 with
      | ⟨0, _⟩ => true
      | ⟨1, _⟩ => false
      | ⟨2, _⟩ => false
      | ⟨3, _⟩ => true
      | ⟨4, _⟩ => false
    refine (Finset.inf'_le _ (Finset.mem_univ t)).trans_eq ?_
    rw [exampleHI0Hamiltonian, IsingHamiltonian.eval_ofFun]
    simp [exampleHI0, t, hs4]
    norm_num
  · -- `s_5 = -1`: witness `(s1, s2, s3, s4) = (1, 1, -1, 1)` gives `-14 = 2*(-1) - 12`
    let t : ({0, 1, 2, 3} : Finset (Fin 5)) → Bool := fun x =>
      match x.1 with
      | ⟨0, _⟩ => false
      | ⟨1, _⟩ => false
      | ⟨2, _⟩ => true
      | ⟨3, _⟩ => false
      | ⟨4, _⟩ => true
    refine (Finset.inf'_le _ (Finset.mem_univ t)).trans_eq ?_
    rw [exampleHI0Hamiltonian, IsingHamiltonian.eval_ofFun]
    simp [exampleHI0, t, hs4]
    norm_num

/-- `H_I^{(0)}` has global minimum `-14` attained uniquely at `(s_1, s_2, s_3, s_4, s_5) =
(1, 1, -1, 1, -1)` (`main.tex:417`). -/
theorem exampleHI0_unique_groundState :
    exampleHI0Hamiltonian.groundEnergy = -14 ∧
    (∀ s : Fin 5 → Bool,
      exampleHI0Hamiltonian.IsGroundState s ↔
        s = ![false, false, true, false, true]) := by
  have hge : exampleHI0Hamiltonian.groundEnergy = -14 := by
    rw [← exampleHI0Hamiltonian.groundEnergy_eliminateSet {0, 1, 2, 3},
      IsingHamiltonian.groundEnergy_eq_iff]
    refine ⟨fun s => ?_, ![false, false, true, false, true], ?_⟩
    · rw [exampleHI0_elim_four]
      cases s 4 <;> norm_num
    · rw [exampleHI0_elim_four]
      norm_num
  refine ⟨hge, fun s => ?_⟩
  rw [IsingHamiltonian.isGroundState_iff_eval_eq_groundEnergy, hge,
    exampleHI0Hamiltonian, IsingHamiltonian.eval_ofFun]
  constructor
  · intro heq
    funext i
    have h0 : s 0 = false ∧ s 1 = false ∧ s 2 = true ∧ s 3 = false ∧ s 4 = true := by
      cases hs0 : s 0 <;> cases hs1 : s 1 <;> cases hs2 : s 2 <;>
        cases hs3 : s 3 <;> cases hs4 : s 4 <;>
        simp [exampleHI0, hs0, hs1, hs2, hs3, hs4] at heq ⊢ <;> norm_num at heq
    fin_cases i <;> simp [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2]
  · rintro rfl
    simp [exampleHI0]
    norm_num

end Papers.arxiv_2505_07163
