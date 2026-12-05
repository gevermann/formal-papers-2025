module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Imre Bárány and Jeck Lim, "Balancing games on unbounded sets", arXiv:2512.03273 (2025-12-02),
https://arxiv.org/abs/2512.03273. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2512_03273.SmallCases
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.PadicValNat

import Mathlib.Data.Nat.Choose.Central
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Middle-Layer Cardinality, Center of Gravity, and Lattice (`arXiv:2512.03273`, Section 4)

This module formalizes the basic middle-layer cardinality, parity, center-of-gravity, and
lattice-generation results from Section 4 of Imre Bárány and Jeck Lim, *"Balancing games on
unbounded sets"* (`arXiv:2512.03273`):

- **2-adic valuation and parity**: `two_dvd_choose_half`,
  `padicValNat_two_choose_half`, `odd_choose_half_div_two_iff`, and
  `even_choose_half_div_two_iff`.
- **Middle-layer cardinality, Catalan half, and center of gravity**: `catalanHalf`,
  `card_middleLayerVectors`, `catalanHalf_odd_iff`, `sum_middleLayerVectors_zero`,
  `sum_middleLayerVectors_ne_zero`, `gravityCenter_middleLayerVectors_zero`, and
  `gravityCenter_middleLayerVectors_ne_zero`.
- **The `(n - 1)`-dimensional middle-layer lattice `L`**: `middleLayerLattice`,
  `mem_middleLayerLattice_iff`, `middleLayerLattice_eq_closure_insert`,
  `two_smul_e0_sub_ei_mem_middleLayerLattice`, and `mem_middleLayerLattice_decompose_with_pm`.

## Main declarations

- `Papers.arxiv_2512_03273.two_dvd_choose_half`,
  `Papers.arxiv_2512_03273.padicValNat_two_choose_half`,
  `Papers.arxiv_2512_03273.odd_choose_half_div_two_iff`,
  `Papers.arxiv_2512_03273.even_choose_half_div_two_iff`.
- `Papers.arxiv_2512_03273.catalanHalf`,
  `Papers.arxiv_2512_03273.card_middleLayerVectors`,
  `Papers.arxiv_2512_03273.catalanHalf_odd_iff`,
  `Papers.arxiv_2512_03273.sum_middleLayerVectors_zero`,
  `Papers.arxiv_2512_03273.sum_middleLayerVectors_ne_zero`,
  `Papers.arxiv_2512_03273.gravityCenter_middleLayerVectors_zero`,
  `Papers.arxiv_2512_03273.gravityCenter_middleLayerVectors_ne_zero`.
- `Papers.arxiv_2512_03273.middleLayerLattice`,
  `Papers.arxiv_2512_03273.mem_middleLayerLattice_iff`,
  `Papers.arxiv_2512_03273.middleLayerLattice_eq_closure_insert`,
  `Papers.arxiv_2512_03273.two_smul_e0_sub_ei_mem_middleLayerLattice`,
  `Papers.arxiv_2512_03273.mem_middleLayerLattice_decompose_with_pm`.

## Source correspondence

Formalizes `\label{lem:V0size}` (`main.tex:309-319`) and the middle-layer lattice `L`
(`main.tex:398-401`) of Section 4 of `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_03273

open Function Set Finset
open scoped Pointwise

/-! ### Section 1: 2-adic valuation and parity of `(1 / 2) * choose n (n / 2)` (`lem:V0size`) -/

section V0Size

private lemma one_le_sum_digits_two {m : ℕ} (hm : 0 < m) : 1 ≤ (Nat.digits 2 m).sum := by
  induction m using Nat.strong_induction_on with | ind m ih =>
  rw [Nat.digits_def' (by decide : 1 < 2) hm, List.sum_cons]
  by_cases hmod : m % 2 = 0
  · exact Nat.le_add_left_of_le (ih (m / 2) (Nat.div_lt_self hm (by decide)) (by omega))
  · omega

private lemma sum_digits_two_eq_one_iff {m : ℕ} :
    (Nat.digits 2 m).sum = 1 ↔ ∃ k : ℕ, m = 2 ^ k := by
  constructor
  · intro hsum
    induction m using Nat.strong_induction_on with | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp at hsum
    · rw [Nat.digits_def' (by decide : 1 < 2) hm, List.sum_cons] at hsum
      by_cases hmod : m % 2 = 0
      · rw [hmod, zero_add] at hsum
        obtain ⟨k, hk⟩ := ih (m / 2) (Nat.div_lt_self hm (by decide)) hsum
        exact ⟨k + 1, by rw [pow_succ', ← hk]; omega⟩
      · have hzero : (Nat.digits 2 (m / 2)).sum = 0 := by omega
        have hmdiv0 : m / 2 = 0 := by
          by_contra hne
          have := one_le_sum_digits_two (Nat.pos_of_ne_zero hne); omega
        exact ⟨0, by omega⟩
  · rintro ⟨k, rfl⟩
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Nat.digits_base_mul (by decide : 1 < 2) (pow_pos (by decide) k),
        List.sum_cons, zero_add, ih]

private lemma sum_digits_two_mul_two (m : ℕ) :
    (Nat.digits 2 (2 * m)).sum = (Nat.digits 2 m).sum := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [Nat.digits_base_mul (by decide : 1 < 2) hm, List.sum_cons, zero_add]

/-- For positive even `n`, `2` divides the central binomial coefficient `Nat.choose n (n / 2)`. -/
theorem two_dvd_choose_half {n : ℕ} (he : Even n) (hn : 0 < n) :
    2 ∣ Nat.choose n (n / 2) := by
  obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp he
  rw [Nat.mul_div_cancel_left m (by decide : 0 < 2), ← Nat.centralBinom_eq_two_mul_choose]
  exact Nat.two_dvd_centralBinom_of_one_le (by omega)

/-- For positive even `n`, `padicValNat 2 (Nat.choose n (n / 2))` equals the binary digit sum of
`n / 2`. -/
theorem padicValNat_two_choose_half {n : ℕ} (he : Even n) (_hn : 0 < n) :
    padicValNat 2 (Nat.choose n (n / 2)) = (Nat.digits 2 (n / 2)).sum := by
  obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp he
  rw [Nat.mul_div_cancel_left m (by decide : 0 < 2)]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hk := sub_one_mul_multiplicity_choose_eq_sub_sum_digits' (p := 2) (k := m) (n := m)
  rw [← two_mul, sum_digits_two_mul_two] at hk
  simp only [Nat.padicValNat_def]
  omega

/-- **Lemma `lem:V0size` (`main.tex:309-319`)**, odd case: for positive even `n`,
`(1 / 2) * Nat.choose n (n / 2)` is odd if and only if `n` is a power of `2`. -/
theorem odd_choose_half_div_two_iff {n : ℕ} (he : Even n) (hn : 0 < n) :
    Odd (Nat.choose n (n / 2) / 2) ↔ ∃ k : ℕ, n = 2 ^ k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdvd := two_dvd_choose_half he hn
  have hdiv_ne : Nat.choose n (n / 2) / 2 ≠ 0 := by
    have hch := Nat.choose_ne_zero (Nat.div_le_self n 2)
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    intro hq0; rw [hq0, mul_zero] at hq; exact hch hq
  have hval : padicValNat 2 (Nat.choose n (n / 2)) =
      1 + padicValNat 2 (Nat.choose n (n / 2) / 2) := by
    conv_lhs => rw [← Nat.mul_div_cancel' hdvd]
    simp only [Nat.padicValNat_def]
    rw [Nat.multiplicity_mul (by decide) hdiv_ne, Nat.Prime.multiplicity_self]
  have hodd : Odd (Nat.choose n (n / 2) / 2) ↔
      padicValNat 2 (Nat.choose n (n / 2) / 2) = 0 := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    simp only [Nat.padicValNat_def]
    rw [dvd_iff_multiplicity_ne_zero hdiv_ne, not_not]
  rw [hodd, show padicValNat 2 (Nat.choose n (n / 2) / 2) = 0 ↔
      padicValNat 2 (Nat.choose n (n / 2)) = 1 by omega,
    padicValNat_two_choose_half he hn, sum_digits_two_eq_one_iff]
  obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp he
  rw [Nat.mul_div_cancel_left m (by decide : 0 < 2)]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k + 1, by rw [pow_succ', hk]⟩
  · rintro ⟨k, hk⟩
    rcases k with _ | k
    · exfalso; omega
    · refine ⟨k, ?_⟩; rw [pow_succ'] at hk; omega

/-- **Lemma `lem:V0size` (`main.tex:309-319`)**, even case: for positive even `n`,
`(1 / 2) * Nat.choose n (n / 2)` is even if and only if `n` is not a power of `2`. -/
theorem even_choose_half_div_two_iff {n : ℕ} (he : Even n) (hn : 0 < n) :
    Even (Nat.choose n (n / 2) / 2) ↔ ¬ ∃ k : ℕ, n = 2 ^ k := by
  rw [← Nat.not_odd_iff_even, odd_choose_half_div_two_iff he hn]

end V0Size

/-! ### Section 2: Middle-layer cardinality, Catalan half, and center of gravity -/

section MiddleLayerCardAndCenter

/-- The Catalan quotient `C_{n/2 - 1} = Nat.choose (n - 2) (n / 2 - 1) / (n / 2)`, giving the
magnitude of the nonzero coordinates `2, ..., n` of `∑ v ∈ middleLayerVectors n, v` for even `n`.
-/
def catalanHalf (n : ℕ) : ℕ :=
  Nat.choose (n - 2) (n / 2 - 1) / (n / 2)

/-- Definitional unfolding of `catalanHalf`. -/
theorem catalanHalf_def (n : ℕ) :
    catalanHalf n = Nat.choose (n - 2) (n / 2 - 1) / (n / 2) := by rfl

/-- For even `n ≥ 2`, `n / 2` divides `Nat.choose (n - 2) (n / 2 - 1)`. -/
theorem half_dvd_choose_sub_two {n : ℕ} (he : Even n) (hn : 2 ≤ n) :
    (n / 2) ∣ Nat.choose (n - 2) (n / 2 - 1) := by
  obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp he
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
  rw [show 2 * (k + 1) / 2 = k + 1 by omega, show 2 * (k + 1) - 2 = 2 * k by omega,
    show k + 1 - 1 = k by omega, ← Nat.centralBinom_eq_two_mul_choose]
  exact Nat.succ_dvd_centralBinom k

/-- For even `n ≥ 2`, `(n - 1) * catalanHalf n = Nat.choose (n - 1) (n / 2)`. -/
theorem mul_catalanHalf_eq_choose {n : ℕ} (he : Even n) (hn : 2 ≤ n) :
    (n - 1) * catalanHalf n = Nat.choose (n - 1) (n / 2) := by
  have hdvd := half_dvd_choose_sub_two he hn
  obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp he
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
  have hdiv : 2 * (k + 1) / 2 = k + 1 := by omega
  have hsub2 : 2 * (k + 1) - 2 = 2 * k := by omega
  have hsub1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [catalanHalf_def, hdiv, hsub2, show k + 1 - 1 = k by omega] at ⊢
  rw [hdiv, hsub2, show k + 1 - 1 = k by omega] at hdvd
  rw [hsub1]
  apply Nat.mul_left_cancel (by omega : 0 < k + 1)
  calc
    (k + 1) * ((2 * k + 1) * (Nat.choose (2 * k) k / (k + 1)))
        = (2 * k + 1) * ((k + 1) * (Nat.choose (2 * k) k / (k + 1))) := by ring
    _ = (2 * k + 1) * Nat.choose (2 * k) k := by rw [Nat.mul_div_cancel' hdvd]
    _ = (2 * k + 1).choose k * (2 * k + 1 - k) := by
          rw [mul_comm, Nat.choose_mul_succ_eq (2 * k) k]
    _ = (k + 1) * (2 * k + 1).choose (k + 1) := by
          rw [show 2 * k + 1 - k = k + 1 by omega,
            Nat.choose_symm_of_eq_add (by omega : 2 * k + 1 = k + (k + 1))]
          ring

/-- For even `n ≥ 2`, `2 * Nat.choose (n - 1) (n / 2) = Nat.choose n (n / 2)`. -/
theorem two_mul_choose_pred_half {n : ℕ} (he : Even n) (hn : 2 ≤ n) :
    2 * Nat.choose (n - 1) (n / 2) = Nat.choose n (n / 2) := by
  obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp he
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
  rw [show 2 * (k + 1) / 2 = k + 1 by omega, show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
    show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ (2 * k + 1) k,
    Nat.choose_symm_of_eq_add (by omega : 2 * k + 1 = k + (k + 1))]
  ring

/-- For even `n ≥ 4`, `catalanHalf n` equals the difference
`Nat.choose (n - 2) (n / 2 - 1) - Nat.choose (n - 2) (n / 2 - 2)`. -/
theorem catalanHalf_eq_sub_choose {n : ℕ} (he : Even n) (hn : 4 ≤ n) :
    (catalanHalf n : ℤ) =
      (Nat.choose (n - 2) (n / 2 - 1) : ℤ) - (Nat.choose (n - 2) (n / 2 - 2) : ℤ) := by
  obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp he
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ m)
  have h1 := mul_catalanHalf_eq_choose (even_two_mul (k + 2)) (by omega)
  have hdvd := half_dvd_choose_sub_two (even_two_mul (k + 2)) (by omega)
  rw [show 2 * (k + 2) / 2 = k + 2 by omega, show 2 * (k + 2) - 2 = 2 * k + 2 by omega,
    show k + 2 - 1 = k + 1 by omega] at hdvd ⊢
  rw [show 2 * (k + 2) / 2 = k + 2 by omega, show 2 * (k + 2) - 1 = 2 * k + 3 by omega] at h1
  rw [show k + 2 - 2 = k by omega]
  have hpas : Nat.choose (2 * k + 3) (k + 2) =
      Nat.choose (2 * k + 2) (k + 1) + Nat.choose (2 * k + 2) k := by
    rw [Nat.choose_succ_succ (2 * k + 2) (k + 1),
      Nat.choose_symm_of_eq_add (by omega : 2 * k + 2 = (k + 2) + k)]
  have hcat : (k + 2) * catalanHalf (2 * (k + 2)) = Nat.choose (2 * k + 2) (k + 1) := by
    rw [catalanHalf_def, show 2 * (k + 2) / 2 = k + 2 by omega,
      show 2 * (k + 2) - 2 = 2 * k + 2 by omega, show k + 2 - 1 = k + 1 by omega]
    exact Nat.mul_div_cancel' hdvd
  have h1z : ((2 * k + 3 : ℕ) : ℤ) * (catalanHalf (2 * (k + 2)) : ℤ) =
      (Nat.choose (2 * k + 3) (k + 2) : ℤ) := by exact_mod_cast h1
  have hcatz : ((k + 2 : ℕ) : ℤ) * (catalanHalf (2 * (k + 2)) : ℤ) =
      (Nat.choose (2 * k + 2) (k + 1) : ℤ) := by exact_mod_cast hcat
  have hpasz : (Nat.choose (2 * k + 3) (k + 2) : ℤ) =
      (Nat.choose (2 * k + 2) (k + 1) : ℤ) + (Nat.choose (2 * k + 2) k : ℤ) := by
    exact_mod_cast hpas
  linarith

private lemma sum_ite_pm_one_fin {n : ℕ} (s : Finset (Fin n)) (c₁ c₂ : ℤ) :
    (∑ i : Fin n, if i ∈ s then c₁ else c₂) =
      (s.card : ℤ) * c₁ + ((n - s.card : ℕ) : ℤ) * c₂ := by
  classical
  have hf1 : Finset.univ.filter (fun i : Fin n ↦ i ∈ s) = s := by ext; simp
  have hcf := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun i ↦ i ∈ s)
  rw [hf1, Finset.card_fin] at hcf
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n)) (· ∈ s),
    Finset.sum_congr hf1 (fun _ h ↦ ite_eq_left_iff.mpr fun hn ↦ absurd h hn),
    Finset.sum_congr rfl (fun _ h ↦ ite_eq_right_iff.mpr fun hp ↦
      absurd hp (Finset.mem_filter.mp h).2),
    Finset.sum_const, Finset.sum_const, show (Finset.univ.filter (fun i : Fin n ↦ i ∉ s)).card =
      n - s.card by omega, nsmul_eq_mul, nsmul_eq_mul]

private lemma choose_card_middleLayerInt {n : ℕ} (he : Even n) (hn : 2 ≤ n) :
    (middleLayerInt n).card = Nat.choose (n - 1) (n / 2) := by
  classical
  let I : Finset (Fin n) := Finset.univ.erase ⟨0, by omega⟩
  have hIcard : I.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  rw [← hIcard, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun v _ ↦ Finset.univ.filter fun i ↦ v i = -1) ?_ ?_ ?_
  · intro v hv
    rcases mem_middleLayerInt_iff.mp hv with ⟨hv1, ⟨_, hv0⟩, hvsum⟩
    rw [Finset.mem_powersetCard]
    refine ⟨fun i hi ↦ Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
    · intro h0
      have hi' : (v ⟨0, by omega⟩ = -1) := by simpa [h0] using (Finset.mem_filter.mp hi).2
      rw [hv0] at hi'; norm_num at hi'
    · have h1 : ∀ i ∈ Finset.univ.filter (fun i ↦ v i ≠ -1), v i = 1 :=
        fun i hi ↦ (hv1 i).resolve_right (Finset.mem_filter.mp hi).2
      have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
        (fun i ↦ v i = -1) v).symm
      rw [hvsum, Finset.sum_congr rfl (fun i hi ↦ (Finset.mem_filter.mp hi).2),
        Finset.sum_congr rfl h1, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
        nsmul_eq_mul] at hsplit
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun i ↦ v i = -1)
      rw [Finset.card_fin] at htot
      obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp he
      rw [Nat.mul_div_cancel_left m (by decide : 0 < 2)]
      have hcard_z : (#{i : Fin (2 * m) | v i = -1} : ℤ) = (#{i : Fin (2 * m) | v i ≠ -1} : ℤ) :=
        by linarith
      have hcard_eq : #{i : Fin (2 * m) | v i = -1} = #{i : Fin (2 * m) | v i ≠ -1} := by
        exact_mod_cast hcard_z
      have htot' : 2 * #{i : Fin (2 * m) | v i = -1} = 2 * m := by
        change #{i : Fin (2 * m) | v i = -1} + #{i : Fin (2 * m) | v i ≠ -1} = 2 * m at htot
        omega
      omega
  · intro v₁ hv₁ v₂ hv₂ hEq
    have h1 := (mem_middleLayerInt_iff.mp hv₁).1
    have h2 := (mem_middleLayerInt_iff.mp hv₂).1
    ext i
    have hm : (i ∈ Finset.univ.filter fun j ↦ v₁ j = -1) ↔
        (i ∈ Finset.univ.filter fun j ↦ v₂ j = -1) := by rw [hEq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    rcases h1 i with a | a <;> rcases h2 i with b | b <;> omega
  · intro s hs
    rw [Finset.mem_powersetCard] at hs
    refine ⟨fun i ↦ if i ∈ s then -1 else 1, mem_middleLayerInt_iff.mpr
      ⟨fun i ↦ by split_ifs <;> simp, ⟨by omega, ?_⟩, ?_⟩, by ext; simp⟩
    · have h0 : (⟨0, by omega⟩ : Fin n) ∉ s := fun h0s ↦ (Finset.mem_erase.mp (hs.1 h0s)).1 rfl
      simp [h0]
    · rw [sum_ite_pm_one_fin, hs.2]
      obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp he; omega

/-- For even `n ≥ 2`, `(middleLayerVectors n).card = Nat.choose (n - 1) (n / 2)`. -/
theorem card_middleLayerVectors {n : ℕ} (he : Even n) (hn : 2 ≤ n) :
    (middleLayerVectors n).card = Nat.choose (n - 1) (n / 2) := by
  rw [middleLayerVectors_def, Finset.card_map, choose_card_middleLayerInt he hn]

/-- For even `n ≥ 2`, `(middleLayerVectors n).card = Nat.choose n (n / 2) / 2`. -/
theorem card_middleLayerVectors_eq_choose_div_two {n : ℕ} (he : Even n) (hn : 2 ≤ n) :
    (middleLayerVectors n).card = Nat.choose n (n / 2) / 2 := by
  rw [card_middleLayerVectors he hn, ← two_mul_choose_pred_half he hn,
    Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

/-- For even `n ≥ 2`, `(n - 1) * catalanHalf n = (middleLayerVectors n).card`. -/
theorem mul_catalanHalf_eq_card_middleLayerVectors {n : ℕ} (he : Even n) (hn : 2 ≤ n) :
    (n - 1) * catalanHalf n = (middleLayerVectors n).card := by
  rw [mul_catalanHalf_eq_choose he hn, card_middleLayerVectors he hn]

/-- For even `n ≥ 2`, `catalanHalf n` is odd if and only if `n` is a power of `2`. -/
theorem catalanHalf_odd_iff {n : ℕ} (he : Even n) (hn : 2 ≤ n) :
    Odd (catalanHalf n) ↔ ∃ k : ℕ, n = 2 ^ k := by
  have hmul := mul_catalanHalf_eq_card_middleLayerVectors he hn
  rw [card_middleLayerVectors_eq_choose_div_two he hn] at hmul
  have hodd_n1 : Odd (n - 1) := by
    obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp he; exact ⟨m - 1, by omega⟩
  rw [← odd_choose_half_div_two_iff he (by omega), ← hmul, Nat.odd_mul,
    iff_true_intro hodd_n1, true_and]

/-- For even `n ≥ 2`, `catalanHalf n` is even if and only if `n` is not a power of `2`. -/
theorem catalanHalf_even_iff {n : ℕ} (he : Even n) (hn : 2 ≤ n) :
    Even (catalanHalf n) ↔ ¬ ∃ k : ℕ, n = 2 ^ k := by
  rw [← Nat.not_odd_iff_even, catalanHalf_odd_iff he hn]

/-- Coordinate `0` of `∑ v ∈ middleLayerVectors n, v` equals `(middleLayerVectors n).card`. -/
theorem sum_middleLayerVectors_zero {n : ℕ} (hn : 2 ≤ n) :
    (∑ v ∈ middleLayerVectors n, v) ⟨0, by omega⟩ = ((middleLayerVectors n).card : ℝ) := by
  rw [Finset.sum_apply, Finset.sum_congr rfl fun v hv ↦
    (mem_middleLayerVectors_iff.mp hv).2.1.choose_spec, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma sum_middleLayerVectors_perm_eq {n : ℕ} (hn : 2 ≤ n) {i j : Fin n}
    (hi : i ≠ ⟨0, by omega⟩) (hj : j ≠ ⟨0, by omega⟩) :
    (∑ v ∈ middleLayerVectors n, v) i = (∑ v ∈ middleLayerVectors n, v) j := by
  let σ := Equiv.swap i j
  have hσ0 : σ ⟨0, by omega⟩ = ⟨0, by omega⟩ := Equiv.swap_apply_of_ne_of_ne hi.symm hj.symm
  rw [Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_bij (fun v _ ↦ v ∘ σ) ?_ ?_ ?_ (fun _ _ ↦ by simp [σ])
  · intro v hv
    rcases mem_middleLayerVectors_iff.mp hv with ⟨hv1, ⟨_, hv0⟩, hvsum⟩
    refine mem_middleLayerVectors_iff.mpr ⟨fun k ↦ hv1 (σ k), ⟨by omega, by simpa [hσ0]⟩, ?_⟩
    change ∑ k, v (σ k) = 0; rwa [Equiv.sum_comp σ v]
  · intro v₁ _ v₂ _ h; ext k; simpa using congrFun h (σ.symm k)
  · intro v hv
    rcases mem_middleLayerVectors_iff.mp hv with ⟨hv1, ⟨_, hv0⟩, hvsum⟩
    have hsym0 : σ.symm ⟨0, by omega⟩ = ⟨0, by omega⟩ := (Equiv.symm_apply_eq σ).mpr hσ0.symm
    refine ⟨v ∘ σ.symm, mem_middleLayerVectors_iff.mpr ⟨fun k ↦ hv1 (σ.symm k),
      ⟨by omega, by simpa [hsym0]⟩, ?_⟩, by ext; simp⟩
    change ∑ k, v (σ.symm k) = 0; rwa [Equiv.sum_comp σ.symm v]

/-- For even `n ≥ 2` and `i ≠ 0`, coordinate `i` of `∑ v ∈ middleLayerVectors n, v` equals
`-(catalanHalf n : ℝ)`. -/
theorem sum_middleLayerVectors_ne_zero {n : ℕ} (he : Even n) (hn : 2 ≤ n) {i : Fin n}
    (hi : i ≠ ⟨0, by omega⟩) :
    (∑ v ∈ middleLayerVectors n, v) i = -(catalanHalf n : ℝ) := by
  have hsum0 : ∑ k : Fin n, (∑ v ∈ middleLayerVectors n, v) k = 0 := by
    simp_rw [Finset.sum_apply]; rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun v hv ↦ (mem_middleLayerVectors_iff.mp hv).2.2
  have hsplit : (∑ v ∈ middleLayerVectors n, v) ⟨0, by omega⟩ +
      ∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, (∑ v ∈ middleLayerVectors n, v) k = 0 := by
    rwa [Finset.add_sum_erase Finset.univ _ (Finset.mem_univ _)]
  have hconst : ∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, (∑ v ∈ middleLayerVectors n, v) k =
      ((n - 1 : ℕ) : ℝ) * (∑ v ∈ middleLayerVectors n, v) i := by
    rw [Finset.sum_congr rfl fun k hk ↦
        sum_middleLayerVectors_perm_eq hn (Finset.mem_erase.mp hk).1 hi,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
      nsmul_eq_mul]
  rw [sum_middleLayerVectors_zero hn, hconst] at hsplit
  have hcat : ((n - 1 : ℕ) : ℝ) * (catalanHalf n : ℝ) = ((middleLayerVectors n).card : ℝ) := by
    exact_mod_cast mul_catalanHalf_eq_card_middleLayerVectors he hn
  apply mul_left_cancel₀ (by exact_mod_cast (by omega : n - 1 ≠ 0) : ((n - 1 : ℕ) : ℝ) ≠ 0)
  linarith

/-- For even `n ≥ 4` and `i ≠ 0`, coordinate `i` of `∑ v ∈ middleLayerVectors n, v` equals
`((Nat.choose (n - 2) (n / 2 - 2) : ℤ) - Nat.choose (n - 2) (n / 2 - 1) : ℝ)`. -/
theorem sum_middleLayerVectors_ne_zero_eq_choose {n : ℕ} (he : Even n) (hn : 4 ≤ n) {i : Fin n}
    (hi : i ≠ ⟨0, by omega⟩) :
    (∑ v ∈ middleLayerVectors n, v) i =
      (((Nat.choose (n - 2) (n / 2 - 2) : ℤ) - (Nat.choose (n - 2) (n / 2 - 1) : ℤ)) : ℝ) := by
  rw [sum_middleLayerVectors_ne_zero he (by omega) hi]
  have hcast : ((catalanHalf n : ℤ) : ℝ) =
      (((Nat.choose (n - 2) (n / 2 - 1) : ℤ) - (Nat.choose (n - 2) (n / 2 - 2) : ℤ)) : ℝ) := by
    exact_mod_cast catalanHalf_eq_sub_choose he hn
  push_cast at hcast ⊢; linarith

/-- Coordinate `0` of `gravityCenter (middleLayerVectors n)` equals
`((middleLayerVectors n).card : ℝ) / 2`. -/
theorem gravityCenter_middleLayerVectors_zero {n : ℕ} (hn : 2 ≤ n) :
    gravityCenter (middleLayerVectors n) ⟨0, by omega⟩ =
      ((middleLayerVectors n).card : ℝ) / 2 := by
  rw [gravityCenter_def, Pi.smul_apply, smul_eq_mul, sum_middleLayerVectors_zero hn]; ring

/-- For `i ≠ 0`, coordinate `i` of `gravityCenter (middleLayerVectors n)` equals
`-(catalanHalf n : ℝ) / 2`. -/
theorem gravityCenter_middleLayerVectors_ne_zero {n : ℕ} (he : Even n) (hn : 2 ≤ n) {i : Fin n}
    (hi : i ≠ ⟨0, by omega⟩) :
    gravityCenter (middleLayerVectors n) i = -(catalanHalf n : ℝ) / 2 := by
  rw [gravityCenter_def, Pi.smul_apply, smul_eq_mul, sum_middleLayerVectors_ne_zero he hn hi]; ring

/-- The sum of the coordinates of `gravityCenter (middleLayerVectors n)` is `0`. -/
theorem sum_coord_gravityCenter_middleLayerVectors (n : ℕ) :
    ∑ i : Fin n, gravityCenter (middleLayerVectors n) i = 0 := by
  rw [gravityCenter_def]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, Finset.sum_apply]
  rw [Finset.sum_comm, Finset.sum_eq_zero fun v hv ↦ (mem_middleLayerVectors_iff.mp hv).2.2,
    mul_zero]

end MiddleLayerCardAndCenter

/-! ### Section 3: The `(n - 1)`-dimensional middle-layer lattice `L` -/

section Lattice

/-- The middle-layer lattice `L = AddSubgroup.closure (middleLayerVectors n)` in `Fin n → ℝ`. -/
noncomputable def middleLayerLattice (n : ℕ) : AddSubgroup (Fin n → ℝ) :=
  AddSubgroup.closure (middleLayerVectors n : Set (Fin n → ℝ))

/-- Definitional unfolding of `middleLayerLattice`. -/
theorem middleLayerLattice_def (n : ℕ) :
    middleLayerLattice n = AddSubgroup.closure (middleLayerVectors n : Set (Fin n → ℝ)) := by rfl

/-- Every vector in `middleLayerVectors n` belongs to `middleLayerLattice n`. -/
theorem middleLayerVectors_subset_middleLayerLattice (n : ℕ) :
    (middleLayerVectors n : Set (Fin n → ℝ)) ⊆ middleLayerLattice n :=
  AddSubgroup.subset_closure

/-- Every subset sum of `middleLayerVectors n` belongs to `middleLayerLattice n`. -/
theorem subsetSums_middleLayerVectors_subset_lattice (n : ℕ) :
    Convex.subsetSums (middleLayerVectors n) id ⊆ (middleLayerLattice n : Set (Fin n → ℝ)) :=
  (Convex.subsetSums_subset_generatorSubgroup (middleLayerVectors n) id).trans_eq (by
    simp [Convex.generatorSubgroup_def, middleLayerLattice_def])

private def parityZeroSumLattice (n : ℕ) : AddSubgroup (Fin n → ℝ) where
  carrier := {u : Fin n → ℝ | ∃ z : Fin n → ℤ,
    (∀ i, u i = (z i : ℝ)) ∧ ∑ i, z i = 0 ∧ ∀ i j, z i ≡ z j [ZMOD 2]}
  zero_mem' := ⟨0, fun _ ↦ by simp, by simp, fun _ _ ↦ rfl⟩
  add_mem' := by
    rintro a b ⟨za, ha1, ha2, ha3⟩ ⟨zb, hb1, hb2, hb3⟩
    exact ⟨za + zb, fun i ↦ by simp [ha1 i, hb1 i],
      by simp [Finset.sum_add_distrib, ha2, hb2], fun i j ↦ (ha3 i j).add (hb3 i j)⟩
  neg_mem' := by
    rintro a ⟨za, ha1, ha2, ha3⟩
    exact ⟨-za, fun i ↦ by simp [ha1 i], by simp [Finset.sum_neg_distrib, ha2],
      fun i j ↦ (ha3 i j).neg⟩

private lemma middleLayerLattice_le_parityZeroSum (n : ℕ) :
    middleLayerLattice n ≤ parityZeroSumLattice n := by
  rw [middleLayerLattice_def, AddSubgroup.closure_le]
  intro v hv
  rw [Finset.mem_coe, middleLayerVectors_def, Finset.mem_map] at hv
  obtain ⟨z, hz, hvz⟩ := hv
  have hzmem := mem_middleLayerInt_iff.mp hz
  refine ⟨z, fun i ↦ (congrFun hvz i).symm, hzmem.2.2, fun i j ↦ ?_⟩
  rcases hzmem.1 i with hi | hi <;> rcases hzmem.1 j with hj | hj <;> rw [hi, hj] <;> decide

/-- For even `n ≥ 2`, the vector `2 • (e₀ - eᵢ)` belongs to `middleLayerLattice n`. -/
theorem two_smul_e0_sub_ei_mem_middleLayerLattice {n : ℕ} (he : Even n) (hn : 2 ≤ n) (i : Fin n) :
    (2 : ℝ) • (Pi.single ⟨0, by omega⟩ (1 : ℝ) - Pi.single i 1) ∈ middleLayerLattice n := by
  by_cases hi : i = ⟨0, by omega⟩
  · subst hi; simp
  have hi' : (⟨0, by omega⟩ : Fin n) ≠ i := Ne.symm hi
  have hcardS : n / 2 - 1 ≤ ((Finset.univ.erase i).erase ⟨0, by omega⟩).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi', Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcardS
  have hiS_not : i ∉ S := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (hSsub h)).2).1 rfl
  have h0S : (⟨0, by omega⟩ : Fin n) ∉ S := fun h ↦ (Finset.mem_erase.mp (hSsub h)).1 rfl
  let T : Finset (Fin n) := insert ⟨0, by omega⟩ S
  have hiT : i ∉ T := by simp [T, hi, hiS_not]
  have hTcard : T.card = n / 2 := by
    rw [Finset.card_insert_of_notMem h0S, hScard]; omega
  let z : Fin n → ℤ := fun k ↦ if k ∈ T then 1 else -1
  have hz_sum : ∑ k : Fin n, z k = 0 := by
    dsimp only [z]; rw [sum_ite_pm_one_fin, hTcard]
    obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp he; omega
  let v : Fin n → ℝ := fun k ↦ (z k : ℝ)
  have hv_sum : ∑ k : Fin n, v k = 0 := by
    have : ((∑ k : Fin n, z k : ℤ) : ℝ) = 0 := by exact_mod_cast hz_sum
    simpa [v] using this
  have hv_mem : v ∈ middleLayerVectors n := mem_middleLayerVectors_iff.mpr
    ⟨fun k ↦ by dsimp only [v, z]; split_ifs <;> simp, ⟨by omega, by simp [v, z, T]⟩, hv_sum⟩
  let u : Fin n → ℝ := fun k ↦ -v (Equiv.swap ⟨0, by omega⟩ i k)
  have hu_mem : u ∈ middleLayerVectors n := by
    refine mem_middleLayerVectors_iff.mpr ⟨fun k ↦ ?_, ⟨by omega, ?_⟩, ?_⟩
    · rcases (mem_middleLayerVectors_iff.mp hv_mem).1 (Equiv.swap ⟨0, by omega⟩ i k) with h | h <;>
        [right; left] <;> simp [u, h]
    · simp [u, show v i = -1 by simp [v, z, hiT]]
    · simp only [u, Finset.sum_neg_distrib]
      rw [Equiv.sum_comp (Equiv.swap ⟨0, by omega⟩ i) v, hv_sum, neg_zero]
  have hadd : v + u = (2 : ℝ) • (Pi.single ⟨0, by omega⟩ (1 : ℝ) - Pi.single i 1) := by
    ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    by_cases hk0 : k = ⟨0, by omega⟩
    · subst hk0
      simp [u, show v ⟨0, by omega⟩ = 1 by simp [v, z, T], show v i = -1 by simp [v, z, hiT],
        Pi.single_eq_of_ne (M := fun _ : Fin n ↦ ℝ) hi' 1]; ring
    · by_cases hki : k = i
      · subst hki
        simp [u, show v ⟨0, by omega⟩ = 1 by simp [v, z, T], show v k = -1 by simp [v, z, hiT],
          Pi.single_eq_of_ne (M := fun _ : Fin n ↦ ℝ) hk0 1]; ring
      · simp [u, Equiv.swap_apply_of_ne_of_ne hk0 hki,
          Pi.single_eq_of_ne (M := fun _ : Fin n ↦ ℝ) hk0 1,
          Pi.single_eq_of_ne (M := fun _ : Fin n ↦ ℝ) hki 1]
  rw [← hadd]
  exact (middleLayerLattice n).add_mem (middleLayerVectors_subset_middleLayerLattice n hv_mem)
    (middleLayerVectors_subset_middleLayerLattice n hu_mem)

private lemma parityZeroSum_decompose_with_pm {n : ℕ} (hn : 2 ≤ n) {w : Fin n → ℝ}
    (hw1 : ∀ i, w i = 1 ∨ w i = -1) (hwsum : ∑ i, w i = 0) {u : Fin n → ℝ}
    (hu : u ∈ parityZeroSumLattice n) :
    ∃ (c : Fin n → ℤ) (ε : ℤ), (ε = 0 ∨ ε = 1) ∧
      u = (∑ i ∈ Finset.univ.erase ⟨0, by omega⟩,
        ((2 * c i : ℤ) : ℝ) • (Pi.single ⟨0, by omega⟩ (1 : ℝ) - Pi.single i 1)) +
        (ε : ℝ) • w := by
  rcases hu with ⟨z, huz, hzsum, hzmod⟩
  have hm1 : (-1 : ℝ) ≠ 1 := by norm_num
  let wInt : Fin n → ℤ := fun i ↦ if w i = 1 then 1 else -1
  have hwInt_real : ∀ i, (wInt i : ℝ) = w i := fun i ↦ by
    rcases hw1 i with h | h <;> simp [wInt, h, hm1]
  have hwInt_sum : ∑ i, wInt i = 0 := by
    have : ((∑ i, wInt i : ℤ) : ℝ) = 0 := by
      push_cast; simp_rw [hwInt_real]; exact hwsum
    exact_mod_cast this
  let ε : ℤ := if Even (z ⟨0, by omega⟩) then 0 else 1
  have hε : ε = 0 ∨ ε = 1 := by dsimp only [ε]; split_ifs <;> simp
  let d : Fin n → ℤ := fun i ↦ z i - ε * wInt i
  have hd_even : ∀ i, Even (d i) := fun i ↦ by
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (hzmod i ⟨0, by omega⟩).symm
    by_cases hz0 : Even (z ⟨0, by omega⟩)
    · have hε0 : ε = 0 := ite_eq_left_iff.mpr fun h ↦ absurd hz0 h
      obtain ⟨r, hr⟩ := hz0; exact ⟨q + r, by dsimp only [d]; rw [hε0]; omega⟩
    · have hε1 : ε = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h hz0
      obtain ⟨r, hr⟩ := Int.not_even_iff_odd.mp hz0
      dsimp only [d]; rw [hε1]
      rcases hw1 i with hwi | hwi
      · exact ⟨q + r, by simp [wInt, hwi]; omega⟩
      · exact ⟨q + r + 1, by simp [wInt, hwi, hm1]; omega⟩
  let c : Fin n → ℤ := fun i ↦ -(d i / 2)
  have hdc : ∀ i, d i = -2 * c i := fun i ↦ by
    obtain ⟨r, hr⟩ := hd_even i; dsimp only [c]; omega
  have hd_sum : ∑ i, d i = 0 := by
    simp only [d, Finset.sum_sub_distrib, ← Finset.mul_sum, hwInt_sum, mul_zero, sub_zero, hzsum]
  have hc_sum : ∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, (c i : ℝ) = -(c ⟨0, by omega⟩ : ℝ) := by
    have h2c : ∑ i : Fin n, c i = 0 := by
      have h2 : 2 * ∑ i : Fin n, c i = 0 := by
        rw [Finset.mul_sum]
        have h0 : ∑ i : Fin n, 2 * c i = -∑ i : Fin n, d i := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by linarith [hdc i]
        rw [h0, hd_sum, neg_zero]
      omega
    have hspZ : c ⟨0, by omega⟩ + ∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, c i = 0 :=
      (Finset.add_sum_erase Finset.univ c (Finset.mem_univ ⟨0, by omega⟩)).trans h2c
    have hsp : (c ⟨0, by omega⟩ : ℝ) +
        ∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, (c i : ℝ) = 0 := by exact_mod_cast hspZ
    linarith
  refine ⟨c, ε, hε, ?_⟩
  ext j
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  have hdz : (d j : ℝ) + (ε : ℝ) * (wInt j : ℝ) = (z j : ℝ) := by
    dsimp only [d]; push_cast; ring
  by_cases hj0 : j = ⟨0, by omega⟩
  · subst hj0
    have hsum_j0 :
        (∑ i ∈ Finset.univ.erase ⟨0, by omega⟩,
          ((2 * c i : ℤ) : ℝ) *
            ((Pi.single ⟨0, by omega⟩ (1 : ℝ) : Fin n → ℝ) ⟨0, by omega⟩ -
              (Pi.single i (1 : ℝ) : Fin n → ℝ) ⟨0, by omega⟩)) =
        (d ⟨0, by omega⟩ : ℝ) := by
      have h1 : ∀ i ∈ Finset.univ.erase ⟨0, by omega⟩,
          ((2 * c i : ℤ) : ℝ) *
            ((Pi.single ⟨0, by omega⟩ (1 : ℝ) : Fin n → ℝ) ⟨0, by omega⟩ -
              (Pi.single i (1 : ℝ) : Fin n → ℝ) ⟨0, by omega⟩) =
          2 * (c i : ℝ) := fun i hi ↦ by
        rw [Pi.single_eq_same, Pi.single_eq_of_ne (Finset.mem_erase.mp hi).1.symm 1,
          sub_zero, mul_one]; push_cast; rfl
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hc_sum]
      have hdr : (d ⟨0, by omega⟩ : ℝ) = -2 * (c ⟨0, by omega⟩ : ℝ) := by
        exact_mod_cast hdc ⟨0, by omega⟩
      linarith
    rw [hsum_j0, huz ⟨0, by omega⟩, ← hwInt_real ⟨0, by omega⟩, ← hdz]
  · have hjmem : j ∈ Finset.univ.erase ⟨0, by omega⟩ :=
      Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ _⟩
    have hs0 : (Pi.single ⟨0, by omega⟩ (1 : ℝ) : Fin n → ℝ) j = 0 := Pi.single_eq_of_ne hj0 1
    have hsum_j :
        (∑ i ∈ Finset.univ.erase ⟨0, by omega⟩,
          ((2 * c i : ℤ) : ℝ) *
            ((Pi.single ⟨0, by omega⟩ (1 : ℝ) : Fin n → ℝ) j -
              (Pi.single i (1 : ℝ) : Fin n → ℝ) j)) =
        (d j : ℝ) := by
      rw [Finset.sum_eq_single j]
      · rw [hs0, Pi.single_eq_same, zero_sub, mul_neg_one]
        exact_mod_cast (by linarith [hdc j] : -(2 * c j) = d j)
      · intro i _ hij
        rw [hs0, Pi.single_eq_of_ne hij.symm 1, sub_zero, mul_zero]
      · intro hnj; exact False.elim (hnj hjmem)
    rw [hsum_j, huz j, ← hwInt_real j, ← hdz]

/-- Every element `u ∈ middleLayerLattice n` decomposes as an even integer linear combination of
`e₀ - eᵢ` (`i ≠ 0`) plus `ε • w` (`ε ∈ {0, 1}`) for any `w ∈ {-1, 1}^n` with `∑ i, w i = 0`. -/
theorem mem_middleLayerLattice_decompose_with_pm {n : ℕ} (hn : 2 ≤ n) {w : Fin n → ℝ}
    (hw1 : ∀ i, w i = 1 ∨ w i = -1) (hwsum : ∑ i, w i = 0) {u : Fin n → ℝ}
    (hu : u ∈ middleLayerLattice n) :
    ∃ (c : Fin n → ℤ) (ε : ℤ), (ε = 0 ∨ ε = 1) ∧
      u = (∑ i ∈ Finset.univ.erase ⟨0, by omega⟩,
        ((2 * c i : ℤ) : ℝ) • (Pi.single ⟨0, by omega⟩ (1 : ℝ) - Pi.single i 1)) +
        (ε : ℝ) • w :=
  parityZeroSum_decompose_with_pm hn hw1 hwsum (middleLayerLattice_le_parityZeroSum n hu)

private lemma parityZeroSum_le_closure_insert {n : ℕ} (hn : 2 ≤ n) {w : Fin n → ℝ}
    (hw : w ∈ middleLayerVectors n) :
    parityZeroSumLattice n ≤
      AddSubgroup.closure
        (insert w { (2 : ℝ) • (Pi.single ⟨0, by omega⟩ (1 : ℝ) - Pi.single i 1) | i : Fin n }) := by
  set G := AddSubgroup.closure
    (insert w { (2 : ℝ) • (Pi.single ⟨0, by omega⟩ (1 : ℝ) - Pi.single i 1) | i : Fin n })
  have hw_mem := mem_middleLayerVectors_iff.mp hw
  intro u hu
  obtain ⟨c, ε, _, rfl⟩ := parityZeroSum_decompose_with_pm hn hw_mem.1 hw_mem.2.2 hu
  refine G.add_mem (G.sum_mem fun i _ ↦ ?_) ?_
  · have hmem : (2 : ℝ) • ((Pi.single ⟨0, by omega⟩ (1 : ℝ) - Pi.single i 1) : Fin n → ℝ) ∈ G :=
      AddSubgroup.subset_closure (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    have heq : ((2 * c i : ℤ) : ℝ) •
          ((Pi.single ⟨0, by omega⟩ (1 : ℝ) - Pi.single i 1) : Fin n → ℝ) =
        c i • ((2 : ℝ) • ((Pi.single ⟨0, by omega⟩ (1 : ℝ) - Pi.single i 1) : Fin n → ℝ)) := by
      funext k; simp [zsmul_eq_mul]; ring
    rw [heq]; exact G.zsmul_mem hmem (c i)
  · have hwG : w ∈ G := AddSubgroup.subset_closure (Set.mem_insert _ _)
    have heq : ((ε : ℤ) : ℝ) • w = ε • w := by funext k; simp [zsmul_eq_mul]
    rw [heq]; exact G.zsmul_mem hwG ε

/-- Membership characterization of `middleLayerLattice n` (`main.tex:399`): for even `n ≥ 2`,
`u ∈ middleLayerLattice n` iff `u` is an integer vector whose coordinates sum to `0` and are all
congruent modulo `2`. -/
theorem mem_middleLayerLattice_iff {n : ℕ} (he : Even n) (hn : 2 ≤ n) {u : Fin n → ℝ} :
    u ∈ middleLayerLattice n ↔
      ∃ z : Fin n → ℤ, (∀ i, u i = (z i : ℝ)) ∧ ∑ i, z i = 0 ∧ ∀ i j, z i ≡ z j [ZMOD 2] := by
  constructor
  · exact fun hu ↦ middleLayerLattice_le_parityZeroSum n hu
  · intro hu
    have hne : (middleLayerVectors n).Nonempty := by
      rw [← Finset.card_pos, card_middleLayerVectors he hn]
      exact Nat.choose_pos (by omega : n / 2 ≤ n - 1)
    obtain ⟨w, hw⟩ := hne
    have hG : AddSubgroup.closure
        (insert w { (2 : ℝ) • (Pi.single ⟨0, by omega⟩ (1 : ℝ) - Pi.single i 1) | i : Fin n }) ≤
        middleLayerLattice n := by
      rw [AddSubgroup.closure_le]
      rintro x (rfl | ⟨i, rfl⟩)
      · exact middleLayerVectors_subset_middleLayerLattice n hw
      · exact two_smul_e0_sub_ei_mem_middleLayerLattice he hn i
    exact hG (parityZeroSum_le_closure_insert hn hw hu)

/-- Generator characterization of `middleLayerLattice n` (`main.tex:401`): for even `n ≥ 2` and
any `w ∈ middleLayerVectors n`, `middleLayerLattice n` is generated by `w` and
`{2 • (e₀ - eᵢ) | i : Fin n}`. -/
theorem middleLayerLattice_eq_closure_insert {n : ℕ} (he : Even n) (hn : 2 ≤ n)
    {w : Fin n → ℝ} (hw : w ∈ middleLayerVectors n) :
    middleLayerLattice n =
      AddSubgroup.closure
        (insert w { (2 : ℝ) • (Pi.single ⟨0, by omega⟩ (1 : ℝ) - Pi.single i 1) | i : Fin n }) := by
  apply le_antisymm
  · exact (middleLayerLattice_le_parityZeroSum n).trans (parityZeroSum_le_closure_insert hn hw)
  · rw [AddSubgroup.closure_le]
    rintro x (rfl | ⟨i, rfl⟩)
    · exact middleLayerVectors_subset_middleLayerLattice n hw
    · exact two_smul_e0_sub_ei_mem_middleLayerLattice he hn i

end Lattice

end Papers.arxiv_2512_03273
