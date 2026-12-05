module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meir Ariel, "High Memory Masked
   Convolutional Codes for PQC", arXiv:2510.15515, https://arxiv.org/abs/2510.15515. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15515.Security
import Mathlib.Tactic.FinCases

/-!
# Section 7 Worked Example and Joint-Hypothesis Non-Vacuity Witness

This module formalizes the complete concrete `n = 2, K = 6, p = 2, q = 7, N = 30` worked example
of Section 7 (`paper.md:433-680`) of Meir Ariel, *High-Memory Masked Convolutional Codes for
Post-Quantum Cryptography* (`arXiv:2510.15515`), together with an unconditional non-degenerate
joint-hypothesis witness for the headline decryption and rank theorems:

- Base convolutional code `G_P(x) = [1 + x^2, 1 + x + x^2]` with exact infinite-length free
  distance `convFreeDist exGenP = 5` (line 649) and terminated minimum distance `5`.
- High-memory product `G_PQ(x) = [1 + x^2 + x^7 + x^9, x^7 + x^8 + x^9]` and row run-length
  increase from `6` to `20` (line 483).
- Exact verification of `S`, `S⁻¹`, `S(G_PQ + G_tilde)`, column permutation `π` and `π⁻¹`,
  full rank `G.rank = 6`, codeword `c = m G`, weight-3 error `e`, ciphertext `c_e = c + e`,
  inverse-permuted `c_tilde = c_e R^T`, all four unmasked polynomials, all four polynomial
  divisions with remainders, verified computable ACS Viterbi decoding on all four candidates
  `d_0, d_1, d_2, d_3` (distances `3, 3, 4, 2` with unique optimum `110110` on `d_3`), and
  plaintext recovery `110110 · S⁻¹ = 111001`.
- Unconditional non-degenerate joint-hypothesis non-vacuity witness (`mcc_nonvacuity_witness`)
  combining `exPrivateKey` with a nontrivial degree-2 CRC polynomial `1 + x + x^2` and weight-3
  channel error `exErr` (producing weight-2 post-division error).
-/

namespace Papers.arxiv_2510_15515

public section

open Polynomial Matrix

/-! ## Section 7 Generators, Free Distance `d_free = 5`, and Key Construction -/

/-- Base convolutional code polynomial generator matrix `G_P(x) = [1 + x^2, 1 + x + x^2]`
(Section 7, line 435). -/
noncomputable def exGenP : Fin 2 → Polynomial (ZMod 2) :=
  ![1 + X ^ 2, 1 + X + X ^ 2]

/-- High-memory polynomial matrix `G_Q(x) = [1 + x^7, x^7]` (Section 7, line 458). -/
noncomputable def exGenQ : Fin 2 → Polynomial (ZMod 2) :=
  ![1 + X ^ 7, X ^ 7]

/-- Computable coefficient table for `exGenP` (`p = 2`). -/
def exGenPCoeffs : Fin 2 → Fin 3 → ZMod 2 :=
  fun j k ↦
    match j.val, k.val with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 1
    | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 1
    | _, _ => 0

/-- `polyGenCoeffs 2 exGenP` equals the computable table `exGenPCoeffs`. -/
theorem polyGenCoeffs_exGenP : polyGenCoeffs 2 exGenP = exGenPCoeffs := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [polyGenCoeffs_apply, exGenP, exGenPCoeffs, coeff_one, coeff_X, coeff_X_pow]

/-- Computable coefficient table for `highMemPolyGen exGenP exGenQ` (`p + q = 9`). -/
def exGPQCoeffs : Fin 2 → Fin 10 → ZMod 2 :=
  fun j k ↦
    match j.val, k.val with
    | 0, 0 => 1 | 0, 2 => 1 | 0, 7 => 1 | 0, 9 => 1
    | 1, 7 => 1 | 1, 8 => 1 | 1, 9 => 1
    | _, _ => 0

/-- Verification of Section 7 product `G_PQ(x) = [1 + x^2 + x^7 + x^9, x^7 + x^8 + x^9]`
(lines 461–462). -/
theorem exHighMemPolyGen_eq :
    highMemPolyGen exGenP exGenQ 0 = 1 + X ^ 2 + X ^ 7 + X ^ 9 ∧
    highMemPolyGen exGenP exGenQ 1 = X ^ 7 + X ^ 8 + X ^ 9 := by
  constructor <;> simp [highMemPolyGen_apply, exGenP, exGenQ] <;> ring

private theorem card_support_mul_one_add_X_sq_ge_two {h : Polynomial (ZMod 2)} (hh : h ≠ 0) :
    2 ≤ (h * (1 + X ^ 2)).support.card := by
  have h12_ne : (1 + X ^ 2 : Polynomial (ZMod 2)) ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff 0) h0
    simp [coeff_X_pow] at hc
  have h12_deg : (1 + X ^ 2 : Polynomial (ZMod 2)).natDegree = 2 := by
    have hlt : (1 : Polynomial (ZMod 2)).natDegree < (X ^ 2 : Polynomial (ZMod 2)).natDegree := by
      rw [natDegree_one, natDegree_X_pow]; norm_num
    rw [natDegree_add_eq_right_of_natDegree_lt hlt, natDegree_X_pow]
  have hprod_ne : h * (1 + X ^ 2) ≠ 0 := mul_ne_zero hh h12_ne
  let a := h.natTrailingDegree
  let b := h.natDegree
  have ha_mem : a ∈ (h * (1 + X ^ 2)).support := by
    rw [mem_support_iff, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun x y ↦ h.coeff x * (1 + X ^ 2 : Polynomial (ZMod 2)).coeff y)]
    have hsingle :
        ∑ k ∈ Finset.range (a + 1), h.coeff k * (1 + X ^ 2 : Polynomial (ZMod 2)).coeff (a - k) =
        h.coeff a * (1 + X ^ 2 : Polynomial (ZMod 2)).coeff 0 := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro k hk hne
        have hlt : k < a := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hne
        rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hlt, zero_mul]
      · intro habs; exact False.elim (habs (Finset.mem_range.mpr (Nat.lt_succ_self a)))
    rw [hsingle]
    have hc0 : (1 + X ^ 2 : Polynomial (ZMod 2)).coeff 0 = 1 := by simp [coeff_X_pow]
    rw [hc0, mul_one]
    exact Polynomial.trailingCoeff_ne_zero.mpr hh
  have hb_mem : b + 2 ∈ (h * (1 + X ^ 2)).support := by
    rw [mem_support_iff]
    have hdeg : (h * (1 + X ^ 2)).natDegree = b + 2 := by
      rw [natDegree_mul hh h12_ne, h12_deg]
    rw [← hdeg]
    exact leadingCoeff_ne_zero.mpr hprod_ne
  have hne_ab : a ≠ b + 2 := by
    have hle : a ≤ b := Polynomial.natTrailingDegree_le_natDegree h
    omega
  have hsub : ({a, b + 2} : Finset ℕ) ⊆ (h * (1 + X ^ 2)).support := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha_mem
    · exact hb_mem
  exact (Finset.card_pair hne_ab).symm.le.trans (Finset.card_le_card hsub)

private theorem card_support_mul_one_add_X_add_X_sq_ge_two {h : Polynomial (ZMod 2)} (hh : h ≠ 0) :
    2 ≤ (h * (1 + X + X ^ 2)).support.card := by
  have h123_deg : (1 + X + X ^ 2 : Polynomial (ZMod 2)).natDegree = 2 := by
    have hlt1 : (1 + X : Polynomial (ZMod 2)).natDegree <
        (X ^ 2 : Polynomial (ZMod 2)).natDegree := by
      have hle : (1 + X : Polynomial (ZMod 2)).natDegree ≤ 1 :=
        (natDegree_add_le 1 X).trans (by simp)
      rw [natDegree_X_pow]
      omega
    rw [natDegree_add_eq_right_of_natDegree_lt hlt1, natDegree_X_pow]
  have h123_ne : (1 + X + X ^ 2 : Polynomial (ZMod 2)) ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at h123_deg; omega
  have hprod_ne : h * (1 + X + X ^ 2) ≠ 0 := mul_ne_zero hh h123_ne
  let a := h.natTrailingDegree
  let b := h.natDegree
  have ha_mem : a ∈ (h * (1 + X + X ^ 2)).support := by
    rw [mem_support_iff, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun x y ↦ h.coeff x * (1 + X + X ^ 2 : Polynomial (ZMod 2)).coeff y)]
    have hsingle :
        ∑ k ∈ Finset.range (a + 1),
            h.coeff k * (1 + X + X ^ 2 : Polynomial (ZMod 2)).coeff (a - k) =
        h.coeff a * (1 + X + X ^ 2 : Polynomial (ZMod 2)).coeff 0 := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro k hk hne
        have hlt : k < a := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hne
        rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hlt, zero_mul]
      · intro habs; exact False.elim (habs (Finset.mem_range.mpr (Nat.lt_succ_self a)))
    rw [hsingle]
    have hc0 : (1 + X + X ^ 2 : Polynomial (ZMod 2)).coeff 0 = 1 := by simp [coeff_X_pow]
    rw [hc0, mul_one]
    exact Polynomial.trailingCoeff_ne_zero.mpr hh
  have hb_mem : b + 2 ∈ (h * (1 + X + X ^ 2)).support := by
    rw [mem_support_iff]
    have hdeg : (h * (1 + X + X ^ 2)).natDegree = b + 2 := by
      rw [natDegree_mul hh h123_ne, h123_deg]
    rw [← hdeg]
    exact leadingCoeff_ne_zero.mpr hprod_ne
  have hne_ab : a ≠ b + 2 := by
    have hle : a ≤ b := Polynomial.natTrailingDegree_le_natDegree h
    omega
  have hsub : ({a, b + 2} : Finset ℕ) ⊆ (h * (1 + X + X ^ 2)).support := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha_mem
    · exact hb_mem
  exact (Finset.card_pair hne_ab).symm.le.trans (Finset.card_le_card hsub)

private theorem card_support_add_of_disjoint {f g : Polynomial (ZMod 2)}
    (hdisj : Disjoint f.support g.support) :
    (f + g).support.card = f.support.card + g.support.card := by
  have hsupp : (f + g).support = f.support ∪ g.support := by
    ext k
    simp only [mem_support_iff, coeff_add, Finset.mem_union]
    constructor
    · intro h
      by_contra hboth
      push Not at hboth
      rw [hboth.1, hboth.2, add_zero] at h
      exact h rfl
    · rintro (hf | hg)
      · have hg0 : g.coeff k = 0 := by
          by_contra hgne
          exact Finset.disjoint_left.mp hdisj (mem_support_iff.mpr hf) (mem_support_iff.mpr hgne)
        rwa [hg0, add_zero]
      · have hf0 : f.coeff k = 0 := by
          by_contra hfne
          exact Finset.disjoint_left.mp hdisj (mem_support_iff.mpr hfne) (mem_support_iff.mpr hg)
        rwa [hf0, zero_add]
  rw [hsupp, Finset.card_union_of_disjoint hdisj]

private theorem card_support_X_pow_mul (a : ℕ) (f : Polynomial (ZMod 2)) :
    (X ^ a * f).support.card = f.support.card := by
  refine Finset.card_bij (fun k _ ↦ k - a) ?_ ?_ ?_
  · intro k hk
    rw [mem_support_iff, coeff_X_pow_mul'] at hk
    split_ifs at hk with h
    · exact mem_support_iff.mpr hk
    · exact absurd rfl hk
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [mem_support_iff, coeff_X_pow_mul'] at hk₁ hk₂
    have h1 : a ≤ k₁ := by by_contra h; exact hk₁ (by simp [h])
    have h2 : a ≤ k₂ := by by_contra h; exact hk₂ (by simp [h])
    omega
  · intro k hk
    refine ⟨k + a, ?_, by omega⟩
    rw [mem_support_iff, coeff_X_pow_mul']
    have hge : a ≤ k + a := Nat.le_add_left a k
    simp only [hge, ↓reduceIte, Nat.add_sub_cancel]
    exact mem_support_iff.mp hk

/-- **Exact Infinite-Length Free Distance of Section 7's Convolutional Code**
(Section 7, line 649): `G_P(x) = [1 + x^2, 1 + x + x^2]` has free distance `d_free = 5`. -/
theorem convFreeDist_exGenP : convFreeDist exGenP = 5 := by
  apply le_antisymm
  · -- Upper bound achieved at `m(x) = 1`
    have hle := convFreeDist_le_of_ne_zero exGenP (m := 1) one_ne_zero
    have hw0 : ((1 : Polynomial (ZMod 2)) * (1 + X ^ 2)).support = {0, 2} := by
      ext k
      simp only [one_mul, mem_support_iff, coeff_add, coeff_one, coeff_X_pow,
        Finset.mem_insert, Finset.mem_singleton]
      rcases k with _ | _ | _ | k <;> simp
    have hw1 : ((1 : Polynomial (ZMod 2)) * (1 + X + X ^ 2)).support = {0, 1, 2} := by
      ext k
      simp only [one_mul, mem_support_iff, coeff_add, coeff_one, coeff_X, coeff_X_pow,
        Finset.mem_insert, Finset.mem_singleton]
      rcases k with _ | _ | _ | k <;> simp
    have hsum : ∑ j : Fin 2, ((1 : Polynomial (ZMod 2)) * exGenP j).support.card = 5 := by
      rw [Fin.sum_univ_two]
      simp only [exGenP, Matrix.cons_val_zero, Matrix.cons_val_one, hw0, hw1]
      decide
    omega
  · -- Lower bound for every nonzero `m(x) ∈ F_2[x]`
    apply le_convFreeDist
    intro m hm
    rw [Fin.sum_univ_two]
    simp only [exGenP, Matrix.cons_val_zero, Matrix.cons_val_one]
    -- Factor out `X ^ a` where `a = m.natTrailingDegree`
    let a := m.natTrailingDegree
    let m' : Polynomial (ZMod 2) := m / X ^ a
    have hm_eq : m = X ^ a * m' := by
      ext k
      rw [coeff_X_pow_mul']
      split_ifs with hk
      · rw [coeff_div_X_pow]
        congr 1
        omega
      · exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (Nat.lt_of_not_ge hk)
    have hm'_c0 : m'.coeff 0 ≠ 0 := by
      rw [coeff_div_X_pow, zero_add]
      exact Polynomial.trailingCoeff_ne_zero.mpr hm
    have hm'_ne : m' ≠ 0 := fun h0 ↦ hm'_c0 (by simp [h0])
    have hw0_eq : (m * (1 + X ^ 2)).support.card = (m' * (1 + X ^ 2)).support.card := by
      rw [hm_eq, mul_assoc, card_support_X_pow_mul]
    have hw1_eq : (m * (1 + X + X ^ 2)).support.card = (m' * (1 + X + X ^ 2)).support.card := by
      rw [hm_eq, mul_assoc, card_support_X_pow_mul]
    rw [hw0_eq, hw1_eq]
    by_cases hd0 : m'.natDegree = 0
    · -- `m' = 1`
      have hm'1 : m' = 1 := eq_one_of_monic_natDegree_zero (monic_of_ne_zero_zmod2 hm'_ne) hd0
      rw [hm'1, one_mul, one_mul]
      have h0 : (1 + X ^ 2 : Polynomial (ZMod 2)).support = {0, 2} := by
        ext k; simp only [mem_support_iff, coeff_add, coeff_one, coeff_X_pow, Finset.mem_insert,
          Finset.mem_singleton]; rcases k with _ | _ | _ | k <;> simp
      have h1 : (1 + X + X ^ 2 : Polynomial (ZMod 2)).support = {0, 1, 2} := by
        ext k; simp only [mem_support_iff, coeff_add, coeff_one, coeff_X, coeff_X_pow,
          Finset.mem_insert, Finset.mem_singleton]; rcases k with _ | _ | _ | k <;> simp
      rw [h0, h1]
      decide
    · -- `m'.natDegree ≥ 1`: split by whether `m'` has an odd-degree term
      have hge1 : 0 < m'.natDegree := Nat.pos_of_ne_zero hd0
      -- Split `m' = mEven + mOdd`
      let mEven : Polynomial (ZMod 2) := ∑ k ∈ m'.support.filter Even, X ^ k
      let mOdd : Polynomial (ZMod 2) := ∑ k ∈ m'.support.filter Odd, X ^ k
      have hcoeff_even : ∀ k, mEven.coeff k = if Even k then m'.coeff k else 0 := by
        intro k
        have hs : mEven.coeff k =
            ∑ t ∈ m'.support.filter Even, (X ^ t : Polynomial (ZMod 2)).coeff k := by
          simp [mEven]
        rw [hs]
        simp_rw [coeff_X_pow]
        by_cases he : Even k
        · simp only [he, ↓reduceIte]
          by_cases hmem : k ∈ m'.support
          · rw [Finset.sum_eq_single k]
            · have hc : m'.coeff k = 1 := by
                have hne := mem_support_iff.mp hmem
                generalize m'.coeff k = c at hne ⊢
                fin_cases c
                · exact absurd rfl hne
                · rfl
              simp [hc]
            · intro t _ hne; simp [Ne.symm hne]
            · intro habs; exact False.elim (habs (Finset.mem_filter.mpr ⟨hmem, he⟩))
          · rw [notMem_support_iff.mp hmem]
            apply Finset.sum_eq_zero
            intro t ht
            have hne : k ≠ t := fun h ↦ hmem (h ▸ (Finset.mem_filter.mp ht).1)
            simp [hne]
        · simp only [he, ↓reduceIte]
          apply Finset.sum_eq_zero
          intro t ht
          have hne : k ≠ t := fun h ↦ he (h ▸ (Finset.mem_filter.mp ht).2)
          simp [hne]
      have hcoeff_odd : ∀ k, mOdd.coeff k = if Odd k then m'.coeff k else 0 := by
        intro k
        have hs : mOdd.coeff k =
            ∑ t ∈ m'.support.filter Odd, (X ^ t : Polynomial (ZMod 2)).coeff k := by
          simp [mOdd]
        rw [hs]
        simp_rw [coeff_X_pow]
        by_cases ho : Odd k
        · simp only [ho, ↓reduceIte]
          by_cases hmem : k ∈ m'.support
          · rw [Finset.sum_eq_single k]
            · have hc : m'.coeff k = 1 := by
                have hne := mem_support_iff.mp hmem
                generalize m'.coeff k = c at hne ⊢
                fin_cases c
                · exact absurd rfl hne
                · rfl
              simp [hc]
            · intro t _ hne; simp [Ne.symm hne]
            · intro habs; exact False.elim (habs (Finset.mem_filter.mpr ⟨hmem, ho⟩))
          · rw [notMem_support_iff.mp hmem]
            apply Finset.sum_eq_zero
            intro t ht
            have hne : k ≠ t := fun h ↦ hmem (h ▸ (Finset.mem_filter.mp ht).1)
            simp [hne]
        · simp only [ho, ↓reduceIte]
          apply Finset.sum_eq_zero
          intro t ht
          have hne : k ≠ t := fun h ↦ ho (h ▸ (Finset.mem_filter.mp ht).2)
          simp [hne]
      have hsplit : m' = mEven + mOdd := by
        ext k
        rw [coeff_add, hcoeff_even, hcoeff_odd]
        rcases Nat.even_or_odd k with he | ho
        · simp [he, Nat.not_odd_iff_even.mpr he]
        · simp [ho, Nat.not_even_iff_odd.mpr ho]
      have hmEven_ne : mEven ≠ 0 := by
        intro h0
        have hc := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff 0) h0
        rw [hcoeff_even, coeff_zero] at hc
        simp only [Even.zero, ↓reduceIte] at hc
        exact hm'_c0 hc
      by_cases hOdd : mOdd = 0
      · -- Only even terms: `m' * (1 + X + X^2) = m' * (1 + X^2) + X * m'` has disjoint supports
        have hall_even : ∀ k, m'.coeff k ≠ 0 → Even k := by
          intro k hk
          by_contra hnot
          have ho : Odd k := Nat.not_even_iff_odd.mp hnot
          have hc := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff k) hOdd
          rw [hcoeff_odd, coeff_zero] at hc
          simp only [ho, ↓reduceIte] at hc
          exact hk hc
        have hdisj : Disjoint (m' * (1 + X ^ 2)).support (X * m').support := by
          rw [Finset.disjoint_left]
          intro k hk1 hk2
          have he1 : Even k := by
            rw [mem_support_iff, mul_add, mul_one, coeff_add, mul_comm m' (X ^ 2),
              coeff_X_pow_mul'] at hk1
            by_contra hnot
            have h1 : m'.coeff k = 0 := by
              by_contra hne; exact hnot (hall_even k hne)
            have h2 : (if 2 ≤ k then m'.coeff (k - 2) else 0) = 0 := by
              split_ifs with h2k
              · by_contra hne
                have hev := hall_even (k - 2) hne
                rcases hev with ⟨r, hr⟩
                exact hnot ⟨r + 1, by omega⟩
              · rfl
            rw [h1, h2, add_zero] at hk1
            exact hk1 rfl
          have ho2 : Odd k := by
            rw [mem_support_iff] at hk2
            rcases k with _ | k
            · simp at hk2
            · rw [coeff_X_mul] at hk2
              rcases hall_even k hk2 with ⟨r, hr⟩
              exact ⟨r, by omega⟩
          exact (Nat.not_odd_iff_even.mpr he1) ho2
        have hrew : m' * (1 + X + X ^ 2) = m' * (1 + X ^ 2) + X * m' := by ring
        have hXm'_card : 2 ≤ (X * m').support.card := by
          have h1 : (X * m').support.card = m'.support.card := by
            simpa [pow_one] using card_support_X_pow_mul 1 m'
          rw [h1]
          have hsub : ({0, m'.natDegree} : Finset ℕ) ⊆ m'.support := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact mem_support_iff.mpr hm'_c0
            · exact mem_support_iff.mpr (leadingCoeff_ne_zero.mpr hm'_ne)
          calc 2 = ({0, m'.natDegree} : Finset ℕ).card :=
                (Finset.card_pair (Nat.ne_of_lt hge1)).symm
            _ ≤ m'.support.card := Finset.card_le_card hsub
        have h12 : 2 ≤ (m' * (1 + X ^ 2)).support.card :=
          card_support_mul_one_add_X_sq_ge_two hm'_ne
        rw [hrew, card_support_add_of_disjoint hdisj]
        omega
      · -- Both `mEven ≠ 0` and `mOdd ≠ 0`: `m' * (1 + X^2)` splits into disjoint even & odd parts
        have hdisj : Disjoint (mEven * (1 + X ^ 2)).support (mOdd * (1 + X ^ 2)).support := by
          rw [Finset.disjoint_left]
          intro k hk1 hk2
          have he1 : Even k := by
            rw [mem_support_iff, mul_add, mul_one, coeff_add, mul_comm mEven (X ^ 2),
              coeff_X_pow_mul'] at hk1
            by_contra hnot
            have h1 : mEven.coeff k = 0 := by rw [hcoeff_even]; simp [hnot]
            have h2 : (if 2 ≤ k then mEven.coeff (k - 2) else 0) = 0 := by
              split_ifs with h2k
              · rw [hcoeff_even]
                have hnot2 : ¬ Even (k - 2) := fun ⟨r, hr⟩ ↦ hnot ⟨r + 1, by omega⟩
                simp [hnot2]
              · rfl
            rw [h1, h2, add_zero] at hk1
            exact hk1 rfl
          have ho2 : Odd k := by
            rw [mem_support_iff, mul_add, mul_one, coeff_add, mul_comm mOdd (X ^ 2),
              coeff_X_pow_mul'] at hk2
            by_contra hnot
            have h1 : mOdd.coeff k = 0 := by rw [hcoeff_odd]; simp [hnot]
            have h2 : (if 2 ≤ k then mOdd.coeff (k - 2) else 0) = 0 := by
              split_ifs with h2k
              · rw [hcoeff_odd]
                have hnot2 : ¬ Odd (k - 2) := fun ⟨r, hr⟩ ↦ hnot ⟨r + 1, by omega⟩
                simp [hnot2]
              · rfl
            rw [h1, h2, add_zero] at hk2
            exact hk2 rfl
          exact (Nat.not_odd_iff_even.mpr he1) ho2
        have h1 : 4 ≤ (m' * (1 + X ^ 2)).support.card := by
          rw [hsplit, add_mul, card_support_add_of_disjoint hdisj]
          have ha := card_support_mul_one_add_X_sq_ge_two hmEven_ne
          have hb := card_support_mul_one_add_X_sq_ge_two hOdd
          omega
        have h2 : 2 ≤ (m' * (1 + X + X ^ 2)).support.card :=
          card_support_mul_one_add_X_add_X_sq_ge_two hm'_ne
        omega

/-- Degree bounds for Section 7's `exGenP` (`≤ 2`) and `exGenQ` (`≤ 7`). -/
theorem exGenP_natDegree_le (j : Fin 2) : (exGenP j).natDegree ≤ 2 := by
  fin_cases j
  · simp only [exGenP]
    exact (natDegree_add_le _ _).trans (by simp)
  · simp only [exGenP]
    exact (natDegree_add_le _ _).trans
      (max_le ((natDegree_add_le _ _).trans (by simp)) (by simp))

/-- Degree bound for Section 7's `exGenQ` (`≤ 7`). -/
theorem exGenQ_natDegree_le (j : Fin 2) : (exGenQ j).natDegree ≤ 7 := by
  fin_cases j
  · simp only [exGenQ]
    exact (natDegree_add_le _ _).trans (by simp)
  · simp only [exGenQ]
    exact (natDegree_X_pow (R := ZMod 2) 7).le

/-- Both base generators of Section 7 are nonzero. -/
theorem exGenP_ne_zero (j : Fin 2) : exGenP j ≠ 0 := by
  fin_cases j <;> intro h0 <;>
    · have hc := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff 0) h0
      simp [exGenP, coeff_X_pow] at hc

/-- Both high-memory divisors of Section 7 are nonzero. -/
theorem exGenQ_ne_zero (j : Fin 2) : exGenQ j ≠ 0 := by
  fin_cases j
  · intro h0
    have hc := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff 0) h0
    simp [exGenQ, coeff_X_pow] at hc
  · simp only [exGenQ]
    exact pow_ne_zero 7 X_ne_zero

/-- Section 7 nonsingular `6 × 6` binary scrambling matrix `S` (lines 507–514). -/
def exS : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of fun r c ↦
    match r.val, c.val with
    | 0, 0 | 0, 3 => 1
    | 1, 1 | 1, 5 => 1
    | 2, 2 => 1
    | 3, 2 | 3, 3 | 3, 4 => 1
    | 4, 4 => 1
    | 5, 2 | 5, 4 | 5, 5 => 1
    | _, _ => 0

/-- Section 7 inverse scrambling matrix `S⁻¹` (lines 661–668). -/
def exSInv : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of fun r c ↦
    match r.val, c.val with
    | 0, 0 | 0, 2 | 0, 3 | 0, 4 => 1
    | 1, 1 | 1, 2 | 1, 4 | 1, 5 => 1
    | 2, 2 => 1
    | 3, 2 | 3, 3 | 3, 4 => 1
    | 4, 4 => 1
    | 5, 2 | 5, 4 | 5, 5 => 1
    | _, _ => 0

/-- Exact matrix inverse verification `exS * exSInv = 1` and `exSInv * exS = 1`. -/
theorem exS_mul_exSInv : exS * exSInv = 1 ∧ exSInv * exS = 1 := by
  constructor <;>
    · ext i j
      fin_cases i <;> fin_cases j <;> decide

/-- `exS` is invertible (`IsUnit exS`). -/
theorem isUnit_exS : IsUnit exS :=
  ⟨⟨exS, exSInv, exS_mul_exSInv.1, exS_mul_exSInv.2⟩, rfl⟩

/-- `exS⁻¹ = exSInv`. -/
theorem exS_inv_eq : exS⁻¹ = exSInv := by
  have h1 : exS * exS⁻¹ = 1 :=
    Matrix.mul_nonsing_inv exS (Matrix.isUnit_iff_isUnit_det exS |>.mp isUnit_exS)
  calc exS⁻¹ = 1 * exS⁻¹ := (Matrix.one_mul _).symm
    _ = (exSInv * exS) * exS⁻¹ := by rw [exS_mul_exSInv.2]
    _ = exSInv * (exS * exS⁻¹) := Matrix.mul_assoc _ _ _
    _ = exSInv := by rw [h1, Matrix.mul_one]

/-- Zero-indexed lookup table for `π` (Section 7, line 530). -/
def exPiList : List ℕ :=
  [13, 24, 8, 17, 29, 7, 20, 0, 9, 28, 4, 25, 2, 10, 22,
   27, 14, 1, 6, 11, 19, 5, 16, 3, 26, 15, 23, 12, 21, 18]

/-- Zero-indexed lookup table for `π⁻¹` (Section 7, line 575). -/
def exPiInvList : List ℕ :=
  [7, 17, 12, 23, 10, 21, 18, 5, 2, 8, 13, 19, 27, 0, 16,
   25, 22, 3, 29, 20, 6, 28, 14, 26, 1, 11, 24, 15, 9, 4]

private def exPermFun (i : Fin 30) : Fin 30 :=
  ⟨exPiInvList.getD i.val 0 % 30, Nat.mod_lt _ (by decide)⟩

private def exPermInvFun (i : Fin 30) : Fin 30 :=
  ⟨exPiList.getD i.val 0 % 30, Nat.mod_lt _ (by decide)⟩

/-- Section 7 column permutation `σ ∈ S_30` such that multiplying on the right by
`σ.permMatrix (ZMod 2)` places column `π(j)` of `S(G_PQ + G_tilde)` into column `j` of `G`
(lines 527–543 and 574–575). -/
def exPerm : Equiv.Perm (Fin 30) where
  toFun := exPermFun
  invFun := exPermInvFun
  left_inv := by
    intro i
    fin_cases i <;> decide
  right_inv := by
    intro i
    fin_cases i <;> decide

/-- Section 7 `6 × 30` masking matrix `G_tilde` chosen from `maskSetEq10 15` (lines 485–492). -/
def exMask : Matrix (Fin 6) (Fin 30) (ZMod 2) :=
  Matrix.of fun r ↦
    match r.val with
    | 0 | 2 | 5 => periodicMask 2 15 ![1, 0]
    | _ => periodicMask 2 15 ![0, 1]

/-- Every row of `exMask` belongs to `maskSetEq10 15`. -/
theorem exMask_rows_mem (r : Fin 6) : exMask r ∈ maskSetEq10 15 := by
  fin_cases r <;>
    · rw [mem_maskSetEq10_iff]
      first | exact Or.inl rfl | exact Or.inr rfl

/-- Full Section 7 private key `{S, R, G_P(x), G_Q(x), G_tilde}`. -/
noncomputable def exPrivateKey : MCCPrivateKey 2 6 2 7 where
  S := exS
  hS := isUnit_exS
  perm := exPerm
  genP := exGenP
  hgenP_deg := exGenP_natDegree_le
  genQ := exGenQ
  hgenQ_deg := exGenQ_natDegree_le
  maskSet := maskSetEq10 15
  mask := exMask
  hmask_rows := exMask_rows_mem

/-! ## Computable Matrix Models and Exact Section 7 Trace Verification -/

/-- Computable `6 × 16` scalar generator matrix `G_P` of Section 7 (lines 439–446). -/
def exBaseGenMat : Matrix (Fin 6) (Fin 16) (ZMod 2) :=
  Matrix.of fun r c ↦
    let p := (interleaveIdxEquiv 2 8).symm c
    if h : r.val ≤ p.1.val ∧ p.1.val ≤ r.val + 2 then
      exGenPCoeffs p.2 ⟨p.1.val - r.val, by omega⟩
    else 0

/-- Computable `6 × 30` high-memory scalar generator matrix `G_PQ` of Section 7 (lines 474–481). -/
def exHighMemGenMat : Matrix (Fin 6) (Fin 30) (ZMod 2) :=
  Matrix.of fun r c ↦
    let p := (interleaveIdxEquiv 2 15).symm c
    if h : r.val ≤ p.1.val ∧ p.1.val ≤ r.val + 9 then
      exGPQCoeffs p.2 ⟨p.1.val - r.val, by omega⟩
    else 0

/-- `exPrivateKey.baseGenMatrix` equals the computable matrix `exBaseGenMat`. -/
theorem exPrivateKey_baseGenMatrix_eq : exPrivateKey.baseGenMatrix = exBaseGenMat := by
  ext r c
  have hc : c = interleaveIdxEquiv 2 8 ((interleaveIdxEquiv 2 8).symm c) :=
    (Equiv.apply_symm_apply _ _).symm
  rw [hc, MCCPrivateKey.baseGenMatrix_eq, convGenMatrix_apply_equiv]
  simp only [exBaseGenMat, Matrix.of_apply, Equiv.symm_apply_apply]
  generalize (interleaveIdxEquiv 2 8).symm c = p
  rcases p with ⟨b, j⟩
  by_cases h : r.val ≤ b.val ∧ b.val ≤ r.val + 2
  · simp only [h]
    have hcoeff := congrFun (congrFun polyGenCoeffs_exGenP j) ⟨b.val - r.val, by omega⟩
    simpa [exPrivateKey] using hcoeff
  · simp [h]

/-- `exPrivateKey.highMemGenMatrix` equals the computable matrix `exHighMemGenMat`. -/
theorem exPrivateKey_highMemGenMatrix_eq : exPrivateKey.highMemGenMatrix = exHighMemGenMat := by
  ext r c
  have hc : c = interleaveIdxEquiv 2 15 ((interleaveIdxEquiv 2 15).symm c) :=
    (Equiv.apply_symm_apply _ _).symm
  rw [hc, MCCPrivateKey.highMemGenMatrix_eq, convGenMatrix_apply_equiv]
  simp only [exHighMemGenMat, Matrix.of_apply, Equiv.symm_apply_apply]
  generalize (interleaveIdxEquiv 2 15).symm c = p
  rcases p with ⟨b, j⟩
  by_cases h : r.val ≤ b.val ∧ b.val ≤ r.val + 9
  · simp only [h]
    have hfn : ∀ (j : Fin 2) (k : Fin 10),
        (highMemPolyGen exGenP exGenQ j).coeff k.val = exGPQCoeffs j k := by
      intro j k
      fin_cases j
      · change (highMemPolyGen exGenP exGenQ 0).coeff k.val = exGPQCoeffs 0 k
        rw [exHighMemPolyGen_eq.1]
        fin_cases k <;> simp [exGPQCoeffs, coeff_one, coeff_X_pow]
      · change (highMemPolyGen exGenP exGenQ 1).coeff k.val = exGPQCoeffs 1 k
        rw [exHighMemPolyGen_eq.2]
        fin_cases k <;> simp [exGPQCoeffs, coeff_X_pow]
    exact hfn j ⟨b.val - r.val, by omega⟩
  · simp [h]

/-- Computable Section 7 public generator matrix `G = S (G_PQ + G_tilde) R`. -/
def exPublicGenMat : Matrix (Fin 6) (Fin 30) (ZMod 2) :=
  exS * (exHighMemGenMat + exMask) * exPerm.permMatrix (ZMod 2)

/-- `exPrivateKey.publicGenMatrix` equals `exPublicGenMat`. -/
theorem exPrivateKey_publicGenMatrix_eq : exPrivateKey.publicGenMatrix = exPublicGenMat := by
  rw [MCCPrivateKey.publicGenMatrix_eq, exPrivateKey_highMemGenMatrix_eq,
    MCCPrivateKey.permMatrix_eq]
  rfl

/-- Section 7 plaintext `m = [1, 1, 1, 0, 0, 1]` (line 435). -/
def exMsg : Fin 6 → ZMod 2 := ![1, 1, 1, 0, 0, 1]

/-- Section 7 base codeword `d = m G_P = [1,1,1,0,0,1,1,0,1,1,1,1,0,1,1,1]` (line 454). -/
theorem ex_baseCodeword_eq :
    exMsg ᵥ* exPrivateKey.baseGenMatrix =
      ![1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1] := by
  rw [exPrivateKey_baseGenMatrix_eq]
  ext c
  fin_cases c <;> decide

/-- Section 7 row run-length increase from `6` in `G_P` to `20` in `G_PQ` (line 483). -/
theorem ex_runLength_increase :
    runLength (exPrivateKey.baseGenMatrix 0) = 6 ∧
    runLength (exPrivateKey.highMemGenMatrix 0) = 20 := by
  rw [exPrivateKey_baseGenMatrix_eq, exPrivateKey_highMemGenMatrix_eq]
  constructor
  · rw [runLength_eq_of_support_nonempty
      (⟨0, by decide⟩ : (Finset.univ.filter fun i : Fin 16 ↦ exBaseGenMat 0 i ≠ 0).Nonempty)]
    decide
  · rw [runLength_eq_of_support_nonempty
      (⟨0, by decide⟩ : (Finset.univ.filter fun i : Fin 30 ↦ exHighMemGenMat 0 i ≠ 0).Nonempty)]
    decide

/-- Section 7 matrix `S (G_PQ + G_tilde)` matches lines 519–524 bit-for-bit. -/
theorem ex_S_mul_masked_rows :
    (exS * (exPrivateKey.highMemGenMatrix + exPrivateKey.mask)) 0 =
      ![0,1,1,1,0,1,0,1,1,1,0,1,1,1,0,0,1,0,0,0,0,0,1,0,0,0,1,1,1,1] ∧
    (exS * (exPrivateKey.highMemGenMatrix + exPrivateKey.mask)) 1 =
      ![1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,0,0,1,0,0,0,1,1,0,0,1,0,0,0] ∧
    (exS * (exPrivateKey.highMemGenMatrix + exPrivateKey.mask)) 2 =
      ![1,0,1,0,0,0,1,0,0,0,1,0,1,0,1,0,1,0,0,1,1,1,0,1,1,0,1,0,1,0] ∧
    (exS * (exPrivateKey.highMemGenMatrix + exPrivateKey.mask)) 3 =
      ![1,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,1,0,0,1,0,0,1,1,0,0,0,1,1,0] ∧
    (exS * (exPrivateKey.highMemGenMatrix + exPrivateKey.mask)) 4 =
      ![0,1,0,1,0,1,0,1,1,1,0,1,1,1,0,1,0,1,0,1,0,1,1,0,0,0,1,0,0,1] ∧
    (exS * (exPrivateKey.highMemGenMatrix + exPrivateKey.mask)) 5 =
      ![0,1,0,1,1,1,0,1,0,1,1,1,1,1,1,1,0,1,1,0,0,0,0,1,1,1,1,1,1,0] := by
  rw [exPrivateKey_highMemGenMatrix_eq, show exPrivateKey.mask = exMask from rfl]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext c; fin_cases c <;> decide)

/-- Section 7 public generator matrix `G` has full row rank `6`. -/
theorem ex_publicGenMatrix_rank : exPrivateKey.publicGenMatrix.rank = 6 := by
  rw [exPrivateKey_publicGenMatrix_eq]
  have hinj : Function.Injective exPublicGenMat.vecMulLinear := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hall : ∀ u : Fin 6 → ZMod 2, u ᵥ* exPublicGenMat = 0 → u = 0 := by decide
    exact hall w hw
  rw [← Matrix.finrank_generatedBy, Matrix.generatedBy_def]
  have hfin := LinearEquiv.finrank_eq (LinearEquiv.ofInjective _ hinj)
  simpa using hfin.symm

/-- Section 7 weight-3 channel error vector `e` with errors at 1-based positions `4, 17, 19`
(0-based indices `3, 16, 18`; lines 555–568). -/
def exErr : Fin 30 → ZMod 2 :=
  fun i ↦ if i.val = 3 ∨ i.val = 16 ∨ i.val = 18 then 1 else 0

/-- The Hamming weight of `exErr` is `3` (line 555). -/
theorem exErr_hammingNorm : hammingNorm exErr = 3 := by
  decide

/-- Section 7 ciphertext `c_e = m G + e` (lines 564–565) and inverse-permuted vector
`c_tilde = c_e R^T` (lines 580–581) match the paper bit-for-bit. -/
theorem ex_ciphertext_and_invPermute :
    let pk := exPrivateKey.toPublicKey (1 / 10 : ℝ) (1 + X + X ^ 2)
    let c_e := encryptCiphertext pk exMsg exErr
    c_e = ![1,0,0,0,1,1,1,0,1,1,0,1,0,0,0,0,1,1,0,1,1,1,0,1,0,0,1,0,1,0] ∧
    invPermute exPrivateKey c_e =
      ![0,1,0,1,0,1,0,1,0,1,0,1,0,1,1,0,0,0,0,1,1,1,0,1,0,1,0,0,1,1] := by
  intro pk c_e
  have hce : c_e =
      ((exMsg ᵥ* exS) ᵥ* (exHighMemGenMat + exMask)) ∘ exPerm.symm + exErr := by
    rw [show c_e = encryptCiphertext pk exMsg exErr from rfl, encryptCiphertext_eq,
      encryptCodeword_eq, MCCPrivateKey.toPublicKey_genMatrix, exPrivateKey_publicGenMatrix_eq,
      exPublicGenMat, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, Matrix.vecMul_permMatrix]
  have hce_val : c_e = ![1,0,0,0,1,1,1,0,1,1,0,1,0,0,0,0,1,1,0,1,1,1,0,1,0,0,1,0,1,0] := by
    rw [hce]
    ext c
    fin_cases c <;> decide
  refine ⟨hce_val, ?_⟩
  rw [invPermute_eq, MCCPrivateKey.permMatrix_eq, hce_val]
  change (![1,0,0,0,1,1,1,0,1,1,0,1,0,0,0,0,1,1,0,1,1,1,0,1,0,0,1,0,1,0] : Fin 30 → ZMod 2) ᵥ*
      (exPerm.permMatrix (ZMod 2))ᵀ = _
  rw [Matrix.transpose_permMatrix, Matrix.vecMul_permMatrix, Equiv.Perm.inv_def, Equiv.symm_symm]
  ext c
  fin_cases c <;> decide

/-- Section 7 inverse-permuted received vector `c_tilde` (lines 580–581). -/
def exCTilde : Fin 30 → ZMod 2 :=
  ![0,1,0,1,0,1,0,1,0,1,0,1,0,1,1,0,0,0,0,1,1,1,0,1,0,1,0,0,1,1]

private theorem interleaveIdxEquiv_2_15_eq (t : Fin 15) (j : Fin 2) :
    interleaveIdxEquiv 2 15 (t, j) = ⟨2 * t.val + j.val, by omega⟩ :=
  Fin.ext (interleaveIdxEquiv_val 2 15 t j)

/-- Section 7 Step 2–3: exact unmasked channel polynomials (lines 593–597) and exact quotients and
remainders upon division by `q_0(x) = 1 + x^7` and `q_1(x) = x^7` (lines 604–610). -/
theorem ex_step2_step3_divisions :
    let u00 := vecToPoly (deinterleave (n := 2) (L := 15) exCTilde 0)
    let u10 := vecToPoly (deinterleave (n := 2) (L := 15) (exCTilde - periodicMask 2 15 ![1, 0]) 0)
    let u01 := vecToPoly (deinterleave (n := 2) (L := 15) exCTilde 1)
    let u11 := vecToPoly (deinterleave (n := 2) (L := 15) (exCTilde - periodicMask 2 15 ![0, 1]) 1)
    (u00 = X ^ 7 + X ^ 10 + X ^ 14 ∧
      u00 / (1 + X ^ 7) = X ^ 3 + X ^ 7 ∧ u00 % (1 + X ^ 7) = X ^ 3) ∧
    (u10 = 1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 8 + X ^ 9 + X ^ 11 + X ^ 12 +
        X ^ 13 ∧
      u10 / (1 + X ^ 7) = X + X ^ 2 + X ^ 4 + X ^ 5 + X ^ 6 ∧ u10 % (1 + X ^ 7) = 1 + X ^ 3) ∧
    (u01 = 1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 9 + X ^ 10 + X ^ 11 + X ^ 12 +
        X ^ 14 ∧
      u01 / X ^ 7 = X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 7 ∧
      u01 % X ^ 7 = 1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6) ∧
    (u11 = X ^ 7 + X ^ 8 + X ^ 13 ∧
      u11 / X ^ 7 = 1 + X + X ^ 6 ∧ u11 % X ^ 7 = 0) := by
  intro u00 u10 u01 u11
  have hQ0_ne : (1 + X ^ 7 : Polynomial (ZMod 2)) ≠ 0 := by
    intro h0; have hc := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff 0) h0
    simp [coeff_X_pow] at hc
  have hQ0_deg : (1 + X ^ 7 : Polynomial (ZMod 2)).natDegree = 7 := by
    have hlt : (1 : Polynomial (ZMod 2)).natDegree < (X ^ 7 : Polynomial (ZMod 2)).natDegree := by
      rw [natDegree_one, natDegree_X_pow]; norm_num
    rw [natDegree_add_eq_right_of_natDegree_lt hlt, natDegree_X_pow]
  have hdiv_check : ∀ (f q r p : Polynomial (ZMod 2)),
      p ≠ 0 → f = q * p + r → r.degree < p.degree → f / p = q ∧ f % p = r := by
    intro f q r p hp heq hlt
    have hm := monic_of_ne_zero_zmod2 hp
    have hr0 : r / p = 0 := by
      rw [Polynomial.div_def, hm.leadingCoeff, inv_one, map_one, one_mul, mul_one,
        Polynomial.divByMonic_eq_zero_iff hm]
      exact hlt
    have hrmod : r % p = r := by
      rw [Polynomial.mod_def, hm.leadingCoeff, inv_one, map_one, mul_one]
      exact (Polynomial.modByMonic_eq_self_iff hm).mpr hlt
    rw [heq, (poly_mul_add_div_eq hp).1, (poly_mul_add_div_eq hp).2, hr0, add_zero, hrmod]
    exact ⟨rfl, rfl⟩
  have hu00 : u00 = X ^ 7 + X ^ 10 + X ^ 14 := by
    have hfn : ∀ idx : Fin 15, deinterleave (n := 2) (L := 15) exCTilde 0 idx =
        (X ^ 7 + X ^ 10 + X ^ 14 : Polynomial (ZMod 2)).coeff idx.val := by
      intro idx
      rw [deinterleave_apply, interleaveIdxEquiv_2_15_eq]
      fin_cases idx <;> simp [exCTilde, coeff_X_pow]
    ext k
    by_cases hk : k < 15
    · rw [coeff_vecToPoly_of_lt _ hk]
      exact hfn ⟨k, hk⟩
    · rw [coeff_vecToPoly_of_ge _ (Nat.le_of_not_lt hk)]
      simp [coeff_X_pow, show k ≠ 7 by omega, show k ≠ 10 by omega, show k ≠ 14 by omega]
  have hu10 : u10 = 1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 8 + X ^ 9 +
      X ^ 11 + X ^ 12 + X ^ 13 := by
    have hfn : ∀ idx : Fin 15,
        deinterleave (n := 2) (L := 15) (exCTilde - periodicMask 2 15 ![1, 0]) 0 idx =
        (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 8 + X ^ 9 + X ^ 11 + X ^ 12 +
          X ^ 13 : Polynomial (ZMod 2)).coeff idx.val := by
      intro idx
      rw [deinterleave_apply, Pi.sub_apply, periodicMask_apply_equiv, interleaveIdxEquiv_2_15_eq]
      fin_cases idx <;> simp [exCTilde, coeff_one, coeff_X, coeff_X_pow]
    ext k
    by_cases hk : k < 15
    · rw [coeff_vecToPoly_of_lt _ hk]
      exact hfn ⟨k, hk⟩
    · rw [coeff_vecToPoly_of_ge _ (Nat.le_of_not_lt hk)]
      simp [coeff_one, coeff_X, coeff_X_pow, show k ≠ 0 by omega, show 1 ≠ k by omega,
        show k ≠ 2 by omega, show k ≠ 3 by omega, show k ≠ 4 by omega, show k ≠ 5 by omega,
        show k ≠ 6 by omega, show k ≠ 8 by omega, show k ≠ 9 by omega, show k ≠ 11 by omega,
        show k ≠ 12 by omega, show k ≠ 13 by omega]
  have hu01 : u01 = 1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 9 + X ^ 10 +
      X ^ 11 + X ^ 12 + X ^ 14 := by
    have hfn : ∀ idx : Fin 15, deinterleave (n := 2) (L := 15) exCTilde 1 idx =
        (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 9 + X ^ 10 + X ^ 11 + X ^ 12 +
          X ^ 14 : Polynomial (ZMod 2)).coeff idx.val := by
      intro idx
      rw [deinterleave_apply, interleaveIdxEquiv_2_15_eq]
      fin_cases idx <;> simp [exCTilde, coeff_one, coeff_X, coeff_X_pow]
    ext k
    by_cases hk : k < 15
    · rw [coeff_vecToPoly_of_lt _ hk]
      exact hfn ⟨k, hk⟩
    · rw [coeff_vecToPoly_of_ge _ (Nat.le_of_not_lt hk)]
      simp [coeff_one, coeff_X, coeff_X_pow, show k ≠ 0 by omega, show 1 ≠ k by omega,
        show k ≠ 2 by omega, show k ≠ 3 by omega, show k ≠ 4 by omega, show k ≠ 5 by omega,
        show k ≠ 6 by omega, show k ≠ 9 by omega, show k ≠ 10 by omega, show k ≠ 11 by omega,
        show k ≠ 12 by omega, show k ≠ 14 by omega]
  have hu11 : u11 = X ^ 7 + X ^ 8 + X ^ 13 := by
    have hfn : ∀ idx : Fin 15,
        deinterleave (n := 2) (L := 15) (exCTilde - periodicMask 2 15 ![0, 1]) 1 idx =
        (X ^ 7 + X ^ 8 + X ^ 13 : Polynomial (ZMod 2)).coeff idx.val := by
      intro idx
      rw [deinterleave_apply, Pi.sub_apply, periodicMask_apply_equiv, interleaveIdxEquiv_2_15_eq]
      fin_cases idx <;> simp [exCTilde, coeff_X_pow]
    ext k
    by_cases hk : k < 15
    · rw [coeff_vecToPoly_of_lt _ hk]
      exact hfn ⟨k, hk⟩
    · rw [coeff_vecToPoly_of_ge _ (Nat.le_of_not_lt hk)]
      simp [coeff_X_pow, show k ≠ 7 by omega, show k ≠ 8 by omega, show k ≠ 13 by omega]
  have hz2 : ∀ p : Polynomial (ZMod 2), p + p = 0 := fun p ↦ by
    ext k; rw [coeff_add, coeff_zero, zmod2_add_self]
  have hd00 := hdiv_check u00 (X ^ 3 + X ^ 7) (X ^ 3) (1 + X ^ 7) hQ0_ne (by
    rw [hu00]
    calc (X ^ 7 + X ^ 10 + X ^ 14 : Polynomial (ZMod 2))
        = (X ^ 3 + X ^ 3) + (X ^ 7 + X ^ 10 + X ^ 14) := by rw [hz2, zero_add]
      _ = (X ^ 3 + X ^ 7) * (1 + X ^ 7) + X ^ 3 := by ring) (by
    rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hQ0_ne, hQ0_deg]
    exact WithBot.coe_lt_coe.mpr (by norm_num))
  have hd10 := hdiv_check u10 (X + X ^ 2 + X ^ 4 + X ^ 5 + X ^ 6) (1 + X ^ 3) (1 + X ^ 7) hQ0_ne
    (by rw [hu10]; ring)
    (by
      rw [Polynomial.degree_eq_natDegree hQ0_ne, hQ0_deg]
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) ?_
      rw [Polynomial.degree_one, Polynomial.degree_X_pow]
      exact max_lt (WithBot.coe_lt_coe.mpr (by norm_num)) (WithBot.coe_lt_coe.mpr (by norm_num)))
  have hd01 := hdiv_check u01 (X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 7)
    (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6) (X ^ 7) (pow_ne_zero 7 X_ne_zero)
    (by rw [hu01]; ring)
    (by
      rw [Polynomial.degree_X_pow]
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ (by
        rw [Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.mpr (by norm_num)))
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ (by
        rw [Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.mpr (by norm_num)))
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ (by
        rw [Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.mpr (by norm_num)))
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ (by
        rw [Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.mpr (by norm_num)))
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ (by
        rw [Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.mpr (by norm_num)))
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ (by
        rw [Polynomial.degree_X]; exact WithBot.coe_lt_coe.mpr (by norm_num)))
      rw [Polynomial.degree_one]; exact WithBot.coe_lt_coe.mpr (by norm_num))
  have hd11 := hdiv_check u11 (1 + X + X ^ 6) 0 (X ^ 7) (pow_ne_zero 7 X_ne_zero)
    (by rw [hu11]; ring)
    (by rw [Polynomial.degree_zero, Polynomial.degree_X_pow]; exact WithBot.bot_lt_coe 7)
  exact ⟨⟨hu00, hd00⟩, ⟨hu10, hd10⟩, ⟨hu01, hd01⟩, ⟨hu11, hd11⟩⟩

/-- Section 7 Step 4 interleaved quotient candidates `d_0, d_1, d_2, d_3` (lines 615–645 and
Figure 2 caption line 679). -/
def exD0 : Fin 16 → ZMod 2 := interleave ![![0,0,0,1,0,0,0,1], ![0,0,1,1,1,1,0,1]]
/-- Candidate `d_1 = (d_0)_0 ∧ (d_1)_1`. -/
def exD1 : Fin 16 → ZMod 2 := interleave ![![0,0,0,1,0,0,0,1], ![1,1,0,0,0,0,1,0]]
/-- Candidate `d_2 = (d_1)_0 ∧ (d_0)_1`. -/
def exD2 : Fin 16 → ZMod 2 := interleave ![![0,1,1,0,1,1,1,0], ![0,0,1,1,1,1,0,1]]
/-- Candidate `d_3 = (d_1)_0 ∧ (d_1)_1 = [0,1,1,1,1,0,0,0,1,0,1,0,1,1,0,0]` (Figure 2, line 679). -/
def exD3 : Fin 16 → ZMod 2 := interleave ![![0,1,1,0,1,1,1,0], ![1,1,0,0,0,0,1,0]]

/-- Candidate `d_3` matches Figure 2 caption `[0111100010101100]` bit-for-bit (line 679). -/
theorem exD3_eq_fig2 : exD3 = ![0,1,1,1,1,0,0,0,1,0,1,0,1,1,0,0] := by
  ext c
  fin_cases c <;> decide

/-- **Section 7 Step 5–6 Verified Parallel Viterbi Decoding and Plaintext Recovery**
(lines 649–674):
1. Running `viterbiDecode exGenPCoeffs` on `d_3` yields minimum distance `2` and scrambled
   message `m S = [1, 1, 0, 1, 1, 0]`,
2. The other three candidates `d_0, d_1, d_2` yield minimum distances `3, 3, 4` (strictly `> 2`),
3. Multiplying `[1, 1, 0, 1, 1, 0]` by `S⁻¹` recovers `m = [1, 1, 1, 0, 0, 1]`. -/
theorem ex_step5_step6_viterbi_and_recovery :
    (viterbiDecode (K := 6) exGenPCoeffs exD3).1 = 2 ∧
    (viterbiDecode (K := 6) exGenPCoeffs exD3).2 = ![1, 1, 0, 1, 1, 0] ∧
    (viterbiDecode (K := 6) exGenPCoeffs exD0).1 = 3 ∧
    (viterbiDecode (K := 6) exGenPCoeffs exD1).1 = 3 ∧
    (viterbiDecode (K := 6) exGenPCoeffs exD2).1 = 4 ∧
    (viterbiDecode (K := 6) exGenPCoeffs exD3).2 ᵥ* exSInv = exMsg := by
  refine ⟨by decide, ?_, by decide, by decide, by decide, ?_⟩
  · ext i
    fin_cases i <;> decide
  · ext i
    fin_cases i <;> decide

/-! ## Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witness -/

/-- Exact minimum distance of Section 7's terminated base convolutional code `C_P` is `5`. -/
theorem exBaseCode_hammingMinDist :
    Set.hammingMinDist (exPrivateKey.baseCode : Set (Fin 16 → ZMod 2)) = 5 := by
  classical
  have hcw : (![1, 0, 0, 0, 0, 0] : Fin 6 → ZMod 2) ᵥ* exPrivateKey.baseGenMatrix ∈
      (exPrivateKey.baseCode : Set (Fin 16 → ZMod 2)) := by
    rw [SetLike.mem_coe, MCCPrivateKey.baseCode_eq, Matrix.mem_generatedBy_iff]
    exact ⟨![1, 0, 0, 0, 0, 0], rfl⟩
  have h0 : (0 : Fin 16 → ZMod 2) ∈ (exPrivateKey.baseCode : Set (Fin 16 → ZMod 2)) :=
    exPrivateKey.baseCode.zero_mem
  have hne : (![1, 0, 0, 0, 0, 0] : Fin 6 → ZMod 2) ᵥ* exPrivateKey.baseGenMatrix ≠ 0 := by
    rw [exPrivateKey_baseGenMatrix_eq]
    decide
  have hnt : (exPrivateKey.baseCode : Set (Fin 16 → ZMod 2)).Nontrivial :=
    ⟨_, hcw, _, h0, hne⟩
  have hge : 5 ≤ Set.hammingMinDist (exPrivateKey.baseCode : Set (Fin 16 → ZMod 2)) := by
    rw [Set.le_hammingMinDist_iff hnt]
    intro x hx y hy hxy
    rw [SetLike.mem_coe, MCCPrivateKey.baseCode_eq, MCCPrivateKey.baseGenMatrix_eq,
      Matrix.mem_generatedBy_iff] at hx hy
    rcases hx with ⟨u, rfl⟩
    rcases hy with ⟨v, rfl⟩
    have huv : u - v ≠ 0 := by
      intro h0'
      have heq : u = v := sub_eq_zero.mp h0'
      exact hxy (by rw [heq])
    have hpoly_ne : vecToPoly (u - v) ≠ 0 := fun h0' ↦
      huv (vecToPoly_injective 6 (by simpa using h0'))
    have hdist : hammingDist (u ᵥ* convGenMatrix 6 2 2 exGenP) (v ᵥ* convGenMatrix 6 2 2 exGenP) =
        hammingNorm ((u - v) ᵥ* convGenMatrix 6 2 2 exGenP) := by
      rw [hammingDist_eq_hammingNorm, Matrix.sub_vecMul]
      congr 1
      ext i
      simp only [Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]
      rw [zmod2_neg_eq, zmod2_neg_eq]
    change 5 ≤ hammingDist (u ᵥ* convGenMatrix 6 2 2 exGenP) (v ᵥ* convGenMatrix 6 2 2 exGenP)
    rw [hdist, vecMul_convGenMatrix_eq_interleave exGenP_natDegree_le, hammingNorm_interleave]
    have hsum : ∑ j : Fin 2, hammingNorm (polyToVec 8 (vecToPoly (u - v) * exGenP j)) =
        ∑ j : Fin 2, (vecToPoly (u - v) * exGenP j).support.card := by
      refine Finset.sum_congr rfl fun j _ ↦ hammingNorm_polyToVec fun k hk ↦ ?_
      apply coeff_eq_zero_of_natDegree_lt
      exact lt_of_le_of_lt natDegree_mul_le
        (by have := natDegree_vecToPoly_lt (by norm_num : 0 < 6) (u - v)
            have := exGenP_natDegree_le j
            omega)
    rw [hsum, ← convFreeDist_exGenP]
    exact convFreeDist_le_of_ne_zero exGenP hpoly_ne
  have hle : Set.hammingMinDist (exPrivateKey.baseCode : Set (Fin 16 → ZMod 2)) ≤ 5 := by
    have hdist5 : hammingDist
        ((![1, 0, 0, 0, 0, 0] : Fin 6 → ZMod 2) ᵥ* exPrivateKey.baseGenMatrix) 0 = 5 := by
      rw [exPrivateKey_baseGenMatrix_eq]
      decide
    exact hdist5 ▸ Set.hammingMinDist_le hcw h0 hne
  exact le_antisymm hle hge

/-- **Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witness**:
instantiates `decrypt_correct_of_bounded_error`, `MCCPrivateKey.rank_highMemGenMatrix_eq`, and
`MCCPrivateKey.rank_publicGenMatrix_eq` simultaneously on Section 7's non-degenerate `6 × 30` MCC
with degree-2 CRC polynomial `r(x) = 1 + x + x^2`, nontrivial 4-bit plaintext `m = [1, 0, 1, 1]`,
and weight-3 channel error `exErr` (whose post-division quotient error has weight `2 ≤ t = 2`). -/
theorem mcc_nonvacuity_witness :
    let rPoly : Polynomial (ZMod 2) := 1 + X + X ^ 2
    let m : Fin (6 - 2) → ZMod 2 := ![1, 0, 1, 1]
    rPoly ≠ 0 ∧ rPoly.natDegree = 2 ∧
    (∃ j : Fin 2, exPrivateKey.genP j ≠ 0) ∧
    (∀ j : Fin 2, exPrivateKey.genQ j ≠ 0) ∧
    2 * 2 + 1 ≤ Set.hammingMinDist (exPrivateKey.baseCode : Set (Fin 16 → ZMod 2)) ∧
    hammingNorm (postDivErrorVec exPrivateKey exErr) = 2 ∧
    exPrivateKey.highMemGenMatrix.rank = 6 ∧
    exPrivateKey.publicGenMatrix.rank = 6 ∧
    (let pk := exPrivateKey.toPublicKey (1 / 10 : ℝ) rPoly
     let m_r := crcEncodeVec rPoly m
     let d_true := (m_r ᵥ* exPrivateKey.S) ᵥ* exPrivateKey.baseGenMatrix +
       postDivErrorVec exPrivateKey exErr
     let c_tilde := invPermute exPrivateKey (encryptCiphertext pk m_r exErr)
     let dec := (viterbiDecode (K := 6) (polyGenCoeffs 2 exPrivateKey.genP) d_true).2 ᵥ*
       exPrivateKey.S⁻¹
     d_true ∈ candidateQuotients exPrivateKey c_tilde ∧
     crcCheck rPoly dec ∧
     crcStripVec dec = m) := by
  intro rPoly m
  have hr_deg : rPoly.natDegree = 2 := by
    have hle : (1 + X : Polynomial (ZMod 2)).natDegree ≤ 1 :=
      (natDegree_add_le 1 X).trans (by simp)
    have hlt : (1 + X : Polynomial (ZMod 2)).natDegree <
        (X ^ 2 : Polynomial (ZMod 2)).natDegree := by
      rw [natDegree_X_pow]; omega
    rw [show rPoly = 1 + X + X ^ 2 from rfl, natDegree_add_eq_right_of_natDegree_lt hlt,
      natDegree_X_pow]
  have hr_ne : rPoly ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hr_deg; omega
  have hP_ne : ∃ j : Fin 2, exPrivateKey.genP j ≠ 0 := ⟨0, exGenP_ne_zero 0⟩
  have hQ_ne : ∀ j : Fin 2, exPrivateKey.genQ j ≠ 0 := exGenQ_ne_zero
  have hdist : 2 * 2 + 1 ≤ Set.hammingMinDist (exPrivateKey.baseCode : Set (Fin 16 → ZMod 2)) := by
    rw [exBaseCode_hammingMinDist]
  have herr_wt : hammingNorm (postDivErrorVec exPrivateKey exErr) = 2 := by
    have hperr0 :
        vecToPoly (deinterleave (n := 2) (L := 15) (exErr ᵥ* exPrivateKey.permMatrixᵀ) 0) =
        X ^ 3 + X ^ 7 := by
      have hfn : ∀ idx : Fin 15,
          deinterleave (n := 2) (L := 15) (exErr ᵥ* exPrivateKey.permMatrixᵀ) 0 idx =
          (X ^ 3 + X ^ 7 : Polynomial (ZMod 2)).coeff idx.val := by
        intro idx
        rw [MCCPrivateKey.permMatrix_eq, Matrix.transpose_permMatrix, Matrix.vecMul_permMatrix,
          Equiv.Perm.inv_def, Equiv.symm_symm, deinterleave_apply, interleaveIdxEquiv_2_15_eq]
        fin_cases idx <;>
          simp [exPrivateKey, exErr, exPerm, exPermFun, exPiInvList, coeff_X_pow]
      ext k
      by_cases hk : k < 15
      · rw [coeff_vecToPoly_of_lt _ hk]
        exact hfn ⟨k, hk⟩
      · rw [coeff_vecToPoly_of_ge _ (Nat.le_of_not_lt hk)]
        simp [coeff_X_pow, show k ≠ 3 by omega, show k ≠ 7 by omega]
    have hperr1 :
        vecToPoly (deinterleave (n := 2) (L := 15) (exErr ᵥ* exPrivateKey.permMatrixᵀ) 1) =
        X ^ 8 := by
      have hfn : ∀ idx : Fin 15,
          deinterleave (n := 2) (L := 15) (exErr ᵥ* exPrivateKey.permMatrixᵀ) 1 idx =
          (X ^ 8 : Polynomial (ZMod 2)).coeff idx.val := by
        intro idx
        rw [MCCPrivateKey.permMatrix_eq, Matrix.transpose_permMatrix, Matrix.vecMul_permMatrix,
          Equiv.Perm.inv_def, Equiv.symm_symm, deinterleave_apply, interleaveIdxEquiv_2_15_eq]
        fin_cases idx <;>
          simp [exPrivateKey, exErr, exPerm, exPermFun, exPiInvList, coeff_X_pow]
      ext k
      by_cases hk : k < 15
      · rw [coeff_vecToPoly_of_lt _ hk]
        exact hfn ⟨k, hk⟩
      · rw [coeff_vecToPoly_of_ge _ (Nat.le_of_not_lt hk)]
        simp [coeff_X_pow, show k ≠ 8 by omega]
    have hq0_div : (X ^ 3 + X ^ 7 : Polynomial (ZMod 2)) / (1 + X ^ 7) = 1 := by
      rw [add_comm (X ^ 3), poly_add_div,
        X_pow_div_one_add_X_pow (by norm_num : 0 < 7) 7,
        X_pow_div_one_add_X_pow (by norm_num : 0 < 7) 3]
      simp
    have hq1_div : (X ^ 8 : Polynomial (ZMod 2)) / X ^ 7 = X := by
      ext k
      rw [coeff_div_X_pow, coeff_X_pow, coeff_X]
      by_cases hk : k = 1
      · simp [hk]
      · simp [Ne.symm hk, show k + 7 ≠ 8 by omega]
    rw [hammingNorm_postDivErrorVec, Fin.sum_univ_two]
    change hammingNorm (polyToVec 8
        (vecToPoly (deinterleave (n := 2) (L := 15) (exErr ᵥ* exPrivateKey.permMatrixᵀ) 0) /
          exGenQ 0)) +
      hammingNorm (polyToVec 8
        (vecToPoly (deinterleave (n := 2) (L := 15) (exErr ᵥ* exPrivateKey.permMatrixᵀ) 1) /
          exGenQ 1)) = 2
    rw [hperr0, hperr1]
    simp only [exGenQ, Matrix.cons_val_zero, Matrix.cons_val_one, hq0_div, hq1_div]
    have h1 : hammingNorm (polyToVec 8 (1 : Polynomial (ZMod 2))) = 1 := by
      have hs1 : (1 : Polynomial (ZMod 2)).support = {0} := by
        ext k; simp [mem_support_iff, coeff_one]
      rw [hammingNorm_polyToVec (fun k hk ↦ by simp [coeff_one, show k ≠ 0 by omega]),
        hs1, Finset.card_singleton]
    have h2 : hammingNorm (polyToVec 8 (X : Polynomial (ZMod 2))) = 1 := by
      rw [hammingNorm_polyToVec (fun k hk ↦ by simp [coeff_X, show 1 ≠ k by omega]),
        Polynomial.support_X, Finset.card_singleton]
    rw [h1, h2]
  have hdec := decrypt_correct_of_bounded_error exPrivateKey (1 / 10 : ℝ) rPoly hr_ne hr_deg
    (by norm_num) hP_ne hQ_ne hdist m exErr (le_of_eq herr_wt)
  refine ⟨hr_ne, hr_deg, hP_ne, hQ_ne, hdist, herr_wt,
    exPrivateKey.rank_highMemGenMatrix_eq ⟨0, exGenP_ne_zero 0, exGenQ_ne_zero 0⟩,
    ex_publicGenMatrix_rank, hdec.1, hdec.2.2.2.2.1, hdec.2.2.2.2.2⟩

end

end Papers.arxiv_2510_15515
