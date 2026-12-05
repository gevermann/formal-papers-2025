module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meir Ariel, "Decryption Through Polynomial
   Ambiguity: Noise-Enhanced High-Memory Convolutional Codes for Post-Quantum Cryptography",
   arXiv:2512.02822, https://arxiv.org/abs/2512.02822, DOI:
   https://doi.org/10.5121/ijcis.2025.15401. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_02822.Defs
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 9 Equation (42) Free-Distance Counterexample and Window Failure Probability Bounds

This module formalizes the remaining Section 9 decoding-performance results of Meir Ariel,
*"Decryption Through Polynomial Ambiguity: Noise-Enhanced High-Memory Convolutional Codes for
Post-Quantum Cryptography"* (`arXiv:2512.02822`, lines 765–789):

1. **Equation (42) free-distance counterexample (`eq42_free_distance_le_28`)**:
   for the rate-`1/4`, memory-`10` octal convolutional code `G_P(x) = [2327, 2313, 2671, 3175]`
   (lines 768–771), the source paper states `d_free = 29` (correcting up to `14` errors per 44-bit
   window). Because the four octal generators have binary Hamming weights `7 + 6 + 7 + 8 = 28 < 29`,
   the single-impulse codeword `m(x) = 1` has exact weight `28` under both LSB-first and MSB-first
   octal bit-ordering conventions, refuting `d_free = 29` for every message length `K ≥ 1` (see
   `Papers/arxiv_2512_02822/README.md`, `## Formalization Notes`).
2. **Decoding-window failure and multi-window success probability bounds (lines 785–788)**:
   certified rational bounds for `P(Bin(44, 0.1175) > 14) ∈ (8.99 × 10⁻⁵, 9.00 × 10⁻⁵)` and
   `(1 - P(Bin(44, 0.1175) > 14))^228 ∈ (0.979, 0.980)`.
-/

public section

namespace Papers.arxiv_2512_02822

open Matrix Polynomial

private theorem poly_natDegree_le_of_coeff_zero {f : (ZMod 2)[X]} {d : ℕ}
    (h : ∀ k, d < k → f.coeff k = 0) : f.natDegree ≤ d := by
  by_contra hgt
  push Not at hgt
  by_cases hf : f = 0
  · subst hf; simp at hgt
  · have hlead : f.leadingCoeff = 0 := by
      rw [Polynomial.leadingCoeff]
      exact h f.natDegree hgt
    exact hf (Polynomial.leadingCoeff_eq_zero.mp hlead)

private theorem poly_natDegree_eq_of_top_coeff {f : (ZMod 2)[X]} {d : ℕ}
    (hd : f.coeff d ≠ 0) (h : ∀ k, d < k → f.coeff k = 0) : f.natDegree = d := by
  apply le_antisymm (poly_natDegree_le_of_coeff_zero h)
  exact Polynomial.le_natDegree_of_ne_zero hd

/-! ### Section 9, Equation (42): Free-Distance Counterexample (`d_free ≤ 28 < 29`) -/

section Eq42Counterexample

/-- Binary polynomial constructor from an 11-bit octal integer (LSB-first: bit `k` is the
coefficient of `X^k`). -/
noncomputable def polyFromBitsLSB (bits : ℕ) : (ZMod 2)[X] :=
  ∑ k ∈ Finset.range 11, Polynomial.C ((((bits / 2 ^ k) % 2 : ℕ) : ZMod 2)) * X ^ k

/-- Binary polynomial constructor from an 11-bit octal integer (MSB-first: bit `10 - k` is the
coefficient of `X^k`). -/
noncomputable def polyFromBitsMSB (bits : ℕ) : (ZMod 2)[X] :=
  ∑ k ∈ Finset.range 11, Polynomial.C ((((bits / 2 ^ (10 - k)) % 2 : ℕ) : ZMod 2)) * X ^ k

/-- Section 9, Equation (42) octal rate-`1/4`, memory-`10` generator polynomials
`G_P(x) = [2327_8, 2313_8, 2671_8, 3175_8]` under the LSB-first octal bit-ordering convention. -/
noncomputable def eq42PolysLSB : Fin 4 → (ZMod 2)[X] :=
  ![polyFromBitsLSB 1239, polyFromBitsLSB 1227, polyFromBitsLSB 1465, polyFromBitsLSB 1661]

/-- Section 9, Equation (42) octal rate-`1/4`, memory-`10` generator polynomials
`G_P(x) = [2327_8, 2313_8, 2671_8, 3175_8]` under the MSB-first octal bit-ordering convention. -/
noncomputable def eq42PolysMSB : Fin 4 → (ZMod 2)[X] :=
  ![polyFromBitsMSB 1239, polyFromBitsMSB 1227, polyFromBitsMSB 1465, polyFromBitsMSB 1661]

private theorem coeff_polyFromBitsLSB (bits k : ℕ) :
    (polyFromBitsLSB bits).coeff k =
      if k < 11 then (((bits / 2 ^ k) % 2 : ℕ) : ZMod 2) else 0 := by
  unfold polyFromBitsLSB
  change Polynomial.lcoeff (ZMod 2) k
      (∑ j ∈ Finset.range 11, Polynomial.C ((((bits / 2 ^ j) % 2 : ℕ) : ZMod 2)) * X ^ j) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      simp [Ne.symm hbk]
    · intro hmem
      exact absurd (Finset.mem_range.mpr hk) hmem
  · apply Finset.sum_eq_zero
    intro b hb
    rw [Finset.mem_range] at hb
    have hne : k ≠ b := by omega
    simp [hne]

private theorem coeff_polyFromBitsMSB (bits k : ℕ) :
    (polyFromBitsMSB bits).coeff k =
      if k < 11 then (((bits / 2 ^ (10 - k)) % 2 : ℕ) : ZMod 2) else 0 := by
  unfold polyFromBitsMSB
  change Polynomial.lcoeff (ZMod 2) k
      (∑ j ∈ Finset.range 11,
        Polynomial.C ((((bits / 2 ^ (10 - j)) % 2 : ℕ) : ZMod 2)) * X ^ j) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      simp [Ne.symm hbk]
    · intro hmem
      exact absurd (Finset.mem_range.mpr hk) hmem
  · apply Finset.sum_eq_zero
    intro b hb
    rw [Finset.mem_range] at hb
    have hne : k ≠ b := by omega
    simp [hne]

private theorem polyWeight_polyFromBitsLSB (bits : ℕ) :
    polyWeight (polyFromBitsLSB bits) =
      ((Finset.range 11).filter fun k ↦ (bits / 2 ^ k) % 2 = 1).card := by
  rw [polyWeight_eq_card_support]
  congr 1
  ext k
  simp only [Polynomial.mem_support_iff, coeff_polyFromBitsLSB, Finset.mem_filter,
    Finset.mem_range]
  by_cases hk : k < 11
  · simp only [hk, ↓reduceIte, true_and]
    have hmod : (bits / 2 ^ k) % 2 = 0 ∨ (bits / 2 ^ k) % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · simp [h0]
    · simp [h1]
  · simp [hk]

private theorem polyWeight_polyFromBitsMSB (bits : ℕ) :
    polyWeight (polyFromBitsMSB bits) =
      ((Finset.range 11).filter fun k ↦ (bits / 2 ^ (10 - k)) % 2 = 1).card := by
  rw [polyWeight_eq_card_support]
  congr 1
  ext k
  simp only [Polynomial.mem_support_iff, coeff_polyFromBitsMSB, Finset.mem_filter,
    Finset.mem_range]
  by_cases hk : k < 11
  · simp only [hk, ↓reduceIte, true_and]
    have hmod : (bits / 2 ^ (10 - k)) % 2 = 0 ∨ (bits / 2 ^ (10 - k)) % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · simp [h0]
    · simp [h1]
  · simp [hk]

/-- The four octal generators `[2327_8, 2313_8, 2671_8, 3175_8]` of Equation (42) all have exact
degree `10` (memory `p = 10`) and binary Hamming weights `7, 6, 7, 8` (summing to `28`) under
both LSB-first and MSB-first octal conventions. -/
theorem eq42_generator_degrees_and_weights :
    (∀ i : Fin 4, (eq42PolysLSB i).natDegree = 10) ∧
      (∀ i : Fin 4, (eq42PolysMSB i).natDegree = 10) ∧
      (∑ i : Fin 4, polyWeight (eq42PolysLSB i) = 28) ∧
      (∑ i : Fin 4, polyWeight (eq42PolysMSB i) = 28) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;>
      exact poly_natDegree_eq_of_top_coeff
        (by rw [eq42PolysLSB]; simp [coeff_polyFromBitsLSB])
        (fun k hk ↦ by rw [eq42PolysLSB]; simp [coeff_polyFromBitsLSB, Nat.not_lt.mpr hk])
  · intro i
    fin_cases i <;>
      exact poly_natDegree_eq_of_top_coeff
        (by rw [eq42PolysMSB]; simp [coeff_polyFromBitsMSB])
        (fun k hk ↦ by rw [eq42PolysMSB]; simp [coeff_polyFromBitsMSB, Nat.not_lt.mpr hk])
  · simp only [Fin.sum_univ_four, eq42PolysLSB, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      polyWeight_polyFromBitsLSB]
    decide
  · simp only [Fin.sum_univ_four, eq42PolysMSB, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      polyWeight_polyFromBitsMSB]
    decide

private theorem hammingNorm_impulse_convGen {n K p : ℕ} (hK : 0 < K) {gens : Fin n → (ZMod 2)[X]}
    (hdeg : ∀ i, (gens i).natDegree ≤ p) :
    hammingNorm (Pi.single (⟨0, hK⟩ : Fin K) (1 : ZMod 2) ᵥ* convGeneratorMatrix K p gens) =
      ∑ i : Fin n, polyWeight (gens i) := by
  rw [vecMul_convGeneratorMatrix hdeg, hammingNorm_interleave]
  have hv : vecToPoly (Pi.single (⟨0, hK⟩ : Fin K) (1 : ZMod 2)) = 1 := by
    ext k
    rw [coeff_vecToPoly, Polynomial.coeff_one]
    split_ifs with hk h0 h0
    · subst h0
      simp
    · have hne : (⟨k, hk⟩ : Fin K) ≠ ⟨0, hK⟩ := by
        intro heq; exact h0 (congrArg Fin.val heq)
      simp [hne]
    · exact absurd (h0 ▸ hK) hk
    · rfl
  rw [hv]
  congr 1
  ext i
  rw [one_mul]
  exact hammingNorm_polyToVec_eq_polyWeight fun k hk ↦
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg i) (by omega))

/-- **Section 9 Equation (42) Free-Distance Counterexample (`d_free ≤ 28 < 29`)**:
For every message length `K ≥ 1`, the rate-`1/4`, memory-`10` binary convolutional code defined by
octal generators `G_P(x) = [2327, 2313, 2671, 3175]` (Section 9, Equation (42), lines 768–771)
contains the nonzero single-impulse codeword `m = e_0` of exact Hamming weight `7 + 6 + 7 + 8 = 28`
under BOTH LSB-first and MSB-first octal bit-ordering conventions. Consequently, its minimum
Hamming distance satisfies `d_free ≤ 28 < 29`, refuting the stated value `d_free = 29` (and
implying guaranteed bounded-distance correction of at most `13` rather than `14` errors). -/
theorem eq42_free_distance_le_28 {K : ℕ} (hK : 0 < K) :
    let m0 : Fin K → ZMod 2 := Pi.single ⟨0, hK⟩ 1
    let cLSB := m0 ᵥ* convGeneratorMatrix K 10 eq42PolysLSB
    let cMSB := m0 ᵥ* convGeneratorMatrix K 10 eq42PolysMSB
    cLSB ≠ 0 ∧ hammingNorm cLSB = 28 ∧
      ((convGeneratorMatrix K 10 eq42PolysLSB).generatedBy :
        Set (Fin (4 * (K + 10)) → ZMod 2)).hammingMinDist ≤ 28 ∧
      ((convGeneratorMatrix K 10 eq42PolysLSB).generatedBy :
        Set (Fin (4 * (K + 10)) → ZMod 2)).hammingMinDist < 29 ∧
      cMSB ≠ 0 ∧ hammingNorm cMSB = 28 ∧
      ((convGeneratorMatrix K 10 eq42PolysMSB).generatedBy :
        Set (Fin (4 * (K + 10)) → ZMod 2)).hammingMinDist ≤ 28 ∧
      ((convGeneratorMatrix K 10 eq42PolysMSB).generatedBy :
        Set (Fin (4 * (K + 10)) → ZMod 2)).hammingMinDist < 29 := by
  intro m0 cLSB cMSB
  have hdegLSB : ∀ i, (eq42PolysLSB i).natDegree ≤ 10 :=
    fun i ↦ le_of_eq (eq42_generator_degrees_and_weights.1 i)
  have hdegMSB : ∀ i, (eq42PolysMSB i).natDegree ≤ 10 :=
    fun i ↦ le_of_eq (eq42_generator_degrees_and_weights.2.1 i)
  have hwLSB : hammingNorm cLSB = 28 := by
    rw [hammingNorm_impulse_convGen hK hdegLSB, eq42_generator_degrees_and_weights.2.2.1]
  have hwMSB : hammingNorm cMSB = 28 := by
    rw [hammingNorm_impulse_convGen hK hdegMSB, eq42_generator_degrees_and_weights.2.2.2]
  have hneLSB : cLSB ≠ 0 := by
    intro h0; rw [h0, hammingNorm_zero] at hwLSB; omega
  have hneMSB : cMSB ≠ 0 := by
    intro h0; rw [h0, hammingNorm_zero] at hwMSB; omega
  have hleLSB : ((convGeneratorMatrix K 10 eq42PolysLSB).generatedBy :
      Set (Fin (4 * (K + 10)) → ZMod 2)).hammingMinDist ≤ 28 := by
    rw [← hwLSB]
    exact Set.hammingMinDist_le_hammingNorm
      (Matrix.mem_generatedBy_iff.mpr ⟨0, Matrix.zero_vecMul _⟩)
      (Matrix.mem_generatedBy_iff.mpr ⟨m0, rfl⟩) hneLSB
  have hleMSB : ((convGeneratorMatrix K 10 eq42PolysMSB).generatedBy :
      Set (Fin (4 * (K + 10)) → ZMod 2)).hammingMinDist ≤ 28 := by
    rw [← hwMSB]
    exact Set.hammingMinDist_le_hammingNorm
      (Matrix.mem_generatedBy_iff.mpr ⟨0, Matrix.zero_vecMul _⟩)
      (Matrix.mem_generatedBy_iff.mpr ⟨m0, rfl⟩) hneMSB
  exact ⟨hneLSB, hwLSB, hleLSB, Nat.lt_succ_of_le hleLSB,
    hneMSB, hwMSB, hleMSB, Nat.lt_succ_of_le hleMSB⟩

end Eq42Counterexample

/-! ### Section 9 Window Failure Probability & 228-Window Success Probability (Lines 785–788) -/

section WindowFailureProbability

/-- Binomial tail probability `P(Bin(W, p) > t) = ∑_{k=t+1}^W C(W, k) p^k (1 - p)^{W - k}`
that strictly more than `t` bit errors occur inside a `W`-bit Viterbi decoding window
(Section 9, lines 785–788). -/
noncomputable def windowFailProb (W : ℕ) (p : ℝ) (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico (t + 1) (W + 1), (W.choose k : ℝ) * p ^ k * (1 - p) ^ (W - k)

/-- Certified bounds for the Section 9 decoding-window failure probability at `W = 44`,
`p = 0.1175`, `t = 14` (lines 785–788):
`8.99 × 10⁻⁵ < P(Bin(44, 0.1175) > 14) < 9.00 × 10⁻⁵` (exact value `≈ 8.9985 × 10⁻⁵`). -/
theorem windowFailProb_section9_bounds :
    (899 / 10000000 : ℝ) < windowFailProb 44 (1175 / 10000) 14 ∧
      windowFailProb 44 (1175 / 10000) 14 < (900 / 10000000 : ℝ) := by
  let f : ℕ → ℝ := fun k ↦
    ((44 : ℕ).choose k : ℝ) * (1175 / 10000 : ℝ) ^ k * (1 - 1175 / 10000 : ℝ) ^ (44 - k)
  have hfNonneg : ∀ k, 0 ≤ f k := fun k ↦ by
    dsimp only [f]
    positivity
  have hsplit : windowFailProb 44 (1175 / 10000) 14 =
      (∑ k ∈ Finset.Ico 15 22, f k) + ∑ k ∈ Finset.Ico 22 45, f k := by
    unfold windowFailProb
    exact (Finset.sum_Ico_consecutive f (by omega : 15 ≤ 22) (by omega : 22 ≤ 45)).symm
  have hhead : ∑ k ∈ Finset.Ico 15 22, f k =
      f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 := by
    have hset : Finset.Ico 15 22 = {15, 16, 17, 18, 19, 20, 21} := by decide
    rw [hset]
    simp [add_assoc]
  have hc15 : (44 : ℕ).choose 15 = 229911617056 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    norm_num [Nat.descFactorial, Nat.factorial]
  have hc16 : (44 : ℕ).choose 16 = 416714805914 := by
    have h := Nat.choose_succ_right_eq 44 15
    rw [hc15] at h; norm_num at h; omega
  have hc17 : (44 : ℕ).choose 17 = 686353797976 := by
    have h := Nat.choose_succ_right_eq 44 16
    rw [hc16] at h; norm_num at h; omega
  have hc18 : (44 : ℕ).choose 18 = 1029530696964 := by
    have h := Nat.choose_succ_right_eq 44 17
    rw [hc17] at h; norm_num at h; omega
  have hc19 : (44 : ℕ).choose 19 = 1408831480056 := by
    have h := Nat.choose_succ_right_eq 44 18
    rw [hc18] at h; norm_num at h; omega
  have hc20 : (44 : ℕ).choose 20 = 1761039350070 := by
    have h := Nat.choose_succ_right_eq 44 19
    rw [hc19] at h; norm_num at h; omega
  have hc21 : (44 : ℕ).choose 21 = 2012616400080 := by
    have h := Nat.choose_succ_right_eq 44 20
    rw [hc20] at h; norm_num at h; omega
  have hc22 : (44 : ℕ).choose 22 = 2104098963720 := by
    have h := Nat.choose_succ_right_eq 44 21
    rw [hc21] at h; norm_num at h; omega
  have ht15 : (688423 / 10000000000 : ℝ) < f 15 ∧ f 15 < (688424 / 10000000000 : ℝ) := by
    dsimp only [f]; rw [hc15]; push_cast; constructor <;> norm_num
  have ht16 : (166133 / 10000000000 : ℝ) < f 16 ∧ f 16 < (166134 / 10000000000 : ℝ) := by
    dsimp only [f]; rw [hc16]; push_cast; constructor <;> norm_num
  have ht17 : (36432 / 10000000000 : ℝ) < f 17 ∧ f 17 < (36433 / 10000000000 : ℝ) := by
    dsimp only [f]; rw [hc17]; push_cast; constructor <;> norm_num
  have ht18 : (7276 / 10000000000 : ℝ) < f 18 ∧ f 18 < (7277 / 10000000000 : ℝ) := by
    dsimp only [f]; rw [hc18]; push_cast; constructor <;> norm_num
  have ht19 : (1325 / 10000000000 : ℝ) < f 19 ∧ f 19 < (1326 / 10000000000 : ℝ) := by
    dsimp only [f]; rw [hc19]; push_cast; constructor <;> norm_num
  have ht20 : (220 / 10000000000 : ℝ) < f 20 ∧ f 20 < (221 / 10000000000 : ℝ) := by
    dsimp only [f]; rw [hc20]; push_cast; constructor <;> norm_num
  have ht21 : (33 / 10000000000 : ℝ) < f 21 ∧ f 21 < (34 / 10000000000 : ℝ) := by
    dsimp only [f]; rw [hc21]; push_cast; constructor <;> norm_num
  have ht22 : f 22 < (5 / 10000000000 : ℝ) := by
    dsimp only [f]; rw [hc22]; push_cast; norm_num
  have hstep : ∀ k, 22 ≤ k → k < 44 → f (k + 1) ≤ f k := by
    intro k hk1 hk2
    dsimp only [f]
    have hrec : ((44 : ℕ).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        ((44 : ℕ).choose k : ℝ) * ((44 - k : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq 44 k
    have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hch : ((44 : ℕ).choose (k + 1) : ℝ) =
        ((44 : ℕ).choose k : ℝ) * ((44 - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      rw [eq_div_iff (ne_of_gt hkpos)]
      exact hrec
    have hpow1 : (1175 / 10000 : ℝ) ^ (k + 1) = (1175 / 10000 : ℝ) ^ k * (1175 / 10000) :=
      pow_succ _ k
    have hsub : 44 - k = (44 - (k + 1)) + 1 := by omega
    have hpow2 : (1 - 1175 / 10000 : ℝ) ^ (44 - k) =
        (1 - 1175 / 10000 : ℝ) ^ (44 - (k + 1)) * (1 - 1175 / 10000) := by
      rw [hsub, pow_succ]
    rw [hch, hpow1, hpow2]
    have hratio : ((44 - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) * (1175 / 10000 : ℝ) ≤
        1 - 1175 / 10000 := by
      have hnum : ((44 - k : ℕ) : ℝ) ≤ 22 := by
        exact_mod_cast (by omega : 44 - k ≤ 22)
      have hden : (23 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 23 ≤ k + 1)
      have hdiv : ((44 - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 22 / 23 := by
        rw [div_le_div_iff₀ hkpos (by norm_num : (0 : ℝ) < 23)]
        nlinarith
      linarith
    have hfac : 0 ≤ ((44 : ℕ).choose k : ℝ) * (1175 / 10000 : ℝ) ^ k *
        (1 - 1175 / 10000 : ℝ) ^ (44 - (k + 1)) := by positivity
    calc
      ((44 : ℕ).choose k : ℝ) * ((44 - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) *
          ((1175 / 10000 : ℝ) ^ k * (1175 / 10000)) *
          (1 - 1175 / 10000 : ℝ) ^ (44 - (k + 1))
          = (((44 : ℕ).choose k : ℝ) * (1175 / 10000 : ℝ) ^ k *
              (1 - 1175 / 10000 : ℝ) ^ (44 - (k + 1))) *
            (((44 - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) * (1175 / 10000 : ℝ)) := by ring
      _ ≤ (((44 : ℕ).choose k : ℝ) * (1175 / 10000 : ℝ) ^ k *
              (1 - 1175 / 10000 : ℝ) ^ (44 - (k + 1))) *
            (1 - 1175 / 10000 : ℝ) := mul_le_mul_of_nonneg_left hratio hfac
      _ = ((44 : ℕ).choose k : ℝ) * (1175 / 10000 : ℝ) ^ k *
            ((1 - 1175 / 10000 : ℝ) ^ (44 - (k + 1)) * (1 - 1175 / 10000 : ℝ)) := by ring
  have hle22 : ∀ k ∈ Finset.Ico 22 45, f k ≤ f 22 := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk.1
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 : f (22 + d + 1) ≤ f (22 + d) := hstep (22 + d) (by omega) (by omega)
      exact le_trans h1 (ih (by omega))
  have htail : ∑ k ∈ Finset.Ico 22 45, f k ≤ 23 * f 22 := by
    calc
      ∑ k ∈ Finset.Ico 22 45, f k ≤ ∑ _k ∈ Finset.Ico 22 45, f 22 :=
        Finset.sum_le_sum hle22
      _ = 23 * f 22 := by simp
  constructor
  · rw [hsplit, hhead]
    have htailNonneg : 0 ≤ ∑ k ∈ Finset.Ico 22 45, f k :=
      Finset.sum_nonneg fun k _ ↦ hfNonneg k
    linarith [ht15.1, ht16.1, ht17.1, ht18.1, ht19.1, ht20.1, ht21.1]
  · rw [hsplit, hhead]
    linarith [ht15.2, ht16.2, ht17.2, ht18.2, ht19.2, ht20.2, ht21.2, ht22, htail]

/-- Certified bounds for the 228-window (~10,000-bit ciphertext) decoding success probability
`(1 - P(Bin(44, 0.1175) > 14))^228 ≈ 0.98` (Section 9, line 787). -/
theorem windowSuccessProb_228_bounds :
    (979 / 1000 : ℝ) < (1 - windowFailProb 44 (1175 / 10000) 14) ^ 228 ∧
      (1 - windowFailProb 44 (1175 / 10000) 14) ^ 228 < (980 / 1000 : ℝ) := by
  have hb := windowFailProb_section9_bounds
  have h1 : (1 - 900 / 10000000 : ℝ) < 1 - windowFailProb 44 (1175 / 10000) 14 := by linarith
  have h2 : 1 - windowFailProb 44 (1175 / 10000) 14 < (1 - 899 / 10000000 : ℝ) := by linarith
  have hpow : ∀ x : ℝ, x ^ 228 = (x ^ 12) ^ 19 := fun x ↦ by
    rw [show (228 : ℕ) = 12 * 19 by rfl, pow_mul]
  have hlo12 : (99892 / 100000 : ℝ) < (1 - 900 / 10000000 : ℝ) ^ 12 := by norm_num
  have hhi12 : (1 - 899 / 10000000 : ℝ) ^ 12 < (99893 / 100000 : ℝ) := by norm_num
  have hlo19 : (979 / 1000 : ℝ) < (99892 / 100000 : ℝ) ^ 19 := by norm_num
  have hhi19 : (99893 / 100000 : ℝ) ^ 19 < (980 / 1000 : ℝ) := by norm_num
  rw [hpow]
  constructor
  · have ha : (1 - 900 / 10000000 : ℝ) ^ 12 < (1 - windowFailProb 44 (1175 / 10000) 14) ^ 12 :=
      pow_lt_pow_left₀ h1 (by norm_num) (by decide : 12 ≠ 0)
    have hb' : (99892 / 100000 : ℝ) < (1 - windowFailProb 44 (1175 / 10000) 14) ^ 12 :=
      lt_trans hlo12 ha
    exact lt_trans hlo19 (pow_lt_pow_left₀ hb' (by norm_num) (by decide : 19 ≠ 0))
  · have ha : (1 - windowFailProb 44 (1175 / 10000) 14) ^ 12 < (1 - 899 / 10000000 : ℝ) ^ 12 :=
      pow_lt_pow_left₀ h2 (by linarith) (by decide : 12 ≠ 0)
    have hb' : (1 - windowFailProb 44 (1175 / 10000) 14) ^ 12 < (99893 / 100000 : ℝ) :=
      lt_trans ha hhi12
    exact lt_trans (pow_lt_pow_left₀ hb' (by positivity) (by decide : 19 ≠ 0)) hhi19

end WindowFailureProbability

end Papers.arxiv_2512_02822
