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
public import Papers.arxiv_2512_02822.EncryptionDecryption
public import Papers.arxiv_2512_02822.TrellisViterbi
public import PaperLib.InformationTheory.Coding.SpherePacking
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Section 8 Worked Example and Unconditional Non-Vacuity Witness

This module formalizes:

1. **Section 8 end-to-end worked example (`K = 6, n = 2, p = 2, q = 7, l = 2, N = 30`)**:
   explicit construction of `exKey : MCCKey 2 6 2 7 2` matching every matrix and vector in
   Section 8 of Meir Ariel, *"Decryption Through Polynomial Ambiguity: Noise-Enhanced High-Memory
   Convolutional Codes for Post-Quantum Cryptography"* (`arXiv:2512.02822`):
   - Base generator matrix `G_P`, codeword `d = m G_P`, high-memory polynomials
     `G_{PQ}(x) = [1 + x^2 + x^7 + x^9, x^7 + x^8 + x^9]`, and row run-length increase from `6`
     to `20`;
   - Linear span `LS(ℒ)` of the two alternating length-30 masks (weight `15` each), nonsingular
     scrambling matrix `S` with explicit inverse `S⁻¹`, coordinate permutation `π` and `π⁻¹`,
     and full-rank public generator matrix `G = S(G_{PQ} + G̃)R` matching lines 541–546;
   - Exact base code minimum distance `d_free = 5`, encryption of `m = [1, 1, 1, 0, 0, 1]` with
     the weight-3 error at positions `{4, 17, 19}` (0-based `{3, 16, 18}`), Step 1 unpermutation
     `c̃ = c_e Rᵀ`, Steps 2–4 all four unmasked quotients/remainders and interleaved candidates
     `d_0, d_1, d_2, d_3`, Step 5 minimum distances `(3, 3, 4, 2)` and unique Viterbi recovery of
     `m S = [1, 1, 0, 1, 1, 0]`, and Step 6 plaintext recovery `m = [1, 1, 1, 0, 0, 1]`.
2. **Unconditional non-degenerate joint-hypothesis non-vacuity witness**:
   using `exKey` with the degree-3 CRC polynomial `r(x) = 1 + x + x^3`, plaintext `m = [0, 0, 1]`
   (whose CRC encoding is `exMsg = [1, 1, 1, 0, 0, 1]`), and weight-3 error `exErr` (quotient
   error weight `2`), simultaneously satisfying every hypothesis of
   `noisy_bounded_distance_recovery` and `parallel_viterbi_recovers_plaintext`.
-/

public section

namespace Papers.arxiv_2512_02822

open Matrix Polynomial

/-! ### Private Algebraic Helpers for Explicit Euclidean Division and Finite Enumeration -/

/-- Exact uniqueness of Euclidean division over `𝔽₂[X]`: if `f = q * d + r` with
`r.degree < d.degree` and `d ≠ 0`, then `f / d = q` and `f % d = r`. -/
private theorem poly_div_mod_unique {f d q r : (ZMod 2)[X]} (hd : d ≠ 0)
    (heq : f = q * d + r) (hlt : r.degree < d.degree) :
    f / d = q ∧ f % d = r := by
  have hdiv := EuclideanDomain.div_add_mod f d
  have hlt2 : (f % d).degree < d.degree := Polynomial.degree_mod_lt f hd
  have hdiff : d * (f / d - q) = r - f % d := by
    linear_combination hdiv + heq
  have hq : f / d = q := by
    by_contra hne
    have hsub : f / d - q ≠ 0 := sub_ne_zero.mpr hne
    have hL : d.degree ≤ (d * (f / d - q)).degree := by
      rw [Polynomial.degree_mul]
      have h0 : (0 : WithBot ℕ) ≤ (f / d - q).degree := Polynomial.zero_le_degree_iff.mpr hsub
      calc
        d.degree = d.degree + 0 := (add_zero _).symm
        _ ≤ d.degree + (f / d - q).degree := add_le_add (le_refl d.degree) h0
    have hR : (r - f % d).degree < d.degree :=
      lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hlt hlt2)
    rw [hdiff] at hL
    exact not_lt_of_ge hL hR
  have hr : f % d = r := by
    rw [hq, sub_self, mul_zero] at hdiff
    exact (sub_eq_zero.mp hdiff.symm).symm
  exact ⟨hq, hr⟩

/-- Helper encoding `Fin 64` as the 64 vectors in `Fin 6 → ZMod 2` for fast kernel verification. -/
private def fin64ToVec (k : Fin 64) : Fin 6 → ZMod 2 :=
  fun i ↦ (((k.val / 2 ^ i.val) % 2 : ℕ) : ZMod 2)

private theorem fin64ToVec_surjective : Function.Surjective fin64ToVec := by
  intro u
  let n : ℕ :=
    (u 0).val + 2 * (u 1).val + 4 * (u 2).val +
      8 * (u 3).val + 16 * (u 4).val + 32 * (u 5).val
  have hlt : ∀ i : Fin 6, (u i).val < 2 := fun i ↦ ZMod.val_lt (u i)
  have h0 := hlt 0
  have h1 := hlt 1
  have h2 := hlt 2
  have h3 := hlt 3
  have h4 := hlt 4
  have h5 := hlt 5
  have hn : n < 64 := by dsimp [n]; omega
  refine ⟨⟨n, hn⟩, ?_⟩
  ext i
  rw [← ZMod.natCast_zmod_val (u i)]
  fin_cases i
  · change (((n / 1) % 2 : ℕ) : ZMod 2) = ((u 0).val : ZMod 2); congr 1; dsimp [n]; omega
  · change (((n / 2) % 2 : ℕ) : ZMod 2) = ((u 1).val : ZMod 2); congr 1; dsimp [n]; omega
  · change (((n / 4) % 2 : ℕ) : ZMod 2) = ((u 2).val : ZMod 2); congr 1; dsimp [n]; omega
  · change (((n / 8) % 2 : ℕ) : ZMod 2) = ((u 3).val : ZMod 2); congr 1; dsimp [n]; omega
  · change (((n / 16) % 2 : ℕ) : ZMod 2) = ((u 4).val : ZMod 2); congr 1; dsimp [n]; omega
  · change (((n / 32) % 2 : ℕ) : ZMod 2) = ((u 5).val : ZMod 2); congr 1; dsimp [n]; omega

private theorem poly_natDegree_le_of_coeff_eq_zero {f : (ZMod 2)[X]} {d : ℕ}
    (h : ∀ k, d < k → f.coeff k = 0) : f.natDegree ≤ d := by
  by_contra hgt
  push Not at hgt
  by_cases hf : f = 0
  · subst hf; simp at hgt
  · have hlead : f.leadingCoeff = 0 := by
      rw [Polynomial.leadingCoeff]
      exact h f.natDegree hgt
    exact hf (Polynomial.leadingCoeff_eq_zero.mp hlead)

private theorem poly_natDegree_eq_of_coeff {f : (ZMod 2)[X]} {d : ℕ}
    (hd : f.coeff d ≠ 0) (h : ∀ k, d < k → f.coeff k = 0) : f.natDegree = d := by
  apply le_antisymm (poly_natDegree_le_of_coeff_eq_zero h)
  exact Polynomial.le_natDegree_of_ne_zero hd

/-! ### Section 8 Worked Example: Key Construction (`K = 6, n = 2, p = 2, q = 7, l = 2, N = 30`) -/

section WorkedExample

/-- Base rate-`1/2`, memory-`2` convolutional generator polynomials
`G_P(x) = [1 + x^2, 1 + x + x^2]` (Section 8). -/
noncomputable def exPPolys : Fin 2 → (ZMod 2)[X] :=
  ![1 + X ^ 2, 1 + X + X ^ 2]

/-- High-memory degree-`7` multiplier polynomials `G_Q(x) = [1 + x^7, x^7]`
(Section 8, line 452). -/
noncomputable def exQPolys : Fin 2 → (ZMod 2)[X] :=
  ![1 + X ^ 7, X ^ 7]

private theorem exPPolys_coeff_0 (k : ℕ) :
    (exPPolys 0).coeff k = if k = 0 ∨ k = 2 then 1 else 0 := by
  simp only [exPPolys, Matrix.cons_val_zero, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_X_pow]
  by_cases h0 : k = 0
  · subst h0; simp
  · by_cases h2 : k = 2
    · subst h2; simp
    · simp [h0, h2]

private theorem exPPolys_coeff_1 (k : ℕ) :
    (exPPolys 1).coeff k = if k = 0 ∨ k = 1 ∨ k = 2 then 1 else 0 := by
  simp only [exPPolys, Matrix.cons_val_one, Matrix.cons_val_zero, Polynomial.coeff_add,
    Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  by_cases h0 : k = 0
  · subst h0; simp
  · by_cases h1 : k = 1
    · subst h1; simp
    · by_cases h2 : k = 2
      · subst h2; simp
      · simp [h0, h1, Ne.symm h1, h2]

private theorem exQPolys_coeff_0 (k : ℕ) :
    (exQPolys 0).coeff k = if k = 0 ∨ k = 7 then 1 else 0 := by
  simp only [exQPolys, Matrix.cons_val_zero, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_X_pow]
  by_cases h0 : k = 0
  · subst h0; simp
  · by_cases h7 : k = 7
    · subst h7; simp
    · simp [h0, h7]

private theorem exQPolys_coeff_1 (k : ℕ) :
    (exQPolys 1).coeff k = if k = 7 then 1 else 0 := by
  simp [exQPolys, Polynomial.coeff_X_pow]

/-- First alternating length-30 masking basis vector `(1, 0, 1, 0, ..., 1, 0)` (line 481). -/
def exAlt0 : Fin (2 * (6 + (2 + 7))) → ZMod 2 :=
  fun c ↦ if c.val % 2 = 0 then 1 else 0

/-- Second alternating length-30 masking basis vector `(0, 1, 0, 1, ..., 0, 1)` (line 481). -/
def exAlt1 : Fin (2 * (6 + (2 + 7))) → ZMod 2 :=
  fun c ↦ if c.val % 2 = 1 then 1 else 0

/-- All-ones length-30 vector `1 = exAlt0 + exAlt1 ∈ LS(ℒ)` (line 485). -/
def exAllOnes : Fin (2 * (6 + (2 + 7))) → ZMod 2 :=
  fun _ ↦ 1

/-- Masking basis `ℒ = {exAlt0, exAlt1}` (Section 8, line 481). -/
def exMaskBasis : Fin 2 → Fin (2 * (6 + (2 + 7))) → ZMod 2 :=
  ![exAlt0, exAlt1]

/-- Mask row selection coefficients producing `G̃` (Section 8, lines 489–496). -/
def exMaskRows : Fin 6 → Fin 2 → ZMod 2 :=
  ![![1, 0], ![0, 1], ![1, 0], ![0, 1], ![0, 1], ![1, 0]]

/-- Explicit computable masking matrix `G̃` (Section 8, lines 489–496). -/
def exMaskMat : Matrix (Fin 6) (Fin (2 * (6 + (2 + 7)))) (ZMod 2) :=
  Matrix.of fun r c ↦ ∑ j : Fin 2, exMaskRows r j * exMaskBasis j c

/-- Nonsingular `6 × 6` scrambling matrix `S` (Section 8, lines 511–518). -/
def exScramble : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  !![1, 0, 0, 1, 0, 0;
     0, 1, 0, 0, 0, 1;
     0, 0, 1, 0, 0, 0;
     0, 0, 1, 1, 1, 0;
     0, 0, 0, 0, 1, 0;
     0, 0, 1, 0, 1, 1]

/-- Explicit inverse `S⁻¹` of `exScramble` (Section 8, lines 680–687). -/
def exScrambleInv : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  !![1, 0, 1, 1, 1, 0;
     0, 1, 1, 0, 1, 1;
     0, 0, 1, 0, 0, 0;
     0, 0, 1, 1, 1, 0;
     0, 0, 0, 0, 1, 0;
     0, 0, 1, 0, 1, 1]

/-- Exact matrix product verification `S * S⁻¹ = I` and `S⁻¹ * S = I` (Section 8, line 680). -/
theorem exScramble_mul_inv :
    exScramble * exScrambleInv = 1 ∧ exScrambleInv * exScramble = 1 := by
  constructor <;> decide

/-- Forward table `i ↦ π(i)` (`0`-based) corresponding to `π⁻¹` in Section 8, line 580. -/
private def exPermFwdTable : Fin 30 → Fin 30 :=
  ![7, 17, 12, 23, 10, 21, 18, 5, 2, 8,
    13, 19, 27, 0, 16, 25, 22, 3, 29, 20,
    6, 28, 14, 26, 1, 11, 24, 15, 9, 4]

/-- Inverse table `c ↦ π⁻¹(c)` (`0`-based) corresponding to `π` in Section 8, line 534. -/
private def exPermInvTable : Fin 30 → Fin 30 :=
  ![13, 24, 8, 17, 29, 7, 20, 0, 9, 28,
    4, 25, 2, 10, 22, 27, 14, 1, 6, 11,
    19, 5, 16, 3, 26, 15, 23, 12, 21, 18]

/-- Exact length-30 coordinate permutation `π ∈ S_{30}` (Section 8, lines 534 and 580). -/
def exPerm : Equiv.Perm (Fin (2 * (6 + (2 + 7)))) where
  toFun := exPermFwdTable
  invFun := exPermInvTable
  left_inv := by decide
  right_inv := by decide

/-- Complete Section 8 `MCCKey` instance (`n = 2, K = 6, p = 2, q = 7, l = 2`). -/
noncomputable def exKey : MCCKey 2 6 2 7 2 where
  pPolys := exPPolys
  hpDeg := by
    intro i
    fin_cases i
    · exact poly_natDegree_le_of_coeff_eq_zero fun k hk ↦ by
        change (exPPolys 0).coeff k = 0
        rw [exPPolys_coeff_0]
        have hne : ¬ (k = 0 ∨ k = 2) := by omega
        simp [hne]
    · exact poly_natDegree_le_of_coeff_eq_zero fun k hk ↦ by
        change (exPPolys 1).coeff k = 0
        rw [exPPolys_coeff_1]
        have hne : ¬ (k = 0 ∨ k = 1 ∨ k = 2) := by omega
        simp [hne]
  qPolys := exQPolys
  hqDeg := by
    intro i
    fin_cases i
    · exact poly_natDegree_le_of_coeff_eq_zero fun k hk ↦ by
        change (exQPolys 0).coeff k = 0
        rw [exQPolys_coeff_0]
        have hne : ¬ (k = 0 ∨ k = 7) := by omega
        simp [hne]
    · exact poly_natDegree_le_of_coeff_eq_zero fun k hk ↦ by
        change (exQPolys 1).coeff k = 0
        rw [exQPolys_coeff_1]
        have hne : k ≠ 7 := by omega
        simp [hne]
  hqNeZero := by
    intro i
    fin_cases i
    · intro h0
      have hc := congrArg (fun f : (ZMod 2)[X] ↦ f.coeff 7) h0
      change (exQPolys 0).coeff 7 = (0 : (ZMod 2)[X]).coeff 7 at hc
      simp [exQPolys_coeff_0] at hc
    · intro h0
      have hc := congrArg (fun f : (ZMod 2)[X] ↦ f.coeff 7) h0
      change (exQPolys 1).coeff 7 = (0 : (ZMod 2)[X]).coeff 7 at hc
      simp [exQPolys_coeff_1] at hc
  maskBasis := exMaskBasis
  maskRows := exMaskRows
  scramble := exScramble
  hScramble := ⟨⟨exScramble, exScrambleInv, exScramble_mul_inv.1, exScramble_mul_inv.2⟩, rfl⟩
  perm := exPerm

/-- Message vector `m = [1, 1, 1, 0, 0, 1]` from Section 8 (line 429). -/
def exMsg : Fin 6 → ZMod 2 :=
  ![1, 1, 1, 0, 0, 1]

/-- Weight-3 channel error vector `e` with errors at 1-based positions `4, 17, 19`
(0-based indices `3, 16, 18`; Section 8, lines 559–564). -/
def exErr : Fin (2 * (6 + (2 + 7))) → ZMod 2 :=
  fun c ↦ if c.val = 3 ∨ c.val = 16 ∨ c.val = 18 then 1 else 0

/-- Computable form of the Section 8 base generator matrix `G_P` (lines 435–442). -/
def exBaseGenMat : Matrix (Fin 6) (Fin (2 * (6 + 2))) (ZMod 2) :=
  Matrix.of fun r c ↦
    let t := c.val / 2
    let j := c.val % 2
    if r.val ≤ t ∧ t - r.val ≤ 2 then
      if j = 0 then
        if t - r.val = 0 ∨ t - r.val = 2 then 1 else 0
      else
        if t - r.val = 0 ∨ t - r.val = 1 ∨ t - r.val = 2 then 1 else 0
    else 0

/-- Computable form of the Section 8 high-memory generator matrix `G_{PQ}` (lines 470–477). -/
def exHighMemGenMat : Matrix (Fin 6) (Fin (2 * (6 + (2 + 7)))) (ZMod 2) :=
  Matrix.of fun r c ↦
    let t := c.val / 2
    let j := c.val % 2
    if r.val ≤ t ∧ t - r.val ≤ 9 then
      let d := t - r.val
      if j = 0 then
        if d = 0 ∨ d = 2 ∨ d = 7 ∨ d = 9 then 1 else 0
      else
        if d = 7 ∨ d = 8 ∨ d = 9 then 1 else 0
    else 0

/-- Bitmask encoding of the 6 rows of the Section 8 public generator matrix `G`
(lines 540–547, bit `c` equals entry `G_{r, c}`). -/
def exPublicGenRowBits : Fin 6 → ℕ :=
  ![166384437, 799688101, 492122818, 72471172, 465191229, 799780651]

/-- Exact `6 × 30` public generator matrix `G` displayed in Section 8, lines 540–547. -/
def exPublicGenMat : Matrix (Fin 6) (Fin (2 * (6 + (2 + 7)))) (ZMod 2) :=
  Matrix.of fun r c ↦ if (exPublicGenRowBits r).testBit c.val then 1 else 0

/-- Bit-for-bit verification of every row of `exPublicGenMat` against Section 8, lines 541–546. -/
theorem exPublicGenMat_rows_eq_paper :
    exPublicGenMat.row 0 =
        ![1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1,
          0, 1, 1, 1, 1, 0, 0, 1, 0, 0] ∧
      exPublicGenMat.row 1 =
        ![1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1,
          0, 1, 0, 1, 1, 1, 1, 1, 0, 1] ∧
      exPublicGenMat.row 2 =
        ![0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0,
          1, 0, 1, 0, 1, 0, 1, 1, 1, 0] ∧
      exPublicGenMat.row 3 =
        ![0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0,
          1, 0, 1, 0, 0, 0, 1, 0, 0, 0] ∧
      exPublicGenMat.row 4 =
        ![1, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1,
          1, 1, 0, 1, 1, 1, 0, 1, 1, 0] ∧
      exPublicGenMat.row 5 =
        ![1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1,
          0, 1, 0, 1, 1, 1, 1, 1, 0, 1] := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- The high-memory product polynomials of `exKey` match Equation (8) and Section 8, line 458:
`G_{PQ}(x) = [1 + x^2 + x^7 + x^9, x^7 + x^8 + x^9]`. -/
theorem exKey_highMemPolys_eq :
    exKey.highMemPolys 0 = 1 + X ^ 2 + X ^ 7 + X ^ 9 ∧
      exKey.highMemPolys 1 = X ^ 7 + X ^ 8 + X ^ 9 := by
  constructor
  · rw [exKey.highMemPolys_apply]
    change (1 + X ^ 2 : (ZMod 2)[X]) * (1 + X ^ 7) = 1 + X ^ 2 + X ^ 7 + X ^ 9
    ring
  · rw [exKey.highMemPolys_apply]
    change (1 + X + X ^ 2 : (ZMod 2)[X]) * X ^ 7 = X ^ 7 + X ^ 8 + X ^ 9
    ring

private theorem exHighMemPolys_coeff_0 (k : ℕ) :
    (exKey.highMemPolys 0).coeff k =
      if k = 0 ∨ k = 2 ∨ k = 7 ∨ k = 9 then 1 else 0 := by
  rw [exKey_highMemPolys_eq.1]
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow]
  by_cases h0 : k = 0
  · subst h0; simp
  · by_cases h2 : k = 2
    · subst h2; simp
    · by_cases h7 : k = 7
      · subst h7; simp
      · by_cases h9 : k = 9
        · subst h9; simp
        · simp [h0, h2, h7, h9]

private theorem exHighMemPolys_coeff_1 (k : ℕ) :
    (exKey.highMemPolys 1).coeff k =
      if k = 7 ∨ k = 8 ∨ k = 9 then 1 else 0 := by
  rw [exKey_highMemPolys_eq.2]
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow]
  by_cases h7 : k = 7
  · subst h7; simp
  · by_cases h8 : k = 8
    · subst h8; simp
    · by_cases h9 : k = 9
      · subst h9; simp
      · simp [h7, h8, h9]

/-- Exact match between `exKey.baseGenMatrix` and the computable matrix `exBaseGenMat`
(Section 8, lines 435–442). -/
theorem exKey_baseGenMatrix_eq : exKey.baseGenMatrix = exBaseGenMat := by
  ext r c
  rw [MCCKey.baseGenMatrix_eq]
  have hc : c = ⟨(c.val / 2) * 2 + c.val % 2, by omega⟩ := by ext; dsimp; omega
  conv_lhs => rw [hc]
  rw [convGeneratorMatrix_apply_block (t := ⟨c.val / 2, by omega⟩)
    (i := ⟨c.val % 2, Nat.mod_lt _ (by decide)⟩)]
  simp only [exBaseGenMat, Matrix.of_apply]
  refine if_congr Iff.rfl ?_ rfl
  have hmod : c.val % 2 = 0 ∨ c.val % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · have hfin : (⟨c.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 0 := by ext; exact h0
    change (exPPolys ⟨c.val % 2, Nat.mod_lt _ (by decide)⟩).coeff (c.val / 2 - r.val) = _
    rw [hfin, exPPolys_coeff_0]
    simp [h0]
  · have hfin : (⟨c.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 1 := by ext; exact h1
    change (exPPolys ⟨c.val % 2, Nat.mod_lt _ (by decide)⟩).coeff (c.val / 2 - r.val) = _
    rw [hfin, exPPolys_coeff_1]
    have hne0 : c.val % 2 ≠ 0 := by omega
    simp [hne0]

/-- Exact match between `exKey.highMemGenMatrix` and the computable matrix `exHighMemGenMat`
(Section 8, lines 470–477). -/
theorem exKey_highMemGenMatrix_eq : exKey.highMemGenMatrix = exHighMemGenMat := by
  ext r c
  rw [MCCKey.highMemGenMatrix_eq]
  have hc : c = ⟨(c.val / 2) * 2 + c.val % 2, by omega⟩ := by ext; dsimp; omega
  conv_lhs => rw [hc]
  rw [convGeneratorMatrix_apply_block (t := ⟨c.val / 2, by omega⟩)
    (i := ⟨c.val % 2, Nat.mod_lt _ (by decide)⟩)]
  simp only [exHighMemGenMat, Matrix.of_apply]
  refine if_congr Iff.rfl ?_ rfl
  have hmod : c.val % 2 = 0 ∨ c.val % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · have hfin : (⟨c.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 0 := by ext; exact h0
    rw [hfin, exHighMemPolys_coeff_0]
    simp [h0]
  · have hfin : (⟨c.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 1 := by ext; exact h1
    rw [hfin, exHighMemPolys_coeff_1]
    have hne0 : c.val % 2 ≠ 0 := by omega
    simp [hne0]

private theorem exKey_maskMatrix_eq : exKey.maskMatrix = exMaskMat := by
  ext r c
  rw [exKey.maskMatrix_apply]
  rfl

/-- Section 8 base codeword verification `d = m G_P = [1,1,1,0,0,1,1,0,1,1,1,1,0,1,1,1]`
(Section 8, line 447). -/
theorem exKey_base_codeword :
    exMsg ᵥ* exKey.baseGenMatrix = ![1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1] := by
  rw [exKey_baseGenMatrix_eq]
  decide

/-- Row run-length increase from `6` in `G_P` to `20` in `G_{PQ}` (Section 8, line 479). -/
theorem exKey_rowRunLength_increase :
    rowRunLength (exKey.baseGenMatrix.row 0) = 6 ∧
      rowRunLength (exKey.highMemGenMatrix.row 0) = 20 := by
  rw [exKey_baseGenMatrix_eq, exKey_highMemGenMatrix_eq]
  constructor
  · exact rowRunLength_eq_of_bounds (lo := 0) (hi := 5) (by decide) (by decide) (by decide)
  · exact rowRunLength_eq_of_bounds (lo := 0) (hi := 19) (by decide) (by decide) (by decide)

/-- Exact description of `LS(ℒ) = {0, exAlt0, exAlt1, exAllOnes}` and statistical balance
`wt(exAlt0) = wt(exAlt1) = 15 = N / 2` (Section 8, lines 485–487). -/
theorem exKey_maskSpan_description :
    LinearIndependent (ZMod 2) exKey.maskBasis ∧
      Nat.card exKey.maskSpan = 4 ∧
      hammingNorm exAlt0 = 15 ∧
      hammingNorm exAlt1 = 15 ∧
      exAlt0 + exAlt1 = exAllOnes ∧
      ∀ v : Fin (2 * (6 + (2 + 7))) → ZMod 2,
        v ∈ exKey.maskSpan ↔ v = 0 ∨ v = exAlt0 ∨ v = exAlt1 ∨ v = exAllOnes := by
  have hsum : exAlt0 + exAlt1 = exAllOnes := by decide
  have hli : LinearIndependent (ZMod 2) exKey.maskBasis := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1
    change g 0 * exAlt0 0 + g 1 * exAlt1 0 = 0 at h0
    change g 0 * exAlt0 1 + g 1 * exAlt1 1 = 0 at h1
    have ha0 : exAlt0 0 = 1 ∧ exAlt1 0 = 0 := by decide
    have ha1 : exAlt0 1 = 0 ∧ exAlt1 1 = 1 := by decide
    rw [ha0.1, ha0.2, mul_one, mul_zero, add_zero] at h0
    rw [ha1.1, ha1.2, mul_zero, mul_one, zero_add] at h1
    intro i
    fin_cases i
    · exact h0
    · exact h1
  have hcard : Nat.card exKey.maskSpan = 4 := by
    simpa using exKey.natCard_maskSpan_eq hli
  have hw0 : hammingNorm exAlt0 = 15 := by decide
  have hw1 : hammingNorm exAlt1 = 15 := by decide
  refine ⟨hli, hcard, hw0, hw1, hsum, ?_⟩
  intro v
  rw [exKey.mem_maskSpan_iff]
  constructor
  · rintro ⟨c, rfl⟩
    rw [Fin.sum_univ_two]
    have hmb : exKey.maskBasis 0 = exAlt0 ∧ exKey.maskBasis 1 = exAlt1 := ⟨rfl, rfl⟩
    rw [hmb.1, hmb.2]
    have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases h01 (c 0) with hc0 | hc0 <;> rcases h01 (c 1) with hc1 | hc1
    · left; simp [hc0, hc1]
    · right; right; left; simp [hc0, hc1]
    · right; left; simp [hc0, hc1]
    · right; right; right; simp [hc0, hc1, hsum]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨![0, 0], by simp [Fin.sum_univ_two]⟩
    · exact ⟨![1, 0], by simp [Fin.sum_univ_two, exKey, exMaskBasis]⟩
    · exact ⟨![0, 1], by simp [Fin.sum_univ_two, exKey, exMaskBasis]⟩
    · exact ⟨![1, 1], by simp [Fin.sum_univ_two, exKey, exMaskBasis, hsum]⟩

/-- Exact bit-for-bit verification of the Section 8 public generator matrix
`G = S (G_{PQ} + G̃) R` against all 180 entries in Section 8, lines 540–547. -/
theorem exKey_publicGenMatrix_eq : exKey.publicGenMatrix = exPublicGenMat := by
  rw [MCCKey.publicGenMatrix_eq_mul, exKey_highMemGenMatrix_eq, exKey_maskMatrix_eq]
  have hmul : ∀ (A : Matrix (Fin 6) (Fin (2 * (6 + (2 + 7)))) (ZMod 2)) (r : Fin 6)
      (c : Fin (2 * (6 + (2 + 7)))),
      (A * exKey.permMatrix) r c = A r (exPerm.symm c) := by
    intro A r c
    rw [Matrix.mul_apply, exKey.permMatrix_eq]
    have hentry : ∀ k : Fin (2 * (6 + (2 + 7))),
        (exKey.perm.permMatrix (ZMod 2)) k c = if exPerm k = c then 1 else 0 := by
      intro k
      change (exPerm.permMatrix (ZMod 2)) k c = _
      simp [Equiv.Perm.permMatrix]
    simp_rw [hentry]
    rw [Finset.sum_eq_single (exPerm.symm c)]
    · simp
    · intro k _ hk
      have hne : exPerm k ≠ c := by
        intro heq
        exact hk (exPerm.injective (by simpa using heq))
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hmat :
      (Matrix.of fun (r : Fin 6) (c : Fin (2 * (6 + (2 + 7)))) ↦
        ∑ k : Fin 6, exScramble r k *
          (exHighMemGenMat k (exPermInvTable c) + exMaskMat k (exPermInvTable c))) =
      exPublicGenMat := by
    decide
  ext r c
  rw [hmul]
  have h1 := congrFun (congrFun hmat r) c
  simpa [Matrix.mul_apply, Matrix.add_apply, exKey, exPerm] using h1

/-- `exKey.publicGenMatrix` has full rank `6` (Section 8, line 549), witnessed by the invertible
`6 × 6` submatrix formed by columns `{0, 1, 2, 3, 4, 6}`. -/
theorem exKey_publicGenMatrix_rank : exKey.publicGenMatrix.rank = 6 := by
  rw [exKey_publicGenMatrix_eq]
  let cols : Fin 6 → Fin (2 * (6 + (2 + 7))) := ![0, 1, 2, 3, 4, 6]
  let subM : Matrix (Fin 6) (Fin 6) (ZMod 2) := Matrix.of fun r j ↦ exPublicGenMat r (cols j)
  let subMInv : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
    !![0, 1, 0, 1, 0, 0;
       1, 1, 0, 1, 1, 1;
       0, 0, 0, 1, 0, 0;
       1, 0, 0, 0, 1, 0;
       1, 1, 0, 0, 0, 0;
       1, 1, 1, 1, 1, 1]
  have hinv : subM * subMInv = 1 := by decide
  have hinj : Function.Injective exPublicGenMat.vecMul := by
    intro u v huv
    have hsub : (u - v) ᵥ* subM = 0 := by
      ext j
      have hc : (u ᵥ* exPublicGenMat) (cols j) = (v ᵥ* exPublicGenMat) (cols j) :=
        congrFun huv (cols j)
      have hd : ((u - v) ᵥ* exPublicGenMat) (cols j) = 0 := by
        rw [Matrix.sub_vecMul, Pi.sub_apply, hc, sub_self]
      simpa [Matrix.vecMul, dotProduct, subM] using hd
    have hmul : (u - v) ᵥ* subM ᵥ* subMInv = 0 := by rw [hsub, Matrix.zero_vecMul]
    rw [Matrix.vecMul_vecMul, hinv, Matrix.vecMul_one] at hmul
    exact sub_eq_zero.mp hmul
  simpa using (Matrix.rank_eq_card_iff_vecMul_injective exPublicGenMat).mpr hinj

/-- Exact encryption, error weight, and Step 1 unpermutation matching Section 8, lines 552–589. -/
theorem exKey_encrypt_and_unpermute :
    hammingNorm exErr = 3 ∧
      encryptCodeword exKey exMsg =
        ![1, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1,
          1, 1, 0, 1, 0, 0, 1, 0, 1, 0] ∧
      unpermute exKey (encryptWithError exKey exMsg exErr) =
        ![0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1,
          1, 1, 0, 1, 0, 1, 0, 0, 1, 1] ∧
      trueMask exKey exMsg = exAllOnes := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · rw [encryptCodeword_eq_vecMul, exKey_publicGenMatrix_eq]
    decide
  · rw [unpermute_eq_vecMul, encryptWithError_eq, encryptCodeword_eq_vecMul,
      exKey_publicGenMatrix_eq, exKey.vecMul_permMatrix_transpose]
    decide
  · rw [trueMask_eq_vecMul, exKey_maskMatrix_eq]
    decide

/-- First interleaved quotient candidate `d_0` (mask `0`) of Section 8, Step 4 (line 648). -/
def exCandD0 : Fin (2 * (6 + 2)) → ZMod 2 :=
  ![0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1]

/-- Second interleaved quotient candidate `d_1` (mask `exAlt1`) of Section 8, Step 4 (line 651). -/
def exCandD1 : Fin (2 * (6 + 2)) → ZMod 2 :=
  ![0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0]

/-- Third interleaved quotient candidate `d_2` (mask `exAlt0`) of Section 8, Step 4 (line 655). -/
def exCandD2 : Fin (2 * (6 + 2)) → ZMod 2 :=
  ![0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1]

/-- Fourth interleaved quotient candidate `d_3` (true mask `exAllOnes`) of Section 8, Step 4
(line 658 and Figure 3). -/
def exCandD3 : Fin (2 * (6 + 2)) → ZMod 2 :=
  ![0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0]

private theorem vecToPoly_eq_of_coeff {L : ℕ} (v : Fin L → ZMod 2) (f : (ZMod 2)[X])
    (hlow : ∀ k : Fin L, f.coeff k.val = v k) (hhi : ∀ k, L ≤ k → f.coeff k = 0) :
    vecToPoly v = f := by
  ext k
  rw [coeff_vecToPoly]
  split_ifs with hk
  · exact (hlow ⟨k, hk⟩).symm
  · exact (hhi k (Nat.le_of_not_lt hk)).symm

private theorem polyToVec_eq_of_coeff {L : ℕ} (f : (ZMod 2)[X]) (v : Fin L → ZMod 2)
    (h : ∀ k : Fin L, f.coeff k.val = v k) :
    polyToVec L f = v := by
  ext k
  rw [polyToVec_apply]
  exact h k

/-- Exact Steps 2–4 polynomial quotients, remainders, and interleaved candidates matching
Section 8, lines 601–660 bit-for-bit. -/
theorem exKey_steps234_exact :
    let ce := encryptWithError exKey exMsg exErr
    quotientPoly exKey ce 0 0 = X ^ 3 + X ^ 7 ∧
      remainderPoly exKey ce 0 0 = X ^ 3 ∧
      quotientPoly exKey ce exAlt0 0 = X + X ^ 2 + X ^ 4 + X ^ 5 + X ^ 6 ∧
      remainderPoly exKey ce exAlt0 0 = 1 + X ^ 3 ∧
      quotientPoly exKey ce 0 1 = X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 7 ∧
      remainderPoly exKey ce 0 1 = 1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 ∧
      quotientPoly exKey ce exAlt1 1 = 1 + X + X ^ 6 ∧
      remainderPoly exKey ce exAlt1 1 = 0 ∧
      interleavedQuotient exKey ce 0 = exCandD0 ∧
      interleavedQuotient exKey ce exAlt1 = exCandD1 ∧
      interleavedQuotient exKey ce exAlt0 = exCandD2 ∧
      interleavedQuotient exKey ce exAllOnes = exCandD3 := by
  intro ce
  have hctilde : unpermute exKey ce =
      ![0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1,
        1, 1, 0, 1, 0, 1, 0, 0, 1, 1] := exKey_encrypt_and_unpermute.2.2.1
  have hq0_deg : (exKey.qPolys 0).degree = (7 : ℕ) := by
    have hnd : (exKey.qPolys 0).natDegree = 7 :=
      poly_natDegree_eq_of_coeff
        (by change (exQPolys 0).coeff 7 ≠ 0; rw [exQPolys_coeff_0]; simp)
        fun k hk ↦ by
          change (exQPolys 0).coeff k = 0
          rw [exQPolys_coeff_0]
          have hne : ¬ (k = 0 ∨ k = 7) := by omega
          simp [hne]
    rw [Polynomial.degree_eq_natDegree (exKey.hqNeZero 0), hnd]
  have hq1_deg : (exKey.qPolys 1).degree = (7 : ℕ) := by
    have hnd : (exKey.qPolys 1).natDegree = 7 :=
      poly_natDegree_eq_of_coeff
        (by change (exQPolys 1).coeff 7 ≠ 0; rw [exQPolys_coeff_1]; simp)
        fun k hk ↦ by
          change (exQPolys 1).coeff k = 0
          rw [exQPolys_coeff_1]
          have hne : k ≠ 7 := by omega
          simp [hne]
    rw [Polynomial.degree_eq_natDegree (exKey.hqNeZero 1), hnd]
  have hde0_zero : deinterleave (unpermute exKey ce - 0) 0 =
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1] := by
    ext t
    rw [hctilde, deinterleave_apply_eq (h := by omega)]
    revert t; decide
  have hde0_alt1 : deinterleave (unpermute exKey ce - exAlt1) 0 =
      deinterleave (unpermute exKey ce - 0) 0 := by
    ext t
    rw [hctilde, deinterleave_apply_eq (h := by omega), deinterleave_apply_eq (h := by omega)]
    revert t; decide
  have hde0_alt0 : deinterleave (unpermute exKey ce - exAlt0) 0 =
      ![1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0] := by
    ext t
    rw [hctilde, deinterleave_apply_eq (h := by omega)]
    revert t; decide
  have hde0_ones : deinterleave (unpermute exKey ce - exAllOnes) 0 =
      deinterleave (unpermute exKey ce - exAlt0) 0 := by
    ext t
    rw [hctilde, deinterleave_apply_eq (h := by omega), deinterleave_apply_eq (h := by omega)]
    revert t; decide
  have hde1_zero : deinterleave (unpermute exKey ce - 0) 1 =
      ![1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1] := by
    ext t
    rw [hctilde, deinterleave_apply_eq (h := by omega)]
    revert t; decide
  have hde1_alt0 : deinterleave (unpermute exKey ce - exAlt0) 1 =
      deinterleave (unpermute exKey ce - 0) 1 := by
    ext t
    rw [hctilde, deinterleave_apply_eq (h := by omega), deinterleave_apply_eq (h := by omega)]
    revert t; decide
  have hde1_alt1 : deinterleave (unpermute exKey ce - exAlt1) 1 =
      ![0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0] := by
    ext t
    rw [hctilde, deinterleave_apply_eq (h := by omega)]
    revert t; decide
  have hde1_ones : deinterleave (unpermute exKey ce - exAllOnes) 1 =
      deinterleave (unpermute exKey ce - exAlt1) 1 := by
    ext t
    rw [hctilde, deinterleave_apply_eq (h := by omega), deinterleave_apply_eq (h := by omega)]
    revert t; decide
  have hp0_0 : vecToPoly (deinterleave (unpermute exKey ce - 0) 0) =
      X ^ 7 + X ^ 10 + X ^ 14 := by
    rw [hde0_zero]
    apply vecToPoly_eq_of_coeff
    · intro k; fin_cases k <;> simp [Polynomial.coeff_X_pow]
    · intro k hk
      simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow]
      have h7 : k ≠ 7 := by omega
      have h10 : k ≠ 10 := by omega
      have h14 : k ≠ 14 := by omega
      simp [h7, h10, h14]
  have hp0_1 : vecToPoly (deinterleave (unpermute exKey ce - exAlt0) 0) =
      1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 8 + X ^ 9 +
        X ^ 11 + X ^ 12 + X ^ 13 := by
    rw [hde0_alt0]
    apply vecToPoly_eq_of_coeff
    · intro k
      fin_cases k <;> simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
    · intro k hk
      simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
        Polynomial.coeff_X_pow]
      have : k ≠ 0 ∧ 1 ≠ k ∧ k ≠ 2 ∧ k ≠ 3 ∧ k ≠ 4 ∧ k ≠ 5 ∧ k ≠ 6 ∧
          k ≠ 8 ∧ k ≠ 9 ∧ k ≠ 11 ∧ k ≠ 12 ∧ k ≠ 13 := by omega
      rcases this with ⟨h0, h1, h2, h3, h4, h5, h6, h8, h9, h11, h12, h13⟩
      simp [h0, h1, h2, h3, h4, h5, h6, h8, h9, h11, h12, h13]
  have hp1_0 : vecToPoly (deinterleave (unpermute exKey ce - 0) 1) =
      1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 9 + X ^ 10 +
        X ^ 11 + X ^ 12 + X ^ 14 := by
    rw [hde1_zero]
    apply vecToPoly_eq_of_coeff
    · intro k
      fin_cases k <;> simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
    · intro k hk
      simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
        Polynomial.coeff_X_pow]
      have : k ≠ 0 ∧ 1 ≠ k ∧ k ≠ 2 ∧ k ≠ 3 ∧ k ≠ 4 ∧ k ≠ 5 ∧ k ≠ 6 ∧
          k ≠ 9 ∧ k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 12 ∧ k ≠ 14 := by omega
      rcases this with ⟨h0, h1, h2, h3, h4, h5, h6, h9, h10, h11, h12, h14⟩
      simp [h0, h1, h2, h3, h4, h5, h6, h9, h10, h11, h12, h14]
  have hp1_1 : vecToPoly (deinterleave (unpermute exKey ce - exAlt1) 1) =
      X ^ 7 + X ^ 8 + X ^ 13 := by
    rw [hde1_alt1]
    apply vecToPoly_eq_of_coeff
    · intro k; fin_cases k <;> simp [Polynomial.coeff_X_pow]
    · intro k hk
      simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow]
      have h7 : k ≠ 7 := by omega
      have h8 : k ≠ 8 := by omega
      have h13 : k ≠ 13 := by omega
      simp [h7, h8, h13]
  have hdiv0_0 :
      quotientPoly exKey ce 0 0 = X ^ 3 + X ^ 7 ∧ remainderPoly exKey ce 0 0 = X ^ 3 := by
    rw [quotientPoly_eq_div, remainderPoly_eq_mod, hp0_0]
    refine poly_div_mod_unique (exKey.hqNeZero 0) ?_ ?_
    · change X ^ 7 + X ^ 10 + X ^ 14 = (X ^ 3 + X ^ 7) * (1 + X ^ 7) + X ^ 3
      symm
      calc
        (X ^ 3 + X ^ 7 : (ZMod 2)[X]) * (1 + X ^ 7) + X ^ 3
            = X ^ 7 + X ^ 10 + X ^ 14 + (X ^ 3 + X ^ 3) := by ring
        _ = X ^ 7 + X ^ 10 + X ^ 14 := by rw [poly_zmod2_add_self, add_zero]
    · rw [hq0_deg, Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.mpr (by decide)
  have hdiv0_1 :
      quotientPoly exKey ce exAlt0 0 = X + X ^ 2 + X ^ 4 + X ^ 5 + X ^ 6 ∧
      remainderPoly exKey ce exAlt0 0 = 1 + X ^ 3 := by
    rw [quotientPoly_eq_div, remainderPoly_eq_mod, hp0_1]
    refine poly_div_mod_unique (exKey.hqNeZero 0) ?_ ?_
    · change 1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 8 + X ^ 9 + X ^ 11 + X ^ 12 +
          X ^ 13 = (X + X ^ 2 + X ^ 4 + X ^ 5 + X ^ 6) * (1 + X ^ 7) + (1 + X ^ 3)
      ring
    · rw [hq0_deg, Polynomial.degree_lt_iff_coeff_zero]
      intro k hk
      simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow]
      have h0 : k ≠ 0 := by omega
      have h3 : k ≠ 3 := by omega
      simp [h0, h3]
  have hdiv1_0 :
      quotientPoly exKey ce 0 1 = X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 7 ∧
      remainderPoly exKey ce 0 1 = 1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 := by
    rw [quotientPoly_eq_div, remainderPoly_eq_mod, hp1_0]
    refine poly_div_mod_unique (exKey.hqNeZero 1) ?_ ?_
    · change 1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 9 + X ^ 10 + X ^ 11 + X ^ 12 +
          X ^ 14 =
        (X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 7) * X ^ 7 +
          (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6)
      ring
    · rw [hq1_deg, Polynomial.degree_lt_iff_coeff_zero]
      intro k hk
      simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
        Polynomial.coeff_X_pow]
      have : k ≠ 0 ∧ 1 ≠ k ∧ k ≠ 2 ∧ k ≠ 3 ∧ k ≠ 4 ∧ k ≠ 5 ∧ k ≠ 6 := by omega
      rcases this with ⟨h0, h1, h2, h3, h4, h5, h6⟩
      simp [h0, h1, h2, h3, h4, h5, h6]
  have hdiv1_1 :
      quotientPoly exKey ce exAlt1 1 = 1 + X + X ^ 6 ∧
      remainderPoly exKey ce exAlt1 1 = 0 := by
    rw [quotientPoly_eq_div, remainderPoly_eq_mod, hp1_1]
    refine poly_div_mod_unique (exKey.hqNeZero 1) ?_ ?_
    · change X ^ 7 + X ^ 8 + X ^ 13 = (1 + X + X ^ 6) * X ^ 7 + 0
      ring
    · rw [hq1_deg, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe 7
  have hv0_0 : polyToVec (6 + 2) (X ^ 3 + X ^ 7 : (ZMod 2)[X]) = ![0, 0, 0, 1, 0, 0, 0, 1] := by
    apply polyToVec_eq_of_coeff
    intro k; fin_cases k <;> simp [Polynomial.coeff_X_pow]
  have hv0_1 : polyToVec (6 + 2) (X + X ^ 2 + X ^ 4 + X ^ 5 + X ^ 6 : (ZMod 2)[X]) =
      ![0, 1, 1, 0, 1, 1, 1, 0] := by
    apply polyToVec_eq_of_coeff
    intro k; fin_cases k <;> simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have hv1_0 : polyToVec (6 + 2) (X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 7 : (ZMod 2)[X]) =
      ![0, 0, 1, 1, 1, 1, 0, 1] := by
    apply polyToVec_eq_of_coeff
    intro k; fin_cases k <;> simp [Polynomial.coeff_X_pow]
  have hv1_1 : polyToVec (6 + 2) (1 + X + X ^ 6 : (ZMod 2)[X]) = ![1, 1, 0, 0, 0, 0, 1, 0] := by
    apply polyToVec_eq_of_coeff
    intro k; fin_cases k <;> simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  have hq0_alt1 : quotientPoly exKey ce exAlt1 0 = X ^ 3 + X ^ 7 := by
    rw [quotientPoly_eq_div, hde0_alt1, ← quotientPoly_eq_div]; exact hdiv0_0.1
  have hq0_ones : quotientPoly exKey ce exAllOnes 0 = X + X ^ 2 + X ^ 4 + X ^ 5 + X ^ 6 := by
    rw [quotientPoly_eq_div, hde0_ones, ← quotientPoly_eq_div]; exact hdiv0_1.1
  have hq1_alt0 : quotientPoly exKey ce exAlt0 1 = X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 7 := by
    rw [quotientPoly_eq_div, hde1_alt0, ← quotientPoly_eq_div]; exact hdiv1_0.1
  have hq1_ones : quotientPoly exKey ce exAllOnes 1 = 1 + X + X ^ 6 := by
    rw [quotientPoly_eq_div, hde1_ones, ← quotientPoly_eq_div]; exact hdiv1_1.1
  have hint : ∀ (vs : Fin 2 → Fin (6 + 2) → ZMod 2) (w : Fin (2 * (6 + 2)) → ZMod 2),
      (∀ c : Fin (2 * (6 + 2)),
        vs ⟨c.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨c.val / 2, by omega⟩ = w c) →
      interleave vs = w := by
    intro vs w hw
    ext c
    have hc : c = ⟨(c.val / 2) * 2 + c.val % 2, by omega⟩ := by ext; dsimp; omega
    conv_lhs => rw [hc]
    rw [interleave_apply_eq (t := ⟨c.val / 2, by omega⟩)
      (i := ⟨c.val % 2, Nat.mod_lt _ (by decide)⟩)]
    exact hw c
  refine ⟨hdiv0_0.1, hdiv0_0.2, hdiv0_1.1, hdiv0_1.2, hdiv1_0.1, hdiv1_0.2,
    hdiv1_1.1, hdiv1_1.2, ?_, ?_, ?_, ?_⟩
  · rw [interleavedQuotient_eq_interleave]
    have hfun : (fun j : Fin 2 ↦ polyToVec (6 + 2) (quotientPoly exKey ce 0 j)) =
        ![![0, 0, 0, 1, 0, 0, 0, 1], ![0, 0, 1, 1, 1, 1, 0, 1]] := by
      ext j t; fin_cases j
      · simpa [hdiv0_0.1] using congrFun hv0_0 t
      · simpa [hdiv1_0.1] using congrFun hv1_0 t
    rw [hfun]
    exact hint _ _ (by decide)
  · rw [interleavedQuotient_eq_interleave]
    have hfun : (fun j : Fin 2 ↦ polyToVec (6 + 2) (quotientPoly exKey ce exAlt1 j)) =
        ![![0, 0, 0, 1, 0, 0, 0, 1], ![1, 1, 0, 0, 0, 0, 1, 0]] := by
      ext j t; fin_cases j
      · simpa [hq0_alt1] using congrFun hv0_0 t
      · simpa [hdiv1_1.1] using congrFun hv1_1 t
    rw [hfun]
    exact hint _ _ (by decide)
  · rw [interleavedQuotient_eq_interleave]
    have hfun : (fun j : Fin 2 ↦ polyToVec (6 + 2) (quotientPoly exKey ce exAlt0 j)) =
        ![![0, 1, 1, 0, 1, 1, 1, 0], ![0, 0, 1, 1, 1, 1, 0, 1]] := by
      ext j t; fin_cases j
      · simpa [hdiv0_1.1] using congrFun hv0_1 t
      · simpa [hq1_alt0] using congrFun hv1_0 t
    rw [hfun]
    exact hint _ _ (by decide)
  · rw [interleavedQuotient_eq_interleave]
    have hfun : (fun j : Fin 2 ↦ polyToVec (6 + 2) (quotientPoly exKey ce exAllOnes j)) =
        ![![0, 1, 1, 0, 1, 1, 1, 0], ![1, 1, 0, 0, 0, 0, 1, 0]] := by
      ext j t; fin_cases j
      · simpa [hq0_ones] using congrFun hv0_1 t
      · simpa [hq1_ones] using congrFun hv1_1 t
    rw [hfun]
    exact hint _ _ (by decide)

/-- Exact minimum Hamming distance `d_free = 5` of the Section 8 base convolutional code `C_P`
(Section 8, Step 5, line 666). -/
theorem exKey_baseCode_hammingMinDist :
    (exKey.baseCode : Set (Fin (2 * (6 + 2)) → ZMod 2)).hammingMinDist = 5 := by
  have hcode : ∀ x, x ∈ exKey.baseCode ↔ ∃ k : Fin 64, fin64ToVec k ᵥ* exBaseGenMat = x := by
    intro x
    rw [exKey.mem_baseCode_iff, exKey_baseGenMatrix_eq]
    constructor
    · rintro ⟨u, rfl⟩
      rcases fin64ToVec_surjective u with ⟨k, rfl⟩
      exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨fin64ToVec k, rfl⟩
  have hzeroMem : (0 : Fin (2 * (6 + 2)) → ZMod 2) ∈ exKey.baseCode :=
    exKey.mem_baseCode_iff.mpr ⟨0, Matrix.zero_vecMul _⟩
  have hw1 : fin64ToVec 1 ᵥ* exBaseGenMat ≠ 0 ∧ hammingNorm (fin64ToVec 1 ᵥ* exBaseGenMat) = 5 := by
    constructor <;> decide
  have hnt : (exKey.baseCode : Set (Fin (2 * (6 + 2)) → ZMod 2)).Nontrivial :=
    ⟨fin64ToVec 1 ᵥ* exBaseGenMat, (hcode _).mpr ⟨1, rfl⟩, 0, hzeroMem, hw1.1⟩
  apply le_antisymm
  · rw [← hw1.2]
    exact Set.hammingMinDist_le_hammingNorm hzeroMem ((hcode _).mpr ⟨1, rfl⟩) hw1.1
  · rw [Set.le_hammingMinDist_iff hnt]
    intro x hx y hy hxy
    rcases (hcode x).mp hx with ⟨kx, rfl⟩
    rcases (hcode y).mp hy with ⟨ky, rfl⟩
    have hdiffMem : fin64ToVec kx ᵥ* exBaseGenMat - fin64ToVec ky ᵥ* exBaseGenMat ∈
        exKey.baseCode := by
      rw [← Matrix.sub_vecMul, exKey.mem_baseCode_iff, exKey_baseGenMatrix_eq]
      exact ⟨fin64ToVec kx - fin64ToVec ky, rfl⟩
    rcases (hcode _).mp hdiffMem with ⟨kd, hkd⟩
    have hdistEq : hammingDist (fin64ToVec kx ᵥ* exBaseGenMat) (fin64ToVec ky ᵥ* exBaseGenMat) =
        hammingNorm (fin64ToVec kd ᵥ* exBaseGenMat) := by
      have hneg : -(fin64ToVec kx ᵥ* exBaseGenMat) + fin64ToVec ky ᵥ* exBaseGenMat =
          fin64ToVec kx ᵥ* exBaseGenMat - fin64ToVec ky ᵥ* exBaseGenMat := by
        ext c
        simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
        rw [zmod2_neg_eq, sub_eq_add_neg, zmod2_neg_eq]
      rw [hammingDist_eq_hammingNorm, hneg, ← hkd]
    have hne : fin64ToVec kd ᵥ* exBaseGenMat ≠ 0 := by
      rw [hkd]
      exact sub_ne_zero.mpr hxy
    rw [hdistEq]
    have hge : ∀ k : Fin 64, fin64ToVec k ᵥ* exBaseGenMat ≠ 0 →
        5 ≤ hammingNorm (fin64ToVec k ᵥ* exBaseGenMat) := by decide
    exact hge kd hne

/-- Helper computing `TauCeti.hammingDistInf y exKey.baseCode = d` from a concrete witness `k` and
a finite `Fin 64` lower bound. -/
private theorem exKey_hammingDistInf_eq (y : Fin (2 * (6 + 2)) → ZMod 2) (d : ℕ) (k0 : Fin 64)
    (hwit : hammingDist y (fin64ToVec k0 ᵥ* exBaseGenMat) = d)
    (hmin : ∀ k : Fin 64, d ≤ hammingDist y (fin64ToVec k ᵥ* exBaseGenMat)) :
    TauCeti.hammingDistInf y (exKey.baseCode : Set (Fin (2 * (6 + 2)) → ZMod 2)) = d := by
  apply le_antisymm
  · rw [← hwit]
    exact TauCeti.hammingDistInf_le (exKey.mem_baseCode_iff.mpr
      ⟨fin64ToVec k0, by rw [exKey_baseGenMatrix_eq]⟩)
  · have hne : (exKey.baseCode : Set (Fin (2 * (6 + 2)) → ZMod 2)).Nonempty :=
      ⟨0, exKey.mem_baseCode_iff.mpr ⟨0, Matrix.zero_vecMul _⟩⟩
    rcases TauCeti.exists_mem_hammingDist_eq_hammingDistInf y hne with ⟨c, hc, hceq⟩
    rw [← hceq]
    rcases exKey.mem_baseCode_iff.mp hc with ⟨u, rfl⟩
    rcases fin64ToVec_surjective u with ⟨k, rfl⟩
    rw [exKey_baseGenMatrix_eq]
    exact hmin k

/-- Exact Steps 5–6 parallel Viterbi distances `(3, 3, 4, 2)` and full plaintext recovery
`m S = [1, 1, 0, 1, 1, 0]`, `m = [1, 1, 1, 0, 0, 1]` (Section 8, lines 669–693). -/
theorem exKey_steps56_viterbi_and_recovery :
    let ce := encryptWithError exKey exMsg exErr
    TauCeti.hammingDistInf exCandD0 (exKey.baseCode : Set (Fin (2 * (6 + 2)) → ZMod 2)) = 3 ∧
      TauCeti.hammingDistInf exCandD1 (exKey.baseCode : Set (Fin (2 * (6 + 2)) → ZMod 2)) = 3 ∧
      TauCeti.hammingDistInf exCandD2 (exKey.baseCode : Set (Fin (2 * (6 + 2)) → ZMod 2)) = 4 ∧
      TauCeti.hammingDistInf exCandD3 (exKey.baseCode : Set (Fin (2 * (6 + 2)) → ZMod 2)) = 2 ∧
      hammingNorm (quotientErrorVec exKey exErr) = 2 ∧
      exMsg ᵥ* exKey.scramble = ![1, 1, 0, 1, 1, 0] ∧
      viterbiDecode exKey.pPolys (interleavedQuotient exKey ce (trueMask exKey exMsg)) =
        (2, ![1, 1, 0, 1, 1, 0]) ∧
      recoverMaskedMessage exKey ![1, 1, 0, 1, 1, 0] = exMsg := by
  intro ce
  have hd0 : TauCeti.hammingDistInf exCandD0 (exKey.baseCode : Set _) = 3 :=
    exKey_hammingDistInf_eq exCandD0 3 40 (by decide) (by decide)
  have hd1 : TauCeti.hammingDistInf exCandD1 (exKey.baseCode : Set _) = 3 :=
    exKey_hammingDistInf_eq exCandD1 3 45 (by decide) (by decide)
  have hd2 : TauCeti.hammingDistInf exCandD2 (exKey.baseCode : Set _) = 4 :=
    exKey_hammingDistInf_eq exCandD2 4 36 (by decide) (by decide)
  have hd3 : TauCeti.hammingDistInf exCandD3 (exKey.baseCode : Set _) = 2 :=
    exKey_hammingDistInf_eq exCandD3 2 27 (by decide) (by decide)
  have hmS : exMsg ᵥ* exKey.scramble = ![1, 1, 0, 1, 1, 0] := by decide
  have hmask : trueMask exKey exMsg = exAllOnes := exKey_encrypt_and_unpermute.2.2.2
  have hdTrue : interleavedQuotient exKey ce (trueMask exKey exMsg) = exCandD3 := by
    rw [hmask]
    exact exKey_steps234_exact.2.2.2.2.2.2.2.2.2.2.2
  have hqerr : hammingNorm (quotientErrorVec exKey exErr) = 2 := by
    rw [← hammingDist_trueMask_eq_quotientError exKey exMsg exErr, hdTrue, hmS,
      exKey_baseGenMatrix_eq]
    decide
  have hrec : recoverMaskedMessage exKey ![1, 1, 0, 1, 1, 0] = exMsg := by
    rw [← hmS, recoverMaskedMessage_scramble]
  have hvit : viterbiDecode exKey.pPolys (interleavedQuotient exKey ce (trueMask exKey exMsg)) =
      (2, ![1, 1, 0, 1, 1, 0]) := by
    have hopt := viterbiDecode_exact_ml_optimality exKey.hpDeg
      (interleavedQuotient exKey ce (trueMask exKey exMsg))
    have hcodeEq : (convGeneratorMatrix 6 2 exKey.pPolys).generatedBy = exKey.baseCode := by
      ext x
      simp [Matrix.mem_generatedBy_iff, exKey.mem_baseCode_iff, exKey.baseGenMatrix_eq]
    have h1 : (viterbiDecode exKey.pPolys
        (interleavedQuotient exKey ce (trueMask exKey exMsg))).1 = 2 := by
      rw [hopt.2.1, hcodeEq, hdTrue, hd3]
    have h2 : (viterbiDecode exKey.pPolys
        (interleavedQuotient exKey ce (trueMask exKey exMsg))).2 = ![1, 1, 0, 1, 1, 0] := by
      have hdist2 : hammingDist exCandD3
          ((viterbiDecode exKey.pPolys
              (interleavedQuotient exKey ce (trueMask exKey exMsg))).2 ᵥ* exBaseGenMat) = 2 := by
        rw [← exKey_baseGenMatrix_eq, exKey.baseGenMatrix_eq, ← hdTrue, hopt.1, h1]
      rcases fin64ToVec_surjective (viterbiDecode exKey.pPolys
          (interleavedQuotient exKey ce (trueMask exKey exMsg))).2 with ⟨k, hk⟩
      rw [← hk] at hdist2
      have huniq : ∀ k : Fin 64, hammingDist exCandD3 (fin64ToVec k ᵥ* exBaseGenMat) = 2 →
          k = 27 := by decide
      have hk27 : k = 27 := huniq k hdist2
      rw [← hk, hk27]
      decide
    exact Prod.ext h1 h2
  exact ⟨hd0, hd1, hd2, hd3, hqerr, hmS, hvit, hrec⟩

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witness -/

/-- Degree-3 primitive CRC polynomial `r(x) = 1 + x + x^3` dividing `exMsg(x) = 1 + x + x^2 + x^5`.
-/
noncomputable def exCRCPoly : (ZMod 2)[X] :=
  1 + X + X ^ 3

/-- Length-3 plaintext `m = [0, 0, 1]` whose CRC-3 encoding under `exCRCPoly` is `exMsg`. -/
def exPlaintext : Fin (6 - 3) → ZMod 2 :=
  ![0, 0, 1]

private theorem exCRCPoly_coeff (k : ℕ) :
    exCRCPoly.coeff k = if k = 0 ∨ k = 1 ∨ k = 3 then 1 else 0 := by
  simp only [exCRCPoly, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
    Polynomial.coeff_X_pow]
  by_cases h0 : k = 0
  · subst h0; simp
  · by_cases h1 : k = 1
    · subst h1; simp
    · by_cases h3 : k = 3
      · subst h3; simp
      · simp [h0, h1, Ne.symm h1, h3]

/-- Exact CRC-3 encoding identity `crcEncode (1 + x + x^3) [0, 0, 1] = [1, 1, 1, 0, 0, 1]`. -/
theorem exCRCPoly_encode_eq_exMsg :
    exCRCPoly.natDegree = 3 ∧
      exCRCPoly ≠ 0 ∧
      exCRCPoly.coeff 0 ≠ 0 ∧
      crcEncode (K := 6) (rDeg := 3) exCRCPoly exPlaintext = exMsg := by
  have hdeg : exCRCPoly.natDegree = 3 :=
    poly_natDegree_eq_of_coeff (by rw [exCRCPoly_coeff]; simp)
      fun k hk ↦ by
        rw [exCRCPoly_coeff]
        have hne : ¬ (k = 0 ∨ k = 1 ∨ k = 3) := by omega
        simp [hne]
  have hne : exCRCPoly ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : (ZMod 2)[X] ↦ f.coeff 3) h0
    simp [exCRCPoly_coeff] at hc
  have hc0 : exCRCPoly.coeff 0 ≠ 0 := by
    rw [exCRCPoly_coeff]; simp
  have hv : vecToPoly exPlaintext = X ^ 2 := by
    apply vecToPoly_eq_of_coeff
    · intro k; fin_cases k <;> simp [exPlaintext, Polynomial.coeff_X_pow]
    · intro k hk
      simp only [Polynomial.coeff_X_pow]
      have h2 : k ≠ 2 := by omega
      simp [h2]
  have hrem : (X ^ 3 * vecToPoly exPlaintext) % exCRCPoly = 1 + X + X ^ 2 := by
    rw [hv]
    refine (poly_div_mod_unique (q := 1 + X ^ 2) hne ?_ ?_).2
    · change X ^ 3 * X ^ 2 = (1 + X ^ 2) * (1 + X + X ^ 3) + (1 + X + X ^ 2)
      symm
      calc
        (1 + X ^ 2 : (ZMod 2)[X]) * (1 + X + X ^ 3) + (1 + X + X ^ 2)
            = X ^ 3 * X ^ 2 + (1 + 1) + (X + X) + (X ^ 2 + X ^ 2) + (X ^ 3 + X ^ 3) := by ring
        _ = X ^ 3 * X ^ 2 := by
            rw [poly_zmod2_add_self, poly_zmod2_add_self, poly_zmod2_add_self,
              poly_zmod2_add_self]
            ring
    · rw [Polynomial.degree_eq_natDegree hne, hdeg, Polynomial.degree_lt_iff_coeff_zero]
      intro k hk
      simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
        Polynomial.coeff_X_pow]
      have h0 : k ≠ 0 := by omega
      have h1 : 1 ≠ k := by omega
      have h2 : k ≠ 2 := by omega
      simp [h0, h1, h2]
  have henc : crcEncode (K := 6) (rDeg := 3) exCRCPoly exPlaintext = exMsg := by
    ext k
    rw [crcEncode_apply, hrem, hv]
    have hmul : (X ^ 3 : (ZMod 2)[X]) * X ^ 2 = X ^ 5 := by ring
    rw [hmul]
    fin_cases k <;> simp [exMsg, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  exact ⟨hdeg, hne, hc0, henc⟩

/-- **Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Theorem**:
The Section 8 MCC key `exKey`, primitive CRC-3 polynomial `1 + x + x^3`, nonzero plaintext
`m = [0, 0, 1]`, and weight-3 channel error `exErr` simultaneously satisfy every hypothesis of
`noisy_bounded_distance_recovery` and `parallel_viterbi_recovers_plaintext` (as well as
`crc_detects_single_bit_error`), recovering `m = [0, 0, 1]` unconditionally under standard Lean
axioms. -/
theorem mcc_noisy_recovery_nonvacuity :
    exPlaintext ≠ 0 ∧
      exErr ≠ 0 ∧
      hammingNorm exErr = 3 ∧
      exKey.publicGenMatrix.rank = 6 ∧
      Nat.card exKey.maskSpan = 4 ∧
      let mr := crcEncode (K := 6) (rDeg := 3) exCRCPoly exPlaintext
      let ce := encryptPlaintext (rDeg := 3) exKey exCRCPoly exPlaintext exErr
      let bestTrue := viterbiDecode exKey.pPolys (interleavedQuotient exKey ce (trueMask exKey mr))
      bestTrue.1 = 2 ∧
        (∀ v ∈ exKey.maskSpan, v ≠ trueMask exKey mr →
          bestTrue.1 < (viterbiDecode exKey.pPolys (interleavedQuotient exKey ce v)).1) ∧
        recoverMaskedMessage exKey bestTrue.2 = exMsg ∧
        crcValid exCRCPoly (recoverMaskedMessage exKey bestTrue.2) ∧
        crcStrip (rDeg := 3) (recoverMaskedMessage exKey bestTrue.2) = exPlaintext := by
  have hcrc := exCRCPoly_encode_eq_exMsg
  have hpNz : ∃ i, exKey.pPolys i ≠ 0 := by
    refine ⟨0, fun h0 ↦ ?_⟩
    have hc := congrArg (fun f : (ZMod 2)[X] ↦ f.coeff 0) h0
    change (exPPolys 0).coeff 0 = (0 : (ZMod 2)[X]).coeff 0 at hc
    simp [exPPolys_coeff_0] at hc
  have hdmin : 2 * 2 + 1 ≤
      (exKey.baseCode : Set (Fin (2 * (6 + 2)) → ZMod 2)).hammingMinDist := by
    rw [exKey_baseCode_hammingMinDist]
  have herr : hammingNorm (quotientErrorVec exKey exErr) ≤ 2 := by
    rw [exKey_steps56_viterbi_and_recovery.2.2.2.2.1]
  have hsep : ∀ v ∈ exKey.maskSpan,
      v ≠ trueMask exKey (crcEncode (K := 6) (rDeg := 3) exCRCPoly exPlaintext) →
      hammingNorm (quotientErrorVec exKey exErr) <
        TauCeti.hammingDistInf
          (interleavedQuotient exKey
            (encryptPlaintext (rDeg := 3) exKey exCRCPoly exPlaintext exErr) v)
          (exKey.baseCode : Set (Fin (2 * (6 + 2)) → ZMod 2)) := by
    intro v hv hne
    rw [hcrc.2.2.2] at hne
    rw [exKey_encrypt_and_unpermute.2.2.2] at hne
    have hce : encryptPlaintext (rDeg := 3) exKey exCRCPoly exPlaintext exErr =
        encryptWithError exKey exMsg exErr := by
      rw [encryptPlaintext_eq_encryptWithError, hcrc.2.2.2]
    rw [hce, exKey_steps56_viterbi_and_recovery.2.2.2.2.1]
    rcases (exKey_maskSpan_description.2.2.2.2.2 v).mp hv with rfl | rfl | rfl | rfl
    · rw [exKey_steps234_exact.2.2.2.2.2.2.2.2.1, exKey_steps56_viterbi_and_recovery.1]
      omega
    · rw [exKey_steps234_exact.2.2.2.2.2.2.2.2.2.2.1, exKey_steps56_viterbi_and_recovery.2.2.1]
      omega
    · rw [exKey_steps234_exact.2.2.2.2.2.2.2.2.2.1, exKey_steps56_viterbi_and_recovery.2.1]
      omega
    · exact absurd rfl hne
  have hpar := parallel_viterbi_recovers_plaintext (t := 2) exKey hpNz hdmin (by omega : 3 ≤ 6)
    hcrc.1 hcrc.2.1 exPlaintext exErr herr hsep
  refine ⟨by decide, by decide, exKey_encrypt_and_unpermute.1, exKey_publicGenMatrix_rank,
    exKey_maskSpan_description.2.1, ?_⟩
  simpa [exKey_steps56_viterbi_and_recovery.2.2.2.2.1, hcrc.2.2.2] using hpar

end WorkedExample

end Papers.arxiv_2512_02822
