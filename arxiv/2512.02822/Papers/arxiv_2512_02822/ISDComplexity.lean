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

public import CslibFrontier.Foundations.Data.Code.ParityCheck
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2512_02822.Defs
public import Papers.arxiv_2512_02822.EncryptionDecryption
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parity-Check Syndrome Decoding and ISD / QISD Complexity Comparisons

This module formalizes Section 9 (Equations (36)–(41)) of Meir Ariel,
*"Decryption Through Polynomial Ambiguity: Noise-Enhanced High-Memory Convolutional Codes for
Post-Quantum Cryptography"* (`arXiv:2512.02822`):

- **Parity-check matrix and syndrome decoding (Equations (36)–(37))**: existence of a full-row-rank
  parity-check matrix `H` for `key.publicCode` with `G * Hᵀ = 0`, and message-independent syndrome
  invariance `Cslib.Code.syndrome H (encryptWithError key mr e) = Cslib.Code.syndrome H e`;
- **Classical and quantum ISD complexity (Equations (38)–(39))**: `isdComplexity`, `qisdComplexity`,
  telescoping product identity `C(N, K) / C(N - t, K) = ∏_{i < t} (N - i) / (N - K - i)`, and
  strict monotonicity in the error weight `t`;
- **Certified parameter comparisons (Equations (40)–(41))**: rigorous bounds for Classic McEliece
  Goppa `(4096, 3556, 45)` vs. MCC `(5600, 2600, 392)` (classical ratio `> 2^{237} > 2^{204}`,
  quantum ratio `> 2^{118} > 2^{102}`) and Goppa `(8192, 6528, 128)` vs. MCC `(10800, 5000, 648)`
  (classical ratio in `(1.54 × 2^{306}, 1.67 × 2^{306})`).
-/

public section

namespace Papers.arxiv_2512_02822

open Matrix

/-! ### Section 9: Parity-Check Matrices and Syndrome Decoding (Equations (36)–(37)) -/

section SyndromeDecoding

variable {n K p q l : ℕ}

/-- Exact parity-check matrix existence for the public MCC code (Section 9, Equation (36)):
there exists a full-row-rank binary parity-check matrix `H` satisfying `G * Hᵀ = 0`. -/
theorem exists_parityCheckMatrix_publicCode (key : MCCKey n K p q l) :
    ∃ H : Matrix
        (Fin (n * (K + (p + q)) - Module.finrank (ZMod 2) key.publicCode))
        (Fin (n * (K + (p + q)))) (ZMod 2),
      key.publicCode.IsParityCheckMatrix H ∧
      LinearIndependent (ZMod 2) H.row ∧
      key.publicGenMatrix * Hᵀ = 0 := by
  rcases TauCeti.LinearCode.exists_isParityCheckMatrix key.publicCode with ⟨H, hH, hli⟩
  have hmul : H * key.publicGenMatrixᵀ = 0 :=
    key.isGeneratorMatrix_publicGenMatrix.mul_transpose_eq_zero hH
  have htrans : key.publicGenMatrix * Hᵀ = 0 := by
    have h := congrArg Matrix.transpose hmul
    simpa [Matrix.transpose_mul] using h
  generalize hcard : Fintype.card (Fin (n * (K + (p + q)))) = N0 at H hH hli htrans
  have hN0 : N0 = n * (K + (p + q)) := hcard ▸ Fintype.card_fin _
  subst hN0
  exact ⟨H, hH, hli, htrans⟩

/-- Syndrome invariance for MCC encryption (Section 9, Equation (37)): for any parity-check matrix
`H` of `key.publicCode`, the syndrome `H *ᵥ c_e` of the ciphertext equals the error syndrome
`H *ᵥ e`, independently of the message `m_r`. -/
theorem syndrome_ciphertext_eq_syndrome_error {ρ : Type*} (key : MCCKey n K p q l)
    (H : Matrix ρ (Fin (n * (K + (p + q)))) (ZMod 2))
    (hH : key.publicCode.IsParityCheckMatrix H)
    (mr : Fin K → ZMod 2) (e : Fin (n * (K + (p + q))) → ZMod 2) :
    Cslib.Code.syndrome H (encryptWithError key mr e) = Cslib.Code.syndrome H e := by
  rw [Cslib.Code.syndrome_eq, Cslib.Code.syndrome_eq, encryptWithError_eq, Matrix.mulVec_add]
  have hc0 : H *ᵥ encryptCodeword key mr = 0 :=
    (TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hH _).mp
      (encryptCodeword_mem_publicCode key mr)
  rw [hc0, zero_add]

end SyndromeDecoding

/-! ### Section 9: ISD and QISD Complexity Analysis (Equations (38)–(41)) -/

section ISDComplexity

/-- Classical Information-Set Decoding (ISD) complexity metric `C_ISD(N, K, t)`
(Section 9, Equation (38)): `C(N, K) / (0.29 * C(N - t, K))`. -/
noncomputable def isdComplexity (N K t : ℕ) : ℝ :=
  (N.choose K : ℝ) / ((29 / 100 : ℝ) * ((N - t).choose K : ℝ))

/-- Quantum ISD complexity metric `C_QISD(N, K, t) = √(C_ISD(N, K, t))`
(Section 9, Equation (39)). -/
noncomputable def qisdComplexity (N K t : ℕ) : ℝ :=
  Real.sqrt (isdComplexity N K t)

/-- `C_ISD(N, K, t)` is strictly positive whenever `K + t ≤ N`. -/
theorem isdComplexity_pos {N K t : ℕ} (h : K + t ≤ N) :
    0 < isdComplexity N K t := by
  unfold isdComplexity
  have h1 : 0 < N.choose K := Nat.choose_pos (by omega)
  have h2 : 0 < (N - t).choose K := Nat.choose_pos (by omega)
  positivity

/-- Quadratic relationship between quantum and classical ISD complexity (Equations (38)–(39)):
`C_QISD(N, K, t)^2 = C_ISD(N, K, t)`. -/
theorem qisdComplexity_sq {N K t : ℕ} (h : K + t ≤ N) :
    qisdComplexity N K t ^ 2 = isdComplexity N K t :=
  Real.sq_sqrt (le_of_lt (isdComplexity_pos h))

/-- Telescoping product identity for binomial ratios:
`C(N, K) / C(N - t, K) = ∏_{i=0}^{t - 1} (N - i) / (N - K - i)` whenever `K + t ≤ N`. -/
theorem choose_div_choose_sub_eq_prod {N K t : ℕ} (h : K + t ≤ N) :
    (N.choose K : ℝ) / ((N - t).choose K : ℝ) =
      ∏ i ∈ Finset.range t, ((N - i : ℕ) : ℝ) / ((N - K - i : ℕ) : ℝ) := by
  induction t with
  | zero =>
    have hpos : (N.choose K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos (by omega)))
    simp [div_self hpos]
  | succ t ih =>
    have hle : K + t ≤ N := by omega
    rw [Finset.prod_range_succ, ← ih hle]
    have hstep : ((N - t).choose K : ℝ) / ((N - (t + 1)).choose K : ℝ) =
        ((N - t : ℕ) : ℝ) / ((N - K - t : ℕ) : ℝ) := by
      have hm : N - t = (N - (t + 1)) + 1 := by omega
      have hsub : N - K - t = N - (t + 1) + 1 - K := by omega
      have hchoose : (N - (t + 1) + 1).choose K * (N - (t + 1) + 1 - K) =
          (N - (t + 1) + 1) * (N - (t + 1)).choose K := by
        have h1 := Nat.choose_mul_succ_eq (N - (t + 1)) K
        linarith
      have hcast : ((N - t).choose K : ℝ) * ((N - K - t : ℕ) : ℝ) =
          ((N - t : ℕ) : ℝ) * ((N - (t + 1)).choose K : ℝ) := by
        rw [hm, hsub]
        exact_mod_cast hchoose
      have hd1 : ((N - (t + 1)).choose K : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos (by omega)))
      have hd2 : ((N - K - t : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by omega)
      rw [div_eq_div_iff hd1 hd2]
      exact hcast
    have hpos1 : ((N - t).choose K : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos (by omega)))
    calc
      (N.choose K : ℝ) / ((N - (t + 1)).choose K : ℝ)
          = ((N.choose K : ℝ) / ((N - t).choose K : ℝ)) *
              (((N - t).choose K : ℝ) / ((N - (t + 1)).choose K : ℝ)) := by
            field_simp [hpos1]
      _ = ((N.choose K : ℝ) / ((N - t).choose K : ℝ)) *
            (((N - t : ℕ) : ℝ) / ((N - K - t : ℕ) : ℝ)) := by rw [hstep]

/-- Exact product form of `isdComplexity` (Equation (38)). -/
theorem isdComplexity_eq_prod {N K t : ℕ} (h : K + t ≤ N) :
    isdComplexity N K t =
      (100 / 29 : ℝ) * ∏ i ∈ Finset.range t, ((N - i : ℕ) : ℝ) / ((N - K - i : ℕ) : ℝ) := by
  unfold isdComplexity
  rw [← choose_div_choose_sub_eq_prod h]
  ring

/-- Helper: a nonempty finite product of reals strictly greater than `1` is strictly greater than
`1`. -/
private theorem one_lt_prod_of_one_lt {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hne : s.Nonempty) (hf : ∀ i ∈ s, 1 < f i) : 1 < ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 : 1 < f a := hf a (Finset.mem_insert_self a s)
    by_cases hs : s.Nonempty
    · have hs1 : 1 < ∏ i ∈ s, f i := ih hs (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.prod_empty, mul_one]
      exact ha1

/-- `isdComplexity` is strictly increasing in the error weight `t` when `1 ≤ K`
(Section 9, Equation (38)). -/
theorem isdComplexity_strictMono_t {N K t₁ t₂ : ℕ} (hK : 1 ≤ K) (h12 : t₁ < t₂)
    (hN : K + t₂ ≤ N) :
    isdComplexity N K t₁ < isdComplexity N K t₂ := by
  rw [isdComplexity_eq_prod (by omega), isdComplexity_eq_prod hN]
  apply mul_lt_mul_of_pos_left _ (by norm_num : (0 : ℝ) < 100 / 29)
  have hsplit :
      (∏ i ∈ Finset.range t₂, ((N - i : ℕ) : ℝ) / ((N - K - i : ℕ) : ℝ)) =
      (∏ i ∈ Finset.range t₁, ((N - i : ℕ) : ℝ) / ((N - K - i : ℕ) : ℝ)) *
      ∏ i ∈ Finset.Ico t₁ t₂, ((N - i : ℕ) : ℝ) / ((N - K - i : ℕ) : ℝ) := by
    have hunion : Finset.range t₂ = Finset.range t₁ ∪ Finset.Ico t₁ t₂ := by
      ext i
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    rw [hunion, Finset.prod_union]
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [Finset.mem_range] at hi1
    rw [Finset.mem_Ico] at hi2
    omega
  rw [hsplit]
  have hp1 : 0 < ∏ i ∈ Finset.range t₁, ((N - i : ℕ) : ℝ) / ((N - K - i : ℕ) : ℝ) := by
    apply Finset.prod_pos
    intro i hi
    rw [Finset.mem_range] at hi
    have hnum : (0 : ℝ) < ((N - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden : (0 : ℝ) < ((N - K - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_pos hnum hden
  have hgt1 : 1 < ∏ i ∈ Finset.Ico t₁ t₂, ((N - i : ℕ) : ℝ) / ((N - K - i : ℕ) : ℝ) := by
    refine one_lt_prod_of_one_lt (Finset.nonempty_Ico.mpr h12) ?_
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hden : (0 : ℝ) < ((N - K - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [one_lt_div hden]
    exact_mod_cast (by omega : N - K - i < N - i)
  calc
    (∏ i ∈ Finset.range t₁, ((N - i : ℕ) : ℝ) / ((N - K - i : ℕ) : ℝ))
        = (∏ i ∈ Finset.range t₁, ((N - i : ℕ) : ℝ) / ((N - K - i : ℕ) : ℝ)) * 1 :=
          (mul_one _).symm
    _ < (∏ i ∈ Finset.range t₁, ((N - i : ℕ) : ℝ) / ((N - K - i : ℕ) : ℝ)) *
          ∏ i ∈ Finset.Ico t₁ t₂, ((N - i : ℕ) : ℝ) / ((N - K - i : ℕ) : ℝ) :=
        mul_lt_mul_of_pos_left hgt1 hp1

/-- Helper: finite product monotonicity for nonnegative real functions. -/
private theorem prod_le_prod_of_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hgs : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfga hgs hfs (le_trans hfa hfga)

/-- Elementary quadratic-accuracy pairwise block bound for the ISD product on an even block
`[start, start + 2 * m)`: pairing `start + j` with `start + 2 * m - 1 - j` exploits the convexity
of `log((N - x) / (N - K - x))` purely algebraically. -/
private theorem prod_Ico_pair_bounds {N K start m : ℕ} (hK : 1 ≤ K) (hN : K + start + 2 * m ≤ N)
    (hm : 1 ≤ m) :
    let A : ℝ := (2 * N - (2 * start + 2 * m - 1) : ℕ)
    let B : ℝ := (2 * (N - K) - (2 * start + 2 * m - 1) : ℕ)
    let maxOff : ℝ := (2 * m - 1 : ℕ)
    ((A ^ 2 - 1) / (B ^ 2 - 1)) ^ m ≤
      ∏ i ∈ Finset.Ico start (start + 2 * m), ((N - i : ℕ) : ℝ) / ((N - K - i : ℕ) : ℝ) ∧
    (∏ i ∈ Finset.Ico start (start + 2 * m), ((N - i : ℕ) : ℝ) / ((N - K - i : ℕ) : ℝ)) ≤
      ((A ^ 2 - maxOff ^ 2) / (B ^ 2 - maxOff ^ 2)) ^ m := by
  intro A B maxOff
  let f : ℕ → ℝ := fun i ↦ ((N - i : ℕ) : ℝ) / ((N - K - i : ℕ) : ℝ)
  have hpair :
      (∏ i ∈ Finset.Ico start (start + 2 * m), f i) =
      ∏ j ∈ Finset.range m, (f (start + j) * f (start + 2 * m - 1 - j)) := by
    have hsplit : Finset.Ico start (start + 2 * m) =
        Finset.Ico start (start + m) ∪ Finset.Ico (start + m) (start + 2 * m) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_union]
      omega
    rw [hsplit, Finset.prod_union (by
      rw [Finset.disjoint_left]
      intro i h1 h2
      rw [Finset.mem_Ico] at h1 h2
      omega)]
    have hp1 : ∏ i ∈ Finset.Ico start (start + m), f i =
        ∏ j ∈ Finset.range m, f (start + j) := by
      refine Finset.prod_bij (fun i _ ↦ i - start) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega
      · intro a ha b hb hab; rw [Finset.mem_Ico] at ha hb; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨start + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi; rw [Finset.mem_Ico] at hi; congr 1; omega
    have hp2 : ∏ i ∈ Finset.Ico (start + m) (start + 2 * m), f i =
        ∏ j ∈ Finset.range m, f (start + 2 * m - 1 - j) := by
      refine Finset.prod_bij (fun i _ ↦ start + 2 * m - 1 - i) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega
      · intro a ha b hb hab; rw [Finset.mem_Ico] at ha hb; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨start + 2 * m - 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi; rw [Finset.mem_Ico] at hi; congr 1; omega
    rw [hp1, hp2, ← Finset.prod_mul_distrib]
  rw [hpair]
  have hBgt : maxOff < B := by
    dsimp [B, maxOff]
    exact_mod_cast (by omega : 2 * m - 1 < 2 * (N - K) - (2 * start + 2 * m - 1))
  have hAgtB : B < A := by
    dsimp [A, B]
    exact_mod_cast (by omega :
      2 * (N - K) - (2 * start + 2 * m - 1) < 2 * N - (2 * start + 2 * m - 1))
  have hmaxGe1 : (1 : ℝ) ≤ maxOff := by
    dsimp [maxOff]
    exact_mod_cast (by omega : 1 ≤ 2 * m - 1)
  have hA2B2 : 0 ≤ A ^ 2 - B ^ 2 := by nlinarith
  have hterm : ∀ j ∈ Finset.range m,
      (A ^ 2 - 1) / (B ^ 2 - 1) ≤ f (start + j) * f (start + 2 * m - 1 - j) ∧
      f (start + j) * f (start + 2 * m - 1 - j) ≤
        (A ^ 2 - maxOff ^ 2) / (B ^ 2 - maxOff ^ 2) := by
    intro j hj
    rw [Finset.mem_range] at hj
    let d : ℝ := (2 * m - 1 - 2 * j : ℕ)
    have hd1 : (1 : ℝ) ≤ d := by
      dsimp [d]
      exact_mod_cast (by omega : 1 ≤ 2 * m - 1 - 2 * j)
    have hdMax : d ≤ maxOff := by
      dsimp [d, maxOff]
      exact_mod_cast (by omega : 2 * m - 1 - 2 * j ≤ 2 * m - 1)
    have hnum1 : 2 * ((N - (start + j) : ℕ) : ℝ) = A + d := by
      dsimp [A, d]
      have hnat : 2 * (N - (start + j)) =
          (2 * N - (2 * start + 2 * m - 1)) + (2 * m - 1 - 2 * j) := by omega
      exact_mod_cast hnat
    have hnum2 : 2 * ((N - (start + 2 * m - 1 - j) : ℕ) : ℝ) = A - d := by
      dsimp [A, d]
      have hnat : 2 * (N - (start + 2 * m - 1 - j)) + (2 * m - 1 - 2 * j) =
          2 * N - (2 * start + 2 * m - 1) := by omega
      have hcast : 2 * ((N - (start + 2 * m - 1 - j) : ℕ) : ℝ) +
          ((2 * m - 1 - 2 * j : ℕ) : ℝ) = ((2 * N - (2 * start + 2 * m - 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hden1 : 2 * ((N - K - (start + j) : ℕ) : ℝ) = B + d := by
      dsimp [B, d]
      have hnat : 2 * (N - K - (start + j)) =
          (2 * (N - K) - (2 * start + 2 * m - 1)) + (2 * m - 1 - 2 * j) := by omega
      exact_mod_cast hnat
    have hden2 : 2 * ((N - K - (start + 2 * m - 1 - j) : ℕ) : ℝ) = B - d := by
      dsimp [B, d]
      have hnat : 2 * (N - K - (start + 2 * m - 1 - j)) + (2 * m - 1 - 2 * j) =
          2 * (N - K) - (2 * start + 2 * m - 1) := by omega
      have hcast : 2 * ((N - K - (start + 2 * m - 1 - j) : ℕ) : ℝ) +
          ((2 * m - 1 - 2 * j : ℕ) : ℝ) =
          ((2 * (N - K) - (2 * start + 2 * m - 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hBd : 0 < B ^ 2 - d ^ 2 := by nlinarith
    have hB1 : 0 < B ^ 2 - 1 := by nlinarith
    have hBmax : 0 < B ^ 2 - maxOff ^ 2 := by nlinarith
    have hfeq : f (start + j) * f (start + 2 * m - 1 - j) = (A ^ 2 - d ^ 2) / (B ^ 2 - d ^ 2) := by
      dsimp [f]
      have hd1ne : ((N - K - (start + j) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hd2ne : ((N - K - (start + 2 * m - 1 - j) : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by omega)
      have hnumProd : 4 * (((N - (start + j) : ℕ) : ℝ) *
          ((N - (start + 2 * m - 1 - j) : ℕ) : ℝ)) = A ^ 2 - d ^ 2 := by
        linear_combination (A - d) * hnum1 + 2 * ((N - (start + j) : ℕ) : ℝ) * hnum2
      have hdenProd : 4 * (((N - K - (start + j) : ℕ) : ℝ) *
          ((N - K - (start + 2 * m - 1 - j) : ℕ) : ℝ)) = B ^ 2 - d ^ 2 := by
        linear_combination (B - d) * hden1 + 2 * ((N - K - (start + j) : ℕ) : ℝ) * hden2
      rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hd1ne hd2ne) (ne_of_gt hBd)]
      linear_combination (1 / 4 : ℝ) * ((B ^ 2 - d ^ 2) * hnumProd - (A ^ 2 - d ^ 2) * hdenProd)
    rw [hfeq]
    have hd1sq : 0 ≤ d ^ 2 - 1 := by nlinarith
    have hdMaxSq : 0 ≤ maxOff ^ 2 - d ^ 2 := by nlinarith
    constructor
    · rw [div_le_div_iff₀ hB1 hBd]
      have hprod : 0 ≤ (d ^ 2 - 1) * (A ^ 2 - B ^ 2) := mul_nonneg hd1sq hA2B2
      linarith
    · rw [div_le_div_iff₀ hBd hBmax]
      have hprod : 0 ≤ (maxOff ^ 2 - d ^ 2) * (A ^ 2 - B ^ 2) := mul_nonneg hdMaxSq hA2B2
      linarith
  have hloNonneg : 0 ≤ (A ^ 2 - 1) / (B ^ 2 - 1) := by
    have h1 : 0 < B ^ 2 - 1 := by nlinarith
    have h2 : 0 ≤ A ^ 2 - 1 := by nlinarith
    exact div_nonneg h2 (le_of_lt h1)
  have hfNonneg : ∀ j ∈ Finset.range m, 0 ≤ f (start + j) * f (start + 2 * m - 1 - j) := by
    intro j hj
    exact le_trans hloNonneg (hterm j hj).1
  constructor
  · have h := prod_le_prod_of_nonneg (s := Finset.range m)
      (f := fun _ ↦ (A ^ 2 - 1) / (B ^ 2 - 1))
      (g := fun j ↦ f (start + j) * f (start + 2 * m - 1 - j))
      (fun _ _ ↦ hloNonneg) (fun j hj ↦ (hterm j hj).1)
    rw [Finset.prod_const, Finset.card_range] at h
    exact h
  · have h := prod_le_prod_of_nonneg (s := Finset.range m)
      (f := fun j ↦ f (start + j) * f (start + 2 * m - 1 - j))
      (g := fun _ ↦ (A ^ 2 - maxOff ^ 2) / (B ^ 2 - maxOff ^ 2))
      hfNonneg (fun j hj ↦ (hterm j hj).2)
    rw [Finset.prod_const, Finset.card_range] at h
    exact h

/-- Helper: split a product over `Finset.range (2 * L)` into two blocks `[0, L)` and `[L, 2 * L)`.
-/
private theorem prod_range_two_blocks (L : ℕ) (f : ℕ → ℝ) :
    (∏ i ∈ Finset.range (2 * L), f i) =
      (∏ i ∈ Finset.Ico 0 L, f i) * ∏ i ∈ Finset.Ico L (2 * L), f i := by
  have h : Finset.range (2 * L) = Finset.Ico 0 L ∪ Finset.Ico L (2 * L) := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  rw [h, Finset.prod_union (by
    rw [Finset.disjoint_left]; intro i h1 h2
    rw [Finset.mem_Ico] at h1 h2; omega)]

/-- Helper: split a product over `Finset.range (4 * L)` into four blocks of length `L`. -/
private theorem prod_range_four_blocks (L : ℕ) (f : ℕ → ℝ) :
    (∏ i ∈ Finset.range (4 * L), f i) =
      ((∏ i ∈ Finset.Ico 0 L, f i) * ∏ i ∈ Finset.Ico L (2 * L), f i) *
      ((∏ i ∈ Finset.Ico (2 * L) (3 * L), f i) * ∏ i ∈ Finset.Ico (3 * L) (4 * L), f i) := by
  have h02 : Finset.Ico 0 (2 * L) = Finset.Ico 0 L ∪ Finset.Ico L (2 * L) := by
    ext i; simp only [Finset.mem_union, Finset.mem_Ico]; omega
  have h24 : Finset.Ico (2 * L) (4 * L) =
      Finset.Ico (2 * L) (3 * L) ∪ Finset.Ico (3 * L) (4 * L) := by
    ext i; simp only [Finset.mem_union, Finset.mem_Ico]; omega
  have h04 : Finset.range (4 * L) = Finset.Ico 0 (2 * L) ∪ Finset.Ico (2 * L) (4 * L) := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hd02 : Disjoint (Finset.Ico 0 L) (Finset.Ico L (2 * L)) := by
    rw [Finset.disjoint_left]; intro i h1 h2; rw [Finset.mem_Ico] at h1 h2; omega
  have hd24 : Disjoint (Finset.Ico (2 * L) (3 * L)) (Finset.Ico (3 * L) (4 * L)) := by
    rw [Finset.disjoint_left]; intro i h1 h2; rw [Finset.mem_Ico] at h1 h2; omega
  have hd04 : Disjoint (Finset.Ico 0 (2 * L)) (Finset.Ico (2 * L) (4 * L)) := by
    rw [Finset.disjoint_left]; intro i h1 h2; rw [Finset.mem_Ico] at h1 h2; omega
  rw [h04, Finset.prod_union hd04, h02, h24, Finset.prod_union hd02, Finset.prod_union hd24]

/-- Certified classical ISD complexity bounds for the Classic McEliece Goppa `(4096, 3556, 45)`
code (Section 9, Equation (40)): `7.05 × 10^{40} < C_ISD < 7.12 × 10^{40}`. -/
theorem isdComplexity_goppa_4096_bounds :
    (705 / 100 : ℝ) * 10 ^ 40 < isdComplexity 4096 3556 45 ∧
      isdComplexity 4096 3556 45 < (712 / 100 : ℝ) * 10 ^ 40 := by
  rw [isdComplexity_eq_prod (by omega : 3556 + 45 ≤ 4096)]
  let f : ℕ → ℝ := fun i ↦ ((4096 - i : ℕ) : ℝ) / ((4096 - 3556 - i : ℕ) : ℝ)
  have hsplit : ∏ i ∈ Finset.range 45, f i =
      ((∏ i ∈ Finset.Ico 0 22, f i) * ∏ i ∈ Finset.Ico 22 44, f i) * f 44 := by
    rw [Finset.prod_range_succ, prod_range_two_blocks 22 f]
  rw [hsplit]
  have hb0 := prod_Ico_pair_bounds (N := 4096) (K := 3556) (start := 0) (m := 11)
    (by omega) (by omega) (by omega)
  have hb1 := prod_Ico_pair_bounds (N := 4096) (K := 3556) (start := 22) (m := 11)
    (by omega) (by omega) (by omega)
  have hb0Lo : (33292 / 10000 : ℝ) * 10 ^ 19 < ∏ i ∈ Finset.Ico 0 22, f i :=
    lt_of_lt_of_le (by norm_num) hb0.1
  have hb0Hi : ∏ i ∈ Finset.Ico 0 22, f i < (3344 / 1000 : ℝ) * 10 ^ 19 :=
    lt_of_le_of_lt hb0.2 (by norm_num)
  have hb1Lo : (75199 / 10000 : ℝ) * 10 ^ 19 < ∏ i ∈ Finset.Ico 22 44, f i :=
    lt_of_lt_of_le (by norm_num) hb1.1
  have hb1Hi : ∏ i ∈ Finset.Ico 22 44, f i < (7555 / 1000 : ℝ) * 10 ^ 19 :=
    lt_of_le_of_lt hb1.2 (by norm_num)
  have hf44 : f 44 = (4052 : ℝ) / 496 := by norm_num [f]
  have hprodLo := mul_lt_mul'' hb0Lo hb1Lo (by positivity) (by positivity)
  have hprodHi := mul_lt_mul'' hb0Hi hb1Hi (by positivity) (by positivity)
  have h40 : (10 : ℝ) ^ 40 = 100 * ((10 : ℝ) ^ 19 * (10 : ℝ) ^ 19) := by
    rw [show (40 : ℕ) = 2 + (19 + 19) by rfl, pow_add, pow_add]
    norm_num
  have h38pos : (0 : ℝ) < (10 : ℝ) ^ 19 * (10 : ℝ) ^ 19 := by positivity
  rw [hf44, h40]
  constructor
  · have hcoeff : (705 / 100 : ℝ) * 100 <
        (100 / 29 : ℝ) * ((33292 / 10000 : ℝ) * (75199 / 10000) * (4052 / 496)) := by norm_num
    have hmul : (100 / 29 : ℝ) * (((33292 / 10000 : ℝ) * 10 ^ 19 * ((75199 / 10000) * 10 ^ 19)) *
        (4052 / 496)) <
        (100 / 29 : ℝ) * (((∏ i ∈ Finset.Ico 0 22, f i) * ∏ i ∈ Finset.Ico 22 44, f i) *
          (4052 / 496)) :=
      mul_lt_mul_of_pos_left
        (mul_lt_mul_of_pos_right hprodLo (by norm_num)) (by norm_num)
    have hrew : (100 / 29 : ℝ) * (((33292 / 10000 : ℝ) * 10 ^ 19 * ((75199 / 10000) * 10 ^ 19)) *
        (4052 / 496)) =
        ((100 / 29 : ℝ) * ((33292 / 10000 : ℝ) * (75199 / 10000) * (4052 / 496))) *
          ((10 : ℝ) ^ 19 * (10 : ℝ) ^ 19) := by ring
    rw [hrew] at hmul
    calc
      (705 / 100 : ℝ) * (100 * ((10 : ℝ) ^ 19 * (10 : ℝ) ^ 19))
          = ((705 / 100 : ℝ) * 100) * ((10 : ℝ) ^ 19 * (10 : ℝ) ^ 19) := by ring
      _ < ((100 / 29 : ℝ) * ((33292 / 10000 : ℝ) * (75199 / 10000) * (4052 / 496))) *
            ((10 : ℝ) ^ 19 * (10 : ℝ) ^ 19) := mul_lt_mul_of_pos_right hcoeff h38pos
      _ < _ := hmul
  · have hcoeff :
        (100 / 29 : ℝ) * ((3344 / 1000 : ℝ) * (7555 / 1000) * (4052 / 496)) <
        (712 / 100 : ℝ) * 100 := by norm_num
    have hmul :
        (100 / 29 : ℝ) * (((∏ i ∈ Finset.Ico 0 22, f i) * ∏ i ∈ Finset.Ico 22 44, f i) *
          (4052 / 496)) <
        (100 / 29 : ℝ) * (((3344 / 1000 : ℝ) * 10 ^ 19 * ((7555 / 1000) * 10 ^ 19)) *
          (4052 / 496)) :=
      mul_lt_mul_of_pos_left
        (mul_lt_mul_of_pos_right hprodHi (by norm_num)) (by norm_num)
    have hrew : (100 / 29 : ℝ) * (((3344 / 1000 : ℝ) * 10 ^ 19 * ((7555 / 1000) * 10 ^ 19)) *
        (4052 / 496)) =
        ((100 / 29 : ℝ) * ((3344 / 1000 : ℝ) * (7555 / 1000) * (4052 / 496))) *
          ((10 : ℝ) ^ 19 * (10 : ℝ) ^ 19) := by ring
    rw [hrew] at hmul
    calc
      _ < ((100 / 29 : ℝ) * ((3344 / 1000 : ℝ) * (7555 / 1000) * (4052 / 496))) *
            ((10 : ℝ) ^ 19 * (10 : ℝ) ^ 19) := hmul
      _ < ((712 / 100 : ℝ) * 100) * ((10 : ℝ) ^ 19 * (10 : ℝ) ^ 19) :=
            mul_lt_mul_of_pos_right hcoeff h38pos
      _ = (712 / 100 : ℝ) * (100 * ((10 : ℝ) ^ 19 * (10 : ℝ) ^ 19)) := by ring

/-- Certified classical ISD complexity bounds for the rate-`1/2` MCC `(5600, 2600, 392)` code
(Section 9, Equation (41)): `2.05 × 10^{112} < C_ISD < 2.15 × 10^{112}`. -/
theorem isdComplexity_mcc_5600_bounds :
    (205 / 100 : ℝ) * 10 ^ 112 < isdComplexity 5600 2600 392 ∧
      isdComplexity 5600 2600 392 < (215 / 100 : ℝ) * 10 ^ 112 := by
  rw [isdComplexity_eq_prod (by omega : 2600 + 392 ≤ 5600)]
  let f : ℕ → ℝ := fun i ↦ ((5600 - i : ℕ) : ℝ) / ((5600 - 2600 - i : ℕ) : ℝ)
  have hsplit := prod_range_four_blocks 98 f
  rw [show (4 * 98 : ℕ) = 392 by rfl] at hsplit
  rw [hsplit]
  have hb0 := prod_Ico_pair_bounds (N := 5600) (K := 2600) (start := 0) (m := 49)
    (by omega) (by omega) (by omega)
  have hb1 := prod_Ico_pair_bounds (N := 5600) (K := 2600) (start := 98) (m := 49)
    (by omega) (by omega) (by omega)
  have hb2 := prod_Ico_pair_bounds (N := 5600) (K := 2600) (start := 196) (m := 49)
    (by omega) (by omega) (by omega)
  have hb3 := prod_Ico_pair_bounds (N := 5600) (K := 2600) (start := 294) (m := 49)
    (by omega) (by omega) (by omega)
  have hpow49 : ∀ (x c : ℝ), (0 : ℝ) ≤ c → c ≤ x ^ 7 → c ^ 7 ≤ x ^ 49 := by
    intro x c hc hcx
    rw [show (49 : ℕ) = 7 * 7 by rfl, pow_mul]
    exact pow_le_pow_left₀ hc hcx 7
  have hpow49' : ∀ (x c : ℝ), (0 : ℝ) ≤ x → x ^ 7 ≤ c → x ^ 49 ≤ c ^ 7 := by
    intro x c hx hxc
    rw [show (49 : ℕ) = 7 * 7 by rfl, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hx 7) hxc 7
  have hb0Lo : (772 / 1000 : ℝ) * 10 ^ 27 < ∏ i ∈ Finset.Ico 0 98, f i := by
    refine lt_of_lt_of_le (b := ((346829 / 50 : ℝ) ^ 7)) (by norm_num) ?_
    exact le_trans (hpow49 _ _ (by norm_num) (by norm_num)) hb0.1
  have hb0Hi : ∏ i ∈ Finset.Ico 0 98, f i < (7801 / 10000 : ℝ) * 10 ^ 27 := by
    refine lt_of_le_of_lt (b := ((6946 : ℝ) ^ 7)) ?_ (by norm_num)
    exact le_trans hb0.2 (hpow49' _ _ (by norm_num) (by norm_num))
  have hb1Lo : (369 / 100 : ℝ) * 10 ^ 27 < ∏ i ∈ Finset.Ico 98 196, f i := by
    refine lt_of_lt_of_le (b := ((867289 / 100 : ℝ) ^ 7)) (by norm_num) ?_
    exact le_trans (hpow49 _ _ (by norm_num) (by norm_num)) hb1.1
  have hb1Hi : ∏ i ∈ Finset.Ico 98 196, f i < (37293 / 10000 : ℝ) * 10 ^ 27 := by
    refine lt_of_le_of_lt (b := ((173713 / 20 : ℝ) ^ 7)) ?_ (by norm_num)
    exact le_trans hb1.2 (hpow49' _ _ (by norm_num) (by norm_num))
  have hb2Lo : (1917 / 100 : ℝ) * 10 ^ 27 < ∏ i ∈ Finset.Ico 196 294, f i := by
    refine lt_of_lt_of_le (b := ((548737 / 50 : ℝ) ^ 7)) (by norm_num) ?_
    exact le_trans (hpow49 _ _ (by norm_num) (by norm_num)) hb2.1
  have hb2Hi : ∏ i ∈ Finset.Ico 196 294, f i < (19392 / 1000 : ℝ) * 10 ^ 27 := by
    refine lt_of_le_of_lt (b := ((1099227 / 100 : ℝ) ^ 7)) ?_ (by norm_num)
    exact le_trans hb2.2 (hpow49' _ _ (by norm_num) (by norm_num))
  have hb3Lo : (1091 / 10 : ℝ) * 10 ^ 27 < ∏ i ∈ Finset.Ico 294 392, f i := by
    refine lt_of_lt_of_le (b := ((1406967 / 100 : ℝ) ^ 7)) (by norm_num) ?_
    exact le_trans (hpow49 _ _ (by norm_num) (by norm_num)) hb3.1
  have hb3Hi : ∏ i ∈ Finset.Ico 294 392, f i < (11048 / 100 : ℝ) * 10 ^ 27 := by
    refine lt_of_le_of_lt (b := ((1409413 / 100 : ℝ) ^ 7)) ?_ (by norm_num)
    exact le_trans hb3.2 (hpow49' _ _ (by norm_num) (by norm_num))
  have h01Lo := mul_lt_mul'' hb0Lo hb1Lo (by positivity) (by positivity)
  have h23Lo := mul_lt_mul'' hb2Lo hb3Lo (by positivity) (by positivity)
  have hallLo := mul_lt_mul'' h01Lo h23Lo (by positivity) (by positivity)
  have h01Hi := mul_lt_mul'' hb0Hi hb1Hi (by positivity) (by positivity)
  have h23Hi := mul_lt_mul'' hb2Hi hb3Hi (by positivity) (by positivity)
  have hallHi := mul_lt_mul'' h01Hi h23Hi (by positivity) (by positivity)
  have hpow112 : (10 : ℝ) ^ 112 = (10000 : ℝ) * (10 : ℝ) ^ 108 := by
    rw [show (112 : ℕ) = 4 + 108 by rfl, pow_add]
    norm_num
  have h108 : ((10 : ℝ) ^ 27 * (10 : ℝ) ^ 27) * ((10 : ℝ) ^ 27 * (10 : ℝ) ^ 27) =
      (10 : ℝ) ^ 108 := by
    rw [← pow_add, ← pow_add]
  have h108pos : (0 : ℝ) < (10 : ℝ) ^ 108 := by positivity
  constructor
  · rw [hpow112]
    have hcoeff : (205 / 100 : ℝ) * 10000 <
        (100 / 29 : ℝ) * ((772 / 1000 : ℝ) * (369 / 100) * ((1917 / 100) * (1091 / 10))) := by
      norm_num
    have hmul := mul_lt_mul_of_pos_left hallLo (by norm_num : (0 : ℝ) < 100 / 29)
    have hrew :
        (100 / 29 : ℝ) *
          (((772 / 1000 : ℝ) * 10 ^ 27 * ((369 / 100) * 10 ^ 27)) *
            ((1917 / 100) * 10 ^ 27 * ((1091 / 10) * 10 ^ 27))) =
        ((100 / 29 : ℝ) * ((772 / 1000 : ℝ) * (369 / 100) * ((1917 / 100) * (1091 / 10)))) *
          (10 : ℝ) ^ 108 := by
      rw [← h108]
      ring
    rw [hrew] at hmul
    calc
      (205 / 100 : ℝ) * (10000 * (10 : ℝ) ^ 108)
          = ((205 / 100 : ℝ) * 10000) * (10 : ℝ) ^ 108 := by ring
      _ < ((100 / 29 : ℝ) * ((772 / 1000 : ℝ) * (369 / 100) * ((1917 / 100) * (1091 / 10)))) *
            (10 : ℝ) ^ 108 := mul_lt_mul_of_pos_right hcoeff h108pos
      _ < _ := hmul
  · rw [hpow112]
    have hcoeff :
        (100 / 29 : ℝ) *
          ((7801 / 10000 : ℝ) * (37293 / 10000) * ((19392 / 1000) * (11048 / 100))) <
        (215 / 100 : ℝ) * 10000 := by
      norm_num
    have hmul := mul_lt_mul_of_pos_left hallHi (by norm_num : (0 : ℝ) < 100 / 29)
    have hrew :
        (100 / 29 : ℝ) *
          (((7801 / 10000 : ℝ) * 10 ^ 27 * ((37293 / 10000) * 10 ^ 27)) *
            ((19392 / 1000) * 10 ^ 27 * ((11048 / 100) * 10 ^ 27))) =
        ((100 / 29 : ℝ) *
          ((7801 / 10000 : ℝ) * (37293 / 10000) * ((19392 / 1000) * (11048 / 100)))) *
          (10 : ℝ) ^ 108 := by
      rw [← h108]
      ring
    rw [hrew] at hmul
    calc
      _ < ((100 / 29 : ℝ) *
            ((7801 / 10000 : ℝ) * (37293 / 10000) * ((19392 / 1000) * (11048 / 100)))) *
            (10 : ℝ) ^ 108 := hmul
      _ < ((215 / 100 : ℝ) * 10000) * (10 : ℝ) ^ 108 := mul_lt_mul_of_pos_right hcoeff h108pos
      _ = (215 / 100 : ℝ) * (10000 * (10 : ℝ) ^ 108) := by ring

/-- Certified classical and quantum ISD security-margin ratios comparing MCC `(5600, 2600, 392)`
against Goppa `(4096, 3556, 45)` (Section 9, Equations (40)–(41) and line 753).
The true ratio exceeds `2^{237}` (hence `> 2^{204} > 2^{200}`) classically and `2^{118}`
(hence `> 2^{102} > 2^{100}`) quantumly; see `README.md` `## Formalization Notes` regarding the
exponent-subtraction slip in line 753. -/
theorem isdComplexity_ratio_5600_gt :
    (2 : ℝ) ^ 237 < isdComplexity 5600 2600 392 / isdComplexity 4096 3556 45 ∧
      (2 : ℝ) ^ 118 < qisdComplexity 5600 2600 392 / qisdComplexity 4096 3556 45 := by
  have hg := isdComplexity_goppa_4096_bounds
  have hm := isdComplexity_mcc_5600_bounds
  have hgPos : 0 < isdComplexity 4096 3556 45 := isdComplexity_pos (by omega)
  have h237 : (2 : ℝ) ^ 237 * ((712 / 100 : ℝ) * 10 ^ 40) < (205 / 100 : ℝ) * 10 ^ 112 := by
    have hpow : (2 : ℝ) ^ 237 * (712 / 100 : ℝ) < (205 / 100 : ℝ) * 10 ^ 72 := by norm_num
    have h112 : (10 : ℝ) ^ 112 = (10 : ℝ) ^ 72 * (10 : ℝ) ^ 40 := by
      rw [show (112 : ℕ) = 72 + 40 by rfl, pow_add]
    rw [h112]
    have h40 : (0 : ℝ) < (10 : ℝ) ^ 40 := by positivity
    nlinarith
  have hclass : (2 : ℝ) ^ 237 < isdComplexity 5600 2600 392 / isdComplexity 4096 3556 45 := by
    rw [lt_div_iff₀ hgPos]
    calc
      (2 : ℝ) ^ 237 * isdComplexity 4096 3556 45
          < (2 : ℝ) ^ 237 * ((712 / 100 : ℝ) * 10 ^ 40) :=
            mul_lt_mul_of_pos_left hg.2 (by positivity)
      _ < (205 / 100 : ℝ) * 10 ^ 112 := h237
      _ < isdComplexity 5600 2600 392 := hm.1
  have hquant : (2 : ℝ) ^ 118 < qisdComplexity 5600 2600 392 / qisdComplexity 4096 3556 45 := by
    have hqPos : 0 < qisdComplexity 4096 3556 45 := Real.sqrt_pos.mpr hgPos
    have hqM : 0 ≤ qisdComplexity 5600 2600 392 := Real.sqrt_nonneg _
    have hsq : ((2 : ℝ) ^ 118) ^ 2 <
        (qisdComplexity 5600 2600 392 / qisdComplexity 4096 3556 45) ^ 2 := by
      rw [div_pow, qisdComplexity_sq (by omega), qisdComplexity_sq (by omega)]
      have h236 : ((2 : ℝ) ^ 118) ^ 2 < (2 : ℝ) ^ 237 := by
        rw [← pow_mul]
        norm_num
      exact lt_trans h236 hclass
    nlinarith [div_nonneg hqM (le_of_lt hqPos)]
  exact ⟨hclass, hquant⟩

/-- Certified classical ISD complexity bounds for the larger parameter pair
Goppa `(8192, 6528, 128)` vs. MCC `(10800, 5000, 648)` (Section 9, lines 755–761), certifying
the claimed security improvement factor of approximately `1.6 × 2^{306}`:
`(153 / 100) * 2^{306} < C_ISD(10800, 5000, 648) / C_ISD(8192, 6528, 128) < (168 / 100) * 2^{306}`.
-/
theorem isdComplexity_ratio_10800_bounds :
    (153 / 100 : ℝ) * (2 : ℝ) ^ 306 <
      isdComplexity 10800 5000 648 / isdComplexity 8192 6528 128 ∧
    isdComplexity 10800 5000 648 / isdComplexity 8192 6528 128 <
      (168 / 100 : ℝ) * (2 : ℝ) ^ 306 := by
  have hgBounds : (766 / 100 : ℝ) * 10 ^ 90 < isdComplexity 8192 6528 128 ∧
      isdComplexity 8192 6528 128 < (787 / 100 : ℝ) * 10 ^ 90 := by
    rw [isdComplexity_eq_prod (by omega : 6528 + 128 ≤ 8192)]
    let fg : ℕ → ℝ := fun i ↦ ((8192 - i : ℕ) : ℝ) / ((8192 - 6528 - i : ℕ) : ℝ)
    have hsplit := prod_range_two_blocks 64 fg
    rw [show (2 * 64 : ℕ) = 128 by rfl] at hsplit
    rw [hsplit]
    have hb0 := prod_Ico_pair_bounds (N := 8192) (K := 6528) (start := 0) (m := 32)
      (by omega) (by omega) (by omega)
    have hb1 := prod_Ico_pair_bounds (N := 8192) (K := 6528) (start := 64) (m := 32)
      (by omega) (by omega) (by omega)
    have hpow32 : ∀ (x c : ℝ), (0 : ℝ) ≤ c → c ≤ x ^ 4 → c ^ 8 ≤ x ^ 32 := by
      intro x c hc hcx
      rw [show (32 : ℕ) = 4 * 8 by rfl, pow_mul]
      exact pow_le_pow_left₀ hc hcx 8
    have hpow32' : ∀ (x c : ℝ), (0 : ℝ) ≤ x → x ^ 4 ≤ c → x ^ 32 ≤ c ^ 8 := by
      intro x c hx hxc
      rw [show (32 : ℕ) = 4 * 8 by rfl, pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg hx 4) hxc 8
    have hb0Lo : (533 / 100 : ℝ) * 10 ^ 44 < ∏ i ∈ Finset.Ico 0 64, fg i := by
      refine lt_of_lt_of_le (b := ((389860 : ℝ) ^ 8)) (by norm_num) ?_
      exact le_trans (hpow32 _ _ (by norm_num) (by norm_num)) hb0.1
    have hb0Hi : ∏ i ∈ Finset.Ico 0 64, fg i < (540 / 100 : ℝ) * 10 ^ 44 := by
      refine lt_of_le_of_lt (b := ((390418 : ℝ) ^ 8)) ?_ (by norm_num)
      exact le_trans hb0.2 (hpow32' _ _ (by norm_num) (by norm_num))
    have hb1Lo : (4168 / 100 : ℝ) * 10 ^ 44 < ∏ i ∈ Finset.Ico 64 128, fg i := by
      refine lt_of_lt_of_le (b := ((504083 : ℝ) ^ 8)) (by norm_num) ?_
      exact le_trans (hpow32 _ _ (by norm_num) (by norm_num)) hb1.1
    have hb1Hi : ∏ i ∈ Finset.Ico 64 128, fg i < (4222 / 100 : ℝ) * 10 ^ 44 := by
      refine lt_of_le_of_lt (b := ((504867 : ℝ) ^ 8)) ?_ (by norm_num)
      exact le_trans hb1.2 (hpow32' _ _ (by norm_num) (by norm_num))
    have hpLo := mul_lt_mul'' hb0Lo hb1Lo (by positivity) (by positivity)
    have hpHi := mul_lt_mul'' hb0Hi hb1Hi (by positivity) (by positivity)
    have h90 : (10 : ℝ) ^ 90 = (100 : ℝ) * ((10 : ℝ) ^ 44 * (10 : ℝ) ^ 44) := by
      rw [show (90 : ℕ) = 2 + (44 + 44) by rfl, pow_add, pow_add]
      norm_num
    have h88pos : (0 : ℝ) < (10 : ℝ) ^ 44 * (10 : ℝ) ^ 44 := by positivity
    constructor
    · rw [h90]
      have hc : (766 / 100 : ℝ) * 100 < (100 / 29 : ℝ) * ((533 / 100 : ℝ) * (4168 / 100)) := by
        norm_num
      have hmul := mul_lt_mul_of_pos_left hpLo (by norm_num : (0 : ℝ) < 100 / 29)
      have hrew : (100 / 29 : ℝ) * ((533 / 100 : ℝ) * 10 ^ 44 * ((4168 / 100) * 10 ^ 44)) =
          ((100 / 29 : ℝ) * ((533 / 100 : ℝ) * (4168 / 100))) *
            ((10 : ℝ) ^ 44 * (10 : ℝ) ^ 44) := by ring
      rw [hrew] at hmul
      calc
        (766 / 100 : ℝ) * (100 * ((10 : ℝ) ^ 44 * (10 : ℝ) ^ 44))
            = ((766 / 100 : ℝ) * 100) * ((10 : ℝ) ^ 44 * (10 : ℝ) ^ 44) := by ring
        _ < ((100 / 29 : ℝ) * ((533 / 100 : ℝ) * (4168 / 100))) *
              ((10 : ℝ) ^ 44 * (10 : ℝ) ^ 44) := mul_lt_mul_of_pos_right hc h88pos
        _ < _ := hmul
    · rw [h90]
      have hc : (100 / 29 : ℝ) * ((540 / 100 : ℝ) * (4222 / 100)) < (787 / 100 : ℝ) * 100 := by
        norm_num
      have hmul := mul_lt_mul_of_pos_left hpHi (by norm_num : (0 : ℝ) < 100 / 29)
      have hrew : (100 / 29 : ℝ) * ((540 / 100 : ℝ) * 10 ^ 44 * ((4222 / 100) * 10 ^ 44)) =
          ((100 / 29 : ℝ) * ((540 / 100 : ℝ) * (4222 / 100))) *
            ((10 : ℝ) ^ 44 * (10 : ℝ) ^ 44) := by ring
      rw [hrew] at hmul
      calc
        _ < ((100 / 29 : ℝ) * ((540 / 100 : ℝ) * (4222 / 100))) *
              ((10 : ℝ) ^ 44 * (10 : ℝ) ^ 44) := hmul
        _ < ((787 / 100 : ℝ) * 100) * ((10 : ℝ) ^ 44 * (10 : ℝ) ^ 44) :=
              mul_lt_mul_of_pos_right hc h88pos
        _ = (787 / 100 : ℝ) * (100 * ((10 : ℝ) ^ 44 * (10 : ℝ) ^ 44)) := by ring
  have hmBounds : (158 / 100 : ℝ) * 10 ^ 183 < isdComplexity 10800 5000 648 ∧
      isdComplexity 10800 5000 648 < (167 / 100 : ℝ) * 10 ^ 183 := by
    rw [isdComplexity_eq_prod (by omega : 5000 + 648 ≤ 10800)]
    let fm : ℕ → ℝ := fun i ↦ ((10800 - i : ℕ) : ℝ) / ((10800 - 5000 - i : ℕ) : ℝ)
    have hsplit := prod_range_four_blocks 162 fm
    rw [show (4 * 162 : ℕ) = 648 by rfl] at hsplit
    rw [hsplit]
    have hb0 := prod_Ico_pair_bounds (N := 10800) (K := 5000) (start := 0) (m := 81)
      (by omega) (by omega) (by omega)
    have hb1 := prod_Ico_pair_bounds (N := 10800) (K := 5000) (start := 162) (m := 81)
      (by omega) (by omega) (by omega)
    have hb2 := prod_Ico_pair_bounds (N := 10800) (K := 5000) (start := 324) (m := 81)
      (by omega) (by omega) (by omega)
    have hb3 := prod_Ico_pair_bounds (N := 10800) (K := 5000) (start := 486) (m := 81)
      (by omega) (by omega) (by omega)
    have hpow81 : ∀ (x c : ℝ), (0 : ℝ) ≤ c → c ≤ x ^ 9 → c ^ 9 ≤ x ^ 81 := by
      intro x c hc hcx
      rw [show (81 : ℕ) = 9 * 9 by rfl, pow_mul]
      exact pow_le_pow_left₀ hc hcx 9
    have hpow81' : ∀ (x c : ℝ), (0 : ℝ) ≤ x → x ^ 9 ≤ c → x ^ 81 ≤ c ^ 9 := by
      intro x c hx hxc
      rw [show (81 : ℕ) = 9 * 9 by rfl, pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg hx 9) hxc 9
    have hb0Lo : (157 / 1000 : ℝ) * 10 ^ 45 < ∏ i ∈ Finset.Ico 0 162, fm i := by
      refine lt_of_lt_of_le (b := ((407067 / 5 : ℝ) ^ 9)) (by norm_num) ?_
      exact le_trans (hpow81 _ _ (by norm_num) (by norm_num)) hb0.1
    have hb0Hi : ∏ i ∈ Finset.Ico 0 162, fm i < (15895 / 100000 : ℝ) * 10 ^ 45 := by
      refine lt_of_le_of_lt (b := ((407587 / 5 : ℝ) ^ 9)) ?_ (by norm_num)
      exact le_trans hb0.2 (hpow81' _ _ (by norm_num) (by norm_num))
    have hb1Lo : (140 / 100 : ℝ) * 10 ^ 45 < ∏ i ∈ Finset.Ico 162 324, fm i := by
      refine lt_of_lt_of_le (b := ((1038171 / 10 : ℝ) ^ 9)) (by norm_num) ?_
      exact le_trans (hpow81 _ _ (by norm_num) (by norm_num)) hb1.1
    have hb1Hi : ∏ i ∈ Finset.Ico 162 324, fm i < (14183 / 10000 : ℝ) * 10 ^ 45 := by
      refine lt_of_le_of_lt (b := ((103959 : ℝ) ^ 9)) ?_ (by norm_num)
      exact le_trans hb1.2 (hpow81' _ _ (by norm_num) (by norm_num))
    have hb2Lo : (1379 / 100 : ℝ) * 10 ^ 45 < ∏ i ∈ Finset.Ico 324 486, fm i := by
      refine lt_of_lt_of_le (b := ((669293 / 5 : ℝ) ^ 9)) (by norm_num) ?_
      exact le_trans (hpow81 _ _ (by norm_num) (by norm_num)) hb2.1
    have hb2Hi : ∏ i ∈ Finset.Ico 324 486, fm i < (13982 / 1000 : ℝ) * 10 ^ 45 := by
      refine lt_of_le_of_lt (b := ((670274 / 5 : ℝ) ^ 9)) ?_ (by norm_num)
      exact le_trans hb2.2 (hpow81' _ _ (by norm_num) (by norm_num))
    have hb3Lo : (1512 / 10 : ℝ) * 10 ^ 45 < ∏ i ∈ Finset.Ico 486 648, fm i := by
      refine lt_of_lt_of_le (b := ((1746527 / 10 : ℝ) ^ 9)) (by norm_num) ?_
      exact le_trans (hpow81 _ _ (by norm_num) (by norm_num)) hb3.1
    have hb3Hi : ∏ i ∈ Finset.Ico 486 648, fm i < (15337 / 100 : ℝ) * 10 ^ 45 := by
      refine lt_of_le_of_lt (b := ((1749277 / 10 : ℝ) ^ 9)) ?_ (by norm_num)
      exact le_trans hb3.2 (hpow81' _ _ (by norm_num) (by norm_num))
    have h01Lo := mul_lt_mul'' hb0Lo hb1Lo (by positivity) (by positivity)
    have h23Lo := mul_lt_mul'' hb2Lo hb3Lo (by positivity) (by positivity)
    have hallLo := mul_lt_mul'' h01Lo h23Lo (by positivity) (by positivity)
    have h01Hi := mul_lt_mul'' hb0Hi hb1Hi (by positivity) (by positivity)
    have h23Hi := mul_lt_mul'' hb2Hi hb3Hi (by positivity) (by positivity)
    have hallHi := mul_lt_mul'' h01Hi h23Hi (by positivity) (by positivity)
    have h183 : (10 : ℝ) ^ 183 = (1000 : ℝ) * (10 : ℝ) ^ 180 := by
      rw [show (183 : ℕ) = 3 + 180 by rfl, pow_add]
      norm_num
    have h180 : ((10 : ℝ) ^ 45 * (10 : ℝ) ^ 45) * ((10 : ℝ) ^ 45 * (10 : ℝ) ^ 45) =
        (10 : ℝ) ^ 180 := by
      rw [← pow_add, ← pow_add]
    have h180pos : (0 : ℝ) < (10 : ℝ) ^ 180 := by positivity
    constructor
    · rw [h183]
      have hcoeff : (158 / 100 : ℝ) * 1000 <
          (100 / 29 : ℝ) * ((157 / 1000 : ℝ) * (140 / 100) * ((1379 / 100) * (1512 / 10))) := by
        norm_num
      have hmul := mul_lt_mul_of_pos_left hallLo (by norm_num : (0 : ℝ) < 100 / 29)
      have hrew :
          (100 / 29 : ℝ) *
            (((157 / 1000 : ℝ) * 10 ^ 45 * ((140 / 100) * 10 ^ 45)) *
              ((1379 / 100) * 10 ^ 45 * ((1512 / 10) * 10 ^ 45))) =
          ((100 / 29 : ℝ) * ((157 / 1000 : ℝ) * (140 / 100) * ((1379 / 100) * (1512 / 10)))) *
            (10 : ℝ) ^ 180 := by
        rw [← h180]
        ring
      rw [hrew] at hmul
      calc
        (158 / 100 : ℝ) * (1000 * (10 : ℝ) ^ 180)
            = ((158 / 100 : ℝ) * 1000) * (10 : ℝ) ^ 180 := by ring
        _ < ((100 / 29 : ℝ) * ((157 / 1000 : ℝ) * (140 / 100) * ((1379 / 100) * (1512 / 10)))) *
              (10 : ℝ) ^ 180 := mul_lt_mul_of_pos_right hcoeff h180pos
        _ < _ := hmul
    · rw [h183]
      have hcoeff :
          (100 / 29 : ℝ) *
            ((15895 / 100000 : ℝ) * (14183 / 10000) * ((13982 / 1000) * (15337 / 100))) <
          (167 / 100 : ℝ) * 1000 := by
        norm_num
      have hmul := mul_lt_mul_of_pos_left hallHi (by norm_num : (0 : ℝ) < 100 / 29)
      have hrew :
          (100 / 29 : ℝ) *
            (((15895 / 100000 : ℝ) * 10 ^ 45 * ((14183 / 10000) * 10 ^ 45)) *
              ((13982 / 1000) * 10 ^ 45 * ((15337 / 100) * 10 ^ 45))) =
          ((100 / 29 : ℝ) *
            ((15895 / 100000 : ℝ) * (14183 / 10000) * ((13982 / 1000) * (15337 / 100)))) *
            (10 : ℝ) ^ 180 := by
        rw [← h180]
        ring
      rw [hrew] at hmul
      calc
        _ < ((100 / 29 : ℝ) *
              ((15895 / 100000 : ℝ) * (14183 / 10000) * ((13982 / 1000) * (15337 / 100)))) *
              (10 : ℝ) ^ 180 := hmul
        _ < ((167 / 100 : ℝ) * 1000) * (10 : ℝ) ^ 180 := mul_lt_mul_of_pos_right hcoeff h180pos
        _ = (167 / 100 : ℝ) * (1000 * (10 : ℝ) ^ 180) := by ring
  have hgPos : 0 < isdComplexity 8192 6528 128 := isdComplexity_pos (by omega)
  have h2pow306 : ((1303 / 1000 : ℝ) * 10 ^ 92 < (2 : ℝ) ^ 306) ∧
      ((2 : ℝ) ^ 306 < (1304 / 1000 : ℝ) * 10 ^ 92) := by
    have h153Lo : (11417 / 10000 : ℝ) * 10 ^ 46 < (2 : ℝ) ^ 153 := by norm_num
    have h153Hi : (2 : ℝ) ^ 153 < (11418 / 10000 : ℝ) * 10 ^ 46 := by norm_num
    have hsq : (2 : ℝ) ^ 306 = ((2 : ℝ) ^ 153) ^ 2 := by
      rw [show (306 : ℕ) = 153 * 2 by rfl, pow_mul]
    have h92 : (10 : ℝ) ^ 92 = ((10 : ℝ) ^ 46) ^ 2 := by
      rw [show (92 : ℕ) = 46 * 2 by rfl, pow_mul]
    rw [hsq, h92]
    have h46pos : (0 : ℝ) < ((10 : ℝ) ^ 46) ^ 2 := by positivity
    constructor
    · have hc : (1303 / 1000 : ℝ) < (11417 / 10000 : ℝ) ^ 2 := by norm_num
      have hsqLo : ((11417 / 10000 : ℝ) * (10 : ℝ) ^ 46) ^ 2 < ((2 : ℝ) ^ 153) ^ 2 :=
        pow_lt_pow_left₀ h153Lo (by positivity) (by decide : 2 ≠ 0)
      rw [mul_pow] at hsqLo
      exact lt_trans (mul_lt_mul_of_pos_right hc h46pos) hsqLo
    · have hc : (11418 / 10000 : ℝ) ^ 2 < (1304 / 1000 : ℝ) := by norm_num
      have hsqHi : ((2 : ℝ) ^ 153) ^ 2 < ((11418 / 10000 : ℝ) * (10 : ℝ) ^ 46) ^ 2 :=
        pow_lt_pow_left₀ h153Hi (by positivity) (by decide : 2 ≠ 0)
      rw [mul_pow] at hsqHi
      exact lt_trans hsqHi (mul_lt_mul_of_pos_right hc h46pos)
  have h183 : (10 : ℝ) ^ 183 = 10 * ((10 : ℝ) ^ 92 * (10 : ℝ) ^ 90) := by
    rw [show (183 : ℕ) = 1 + (92 + 90) by rfl, pow_add, pow_add, pow_one]
  have h92_90_pos : (0 : ℝ) < (10 : ℝ) ^ 92 * (10 : ℝ) ^ 90 := by positivity
  constructor
  · rw [lt_div_iff₀ hgPos]
    have hlo : (153 / 100 : ℝ) * (1304 / 1000) * (787 / 100) < (158 / 100 : ℝ) * 10 := by norm_num
    have hstep1 : (153 / 100 : ℝ) * (2 : ℝ) ^ 306 * isdComplexity 8192 6528 128 <
        (153 / 100 : ℝ) * ((1304 / 1000 : ℝ) * 10 ^ 92) * ((787 / 100 : ℝ) * 10 ^ 90) := by
      have ha : (153 / 100 : ℝ) * (2 : ℝ) ^ 306 <
          (153 / 100 : ℝ) * ((1304 / 1000 : ℝ) * 10 ^ 92) :=
        mul_lt_mul_of_pos_left h2pow306.2 (by norm_num)
      exact mul_lt_mul'' ha hgBounds.2 (by positivity) (by positivity)
    have hrew : (153 / 100 : ℝ) * ((1304 / 1000 : ℝ) * 10 ^ 92) * ((787 / 100 : ℝ) * 10 ^ 90) =
        ((153 / 100 : ℝ) * (1304 / 1000) * (787 / 100)) * ((10 : ℝ) ^ 92 * (10 : ℝ) ^ 90) := by
      ring
    rw [hrew] at hstep1
    have hm1 : ((158 / 100 : ℝ) * 10) * ((10 : ℝ) ^ 92 * (10 : ℝ) ^ 90) <
        isdComplexity 10800 5000 648 := by
      calc
        ((158 / 100 : ℝ) * 10) * ((10 : ℝ) ^ 92 * (10 : ℝ) ^ 90)
            = (158 / 100 : ℝ) * (10 * ((10 : ℝ) ^ 92 * (10 : ℝ) ^ 90)) := by ring
        _ = (158 / 100 : ℝ) * (10 : ℝ) ^ 183 := by rw [← h183]
        _ < isdComplexity 10800 5000 648 := hmBounds.1
    exact lt_trans hstep1 (lt_trans (mul_lt_mul_of_pos_right hlo h92_90_pos) hm1)
  · rw [div_lt_iff₀ hgPos]
    have hhi : (167 / 100 : ℝ) * 10 < (168 / 100 : ℝ) * (1303 / 1000) * (766 / 100) := by norm_num
    have hstep1 :
        (168 / 100 : ℝ) * ((1303 / 1000 : ℝ) * 10 ^ 92) * ((766 / 100 : ℝ) * 10 ^ 90) <
        (168 / 100 : ℝ) * (2 : ℝ) ^ 306 * isdComplexity 8192 6528 128 := by
      have ha : (168 / 100 : ℝ) * ((1303 / 1000 : ℝ) * 10 ^ 92) <
          (168 / 100 : ℝ) * (2 : ℝ) ^ 306 :=
        mul_lt_mul_of_pos_left h2pow306.1 (by norm_num)
      exact mul_lt_mul'' ha hgBounds.1 (by positivity) (by positivity)
    have hrew : (168 / 100 : ℝ) * ((1303 / 1000 : ℝ) * 10 ^ 92) * ((766 / 100 : ℝ) * 10 ^ 90) =
        ((168 / 100 : ℝ) * (1303 / 1000) * (766 / 100)) * ((10 : ℝ) ^ 92 * (10 : ℝ) ^ 90) := by
      ring
    rw [hrew] at hstep1
    have hm2 : isdComplexity 10800 5000 648 <
        ((167 / 100 : ℝ) * 10) * ((10 : ℝ) ^ 92 * (10 : ℝ) ^ 90) := by
      calc
        isdComplexity 10800 5000 648 < (167 / 100 : ℝ) * (10 : ℝ) ^ 183 := hmBounds.2
        _ = (167 / 100 : ℝ) * (10 * ((10 : ℝ) ^ 92 * (10 : ℝ) ^ 90)) := by rw [h183]
        _ = ((167 / 100 : ℝ) * 10) * ((10 : ℝ) ^ 92 * (10 : ℝ) ^ 90) := by ring
    exact lt_trans hm2 (lt_trans (mul_lt_mul_of_pos_right hhi h92_90_pos) hstep1)

end ISDComplexity

end Papers.arxiv_2512_02822
