module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Caleb Koch, Jane Lange, Carmen
   Strassle, Li-Yang Tan, "The power of quantum circuits in sampling", arXiv:2510.03645,
   https://arxiv.org/abs/2510.03645. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03645.QuantumSamplerAnalysis

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Separation Theorem (`thm:main intro`) and Bundled Code Existence (`fact:code-exists`)

This module combines the classical sampling lower bound (`classical_lower_bound_hitting`,
`HittingProof.tex:479-482`) and the uniform polynomial-size quantum sampler analysis
(`yz_quantum_easiness_general`, `Preliminaries.tex:52-55`) to prove the main theorem of
Blanc–Koch–Lange–Strassle–Tan (`arXiv:2510.03645`, Theorem `thm:main intro`, `intro.tex:34-38`,
`HittingProof.tex:484-493`) unconditionally under standard Lean axioms:

* **Bundled Fact `fact:code-exists`** (`fact_code_exists`, `Preliminaries.tex:41-51`): for every
  pair of constants `0 < c < c' < 1`, the explicit binary-field folded Reed–Solomon code `yzCode n`
  has disjoint alphabet size `2^{Θ(n log n)}`, cardinality `≥ 2^{2 n}`, `(ℓ, L, (15 n + 15) / 16)`-
  list recoverability with `ℓ = 2^{Θ(n^c)}` and `L ≤ 2^{n^{c'}}`, and the block Hamming weight tail
  bound `Pr[hw(c) = n - l] ≤ (n / |Σ₀|)^l` for all `l < n`.
* **Exact `N`-bit uniform quantum sampler (`mainQuantumSampler`, `mainHardDist`)**: for every
  output bit length `N : ℕ`, `mainScale N` selects the largest block length `n` with
  `yzOutBits n ≤ N` in polynomial time in unary `N`, and `mainQuantumSampler` is a uniform
  polynomial-size quantum oracle circuit family whose exact `N`-bit output distribution
  `mainHardDist N O_bool` is `2^{-⌊n/140⌋}`-close to the zero-padded uniform distribution over
  `nullCodewords (yzCode n) (O_bool ∘ yzSymEnc n)` with probability at least `1 - 2^{-⌊n/140⌋}`.
* **Main Separation Theorem (`main_separation_theorem`, `intro.tex:34-38`)**: for every
  `N ≥ yzOutBits (2 ^ 30)`, `n = mainScale N` satisfies `N < 128 · n² · (⌊log₂ N⌋ + 10)` (so
  `n = Ω(√(N / log N))`), `mainQuantumSampler` samples `mainHardDist N O_bool` **exactly**, and
  with probability at least `1 - 2 · 2^{-⌊n/140⌋}` over a uniform random Boolean oracle `O_bool`,
  every classical oracle circuit `G` of size at most `yzClassicalSizeBound n` (with arbitrary
  randomness length `l : ℕ`) has TV distance strictly greater than `1 - 2 · 2^{-⌊n/140⌋}` from
  `mainHardDist N O_bool`.

## Main definitions

* `Papers.arxiv_2510_03645.mainScale`: largest block length `n ≤ N` with `yzOutBits n ≤ N`.
* `Papers.arxiv_2510_03645.mainQuantumSampler`: uniform polynomial-size quantum oracle circuit
  family with exact `N`-bit output prefix.
* `Papers.arxiv_2510_03645.mainHardDist`: exact `BitString N` distribution sampled by
  `mainQuantumSampler` on `(N, [])`.

## Main results

* `Papers.arxiv_2510_03645.fact_code_exists`: bundled Fact `fact:code-exists`
  (`Preliminaries.tex:41-51`) for arbitrary `0 < c < c' < 1`.
* `Papers.arxiv_2510_03645.main_separation_theorem`: Theorem `thm:main intro`
  (`intro.tex:34-38`, `HittingProof.tex:484-493`).
* `Papers.arxiv_2510_03645.witness_yzCode_nontrivial`,
  `Papers.arxiv_2510_03645.witness_main_separation_nontrivial`: unconditional non-degenerate
  joint non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2510_03645

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Quantum
open Cslib.Quantum.GateCode Cslib.Quantum.Reversible InformationTheory
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Cslib.Probability.PMF

attribute [local irreducible] ComputableInPolyTime

/-! ### 1. Bundled Fact `fact:code-exists` (`Preliminaries.tex:41-51`) -/

private theorem log_le_rpow_div {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) :
    Real.log x ≤ x ^ δ / δ := by
  have hxpos : 0 < x := by linarith
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos δ)
  rw [Real.log_rpow hxpos] at h1
  rw [le_div_iff₀ hδ]
  linarith

private theorem yzFieldDeg_le_log_real {n : ℕ} (hn : 1 ≤ n) :
    (yzFieldDeg n : ℝ) ≤ 7 + 4 * Real.log (n : ℝ) := by
  have h2pow : (2 : ℝ) ^ Nat.log 2 (32 * n ^ 2 + 2) ≤ (64 : ℝ) * (n : ℝ) ^ 2 := by
    have hnat : 2 ^ Nat.log 2 (32 * n ^ 2 + 2) ≤ 64 * n ^ 2 := by
      have h1 := Nat.pow_log_le_self 2 (show 32 * n ^ 2 + 2 ≠ 0 by omega)
      have hn2 : 1 ≤ n ^ 2 := by nlinarith
      omega
    exact_mod_cast hnat
  have hlog : Real.log ((2 : ℝ) ^ Nat.log 2 (32 * n ^ 2 + 2)) ≤
      Real.log ((64 : ℝ) * (n : ℝ) ^ 2) :=
    Real.log_le_log (by positivity) h2pow
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    linarith
  have hmul : ((Nat.log 2 (32 * n ^ 2 + 2) : ℝ) - 6) * Real.log 2 ≤ 2 * Real.log (n : ℝ) := by
    push_cast at hlog
    linarith
  have hnat_log_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hbound : (Nat.log 2 (32 * n ^ 2 + 2) : ℝ) ≤ 6 + 4 * Real.log (n : ℝ) := by
    by_cases hle6 : (Nat.log 2 (32 * n ^ 2 + 2) : ℝ) ≤ 6
    · linarith
    · push Not at hle6
      nlinarith
  rw [yzFieldDeg_eq]
  push_cast
  linarith

private theorem yzFieldDeg_bounds_nat {n : ℕ} (hn : 1 ≤ n) :
    2 * Nat.log 2 n ≤ yzFieldDeg n ∧ yzFieldDeg n ≤ 2 * Nat.log 2 n + 8 := by
  constructor
  · have hlt : 2 ^ (2 * Nat.log 2 n) < 2 ^ yzFieldDeg n := by
      have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
      have h2 : 2 ^ (2 * Nat.log 2 n) ≤ n ^ 2 := by
        rw [mul_comm, pow_mul]
        exact Nat.pow_le_pow_left h1 2
      have h3 := two_pow_yzFieldDeg_gt n
      omega
    exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt |>.le
  · have hlt : 32 * n ^ 2 + 2 < 2 ^ (2 * Nat.log 2 n + 8) := by
      have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
      have h2 : n ^ 2 < (2 ^ (Nat.log 2 n + 1)) ^ 2 := Nat.pow_lt_pow_left h1 (by norm_num)
      have h3 : (2 ^ (Nat.log 2 n + 1)) ^ 2 = 2 ^ (2 * Nat.log 2 n + 2) := by
        rw [← pow_mul]; congr 1; ring
      have h4 : 64 * 2 ^ (2 * Nat.log 2 n + 2) = 2 ^ (2 * Nat.log 2 n + 8) := by
        rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_add]; congr 1; ring
      have hn2 : 1 ≤ n ^ 2 := by nlinarith
      nlinarith
    have hlog : Nat.log 2 (32 * n ^ 2 + 2) < 2 * Nat.log 2 n + 8 :=
      Nat.log_lt_of_lt_pow (by omega) hlt
    rw [yzFieldDeg_eq]
    omega

/-- **Fact `fact:code-exists`** (`Preliminaries.tex:41-51`; Lemma 4.2 of Yamakawa–Zhandry 2022):
for any constants `0 < c < c' < 1`, the explicit linear binary-field folded Reed–Solomon code
family `yzCode n` has disjoint alphabet size `|Σ| = 2^{Θ(n log n)}`, cardinality `|yzCode n| ≥
2^{2 n}`, `(ℓ, L, (15 n + 15) / 16)`-list recoverability with `2^{n^c / 50} ≤ ℓ ≤ 2^{n^c}` and
`L ≤ 2^{n^{c'}}`, and block Hamming weight tail `Pr[hw(c) = n - l] ≤ (n / |Σ₀|)^l` for all `l < n`
(where `|Σ₀| = (2 ^ yzFieldDeg n) ^ yzFolding n` is the per-block alphabet size). -/
theorem fact_code_exists {c c' : ℝ} (hc0 : 0 < c) (hcc' : c < c') (hc'1 : c' < 1) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      let BlockAlph := Fin (yzFolding n) → Cslib.BinaryField (yzFieldDeg n)
      let SymAlph := Sigma fun _ : Fin n => BlockAlph
      (2 ^ (64 * n * Nat.log 2 n) ≤ Fintype.card SymAlph ∧
        Fintype.card SymAlph ≤ 2 ^ (64 * n * (Nat.log 2 n + 5))) ∧
      2 ^ (2 * n) ≤ (yzCode n).card ∧
      (∃ ℓ L : ℕ,
        IsListRecoverable (yzCode n) ℓ L ((15 * n + 15) / 16) ∧
        (2 : ℝ) ^ ((n : ℝ) ^ c / 50) ≤ (ℓ : ℝ) ∧
        (ℓ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ c) ∧
        (L : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ c')) ∧
      (∀ l : ℕ, l < n →
        (((yzCode n).filter fun cw => blockHammingWeight cw = n - l).card : ℝ) /
            ((yzCode n).card : ℝ) ≤
          ((n : ℝ) / (Fintype.card BlockAlph : ℝ)) ^ l) := by
  set δ : ℝ := (c' - c) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  set C : ℝ := 2 * (7 + 4 / δ)
  have hC : 0 < C := by positivity
  let n₀ : ℕ := max 3 (max (Nat.ceil ((50 : ℝ) ^ c⁻¹) + 1) (Nat.ceil (C ^ δ⁻¹) + 1))
  refine ⟨n₀, le_max_left _ _, fun n hn => ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := by omega
  have hnr1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnr_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hN1 : (50 : ℝ) ^ c⁻¹ ≤ (n : ℝ) := by
    have hle : Nat.ceil ((50 : ℝ) ^ c⁻¹) ≤ n := by omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
  have hN2 : C ^ δ⁻¹ ≤ (n : ℝ) := by
    have hle : Nat.ceil (C ^ δ⁻¹) ≤ n := by omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
  have hnc_ge50 : (50 : ℝ) ≤ (n : ℝ) ^ c := by
    have h1 := Real.rpow_le_rpow (by positivity) hN1 hc0.le
    rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 50), inv_mul_cancel₀ hc0.ne',
      Real.rpow_one] at h1
  have hnd_geC : C ≤ (n : ℝ) ^ δ := by
    have h1 := Real.rpow_le_rpow (by positivity) hN2 hδ.le
    rwa [← Real.rpow_mul hC.le, inv_mul_cancel₀ hδ.ne', Real.rpow_one] at h1
  have hcardBlock : Fintype.card (Fin (yzFolding n) → Cslib.BinaryField (yzFieldDeg n)) =
      (2 ^ yzFieldDeg n) ^ yzFolding n := by
    rw [Fintype.card_fun, card_yzField, Fintype.card_fin]
  have hcardSym : Fintype.card (Sigma fun _ : Fin n =>
      Fin (yzFolding n) → Cslib.BinaryField (yzFieldDeg n)) =
      n * (2 ^ yzFieldDeg n) ^ yzFolding n := by
    rw [Fintype.card_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      hcardBlock]
  obtain ⟨hw_lo, hw_hi⟩ := yzFieldDeg_bounds_nat hn1
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · -- Alphabet lower bound `2^(64 n ⌊log₂ n⌋) ≤ |Σ|`.
    rw [hcardSym, ← pow_mul, yzFolding_eq]
    have h1 : 2 ^ (64 * n * Nat.log 2 n) ≤ 2 ^ (yzFieldDeg n * (32 * n)) := by
      refine Nat.pow_le_pow_right (by norm_num) ?_
      have hmul : 2 * Nat.log 2 n * (32 * n) ≤ yzFieldDeg n * (32 * n) :=
        Nat.mul_le_mul_right _ hw_lo
      linarith
    exact h1.trans (Nat.le_mul_of_pos_left _ (by omega))
  · -- Alphabet upper bound `|Σ| ≤ 2^(64 n (⌊log₂ n⌋ + 5))`.
    rw [hcardSym, ← pow_mul, yzFolding_eq]
    have hn_le : n ≤ 2 ^ (Nat.log 2 n + 1) := (Nat.lt_pow_succ_log_self (by norm_num) n).le
    calc n * 2 ^ (yzFieldDeg n * (32 * n))
        ≤ 2 ^ (Nat.log 2 n + 1) * 2 ^ (yzFieldDeg n * (32 * n)) := Nat.mul_le_mul_right _ hn_le
      _ = 2 ^ (Nat.log 2 n + 1 + yzFieldDeg n * (32 * n)) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (64 * n * (Nat.log 2 n + 5)) := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          have h1 : yzFieldDeg n * (32 * n) ≤ (2 * Nat.log 2 n + 8) * (32 * n) :=
            Nat.mul_le_mul_right _ hw_hi
          have h2 : Nat.log 2 n + 1 ≤ 64 * n := by
            have hlog_le : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
            omega
          nlinarith
  · -- Code cardinality `2^(2 n) ≤ |yzCode n|`.
    rw [card_yzCode, ← pow_mul, yzDim_eq]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have hw2 := yzFieldDeg_ge_two n
    nlinarith
  · -- List recoverability with `s = ⌈n^c⌉`, `ℓ = 2^(s/25)`, `L = (2^w)^s`.
    set s : ℕ := Nat.ceil ((n : ℝ) ^ c)
    have hnc_le_n : (n : ℝ) ^ c ≤ (n : ℝ) := by
      calc (n : ℝ) ^ c ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hnr1 (by linarith)
        _ = (n : ℝ) := Real.rpow_one _
    have hs_ge50 : 50 ≤ s := by
      have h1 : (50 : ℝ) ≤ (s : ℝ) := hnc_ge50.trans (Nat.le_ceil _)
      exact_mod_cast h1
    have hsn : s ≤ n := Nat.ceil_le.mpr hnc_le_n
    refine ⟨2 ^ (s / 25), (2 ^ yzFieldDeg n) ^ s,
      yzCode_isListRecoverable hn3 (by omega) hsn, ?_, ?_, ?_⟩
    · -- Lower bound `2^(n^c / 50) ≤ 2^(s / 25)`.
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hdiv : s ≤ 25 * (s / 25) + 24 := by omega
      have h1 : (s : ℝ) ≤ 25 * ((s / 25 : ℕ) : ℝ) + 24 := by exact_mod_cast hdiv
      have h2 : (n : ℝ) ^ c ≤ (s : ℝ) := Nat.le_ceil _
      linarith
    · -- Upper bound `2^(s / 25) ≤ 2^(n^c)`.
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have h1 : ((s / 25 : ℕ) : ℝ) ≤ (s : ℝ) / 25 := by
        have hnat : 25 * (s / 25) ≤ s := Nat.mul_div_le s 25
        have hr : (25 : ℝ) * ((s / 25 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hnat
        linarith
      have h2 : (s : ℝ) < (n : ℝ) ^ c + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    · -- Upper bound `L = 2^(w * s) ≤ 2^(n^{c'})`.
      rw [← pow_mul, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hs_le : (s : ℝ) ≤ 2 * (n : ℝ) ^ c := by
        have hlt : (s : ℝ) < (n : ℝ) ^ c + 1 := Nat.ceil_lt_add_one (by positivity)
        linarith
      have hw_le : (yzFieldDeg n : ℝ) ≤ 7 + 4 * (n : ℝ) ^ δ / δ := by
        have h1 := yzFieldDeg_le_log_real hn1
        have h2 := log_le_rpow_div hnr1 hδ
        linarith [show 4 * ((n : ℝ) ^ δ / δ) = 4 * (n : ℝ) ^ δ / δ by ring]
      have hnd_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ δ := Real.one_le_rpow hnr1 hδ.le
      have hw_le2 : (yzFieldDeg n : ℝ) ≤ (7 + 4 / δ) * (n : ℝ) ^ δ := by
        have hmul : 7 * (1 : ℝ) ≤ 7 * (n : ℝ) ^ δ := by linarith
        linarith [show 4 * (n : ℝ) ^ δ / δ = (4 / δ) * (n : ℝ) ^ δ by ring]
      have hprod : (yzFieldDeg n * s : ℝ) ≤ C * (n : ℝ) ^ (c + δ) := by
        have hmul := mul_le_mul hw_le2 hs_le (by positivity) (by positivity)
        calc (yzFieldDeg n : ℝ) * (s : ℝ)
            ≤ ((7 + 4 / δ) * (n : ℝ) ^ δ) * (2 * (n : ℝ) ^ c) := hmul
          _ = C * ((n : ℝ) ^ c * (n : ℝ) ^ δ) := by dsimp only [C]; ring
          _ = C * (n : ℝ) ^ (c + δ) := by rw [← Real.rpow_add hnr_pos]
      have hfinal : C * (n : ℝ) ^ (c + δ) ≤ (n : ℝ) ^ c' := by
        have h1 := mul_le_mul_of_nonneg_right hnd_geC (Real.rpow_nonneg hnr_pos.le (c + δ))
        rw [← Real.rpow_add hnr_pos, show δ + (c + δ) = c' by dsimp only [δ]; ring] at h1
        exact h1
      push_cast
      exact hprod.trans hfinal
  · -- Block Hamming weight tail bound.
    intro l hl
    simpa [hcardBlock] using yzCode_blockHammingWeight_le hl

/-! ### 2. Polynomial-time scale inversion `mainScale` and `N`-bit uniform quantum sampler -/

private theorem foldl_max_le (l : List ℕ) (a B : ℕ) (ha : a ≤ B) (hl : ∀ x ∈ l, x ≤ B) :
    l.foldl max a ≤ B := by
  induction l generalizing a with
  | nil => exact ha
  | cons hd tl ih =>
    exact ih (max a hd) (max_le ha (hl hd (List.mem_cons_self ..)))
      (fun x hx => hl x (List.mem_cons_of_mem _ hx))

private theorem le_foldl_max_init (l : List ℕ) (a : ℕ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons hd tl ih => exact (le_max_left a hd).trans (ih (max a hd))

private theorem le_foldl_max_of_mem {l : List ℕ} {a x : ℕ} (hx : x ∈ l) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => cases hx
  | cons hd tl ih =>
    rcases List.mem_cons.mp hx with rfl | htl
    · exact (le_max_right a x).trans (le_foldl_max_init tl (max a x))
    · exact ih htl

private theorem foldl_max_mem_or_eq (l : List ℕ) (a : ℕ) :
    l.foldl max a = a ∨ l.foldl max a ∈ l := by
  induction l generalizing a with
  | nil => exact Or.inl rfl
  | cons hd tl ih =>
    rcases ih (max a hd) with heq | hmem
    · rw [List.foldl_cons, heq]
      rcases le_total a hd with h | h
      · exact Or.inr (by rw [max_eq_right h]; exact List.mem_cons_self ..)
      · exact Or.inl (max_eq_left h)
    · exact Or.inr (List.mem_cons_of_mem _ hmem)

/-- Largest block length `n ≤ N` such that `yzOutBits n ≤ N`, computable in polynomial time in
unary `N`. -/
def mainScale (N : ℕ) : ℕ :=
  ((List.range (N + 1)).filter fun n => decide (yzOutBits n ≤ N)).foldl max 0

theorem yzOutBits_zero : yzOutBits 0 = 0 := by
  rw [yzOutBits_eq, zero_mul]

theorem yzOutBits_mainScale_le (N : ℕ) : yzOutBits (mainScale N) ≤ N := by
  dsimp only [mainScale]
  rcases foldl_max_mem_or_eq ((List.range (N + 1)).filter fun n => decide (yzOutBits n ≤ N)) 0 with
    h0 | hmem
  · rw [h0, yzOutBits_zero]; exact Nat.zero_le N
  · exact of_decide_eq_true (List.mem_filter.mp hmem).2

theorem mainScale_le (N : ℕ) : mainScale N ≤ N := by
  refine foldl_max_le _ 0 N (Nat.zero_le N) fun n hn => ?_
  have hlt := List.mem_range.mp (List.mem_filter.mp hn).1
  omega

theorem le_yzOutBits (n : ℕ) : n ≤ yzOutBits n := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ k =>
    have hw := yzFieldDeg_ge_two (k + 1)
    rw [yzOutBits_eq, yzBlockBits_eq, yzFolding_eq]
    calc k + 1 = (k + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (k + 1) * (32 * (k + 1) * yzFieldDeg (k + 1)) := Nat.mul_le_mul_left _ (by nlinarith)

theorem le_mainScale {n N : ℕ} (h : yzOutBits n ≤ N) : n ≤ mainScale N := by
  have hmem : n ∈ (List.range (N + 1)).filter fun m => decide (yzOutBits m ≤ N) := by
    rw [List.mem_filter, List.mem_range]
    exact ⟨lt_of_le_of_lt ((le_yzOutBits n).trans h) (Nat.lt_succ_self N), decide_eq_true h⟩
  exact le_foldl_max_of_mem hmem

theorem lt_yzOutBits_mainScale_succ (N : ℕ) : N < yzOutBits (mainScale N + 1) := by
  by_contra hle
  push Not at hle
  have h := le_mainScale hle
  omega

/-- Quantitative square-root scaling `mainScale N = Ω(√(N / log N))`: for all `N ≥ yzOutBits 1`,
`N < 128 * (mainScale N) ^ 2 * (Nat.log 2 N + 10)`. -/
theorem mainScale_sq_mul_log_gt {N : ℕ} (hN : yzOutBits 1 ≤ N) :
    N < 128 * (mainScale N) ^ 2 * (Nat.log 2 N + 10) := by
  set n := mainScale N
  have hn1 : 1 ≤ n := le_mainScale hN
  have hlt := lt_yzOutBits_mainScale_succ N
  rw [yzOutBits_eq, yzBlockBits_eq, yzFolding_eq] at hlt
  have hsq : (n + 1) ^ 2 ≤ 4 * n ^ 2 := by nlinarith
  have hw_hi : yzFieldDeg (n + 1) ≤ 2 * Nat.log 2 (n + 1) + 8 :=
    (yzFieldDeg_bounds_nat (by omega)).2
  have hn_le_N : n + 1 ≤ N := by
    have h1 := yzOutBits_mainScale_le N
    have hw := yzFieldDeg_ge_two n
    rw [yzOutBits_eq, yzBlockBits_eq, yzFolding_eq] at h1
    nlinarith
  have hlog_le : Nat.log 2 (n + 1) ≤ Nat.log 2 N := Nat.log_mono_right hn_le_N
  have h2log : 2 * Nat.log 2 (n + 1) + 8 ≤ Nat.log 2 N + 10 ∨
      yzFieldDeg (n + 1) ≤ 2 * (Nat.log 2 N + 10) :=
    Or.inr (by omega)
  have hw_le : yzFieldDeg (n + 1) ≤ 2 * Nat.log 2 N + 8 := by omega
  -- Even tighter: `32 * (n + 1)^2 * yzFieldDeg (n + 1) ≤ 128 * n^2 * (Nat.log 2 N + 10)` uses
  -- `2 * Nat.log 2 (n + 1) ≤ Nat.log 2 N` when `n + 1 ≤ √N`, since `(n + 1)^2 ≤ 4 * n^2 ≤ N`!
  have hsq_le_N : (n + 1) ^ 2 ≤ N := by
    have h1 := yzOutBits_mainScale_le N
    have hw := yzFieldDeg_ge_two n
    rw [yzOutBits_eq, yzBlockBits_eq, yzFolding_eq] at h1
    nlinarith
  have h2log_le : 2 * Nat.log 2 (n + 1) ≤ Nat.log 2 N := by
    refine Nat.le_log_of_pow_le (by norm_num) ?_
    rw [mul_comm, pow_mul]
    exact (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) 2).trans hsq_le_N
  have hw_tight : yzFieldDeg (n + 1) ≤ Nat.log 2 N + 10 := by omega
  calc N < (n + 1) * (32 * (n + 1) * yzFieldDeg (n + 1)) := hlt
    _ = 32 * (n + 1) ^ 2 * yzFieldDeg (n + 1) := by ring
    _ ≤ 32 * (4 * n ^ 2) * (Nat.log 2 N + 10) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 32 hsq) hw_tight
    _ = 128 * n ^ 2 * (Nat.log 2 N + 10) := by ring

@[fun_prop]
theorem computableInPolyTime_mainScale :
    ComputableInPolyTime mainScale encUnary encUnary := by
  have hrange : ComputableInPolyTime (fun N : ℕ => List.range (N + 1))
      encUnary (encList encUnary) :=
    range.comp (unary_add' id' (const 1))
  have htest : ComputableInPolyTime (fun p : ℕ × ℕ => decide (yzOutBits p.2 ≤ p.1))
      (encPair encUnary encUnary) encBool :=
    unary_le' (computableInPolyTime_yzOutBits.comp (snd encUnary encUnary))
      (fst encUnary encUnary)
  have hfilt : ComputableInPolyTime
      (fun N : ℕ => (List.range (N + 1)).filter fun n => decide (yzOutBits n ≤ N))
      encUnary (encList encUnary) :=
    filterWithInput hrange htest
  exact ((unary_foldl_max 0).comp hfilt).of_enc_eq fun _ => rfl

/-- Oracle-circuit description of the `N`-bit uniform quantum sampler: runs `clearPrefixCodes N`
and `clearPrefixCodes (mainScale N)` to translate the classical input encoding `encPair (N, [])`
into `encPair (mainScale N, [])`, then delegates to `yzSamplerDesc (mainScale N) (3 * N + ℓ)` with
declared `N`-bit output prefix. -/
@[expose] noncomputable def mainSamplerDesc (N ℓ : ℕ) : OracleCircuitDescription :=
  let n := mainScale N
  let base := yzSamplerDesc n (3 * N + ℓ)
  { width := base.width
    queryWidth := base.queryWidth
    responseWidth := base.responseWidth
    quantumInputWidth := base.quantumInputWidth
    outputWidth := N
    instructions :=
      liftCodes (clearPrefixCodes N) ++ liftCodes (clearPrefixCodes n) ++ base.instructions }

theorem wellFormed_mainSamplerDesc (N ℓ : ℕ) : (mainSamplerDesc N ℓ).WellFormed ⟨N, ℓ⟩ := by
  let n := mainScale N
  let ℓ' := 3 * N + ℓ
  obtain ⟨_, hbase_q, _, hbase_g⟩ := wellFormed_yzSamplerDesc n ℓ'
  have hn_le : n ≤ N := mainScale_le N
  have hPref := yzSampPrefW_eq n ℓ'
  have hX := yzSampXStart_eq n ℓ'
  have hA := yzSampAStart_eq n ℓ'
  have hU := yzSampUStart_eq n ℓ'
  have hAnc := yzSampAncStart_eq n ℓ'
  have hW := yzSampWidth_eq n ℓ'
  have hpref1 : 2 * n + 1 + ℓ' ≤ yzSampPrefW n ℓ' := by rw [hPref]; exact le_max_left _ _
  have hx1 : yzSampPrefW n ℓ' ≤ yzSampXStart n ℓ' := by rw [hX]; exact le_max_left _ _
  have hW_ge : 2 * N + 1 + ℓ ≤ yzSampWidth n ℓ' := by dsimp only [ℓ'] at hpref1; omega
  have hN_le_W : N ≤ yzSampWidth n ℓ' := by omega
  refine ⟨by change 2 * N + 1 + ℓ + 0 ≤ yzSampWidth n ℓ'; omega,
    hbase_q,
    by change N ≤ yzSampWidth n ℓ'; exact hN_le_W, ?_⟩
  intro g hg
  change g ∈ liftCodes (clearPrefixCodes N) ++ liftCodes (clearPrefixCodes n) ++
    (yzSamplerDesc n ℓ').instructions at hg
  rcases List.mem_append.mp hg with hpre | hrest
  · rcases List.mem_append.mp hpre with h1 | h2
    · refine wellFormed_liftCodes (fun c hc => ?_) g h1
      rw [clearPrefixCodes_eq] at hc
      have hcl := isClassical_setBitsCodes (W := yzSampWidth n ℓ') (offset := 0)
        (bits := encPair encUnary encBits (N, []))
        (by simp only [zero_add, length_encPair, encUnary_apply, List.length_replicate,
          encBits_apply, List.length_nil]; omega)
      exact (hcl c hc).2
    · refine wellFormed_liftCodes (fun c hc => ?_) g h2
      rw [clearPrefixCodes_eq] at hc
      have hcl := isClassical_setBitsCodes (W := yzSampWidth n ℓ') (offset := 0)
        (bits := encPair encUnary encBits (n, []))
        (by simp only [zero_add, length_encPair, encUnary_apply, List.length_replicate,
          encBits_apply, List.length_nil]; omega)
      exact (hcl c hc).2
  · exact hbase_g g hrest

theorem computableInPolyTime_mainSamplerDesc :
    ComputableInPolyTime
      (fun s : OracleInputSize => mainSamplerDesc s.securityParameter s.classicalInputLength)
      encOracleInputSize encOracleCircuitDescription := by
  have hN : ComputableInPolyTime (fun s : OracleInputSize => s.securityParameter)
      encOracleInputSize encUnary := by fun_prop
  have hℓ : ComputableInPolyTime (fun s : OracleInputSize => s.classicalInputLength)
      encOracleInputSize encUnary := by fun_prop
  have hn : ComputableInPolyTime (fun s : OracleInputSize => mainScale s.securityParameter)
      encOracleInputSize encUnary := computableInPolyTime_mainScale.comp hN
  have hℓ' : ComputableInPolyTime
      (fun s : OracleInputSize => 3 * s.securityParameter + s.classicalInputLength)
      encOracleInputSize encUnary := by fun_prop
  have hsub : ComputableInPolyTime
      (fun s : OracleInputSize =>
        OracleInputSize.mk (mainScale s.securityParameter)
          (3 * s.securityParameter + s.classicalInputLength))
      encOracleInputSize encOracleInputSize :=
    ((of_eq (f := fun p : ℕ × ℕ => OracleInputSize.mk p.1 p.2)
      (encIn := encPair encUnary encUnary) (encOut := encOracleInputSize) fun _ => rfl).comp
      (hn.prod hℓ')).of_enc_eq fun s => by
        simp only [Function.comp_def, encOracleInputSize_apply, encOracleInputSizeFields]
  have hbase : ComputableInPolyTime
      (fun s : OracleInputSize =>
        yzSamplerDesc (mainScale s.securityParameter)
          (3 * s.securityParameter + s.classicalInputLength))
      encOracleInputSize encOracleCircuitDescription :=
    computableInPolyTime_yzSamplerDesc.comp hsub
  have hwidth : ComputableInPolyTime
      (fun s : OracleInputSize =>
        (mainSamplerDesc s.securityParameter s.classicalInputLength).width)
      encOracleInputSize encUnary := by
    have h : ComputableInPolyTime
        (fun s : OracleInputSize =>
          (yzSamplerDesc (mainScale s.securityParameter)
            (3 * s.securityParameter + s.classicalInputLength)).width)
        encOracleInputSize encUnary := by fun_prop
    exact h.of_enc_eq fun _ => rfl
  have hqw : ComputableInPolyTime
      (fun s : OracleInputSize =>
        (mainSamplerDesc s.securityParameter s.classicalInputLength).queryWidth)
      encOracleInputSize encUnary := by
    have h : ComputableInPolyTime
        (fun s : OracleInputSize =>
          (yzSamplerDesc (mainScale s.securityParameter)
            (3 * s.securityParameter + s.classicalInputLength)).queryWidth)
        encOracleInputSize encUnary := by fun_prop
    exact h.of_enc_eq fun _ => rfl
  have hrw : ComputableInPolyTime
      (fun s : OracleInputSize =>
        (mainSamplerDesc s.securityParameter s.classicalInputLength).responseWidth)
      encOracleInputSize encUnary := by
    have h : ComputableInPolyTime
        (fun s : OracleInputSize =>
          (yzSamplerDesc (mainScale s.securityParameter)
            (3 * s.securityParameter + s.classicalInputLength)).responseWidth)
        encOracleInputSize encUnary := by fun_prop
    exact h.of_enc_eq fun _ => rfl
  have hqiw : ComputableInPolyTime
      (fun s : OracleInputSize =>
        (mainSamplerDesc s.securityParameter s.classicalInputLength).quantumInputWidth)
      encOracleInputSize encUnary := by
    have h : ComputableInPolyTime
        (fun s : OracleInputSize =>
          (yzSamplerDesc (mainScale s.securityParameter)
            (3 * s.securityParameter + s.classicalInputLength)).quantumInputWidth)
        encOracleInputSize encUnary := by fun_prop
    exact h.of_enc_eq fun _ => rfl
  have how : ComputableInPolyTime
      (fun s : OracleInputSize =>
        (mainSamplerDesc s.securityParameter s.classicalInputLength).outputWidth)
      encOracleInputSize encUnary :=
    hN.of_enc_eq fun _ => rfl
  have hclear_fn : ComputableInPolyTime clearPrefixCodes encUnary (encList encGateCode) := by
    have henc_in : ComputableInPolyTime (fun k : ℕ => encPair encUnary encBits (k, []))
        encUnary encBits :=
      (of_eq (f := encPair encUnary encBits) (encIn := encPair encUnary encBits)
        (encOut := encBits) fun _ => rfl).comp (id'.prod (const []))
    exact (computableInPolyTime_setBitsCodes.comp ((const 0).prod henc_in)).of_enc_eq fun k => by
      simp only [Function.comp_def, clearPrefixCodes_eq]
  have hpre : ComputableInPolyTime
      (fun s : OracleInputSize =>
        liftCodes (clearPrefixCodes s.securityParameter) ++
          liftCodes (clearPrefixCodes (mainScale s.securityParameter)))
      encOracleInputSize (encList encOracleGateCode) :=
    listAppend' (computableInPolyTime_liftCodes.comp (hclear_fn.comp hN))
      (computableInPolyTime_liftCodes.comp (hclear_fn.comp hn))
  have hbase_instr : ComputableInPolyTime
      (fun s : OracleInputSize =>
        (yzSamplerDesc (mainScale s.securityParameter)
          (3 * s.securityParameter + s.classicalInputLength)).instructions)
      encOracleInputSize (encList encOracleGateCode) := by fun_prop
  have hinstr : ComputableInPolyTime
      (fun s : OracleInputSize =>
        (mainSamplerDesc s.securityParameter s.classicalInputLength).instructions)
      encOracleInputSize (encList encOracleGateCode) :=
    (listAppend' hpre hbase_instr).of_enc_eq fun _ => rfl
  exact ((of_eq
    (f := fun t : ℕ × ℕ × ℕ × ℕ × ℕ × OracleCircuit =>
      OracleCircuitDescription.mk t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2)
    (encIn := encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary
      (encPair encUnary (encList encOracleGateCode))))))
    (encOut := encOracleCircuitDescription) fun _ => rfl).comp
    (hwidth.prod (hqw.prod (hrw.prod (hqiw.prod (how.prod hinstr)))))).of_enc_eq fun s => by
      simp only [Function.comp_def, encOracleCircuitDescription_apply,
        encOracleCircuitDescriptionFields]

/-- **Uniform polynomial-size quantum oracle circuit family for `N`-bit hard sampling**
(`thm:main intro`, `intro.tex:34-38`, Remark `intro.tex:129-131`). -/
@[expose] noncomputable def mainQuantumSampler : UniformOracleCircuitFamily where
  description := mainSamplerDesc
  computableInPolyTime_description := computableInPolyTime_mainSamplerDesc
  wellFormed := wellFormed_mainSamplerDesc

theorem mainQuantumSampler_queryCount (N ℓ : ℕ) :
    OracleCircuit.queryCount (mainQuantumSampler.description N ℓ).instructions =
      2 * mainScale N := by
  change OracleCircuit.queryCount
    (liftCodes (clearPrefixCodes N) ++ liftCodes (clearPrefixCodes (mainScale N)) ++
      (yzSamplerDesc (mainScale N) (3 * N + ℓ)).instructions) = 2 * mainScale N
  rw [OracleCircuit.queryCount_append, OracleCircuit.queryCount_append, queryCount_liftCodes,
    queryCount_liftCodes, zero_add, zero_add]
  exact yzQuantumSampler_queryCount (mainScale N) (3 * N + ℓ)

/-- Final quantum state of `mainQuantumSampler` on `(N, [])` and oracle `O_bool`, typed directly at
`Qubits (yzSampWidth (mainScale N) (3 * N))`. -/
noncomputable def mainRunState (N : ℕ)
    (O_bool : BitString (yzSymBits (mainScale N)) → Bool) :
    Qubits (yzSampWidth (mainScale N) (3 * N)) :=
  mainQuantumSampler.run N []
    (fun (q : Fin (yzSymBits (mainScale N)) → Bool) (_ : Fin 1) => O_bool q)
    (ket (Fin.elim0 : Fin 0 → Bool))

theorem norm_mainRunState (N : ℕ)
    (O_bool : BitString (yzSymBits (mainScale N)) → Bool) :
    ‖mainRunState N O_bool‖ = 1 := by
  have h := (mainQuantumSampler.run N []
    (fun (q : Fin (yzSymBits (mainScale N)) → Bool) (_ : Fin 1) => O_bool q)).norm_map
    (ket (Fin.elim0 : Fin 0 → Bool))
  exact h.trans (norm_ket Fin.elim0)

/-- The exact explicit `N`-bit distribution `𝓓^(N)` sampled by `mainQuantumSampler` on `(N, [])`
with oracle `O_bool` (`HittingProof.tex:492-493`). -/
noncomputable def mainHardDist (N : ℕ)
    (O_bool : BitString (yzSymBits (mainScale N)) → Bool) : PMF (BitString N) :=
  measureOut (mainRunState N O_bool) (norm_mainRunState N O_bool)
    (yzPrefixReadout (mainScale N) (3 * N) N (mainQuantumSampler.wellFormed N 0).output_le)

/-- Exact quantum sampling: `mainQuantumSampler.output N []` equals `(mainHardDist N O_bool).map
List.ofFn` for every `N` and every oracle `O_bool`. -/
theorem mainQuantumSampler_output_eq_map (N : ℕ)
    (O_bool : BitString (yzSymBits (mainScale N)) → Bool) :
    mainQuantumSampler.output N []
        (fun (q : Fin (yzSymBits (mainScale N)) → Bool) (_ : Fin 1) => O_bool q)
        (ket (Fin.elim0 : Fin 0 → Bool)) (norm_ket Fin.elim0) =
      (mainHardDist N O_bool).map List.ofFn := by
  refine (UniformOracleCircuitFamily.output_eq mainQuantumSampler N []
    (fun (q : Fin (yzSymBits (mainScale N)) → Bool) (_ : Fin 1) => O_bool q)
    (ket (Fin.elim0 : Fin 0 → Bool)) (norm_ket Fin.elim0)).trans ?_
  have hfn :
      (fun y : Fin (yzSampWidth (mainScale N) (3 * N)) → Bool =>
        List.ofFn fun i : Fin N =>
          y (Fin.castLEEmb (mainQuantumSampler.wellFormed N 0).output_le i)) =
        List.ofFn ∘
          yzPrefixReadout (mainScale N) (3 * N) N
            (mainQuantumSampler.wellFormed N 0).output_le := by
    funext y
    simp only [Function.comp_apply]
    congr 1
    funext i
    exact (yzPrefixReadout_apply _ _ _ _ y i).symm
  exact (congrArg (measureOut (mainRunState N O_bool) (norm_mainRunState N O_bool)) hfn).trans
    (measureOut_map (mainRunState N O_bool) (norm_mainRunState N O_bool)
      (yzPrefixReadout (mainScale N) (3 * N) N (mainQuantumSampler.wellFormed N 0).output_le)
      List.ofFn).symm

private theorem mainRunState_eq {N : ℕ} (hn : 1 ≤ mainScale N)
    (O_bool : BitString (yzSymBits (mainScale N)) → Bool) :
    mainRunState N O_bool =
      Circuit.eval
        (Circuit.ofCodes (yzSampWidth (mainScale N) (3 * N))
          (yzPostStageCodes (mainScale N) (3 * N)))
        (groverState (mainScale N) (3 * N) (yzBlockOracle (mainScale N) O_bool)) := by
  let n := mainScale N
  let ℓ' := 3 * N
  let W := yzSampWidth n ℓ'
  have hn_le : n ≤ N := mainScale_le N
  have hPref := yzSampPrefW_eq n ℓ'
  have hX := yzSampXStart_eq n ℓ'
  have hA := yzSampAStart_eq n ℓ'
  have hU := yzSampUStart_eq n ℓ'
  have hAnc := yzSampAncStart_eq n ℓ'
  have hW := yzSampWidth_eq n ℓ'
  have hpref1 : 2 * n + 1 + ℓ' ≤ yzSampPrefW n ℓ' := by rw [hPref]; exact le_max_left _ _
  have hx1 : yzSampPrefW n ℓ' ≤ yzSampXStart n ℓ' := by rw [hX]; exact le_max_left _ _
  have hlenN : (encPair encUnary encBits (N, [])).length ≤ W := by
    simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply,
      List.length_nil]
    dsimp only [ℓ'] at hpref1; omega
  have hlenn : (encPair encUnary encBits (n, [])).length ≤ W := by
    simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply,
      List.length_nil]
    dsimp only [ℓ'] at hpref1; omega
  have hrun := UniformOracleCircuitFamily.run_ket mainQuantumSampler N []
    (fun (q : Fin (yzSymBits n) → Bool) (_ : Fin 1) => O_bool q) Fin.elim0
  refine hrun.trans ?_
  change Circuit.eval
    (OracleCircuit.toCircuit W (fun q (_ : Fin 1) => O_bool q)
      (liftCodes (clearPrefixCodes N) ++ liftCodes (clearPrefixCodes n) ++
        yzSamplerInstructionsOf n ℓ' (yzEncCirc n).code (yzDecCirc n).code))
    (ket (inputState W (encPair encUnary encBits (N, []) ++ List.ofFn Fin.elim0))) = _
  rw [yzSamplerInstructionsOf_eq, OracleCircuit.toCircuit_append,
    OracleCircuit.toCircuit_append, OracleCircuit.toCircuit_append, OracleCircuit.toCircuit_append,
    toCircuit_liftCodes, toCircuit_liftCodes, toCircuit_liftCodes,
    Cslib.Quantum.Circuit.eval_append, Cslib.Quantum.Circuit.eval_append,
    Cslib.Quantum.Circuit.eval_append, Cslib.Quantum.Circuit.eval_append]
  have hclN : IsClassical W (clearPrefixCodes N) := by
    rw [clearPrefixCodes_eq]; exact isClassical_setBitsCodes (by omega)
  have hcln : IsClassical W (clearPrefixCodes n) := by
    rw [clearPrefixCodes_eq]; exact isClassical_setBitsCodes (by omega)
  have hzero1 : classicalRun (clearPrefixCodes N)
      (inputState W (encPair encUnary encBits (N, []) ++ List.ofFn Fin.elim0)) =
      fun _ : Fin W => false := by
    refine funext_readBit fun q => ?_
    rw [clearPrefixCodes_eq, readBit_classicalRun_setBitsCodes (by omega)]
    simp only [List.ofFn_zero, List.append_nil, Nat.zero_le, zero_add, true_and, Nat.sub_zero]
    by_cases hqW : q < W
    · rw [readBit_of_lt _ hqW, readBit_of_lt _ hqW]
      simp only [inputState]
      split_ifs with hql
      · exact Bool.xor_self _
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hql), Option.getD_none]
    · rw [readBit_of_le _ (not_lt.mp hqW), readBit_of_le _ (not_lt.mp hqW),
        ite_eq_right (by omega)]
  have hzero2 : classicalRun (clearPrefixCodes n)
      (classicalRun (clearPrefixCodes n) (fun _ : Fin W => false)) = fun _ : Fin W => false := by
    refine funext_readBit fun q => ?_
    rw [clearPrefixCodes_eq, readBit_classicalRun_setBitsCodes (by omega),
      readBit_classicalRun_setBitsCodes (by omega)]
    have h0 : readBit (fun _ : Fin W => false) q = false := by
      by_cases hqW : q < W
      · rw [readBit_of_lt _ hqW]
      · rw [readBit_of_le _ (not_lt.mp hqW)]
    rw [h0]
    split_ifs <;> simp
  rw [Circuit.eval_ofCodes_ket hclN, hzero1, Circuit.eval_ofCodes_ket hcln,
    Circuit.eval_ofCodes_ket hcln, hzero2, yzPostStageCodes_eq]
  congr 1
  rw [groverState_eq_stage1]
  exact eval_yzStage1_ket ℓ' hn O_bool

/-! ### 3. Main Separation Theorem (`thm:main intro`, `intro.tex:34-38`) -/

private theorem outputDist_comapOutputs {σ : Signature} {l M K : ℕ}
    (G : Circuit σ l M) (f : Fin K → Fin M) (I : Interpretation σ Bool) :
    (G.comapOutputs f).outputDist I = (G.outputDist I).map (fun x i => x (f i)) := by
  rw [Circuit.outputDist, Circuit.outputDist, PMF.map_comp]
  rfl

/-- **Main Separation Theorem (`thm:main intro`)** (`intro.tex:34-38`, `HittingProof.tex:484-493`):
for every output length `N ≥ yzOutBits (2 ^ 30)`, letting `n = mainScale N` (`= Ω(√(N / log N))`),
`r = yzSymBits n`, `s = yzClassicalSizeBound n` (`= 2^{Ω(√N / (log N)^{3/2})}`), and
`ε = 2^{-⌊n/140⌋}` (`= 2^{-Ω(√(N / log N))}`):
1. `2 ^ 30 ≤ n` and `N < 128 · n² · (⌊log₂ N⌋ + 10)`.
2. For every oracle `O_bool : BitString r → Bool`, the uniform polynomial-size quantum oracle
   circuit `mainQuantumSampler` (making `2 n` queries) **exactly** samples `mainHardDist N O_bool`.
3. With probability at least `1 - 2 ε` over a uniform random Boolean oracle
   `O_bool : BitString r → Bool`, **every** classical oracle circuit
   `G : Circuit oracleSignature l N` of size at most `s` (for arbitrary randomness length `l : ℕ`)
   has total variation distance strictly greater than `1 - 2 ε` from `mainHardDist N O_bool`. -/
theorem main_separation_theorem {N : ℕ} (hN : yzOutBits (2 ^ 30) ≤ N) :
    let n := mainScale N
    let r := yzSymBits n
    let s := yzClassicalSizeBound n
    let ε : ℝ := ((2 : ℝ) ^ (n / 140))⁻¹
    2 ^ 30 ≤ n ∧
    N < 128 * n ^ 2 * (Nat.log 2 N + 10) ∧
    (∀ O_bool : BitString r → Bool,
      mainQuantumSampler.output N []
          (fun (q : Fin r → Bool) (_ : Fin 1) => O_bool q)
          (ket (Fin.elim0 : Fin 0 → Bool)) (norm_ket Fin.elim0) =
        (mainHardDist N O_bool).map List.ofFn) ∧
    (@unifProb (BitString r → Bool) _
      (fun O_bool : BitString r → Bool =>
        ∀ (l : ℕ) (G : Circuit oracleSignature l N), G.size ≤ s →
          1 - 2 * ε < tvDist (G.outputDist (fixedOracleInterp r O_bool))
            (mainHardDist N O_bool))
      (Classical.decPred _) ≥
        1 - 2 * ε) := by
  classical
  dsimp only
  set n := mainScale N
  set r := yzSymBits n
  set s := yzClassicalSizeBound n
  set ε : ℝ := ((2 : ℝ) ^ (n / 140))⁻¹
  have hn_ge : 2 ^ 30 ≤ n := le_mainScale hN
  have hN_ge1 : yzOutBits 1 ≤ N := by
    refine le_trans ?_ hN
    have hw1 : yzFieldDeg 1 ≤ yzFieldDeg (2 ^ 30) := by
      rw [yzFieldDeg_eq, yzFieldDeg_eq]
      exact Nat.add_le_add_right (Nat.log_mono_right (by norm_num)) 1
    rw [yzOutBits_eq, yzOutBits_eq, yzBlockBits_eq, yzBlockBits_eq, yzFolding_eq, yzFolding_eq]
    exact Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul (by norm_num) hw1)
  refine ⟨hn_ge, mainScale_sq_mul_log_gt hN_ge1, mainQuantumSampler_output_eq_map N, ?_⟩
  have hQ := yz_quantum_easiness_general (n := n) (3 * N) N (by omega)
    (yzOutBits_mainScale_le N) (mainQuantumSampler.wellFormed N 0).output_le
    (mainRunState N) (norm_mainRunState N) (mainRunState_eq (by omega))
  have hC := classical_lower_bound_hitting hn_ge
  let GoodQ : (BitString r → Bool) → Prop := fun O_bool =>
    let O := O_bool ∘ yzSymEnc n
    ∃ hC : (nullCodewords (yzCode n) O).Nonempty,
      tvDist (mainHardDist N O_bool)
        ((uniformFinsetPMF (nullCodewords (yzCode n) O) hC).map
          (yzPadBits n N ∘ yzCodewordEquiv n)) ≤ ε
  let GoodC : (BitString r → Bool) → Prop := fun O_bool =>
    let O := O_bool ∘ yzSymEnc n
    ∃ hC : (nullCodewords (yzCode n) O).Nonempty,
      2 ^ (n / 64) ≤ (nullCodewords (yzCode n) O).card ∧
      ∀ (l : ℕ) (G : Circuit oracleSignature l (yzOutBits n)), G.size ≤ s →
        1 - ((2 : ℝ) ^ (n / 128))⁻¹ <
          tvDist (G.outputDist (fixedOracleInterp r O_bool))
            ((uniformFinsetPMF (nullCodewords (yzCode n) O) hC).map (yzCodewordEquiv n))
  let Good : (BitString r → Bool) → Prop := fun O_bool =>
    ∀ (l : ℕ) (G : Circuit oracleSignature l N), G.size ≤ s →
      1 - 2 * ε < tvDist (G.outputDist (fixedOracleInterp r O_bool)) (mainHardDist N O_bool)
  have hGood_of : ∀ O_bool : BitString r → Bool, GoodQ O_bool → GoodC O_bool → Good O_bool := by
    intro O_bool hq hc l G hG
    obtain ⟨hC1, htvQ⟩ := hq
    obtain ⟨hC2, _, htvC⟩ := hc
    let proj : BitString N → BitString (yzOutBits n) :=
      fun x i => x (Fin.castLE (yzOutBits_mainScale_le N) i)
    let Gp : Circuit oracleSignature l (yzOutBits n) :=
      G.comapOutputs (Fin.castLE (yzOutBits_mainScale_le N))
    have hGp_size : Gp.size ≤ s := by simpa [Gp] using hG
    have hcl := htvC l Gp hGp_size
    have hGp_dist : Gp.outputDist (fixedOracleInterp r O_bool) =
        (G.outputDist (fixedOracleInterp r O_bool)).map proj :=
      outputDist_comapOutputs G (Fin.castLE (yzOutBits_mainScale_le N))
        (fixedOracleInterp r O_bool)
    have hproj_pad : proj ∘ (yzPadBits n N ∘ yzCodewordEquiv n) = yzCodewordEquiv n := by
      funext c i
      simp only [Function.comp_apply, proj]
      exact yzPadBits_apply_lt n N (yzCodewordEquiv n c)
        (Fin.castLE (yzOutBits_mainScale_le N) i) i.isLt
    have hmap_target :
        ((uniformFinsetPMF (nullCodewords (yzCode n) (O_bool ∘ yzSymEnc n)) hC1).map
            (yzPadBits n N ∘ yzCodewordEquiv n)).map proj =
          (uniformFinsetPMF (nullCodewords (yzCode n) (O_bool ∘ yzSymEnc n)) hC2).map
            (yzCodewordEquiv n) := by
      rw [PMF.map_comp, hproj_pad]
    have hdpi :
        tvDist (Gp.outputDist (fixedOracleInterp r O_bool))
            ((uniformFinsetPMF (nullCodewords (yzCode n) (O_bool ∘ yzSymEnc n)) hC2).map
              (yzCodewordEquiv n)) ≤
          tvDist (G.outputDist (fixedOracleInterp r O_bool))
            ((uniformFinsetPMF (nullCodewords (yzCode n) (O_bool ∘ yzSymEnc n)) hC1).map
              (yzPadBits n N ∘ yzCodewordEquiv n)) := by
      rw [hGp_dist, ← hmap_target]
      exact Cslib.Probability.PMF.dist_map_le _ _ proj
    have htri :
        tvDist (G.outputDist (fixedOracleInterp r O_bool))
            ((uniformFinsetPMF (nullCodewords (yzCode n) (O_bool ∘ yzSymEnc n)) hC1).map
              (yzPadBits n N ∘ yzCodewordEquiv n)) ≤
          tvDist (G.outputDist (fixedOracleInterp r O_bool)) (mainHardDist N O_bool) +
            tvDist (mainHardDist N O_bool)
              ((uniformFinsetPMF (nullCodewords (yzCode n) (O_bool ∘ yzSymEnc n)) hC1).map
                (yzPadBits n N ∘ yzCodewordEquiv n)) :=
      dist_triangle _ _ _
    have hε_mono : ((2 : ℝ) ^ (n / 128))⁻¹ ≤ ε :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    linarith
  have hnot_eq : ∀ (P : (BitString r → Bool) → Prop) [DecidablePred P]
      [dnot : DecidablePred fun O_bool => ¬P O_bool],
      @unifProb _ _ (fun O_bool => ¬P O_bool) dnot = 1 - unifProb P := fun P _ dnot => by
    simp only [unifProb_eq]
    have hfilt : @Finset.filter _ (fun O_bool => ¬P O_bool) dnot Finset.univ =
        Finset.univ.filter (fun O_bool => ¬P O_bool) := by
      ext x
      simp
    rw [hfilt]
    have hnat : (Finset.univ.filter P).card +
        (Finset.univ.filter fun O_bool => ¬P O_bool).card =
        Fintype.card (BitString r → Bool) := by
      simpa using Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := P)
    have hr : ((Finset.univ.filter P).card : ℝ) +
        ((Finset.univ.filter fun O_bool => ¬P O_bool).card : ℝ) =
        (Fintype.card (BitString r → Bool) : ℝ) := by exact_mod_cast hnat
    have hne : (Fintype.card (BitString r → Bool) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [eq_sub_iff_add_eq, add_comm, ← add_div, hr, div_self hne]
  have hnotGood_le : unifProb (fun O_bool => ¬Good O_bool) ≤
      unifProb (fun O_bool => ¬GoodQ O_bool) + unifProb (fun O_bool => ¬GoodC O_bool) := by
    simp only [unifProb_eq, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hsub : (Finset.univ.filter fun O_bool => ¬Good O_bool) ⊆
        (Finset.univ.filter fun O_bool => ¬GoodQ O_bool) ∪
          (Finset.univ.filter fun O_bool => ¬GoodC O_bool) := by
      intro O_bool hO
      have hng := (Finset.mem_filter.mp hO).2
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hq : GoodQ O_bool
      · exact Or.inr ⟨Finset.mem_univ _, fun hc => hng (hGood_of O_bool hq hc)⟩
      · exact Or.inl ⟨Finset.mem_univ _, hq⟩
    have hnat : (Finset.univ.filter fun O_bool => ¬Good O_bool).card ≤
        (Finset.univ.filter fun O_bool => ¬GoodQ O_bool).card +
          (Finset.univ.filter fun O_bool => ¬GoodC O_bool).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    exact_mod_cast hnat
  have hGoodQ_ge : unifProb GoodQ ≥ 1 - ε :=
    hQ.trans (@unifProb_mono _ _ _ _ (Classical.decPred _) _ fun _ h => h)
  have hGoodC_ge : unifProb GoodC ≥ 1 - 2 * ((2 : ℝ) ^ n)⁻¹ :=
    hC.trans (@unifProb_mono _ _ _ _ (Classical.decPred _) _ fun _ h => h)
  have h2n_le : 2 * ((2 : ℝ) ^ n)⁻¹ ≤ ε := by
    dsimp only [ε]
    rw [mul_inv_le_iff₀ (by positivity), le_inv_mul_iff₀ (by positivity)]
    have hexp : n / 140 + 1 ≤ n := by omega
    calc (2 : ℝ) ^ (n / 140) * 2 = (2 : ℝ) ^ (n / 140 + 1) := (pow_succ 2 _).symm
      _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hexp
  have hGood_ge : unifProb Good ≥ 1 - 2 * ε := by
    rw [hnot_eq Good, hnot_eq GoodQ, hnot_eq GoodC] at hnotGood_le
    linarith
  exact hGood_ge.trans (@unifProb_mono _ _ _ _ _ (Classical.decPred _) fun _ h => h)

/-! ### 4. Unconditional non-degenerate joint non-vacuity witnesses -/

/-- Non-vacuity witness for `yzCode` and `yzCode_isListRecoverable`: at `n = 3`, `yzCode 3` is a
non-trivial linear code with `|yzCode 3| > 1` satisfying `IsListRecoverable`. -/
theorem witness_yzCode_nontrivial :
    1 < (yzCode 3).card ∧
      IsListRecoverable (yzCode 3) (2 ^ (3 / 25)) ((2 ^ yzFieldDeg 3) ^ 3)
        ((15 * 3 + 15) / 16) := by
  refine ⟨?_, yzCode_isListRecoverable (by omega) (by omega) (by omega)⟩
  rw [card_yzCode, ← pow_mul, yzDim_eq]
  have hw := yzFieldDeg_ge_two 3
  exact Nat.one_lt_pow (by nlinarith) (by norm_num)

/-- Non-vacuity witness for `main_separation_theorem`: at concrete scale `N = yzOutBits (2 ^ 30)`,
the hypotheses hold unconditionally, `yzClassicalSizeBound (mainScale N) > 1`, the error parameter
satisfies `0 < 2 * ε < 1 / 2`, and `main_separation_theorem` yields a strictly positive (> 1/2)
probability of separation against all subexponential-size classical oracle circuits. -/
theorem witness_main_separation_nontrivial :
    let N := yzOutBits (2 ^ 30)
    let n := mainScale N
    let r := yzSymBits n
    let s := yzClassicalSizeBound n
    let ε : ℝ := ((2 : ℝ) ^ (n / 140))⁻¹
    1 < s ∧ 0 < ε ∧ 2 * ε < 1 / 2 ∧
    (@unifProb (BitString r → Bool) _
      (fun O_bool : BitString r → Bool =>
        ∀ (l : ℕ) (G : Circuit oracleSignature l N), G.size ≤ s →
          1 - 2 * ε < tvDist (G.outputDist (fixedOracleInterp r O_bool))
            (mainHardDist N O_bool))
      (Classical.decPred _) > 1 / 2) := by
  classical
  dsimp only
  set N := yzOutBits (2 ^ 30)
  set n := mainScale N
  have hmain := main_separation_theorem (N := N) le_rfl
  obtain ⟨hn_ge, _, _, hprob⟩ := hmain
  have hs_gt : 1 < yzClassicalSizeBound n := by
    rw [yzClassicalSizeBound_eq]
    have hw_le : yzFieldDeg n ≤ 2 * Nat.log 2 n + 8 := (yzFieldDeg_bounds_nat (by omega)).2
    have hn_eq : n = 2 ^ 30 := by
      refine le_antisymm ?_ hn_ge
      have hlt : yzOutBits (2 ^ 30) < yzOutBits (2 ^ 30 + 1) := by
        have hw_mono : yzFieldDeg (2 ^ 30) ≤ yzFieldDeg (2 ^ 30 + 1) := by
          rw [yzFieldDeg_eq, yzFieldDeg_eq]
          exact Nat.add_le_add_right (Nat.log_mono_right (by norm_num)) 1
        rw [yzOutBits_eq, yzOutBits_eq, yzBlockBits_eq, yzBlockBits_eq, yzFolding_eq, yzFolding_eq]
        have hw2 := yzFieldDeg_ge_two (2 ^ 30)
        nlinarith
      by_contra hgt
      push Not at hgt
      have hmono : yzOutBits (2 ^ 30 + 1) ≤ yzOutBits n := by
        have hw_mono : yzFieldDeg (2 ^ 30 + 1) ≤ yzFieldDeg n := by
          rw [yzFieldDeg_eq, yzFieldDeg_eq]
          exact Nat.add_le_add_right (Nat.log_mono_right (by nlinarith)) 1
        rw [yzOutBits_eq, yzOutBits_eq, yzBlockBits_eq, yzBlockBits_eq, yzFolding_eq, yzFolding_eq]
        exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) hw_mono)
      have hle : yzOutBits n ≤ yzOutBits (2 ^ 30) := yzOutBits_mainScale_le N
      omega
    have hlog : Nat.log 2 n = 30 := by rw [hn_eq, Nat.log_pow (by norm_num)]
    have hw_ub : yzFieldDeg n ≤ 68 := by omega
    have hpos_exp : 1 ≤ n / (256 * yzFieldDeg n) / 100 := by
      have hmul : 256 * yzFieldDeg n ≤ 256 * 68 := Nat.mul_le_mul_left 256 hw_ub
      have h1 : 100 ≤ n / (256 * yzFieldDeg n) := by
        refine (Nat.le_div_iff_mul_le (by have := yzFieldDeg_ge_two n; omega)).mpr ?_
        have hn_val : n = 1073741824 := by rw [hn_eq]; norm_num
        omega
      omega
    exact Nat.one_lt_pow (by omega) (by norm_num)
  have hε_pos : (0 : ℝ) < ((2 : ℝ) ^ (n / 140))⁻¹ := by positivity
  have h2ε_lt : 2 * ((2 : ℝ) ^ (n / 140))⁻¹ < 1 / 2 := by
    have hpow : (8 : ℝ) ≤ (2 : ℝ) ^ (n / 140) := by
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (2 : ℝ) ^ (n / 140) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hinv : ((2 : ℝ) ^ (n / 140))⁻¹ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hpow
    linarith
  refine ⟨hs_gt, hε_pos, h2ε_lt, ?_⟩
  have hgt : 1 / 2 < 1 - 2 * ((2 : ℝ) ^ (n / 140))⁻¹ := by linarith
  exact lt_of_lt_of_le hgt hprob

end Papers.arxiv_2510_03645
