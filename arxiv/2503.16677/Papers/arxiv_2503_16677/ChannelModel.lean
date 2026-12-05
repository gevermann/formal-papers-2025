module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiewei Feng, Ken R. Duffy, Muriel Médard,
   "Leveraging Code Structure to Improve Soft Output for GRAND, GCD, OSD, and SCL",
   arXiv:2503.16677 (v2), https://arxiv.org/abs/2503.16677. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.InformationTheory.Coding.Binary.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Soft-Input Channel Model, Noise Effect Likelihoods, and Soft-Output Formulae

This module formalizes Section II (`\label{sec_preliminary}`) of J. Feng, K. R. Duffy, and
M. Médard, *"Leveraging Code Structure to Improve Soft Output for GRAND, GCD, OSD, and SCL"*
(`arXiv:2503.16677v2`, `ITW_2026.tex`), together with the binary parity and Hamming-weight
foundations on
`Fin n → ZMod 2` connecting the paper's parity operator $\Phi$ to `TauCeti.BinaryCode.IsEven` and
`TauCeti.singleParityCheckCode`.

## Main declarations

- `Papers.«arxiv-2503.16677».wordParity`: binary word parity $\Phi(z^n) = \bigoplus_{i=1}^n z_i$ on
  `Fin n → ZMod 2`, bridged to `hammingNorm`, `TauCeti.singleParityCheckCode`, and
  `TauCeti.BinaryCode.IsEven`.
- `Papers.«arxiv-2503.16677».card_filter_wordParity_eq`: for $n \ge 1$, each parity class
  $\{z \in \mathbb{F}_2^n : \Phi(z) = p\}$ has cardinality $2^{n - 1}$.
- `Papers.«arxiv-2503.16677».llr`, `Papers.«arxiv-2503.16677».reliability`,
  `Papers.«arxiv-2503.16677».hardDecisionBit`, `Papers.«arxiv-2503.16677».hardDecisionWord`,
  `Papers.«arxiv-2503.16677».noiseEffect`, `Papers.«arxiv-2503.16677».bitErrorProb`: channel
  log-likelihood ratio, bit reliability $\Gamma$, hard demodulation $Y^n$, noise effect
  $Z^n = Y^n \oplus X^n$, and bit error probability $B_i = e^{-\Gamma_i} / (1 + e^{-\Gamma_i})$.
- `Papers.«arxiv-2503.16677».noiseLikelihood`,
  `Papers.«arxiv-2503.16677».noiseLikelihood_eq_prod_sub_mul_prod_div`,
  `Papers.«arxiv-2503.16677».noiseLikelihood_bitErrorProb_eq_prod_mul_exp`,
  `Papers.«arxiv-2503.16677».sum_noiseLikelihood_univ`,
  `Papers.«arxiv-2503.16677».memorylessChannelLikelihood`,
  `Papers.«arxiv-2503.16677».memorylessChannelLikelihood_eq_prod_mul_noiseLikelihood`: posterior
  likelihood $p_{Z^n|R^n}(z^n|r^n)$ of a binary noise effect sequence, its product-ratio and
  exponential-reliability factorizations, normalization over $\mathbb{F}_2^n$, and exact bridge to
  the memoryless channel conditional density $f_{R^n|X^n}(r^n|x^n)$.
- `Papers.«arxiv-2503.16677».mapSoftOutput`, `Papers.«arxiv-2503.16677».forneySoftOutput`,
  `Papers.«arxiv-2503.16677».soGrand`: exact maximum a posteriori soft output, Forney's
  list-decoding soft-output approximation, and the SO-GRAND blockwise soft-output formula.

## Source correspondence

- `ITW_2026.tex`, Section II (`\label{sec_preliminary}`):
  - Equation (1) (`\label{LLR_formula}`): `llr`, `reliability`, `hardDecisionBit`,
    `hardDecisionWord`, `noiseEffect`, `bitErrorProb`.
  - Equation (2) (`\label{noiseprob}`): `noiseLikelihood`,
    `noiseLikelihood_eq_prod_sub_mul_prod_div`, `noiseLikelihood_bitErrorProb_eq_prod_mul_exp`,
    `sum_noiseLikelihood_univ`, `memorylessChannelLikelihood`,
    `memorylessChannelLikelihood_eq_prod_mul_noiseLikelihood`.
  - Equation (3) (`\label{eq_trueSO}`): `mapSoftOutput`, `mapSoftOutput_nonneg`,
    `mapSoftOutput_le_one`, `sum_mapSoftOutput_eq_one`, `mapSoftOutput_mul_const`,
    `mapSoftOutput_memorylessChannelLikelihood_eq`.
  - Equation (4) (`\label{eq_ForneySO}`): `forneySoftOutput`,
    `forneySoftOutput_eq_mapSoftOutput_of_unvisited_zero`, `mapSoftOutput_le_forneySoftOutput`.
  - Equation (SO-I) (`\label{eq_SOGRAND}`): `soGrand`, `soGrand_nonneg`, `soGrand_le_one`,
    `soGrand_eq_mapSoftOutput_of_unvisited_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2503_16677

open Finset TauCeti

/-! ### Binary Word Parity and Even Codebook Structure -/

/-- The parity $\Phi(z^n) = \bigoplus_{i=1}^n z_i \in \mathbb{F}_2$ of a binary word
`z : Fin n → ZMod 2`. -/
def wordParity {n : ℕ} (z : Fin n → ZMod 2) : ZMod 2 :=
  ∑ i : Fin n, z i

/-- Definitional unfolding of `wordParity`. -/
theorem wordParity_def {n : ℕ} (z : Fin n → ZMod 2) :
    wordParity z = ∑ i : Fin n, z i :=
  rfl

@[simp]
theorem wordParity_zero (n : ℕ) : wordParity (0 : Fin n → ZMod 2) = 0 := by
  simp [wordParity_def]

@[simp]
theorem wordParity_add {n : ℕ} (x z : Fin n → ZMod 2) :
    wordParity (x + z) = wordParity x + wordParity z := by
  simp [wordParity_def, Finset.sum_add_distrib]

@[simp]
theorem wordParity_sub {n : ℕ} (x z : Fin n → ZMod 2) :
    wordParity (x - z) = wordParity x - wordParity z := by
  simp [wordParity_def, Finset.sum_sub_distrib]

@[simp]
theorem wordParity_neg {n : ℕ} (z : Fin n → ZMod 2) :
    wordParity (-z) = wordParity z := by
  have h : -z = z := by
    ext i
    have h2 : ∀ a : ZMod 2, -a = a := by decide
    exact h2 (z i)
  rw [h]

/-- Every element of `ZMod 2` is either `0` or `1`. -/
theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 :=
  (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a

/-- In `ZMod 2`, every element is its own additive inverse (`a + a = 0`). -/
theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

/-- In `ZMod 2`, subtraction coincides with addition (`a - b = a + b`). -/
theorem zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  fin_cases a <;> fin_cases b <;> decide

/-- Adding a binary word to itself yields parity `0`. -/
theorem wordParity_add_self {n : ℕ} (z : Fin n → ZMod 2) :
    wordParity (z + z) = 0 := by
  rw [wordParity_add, zmod2_add_self]

/-- The parity $\Phi(z^n)$ in `ZMod 2` equals the natural-number cast of the Hamming weight
`hammingNorm z`. -/
theorem wordParity_eq_hammingNorm_cast {n : ℕ} (z : Fin n → ZMod 2) :
    wordParity z = (hammingNorm z : ZMod 2) := by
  have h := TauCeti.dotProduct_one_eq_hammingNorm z
  simpa [wordParity_def, dotProduct] using h

/-- A binary word has parity `0` in `ZMod 2` if and only if its Hamming weight is even. -/
theorem wordParity_eq_zero_iff_even {n : ℕ} (z : Fin n → ZMod 2) :
    wordParity z = 0 ↔ Even (hammingNorm z) := by
  rw [wordParity_eq_hammingNorm_cast, ZMod.natCast_eq_zero_iff_even]

/-- A binary word has parity `1` in `ZMod 2` if and only if its Hamming weight is odd. -/
theorem wordParity_eq_one_iff_odd {n : ℕ} (z : Fin n → ZMod 2) :
    wordParity z = 1 ↔ Odd (hammingNorm z) := by
  rw [← Nat.not_even_iff_odd, ← wordParity_eq_zero_iff_even]
  rcases zmod2_eq_zero_or_one (wordParity z) with h | h <;> simp [h]

/-- Membership in `TauCeti.singleParityCheckCode (ZMod 2) (Fin n)` is equivalent to
`wordParity z = 0`. -/
theorem mem_singleParityCheckCode_iff_wordParity_eq_zero {n : ℕ} (z : Fin n → ZMod 2) :
    z ∈ TauCeti.singleParityCheckCode (ZMod 2) (Fin n) ↔ wordParity z = 0 := by
  simp [TauCeti.mem_singleParityCheckCode, wordParity_def]

/-- A binary linear code `C : TauCeti.LinearCode (ZMod 2) (Fin n)` satisfies
`TauCeti.BinaryCode.IsEven C` if and only if every codeword has parity `0`. -/
theorem isEven_iff_forall_wordParity_eq_zero {n : ℕ}
    (C : TauCeti.LinearCode (ZMod 2) (Fin n)) :
    TauCeti.BinaryCode.IsEven C ↔ ∀ x ∈ C, wordParity x = 0 := by
  simp only [TauCeti.BinaryCode.isEven_iff, wordParity_eq_zero_iff_even]

/-- Flipping coordinate `0` of a binary word of length $n \ge 1$ toggles its parity by $+1$. -/
def flipFirstBit {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  z + Pi.single ⟨0, hn⟩ 1

/-- `flipFirstBit` is an involution on `Fin n → ZMod 2`. -/
theorem flipFirstBit_involutive {n : ℕ} (hn : 1 ≤ n) :
    Function.Involutive (flipFirstBit hn) := by
  intro z
  ext i
  dsimp [flipFirstBit]
  rw [add_assoc, zmod2_add_self, add_zero]

/-- Applying `flipFirstBit` adds `1` to `wordParity`. -/
theorem wordParity_flipFirstBit {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ZMod 2) :
    wordParity (flipFirstBit hn z) = wordParity z + 1 := by
  rw [flipFirstBit, wordParity_add, wordParity_def (Pi.single ⟨0, hn⟩ 1)]
  simp [Pi.single_apply]

private lemma zmod2_ne_iff_eq_add_one (a p : ZMod 2) : ¬a = p ↔ a = p + 1 :=
  (by decide : ∀ a p : ZMod 2, ¬a = p ↔ a = p + 1) a p

/-- For $n \ge 1$ and either parity $p \in \mathbb{F}_2$, the number of binary words of length $n$
with parity $p$ is $2^{n - 1}$. -/
theorem card_filter_wordParity_eq {n : ℕ} (hn : 1 ≤ n) (p : ZMod 2) :
    #{z : Fin n → ZMod 2 | wordParity z = p} = 2 ^ (n - 1) := by
  let S : Finset (Fin n → ZMod 2) := Finset.univ.filter (fun z ↦ wordParity z = p)
  let T : Finset (Fin n → ZMod 2) := Finset.univ.filter (fun z ↦ wordParity z = p + 1)
  change #S = 2 ^ (n - 1)
  have hbij : #S = #T := by
    refine Finset.card_bij (fun z _ ↦ flipFirstBit hn z) ?_ ?_ ?_
    · intro z hz
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      rw [wordParity_flipFirstBit, hz]
    · intro z₁ _ z₂ _ h
      have := congrArg (flipFirstBit hn) h
      simpa [flipFirstBit_involutive hn z₁, flipFirstBit_involutive hn z₂] using this
    · intro z hz
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      refine ⟨flipFirstBit hn z, ?_, flipFirstBit_involutive hn z⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, wordParity_flipFirstBit, hz,
        add_assoc, zmod2_add_self, add_zero]
  have hcompl : Sᶜ = T := by
    ext z
    simp only [S, T, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
    exact zmod2_ne_iff_eq_add_one (wordParity z) p
  have hsum : #S + #T = 2 ^ n := by
    rw [← hcompl, Finset.card_add_card_compl, Fintype.card_pi, Finset.prod_const,
      Finset.card_fin, ZMod.card]
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rcases Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
    simp [pow_succ']
  omega

/-! ### Channel Log-Likelihood Ratio, Hard Decisions, and Noise Effect Distribution -/

/-- Log-likelihood ratio $\mathrm{LLR}(r) = \log(f_{R|X}(r|1) / f_{R|X}(r|0))$ of a received symbol
with conditional likelihoods `f0 = f_{R|X}(r|0)` and `f1 = f_{R|X}(r|1)` (eq. 1). -/
noncomputable def llr (f0 f1 : ℝ) : ℝ :=
  Real.log (f1 / f0)

/-- Definitional unfolding of `llr`. -/
theorem llr_def (f0 f1 : ℝ) : llr f0 f1 = Real.log (f1 / f0) :=
  rfl

/-- Reliability $\Gamma = |\mathrm{LLR}|$ of a received symbol. -/
def reliability (llrVal : ℝ) : ℝ :=
  |llrVal|

/-- Definitional unfolding of `reliability`. -/
theorem reliability_def (llrVal : ℝ) : reliability llrVal = |llrVal| :=
  rfl

@[simp]
theorem reliability_nonneg (llrVal : ℝ) : 0 ≤ reliability llrVal :=
  abs_nonneg llrVal

/-- Hard-demodulated bit $Y_i \in \mathbb{F}_2$ extracted from a log-likelihood ratio: `1` when
the LLR is nonnegative and `0` when negative. -/
noncomputable def hardDecisionBit (llrVal : ℝ) : ZMod 2 :=
  if 0 ≤ llrVal then 1 else 0

/-- Hard-demodulated binary word $Y^n \in \mathbb{F}_2^n$ extracted coordinatewise from a vector of
log-likelihood ratios. -/
noncomputable def hardDecisionWord {n : ℕ} (llrVec : Fin n → ℝ) : Fin n → ZMod 2 :=
  fun i ↦ hardDecisionBit (llrVec i)

/-- Binary noise effect $Z^n = Y^n \oplus X^n \in \mathbb{F}_2^n$, the bitwise difference in
$\mathbb{F}_2^n$ between the hard decision bits $Y^n$ and the transmitted codeword $X^n$. -/
def noiseEffect {n : ℕ} (y x : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  y + x

/-- Definitional unfolding of `noiseEffect`. -/
theorem noiseEffect_def {n : ℕ} (y x : Fin n → ZMod 2) : noiseEffect y x = y + x :=
  rfl

@[simp]
theorem noiseEffect_self {n : ℕ} (y : Fin n → ZMod 2) : noiseEffect y y = 0 := by
  ext i
  exact zmod2_add_self (y i)

@[simp]
theorem noiseEffect_involutive {n : ℕ} (y x : Fin n → ZMod 2) :
    noiseEffect y (noiseEffect y x) = x := by
  ext i
  dsimp [noiseEffect]
  rw [← add_assoc, zmod2_add_self, zero_add]

theorem noiseEffect_symm {n : ℕ} (y x : Fin n → ZMod 2) :
    noiseEffect y x = noiseEffect x y :=
  add_comm y x

/-- Bit error probability $B_i = e^{-\Gamma_i} / (1 + e^{-\Gamma_i})$ of a hard-decision bit with
reliability $\Gamma_i$. -/
noncomputable def bitErrorProb (γ : ℝ) : ℝ :=
  Real.exp (-γ) / (1 + Real.exp (-γ))

/-- Definitional unfolding of `bitErrorProb`. -/
theorem bitErrorProb_def (γ : ℝ) :
    bitErrorProb γ = Real.exp (-γ) / (1 + Real.exp (-γ)) :=
  rfl

@[simp]
theorem bitErrorProb_zero : bitErrorProb 0 = 1 / 2 := by
  rw [bitErrorProb_def, neg_zero, Real.exp_zero]
  norm_num

/-- For any real reliability $\gamma$, `bitErrorProb γ` is strictly positive. -/
theorem bitErrorProb_pos (γ : ℝ) : 0 < bitErrorProb γ := by
  rw [bitErrorProb_def]
  positivity

/-- The complementary bit success probability is $1 - B_i = 1 / (1 + e^{-\Gamma_i})$. -/
theorem one_sub_bitErrorProb (γ : ℝ) :
    1 - bitErrorProb γ = 1 / (1 + Real.exp (-γ)) := by
  rw [bitErrorProb_def]
  have hpos : 1 + Real.exp (-γ) ≠ 0 := by positivity
  field_simp
  ring

/-- For any real reliability $\gamma$, $1 - \mathrm{bitErrorProb}(\gamma) > 0$. -/
theorem one_sub_bitErrorProb_pos (γ : ℝ) : 0 < 1 - bitErrorProb γ := by
  rw [one_sub_bitErrorProb]
  positivity

/-- For any real reliability $\gamma$, $\mathrm{bitErrorProb}(\gamma) < 1$. -/
theorem bitErrorProb_lt_one (γ : ℝ) : bitErrorProb γ < 1 := by
  linarith [one_sub_bitErrorProb_pos γ]

/-- For non-negative reliability $\gamma \ge 0$, $\mathrm{bitErrorProb}(\gamma) \le 1 / 2$. -/
theorem bitErrorProb_le_half {γ : ℝ} (hγ : 0 ≤ γ) : bitErrorProb γ ≤ 1 / 2 := by
  rw [bitErrorProb_def, div_le_iff₀ (by positivity)]
  have hexp : Real.exp (-γ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith

/-- Odds ratio $B_i / (1 - B_i) = e^{-\Gamma_i}$ used in equation (2). -/
theorem bitErrorProb_div_one_sub (γ : ℝ) :
    bitErrorProb γ / (1 - bitErrorProb γ) = Real.exp (-γ) := by
  rw [one_sub_bitErrorProb, bitErrorProb_def]
  have hpos : 1 + Real.exp (-γ) ≠ 0 := by positivity
  field_simp

/-- The parity-check factor $1 - 2 B_i$ equals $(1 - e^{-\Gamma_i}) / (1 + e^{-\Gamma_i})$. -/
theorem one_sub_two_mul_bitErrorProb (γ : ℝ) :
    1 - 2 * bitErrorProb γ = (1 - Real.exp (-γ)) / (1 + Real.exp (-γ)) := by
  rw [bitErrorProb_def]
  have hpos : 1 + Real.exp (-γ) ≠ 0 := by positivity
  field_simp
  ring

theorem one_sub_two_mul_bitErrorProb_zero :
    1 - 2 * bitErrorProb 0 = 0 := by
  simp

/-- Posterior likelihood $p_{Z^n|R^n}(z^n|r^n) = \prod_{i=1}^n (1 - B_i)^{1 - z_i} B_i^{z_i}$
of a binary noise effect sequence $z^n \in \mathbb{F}_2^n$ given per-bit error probabilities
$B : \mathrm{Fin}\ n \to \mathbb{R}$ (eq. 2). -/
def noiseLikelihood {n : ℕ} (B : Fin n → ℝ) (z : Fin n → ZMod 2) : ℝ :=
  ∏ i : Fin n, if z i = 0 then 1 - B i else B i

/-- Definitional unfolding of `noiseLikelihood`. -/
theorem noiseLikelihood_def {n : ℕ} (B : Fin n → ℝ) (z : Fin n → ZMod 2) :
    noiseLikelihood B z = ∏ i : Fin n, if z i = 0 then 1 - B i else B i :=
  rfl

@[simp]
theorem noiseLikelihood_zero {n : ℕ} (B : Fin n → ℝ) :
    noiseLikelihood B 0 = ∏ i : Fin n, (1 - B i) := by
  simp [noiseLikelihood_def]

/-- When $B_i \in [0, 1]$ for all $i$, `noiseLikelihood B z ≥ 0`. -/
theorem noiseLikelihood_nonneg {n : ℕ} {B : Fin n → ℝ}
    (hB0 : ∀ i, 0 ≤ B i) (hB1 : ∀ i, B i ≤ 1) (z : Fin n → ZMod 2) :
    0 ≤ noiseLikelihood B z := by
  rw [noiseLikelihood_def]
  refine Finset.prod_nonneg fun i _ ↦ ?_
  split_ifs
  · linarith [hB1 i]
  · exact hB0 i

/-- When $B_i \in (0, 1)$ for all $i$, `noiseLikelihood B z > 0`. -/
theorem noiseLikelihood_pos {n : ℕ} {B : Fin n → ℝ}
    (hB0 : ∀ i, 0 < B i) (hB1 : ∀ i, B i < 1) (z : Fin n → ZMod 2) :
    0 < noiseLikelihood B z := by
  rw [noiseLikelihood_def]
  refine Finset.prod_pos fun i _ ↦ ?_
  split_ifs
  · linarith [hB1 i]
  · exact hB0 i

/-- Product-ratio factorization of `noiseLikelihood` (first equality of eq. 2,
`\label{noiseprob}`):
$p_{Z^n|R^n}(z^n|r^n) = (\prod_{i=1}^n (1 - B_i)) \prod_{i : z_i = 1} \frac{B_i}{1 - B_i}$. -/
theorem noiseLikelihood_eq_prod_sub_mul_prod_div {n : ℕ} {B : Fin n → ℝ}
    (hB1 : ∀ i, B i ≠ 1) (z : Fin n → ZMod 2) :
    noiseLikelihood B z =
      (∏ i : Fin n, (1 - B i)) *
        ∏ i ∈ Finset.univ.filter (fun i ↦ z i = 1), (B i / (1 - B i)) := by
  rw [noiseLikelihood_def, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ z i = 1)]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ z i = 1) (fun i ↦ 1 - B i)]
  rw [mul_right_comm, ← Finset.prod_mul_distrib]
  congr 1
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hne : (1 : ZMod 2) ≠ 0 := by decide
    simp only [hi, hne, ↓reduceIte]
    have hsub : 1 - B i ≠ 0 := sub_ne_zero.mpr (Ne.symm (hB1 i))
    exact (mul_div_cancel₀ (B i) hsub).symm
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases zmod2_eq_zero_or_one (z i) with hz0 | hz1
    · simp [hz0]
    · exact False.elim (hi hz1)

/-- Exponential-reliability form of `noiseLikelihood` (second equality of eq. 2,
`\label{noiseprob}`): for $B_i = e^{-\Gamma_i} / (1 + e^{-\Gamma_i})$,
$p_{Z^n|R^n}(z^n|r^n) = (\prod_{i=1}^n (1 - B_i)) \exp(-\sum_{i=1}^n \Gamma_i z_i)$. -/
theorem noiseLikelihood_bitErrorProb_eq_prod_mul_exp {n : ℕ} (γ : Fin n → ℝ)
    (z : Fin n → ZMod 2) :
    noiseLikelihood (fun i ↦ bitErrorProb (γ i)) z =
      (∏ i : Fin n, (1 - bitErrorProb (γ i))) *
        Real.exp (-∑ i : Fin n, γ i * ((z i).val : ℝ)) := by
  rw [noiseLikelihood_eq_prod_sub_mul_prod_div (fun i ↦ (bitErrorProb_lt_one (γ i)).ne)]
  congr 1
  simp_rw [bitErrorProb_div_one_sub, ← Real.exp_sum, ← Finset.sum_neg_distrib]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ z i = 1)
    (fun i ↦ -(γ i * ((z i).val : ℝ)))]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬z i = 1), -(γ i * ((z i).val : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases zmod2_eq_zero_or_one (z i) with hz0 | hz1
    · simp [hz0]
    · exact False.elim (hi hz1)
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rw [hi, ZMod.val_one, Nat.cast_one, mul_one]

/-- Product-sum expansion over $\mathbb{F}_2^n$: for $a, b : \mathrm{Fin}\ n \to \mathbb{R}$,
$\sum_{z \in \mathbb{F}_2^n} \prod_{i=1}^n (\text{if } z_i = 0 \text{ then } a_i \text{ else } b_i)$
equals $\prod_{i=1}^n (a_i + b_i)$. -/
theorem sum_prod_ite_zmod2 {n : ℕ} (a b : Fin n → ℝ) :
    (∑ z : Fin n → ZMod 2, ∏ i : Fin n, if z i = 0 then a i else b i) =
      ∏ i : Fin n, (a i + b i) := by
  have hsum : ∀ i : Fin n, (∑ c : ZMod 2, if c = 0 then a i else b i) = a i + b i := by
    intro i
    rw [Fintype.sum_eq_add (0 : ZMod 2) (1 : ZMod 2) (by decide)]
    · simp
    · intro c hc
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · exact False.elim (hc.1 rfl)
      · exact False.elim (hc.2 rfl)
  simp_rw [← hsum]
  exact (Fintype.prod_sum fun i c ↦ if c = (0 : ZMod 2) then a i else b i).symm

/-- The noise effect likelihoods `noiseLikelihood B z` sum to $1$ over $\mathbb{F}_2^n$. -/
@[simp]
theorem sum_noiseLikelihood_univ {n : ℕ} (B : Fin n → ℝ) :
    ∑ z : Fin n → ZMod 2, noiseLikelihood B z = 1 := by
  simp_rw [noiseLikelihood_def, sum_prod_ite_zmod2, sub_add_cancel, Finset.prod_const_one]

/-- Memoryless channel conditional likelihood
$f_{R^n|X^n}(r^n|x^n) = \prod_{i=1}^n f_{R|X}(r_i|x_i)$ given per-bit conditional likelihoods
`f0 i = f_{R|X}(r_i|0)` and `f1 i = f_{R|X}(r_i|1)` (Section II, lines 105–124). -/
def memorylessChannelLikelihood {n : ℕ} (f0 f1 : Fin n → ℝ) (x : Fin n → ZMod 2) : ℝ :=
  ∏ i : Fin n, if x i = 0 then f0 i else f1 i

/-- Definitional unfolding of `memorylessChannelLikelihood`. -/
theorem memorylessChannelLikelihood_def {n : ℕ} (f0 f1 : Fin n → ℝ) (x : Fin n → ZMod 2) :
    memorylessChannelLikelihood f0 f1 x = ∏ i : Fin n, if x i = 0 then f0 i else f1 i :=
  rfl

private lemma single_bit_likelihood_eq_sum_mul {f0 f1 : ℝ} (hf0 : 0 < f0) (hf1 : 0 < f1)
    (b : ZMod 2) :
    (if b = 0 then f0 else f1) =
      (f0 + f1) *
        if (hardDecisionBit (llr f0 f1) + b) = 0 then
          1 - bitErrorProb (reliability (llr f0 f1))
        else
          bitErrorProb (reliability (llr f0 f1)) := by
  rw [llr_def, reliability_def, hardDecisionBit]
  have hdiv : 0 < f1 / f0 := div_pos hf1 hf0
  by_cases hge : 0 ≤ Real.log (f1 / f0)
  · have habs : |Real.log (f1 / f0)| = Real.log (f1 / f0) := abs_of_nonneg hge
    have hexp : Real.exp (-|Real.log (f1 / f0)|) = f0 / f1 := by
      rw [habs, Real.exp_neg, Real.exp_log hdiv, inv_div]
    simp only [hge, ↓reduceIte, bitErrorProb_def, hexp]
    rcases zmod2_eq_zero_or_one b with rfl | rfl
    · have h10 : (1 : ZMod 2) + 0 ≠ 0 := by decide
      simp only [↓reduceIte, h10]
      have hne : f1 ≠ 0 := hf1.ne'
      have hsum_ne : 1 + f0 / f1 ≠ 0 := by positivity
      field_simp
      ring
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      have h1not0 : ¬((1 : ZMod 2) = 0) := by decide
      simp only [h11, h1not0, ↓reduceIte]
      have hne : f1 ≠ 0 := hf1.ne'
      have hsum_ne : 1 + f0 / f1 ≠ 0 := by positivity
      field_simp
      ring
  · push Not at hge
    have habs : |Real.log (f1 / f0)| = -Real.log (f1 / f0) := abs_of_neg hge
    have hexp : Real.exp (-|Real.log (f1 / f0)|) = f1 / f0 := by
      rw [habs, neg_neg, Real.exp_log hdiv]
    have hnot : ¬(0 ≤ Real.log (f1 / f0)) := not_le.mpr hge
    simp only [hnot, ↓reduceIte, bitErrorProb_def, hexp]
    rcases zmod2_eq_zero_or_one b with rfl | rfl
    · simp only [add_zero, ↓reduceIte]
      have hne : f0 ≠ 0 := hf0.ne'
      have hsum_ne : 1 + f1 / f0 ≠ 0 := by positivity
      field_simp
      ring
    · have h01 : (0 : ZMod 2) + 1 ≠ 0 := by decide
      have h1not0 : ¬((1 : ZMod 2) = 0) := by decide
      simp only [h01, h1not0, ↓reduceIte]
      have hne : f0 ≠ 0 := hf0.ne'
      have hsum_ne : 1 + f1 / f0 ≠ 0 := by positivity
      field_simp

/-- Exact factorization relating the memoryless channel likelihood $f_{R^n|X^n}(r^n|x^n)$ to the
posterior noise-effect probability $p_{Z^n|R^n}(Y^n \oplus x^n | r^n)$ (Section II, eqs. 1–3):
$f_{R^n|X^n}(r^n|x^n) = (\prod_{i=1}^n (f_{R|X}(r_i|0) + f_{R|X}(r_i|1))) \cdot
p_{Z^n|R^n}(Y^n \oplus x^n | r^n)$. -/
theorem memorylessChannelLikelihood_eq_prod_mul_noiseLikelihood {n : ℕ}
    {f0 f1 : Fin n → ℝ} (hf0 : ∀ i, 0 < f0 i) (hf1 : ∀ i, 0 < f1 i)
    (x : Fin n → ZMod 2) :
    memorylessChannelLikelihood f0 f1 x =
      (∏ i : Fin n, (f0 i + f1 i)) *
        noiseLikelihood (fun i ↦ bitErrorProb (reliability (llr (f0 i) (f1 i))))
          (noiseEffect (hardDecisionWord (fun i ↦ llr (f0 i) (f1 i))) x) := by
  rw [memorylessChannelLikelihood_def, noiseLikelihood_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact single_bit_likelihood_eq_sum_mul (hf0 i) (hf1 i) (x i)

/-! ### Exact MAP Soft Output, Forney's Approximation, and SO-GRAND -/

/-- Exact maximum a posteriori (MAP) blockwise soft output (eq. 3, `\label{eq_trueSO}`):
$p_{X^n|R^n}(x^{n,*}|r^n) = f(x^{n,*}) / \sum_{x^n \in \mathcal{C}} f(x^n)$. -/
noncomputable def mapSoftOutput {n : ℕ} (C : Finset (Fin n → ZMod 2))
    (f : (Fin n → ZMod 2) → ℝ) (xStar : Fin n → ZMod 2) : ℝ :=
  f xStar / ∑ x ∈ C, f x

/-- Definitional unfolding of `mapSoftOutput`. -/
theorem mapSoftOutput_def {n : ℕ} (C : Finset (Fin n → ZMod 2))
    (f : (Fin n → ZMod 2) → ℝ) (xStar : Fin n → ZMod 2) :
    mapSoftOutput C f xStar = f xStar / ∑ x ∈ C, f x :=
  rfl

/-- `mapSoftOutput` is non-negative when all codeword likelihoods are non-negative. -/
theorem mapSoftOutput_nonneg {n : ℕ} {C : Finset (Fin n → ZMod 2)}
    {f : (Fin n → ZMod 2) → ℝ} (hf : ∀ x ∈ C, 0 ≤ f x) {xStar : Fin n → ZMod 2}
    (hx : xStar ∈ C) :
    0 ≤ mapSoftOutput C f xStar :=
  div_nonneg (hf xStar hx) (Finset.sum_nonneg hf)

/-- `mapSoftOutput` is at most $1$ for any codeword $x^{n,*} \in \mathcal{C}$ when likelihoods are
non-negative. -/
theorem mapSoftOutput_le_one {n : ℕ} {C : Finset (Fin n → ZMod 2)}
    {f : (Fin n → ZMod 2) → ℝ} (hf : ∀ x ∈ C, 0 ≤ f x) {xStar : Fin n → ZMod 2}
    (hx : xStar ∈ C) :
    mapSoftOutput C f xStar ≤ 1 := by
  rw [mapSoftOutput_def]
  exact div_le_one_of_le₀ (Finset.single_le_sum hf hx) (Finset.sum_nonneg hf)

/-- The exact MAP soft outputs sum to $1$ across all codewords in $\mathcal{C}$. -/
theorem sum_mapSoftOutput_eq_one {n : ℕ} {C : Finset (Fin n → ZMod 2)}
    {f : (Fin n → ZMod 2) → ℝ} (hsum : ∑ x ∈ C, f x ≠ 0) :
    ∑ x ∈ C, mapSoftOutput C f x = 1 := by
  simp_rw [mapSoftOutput_def, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ hsum

/-- Invariance of `mapSoftOutput` under rescaling the likelihood function $f$ by a nonzero
constant (connecting $f_{R^n|X^n}(r^n|x^n)$ to $p_{Z^n|R^n}(y^n \oplus x^n|r^n)$). -/
theorem mapSoftOutput_mul_const {n : ℕ} (C : Finset (Fin n → ZMod 2))
    (f : (Fin n → ZMod 2) → ℝ) (xStar : Fin n → ZMod 2) {c : ℝ} (hc : c ≠ 0) :
    mapSoftOutput C (fun x ↦ c * f x) xStar = mapSoftOutput C f xStar := by
  simp_rw [mapSoftOutput_def, ← Finset.mul_sum]
  exact mul_div_mul_left (f xStar) (∑ x ∈ C, f x) hc

/-- The exact MAP soft output computed from the memoryless channel conditional densities
$f_{R^n|X^n}(r^n|x^n)$ coincides with the MAP soft output computed from the posterior noise-effect
probabilities $p_{Z^n|R^n}(Y^n \oplus x^n | r^n)$ (Section II, eqs. 2–3). -/
theorem mapSoftOutput_memorylessChannelLikelihood_eq {n : ℕ}
    (C : Finset (Fin n → ZMod 2)) {f0 f1 : Fin n → ℝ}
    (hf0 : ∀ i, 0 < f0 i) (hf1 : ∀ i, 0 < f1 i) (xStar : Fin n → ZMod 2) :
    mapSoftOutput C (memorylessChannelLikelihood f0 f1) xStar =
      mapSoftOutput C
        (fun x ↦ noiseLikelihood (fun i ↦ bitErrorProb (reliability (llr (f0 i) (f1 i))))
          (noiseEffect (hardDecisionWord (fun i ↦ llr (f0 i) (f1 i))) x))
        xStar := by
  have hfun : memorylessChannelLikelihood f0 f1 =
      fun x ↦ (∏ i : Fin n, (f0 i + f1 i)) *
        noiseLikelihood (fun i ↦ bitErrorProb (reliability (llr (f0 i) (f1 i))))
          (noiseEffect (hardDecisionWord (fun i ↦ llr (f0 i) (f1 i))) x) := by
    ext x
    exact memorylessChannelLikelihood_eq_prod_mul_noiseLikelihood hf0 hf1 x
  have hprod_ne : (∏ i : Fin n, (f0 i + f1 i)) ≠ 0 := by
    refine (Finset.prod_pos fun i _ ↦ add_pos (hf0 i) (hf1 i)).ne'
  rw [hfun, mapSoftOutput_mul_const _ _ _ hprod_ne]

/-- Forney's list-decoding soft-output approximation (eq. 4, `\label{eq_ForneySO}`):
$p^{\mathrm{Forney}}_{X^n|R^n}(x^{n,*}|r^n) = f(x^{n,*}) / \sum_{x^n \in \mathcal{L}} f(x^n)$. -/
noncomputable def forneySoftOutput {n : ℕ} (L : Finset (Fin n → ZMod 2))
    (f : (Fin n → ZMod 2) → ℝ) (xStar : Fin n → ZMod 2) : ℝ :=
  f xStar / ∑ x ∈ L, f x

/-- Definitional unfolding of `forneySoftOutput`. -/
theorem forneySoftOutput_def {n : ℕ} (L : Finset (Fin n → ZMod 2))
    (f : (Fin n → ZMod 2) → ℝ) (xStar : Fin n → ZMod 2) :
    forneySoftOutput L f xStar = f xStar / ∑ x ∈ L, f x :=
  rfl

/-- Exactness condition for Forney's approximation (Section II, line 128): for
$\mathcal{L} \subseteq \mathcal{C}$, if the unvisited codeword likelihood mass
$\sum_{x \in \mathcal{C} \setminus \mathcal{L}} f(x)$ vanishes, then `forneySoftOutput` coincides
with the exact MAP soft output `mapSoftOutput`. -/
theorem forneySoftOutput_eq_mapSoftOutput_of_unvisited_zero {n : ℕ}
    {C L : Finset (Fin n → ZMod 2)} (hL : L ⊆ C) (f : (Fin n → ZMod 2) → ℝ)
    (hunvisited : ∑ x ∈ C \ L, f x = 0) (xStar : Fin n → ZMod 2) :
    forneySoftOutput L f xStar = mapSoftOutput C f xStar := by
  rw [forneySoftOutput_def, mapSoftOutput_def, ← Finset.sum_sdiff hL, hunvisited, zero_add]

/-- Because Forney's approximation omits the non-negative unvisited codeword sum
$\sum_{x \in \mathcal{C} \setminus \mathcal{L}} f(x)$, it overestimates the exact MAP soft output
whenever $\mathcal{L} \subseteq \mathcal{C}$ has positive list likelihood sum. -/
theorem mapSoftOutput_le_forneySoftOutput {n : ℕ}
    {C L : Finset (Fin n → ZMod 2)} (hL : L ⊆ C)
    {f : (Fin n → ZMod 2) → ℝ} (hf : ∀ x ∈ C, 0 ≤ f x)
    (hLpos : 0 < ∑ x ∈ L, f x) {xStar : Fin n → ZMod 2} (hx : xStar ∈ C) :
    mapSoftOutput C f xStar ≤ forneySoftOutput L f xStar := by
  rw [mapSoftOutput_def, forneySoftOutput_def]
  refine div_le_div_of_nonneg_left (hf xStar hx) hLpos ?_
  rw [← Finset.sum_sdiff hL]
  have hsdiff : 0 ≤ ∑ x ∈ C \ L, f x :=
    Finset.sum_nonneg fun x hx' ↦ hf x (Finset.sdiff_subset hx')
  linarith

/-- SO-GRAND blockwise soft-output approximation (eq. (SO-I), `\label{eq_SOGRAND}`):
given query likelihoods $\phi : \mathbb{N} \to \mathbb{R}$, total query count $q_L$, and the set
`foundIndices` of query indices $q_1, \dots, q_L$ where codewords were identified,
$S_{\mathrm{GRAND}}(q_i) = \phi(q_i) / (\sum_{q \in \mathrm{foundIndices}} \phi(q) +
(1 - \sum_{j < q_L} \phi(j)) \frac{2^k - 1}{2^n - 1})$. -/
noncomputable def soGrand (n k qL : ℕ) (foundIndices : Finset ℕ) (φ : ℕ → ℝ) (qi : ℕ) : ℝ :=
  φ qi /
    ((∑ q ∈ foundIndices, φ q) +
      (1 - ∑ j ∈ Finset.range qL, φ j) * (((2 : ℝ) ^ k - 1) / ((2 : ℝ) ^ n - 1)))

/-- Definitional unfolding of `soGrand`. -/
theorem soGrand_def (n k qL : ℕ) (foundIndices : Finset ℕ) (φ : ℕ → ℝ) (qi : ℕ) :
    soGrand n k qL foundIndices φ qi =
      φ qi /
        ((∑ q ∈ foundIndices, φ q) +
          (1 - ∑ j ∈ Finset.range qL, φ j) * (((2 : ℝ) ^ k - 1) / ((2 : ℝ) ^ n - 1))) :=
  rfl

/-- `soGrand` is non-negative when $n \ge 1$, query likelihoods $\phi(j)$ are non-negative, and the
queried likelihood mass is at most $1$. -/
theorem soGrand_nonneg {n k qL : ℕ} (hn : 1 ≤ n) {foundIndices : Finset ℕ}
    {φ : ℕ → ℝ} (hφ : ∀ j, 0 ≤ φ j) (hsum : ∑ j ∈ Finset.range qL, φ j ≤ 1)
    (qi : ℕ) :
    0 ≤ soGrand n k qL foundIndices φ qi := by
  rw [soGrand_def]
  have hpow_n : (1 : ℝ) < (2 : ℝ) ^ n := by
    exact_mod_cast Nat.one_lt_two_pow (by omega : n ≠ 0)
  have hpow_k : (1 : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast Nat.one_le_two_pow
  have hfound : 0 ≤ ∑ q ∈ foundIndices, φ q := Finset.sum_nonneg fun q _ ↦ hφ q
  have hrem : 0 ≤ 1 - ∑ j ∈ Finset.range qL, φ j := by linarith
  have hrat : 0 ≤ ((2 : ℝ) ^ k - 1) / ((2 : ℝ) ^ n - 1) :=
    div_nonneg (by linarith) (by linarith)
  exact div_nonneg (hφ qi) (add_nonneg hfound (mul_nonneg hrem hrat))

/-- `soGrand` is at most $1$ for any found query index $q_i \in \mathrm{foundIndices}$ when
$n \ge 1$, query likelihoods are non-negative, and the queried likelihood mass is at most $1$. -/
theorem soGrand_le_one {n k qL : ℕ} (hn : 1 ≤ n) {foundIndices : Finset ℕ}
    {φ : ℕ → ℝ} (hφ : ∀ j, 0 ≤ φ j) (hsum : ∑ j ∈ Finset.range qL, φ j ≤ 1)
    {qi : ℕ} (hqi : qi ∈ foundIndices) :
    soGrand n k qL foundIndices φ qi ≤ 1 := by
  rw [soGrand_def]
  have hpow_n : (1 : ℝ) < (2 : ℝ) ^ n := by
    exact_mod_cast Nat.one_lt_two_pow (by omega : n ≠ 0)
  have hpow_k : (1 : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast Nat.one_le_two_pow
  have hfound_le : φ qi ≤ ∑ q ∈ foundIndices, φ q :=
    Finset.single_le_sum (fun q _ ↦ hφ q) hqi
  have hrem : 0 ≤ 1 - ∑ j ∈ Finset.range qL, φ j := by linarith
  have hrat : 0 ≤ ((2 : ℝ) ^ k - 1) / ((2 : ℝ) ^ n - 1) :=
    div_nonneg (by linarith) (by linarith)
  have hextra : 0 ≤ (1 - ∑ j ∈ Finset.range qL, φ j) * (((2 : ℝ) ^ k - 1) / ((2 : ℝ) ^ n - 1)) :=
    mul_nonneg hrem hrat
  exact div_le_one_of_le₀ (by linarith) (by linarith [hφ qi])

/-- When the unvisited codeword probability
$\sum_{x \in \mathcal{C} \setminus \mathcal{L}} p_{Z^n|R^n}(y^n \oplus x^n|r^n)$ equals the
uniform-distribution estimate $(1 - \sum_{j < q_L} \phi(j)) \frac{2^k - 1}{2^n - 1}$ and the found
list sum $\sum_{q \in \mathrm{foundIndices}} \phi(q)$ equals
$\sum_{x \in \mathcal{L}} p_{Z^n|R^n}(y^n \oplus x^n|r^n)$, `soGrand` equals the exact MAP soft
output `mapSoftOutput` (Section II, lines 133–138). -/
theorem soGrand_eq_mapSoftOutput_of_unvisited_eq {n k qL : ℕ}
    {C L : Finset (Fin n → ZMod 2)} (hL : L ⊆ C)
    (f : (Fin n → ZMod 2) → ℝ) (foundIndices : Finset ℕ) (φ : ℕ → ℝ)
    {xStar : Fin n → ZMod 2} {qi : ℕ}
    (hqi : φ qi = f xStar)
    (hlist : ∑ q ∈ foundIndices, φ q = ∑ x ∈ L, f x)
    (hunvisited :
      (1 - ∑ j ∈ Finset.range qL, φ j) * (((2 : ℝ) ^ k - 1) / ((2 : ℝ) ^ n - 1)) =
        ∑ x ∈ C \ L, f x) :
    soGrand n k qL foundIndices φ qi = mapSoftOutput C f xStar := by
  rw [soGrand_def, mapSoftOutput_def, hqi, hlist, hunvisited, ← Finset.sum_sdiff hL, add_comm]

end Papers.arxiv_2503_16677
