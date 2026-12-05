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

public import Papers.arxiv_2503_16677.ChannelModel

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Leveraging Binary Linear Codebook Structure for Blockwise Soft Output

This module formalizes Section III (`\label{section_even_code}`) of J. Feng, K. R. Duffy, and
M. Médard, *"Leveraging Code Structure to Improve Soft Output for GRAND, GCD, OSD, and SCL"*
(`arXiv:2503.16677v2`, `ITW_2026.tex`), including the even-codebook receiver-noise parity identity,
Gallager's parity-probability formula, the parity-conditioned noise distribution, eq. (SO-II)
(`\label{eq_SO_even}`) for even SO-GRAND (formalized in `thm_even_so`), and the even SO-GCD
extension (`evenSoGcd`, `thm_even_so_gcd`). (In `ITW_2026.tex`, Section III also generalizes
`\label{eq_SO_even}` to $\delta$ disjoint even subsets in eq. (5) `\label{eq_SO_disjoint_Sets}`
and discusses SO-GCD in prose.)

## Main declarations

- `Papers.«arxiv-2503.16677».IsEvenCodebook`: predicate that all codewords in a codebook
  $\mathcal{C} \subseteq \mathbb{F}_2^n$ have even parity $\Phi(x) = 0$, bridged to
  `TauCeti.BinaryCode.IsEven` on `TauCeti.LinearCode (ZMod 2) (Fin n)`.
- `Papers.«arxiv-2503.16677».wordParity_receiver_eq_noise`,
  `Papers.«arxiv-2503.16677».wordParity_eq_of_add_mem_evenCodebook`: in an even codebook, the
  demodulated sequence $Y^n = X^n \oplus Z^n$ has the same parity as the noise effect $Z^n$, and
  only noise effects with $\Phi(z^n) = \Phi(y^n)$ can yield a valid codeword.
- `Papers.«arxiv-2503.16677».sum_signed_noiseLikelihood`,
  `Papers.«arxiv-2503.16677».evenParityProb`,
  `Papers.«arxiv-2503.16677».two_mul_evenParityProb`,
  `Papers.«arxiv-2503.16677».sum_noiseLikelihood_wordParity_eq`,
  `Papers.«arxiv-2503.16677».evenConditionalNoiseLikelihood`: Gallager's parity lemma evaluating
  $P(\Phi(Z^n) = \Phi(y^n) \mid R^n = r^n) = \psi$ with $2\psi = 1 \pm \prod_{i=1}^n (1 - 2 B_i)$
  and the parity-conditioned posterior noise distribution.
- `Papers.«arxiv-2503.16677».parityIndicator`, `Papers.«arxiv-2503.16677».evenSoGrand`,
  `Papers.«arxiv-2503.16677».thm_even_so`,
  `Papers.«arxiv-2503.16677».thm_even_so_eq_mapSoftOutput`,
  `Papers.«arxiv-2503.16677».evenParityProb_sub_sum_mul_parityIndicator`,
  `Papers.«arxiv-2503.16677».evenSoGrand_filter_parityIndicator`: eq. (SO-II) (`\label{eq_SO_even}`)
  establishing the even SO-GRAND formula, its derivation from `soGrand` under parity conditioning
  and $2^{n-1}$ valid noise effects, exact unqueried same-parity probability mass, and invariance
  under skipping wrong-parity queries.
- `Papers.«arxiv-2503.16677».infoPrefix`, `Papers.«arxiv-2503.16677».infoNoiseLikelihood`,
  `Papers.«arxiv-2503.16677».gcdSuffixParityProb`, `Papers.«arxiv-2503.16677».evenSoGcd`,
  `Papers.«arxiv-2503.16677».sum_noiseLikelihood_cylinder_wordParity_eq`,
  `Papers.«arxiv-2503.16677».thm_even_so_gcd`: even SO-GCD formula (`thm_even_so_gcd`)
  proving that $p_{Z^k|R^k}(z^{k,j}|r^k) \psi'(z^{k,j})$ is the exact parity-consistent cylinder
  likelihood of information-bit noise pattern $z^{k,j}$.

## Source correspondence

- `ITW_2026.tex`, Section III (`\label{section_even_code}`):
  - Even codebooks and parity preservation: `IsEvenCodebook`,
    `isEven_imp_isEvenCodebook`, `isEven_iff_isEvenCodebook_filter`,
    `wordParity_receiver_eq_noise`, `wordParity_eq_of_add_mem_evenCodebook`,
    `add_notMem_evenCodebook_of_wordParity_ne`.
  - Conditional noise distribution & Gallager parity formula:
    `sum_signed_noiseLikelihood`, `sum_noiseLikelihood_wordParity_zero`,
    `sum_noiseLikelihood_wordParity_one`, `evenParityProb`, `two_mul_evenParityProb`,
    `sum_noiseLikelihood_wordParity_eq`, `sum_noiseLikelihood_wordParity_ne`,
    `evenConditionalNoiseLikelihood`, `sum_evenConditionalNoiseLikelihood_univ`.
  - Eq. (SO-II) (`\label{eq_SO_even}`):
    `parityIndicator`, `evenSoGrand`, `thm_even_so`, `thm_even_so_eq_mapSoftOutput`,
    `evenParityProb_sub_sum_mul_parityIndicator`, `evenSoGrand_filter_parityIndicator`.
  - Even SO-GCD extension (prose in Section III; formalized as `thm_even_so_gcd`):
    `infoPrefix`, `infoNoiseLikelihood`, `gcdSuffixParityProb`, `two_mul_gcdSuffixParityProb`,
    `evenSoGcd`, `sum_noiseLikelihood_cylinder_wordParity_eq`,
    `sum_infoNoiseLikelihood_mul_gcdSuffixParityProb_univ`, `thm_even_so_gcd`.
-/

@[expose] public section

namespace Papers.arxiv_2503_16677

open Finset TauCeti

/-! ### Even Codebooks and Receiver-Noise Parity Congruence -/

/-- A binary codebook $\mathcal{C} \subseteq \mathbb{F}_2^n$ is *even* if every codeword
$x \in \mathcal{C}$ has even parity $\Phi(x) = 0$ (Section III, line 143). -/
def IsEvenCodebook {n : ℕ} (C : Finset (Fin n → ZMod 2)) : Prop :=
  ∀ x ∈ C, wordParity x = 0

/-- Definitional unfolding of `IsEvenCodebook`. -/
theorem isEvenCodebook_def {n : ℕ} (C : Finset (Fin n → ZMod 2)) :
    IsEvenCodebook C ↔ ∀ x ∈ C, wordParity x = 0 :=
  Iff.rfl

/-- Bridge between `TauCeti.BinaryCode.IsEven` on a linear code
`L : TauCeti.LinearCode (ZMod 2) (Fin n)` and `IsEvenCodebook` on any finite subset of `L`. -/
theorem isEven_imp_isEvenCodebook {n : ℕ} {L : TauCeti.LinearCode (ZMod 2) (Fin n)}
    (hL : TauCeti.BinaryCode.IsEven L) {C : Finset (Fin n → ZMod 2)}
    (hC : ∀ x ∈ C, x ∈ L) :
    IsEvenCodebook C := by
  intro x hx
  exact (isEven_iff_forall_wordParity_eq_zero L).mp hL x (hC x hx)

/-- The full word set of `L : TauCeti.LinearCode (ZMod 2) (Fin n)` is an even codebook if and only
if `TauCeti.BinaryCode.IsEven L` holds. -/
theorem isEven_iff_isEvenCodebook_filter {n : ℕ}
    (L : TauCeti.LinearCode (ZMod 2) (Fin n)) [DecidablePred (· ∈ L)] :
    TauCeti.BinaryCode.IsEven L ↔
      IsEvenCodebook (Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ x ∈ L)) := by
  rw [isEven_iff_forall_wordParity_eq_zero, isEvenCodebook_def]
  simp

/-- For any codeword $x^n$ chosen from an even code ($\Phi(x^n) = 0$) and noise effect $Z^n$,
the hard-demodulated bits $Y^n = x^n \oplus Z^n$ satisfy
$\Phi(Y^n) = \Phi(x^n \oplus Z^n) = \Phi(x^n) \oplus \Phi(Z^n) = \Phi(Z^n)$
(Section III, lines 144–149). -/
theorem wordParity_receiver_eq_noise {n : ℕ} {C : Finset (Fin n → ZMod 2)}
    (hC : IsEvenCodebook C) {x : Fin n → ZMod 2} (hx : x ∈ C) (z : Fin n → ZMod 2) :
    wordParity (x + z) = wordParity z := by
  rw [wordParity_add, hC x hx, zero_add]

/-- In an even code, any putative noise effect $z^n$ that decodes to a codeword
$\hat{x}^n = z^n \oplus y^n \in \mathcal{C}$ must have the same parity as $y^n$
(Section III, lines 150–151). -/
theorem wordParity_eq_of_add_mem_evenCodebook {n : ℕ} {C : Finset (Fin n → ZMod 2)}
    (hC : IsEvenCodebook C) {y z : Fin n → ZMod 2} (hmem : z + y ∈ C) :
    wordParity z = wordParity y := by
  have h0 : wordParity (z + y) = 0 := hC (z + y) hmem
  rw [wordParity_add] at h0
  have h1 := congrArg (· + wordParity y) h0
  simpa [add_assoc, zmod2_add_self] using h1

/-- Contrapositively, for an even code, any noise effect $z^n$ whose parity differs from
$\Phi(y^n)$ cannot produce a codeword $z^n \oplus y^n \in \mathcal{C}$ (Section III, line 150). -/
theorem add_notMem_evenCodebook_of_wordParity_ne {n : ℕ} {C : Finset (Fin n → ZMod 2)}
    (hC : IsEvenCodebook C) {y z : Fin n → ZMod 2} (hne : wordParity z ≠ wordParity y) :
    z + y ∉ C :=
  fun hmem ↦ hne (wordParity_eq_of_add_mem_evenCodebook hC hmem)

/-! ### Gallager's Parity Probability Formula and Parity-Conditioned Noise Distribution -/

/-- Factorized form of $(-1)^{\mathrm{hammingNorm}(z)} p_{Z^n|R^n}(z^n|r^n)$ across coordinates. -/
theorem neg_one_pow_hammingNorm_mul_noiseLikelihood {n : ℕ} (B : Fin n → ℝ)
    (z : Fin n → ZMod 2) :
    (-1 : ℝ) ^ hammingNorm z * noiseLikelihood B z =
      ∏ i : Fin n, if z i = 0 then 1 - B i else -B i := by
  rw [← TauCeti.sum_val_eq_hammingNorm z, ← Finset.prod_pow_eq_pow_sum, noiseLikelihood_def,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rcases zmod2_eq_zero_or_one (z i) with hz0 | hz1
  · simp [hz0]
  · have hne : (1 : ZMod 2) ≠ 0 := by decide
    have hval : (1 : ZMod 2).val = 1 := rfl
    simp [hz1, hne, hval]

/-- **Gallager's signed parity generating identity** (Lemma 1 of Gallager 1962, cited in
Section III, line 163):
$\sum_{z \in \mathbb{F}_2^n} (-1)^{\mathrm{hammingNorm}(z)} p_{Z^n|R^n}(z|r^n) =
\prod_{i=1}^n (1 - 2 B_i)$. -/
theorem sum_signed_noiseLikelihood {n : ℕ} (B : Fin n → ℝ) :
    (∑ z : Fin n → ZMod 2, (-1 : ℝ) ^ hammingNorm z * noiseLikelihood B z) =
      ∏ i : Fin n, (1 - 2 * B i) := by
  simp_rw [neg_one_pow_hammingNorm_mul_noiseLikelihood, sum_prod_ite_zmod2]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  ring

/-- Total posterior probability that the binary noise effect $Z^n$ has even parity $\Phi(Z^n) = 0$:
$P(\Phi(Z^n) = 0 \mid R^n = r^n) = \frac{1}{2} (1 + \prod_{i=1}^n (1 - 2 B_i))$
(Section III, lines 163–168 and 180–181). -/
theorem sum_noiseLikelihood_wordParity_zero {n : ℕ} (B : Fin n → ℝ) :
    (∑ z ∈ Finset.univ.filter (fun z : Fin n → ZMod 2 ↦ wordParity z = 0),
        noiseLikelihood B z) =
      (1 + ∏ i : Fin n, (1 - 2 * B i)) / 2 := by
  have h1 := sum_noiseLikelihood_univ B
  have h2 := sum_signed_noiseLikelihood B
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun z : Fin n → ZMod 2 ↦ wordParity z = 0)] at h1 h2
  have heven :
      (∑ z ∈ Finset.univ.filter (fun z : Fin n → ZMod 2 ↦ wordParity z = 0),
        (-1 : ℝ) ^ hammingNorm z * noiseLikelihood B z) =
      ∑ z ∈ Finset.univ.filter (fun z : Fin n → ZMod 2 ↦ wordParity z = 0),
        noiseLikelihood B z := by
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      wordParity_eq_zero_iff_even] at hz
    rw [hz.neg_one_pow, one_mul]
  have hodd :
      (∑ z ∈ Finset.univ.filter (fun z : Fin n → ZMod 2 ↦ ¬wordParity z = 0),
        (-1 : ℝ) ^ hammingNorm z * noiseLikelihood B z) =
      -∑ z ∈ Finset.univ.filter (fun z : Fin n → ZMod 2 ↦ ¬wordParity z = 0),
        noiseLikelihood B z := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      wordParity_eq_zero_iff_even, Nat.not_even_iff_odd] at hz
    rw [hz.neg_one_pow, neg_one_mul]
  rw [heven, hodd] at h2
  linarith

/-- Total posterior probability that the binary noise effect $Z^n$ has odd parity $\Phi(Z^n) = 1$:
$P(\Phi(Z^n) = 1 \mid R^n = r^n) = \frac{1}{2} (1 - \prod_{i=1}^n (1 - 2 B_i))$
(Section III, lines 163–170 and 182–183). -/
theorem sum_noiseLikelihood_wordParity_one {n : ℕ} (B : Fin n → ℝ) :
    (∑ z ∈ Finset.univ.filter (fun z : Fin n → ZMod 2 ↦ wordParity z = 1),
        noiseLikelihood B z) =
      (1 - ∏ i : Fin n, (1 - 2 * B i)) / 2 := by
  have h1 := sum_noiseLikelihood_univ B
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun z : Fin n → ZMod 2 ↦ wordParity z = 0)] at h1
  have hfilter :
      Finset.univ.filter (fun z : Fin n → ZMod 2 ↦ ¬wordParity z = 0) =
      Finset.univ.filter (fun z : Fin n → ZMod 2 ↦ wordParity z = 1) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases zmod2_eq_zero_or_one (wordParity z) with h0 | h1'
    · simp [h0]
    · simp [h1']
  rw [hfilter, sum_noiseLikelihood_wordParity_zero] at h1
  linarith

/-- Parity-consistency probability $\psi = P(\Phi(Z^n) = \Phi(y^n) \mid R^n = r^n)$ defined in
Section III (eq. (SO-II), `\label{eq_SO_even}`) by
$2\psi = 1 + \prod_{i=1}^n (1 - 2 B_i)$ if $\Phi(y^n) = 0$ and
$2\psi = 1 - \prod_{i=1}^n (1 - 2 B_i)$ if $\Phi(y^n) = 1$. -/
noncomputable def evenParityProb {n : ℕ} (B : Fin n → ℝ) (y : Fin n → ZMod 2) : ℝ :=
  if wordParity y = 0 then
    (1 + ∏ i : Fin n, (1 - 2 * B i)) / 2
  else
    (1 - ∏ i : Fin n, (1 - 2 * B i)) / 2

/-- Definitional unfolding of `evenParityProb`. -/
theorem evenParityProb_def {n : ℕ} (B : Fin n → ℝ) (y : Fin n → ZMod 2) :
    evenParityProb B y =
      if wordParity y = 0 then
        (1 + ∏ i : Fin n, (1 - 2 * B i)) / 2
      else
        (1 - ∏ i : Fin n, (1 - 2 * B i)) / 2 :=
  rfl

/-- Exact display equation for $2\psi$ in Section III (eq. (SO-II), `\label{eq_SO_even}`). -/
theorem two_mul_evenParityProb {n : ℕ} (B : Fin n → ℝ) (y : Fin n → ZMod 2) :
    2 * evenParityProb B y =
      if wordParity y = 0 then
        1 + ∏ i : Fin n, (1 - 2 * B i)
      else
        1 - ∏ i : Fin n, (1 - 2 * B i) := by
  rw [evenParityProb_def]
  split_ifs <;> ring

/-- Signed form of $2\psi - 1$: $2\psi - 1 = (-1)^{\Phi(y^n)} \prod_{i=1}^n (1 - 2 B_i)$. -/
theorem two_mul_evenParityProb_sub_one {n : ℕ} (B : Fin n → ℝ) (y : Fin n → ZMod 2) :
    2 * evenParityProb B y - 1 =
      (if wordParity y = 0 then 1 else -1) * ∏ i : Fin n, (1 - 2 * B i) := by
  rw [two_mul_evenParityProb]
  split_ifs <;> ring

/-- By Gallager's parity lemma, the total probability of all noise effects having the same parity
as $y^n$ equals $\psi = \mathrm{evenParityProb}\ B\ y$ (Section III, lines 164–171, 180–183). -/
theorem sum_noiseLikelihood_wordParity_eq {n : ℕ} (B : Fin n → ℝ) (y : Fin n → ZMod 2) :
    (∑ z ∈ Finset.univ.filter (fun z : Fin n → ZMod 2 ↦ wordParity z = wordParity y),
        noiseLikelihood B z) =
      evenParityProb B y := by
  rw [evenParityProb_def]
  rcases zmod2_eq_zero_or_one (wordParity y) with hy0 | hy1
  · simp [hy0, sum_noiseLikelihood_wordParity_zero]
  · have hne : (1 : ZMod 2) ≠ 0 := by decide
    simp [hy1, hne, sum_noiseLikelihood_wordParity_one]

/-- The total probability of all noise effects having parity opposite to $y^n$ equals
$1 - \psi = 1 - \mathrm{evenParityProb}\ B\ y$. -/
theorem sum_noiseLikelihood_wordParity_ne {n : ℕ} (B : Fin n → ℝ) (y : Fin n → ZMod 2) :
    (∑ z ∈ Finset.univ.filter (fun z : Fin n → ZMod 2 ↦ wordParity z ≠ wordParity y),
        noiseLikelihood B z) =
      1 - evenParityProb B y := by
  have h1 := sum_noiseLikelihood_univ B
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun z : Fin n → ZMod 2 ↦ wordParity z = wordParity y)] at h1
  rw [sum_noiseLikelihood_wordParity_eq] at h1
  linarith

/-- Parity-conditioned posterior distribution of a noise effect $z^n$ given that the code is even
(Section III, lines 154–162):
$p^{\mathrm{even}}_{Z^n|R^n}(z^n|r^n) = 0$ if $\Phi(z^n) \ne \Phi(y^n)$ and
$p_{Z^n|R^n}(z^n|r^n) / P(\Phi(Z^n) = \Phi(y^n) \mid R^n = r^n)$ if $\Phi(z^n) = \Phi(y^n)$. -/
noncomputable def evenConditionalNoiseLikelihood {n : ℕ} (B : Fin n → ℝ)
    (y z : Fin n → ZMod 2) : ℝ :=
  if wordParity z = wordParity y then
    noiseLikelihood B z / evenParityProb B y
  else
    0

/-- Definitional unfolding of `evenConditionalNoiseLikelihood`. -/
theorem evenConditionalNoiseLikelihood_def {n : ℕ} (B : Fin n → ℝ)
    (y z : Fin n → ZMod 2) :
    evenConditionalNoiseLikelihood B y z =
      if wordParity z = wordParity y then
        noiseLikelihood B z / evenParityProb B y
      else
        0 :=
  rfl

/-- When $\psi = \mathrm{evenParityProb}\ B\ y \ne 0$, the parity-conditioned noise distribution
`evenConditionalNoiseLikelihood B y` sums to $1$ over $\mathbb{F}_2^n$. -/
theorem sum_evenConditionalNoiseLikelihood_univ {n : ℕ} (B : Fin n → ℝ) (y : Fin n → ZMod 2)
    (hψ : evenParityProb B y ≠ 0) :
    ∑ z : Fin n → ZMod 2, evenConditionalNoiseLikelihood B y z = 1 := by
  simp_rw [evenConditionalNoiseLikelihood_def]
  rw [← Finset.sum_filter]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, sum_noiseLikelihood_wordParity_eq]
  exact mul_inv_cancel₀ hψ

/-! ### Eq. (SO-II): Even SO-GRAND Soft Output Formula -/

/-- Parity-match indicator $I_i \in \{0, 1\} \subset \mathbb{R}$ defined in Section III
(eq. (SO-II), `\label{eq_SO_even}`): $I_i = 1$ if the $i$-th queried noise effect has the same
parity as $y^n$, and $I_i = 0$ otherwise. -/
def parityIndicator {n : ℕ} (y z : Fin n → ZMod 2) : ℝ :=
  if wordParity z = wordParity y then 1 else 0

/-- Definitional unfolding of `parityIndicator`. -/
theorem parityIndicator_def {n : ℕ} (y z : Fin n → ZMod 2) :
    parityIndicator y z = if wordParity z = wordParity y then 1 else 0 :=
  rfl

@[simp]
theorem parityIndicator_of_eq {n : ℕ} {y z : Fin n → ZMod 2}
    (h : wordParity z = wordParity y) :
    parityIndicator y z = 1 := by
  simp [parityIndicator_def, h]

@[simp]
theorem parityIndicator_of_ne {n : ℕ} {y z : Fin n → ZMod 2}
    (h : wordParity z ≠ wordParity y) :
    parityIndicator y z = 0 := by
  simp [parityIndicator_def, h]

/-- In an even codebook, every noise effect $z$ that yields a valid codeword $z + y \in \mathcal{C}$
has `parityIndicator y z = 1`. -/
theorem parityIndicator_eq_one_of_add_mem_evenCodebook {n : ℕ}
    {C : Finset (Fin n → ZMod 2)} (hC : IsEvenCodebook C)
    {y z : Fin n → ZMod 2} (hmem : z + y ∈ C) :
    parityIndicator y z = 1 :=
  parityIndicator_of_eq (wordParity_eq_of_add_mem_evenCodebook hC hmem)

/-- Even SO-GRAND blockwise soft-output approximation (Section III,
eq. (SO-II) `\label{eq_SO_even}`):
$S_{\mathrm{even\text{-}GRAND}}(q_i) = \frac{\phi(q_i)}{\sum_{q \in \mathrm{foundIndices}} \phi(q) +
(\psi - \sum_{j < q_L} \phi(j) I_j) \frac{2^k - 1}{2^{n-1} - 1}}$. -/
noncomputable def evenSoGrand (n k qL : ℕ) (foundIndices : Finset ℕ)
    (φ I : ℕ → ℝ) (ψ : ℝ) (qi : ℕ) : ℝ :=
  φ qi /
    ((∑ q ∈ foundIndices, φ q) +
      (ψ - ∑ j ∈ Finset.range qL, φ j * I j) *
        (((2 : ℝ) ^ k - 1) / ((2 : ℝ) ^ (n - 1) - 1)))

/-- Definitional unfolding of `evenSoGrand`. -/
theorem evenSoGrand_def (n k qL : ℕ) (foundIndices : Finset ℕ)
    (φ I : ℕ → ℝ) (ψ : ℝ) (qi : ℕ) :
    evenSoGrand n k qL foundIndices φ I ψ qi =
      φ qi /
        ((∑ q ∈ foundIndices, φ q) +
          (ψ - ∑ j ∈ Finset.range qL, φ j * I j) *
            (((2 : ℝ) ^ k - 1) / ((2 : ℝ) ^ (n - 1) - 1))) :=
  rfl

/-- **Eq. (SO-II)** (`\label{eq_SO_even}`):
Substituting the parity-conditioned noise probabilities $\tilde{\phi}(j) = \phi(j) I_j / \psi$
into the GRAND soft-output formula `soGrand` and replacing the ambient binary string space size
$2^n$ by the parity-consistent subspace size $2^{n-1}$ (since every found codeword in an even code
has $I_{q_j} = 1$) yields the even SO-GRAND formula `evenSoGrand`. -/
theorem thm_even_so (n k qL : ℕ) (foundIndices : Finset ℕ)
    (φ I : ℕ → ℝ) {ψ : ℝ} (hψ : ψ ≠ 0) {qi : ℕ}
    (hqi : I qi = 1) (hfound : ∀ q ∈ foundIndices, I q = 1) :
    soGrand (n - 1) k qL foundIndices (fun j ↦ (φ j * I j) / ψ) qi =
      evenSoGrand n k qL foundIndices φ I ψ qi := by
  rw [soGrand_def, evenSoGrand_def]
  have hqi' : (φ qi * I qi) / ψ = φ qi / ψ := by rw [hqi, mul_one]
  have hsum_found :
      (∑ q ∈ foundIndices, (φ q * I q) / ψ) = (∑ q ∈ foundIndices, φ q) / ψ := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [hfound q hq, mul_one]
  have hsum_all :
      1 - ∑ j ∈ Finset.range qL, (φ j * I j) / ψ =
        (ψ - ∑ j ∈ Finset.range qL, φ j * I j) / ψ := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← div_eq_mul_inv, ← div_eq_mul_inv, one_sub_div hψ]
  rw [hqi', hsum_found, hsum_all]
  set A := ∑ q ∈ foundIndices, φ q
  set B := ψ - ∑ j ∈ Finset.range qL, φ j * I j
  set C := ((2 : ℝ) ^ k - 1) / ((2 : ℝ) ^ (n - 1) - 1)
  have hdenom : A / ψ + (B / ψ) * C = (A + B * C) / ψ := by ring
  rw [hdenom, div_div_div_cancel_right₀ hψ]

/-- Exactness of `evenSoGrand` under the uniform unvisited even-codeword model of Section III
(eq. (SO-II), `\label{eq_SO_even}`): when the unvisited codewords $\mathcal{C} \setminus
\mathcal{L}$ have total
noise likelihood equal to $(\psi - \sum_{j < q_L} \phi(j) I_j) \frac{2^k - 1}{2^{n-1} - 1}$,
`evenSoGrand` coincides with the exact MAP soft output `mapSoftOutput`. -/
theorem thm_even_so_eq_mapSoftOutput {n k qL : ℕ}
    {C L : Finset (Fin n → ZMod 2)} (hL : L ⊆ C)
    (f : (Fin n → ZMod 2) → ℝ) (foundIndices : Finset ℕ) (φ I : ℕ → ℝ) (ψ : ℝ)
    {xStar : Fin n → ZMod 2} {qi : ℕ}
    (hqi : φ qi = f xStar)
    (hlist : ∑ q ∈ foundIndices, φ q = ∑ x ∈ L, f x)
    (hunvisited :
      (ψ - ∑ j ∈ Finset.range qL, φ j * I j) *
        (((2 : ℝ) ^ k - 1) / ((2 : ℝ) ^ (n - 1) - 1)) =
        ∑ x ∈ C \ L, f x) :
    evenSoGrand n k qL foundIndices φ I ψ qi = mapSoftOutput C f xStar := by
  rw [evenSoGrand_def, mapSoftOutput_def, hqi, hlist, hunvisited, ← Finset.sum_sdiff hL, add_comm]

/-- For any duplicate-free query sequence $z : \mathbb{N} \to \mathbb{F}_2^n$ on
$\mathrm{range}\ q_L$, the term $\psi - \sum_{j < q_L} \phi(j) I_j$ in eq. (SO-II) equals the exact
probability mass of all unqueried noise effects that have the same parity as $y^n$
(Section III, lines 174–177). -/
theorem evenParityProb_sub_sum_mul_parityIndicator {n qL : ℕ}
    (B : Fin n → ℝ) (y : Fin n → ZMod 2) (z : ℕ → (Fin n → ZMod 2))
    (hinj : Set.InjOn z (Finset.range qL)) :
    evenParityProb B y -
      ∑ j ∈ Finset.range qL, noiseLikelihood B (z j) * parityIndicator y (z j) =
      ∑ w ∈ (Finset.univ.filter (fun w : Fin n → ZMod 2 ↦ wordParity w = wordParity y)) \
        (Finset.range qL).image z, noiseLikelihood B w := by
  rw [← sum_noiseLikelihood_wordParity_eq B y]
  have hsub :
      ((Finset.range qL).filter (fun j ↦ wordParity (z j) = wordParity y)).image z ⊆
        Finset.univ.filter (fun w : Fin n → ZMod 2 ↦ wordParity w = wordParity y) := by
    intro w hw
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_univ,
      true_and] at hw ⊢
    obtain ⟨j, ⟨_, hj⟩, rfl⟩ := hw
    exact hj
  have hsdiff :
      (Finset.univ.filter (fun w : Fin n → ZMod 2 ↦ wordParity w = wordParity y)) \
        ((Finset.range qL).filter (fun j ↦ wordParity (z j) = wordParity y)).image z =
      (Finset.univ.filter (fun w : Fin n → ZMod 2 ↦ wordParity w = wordParity y)) \
        (Finset.range qL).image z := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hw, hnot⟩
      refine ⟨hw, ?_⟩
      rintro ⟨j, hj, rfl⟩
      exact hnot ⟨j, ⟨hj, hw⟩, rfl⟩
    · rintro ⟨hw, hnot⟩
      refine ⟨hw, ?_⟩
      rintro ⟨j, ⟨hj, _⟩, rfl⟩
      exact hnot ⟨j, hj, rfl⟩
  rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub]
  congr 1
  have hinj' :
      Set.InjOn z ((Finset.range qL).filter (fun j ↦ wordParity (z j) = wordParity y)) :=
    hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  rw [Finset.sum_image hinj']
  simp_rw [parityIndicator_def, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]

/-- Skipping wrong-parity queries ($I_j = 0$) does not alter the queried parity-consistent
likelihood sum $\sum_{j < q_L} \phi(j) I_j$, and hence leaves `evenSoGrand` invariant. -/
theorem evenSoGrand_filter_parityIndicator (n k qL : ℕ) (foundIndices : Finset ℕ)
    (φ : ℕ → ℝ) (y : Fin n → ZMod 2) (z : ℕ → (Fin n → ZMod 2)) (ψ : ℝ) (qi : ℕ) :
    evenSoGrand n k qL foundIndices φ (fun j ↦ parityIndicator y (z j)) ψ qi =
      φ qi /
        ((∑ q ∈ foundIndices, φ q) +
          (ψ - ∑ j ∈ (Finset.range qL).filter (fun j ↦ wordParity (z j) = wordParity y), φ j) *
            (((2 : ℝ) ^ k - 1) / ((2 : ℝ) ^ (n - 1) - 1))) := by
  rw [evenSoGrand_def]
  congr 3
  simp_rw [parityIndicator_def, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]

/-! ### Even SO-GCD Soft Output Extension -/

/-- The first $k$ information bits $z^k \in \mathbb{F}_2^k$ of a length-$n$ binary word
$z^n \in \mathbb{F}_2^n$ for $k \le n$ (Section III, SO-GCD extension). -/
def infoPrefix {n k : ℕ} (hk : k ≤ n) (z : Fin n → ZMod 2) : Fin k → ZMod 2 :=
  fun i ↦ z ⟨i.val, lt_of_lt_of_le i.isLt hk⟩

/-- The remaining $n - k$ parity-check bits of a length-$n$ binary word $z^n \in \mathbb{F}_2^n$
for $k \le n$. -/
def paritySuffix {n k : ℕ} (hk : k ≤ n) (z : Fin n → ZMod 2) : Fin (n - k) → ZMod 2 :=
  fun i ↦ z ⟨k + i.val, by omega⟩

/-- Equivalence splitting a length-$n$ binary word into its first $k$ information bits and its
last $n - k$ parity-check bits for $k \le n$. -/
def splitWordEquiv {n k : ℕ} (hk : k ≤ n) :
    (Fin n → ZMod 2) ≃ (Fin k → ZMod 2) × (Fin (n - k) → ZMod 2) where
  toFun z := (infoPrefix hk z, paritySuffix hk z)
  invFun p i :=
    if h : i.val < k then
      p.1 ⟨i.val, h⟩
    else
      p.2 ⟨i.val - k, by omega⟩
  left_inv z := by
    ext i
    dsimp [infoPrefix, paritySuffix]
    split_ifs with h
    · rfl
    · congr 1
      ext
      dsimp
      omega
  right_inv := by
    rintro ⟨z1, z2⟩
    ext1
    · ext i
      dsimp [infoPrefix]
      simp [i.isLt]
    · ext i
      dsimp [paritySuffix]
      have hnot : ¬(k + i.val < k) := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1
      ext
      dsimp
      omega

/-- The parity of a length-$n$ word splits additively into the parity of its first $k$ bits plus
the parity of its last $n - k$ bits. -/
theorem wordParity_eq_infoPrefix_add_paritySuffix {n k : ℕ} (hk : k ≤ n)
    (z : Fin n → ZMod 2) :
    wordParity z = wordParity (infoPrefix hk z) + wordParity (paritySuffix hk z) := by
  simp only [wordParity_def, infoPrefix, paritySuffix]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.val < k)]
  congr 1
  · refine Finset.sum_bij
      (fun (i : Fin n) (hi : i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k)) ↦
        (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin k)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro j _
      refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩, ?_, rfl⟩
      simp [j.isLt]
    · intro _ _; rfl
  · refine Finset.sum_bij
      (fun (i : Fin n) (hi : i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬i.val < k)) ↦
        (⟨i.val - k, by
          have := (Finset.mem_filter.mp hi).2
          omega⟩ : Fin (n - k))) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ hi₁ i₂ hi₂ h
      have h1 := (Finset.mem_filter.mp hi₁).2
      have h2 := (Finset.mem_filter.mp hi₂).2
      have hval := Fin.mk.inj h
      exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨k + j.val, by omega⟩, ?_, ?_⟩
      · simp
      · ext; dsimp; omega
    · intro i hi
      have h1 := (Finset.mem_filter.mp hi).2
      congr 1
      ext
      dsimp
      omega

/-- Posterior likelihood $p_{Z^k|R^k}(z^{k,j}|r^{k,j})$ of the $k$ information bits of a noise
effect (Section III, SO-GCD extension). -/
def infoNoiseLikelihood {n k : ℕ} (hk : k ≤ n) (B : Fin n → ℝ)
    (zInfo : Fin k → ZMod 2) : ℝ :=
  noiseLikelihood (fun i : Fin k ↦ B ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) zInfo

/-- Definitional unfolding of `infoNoiseLikelihood`. -/
theorem infoNoiseLikelihood_def {n k : ℕ} (hk : k ≤ n) (B : Fin n → ℝ)
    (zInfo : Fin k → ZMod 2) :
    infoNoiseLikelihood hk B zInfo =
      noiseLikelihood (fun i : Fin k ↦ B ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) zInfo :=
  rfl

/-- Suffix parity-consistency probability $\psi'(z^{k,j})$ defined for the SO-GCD extension
(Section III) by
$2\psi'(z^{k,j}) = 1 + \prod_{i=k+1}^n (1 - 2 B_i)$ if $\Phi(y^n) - \Phi(z^{k,j}) = 0$ and
$2\psi'(z^{k,j}) = 1 - \prod_{i=k+1}^n (1 - 2 B_i)$ if $\Phi(y^n) - \Phi(z^{k,j}) = 1$. -/
noncomputable def gcdSuffixParityProb {n k : ℕ} (hk : k ≤ n) (B : Fin n → ℝ)
    (y : Fin n → ZMod 2) (zInfo : Fin k → ZMod 2) : ℝ :=
  if wordParity y - wordParity zInfo = 0 then
    (1 + ∏ i : Fin (n - k), (1 - 2 * B ⟨k + i.val, by omega⟩)) / 2
  else
    (1 - ∏ i : Fin (n - k), (1 - 2 * B ⟨k + i.val, by omega⟩)) / 2

/-- Definitional unfolding of `gcdSuffixParityProb`. -/
theorem gcdSuffixParityProb_def {n k : ℕ} (hk : k ≤ n) (B : Fin n → ℝ)
    (y : Fin n → ZMod 2) (zInfo : Fin k → ZMod 2) :
    gcdSuffixParityProb hk B y zInfo =
      if wordParity y - wordParity zInfo = 0 then
        (1 + ∏ i : Fin (n - k), (1 - 2 * B ⟨k + i.val, by omega⟩)) / 2
      else
        (1 - ∏ i : Fin (n - k), (1 - 2 * B ⟨k + i.val, by omega⟩)) / 2 :=
  rfl

/-- Exact display equation for $2\psi'(z^{k,j})$ for the SO-GCD extension (Section III). -/
theorem two_mul_gcdSuffixParityProb {n k : ℕ} (hk : k ≤ n) (B : Fin n → ℝ)
    (y : Fin n → ZMod 2) (zInfo : Fin k → ZMod 2) :
    2 * gcdSuffixParityProb hk B y zInfo =
      if wordParity y - wordParity zInfo = 0 then
        1 + ∏ i : Fin (n - k), (1 - 2 * B ⟨k + i.val, by omega⟩)
      else
        1 - ∏ i : Fin (n - k), (1 - 2 * B ⟨k + i.val, by omega⟩) := by
  rw [gcdSuffixParityProb_def]
  split_ifs <;> ring

/-- The full-word noise likelihood splits multiplicatively into the information-bit prefix
likelihood times the parity-bit suffix likelihood. -/
theorem noiseLikelihood_eq_info_mul_suffix {n k : ℕ} (hk : k ≤ n) (B : Fin n → ℝ)
    (z : Fin n → ZMod 2) :
    noiseLikelihood B z =
      infoNoiseLikelihood hk B (infoPrefix hk z) *
        noiseLikelihood (fun i : Fin (n - k) ↦ B ⟨k + i.val, by omega⟩) (paritySuffix hk z) := by
  let f : Fin n → ℝ := fun i ↦ if z i = 0 then 1 - B i else B i
  change (∏ i : Fin n, f i) =
    (∏ j : Fin k, f ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) *
      (∏ j : Fin (n - k), f ⟨k + j.val, by omega⟩)
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ i.val < k)]
  congr 1
  · refine Finset.prod_bij
      (fun (i : Fin n) (hi : i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k)) ↦
        (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin k)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro j _
      refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩, ?_, rfl⟩
      simp [j.isLt]
    · intro _ _; rfl
  · refine Finset.prod_bij
      (fun (i : Fin n) (hi : i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬i.val < k)) ↦
        (⟨i.val - k, by
          have := (Finset.mem_filter.mp hi).2
          omega⟩ : Fin (n - k))) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ hi₁ i₂ hi₂ h
      have h1 := (Finset.mem_filter.mp hi₁).2
      have h2 := (Finset.mem_filter.mp hi₂).2
      have hval := Fin.mk.inj h
      exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨k + j.val, by omega⟩, ?_, ?_⟩
      · simp
      · ext; dsimp; omega
    · intro i hi
      have h1 := (Finset.mem_filter.mp hi).2
      congr 1
      ext
      dsimp
      omega

private lemma zmod2_add_eq_iff_eq_sub (a b c : ZMod 2) : a + b = c ↔ b = c - a :=
  (by decide : ∀ a b c : ZMod 2, a + b = c ↔ b = c - a) a b c

/-- **Cylinder parity-probability identity for Even SO-GCD**: for any information-bit noise pattern
$z^k \in \mathbb{F}_2^k$, the total posterior probability of all noise effects
$z \in \mathbb{F}_2^n$ with information prefix $z^k$ and parity $\Phi(z) = \Phi(y)$ equals
$p_{Z^k|R^k}(z^k|r^k) \cdot \psi'(z^k)$. -/
theorem sum_noiseLikelihood_cylinder_wordParity_eq {n k : ℕ} (hk : k ≤ n)
    (B : Fin n → ℝ) (y : Fin n → ZMod 2) (zInfo : Fin k → ZMod 2) :
    (∑ z ∈ Finset.univ.filter
        (fun z : Fin n → ZMod 2 ↦ infoPrefix hk z = zInfo ∧ wordParity z = wordParity y),
        noiseLikelihood B z) =
      infoNoiseLikelihood hk B zInfo * gcdSuffixParityProb hk B y zInfo := by
  let Bsuffix : Fin (n - k) → ℝ := fun i ↦ B ⟨k + i.val, by omega⟩
  have hparity_iff : ∀ z : Fin n → ZMod 2, infoPrefix hk z = zInfo →
      (wordParity z = wordParity y ↔
        wordParity (paritySuffix hk z) = wordParity y - wordParity zInfo) := by
    intro z hz
    rw [wordParity_eq_infoPrefix_add_paritySuffix hk z, hz]
    exact zmod2_add_eq_iff_eq_sub (wordParity zInfo)
      (wordParity (paritySuffix hk z)) (wordParity y)
  have hsum :
      (∑ z ∈ Finset.univ.filter
          (fun z : Fin n → ZMod 2 ↦ infoPrefix hk z = zInfo ∧ wordParity z = wordParity y),
          noiseLikelihood B z) =
      ∑ zSuffix ∈ Finset.univ.filter
          (fun zSuffix : Fin (n - k) → ZMod 2 ↦
            wordParity zSuffix = wordParity y - wordParity zInfo),
          infoNoiseLikelihood hk B zInfo * noiseLikelihood Bsuffix zSuffix := by
    refine Finset.sum_bij
      (fun z _ ↦ paritySuffix hk z) ?_ ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact (hparity_iff z hz.1).mp hz.2
    · intro z₁ hz₁ z₂ hz₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
      apply (splitWordEquiv hk).injective
      dsimp [splitWordEquiv]
      rw [hz₁.1, hz₂.1, h]
    · intro zSuffix hzSuffix
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hzSuffix
      let z := (splitWordEquiv hk).symm (zInfo, zSuffix)
      have hz1 : infoPrefix hk z = zInfo :=
        congrArg Prod.fst ((splitWordEquiv hk).apply_symm_apply (zInfo, zSuffix))
      have hz2 : paritySuffix hk z = zSuffix :=
        congrArg Prod.snd ((splitWordEquiv hk).apply_symm_apply (zInfo, zSuffix))
      refine ⟨z, ?_, hz2⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hz1, (hparity_iff z hz1).mpr (hz2.symm ▸ hzSuffix)⟩
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rw [noiseLikelihood_eq_info_mul_suffix hk B z, hz.1]
  rw [hsum, ← Finset.mul_sum]
  congr 1
  rcases zmod2_eq_zero_or_one (wordParity y - wordParity zInfo) with h0 | h1
  · simp only [gcdSuffixParityProb_def, h0, ↓reduceIte, sum_noiseLikelihood_wordParity_zero]
    rfl
  · have hne : (1 : ZMod 2) ≠ 0 := by decide
    simp only [gcdSuffixParityProb_def, h1, hne, ↓reduceIte, sum_noiseLikelihood_wordParity_one]
    rfl

/-- Summing $p_{Z^k|R^k}(z^k|r^k) \psi'(z^k)$ over all information-bit noise patterns
$z^k \in \mathbb{F}_2^k$ recovers the total parity-consistency probability
$\psi = \mathrm{evenParityProb}\ B\ y$. -/
theorem sum_infoNoiseLikelihood_mul_gcdSuffixParityProb_univ {n k : ℕ} (hk : k ≤ n)
    (B : Fin n → ℝ) (y : Fin n → ZMod 2) :
    (∑ zInfo : Fin k → ZMod 2,
        infoNoiseLikelihood hk B zInfo * gcdSuffixParityProb hk B y zInfo) =
      evenParityProb B y := by
  simp_rw [← sum_noiseLikelihood_cylinder_wordParity_eq hk B y]
  rw [← sum_noiseLikelihood_wordParity_eq B y]
  rw [← Finset.sum_biUnion]
  · congr 1
    ext z
    simp
  · intro z₁ _ z₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
    exact hne (hz₁.1.symm.trans hz₂.1)

/-- Even SO-GCD blockwise soft-output approximation (Section III, SO-GCD extension):
$S_{\mathrm{even\text{-}GCD}}(i) = \frac{\phi(i)}{\sum_{j < L} \phi(j) +
(\psi - \sum_{j < L} p_{Z^k|R^k}(z^{k,j}|r^k) \psi'(z^{k,j})) \frac{2^k - 1}{2^{n-1} - 1}}$. -/
noncomputable def evenSoGcd (n k L : ℕ) (φ infoProb ψPrime : ℕ → ℝ) (ψ : ℝ) (i : ℕ) : ℝ :=
  φ i /
    ((∑ j ∈ Finset.range L, φ j) +
      (ψ - ∑ j ∈ Finset.range L, infoProb j * ψPrime j) *
        (((2 : ℝ) ^ k - 1) / ((2 : ℝ) ^ (n - 1) - 1)))

/-- Definitional unfolding of `evenSoGcd`. -/
theorem evenSoGcd_def (n k L : ℕ) (φ infoProb ψPrime : ℕ → ℝ) (ψ : ℝ) (i : ℕ) :
    evenSoGcd n k L φ infoProb ψPrime ψ i =
      φ i /
        ((∑ j ∈ Finset.range L, φ j) +
          (ψ - ∑ j ∈ Finset.range L, infoProb j * ψPrime j) *
            (((2 : ℝ) ^ k - 1) / ((2 : ℝ) ^ (n - 1) - 1))) :=
  rfl

/-- **Even SO-GCD Soft Output Formula** (Section III):
For any duplicate-free list of $L$ queried information-bit noise patterns
$z^{k,0}, \dots, z^{k,L-1} \in \mathbb{F}_2^k$, the unvisited parity-consistent probability term
$\psi - \sum_{j < L} p_{Z^k|R^k}(z^{k,j}|r^k) \psi'(z^{k,j})$ in `evenSoGcd` equals the exact sum
of $p_{Z^n|R^n}(z|r^n)$ over all parity-consistent noise effects $z \in \mathbb{F}_2^n$
($\Phi(z) = \Phi(y)$) whose information prefix $z|_{1..k}$ is not in the decoded list. -/
theorem thm_even_so_gcd {n k L : ℕ} (hk : k ≤ n)
    (B : Fin n → ℝ) (y : Fin n → ZMod 2) (zInfoList : ℕ → (Fin k → ZMod 2))
    (hinj : Set.InjOn zInfoList (Finset.range L)) :
    evenParityProb B y -
      ∑ j ∈ Finset.range L,
        infoNoiseLikelihood hk B (zInfoList j) * gcdSuffixParityProb hk B y (zInfoList j) =
      ∑ z ∈ Finset.univ.filter
        (fun z : Fin n → ZMod 2 ↦
          infoPrefix hk z ∉ (Finset.range L).image zInfoList ∧ wordParity z = wordParity y),
        noiseLikelihood B z := by
  rw [← sum_infoNoiseLikelihood_mul_gcdSuffixParityProb_univ hk B y]
  have himg :
      (∑ j ∈ Finset.range L,
        infoNoiseLikelihood hk B (zInfoList j) * gcdSuffixParityProb hk B y (zInfoList j)) =
      ∑ zInfo ∈ (Finset.range L).image zInfoList,
        infoNoiseLikelihood hk B zInfo * gcdSuffixParityProb hk B y zInfo :=
    (Finset.sum_image (f := fun zInfo ↦
      infoNoiseLikelihood hk B zInfo * gcdSuffixParityProb hk B y zInfo) hinj).symm
  rw [himg]
  have hsub : (Finset.range L).image zInfoList ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_sdiff_eq_sub hsub]
  simp_rw [← sum_noiseLikelihood_cylinder_wordParity_eq hk B y]
  rw [← Finset.sum_biUnion]
  · congr 1
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_filter]
    constructor
    · rintro ⟨zInfo, hzInfo, ⟨rfl, hpar⟩⟩
      exact ⟨hzInfo, hpar⟩
    · rintro ⟨hzInfo, hpar⟩
      exact ⟨infoPrefix hk z, hzInfo, rfl, hpar⟩
  · intro z₁ _ z₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
    exact hne (hz₁.1.symm.trans hz₂.1)

/-- Under the uniform unvisited even-codeword model of the Even SO-GCD extension (Section III),
when the
unvisited codewords $\mathcal{C} \setminus \mathcal{L}$ have total noise likelihood equal to
$(\psi - \sum_{j < L} p_{Z^k|R^k}(z^{k,j}|r^k) \psi'(z^{k,j})) \frac{2^k - 1}{2^{n-1} - 1}$,
`evenSoGcd` coincides with the exact MAP soft output `mapSoftOutput`. -/
theorem thm_even_so_gcd_eq_mapSoftOutput {n k L : ℕ}
    {C Lset : Finset (Fin n → ZMod 2)} (hL : Lset ⊆ C)
    (f : (Fin n → ZMod 2) → ℝ) (φ infoProb ψPrime : ℕ → ℝ) (ψ : ℝ)
    {xStar : Fin n → ZMod 2} {i : ℕ}
    (hi : φ i = f xStar)
    (hlist : ∑ j ∈ Finset.range L, φ j = ∑ x ∈ Lset, f x)
    (hunvisited :
      (ψ - ∑ j ∈ Finset.range L, infoProb j * ψPrime j) *
        (((2 : ℝ) ^ k - 1) / ((2 : ℝ) ^ (n - 1) - 1)) =
        ∑ x ∈ C \ Lset, f x) :
    evenSoGcd n k L φ infoProb ψPrime ψ i = mapSoftOutput C f xStar := by
  rw [evenSoGcd_def, mapSoftOutput_def, hi, hlist, hunvisited, ← Finset.sum_sdiff hL, add_comm]

end Papers.arxiv_2503_16677
