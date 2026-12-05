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

public import PaperLib.Combinatorics.Enumerative.Partition
public import Papers.arxiv_2503_16677.EvenCodeSoftOutput

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# ORBGRAND Logistic Weight, Distinct Integer Partitions, and the Pentagonal Number Theorem

This module formalizes the first part of Section IV (`\label{sec:theory}`, equations 6–9) of
J. Feng, K. R. Duffy, and M. Médard, *"Leveraging Code Structure to Improve Soft Output for GRAND,
GCD, OSD, and SCL"* (`arXiv:2503.16677v2`, `ITW_2026.tex`):

- **ORBGRAND logistic weight and linear reliability model**:
  Defines `logisticWeight` ($W(z^n) = \sum_{i=1}^n i z_i$) and general rank-ordered
  `rankedLogisticWeight` ($W_\pi(z^n) = \sum_{i=1}^n \pi_i z_i$), proves the triangular upper bound
  $W(z^n) \le n(n+1)/2$, defines the weight-shell likelihood
  $\Theta(w) = \exp(-\beta w) \prod_{i=1}^n (1 - B_i)$ (eq. 9, `\label{eq_pl}`), and shows that
  under the linear reliability assumption $\Gamma(r_i) = \beta \pi_i$ (eq. 6, `\label{eq_temp1}`),
  $p_{Z^n|R^n}(z^n|r^n) = \Theta(W_\pi(z^n))$.
- **Bijection between noise effects and bounded distinct integer partitions**:
  Constructs an explicit equivalence `wordLogisticWeightEquivDistinctPartition` between binary noise
  effects $z^n \in \mathbb{F}_2^n$ of logistic weight $w$ and distinct integer partitions
  $p \in \mathrm{Nat.Partition.distincts}\ w$ whose parts are at most $n$, preserving Hamming weight
  as the number of parts (`hammingNorm z = p.parts.card`) and parity.
- **Even/odd partition counts $\rho_0(w, n)$ and $\rho_1(w, n)$ and the Pentagonal Number Theorem**:
  Defines $\rho_0(w, n)$ (`evenLogisticCount`) and $\rho_1(w, n)$ (`oddLogisticCount`), proves that
  they match the counts of even-length and odd-length distinct partitions of $w$ into parts $\le n$,
  establishes the generating-series identity
  $\left(\prod_{i=1}^n (1 - X^i)\right).\mathrm{coeff}\ w = \rho_0(w, n) - \rho_1(w, n)$, and uses
  `PowerSeries.pentagonalSeries` (`Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries`) to
  prove equation (8) (`\label{eq_query_number}`) for all $w \le n$.

## Main declarations

- `Papers.«arxiv-2503.16677».logisticWeight`, `Papers.«arxiv-2503.16677».rankedLogisticWeight`,
  `Papers.«arxiv-2503.16677».logisticWeight_le_triangular`: ORBGRAND logistic weight and maximum
  weight $n(n+1)/2$.
- `Papers.«arxiv-2503.16677».thetaWeight`,
  `Papers.«arxiv-2503.16677».noiseLikelihood_eq_thetaWeight_of_linearReliability`,
  `Papers.«arxiv-2503.16677».thetaWeight_antitone`: weight-shell probability $\Theta(w)$ (eq. 9),
  linear-reliability factorization (eq. 6), and monotonicity in $w$.
- `Papers.«arxiv-2503.16677».activeParts`,
  `Papers.«arxiv-2503.16677».wordLogisticWeightEquivDistinctPartition`: bijection between noise
  effects of logistic weight $w$ and distinct partitions of $w$ with parts $\le n$.
- `Papers.«arxiv-2503.16677».evenLogisticCount`, `Papers.«arxiv-2503.16677».oddLogisticCount`,
  `Papers.«arxiv-2503.16677».evenLogisticCount_eq_card_distincts`,
  `Papers.«arxiv-2503.16677».oddLogisticCount_eq_card_distincts`: counts $\rho_0(w, n)$ and
  $\rho_1(w, n)$ of even-parity and odd-parity noise effects of logistic weight $w$ and their
  partition interpretation.
- `Papers.«arxiv-2503.16677».coeff_prod_one_sub_X_pow_eq_logisticCount_sub`,
  `Papers.«arxiv-2503.16677».logisticCount_sub_eq_coeff_pentagonalSeries`,
  `Papers.«arxiv-2503.16677».logisticCount_sub_of_pentagonal`,
  `Papers.«arxiv-2503.16677».logisticCount_sub_of_pentagonal_neg`,
  `Papers.«arxiv-2503.16677».logisticCount_sub_of_notMem_pentagonal`: Pentagonal Number Theorem
  for ORBGRAND query counts $\rho_0(w, n) - \rho_1(w, n)$ for $w \le n$ (eqs. 7–8).

## Source correspondence

- `ITW_2026.tex`, Section IV (`\label{sec:theory}`):
  - Logistic weight and linear reliability (eq. 6 `\label{eq_temp1}`,
    eq. 9 `\label{eq_pl}`): `logisticWeight`, `rankedLogisticWeight`,
    `logisticWeight_le_triangular`, `thetaWeight`,
    `noiseLikelihood_eq_thetaWeight_of_linearReliability`, `thetaWeight_antitone`.
  - Bijection with distinct integer partitions of parts $\le n$:
    `activeParts`, `partitionOfWord`, `wordOfPartition`,
    `wordLogisticWeightEquivDistinctPartition`.
  - Pentagonal Number Theorem and $\rho_0(w, n) - \rho_1(w, n)$ for $w \le n$
    (eq. 7 `\label{eq_pentagonal_thm}`, eq. 8 `\label{eq_query_number}`):
    `evenLogisticCount`, `oddLogisticCount`, `coeff_prod_one_sub_X_pow_eq_logisticCount_sub`,
    `logisticCount_sub_eq_coeff_pentagonalSeries`, `logisticCount_sub_of_pentagonal`,
    `logisticCount_sub_of_pentagonal_neg`, `logisticCount_sub_of_notMem_pentagonal`.
-/

@[expose] public section

namespace Papers.arxiv_2503_16677

open Finset PowerSeries TauCeti

/-! ### ORBGRAND Logistic Weight and Linear Reliability Model -/

/-- The ORBGRAND Logistic Weight $W(z^n) = \sum_{i=1}^n i z_i$ of a binary noise effect
$z^n \in \mathbb{F}_2^n$ with 1-indexed reliability ranks $1, \dots, n$
(Section IV, line 226). -/
def logisticWeight {n : ℕ} (z : Fin n → ZMod 2) : ℕ :=
  ∑ i : Fin n, (i.val + 1) * (z i).val

/-- Definitional unfolding of `logisticWeight`. -/
theorem logisticWeight_def {n : ℕ} (z : Fin n → ZMod 2) :
    logisticWeight z = ∑ i : Fin n, (i.val + 1) * (z i).val :=
  rfl

@[simp]
theorem logisticWeight_zero (n : ℕ) : logisticWeight (0 : Fin n → ZMod 2) = 0 := by
  simp [logisticWeight_def]

/-- A binary word has Logistic Weight `0` if and only if it is the zero word. -/
@[simp]
theorem logisticWeight_eq_zero_iff {n : ℕ} {z : Fin n → ZMod 2} :
    logisticWeight z = 0 ↔ z = 0 := by
  rw [logisticWeight_def, Finset.sum_eq_zero_iff]
  constructor
  · intro h
    ext i
    have hi := h i (Finset.mem_univ i)
    rcases zmod2_eq_zero_or_one (z i) with hz0 | hz1
    · exact hz0
    · rw [hz1, ZMod.val_one, mul_one] at hi
      omega
  · rintro rfl i _
    simp

/-- Rank-ordered Logistic Weight $W_\pi(z^n) = \sum_{i=1}^n \pi_i z_i$ associated with a reliability
rank permutation $\pi : \mathrm{Fin}\ n \simeq \mathrm{Fin}\ n$ (Section IV, line 226). -/
def rankedLogisticWeight {n : ℕ} (π : Fin n ≃ Fin n) (z : Fin n → ZMod 2) : ℕ :=
  ∑ i : Fin n, ((π i).val + 1) * (z i).val

/-- Reindexing coordinates by $\pi^{-1}$ reduces `rankedLogisticWeight π` to `logisticWeight`. -/
theorem rankedLogisticWeight_eq_logisticWeight_comp {n : ℕ} (π : Fin n ≃ Fin n)
    (z : Fin n → ZMod 2) :
    rankedLogisticWeight π z = logisticWeight (z ∘ π.symm) := by
  rw [rankedLogisticWeight, logisticWeight_def]
  dsimp [Function.comp]
  rw [← π.sum_comp (fun j ↦ (j.val + 1) * (z (π.symm j)).val)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Equiv.symm_apply_apply]

/-- Reindexing a binary word by a coordinate permutation preserves `wordParity`. -/
theorem wordParity_comp_equiv {n : ℕ} (π : Fin n ≃ Fin n) (z : Fin n → ZMod 2) :
    wordParity (z ∘ π) = wordParity z :=
  π.sum_comp z

private lemma two_mul_sum_range_add_one (n : ℕ) :
    2 * (∑ i ∈ Finset.range n, (i + 1)) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- Sum of the 1-indexed ranks $1, 2, \dots, n$ over `Fin n`: $\sum_{i=1}^n i = n(n + 1) / 2$. -/
theorem sum_fin_val_add_one (n : ℕ) :
    (∑ i : Fin n, (i.val + 1)) = n * (n + 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ i + 1), ← two_mul_sum_range_add_one n]
  omega

/-- For every binary noise effect $z^n \in \mathbb{F}_2^n$, its Logistic Weight satisfies
$W(z^n) \le n(n + 1) / 2$ (Section IV, line 257). -/
theorem logisticWeight_le_triangular {n : ℕ} (z : Fin n → ZMod 2) :
    logisticWeight z ≤ n * (n + 1) / 2 := by
  rw [logisticWeight_def, ← sum_fin_val_add_one n]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle : (z i).val ≤ 1 := Nat.le_of_lt_succ ((z i).val_lt)
  nlinarith

/-- Weight-shell posterior likelihood $\Theta(w) = \exp(-\beta w) \prod_{i=1}^n (1 - B_i)$ defined
in Theorem 1 (`\label{thm_diff}`, eq. 9 `\label{eq_pl}`). -/
noncomputable def thetaWeight {n : ℕ} (β : ℝ) (B : Fin n → ℝ) (w : ℕ) : ℝ :=
  Real.exp (-β * (w : ℝ)) * ∏ i : Fin n, (1 - B i)

/-- Definitional unfolding of `thetaWeight`. -/
theorem thetaWeight_def {n : ℕ} (β : ℝ) (B : Fin n → ℝ) (w : ℕ) :
    thetaWeight β B w = Real.exp (-β * (w : ℝ)) * ∏ i : Fin n, (1 - B i) :=
  rfl

/-- Under the basic ORBGRAND linear reliability assumption $\Gamma(r_i) = \beta \pi_i$ (eq. 6,
`\label{eq_temp1}`), the posterior noise likelihood $p_{Z^n|R^n}(z^n|r^n)$ equals
$\Theta(W_\pi(z^n))$ (Section IV, lines 226–230 and 261). -/
theorem noiseLikelihood_eq_thetaWeight_of_linearReliability {n : ℕ}
    (β : ℝ) (π : Fin n ≃ Fin n) (z : Fin n → ZMod 2) :
    let γ : Fin n → ℝ := fun i ↦ β * (((π i).val + 1 : ℕ) : ℝ)
    let B : Fin n → ℝ := fun i ↦ bitErrorProb (γ i)
    noiseLikelihood B z = thetaWeight β B (rankedLogisticWeight π z) := by
  intro γ B
  rw [noiseLikelihood_bitErrorProb_eq_prod_mul_exp γ z, thetaWeight_def, mul_comm]
  congr 2
  rw [rankedLogisticWeight, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp [γ]
  push_cast
  ring

/-- Special case of `noiseLikelihood_eq_thetaWeight_of_linearReliability` for increasing reliability
order $\pi_i = i + 1$. -/
theorem noiseLikelihood_eq_thetaWeight {n : ℕ} (β : ℝ) (z : Fin n → ZMod 2) :
    let γ : Fin n → ℝ := fun i ↦ β * ((i.val + 1 : ℕ) : ℝ)
    let B : Fin n → ℝ := fun i ↦ bitErrorProb (γ i)
    noiseLikelihood B z = thetaWeight β B (logisticWeight z) :=
  noiseLikelihood_eq_thetaWeight_of_linearReliability β (Equiv.refl (Fin n)) z

/-- Nonnegativity of `thetaWeight β B w` when $B_i \le 1$ for all $i$. -/
theorem thetaWeight_nonneg {n : ℕ} (β : ℝ) {B : Fin n → ℝ} (hB1 : ∀ i, B i ≤ 1) (w : ℕ) :
    0 ≤ thetaWeight β B w := by
  rw [thetaWeight_def]
  refine mul_nonneg (Real.exp_nonneg _) (Finset.prod_nonneg fun i _ ↦ ?_)
  linarith [hB1 i]

/-- For $\beta \ge 0$ and $B_i \le 1$, `thetaWeight β B` is decreasing in $w$:
$w_1 \le w_2 \implies \Theta(w_2) \le \Theta(w_1)$ (Section IV, line 275). -/
theorem thetaWeight_antitone {n : ℕ} {β : ℝ} (hβ : 0 ≤ β) {B : Fin n → ℝ}
    (hB1 : ∀ i, B i ≤ 1) :
    Antitone (thetaWeight β B) := by
  intro w₁ w₂ hw
  rw [thetaWeight_def, thetaWeight_def]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ ↦ by linarith [hB1 i])
  apply Real.exp_le_exp.mpr
  have hw' : (w₁ : ℝ) ≤ (w₂ : ℝ) := Nat.cast_le.mpr hw
  nlinarith

/-! ### Bijection Between Noise Effects and Bounded Distinct Integer Partitions -/

/-- The finite set of 1-indexed active coordinates $\{i + 1 : z_i = 1\} \subseteq \{1, \dots, n\}$
of a binary noise word $z : \mathrm{Fin}\ n \to \mathrm{ZMod}\ 2$ (Section IV, lines 231–232). -/
def activeParts {n : ℕ} (z : Fin n → ZMod 2) : Finset ℕ :=
  (Finset.univ.filter (fun i : Fin n ↦ z i ≠ 0)).map
    ⟨fun i : Fin n ↦ i.val + 1, fun _ _ h ↦ Fin.ext (Nat.succ.inj h)⟩

@[simp]
theorem mem_activeParts {n : ℕ} {z : Fin n → ZMod 2} {m : ℕ} :
    m ∈ activeParts z ↔ ∃ i : Fin n, z i ≠ 0 ∧ i.val + 1 = m := by
  simp only [activeParts, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

/-- Every element of `activeParts z` is positive. -/
theorem activeParts_pos {n : ℕ} (z : Fin n → ZMod 2) {m : ℕ} (hm : m ∈ activeParts z) :
    0 < m := by
  obtain ⟨i, _, rfl⟩ := mem_activeParts.mp hm
  omega

/-- Every element of `activeParts z` is at most $n$. -/
theorem activeParts_le {n : ℕ} (z : Fin n → ZMod 2) {m : ℕ} (hm : m ∈ activeParts z) :
    m ≤ n := by
  obtain ⟨i, _, rfl⟩ := mem_activeParts.mp hm
  omega

/-- The cardinality of `activeParts z` equals the Hamming weight `hammingNorm z`. -/
@[simp]
theorem card_activeParts {n : ℕ} (z : Fin n → ZMod 2) :
    #(activeParts z) = hammingNorm z := by
  simp [activeParts, hammingNorm]

/-- The sum of the parts in `activeParts z` equals `logisticWeight z`. -/
theorem sum_activeParts {n : ℕ} (z : Fin n → ZMod 2) :
    (activeParts z).val.sum = logisticWeight z := by
  have hval : (activeParts z).val.sum = ∑ x ∈ activeParts z, x := by
    rw [Finset.sum, Multiset.map_id']
  rw [hval, activeParts, Finset.sum_map, logisticWeight_def]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ z i ≠ 0)
    (fun i : Fin n ↦ (i.val + 1) * (z i).val)]
  have hzero :
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬z i ≠ 0), (i.val + 1) * (z i).val = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    simp [hi]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rcases zmod2_eq_zero_or_one (z i) with hz0 | hz1
  · exact False.elim (hi hz0)
  · change i.val + 1 = (i.val + 1) * (z i).val
    rw [hz1, ZMod.val_one, mul_one]

/-- Distinct integer partition of $w = \mathrm{logisticWeight}\ z$ with parts $\le n$ associated
to a binary noise effect $z \in \mathbb{F}_2^n$ (Section IV, lines 231–232). -/
def partitionOfWord {n w : ℕ} (z : Fin n → ZMod 2) (hw : logisticWeight z = w) :
    w.Partition where
  parts := (activeParts z).val
  parts_pos hm := activeParts_pos z hm
  parts_sum := by rw [sum_activeParts, hw]

/-- `partitionOfWord z hw` is a distinct partition of $w$. -/
theorem partitionOfWord_mem_distincts {n w : ℕ} (z : Fin n → ZMod 2)
    (hw : logisticWeight z = w) :
    partitionOfWord z hw ∈ Nat.Partition.distincts w := by
  rw [Nat.Partition.distincts, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, (activeParts z).nodup⟩

/-- Every part of `partitionOfWord z hw` is at most $n$. -/
theorem partitionOfWord_parts_le {n w : ℕ} (z : Fin n → ZMod 2)
    (hw : logisticWeight z = w) {m : ℕ} (hm : m ∈ (partitionOfWord z hw).parts) :
    m ≤ n :=
  activeParts_le z hm

@[simp]
theorem card_parts_partitionOfWord {n w : ℕ} (z : Fin n → ZMod 2)
    (hw : logisticWeight z = w) :
    (partitionOfWord z hw).parts.card = hammingNorm z := by
  change #(activeParts z) = hammingNorm z
  exact card_activeParts z

/-- Binary noise effect $z \in \mathbb{F}_2^n$ reconstructed from an integer partition $p$ by
flipping bit $i$ whenever $i + 1$ occurs as a part of $p$ (Section IV, lines 231–232). -/
def wordOfPartition {n w : ℕ} (p : w.Partition) : Fin n → ZMod 2 :=
  fun i ↦ if i.val + 1 ∈ p.parts then 1 else 0

/-- For any distinct partition $p$ of $w$ with parts $\le n$, the active parts of
`wordOfPartition p` coincide with `p.parts`. -/
theorem activeParts_wordOfPartition {n w : ℕ} (p : w.Partition)
    (hdist : p ∈ Nat.Partition.distincts w) (hle : ∀ m ∈ p.parts, m ≤ n) :
    (activeParts (wordOfPartition (n := n) p)).val = p.parts := by
  have hnodup : p.parts.Nodup := by
    rw [Nat.Partition.distincts, Finset.mem_filter] at hdist
    exact hdist.2
  have hfinset : activeParts (wordOfPartition (n := n) p) = p.parts.toFinset := by
    ext m
    rw [mem_activeParts, Multiset.mem_toFinset]
    constructor
    · rintro ⟨i, hi, rfl⟩
      dsimp [wordOfPartition] at hi
      by_contra hnot
      simp [hnot] at hi
    · intro hm
      have hpos : 0 < m := p.parts_pos hm
      have hmn : m ≤ n := hle m hm
      refine ⟨⟨m - 1, by omega⟩, ?_, by dsimp; omega⟩
      dsimp [wordOfPartition]
      have hm1 : m - 1 + 1 = m := by omega
      simp [hm1, hm]
  rw [hfinset, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]

/-- Reconstructing a binary word from a distinct partition of $w$ with parts $\le n$ produces a
word of Logistic Weight $w$. -/
theorem logisticWeight_wordOfPartition {n w : ℕ} (p : w.Partition)
    (hdist : p ∈ Nat.Partition.distincts w) (hle : ∀ m ∈ p.parts, m ≤ n) :
    logisticWeight (wordOfPartition (n := n) p) = w := by
  rw [← sum_activeParts, activeParts_wordOfPartition p hdist hle, p.parts_sum]

/-- **Bijection between ORBGRAND noise effects of Logistic Weight $w$ and distinct integer
partitions of $w$ with parts at most $n$** (Section IV, lines 231–232). -/
def wordLogisticWeightEquivDistinctPartition (n w : ℕ) :
    {z : Fin n → ZMod 2 // logisticWeight z = w} ≃
      {p : w.Partition // p ∈ Nat.Partition.distincts w ∧ ∀ m ∈ p.parts, m ≤ n} where
  toFun z :=
    ⟨partitionOfWord z.1 z.2,
     partitionOfWord_mem_distincts z.1 z.2,
     fun _ hm ↦ partitionOfWord_parts_le z.1 z.2 hm⟩
  invFun p :=
    ⟨wordOfPartition p.1,
     logisticWeight_wordOfPartition p.1 p.2.1 p.2.2⟩
  left_inv z := by
    ext i
    dsimp [wordOfPartition, partitionOfWord]
    change (if i.val + 1 ∈ activeParts z.1 then (1 : ZMod 2) else 0) = z.1 i
    split_ifs with hmem
    · rw [mem_activeParts] at hmem
      obtain ⟨j, hj, hval⟩ := hmem
      have hji : j = i := Fin.ext (Nat.succ.inj hval)
      subst hji
      rcases zmod2_eq_zero_or_one (z.1 j) with hz0 | hz1
      · exact False.elim (hj hz0)
      · exact hz1.symm
    · rw [mem_activeParts] at hmem
      by_contra hne
      exact hmem ⟨i, Ne.symm hne, rfl⟩
  right_inv p := by
    ext1
    apply Nat.Partition.ext
    exact activeParts_wordOfPartition p.1 p.2.1 p.2.2

/-- Under `wordLogisticWeightEquivDistinctPartition`, the Hamming weight of a noise effect equals
the number of parts of the corresponding distinct partition. -/
@[simp]
theorem card_parts_wordLogisticWeightEquivDistinctPartition {n w : ℕ}
    (z : {z : Fin n → ZMod 2 // logisticWeight z = w}) :
    (wordLogisticWeightEquivDistinctPartition n w z).1.parts.card = hammingNorm z.1 :=
  card_parts_partitionOfWord z.1 z.2

/-! ### Even and Odd Logistic-Weight Partition Counts and the Pentagonal Number Theorem -/

/-- Number $\rho_0(w, n)$ of binary noise effects of length $n$ with Logistic Weight $w$ and even
Hamming weight / parity (Section IV, line 240). -/
def evenLogisticCount (w n : ℕ) : ℕ :=
  #{z : Fin n → ZMod 2 | logisticWeight z = w ∧ wordParity z = 0}

/-- Definitional unfolding of `evenLogisticCount`. -/
theorem evenLogisticCount_def (w n : ℕ) :
    evenLogisticCount w n =
      #{z : Fin n → ZMod 2 | logisticWeight z = w ∧ wordParity z = 0} :=
  rfl

/-- Number $\rho_1(w, n)$ of binary noise effects of length $n$ with Logistic Weight $w$ and odd
Hamming weight / parity (Section IV, line 240). -/
def oddLogisticCount (w n : ℕ) : ℕ :=
  #{z : Fin n → ZMod 2 | logisticWeight z = w ∧ wordParity z = 1}

/-- Definitional unfolding of `oddLogisticCount`. -/
theorem oddLogisticCount_def (w n : ℕ) :
    oddLogisticCount w n =
      #{z : Fin n → ZMod 2 | logisticWeight z = w ∧ wordParity z = 1} :=
  rfl

/-- $\rho_0(w, n)$ equals the number of distinct partitions of $w$ into an even number of parts
with no part exceeding $n$ (Section IV, line 240). -/
theorem evenLogisticCount_eq_card_distincts (w n : ℕ) :
    evenLogisticCount w n =
      #{p ∈ Nat.Partition.distincts w | (∀ m ∈ p.parts, m ≤ n) ∧ Even p.parts.card} := by
  rw [evenLogisticCount_def]
  refine Finset.card_bij
    (fun z hz ↦ partitionOfWord z (Finset.mem_filter.mp hz).2.1) ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    rw [Finset.mem_filter]
    refine ⟨partitionOfWord_mem_distincts z hz.1, fun m hm ↦ partitionOfWord_parts_le z hz.1 hm, ?_⟩
    rw [card_parts_partitionOfWord, ← wordParity_eq_zero_iff_even]
    exact hz.2
  · intro z₁ hz₁ z₂ hz₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
    have heq :
        wordLogisticWeightEquivDistinctPartition n w ⟨z₁, hz₁.1⟩ =
          wordLogisticWeightEquivDistinctPartition n w ⟨z₂, hz₂.1⟩ :=
      Subtype.ext h
    exact congrArg Subtype.val ((wordLogisticWeightEquivDistinctPartition n w).injective heq)
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hdist, hle, heven⟩ := hp
    let z := (wordLogisticWeightEquivDistinctPartition n w).symm ⟨p, hdist, hle⟩
    refine ⟨z.1, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, z.2,
        wordParity_eq_zero_iff_even]
      have hcard := card_parts_wordLogisticWeightEquivDistinctPartition z
      rw [Equiv.apply_symm_apply] at hcard
      exact hcard ▸ heven
    · exact congrArg Subtype.val
        ((wordLogisticWeightEquivDistinctPartition n w).apply_symm_apply ⟨p, hdist, hle⟩)

/-- $\rho_1(w, n)$ equals the number of distinct partitions of $w$ into an odd number of parts
with no part exceeding $n$ (Section IV, line 240). -/
theorem oddLogisticCount_eq_card_distincts (w n : ℕ) :
    oddLogisticCount w n =
      #{p ∈ Nat.Partition.distincts w | (∀ m ∈ p.parts, m ≤ n) ∧ Odd p.parts.card} := by
  rw [oddLogisticCount_def]
  refine Finset.card_bij
    (fun z hz ↦ partitionOfWord z (Finset.mem_filter.mp hz).2.1) ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    rw [Finset.mem_filter]
    refine ⟨partitionOfWord_mem_distincts z hz.1, fun m hm ↦ partitionOfWord_parts_le z hz.1 hm, ?_⟩
    rw [card_parts_partitionOfWord, ← wordParity_eq_one_iff_odd]
    exact hz.2
  · intro z₁ hz₁ z₂ hz₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
    have heq :
        wordLogisticWeightEquivDistinctPartition n w ⟨z₁, hz₁.1⟩ =
          wordLogisticWeightEquivDistinctPartition n w ⟨z₂, hz₂.1⟩ :=
      Subtype.ext h
    exact congrArg Subtype.val ((wordLogisticWeightEquivDistinctPartition n w).injective heq)
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hdist, hle, hodd⟩ := hp
    let z := (wordLogisticWeightEquivDistinctPartition n w).symm ⟨p, hdist, hle⟩
    refine ⟨z.1, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, z.2,
        wordParity_eq_one_iff_odd]
      have hcard := card_parts_wordLogisticWeightEquivDistinctPartition z
      rw [Equiv.apply_symm_apply] at hcard
      exact hcard ▸ hodd
    · exact congrArg Subtype.val
        ((wordLogisticWeightEquivDistinctPartition n w).apply_symm_apply ⟨p, hdist, hle⟩)

/-- For $w > n(n + 1)/2$, both $\rho_0(w, n) = 0$ and $\rho_1(w, n) = 0$. -/
theorem evenLogisticCount_eq_zero_of_gt {w n : ℕ} (hw : n * (n + 1) / 2 < w) :
    evenLogisticCount w n = 0 := by
  rw [evenLogisticCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro z _ h
  have := logisticWeight_le_triangular z
  omega

/-- For $w > n(n + 1)/2$, $\rho_1(w, n) = 0$. -/
theorem oddLogisticCount_eq_zero_of_gt {w n : ℕ} (hw : n * (n + 1) / 2 < w) :
    oddLogisticCount w n = 0 := by
  rw [oddLogisticCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro z _ h
  have := logisticWeight_le_triangular z
  omega

/-- Signed sum of $(-1)^{\mathrm{hammingNorm}(z)}$ over the Logistic Weight shell
$W(z^n) = w$ equals $\rho_0(w, n) - \rho_1(w, n)$. -/
theorem sum_neg_one_pow_hammingNorm_filter_logisticWeight (w n : ℕ) :
    (∑ z ∈ Finset.univ.filter (fun z : Fin n → ZMod 2 ↦ logisticWeight z = w),
        (-1 : ℤ) ^ hammingNorm z) =
      (evenLogisticCount w n : ℤ) - (oddLogisticCount w n : ℤ) := by
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun z : Fin n → ZMod 2 ↦ logisticWeight z = w))
    (fun z : Fin n → ZMod 2 ↦ wordParity z = 0)]
  have heven :
      (∑ z ∈ (Finset.univ.filter (fun z : Fin n → ZMod 2 ↦ logisticWeight z = w)).filter
          (fun z ↦ wordParity z = 0), (-1 : ℤ) ^ hammingNorm z) =
        (evenLogisticCount w n : ℤ) := by
    rw [Finset.filter_filter]
    trans ∑ _z ∈ Finset.univ.filter
        (fun z : Fin n → ZMod 2 ↦ logisticWeight z = w ∧ wordParity z = 0), (1 : ℤ)
    · refine Finset.sum_congr rfl fun z hz ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        wordParity_eq_zero_iff_even] at hz
      exact hz.2.neg_one_pow
    · simp [evenLogisticCount_def]
  have hodd :
      (∑ z ∈ (Finset.univ.filter (fun z : Fin n → ZMod 2 ↦ logisticWeight z = w)).filter
          (fun z ↦ ¬wordParity z = 0), (-1 : ℤ) ^ hammingNorm z) =
        -(oddLogisticCount w n : ℤ) := by
    rw [Finset.filter_filter]
    have hfilt :
        Finset.univ.filter (fun z : Fin n → ZMod 2 ↦ logisticWeight z = w ∧ ¬wordParity z = 0) =
        Finset.univ.filter (fun z : Fin n → ZMod 2 ↦ logisticWeight z = w ∧ wordParity z = 1) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases zmod2_eq_zero_or_one (wordParity z) with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hfilt]
    trans ∑ _z ∈ Finset.univ.filter
        (fun z : Fin n → ZMod 2 ↦ logisticWeight z = w ∧ wordParity z = 1), (-1 : ℤ)
    · refine Finset.sum_congr rfl fun z hz ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        wordParity_eq_one_iff_odd] at hz
      exact hz.2.neg_one_pow
    · simp [oddLogisticCount_def]
  rw [heven, hodd, sub_eq_add_neg]

/-- Expanding the finite product
$\prod_{i=0}^{n-1} (1 - X^{i+1}) \in \mathbb{Z}\llbracket X \rrbracket$ over $z \in \mathbb{F}_2^n$
shows that its $w$-th coefficient is $\rho_0(w, n) - \rho_1(w, n)$. -/
theorem coeff_prod_one_sub_X_pow_eq_logisticCount_sub (w n : ℕ) :
    (∏ i ∈ Finset.range n, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (i + 1))).coeff w =
      (evenLogisticCount w n : ℤ) - (oddLogisticCount w n : ℤ) := by
  rw [← Fin.prod_univ_eq_prod_range (fun i ↦ 1 - (PowerSeries.X : ℤ⟦X⟧) ^ (i + 1)) n]
  have hprod :
      (∏ i : Fin n, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (i.val + 1))) =
        ∑ z : Fin n → ZMod 2,
          (-1 : ℤ⟦X⟧) ^ hammingNorm z * (PowerSeries.X : ℤ⟦X⟧) ^ logisticWeight z := by
    have hfactor : ∀ i : Fin n,
        (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (i.val + 1)) =
          ∑ c : ZMod 2, if c = 0 then 1 else -(PowerSeries.X : ℤ⟦X⟧) ^ (i.val + 1) := by
      intro i
      rw [Fintype.sum_eq_add (0 : ZMod 2) (1 : ZMod 2) (by decide)]
      · simp [sub_eq_add_neg]
      · intro c hc
        rcases zmod2_eq_zero_or_one c with rfl | rfl
        · exact False.elim (hc.1 rfl)
        · exact False.elim (hc.2 rfl)
    simp_rw [hfactor]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← TauCeti.sum_val_eq_hammingNorm z, ← Finset.prod_pow_eq_pow_sum,
      logisticWeight_def, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rcases zmod2_eq_zero_or_one (z i) with hz0 | hz1
    · simp [hz0]
    · have hne : (1 : ZMod 2) ≠ 0 := by decide
      have hval : (1 : ZMod 2).val = 1 := rfl
      simp [hz1, hne, hval]
  rw [hprod, map_sum, ← sum_neg_one_pow_hammingNorm_filter_logisticWeight w n, Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hcast : ((-1 : ℤ⟦X⟧) ^ hammingNorm z) = PowerSeries.C ((-1 : ℤ) ^ hammingNorm z) := by
    simp
  rw [hcast, PowerSeries.coeff_C_mul_X_pow]
  by_cases h : logisticWeight z = w
  · simp [h]
  · have h' : w ≠ logisticWeight z := Ne.symm h
    simp [h, h']

private lemma coeff_mul_X_pow_eq_zero_of_lt (F : ℤ⟦X⟧) {w m : ℕ} (hw : w < m) :
    (F * (PowerSeries.X : ℤ⟦X⟧) ^ m).coeff w = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  have hne : p.2 ≠ m := by omega
  simp [PowerSeries.coeff_X_pow, hne]

private lemma coeff_mul_one_sub_X_pow_of_lt {F : ℤ⟦X⟧} {w m : ℕ} (hw : w < m) :
    (F * (1 - (PowerSeries.X : ℤ⟦X⟧) ^ m)).coeff w = F.coeff w := by
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow_eq_zero_of_lt F hw, sub_zero]

private lemma coeff_mul_prod_one_sub_X_pow_of_le (t : Finset ℕ) {F : ℤ⟦X⟧} {w n : ℕ}
    (hw : w ≤ n) (ht : ∀ i ∈ t, n ≤ i) :
    (F * ∏ i ∈ t, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (i + 1))).coeff w = F.coeff w := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    rw [Finset.prod_cons, ← mul_assoc, mul_right_comm F]
    have han : n ≤ a := ht a (Finset.mem_cons_self a s)
    rw [coeff_mul_one_sub_X_pow_of_lt (by omega)]
    exact ih (fun i hi ↦ ht i (Finset.mem_cons_of_mem hi))

/-- **Pentagonal Number Theorem for ORBGRAND query counts** (Section IV,
eqs. 7–8 `\label{eq_pentagonal_thm}`, `\label{eq_query_number}`):
For every Logistic Weight $w \le n$, the difference $\rho_0(w, n) - \rho_1(w, n)$ between the
numbers of even-parity and odd-parity noise effects of Logistic Weight $w$ equals the $w$-th
coefficient of Euler's pentagonal series `PowerSeries.pentagonalSeries ℤ`. -/
theorem logisticCount_sub_eq_coeff_pentagonalSeries {w n : ℕ} (hw : w ≤ n) :
    (evenLogisticCount w n : ℤ) - (oddLogisticCount w n : ℤ) =
      (PowerSeries.pentagonalSeries ℤ).coeff w := by
  rw [← coeff_prod_one_sub_X_pow_eq_logisticCount_sub w n]
  have hev := PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq ℤ w
  rw [Filter.eventually_atTop] at hev
  obtain ⟨s₀, hs₀⟩ := hev
  let s := s₀ ∪ Finset.range n
  have hs_eq := hs₀ s Finset.subset_union_left
  rw [← hs_eq]
  have hsub : Finset.range n ⊆ s := Finset.subset_union_right
  rw [← Finset.prod_sdiff hsub, mul_comm]
  exact (coeff_mul_prod_one_sub_X_pow_of_le (s \ Finset.range n) hw (by
    intro i hi
    simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hi
    exact hi.2)).symm

/-- Equation (8) (`\label{eq_query_number}`) at a generalized pentagonal number
$w = k(3k - 1)/2 = \mathrm{pentagonal}\ k \le n$:
$\rho_0(w, n) - \rho_1(w, n) = (-1)^k$. -/
theorem logisticCount_sub_of_pentagonal {n : ℕ} (k : ℤ) (hw : pentagonal k ≤ n) :
    (evenLogisticCount (pentagonal k) n : ℤ) - (oddLogisticCount (pentagonal k) n : ℤ) =
      Int.negOnePow k := by
  rw [logisticCount_sub_eq_coeff_pentagonalSeries hw,
    PowerSeries.coeff_pentagonalSeries_pentagonal]
  rfl

/-- Equation (8) (`\label{eq_query_number}`) at a positive-sign generalized pentagonal number
$w = k(3k + 1)/2 = \mathrm{pentagonal}(-k) \le n$ for $k : \mathbb{N}$:
$\rho_0(w, n) - \rho_1(w, n) = (-1)^k$. -/
theorem logisticCount_sub_of_pentagonal_neg {n : ℕ} (k : ℕ) (hw : pentagonal (-k : ℤ) ≤ n) :
    (evenLogisticCount (pentagonal (-k : ℤ)) n : ℤ) -
      (oddLogisticCount (pentagonal (-k : ℤ)) n : ℤ) =
      (-1 : ℤ) ^ k := by
  rw [logisticCount_sub_of_pentagonal (-k : ℤ) hw, Int.negOnePow_neg,
    Int.coe_negOnePow_natCast]

/-- Equation (8) (`\label{eq_query_number}`) when $w \le n$ is not a generalized pentagonal number:
$\rho_0(w, n) - \rho_1(w, n) = 0$. -/
theorem logisticCount_sub_of_notMem_pentagonal {w n : ℕ} (hw : w ≤ n)
    (hnot : w ∉ Set.range pentagonal) :
    (evenLogisticCount w n : ℤ) - (oddLogisticCount w n : ℤ) = 0 := by
  rw [logisticCount_sub_eq_coeff_pentagonalSeries hw,
    PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hnot]

end Papers.arxiv_2503_16677
