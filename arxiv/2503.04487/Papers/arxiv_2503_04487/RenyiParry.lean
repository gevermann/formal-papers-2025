module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Savinien Kreczman, Sébastien Labbé, Manon
   Stipulanti, "Positionality of Dumont--Thomas numeration systems for integers",
   arXiv:2503.04487, https://arxiv.org/abs/2503.04487. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_04487/README.md.
-/

public import PaperLib.Dynamics.IntervalMap.BetaTransformation
public import Mathlib.Order.PiLex
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Rényi $\beta$-Expansions of $1$, Parry's Characterization, and Quasi-Greedy Periodic Lifts

This module develops under standard Lean axioms the theory of Rényi greedy and quasi-greedy
$\beta$-expansions of $1$, Parry and simple Parry numbers, Parry's lexicographic characterization
of greedy $\beta$-expansions of $1$, and the Charlier–Cisternino–Stipulanti lift from purely
periodic weak-Parry sequences to simple Parry numbers, bridging directly to `Dynamics.betaMap`,
`Dynamics.upperBetaMap`, `Dynamics.upperBetaOrbit`, and `Dynamics.IsBetaNumber`.

## Main declarations
- `Papers.arxiv_2503_04487.shiftSeq`, `Papers.arxiv_2503_04487.oneZeroSeq`: shift operator on
  $\mathbb{N} \to \mathbb{N}$ and the sequence $10^\omega$.
- `Papers.arxiv_2503_04487.SatisfiesStrictParry`,
  `Papers.arxiv_2503_04487.SatisfiesWeakParry`: strict and weak lexicographic Parry conditions on
  digit sequences $d : \mathbb{N} \to \mathbb{N}$.
- `Papers.arxiv_2503_04487.renyiBetaOne`, `Papers.arxiv_2503_04487.quasiGreedyBetaOne`: Rényi
  greedy expansion $d_\beta(1)$ and quasi-greedy expansion $d_\beta^*(1)$ for $\beta > 1$, with
  finite-horizon identities, series representations, remainder recovery, and injectivity on
  $(1, \infty)$.
- `Papers.arxiv_2503_04487.IsSimpleParry`, `Papers.arxiv_2503_04487.IsParryNumber`,
  `Papers.arxiv_2503_04487.isParryNumber_iff_isBetaNumber`: simple Parry and Parry numbers, the
  exact relation between $d_\beta^*(1)$ and $d_\beta(1)$, and equivalence with
  `Dynamics.IsBetaNumber`.
- `Papers.arxiv_2503_04487.exists_renyiBetaOne_eq_iff`,
  `Papers.arxiv_2503_04487.existsUnique_renyiBetaOne_eq_of_satisfiesStrictParry`: Parry's
  characterization theorem for $d_\beta(1)$.
- `Papers.arxiv_2503_04487.satisfiesStrictParry_of_satisfiesWeakParry_of_not_periodic`,
  `Papers.arxiv_2503_04487.simpleParryLiftSeq`,
  `Papers.arxiv_2503_04487.satisfiesStrictParry_simpleParryLiftSeq`,
  `Papers.arxiv_2503_04487.existsUnique_isSimpleParry_quasiGreedyBetaOne_eq`: non-periodic and
  purely periodic weak-Parry classification lemmas realizing $d_\beta(1)$ and $d_\beta^*(1)$.

## Source correspondence
- Section 3.3 (`\label{sec:particularizations}`, `paper-long.tex`, lines 1578–1585): Rényi
  expansion $d_\beta(1)$, quasi-greedy expansion $d_\beta^*(1)$, simple Parry numbers, and Parry
  numbers (`renyiBetaOne`, `quasiGreedyBetaOne`, `IsSimpleParry`, `IsParryNumber`,
  `quasiGreedyBetaOne_eq_renyiBetaOne_of_not_isSimpleParry`,
  `existsUnique_length_and_quasiGreedyBetaOne_of_isSimpleParry`,
  `isParryNumber_iff_isBetaNumber`).
- Section 3.3 (`paper-long.tex`, lines 1656–1665, citing Parry 1960 Corollary 1): strict Parry
  condition characterizing $d_\beta(1)$ (`SatisfiesStrictParry`, `exists_renyiBetaOne_eq_iff`,
  `existsUnique_renyiBetaOne_eq_of_satisfiesStrictParry`).
- Section 3.3 (`paper-long.tex`, lines 1666–1695, `\label{pro: equivalence with Parry condition}`
  and `\label{eq: parry-condition-db*}`, citing Charlier–Cisternino–Stipulanti 2022 Lemma 4): weak
  Parry condition and the split into non-purely-periodic sequences versus purely periodic
  minimal-period lifts (`SatisfiesWeakParry`,
  `satisfiesStrictParry_of_satisfiesWeakParry_of_not_periodic`,
  `satisfiesStrictParry_simpleParryLiftSeq`,
  `existsUnique_isSimpleParry_quasiGreedyBetaOne_eq`,
  `weakParry_ultimatelyPeriodic_classification`).

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2503_04487

open Filter Topology

/-! ### 1. Sequence shifts, $10^\omega$, and lexicographic Parry conditions -/

section LexParry

/-- Left shift of a sequence $d : \mathbb{N} \to \mathbb{N}$ by $i$ positions, mapping $k$ to
$d(i + k)$. -/
def shiftSeq (i : ℕ) (d : ℕ → ℕ) : ℕ → ℕ := fun k ↦ d (i + k)

/-- Unfolding equation for `shiftSeq`. -/
lemma shiftSeq_def (i : ℕ) (d : ℕ → ℕ) : shiftSeq i d = fun k ↦ d (i + k) := rfl

@[simp, grind =]
lemma shiftSeq_apply (i : ℕ) (d : ℕ → ℕ) (k : ℕ) : shiftSeq i d k = d (i + k) := rfl

/-- Shifting a sequence by $0$ positions acts as the identity. -/
@[simp]
lemma shiftSeq_zero (d : ℕ → ℕ) : shiftSeq 0 d = d := by ext k; simp

/-- Shifting by $i + j$ equals shifting by $i$ followed by shifting by $j$. -/
lemma shiftSeq_add (i j : ℕ) (d : ℕ → ℕ) :
    shiftSeq (i + j) d = shiftSeq j (shiftSeq i d) := by ext k; simp [Nat.add_assoc]

/-- The sequence $10^\omega : \mathbb{N} \to \mathbb{N}$ taking value $1$ at $0$ and $0$ at all
positive indices. -/
def oneZeroSeq : ℕ → ℕ
  | 0 => 1
  | _ + 1 => 0

/-- Unfolding equation for `oneZeroSeq`. -/
lemma oneZeroSeq_def : oneZeroSeq = fun | 0 => 1 | _ + 1 => 0 := rfl

@[simp, grind =] lemma oneZeroSeq_zero : oneZeroSeq 0 = 1 := rfl
@[simp, grind =] lemma oneZeroSeq_succ (k : ℕ) : oneZeroSeq (k + 1) = 0 := rfl

/-- At any nonzero index, `oneZeroSeq` vanishes. -/
lemma oneZeroSeq_of_ne_zero {k : ℕ} (hk : k ≠ 0) : oneZeroSeq k = 0 := by
  obtain ⟨_, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk; rfl

/-- Explicit first-difference characterization of strict lexicographic inequality on
$\mathbb{N} \to \mathbb{N}$. -/
lemma toLex_lt_iff {u v : ℕ → ℕ} :
    toLex u < toLex v ↔ ∃ k : ℕ, (∀ j < k, u j = v j) ∧ u k < v k := .rfl

/-- Strict lexicographic Parry condition on $d : \mathbb{N} \to \mathbb{N}$:
$10^\omega <_{\mathrm{lex}} d$ and every positive shift of $d$ is strictly lexicographically
smaller than $d$. -/
def SatisfiesStrictParry (d : ℕ → ℕ) : Prop :=
  toLex oneZeroSeq < toLex d ∧ ∀ i : ℕ, 1 ≤ i → toLex (shiftSeq i d) < toLex d

/-- Unfolding equation for `SatisfiesStrictParry`. -/
lemma satisfiesStrictParry_def (d : ℕ → ℕ) :
    SatisfiesStrictParry d =
      (toLex oneZeroSeq < toLex d ∧ ∀ i : ℕ, 1 ≤ i → toLex (shiftSeq i d) < toLex d) := rfl

@[simp, grind =]
lemma satisfiesStrictParry_iff {d : ℕ → ℕ} :
    SatisfiesStrictParry d ↔
      toLex oneZeroSeq < toLex d ∧ ∀ i : ℕ, 1 ≤ i → toLex (shiftSeq i d) < toLex d := .rfl

/-- Weak lexicographic Parry condition on $d : \mathbb{N} \to \mathbb{N}$: every positive shift of
$d$ is lexicographically at most $d$. -/
def SatisfiesWeakParry (d : ℕ → ℕ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → toLex (shiftSeq i d) ≤ toLex d

/-- Unfolding equation for `SatisfiesWeakParry`. -/
lemma satisfiesWeakParry_def (d : ℕ → ℕ) :
    SatisfiesWeakParry d = ∀ i : ℕ, 1 ≤ i → toLex (shiftSeq i d) ≤ toLex d := rfl

@[simp, grind =]
lemma satisfiesWeakParry_iff {d : ℕ → ℕ} :
    SatisfiesWeakParry d ↔ ∀ i : ℕ, 1 ≤ i → toLex (shiftSeq i d) ≤ toLex d := .rfl

/-- Equivalence between the weak Parry condition for $i \ge 1$ and for all $i \in \mathbb{N}$. -/
theorem satisfiesWeakParry_iff_forall {d : ℕ → ℕ} :
    SatisfiesWeakParry d ↔ ∀ i : ℕ, toLex (shiftSeq i d) ≤ toLex d :=
  ⟨fun h i ↦ (eq_or_ne i 0).elim (fun e ↦ by simp [e]) fun hi ↦
    h i (Nat.one_le_iff_ne_zero.mpr hi), fun h i _ ↦ h i⟩

/-- Every sequence satisfying the strict Parry condition also satisfies the weak Parry condition. -/
theorem SatisfiesStrictParry.satisfiesWeakParry {d : ℕ → ℕ} (h : SatisfiesStrictParry d) :
    SatisfiesWeakParry d := fun i hi ↦ (h.2 i hi).le

/-- Any sequence strictly lexicographically greater than $10^\omega$ has initial digit at least
$1$. -/
theorem one_le_apply_zero_of_oneZeroSeq_lt {d : ℕ → ℕ} (h : toLex oneZeroSeq < toLex d) :
    1 ≤ d 0 := by simpa using Pi.apply_le_of_toLex h.le (i := 0) (by simp)

/-- A sequence $d : \mathbb{N} \to \mathbb{N}$ satisfies $10^\omega <_{\mathrm{lex}} d$ if and only
if $1 \le d(0)$ and $d \ne 10^\omega$. -/
theorem oneZeroSeq_lt_iff_one_le_and_ne {d : ℕ → ℕ} :
    toLex oneZeroSeq < toLex d ↔ 1 ≤ d 0 ∧ d ≠ oneZeroSeq := by
  refine ⟨fun h ↦ ⟨one_le_apply_zero_of_oneZeroSeq_lt h, fun heq ↦ h.ne' (congrArg toLex heq)⟩,
    fun ⟨hd0, hne⟩ ↦ ?_⟩
  rcases lt_or_eq_of_le hd0 with hd2 | hd1
  · exact toLex_lt_iff.mpr ⟨0, by simp, by simpa using hd2⟩
  · have hex : ∃ k : ℕ, 1 ≤ k ∧ d k ≠ 0 := by
      by_contra hno; push Not at hno; apply hne; ext k
      rcases eq_or_ne k 0 with rfl | hk
      · exact hd1.symm
      · rw [oneZeroSeq_of_ne_zero hk]; exact hno k (Nat.one_le_iff_ne_zero.mpr hk)
    classical
    let m := Nat.find hex
    have hm : 1 ≤ m ∧ d m ≠ 0 := Nat.find_spec hex
    refine toLex_lt_iff.mpr ⟨m, fun j hj ↦ ?_, ?_⟩
    · rcases eq_or_ne j 0 with rfl | hj0
      · simpa using hd1
      · have hdj : d j = 0 := by
          by_contra hne0
          exact Nat.find_min hex hj ⟨Nat.one_le_iff_ne_zero.mpr hj0, hne0⟩
        simp [oneZeroSeq_of_ne_zero hj0, hdj]
    · simp [oneZeroSeq_of_ne_zero (by omega : m ≠ 0), Nat.pos_of_ne_zero hm.2]

/-- Under the weak Parry condition, every digit of $d$ is bounded above by $d(0)$. -/
theorem SatisfiesWeakParry.apply_le_zero {d : ℕ → ℕ} (h : SatisfiesWeakParry d) (k : ℕ) :
    d k ≤ d 0 := by
  simpa using Pi.apply_le_of_toLex (satisfiesWeakParry_iff_forall.mp h k) (i := 0) (by simp)

/-- Under the strict Parry condition, every digit of $d$ is bounded above by $d(0)$. -/
theorem SatisfiesStrictParry.apply_le_zero {d : ℕ → ℕ} (h : SatisfiesStrictParry d) (k : ℕ) :
    d k ≤ d 0 := h.satisfiesWeakParry.apply_le_zero k

/-- Under the strict Parry condition, the initial digit $d(0)$ is at least $1$. -/
theorem SatisfiesStrictParry.one_le_zero {d : ℕ → ℕ} (h : SatisfiesStrictParry d) :
    1 ≤ d 0 := one_le_apply_zero_of_oneZeroSeq_lt h.1

end LexParry

/-! ### 2. Rényi greedy expansion $d_\beta(1)$, quasi-greedy expansion $d_\beta^*(1)$, and series -/

section RenyiAndQuasiGreedy

/-- The Rényi greedy $\beta$-expansion of $1$, indexed from $0$ by
$k \mapsto \lfloor \beta T_\beta^{[k]}(1) \rfloor_+$. -/
noncomputable def renyiBetaOne (β : ℝ) (k : ℕ) : ℕ := ⌊β * (Dynamics.betaMap β)^[k] 1⌋₊

/-- Function-level unfolding equation for `renyiBetaOne`. -/
lemma renyiBetaOne_def (β : ℝ) :
    renyiBetaOne β = fun k ↦ ⌊β * (Dynamics.betaMap β)^[k] 1⌋₊ := rfl

/-- Pointwise unfolding equation for `renyiBetaOne`. -/
lemma renyiBetaOne_apply (β : ℝ) (k : ℕ) :
    renyiBetaOne β k = ⌊β * (Dynamics.betaMap β)^[k] 1⌋₊ := rfl

/-- Initial digit of the Rényi expansion $d_\beta(1)$ at index $0$. -/
@[simp, grind =]
lemma renyiBetaOne_zero (β : ℝ) : renyiBetaOne β 0 = ⌊β⌋₊ := by simp [renyiBetaOne_apply]

/-- The quasi-greedy $\beta$-expansion of $1$, indexed from $0$ by
$k \mapsto \lceil \beta (T_\beta^*)^{[k]}(1) \rceil_+ - 1$. -/
noncomputable def quasiGreedyBetaOne (β : ℝ) (k : ℕ) : ℕ :=
  ⌈β * Dynamics.upperBetaOrbit β k⌉₊ - 1

/-- Function-level unfolding equation for `quasiGreedyBetaOne`. -/
lemma quasiGreedyBetaOne_def (β : ℝ) :
    quasiGreedyBetaOne β = fun k ↦ ⌈β * Dynamics.upperBetaOrbit β k⌉₊ - 1 := rfl

/-- Pointwise unfolding equation for `quasiGreedyBetaOne`. -/
lemma quasiGreedyBetaOne_apply (β : ℝ) (k : ℕ) :
    quasiGreedyBetaOne β k = ⌈β * Dynamics.upperBetaOrbit β k⌉₊ - 1 := rfl

/-- Initial digit of the quasi-greedy expansion $d_\beta^*(1)$ at index $0$. -/
@[simp, grind =]
lemma quasiGreedyBetaOne_zero (β : ℝ) : quasiGreedyBetaOne β 0 = ⌈β⌉₊ - 1 := by
  simp [quasiGreedyBetaOne_apply]

/-- For $\beta > 1$, the initial digit of $d_\beta(1)$ is at least $1$. -/
theorem one_le_renyiBetaOne_zero {β : ℝ} (hβ : 1 < β) : 1 ≤ renyiBetaOne β 0 := by
  rw [renyiBetaOne_zero]; exact Nat.le_floor (by exact_mod_cast hβ.le)

/-- For $\beta > 1$, the initial digit of $d_\beta^*(1)$ is at least $1$. -/
theorem one_le_quasiGreedyBetaOne_zero {β : ℝ} (hβ : 1 < β) : 1 ≤ quasiGreedyBetaOne β 0 := by
  rw [quasiGreedyBetaOne_zero]
  have hc : 1 < ⌈β⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hβ)
  omega

/-- Benchmark evaluation of $d_2(1)$: digit $2$ at index $0$ followed by $0^\omega$. -/
theorem renyiBetaOne_two :
    renyiBetaOne 2 0 = 2 ∧ ∀ k : ℕ, 1 ≤ k → renyiBetaOne 2 k = 0 := by
  refine ⟨by norm_num [renyiBetaOne_apply], fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have horb : ∀ n : ℕ, (Dynamics.betaMap 2)^[n + 1] 1 = 0 := fun n ↦
    Nat.recOn n (by norm_num [Dynamics.betaMap_apply]) fun n ih ↦ by
      rw [Function.iterate_succ_apply', ih, Dynamics.betaMap_zero]
  rw [renyiBetaOne_apply, horb m]; norm_num

/-- Benchmark evaluation of $d_2^*(1)$: constant sequence $1^\omega$. -/
theorem quasiGreedyBetaOne_two (k : ℕ) : quasiGreedyBetaOne 2 k = 1 := by
  rw [quasiGreedyBetaOne_apply]
  have horb := Dynamics.upperBetaOrbit_natCast (m := 2) (by omega) k
  norm_num at horb; rw [horb]; norm_num

private lemma betaMap_iterate_one_nonneg (β : ℝ) (k : ℕ) :
    0 ≤ (Dynamics.betaMap β)^[k] 1 := by
  rcases k with _ | k
  · norm_num
  · rw [Function.iterate_succ_apply']; exact (Dynamics.betaMap_mem_Ico β _).1

private lemma betaMap_iterate_one_lt_one (β : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (Dynamics.betaMap β)^[k] 1 < 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Function.iterate_succ_apply']; exact (Dynamics.betaMap_mem_Ico β _).2

private lemma betaMap_iterate_one_le_one (β : ℝ) (k : ℕ) :
    (Dynamics.betaMap β)^[k] 1 ≤ 1 :=
  (eq_or_ne k 0).elim (fun e ↦ by simp [e]) fun hk ↦
    (betaMap_iterate_one_lt_one β (Nat.one_le_iff_ne_zero.mpr hk)).le

private lemma renyiBetaOne_step {β : ℝ} (hβ : 0 ≤ β) (k : ℕ) :
    (renyiBetaOne β k : ℝ) + (Dynamics.betaMap β)^[k + 1] 1 =
      β * (Dynamics.betaMap β)^[k] 1 := by
  have hnn : 0 ≤ β * (Dynamics.betaMap β)^[k] 1 :=
    mul_nonneg hβ (betaMap_iterate_one_nonneg β k)
  rw [Function.iterate_succ_apply', Dynamics.betaMap_apply, renyiBetaOne_apply, Int.fract]
  have hfl : ⌊β * (Dynamics.betaMap β)^[k] 1⌋ = (⌊β * (Dynamics.betaMap β)^[k] 1⌋₊ : ℤ) :=
    Int.floor_eq_iff.mpr
      ⟨by exact_mod_cast Nat.floor_le hnn, by exact_mod_cast Nat.lt_floor_add_one _⟩
  rw [hfl, Int.cast_natCast]; ring

private lemma quasiGreedyBetaOne_step (β : ℝ) (k : ℕ) :
    (quasiGreedyBetaOne β k : ℝ) + Dynamics.upperBetaOrbit β (k + 1) =
      β * Dynamics.upperBetaOrbit β k := by
  rw [quasiGreedyBetaOne_apply, Dynamics.upperBetaOrbit_succ]
  exact Dynamics.upperBetaMap_add_ceil_sub_one β (Dynamics.upperBetaOrbit β k)

private lemma sum_range_shift_div_pow_add_rem {β : ℝ} (hβ : 0 < β) {d : ℕ → ℕ} {u : ℕ → ℝ}
    (hstep : ∀ k : ℕ, (d k : ℝ) + u (k + 1) = β * u k) (i N : ℕ) :
    (∑ k ∈ Finset.range N, (d (i + k) : ℝ) / β ^ (k + 1)) + u (i + N) / β ^ N = u i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih, show i + (N + 1) = i + N + 1 by omega, pow_succ]
    have hpow : β ^ N ≠ 0 := pow_ne_zero N hβ.ne'
    have hs := hstep (i + N)
    calc
      (∑ k ∈ Finset.range N, (d (i + k) : ℝ) / β ^ (k + 1)) +
          (d (i + N) : ℝ) / (β ^ N * β) + u (i + N + 1) / (β ^ N * β)
        = (∑ k ∈ Finset.range N, (d (i + k) : ℝ) / β ^ (k + 1)) +
          ((d (i + N) : ℝ) + u (i + N + 1)) / (β ^ N * β) := by ring
      _ = (∑ k ∈ Finset.range N, (d (i + k) : ℝ) / β ^ (k + 1)) +
          (β * u (i + N)) / (β ^ N * β) := by rw [hs]
      _ = (∑ k ∈ Finset.range N, (d (i + k) : ℝ) / β ^ (k + 1)) + u (i + N) / β ^ N := by
          congr 1; field_simp [hβ.ne', hpow]

private lemma hasSum_shift_div_pow_of_step {β : ℝ} (hβ : 1 < β) {d : ℕ → ℕ} {u : ℕ → ℝ}
    (hstep : ∀ k : ℕ, (d k : ℝ) + u (k + 1) = β * u k)
    (hu0 : ∀ k : ℕ, 0 ≤ u k) (hu1 : ∀ k : ℕ, u k ≤ 1) (i : ℕ) :
    HasSum (fun k : ℕ ↦ (d (i + k) : ℝ) / β ^ (k + 1)) (u i) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hnn : ∀ k : ℕ, 0 ≤ (d (i + k) : ℝ) / β ^ (k + 1) :=
    fun _ ↦ div_nonneg (Nat.cast_nonneg _) (pow_nonneg hβ0.le _)
  have hsum : Summable (fun k : ℕ ↦ (d (i + k) : ℝ) / β ^ (k + 1)) :=
    summable_of_sum_range_le hnn (c := u i) fun N ↦ by
      have hid := sum_range_shift_div_pow_add_rem hβ0 hstep i N
      have hrem : 0 ≤ u (i + N) / β ^ N := div_nonneg (hu0 _) (pow_nonneg hβ0.le _)
      linarith
  rw [hsum.hasSum_iff_tendsto_nat]
  have hinv : Tendsto (fun N : ℕ ↦ (1 / β) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hβ0).mpr hβ)
  have hrem0 : Tendsto (fun N : ℕ ↦ u (i + N) / β ^ N) atTop (𝓝 0) :=
    squeeze_zero (fun N ↦ div_nonneg (hu0 _) (pow_nonneg hβ0.le N))
      (fun N ↦ by rw [one_div_pow]; exact div_le_div_of_nonneg_right (hu1 _) (pow_nonneg hβ0.le N))
      hinv
  have heq : (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (d (i + k) : ℝ) / β ^ (k + 1)) =
      fun N : ℕ ↦ u i - u (i + N) / β ^ N := by
    ext N; linarith [sum_range_shift_div_pow_add_rem hβ0 hstep i N]
  rw [heq]; simpa using tendsto_const_nhds.sub hrem0

/-- Shifted finite-horizon telescoping identity for the Rényi greedy expansion $d_\beta(1)$ at any
shift $i \in \mathbb{N}$ and horizon $N \in \mathbb{N}$ when $\beta > 0$. -/
theorem sum_range_shiftSeq_renyiBetaOne_add_rem {β : ℝ} (hβ : 0 < β) (i N : ℕ) :
    (∑ k ∈ Finset.range N, (renyiBetaOne β (i + k) : ℝ) / β ^ (k + 1)) +
      (Dynamics.betaMap β)^[i + N] 1 / β ^ N = (Dynamics.betaMap β)^[i] 1 :=
  sum_range_shift_div_pow_add_rem (d := renyiBetaOne β)
    (u := fun k ↦ (Dynamics.betaMap β)^[k] 1) hβ (renyiBetaOne_step hβ.le) i N

/-- Finite-horizon identity for the Rényi greedy expansion $d_\beta(1)$ when $\beta > 0$. -/
theorem sum_range_renyiBetaOne_add_rem {β : ℝ} (hβ : 0 < β) (N : ℕ) :
    (∑ k ∈ Finset.range N, (renyiBetaOne β k : ℝ) / β ^ (k + 1)) +
      (Dynamics.betaMap β)^[N] 1 / β ^ N = 1 := by
  simpa using sum_range_shiftSeq_renyiBetaOne_add_rem hβ 0 N

/-- Shifted finite-horizon telescoping identity for the quasi-greedy expansion $d_\beta^*(1)$ at any
shift $i \in \mathbb{N}$ and horizon $N \in \mathbb{N}$ when $\beta > 0$. -/
theorem sum_range_shiftSeq_quasiGreedyBetaOne_add_rem {β : ℝ} (hβ : 0 < β) (i N : ℕ) :
    (∑ k ∈ Finset.range N, (quasiGreedyBetaOne β (i + k) : ℝ) / β ^ (k + 1)) +
      Dynamics.upperBetaOrbit β (i + N) / β ^ N = Dynamics.upperBetaOrbit β i :=
  sum_range_shift_div_pow_add_rem hβ (quasiGreedyBetaOne_step β) i N

/-- Finite-horizon identity for the quasi-greedy expansion $d_\beta^*(1)$ when $\beta > 0$. -/
theorem sum_range_quasiGreedyBetaOne_add_rem {β : ℝ} (hβ : 0 < β) (N : ℕ) :
    (∑ k ∈ Finset.range N, (quasiGreedyBetaOne β k : ℝ) / β ^ (k + 1)) +
      Dynamics.upperBetaOrbit β N / β ^ N = 1 := by
  simpa using sum_range_shiftSeq_quasiGreedyBetaOne_add_rem hβ 0 N

/-- Remainder recovery for $d_\beta(1)$: for $\beta > 1$ and every shift $i \in \mathbb{N}$, the
series $\sum_{k \ge 0} d_\beta(1)_{i + k} / \beta^{k + 1}$ converges to $T_\beta^{[i]}(1)$. -/
theorem hasSum_shiftSeq_renyiBetaOne {β : ℝ} (hβ : 1 < β) (i : ℕ) :
    HasSum (fun k : ℕ ↦ (renyiBetaOne β (i + k) : ℝ) / β ^ (k + 1))
      ((Dynamics.betaMap β)^[i] 1) :=
  hasSum_shift_div_pow_of_step hβ (renyiBetaOne_step (zero_lt_one.trans hβ).le)
    (betaMap_iterate_one_nonneg β) (betaMap_iterate_one_le_one β) i

/-- For $\beta > 1$, the Rényi greedy series $\sum_{k \ge 0} d_\beta(1)_k / \beta^{k + 1}$
converges to $1$. -/
theorem hasSum_renyiBetaOne {β : ℝ} (hβ : 1 < β) :
    HasSum (fun k : ℕ ↦ (renyiBetaOne β k : ℝ) / β ^ (k + 1)) 1 := by
  simpa using hasSum_shiftSeq_renyiBetaOne hβ 0

/-- Remainder recovery for $d_\beta^*(1)$: for $\beta > 1$ and every shift $i \in \mathbb{N}$, the
series $\sum_{k \ge 0} d_\beta^*(1)_{i + k} / \beta^{k + 1}$ converges to
$(T_\beta^*)^{[i]}(1)$. -/
theorem hasSum_shiftSeq_quasiGreedyBetaOne {β : ℝ} (hβ : 1 < β) (i : ℕ) :
    HasSum (fun k : ℕ ↦ (quasiGreedyBetaOne β (i + k) : ℝ) / β ^ (k + 1))
      (Dynamics.upperBetaOrbit β i) :=
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  hasSum_shift_div_pow_of_step hβ (quasiGreedyBetaOne_step β)
    (fun k ↦ (Dynamics.upperBetaOrbit_pos hβ0 k).le) (Dynamics.upperBetaOrbit_le_one hβ0) i

/-- For $\beta > 1$, the quasi-greedy series $\sum_{k \ge 0} d_\beta^*(1)_k / \beta^{k + 1}$
converges to $1$. -/
theorem hasSum_quasiGreedyBetaOne {β : ℝ} (hβ : 1 < β) :
    HasSum (fun k : ℕ ↦ (quasiGreedyBetaOne β k : ℝ) / β ^ (k + 1)) 1 := by
  simpa using hasSum_shiftSeq_quasiGreedyBetaOne hβ 0

private lemma eq_of_hasSum_digit_pow_eq {d : ℕ → ℕ} (hne : ∃ k : ℕ, d k ≠ 0) {β₁ β₂ s : ℝ}
    (hβ₁ : 1 < β₁) (hβ₂ : 1 < β₂)
    (hs₁ : HasSum (fun k : ℕ ↦ (d k : ℝ) / β₁ ^ (k + 1)) s)
    (hs₂ : HasSum (fun k : ℕ ↦ (d k : ℝ) / β₂ ^ (k + 1)) s) : β₁ = β₂ := by
  obtain ⟨k₀, hk₀⟩ := hne
  have hlt_absurd : ∀ {x y : ℝ}, 1 < x → x < y →
      HasSum (fun k : ℕ ↦ (d k : ℝ) / x ^ (k + 1)) s →
      HasSum (fun k : ℕ ↦ (d k : ℝ) / y ^ (k + 1)) s → False := fun {x y} hx hxy hx_s hy_s ↦ by
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hle : (fun k : ℕ ↦ (d k : ℝ) / y ^ (k + 1)) ≤ fun k : ℕ ↦ (d k : ℝ) / x ^ (k + 1) :=
      fun k ↦ div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hx0 _)
        (pow_le_pow_left₀ hx0.le hxy.le _)
    have hstrict : (d k₀ : ℝ) / y ^ (k₀ + 1) < (d k₀ : ℝ) / x ^ (k₀ + 1) :=
      div_lt_div_of_pos_left (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk₀)) (pow_pos hx0 _)
        (pow_lt_pow_left₀ hxy hx0.le (by omega))
    exact (hasSum_lt hle hstrict hy_s hx_s).ne rfl
  rcases lt_trichotomy β₁ β₂ with hlt | rfl | hgt
  · exact (hlt_absurd hβ₁ hlt hs₁ hs₂).elim
  · rfl
  · exact (hlt_absurd hβ₂ hgt hs₂ hs₁).elim

/-- Injectivity of the Rényi greedy expansion $d_\beta(1)$ on $(1, \infty)$. -/
theorem eq_of_renyiBetaOne_eq {β₁ β₂ : ℝ} (hβ₁ : 1 < β₁) (hβ₂ : 1 < β₂)
    (h : renyiBetaOne β₁ = renyiBetaOne β₂) : β₁ = β₂ :=
  have hd0 : renyiBetaOne β₁ 0 ≠ 0 := Nat.ne_of_gt (one_le_renyiBetaOne_zero hβ₁)
  eq_of_hasSum_digit_pow_eq ⟨0, hd0⟩ hβ₁ hβ₂ (hasSum_renyiBetaOne hβ₁)
    (by simpa [h] using hasSum_renyiBetaOne hβ₂)

/-- Injectivity of the quasi-greedy expansion $d_\beta^*(1)$ on $(1, \infty)$. -/
theorem eq_of_quasiGreedyBetaOne_eq {β₁ β₂ : ℝ} (hβ₁ : 1 < β₁) (hβ₂ : 1 < β₂)
    (h : quasiGreedyBetaOne β₁ = quasiGreedyBetaOne β₂) : β₁ = β₂ :=
  have hd0 : quasiGreedyBetaOne β₁ 0 ≠ 0 := Nat.ne_of_gt (one_le_quasiGreedyBetaOne_zero hβ₁)
  eq_of_hasSum_digit_pow_eq ⟨0, hd0⟩ hβ₁ hβ₂ (hasSum_quasiGreedyBetaOne hβ₁)
    (by simpa [h] using hasSum_quasiGreedyBetaOne hβ₂)

end RenyiAndQuasiGreedy

/-! ### 3. Simple Parry numbers, Parry numbers, and bridge to `Dynamics.IsBetaNumber` -/

section ParryNumbers

private lemma apply_eq_mod_of_periodic {α : Type*} {f : ℕ → α} {ℓ : ℕ}
    (hper : ∀ k : ℕ, f (k + ℓ) = f k) (k : ℕ) : f k = f (k % ℓ) := by
  have hmul : ∀ a b : ℕ, f (a + ℓ * b) = f a := fun a b ↦
    Nat.recOn b (by simp) fun b ih ↦ by rw [Nat.mul_succ, ← Nat.add_assoc, hper, ih]
  conv_lhs => rw [← Nat.mod_add_div k ℓ]
  exact hmul (k % ℓ) (k / ℓ)

/-- A real base $\beta > 1$ is a simple Parry number if $d_\beta(1)$ has finite support, i.e.,
vanishes from some positive index $\ell$ onward. -/
def IsSimpleParry (β : ℝ) : Prop :=
  1 < β ∧ ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ∀ k : ℕ, ℓ ≤ k → renyiBetaOne β k = 0

/-- Unfolding equation for `IsSimpleParry`. -/
lemma isSimpleParry_def (β : ℝ) :
    IsSimpleParry β = (1 < β ∧ ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ∀ k : ℕ, ℓ ≤ k → renyiBetaOne β k = 0) := rfl

@[simp, grind =]
lemma isSimpleParry_iff {β : ℝ} :
    IsSimpleParry β ↔ 1 < β ∧ ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ∀ k : ℕ, ℓ ≤ k → renyiBetaOne β k = 0 := .rfl

/-- A real base $\beta > 1$ is a Parry number if its Rényi expansion $d_\beta(1)$ is eventually
periodic. -/
def IsParryNumber (β : ℝ) : Prop :=
  1 < β ∧ ∃ n m : ℕ, 1 ≤ m ∧ ∀ k : ℕ, n ≤ k → renyiBetaOne β (k + m) = renyiBetaOne β k

/-- Unfolding equation for `IsParryNumber`. -/
lemma isParryNumber_def (β : ℝ) :
    IsParryNumber β =
      (1 < β ∧ ∃ n m : ℕ, 1 ≤ m ∧ ∀ k : ℕ, n ≤ k → renyiBetaOne β (k + m) = renyiBetaOne β k) :=
  rfl

@[simp, grind =]
lemma isParryNumber_iff {β : ℝ} :
    IsParryNumber β ↔
      1 < β ∧ ∃ n m : ℕ, 1 ≤ m ∧ ∀ k : ℕ, n ≤ k → renyiBetaOne β (k + m) = renyiBetaOne β k :=
  .rfl

/-- Every simple Parry number is a Parry number (eventually constant $0$ with period $1$). -/
theorem IsSimpleParry.isParryNumber {β : ℝ} (h : IsSimpleParry β) : IsParryNumber β :=
  let ⟨hβ, ℓ, _, hℓ⟩ := h
  ⟨hβ, ℓ, 1, le_rfl, fun k hk ↦ by rw [hℓ (k + 1) (by omega), hℓ k hk]⟩

/-- A real number $\beta$ is a Parry number if and only if it is either a simple Parry number or a
non-simple base $\beta > 1$ whose Rényi expansion $d_\beta(1)$ is ultimately periodic. -/
theorem isParryNumber_iff_simple_or_ultimatelyPeriodic {β : ℝ} :
    IsParryNumber β ↔
      IsSimpleParry β ∨
        (1 < β ∧ ¬ IsSimpleParry β ∧
          ∃ n m : ℕ, 1 ≤ m ∧ ∀ k : ℕ, n ≤ k → renyiBetaOne β (k + m) = renyiBetaOne β k) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim IsSimpleParry.isParryNumber fun ⟨hβ, _, hex⟩ ↦ ⟨hβ, hex⟩⟩
  by_cases hs : IsSimpleParry β
  · exact .inl hs
  · exact .inr ⟨h.1, hs, h.2⟩

private lemma betaMap_iterate_one_eq_zero_iff {β : ℝ} (hβ : 1 < β) (ℓ : ℕ) :
    (Dynamics.betaMap β)^[ℓ] 1 = 0 ↔ ∀ k : ℕ, ℓ ≤ k → renyiBetaOne β k = 0 := by
  refine ⟨fun h0 k hk ↦ ?_, fun hall ↦ ?_⟩
  · have hzero : ∀ j : ℕ, (Dynamics.betaMap β)^[ℓ + j] 1 = 0 := fun j ↦
      Nat.recOn j (by simpa using h0) fun j ih ↦ by
        rw [Nat.add_succ, Function.iterate_succ_apply', ih, Dynamics.betaMap_zero]
    have hrem : (Dynamics.betaMap β)^[k] 1 = 0 := by
      simpa [Nat.add_sub_of_le hk] using hzero (k - ℓ)
    simp [renyiBetaOne_apply, hrem]
  · have hsum := hasSum_shiftSeq_renyiBetaOne hβ ℓ
    have hfn : (fun j : ℕ ↦ (renyiBetaOne β (ℓ + j) : ℝ) / β ^ (j + 1)) = 0 := by
      ext j; simp [hall (ℓ + j) (Nat.le_add_right ℓ j)]
    rw [hfn] at hsum; exact hsum.unique hasSum_zero

private lemma isSimpleParry_iff_exists_betaMap_iterate_eq_zero {β : ℝ} (hβ : 1 < β) :
    IsSimpleParry β ↔ ∃ ℓ : ℕ, (Dynamics.betaMap β)^[ℓ] 1 = 0 := by
  rw [isSimpleParry_iff]
  refine ⟨fun ⟨_, ℓ, _, hℓ⟩ ↦ ⟨ℓ, (betaMap_iterate_one_eq_zero_iff hβ ℓ).mpr hℓ⟩,
    fun ⟨ℓ, hℓ⟩ ↦ ⟨hβ, ℓ, ?_, (betaMap_iterate_one_eq_zero_iff hβ ℓ).mp hℓ⟩⟩
  rcases eq_or_ne ℓ 0 with rfl | hne
  · simp at hℓ
  · exact Nat.one_le_iff_ne_zero.mpr hne

private lemma upperBetaOrbit_eq_betaMap_iterate_of_not_isSimpleParry {β : ℝ} (hβ : 1 < β)
    (hns : ¬ IsSimpleParry β) (k : ℕ) :
    Dynamics.upperBetaOrbit β k = (Dynamics.betaMap β)^[k] 1 := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hne0 : ∀ n : ℕ, (Dynamics.betaMap β)^[n] 1 ≠ 0 := fun n hn ↦
    hns ((isSimpleParry_iff_exists_betaMap_iterate_eq_zero hβ).mpr ⟨n, hn⟩)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Dynamics.upperBetaOrbit_succ, ih, Function.iterate_succ_apply']
    have hrpos : 0 < (Dynamics.betaMap β)^[k] 1 :=
      lt_of_le_of_ne (betaMap_iterate_one_nonneg β k) (hne0 k).symm
    refine Dynamics.upperBetaMap_eq_betaMap_of_not_int (mul_pos hβ0 hrpos) fun m hm ↦ ?_
    apply hne0 (k + 1)
    rw [Function.iterate_succ_apply', Dynamics.betaMap_apply, hm, Int.fract_natCast]

/-- If $\beta > 1$ is not a simple Parry number, then $d_\beta^*(1)$ coincides with $d_\beta(1)$. -/
theorem quasiGreedyBetaOne_eq_renyiBetaOne_of_not_isSimpleParry {β : ℝ} (hβ : 1 < β)
    (hns : ¬ IsSimpleParry β) : quasiGreedyBetaOne β = renyiBetaOne β := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  ext k
  have hk := upperBetaOrbit_eq_betaMap_iterate_of_not_isSimpleParry hβ hns k
  have hk1 := upperBetaOrbit_eq_betaMap_iterate_of_not_isSimpleParry hβ hns (k + 1)
  have hs1 := quasiGreedyBetaOne_step β k
  have hs2 := renyiBetaOne_step hβ0.le k
  rw [hk, hk1] at hs1
  exact_mod_cast (by linarith : (quasiGreedyBetaOne β k : ℝ) = (renyiBetaOne β k : ℝ))

/-- For a simple Parry number $\beta$ whose finite expansion $d_\beta(1)$ has last nonzero digit at
$\ell - 1$ ($\ell \ge 1$), the upper orbit $(T_\beta^*)^{[k]}(1)$ is periodic of period $\ell$ and
$d_\beta^*(1) = (d_0 \cdots d_{\ell - 2} (d_{\ell - 1} - 1))^\omega$. -/
theorem quasiGreedyBetaOne_of_isSimpleParry_length {β : ℝ} (hβ : 1 < β) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hlast : renyiBetaOne β (ℓ - 1) ≠ 0) (htail : ∀ k : ℕ, ℓ ≤ k → renyiBetaOne β k = 0) :
    (∀ k : ℕ, Dynamics.upperBetaOrbit β (k + ℓ) = Dynamics.upperBetaOrbit β k) ∧
      ∀ k : ℕ, quasiGreedyBetaOne β k =
        if k % ℓ = ℓ - 1 then renyiBetaOne β (ℓ - 1) - 1 else renyiBetaOne β (k % ℓ) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hrℓ : (Dynamics.betaMap β)^[ℓ] 1 = 0 := (betaMap_iterate_one_eq_zero_iff hβ ℓ).mpr htail
  have hr_ne : ∀ j < ℓ, (Dynamics.betaMap β)^[j] 1 ≠ 0 := fun j _ hr0 ↦
    hlast ((betaMap_iterate_one_eq_zero_iff hβ j).mp hr0 (ℓ - 1) (by omega))
  have horb_eq : ∀ j < ℓ, Dynamics.upperBetaOrbit β j = (Dynamics.betaMap β)^[j] 1 := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Dynamics.upperBetaOrbit_succ, ih (by omega), Function.iterate_succ_apply']
      have hrpos : 0 < (Dynamics.betaMap β)^[j] 1 :=
        lt_of_le_of_ne (betaMap_iterate_one_nonneg β j) (hr_ne j (by omega)).symm
      refine Dynamics.upperBetaMap_eq_betaMap_of_not_int (mul_pos hβ0 hrpos) fun m hm ↦ ?_
      apply hr_ne (j + 1) hj
      rw [Function.iterate_succ_apply', Dynamics.betaMap_apply, hm, Int.fract_natCast]
  have hstep_last : β * Dynamics.upperBetaOrbit β (ℓ - 1) = (renyiBetaOne β (ℓ - 1) : ℝ) := by
    rw [horb_eq (ℓ - 1) (by omega)]
    have hs := renyiBetaOne_step hβ0.le (ℓ - 1)
    rw [show ℓ - 1 + 1 = ℓ by omega, hrℓ, add_zero] at hs
    exact hs.symm
  have hd_one : 1 ≤ renyiBetaOne β (ℓ - 1) := Nat.one_le_iff_ne_zero.mpr hlast
  have horb_ℓ : Dynamics.upperBetaOrbit β ℓ = 1 := by
    rw [show ℓ = (ℓ - 1) + 1 by omega, Dynamics.upperBetaOrbit_succ, Dynamics.upperBetaMap_apply,
      hstep_last, Nat.ceil_natCast, Nat.cast_sub hd_one, Nat.cast_one]
    ring
  have hper_orb : ∀ k : ℕ, Dynamics.upperBetaOrbit β (k + ℓ) = Dynamics.upperBetaOrbit β k :=
    fun k ↦ Nat.recOn k (by simpa using horb_ℓ) fun k ih ↦ by
      rw [Nat.succ_add, Dynamics.upperBetaOrbit_succ, ih, ← Dynamics.upperBetaOrbit_succ]
  refine ⟨hper_orb, fun k ↦ ?_⟩
  have hq_mod : quasiGreedyBetaOne β k = quasiGreedyBetaOne β (k % ℓ) := by
    simp only [quasiGreedyBetaOne_apply, apply_eq_mod_of_periodic hper_orb k]
  rw [hq_mod]
  have hmod_lt : k % ℓ < ℓ := Nat.mod_lt k (by omega)
  split_ifs with hm
  · rw [hm, quasiGreedyBetaOne_apply, hstep_last, Nat.ceil_natCast]
  · have hs1 := quasiGreedyBetaOne_step β (k % ℓ)
    have hs2 := renyiBetaOne_step hβ0.le (k % ℓ)
    rw [horb_eq (k % ℓ) hmod_lt, horb_eq (k % ℓ + 1) (by omega)] at hs1
    exact_mod_cast (by linarith : (quasiGreedyBetaOne β (k % ℓ) : ℝ) = renyiBetaOne β (k % ℓ))

/-- Every simple Parry number $\beta$ admits a unique positive length $\ell \ge 1$ with
$d_\beta(1)_{\ell - 1} \ne 0$ and $d_\beta(1)_k = 0$ for all $k \ge \ell$, and $d_\beta^*(1)$ is
purely periodic of period $\ell$ given by $(d_0 \cdots d_{\ell - 2} (d_{\ell - 1} - 1))^\omega$. -/
theorem existsUnique_length_and_quasiGreedyBetaOne_of_isSimpleParry {β : ℝ}
    (h : IsSimpleParry β) :
    ∃! ℓ : ℕ, 1 ≤ ℓ ∧ renyiBetaOne β (ℓ - 1) ≠ 0 ∧ (∀ k : ℕ, ℓ ≤ k → renyiBetaOne β k = 0) ∧
      ∀ k : ℕ, quasiGreedyBetaOne β k =
        if k % ℓ = ℓ - 1 then renyiBetaOne β (ℓ - 1) - 1 else renyiBetaOne β (k % ℓ) := by
  have hβ : 1 < β := h.1
  have hex0 : ∃ n : ℕ, (Dynamics.betaMap β)^[n] 1 = 0 :=
    (isSimpleParry_iff_exists_betaMap_iterate_eq_zero hβ).mp h
  classical
  let ℓ := Nat.find hex0
  have hrℓ : (Dynamics.betaMap β)^[ℓ] 1 = 0 := Nat.find_spec hex0
  have hℓ1 : 1 ≤ ℓ := by
    rcases eq_or_ne ℓ 0 with h0 | hne
    · simp [h0] at hrℓ
    · exact Nat.one_le_iff_ne_zero.mpr hne
  have htail : ∀ k : ℕ, ℓ ≤ k → renyiBetaOne β k = 0 :=
    (betaMap_iterate_one_eq_zero_iff hβ ℓ).mp hrℓ
  have hlast : renyiBetaOne β (ℓ - 1) ≠ 0 := by
    intro hd0
    have hr_prev_ne : (Dynamics.betaMap β)^[ℓ - 1] 1 ≠ 0 := Nat.find_min hex0 (by omega)
    have hr_prev_pos : 0 < (Dynamics.betaMap β)^[ℓ - 1] 1 :=
      lt_of_le_of_ne (betaMap_iterate_one_nonneg β _) hr_prev_ne.symm
    have hs := renyiBetaOne_step (zero_lt_one.trans hβ).le (ℓ - 1)
    rw [show ℓ - 1 + 1 = ℓ by omega, hrℓ, hd0, Nat.cast_zero, zero_add] at hs
    linarith [mul_pos (zero_lt_one.trans hβ) hr_prev_pos]
  refine ⟨ℓ, ⟨hℓ1, hlast, htail,
    (quasiGreedyBetaOne_of_isSimpleParry_length hβ hℓ1 hlast htail).2⟩, ?_⟩
  rintro ℓ' ⟨_, hlast', htail', _⟩
  rcases lt_trichotomy ℓ' ℓ with hlt | rfl | hgt
  · exact (hlast (htail' (ℓ - 1) (by omega))).elim
  · rfl
  · exact (hlast' (htail (ℓ' - 1) (by omega))).elim

/-- Equivalence between Parry numbers (eventually periodic $d_\beta(1)$) and
`Dynamics.IsBetaNumber` (finite upper orbit $(T_\beta^*)^{[n]}(1)$). -/
theorem isParryNumber_iff_isBetaNumber {β : ℝ} :
    IsParryNumber β ↔ Dynamics.IsBetaNumber β := by
  refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun ⟨hβ, hfin⟩ ↦ ?_⟩
  · by_cases hs : IsSimpleParry β
    · obtain ⟨ℓ, ⟨hℓ1, hlast, htail, _⟩, _⟩ :=
        existsUnique_length_and_quasiGreedyBetaOne_of_isSimpleParry hs
      have hper := (quasiGreedyBetaOne_of_isSimpleParry_length h.1 hℓ1 hlast htail).1
      refine ((Finset.range ℓ).image (Dynamics.upperBetaOrbit β)).finite_toSet.subset ?_
      rintro _ ⟨k, rfl⟩
      rw [apply_eq_mod_of_periodic hper k]
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨k % ℓ, Finset.mem_range.mpr (Nat.mod_lt k (by omega)), rfl⟩)
    · obtain ⟨n, m, hm1, hper⟩ := h.2
      have horb_eq := upperBetaOrbit_eq_betaMap_iterate_of_not_isSimpleParry h.1 hs
      have horb_per : ∀ k : ℕ, n ≤ k →
          Dynamics.upperBetaOrbit β (k + m) = Dynamics.upperBetaOrbit β k := by
        intro k hk
        rw [horb_eq (k + m), horb_eq k]
        have hs1 := hasSum_shiftSeq_renyiBetaOne h.1 (k + m)
        have hs2 := hasSum_shiftSeq_renyiBetaOne h.1 k
        have hfn : (fun j : ℕ ↦ (renyiBetaOne β (k + m + j) : ℝ) / β ^ (j + 1)) =
            fun j : ℕ ↦ (renyiBetaOne β (k + j) : ℝ) / β ^ (j + 1) := by
          ext j; rw [show k + m + j = (k + j) + m by omega, hper (k + j) (by omega)]
        rw [hfn] at hs1; exact hs1.unique hs2
      refine ((Finset.range (n + m)).image (Dynamics.upperBetaOrbit β)).finite_toSet.subset ?_
      rintro _ ⟨k, rfl⟩
      by_cases hkn : k < n
      · exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩)
      · push Not at hkn
        have hmul : ∀ a b : ℕ, n ≤ a →
            Dynamics.upperBetaOrbit β (a + m * b) = Dynamics.upperBetaOrbit β a :=
          fun a b ha ↦ Nat.recOn b (by simp) fun b ih ↦ by
            rw [Nat.mul_succ, ← Nat.add_assoc, horb_per (a + m * b) (by omega), ih]
        have hk_eq : k = (n + (k - n) % m) + m * ((k - n) / m) := by
          rw [Nat.add_assoc, Nat.mod_add_div, Nat.add_sub_of_le hkn]
        have horb_k :
            Dynamics.upperBetaOrbit β k = Dynamics.upperBetaOrbit β (n + (k - n) % m) := by
          conv_lhs => rw [hk_eq]
          exact hmul _ _ (by omega)
        rw [horb_k]
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨n + (k - n) % m, Finset.mem_range.mpr (Nat.add_lt_add_left (Nat.mod_lt (k - n) hm1) n),
            rfl⟩)
  · by_cases hs : IsSimpleParry β
    · exact hs.isParryNumber
    · have hnot_inj : ¬ Function.Injective (Dynamics.upperBetaOrbit β) :=
        fun hinj ↦ Set.infinite_range_of_injective hinj hfin
      simp only [Function.Injective, not_forall, exists_prop] at hnot_inj
      obtain ⟨i, j, heq, hij⟩ := hnot_inj
      obtain ⟨n, m, hm1, horb_nm⟩ : ∃ n m : ℕ, 1 ≤ m ∧
          Dynamics.upperBetaOrbit β (n + m) = Dynamics.upperBetaOrbit β n := by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact ⟨i, j - i, by omega, by simpa [Nat.add_sub_of_le hlt.le] using heq.symm⟩
        · exact ⟨j, i - j, by omega, by simpa [Nat.add_sub_of_le hgt.le] using heq⟩
      have horb_per : ∀ t : ℕ,
          Dynamics.upperBetaOrbit β (n + t + m) = Dynamics.upperBetaOrbit β (n + t) :=
        fun t ↦ Nat.recOn t (by simpa using horb_nm) fun t ih ↦ by
          rw [show n + (t + 1) + m = (n + t + m) + 1 by omega,
            show n + (t + 1) = (n + t) + 1 by omega,
            Dynamics.upperBetaOrbit_succ, ih, ← Dynamics.upperBetaOrbit_succ]
      have hqg := quasiGreedyBetaOne_eq_renyiBetaOne_of_not_isSimpleParry hβ hs
      refine ⟨hβ, n, m, hm1, fun k hk ↦ ?_⟩
      rw [← hqg, quasiGreedyBetaOne_apply, quasiGreedyBetaOne_apply,
        show k + m = n + (k - n) + m by omega, horb_per (k - n), show n + (k - n) = k by omega]

/-- For every Parry number $\beta$, the quasi-greedy expansion $d_\beta^*(1)$ is eventually
periodic. -/
theorem eventuallyPeriodic_quasiGreedyBetaOne_of_isParryNumber {β : ℝ} (h : IsParryNumber β) :
    ∃ n m : ℕ, 1 ≤ m ∧ ∀ k : ℕ, n ≤ k →
      quasiGreedyBetaOne β (k + m) = quasiGreedyBetaOne β k := by
  by_cases hs : IsSimpleParry β
  · obtain ⟨ℓ, ⟨hℓ1, hlast, htail, _⟩, _⟩ :=
      existsUnique_length_and_quasiGreedyBetaOne_of_isSimpleParry hs
    have hper := (quasiGreedyBetaOne_of_isSimpleParry_length h.1 hℓ1 hlast htail).1
    exact ⟨0, ℓ, hℓ1, fun k _ ↦ by simp only [quasiGreedyBetaOne_apply, hper k]⟩
  · obtain ⟨n, m, hm1, hper⟩ := h.2
    have hqg := quasiGreedyBetaOne_eq_renyiBetaOne_of_not_isSimpleParry h.1 hs
    exact ⟨n, m, hm1, fun k hk ↦ by simpa [hqg] using hper k hk⟩

end ParryNumbers

/-! ### 4. Parry's 1960 characterization of greedy $\beta$-expansions of $1$ -/

section ParryCharacterization

/-- Forward direction of Parry's theorem: for every $\beta > 1$, the Rényi greedy expansion
$d_\beta(1)$ satisfies the strict Parry condition. -/
theorem satisfiesStrictParry_renyiBetaOne {β : ℝ} (hβ : 1 < β) :
    SatisfiesStrictParry (renyiBetaOne β) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  refine ⟨?_, fun i hi ↦ ?_⟩
  · refine oneZeroSeq_lt_iff_one_le_and_ne.mpr ⟨one_le_renyiBetaOne_zero hβ, fun heq ↦ ?_⟩
    have hs := hasSum_renyiBetaOne hβ
    rw [heq] at hs
    have hs0 : HasSum (fun k : ℕ ↦ (oneZeroSeq k : ℝ) / β ^ (k + 1)) (1 / β) := by
      simpa using hasSum_single (f := fun k : ℕ ↦ (oneZeroSeq k : ℝ) / β ^ (k + 1)) 0
        fun k hk ↦ by simp [oneZeroSeq_of_ne_zero hk]
    have h1 : 1 = 1 / β := hs.unique hs0
    field_simp [hβ0.ne'] at h1
    linarith
  · have hne : shiftSeq i (renyiBetaOne β) ≠ renyiBetaOne β := by
      intro heq
      have hs_shift := hasSum_shiftSeq_renyiBetaOne hβ i
      have hfn : (fun k : ℕ ↦ (renyiBetaOne β (i + k) : ℝ) / β ^ (k + 1)) =
          fun k : ℕ ↦ (renyiBetaOne β k : ℝ) / β ^ (k + 1) := by
        ext k
        have hk : renyiBetaOne β (i + k) = renyiBetaOne β k := congr_fun heq k
        rw [hk]
      rw [hfn] at hs_shift
      linarith [hs_shift.unique (hasSum_renyiBetaOne hβ), betaMap_iterate_one_lt_one β hi]
    have hnot_gt : ¬ (toLex (renyiBetaOne β) < toLex (shiftSeq i (renyiBetaOne β))) := by
      intro hgt
      obtain ⟨k, hjk, hlt⟩ := toLex_lt_iff.mp hgt
      have horb_lt : ∀ m ≤ k, (Dynamics.betaMap β)^[i + m] 1 < (Dynamics.betaMap β)^[m] 1 := by
        intro m hm
        induction m with
        | zero => simpa using betaMap_iterate_one_lt_one β hi
        | succ m ih =>
          have hd_eq : renyiBetaOne β (i + m) = renyiBetaOne β m := (hjk m (by omega)).symm
          have hs1 := renyiBetaOne_step hβ0.le (i + m)
          have hs2 := renyiBetaOne_step hβ0.le m
          rw [show i + (m + 1) = i + m + 1 by omega]
          rw [hd_eq] at hs1
          linarith [mul_lt_mul_of_pos_left (ih (by omega)) hβ0]
      have hle : renyiBetaOne β (i + k) ≤ renyiBetaOne β k :=
        Nat.floor_mono (mul_le_mul_of_nonneg_left (horb_lt k le_rfl).le hβ0.le)
      exact not_lt_of_ge hle hlt
    exact lt_of_le_of_ne (not_lt.mp hnot_gt) fun h ↦ hne (toLex.injective h)

private lemma hasSum_const_div_pow_succ {M x : ℝ} (hx : 1 < x) :
    HasSum (fun k : ℕ ↦ M / x ^ (k + 1)) (M / (x - 1)) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hx1 : x - 1 ≠ 0 := by linarith
  have hm := (hasSum_geometric_of_lt_one (r := 1 / x) (by positivity)
    ((div_lt_one hx0).mpr hx)).mul_left (M / x)
  have hfn : (fun k : ℕ ↦ M / x * (1 / x) ^ k) = fun k : ℕ ↦ M / x ^ (k + 1) := by
    ext k; rw [one_div_pow, pow_succ']; ring
  have hval : M / x * (1 - 1 / x)⁻¹ = M / (x - 1) := by field_simp [hx0.ne', hx1]
  rwa [hfn, hval] at hm

private lemma summable_digit_div_pow_succ {d : ℕ → ℕ} (hb : ∀ k : ℕ, d k ≤ d 0) {x : ℝ}
    (hx : 1 < x) : Summable (fun k : ℕ ↦ (d k : ℝ) / x ^ (k + 1)) :=
  have hx0 : 0 < x := zero_lt_one.trans hx
  Summable.of_nonneg_of_le (fun _ ↦ div_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0.le _))
    (fun k ↦ div_le_div_of_nonneg_right (by exact_mod_cast hb k) (pow_nonneg hx0.le _))
    (hasSum_const_div_pow_succ (M := (d 0 : ℝ)) hx).summable

private lemma exists_base_tsum_eq_one_of_satisfiesStrictParry {d : ℕ → ℕ}
    (hd : SatisfiesStrictParry d) :
    ∃ β : ℝ, 1 < β ∧ (∑' k : ℕ, (d k : ℝ) / β ^ (k + 1)) = 1 := by
  have hd0 : 1 ≤ d 0 := hd.one_le_zero
  have hbnd : ∀ k : ℕ, d k ≤ d 0 := hd.apply_le_zero
  let b : ℝ := (d 0 : ℝ) + 2
  have hb_gt3 : (3 : ℝ) ≤ b := by
    dsimp [b]; linarith [show (1 : ℝ) ≤ (d 0 : ℝ) by exact_mod_cast hd0]
  have hb1 : 1 < b := by linarith
  have hfb : (∑' k : ℕ, (d k : ℝ) / b ^ (k + 1)) ≤ 1 := by
    have hb0 : 0 < b := zero_lt_one.trans hb1
    have hle := hasSum_le
      (fun k : ℕ ↦ div_le_div_of_nonneg_right (by exact_mod_cast hbnd k) (pow_nonneg hb0.le _))
      (summable_digit_div_pow_succ hbnd hb1).hasSum
      (hasSum_const_div_pow_succ (M := (d 0 : ℝ)) hb1)
    have hval : (d 0 : ℝ) / (b - 1) ≤ 1 := by
      dsimp [b]; rw [show (d 0 : ℝ) + 2 - 1 = (d 0 : ℝ) + 1 by ring]
      exact (div_le_one (by positivity)).mpr (by linarith)
    exact hle.trans hval
  have hex_a : ∃ a : ℝ, 1 < a ∧ a ≤ b ∧ 1 ≤ ∑' k : ℕ, (d k : ℝ) / a ^ (k + 1) := by
    rcases lt_or_eq_of_le hd0 with hd2 | hd1
    · refine ⟨3 / 2, by norm_num, by linarith, ?_⟩
      have h0 := (summable_digit_div_pow_succ hbnd (x := 3 / 2) (by norm_num)).le_tsum 0
        fun _ _ ↦ by positivity
      have hd2' : (2 : ℝ) ≤ (d 0 : ℝ) := by exact_mod_cast hd2
      have hterm : (1 : ℝ) ≤ (d 0 : ℝ) / (3 / 2 : ℝ) ^ (0 + 1) := by rw [pow_one]; linarith
      exact hterm.trans h0
    · have hne := (oneZeroSeq_lt_iff_one_le_and_ne.mp hd.1).2
      have hex_m : ∃ m : ℕ, 1 ≤ m ∧ 1 ≤ d m := by
        by_contra hno; push Not at hno; apply hne; ext k
        rcases eq_or_ne k 0 with rfl | hk
        · exact hd1.symm
        · rw [oneZeroSeq_of_ne_zero hk]
          have hlt1 := hno k (Nat.one_le_iff_ne_zero.mpr hk)
          omega
      obtain ⟨m, hm1, hdm⟩ := hex_m
      let t : ℝ := 1 / (2 * ((m : ℝ) + 1))
      let a : ℝ := 1 / (1 - t)
      have hm_cast : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have ht_pos : 0 < t := by positivity
      have ht_le : t ≤ 1 / 4 := by
        dsimp [t]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have ha1 : 1 < a := by dsimp [a]; exact (one_lt_div (by linarith)).mpr (by linarith)
      have ha_le : a ≤ b := by
        have ha43 : a ≤ 4 / 3 := by
          dsimp [a]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        linarith
      refine ⟨a, ha1, ha_le, ?_⟩
      have ha0 : 0 < a := zero_lt_one.trans ha1
      have hpair := (summable_digit_div_pow_succ hbnd ha1).sum_le_tsum ({0, m} : Finset ℕ)
        fun _ _ ↦ by positivity
      rw [Finset.sum_pair (by omega : 0 ≠ m)] at hpair
      have ha_inv : 1 / a = 1 - t := by dsimp [a]; rw [one_div_one_div]
      have hbern : 1 / 2 ≤ (1 - t) ^ (m + 1) := by
        have hb' := one_add_mul_le_pow (a := -t) (by linarith) (m + 1)
        rw [← sub_eq_add_neg] at hb'
        have hmul : ((m + 1 : ℕ) : ℝ) * (-t) = -(1 / 2) := by
          dsimp [t]; push_cast
          have hden : 2 * ((m : ℝ) + 1) ≠ 0 := by linarith
          field_simp [hden]
        linarith
      have ht0 : 1 - t ≤ (d 0 : ℝ) / a ^ (0 + 1) := by rw [← hd1, Nat.cast_one, pow_one, ha_inv]
      have htm : (1 - t) ^ (m + 1) ≤ (d m : ℝ) / a ^ (m + 1) := by
        calc
          (1 - t) ^ (m + 1) = (1 / a) ^ (m + 1) := by rw [ha_inv]
          _ = 1 / a ^ (m + 1) := one_div_pow a (m + 1)
          _ ≤ (d m : ℝ) / a ^ (m + 1) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hdm) (pow_nonneg ha0.le _)
      linarith
  obtain ⟨a, ha1, hab, hfa⟩ := hex_a
  have ha0 : 0 < a := zero_lt_one.trans ha1
  have hcont : ContinuousOn (fun x : ℝ ↦ ∑' k : ℕ, (d k : ℝ) / x ^ (k + 1)) (Set.Icc a b) :=
    continuousOn_tsum (u := fun k : ℕ ↦ (d 0 : ℝ) / a ^ (k + 1))
      (fun k ↦ continuousOn_const.div (continuousOn_pow (k + 1))
        fun _ hx ↦ pow_ne_zero _ (by linarith [hx.1]))
      (hasSum_const_div_pow_succ (M := (d 0 : ℝ)) ha1).summable
      fun k x hx ↦ by
        have hx0 : 0 < x := lt_of_lt_of_le ha0 hx.1
        rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0.le _))]
        exact div_le_div₀ (Nat.cast_nonneg _) (by exact_mod_cast hbnd k) (pow_pos ha0 _)
          (pow_le_pow_left₀ ha0.le hx.1 _)
  obtain ⟨β, hβ_mem, hβ_eq⟩ := intermediate_value_Icc' hab hcont ⟨hfb, hfa⟩
  exact ⟨β, lt_of_lt_of_le ha1 hβ_mem.1, hβ_eq⟩

private lemma shift_tsum_lt_one_of_satisfiesStrictParry {d : ℕ → ℕ}
    (hd : SatisfiesStrictParry d) {β : ℝ} (hβ : 1 < β)
    (hβ1 : (∑' k : ℕ, (d k : ℝ) / β ^ (k + 1)) = 1) {i : ℕ} (hi : 1 ≤ i) :
    (∑' k : ℕ, (d (i + k) : ℝ) / β ^ (k + 1)) < 1 := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hsum0 : Summable (fun k : ℕ ↦ (d k : ℝ) / β ^ (k + 1)) :=
    summable_digit_div_pow_succ hd.apply_le_zero hβ
  have hlt_shift : ∀ n : ℕ, ∃ r : ℕ, (∀ j < r, d (i + n + j) = d j) ∧ d (i + n + r) < d r :=
    fun n ↦ toLex_lt_iff.mp (hd.2 (i + n) (by omega))
  obtain ⟨r, hr_spec⟩ : ∃ r : ℕ → ℕ,
      ∀ n : ℕ, (∀ j < r n, d (i + n + j) = d j) ∧ d (i + n + r n) < d (r n) :=
    ⟨fun n ↦ (hlt_shift n).choose, fun n ↦ (hlt_shift n).choose_spec⟩
  obtain ⟨B, hB_zero, hB_succ⟩ :
      ∃ B : ℕ → ℕ, B 0 = 0 ∧ ∀ t : ℕ, B (t + 1) = B t + (r (B t) + 1) :=
    ⟨fun t ↦ Nat.recOn t 0 fun _ bt ↦ bt + (r bt + 1), rfl, fun _ ↦ rfl⟩
  have hB_ge : ∀ t : ℕ, t ≤ B t := fun t ↦
    Nat.recOn t (Nat.zero_le _) fun t ih ↦ by rw [hB_succ]; omega
  have hblock : ∀ t : ℕ,
      (∑ j ∈ Finset.range (r (B t) + 1), (d (i + (B t + j)) : ℝ) / β ^ (B t + j + 1)) ≤
        (1 / β ^ B t) * (∑ j ∈ Finset.range (r (B t) + 1), (d j : ℝ) / β ^ (j + 1)) -
          1 / β ^ B (t + 1) := by
    intro t
    have hspec := hr_spec (B t)
    have hinner : (∑ j ∈ Finset.range (r (B t) + 1), (d (i + B t + j) : ℝ) / β ^ (j + 1)) ≤
        (∑ j ∈ Finset.range (r (B t) + 1), (d j : ℝ) / β ^ (j + 1)) -
          1 / β ^ (r (B t) + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hpre : (∑ j ∈ Finset.range (r (B t)), (d (i + B t + j) : ℝ) / β ^ (j + 1)) =
          ∑ j ∈ Finset.range (r (B t)), (d j : ℝ) / β ^ (j + 1) :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hspec.1 j (Finset.mem_range.mp hj)]
      have hlast_le : (d (i + B t + r (B t)) : ℝ) + 1 ≤ (d (r (B t)) : ℝ) :=
        by exact_mod_cast hspec.2
      have hlast_div : (d (i + B t + r (B t)) : ℝ) / β ^ (r (B t) + 1) ≤
          (d (r (B t)) : ℝ) / β ^ (r (B t) + 1) - 1 / β ^ (r (B t) + 1) := by
        rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) (pow_nonneg hβ0.le _)
      linarith
    have hfactor : (∑ j ∈ Finset.range (r (B t) + 1),
          (d (i + (B t + j)) : ℝ) / β ^ (B t + j + 1)) =
        (1 / β ^ B t) * ∑ j ∈ Finset.range (r (B t) + 1),
          (d (i + B t + j) : ℝ) / β ^ (j + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show i + (B t + j) = i + B t + j by omega, Nat.add_assoc, pow_add]; ring
    rw [hfactor]
    have hmul := mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ 1 / β ^ B t)
    have hpowB : (1 / β ^ B t) * (1 / β ^ (r (B t) + 1)) = 1 / β ^ B (t + 1) := by
      rw [hB_succ, pow_add]; ring
    linarith
  have hblock_weak : ∀ t : ℕ,
      (∑ j ∈ Finset.range (r (B t) + 1), (d (i + (B t + j)) : ℝ) / β ^ (B t + j + 1)) ≤
        1 / β ^ B t - 1 / β ^ B (t + 1) := by
    intro t
    have hp := hsum0.sum_le_tsum (Finset.range (r (B t) + 1)) fun _ _ ↦ by positivity
    rw [hβ1] at hp
    have hm := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 1 / β ^ B t)
    linarith [hblock t]
  have hnn : ∀ k : ℕ, 0 ≤ (d (i + k) : ℝ) / β ^ (k + 1) := fun _ ↦ by positivity
  by_cases hfin : ∃ K : ℕ, ∀ k : ℕ, K ≤ k → d k = 0
  · obtain ⟨K, hK⟩ := hfin
    let T : ℕ := max K 1
    have hTK : K ≤ B T := (le_max_left K 1).trans (hB_ge T)
    have htel : ∀ s : ℕ,
        (∑ k ∈ Finset.range (B s), (d (i + k) : ℝ) / β ^ (k + 1)) ≤ 1 - 1 / β ^ B s := fun s ↦
      Nat.recOn s (by simp [hB_zero]) fun s ih ↦ by
        have hbw := hblock_weak s
        rw [hB_succ] at hbw ⊢
        rw [Finset.sum_range_add]
        linarith
    have hall : ∀ N : ℕ,
        (∑ k ∈ Finset.range N, (d (i + k) : ℝ) / β ^ (k + 1)) ≤ 1 - 1 / β ^ B T := by
      intro N
      rcases le_or_gt N (B T) with hNB | hNB
      · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNB)
          fun _ _ _ ↦ hnn _).trans (htel T)
      · rw [show N = B T + (N - B T) by omega, Finset.sum_range_add]
        have htail0 : (∑ j ∈ Finset.range (N - B T),
            (d (i + (B T + j)) : ℝ) / β ^ (B T + j + 1)) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by simp [hK (i + (B T + j)) (by omega)]
        rw [htail0, add_zero]; exact htel T
    have hBT_pos : 0 < 1 / β ^ B T := by positivity
    exact (Real.tsum_le_of_sum_range_le hnn hall).trans_lt (by linarith)
  · push Not at hfin
    obtain ⟨q, hq_ge, hq_ne⟩ := hfin (B 1)
    have hq1 : (1 : ℝ) ≤ (d q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq_ne
    have hB1_eq : B 1 = r (B 0) + 1 := by rw [hB_succ, hB_zero, zero_add]
    have hsub_sum : (∑ j ∈ Finset.range (r (B 0) + 1), (d j : ℝ) / β ^ (j + 1)) ≤
        1 - 1 / β ^ (q + 1) := by
      have hq_not_mem : q ∉ Finset.range (r (B 0) + 1) := by rw [Finset.mem_range]; omega
      have hins := hsum0.sum_le_tsum (insert q (Finset.range (r (B 0) + 1))) fun _ _ ↦ by positivity
      rw [Finset.sum_insert hq_not_mem, hβ1] at hins
      linarith [div_le_div_of_nonneg_right hq1 (pow_nonneg hβ0.le (q + 1))]
    have hblock0 : (∑ k ∈ Finset.range (B 1), (d (i + k) : ℝ) / β ^ (k + 1)) ≤
        1 - 1 / β ^ (q + 1) - 1 / β ^ B 1 := by
      have hb0 := hblock 0
      rw [hB_zero, pow_zero, div_one, one_mul] at hb0
      simp only [zero_add] at hb0
      rw [hB_zero] at hB1_eq hsub_sum
      rw [hB1_eq] at hb0 ⊢
      linarith
    have htel : ∀ m : ℕ,
        (∑ k ∈ Finset.range (B (m + 1)), (d (i + k) : ℝ) / β ^ (k + 1)) ≤
          1 - 1 / β ^ (q + 1) - 1 / β ^ B (m + 1) := fun m ↦
      Nat.recOn m hblock0 fun m ih ↦ by
        have hbw := hblock_weak (m + 1)
        rw [hB_succ (m + 1)] at hbw ⊢
        rw [Finset.sum_range_add]
        linarith
    have hall : ∀ N : ℕ,
        (∑ k ∈ Finset.range N, (d (i + k) : ℝ) / β ^ (k + 1)) ≤ 1 - 1 / β ^ (q + 1) := by
      intro N
      have hNB : N ≤ B (N + 1) := (Nat.le_succ N).trans (hB_ge (N + 1))
      have hpos : 0 ≤ 1 / β ^ B (N + 1) := by positivity
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNB)
        fun _ _ _ ↦ hnn _).trans ((htel N).trans (by linarith))
    have hq_pos : 0 < 1 / β ^ (q + 1) := by positivity
    exact (Real.tsum_le_of_sum_range_le hnn hall).trans_lt (by linarith)

/-- Converse direction of Parry's theorem: every sequence $d : \mathbb{N} \to \mathbb{N}$
satisfying the strict Parry condition is the Rényi greedy expansion $d_\beta(1)$ of a real base
$\beta > 1$. -/
theorem exists_renyiBetaOne_eq_of_satisfiesStrictParry {d : ℕ → ℕ} (hd : SatisfiesStrictParry d) :
    ∃ β : ℝ, 1 < β ∧ renyiBetaOne β = d := by
  obtain ⟨β, hβ, hβ1⟩ := exists_base_tsum_eq_one_of_satisfiesStrictParry hd
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  obtain ⟨s, hs_def⟩ : ∃ s : ℕ → ℝ, ∀ i : ℕ, s i = ∑' k : ℕ, (d (i + k) : ℝ) / β ^ (k + 1) :=
    ⟨fun i ↦ ∑' k : ℕ, (d (i + k) : ℝ) / β ^ (k + 1), fun _ ↦ rfl⟩
  have hs_sum : ∀ i : ℕ, HasSum (fun k : ℕ ↦ (d (i + k) : ℝ) / β ^ (k + 1)) (s i) := by
    intro i; rw [hs_def i]
    exact (Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ div_le_div_of_nonneg_right (by exact_mod_cast hd.apply_le_zero (i + k))
        (pow_nonneg hβ0.le _))
      (hasSum_const_div_pow_succ (M := (d 0 : ℝ)) hβ).summable).hasSum
  have hs_nonneg : ∀ i : ℕ, 0 ≤ s i := fun i ↦ by
    rw [hs_def i]; exact tsum_nonneg fun _ ↦ by positivity
  have hs_zero : s 0 = 1 := by simpa [hs_def 0] using hβ1
  have hs_lt_one : ∀ i : ℕ, 1 ≤ i → s i < 1 := fun i hi ↦ by
    rw [hs_def i]; exact shift_tsum_lt_one_of_satisfiesStrictParry hd hβ hβ1 hi
  have hs_rec : ∀ i : ℕ, β * s i = (d i : ℝ) + s (i + 1) := by
    intro i
    have hm := (hs_sum (i + 1)).mul_left (1 / β)
    have hfn : (fun k : ℕ ↦ (1 / β) * ((d (i + 1 + k) : ℝ) / β ^ (k + 1))) =
        fun k : ℕ ↦ (d (i + (k + 1)) : ℝ) / β ^ (k + 1 + 1) := by
      ext k; rw [show i + 1 + k = i + (k + 1) by omega, pow_succ']; ring
    rw [hfn] at hm
    have hz := HasSum.zero_add (f := fun k : ℕ ↦ (d (i + k) : ℝ) / β ^ (k + 1)) hm
    have hsi : s i = (d (i + 0) : ℝ) / β ^ (0 + 1) + 1 / β * s (i + 1) := (hs_sum i).unique hz
    simp only [Nat.add_zero, zero_add, pow_one] at hsi
    rw [hsi]; field_simp [hβ0.ne']
  have horb : ∀ k : ℕ, (Dynamics.betaMap β)^[k] 1 = s k := fun k ↦
    Nat.recOn k hs_zero.symm fun k ih ↦ by
      rw [Function.iterate_succ_apply', ih, Dynamics.betaMap_apply, Int.fract_eq_iff]
      refine ⟨hs_nonneg (k + 1), hs_lt_one (k + 1) (by omega), (d k : ℤ), ?_⟩
      push_cast; linarith [hs_rec k]
  refine ⟨β, hβ, ?_⟩
  ext k
  rw [renyiBetaOne_apply, horb k, hs_rec k,
    Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg _) (hs_nonneg (k + 1)))]
  exact ⟨by linarith [hs_nonneg (k + 1)], by linarith [hs_lt_one (k + 1) (by omega)]⟩

/-- Parry's characterization theorem: a sequence $d : \mathbb{N} \to \mathbb{N}$ equals $d_\beta(1)$
for some $\beta > 1$ if and only if $d$ satisfies the strict Parry condition. -/
theorem exists_renyiBetaOne_eq_iff {d : ℕ → ℕ} :
    (∃ β : ℝ, 1 < β ∧ renyiBetaOne β = d) ↔ SatisfiesStrictParry d :=
  ⟨fun ⟨_, hβ, hd⟩ ↦ hd ▸ satisfiesStrictParry_renyiBetaOne hβ,
    exists_renyiBetaOne_eq_of_satisfiesStrictParry⟩

/-- Uniqueness form of Parry's characterization theorem: every sequence satisfying the strict Parry
condition is $d_\beta(1)$ for a unique $\beta > 1$. -/
theorem existsUnique_renyiBetaOne_eq_of_satisfiesStrictParry {d : ℕ → ℕ}
    (hd : SatisfiesStrictParry d) : ∃! β : ℝ, 1 < β ∧ renyiBetaOne β = d := by
  obtain ⟨β, hβ, hβd⟩ := exists_renyiBetaOne_eq_of_satisfiesStrictParry hd
  exact ⟨β, ⟨hβ, hβd⟩, fun β' ⟨hβ', hβ'd⟩ ↦ eq_of_renyiBetaOne_eq hβ' hβ (hβ'd.trans hβd.symm)⟩

end ParryCharacterization

/-! ### 5. Charlier–Cisternino–Stipulanti classification of weak-Parry sequences -/

section WeakParryClassification

/-- Every non-purely-periodic sequence $d \ne 10^\omega$ with $d(0) \ge 1$ satisfying the weak Parry
condition satisfies the strict Parry condition. -/
theorem satisfiesStrictParry_of_satisfiesWeakParry_of_not_periodic {d : ℕ → ℕ}
    (hd0 : 1 ≤ d 0) (hw : SatisfiesWeakParry d) (hne : d ≠ oneZeroSeq)
    (hnp : ¬ ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ∀ k : ℕ, d (k + ℓ) = d k) : SatisfiesStrictParry d := by
  refine ⟨oneZeroSeq_lt_iff_one_le_and_ne.mpr ⟨hd0, hne⟩, fun i hi ↦ ?_⟩
  refine lt_of_le_of_ne (hw i hi) fun heq ↦ hnp ⟨i, hi, fun k ↦ ?_⟩
  simpa [Nat.add_comm] using congr_fun (toLex.injective heq) k

/-- Finite-support sequence $d_0 \cdots d_{\ell - 2} (d_{\ell - 1} + 1) 0^\omega$ obtained from the
length-$\ell$ prefix of $d$ by incrementing the $(\ell - 1)$-th entry and appending $0^\omega$. -/
def simpleParryLiftSeq (ℓ : ℕ) (d : ℕ → ℕ) (k : ℕ) : ℕ :=
  if k < ℓ - 1 then d k else if k = ℓ - 1 then d (ℓ - 1) + 1 else 0

/-- Function-level unfolding equation for `simpleParryLiftSeq`. -/
lemma simpleParryLiftSeq_def (ℓ : ℕ) (d : ℕ → ℕ) :
    simpleParryLiftSeq ℓ d =
      fun k ↦ if k < ℓ - 1 then d k else if k = ℓ - 1 then d (ℓ - 1) + 1 else 0 := rfl

/-- Pointwise unfolding equation for `simpleParryLiftSeq`. -/
lemma simpleParryLiftSeq_apply (ℓ : ℕ) (d : ℕ → ℕ) (k : ℕ) :
    simpleParryLiftSeq ℓ d k =
      if k < ℓ - 1 then d k else if k = ℓ - 1 then d (ℓ - 1) + 1 else 0 := rfl

private lemma simpleParryLiftSeq_of_lt {ℓ : ℕ} (d : ℕ → ℕ) {k : ℕ} (hk : k < ℓ - 1) :
    simpleParryLiftSeq ℓ d k = d k := by simp [simpleParryLiftSeq_apply, hk]

private lemma simpleParryLiftSeq_last {ℓ : ℕ} (d : ℕ → ℕ) :
    simpleParryLiftSeq ℓ d (ℓ - 1) = d (ℓ - 1) + 1 := by simp [simpleParryLiftSeq_apply]

private lemma simpleParryLiftSeq_of_ge {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (d : ℕ → ℕ) {k : ℕ} (hk : ℓ ≤ k) :
    simpleParryLiftSeq ℓ d k = 0 := by
  have h1 : ¬ (k < ℓ - 1) := by omega
  have h2 : k ≠ ℓ - 1 := by omega
  simp [simpleParryLiftSeq_apply, h1, h2]

/-- Charlier–Cisternino–Stipulanti periodic lift lemma: if $d : \mathbb{N} \to \mathbb{N}$ is
purely periodic with minimal positive period $\ell \ge 1$, satisfies $d(0) \ge 1$, and satisfies
the weak Parry condition, then `simpleParryLiftSeq ℓ d` satisfies the strict Parry condition. -/
theorem satisfiesStrictParry_simpleParryLiftSeq {d : ℕ → ℕ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hper : ∀ k : ℕ, d (k + ℓ) = d k)
    (hmin : ∀ q : ℕ, 1 ≤ q → q < ℓ → ¬ ∀ k : ℕ, d (k + q) = d k)
    (hd0 : 1 ≤ d 0) (hw : SatisfiesWeakParry d) :
    SatisfiesStrictParry (simpleParryLiftSeq ℓ d) := by
  have hper_mul : ∀ a b : ℕ, d (a + ℓ * b) = d a := fun a b ↦
    Nat.recOn b (by simp) fun b ih ↦ by rw [Nat.mul_succ, ← Nat.add_assoc, hper, ih]
  have ht0 : 1 ≤ simpleParryLiftSeq ℓ d 0 := by
    rcases eq_or_lt_of_le hℓ with rfl | hℓ2
    · have ht1 : simpleParryLiftSeq 1 d 0 = d 0 + 1 := by simp [simpleParryLiftSeq_apply]
      omega
    · rw [simpleParryLiftSeq_of_lt d (by omega)]; exact hd0
  have ht_oneZero : toLex oneZeroSeq < toLex (simpleParryLiftSeq ℓ d) := by
    refine oneZeroSeq_lt_iff_one_le_and_ne.mpr ⟨ht0, fun heq ↦ ?_⟩
    rcases eq_or_lt_of_le hℓ with rfl | hℓ2
    · have h0 := congr_fun heq 0
      have ht1 : simpleParryLiftSeq 1 d 0 = d 0 + 1 := by simp [simpleParryLiftSeq_apply]
      rw [ht1, oneZeroSeq_zero] at h0; omega
    · have hlast := congr_fun heq (ℓ - 1)
      rw [simpleParryLiftSeq_last d, oneZeroSeq_of_ne_zero (by omega)] at hlast; omega
  refine ⟨ht_oneZero, fun i hi ↦ ?_⟩
  by_cases hiℓ : ℓ ≤ i
  · refine toLex_lt_iff.mpr ⟨0, by simp, ?_⟩
    simp only [shiftSeq_apply, Nat.add_zero, simpleParryLiftSeq_of_ge hℓ d hiℓ]
    exact ht0
  · push Not at hiℓ
    let q : ℕ := ℓ - i
    have hq1 : 1 ≤ q := by omega
    have hne_shift : shiftSeq i d ≠ d := fun heq ↦
      hmin i hi hiℓ fun k ↦ by simpa [Nat.add_comm] using congr_fun heq k
    have hlt_d : toLex (shiftSeq i d) < toLex d :=
      lt_of_le_of_ne (hw i hi) fun h ↦ hne_shift (toLex.injective h)
    obtain ⟨m, hjm, hdm⟩ := toLex_lt_iff.mp hlt_d
    simp only [shiftSeq_apply] at hjm hdm
    have hm_lt_q : m < q := by
      by_contra hqm; push Not at hqm
      have hA : ∀ j < q, d (i + j) = d j := fun j hj ↦ hjm j (lt_of_lt_of_le hj hqm)
      have hB : ∀ r < i, d (q + r) = d r := by
        by_contra hnotB; push Not at hnotB
        classical
        let r₀ := Nat.find hnotB
        have hr₀ : r₀ < i ∧ d (q + r₀) ≠ d r₀ := Nat.find_spec hnotB
        have hr₀_min : ∀ r < r₀, d (q + r) = d r := fun r hr ↦ by
          by_contra hne; exact Nat.find_min hnotB hr ⟨hr.trans hr₀.1, hne⟩
        have hle1 : d (q + r₀) ≤ d r₀ := by
          simpa using Pi.apply_le_of_toLex (hw q hq1) (i := r₀) fun r hr ↦ hr₀_min r hr
        have hle2 : d r₀ ≤ d (q + r₀) := by
          have hle := Pi.apply_le_of_toLex (hw i hi) (i := q + r₀) fun s hs ↦ by
            by_cases hsq : s < q
            · exact hA s hsq
            · push Not at hsq
              have h1 : d (i + s) = d (s - q) := by
                rw [show i + s = (s - q) + ℓ by omega, hper]
              have h2 : d s = d (s - q) := by
                conv_lhs => rw [show s = q + (s - q) by omega]
                exact hr₀_min (s - q) (by omega)
              simp [h1, h2]
          simpa [show i + (q + r₀) = r₀ + ℓ by omega, hper r₀] using hle
        exact hr₀.2 (le_antisymm hle1 hle2)
      have hper_i_lt : ∀ k < ℓ, d (k + i) = d k := fun k hk ↦ by
        by_cases hkq : k < q
        · simpa [Nat.add_comm] using hA k hkq
        · push Not at hkq
          rw [show k + i = (k - q) + ℓ by omega, hper (k - q)]
          conv_rhs => rw [show k = q + (k - q) by omega]
          exact (hB (k - q) (by omega)).symm
      refine hmin i hi hiℓ fun k ↦ ?_
      have hk_split : k + i = (k % ℓ + i) + ℓ * (k / ℓ) := by linarith [Nat.mod_add_div k ℓ]
      rw [hk_split, hper_mul, hper_i_lt (k % ℓ) (Nat.mod_lt k (by omega)),
        ← apply_eq_mod_of_periodic hper k]
    have hm_lt_last : m < ℓ - 1 := by omega
    by_cases him_lt : i + m < ℓ - 1
    · refine toLex_lt_iff.mpr ⟨m, fun j hj ↦ ?_, ?_⟩
      · simp only [shiftSeq_apply]
        rw [simpleParryLiftSeq_of_lt d (by omega), simpleParryLiftSeq_of_lt d (by omega)]
        exact hjm j hj
      · simp only [shiftSeq_apply]
        rw [simpleParryLiftSeq_of_lt d him_lt, simpleParryLiftSeq_of_lt d hm_lt_last]
        exact hdm
    · have him_eq : i + m = ℓ - 1 := by omega
      have hne_t : shiftSeq i (simpleParryLiftSeq ℓ d) ≠ simpleParryLiftSeq ℓ d := by
        intro heq
        have hlast := congr_fun heq (ℓ - 1)
        simp only [shiftSeq_apply] at hlast
        rw [simpleParryLiftSeq_of_ge hℓ d (by omega), simpleParryLiftSeq_last d] at hlast
        omega
      have hnot_gt : ¬ (toLex (simpleParryLiftSeq ℓ d) <
          toLex (shiftSeq i (simpleParryLiftSeq ℓ d))) := by
        intro hgt
        obtain ⟨s, _, hts⟩ := toLex_lt_iff.mp hgt
        simp only [shiftSeq_apply] at hts
        rcases lt_trichotomy s m with hsm | rfl | hms
        · rw [simpleParryLiftSeq_of_lt d (by omega), simpleParryLiftSeq_of_lt d (by omega),
            hjm s hsm] at hts
          omega
        · rw [him_eq, simpleParryLiftSeq_last d, simpleParryLiftSeq_of_lt d hm_lt_last] at hts
          have hdm_eq : d (ℓ - 1) < d s := him_eq ▸ hdm
          omega
        · rw [simpleParryLiftSeq_of_ge hℓ d (k := i + s) (by omega)] at hts; omega
      exact lt_of_le_of_ne (not_lt.mp hnot_gt) fun h ↦ hne_t (toLex.injective h)

/-- If $d : \mathbb{N} \to \mathbb{N}$ is purely periodic with minimal positive period $\ell \ge 1$,
satisfies $d(0) \ge 1$, and satisfies the weak Parry condition, then there exists a unique simple
Parry number $\beta > 1$ such that $d_\beta(1) = \mathrm{simpleParryLiftSeq}\;\ell\;d$ and
$d_\beta^*(1) = d$. -/
theorem existsUnique_isSimpleParry_quasiGreedyBetaOne_eq {d : ℕ → ℕ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hper : ∀ k : ℕ, d (k + ℓ) = d k)
    (hmin : ∀ q : ℕ, 1 ≤ q → q < ℓ → ¬ ∀ k : ℕ, d (k + q) = d k)
    (hd0 : 1 ≤ d 0) (hw : SatisfiesWeakParry d) :
    ∃! β : ℝ, IsSimpleParry β ∧ renyiBetaOne β = simpleParryLiftSeq ℓ d ∧
      quasiGreedyBetaOne β = d := by
  have hstrict := satisfiesStrictParry_simpleParryLiftSeq hℓ hper hmin hd0 hw
  obtain ⟨β, ⟨hβ, hrenyi⟩, huniq⟩ := existsUnique_renyiBetaOne_eq_of_satisfiesStrictParry hstrict
  have htail : ∀ k : ℕ, ℓ ≤ k → renyiBetaOne β k = 0 := fun k hk ↦ by
    rw [hrenyi, simpleParryLiftSeq_of_ge hℓ d hk]
  have hsimple : IsSimpleParry β := ⟨hβ, ℓ, hℓ, htail⟩
  have hlast : renyiBetaOne β (ℓ - 1) ≠ 0 := by rw [hrenyi, simpleParryLiftSeq_last]; omega
  have hqg_eq : quasiGreedyBetaOne β = d := by
    ext k
    rw [(quasiGreedyBetaOne_of_isSimpleParry_length hβ hℓ hlast htail).2 k, hrenyi]
    have hmod_lt : k % ℓ < ℓ := Nat.mod_lt k (by omega)
    split_ifs with hm
    · rw [simpleParryLiftSeq_last, Nat.add_sub_cancel, ← hm, ← apply_eq_mod_of_periodic hper k]
    · rw [simpleParryLiftSeq_of_lt d (by omega), ← apply_eq_mod_of_periodic hper k]
  exact ⟨β, ⟨hsimple, hrenyi, hqg_eq⟩, fun β' ⟨hs', hr', _⟩ ↦ huniq β' ⟨hs'.1, hr'⟩⟩

/-- Complete classification of sequences $d : \mathbb{N} \to \mathbb{N}$ with $d(0) \ge 1$ that are
ultimately periodic and satisfy the weak Parry condition: either $d = 10^\omega$, or
$d = d_\beta(1)$ for a unique simple Parry number $\beta$, or $d = d_\beta(1) = d_\beta^*(1)$ for a
unique non-simple Parry number $\beta$, or $d = d_\beta^*(1)$ for a unique simple Parry number
$\beta$. -/
theorem weakParry_ultimatelyPeriodic_classification {d : ℕ → ℕ} (hd0 : 1 ≤ d 0)
    (hw : SatisfiesWeakParry d)
    (hult : ∃ n m : ℕ, 1 ≤ m ∧ ∀ k : ℕ, n ≤ k → d (k + m) = d k) :
    d = oneZeroSeq ∨
      (∃! β : ℝ, IsSimpleParry β ∧ renyiBetaOne β = d) ∨
      (∃! β : ℝ, IsParryNumber β ∧ ¬ IsSimpleParry β ∧
        renyiBetaOne β = d ∧ quasiGreedyBetaOne β = d) ∨
      (∃! β : ℝ, IsSimpleParry β ∧ quasiGreedyBetaOne β = d) := by
  by_cases hper_ex : ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ∀ k : ℕ, d (k + ℓ) = d k
  · classical
    let ℓ := Nat.find hper_ex
    have hℓ_spec : 1 ≤ ℓ ∧ ∀ k : ℕ, d (k + ℓ) = d k := Nat.find_spec hper_ex
    have hmin : ∀ q : ℕ, 1 ≤ q → q < ℓ → ¬ ∀ k : ℕ, d (k + q) = d k :=
      fun q hq1 hqℓ hp ↦ Nat.find_min hper_ex hqℓ ⟨hq1, hp⟩
    obtain ⟨β, ⟨hsimple, _, hqg⟩, _⟩ :=
      existsUnique_isSimpleParry_quasiGreedyBetaOne_eq hℓ_spec.1 hℓ_spec.2 hmin hd0 hw
    exact .inr (.inr (.inr ⟨β, ⟨hsimple, hqg⟩,
      fun β' ⟨hsimple', hqg'⟩ ↦ eq_of_quasiGreedyBetaOne_eq hsimple'.1 hsimple.1
        (hqg'.trans hqg.symm)⟩))
  · by_cases hne : d = oneZeroSeq
    · exact .inl hne
    · have hstrict := satisfiesStrictParry_of_satisfiesWeakParry_of_not_periodic hd0 hw hne hper_ex
      obtain ⟨β, ⟨hβ, hrenyi⟩, huniq⟩ :=
        existsUnique_renyiBetaOne_eq_of_satisfiesStrictParry hstrict
      by_cases hsimple : IsSimpleParry β
      · exact .inr (.inl ⟨β, ⟨hsimple, hrenyi⟩,
          fun β' ⟨hs', hr'⟩ ↦ huniq β' ⟨hs'.1, hr'⟩⟩)
      · obtain ⟨n, m, hm1, hper⟩ := hult
        have hparry : IsParryNumber β :=
          ⟨hβ, n, m, hm1, fun k hk ↦ by simpa [hrenyi] using hper k hk⟩
        have hqg : quasiGreedyBetaOne β = d :=
          (quasiGreedyBetaOne_eq_renyiBetaOne_of_not_isSimpleParry hβ hsimple).trans hrenyi
        exact .inr (.inr (.inl ⟨β, ⟨hparry, hsimple, hrenyi, hqg⟩,
          fun β' ⟨hp', _, hr', _⟩ ↦ huniq β' ⟨hp'.1, hr'⟩⟩))

end WeakParryClassification

end Papers.arxiv_2503_04487
