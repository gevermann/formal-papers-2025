module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hopkins, Augustine Munagi, "Scaled
   Arndt Compositions", arXiv:2509.20521 (v1, 2025-09-24), https://arxiv.org/abs/2509.20521v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Set.Function
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.Finset.Sigma
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring

/-!
# Generating Functions and Recurrences for Compositions with Restricted Parts

This module formalizes under standard Lean axioms the generating-function and linear-recurrence
theory for integer compositions with restricted parts used in Brian Hopkins and Augustine Munagi,
*Scaled Arndt Compositions* (`arXiv:2509.20521v1`).

Given an arbitrary allowed-part set `S : Set ℕ`, we study compositions `c : Composition n` whose
block sizes lie in `S`, prove the first-block decomposition recurrence for `1 ≤ n`, and establish
the formal power series identity `(1 - ∑_{a ∈ S, a ≥ 1} X^a) * ∑_{n ≥ 0} c_S(n) X^n = 1` over any
commutative ring `R`. Specializing `S` to a union of distinct residue classes `m_0, ..., m_{s-1}`
modulo `M` with `1 ≤ m_r < M`, we sum the geometric series of part indicators to obtain the
rational generating function `(1 - X^M) / (1 - X^M - ∑_{r=0}^{s-1} X^{m_r})`, deduce both the
linear recurrence for `M < n` and the initial-value recurrence for `1 ≤ n ≤ M`, establish the
bounds `1 ≤ c_S(n) ≤ 2^(n - 1)` when `1 ∈ S`, and verify the four modulus-`5` rational generating
functions and counting sequences worked out in the source paper.

## Main declarations

* `Papers.arxiv_2509_20521.HasPartsIn`: predicate that every block of `c : Composition n`
  belongs to `S : Set ℕ`.
* `Papers.arxiv_2509_20521.restrictedCompositions` and
  `Papers.arxiv_2509_20521.restrictedCompositionCount`: the `Finset (Composition n)` of
  compositions of `n` with parts in `S`, and its cardinality.
* `Papers.arxiv_2509_20521.restrictedCompositionHeadTailEquiv` and
  `Papers.arxiv_2509_20521.restrictedCompositionCount_pos_eq_sum`: head-tail decomposition and
  first-block recurrence `c_S(n) = ∑_{a ∈ [1, n], a ∈ S} c_S(n - a)` for `1 ≤ n`.
* `Papers.arxiv_2509_20521.partIndicatorSeries` and
  `Papers.arxiv_2509_20521.restrictedCompositionSeries`: formal power series
  `∑_{a ≥ 1, a ∈ S} X^a` and `∑_{n ≥ 0} c_S(n) X^n` in `PowerSeries R`.
* `Papers.arxiv_2509_20521.one_sub_partIndicatorSeries_mul_restrictedCompositionSeries` and
  `Papers.arxiv_2509_20521.restrictedCompositionSeries_eq_inv`: the Heubach–Mansour generating
  function identity `(1 - F_S(X)) * C_S(X) = 1` and inverse formula `C_S(X) = (1 - F_S(X))⁻¹ʳ`.
* `Papers.arxiv_2509_20521.periodicPartSet`: congruence-class part set
  `{p | ∃ r < s, p ≡ m r [MOD M]}`.
* `Papers.arxiv_2509_20521.one_sub_X_pow_mul_partIndicatorSeries_periodic` and
  `Papers.arxiv_2509_20521.periodic_denom_mul_restrictedCompositionSeries`: geometric-series and
  rational generating function identities for periodic congruence-class part sets.
* `Papers.arxiv_2509_20521.restrictedCompositionCount_periodic_recurrence` and
  `Papers.arxiv_2509_20521.restrictedCompositionCount_periodic_le`: linear recurrence for `M < n`
  and initial-value recurrence for `1 ≤ n ≤ M`.
* `Papers.arxiv_2509_20521.periodicCompositionRec` and
  `Papers.arxiv_2509_20521.restrictedCompositionCount_periodic_eq_rec`: computable recursion
  evaluating `restrictedCompositionCount (periodicPartSet M s m) n` for all `n`.

## Source correspondence

* Proof of `\label{rec}` (`HMx.tex`, lines 100–108): Heubach–Mansour generating function
  (`one_sub_partIndicatorSeries_mul_restrictedCompositionSeries`,
  `restrictedCompositionSeries_eq_inv`), geometric-series reduction
  (`one_sub_X_pow_mul_partIndicatorSeries_periodic`), rational generating function
  (`periodic_denom_mul_restrictedCompositionSeries`,
  `restrictedCompositionSeries_periodic_eq_mul_inv`), and recurrence
  (`restrictedCompositionCount_periodic_recurrence`).
* Remarks following `\label{rec}` (`HMx.tex`, line 110): initial values from the first `M` terms
  (`restrictedCompositionCount_periodic_le`, `restrictedCompositionCount_periodic_eq_rec`) and
  bounds `1 ≤ c_S(n) ≤ 2^(n - 1)` (`one_le_restrictedCompositionCount`,
  `restrictedCompositionCount_le_two_pow`, `restrictedCompositionCount_periodic_bounds`).
* Modulus-`5` examples (`HMx.tex`, lines 112–122): rational generating functions and initial
  values (`periodic_mod5_1_series`, `periodic_mod5_13_series`, `periodic_mod5_124_series`,
  `periodic_mod5_1234_series`, and `periodic_mod5_*_values`).

## Formalization Notes

* In `arXiv:2509.20521v1`, Corollary 2 (`\label{rec}`, `HMx.tex` line 97) displays the sum from
  `r = 1` to `s - 1` without a lower bound on `n`, whereas its proof (`HMx.tex` line 106) and all
  worked examples (`HMx.tex` lines 113–141) include the `r = 0` (`m_0 = 1`) summand and apply the
  recurrence for `n > s + t`. Here `restrictedCompositionCount_periodic_recurrence` sums over
  `Finset.range s` under `M < n`, and `periodic_mod5_13_omitted_zero_ne` witnesses the `r = 0`
  difference at `(M, s, m) = (5, 2, [1, 3])`, `n = 6`.
-/

public section

namespace Papers.arxiv_2509_20521

open scoped Finset

/-! ### 1. Compositions with Restricted Parts -/

/-- A composition `c` of `n` has parts restricted to `S` if every block size of `c` belongs to
`S`. -/
def HasPartsIn (S : Set ℕ) {n : ℕ} (c : Composition n) : Prop :=
  ∀ p ∈ c.blocks, p ∈ S

theorem hasPartsIn_def (S : Set ℕ) {n : ℕ} (c : Composition n) :
    HasPartsIn S c ↔ ∀ p ∈ c.blocks, p ∈ S := by rfl

@[simp]
theorem hasPartsIn_zero (S : Set ℕ) (c : Composition 0) : HasPartsIn S c := by
  intro p hp
  rw [c.blocks_eq_nil.mpr rfl] at hp
  cases hp

/-- Monotonicity of `HasPartsIn` in the allowed part set. -/
theorem HasPartsIn.mono {S T : Set ℕ} (hST : S ⊆ T) {n : ℕ} {c : Composition n}
    (hc : HasPartsIn S c) : HasPartsIn T c :=
  fun p hp ↦ hST (hc p hp)

/-- The all-ones composition has parts in `S` whenever `1 ∈ S`. -/
theorem hasPartsIn_ones {S : Set ℕ} {n : ℕ} (h1 : 1 ∈ S) :
    HasPartsIn S (Composition.ones n) := by
  intro p hp
  rw [Composition.ones_blocks, List.mem_replicate] at hp
  exact hp.2 ▸ h1

@[simp]
theorem hasPartsIn_single {S : Set ℕ} {n : ℕ} (hn : 0 < n) :
    HasPartsIn S (Composition.single n hn) ↔ n ∈ S := by simp [HasPartsIn]

@[simp]
theorem hasPartsIn_append {S : Set ℕ} {m n : ℕ} (c₁ : Composition m) (c₂ : Composition n) :
    HasPartsIn S (c₁.append c₂) ↔ HasPartsIn S c₁ ∧ HasPartsIn S c₂ := by
  simp only [HasPartsIn, Composition.append_blocks, List.mem_append]
  exact ⟨fun h ↦ ⟨fun p hp ↦ h p (Or.inl hp), fun p hp ↦ h p (Or.inr hp)⟩,
    fun ⟨h₁, h₂⟩ p hp ↦ hp.elim (h₁ p) (h₂ p)⟩

@[simp]
theorem hasPartsIn_cast {S : Set ℕ} {m n : ℕ} (c : Composition m) (hmn : m = n) :
    HasPartsIn S (c.cast hmn) ↔ HasPartsIn S c := by rfl

@[simp]
theorem hasPartsIn_reverse {S : Set ℕ} {n : ℕ} (c : Composition n) :
    HasPartsIn S c.reverse ↔ HasPartsIn S c := by simp [HasPartsIn]

/-- Since all blocks of a composition are positive, intersecting `S` with `{a | 1 ≤ a}` does not
change `HasPartsIn`. -/
theorem hasPartsIn_inter_Ici_one (S : Set ℕ) {n : ℕ} (c : Composition n) :
    HasPartsIn (S ∩ Set.Ici 1) c ↔ HasPartsIn S c :=
  ⟨fun h p hp ↦ (h p hp).1, fun h p hp ↦ ⟨h p hp, c.one_le_blocks hp⟩⟩

/-- The finite set of compositions of `n` whose parts all belong to `S`. -/
noncomputable def restrictedCompositions (S : Set ℕ) (n : ℕ) : Finset (Composition n) := by
  classical exact Finset.univ.filter (HasPartsIn S)

@[simp, grind =]
theorem mem_restrictedCompositions {S : Set ℕ} {n : ℕ} {c : Composition n} :
    c ∈ restrictedCompositions S n ↔ HasPartsIn S c := by
  classical simp [restrictedCompositions]

/-- Any decidable predicate equivalent to `HasPartsIn S` filters `Finset.univ` to
`restrictedCompositions S n`. -/
theorem restrictedCompositions_eq_filter {n : ℕ} (S : Set ℕ) (p : Composition n → Prop)
    [DecidablePred p] (hp : ∀ c, p c ↔ HasPartsIn S c) :
    Finset.univ.filter p = restrictedCompositions S n := by
  ext c; simp [hp]

@[simp]
theorem restrictedCompositions_zero (S : Set ℕ) :
    restrictedCompositions S 0 = Finset.univ := by
  ext c; simp

/-- Monotonicity of `restrictedCompositions` with respect to set inclusion. -/
theorem restrictedCompositions_mono {S T : Set ℕ} (hST : S ⊆ T) (n : ℕ) :
    restrictedCompositions S n ⊆ restrictedCompositions T n :=
  fun _ hc ↦ mem_restrictedCompositions.mpr ((mem_restrictedCompositions.mp hc).mono hST)

/-- The number of compositions of `n` whose parts all belong to `S`. -/
noncomputable def restrictedCompositionCount (S : Set ℕ) (n : ℕ) : ℕ :=
  #(restrictedCompositions S n)

theorem restrictedCompositionCount_def (S : Set ℕ) (n : ℕ) :
    restrictedCompositionCount S n = #(restrictedCompositions S n) := by rfl

@[simp]
theorem restrictedCompositionCount_zero (S : Set ℕ) :
    restrictedCompositionCount S 0 = 1 := by
  rw [restrictedCompositionCount, restrictedCompositions_zero, Finset.card_univ, composition_card]
  rfl

/-- For every allowed-part set `S` and `n : ℕ`, the number of restricted compositions of `n` is at
most `2 ^ (n - 1)`. -/
theorem restrictedCompositionCount_le_two_pow (S : Set ℕ) (n : ℕ) :
    restrictedCompositionCount S n ≤ 2 ^ (n - 1) := by
  calc
    #(restrictedCompositions S n) ≤ #(Finset.univ : Finset (Composition n)) :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = 2 ^ (n - 1) := by rw [Finset.card_univ, composition_card]

/-- Whenever `1 ∈ S`, the all-ones composition witnesses at least one restricted composition of
every `n : ℕ`. -/
theorem one_le_restrictedCompositionCount {S : Set ℕ} (h1 : 1 ∈ S) (n : ℕ) :
    1 ≤ restrictedCompositionCount S n :=
  Finset.card_pos.mpr ⟨Composition.ones n, mem_restrictedCompositions.mpr (hasPartsIn_ones h1)⟩

/-- Monotonicity of `restrictedCompositionCount` in `S`. -/
theorem restrictedCompositionCount_mono {S T : Set ℕ} (hST : S ⊆ T) (n : ℕ) :
    restrictedCompositionCount S n ≤ restrictedCompositionCount T n :=
  Finset.card_le_card (restrictedCompositions_mono hST n)

@[simp]
theorem restrictedCompositionCount_empty_of_pos {n : ℕ} (hn : 1 ≤ n) :
    restrictedCompositionCount ∅ n = 0 := by
  rw [restrictedCompositionCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro c hc
  rw [mem_restrictedCompositions] at hc
  have hne : c.blocks ≠ [] := c.blocks_eq_nil.not.mpr (by omega)
  exact hc (c.blocks.head hne) (List.head_mem hne)

@[simp]
theorem restrictedCompositionCount_univ (n : ℕ) :
    restrictedCompositionCount Set.univ n = 2 ^ (n - 1) := by
  have huniv : restrictedCompositions Set.univ n = Finset.univ := by ext c; simp [HasPartsIn]
  rw [restrictedCompositionCount, huniv, Finset.card_univ, composition_card]

private def tailComposition {n : ℕ} (hn : 1 ≤ n) (c : Composition n) :
    Composition (n - c.blocks.head (c.blocks_eq_nil.not.mpr (by omega))) where
  blocks := c.blocks.tail
  blocks_pos hi := c.blocks_pos (List.mem_of_mem_tail hi)
  blocks_sum := by
    have hne : c.blocks ≠ [] := c.blocks_eq_nil.not.mpr (by omega)
    have hsum : (c.blocks.head hne :: c.blocks.tail).sum = n := by
      rw [List.cons_head_tail hne, c.blocks_sum]
    rw [List.sum_cons] at hsum; omega

private def consComposition {n a : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ n) (t : Composition (n - a)) :
    Composition n where
  blocks := a :: t.blocks
  blocks_pos {i} hi := by
    rcases List.mem_cons.mp hi with rfl | hi'
    · omega
    · exact t.blocks_pos hi'
  blocks_sum := by rw [List.sum_cons, t.blocks_sum]; omega

/-- Bijection splitting a composition of `n ≥ 1` with parts in `S` into its initial block size
`a` (`1 ≤ a ≤ n`, `a ∈ S`) and the remaining tail composition of `n - a` with parts in `S`. -/
def restrictedCompositionHeadTailEquiv (S : Set ℕ) {n : ℕ} (hn : 1 ≤ n) :
    {c : Composition n // HasPartsIn S c} ≃
      Σ a : {a : ℕ // (1 ≤ a ∧ a ≤ n) ∧ a ∈ S},
        {t : Composition (n - a.1) // HasPartsIn S t} where
  toFun := fun ⟨c, hc⟩ ↦
    let hne : c.blocks ≠ [] := c.blocks_eq_nil.not.mpr (by omega)
    let hmem : c.blocks.head hne ∈ c.blocks := List.head_mem hne
    ⟨⟨c.blocks.head hne, ⟨c.one_le_blocks hmem, c.blocks_le hmem⟩, hc _ hmem⟩,
      ⟨tailComposition hn c, fun p hp ↦ hc p (List.mem_of_mem_tail hp)⟩⟩
  invFun := fun ⟨⟨a, ⟨ha1, ha2⟩, haS⟩, ⟨t, ht⟩⟩ ↦
    ⟨consComposition ha1 ha2 t, fun p hp ↦ by
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact haS
      · exact ht p hp'⟩
  left_inv := fun ⟨c, _⟩ ↦
    Subtype.ext (Composition.ext (List.cons_head_tail (c.blocks_eq_nil.not.mpr (by omega))))
  right_inv := fun ⟨⟨_, ⟨_, _⟩, _⟩, ⟨_, _⟩⟩ ↦ rfl

@[simp]
theorem restrictedCompositionHeadTailEquiv_fst_coe (S : Set ℕ) {n : ℕ} (hn : 1 ≤ n)
    (c : {c : Composition n // HasPartsIn S c}) :
    ((restrictedCompositionHeadTailEquiv S hn c).1 : ℕ) =
      c.1.blocks[0]'(c.1.length_pos_of_pos hn) := by
  simp [restrictedCompositionHeadTailEquiv, List.head_eq_getElem_zero]

@[simp]
theorem restrictedCompositionHeadTailEquiv_snd_blocks (S : Set ℕ) {n : ℕ} (hn : 1 ≤ n)
    (c : {c : Composition n // HasPartsIn S c}) :
    (restrictedCompositionHeadTailEquiv S hn c).2.1.blocks = c.1.blocks.tail := by rfl

/-- First-block recurrence for compositions with restricted parts: for `1 ≤ n`, splitting off the
first block expresses `restrictedCompositionCount S n` as the sum over allowed initial parts
`a ∈ [1, n] ∩ S` of `restrictedCompositionCount S (n - a)`. -/
theorem restrictedCompositionCount_pos_eq_sum (S : Set ℕ) {n : ℕ} (hn : 1 ≤ n)
    [DecidablePred (· ∈ S)] :
    restrictedCompositionCount S n =
      ∑ a ∈ (Finset.Icc 1 n).filter (· ∈ S), restrictedCompositionCount S (n - a) := by
  let I : Finset ℕ := (Finset.Icc 1 n).filter (· ∈ S)
  simp_rw [restrictedCompositionCount]
  rw [← Finset.card_sigma I (fun a ↦ restrictedCompositions S (n - a))]
  refine Finset.card_bij
    (fun c _ ↦
      let hne : c.blocks ≠ [] := c.blocks_eq_nil.not.mpr (by omega)
      (⟨c.blocks.head hne, tailComposition hn c⟩ : (a : ℕ) × Composition (n - a)))
    (fun c hc ↦ ?_) (fun c₁ _ c₂ _ h ↦ ?_) (fun ⟨a, t⟩ hp ↦ ?_)
  · rw [mem_restrictedCompositions] at hc
    have hne : c.blocks ≠ [] := c.blocks_eq_nil.not.mpr (by omega)
    have hmem : c.blocks.head hne ∈ c.blocks := List.head_mem hne
    rw [Finset.mem_sigma, mem_restrictedCompositions]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨c.one_le_blocks hmem, c.blocks_le hmem⟩,
      hc _ hmem⟩, fun p hp ↦ hc p (List.mem_of_mem_tail hp)⟩
  · have hblocks := congrArg (fun p : (a : ℕ) × Composition (n - a) ↦ p.1 :: p.2.blocks) h
    dsimp only [tailComposition] at hblocks
    rw [List.cons_head_tail (c₁.blocks_eq_nil.not.mpr (by omega)),
      List.cons_head_tail (c₂.blocks_eq_nil.not.mpr (by omega))] at hblocks
    exact Composition.ext hblocks
  · rw [Finset.mem_sigma, mem_restrictedCompositions] at hp
    rcases hp with ⟨haI, ht⟩
    rw [Finset.mem_filter, Finset.mem_Icc] at haI
    rcases haI with ⟨⟨ha1, ha2⟩, haS⟩
    refine ⟨consComposition ha1 ha2 t, mem_restrictedCompositions.mpr fun p hp ↦ ?_, rfl⟩
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact haS
    · exact ht p hp'

/-- Classical form of the first-block recurrence over `Finset.Icc 1 n` without a decidability
assumption on `S`. -/
theorem restrictedCompositionCount_pos_eq_sum_ite (S : Set ℕ) {n : ℕ} (hn : 1 ≤ n) :
    restrictedCompositionCount S n =
      ∑ a ∈ Finset.Icc 1 n,
        by classical exact if a ∈ S then restrictedCompositionCount S (n - a) else 0 := by
  classical
  rw [restrictedCompositionCount_pos_eq_sum S hn, Finset.sum_filter]

/-! ### 2. Formal Power Series Generating Function -/

/-- Formal power series `∑_{a ≥ 1, a ∈ S} X^a` over `R` indicating the positive allowed part sizes
in `S`. -/
noncomputable def partIndicatorSeries (R : Type*) [Semiring R] (S : Set ℕ) : PowerSeries R :=
  PowerSeries.mk fun a ↦ by classical exact if 1 ≤ a ∧ a ∈ S then 1 else 0

/-- Coefficient formula for `partIndicatorSeries R S` when membership in `S` is decidable. -/
theorem coeff_partIndicatorSeries (R : Type*) [Semiring R] (S : Set ℕ) [DecidablePred (· ∈ S)]
    (a : ℕ) :
    PowerSeries.coeff a (partIndicatorSeries R S) = if 1 ≤ a ∧ a ∈ S then 1 else 0 := by
  simp only [partIndicatorSeries, PowerSeries.coeff_mk]
  split_ifs <;> rfl

@[simp]
theorem constantCoeff_partIndicatorSeries (R : Type*) [Semiring R] (S : Set ℕ) :
    PowerSeries.constantCoeff (partIndicatorSeries R S) = 0 := by simp [partIndicatorSeries]

theorem coeff_partIndicatorSeries_of_mem (R : Type*) [Semiring R] {S : Set ℕ} {a : ℕ}
    (ha : 1 ≤ a) (haS : a ∈ S) :
    PowerSeries.coeff a (partIndicatorSeries R S) = 1 := by
  classical rw [coeff_partIndicatorSeries, ite_eq_left ⟨ha, haS⟩]

theorem coeff_partIndicatorSeries_of_notMem (R : Type*) [Semiring R] {S : Set ℕ} {a : ℕ}
    (haS : a ∉ S) :
    PowerSeries.coeff a (partIndicatorSeries R S) = 0 := by
  classical
  rw [coeff_partIndicatorSeries]
  split_ifs with h
  · exact absurd h.2 haS
  · rfl

@[simp]
theorem partIndicatorSeries_empty (R : Type*) [Semiring R] :
    partIndicatorSeries R ∅ = 0 := by ext a; simp [partIndicatorSeries]

/-- When `A : Finset ℕ` is a finite set of parts, `partIndicatorSeries R A` coincides with the
finite polynomial sum `∑ a ∈ A.filter (1 ≤ ·), X ^ a`. -/
theorem partIndicatorSeries_finset (R : Type*) [Semiring R] (A : Finset ℕ) :
    partIndicatorSeries R (A : Set ℕ) =
      ∑ a ∈ A.filter (1 ≤ ·), (PowerSeries.X : PowerSeries R) ^ a := by
  classical
  ext n
  rw [coeff_partIndicatorSeries, map_sum]
  simp only [PowerSeries.coeff_X_pow, Finset.mem_coe]
  by_cases h : 1 ≤ n ∧ n ∈ A
  · rw [ite_eq_left h, Finset.sum_eq_single n]
    · simp
    · exact fun _ _ hbn ↦ ite_eq_right hbn.symm
    · exact fun hnA ↦ absurd (Finset.mem_filter.mpr ⟨h.2, h.1⟩) hnA
  · rw [ite_eq_right h]
    refine (Finset.sum_eq_zero fun b hb ↦ ?_).symm
    rw [Finset.mem_filter] at hb
    exact ite_eq_right fun hnb : n = b ↦ h (hnb ▸ ⟨hb.2, hb.1⟩)

/-- Formal power series `∑_{n ≥ 0} restrictedCompositionCount S n * X^n` over `R` enumerating
compositions with parts in `S`. -/
noncomputable def restrictedCompositionSeries (R : Type*) [Semiring R] (S : Set ℕ) :
    PowerSeries R :=
  PowerSeries.mk fun n ↦ (restrictedCompositionCount S n : R)

@[simp]
theorem coeff_restrictedCompositionSeries (R : Type*) [Semiring R] (S : Set ℕ) (n : ℕ) :
    PowerSeries.coeff n (restrictedCompositionSeries R S) =
      (restrictedCompositionCount S n : R) := by exact PowerSeries.coeff_mk n _

@[simp]
theorem constantCoeff_restrictedCompositionSeries (R : Type*) [Semiring R] (S : Set ℕ) :
    PowerSeries.constantCoeff (restrictedCompositionSeries R S) = 1 := by
  simp [restrictedCompositionSeries]

/-- Semiring generating-function relation `1 + F_S(X) * C_S(X) = C_S(X)` reflecting the
decomposition of a composition into either the empty composition of `0` or an initial part in `S`
followed by a restricted composition. -/
theorem one_add_partIndicatorSeries_mul_restrictedCompositionSeries (R : Type*) [Semiring R]
    (S : Set ℕ) :
    1 + partIndicatorSeries R S * restrictedCompositionSeries R S =
      restrictedCompositionSeries R S := by
  classical
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [map_add, PowerSeries.coeff_one, ite_eq_right (by omega), zero_add, PowerSeries.coeff_mul,
      Finset.Nat.antidiagonal_eq_image,
      Finset.sum_image (fun i _ j _ h ↦ congrArg Prod.fst h)]
    simp only [coeff_partIndicatorSeries, coeff_restrictedCompositionSeries]
    have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp)]
    have hzero : (if 1 ≤ 0 ∧ 0 ∈ S then (1 : R) else 0) * ↑(restrictedCompositionCount S (n - 0)) =
        0 := by simp
    rw [hzero, zero_add, restrictedCompositionCount_pos_eq_sum S hn, Nat.cast_sum,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    by_cases haS : a ∈ S <;> simp [ha1, haS]

/-- Generating-function identity `(1 - F_S(X)) * C_S(X) = 1` for compositions with parts restricted
to `S` over any commutative ring `R`. -/
theorem one_sub_partIndicatorSeries_mul_restrictedCompositionSeries (R : Type*) [CommRing R]
    (S : Set ℕ) :
    (1 - partIndicatorSeries R S) * restrictedCompositionSeries R S = 1 := by
  calc
    (1 - partIndicatorSeries R S) * restrictedCompositionSeries R S
      = restrictedCompositionSeries R S -
          partIndicatorSeries R S * restrictedCompositionSeries R S := by rw [sub_mul, one_mul]
    _ = (1 + partIndicatorSeries R S * restrictedCompositionSeries R S) -
          partIndicatorSeries R S * restrictedCompositionSeries R S := by
        rw [one_add_partIndicatorSeries_mul_restrictedCompositionSeries]
    _ = 1 := add_sub_cancel_right _ _

/-- Commuted generating-function identity `C_S(X) * (1 - F_S(X)) = 1` over any commutative ring
`R`. -/
theorem restrictedCompositionSeries_mul_one_sub_partIndicatorSeries (R : Type*) [CommRing R]
    (S : Set ℕ) :
    restrictedCompositionSeries R S * (1 - partIndicatorSeries R S) = 1 := by
  rw [mul_comm]
  exact one_sub_partIndicatorSeries_mul_restrictedCompositionSeries R S

/-- The formal power series `1 - partIndicatorSeries R S` is a unit in `PowerSeries R`. -/
theorem isUnit_one_sub_partIndicatorSeries (R : Type*) [CommRing R] (S : Set ℕ) :
    IsUnit (1 - partIndicatorSeries R S) :=
  ⟨⟨1 - partIndicatorSeries R S, restrictedCompositionSeries R S,
    one_sub_partIndicatorSeries_mul_restrictedCompositionSeries R S,
    restrictedCompositionSeries_mul_one_sub_partIndicatorSeries R S⟩, rfl⟩

/-- Inverse formulation `C_S(X) = (1 - F_S(X))⁻¹ʳ` of the generating function for compositions with
parts restricted to `S`. -/
theorem restrictedCompositionSeries_eq_inv (R : Type*) [CommRing R] (S : Set ℕ) :
    restrictedCompositionSeries R S = Ring.inverse (1 - partIndicatorSeries R S) := by
  let u : (PowerSeries R)ˣ :=
    ⟨1 - partIndicatorSeries R S, restrictedCompositionSeries R S,
      one_sub_partIndicatorSeries_mul_restrictedCompositionSeries R S,
      restrictedCompositionSeries_mul_one_sub_partIndicatorSeries R S⟩
  change (u⁻¹ : (PowerSeries R)ˣ) = Ring.inverse (u : PowerSeries R)
  exact (Ring.inverse_unit u).symm

/-! ### 3. Periodic Congruence-Class Part Sets, Rational Generating Functions & Recurrences -/

/-- The set of natural numbers congruent modulo `M` to `m r` for some index `0 ≤ r < s`. -/
def periodicPartSet (M s : ℕ) (m : ℕ → ℕ) : Set ℕ :=
  {p | ∃ r < s, p ≡ m r [MOD M]}

@[simp, grind =]
theorem mem_periodicPartSet {M s p : ℕ} {m : ℕ → ℕ} :
    p ∈ periodicPartSet M s m ↔ ∃ r < s, p ≡ m r [MOD M] := by rfl

@[simp]
theorem periodicPartSet_zero (M : ℕ) (m : ℕ → ℕ) :
    periodicPartSet M 0 m = ∅ := by ext p; simp

/-- Periodicity of `periodicPartSet M s m` under adding `M`. -/
theorem add_mem_periodicPartSet_iff (M s : ℕ) (m : ℕ → ℕ) (p : ℕ) :
    p + M ∈ periodicPartSet M s m ↔ p ∈ periodicPartSet M s m := by
  simp only [mem_periodicPartSet, Nat.ModEq, Nat.add_mod_right]

/-- Periodicity of `periodicPartSet M s m` under subtracting `M` when `M ≤ p`. -/
theorem sub_mem_periodicPartSet_iff {M s p : ℕ} {m : ℕ → ℕ} (hp : M ≤ p) :
    p - M ∈ periodicPartSet M s m ↔ p ∈ periodicPartSet M s m := by
  conv_rhs => rw [← Nat.sub_add_cancel hp]
  exact (add_mem_periodicPartSet_iff M s m (p - M)).symm

/-- When `1 ≤ m r < M` for all `r < s`, `0` does not belong to `periodicPartSet M s m`. -/
theorem zero_notMem_periodicPartSet {M s : ℕ} {m : ℕ → ℕ}
    (hm_pos : ∀ r < s, 1 ≤ m r) (hm_lt : ∀ r < s, m r < M) :
    0 ∉ periodicPartSet M s m := by
  rintro ⟨r, hr, hmod⟩
  rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (hm_lt r hr)] at hmod
  have := hm_pos r hr
  omega

/-- When `1 ≤ m r < M` for all `r < s`, `M` does not belong to `periodicPartSet M s m`. -/
theorem self_notMem_periodicPartSet {M s : ℕ} {m : ℕ → ℕ}
    (hm_pos : ∀ r < s, 1 ≤ m r) (hm_lt : ∀ r < s, m r < M) :
    M ∉ periodicPartSet M s m := by
  intro hM
  have h0 : 0 + M ∈ periodicPartSet M s m := by simpa only [Nat.zero_add] using hM
  exact zero_notMem_periodicPartSet hm_pos hm_lt ((add_mem_periodicPartSet_iff M s m 0).mp h0)

/-- Below the modulus `M`, membership in `periodicPartSet M s m` reduces to exact equality with
one of the representatives `m r` (`r < s`). -/
theorem mem_periodicPartSet_iff_of_lt {M s p : ℕ} {m : ℕ → ℕ}
    (hm_lt : ∀ r < s, m r < M) (hp : p < M) :
    p ∈ periodicPartSet M s m ↔ ∃ r < s, p = m r := by
  simp only [mem_periodicPartSet, Nat.ModEq]
  refine exists_congr fun r ↦ and_congr_right fun hr ↦ ?_
  rw [Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt (hm_lt r hr)]

/-- Whenever `0 < s` and `m 0 = 1`, `1` is an allowed part in `periodicPartSet M s m`. -/
theorem one_mem_periodicPartSet {M s : ℕ} {m : ℕ → ℕ} (hs : 0 < s) (hm0 : m 0 = 1) :
    1 ∈ periodicPartSet M s m :=
  ⟨0, hs, by rw [hm0]⟩

/-- Whenever `0 < s` and `m 0 = 1`, the count of restricted compositions with parts in
`periodicPartSet M s m` satisfies `1 ≤ c(n) ≤ 2 ^ (n - 1)` for every `n : ℕ`. -/
theorem restrictedCompositionCount_periodic_bounds {M s : ℕ} {m : ℕ → ℕ}
    (hs : 0 < s) (hm0 : m 0 = 1) (n : ℕ) :
    1 ≤ restrictedCompositionCount (periodicPartSet M s m) n ∧
      restrictedCompositionCount (periodicPartSet M s m) n ≤ 2 ^ (n - 1) :=
  ⟨one_le_restrictedCompositionCount (one_mem_periodicPartSet hs hm0) n,
    restrictedCompositionCount_le_two_pow _ n⟩

/-- Geometric-series identity `(1 - X^M) * F_A(X) = ∑_{r=0}^{s-1} X^{m_r}` for the indicator power
series of `A = periodicPartSet M s m`, assuming `1 ≤ m_r < M` and injectivity of `m` on `[0, s)`. -/
theorem one_sub_X_pow_mul_partIndicatorSeries_periodic (R : Type*) [CommRing R] {M s : ℕ}
    {m : ℕ → ℕ} (hm_pos : ∀ r < s, 1 ≤ m r) (hm_lt : ∀ r < s, m r < M)
    (hm_inj : Set.InjOn m (Set.Iio s)) :
    (1 - PowerSeries.X ^ M) * partIndicatorSeries R (periodicPartSet M s m) =
      ∑ r ∈ Finset.range s, PowerSeries.X ^ m r := by
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  have hM1 : 1 ≤ M := by have := hm_pos 0 hs; have := hm_lt 0 hs; omega
  set A := periodicPartSet M s m
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', map_sum]
  simp only [PowerSeries.coeff_X_pow]
  have hrhs : (∑ x ∈ Finset.range s, if n = m x then (1 : R) else 0) =
      if ∃ r < s, n = m r then 1 else 0 := by
    by_cases hex : ∃ r < s, n = m r
    · rcases hex with ⟨r₀, hr₀, rfl⟩
      rw [ite_eq_left ⟨r₀, hr₀, rfl⟩, Finset.sum_eq_single r₀]
      · simp
      · exact fun r hr hne ↦
          ite_eq_right fun heq ↦ hne (hm_inj (Finset.mem_range.mp hr) hr₀ heq.symm)
      · exact fun hr₀' ↦ absurd (Finset.mem_range.mpr hr₀) hr₀'
    · rw [ite_eq_right hex]
      exact Finset.sum_eq_zero fun r hr ↦
        ite_eq_right fun heq ↦ hex ⟨r, Finset.mem_range.mp hr, heq⟩
  rw [hrhs]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hno : ¬ ∃ r < s, 0 = m r := by rintro ⟨r, hr, _⟩; have := hm_pos r hr; omega
    rw [ite_eq_right (by omega), sub_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_partIndicatorSeries, ite_eq_right hno]
  · rcases lt_trichotomy n M with hnM | rfl | hMn
    · rw [ite_eq_right (by omega), sub_zero, coeff_partIndicatorSeries]
      have hn1 : 1 ≤ n := hn
      by_cases hmem : n ∈ A
      · simp [hn1, hmem, (mem_periodicPartSet_iff_of_lt hm_lt hnM).mp hmem]
      · simp [hmem, mt (mem_periodicPartSet_iff_of_lt hm_lt hnM).mpr hmem]
    · have hno : ¬ ∃ r < s, n = m r := by rintro ⟨r, hr, _⟩; have := hm_lt r hr; omega
      rw [ite_eq_left (le_refl n), Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        constantCoeff_partIndicatorSeries, sub_zero,
        coeff_partIndicatorSeries_of_notMem R (self_notMem_periodicPartSet hm_pos hm_lt),
        ite_eq_right hno]
    · have hle : M ≤ n := by omega
      have hno : ¬ ∃ r < s, n = m r := by rintro ⟨r, hr, _⟩; have := hm_lt r hr; omega
      have hn1 : 1 ≤ n := by omega
      have hnm1 : 1 ≤ n - M := by omega
      rw [ite_eq_left hle, ite_eq_right hno, coeff_partIndicatorSeries, coeff_partIndicatorSeries]
      have hiff : n - M ∈ A ↔ n ∈ A := sub_mem_periodicPartSet_iff hle
      by_cases hnA : n ∈ A
      · simp [hn1, hnm1, hnA, hiff.mpr hnA]
      · simp [hnA, mt hiff.mp hnA]

/-- Rational generating-function identity
`(1 - X^M - ∑_{r=0}^{s-1} X^{m_r}) * C_A(X) = 1 - X^M` for compositions with parts in
`A = periodicPartSet M s m`. -/
theorem periodic_denom_mul_restrictedCompositionSeries (R : Type*) [CommRing R] {M s : ℕ}
    {m : ℕ → ℕ} (hm_pos : ∀ r < s, 1 ≤ m r) (hm_lt : ∀ r < s, m r < M)
    (hm_inj : Set.InjOn m (Set.Iio s)) :
    (1 - PowerSeries.X ^ M - ∑ r ∈ Finset.range s, PowerSeries.X ^ m r) *
        restrictedCompositionSeries R (periodicPartSet M s m) =
      1 - PowerSeries.X ^ M := by
  rw [← one_sub_X_pow_mul_partIndicatorSeries_periodic R hm_pos hm_lt hm_inj]
  calc
    (1 - PowerSeries.X ^ M -
        (1 - PowerSeries.X ^ M) * partIndicatorSeries R (periodicPartSet M s m)) *
        restrictedCompositionSeries R (periodicPartSet M s m)
      = (1 - PowerSeries.X ^ M) *
          ((1 - partIndicatorSeries R (periodicPartSet M s m)) *
            restrictedCompositionSeries R (periodicPartSet M s m)) := by ring
    _ = 1 - PowerSeries.X ^ M := by
        rw [one_sub_partIndicatorSeries_mul_restrictedCompositionSeries, mul_one]

/-- When `0 < M` and `1 ≤ m r` for all `r < s`, the denominator power series
`1 - X^M - ∑_{r=0}^{s-1} X^{m_r}` has constant coefficient `1` and is therefore a unit in
`PowerSeries R`. -/
theorem isUnit_periodic_denom (R : Type*) [CommRing R] {M s : ℕ} {m : ℕ → ℕ}
    (hM : 0 < M) (hm_pos : ∀ r < s, 1 ≤ m r) :
    IsUnit (1 - PowerSeries.X ^ M - ∑ r ∈ Finset.range s, PowerSeries.X ^ m r : PowerSeries R) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have hXM : PowerSeries.constantCoeff (PowerSeries.X ^ M : PowerSeries R) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_X_pow]
    exact ite_eq_right (by omega)
  have hsum : PowerSeries.constantCoeff
      (∑ r ∈ Finset.range s, PowerSeries.X ^ m r : PowerSeries R) = 0 := by
    rw [map_sum]; refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_X_pow]
    have := hm_pos r (Finset.mem_range.mp hr); exact ite_eq_right (by omega)
  rw [map_sub, map_sub, PowerSeries.constantCoeff_one, hXM, hsum, sub_zero, sub_zero]
  exact isUnit_one

/-- Rational inverse formula
`C_A(X) = (1 - X^M) * (1 - X^M - ∑_{r=0}^{s-1} X^{m_r})⁻¹ʳ` for `0 < M`. -/
theorem restrictedCompositionSeries_periodic_eq_mul_inv (R : Type*) [CommRing R] {M s : ℕ}
    {m : ℕ → ℕ} (hM : 0 < M) (hm_pos : ∀ r < s, 1 ≤ m r) (hm_lt : ∀ r < s, m r < M)
    (hm_inj : Set.InjOn m (Set.Iio s)) :
    restrictedCompositionSeries R (periodicPartSet M s m) =
      (1 - PowerSeries.X ^ M) *
        Ring.inverse (1 - PowerSeries.X ^ M - ∑ r ∈ Finset.range s, PowerSeries.X ^ m r) := by
  rw [Ring.eq_mul_inverse_iff_mul_eq _ _ _ (isUnit_periodic_denom R hM hm_pos), mul_comm]
  exact periodic_denom_mul_restrictedCompositionSeries R hm_pos hm_lt hm_inj

private lemma coeff_restrictedCompositionSeries_periodic_int {M s n : ℕ} {m : ℕ → ℕ}
    (hm_pos : ∀ r < s, 1 ≤ m r) (hm_lt : ∀ r < s, m r < M)
    (hm_inj : Set.InjOn m (Set.Iio s)) (hn1 : 1 ≤ n) :
    (restrictedCompositionCount (periodicPartSet M s m) n : ℤ) =
      -(if n = M then 1 else 0) +
        (∑ r ∈ Finset.range s,
          if m r ≤ n then (restrictedCompositionCount (periodicPartSet M s m) (n - m r) : ℤ)
          else 0) +
        (if M ≤ n then
          (restrictedCompositionCount (periodicPartSet M s m) (n - M) : ℤ)
        else 0) := by
  let A := periodicPartSet M s m
  have hid := periodic_denom_mul_restrictedCompositionSeries ℤ hm_pos hm_lt hm_inj
  have hG : restrictedCompositionSeries ℤ A = (1 - PowerSeries.X ^ M) +
      (∑ r ∈ Finset.range s, PowerSeries.X ^ m r * restrictedCompositionSeries ℤ A) +
      PowerSeries.X ^ M * restrictedCompositionSeries ℤ A := by
    rw [← Finset.sum_mul]; linear_combination hid
  have hc := congrArg (PowerSeries.coeff n) hG
  rw [coeff_restrictedCompositionSeries, map_add, map_add, map_sub, PowerSeries.coeff_one,
    ite_eq_right (by omega), zero_sub, PowerSeries.coeff_X_pow, map_sum] at hc
  simp only [PowerSeries.coeff_X_pow_mul', coeff_restrictedCompositionSeries] at hc
  exact hc

/-- Linear recurrence for periodic congruence-class restricted compositions when `M < n`:
`c(n) = (∑_{r=0}^{s-1} c(n - m_r)) + c(n - M)`. -/
theorem restrictedCompositionCount_periodic_recurrence {M s n : ℕ} {m : ℕ → ℕ}
    (hm_pos : ∀ r < s, 1 ≤ m r) (hm_lt : ∀ r < s, m r < M)
    (hm_inj : Set.InjOn m (Set.Iio s)) (hn : M < n) :
    restrictedCompositionCount (periodicPartSet M s m) n =
      (∑ r ∈ Finset.range s, restrictedCompositionCount (periodicPartSet M s m) (n - m r)) +
        restrictedCompositionCount (periodicPartSet M s m) (n - M) := by
  have hint := coeff_restrictedCompositionSeries_periodic_int hm_pos hm_lt hm_inj
    (by omega : 1 ≤ n)
  rw [ite_eq_right (by omega : n ≠ M), neg_zero, zero_add,
    ite_eq_left (by omega : M ≤ n)] at hint
  have hsum : (∑ r ∈ Finset.range s,
      if m r ≤ n then (restrictedCompositionCount (periodicPartSet M s m) (n - m r) : ℤ)
      else 0) =
      ∑ r ∈ Finset.range s, (restrictedCompositionCount (periodicPartSet M s m) (n - m r) : ℤ) :=
    Finset.sum_congr rfl fun r hr ↦ by
      have := hm_lt r (Finset.mem_range.mp hr); exact ite_eq_left (by omega : m r ≤ n)
  rw [hsum, ← Nat.cast_sum, ← Nat.cast_add] at hint
  exact Int.ofNat_inj.mp hint

/-- Initial-value recurrence for periodic congruence-class restricted compositions when
`1 ≤ n ≤ M`: `c(n) = ∑_{0 ≤ r < s, m_r ≤ n} c(n - m_r)`. At `n = M`, the `-c(0) = -1` term from
`-X^M * C_A(X)` cancels the `-X^M` numerator term on the right-hand side. -/
theorem restrictedCompositionCount_periodic_le {M s n : ℕ} {m : ℕ → ℕ}
    (hm_pos : ∀ r < s, 1 ≤ m r) (hm_lt : ∀ r < s, m r < M)
    (hm_inj : Set.InjOn m (Set.Iio s)) (hn1 : 1 ≤ n) (hn2 : n ≤ M) :
    restrictedCompositionCount (periodicPartSet M s m) n =
      ∑ r ∈ (Finset.range s).filter (fun r ↦ m r ≤ n),
        restrictedCompositionCount (periodicPartSet M s m) (n - m r) := by
  have hint := coeff_restrictedCompositionSeries_periodic_int hm_pos hm_lt hm_inj hn1
  rcases lt_or_eq_of_le hn2 with hlt | rfl
  · rw [ite_eq_right (by omega : n ≠ M), ite_eq_right (by omega : ¬ M ≤ n), neg_zero, zero_add,
      add_zero, ← Finset.sum_filter, ← Nat.cast_sum] at hint
    exact Int.ofNat_inj.mp hint
  · rw [ite_eq_left rfl, ite_eq_left (le_refl n), Nat.sub_self, restrictedCompositionCount_zero,
      Nat.cast_one] at hint
    have hcancel : (-1 : ℤ) +
        (∑ r ∈ Finset.range s,
          if m r ≤ n then (restrictedCompositionCount (periodicPartSet n s m) (n - m r) : ℤ)
          else 0) + 1 =
        ∑ r ∈ Finset.range s,
          if m r ≤ n then (restrictedCompositionCount (periodicPartSet n s m) (n - m r) : ℤ)
          else 0 := by ring
    rw [hcancel, ← Finset.sum_filter, ← Nat.cast_sum] at hint
    exact Int.ofNat_inj.mp hint

private def periodicCompositionRecAux (M s : ℕ) (m : ℕ → ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | fuel + 1, n + 1 =>
    let rowSum :=
      (((List.range s).filter (fun r ↦ decide (1 ≤ m r ∧ m r ≤ n + 1))).map
        (fun r ↦ periodicCompositionRecAux M s m fuel (n + 1 - m r))).sum
    if n + 1 ≤ M then rowSum
    else rowSum + if 1 ≤ M then periodicCompositionRecAux M s m fuel (n + 1 - M) else 0

/-- Computable recursion evaluating the count of compositions of `n` restricted to
`periodicPartSet M s m` from `n = 0`, the initial-value sum for `1 ≤ n ≤ M`, and the linear
recurrence for `M < n`. -/
def periodicCompositionRec (M s : ℕ) (m : ℕ → ℕ) (n : ℕ) : ℕ :=
  periodicCompositionRecAux M s m n n

@[simp]
theorem periodicCompositionRec_zero (M s : ℕ) (m : ℕ → ℕ) :
    periodicCompositionRec M s m 0 = 1 := by rfl

private lemma list_range_filter_map_sum (s : ℕ) (p : ℕ → Prop) [DecidablePred p] (f : ℕ → ℕ) :
    (((List.range s).filter (fun r ↦ decide (p r))).map f).sum =
      ∑ r ∈ Finset.range s, if p r then f r else 0 := by
  induction s with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]
    by_cases hk : p k <;> simp [hk]

private lemma restrictedCompositionCount_periodic_eq_aux {M s : ℕ} {m : ℕ → ℕ}
    (hm_pos : ∀ r < s, 1 ≤ m r) (hm_lt : ∀ r < s, m r < M)
    (hm_inj : Set.InjOn m (Set.Iio s)) :
    ∀ fuel n, n ≤ fuel →
      restrictedCompositionCount (periodicPartSet M s m) n =
        periodicCompositionRecAux M s m fuel n
  | 0, n, hn => by
    obtain rfl : n = 0 := by omega
    simp [periodicCompositionRecAux]
  | fuel + 1, 0, _ => by simp [periodicCompositionRecAux]
  | fuel + 1, n + 1, hn => by
    simp only [periodicCompositionRecAux, list_range_filter_map_sum]
    by_cases hle : n + 1 ≤ M
    · rw [ite_eq_left hle,
        restrictedCompositionCount_periodic_le hm_pos hm_lt hm_inj (by omega) hle,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hpos : 1 ≤ m r := hm_pos r (Finset.mem_range.mp hr)
      by_cases hmr : m r ≤ n + 1
      · rw [ite_eq_left hmr, ite_eq_left ⟨hpos, hmr⟩]
        exact restrictedCompositionCount_periodic_eq_aux hm_pos hm_lt hm_inj fuel
          (n + 1 - m r) (by omega)
      · rw [ite_eq_right hmr, ite_eq_right (fun h : 1 ≤ m r ∧ m r ≤ n + 1 ↦ hmr h.2)]
    · rw [ite_eq_right hle,
        restrictedCompositionCount_periodic_recurrence hm_pos hm_lt hm_inj (by omega)]
      rcases Nat.eq_zero_or_pos s with rfl | hs
      · rcases Nat.eq_zero_or_pos M with rfl | hMpos
        · simp
        · have hM1 : 1 ≤ M := hMpos
          simp only [Finset.range_zero, Finset.sum_empty, zero_add]
          rw [ite_eq_left hM1]
          exact restrictedCompositionCount_periodic_eq_aux hm_pos hm_lt hm_inj fuel
            (n + 1 - M) (by omega)
      · have hM1 : 1 ≤ M := by have := hm_pos 0 hs; have := hm_lt 0 hs; omega
        rw [ite_eq_left hM1, ← restrictedCompositionCount_periodic_eq_aux hm_pos hm_lt hm_inj
          fuel (n + 1 - M) (by omega)]
        congr 1
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr' : r < s := Finset.mem_range.mp hr
        have hpos : 1 ≤ m r := hm_pos r hr'
        have hmr : m r ≤ n + 1 := by have := hm_lt r hr'; omega
        rw [ite_eq_left ⟨hpos, hmr⟩]
        exact restrictedCompositionCount_periodic_eq_aux hm_pos hm_lt hm_inj fuel
          (n + 1 - m r) (by omega)

/-- Under the standing periodic residue hypotheses `1 ≤ m_r < M` and `InjOn m (Iio s)`,
`restrictedCompositionCount (periodicPartSet M s m) n` coincides for every `n : ℕ` with the
computable recurrence sequence `periodicCompositionRec M s m n`. -/
theorem restrictedCompositionCount_periodic_eq_rec {M s : ℕ} {m : ℕ → ℕ}
    (hm_pos : ∀ r < s, 1 ≤ m r) (hm_lt : ∀ r < s, m r < M)
    (hm_inj : Set.InjOn m (Set.Iio s)) (n : ℕ) :
    restrictedCompositionCount (periodicPartSet M s m) n =
      periodicCompositionRec M s m n :=
  restrictedCompositionCount_periodic_eq_aux hm_pos hm_lt hm_inj n n le_rfl

/-! ### 4. Worked Modulus-5 Generating Functions and Counting Sequences -/

private lemma injOn_Iio_of_forall {s : ℕ} {m : ℕ → ℕ}
    (h : ∀ a < s, ∀ b < s, m a = m b → a = b) : Set.InjOn m (Set.Iio s) :=
  fun a ha b hb hab ↦ h a ha b hb hab

private lemma periodic_ofFn_eq {M s k : ℕ} {m : ℕ → ℕ}
    (hpos : ∀ r < s, 1 ≤ m r) (hlt : ∀ r < s, m r < M)
    (hinj : ∀ a < s, ∀ b < s, m a = m b → a = b) :
    List.ofFn (fun n : Fin k ↦ restrictedCompositionCount (periodicPartSet M s m) n.1) =
      List.ofFn (fun n : Fin k ↦ periodicCompositionRec M s m n.1) := by
  congr 1; funext n
  exact restrictedCompositionCount_periodic_eq_rec hpos hlt (injOn_Iio_of_forall hinj) n.1

/-- Rational generating-function identity `(1 - X - X^5) * C_{1(5)}(X) = 1 - X^5` for compositions
with parts congruent to `1` modulo `5`. -/
theorem periodic_mod5_1_series (R : Type*) [CommRing R] :
    (1 - PowerSeries.X - PowerSeries.X ^ 5) *
        restrictedCompositionSeries R (periodicPartSet 5 1 ([1].getD · 0)) =
      1 - PowerSeries.X ^ 5 := by
  have h := periodic_denom_mul_restrictedCompositionSeries R (s := 1) (M := 5)
    (m := ([1].getD · 0)) (by decide) (by decide) (injOn_Iio_of_forall (by decide))
  have hsum : (∑ r ∈ Finset.range 1, (PowerSeries.X : PowerSeries R) ^ ([1].getD r 0)) =
      PowerSeries.X := by simp
  rw [hsum] at h; convert h using 2; ring

/-- Initial counting values `n = 0, ..., 9` for compositions with parts congruent to `1` modulo
`5`: `[1, 1, 1, 1, 1, 1, 2, 3, 4, 5]`. -/
theorem periodic_mod5_1_values :
    List.ofFn (fun n : Fin 10 ↦
        restrictedCompositionCount (periodicPartSet 5 1 ([1].getD · 0)) n.1) =
      [1, 1, 1, 1, 1, 1, 2, 3, 4, 5] := by
  rw [periodic_ofFn_eq (by decide) (by decide) (by decide)]; rfl

/-- Rational generating-function identity `(1 - X - X^3 - X^5) * C_{1,3(5)}(X) = 1 - X^5` for
compositions with parts congruent to `1` or `3` modulo `5`. -/
theorem periodic_mod5_13_series (R : Type*) [CommRing R] :
    (1 - PowerSeries.X - PowerSeries.X ^ 3 - PowerSeries.X ^ 5) *
        restrictedCompositionSeries R (periodicPartSet 5 2 ([1, 3].getD · 0)) =
      1 - PowerSeries.X ^ 5 := by
  have h := periodic_denom_mul_restrictedCompositionSeries R (s := 2) (M := 5)
    (m := ([1, 3].getD · 0)) (by decide) (by decide) (injOn_Iio_of_forall (by decide))
  have hsum : (∑ r ∈ Finset.range 2, (PowerSeries.X : PowerSeries R) ^ ([1, 3].getD r 0)) =
      PowerSeries.X + PowerSeries.X ^ 3 := by simp [Finset.sum_range_succ]
  rw [hsum] at h; convert h using 2; ring

/-- Initial counting values `n = 0, ..., 9` for compositions with parts congruent to `1` or `3`
modulo `5`: `[1, 1, 1, 2, 3, 4, 7, 11, 17, 27]`. -/
theorem periodic_mod5_13_values :
    List.ofFn (fun n : Fin 10 ↦
        restrictedCompositionCount (periodicPartSet 5 2 ([1, 3].getD · 0)) n.1) =
      [1, 1, 1, 2, 3, 4, 7, 11, 17, 27] := by
  rw [periodic_ofFn_eq (by decide) (by decide) (by decide)]; rfl

/-- Concrete witness at `(M, s, m) = (5, 2, [1, 3])`, `n = 6` that omitting the `r = 0` (`m_0 = 1`)
summand from the recurrence sum yields `c(3) + c(1) = 3` rather than `c(6) = 7`. -/
theorem periodic_mod5_13_omitted_zero_ne :
    restrictedCompositionCount (periodicPartSet 5 2 ([1, 3].getD · 0)) 6 ≠
      (∑ r ∈ Finset.Ico 1 2,
          restrictedCompositionCount (periodicPartSet 5 2 ([1, 3].getD · 0))
            (6 - [1, 3].getD r 0)) +
        restrictedCompositionCount (periodicPartSet 5 2 ([1, 3].getD · 0)) (6 - 5) := by
  have hIco : Finset.Ico 1 2 = {1} := by decide
  rw [hIco, Finset.sum_singleton]
  simp only [restrictedCompositionCount_periodic_eq_rec (s := 2) (M := 5) (m := ([1, 3].getD · 0))
    (by decide) (by decide) (injOn_Iio_of_forall (by decide))]
  decide

/-- Rational generating-function identity
`(1 - X - X^2 - X^4 - X^5) * C_{1,2,4(5)}(X) = 1 - X^5` for compositions with parts congruent to
`1`, `2`, or `4` modulo `5`. -/
theorem periodic_mod5_124_series (R : Type*) [CommRing R] :
    (1 - PowerSeries.X - PowerSeries.X ^ 2 - PowerSeries.X ^ 4 - PowerSeries.X ^ 5) *
        restrictedCompositionSeries R (periodicPartSet 5 3 ([1, 2, 4].getD · 0)) =
      1 - PowerSeries.X ^ 5 := by
  have h := periodic_denom_mul_restrictedCompositionSeries R (s := 3) (M := 5)
    (m := ([1, 2, 4].getD · 0)) (by decide) (by decide) (injOn_Iio_of_forall (by decide))
  have hsum : (∑ r ∈ Finset.range 3, (PowerSeries.X : PowerSeries R) ^ ([1, 2, 4].getD r 0)) =
      PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 4 := by
    simp [Finset.sum_range_succ, add_assoc]
  rw [hsum] at h; convert h using 2; ring

/-- Initial counting values `n = 0, ..., 9` for compositions with parts congruent to `1`, `2`, or
`4` modulo `5`: `[1, 1, 2, 3, 6, 10, 19, 34, 62, 112]`. -/
theorem periodic_mod5_124_values :
    List.ofFn (fun n : Fin 10 ↦
        restrictedCompositionCount (periodicPartSet 5 3 ([1, 2, 4].getD · 0)) n.1) =
      [1, 1, 2, 3, 6, 10, 19, 34, 62, 112] := by
  rw [periodic_ofFn_eq (by decide) (by decide) (by decide)]; rfl

/-- Rational generating-function identity
`(1 - X - X^2 - X^3 - X^4 - X^5) * C_{1,2,3,4(5)}(X) = 1 - X^5` for compositions with parts not
divisible by `5`. -/
theorem periodic_mod5_1234_series (R : Type*) [CommRing R] :
    (1 - PowerSeries.X - PowerSeries.X ^ 2 - PowerSeries.X ^ 3 - PowerSeries.X ^ 4 -
        PowerSeries.X ^ 5) *
        restrictedCompositionSeries R (periodicPartSet 5 4 ([1, 2, 3, 4].getD · 0)) =
      1 - PowerSeries.X ^ 5 := by
  have h := periodic_denom_mul_restrictedCompositionSeries R (s := 4) (M := 5)
    (m := ([1, 2, 3, 4].getD · 0)) (by decide) (by decide) (injOn_Iio_of_forall (by decide))
  have hsum : (∑ r ∈ Finset.range 4, (PowerSeries.X : PowerSeries R) ^ ([1, 2, 3, 4].getD r 0)) =
      PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 + PowerSeries.X ^ 4 := by
    simp [Finset.sum_range_succ, add_assoc]
  rw [hsum] at h; convert h using 2; ring

/-- Initial counting values `n = 0, ..., 9` for compositions with parts congruent to `1`, `2`, `3`,
or `4` modulo `5`: `[1, 1, 2, 4, 8, 15, 30, 59, 116, 228]`. -/
theorem periodic_mod5_1234_values :
    List.ofFn (fun n : Fin 10 ↦
        restrictedCompositionCount (periodicPartSet 5 4 ([1, 2, 3, 4].getD · 0)) n.1) =
      [1, 1, 2, 4, 8, 15, 30, 59, 116, 228] := by
  rw [periodic_ofFn_eq (by decide) (by decide) (by decide)]; rfl

end Papers.arxiv_2509_20521
