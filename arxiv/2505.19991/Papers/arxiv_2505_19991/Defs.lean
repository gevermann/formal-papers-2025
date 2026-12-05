module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, Mircea Merca, "From
   crank to congruences", arXiv:2505.19991, https://arxiv.org/abs/2505.19991. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.ColoredPartition
public import PaperLib.Combinatorics.Enumerative.PartitionStats
public import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
public import Mathlib.Data.Nat.PadicValNat
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Instances.Int

/-!
# Crank Parity Generating Function, Sequence $a(n)$, and Pentagonal Numbers
Foundational definitions, colored-partition interpretations, and formal and analytic
generating-function identities of Tewodros Amdeberhan and Mircea Merca, *From crank to congruences*
(`arXiv:2505.19991v1`), proved under standard Lean axioms: dilated Euler products
(`qPochInf`), the Andrews--Garvan crank and its parity generating function (`crank`,
`crankParityDiff`, `hasSum_crankParityDiff`, `crankParitySeries_sub_two_X_mul_expand_two_sq`), the
sequence $a(n)$ and its three colored-partition models (`seqANat`, `hasSum_seqANat`,
`OddThreeColoredPartition`, `DistinctTwoadicColoredPartition`, `FirstTwoColoredPartition`), and
generalized pentagonal and triangular numbers (`omegaNat`, `omegaInt`, `triangularNat`).
## Main declarations
* `qPochInf`, `numOnes`, `numPartsGtOnes`, `crank`, `evenCrankCount`, `oddCrankCount`,
  `crankParityDiff`, `crankDiff`, `crankParitySeries`, `hasSum_crankParityDiff`,
  `crankParitySeries_sub_two_X_mul_expand_two_sq`, `seqANat`, `seqA`, `seqASeries`,
  `hasSum_seqANat`, `OddThreeColoredPartition`, `DistinctTwoadicColoredPartition`,
  `FirstTwoColoredPartition`, `omegaNat`, `omegaInt`, `triangularNat`.
## Source correspondence
`main.tex` (`arXiv:2505.19991v1`), Section 1 (lines 82--120,
191--234) and Section 7 (lines 632--635).
-/

public section

namespace Papers.arxiv_2505_19991
open Combinatorics (ColoredPartition HasPolyWeightGrowth weightedPartitionCount)
open Filter
open Finset (Icc antidiagonal mem_Icc mem_antidiagonal mem_filter mem_range mem_univ prod_congr
  prod_insert prod_range_succ prod_range_succ' sum_bij sum_congr sum_const sum_empty sum_filter
  sum_insert)
open Multiset (count_add count_eq_zero count_replicate_self mem_add mem_of_le mem_replicate
  replicate sub_add_cancel sub_le_self sum_add sum_replicate)
open PowerSeries (X coeff coeff_expand_mul coeff_expand_of_not_dvd coeff_mk coeff_one
  coeff_pentagonalSeries_eq_zero coeff_pentagonalSeries_pentagonal
  coeff_zero_eq_constantCoeff_apply constantCoeff constantCoeff_pentagonalSeries expand invOfUnit
  isUnit_pentagonalSeries mul_invOfUnit pentagonalSeries tprod_eq_prod_range_tprod_mul_add
  tprod_mul_tprod tprod_one_add_succ_mul_pentagonalSeries weightedPartitionSeries
  weightedPartitionSeries_add)
open TauCeti (qPochhammer qPochhammerInf qPochhammerInf_eq_qPochhammer_mul
  qPochhammerInf_ne_zero_of_norm_lt_one)
open scoped BigOperators Finset PowerSeries PowerSeries.WithPiTopology Topology
/-! ### Part 1: Formal Euler Product Shorthand -/
/-- Formal dilated Euler product $(X^a; X^a)_\infty$ in `R⟦X⟧` over any commutative ring `R`. -/
noncomputable def qPochInf (R : Type*) [CommRing R] (a : ℕ) (ha : a ≠ 0 := by decide) : R⟦X⟧ :=
    expand a ha (pentagonalSeries R)
theorem qPochInf_def (R : Type*) [CommRing R] (a : ℕ) (ha : a ≠ 0) : qPochInf R a ha = expand a
    ha (pentagonalSeries R) := by rfl
@[simp, grind =] theorem qPochInf_one (R : Type*) [CommRing R] :
    qPochInf R 1 = pentagonalSeries R := by
  ext n; simpa only [qPochInf_def, one_mul] using coeff_expand_mul (p := 1) one_ne_zero _ n
@[simp, grind =] theorem constantCoeff_qPochInf (R : Type*) [CommRing R] (a : ℕ)
    (ha : a ≠ 0 := by decide) : constantCoeff (qPochInf R a ha) = 1 := by
  rw [qPochInf_def, ← coeff_zero_eq_constantCoeff_apply, show (0 : ℕ) = a * 0 by simp,
    coeff_expand_mul, coeff_zero_eq_constantCoeff_apply, constantCoeff_pentagonalSeries]
theorem isUnit_qPochInf (R : Type*) [CommRing R] (a : ℕ) (ha : a ≠ 0 := by decide) :
    IsUnit (qPochInf R a ha) := PowerSeries.isUnit_expand_pentagonalSeries R ha
theorem map_qPochInf {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a : ℕ)
    (ha : a ≠ 0 := by decide) : PowerSeries.map φ (qPochInf R a ha) = qPochInf S a ha := by
  ext n; rw [PowerSeries.coeff_map, qPochInf_def, qPochInf_def]; by_cases hdvd : a ∣ n
  · obtain ⟨m, rfl⟩ := hdvd; rw [coeff_expand_mul, coeff_expand_mul]
    by_cases hm : m ∈ Set.range pentagonal
    · obtain ⟨k, rfl⟩ := hm; rw [coeff_pentagonalSeries_pentagonal,
        coeff_pentagonalSeries_pentagonal, map_intCast]
    · rw [coeff_pentagonalSeries_eq_zero R hm, coeff_pentagonalSeries_eq_zero S hm, map_zero]
  · rw [coeff_expand_of_not_dvd a ha _ hdvd, coeff_expand_of_not_dvd a ha _ hdvd, map_zero]
theorem expand_qPochInf (R : Type*) [CommRing R] {p a : ℕ} (hp : p ≠ 0) (ha : a ≠ 0) : expand p hp
    (qPochInf R a ha) = qPochInf R (p * a) (mul_ne_zero hp ha) := by
  ext n; rw [qPochInf_def, qPochInf_def]; by_cases hpa : p * a ∣ n
  · obtain ⟨k, rfl⟩ := hpa; rw [coeff_expand_mul, mul_assoc, coeff_expand_mul, coeff_expand_mul]
  · rw [coeff_expand_of_not_dvd _ _ _ hpa]; by_cases hp' : p ∣ n
    · obtain ⟨r, rfl⟩ := hp'; rw [coeff_expand_mul]
      exact coeff_expand_of_not_dvd a ha _ fun ⟨k, hk⟩ ↦ hpa ⟨k, by rw [hk, mul_assoc]⟩
    · exact coeff_expand_of_not_dvd p hp _ hp'
theorem qPochInf_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] (a : ℕ)
    (ha : a ≠ 0 := by decide) : qPochInf R a ha = ∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (a * (k + 1))) :=
  PowerSeries.expand_pentagonalSeries_eq_tprod ha
/-! ### Part 2: Andrews--Garvan Crank and Crank Parity Generating Function -/
/-- Number $\omega(\lambda)$ of parts equal to `1` in an integer partition `p`. -/
@[expose] def numOnes {n : ℕ} (p : n.Partition) : ℕ := p.parts.count 1
theorem numOnes_def {n : ℕ} (p : n.Partition) : numOnes p = p.parts.count 1 := rfl
@[simp, grind =] theorem numOnes_zero (p : (0 : ℕ).Partition) : numOnes p = 0 := by
  simp [numOnes_def]
theorem numOnes_eq_zero_iff {n : ℕ} {p : n.Partition} : numOnes p = 0 ↔ 1 ∉ p.parts := count_eq_zero
/-- Number $\mu(\lambda)$ of parts of an integer partition `p` strictly larger than `numOnes p`. -/
@[expose] def numPartsGtOnes {n : ℕ} (p : n.Partition) : ℕ := (p.parts.filter (numOnes p < ·)).card
theorem numPartsGtOnes_def {n : ℕ} (p : n.Partition) : numPartsGtOnes p = (p.parts.filter (numOnes p
    < ·)).card := rfl
@[simp, grind =] theorem numPartsGtOnes_zero (p : (0 : ℕ).Partition) : numPartsGtOnes p = 0 := by
  simp [numPartsGtOnes_def]
/-- The Andrews--Garvan crank $c(\lambda)$ of an integer partition `p`. -/
@[expose] def crank {n : ℕ} (p : n.Partition) : ℤ := if numOnes p = 0 then (p.largestPart : ℤ) else
    (numPartsGtOnes p : ℤ) - (numOnes p : ℤ)
theorem crank_def {n : ℕ} (p : n.Partition) : crank p = if numOnes p = 0 then (p.largestPart : ℤ)
    else (numPartsGtOnes p : ℤ) - (numOnes p : ℤ) := rfl
theorem crank_of_numOnes_eq_zero {n : ℕ} {p : n.Partition} (h : numOnes p = 0) : crank p =
    (p.largestPart : ℤ) := ite_eq_left h
theorem crank_of_numOnes_pos {n : ℕ} {p : n.Partition} (h : 0 < numOnes p) : crank p =
    (numPartsGtOnes p : ℤ) - (numOnes p : ℤ) := ite_eq_right h.ne'
@[simp, grind =] theorem crank_zero (p : (0 : ℕ).Partition) : crank p = 0 := by simp [crank_def]
private lemma partition_one_parts (p : (1 : ℕ).Partition) : p.parts = {1} := by
  rw [Subsingleton.elim p (Nat.Partition.indiscrete 1), Nat.Partition.indiscrete_parts one_ne_zero]
@[simp, grind =] theorem crank_one (p : (1 : ℕ).Partition) : crank p = -1 := by
  have h1 : numOnes p = 1 := (by rw [numOnes_def, partition_one_parts]; decide)
  have hgt : numPartsGtOnes p = 0 := (by rw [numPartsGtOnes_def, h1, partition_one_parts]; decide)
  rw [crank_def, h1, hgt]; norm_num
theorem crank_indiscrete_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    crank (Nat.Partition.indiscrete n) = (n : ℤ) := by
  rw [crank_of_numOnes_eq_zero (by
    rw [numOnes_eq_zero_iff, Nat.Partition.indiscrete_parts (by omega)]; simp; omega),
    Nat.Partition.largestPart_indiscrete]
theorem crank_indiscrete_two : crank (Nat.Partition.indiscrete 2) = 2 := crank_indiscrete_of_two_le
    le_rfl
theorem crank_ones {n : ℕ} (hn : 1 ≤ n) : crank (TauCeti.Nat.Partition.ones n) = -(n : ℤ) := by
  have h1 : numOnes (TauCeti.Nat.Partition.ones n) = n := by
    rw [numOnes_def, TauCeti.Nat.Partition.ones_parts, count_replicate_self]
  have hgt : numPartsGtOnes (TauCeti.Nat.Partition.ones n) = 0 := by
    rw [numPartsGtOnes_def, h1, TauCeti.Nat.Partition.ones_parts, Multiset.card_eq_zero,
      Multiset.filter_eq_nil]; intro a ha; rw [(mem_replicate.mp ha).2]; omega
  rw [crank_of_numOnes_pos (by omega), h1, hgt]; ring
theorem crank_ones_two : crank (TauCeti.Nat.Partition.ones 2) = -2 := crank_ones (by omega)
/-- Number $c_e(n)$ of partitions of `n` with even crank. -/
@[expose] def evenCrankCount (n : ℕ) : ℕ := (Finset.univ.filter fun p : n.Partition ↦ Even (crank
    p)).card
theorem evenCrankCount_def (n : ℕ) : evenCrankCount n = (Finset.univ.filter fun p : n.Partition ↦
    Even (crank p)).card := rfl
/-- Number $c_o(n)$ of partitions of `n` with odd crank. -/
@[expose] def oddCrankCount (n : ℕ) : ℕ := (Finset.univ.filter fun p : n.Partition ↦ Odd (crank
    p)).card
theorem oddCrankCount_def (n : ℕ) : oddCrankCount n = (Finset.univ.filter fun p : n.Partition ↦ Odd
    (crank p)).card := rfl
theorem evenCrankCount_add_oddCrankCount (n : ℕ) :
    evenCrankCount n + oddCrankCount n = Fintype.card n.Partition := by
  rw [evenCrankCount_def, oddCrankCount_def, show (Finset.univ.filter fun p : n.Partition ↦ Odd
    (crank p)) = Finset.univ.filter fun p : n.Partition ↦ ¬ Even (crank p) by
      ext p; simp [Int.not_even_iff_odd], Finset.card_filter_add_card_filter_not, Finset.card_univ]
/-- Crank parity difference $C(n) := c_e(n) - c_o(n)$ for $n \in \mathbb{N}$. -/
@[expose] def crankParityDiff (n : ℕ) : ℤ := (evenCrankCount n : ℤ) - (oddCrankCount n : ℤ)
theorem crankParityDiff_def (n : ℕ) : crankParityDiff n = (evenCrankCount n : ℤ) - (oddCrankCount n
    : ℤ) := rfl
theorem crankParityDiff_eq_sum (n : ℕ) : crankParityDiff n = ∑ p : n.Partition, ((crank p).negOnePow
    : ℤ) := by
  rw [(Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset n.Partition))
    (p := fun p : n.Partition ↦ Even (crank p))
    (f := fun p : n.Partition ↦ ((crank p).negOnePow : ℤ))).symm]
  have hev : (∑ p ∈ Finset.univ.filter (fun p : n.Partition ↦ Even (crank p)),
      ((crank p).negOnePow : ℤ)) = (evenCrankCount n : ℤ) := by
    rw [sum_congr rfl fun p hp ↦ by
      rw [Int.negOnePow_even _ (mem_filter.mp hp).2, Units.val_one]]; simp [evenCrankCount_def]
  have hodd : (∑ p ∈ Finset.univ.filter (fun p : n.Partition ↦ ¬ Even (crank p)),
      ((crank p).negOnePow : ℤ)) = -(oddCrankCount n : ℤ) := by
    have hfilt : (Finset.univ.filter fun p : n.Partition ↦ ¬ Even (crank p)) =
        Finset.univ.filter fun p : n.Partition ↦ Odd (crank p) := by
      ext p; simp [Int.not_even_iff_odd]
    rw [hfilt, sum_congr rfl fun p hp ↦ by
      rw [Int.negOnePow_odd _ (mem_filter.mp hp).2, Units.val_neg, Units.val_one]]
    simp [oddCrankCount_def]
  rw [hev, hodd, crankParityDiff_def, sub_eq_add_neg]
theorem two_mul_evenCrankCount (n : ℕ) :
    2 * (evenCrankCount n : ℤ) = (Fintype.card n.Partition : ℤ) + crankParityDiff n := by
  have h := congrArg (Nat.cast (R := ℤ)) (evenCrankCount_add_oddCrankCount n)
  rw [Nat.cast_add] at h; rw [crankParityDiff_def]; linarith
theorem two_mul_oddCrankCount (n : ℕ) :
    2 * (oddCrankCount n : ℤ) = (Fintype.card n.Partition : ℤ) - crankParityDiff n := by
  have h := congrArg (Nat.cast (R := ℤ)) (evenCrankCount_add_oddCrankCount n)
  rw [Nat.cast_add] at h; rw [crankParityDiff_def]; linarith
@[simp, grind =] theorem crankParityDiff_zero : crankParityDiff 0 = 1 := by
  rw [crankParityDiff_eq_sum]; simp
@[simp, grind =] theorem crankParityDiff_one : crankParityDiff 1 = -1 := by
  rw [crankParityDiff_eq_sum, Finset.univ_unique, Finset.sum_singleton, crank_one]; decide
/-- Zero-extended crank parity difference $C : \mathbb{Z} \to \mathbb{Z}$. -/
@[expose] def crankDiff (m : ℤ) : ℤ := if 0 ≤ m then crankParityDiff m.toNat else 0
theorem crankDiff_def (m : ℤ) : crankDiff m = if 0 ≤ m then crankParityDiff m.toNat else 0 := rfl
@[simp, grind =] theorem crankDiff_natCast (n : ℕ) : crankDiff (n : ℤ) = crankParityDiff n := by
  simp [crankDiff_def]
theorem crankDiff_of_nonneg {m : ℤ} (hm : 0 ≤ m) : crankDiff m = crankParityDiff m.toNat :=
    ite_eq_left hm
@[simp, grind =] theorem crankDiff_of_neg {m : ℤ} (hm : m < 0) : crankDiff m = 0 := ite_eq_right
    (not_le_of_gt hm)
/-- Formal generating series $\sum_{n=0}^\infty C(n) X^n \in R\llbracket X \rrbracket$. -/
noncomputable def crankParitySeries (R : Type*) [CommRing R] : R⟦X⟧ := PowerSeries.mk fun n ↦
    (crankParityDiff n : R)
theorem crankParitySeries_def (R : Type*) [CommRing R] : crankParitySeries R = PowerSeries.mk
    fun n ↦ (crankParityDiff n : R) := by rfl
@[simp, grind =] theorem coeff_crankParitySeries (R : Type*) [CommRing R] (n : ℕ) : coeff n
    (crankParitySeries R) = (crankParityDiff n : R) := coeff_mk n _
@[simp, grind =] theorem constantCoeff_crankParitySeries (R : Type*) [CommRing R] : constantCoeff
    (crankParitySeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_crankParitySeries,
    crankParityDiff_zero, Int.cast_one]
theorem map_crankParitySeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (crankParitySeries R) = crankParitySeries S := by ext n; simp

/-! #### Signed partition product machinery and crank decomposition -/
private def pSign (σ : ℕ → ℤ) {n : ℕ} (p : n.Partition) : ℤ := (p.parts.map σ).prod
private lemma natAbs_pSign_le {σ : ℕ → ℤ} (hσ : ∀ d, (σ d).natAbs ≤ 1) {n : ℕ} (p : n.Partition) :
    (pSign σ p).natAbs ≤ 1 := by
  unfold pSign; induction p.parts using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Int.natAbs_mul]; exact Nat.mul_le_mul (hσ a) ih
private def tSignSum (σ : ℕ → ℤ) (N n : ℕ) : ℤ := ∑ p ∈ Finset.univ.filter (fun p : n.Partition ↦ ∀
    a ∈ p.parts, a ≤ N), pSign σ p
private def sSignSum (σ : ℕ → ℤ) (n : ℕ) : ℤ := ∑ p : n.Partition, pSign σ p
private lemma tSignSum_eq (σ : ℕ → ℤ) {N n : ℕ} (hn : n ≤ N) : tSignSum σ N n = sSignSum σ n :=
    Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp ↦ absurd (mem_filter.mpr ⟨mem_univ _,
    fun _ ha ↦ (p.le_of_mem_parts ha).trans hn⟩) hp
private lemma natAbs_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) : (∑ i ∈ s, f i).natAbs ≤
    ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
private lemma natAbs_tSignSum_le {σ : ℕ → ℤ} (hσ : ∀ d, (σ d).natAbs ≤ 1) (N n : ℕ) : (tSignSum σ N
    n).natAbs ≤ Fintype.card n.Partition := (natAbs_finset_sum_le _ _).trans <| (Finset.sum_le_sum
    fun p _ ↦ natAbs_pSign_le hσ p).trans <|
    by rw [sum_const, smul_eq_mul, mul_one]; exact Finset.card_le_univ _
private lemma natAbs_sSignSum_le {σ : ℕ → ℤ} (hσ : ∀ d, (σ d).natAbs ≤ 1) (n : ℕ) : (sSignSum σ
    n).natAbs ≤ Fintype.card n.Partition := by
  rw [← tSignSum_eq σ le_rfl]; exact natAbs_tSignSum_le hσ n n
private lemma norm_natCast_le_self {𝕜 : Type*} [NormedField 𝕜] (m : ℕ) : ‖(m : 𝕜)‖ ≤ (m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih => push_cast; exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)
private lemma norm_intCast_le_natAbs {𝕜 : Type*} [NormedField 𝕜] (z : ℤ) : ‖(z : 𝕜)‖ ≤ (z.natAbs :
    ℝ) := by
  cases z with
  | ofNat m => simpa using norm_natCast_le_self (𝕜 := 𝕜) m
  | negSucc m =>
    change ‖((Int.negSucc m : ℤ) : 𝕜)‖ ≤ ((m + 1 : ℕ) : ℝ)
    rw [Int.negSucc_eq, ← Nat.cast_succ, Int.cast_neg, Int.cast_natCast, norm_neg]
    exact norm_natCast_le_self (𝕜 := 𝕜) (m + 1)
private lemma count_mul_le_sum {s : Multiset ℕ} (d : ℕ) : s.count d * d ≤ s.sum := by
  obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp
    (Multiset.le_count_iff_replicate_le.mp (le_rfl : s.count d ≤ _))
  have h := congrArg Multiset.sum ht; rw [sum_add, sum_replicate, smul_eq_mul] at h; omega
private def addCopies {n c d : ℕ} (hd : 0 < d) (hcd : c * d ≤ n) (r : (n - c * d).Partition) :
    n.Partition :=
  { parts := r.parts + replicate c d
    parts_pos := fun ha ↦ (mem_add.mp ha).elim r.parts_pos fun hm ↦ (mem_replicate.mp hm).2 ▸ hd
    parts_sum := by rw [sum_add, r.parts_sum, sum_replicate, smul_eq_mul, Nat.sub_add_cancel hcd] }
private lemma addCopies_inj {n c d : ℕ} {hd : 0 < d} {hcd : c * d ≤ n}
    {r₁ r₂ : (n - c * d).Partition} (h : addCopies hd hcd r₁ = addCopies hd hcd r₂) : r₁ = r₂ :=
  Nat.Partition.ext (Multiset.add_left_inj.mp (congrArg Nat.Partition.parts h))
@[simp] private lemma addCopies_parts {n c d : ℕ} (hd : 0 < d) (hcd : c * d ≤ n) (r : (n - c *
    d).Partition) : (addCopies hd hcd r).parts = r.parts + replicate c d := rfl
private def subCopies {n c d : ℕ} (p : n.Partition) (hle : replicate c d ≤ p.parts) : (n - c *
    d).Partition :=
  { parts := p.parts - replicate c d
    parts_pos := fun ha ↦ p.parts_pos (mem_of_le (sub_le_self ..) ha)
    parts_sum := by
      have hs := congrArg Multiset.sum (sub_add_cancel hle)
      simp only [sum_add, sum_replicate, smul_eq_mul, p.parts_sum] at hs; omega }
@[simp] private lemma subCopies_parts {n c d : ℕ} (p : n.Partition) (hle : replicate c d ≤ p.parts)
    : (subCopies p hle).parts = p.parts - replicate c d := rfl
private lemma tSignSum_succ (σ : ℕ → ℤ) (N n : ℕ) : tSignSum σ (N + 1) n = ∑ ij ∈ antidiagonal n,
    tSignSum σ N ij.1 * (if (N + 1) ∣ ij.2 then σ (N + 1) ^ (ij.2 / (N + 1)) else 0) := by
  set d := N + 1; have hd : 0 < d := Nat.succ_pos N
  let S := Finset.univ.filter (fun p : n.Partition ↦ ∀ a ∈ p.parts, a ≤ d)
  have hmaps : ∀ p ∈ S, p.parts.count d ∈ Finset.range (n + 1) := fun p _ ↦ by
    rw [mem_range]; have hle := count_mul_le_sum (s := p.parts) d; rw [p.parts_sum] at hle
    have := Nat.le_mul_of_pos_right (p.parts.count d) hd; omega
  change ∑ p ∈ S, pSign σ p = _; rw [(Finset.sum_fiberwise_of_maps_to hmaps (pSign σ)).symm]
  have hterm : ∀ c ∈ Finset.range (n + 1), (∑ p ∈ S.filter (fun p ↦ p.parts.count d = c), pSign σ p)
      = if c * d ≤ n then tSignSum σ N (n - c * d) * σ d ^ c else 0 := fun c _ ↦ by
    by_cases hcd : c * d ≤ n
    · rw [ite_eq_left hcd, tSignSum, Finset.sum_mul]
      refine (sum_bij (fun r _ ↦ addCopies hd hcd r) ?_ ?_ ?_ ?_).symm
      · intro r hr; simp only [mem_filter, mem_univ, true_and] at hr
        simp only [S, mem_filter, mem_univ, true_and, addCopies_parts, count_add,
          count_replicate_self]
        exact ⟨fun a ha ↦ (mem_add.mp ha).elim (fun h ↦ (hr a h).trans (Nat.le_succ N))
          (fun h ↦ by rw [(mem_replicate.mp h).2]),
          by rw [count_eq_zero.mpr fun hm ↦ by have := hr d hm; omega, zero_add]⟩
      · exact fun _ _ _ _ h ↦ addCopies_inj h
      · intro p hp; simp only [S, mem_filter, mem_univ, true_and] at hp
        have hle : replicate c d ≤ p.parts := hp.2 ▸ Multiset.le_count_iff_replicate_le.mp le_rfl
        refine ⟨subCopies p hle, mem_filter.mpr ⟨mem_univ _, fun a ha ↦ ?_⟩,
          Nat.Partition.ext (sub_add_cancel hle)⟩
        have had := hp.1 a (mem_of_le (sub_le_self ..) ha)
        have hne : a ≠ d := fun heq ↦ count_eq_zero.mp (by
          rw [subCopies_parts, Multiset.count_sub, hp.2, count_replicate_self, Nat.sub_self])
          (heq ▸ ha)
        omega
      · intro r _; simp [pSign, Multiset.map_add, Multiset.prod_add]
    · rw [ite_eq_right hcd]; refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hle := count_mul_le_sum (s := p.parts) d
      rw [(mem_filter.mp hp).2, p.parts_sum] at hle; exact absurd hle hcd
  rw [sum_congr rfl hterm, ← sum_filter]; symm
  rw [show (∑ ij ∈ antidiagonal n, tSignSum σ N ij.1 * (if d ∣ ij.2 then σ d ^ (ij.2 / d) else 0)) =
    ∑ ij ∈ (antidiagonal n).filter (fun ij ↦ d ∣ ij.2), tSignSum σ N ij.1 * σ d ^ (ij.2 / d) by
      rw [sum_filter]; refine sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> ring]
  refine sum_bij (fun ij _ ↦ ij.2 / d) ?_ ?_ ?_ ?_
  · intro ij hij; rw [mem_filter, mem_antidiagonal] at hij
    have := Nat.div_mul_cancel hij.2; have := Nat.le_mul_of_pos_right (ij.2 / d) hd
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩
  · intro ij₁ hij₁ ij₂ hij₂ heq; rw [mem_filter, mem_antidiagonal] at hij₁ hij₂
    exact Prod.ext (by
      have := Nat.div_mul_cancel hij₁.2; have := Nat.div_mul_cancel hij₂.2; nlinarith)
      (by rw [← Nat.div_mul_cancel hij₁.2, ← Nat.div_mul_cancel hij₂.2, heq])
  · intro c hc; rw [mem_filter, mem_range] at hc
    exact ⟨(n - c * d, c * d), mem_filter.mpr ⟨mem_antidiagonal.mpr (Nat.sub_add_cancel hc.2),
      dvd_mul_left d c⟩, Nat.mul_div_cancel _ hd⟩
  · intro ij hij; rw [mem_filter, mem_antidiagonal] at hij
    rw [Nat.div_mul_cancel hij.2, show n - ij.2 = ij.1 by omega]
private lemma summable_card_part {q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1) : Summable fun n : ℕ ↦
    (Fintype.card n.Partition : ℝ) * q ^ n := by
  simpa only [Combinatorics.weightedPartitionCount_const_one] using
    Combinatorics.summable_real_weightedPartitionCount_mul_pow
      Combinatorics.hasPolyWeightGrowth_const_one (by rwa [abs_of_nonneg hq0])
private lemma hasSum_antidiag {R : Type*} [NormedRing R] [CompleteSpace R] {f g : ℕ → R} {A B : R}
    (hf : HasSum f A) (hg : HasSum g B) (hfn : Summable fun n ↦ ‖f n‖) (hgn : Summable fun n ↦ ‖g
    n‖) : HasSum (fun n ↦ ∑ kl ∈ antidiagonal n, f kl.1 * g kl.2) (A * B) := by
  have hsum := summable_sum_mul_antidiagonal_of_summable_mul (summable_mul_of_summable_norm hfn hgn)
  have heq : A * B = ∑' n, ∑ kl ∈ antidiagonal n, f kl.1 * g kl.2 := by
    rw [← hf.tsum_eq, ← hg.tsum_eq]
    exact tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hfn hgn
  exact heq ▸ hsum.hasSum
private lemma hasSum_tSignSum {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {σ : ℕ → ℤ} (hσ : ∀ d,
    (σ d).natAbs ≤ 1) (N : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) : HasSum (fun n : ℕ ↦ (tSignSum σ N n : 𝕜) * q
    ^ n) (∏ m ∈ Finset.range N, (1 - (σ (m + 1) : 𝕜) * q ^ (m + 1))⁻¹) := by
  have hpart_dom := summable_card_part (norm_nonneg q) hq; induction N with
  | zero =>
    rw [Finset.prod_range_zero]; refine (hasSum_ite_eq 0 (1 : 𝕜)).congr_fun fun n ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [↓reduceIte, pow_zero, mul_one, tSignSum]
      rw [show (Finset.univ.filter fun p : (0 : ℕ).Partition ↦ ∀ a ∈ p.parts, a ≤ 0) = Finset.univ
        by ext p; simp]; simp [Finset.univ_unique, pSign]
    · rw [ite_eq_right hn.ne']
      have hz : tSignSum σ 0 n = 0 := Finset.sum_eq_zero fun p hp ↦ by
        obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero (s := p.parts) fun h0 ↦ by
          have := p.parts_sum; rw [h0, Multiset.sum_zero] at this; omega
        exact absurd ((mem_filter.mp hp).2 a ha) (not_le_of_gt (p.parts_pos ha))
      rw [hz]; simp
  | succ N ih =>
    set d := N + 1; have hd : 0 < d := Nat.succ_pos N
    have hqd_lt : ‖(σ d : 𝕜) * q ^ d‖ < 1 := by
      rw [norm_mul, norm_pow]; exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg q) d)
        ((norm_intCast_le_natAbs (σ d)).trans (by exact_mod_cast hσ d))).trans_lt
        (pow_lt_one₀ (norm_nonneg q) hq hd.ne')
    have hgeom0 : HasSum (fun c : ℕ ↦ ((σ d : 𝕜) * q ^ d) ^ c) ((1 - (σ d : 𝕜) * q ^ d)⁻¹) := by
      simpa only [Ring.inverse_eq_inv'] using hasSum_geometric_of_norm_lt_one hqd_lt
    let g : ℕ → 𝕜 := fun j ↦ (if d ∣ j then (σ d ^ (j / d) : ℤ) else 0 : ℤ) * q ^ j
    have hg_sum : HasSum g ((1 - (σ d : 𝕜) * q ^ d)⁻¹) := by
      have hsupp : ∀ j : ℕ, j ∉ Set.range (fun c : ℕ ↦ c * d) → g j = 0 := fun j hj ↦ by
        simp [g, show ¬ d ∣ j from fun ⟨c, hc⟩ ↦ hj ⟨c, by dsimp only; rw [mul_comm, ← hc]⟩]
      rw [← (mul_left_injective₀ hd.ne').hasSum_iff hsupp]; refine hgeom0.congr_fun fun c ↦ ?_
      dsimp only [Function.comp_apply, g]; rw [ite_eq_left (dvd_mul_left d c),
        Nat.mul_div_cancel _ hd, Int.cast_pow, mul_pow, ← pow_mul, mul_comm d c]
    have hgn : Summable fun j ↦ ‖g j‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ by
        dsimp only [g]; rw [norm_mul, norm_pow]
        refine mul_le_of_le_one_left (pow_nonneg (norm_nonneg q) j) ?_; split_ifs
        · rw [Int.cast_pow, norm_pow]; exact pow_le_one₀ (norm_nonneg _)
            ((norm_intCast_le_natAbs (σ d)).trans (by exact_mod_cast hσ d))
        · simp) (summable_geometric_of_lt_one (norm_nonneg q) hq)
    have hfn : Summable fun n ↦ ‖(tSignSum σ N n : 𝕜) * q ^ n‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
        rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_right
          ((norm_intCast_le_natAbs _).trans (by exact_mod_cast natAbs_tSignSum_le hσ N n))
          (pow_nonneg (norm_nonneg q) n)) hpart_dom
    rw [prod_range_succ]; refine (hasSum_antidiag ih hg_sum hfn hgn).congr_fun fun n ↦ ?_
    symm; rw [tSignSum_succ, Int.cast_sum, Finset.sum_mul]; refine sum_congr rfl fun ij hij ↦ ?_
    dsimp only [g]; rw [Int.cast_mul, ← mem_antidiagonal.mp hij, pow_add, mul_mul_mul_comm]
private lemma hasSum_sSignSum {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {σ : ℕ → ℤ} (hσ : ∀ d,
    (σ d).natAbs ≤ 1) {q L : 𝕜} (hq : ‖q‖ < 1) (hlim : Tendsto (fun N : ℕ ↦ ∏ m ∈ Finset.range N, (1
    - (σ (m + 1) : 𝕜) * q ^ (m + 1))⁻¹) atTop (𝓝 L)) : HasSum (fun n : ℕ ↦ (sSignSum σ n : 𝕜) * q ^
    n) L := by
  have hdom := summable_card_part (norm_nonneg q) hq
  have hbd : ∀ N n, ‖(tSignSum σ N n : 𝕜) * q ^ n‖ ≤ (Fintype.card n.Partition : ℝ) * ‖q‖ ^ n :=
    fun N n ↦ by
      rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_right
        ((norm_intCast_le_natAbs _).trans (by exact_mod_cast natAbs_tSignSum_le hσ N n))
        (pow_nonneg (norm_nonneg q) n)
  have hsum : Summable fun n : ℕ ↦ (sSignSum σ n : 𝕜) * q ^ n :=
    Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ by rw [← tSignSum_eq σ le_rfl]; exact hbd n n) hdom
  have htend := tendsto_tsum_of_dominated_convergence hdom (fun n ↦ tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_ge_atTop n] with N hN; rw [tSignSum_eq σ hN])
    (Eventually.of_forall hbd)
  exact (tendsto_nhds_unique htend
    (hlim.congr fun N ↦ ((hasSum_tSignSum hσ N hq).tsum_eq).symm)) ▸ hsum.hasSum
private def signBounded (j d : ℕ) : ℤ := if 2 ≤ d ∧ d ≤ j then 1 else 0
private def signGtOnes (k d : ℕ) : ℤ := if d = 1 then 0 else if d ≤ k then 1 else -1
private lemma natAbs_signBounded_le (j d : ℕ) : (signBounded j d).natAbs ≤ 1 := by
  unfold signBounded; split_ifs <;> decide
private lemma natAbs_signGtOnes_le (k d : ℕ) : (signGtOnes k d).natAbs ≤ 1 := by
  unfold signGtOnes; split_ifs <;> decide
private lemma prod_inv_eq {ι 𝕜 : Type*} [NormedField 𝕜] (s : Finset ι) (f : ι → 𝕜) : (∏ i ∈ s, (f
    i)⁻¹) = (∏ i ∈ s, f i)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [prod_insert ha, prod_insert ha, ih, mul_inv]
private lemma prod_signBounded_eq {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) {j N : ℕ}
    (hj : 1 ≤ j) (hjN : j ≤ N) : (∏ m ∈ Finset.range N, (1 - (signBounded j (m + 1) : 𝕜) *
      q ^ (m + 1))⁻¹) = (1 - q) / qPochhammer q q j := by
  have h1q : (1 : 𝕜) - q ≠ 0 := fun h ↦ lt_irrefl _ (by rwa [← sub_eq_zero.mp h, norm_one] at hq)
  rw [(Finset.prod_subset (Finset.range_mono hjN) fun m hm hmj ↦ by
    rw [mem_range] at hm hmj
    rw [show signBounded j (m + 1) = 0 by unfold signBounded; rw [ite_eq_right]; omega]; simp).symm]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj; rw [prod_range_succ']
  simp only [zero_add, show signBounded (r + 1) 1 = 0 by unfold signBounded; simp,
    Int.cast_zero, zero_mul, sub_zero, inv_one, mul_one]
  have hp : (∏ k ∈ Finset.range r, (1 - (signBounded (r + 1) (k + 1 + 1) : 𝕜) *
        q ^ (k + 1 + 1))⁻¹) = (∏ k ∈ Finset.range r, (1 - q ^ (k + 2)))⁻¹ := by
    rw [prod_inv_eq]; refine congrArg Inv.inv (prod_congr rfl fun k hk ↦ ?_); rw [mem_range] at hk
    rw [show signBounded (r + 1) (k + 1 + 1) = 1 by unfold signBounded; rw [ite_eq_left]; omega,
      Int.cast_one, one_mul]
  have hpoch : qPochhammer q q (r + 1) = (1 - q) * ∏ k ∈ Finset.range r, (1 - q ^ (k + 2)) := by
    rw [TauCeti.qPochhammer_def, prod_range_succ', pow_zero, mul_one, mul_comm _ (1 - q)]
    exact congrArg ((1 - q) * ·) (prod_congr rfl fun k _ ↦ by rw [← pow_succ'])
  rw [hp, hpoch]; field_simp [h1q]
private lemma hasSum_signBounded {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {j : ℕ} (hj : 1 ≤ j)
    {q : 𝕜} (hq : ‖q‖ < 1) : HasSum (fun m : ℕ ↦ (sSignSum (signBounded j) m : 𝕜) * q ^ m) ((1 - q)
    / qPochhammer q q j) :=
  hasSum_sSignSum (natAbs_signBounded_le j) hq <| tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_ge_atTop j] with N hN; exact (prod_signBounded_eq hq hj hN).symm
private lemma prod_signGtOnes_eq {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1
    ≤ k) (M : ℕ) : (∏ m ∈ Finset.range (k + M), (1 - (signGtOnes k (m + 1) : 𝕜) * q ^ (m + 1))⁻¹) =
    ((1 - q) / qPochhammer q q k) * (qPochhammer (-q ^ (k + 1)) q M)⁻¹ := by
  rw [Finset.prod_range_add]
  rw [show (∏ m ∈ Finset.range k, (1 - (signGtOnes k (m + 1) : 𝕜) * q ^ (m + 1))⁻¹) =
    ∏ m ∈ Finset.range k, (1 - (signBounded k (m + 1) : 𝕜) * q ^ (m + 1))⁻¹ from
      prod_congr rfl fun m hm ↦ by
        rw [mem_range] at hm; congr 3; unfold signGtOnes signBounded
        rcases eq_or_ne m 0 with rfl | _
        · simp
        · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left ⟨by omega, by omega⟩],
    prod_signBounded_eq hq hk le_rfl, TauCeti.qPochhammer_def, prod_inv_eq]
  refine congrArg _ (congrArg Inv.inv (prod_congr rfl fun x _ ↦ by
    rw [show signGtOnes k (k + x + 1) = -1 by
      unfold signGtOnes; rw [ite_eq_right (by omega), ite_eq_right (by omega)], Int.cast_neg,
      Int.cast_one, neg_one_mul, neg_mul, ← pow_add, show k + x + 1 = k + 1 + x by omega]))
private lemma hasSum_signGtOnes {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {k : ℕ} (hk : 1 ≤ k)
    {q : 𝕜} (hq : ‖q‖ < 1) : HasSum (fun m : ℕ ↦ (sSignSum (signGtOnes k) m : 𝕜) * q ^ m)
      (((1 - q) / qPochhammer q q k) * (qPochhammer (-q) q k / qPochhammerInf (-q) q)) := by
  have hqk : ‖-q ^ (k + 1)‖ < 1 := by
    rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
  have hne_tail := qPochhammerInf_ne_zero_of_norm_lt_one (a := -q ^ (k + 1)) hq hqk
  have hne_nq := qPochhammerInf_ne_zero_of_norm_lt_one (a := -q) hq (by simpa using hq)
  have hsplit := qPochhammerInf_eq_qPochhammer_mul hq (-q) k
  rw [show -q * q ^ k = -q ^ (k + 1) by rw [neg_mul, ← pow_succ']] at hsplit
  have hinv_eq : (qPochhammerInf (-q ^ (k + 1)) q)⁻¹ =
      qPochhammer (-q) q k / qPochhammerInf (-q) q := by
    rw [hsplit]; field_simp [hne_tail, left_ne_zero_of_mul (hsplit ▸ hne_nq)]
  refine hasSum_sSignSum (natAbs_signGtOnes_le k) hq ?_
  rw [← tendsto_add_atTop_iff_nat k, ← hinv_eq]
  exact (tendsto_const_nhds.mul ((TauCeti.tendsto_qPochhammer hq (-q ^ (k + 1))).inv₀
    hne_tail)).congr fun M ↦ by rw [add_comm M k, prod_signGtOnes_eq hq hk M]
private lemma coe_negOnePow_nat (j : ℕ) : (((j : ℤ).negOnePow : ℤˣ) : ℤ) = (-1 : ℤ) ^ j := by
  induction j with
  | zero => rfl
  | succ j ih => push_cast; rw [Int.negOnePow_add, Units.val_mul, ih, pow_succ]; rfl
private lemma pSign_signBounded {m : ℕ} (j : ℕ) (s : m.Partition) : pSign (signBounded j) s = if ∀ a
    ∈ s.parts, 2 ≤ a ∧ a ≤ j then 1 else 0 := by
  unfold pSign; induction s.parts using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih]; unfold signBounded
    by_cases ha : 2 ≤ a ∧ a ≤ j
    · by_cases ht : ∀ b ∈ t, 2 ≤ b ∧ b ≤ j
      · rw [ite_eq_left ha, ite_eq_left ht, one_mul, ite_eq_left]
        exact fun b hb ↦ (Multiset.mem_cons.mp hb).elim (· ▸ ha) (ht b)
      · rw [ite_eq_left ha, ite_eq_right ht, mul_zero, ite_eq_right]
        exact fun h ↦ ht fun b hb ↦ h b (Multiset.mem_cons_of_mem hb)
    · rw [ite_eq_right ha, zero_mul, ite_eq_right]
      exact fun h ↦ ha (h a (Multiset.mem_cons_self a t))
private lemma sum_crank_numOnes_zero (n : ℕ) : (∑ p ∈ Finset.univ.filter (fun p : n.Partition ↦
    numOnes p = 0), ((crank p).negOnePow : ℤ)) = (if n = 0 then 1 else 0) + ∑ j ∈ Icc 2 n, (-1 : ℤ)
    ^ j * sSignSum (signBounded j) (n - j) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [↓reduceIte, show Icc 2 0 = ∅ by decide, sum_empty, add_zero]
    rw [show (Finset.univ.filter fun p : (0 : ℕ).Partition ↦ numOnes p = 0) = Finset.univ by
      ext p; simp]; simp [Finset.univ_unique]
  · simp only [hn.ne', ↓reduceIte, zero_add]
    let S := Finset.univ.filter (fun p : n.Partition ↦ numOnes p = 0)
    have hmaps : ∀ p ∈ S, p.largestPart ∈ Icc 2 n := fun p hp ↦ by
      simp only [S, mem_filter, mem_univ, true_and, numOnes_eq_zero_iff] at hp
      have hmem := Nat.Partition.largestPart_mem_parts hn p
      have := Nat.Partition.largestPart_pos hn p
      have : p.largestPart ≠ 1 := fun h1 ↦ hp (h1 ▸ hmem)
      exact mem_Icc.mpr ⟨by omega, p.largestPart_le⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun p : n.Partition ↦ ((crank p).negOnePow : ℤ))]
    refine sum_congr rfl fun j hj ↦ ?_; rw [mem_Icc] at hj; have hj_pos : 0 < j := by omega
    rw [sum_congr rfl (g := fun _ ↦ (-1 : ℤ) ^ j) fun p hp ↦ by
      rw [mem_filter] at hp
      rw [crank_of_numOnes_eq_zero (mem_filter.mp hp.1).2, hp.2, coe_negOnePow_nat]]
    rw [sum_const, nsmul_eq_mul, mul_comm _ ((-1 : ℤ) ^ j), sSignSum]
    simp only [pSign_signBounded, Finset.sum_boole]; congr 2; symm
    have h1j : 1 * j ≤ n := (by omega); rw [show n - j = n - 1 * j by simp]
    refine Finset.card_bij (fun s _ ↦ addCopies hj_pos h1j s) ?_ ?_ ?_
    · intro s hs; simp only [mem_filter, mem_univ, true_and] at hs
      simp only [S, mem_filter, mem_univ, true_and, numOnes_eq_zero_iff,
        Nat.Partition.largestPart_eq_iff hj_pos, addCopies_parts, Multiset.replicate_one]
      refine ⟨fun h1 ↦ (mem_add.mp h1).elim (fun h1s ↦ by have := (hs 1 h1s).1; omega)
        (fun h1j' ↦ by have := Multiset.mem_singleton.mp h1j'; omega),
        mem_add.mpr (Or.inr (Multiset.mem_singleton_self j)),
        fun a ha ↦ (mem_add.mp ha).elim (fun h ↦ (hs a h).2)
          fun h ↦ (Multiset.mem_singleton.mp h).le⟩
    · exact fun _ _ _ _ h ↦ addCopies_inj h
    · intro p hp; simp only [S, mem_filter, mem_univ, true_and] at hp
      obtain ⟨hp0, hpj⟩ := hp; rw [numOnes_eq_zero_iff] at hp0
      obtain ⟨hj_mem, hj_max⟩ := (Nat.Partition.largestPart_eq_iff hj_pos).mp hpj
      have hle : replicate 1 j ≤ p.parts :=
        Multiset.le_count_iff_replicate_le.mp (Nat.succ_le_of_lt (Multiset.count_pos.mpr hj_mem))
      refine ⟨subCopies p hle, mem_filter.mpr ⟨mem_univ _, fun a ha ↦ ?_⟩,
        Nat.Partition.ext (sub_add_cancel hle)⟩
      have hap := mem_of_le (sub_le_self ..) ha; have := p.parts_pos hap
      have : a ≠ 1 := fun h1 ↦ hp0 (h1 ▸ hap); exact ⟨by omega, hj_max a hap⟩
private lemma pSign_signGtOnes {m : ℕ} {r : m.Partition} (hr : numOnes r = 0) (k : ℕ) : pSign
    (signGtOnes k) r = (-1 : ℤ) ^ (r.parts.filter (k < ·)).card := by
  have h1 : 1 ∉ r.parts := numOnes_eq_zero_iff.mp hr
  unfold pSign; revert h1; induction r.parts using Multiset.induction_on with
  | empty => intro _; simp
  | cons a s ih =>
    intro h1; have ha1 : a ≠ 1 := fun h ↦ h1 (h ▸ Multiset.mem_cons_self a s)
    rw [Multiset.map_cons, Multiset.prod_cons, ih (fun h ↦ h1 (Multiset.mem_cons_of_mem h)),
      Multiset.filter_cons]; unfold signGtOnes; rw [ite_eq_right ha1]; by_cases hak : a ≤ k
    · rw [ite_eq_left hak, ite_eq_right (not_lt_of_ge hak), zero_add, one_mul]
    · rw [ite_eq_right hak, ite_eq_left (lt_of_not_ge hak), Multiset.singleton_add,
        Multiset.card_cons, pow_succ']
private lemma sum_crank_numOnes_pos (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) : (∑ p ∈
    Finset.univ.filter (fun p : n.Partition ↦ numOnes p = k), ((crank p).negOnePow : ℤ)) = (-1 : ℤ)
    ^ k * sSignSum (signGtOnes k) (n - k) := by
  rw [show sSignSum (signGtOnes k) (n - k) = ∑ r ∈ Finset.univ.filter
      (fun r : (n - k).Partition ↦ numOnes r = 0), pSign (signGtOnes k) r from
    (Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr ↦ by
      simp only [mem_filter, mem_univ, true_and, numOnes_eq_zero_iff, not_not] at hr
      exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨1, hr, by unfold signGtOnes; simp⟩)).symm,
    Finset.mul_sum]; symm
  have hk1n : k * 1 ≤ n := by omega
  have hsub_eq : n - k * 1 = n - k := by rw [mul_one]
  rw [← hsub_eq]
  refine sum_bij (fun r _ ↦ addCopies Nat.one_pos hk1n r) ?_ ?_ ?_ ?_
  · intro r hr; refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [numOnes_def, addCopies_parts, count_add, ← numOnes_def, (mem_filter.mp hr).2, zero_add,
      count_replicate_self]
  · exact fun _ _ _ _ h ↦ addCopies_inj h
  · intro p hp; have hpk : p.parts.count 1 = k := (mem_filter.mp hp).2
    have hle : replicate k 1 ≤ p.parts := hpk ▸ Multiset.le_count_iff_replicate_le.mp le_rfl
    refine ⟨subCopies p hle, mem_filter.mpr ⟨mem_univ _, ?_⟩,
      Nat.Partition.ext (sub_add_cancel hle)⟩
    rw [numOnes_def, subCopies_parts, Multiset.count_sub, hpk, count_replicate_self, Nat.sub_self]
  · intro r hr; have hr0 := (mem_filter.mp hr).2
    have hp_ones : numOnes (addCopies Nat.one_pos hk1n r) = k := by
      rw [numOnes_def, addCopies_parts, count_add, ← numOnes_def, hr0, zero_add,
        count_replicate_self]
    have hrep0 : (replicate k 1).filter (k < ·) = 0 :=
      Multiset.filter_eq_nil.mpr fun a ha ↦ by rw [(mem_replicate.mp ha).2]; omega
    have hp_gt : numPartsGtOnes (addCopies Nat.one_pos hk1n r) = (r.parts.filter (k < ·)).card := by
      rw [numPartsGtOnes_def, hp_ones, addCopies_parts, Multiset.filter_add, hrep0, add_zero]
    rw [crank_of_numOnes_pos (by omega : 0 < numOnes (addCopies Nat.one_pos hk1n r)), hp_ones,
      hp_gt, pSign_signGtOnes hr0 k, sub_eq_add_neg, Int.negOnePow_add, Units.val_mul,
      Int.negOnePow_neg, coe_negOnePow_nat, coe_negOnePow_nat, mul_comm]
private theorem crankParityDiff_decomp (n : ℕ) : crankParityDiff n = (if n = 0 then 1 else 0) + (∑ j
    ∈ Icc 2 n, (-1 : ℤ) ^ j * sSignSum (signBounded j) (n - j)) + (∑ k ∈ Icc 1 n, (-1 : ℤ) ^ k *
    sSignSum (signGtOnes k) (n - k)) := by
  rw [crankParityDiff_eq_sum]
  have hmaps : ∀ p ∈ (Finset.univ : Finset n.Partition), numOnes p ∈ Finset.range (n + 1) :=
    fun p _ ↦ by
      rw [mem_range, numOnes_def]
      have hle := count_mul_le_sum (s := p.parts) 1; rw [mul_one, p.parts_sum] at hle; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun p : n.Partition ↦ ((crank p).negOnePow : ℤ)),
    Finset.sum_range_succ', add_comm _ (∑ p ∈ _, _), sum_crank_numOnes_zero n]; congr 1
  rw [show Icc 1 n = (Finset.range n).map ⟨Nat.succ, Nat.succ_injective⟩ by
    ext x; simp only [mem_Icc, Finset.mem_map, mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun hx ↦ ⟨x - 1, by omega, by omega⟩, fun ⟨_, _, _⟩ ↦ by omega⟩, Finset.sum_map]
  exact sum_congr rfl fun m hm ↦ sum_crank_numOnes_pos n (m + 1) (Nat.succ_pos m)
    (by rw [mem_range] at hm; omega)
/-! #### Analytic Andrews--Garvan crank parity generating function -/
/-- Summability of $\sum_{n=0}^\infty C(n) q^n$ on $\lVert q \rVert < 1$. -/
theorem summable_crankParityDiff {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ <
    1) : Summable fun n : ℕ ↦ (crankParityDiff n : 𝕜) * q ^ n := by
  refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_card_part (norm_nonneg q) hq)
  rw [norm_mul, norm_pow]
  have habs : (crankParityDiff n).natAbs ≤ Fintype.card n.Partition := by
    rw [crankParityDiff_def, ← evenCrankCount_add_oddCrankCount n]; omega
  exact mul_le_mul_of_nonneg_right ((norm_intCast_le_natAbs _).trans (by exact_mod_cast habs))
    (pow_nonneg (norm_nonneg q) n)
private lemma hasSum_shifted_series {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {a : ℕ → ℕ → ℤ}
    (ha : ∀ j m, (a j m).natAbs ≤ Fintype.card m.Partition) (j₀ : ℕ) {q : 𝕜} (hq : ‖q‖ < 1)
    {g : ℕ → 𝕜} {L : 𝕜} (hcol : ∀ j, j₀ ≤ j → HasSum (fun m : ℕ ↦ (a j m : 𝕜) * q ^ m) (g j))
    (hg : HasSum (fun j : ℕ ↦ (-q) ^ j * g j) L) :
    HasSum (fun n : ℕ ↦ ((∑ j ∈ Icc j₀ n, (-1 : ℤ) ^ j * a j (n - j) : ℤ) : 𝕜) * q ^ n)
      (L - ∑ j ∈ Finset.range j₀, (-q) ^ j * g j) := by
  let G : ℕ → ℕ → 𝕜 := fun n j ↦
    if j₀ ≤ j ∧ j ≤ n then ((-1 : 𝕜) ^ j * (a j (n - j) : 𝕜)) * q ^ n else 0
  let φ : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1 + p.2, p.1)
  have hφ : Function.Injective φ := fun _ _ h ↦
    by obtain ⟨h1, h2⟩ := Prod.mk.inj h; exact Prod.ext h2 (by omega)
  have hG_norm : Summable (Function.uncurry fun n j ↦ ‖G n j‖) := by
    let F : ℕ × ℕ → ℝ := Function.uncurry fun n j ↦ ‖G n j‖
    have hsupp : ∀ x ∉ Set.range φ, F x = 0 := fun x hx ↦ by
      dsimp only [F, G, Function.uncurry]
      rw [ite_eq_right fun h ↦ hx ⟨(x.2, x.1 - x.2), Prod.ext (Nat.add_sub_of_le h.2) rfl⟩,
        norm_zero]
    change Summable F; rw [← hφ.summable_iff hsupp]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_of_nonneg
        (summable_card_part (norm_nonneg q) hq) (fun _ ↦ pow_nonneg (norm_nonneg q) _)
        (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (norm_nonneg q) _)))
    dsimp only [Function.comp_apply, F, G, φ, Function.uncurry]; split_ifs
    · rw [Nat.add_sub_cancel_left, pow_add, norm_mul, norm_mul, norm_pow (-1 : 𝕜), norm_neg,
        norm_one, one_pow, one_mul, norm_mul, norm_pow, norm_pow, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        ((norm_intCast_le_natAbs _).trans (by exact_mod_cast ha p.1 p.2))
        (pow_nonneg (norm_nonneg q) _)) (pow_nonneg (norm_nonneg q) _)
    · rw [norm_zero]; positivity
  have hG_val : Summable (Function.uncurry G) := Summable.of_norm (hG_norm.congr fun _ ↦ rfl)
  obtain ⟨hrow_n, hsum_n⟩ := (summable_prod_of_nonneg
    (f := Function.uncurry fun n j ↦ ‖G n j‖) (fun _ ↦ norm_nonneg _)).mp hG_norm
  have hrow_sum : Summable fun n : ℕ ↦ ∑' j : ℕ, G n j :=
    Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ norm_tsum_le_tsum_norm (hrow_n n)) hsum_n
  have hcol_eq : ∀ j : ℕ, (∑' n : ℕ, G n j) = if j₀ ≤ j then (-q) ^ j * g j else 0 := fun j ↦ by
    by_cases hj : j₀ ≤ j
    · rw [ite_eq_left hj]
      exact (((add_right_injective j).hasSum_iff fun n hn ↦
        ite_eq_right fun h ↦ hn ⟨n - j, Nat.add_sub_of_le h.2⟩).mp
        (((hcol j hj).mul_left ((-q) ^ j)).congr_fun fun m ↦ by
          dsimp only [Function.comp_apply, G]; rw [ite_eq_left ⟨hj, Nat.le_add_right j m⟩,
            Nat.add_sub_cancel_left, pow_add, neg_eq_neg_one_mul, mul_pow]; ring)).tsum_eq
    · rw [ite_eq_right hj]; simp [show ∀ n, G n j = 0 from fun _ ↦ ite_eq_right fun h ↦ hj h.1]
  have hsum_j : (∑' j : ℕ, ∑' n : ℕ, G n j) = L - ∑ j ∈ Finset.range j₀, (-q) ^ j * g j := by
    rw [tsum_congr hcol_eq]
    exact (((add_left_injective j₀).hasSum_iff fun j hj ↦ by
      simp [show ¬ j₀ ≤ j from fun hle ↦ hj ⟨j - j₀, Nat.sub_add_cancel hle⟩]).mp
      (((hasSum_nat_add_iff' j₀).mpr hg).congr_fun fun m ↦ by
        dsimp only [Function.comp_apply]; rw [ite_eq_left (Nat.le_add_left j₀ m)])).tsum_eq
  refine (hsum_j ▸ hG_val.tsum_comm ▸ hrow_sum.hasSum).congr_fun fun n ↦ ?_
  rw [tsum_eq_sum (s := Icc j₀ n), Int.cast_sum, Finset.sum_mul]
  · refine sum_congr rfl fun j hj ↦ ?_; rw [mem_Icc] at hj; dsimp only [G]
    rw [ite_eq_left hj, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  · intro j hj; rw [mem_Icc] at hj; exact ite_eq_right hj
/-- Analytic Andrews--Garvan crank parity generating function over any complete normed field `𝕜`:
$\sum_{n=0}^\infty C(n) q^n = 2q + (q; q)_\infty / (-q; q)_\infty^2$ ($\lVert q \rVert < 1$). -/
theorem hasSum_crankParityDiff_normedField {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq
    : ‖q‖ < 1) : HasSum (fun n : ℕ ↦ (crankParityDiff n : 𝕜) * q ^ n) (2 * q + qPochhammerInf q q /
    qPochhammerInf (-q) q ^ 2) := by
  have hnq : ‖-q‖ < 1 := (by simpa only [norm_neg] using hq)
  have h1q : (1 : 𝕜) - q ≠ 0 := fun h ↦ lt_irrefl _ (by rwa [← sub_eq_zero.mp h, norm_one] at hq)
  have hnq_inf := qPochhammerInf_ne_zero_of_norm_lt_one (a := -q) hq hnq
  have hs0 : HasSum (fun n : ℕ ↦ ((if n = 0 then (1 : ℤ) else 0 : ℤ) : 𝕜) * q ^ n) 1 :=
    (hasSum_ite_eq 0 (1 : 𝕜)).congr_fun fun n ↦ by by_cases hn : n = 0 <;> simp [hn]
  have heuler : HasSum (fun j : ℕ ↦ (-q) ^ j * ((1 - q) / qPochhammer q q j))
      ((1 - q) / qPochhammerInf (-q) q) := by
    simpa only [mul_one_div] using ((QCalculus.hasSum_inv_qPochhammer_mul_pow hq hnq).mul_left
      (1 - q)).congr_fun fun _ ↦ by ring
  have hs1 := hasSum_shifted_series (fun j m ↦ natAbs_sSignSum_le (natAbs_signBounded_le j) m) 2
    hq (fun _ hj ↦ hasSum_signBounded (by omega) hq) heuler
  have hqbin : HasSum (fun k : ℕ ↦ (-q) ^ k * (((1 - q) / qPochhammer q q k) *
        (qPochhammer (-q) q k / qPochhammerInf (-q) q)))
      (qPochhammerInf q q / qPochhammerInf (-q) q ^ 2) := by
    convert ((QCalculus.hasSum_qBinomial (-q) hq hnq).mul_left
      ((1 - q) / qPochhammerInf (-q) q)).congr_fun (fun _ ↦ ?_) using 1
    · have hq1 := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q 1
      rw [TauCeti.qPochhammer_one, pow_one] at hq1; rw [neg_mul_neg, hq1]; field_simp [hnq_inf]
    · simp only [div_eq_mul_inv]; ring
  have hs2 := hasSum_shifted_series (fun k m ↦ natAbs_sSignSum_le (natAbs_signGtOnes_le k) m) 1 hq
    (fun _ hk ↦ hasSum_signGtOnes hk hq) hqbin
  convert ((hs0.add hs1).add hs2).congr_fun (fun n ↦ ?_) using 1
  · rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_one]
    simp only [pow_zero, TauCeti.qPochhammer_zero, div_one, one_mul, pow_one,
      TauCeti.qPochhammer_one]; field_simp [h1q, hnq_inf]; ring
  · rw [crankParityDiff_decomp n]; push_cast; ring
/-- Complex analytic Andrews--Garvan crank parity generating function (`HasSum` form). -/
theorem hasSum_crankParityDiff {q : ℂ} (hq : ‖q‖ < 1) : HasSum (fun n : ℕ ↦ (crankParityDiff n : ℂ)
    * q ^ n) (2 * q + qPochhammerInf q q / qPochhammerInf (-q) q ^ 2) :=
    hasSum_crankParityDiff_normedField hq
/-- Complex analytic Andrews--Garvan crank parity generating function (`tsum` form). -/
theorem tsum_crankParityDiff {q : ℂ} (hq : ‖q‖ < 1) : (∑' n : ℕ, (crankParityDiff n : ℂ) * q ^ n) =
    2 * q + qPochhammerInf q q / qPochhammerInf (-q) q ^ 2 := (hasSum_crankParityDiff hq).tsum_eq
/-! ### Part 3: Sequence $a(n)$, Generating Function, and Formal Crank Bridge -/
/-- Color multiplicity weight assigning `3` colors to odd part sizes and `1` to even part sizes. -/
@[expose] def oddThreeColorWeight : ℕ → ℕ := fun k ↦ if k % 2 = 1 then 3 else 1
theorem oddThreeColorWeight_def (k : ℕ) : oddThreeColorWeight k = if k % 2 = 1 then 3 else 1 := rfl
theorem hasPolyWeightGrowth_oddThreeColorWeight : HasPolyWeightGrowth oddThreeColorWeight :=
  (Combinatorics.hasPolyWeightGrowth_const 3).mono fun _ _ ↦ by
    unfold oddThreeColorWeight; split_ifs <;> omega
/-- Sequence $a(n) \in \mathbb{N}$ of `arXiv:2505.19991v1`. -/
noncomputable def seqANat (n : ℕ) : ℕ := weightedPartitionCount oddThreeColorWeight n
theorem seqANat_def (n : ℕ) : seqANat n = weightedPartitionCount oddThreeColorWeight n := by rfl
@[simp, grind =] theorem seqANat_zero : seqANat 0 = 1 := Combinatorics.weightedPartitionCount_zero
    oddThreeColorWeight
@[simp, grind =] theorem seqANat_one : seqANat 1 = 3 := by
  rw [seqANat_def, Combinatorics.weightedPartitionCount_one]; rfl
theorem seqANat_two : seqANat 2 = 7 := by
  rw [seqANat_def, ← Combinatorics.weightedPartitionCompute_eq]; decide
@[simp, grind =] theorem seqANat_three : seqANat 3 = 16 := by
  rw [seqANat_def, ← Combinatorics.weightedPartitionCompute_eq]; decide
/-- Zero-extended integer sequence $a : \mathbb{Z} \to \mathbb{Z}$. -/
noncomputable def seqA (m : ℤ) : ℤ := if 0 ≤ m then (seqANat m.toNat : ℤ) else 0
theorem seqA_def (m : ℤ) : seqA m = if 0 ≤ m then (seqANat m.toNat : ℤ) else 0 := by rfl
@[simp, grind =] theorem seqA_natCast (n : ℕ) : seqA (n : ℤ) = (seqANat n : ℤ) := by simp [seqA_def]
theorem seqA_of_nonneg {m : ℤ} (hm : 0 ≤ m) : seqA m = (seqANat m.toNat : ℤ) := ite_eq_left hm
@[simp, grind =] theorem seqA_of_neg {m : ℤ} (hm : m < 0) : seqA m = 0 := ite_eq_right (not_le_of_gt
    hm)
@[simp, grind =] theorem seqA_zero : seqA 0 = 1 := by simp [seqA_def]
theorem seqA_three : seqA 3 = 16 := by simpa using seqA_natCast 3
/-- Formal generating series $\sum_{n=0}^\infty a(n) X^n \in R\llbracket X \rrbracket$. -/
noncomputable def seqASeries (R : Type*) [CommRing R] : R⟦X⟧ := PowerSeries.mk fun n ↦ (seqANat n :
    R)
theorem seqASeries_def (R : Type*) [CommRing R] : seqASeries R = PowerSeries.mk fun n ↦ (seqANat
    n : R) := by rfl
theorem seqASeries_eq_weightedPartitionSeries (R : Type*) [CommRing R] : seqASeries R =
    weightedPartitionSeries R oddThreeColorWeight := by rfl
@[simp, grind =] theorem coeff_seqASeries (R : Type*) [CommRing R] (n : ℕ) : coeff n (seqASeries R)
    = (seqANat n : R) := coeff_mk n _
@[simp, grind =] theorem constantCoeff_seqASeries (R : Type*) [CommRing R] : constantCoeff
    (seqASeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_seqASeries, seqANat_zero, Nat.cast_one]
theorem isUnit_seqASeries (R : Type*) [CommRing R] : IsUnit (seqASeries R) :=
  PowerSeries.isUnit_weightedPartitionSeries R oddThreeColorWeight
theorem map_seqASeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (seqASeries R) = seqASeries S := by ext n; simp
private def oddIndWeight : ℕ → ℕ := fun k ↦ if k % 2 = 1 then 1 else 0
private lemma dvd_pow_sub_one {R : Type*} [CommRing R] {A u : R} (h : A ∣ u - 1) (e : ℕ) : A ∣ u ^ e
    - 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ', show u * u ^ e - 1 = (u ^ e - 1) * u + (u - 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left ih u) h
private lemma wps_oddInd_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    weightedPartitionSeries R oddIndWeight = ∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (k + 1)) := by
  set P_odd := ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))
  have hunit_odd : IsUnit P_odd := IsUnit.of_mul_eq_one _ (by
    rw [mul_comm]; exact PowerSeries.tprod_one_add_succ_mul_tprod_one_sub_odd (R := R))
  refine hunit_odd.mul_right_cancel ?_
  rw [PowerSeries.tprod_one_add_succ_mul_tprod_one_sub_odd]
  have hf_dvd : ∀ d, ∃ B, ∀ i, B ≤ i →
      (X : R⟦X⟧) ^ (d + 1) ∣ (1 - (X : R⟦X⟧) ^ (i + 1)) ^ oddIndWeight (i + 1) - 1 := fun d ↦
    ⟨d + 1, fun i hi ↦ dvd_pow_sub_one
      (by rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow _ (by omega))) _⟩
  have hsplit := tprod_eq_prod_range_tprod_mul_add (R := R) (NeZero.ne 2) hf_dvd
  rw [prod_range_succ, Finset.prod_range_one,
    show (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 0 + 1)) ^ oddIndWeight (2 * n + 0 + 1)) = P_odd from
      tprod_congr fun n ↦ by
        rw [show oddIndWeight (2 * n + 1) = 1 by
          unfold oddIndWeight; rw [ite_eq_left]; omega]; simp,
    show (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1 + 1)) ^ oddIndWeight (2 * n + 1 + 1)) = 1 by
      refine (tprod_congr fun n ↦ ?_).trans tprod_one
      rw [show oddIndWeight (2 * n + 2) = 0 by unfold oddIndWeight; rw [ite_eq_right]; omega]; simp,
    mul_one] at hsplit
  rw [← hsplit, PowerSeries.weightedPartitionSeries_eq_tprod, tprod_mul_tprod]
  · refine (tprod_congr fun i : ℕ ↦ ?_).trans tprod_one
    rw [← PowerSeries.val_oneSubXPowUnit (R := R) (i + 1) i.succ_ne_zero,
      ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow, inv_mul_cancel, one_pow,
      Units.val_one]
  · exact fun d ↦ ⟨d + 1, fun i hi ↦ (pow_dvd_pow _ (by omega : d + 1 ≤ i + 1)).trans (by
      simpa only [zpow_natCast] using PowerSeries.X_pow_dvd_oneSubXPowUnit_inv_zpow_sub_one
        (R := R) (i + 1) i.succ_ne_zero (oddIndWeight (i + 1) : ℤ))⟩
  · exact hf_dvd
/-- Formal identity $A(X) (X; X)_\infty = \bigl(\prod_{k=0}^\infty (1 + X^{k+1})\bigr)^2$. -/
theorem seqASeries_mul_pentagonalSeries (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    seqASeries R * pentagonalSeries R = (∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (k + 1))) ^ 2 := by
  have hw : oddThreeColorWeight = fun k ↦ (1 : ℕ) + (oddIndWeight k + oddIndWeight k) := by
    funext k; unfold oddThreeColorWeight oddIndWeight; split_ifs <;> rfl
  rw [seqASeries_eq_weightedPartitionSeries, hw, weightedPartitionSeries_add,
    weightedPartitionSeries_add, PowerSeries.weightedPartitionSeries_const_one,
    wps_oddInd_eq_tprod, ← sq, mul_right_comm, mul_comm (Nat.Partition.partitionSeries R),
    Nat.Partition.pentagonalSeries_mul_partitionSeries, one_mul]
/-- Formal generating-function identity $A(X) (X; X)_\infty^3 = (X^2; X^2)_\infty^2$. -/
theorem seqASeries_mul_pentagonalSeries_cube (R : Type*) [CommRing R] :
    seqASeries R * pentagonalSeries R ^ 3 = expand 2 (by decide) (pentagonalSeries R) ^ 2 := by
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  rw [show seqASeries R * pentagonalSeries R ^ 3 = (seqASeries R * pentagonalSeries R) *
    pentagonalSeries R ^ 2 by ring, seqASeries_mul_pentagonalSeries, ← mul_pow,
    tprod_one_add_succ_mul_pentagonalSeries]
/-- `qPochInf` form of `seqASeries_mul_pentagonalSeries_cube` over any commutative ring `R`. -/
theorem seqASeries_mul_qPochInf_one_cube (R : Type*) [CommRing R] :
    seqASeries R * qPochInf R 1 ^ 3 = qPochInf R 2 ^ 2 := by
  rw [qPochInf_one]; exact seqASeries_mul_pentagonalSeries_cube R
/-- Explicit solved formula for `seqASeries R` via `PowerSeries.invOfUnit`. -/
theorem seqASeries_eq (R : Type*) [CommRing R] : seqASeries R = qPochInf R 2 ^ 2 * invOfUnit
    (pentagonalSeries R ^ 3) 1 := by
  have hmul := congrArg (· * invOfUnit (pentagonalSeries R ^ 3) 1)
    (seqASeries_mul_pentagonalSeries_cube R)
  rw [mul_assoc, mul_invOfUnit _ 1 (by simp), mul_one, ← qPochInf_def R 2 (by decide)] at hmul
  exact hmul

/-! #### Analytic evaluation bridge and formal crank parity identities -/
private noncomputable def kEval (𝕜 : Type*) [NormedField 𝕜] (f : ℤ⟦X⟧) (q : 𝕜) (n : ℕ) : 𝕜 :=
    ((coeff n f : ℤ) : 𝕜) * q ^ n
private lemma kEval_mul {𝕜 : Type*} [NormedField 𝕜] (f g : ℤ⟦X⟧) (q : 𝕜) (n : ℕ) : kEval 𝕜 (f * g) q
    n = ∑ kl ∈ antidiagonal n, kEval 𝕜 f q kl.1 * kEval 𝕜 g q kl.2 := by
  dsimp only [kEval]; rw [PowerSeries.coeff_mul, Int.cast_sum, Finset.sum_mul]
  refine sum_congr rfl fun kl hkl ↦ ?_
  rw [Int.cast_mul, ← mem_antidiagonal.mp hkl, pow_add]; ring
private lemma kEval_prod {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {f g : ℤ⟦X⟧} {q A B : 𝕜} (hf
    : Summable (fun n ↦ ‖kEval 𝕜 f q n‖) ∧ (∑' n, kEval 𝕜 f q n) = A) (hg : Summable (fun n ↦ ‖kEval
    𝕜 g q n‖) ∧ (∑' n, kEval 𝕜 g q n) = B) : Summable (fun n ↦ ‖kEval 𝕜 (f * g) q n‖) ∧ (∑' n, kEval
    𝕜 (f * g) q n) = A * B := ⟨(summable_norm_sum_mul_antidiagonal_of_summable_norm hf.1 hg.1).congr
    fun _ ↦ by rw [kEval_mul], (tsum_congr (kEval_mul f g q)).trans <|
    (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf.1 hg.1).symm.trans <|
        by rw [hf.2, hg.2]⟩
private lemma kEval_sub {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {f g : ℤ⟦X⟧} {q A B : 𝕜} (hf :
    Summable (fun n ↦ ‖kEval 𝕜 f q n‖) ∧ (∑' n, kEval 𝕜 f q n) = A) (hg : Summable (fun n ↦ ‖kEval 𝕜
    g q n‖) ∧ (∑' n, kEval 𝕜 g q n) = B) : Summable (fun n ↦ ‖kEval 𝕜 (f - g) q n‖) ∧ (∑' n, kEval 𝕜
    (f - g) q n) = A - B := by
  have hsub : ∀ n, kEval 𝕜 (f - g) q n = kEval 𝕜 f q n - kEval 𝕜 g q n := fun n ↦ by
    dsimp only [kEval]; rw [map_sub, Int.cast_sub, sub_mul]
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hf.1.add hg.1),
    (tsum_congr hsub).trans ((hf.1.of_norm.tsum_sub hg.1.of_norm).trans (by rw [hf.2, hg.2]))⟩
  rw [hsub]; exact norm_sub_le _ _
private lemma kEval_pent {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun n ↦ ‖kEval 𝕜 (pentagonalSeries ℤ) q n‖) ∧ (∑' n, kEval 𝕜 (pentagonalSeries ℤ) q n)
    = qPochhammerInf q q := by
  have hn : Summable fun n ↦ ‖kEval 𝕜 (pentagonalSeries ℤ) q n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
      dsimp only [kEval]; rw [norm_mul, norm_pow]
      refine mul_le_of_le_one_left (pow_nonneg (norm_nonneg q) n) ?_
      by_cases hm : n ∈ Set.range pentagonal
      · obtain ⟨k, rfl⟩ := hm
        rw [coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow, Int.cast_pow,
          Int.cast_neg, Int.cast_one, norm_pow, norm_neg, norm_one, one_pow]
      · rw [coeff_pentagonalSeries_eq_zero ℤ hm, Int.cast_zero, norm_zero]
        exact zero_le_one) (summable_geometric_of_lt_one (norm_nonneg q) hq)
  have h0 : ∀ n, n ∉ Set.range pentagonal → kEval 𝕜 (pentagonalSeries ℤ) q n = 0 := fun n hm ↦ by
    dsimp only [kEval]; rw [coeff_pentagonalSeries_eq_zero ℤ hm]; simp
  refine ⟨hn, ?_⟩
  rw [← QCalculus.tsum_pentagonal_eq_qPochhammerInf hq,
    ← ((pentagonal_injective.hasSum_iff h0).mpr hn.of_norm.hasSum).tsum_eq]
  refine tsum_congr fun k ↦ ?_; dsimp only [Function.comp_def, kEval]
  rw [coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow, Int.cast_pow,
    Int.cast_neg, Int.cast_one]
  have hsign : (-1 : 𝕜) ^ k = (-1 : 𝕜) ^ k.natAbs := by
    cases k with
    | ofNat m => simp
    | negSucc m =>
      rw [show (Int.negSucc m).natAbs = m + 1 from rfl, Int.negSucc_eq, zpow_neg, ← Nat.cast_succ,
        zpow_natCast, ← inv_pow, inv_neg, inv_one]
  rw [hsign, ← natCast_pentagonal k, zpow_natCast]
private lemma kEval_exp2 {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun n ↦ ‖kEval 𝕜 (qPochInf ℤ 2) q n‖) ∧ (∑' n, kEval 𝕜 (qPochInf ℤ 2) q n) =
    qPochhammerInf (q ^ 2) (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero)
  obtain ⟨hn2, hts2⟩ := kEval_pent hq2
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) := mul_right_injective₀ two_ne_zero
  have hsupp_n : ∀ n ∉ Set.range (fun m : ℕ ↦ 2 * m), ‖kEval 𝕜 (qPochInf ℤ 2) q n‖ = 0 :=
    fun n hn ↦ by
      have hndvd : ¬ 2 ∣ n := fun ⟨m, hm⟩ ↦ hn ⟨m, hm.symm⟩
      dsimp only [kEval]; rw [qPochInf_def, coeff_expand_of_not_dvd 2 (by decide) _ hndvd]; simp
  have hn : Summable fun n ↦ ‖kEval 𝕜 (qPochInf ℤ 2) q n‖ :=
    (hinj.summable_iff hsupp_n).mp <| hn2.congr fun m ↦ by
      dsimp only [Function.comp_apply, kEval]; rw [qPochInf_def, coeff_expand_mul, pow_mul]
  refine ⟨hn, ?_⟩
  rw [← hts2, ← ((hinj.hasSum_iff fun n hn' ↦
    norm_eq_zero.mp (hsupp_n n hn')).mpr hn.of_norm.hasSum).tsum_eq]
  exact tsum_congr fun m ↦ by
    dsimp only [Function.comp_apply, kEval]; rw [qPochInf_def, coeff_expand_mul, pow_mul]
/-- Summability of $\sum_{n=0}^\infty a(n) q^n$ on $\lVert q \rVert < 1$. -/
theorem summable_seqANat {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (seqANat n : 𝕜) * q ^ n :=
  Combinatorics.summable_weightedPartitionCount_mul_pow hasPolyWeightGrowth_oddThreeColorWeight hq
/-- Analytic generating function of $a(n)$ over any complete normed field `𝕜`: for
$\lVert q \rVert < 1$, $\sum_{n=0}^\infty a(n) q^n = \frac{(-q; q)_\infty^2}{(q; q)_\infty}$. -/
theorem hasSum_seqANat_normedField {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ <
    1) : HasSum (fun n : ℕ ↦ (seqANat n : 𝕜) * q ^ n) (qPochhammerInf (-q) q ^ 2 / qPochhammerInf q
    q) := by
  have hq_ne := qPochhammerInf_ne_zero_of_norm_lt_one (a := q) hq hq
  have ha_norm : Summable fun n ↦ ‖kEval 𝕜 (seqASeries ℤ) q n‖ :=
    (Combinatorics.summable_norm_weightedPartitionCount_mul_pow
      hasPolyWeightGrowth_oddThreeColorWeight hq).congr fun n ↦ by
      dsimp only [kEval]; rw [coeff_seqASeries, Int.cast_natCast]; rfl
  have hA : Summable (fun n ↦ ‖kEval 𝕜 (seqASeries ℤ) q n‖) ∧
      (∑' n, kEval 𝕜 (seqASeries ℤ) q n) = ∑' n : ℕ, (seqANat n : 𝕜) * q ^ n :=
    ⟨ha_norm, tsum_congr fun n ↦ by dsimp only [kEval]; rw [coeff_seqASeries, Int.cast_natCast]⟩
  have hP3 : Summable (fun n ↦ ‖kEval 𝕜 (pentagonalSeries ℤ ^ 3) q n‖) ∧
      (∑' n, kEval 𝕜 (pentagonalSeries ℤ ^ 3) q n) = qPochhammerInf q q ^ 3 := by
    simpa only [show pentagonalSeries ℤ ^ 3 = pentagonalSeries ℤ * (pentagonalSeries ℤ *
        pentagonalSeries ℤ) by ring, show qPochhammerInf q q ^ 3 = qPochhammerInf q q *
        (qPochhammerInf q q * qPochhammerInf q q) by ring] using
      kEval_prod (kEval_pent hq) (kEval_prod (kEval_pent hq) (kEval_pent hq))
  have hE2 : Summable (fun n ↦ ‖kEval 𝕜 (qPochInf ℤ 2 ^ 2) q n‖) ∧
      (∑' n, kEval 𝕜 (qPochInf ℤ 2 ^ 2) q n) = qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 := by
    simpa only [sq] using kEval_prod (kEval_exp2 hq) (kEval_exp2 hq)
  have hLHS := (kEval_prod hA hP3).2
  rw [seqASeries_mul_pentagonalSeries_cube ℤ, ← qPochInf_def ℤ 2 (by decide), hE2.2,
    QSeries.qPochhammerInf_sq_eq_mul_neg hq] at hLHS
  have hval : (∑' n : ℕ, (seqANat n : 𝕜) * q ^ n) =
      qPochhammerInf (-q) q ^ 2 / qPochhammerInf q q :=
    eq_div_of_mul_eq hq_ne (mul_right_cancel₀ (pow_ne_zero 2 hq_ne) (by linear_combination -hLHS))
  exact hval ▸ (summable_seqANat hq).hasSum
/-- Complex analytic generating function of $a(n)$ (`HasSum` form). -/
theorem hasSum_seqANat {q : ℂ} (hq : ‖q‖ < 1) : HasSum (fun n : ℕ ↦ (seqANat n : ℂ) * q ^ n)
    (qPochhammerInf (-q) q ^ 2 / qPochhammerInf q q) := hasSum_seqANat_normedField hq
/-- Complex analytic generating function of $a(n)$ (`tsum` form). -/
theorem tsum_seqANat {q : ℂ} (hq : ‖q‖ < 1) : (∑' n : ℕ, (seqANat n : ℂ) * q ^ n) = qPochhammerInf
    (-q) q ^ 2 / qPochhammerInf q q := (hasSum_seqANat hq).tsum_eq
private lemma eq_zero_of_tsum_pow {c : ℕ → ℝ} {r : ℝ} (hr : 0 < r) (hsum : Summable fun n : ℕ ↦ ‖c
    n‖ * r ^ n) (hzero : ∀ q : ℝ, 0 < q → q < r → (∑' n : ℕ, c n * q ^ n) = 0) : ∀ n, c n = 0 := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_contra hne; have hpos : 0 < ‖c n‖ := norm_pos_iff.mpr hne
    have htail : Summable fun m : ℕ ↦ ‖c (n + 1 + m)‖ * (r / 2) ^ m := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
        ((hsum.comp_injective (fun _ _ h ↦ by dsimp at h; omega :
          Function.Injective (fun m ↦ n + 1 + m))).mul_left (r ^ (n + 1))⁻¹)
      have hpow : (r / 2) ^ m ≤ r ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
      calc _ ≤ ‖c (n + 1 + m)‖ * r ^ m := by gcongr
        _ = (r ^ (n + 1))⁻¹ * (‖c (n + 1 + m)‖ * r ^ (n + 1 + m)) := by
            rw [show r ^ (n + 1 + m) = r ^ (n + 1) * r ^ m by rw [pow_add],
              mul_left_comm (‖c (n + 1 + m)‖), ← mul_assoc,
              inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]
    set B : ℝ := ∑' m : ℕ, ‖c (n + 1 + m)‖ * (r / 2) ^ m
    have hB0 : 0 ≤ B := tsum_nonneg fun _ ↦ by positivity
    set q : ℝ := min (r / 2) (‖c n‖ / (2 * (B + 1)))
    have hq0 : 0 < q := lt_min (by positivity) (by positivity)
    have hqr2 : q ≤ r / 2 := min_le_left _ _; have hqr : q < r := lt_of_le_of_lt hqr2 (by linarith)
    have hbd : ∀ {a : ℕ → ℝ} {t : ℝ}, q ≤ t → (Summable fun m ↦ ‖a m‖ * t ^ m) →
        Summable (fun m ↦ ‖a m * q ^ m‖) := fun hqt hs ↦
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ by
        rw [norm_mul, norm_pow, Real.norm_of_nonneg hq0.le]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0.le hqt m) (norm_nonneg _)) hs
    have hq_norm := hbd hqr.le hsum; have hq_tail := hbd hqr2 htail; have hz := hzero q hq0 hqr
    rw [← hq_norm.of_norm.sum_add_tsum_nat_add (n + 1), Finset.sum_range_succ,
      Finset.sum_eq_zero fun k hk ↦ by rw [ih k (mem_range.mp hk), zero_mul], zero_add,
      show (∑' m : ℕ, c (m + (n + 1)) * q ^ (m + (n + 1))) =
        q ^ n * (q * ∑' m : ℕ, c (n + 1 + m) * q ^ m) by
          rw [← tsum_mul_left, ← tsum_mul_left]; exact tsum_congr fun m ↦ by
            rw [show m + (n + 1) = n + 1 + m by omega, pow_add, pow_succ]; ring,
      show c n * q ^ n + q ^ n * (q * ∑' m : ℕ, c (n + 1 + m) * q ^ m) =
        q ^ n * (c n + q * ∑' m : ℕ, c (n + 1 + m) * q ^ m) by ring] at hz
    have hcn_eq : c n = -(q * ∑' m : ℕ, c (n + 1 + m) * q ^ m) :=
      eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero n hq0.ne'))
    have hcn_le : ‖c n‖ ≤ q * B := by
      rw [hcn_eq, norm_neg, norm_mul, Real.norm_of_nonneg hq0.le]
      exact mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hq_tail).trans
        (hq_tail.tsum_le_tsum (fun m ↦ by
          rw [norm_mul, norm_pow, Real.norm_of_nonneg hq0.le]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0.le hqr2 m) (norm_nonneg _))
          htail)) hq0.le
    have hlt : q * B < ‖c n‖ := (mul_le_mul_of_nonneg_right (min_le_right _ _) hB0).trans_lt
      (by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith)
    linarith
private lemma kEval_mono {q : ℝ} (c k : ℕ) : Summable (fun n ↦ ‖kEval ℝ ((c : ℤ⟦X⟧) * X ^ k) q n‖) ∧
    (∑' n, kEval ℝ ((c : ℤ⟦X⟧) * X ^ k) q n) = (c : ℝ) * q ^ k := by
  have heq : ∀ n, kEval ℝ ((c : ℤ⟦X⟧) * X ^ k) q n = if n = k then (c : ℝ) * q ^ k else 0 :=
    fun n ↦ by
      dsimp only [kEval]; rw [show (c : ℤ⟦X⟧) = PowerSeries.C (c : ℤ) by simp,
        PowerSeries.coeff_C_mul_X_pow]
      by_cases hn : n = k
      · subst hn; simp
      · rw [ite_eq_right hn, ite_eq_right hn]; simp
  exact ⟨summable_of_ne_finset_zero (s := {k}) fun n hn ↦ by
    rw [Finset.mem_singleton] at hn; simp [heq n, hn],
    (tsum_congr heq).trans (tsum_ite_eq k _)⟩
private lemma crankParity_mul_seqA_int : (crankParitySeries ℤ - 2 * X) * seqASeries ℤ = 1 := by
  set P := (crankParitySeries ℤ - 2 * X) * seqASeries ℤ - 1
  have heval : ∀ q : ℝ, 0 < q → q < 1 →
      (Summable fun n ↦ ‖kEval ℝ P q n‖) ∧ (∑' n, kEval ℝ P q n) = 0 := fun q hq0 hq1 ↦ by
    have hq : ‖q‖ < 1 := (by rwa [Real.norm_of_nonneg hq0.le])
    have hq_ne := qPochhammerInf_ne_zero_of_norm_lt_one (a := q) hq hq
    have hnq_ne := qPochhammerInf_ne_zero_of_norm_lt_one (a := -q) hq (by simpa using hq)
    have hc : Summable (fun n ↦ ‖kEval ℝ (crankParitySeries ℤ) q n‖) ∧
        (∑' n, kEval ℝ (crankParitySeries ℤ) q n) =
          2 * q + qPochhammerInf q q / qPochhammerInf (-q) q ^ 2 :=
      ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
        dsimp only [kEval]; rw [coeff_crankParitySeries, norm_mul, norm_pow,
          Real.norm_of_nonneg hq0.le]
        have habs : (crankParityDiff n).natAbs ≤ Fintype.card n.Partition := by
          rw [crankParityDiff_def, ← evenCrankCount_add_oddCrankCount n]; omega
        exact mul_le_mul_of_nonneg_right
          ((norm_intCast_le_natAbs _).trans (by exact_mod_cast habs)) (pow_nonneg hq0.le n))
        (summable_card_part hq0.le hq1), by
        simpa only [kEval, coeff_crankParitySeries, Int.cast_id] using
          (hasSum_crankParityDiff_normedField hq).tsum_eq⟩
    have hx := kEval_mono (q := q) 2 1; simp only [Nat.cast_ofNat, pow_one] at hx
    have ha : Summable (fun n ↦ ‖kEval ℝ (seqASeries ℤ) q n‖) ∧
        (∑' n, kEval ℝ (seqASeries ℤ) q n) = qPochhammerInf (-q) q ^ 2 / qPochhammerInf q q :=
      ⟨(Combinatorics.summable_norm_weightedPartitionCount_mul_pow
        hasPolyWeightGrowth_oddThreeColorWeight hq).congr fun n ↦ by
        dsimp only [kEval]; rw [coeff_seqASeries, Int.cast_natCast]; rfl,
        by simpa only [kEval, coeff_seqASeries, Int.cast_natCast] using
          (hasSum_seqANat_normedField hq).tsum_eq⟩
    have h1 := kEval_mono (q := q) 1 0; simp only [Nat.cast_one, pow_zero, mul_one] at h1
    have hp := kEval_sub (kEval_prod (kEval_sub hc hx) ha) h1
    exact ⟨hp.1, hp.2.trans (by field_simp [hq_ne, hnq_ne]; ring)⟩
  have hall := eq_zero_of_tsum_pow (by norm_num : (0 : ℝ) < 1 / 2)
    ((heval (1 / 2) (by norm_num) (by norm_num)).1.congr fun n ↦ by simp [kEval])
    fun q hq0 hq2 ↦ (heval q hq0 (by linarith)).2
  refine sub_eq_zero.mp ?_; ext n; simpa only [map_zero] using Int.cast_eq_zero.mp (hall n)
/-- Formal reciprocal identity $(C(X) - 2 X) A(X) = 1$ in `R⟦X⟧` over any commutative ring `R`. -/
theorem crankParitySeries_sub_two_X_mul_seqASeries (R : Type*) [CommRing R] :
    (crankParitySeries R - 2 * X) * seqASeries R = 1 := by
  simpa only [map_mul, map_sub, map_ofNat, PowerSeries.map_X, map_one, map_crankParitySeries,
    map_seqASeries] using congrArg (PowerSeries.map (Int.castRingHom R)) crankParity_mul_seqA_int
/-- Formal Andrews--Garvan crank parity identity:
$(C(X) - 2 X) (X^2; X^2)_\infty^2 = (X; X)_\infty^3$. -/
theorem crankParitySeries_sub_two_X_mul_expand_two_sq (R : Type*) [CommRing R] : (crankParitySeries
    R - 2 * X) * expand 2 (by decide) (pentagonalSeries R) ^ 2 = pentagonalSeries R ^ 3 := by
  rw [← seqASeries_mul_pentagonalSeries_cube R, ← mul_assoc,
    crankParitySeries_sub_two_X_mul_seqASeries, one_mul]
/-- `qPochInf` form of `crankParitySeries_sub_two_X_mul_expand_two_sq`. -/
theorem crankParitySeries_sub_two_X_mul_qPochInf_two_sq (R : Type*) [CommRing R] :
    (crankParitySeries R - 2 * X) * qPochInf R 2 ^ 2 = qPochInf R 1 ^ 3 := by
  rw [qPochInf_one]; exact crankParitySeries_sub_two_X_mul_expand_two_sq R
/-- Infinite-product form of the formal Andrews--Garvan crank parity identity. -/
theorem crankParitySeries_sub_two_X_mul_tprod_sq (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] : (crankParitySeries R - 2 * X) * (∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (k + 1))) ^ 2 =
    pentagonalSeries R := by
  rw [← seqASeries_mul_pentagonalSeries R, ← mul_assoc, crankParitySeries_sub_two_X_mul_seqASeries,
    one_mul]
/-- Cleared-denominator `tprod` form of `crankParitySeries` in `PowerSeries.WithPiTopology`. -/
theorem crankParitySeries_mul_tprod_sq (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    crankParitySeries R * (∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (k + 1))) ^ 2 = 2 * X * (∏' k : ℕ, (1 + (X :
    R⟦X⟧) ^ (k + 1))) ^ 2 + pentagonalSeries R := by
  linear_combination crankParitySeries_sub_two_X_mul_tprod_sq R
/-- Explicit solved formula for `crankParitySeries R` via `PowerSeries.invOfUnit`. -/
theorem crankParitySeries_eq (R : Type*) [CommRing R] : crankParitySeries R = 2 * X +
    pentagonalSeries R ^ 3 * invOfUnit (qPochInf R 2 ^ 2) 1 := by
  have hmul := congrArg (· * invOfUnit (qPochInf R 2 ^ 2) 1)
    (crankParitySeries_sub_two_X_mul_expand_two_sq R)
  rw [← qPochInf_def R 2 (by decide), mul_assoc, mul_invOfUnit _ 1 (by simp), mul_one] at hmul
  linear_combination hmul
/-! #### Three Combinatorial Interpretations of $a(n)$ -/
/-- Partitions of `n` with odd parts in `3` colors and even parts uncolored (`1` color). -/
abbrev OddThreeColoredPartition (n : ℕ) : Type := ColoredPartition oddThreeColorWeight n
/-- Cardinality of `OddThreeColoredPartition n` equals `seqANat n`. -/
theorem card_oddThreeColoredPartition (n : ℕ) : Fintype.card (OddThreeColoredPartition n) = seqANat
    n := Combinatorics.card_coloredPartition oddThreeColorWeight n
/-- Concrete benchmark check: there are `16` odd-3-colored partitions of `3`. -/
theorem card_oddThreeColoredPartition_three : Fintype.card (OddThreeColoredPartition 3) = 16 := by
  rw [card_oddThreeColoredPartition, seqANat_three]
private lemma prod_one_add_eq_sum_powerset {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → R) : (∏ i ∈ s, (1 + f i)) = ∑ t ∈ s.powerset, ∏ i ∈ t, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union
      (Finset.disjoint_left.mpr fun t ht1 ht2 ↦ by
        rw [Finset.mem_powerset] at ht1; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht2
        exact ha (ht1 (Finset.mem_insert_self a u))),
      Finset.sum_image fun u₁ hu₁ u₂ hu₂ heq ↦ by
        rw [Finset.mem_coe, Finset.mem_powerset] at hu₁ hu₂
        have ha₁ : a ∉ u₁ := fun h ↦ ha (hu₁ h); have ha₂ : a ∉ u₂ := fun h ↦ ha (hu₂ h)
        simpa only [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using
          congrArg (Finset.erase · a) heq]
    rw [show (∑ x ∈ s.powerset, ∏ i ∈ insert a x, f i) = f a * ∑ x ∈ s.powerset, ∏ i ∈ x, f i by
      rw [Finset.mul_sum]; exact sum_congr rfl fun x hx ↦ prod_insert
        fun h ↦ ha (Finset.mem_powerset.mp hx h), one_add_mul, add_comm]
private lemma prod_pow_eq_pow_sum {M ι : Type*} [CommMonoid M] (s : Finset ι) (x : M) (f : ι → ℕ) :
    (∏ i ∈ s, x ^ f i) = x ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, pow_add]
private lemma sigma_pair_inj {α : ℕ → ℕ} {N : ℕ} : Function.Injective (fun p : (k : Fin N) × Fin (α
    (k.val + 1)) ↦ (p.1.val + 1, p.2.val)) := by
  intro p₁ p₂ hp; obtain ⟨h1, h2⟩ := Prod.mk.inj hp; have hk : p₁.1 = p₂.1 := Fin.ext (by omega)
  cases p₁; cases p₂; simp only at hk; subst hk; exact congrArg (Sigma.mk _) (Fin.ext h2)
private lemma card_nodup_eq_coeff (α : ℕ → ℕ) {n N : ℕ} (hn : n ≤ N) : (Fintype.card { Λ :
    ColoredPartition α n // Λ.parts.Nodup } : ℤ) = coeff n (∏ m ∈ Finset.range N, (1 + (X : ℤ⟦X⟧) ^
    (m + 1)) ^ α (m + 1)) := by
  let ι := (k : Fin N) × Fin (α (k.val + 1))
  let emb : ι ↪ ℕ × ℕ := ⟨fun p ↦ (p.1.val + 1, p.2.val), sigma_pair_inj⟩
  rw [show (∏ m ∈ Finset.range N, (1 + (X : ℤ⟦X⟧) ^ (m + 1)) ^ α (m + 1)) =
      ∏ p : ι, (1 + (X : ℤ⟦X⟧) ^ (p.1.val + 1)) by
    rw [Fintype.prod_sigma, Fin.prod_univ_eq_prod_range
      (fun m ↦ ∏ _ : Fin (α (m + 1)), (1 + (X : ℤ⟦X⟧) ^ (m + 1)))]
    exact prod_congr rfl fun m _ ↦ by simp [Finset.prod_const],
    prod_one_add_eq_sum_powerset, map_sum, show (∑ t ∈ (Finset.univ : Finset ι).powerset,
      coeff n (∏ i ∈ t, (X : ℤ⟦X⟧) ^ (i.1.val + 1))) =
      (((Finset.univ : Finset ι).powerset.filter fun t ↦ ∑ i ∈ t, (i.1.val + 1) = n).card : ℤ) by
    rw [Finset.card_filter, Nat.cast_sum]; refine sum_congr rfl fun t _ ↦ ?_
    rw [prod_pow_eq_pow_sum, PowerSeries.coeff_X_pow]; by_cases h : ∑ i ∈ t, (i.1.val + 1) = n
    · rw [ite_eq_left h.symm, ite_eq_left h, Nat.cast_one]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, Nat.cast_zero], ← Fintype.card_coe]; congr 1
  have hmap_sum : ∀ u : Finset ι, ((u.map emb).val.map Prod.fst).sum = ∑ i ∈ u, (i.1.val + 1) :=
    fun u ↦ by rw [show ((u.map emb).val.map Prod.fst).sum = ∑ q ∈ u.map emb, q.1 from rfl,
      Finset.sum_map]; rfl
  have hmem_emb : ∀ (Λ : { Λ : ColoredPartition α n // Λ.parts.Nodup }) (q : ℕ × ℕ),
      q ∈ (Finset.univ.filter fun p : ι ↦ emb p ∈ Λ.1.parts).map emb ↔ q ∈ Λ.1.parts := fun Λ q ↦ by
    simp only [Finset.mem_map, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨_, hp, hq⟩ ↦ hq ▸ hp, fun hq ↦ ?_⟩
    have h1 := Λ.1.parts_pos hq; have hle := (Λ.1.le_of_mem_parts hq).trans hn
    exact ⟨⟨⟨q.1 - 1, by omega⟩, ⟨q.2, by simpa [Nat.sub_add_cancel h1] using Λ.1.parts_color hq⟩⟩,
      by simpa [emb, Nat.sub_add_cancel h1] using hq, Prod.ext (Nat.sub_add_cancel h1) rfl⟩
  refine Fintype.card_congr
    { toFun := fun Λ ↦ ⟨Finset.univ.filter fun p : ι ↦ emb p ∈ Λ.1.parts,
        mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), by
          rw [← hmap_sum, (Multiset.Nodup.ext (Finset.nodup _) Λ.2).mpr (hmem_emb Λ),
            Λ.1.parts_sum]⟩⟩
      invFun := fun t ↦ ⟨{ parts := (t.1.map emb).val
                           parts_pos := fun hp ↦ by
                             obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hp; exact Nat.succ_pos _
                           parts_color := fun hp ↦ by
                             obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hp; exact p.2.isLt
                           parts_sum := by rw [hmap_sum, (mem_filter.mp t.2).2] },
        (t.1.map emb).nodup⟩
      left_inv := fun Λ ↦ Subtype.ext (Combinatorics.ColoredPartition.ext
        ((Multiset.Nodup.ext (Finset.nodup _) Λ.2).mpr (hmem_emb Λ)))
      right_inv := fun t ↦ Subtype.ext (Finset.ext fun p ↦ by
        rw [mem_filter]; exact ⟨fun ⟨_, hp⟩ ↦ (Finset.mem_map' emb).mp hp,
          fun hp ↦ ⟨mem_univ p, (Finset.mem_map' emb).mpr hp⟩⟩) }
private noncomputable def nodupSeries (α : ℕ → ℕ) : ℤ⟦X⟧ := PowerSeries.mk fun n ↦ (Fintype.card { Λ
    : ColoredPartition α n // Λ.parts.Nodup } : ℤ)
private lemma dvd_one_add_pow (e : ℕ → ℕ) (a b : ℕ) (ha : 0 < a) : ∀ d, ∃ B, ∀ i, B ≤ i → (X : ℤ⟦X⟧)
    ^ (d + 1) ∣ (1 + (X : ℤ⟦X⟧) ^ (a * i + b)) ^ e i - 1 := fun d ↦ ⟨d + 1, fun i hi ↦
    dvd_pow_sub_one (by rw [add_sub_cancel_left]; exact pow_dvd_pow _ (by nlinarith)) _⟩
private lemma nodupSeries_eq_tprod (α : ℕ → ℕ) : nodupSeries α = ∏' m : ℕ, (1 + (X : ℤ⟦X⟧) ^ (m +
    1)) ^ α (m + 1) := by
  have hp := PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (g := fun m : ℕ ↦ (1 + (X : ℤ⟦X⟧) ^ (m + 1)) ^ α (m + 1)) Finset.range fun n m hm ↦
    dvd_pow_sub_one (by rw [mem_range] at hm; rw [add_sub_cancel_left]
                        exact pow_dvd_pow (X : ℤ⟦X⟧) (by omega)) _
  rw [hp.tprod_eq]; ext n; rw [nodupSeries, coeff_mk, coeff_mk, card_nodup_eq_coeff α le_rfl]
private lemma tprod_one_add_sq_int : (∏' m : ℕ, (1 + (X : ℤ⟦X⟧) ^ (m + 1)) ^ 2) = (∏' m : ℕ, (1 + (X
    : ℤ⟦X⟧) ^ (m + 1))) ^ 2 := by
  have hdvd : ∀ d, ∃ B, ∀ m, B ≤ m → (X : ℤ⟦X⟧) ^ (d + 1) ∣ (1 + X ^ (m + 1)) - 1 :=
    fun d ↦ ⟨d + 1, fun m hm ↦ by rw [add_sub_cancel_left]; exact pow_dvd_pow _ (by omega)⟩
  rw [sq, tprod_mul_tprod hdvd hdvd]; exact tprod_congr fun m ↦ sq _
/-- Color multiplicity weight $3 + \nu_2(k)$ on positive part sizes $k$. -/
@[expose] def twoadicColorWeight (k : ℕ) : ℕ := 3 + padicValNat 2 k
theorem twoadicColorWeight_def (k : ℕ) : twoadicColorWeight k = 3 + padicValNat 2 k := rfl
theorem twoadicColorWeight_eq_padicValNat {k : ℕ} (hk : k ≠ 0) : twoadicColorWeight k = padicValNat
    2 (2 ^ 3 * k) := by
  rw [twoadicColorWeight_def, Nat.padicValNat_def, Nat.padicValNat_def,
    multiplicity_base_pow_mul (by decide : 1 < 2) hk 3, add_comm]
/-- Colored partitions of `n` into distinct `(size, color)` parts with `3 + ν₂(k)` colors. -/
abbrev DistinctTwoadicColoredPartition (n : ℕ) : Type :=
  { Λ : ColoredPartition twoadicColorWeight n // Λ.parts.Nodup }
private lemma eq_one_of_expand_two_eq_self {G : ℤ⟦X⟧} (h0 : constantCoeff G = 1) (hexp : expand 2
    (NeZero.ne 2) G = G) : G = 1 := by
  ext n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simpa [coeff_zero_eq_constantCoeff_apply] using h0
    · rw [← hexp]; by_cases hdvd : 2 ∣ n
      · obtain ⟨m, rfl⟩ := hdvd; rw [coeff_expand_mul]; have hm0 : m ≠ 0 := fun h ↦ hn (by simp [h])
        have hm := ih m (by omega); rw [coeff_one, ite_eq_right hm0] at hm
        rw [hm, coeff_one, ite_eq_right hn]
      · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) G hdvd, coeff_one, ite_eq_right hn]
private lemma tprod_twoadic_mul_pent : (∏' m : ℕ, (1 + (X : ℤ⟦X⟧) ^ (m + 1)) ^ (1 + padicValNat 2 (m
    + 1))) * pentagonalSeries ℤ = 1 := by
  set F : ℤ⟦X⟧ := ∏' m : ℕ, (1 + (X : ℤ⟦X⟧) ^ (m + 1)) ^ (1 + padicValNat 2 (m + 1))
  have hF_dvd : ∀ d, ∃ B, ∀ i, B ≤ i →
      (X : ℤ⟦X⟧) ^ (d + 1) ∣ (1 + (X : ℤ⟦X⟧) ^ (i + 1)) ^ (1 + padicValNat 2 (i + 1)) - 1 := by
    simpa [one_mul] using dvd_one_add_pow (fun i ↦ 1 + padicValNat 2 (i + 1)) 1 1 Nat.one_pos
  have hF_hp := PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (g := fun m : ℕ ↦ (1 + (X : ℤ⟦X⟧) ^ (m + 1)) ^ (1 + padicValNat 2 (m + 1)))
    (fun d ↦ Finset.range (d + 1)) fun d i hi ↦ dvd_pow_sub_one
      (by rw [mem_range] at hi; rw [add_sub_cancel_left]; exact pow_dvd_pow _ (by omega)) _
  have hsplit := tprod_eq_prod_range_tprod_mul_add (R := ℤ) (NeZero.ne 2) hF_dvd
  rw [prod_range_succ, Finset.prod_range_one] at hsplit
  have hodd : (∏' j : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * j + 0 + 1)) ^ (1 + padicValNat 2 (2 * j + 0 + 1))) =
      ∏' j : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * j + 1)) := tprod_congr fun j ↦ by
    rw [show padicValNat 2 (2 * j + 0 + 1) = 0 by
      rw [padicValNat, Nat.maxPowDvdDiv_of_not_dvd (by omega)]]; simp
  have heven : (∏' j : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * j + 1 + 1)) ^
        (1 + padicValNat 2 (2 * j + 1 + 1))) =
      (∏' j : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * j + 2))) * expand 2 (NeZero.ne 2) F := by
    rw [tprod_congr fun j : ℕ ↦ by
      have hpv : padicValNat 2 (2 * (j + 1)) = padicValNat 2 (j + 1) + 1 := by
        rw [Nat.padicValNat_def, Nat.padicValNat_def,
          multiplicity_base_mul (by decide : 1 < 2) (Nat.succ_ne_zero j)]
      rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega, hpv,
        show 1 + (padicValNat 2 (j + 1) + 1) = (1 + padicValNat 2 (j + 1)) + 1 by omega, pow_succ'],
      ← tprod_mul_tprod]
    · congr 1; rw [PowerSeries.expand_tprod hF_hp.multipliable 2 (NeZero.ne 2)]
      exact tprod_congr fun j ↦ by simp [PowerSeries.expand_X, ← pow_mul]
    · exact fun d ↦ ⟨d + 1, fun j hj ↦ by rw [add_sub_cancel_left]; exact pow_dvd_pow _ (by omega)⟩
    · simpa [mul_add] using dvd_one_add_pow (fun j ↦ 1 + padicValNat 2 (j + 1)) 2 2 two_pos
  have hs2 := tprod_eq_prod_range_tprod_mul_add (R := ℤ) (NeZero.ne 2)
    (g := fun m : ℕ ↦ 1 + (X : ℤ⟦X⟧) ^ (m + 1))
    (fun d ↦ ⟨d + 1, fun i hi ↦ by rw [add_sub_cancel_left]; exact pow_dvd_pow _ (by omega)⟩)
  rw [prod_range_succ, Finset.prod_range_one] at hs2
  have hF_fe : F = (∏' m : ℕ, (1 + (X : ℤ⟦X⟧) ^ (m + 1))) * expand 2 (NeZero.ne 2) F :=
    hsplit.trans (by rw [hodd, heven, ← mul_assoc, ← hs2])
  refine eq_one_of_expand_two_eq_self (by rw [map_mul, show F = _ from hF_hp.tprod_eq,
    ← coeff_zero_eq_constantCoeff_apply, coeff_mk, constantCoeff_pentagonalSeries]; simp) ?_
  symm
  calc F * pentagonalSeries ℤ
      = ((∏' m : ℕ, (1 + (X : ℤ⟦X⟧) ^ (m + 1))) * pentagonalSeries ℤ) *
          expand 2 (NeZero.ne 2) F := by rw [congrArg (· * pentagonalSeries ℤ) hF_fe]; ring
    _ = expand 2 (NeZero.ne 2) (F * pentagonalSeries ℤ) := by
          rw [tprod_one_add_succ_mul_pentagonalSeries, map_mul, mul_comm]
/-- Cardinality of `DistinctTwoadicColoredPartition n` equals `seqANat n`. -/
theorem card_distinctTwoadicColoredPartition (n : ℕ) : Fintype.card (DistinctTwoadicColoredPartition
    n) = seqANat n := by
  refine Nat.cast_injective (R := ℤ) ?_
  rw [← coeff_mk n (fun m ↦ (Fintype.card (DistinctTwoadicColoredPartition m) : ℤ)),
    ← coeff_seqASeries ℤ n]; congr 1; change nodupSeries twoadicColorWeight = seqASeries ℤ
  refine (isUnit_pentagonalSeries ℤ).mul_right_cancel ?_
  rw [seqASeries_mul_pentagonalSeries ℤ, nodupSeries_eq_tprod]
  have hfact : (∏' m : ℕ, (1 + (X : ℤ⟦X⟧) ^ (m + 1)) ^ twoadicColorWeight (m + 1)) = (∏' m : ℕ,
      (1 + (X : ℤ⟦X⟧) ^ (m + 1)) ^ 2) * (∏' m : ℕ, (1 + (X : ℤ⟦X⟧) ^ (m + 1)) ^ (1 + padicValNat 2
      (m + 1))) := by
    rw [tprod_mul_tprod]
    · exact tprod_congr fun m ↦ by rw [← pow_add]; congr 1; unfold twoadicColorWeight; omega
    · simpa [one_mul] using dvd_one_add_pow (fun _ ↦ 2) 1 1 Nat.one_pos
    · simpa [one_mul] using dvd_one_add_pow (fun m ↦ 1 + padicValNat 2 (m + 1)) 1 1 Nat.one_pos
  rw [hfact, mul_assoc, tprod_twoadic_mul_pent, mul_one, tprod_one_add_sq_int]
/-- Concrete benchmark check: there are `16` distinct 2-adic colored partitions of `3`. -/
theorem card_distinctTwoadicColoredPartition_three : Fintype.card (DistinctTwoadicColoredPartition
    3) = 16 := by rw [card_distinctTwoadicColoredPartition, seqANat_three]
/-- Partition of `n` where up to `2` copies of each part size receive distinct colors. -/
@[ext]
structure FirstTwoColoredPartition (n : ℕ) where
  /-- Underlying ordinary integer partition of `n`. -/
  base : n.Partition
  /-- Set of colors from `Fin 2` assigned to occurrences of each part size `k`. -/
  colorings : ℕ → Finset (Fin 2)
  /-- Each part size `k` receives at most as many colors as its multiplicity in `base`. -/
  card_colorings_le : ∀ k, (colorings k).card ≤ base.parts.count k
private def ftPairs {n : ℕ} (P : FirstTwoColoredPartition n) : Finset (ℕ × ℕ) := (Icc 1 n).biUnion
    fun k ↦ (P.colorings k).map ⟨fun c : Fin 2 ↦ (k, c.val), fun _ _ h ↦ Fin.ext (Prod.mk.inj h).2⟩
private lemma count_fst_ftPairs {n : ℕ} (P : FirstTwoColoredPartition n) (k : ℕ) : ((ftPairs
    P).val.map Prod.fst).count k = if k ∈ Icc 1 n then (P.colorings k).card else 0 := by
  rw [Multiset.count_map, show ((ftPairs P).val.filter fun p : ℕ × ℕ ↦ k = p.1) =
    ((ftPairs P).filter fun p : ℕ × ℕ ↦ p.1 = k).val by simp [Finset.filter_val, eq_comm],
    ← Finset.card_def]; by_cases hk : k ∈ Icc 1 n
  · rw [ite_eq_left hk, show ((ftPairs P).filter fun p : ℕ × ℕ ↦ p.1 = k) = (P.colorings k).map
        ⟨fun c : Fin 2 ↦ (k, c.val), fun _ _ h ↦ Fin.ext (Prod.mk.inj h).2⟩ by
      ext ⟨m, d⟩; simp only [ftPairs, mem_filter, Finset.mem_biUnion, Finset.mem_map]
      exact ⟨fun ⟨⟨_, _, c, hc, hm⟩, rfl⟩ ↦ by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm; exact ⟨c, hc, rfl⟩,
        fun ⟨c, hc, hm⟩ ↦ by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm.symm; exact ⟨⟨m, hk, c, hc, rfl⟩, rfl⟩⟩,
      Finset.card_map]
  · rw [ite_eq_right hk, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ⟨m, _⟩ hmem heq; dsimp only at heq; subst heq
    simp only [ftPairs, Finset.mem_biUnion, Finset.mem_map] at hmem
    obtain ⟨_, hk', _, _, hm⟩ := hmem; obtain ⟨rfl, _⟩ := Prod.mk.inj hm; exact hk hk'
private lemma fst_ftPairs_le {n : ℕ} (P : FirstTwoColoredPartition n) : (ftPairs P).val.map Prod.fst
    ≤ P.base.parts := by
  rw [Multiset.le_iff_count]; intro k; rw [count_fst_ftPairs]; split_ifs
  · exact P.card_colorings_le k
  · exact Nat.zero_le _
private lemma count_fst_nodup_two {m : ℕ} (Λ : ColoredPartition (fun _ ↦ 2) m) (hnodup :
    Λ.parts.Nodup) (k : ℕ) : (Λ.parts.map Prod.fst).count k = (Finset.univ.filter fun c : Fin 2 ↦
    (k, c.val) ∈ Λ.parts).card := by
  rw [Multiset.count_map, show (Λ.parts.filter fun p : ℕ × ℕ ↦ k = p.1).card =
    (Λ.parts.toFinset.filter fun p : ℕ × ℕ ↦ p.1 = k).card by
      rw [Finset.card_def, Finset.filter_val, ← Multiset.dedup_eq_self.mpr hnodup]
      simp [eq_comm]]
  symm; refine Finset.card_bij (fun (c : Fin 2) _ ↦ (k, c.val))
    (fun c hc ↦ mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (mem_filter.mp hc).2, rfl⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Prod.mk.inj h).2) fun ⟨_, d⟩ hp ↦ ?_
  rw [mem_filter, Multiset.mem_toFinset] at hp; obtain ⟨hmem, rfl⟩ := hp
  exact ⟨⟨d, Λ.parts_color hmem⟩, mem_filter.mpr ⟨mem_univ _, hmem⟩, rfl⟩
private lemma sigma_ft_ext {n : ℕ} {T₁ T₂ : (i : Fin (n + 1)) × i.val.Partition ×
      { Λ : ColoredPartition (fun _ ↦ 2) (n - i.val) // Λ.parts.Nodup }}
    (hi : T₁.1 = T₂.1) (hq : T₁.2.1.parts = T₂.2.1.parts)
    (hΛ : T₁.2.2.1.parts = T₂.2.2.1.parts) : T₁ = T₂ := by
  rcases T₁ with ⟨i₁, _, ⟨_, _⟩⟩; rcases T₂ with ⟨_, _, ⟨_, _⟩⟩; dsimp only at hi hq hΛ; subst hi
  exact congrArg (Sigma.mk i₁) (Prod.ext (Nat.Partition.ext hq)
    (Subtype.ext (Combinatorics.ColoredPartition.ext hΛ)))
private def invFT {n : ℕ} (T : (i : Fin (n + 1)) × i.val.Partition ×
    { Λ : ColoredPartition (fun _ ↦ 2) (n - i.val) // Λ.parts.Nodup }) :
    FirstTwoColoredPartition n :=
  { base := { parts := T.2.1.parts + T.2.2.1.parts.map Prod.fst
              parts_pos := fun ha ↦ (mem_add.mp ha).elim T.2.1.parts_pos fun hm ↦ by
                obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hm; exact T.2.2.1.parts_pos hp
              parts_sum := by
                rw [sum_add, T.2.1.parts_sum, T.2.2.1.parts_sum]
                exact Nat.add_sub_of_le (Nat.lt_succ_iff.mp T.1.isLt) }
    colorings := fun k ↦ Finset.univ.filter fun c : Fin 2 ↦ (k, c.val) ∈ T.2.2.1.parts
    card_colorings_le := fun k ↦ by
      change _ ≤ (T.2.1.parts + T.2.2.1.parts.map Prod.fst).count k
      rw [count_add, ← count_fst_nodup_two T.2.2.1 T.2.2.2 k]; exact Nat.le_add_left _ _ }
/-- Canonical equivalence decomposing `FirstTwoColoredPartition n` into an ordinary integer
partition of `i ≤ n` and a distinct `2`-colored partition of `n - i`. -/
def firstTwoColoredPartitionEquiv (n : ℕ) : FirstTwoColoredPartition n ≃ (i : Fin (n + 1)) ×
    i.val.Partition × { Λ : ColoredPartition (fun _ ↦ 2) (n - i.val) // Λ.parts.Nodup } where
  toFun P :=
    let hle := fst_ftPairs_le P; let rest := P.base.parts - (ftPairs P).val.map Prod.fst
    have hsum_eq : rest.sum + ((ftPairs P).val.map Prod.fst).sum = n := by
      simpa only [sum_add, P.base.parts_sum] using congrArg Multiset.sum (sub_add_cancel hle)
    ⟨⟨rest.sum, by omega⟩,
      { parts := rest, parts_pos := fun ha ↦ P.base.parts_pos (mem_of_le (sub_le_self ..) ha)
        parts_sum := rfl },
      ⟨{ parts := (ftPairs P).val
         parts_pos := fun hp ↦ by
           simp only [ftPairs, Finset.mem_val, Finset.mem_biUnion, mem_Icc, Finset.mem_map] at hp
           obtain ⟨k, hk, _, _, rfl⟩ := hp; exact hk.1
         parts_color := fun hp ↦ by
           simp only [ftPairs, Finset.mem_val, Finset.mem_biUnion, Finset.mem_map] at hp
           obtain ⟨_, _, c, _, rfl⟩ := hp; exact c.isLt
         parts_sum := by dsimp only; omega }, (ftPairs P).nodup⟩⟩
  invFun := invFT
  left_inv P := FirstTwoColoredPartition.ext
    (Nat.Partition.ext (sub_add_cancel (fst_ftPairs_le P)))
    (funext fun k ↦ Finset.ext fun c ↦ by
      change c ∈ Finset.univ.filter (fun c : Fin 2 ↦ (k, c.val) ∈ (ftPairs P).val) ↔ _
      rw [mem_filter]
      simp only [mem_univ, true_and, Finset.mem_val, ftPairs, Finset.mem_biUnion, mem_Icc,
        Finset.mem_map]
      refine ⟨fun ⟨_, _, _, hc', heq⟩ ↦ by
          obtain ⟨rfl, hd⟩ := Prod.mk.inj heq; exact Fin.ext hd ▸ hc',
        fun hc ↦ ?_⟩
      have hmem := Multiset.count_pos.mp
        (lt_of_lt_of_le (Finset.card_pos.mpr ⟨c, hc⟩) (P.card_colorings_le k))
      exact ⟨k, ⟨P.base.parts_pos hmem, P.base.le_of_mem_parts hmem⟩, c, hc, rfl⟩)
  right_inv := fun ⟨i, q, ⟨Λ, hnodup⟩⟩ ↦ by
    have hΛ_eq : (ftPairs (invFT ⟨i, q, ⟨Λ, hnodup⟩⟩)).val = Λ.parts :=
      (Multiset.Nodup.ext (Finset.nodup _) hnodup).mpr fun ⟨m, d⟩ ↦ by
        simp only [invFT, Finset.mem_val, ftPairs, Finset.mem_biUnion, mem_Icc, Finset.mem_map,
          mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨_, _, _, hmem, heq⟩ ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact hmem,
          fun hmem ↦ ⟨m, ⟨Λ.parts_pos hmem, (Λ.le_of_mem_parts hmem).trans (Nat.sub_le n i.val)⟩,
            ⟨d, Λ.parts_color hmem⟩, hmem, rfl⟩⟩
    refine sigma_ft_ext (Fin.ext ?_) ?_ hΛ_eq <;>
      (dsimp only; rw [hΛ_eq]; dsimp only [invFT]; rw [Multiset.add_sub_cancel_right])
    exact q.parts_sum
noncomputable instance instFintypeFirstTwoColoredPartition (n : ℕ) :
    Fintype (FirstTwoColoredPartition n) := Fintype.ofEquiv _ (firstTwoColoredPartitionEquiv n).symm
/-- Cardinality of `FirstTwoColoredPartition n` equals `seqANat n`. -/
theorem card_firstTwoColoredPartition (n : ℕ) : Fintype.card (FirstTwoColoredPartition n) = seqANat
    n := by
  refine Nat.cast_injective (R := ℤ) ?_
  have hcard : ∀ m : ℕ, (Fintype.card (FirstTwoColoredPartition m) : ℤ) =
      coeff m (Nat.Partition.partitionSeries ℤ * nodupSeries (fun _ ↦ 2)) := fun m ↦ by
    rw [Fintype.card_congr (firstTwoColoredPartitionEquiv m), Fintype.card_sigma,
      Fin.sum_univ_eq_sum_range (fun i ↦ Fintype.card (i.Partition ×
        { Λ : ColoredPartition (fun _ ↦ 2) (m - i) // Λ.parts.Nodup })),
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.cast_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.card_prod, Nat.cast_mul, Nat.Partition.coeff_partitionSeries, nodupSeries, coeff_mk]
  rw [hcard n, ← coeff_seqASeries ℤ n]; congr 1
  refine (isUnit_pentagonalSeries ℤ).mul_right_cancel ?_
  calc Nat.Partition.partitionSeries ℤ * nodupSeries (fun _ ↦ 2) * pentagonalSeries ℤ
      = (pentagonalSeries ℤ * Nat.Partition.partitionSeries ℤ) * nodupSeries (fun _ ↦ 2) := by ring
    _ = (∏' m : ℕ, (1 + (X : ℤ⟦X⟧) ^ (m + 1))) ^ 2 := by
          rw [Nat.Partition.pentagonalSeries_mul_partitionSeries, one_mul, nodupSeries_eq_tprod,
            tprod_one_add_sq_int]
    _ = seqASeries ℤ * pentagonalSeries ℤ := (seqASeries_mul_pentagonalSeries ℤ).symm
/-- Concrete benchmark check: there are `16` first-two-2-colored partitions of `3`. -/
theorem card_firstTwoColoredPartition_three : Fintype.card (FirstTwoColoredPartition 3) = 16 := by
  rw [card_firstTwoColoredPartition, seqANat_three]
/-! ### Part 4: Generalized Pentagonal and Triangular Numbers -/
/-- Generalized pentagonal numbers $\omega_k$ indexed by $k \in \mathbb{N}$. -/
@[expose] def omegaNat (k : ℕ) : ℕ := ((k + 1) / 2) * ((3 * k + 2) / 2) / 2
theorem omegaNat_def (k : ℕ) : omegaNat k = ((k + 1) / 2) * ((3 * k + 2) / 2) / 2 := rfl
@[simp, grind =] theorem omegaNat_zero : omegaNat 0 = 0 := rfl
@[simp, grind =] theorem omegaNat_one : omegaNat 1 = 1 := rfl
theorem omegaNat_two : omegaNat 2 = 2 := rfl
theorem omegaNat_three : omegaNat 3 = 5 := rfl
theorem omegaNat_two_mul (n : ℕ) : omegaNat (2 * n) = n * (3 * n + 1) / 2 := by
  rw [omegaNat_def, show (2 * n + 1) / 2 = n by omega, show (3*(2*n)+2)/2 = 3*n+1 by omega]
theorem omegaNat_two_mul_add_one (n : ℕ) : omegaNat (2 * n + 1) = (n + 1) * (3 * n + 2) / 2 := by
  rw [omegaNat_def, show (2*n+1+1)/2 = n+1 by omega, show (3*(2*n+1)+2)/2 = 3*n+2 by omega]
theorem omegaNat_two_mul_sub_one {n : ℕ} (hn : 1 ≤ n) : omegaNat (2 * n - 1) = n * (3 * n - 1) / 2
    := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, omegaNat_two_mul_add_one, show 3 * (m + 1) - 1 = 3
    * m + 2 by omega]
theorem two_mul_omegaNat (k : ℕ) : 2 * omegaNat k = ((k + 1) / 2) * ((3 * k + 2) / 2) := by
  rw [omegaNat_def]; refine Nat.mul_div_cancel' ?_
  rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
  · rw [show (2 * n + 1) / 2 = n by omega, show (3 * (2 * n) + 2) / 2 = 3 * n + 1 by omega]
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · exact ⟨m * (6 * m + 1), by ring⟩
    · exact ⟨(2 * m + 1) * (3 * m + 2), by ring⟩
  · rw [show (2*n+1+1)/2 = n+1 by omega, show (3*(2*n+1)+2)/2 = 3*n+2 by omega]
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · exact ⟨(2 * m + 1) * (3 * m + 1), by ring⟩
    · exact ⟨(m + 1) * (6 * m + 5), by ring⟩
private lemma two_mul_omegaNat_even (n : ℕ) : 2 * omegaNat (2 * n) = n * (3 * n + 1) := by
  rw [two_mul_omegaNat, show (2*n+1)/2 = n by omega, show (3*(2*n)+2)/2 = 3*n+1 by omega]
private lemma two_mul_omegaNat_odd (n : ℕ) : 2 * omegaNat (2 * n + 1) = (n + 1) * (3 * n + 2) := by
  rw [two_mul_omegaNat, show (2*n+1+1)/2 = n+1 by omega, show (3*(2*n+1)+2)/2 = 3*n+2 by omega]
/-- Ceiling formula
$2 \omega_k = \lceil k / 2 \rceil \lceil (3k + 1) / 2 \rceil$ over $\mathbb{Q}$. -/
theorem omegaNat_eq_rat_ceil (k : ℕ) : (omegaNat k : ℚ) = (1 / 2 : ℚ) * (⌈(k : ℚ) / 2⌉ : ℚ) * (⌈(3 *
    (k : ℚ) + 1) / 2⌉ : ℚ) := by
  rw [show ⌈(k : ℚ) / 2⌉ = (((k + 1) / 2 : ℕ) : ℤ) by
      rw [Int.ceil_eq_iff]; rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
      · rw [show (2 * n + 1) / 2 = n by omega]; push_cast; constructor <;> linarith
      · rw [show (2 * n + 1 + 1) / 2 = n + 1 by omega]; push_cast; constructor <;> linarith,
    show ⌈(3 * (k : ℚ) + 1) / 2⌉ = (((3 * k + 2) / 2 : ℕ) : ℤ) by
      rw [Int.ceil_eq_iff]; rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
      · rw [show (3 * (2 * n) + 2) / 2 = 3 * n + 1 by omega]; push_cast; constructor <;> linarith
      · rw [show (3 * (2 * n + 1) + 2) / 2 = 3 * n + 2 by omega]
        push_cast; constructor <;> linarith]
  have h2 : (2 : ℚ) * (omegaNat k : ℚ) = (((k + 1) / 2 : ℕ) : ℚ) * (((3 * k + 2) / 2 : ℕ) : ℚ) :=
    by exact_mod_cast two_mul_omegaNat k
  rw [Int.cast_natCast, Int.cast_natCast]; linarith
/-- The sequence `omegaNat` is strictly monotone on $\mathbb{N}$. -/
theorem strictMono_omegaNat : StrictMono omegaNat := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
  · have := two_mul_omegaNat_even n; have := two_mul_omegaNat_odd n; nlinarith
  · have := two_mul_omegaNat_odd n
    have := (show 2 * n + 1 + 1 = 2 * (n + 1) by omega) ▸ two_mul_omegaNat_even (n + 1); nlinarith
theorem omegaNat_injective : Function.Injective omegaNat := strictMono_omegaNat.injective
theorem omegaNat_two_mul_eq_pentagonal (n : ℕ) : omegaNat (2 * n) = pentagonal (-(n : ℤ)) := by
  refine Nat.cast_injective (R := ℤ) (mul_left_cancel₀ (two_ne_zero' ℤ) ?_)
  rw [show (2 : ℤ) * (omegaNat (2 * n) : ℤ) = (n : ℤ) * (3 * (n : ℤ) + 1) from
    mod_cast two_mul_omegaNat_even n, two_mul_natCast_pentagonal_neg]
theorem omegaNat_two_mul_sub_one_eq_pentagonal {n : ℕ} (hn : 1 ≤ n) : omegaNat (2 * n - 1) =
    pentagonal (n : ℤ) := by
  refine Nat.cast_injective (R := ℤ) (mul_left_cancel₀ (two_ne_zero' ℤ) ?_)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have := congrArg (Nat.cast (R := ℤ)) (two_mul_omegaNat_odd m)
  rw [show (2 : ℤ) * (omegaNat (2 * (m + 1) - 1) : ℤ) = ((m + 1 : ℕ) : ℤ) * (3 * ((m + 1 : ℕ) :
    ℤ) - 1) by rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]; push_cast at this ⊢; linarith,
    two_mul_natCast_pentagonal]
/-- Canonical bijection $\mathbb{N} \simeq \mathbb{Z}$ intertwining `omegaNat` and `pentagonal`. -/
def omegaNatEquivInt : ℕ ≃ ℤ where
  toFun k := if k % 2 = 0 then -((k / 2 : ℕ) : ℤ) else ((k / 2 + 1 : ℕ) : ℤ)
  invFun m := if m ≤ 0 then 2 * (-m).toNat else 2 * m.toNat - 1
  left_inv k := by
    rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩ <;> dsimp only
    · rw [ite_eq_left (by omega : 2 * n % 2 = 0), show 2 * n / 2 = n by omega,
        ite_eq_left (by omega : -((n : ℤ)) ≤ 0), neg_neg, Int.toNat_natCast]
    · rw [ite_eq_right (by omega : (2 * n + 1) % 2 ≠ 0), show (2 * n + 1) / 2 = n by omega,
        ite_eq_right (by omega : ¬ (((n + 1 : ℕ) : ℤ) ≤ 0)), Int.toNat_natCast]; omega
  right_inv m := by
    dsimp only; by_cases hm : m ≤ 0
    · rw [ite_eq_left hm, ite_eq_left (by omega), show 2 * (-m).toNat / 2 = (-m).toNat by omega]
      omega
    · rw [ite_eq_right hm, ite_eq_right (by omega), show (2 * m.toNat - 1) / 2 + 1 = m.toNat by
        omega]; omega
private lemma omegaNatEquivInt_apply (k : ℕ) : omegaNatEquivInt k = if k % 2 = 0 then -((k / 2 : ℕ)
    : ℤ) else ((k / 2 + 1 : ℕ) : ℤ) := rfl
theorem omegaNat_eq_pentagonal_equiv (k : ℕ) : omegaNat k = pentagonal (omegaNatEquivInt k) := by
  rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
  · rw [omegaNat_two_mul_eq_pentagonal, omegaNatEquivInt_apply, ite_eq_left (by omega),
      Nat.mul_div_right _ two_pos]
  · rw [show 2 * n + 1 = 2 * (n + 1) - 1 by omega, omegaNat_two_mul_sub_one_eq_pentagonal
      (Nat.succ_pos n), omegaNatEquivInt_apply, ite_eq_right (by omega)]
    rw [show (2 * (n + 1) - 1) / 2 = n by omega]
theorem pentagonal_eq_omegaNat_symm (m : ℤ) : pentagonal m = omegaNat (omegaNatEquivInt.symm m) :=
    by
  rw [omegaNat_eq_pentagonal_equiv, omegaNatEquivInt.apply_symm_apply]
/-- `omegaNat` on $\mathbb{N}$ and `pentagonal` on $\mathbb{Z}$ have identical ranges. -/
theorem range_omegaNat_eq_range_pentagonal : Set.range omegaNat = Set.range pentagonal := by
  ext m; simp only [Set.mem_range]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨omegaNatEquivInt k, by rwa [← omegaNat_eq_pentagonal_equiv]⟩,
    fun ⟨z, hz⟩ ↦ ⟨omegaNatEquivInt.symm z, by rwa [← pentagonal_eq_omegaNat_symm]⟩⟩
theorem setOf_exists_omegaNat_eq : { m : ℕ | ∃ k : ℕ, omegaNat k = m } = { m : ℕ | ∃ k : ℤ,
    pentagonal k = m } := range_omegaNat_eq_range_pentagonal
theorem setOf_exists_omegaNat_eq_int : { m : ℕ | ∃ k : ℕ, omegaNat k = m } = { m : ℕ | ∃ k : ℤ,
    (pentagonal k : ℤ) = (m : ℤ) } := by
  ext m; simp only [Set.mem_ofPred_eq, Nat.cast_inj]
  exact Set.ext_iff.mp range_omegaNat_eq_range_pentagonal m
/-- Bilateral generalized pentagonal number $\omega_k = k(3k - 1)/2 \in \mathbb{Z}$. -/
@[expose] def omegaInt (k : ℤ) : ℤ := k * (3 * k - 1) / 2
theorem omegaInt_def (k : ℤ) : omegaInt k = k * (3 * k - 1) / 2 := rfl
@[simp, grind =] theorem omegaInt_eq_natCast_pentagonal (k : ℤ) : omegaInt k = (pentagonal k : ℤ) :=
    (natCast_pentagonal k).symm
theorem two_mul_omegaInt (k : ℤ) : 2 * omegaInt k = k * (3 * k - 1) := by
  rw [omegaInt_eq_natCast_pentagonal, two_mul_natCast_pentagonal]
theorem omegaInt_nonneg (k : ℤ) : 0 ≤ omegaInt k := by
  rw [omegaInt_eq_natCast_pentagonal]; exact Nat.cast_nonneg _
theorem omegaInt_injective : Function.Injective omegaInt :=
  fun _ _ h ↦ pentagonal_injective (Nat.cast_injective (R := ℤ) (by simpa using h))
/-- Triangular numbers $\Delta_k = k(k + 1) / 2$ for $k \in \mathbb{N}$. -/
@[expose] def triangularNat (k : ℕ) : ℕ := k * (k + 1) / 2
theorem triangularNat_def (k : ℕ) : triangularNat k = k * (k + 1) / 2 := rfl
@[simp, grind =] theorem triangularNat_zero : triangularNat 0 = 0 := rfl
@[simp, grind =] theorem triangularNat_one : triangularNat 1 = 1 := rfl
theorem two_mul_triangularNat (k : ℕ) : 2 * triangularNat k = k * (k + 1) := Nat.mul_div_cancel'
    (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
theorem triangularNat_succ (k : ℕ) : triangularNat (k + 1) = triangularNat k + (k + 1) := by
  have h1 := two_mul_triangularNat (k + 1); have h2 := two_mul_triangularNat k; nlinarith
theorem strictMono_triangularNat : StrictMono triangularNat := strictMono_nat_of_lt_succ fun k
    ↦ by rw [triangularNat_succ]; omega
theorem strictMonoOn_triangularNat : StrictMonoOn triangularNat (Set.Ici 1) :=
    strictMono_triangularNat.strictMonoOn _
theorem triangularNat_injective : Function.Injective triangularNat :=
    strictMono_triangularNat.injective
end Papers.arxiv_2505_19991
