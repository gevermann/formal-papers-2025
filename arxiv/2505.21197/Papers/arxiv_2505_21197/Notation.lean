module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Frixione, "Some identities which
   involve Stirling numbers", arXiv:2505.21197 (v1), https://arxiv.org/abs/2505.21197v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.Combinatorics.Enumerative.Stirling
public import PaperLib.Combinatorics.Enumerative.Twelvefold
public import PaperLib.Combinatorics.Enumerative.WeakComposition
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Combinatorics.Enumerative.Pentagonal.Basic
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.RingTheory.PowerSeries.Order

/-!
# Section 1 Notation, Partition Sets, and Multiplicity Bijection

This file formalizes Section 1 of Stefano Frixione,
*Some identities which involve Stirling numbers* (`arXiv:2505.21197v1`).

## Main declarations

- Binomial and Stirling characterizations matching eqs. `(\ref{defs})` and `(\ref{sS1})`:
  `choose_eq_coeff_one_add_X_pow`, `stirlingFirst_eq_coeff_ascPochhammer`,
  `stirlingFirst_eq_card_perm_orbitCount`, `stirlingSecond_eq_card_finpartition`,
  `pow_eq_sum_stirlingSecond_descPochhammer`, `signedStirlingFirst_eq_neg_one_pow`.
- Unordered and ordered integer partitions `\Pi^{(p)}` (`Nat.Partition p`) and `\oPi^{(p)}`
  (`Composition p`): `card_composition_eq_formula`, `ofComposition_surjective`,
  `card_partition_le_card_composition`, `partitionSeries_mul_tprod_one_sub_eq_one`, and exact
  partition numbers `card_partition_zero`, `card_partition_one`, `card_partition_two`,
  `card_partition_three`, `card_partition_four`, `card_partition_five`, `card_partition_six`.
- Ordered `q`-tuples summing to `p`, `\oPi^{(p,q)}`: `antidiagonalTupleEquivWeakCompositions`,
  `card_antidiagonalTuple_eq_choose` (`(\ref{brhodef})`).
- Multiplicity representation `K^{(p)}` of `\Pi^{(p)}`: `multiplicitySet`,
  `mem_multiplicitySet_iff`, `partitionEquivMultiplicitySet`, and `card_multiplicitySet`
  (`(\ref{kq1})`--`(\ref{kq2})`).

## Source correspondence

- `strid.tex:311`, `strid.tex:329`,
  `strid.tex:333`--`strid.tex:382`, `strid.tex:384`--`strid.tex:410`,
  `strid.tex:412`--`strid.tex:426`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_21197

open Finset Polynomial
open scoped PowerSeries PowerSeries.WithPiTopology

/-! ### Binomial coefficients and Stirling numbers (`\ref{defs}`, `\ref{sS1}`) -/

section BasicDefs

/-- Binomial coefficient $\binom{n}{k}$ as the coefficient of $X^k$ in $(1 + X)^n$. -/
theorem choose_eq_coeff_one_add_X_pow (n k : ℕ) :
    (n.choose k : ℤ) = (((1 + Polynomial.X : ℤ[X]) ^ n).coeff k) := by
  rw [add_comm, Polynomial.coeff_X_add_one_pow]

/-- Unsigned Stirling number of the first kind $\genfrac{[}{]}{0pt}{}{n}{k}$ as the coefficient
of $X^k$ in the rising factorial $X^{(n)}$. -/
theorem stirlingFirst_eq_coeff_ascPochhammer (n k : ℕ) :
    (Nat.stirlingFirst n k : ℤ) = (ascPochhammer ℤ n).coeff k := by
  simp [coeff_ascPochhammer]

/-- Combinatorial interpretation of $\genfrac{[}{]}{0pt}{}{n}{k}$ as the number of permutations of
`Fin n` having exactly `k` disjoint cycles (orbits). -/
theorem stirlingFirst_eq_card_perm_orbitCount (n k : ℕ) :
    Nat.stirlingFirst n k =
      #{σ : Equiv.Perm (Fin n) | TauCeti.orbitCount σ = k} := by
  simpa using (Equiv.Perm.card_filter_orbitCount_eq (α := Fin n) k).symm

/-- Combinatorial interpretation of $\genfrac{\{}{\}}{0pt}{}{n}{k}$ as the number of partitions of
`Finset.univ : Finset (Fin n)` into `k` nonempty blocks. -/
theorem stirlingSecond_eq_card_finpartition (n k : ℕ) :
    Nat.stirlingSecond n k =
      #{P : Finpartition (Finset.univ : Finset (Fin n)) | P.parts.card = k} := by
  simpa using (Finpartition.card_filter_card_parts_eq (Finset.univ : Finset (Fin n)) k).symm

/-- Polynomial expansion
$X^n = \sum_{k=0}^n \genfrac{\{}{\}}{0pt}{}{n}{k} X_{(k)}$ in terms of falling factorials. -/
theorem pow_eq_sum_stirlingSecond_descPochhammer (R : Type*) [Ring R] (n : ℕ) :
    (Polynomial.X : R[X]) ^ n =
      ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : R) • descPochhammer R k :=
  X_pow_eq_sum_stirlingSecond_descPochhammer R n

/-- Signed Stirling number of the first kind
$s(n, k) = (-1)^{n - k} \genfrac{[}{]}{0pt}{}{n}{k}$. -/
theorem signedStirlingFirst_eq_neg_one_pow (n k : ℕ) :
    Nat.signedStirlingFirst n k = (-1 : ℤ) ^ (n - k) * (Nat.stirlingFirst n k : ℤ) :=
  Nat.signedStirlingFirst_def n k

end BasicDefs

/-! ### Unordered and ordered integer partitions (`\Pi^{(p)}`, `\oPi^{(p)}`) -/

section PartitionsAndCompositions

/-- Cardinality of ordered integer partitions $\overline{\Pi}^{(p)}$ equals
$(1 - \delta_{0p}) 2^{p-1} + \delta_{0p}$. -/
theorem card_composition_eq_formula (p : ℕ) :
    Fintype.card (Composition p) = (1 - if p = 0 then 1 else 0) * 2 ^ (p - 1) +
      if p = 0 then 1 else 0 := by
  rw [composition_card]
  cases p with
  | zero => simp
  | succ p => simp

/-- Every ordered integer partition projects surjectively to an unordered integer partition via
`Nat.Partition.ofComposition`. -/
theorem ofComposition_surjective (p : ℕ) :
    Function.Surjective (Nat.Partition.ofComposition p) :=
  Nat.Partition.ofComposition_surj

/-- Hence the number of ordered partitions dominates the number of unordered partitions:
$\bar{\rho}(p) \ge \rho(p)$. -/
theorem card_partition_le_card_composition (p : ℕ) :
    Fintype.card (Nat.Partition p) ≤ Fintype.card (Composition p) :=
  Fintype.card_le_of_surjective (Nat.Partition.ofComposition p) (ofComposition_surjective p)

/-- Euler's infinite-product identity for the partition generating series in `R⟦X⟧`:
$\Bigl(\sum_{p=0}^\infty \rho(p) X^p\Bigr) \prod_{j=1}^\infty (1 - X^j) = 1$. -/
theorem partitionSeries_mul_tprod_one_sub_eq_one (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    Nat.Partition.partitionSeries R * ∏' i : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (i + 1)) = 1 := by
  rw [PowerSeries.WithPiTopology.tprod_one_sub_X_pow R,
    Nat.Partition.partitionSeries_mul_pentagonalSeries R]

private lemma pentagonal_le_six_iff (k : ℤ) :
    pentagonal k ≤ 6 ↔ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by
  have h2 := two_mul_natCast_pentagonal k
  constructor
  · intro hk
    have hle : k * (3 * k - 1) ≤ 12 := by omega
    have hk_bounds : -1 ≤ k ∧ k ≤ 2 := by
      constructor <;> by_contra! hbad
      · have : 13 ≤ k * (3 * k - 1) := by nlinarith
        omega
      · have : 13 ≤ k * (3 * k - 1) := by nlinarith
        omega
    omega
  · rintro (rfl | rfl | rfl | rfl)
    · have h := two_mul_natCast_pentagonal (-1)
      norm_num at h
      exact_mod_cast (by omega : (pentagonal (-1) : ℤ) ≤ 6)
    · have h := two_mul_natCast_pentagonal 0
      norm_num at h
      exact_mod_cast (by omega : (pentagonal 0 : ℤ) ≤ 6)
    · have h := two_mul_natCast_pentagonal 1
      norm_num at h
      exact_mod_cast (by omega : (pentagonal 1 : ℤ) ≤ 6)
    · have h := two_mul_natCast_pentagonal 2
      norm_num at h
      exact_mod_cast (by omega : (pentagonal 2 : ℤ) ≤ 6)

private lemma pentagonal_one : pentagonal 1 = 1 := by
  have h := two_mul_natCast_pentagonal 1
  omega

private lemma pentagonal_neg_one : pentagonal (-1) = 2 := by
  have h := two_mul_natCast_pentagonal (-1)
  omega

private lemma pentagonal_two : pentagonal 2 = 5 := by
  have h := two_mul_natCast_pentagonal 2
  omega

private lemma filter_pentagonal_le_four (n : ℕ) (hn1 : 2 ≤ n) (hn2 : n ≤ 4) :
    (Finset.Icc (-(n : ℤ)) n).filter (fun k ↦ k ≠ 0 ∧ pentagonal k ≤ n) = {-1, 1} := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hk0, hk⟩
    rcases (pentagonal_le_six_iff k).mp (hk.trans (hn2.trans (by decide))) with
      rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd rfl hk0
    · exact Or.inr rfl
    · rw [pentagonal_two] at hk; omega
  · rintro (rfl | rfl)
    · refine ⟨⟨by omega, by omega⟩, by decide, ?_⟩
      rw [pentagonal_neg_one]; omega
    · refine ⟨⟨by omega, by omega⟩, by decide, ?_⟩
      rw [pentagonal_one]; omega

private lemma filter_pentagonal_five_six (n : ℕ) (hn1 : 5 ≤ n) (hn2 : n ≤ 6) :
    (Finset.Icc (-(n : ℤ)) n).filter (fun k ↦ k ≠ 0 ∧ pentagonal k ≤ n) = {-1, 1, 2} := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hk0, hk⟩
    rcases (pentagonal_le_six_iff k).mp (hk.trans hn2) with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd rfl hk0
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · refine ⟨⟨by omega, by omega⟩, by decide, ?_⟩
      rw [pentagonal_neg_one]; omega
    · refine ⟨⟨by omega, by omega⟩, by decide, ?_⟩
      rw [pentagonal_one]; omega
    · refine ⟨⟨by omega, by omega⟩, by decide, ?_⟩
      rw [pentagonal_two]; omega

/-- Partition count $\rho(0) = 1$, matching the constant term of the partition series. -/
theorem card_partition_zero : Fintype.card (Nat.Partition 0) = 1 :=
  Fintype.card_unique

/-- Partition count $\rho(1) = 1$. -/
theorem card_partition_one : Fintype.card (Nat.Partition 1) = 1 :=
  Fintype.card_unique

/-- Partition count $\rho(2) = 2$. -/
theorem card_partition_two : Fintype.card (Nat.Partition 2) = 2 := by
  have h := Nat.Partition.card_partition_eq_sum_pentagonal (n := 2) (by decide)
  rw [filter_pentagonal_le_four 2 (by decide) (by decide)] at h
  rw [Finset.sum_insert (by decide), Finset.sum_singleton] at h
  rw [pentagonal_neg_one, pentagonal_one, card_partition_zero, card_partition_one] at h
  norm_num [Int.negOnePow] at h
  omega

/-- Partition count $\rho(3) = 3$. -/
theorem card_partition_three : Fintype.card (Nat.Partition 3) = 3 := by
  have h := Nat.Partition.card_partition_eq_sum_pentagonal (n := 3) (by decide)
  rw [filter_pentagonal_le_four 3 (by decide) (by decide)] at h
  rw [Finset.sum_insert (by decide), Finset.sum_singleton] at h
  rw [pentagonal_neg_one, pentagonal_one, card_partition_one, card_partition_two] at h
  norm_num [Int.negOnePow] at h
  omega

/-- Partition count $\rho(4) = 5$. -/
theorem card_partition_four : Fintype.card (Nat.Partition 4) = 5 := by
  have h := Nat.Partition.card_partition_eq_sum_pentagonal (n := 4) (by decide)
  rw [filter_pentagonal_le_four 4 (by decide) (by decide)] at h
  rw [Finset.sum_insert (by decide), Finset.sum_singleton] at h
  rw [pentagonal_neg_one, pentagonal_one, card_partition_two, card_partition_three] at h
  norm_num [Int.negOnePow] at h
  omega

/-- Partition count $\rho(5) = 7$. -/
theorem card_partition_five : Fintype.card (Nat.Partition 5) = 7 := by
  have h := Nat.Partition.card_partition_eq_sum_pentagonal (n := 5) (by decide)
  rw [filter_pentagonal_five_six 5 (by decide) (by decide)] at h
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
  rw [pentagonal_neg_one, pentagonal_one, pentagonal_two, card_partition_zero, card_partition_three,
    card_partition_four] at h
  norm_num [Int.negOnePow] at h
  omega

/-- Partition count $\rho(6) = 11$. -/
theorem card_partition_six : Fintype.card (Nat.Partition 6) = 11 := by
  have h := Nat.Partition.card_partition_eq_sum_pentagonal (n := 6) (by decide)
  rw [filter_pentagonal_five_six 6 (by decide) (by decide)] at h
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
  rw [pentagonal_neg_one, pentagonal_one, pentagonal_two, card_partition_one, card_partition_four,
    card_partition_five] at h
  norm_num [Int.negOnePow] at h
  omega

end PartitionsAndCompositions

/-! ### Ordered partitions with fixed number of possibly zero parts (`\oPi^{(p, q)}`) -/

section FixedLengthWeakPartitions

/-- Equivalence between `Finset.Nat.antidiagonalTuple q p` and `Combinatorics.weakCompositions q p`,
identifying ordered `q`-tuples of nonnegative integers summing to `p` with weak compositions. -/
@[expose] def antidiagonalTupleEquivWeakCompositions (p q : ℕ) :
    {x : Fin q → ℕ // x ∈ Finset.Nat.antidiagonalTuple q p} ≃
      {L : List ℕ // L ∈ Combinatorics.weakCompositions q p} where
  toFun x := ⟨List.ofFn x.1, Combinatorics.mem_weakCompositions_iff.mpr
    ⟨List.length_ofFn, by
      rw [List.sum_ofFn]
      exact Finset.Nat.mem_antidiagonalTuple.mp x.2⟩⟩
  invFun L := ⟨fun i ↦ L.1.get ⟨i.1, by
      have hlen := (Combinatorics.mem_weakCompositions_iff.mp L.2).1
      omega⟩,
    Finset.Nat.mem_antidiagonalTuple.mpr (by
      have hL := Combinatorics.mem_weakCompositions_iff.mp L.2
      let e : Fin q ≃ Fin L.1.length := (Fin.castOrderIso hL.1.symm).toEquiv
      have hsum : (∑ i : Fin q, L.1.get ⟨i.1, by omega⟩) = ∑ j : Fin L.1.length, L.1.get j :=
        Fintype.sum_equiv e (fun i ↦ L.1.get ⟨i.1, by omega⟩) (fun j ↦ L.1.get j) fun i ↦ rfl
      rw [hsum, ← List.sum_ofFn, List.ofFn_get]
      exact hL.2)⟩
  left_inv x := by
    ext i
    simp
  right_inv L := Subtype.ext (List.ext_getElem
    (by simp [(Combinatorics.mem_weakCompositions_iff.mp L.2).1])
    (fun i h1 h2 ↦ by simp))

@[simp]
theorem antidiagonalTupleEquivWeakCompositions_apply_val (p q : ℕ)
    (x : {x : Fin q → ℕ // x ∈ Finset.Nat.antidiagonalTuple q p}) :
    (antidiagonalTupleEquivWeakCompositions p q x).1 = List.ofFn x.1 := rfl

/-- Cardinality of ordered `q`-tuples summing to `p`: for `1 ≤ q`,
`#(Finset.Nat.antidiagonalTuple q p) = (p + q - 1).choose (q - 1)`. -/
theorem card_antidiagonalTuple_eq_choose (p : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    #(Finset.Nat.antidiagonalTuple q p) = (p + q - 1).choose (q - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hq
  rw [show r + 1 - 1 = r by omega, show p + (r + 1) - 1 = p + r by omega]
  induction r generalizing p with
  | zero =>
    rw [zero_add, Finset.Nat.antidiagonalTuple_one, Finset.card_singleton]
    simp
  | succ r ih =>
    let hbij :
        Finset.Nat.antidiagonalTuple (r + 2) p ≃
          Σ k : Fin (p + 1), Finset.Nat.antidiagonalTuple (r + 1) (p - k.1) :=
      { toFun := fun x ↦ ⟨⟨x.1 0, Nat.lt_succ_of_le (by
            have hx := Finset.Nat.mem_antidiagonalTuple.mp x.2
            rw [Fin.sum_univ_succ] at hx
            omega)⟩,
          ⟨fun i ↦ x.1 i.succ, Finset.Nat.mem_antidiagonalTuple.mpr (by
            have hx := Finset.Nat.mem_antidiagonalTuple.mp x.2
            rw [Fin.sum_univ_succ] at hx
            have hx0 : x.1 0 ≤ p := by omega
            dsimp
            omega)⟩⟩
        invFun := fun y ↦ ⟨Fin.cons y.1.1 y.2.1, Finset.Nat.mem_antidiagonalTuple.mpr (by
            have hy := Finset.Nat.mem_antidiagonalTuple.mp y.2.2
            have hy0 : y.1.1 ≤ p := Nat.lt_succ_iff.mp y.1.2
            rw [Fin.sum_univ_succ, Fin.cons_zero]
            simp only [Fin.cons_succ, hy]
            omega)⟩
        left_inv := fun x ↦ by
          ext i
          refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun y ↦ by
          ext
          · simp
          · simp }
    have hcard : #(Finset.Nat.antidiagonalTuple (r + 2) p) =
        ∑ k ∈ Finset.range (p + 1), #(Finset.Nat.antidiagonalTuple (r + 1) (p - k)) := by
      rw [← Fintype.card_coe, Fintype.card_congr hbij, Fintype.card_sigma,
        ← Fin.sum_univ_eq_sum_range]
      simp [Fintype.card_coe]
    rw [hcard]
    have hsum_ih :
        ∑ k ∈ Finset.range (p + 1), #(Finset.Nat.antidiagonalTuple (r + 1) (p - k)) =
          ∑ k ∈ Finset.range (p + 1), (p - k + r).choose r :=
      Finset.sum_congr rfl fun k _ ↦ ih (p - k) (by omega)
    rw [hsum_ih]
    clear hbij hcard hsum_ih
    induction p with
    | zero => simp
    | succ p ihp =>
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero]
      have hshift :
          ∑ k ∈ Finset.range (p + 1), ((p + 1 - (k + 1) + r).choose r) =
            ∑ k ∈ Finset.range (p + 1), ((p - k + r).choose r) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show p + 1 - (k + 1) = p - k by omega]
      rw [hshift, ihp, show p + 1 + (r + 1) = (p + r + 1) + 1 by omega,
        show p + (r + 1) = p + r + 1 by omega, show p + 1 + r = p + r + 1 by omega,
        Nat.choose_succ_succ (p + r + 1) r, Nat.succ_eq_add_one, add_comm]

end FixedLengthWeakPartitions

/-! ### Multiplicity representation `K^{(p)}` and bijection (`\ref{kq1}`--`\ref{kq2}`) -/

section MultiplicityRepresentation

/-- The multiplicity representation $K^{(p)}$ of integer partitions of $p$: tuples
$(k_1, \dots, k_p)$ with $0 \le k_m \le p$ and $\sum_{m=1}^p m k_m = p$. -/
@[expose] def multiplicitySet (p : ℕ) : Finset (Fin p → ℕ) :=
  (Fintype.piFinset fun _ : Fin p ↦ Finset.range (p + 1)).filter
    (fun k ↦ ∑ m : Fin p, (m.1 + 1) * k m = p)

/-- Definitional unfolding of `multiplicitySet`. -/
theorem multiplicitySet_def (p : ℕ) :
    multiplicitySet p =
      (Fintype.piFinset fun _ : Fin p ↦ Finset.range (p + 1)).filter
        (fun k ↦ ∑ m : Fin p, (m.1 + 1) * k m = p) := rfl

/-- Membership characterization for `multiplicitySet p`: `k m ≤ p` for all `m` and
$\sum_{m=0}^{p-1} (m + 1) k_m = p$. -/
@[simp, grind =]
theorem mem_multiplicitySet_iff {p : ℕ} {k : Fin p → ℕ} :
    k ∈ multiplicitySet p ↔ (∀ m : Fin p, k m ≤ p) ∧ ∑ m : Fin p, (m.1 + 1) * k m = p := by
  simp [multiplicitySet_def]

/-- Equivalence between unordered partitions $\Pi^{(p)}$ and multiplicity vectors $K^{(p)}$. -/
@[expose] def partitionEquivMultiplicitySet (p : ℕ) :
    Nat.Partition p ≃ {k : Fin p → ℕ // k ∈ multiplicitySet p} where
  toFun q := ⟨fun m ↦ q.parts.count (m.1 + 1), mem_multiplicitySet_iff.mpr (by
    have hsum : ∑ m : Fin p, (m.1 + 1) * q.parts.count (m.1 + 1) = p := by
      have hsub : q.parts.toFinset ⊆ Finset.Icc 1 p := fun x hx ↦
        Finset.mem_Icc.mpr ⟨q.parts_pos (Multiset.mem_toFinset.mp hx),
          q.le_of_mem_parts (Multiset.mem_toFinset.mp hx)⟩
      have hcc : ∑ i ∈ Finset.Icc 1 p, i * q.parts.count i = q.parts.sum := by
        rw [Finset.sum_multiset_count]
        simp_rw [smul_eq_mul, mul_comm _ (q.parts.count _)]
        symm
        refine Finset.sum_subset hsub fun x _ hx ↦ ?_
        rw [Multiset.count_eq_zero.mpr (by simpa using hx), zero_mul]
      let e : Finset.Icc 1 p ≃ Fin p :=
        { toFun := fun i ↦ ⟨i.1 - 1, by have := Finset.mem_Icc.mp i.2; omega⟩
          invFun := fun j ↦ ⟨j.1 + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos _, j.2⟩⟩
          left_inv := fun i ↦ by ext; have := Finset.mem_Icc.mp i.2; dsimp; omega
          right_inv := fun _ ↦ rfl }
      calc
        ∑ m : Fin p, (m.1 + 1) * q.parts.count (m.1 + 1)
          = ∑ i : Finset.Icc 1 p, i.1 * q.parts.count i.1 := by
              symm
              refine Fintype.sum_equiv e (fun i ↦ i.1 * q.parts.count i.1)
                (fun m ↦ (m.1 + 1) * q.parts.count (m.1 + 1)) fun i ↦ ?_
              have hi := Finset.mem_Icc.mp i.2
              dsimp [e]
              rw [Nat.sub_add_cancel hi.1]
        _ = ∑ i ∈ Finset.Icc 1 p, i * q.parts.count i :=
              Finset.sum_coe_sort (Finset.Icc 1 p) (fun i ↦ i * q.parts.count i)
        _ = q.parts.sum := hcc
        _ = p := q.parts_sum
    refine ⟨fun m ↦ ?_, hsum⟩
    have h1 : q.parts.count (m.1 + 1) ≤ (m.1 + 1) * q.parts.count (m.1 + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have h2 : (m.1 + 1) * q.parts.count (m.1 + 1) ≤
        ∑ j : Fin p, (j.1 + 1) * q.parts.count (j.1 + 1) :=
      Finset.single_le_sum (f := fun j : Fin p ↦ (j.1 + 1) * q.parts.count (j.1 + 1))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ m)
    omega)⟩
  invFun k :=
    ⟨∑ m : Fin p, Multiset.replicate (k.1 m) (m.1 + 1),
      fun {i} hi ↦ by
        rw [Multiset.mem_sum] at hi
        obtain ⟨m, _, hm⟩ := hi
        rw [(Multiset.eq_of_mem_replicate hm : i = m.1 + 1)]
        exact Nat.succ_pos _,
      by
        have hsum := (mem_multiplicitySet_iff.mp k.2).2
        simpa [Multiset.sum_sum, Multiset.sum_replicate, smul_eq_mul, mul_comm] using hsum⟩
  left_inv q := by
    ext j
    have hj_count :
        (∑ m : Fin p, Multiset.replicate (q.parts.count (m.1 + 1)) (m.1 + 1)).count j =
          q.parts.count j := by
      rw [Multiset.count_sum']
      by_cases hj : 1 ≤ j ∧ j ≤ p
      · let j0 : Fin p := ⟨j - 1, by omega⟩
        rw [Finset.sum_eq_single j0]
        · rw [Multiset.count_replicate]
          split_ifs with h
          · have : j0.1 + 1 = j := by dsimp [j0]; omega
            rw [this]
          · exfalso; apply h; dsimp [j0]; omega
        · intro m _ hm
          rw [Multiset.count_replicate]
          split_ifs with h
          · exfalso; apply hm; ext; dsimp [j0]; omega
          · rfl
        · intro h; exact absurd (Finset.mem_univ j0) h
      · have hzero : Finset.sum Finset.univ (fun m : Fin p ↦
            (Multiset.replicate (q.parts.count (m.1 + 1)) (m.1 + 1)).count j) = 0 := by
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          rw [Multiset.count_replicate]
          split_ifs with h
          · exfalso; apply hj; exact ⟨by omega, by omega⟩
          · rfl
        rw [hzero, eq_comm, Multiset.count_eq_zero]
        intro hmem
        exact hj ⟨q.parts_pos hmem, q.le_of_mem_parts hmem⟩
    exact hj_count
  right_inv k := by
    ext m
    simp only [Multiset.count_sum']
    rw [Finset.sum_eq_single m]
    · rw [Multiset.count_replicate]
      split_ifs with h
      · rfl
      · exfalso; exact h rfl
    · intro j _ hj
      rw [Multiset.count_replicate]
      split_ifs with h
      · exfalso; apply hj; ext; omega
      · rfl
    · intro h; exact absurd (Finset.mem_univ m) h

@[simp]
theorem partitionEquivMultiplicitySet_apply_val (p : ℕ) (q : Nat.Partition p) (m : Fin p) :
    (partitionEquivMultiplicitySet p q).1 m = q.parts.count (m.1 + 1) := rfl

/-- Hence `#(K^{(p)}) = \rho(p) = Fintype.card (Nat.Partition p)`. -/
theorem card_multiplicitySet (p : ℕ) :
    #(multiplicitySet p) = Fintype.card (Nat.Partition p) := by
  rw [← Fintype.card_coe]
  exact (Fintype.card_congr (partitionEquivMultiplicitySet p)).symm

end MultiplicityRepresentation

end Papers.arxiv_2505_21197
