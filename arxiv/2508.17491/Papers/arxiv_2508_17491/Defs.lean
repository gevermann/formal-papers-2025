module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E Andrews, Moshe Newman, "A
   Refinement of the Crank-Mex Theorem", arXiv:2508.17491, https://arxiv.org/abs/2508.17491,
   DOI: https://doi.org/10.1007/s11139-025-01236-x. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.Basic
public import PaperLib.Combinatorics.Enumerative.PartitionStats
public import PaperLib.Combinatorics.Young.FrobeniusSymbol

/-!
# Definitions for Andrews--Newman: Crank, Mex, and Generating Functions

Core definitions and basic API for the Andrews--Newman refinement of the Crank--Mex theorem
(`arXiv:2508.17491`, Sections 1--2).

## Main declarations

* `Papers.arxiv_2508_17491.onesCount`, `Papers.arxiv_2508_17491.gtOnesCount`,
  `Papers.arxiv_2508_17491.crank`: $\omega(\pi)$, $\eta(\pi)$, and Dyson's crank $c(\pi)$.
* `Papers.arxiv_2508_17491.nonOnePartsCount`: number of parts of a partition exceeding `1`.
* `Papers.arxiv_2508_17491.nonnegCrankCount`, `Papers.arxiv_2508_17491.oddMexCount`,
  `Papers.arxiv_2508_17491.totalNonnegCrankCount`,
  `Papers.arxiv_2508_17491.totalOddMexCount`: refined and total partition counts.
* `Papers.arxiv_2508_17491.gaussianBinom`: piecewise Gaussian $q$-binomial coefficient
  $\genfrac{[}{]}{0pt}{}{A}{B}_q$ for integers $A, B \in \mathbb{Z}$.
* `Papers.arxiv_2508_17491.mexGenFun`, `Papers.arxiv_2508_17491.crankGenFun`: the bivariate
  generating functions $M(z, q)$ and $K(z, q)$.

## Source correspondence

* `Crank-Mex_Theorem.tex`:
  - Eq.: `onesCount`, `gtOnesCount`, `crank`.
  - `\label{thm1}`, `\label{thm2}`: `nonOnePartsCount`, `nonnegCrankCount`, `oddMexCount`,
    `totalNonnegCrankCount`, `totalOddMexCount`.
  - `\label{section2}`: `gaussianBinom`, `mexGenFun`, `crankGenFun`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_17491

open scoped Finset

/-! ### Partition statistics: $\omega(\pi)$, $\eta(\pi)$, crank $c(\pi)$, and parts $> 1$ -/

/-- Number of ones $\omega(\pi)$ appearing in an integer partition `p`. -/
def onesCount {n : ℕ} (p : n.Partition) : ℕ :=
  p.parts.count 1

theorem onesCount_def {n : ℕ} (p : n.Partition) :
    onesCount p = p.parts.count 1 := by
  rfl

@[simp]
theorem onesCount_zero (p : Nat.Partition 0) : onesCount p = 0 := by
  simp [onesCount_def, Nat.Partition.partition_zero_parts]

theorem onesCount_le {n : ℕ} (p : n.Partition) : onesCount p ≤ n := by
  rw [onesCount_def, Multiset.count_eq_card_filter_eq]
  have h1 : (p.parts.filter (1 = ·)).card ≤ (p.parts.filter (1 = ·)).sum := by
    induction p.parts using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      by_cases ha : 1 = a
      · subst ha; simp; omega
      · simp [ha, ih]
  have h2 : (p.parts.filter (1 = ·)).sum ≤ p.parts.sum := by
    have hsub := congrArg Multiset.sum (Multiset.filter_add_not (1 = ·) p.parts)
    rw [Multiset.sum_add] at hsub
    omega
  rw [p.parts_sum] at h2
  exact h1.trans h2

/-- Number of parts $\eta(\pi)$ of a partition `p` that are strictly greater than `onesCount p`. -/
def gtOnesCount {n : ℕ} (p : n.Partition) : ℕ :=
  (p.parts.filter (onesCount p < ·)).card

theorem gtOnesCount_def {n : ℕ} (p : n.Partition) :
    gtOnesCount p = (p.parts.filter (onesCount p < ·)).card := by
  rfl

@[simp]
theorem gtOnesCount_zero (p : Nat.Partition 0) : gtOnesCount p = 0 := by
  simp [gtOnesCount_def, Nat.Partition.partition_zero_parts]

/-- Dyson's crank $c(\pi)$ of an integer partition `p`: equal to `p.largestPart` when
`onesCount p = 0`, and `gtOnesCount p - onesCount p` when `onesCount p > 0`. -/
def crank {n : ℕ} (p : n.Partition) : ℤ :=
  if onesCount p = 0 then (p.largestPart : ℤ) else (gtOnesCount p : ℤ) - (onesCount p : ℤ)

theorem crank_def {n : ℕ} (p : n.Partition) :
    crank p = if onesCount p = 0 then (p.largestPart : ℤ)
      else (gtOnesCount p : ℤ) - (onesCount p : ℤ) := by
  rfl

@[simp]
theorem crank_of_onesCount_eq_zero {n : ℕ} {p : n.Partition} (h : onesCount p = 0) :
    crank p = (p.largestPart : ℤ) := by
  simp [crank_def, h]

theorem crank_of_onesCount_pos {n : ℕ} {p : n.Partition} (h : 0 < onesCount p) :
    crank p = (gtOnesCount p : ℤ) - (onesCount p : ℤ) := by
  simp [crank_def, h.ne']

theorem crank_zero (p : Nat.Partition 0) : crank p = 0 := by
  simp

@[simp]
theorem crank_one (p : Nat.Partition 1) : crank p = -1 := by
  have hw : onesCount p = 1 := by simp [onesCount_def]
  have he : gtOnesCount p = 0 := by simp [gtOnesCount_def, hw]
  rw [crank_of_onesCount_pos (by omega), hw, he]
  norm_num

theorem nonneg_crank_of_onesCount_eq_zero {n : ℕ} {p : n.Partition} (h : onesCount p = 0) :
    0 ≤ crank p := by
  rw [crank_of_onesCount_eq_zero h]
  exact Int.natCast_nonneg _

theorem nonneg_crank_iff_of_onesCount_pos {n : ℕ} {p : n.Partition} (h : 0 < onesCount p) :
    0 ≤ crank p ↔ onesCount p ≤ gtOnesCount p := by
  rw [crank_of_onesCount_pos h, sub_nonneg, Int.ofNat_le]

/-- Number of parts of an integer partition `p` that are not equal to `1` (equivalently `> 1`). -/
def nonOnePartsCount {n : ℕ} (p : n.Partition) : ℕ :=
  (p.parts.filter (1 < ·)).card

theorem nonOnePartsCount_def {n : ℕ} (p : n.Partition) :
    nonOnePartsCount p = (p.parts.filter (1 < ·)).card := by
  rfl

theorem nonOnePartsCount_eq_filter_ne_one {n : ℕ} (p : n.Partition) :
    nonOnePartsCount p = (p.parts.filter (· ≠ 1)).card := by
  rw [nonOnePartsCount_def]
  congr 1
  exact Multiset.filter_congr fun a ha ↦ by have := p.parts_pos ha; omega

@[simp]
theorem nonOnePartsCount_zero (p : Nat.Partition 0) : nonOnePartsCount p = 0 := by
  simp [nonOnePartsCount_def, Nat.Partition.partition_zero_parts]

theorem nonOnePartsCount_add_onesCount {n : ℕ} (p : n.Partition) :
    nonOnePartsCount p + onesCount p = p.parts.card := by
  rw [nonOnePartsCount_eq_filter_ne_one, onesCount_def, Multiset.count_eq_card_filter_eq]
  have heq : p.parts.filter (1 = ·) = p.parts.filter (· = 1) :=
    Multiset.filter_congr fun _ _ ↦ eq_comm
  rw [heq, ← Multiset.card_add, add_comm, Multiset.filter_add_not]

private lemma card_le_sum_of_one_le {s : Multiset ℕ} (hs : ∀ a ∈ s, 1 ≤ a) : s.card ≤ s.sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp] at hs
    simp only [Multiset.card_cons, Multiset.sum_cons]
    have := ih hs.2
    omega

theorem nonOnePartsCount_le {n : ℕ} (p : n.Partition) : nonOnePartsCount p ≤ n := by
  rw [nonOnePartsCount_def]
  have h1 : (p.parts.filter (1 < ·)).card ≤ (p.parts.filter (1 < ·)).sum :=
    card_le_sum_of_one_le fun a ha ↦ (Multiset.mem_filter.mp ha).2.le
  have h2 : (p.parts.filter (1 < ·)).sum ≤ p.parts.sum := by
    have hsub := congrArg Multiset.sum (Multiset.filter_add_not (1 < ·) p.parts)
    rw [Multiset.sum_add] at hsub
    omega
  rw [p.parts_sum] at h2
  exact h1.trans h2

/-! ### Partition counts for Theorems 1 and 2 -/

/-- Number of partitions of `n` with nonnegative crank and `k` parts that are not ones. -/
def nonnegCrankCount (n k : ℕ) : ℕ :=
  #{p : n.Partition | 0 ≤ crank p ∧ nonOnePartsCount p = k}

theorem nonnegCrankCount_def (n k : ℕ) :
    nonnegCrankCount n k = #{p : n.Partition | 0 ≤ crank p ∧ nonOnePartsCount p = k} := by
  rfl

theorem nonnegCrankCount_eq_natCard (n k : ℕ) :
    nonnegCrankCount n k = Nat.card {p : n.Partition // 0 ≤ crank p ∧ nonOnePartsCount p = k} := by
  rw [nonnegCrankCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Number of partitions of `n` with odd minimal excludant and `k` parts that are not ones. -/
noncomputable def oddMexCount (n k : ℕ) : ℕ :=
  Nat.card {p : n.Partition // Odd p.mex ∧ nonOnePartsCount p = k}

theorem oddMexCount_def (n k : ℕ) :
    oddMexCount n k = Nat.card {p : n.Partition // Odd p.mex ∧ nonOnePartsCount p = k} := by
  rfl

/-- Total number of partitions of `n` with nonnegative crank. -/
def totalNonnegCrankCount (n : ℕ) : ℕ :=
  #{p : n.Partition | 0 ≤ crank p}

theorem totalNonnegCrankCount_def (n : ℕ) :
    totalNonnegCrankCount n = #{p : n.Partition | 0 ≤ crank p} := by
  rfl

theorem totalNonnegCrankCount_eq_natCard (n : ℕ) :
    totalNonnegCrankCount n = Nat.card {p : n.Partition // 0 ≤ crank p} := by
  rw [totalNonnegCrankCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Total number of partitions of `n` with odd minimal excludant. -/
noncomputable def totalOddMexCount (n : ℕ) : ℕ :=
  Nat.card {p : n.Partition // Odd p.mex}

theorem totalOddMexCount_def (n : ℕ) :
    totalOddMexCount n = Nat.card {p : n.Partition // Odd p.mex} := by
  rfl

theorem nonnegCrankCount_eq_zero_of_lt {n k : ℕ} (hk : n < k) : nonnegCrankCount n k = 0 := by
  rw [nonnegCrankCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ h
  exact absurd (h.2 ▸ nonOnePartsCount_le p) (not_le.mpr hk)

theorem oddMexCount_eq_zero_of_lt {n k : ℕ} (hk : n < k) : oddMexCount n k = 0 := by
  rw [oddMexCount_def, Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨p, hp⟩ ↦ ?_⟩
  exact absurd (hp.2 ▸ nonOnePartsCount_le p) (not_le.mpr hk)

theorem totalNonnegCrankCount_eq_sum (n : ℕ) :
    totalNonnegCrankCount n = ∑ k ∈ Finset.range (n + 1), nonnegCrankCount n k := by
  rw [totalNonnegCrankCount_def]
  simp_rw [nonnegCrankCount_def]
  have hpart :
      (Finset.univ.filter fun p : n.Partition ↦ 0 ≤ crank p) =
        (Finset.range (n + 1)).biUnion fun k ↦
          Finset.univ.filter fun p : n.Partition ↦ 0 ≤ crank p ∧ nonOnePartsCount p = k := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range]
    exact ⟨fun h ↦ ⟨nonOnePartsCount p, Nat.lt_succ_of_le (nonOnePartsCount_le p), h, rfl⟩,
      fun ⟨_, _, h, _⟩ ↦ h⟩
  rw [hpart, Finset.card_biUnion]
  intro i _ j _ hij
  rw [Function.onFun, Finset.disjoint_left]
  intro p hp1 hp2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
  exact hij (hp1.2.symm.trans hp2.2)

theorem totalOddMexCount_eq_sum (n : ℕ) :
    totalOddMexCount n = ∑ k ∈ Finset.range (n + 1), oddMexCount n k := by
  classical
  rw [totalOddMexCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [oddMexCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hpart :
      (Finset.univ.filter fun p : n.Partition ↦ Odd p.mex) =
        (Finset.range (n + 1)).biUnion fun k ↦
          Finset.univ.filter fun p : n.Partition ↦ Odd p.mex ∧ nonOnePartsCount p = k := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range]
    exact ⟨fun h ↦ ⟨nonOnePartsCount p, Nat.lt_succ_of_le (nonOnePartsCount_le p), h, rfl⟩,
      fun ⟨_, _, h, _⟩ ↦ h⟩
  rw [hpart, Finset.card_biUnion]
  intro i _ j _ hij
  rw [Function.onFun, Finset.disjoint_left]
  intro p hp1 hp2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
  exact hij (hp1.2.symm.trans hp2.2)

/-! ### Piecewise Gaussian $q$-binomial coefficients and generating functions -/

/-- Piecewise integer-indexed Gaussian $q$-binomial coefficient $\genfrac{[}{]}{0pt}{}{A}{B}_q$,
equal to `0` when `B < 0` or `B > A`, and `QAnalogue.qBinom q A.toNat B.toNat` when `0 ≤ B ≤ A`. -/
def gaussianBinom {R : Type*} [CommRing R] (q : R) (A B : ℤ) : R :=
  if 0 ≤ B ∧ B ≤ A then QAnalogue.qBinom q A.toNat B.toNat else 0

theorem gaussianBinom_def {R : Type*} [CommRing R] (q : R) (A B : ℤ) :
    gaussianBinom q A B = if 0 ≤ B ∧ B ≤ A then QAnalogue.qBinom q A.toNat B.toNat else 0 := by
  rfl

@[simp]
theorem gaussianBinom_of_neg {R : Type*} [CommRing R] (q : R) {A B : ℤ} (hB : B < 0) :
    gaussianBinom q A B = 0 := by
  rw [gaussianBinom_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_le.mpr hB)

@[simp]
theorem gaussianBinom_of_gt {R : Type*} [CommRing R] (q : R) {A B : ℤ} (hBA : A < B) :
    gaussianBinom q A B = 0 := by
  rw [gaussianBinom_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le.mpr hBA)

@[simp]
theorem gaussianBinom_natCast {R : Type*} [CommRing R] (q : R) (A B : ℕ) :
    gaussianBinom q (A : ℤ) (B : ℤ) = QAnalogue.qBinom q A B := by
  rw [gaussianBinom_def]
  split_ifs with h
  · simp
  · have hlt : A < B := by omega
    exact (QAnalogue.qBinom_eq_zero_of_lt q hlt).symm

/-- Bivariate generating function $M(z, q)$ for partitions with odd minimal excludant,
where `q` tracks the partitioned number and `z` tracks the number of parts `> 1`. -/
noncomputable def mexGenFun (z q : ℂ) : ℂ :=
  (TauCeti.qPochhammerInf (z * q ^ 2) q)⁻¹ +
    ∑' n : ℕ,
      z ^ (2 * n + 1) * q ^ ((n + 1) * (2 * n + 3)) * (1 - z * q ^ (2 * n + 3)) /
        ((1 - q) * TauCeti.qPochhammerInf (z * q ^ 2) q)

theorem mexGenFun_def (z q : ℂ) :
    mexGenFun z q =
      (TauCeti.qPochhammerInf (z * q ^ 2) q)⁻¹ +
        ∑' n : ℕ,
          z ^ (2 * n + 1) * q ^ ((n + 1) * (2 * n + 3)) * (1 - z * q ^ (2 * n + 3)) /
            ((1 - q) * TauCeti.qPochhammerInf (z * q ^ 2) q) := by
  rfl

/-- Bivariate generating function $K(z, q)$ for partitions with nonnegative crank,
where `q` tracks the partitioned number and `z` tracks the number of parts `> 1`. -/
noncomputable def crankGenFun (z q : ℂ) : ℂ :=
  (1 - z * q) +
    (∑' n : ℕ, z * q ^ (n + 1) / TauCeti.qPochhammer (z * q ^ 2) q n) +
    ∑' n : ℕ,
      q ^ (n + 1) / TauCeti.qPochhammer (z * q ^ 2) q n *
        ∑' m : ℕ,
          z ^ (m + n + 1) * q ^ ((m + n + 1) * (n + 2)) / TauCeti.qPochhammer q q (m + n + 1)

theorem crankGenFun_def (z q : ℂ) :
    crankGenFun z q =
      (1 - z * q) +
        (∑' n : ℕ, z * q ^ (n + 1) / TauCeti.qPochhammer (z * q ^ 2) q n) +
        ∑' n : ℕ,
          q ^ (n + 1) / TauCeti.qPochhammer (z * q ^ 2) q n *
            ∑' m : ℕ,
              z ^ (m + n + 1) * q ^ ((m + n + 1) * (n + 2)) /
                TauCeti.qPochhammer q q (m + n + 1) := by
  rfl

end Papers.arxiv_2508_17491
