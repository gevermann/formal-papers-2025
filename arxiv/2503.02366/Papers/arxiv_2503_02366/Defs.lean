module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. S. Gireesh, HemanthKumar B, "On
   $7^k$-regular partitions modulo powers of $7$", arXiv:2503.02366,
   https://arxiv.org/abs/2503.02366. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.Combinatorics.Partition.Restricted
public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Core Definitions and Supporting Infrastructure (`arXiv:2503.02366`)

Foundational objects and auxiliary properties for the formalization of D. S. Gireesh and
HemanthKumar B, *On $7^k$-regular partitions modulo powers of $7$* (`arXiv:2503.02366`,
`main.tex`).

## Main declarations

* **Infinite $q$-Pochhammer products**: `etaProd`, `etaProd_one`, `isUnit_etaProd`,
  `expand_etaProd`, `etaProd_eq_tprod`, `hasProd_etaProd`, `partitionSeries_mul_etaProd_one`.
* **$\ell$-regular partitions and generating series**: `regPartitionCount`,
  `regPartitionCount_eq_restrictedCount`, `regPartitionSeries`,
  `regPartitionSeries_mul_etaProd_one`, `regPartitionSeries_eq_etaProd_mul_partitionSeries`.
* **Modular reciprocals and arithmetic-progression shifts**: `lambdaRecip`,
  `twenty_four_mul_lambdaRecip_mod`, `eq_lambdaRecip_of_mod`, and exact divisibility and shift
  lemmas for the progressions in the paper.
* **Garvan's matrix and coefficient vectors**: `garvanM`, `garvanM_rec`, `garvanM_nonneg`,
  `garvanM_eq_zero_of_gt`, `garvanM_eq_zero_of_lt`, `garvanX`, `coeffYOdd`, `coeffYEven`,
  together with finite-support bounds.
* **$7$-adic valuation**: `pi7`, `le_pi7_iff_pow_dvd`, `pi7_mul`, `min_le_pi7_add`,
  `le_pi7_finset_sum`, `le_pi7_finsum`, and `garvanM_pi7_ge`.

## Source correspondence

* `main.tex`:
  - Section 1: $f_r = (q^r; q^r)_\infty$ (`etaProd`), $\lambda_k$ (`lambdaRecip`),
    $x_{k, j}$ (`garvanX`), Tables 1–2 and `\eqref{mij}` (`garvanM`), and $b_\ell(n)$ and
    `\eqref{bl}` (`regPartitionCount`, `regPartitionSeries`, `regPartitionSeries_mul_etaProd_one`).
  - Section 3 (`\label{G11}`–`\label{G12}` and lines 278–284): $y_{\beta, j}^{(2k-1)}$
    (`coeffYOdd`) and $y_{\beta, j}^{(2k)}$ (`coeffYEven`).
  - Section 4 (`\label{pmij}`–`\label{p4i}`): $\pi(n)$ (`pi7`) and valuation bounds
    (`garvanM_pi7_ge`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_02366

open Filter PowerSeries
open scoped PowerSeries.WithPiTopology Topology

/-! ### 1. Infinite $q$-Pochhammer Products `etaProd` -/

/-- The infinite $q$-Pochhammer product $f_r := (q^r; q^r)_\infty = \prod_{m=1}^{\infty}
(1 - q^{rm})$ represented in `R⟦X⟧` as `PowerSeries.expand r hr (PowerSeries.pentagonalSeries R)`.
-/
noncomputable def etaProd (R : Type*) [CommRing R] (r : ℕ) (hr : r ≠ 0 := by positivity) :
    R⟦X⟧ :=
  PowerSeries.expand r hr (PowerSeries.pentagonalSeries R)

/-- Definitional unfolding of `etaProd`. -/
theorem etaProd_def (R : Type*) [CommRing R] (r : ℕ) (hr : r ≠ 0) :
    etaProd R r hr = PowerSeries.expand r hr (PowerSeries.pentagonalSeries R) := rfl

/-- At `r = 1`, `etaProd R 1` equals Euler's pentagonal series `PowerSeries.pentagonalSeries R`. -/
theorem etaProd_one (R : Type*) [CommRing R] :
    etaProd R 1 one_ne_zero = PowerSeries.pentagonalSeries R := by
  simp [etaProd_def]

@[simp]
theorem etaProd_one' (R : Type*) [CommRing R] (h : 1 ≠ 0) :
    etaProd R 1 h = PowerSeries.pentagonalSeries R := by
  simp [etaProd_def]

/-- The constant coefficient of `etaProd R r hr` is `1`. -/
@[simp, grind =]
theorem constantCoeff_etaProd (R : Type*) [CommRing R] (r : ℕ) (hr : r ≠ 0) :
    PowerSeries.constantCoeff (etaProd R r hr) = 1 := by
  simp [etaProd_def]

/-- The `0`-th coefficient of `etaProd R r hr` is `1`. -/
@[simp]
theorem coeff_zero_etaProd (R : Type*) [CommRing R] (r : ℕ) (hr : r ≠ 0) :
    (etaProd R r hr).coeff 0 = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_etaProd]

/-- For every nonzero `r : ℕ`, `etaProd R r hr` is a unit in `R⟦X⟧`. -/
theorem isUnit_etaProd (R : Type*) [CommRing R] (r : ℕ) (hr : r ≠ 0) :
    IsUnit (etaProd R r hr) :=
  PowerSeries.isUnit_expand_pentagonalSeries R hr

/-- Expanding `etaProd R r hr` by `m ≠ 0` multiplies the index: `(f_r)(X^m) = f_{m r}`. -/
theorem expand_etaProd (R : Type*) [CommRing R] (m r : ℕ) (hm : m ≠ 0) (hr : r ≠ 0) :
    PowerSeries.expand m hm (etaProd R r hr) = etaProd R (m * r) (mul_ne_zero hm hr) := by
  rw [etaProd_def, etaProd_def, ← PowerSeries.expand_mul]

/-- Base change of `etaProd` along a ring homomorphism `φ : R →+* S`. -/
@[simp]
theorem map_etaProd {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (r : ℕ)
    (hr : r ≠ 0) : PowerSeries.map φ (etaProd R r hr) = etaProd S r hr := by
  ext n
  rw [PowerSeries.coeff_map, etaProd_def, etaProd_def, PowerSeries.coeff_expand,
    PowerSeries.coeff_expand]
  split_ifs with h
  · obtain ⟨q, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hr)]
    by_cases hq : q ∈ Set.range pentagonal
    · obtain ⟨k, rfl⟩ := hq
      simp
    · simp [PowerSeries.coeff_pentagonalSeries_eq_zero _ hq]
  · simp

/-- Infinite product formula `etaProd R r hr = ∏' n : ℕ, (1 - X ^ (r * (n + 1)))` in the
coefficientwise topology on `R⟦X⟧`. -/
theorem etaProd_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] (r : ℕ)
    (hr : r ≠ 0) :
    etaProd R r hr = ∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (r * (n + 1))) :=
  PowerSeries.expand_pentagonalSeries_eq_tprod hr

private theorem coeff_prod_one_sub_X_pow_mul_eventually_eq (R : Type*) [CommRing R] (r : ℕ)
    (hr : r ≠ 0) (d : ℕ) :
    ∀ᶠ s in atTop,
      (∏ n ∈ s, (1 - (PowerSeries.X : R⟦X⟧) ^ (r * (n + 1)))).coeff d =
        (etaProd R r hr).coeff d := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hf : ∀ e, ∃ B, ∀ i, B ≤ i →
      (PowerSeries.X : R⟦X⟧) ^ (e + 1) ∣ (1 - (PowerSeries.X : R⟦X⟧) ^ (r * (i + 1))) - 1 := by
    refine fun e ↦ ⟨e + 1, fun i hi ↦ ?_⟩
    rw [sub_sub_cancel_left]
    have hmul : i + 1 ≤ r * (i + 1) := Nat.le_mul_of_pos_left (i + 1) (Nat.pos_of_ne_zero hr)
    exact dvd_neg.mpr (pow_dvd_pow (PowerSeries.X : R⟦X⟧) (by omega))
  choose B hB using hf
  have hp := PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (fun e ↦ Finset.range (B e)) fun e i hi ↦
      hB e i (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))
  have hlim : (PowerSeries.mk fun n ↦
      (∏ i ∈ Finset.range (B n), (1 - (PowerSeries.X : R⟦X⟧) ^ (r * (i + 1)))).coeff n) =
      etaProd R r hr :=
    hp.tprod_eq.symm.trans (etaProd_eq_tprod R r hr).symm
  rw [hlim, HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at hp
  have hmem : {(etaProd R r hr).coeff d} ∈ 𝓝 ((etaProd R r hr).coeff d) := by
    rw [nhds_discrete]
    exact Set.mem_singleton _
  exact (hp d).eventually hmem

/-- Convergence of $\prod_{n=0}^{\infty} (1 - X^{r(n+1)})$ to `etaProd R r hr` in
`PowerSeries.WithPiTopology`. -/
theorem hasProd_etaProd (R : Type*) [CommRing R] [TopologicalSpace R] (r : ℕ) (hr : r ≠ 0) :
    HasProd (fun n : ℕ ↦ (1 - (PowerSeries.X : R⟦X⟧) ^ (r * (n + 1)))) (etaProd R r hr) := by
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  exact fun d ↦ tendsto_nhds_of_eventually_eq (coeff_prod_one_sub_X_pow_mul_eventually_eq R r hr d)

/-- Reciprocity between `Nat.Partition.partitionSeries R` and `etaProd R 1 one_ne_zero`. -/
theorem partitionSeries_mul_etaProd_one (R : Type*) [CommRing R] :
    Nat.Partition.partitionSeries R * etaProd R 1 one_ne_zero = 1 := by
  rw [etaProd_one, Nat.Partition.partitionSeries_mul_pentagonalSeries]

/-- Commuted reciprocity between `etaProd R 1 one_ne_zero` and `Nat.Partition.partitionSeries R`.
-/
theorem etaProd_one_mul_partitionSeries (R : Type*) [CommRing R] :
    etaProd R 1 one_ne_zero * Nat.Partition.partitionSeries R = 1 := by
  rw [mul_comm, partitionSeries_mul_etaProd_one]

/-- If `¬ r ∣ n`, then the `n`-th coefficient of `etaProd R r hr` is zero. -/
theorem coeff_etaProd_of_not_dvd (R : Type*) [CommRing R] {r n : ℕ} (hr : r ≠ 0) (hdvd : ¬ r ∣ n) :
    (etaProd R r hr).coeff n = 0 := by
  rw [etaProd_def, PowerSeries.coeff_expand_of_not_dvd r hr _ hdvd]

/-- At `r * pentagonal k`, the coefficient of `etaProd R r hr` is `(-1)^k`. -/
@[simp]
theorem coeff_etaProd_mul_pentagonal (R : Type*) [CommRing R] {r : ℕ} (hr : r ≠ 0) (k : ℤ) :
    (etaProd R r hr).coeff (r * pentagonal k) = Int.negOnePow k := by
  rw [etaProd_def, PowerSeries.coeff_expand_mul, PowerSeries.coeff_pentagonalSeries_pentagonal]

/-! ### 2. $\ell$-Regular Partitions `regPartitionCount` and `regPartitionSeries` -/

/-- The $\ell$-regular partition count $b_\ell(n)$: the number of partitions of `n` none of whose
parts are divisible by `l`. -/
def regPartitionCount (l n : ℕ) : ℕ :=
  Fintype.card (Nat.Partition.restricted n (fun a ↦ ¬ l ∣ a))

/-- Definitional unfolding of `regPartitionCount`. -/
theorem regPartitionCount_def (l n : ℕ) :
    regPartitionCount l n = Fintype.card (Nat.Partition.restricted n (fun a ↦ ¬ l ∣ a)) := rfl

/-- Bridge from `regPartitionCount` to `PaperLib`'s `Nat.Partition.restrictedCount`. -/
theorem regPartitionCount_eq_restrictedCount (l n : ℕ) :
    regPartitionCount l n = Nat.Partition.restrictedCount {a : ℕ | ¬ l ∣ a} n := by
  rw [regPartitionCount_def, Nat.Partition.restrictedCount_eq_card_restricted]
  rfl

/-- For every `l`, `regPartitionCount l 0 = 1`. -/
@[simp, grind =]
theorem regPartitionCount_zero (l : ℕ) : regPartitionCount l 0 = 1 := by
  rw [regPartitionCount_eq_restrictedCount, Nat.Partition.restrictedCount_zero]

/-- For `l = 1`, `regPartitionCount 1 n = if n = 0 then 1 else 0`. -/
@[simp]
theorem regPartitionCount_one (n : ℕ) : regPartitionCount 1 n = if n = 0 then 1 else 0 := by
  rw [regPartitionCount_eq_restrictedCount]
  have hset : {a : ℕ | ¬ 1 ∣ a} = (∅ : Set ℕ) := by ext a; simp
  rw [hset, Nat.Partition.restrictedCount_empty]

/-- For `n < l`, every part of a partition of `n` is less than `l`, so
`regPartitionCount l n = Fintype.card n.Partition`. -/
theorem regPartitionCount_eq_card_partition_of_lt {l n : ℕ} (hnl : n < l) :
    regPartitionCount l n = Fintype.card n.Partition := by
  rw [regPartitionCount_def]
  refine Fintype.card_of_subtype (Finset.univ : Finset n.Partition) fun p ↦ ?_
  simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun _ a ha ↦ ?_, fun _ ↦ trivial⟩
  have hpos : 0 < a := p.parts_pos ha
  have hle : a ≤ n := by
    have hsum := p.parts_sum
    have hmem : a ≤ p.parts.sum := Multiset.single_le_sum (fun x _ ↦ Nat.zero_le x) a ha
    omega
  exact Nat.not_dvd_of_pos_of_lt hpos (lt_of_le_of_lt hle hnl)

/-- Formal generating series $\sum_{n \ge 0} b_\ell(n) X^n \in R\llbracket X \rrbracket$ of the
$\ell$-regular partition numbers. -/
noncomputable def regPartitionSeries (R : Type*) [Semiring R] (l : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (regPartitionCount l n : R)

/-- Definitional unfolding of `regPartitionSeries`. -/
theorem regPartitionSeries_def (R : Type*) [Semiring R] (l : ℕ) :
    regPartitionSeries R l = PowerSeries.mk fun n ↦ (regPartitionCount l n : R) := rfl

/-- The `n`-th coefficient of `regPartitionSeries R l` is `(regPartitionCount l n : R)`. -/
@[simp, grind =]
theorem coeff_regPartitionSeries (R : Type*) [Semiring R] (l n : ℕ) :
    (regPartitionSeries R l).coeff n = (regPartitionCount l n : R) :=
  PowerSeries.coeff_mk n _

/-- The constant coefficient of `regPartitionSeries R l` is `1`. -/
@[simp]
theorem constantCoeff_regPartitionSeries (R : Type*) [Semiring R] (l : ℕ) :
    (regPartitionSeries R l).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_regPartitionSeries, regPartitionCount_zero,
    Nat.cast_one]

/-- Base change of `regPartitionSeries` along a semiring homomorphism `φ : R →+* S`. -/
@[simp]
theorem map_regPartitionSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (l : ℕ) :
    PowerSeries.map φ (regPartitionSeries R l) = regPartitionSeries S l := by
  ext n; simp

/-- Generating-function identity for $\ell$-regular partitions: for every commutative ring `R` and
`1 ≤ l`, `regPartitionSeries R l * etaProd R 1 one_ne_zero = etaProd R l _`. -/
theorem regPartitionSeries_mul_etaProd_one (R : Type*) [CommRing R] {l : ℕ} (hl : 1 ≤ l) :
    regPartitionSeries R l * etaProd R 1 one_ne_zero = etaProd R l (Nat.ne_of_gt hl) := by
  classical
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hmul := (Nat.Partition.hasProd_powerSeriesMk_card_restricted R (fun m ↦ ¬ l ∣ m)).mul
    (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R)
  have hmk : PowerSeries.mk (fun n ↦
      ((Nat.Partition.restricted n (fun m ↦ ¬ l ∣ m)).card : R)) = regPartitionSeries R l := by
    ext n; simp [regPartitionCount_def, Fintype.card_coe]
  rw [hmk, ← etaProd_one] at hmul
  let g : ℕ → R⟦X⟧ := fun i ↦ if l ∣ (i + 1) then 1 - (PowerSeries.X : R⟦X⟧) ^ (i + 1) else 1
  have hfac : (fun i : ℕ ↦
      (if ¬ l ∣ (i + 1) then ∑' j : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * j) else 1) *
        (1 - (PowerSeries.X : R⟦X⟧) ^ (i + 1))) = g := by
    ext1 i; dsimp [g]
    by_cases hd : l ∣ (i + 1)
    · simp [hd]
    · simp only [hd, ↓reduceIte, not_false_eq_true]
      simp_rw [pow_mul]
      exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
  rw [hfac] at hmul
  rw [hmul.tprod_eq.symm]
  have hg : ∀ d, ∃ B, ∀ i, B ≤ i → (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ g i - 1 := by
    refine fun d ↦ ⟨d + 1, fun i hi ↦ ?_⟩
    dsimp [g]; split_ifs
    · rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (PowerSeries.X : R⟦X⟧) (by omega))
    · simp
  rw [PowerSeries.tprod_eq_prod_range_tprod_mul_add (Nat.ne_of_gt hl) hg]
  rw [show (∏ r ∈ Finset.range l, ∏' n : ℕ, g (l * n + r)) =
      ∏ r ∈ Finset.range ((l - 1) + 1), ∏' n : ℕ, g (l * n + r) by rw [Nat.sub_add_cancel hl]]
  rw [Finset.prod_range_succ]
  have hrest : ∏ r ∈ Finset.range (l - 1), ∏' n : ℕ, g (l * n + r) = 1 := by
    refine Finset.prod_eq_one fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    have hg0 : ∀ n : ℕ, g (l * n + r) = 1 := fun n ↦ by
      have hnd : ¬ l ∣ (l * n + r + 1) := by
        rw [add_assoc, Nat.dvd_add_right (dvd_mul_right l n)]
        exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos r) (by omega)
      simp [g, hnd]
    simp_rw [hg0, tprod_one]
  rw [hrest, one_mul]
  have hlast : (fun n : ℕ ↦ g (l * n + (l - 1))) =
      fun n : ℕ ↦ (1 - (PowerSeries.X : R⟦X⟧) ^ (l * (n + 1))) := by
    ext1 n; dsimp [g]
    have heq : l * n + (l - 1) + 1 = l * (n + 1) := by
      have : l * (n + 1) = l * n + l := mul_add_one l n
      omega
    rw [heq]; simp [dvd_mul_right l (n + 1)]
  rw [hlast, ← etaProd_eq_tprod R l (Nat.ne_of_gt hl)]

/-- Explicit product form of the $\ell$-regular partition generating series: for every commutative
ring `R` and `1 ≤ l`, `regPartitionSeries R l = etaProd R l _ * Nat.Partition.partitionSeries R`.
-/
theorem regPartitionSeries_eq_etaProd_mul_partitionSeries (R : Type*) [CommRing R] {l : ℕ}
    (hl : 1 ≤ l) :
    regPartitionSeries R l =
      etaProd R l (Nat.ne_of_gt hl) * Nat.Partition.partitionSeries R := by
  calc regPartitionSeries R l
      = regPartitionSeries R l * (etaProd R 1 one_ne_zero * Nat.Partition.partitionSeries R) := by
        rw [etaProd_one_mul_partitionSeries, mul_one]
    _ = (regPartitionSeries R l * etaProd R 1 one_ne_zero) * Nat.Partition.partitionSeries R := by
        rw [mul_assoc]
    _ = etaProd R l (Nat.ne_of_gt hl) * Nat.Partition.partitionSeries R := by
        rw [regPartitionSeries_mul_etaProd_one R hl]

/-- For `1 ≤ l`, `regPartitionCount l l = Fintype.card l.Partition - 1`. -/
theorem regPartitionCount_self {l : ℕ} (hl : 1 ≤ l) :
    regPartitionCount l l = Fintype.card l.Partition - 1 := by
  have hcoeff := congrArg (PowerSeries.coeff l) (regPartitionSeries_mul_etaProd_one ℤ hl)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, etaProd_one]
    at hcoeff
  dsimp at hcoeff
  have hrhs : (etaProd ℤ l (Nat.ne_of_gt hl)).coeff l = -1 := by
    simpa [pentagonal_def] using coeff_etaProd_mul_pentagonal ℤ (Nat.ne_of_gt hl) 1
  rw [hrhs, Finset.sum_range_succ] at hcoeff
  have h0 : (regPartitionSeries ℤ l).coeff l * (PowerSeries.pentagonalSeries ℤ).coeff 0 =
      (regPartitionCount l l : ℤ) := by simp
  rw [Nat.sub_self, h0] at hcoeff
  have hrest : ∑ i ∈ Finset.range l,
      (regPartitionSeries ℤ l).coeff i * (PowerSeries.pentagonalSeries ℤ).coeff (l - i) =
      ∑ i ∈ Finset.range l,
        (Fintype.card i.Partition : ℤ) * (PowerSeries.pentagonalSeries ℤ).coeff (l - i) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [coeff_regPartitionSeries,
        regPartitionCount_eq_card_partition_of_lt (Finset.mem_range.mp hi)]
  rw [hrest] at hcoeff
  have hp := congrArg (PowerSeries.coeff l) (Nat.Partition.partitionSeries_mul_pentagonalSeries ℤ)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hp
  dsimp at hp
  rw [Finset.sum_range_succ, PowerSeries.coeff_one] at hp
  have hl0 : l ≠ 0 := by omega
  simp only [hl0, ↓reduceIte, Nat.Partition.coeff_partitionSeries, Nat.sub_self] at hp
  have hp0 : (Fintype.card l.Partition : ℤ) * (PowerSeries.pentagonalSeries ℤ).coeff 0 =
      (Fintype.card l.Partition : ℤ) := by simp
  rw [hp0] at hp
  have : Nonempty l.Partition := ⟨Nat.Partition.indiscrete l⟩
  have := Fintype.card_pos (α := l.Partition)
  omega

private lemma card_partition_of_le_seven {n : ℕ} (hn1 : 1 ≤ n) (hn7 : n ≤ 7) :
    (Fintype.card (Nat.Partition n) : ℤ) =
      ∑ k ∈ ({-2, -1, 1, 2} : Finset ℤ).filter (fun k ↦ pentagonal k ≤ n),
        Int.negOnePow (k - 1) * (Fintype.card (n - pentagonal k).Partition : ℤ) := by
  have hm2 : pentagonal (-2) = 7 := by norm_num [pentagonal_def]
  have hm1 : pentagonal (-1) = 2 := by norm_num [pentagonal_def]
  have h1 : pentagonal 1 = 1 := by norm_num [pentagonal_def]
  have h2 : pentagonal 2 = 5 := by norm_num [pentagonal_def]
  rw [Nat.Partition.card_partition_eq_sum_pentagonal hn1]
  congr 1; ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨_, _⟩, hne, hle⟩
    have h2' : 2 * (pentagonal k : ℤ) = k * (3 * k - 1) := two_mul_natCast_pentagonal k
    have hle' : k * (3 * k - 1) ≤ 14 := by omega
    have hlo : -2 ≤ k := by by_contra!; nlinarith
    have hhi : k ≤ 2 := by by_contra!; nlinarith
    exact ⟨by omega, hle⟩
  · rintro ⟨hk, hle⟩
    rcases hk with rfl | rfl | rfl | rfl
    · exact ⟨⟨by omega, by omega⟩, by omega, hle⟩
    · exact ⟨⟨by omega, by omega⟩, by omega, hle⟩
    · exact ⟨⟨by omega, by omega⟩, by omega, hle⟩
    · exact ⟨⟨by omega, by omega⟩, by omega, hle⟩

private lemma card_partition_small :
    Fintype.card (Nat.Partition 0) = 1 ∧ Fintype.card (Nat.Partition 1) = 1 ∧
      Fintype.card (Nat.Partition 2) = 2 ∧ Fintype.card (Nat.Partition 3) = 3 ∧
      Fintype.card (Nat.Partition 4) = 5 ∧ Fintype.card (Nat.Partition 5) = 7 ∧
      Fintype.card (Nat.Partition 6) = 11 ∧ Fintype.card (Nat.Partition 7) = 15 := by
  have p0 : Fintype.card (Nat.Partition 0) = 1 := Fintype.card_unique
  have p1 : Fintype.card (Nat.Partition 1) = 1 := Fintype.card_unique
  have step : ∀ {n : ℕ}, 1 ≤ n → n ≤ 7 →
      (Fintype.card (Nat.Partition n) : ℤ) =
        (if 7 ≤ n then -(Fintype.card (Nat.Partition (n - 7)) : ℤ) else 0) +
        (if 2 ≤ n then (Fintype.card (Nat.Partition (n - 2)) : ℤ) else 0) +
        (if 1 ≤ n then (Fintype.card (Nat.Partition (n - 1)) : ℤ) else 0) +
        (if 5 ≤ n then -(Fintype.card (Nat.Partition (n - 5)) : ℤ) else 0) := by
    intro n hn1 hn7
    have h := card_partition_of_le_seven hn1 hn7
    rw [Finset.sum_filter, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)] at h
    have hm2 : pentagonal (-2) = 7 := by norm_num [pentagonal_def]
    have hm1 : pentagonal (-1) = 2 := by norm_num [pentagonal_def]
    have h1 : pentagonal 1 = 1 := by norm_num [pentagonal_def]
    have h2 : pentagonal 2 = 5 := by norm_num [pentagonal_def]
    have s_m2 : (Int.negOnePow (-2 - 1) : ℤ) = -1 := by decide
    have s_m1 : (Int.negOnePow (-1 - 1) : ℤ) = 1 := by decide
    have s_1 : (Int.negOnePow (1 - 1) : ℤ) = 1 := by decide
    have s_2 : (Int.negOnePow (2 - 1) : ℤ) = -1 := by decide
    rw [hm2, hm1, h1, h2, s_m2, s_m1, s_1, s_2] at h
    simp only [neg_one_mul, one_mul] at h
    linarith
  have h2 := step (n := 2) (by omega) (by omega)
  have h3 := step (n := 3) (by omega) (by omega)
  have h4 := step (n := 4) (by omega) (by omega)
  have h5 := step (n := 5) (by omega) (by omega)
  have h6 := step (n := 6) (by omega) (by omega)
  have h7 := step (n := 7) (by omega) (by omega)
  simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub, p0, p1] at h2 h3 h4 h5 h6 h7
  have p2 : Fintype.card (Nat.Partition 2) = 2 := by omega
  rw [p2] at h3 h4 h7
  have p3 : Fintype.card (Nat.Partition 3) = 3 := by omega
  rw [p3] at h4 h5
  have p4 : Fintype.card (Nat.Partition 4) = 5 := by omega
  rw [p4] at h5 h6
  have p5 : Fintype.card (Nat.Partition 5) = 7 := by omega
  rw [p5] at h6 h7
  have p6 : Fintype.card (Nat.Partition 6) = 11 := by omega
  rw [p6] at h7
  exact ⟨p0, p1, p2, p3, p4, p5, p6, by omega⟩

/-- Sanity check on `2`-regular (odd) partitions of `4`: `b_2(4) = 2` (`{3, 1}` and `{1, 1, 1, 1}`).
-/
theorem regPartitionCount_two_four : regPartitionCount 2 4 = 2 := by
  have h2ne : (2 : ℕ) ≠ 0 := by decide
  have h := congrArg (PowerSeries.coeff 4)
    (regPartitionSeries_eq_etaProd_mul_partitionSeries ℤ (l := 2) (by omega))
  rw [coeff_regPartitionSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  dsimp at h
  simp only [Nat.Partition.coeff_partitionSeries] at h
  have h1 : (etaProd ℤ 2 h2ne).coeff 1 = 0 := coeff_etaProd_of_not_dvd ℤ h2ne (by decide)
  have h2 : (etaProd ℤ 2 h2ne).coeff 2 = -1 := by
    simpa [pentagonal_def] using coeff_etaProd_mul_pentagonal ℤ h2ne 1
  have h3 : (etaProd ℤ 2 h2ne).coeff 3 = 0 := coeff_etaProd_of_not_dvd ℤ h2ne (by decide)
  have h4 : (etaProd ℤ 2 h2ne).coeff 4 = -1 := by
    have hp : 2 * pentagonal (-1) = 4 := by norm_num [pentagonal_def]
    simpa [hp] using coeff_etaProd_mul_pentagonal ℤ h2ne (-1)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, coeff_zero_etaProd, h1, h2, h3, h4] at h
  rcases card_partition_small with ⟨p0, _, p2, _, p4, _, _, _⟩
  norm_num [p0, p2, p4] at h
  omega

/-- Sanity check on `7`-regular partitions of `7`: `b_7(7) = p(7) - 1 = 14`. -/
theorem regPartitionCount_seven_seven : regPartitionCount 7 7 = 14 := by
  rw [regPartitionCount_self (by omega), card_partition_small.2.2.2.2.2.2.2]

/-! ### 3. Modular Reciprocal `lambdaRecip` and Arithmetic-Progression Shifts -/

/-- The reciprocal $\lambda_m$ of $24$ modulo $7^m$, explicitly given by
`(17 * 7^m + 1) / 24` for odd `m` and `(23 * 7^m + 1) / 24` for even `m`. -/
def lambdaRecip (m : ℕ) : ℕ :=
  (if Odd m then 17 * 7 ^ m + 1 else 23 * 7 ^ m + 1) / 24

/-- Definitional unfolding of `lambdaRecip`. -/
theorem lambdaRecip_def (m : ℕ) :
    lambdaRecip m = (if Odd m then 17 * 7 ^ m + 1 else 23 * 7 ^ m + 1) / 24 := rfl

private theorem seven_pow_two_mul_mod_24 (a : ℕ) : 7 ^ (2 * a) % 24 = 1 := by
  induction a with
  | zero => simp
  | succ a ih => rw [mul_add_one, pow_add, Nat.mul_mod, ih, show 7 ^ 2 = 49 by norm_num]

private theorem seven_pow_two_mul_add_one_mod_24 (a : ℕ) : 7 ^ (2 * a + 1) % 24 = 7 := by
  rw [pow_succ, Nat.mul_mod, seven_pow_two_mul_mod_24 a]

/-- The numerator in `lambdaRecip m` is always divisible by `24`. -/
theorem dvd_lambdaRecip_num (m : ℕ) :
    24 ∣ (if Odd m then 17 * 7 ^ m + 1 else 23 * 7 ^ m + 1) := by
  rcases Nat.even_or_odd' m with ⟨a, rfl | rfl⟩
  · have heven : ¬ Odd (2 * a) := by simp [Nat.not_odd_iff_even]
    split_ifs
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, seven_pow_two_mul_mod_24 a]
  · have hodd : Odd (2 * a + 1) := ⟨a, rfl⟩
    split_ifs
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, seven_pow_two_mul_add_one_mod_24 a]

/-- Exact multiplication formula `24 * lambdaRecip m`. -/
theorem twenty_four_mul_lambdaRecip (m : ℕ) :
    24 * lambdaRecip m = if Odd m then 17 * 7 ^ m + 1 else 23 * 7 ^ m + 1 := by
  rw [lambdaRecip_def, Nat.mul_div_cancel' (dvd_lambdaRecip_num m)]

/-- Positivity: `0 < lambdaRecip m` for all `m`. -/
theorem lambdaRecip_pos (m : ℕ) : 0 < lambdaRecip m := by
  have h := twenty_four_mul_lambdaRecip m
  split_ifs at h
  · have : 0 < 17 * 7 ^ m + 1 := by positivity
    omega
  · have : 0 < 23 * 7 ^ m + 1 := by positivity
    omega

/-- Upper bound `lambdaRecip m < 7 ^ m` for `1 ≤ m`. -/
theorem lambdaRecip_lt {m : ℕ} (hm : 1 ≤ m) : lambdaRecip m < 7 ^ m := by
  have h7 : 7 ≤ 7 ^ m := by
    calc 7 = 7 ^ 1 := (pow_one 7).symm
      _ ≤ 7 ^ m := Nat.pow_le_pow_right (by omega) hm
  have h := twenty_four_mul_lambdaRecip m
  split_ifs at h <;> omega

/-- Congruence `24 * lambdaRecip m ≡ 1 [MOD 7 ^ m]`. -/
theorem twenty_four_mul_lambdaRecip_mod (m : ℕ) :
    (24 * lambdaRecip m) % 7 ^ m = 1 % 7 ^ m := by
  rw [twenty_four_mul_lambdaRecip]
  split_ifs
  · rw [Nat.add_comm, Nat.mul_comm 17 (7 ^ m), Nat.add_mul_mod_self_left]
  · rw [Nat.add_comm, Nat.mul_comm 23 (7 ^ m), Nat.add_mul_mod_self_left]

/-- Uniqueness of the modular inverse of `24` modulo `7 ^ m` in `[0, 7 ^ m)` for `1 ≤ m`. -/
theorem eq_lambdaRecip_of_mod {m d : ℕ} (hm : 1 ≤ m) (hd : d < 7 ^ m)
    (hmod : (24 * d) % 7 ^ m = 1 % 7 ^ m) : d = lambdaRecip m := by
  have hcop : Nat.Coprime 24 (7 ^ m) := Nat.Coprime.pow_right m (by decide)
  have hcong : 24 * d ≡ 24 * lambdaRecip m [MOD 7 ^ m] :=
    hmod.trans (twenty_four_mul_lambdaRecip_mod m).symm
  have hd_cong := Nat.ModEq.cancel_left_of_coprime hcop.symm hcong
  rw [Nat.ModEq, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt (lambdaRecip_lt hm)] at hd_cong
  exact hd_cong

@[simp] theorem lambdaRecip_one : lambdaRecip 1 = 5 := by decide
@[simp] theorem lambdaRecip_two : lambdaRecip 2 = 47 := by decide
@[simp] theorem lambdaRecip_three : lambdaRecip 3 = 243 := by decide

/-- Non-underflow bound `7 ^ (2 * k - 1) ≤ 18 * 7 ^ (2 * k + 2 * β - 1)` for `1 ≤ k`. -/
theorem seven_pow_le_eighteen_mul_seven_pow {k β : ℕ} (hk : 1 ≤ k) :
    7 ^ (2 * k - 1) ≤ 18 * 7 ^ (2 * k + 2 * β - 1) := by
  have h1 : 7 ^ (2 * k - 1) ≤ 7 ^ (2 * k + 2 * β - 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Exact `24`-divisibility for the odd-index progression shift. -/
theorem dvd_eighteen_mul_seven_pow_sub_add {k β : ℕ} (hk : 1 ≤ k) :
    24 ∣ 18 * 7 ^ (2 * k + 2 * β - 1) - 7 ^ (2 * k - 1) + 1 := by
  have hle := seven_pow_le_eighteen_mul_seven_pow (β := β) hk
  have hm1 : 7 ^ (2 * k + 2 * β - 1) % 24 = 7 := by
    rw [show 2 * k + 2 * β - 1 = 2 * (k + β - 1) + 1 by omega]
    exact seven_pow_two_mul_add_one_mod_24 _
  have hm2 : 7 ^ (2 * k - 1) % 24 = 7 := by
    rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega]
    exact seven_pow_two_mul_add_one_mod_24 _
  zify [hle]
  rw [Int.dvd_iff_emod_eq_zero]
  have hm1z : ((7 : ℤ) ^ (2 * k + 2 * β - 1)) % 24 = 7 := by exact_mod_cast hm1
  have hm2z : ((7 : ℤ) ^ (2 * k - 1)) % 24 = 7 := by exact_mod_cast hm2
  omega

/-- At `β = 0`, the odd-index progression shift equals `lambdaRecip (2 * k - 1)`. -/
theorem shiftOdd_zero {k : ℕ} (hk : 1 ≤ k) :
    (18 * 7 ^ (2 * k - 1) - 7 ^ (2 * k - 1) + 1) / 24 = lambdaRecip (2 * k - 1) := by
  have hodd : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
  simp only [lambdaRecip_def, hodd, ↓reduceIte]
  congr 1; omega

/-- Non-underflow bound `7 ^ (2 * k - 1) ≤ 6 * 7 ^ (2 * k + 2 * β)` for `1 ≤ k`. -/
theorem seven_pow_le_six_mul_seven_pow {k β : ℕ} (hk : 1 ≤ k) :
    7 ^ (2 * k - 1) ≤ 6 * 7 ^ (2 * k + 2 * β) := by
  have h1 : 7 ^ (2 * k - 1) ≤ 7 ^ (2 * k + 2 * β) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Exact `24`-divisibility for the intermediate odd-index progression shift. -/
theorem dvd_six_mul_seven_pow_sub_add {k β : ℕ} (hk : 1 ≤ k) :
    24 ∣ 6 * 7 ^ (2 * k + 2 * β) - 7 ^ (2 * k - 1) + 1 := by
  have hle := seven_pow_le_six_mul_seven_pow (β := β) hk
  have hm1 : 7 ^ (2 * k + 2 * β) % 24 = 1 := by
    rw [show 2 * k + 2 * β = 2 * (k + β) by omega]
    exact seven_pow_two_mul_mod_24 _
  have hm2 : 7 ^ (2 * k - 1) % 24 = 7 := by
    rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega]
    exact seven_pow_two_mul_add_one_mod_24 _
  zify [hle]
  rw [Int.dvd_iff_emod_eq_zero]
  have hm1z : ((7 : ℤ) ^ (2 * k + 2 * β)) % 24 = 1 := by exact_mod_cast hm1
  have hm2z : ((7 : ℤ) ^ (2 * k - 1)) % 24 = 7 := by exact_mod_cast hm2
  omega

/-- Transition identity when extracting `n = 7 * m + 1` in the odd-index generating function. -/
theorem shiftOdd_step_odd {k β m : ℕ} (hk : 1 ≤ k) :
    7 ^ (2 * k + 2 * β - 1) * (7 * m + 1) +
        (18 * 7 ^ (2 * k + 2 * β - 1) - 7 ^ (2 * k - 1) + 1) / 24 =
      7 ^ (2 * k + 2 * β) * m +
        (6 * 7 ^ (2 * k + 2 * β) - 7 ^ (2 * k - 1) + 1) / 24 := by
  have hle1 := seven_pow_le_eighteen_mul_seven_pow (β := β) hk
  have hle2 := seven_pow_le_six_mul_seven_pow (β := β) hk
  have hd1 := dvd_eighteen_mul_seven_pow_sub_add (β := β) hk
  have hd2 := dvd_six_mul_seven_pow_sub_add (β := β) hk
  have hpow : 7 ^ (2 * k + 2 * β) = 7 * 7 ^ (2 * k + 2 * β - 1) := by
    rw [← pow_succ']; congr 1; omega
  refine Nat.eq_of_mul_eq_mul_left (by omega : 0 < 24) ?_
  rw [mul_add 24, Nat.mul_div_cancel' hd1, mul_add 24, Nat.mul_div_cancel' hd2]
  zify [hle1, hle2]
  have hpowz : (7 : ℤ) ^ (2 * k + 2 * β) = 7 * (7 : ℤ) ^ (2 * k + 2 * β - 1) := by
    exact_mod_cast hpow
  nlinarith

/-- Transition identity when extracting `n = 7 * m + 5` in the intermediate odd-index generating
function. -/
theorem shiftOdd_step_even {k β m : ℕ} (hk : 1 ≤ k) :
    7 ^ (2 * k + 2 * β) * (7 * m + 5) +
        (6 * 7 ^ (2 * k + 2 * β) - 7 ^ (2 * k - 1) + 1) / 24 =
      7 ^ (2 * k + 2 * β + 1) * m +
        (18 * 7 ^ (2 * k + 2 * β + 1) - 7 ^ (2 * k - 1) + 1) / 24 := by
  have he : 2 * k + 2 * β + 1 = 2 * k + 2 * (β + 1) - 1 := by omega
  have hle1 := seven_pow_le_six_mul_seven_pow (β := β) hk
  have hle2 : 7 ^ (2 * k - 1) ≤ 18 * 7 ^ (2 * k + 2 * β + 1) := by
    rw [he]; exact seven_pow_le_eighteen_mul_seven_pow (β := β + 1) hk
  have hd1 := dvd_six_mul_seven_pow_sub_add (β := β) hk
  have hd2 : 24 ∣ 18 * 7 ^ (2 * k + 2 * β + 1) - 7 ^ (2 * k - 1) + 1 := by
    rw [he]; exact dvd_eighteen_mul_seven_pow_sub_add (β := β + 1) hk
  have hpow : 7 ^ (2 * k + 2 * β + 1) = 7 * 7 ^ (2 * k + 2 * β) := by rw [← pow_succ']
  refine Nat.eq_of_mul_eq_mul_left (by omega : 0 < 24) ?_
  rw [mul_add 24, Nat.mul_div_cancel' hd1, mul_add 24, Nat.mul_div_cancel' hd2]
  zify [hle1, hle2]
  have hpowz : (7 : ℤ) ^ (2 * k + 2 * β + 1) = 7 * (7 : ℤ) ^ (2 * k + 2 * β) := by
    exact_mod_cast hpow
  nlinarith

/-- Exact `24`-divisibility `24 ∣ 7 ^ (2 * k) - 1`. -/
theorem dvd_seven_pow_two_mul_sub_one (k : ℕ) : 24 ∣ 7 ^ (2 * k) - 1 := by
  have hpos : 1 ≤ 7 ^ (2 * k) := Nat.one_le_pow _ _ (by omega)
  have hm := seven_pow_two_mul_mod_24 k
  omega

/-- Strict bound `(7 ^ (2 * k) - 1) / 24 < 7 ^ (2 * k + β - 1) * (n + 1)` preventing `ℕ`
underflow in the even-index progression. -/
theorem shiftEven_lt {k β n : ℕ} (hk : 1 ≤ k) :
    (7 ^ (2 * k) - 1) / 24 < 7 ^ (2 * k + β - 1) * (n + 1) := by
  have hpow : 7 ^ (2 * k) = 7 * 7 ^ (2 * k - 1) := by rw [← pow_succ']; congr 1; omega
  have h1 : 1 ≤ 7 ^ (2 * k - 1) := Nat.one_le_pow _ _ (by omega)
  have hdiv : (7 * 7 ^ (2 * k - 1) - 1) / 24 < 7 ^ (2 * k - 1) := by omega
  have hle : 7 ^ (2 * k - 1) ≤ 7 ^ (2 * k + β - 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hle2 : 7 ^ (2 * k + β - 1) ≤ 7 ^ (2 * k + β - 1) * (n + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  rw [hpow]
  exact lt_of_lt_of_le hdiv (hle.trans hle2)

/-- At `β = 0`, the even-index progression index equals
`7 ^ (2 * k - 1) * n + lambdaRecip (2 * k - 1)`. -/
theorem shiftEven_zero {k n : ℕ} (hk : 1 ≤ k) :
    7 ^ (2 * k - 1) * (n + 1) - (7 ^ (2 * k) - 1) / 24 =
      7 ^ (2 * k - 1) * n + lambdaRecip (2 * k - 1) := by
  have hd := dvd_seven_pow_two_mul_sub_one k
  have hodd : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
  have h24 : 24 * lambdaRecip (2 * k - 1) = 17 * 7 ^ (2 * k - 1) + 1 := by
    simp only [twenty_four_mul_lambdaRecip, hodd, ↓reduceIte]
  have hpow : 7 ^ (2 * k) = 7 * 7 ^ (2 * k - 1) := by rw [← pow_succ']; congr 1; omega
  have hle : 7 ^ (2 * k) - 1 ≤ 7 ^ (2 * k - 1) * (24 * (n + 1)) := by
    rw [hpow, mul_comm 7]
    have h24le : 7 ≤ 24 * (n + 1) := by omega
    exact (Nat.sub_le _ 1).trans (Nat.mul_le_mul_left _ h24le)
  have hpos : 1 ≤ 7 ^ (2 * k) := Nat.one_le_pow _ _ (by omega)
  refine Nat.eq_of_mul_eq_mul_left (by omega : 0 < 24) ?_
  rw [Nat.mul_sub, Nat.mul_div_cancel' hd, mul_add 24, mul_left_comm 24 (7 ^ (2 * k - 1)), h24]
  zify [hle, hpos]
  have hpowz : (7 : ℤ) ^ (2 * k) = 7 * (7 : ℤ) ^ (2 * k - 1) := by exact_mod_cast hpow
  nlinarith

/-- Transition identity when extracting `n = 7 * m + 6` (so `n + 1 = 7 * (m + 1)`) in the
even-index generating function. -/
theorem shiftEven_step {k β m : ℕ} (hk : 1 ≤ k) :
    7 ^ (2 * k + β - 1) * (7 * m + 6 + 1) - (7 ^ (2 * k) - 1) / 24 =
      7 ^ (2 * k + β) * (m + 1) - (7 ^ (2 * k) - 1) / 24 := by
  have hpow : 7 ^ (2 * k + β) = 7 * 7 ^ (2 * k + β - 1) := by rw [← pow_succ']; congr 1; omega
  rw [show 7 * m + 6 + 1 = 7 * (m + 1) by omega, hpow, mul_left_comm, mul_assoc]

/-- Specialization `k = 1` for the odd-index progression matching Wang's congruence. -/
theorem shiftOdd_one {β n : ℕ} :
    7 ^ (2 + 2 * β - 1) * n + (18 * 7 ^ (2 + 2 * β - 1) - 7 ^ (2 * 1 - 1) + 1) / 24 =
      7 ^ (2 * β + 1) * n + (3 * 7 ^ (2 * β + 1) - 1) / 4 := by
  have h7 : 7 ^ (2 * 1 - 1) = 7 := by norm_num
  have hpos : 7 ≤ 18 * 7 ^ (2 * β + 1) := by
    have : 1 ≤ 7 ^ (2 * β + 1) := Nat.one_le_pow _ _ (by omega)
    omega
  rw [show 2 + 2 * β - 1 = 2 * β + 1 by omega, h7]
  congr 1
  rw [show 18 * 7 ^ (2 * β + 1) - 7 + 1 = 6 * (3 * 7 ^ (2 * β + 1) - 1) by omega]
  omega

/-! ### 4. Garvan's Matrix `garvanM` ($m_{i, j}$) -/

/-- Explicit base values of Garvan's matrix $m_{i, j}$ for $1 \le i \le 7$ and $1 \le j \le 14$. -/
def garvanMBase (i j : ℕ) : ℤ :=
  if 15 ≤ j then 0
  else match i, j with
    | 1, 1 => 7 | 1, 2 => 7 ^ 2
    | 2, 1 => 10 | 2, 2 => 9 * 7 ^ 2 | 2, 3 => 2 * 7 ^ 4 | 2, 4 => 7 ^ 5
    | 3, 1 => 3 | 3, 2 => 114 * 7 | 3, 3 => 85 * 7 ^ 3 | 3, 4 => 24 * 7 ^ 5
    | 3, 5 => 3 * 7 ^ 7 | 3, 6 => 7 ^ 8
    | 4, 2 => 82 * 7 | 4, 3 => 176 * 7 ^ 3 | 4, 4 => 845 * 7 ^ 4
    | 4, 5 => 272 * 7 ^ 6 | 4, 6 => 46 * 7 ^ 8 | 4, 7 => 4 * 7 ^ 10 | 4, 8 => 7 ^ 11
    | 5, 2 => 190 | 5, 3 => 1265 * 7 ^ 2 | 5, 4 => 1895 * 7 ^ 4
    | 5, 5 => 1233 * 7 ^ 6 | 5, 6 => 3025 * 7 ^ 7 | 5, 7 => 620 * 7 ^ 9
    | 5, 8 => 75 * 7 ^ 11 | 5, 9 => 5 * 7 ^ 13 | 5, 10 => 7 ^ 14
    | 6, 2 => 27 | 6, 3 => 736 * 7 ^ 2 | 6, 4 => 16782 * 7 ^ 3
    | 6, 5 => 20424 * 7 ^ 5 | 6, 6 => 12825 * 7 ^ 7 | 6, 7 => 4770 * 7 ^ 9
    | 6, 8 => 7830 * 7 ^ 10 | 6, 9 => 1178 * 7 ^ 12 | 6, 10 => 111 * 7 ^ 14
    | 6, 11 => 6 * 7 ^ 16 | 6, 12 => 7 ^ 17
    | 7, 2 => 1 | 7, 3 => 253 * 7 ^ 2 | 7, 4 => 1902 * 7 ^ 4
    | 7, 5 => 4246 * 7 ^ 6 | 7, 6 => 31540 * 7 ^ 7 | 7, 7 => 19302 * 7 ^ 9
    | 7, 8 => 7501 * 7 ^ 11 | 7, 9 => 1944 * 7 ^ 13 | 7, 10 => 2397 * 7 ^ 14
    | 7, 11 => 285 * 7 ^ 16 | 7, 12 => 22 * 7 ^ 18 | 7, 13 => 7 ^ 20 | 7, 14 => 7 ^ 20
    | _, _ => 0

/-- Entries `garvanM i j` of Garvan's modular transition matrix $M = (m_{i, j})_{i, j \ge 1}$
(extended by `0` at `i = 0` or `j = 0`). -/
def garvanM (i j : ℕ) : ℤ :=
  if i = 0 ∨ j = 0 then 0
  else if i ≤ 7 then garvanMBase i j
  else if j ≤ 2 then 0
  else
    7 * garvanM (i - 3) (j - 1) + 35 * garvanM (i - 2) (j - 1) +
      49 * garvanM (i - 1) (j - 1) +
      garvanM (i - 7) (j - 2) + 7 * garvanM (i - 6) (j - 2) +
      21 * garvanM (i - 5) (j - 2) + 49 * garvanM (i - 4) (j - 2) +
      147 * garvanM (i - 3) (j - 2) + 343 * garvanM (i - 2) (j - 2) +
      343 * garvanM (i - 1) (j - 2)
termination_by i

@[simp] theorem garvanM_zero_left (j : ℕ) : garvanM 0 j = 0 := by simp [garvanM]
@[simp] theorem garvanM_zero_right (i : ℕ) : garvanM i 0 = 0 := by simp [garvanM]

/-- Explicit values for `garvanM i j` when `1 ≤ i ≤ 7` and `1 ≤ j`. -/
theorem garvanM_of_le_seven {i j : ℕ} (hi0 : i ≠ 0) (hj0 : j ≠ 0) (hi7 : i ≤ 7) :
    garvanM i j = garvanMBase i j := by
  rw [garvanM]; simp [hi0, hj0, hi7]

/-- Vanishing in column `j = 1` for `i ≥ 4`. -/
theorem garvanM_one_of_four_le {i : ℕ} (hi : 4 ≤ i) : garvanM i 1 = 0 := by
  by_cases hi7 : i ≤ 7
  · rw [garvanM_of_le_seven (by omega) one_ne_zero hi7]
    exact (by decide : ∀ r : Fin 8, 4 ≤ r.1 → garvanMBase r.1 1 = 0) ⟨i, by omega⟩ hi
  · rw [garvanM]; simp [show i ≠ 0 by omega, hi7]

/-- Vanishing in column `j = 2` for `i ≥ 8`. -/
theorem garvanM_two_of_eight_le {i : ℕ} (hi : 8 ≤ i) : garvanM i 2 = 0 := by
  rw [garvanM]; simp [show i ≠ 0 by omega, show ¬ i ≤ 7 by omega]

/-- Recurrence relation for `garvanM i j` holding for all `i ≥ 8` and all `j : ℕ`. -/
theorem garvanM_rec {i : ℕ} (hi : 8 ≤ i) (j : ℕ) :
    garvanM i j =
      7 * garvanM (i - 3) (j - 1) + 35 * garvanM (i - 2) (j - 1) +
        49 * garvanM (i - 1) (j - 1) +
        garvanM (i - 7) (j - 2) + 7 * garvanM (i - 6) (j - 2) +
        21 * garvanM (i - 5) (j - 2) + 49 * garvanM (i - 4) (j - 2) +
        147 * garvanM (i - 3) (j - 2) + 343 * garvanM (i - 2) (j - 2) +
        343 * garvanM (i - 1) (j - 2) := by
  rcases eq_or_ne j 0 with rfl | hj0
  · simp
  · rcases eq_or_ne j 1 with rfl | hj1
    · rw [garvanM_one_of_four_le (i := i) (by omega)]; simp
    · rcases eq_or_ne j 2 with rfl | hj2
      · rw [garvanM_two_of_eight_le hi, garvanM_one_of_four_le (i := i - 3) (by omega),
          garvanM_one_of_four_le (i := i - 2) (by omega),
          garvanM_one_of_four_le (i := i - 1) (by omega)]
        simp
      · conv_lhs => rw [garvanM]
        simp [show i ≠ 0 by omega, hj0, show ¬ i ≤ 7 by omega, show ¬ j ≤ 2 by omega]

/-- Every entry `garvanM i j` is nonnegative. -/
theorem garvanM_nonneg (i j : ℕ) : 0 ≤ garvanM i j := by
  induction i using Nat.strong_induction_on generalizing j with
  | ind i ih =>
    rcases eq_or_ne i 0 with rfl | hi0; · simp
    rcases eq_or_ne j 0 with rfl | hj0; · simp
    by_cases hi7 : i ≤ 7
    · rw [garvanM_of_le_seven hi0 hj0 hi7]
      by_cases hj14 : j ≤ 14
      · exact (by decide : ∀ r : Fin 8, ∀ s : Fin 15, 0 ≤ garvanMBase r.1 s.1)
          ⟨i, by omega⟩ ⟨j, by omega⟩
      · simp [garvanMBase, show 15 ≤ j by omega]
    · rw [garvanM_rec (by omega) j]
      have h1 := ih (i - 3) (by omega) (j - 1)
      have h2 := ih (i - 2) (by omega) (j - 1)
      have h3 := ih (i - 1) (by omega) (j - 1)
      have h4 := ih (i - 7) (by omega) (j - 2)
      have h5 := ih (i - 6) (by omega) (j - 2)
      have h6 := ih (i - 5) (by omega) (j - 2)
      have h7 := ih (i - 4) (by omega) (j - 2)
      have h8 := ih (i - 3) (by omega) (j - 2)
      have h9 := ih (i - 2) (by omega) (j - 2)
      have h10 := ih (i - 1) (by omega) (j - 2)
      linarith

/-- Vanishing above the diagonal `j > 2 * i`: `garvanM i j = 0` whenever `2 * i < j`. -/
theorem garvanM_eq_zero_of_gt {i j : ℕ} (hij : 2 * i < j) : garvanM i j = 0 := by
  induction i using Nat.strong_induction_on generalizing j with
  | ind i ih =>
    rcases eq_or_ne i 0 with rfl | hi0; · simp
    by_cases hi7 : i ≤ 7
    · rw [garvanM_of_le_seven hi0 (by omega) hi7]
      by_cases hj14 : j ≤ 14
      · exact (by decide : ∀ r : Fin 8, ∀ s : Fin 15, 2 * r.1 < s.1 → garvanMBase r.1 s.1 = 0)
          ⟨i, by omega⟩ ⟨j, by omega⟩ hij
      · simp [garvanMBase, show 15 ≤ j by omega]
    · rw [garvanM_rec (by omega) j,
        ih (i - 3) (by omega) (by omega), ih (i - 2) (by omega) (by omega),
        ih (i - 1) (by omega) (by omega), ih (i - 7) (by omega) (by omega),
        ih (i - 6) (by omega) (by omega), ih (i - 5) (by omega) (by omega),
        ih (i - 4) (by omega) (by omega), ih (i - 3) (by omega) (by omega),
        ih (i - 2) (by omega) (by omega), ih (i - 1) (by omega) (by omega)]
      ring

/-- Vanishing below the diagonal `7 * j < 2 * i`: `garvanM i j = 0` whenever `7 * j < 2 * i`. -/
theorem garvanM_eq_zero_of_lt {i j : ℕ} (hij : 7 * j < 2 * i) : garvanM i j = 0 := by
  induction i using Nat.strong_induction_on generalizing j with
  | ind i ih =>
    rcases eq_or_ne j 0 with rfl | hj0; · simp
    by_cases hi7 : i ≤ 7
    · rw [garvanM_of_le_seven (by omega) hj0 hi7]
      by_cases hj14 : j ≤ 14
      · exact (by decide : ∀ r : Fin 8, ∀ s : Fin 15, 7 * s.1 < 2 * r.1 → garvanMBase r.1 s.1 = 0)
          ⟨i, by omega⟩ ⟨j, by omega⟩ hij
      · simp [garvanMBase, show 15 ≤ j by omega]
    · rw [garvanM_rec (by omega) j,
        ih (i - 3) (by omega) (by omega), ih (i - 2) (by omega) (by omega),
        ih (i - 1) (by omega) (by omega), ih (i - 7) (by omega) (by omega),
        ih (i - 6) (by omega) (by omega), ih (i - 5) (by omega) (by omega),
        ih (i - 4) (by omega) (by omega), ih (i - 3) (by omega) (by omega),
        ih (i - 2) (by omega) (by omega), ih (i - 1) (by omega) (by omega)]
      ring

/-! ### 5. Coefficient Sequences `garvanX`, `coeffYOdd`, `coeffYEven` -/

/-- Garvan's coefficient vectors $\mathbf{x}_k = (x_{k, 1}, x_{k, 2}, \dots)$ (extended by `0`
at `k = 0` or `j = 0`). -/
noncomputable def garvanX : ℕ → ℕ → ℤ
  | 0, _ => 0
  | 1, 1 => 7
  | 1, 2 => 7 ^ 2
  | 1, _ => 0
  | _ + 2, 0 => 0
  | k + 2, i + 1 =>
    if Odd (k + 1) then
      ∑ᶠ j : ℕ, garvanX (k + 1) j * garvanM (4 * j) (j + (i + 1))
    else
      ∑ᶠ j : ℕ, garvanX (k + 1) j * garvanM (4 * j + 1) (j + (i + 1))

@[simp] theorem garvanX_zero_left (j : ℕ) : garvanX 0 j = 0 := rfl
@[simp] theorem garvanX_zero_right (k : ℕ) : garvanX k 0 = 0 := by rcases k with _ | _ | k <;> rfl
@[simp] theorem garvanX_one_one : garvanX 1 1 = 7 := rfl
@[simp] theorem garvanX_one_two : garvanX 1 2 = 7 ^ 2 := rfl

/-- Vanishing of `garvanX 1 j` for `3 ≤ j`. -/
theorem garvanX_one_of_three_le {j : ℕ} (hj : 3 ≤ j) : garvanX 1 j = 0 := by
  rcases j with _ | _ | _ | j <;> first | omega | rfl

private theorem support_garvanX_odd_subset (k i : ℕ) :
    Function.support (fun j : ℕ ↦ garvanX k j * garvanM (4 * j) (j + i)) ⊆
      (Finset.Icc 1 (7 * i) : Set ℕ) := by
  intro j hj
  rw [Function.mem_support, ne_eq] at hj
  simp only [Finset.coe_Icc, Set.mem_Icc]
  refine ⟨?_, ?_⟩
  · by_contra! hlt; exact hj (by rw [show j = 0 by omega]; simp)
  · by_contra! hgt; rw [garvanM_eq_zero_of_lt (by omega), mul_zero] at hj; exact hj rfl

private theorem support_garvanX_even_subset (k i : ℕ) :
    Function.support (fun j : ℕ ↦ garvanX k j * garvanM (4 * j + 1) (j + i)) ⊆
      (Finset.Icc 1 (7 * i) : Set ℕ) := by
  intro j hj
  rw [Function.mem_support, ne_eq] at hj
  simp only [Finset.coe_Icc, Set.mem_Icc]
  refine ⟨?_, ?_⟩
  · by_contra! hlt; exact hj (by rw [show j = 0 by omega]; simp)
  · by_contra! hgt; rw [garvanM_eq_zero_of_lt (by omega), mul_zero] at hj; exact hj rfl

/-- Recurrence for `garvanX (k + 1) i` when `1 ≤ k`, `Odd k`, and `1 ≤ i`. -/
theorem garvanX_succ_of_odd {k i : ℕ} (hk : 1 ≤ k) (hodd : Odd k) (hi : 1 ≤ i) :
    garvanX (k + 1) i = ∑ᶠ j : ℕ, garvanX k j * garvanM (4 * j) (j + i) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  simp [garvanX, hodd]

/-- Recurrence for `garvanX (k + 1) i` when `1 ≤ k`, `Even k`, and `1 ≤ i`. -/
theorem garvanX_succ_of_even {k i : ℕ} (hk : 1 ≤ k) (heven : Even k) (hi : 1 ≤ i) :
    garvanX (k + 1) i = ∑ᶠ j : ℕ, garvanX k j * garvanM (4 * j + 1) (j + i) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  simp [garvanX, Nat.not_odd_iff_even.mpr heven]

/-- Finite-sum form of `garvanX_succ_of_odd` over `Finset.Icc 1 (7 * i)`. -/
theorem garvanX_succ_of_odd_eq_sum {k i : ℕ} (hk : 1 ≤ k) (hodd : Odd k) (hi : 1 ≤ i) :
    garvanX (k + 1) i = ∑ j ∈ Finset.Icc 1 (7 * i), garvanX k j * garvanM (4 * j) (j + i) :=
  (garvanX_succ_of_odd hk hodd hi).trans
    (finsum_eq_sum_of_support_subset _ (support_garvanX_odd_subset k i))

/-- Finite-sum form of `garvanX_succ_of_even` over `Finset.Icc 1 (7 * i)`. -/
theorem garvanX_succ_of_even_eq_sum {k i : ℕ} (hk : 1 ≤ k) (heven : Even k) (hi : 1 ≤ i) :
    garvanX (k + 1) i =
      ∑ j ∈ Finset.Icc 1 (7 * i), garvanX k j * garvanM (4 * j + 1) (j + i) :=
  (garvanX_succ_of_even hk heven hi).trans
    (finsum_eq_sum_of_support_subset _ (support_garvanX_even_subset k i))

/-- Every entry `garvanX k j` is nonnegative. -/
theorem garvanX_nonneg (k j : ℕ) : 0 ≤ garvanX k j := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · rcases j with _ | _ | _ | j <;> norm_num [garvanX]
    · rcases eq_or_ne j 0 with rfl | hj0
      · simp
      · rcases Nat.even_or_odd k with heven | hodd
        · rw [garvanX_succ_of_even (by omega) heven (by omega)]
          exact finsum_nonneg fun r ↦ mul_nonneg (ih r) (garvanM_nonneg _ _)
        · rw [garvanX_succ_of_odd (by omega) hodd (by omega)]
          exact finsum_nonneg fun r ↦ mul_nonneg (ih r) (garvanM_nonneg _ _)

/-- Finite-support bound for `garvanX`: `garvanX k j = 0` whenever `7 ^ k ≤ j`. -/
theorem garvanX_eq_zero_of_pow_le {k j : ℕ} (hj : 7 ^ k ≤ j) : garvanX k j = 0 := by
  induction k generalizing j with
  | zero => rcases eq_or_ne j 0 with rfl | _ <;> simp
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · exact garvanX_one_of_three_le (by simp at hj; omega)
    · have hj1 : 1 ≤ j := le_trans (Nat.one_le_pow _ _ (by omega)) hj
      rcases Nat.even_or_odd k with heven | hodd
      · rw [garvanX_succ_of_even_eq_sum (by omega) heven hj1]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases hr : 7 ^ k ≤ r
        · simp [ih hr]
        · rw [pow_succ'] at hj
          rw [garvanM_eq_zero_of_gt (by omega), mul_zero]
      · rw [garvanX_succ_of_odd_eq_sum (by omega) hodd hj1]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases hr : 7 ^ k ≤ r
        · simp [ih hr]
        · rw [pow_succ'] at hj
          rw [garvanM_eq_zero_of_gt (by omega), mul_zero]

/-- Coefficient arrays $y_{\beta, j}^{(2k-1)}$ in the generating-function identities for
$b_{7^{2k-1}}$ (extended by `0` when `k = 0`, `β = 0`, or `j = 0`). -/
noncomputable def coeffYOdd (k : ℕ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | 1, j => garvanX (2 * k - 1) j
  | _ + 2, 0 => 0
  | β + 2, j + 1 =>
    if Odd (β + 1) then
      ∑ᶠ i : ℕ, coeffYOdd k (β + 1) i * garvanM (4 * i - 1) (i + (j + 1) - 1)
    else
      ∑ᶠ i : ℕ, coeffYOdd k (β + 1) i * garvanM (4 * i - 3) (i + (j + 1) - 1)

@[simp] theorem coeffYOdd_zero_mid (k j : ℕ) : coeffYOdd k 0 j = 0 := rfl
@[simp] theorem coeffYOdd_zero_right (k β : ℕ) : coeffYOdd k β 0 = 0 := by
  rcases β with _ | _ | β <;> [rfl; exact garvanX_zero_right _; rfl]
@[simp] theorem coeffYOdd_one (k j : ℕ) : coeffYOdd k 1 j = garvanX (2 * k - 1) j := rfl
@[simp] theorem coeffYOdd_zero_left (β j : ℕ) : coeffYOdd 0 β j = 0 := by
  induction β generalizing j with
  | zero => rfl
  | succ β ih =>
    rcases β with _ | β
    · simp [coeffYOdd_one]
    · rcases j with _ | j <;> simp [coeffYOdd, ih]

private theorem support_coeffYOdd_odd_subset (k β j : ℕ) :
    Function.support (fun i : ℕ ↦ coeffYOdd k β i * garvanM (4 * i - 1) (i + j - 1)) ⊆
      (Finset.Icc 1 (7 * j) : Set ℕ) := by
  intro i hi
  rw [Function.mem_support, ne_eq] at hi
  simp only [Finset.coe_Icc, Set.mem_Icc]
  refine ⟨?_, ?_⟩
  · by_contra! hlt; exact hi (by rw [show i = 0 by omega]; simp)
  · by_contra! hgt; rw [garvanM_eq_zero_of_lt (by omega), mul_zero] at hi; exact hi rfl

private theorem support_coeffYOdd_even_subset (k β j : ℕ) :
    Function.support (fun i : ℕ ↦ coeffYOdd k β i * garvanM (4 * i - 3) (i + j - 1)) ⊆
      (Finset.Icc 1 (7 * j) : Set ℕ) := by
  intro i hi
  rw [Function.mem_support, ne_eq] at hi
  simp only [Finset.coe_Icc, Set.mem_Icc]
  refine ⟨?_, ?_⟩
  · by_contra! hlt; exact hi (by rw [show i = 0 by omega]; simp)
  · by_contra! hgt; rw [garvanM_eq_zero_of_lt (by omega), mul_zero] at hi; exact hi rfl

/-- Odd-`β` recurrence for `coeffYOdd`. -/
theorem coeffYOdd_succ_of_odd {k β j : ℕ} (hβ : 1 ≤ β) (hodd : Odd β) (hj : 1 ≤ j) :
    coeffYOdd k (β + 1) j =
      ∑ᶠ i : ℕ, coeffYOdd k β i * garvanM (4 * i - 1) (i + j - 1) := by
  obtain ⟨β', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : β ≠ 0)
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  simp [coeffYOdd, hodd]

/-- Even-`β` recurrence for `coeffYOdd`. -/
theorem coeffYOdd_succ_of_even {k β j : ℕ} (hβ : 1 ≤ β) (heven : Even β) (hj : 1 ≤ j) :
    coeffYOdd k (β + 1) j =
      ∑ᶠ i : ℕ, coeffYOdd k β i * garvanM (4 * i - 3) (i + j - 1) := by
  obtain ⟨β', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : β ≠ 0)
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  simp [coeffYOdd, Nat.not_odd_iff_even.mpr heven]

/-- Finite-sum form of `coeffYOdd_succ_of_odd` over `Finset.Icc 1 (7 * j)`. -/
theorem coeffYOdd_succ_of_odd_eq_sum {k β j : ℕ} (hβ : 1 ≤ β) (hodd : Odd β) (hj : 1 ≤ j) :
    coeffYOdd k (β + 1) j =
      ∑ i ∈ Finset.Icc 1 (7 * j), coeffYOdd k β i * garvanM (4 * i - 1) (i + j - 1) :=
  (coeffYOdd_succ_of_odd hβ hodd hj).trans
    (finsum_eq_sum_of_support_subset _ (support_coeffYOdd_odd_subset k β j))

/-- Finite-sum form of `coeffYOdd_succ_of_even` over `Finset.Icc 1 (7 * j)`. -/
theorem coeffYOdd_succ_of_even_eq_sum {k β j : ℕ} (hβ : 1 ≤ β) (heven : Even β) (hj : 1 ≤ j) :
    coeffYOdd k (β + 1) j =
      ∑ i ∈ Finset.Icc 1 (7 * j), coeffYOdd k β i * garvanM (4 * i - 3) (i + j - 1) :=
  (coeffYOdd_succ_of_even hβ heven hj).trans
    (finsum_eq_sum_of_support_subset _ (support_coeffYOdd_even_subset k β j))

/-- Every entry `coeffYOdd k β j` is nonnegative. -/
theorem coeffYOdd_nonneg (k β j : ℕ) : 0 ≤ coeffYOdd k β j := by
  induction β generalizing j with
  | zero => simp
  | succ β ih =>
    rcases eq_or_ne β 0 with rfl | hβ0
    · simpa using garvanX_nonneg (2 * k - 1) j
    · rcases eq_or_ne j 0 with rfl | hj0
      · simp
      · rcases Nat.even_or_odd β with heven | hodd
        · rw [coeffYOdd_succ_of_even (by omega) heven (by omega)]
          exact finsum_nonneg fun i ↦ mul_nonneg (ih i) (garvanM_nonneg _ _)
        · rw [coeffYOdd_succ_of_odd (by omega) hodd (by omega)]
          exact finsum_nonneg fun i ↦ mul_nonneg (ih i) (garvanM_nonneg _ _)

/-- Finite-support bound for `coeffYOdd`: for `1 ≤ k` and `1 ≤ β`, `coeffYOdd k β j = 0`
whenever `7 ^ (2 * k + β - 2) ≤ j`. -/
theorem coeffYOdd_eq_zero_of_pow_le {k β j : ℕ} (hk : 1 ≤ k) (hβ : 1 ≤ β)
    (hj : 7 ^ (2 * k + β - 2) ≤ j) : coeffYOdd k β j = 0 := by
  induction β generalizing j with
  | zero => omega
  | succ β ih =>
    rcases eq_or_ne β 0 with rfl | hβ0
    · rw [coeffYOdd_one]
      exact garvanX_eq_zero_of_pow_le (by convert hj using 2; omega)
    · have hj1 : 1 ≤ j := le_trans (Nat.one_le_pow _ _ (by omega)) hj
      have hpow : 7 ^ (2 * k + (β + 1) - 2) = 7 * 7 ^ (2 * k + β - 2) := by
        rw [← pow_succ']; congr 1; omega
      rcases Nat.even_or_odd β with heven | hodd
      · rw [coeffYOdd_succ_of_even_eq_sum (by omega) heven hj1]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hpowi : 7 ^ (2 * k + β - 2) ≤ i
        · simp [ih (by omega) hpowi]
        · rw [hpow] at hj; rw [garvanM_eq_zero_of_gt (by omega), mul_zero]
      · rw [coeffYOdd_succ_of_odd_eq_sum (by omega) hodd hj1]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hpowi : 7 ^ (2 * k + β - 2) ≤ i
        · simp [ih (by omega) hpowi]
        · rw [hpow] at hj; rw [garvanM_eq_zero_of_gt (by omega), mul_zero]

/-- Coefficient arrays $y_{\beta, j}^{(2k)}$ in the generating-function identity for $b_{7^{2k}}$
(extended by `0` when `k = 0`, `β = 0`, or `j = 0`). -/
noncomputable def coeffYEven (k : ℕ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | 1, j => garvanX (2 * k - 1) j
  | _ + 2, 0 => 0
  | β + 2, j + 1 =>
    ∑ᶠ i : ℕ, coeffYEven k (β + 1) i * garvanM (4 * i) (i + (j + 1))

@[simp] theorem coeffYEven_zero_mid (k j : ℕ) : coeffYEven k 0 j = 0 := rfl
@[simp] theorem coeffYEven_zero_right (k β : ℕ) : coeffYEven k β 0 = 0 := by
  rcases β with _ | _ | β <;> [rfl; exact garvanX_zero_right _; rfl]
@[simp] theorem coeffYEven_one (k j : ℕ) : coeffYEven k 1 j = garvanX (2 * k - 1) j := rfl
@[simp] theorem coeffYEven_zero_left (β j : ℕ) : coeffYEven 0 β j = 0 := by
  induction β generalizing j with
  | zero => rfl
  | succ β ih =>
    rcases β with _ | β
    · simp [coeffYEven_one]
    · rcases j with _ | j <;> simp [coeffYEven, ih]

private theorem support_coeffYEven_subset (k β j : ℕ) :
    Function.support (fun i : ℕ ↦ coeffYEven k β i * garvanM (4 * i) (i + j)) ⊆
      (Finset.Icc 1 (7 * j) : Set ℕ) := by
  intro i hi
  rw [Function.mem_support, ne_eq] at hi
  simp only [Finset.coe_Icc, Set.mem_Icc]
  refine ⟨?_, ?_⟩
  · by_contra! hlt; exact hi (by rw [show i = 0 by omega]; simp)
  · by_contra! hgt; rw [garvanM_eq_zero_of_lt (by omega), mul_zero] at hi; exact hi rfl

/-- Recurrence for `coeffYEven`: for `1 ≤ β` and `1 ≤ j`,
`coeffYEven k (β + 1) j = ∑ᶠ i, coeffYEven k β i * garvanM (4 * i) (i + j)`. -/
theorem coeffYEven_succ {k β j : ℕ} (hβ : 1 ≤ β) (hj : 1 ≤ j) :
    coeffYEven k (β + 1) j = ∑ᶠ i : ℕ, coeffYEven k β i * garvanM (4 * i) (i + j) := by
  obtain ⟨β', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : β ≠ 0)
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rfl

/-- Finite-sum form of `coeffYEven_succ` over `Finset.Icc 1 (7 * j)`. -/
theorem coeffYEven_succ_eq_sum {k β j : ℕ} (hβ : 1 ≤ β) (hj : 1 ≤ j) :
    coeffYEven k (β + 1) j =
      ∑ i ∈ Finset.Icc 1 (7 * j), coeffYEven k β i * garvanM (4 * i) (i + j) :=
  (coeffYEven_succ hβ hj).trans
    (finsum_eq_sum_of_support_subset _ (support_coeffYEven_subset k β j))

/-- Every entry `coeffYEven k β j` is nonnegative. -/
theorem coeffYEven_nonneg (k β j : ℕ) : 0 ≤ coeffYEven k β j := by
  induction β generalizing j with
  | zero => simp
  | succ β ih =>
    rcases eq_or_ne β 0 with rfl | hβ0
    · simpa using garvanX_nonneg (2 * k - 1) j
    · rcases eq_or_ne j 0 with rfl | hj0
      · simp
      · rw [coeffYEven_succ (by omega) (by omega)]
        exact finsum_nonneg fun i ↦ mul_nonneg (ih i) (garvanM_nonneg _ _)

/-- Finite-support bound for `coeffYEven`: for `1 ≤ k` and `1 ≤ β`, `coeffYEven k β j = 0`
whenever `7 ^ (2 * k + β - 2) ≤ j`. -/
theorem coeffYEven_eq_zero_of_pow_le {k β j : ℕ} (hk : 1 ≤ k) (hβ : 1 ≤ β)
    (hj : 7 ^ (2 * k + β - 2) ≤ j) : coeffYEven k β j = 0 := by
  induction β generalizing j with
  | zero => omega
  | succ β ih =>
    rcases eq_or_ne β 0 with rfl | hβ0
    · rw [coeffYEven_one]
      exact garvanX_eq_zero_of_pow_le (by convert hj using 2; omega)
    · have hj1 : 1 ≤ j := le_trans (Nat.one_le_pow _ _ (by omega)) hj
      have hpow : 7 ^ (2 * k + (β + 1) - 2) = 7 * 7 ^ (2 * k + β - 2) := by
        rw [← pow_succ']; congr 1; omega
      rw [coeffYEven_succ_eq_sum (by omega) hj1]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hpowi : 7 ^ (2 * k + β - 2) ≤ i
      · simp [ih (by omega) hpowi]
      · rw [hpow] at hj; rw [garvanM_eq_zero_of_gt (by omega), mul_zero]

/-! ### 6. The $7$-adic Valuation `pi7` and Valuation Bounds for `garvanM` -/

/-- The $7$-adic valuation $\pi(n) \in \mathbb{N} \cup \{\infty\}$ of an integer `n`, defined as
`⊤` at `n = 0` and `(padicValNat 7 n.natAbs : ℕ)` for `n ≠ 0`. -/
noncomputable def pi7 (n : ℤ) : WithTop ℕ :=
  if n = 0 then (⊤ : WithTop ℕ) else ((padicValNat 7 n.natAbs : ℕ) : WithTop ℕ)

/-- Definitional unfolding of `pi7`. -/
theorem pi7_def (n : ℤ) :
    pi7 n = if n = 0 then (⊤ : WithTop ℕ) else ((padicValNat 7 n.natAbs : ℕ) : WithTop ℕ) :=
  rfl

@[simp] theorem pi7_zero : pi7 0 = ⊤ := rfl

/-- Explicit $7$-adic valuation of a nonzero integer `n`. -/
theorem pi7_of_ne_zero {n : ℤ} (hn : n ≠ 0) : pi7 n = (padicValNat 7 n.natAbs : ℕ) := by
  simp [pi7_def, hn]

@[simp] theorem pi7_eq_top_iff {n : ℤ} : pi7 n = ⊤ ↔ n = 0 := by
  by_cases hn : n = 0 <;> simp [pi7_def, hn]

@[simp] theorem pi7_one : pi7 1 = 0 := by
  simp [pi7_of_ne_zero one_ne_zero, Nat.padicValNat_def]

@[simp] theorem pi7_neg (n : ℤ) : pi7 (-n) = pi7 n := by
  by_cases hn : n = 0 <;> simp [pi7_def, hn]

/-- Explicit $7$-adic valuation of a nonzero natural number `n`. -/
theorem pi7_natCast {n : ℕ} (hn : n ≠ 0) : pi7 (n : ℤ) = (padicValNat 7 n : ℕ) := by
  rw [pi7_of_ne_zero (Int.natCast_ne_zero.mpr hn), Int.natAbs_natCast]

/-- Divisibility characterization of `pi7`: `(k : WithTop ℕ) ≤ pi7 n ↔ (7 : ℤ) ^ k ∣ n`. -/
theorem le_pi7_iff_pow_dvd {n : ℤ} {k : ℕ} :
    (k : WithTop ℕ) ≤ pi7 n ↔ (7 : ℤ) ^ k ∣ n := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [pi7_of_ne_zero hn, Nat.cast_le, Nat.padicValNat_def,
      ← Nat.pow_dvd_iff_le_multiplicity (by decide) (Int.natAbs_ne_zero.mpr hn),
      ← Int.natCast_dvd, Nat.cast_pow]
    rfl

/-- Natural-number divisibility characterization of `pi7 (n : ℤ)`. -/
theorem le_pi7_natCast_iff_pow_dvd {n k : ℕ} :
    (k : WithTop ℕ) ≤ pi7 (n : ℤ) ↔ 7 ^ k ∣ n := by
  rw [le_pi7_iff_pow_dvd, show (7 : ℤ) ^ k = ((7 ^ k : ℕ) : ℤ) by push_cast; rfl,
    Int.natCast_dvd_natCast]

/-- Congruence form of `le_pi7_natCast_iff_pow_dvd`. -/
theorem mod_eq_zero_of_le_pi7 {n k : ℕ} (h : (k : WithTop ℕ) ≤ pi7 (n : ℤ)) :
    n % 7 ^ k = 0 :=
  Nat.dvd_iff_mod_eq_zero.mp (le_pi7_natCast_iff_pow_dvd.mp h)

@[simp] theorem pi7_seven_pow (k : ℕ) : pi7 ((7 : ℤ) ^ k) = k := by
  rw [show (7 : ℤ) ^ k = ((7 ^ k : ℕ) : ℤ) by norm_cast, pi7_natCast (by positivity),
    Nat.padicValNat_def, multiplicity_base_pow (by omega)]

@[simp] theorem pi7_seven : pi7 7 = 1 := by simpa using pi7_seven_pow 1

/-- Multiplicativity of `pi7`: `pi7 (a * b) = pi7 a + pi7 b`. -/
theorem pi7_mul (a b : ℤ) : pi7 (a * b) = pi7 a + pi7 b := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  by_cases ha : a = 0; · simp [ha]
  by_cases hb : b = 0; · simp [hb]
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  rw [pi7_of_ne_zero ha, pi7_of_ne_zero hb, pi7_of_ne_zero hab, Int.natAbs_mul,
    Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def,
    Nat.multiplicity_mul (Int.natAbs_ne_zero.mpr ha) (Int.natAbs_ne_zero.mpr hb),
    Nat.cast_add]

private lemma min_le_pi7_add_of_le {a b : ℤ} (hle : pi7 a ≤ pi7 b) :
    pi7 a ≤ pi7 (a + b) := by
  by_cases ha : a = 0
  · have htop : pi7 b = ⊤ := top_le_iff.mp (by simpa [ha] using hle)
    rw [pi7_eq_top_iff] at htop
    simp [ha, htop]
  · rw [pi7_of_ne_zero ha, le_pi7_iff_pow_dvd]
    have hda : (7 : ℤ) ^ padicValNat 7 a.natAbs ∣ a :=
      le_pi7_iff_pow_dvd.mp (by rw [pi7_of_ne_zero ha])
    have hdb : (7 : ℤ) ^ padicValNat 7 a.natAbs ∣ b :=
      le_pi7_iff_pow_dvd.mp (by rwa [← pi7_of_ne_zero ha])
    exact dvd_add hda hdb

/-- Ultrametric inequality for `pi7`: `min (pi7 a) (pi7 b) ≤ pi7 (a + b)`. -/
theorem min_le_pi7_add (a b : ℤ) : min (pi7 a) (pi7 b) ≤ pi7 (a + b) := by
  rcases le_total (pi7 a) (pi7 b) with hle | hle
  · rw [min_eq_left hle]; exact min_le_pi7_add_of_le hle
  · rw [min_eq_right hle, add_comm]; exact min_le_pi7_add_of_le hle

/-- Lower bound on `pi7` of a finite sum from a uniform lower bound on its terms. -/
theorem le_pi7_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ) (b : WithTop ℕ)
    (hf : ∀ i ∈ s, b ≤ pi7 (f i)) : b ≤ pi7 (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.sum_cons]
    exact (le_min (hf a (Finset.mem_cons_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))).trans (min_le_pi7_add _ _)

/-- Lower bound on `pi7` of a `finsum` from a uniform lower bound on its terms. -/
theorem le_pi7_finsum {ι : Type*} (f : ι → ℤ) (b : WithTop ℕ)
    (hf : ∀ i, b ≤ pi7 (f i)) : b ≤ pi7 (∑ᶠ i, f i) := by
  classical
  rw [finsum_def]
  split_ifs with hfin
  · exact le_pi7_finset_sum hfin.toFinset f b fun i _ ↦ hf i
  · simp

private lemma garvanM_pow_dvd (i j : ℕ) :
    (7 : ℤ) ^ ((7 * j - 2 * i - 1) / 4) ∣ garvanM i j := by
  induction i using Nat.strong_induction_on generalizing j with
  | ind i ih =>
    rcases eq_or_ne i 0 with rfl | hi0; · simp
    rcases eq_or_ne j 0 with rfl | hj0; · simp
    by_cases hi7 : i ≤ 7
    · rw [garvanM_of_le_seven hi0 hj0 hi7]
      by_cases hj14 : j ≤ 14
      · exact (by decide : ∀ r : Fin 8, ∀ s : Fin 15,
            (7 : ℤ) ^ ((7 * s.1 - 2 * r.1 - 1) / 4) ∣ garvanMBase r.1 s.1)
          ⟨i, by omega⟩ ⟨j, by omega⟩
      · simp [garvanMBase, show 15 ≤ j by omega]
    · by_cases hj2 : j ≤ 2
      · rcases eq_or_ne j 1 with rfl | hj1
        · rw [garvanM_one_of_four_le (i := i) (by omega)]; simp
        · have : j = 2 := by omega
          subst this; rw [garvanM_two_of_eight_le (i := i) (by omega)]; simp
      · rw [garvanM_rec (by omega) j]
        have step : ∀ (c : ℤ) (a b e : ℕ), 1 ≤ a → a ≤ i → b ≤ j → (7 : ℤ) ^ e ∣ c →
            (7 * j - 2 * i - 1) / 4 ≤ e + (7 * (j - b) - 2 * (i - a) - 1) / 4 →
            (7 : ℤ) ^ ((7 * j - 2 * i - 1) / 4) ∣ c * garvanM (i - a) (j - b) := by
          intro c a b e ha1 _ _ hce hle
          have hmul := mul_dvd_mul hce (ih (i - a) (by omega) (j - b))
          rw [← pow_add] at hmul
          exact dvd_trans (pow_dvd_pow (7 : ℤ) hle) hmul
        refine dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add
          (dvd_add ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
        · exact step 7 3 1 1 (by omega) (by omega) (by omega) (dvd_refl 7) (by omega)
        · exact step 35 2 1 1 (by omega) (by omega) (by omega) ⟨5, by norm_num⟩ (by omega)
        · exact step 49 1 1 2 (by omega) (by omega) (by omega) ⟨1, by norm_num⟩ (by omega)
        · simpa using step 1 7 2 0 (by omega) (by omega) (by omega) (one_dvd 1) (by omega)
        · exact step 7 6 2 1 (by omega) (by omega) (by omega) (dvd_refl 7) (by omega)
        · exact step 21 5 2 1 (by omega) (by omega) (by omega) ⟨3, by norm_num⟩ (by omega)
        · exact step 49 4 2 2 (by omega) (by omega) (by omega) ⟨1, by norm_num⟩ (by omega)
        · exact step 147 3 2 2 (by omega) (by omega) (by omega) ⟨3, by norm_num⟩ (by omega)
        · exact step 343 2 2 3 (by omega) (by omega) (by omega) ⟨1, by norm_num⟩ (by omega)
        · exact step 343 1 2 3 (by omega) (by omega) (by omega) ⟨1, by norm_num⟩ (by omega)

/-- Lower bound on the $7$-adic valuation of Garvan's matrix entries:
`pi7 (garvanM i j) ≥ ((7 * j - 2 * i - 1) / 4 : ℕ)` for all `i, j : ℕ`. -/
theorem garvanM_pi7_ge (i j : ℕ) :
    (((7 * j - 2 * i - 1) / 4 : ℕ) : WithTop ℕ) ≤ pi7 (garvanM i j) :=
  le_pi7_iff_pow_dvd.mpr (garvanM_pow_dvd i j)

/-- Specialization of `garvanM_pi7_ge` to `(4 * i - 1, i + j - 1)` for `1 ≤ i`, `1 ≤ j`. -/
theorem garvanM_pi7_four_sub_one_ge {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    (((7 * j - i - 6) / 4 : ℕ) : WithTop ℕ) ≤ pi7 (garvanM (4 * i - 1) (i + j - 1)) := by
  have h := garvanM_pi7_ge (4 * i - 1) (i + j - 1)
  rwa [show 7 * (i + j - 1) - 2 * (4 * i - 1) - 1 = 7 * j - i - 6 by omega] at h

/-- Specialization of `garvanM_pi7_ge` to `(4 * i - 3, i + j - 1)` for `1 ≤ i`, `1 ≤ j`. -/
theorem garvanM_pi7_four_sub_three_ge {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    (((7 * j - i - 2) / 4 : ℕ) : WithTop ℕ) ≤ pi7 (garvanM (4 * i - 3) (i + j - 1)) := by
  have h := garvanM_pi7_ge (4 * i - 3) (i + j - 1)
  rwa [show 7 * (i + j - 1) - 2 * (4 * i - 3) - 1 = 7 * j - i - 2 by omega] at h

/-- Specialization of `garvanM_pi7_ge` to `(4 * i, i + j)`. -/
theorem garvanM_pi7_four_ge (i j : ℕ) :
    (((7 * j - i - 1) / 4 : ℕ) : WithTop ℕ) ≤ pi7 (garvanM (4 * i) (i + j)) := by
  have h := garvanM_pi7_ge (4 * i) (i + j)
  rwa [show 7 * (i + j) - 2 * (4 * i) - 1 = 7 * j - i - 1 by omega] at h

end Papers.arxiv_2503_02366
