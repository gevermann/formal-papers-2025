module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivashankar C., HemanthKumar B., D. S.
   Gireesh, "On 2-color partitions where one of the color is multiples of $5^k$",
   arXiv:2503.10113, https://arxiv.org/abs/2503.10113. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.ColoredPartition
public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.Combinatorics.Enumerative.WeightedPartition
public import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import PaperLib.NumberTheory.QSeries.TwoDissection
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Multiplicity

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Generating-Series Identities for 2-Color Partitions ($p_{1,5^k}$)

Core mathematical objects, combinatorial partition counts, $q$-series operators, and recursive
coefficient arrays for 2-color partitions where one color appears only in parts divisible by $\ell$
(and specifically $\ell = 5^k$).

## Main declarations

* `TwoColorMultPartition`, `twoColorMultPartitionCount`, `twoColorMultPartitionSeries`,
  `twoColorMultPartitionSeries_mul_euler_eq_one`: 2-color partitions with one color restricted to
  multiples of $\ell$, their enumerating function $p_{1,\ell}(n)$, and the generating-series
  identity $\sum_{n \ge 0} p_{1,\ell}(n) q^n = (f_1 f_\ell)^{-1}$.
* `huffingFive`: the modulo-5 huffing operator
  $H(\sum_{n \ge 0} a_n q^n) = \sum_{n \ge 0} a_{5n} q^{5n}$ and its algebraic/dissection API.
* `deltaFivePow`: the modular inverse $\delta_k$ of $24$ modulo $5^k$ and its closed forms for
  odd and even indices.
* `hhMatrix`, `hhCoeff`, `seqYOdd`, `seqYEven`: the Hirschhorn--Hunt transition matrix
  $M = (m_{i,j})$, coefficient vectors $\mathbf{x}_k$, and auxiliary coefficient sequences
  $y^{(2k-1)}_{\beta, j}$ and $y^{(2k)}_{\beta, j}$, together with support bounds.
* `fiveVal`, `pNegTwo`: the $5$-adic valuation $\pi : \mathbb{N} \to \mathbb{N}\infty$
  (`emultiplicity 5`) and the $2$-component partition count $p_{-2}(n)$.

## Source correspondence

Corresponds to Sections 1--4 of `main.tex` (`arXiv:2503.10113`):
* Section 1: $f_r$, $\delta_k$, $M = (m_{i,j})$ and
  $\mathbf{x}_k$, $p_{1,\ell}(n)$ and `\label{bl}`.
* Section 2: the huffing operator $H$.
* Section 3: $y^{(2k-1)}_{\beta, j}$ and $y^{(2k)}_{\beta, j}$.
* Section 4: $\pi(n)$ and $p_{-2}(n)$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_10113

open PowerSeries
open scoped PowerSeries.WithPiTopology

/-! ### 2-Color Partitions With One Color Restricted to Multiples of $\ell$ -/

/-- Weight multiplicity sequence assigning `2` colors to positive parts divisible by `ℓ` and
`1` color otherwise. -/
def twoColorMultWeight (ℓ m : ℕ) : ℕ := if ℓ ∣ m then 2 else 1

@[simp] theorem twoColorMultWeight_of_dvd {ℓ m : ℕ} (h : ℓ ∣ m) :
    twoColorMultWeight ℓ m = 2 := by simp [twoColorMultWeight, h]

@[simp] theorem twoColorMultWeight_of_not_dvd {ℓ m : ℕ} (h : ¬ ℓ ∣ m) :
    twoColorMultWeight ℓ m = 1 := by simp [twoColorMultWeight, h]

/-- Canonical carrier of 2-color integer partitions of `n` where the second color appears only in
parts that are multiples of `ℓ`. -/
abbrev TwoColorMultPartition (ℓ n : ℕ) : Type :=
  Combinatorics.ColoredPartition (twoColorMultWeight ℓ) n

/-- The number $p_{1,\ell}(n)$ of 2-color partitions of `n` where one color appears only in parts
that are multiples of `ℓ`. -/
noncomputable def twoColorMultPartitionCount (ℓ n : ℕ) : ℕ :=
  Combinatorics.weightedPartitionCount (twoColorMultWeight ℓ) n

/-- Definitional unfolding of `twoColorMultPartitionCount`. -/
theorem twoColorMultPartitionCount_def (ℓ n : ℕ) :
    twoColorMultPartitionCount ℓ n =
      Combinatorics.weightedPartitionCount (twoColorMultWeight ℓ) n := rfl

/-- `twoColorMultPartitionCount ℓ n` equals the cardinality of `TwoColorMultPartition ℓ n`. -/
theorem card_twoColorMultPartition (ℓ n : ℕ) :
    Fintype.card (TwoColorMultPartition ℓ n) = twoColorMultPartitionCount ℓ n :=
  Combinatorics.card_coloredPartition (twoColorMultWeight ℓ) n

@[simp] theorem twoColorMultPartitionCount_zero (ℓ : ℕ) :
    twoColorMultPartitionCount ℓ 0 = 1 :=
  Combinatorics.weightedPartitionCount_zero _

/-- Ordinary generating series $\sum_{n \ge 0} p_{1,\ell}(n) X^n \in R\llbracket X \rrbracket$. -/
noncomputable def twoColorMultPartitionSeries (R : Type*) [Semiring R] (ℓ : ℕ) : R⟦X⟧ :=
  weightedPartitionSeries R (twoColorMultWeight ℓ)

@[simp] theorem coeff_twoColorMultPartitionSeries (R : Type*) [Semiring R] (ℓ n : ℕ) :
    coeff n (twoColorMultPartitionSeries R ℓ) = (twoColorMultPartitionCount ℓ n : R) :=
  coeff_weightedPartitionSeries R (twoColorMultWeight ℓ) n

@[simp] theorem map_twoColorMultPartitionSeries {R S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) (ℓ : ℕ) :
    map φ (twoColorMultPartitionSeries R ℓ) = twoColorMultPartitionSeries S ℓ :=
  map_weightedPartitionSeries φ (twoColorMultWeight ℓ)

private lemma weightedPartitionSeries_ind_dvd (R : Type*) [CommRing R] {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    weightedPartitionSeries R (fun m ↦ if ℓ ∣ m then 1 else 0) =
      expand ℓ hℓ (Nat.Partition.partitionSeries R) := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  ext d
  have h1 : X ^ (d + 1) ∣
      weightedPartitionSeries R (fun m ↦ if ℓ ∣ m then 1 else 0) -
        ∏ m ∈ Finset.range (ℓ * (d + 1)),
          (((oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ ^
            (if ℓ ∣ m + 1 then 1 else 0) : R⟦X⟧ˣ) : R⟦X⟧) := by
    rw [X_pow_dvd_iff]
    intro k hk
    rw [map_sub, sub_eq_zero]
    have hk_le : k ≤ ℓ * (d + 1) := by
      have : 1 ≤ ℓ := Nat.pos_of_ne_zero hℓ
      nlinarith
    exact coeff_weightedPartitionSeries_eq_coeff_prod _ hk_le
  have h2 : X ^ (d + 1) ∣
      expand ℓ hℓ (Nat.Partition.partitionSeries R) -
        ∏ i ∈ Finset.range (d + 1), expand ℓ hℓ (∑' j : ℕ, (X : R⟦X⟧) ^ ((i + 1) * j)) := by
    have hdvd_p : X ^ (d + 1) ∣ Nat.Partition.partitionSeries R -
        ∏ i ∈ Finset.range (d + 1), ∑' j : ℕ, (X : R⟦X⟧) ^ ((i + 1) * j) := by
      rw [X_pow_dvd_iff]
      intro r hr
      rw [map_sub, sub_eq_zero, Nat.Partition.coeff_partitionSeries]
      have hprod_eq : (∏ i ∈ Finset.range (d + 1), ∑' j : ℕ, (X : R⟦X⟧) ^ ((i + 1) * j)) =
          ∏ i ∈ Finset.range (d + 1),
            (((oneSubXPowUnit R (i + 1) i.succ_ne_zero)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        apply (oneSubXPowUnit R (i + 1) i.succ_ne_zero).isUnit.mul_left_cancel
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        have h1s : (oneSubXPowUnit R (i + 1) i.succ_ne_zero : R⟦X⟧) =
            1 - (X : R⟦X⟧) ^ (i + 1) := rfl
        rw [h1s, mul_comm]
        simp_rw [pow_mul]
        exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
      rw [hprod_eq]
      have hcw := coeff_weightedPartitionSeries_eq_coeff_prod (R := R) (fun _ ↦ 1) (n := r)
        (N := d + 1) (by omega)
      simp only [pow_one] at hcw
      rw [← hcw, coeff_weightedPartitionSeries, Combinatorics.weightedPartitionCount_const_one]
    have hdvd_exp : X ^ (d + 1) ∣ expand ℓ hℓ (Nat.Partition.partitionSeries R -
        ∏ i ∈ Finset.range (d + 1), ∑' j : ℕ, (X : R⟦X⟧) ^ ((i + 1) * j)) := by
      obtain ⟨q, hq⟩ := hdvd_p
      rw [hq, map_mul, map_pow, expand_X, ← pow_mul]
      refine dvd_mul_of_dvd_left (pow_dvd_pow (X : R⟦X⟧) ?_) _
      have : 1 ≤ ℓ := Nat.pos_of_ne_zero hℓ
      nlinarith
    rw [map_sub, map_prod] at hdvd_exp
    exact hdvd_exp
  have hfin : (∏ m ∈ Finset.range (ℓ * (d + 1)),
      (((oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ ^
        (if ℓ ∣ m + 1 then 1 else 0) : R⟦X⟧ˣ) : R⟦X⟧)) =
      ∏ i ∈ Finset.range (d + 1), expand ℓ hℓ (∑' j : ℕ, (X : R⟦X⟧) ^ ((i + 1) * j)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range (ℓ * (d + 1))) (fun m ↦ ℓ ∣ m + 1)]
    have hnot : (∏ m ∈ (Finset.range (ℓ * (d + 1))).filter (fun m ↦ ¬ ℓ ∣ m + 1),
        (((oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ ^
          (if ℓ ∣ m + 1 then 1 else 0) : R⟦X⟧ˣ) : R⟦X⟧)) = 1 := by
      refine Finset.prod_eq_one fun m hm ↦ ?_
      have hnd := (Finset.mem_filter.mp hm).2
      rw [ite_eq_right hnd, pow_zero, Units.val_one]
    rw [hnot, mul_one]
    refine (Finset.prod_nbij (fun i : ℕ ↦ ℓ * (i + 1) - 1) ?_ ?_ ?_ ?_).symm
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_filter, Finset.mem_range]
      have hpos : 1 ≤ ℓ * (i + 1) := Nat.mul_pos (Nat.pos_of_ne_zero hℓ) (Nat.succ_pos i)
      have hmul : ℓ * (i + 1) ≤ ℓ * (d + 1) := Nat.mul_le_mul_left ℓ hi
      refine ⟨by omega, ?_⟩
      rw [Nat.sub_add_cancel hpos]
      exact dvd_mul_right ℓ (i + 1)
    · intro i₁ _ i₂ _ h
      dsimp only at h
      have hp1 : 1 ≤ ℓ * (i₁ + 1) := Nat.mul_pos (Nat.pos_of_ne_zero hℓ) (Nat.succ_pos i₁)
      have hp2 : 1 ≤ ℓ * (i₂ + 1) := Nat.mul_pos (Nat.pos_of_ne_zero hℓ) (Nat.succ_pos i₂)
      have hmul : ℓ * (i₁ + 1) = ℓ * (i₂ + 1) := by omega
      exact Nat.succ.inj (Nat.mul_left_cancel (Nat.pos_of_ne_zero hℓ) hmul)
    · intro m hm
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm
      rcases hm with ⟨hm1, ⟨q, hq⟩⟩
      have hqpos : 1 ≤ q := by
        rcases eq_or_ne q 0 with rfl | hq0
        · simp at hq
        · exact Nat.pos_of_ne_zero hq0
      refine ⟨q - 1, Finset.mem_range.mpr ?_, ?_⟩
      · have hle : ℓ * q ≤ ℓ * (d + 1) := by omega
        have hqle : q ≤ d + 1 := Nat.le_of_mul_le_mul_left hle (Nat.pos_of_ne_zero hℓ)
        omega
      · dsimp only
        rw [Nat.sub_add_cancel hqpos, ← hq, Nat.add_sub_cancel]
    · intro i _
      have hpos : 1 ≤ ℓ * (i + 1) := Nat.mul_pos (Nat.pos_of_ne_zero hℓ) (Nat.succ_pos i)
      have hsub : ℓ * (i + 1) - 1 + 1 = ℓ * (i + 1) := Nat.sub_add_cancel hpos
      simp only [hsub, ite_eq_left (dvd_mul_right ℓ (i + 1)), pow_one]
      symm
      apply (oneSubXPowUnit R (ℓ * (i + 1)) (by omega)).isUnit.mul_left_cancel
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      have h1s : (oneSubXPowUnit R (ℓ * (i + 1)) (by omega) : R⟦X⟧) =
          1 - (X : R⟦X⟧) ^ (ℓ * (i + 1)) := rfl
      rw [h1s, mul_comm]
      have hexp : expand ℓ hℓ (∑' j : ℕ, (X : R⟦X⟧) ^ ((i + 1) * j)) =
          ∑' j : ℕ, ((X : R⟦X⟧) ^ (ℓ * (i + 1))) ^ j := by
        simp_rw [pow_mul]
        rw [expand_tsum (PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero
          (by simp)) ℓ hℓ]
        congr 1; funext j
        simp [map_pow, expand_X]
      rw [hexp]
      exact (PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero
        (f := (X : R⟦X⟧) ^ (ℓ * (i + 1))) (by simp [zero_pow (by omega : ℓ * (i + 1) ≠ 0)])).symm
  have hdvd_eq : X ^ (d + 1) ∣
      weightedPartitionSeries R (fun m ↦ if ℓ ∣ m then 1 else 0) -
        expand ℓ hℓ (Nat.Partition.partitionSeries R) := by
    have hdiff :
        weightedPartitionSeries R (fun m ↦ if ℓ ∣ m then 1 else 0) -
          expand ℓ hℓ (Nat.Partition.partitionSeries R) =
        (weightedPartitionSeries R (fun m ↦ if ℓ ∣ m then 1 else 0) -
          ∏ m ∈ Finset.range (ℓ * (d + 1)),
            (((oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ ^
              (if ℓ ∣ m + 1 then 1 else 0) : R⟦X⟧ˣ) : R⟦X⟧)) -
        (expand ℓ hℓ (Nat.Partition.partitionSeries R) -
          ∏ i ∈ Finset.range (d + 1), expand ℓ hℓ (∑' j : ℕ, (X : R⟦X⟧) ^ ((i + 1) * j))) := by
      rw [hfin]; ring
    rw [hdiff]
    exact dvd_sub h1 h2
  have h0 := X_pow_dvd_iff.mp hdvd_eq d (Nat.lt_succ_self d)
  rwa [map_sub, sub_eq_zero] at h0

/-- Generating-series factorization for 2-color partitions with one color restricted to
multiples of `ℓ`: $\sum_{n \ge 0} p_{1,\ell}(n) X^n = \frac{1}{f_1 f_\ell}$. -/
theorem twoColorMultPartitionSeries_mul_euler_eq_one (R : Type*) [CommRing R]
    {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    twoColorMultPartitionSeries R ℓ *
      (pentagonalSeries R * expand ℓ hℓ (pentagonalSeries R)) = 1 := by
  have hw : twoColorMultWeight ℓ =
      fun m ↦ (1 : ℕ) + (if ℓ ∣ m then 1 else 0) := by
    funext m; simp only [twoColorMultWeight]; split_ifs <;> rfl
  rw [twoColorMultPartitionSeries, hw, weightedPartitionSeries_add,
    weightedPartitionSeries_const_one, weightedPartitionSeries_ind_dvd R hℓ]
  calc (Nat.Partition.partitionSeries R * expand ℓ hℓ (Nat.Partition.partitionSeries R)) *
        (pentagonalSeries R * expand ℓ hℓ (pentagonalSeries R))
      = (Nat.Partition.partitionSeries R * pentagonalSeries R) *
          expand ℓ hℓ (Nat.Partition.partitionSeries R * pentagonalSeries R) := by
        rw [map_mul]; ring
    _ = 1 := by
        rw [Nat.Partition.partitionSeries_mul_pentagonalSeries, map_one, mul_one]

/-- Explicit inverse form of the generating function of $p_{1,\ell}(n)$ in `R⟦X⟧`. -/
theorem twoColorMultPartitionSeries_eq_ringInverse (R : Type*) [CommRing R]
    {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    twoColorMultPartitionSeries R ℓ =
      Ring.inverse (pentagonalSeries R) * Ring.inverse (expand ℓ hℓ (pentagonalSeries R)) := by
  refine ((isUnit_pentagonalSeries R).mul (isUnit_expand_pentagonalSeries R hℓ)).mul_right_cancel ?_
  calc twoColorMultPartitionSeries R ℓ *
        (pentagonalSeries R * expand ℓ hℓ (pentagonalSeries R))
      = 1 := twoColorMultPartitionSeries_mul_euler_eq_one R hℓ
    _ = (Ring.inverse (pentagonalSeries R) * pentagonalSeries R) *
          (Ring.inverse (expand ℓ hℓ (pentagonalSeries R)) * expand ℓ hℓ (pentagonalSeries R)) := by
        rw [Ring.inverse_mul_cancel _ (isUnit_pentagonalSeries R),
          Ring.inverse_mul_cancel _ (isUnit_expand_pentagonalSeries R hℓ), mul_one]
    _ = (Ring.inverse (pentagonalSeries R) * Ring.inverse (expand ℓ hℓ (pentagonalSeries R))) *
          (pentagonalSeries R * expand ℓ hℓ (pentagonalSeries R)) := by ring

/-! ### The Modulo-5 Huffing Operator $H$ -/

/-- The modulo-5 huffing operator $H(\sum_{n \ge 0} a_n X^n) = \sum_{n \ge 0} a_{5n} X^{5n}$ on
`R⟦X⟧`. -/
noncomputable def huffingFive {R : Type*} [CommRing R] (f : R⟦X⟧) : R⟦X⟧ :=
  expand 5 (NeZero.ne 5) (dissect 5 0 f)

theorem huffingFive_def {R : Type*} [CommRing R] (f : R⟦X⟧) :
    huffingFive f = expand 5 (NeZero.ne 5) (dissect 5 0 f) := rfl

@[simp] theorem coeff_huffingFive_five_mul {R : Type*} [CommRing R] (f : R⟦X⟧) (n : ℕ) :
    coeff (5 * n) (huffingFive f) = coeff (5 * n) f := by
  rw [huffingFive_def, coeff_expand_mul, coeff_dissect, add_zero]

theorem coeff_huffingFive_of_not_dvd {R : Type*} [CommRing R] (f : R⟦X⟧) {n : ℕ}
    (hn : ¬ 5 ∣ n) : coeff n (huffingFive f) = 0 :=
  coeff_expand_of_not_dvd 5 (NeZero.ne 5) (dissect 5 0 f) hn

@[simp] theorem huffingFive_zero {R : Type*} [CommRing R] :
    huffingFive (0 : R⟦X⟧) = 0 := by
  rw [huffingFive_def, dissect_zero, map_zero]

@[simp] theorem huffingFive_add {R : Type*} [CommRing R] (f g : R⟦X⟧) :
    huffingFive (f + g) = huffingFive f + huffingFive g := by
  rw [huffingFive_def, dissect_add, map_add, ← huffingFive_def, ← huffingFive_def]

@[simp] theorem huffingFive_sub {R : Type*} [CommRing R] (f g : R⟦X⟧) :
    huffingFive (f - g) = huffingFive f - huffingFive g := by
  rw [huffingFive_def, dissect_sub, map_sub, ← huffingFive_def, ← huffingFive_def]

@[simp] theorem huffingFive_neg {R : Type*} [CommRing R] (f : R⟦X⟧) :
    huffingFive (-f) = -huffingFive f := by
  rw [huffingFive_def, dissect_neg, map_neg, ← huffingFive_def]

@[simp] theorem huffingFive_C_mul {R : Type*} [CommRing R] (c : R) (f : R⟦X⟧) :
    huffingFive (C c * f) = C c * huffingFive f := by
  rw [huffingFive_def, dissect_C_mul, map_mul, expand_C, ← huffingFive_def]

@[simp] theorem huffingFive_smul {R : Type*} [CommRing R] (c : R) (f : R⟦X⟧) :
    huffingFive (c • f) = c • huffingFive f := by
  rw [huffingFive_def, dissect_smul, map_smul, ← huffingFive_def]

theorem huffingFive_expand_five_mul {R : Type*} [CommRing R] (f g : R⟦X⟧) :
    huffingFive (expand 5 (NeZero.ne 5) f * g) =
      expand 5 (NeZero.ne 5) f * huffingFive g := by
  rw [huffingFive_def, dissect_expand_mul (NeZero.ne 5) (by decide : 0 < 5), map_mul,
    huffingFive_def]

theorem huffingFive_mul_expand_five {R : Type*} [CommRing R] (f g : R⟦X⟧) :
    huffingFive (f * expand 5 (NeZero.ne 5) g) =
      huffingFive f * expand 5 (NeZero.ne 5) g := by
  rw [mul_comm, huffingFive_expand_five_mul, mul_comm]

theorem huffingFive_X_pow_five_mul {R : Type*} [CommRing R] (k : ℕ) (f : R⟦X⟧) :
    huffingFive (X ^ (5 * k) * f) = X ^ (5 * k) * huffingFive f := by
  have hX : (X : R⟦X⟧) ^ (5 * k) = expand 5 (NeZero.ne 5) (X ^ k) := by
    rw [map_pow, expand_X, ← pow_mul]
  rw [hX, huffingFive_expand_five_mul]

theorem huffingFive_X_pow_of_not_dvd {R : Type*} [CommRing R] {r : ℕ} (hr : ¬ 5 ∣ r) :
    huffingFive ((X : R⟦X⟧) ^ r) = 0 := by
  ext n
  by_cases hn : 5 ∣ n
  · obtain ⟨k, rfl⟩ := hn
    rw [coeff_huffingFive_five_mul, map_zero, coeff_X_pow]
    split_ifs with heq
    · subst heq; exact absurd ⟨k, rfl⟩ hr
    · rfl
  · rw [coeff_huffingFive_of_not_dvd _ hn, map_zero]

/-! ### Modular Inverses $\delta_k$ of $24$ Modulo $5^k$ -/

/-- The canonical representative $\delta_k \in \{1, \dots, 5^k - 1\}$ of $24^{-1} \bmod 5^k$ for
$k \ge 1$, given explicitly by $(19 \cdot 5^k + 1)/24$ for odd $k$ and $(23 \cdot 5^k + 1)/24$ for
even $k$. -/
def deltaFivePow (k : ℕ) : ℕ :=
  (if Even k then 23 * 5 ^ k + 1 else 19 * 5 ^ k + 1) / 24

private lemma twentyFour_dvd_odd_fivePow (k : ℕ) :
    24 ∣ 19 * 5 ^ (2 * k + 1) + 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨25 * m - 1, ?_⟩
    have hpow : 5 ^ (2 * (k + 1) + 1) = 25 * 5 ^ (2 * k + 1) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]; ring
    omega

private lemma twentyFour_dvd_even_fivePow (k : ℕ) :
    24 ∣ 23 * 5 ^ (2 * k) + 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨25 * m - 1, ?_⟩
    have hpow : 5 ^ (2 * (k + 1)) = 25 * 5 ^ (2 * k) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
    omega

theorem twentyFour_mul_deltaFivePow (k : ℕ) :
    24 * deltaFivePow k = (if Even k then 23 else 19) * 5 ^ k + 1 := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hev : Even (m + m) := ⟨m, rfl⟩
    simp only [deltaFivePow, hev, ↓reduceIte]
    rw [← two_mul]
    exact Nat.mul_div_cancel' (twentyFour_dvd_even_fivePow m)
  · have hodd : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
    simp only [deltaFivePow, hodd, ↓reduceIte]
    exact Nat.mul_div_cancel' (twentyFour_dvd_odd_fivePow m)

theorem deltaFivePow_odd {k : ℕ} (hk : 1 ≤ k) :
    deltaFivePow (2 * k - 1) = (19 * 5 ^ (2 * k - 1) + 1) / 24 := by
  have hodd : ¬ Even (2 * k - 1) := by
    rw [Nat.not_even_iff_odd]; exact ⟨k - 1, by omega⟩
  simp [deltaFivePow, hodd]

theorem deltaFivePow_even (k : ℕ) :
    deltaFivePow (2 * k) = (23 * 5 ^ (2 * k) + 1) / 24 := by
  have hev : Even (2 * k) := ⟨k, by omega⟩
  simp [deltaFivePow, hev]

theorem twentyFour_mul_deltaFivePow_modEq {k : ℕ} (hk : 1 ≤ k) :
    24 * deltaFivePow k ≡ 1 [MOD 5 ^ k] := by
  rw [twentyFour_mul_deltaFivePow, Nat.ModEq]
  have hlt : 1 < 5 ^ k := Nat.one_lt_pow (Nat.ne_of_gt hk) (by decide)
  rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hlt]

theorem deltaFivePow_lt {k : ℕ} (hk : 1 ≤ k) :
    deltaFivePow k < 5 ^ k := by
  have h24 := twentyFour_mul_deltaFivePow k
  set p := 5 ^ k
  have hp5 : 5 ≤ p := le_trans (by decide : 5 ≤ 5 ^ 1) (Nat.pow_le_pow_right (by decide) hk)
  change 24 * deltaFivePow k = (if Even k then 23 else 19) * p + 1 at h24
  split_ifs at h24 <;> omega

/-! ### Hirschhorn--Hunt Matrix $M$, Vectors $\mathbf{x}_k$, and Sequences $y^{(2k-1)}, y^{(2k)}$ -/

/-- The Hirschhorn--Hunt infinite transition matrix $M = (m_{i,j})_{i,j \ge 1}$ (extended by `0`
at index `0`). -/
def hhMatrix : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, 1 => 5
  | 1, _ => 0
  | 2, 1 => 2 * 5
  | 2, 2 => 5 ^ 3
  | 2, _ => 0
  | 3, 1 => 9
  | 3, 2 => 3 * 5 ^ 3
  | 3, 3 => 5 ^ 5
  | 3, _ => 0
  | 4, 1 => 4
  | 4, 2 => 22 * 5 ^ 2
  | 4, 3 => 4 * 5 ^ 5
  | 4, 4 => 5 ^ 7
  | 4, _ => 0
  | 5, 1 => 1
  | 5, 2 => 4 * 5 ^ 3
  | 5, 3 => 8 * 5 ^ 5
  | 5, 4 => 5 ^ 8
  | 5, 5 => 5 ^ 9
  | 5, _ => 0
  | i + 6, j + 2 =>
      25 * hhMatrix (i + 5) (j + 1) + 25 * hhMatrix (i + 4) (j + 1) +
        15 * hhMatrix (i + 3) (j + 1) + 5 * hhMatrix (i + 2) (j + 1) +
        hhMatrix (i + 1) (j + 1)
  | _ + 6, _ => 0

@[simp] theorem hhMatrix_zero_left (j : ℕ) : hhMatrix 0 j = 0 := rfl

@[simp] theorem hhMatrix_zero_right (i : ℕ) : hhMatrix i 0 = 0 := by
  rcases i with _ | _ | _ | _ | _ | _ | i <;> rfl

@[simp] theorem hhMatrix_one_one : hhMatrix 1 1 = 5 := rfl

theorem hhMatrix_rec {i j : ℕ} (hi : 6 ≤ i) (hj : 2 ≤ j) :
    hhMatrix i j =
      25 * hhMatrix (i - 1) (j - 1) + 25 * hhMatrix (i - 2) (j - 1) +
        15 * hhMatrix (i - 3) (j - 1) + 5 * hhMatrix (i - 4) (j - 1) +
        hhMatrix (i - 5) (j - 1) := by
  obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [add_comm 6 i', add_comm 2 j']
  rfl

/-- Upper triangular vanishing: $m_{i,j} = 0$ whenever $i < j$. -/
theorem hhMatrix_eq_zero_of_lt {i j : ℕ} (h : i < j) : hhMatrix i j = 0 := by
  induction i using Nat.strong_induction_on generalizing j with
  | ind i ih =>
    rcases i with _ | _ | _ | _ | _ | _ | i'
    · rfl
    · rcases j with _ | _ | j <;> [omega; omega; rfl]
    · rcases j with _ | _ | _ | j <;> [omega; omega; omega; rfl]
    · rcases j with _ | _ | _ | _ | j <;> [omega; omega; omega; omega; rfl]
    · rcases j with _ | _ | _ | _ | _ | j <;> [omega; omega; omega; omega; omega; rfl]
    · rcases j with _ | _ | _ | _ | _ | _ | j <;> [omega; omega; omega; omega; omega; omega; rfl]
    · rcases j with _ | _ | j'
      · rfl
      · rfl
      · rw [hhMatrix_rec (by omega) (by omega),
          ih (i' + 6 - 1) (by omega) (by omega), ih (i' + 6 - 2) (by omega) (by omega),
          ih (i' + 6 - 3) (by omega) (by omega), ih (i' + 6 - 4) (by omega) (by omega),
          ih (i' + 6 - 5) (by omega) (by omega)]

/-- Lower band vanishing: $m_{i,j} = 0$ whenever $5 j < i$. -/
theorem hhMatrix_eq_zero_of_five_mul_lt {i j : ℕ} (h : 5 * j < i) : hhMatrix i j = 0 := by
  induction i using Nat.strong_induction_on generalizing j with
  | ind i ih =>
    rcases i with _ | _ | _ | _ | _ | _ | i'
    · omega
    · rcases j with _ | j <;> [rfl; omega]
    · rcases j with _ | j <;> [rfl; omega]
    · rcases j with _ | j <;> [rfl; omega]
    · rcases j with _ | j <;> [rfl; omega]
    · rcases j with _ | j <;> [rfl; omega]
    · rcases j with _ | _ | j'
      · rfl
      · rfl
      · rw [hhMatrix_rec (by omega) (by omega),
          ih (i' + 6 - 1) (by omega) (by omega), ih (i' + 6 - 2) (by omega) (by omega),
          ih (i' + 6 - 3) (by omega) (by omega), ih (i' + 6 - 4) (by omega) (by omega),
          ih (i' + 6 - 5) (by omega) (by omega)]

/-- The Hirschhorn--Hunt coefficient vectors $\mathbf{x}_k = (x_{k,1}, x_{k,2}, \dots)$ for
$k \ge 1$ (extended by `0` at index `0`). -/
def hhCoeff : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, 1 => 5
  | 1, _ => 0
  | _ + 2, 0 => 0
  | k + 2, i + 1 =>
      if Odd (k + 1) then
        ∑ j ∈ Finset.Icc 1 (5 ^ (k + 1)), hhCoeff (k + 1) j * hhMatrix (6 * j) (j + (i + 1))
      else
        ∑ j ∈ Finset.Icc 1 (5 ^ (k + 1)), hhCoeff (k + 1) j * hhMatrix (6 * j + 1) (j + (i + 1))

@[simp] theorem hhCoeff_zero_left (i : ℕ) : hhCoeff 0 i = 0 := rfl

@[simp] theorem hhCoeff_zero_right (k : ℕ) : hhCoeff k 0 = 0 := by
  rcases k with _ | _ | _ <;> rfl

@[simp] theorem hhCoeff_one_one : hhCoeff 1 1 = 5 := rfl

theorem hhCoeff_one_of_ne_one {i : ℕ} (hi : i ≠ 1) : hhCoeff 1 i = 0 := by
  rcases i with _ | _ | i
  · rfl
  · exact absurd rfl hi
  · rfl

/-- Finite support of $\mathbf{x}_k$: $x_{k, i} = 0$ for all $i \ge 5^k$ ($k \ge 1$). -/
theorem hhCoeff_eq_zero_of_ge {k : ℕ} (hk : 1 ≤ k) :
    ∀ (i : ℕ), 5 ^ k ≤ i → hhCoeff k i = 0 := by
  induction k, hk using Nat.le_induction with
  | base =>
      intro i hi
      exact hhCoeff_one_of_ne_one (by omega)
  | succ k hk ih =>
      intro i hi
      rcases i with _ | i
      · exact hhCoeff_zero_right _
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
        rw [add_comm 1 k'] at hi ih ⊢
        simp only [hhCoeff]
        have hpow : 5 ^ (k' + 2) = 5 * 5 ^ (k' + 1) := by rw [pow_succ']
        rw [hpow] at hi
        split_ifs
        · refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          by_cases hjb : 5 ^ (k' + 1) ≤ j
          · rw [ih j hjb, zero_mul]
          · have hlt : j < 5 ^ (k' + 1) := by omega
            have h5j : 5 * (j + 1) ≤ 5 * 5 ^ (k' + 1) := Nat.mul_le_mul_left 5 (by omega)
            rw [hhMatrix_eq_zero_of_lt (by omega : 6 * j < j + (i + 1)), mul_zero]
        · refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          by_cases hjb : 5 ^ (k' + 1) ≤ j
          · rw [ih j hjb, zero_mul]
          · have hlt : j < 5 ^ (k' + 1) := by omega
            have h5j : 5 * (j + 1) ≤ 5 * 5 ^ (k' + 1) := Nat.mul_le_mul_left 5 (by omega)
            rw [hhMatrix_eq_zero_of_lt (by omega : 6 * j + 1 < j + (i + 1)), mul_zero]

theorem hhCoeff_eq_zero_of_gt {k i : ℕ} (hk : 1 ≤ k) (hi : 5 ^ k < i) :
    hhCoeff k i = 0 :=
  hhCoeff_eq_zero_of_ge hk i (le_of_lt hi)

theorem hhCoeff_succ_odd {k i : ℕ} (hk : Odd k) (hi : 1 ≤ i) :
    hhCoeff (k + 1) i =
      ∑ j ∈ Finset.Icc 1 (5 ^ k), hhCoeff k j * hhMatrix (6 * j) (j + i) := by
  obtain ⟨m, rfl⟩ := hk
  obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [add_comm 1 i', show 2 * m + 1 + 1 = (2 * m) + 2 by omega, hhCoeff,
    ite_eq_left ⟨m, rfl⟩]

theorem hhCoeff_succ_even {k i : ℕ} (hk : 1 ≤ k) (hev : Even k) (hi : 1 ≤ i) :
    hhCoeff (k + 1) i =
      ∑ j ∈ Finset.Icc 1 (5 ^ k), hhCoeff k j * hhMatrix (6 * j + 1) (j + i) := by
  obtain ⟨m, rfl⟩ := hev
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le hi
  have hodd : ¬ Odd (2 * m' + 2) := Nat.not_odd_iff_even.mpr ⟨m' + 1, by omega⟩
  have heq : m' + 1 + (m' + 1) + 1 = (2 * m' + 1) + 2 := by omega
  rw [add_comm 1 i', heq, hhCoeff, ite_eq_right hodd]
  congr 2
  · congr 1; omega
  · funext j; congr 2; omega

theorem hhCoeff_succ_odd_sum_of_le {k i B : ℕ} (hk : Odd k) (hi : 1 ≤ i) (hB : 5 ^ k ≤ B) :
    hhCoeff (k + 1) i =
      ∑ j ∈ Finset.Icc 1 B, hhCoeff k j * hhMatrix (6 * j) (j + i) := by
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
  rw [hhCoeff_succ_odd hk hi]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hB) fun j hj hnot ↦ ?_
  rw [Finset.mem_Icc] at hj hnot; push Not at hnot
  have hgt := hnot hj.1
  rw [hhCoeff_eq_zero_of_gt hk1 (by omega), zero_mul]

theorem hhCoeff_succ_even_sum_of_le {k i B : ℕ} (hk : 1 ≤ k) (hev : Even k) (hi : 1 ≤ i)
    (hB : 5 ^ k ≤ B) :
    hhCoeff (k + 1) i =
      ∑ j ∈ Finset.Icc 1 B, hhCoeff k j * hhMatrix (6 * j + 1) (j + i) := by
  rw [hhCoeff_succ_even hk hev hi]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hB) fun j hj hnot ↦ ?_
  rw [Finset.mem_Icc] at hj hnot; push Not at hnot
  have hgt := hnot hj.1
  rw [hhCoeff_eq_zero_of_gt hk (by omega), zero_mul]

/-- Auxiliary coefficient sequence $y^{(2k-1)}_{\beta, j}$ for odd powers $5^{2k-1}$. -/
def seqYOdd (k : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, j => hhCoeff (2 * k - 1) j
  | _ + 2, 0 => 0
  | β + 2, j + 1 =>
      ∑ i ∈ Finset.Icc 1 (5 ^ (2 * k + β + 1)),
        seqYOdd k (β + 1) i * hhMatrix (6 * i + 1) (j + 1 + i)

@[simp] theorem seqYOdd_one (k j : ℕ) : seqYOdd k 1 j = hhCoeff (2 * k - 1) j := rfl

@[simp] theorem seqYOdd_zero_right (k β : ℕ) : seqYOdd k β 0 = 0 := by
  rcases β with _ | _ | _
  · rfl
  · exact hhCoeff_zero_right _
  · rfl

/-- Finite support of $y^{(2k-1)}_{\beta, j}$: vanishes for $j \ge 5^{2k + \beta}$ when
$k, \beta \ge 1$. -/
theorem seqYOdd_eq_zero_of_ge {k : ℕ} (hk : 1 ≤ k) :
    ∀ (β j : ℕ), 1 ≤ β → 5 ^ (2 * k + β) ≤ j → seqYOdd k β j = 0
  | 0, _, hβ, _ => by omega
  | 1, j, _, hj => by
      rw [seqYOdd_one]
      refine hhCoeff_eq_zero_of_ge (by omega) j (le_trans ?_ hj)
      exact Nat.pow_le_pow_right (by decide) (by omega)
  | _ + 2, 0, _, _ => rfl
  | β + 2, j + 1, _, hj => by
      simp only [seqYOdd]
      have hpow : 5 ^ (2 * k + (β + 2)) = 5 * 5 ^ (2 * k + β + 1) := by
        rw [show 2 * k + (β + 2) = (2 * k + β + 1) + 1 by omega, pow_succ']
      rw [hpow] at hj
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      by_cases hib : 5 ^ (2 * k + β + 1) ≤ i
      · rw [seqYOdd_eq_zero_of_ge hk (β + 1) i (by omega) hib, zero_mul]
      · have hlt : i < 5 ^ (2 * k + β + 1) := by omega
        have h5i : 5 * (i + 1) ≤ 5 * 5 ^ (2 * k + β + 1) := Nat.mul_le_mul_left 5 (by omega)
        rw [hhMatrix_eq_zero_of_lt (by omega : 6 * i + 1 < j + 1 + i), mul_zero]

theorem seqYOdd_eq_zero_of_gt {k β j : ℕ} (hk : 1 ≤ k) (hβ : 1 ≤ β)
    (hj : 5 ^ (2 * k + β) < j) : seqYOdd k β j = 0 :=
  seqYOdd_eq_zero_of_ge hk β j hβ (le_of_lt hj)

theorem seqYOdd_succ {k β j : ℕ} (hβ : 1 ≤ β) (hj : 1 ≤ j) :
    seqYOdd k (β + 1) j =
      ∑ i ∈ Finset.Icc 1 (5 ^ (2 * k + β)),
        seqYOdd k β i * hhMatrix (6 * i + 1) (j + i) := by
  obtain ⟨β', rfl⟩ := Nat.exists_eq_add_of_le hβ
  obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [add_comm 1 β', add_comm 1 j', seqYOdd]
  congr 2

theorem seqYOdd_succ_sum_of_le {k β j B : ℕ} (hk : 1 ≤ k) (hβ : 1 ≤ β) (hj : 1 ≤ j)
    (hB : 5 ^ (2 * k + β) ≤ B) :
    seqYOdd k (β + 1) j =
      ∑ i ∈ Finset.Icc 1 B, seqYOdd k β i * hhMatrix (6 * i + 1) (j + i) := by
  rw [seqYOdd_succ hβ hj]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hB) fun i hi hnot ↦ ?_
  rw [Finset.mem_Icc] at hi hnot; push Not at hnot
  have hgt := hnot hi.1
  rw [seqYOdd_eq_zero_of_gt hk hβ (by omega), zero_mul]

/-- Auxiliary coefficient sequence $y^{(2k)}_{\beta, j}$ for even powers $5^{2k}$. -/
def seqYEven (k : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, j => hhCoeff (2 * k - 1) j
  | _ + 2, 0 => 0
  | β + 2, j + 1 =>
      if Even (β + 1) then
        ∑ i ∈ Finset.Icc 1 (5 ^ (2 * k + β + 1)),
          seqYEven k (β + 1) i * hhMatrix (6 * i + 2) (j + 1 + i)
      else
        ∑ i ∈ Finset.Icc 1 (5 ^ (2 * k + β + 1)),
          seqYEven k (β + 1) i * hhMatrix (6 * i) (j + 1 + i)

@[simp] theorem seqYEven_one (k j : ℕ) : seqYEven k 1 j = hhCoeff (2 * k - 1) j := rfl

@[simp] theorem seqYEven_zero_right (k β : ℕ) : seqYEven k β 0 = 0 := by
  rcases β with _ | _ | _
  · rfl
  · exact hhCoeff_zero_right _
  · rfl

/-- Finite support of $y^{(2k)}_{\beta, j}$: vanishes for $j \ge 5^{2k + \beta}$ when
$k, \beta \ge 1$. -/
theorem seqYEven_eq_zero_of_ge {k : ℕ} (hk : 1 ≤ k) :
    ∀ (β j : ℕ), 1 ≤ β → 5 ^ (2 * k + β) ≤ j → seqYEven k β j = 0
  | 0, _, hβ, _ => by omega
  | 1, j, _, hj => by
      rw [seqYEven_one]
      refine hhCoeff_eq_zero_of_ge (by omega) j (le_trans ?_ hj)
      exact Nat.pow_le_pow_right (by decide) (by omega)
  | _ + 2, 0, _, _ => rfl
  | β + 2, j + 1, _, hj => by
      simp only [seqYEven]
      have hpow : 5 ^ (2 * k + (β + 2)) = 5 * 5 ^ (2 * k + β + 1) := by
        rw [show 2 * k + (β + 2) = (2 * k + β + 1) + 1 by omega, pow_succ']
      rw [hpow] at hj
      split_ifs
      · refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Finset.mem_Icc] at hi
        by_cases hib : 5 ^ (2 * k + β + 1) ≤ i
        · rw [seqYEven_eq_zero_of_ge hk (β + 1) i (by omega) hib, zero_mul]
        · have hlt : i < 5 ^ (2 * k + β + 1) := by omega
          have h5i : 5 * (i + 1) ≤ 5 * 5 ^ (2 * k + β + 1) := Nat.mul_le_mul_left 5 (by omega)
          rw [hhMatrix_eq_zero_of_lt (by omega : 6 * i + 2 < j + 1 + i), mul_zero]
      · refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Finset.mem_Icc] at hi
        by_cases hib : 5 ^ (2 * k + β + 1) ≤ i
        · rw [seqYEven_eq_zero_of_ge hk (β + 1) i (by omega) hib, zero_mul]
        · have hlt : i < 5 ^ (2 * k + β + 1) := by omega
          have h5i : 5 * (i + 1) ≤ 5 * 5 ^ (2 * k + β + 1) := Nat.mul_le_mul_left 5 (by omega)
          rw [hhMatrix_eq_zero_of_lt (by omega : 6 * i < j + 1 + i), mul_zero]

theorem seqYEven_eq_zero_of_gt {k β j : ℕ} (hk : 1 ≤ k) (hβ : 1 ≤ β)
    (hj : 5 ^ (2 * k + β) < j) : seqYEven k β j = 0 :=
  seqYEven_eq_zero_of_ge hk β j hβ (le_of_lt hj)

theorem seqYEven_succ_even {k β j : ℕ} (hβ : 1 ≤ β) (hev : Even β) (hj : 1 ≤ j) :
    seqYEven k (β + 1) j =
      ∑ i ∈ Finset.Icc 1 (5 ^ (2 * k + β)),
        seqYEven k β i * hhMatrix (6 * i + 2) (j + i) := by
  obtain ⟨β', rfl⟩ := Nat.exists_eq_add_of_le hβ
  obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [add_comm 1 β', add_comm 1 j', seqYEven, ite_eq_left (by simpa [add_comm] using hev)]
  congr 2

theorem seqYEven_succ_odd {k β j : ℕ} (hodd : Odd β) (hj : 1 ≤ j) :
    seqYEven k (β + 1) j =
      ∑ i ∈ Finset.Icc 1 (5 ^ (2 * k + β)),
        seqYEven k β i * hhMatrix (6 * i) (j + i) := by
  obtain ⟨m, rfl⟩ := hodd
  obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hj
  have hnot : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
  rw [add_comm 1 j', show 2 * m + 1 + 1 = (2 * m) + 2 by omega, seqYEven, ite_eq_right hnot]
  congr 2

theorem seqYEven_succ_even_sum_of_le {k β j B : ℕ} (hk : 1 ≤ k) (hβ : 1 ≤ β) (hev : Even β)
    (hj : 1 ≤ j) (hB : 5 ^ (2 * k + β) ≤ B) :
    seqYEven k (β + 1) j =
      ∑ i ∈ Finset.Icc 1 B, seqYEven k β i * hhMatrix (6 * i + 2) (j + i) := by
  rw [seqYEven_succ_even hβ hev hj]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hB) fun i hi hnot ↦ ?_
  rw [Finset.mem_Icc] at hi hnot; push Not at hnot
  have hgt := hnot hi.1
  rw [seqYEven_eq_zero_of_gt hk hβ (by omega), zero_mul]

theorem seqYEven_succ_odd_sum_of_le {k β j B : ℕ} (hk : 1 ≤ k) (hodd : Odd β) (hj : 1 ≤ j)
    (hB : 5 ^ (2 * k + β) ≤ B) :
    seqYEven k (β + 1) j =
      ∑ i ∈ Finset.Icc 1 B, seqYEven k β i * hhMatrix (6 * i) (j + i) := by
  have hβ : 1 ≤ β := Nat.pos_of_ne_zero (by rintro rfl; simp at hodd)
  rw [seqYEven_succ_odd hodd hj]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hB) fun i hi hnot ↦ ?_
  rw [Finset.mem_Icc] at hi hnot; push Not at hnot
  have hgt := hnot hi.1
  rw [seqYEven_eq_zero_of_gt hk hβ (by omega), zero_mul]

/-! ### 5-Adic Valuation $\pi(n)$ and $p_{-2}(n)$ -/

/-- The highest power $\pi(n) \in \mathbb{N}\infty$ of $5$ dividing $n$, with $\pi(0) = \infty$. -/
noncomputable def fiveVal (n : ℕ) : ℕ∞ :=
  emultiplicity (5 : ℕ) n

theorem fiveVal_def (n : ℕ) : fiveVal n = emultiplicity (5 : ℕ) n := rfl

@[simp] theorem fiveVal_zero : fiveVal 0 = ⊤ := emultiplicity_zero_right (5 : ℕ)

/-- Exact divisibility characterization: $5^m \mid n \iff m \le \pi(n)$. -/
theorem five_pow_dvd_iff_le_fiveVal (m n : ℕ) :
    5 ^ m ∣ n ↔ (m : ℕ∞) ≤ fiveVal n :=
  pow_dvd_iff_le_emultiplicity

/-- Multiplicativity of $\pi$: $\pi(a b) = \pi(a) + \pi(b)$ for all $a, b \in \mathbb{N}$. -/
theorem fiveVal_mul (a b : ℕ) : fiveVal (a * b) = fiveVal a + fiveVal b :=
  emultiplicity_mul (by decide : Prime (5 : ℕ))

/-- Ultrametric inequality for $\pi$: $\min(\pi(a), \pi(b)) \le \pi(a + b)$. -/
theorem min_fiveVal_le_add (a b : ℕ) :
    min (fiveVal a) (fiveVal b) ≤ fiveVal (a + b) :=
  min_le_emultiplicity_add

/-- The 2-component partition function $p_{-2}(n)$ defined by
$\sum_{n = 0}^\infty p_{-2}(n) q^n = f_1^{-2}$. -/
noncomputable def pNegTwo (n : ℕ) : ℕ :=
  Combinatorics.weightedPartitionCount (fun _ ↦ 2) n

theorem pNegTwo_def (n : ℕ) :
    pNegTwo n = Combinatorics.weightedPartitionCount (fun _ ↦ 2) n := rfl

theorem coeff_partitionSeries_sq (R : Type*) [CommRing R] (n : ℕ) :
    coeff n (Nat.Partition.partitionSeries R ^ 2) = (pNegTwo n : R) := by
  rw [sq, ← weightedPartitionSeries_const_one R, ← weightedPartitionSeries_add,
    coeff_weightedPartitionSeries]
  rfl

theorem partitionSeries_sq_mul_pentagonalSeries_sq (R : Type*) [CommRing R] :
    Nat.Partition.partitionSeries R ^ 2 * pentagonalSeries R ^ 2 = 1 := by
  calc Nat.Partition.partitionSeries R ^ 2 * pentagonalSeries R ^ 2
      = (Nat.Partition.partitionSeries R * pentagonalSeries R) ^ 2 := by ring
    _ = 1 := by rw [Nat.Partition.partitionSeries_mul_pentagonalSeries, one_pow]

/-- Frobenius congruence $f_1^5 \equiv f_5 \pmod{5}$ in $\mathbb{Z}\llbracket X \rrbracket$. -/
theorem five_dvd_pentagonalSeries_pow_five_sub :
    (5 : ℤ⟦X⟧) ∣ pentagonalSeries ℤ ^ 5 - expand 5 (NeZero.ne 5) (pentagonalSeries ℤ) := by
  have hz := pentagonalSeries_pow_prime_zmod (by decide : Nat.Prime 5)
  refine ⟨mk fun n ↦ (coeff n (pentagonalSeries ℤ ^ 5 -
      expand 5 (NeZero.ne 5) (pentagonalSeries ℤ))) / 5, ?_⟩
  ext n
  have hc := congrArg (coeff n) hz
  rw [← map_pentagonalSeries (Int.castRingHom (ZMod 5)), ← map_pow, ← map_expand,
    coeff_map, coeff_map] at hc
  have hdvd : ((5 : ℕ) : ℤ) ∣ coeff n (pentagonalSeries ℤ ^ 5 -
      expand 5 (NeZero.ne 5) (pentagonalSeries ℤ)) := by
    rw [map_sub, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    exact hc
  change coeff n (pentagonalSeries ℤ ^ 5 - expand 5 (NeZero.ne 5) (pentagonalSeries ℤ)) =
    coeff n (C (5 : ℤ) * mk fun n ↦ (coeff n (pentagonalSeries ℤ ^ 5 -
      expand 5 (NeZero.ne 5) (pentagonalSeries ℤ))) / 5)
  rw [coeff_C_mul, coeff_mk]
  exact (Int.mul_ediv_cancel' hdvd).symm

end Papers.arxiv_2503_10113
