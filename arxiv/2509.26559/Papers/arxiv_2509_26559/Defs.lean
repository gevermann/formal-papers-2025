module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Sriram, A. David Christopher,
   "Congruences Relating Regular Partition Functions, a Genearalised Tau Function and Partition
   Function Weighted Composition Sums", arXiv:2509.26559, https://arxiv.org/abs/2509.26559.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.Combinatorics.Overpartition.GeneratingSeries
public import PaperLib.Combinatorics.Overpartition.Regular
public import PaperLib.Data.Finset.CountingToolbox.FilterIntervals
public import PaperLib.NumberTheory.ModularForms.LevelOneCongruence
public import PaperLib.NumberTheory.ModularForms.RamanujanTau
public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
public import PaperLib.NumberTheory.QSeries.TwoDissection
public import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Expand
public import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Series

/-!
# Foundational Generating Series, Generalized Tau Function, and Partition Counts

This module establishes the paper-specific arithmetic functions, formal power series, finite
summation domains, logarithmic-derivative identities, and characteristic-$p$ power series tools
for S. Sriram and A. David Christopher, *Congruences Relating Regular Partition Functions, a
Genearalised Tau Function and Partition Function Weighted Composition Sums* (`arXiv:2509.26559`),
built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers and proved under standard
Lean axioms:

1. **Euler's pentagonal coefficients $\omega(n)$**: `eulerOmega` as the $n$-th coefficient of
   `PowerSeries.pentagonalSeries ℤ`, together with low-order values, support on `Set.range
   pentagonal`, and non-negative index characterizations $l(3l \mp 1)/2$.
2. **Generalized tau function $\tau_k(n)$ and Ramanujan's $\tau(n)$ bridge**: the unit
   `eulerProductUnit` in $\mathbb{Z}\llbracket X \rrbracket^\times$ pairing
   `PowerSeries.pentagonalSeries ℤ` with `Nat.Partition.partitionSeries ℤ`, its integer powers
   `tauGenUnitSeries k` and shifted series `tauGenSeries k = X * tauGenUnitSeries k`, the
   coefficient function `tauGen k n`, the formal logarithmic derivative
   `X * d/dX (tauGenUnitSeries k) = -(k • divisorSumSeries 1) * tauGenUnitSeries k` for all
   $k \in \mathbb{Z}$, and the exact identification `tauGen 24 n = ModularForm.ramanujanTau n`.
3. **Frequency-restricted partitions, finite summation domains, and Frobenius identities**:
   Glaisher's bridge `regularPartitionCount_eq_card_countRestricted` for
   `Nat.Partition.regularPartitionCount`, frequency-restricted counts `freqRestrictedCount A n`,
   finite index sets (`pentagonalLeFinset`, `triangularLeFinset`), integer remainders
   `intModRemainder`, weak-composition expansion `coeff_pow_eq_sum_weakCompositions` over
   `Finset.CountingToolbox.weakCompositions`, divisibility characterization `padicValNat_eq_iff`
   for `padicValNat`, and the prime-power Frobenius `expand` identity
   `pentagonalSeries_pow_prime_pow_zmod` in $(\mathbb{Z}/p\mathbb{Z})\llbracket X \rrbracket$.

## Main declarations

- `Papers.«arxiv-2509.26559».eulerOmega`,
  `Papers.«arxiv-2509.26559».eulerOmega_pentagonal`,
  `Papers.«arxiv-2509.26559».eulerOmega_eq_zero`,
  `Papers.«arxiv-2509.26559».eulerOmega_pentagonal_sub`,
  `Papers.«arxiv-2509.26559».eulerOmega_pentagonal_add`,
  `Papers.«arxiv-2509.26559».mem_range_pentagonal_iff`: Euler's pentagonal sequence $\omega(n)$.
- `Papers.«arxiv-2509.26559».eulerProductUnit`,
  `Papers.«arxiv-2509.26559».tauGenUnitSeries`,
  `Papers.«arxiv-2509.26559».tauGenSeries`,
  `Papers.«arxiv-2509.26559».tauGen`,
  `Papers.«arxiv-2509.26559».X_mul_derivative_tauGenUnitSeries`,
  `Papers.«arxiv-2509.26559».tauGen_twentyFour`: generalized tau function $\tau_k(n)$, its
  logarithmic derivative, and agreement at $k = 24$ with `ModularForm.ramanujanTau`.
- `Papers.«arxiv-2509.26559».regularPartitionCount_eq_card_countRestricted`,
  `Papers.«arxiv-2509.26559».freqRestrictedCount`,
  `Papers.«arxiv-2509.26559».freqRestrictedCount_eq_card_filter`,
  `Papers.«arxiv-2509.26559».freqRestrictedCount_Icc_eq_card_countRestricted`: frequency-restricted
  partition counts and Glaisher bridge for `Nat.Partition.regularPartitionCount`.
- `Papers.«arxiv-2509.26559».pentagonalLeFinset`,
  `Papers.«arxiv-2509.26559».triangular`,
  `Papers.«arxiv-2509.26559».triangularLeFinset`,
  `Papers.«arxiv-2509.26559».coeff_pow_eq_sum_weakCompositions`,
  `Papers.«arxiv-2509.26559».intModRemainder`,
  `Papers.«arxiv-2509.26559».padicValNat_eq_iff`,
  `Papers.«arxiv-2509.26559».pentagonalSeries_pow_prime_pow_zmod`: canonical finite summation
  domains, $p$-adic valuation characterization, and characteristic-$p$ power series expansion
  identities.

## Source correspondence

Source file: `manuscript-new.tex`:

- Section 1 (`\label{PNT}`, lines 92–103): `eulerOmega`, `eulerOmega_def`, `eulerOmega_zero`,
  `eulerOmega_one`, `eulerOmega_two`, `eulerOmega_three`, `eulerOmega_pentagonal`,
  `eulerOmega_eq_zero`, `pentagonal_natCast_eq`, `pentagonal_neg_natCast_eq`,
  `eulerOmega_pentagonal_sub`, `eulerOmega_pentagonal_add`, `mem_range_pentagonal_iff`.
- Section 1, Definition 1.1 (`\label{main-definition}`, lines 105–127) and Section 2
  (`\label{recurrence}`, lines 156–162):
  `eulerProductUnit`, `tauGenUnitSeries`, `tauGenSeries`, `tauGen`,
  `X_mul_derivative_tauGenUnitSeries`, `tauGen_twentyFour`.
- Section 3, Definitions 3.2, 3.4, and 3.25 (lines 225–234, 266–268, 297–307, 777–798):
  `regularPartitionCount_eq_card_countRestricted`, `freqRestrictedCount`,
  `freqRestrictedCount_eq_card_filter`, `freqRestrictedCount_Icc_eq_card_countRestricted`,
  `pentagonalLeFinset`, `triangular`, `triangularLeFinset`, `padicValNat_eq_iff`,
  `pentagonalSeries_pow_prime_pow_zmod`.
- Section 4 (lines 984–986, 1035–1039, 1063): `coeff_pow_eq_sum_weakCompositions`,
  `intModRemainder`.
-/

public section

open scoped ArithmeticFunction.sigma Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2509_26559

/-! ### 1. Euler's Pentagonal Coefficients $\omega(n)$ -/

/-- Euler's pentagonal coefficient $\omega(n) \in \mathbb{Z}$, defined as the $n$-th coefficient of
$\prod_{m=1}^{\infty} (1 - X^m) \in \mathbb{Z}\llbracket X \rrbracket$. -/
noncomputable def eulerOmega (n : ℕ) : ℤ :=
  (PowerSeries.pentagonalSeries ℤ).coeff n

/-- Definitional unfolding of `eulerOmega`. -/
theorem eulerOmega_def (n : ℕ) :
    eulerOmega n = (PowerSeries.pentagonalSeries ℤ).coeff n := by
  rw [eulerOmega]

/-- Value of Euler's pentagonal sequence at $0$: $\omega(0) = 1$. -/
@[simp]
theorem eulerOmega_zero : eulerOmega 0 = 1 := by
  have h : pentagonal 0 = 0 := by simp [pentagonal_def]
  rw [eulerOmega_def, ← h, PowerSeries.coeff_pentagonalSeries_pentagonal]
  rfl

/-- Value of Euler's pentagonal sequence at $1$: $\omega(1) = -1$. -/
@[simp]
theorem eulerOmega_one : eulerOmega 1 = -1 := by
  have h : pentagonal 1 = 1 := by simp [pentagonal_def]
  rw [eulerOmega_def, ← h, PowerSeries.coeff_pentagonalSeries_pentagonal]
  rfl

/-- Value of Euler's pentagonal sequence at $2$: $\omega(2) = -1$. -/
@[simp]
theorem eulerOmega_two : eulerOmega 2 = -1 := by
  have h : pentagonal (-1) = 2 := by simp [pentagonal_def]
  rw [eulerOmega_def, ← h, PowerSeries.coeff_pentagonalSeries_pentagonal]
  rfl

/-- Value of Euler's pentagonal sequence at $3$: $\omega(3) = 0$. -/
@[simp]
theorem eulerOmega_three : eulerOmega 3 = 0 := by
  rw [eulerOmega_def]
  refine PowerSeries.coeff_pentagonalSeries_eq_zero ℤ ?_
  rintro ⟨k, hk⟩
  have ⟨h1, h2⟩ := neg_le_and_le_of_pentagonal_le (le_of_eq hk)
  have h2mul := two_mul_natCast_pentagonal k
  rw [hk] at h2mul
  norm_num at h2mul
  interval_cases k <;> norm_num at h2mul

/-- At any generalized pentagonal number `pentagonal k`, `eulerOmega` takes the value `(-1)^k`. -/
@[simp]
theorem eulerOmega_pentagonal (k : ℤ) :
    eulerOmega (pentagonal k) = Int.negOnePow k := by
  rw [eulerOmega_def, PowerSeries.coeff_pentagonalSeries_pentagonal, Int.cast_id]

/-- Outside the range of `pentagonal`, `eulerOmega` vanishes. -/
theorem eulerOmega_eq_zero {n : ℕ} (hn : n ∉ Set.range pentagonal) :
    eulerOmega n = 0 :=
  PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hn

/-- Evaluation of `pentagonal` at a non-negative integer `(l : ℤ)` in natural arithmetic. -/
theorem pentagonal_natCast_eq (l : ℕ) :
    pentagonal (l : ℤ) = l * (3 * l - 1) / 2 := by
  rcases l with _ | m
  · simp [pentagonal_def]
  · apply Nat.cast_injective (R := ℤ)
    have hsub : 3 * (m + 1) - 1 = 3 * m + 2 := by omega
    have heven : 2 ∣ (m + 1) * (3 * m + 2) := by
      rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
      · exact ⟨(2 * r + 1) * (3 * r + 1), by ring⟩
      · exact ⟨(r + 1) * (6 * r + 5), by ring⟩
    have hmul1 := two_mul_natCast_pentagonal ((m + 1 : ℕ) : ℤ)
    have hd : 2 * ((m + 1) * (3 * m + 2) / 2) = (m + 1) * (3 * m + 2) :=
      Nat.mul_div_cancel' heven
    have hcast : ((2 * ((m + 1) * (3 * m + 2) / 2) : ℕ) : ℤ) =
        (((m + 1) * (3 * m + 2) : ℕ) : ℤ) := congrArg Nat.cast hd
    rw [hsub]
    push_cast at hcast hmul1 ⊢
    linarith

/-- Evaluation of `pentagonal` at a non-positive integer `-(l : ℤ)` in natural arithmetic. -/
theorem pentagonal_neg_natCast_eq (l : ℕ) :
    pentagonal (-(l : ℤ)) = l * (3 * l + 1) / 2 := by
  apply Nat.cast_injective (R := ℤ)
  have heven : 2 ∣ l * (3 * l + 1) := by
    rcases Nat.even_or_odd' l with ⟨r, rfl | rfl⟩
    · exact ⟨r * (3 * (2 * r) + 1), by ring⟩
    · exact ⟨(2 * r + 1) * (3 * r + 2), by ring⟩
  have hmul1 := two_mul_natCast_pentagonal_neg (l : ℤ)
  have hmul2 : (2 : ℤ) * ((l * (3 * l + 1) / 2 : ℕ) : ℤ) = (l : ℤ) * (3 * (l : ℤ) + 1) := by
    exact_mod_cast Nat.mul_div_cancel' heven
  linarith

/-- Value of `eulerOmega` at the pentagonal number $l(3l - 1)/2$ ($l \in \mathbb{N}$). -/
theorem eulerOmega_pentagonal_sub (l : ℕ) :
    eulerOmega (l * (3 * l - 1) / 2) = (-1 : ℤ) ^ l := by
  rw [← pentagonal_natCast_eq, eulerOmega_pentagonal, Int.coe_negOnePow_natCast]

/-- Value of `eulerOmega` at the second pentagonal number $l(3l + 1)/2$ ($l \in \mathbb{N}$). -/
theorem eulerOmega_pentagonal_add (l : ℕ) :
    eulerOmega (l * (3 * l + 1) / 2) = (-1 : ℤ) ^ l := by
  rw [← pentagonal_neg_natCast_eq, eulerOmega_pentagonal, Int.negOnePow_neg,
    Int.coe_negOnePow_natCast]

/-- A natural number belongs to `Set.range pentagonal` if and only if it has the form
$l(3l - 1)/2$ or $l(3l + 1)/2$ for some $l \in \mathbb{N}$. -/
theorem mem_range_pentagonal_iff (n : ℕ) :
    n ∈ Set.range pentagonal ↔ ∃ l : ℕ, n = l * (3 * l - 1) / 2 ∨ n = l * (3 * l + 1) / 2 := by
  constructor
  · rintro ⟨k, rfl⟩
    rcases le_or_gt 0 k with hk | hk
    · lift k to ℕ using hk
      exact ⟨k, Or.inl (pentagonal_natCast_eq k)⟩
    · have hk' : 0 ≤ -k := by omega
      obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le hk'
      refine ⟨l, Or.inr ?_⟩
      have hkl : k = -(l : ℤ) := by omega
      rw [hkl, pentagonal_neg_natCast_eq]
  · rintro ⟨l, rfl | rfl⟩
    · exact ⟨(l : ℤ), pentagonal_natCast_eq l⟩
    · exact ⟨-(l : ℤ), pentagonal_neg_natCast_eq l⟩

/-! ### 2. Generalized Tau Function $\tau_k(n)$, Logarithmic Derivative, and $\tau(n)$ Bridge -/

/-- Euler's infinite product $\prod_{m=1}^{\infty} (1 - X^m)$ packaged as an explicit unit of
$\mathbb{Z}\llbracket X \rrbracket$, with inverse `Nat.Partition.partitionSeries ℤ`. -/
noncomputable def eulerProductUnit : (ℤ⟦X⟧)ˣ where
  val := PowerSeries.pentagonalSeries ℤ
  inv := Nat.Partition.partitionSeries ℤ
  val_inv := Nat.Partition.pentagonalSeries_mul_partitionSeries ℤ
  inv_val := Nat.Partition.partitionSeries_mul_pentagonalSeries ℤ

/-- Underlying formal power series of `eulerProductUnit`. -/
@[simp]
theorem val_eulerProductUnit :
    (eulerProductUnit : ℤ⟦X⟧) = PowerSeries.pentagonalSeries ℤ := by
  rfl

/-- Underlying formal power series of `eulerProductUnit⁻¹`. -/
@[simp]
theorem val_inv_eulerProductUnit :
    ((eulerProductUnit⁻¹ : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) = Nat.Partition.partitionSeries ℤ := by
  rfl

/-- The unit formal power series $T_k(X) = \prod_{m=1}^{\infty} (1 - X^m)^k \in
\mathbb{Z}\llbracket X \rrbracket$ for any integer exponent $k \in \mathbb{Z}$. -/
noncomputable def tauGenUnitSeries (k : ℤ) : ℤ⟦X⟧ :=
  ((eulerProductUnit ^ k : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)

/-- Definitional unfolding of `tauGenUnitSeries`. -/
theorem tauGenUnitSeries_def (k : ℤ) :
    tauGenUnitSeries k = ((eulerProductUnit ^ k : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) := by
  rw [tauGenUnitSeries]

/-- At $k = 0$, `tauGenUnitSeries 0 = 1`. -/
@[simp]
theorem tauGenUnitSeries_zero : tauGenUnitSeries 0 = 1 := by
  simp [tauGenUnitSeries_def]

/-- At $k = 1$, `tauGenUnitSeries 1` is `PowerSeries.pentagonalSeries ℤ`. -/
@[simp]
theorem tauGenUnitSeries_one : tauGenUnitSeries 1 = PowerSeries.pentagonalSeries ℤ := by
  simp [tauGenUnitSeries_def]

/-- Addition law $T_{k_1 + k_2}(X) = T_{k_1}(X) T_{k_2}(X)$ for all $k_1, k_2 \in \mathbb{Z}$. -/
theorem tauGenUnitSeries_add (k₁ k₂ : ℤ) :
    tauGenUnitSeries (k₁ + k₂) = tauGenUnitSeries k₁ * tauGenUnitSeries k₂ := by
  rw [tauGenUnitSeries_def, tauGenUnitSeries_def, tauGenUnitSeries_def, zpow_add, Units.val_mul]

/-- For $k \in \mathbb{N}$, `tauGenUnitSeries (k : ℤ)` equals `(pentagonalSeries ℤ) ^ k`. -/
theorem tauGenUnitSeries_natCast (k : ℕ) :
    tauGenUnitSeries (k : ℤ) = (PowerSeries.pentagonalSeries ℤ) ^ k := by
  rw [tauGenUnitSeries_def, zpow_natCast, Units.val_pow_eq_pow_val]
  rfl

/-- For $k \in \mathbb{N}$, `tauGenUnitSeries (-(k : ℤ))` equals `(partitionSeries ℤ) ^ k`. -/
theorem tauGenUnitSeries_neg_natCast (k : ℕ) :
    tauGenUnitSeries (-(k : ℤ)) = (Nat.Partition.partitionSeries ℤ) ^ k := by
  rw [tauGenUnitSeries_def, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
  rfl

/-- Step identity $T_{k - 1}(X) \cdot \prod_{m=1}^{\infty}(1 - X^m) = T_k(X)$. -/
theorem tauGenUnitSeries_sub_one_mul (k : ℤ) :
    tauGenUnitSeries (k - 1) * PowerSeries.pentagonalSeries ℤ = tauGenUnitSeries k := by
  rw [← tauGenUnitSeries_one, ← tauGenUnitSeries_add, sub_add_cancel]

/-- The constant coefficient of `tauGenUnitSeries k` is $1$ for every $k \in \mathbb{Z}$. -/
@[simp]
theorem constantCoeff_tauGenUnitSeries (k : ℤ) :
    (tauGenUnitSeries k).constantCoeff = 1 := by
  rcases le_or_gt 0 k with hk | hk
  · lift k to ℕ using hk
    rw [tauGenUnitSeries_natCast, map_pow, PowerSeries.constantCoeff_pentagonalSeries, one_pow]
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -k)
    have hkm : k = -(m : ℤ) := by omega
    rw [hkm, tauGenUnitSeries_neg_natCast, map_pow, Nat.Partition.constantCoeff_partitionSeries,
      one_pow]

/-- Generating formal power series $X \prod_{m=1}^{\infty} (1 - X^m)^k =
\sum_{n=1}^{\infty} \tau_k(n) X^n \in \mathbb{Z}\llbracket X \rrbracket$. -/
noncomputable def tauGenSeries (k : ℤ) : ℤ⟦X⟧ :=
  PowerSeries.X * tauGenUnitSeries k

/-- Definitional unfolding of `tauGenSeries`. -/
theorem tauGenSeries_def (k : ℤ) :
    tauGenSeries k = PowerSeries.X * tauGenUnitSeries k := by
  rw [tauGenSeries]

/-- The generalized tau function $\tau_k(n) \in \mathbb{Z}$, defined for every $k \in \mathbb{Z}$
and $n \in \mathbb{N}$ as the $n$-th coefficient of $X \prod_{m=1}^{\infty} (1 - X^m)^k$. -/
noncomputable def tauGen (k : ℤ) (n : ℕ) : ℤ :=
  (tauGenSeries k).coeff n

/-- Definitional unfolding of `tauGen`. -/
theorem tauGen_def (k : ℤ) (n : ℕ) :
    tauGen k n = (tauGenSeries k).coeff n := by
  rw [tauGen]

/-- Vanishing at $n = 0$: $\tau_k(0) = 0$ for every $k \in \mathbb{Z}$. -/
@[simp]
theorem tauGen_zero (k : ℤ) : tauGen k 0 = 0 := by
  simp [tauGen_def, tauGenSeries]

/-- Coefficient shift $\tau_k(n + 1) = [X^n]\, T_k(X)$ for every $k \in \mathbb{Z}$ and
$n \in \mathbb{N}$. -/
@[simp]
theorem tauGen_succ (k : ℤ) (n : ℕ) :
    tauGen k (n + 1) = (tauGenUnitSeries k).coeff n := by
  simp [tauGen_def, tauGenSeries]

/-- Normalization $\tau_k(1) = 1$ for every $k \in \mathbb{Z}$. -/
theorem tauGen_one (k : ℤ) : tauGen k 1 = 1 := by
  have h := tauGen_succ k 0
  rwa [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_tauGenUnitSeries] at h

/-- Specialization at $k = 1$: $\tau_1(n + 1) = \omega(n)$. -/
theorem tauGen_one_left_succ (n : ℕ) : tauGen 1 (n + 1) = eulerOmega n := by
  rw [tauGen_succ, tauGenUnitSeries_one, eulerOmega_def]

/-- Specialization at $k = 3$ via Jacobi's cube identity:
$\tau_3(n + 1) = [X^n]\, \mathrm{jacobiCubeSeries}(\mathbb{Z})$. -/
theorem tauGen_three_succ (n : ℕ) :
    tauGen 3 (n + 1) = (PowerSeries.jacobiCubeSeries ℤ).coeff n := by
  have h3 : (3 : ℤ) = ((3 : ℕ) : ℤ) := rfl
  rw [tauGen_succ, h3, tauGenUnitSeries_natCast,
    PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries]

/-- Specialization at negative integer index $-k$ ($k \in \mathbb{N}$):
$\tau_{-k}(n + 1) = [X^n]\, (\mathrm{partitionSeries}(\mathbb{Z}))^k$. -/
theorem tauGen_neg_natCast_succ (k n : ℕ) :
    tauGen (-(k : ℤ)) (n + 1) = ((Nat.Partition.partitionSeries ℤ) ^ k).coeff n := by
  rw [tauGen_succ, tauGenUnitSeries_neg_natCast]

/-- Formal logarithmic derivative of `tauGenUnitSeries k` for every integer $k \in \mathbb{Z}$:
$X \frac{d}{dX} T_k(X) = -k \bigl(\sum_{n=1}^{\infty} \sigma_1(n) X^n\bigr) T_k(X)$. -/
theorem X_mul_derivative_tauGenUnitSeries (k : ℤ) :
    PowerSeries.X * PowerSeries.derivative (tauGenUnitSeries k) =
      -(k • TauCeti.divisorSumSeries (R := ℤ) 1) * tauGenUnitSeries k := by
  have hnat : ∀ m : ℕ,
      PowerSeries.X * PowerSeries.derivative (tauGenUnitSeries (m : ℤ)) =
        -((m : ℤ) • TauCeti.divisorSumSeries (R := ℤ) 1) * tauGenUnitSeries (m : ℤ) := by
    intro m
    rw [tauGenUnitSeries_natCast, natCast_zsmul]
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]
      have hleib := (PowerSeries.derivative : Derivation ℤ ℤ⟦X⟧ ℤ⟦X⟧).leibniz
        ((PowerSeries.pentagonalSeries ℤ) ^ m) (PowerSeries.pentagonalSeries ℤ)
      simp only [smul_eq_mul] at hleib
      rw [hleib, mul_add]
      calc PowerSeries.X * ((PowerSeries.pentagonalSeries ℤ) ^ m *
              PowerSeries.derivative (PowerSeries.pentagonalSeries ℤ)) +
            PowerSeries.X * (PowerSeries.pentagonalSeries ℤ *
              PowerSeries.derivative ((PowerSeries.pentagonalSeries ℤ) ^ m))
        _ = (PowerSeries.pentagonalSeries ℤ) ^ m *
              (PowerSeries.X * PowerSeries.derivative (PowerSeries.pentagonalSeries ℤ)) +
            PowerSeries.pentagonalSeries ℤ *
              (PowerSeries.X * PowerSeries.derivative ((PowerSeries.pentagonalSeries ℤ) ^ m)) := by
            ring
        _ = (PowerSeries.pentagonalSeries ℤ) ^ m *
              (-TauCeti.divisorSumSeries (R := ℤ) 1 * PowerSeries.pentagonalSeries ℤ) +
            PowerSeries.pentagonalSeries ℤ *
              (-(m • TauCeti.divisorSumSeries (R := ℤ) 1) *
                (PowerSeries.pentagonalSeries ℤ) ^ m) := by
            rw [PowerSeries.X_mul_derivative_pentagonalSeries ℤ, ih]
        _ = -((m + 1) • TauCeti.divisorSumSeries (R := ℤ) 1) *
              ((PowerSeries.pentagonalSeries ℤ) ^ m * PowerSeries.pentagonalSeries ℤ) := by
            rw [add_nsmul, one_nsmul]
            ring
  rcases le_or_gt 0 k with hk | hk
  · lift k to ℕ using hk
    exact hnat k
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -k)
    have hkm : k = -(m : ℤ) := by omega
    rw [hkm]
    have hinv : tauGenUnitSeries (m : ℤ) * tauGenUnitSeries (-(m : ℤ)) = 1 := by
      rw [← tauGenUnitSeries_add, add_neg_cancel, tauGenUnitSeries_zero]
    have hder := congrArg (fun f : ℤ⟦X⟧ ↦ PowerSeries.X * PowerSeries.derivative f) hinv
    have hleib := (PowerSeries.derivative : Derivation ℤ ℤ⟦X⟧ ℤ⟦X⟧).leibniz
      (tauGenUnitSeries (m : ℤ)) (tauGenUnitSeries (-(m : ℤ)))
    simp only [smul_eq_mul] at hleib
    rw [hleib, PowerSeries.derivative_one, mul_zero, mul_add] at hder
    have hder' : tauGenUnitSeries (m : ℤ) *
          (PowerSeries.X * PowerSeries.derivative (tauGenUnitSeries (-(m : ℤ)))) +
        tauGenUnitSeries (-(m : ℤ)) *
          (PowerSeries.X * PowerSeries.derivative (tauGenUnitSeries (m : ℤ))) = 0 := by
      linear_combination hder
    rw [hnat m] at hder'
    have hmul := congrArg (tauGenUnitSeries (-(m : ℤ)) * ·) hder'
    rw [mul_zero, mul_add, ← mul_assoc,
      show tauGenUnitSeries (-(m : ℤ)) * tauGenUnitSeries (m : ℤ) = 1 by
        rw [mul_comm, hinv],
      one_mul] at hmul
    have hsimp : tauGenUnitSeries (-(m : ℤ)) *
        (tauGenUnitSeries (-(m : ℤ)) *
          (-((m : ℤ) • TauCeti.divisorSumSeries (R := ℤ) 1) * tauGenUnitSeries (m : ℤ))) =
        -((m : ℤ) • TauCeti.divisorSumSeries (R := ℤ) 1) * tauGenUnitSeries (-(m : ℤ)) := by
      calc tauGenUnitSeries (-(m : ℤ)) *
            (tauGenUnitSeries (-(m : ℤ)) *
              (-((m : ℤ) • TauCeti.divisorSumSeries (R := ℤ) 1) * tauGenUnitSeries (m : ℤ)))
        _ = (-((m : ℤ) • TauCeti.divisorSumSeries (R := ℤ) 1) * tauGenUnitSeries (-(m : ℤ))) *
              (tauGenUnitSeries (m : ℤ) * tauGenUnitSeries (-(m : ℤ))) := by ring
        _ = -((m : ℤ) • TauCeti.divisorSumSeries (R := ℤ) 1) * tauGenUnitSeries (-(m : ℤ)) := by
            rw [hinv, mul_one]
    rw [hsimp] at hmul
    rw [neg_smul, neg_neg]
    linear_combination hmul

/-- At $k = 24$, the generalized tau function $\tau_{24}(n)$ agrees with Ramanujan's modular
discriminant coefficient `ModularForm.ramanujanTau n` for every $n \in \mathbb{N}$. -/
@[simp]
theorem tauGen_twentyFour (n : ℕ) : tauGen 24 n = ModularForm.ramanujanTau n := by
  have hseries : (tauGenUnitSeries 24).map (Int.castRingHom ℂ) =
      ModularForm.shiftedDiscriminantPowerSeries := by
    set F₁ : ℂ⟦X⟧ := (tauGenUnitSeries 24).map (Int.castRingHom ℂ)
    set F₂ : ℂ⟦X⟧ := ModularForm.shiftedDiscriminantPowerSeries
    set G : ℂ⟦X⟧ := -24 * TauCeti.divisorSumSeries (R := ℂ) 1
    have hderiv_map : ∀ f : ℤ⟦X⟧,
        PowerSeries.derivative (f.map (Int.castRingHom ℂ)) =
          (PowerSeries.derivative f).map (Int.castRingHom ℂ) := by
      intro f
      ext m
      simp [PowerSeries.coeff_derivative, PowerSeries.coeff_map]
    have hode₁ : PowerSeries.X * PowerSeries.derivative F₁ = G * F₁ := by
      have hm := congrArg (PowerSeries.map (Int.castRingHom ℂ))
        (X_mul_derivative_tauGenUnitSeries 24)
      rw [map_mul, map_mul, PowerSeries.map_X, ← hderiv_map] at hm
      have hG :
          (-((24 : ℤ) • TauCeti.divisorSumSeries (R := ℤ) 1)).map (Int.castRingHom ℂ) = G := by
        dsimp only [G]
        ext m
        rw [map_neg, map_zsmul, map_neg, zsmul_eq_mul, Int.cast_ofNat, neg_mul, map_neg,
          PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_map,
          TauCeti.coeff_divisorSumSeries, TauCeti.coeff_divisorSumSeries]
        simp
      rw [hG] at hm
      exact hm
    have hode₂ : PowerSeries.X * PowerSeries.derivative F₂ = G * F₂ :=
      ModularForm.X_mul_derivative_shiftedDiscriminantPowerSeries
    have h0 : F₁.coeff 0 = F₂.coeff 0 := by
      dsimp only [F₁, F₂]
      rw [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        constantCoeff_tauGenUnitSeries, map_one, ModularForm.coeff_shiftedDiscriminantPowerSeries,
        zero_add, ModularForm.ramanujanTau_one, Int.cast_one]
    have hall : ∀ m : ℕ, F₁.coeff m = F₂.coeff m := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        rcases m with _ | d
        · exact h0
        · have hc₁ := congrArg (PowerSeries.coeff (d + 1)) hode₁
          have hc₂ := congrArg (PowerSeries.coeff (d + 1)) hode₂
          rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative] at hc₁ hc₂
          have hG0 : G.coeff 0 = 0 := by
            simp [G]
          have hrhs : (G * F₁).coeff (d + 1) = (G * F₂).coeff (d + 1) := by
            rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
              Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
              Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [Finset.mem_range] at hi
            rcases eq_or_ne i 0 with rfl | hi0
            · rw [hG0, zero_mul, zero_mul]
            · rw [ih (d + 1 - i) (by omega)]
          have hmul_eq : F₁.coeff (d + 1) * ((d : ℂ) + 1) = F₂.coeff (d + 1) * ((d : ℂ) + 1) :=
            hc₁.trans (hrhs.trans hc₂.symm)
          have hd_ne : ((d : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
          exact mul_right_cancel₀ hd_ne hmul_eq
    ext m
    exact hall m
  rcases n with _ | m
  · simp
  · apply Int.cast_injective (α := ℂ)
    have hm := congrArg (PowerSeries.coeff m) hseries
    simpa [PowerSeries.coeff_map] using hm

/-! ### 3. Partition Functions, Finite Index Sets, and Characteristic-$p$ Power Series Tools -/

/-- Glaisher's theorem for $t$-regular partitions: for $0 < t$,
`Nat.Partition.regularPartitionCount t n` equals the number of partitions of $n$ in which every
part appears strictly fewer than $t$ times. -/
theorem regularPartitionCount_eq_card_countRestricted {t : ℕ} (ht : 0 < t) (n : ℕ) :
    Nat.Partition.regularPartitionCount t n = (Nat.Partition.countRestricted n t).card := by
  rw [Nat.Partition.regularPartitionCount_def, Nat.Partition.regularPartitions_def]
  exact Nat.Partition.card_restricted_eq_card_countRestricted n ht

/-- Number $F_A(n)$ of partitions of $n$ all of whose part multiplicities (frequencies) belong to
`A : Set ℕ`. -/
noncomputable def freqRestrictedCount (A : Set ℕ) (n : ℕ) : ℕ :=
  {p : Nat.Partition n | ∀ a ∈ p.parts, p.parts.count a ∈ A}.ncard

/-- Definitional unfolding of `freqRestrictedCount`. -/
theorem freqRestrictedCount_def (A : Set ℕ) (n : ℕ) :
    freqRestrictedCount A n =
      {p : Nat.Partition n | ∀ a ∈ p.parts, p.parts.count a ∈ A}.ncard := by
  rw [freqRestrictedCount]

/-- At $n = 0$, the unique empty partition vacuously satisfies every frequency condition:
$F_A(0) = 1$. -/
@[simp]
theorem freqRestrictedCount_zero (A : Set ℕ) : freqRestrictedCount A 0 = 1 := by
  rw [freqRestrictedCount_def]
  have huniv : {p : Nat.Partition 0 | ∀ a ∈ p.parts, p.parts.count a ∈ A} = Set.univ := by
    ext p
    simp
  rw [huniv, Set.ncard_univ, Nat.card_unique]

/-- Finset filter expression for `freqRestrictedCount A n` when membership in `A` is decidable. -/
theorem freqRestrictedCount_eq_card_filter (A : Set ℕ) [DecidablePred (· ∈ A)] (n : ℕ) :
    freqRestrictedCount A n =
      (Finset.univ.filter fun p : Nat.Partition n ↦ ∀ a ∈ p.parts, p.parts.count a ∈ A).card := by
  rw [freqRestrictedCount_def, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp

/-- Partitions of $n$ with frequencies in `Set.Icc 1 t` are equinumerous with
`Nat.Partition.countRestricted n (t + 1)`. -/
theorem freqRestrictedCount_Icc_eq_card_countRestricted (t n : ℕ) :
    freqRestrictedCount (Set.Icc 1 t) n = (Nat.Partition.countRestricted n (t + 1)).card := by
  classical
  rw [freqRestrictedCount_eq_card_filter, Nat.Partition.countRestricted]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc]
  refine forall₂_congr fun a ha ↦ ?_
  have hpos : 1 ≤ p.parts.count a := Multiset.one_le_count_iff_mem.mpr ha
  omega

/-- Finite set of integers $r \in \mathbb{Z}$ whose generalized pentagonal number satisfies
`pentagonal r ≤ n`. -/
def pentagonalLeFinset (n : ℕ) : Finset ℤ :=
  (Finset.Icc (-(n : ℤ)) n).filter fun r ↦ pentagonal r ≤ n

/-- Definitional unfolding of `pentagonalLeFinset`. -/
theorem pentagonalLeFinset_def (n : ℕ) :
    pentagonalLeFinset n = (Finset.Icc (-(n : ℤ)) n).filter fun r ↦ pentagonal r ≤ n := by
  rw [pentagonalLeFinset]

/-- An integer $r$ belongs to `pentagonalLeFinset n` if and only if `pentagonal r ≤ n`. -/
@[simp, grind =]
theorem mem_pentagonalLeFinset {n : ℕ} {r : ℤ} :
    r ∈ pentagonalLeFinset n ↔ pentagonal r ≤ n := by
  simp only [pentagonalLeFinset, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨And.right, fun h ↦ ⟨neg_le_and_le_of_pentagonal_le h, h⟩⟩

/-- The $m$-th triangular number $m(m + 1)/2$. -/
def triangular (m : ℕ) : ℕ :=
  m * (m + 1) / 2

/-- Definitional unfolding of `triangular`. -/
theorem triangular_def (m : ℕ) : triangular m = m * (m + 1) / 2 := by
  rw [triangular]

private lemma two_mul_triangular (m : ℕ) : 2 * triangular m = m * (m + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))

/-- The triangular number map `m ↦ m * (m + 1) / 2` is injective on `ℕ`. -/
theorem triangular_injective : Function.Injective triangular :=
  (strictMono_nat_of_lt_succ fun m ↦ by
    have h1 := two_mul_triangular m
    have h2 := two_mul_triangular (m + 1)
    nlinarith).injective

/-- Finite set of natural numbers $m \in \mathbb{N}$ satisfying `triangular m ≤ n`. -/
def triangularLeFinset (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun m ↦ triangular m ≤ n

/-- Definitional unfolding of `triangularLeFinset`. -/
theorem triangularLeFinset_def (n : ℕ) :
    triangularLeFinset n = (Finset.range (n + 1)).filter fun m ↦ triangular m ≤ n := by
  rw [triangularLeFinset]

/-- A natural number $m$ belongs to `triangularLeFinset n` if and only if `triangular m ≤ n`. -/
@[simp, grind =]
theorem mem_triangularLeFinset {n m : ℕ} :
    m ∈ triangularLeFinset n ↔ triangular m ≤ n := by
  simp only [triangularLeFinset, Finset.mem_filter, Finset.mem_range]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  have h2 := two_mul_triangular m
  nlinarith

/-- The $n$-th coefficient of the $k$-th power of a formal power series
$f \in R\llbracket X \rrbracket$ is the sum over weak compositions $a_1 + \cdots + a_k = n$ of
$\prod_{i=1}^k [X^{a_i}] f$. -/
theorem coeff_pow_eq_sum_weakCompositions {R : Type*} [CommSemiring R] (f : R⟦X⟧) (k n : ℕ) :
    (f ^ k).coeff n =
      ∑ a ∈ Finset.CountingToolbox.weakCompositions k n, ∏ i : Fin k, f.coeff (a i) := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    rcases eq_or_ne n 0 with rfl | hn0
    · have huniq : Finset.CountingToolbox.weakCompositions 0 0 = {![]} := by
        ext a
        simp [Finset.CountingToolbox.mem_weakCompositions, Subsingleton.elim a ![]]
      rw [huniq]
      simp
    · have hemp : Finset.CountingToolbox.weakCompositions 0 n = ∅ := by
        ext a
        simp [Finset.CountingToolbox.mem_weakCompositions, hn0.symm]
      rw [hemp, Finset.sum_empty, ite_eq_right hn0]
  | succ k ih =>
    rw [pow_succ', PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp_rw [ih, Finset.mul_sum]
    have hsplit : ∀ a : Fin (k + 1) → ℕ,
        (∏ i : Fin (k + 1), f.coeff (a i)) =
          f.coeff (a 0) * ∏ i : Fin k, f.coeff (a i.succ) := fun a ↦
      Fin.prod_univ_succ fun i ↦ f.coeff (a i)
    simp_rw [hsplit]
    rw [← Finset.sum_sigma (Finset.range (n + 1))
      (fun x ↦ Finset.CountingToolbox.weakCompositions k (n - x))
      (fun p ↦ f.coeff p.1 * ∏ i : Fin k, f.coeff (p.2 i))]
    refine Finset.sum_bij
      (fun p _ ↦ Fin.cons p.1 p.2)
      (fun p hp ↦ ?_)
      (fun p₁ _ p₂ _ h ↦ ?_)
      (fun a ha ↦ ?_)
      (fun p _ ↦ by simp)
    · simp only [Finset.mem_sigma, Finset.mem_range,
        Finset.CountingToolbox.mem_weakCompositions] at hp ⊢
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hp.2]
      omega
    · have h0 : p₁.1 = p₂.1 := by simpa using congrFun h 0
      have htail : p₁.2 = p₂.2 := by
        ext j
        simpa using congrFun h j.succ
      exact Sigma.ext h0 (heq_of_eq htail)
    · rw [Finset.CountingToolbox.mem_weakCompositions] at ha
      refine ⟨⟨a 0, fun j ↦ a j.succ⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range, Finset.CountingToolbox.mem_weakCompositions]
        rw [Fin.sum_univ_succ] at ha
        exact ⟨by omega, by omega⟩
      · ext i
        cases i using Fin.cases <;> simp

/-- Least non-negative Euclidean remainder $R(x, l) = x \bmod l \in \mathbb{Z}$ of an integer $x$
modulo $l \in \mathbb{N}$. -/
def intModRemainder (x : ℤ) (l : ℕ) : ℤ :=
  x % (l : ℤ)

/-- Definitional unfolding of `intModRemainder`. -/
@[simp, grind =]
theorem intModRemainder_def (x : ℤ) (l : ℕ) :
    intModRemainder x l = x % (l : ℤ) := by
  rw [intModRemainder]

/-- For a prime $p$ and $1 \le m$, `padicValNat p m = k` if and only if $p^k \mid m$ and
$p^{k+1} \nmid m$. -/
theorem padicValNat_eq_iff {p m k : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    padicValNat p m = k ↔ p ^ k ∣ m ∧ ¬ p ^ (k + 1) ∣ m := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hm0 : m ≠ 0 := by omega
  rw [Nat.padicValNat_def, multiplicity_dvd_iff_le hm0, multiplicity_dvd_iff_le hm0, not_le]
  omega

/-- Modulo a prime $p$, for every $s \ge 1$, the $p^s$-th power of Euler's pentagonal series
satisfies $(\prod_{m=1}^\infty (1 - X^m))^{p^s} = \prod_{m=1}^\infty (1 - X^{p^s m})$ in
$(\mathbb{Z}/p\mathbb{Z})\llbracket X \rrbracket$. -/
theorem pentagonalSeries_pow_prime_pow_zmod (p : ℕ) [Fact p.Prime] (s : ℕ) (hs : 1 ≤ s) :
    (PowerSeries.pentagonalSeries (ZMod p)) ^ (p ^ s) =
      PowerSeries.expand (p ^ s) (pow_ne_zero s (Fact.out : p.Prime).ne_zero)
        (PowerSeries.pentagonalSeries (ZMod p)) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  induction s, hs using Nat.le_induction with
  | base =>
    have h1 : (PowerSeries.pentagonalSeries (ZMod p)) ^ (p ^ 1) =
        PowerSeries.expand p hp0 (PowerSeries.pentagonalSeries (ZMod p)) := by
      rw [pow_one, PowerSeries.pentagonalSeries_pow_prime_zmod (Fact.out : p.Prime)]
    rw [h1]
    ext n
    simp [PowerSeries.coeff_expand]
  | succ s _ ih =>
    have hcard :
        (PowerSeries.expand (p ^ s) (pow_ne_zero s hp0)
          (PowerSeries.pentagonalSeries (ZMod p))) ^ p =
          PowerSeries.expand p hp0
            (PowerSeries.expand (p ^ s) (pow_ne_zero s hp0)
              (PowerSeries.pentagonalSeries (ZMod p))) := by
      simpa [ZMod.card p] using
        (FiniteField.PowerSeries.expand_card (K := ZMod p)
          (PowerSeries.expand (p ^ s) (pow_ne_zero s hp0)
            (PowerSeries.pentagonalSeries (ZMod p)))).symm
    have hstep : (PowerSeries.pentagonalSeries (ZMod p)) ^ (p ^ (s + 1)) =
        PowerSeries.expand (p * p ^ s) (mul_ne_zero hp0 (pow_ne_zero s hp0))
          (PowerSeries.pentagonalSeries (ZMod p)) := by
      rw [pow_succ, pow_mul, ih, hcard, ← PowerSeries.expand_mul]
    rw [hstep]
    ext n
    simp [PowerSeries.coeff_expand, pow_succ']

end Papers.arxiv_2509_26559
