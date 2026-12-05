module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James A. Sellers, "Elementary Proofs and
   Generalizations of Recent Congruences of Thejitha and Fathima", arXiv:2510.01572,
   https://arxiv.org/abs/2510.01572. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.ColoredPartition
public import PaperLib.Combinatorics.Enumerative.WeightedPartition
public import PaperLib.Combinatorics.Overpartition.GeneratingSeries
public import PaperLib.NumberTheory.QSeries.CongruenceDissection
public import PaperLib.NumberTheory.QSeries.ThetaDissection

import Mathlib.Data.ZMod.Basic

/-!
# Odd-Colored Partitions, Generating Functions, and Elementary $q$-Series Tools

Foundational definitions, generating-function identities, $3$-dissections, Frobenius power
congruences, and coefficient-extraction bridges for Sections 1 and 2 of James A. Sellers,
*"Elementary Proofs and Generalizations of Recent Congruences of Thejitha and Fathima"*
(`arXiv:2510.01572`). All results are proved under standard Lean axioms.

## Main declarations

* **Colored partition counts and generating series**: `oddColorWeight`, `oddColoredPartitionCount`,
  `oddColoredPartitionCount_one`, `oddColoredPartitionCount_two`, `oddColoredPartitionSeries`,
  `oddColoredPartitionSeries_mul_pentagonalSeries_pow`, `oddColoredPartitionSeries_mul_tprod`,
  `oddColoredPartitionSeries_eq_fUnit`, `oddColoredPartitionSeries_add_mul_prime_pow`,
  `oddColoredPartitionSeries_add_mul_prime`, `oddColoredPartitionCount_add_mul_prime_modEq_zero`.
* **Section 2 $q$-series notation and product identities**: `fSeries`, `fUnit`, `expandUnits`,
  `fUnit_expand_prime`, `fUnit_expand_prime_pow`, `fUnit_inv_expand_prime`, `DSeries`, `DUnit`,
  `expandDUnit`, `YSeries`, `YUnit`, `hasSum_YSeries`, `YSeries_eq_tsum`, `DSeries_mul_f_two`,
  `DSeries_eq_fUnit`, `expandDUnit_eq_fUnit`, `YSeries_mul_f_two_mul_f_three`, `YSeries_eq_fUnit`.
* **Section 2 dissections and Frobenius congruences**: `DSeries_three_dissect`,
  `f2_div_f1_sq_three_dissect_mod_three_mul`, `f2_div_f1_sq_three_dissect_mod_three`,
  `f2_sq_div_f1_three_dissect_mul`, `f2_sq_div_f1_three_dissect`,
  `frobenius_f_pow_mod_prime`, `coeff_frobenius_f_pow_modEq`.
* **Congruence extraction bridges**: `oddColoredPartitionCount_modEq_zero_of_coeff_zmod_eq_zero`,
  `oddColoredPartitionCount_modEq_of_coeff_zmod_eq`,
  `oddColoredPartitionCount_modEq_zero_of_dissect_eq_zero`,
  `oddColoredPartitionCount_modEq_of_dissect_eq`,
  `oddColoredPartitionCount_add_mul_prime_pow_modEq_zero`,
  `oddColoredPartitionCount_add_mul_prime_modEq_zero`.

## Source correspondence

Corresponds to `Thejitha_Fathima_ElementaryProofs_Oct1_2025.tex`
(`arXiv:2510.01572`): Section 1 generating function `\eqref{genfn_general}` and specializations
$a_1(n) = p(n)$, $a_2(n) = \overline{p}(n)$; Section 2 definitions and Jacobi triple product
identities `\eqref{D_prod}` and `\eqref{Y_prod}`, `\label{lem:f2overf1squared_3diss}`,
`\label{lem:psi_3diss}`, and `\label{lem:FD}`.
-/

public section

namespace Papers.arxiv_2510_01572

open PowerSeries
open scoped PowerSeries.WithPiTopology

/-! ### Section 1: Colored Partition Counts and Generating Series -/

/-- Color multiplicity function assigning $1$ color to even parts and $k$ colors to odd parts. -/
def oddColorWeight (k : ℕ) (m : ℕ) : ℕ :=
  if Even m then 1 else k

/-- Definitional formula for `oddColorWeight`. -/
theorem oddColorWeight_def (k m : ℕ) :
    oddColorWeight k m = if Even m then 1 else k := by
  rfl

/-- Even parts receive a single color under `oddColorWeight`. -/
@[simp] theorem oddColorWeight_even (k : ℕ) {m : ℕ} (hm : Even m) :
    oddColorWeight k m = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hm h

/-- Odd parts receive $k$ colors under `oddColorWeight`. -/
@[simp] theorem oddColorWeight_odd (k : ℕ) {m : ℕ} (hm : Odd m) :
    oddColorWeight k m = k :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hm)

/-- When $k = 1$, every part receives a single color. -/
@[simp] theorem oddColorWeight_one (m : ℕ) :
    oddColorWeight 1 m = 1 := by
  rw [oddColorWeight_def]; split_ifs <;> rfl

/-- Number $a_k(n)$ of integer partitions of $n$ in which even parts are monochromatic and odd
parts may appear in one of $k$ colors. -/
noncomputable def oddColoredPartitionCount (k n : ℕ) : ℕ :=
  Fintype.card (Combinatorics.ColoredPartition (oddColorWeight k) n)

/-- Definitional formula for `oddColoredPartitionCount`. -/
theorem oddColoredPartitionCount_def (k n : ℕ) :
    oddColoredPartitionCount k n =
      Fintype.card (Combinatorics.ColoredPartition (oddColorWeight k) n) := by
  rfl

/-- `oddColoredPartitionCount` equals `Combinatorics.weightedPartitionCount` for
`oddColorWeight`. -/
theorem oddColoredPartitionCount_eq_weightedPartitionCount (k n : ℕ) :
    oddColoredPartitionCount k n = Combinatorics.weightedPartitionCount (oddColorWeight k) n :=
  Combinatorics.card_coloredPartition (oddColorWeight k) n

/-- The empty partition is the unique colored partition of $0$. -/
@[simp] theorem oddColoredPartitionCount_zero (k : ℕ) :
    oddColoredPartitionCount k 0 = 1 := by
  rw [oddColoredPartitionCount_eq_weightedPartitionCount, Combinatorics.weightedPartitionCount_zero]

/-- Concrete value $a_5(0) = 1$. -/
theorem oddColoredPartitionCount_five_zero : oddColoredPartitionCount 5 0 = 1 :=
  oddColoredPartitionCount_zero 5

/-- Concrete value $a_5(1) = 5$. -/
theorem oddColoredPartitionCount_five_one : oddColoredPartitionCount 5 1 = 5 := by
  rw [oddColoredPartitionCount_eq_weightedPartitionCount,
    ← Combinatorics.weightedPartitionCompute_eq]
  decide

/-- Concrete value $a_5(2) = 16$. -/
theorem oddColoredPartitionCount_five_two : oddColoredPartitionCount 5 2 = 16 := by
  rw [oddColoredPartitionCount_eq_weightedPartitionCount,
    ← Combinatorics.weightedPartitionCompute_eq]
  decide

/-- Concrete value $a_5(3) = 45$. -/
theorem oddColoredPartitionCount_five_three : oddColoredPartitionCount 5 3 = 45 := by
  rw [oddColoredPartitionCount_eq_weightedPartitionCount,
    ← Combinatorics.weightedPartitionCompute_eq]
  decide

/-- Generating series $\sum_{n \ge 0} a_k(n) X^n$ over any semiring `R`. -/
noncomputable def oddColoredPartitionSeries (R : Type*) [Semiring R] (k : ℕ) : R⟦X⟧ :=
  PowerSeries.weightedPartitionSeries R (oddColorWeight k)

/-- Definitional formula for `oddColoredPartitionSeries`. -/
theorem oddColoredPartitionSeries_def (R : Type*) [Semiring R] (k : ℕ) :
    oddColoredPartitionSeries R k = PowerSeries.weightedPartitionSeries R (oddColorWeight k) := by
  rfl

/-- The $n$-th coefficient of `oddColoredPartitionSeries R k` equals
`(oddColoredPartitionCount k n : R)`. -/
@[simp, grind =] theorem coeff_oddColoredPartitionSeries (R : Type*) [Semiring R] (k n : ℕ) :
    PowerSeries.coeff n (oddColoredPartitionSeries R k) = (oddColoredPartitionCount k n : R) := by
  rw [oddColoredPartitionSeries_def, PowerSeries.coeff_weightedPartitionSeries,
    oddColoredPartitionCount_eq_weightedPartitionCount]

/-- The constant coefficient of `oddColoredPartitionSeries R k` is $1$. -/
@[simp, grind =] theorem constantCoeff_oddColoredPartitionSeries (R : Type*) [Semiring R]
    (k : ℕ) :
    PowerSeries.constantCoeff (oddColoredPartitionSeries R k) = 1 := by
  rw [oddColoredPartitionSeries_def, PowerSeries.constantCoeff_weightedPartitionSeries]

/-- Ring homomorphisms commute with `oddColoredPartitionSeries`. -/
@[simp] theorem map_oddColoredPartitionSeries {R S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) (k : ℕ) :
    PowerSeries.map φ (oddColoredPartitionSeries R k) = oddColoredPartitionSeries S k := by
  rw [oddColoredPartitionSeries_def, PowerSeries.map_weightedPartitionSeries,
    oddColoredPartitionSeries_def]

/-- `oddColoredPartitionSeries R k` is a unit in `R⟦X⟧`. -/
theorem isUnit_oddColoredPartitionSeries (R : Type*) [CommRing R] (k : ℕ) :
    IsUnit (oddColoredPartitionSeries R k) := by
  rw [oddColoredPartitionSeries_def]
  exact PowerSeries.isUnit_weightedPartitionSeries R (oddColorWeight k)

/-! #### Private Helpers for the Generating Function Identity -/

private def evenWeight (m : ℕ) : ℕ := if Even m then 1 else 0

private lemma even_of_mem_evenWeight_parts {n : ℕ}
    {Λ : Combinatorics.ColoredPartition evenWeight n} {p : ℕ × ℕ} (hp : p ∈ Λ.parts) :
    Even p.1 ∧ p.2 = 0 := by
  have hcol := Λ.parts_color hp
  by_cases he : Even p.1
  · refine ⟨he, ?_⟩
    have hlt : p.2 < 1 := by simpa [evenWeight, he] using hcol
    omega
  · simp [evenWeight, he] at hcol

private lemma even_sum_fst_of_forall_even (s : Multiset (ℕ × ℕ))
    (hs : ∀ p ∈ s, Even p.1) : Even (s.map Prod.fst).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simpa using (hs a (Multiset.mem_cons_self a s)).add
      (ih fun p hp ↦ hs p (Multiset.mem_cons_of_mem hp))

private lemma two_mul_sum_half_of_forall_even (s : Multiset (ℕ × ℕ))
    (hs : ∀ p ∈ s, Even p.1) :
    2 * (s.map fun p ↦ p.1 / 2).sum = (s.map Prod.fst).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, mul_add]
    rw [ih fun p hp ↦ hs p (Multiset.mem_cons_of_mem hp)]
    obtain ⟨r, hr⟩ := hs a (Multiset.mem_cons_self a s); omega

private def coloredPartitionEvenWeightEquiv (m : ℕ) :
    Combinatorics.ColoredPartition evenWeight (2 * m) ≃ Nat.Partition m where
  toFun Λ :=
    { parts := Λ.parts.map fun p ↦ p.1 / 2
      parts_pos := by
        intro x hx
        obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hx
        have := Λ.parts_pos hp; obtain ⟨r, hr⟩ := (even_of_mem_evenWeight_parts hp).1; omega
      parts_sum := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) <| by
        rw [two_mul_sum_half_of_forall_even Λ.parts
          fun p hp ↦ (even_of_mem_evenWeight_parts hp).1, Λ.parts_sum] }
  invFun P :=
    { parts := P.parts.map fun x ↦ (2 * x, 0)
      parts_pos := by
        intro p hp
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hp; have := P.parts_pos hx; omega
      parts_color := by
        intro p hp
        obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hp; simp [evenWeight]
      parts_sum := by
        simp only [Multiset.map_map, Function.comp_def]
        have hsum : (P.parts.map fun x ↦ 2 * x).sum = 2 * P.parts.sum := by
          induction P.parts using Multiset.induction_on <;> simp_all [mul_add]
        rw [hsum, P.parts_sum] }
  left_inv Λ := by
    apply Combinatorics.ColoredPartition.ext
    dsimp only
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id' Λ.parts]
    refine Multiset.map_congr rfl fun p hp ↦ ?_
    have ⟨⟨r, hr⟩, hp2⟩ := even_of_mem_evenWeight_parts hp
    ext <;> dsimp <;> omega
  right_inv P := by
    apply Nat.Partition.ext
    dsimp only
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id' P.parts]
    exact Multiset.map_congr rfl fun x _ ↦ by dsimp; omega

private lemma weightedPartitionSeries_evenWeight (R : Type*) [CommRing R] :
    PowerSeries.weightedPartitionSeries R evenWeight =
      PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries R) := by
  ext n; rw [PowerSeries.coeff_weightedPartitionSeries]
  by_cases hd : 2 ∣ n
  · obtain ⟨m, rfl⟩ := hd
    rw [PowerSeries.coeff_expand_mul, Nat.Partition.coeff_partitionSeries,
      ← Combinatorics.card_coloredPartition, Fintype.card_congr (coloredPartitionEvenWeightEquiv m)]
  · rw [PowerSeries.coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ hd,
      ← Combinatorics.card_coloredPartition]
    have : IsEmpty (Combinatorics.ColoredPartition evenWeight n) :=
      ⟨fun Λ ↦ hd <| even_iff_two_dvd.mp
        (Λ.parts_sum ▸ even_sum_fst_of_forall_even Λ.parts fun p hp ↦
          (even_of_mem_evenWeight_parts hp).1)⟩
    simp [Fintype.card_eq_zero]

private lemma weightedPartitionSeries_mul_const (R : Type*) [CommRing R] (α : ℕ → ℕ) (j : ℕ) :
    PowerSeries.weightedPartitionSeries R (fun m ↦ j * α m) =
      PowerSeries.weightedPartitionSeries R α ^ j := by
  induction j with
  | zero =>
    ext n; simp [PowerSeries.coeff_weightedPartitionSeries,
      Combinatorics.weightedPartitionCount_zero_fun, PowerSeries.coeff_one]
  | succ j ih =>
    rw [show (fun m ↦ (j + 1) * α m) = fun m ↦ j * α m + α m by funext m; ring,
      PowerSeries.weightedPartitionSeries_add, ih, pow_succ]

/-- Denominator-cleared generating function identity for $a_k(n)$: for any $k \ge 1$,
$(\sum_{n \ge 0} a_k(n) X^n) \cdot (X; X)_\infty^k = (X^2; X^2)_\infty^{k-1}$. -/
theorem oddColoredPartitionSeries_mul_pentagonalSeries_pow {R : Type*} [CommRing R]
    {k : ℕ} (hk : 1 ≤ k) :
    oddColoredPartitionSeries R k * PowerSeries.pentagonalSeries R ^ k =
      PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) ^ (k - 1) := by
  have hwt : (fun m ↦ oddColorWeight k m + (k - 1) * evenWeight m) = fun _ ↦ k := by
    funext m
    rw [oddColorWeight_def, evenWeight]
    split_ifs <;> omega
  have hser : oddColoredPartitionSeries R k *
      PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries R) ^ (k - 1) =
      Nat.Partition.partitionSeries R ^ k := by
    rw [oddColoredPartitionSeries_def, ← weightedPartitionSeries_evenWeight,
      ← weightedPartitionSeries_mul_const, ← PowerSeries.weightedPartitionSeries_add, hwt]
    simpa only [mul_one, PowerSeries.weightedPartitionSeries_const_one] using
      weightedPartitionSeries_mul_const R (fun _ ↦ 1) k
  have hcancel1 : Nat.Partition.partitionSeries R * PowerSeries.pentagonalSeries R = 1 :=
    Nat.Partition.partitionSeries_mul_pentagonalSeries R
  have hcancel2 : PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries R) *
      PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) = 1 := by
    rw [← map_mul, hcancel1, map_one]
  calc
    oddColoredPartitionSeries R k * PowerSeries.pentagonalSeries R ^ k
      = oddColoredPartitionSeries R k * PowerSeries.pentagonalSeries R ^ k *
          (PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries R) *
            PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R)) ^ (k - 1) := by
          rw [hcancel2, one_pow, mul_one]
    _ = (oddColoredPartitionSeries R k *
          PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries R) ^ (k - 1)) *
          PowerSeries.pentagonalSeries R ^ k *
          PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) ^ (k - 1) := by
          rw [mul_pow]; ring
    _ = (Nat.Partition.partitionSeries R * PowerSeries.pentagonalSeries R) ^ k *
          PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) ^ (k - 1) := by
          rw [hser, mul_pow]
    _ = PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) ^ (k - 1) := by
          rw [hcancel1, one_pow, one_mul]

/-- Infinite-product generating function identity for $a_k(n)$ in the coefficientwise topology:
for $k \ge 1$, $(\sum_{n \ge 0} a_k(n) X^n) \cdot (X^2; X^2)_\infty (X; X^2)_\infty^k = 1$. -/
theorem oddColoredPartitionSeries_mul_tprod {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {k : ℕ} (hk : 1 ≤ k) :
    oddColoredPartitionSeries R k *
      (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) *
        (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1))) ^ k) = 1 := by
  have hu :
      IsUnit (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) ^ (k - 1)) :=
    (PowerSeries.isUnit_expand_pentagonalSeries (R := R) (NeZero.ne 2)).pow (k - 1)
  refine hu.mul_right_cancel ?_
  have hpow : PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) *
      PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) ^ (k - 1) =
      PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) ^ k := by
    rw [← pow_succ', Nat.sub_add_cancel hk]
  calc
    oddColoredPartitionSeries R k *
        (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) *
          (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1))) ^ k) *
        PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) ^ (k - 1)
      = oddColoredPartitionSeries R k *
          ((∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1))) ^ k *
            (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) *
              PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) ^ (k - 1))) := by
          ring
    _ = oddColoredPartitionSeries R k *
          ((∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1))) *
            PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R)) ^ k := by
          rw [hpow, mul_pow]
    _ = oddColoredPartitionSeries R k * PowerSeries.pentagonalSeries R ^ k := by
          rw [PowerSeries.tprod_one_sub_odd_mul_expand_two]
    _ = 1 * PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) ^ (k - 1) := by
          rw [oddColoredPartitionSeries_mul_pentagonalSeries_pow hk, one_mul]

/-- For $k = 1$, $a_1(n)$ equals the unrestricted partition count $p(n)$. -/
theorem oddColoredPartitionCount_one (n : ℕ) :
    oddColoredPartitionCount 1 n = Fintype.card (Nat.Partition n) := by
  rw [oddColoredPartitionCount_eq_weightedPartitionCount,
    Combinatorics.weightedPartitionCount_congr (β := fun _ ↦ 1) (fun m _ _ ↦ oddColorWeight_one m),
    Combinatorics.weightedPartitionCount_const_one]

/-- For $k = 2$, the generating series of $a_2(n)$ equals the overpartition generating series. -/
theorem oddColoredPartitionSeries_two (R : Type*) [CommRing R] :
    oddColoredPartitionSeries R 2 = Nat.Partition.overpartitionSeries R := by
  have hu : IsUnit (PowerSeries.pentagonalSeries R ^ 2) :=
    (PowerSeries.isUnit_pentagonalSeries (R := R)).pow 2
  refine hu.mul_right_cancel ?_
  rw [oddColoredPartitionSeries_mul_pentagonalSeries_pow (by decide : 1 ≤ 2),
    Nat.Partition.overpartitionSeries_mul_pentagonalSeries_sq, pow_one]

/-- For $k = 2$, $a_2(n)$ equals the overpartition count $\overline{p}(n)$. -/
theorem oddColoredPartitionCount_two (n : ℕ) :
    oddColoredPartitionCount 2 n = Nat.Partition.overpartitionCount n := by
  have h := congrArg (PowerSeries.coeff n) (oddColoredPartitionSeries_two ℤ)
  rw [coeff_oddColoredPartitionSeries, Nat.Partition.coeff_overpartitionSeries] at h
  exact Nat.cast_injective h

/-! ### Section 2: $q$-Pochhammer Notation, Theta Series, Dissections, and Frobenius Congruences -/

/-- Shorthand $f_k := (X^k; X^k)_\infty = \mathrm{expand}_k(P(X))$ over a commutative ring `R`. -/
noncomputable def fSeries (R : Type*) [CommRing R] (k : ℕ) (hk : k ≠ 0) : R⟦X⟧ :=
  PowerSeries.expand k hk (PowerSeries.pentagonalSeries R)

/-- Definitional formula for `fSeries`. -/
theorem fSeries_def (R : Type*) [CommRing R] (k : ℕ) (hk : k ≠ 0) :
    fSeries R k hk = PowerSeries.expand k hk (PowerSeries.pentagonalSeries R) := by
  rfl

/-- For $k = 1$, $f_1$ is Euler's pentagonal series $(X; X)_\infty$. -/
@[simp] theorem fSeries_one (R : Type*) [CommRing R] :
    fSeries R 1 one_ne_zero = PowerSeries.pentagonalSeries R := by
  rw [fSeries_def, PowerSeries.expand_one]; rfl

/-- The constant coefficient of $f_k$ is $1$. -/
@[simp] theorem constantCoeff_fSeries (R : Type*) [CommRing R] (k : ℕ) (hk : k ≠ 0) :
    PowerSeries.constantCoeff (fSeries R k hk) = 1 := by
  rw [fSeries_def, ← PowerSeries.coeff_zero_eq_constantCoeff,
    show (0 : ℕ) = k * 0 by simp, PowerSeries.coeff_expand_mul,
    PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_pentagonalSeries]

/-- Every $f_k$ is a unit in `R⟦X⟧`. -/
theorem isUnit_fSeries (R : Type*) [CommRing R] (k : ℕ) (hk : k ≠ 0) :
    IsUnit (fSeries R k hk) :=
  PowerSeries.isUnit_expand_pentagonalSeries (R := R) hk

/-- Ring homomorphisms commute with $f_k$. -/
@[simp] theorem map_fSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (k : ℕ) (hk : k ≠ 0) :
    PowerSeries.map φ (fSeries R k hk) = fSeries S k hk := by
  rw [fSeries_def, fSeries_def, PowerSeries.map_expand, PowerSeries.map_pentagonalSeries]

/-- Expanding $f_k$ by $m$ produces $f_{m k}$. -/
@[simp] theorem expand_fSeries (R : Type*) [CommRing R] {m k : ℕ} (hm : m ≠ 0) (hk : k ≠ 0) :
    PowerSeries.expand m hm (fSeries R k hk) = fSeries R (m * k) (mul_ne_zero hm hk) := by
  rw [fSeries_def, fSeries_def, ← PowerSeries.expand_mul]

/-- Multiplicative homomorphism `(R⟦X⟧)ˣ →* (R⟦X⟧)ˣ` induced by `PowerSeries.expand m hm`. -/
noncomputable def expandUnits (R : Type*) [CommRing R] (m : ℕ) (hm : m ≠ 0) :
    (R⟦X⟧)ˣ →* (R⟦X⟧)ˣ :=
  Units.map (PowerSeries.expand m hm).toMonoidHom

/-- Coercing `expandUnits R m hm u` to `R⟦X⟧` equals `PowerSeries.expand m hm u`. -/
@[simp] theorem expandUnits_val (R : Type*) [CommRing R] {m : ℕ} (hm : m ≠ 0) (u : (R⟦X⟧)ˣ) :
    (expandUnits R m hm u : R⟦X⟧) = PowerSeries.expand m hm (u : R⟦X⟧) := by
  rfl

/-- The series $f_k = (X^k; X^k)_\infty$ packaged as a unit in `(R⟦X⟧)ˣ`. -/
noncomputable def fUnit (R : Type*) [CommRing R] (k : ℕ) (hk : k ≠ 0) : (R⟦X⟧)ˣ :=
  (isUnit_fSeries R k hk).unit

/-- Coercing `fUnit R k hk` to `R⟦X⟧` recovers `fSeries R k hk`. -/
@[simp] theorem fUnit_val (R : Type*) [CommRing R] (k : ℕ) (hk : k ≠ 0) :
    (fUnit R k hk : R⟦X⟧) = fSeries R k hk :=
  (isUnit_fSeries R k hk).unit_spec

/-- Expanding `fUnit R k hk` by `m` yields `fUnit R (m * k) _`. -/
@[simp] theorem expandUnits_fUnit (R : Type*) [CommRing R] {m k : ℕ} (hm : m ≠ 0) (hk : k ≠ 0) :
    expandUnits R m hm (fUnit R k hk) = fUnit R (m * k) (mul_ne_zero hm hk) := by
  apply Units.ext
  simp

/-- Ring homomorphisms map `fUnit R k hk` to `fUnit S k hk`. -/
@[simp] theorem map_fUnit {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (k : ℕ) (hk : k ≠ 0) :
    Units.map (PowerSeries.map φ : R⟦X⟧ →* S⟦X⟧) (fUnit R k hk) = fUnit S k hk := by
  apply Units.ext
  simp

/-- Frobenius power identity for `fUnit` in characteristic $p$: $f_a^{b p} = f_{a p}^b$. -/
theorem fUnit_expand_prime {R : Type*} [CommRing R] {p : ℕ} [CharP R p] (hp : p.Prime)
    {a : ℕ} (ha : a ≠ 0) (b : ℕ) :
    fUnit R a ha ^ (b * p) = fUnit R (a * p) (mul_ne_zero ha hp.ne_zero) ^ b := by
  apply Units.ext
  simp only [Units.val_pow_eq_pow_val, fUnit_val, fSeries_def]
  have hdvd := PowerSeries.C_prime_pow_dvd_pentagonalSeries_pow R hp (k := 1) le_rfl ha
  simp only [pow_one, Nat.sub_self, pow_zero, CharP.cast_eq_zero, map_zero, zero_dvd_iff,
    sub_eq_zero] at hdvd
  have hexp :
      PowerSeries.expand (p * a) (mul_ne_zero hp.ne_zero ha) (PowerSeries.pentagonalSeries R) =
        PowerSeries.expand (a * p) (mul_ne_zero ha hp.ne_zero)
          (PowerSeries.pentagonalSeries R) := by
    ext n; simp [PowerSeries.coeff_expand, mul_comm p a]
  rw [mul_comm b p, pow_mul, hdvd, hexp]

/-- Prime-power Frobenius identity for `fUnit` in characteristic $p$:
$f_a^{b p^m} = f_{a p^m}^b$. -/
theorem fUnit_expand_prime_pow {R : Type*} [CommRing R] {p : ℕ} [CharP R p] (hp : p.Prime)
    {a : ℕ} (ha : a ≠ 0) (b m : ℕ) :
    fUnit R a ha ^ (b * p ^ m) =
      fUnit R (a * p ^ m) (mul_ne_zero ha (pow_ne_zero m hp.ne_zero)) ^ b := by
  induction m generalizing a with
  | zero =>
    apply Units.ext
    simp
  | succ m ih =>
    apply Units.ext
    have hstep : fUnit R a ha ^ (b * p ^ (m + 1)) =
        fUnit R (a * p) (mul_ne_zero ha hp.ne_zero) ^ (b * p ^ m) := by
      rw [pow_succ', show b * (p * p ^ m) = (b * p ^ m) * p by ring,
        fUnit_expand_prime hp ha (b * p ^ m)]
    rw [hstep, ih (mul_ne_zero ha hp.ne_zero)]
    simp only [Units.val_pow_eq_pow_val, fUnit_val, fSeries_def, mul_assoc, pow_succ']

/-- Inverse Frobenius power identity for `fUnit` in characteristic $p$:
$(f_a^{-1})^{b p} = (f_{a p}^{-1})^b$. -/
theorem fUnit_inv_expand_prime {R : Type*} [CommRing R] {p : ℕ} [CharP R p] (hp : p.Prime)
    {a : ℕ} (ha : a ≠ 0) (b : ℕ) :
    (fUnit R a ha)⁻¹ ^ (b * p) = (fUnit R (a * p) (mul_ne_zero ha hp.ne_zero))⁻¹ ^ b := by
  rw [inv_pow, inv_pow, fUnit_expand_prime hp ha b]

/-- Generating function identity in unit-inverse form: for $k \ge 1$,
$\sum_{n \ge 0} a_k(n) X^n = f_2^{k - 1} f_1^{-k}$. -/
theorem oddColoredPartitionSeries_eq_fUnit {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    oddColoredPartitionSeries R k =
      ((fUnit R 2 (NeZero.ne 2) ^ (k - 1) * (fUnit R 1 one_ne_zero)⁻¹ ^ k : (R⟦X⟧)ˣ) : R⟦X⟧) := by
  have hu : IsUnit ((fUnit R 1 one_ne_zero ^ k : (R⟦X⟧)ˣ) : R⟦X⟧) := Units.isUnit _
  refine hu.mul_right_cancel ?_
  rw [← Units.val_mul, mul_assoc, inv_pow, inv_mul_cancel, mul_one, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, fUnit_val, fUnit_val, fSeries_one, fSeries_def]
  exact oddColoredPartitionSeries_mul_pentagonalSeries_pow hk

/-- Characteristic-$p$ prime-power shift for `oddColoredPartitionSeries`: for $k \ge 1$ and any
$j, m \in \mathbb{N}$, $\sum_{n \ge 0} a_{k + j p^m}(n) X^n =
(f_{2 p^m} f_{p^m}^{-1})^j \sum_{n \ge 0} a_k(n) X^n$. -/
theorem oddColoredPartitionSeries_add_mul_prime_pow {R : Type*} [CommRing R] {p : ℕ} [CharP R p]
    (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) (j m : ℕ) :
    oddColoredPartitionSeries R (k + j * p ^ m) =
      PowerSeries.expand (p ^ m) (pow_ne_zero m hp.ne_zero)
        (((fUnit R 2 (NeZero.ne 2) * (fUnit R 1 one_ne_zero)⁻¹) ^ j : (R⟦X⟧)ˣ) : R⟦X⟧) *
        oddColoredPartitionSeries R k := by
  have hsub : k + j * p ^ m - 1 = (k - 1) + j * p ^ m := by omega
  have hk' : 1 ≤ k + j * p ^ m := by omega
  have hinv : (fUnit R 1 one_ne_zero)⁻¹ ^ (k + j * p ^ m) =
      (fUnit R 1 one_ne_zero)⁻¹ ^ k *
        (fUnit R (1 * p ^ m) (mul_ne_zero one_ne_zero (pow_ne_zero m hp.ne_zero)))⁻¹ ^ j := by
    rw [pow_add, inv_pow _ (j * p ^ m), fUnit_expand_prime_pow hp one_ne_zero j m, ← inv_pow]
  rw [oddColoredPartitionSeries_eq_fUnit hk', oddColoredPartitionSeries_eq_fUnit hk, hsub,
    pow_add _ (k - 1) (j * p ^ m), fUnit_expand_prime_pow hp (NeZero.ne 2) j m, hinv,
    ← expandUnits_val, map_pow, map_mul, map_inv, expandUnits_fUnit, expandUnits_fUnit,
    ← Units.val_mul]
  congr 1
  apply Units.ext
  simp only [mul_comm (p ^ m) 2, mul_one, one_mul, mul_pow, inv_pow, Units.val_mul,
    Units.val_pow_eq_pow_val]
  ring

/-- Characteristic-$p$ shift for `oddColoredPartitionSeries`: for $k \ge 1$ and $j \in \mathbb{N}$,
$\sum_{n \ge 0} a_{k + j p}(n) X^n = (f_{2p} f_p^{-1})^j \sum_{n \ge 0} a_k(n) X^n$. -/
theorem oddColoredPartitionSeries_add_mul_prime {R : Type*} [CommRing R] {p : ℕ} [CharP R p]
    (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    oddColoredPartitionSeries R (k + j * p) =
      PowerSeries.expand p hp.ne_zero
        (((fUnit R 2 (NeZero.ne 2) * (fUnit R 1 one_ne_zero)⁻¹) ^ j : (R⟦X⟧)ˣ) : R⟦X⟧) *
        oddColoredPartitionSeries R k := by
  simpa only [pow_one] using oddColoredPartitionSeries_add_mul_prime_pow (R := R) hp hk j 1

/-- Alternating theta series $D(X) = \varphi(-X) = \sum_{n \in \mathbb{Z}} (-1)^n X^{n^2}$. -/
noncomputable def DSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi R)

/-- Definitional formula for `DSeries`. -/
theorem DSeries_def (R : Type*) [CommRing R] :
    DSeries R = PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi R) := by
  rfl

/-- The constant coefficient of `DSeries R` is $1$. -/
@[simp] theorem constantCoeff_DSeries (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (DSeries R) = 1 := by
  rw [DSeries_def, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale, pow_zero,
    one_mul, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_ramanujanPhi]

/-- `DSeries R` is a unit in `R⟦X⟧`. -/
theorem isUnit_DSeries (R : Type*) [CommRing R] : IsUnit (DSeries R) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_DSeries]; exact isUnit_one)

/-- Ring homomorphisms commute with `DSeries`. -/
@[simp] theorem map_DSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (DSeries R) = DSeries S := by
  rw [DSeries_def, DSeries_def]
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, map_mul,
    map_pow, map_neg, map_one, ← PowerSeries.coeff_map, PowerSeries.map_ramanujanPhi]

/-- `DSeries R` packaged as a unit in `(R⟦X⟧)ˣ`. -/
noncomputable def DUnit (R : Type*) [CommRing R] : (R⟦X⟧)ˣ :=
  (isUnit_DSeries R).unit

/-- Coercing `DUnit R` to `R⟦X⟧` recovers `DSeries R`. -/
@[simp] theorem DUnit_val (R : Type*) [CommRing R] : (DUnit R : R⟦X⟧) = DSeries R :=
  (isUnit_DSeries R).unit_spec

/-- The expanded series $D(X^m)$ packaged as a unit in `(R⟦X⟧)ˣ`. -/
noncomputable def expandDUnit (R : Type*) [CommRing R] (m : ℕ) (hm : m ≠ 0) : (R⟦X⟧)ˣ :=
  Units.map (PowerSeries.expand m hm).toMonoidHom (DUnit R)

/-- Coercing `expandDUnit R m hm` to `R⟦X⟧` recovers `PowerSeries.expand m hm (DSeries R)`. -/
@[simp] theorem expandDUnit_val (R : Type*) [CommRing R] (m : ℕ) (hm : m ≠ 0) :
    (expandDUnit R m hm : R⟦X⟧) = PowerSeries.expand m hm (DSeries R) := by
  simp [expandDUnit]

/-- Series expansion $D(X) = \sum_{n \in \mathbb{Z}} (-1)^n X^{n^2}$ in the coefficientwise
topology. -/
theorem hasSum_DSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun n : ℤ ↦ n.negOnePow • (PowerSeries.X : R⟦X⟧) ^ n.natAbs ^ 2) (DSeries R) :=
  PowerSeries.hasSum_rescale_neg_one_ramanujanPhi (R := R)

/-- `tsum` form of the expansion $D(X) = \sum_{n \in \mathbb{Z}} (-1)^n X^{n^2}$. -/
theorem DSeries_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    DSeries R = ∑' n : ℤ, n.negOnePow • (PowerSeries.X : R⟦X⟧) ^ n.natAbs ^ 2 :=
  (hasSum_DSeries R).tsum_eq.symm

private lemma quadY_nonneg (n : ℤ) : 0 ≤ 3 * n ^ 2 - 2 * n := by
  rcases le_or_gt n 0 with hn | hn <;> nlinarith

private lemma quadY_inj : Function.Injective fun n : ℤ ↦ (3 * n ^ 2 - 2 * n).toNat := by
  intro x y h
  have hx := Int.toNat_of_nonneg (quadY_nonneg x)
  have hy := Int.toNat_of_nonneg (quadY_nonneg y)
  have hxy : 3 * x ^ 2 - 2 * x = 3 * y ^ 2 - 2 * y := by
    rw [← hx, ← hy]
    exact_mod_cast h
  rcases mul_eq_zero.mp (show (3 * (x + y) - 2) * (x - y) = 0 by linarith) with h1 | h2 <;>
    omega

/-- Alternating theta series $Y(X) = \sum_{n \in \mathbb{Z}} (-1)^n X^{3n^2 - 2n}$. -/
noncomputable def YSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.gDissectSeries R

/-- Definitional formula for `YSeries`. -/
theorem YSeries_def (R : Type*) [CommRing R] :
    YSeries R = PowerSeries.gDissectSeries R := by
  rfl

/-- The constant coefficient of `YSeries R` is $1$. -/
@[simp] theorem constantCoeff_YSeries (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (YSeries R) = 1 :=
  PowerSeries.constantCoeff_gDissectSeries R

/-- `YSeries R` is a unit in `R⟦X⟧`. -/
theorem isUnit_YSeries (R : Type*) [CommRing R] : IsUnit (YSeries R) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_YSeries]; exact isUnit_one)

/-- Product identity for $Y(X)$: $Y(X) f_2 f_3 = f_1 f_6^2$. -/
theorem YSeries_mul_f_two_mul_f_three (R : Type*) [CommRing R] :
    YSeries R * fSeries R 2 (NeZero.ne 2) * fSeries R 3 (NeZero.ne 3) =
      fSeries R 1 one_ne_zero * fSeries R 6 (NeZero.ne 6) ^ 2 := by
  rw [YSeries_def, fSeries_def, fSeries_def, fSeries_one, fSeries_def]
  exact PowerSeries.gDissectSeries_mul_expand R

/-- Ring homomorphisms commute with `YSeries`. -/
@[simp] theorem map_YSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (YSeries R) = YSeries S := by
  refine ((PowerSeries.isUnit_expand_pentagonalSeries S (NeZero.ne 2)).mul
    (PowerSeries.isUnit_expand_pentagonalSeries S (NeZero.ne 3))).mul_right_cancel ?_
  have hL : PowerSeries.map φ (YSeries R) *
      (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries S) *
        PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.pentagonalSeries S)) =
      PowerSeries.pentagonalSeries S *
        PowerSeries.expand 6 (NeZero.ne 6) (PowerSeries.pentagonalSeries S) ^ 2 := by
    have hmul := congrArg (PowerSeries.map φ) (PowerSeries.gDissectSeries_mul_expand R)
    simpa only [← YSeries_def, map_mul, map_pow, PowerSeries.map_expand,
      PowerSeries.map_pentagonalSeries, mul_assoc] using hmul
  have hR : YSeries S *
      (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries S) *
        PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.pentagonalSeries S)) =
      PowerSeries.pentagonalSeries S *
        PowerSeries.expand 6 (NeZero.ne 6) (PowerSeries.pentagonalSeries S) ^ 2 := by
    rw [← mul_assoc]
    exact PowerSeries.gDissectSeries_mul_expand S
  exact hL.trans hR.symm

/-- `YSeries R` packaged as a unit in `(R⟦X⟧)ˣ`. -/
noncomputable def YUnit (R : Type*) [CommRing R] : (R⟦X⟧)ˣ :=
  (isUnit_YSeries R).unit

/-- Coercing `YUnit R` to `R⟦X⟧` recovers `YSeries R`. -/
@[simp] theorem YUnit_val (R : Type*) [CommRing R] : (YUnit R : R⟦X⟧) = YSeries R :=
  (isUnit_YSeries R).unit_spec

private lemma neg_two_mul_coeff_YSeries_int (m : ℕ) :
    -(2 * PowerSeries.coeff m (YSeries ℤ)) =
      (-1 : ℤ) ^ (3 * m + 1) * PowerSeries.coeff (3 * m + 1) (PowerSeries.ramanujanPhi ℤ) := by
  have hD : PowerSeries.pentagonalSeries ℤ ^ 2 *
      Ring.inverse (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ)) =
      PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi ℤ) := by
    refine (PowerSeries.isUnit_expand_pentagonalSeries ℤ (NeZero.ne 2)).mul_right_cancel ?_
    rw [mul_assoc, Ring.inverse_mul_cancel _
        (PowerSeries.isUnit_expand_pentagonalSeries ℤ (NeZero.ne 2)),
      mul_one, PowerSeries.rescale_neg_one_ramanujanPhi_mul]
  have hdis := congrArg (PowerSeries.dissect 3 1)
    (PowerSeries.pentagonalSeries_sq_mul_inverse_eq_dissect_three ℤ)
  have hinv6 : PowerSeries.expand 9 (NeZero.ne 9) (PowerSeries.pentagonalSeries ℤ) ^ 2 *
      Ring.inverse (PowerSeries.expand 18 (NeZero.ne 18) (PowerSeries.pentagonalSeries ℤ)) =
      PowerSeries.expand 3 (NeZero.ne 3)
        (PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.pentagonalSeries ℤ) ^ 2 *
          Ring.inverse (PowerSeries.expand 6 (NeZero.ne 6) (PowerSeries.pentagonalSeries ℤ))) := by
    rw [map_mul, map_pow, PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 3)
        (PowerSeries.isUnit_expand_pentagonalSeries ℤ (NeZero.ne 6)),
      ← PowerSeries.expand_mul, ← PowerSeries.expand_mul]
  rw [hD, hinv6, PowerSeries.dissect_sub, PowerSeries.dissect_expand_of_pos_of_lt (NeZero.ne 3)
      (by decide) (by decide), zero_sub, PowerSeries.dissect_nsmul,
    show (PowerSeries.X : ℤ⟦X⟧) = PowerSeries.X ^ 1 by simp,
    PowerSeries.dissect_X_pow_mul_expand (NeZero.ne 3) (by decide) (by decide)] at hdis
  simp only [↓reduceIte, ← YSeries_def] at hdis
  have hm := congrArg (PowerSeries.coeff m) hdis
  rw [PowerSeries.coeff_dissect, PowerSeries.coeff_rescale, map_neg, map_nsmul,
    nsmul_eq_mul, Nat.cast_ofNat] at hm
  exact hm.symm

private lemma coeff_YSeries_int_quad (k : ℤ) :
    PowerSeries.coeff (3 * k ^ 2 - 2 * k).toNat (YSeries ℤ) = (k.negOnePow : ℤ) := by
  set m : ℕ := (3 * k ^ 2 - 2 * k).toNat
  have hm_int : (m : ℤ) = 3 * k ^ 2 - 2 * k := Int.toNat_of_nonneg (quadY_nonneg k)
  have hm := neg_two_mul_coeff_YSeries_int m
  let a : ℕ := (3 * k - 1).natAbs
  have ha0 : a ≠ 0 := by
    intro h
    have hzk : 3 * k - 1 = 0 := Int.natAbs_eq_zero.mp h
    omega
  have ha_sq : 3 * m + 1 = a ^ 2 := by
    have hz : ((3 * m + 1 : ℕ) : ℤ) = (a : ℤ) ^ 2 := by
      have ha2 : (a : ℤ) ^ 2 = (3 * k - 1) ^ 2 := Int.natAbs_sq (3 * k - 1)
      push_cast
      rw [hm_int, ha2]
      ring
    exact_mod_cast hz
  have hcoeff : PowerSeries.coeff (3 * m + 1) (PowerSeries.ramanujanPhi ℤ) = 2 := by
    rw [ha_sq, PowerSeries.coeff_ramanujanPhi_sq ℤ ha0]
  rw [hcoeff] at hm
  have hpar : (-1 : ℤ) ^ (3 * m + 1) = -((k.negOnePow : ℤ)) := by
    rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have hk : Even (t + t) := ⟨t, rfl⟩
      rcases Nat.even_or_odd a with ⟨r, hr⟩ | ⟨r, hr⟩
      · exfalso; rcases Int.natAbs_eq (3 * (t + t) - 1) with h | h <;> omega
      · have hodd : Odd (3 * m + 1) := by
          rw [ha_sq, hr, sq]
          exact ⟨2 * r ^ 2 + 2 * r, by ring⟩
        rw [hodd.neg_one_pow, Int.negOnePow_even _ hk, Units.val_one]
    · have hk : Odd (2 * t + 1) := ⟨t, rfl⟩
      rcases Nat.even_or_odd a with ⟨r, hr⟩ | ⟨r, hr⟩
      · have heven : Even (3 * m + 1) := by
          rw [ha_sq, hr, sq]
          exact ⟨2 * r * r, by ring⟩
        rw [heven.neg_one_pow, Int.negOnePow_odd _ hk, Units.val_neg, Units.val_one]; norm_num
      · exfalso; rcases Int.natAbs_eq (3 * (2 * t + 1) - 1) with h | h <;> omega
  rw [hpar] at hm
  omega

private lemma coeff_YSeries_int_eq_zero {m : ℕ}
    (hm_none : ∀ k : ℤ, (3 * k ^ 2 - 2 * k).toNat ≠ m) :
    PowerSeries.coeff m (YSeries ℤ) = 0 := by
  have hnsq : ¬ IsSquare (3 * m + 1) := by
    rintro ⟨a, ha⟩
    rw [← sq] at ha
    have hmod : (a % 3) * (a % 3) % 3 = 1 := by
      rw [← Nat.mul_mod, ← sq, ← ha, show (3 * m + 1) % 3 = 1 by omega]
    rcases (by omega : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2) with h0 | h1 | h2
    · rw [h0] at hmod; norm_num at hmod
    · let q : ℕ := a / 3
      have haq : a = 3 * q + 1 := by omega
      refine hm_none (-(q : ℤ)) ?_
      have hm0 := Int.toNat_of_nonneg (quadY_nonneg (-(q : ℤ)))
      have hz : ((3 * m + 1 : ℕ) : ℤ) = (3 * (q : ℤ) + 1) ^ 2 := by
        exact_mod_cast (by rw [ha, haq])
      have hm_eq : (m : ℤ) = 3 * (-(q : ℤ)) ^ 2 - 2 * (-(q : ℤ)) := by
        push_cast at hz; linarith
      exact_mod_cast hm0.trans hm_eq.symm
    · let q : ℕ := a / 3
      have haq : a = 3 * q + 2 := by omega
      refine hm_none ((q : ℤ) + 1) ?_
      have hm0 := Int.toNat_of_nonneg (quadY_nonneg ((q : ℤ) + 1))
      have hz : ((3 * m + 1 : ℕ) : ℤ) = (3 * (q : ℤ) + 2) ^ 2 := by
        exact_mod_cast (by rw [ha, haq])
      have hm_eq : (m : ℤ) = 3 * ((q : ℤ) + 1) ^ 2 - 2 * ((q : ℤ) + 1) := by
        push_cast at hz; linarith
      exact_mod_cast hm0.trans hm_eq.symm
  have hm := neg_two_mul_coeff_YSeries_int m
  rw [PowerSeries.coeff_ramanujanPhi_eq_zero ℤ hnsq, mul_zero] at hm
  omega

/-- Series expansion $Y(X) = \sum_{n \in \mathbb{Z}} (-1)^n X^{3n^2 - 2n}$ in the coefficientwise
topology. -/
theorem hasSum_YSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun n : ℤ ↦ n.negOnePow • (PowerSeries.X : R⟦X⟧) ^ (3 * n ^ 2 - 2 * n).toNat)
      (YSeries R) := by
  let e : ℤ → ℕ := fun n ↦ (3 * n ^ 2 - 2 * n).toNat
  have hquad : ∀ k : ℤ,
      PowerSeries.coeff (e k) (YSeries R) = ((k.negOnePow : ℤ) : R) := fun k ↦ by
    rw [← map_YSeries (Int.castRingHom R), PowerSeries.coeff_map, coeff_YSeries_int_quad k,
      eq_intCast]
  have hzero : ∀ d : ℕ, d ∉ Set.range e → PowerSeries.coeff d (YSeries R) = 0 := fun d hd ↦ by
    rw [← map_YSeries (Int.castRingHom R), PowerSeries.coeff_map,
      coeff_YSeries_int_eq_zero fun k hk ↦ hd ⟨k, hk⟩, map_zero]
  have hterm : (fun k : ℤ ↦ k.negOnePow • (PowerSeries.X : R⟦X⟧) ^ e k) =
      (fun d : ℕ ↦ PowerSeries.C (PowerSeries.coeff d (YSeries R)) * PowerSeries.X ^ d) ∘ e := by
    funext k
    rw [Function.comp_apply, hquad k, map_intCast, Units.smul_def, zsmul_eq_mul]
  rw [hterm, quadY_inj.hasSum_iff fun d hd ↦ by simp [hzero d hd]]
  simpa [PowerSeries.monomial_eq_C_mul_X_pow] using
    PowerSeries.hasSum_of_monomials_self (YSeries R)

/-- `tsum` form of the expansion $Y(X) = \sum_{n \in \mathbb{Z}} (-1)^n X^{3n^2 - 2n}$. -/
theorem YSeries_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    YSeries R = ∑' n : ℤ, n.negOnePow • (PowerSeries.X : R⟦X⟧) ^ (3 * n ^ 2 - 2 * n).toNat :=
  (hasSum_YSeries R).tsum_eq.symm

/-- Product identity for $D(X)$: $D(X) f_2 = f_1^2$. -/
theorem DSeries_mul_f_two (R : Type*) [CommRing R] :
    DSeries R * fSeries R 2 (NeZero.ne 2) = fSeries R 1 one_ne_zero ^ 2 := by
  rw [DSeries_def, fSeries_def, fSeries_one]
  exact PowerSeries.rescale_neg_one_ramanujanPhi_mul

/-- Unit-inverse product identity for $D(X)$: $D(X) = f_1^2 f_2^{-1}$. -/
theorem DSeries_eq_fUnit (R : Type*) [CommRing R] :
    DSeries R = ((fUnit R 1 one_ne_zero ^ 2 * (fUnit R 2 (NeZero.ne 2))⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) := by
  have hu : IsUnit ((fUnit R 2 (NeZero.ne 2) : (R⟦X⟧)ˣ) : R⟦X⟧) := Units.isUnit _
  refine hu.mul_right_cancel ?_
  rw [← Units.val_mul, inv_mul_cancel_right, Units.val_pow_eq_pow_val, fUnit_val, fUnit_val]
  exact DSeries_mul_f_two R

/-- Unit equality $D(X^m) = f_m^2 f_{2m}^{-1}$ in `(R⟦X⟧)ˣ`. -/
theorem expandDUnit_eq_fUnit (R : Type*) [CommRing R] (m : ℕ) (hm : m ≠ 0) :
    expandDUnit R m hm =
      fUnit R m hm ^ 2 * (fUnit R (m * 2) (mul_ne_zero hm (NeZero.ne 2)))⁻¹ := by
  apply Units.ext
  simp only [expandDUnit_val, Units.val_mul, Units.val_pow_eq_pow_val, fUnit_val]
  have hu : IsUnit ((fUnit R (m * 2) (mul_ne_zero hm (NeZero.ne 2)) : (R⟦X⟧)ˣ) : R⟦X⟧) :=
    Units.isUnit _
  refine hu.mul_right_cancel ?_
  rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, fUnit_val]
  have h := congrArg (PowerSeries.expand m hm) (DSeries_mul_f_two R)
  simp only [map_mul, map_pow, expand_fSeries] at h
  have hm1 : fSeries R (m * 1) (mul_ne_zero hm one_ne_zero) = fSeries R m hm := by
    simp only [fSeries_def, mul_one]
  rwa [hm1] at h

/-- Unit-inverse product identity for $Y(X)$: $Y(X) = f_1 f_6^2 f_2^{-1} f_3^{-1}$. -/
theorem YSeries_eq_fUnit (R : Type*) [CommRing R] :
    YSeries R =
      ((fUnit R 1 one_ne_zero * fUnit R 6 (NeZero.ne 6) ^ 2 *
        (fUnit R 2 (NeZero.ne 2))⁻¹ * (fUnit R 3 (NeZero.ne 3))⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) := by
  have hu : IsUnit ((fUnit R 2 (NeZero.ne 2) * fUnit R 3 (NeZero.ne 3) : (R⟦X⟧)ˣ) : R⟦X⟧) :=
    Units.isUnit _
  refine hu.mul_right_cancel ?_
  have hmul : (fUnit R 1 one_ne_zero * fUnit R 6 (NeZero.ne 6) ^ 2 *
      (fUnit R 2 (NeZero.ne 2))⁻¹ * (fUnit R 3 (NeZero.ne 3))⁻¹) *
      (fUnit R 2 (NeZero.ne 2) * fUnit R 3 (NeZero.ne 3)) =
      fUnit R 1 one_ne_zero * fUnit R 6 (NeZero.ne 6) ^ 2 := by
    rw [mul_comm (fUnit R 2 (NeZero.ne 2)) (fUnit R 3 (NeZero.ne 3)), ← mul_assoc,
      inv_mul_cancel_right, inv_mul_cancel_right]
  rw [← Units.val_mul, hmul, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val,
    fUnit_val, fUnit_val, fUnit_val, fUnit_val, ← mul_assoc]
  exact YSeries_mul_f_two_mul_f_three R

/-- Exact $3$-dissection of $D(X)$ over any commutative ring `R`:
$D(X) = D(X^9) - 2 X Y(X^3)$. -/
theorem DSeries_three_dissect (R : Type*) [CommRing R] :
    DSeries R = PowerSeries.expand 9 (NeZero.ne 9) (DSeries R) -
      (2 : ℕ) • (PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3) (YSeries R)) := by
  have hD : PowerSeries.pentagonalSeries R ^ 2 *
      Ring.inverse (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R)) =
      DSeries R := by
    refine (PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne 2)).mul_right_cancel ?_
    rw [mul_assoc, Ring.inverse_mul_cancel _
        (PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne 2)),
      mul_one, ← fSeries_def, ← fSeries_one (R := R), DSeries_mul_f_two R]
  have hD9 : PowerSeries.expand 9 (NeZero.ne 9) (PowerSeries.pentagonalSeries R) ^ 2 *
      Ring.inverse (PowerSeries.expand 18 (NeZero.ne 18) (PowerSeries.pentagonalSeries R)) =
      PowerSeries.expand 9 (NeZero.ne 9) (DSeries R) := by
    refine (PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne 18)).mul_right_cancel ?_
    rw [mul_assoc, Ring.inverse_mul_cancel _
        (PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne 18)), mul_one]
    have h9 := congrArg (PowerSeries.expand 9 (NeZero.ne 9)) (DSeries_mul_f_two R)
    simpa only [map_mul, map_pow, fSeries_one, fSeries_def, ← PowerSeries.expand_mul] using h9.symm
  have h := PowerSeries.pentagonalSeries_sq_mul_inverse_eq_dissect_three R
  rwa [hD, hD9, ← YSeries_def] at h

/-- Denominator-cleared characteristic-$3$ $3$-dissection for $f_2 / f_1^2$:
$f_2 D(X^3) = f_1^2 (D(X^9)^2 + 2 X D(X^9) Y(X^3) + X^2 Y(X^3)^2)$. -/
theorem f2_div_f1_sq_three_dissect_mod_three_mul {R : Type*} [CommRing R] [CharP R 3] :
    fSeries R 2 (NeZero.ne 2) * PowerSeries.expand 3 (NeZero.ne 3) (DSeries R) =
      fSeries R 1 one_ne_zero ^ 2 *
        (PowerSeries.expand 9 (NeZero.ne 9) (DSeries R) ^ 2 +
          (2 : R) • (PowerSeries.X * PowerSeries.expand 9 (NeZero.ne 9) (DSeries R) *
            PowerSeries.expand 3 (NeZero.ne 3) (YSeries R)) +
          PowerSeries.X ^ 2 * PowerSeries.expand 3 (NeZero.ne 3) (YSeries R) ^ 2) := by
  have hsq : (PowerSeries.expand 9 (NeZero.ne 9) (DSeries R) +
      PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3) (YSeries R)) ^ 2 =
      PowerSeries.expand 9 (NeZero.ne 9) (DSeries R) ^ 2 +
        (2 : R) • (PowerSeries.X * PowerSeries.expand 9 (NeZero.ne 9) (DSeries R) *
          PowerSeries.expand 3 (NeZero.ne 3) (YSeries R)) +
        PowerSeries.X ^ 2 * PowerSeries.expand 3 (NeZero.ne 3) (YSeries R) ^ 2 := by
    rw [Algebra.smul_def, map_ofNat]
    ring
  have hD3 : PowerSeries.expand 3 (NeZero.ne 3) (DSeries R) = DSeries R ^ 3 := by
    rw [DSeries_eq_fUnit, ← expandUnits_val, map_mul, map_pow, map_inv, expandUnits_fUnit,
      expandUnits_fUnit, ← Units.val_pow_eq_pow_val]
    congr 1
    have h1 : fUnit R (3 * 1) (mul_ne_zero (NeZero.ne 3) one_ne_zero) =
        fUnit R 1 one_ne_zero ^ (1 * 3) := by
      simpa only [mul_comm 1 3, pow_one] using
        (fUnit_expand_prime (R := R) (by decide : Nat.Prime 3) one_ne_zero 1).symm
    have h2 : fUnit R (3 * 2) (mul_ne_zero (NeZero.ne 3) (NeZero.ne 2)) =
        fUnit R 2 (NeZero.ne 2) ^ (1 * 3) := by
      simpa only [mul_comm 2 3, pow_one] using
        (fUnit_expand_prime (R := R) (by decide : Nat.Prime 3) (NeZero.ne 2) 1).symm
    rw [h1, h2, one_mul, mul_pow, inv_pow, ← pow_mul, ← pow_mul, pow_mul _ 3 2, ← inv_pow]
  have hDmod : DSeries R = PowerSeries.expand 9 (NeZero.ne 9) (DSeries R) +
      PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3) (YSeries R) := by
    set Z : R⟦X⟧ := PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3) (YSeries R)
    have h3Z : (3 : ℕ) • Z = 0 := by
      rw [nsmul_eq_mul, ← map_natCast PowerSeries.C 3, CharP.cast_eq_zero R 3, map_zero, zero_mul]
    calc
      DSeries R = PowerSeries.expand 9 (NeZero.ne 9) (DSeries R) - (2 : ℕ) • Z :=
        DSeries_three_dissect R
      _ = PowerSeries.expand 9 (NeZero.ne 9) (DSeries R) - (2 : ℕ) • Z + (3 : ℕ) • Z := by
        rw [h3Z, add_zero]
      _ = PowerSeries.expand 9 (NeZero.ne 9) (DSeries R) + Z := by
        rw [show (3 : ℕ) • Z = (2 : ℕ) • Z + Z by rw [succ_nsmul], ← add_assoc, sub_add_cancel]
  rw [← hsq, hD3, ← hDmod]
  calc
    fSeries R 2 (NeZero.ne 2) * DSeries R ^ 3
      = (DSeries R * fSeries R 2 (NeZero.ne 2)) * DSeries R ^ 2 := by ring
    _ = fSeries R 1 one_ne_zero ^ 2 * DSeries R ^ 2 := by rw [DSeries_mul_f_two]

/-- Characteristic-$3$ $3$-dissection for $f_2 / f_1^2$ in unit-inverse form:
$f_2 f_1^{-2} = (D(X^9)^2 + 2 X D(X^9) Y(X^3) + X^2 Y(X^3)^2) D(X^3)^{-1}$. -/
theorem f2_div_f1_sq_three_dissect_mod_three {R : Type*} [CommRing R] [CharP R 3] :
    ((fUnit R 2 (NeZero.ne 2) * (fUnit R 1 one_ne_zero)⁻¹ ^ 2 : (R⟦X⟧)ˣ) : R⟦X⟧) =
      (PowerSeries.expand 9 (NeZero.ne 9) (DSeries R) ^ 2 +
        (2 : R) • (PowerSeries.X * PowerSeries.expand 9 (NeZero.ne 9) (DSeries R) *
          PowerSeries.expand 3 (NeZero.ne 3) (YSeries R)) +
        PowerSeries.X ^ 2 * PowerSeries.expand 3 (NeZero.ne 3) (YSeries R) ^ 2) *
        (((expandDUnit R 3 (NeZero.ne 3))⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) := by
  have hu : IsUnit ((fUnit R 1 one_ne_zero ^ 2 * expandDUnit R 3 (NeZero.ne 3) :
      (R⟦X⟧)ˣ) : R⟦X⟧) := Units.isUnit _
  refine hu.mul_right_cancel ?_
  have hlhs : (fUnit R 2 (NeZero.ne 2) * (fUnit R 1 one_ne_zero)⁻¹ ^ 2) *
      (fUnit R 1 one_ne_zero ^ 2 * expandDUnit R 3 (NeZero.ne 3)) =
      fUnit R 2 (NeZero.ne 2) * expandDUnit R 3 (NeZero.ne 3) := by
    rw [← mul_assoc, mul_assoc (fUnit R 2 (NeZero.ne 2)), inv_pow, inv_mul_cancel, mul_one]
  rw [← Units.val_mul, hlhs, Units.val_mul, fUnit_val, expandDUnit_val, mul_assoc,
    ← Units.val_mul, mul_comm (fUnit R 1 one_ne_zero ^ 2), ← mul_assoc, inv_mul_cancel,
    one_mul, Units.val_pow_eq_pow_val, fUnit_val, mul_comm _ (fSeries R 1 one_ne_zero ^ 2)]
  exact f2_div_f1_sq_three_dissect_mod_three_mul

/-- Denominator-cleared $3$-dissection for $f_2^2 / f_1 = \psi(X)$:
$f_2^2 f_3 f_9 f_{18} = f_1 (f_6 f_9^3 + X f_3 f_{18}^3)$. -/
theorem f2_sq_div_f1_three_dissect_mul (R : Type*) [CommRing R] :
    fSeries R 2 (NeZero.ne 2) ^ 2 * fSeries R 3 (NeZero.ne 3) *
        fSeries R 9 (NeZero.ne 9) * fSeries R 18 (NeZero.ne 18) =
      fSeries R 1 one_ne_zero *
        (fSeries R 6 (NeZero.ne 6) * fSeries R 9 (NeZero.ne 9) ^ 3 +
          PowerSeries.X * fSeries R 3 (NeZero.ne 3) * fSeries R 18 (NeZero.ne 18) ^ 3) := by
  have hpsi := PowerSeries.pentagonalSeries_mul_ramanujanPsi (R := R)
  have hdis := PowerSeries.ramanujanPsi_three_dissect R
  rw [fSeries_one]
  simp only [fSeries_def]
  calc
    PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) ^ 2 *
        PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.pentagonalSeries R) *
        PowerSeries.expand 9 (NeZero.ne 9) (PowerSeries.pentagonalSeries R) *
        PowerSeries.expand 18 (NeZero.ne 18) (PowerSeries.pentagonalSeries R)
      = PowerSeries.pentagonalSeries R *
          (PowerSeries.ramanujanPsi R *
            PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.pentagonalSeries R) *
            PowerSeries.expand 9 (NeZero.ne 9) (PowerSeries.pentagonalSeries R) *
            PowerSeries.expand 18 (NeZero.ne 18) (PowerSeries.pentagonalSeries R)) := by
          rw [← hpsi]; ring
    _ = PowerSeries.pentagonalSeries R *
          (PowerSeries.expand 6 (NeZero.ne 6) (PowerSeries.pentagonalSeries R) *
              PowerSeries.expand 9 (NeZero.ne 9) (PowerSeries.pentagonalSeries R) ^ 3 +
            PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.pentagonalSeries R) *
              PowerSeries.expand 18 (NeZero.ne 18) (PowerSeries.pentagonalSeries R) ^ 3) := by
          rw [hdis]

/-- Exact $3$-dissection for $f_2^2 / f_1$ in unit-inverse form:
$f_2^2 f_1^{-1} = f_6 f_9^2 f_3^{-1} f_{18}^{-1} + X f_{18}^2 f_9^{-1}$. -/
theorem f2_sq_div_f1_three_dissect (R : Type*) [CommRing R] :
    ((fUnit R 2 (NeZero.ne 2) ^ 2 * (fUnit R 1 one_ne_zero)⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) =
      ((fUnit R 6 (NeZero.ne 6) * fUnit R 9 (NeZero.ne 9) ^ 2 *
          (fUnit R 3 (NeZero.ne 3))⁻¹ * (fUnit R 18 (NeZero.ne 18))⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) +
        PowerSeries.X *
          ((fUnit R 18 (NeZero.ne 18) ^ 2 * (fUnit R 9 (NeZero.ne 9))⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) := by
  let u : (R⟦X⟧)ˣ :=
    fUnit R 1 one_ne_zero * fUnit R 3 (NeZero.ne 3) *
      fUnit R 9 (NeZero.ne 9) * fUnit R 18 (NeZero.ne 18)
  refine u.isUnit.mul_right_cancel ?_
  have hlhs : ((fUnit R 2 (NeZero.ne 2) ^ 2 * (fUnit R 1 one_ne_zero)⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) *
      (u : R⟦X⟧) =
      fSeries R 2 (NeZero.ne 2) ^ 2 * fSeries R 3 (NeZero.ne 3) *
        fSeries R 9 (NeZero.ne 9) * fSeries R 18 (NeZero.ne 18) := by
    rw [← Units.val_mul]
    have h : (fUnit R 2 (NeZero.ne 2) ^ 2 * (fUnit R 1 one_ne_zero)⁻¹) * u =
        fUnit R 2 (NeZero.ne 2) ^ 2 * fUnit R 3 (NeZero.ne 3) *
          fUnit R 9 (NeZero.ne 9) * fUnit R 18 (NeZero.ne 18) := by
      dsimp only [u]; group
    rw [h]; simp
  have ht1 : ((fUnit R 6 (NeZero.ne 6) * fUnit R 9 (NeZero.ne 9) ^ 2 *
        (fUnit R 3 (NeZero.ne 3))⁻¹ * (fUnit R 18 (NeZero.ne 18))⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) *
      (u : R⟦X⟧) =
      fSeries R 1 one_ne_zero *
        (fSeries R 6 (NeZero.ne 6) * fSeries R 9 (NeZero.ne 9) ^ 3) := by
    rw [← Units.val_mul]
    have h : (fUnit R 6 (NeZero.ne 6) * fUnit R 9 (NeZero.ne 9) ^ 2 *
          (fUnit R 3 (NeZero.ne 3))⁻¹ * (fUnit R 18 (NeZero.ne 18))⁻¹) * u =
        fUnit R 1 one_ne_zero * (fUnit R 6 (NeZero.ne 6) * fUnit R 9 (NeZero.ne 9) ^ 3) := by
      dsimp only [u]
      calc
        fUnit R 6 (NeZero.ne 6) * fUnit R 9 (NeZero.ne 9) ^ 2 *
            (fUnit R 3 (NeZero.ne 3))⁻¹ * (fUnit R 18 (NeZero.ne 18))⁻¹ *
            (fUnit R 1 one_ne_zero * fUnit R 3 (NeZero.ne 3) *
              fUnit R 9 (NeZero.ne 9) * fUnit R 18 (NeZero.ne 18))
          = fUnit R 1 one_ne_zero * fUnit R 6 (NeZero.ne 6) *
              (fUnit R 9 (NeZero.ne 9) ^ 2 * fUnit R 9 (NeZero.ne 9)) *
              ((fUnit R 3 (NeZero.ne 3))⁻¹ * fUnit R 3 (NeZero.ne 3)) *
              ((fUnit R 18 (NeZero.ne 18))⁻¹ * fUnit R 18 (NeZero.ne 18)) := by
              ac_rfl
        _ = fUnit R 1 one_ne_zero * (fUnit R 6 (NeZero.ne 6) * fUnit R 9 (NeZero.ne 9) ^ 3) := by
              rw [inv_mul_cancel, inv_mul_cancel, mul_one, mul_one, ← pow_succ, mul_assoc]
    rw [h]; simp
  have ht2 : ((fUnit R 18 (NeZero.ne 18) ^ 2 * (fUnit R 9 (NeZero.ne 9))⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) *
      (u : R⟦X⟧) =
      fSeries R 1 one_ne_zero *
        (fSeries R 3 (NeZero.ne 3) * fSeries R 18 (NeZero.ne 18) ^ 3) := by
    rw [← Units.val_mul]
    have h : (fUnit R 18 (NeZero.ne 18) ^ 2 * (fUnit R 9 (NeZero.ne 9))⁻¹) * u =
        fUnit R 1 one_ne_zero *
          (fUnit R 3 (NeZero.ne 3) * fUnit R 18 (NeZero.ne 18) ^ 3) := by
      dsimp only [u]
      calc
        fUnit R 18 (NeZero.ne 18) ^ 2 * (fUnit R 9 (NeZero.ne 9))⁻¹ *
            (fUnit R 1 one_ne_zero * fUnit R 3 (NeZero.ne 3) *
              fUnit R 9 (NeZero.ne 9) * fUnit R 18 (NeZero.ne 18))
          = fUnit R 1 one_ne_zero * fUnit R 3 (NeZero.ne 3) *
              (fUnit R 18 (NeZero.ne 18) ^ 2 * fUnit R 18 (NeZero.ne 18)) *
              ((fUnit R 9 (NeZero.ne 9))⁻¹ * fUnit R 9 (NeZero.ne 9)) := by
              ac_rfl
        _ = fUnit R 1 one_ne_zero *
              (fUnit R 3 (NeZero.ne 3) * fUnit R 18 (NeZero.ne 18) ^ 3) := by
              rw [inv_mul_cancel, mul_one, ← pow_succ, mul_assoc]
    rw [h]; simp
  rw [hlhs, add_mul, ht1, mul_assoc PowerSeries.X, ht2, f2_sq_div_f1_three_dissect_mul]
  ring

/-- Frobenius power identity for $f_a$ in characteristic $p$: $f_a^{b p} = f_{a p}^b$. -/
theorem frobenius_f_pow_mod_prime {R : Type*} [CommRing R] {p : ℕ} [CharP R p] (hp : p.Prime)
    {a : ℕ} (ha : 0 < a) (b : ℕ) :
    fSeries R a ha.ne' ^ (b * p) = fSeries R (a * p) (mul_ne_zero ha.ne' hp.ne_zero) ^ b := by
  simpa only [← fUnit_val, ← Units.val_pow_eq_pow_val] using
    congrArg (Units.val : (R⟦X⟧)ˣ → R⟦X⟧) (fUnit_expand_prime hp ha.ne' b)

/-- Coefficientwise congruence form of the Frobenius power identity over $\mathbb{Z}$:
for a prime $p$, $a > 0$, and $b, n \in \mathbb{N}$,
$[X^n] f_a^{b p} \equiv [X^n] f_{a p}^b \pmod{p}$. -/
theorem coeff_frobenius_f_pow_modEq {p : ℕ} (hp : p.Prime) {a : ℕ} (ha : 0 < a) (b n : ℕ) :
    PowerSeries.coeff n (fSeries ℤ a ha.ne' ^ (b * p)) ≡
      PowerSeries.coeff n (fSeries ℤ (a * p) (mul_ne_zero ha.ne' hp.ne_zero) ^ b) [ZMOD p] := by
  have hdvd := PowerSeries.C_prime_pow_dvd_pentagonalSeries_pow ℤ hp (k := 1) le_rfl ha.ne'
  simp only [pow_one, Nat.sub_self, pow_zero] at hdvd
  have hexp :
      PowerSeries.expand (p * a) (mul_ne_zero hp.ne_zero ha.ne')
          (PowerSeries.pentagonalSeries ℤ) =
        PowerSeries.expand (a * p) (mul_ne_zero ha.ne' hp.ne_zero)
          (PowerSeries.pentagonalSeries ℤ) := by
    ext m; simp [PowerSeries.coeff_expand, mul_comm p a]
  rw [hexp] at hdvd
  have hpow :
      PowerSeries.C (p : ℤ) ∣
        (PowerSeries.expand a ha.ne' (PowerSeries.pentagonalSeries ℤ) ^ p) ^ b -
          PowerSeries.expand (a * p) (mul_ne_zero ha.ne' hp.ne_zero)
            (PowerSeries.pentagonalSeries ℤ) ^ b :=
    dvd_trans hdvd (sub_dvd_pow_sub_pow _ _ b)
  rw [← pow_mul, mul_comm p b] at hpow
  have hcd := (PowerSeries.C_dvd_iff_forall_coeff_dvd _ _).mp hpow n
  rw [map_sub, ← fSeries_def, ← fSeries_def] at hcd
  exact (Int.modEq_iff_dvd.mpr hcd).symm

/-! ### Congruence Extraction Bridges -/

/-- Vanishing of the $n$-th coefficient of `oddColoredPartitionSeries (ZMod p) k` yields
$a_k(n) \equiv 0 \pmod{p}$. -/
theorem oddColoredPartitionCount_modEq_zero_of_coeff_zmod_eq_zero {p : ℕ} {k n : ℕ}
    (h : PowerSeries.coeff n (oddColoredPartitionSeries (ZMod p) k) = 0) :
    oddColoredPartitionCount k n ≡ 0 [MOD p] := by
  rw [coeff_oddColoredPartitionSeries, ZMod.natCast_eq_zero_iff] at h
  exact Nat.modEq_zero_iff_dvd.mpr h

/-- Equality of two coefficients of `oddColoredPartitionSeries (ZMod p) k` yields
$a_k(m) \equiv a_k(n) \pmod{p}$. -/
theorem oddColoredPartitionCount_modEq_of_coeff_zmod_eq {p : ℕ} {k m n : ℕ}
    (h : PowerSeries.coeff m (oddColoredPartitionSeries (ZMod p) k) =
      PowerSeries.coeff n (oddColoredPartitionSeries (ZMod p) k)) :
    oddColoredPartitionCount k m ≡ oddColoredPartitionCount k n [MOD p] := by
  rw [coeff_oddColoredPartitionSeries, coeff_oddColoredPartitionSeries] at h
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h

/-- Vanishing of the $(m, r)$-dissection of `oddColoredPartitionSeries (ZMod p) k` yields
$a_k(m n + r) \equiv 0 \pmod{p}$ for all $n$. -/
theorem oddColoredPartitionCount_modEq_zero_of_dissect_eq_zero {p : ℕ} {k m r : ℕ}
    (h : PowerSeries.dissect m r (oddColoredPartitionSeries (ZMod p) k) = 0) (n : ℕ) :
    oddColoredPartitionCount k (m * n + r) ≡ 0 [MOD p] := by
  refine oddColoredPartitionCount_modEq_zero_of_coeff_zmod_eq_zero ?_
  rw [← PowerSeries.coeff_dissect, h, map_zero]

/-- Equality of two dissections of `oddColoredPartitionSeries (ZMod p) k` yields
$a_k(m_1 n + r_1) \equiv a_k(m_2 n + r_2) \pmod{p}$ for all $n$. -/
theorem oddColoredPartitionCount_modEq_of_dissect_eq {p : ℕ} {k m₁ r₁ m₂ r₂ : ℕ}
    (h : PowerSeries.dissect m₁ r₁ (oddColoredPartitionSeries (ZMod p) k) =
      PowerSeries.dissect m₂ r₂ (oddColoredPartitionSeries (ZMod p) k)) (n : ℕ) :
    oddColoredPartitionCount k (m₁ * n + r₁) ≡
      oddColoredPartitionCount k (m₂ * n + r₂) [MOD p] := by
  refine oddColoredPartitionCount_modEq_of_coeff_zmod_eq ?_
  rw [← PowerSeries.coeff_dissect, ← PowerSeries.coeff_dissect, h]

/-- Propagation of vanishing modulo $p$ along prime-power color shifts: if $p$ is prime,
$k \ge 1$, $r < p^m$, and $\mathrm{dissect}_{p^m, r}(\sum_n a_k(n) X^n) = 0$ in
$(\mathbb{Z}/p\mathbb{Z})\llbracket X \rrbracket$, then
$a_{k + j p^m}(p^m n + r) \equiv 0 \pmod{p}$ for all $j, n \in \mathbb{N}$. -/
theorem oddColoredPartitionCount_add_mul_prime_pow_modEq_zero {p : ℕ} (hp : p.Prime)
    {k m r : ℕ} (hk : 1 ≤ k) (hr : r < p ^ m)
    (h : PowerSeries.dissect (p ^ m) r (oddColoredPartitionSeries (ZMod p) k) = 0)
    (j n : ℕ) :
    oddColoredPartitionCount (k + j * p ^ m) (p ^ m * n + r) ≡ 0 [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  refine oddColoredPartitionCount_modEq_zero_of_dissect_eq_zero ?_ n
  rw [oddColoredPartitionSeries_add_mul_prime_pow hp hk j m,
    PowerSeries.dissect_expand_mul (pow_ne_zero m hp.ne_zero) hr, h, mul_zero]

/-- Propagation of vanishing modulo $p$ along prime color shifts: if $p$ is prime, $k \ge 1$,
$r < p$, and $a_k(p n + r) \equiv 0 \pmod{p}$ for all $n$, then
$a_{k + j p}(p n + r) \equiv 0 \pmod{p}$ for all $j, n \in \mathbb{N}$. -/
theorem oddColoredPartitionCount_add_mul_prime_modEq_zero {p : ℕ} (hp : p.Prime)
    {k r : ℕ} (hk : 1 ≤ k) (hr : r < p)
    (h : ∀ n : ℕ, oddColoredPartitionCount k (p * n + r) ≡ 0 [MOD p]) (j n : ℕ) :
    oddColoredPartitionCount (k + j * p) (p * n + r) ≡ 0 [MOD p] := by
  have hdis : PowerSeries.dissect p r (oddColoredPartitionSeries (ZMod p) k) = 0 := by
    ext m
    rw [PowerSeries.coeff_dissect, map_zero, coeff_oddColoredPartitionSeries]
    exact (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.modEq_zero_iff_dvd.mp (h m))
  simpa only [pow_one] using
    oddColoredPartitionCount_add_mul_prime_pow_modEq_zero (m := 1) hp hk
      (by rw [pow_one]; exact hr) (by rw [pow_one]; exact hdis) j n

end Papers.arxiv_2510_01572
