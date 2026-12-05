module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. David Christopher and M. Davamani Christober, "On asymptotic formula of the partition function
p_A(n)", arXiv:2509.17193 (v1; originally INTEGERS, Vol. 14 (2014) #A2),
https://arxiv.org/abs/2509.17193. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Enumerative.QuasiPolynomial
public import PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Foundations for Restricted Partition Asymptotics

Foundational definitions and structural lemmas for the restricted partition function $p_A(n)$,
counting integer partitions of $n$ whose parts lie in a set $A \subseteq \mathbb{N}$:

- **Restricted partition count `partCount`**: defined via `Nat.Partition.restricted` without
  requiring a `[DecidablePred]` argument on callers, bridged to
  `Combinatorics.weightedPartitionCountOn`.
- **Generating functions**: formal power series identity
  $(\sum_{n \ge 0} p_A(n) X^n) \prod_{a \in A} (1 - X^a) = 1$ over any commutative ring $R$, and
  real analytic generating function identities on $|x| < 1$ via
  `PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic`.
- **GCD scaling**: quotient-set scaling `divSet`, the divisibility reduction
  `partCount_eq_div_of_dvd`, its specialization `partCount_eq_div_gcd` to $d = \gcd(A)$, and
  finite-set GCD helper lemmas `card_image_div_gcd`, `pos_of_mem_image_div_gcd`, and
  `gcd_image_div_gcd_eq_one`.
- **Additive recurrence**: the explicit bijection `partWithPartEquiv` removing/inserting a part
  $a \in A$, the recurrence $p_A(n) = p_A(n - a) + p_{A \setminus \{a\}}(n)$
  (`partCount_recurrence`), and its iterated telescoping sum (`partCount_sub_mul_eq_sum`).
- **Quasi-polynomials**: the residue-indexed quasi-polynomial predicate
  `IsPaperQuasiPolynomialOfPeriod` / `IsPaperQuasiPolynomial` and its equivalence
  `isPaperQuasiPolynomialOfPeriod_iff_isQuasiPolynomialOfPeriod` with `IsQuasiPolynomialOfPeriod`
  over fields of characteristic zero.
- **Concrete evaluations**: sanity values for $A = \{2, 3\}$ at $n = 6, 5, 1$.

## Main declarations

- `partCount`, `partCount_def`, `partCount_zero`, `partCount_empty`, `partCount_congr_pos`,
  `partCount_eq_card_restricted`, `partCount_singleton`, `partCount_eq_weightedPartitionCountOn`.
- `powerSeries_partCount_mul_prod`, `summable_partCount_mul_pow`,
  `tsum_partCount_mul_pow_eq_tprod`, `tsum_partCount_mul_pow_eq_prod`.
- `divSet`, `divSet_def`, `mem_divSet`, `partCount_eq_div_of_dvd`, `partCount_eq_div_gcd`,
  `card_image_div_gcd`, `pos_of_mem_image_div_gcd`, `gcd_image_div_gcd_eq_one`.
- `partWithPartEquiv`, `partWithPartEquiv_apply_parts`, `partWithPartEquiv_symm_apply_parts`,
  `partCount_recurrence`, `partCount_sub_mul_eq_sum`.
- `IsPaperQuasiPolynomialOfPeriod`, `isPaperQuasiPolynomialOfPeriod_def`,
  `IsPaperQuasiPolynomial`, `isPaperQuasiPolynomial_def`,
  `isPaperQuasiPolynomialOfPeriod_iff_isQuasiPolynomialOfPeriod`.
- `partCount_pair_two_three_six`, `partCount_pair_two_three_five`, `partCount_pair_two_three_one`.

## Source correspondence

Source paper: `arXiv:2509.17193v1` (`p_A_n_.tex`):
- Introduction, restricted partition count $p_A(n)$ (lines 88–89): `partCount` and basic API.
- `\label{eqn1}` (lines 89–93): `powerSeries_partCount_mul_prod`, `summable_partCount_mul_pow`,
  `tsum_partCount_mul_pow_eq_tprod`, `tsum_partCount_mul_pow_eq_prod`.
- Introduction, GCD scaling identity (lines 94–100): `divSet`, `partCount_eq_div_of_dvd`,
  `partCount_eq_div_gcd`, `card_image_div_gcd`, `pos_of_mem_image_div_gcd`,
  `gcd_image_div_gcd_eq_one`.
- Section 1, Definition 1.0.1 (lines 117–119): `IsPaperQuasiPolynomialOfPeriod`,
  `IsPaperQuasiPolynomial`, `isPaperQuasiPolynomialOfPeriod_iff_isQuasiPolynomialOfPeriod`.
- Section 2.1, `\label{lemma}` (lines 128–145): `partWithPartEquiv`, `partCount_recurrence`,
  `partCount_sub_mul_eq_sum`.
-/

public section

namespace Papers.arxiv_2509_17193

open scoped Finset BigOperators Polynomial PowerSeries PowerSeries.WithPiTopology

/-! ### Restricted partition count `partCount` -/

/-- The restricted partition count $p_A(n)$, defined as the number of partitions of $n$ whose parts
all belong to $A \subseteq \mathbb{N}$ (using classical decidability so callers need not supply a
`[DecidablePred]` instance). -/
@[expose] noncomputable def partCount (A : Set ℕ) (n : ℕ) : ℕ := by
  classical exact #(Nat.Partition.restricted n (· ∈ A))

/-- Definitional unfolding of `partCount`. -/
theorem partCount_def (A : Set ℕ) (n : ℕ) :
    partCount A n = by classical exact #(Nat.Partition.restricted n (· ∈ A)) := rfl

/-- When membership in `A` is decidable, `partCount A n` equals `#(Nat.Partition.restricted n
(· ∈ A))`. -/
theorem partCount_eq_card_restricted (A : Set ℕ) [DecidablePred (· ∈ A)] (n : ℕ) :
    partCount A n = #(Nat.Partition.restricted n (· ∈ A)) := by
  rw [partCount_def]
  congr 1
  ext p
  simp [Nat.Partition.restricted]

/-- At `n = 0`, `partCount A 0 = 1` for every set `A : Set ℕ`. -/
@[simp, grind =]
theorem partCount_zero (A : Set ℕ) : partCount A 0 = 1 := by
  classical
  rw [partCount_eq_card_restricted]
  have h : Nat.Partition.restricted 0 (· ∈ A) = Finset.univ := by
    ext p
    simp [Nat.Partition.restricted]
  rw [h, Finset.card_univ, Fintype.card_unique]

/-- For the empty set of allowed parts, `partCount ∅ n` is `1` at `n = 0` and `0` otherwise. -/
@[simp, grind =]
theorem partCount_empty (n : ℕ) : partCount ∅ n = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ k =>
    classical
    rw [partCount_eq_card_restricted, ite_eq_right (Nat.succ_ne_zero k), Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro p hp
    simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_empty_iff_false] at hp
    have hne : p.parts ≠ 0 := fun h0 ↦ by
      have hs := p.parts_sum
      rw [h0, Multiset.sum_zero] at hs
      omega
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
    exact hp x hx

/-- `partCount A n` depends only on the positive elements of `A` (since every part of a partition
is positive). -/
theorem partCount_congr_pos {A B : Set ℕ} (h : ∀ a : ℕ, 0 < a → (a ∈ A ↔ a ∈ B)) (n : ℕ) :
    partCount A n = partCount B n := by
  classical
  rw [partCount_eq_card_restricted, partCount_eq_card_restricted]
  congr 1
  ext p
  simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hp x hx ↦ (h x (p.parts_pos hx)).mp (hp x hx),
    fun hp x hx ↦ (h x (p.parts_pos hx)).mpr (hp x hx)⟩

/-- Bridge between `partCount A n` and `Combinatorics.weightedPartitionCountOn A (fun _ ↦ 1) n`. -/
theorem partCount_eq_weightedPartitionCountOn (A : Set ℕ) (n : ℕ) :
    partCount A n = Combinatorics.weightedPartitionCountOn A (fun _ ↦ 1) n := by
  classical
  refine Nat.cast_injective (R := ℤ) ?_
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have h1 := Nat.Partition.hasProd_powerSeriesMk_card_restricted ℤ (· ∈ A)
  have h2 := PowerSeries.hasProd_weightedPartitionSeries (R := ℤ) (A.indicator (fun _ ↦ 1))
  have hterm :
      (fun i : ℕ ↦
        if i + 1 ∈ A then ∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * j) else 1) =
      (fun m : ℕ ↦
        (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ ^
            (A.indicator (fun _ ↦ 1) (m + 1)) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)) := by
    ext1 m
    by_cases hm : m + 1 ∈ A
    · rw [ite_eq_left hm, Set.indicator_of_mem hm, pow_one]
      have hmul : (∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((m + 1) * j)) *
          ((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) = 1 := by
        rw [PowerSeries.val_oneSubXPowUnit]
        simp_rw [pow_mul]
        exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
      calc (∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((m + 1) * j))
          = (∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((m + 1) * j)) *
              (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) *
                (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ : (ℤ⟦X⟧)ˣ) :
                  ℤ⟦X⟧)) := by
              rw [Units.mul_inv, mul_one]
        _ = (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) := by
              rw [← mul_assoc, hmul, one_mul]
    · rw [ite_eq_right hm, Set.indicator_of_notMem hm, pow_zero, Units.val_one]
  rw [hterm] at h1
  have hser := h1.unique h2
  have hcoeff := congrArg (PowerSeries.coeff n) hser
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_weightedPartitionSeries] at hcoeff
  rw [partCount_eq_card_restricted, Combinatorics.weightedPartitionCountOn_def]
  exact hcoeff

/-- For a single positive part size `a`, `partCount {a} n` is `1` if `a ∣ n` and `0` otherwise. -/
theorem partCount_singleton {a : ℕ} (ha : 0 < a) (n : ℕ) :
    partCount {a} n = if a ∣ n then 1 else 0 := by
  rw [partCount_eq_weightedPartitionCountOn, Combinatorics.weightedPartitionCountOn_def]
  have hcongr : Combinatorics.weightedPartitionCount (({a} : Set ℕ).indicator (fun _ ↦ 1)) n =
      Combinatorics.weightedPartitionCount (fun k ↦ if k = a then 1 else 0) n :=
    Combinatorics.weightedPartitionCount_congr fun m _ _ ↦ by
      by_cases hm : m = a
      · subst hm; simp
      · simp [Set.indicator_of_notMem, hm]
  rw [hcongr]
  exact Combinatorics.weightedPartitionCount_single_eq_ite_dvd ha n

/-! ### Generating functions (formal and real analytic) -/

/-- Formal generating-function identity over any commutative ring `R`: for a finite set `A` of
positive integers, $(\sum_{n \ge 0} p_A(n) X^n) \prod_{a \in A} (1 - X^a) = 1$ in `R⟦X⟧`. -/
theorem powerSeries_partCount_mul_prod {R : Type*} [CommRing R] (A : Finset ℕ)
    (hpos : ∀ a ∈ A, 0 < a) :
    PowerSeries.mk (fun n ↦ (partCount (A : Set ℕ) n : R)) *
      ∏ a ∈ A, (1 - PowerSeries.X ^ a) = 1 := by
  let S : Set ℕ := (A : Set ℕ)
  have hser : PowerSeries.mk (fun n ↦ (partCount S n : R)) =
      PowerSeries.weightedPartitionSeries R (S.indicator (fun _ ↦ 1)) := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_weightedPartitionSeries,
      partCount_eq_weightedPartitionCountOn, Combinatorics.weightedPartitionCountOn_def]
  rw [hser]
  let N : ℕ := A.sup id
  have hprod_eq : PowerSeries.weightedPartitionSeries R (S.indicator (fun _ ↦ 1)) =
      ∏ m ∈ Finset.range N,
        (((PowerSeries.oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ ^
            (S.indicator (fun _ ↦ 1) (m + 1)) : (R⟦X⟧)ˣ) : R⟦X⟧) := by
    ext n
    rw [PowerSeries.coeff_weightedPartitionSeries_eq_coeff_prod _ (Nat.le_max_left n N)]
    have hsplit :
        (∏ m ∈ Finset.range (max n N),
          (((PowerSeries.oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ ^
              (S.indicator (fun _ ↦ 1) (m + 1)) : (R⟦X⟧)ˣ) : R⟦X⟧)) =
        ∏ m ∈ Finset.range N,
          (((PowerSeries.oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ ^
              (S.indicator (fun _ ↦ 1) (m + 1)) : (R⟦X⟧)ˣ) : R⟦X⟧) := by
      symm
      refine Finset.prod_subset (Finset.range_mono (Nat.le_max_right n N)) fun m hm hnot ↦ ?_
      rw [Finset.mem_range] at hm hnot
      have hmA : m + 1 ∉ A := fun hmem ↦ by
        have hle : m + 1 ≤ N := Finset.le_sup (f := id) hmem
        omega
      rw [Set.indicator_of_notMem hmA, pow_zero, Units.val_one]
    rw [hsplit]
  rw [hprod_eq]
  have hA_sub : A.image (· - 1) ⊆ Finset.range N := by
    intro k hk
    rw [Finset.mem_image] at hk
    obtain ⟨a, haA, rfl⟩ := hk
    have ha_pos : 0 < a := hpos a haA
    have ha_le : a ≤ N := Finset.le_sup (f := id) haA
    rw [Finset.mem_range]
    omega
  have hrange_eq :
      (∏ m ∈ Finset.range N,
        (((PowerSeries.oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ ^
            (S.indicator (fun _ ↦ 1) (m + 1)) : (R⟦X⟧)ˣ) : R⟦X⟧)) =
      ∏ m ∈ A.image (· - 1),
        (((PowerSeries.oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) := by
    symm
    rw [← Finset.prod_subset hA_sub]
    · refine Finset.prod_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_image] at hm
      obtain ⟨a, haA, rfl⟩ := hm
      have ha1 : a - 1 + 1 = a := Nat.sub_add_cancel (hpos a haA)
      have hmem : a - 1 + 1 ∈ S := by simpa [S, ha1] using haA
      rw [Set.indicator_of_mem hmem, pow_one]
    · intro m _ hmnot
      have hnotS : m + 1 ∉ S := fun hmS ↦ hmnot <| Finset.mem_image.mpr ⟨m + 1, hmS, by omega⟩
      rw [Set.indicator_of_notMem hnotS, pow_zero, Units.val_one]
  have hprod_A :
      (∏ a ∈ A, (1 - (PowerSeries.X : R⟦X⟧) ^ a)) =
        ∏ m ∈ A.image (· - 1), (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1)) := by
    symm
    rw [Finset.prod_image]
    · refine Finset.prod_congr rfl fun a ha ↦ ?_
      rw [Nat.sub_add_cancel (hpos a ha)]
    · intro a ha b hb hab
      dsimp only at hab
      have ha' := hpos a ha
      have hb' := hpos b hb
      omega
  rw [hrange_eq, hprod_A, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun m _ ↦ ?_
  rw [← PowerSeries.val_oneSubXPowUnit (R := R) (m + 1) m.succ_ne_zero, Units.inv_mul]

/-- Real summability of $\sum_{n = 0}^\infty p_A(n) x^n$ on $|x| < 1$ for any set `A : Set ℕ`. -/
theorem summable_partCount_mul_pow (A : Set ℕ) {x : ℝ} (hx : |x| < 1) :
    Summable fun n : ℕ ↦ (partCount A n : ℝ) * x ^ n := by
  have h : (fun n : ℕ ↦ (partCount A n : ℝ) * x ^ n) =
      (fun n : ℕ ↦
        (Combinatorics.weightedPartitionCount (A.indicator (fun _ ↦ 1)) n : ℝ) * x ^ n) := by
    ext n
    rw [partCount_eq_weightedPartitionCountOn, Combinatorics.weightedPartitionCountOn_def]
  rw [h]
  exact Combinatorics.summable_real_weightedPartitionCount_mul_pow
    (Combinatorics.hasPolyWeightGrowth_indicator A Combinatorics.hasPolyWeightGrowth_const_one) hx

/-- Real analytic infinite-product generating function on $|x| < 1$ for any set `A` of positive
integers: $\sum_{n = 0}^\infty p_A(n) x^n = \prod_{a \in A} \frac{1}{1 - x^a}$. -/
theorem tsum_partCount_mul_pow_eq_tprod {A : Set ℕ} (hpos : ∀ a ∈ A, 0 < a) {x : ℝ}
    (hx : |x| < 1) :
    (∑' n : ℕ, (partCount A n : ℝ) * x ^ n) = ∏' a : A, 1 / (1 - x ^ (a : ℕ)) := by
  simp_rw [partCount_eq_weightedPartitionCountOn]
  rw [Combinatorics.tsum_real_weightedPartitionCountOn_eq_tprod
    (fun k hk ↦ hpos k hk) Combinatorics.hasPolyWeightGrowth_const_one hx]
  refine tprod_congr fun a ↦ ?_
  simp only [pow_one, one_div]

/-- Real analytic finite-product generating function on $|x| < 1$ for any finite set `A` of
positive integers: $\sum_{n = 0}^\infty p_A(n) x^n = \prod_{a \in A} \frac{1}{1 - x^a}$. -/
theorem tsum_partCount_mul_pow_eq_prod {A : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a) {x : ℝ}
    (hx : |x| < 1) :
    (∑' n : ℕ, (partCount (A : Set ℕ) n : ℝ) * x ^ n) = ∏ a ∈ A, 1 / (1 - x ^ a) := by
  rw [tsum_partCount_mul_pow_eq_tprod (fun a ha ↦ hpos a ha) hx, tprod_fintype]
  exact Finset.prod_coe_sort A (fun a ↦ 1 / (1 - x ^ a))

/-! ### GCD scaling identity -/

/-- The quotient set $A / d = \{a / d : a \in A\}$ obtained by dividing each element of $A$ by
$d$. -/
@[expose] def divSet (A : Set ℕ) (d : ℕ) : Set ℕ := (fun a ↦ a / d) '' A

/-- Definitional unfolding of `divSet`. -/
theorem divSet_def (A : Set ℕ) (d : ℕ) : divSet A d = (fun a ↦ a / d) '' A := rfl

/-- Membership characterization for `divSet`. -/
@[simp, grind =]
theorem mem_divSet {A : Set ℕ} {d x : ℕ} : x ∈ divSet A d ↔ ∃ a ∈ A, a / d = x := Iff.rfl

/-- Divisibility scaling identity for `partCount`: if every element of `A` is positive and
divisible by `d > 0`, then $p_A(n) = p_{A / d}(n / d)$ when $d \mid n$ and $0$ otherwise. -/
theorem partCount_eq_div_of_dvd {A : Set ℕ} {d : ℕ} (hd : 0 < d) (hpos : ∀ a ∈ A, 0 < a)
    (hdvd : ∀ a ∈ A, d ∣ a) (n : ℕ) :
    partCount A n = if d ∣ n then partCount (divSet A d) (n / d) else 0 := by
  classical
  rw [partCount_eq_card_restricted]
  by_cases hdn : d ∣ n
  · rw [ite_eq_left hdn, partCount_eq_card_restricted]
    refine Finset.card_bij
      (fun (p : n.Partition) hp ↦
        ({ parts := p.parts.map (· / d)
           parts_pos := fun {i} hi ↦ by
             rw [Multiset.mem_map] at hi
             obtain ⟨a, ha, rfl⟩ := hi
             have haA : a ∈ A := (Finset.mem_filter.mp hp).2 a ha
             exact Nat.div_pos (Nat.le_of_dvd (hpos a haA) (hdvd a haA)) hd
           parts_sum := by
             have hsum : d * (p.parts.map (· / d)).sum = n := by
               calc d * (p.parts.map (· / d)).sum
                   = (p.parts.map fun a ↦ d * (a / d)).sum := by
                       rw [← Multiset.sum_map_mul_left]
                 _ = p.parts.sum := by
                       congr 1
                       refine (Multiset.map_congr rfl fun a ha ↦ ?_).trans (Multiset.map_id p.parts)
                       have haA : a ∈ A := (Finset.mem_filter.mp hp).2 a ha
                       exact Nat.mul_div_cancel' (hdvd a haA)
                 _ = n := p.parts_sum
             exact Nat.eq_of_mul_eq_mul_left hd (hsum.trans (Nat.mul_div_cancel' hdn).symm) } :
          (n / d).Partition))
      ?_ ?_ ?_
    · intro p hp
      simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      intro x hx
      rw [Multiset.mem_map] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      exact ⟨a, hp a ha, rfl⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have hparts : p₁.parts.map (· / d) = p₂.parts.map (· / d) := congrArg Nat.Partition.parts heq
      have hmul := congrArg (Multiset.map (d * ·)) hparts
      simp only [Multiset.map_map, Function.comp_apply] at hmul
      have h1 : p₁.parts.map (fun a ↦ d * (a / d)) = p₁.parts :=
        (Multiset.map_congr rfl fun a ha ↦
          Nat.mul_div_cancel' (hdvd a ((Finset.mem_filter.mp hp₁).2 a ha))).trans
            (Multiset.map_id p₁.parts)
      have h2 : p₂.parts.map (fun a ↦ d * (a / d)) = p₂.parts :=
        (Multiset.map_congr rfl fun a ha ↦
          Nat.mul_div_cancel' (hdvd a ((Finset.mem_filter.mp hp₂).2 a ha))).trans
            (Multiset.map_id p₂.parts)
      rw [h1, h2] at hmul
      exact Nat.Partition.ext hmul
    · intro q hq
      simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      let p : n.Partition :=
        { parts := q.parts.map (d * ·)
          parts_pos := fun {i} hi ↦ by
            rw [Multiset.mem_map] at hi
            obtain ⟨b, hb, rfl⟩ := hi
            exact Nat.mul_pos hd (q.parts_pos hb)
          parts_sum := by
            rw [show (q.parts.map (d * ·)).sum = d * q.parts.sum by
              simpa using (Multiset.sum_map_mul_left (s := q.parts) (f := id) (a := d)),
              q.parts_sum, Nat.mul_div_cancel' hdn] }
      have hp : p ∈ Nat.Partition.restricted n (· ∈ A) := by
        simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
        intro x hx
        rw [Multiset.mem_map] at hx
        obtain ⟨b, hb, rfl⟩ := hx
        obtain ⟨a, haA, rfl⟩ := hq b hb
        rwa [Nat.mul_div_cancel' (hdvd a haA)]
      refine ⟨p, hp, Nat.Partition.ext ?_⟩
      change (q.parts.map (d * ·)).map (· / d) = q.parts
      rw [Multiset.map_map]
      exact (Multiset.map_congr rfl fun b _ ↦ Nat.mul_div_cancel_left b hd).trans
        (Multiset.map_id q.parts)
  · rw [ite_eq_right hdn, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    apply hdn
    rw [← p.parts_sum]
    exact Multiset.dvd_sum fun a ha ↦ hdvd a (hp a ha)

/-- Dividing every element of a finite set `A : Finset ℕ` by `A.gcd id` preserves cardinality. -/
theorem card_image_div_gcd (A : Finset ℕ) :
    #(A.image (· / A.gcd id)) = #A := by
  refine Finset.card_image_of_injOn fun a ha b hb hab ↦ ?_
  have hd_a : A.gcd id ∣ a := Finset.gcd_dvd ha
  have hd_b : A.gcd id ∣ b := Finset.gcd_dvd hb
  have h1 : A.gcd id * (a / A.gcd id) = a := Nat.mul_div_cancel' hd_a
  have h2 : A.gcd id * (b / A.gcd id) = b := Nat.mul_div_cancel' hd_b
  rw [← h1, ← h2, hab]

/-- Every element of `A.image (· / A.gcd id)` is positive when `A` is a finite set of positive
integers. -/
theorem pos_of_mem_image_div_gcd {A : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a) {b : ℕ}
    (hb : b ∈ A.image (· / A.gcd id)) : 0 < b := by
  rw [Finset.mem_image] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  have hd_dvd : A.gcd id ∣ a := Finset.gcd_dvd ha
  have ha_pos : 0 < a := hpos a ha
  have hd_pos : 0 < A.gcd id := Nat.pos_of_dvd_of_pos hd_dvd ha_pos
  exact Nat.div_pos (Nat.le_of_dvd ha_pos hd_dvd) hd_pos

/-- Dividing a nonempty finite set `A` of positive integers by `A.gcd id` produces a finite set
whose GCD equals `1`. -/
theorem gcd_image_div_gcd_eq_one {A : Finset ℕ} (hA : A.Nonempty) (hpos : ∀ a ∈ A, 0 < a) :
    (A.image (· / A.gcd id)).gcd id = 1 := by
  set d := A.gcd id
  obtain ⟨a₀, ha₀⟩ := hA
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Finset.gcd_dvd ha₀) (hpos a₀ ha₀)
  set g := (A.image (· / d)).gcd id
  have hdg_dvd : d * g ∣ d := by
    refine Finset.dvd_gcd fun a ha ↦ ?_
    have hda : d ∣ a := Finset.gcd_dvd ha
    have hga : g ∣ a / d := Finset.gcd_dvd (Finset.mem_image_of_mem (· / d) ha)
    obtain ⟨k, hk⟩ := hga
    exact ⟨k, by rw [id_eq, mul_assoc, ← hk, Nat.mul_div_cancel' hda]⟩
  have hg_dvd_one : g ∣ 1 := by
    obtain ⟨k, hk⟩ := hdg_dvd
    have h1 : d * 1 = d * (g * k) := by rw [mul_one, ← mul_assoc]; exact hk
    exact ⟨k, Nat.eq_of_mul_eq_mul_left hd_pos h1⟩
  exact Nat.dvd_one.mp hg_dvd_one

/-- GCD scaling identity specialized to `d = A.gcd id` for a nonempty finite set `A` of positive
integers. -/
theorem partCount_eq_div_gcd {A : Finset ℕ} (hA : A.Nonempty) (hpos : ∀ a ∈ A, 0 < a) (n : ℕ) :
    partCount (A : Set ℕ) n =
      if A.gcd id ∣ n then
        partCount ((A.image (· / A.gcd id) : Finset ℕ) : Set ℕ) (n / A.gcd id)
      else 0 := by
  obtain ⟨a₀, ha₀⟩ := hA
  have hd_pos : 0 < A.gcd id := Nat.pos_of_dvd_of_pos (Finset.gcd_dvd ha₀) (hpos a₀ ha₀)
  have hset : divSet (A : Set ℕ) (A.gcd id) = ((A.image (· / A.gcd id) : Finset ℕ) : Set ℕ) := by
    ext x
    simp [divSet]
  rw [partCount_eq_div_of_dvd hd_pos (fun a ha ↦ hpos a ha) (fun a ha ↦ Finset.gcd_dvd ha) n, hset]

/-! ### Additive recurrence relation -/

/-- Explicit bijection between partitions of `n` with parts in `A` containing at least one part `a`
and partitions of `n - a` with parts in `A`, given by erasing/inserting one occurrence of `a`. -/
def partWithPartEquiv {A : Set ℕ} {a n : ℕ} (haA : a ∈ A) (ha : 0 < a) (han : a ≤ n) :
    {p : n.Partition // (∀ x ∈ p.parts, x ∈ A) ∧ a ∈ p.parts} ≃
      {q : (n - a).Partition // ∀ x ∈ q.parts, x ∈ A} where
  toFun p :=
    ⟨Nat.Partition.partitionWithPartEquiv ha han ⟨p.1, p.2.2⟩, fun x hx ↦
      p.2.1 x (Multiset.erase_subset a p.1.parts hx)⟩
  invFun q :=
    ⟨((Nat.Partition.partitionWithPartEquiv ha han).symm q.1).1,
      ⟨fun x hx ↦ by
        rw [Nat.Partition.partitionWithPartEquiv_symm_apply_parts] at hx
        rcases Multiset.mem_cons.mp hx with rfl | hxq
        · exact haA
        · exact q.2 x hxq,
       ((Nat.Partition.partitionWithPartEquiv ha han).symm q.1).2⟩⟩
  left_inv p := Subtype.ext <| Nat.Partition.ext <| by
    rw [Nat.Partition.partitionWithPartEquiv_symm_apply_parts,
      Nat.Partition.partitionWithPartEquiv_apply_parts, Multiset.cons_erase p.2.2]
  right_inv q := Subtype.ext <| Nat.Partition.ext <| by
    rw [Nat.Partition.partitionWithPartEquiv_apply_parts,
      Nat.Partition.partitionWithPartEquiv_symm_apply_parts, Multiset.erase_cons_head]

/-- The parts of `partWithPartEquiv haA ha han p` are `p.1.parts.erase a`. -/
@[simp]
theorem partWithPartEquiv_apply_parts {A : Set ℕ} {a n : ℕ} (haA : a ∈ A) (ha : 0 < a)
    (han : a ≤ n) (p : {p : n.Partition // (∀ x ∈ p.parts, x ∈ A) ∧ a ∈ p.parts}) :
    (partWithPartEquiv haA ha han p).1.parts = p.1.parts.erase a :=
  Nat.Partition.partitionWithPartEquiv_apply_parts ha han ⟨p.1, p.2.2⟩

/-- The parts of `(partWithPartEquiv haA ha han).symm q` are `a ::ₘ q.1.parts`. -/
@[simp]
theorem partWithPartEquiv_symm_apply_parts {A : Set ℕ} {a n : ℕ} (haA : a ∈ A) (ha : 0 < a)
    (han : a ≤ n) (q : {q : (n - a).Partition // ∀ x ∈ q.parts, x ∈ A}) :
    ((partWithPartEquiv haA ha han).symm q).1.parts = a ::ₘ q.1.parts :=
  Nat.Partition.partitionWithPartEquiv_symm_apply_parts ha han q.1

/-- Additive recurrence relation for restricted partitions: for `a ∈ A` with `0 < a ≤ n`,
$p_A(n) = p_A(n - a) + p_{A \setminus \{a\}}(n)$. -/
theorem partCount_recurrence {A : Set ℕ} {a n : ℕ} (haA : a ∈ A) (ha : 0 < a) (han : a ≤ n) :
    partCount A n = partCount A (n - a) + partCount (A \ {a}) n := by
  classical
  rw [partCount_eq_card_restricted, partCount_eq_card_restricted, partCount_eq_card_restricted]
  have hsplit := (Finset.card_filter_add_card_filter_not
    (s := Nat.Partition.restricted n (· ∈ A)) (p := fun p : n.Partition ↦ a ∈ p.parts)).symm
  rw [hsplit]
  congr 1
  · have h1 :
        #{p ∈ Nat.Partition.restricted n (· ∈ A) | a ∈ p.parts} =
          Fintype.card {p : n.Partition // (∀ x ∈ p.parts, x ∈ A) ∧ a ∈ p.parts} := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun p ↦ ⟨p.1, (Finset.mem_filter.mp (Finset.mem_filter.mp p.2).1).2,
            (Finset.mem_filter.mp p.2).2⟩
          invFun := fun p ↦ ⟨p.1, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ p.1, p.2.1⟩, p.2.2⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    have h2 :
        #(Nat.Partition.restricted (n - a) (· ∈ A)) =
          Fintype.card {q : (n - a).Partition // ∀ x ∈ q.parts, x ∈ A} := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun q ↦ ⟨q.1, (Finset.mem_filter.mp q.2).2⟩
          invFun := fun q ↦ ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ q.1, q.2⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [h1, h2]
    exact Fintype.card_congr (partWithPartEquiv haA ha han)
  · congr 1
    ext p
    simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hp, hna⟩ x hx ↦ ⟨hp x hx, fun hxa ↦ hna (hxa ▸ hx)⟩,
      fun hp ↦ ⟨fun x hx ↦ (hp x hx).1, fun ha_mem ↦ (hp a ha_mem).2 rfl⟩⟩

/-- Iterated telescoping recurrence: for `a ∈ A` with `0 < a` and `m * a ≤ n`,
$p_A(n) = p_A(n - m a) + \sum_{i = 0}^{m - 1} p_{A \setminus \{a\}}(n - i a)$. -/
theorem partCount_sub_mul_eq_sum {A : Set ℕ} {a : ℕ} (haA : a ∈ A) (ha : 0 < a) (m n : ℕ)
    (hmn : m * a ≤ n) :
    partCount A n =
      partCount A (n - m * a) + ∑ i ∈ Finset.range m, partCount (A \ {a}) (n - i * a) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hka : k * a ≤ n := le_trans (Nat.mul_le_mul_right a (Nat.le_succ k)) hmn
    have hstep : a ≤ n - k * a := by
      have : (k + 1) * a = k * a + a := by ring
      omega
    rw [ih hka, Finset.sum_range_succ, partCount_recurrence haA ha hstep]
    have hsub : n - k * a - a = n - (k + 1) * a := by
      rw [Nat.sub_sub, Nat.add_mul, one_mul]
    rw [hsub]
    omega

/-! ### Quasi-polynomial definition and bridge -/

section PaperQuasiPolynomial

/-- Residue-indexed quasi-polynomial predicate of period `α`: `1 < α` and for each residue
`r : Fin α`, there exists a constituent polynomial `P r : R[X]` such that
`f (α * l + r) = (P r).eval (l : R)` for all `l : ℕ`. -/
@[expose] def IsPaperQuasiPolynomialOfPeriod (R : Type*) [Semiring R] (α : ℕ) (f : ℕ → R) : Prop :=
  1 < α ∧ ∃ P : Fin α → R[X], ∀ (r : Fin α) (l : ℕ), f (α * l + r.val) = (P r).eval (l : R)

/-- Definitional unfolding of `IsPaperQuasiPolynomialOfPeriod`. -/
theorem isPaperQuasiPolynomialOfPeriod_def (R : Type*) [Semiring R] (α : ℕ) (f : ℕ → R) :
    IsPaperQuasiPolynomialOfPeriod R α f ↔
      1 < α ∧ ∃ P : Fin α → R[X],
        ∀ (r : Fin α) (l : ℕ), f (α * l + r.val) = (P r).eval (l : R) := Iff.rfl

/-- A sequence `f : ℕ → R` is a quasi-polynomial (in the residue-indexed sense) if it satisfies
`IsPaperQuasiPolynomialOfPeriod R α f` for some `α > 1`. -/
@[expose] def IsPaperQuasiPolynomial (R : Type*) [Semiring R] (f : ℕ → R) : Prop :=
  ∃ α : ℕ, IsPaperQuasiPolynomialOfPeriod R α f

/-- Definitional unfolding of `IsPaperQuasiPolynomial`. -/
theorem isPaperQuasiPolynomial_def (R : Type*) [Semiring R] (f : ℕ → R) :
    IsPaperQuasiPolynomial R f ↔ ∃ α : ℕ, IsPaperQuasiPolynomialOfPeriod R α f := Iff.rfl

/-- Over any field `K` of characteristic zero and any `α > 1`, the residue-indexed quasi-polynomial
predicate `IsPaperQuasiPolynomialOfPeriod K α f` is equivalent to `IsQuasiPolynomialOfPeriod K α f`
via the affine change of variable $n = \alpha l + r \iff l = (n - r) / \alpha$. -/
theorem isPaperQuasiPolynomialOfPeriod_iff_isQuasiPolynomialOfPeriod {K : Type*} [Field K]
    [CharZero K] {α : ℕ} (hα : 1 < α) {f : ℕ → K} :
    IsPaperQuasiPolynomialOfPeriod K α f ↔ IsQuasiPolynomialOfPeriod K α f := by
  have hα0 : 0 < α := lt_trans Nat.zero_lt_one hα
  have hαK : (α : K) ≠ 0 := Nat.cast_ne_zero.mpr hα0.ne'
  constructor
  · rintro ⟨_, P, hP⟩
    refine ⟨hα0,
      fun r ↦ (P r).comp (Polynomial.C (α : K)⁻¹ * (Polynomial.X - Polynomial.C (r.val : K))),
      fun n ↦ ?_⟩
    set r : Fin α := ⟨n % α, Nat.mod_lt n hα0⟩
    set l : ℕ := n / α
    have hn : α * l + r.val = n := Nat.div_add_mod n α
    have harg : (α : K)⁻¹ * ((n : K) - (r.val : K)) = (l : K) := by
      have hnK : (n : K) = (α : K) * (l : K) + (r.val : K) := by exact_mod_cast hn.symm
      rw [hnK]
      field_simp [hαK]
      ring
    calc f n = f (α * l + r.val) := by rw [hn]
      _ = (P r).eval (l : K) := hP r l
      _ = ((P r).comp (Polynomial.C (α : K)⁻¹ * (Polynomial.X - Polynomial.C (r.val : K)))).eval
            (n : K) := by
          simp [Polynomial.eval_comp, harg]
  · rintro ⟨_, Q, hQ⟩
    refine ⟨hα,
      fun r ↦ (Q r).comp (Polynomial.C (α : K) * Polynomial.X + Polynomial.C (r.val : K)),
      fun r l ↦ ?_⟩
    have hmod : (⟨(α * l + r.val) % α, Nat.mod_lt _ hα0⟩ : Fin α) = r := Fin.ext <| by
      dsimp only
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    rw [hQ (α * l + r.val), hmod]
    simp [Polynomial.eval_comp]

end PaperQuasiPolynomial

/-! ### Concrete sanity benchmarks for `A = {2, 3}` -/

/-- Concrete evaluation: $p_{\{2, 3\}}(1) = 0$. -/
theorem partCount_pair_two_three_one : partCount {2, 3} 1 = 0 := by
  classical
  rw [partCount_eq_card_restricted, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and,
    Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  have h1 : (1 : ℕ) ∈ p.parts := by simp
  have hmem := hp 1 h1
  omega

/-- Concrete evaluation: $p_{\{2, 3\}}(5) = 1$ (namely $3 + 2$). -/
theorem partCount_pair_two_three_five : partCount {2, 3} 5 = 1 := by
  have hrec := partCount_recurrence (A := ({2, 3} : Set ℕ)) (a := 3) (n := 5)
    (by simp) (by decide) (by decide)
  have hdiff : ({2, 3} : Set ℕ) \ {3} = {2} := by ext x; simp
  have h52 : partCount {2} 5 = 0 := by rw [partCount_singleton (by decide)]; decide
  have h2 : partCount {2, 3} 2 = 1 := by
    have hrec2 := partCount_recurrence (A := ({2, 3} : Set ℕ)) (a := 2) (n := 2)
      (by simp) (by decide) (by decide)
    have hdiff2 : ({2, 3} : Set ℕ) \ {2} = {3} := by ext x; simp
    have h23 : partCount {3} 2 = 0 := by rw [partCount_singleton (by decide)]; decide
    rw [hrec2, hdiff2, h23, Nat.sub_self, partCount_zero]
  rw [hrec, hdiff, h52, show 5 - 3 = 2 by decide, h2]

/-- Concrete evaluation: $p_{\{2, 3\}}(6) = 2$ (namely $3 + 3$ and $2 + 2 + 2$). -/
theorem partCount_pair_two_three_six : partCount {2, 3} 6 = 2 := by
  have hrec := partCount_recurrence (A := ({2, 3} : Set ℕ)) (a := 3) (n := 6)
    (by simp) (by decide) (by decide)
  have hdiff : ({2, 3} : Set ℕ) \ {3} = {2} := by ext x; simp
  have h62 : partCount {2} 6 = 1 := by rw [partCount_singleton (by decide)]; decide
  have h3 : partCount {2, 3} 3 = 1 := by
    have hrec3 := partCount_recurrence (A := ({2, 3} : Set ℕ)) (a := 3) (n := 3)
      (by simp) (by decide) (by decide)
    have h32 : partCount {2} 3 = 0 := by rw [partCount_singleton (by decide)]; decide
    rw [hrec3, hdiff, h32, Nat.sub_self, partCount_zero]
  rw [hrec, hdiff, h62, show 6 - 3 = 3 by decide, h3]

end Papers.arxiv_2509_17193

end
