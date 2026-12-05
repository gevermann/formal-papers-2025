module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Mohamed El Bachraoui,
   "Two-color partitions with evens in one color", arXiv:2512.23391,
   https://arxiv.org/abs/2512.23391, DOI: https://doi.org/10.1142/S1793042126500995. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_23391.ExtremalPartF

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Papers.arxiv_2512_23391.SmallValues

/-!
# Extremal-Part Decompositions for `H(n)` in Section 5

Formalizes the greatest-part and smallest-part decompositions of `\mathcal{H}(n)` and the
resulting `q`-series identities in Section 5 (`\eqref{H-gpt}`, `\eqref{H-spt}`, and
`\eqref{gen H2}`) for `arXiv:2512.23391` by George E. Andrews and Mohamed El Bachraoui.

## Main declarations

- `HMaxSet`, `HMinSet`, `H_eq_sum_maxPart`, `H_eq_sum_minPart`: extremal-part decompositions of
  `\mathcal{H}(n)` under `ColoredPart` order (`\lambda_b > \lambda_r`).
- `exists_mem_HMaxSet_all_three`, `exists_mem_HMinSet_all_three`: non-vacuity witnesses showing
  all three parity-color extremal classes are inhabited in `\mathcal{H}`.
- `coeff_hSeries_eq_gpt_range`, `hSeries_eq_gpt_sum`, `literal_H_gpt_false`: repaired
  greatest-part identity `\eqref{H-gpt}` (with `n ≥ 0` on the LHS) and disproof of the literal
  `n ≥ 1` statement at `coeff 0`.
- `hSeries_eq_spt_sum`, `literal_H_spt_false`: repaired smallest-part identity `\eqref{H-spt}`
  (with `n ≥ 0` on the LHS) and disproof of the literal `n ≥ 1` statement at `coeff 0`.
- `h_gpt_combined_eq_hSeries_sub_one`, `h_spt_combined_eq_hSeries_sub_one`, `hSeries_eq_qPochInf`,
  `hSeries_sub_one_eq_qPochInf_sub_one`, `h_genH2_identities` (and `*_inv` field versions),
  `literal_gen_H2_false`, `literal_gen_H2_field_false`: Section 5 combined identities
  `\eqref{gen H2}` with repaired denominator `(1 + q^{2n+1})(1 + q^{2n+2})` and disproof of the
  literal `(1 + q^{2n+1})(1 + q^{2n+1})` denominator at `coeff 3`.

## Source correspondence (`GEA-MEL_2-color_even1colr.tex`)

- §5 (`\eqref{H-gpt}`): `HMaxSet`, `H_eq_sum_maxPart`, `hSeries_eq_gpt_sum`,
  `literal_H_gpt_false`.
- §5 (`\eqref{H-spt}`): `HMinSet`, `H_eq_sum_minPart`, `hSeries_eq_spt_sum`,
  `literal_H_spt_false`.
- §5 (`\eqref{gen H2}`): `h_gpt_combined_eq_hSeries_sub_one`, `h_spt_combined_eq_hSeries_sub_one`,
  `hSeries_sub_one_eq_qPochInf_sub_one`, `h_genH2_identities`, `literal_gen_H2_false`,
  `literal_gen_H2_field_false`.

## Formalization Notes

1. In `\eqref{H-gpt}` (`GEA-MEL_2-color_even1colr.tex:469-472`) and `\eqref{H-spt}`
   (`GEA-MEL_2-color_even1colr.tex:475-478`), the LHS sums from `n ≥ 1` (`0` at `q^0`), while
   the RHS begins with `1 +` (`1` at `q^0`); starting the LHS at `n ≥ 0` (`H(0) = 1`) repairs
   both identities.
2. In the middle expression of `\eqref{gen H2}` (`GEA-MEL_2-color_even1colr.tex:483`),
   `q / ((1 + q^{2n+1})(1 + q^{2n+1}))` should be `q / ((1 + q^{2n+1})(1 + q^{2n+2}))`; the
   literal expression has `q^3` coefficient `3` rather than `H(3) = 4`.
-/

public section

namespace Papers.arxiv_2512_23391

open PowerSeries (X)
open scoped Finset PowerSeries PowerSeries.WithPiTopology

attribute [local grind →] TwoColorPartition.parts_pos
/-! ### Restricted Distinct-Part `q`-Pochhammer Helpers in `R⟦X⟧` -/

section DistinctQPochHelpers

private theorem restrictedDistinctsSeries_eq_of_equiv {R ι : Type*} [CommRing R]
    (P : ℕ → Prop) [DecidablePred P] (e : ι → ℕ) (he_pos : ∀ j, 0 < e j)
    (he_inj : Function.Injective e) (he_iff : ∀ k, 0 < k → (P k ↔ k ∈ Set.range e))
    {Q : R⟦X⟧}
    (hQ : ∀ [TopologicalSpace R] [DiscreteTopology R],
      HasProd (fun j : ι ↦ (1 + (X : R⟦X⟧) ^ (e j))) Q) :
    (PowerSeries.mk fun n ↦
        ((Nat.Partition.restricted n P ∩ Nat.Partition.distincts n).card : R)) = Q := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  let w : ℕ → ℕ → R := fun i c ↦ if P i ∧ c = 1 then 1 else 0
  have hgf : Nat.Partition.genFun w =
      PowerSeries.mk fun n ↦
        ((Nat.Partition.restricted n P ∩ Nat.Partition.distincts n).card : R) := by
    ext n
    rw [PowerSeries.coeff_mk, Nat.Partition.coeff_genFun]
    have hterm : ∀ p : Nat.Partition n, p.parts.toFinsupp.prod w =
        if p ∈ Nat.Partition.restricted n P ∩ Nat.Partition.distincts n then 1 else 0 := by
      intro p
      rw [Finsupp.prod, Multiset.toFinsupp_support]
      simp only [Multiset.toFinsupp_apply]
      by_cases hp : p ∈ Nat.Partition.restricted n P ∩ Nat.Partition.distincts n
      · obtain ⟨hpR, hpD⟩ := Finset.mem_inter.mp hp
        have hP : ∀ a ∈ p.parts, P a := by simpa [Nat.Partition.restricted] using hpR
        have hnd : p.parts.Nodup := by simpa [Nat.Partition.distincts] using hpD
        simp only [hp, ↓reduceIte]
        refine Finset.prod_eq_one fun a ha ↦ ?_
        have ham : a ∈ p.parts := Multiset.mem_toFinset.mp ha
        have h1 : p.parts.count a ≤ 1 := Multiset.nodup_iff_count_le_one.mp hnd a
        have h2 : 1 ≤ p.parts.count a := Multiset.one_le_count_iff_mem.mpr ham
        simp [w, hP a ham, show p.parts.count a = 1 by omega]
      · simp only [hp, ↓reduceIte]
        rw [Finset.mem_inter] at hp
        by_cases hpR : p ∈ Nat.Partition.restricted n P
        · have hnd : ¬ p.parts.Nodup := by
            simpa [Nat.Partition.distincts] using fun h ↦ hp ⟨hpR, h⟩
          rw [Multiset.nodup_iff_count_le_one] at hnd; push Not at hnd
          obtain ⟨a, ha⟩ := hnd
          have hne : p.parts.count a ≠ 1 := by omega
          have hm : a ∈ p.parts.toFinset :=
            Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega))
          exact Finset.prod_eq_zero hm (by simp [w, hne])
        · have hnotP : ¬ ∀ a ∈ p.parts, P a := by
            simpa [Nat.Partition.restricted] using hpR
          push Not at hnotP
          obtain ⟨a, ham, haP⟩ := hnotP
          exact Finset.prod_eq_zero (Multiset.mem_toFinset.mpr ham) (by simp [w, haP])
    simp_rw [hterm]
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hprodG : HasProd (fun i : ℕ ↦
      if P (i + 1) then (1 + (X : R⟦X⟧) ^ (i + 1)) else 1) (Nat.Partition.genFun w) := by
    refine (Nat.Partition.hasProd_genFun w).congr_fun fun i ↦ ?_
    have hts : (∑' j : ℕ, w (i + 1) (j + 1) • (X : R⟦X⟧) ^ ((i + 1) * (j + 1))) =
        w (i + 1) 1 • (X : R⟦X⟧) ^ (i + 1) := by
      rw [tsum_eq_single 0 fun j hj ↦ by simp [w, hj]]; simp
    rw [hts]
    by_cases hp : P (i + 1) <;> simp [w, hp]
  let e' : ι → ℕ := fun j ↦ e j - 1
  have he'_inj : Function.Injective e' := fun a b hab ↦ he_inj (by
    have ha := he_pos a; have hb := he_pos b; dsimp [e'] at hab; omega)
  have he'_succ : ∀ j, e' j + 1 = e j := fun j ↦ Nat.sub_add_cancel (he_pos j)
  have he'_iff : ∀ i : ℕ, P (i + 1) ↔ i ∈ Set.range e' := fun i ↦ by
    rw [he_iff (i + 1) (Nat.succ_pos i)]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, by dsimp [e']; omega⟩,
      fun ⟨j, hj⟩ ↦ ⟨j, by rw [← hj, he'_succ]⟩⟩
  have hprodQ : HasProd (fun i : ℕ ↦
      if P (i + 1) then (1 + (X : R⟦X⟧) ^ (i + 1)) else 1) Q := by
    rw [← he'_inj.hasProd_iff fun i hi ↦ by simp [(he'_iff i).not.mpr hi]]
    refine hQ.congr_fun fun j ↦ ?_
    dsimp only [Function.comp_apply]
    have hp : P (e' j + 1) := (he'_iff (e' j)).mpr ⟨j, rfl⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h), he'_succ j]
  rw [← hgf]
  exact hprodG.unique hprodQ

private theorem restrictedDistinctsSeries_congr {R : Type*} [Semiring R] {P₁ P₂ : ℕ → Prop}
    [DecidablePred P₁] [DecidablePred P₂] (h : ∀ k, 0 < k → (P₁ k ↔ P₂ k)) :
    (PowerSeries.mk fun n ↦
        ((Nat.Partition.restricted n P₁ ∩ Nat.Partition.distincts n).card : R)) =
      PowerSeries.mk fun n ↦
        ((Nat.Partition.restricted n P₂ ∩ Nat.Partition.distincts n).card : R) := by
  have hset : ∀ n, Nat.Partition.restricted n P₁ = Nat.Partition.restricted n P₂ := fun n ↦ by
    ext p; simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hp k hk ↦ (h k (p.parts_pos hk)).mp (hp k hk),
      fun hp k hk ↦ (h k (p.parts_pos hk)).mpr (hp k hk)⟩
  ext n; simp [hset n]

private theorem restrictedDistincts_step2_range_eq_qPochhammer {R : Type*} [CommRing R]
    (P : ℕ → Prop) [DecidablePred P] (a0 : R⟦X⟧) (a m : ℕ) (ha : 0 < a)
    (ha0 : a0 = (X : R⟦X⟧) ^ a)
    (hP : ∀ k, 0 < k → (P k ↔ ∃ j : Fin m, k = a + 2 * j.1)) :
    (PowerSeries.mk fun n ↦
        ((Nat.Partition.restricted n P ∩ Nat.Partition.distincts n).card : R)) =
      QAnalogue.qPochhammer (-a0) ((X : R⟦X⟧) ^ 2) m := by
  refine restrictedDistinctsSeries_eq_of_equiv P (fun j : Fin m ↦ a + 2 * j.1)
    (fun _ ↦ by omega) (fun u v h ↦ Fin.ext (by dsimp at h; omega))
    (fun k hk ↦ (hP k hk).trans ⟨fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩, fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩⟩) ?_
  intro _ _
  have hprod : (∏ j : Fin m, (1 + (X : R⟦X⟧) ^ (a + 2 * j.1))) =
      QAnalogue.qPochhammer (-a0) ((X : R⟦X⟧) ^ 2) m := by
    rw [QAnalogue.qPochhammer_def, ← Fin.prod_univ_eq_prod_range, ha0]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [neg_mul, sub_neg_eq_add, ← pow_mul, ← pow_add]
  rw [← hprod]; exact hasProd_fintype _

private theorem restrictedDistincts_even_le_eq_qPochhammer {R : Type*} [CommRing R] (m : ℕ) :
    (PowerSeries.mk fun n ↦
        ((Nat.Partition.restricted n (fun k ↦ Even k ∧ k ≤ 2 * m) ∩
          Nat.Partition.distincts n).card : R)) =
      QAnalogue.qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) m :=
  restrictedDistincts_step2_range_eq_qPochhammer _ _ 2 m (by omega) rfl fun _ hk ↦
    ⟨fun ⟨⟨t, _⟩, _⟩ ↦ ⟨⟨t - 1, by omega⟩, by dsimp; omega⟩,
     fun ⟨j, _⟩ ↦ ⟨⟨j.1 + 1, by omega⟩, by omega⟩⟩

private theorem restrictedDistincts_odd_lt_eq_qPochhammer {R : Type*} [CommRing R] (m : ℕ) :
    (PowerSeries.mk fun n ↦
        ((Nat.Partition.restricted n (fun k ↦ Odd k ∧ k < 2 * m) ∩
          Nat.Partition.distincts n).card : R)) =
      QAnalogue.qPochhammer (-(X : R⟦X⟧)) (X ^ 2) m :=
  restrictedDistincts_step2_range_eq_qPochhammer _ _ 1 m (by omega) (pow_one _).symm fun _ _ ↦
    ⟨fun ⟨⟨t, _⟩, _⟩ ↦ ⟨⟨t, by omega⟩, by dsimp; omega⟩,
     fun ⟨j, _⟩ ↦ ⟨⟨j.1, by omega⟩, by omega⟩⟩

private theorem restrictedDistincts_step2_ge_eq_qPochInf {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] (P : ℕ → Prop) [DecidablePred P] (a : ℕ) (ha : 0 < a)
    (hP : ∀ k, 0 < k → (P k ↔ ∃ j : ℕ, k = a + 2 * j)) :
    (PowerSeries.mk fun n ↦
        ((Nat.Partition.restricted n P ∩ Nat.Partition.distincts n).card : R)) =
      qPochInf (-((X : R⟦X⟧) ^ a)) (X ^ 2) := by
  set Q : R⟦X⟧ := PowerSeries.mk fun d ↦ PowerSeries.coeff d
    (∏ j ∈ Finset.range (d + 1), (1 - (-((X : R⟦X⟧) ^ a)) * ((X : R⟦X⟧) ^ 2) ^ j))
  have hq : PowerSeries.constantCoeff ((X : R⟦X⟧) ^ 2) = 0 := by simp
  have hQ_eq : qPochInf (-((X : R⟦X⟧) ^ a)) (X ^ 2) = Q := by
    rw [qPochInf_def]; exact (PowerSeries.hasProd_one_sub_mul_pow _ hq).tprod_eq
  rw [hQ_eq]
  refine restrictedDistinctsSeries_eq_of_equiv P (fun j : ℕ ↦ a + 2 * j)
    (fun _ ↦ by omega) (fun u v h ↦ by dsimp at h; omega)
    (fun k hk ↦ (hP k hk).trans ⟨fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩, fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩⟩) ?_
  intro _ _
  exact (PowerSeries.hasProd_one_sub_mul_pow (-((X : R⟦X⟧) ^ a)) hq).congr_fun fun j ↦ by
    rw [neg_mul, sub_neg_eq_add, ← pow_mul, ← pow_add]

private theorem restrictedDistincts_even_ge_eq_qPochInf {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] (m : ℕ) :
    (PowerSeries.mk fun n ↦
        ((Nat.Partition.restricted n (fun k ↦ Even k ∧ 2 * m + 2 ≤ k) ∩
          Nat.Partition.distincts n).card : R)) =
      qPochInf (-((X : R⟦X⟧) ^ (2 * m + 2))) (X ^ 2) :=
  restrictedDistincts_step2_ge_eq_qPochInf _ (2 * m + 2) (by omega) fun _ _ ↦
    ⟨fun ⟨⟨t, _⟩, _⟩ ↦ ⟨t - m - 1, by omega⟩, fun ⟨j, _⟩ ↦ ⟨⟨m + j + 1, by omega⟩, by omega⟩⟩

private theorem restrictedDistincts_odd_ge_eq_qPochInf {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] (m : ℕ) :
    (PowerSeries.mk fun n ↦
        ((Nat.Partition.restricted n (fun k ↦ Odd k ∧ 2 * m + 1 ≤ k) ∩
          Nat.Partition.distincts n).card : R)) =
      qPochInf (-((X : R⟦X⟧) ^ (2 * m + 1))) (X ^ 2) :=
  restrictedDistincts_step2_ge_eq_qPochInf _ (2 * m + 1) (by omega) fun _ _ ↦
    ⟨fun ⟨⟨t, _⟩, _⟩ ↦ ⟨t - m, by omega⟩, fun ⟨j, _⟩ ↦ ⟨⟨m + j, by omega⟩, by omega⟩⟩

end DistinctQPochHelpers

/-! ### Extremal-Part Combinatorial Decompositions of `HSet n` -/

section ExtremalCombinatoricsH

/-- Subset of `\mathcal{H}(n)` consisting of partitions having `x` as greatest part. -/
def HMaxSet (n : ℕ) (x : ColoredPart) : Finset (TwoColorPartition n) :=
  (HSet n).filter fun π ↦ x ∈ π.parts ∧ ∀ y ∈ π.parts, y ≤ x

/-- Definitional expansion of `HMaxSet`. -/
theorem HMaxSet_def (n : ℕ) (x : ColoredPart) :
    HMaxSet n x = (HSet n).filter fun π ↦ x ∈ π.parts ∧ ∀ y ∈ π.parts, y ≤ x := by
  dsimp [HMaxSet]

@[simp, grind =]
theorem mem_HMaxSet {n : ℕ} {x : ColoredPart} {π : TwoColorPartition n} :
    π ∈ HMaxSet n x ↔
      (IsEvenBlueOnly π ∧ IsColorDistinct π) ∧ x ∈ π.parts ∧ ∀ y ∈ π.parts, y ≤ x := by
  simp [HMaxSet_def]

theorem HMaxSet_eq_filter_maxPart {n : ℕ} (hn : 0 < n) (x : ColoredPart) :
    HMaxSet n x = (HSet n).filter fun π ↦ maxPart hn π = x := by
  ext π; simp [maxPart_eq_iff hn]

/-- Subset of `\mathcal{H}(n)` consisting of partitions having `x` as smallest part. -/
def HMinSet (n : ℕ) (x : ColoredPart) : Finset (TwoColorPartition n) :=
  (HSet n).filter fun π ↦ x ∈ π.parts ∧ ∀ y ∈ π.parts, x ≤ y

/-- Definitional expansion of `HMinSet`. -/
theorem HMinSet_def (n : ℕ) (x : ColoredPart) :
    HMinSet n x = (HSet n).filter fun π ↦ x ∈ π.parts ∧ ∀ y ∈ π.parts, x ≤ y := by
  dsimp [HMinSet]

@[simp, grind =]
theorem mem_HMinSet {n : ℕ} {x : ColoredPart} {π : TwoColorPartition n} :
    π ∈ HMinSet n x ↔
      (IsEvenBlueOnly π ∧ IsColorDistinct π) ∧ x ∈ π.parts ∧ ∀ y ∈ π.parts, x ≤ y := by
  simp [HMinSet_def]

theorem HMinSet_eq_filter_minPart {n : ℕ} (hn : 0 < n) (x : ColoredPart) :
    HMinSet n x = (HSet n).filter fun π ↦ minPart hn π = x := by
  ext π; simp [minPart_eq_iff hn]

/-- Greatest-part decomposition of `H n` (`0 < n`) into even-blue, odd-blue, and odd-red
greatest-part classes. -/
theorem H_eq_sum_maxPart {n : ℕ} (hn : 0 < n) :
    H n =
      (∑ m ∈ Finset.range n, (HMaxSet n ⟨2 * (m + 1), .blue⟩).card) +
      (∑ m ∈ Finset.range n, (HMaxSet n ⟨2 * m + 1, .blue⟩).card) +
      (∑ m ∈ Finset.range n, (HMaxSet n ⟨2 * m + 1, .red⟩).card) := by
  rw [H_def]
  exact card_eq_sum_three_types (HSet n) (fun _ hπ ↦ (mem_HSet.mp hπ).1)
    (maxPart hn) (maxPart_mem hn) (HMaxSet n) (HMaxSet_eq_filter_maxPart hn)

/-- Smallest-part decomposition of `H n` (`0 < n`) into even-blue, odd-blue, and odd-red
smallest-part classes. -/
theorem H_eq_sum_minPart {n : ℕ} (hn : 0 < n) :
    H n =
      (∑ m ∈ Finset.range n, (HMinSet n ⟨2 * m + 2, .blue⟩).card) +
      (∑ m ∈ Finset.range n, (HMinSet n ⟨2 * m + 1, .blue⟩).card) +
      (∑ m ∈ Finset.range n, (HMinSet n ⟨2 * m + 1, .red⟩).card) := by
  rw [H_def, card_eq_sum_three_types (HSet n) (fun _ hπ ↦ (mem_HSet.mp hπ).1)
    (minPart hn) (minPart_mem hn) (HMinSet n) (HMinSet_eq_filter_minPart hn)]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun m _ ↦ ?_) rfl) rfl
  rw [show 2 * (m + 1) = 2 * m + 2 by omega]

private theorem sigma_distinct_ext {m : ℕ} {P1 P2 P3 : ℕ → Prop} [DecidablePred P1]
    [DecidablePred P2] [DecidablePred P3]
    {x y : Σ a : Fin (m + 1), Σ b : Fin (m - a.1 + 1),
      {e : Nat.Partition a.1 //
        e ∈ Nat.Partition.restricted a.1 P1 ∩ Nat.Partition.distincts a.1} ×
      {oB : Nat.Partition b.1 //
        oB ∈ Nat.Partition.restricted b.1 P2 ∩ Nat.Partition.distincts b.1} ×
      {oR : Nat.Partition (m - a.1 - b.1) //
        oR ∈ Nat.Partition.restricted (m - a.1 - b.1) P3 ∩
          Nat.Partition.distincts (m - a.1 - b.1)}}
    (ha : x.1 = y.1) (hb : x.2.1.1 = y.2.1.1)
    (he : x.2.2.1.1.parts = y.2.2.1.1.parts)
    (hoB : x.2.2.2.1.1.parts = y.2.2.2.1.1.parts)
    (hoR : x.2.2.2.2.1.parts = y.2.2.2.2.1.parts) : x = y := by
  obtain ⟨a₁, b₁, ⟨e₁, _⟩, ⟨oB₁, _⟩, ⟨oR₁, _⟩⟩ := x
  obtain ⟨a₂, b₂, ⟨e₂, _⟩, ⟨oB₂, _⟩, ⟨oR₂, _⟩⟩ := y
  dsimp at ha hb he hoB hoR; subst ha
  have hb' : b₁ = b₂ := Fin.ext hb; subst hb'
  exact congrArg (Sigma.mk a₁) (congrArg (Sigma.mk b₁)
    (Prod.ext (Subtype.ext (Nat.Partition.ext he))
      (Prod.ext (Subtype.ext (Nat.Partition.ext hoB))
        (Subtype.ext (Nat.Partition.ext hoR)))))

private def hBoundedEquiv (n : ℕ) (x : ColoredPart) (hx_pos : 0 < x.size) (hx_le : x.size ≤ n)
    (hx_col : Even x.size → x.color = .blue) (bd : ColoredPart → Prop) [DecidablePred bd]
    (hbd_x : bd x) :
    {π : TwoColorPartition n // π ∈ HSet n ∧ x ∈ π.parts ∧ ∀ y ∈ π.parts, bd y} ≃
      Σ a : Fin (n - x.size + 1), Σ b : Fin (n - x.size - a.1 + 1),
        {e : Nat.Partition a.1 //
          e ∈ Nat.Partition.restricted a.1 (fun k ↦ Even k ∧ bd ⟨k, .blue⟩ ∧ ⟨k, .blue⟩ ≠ x) ∩
            Nat.Partition.distincts a.1} ×
        {oB : Nat.Partition b.1 //
          oB ∈ Nat.Partition.restricted b.1 (fun k ↦ Odd k ∧ bd ⟨k, .blue⟩ ∧ ⟨k, .blue⟩ ≠ x) ∩
            Nat.Partition.distincts b.1} ×
        {oR : Nat.Partition (n - x.size - a.1 - b.1) //
          oR ∈ Nat.Partition.restricted (n - x.size - a.1 - b.1)
            (fun k ↦ Odd k ∧ bd ⟨k, .red⟩ ∧ ⟨k, .red⟩ ≠ x) ∩
            Nat.Partition.distincts (n - x.size - a.1 - b.1)} where
  toFun π :=
    let hx := mem_HSet.mp π.2.1
    let s' := π.1.parts.erase x
    have hcons : x ::ₘ s' = π.1.parts := Multiset.cons_erase π.2.2.1
    have hnd_cons : x ∉ s' ∧ s'.Nodup := by
      have h1 := hx.2
      rw [isColorDistinct_iff, ← hcons, Multiset.nodup_cons] at h1
      exact h1
    have hs'_sum : (s'.map ColoredPart.size).sum = n - x.size := by
      have h1 := congrArg (fun u ↦ (u.map ColoredPart.size).sum) hcons
      rw [Multiset.map_cons, Multiset.sum_cons, π.1.parts_sum] at h1; omega
    have hs'_mem : ∀ y ∈ s', y ∈ π.1.parts := fun y hy ↦ Multiset.mem_of_mem_erase hy
    have hs'_ne : ∀ y ∈ s', y ≠ x := fun y hy heq ↦ hnd_cons.1 (heq ▸ hy)
    let eRaw := s'.filter fun y ↦ Even y.size
    let oBRaw := s'.filter fun y ↦ Odd y.size ∧ y.color = .blue
    let oRRaw := s'.filter fun y ↦ Odd y.size ∧ y.color = .red
    let eParts := eRaw.map ColoredPart.size
    let oBParts := oBRaw.map ColoredPart.size
    let oRParts := oRRaw.map ColoredPart.size
    have hsplit : eParts.sum + oBParts.sum + oRParts.sum = n - x.size := by
      change (eRaw.map ColoredPart.size).sum + (oBRaw.map ColoredPart.size).sum +
        (oRRaw.map ColoredPart.size).sum = n - x.size
      rw [← Multiset.sum_add, ← Multiset.sum_add, ← Multiset.map_add, ← Multiset.map_add,
        filter_even_add_odd_blue_red_f, hs'_sum]
    let a : Fin (n - x.size + 1) := ⟨eParts.sum, Nat.lt_succ_of_le (by omega)⟩
    let b : Fin (n - x.size - a.1 + 1) :=
      ⟨oBParts.sum, Nat.lt_succ_of_le (by change oBParts.sum ≤ n - x.size - eParts.sum; omega)⟩
    have hpos_of : ∀ {u : Multiset ColoredPart}, (∀ y ∈ u, y ∈ s') → ∀ {k},
        k ∈ u.map ColoredPart.size → 0 < k := fun hu _ hk ↦ by
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hk; exact π.1.parts_pos (hs'_mem y (hu y hy))
    have he_nodup : eParts.Nodup := by
      refine Multiset.Nodup.map_on (fun z₁ hz₁ z₂ hz₂ hsz ↦ ?_) (hnd_cons.2.filter _)
      have h1 := (Multiset.mem_filter.mp hz₁).2
      have h2 := (Multiset.mem_filter.mp hz₂).2
      exact ColoredPart.ext hsz
        ((isEvenBlueOnly_iff.mp hx.1 _ (hs'_mem z₁ (Multiset.mem_filter.mp hz₁).1) h1).trans
          (isEvenBlueOnly_iff.mp hx.1 _ (hs'_mem z₂ (Multiset.mem_filter.mp hz₂).1) h2).symm)
    have hoB_nodup : oBParts.Nodup :=
      Multiset.Nodup.map_on (fun z₁ hz₁ z₂ hz₂ hsz ↦ ColoredPart.ext hsz
        (by rw [(Multiset.mem_filter.mp hz₁).2.2, (Multiset.mem_filter.mp hz₂).2.2]))
        (hnd_cons.2.filter _)
    have hoR_nodup : oRParts.Nodup :=
      Multiset.Nodup.map_on (fun z₁ hz₁ z₂ hz₂ hsz ↦ ColoredPart.ext hsz
        (by rw [(Multiset.mem_filter.mp hz₁).2.2, (Multiset.mem_filter.mp hz₂).2.2]))
        (hnd_cons.2.filter _)
    ⟨a, b,
      ⟨⟨eParts, hpos_of (fun _ hy ↦ (Multiset.mem_filter.mp hy).1), rfl⟩,
        Finset.mem_inter.mpr ⟨by
          simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
          intro k hk; obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hk
          have hyf := Multiset.mem_filter.mp hy
          have hcol := isEvenBlueOnly_iff.mp hx.1 y (hs'_mem y hyf.1) hyf.2
          have hy_eq : (⟨y.size, .blue⟩ : ColoredPart) = y := ColoredPart.ext rfl hcol.symm
          exact ⟨hyf.2, hy_eq ▸ π.2.2.2 y (hs'_mem y hyf.1), hy_eq ▸ hs'_ne y hyf.1⟩,
        by simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
           exact he_nodup⟩⟩,
      ⟨⟨oBParts, hpos_of (fun _ hy ↦ (Multiset.mem_filter.mp hy).1), rfl⟩,
        Finset.mem_inter.mpr ⟨by
          simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
          intro k hk; obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hk
          have hyf := Multiset.mem_filter.mp hy
          have hy_eq : (⟨y.size, .blue⟩ : ColoredPart) = y := ColoredPart.ext rfl hyf.2.2.symm
          exact ⟨hyf.2.1, hy_eq ▸ π.2.2.2 y (hs'_mem y hyf.1), hy_eq ▸ hs'_ne y hyf.1⟩,
        by simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
           exact hoB_nodup⟩⟩,
      ⟨⟨oRParts, hpos_of (fun _ hy ↦ (Multiset.mem_filter.mp hy).1),
          by change oRParts.sum = n - x.size - eParts.sum - oBParts.sum; omega⟩,
        Finset.mem_inter.mpr ⟨by
          simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
          intro k hk; obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hk
          have hyf := Multiset.mem_filter.mp hy
          have hy_eq : (⟨y.size, .red⟩ : ColoredPart) = y := ColoredPart.ext rfl hyf.2.2.symm
          exact ⟨hyf.2.1, hy_eq ▸ π.2.2.2 y (hs'_mem y hyf.1), hy_eq ▸ hs'_ne y hyf.1⟩,
        by simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
           exact hoR_nodup⟩⟩⟩
  invFun := fun ⟨a, b, ⟨e, he⟩, ⟨oB, hoB⟩, ⟨oR, hoR⟩⟩ ↦
    have ha_le : a.1 ≤ n - x.size := Nat.lt_succ_iff.mp a.2
    have hb_le : b.1 ≤ n - x.size - a.1 := Nat.lt_succ_iff.mp b.2
    have he_int := Finset.mem_inter.mp he
    have hoB_int := Finset.mem_inter.mp hoB
    have hoR_int := Finset.mem_inter.mp hoR
    have he_mem : ∀ k ∈ e.parts, Even k ∧ bd ⟨k, .blue⟩ ∧ ⟨k, .blue⟩ ≠ x := by
      simpa [Nat.Partition.restricted] using he_int.1
    have hoB_mem : ∀ k ∈ oB.parts, Odd k ∧ bd ⟨k, .blue⟩ ∧ ⟨k, .blue⟩ ≠ x := by
      simpa [Nat.Partition.restricted] using hoB_int.1
    have hoR_mem : ∀ k ∈ oR.parts, Odd k ∧ bd ⟨k, .red⟩ ∧ ⟨k, .red⟩ ≠ x := by
      simpa [Nat.Partition.restricted] using hoR_int.1
    let E := e.parts.map fun k ↦ (⟨k, .blue⟩ : ColoredPart)
    let OB := oB.parts.map fun k ↦ (⟨k, .blue⟩ : ColoredPart)
    let OR := oR.parts.map fun k ↦ (⟨k, .red⟩ : ColoredPart)
    have htail_sum : ((E + OB + OR).map ColoredPart.size).sum = n - x.size := by
      rw [Multiset.map_add, Multiset.map_add, Multiset.sum_add, Multiset.sum_add,
        map_size_map_mk, map_size_map_mk, map_size_map_mk, e.parts_sum, oB.parts_sum,
        oR.parts_sum]
      omega
    have hx_not : x ∉ E + OB + OR := by
      intro hx
      rcases Multiset.mem_add.mp hx with hx | hx
      · rcases Multiset.mem_add.mp hx with hx | hx
        · obtain ⟨k, hk, hEq⟩ := Multiset.mem_map.mp hx
          exact (he_mem k hk).2.2 hEq
        · obtain ⟨k, hk, hEq⟩ := Multiset.mem_map.mp hx
          exact (hoB_mem k hk).2.2 hEq
      · obtain ⟨k, hk, hEq⟩ := Multiset.mem_map.mp hx
        exact (hoR_mem k hk).2.2 hEq
    have htail_nd : (E + OB + OR).Nodup := by
      have he_nd : e.parts.Nodup := by
        have h := he_int.2
        simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and] at h
        exact h
      have hoB_nd : oB.parts.Nodup := by
        have h := hoB_int.2
        simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and] at h
        exact h
      have hoR_nd : oR.parts.Nodup := by
        have h := hoR_int.2
        simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and] at h
        exact h
      rw [Multiset.nodup_add, Multiset.nodup_add]
      refine ⟨⟨he_nd.map fun _ _ h ↦ by injection h,
        hoB_nd.map fun _ _ h ↦ by injection h, ?_⟩,
        hoR_nd.map fun _ _ h ↦ by injection h, ?_⟩
      · rw [disjoint_iff, Multiset.inf_eq_inter, Multiset.bot_eq_zero,
          Multiset.eq_zero_iff_forall_notMem]
        intro z hz; rw [Multiset.mem_inter] at hz
        obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hz.1
        obtain ⟨j, hj, hEq⟩ := Multiset.mem_map.mp hz.2
        have hsz : k = j := (congrArg ColoredPart.size hEq).symm
        exact (Nat.not_even_iff_odd.mpr (hoB_mem j hj).1) (hsz ▸ (he_mem k hk).1)
      · rw [disjoint_iff, Multiset.inf_eq_inter, Multiset.bot_eq_zero,
          Multiset.eq_zero_iff_forall_notMem]
        intro z hz; rw [Multiset.mem_inter] at hz
        obtain ⟨j, _, hEq⟩ := Multiset.mem_map.mp hz.2
        have hcolB : z.color = .blue := by
          rcases Multiset.mem_add.mp hz.1 with hz1 | hz1
          · obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hz1; rfl
          · obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hz1; rfl
        have hcolR : z.color = .red := (congrArg ColoredPart.color hEq).symm
        rw [hcolB] at hcolR; exact absurd hcolR (by decide)
    ⟨⟨x ::ₘ (E + OB + OR), fun {y} hy ↦ by
        rcases Multiset.mem_cons.mp hy with rfl | hy
        · exact hx_pos
        · rcases Multiset.mem_add.mp hy with hy | hy
          · rcases Multiset.mem_add.mp hy with hy | hy
            · obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hy; exact e.parts_pos hk
            · obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hy; exact oB.parts_pos hk
          · obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hy; exact oR.parts_pos hk,
        by rw [Multiset.map_cons, Multiset.sum_cons, htail_sum]; omega⟩,
      mem_HSet.mpr ⟨by
        rw [isEvenBlueOnly_iff]; intro y hy hev
        rcases Multiset.mem_cons.mp hy with rfl | hy
        · exact hx_col hev
        · rcases Multiset.mem_add.mp hy with hy | hy
          · rcases Multiset.mem_add.mp hy with hy | hy
            · obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hy; rfl
            · obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hy; rfl
          · obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hy
            exact absurd hev (Nat.not_even_iff_odd.mpr (hoR_mem k hk).1),
        by rw [isColorDistinct_iff]; exact Multiset.nodup_cons.mpr ⟨hx_not, htail_nd⟩⟩,
      Multiset.mem_cons_self x _, fun y hy ↦ by
        rcases Multiset.mem_cons.mp hy with rfl | hy
        · exact hbd_x
        · rcases Multiset.mem_add.mp hy with hy | hy
          · rcases Multiset.mem_add.mp hy with hy | hy
            · obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hy; exact (he_mem k hk).2.1
            · obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hy; exact (hoB_mem k hk).2.1
          · obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hy; exact (hoR_mem k hk).2.1⟩
  left_inv π := by
    refine Subtype.ext (TwoColorPartition.ext ?_); dsimp
    set s' := π.1.parts.erase x
    rw [map_mk_map_size _ .blue (fun y hy ↦
        isEvenBlueOnly_iff.mp (mem_HSet.mp π.2.1).1 y
          (Multiset.mem_of_mem_erase (Multiset.mem_filter.mp hy).1)
          (Multiset.mem_filter.mp hy).2),
      map_mk_map_size _ .blue (fun y hy ↦ (Multiset.mem_filter.mp hy).2.2),
      map_mk_map_size _ .red (fun y hy ↦ (Multiset.mem_filter.mp hy).2.2),
      filter_even_add_odd_blue_red_f, Multiset.cons_erase π.2.2.1]
  right_inv := fun ⟨a, b, ⟨e, he⟩, ⟨oB, hoB⟩, ⟨oR, hoR⟩⟩ ↦ by
    have he_ev : ∀ k ∈ e.parts, Even k := fun k hk ↦
      ((by simpa [Nat.Partition.restricted] using (Finset.mem_inter.mp he).1 :
        ∀ i ∈ e.parts, Even i ∧ _) k hk).1
    have hoB_odd : ∀ k ∈ oB.parts, Odd k := fun k hk ↦
      ((by simpa [Nat.Partition.restricted] using (Finset.mem_inter.mp hoB).1 :
        ∀ i ∈ oB.parts, Odd i ∧ _) k hk).1
    have hoR_odd : ∀ k ∈ oR.parts, Odd k := fun k hk ↦
      ((by simpa [Nat.Partition.restricted] using (Finset.mem_inter.mp hoR).1 :
        ∀ i ∈ oR.parts, Odd i ∧ _) k hk).1
    set E := e.parts.map (fun k ↦ (⟨k, .blue⟩ : ColoredPart))
    set OB := oB.parts.map (fun k ↦ (⟨k, .blue⟩ : ColoredPart))
    set OR := oR.parts.map (fun k ↦ (⟨k, .red⟩ : ColoredPart))
    have her : (x ::ₘ (E + OB + OR)).erase x = E + OB + OR := Multiset.erase_cons_head x _
    have hfe : (E + OB + OR).filter (fun z ↦ Even z.size) = E :=
      filter_three_add _ E OB OR
        (fun z hz ↦ by obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hz; exact he_ev k hk)
        (fun z hz ↦ by obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hz;
                        exact Nat.not_even_iff_odd.mpr (hoB_odd k hk))
        (fun z hz ↦ by obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hz;
                        exact Nat.not_even_iff_odd.mpr (hoR_odd k hk))
    have hfB : (E + OB + OR).filter (fun z ↦ Odd z.size ∧ z.color = .blue) = OB := by
      rw [add_comm E OB]
      exact filter_three_add _ OB E OR
        (fun z hz ↦ by obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hz; exact ⟨hoB_odd k hk, rfl⟩)
        (fun z hz ↦ by obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hz;
                        exact fun h ↦ Nat.not_even_iff_odd.mpr h.1 (he_ev k hk))
        (fun z hz ↦ by obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hz; simp)
    have hfR : (E + OB + OR).filter (fun z ↦ Odd z.size ∧ z.color = .red) = OR := by
      rw [add_comm (E + OB) OR, ← add_assoc]
      exact filter_three_add _ OR E OB
        (fun z hz ↦ by obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hz; exact ⟨hoR_odd k hk, rfl⟩)
        (fun z hz ↦ by obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hz; simp)
        (fun z hz ↦ by obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hz; simp)
    refine sigma_distinct_ext (Fin.ext ?_) ?_ ?_ ?_ ?_
    · change (((x ::ₘ (E + OB + OR)).erase x).filter (fun z ↦ Even z.size) |>.map
        ColoredPart.size).sum = a.1; rw [her, hfe, map_size_map_mk, e.parts_sum]
    · change (((x ::ₘ (E + OB + OR)).erase x).filter (fun z ↦ Odd z.size ∧ z.color = .blue)
        |>.map ColoredPart.size).sum = b.1; rw [her, hfB, map_size_map_mk, oB.parts_sum]
    · change (((x ::ₘ (E + OB + OR)).erase x).filter (fun z ↦ Even z.size) |>.map
        ColoredPart.size) = e.parts; rw [her, hfe, map_size_map_mk]
    · change (((x ::ₘ (E + OB + OR)).erase x).filter (fun z ↦ Odd z.size ∧ z.color = .blue)
        |>.map ColoredPart.size) = oB.parts; rw [her, hfB, map_size_map_mk]
    · change (((x ::ₘ (E + OB + OR)).erase x).filter (fun z ↦ Odd z.size ∧ z.color = .red)
        |>.map ColoredPart.size) = oR.parts; rw [her, hfR, map_size_map_mk]

private theorem mk_card_hBounded_eq_X_pow_mul {R : Type*} [CommRing R] (x : ColoredPart)
    (hx_pos : 0 < x.size) (hx_col : Even x.size → x.color = .blue) (bd : ColoredPart → Prop)
    [DecidablePred bd] (hbd_x : bd x)
    {PE POB POR : ℕ → Prop} [DecidablePred PE] [DecidablePred POB] [DecidablePred POR]
    {QE QOB QOR : R⟦X⟧}
    (hE_iff : ∀ k, 0 < k → (Even k ∧ bd ⟨k, .blue⟩ ∧ ⟨k, .blue⟩ ≠ x ↔ PE k))
    (hOB_iff : ∀ k, 0 < k → (Odd k ∧ bd ⟨k, .blue⟩ ∧ ⟨k, .blue⟩ ≠ x ↔ POB k))
    (hOR_iff : ∀ k, 0 < k → (Odd k ∧ bd ⟨k, .red⟩ ∧ ⟨k, .red⟩ ≠ x ↔ POR k))
    (hE : (PowerSeries.mk fun a ↦
        ((Nat.Partition.restricted a PE ∩ Nat.Partition.distincts a).card : R)) = QE)
    (hOB : (PowerSeries.mk fun b ↦
        ((Nat.Partition.restricted b POB ∩ Nat.Partition.distincts b).card : R)) = QOB)
    (hOR : (PowerSeries.mk fun c ↦
        ((Nat.Partition.restricted c POR ∩ Nat.Partition.distincts c).card : R)) = QOR) :
    (PowerSeries.mk fun n ↦
        (((HSet n).filter fun π ↦ x ∈ π.parts ∧ ∀ y ∈ π.parts, bd y).card : R)) =
      (X : R⟦X⟧) ^ x.size * (QE * QOB * QOR) := by
  let fE : R⟦X⟧ := PowerSeries.mk fun a ↦
    ((Nat.Partition.restricted a (fun k ↦ Even k ∧ bd ⟨k, .blue⟩ ∧ ⟨k, .blue⟩ ≠ x) ∩
      Nat.Partition.distincts a).card : R)
  let fOB : R⟦X⟧ := PowerSeries.mk fun b ↦
    ((Nat.Partition.restricted b (fun k ↦ Odd k ∧ bd ⟨k, .blue⟩ ∧ ⟨k, .blue⟩ ≠ x) ∩
      Nat.Partition.distincts b).card : R)
  let fOR : R⟦X⟧ := PowerSeries.mk fun c ↦
    ((Nat.Partition.restricted c (fun k ↦ Odd k ∧ bd ⟨k, .red⟩ ∧ ⟨k, .red⟩ ≠ x) ∩
      Nat.Partition.distincts c).card : R)
  have hfE : fE = QE := (restrictedDistinctsSeries_congr hE_iff).trans hE
  have hfOB : fOB = QOB := (restrictedDistinctsSeries_congr hOB_iff).trans hOB
  have hfOR : fOR = QOR := (restrictedDistinctsSeries_congr hOR_iff).trans hOR
  rw [← hfE, ← hfOB, ← hfOR]
  ext n; rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · have hsub : {π : TwoColorPartition n // π ∈ HSet n ∧ x ∈ π.parts ∧ ∀ y ∈ π.parts, bd y} ≃
        ((HSet n).filter fun π ↦ x ∈ π.parts ∧ ∀ y ∈ π.parts, bd y) :=
      ⟨fun π ↦ ⟨π.1, Finset.mem_filter.mpr ⟨π.2.1, π.2.2⟩⟩,
       fun π ↦ ⟨π.1, (Finset.mem_filter.mp π.2).1, (Finset.mem_filter.mp π.2).2⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    let g (a b : ℕ) : ℕ :=
      (Nat.Partition.restricted a (fun k ↦ Even k ∧ bd ⟨k, .blue⟩ ∧ ⟨k, .blue⟩ ≠ x) ∩
        Nat.Partition.distincts a).card *
      ((Nat.Partition.restricted b (fun k ↦ Odd k ∧ bd ⟨k, .blue⟩ ∧ ⟨k, .blue⟩ ≠ x) ∩
        Nat.Partition.distincts b).card *
        (Nat.Partition.restricted (n - x.size - a - b)
          (fun k ↦ Odd k ∧ bd ⟨k, .red⟩ ∧ ⟨k, .red⟩ ≠ x) ∩
          Nat.Partition.distincts (n - x.size - a - b)).card)
    have hcard : ((HSet n).filter fun π ↦ x ∈ π.parts ∧ ∀ y ∈ π.parts, bd y).card =
        ∑ a ∈ Finset.range (n - x.size + 1),
          ∑ b ∈ Finset.range (n - x.size - a + 1), g a b := by
      rw [← Fintype.card_coe, ← Fintype.card_congr hsub,
        Fintype.card_congr (hBoundedEquiv n x hx_pos hle hx_col bd hbd_x), Fintype.card_sigma]
      simp_rw [Fintype.card_sigma, Fintype.card_prod, Fintype.card_coe]
      change (∑ a : Fin (n - x.size + 1), ∑ b : Fin (n - x.size - a.1 + 1), g a.1 b.1) = _
      rw [Fin.sum_univ_eq_sum_range (fun a ↦ ∑ b : Fin (n - x.size - a + 1), g a b.1)]
      refine Finset.sum_congr rfl fun a _ ↦ Fin.sum_univ_eq_sum_range (g a) _
    change _ = (fE * fOB * fOR).coeff (n - x.size)
    rw [hcard]; dsimp only [g]
    simp_rw [Nat.cast_sum, Nat.cast_mul]
    rw [mul_assoc, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a d ↦ fE.coeff a * (fOB * fOR).coeff d)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun b c ↦ fOB.coeff b * fOR.coeff c),
      Finset.mul_sum]
    simp [fE, fOB, fOR]
  · have hzero : ((HSet n).filter fun π ↦ x ∈ π.parts ∧ ∀ y ∈ π.parts, bd y) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro π hπ
      have hle' := TwoColorPartition.le_of_mem_parts (Finset.mem_filter.mp hπ).2.1; omega
    rw [hzero, Finset.card_empty, Nat.cast_zero]

/-! ### Non-Vacuity Witnesses for `HMaxSet` and `HMinSet` -/

private theorem mem_HSet_ofList {n : ℕ} (l : List ColoredPart) (hl : ∀ x ∈ l, 0 < x.size)
    (hs : (l.map ColoredPart.size).sum = n) (hcol : ∀ x ∈ l, Even x.size → x.color = .blue)
    (hnd : l.Nodup) :
    TwoColorPartition.ofList n l hl hs ∈ HSet n := by
  rw [mem_HSet, isEvenBlueOnly_iff, isColorDistinct_iff, TwoColorPartition.ofList_parts]
  exact ⟨fun x hx hev ↦ hcol x (Multiset.mem_coe.mp hx) hev, Multiset.coe_nodup.mpr hnd⟩

/-- Joint non-vacuity witness showing all three parity-color `HMaxSet` classes (even-blue,
odd-red, and odd-blue) are inhabited in `HSet`. -/
theorem exists_mem_HMaxSet_all_three :
    (∃ π : TwoColorPartition 3, π ∈ HMaxSet 3 ⟨2, .blue⟩) ∧
      (∃ π : TwoColorPartition 4, π ∈ HMaxSet 4 ⟨3, .red⟩) ∧
      (∃ π : TwoColorPartition 2, π ∈ HMaxSet 2 ⟨1, .blue⟩) := by
  let πe := TwoColorPartition.ofList 3 [⟨2, .blue⟩, ⟨1, .red⟩] (by decide) (by decide)
  let πr := TwoColorPartition.ofList 4 [⟨3, .red⟩, ⟨1, .blue⟩] (by decide) (by decide)
  let πb := TwoColorPartition.ofList 2 [⟨1, .blue⟩, ⟨1, .red⟩] (by decide) (by decide)
  refine ⟨⟨πe, mem_HMaxSet.mpr ⟨mem_HSet.mp (mem_HSet_ofList _ _ _ (by decide) (by simp)),
      by simp [πe]⟩⟩,
    ⟨πr, mem_HMaxSet.mpr ⟨mem_HSet.mp (mem_HSet_ofList _ _ _ (by decide) (by simp)),
      by simp [πr]⟩⟩,
    ⟨πb, mem_HMaxSet.mpr ⟨mem_HSet.mp (mem_HSet_ofList _ _ _ (by decide) (by simp)),
      by simp [πb]⟩⟩⟩

/-- Joint non-vacuity witness showing all three parity-color `HMinSet` classes (even-blue,
odd-red, and odd-blue) are inhabited in `HSet`. -/
theorem exists_mem_HMinSet_all_three :
    (∃ π : TwoColorPartition 5, π ∈ HMinSet 5 ⟨2, .blue⟩) ∧
      (∃ π : TwoColorPartition 2, π ∈ HMinSet 2 ⟨1, .red⟩) ∧
      (∃ π : TwoColorPartition 4, π ∈ HMinSet 4 ⟨1, .blue⟩) := by
  let πe := TwoColorPartition.ofList 5 [⟨2, .blue⟩, ⟨3, .red⟩] (by decide) (by decide)
  let πr := TwoColorPartition.ofList 2 [⟨1, .red⟩, ⟨1, .blue⟩] (by decide) (by decide)
  let πb := TwoColorPartition.ofList 4 [⟨1, .blue⟩, ⟨3, .red⟩] (by decide) (by decide)
  refine ⟨⟨πe, mem_HMinSet.mpr ⟨mem_HSet.mp (mem_HSet_ofList _ _ _ (by decide) (by simp)),
      by simp [πe]⟩⟩,
    ⟨πr, mem_HMinSet.mpr ⟨mem_HSet.mp (mem_HSet_ofList _ _ _ (by decide) (by simp)),
      by simp [πr]⟩⟩,
    ⟨πb, mem_HMinSet.mpr ⟨mem_HSet.mp (mem_HSet_ofList _ _ _ (by decide) (by simp)),
      by simp [πb]⟩⟩⟩

end ExtremalCombinatoricsH

/-! ### Section 5 Identities and Disproofs (`\eqref{H-gpt}`, `\eqref{H-spt}`, `\eqref{gen H2}`) -/

section SeriesDecompositionsH

private theorem h_zero_eq : H 0 = 1 := by
  rw [H_eq_oddOverpartitionCount, Nat.Partition.oddOverpartitionCount_zero]

private theorem lt_blue_iff (k N : ℕ) :
    (⟨k, .blue⟩ : ColoredPart) < ⟨N, .blue⟩ ↔ k < N := by
  simp [ColoredPart.lt_iff]

private theorem red_lt_blue_iff (k N : ℕ) :
    (⟨k, .red⟩ : ColoredPart) < ⟨N, .blue⟩ ↔ k ≤ N := by
  simp [ColoredPart.lt_iff]; omega

private theorem lt_red_iff (k N : ℕ) (c : PartColor) :
    (⟨k, c⟩ : ColoredPart) < ⟨N, .red⟩ ↔ k < N := by
  simp [ColoredPart.lt_iff]

private theorem blue_lt_iff (N k : ℕ) (c : PartColor) :
    (⟨N, .blue⟩ : ColoredPart) < ⟨k, c⟩ ↔ N < k := by
  simp [ColoredPart.lt_iff]

private theorem red_lt_blue_iff' (N k : ℕ) :
    (⟨N, .red⟩ : ColoredPart) < ⟨k, .blue⟩ ↔ N ≤ k := by
  simp [ColoredPart.lt_iff]; omega

private theorem red_lt_red_iff (N k : ℕ) :
    (⟨N, .red⟩ : ColoredPart) < ⟨k, .red⟩ ↔ N < k := by
  simp [ColoredPart.lt_iff]

private theorem mk_card_HMaxSet_even_blue {R : Type*} [CommRing R] (m : ℕ) :
    (PowerSeries.mk fun n ↦ ((HMaxSet n ⟨2 * (m + 1), .blue⟩).card : R)) =
      (X : R⟦X⟧) ^ (2 * m + 2) *
        (QAnalogue.qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) m *
          QAnalogue.qPochhammer (-(X : R⟦X⟧)) (X ^ 2) (m + 1) ^ 2) := by
  simp_rw [HMaxSet_def]
  rw [show (2 * m + 2 : ℕ) = 2 * (m + 1) by omega]
  refine mk_card_hBounded_eq_X_pow_mul ⟨2 * (m + 1), .blue⟩ (by dsimp; omega) (fun _ ↦ rfl)
    (· ≤ ⟨2 * (m + 1), .blue⟩) le_rfl
    (fun k _ ↦ by
      rw [← lt_iff_le_and_ne, lt_blue_iff, Nat.even_iff]; constructor <;> intro ⟨h1, h2⟩ <;>
        exact ⟨h1, by omega⟩)
    (fun k _ ↦ by rw [← lt_iff_le_and_ne, lt_blue_iff])
    (fun k _ ↦ by
      rw [← lt_iff_le_and_ne, red_lt_blue_iff, Nat.odd_iff]; constructor <;> intro ⟨h1, h2⟩ <;>
        exact ⟨h1, by omega⟩)
    (restrictedDistincts_even_le_eq_qPochhammer m)
    (restrictedDistincts_odd_lt_eq_qPochhammer (m + 1))
    (restrictedDistincts_odd_lt_eq_qPochhammer (m + 1)) |>.trans (by ring)

private theorem mk_card_HMaxSet_odd_red {R : Type*} [CommRing R] (m : ℕ) :
    (PowerSeries.mk fun n ↦ ((HMaxSet n ⟨2 * m + 1, .red⟩).card : R)) =
      (X : R⟦X⟧) ^ (2 * m + 1) *
        (QAnalogue.qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) m *
          QAnalogue.qPochhammer (-(X : R⟦X⟧)) (X ^ 2) m ^ 2) := by
  simp_rw [HMaxSet_def]
  refine (mk_card_hBounded_eq_X_pow_mul ⟨2 * m + 1, .red⟩ (by dsimp; omega)
    (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr ⟨m, rfl⟩))
    (· ≤ ⟨2 * m + 1, .red⟩) le_rfl
    (fun k _ ↦ by
      rw [← lt_iff_le_and_ne, lt_red_iff, Nat.even_iff]; constructor <;> intro ⟨h1, h2⟩ <;>
        exact ⟨h1, by omega⟩)
    (fun k _ ↦ by
      rw [← lt_iff_le_and_ne, lt_red_iff, Nat.odd_iff]; constructor <;> intro ⟨h1, h2⟩ <;>
        exact ⟨h1, by omega⟩)
    (fun k _ ↦ by
      rw [← lt_iff_le_and_ne, lt_red_iff, Nat.odd_iff]; constructor <;> intro ⟨h1, h2⟩ <;>
        exact ⟨h1, by omega⟩)
    (restrictedDistincts_even_le_eq_qPochhammer m)
    (restrictedDistincts_odd_lt_eq_qPochhammer m)
    (restrictedDistincts_odd_lt_eq_qPochhammer m)).trans (by ring)

private theorem mk_card_HMaxSet_odd_blue {R : Type*} [CommRing R] (m : ℕ) :
    (PowerSeries.mk fun n ↦ ((HMaxSet n ⟨2 * m + 1, .blue⟩).card : R)) =
      (X : R⟦X⟧) ^ (2 * m + 1) *
        (QAnalogue.qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) m *
          QAnalogue.qPochhammer (-(X : R⟦X⟧)) (X ^ 2) (m + 1) *
          QAnalogue.qPochhammer (-(X : R⟦X⟧)) (X ^ 2) m) := by
  simp_rw [HMaxSet_def]
  refine (mk_card_hBounded_eq_X_pow_mul ⟨2 * m + 1, .blue⟩ (by dsimp; omega)
    (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr ⟨m, rfl⟩))
    (· ≤ ⟨2 * m + 1, .blue⟩) le_rfl
    (fun k _ ↦ by
      rw [← lt_iff_le_and_ne, lt_blue_iff, Nat.even_iff]; constructor <;> intro ⟨h1, h2⟩ <;>
        exact ⟨h1, by omega⟩)
    (fun k _ ↦ by
      rw [← lt_iff_le_and_ne, lt_blue_iff, Nat.odd_iff]; constructor <;> intro ⟨h1, h2⟩ <;>
        exact ⟨h1, by omega⟩)
    (fun k _ ↦ by
      rw [← lt_iff_le_and_ne, red_lt_blue_iff, Nat.odd_iff]; constructor <;> intro ⟨h1, h2⟩ <;>
        exact ⟨h1, by omega⟩)
    (restrictedDistincts_even_le_eq_qPochhammer m)
    (restrictedDistincts_odd_lt_eq_qPochhammer m)
    (restrictedDistincts_odd_lt_eq_qPochhammer (m + 1))).trans (by ring)

private theorem mk_card_HMinSet_even_blue {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (m : ℕ) :
    (PowerSeries.mk fun n ↦ ((HMinSet n ⟨2 * m + 2, .blue⟩).card : R)) =
      (X : R⟦X⟧) ^ (2 * m + 2) *
        (qPochInf (-((X : R⟦X⟧) ^ (2 * m + 4))) (X ^ 2) *
          qPochInf (-((X : R⟦X⟧) ^ (2 * m + 3))) (X ^ 2) ^ 2) := by
  simp_rw [HMinSet_def]
  refine (mk_card_hBounded_eq_X_pow_mul ⟨2 * m + 2, .blue⟩ (by dsimp; omega) (fun _ ↦ rfl)
    (⟨2 * m + 2, .blue⟩ ≤ ·) le_rfl
    (fun k _ ↦ by
      rw [ne_comm, ← lt_iff_le_and_ne, blue_lt_iff, Nat.even_iff]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩)
    (fun k _ ↦ by
      rw [ne_comm, ← lt_iff_le_and_ne, blue_lt_iff, Nat.odd_iff]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩)
    (fun k _ ↦ by
      rw [ne_comm, ← lt_iff_le_and_ne, blue_lt_iff, Nat.odd_iff]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩)
    (restrictedDistincts_even_ge_eq_qPochInf (m + 1))
    (restrictedDistincts_odd_ge_eq_qPochInf (m + 1))
    (restrictedDistincts_odd_ge_eq_qPochInf (m + 1))).trans ?_
  rw [show 2 * (m + 1) + 2 = 2 * m + 4 by omega, show 2 * (m + 1) + 1 = 2 * m + 3 by omega]; ring

private theorem mk_card_HMinSet_odd_red {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (m : ℕ) :
    (PowerSeries.mk fun n ↦ ((HMinSet n ⟨2 * m + 1, .red⟩).card : R)) =
      (X : R⟦X⟧) ^ (2 * m + 1) *
        (qPochInf (-((X : R⟦X⟧) ^ (2 * m + 2))) (X ^ 2) *
          qPochInf (-((X : R⟦X⟧) ^ (2 * m + 1))) (X ^ 2) *
          qPochInf (-((X : R⟦X⟧) ^ (2 * m + 3))) (X ^ 2)) := by
  simp_rw [HMinSet_def]
  refine (mk_card_hBounded_eq_X_pow_mul ⟨2 * m + 1, .red⟩ (by dsimp; omega)
    (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr ⟨m, rfl⟩))
    (⟨2 * m + 1, .red⟩ ≤ ·) le_rfl
    (fun k _ ↦ by
      rw [ne_comm, ← lt_iff_le_and_ne, red_lt_blue_iff', Nat.even_iff]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩)
    (fun k _ ↦ by rw [ne_comm, ← lt_iff_le_and_ne, red_lt_blue_iff'])
    (fun k _ ↦ by
      rw [ne_comm, ← lt_iff_le_and_ne, red_lt_red_iff, Nat.odd_iff]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩)
    (restrictedDistincts_even_ge_eq_qPochInf m)
    (restrictedDistincts_odd_ge_eq_qPochInf m)
    (restrictedDistincts_odd_ge_eq_qPochInf (m + 1))).trans ?_
  rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega]

private theorem mk_card_HMinSet_odd_blue {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (m : ℕ) :
    (PowerSeries.mk fun n ↦ ((HMinSet n ⟨2 * m + 1, .blue⟩).card : R)) =
      (X : R⟦X⟧) ^ (2 * m + 1) *
        (qPochInf (-((X : R⟦X⟧) ^ (2 * m + 2))) (X ^ 2) *
          qPochInf (-((X : R⟦X⟧) ^ (2 * m + 3))) (X ^ 2) ^ 2) := by
  simp_rw [HMinSet_def]
  refine (mk_card_hBounded_eq_X_pow_mul ⟨2 * m + 1, .blue⟩ (by dsimp; omega)
    (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr ⟨m, rfl⟩))
    (⟨2 * m + 1, .blue⟩ ≤ ·) le_rfl
    (fun k _ ↦ by
      rw [ne_comm, ← lt_iff_le_and_ne, blue_lt_iff, Nat.even_iff]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩)
    (fun k _ ↦ by
      rw [ne_comm, ← lt_iff_le_and_ne, blue_lt_iff, Nat.odd_iff]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩)
    (fun k _ ↦ by
      rw [ne_comm, ← lt_iff_le_and_ne, blue_lt_iff, Nat.odd_iff]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩)
    (restrictedDistincts_even_ge_eq_qPochInf m)
    (restrictedDistincts_odd_ge_eq_qPochInf (m + 1))
    (restrictedDistincts_odd_ge_eq_qPochInf (m + 1))).trans ?_
  rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega]; ring

private theorem gpt_term_combine_h {R : Type*} [CommRing R] (m : ℕ) :
    (X : R⟦X⟧) ^ (2 * m + 2) *
        (QAnalogue.qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) m *
          QAnalogue.qPochhammer (-(X : R⟦X⟧)) (X ^ 2) (m + 1) ^ 2) +
      (X : R⟦X⟧) ^ (2 * m + 1) *
        (QAnalogue.qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) m *
          QAnalogue.qPochhammer (-(X : R⟦X⟧)) (X ^ 2) m ^ 2) +
      (X : R⟦X⟧) ^ (2 * m + 1) *
        (QAnalogue.qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) m *
          QAnalogue.qPochhammer (-(X : R⟦X⟧)) (X ^ 2) (m + 1) *
          QAnalogue.qPochhammer (-(X : R⟦X⟧)) (X ^ 2) m) =
      (X : R⟦X⟧) ^ (2 * m + 1) *
        QAnalogue.qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) m *
        QAnalogue.qPochhammer (-(X : R⟦X⟧)) (X ^ 2) (m + 1) ^ 2 *
        ((X : R⟦X⟧) + Ring.inverse (1 + (X : R⟦X⟧) ^ (2 * m + 1)) +
          Ring.inverse ((1 + (X : R⟦X⟧) ^ (2 * m + 1)) ^ 2)) := by
  set u : R⟦X⟧ := 1 + (X : R⟦X⟧) ^ (2 * m + 1)
  have hu : IsUnit u := isUnit_one_add_X_pow (by omega)
  have hstep : QAnalogue.qPochhammer (-(X : R⟦X⟧)) (X ^ 2) (m + 1) =
      QAnalogue.qPochhammer (-(X : R⟦X⟧)) (X ^ 2) m * u := by
    rw [QAnalogue.qPochhammer_succ_right, neg_mul, sub_neg_eq_add, ← pow_mul, ← pow_succ']
  have hinv1 : u * Ring.inverse u = 1 := Ring.mul_inverse_cancel u hu
  have hinv2 : u ^ 2 * Ring.inverse (u ^ 2) = 1 := Ring.mul_inverse_cancel (u ^ 2) (hu.pow 2)
  calc
    (X : R⟦X⟧) ^ (2 * m + 2) * _ + _ + _
      = (X : R⟦X⟧) ^ (2 * m + 1) *
          QAnalogue.qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) m *
          (QAnalogue.qPochhammer (-(X : R⟦X⟧)) (X ^ 2) m * u) ^ 2 * (X : R⟦X⟧) +
        (X : R⟦X⟧) ^ (2 * m + 1) *
          QAnalogue.qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) m *
          (QAnalogue.qPochhammer (-(X : R⟦X⟧)) (X ^ 2) m) ^ 2 * (u ^ 2 * Ring.inverse (u ^ 2)) +
        (X : R⟦X⟧) ^ (2 * m + 1) *
          QAnalogue.qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) m *
          (QAnalogue.qPochhammer (-(X : R⟦X⟧)) (X ^ 2) m * u) *
          QAnalogue.qPochhammer (-(X : R⟦X⟧)) (X ^ 2) m * (u * Ring.inverse u) := by
          rw [hinv1, hinv2, hstep, pow_succ (X : R⟦X⟧) (2 * m + 1)]; ring
    _ = _ := by rw [hstep]; ring

private theorem spt_term_combine_h {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (m : ℕ) :
    (X : R⟦X⟧) ^ (2 * m + 2) *
        (qPochInf (-((X : R⟦X⟧) ^ (2 * m + 4))) (X ^ 2) *
          qPochInf (-((X : R⟦X⟧) ^ (2 * m + 3))) (X ^ 2) ^ 2) +
      (X : R⟦X⟧) ^ (2 * m + 1) *
        (qPochInf (-((X : R⟦X⟧) ^ (2 * m + 2))) (X ^ 2) *
          qPochInf (-((X : R⟦X⟧) ^ (2 * m + 1))) (X ^ 2) *
          qPochInf (-((X : R⟦X⟧) ^ (2 * m + 3))) (X ^ 2)) +
      (X : R⟦X⟧) ^ (2 * m + 1) *
        (qPochInf (-((X : R⟦X⟧) ^ (2 * m + 2))) (X ^ 2) *
          qPochInf (-((X : R⟦X⟧) ^ (2 * m + 3))) (X ^ 2) ^ 2) =
      (X : R⟦X⟧) ^ (2 * m + 1) *
        (qPochInf (-((X : R⟦X⟧) ^ (2 * m + 1))) (X ^ 2) *
          qPochInf (-((X : R⟦X⟧) ^ (2 * m + 2))) (X ^ 2) *
          qPochInf (-((X : R⟦X⟧) ^ (2 * m + 3))) (X ^ 2)) *
        (1 + Ring.inverse (1 + (X : R⟦X⟧) ^ (2 * m + 1)) +
          (X : R⟦X⟧) * Ring.inverse ((1 + (X : R⟦X⟧) ^ (2 * m + 1)) *
            (1 + (X : R⟦X⟧) ^ (2 * m + 2)))) := by
  set u : R⟦X⟧ := 1 + (X : R⟦X⟧) ^ (2 * m + 1)
  set v : R⟦X⟧ := 1 + (X : R⟦X⟧) ^ (2 * m + 2)
  have hu : IsUnit u := isUnit_one_add_X_pow (by omega)
  have hv : IsUnit v := isUnit_one_add_X_pow (by omega)
  have hq : PowerSeries.constantCoeff ((X : R⟦X⟧) ^ 2) = 0 := by simp
  have hs1 : qPochInf (-((X : R⟦X⟧) ^ (2 * m + 1))) (X ^ 2) =
      u * qPochInf (-((X : R⟦X⟧) ^ (2 * m + 3))) (X ^ 2) := by
    have h := qPochInf_eq_mul_shift (-((X : R⟦X⟧) ^ (2 * m + 1))) hq
    rw [sub_neg_eq_add, neg_mul, ← pow_add, show 2 * m + 1 + 2 = 2 * m + 3 by omega] at h
    exact h.symm
  have hs2 : qPochInf (-((X : R⟦X⟧) ^ (2 * m + 2))) (X ^ 2) =
      v * qPochInf (-((X : R⟦X⟧) ^ (2 * m + 4))) (X ^ 2) := by
    have h := qPochInf_eq_mul_shift (-((X : R⟦X⟧) ^ (2 * m + 2))) hq
    rw [sub_neg_eq_add, neg_mul, ← pow_add, show 2 * m + 2 + 2 = 2 * m + 4 by omega] at h
    exact h.symm
  have hinv1 : u * Ring.inverse u = 1 := Ring.mul_inverse_cancel u hu
  have hinv2 : (u * v) * Ring.inverse (u * v) = 1 := Ring.mul_inverse_cancel (u * v) (hu.mul hv)
  calc
    (X : R⟦X⟧) ^ (2 * m + 2) * _ + _ + _
      = (X : R⟦X⟧) ^ (2 * m + 1) *
          (qPochInf (-((X : R⟦X⟧) ^ (2 * m + 4))) (X ^ 2) *
            qPochInf (-((X : R⟦X⟧) ^ (2 * m + 3))) (X ^ 2) ^ 2) *
          (X : R⟦X⟧) * ((u * v) * Ring.inverse (u * v)) +
        (X : R⟦X⟧) ^ (2 * m + 1) *
          (qPochInf (-((X : R⟦X⟧) ^ (2 * m + 1))) (X ^ 2) *
            qPochInf (-((X : R⟦X⟧) ^ (2 * m + 2))) (X ^ 2) *
            qPochInf (-((X : R⟦X⟧) ^ (2 * m + 3))) (X ^ 2)) +
        (X : R⟦X⟧) ^ (2 * m + 1) *
          (qPochInf (-((X : R⟦X⟧) ^ (2 * m + 2))) (X ^ 2) *
            qPochInf (-((X : R⟦X⟧) ^ (2 * m + 3))) (X ^ 2) ^ 2) * (u * Ring.inverse u) := by
          rw [hinv1, hinv2, pow_succ (X : R⟦X⟧) (2 * m + 1)]; ring
    _ = _ := by rw [hs1, hs2]; ring

/-- Topology-free coefficient form of `\eqref{H-gpt}` for `0 < n` over any commutative ring. -/
theorem coeff_hSeries_eq_gpt_range (R : Type*) [CommRing R] {n : ℕ} (hn : 0 < n) :
    (hSeries R).coeff n =
      ∑ m ∈ Finset.range n,
        ((X : R⟦X⟧) ^ (2 * m + 2) *
          (QAnalogue.qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) m *
            QAnalogue.qPochhammer (-(X : R⟦X⟧)) (X ^ 2) (m + 1) ^ 2)).coeff n +
      ∑ m ∈ Finset.range n,
        ((X : R⟦X⟧) ^ (2 * m + 1) *
          (QAnalogue.qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) m *
            QAnalogue.qPochhammer (-(X : R⟦X⟧)) (X ^ 2) m ^ 2)).coeff n +
      ∑ m ∈ Finset.range n,
        ((X : R⟦X⟧) ^ (2 * m + 1) *
          (QAnalogue.qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) m *
            QAnalogue.qPochhammer (-(X : R⟦X⟧)) (X ^ 2) (m + 1) *
            QAnalogue.qPochhammer (-(X : R⟦X⟧)) (X ^ 2) m)).coeff n := by
  have h1 : ∀ m ∈ Finset.range n,
      ((X : R⟦X⟧) ^ (2 * m + 2) *
        (QAnalogue.qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) m *
          QAnalogue.qPochhammer (-(X : R⟦X⟧)) (X ^ 2) (m + 1) ^ 2)).coeff n =
        ((HMaxSet n ⟨2 * (m + 1), .blue⟩).card : R) := fun m _ ↦ by
    rw [← mk_card_HMaxSet_even_blue, PowerSeries.coeff_mk]
  have h2 : ∀ m ∈ Finset.range n,
      ((X : R⟦X⟧) ^ (2 * m + 1) *
        (QAnalogue.qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) m *
          QAnalogue.qPochhammer (-(X : R⟦X⟧)) (X ^ 2) m ^ 2)).coeff n =
        ((HMaxSet n ⟨2 * m + 1, .red⟩).card : R) := fun m _ ↦ by
    rw [← mk_card_HMaxSet_odd_red, PowerSeries.coeff_mk]
  have h3 : ∀ m ∈ Finset.range n,
      ((X : R⟦X⟧) ^ (2 * m + 1) *
        (QAnalogue.qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) m *
          QAnalogue.qPochhammer (-(X : R⟦X⟧)) (X ^ 2) (m + 1) *
          QAnalogue.qPochhammer (-(X : R⟦X⟧)) (X ^ 2) m)).coeff n =
        ((HMaxSet n ⟨2 * m + 1, .blue⟩).card : R) := fun m _ ↦ by
    rw [← mk_card_HMaxSet_odd_blue, PowerSeries.coeff_mk]
  rw [coeff_hSeries, h1 |> Finset.sum_congr rfl, h2 |> Finset.sum_congr rfl,
    h3 |> Finset.sum_congr rfl, H_eq_sum_maxPart hn]
  push_cast; ring

section CommRingSectionFiveH
variable (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]

/-- Repaired greatest-part generating-series identity `\eqref{H-gpt}` in `R⟦X⟧`, starting the
left-hand sum at `n ≥ 0` (`H(0) = 1`). -/
theorem hSeries_eq_gpt_sum :
    hSeries R = 1 +
      (∑' m : ℕ, (X : R⟦X⟧) ^ (2 * m + 2) *
        (QAnalogue.qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) m *
          QAnalogue.qPochhammer (-(X : R⟦X⟧)) (X ^ 2) (m + 1) ^ 2)) +
      (∑' m : ℕ, (X : R⟦X⟧) ^ (2 * m + 1) *
        (QAnalogue.qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) m *
          QAnalogue.qPochhammer (-(X : R⟦X⟧)) (X ^ 2) m ^ 2)) +
      (∑' m : ℕ, (X : R⟦X⟧) ^ (2 * m + 1) *
        (QAnalogue.qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) m *
          QAnalogue.qPochhammer (-(X : R⟦X⟧)) (X ^ 2) (m + 1) *
          QAnalogue.qPochhammer (-(X : R⟦X⟧)) (X ^ 2) m)) := by
  ext n
  rw [map_add, map_add, map_add,
    coeff_tsum_X_pow_mul_range 2 2 (by omega) (by omega),
    coeff_tsum_X_pow_mul_range 2 1 (by omega) (by omega),
    coeff_tsum_X_pow_mul_range 2 1 (by omega) (by omega)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [h_zero_eq]
  · rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h hn.ne'), zero_add,
      coeff_hSeries_eq_gpt_range R hn]

/-- Repaired smallest-part generating-series identity `\eqref{H-spt}` in `R⟦X⟧`, starting the
left-hand sum at `n ≥ 0` (`H(0) = 1`). -/
theorem hSeries_eq_spt_sum :
    hSeries R = 1 +
      (∑' m : ℕ, (X : R⟦X⟧) ^ (2 * m + 2) *
        (qPochInf (-((X : R⟦X⟧) ^ (2 * m + 4))) (X ^ 2) *
          qPochInf (-((X : R⟦X⟧) ^ (2 * m + 3))) (X ^ 2) ^ 2)) +
      (∑' m : ℕ, (X : R⟦X⟧) ^ (2 * m + 1) *
        (qPochInf (-((X : R⟦X⟧) ^ (2 * m + 2))) (X ^ 2) *
          qPochInf (-((X : R⟦X⟧) ^ (2 * m + 1))) (X ^ 2) *
          qPochInf (-((X : R⟦X⟧) ^ (2 * m + 3))) (X ^ 2))) +
      (∑' m : ℕ, (X : R⟦X⟧) ^ (2 * m + 1) *
        (qPochInf (-((X : R⟦X⟧) ^ (2 * m + 2))) (X ^ 2) *
          qPochInf (-((X : R⟦X⟧) ^ (2 * m + 3))) (X ^ 2) ^ 2)) := by
  ext n
  rw [map_add, map_add, map_add, coeff_hSeries,
    coeff_tsum_X_pow_mul_range 2 2 (by omega) (by omega),
    coeff_tsum_X_pow_mul_range 2 1 (by omega) (by omega),
    coeff_tsum_X_pow_mul_range 2 1 (by omega) (by omega)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [h_zero_eq]
  · have h1 : ∀ m ∈ Finset.range n,
        ((X : R⟦X⟧) ^ (2 * m + 2) *
          (qPochInf (-((X : R⟦X⟧) ^ (2 * m + 4))) (X ^ 2) *
            qPochInf (-((X : R⟦X⟧) ^ (2 * m + 3))) (X ^ 2) ^ 2)).coeff n =
          ((HMinSet n ⟨2 * m + 2, .blue⟩).card : R) := fun m _ ↦ by
      rw [← mk_card_HMinSet_even_blue, PowerSeries.coeff_mk]
    have h2 : ∀ m ∈ Finset.range n,
        ((X : R⟦X⟧) ^ (2 * m + 1) *
          (qPochInf (-((X : R⟦X⟧) ^ (2 * m + 2))) (X ^ 2) *
            qPochInf (-((X : R⟦X⟧) ^ (2 * m + 1))) (X ^ 2) *
            qPochInf (-((X : R⟦X⟧) ^ (2 * m + 3))) (X ^ 2))).coeff n =
          ((HMinSet n ⟨2 * m + 1, .red⟩).card : R) := fun m _ ↦ by
      rw [← mk_card_HMinSet_odd_red, PowerSeries.coeff_mk]
    have h3 : ∀ m ∈ Finset.range n,
        ((X : R⟦X⟧) ^ (2 * m + 1) *
          (qPochInf (-((X : R⟦X⟧) ^ (2 * m + 2))) (X ^ 2) *
            qPochInf (-((X : R⟦X⟧) ^ (2 * m + 3))) (X ^ 2) ^ 2)).coeff n =
          ((HMinSet n ⟨2 * m + 1, .blue⟩).card : R) := fun m _ ↦ by
      rw [← mk_card_HMinSet_odd_blue, PowerSeries.coeff_mk]
    rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h hn.ne'), zero_add,
      Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_congr rfl h3,
      H_eq_sum_minPart hn]
    push_cast; ring

/-- Infinite `q`-Pochhammer form of `\eqref{gen H}`:
`hSeries R = qPochInf (-X^2) (X^2) * qPochInf (-X) (X^2) ^ 2`. -/
theorem hSeries_eq_qPochInf :
    hSeries R =
      qPochInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2) * qPochInf (-(X : R⟦X⟧)) (X ^ 2) ^ 2 := by
  have he : qPochInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2) =
      ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * (n + 1))) := by
    rw [qPochInf_def]; congr 1; funext n
    rw [neg_mul, sub_neg_eq_add, ← pow_mul, ← pow_add, show 2 + 2 * n = 2 * (n + 1) by omega]
  have ho : qPochInf (-(X : R⟦X⟧)) (X ^ 2) = ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1)) := by
    rw [qPochInf_def]; congr 1; funext n
    rw [neg_mul, sub_neg_eq_add, ← pow_mul, ← pow_succ']
  rw [hSeries_eq_tprod, he, ho, mul_comm]

/-- Shifted infinite `q`-Pochhammer identity for `hSeries R - 1`. -/
theorem hSeries_sub_one_eq_qPochInf_sub_one :
    hSeries R - 1 =
      qPochInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2) * qPochInf (-(X : R⟦X⟧)) (X ^ 2) ^ 2 - 1 := by
  rw [hSeries_eq_qPochInf]

/-- Combined greatest-part form of `\eqref{gen H2}` in `R⟦X⟧`. -/
theorem h_gpt_combined_eq_hSeries_sub_one :
    (∑' m : ℕ, (X : R⟦X⟧) ^ (2 * m + 1) *
      QAnalogue.qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) m *
      QAnalogue.qPochhammer (-(X : R⟦X⟧)) (X ^ 2) (m + 1) ^ 2 *
      ((X : R⟦X⟧) + Ring.inverse (1 + (X : R⟦X⟧) ^ (2 * m + 1)) +
        Ring.inverse ((1 + (X : R⟦X⟧) ^ (2 * m + 1)) ^ 2))) = hSeries R - 1 := by
  have hsub := congrArg (· - (1 : R⟦X⟧)) (hSeries_eq_gpt_sum R)
  rw [add_assoc (1 : R⟦X⟧), add_assoc (1 : R⟦X⟧), add_sub_cancel_left] at hsub
  rw [hsub,
    tsum_add_tsum_of_coeff_zero _ _ (fun d ↦ d + 1)
      (fun _ _ _ ↦ coeff_X_pow_mul_eq_zero_of_lt (by omega) _)
      (fun _ _ _ ↦ coeff_X_pow_mul_eq_zero_of_lt (by omega) _),
    tsum_add_tsum_of_coeff_zero _ _ (fun d ↦ d + 1)
      (fun _ _ _ ↦ by rw [map_add, coeff_X_pow_mul_eq_zero_of_lt (by omega),
        coeff_X_pow_mul_eq_zero_of_lt (by omega), add_zero])
      (fun _ _ _ ↦ coeff_X_pow_mul_eq_zero_of_lt (by omega) _)]
  congr 1; funext m; exact (gpt_term_combine_h m).symm

/-- Repaired combined smallest-part form of `\eqref{gen H2}` in `R⟦X⟧`, using the corrected
denominator `(1 + X^{2m+1})(1 + X^{2m+2})`. -/
theorem h_spt_combined_eq_hSeries_sub_one :
    (∑' m : ℕ, (X : R⟦X⟧) ^ (2 * m + 1) *
      (qPochInf (-((X : R⟦X⟧) ^ (2 * m + 1))) (X ^ 2) *
        qPochInf (-((X : R⟦X⟧) ^ (2 * m + 2))) (X ^ 2) *
        qPochInf (-((X : R⟦X⟧) ^ (2 * m + 3))) (X ^ 2)) *
      (1 + Ring.inverse (1 + (X : R⟦X⟧) ^ (2 * m + 1)) +
        (X : R⟦X⟧) * Ring.inverse ((1 + (X : R⟦X⟧) ^ (2 * m + 1)) *
          (1 + (X : R⟦X⟧) ^ (2 * m + 2))))) = hSeries R - 1 := by
  have hsub := congrArg (· - (1 : R⟦X⟧)) (hSeries_eq_spt_sum R)
  rw [add_assoc (1 : R⟦X⟧), add_assoc (1 : R⟦X⟧), add_sub_cancel_left] at hsub
  rw [hsub,
    tsum_add_tsum_of_coeff_zero _ _ (fun d ↦ d + 1)
      (fun _ _ _ ↦ coeff_X_pow_mul_eq_zero_of_lt (by omega) _)
      (fun _ _ _ ↦ coeff_X_pow_mul_eq_zero_of_lt (by omega) _),
    tsum_add_tsum_of_coeff_zero _ _ (fun d ↦ d + 1)
      (fun _ _ _ ↦ by rw [map_add, coeff_X_pow_mul_eq_zero_of_lt (by omega),
        coeff_X_pow_mul_eq_zero_of_lt (by omega), add_zero])
      (fun _ _ _ ↦ coeff_X_pow_mul_eq_zero_of_lt (by omega) _)]
  congr 1; funext m; exact (spt_term_combine_h m).symm

/-- Repaired Section 5 `q`-series chain `\eqref{gen H2}` in `R⟦X⟧`. -/
theorem h_genH2_identities :
    (∑' m : ℕ, (X : R⟦X⟧) ^ (2 * m + 1) *
      QAnalogue.qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) m *
      QAnalogue.qPochhammer (-(X : R⟦X⟧)) (X ^ 2) (m + 1) ^ 2 *
      ((X : R⟦X⟧) + Ring.inverse (1 + (X : R⟦X⟧) ^ (2 * m + 1)) +
        Ring.inverse ((1 + (X : R⟦X⟧) ^ (2 * m + 1)) ^ 2))) =
    (∑' m : ℕ, (X : R⟦X⟧) ^ (2 * m + 1) *
      (qPochInf (-((X : R⟦X⟧) ^ (2 * m + 1))) (X ^ 2) *
        qPochInf (-((X : R⟦X⟧) ^ (2 * m + 2))) (X ^ 2) *
        qPochInf (-((X : R⟦X⟧) ^ (2 * m + 3))) (X ^ 2)) *
      (1 + Ring.inverse (1 + (X : R⟦X⟧) ^ (2 * m + 1)) +
        (X : R⟦X⟧) * Ring.inverse ((1 + (X : R⟦X⟧) ^ (2 * m + 1)) *
          (1 + (X : R⟦X⟧) ^ (2 * m + 2))))) ∧
    (∑' m : ℕ, (X : R⟦X⟧) ^ (2 * m + 1) *
      (qPochInf (-((X : R⟦X⟧) ^ (2 * m + 1))) (X ^ 2) *
        qPochInf (-((X : R⟦X⟧) ^ (2 * m + 2))) (X ^ 2) *
        qPochInf (-((X : R⟦X⟧) ^ (2 * m + 3))) (X ^ 2)) *
      (1 + Ring.inverse (1 + (X : R⟦X⟧) ^ (2 * m + 1)) +
        (X : R⟦X⟧) * Ring.inverse ((1 + (X : R⟦X⟧) ^ (2 * m + 1)) *
          (1 + (X : R⟦X⟧) ^ (2 * m + 2))))) =
    qPochInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2) * qPochInf (-(X : R⟦X⟧)) (X ^ 2) ^ 2 - 1 :=
  ⟨(h_gpt_combined_eq_hSeries_sub_one R).trans (h_spt_combined_eq_hSeries_sub_one R).symm,
    (h_spt_combined_eq_hSeries_sub_one R).trans (hSeries_sub_one_eq_qPochInf_sub_one R)⟩

end CommRingSectionFiveH

section FieldSectionFiveH
variable (K : Type*) [Field K] [TopologicalSpace K] [T2Space K]

/-- Combined greatest-part form of `\eqref{gen H2}` over a Hausdorff field `K`. -/
theorem h_gpt_combined_eq_hSeries_sub_one_inv :
    (∑' m : ℕ, (X : K⟦X⟧) ^ (2 * m + 1) *
      QAnalogue.qPochhammer (-((X : K⟦X⟧) ^ 2)) (X ^ 2) m *
      QAnalogue.qPochhammer (-(X : K⟦X⟧)) (X ^ 2) (m + 1) ^ 2 *
      ((X : K⟦X⟧) + (1 + (X : K⟦X⟧) ^ (2 * m + 1))⁻¹ +
        ((1 + (X : K⟦X⟧) ^ (2 * m + 1)) ^ 2)⁻¹)) = hSeries K - 1 := by
  rw [← h_gpt_combined_eq_hSeries_sub_one]
  congr 1; funext m
  rw [ringInverse_eq_inv_of_isUnit (isUnit_one_add_X_pow (by omega)),
    ringInverse_eq_inv_of_isUnit ((isUnit_one_add_X_pow (by omega)).pow 2)]

/-- Repaired combined smallest-part form of `\eqref{gen H2}` over a Hausdorff field `K`. -/
theorem h_spt_combined_eq_hSeries_sub_one_inv :
    (∑' m : ℕ, (X : K⟦X⟧) ^ (2 * m + 1) *
      (qPochInf (-((X : K⟦X⟧) ^ (2 * m + 1))) (X ^ 2) *
        qPochInf (-((X : K⟦X⟧) ^ (2 * m + 2))) (X ^ 2) *
        qPochInf (-((X : K⟦X⟧) ^ (2 * m + 3))) (X ^ 2)) *
      (1 + (1 + (X : K⟦X⟧) ^ (2 * m + 1))⁻¹ +
        (X : K⟦X⟧) * ((1 + (X : K⟦X⟧) ^ (2 * m + 1)) *
          (1 + (X : K⟦X⟧) ^ (2 * m + 2)))⁻¹)) = hSeries K - 1 := by
  rw [← h_spt_combined_eq_hSeries_sub_one]
  congr 1; funext m
  rw [ringInverse_eq_inv_of_isUnit (isUnit_one_add_X_pow (by omega)),
    ringInverse_eq_inv_of_isUnit
      ((isUnit_one_add_X_pow (by omega)).mul (isUnit_one_add_X_pow (by omega)))]

/-- Repaired Section 5 `q`-series chain `\eqref{gen H2}` over a Hausdorff field `K`. -/
theorem h_genH2_identities_inv :
    (∑' m : ℕ, (X : K⟦X⟧) ^ (2 * m + 1) *
      QAnalogue.qPochhammer (-((X : K⟦X⟧) ^ 2)) (X ^ 2) m *
      QAnalogue.qPochhammer (-(X : K⟦X⟧)) (X ^ 2) (m + 1) ^ 2 *
      ((X : K⟦X⟧) + (1 + (X : K⟦X⟧) ^ (2 * m + 1))⁻¹ +
        ((1 + (X : K⟦X⟧) ^ (2 * m + 1)) ^ 2)⁻¹)) =
    (∑' m : ℕ, (X : K⟦X⟧) ^ (2 * m + 1) *
      (qPochInf (-((X : K⟦X⟧) ^ (2 * m + 1))) (X ^ 2) *
        qPochInf (-((X : K⟦X⟧) ^ (2 * m + 2))) (X ^ 2) *
        qPochInf (-((X : K⟦X⟧) ^ (2 * m + 3))) (X ^ 2)) *
      (1 + (1 + (X : K⟦X⟧) ^ (2 * m + 1))⁻¹ +
        (X : K⟦X⟧) * ((1 + (X : K⟦X⟧) ^ (2 * m + 1)) *
          (1 + (X : K⟦X⟧) ^ (2 * m + 2)))⁻¹)) ∧
    (∑' m : ℕ, (X : K⟦X⟧) ^ (2 * m + 1) *
      (qPochInf (-((X : K⟦X⟧) ^ (2 * m + 1))) (X ^ 2) *
        qPochInf (-((X : K⟦X⟧) ^ (2 * m + 2))) (X ^ 2) *
        qPochInf (-((X : K⟦X⟧) ^ (2 * m + 3))) (X ^ 2)) *
      (1 + (1 + (X : K⟦X⟧) ^ (2 * m + 1))⁻¹ +
        (X : K⟦X⟧) * ((1 + (X : K⟦X⟧) ^ (2 * m + 1)) *
          (1 + (X : K⟦X⟧) ^ (2 * m + 2)))⁻¹)) =
    qPochInf (-((X : K⟦X⟧) ^ 2)) (X ^ 2) * qPochInf (-(X : K⟦X⟧)) (X ^ 2) ^ 2 - 1 :=
  ⟨(h_gpt_combined_eq_hSeries_sub_one_inv K).trans (h_spt_combined_eq_hSeries_sub_one_inv K).symm,
    (h_spt_combined_eq_hSeries_sub_one_inv K).trans (hSeries_sub_one_eq_qPochInf_sub_one K)⟩

end FieldSectionFiveH

/-! ### Disproofs of Literal Errata in `\eqref{H-gpt}`, `\eqref{H-spt}`, and `\eqref{gen H2}` -/

/-- Disproof of the literal statement of `\eqref{H-gpt}` (`GEA-MEL_2-color_even1colr.tex:469-472`)
starting the left-hand sum at `n ≥ 1`: at `coeff 0`, the LHS is `0` while the RHS is `1`. -/
theorem literal_H_gpt_false :
    hSeries ℤ - 1 ≠ 1 +
      (∑' m : ℕ, (X : ℤ⟦X⟧) ^ (2 * m + 2) *
        (QAnalogue.qPochhammer (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) m *
          QAnalogue.qPochhammer (-(X : ℤ⟦X⟧)) (X ^ 2) (m + 1) ^ 2)) +
      (∑' m : ℕ, (X : ℤ⟦X⟧) ^ (2 * m + 1) *
        (QAnalogue.qPochhammer (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) m *
          QAnalogue.qPochhammer (-(X : ℤ⟦X⟧)) (X ^ 2) m ^ 2)) +
      (∑' m : ℕ, (X : ℤ⟦X⟧) ^ (2 * m + 1) *
        (QAnalogue.qPochhammer (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) m *
          QAnalogue.qPochhammer (-(X : ℤ⟦X⟧)) (X ^ 2) (m + 1) *
          QAnalogue.qPochhammer (-(X : ℤ⟦X⟧)) (X ^ 2) m)) := by
  intro h
  have hc := congrArg (PowerSeries.coeff 0) h
  rw [← hSeries_eq_gpt_sum ℤ, map_sub, PowerSeries.coeff_one,
    ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0), coeff_hSeries, h_zero_eq] at hc
  norm_num at hc

/-- Disproof of the literal statement of `\eqref{H-spt}` (`GEA-MEL_2-color_even1colr.tex:475-478`)
starting the left-hand sum at `n ≥ 1`: at `coeff 0`, the LHS is `0` while the RHS is `1`. -/
theorem literal_H_spt_false :
    hSeries ℤ - 1 ≠ 1 +
      (∑' m : ℕ, (X : ℤ⟦X⟧) ^ (2 * m + 2) *
        (qPochInf (-((X : ℤ⟦X⟧) ^ (2 * m + 4))) (X ^ 2) *
          qPochInf (-((X : ℤ⟦X⟧) ^ (2 * m + 3))) (X ^ 2) ^ 2)) +
      (∑' m : ℕ, (X : ℤ⟦X⟧) ^ (2 * m + 1) *
        (qPochInf (-((X : ℤ⟦X⟧) ^ (2 * m + 2))) (X ^ 2) *
          qPochInf (-((X : ℤ⟦X⟧) ^ (2 * m + 1))) (X ^ 2) *
          qPochInf (-((X : ℤ⟦X⟧) ^ (2 * m + 3))) (X ^ 2))) +
      (∑' m : ℕ, (X : ℤ⟦X⟧) ^ (2 * m + 1) *
        (qPochInf (-((X : ℤ⟦X⟧) ^ (2 * m + 2))) (X ^ 2) *
          qPochInf (-((X : ℤ⟦X⟧) ^ (2 * m + 3))) (X ^ 2) ^ 2)) := by
  intro h
  have hc := congrArg (PowerSeries.coeff 0) h
  rw [← hSeries_eq_spt_sum ℤ, map_sub, PowerSeries.coeff_one,
    ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0), coeff_hSeries, h_zero_eq] at hc
  norm_num at hc

private theorem coeff_three_repaired_sub_literal_genH2 (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    ((hSeries R - 1).coeff 3) -
      (∑' m : ℕ, (X : R⟦X⟧) ^ (2 * m + 1) *
        (qPochInf (-((X : R⟦X⟧) ^ (2 * m + 1))) (X ^ 2) *
          qPochInf (-((X : R⟦X⟧) ^ (2 * m + 2))) (X ^ 2) *
          qPochInf (-((X : R⟦X⟧) ^ (2 * m + 3))) (X ^ 2)) *
        (1 + Ring.inverse (1 + (X : R⟦X⟧) ^ (2 * m + 1)) +
          (X : R⟦X⟧) * Ring.inverse ((1 + (X : R⟦X⟧) ^ (2 * m + 1)) *
            (1 + (X : R⟦X⟧) ^ (2 * m + 1))))).coeff 3 = 1 := by
  rw [← h_spt_combined_eq_hSeries_sub_one,
    coeff_tsum_range _ (fun d ↦ d)
      (fun d m hm ↦ by rw [mul_assoc]; exact coeff_X_pow_mul_eq_zero_of_lt (by omega) _) 3,
    coeff_tsum_range _ (fun d ↦ d)
      (fun d m hm ↦ by rw [mul_assoc]; exact coeff_X_pow_mul_eq_zero_of_lt (by omega) _) 3,
    ← Finset.sum_sub_distrib, Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_range_one]
  have hm12 : ∀ m : ℕ, 1 ≤ m →
      ((X : R⟦X⟧) ^ (2 * m + 1) *
        (qPochInf (-((X : R⟦X⟧) ^ (2 * m + 1))) (X ^ 2) *
          qPochInf (-((X : R⟦X⟧) ^ (2 * m + 2))) (X ^ 2) *
          qPochInf (-((X : R⟦X⟧) ^ (2 * m + 3))) (X ^ 2)) *
        (1 + Ring.inverse (1 + (X : R⟦X⟧) ^ (2 * m + 1)) +
          (X : R⟦X⟧) * Ring.inverse ((1 + (X : R⟦X⟧) ^ (2 * m + 1)) *
            (1 + (X : R⟦X⟧) ^ (2 * m + 2))))).coeff 3 -
      ((X : R⟦X⟧) ^ (2 * m + 1) *
        (qPochInf (-((X : R⟦X⟧) ^ (2 * m + 1))) (X ^ 2) *
          qPochInf (-((X : R⟦X⟧) ^ (2 * m + 2))) (X ^ 2) *
          qPochInf (-((X : R⟦X⟧) ^ (2 * m + 3))) (X ^ 2)) *
        (1 + Ring.inverse (1 + (X : R⟦X⟧) ^ (2 * m + 1)) +
          (X : R⟦X⟧) * Ring.inverse ((1 + (X : R⟦X⟧) ^ (2 * m + 1)) *
            (1 + (X : R⟦X⟧) ^ (2 * m + 1))))).coeff 3 = 0 := by
    intro m hm
    rw [← map_sub]
    set P : R⟦X⟧ := qPochInf (-((X : R⟦X⟧) ^ (2 * m + 1))) (X ^ 2) *
      qPochInf (-((X : R⟦X⟧) ^ (2 * m + 2))) (X ^ 2) *
      qPochInf (-((X : R⟦X⟧) ^ (2 * m + 3))) (X ^ 2)
    have hdiff : (X : R⟦X⟧) ^ (2 * m + 1) * P *
        (1 + Ring.inverse (1 + (X : R⟦X⟧) ^ (2 * m + 1)) +
          (X : R⟦X⟧) * Ring.inverse ((1 + (X : R⟦X⟧) ^ (2 * m + 1)) *
            (1 + (X : R⟦X⟧) ^ (2 * m + 2)))) -
        (X : R⟦X⟧) ^ (2 * m + 1) * P *
          (1 + Ring.inverse (1 + (X : R⟦X⟧) ^ (2 * m + 1)) +
            (X : R⟦X⟧) * Ring.inverse ((1 + (X : R⟦X⟧) ^ (2 * m + 1)) *
              (1 + (X : R⟦X⟧) ^ (2 * m + 1)))) =
        (X : R⟦X⟧) ^ (2 * m + 2) * (P * (Ring.inverse ((1 + (X : R⟦X⟧) ^ (2 * m + 1)) *
          (1 + (X : R⟦X⟧) ^ (2 * m + 2))) - Ring.inverse ((1 + (X : R⟦X⟧) ^ (2 * m + 1)) *
            (1 + (X : R⟦X⟧) ^ (2 * m + 1))))) := by
      rw [pow_succ (X : R⟦X⟧) (2 * m + 1)]; ring
    rw [hdiff]
    exact coeff_X_pow_mul_eq_zero_of_lt (by omega) _
  have hm1 := hm12 1 (by omega)
  have hm2 := hm12 2 (by omega)
  simp only [zero_add, Nat.reduceAdd]
  rw [hm1, hm2, zero_add, zero_add]
  set P0 : R⟦X⟧ := qPochInf (-(X : R⟦X⟧)) (X ^ 2) *
    qPochInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2) * qPochInf (-((X : R⟦X⟧) ^ 3)) (X ^ 2)
  set G1 : R⟦X⟧ := Ring.inverse ((1 + (X : R⟦X⟧)) * (1 + (X : R⟦X⟧) ^ 2))
  set G2 : R⟦X⟧ := Ring.inverse ((1 + (X : R⟦X⟧)) * (1 + (X : R⟦X⟧)))
  have hG1 : G1 * ((1 + (X : R⟦X⟧)) * (1 + (X : R⟦X⟧) ^ 2)) = 1 :=
    Ring.inverse_mul_cancel _ (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp))
  have hG2 : G2 * ((1 + (X : R⟦X⟧)) * (1 + (X : R⟦X⟧))) = 1 :=
    Ring.inverse_mul_cancel _ (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp))
  have hG1_0 : G1.coeff 0 = 1 := by
    have h := congrArg (PowerSeries.coeff 0) hG1
    simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h
  have hG2_0 : G2.coeff 0 = 1 := by
    have h := congrArg (PowerSeries.coeff 0) hG2
    simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h
  have hcoeff1 : ∀ f g : R⟦X⟧,
      (f * g).coeff 1 = f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 := by
    intro f g
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ f.coeff a * g.coeff b), Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self, add_comm]
  have hG1_1 : G1.coeff 1 = -1 := by
    have h := congrArg (PowerSeries.coeff 1) hG1
    have hexp : (1 + (X : R⟦X⟧)) * (1 + (X : R⟦X⟧) ^ 2) =
        1 + (X : R⟦X⟧) + (X : R⟦X⟧) ^ 2 + (X : R⟦X⟧) ^ 3 := by
      rw [pow_succ' (X : R⟦X⟧) 2]; ring
    rw [hexp, hcoeff1] at h
    have hcoeff_poly : (1 + (X : R⟦X⟧) + X ^ 2 + X ^ 3).coeff 0 = 1 ∧
        (1 + (X : R⟦X⟧) + X ^ 2 + X ^ 3).coeff 1 = 1 := by simp
    rw [hcoeff_poly.1, hcoeff_poly.2, hG1_0, one_mul, mul_one,
      PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (by decide))] at h
    exact eq_neg_of_add_eq_zero_right h
  have hG2_1 : G2.coeff 1 = -2 := by
    have h := congrArg (PowerSeries.coeff 1) hG2
    have hexp : (1 + (X : R⟦X⟧)) * (1 + (X : R⟦X⟧)) =
        1 + 2 * (X : R⟦X⟧) + (X : R⟦X⟧) ^ 2 := by ring
    rw [hexp, hcoeff1] at h
    have hcoeff_poly : (1 + 2 * (X : R⟦X⟧) + X ^ 2).coeff 0 = 1 ∧
        (1 + 2 * (X : R⟦X⟧) + X ^ 2).coeff 1 = 2 := by simp
    rw [hcoeff_poly.1, hcoeff_poly.2, hG2_0, one_mul, mul_one,
      PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (by decide))] at h
    exact eq_neg_of_add_eq_zero_right h
  have hP0_0 : P0.coeff 0 = 1 := by
    simp only [P0, PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
    rw [constantCoeff_qPochInf _ (by simp), constantCoeff_qPochInf _ (by simp),
      constantCoeff_qPochInf _ (by simp)]
    simp
  simp only [Nat.mul_zero, zero_add, pow_one]
  change ((X : R⟦X⟧) * P0 * (1 + Ring.inverse (1 + X) + X * G1)).coeff 3 -
    ((X : R⟦X⟧) * P0 * (1 + Ring.inverse (1 + X) + X * G2)).coeff 3 = 1
  have hdiff0 : (X : R⟦X⟧) * P0 * (1 + Ring.inverse (1 + (X : R⟦X⟧)) + (X : R⟦X⟧) * G1) -
      (X : R⟦X⟧) * P0 * (1 + Ring.inverse (1 + (X : R⟦X⟧)) + (X : R⟦X⟧) * G2) =
      (X : R⟦X⟧) ^ 2 * (P0 * (G1 - G2)) := by
    rw [pow_two (X : R⟦X⟧)]; ring
  rw [← map_sub, hdiff0, PowerSeries.coeff_X_pow_mul']
  simp only [show (2 : ℕ) ≤ 3 by omega, ↓reduceIte, Nat.reduceSub]
  rw [hcoeff1, map_sub, map_sub, hP0_0, hG1_0, hG2_0, hG1_1, hG2_1]
  ring

/-- Disproof of the literal middle equality in `\eqref{gen H2}`
(`GEA-MEL_2-color_even1colr.tex:480-486`) over `ℤ⟦X⟧`: the first sum (`hSeries ℤ - 1`) has
`coeff 3 = H 3 = 4`, whereas the literal middle sum with denominator
`(1 + q^{2n+1})(1 + q^{2n+1})` has `coeff 3 = 3`. -/
theorem literal_gen_H2_false :
    (∑' m : ℕ, (X : ℤ⟦X⟧) ^ (2 * m + 1) *
      QAnalogue.qPochhammer (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) m *
      QAnalogue.qPochhammer (-(X : ℤ⟦X⟧)) (X ^ 2) (m + 1) ^ 2 *
      ((X : ℤ⟦X⟧) + Ring.inverse (1 + (X : ℤ⟦X⟧) ^ (2 * m + 1)) +
        Ring.inverse ((1 + (X : ℤ⟦X⟧) ^ (2 * m + 1)) ^ 2))) ≠
    (∑' m : ℕ, (X : ℤ⟦X⟧) ^ (2 * m + 1) *
      (qPochInf (-((X : ℤ⟦X⟧) ^ (2 * m + 1))) (X ^ 2) *
        qPochInf (-((X : ℤ⟦X⟧) ^ (2 * m + 2))) (X ^ 2) *
        qPochInf (-((X : ℤ⟦X⟧) ^ (2 * m + 3))) (X ^ 2)) *
      (1 + Ring.inverse (1 + (X : ℤ⟦X⟧) ^ (2 * m + 1)) +
        (X : ℤ⟦X⟧) * Ring.inverse ((1 + (X : ℤ⟦X⟧) ^ (2 * m + 1)) *
          (1 + (X : ℤ⟦X⟧) ^ (2 * m + 1))))) := by
  intro h
  rw [h_gpt_combined_eq_hSeries_sub_one] at h
  have hlhs : (hSeries ℤ - 1).coeff 3 = 4 := by
    rw [map_sub, PowerSeries.coeff_one, ite_eq_right_iff.mpr (by decide), coeff_hSeries, H_three]
    norm_num
  have hsub := coeff_three_repaired_sub_literal_genH2 ℤ
  have hc := congrArg (PowerSeries.coeff 3) h
  rw [← hc, hlhs] at hsub
  norm_num at hsub

/-- Field form of `literal_gen_H2_false`: over any Hausdorff field `K`, the literal middle sum
in `\eqref{gen H2}` (`GEA-MEL_2-color_even1colr.tex:483`) differs from the first sum (their
difference at `coeff 3` is `1 ≠ 0` in `K`, corresponding to `4 ≠ 3` over `ℤ`). -/
theorem literal_gen_H2_field_false (K : Type*) [Field K] [TopologicalSpace K] [T2Space K] :
    (∑' m : ℕ, (X : K⟦X⟧) ^ (2 * m + 1) *
      QAnalogue.qPochhammer (-((X : K⟦X⟧) ^ 2)) (X ^ 2) m *
      QAnalogue.qPochhammer (-(X : K⟦X⟧)) (X ^ 2) (m + 1) ^ 2 *
      ((X : K⟦X⟧) + (1 + (X : K⟦X⟧) ^ (2 * m + 1))⁻¹ +
        ((1 + (X : K⟦X⟧) ^ (2 * m + 1)) ^ 2)⁻¹)) ≠
    (∑' m : ℕ, (X : K⟦X⟧) ^ (2 * m + 1) *
      (qPochInf (-((X : K⟦X⟧) ^ (2 * m + 1))) (X ^ 2) *
        qPochInf (-((X : K⟦X⟧) ^ (2 * m + 2))) (X ^ 2) *
        qPochInf (-((X : K⟦X⟧) ^ (2 * m + 3))) (X ^ 2)) *
      (1 + (1 + (X : K⟦X⟧) ^ (2 * m + 1))⁻¹ +
        (X : K⟦X⟧) * ((1 + (X : K⟦X⟧) ^ (2 * m + 1)) *
          (1 + (X : K⟦X⟧) ^ (2 * m + 1)))⁻¹)) := by
  intro h
  have h1 : (hSeries K - 1) =
      (∑' m : ℕ, (X : K⟦X⟧) ^ (2 * m + 1) *
        (qPochInf (-((X : K⟦X⟧) ^ (2 * m + 1))) (X ^ 2) *
          qPochInf (-((X : K⟦X⟧) ^ (2 * m + 2))) (X ^ 2) *
          qPochInf (-((X : K⟦X⟧) ^ (2 * m + 3))) (X ^ 2)) *
        (1 + Ring.inverse (1 + (X : K⟦X⟧) ^ (2 * m + 1)) +
          (X : K⟦X⟧) * Ring.inverse ((1 + (X : K⟦X⟧) ^ (2 * m + 1)) *
            (1 + (X : K⟦X⟧) ^ (2 * m + 1))))) := by
    rw [← h_gpt_combined_eq_hSeries_sub_one_inv, h]
    congr 1; funext m
    rw [ringInverse_eq_inv_of_isUnit (isUnit_one_add_X_pow (by omega)),
      ringInverse_eq_inv_of_isUnit
        ((isUnit_one_add_X_pow (by omega)).mul (isUnit_one_add_X_pow (by omega)))]
  have hsub := coeff_three_repaired_sub_literal_genH2 K
  have hc := congrArg (PowerSeries.coeff 3) h1
  rw [hc, sub_self] at hsub
  exact one_ne_zero hsub.symm

end SeriesDecompositionsH

end Papers.arxiv_2512_23391
