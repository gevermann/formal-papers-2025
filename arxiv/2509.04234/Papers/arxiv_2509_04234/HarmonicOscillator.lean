/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjaye Ramgoolam, Michał Studziński,
   "Simple harmonic oscillators from non-semisimple walled Brauer algebras", arXiv:2509.04234
   (v1), https://arxiv.org/abs/2509.04234. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04234.RedStructure
import Mathlib.Tactic

/-!
# Harmonic Oscillator Counting of Red Nodes in Restricted Bratteli Diagrams

This module formalizes Section 7 of Ramgoolam and Studziński
(`arXiv:2509.04234v1`, lines 1887–2140):

## Main declarations

* High-depth red-node summation formulas: `redNodeCountAtDelta_eq_sub`,
  `deepRedCount_eq_sum_delta` (`\eqref{Rdeps2}`), `deepRedCount_eq_sum_partitions`
  (repaired `\eqref{Rdeps1}`), `redNodeCount_eq_deepRedCount_of_le`, and `redNodeCount_deep`.
* Universal harmonic-oscillator Euler-product identities over any commutative binomial ring `R`:
  `deepRedSeries_eq_prod`, `univOscSeries_eq_prod`, `deepRedSeries_eq_univOscSeries`
  (`\eqref{genfunOsc}`, `\eqref{Zuniv}`, `\eqref{ResDeepUniv}`), and `coeff_univOscSeries`.
* Low-depth and piecewise red-node formulas: `sum_redNodeCountAtDelta_above`,
  `deepRedCount_eq_redNodeCount_add`, `redNodeCount_shallow`, `redNodeCount_piecewise`,
  `redNodeCount_piecewise_univOsc`, and `redNodeCount_piecewise_toNat` (`\eqref{RedsOscSum}`).
* `Δ = 1` red nodes strictly below depth `d`: `redNodeCountAbove_one` (`\eqref{Redsdpluniv}`),
  `redNodeCountAbove_zero_one` (`\eqref{Reds0pluniv}`), and coefficient forms.
* Exact numeric tables (`L1976–1999`): `deepRedCount_table_1_12`,
  `univOscSeries_coeff_table_1_12`, `redNodeCount_table_18`, `redNodeCount_table_19`,
  `redNodeCount_table_20`, and agreement/divergence checks.

## Source correspondence

* `arxiv-resubV4.tex` (`\label{sec:derSHO}`, `\eqref{Rdeps1}`,
  `\eqref{Rdeps2}`, `\eqref{genfunOsc}`, `\eqref{Zuniv}`, `\eqref{ResDeepUniv}`,
  `\eqref{RedsOscSum}`, `\eqref{Redsdpluniv}`, `\eqref{Reds0pluniv}`).

## Formalization Notes

* `\eqref{Rdeps1}` (`L1923`) prints `s - l_2` for the upper limit of `l_2` instead of `s - l_1`
  and omits the `\eqref{simpEq2}` constraint `\delta(s, l_1 + l_2 + 2k + \Delta)` (which is
  restored at `L1939`); `literal_Rdeps1_unconstrained_ne_at_two` (`s = 2`) and
  `literal_Rdeps1_upper_bound_ne_at_three` (`s = 3`) witness these discrepancies against
  `deepRedCount`, while `deepRedCount_eq_sum_partitions` proves the repaired identity.
-/

public section

namespace Papers.arxiv_2509_04234

open PowerSeries
open scoped Nat

/-! ### 1. High-Depth Red-Node Counting (`\eqref{Rdeps1}`, `\eqref{Rdeps2}`) -/

section HighDepthSums

/-- `redNodeCountAtDelta l d delta` depends only on `l - d` and `delta`. -/
theorem redNodeCountAtDelta_eq_sub (l d delta : ℕ) :
    redNodeCountAtDelta l d delta = redNodeCountAtDelta (l - d) 0 delta := by
  simp [redNodeCountAtDelta_def]

/-- `\eqref{Rdeps2}` (`L1928–1931`): explicit three-fold partition sum for `deepRedCount s`. -/
theorem deepRedCount_eq_sum_delta (s : ℕ) :
    deepRedCount s =
      ∑ delta ∈ Finset.Icc 1 s, ∑ k ∈ Finset.range ((s - delta) / 2 + 1),
        ∑ l1 ∈ Finset.range (s - delta - 2 * k + 1),
          partitionCount l1 * partitionCount (s - delta - 2 * k - l1) := by
  rw [deepRedCount_def]
  refine Finset.sum_congr rfl fun delta hdelta ↦ ?_
  have hmem := Finset.mem_Icc.mp hdelta
  rw [redNodeCountAtDelta_def, ite_eq_left (Finset.mem_Icc.mpr ⟨hmem.1, by omega⟩)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Nat.sub_zero, show s - 2 * k - delta = s - delta - 2 * k by omega]

private theorem deepRedCount_eq_sum_box (s : ℕ) :
    deepRedCount s =
      ∑ delta ∈ Finset.Icc 1 s, ∑ k ∈ Finset.range (s + 1),
        ∑ l1 ∈ Finset.range (s + 1), ∑ l2 ∈ Finset.range (s + 1),
          if l1 + l2 + 2 * k + delta = s then partitionCount l1 * partitionCount l2 else 0 := by
  rw [deepRedCount_eq_sum_delta]
  refine Finset.sum_congr rfl fun delta hdelta ↦ ?_
  have hdm := Finset.mem_Icc.mp hdelta
  rw [← Finset.sum_subset (Finset.range_mono (show (s - delta) / 2 + 1 ≤ s + 1 by omega))
      fun k _ hkn ↦ Finset.sum_eq_zero fun l1 _ ↦ Finset.sum_eq_zero fun l2 _ ↦
        ite_eq_right fun heq ↦ hkn (Finset.mem_range.mpr (by omega))]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkr := Finset.mem_range.mp hk
  rw [← Finset.sum_subset (Finset.range_mono (show s - delta - 2 * k + 1 ≤ s + 1 by omega))
      fun l1 _ hl1n ↦ Finset.sum_eq_zero fun l2 _ ↦
        ite_eq_right fun heq ↦ hl1n (Finset.mem_range.mpr (by omega))]
  refine Finset.sum_congr rfl fun l1 hl1 ↦ ?_
  have hl1r := Finset.mem_range.mp hl1
  rw [Finset.sum_eq_single (s - delta - 2 * k - l1)]
  · rw [ite_eq_left (by omega)]
  · exact fun l2 _ hne ↦ ite_eq_right fun heq ↦ hne (by omega)
  · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot

/-- Repaired `\eqref{Rdeps1}` (`L1923`, with upper bound `s - l1` and `\eqref{simpEq2}`
constraint `l1 + l2 + 2 * k + delta = s`). -/
theorem deepRedCount_eq_sum_partitions (s : ℕ) :
    deepRedCount s =
      ∑ l1 ∈ Finset.range (s + 1), ∑ l2 ∈ Finset.range (s - l1 + 1),
        ∑ delta ∈ Finset.Icc 1 (s - l1 - l2),
          ∑ k ∈ Finset.range ((s - l1 - l2 - delta) / 2 + 1),
            if l1 + l2 + 2 * k + delta = s then partitionCount l1 * partitionCount l2 else 0 := by
  rw [deepRedCount_eq_sum_box, Finset.sum_comm]
  have h1 : ∀ k ∈ Finset.range (s + 1),
      (∑ delta ∈ Finset.Icc 1 s, ∑ l1 ∈ Finset.range (s + 1), ∑ l2 ∈ Finset.range (s + 1),
        if l1 + l2 + 2 * k + delta = s then partitionCount l1 * partitionCount l2 else 0) =
      ∑ l1 ∈ Finset.range (s + 1), ∑ l2 ∈ Finset.range (s + 1), ∑ delta ∈ Finset.Icc 1 s,
        if l1 + l2 + 2 * k + delta = s then partitionCount l1 * partitionCount l2 else 0 :=
    fun _ _ ↦ by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l1 hl1 ↦ ?_
  have hl1r := Finset.mem_range.mp hl1
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun (_ : ℕ) _ ↦ Finset.sum_comm)]
  rw [← Finset.sum_subset (Finset.range_mono (show s - l1 + 1 ≤ s + 1 by omega))
      fun l2 _ hl2n ↦ Finset.sum_eq_zero fun delta _ ↦ Finset.sum_eq_zero fun k _ ↦
        ite_eq_right fun heq ↦ hl2n (Finset.mem_range.mpr (by omega))]
  refine Finset.sum_congr rfl fun l2 hl2 ↦ ?_
  have hl2r := Finset.mem_range.mp hl2
  rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (show s - l1 - l2 ≤ s by omega))
      fun delta hdm hdn ↦ Finset.sum_eq_zero fun k _ ↦
        ite_eq_right fun heq ↦ hdn (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hdm).1, by omega⟩)]
  refine Finset.sum_congr rfl fun delta hdm ↦ ?_
  have hd := Finset.mem_Icc.mp hdm
  rw [← Finset.sum_subset (Finset.range_mono
      (show (s - l1 - l2 - delta) / 2 + 1 ≤ s + 1 by omega)) fun k _ hkn ↦
      ite_eq_right fun heq ↦ hkn (Finset.mem_range.mpr (by omega))]

/-- High-depth equivalence (`L2013–2021`): when `l - d ≤ d`,
`redNodeCount l d = deepRedCount (l - d)`. -/
theorem redNodeCount_eq_deepRedCount_of_le {l d : ℕ} (hd : l - d ≤ d) :
    redNodeCount l d = deepRedCount (l - d) := by
  rw [redNodeCount_def, deepRedCount_def, min_eq_left hd]
  exact Finset.sum_congr rfl fun delta _ ↦ redNodeCountAtDelta_eq_sub l d delta

/-- High-depth equivalence in ceiling form: when `(l + 1) / 2 ≤ d`,
`redNodeCount l d = deepRedCount (l - d)`. -/
theorem redNodeCount_deep {l d : ℕ} (hd : (l + 1) / 2 ≤ d) :
    redNodeCount l d = deepRedCount (l - d) :=
  redNodeCount_eq_deepRedCount_of_le (by omega)

end HighDepthSums

/-! ### 2. Euler-Product Identity (`\eqref{genfunOsc}`, `\eqref{Zuniv}`, `\eqref{ResDeepUniv}`) -/

section EulerProduct

private theorem sum_range_ite_two_dvd {R : Type*} [AddCommMonoid R] (m : ℕ) (f : ℕ → R) :
    (∑ j ∈ Finset.range (m + 1), if 2 ∣ j then f j else 0) =
      ∑ k ∈ Finset.range (m / 2 + 1), f (2 * k) := by
  have hsub : (Finset.range (m / 2 + 1)).image (2 * ·) =
      (Finset.range (m + 1)).filter (2 ∣ ·) := by
    ext j; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter]
    exact ⟨fun ⟨k, hk, he⟩ ↦ ⟨by omega, he ▸ dvd_mul_right 2 k⟩,
      fun ⟨hj, k, he⟩ ↦ ⟨k, by omega, he.symm⟩⟩
  rw [← Finset.sum_filter, ← hsub, Finset.sum_image]
  exact fun _ _ _ _ hab ↦ by omega

/-- `\eqref{genfunOsc}` (`L1946–1952`): over any commutative binomial ring `R`, `deepRedSeries R`
equals `X * (1 - X)⁻¹ * (1 - X^2)⁻¹ * (∏_{i ≥ 1} (1 - X^i)⁻¹)^2`. -/
theorem deepRedSeries_eq_prod (R : Type*) [CommRing R] [BinomialRing R] :
    deepRedSeries R =
      PowerSeries.X * PowerSeries.invOneSubXPowBinomial 1 one_ne_zero (1 : R) *
        PowerSeries.invOneSubXPowBinomial 2 (by decide) (1 : R) *
        PowerSeries.eulerProdBinomial (fun _ ↦ (1 : R)) *
        PowerSeries.eulerProdBinomial (fun _ ↦ (1 : R)) := by
  let A : PowerSeries R := PowerSeries.invOneSubXPowBinomial 1 one_ne_zero (1 : R)
  let B : PowerSeries R := PowerSeries.invOneSubXPowBinomial 2 (by decide) (1 : R)
  let C : PowerSeries R := PowerSeries.eulerProdBinomial (fun _ ↦ (1 : R))
  have hA : ∀ n : ℕ, PowerSeries.coeff n A = 1 := fun n ↦ by
    simp [A, PowerSeries.invOneSubXPowBinomial_one_left, Ring.multichoose_one]
  have hB : ∀ n : ℕ, PowerSeries.coeff n B = if 2 ∣ n then 1 else 0 := fun n ↦ by
    simp [B, PowerSeries.coeff_invOneSubXPowBinomial, Ring.multichoose_one]
  have hC : ∀ n : ℕ, PowerSeries.coeff n C = (partitionCount n : R) := fun n ↦ by
    rw [partitionCount_def]; exact PowerSeries.coeff_eulerProdBinomial_one n
  rw [show PowerSeries.X * A * B * C * C = PowerSeries.X * (A * (B * (C * C))) by ring]
  ext s; rcases s with _ | n
  · simp [PowerSeries.coeff_zero_X_mul]
  · rw [coeff_deepRedSeries, PowerSeries.coeff_succ_X_mul, deepRedCount_eq_sum_delta,
      Nat.cast_sum, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_bij (fun delta _ ↦ delta - 1)
      (fun d hd ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hd; omega))
      (fun a ha b hb hab ↦ by
        have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
      (fun d' hd' ↦ ⟨d' + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos _,
        Nat.succ_le_of_lt (Finset.mem_range.mp hd')⟩, rfl⟩)
      fun delta hdelta ↦ ?_
    have hdm := Finset.mem_Icc.mp hdelta
    dsimp only
    rw [hA, one_mul, show n - (delta - 1) = n + 1 - delta by omega,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp_rw [hB, ite_mul, one_mul, zero_mul]
    rw [sum_range_ite_two_dvd (n + 1 - delta) (fun j ↦ PowerSeries.coeff (n + 1 - delta - j)
      (C * C)), Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.cast_sum]
    refine Finset.sum_congr rfl fun l1 _ ↦ ?_
    rw [hC, hC, Nat.cast_mul]

/-- Universal oscillator series `\eqref{Zuniv}` factored as
`X * (1 - X)⁻¹ * (1 - X^2)⁻¹ * (∏_{i ≥ 1} (1 - X^i)⁻¹)^2`. -/
theorem univOscSeries_eq_prod (R : Type*) [CommRing R] [BinomialRing R] :
    univOscSeries R =
      PowerSeries.X * PowerSeries.invOneSubXPowBinomial 1 one_ne_zero (1 : R) *
        PowerSeries.invOneSubXPowBinomial 2 (by decide) (1 : R) *
        PowerSeries.eulerProdBinomial (fun _ ↦ (1 : R)) ^ 2 := by
  rw [univOscSeries_def]
  have hcongr : PowerSeries.eulerProdBinomial (fun i ↦ (univOscExponent i : R)) =
      PowerSeries.eulerProdBinomial (Function.update (0 : ℕ → R) 1 1 +
        Function.update (0 : ℕ → R) 2 1 + (fun _ ↦ (1 : R)) + (fun _ ↦ (1 : R))) := by
    refine PowerSeries.eulerProdBinomial_congr fun i hi ↦ ?_
    rw [univOscExponent_def, ite_eq_right (by omega)]
    simp only [Pi.add_apply]
    rcases eq_or_ne i 1 with rfl | h1
    · simp only [Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 2),
        Pi.zero_apply]
      rw [ite_eq_left (by decide : 1 ≤ 2)]; norm_num
    · rcases eq_or_ne i 2 with rfl | h2
      · simp only [Function.update_self, Function.update_of_ne (by decide : (2 : ℕ) ≠ 1),
          Pi.zero_apply]
        rw [ite_eq_left (by decide : 2 ≤ 2)]; norm_num
      · simp only [ite_eq_right (by omega : ¬ i ≤ 2), Function.update_of_ne h1,
          Function.update_of_ne h2, Pi.zero_apply]
        norm_num
  rw [hcongr, PowerSeries.eulerProdBinomial_add, PowerSeries.eulerProdBinomial_add,
    PowerSeries.eulerProdBinomial_add, PowerSeries.eulerProdBinomial_update_zero 1 one_ne_zero,
    PowerSeries.eulerProdBinomial_update_zero 2 (by decide)]
  ring

/-- `\eqref{ResDeepUniv}` (`L1970–1974`): over any commutative binomial ring `R`,
`deepRedSeries R = univOscSeries R`. -/
theorem deepRedSeries_eq_univOscSeries (R : Type*) [CommRing R] [BinomialRing R] :
    deepRedSeries R = univOscSeries R := by
  rw [deepRedSeries_eq_prod, univOscSeries_eq_prod]; ring

/-- Exact coefficient identity `[X^s] univOscSeries R = (deepRedCount s : R)`. -/
theorem coeff_univOscSeries (R : Type*) [CommRing R] [BinomialRing R] (s : ℕ) :
    PowerSeries.coeff s (univOscSeries R) = (deepRedCount s : R) := by
  rw [← deepRedSeries_eq_univOscSeries, coeff_deepRedSeries]

/-- Constant coefficient `[X^0] univOscSeries R = 0`. -/
@[simp]
theorem coeff_univOscSeries_zero (R : Type*) [CommRing R] [BinomialRing R] :
    PowerSeries.coeff 0 (univOscSeries R) = 0 := by
  simp [coeff_univOscSeries]

end EulerProduct

/-! ### 3. Low-Depth and Piecewise Red-Node Formulas (`\eqref{RedsOscSum}`) -/

section LowDepthAndPiecewise

private theorem redNodeCountAtDelta_add_depth {l d D : ℕ} (hD : 1 ≤ D) :
    redNodeCountAtDelta l d (D + d) = redNodeCountAtDelta (l - 2 * d) 0 D := by
  rw [redNodeCountAtDelta_def, redNodeCountAtDelta_def]
  by_cases hle : D + d ≤ l - d
  · rw [ite_eq_left (Finset.mem_Icc.mpr ⟨by omega, hle⟩),
      ite_eq_left (Finset.mem_Icc.mpr ⟨hD, by omega⟩)]
    simp only [Nat.sub_zero]
    rw [show l - d - (D + d) = l - 2 * d - D by omega]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show l - d - 2 * k - (D + d) = l - 2 * d - 2 * k - D by omega]
  · rw [ite_eq_right (fun hm ↦ hle (Finset.mem_Icc.mp hm).2),
      ite_eq_right (fun hm ↦ hle (by have := (Finset.mem_Icc.mp hm).2; omega))]

/-- `\mathcal{R}_{12}(l, d)` (`L2033`, `L2049`): sum of `redNodeCountAtDelta l d delta` over
`d + 1 ≤ delta ≤ l - d` equals `deepRedCount (l - 2 * d)`. -/
theorem sum_redNodeCountAtDelta_above (l d : ℕ) :
    ∑ delta ∈ Finset.Icc (d + 1) (l - d), redNodeCountAtDelta l d delta =
      deepRedCount (l - 2 * d) := by
  rw [deepRedCount_def]
  by_cases hd : 2 * d ≤ l
  · refine Finset.sum_bij (fun delta _ ↦ delta - d)
      (fun d0 h0 ↦ Finset.mem_Icc.mpr (by obtain ⟨_, _⟩ := Finset.mem_Icc.mp h0; omega))
      (fun a ha b hb h ↦ by
        obtain ⟨_, _⟩ := Finset.mem_Icc.mp ha; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hb; omega)
      (fun D hD ↦ ⟨D + d, Finset.mem_Icc.mpr
        (by obtain ⟨_, _⟩ := Finset.mem_Icc.mp hD; omega), by omega⟩)
      fun delta hdelta ↦ ?_
    have hm := Finset.mem_Icc.mp hdelta
    rw [← redNodeCountAtDelta_add_depth (by omega : 1 ≤ delta - d), Nat.sub_add_cancel (by omega)]
  · rw [Finset.Icc_eq_empty (by omega), Finset.Icc_eq_empty (by omega),
      Finset.sum_empty, Finset.sum_empty]

/-- Additive decomposition `deepRedCount (l - d) = redNodeCount l d + deepRedCount (l - 2 * d)`
for `2 * d ≤ l` (`L2037`, `L2049`). -/
theorem deepRedCount_eq_redNodeCount_add {l d : ℕ} (hd : 2 * d ≤ l) :
    deepRedCount (l - d) = redNodeCount l d + deepRedCount (l - 2 * d) := by
  have hsplit : Finset.Icc 1 (l - d) = Finset.Icc 1 d ∪ Finset.Icc (d + 1) (l - d) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 d) (Finset.Icc (d + 1) (l - d)) := by
    rw [Finset.disjoint_left]
    intro x hx hy; have := Finset.mem_Icc.mp hx; have := Finset.mem_Icc.mp hy; omega
  rw [deepRedCount_def, hsplit, Finset.sum_union hdisj, redNodeCount_def,
    min_eq_right (by omega : d ≤ l - d), ← sum_redNodeCountAtDelta_above l d]
  congr 1 <;> exact Finset.sum_congr rfl fun delta _ ↦ (redNodeCountAtDelta_eq_sub l d delta).symm

/-- Low-depth formula (`L2053`): for `2 * d ≤ l`,
`redNodeCount l d = deepRedCount (l - d) - deepRedCount (l - 2 * d)`. -/
theorem redNodeCount_shallow {l d : ℕ} (hd : 2 * d ≤ l) :
    redNodeCount l d = deepRedCount (l - d) - deepRedCount (l - 2 * d) := by
  have h := deepRedCount_eq_redNodeCount_add hd; omega

/-- Piecewise formula `\eqref{RedsOscSum}` (`L2059–2068`) in terms of `deepRedCount`. -/
theorem redNodeCount_piecewise (l d : ℕ) :
    redNodeCount l d =
      if 2 * d ≤ l then deepRedCount (l - d) - deepRedCount (l - 2 * d)
      else deepRedCount (l - d) := by
  split_ifs with hd
  · exact redNodeCount_shallow hd
  · exact redNodeCount_eq_deepRedCount_of_le (by omega)

/-- Piecewise formula `\eqref{RedsOscSum}` over any commutative binomial ring `R` in terms of
`univOscSeries R`. -/
theorem redNodeCount_piecewise_univOsc (R : Type*) [CommRing R] [BinomialRing R] (l d : ℕ) :
    (redNodeCount l d : R) =
      if 2 * d ≤ l then
        PowerSeries.coeff (l - d) (univOscSeries R) -
          PowerSeries.coeff (l - 2 * d) (univOscSeries R)
      else PowerSeries.coeff (l - d) (univOscSeries R) := by
  rw [redNodeCount_piecewise]
  split_ifs with hd
  · have hle : deepRedCount (l - 2 * d) ≤ deepRedCount (l - d) := by
      have h := deepRedCount_eq_redNodeCount_add hd; omega
    rw [Nat.cast_sub hle, coeff_univOscSeries, coeff_univOscSeries]
  · rw [coeff_univOscSeries]

/-- Piecewise formula `\eqref{RedsOscSum}` using `d ≤ l / 2` and `.toNat` coefficients of
`univOscSeries ℤ`. -/
theorem redNodeCount_piecewise_toNat (l d : ℕ) :
    redNodeCount l d =
      if d ≤ l / 2 then
        (PowerSeries.coeff (l - d) (univOscSeries ℤ)).toNat -
          (PowerSeries.coeff (l - 2 * d) (univOscSeries ℤ)).toNat
      else (PowerSeries.coeff (l - d) (univOscSeries ℤ)).toNat := by
  rw [redNodeCount_piecewise, coeff_univOscSeries, coeff_univOscSeries]
  simp only [Int.toNat_natCast]
  by_cases hd : 2 * d ≤ l
  · rw [ite_eq_left hd, ite_eq_left (by omega)]
  · rw [ite_eq_right hd, ite_eq_right (by omega)]

end LowDepthAndPiecewise

/-! ### 4. `Δ = 1` Red Nodes Above Depth `d` (`\eqref{Redsdpluniv}`, `\eqref{Reds0pluniv}`) -/

section DeltaOneAbove

/-- `\eqref{Redsdpluniv}` (`L2127–2129`): `redNodeCountAbove l d 1 = deepRedCount (l - 1 - d)`. -/
theorem redNodeCountAbove_one (l d : ℕ) :
    redNodeCountAbove l d 1 = deepRedCount (l - 1 - d) := by
  rw [redNodeCountAbove_def, deepRedCount_def]
  by_cases hdl : d + 1 ≤ l - 1
  · refine Finset.sum_bij (fun d' _ ↦ d' - d)
      (fun d' h ↦ Finset.mem_Icc.mpr (by obtain ⟨a, b⟩ := Finset.mem_Icc.mp h; omega))
      (fun a ha b hb h ↦ by
        obtain ⟨_, _⟩ := Finset.mem_Icc.mp ha; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hb; omega)
      (fun t ht ↦ ⟨d + t, Finset.mem_Icc.mpr
        (by obtain ⟨_, _⟩ := Finset.mem_Icc.mp ht; omega), by omega⟩)
      fun d' hd' ↦ ?_
    have hm := Finset.mem_Icc.mp hd'
    rw [redNodeCountAtDelta_def, redNodeCountAtDelta_def,
      ite_eq_left (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩),
      ite_eq_left (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
    simp only [Nat.sub_zero]
    rw [show l - d' - 1 = l - 1 - d - (d' - d) by omega]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show l - d' - 2 * k - 1 = l - 1 - d - 2 * k - (d' - d) by omega]
  · rw [Finset.Icc_eq_empty (by omega), Finset.Icc_eq_empty (by omega),
      Finset.sum_empty, Finset.sum_empty]

/-- `\eqref{Reds0pluniv}` (`L2131–2135`): `redNodeCountAbove l 0 1 = deepRedCount (l - 1)`. -/
theorem redNodeCountAbove_zero_one (l : ℕ) :
    redNodeCountAbove l 0 1 = deepRedCount (l - 1) := by
  simpa using redNodeCountAbove_one l 0

/-- `\eqref{Redsdpluniv}` in terms of `univOscSeries R`. -/
theorem redNodeCountAbove_one_eq_coeff (R : Type*) [CommRing R] [BinomialRing R] (l d : ℕ) :
    (redNodeCountAbove l d 1 : R) = PowerSeries.coeff (l - 1 - d) (univOscSeries R) := by
  rw [redNodeCountAbove_one, coeff_univOscSeries]

/-- `\eqref{Reds0pluniv}` in terms of `univOscSeries R`. -/
theorem redNodeCountAbove_zero_one_eq_coeff (R : Type*) [CommRing R] [BinomialRing R] (l : ℕ) :
    (redNodeCountAbove l 0 1 : R) = PowerSeries.coeff (l - 1) (univOscSeries R) := by
  rw [redNodeCountAbove_zero_one, coeff_univOscSeries]

end DeltaOneAbove

/-! ### 5. Fast Partition DP, Case-1 `L1923` Checks, and Numeric Tables (`L1976–1999`) -/

section NumericalChecks

private def boundedPartCard (n k : ℕ) : ℕ :=
  Fintype.card { p : n.Partition // ∀ i ∈ p.parts, i ≤ k }

private theorem boundedPartCard_zero (n : ℕ) :
    boundedPartCard n 0 = if n = 0 then 1 else 0 := by
  rcases n with _ | m
  · rw [ite_eq_left rfl, boundedPartCard, Fintype.card_eq_one_iff]
    exact ⟨⟨default, fun _ h ↦ by simp at h⟩, fun ⟨p, _⟩ ↦ Subtype.ext (Subsingleton.elim _ _)⟩
  · rw [ite_eq_right (Nat.succ_ne_zero m), boundedPartCard, Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨p, hp⟩ ↦ ?_⟩
    have hne : p.parts ≠ 0 := fun h0 ↦ by have := p.parts_sum; simp [h0] at this
    obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero hne
    have := p.parts_pos hi; have := hp i hi; omega

private theorem boundedPartCard_succ (n k : ℕ) :
    boundedPartCard n (k + 1) =
      boundedPartCard n k + if k + 1 ≤ n then boundedPartCard (n - (k + 1)) (k + 1) else 0 := by
  by_cases hkn : k + 1 ≤ n
  · rw [ite_eq_left hkn]
    let eqv := Nat.Partition.partitionWithPartEquiv (Nat.succ_pos k) hkn
    let e : { p : n.Partition // ∀ i ∈ p.parts, i ≤ k + 1 } ≃
        { p : n.Partition // ∀ i ∈ p.parts, i ≤ k } ⊕
          { q : (n - (k + 1)).Partition // ∀ i ∈ q.parts, i ≤ k + 1 } :=
      { toFun := fun ⟨p, hp⟩ ↦
          if hk : k + 1 ∈ p.parts then
            Sum.inr ⟨eqv ⟨p, hk⟩, fun i hi ↦ hp i (p.parts.erase_subset _ hi)⟩
          else
            Sum.inl ⟨p, fun i hi ↦
              Nat.lt_succ_iff.mp (lt_of_le_of_ne (hp i hi) (by rintro rfl; exact hk hi))⟩
        invFun := Sum.elim
          (fun ⟨p, hp⟩ ↦ ⟨p, fun i hi ↦ (hp i hi).trans (Nat.le_succ k)⟩)
          (fun ⟨q, hq⟩ ↦ ⟨(eqv.symm q).1, fun i hi ↦ by
            have hmem : i ∈ (k + 1) ::ₘ q.parts := by simpa [eqv] using hi
            rcases Multiset.mem_cons.mp hmem with rfl | hqm
            · exact le_rfl
            · exact hq i hqm⟩)
        left_inv := fun ⟨p, hp⟩ ↦ by
          dsimp only; split_ifs with hk
          · dsimp only [Sum.elim]
            have h : (eqv.symm (eqv ⟨p, hk⟩)).1 = p :=
              congrArg Subtype.val (eqv.symm_apply_apply ⟨p, hk⟩)
            exact Subtype.ext h
          · rfl
        right_inv := by
          rintro (⟨p, hp⟩ | ⟨q, hq⟩)
          · have hnot : k + 1 ∉ p.parts := fun hk ↦ by have := hp (k + 1) hk; omega
            dsimp only [Sum.elim]; split_ifs; rfl
          · have hmem : k + 1 ∈ (eqv.symm q).1.parts := (eqv.symm q).2
            dsimp only [Sum.elim]; split_ifs
            congr 1; exact Subtype.ext (eqv.apply_symm_apply q) }
    rw [boundedPartCard, Fintype.card_congr e, Fintype.card_sum]; rfl
  · rw [ite_eq_right hkn]
    let e : { p : n.Partition // ∀ i ∈ p.parts, i ≤ k + 1 } ≃
        { p : n.Partition // ∀ i ∈ p.parts, i ≤ k } :=
      Equiv.subtypeEquivRight fun p ↦
        ⟨fun hp i hi ↦ by have := Nat.Partition.le_of_mem_parts hi; omega,
         fun hp i hi ↦ (hp i hi).trans (Nat.le_succ k)⟩
    rw [boundedPartCard, Fintype.card_congr e]; rfl

private theorem getD_append_lt_of_eq {xs ys : List ℕ} {i m : ℕ} (hm : xs.length = m)
    (hi : i < m) : (xs ++ ys).getD i 0 = xs.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hm ▸ hi)]

private theorem getD_append_self_eq {xs : List ℕ} {v m : ℕ} (hm : xs.length = m) :
    (xs ++ [v]).getD m 0 = v := by
  subst hm; simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl,
    Nat.sub_self]; rfl

private def dpExtend (w : ℕ) (prev : List ℕ) : ℕ → List ℕ
  | 0 => []
  | m + 1 =>
      let acc := dpExtend w prev m
      acc ++ [prev.getD m 0 + if w ≤ m then acc.getD (m - w) 0 else 0]

private theorem dpExtend_length (w : ℕ) (prev : List ℕ) (m : ℕ) :
    (dpExtend w prev m).length = m := by
  induction m with | zero => rfl | succ m ih => simp [dpExtend, ih]

private theorem dpExtend_getD_lt {w : ℕ} (hw : 1 ≤ w) (prev : List ℕ) :
    ∀ m n, n < m → (dpExtend w prev m).getD n 0 =
      prev.getD n 0 + if w ≤ n then (dpExtend w prev m).getD (n - w) 0 else 0 := by
  intro m; induction m with
  | zero => intro n hn; omega
  | succ m ih =>
    intro n hn
    have hlen : (dpExtend w prev m).length = m := dpExtend_length w prev m
    have hsub : ∀ k < m, (dpExtend w prev (m + 1)).getD k 0 = (dpExtend w prev m).getD k 0 :=
      fun k hk ↦ getD_append_lt_of_eq hlen hk
    by_cases hnm : n < m
    · rw [hsub n hnm, ih n hnm]
      split_ifs <;> [exact congrArg _ (hsub (n - w) (by omega)).symm; rfl]
    · have hnm_eq : n = m := by omega
      subst hnm_eq
      rw [show (dpExtend w prev (n + 1)).getD n 0 =
        prev.getD n 0 + if w ≤ n then (dpExtend w prev n).getD (n - w) 0 else 0 from
          getD_append_self_eq hlen]
      split_ifs <;> [exact congrArg _ (hsub (n - w) (by omega)).symm; rfl]

private def partDPList : ℕ → List ℕ
  | 0 => 1 :: List.replicate 20 0
  | k + 1 => dpExtend (k + 1) (partDPList k) 21

private theorem partDPList_getD (k : ℕ) :
    ∀ n ≤ 20, (partDPList k).getD n 0 = boundedPartCard n k := by
  induction k with
  | zero =>
    intro n hn; rw [boundedPartCard_zero]
    rcases n with _ | m
    · rfl
    · simp only [partDPList, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
        List.getElem?_replicate, ite_eq_left (by omega : m < 20), Option.getD_some,
        ite_eq_right (Nat.succ_ne_zero m)]
  | succ k ih =>
    intro n hn; induction n using Nat.strong_induction_on with
    | _ n ihn =>
      rw [partDPList, dpExtend_getD_lt (Nat.succ_pos k) _ 21 n (by omega), ih n hn,
        boundedPartCard_succ]
      split_ifs with hkn
      · rw [← partDPList, ihn (n - (k + 1)) (by omega) (by omega)]
      · rfl

private def partTable : List ℕ :=
  [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627]

private theorem partDPList_20 : partDPList 20 = partTable := by decide

private theorem partitionCount_eq_partTable {n : ℕ} (hn : n ≤ 20) :
    partitionCount n = partTable.getD n 0 := by
  have heq : partitionCount n = boundedPartCard n 20 := by
    rw [partitionCount_def, boundedPartCard]
    exact Fintype.card_congr
      { toFun := fun p ↦ ⟨p, fun _ hi ↦ (Nat.Partition.le_of_mem_parts hi).trans hn⟩
        invFun := Subtype.val, left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [heq, ← partDPList_getD 20 n hn, partDPList_20]

private def foldSum : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => foldSum n f + f n

private theorem foldSum_eq_sum_range (n : ℕ) (f : ℕ → ℕ) :
    foldSum n f = ∑ i ∈ Finset.range n, f i := by
  induction n with | zero => simp [foldSum] | succ n ih => rw [foldSum, ih, Finset.sum_range_succ]

private theorem sum_Icc_one_eq_foldSum (n : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ Finset.Icc 1 n, f i) = foldSum n (fun i ↦ f (i + 1)) := by
  rw [foldSum_eq_sum_range]
  refine Finset.sum_bij (fun i _ ↦ i - 1)
    (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega))
    (fun a ha b hb hab ↦ by
      have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
    (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos _,
      Nat.succ_le_of_lt (Finset.mem_range.mp hj)⟩, rfl⟩)
    fun i hi ↦ by rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hi).1]

private def fastDeepRed (s : ℕ) : ℕ :=
  foldSum s fun dm ↦ let delta := dm + 1; foldSum ((s - delta) / 2 + 1) fun k ↦
    foldSum (s - delta - 2 * k + 1) fun l1 ↦
      partTable.getD l1 0 * partTable.getD (s - delta - 2 * k - l1) 0

private theorem deepRedCount_eq_fastDeepRed {s : ℕ} (hs : s ≤ 19) :
    deepRedCount s = fastDeepRed s := by
  rw [deepRedCount_eq_sum_delta, sum_Icc_one_eq_foldSum]
  unfold fastDeepRed; congr 1; ext dm; rw [foldSum_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [foldSum_eq_sum_range]
  refine Finset.sum_congr rfl fun l1 hl1 ↦ ?_
  have := Finset.mem_range.mp hl1
  rw [partitionCount_eq_partTable (by omega), partitionCount_eq_partTable (by omega)]

private def deepRedTable : List ℕ :=
  [0, 1, 3, 9, 21, 47, 95, 186, 344, 620, 1078, 1835, 3045, 4967, 7947, 12534, 19470, 29879,
    45285, 67924]

private theorem fastDeepRed_table : (List.range 20).map fastDeepRed = deepRedTable := by decide

private theorem deepRedCount_eq_deepRedTable {s : ℕ} (hs : s ≤ 19) :
    deepRedCount s = deepRedTable.getD s 0 := by
  rw [deepRedCount_eq_fastDeepRed hs, ← fastDeepRed_table, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range (by omega)]; rfl

private def fastRedNodeCount (l d : ℕ) : ℕ :=
  if 2 * d ≤ l then deepRedTable.getD (l - d) 0 - deepRedTable.getD (l - 2 * d) 0
  else deepRedTable.getD (l - d) 0

private theorem redNodeCount_eq_fast {l d : ℕ} (hl : l - d ≤ 19) :
    redNodeCount l d = fastRedNodeCount l d := by
  rw [redNodeCount_piecewise, fastRedNodeCount]; split_ifs
  · rw [deepRedCount_eq_deepRedTable (by omega), deepRedCount_eq_deepRedTable (by omega)]
  · rw [deepRedCount_eq_deepRedTable (by omega)]

/-- Discrepancy at `s = 2` for literal `L1923` without the `\eqref{simpEq2}` constraint: the
unconstrained sum gives `4`, whereas `deepRedCount 2 = 3`. -/
theorem literal_Rdeps1_unconstrained_ne_at_two :
    (∑ l1 ∈ Finset.range 3, ∑ l2 ∈ Finset.range (2 - l1 + 1),
      ∑ delta ∈ Finset.Icc 1 (2 - l1 - l2),
        Finset.sum (Finset.range ((2 - l1 - l2 - delta) / 2 + 1))
          (fun _ ↦ partitionCount l1 * partitionCount l2)) ≠ deepRedCount 2 := by
  have hL : ∀ l1 ∈ Finset.range 3, ∀ l2 ∈ Finset.range (2 - l1 + 1),
      partitionCount l1 * partitionCount l2 = partTable.getD l1 0 * partTable.getD l2 0 := by
    intro l1 hl1 l2 hl2
    have := Finset.mem_range.mp hl1; have := Finset.mem_range.mp hl2
    rw [partitionCount_eq_partTable (by omega), partitionCount_eq_partTable (by omega)]
  rw [Finset.sum_congr rfl fun l1 hl1 ↦ Finset.sum_congr rfl fun l2 hl2 ↦
      Finset.sum_congr rfl fun delta _ ↦ Finset.sum_congr rfl fun _ _ ↦ hL l1 hl1 l2 hl2,
    deepRedCount_eq_deepRedTable (by decide)]
  decide

/-- Discrepancy at `s = 3` for the literal `l_2 ≤ s - l_2` upper limit in `L1923` (even with the
`\eqref{simpEq2}` constraint): restricting `l_2 ≤ 3 - l_2` gives `7`, whereas
`deepRedCount 3 = 9`. -/
theorem literal_Rdeps1_upper_bound_ne_at_three :
    (∑ l1 ∈ Finset.range 4, ∑ l2 ∈ (Finset.range 4).filter (fun l2 ↦ l2 ≤ 3 - l2),
      ∑ delta ∈ Finset.Icc 1 (3 - l1 - l2), ∑ k ∈ Finset.range ((3 - l1 - l2 - delta) / 2 + 1),
        if l1 + l2 + 2 * k + delta = 3 then partitionCount l1 * partitionCount l2 else 0) ≠
      deepRedCount 3 := by
  have hL : ∀ l1 ∈ Finset.range 4, ∀ l2 ∈ (Finset.range 4).filter (fun l2 ↦ l2 ≤ 3 - l2),
      ∀ delta k, (if l1 + l2 + 2 * k + delta = 3 then partitionCount l1 * partitionCount l2
        else 0) = if l1 + l2 + 2 * k + delta = 3 then
          partTable.getD l1 0 * partTable.getD l2 0 else 0 := by
    intro l1 hl1 l2 hl2 delta k
    have := Finset.mem_range.mp hl1
    have := Finset.mem_range.mp (Finset.mem_filter.mp hl2).1
    rw [partitionCount_eq_partTable (by omega), partitionCount_eq_partTable (by omega)]
  rw [Finset.sum_congr rfl fun l1 hl1 ↦ Finset.sum_congr rfl fun l2 hl2 ↦
      Finset.sum_congr rfl fun delta _ ↦ Finset.sum_congr rfl fun k _ ↦ hL l1 hl1 l2 hl2 delta k,
    deepRedCount_eq_deepRedTable (by decide)]
  decide

/-- First 12 terms of `Z_univ(s) = deepRedCount s` (`L1993–1995`). -/
theorem deepRedCount_table_1_12 :
    (List.range' 1 12).map deepRedCount =
      [1, 3, 9, 21, 47, 95, 186, 344, 620, 1078, 1835, 3045] := by
  rw [List.map_congr_left fun s hs ↦ deepRedCount_eq_deepRedTable
    (by rcases List.mem_range'.mp hs with ⟨i, hi, rfl⟩; omega)]; decide

/-- First 12 coefficients of `univOscSeries R` over any commutative binomial ring `R`
(`L1993–1995`). -/
theorem univOscSeries_coeff_table_1_12 (R : Type*) [CommRing R] [BinomialRing R] :
    (List.range' 1 12).map (fun s ↦ PowerSeries.coeff s (univOscSeries R)) =
      ([1, 3, 9, 21, 47, 95, 186, 344, 620, 1078, 1835, 3045] : List ℕ).map Nat.cast := by
  rw [List.map_congr_left fun s _ ↦ coeff_univOscSeries R s]
  simpa only [List.map_map, Function.comp_def] using
    congrArg (List.map (Nat.cast : ℕ → R)) deepRedCount_table_1_12

/-- Red-node counts `s ↦ redNodeCount 18 (18 - s)` for `s = 1..17` (`L1976–1979`). -/
theorem redNodeCount_table_18 :
    (List.range' 1 17).map (fun s ↦ redNodeCount 18 (18 - s)) =
      [1, 3, 9, 21, 47, 95, 186, 344, 620, 1075, 1814, 2950, 4623, 6869, 9489, 11523, 10409] := by
  rw [List.map_congr_left fun _ _ ↦ redNodeCount_eq_fast (by omega)]; decide

/-- Red-node counts `s ↦ redNodeCount 19 (19 - s)` for `s = 1..18` (`L1987–1990`). -/
theorem redNodeCount_table_19 :
    (List.range' 1 18).map (fun s ↦ redNodeCount 19 (19 - s)) =
      [1, 3, 9, 21, 47, 95, 186, 344, 620, 1077, 1826, 2998, 4781, 7327, 10699, 14503, 17345,
        15406] := by
  rw [List.map_congr_left fun _ _ ↦ redNodeCount_eq_fast (by omega)]; decide

/-- Red-node counts `s ↦ redNodeCount 20 (20 - s)` for `s = 1..19` (`L1981–1984`). -/
theorem redNodeCount_table_20 :
    (List.range' 1 19).map (fun s ↦ redNodeCount 20 (20 - s)) =
      [1, 3, 9, 21, 47, 95, 186, 344, 620, 1078, 1832, 3024, 4872, 7603, 11456, 16425, 21932,
        25815, 22639] := by
  rw [List.map_congr_left fun s hs ↦ redNodeCount_eq_fast
    (by rcases List.mem_range'.mp hs with ⟨i, hi, rfl⟩; omega)]; decide

/-- Agreement of `l = 18` (`s = 1..9`), `l = 19` (`s = 1..9`), and `l = 20` (`s = 1..10`) with
`deepRedCount`, and first divergence at `s = 10` (`l = 18, 19`) and `s = 11` (`l = 20`)
(`L1997–1998`). -/
theorem redNodeCount_agreement_and_divergence :
    (∀ s, 1 ≤ s → s ≤ 9 → redNodeCount 18 (18 - s) = deepRedCount s) ∧
      (∀ s, 1 ≤ s → s ≤ 9 → redNodeCount 19 (19 - s) = deepRedCount s) ∧
      (∀ s, 1 ≤ s → s ≤ 10 → redNodeCount 20 (20 - s) = deepRedCount s) ∧
      redNodeCount 18 (18 - 10) ≠ deepRedCount 10 ∧
      redNodeCount 19 (19 - 10) ≠ deepRedCount 10 ∧
      redNodeCount 20 (20 - 11) ≠ deepRedCount 11 := by
  refine ⟨fun s hs1 hs9 ↦ ?_, fun s hs1 hs9 ↦ ?_, fun s hs1 hs10 ↦ ?_, ?_, ?_, ?_⟩
  · simpa [show 18 - (18 - s) = s by omega] using
      redNodeCount_eq_deepRedCount_of_le (l := 18) (d := 18 - s) (by omega)
  · simpa [show 19 - (19 - s) = s by omega] using
      redNodeCount_eq_deepRedCount_of_le (l := 19) (d := 19 - s) (by omega)
  · simpa [show 20 - (20 - s) = s by omega] using
      redNodeCount_eq_deepRedCount_of_le (l := 20) (d := 20 - s) (by omega)
  · rw [redNodeCount_eq_fast (by decide), deepRedCount_eq_deepRedTable (by decide)]; decide
  · rw [redNodeCount_eq_fast (by decide), deepRedCount_eq_deepRedTable (by decide)]; decide
  · rw [redNodeCount_eq_fast (by decide), deepRedCount_eq_deepRedTable (by decide)]; decide

end NumericalChecks

end Papers.arxiv_2509_04234
