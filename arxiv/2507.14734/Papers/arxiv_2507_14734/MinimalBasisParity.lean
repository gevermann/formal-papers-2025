module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnaswami Alladi, "Basis partitions and
   their signature", arXiv:2507.14734, https://arxiv.org/abs/2507.14734. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2507_14734.MinimalBasisSeries
public import Papers.arxiv_2507_14734.TwoModularSeries
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generating Series Identities, Minimal-Basis Parity Theorem, and Andrews' Series

Establishes the $\zeta$-refined and unrefined generating series identities (`eq:9.9`, `eq:9.10`)
for minimal basis partitions in $P_{o,d}$, their partial-theta collapse at $\zeta = -1$
(`eq:9.14`), the repaired minimal-basis parity theorem for all $n \in \mathbb{N}$ together with
its $n \ge 1$ restriction and verified $n = 0$ boundary case, and Andrews' bivariate basis-partition
series $G(a, z; X)$ (`eq:9.17`).

## Main declarations

- `Papers.«arxiv-2507.14734».eq_9_9_minBasis2Mod_coeff`,
  `Papers.«arxiv-2507.14734».eq_9_10_minBasis2Mod_refined_coeff`: unrefined and $\zeta$-refined
  generating series identities for minimal basis partitions in $P_{o,d}$.
- `Papers.«arxiv-2507.14734».eq_9_14_minBasis_parity_collapse`,
  `Papers.«arxiv-2507.14734».theorem_13_repaired`,
  `Papers.«arxiv-2507.14734».theorem_13_pos`,
  `Papers.«arxiv-2507.14734».erratum_thm_13_zero`: series collapse at $\zeta = -1$, repaired
  minimal-basis parity theorem for all $n \in \mathbb{N}$, positive-$n$ restriction, and verified
  $n = 0$ counterexample.
- `Papers.«arxiv-2507.14734».andrewsSeriesGDurfee`,
  `Papers.«arxiv-2507.14734».eq_9_17_andrews_at_zero`,
  `Papers.«arxiv-2507.14734».eq_9_17_andrews_at_one`: Andrews' series $G(a, z; X)$ and its $z = 0$
  and $a = 1$ specializations.

## Source correspondence

Corresponds to Section 9 (`eq:9.9`, `eq:9.10`, `eq:9.14`–`eq:9.17`, `thm:13`) of K. Alladi,
*Basis partitions and their signature* (`arXiv:2507.14734v2`).

## Formalization notes

Equation (9.14) collapses the minimal-basis $\ell$-signature series at $\zeta = -1$ to
$1 + \sum_{k=1}^\infty q^{2k^2 - 1}$, whose constant term is $1$ at $n = 0$. In the prose
statement of the minimal-basis parity theorem immediately below, the constant term $1$ at $n = 0$
(from the empty partition $\emptyset$) is inadvertently omitted: $M_e(0) - M_o(0) = 1 - 0 = 1$,
whereas $2k^2 - 1 = 0$ has no integer solution (`erratum_thm_13_zero`). Both `theorem_13_repaired`
(all $n \in \mathbb{N}$) and `theorem_13_pos` ($n \ge 1$) are proved. See
`Papers/arxiv-2507.14734/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2507_14734

open Finset
open scoped PowerSeries

private theorem minBasis_refined_lhs_eq {R : Type*} [CommRing R] (n : ℕ) (ζ : R) :
    (∑ j ∈ Finset.range (n + 1), (minBasis2ModLSigCount n j : R) * ζ ^ j) =
      ∑ h ∈ (Finset.univ : Finset {h : TwoModGraph // h.IsBasis2Mod ∧ h.size = n}).filter
          (fun h ↦ h.1.IsMinBasis2Mod),
        ζ ^ h.1.lsig2Mod := by
  classical
  have hbij : ∀ j : ℕ,
      minBasis2ModLSigCount n j =
        ((Finset.univ : Finset {h : TwoModGraph // h.IsBasis2Mod ∧ h.size = n}).filter
          fun h ↦ h.1.IsMinBasis2Mod ∧ h.1.lsig2Mod = j).card := by
    intro j
    rw [minBasis2ModLSigCount_def]
    symm
    refine Finset.card_bij (fun h _ ↦ (basis2ModGraphEquiv n h).1) ?_ ?_ ?_
    · intro h hh
      rw [Finset.mem_filter] at hh ⊢
      let p := basis2ModGraphEquiv n h
      have heq : twoModOfOddDistinct p.1 p.2.choose = h.1 :=
        twoModOfOddDistinct_basis2ModGraphEquiv n h
      exact ⟨Finset.mem_univ _, p.2.choose, heq ▸ hh.2.1, heq ▸ hh.2.2⟩
    · intro h₁ _ h₂ _ heq
      exact (basis2ModGraphEquiv n).injective (Subtype.ext heq)
    · intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨hp_odd, hmin, hlsig⟩ := hp.2
      refine ⟨⟨twoModOfOddDistinct p hp_odd, hmin.isBasis2Mod,
          size_twoModOfOddDistinct p hp_odd⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmin, hlsig⟩, ?_⟩
      exact basis2ModGraphEquiv_of_oddDistinct n p hp_odd hmin.isBasis2Mod
  simp_rw [hbij]
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset {h : TwoModGraph // h.IsBasis2Mod ∧ h.size = n}).filter
      fun h ↦ h.1.IsMinBasis2Mod)
    (g := fun h ↦ h.1.lsig2Mod)
    (t := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.filter_filter]
    have hc : ∑ h ∈ Finset.univ.filter
        (fun h : {h : TwoModGraph // h.IsBasis2Mod ∧ h.size = n} ↦
          h.1.IsMinBasis2Mod ∧ h.1.lsig2Mod = j), ζ ^ h.1.lsig2Mod =
        ∑ _h ∈ Finset.univ.filter
          (fun h : {h : TwoModGraph // h.IsBasis2Mod ∧ h.size = n} ↦
            h.1.IsMinBasis2Mod ∧ h.1.lsig2Mod = j), ζ ^ j :=
      Finset.sum_congr rfl fun h hh ↦ by rw [(Finset.mem_filter.mp hh).2.2]
    rw [hc, Finset.sum_const, nsmul_eq_mul]
  · intro h _
    rw [Finset.mem_range]
    have hle_d : h.1.lsig2Mod ≤ h.1.durfee := by
      rw [h.1.lsig2Mod_eq_coords]
      calc _ ≤ (Finset.Icc 1 h.1.durfee).card := Finset.card_filter_le _ _
        _ = h.1.durfee := by simp
    have hsz := h.1.size_add_durfeeOne_eq_coords
    rw [h.2.2] at hsz
    cases hd1 : h.1.durfeeOne
    · simp only [hd1, Bool.false_eq_true, ↓reduceIte, add_zero] at hsz
      have : h.1.durfee ≤ 2 * h.1.durfee ^ 2 := by nlinarith
      omega
    · have hk := ((h.1.durfeeOne_eq_true).mp hd1).1
      simp only [hd1, ↓reduceIte] at hsz
      have : h.1.durfee + 1 ≤ 2 * h.1.durfee ^ 2 := by nlinarith
      omega

/-- Coefficientwise form of the $\zeta$-refined generating series for minimal basis partitions in
$P_{o,d}$:
$\sum_{j=0}^n b_m(n; j) \zeta^j =
\mathbf{1}_{n=0} + \sum_{k=1}^n [X^n] \mathrm{MinCase1}_k(\zeta) +
\sum_{k=1}^n [X^n] \mathrm{MinCase2}_k(\zeta)$. -/
theorem eq_9_10_minBasis2Mod_refined_coeff {R : Type*} [CommRing R] (n : ℕ) (ζ : R) :
    (∑ j ∈ Finset.range (n + 1), (minBasis2ModLSigCount n j : R) * ζ ^ j) =
      (if n = 0 then 1 else 0) +
        (∑ k ∈ Finset.Icc 1 n, (minBasis2ModCase1Series R k ζ).coeff n) +
        ∑ k ∈ Finset.Icc 1 n, (minBasis2ModCase2Series R k ζ).coeff n := by
  classical
  rw [minBasis_refined_lhs_eq]
  by_cases hn0 : n = 0
  · subst hn0
    simp only [↓reduceIte, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, add_zero]
    let h₀ : {h : TwoModGraph // h.IsBasis2Mod ∧ h.size = 0} :=
      ⟨TwoModGraph.ofCoords 0 false (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ false) (fun _ ↦ false)
        (fun h ↦ Bool.noConfusion h),
        by rw [TwoModGraph.isBasis2Mod_iff_coords, TwoModGraph.durfee_ofCoords]; simp,
        by
          have hs := (TwoModGraph.ofCoords 0 false (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ false)
            (fun _ ↦ false) (fun h ↦ Bool.noConfusion h)).size_add_durfeeOne_eq_coords
          rw [TwoModGraph.durfee_ofCoords, TwoModGraph.durfeeOne_ofCoords] at hs
          simpa using hs⟩
    have hset : (Finset.univ : Finset {h : TwoModGraph // h.IsBasis2Mod ∧ h.size = 0}).filter
        (fun h ↦ h.1.IsMinBasis2Mod) = {h₀} := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _
        apply Subtype.ext
        have hsz := h.1.size_add_durfeeOne_eq_coords
        rw [h.2.2] at hsz
        have hd0 : h.1.durfee = 0 := by
          cases hd1 : h.1.durfeeOne
          · simp only [hd1, Bool.false_eq_true, ↓reduceIte, add_zero] at hsz
            have : h.1.durfee ≤ 2 * h.1.durfee ^ 2 := by nlinarith
            omega
          · have hk := ((h.1.durfeeOne_eq_true).mp hd1).1
            simp only [hd1, ↓reduceIte] at hsz
            have : 2 ≤ 2 * h.1.durfee ^ 2 := by nlinarith
            omega
        have hd1_f : h.1.durfeeOne = false := by
          rw [Bool.eq_false_iff, ne_eq, h.1.durfeeOne_eq_true]; omega
        apply TwoModGraph.ext_coords (hd0.trans (TwoModGraph.durfee_ofCoords _ _ _ _ _ _ _).symm)
          (hd1_f.trans (TwoModGraph.durfeeOne_ofCoords _ _ _ _ _ _ _).symm) <;> simp [hd0]
      · rintro rfl
        rw [minBasis2Mod_iff_coords_explicit]
        have hd0 : h₀.1.durfee = 0 := TwoModGraph.durfee_ofCoords _ _ _ _ _ _ _
        simp [hd0]
    rw [hset, Finset.sum_singleton]
    have hls0 : h₀.1.lsig2Mod = 0 := by
      have hd0 : h₀.1.durfee = 0 := TwoModGraph.durfee_ofCoords _ _ _ _ _ _ _
      rw [h₀.1.lsig2Mod_eq_coords, hd0]; simp
    rw [hls0, pow_zero]
  · simp only [hn0, ↓reduceIte, zero_add]
    have hc1 : ∀ k ∈ Finset.Icc 1 n,
        (minBasis2ModCase1Series R k ζ).coeff n =
          ∑ h ∈ (Finset.univ : Finset {h : TwoModGraph // h.IsBasis2Mod ∧ h.size = n}).filter
              (fun h ↦ h.1.IsMinBasis2Mod ∧ h.1.durfee = k ∧ h.1.durfeeOne = true),
            ζ ^ h.1.lsig2Mod := fun k hk ↦
      minBasis_case_sum_eq_coeff (Finset.mem_Icc.mp hk).1 true ζ n
    have hc2 : ∀ k ∈ Finset.Icc 1 n,
        (minBasis2ModCase2Series R k ζ).coeff n =
          ∑ h ∈ (Finset.univ : Finset {h : TwoModGraph // h.IsBasis2Mod ∧ h.size = n}).filter
              (fun h ↦ h.1.IsMinBasis2Mod ∧ h.1.durfee = k ∧ h.1.durfeeOne = false),
            ζ ^ h.1.lsig2Mod := fun k hk ↦
      minBasis_case_sum_eq_coeff (Finset.mem_Icc.mp hk).1 false ζ n
    rw [Finset.sum_congr rfl hc1, Finset.sum_congr rfl hc2]
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset {h : TwoModGraph // h.IsBasis2Mod ∧ h.size = n}).filter
        fun h ↦ h.1.IsMinBasis2Mod)
      (p := fun h ↦ h.1.durfeeOne = true)
      (f := fun h ↦ ζ ^ h.1.lsig2Mod)
    rw [← hsplit]
    have hdurf_mem : ∀ h : {h : TwoModGraph // h.IsBasis2Mod ∧ h.size = n},
        h.1.durfee ∈ Finset.Icc 1 n := fun h ↦ by
      have hsz := h.1.size_add_durfeeOne_eq_coords
      rw [h.2.2] at hsz
      have hne0 : h.1.durfee ≠ 0 := by
        intro hd0
        have hd1_f : h.1.durfeeOne = false := by
          rw [Bool.eq_false_iff, ne_eq, h.1.durfeeOne_eq_true]; omega
        rw [hd0, hd1_f] at hsz
        exact hn0 (by simpa using hsz)
      cases hd1 : h.1.durfeeOne
      · simp only [hd1, Bool.false_eq_true, ↓reduceIte, add_zero] at hsz
        have : h.1.durfee ≤ 2 * h.1.durfee ^ 2 := by nlinarith
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · have hk := ((h.1.durfeeOne_eq_true).mp hd1).1
        simp only [hd1, ↓reduceIte] at hsz
        have : h.1.durfee + 1 ≤ 2 * h.1.durfee ^ 2 := by nlinarith
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [← Finset.sum_fiberwise_of_maps_to (g := fun h ↦ h.1.durfee) (t := Finset.Icc 1 n)
        (fun h _ ↦ hdurf_mem h)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.filter_filter, Finset.filter_filter]
      refine Finset.sum_congr (by
        ext h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨a, b, c⟩ ↦ ⟨a, c, b⟩, fun ⟨a, c, b⟩ ↦ ⟨a, b, c⟩⟩) (fun _ _ ↦ rfl)
    · rw [← Finset.sum_fiberwise_of_maps_to (g := fun h ↦ h.1.durfee) (t := Finset.Icc 1 n)
        (fun h _ ↦ hdurf_mem h)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.filter_filter, Finset.filter_filter]
      refine Finset.sum_congr (by
        ext h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true]
        exact ⟨fun ⟨a, b, c⟩ ↦ ⟨a, c, b⟩, fun ⟨a, c, b⟩ ↦ ⟨a, b, c⟩⟩) (fun _ _ ↦ rfl)

/-- Coefficientwise form of the unrefined minimal-basis generating series ($\zeta = 1$). -/
theorem eq_9_9_minBasis2Mod_coeff (n : ℕ) :
    (minBasis2ModCount n : ℤ) =
      (if n = 0 then 1 else 0) +
        (∑ k ∈ Finset.Icc 1 n, (minBasis2ModCase1Series ℤ k 1).coeff n) +
        ∑ k ∈ Finset.Icc 1 n, (minBasis2ModCase2Series ℤ k 1).coeff n := by
  have h := eq_9_10_minBasis2Mod_refined_coeff (R := ℤ) n 1
  simp only [one_pow, mul_one] at h
  rw [← h]
  norm_cast
  rw [minBasis2ModCount_def]
  let φ : Nat.Partition n → ℕ := fun p ↦
    if hp : IsOddDistinct p then (twoModOfOddDistinct p hp).lsig2Mod else 0
  have hmaps : ∀ p ∈ (↑(Finset.univ.filter fun p : Nat.Partition n ↦
      ∃ hp : IsOddDistinct p, (twoModOfOddDistinct p hp).IsMinBasis2Mod) : Set (Nat.Partition n)),
      φ p ∈ (↑(Finset.range (n + 1)) : Set ℕ) := by
    intro p hp
    rw [Finset.mem_coe, Finset.mem_filter] at hp
    obtain ⟨hp_odd, _⟩ := hp.2
    rw [Finset.mem_coe, Finset.mem_range]
    dsimp only [φ]
    simp only [hp_odd, ↓reduceDIte]
    have hle_d : (twoModOfOddDistinct p hp_odd).lsig2Mod ≤
        (twoModOfOddDistinct p hp_odd).durfee := by
      rw [(twoModOfOddDistinct p hp_odd).lsig2Mod_eq_coords]
      calc _ ≤ (Finset.Icc 1 (twoModOfOddDistinct p hp_odd).durfee).card :=
            Finset.card_filter_le _ _
        _ = (twoModOfOddDistinct p hp_odd).durfee := by simp
    have hsz := (twoModOfOddDistinct p hp_odd).size_add_durfeeOne_eq_coords
    rw [size_twoModOfOddDistinct] at hsz
    cases hd1 : (twoModOfOddDistinct p hp_odd).durfeeOne
    · simp only [hd1, Bool.false_eq_true, ↓reduceIte, add_zero] at hsz
      have : (twoModOfOddDistinct p hp_odd).durfee ≤
          2 * (twoModOfOddDistinct p hp_odd).durfee ^ 2 := by nlinarith
      omega
    · have hk := (((twoModOfOddDistinct p hp_odd).durfeeOne_eq_true).mp hd1).1
      simp only [hd1, ↓reduceIte] at hsz
      have : (twoModOfOddDistinct p hp_odd).durfee + 1 ≤
          2 * (twoModOfOddDistinct p hp_odd).durfee ^ 2 := by nlinarith
      omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [minBasis2ModLSigCount_def]
  congr 1; ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ]
  constructor
  · rintro ⟨⟨hp_odd, hmin⟩, heq⟩
    simp only [hp_odd, ↓reduceDIte] at heq
    exact ⟨hp_odd, hmin, heq⟩
  · rintro ⟨hp_odd, hmin, hlsig⟩
    refine ⟨⟨hp_odd, hmin⟩, ?_⟩
    simp [hp_odd, hlsig]

/-- Collapse of the minimal-basis Durfee summands at $\zeta = -1$:
$\mathrm{MinCase1}_k(-1) = X^{2k^2 - 1}$ and $\mathrm{MinCase2}_k(-1) = 0$. -/
theorem eq_9_14_minBasis_parity_collapse (R : Type*) [CommRing R] (k : ℕ) :
    minBasis2ModCase1Series R k (-1) = (PowerSeries.X : R⟦X⟧) ^ (2 * k ^ 2 - 1) ∧
      minBasis2ModCase2Series R k (-1) = 0 := by
  have h1 : ∀ j : ℕ, minBasisLevelFactor R j (-1) = 1 := fun j ↦ by
    rw [minBasisLevelFactor_def]; simp
  have h2 : minBasisTopFactor R k (-1) = 0 := by
    rw [minBasisTopFactor_def]; simp
  constructor
  · rw [minBasis2ModCase1Series_def]
    simp [h1]
  · rw [minBasis2ModCase2Series_def]
    simp [h2]

/-- Repaired minimal-basis parity theorem valid for all $n \in \mathbb{N}$:
$M_e(n) - M_o(n) = 1$ if $n = 0$ or $n = 2k^2 - 1$ ($k \ge 1$), and $0$ otherwise. -/
theorem theorem_13_repaired (n : ℕ) :
    (minBasisEvenCount n : ℤ) - minBasisOddCount n =
      if n = 0 ∨ IsTwiceSquareSubOne n then 1 else 0 := by
  classical
  have hcol := eq_9_10_minBasis2Mod_refined_coeff (R := ℤ) n (-1)
  have hLHS : (minBasisEvenCount n : ℤ) - minBasisOddCount n =
      ∑ j ∈ Finset.range (n + 1), (minBasis2ModLSigCount n j : ℤ) * (-1) ^ j := by
    let S := (Finset.univ : Finset (Nat.Partition n)).filter fun p ↦
      ∃ hp : IsOddDistinct p, (twoModOfOddDistinct p hp).IsMinBasis2Mod
    let lsigP : Nat.Partition n → ℕ := fun p ↦
      if hp : IsOddDistinct p then (twoModOfOddDistinct p hp).lsig2Mod else 0
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (s := S) (p := fun p ↦ Even (lsigP p))
      (f := fun p ↦ (-1 : ℤ) ^ lsigP p)
    have hev : ∑ p ∈ S.filter (fun p ↦ Even (lsigP p)), (-1 : ℤ) ^ lsigP p =
        (minBasisEvenCount n : ℤ) := by
      rw [minBasisEvenCount_def, Finset.filter_filter]
      have hset : (Finset.univ.filter fun p : Nat.Partition n ↦
          (∃ hp : IsOddDistinct p, (twoModOfOddDistinct p hp).IsMinBasis2Mod) ∧ Even (lsigP p)) =
          Finset.univ.filter fun p : Nat.Partition n ↦
            ∃ hp : IsOddDistinct p,
              (twoModOfOddDistinct p hp).IsMinBasis2Mod ∧
                Even (twoModOfOddDistinct p hp).lsig2Mod := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, lsigP]
        exact ⟨fun ⟨⟨hp, hm⟩, he⟩ ↦ ⟨hp, hm, by simpa [hp] using he⟩,
          fun ⟨hp, hm, he⟩ ↦ ⟨⟨hp, hm⟩, by simpa [hp] using he⟩⟩
      rw [hset]
      have h1 : ∀ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦
          ∃ hp : IsOddDistinct p, (twoModOfOddDistinct p hp).IsMinBasis2Mod ∧
            Even (twoModOfOddDistinct p hp).lsig2Mod), (-1 : ℤ) ^ lsigP p = 1 := fun p hp ↦ by
        obtain ⟨hp_odd, _, he⟩ := (Finset.mem_filter.mp hp).2
        exact Even.neg_one_pow (by simpa [lsigP, hp_odd] using he)
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hod : ∑ p ∈ S.filter (fun p ↦ ¬ Even (lsigP p)), (-1 : ℤ) ^ lsigP p =
        -(minBasisOddCount n : ℤ) := by
      rw [minBasisOddCount_def, Finset.filter_filter]
      have hset : (Finset.univ.filter fun p : Nat.Partition n ↦
          (∃ hp : IsOddDistinct p, (twoModOfOddDistinct p hp).IsMinBasis2Mod) ∧ ¬ Even (lsigP p)) =
          Finset.univ.filter fun p : Nat.Partition n ↦
            ∃ hp : IsOddDistinct p,
              (twoModOfOddDistinct p hp).IsMinBasis2Mod ∧
                Odd (twoModOfOddDistinct p hp).lsig2Mod := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.not_even_iff_odd, lsigP]
        exact ⟨fun ⟨⟨hp, hm⟩, ho⟩ ↦ ⟨hp, hm, by simpa [hp] using ho⟩,
          fun ⟨hp, hm, ho⟩ ↦ ⟨⟨hp, hm⟩, by simpa [hp] using ho⟩⟩
      rw [hset]
      have h1 : ∀ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦
          ∃ hp : IsOddDistinct p, (twoModOfOddDistinct p hp).IsMinBasis2Mod ∧
            Odd (twoModOfOddDistinct p hp).lsig2Mod), (-1 : ℤ) ^ lsigP p = -1 := fun p hp ↦ by
        obtain ⟨hp_odd, _, ho⟩ := (Finset.mem_filter.mp hp).2
        exact Odd.neg_one_pow (by simpa [lsigP, hp_odd] using ho)
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]; ring
    have htot : ∑ p ∈ S, (-1 : ℤ) ^ lsigP p =
        ∑ j ∈ Finset.range (n + 1), (minBasis2ModLSigCount n j : ℤ) * (-1) ^ j := by
      have hmaps : ∀ p ∈ S, lsigP p ∈ Finset.range (n + 1) := by
        intro p hp
        rw [Finset.mem_filter] at hp
        obtain ⟨hp_odd, _⟩ := hp.2
        rw [Finset.mem_range]
        dsimp only [lsigP]
        simp only [hp_odd, ↓reduceDIte]
        have hle_d : (twoModOfOddDistinct p hp_odd).lsig2Mod ≤
            (twoModOfOddDistinct p hp_odd).durfee := by
          rw [(twoModOfOddDistinct p hp_odd).lsig2Mod_eq_coords]
          calc _ ≤ (Finset.Icc 1 (twoModOfOddDistinct p hp_odd).durfee).card :=
                Finset.card_filter_le _ _
            _ = (twoModOfOddDistinct p hp_odd).durfee := by simp
        have hsz := (twoModOfOddDistinct p hp_odd).size_add_durfeeOne_eq_coords
        rw [size_twoModOfOddDistinct] at hsz
        cases hd1 : (twoModOfOddDistinct p hp_odd).durfeeOne
        · simp only [hd1, Bool.false_eq_true, ↓reduceIte, add_zero] at hsz
          have : (twoModOfOddDistinct p hp_odd).durfee ≤
              2 * (twoModOfOddDistinct p hp_odd).durfee ^ 2 := by nlinarith
          omega
        · have hk := (((twoModOfOddDistinct p hp_odd).durfeeOne_eq_true).mp hd1).1
          simp only [hd1, ↓reduceIte] at hsz
          have : (twoModOfOddDistinct p hp_odd).durfee + 1 ≤
              2 * (twoModOfOddDistinct p hp_odd).durfee ^ 2 := by nlinarith
          omega
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hc : ∑ p ∈ S.filter (fun p ↦ lsigP p = j), (-1 : ℤ) ^ lsigP p =
          ∑ _p ∈ S.filter (fun p ↦ lsigP p = j), (-1 : ℤ) ^ j :=
        Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
      have hset_eq : S.filter (fun p ↦ lsigP p = j) =
          Finset.univ.filter (fun p : Nat.Partition n ↦
            ∃ hp : IsOddDistinct p,
              (twoModOfOddDistinct p hp).IsMinBasis2Mod ∧
                (twoModOfOddDistinct p hp).lsig2Mod = j) := by
        ext p
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, lsigP]
        constructor
        · rintro ⟨⟨hp_odd, hmin⟩, hls⟩
          simp only [hp_odd, ↓reduceDIte] at hls
          exact ⟨hp_odd, hmin, hls⟩
        · rintro ⟨hp_odd, hmin, hls⟩
          refine ⟨⟨hp_odd, hmin⟩, ?_⟩
          simp [hp_odd, hls]
      rw [hc, Finset.sum_const, nsmul_eq_mul, hset_eq, ← minBasis2ModLSigCount_def]
    rw [hev, hod] at hsplit
    linarith
  rw [hLHS, hcol]
  have hc1 : ∀ k : ℕ, (minBasis2ModCase1Series ℤ k (-1)).coeff n =
      if n = 2 * k ^ 2 - 1 then 1 else 0 := fun k ↦ by
    rw [(eq_9_14_minBasis_parity_collapse ℤ k).1, PowerSeries.coeff_X_pow]
  have hc2 : ∀ k : ℕ, (minBasis2ModCase2Series ℤ k (-1)).coeff n = 0 := fun k ↦ by
    rw [(eq_9_14_minBasis_parity_collapse ℤ k).2, map_zero]
  simp_rw [hc1, hc2, Finset.sum_const_zero, add_zero]
  by_cases hn0 : n = 0
  · subst hn0
    simp
  · simp only [hn0, false_or, ↓reduceIte, zero_add]
    by_cases h2k1 : IsTwiceSquareSubOne n
    · simp only [h2k1, ↓reduceIte]
      obtain ⟨k₀, hk₀1, rfl⟩ := (isTwiceSquareSubOne_iff_nat n).mp h2k1
      have hk₀_mem : k₀ ∈ Finset.Icc 1 (2 * k₀ ^ 2 - 1) := by
        have : k₀ + 1 ≤ 2 * k₀ ^ 2 := by nlinarith
        exact Finset.mem_Icc.mpr ⟨hk₀1, by omega⟩
      rw [Finset.sum_eq_single k₀]
      · simp
      · intro k hk hne
        rw [Finset.mem_Icc] at hk
        have h1 : 1 ≤ 2 * k₀ ^ 2 := by nlinarith
        have h2 : 1 ≤ 2 * k ^ 2 := by nlinarith
        have hne' : 2 * k₀ ^ 2 - 1 ≠ 2 * k ^ 2 - 1 :=
          fun he ↦ hne (Nat.pow_left_injective (by decide : 2 ≠ 0) (by omega : k ^ 2 = k₀ ^ 2))
        simp [hne']
      · intro hnot; exact absurd hk₀_mem hnot
    · simp only [h2k1, ↓reduceIte]
      apply Finset.sum_eq_zero; intro k hk
      rw [Finset.mem_Icc] at hk
      have hne : n ≠ 2 * k ^ 2 - 1 :=
        fun h ↦ h2k1 ((isTwiceSquareSubOne_iff_nat n).mpr ⟨k, hk.1, h⟩)
      simp [hne]

/-- Minimal-basis parity theorem for positive integers $n \ge 1$:
$M_e(n) - M_o(n) = 1$ if $n = 2k^2 - 1$, and $0$ otherwise. -/
theorem theorem_13_pos {n : ℕ} (hn : 1 ≤ n) :
    (minBasisEvenCount n : ℤ) - minBasisOddCount n =
      if IsTwiceSquareSubOne n then 1 else 0 := by
  rw [theorem_13_repaired]
  have hn0 : n ≠ 0 := by omega
  by_cases h : IsTwiceSquareSubOne n <;> simp [hn0, h]

/-- Verified $n = 0$ erratum: $M_e(0) = 1$, $M_o(0) = 0$, and $M_e(0) - M_o(0) = 1$, whereas
$2k^2 - 1 = 0$ has no solution $k \in \mathbb{Z}$. -/
theorem erratum_thm_13_zero :
    (minBasisEvenCount 0 : ℤ) - minBasisOddCount 0 = 1 ∧
      ¬ IsTwiceSquareSubOne 0 ∧
      ¬ ∃ k : ℤ, (0 : ℤ) = 2 * k ^ 2 - 1 := by
  refine ⟨by simpa using theorem_13_repaired 0, ?_, ?_⟩
  · rw [isTwiceSquareSubOne_iff_nat]
    rintro ⟨k, hk1, hk⟩
    have : 2 ≤ 2 * k ^ 2 := by nlinarith
    omega
  · rintro ⟨k, hk⟩
    rcases le_or_gt k 0 with hle | hgt
    · rcases eq_or_lt_of_le hle with rfl | hlt <;> nlinarith
    · have : 1 ≤ k := by omega
      nlinarith

/-! ### Andrews' Bivariate Basis-Partition Series $G(a, z; X)$ -/

/-- The $k$-th Durfee summand $a^k X^{k^2} (-z X; X)_k (X; X)_k^{-1}$ of Andrews' bivariate
basis-partition series $G(a, z; X)$. -/
noncomputable def andrewsSeriesGDurfee (R : Type*) [CommRing R] (k : ℕ) (a z : R) : R⟦X⟧ :=
  PowerSeries.C (a ^ k) * (PowerSeries.X : R⟦X⟧) ^ (k ^ 2) *
    QAnalogue.qPochhammer (-PowerSeries.C z * PowerSeries.X) PowerSeries.X k *
    qPochhammerInv R k

/-- At $z = 0$ and $a = 1$, the $k$-th summand of $G(1, 0; X)$ equals the generating function of
Rogers–Ramanujan partitions into $k$ parts. -/
theorem eq_9_17_andrews_at_zero (R : Type*) [CommRing R] (k : ℕ) :
    andrewsSeriesGDurfee R k 1 0 =
      PowerSeries.mk (fun n ↦
        ((Finset.univ.filter fun p : Nat.Partition n ↦
          IsRogersRamanujan p ∧ p.parts.card = k).card : R)) := by
  have h := (eq_5_2_basis_sig_series (R := R) k 0).symm
  unfold andrewsSeriesGDurfee
  simp only [one_pow, map_one, one_mul]
  rw [h]
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, Finset.sum_eq_single 0]
  · simp [theorem_5 n k 0]
  · intro s _ hs0
    simp [zero_pow hs0]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k)) hnot

/-- At $a = 1$, the $k$-th summand of $G(1, z; X)$ equals the signature-refined basis-partition
generating function for Durfee size $k$. -/
theorem eq_9_17_andrews_at_one (R : Type*) [CommRing R] (k : ℕ) (z : R) :
    andrewsSeriesGDurfee R k 1 z =
      PowerSeries.mk (fun n ↦ ∑ s ∈ Finset.range (k + 1), (basisSigCount n k s : R) * z ^ s) := by
  rw [eq_5_2_basis_sig_series]
  unfold andrewsSeriesGDurfee
  simp

end Papers.arxiv_2507_14734
