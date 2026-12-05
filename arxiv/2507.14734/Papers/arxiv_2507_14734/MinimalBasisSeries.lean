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


public import Papers.arxiv_2507_14734.GeneratingSeries
public import Papers.arxiv_2507_14734.MinimalBasis
public import Papers.arxiv_2507_14734.SpecialPartitions
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Durfee Summand Series and Length-Sliding Decomposition for Minimal Basis Partitions in $P_{o,d}$

Defines the Case 1 and Case 2 formal power series Durfee summands for $\zeta$-weighted minimal
basis partitions in $P_{o,d}$ (`minBasis2ModCase1Series`, `minBasis2ModCase2Series`) and proves
their exact coefficientwise agreement with the $\ell$-signature generating sum via the
length-sliding decomposition of minimal basis 2-modular Ferrers graphs.

## Main declarations

- `Papers.«arxiv-2507.14734».minBasisLevelFactor`,
  `Papers.«arxiv-2507.14734».minBasisTopFactor`: single-level and top-level formal power series
  factors for minimal basis partitions in $P_{o,d}$.
- `Papers.«arxiv-2507.14734».minBasis2ModCase1Series`,
  `Papers.«arxiv-2507.14734».minBasis2ModCase2Series`: Case 1 (`durfeeOne = true`) and Case 2
  (`durfeeOne = false`) Durfee summands in $R\llbracket X \rrbracket$.
- `Papers.«arxiv-2507.14734».minBasis2Mod_iff_coords_explicit`,
  `Papers.«arxiv-2507.14734».minBasis_case_sum_eq_coeff`: coordinate characterization and exact
  coefficient evaluation for fixed Durfee size $k \ge 1$ and corner flag.

## Source correspondence

Corresponds to Section 9 (`eq:9.9`, `eq:9.10`) of K. Alladi,
*Basis partitions and their signature* (`arXiv:2507.14734v2`).
-/

public section

namespace Papers.arxiv_2507_14734

open Finset
open scoped PowerSeries

/-! ### Minimal Basis Generating Series (`eq:9.9`, `eq:9.10`, `eq:9.14`) and Theorem 13 -/

/-- Single-level factor
$1 + (1 + \zeta) X^{2j - 1} + (1 + \zeta) X^{2j} (1 + X^{2j - 1}) (1 - X^{2j})^{-1}$
for minimal basis partitions in $P_{o,d}$. -/
noncomputable def minBasisLevelFactor (R : Type*) [CommRing R] (j : ℕ) (ζ : R) : R⟦X⟧ :=
  1 + PowerSeries.C (1 + ζ) * (PowerSeries.X : R⟦X⟧) ^ (2 * j - 1) +
    PowerSeries.C (1 + ζ) * (PowerSeries.X : R⟦X⟧) ^ (2 * j) *
      (1 + (PowerSeries.X : R⟦X⟧) ^ (2 * j - 1)) * qFactorInv R (2 * j)

theorem minBasisLevelFactor_def (R : Type*) [CommRing R] (j : ℕ) (ζ : R) :
    minBasisLevelFactor R j ζ =
      1 + PowerSeries.C (1 + ζ) * (PowerSeries.X : R⟦X⟧) ^ (2 * j - 1) +
        PowerSeries.C (1 + ζ) * (PowerSeries.X : R⟦X⟧) ^ (2 * j) *
          (1 + (PowerSeries.X : R⟦X⟧) ^ (2 * j - 1)) * qFactorInv R (2 * j) := by rfl

/-- Top-level factor
$(1 + \zeta) X^{2k - 1} + (1 + \zeta) X^{2k} (1 + X^{2k - 1}) (1 - X^{2k})^{-1}$
at $j = k$ in Case 2 (`durfeeOne = false`, $k \ge 1$). -/
noncomputable def minBasisTopFactor (R : Type*) [CommRing R] (k : ℕ) (ζ : R) : R⟦X⟧ :=
  PowerSeries.C (1 + ζ) * (PowerSeries.X : R⟦X⟧) ^ (2 * k - 1) +
    PowerSeries.C (1 + ζ) * (PowerSeries.X : R⟦X⟧) ^ (2 * k) *
      (1 + (PowerSeries.X : R⟦X⟧) ^ (2 * k - 1)) * qFactorInv R (2 * k)

theorem minBasisTopFactor_def (R : Type*) [CommRing R] (k : ℕ) (ζ : R) :
    minBasisTopFactor R k ζ =
      PowerSeries.C (1 + ζ) * (PowerSeries.X : R⟦X⟧) ^ (2 * k - 1) +
        PowerSeries.C (1 + ζ) * (PowerSeries.X : R⟦X⟧) ^ (2 * k) *
          (1 + (PowerSeries.X : R⟦X⟧) ^ (2 * k - 1)) * qFactorInv R (2 * k) := by rfl

/-- Case 1 Durfee summand ($k \ge 1$, `durfeeOne = true`) for $\zeta$-weighted minimal basis
partitions in $P_{o,d}$. -/
noncomputable def minBasis2ModCase1Series (R : Type*) [CommRing R] (k : ℕ) (ζ : R) : R⟦X⟧ :=
  (PowerSeries.X : R⟦X⟧) ^ (2 * k ^ 2 - 1) *
    ∏ j ∈ Finset.range (k - 1), minBasisLevelFactor R (j + 1) ζ

theorem minBasis2ModCase1Series_def (R : Type*) [CommRing R] (k : ℕ) (ζ : R) :
    minBasis2ModCase1Series R k ζ =
      (PowerSeries.X : R⟦X⟧) ^ (2 * k ^ 2 - 1) *
        ∏ j ∈ Finset.range (k - 1), minBasisLevelFactor R (j + 1) ζ := by rfl

/-- Case 2 Durfee summand ($k \ge 1$, `durfeeOne = false`) for $\zeta$-weighted minimal basis
partitions in $P_{o,d}$. -/
noncomputable def minBasis2ModCase2Series (R : Type*) [CommRing R] (k : ℕ) (ζ : R) : R⟦X⟧ :=
  (PowerSeries.X : R⟦X⟧) ^ (2 * k ^ 2) *
    (∏ j ∈ Finset.range (k - 1), minBasisLevelFactor R (j + 1) ζ) *
    minBasisTopFactor R k ζ

theorem minBasis2ModCase2Series_def (R : Type*) [CommRing R] (k : ℕ) (ζ : R) :
    minBasis2ModCase2Series R k ζ =
      (PowerSeries.X : R⟦X⟧) ^ (2 * k ^ 2) *
        (∏ j ∈ Finset.range (k - 1), minBasisLevelFactor R (j + 1) ζ) *
        minBasisTopFactor R k ζ := by rfl

private theorem coeff_minBasisLevelFactor {R : Type*} [CommRing R] {j : ℕ} (hj : 1 ≤ j)
    (ζ : R) (s : ℕ) :
    (minBasisLevelFactor R j ζ).coeff s =
      ∑ eo ∈ Finset.univ.filter (fun eo : Fin (s + 1) × Bool ↦
          2 * j * eo.1.1 + (2 * j - 1) * (if eo.2 then 1 else 0) = s),
        if eo.1.1 = 0 ∧ eo.2 = false then 1 else 1 + ζ := by
  have hexpr : minBasisLevelFactor R j ζ =
      1 + PowerSeries.C (1 + ζ) *
        (((PowerSeries.X : R⟦X⟧) ^ (2 * j - 1) +
          (PowerSeries.X : R⟦X⟧) ^ (2 * j) * qFactorInv R (2 * j)) +
          (PowerSeries.X : R⟦X⟧) ^ (2 * j - 1) *
            ((PowerSeries.X : R⟦X⟧) ^ (2 * j) * qFactorInv R (2 * j))) := by
    unfold minBasisLevelFactor; ring
  rw [hexpr, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, map_add, map_add,
    PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  by_cases hs0 : s = 0
  · subst hs0
    have h1 : (0 : ℕ) ≠ 2 * j - 1 := by omega
    have h2 : ¬ 2 * j ≤ 0 := by omega
    have h3 : ¬ 2 * j - 1 ≤ 0 := by omega
    simp only [↓reduceIte, h1, h2, h3, add_zero, mul_zero]
    let eo₀ : Fin 1 × Bool := (⟨0, Nat.one_pos⟩, false)
    have hset : Finset.univ.filter (fun eo : Fin 1 × Bool ↦
        2 * j * eo.1.1 + (2 * j - 1) * (if eo.2 then 1 else 0) = 0) = {eo₀} := by
      ext ⟨e, o⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Prod.mk.injEq, eo₀]
      constructor
      · intro h; cases o <;> simp at h <;> [exact ⟨Fin.ext (by omega), rfl⟩; omega]
      · rintro ⟨rfl, rfl⟩; simp
    rw [hset, Finset.sum_singleton]
    simp [eo₀]
  · simp only [hs0, ↓reduceIte, zero_add]
    by_cases hpar : s % 2 = 0
    · have h1 : s ≠ 2 * j - 1 := by omega
      simp only [h1, ↓reduceIte, zero_add]
      have h3 : (if 2 * j - 1 ≤ s then
          ((PowerSeries.X : R⟦X⟧) ^ (2 * j) * qFactorInv R (2 * j)).coeff (s - (2 * j - 1))
          else 0) = 0 := by
        split_ifs with hle
        · rw [PowerSeries.coeff_X_pow_mul']
          split_ifs with hle2
          · rw [coeff_qFactorInv]
            have hnot : ¬ 2 * j ∣ s - (2 * j - 1) - 2 * j := by
              rintro ⟨m, hm⟩; rw [mul_assoc 2 j m] at hm; omega
            simp [hnot]
          · rfl
        · rfl
      rw [h3, add_zero]
      by_cases hdvd : 2 * j ∣ s
      · obtain ⟨q, hq⟩ := hdvd
        have hqpos : 1 ≤ q := by
          cases q with
          | zero => simp at hq; omega
          | succ q' => omega
        have hle2j : 2 * j ≤ s := by nlinarith
        have hdvd' : 2 * j ∣ s - 2 * j := ⟨q - 1, by
          cases q with
          | zero => omega
          | succ q' => simp only [Nat.add_sub_cancel]; rw [Nat.mul_succ] at hq; omega⟩
        simp only [hle2j, ↓reduceIte, coeff_qFactorInv, hdvd', mul_one]
        let eo₀ : Fin (s + 1) × Bool := (⟨q, by nlinarith⟩, false)
        have hset : Finset.univ.filter (fun eo : Fin (s + 1) × Bool ↦
            2 * j * eo.1.1 + (2 * j - 1) * (if eo.2 then 1 else 0) = s) = {eo₀} := by
          ext ⟨e, o⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Prod.mk.injEq, eo₀]
          constructor
          · intro h
            cases o
            · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] at h
              exact ⟨Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega) (h.trans hq)), rfl⟩
            · simp only [↓reduceIte, mul_one] at h; rw [mul_assoc 2 j e.1] at h; omega
          · rintro ⟨rfl, rfl⟩; simp [hq.symm]
        rw [hset, Finset.sum_singleton]
        have hq0 : q ≠ 0 := by omega
        simp [eo₀, hq0]
      · have h0 : (if 2 * j ≤ s then (qFactorInv R (2 * j)).coeff (s - 2 * j) else 0) = 0 := by
          split_ifs with hle
          · rw [coeff_qFactorInv]
            have hnot : ¬ 2 * j ∣ s - 2 * j := by
              rintro ⟨m, hm⟩; exact hdvd ⟨m + 1, by rw [Nat.mul_succ]; omega⟩
            simp [hnot]
          · rfl
        rw [h0, mul_zero]
        symm
        apply Finset.sum_eq_zero
        rintro ⟨e, o⟩ hmem
        rw [Finset.mem_filter] at hmem
        exfalso
        cases o
        · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] at hmem
          exact hdvd ⟨e.1, hmem.2.symm⟩
        · simp only [↓reduceIte, mul_one] at hmem
          have hm2 := hmem.2; rw [mul_assoc 2 j e.1] at hm2; omega
    · have hnot_even : (if 2 * j ≤ s then
          (qFactorInv R (2 * j)).coeff (s - 2 * j) else 0) = 0 := by
        split_ifs with hle
        · rw [coeff_qFactorInv]
          have hnot : ¬ 2 * j ∣ s - 2 * j := by
            rintro ⟨m, hm⟩; rw [mul_assoc 2 j m] at hm; omega
          simp [hnot]
        · rfl
      rw [hnot_even, add_zero]
      by_cases hle1 : 2 * j - 1 ≤ s
      · simp only [hle1, ↓reduceIte, PowerSeries.coeff_X_pow_mul']
        by_cases hs_eq : s = 2 * j - 1
        · subst hs_eq
          have hnot2 : ¬ 2 * j ≤ 2 * j - 1 - (2 * j - 1) := by omega
          simp only [↓reduceIte, hnot2, add_zero, mul_one]
          let eo₁ : Fin (2 * j - 1 + 1) × Bool := (⟨0, by omega⟩, true)
          have hset : Finset.univ.filter (fun eo : Fin (2 * j - 1 + 1) × Bool ↦
              2 * j * eo.1.1 + (2 * j - 1) * (if eo.2 then 1 else 0) = 2 * j - 1) = {eo₁} := by
            ext ⟨e, o⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Prod.mk.injEq, eo₁]
            constructor
            · intro h
              cases o
              · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] at h
                rw [mul_assoc 2 j e.1] at h; omega
              · simp only [↓reduceIte, mul_one] at h
                exact ⟨Fin.ext (by nlinarith), rfl⟩
            · rintro ⟨rfl, rfl⟩; simp
          rw [hset, Finset.sum_singleton]
          simp [eo₁]
        · simp only [hs_eq, ↓reduceIte, zero_add]
          by_cases hdvd : 2 * j ∣ s - (2 * j - 1)
          · obtain ⟨q, hq⟩ := hdvd
            have hqpos : 1 ≤ q := by
              cases q with
              | zero => omega
              | succ q' => omega
            have hle2 : 2 * j ≤ s - (2 * j - 1) := by nlinarith
            have hdvd' : 2 * j ∣ s - (2 * j - 1) - 2 * j := ⟨q - 1, by
              cases q with
              | zero => omega
              | succ q' => simp only [Nat.add_sub_cancel]; rw [Nat.mul_succ] at hq; omega⟩
            simp only [hle2, ↓reduceIte, coeff_qFactorInv, hdvd', mul_one]
            let eo₁ : Fin (s + 1) × Bool :=
              (⟨q, by have := Nat.le_mul_of_pos_left q (show 0 < 2 * j by omega); omega⟩, true)
            have hset : Finset.univ.filter (fun eo : Fin (s + 1) × Bool ↦
                2 * j * eo.1.1 + (2 * j - 1) * (if eo.2 then 1 else 0) = s) = {eo₁} := by
              ext ⟨e, o⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                Prod.mk.injEq, eo₁]
              constructor
              · intro h
                cases o
                · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] at h
                  rw [mul_assoc 2 j e.1] at h; omega
                · simp only [↓reduceIte, mul_one] at h
                  have h2e : 2 * j * e.1 = s - (2 * j - 1) := by omega
                  exact ⟨Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega) (h2e.trans hq)), rfl⟩
              · rintro ⟨rfl, rfl⟩; simp; omega
            rw [hset, Finset.sum_singleton]
            simp [eo₁]
          · have h0 : (if 2 * j ≤ s - (2 * j - 1) then
                (qFactorInv R (2 * j)).coeff (s - (2 * j - 1) - 2 * j) else 0) = 0 := by
              split_ifs with hle2
              · rw [coeff_qFactorInv]
                have hnot : ¬ 2 * j ∣ s - (2 * j - 1) - 2 * j := by
                  rintro ⟨m, hm⟩; exact hdvd ⟨m + 1, by rw [Nat.mul_succ]; omega⟩
                simp [hnot]
              · rfl
            rw [h0, mul_zero]
            symm
            apply Finset.sum_eq_zero
            rintro ⟨e, o⟩ hmem
            rw [Finset.mem_filter] at hmem
            exfalso
            cases o
            · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] at hmem
              have hm2 := hmem.2; rw [mul_assoc 2 j e.1] at hm2; omega
            · simp only [↓reduceIte, mul_one] at hmem
              exact hdvd ⟨e.1, by omega⟩
      · have hs_ne : s ≠ 2 * j - 1 := by omega
        simp only [hs_ne, hle1, ↓reduceIte, add_zero, mul_zero]
        symm
        apply Finset.sum_eq_zero
        rintro ⟨e, o⟩ hmem
        rw [Finset.mem_filter] at hmem
        exfalso
        rcases Nat.eq_zero_or_pos e.1 with he0 | hep
        · cases o <;> simp [he0] at hmem <;> omega
        · have : 2 * j ≤ 2 * j * e.1 := Nat.le_mul_of_pos_right _ hep
          cases o <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, mul_one, add_zero]
            at hmem <;> omega

theorem minBasisTopFactor_eq_sub_one (R : Type*) [CommRing R] (k : ℕ) (ζ : R) :
    minBasisTopFactor R k ζ = minBasisLevelFactor R k ζ - 1 := by
  unfold minBasisTopFactor minBasisLevelFactor; ring

private theorem coeff_prod_minBasisLevelFactor {R : Type*} [CommRing R] (ζ : R) (m r : ℕ) :
    (∏ j ∈ Finset.range m, minBasisLevelFactor R (j + 1) ζ).coeff r =
      ∑ c ∈ Finset.univ.filter (fun c : Fin m → Fin (r + 1) × Bool ↦
          ∑ i : Fin m,
            (2 * (i.1 + 1) * (c i).1.1 +
              (2 * (i.1 + 1) - 1) * (if (c i).2 then 1 else 0)) = r),
        ∏ i : Fin m, (if (c i).1.1 = 0 ∧ (c i).2 = false then 1 else 1 + ζ) := by
  induction m generalizing r with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, PowerSeries.coeff_one, Finset.univ_eq_empty,
      Finset.sum_empty]
    by_cases hr : r = 0
    · subst hr; simp
    · have h0 : (0 : ℕ) ≠ r := Ne.symm hr
      simp [hr, h0]
  | succ m ih =>
    rw [Finset.prod_range_succ, PowerSeries.coeff_mul]
    simp_rw [ih, coeff_minBasisLevelFactor (j := m + 1) (by omega) ζ]
    let term (j : ℕ) (eo : ℕ × Bool) : ℕ :=
      2 * j * eo.1 + (2 * j - 1) * (if eo.2 then 1 else 0)
    let wt (eo : ℕ × Bool) : R := if eo.1 = 0 ∧ eo.2 = false then 1 else 1 + ζ
    let S := Finset.univ.filter fun c : Fin (m + 1) → Fin (r + 1) × Bool ↦
      ∑ i : Fin (m + 1), term (i.1 + 1) ((c i).1.1, (c i).2) = r
    let φ : (Fin (m + 1) → Fin (r + 1) × Bool) → ℕ × ℕ := fun c ↦
      (∑ i : Fin m, term (i.1 + 1) ((c i.castSucc).1.1, (c i.castSucc).2),
        term (m + 1) ((c (Fin.last m)).1.1, (c (Fin.last m)).2))
    have hmaps : ∀ c ∈ S, φ c ∈ Finset.antidiagonal r := by
      intro c hc
      rw [Finset.mem_filter] at hc
      rw [Finset.mem_antidiagonal]
      simpa [φ, Fin.sum_univ_castSucc] using hc.2
    change (∑ ab ∈ Finset.antidiagonal r, _) =
      ∑ c ∈ S, ∏ i : Fin (m + 1), wt ((c i).1.1, (c i).2)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_bij
      (fun p _ ↦
        Fin.snoc (fun j : Fin m ↦ (⟨(p.1 j).1.1, by have := (p.1 j).1.2; omega⟩, (p.1 j).2))
          (⟨p.2.1.1, by have := p.2.1.2; omega⟩, p.2.2)) ?_ ?_ ?_ ?_
    · rintro ⟨c₀, eo⟩ hp
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
        exact (congrArg₂ (· + ·) hp.1.2 hp.2.2).trans hab
      · apply Prod.ext
        · simp only [φ, Fin.snoc_castSucc]; exact hp.1.2
        · simp only [φ, Fin.snoc_last]; exact hp.2.2
    · rintro ⟨c₁, eo₁⟩ _ ⟨c₂, eo₂⟩ _ heq
      apply Prod.ext
      · funext j
        have hj := congrFun heq j.castSucc
        simp only [Fin.snoc_castSucc, Prod.mk.injEq, Fin.ext_iff] at hj
        exact Prod.ext (Fin.ext hj.1) hj.2
      · have hl := congrFun heq (Fin.last m)
        simp only [Fin.snoc_last, Prod.mk.injEq, Fin.ext_iff] at hl
        exact Prod.ext (Fin.ext hl.1) hl.2
    · intro c hc
      rw [Finset.mem_filter, Finset.mem_filter] at hc
      have h1 : ∑ i : Fin m, term (i.1 + 1) ((c i.castSucc).1.1, (c i.castSucc).2) = ab.1 :=
        congrArg Prod.fst hc.2
      have h2 : term (m + 1) ((c (Fin.last m)).1.1, (c (Fin.last m)).2) = ab.2 :=
        congrArg Prod.snd hc.2
      let c₀ : Fin m → Fin (ab.1 + 1) × Bool := fun j ↦
        (⟨(c j.castSucc).1.1, by
          have hle : term (j.1 + 1) ((c j.castSucc).1.1, (c j.castSucc).2) ≤ ab.1 := by
            rw [← h1]
            exact Finset.single_le_sum
              (f := fun i : Fin m ↦ term (i.1 + 1) ((c i.castSucc).1.1, (c i.castSucc).2))
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          dsimp only [term] at hle
          have : (c j.castSucc).1.1 ≤ 2 * (j.1 + 1) * (c j.castSucc).1.1 :=
            Nat.le_mul_of_pos_left _ (by omega)
          omega⟩, (c j.castSucc).2)
      let eo : Fin (ab.2 + 1) × Bool :=
        (⟨(c (Fin.last m)).1.1, by
          dsimp only [term] at h2
          have : (c (Fin.last m)).1.1 ≤ 2 * (m + 1) * (c (Fin.last m)).1.1 :=
            Nat.le_mul_of_pos_left _ (by omega)
          omega⟩, (c (Fin.last m)).2)
      refine ⟨(c₀, eo), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩, ?_⟩
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [eo, Fin.snoc_last]
      · simp [c₀, Fin.snoc_castSucc]
    · rintro ⟨c₀, eo⟩ _
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rfl

/-! ### Length-Sliding Bijection for Minimal Basis Graphs and Proof of `eq:9.9`–`eq:9.10` -/

private def slideLengths2Mod (g : TwoModGraph) (L : Finset ℕ) : TwoModGraph :=
  TwoModGraph.ofCoords g.durfee g.durfeeOne
    (fun j ↦ if j ∈ L then 0 else g.rightEvenMult j + g.bottomEvenMult j)
    (fun j ↦ if j ∈ L then g.rightEvenMult j + g.bottomEvenMult j else 0)
    (fun j ↦ if j ∈ L then false else (g.rightOdd j || g.bottomOdd j))
    (fun j ↦ if j ∈ L then (g.rightOdd j || g.bottomOdd j) else false)
    (by
      intro hd1
      obtain ⟨hk, heRk, heBk, hoRk, hoBk⟩ := g.durfeeOne_implies_last_zero hd1
      refine ⟨hk, ?_, ?_, ?_, ?_⟩ <;> simp [heRk, heBk, hoRk, hoBk])

@[simp]
private theorem durfee_slideLengths2Mod (g : TwoModGraph) (L : Finset ℕ) :
    (slideLengths2Mod g L).durfee = g.durfee :=
  TwoModGraph.durfee_ofCoords _ _ _ _ _ _ _

@[simp]
private theorem durfeeOne_slideLengths2Mod (g : TwoModGraph) (L : Finset ℕ) :
    (slideLengths2Mod g L).durfeeOne = g.durfeeOne :=
  TwoModGraph.durfeeOne_ofCoords _ _ _ _ _ _ _

private theorem rightEvenMult_slideLengths2Mod (g : TwoModGraph) (L : Finset ℕ) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ g.durfee) :
    (slideLengths2Mod g L).rightEvenMult j =
      if j ∈ L then 0 else g.rightEvenMult j + g.bottomEvenMult j :=
  TwoModGraph.rightEvenMult_ofCoords _ _ _ _ _ _ _ hj1 hj2

private theorem bottomEvenMult_slideLengths2Mod (g : TwoModGraph) (L : Finset ℕ) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ g.durfee) :
    (slideLengths2Mod g L).bottomEvenMult j =
      if j ∈ L then g.rightEvenMult j + g.bottomEvenMult j else 0 :=
  TwoModGraph.bottomEvenMult_ofCoords _ _ _ _ _ _ _ hj1 hj2

private theorem rightOdd_slideLengths2Mod (g : TwoModGraph) (L : Finset ℕ) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ g.durfee) :
    (slideLengths2Mod g L).rightOdd j =
      if j ∈ L then false else (g.rightOdd j || g.bottomOdd j) :=
  TwoModGraph.rightOdd_ofCoords _ _ _ _ _ _ _ hj1 hj2

private theorem bottomOdd_slideLengths2Mod (g : TwoModGraph) (L : Finset ℕ) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ g.durfee) :
    (slideLengths2Mod g L).bottomOdd j =
      if j ∈ L then (g.rightOdd j || g.bottomOdd j) else false :=
  TwoModGraph.bottomOdd_ofCoords _ _ _ _ _ _ _ hj1 hj2

private def activeRightLengths (g : TwoModGraph) : Finset ℕ :=
  (Finset.Icc 1 g.durfee).filter fun j ↦ 0 < g.rightEvenMult j ∨ g.rightOdd j = true

private def activeBottomLengths (g : TwoModGraph) : Finset ℕ :=
  (Finset.Icc 1 g.durfee).filter fun j ↦ 0 < g.bottomEvenMult j ∨ g.bottomOdd j = true

theorem minBasis2Mod_iff_coords_explicit (g : TwoModGraph) :
    g.IsMinBasis2Mod ↔
      (∀ j ∈ Finset.Icc 1 g.durfee,
        (g.rightEvenMult j = 0 ∧ g.rightOdd j = false) ∨
          (g.bottomEvenMult j = 0 ∧ g.bottomOdd j = false)) ∧
      (0 < g.durfee → g.durfeeOne = false →
        0 < g.rightEvenMult g.durfee ∨ g.rightOdd g.durfee = true ∨
          0 < g.bottomEvenMult g.durfee ∨ g.bottomOdd g.durfee = true) := by
  rw [theorem_10, TwoModGraph.minBasis2ModChar_iff]
  constructor
  · rintro ⟨hb, hc⟩
    refine ⟨fun j hj ↦ ?_, fun hk hd1 ↦ ?_⟩
    · have hdisj := basisChar_mult_zero ((isBasisDiagram_iff_basisChar g.diagram).mpr hb) j
      have hR := g.rightColMult_eq_even_add_odd j
      have hB := g.bottomRowMult_eq_even_add_odd j
      rcases hdisj with h0 | h0
      · left; cases hro : g.rightOdd j <;> simp [hro] at hR <;> [exact ⟨by omega, rfl⟩; omega]
      · right; cases hbo : g.bottomOdd j <;> simp [hbo] at hB <;> [exact ⟨by omega, rfl⟩; omega]
    · by_contra hnot
      push Not at hnot
      have hr0 : g.succRank2Mod ⟨g.durfee - 1, by omega⟩ = 0 := by
        rw [TwoModGraph.succRank2Mod_eq_coords]
        simp only [Nat.sub_add_cancel hk, Finset.Icc_self, Finset.sum_singleton]
        have heR : g.rightEvenMult g.durfee = 0 := by omega
        have heB : g.bottomEvenMult g.durfee = 0 := by omega
        have hoR : g.rightOdd g.durfee = false := Bool.eq_false_iff.mpr hnot.2.1
        have hoB : g.bottomOdd g.durfee = false := Bool.eq_false_iff.mpr hnot.2.2.2
        simp [heR, heB, hoR, hoB]
      have hone := hc hk hr0
      have hd1_t := (g.durfeeOne_eq_true).mpr ⟨hk, hone⟩
      rw [hd1] at hd1_t; exact Bool.noConfusion hd1_t
  · rintro ⟨hdisj, hlast⟩
    refine ⟨(isBasisDiagram_iff_basisChar g.diagram).mp ?_, fun hk hr0 ↦ ?_⟩
    · rw [isBasisDiagram_iff_basisChar, basisChar_iff]
      intro j hjR hjB
      have hbd := rowLens_mem_bounds g.diagram.durfeeRightArm_rowLen_zero_le hjR
      rw [← TwoModGraph.durfee_def] at hbd
      have hR := g.rightColMult_eq_even_add_odd j
      have hB := g.bottomRowMult_eq_even_add_odd j
      have hpR : 0 < rightColMult g.diagram j := by
        rw [rightColMult_def]; exact List.count_pos_iff.mpr hjR
      have hpB : 0 < bottomRowMult g.diagram j := by
        rw [bottomRowMult_def]; exact List.count_pos_iff.mpr hjB
      rcases hdisj j (Finset.mem_Icc.mpr hbd) with ⟨he0, ho0⟩ | ⟨he0, ho0⟩
      · simp [he0, ho0] at hR; omega
      · simp [he0, ho0] at hB; omega
    · by_contra hnot
      have hd1_f : g.durfeeOne = false := by
        rw [Bool.eq_false_iff, ne_eq, g.durfeeOne_eq_true]
        rintro ⟨_, hone⟩; exact hnot hone
      have hl := hlast hk hd1_f
      rw [TwoModGraph.succRank2Mod_eq_coords] at hr0
      simp only [Nat.sub_add_cancel hk, Finset.Icc_self, Finset.sum_singleton] at hr0
      rcases hdisj g.durfee (Finset.mem_Icc.mpr ⟨hk, le_refl _⟩) with ⟨he0, ho0⟩ | ⟨he0, ho0⟩
      · simp only [he0, ho0, Bool.false_eq_true, ↓reduceIte, zero_sub] at hr0 hl
        cases hbo : g.bottomOdd g.durfee <;> simp [hbo] at hr0 hl <;> omega
      · simp only [he0, ho0, Bool.false_eq_true, ↓reduceIte, sub_zero] at hr0 hl
        cases hro : g.rightOdd g.durfee <;> simp [hro] at hr0 hl <;> omega

theorem minBasis_case_sum_eq_coeff {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    (d1 : Bool) (ζ : R) (n : ℕ) :
    (if d1 then minBasis2ModCase1Series R k ζ else minBasis2ModCase2Series R k ζ).coeff n =
      ∑ h ∈ (Finset.univ : Finset {h : TwoModGraph // h.IsBasis2Mod ∧ h.size = n}).filter
          (fun h ↦ h.1.IsMinBasis2Mod ∧ h.1.durfee = k ∧ h.1.durfeeOne = d1),
        ζ ^ h.1.lsig2Mod := by
  classical
  -- Group minimal basis graphs by their unslid primary graph `slideLengths2Mod h ∅`
  let unslideL (h : {h : TwoModGraph // h.IsBasis2Mod ∧ h.size = n}) :
      {g : TwoModGraph // g.IsPrimary2Mod ∧ g.size = n} :=
    ⟨slideLengths2Mod h.1 ∅, by
      have hg_p : (slideLengths2Mod h.1 ∅).IsPrimary2Mod := by
        rw [TwoModGraph.isPrimary2Mod_iff_coords]
        intro j hj
        rw [durfee_slideLengths2Mod, Finset.mem_Icc] at hj
        exact ⟨by rw [bottomEvenMult_slideLengths2Mod h.1 ∅ hj.1 hj.2]; simp,
          by rw [bottomOdd_slideLengths2Mod h.1 ∅ hj.1 hj.2]; simp⟩
      have hg_sz : (slideLengths2Mod h.1 ∅).size = n := by
        have h1 := (slideLengths2Mod h.1 ∅).size_add_durfeeOne_eq_coords
        have h2 := h.1.size_add_durfeeOne_eq_coords
        rw [h.2.2] at h2
        rw [durfee_slideLengths2Mod, durfeeOne_slideLengths2Mod] at h1
        have hsum : (∑ j ∈ Finset.Icc 1 h.1.durfee,
            (2 * j * ((slideLengths2Mod h.1 ∅).rightEvenMult j +
                (slideLengths2Mod h.1 ∅).bottomEvenMult j) +
              (2 * j - 1) * ((if (slideLengths2Mod h.1 ∅).rightOdd j then 1 else 0) +
                (if (slideLengths2Mod h.1 ∅).bottomOdd j then 1 else 0)))) =
            ∑ j ∈ Finset.Icc 1 h.1.durfee,
              (2 * j * (h.1.rightEvenMult j + h.1.bottomEvenMult j) +
                (2 * j - 1) * ((if h.1.rightOdd j then 1 else 0) +
                  (if h.1.bottomOdd j then 1 else 0))) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hb := (h.1.isBasis2Mod_iff_coords).mp h.2.1 j hj
          rw [Finset.mem_Icc] at hj
          rw [rightEvenMult_slideLengths2Mod h.1 ∅ hj.1 hj.2,
            bottomEvenMult_slideLengths2Mod h.1 ∅ hj.1 hj.2,
            rightOdd_slideLengths2Mod h.1 ∅ hj.1 hj.2,
            bottomOdd_slideLengths2Mod h.1 ∅ hj.1 hj.2]
          simp only [Finset.notMem_empty, ↓reduceIte, add_zero]
          rcases hb.2 with h0 | h0 <;>
            cases hro : h.1.rightOdd j <;> cases hbo : h.1.bottomOdd j <;> simp_all
        omega
      exact ⟨hg_p, hg_sz⟩⟩
  let PrimPred (g : TwoModGraph) : Prop :=
    g.durfee = k ∧ g.durfeeOne = d1 ∧
      (d1 = false → 0 < g.rightEvenMult k ∨ g.rightOdd k = true)
  have hmaps : ∀ h ∈ (Finset.univ : Finset {h : TwoModGraph // h.IsBasis2Mod ∧ h.size = n}).filter
      (fun h ↦ h.1.IsMinBasis2Mod ∧ h.1.durfee = k ∧ h.1.durfeeOne = d1),
      unslideL h ∈ (Finset.univ : Finset {g : TwoModGraph // g.IsPrimary2Mod ∧ g.size = n}).filter
        (fun g ↦ PrimPred g.1) := by
    intro h hh
    rw [Finset.mem_filter] at hh ⊢
    obtain ⟨_, hmin, hdk, hd1_eq⟩ := hh
    have hm := (minBasis2Mod_iff_coords_explicit h.1).mp hmin
    refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · exact (durfee_slideLengths2Mod h.1 ∅).trans hdk
    · exact (durfeeOne_slideLengths2Mod h.1 ∅).trans hd1_eq
    · intro hd1_f
      have hl := hm.2 (by omega) (hd1_eq.trans hd1_f)
      rw [hdk] at hl
      dsimp only [unslideL]
      rw [rightEvenMult_slideLengths2Mod h.1 ∅ (by omega) (by omega),
        rightOdd_slideLengths2Mod h.1 ∅ (by omega) (by omega)]
      simp only [Finset.notMem_empty, ↓reduceIte]
      rcases hl with hp | ho | hp | ho
      · left; omega
      · right; simp [ho]
      · left; omega
      · right; simp [ho]
  have hRHS_group :
      (∑ h ∈ (Finset.univ : Finset {h : TwoModGraph // h.IsBasis2Mod ∧ h.size = n}).filter
          (fun h ↦ h.1.IsMinBasis2Mod ∧ h.1.durfee = k ∧ h.1.durfeeOne = d1),
        ζ ^ h.1.lsig2Mod) =
      ∑ g ∈ (Finset.univ : Finset {g : TwoModGraph // g.IsPrimary2Mod ∧ g.size = n}).filter
          (fun g ↦ PrimPred g.1),
        (1 + ζ) ^ (activeRightLengths g.1).card := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    rw [Finset.mem_filter] at hg
    have hg_prim := (g.1.isPrimary2Mod_iff_coords).mp g.2.1
    have hpow_sum : ∑ L ∈ (activeRightLengths g.1).powerset, ζ ^ L.card =
        (1 + ζ) ^ (activeRightLengths g.1).card := by
      induction activeRightLengths g.1 using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.powerset_insert, Finset.sum_union, Finset.card_insert_of_notMem ha,
          pow_succ, mul_add, mul_one, ih]
        · congr 1
          rw [Finset.sum_image]
          · rw [← ih, Finset.sum_mul]
            refine Finset.sum_congr rfl fun t ht ↦ ?_
            have hnot : a ∉ t := fun hmem ↦ ha (Finset.mem_powerset.mp ht hmem)
            rw [Finset.card_insert_of_notMem hnot, pow_succ]
          · intro x hx y hy hxy
            have hx' : a ∉ x := fun hmem ↦ ha (Finset.mem_powerset.mp hx hmem)
            have hy' : a ∉ y := fun hmem ↦ ha (Finset.mem_powerset.mp hy hmem)
            have := congrArg (fun u ↦ u.erase a) hxy
            simpa [Finset.erase_insert hx', Finset.erase_insert hy'] using this
        · rw [Finset.disjoint_left]
          intro t ht hmem
          rw [Finset.mem_image] at hmem
          obtain ⟨u, _, rfl⟩ := hmem
          exact ha (Finset.mem_powerset.mp ht (Finset.mem_insert_self a u))
    rw [← hpow_sum]
    symm
    refine Finset.sum_bij
      (fun L _ ↦
        ⟨slideLengths2Mod g.1 L, by
          rw [TwoModGraph.isBasis2Mod_iff_coords]
          intro j hj
          rw [durfee_slideLengths2Mod, Finset.mem_Icc] at hj
          rw [rightEvenMult_slideLengths2Mod g.1 L hj.1 hj.2,
            bottomEvenMult_slideLengths2Mod g.1 L hj.1 hj.2,
            rightOdd_slideLengths2Mod g.1 L hj.1 hj.2,
            bottomOdd_slideLengths2Mod g.1 L hj.1 hj.2]
          by_cases hL : j ∈ L <;> simp [hL],
          by
            have h1 := (slideLengths2Mod g.1 L).size_add_durfeeOne_eq_coords
            have h2 := g.1.size_add_durfeeOne_eq_coords
            rw [g.2.2] at h2
            rw [durfee_slideLengths2Mod, durfeeOne_slideLengths2Mod] at h1
            have hsum : (∑ j ∈ Finset.Icc 1 g.1.durfee,
                (2 * j * ((slideLengths2Mod g.1 L).rightEvenMult j +
                    (slideLengths2Mod g.1 L).bottomEvenMult j) +
                  (2 * j - 1) * ((if (slideLengths2Mod g.1 L).rightOdd j then 1 else 0) +
                    (if (slideLengths2Mod g.1 L).bottomOdd j then 1 else 0)))) =
                ∑ j ∈ Finset.Icc 1 g.1.durfee,
                  (2 * j * (g.1.rightEvenMult j + g.1.bottomEvenMult j) +
                    (2 * j - 1) * ((if g.1.rightOdd j then 1 else 0) +
                      (if g.1.bottomOdd j then 1 else 0))) := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              obtain ⟨he0, ho0⟩ := hg_prim j hj
              rw [Finset.mem_Icc] at hj
              rw [rightEvenMult_slideLengths2Mod g.1 L hj.1 hj.2,
                bottomEvenMult_slideLengths2Mod g.1 L hj.1 hj.2,
                rightOdd_slideLengths2Mod g.1 L hj.1 hj.2,
                bottomOdd_slideLengths2Mod g.1 L hj.1 hj.2, he0, ho0]
              by_cases hL : j ∈ L <;> cases g.1.rightOdd j <;> simp [hL]
            omega⟩) ?_ ?_ ?_ ?_
    · intro L hL
      rw [Finset.mem_powerset] at hL
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩
      · rw [minBasis2Mod_iff_coords_explicit]
        refine ⟨fun j hj ↦ ?_, fun _ hd1_f ↦ ?_⟩
        · rw [durfee_slideLengths2Mod, Finset.mem_Icc] at hj
          rw [rightEvenMult_slideLengths2Mod g.1 L hj.1 hj.2,
            bottomEvenMult_slideLengths2Mod g.1 L hj.1 hj.2,
            rightOdd_slideLengths2Mod g.1 L hj.1 hj.2,
            bottomOdd_slideLengths2Mod g.1 L hj.1 hj.2]
          by_cases hjL : j ∈ L <;> simp [hjL]
        · dsimp only
          rw [durfeeOne_slideLengths2Mod] at hd1_f
          have hl := hg.2.2.2 (hg.2.2.1.symm.trans hd1_f)
          rw [durfee_slideLengths2Mod, hg.2.1,
            rightEvenMult_slideLengths2Mod g.1 L hk (by rw [hg.2.1]),
            bottomEvenMult_slideLengths2Mod g.1 L hk (by rw [hg.2.1]),
            rightOdd_slideLengths2Mod g.1 L hk (by rw [hg.2.1]),
            bottomOdd_slideLengths2Mod g.1 L hk (by rw [hg.2.1])]
          obtain ⟨he0, ho0⟩ := hg_prim k (Finset.mem_Icc.mpr ⟨hk, by rw [hg.2.1]⟩)
          rw [he0, ho0, add_zero, Bool.or_false]
          by_cases hkL : k ∈ L
          · simp only [hkL, ↓reduceIte]
            rcases hl with hp | ho
            · exact Or.inr (Or.inr (Or.inl hp))
            · exact Or.inr (Or.inr (Or.inr ho))
          · simp only [hkL, ↓reduceIte]
            rcases hl with hp | ho
            · exact Or.inl hp
            · exact Or.inr (Or.inl ho)
      · exact (durfee_slideLengths2Mod g.1 L).trans hg.2.1
      · exact (durfeeOne_slideLengths2Mod g.1 L).trans hg.2.2.1
      · apply Subtype.ext
        apply TwoModGraph.ext_coords
        · simp [unslideL]
        · simp [unslideL]
        · intro j hj
          have hj' : j ∈ Finset.Icc 1 g.1.durfee := by simpa [unslideL] using hj
          obtain ⟨he0, _⟩ := hg_prim j hj'
          rw [Finset.mem_Icc] at hj'
          dsimp only [unslideL]
          rw [rightEvenMult_slideLengths2Mod (slideLengths2Mod g.1 L) ∅ hj'.1
              (by simpa using hj'.2),
            rightEvenMult_slideLengths2Mod g.1 L hj'.1 hj'.2,
            bottomEvenMult_slideLengths2Mod g.1 L hj'.1 hj'.2, he0, add_zero]
          by_cases hjL : j ∈ L <;> simp [hjL]
        · intro j hj
          have hj' : j ∈ Finset.Icc 1 g.1.durfee := by simpa [unslideL] using hj
          obtain ⟨he0, _⟩ := hg_prim j hj'
          rw [Finset.mem_Icc] at hj'
          dsimp only [unslideL]
          rw [bottomEvenMult_slideLengths2Mod (slideLengths2Mod g.1 L) ∅ hj'.1
            (by simpa using hj'.2)]
          simp [he0]
        · intro j hj
          have hj' : j ∈ Finset.Icc 1 g.1.durfee := by simpa [unslideL] using hj
          obtain ⟨_, ho0⟩ := hg_prim j hj'
          rw [Finset.mem_Icc] at hj'
          dsimp only [unslideL]
          rw [rightOdd_slideLengths2Mod (slideLengths2Mod g.1 L) ∅ hj'.1 (by simpa using hj'.2),
            rightOdd_slideLengths2Mod g.1 L hj'.1 hj'.2,
            bottomOdd_slideLengths2Mod g.1 L hj'.1 hj'.2, ho0, Bool.or_false]
          by_cases hjL : j ∈ L <;> simp [hjL]
        · intro j hj
          have hj' : j ∈ Finset.Icc 1 g.1.durfee := by simpa [unslideL] using hj
          obtain ⟨_, ho0⟩ := hg_prim j hj'
          rw [Finset.mem_Icc] at hj'
          dsimp only [unslideL]
          rw [bottomOdd_slideLengths2Mod (slideLengths2Mod g.1 L) ∅ hj'.1 (by simpa using hj'.2)]
          simp [ho0]
    · intro L₁ hL₁ L₂ hL₂ heq
      rw [Finset.mem_powerset] at hL₁ hL₂
      have hval := congrArg Subtype.val heq
      ext j
      constructor
      · intro hj1
        have hja := hL₁ hj1
        rw [activeRightLengths, Finset.mem_filter] at hja
        obtain ⟨he0, ho0⟩ := hg_prim j hja.1
        have hj' := Finset.mem_Icc.mp hja.1
        by_contra hj2
        rcases hja.2 with hp | ho
        · have := congrArg (fun x : TwoModGraph ↦ x.bottomEvenMult j) hval
          rw [bottomEvenMult_slideLengths2Mod g.1 L₁ hj'.1 hj'.2,
            bottomEvenMult_slideLengths2Mod g.1 L₂ hj'.1 hj'.2] at this
          simp [hj1, hj2, he0] at this; omega
        · have := congrArg (fun x : TwoModGraph ↦ x.bottomOdd j) hval
          rw [bottomOdd_slideLengths2Mod g.1 L₁ hj'.1 hj'.2,
            bottomOdd_slideLengths2Mod g.1 L₂ hj'.1 hj'.2] at this
          simp [hj1, hj2, ho, ho0] at this
      · intro hj2
        have hja := hL₂ hj2
        rw [activeRightLengths, Finset.mem_filter] at hja
        obtain ⟨he0, ho0⟩ := hg_prim j hja.1
        have hj' := Finset.mem_Icc.mp hja.1
        by_contra hj1
        rcases hja.2 with hp | ho
        · have := congrArg (fun x : TwoModGraph ↦ x.bottomEvenMult j) hval
          rw [bottomEvenMult_slideLengths2Mod g.1 L₁ hj'.1 hj'.2,
            bottomEvenMult_slideLengths2Mod g.1 L₂ hj'.1 hj'.2] at this
          simp [hj1, hj2, he0] at this; omega
        · have := congrArg (fun x : TwoModGraph ↦ x.bottomOdd j) hval
          rw [bottomOdd_slideLengths2Mod g.1 L₁ hj'.1 hj'.2,
            bottomOdd_slideLengths2Mod g.1 L₂ hj'.1 hj'.2] at this
          simp [hj1, hj2, ho, ho0] at this
    · intro h hh
      rw [Finset.mem_filter, Finset.mem_filter] at hh
      have hu_eq : slideLengths2Mod h.1 ∅ = g.1 := congrArg Subtype.val hh.2
      have hmin_c := ((minBasis2Mod_iff_coords_explicit h.1).mp hh.1.2.1).1
      let L := activeBottomLengths h.1
      refine ⟨L, ?_, ?_⟩
      · rw [Finset.mem_powerset]
        intro j hj
        dsimp only [L] at hj
        rw [activeBottomLengths, Finset.mem_filter] at hj
        rw [activeRightLengths, Finset.mem_filter, ← hu_eq]
        have hj' := Finset.mem_Icc.mp hj.1
        rw [durfee_slideLengths2Mod,
          rightEvenMult_slideLengths2Mod h.1 ∅ hj'.1 hj'.2,
          rightOdd_slideLengths2Mod h.1 ∅ hj'.1 hj'.2]
        refine ⟨hj.1, ?_⟩
        simp only [Finset.notMem_empty, ↓reduceIte]
        rcases hj.2 with hp | ho
        · left; omega
        · right; simp [ho]
      · apply Subtype.ext
        dsimp only
        rw [← hu_eq]
        apply TwoModGraph.ext_coords
        · simp
        · simp
        · intro j hj
          have hj_h : j ∈ Finset.Icc 1 h.1.durfee := by simpa using hj
          have hj' := Finset.mem_Icc.mp hj_h
          rw [rightEvenMult_slideLengths2Mod (slideLengths2Mod h.1 ∅) L hj'.1
              (by simpa using hj'.2),
            rightEvenMult_slideLengths2Mod h.1 ∅ hj'.1 hj'.2,
            bottomEvenMult_slideLengths2Mod h.1 ∅ hj'.1 hj'.2]
          simp only [Finset.notMem_empty, ↓reduceIte, add_zero]
          rcases hmin_c j hj_h with ⟨he0, ho0⟩ | ⟨he0, ho0⟩
          · by_cases hp : 0 < h.1.bottomEvenMult j
            · have hjL : j ∈ L := Finset.mem_filter.mpr ⟨hj_h, Or.inl hp⟩
              simp [hjL, he0]
            · simp [he0, show h.1.bottomEvenMult j = 0 by omega]
          · have hjL : j ∉ L := by
              dsimp only [L]; rw [activeBottomLengths, Finset.mem_filter]; simp [he0, ho0]
            simp [hjL, he0]
        · intro j hj
          have hj_h : j ∈ Finset.Icc 1 h.1.durfee := by simpa using hj
          have hj' := Finset.mem_Icc.mp hj_h
          rw [bottomEvenMult_slideLengths2Mod (slideLengths2Mod h.1 ∅) L hj'.1
              (by simpa using hj'.2),
            rightEvenMult_slideLengths2Mod h.1 ∅ hj'.1 hj'.2,
            bottomEvenMult_slideLengths2Mod h.1 ∅ hj'.1 hj'.2]
          simp only [Finset.notMem_empty, ↓reduceIte, add_zero]
          rcases hmin_c j hj_h with ⟨he0, ho0⟩ | ⟨he0, ho0⟩
          · by_cases hp : 0 < h.1.bottomEvenMult j
            · have hjL : j ∈ L := Finset.mem_filter.mpr ⟨hj_h, Or.inl hp⟩
              simp [hjL, he0]
            · simp [he0, show h.1.bottomEvenMult j = 0 by omega]
          · have hjL : j ∉ L := by
              dsimp only [L]; rw [activeBottomLengths, Finset.mem_filter]; simp [he0, ho0]
            simp [hjL, he0]
        · intro j hj
          have hj_h : j ∈ Finset.Icc 1 h.1.durfee := by simpa using hj
          have hj' := Finset.mem_Icc.mp hj_h
          rw [rightOdd_slideLengths2Mod (slideLengths2Mod h.1 ∅) L hj'.1 (by simpa using hj'.2),
            rightOdd_slideLengths2Mod h.1 ∅ hj'.1 hj'.2,
            bottomOdd_slideLengths2Mod h.1 ∅ hj'.1 hj'.2]
          simp only [Finset.notMem_empty, ↓reduceIte, Bool.or_false]
          rcases hmin_c j hj_h with ⟨he0, ho0⟩ | ⟨he0, ho0⟩
          · cases hbo : h.1.bottomOdd j
            · simp [ho0]
            · have hjL : j ∈ L := Finset.mem_filter.mpr ⟨hj_h, Or.inr hbo⟩
              simp [hjL, ho0]
          · have hjL : j ∉ L := by
              dsimp only [L]; rw [activeBottomLengths, Finset.mem_filter]; simp [he0, ho0]
            simp [hjL, ho0]
        · intro j hj
          have hj_h : j ∈ Finset.Icc 1 h.1.durfee := by simpa using hj
          have hj' := Finset.mem_Icc.mp hj_h
          rw [bottomOdd_slideLengths2Mod (slideLengths2Mod h.1 ∅) L hj'.1 (by simpa using hj'.2),
            rightOdd_slideLengths2Mod h.1 ∅ hj'.1 hj'.2,
            bottomOdd_slideLengths2Mod h.1 ∅ hj'.1 hj'.2]
          simp only [Finset.notMem_empty, ↓reduceIte, Bool.or_false]
          rcases hmin_c j hj_h with ⟨he0, ho0⟩ | ⟨he0, ho0⟩
          · cases hbo : h.1.bottomOdd j
            · simp [ho0]
            · have hjL : j ∈ L := Finset.mem_filter.mpr ⟨hj_h, Or.inr hbo⟩
              simp [hjL, ho0]
          · have hjL : j ∉ L := by
              dsimp only [L]; rw [activeBottomLengths, Finset.mem_filter]; simp [he0, ho0]
            simp [hjL, ho0]
    · intro L hL
      rw [Finset.mem_powerset] at hL
      dsimp only
      rw [(slideLengths2Mod g.1 L).lsig2Mod_eq_coords]
      congr 1
      have hset : ((Finset.Icc 1 (slideLengths2Mod g.1 L).durfee).filter fun j ↦
          0 < (slideLengths2Mod g.1 L).bottomEvenMult j ∨
            (slideLengths2Mod g.1 L).bottomOdd j = true) = L := by
        ext j
        rw [Finset.mem_filter, durfee_slideLengths2Mod]
        constructor
        · rintro ⟨hj, hp | ho⟩
          · rw [Finset.mem_Icc] at hj
            rw [bottomEvenMult_slideLengths2Mod g.1 L hj.1 hj.2] at hp
            by_contra hnot; simp [hnot] at hp
          · rw [Finset.mem_Icc] at hj
            rw [bottomOdd_slideLengths2Mod g.1 L hj.1 hj.2] at ho
            by_contra hnot; simp [hnot] at ho
        · intro hjL
          have hja := hL hjL
          rw [activeRightLengths, Finset.mem_filter] at hja
          have hj' := Finset.mem_Icc.mp hja.1
          refine ⟨hja.1, ?_⟩
          rw [bottomEvenMult_slideLengths2Mod g.1 L hj'.1 hj'.2,
            bottomOdd_slideLengths2Mod g.1 L hj'.1 hj'.2]
          simp only [hjL, ↓reduceIte]
          rcases hja.2 with hp | ho
          · left; omega
          · right; simp [ho]
      rw [hset]
  rw [hRHS_group]
  dsimp only [PrimPred]
  clear hRHS_group hmaps unslideL PrimPred
  cases d1
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold minBasis2ModCase2Series
    have hprod_eq : ((∏ j ∈ Finset.range (k - 1), minBasisLevelFactor R (j + 1) ζ) *
        minBasisTopFactor R k ζ) =
        (∏ j ∈ Finset.range k, minBasisLevelFactor R (j + 1) ζ) -
          ∏ j ∈ Finset.range (k - 1), minBasisLevelFactor R (j + 1) ζ := by
      have hk_s : k = (k - 1) + 1 := by omega
      conv_rhs => rw [hk_s, Finset.prod_range_succ, Nat.sub_add_cancel hk]
      rw [minBasisTopFactor_eq_sub_one]; ring
    rw [mul_assoc, hprod_eq, PowerSeries.coeff_X_pow_mul']
    by_cases hbn : 2 * k ^ 2 ≤ n
    · simp only [hbn, ↓reduceIte, map_sub, coeff_prod_minBasisLevelFactor]
      let r := n - 2 * k ^ 2
      have hdiff_sum :
          (∑ c ∈ Finset.univ.filter (fun c : Fin k → Fin (r + 1) × Bool ↦
              ∑ i : Fin k, (2 * (i.1 + 1) * (c i).1.1 +
                (2 * (i.1 + 1) - 1) * (if (c i).2 then 1 else 0)) = r),
            ∏ i : Fin k, (if (c i).1.1 = 0 ∧ (c i).2 = false then 1 else 1 + ζ)) -
          (∑ c ∈ Finset.univ.filter (fun c : Fin (k - 1) → Fin (r + 1) × Bool ↦
              ∑ i : Fin (k - 1), (2 * (i.1 + 1) * (c i).1.1 +
                (2 * (i.1 + 1) - 1) * (if (c i).2 then 1 else 0)) = r),
            ∏ i : Fin (k - 1), (if (c i).1.1 = 0 ∧ (c i).2 = false then 1 else 1 + ζ)) =
          ∑ c ∈ Finset.univ.filter (fun c : Fin k → Fin (r + 1) × Bool ↦
              (∑ i : Fin k, (2 * (i.1 + 1) * (c i).1.1 +
                (2 * (i.1 + 1) - 1) * (if (c i).2 then 1 else 0)) = r) ∧
                ¬ ((c ⟨k - 1, by omega⟩).1.1 = 0 ∧ (c ⟨k - 1, by omega⟩).2 = false)),
            ∏ i : Fin k, (if (c i).1.1 = 0 ∧ (c i).2 = false then 1 else 1 + ζ) := by
        have hsp := Finset.sum_filter_add_sum_filter_not
          (s := Finset.univ.filter (fun c : Fin k → Fin (r + 1) × Bool ↦
            ∑ i : Fin k, (2 * (i.1 + 1) * (c i).1.1 +
              (2 * (i.1 + 1) - 1) * (if (c i).2 then 1 else 0)) = r))
          (p := fun c : Fin k → Fin (r + 1) × Bool ↦
            (c ⟨k - 1, by omega⟩).1.1 = 0 ∧ (c ⟨k - 1, by omega⟩).2 = false)
          (f := fun c ↦ ∏ i : Fin k, (if (c i).1.1 = 0 ∧ (c i).2 = false then 1 else 1 + ζ))
        have hzero_part :
            (∑ c ∈ (Finset.univ.filter (fun c : Fin k → Fin (r + 1) × Bool ↦
                ∑ i : Fin k, (2 * (i.1 + 1) * (c i).1.1 +
                  (2 * (i.1 + 1) - 1) * (if (c i).2 then 1 else 0)) = r)).filter
                (fun c ↦ (c ⟨k - 1, by omega⟩).1.1 = 0 ∧ (c ⟨k - 1, by omega⟩).2 = false),
              ∏ i : Fin k, (if (c i).1.1 = 0 ∧ (c i).2 = false then 1 else 1 + ζ)) =
            ∑ c₀ ∈ Finset.univ.filter (fun c : Fin (k - 1) → Fin (r + 1) × Bool ↦
                ∑ i : Fin (k - 1), (2 * (i.1 + 1) * (c i).1.1 +
                  (2 * (i.1 + 1) - 1) * (if (c i).2 then 1 else 0)) = r),
              ∏ i : Fin (k - 1), (if (c₀ i).1.1 = 0 ∧ (c₀ i).2 = false then 1 else 1 + ζ) := by
          have hk_s : k = (k - 1) + 1 := by omega
          refine Finset.sum_bij (fun c _ j ↦ c ⟨j.1, by omega⟩) ?_ ?_ ?_ ?_
          · intro c hc
            rw [Finset.mem_filter, Finset.mem_filter] at hc
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            have hsum_k : ∑ i : Fin k, (2 * (i.1 + 1) * (c i).1.1 +
                (2 * (i.1 + 1) - 1) * (if (c i).2 then 1 else 0)) =
                (∑ j : Fin (k - 1), (2 * (j.1 + 1) * (c ⟨j.1, by omega⟩).1.1 +
                  (2 * (j.1 + 1) - 1) * (if (c ⟨j.1, by omega⟩).2 then 1 else 0))) +
                (2 * k * (c ⟨k - 1, by omega⟩).1.1 +
                  (2 * k - 1) * (if (c ⟨k - 1, by omega⟩).2 then 1 else 0)) := by
              have := Fin.sum_univ_castSucc (n := k - 1)
                (fun i : Fin ((k - 1) + 1) ↦ 2 * (i.1 + 1) * (c ⟨i.1, by omega⟩).1.1 +
                  (2 * (i.1 + 1) - 1) * (if (c ⟨i.1, by omega⟩).2 then 1 else 0))
              simpa [Fin.last, ← hk_s] using
                (Fintype.sum_equiv (finCongr hk_s) _ _ fun i ↦ by simp).trans this
            rw [hc.2.1, hc.2.2] at hsum_k
            simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] at hsum_k
            exact hsum_k.symm.trans hc.1.2
          · intro c₁ hc₁ c₂ hc₂ heq
            rw [Finset.mem_filter] at hc₁ hc₂
            funext i
            by_cases hil : i.1 < k - 1
            · exact congrFun heq ⟨i.1, hil⟩
            · have hi : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hi]
              exact Prod.ext (Fin.ext (hc₁.2.1.trans hc₂.2.1.symm)) (hc₁.2.2.trans hc₂.2.2.symm)
          · intro c₀ hc₀
            rw [Finset.mem_filter] at hc₀
            let c : Fin k → Fin (r + 1) × Bool := fun i ↦
              if h : i.1 < k - 1 then c₀ ⟨i.1, h⟩ else (⟨0, Nat.zero_lt_succ r⟩, false)
            refine ⟨c, ?_, ?_⟩
            · rw [Finset.mem_filter, Finset.mem_filter]
              have hsum_k : ∑ i : Fin k, (2 * (i.1 + 1) * (c i).1.1 +
                  (2 * (i.1 + 1) - 1) * (if (c i).2 then 1 else 0)) = r := by
                have := Fin.sum_univ_castSucc (n := k - 1)
                  (fun i : Fin ((k - 1) + 1) ↦ 2 * (i.1 + 1) * (c ⟨i.1, by omega⟩).1.1 +
                    (2 * (i.1 + 1) - 1) * (if (c ⟨i.1, by omega⟩).2 then 1 else 0))
                have htot := (Fintype.sum_equiv (finCongr hk_s)
                  (fun i : Fin k ↦ 2 * (i.1 + 1) * (c i).1.1 +
                    (2 * (i.1 + 1) - 1) * (if (c i).2 then 1 else 0))
                  _ fun i ↦ by simp).trans this
                have h1 : ∑ j : Fin (k - 1), (2 * (j.1 + 1) * (c ⟨j.1, by omega⟩).1.1 +
                    (2 * (j.1 + 1) - 1) * (if (c ⟨j.1, by omega⟩).2 then 1 else 0)) = r := by
                  have hcon : ∀ j : Fin (k - 1), c ⟨j.1, by omega⟩ = c₀ j := fun j ↦ by
                    simp [c, j.2]
                  simp_rw [hcon]; exact hc₀.2
                have hlast : c ⟨k - 1, by omega⟩ = (⟨0, Nat.zero_lt_succ r⟩, false) := by simp [c]
                have htot' : ∑ i : Fin k, (2 * (i.1 + 1) * (c i).1.1 +
                    (2 * (i.1 + 1) - 1) * (if (c i).2 then 1 else 0)) =
                    (∑ j : Fin (k - 1), (2 * (j.1 + 1) * (c ⟨j.1, by omega⟩).1.1 +
                      (2 * (j.1 + 1) - 1) * (if (c ⟨j.1, by omega⟩).2 then 1 else 0))) +
                    (2 * k * (c ⟨k - 1, by omega⟩).1.1 +
                      (2 * k - 1) * (if (c ⟨k - 1, by omega⟩).2 then 1 else 0)) := by
                  simpa [Fin.last, ← hk_s] using htot
                rw [h1, hlast] at htot'
                simpa using htot'
              exact ⟨⟨Finset.mem_univ _, hsum_k⟩, by simp [c]⟩
            · funext j; simp [c, j.2]
          · intro c hc
            rw [Finset.mem_filter] at hc
            have := Fin.prod_univ_castSucc (n := k - 1)
              (fun i : Fin ((k - 1) + 1) ↦
                if (c ⟨i.1, by omega⟩).1.1 = 0 ∧ (c ⟨i.1, by omega⟩).2 = false then 1 else 1 + ζ)
            have htot := (Fintype.prod_equiv (finCongr hk_s)
              (fun i : Fin k ↦ if (c i).1.1 = 0 ∧ (c i).2 = false then 1 else 1 + ζ)
              _ fun i ↦ by simp).trans this
            simpa [Fin.last, ← hk_s, hc.2.1, hc.2.2] using htot
        rw [hzero_part, Finset.filter_filter] at hsp
        rw [← hsp]; ring
      rw [hdiff_sum]
      symm
      refine Finset.sum_bij
        (fun g hg i ↦
          (⟨g.1.rightEvenMult (i.1 + 1), by
            have hsz := g.1.size_add_durfeeOne_eq_coords
            have hg' := Finset.mem_filter.mp hg
            rw [g.2.2, hg'.2.1, hg'.2.2.1] at hsz
            simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hsz
            have him : i.1 + 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            have hterm := Finset.single_le_sum
              (f := fun j ↦ 2 * j * (g.1.rightEvenMult j + g.1.bottomEvenMult j) +
                (2 * j - 1) * ((if g.1.rightOdd j then 1 else 0) +
                  (if g.1.bottomOdd j then 1 else 0)))
              (fun _ _ ↦ Nat.zero_le _) him
            have hle1 : g.1.rightEvenMult (i.1 + 1) ≤
                2 * (i.1 + 1) * (g.1.rightEvenMult (i.1 + 1) + g.1.bottomEvenMult (i.1 + 1)) := by
              calc g.1.rightEvenMult (i.1 + 1)
                  ≤ g.1.rightEvenMult (i.1 + 1) + g.1.bottomEvenMult (i.1 + 1) :=
                    Nat.le_add_right _ _
                _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
            omega⟩, g.1.rightOdd (i.1 + 1))) ?_ ?_ ?_ ?_
      · intro g hg
        rw [Finset.mem_filter] at hg ⊢
        have hprim := (g.1.isPrimary2Mod_iff_coords).mp g.2.1
        rw [hg.2.1] at hprim
        have hsz := g.1.size_add_durfeeOne_eq_coords
        rw [g.2.2, hg.2.1, hg.2.2.1] at hsz
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hsz
        have hsum_eq : ∑ i : Fin k, (2 * (i.1 + 1) * g.1.rightEvenMult (i.1 + 1) +
            (2 * (i.1 + 1) - 1) * (if g.1.rightOdd (i.1 + 1) then 1 else 0)) =
            ∑ j ∈ Finset.Icc 1 k,
              (2 * j * (g.1.rightEvenMult j + g.1.bottomEvenMult j) +
                (2 * j - 1) * ((if g.1.rightOdd j then 1 else 0) +
                  (if g.1.bottomOdd j then 1 else 0))) := by
          refine Finset.sum_bij (fun i _ ↦ i.1 + 1)
            (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (fun i₁ _ i₂ _ h ↦ Fin.ext (by omega))
            (fun j hj ↦ ⟨⟨j - 1, by rw [Finset.mem_Icc] at hj; omega⟩, Finset.mem_univ _,
              by rw [Finset.mem_Icc] at hj; dsimp only; omega⟩)
            (fun i _ ↦ by
              obtain ⟨he0, ho0⟩ := hprim (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
              simp [he0, ho0])
        refine ⟨Finset.mem_univ _, by dsimp only; rw [hsum_eq]; omega, ?_⟩
        dsimp only
        have hsub : k - 1 + 1 = k := by omega
        rw [hsub]
        have hl := hg.2.2.2 trivial
        rintro ⟨he0, ho0⟩
        rcases hl with hp | ho <;> [omega; (rw [ho] at ho0; exact Bool.noConfusion ho0)]
      · intro g₁ hg₁ g₂ hg₂ heq
        rw [Finset.mem_filter] at hg₁ hg₂
        apply Subtype.ext
        apply TwoModGraph.ext_coords (hg₁.2.1.trans hg₂.2.1.symm) (hg₁.2.2.1.trans hg₂.2.2.1.symm)
        · intro j hj
          rw [hg₁.2.1, Finset.mem_Icc] at hj
          have hv := congrArg (fun p : Fin (r + 1) × Bool ↦ p.1.1)
            (congrFun heq ⟨j - 1, by omega⟩)
          dsimp only at hv
          have hsub : j - 1 + 1 = j := by omega
          rwa [hsub] at hv
        · intro j hj
          exact ((g₁.1.isPrimary2Mod_iff_coords).mp g₁.2.1 j hj).1.trans
            ((g₂.1.isPrimary2Mod_iff_coords).mp g₂.2.1 j (by rwa [hg₂.2.1, ← hg₁.2.1])).1.symm
        · intro j hj
          rw [hg₁.2.1, Finset.mem_Icc] at hj
          have hv := congrArg Prod.snd (congrFun heq ⟨j - 1, by omega⟩)
          dsimp only at hv
          have hsub : j - 1 + 1 = j := by omega
          rwa [hsub] at hv
        · intro j hj
          exact ((g₁.1.isPrimary2Mod_iff_coords).mp g₁.2.1 j hj).2.trans
            ((g₂.1.isPrimary2Mod_iff_coords).mp g₂.2.1 j (by rwa [hg₂.2.1, ← hg₁.2.1])).2.symm
      · intro c hc
        rw [Finset.mem_filter] at hc
        let eR : ℕ → ℕ := fun j ↦ if h : 1 ≤ j ∧ j ≤ k then (c ⟨j - 1, by omega⟩).1.1 else 0
        let oR : ℕ → Bool := fun j ↦ if h : 1 ≤ j ∧ j ≤ k then (c ⟨j - 1, by omega⟩).2 else false
        let g := TwoModGraph.ofCoords k false eR (fun _ ↦ 0) oR (fun _ ↦ false)
          (fun h ↦ Bool.noConfusion h)
        have hg_p : g.IsPrimary2Mod := by
          rw [TwoModGraph.isPrimary2Mod_iff_coords, TwoModGraph.durfee_ofCoords]
          intro j hj
          rw [Finset.mem_Icc] at hj
          exact ⟨TwoModGraph.bottomEvenMult_ofCoords _ _ _ _ _ _ _ hj.1 hj.2,
            TwoModGraph.bottomOdd_ofCoords _ _ _ _ _ _ _ hj.1 hj.2⟩
        have hg_sz : g.size = n := by
          have hsz := g.size_add_durfeeOne_eq_coords
          rw [TwoModGraph.durfee_ofCoords, TwoModGraph.durfeeOne_ofCoords] at hsz
          simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hsz
          have hsum_eq : ∑ j ∈ Finset.Icc 1 k,
              (2 * j * (g.rightEvenMult j + g.bottomEvenMult j) +
                (2 * j - 1) * ((if g.rightOdd j then 1 else 0) +
                  (if g.bottomOdd j then 1 else 0))) = r := by
            rw [← hc.2.1]
            refine Finset.sum_bij (fun j hj ↦ ⟨j - 1, by rw [Finset.mem_Icc] at hj; omega⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun a ha b' hb' h ↦ by
                rw [Finset.mem_Icc] at ha hb'
                have := congrArg Fin.val h; dsimp only at this; omega)
              (fun i _ ↦ ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
                Fin.ext (by dsimp only; omega)⟩)
              (fun j hj ↦ by
                rw [Finset.mem_Icc] at hj
                have heR_j : g.rightEvenMult j = eR j :=
                  TwoModGraph.rightEvenMult_ofCoords _ _ _ _ _ _ _ hj.1 hj.2
                have heB_j : g.bottomEvenMult j = 0 :=
                  TwoModGraph.bottomEvenMult_ofCoords _ _ _ _ _ _ _ hj.1 hj.2
                have hoR_j : g.rightOdd j = oR j :=
                  TwoModGraph.rightOdd_ofCoords _ _ _ _ _ _ _ hj.1 hj.2
                have hoB_j : g.bottomOdd j = false :=
                  TwoModGraph.bottomOdd_ofCoords _ _ _ _ _ _ _ hj.1 hj.2
                rw [heR_j, heB_j, hoR_j, hoB_j]
                have hsub : j - 1 + 1 = j := by omega
                simp [eR, oR, hj.1, hj.2, hsub])
          rw [hsum_eq] at hsz; omega
        refine ⟨⟨g, hg_p, hg_sz⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          TwoModGraph.durfee_ofCoords _ _ _ _ _ _ _,
          TwoModGraph.durfeeOne_ofCoords _ _ _ _ _ _ _, ?_⟩, ?_⟩
        · intro _
          dsimp only [g]
          rw [TwoModGraph.rightEvenMult_ofCoords _ _ _ _ _ _ _ hk (le_refl k),
            TwoModGraph.rightOdd_ofCoords _ _ _ _ _ _ _ hk (le_refl k)]
          simp only [eR, oR, hk, le_refl, and_self, ↓reduceDIte]
          by_contra hnot
          push Not at hnot
          exact hc.2.2 ⟨by omega, Bool.eq_false_iff.mpr hnot.2⟩
        · funext i
          apply Prod.ext
          · apply Fin.ext
            dsimp only [g]
            rw [TwoModGraph.rightEvenMult_ofCoords _ _ _ _ _ _ _ (by omega) (by omega)]
            have h1 : 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ k := ⟨by omega, by omega⟩
            simp [eR, h1.1, h1.2]
          · dsimp only [g]
            rw [TwoModGraph.rightOdd_ofCoords _ _ _ _ _ _ _ (by omega) (by omega)]
            have h1 : 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ k := ⟨by omega, by omega⟩
            simp [oR, h1.1, h1.2]
      · intro g hg
        rw [Finset.mem_filter] at hg
        have hact : (activeRightLengths g.1).card =
            ∑ i : Fin k,
              if g.1.rightEvenMult (i.1 + 1) = 0 ∧ g.1.rightOdd (i.1 + 1) = false
              then 0 else 1 := by
          rw [activeRightLengths, hg.2.1, Finset.card_eq_sum_ones, Finset.sum_filter]
          symm
          refine Finset.sum_bij (fun i _ ↦ i.1 + 1)
            (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (fun i₁ _ i₂ _ h ↦ Fin.ext (by omega))
            (fun j hj ↦ ⟨⟨j - 1, by rw [Finset.mem_Icc] at hj; omega⟩, Finset.mem_univ _,
              by rw [Finset.mem_Icc] at hj; dsimp only; omega⟩)
            (fun i _ ↦ by
              by_cases he : g.1.rightEvenMult (i.1 + 1) = 0 <;>
                cases g.1.rightOdd (i.1 + 1) <;> simp [he])
        rw [hact, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        dsimp only
        by_cases h0 : g.1.rightEvenMult (i.1 + 1) = 0 ∧ g.1.rightOdd (i.1 + 1) = false <;>
          simp [h0]
    · simp only [hbn, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero
      intro g hg
      rw [Finset.mem_filter] at hg
      exfalso
      have hsz := g.1.size_add_durfeeOne_eq_coords
      rw [g.2.2, hg.2.1, hg.2.2.1] at hsz
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hsz
      omega
  · simp only [↓reduceIte]
    unfold minBasis2ModCase1Series
    rw [PowerSeries.coeff_X_pow_mul']
    by_cases hbn : 2 * k ^ 2 - 1 ≤ n
    · simp only [hbn, ↓reduceIte, coeff_prod_minBasisLevelFactor]
      let r := n - (2 * k ^ 2 - 1)
      symm
      refine Finset.sum_bij
        (fun g hg i ↦
          (⟨g.1.rightEvenMult (i.1 + 1), by
            have hsz := g.1.size_add_durfeeOne_eq_coords
            have hg' := Finset.mem_filter.mp hg
            rw [g.2.2, hg'.2.1, hg'.2.2.1] at hsz
            simp only [↓reduceIte] at hsz
            have him : i.1 + 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            have hterm := Finset.single_le_sum
              (f := fun j ↦ 2 * j * (g.1.rightEvenMult j + g.1.bottomEvenMult j) +
                (2 * j - 1) * ((if g.1.rightOdd j then 1 else 0) +
                  (if g.1.bottomOdd j then 1 else 0)))
              (fun _ _ ↦ Nat.zero_le _) him
            have hle1 : g.1.rightEvenMult (i.1 + 1) ≤
                2 * (i.1 + 1) * (g.1.rightEvenMult (i.1 + 1) + g.1.bottomEvenMult (i.1 + 1)) := by
              calc g.1.rightEvenMult (i.1 + 1)
                  ≤ g.1.rightEvenMult (i.1 + 1) + g.1.bottomEvenMult (i.1 + 1) :=
                    Nat.le_add_right _ _
                _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
            have : 1 ≤ 2 * k ^ 2 := by nlinarith
            omega⟩, g.1.rightOdd (i.1 + 1))) ?_ ?_ ?_ ?_
      · intro g hg
        rw [Finset.mem_filter] at hg ⊢
        have hprim := (g.1.isPrimary2Mod_iff_coords).mp g.2.1
        rw [hg.2.1] at hprim
        have hlast := g.1.durfeeOne_implies_last_zero hg.2.2.1
        rw [hg.2.1] at hlast
        have hsz := g.1.size_add_durfeeOne_eq_coords
        rw [g.2.2, hg.2.1, hg.2.2.1] at hsz
        simp only [↓reduceIte] at hsz
        have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)] at hsz
        have hk0 : 2 * k * (g.1.rightEvenMult k + g.1.bottomEvenMult k) +
            (2 * k - 1) * ((if g.1.rightOdd k then 1 else 0) +
              (if g.1.bottomOdd k then 1 else 0)) = 0 := by
          simp [hlast.2.1, hlast.2.2.1, hlast.2.2.2.1, hlast.2.2.2.2]
        rw [hk0, zero_add] at hsz
        have hsum_eq : ∑ i : Fin (k - 1), (2 * (i.1 + 1) * g.1.rightEvenMult (i.1 + 1) +
            (2 * (i.1 + 1) - 1) * (if g.1.rightOdd (i.1 + 1) then 1 else 0)) =
            ∑ j ∈ Finset.Icc 1 (k - 1),
              (2 * j * (g.1.rightEvenMult j + g.1.bottomEvenMult j) +
                (2 * j - 1) * ((if g.1.rightOdd j then 1 else 0) +
                  (if g.1.bottomOdd j then 1 else 0))) := by
          refine Finset.sum_bij (fun i _ ↦ i.1 + 1)
            (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (fun i₁ _ i₂ _ h ↦ Fin.ext (by omega))
            (fun j hj ↦ ⟨⟨j - 1, by rw [Finset.mem_Icc] at hj; omega⟩, Finset.mem_univ _,
              by rw [Finset.mem_Icc] at hj; dsimp only; omega⟩)
            (fun i _ ↦ by
              obtain ⟨he0, ho0⟩ := hprim (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
              simp [he0, ho0])
        have : 1 ≤ 2 * k ^ 2 := by nlinarith
        exact ⟨Finset.mem_univ _, by dsimp only; rw [hsum_eq]; omega⟩
      · intro g₁ hg₁ g₂ hg₂ heq
        rw [Finset.mem_filter] at hg₁ hg₂
        apply Subtype.ext
        apply TwoModGraph.ext_coords (hg₁.2.1.trans hg₂.2.1.symm) (hg₁.2.2.1.trans hg₂.2.2.1.symm)
        · intro j hj
          rw [hg₁.2.1, Finset.mem_Icc] at hj
          by_cases hlt : j ≤ k - 1
          · have hv := congrArg (fun p : Fin (r + 1) × Bool ↦ p.1.1)
              (congrFun heq ⟨j - 1, by omega⟩)
            dsimp only at hv
            have hsub : j - 1 + 1 = j := by omega
            rwa [hsub] at hv
          · have hjk : j = k := by omega
            subst hjk
            have hl1 := g₁.1.durfeeOne_implies_last_zero hg₁.2.2.1
            have hl2 := g₂.1.durfeeOne_implies_last_zero hg₂.2.2.1
            rw [hg₁.2.1] at hl1; rw [hg₂.2.1] at hl2
            exact hl1.2.1.trans hl2.2.1.symm
        · intro j hj
          exact ((g₁.1.isPrimary2Mod_iff_coords).mp g₁.2.1 j hj).1.trans
            ((g₂.1.isPrimary2Mod_iff_coords).mp g₂.2.1 j (by rwa [hg₂.2.1, ← hg₁.2.1])).1.symm
        · intro j hj
          rw [hg₁.2.1, Finset.mem_Icc] at hj
          by_cases hlt : j ≤ k - 1
          · have hv := congrArg Prod.snd (congrFun heq ⟨j - 1, by omega⟩)
            dsimp only at hv
            have hsub : j - 1 + 1 = j := by omega
            rwa [hsub] at hv
          · have hjk : j = k := by omega
            subst hjk
            have hl1 := g₁.1.durfeeOne_implies_last_zero hg₁.2.2.1
            have hl2 := g₂.1.durfeeOne_implies_last_zero hg₂.2.2.1
            rw [hg₁.2.1] at hl1; rw [hg₂.2.1] at hl2
            exact hl1.2.2.2.1.trans hl2.2.2.2.1.symm
        · intro j hj
          exact ((g₁.1.isPrimary2Mod_iff_coords).mp g₁.2.1 j hj).2.trans
            ((g₂.1.isPrimary2Mod_iff_coords).mp g₂.2.1 j (by rwa [hg₂.2.1, ← hg₁.2.1])).2.symm
      · intro c hc
        rw [Finset.mem_filter] at hc
        let eR : ℕ → ℕ := fun j ↦ if h : 1 ≤ j ∧ j ≤ k - 1 then (c ⟨j - 1, by omega⟩).1.1 else 0
        let oR : ℕ → Bool :=
          fun j ↦ if h : 1 ≤ j ∧ j ≤ k - 1 then (c ⟨j - 1, by omega⟩).2 else false
        have hvalid : TwoModGraph.ValidCoords k true eR (fun _ ↦ 0) oR (fun _ ↦ false) := by
          intro _
          have hnot : ¬ (1 ≤ k ∧ k ≤ k - 1) := by omega
          exact ⟨by omega, by simp [eR, hnot], rfl, by simp [oR, hnot], rfl⟩
        let g := TwoModGraph.ofCoords k true eR (fun _ ↦ 0) oR (fun _ ↦ false) hvalid
        have hg_p : g.IsPrimary2Mod := by
          rw [TwoModGraph.isPrimary2Mod_iff_coords, TwoModGraph.durfee_ofCoords]
          intro j hj
          rw [Finset.mem_Icc] at hj
          exact ⟨TwoModGraph.bottomEvenMult_ofCoords _ _ _ _ _ _ _ hj.1 hj.2,
            TwoModGraph.bottomOdd_ofCoords _ _ _ _ _ _ _ hj.1 hj.2⟩
        have hg_sz : g.size = n := by
          have hsz := g.size_add_durfeeOne_eq_coords
          rw [TwoModGraph.durfee_ofCoords, TwoModGraph.durfeeOne_ofCoords] at hsz
          simp only [↓reduceIte] at hsz
          have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)] at hsz
          have hk0 : 2 * k * (g.rightEvenMult k + g.bottomEvenMult k) +
              (2 * k - 1) * ((if g.rightOdd k then 1 else 0) +
                (if g.bottomOdd k then 1 else 0)) = 0 := by
            have heR_k : g.rightEvenMult k = eR k :=
              TwoModGraph.rightEvenMult_ofCoords _ _ _ _ _ _ _ hk (le_refl k)
            have heB_k : g.bottomEvenMult k = 0 :=
              TwoModGraph.bottomEvenMult_ofCoords _ _ _ _ _ _ _ hk (le_refl k)
            have hoR_k : g.rightOdd k = oR k :=
              TwoModGraph.rightOdd_ofCoords _ _ _ _ _ _ _ hk (le_refl k)
            have hoB_k : g.bottomOdd k = false :=
              TwoModGraph.bottomOdd_ofCoords _ _ _ _ _ _ _ hk (le_refl k)
            rw [heR_k, heB_k, hoR_k, hoB_k]
            have hnot : ¬ (1 ≤ k ∧ k ≤ k - 1) := by omega
            simp [eR, oR, hnot]
          rw [hk0, zero_add] at hsz
          have hsum_eq : ∑ j ∈ Finset.Icc 1 (k - 1),
              (2 * j * (g.rightEvenMult j + g.bottomEvenMult j) +
                (2 * j - 1) * ((if g.rightOdd j then 1 else 0) +
                  (if g.bottomOdd j then 1 else 0))) = r := by
            dsimp only [r]
            rw [← hc.2]
            refine Finset.sum_bij (fun j hj ↦ ⟨j - 1, by rw [Finset.mem_Icc] at hj; omega⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun a ha b' hb' h ↦ by
                rw [Finset.mem_Icc] at ha hb'
                have := congrArg Fin.val h; dsimp only at this; omega)
              (fun i _ ↦ ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
                Fin.ext (by dsimp only; omega)⟩)
              (fun j hj ↦ by
                rw [Finset.mem_Icc] at hj
                have heR_j : g.rightEvenMult j = eR j :=
                  TwoModGraph.rightEvenMult_ofCoords _ _ _ _ _ _ _ hj.1 (by omega)
                have heB_j : g.bottomEvenMult j = 0 :=
                  TwoModGraph.bottomEvenMult_ofCoords _ _ _ _ _ _ _ hj.1 (by omega)
                have hoR_j : g.rightOdd j = oR j :=
                  TwoModGraph.rightOdd_ofCoords _ _ _ _ _ _ _ hj.1 (by omega)
                have hoB_j : g.bottomOdd j = false :=
                  TwoModGraph.bottomOdd_ofCoords _ _ _ _ _ _ _ hj.1 (by omega)
                rw [heR_j, heB_j, hoR_j, hoB_j]
                have hsub : j - 1 + 1 = j := by omega
                simp [eR, oR, hj.1, hj.2, hsub])
          have : 1 ≤ 2 * k ^ 2 := by nlinarith
          rw [hsum_eq] at hsz; omega
        refine ⟨⟨g, hg_p, hg_sz⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          TwoModGraph.durfee_ofCoords _ _ _ _ _ _ _,
          TwoModGraph.durfeeOne_ofCoords _ _ _ _ _ _ _, fun h ↦ Bool.noConfusion h⟩, ?_⟩
        funext i
        apply Prod.ext
        · apply Fin.ext
          dsimp only [g]
          rw [TwoModGraph.rightEvenMult_ofCoords _ _ _ _ _ _ _ (by omega) (by omega)]
          have h1 : 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ k - 1 := ⟨by omega, by omega⟩
          simp [eR, h1.1, h1.2]
        · dsimp only [g]
          rw [TwoModGraph.rightOdd_ofCoords _ _ _ _ _ _ _ (by omega) (by omega)]
          have h1 : 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ k - 1 := ⟨by omega, by omega⟩
          simp [oR, h1.1, h1.2]
      · intro g hg
        rw [Finset.mem_filter] at hg
        have hlast := g.1.durfeeOne_implies_last_zero hg.2.2.1
        rw [hg.2.1] at hlast
        have hact : (activeRightLengths g.1).card =
            ∑ i : Fin (k - 1),
              if g.1.rightEvenMult (i.1 + 1) = 0 ∧ g.1.rightOdd (i.1 + 1) = false
              then 0 else 1 := by
          rw [activeRightLengths, hg.2.1, Finset.card_eq_sum_ones, Finset.sum_filter]
          have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
          simp only [hlast.2.1, lt_irrefl, hlast.2.2.2.1, Bool.false_eq_true, or_self,
            ↓reduceIte, zero_add]
          symm
          refine Finset.sum_bij (fun i _ ↦ i.1 + 1)
            (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (fun i₁ _ i₂ _ h ↦ Fin.ext (by omega))
            (fun j hj ↦ ⟨⟨j - 1, by rw [Finset.mem_Icc] at hj; omega⟩, Finset.mem_univ _,
              by rw [Finset.mem_Icc] at hj; dsimp only; omega⟩)
            (fun i _ ↦ by
              by_cases he : g.1.rightEvenMult (i.1 + 1) = 0 <;>
                cases g.1.rightOdd (i.1 + 1) <;> simp [he])
        rw [hact, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        dsimp only
        by_cases h0 : g.1.rightEvenMult (i.1 + 1) = 0 ∧ g.1.rightOdd (i.1 + 1) = false <;>
          simp [h0]
    · simp only [hbn, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero
      intro g hg
      rw [Finset.mem_filter] at hg
      exfalso
      have hsz := g.1.size_add_durfeeOne_eq_coords
      rw [g.2.2, hg.2.1, hg.2.2.1] at hsz
      simp only [↓reduceIte] at hsz
      have : 1 ≤ 2 * k ^ 2 := by nlinarith
      omega


end Papers.arxiv_2507_14734
