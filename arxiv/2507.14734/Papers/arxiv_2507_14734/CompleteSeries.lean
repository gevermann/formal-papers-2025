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

public import Papers.arxiv_2507_14734.CompleteBasis
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generating Series, Parity, and Divisibility for Complete Basis Partitions

Formalizes the repaired formal power series generating functions for complete basis partitions and
their signature-refined counterparts, Theorem 7 (parity equidistribution of signature on complete
basis partitions for $n \ge 2$), Theorem 8 ($b_c(n) = \sum_{\tilde\pi \in D_3(n)} w$),
divisibility by $4$ for $n \ge 5$, and explicit counterexamples to the printed denominators of
Equations (8.2)–(8.3) and the `arXiv:2507.14734v1` $b(n)$ left-hand side of Theorem 8 (which was
corrected to $b_c(n)$ in `arXiv:2507.14734v2`).

## Main declarations

- `Papers.«arxiv-2507.14734».repairedCompleteBasisDurfeeSeries`,
  `Papers.«arxiv-2507.14734».repaired_eq_8_3_fixed_durfee`,
  `Papers.«arxiv-2507.14734».repaired_eq_8_2_fixed_durfee`,
  `Papers.«arxiv-2507.14734».repaired_eq_8_3_coeff`,
  `Papers.«arxiv-2507.14734».repaired_eq_8_2_coeff`: repaired generating series identities.
- `Papers.«arxiv-2507.14734».theorem_7`, `Papers.«arxiv-2507.14734».theorem_7_even`,
  `Papers.«arxiv-2507.14734».theorem_8_repaired`,
  `Papers.«arxiv-2507.14734».remark_8_4_dvd_four`: parity and divisibility theorems.
- `Papers.«arxiv-2507.14734».printedEq82Coeff`, `Papers.«arxiv-2507.14734».printedEq83Coeff`,
  `Papers.«arxiv-2507.14734».erratum_eq_8_2_counterexample`,
  `Papers.«arxiv-2507.14734».erratum_eq_8_3_counterexample`,
  `Papers.«arxiv-2507.14734».erratum_thm_8_counterexample`: verified counterexamples to the
  literal source misprints.

## Source correspondence

Corresponds to Section 8 (`eq:8.2`, `eq:8.3`, `thm:7`, `thm:8`, `eq:8.4`) of K. Alladi,
*Basis partitions and their signature* (`arXiv:2507.14734v2`).

## Formalization notes

1. Printed Equations (8.2) and (8.3) write $(1 - q^k)$ in the denominator instead of the full
   $q$-Pochhammer symbol $(q; q)_k = \prod_{j=1}^k (1 - q^j)$. At $n = 6$, $b_c(6) = 4$ while the
   printed series gives coefficient $2$ (`erratum_eq_8_2_counterexample`,
   `erratum_eq_8_3_counterexample`).
2. Historical `v1` note: `arXiv:2507.14734v1` wrote $b(n)$ instead of $b_c(n)$ on the left-hand
   side of Theorem 8 (`erratum_thm_8_counterexample` records $b(4) = 3 \ne 2 = b_c(4)$); this
   was corrected to $b_c(n)$ in `arXiv:2507.14734v2`, which `theorem_8_repaired` formalizes
   directly.
See `Papers/arxiv-2507.14734/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2507_14734

open Finset
open scoped PowerSeries

/-! ### Repaired Formal Power Series for Complete Basis Partitions -/

private noncomputable def geomSeries (R : Type*) [CommRing R] (j : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if j ∣ n then (1 : R) else 0

private theorem coeff_geomSeries {R : Type*} [CommRing R] (j n : ℕ) :
    (geomSeries R j).coeff n = if j ∣ n then (1 : R) else 0 := by
  simp [geomSeries]

private theorem one_sub_X_pow_mul_geomSeries {R : Type*} [CommRing R] {j : ℕ} (hj : 1 ≤ j) :
    (1 - (PowerSeries.X : R⟦X⟧) ^ j) * geomSeries R j = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', coeff_geomSeries,
    PowerSeries.coeff_one]
  by_cases hjn : j ≤ n
  · have hne : n ≠ 0 := by omega
    simp only [hjn, hne, ↓reduceIte, coeff_geomSeries]
    have hdvd : j ∣ n - j ↔ j ∣ n := by
      constructor
      · rintro ⟨m, hm⟩; exact ⟨m + 1, by rw [Nat.mul_succ]; omega⟩
      · rintro ⟨m, hm⟩
        cases m with
        | zero => omega
        | succ m => exact ⟨m, by rw [Nat.mul_succ] at hm; omega⟩
    by_cases h : j ∣ n
    · simp [h, hdvd.mpr h]
    · simp [h, mt hdvd.mp h]
  · simp only [hjn, ↓reduceIte, sub_zero]
    have hdvd : j ∣ n ↔ n = 0 := by
      constructor
      · rintro ⟨m, hm⟩
        cases m with
        | zero => omega
        | succ m => rw [Nat.mul_succ] at hm; omega
      · rintro rfl; exact dvd_zero j
    by_cases h : n = 0
    · simp [h]
    · simp [h, mt hdvd.mp h]

private theorem coeff_one_add_C_mul_X_pow_mul_geomSeries {R : Type*} [CommRing R]
    {k : ℕ} (hk : 1 ≤ k) (z : R) (s : ℕ) :
    ((1 + PowerSeries.C z * (PowerSeries.X : R⟦X⟧) ^ k) * geomSeries R k).coeff s =
      if k ∣ s then (if s = 0 then 1 else 1 + z) else 0 := by
  rw [add_mul, one_mul, mul_assoc, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    coeff_geomSeries]
  by_cases hs0 : s = 0
  · subst hs0
    have hnot : ¬ k ≤ 0 := by omega
    simp [hnot]
  · by_cases hdvd : k ∣ s
    · have hle : k ≤ s := Nat.le_of_dvd (Nat.pos_of_ne_zero hs0) hdvd
      have hdvd' : k ∣ s - k := by
        obtain ⟨m, hm⟩ := hdvd
        cases m with
        | zero => omega
        | succ m => exact ⟨m, by rw [Nat.mul_succ] at hm; omega⟩
      simp only [hdvd, hle, ↓reduceIte, coeff_geomSeries, hdvd', hs0, mul_one]
    · simp only [hdvd, ↓reduceIte, zero_add]
      split_ifs with hle
      · rw [coeff_geomSeries]
        have hnot : ¬ k ∣ s - k := by
          rintro ⟨m, hm⟩; exact hdvd ⟨m + 1, by rw [Nat.mul_succ]; omega⟩
        simp [hnot]
      · simp

/-- The $k$-th Durfee summand
$(1 + z)^{k-1} X^{(3k^2 - k)/2} (1 + z X^k) \prod_{j=1}^k (1 - X^j)^{-1}$
for signature-weighted complete basis partitions in $R\llbracket X \rrbracket$. -/
noncomputable def repairedCompleteBasisDurfeeSeries (R : Type*) [CommRing R] (k : ℕ) (z : R) :
    R⟦X⟧ :=
  (PowerSeries.C (1 + z)) ^ (k - 1) * PowerSeries.X ^ ((3 * k ^ 2 - k) / 2) *
    (1 + PowerSeries.C z * PowerSeries.X ^ k) * ∏ j ∈ Finset.range k, geomSeries R (j + 1)

private theorem repairedCompleteBasisDurfeeSeries_def (R : Type*) [CommRing R] (k : ℕ) (z : R) :
    repairedCompleteBasisDurfeeSeries R k z =
      (PowerSeries.C (1 + z)) ^ (k - 1) * PowerSeries.X ^ ((3 * k ^ 2 - k) / 2) *
        (1 + PowerSeries.C z * PowerSeries.X ^ k) *
        ∏ j ∈ Finset.range k, geomSeries R (j + 1) := by
  rfl

/-- Multiplying `repairedCompleteBasisDurfeeSeries` by $(X; X)_k$ clears the denominator. -/
theorem qPochhammer_mul_repairedCompleteBasisDurfeeSeries {R : Type*} [CommRing R]
    (k : ℕ) (z : R) :
    QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X k *
      repairedCompleteBasisDurfeeSeries R k z =
      (PowerSeries.C (1 + z)) ^ (k - 1) * PowerSeries.X ^ ((3 * k ^ 2 - k) / 2) *
        (1 + PowerSeries.C z * PowerSeries.X ^ k) := by
  rw [repairedCompleteBasisDurfeeSeries_def, QAnalogue.qPochhammer_self_eq_prod_range]
  have hprod : (∏ j ∈ Finset.range k, (1 - (PowerSeries.X : R⟦X⟧) ^ (j + 1))) *
      (∏ j ∈ Finset.range k, geomSeries R (j + 1)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j _ ↦ one_sub_X_pow_mul_geomSeries (by omega)
  calc (∏ j ∈ Finset.range k, (1 - (PowerSeries.X : R⟦X⟧) ^ (j + 1))) *
        ((PowerSeries.C (1 + z)) ^ (k - 1) * PowerSeries.X ^ ((3 * k ^ 2 - k) / 2) *
          (1 + PowerSeries.C z * PowerSeries.X ^ k) *
          ∏ j ∈ Finset.range k, geomSeries R (j + 1))
      = (PowerSeries.C (1 + z)) ^ (k - 1) * PowerSeries.X ^ ((3 * k ^ 2 - k) / 2) *
          (1 + PowerSeries.C z * PowerSeries.X ^ k) *
          ((∏ j ∈ Finset.range k, (1 - (PowerSeries.X : R⟦X⟧) ^ (j + 1))) *
            ∏ j ∈ Finset.range k, geomSeries R (j + 1)) := by ring
    _ = (PowerSeries.C (1 + z)) ^ (k - 1) * PowerSeries.X ^ ((3 * k ^ 2 - k) / 2) *
          (1 + PowerSeries.C z * PowerSeries.X ^ k) := by rw [hprod, mul_one]

private theorem coeff_prod_geomSeries {R : Type*} [CommRing R] (m r : ℕ) :
    (∏ j ∈ Finset.range m, geomSeries R (j + 1)).coeff r =
      ((Finset.univ.filter fun c : Fin m → Fin (r + 1) ↦
        ∑ i : Fin m, (i.1 + 1) * (c i).1 = r).card : R) := by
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
    simp_rw [ih, coeff_geomSeries]
    have hsplit : ∑ ab ∈ Finset.antidiagonal r,
        ((Finset.univ.filter fun c : Fin m → Fin (ab.1 + 1) ↦
            ∑ i : Fin m, (i.1 + 1) * (c i).1 = ab.1).card : R) *
          (if m + 1 ∣ ab.2 then (1 : R) else 0) =
        (((Finset.antidiagonal r).filter fun ab ↦ m + 1 ∣ ab.2).sum fun ab ↦
          (Finset.univ.filter fun c : Fin m → Fin (ab.1 + 1) ↦
            ∑ i : Fin m, (i.1 + 1) * (c i).1 = ab.1).card : R) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ab _ ↦ ?_
      split_ifs <;> simp
    rw [hsplit, ← Nat.cast_sum]
    congr 1
    let S := Finset.univ.filter fun c : Fin (m + 1) → Fin (r + 1) ↦
      ∑ i : Fin (m + 1), (i.1 + 1) * (c i).1 = r
    let φ : (Fin (m + 1) → Fin (r + 1)) → ℕ × ℕ := fun c ↦
      (∑ i : Fin m, (i.1 + 1) * (c i.castSucc).1, (m + 1) * (c (Fin.last m)).1)
    have hmaps : ∀ c ∈ (↑S : Set (Fin (m + 1) → Fin (r + 1))),
        φ c ∈ (↑((Finset.antidiagonal r).filter fun ab ↦ m + 1 ∣ ab.2) : Set (ℕ × ℕ)) := by
      intro c hc
      rw [Finset.mem_coe, Finset.mem_filter] at hc ⊢
      rw [Finset.mem_antidiagonal]
      refine ⟨?_, ⟨(c (Fin.last m)).1, rfl⟩⟩
      simpa [φ, Fin.sum_univ_castSucc] using hc.2
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    rw [Finset.mem_filter, Finset.mem_antidiagonal] at hab
    symm
    refine Finset.card_bij (fun c hc i ↦ ⟨(c i.castSucc).1, ?_⟩) ?_ ?_ ?_
    · rw [Finset.mem_filter] at hc
      have hsum : ∑ j : Fin m, (j.1 + 1) * (c j.castSucc).1 = ab.1 := congrArg Prod.fst hc.2
      have hterm : (i.1 + 1) * (c i.castSucc).1 ≤ ab.1 := by
        rw [← hsum]
        exact Finset.single_le_sum (f := fun j : Fin m ↦ (j.1 + 1) * (c j.castSucc).1)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have : (c i.castSucc).1 ≤ (i.1 + 1) * (c i.castSucc).1 :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      omega
    · intro c hc
      rw [Finset.mem_filter] at hc ⊢
      exact ⟨Finset.mem_univ _, congrArg Prod.fst hc.2⟩
    · intro c₁ hc₁ c₂ hc₂ heq
      rw [Finset.mem_filter] at hc₁ hc₂
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · have h1 : (m + 1) * (c₁ (Fin.last m)).1 = ab.2 := congrArg Prod.snd hc₁.2
        have h2 : (m + 1) * (c₂ (Fin.last m)).1 = ab.2 := congrArg Prod.snd hc₂.2
        exact Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) (h1.trans h2.symm))
      · have hj := congrFun heq j
        exact Fin.ext (congrArg (Fin.val (n := ab.1 + 1)) hj)
    · intro c hc
      rw [Finset.mem_filter] at hc
      obtain ⟨q, hq⟩ := hab.2
      have hqle : q ≤ r := by nlinarith
      let c' : Fin (m + 1) → Fin (r + 1) :=
        Fin.snoc (fun j : Fin m ↦ ⟨(c j).1, by have := (c j).2; omega⟩) ⟨q, by omega⟩
      refine ⟨c', ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [Fin.sum_univ_castSucc]
          simp only [c', Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
          rw [hc.2, ← hq, hab.1]
        · apply Prod.ext
          · simp only [φ, c', Fin.snoc_castSucc]
            exact hc.2
          · simp only [φ, c', Fin.snoc_last, ← hq]
      · funext j
        apply Fin.ext
        simp [c']

/-- Coefficient of $X^n$ in `repairedCompleteBasisDurfeeSeries R k z` for $k \ge 1$. -/
theorem coeff_repairedCompleteBasisDurfeeSeries {R : Type*} [CommRing R]
    {k : ℕ} (hk : 1 ≤ k) (z : R) (n : ℕ) :
    (repairedCompleteBasisDurfeeSeries R k z).coeff n =
      ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ IsCompleteBasis p ∧ p.durfee = k),
        z ^ partSignature p := by
  rw [sum_completeBasis_z_pow_fixed_durfee, repairedCompleteBasisDurfeeSeries_def]
  let m0 := (3 * k ^ 2 - k) / 2
  have hprod : ∏ j ∈ Finset.range k, geomSeries R (j + 1) =
      (∏ j ∈ Finset.range (k - 1), geomSeries R (j + 1)) * geomSeries R k := by
    have hk' : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk', Finset.prod_range_succ]
    simp [← hk']
  rw [hprod]
  have hrearr : (PowerSeries.C (1 + z)) ^ (k - 1) * PowerSeries.X ^ m0 *
      (1 + PowerSeries.C z * PowerSeries.X ^ k) *
      ((∏ j ∈ Finset.range (k - 1), geomSeries R (j + 1)) * geomSeries R k) =
      PowerSeries.C ((1 + z) ^ (k - 1)) *
        (PowerSeries.X ^ m0 *
          ((∏ j ∈ Finset.range (k - 1), geomSeries R (j + 1)) *
            ((1 + PowerSeries.C z * PowerSeries.X ^ k) * geomSeries R k))) := by
    rw [map_pow]
    ring
  rw [hrearr, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  by_cases hmn : m0 ≤ n
  · simp only [hmn, ↓reduceIte]
    rw [PowerSeries.coeff_mul]
    simp_rw [coeff_prod_geomSeries, coeff_one_add_C_mul_X_pow_mul_geomSeries hk z]
    let r := n - m0
    have hcoeff : (1 + z) ^ (k - 1) *
        ∑ ab ∈ Finset.antidiagonal r,
          ((Finset.univ.filter fun c : Fin (k - 1) → Fin (ab.1 + 1) ↦
              ∑ i : Fin (k - 1), (i.1 + 1) * (c i).1 = ab.1).card : R) *
            (if k ∣ ab.2 then (if ab.2 = 0 then 1 else 1 + z) else 0) =
        ∑ c ∈ Finset.univ.filter (fun c : Fin k → Fin (r + 1) ↦
            ∑ i : Fin k, (i.1 + 1) * (c i).1 = r),
          (1 + z) ^ (if (c ⟨k - 1, by omega⟩).1 = 0 then k - 1 else k) := by
      rw [Finset.mul_sum]
      let T := Finset.univ.filter fun c : Fin k → Fin (r + 1) ↦
        ∑ i : Fin k, (i.1 + 1) * (c i).1 = r
      let φ : (Fin k → Fin (r + 1)) → ℕ × ℕ := fun c ↦
        (∑ i : Fin (k - 1), (i.1 + 1) * (c ⟨i.1, by omega⟩).1,
          k * (c ⟨k - 1, by omega⟩).1)
      have hmaps : ∀ c ∈ T, φ c ∈ Finset.antidiagonal r := by
        intro c hc
        rw [Finset.mem_filter] at hc
        rw [Finset.mem_antidiagonal]
        have hk' : k = (k - 1) + 1 := by omega
        have hsum : ∑ i : Fin k, (i.1 + 1) * (c i).1 =
            (∑ i : Fin (k - 1), (i.1 + 1) * (c ⟨i.1, by omega⟩).1) +
              k * (c ⟨k - 1, by omega⟩).1 := by
          have := Fin.sum_univ_castSucc (n := k - 1)
            (fun i : Fin ((k - 1) + 1) ↦ (i.1 + 1) * (c ⟨i.1, by omega⟩).1)
          have hlast : (k - 1) + 1 = k := by omega
          simpa [Fin.last, hlast] using
            (show ∑ i : Fin k, (i.1 + 1) * (c i).1 =
              ∑ i : Fin ((k - 1) + 1), (i.1 + 1) * (c ⟨i.1, by omega⟩).1 by
                refine Fintype.sum_equiv (finCongr hk') _ _ fun i ↦ by simp).trans this
        dsimp only [φ]
        omega
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun ab hab ↦ ?_
      rw [Finset.mem_antidiagonal] at hab
      by_cases hdvd : k ∣ ab.2
      · simp only [hdvd, ↓reduceIte]
        have hval : ∀ c ∈ T.filter (fun c ↦ φ c = ab),
            (1 + z) ^ (if (c ⟨k - 1, by omega⟩).1 = 0 then k - 1 else k) =
              (1 + z) ^ (k - 1) * (if ab.2 = 0 then 1 else 1 + z) := by
          intro c hc
          rw [Finset.mem_filter] at hc
          have h2 : k * (c ⟨k - 1, by omega⟩).1 = ab.2 := congrArg Prod.snd hc.2
          have h0iff : (c ⟨k - 1, by omega⟩).1 = 0 ↔ ab.2 = 0 := by
            constructor
            · intro h; rw [← h2, h, mul_zero]
            · intro h; rw [h] at h2; exact (Nat.mul_eq_zero.mp h2).resolve_left (by omega)
          by_cases h0 : ab.2 = 0
          · simp [h0, h0iff.mpr h0]
          · simp only [h0, mt h0iff.mp h0, ↓reduceIte]
            have hk' : k = (k - 1) + 1 := by omega
            conv_lhs => rw [hk', pow_succ]
        rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
        have hcard_eq : (T.filter (fun c ↦ φ c = ab)).card =
            (Finset.univ.filter fun c : Fin (k - 1) → Fin (ab.1 + 1) ↦
              ∑ i : Fin (k - 1), (i.1 + 1) * (c i).1 = ab.1).card := by
          refine Finset.card_bij (fun c hc i ↦ ⟨(c ⟨i.1, by omega⟩).1, ?_⟩) ?_ ?_ ?_
          · rw [Finset.mem_filter] at hc
            have h1 : ∑ j : Fin (k - 1), (j.1 + 1) * (c ⟨j.1, by omega⟩).1 = ab.1 :=
              congrArg Prod.fst hc.2
            have hterm : (i.1 + 1) * (c ⟨i.1, by omega⟩).1 ≤ ab.1 := by
              rw [← h1]
              exact Finset.single_le_sum
                (f := fun j : Fin (k - 1) ↦ (j.1 + 1) * (c ⟨j.1, by omega⟩).1)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
            have : (c ⟨i.1, by omega⟩).1 ≤ (i.1 + 1) * (c ⟨i.1, by omega⟩).1 :=
              Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
            omega
          · intro c hc
            rw [Finset.mem_filter] at hc ⊢
            exact ⟨Finset.mem_univ _, congrArg Prod.fst hc.2⟩
          · intro c₁ hc₁ c₂ hc₂ heq
            rw [Finset.mem_filter] at hc₁ hc₂
            funext i
            by_cases hil : i.1 < k - 1
            · have hj := congrFun heq ⟨i.1, hil⟩
              exact Fin.ext (congrArg (Fin.val (n := ab.1 + 1)) hj)
            · have hi : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hi]
              have h1 : k * (c₁ ⟨k - 1, by omega⟩).1 = ab.2 := congrArg Prod.snd hc₁.2
              have h2 : k * (c₂ ⟨k - 1, by omega⟩).1 = ab.2 := congrArg Prod.snd hc₂.2
              exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega) (h1.trans h2.symm))
          · intro c hc
            rw [Finset.mem_filter] at hc
            obtain ⟨q, hq⟩ := hdvd
            have hqle : q ≤ r := by nlinarith
            let c' : Fin k → Fin (r + 1) := fun i ↦
              if h : i.1 < k - 1 then ⟨(c ⟨i.1, h⟩).1, by have := (c ⟨i.1, h⟩).2; omega⟩
              else ⟨q, by omega⟩
            refine ⟨c', ?_, ?_⟩
            · rw [Finset.mem_filter, Finset.mem_filter]
              have hsum1 : ∑ i : Fin (k - 1), (i.1 + 1) * (c' ⟨i.1, by omega⟩).1 = ab.1 := by
                have : ∀ i : Fin (k - 1), (c' ⟨i.1, by omega⟩).1 = (c i).1 := fun i ↦ by
                  simp [c', i.2]
                simp_rw [this]
                exact hc.2
              have hlast : (c' ⟨k - 1, by omega⟩).1 = q := by simp [c']
              refine ⟨⟨Finset.mem_univ _, ?_⟩, Prod.ext hsum1 (by simp [φ, hlast, ← hq])⟩
              have hk' : k = (k - 1) + 1 := by omega
              have hsum : ∑ i : Fin k, (i.1 + 1) * (c' i).1 =
                  (∑ i : Fin (k - 1), (i.1 + 1) * (c' ⟨i.1, by omega⟩).1) +
                    k * (c' ⟨k - 1, by omega⟩).1 := by
                have := Fin.sum_univ_castSucc (n := k - 1)
                  (fun i : Fin ((k - 1) + 1) ↦ (i.1 + 1) * (c' ⟨i.1, by omega⟩).1)
                have hlast' : (k - 1) + 1 = k := by omega
                simpa [Fin.last, hlast'] using
                  (show ∑ i : Fin k, (i.1 + 1) * (c' i).1 =
                    ∑ i : Fin ((k - 1) + 1), (i.1 + 1) * (c' ⟨i.1, by omega⟩).1 by
                      refine Fintype.sum_equiv (finCongr hk') _ _ fun i ↦ by simp).trans this
              rw [hsum, hsum1, hlast, ← hq, hab]
            · funext i; apply Fin.ext; simp [c', i.2]
        rw [hcard_eq]
        ring
      · simp only [hdvd, ↓reduceIte, mul_zero]
        symm
        apply Finset.sum_eq_zero
        intro c hc
        rw [Finset.mem_filter] at hc
        exfalso
        exact hdvd ⟨(c ⟨k - 1, by omega⟩).1, (congrArg Prod.snd hc.2).symm⟩
    rw [hcoeff]
    refine Finset.sum_bij (fun c hc ↦ ?_) ?_ ?_ ?_ ?_
    · let m : ℕ → ℕ := fun l ↦
        if h1 : 1 ≤ l ∧ l < k then (c ⟨l - 1, by omega⟩).1 + 1
        else if l = k then (c ⟨k - 1, by omega⟩).1 else 0
      let α := ofPartMult k m
      let μ := YoungDiagram.ofDurfeeDecomp k α ⊥ (rowLen_zero_ofPartMult_le _ _) (by simp)
      have hcardμ : μ.card = n := by
        rw [Finset.mem_filter] at hc
        rw [card_eq_durfee_sq_add_sum_mult μ, YoungDiagram.durfee_ofDurfeeDecomp]
        have hsum_mult : ∑ l ∈ Finset.Icc 1 k,
            l * (rightColMult μ l + bottomRowMult μ l) =
            (∑ l ∈ Finset.Ico 1 k, l) + ∑ i : Fin k, (i.1 + 1) * (c i).1 := by
          have hR : ∀ l ∈ Finset.Icc 1 k,
              l * (rightColMult μ l + bottomRowMult μ l) =
                (if l < k then l else 0) +
                  if hlk : l ≤ k then l * (c ⟨l - 1, by omega⟩).1 else 0 := by
            intro l hl
            rw [Finset.mem_Icc] at hl
            simp only [hl.2, ↓reduceDIte]
            have h1 : rightColMult μ l = m l := by
              rw [rightColMult_def, YoungDiagram.durfeeRightArm_ofDurfeeDecomp,
                count_rowLens_ofPartMult]
              simp [hl.1, hl.2]
            have h2 : bottomRowMult μ l = 0 := by
              rw [bottomRowMult_def, YoungDiagram.durfeeBottomLeg_ofDurfeeDecomp, bot_rowLens]
              rfl
            rw [h1, h2, add_zero]
            by_cases hlt : l < k
            · simp only [m, hl.1, hlt, and_self, ↓reduceDIte, ↓reduceIte]
              ring
            · have heq : l = k := by omega
              subst l
              simp only [m, lt_irrefl, and_false, ↓reduceDIte, ↓reduceIte, zero_add]
          rw [Finset.sum_congr rfl hR, Finset.sum_add_distrib]
          congr 1
          · rw [← Finset.sum_filter]
            congr 1
            ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]; omega
          · refine Finset.sum_bij (fun l hl ↦ ⟨l - 1, by rw [Finset.mem_Icc] at hl; omega⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun a ha b hb h ↦ by
                rw [Finset.mem_Icc] at ha hb
                have := congrArg Fin.val h; dsimp only at this; omega)
              (fun i _ ↦ ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
                Fin.ext (by dsimp only; omega)⟩)
              (fun l hl ↦ by
                rw [Finset.mem_Icc] at hl
                have hsub : l - 1 + 1 = l := by omega
                simp [hl.2, hsub])
        rw [hsum_mult, sum_Ico_one_eq_tri, hc.2]
        have hpent := durfee_sq_add_tri_eq_pentagonal k
        omega
      exact μ.toPartition hcardμ
    · intro c _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [isPrimaryDistinct_iff_isPrimary_and_mem_rightArm]
        refine ⟨?_, fun j hj ↦ ?_⟩
        · rw [isPrimary_iff, YoungDiagram.ofPartition_toPartition,
            YoungDiagram.durfeeBottomLeg_ofDurfeeDecomp]
        · rw [Nat.Partition.durfee_def, YoungDiagram.ofPartition_toPartition,
            YoungDiagram.durfee_ofDurfeeDecomp, Finset.mem_Ico] at hj
          rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.durfeeRightArm_ofDurfeeDecomp]
          apply List.count_pos_iff.mp
          rw [count_rowLens_ofPartMult]
          simp [hj.1, hj.2, le_of_lt hj.2]
      · rw [Nat.Partition.durfee_def, YoungDiagram.ofPartition_toPartition,
          YoungDiagram.durfee_ofDurfeeDecomp]
    · intro c₁ _ c₂ _ heq
      have hdiag := congrArg YoungDiagram.ofPartition heq
      simp only [YoungDiagram.ofPartition_toPartition] at hdiag
      have hα := congrArg YoungDiagram.durfeeRightArm hdiag
      simp only [YoungDiagram.durfeeRightArm_ofDurfeeDecomp] at hα
      funext i
      have hcnt := congrArg (fun d : YoungDiagram ↦ d.rowLens.count (i.1 + 1)) hα
      simp only [count_rowLens_ofPartMult] at hcnt
      have h1 : 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ k := ⟨by omega, by omega⟩
      simp only [h1.1, h1.2, and_self, ↓reduceIte] at hcnt
      by_cases hlt : i.1 + 1 < k
      · simp only [hlt, and_self, ↓reduceDIte] at hcnt
        have hsub : (⟨i.1 + 1 - 1, by omega⟩ : Fin k) = i := Fin.ext (by dsimp only; omega)
        rw [hsub] at hcnt
        exact Fin.ext (by omega)
      · have hi : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have heqk : i.1 + 1 = k := by omega
        simp only [heqk, lt_irrefl, and_false, ↓reduceDIte, ↓reduceIte] at hcnt
        rw [hi]
        exact Fin.ext hcnt
    · intro p hp
      rw [Finset.mem_filter] at hp
      let μ := YoungDiagram.ofPartition p
      have hprim : IsPrimary p := ((isPrimaryDistinct_iff p).mp hp.2.1).1
      have hbot : μ.durfeeBottomLeg = ⊥ := (isPrimary_iff p).mp hprim
      have hμd : μ.durfee = k := by rw [Nat.Partition.durfee_ofPartition, hp.2.2]
      have hsum_eq : ∑ l ∈ Finset.Icc 1 k, l * rightColMult μ l = n - k ^ 2 := by
        have h1 := card_eq_durfee_sq_add_sum_mult μ
        rw [YoungDiagram.card_ofPartition, hμd] at h1
        have hB : ∀ l ∈ Finset.Icc 1 k, l * (rightColMult μ l + bottomRowMult μ l) =
            l * rightColMult μ l := fun l _ ↦ by
          have hb0 : bottomRowMult μ l = 0 := by rw [bottomRowMult_def, hbot, bot_rowLens]; rfl
          rw [hb0, add_zero]
        rw [Finset.sum_congr rfl hB] at h1
        omega
      let f : Fin k → ℕ := fun i ↦
        if i.1 + 1 < k then rightColMult μ (i.1 + 1) - 1 else rightColMult μ k
      have hf_sum : ∑ i : Fin k, (i.1 + 1) * f i = r := by
        have h1 : ∑ l ∈ Finset.Icc 1 k, l * rightColMult μ l =
            (∑ l ∈ Finset.Ico 1 k, l) + ∑ i : Fin k, (i.1 + 1) * f i := by
          have h2 : ∀ l ∈ Finset.Icc 1 k, l * rightColMult μ l =
              (if l < k then l else 0) +
                if hlk : l ≤ k then l * f ⟨l - 1, by omega⟩ else 0 := by
            intro l hl
            rw [Finset.mem_Icc] at hl
            simp only [hl.2, ↓reduceDIte]
            by_cases hlt : l < k
            · have hpos : 0 < rightColMult μ l := by
                rw [rightColMult_def]
                exact List.count_pos_iff.mpr
                  (mem_rightArm_of_isPrimaryDistinct hp.2.1 hl.1 (by omega))
              have hsub : l - 1 + 1 = l := by omega
              simp only [hlt, ↓reduceIte, f, hsub]
              have hmul : rightColMult μ l = (rightColMult μ l - 1) + 1 := by omega
              conv_lhs => rw [hmul]
              ring
            · have hlk : l = k := by omega
              subst l
              have hsub : k - 1 + 1 = k := by omega
              dsimp only [f]
              simp only [lt_irrefl, ↓reduceIte, zero_add, hsub]
          rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib]
          congr 1
          · rw [← Finset.sum_filter]
            congr 1
            ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]; omega
          · refine Finset.sum_bij (fun l hl ↦ ⟨l - 1, by rw [Finset.mem_Icc] at hl; omega⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun a ha b hb h ↦ by
                rw [Finset.mem_Icc] at ha hb
                have := congrArg Fin.val h; dsimp only at this; omega)
              (fun i _ ↦ ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
                Fin.ext (by dsimp only; omega)⟩)
              (fun l hl ↦ by
                rw [Finset.mem_Icc] at hl
                have hsub : l - 1 + 1 = l := by omega
                simp [hl.2, hsub])
        rw [h1, sum_Ico_one_eq_tri] at hsum_eq
        have hpent := durfee_sq_add_tri_eq_pentagonal k
        have hsq : k ^ 2 ≤ n := hp.2.2 ▸ Nat.Partition.durfee_sq_le p
        omega
      let c : Fin k → Fin (r + 1) := fun i ↦
        ⟨f i, by
          have hterm : (i.1 + 1) * f i ≤ r := by
            rw [← hf_sum]
            exact Finset.single_le_sum (f := fun j : Fin k ↦ (j.1 + 1) * f j)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          have : f i ≤ (i.1 + 1) * f i := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
          omega⟩
      refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_sum⟩, ?_⟩
      have hμ_eq : YoungDiagram.ofDurfeeDecomp k
          (ofPartMult k fun l ↦
            if h1 : 1 ≤ l ∧ l < k then (c ⟨l - 1, by omega⟩).1 + 1
            else if l = k then (c ⟨k - 1, by omega⟩).1 else 0)
          ⊥ (rowLen_zero_ofPartMult_le _ _) (by simp) = μ := by
        have hα : ofPartMult k (fun l ↦
            if h1 : 1 ≤ l ∧ l < k then (c ⟨l - 1, by omega⟩).1 + 1
            else if l = k then (c ⟨k - 1, by omega⟩).1 else 0) = μ.durfeeRightArm := by
          conv_rhs =>
            rw [← ofPartMult_count_eq_self (α := μ.durfeeRightArm) (d := k)
              (by rw [← hμd]; exact μ.durfeeRightArm_rowLen_zero_le)]
          have hrl : ∀ l, (ofPartMult k (fun l ↦
              if h1 : 1 ≤ l ∧ l < k then (c ⟨l - 1, by omega⟩).1 + 1
              else if l = k then (c ⟨k - 1, by omega⟩).1 else 0)).rowLens.count l =
              (ofPartMult k (fun l ↦ μ.durfeeRightArm.rowLens.count l)).rowLens.count l := by
            intro l
            rw [count_rowLens_ofPartMult, count_rowLens_ofPartMult]
            by_cases hl : 1 ≤ l ∧ l ≤ k
            · simp only [hl.1, hl.2, and_self, ↓reduceIte]
              by_cases hlt : l < k
              · have hpos : 0 < rightColMult μ l := by
                  rw [rightColMult_def]
                  exact List.count_pos_iff.mpr
                    (mem_rightArm_of_isPrimaryDistinct hp.2.1 hl.1 (by omega))
                have hsub : l - 1 + 1 = l := by omega
                simp only [hlt, and_self, ↓reduceDIte, c, f, hsub, ↓reduceIte,
                  rightColMult_def] at hpos ⊢
                omega
              · have heqk : l = k := by omega
                subst l
                have hksub : k - 1 + 1 = k := by omega
                dsimp only [c, f]
                simp only [hksub, lt_irrefl, and_false, ↓reduceDIte, ↓reduceIte, rightColMult_def]
            · simp [hl]
          have hperm : (ofPartMult k (fun l ↦
              if h1 : 1 ≤ l ∧ l < k then (c ⟨l - 1, by omega⟩).1 + 1
              else if l = k then (c ⟨k - 1, by omega⟩).1 else 0)).rowLens =
              (ofPartMult k (fun l ↦ μ.durfeeRightArm.rowLens.count l)).rowLens :=
            (List.perm_iff_count.mpr hrl).eq_of_pairwise
              (fun a _ b _ hab hba ↦ le_antisymm hba hab)
              (List.sortedGE_iff_pairwise.mp (YoungDiagram.rowLens_sorted _))
              (List.sortedGE_iff_pairwise.mp (YoungDiagram.rowLens_sorted _))
          calc _ = YoungDiagram.ofRowLens _ (YoungDiagram.rowLens_sorted _) :=
                YoungDiagram.ofRowLens_to_rowLens_eq_self.symm
            _ = YoungDiagram.ofRowLens _ (YoungDiagram.rowLens_sorted _) := by simp [hperm]
            _ = _ := YoungDiagram.ofRowLens_to_rowLens_eq_self
        calc YoungDiagram.ofDurfeeDecomp k _ ⊥ _ _
            = YoungDiagram.ofDurfeeDecomp μ.durfee μ.durfeeRightArm μ.durfeeBottomLeg
                μ.durfeeRightArm_rowLen_zero_le μ.durfeeBottomLeg_rowLen_zero_le := by
              simp [hα, hbot, hμd]
          _ = μ := YoungDiagram.ofDurfeeDecomp_durfee μ
      apply YoungDiagram.ofPartition_injective
      rw [YoungDiagram.ofPartition_toPartition]
      exact hμ_eq
    · intro c _
      dsimp only
      rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.durfeeRightArm_ofDurfeeDecomp]
      have hiff : k ∈ (ofPartMult k fun l ↦
          if h1 : 1 ≤ l ∧ l < k then (c ⟨l - 1, by omega⟩).1 + 1
          else if l = k then (c ⟨k - 1, by omega⟩).1 else 0).rowLens ↔
          (c ⟨k - 1, by omega⟩).1 ≠ 0 := by
        rw [← List.count_pos_iff, count_rowLens_ofPartMult]
        simp only [hk, le_refl, and_self, ↓reduceIte, lt_irrefl, and_false, ↓reduceDIte]
        omega
      by_cases h0 : (c ⟨k - 1, by omega⟩).1 = 0
      · have hnot : ¬ k ∈ (ofPartMult k fun l ↦
            if h1 : 1 ≤ l ∧ l < k then (c ⟨l - 1, by omega⟩).1 + 1
            else if l = k then (c ⟨k - 1, by omega⟩).1 else 0).rowLens :=
          fun h ↦ hiff.mp h h0
        simp only [hnot, ↓reduceIte]
        simp only [h0, ↓reduceIte]
      · have hmem : k ∈ (ofPartMult k fun l ↦
            if h1 : 1 ≤ l ∧ l < k then (c ⟨l - 1, by omega⟩).1 + 1
            else if l = k then (c ⟨k - 1, by omega⟩).1 else 0).rowLens :=
          hiff.mpr h0
        simp only [hmem, ↓reduceIte]
        simp only [h0, ↓reduceIte]
  · simp only [hmn, ↓reduceIte, mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.mem_filter] at hp
    exfalso
    have hge := card_ge_pentagonal_of_isPrimaryDistinct hp.2.1
    rw [hp.2.2] at hge
    omega

/-- Signature-refined complete-basis generating function for fixed Durfee size $k \ge 1$:
multiplying by $(X; X)_k$ yields $(1 + z)^{k-1} X^{(3k^2 - k)/2} (1 + z X^k)$. -/
theorem repaired_eq_8_3_fixed_durfee {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) (z : R) :
    QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X k *
      PowerSeries.mk (fun n ↦
        ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ IsCompleteBasis p ∧ p.durfee = k),
          z ^ partSignature p) =
      (PowerSeries.C (1 + z)) ^ (k - 1) * PowerSeries.X ^ ((3 * k ^ 2 - k) / 2) *
        (1 + PowerSeries.C z * PowerSeries.X ^ k) := by
  have heq : PowerSeries.mk (fun n ↦
      ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ IsCompleteBasis p ∧ p.durfee = k),
        z ^ partSignature p) = repairedCompleteBasisDurfeeSeries R k z := by
    ext n
    simp [coeff_repairedCompleteBasisDurfeeSeries hk z n]
  rw [heq]
  exact qPochhammer_mul_repairedCompleteBasisDurfeeSeries k z

/-- Complete-basis generating function for fixed Durfee size $k \ge 1$ ($z = 1$ specialization):
multiplying by $(X; X)_k$ yields $2^{k-1} X^{(3k^2 - k)/2} (1 + X^k)$. -/
theorem repaired_eq_8_2_fixed_durfee {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X k *
      PowerSeries.mk (fun n ↦
        ((Finset.univ.filter fun p : Nat.Partition n ↦
            IsCompleteBasis p ∧ p.durfee = k).card : R)) =
      (PowerSeries.C (2 : R)) ^ (k - 1) * PowerSeries.X ^ ((3 * k ^ 2 - k) / 2) *
        (1 + PowerSeries.X ^ k) := by
  have h := repaired_eq_8_3_fixed_durfee (R := R) hk (1 : R)
  have h1 : (1 + (1 : R)) = 2 := by ring
  simpa [h1] using h

/-- Coefficientwise form of the signature-refined complete-basis generating series, summing over
all Durfee square sizes $1 \le k \le n$ (plus $1$ at $n = 0$). -/
theorem repaired_eq_8_3_coeff {R : Type*} [CommRing R] (n : ℕ) (z : R) :
    ∑ j ∈ Finset.range (n + 1), (completeBasisSigCount n j : R) * z ^ j =
      (if n = 0 then 1 else 0) +
        ∑ k ∈ Finset.Icc 1 n, (repairedCompleteBasisDurfeeSeries R k z).coeff n := by
  have hLHS : ∑ j ∈ Finset.range (n + 1), (completeBasisSigCount n j : R) * z ^ j =
      ∑ q ∈ Finset.univ.filter (fun q : Nat.Partition n ↦ IsCompleteBasis q),
        z ^ partSignature q := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := partSignature)
      (t := Finset.range (n + 1))
      (fun q _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (partSignature_le_card q)))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [completeBasisSigCount_def, Finset.filter_filter]
    have hconst : ∑ q ∈ Finset.univ.filter (fun q : Nat.Partition n ↦
        IsCompleteBasis q ∧ partSignature q = j), z ^ partSignature q =
        ∑ _q ∈ Finset.univ.filter (fun q : Nat.Partition n ↦
          IsCompleteBasis q ∧ partSignature q = j), z ^ j :=
      Finset.sum_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2.2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hLHS]
  by_cases hn : n = 0
  · subst hn
    have h0 : Finset.univ.filter (fun q : Nat.Partition 0 ↦ IsCompleteBasis q) =
        {Nat.Partition.indiscrete 0} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      have hq : q = Nat.Partition.indiscrete 0 := Subsingleton.elim q _
      refine ⟨fun _ ↦ hq, fun _ ↦ ?_⟩
      rw [isCompleteBasis_iff, isBasisDiagram_iff_basisChar, basisChar_iff]
      have hμ : YoungDiagram.ofPartition q = ⊥ := by
        have hsq := Nat.Partition.durfee_sq_le q
        have hd0 : (YoungDiagram.ofPartition q).durfee = 0 := by
          rw [Nat.Partition.durfee_ofPartition]; nlinarith
        exact YoungDiagram.durfee_eq_zero_iff.mp hd0
      simp [hμ, durfeeRightArm_bot, durfeeBottomLeg_bot, bot_rowLens]
    have hsig : partSignature (Nat.Partition.indiscrete 0) = 0 :=
      Nat.eq_zero_of_le_zero (partSignature_le_card _)
    rw [h0, Finset.sum_singleton, hsig, pow_zero]
    simp
  · simp only [hn, ↓reduceIte, zero_add]
    have hmaps : ∀ q ∈ Finset.univ.filter (fun q : Nat.Partition n ↦ IsCompleteBasis q),
        q.durfee ∈ Finset.Icc 1 n := by
      intro q _
      rw [Finset.mem_Icc]
      have hne0 : q.durfee ≠ 0 := by
        intro hd0
        have hbot : YoungDiagram.ofPartition q = ⊥ :=
          YoungDiagram.durfee_eq_zero_iff.mp (by rw [Nat.Partition.durfee_ofPartition, hd0])
        have hc := YoungDiagram.card_ofPartition q
        rw [hbot] at hc
        exact hn hc.symm
      have h1 : q.durfee ≤ q.durfee ^ 2 := by nlinarith
      have h2 : q.durfee ^ 2 ≤ n := Nat.Partition.durfee_sq_le q
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [Finset.filter_filter, coeff_repairedCompleteBasisDurfeeSeries hk.1 z n]

/-- Coefficientwise form of the unrefined complete-basis generating series ($z = 1$). -/
theorem repaired_eq_8_2_coeff (n : ℕ) :
    (completeBasisCount n : ℤ) =
      (if n = 0 then 1 else 0) +
        ∑ k ∈ Finset.Icc 1 n, (repairedCompleteBasisDurfeeSeries ℤ k 1).coeff n := by
  have h := repaired_eq_8_3_coeff (R := ℤ) n 1
  have hLHS : ∑ j ∈ Finset.range (n + 1), (completeBasisSigCount n j : ℤ) * 1 ^ j =
      (completeBasisCount n : ℤ) := by
    simp only [one_pow, mul_one]
    norm_cast
    rw [completeBasisCount_def]
    have hmaps : ∀ q ∈ (↑(Finset.univ.filter fun q : Nat.Partition n ↦ IsCompleteBasis q) :
        Set (Nat.Partition n)),
        partSignature q ∈ (↑(Finset.range (n + 1)) : Set ℕ) := fun q _ ↦
      Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (partSignature_le_card q)))
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [completeBasisSigCount_def, Finset.filter_filter]
  rwa [hLHS] at h

/-! ### Parity Equidistribution and Divisibility Theorems -/

/-- For every integer $n \ge 2$, the number of complete basis partitions of $n$ with even
signature equals the number of complete basis partitions of $n$ with odd signature. -/
theorem theorem_7 {n : ℕ} (hn : 2 ≤ n) :
    (Finset.univ.filter fun p : Nat.Partition n ↦
        IsCompleteBasis p ∧ Even (partSignature p)).card =
      (Finset.univ.filter fun p : Nat.Partition n ↦
        IsCompleteBasis p ∧ Odd (partSignature p)).card := by
  have hpoly := completeBasis_sig_poly (R := ℤ) n (-1)
  have hRHS : (∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ IsDiffAtLeast 3 p),
      if 1 ∈ p.parts then ((1 : ℤ) + (-1)) ^ (p.parts.card - 1)
      else ((1 : ℤ) + (-1)) ^ p.parts.card) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    have hcard_ne0 : p.parts.card ≠ 0 := by
      intro h0
      have hp0 : p.parts = 0 := Multiset.card_eq_zero.mp h0
      have hsum := p.parts_sum
      rw [hp0] at hsum
      simp at hsum
      omega
    by_cases hcard1 : p.parts.card = 1
    · obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hcard1
      have han : a = n := by
        have hsum := p.parts_sum
        rw [ha] at hsum
        simpa using hsum
      have h1not : 1 ∉ p.parts := by
        rw [ha, han, Multiset.mem_singleton]
        omega
      simp [h1not, hcard1]
    · have hge2 : 2 ≤ p.parts.card := by omega
      have h1 : p.parts.card - 1 ≠ 0 := by omega
      split_ifs <;> simp [h1, hcard_ne0]
  rw [hRHS] at hpoly
  have hLHS : ∑ j ∈ Finset.range (n + 1), (completeBasisSigCount n j : ℤ) * (-1) ^ j =
      ∑ q ∈ Finset.univ.filter (fun q : Nat.Partition n ↦ IsCompleteBasis q),
        (-1 : ℤ) ^ partSignature q := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := partSignature)
      (t := Finset.range (n + 1))
      (fun q _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (partSignature_le_card q)))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [completeBasisSigCount_def, Finset.filter_filter]
    have hconst : ∑ q ∈ Finset.univ.filter (fun q : Nat.Partition n ↦
        IsCompleteBasis q ∧ partSignature q = j), (-1 : ℤ) ^ partSignature q =
        ∑ _q ∈ Finset.univ.filter (fun q : Nat.Partition n ↦
          IsCompleteBasis q ∧ partSignature q = j), (-1 : ℤ) ^ j :=
      Finset.sum_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2.2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hLHS] at hpoly
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := Finset.univ.filter fun q : Nat.Partition n ↦ IsCompleteBasis q)
    (p := fun q : Nat.Partition n ↦ Even (partSignature q))
    (f := fun q ↦ (-1 : ℤ) ^ partSignature q)
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit
  have heven : ∑ q ∈ Finset.univ.filter (fun q : Nat.Partition n ↦
      IsCompleteBasis q ∧ Even (partSignature q)), (-1 : ℤ) ^ partSignature q =
      ((Finset.univ.filter fun q : Nat.Partition n ↦
        IsCompleteBasis q ∧ Even (partSignature q)).card : ℤ) := by
    have h1 : ∀ q ∈ Finset.univ.filter (fun q : Nat.Partition n ↦
        IsCompleteBasis q ∧ Even (partSignature q)), (-1 : ℤ) ^ partSignature q = 1 :=
      fun q hq ↦ Even.neg_one_pow (Finset.mem_filter.mp hq).2.2
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hodd : ∑ q ∈ Finset.univ.filter (fun q : Nat.Partition n ↦
      IsCompleteBasis q ∧ ¬ Even (partSignature q)), (-1 : ℤ) ^ partSignature q =
      -((Finset.univ.filter fun q : Nat.Partition n ↦
        IsCompleteBasis q ∧ Odd (partSignature q)).card : ℤ) := by
    have hset : Finset.univ.filter (fun q : Nat.Partition n ↦
        IsCompleteBasis q ∧ ¬ Even (partSignature q)) =
        Finset.univ.filter (fun q : Nat.Partition n ↦
          IsCompleteBasis q ∧ Odd (partSignature q)) := by
      ext q; simp [Nat.not_even_iff_odd]
    rw [hset]
    have h1 : ∀ q ∈ Finset.univ.filter (fun q : Nat.Partition n ↦
        IsCompleteBasis q ∧ Odd (partSignature q)), (-1 : ℤ) ^ partSignature q = -1 :=
      fun q hq ↦ Odd.neg_one_pow (Finset.mem_filter.mp hq).2.2
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [heven, hodd] at hsplit
  have heqZ : ((Finset.univ.filter fun p : Nat.Partition n ↦
      IsCompleteBasis p ∧ Even (partSignature p)).card : ℤ) =
      ((Finset.univ.filter fun p : Nat.Partition n ↦
        IsCompleteBasis p ∧ Odd (partSignature p)).card : ℤ) := by linarith
  exact_mod_cast heqZ

/-- The number $b_c(n)$ of complete basis partitions of $n$ is even for every $n \ge 2$. -/
theorem theorem_7_even {n : ℕ} (hn : 2 ≤ n) : Even (completeBasisCount n) := by
  rw [completeBasisCount_def]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun p : Nat.Partition n ↦ IsCompleteBasis p)
    (p := fun p : Nat.Partition n ↦ Even (partSignature p))
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit
  have hset : Finset.univ.filter (fun p : Nat.Partition n ↦
      IsCompleteBasis p ∧ ¬ Even (partSignature p)) =
      Finset.univ.filter (fun p : Nat.Partition n ↦
        IsCompleteBasis p ∧ Odd (partSignature p)) := by
    ext q; simp [Nat.not_even_iff_odd]
  rw [hset, ← theorem_7 hn] at hsplit
  exact ⟨(Finset.univ.filter fun p : Nat.Partition n ↦
    IsCompleteBasis p ∧ Even (partSignature p)).card, hsplit.symm⟩

/-- The number $b_c(n)$ of complete basis partitions of $n$ equals the weighted sum
$\sum_{\tilde\pi \in D_3(n)} w(\tilde\pi)$ for every $n \in \mathbb{N}$. -/
theorem theorem_8_repaired (n : ℕ) :
    completeBasisCount n =
      ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ IsDiffAtLeast 3 p), d3Weight p := by
  have hpoly := completeBasis_sig_poly (R := ℕ) n 1
  simp only [Nat.cast_id] at hpoly
  have hLHS : ∑ j ∈ Finset.range (n + 1), completeBasisSigCount n j * 1 ^ j =
      completeBasisCount n := by
    simp_rw [one_pow, mul_one, completeBasisSigCount_def]
    rw [completeBasisCount_def]
    have hmaps : ∀ q ∈ (↑(Finset.univ.filter fun q : Nat.Partition n ↦ IsCompleteBasis q) :
        Set (Nat.Partition n)),
        partSignature q ∈ (↑(Finset.range (n + 1)) : Set ℕ) := fun q _ ↦
      Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (partSignature_le_card q)))
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.filter_filter]
  rw [hLHS] at hpoly
  rw [hpoly]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [d3Weight_def]

private def twoPartOne {n : ℕ} (hn : 5 ≤ n) : Nat.Partition n where
  parts := ([n - 1, 1] : List ℕ)
  parts_pos {x} hx := by
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega
  parts_sum := by
    simp
    omega

/-- Divisibility by $4$: $4 \mid b_c(n)$ for every integer $n \ge 5$. -/
theorem remark_8_4_dvd_four {n : ℕ} (hn : 5 ≤ n) : 4 ∣ completeBasisCount n := by
  rw [theorem_8_repaired n]
  let S := Finset.univ.filter (fun p : Nat.Partition n ↦ IsDiffAtLeast 3 p)
  let p₁ := Nat.Partition.indiscrete n
  let p₂ := twoPartOne hn
  have hp₁_parts : p₁.parts = {n} := Nat.Partition.indiscrete_parts (by omega)
  have hp₁_mem : p₁ ∈ S := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [isDiffAtLeast_iff]
    intro i hi
    have hlen : (YoungDiagram.ofPartition p₁).rowLens.length = 1 := by
      rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.length_sort, hp₁_parts]
      simp
    omega
  have hp₂_RL : (YoungDiagram.ofPartition p₂).rowLens = [n - 1, 1] := by
    rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts]
    have hsorted : ([n - 1, 1] : List ℕ).SortedGE := by
      rw [List.sortedGE_iff_pairwise]; simp; omega
    have hperm : (p₂.parts.sort (· ≥ ·)).Perm [n - 1, 1] :=
      Multiset.coe_eq_coe.mp (Multiset.sort_eq p₂.parts (· ≥ ·))
    exact hperm.eq_of_pairwise (fun a _ b _ hab hba ↦ le_antisymm hba hab)
      (Multiset.pairwise_sort _ _) (List.sortedGE_iff_pairwise.mp hsorted)
  have hp₂_mem : p₂ ∈ S := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [isDiffAtLeast_iff]
    intro i hi
    have hi0 : i = 0 := by rw [hp₂_RL] at hi; simp at hi; omega
    subst hi0
    have hg0 : (YoungDiagram.ofPartition p₂).rowLens[0] = n - 1 := by simp [hp₂_RL]
    have hg1 : (YoungDiagram.ofPartition p₂).rowLens[1] = 1 := by simp [hp₂_RL]
    simp only [Nat.zero_add]
    omega
  have hne : p₁ ≠ p₂ := by
    intro h
    have hc := congrArg (fun p : Nat.Partition n ↦ p.parts.card) h
    simp [hp₁_parts, p₂, twoPartOne] at hc
  have hw₁ : d3Weight p₁ = 2 := by
    rw [d3Weight_def, hp₁_parts]
    have h1not : (1 : ℕ) ∉ ({n} : Multiset ℕ) := by simp; omega
    simp [h1not]
  have hw₂ : d3Weight p₂ = 2 := by
    rw [d3Weight_def]
    have h1in : (1 : ℕ) ∈ p₂.parts := by simp [p₂, twoPartOne]
    have hcard : p₂.parts.card = 2 := by simp [p₂, twoPartOne]
    simp [h1in, hcard]
  have hpair_sub : ({p₁, p₂} : Finset (Nat.Partition n)) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  rw [← Finset.sum_sdiff hpair_sub]
  have hpair_sum : ∑ p ∈ ({p₁, p₂} : Finset (Nat.Partition n)), d3Weight p = 4 := by
    rw [Finset.sum_pair hne, hw₁, hw₂]
  rw [hpair_sum]
  refine dvd_add (Finset.dvd_sum fun p hp ↦ ?_) (by decide : 4 ∣ 4)
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hp
  have hne1 : p ≠ p₁ := fun h ↦ hp.2 (Or.inl h)
  have hne2 : p ≠ p₂ := fun h ↦ hp.2 (Or.inr h)
  have hcard_ne0 : p.parts.card ≠ 0 := by
    intro h0
    have hp0 : p.parts = 0 := Multiset.card_eq_zero.mp h0
    have hsum := p.parts_sum
    rw [hp0] at hsum; simp at hsum; omega
  have hcard_ne1 : p.parts.card ≠ 1 := by
    intro h1
    obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp h1
    have han : a = n := by
      have hsum := p.parts_sum; rw [ha] at hsum; simpa using hsum
    apply hne1
    ext1
    rw [ha, han, hp₁_parts]
  rw [d3Weight_def]
  by_cases hcard2 : p.parts.card = 2
  · have h1not : 1 ∉ p.parts := by
      intro h1in
      obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem h1in
      have htcard : t.card = 1 := by
        have := congrArg Multiset.card ht
        simp only [Multiset.card_cons, hcard2] at this
        omega
      obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp htcard
      have han : a = n - 1 := by
        have hsum := p.parts_sum; rw [ht, ha] at hsum; simp at hsum; omega
      apply hne2
      ext1
      rw [ht, ha, han]
      change (1 ::ₘ {n - 1} : Multiset ℕ) = (n - 1) ::ₘ {1}
      exact Multiset.cons_swap 1 (n - 1) 0
    simp only [h1not, ↓reduceIte, hcard2]
    decide
  · have hge3 : 3 ≤ p.parts.card := by omega
    split_ifs
    · have : 2 ≤ p.parts.card - 1 := by omega
      exact (show (4 : ℕ) = 2 ^ 2 by rfl) ▸ Nat.pow_dvd_pow 2 this
    · have : 2 ≤ p.parts.card := by omega
      exact (show (4 : ℕ) = 2 ^ 2 by rfl) ▸ Nat.pow_dvd_pow 2 this

/-! ### Counterexamples to Source Misprints -/

/-- Exact $q^n$ coefficient of the literal printed series
$1 + \sum_{k \ge 1} 2^{k-1} q^{(3k^2 - k)/2} (1 + q^k)/(1 - q^k)$. -/
def printedEq82Coeff (n : ℕ) : ℕ :=
  (if n = 0 then 1 else 0) +
    ∑ k ∈ Finset.Icc 1 n,
      if n = (3 * k ^ 2 - k) / 2 then 2 ^ (k - 1)
      else if (3 * k ^ 2 - k) / 2 < n ∧ k ∣ (n - (3 * k ^ 2 - k) / 2) then 2 ^ k
      else 0

theorem printedEq82Coeff_def (n : ℕ) :
    printedEq82Coeff n =
      (if n = 0 then 1 else 0) +
        ∑ k ∈ Finset.Icc 1 n,
          if n = (3 * k ^ 2 - k) / 2 then 2 ^ (k - 1)
          else if (3 * k ^ 2 - k) / 2 < n ∧ k ∣ (n - (3 * k ^ 2 - k) / 2) then 2 ^ k
          else 0 := by
  rfl

/-- Exact $q^n$ coefficient polynomial in $z$ of the literal printed series
$1 + \sum_{k \ge 1} (1 + z)^{k-1} q^{(3k^2 - k)/2} (1 + z q^k)/(1 - q^k)$. -/
def printedEq83Coeff {R : Type*} [CommRing R] (n : ℕ) (z : R) : R :=
  (if n = 0 then 1 else 0) +
    ∑ k ∈ Finset.Icc 1 n,
      if n = (3 * k ^ 2 - k) / 2 then (1 + z) ^ (k - 1)
      else if (3 * k ^ 2 - k) / 2 < n ∧ k ∣ (n - (3 * k ^ 2 - k) / 2) then (1 + z) ^ k
      else 0

theorem printedEq83Coeff_def {R : Type*} [CommRing R] (n : ℕ) (z : R) :
    printedEq83Coeff n z =
      (if n = 0 then 1 else 0) +
        ∑ k ∈ Finset.Icc 1 n,
          if n = (3 * k ^ 2 - k) / 2 then (1 + z) ^ (k - 1)
          else if (3 * k ^ 2 - k) / 2 < n ∧ k ∣ (n - (3 * k ^ 2 - k) / 2) then (1 + z) ^ k
          else 0 := by
  rfl

private theorem d3_six_sum_eq_four :
    (∑ p ∈ Finset.univ.filter (fun p : Nat.Partition 6 ↦ IsDiffAtLeast 3 p), d3Weight p) = 4 := by
  let p₁ : Nat.Partition 6 := Nat.Partition.indiscrete 6
  let p₂ : Nat.Partition 6 := twoPartOne (by omega : 5 ≤ 6)
  have hp₁_parts : p₁.parts = {6} := Nat.Partition.indiscrete_parts (by omega)
  have hp₂_RL : (YoungDiagram.ofPartition p₂).rowLens = [5, 1] := by
    rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts]
    have hsorted : ([5, 1] : List ℕ).SortedGE := by
      rw [List.sortedGE_iff_pairwise]; simp
    have hperm : (p₂.parts.sort (· ≥ ·)).Perm [5, 1] :=
      Multiset.coe_eq_coe.mp (Multiset.sort_eq p₂.parts (· ≥ ·))
    exact hperm.eq_of_pairwise (fun a _ b _ hab hba ↦ le_antisymm hba hab)
      (Multiset.pairwise_sort _ _) (List.sortedGE_iff_pairwise.mp hsorted)
  have hset : Finset.univ.filter (fun p : Nat.Partition 6 ↦ IsDiffAtLeast 3 p) = {p₁, p₂} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hd3
      have hlen_eq : (YoungDiagram.ofPartition p).rowLens.length = p.parts.card :=
        rowLens_length_ofPartition p
      have hsum_RL : (YoungDiagram.ofPartition p).rowLens.sum = 6 := by
        rw [YoungDiagram.sum_rowLens_eq_card, YoungDiagram.card_ofPartition]
      have hnot0 : p.parts.card ≠ 0 := by
        intro h0
        have hp0 := Multiset.card_eq_zero.mp h0
        have hs := p.parts_sum; rw [hp0] at hs; simp at hs
      have hle2 : p.parts.card ≤ 2 := by
        by_contra hgt
        have h0 := d3_rowLen_ge hd3 (i := 0) (by omega)
        have hmem : (YoungDiagram.ofPartition p).rowLens[0]'(by omega) ∈
            (YoungDiagram.ofPartition p).rowLens := List.getElem_mem _
        have hle : (YoungDiagram.ofPartition p).rowLens[0]'(by omega) ≤
            (YoungDiagram.ofPartition p).rowLens.sum := List.le_sum_of_mem hmem
        rw [YoungDiagram.get_rowLens] at hle
        omega
      rcases (show p.parts.card = 1 ∨ p.parts.card = 2 by omega) with hc1 | hc2
      · left
        obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hc1
        have ha6 : a = 6 := by have hs := p.parts_sum; rw [ha] at hs; simpa using hs
        ext1; rw [ha, ha6, hp₁_parts]
      · right
        have hL : (YoungDiagram.ofPartition p).rowLens =
            [(YoungDiagram.ofPartition p).rowLen 0, (YoungDiagram.ofPartition p).rowLen 1] := by
          apply List.ext_getElem
          · rw [hlen_eq, hc2]; rfl
          · intro i hi1 _
            rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
              rw [YoungDiagram.get_rowLens] <;> rfl
        have hs : (YoungDiagram.ofPartition p).rowLen 0 +
            (YoungDiagram.ofPartition p).rowLen 1 = 6 := by
          rw [hL] at hsum_RL; simpa using hsum_RL
        have hd := (isDiffAtLeast_iff 3 p).mp hd3 0 (by omega)
        rw [YoungDiagram.get_rowLens, YoungDiagram.get_rowLens] at hd
        simp only [Nat.zero_add] at hd
        have hp1 : 0 < (YoungDiagram.ofPartition p).rowLen 1 := by
          have hm : (YoungDiagram.ofPartition p).rowLens[1]'(by omega) ∈
              (YoungDiagram.ofPartition p).rowLens := List.getElem_mem _
          have hpos := YoungDiagram.pos_of_mem_rowLens _ _ hm
          rwa [YoungDiagram.get_rowLens] at hpos
        have hr0 : (YoungDiagram.ofPartition p).rowLen 0 = 5 := by omega
        have hr1 : (YoungDiagram.ofPartition p).rowLen 1 = 1 := by omega
        have hparts : p.parts = ((YoungDiagram.ofPartition p).rowLens : Multiset ℕ) := by
          rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]
        ext1
        rw [hparts, hL, hr0, hr1]
        rfl
    · rintro (rfl | rfl)
      · rw [isDiffAtLeast_iff]
        intro i hi
        have hlen : (YoungDiagram.ofPartition p₁).rowLens.length = 1 := by
          rw [rowLens_length_ofPartition, hp₁_parts]; simp
        omega
      · rw [isDiffAtLeast_iff]
        intro i hi
        have hi0 : i = 0 := by rw [hp₂_RL] at hi; simp at hi; omega
        subst hi0
        have hg0 : (YoungDiagram.ofPartition p₂).rowLens[0] = 5 := by simp [hp₂_RL]
        have hg1 : (YoungDiagram.ofPartition p₂).rowLens[1] = 1 := by simp [hp₂_RL]
        simp only [Nat.zero_add]
        omega
  have hne : p₁ ≠ p₂ := by
    intro h
    have hc := congrArg (fun p : Nat.Partition 6 ↦ p.parts.card) h
    simp [hp₁_parts, p₂, twoPartOne] at hc
  have hw₁ : d3Weight p₁ = 2 := by
    rw [d3Weight_def, hp₁_parts]; simp
  have hw₂ : d3Weight p₂ = 2 := by
    rw [d3Weight_def]
    have h1in : (1 : ℕ) ∈ p₂.parts := by simp [p₂, twoPartOne]
    have hcard : p₂.parts.card = 2 := by simp [p₂, twoPartOne]
    simp [h1in, hcard]
  rw [hset, Finset.sum_pair hne, hw₁, hw₂]

/-- Counterexample at $n = 6$: $b_c(6) = 4$, whereas `printedEq82Coeff 6 = 2`. -/
theorem erratum_eq_8_2_counterexample :
    completeBasisCount 6 = 4 ∧
      printedEq82Coeff 6 = 2 ∧
      completeBasisCount 6 ≠ printedEq82Coeff 6 := by
  have hc : completeBasisCount 6 = 4 := by
    rw [theorem_8_repaired 6]
    exact d3_six_sum_eq_four
  have hp : printedEq82Coeff 6 = 2 := by
    rw [printedEq82Coeff_def]
    decide
  exact ⟨hc, hp, by omega⟩

/-- Counterexample at $n = 6$ and $z = 1$: the signature polynomial evaluates to $4$, whereas
`printedEq83Coeff 6 1 = 2`. -/
theorem erratum_eq_8_3_counterexample :
    (∑ j ∈ Finset.range 7, (completeBasisSigCount 6 j : ℤ) * (1 : ℤ) ^ j) = 4 ∧
      printedEq83Coeff 6 (1 : ℤ) = 2 ∧
      (∑ j ∈ Finset.range 7, (completeBasisSigCount 6 j : ℤ) * (1 : ℤ) ^ j) ≠
        printedEq83Coeff 6 (1 : ℤ) := by
  have hc : (∑ j ∈ Finset.range 7, (completeBasisSigCount 6 j : ℤ) * (1 : ℤ) ^ j) = 4 := by
    have hLHS : ∑ j ∈ Finset.range 7, (completeBasisSigCount 6 j : ℤ) * (1 : ℤ) ^ j =
        (completeBasisCount 6 : ℤ) := by
      simp only [one_pow, mul_one]
      norm_cast
      rw [completeBasisCount_def]
      have hmaps : ∀ q ∈ (↑(Finset.univ.filter fun q : Nat.Partition 6 ↦ IsCompleteBasis q) :
          Set (Nat.Partition 6)),
          partSignature q ∈ (↑(Finset.range 7) : Set ℕ) := fun q _ ↦
        Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (partSignature_le_card q)))
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [completeBasisSigCount_def, Finset.filter_filter]
    rw [hLHS, theorem_8_repaired 6, d3_six_sum_eq_four]
    rfl
  have hp : printedEq83Coeff 6 (1 : ℤ) = 2 := by
    rw [printedEq83Coeff_def]
    decide
  exact ⟨hc, hp, by omega⟩

/-- Historical `arXiv:2507.14734v1` counterexample to the $b(n)$ left-hand side of Theorem 8
(corrected to $b_c(n)$ in `arXiv:2507.14734v2`): at $n = 4$, the total number of basis partitions
is $b(4) = 3$, whereas the $D_3$-weighted sum equals $b_c(4) = 2$. -/
theorem erratum_thm_8_counterexample :
    basisTotalCount 4 = 3 ∧
      (∑ p ∈ Finset.univ.filter (fun p : Nat.Partition 4 ↦ IsDiffAtLeast 3 p), d3Weight p) = 2 ∧
      basisTotalCount 4 ≠
        ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition 4 ↦ IsDiffAtLeast 3 p), d3Weight p := by
  have hd : (∑ p ∈ Finset.univ.filter (fun p : Nat.Partition 4 ↦ IsDiffAtLeast 3 p),
      d3Weight p) = 2 := by
    let p₁ : Nat.Partition 4 := Nat.Partition.indiscrete 4
    have hp₁_parts : p₁.parts = {4} := Nat.Partition.indiscrete_parts (by omega)
    have hset : Finset.univ.filter (fun p : Nat.Partition 4 ↦ IsDiffAtLeast 3 p) = {p₁} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hd3
        have hlen_eq : (YoungDiagram.ofPartition p).rowLens.length = p.parts.card :=
          rowLens_length_ofPartition p
        have hsum_RL : (YoungDiagram.ofPartition p).rowLens.sum = 4 := by
          rw [YoungDiagram.sum_rowLens_eq_card, YoungDiagram.card_ofPartition]
        have hnot0 : p.parts.card ≠ 0 := by
          intro h0
          have hp0 := Multiset.card_eq_zero.mp h0
          have hs := p.parts_sum; rw [hp0] at hs; simp at hs
        have hle1 : p.parts.card ≤ 1 := by
          by_contra hgt
          have h0 := d3_rowLen_ge hd3 (i := 0) (by omega)
          have hm1 : (YoungDiagram.ofPartition p).rowLens[1]'(by omega) ∈
              (YoungDiagram.ofPartition p).rowLens := List.getElem_mem _
          have hp1 := YoungDiagram.pos_of_mem_rowLens _ _ hm1
          have htake : ((YoungDiagram.ofPartition p).rowLens.take 2).sum ≤
              (YoungDiagram.ofPartition p).rowLens.sum := by
            have hsp := List.sum_append
              (l₁ := (YoungDiagram.ofPartition p).rowLens.take 2)
              (l₂ := (YoungDiagram.ofPartition p).rowLens.drop 2)
            rw [List.take_append_drop] at hsp
            omega
          have ht2 : ((YoungDiagram.ofPartition p).rowLens.take 2).sum =
              (YoungDiagram.ofPartition p).rowLen 0 + (YoungDiagram.ofPartition p).rowLen 1 := by
            rcases h : (YoungDiagram.ofPartition p).rowLens with _ | ⟨a, _ | ⟨b, tl⟩⟩
            · simp [h] at hlen_eq; omega
            · simp [h] at hlen_eq; omega
            · have ha : (YoungDiagram.ofPartition p).rowLen 0 = a := by
                rw [← YoungDiagram.get_rowLens (h := by simp [h])]; simp [h]
              have hb : (YoungDiagram.ofPartition p).rowLen 1 = b := by
                rw [← YoungDiagram.get_rowLens (h := by simp [h])]; simp [h]
              simp [ha, hb]
          rw [YoungDiagram.get_rowLens] at hp1
          omega
        have hc1 : p.parts.card = 1 := by omega
        obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hc1
        have ha4 : a = 4 := by have hs := p.parts_sum; rw [ha] at hs; simpa using hs
        ext1; rw [ha, ha4, hp₁_parts]
      · rintro rfl
        rw [isDiffAtLeast_iff]
        intro i hi
        have hlen : (YoungDiagram.ofPartition p₁).rowLens.length = 1 := by
          rw [rowLens_length_ofPartition, hp₁_parts]; simp
        omega
    rw [hset, Finset.sum_singleton, d3Weight_def, hp₁_parts]
    simp
  have hb : basisTotalCount 4 = 3 := by
    have hsplit : basisTotalCount 4 = basisCount 4 1 + basisCount 4 2 := by
      rw [basisTotalCount_def, basisCount_def, basisCount_def]
      have hmaps : ∀ p ∈ (↑(Finset.univ.filter fun p : Nat.Partition 4 ↦ IsBasisPartition p) :
          Set (Nat.Partition 4)),
          p.durfee ∈ (↑({1, 2} : Finset ℕ) : Set ℕ) := by
        intro p _
        have hne0 : p.durfee ≠ 0 := by
          intro hd0
          have hbot : YoungDiagram.ofPartition p = ⊥ :=
            YoungDiagram.durfee_eq_zero_iff.mp (by rw [Nat.Partition.durfee_ofPartition, hd0])
          have hc := YoungDiagram.card_ofPartition p
          rw [hbot] at hc
          exact absurd hc (by decide)
        have hsq : p.durfee ^ 2 ≤ 4 := Nat.Partition.durfee_sq_le p
        have hle2 : p.durfee ≤ 2 := by nlinarith
        rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_pair (by decide)]
      simp only [Finset.filter_filter]
    have hb1 : basisCount 4 1 = 2 := by
      rw [theorem_1]
      let p₁ : Nat.Partition 4 := Nat.Partition.indiscrete 4
      have hp₁_parts : p₁.parts = {4} := Nat.Partition.indiscrete_parts (by omega)
      have hRL : (YoungDiagram.ofPartition p₁).rowLens = [4] := by
        rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts]
        have hsort : (p₁.parts.sort (· ≥ ·) : Multiset ℕ) = {4} := by
          rw [Multiset.sort_eq, hp₁_parts]
        rcases hL : p₁.parts.sort (· ≥ ·) with _ | ⟨a, _ | ⟨b, tl⟩⟩
        · rw [hL] at hsort; simp at hsort
        · rw [hL] at hsort; simpa using hsort
        · rw [hL] at hsort; have hc := congrArg Multiset.card hsort; simp at hc
      have hset : Finset.univ.filter
          (fun p : Nat.Partition 4 ↦ IsRogersRamanujan p ∧ p.parts.card = 1) = {p₁} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hc1⟩
          obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hc1
          have ha4 : a = 4 := by have hs := p.parts_sum; rw [ha] at hs; simpa using hs
          ext1; rw [ha, ha4, hp₁_parts]
        · rintro rfl
          refine ⟨?_, by rw [hp₁_parts]; simp⟩
          rw [isRogersRamanujan_iff, isDiffAtLeast_iff]
          intro i hi; rw [hRL] at hi; simp at hi
      rw [hset, Finset.sum_singleton, rrStrictCount_of_rowLens_eq hRL]
      decide
    have hb2 : basisCount 4 2 = 1 := by
      rw [theorem_1]
      let q : Nat.Partition 4 :=
        { parts := ([3, 1] : List ℕ)
          parts_pos := by
            intro x hx
            simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> omega
          parts_sum := by simp }
      have hRL : (YoungDiagram.ofPartition q).rowLens = [3, 1] := by
        rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts]
        have hsorted : ([3, 1] : List ℕ).SortedGE := by
          rw [List.sortedGE_iff_pairwise]; simp
        have hperm : (q.parts.sort (· ≥ ·)).Perm [3, 1] :=
          Multiset.coe_eq_coe.mp (Multiset.sort_eq q.parts (· ≥ ·))
        exact hperm.eq_of_pairwise (fun a _ b _ hab hba ↦ le_antisymm hba hab)
          (Multiset.pairwise_sort _ _) (List.sortedGE_iff_pairwise.mp hsorted)
      have hset : Finset.univ.filter
          (fun p : Nat.Partition 4 ↦ IsRogersRamanujan p ∧ p.parts.card = 2) = {q} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hrr, hc2⟩
          have hlen : (YoungDiagram.ofPartition p).rowLens.length = 2 := by
            rw [rowLens_length_ofPartition, hc2]
          have hL : (YoungDiagram.ofPartition p).rowLens =
              [(YoungDiagram.ofPartition p).rowLen 0, (YoungDiagram.ofPartition p).rowLen 1] := by
            apply List.ext_getElem
            · rw [hlen]; rfl
            · intro i hi1 _
              rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
                rw [YoungDiagram.get_rowLens] <;> rfl
          have hs : (YoungDiagram.ofPartition p).rowLen 0 +
              (YoungDiagram.ofPartition p).rowLen 1 = 4 := by
            have hsum := YoungDiagram.sum_rowLens_eq_card (YoungDiagram.ofPartition p)
            rw [hL, YoungDiagram.card_ofPartition] at hsum; simpa using hsum
          have hd2 := (isDiffAtLeast_iff 2 p).mp ((isRogersRamanujan_iff p).mp hrr) 0 (by omega)
          rw [YoungDiagram.get_rowLens, YoungDiagram.get_rowLens] at hd2
          simp only [Nat.zero_add] at hd2
          have hp1 : 0 < (YoungDiagram.ofPartition p).rowLen 1 := by
            have hm : (YoungDiagram.ofPartition p).rowLens[1]'(by omega) ∈
                (YoungDiagram.ofPartition p).rowLens := List.getElem_mem _
            have hpos := YoungDiagram.pos_of_mem_rowLens _ _ hm
            rwa [YoungDiagram.get_rowLens] at hpos
          have hr0 : (YoungDiagram.ofPartition p).rowLen 0 = 3 := by omega
          have hr1 : (YoungDiagram.ofPartition p).rowLen 1 = 1 := by omega
          have hparts : p.parts = ((YoungDiagram.ofPartition p).rowLens : Multiset ℕ) := by
            rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]
          ext1; rw [hparts, hL, hr0, hr1]
        · rintro rfl
          refine ⟨?_, by simp [q]⟩
          rw [isRogersRamanujan_iff, isDiffAtLeast_iff]
          intro i hi
          have hi0 : i = 0 := by rw [hRL] at hi; simp at hi; omega
          subst hi0
          have hg0 : (YoungDiagram.ofPartition q).rowLens[0] = 3 := by simp [hRL]
          have hg1 : (YoungDiagram.ofPartition q).rowLens[1] = 1 := by simp [hRL]
          simp only [Nat.zero_add]
          omega
      rw [hset, Finset.sum_singleton, rrStrictCount_of_rowLens_eq hRL]
      decide
    omega
  exact ⟨hb, hd, by omega⟩

end Papers.arxiv_2507_14734
