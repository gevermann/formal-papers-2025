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

public import Papers.arxiv_2507_14734.SlidingBijection
public import Papers.arxiv_2507_14734.FranklinInvolution
public import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generating Functions for Durfee Partitions, Basis Partitions, and Theta Collapse

Formalizes the $q$-series generating functions for partitions of fixed Durfee square size,
basis partitions, signature-refined basis partitions, and the partial theta series collapse at
$z = -1$.

## Main declarations

- `Papers.«arxiv-2507.14734».qFactorInv`, `Papers.«arxiv-2507.14734».qPochhammerInv`,
  `Papers.«arxiv-2507.14734».qPochhammer_mul_qPochhammerInv`,
  `Papers.«arxiv-2507.14734».coeff_qPochhammerInv`: formal power series inverse
  $\prod_{j=1}^k (1 - X^j)^{-1}$ of $(X; X)_k$ in $R\llbracket X \rrbracket$.
- `Papers.«arxiv-2507.14734».eq_2_1_durfee_series`,
  `Papers.«arxiv-2507.14734».eq_2_2_durfee_from_basis`,
  `Papers.«arxiv-2507.14734».eq_2_3_basis_series`,
  `Papers.«arxiv-2507.14734».eq_2_6_hirschhorn_factor`: Durfee and basis-partition generating
  functions.
- `Papers.«arxiv-2507.14734».eq_5_2_basis_sig_series`,
  `Papers.«arxiv-2507.14734».eq_5_3_theta_series`: signature-refined generating function and
  square-power theta series collapse at $z = -1$.

## Source correspondence

Corresponds to Section 2 (`eq:2.1`, `eq:2.2`, `eq:2.3`, `eq:2.6`) and Section 5 (`eq:5.2`,
`eq:5.3`) of K. Alladi, *Basis partitions and their signature* (`arXiv:2507.14734v2`).

## Formalization notes

None in Sections 2 or 5.
-/

public section

namespace Papers.arxiv_2507_14734

open Finset
open scoped PowerSeries

/-! ### Formal Inverse of Finite $q$-Pochhammer Products in $R\llbracket X \rrbracket$ -/

/-- Formal geometric series $(1 - X^j)^{-1} = \sum_{m \ge 0} X^{m j}$ in $R\llbracket X \rrbracket$
for $j \ge 1$. -/
noncomputable def qFactorInv (R : Type*) [CommRing R] (j : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if j ∣ n then (1 : R) else 0

theorem coeff_qFactorInv {R : Type*} [CommRing R] (j n : ℕ) :
    (qFactorInv R j).coeff n = if j ∣ n then (1 : R) else 0 := by
  simp [qFactorInv]

/-- $(1 - X^j) \cdot (1 - X^j)^{-1} = 1$ in $R\llbracket X \rrbracket$ for $j \ge 1$. -/
theorem one_sub_X_pow_mul_qFactorInv {R : Type*} [CommRing R] {j : ℕ} (hj : 1 ≤ j) :
    (1 - (PowerSeries.X : R⟦X⟧) ^ j) * qFactorInv R j = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', coeff_qFactorInv,
    PowerSeries.coeff_one]
  by_cases hjn : j ≤ n
  · have hne : n ≠ 0 := by omega
    simp only [hjn, hne, ↓reduceIte, coeff_qFactorInv]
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

/-- Formal inverse $(X; X)_k^{-1} = \prod_{j=1}^k (1 - X^j)^{-1}$ in $R\llbracket X \rrbracket$. -/
noncomputable def qPochhammerInv (R : Type*) [CommRing R] (k : ℕ) : R⟦X⟧ :=
  ∏ j ∈ Finset.range k, qFactorInv R (j + 1)

theorem qPochhammerInv_def (R : Type*) [CommRing R] (k : ℕ) :
    qPochhammerInv R k = ∏ j ∈ Finset.range k, qFactorInv R (j + 1) := by
  rfl

@[simp]
theorem qPochhammerInv_zero (R : Type*) [CommRing R] : qPochhammerInv R 0 = 1 := by
  simp [qPochhammerInv_def]

theorem qPochhammerInv_succ (R : Type*) [CommRing R] (k : ℕ) :
    qPochhammerInv R (k + 1) = qPochhammerInv R k * qFactorInv R (k + 1) :=
  Finset.prod_range_succ _ k

/-- $(X; X)_k \cdot (X; X)_k^{-1} = 1$ in $R\llbracket X \rrbracket$. -/
theorem qPochhammer_mul_qPochhammerInv (R : Type*) [CommRing R] (k : ℕ) :
    QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X k * qPochhammerInv R k = 1 := by
  rw [QAnalogue.qPochhammer_self_eq_prod_range, qPochhammerInv_def, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ ↦ one_sub_X_pow_mul_qFactorInv (by omega)

/-- Hirschhorn's single-factor expansion
$(1 + X^j)(1 - X^j)^{-1} = 1 + 2 \sum_{m \ge 1} X^{m j}$ in $R\llbracket X \rrbracket$. -/
theorem eq_2_6_hirschhorn_factor {R : Type*} [CommRing R] {j : ℕ} (hj : 1 ≤ j) :
    (1 + (PowerSeries.X : R⟦X⟧) ^ j) * qFactorInv R j =
      PowerSeries.mk fun n ↦ if n = 0 then 1 else if j ∣ n then 2 else 0 := by
  ext n
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_X_pow_mul', coeff_qFactorInv,
    PowerSeries.coeff_mk]
  by_cases hn0 : n = 0
  · subst hn0
    have hnot : ¬ j ≤ 0 := by omega
    simp [hnot]
  · simp only [hn0, ↓reduceIte]
    by_cases hdvd : j ∣ n
    · have hle : j ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
      have hdvd' : j ∣ n - j := by
        obtain ⟨m, hm⟩ := hdvd
        cases m with
        | zero => omega
        | succ m => exact ⟨m, by rw [Nat.mul_succ] at hm; omega⟩
      simp only [hdvd, hle, ↓reduceIte, coeff_qFactorInv, hdvd']
      ring
    · simp only [hdvd, ↓reduceIte, zero_add]
      split_ifs with hle
      · rw [coeff_qFactorInv]
        have hnot : ¬ j ∣ n - j := by
          rintro ⟨m, hm⟩; exact hdvd ⟨m + 1, by rw [Nat.mul_succ]; omega⟩
        simp [hnot]
      · rfl

private theorem coeff_one_add_C_mul_X_pow_mul_qFactorInv {R : Type*} [CommRing R]
    {j : ℕ} (hj : 1 ≤ j) (z : R) (s : ℕ) :
    ((1 + PowerSeries.C z * (PowerSeries.X : R⟦X⟧) ^ j) * qFactorInv R j).coeff s =
      if j ∣ s then (if s = 0 then 1 else 1 + z) else 0 := by
  rw [add_mul, one_mul, mul_assoc, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    coeff_qFactorInv]
  by_cases hs0 : s = 0
  · subst hs0
    have hnot : ¬ j ≤ 0 := by omega
    simp [hnot]
  · by_cases hdvd : j ∣ s
    · have hle : j ≤ s := Nat.le_of_dvd (Nat.pos_of_ne_zero hs0) hdvd
      have hdvd' : j ∣ s - j := by
        obtain ⟨m, hm⟩ := hdvd
        cases m with
        | zero => omega
        | succ m => exact ⟨m, by rw [Nat.mul_succ] at hm; omega⟩
      simp only [hdvd, hle, ↓reduceIte, coeff_qFactorInv, hdvd', hs0, mul_one]
    · simp only [hdvd, ↓reduceIte, zero_add]
      split_ifs with hle
      · rw [coeff_qFactorInv]
        have hnot : ¬ j ∣ s - j := by
          rintro ⟨m, hm⟩; exact hdvd ⟨m + 1, by rw [Nat.mul_succ]; omega⟩
        simp [hnot]
      · simp

/-- Weighted product expansion of $\prod_{j=1}^m (1 + z X^j)(1 - X^j)^{-1}$ in terms of
bounded multiplicity tuples `c : Fin m → Fin (r + 1)`. -/
private theorem coeff_prod_weighted_qFactorInv {R : Type*} [CommRing R] (z : R) (m r : ℕ) :
    (∏ j ∈ Finset.range m,
        ((1 + PowerSeries.C z * (PowerSeries.X : R⟦X⟧) ^ (j + 1)) *
          qFactorInv R (j + 1))).coeff r =
      ∑ c ∈ Finset.univ.filter (fun c : Fin m → Fin (r + 1) ↦
          ∑ i : Fin m, (i.1 + 1) * (c i).1 = r),
        (1 + z) ^ (Finset.univ.filter fun i : Fin m ↦ (c i).1 ≠ 0).card := by
  induction m generalizing r with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, PowerSeries.coeff_one, Finset.univ_eq_empty,
      Finset.sum_empty, Finset.filter_empty, Finset.card_empty, pow_zero]
    by_cases hr : r = 0
    · subst hr; simp
    · have h0 : (0 : ℕ) ≠ r := Ne.symm hr
      simp [hr, h0]
  | succ m ih =>
    rw [Finset.prod_range_succ, PowerSeries.coeff_mul]
    simp_rw [ih, coeff_one_add_C_mul_X_pow_mul_qFactorInv (j := m + 1) (by omega) z]
    let S := Finset.univ.filter fun c : Fin (m + 1) → Fin (r + 1) ↦
      ∑ i : Fin (m + 1), (i.1 + 1) * (c i).1 = r
    let φ : (Fin (m + 1) → Fin (r + 1)) → ℕ × ℕ := fun c ↦
      (∑ i : Fin m, (i.1 + 1) * (c i.castSucc).1, (m + 1) * (c (Fin.last m)).1)
    have hmaps : ∀ c ∈ S, φ c ∈ Finset.antidiagonal r := by
      intro c hc
      rw [Finset.mem_filter] at hc
      rw [Finset.mem_antidiagonal]
      simpa [φ, Fin.sum_univ_castSucc] using hc.2
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab
    by_cases hdvd : m + 1 ∣ ab.2
    · simp only [hdvd, ↓reduceIte]
      rw [Finset.sum_mul]
      obtain ⟨q, hq⟩ := hdvd
      have hqle : q ≤ r := by nlinarith
      refine Finset.sum_bij
        (fun c hc ↦ Fin.snoc (fun j : Fin m ↦ ⟨(c j).1, by have := (c j).2; omega⟩)
          ⟨q, by omega⟩) ?_ ?_ ?_ ?_
      · intro c hc
        rw [Finset.mem_filter] at hc
        rw [Finset.mem_filter, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
          rw [hc.2, ← hq, hab]
        · apply Prod.ext
          · simp only [φ, Fin.snoc_castSucc]; exact hc.2
          · simp only [φ, Fin.snoc_last, ← hq]
      · intro c₁ _ c₂ _ heq
        funext j
        have hj := congrArg (fun f : Fin (m + 1) → Fin (r + 1) ↦ (f j.castSucc).1) heq
        simp only [Fin.snoc_castSucc] at hj
        exact Fin.ext hj
      · intro c hc
        rw [Finset.mem_filter, Finset.mem_filter] at hc
        let c₀ : Fin m → Fin (ab.1 + 1) := fun j ↦
          ⟨(c j.castSucc).1, by
            have h1 : ∑ i : Fin m, (i.1 + 1) * (c i.castSucc).1 = ab.1 := congrArg Prod.fst hc.2
            have hle : (j.1 + 1) * (c j.castSucc).1 ≤ ab.1 := by
              rw [← h1]
              exact Finset.single_le_sum (f := fun i : Fin m ↦ (i.1 + 1) * (c i.castSucc).1)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
            have : (c j.castSucc).1 ≤ (j.1 + 1) * (c j.castSucc).1 :=
              Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
            omega⟩
        refine ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.fst hc.2⟩, ?_⟩
        funext i
        apply Fin.ext
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · have h2 : (m + 1) * (c (Fin.last m)).1 = ab.2 := congrArg Prod.snd hc.2
          have hqe : q = (c (Fin.last m)).1 :=
            Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) (hq.symm.trans h2.symm)
          simp [Fin.snoc_last, hqe]
        · simp [c₀, Fin.snoc_castSucc]
      · intro c _
        let c' : Fin (m + 1) → Fin (r + 1) :=
          Fin.snoc (fun j : Fin m ↦ ⟨(c j).1, by have := (c j).2; omega⟩) ⟨q, by omega⟩
        have hcard_split :
            (Finset.univ.filter fun i : Fin (m + 1) ↦ (c' i).1 ≠ 0).card =
            (Finset.univ.filter fun j : Fin m ↦ (c j).1 ≠ 0).card +
              (if q = 0 then 0 else 1) := by
          rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Finset.sum_filter,
            Finset.sum_filter, Fin.sum_univ_castSucc]
          simp only [c', Fin.snoc_castSucc, Fin.snoc_last]
          congr 1
          by_cases hq0 : q = 0 <;> simp [hq0]
        change _ = (1 + z) ^ (Finset.univ.filter fun i : Fin (m + 1) ↦ (c' i).1 ≠ 0).card
        rw [hcard_split]
        have h0iff : ab.2 = 0 ↔ q = 0 := by
          rw [hq]
          exact ⟨fun h ↦ (Nat.mul_eq_zero.mp h).resolve_left (by omega), fun h ↦ by simp [h]⟩
        by_cases hq0 : q = 0
        · simp [hq0, h0iff.mpr hq0]
        · simp [hq0, mt h0iff.mp hq0, pow_succ]
    · simp only [hdvd, ↓reduceIte, mul_zero]
      symm
      apply Finset.sum_eq_zero
      intro c hc
      rw [Finset.mem_filter] at hc
      exfalso
      exact hdvd ⟨(c (Fin.last m)).1, (congrArg Prod.snd hc.2).symm⟩

/-- Coefficient of $X^r$ in `qPochhammerInv R k` equals the number of multiplicity tuples
`c : Fin k → Fin (r + 1)` with $\sum_{i < k} (i + 1) c_i = r$. -/
theorem coeff_qPochhammerInv {R : Type*} [CommRing R] (k r : ℕ) :
    (qPochhammerInv R k).coeff r =
      ((Finset.univ.filter fun c : Fin k → Fin (r + 1) ↦
        ∑ i : Fin k, (i.1 + 1) * (c i).1 = r).card : R) := by
  have h := coeff_prod_weighted_qFactorInv (R := R) 0 k r
  simpa [qPochhammerInv_def] using h

/-- Coefficient of $X^r$ in `qPochhammerInv ℤ k` equals the number of Young diagrams of size `r`
whose rows have length at most `k`. -/
theorem card_youngDiagram_rowLen_le_eq_coeff (k r : ℕ) :
    (Finset.univ.filter fun p : Nat.Partition r ↦
      (YoungDiagram.ofPartition p).rowLen 0 ≤ k).card =
      (Finset.univ.filter fun c : Fin k → Fin (r + 1) ↦
        ∑ i : Fin k, (i.1 + 1) * (c i).1 = r).card := by
  refine Finset.card_bij
    (fun p hp i ↦
      ⟨(YoungDiagram.ofPartition p).rowLens.count (i.1 + 1), by
        have hle := card_eq_sum_mul_count (Finset.mem_filter.mp hp).2
        rw [YoungDiagram.card_ofPartition] at hle
        have hmem : i.1 + 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hterm := Finset.single_le_sum
          (f := fun l ↦ l * (YoungDiagram.ofPartition p).rowLens.count l)
          (fun _ _ ↦ Nat.zero_le _) hmem
        have : (YoungDiagram.ofPartition p).rowLens.count (i.1 + 1) ≤
            (i.1 + 1) * (YoungDiagram.ofPartition p).rowLens.count (i.1 + 1) :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        omega⟩) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hcard := card_eq_sum_mul_count hp.2
    rw [YoungDiagram.card_ofPartition] at hcard
    conv_rhs => rw [hcard]
    refine Finset.sum_bij (fun i _ ↦ i.1 + 1)
      (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun i₁ _ i₂ _ h ↦ Fin.ext (by omega))
      (fun l hl ↦ ⟨⟨l - 1, by rw [Finset.mem_Icc] at hl; omega⟩, Finset.mem_univ _,
        by rw [Finset.mem_Icc] at hl; dsimp only; omega⟩)
      (fun _ _ ↦ rfl)
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_filter] at hp₁ hp₂
    apply YoungDiagram.ofPartition_injective
    rw [← ofPartMult_count_eq_self hp₁.2, ← ofPartMult_count_eq_self hp₂.2]
    have hL : rowLensOfMult k (fun l ↦ (YoungDiagram.ofPartition p₁).rowLens.count l) =
        rowLensOfMult k (fun l ↦ (YoungDiagram.ofPartition p₂).rowLens.count l) := by
      rw [rowLensOfMult_def, rowLensOfMult_def]
      apply List.flatMap_congr
      intro i hi
      rw [List.mem_reverse, List.mem_range] at hi
      have hci := congrArg (fun f : Fin k → Fin (r + 1) ↦ (f ⟨i, hi⟩).1) heq
      dsimp only at hci
      rw [hci]
    simp only [ofPartMult_def, hL]
  · intro c hc
    rw [Finset.mem_filter] at hc
    let m : ℕ → ℕ := fun l ↦ if h : 1 ≤ l ∧ l ≤ k then (c ⟨l - 1, by omega⟩).1 else 0
    let α := ofPartMult k m
    have hcard : α.card = r := by
      rw [card_eq_sum_mul_count (rowLen_zero_ofPartMult_le k m), ← hc.2]
      refine Finset.sum_bij (fun l hl ↦ ⟨l - 1, by rw [Finset.mem_Icc] at hl; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a ha b hb h ↦ by
          rw [Finset.mem_Icc] at ha hb
          have := congrArg Fin.val h; dsimp only at this; omega)
        (fun i _ ↦ ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          Fin.ext (by dsimp only; omega)⟩)
        (fun l hl ↦ by
          rw [Finset.mem_Icc] at hl
          rw [count_rowLens_ofPartMult]
          have hsub : l - 1 + 1 = l := by omega
          simp [hl.1, hl.2, m, hsub])
    refine ⟨α.toPartition hcard, ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by
        rw [YoungDiagram.ofPartition_toPartition]; exact rowLen_zero_ofPartMult_le k m⟩
    · funext i
      apply Fin.ext
      dsimp only
      rw [YoungDiagram.ofPartition_toPartition, count_rowLens_ofPartMult]
      have h1 : 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ k := ⟨by omega, by omega⟩
      simp [h1.1, h1.2, m]

/-! ### Generating Function of Partitions with Fixed Durfee Square Size -/

/-- Generating function for partitions with a $k \times k$ Durfee square:
$\sum_{n \ge 0} p(n; k) X^n = X^{k^2} (X; X)_k^{-2}$ in $R\llbracket X \rrbracket$. -/
theorem eq_2_1_durfee_series (R : Type*) [CommRing R] (k : ℕ) :
    PowerSeries.mk (fun n ↦ (durfeeCount n k : R)) =
      (PowerSeries.X : R⟦X⟧) ^ (k ^ 2) * (qPochhammerInv R k) ^ 2 := by
  ext n
  rw [PowerSeries.coeff_mk, sq (qPochhammerInv R k), PowerSeries.coeff_X_pow_mul']
  by_cases hkn : k ^ 2 ≤ n
  · simp only [hkn, ↓reduceIte, PowerSeries.coeff_mul, coeff_qPochhammerInv]
    simp_rw [← card_youngDiagram_rowLen_le_eq_coeff]
    have hnat : durfeeCount n k =
        ∑ ab ∈ Finset.antidiagonal (n - k ^ 2),
          (Finset.univ.filter fun p : Nat.Partition ab.1 ↦
              (YoungDiagram.ofPartition p).rowLen 0 ≤ k).card *
            (Finset.univ.filter fun p : Nat.Partition ab.2 ↦
              (YoungDiagram.ofPartition p).rowLen 0 ≤ k).card := by
      rw [durfeeCount_def]
      let r := n - k ^ 2
      let φ : Nat.Partition n → ℕ × ℕ := fun p ↦
        ((YoungDiagram.ofPartition p).durfeeRightArm.card,
          (YoungDiagram.ofPartition p).durfeeBottomLeg.card)
      have hmaps : ∀ p ∈ (↑(Finset.univ.filter fun p : Nat.Partition n ↦ p.durfee = k) :
          Set (Nat.Partition n)),
          φ p ∈ (↑(Finset.antidiagonal r) : Set (ℕ × ℕ)) := by
        intro p hp
        rw [Finset.mem_coe, Finset.mem_filter] at hp
        rw [Finset.mem_coe, Finset.mem_antidiagonal]
        have hc := YoungDiagram.card_eq_durfee_sq_add (YoungDiagram.ofPartition p)
        rw [YoungDiagram.card_ofPartition, Nat.Partition.durfee_ofPartition, hp.2] at hc
        dsimp only [φ]
        omega
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl fun ab hab ↦ ?_
      rw [Finset.mem_antidiagonal] at hab
      rw [← Finset.card_product]
      refine Finset.card_bij
        (fun p hp ↦
          have hp' := Finset.mem_filter.mp hp
          ((YoungDiagram.ofPartition p).durfeeRightArm.toPartition (congrArg Prod.fst hp'.2),
            (YoungDiagram.ofPartition p).durfeeBottomLeg.toPartition (congrArg Prod.snd hp'.2)))
        ?_ ?_ ?_
      · intro p hp
        have hp1 := Finset.mem_filter.mp hp
        have hp2 := Finset.mem_filter.mp hp1.1
        have hd : (YoungDiagram.ofPartition p).durfee = k := by
          rw [Nat.Partition.durfee_ofPartition, hp2.2]
        refine Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        · rw [YoungDiagram.ofPartition_toPartition, ← hd]
          exact (YoungDiagram.ofPartition p).durfeeRightArm_rowLen_zero_le
        · rw [YoungDiagram.ofPartition_toPartition, ← hd]
          exact (YoungDiagram.ofPartition p).durfeeBottomLeg_rowLen_zero_le
      · intro p₁ hp₁ p₂ hp₂ heq
        have hd1 : (YoungDiagram.ofPartition p₁).durfee = k := by
          rw [Nat.Partition.durfee_ofPartition,
            (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2]
        have hd2 : (YoungDiagram.ofPartition p₂).durfee = k := by
          rw [Nat.Partition.durfee_ofPartition,
            (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2]
        have hα : (YoungDiagram.ofPartition p₁).durfeeRightArm =
            (YoungDiagram.ofPartition p₂).durfeeRightArm := by
          have := congrArg (fun x ↦ YoungDiagram.ofPartition x.1) heq
          simpa only [YoungDiagram.ofPartition_toPartition] using this
        have hβ : (YoungDiagram.ofPartition p₁).durfeeBottomLeg =
            (YoungDiagram.ofPartition p₂).durfeeBottomLeg := by
          have := congrArg (fun x ↦ YoungDiagram.ofPartition x.2) heq
          simpa only [YoungDiagram.ofPartition_toPartition] using this
        apply YoungDiagram.ofPartition_injective
        rw [← YoungDiagram.ofDurfeeDecomp_durfee (YoungDiagram.ofPartition p₁),
          ← YoungDiagram.ofDurfeeDecomp_durfee (YoungDiagram.ofPartition p₂)]
        simp [hd1, hd2, hα, hβ]
      · intro pq hpq
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hpq
        let α := YoungDiagram.ofPartition pq.1
        let β := YoungDiagram.ofPartition pq.2
        let μ := YoungDiagram.ofDurfeeDecomp k α β hpq.1.2 hpq.2.2
        have hμcard : μ.card = n := by
          rw [YoungDiagram.card_eq_durfee_sq_add, YoungDiagram.durfee_ofDurfeeDecomp,
            YoungDiagram.durfeeRightArm_ofDurfeeDecomp,
            YoungDiagram.durfeeBottomLeg_ofDurfeeDecomp]
          have ha : α.card = ab.1 := YoungDiagram.card_ofPartition pq.1
          have hb : β.card = ab.2 := YoungDiagram.card_ofPartition pq.2
          omega
        refine ⟨μ.toPartition hμcard, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_filter]
          refine ⟨⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [Nat.Partition.durfee_def, YoungDiagram.ofPartition_toPartition,
              YoungDiagram.durfee_ofDurfeeDecomp]
          · apply Prod.ext
            · dsimp only [φ]
              rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.durfeeRightArm_ofDurfeeDecomp]
              exact YoungDiagram.card_ofPartition pq.1
            · dsimp only [φ]
              rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.durfeeBottomLeg_ofDurfeeDecomp]
              exact YoungDiagram.card_ofPartition pq.2
        · apply Prod.ext
          · apply YoungDiagram.ofPartition_injective
            simp [μ, α, YoungDiagram.ofPartition_toPartition,
              YoungDiagram.durfeeRightArm_ofDurfeeDecomp]
          · apply YoungDiagram.ofPartition_injective
            simp [μ, β, YoungDiagram.ofPartition_toPartition,
              YoungDiagram.durfeeBottomLeg_ofDurfeeDecomp]
    rw [hnat]
    push_cast
    rfl
  · simp only [hkn, ↓reduceIte]
    rw [durfeeCount_def]
    have h0 : (Finset.univ.filter fun p : Nat.Partition n ↦ p.durfee = k).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ hp
      have hsq := Nat.Partition.durfee_sq_le p
      rw [hp] at hsq
      omega
    simp [h0]

/-- Denominator-cleared form of the Durfee square generating function:
$(X; X)_k^2 \sum_{n \ge 0} p(n; k) X^n = X^{k^2}$. -/
theorem qPochhammer_sq_mul_durfee_series (R : Type*) [CommRing R] (k : ℕ) :
    QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X k ^ 2 *
      PowerSeries.mk (fun n ↦ (durfeeCount n k : R)) =
      (PowerSeries.X : R⟦X⟧) ^ (k ^ 2) := by
  rw [eq_2_1_durfee_series]
  have h1 := qPochhammer_mul_qPochhammerInv R k
  calc QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X k ^ 2 *
        (PowerSeries.X ^ (k ^ 2) * qPochhammerInv R k ^ 2)
      = PowerSeries.X ^ (k ^ 2) *
          (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X k *
            qPochhammerInv R k) ^ 2 := by ring
    _ = PowerSeries.X ^ (k ^ 2) := by rw [h1, one_pow, mul_one]

/-! ### Signature-Refined Generating Function, Basis Series, and Theta Collapse -/

/-- Signature-refined generating function for basis partitions with a $k \times k$ Durfee square:
$\sum_{n \ge 0} (\sum_{s=0}^k b(n, k, s) z^s) X^n = X^{k^2} (-z X; X)_k (X; X)_k^{-1}$. -/
theorem eq_5_2_basis_sig_series {R : Type*} [CommRing R] (k : ℕ) (z : R) :
    PowerSeries.mk (fun n ↦ ∑ s ∈ Finset.range (k + 1), (basisSigCount n k s : R) * z ^ s) =
      (PowerSeries.X : R⟦X⟧) ^ (k ^ 2) *
        QAnalogue.qPochhammer (-PowerSeries.C z * PowerSeries.X) PowerSeries.X k *
        qPochhammerInv R k := by
  have hpoch :
      QAnalogue.qPochhammer (-PowerSeries.C z * PowerSeries.X) (PowerSeries.X : R⟦X⟧) k *
        qPochhammerInv R k =
        ∏ j ∈ Finset.range k,
          ((1 + PowerSeries.C z * PowerSeries.X ^ (j + 1)) * qFactorInv R (j + 1)) := by
    rw [QAnalogue.qPochhammer_def, qPochhammerInv_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1
    rw [pow_succ']
    ring
  rw [mul_assoc, hpoch]
  ext n
  rw [PowerSeries.coeff_mk, theorem_4_ii, PowerSeries.coeff_X_pow_mul']
  by_cases hkn : k ^ 2 ≤ n
  · simp only [hkn, ↓reduceIte, coeff_prod_weighted_qFactorInv]
    let r := n - k ^ 2
    refine Finset.sum_bij
      (fun p hp i ↦
        ⟨rightColMult (YoungDiagram.ofPartition p) (i.1 + 1), by
          have hp' := Finset.mem_filter.mp hp
          have hbot : (YoungDiagram.ofPartition p).durfeeBottomLeg = ⊥ :=
            (isPrimary_iff p).mp hp'.2.1
          have hd : (YoungDiagram.ofPartition p).durfee = k := by
            rw [Nat.Partition.durfee_ofPartition,
              ← (isPrimary_iff_rowLens_length_eq_durfee p).mp hp'.2.1,
              rowLens_length_ofPartition, hp'.2.2]
          have hc := card_eq_durfee_sq_add_sum_mult (YoungDiagram.ofPartition p)
          rw [YoungDiagram.card_ofPartition, hd] at hc
          have hmem : i.1 + 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hterm := Finset.single_le_sum
            (f := fun l ↦ l * (rightColMult (YoungDiagram.ofPartition p) l +
              bottomRowMult (YoungDiagram.ofPartition p) l))
            (fun _ _ ↦ Nat.zero_le _) hmem
          have hle1 : rightColMult (YoungDiagram.ofPartition p) (i.1 + 1) ≤
              (i.1 + 1) * (rightColMult (YoungDiagram.ofPartition p) (i.1 + 1) +
                bottomRowMult (YoungDiagram.ofPartition p) (i.1 + 1)) := by
            calc rightColMult (YoungDiagram.ofPartition p) (i.1 + 1)
                ≤ rightColMult (YoungDiagram.ofPartition p) (i.1 + 1) +
                    bottomRowMult (YoungDiagram.ofPartition p) (i.1 + 1) := Nat.le_add_right _ _
              _ ≤ _ := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
          omega⟩) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hbot : (YoungDiagram.ofPartition p).durfeeBottomLeg = ⊥ :=
        (isPrimary_iff p).mp hp.2.1
      have hd : (YoungDiagram.ofPartition p).durfee = k := by
        rw [Nat.Partition.durfee_ofPartition,
          ← (isPrimary_iff_rowLens_length_eq_durfee p).mp hp.2.1,
          rowLens_length_ofPartition, hp.2.2]
      have hc := card_eq_durfee_sq_add_sum_mult (YoungDiagram.ofPartition p)
      rw [YoungDiagram.card_ofPartition, hd] at hc
      have hB0 : ∀ l, bottomRowMult (YoungDiagram.ofPartition p) l = 0 := fun l ↦ by
        rw [bottomRowMult_def, hbot, List.count_eq_zero]
        intro hm
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hm
        have hpos := YoungDiagram.pos_of_mem_rowLens ⊥ _ (List.getElem_mem hidx)
        rw [YoungDiagram.get_rowLens] at hpos
        exact YoungDiagram.notMem_bot (idx, 0) (YoungDiagram.mem_iff_lt_rowLen.mpr hpos)
      have hsum : ∑ i : Fin k, (i.1 + 1) * rightColMult (YoungDiagram.ofPartition p) (i.1 + 1) =
          ∑ l ∈ Finset.Icc 1 k,
            l * (rightColMult (YoungDiagram.ofPartition p) l +
              bottomRowMult (YoungDiagram.ofPartition p) l) := by
        refine Finset.sum_bij (fun i _ ↦ i.1 + 1)
          (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun i₁ _ i₂ _ h ↦ Fin.ext (by omega))
          (fun l hl ↦ ⟨⟨l - 1, by rw [Finset.mem_Icc] at hl; omega⟩, Finset.mem_univ _,
            by rw [Finset.mem_Icc] at hl; dsimp only; omega⟩)
          (fun i _ ↦ by simp [hB0])
      dsimp only
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_filter] at hp₁ hp₂
      have hd1 : (YoungDiagram.ofPartition p₁).durfee = k := by
        rw [Nat.Partition.durfee_ofPartition,
          ← (isPrimary_iff_rowLens_length_eq_durfee p₁).mp hp₁.2.1,
          rowLens_length_ofPartition, hp₁.2.2]
      have hd2 : (YoungDiagram.ofPartition p₂).durfee = k := by
        rw [Nat.Partition.durfee_ofPartition,
          ← (isPrimary_iff_rowLens_length_eq_durfee p₂).mp hp₂.2.1,
          rowLens_length_ofPartition, hp₂.2.2]
      apply YoungDiagram.ofPartition_injective
      apply eq_of_durfee_mult_eq (hd1.trans hd2.symm)
      · intro l hl1 hl2
        rw [hd1] at hl2
        have hci := congrArg (fun f : Fin k → Fin (r + 1) ↦ (f ⟨l - 1, by omega⟩).1) heq
        dsimp only at hci
        have hsub : l - 1 + 1 = l := by omega
        rwa [hsub] at hci
      · intro l _ _
        have hb1 := (isPrimary_iff p₁).mp hp₁.2.1
        have hb2 := (isPrimary_iff p₂).mp hp₂.2.1
        rw [bottomRowMult_def, bottomRowMult_def, hb1, hb2]
    · intro c hc
      rw [Finset.mem_filter] at hc
      let m : ℕ → ℕ := fun l ↦ if h : 1 ≤ l ∧ l ≤ k then (c ⟨l - 1, by omega⟩).1 else 0
      let μ := YoungDiagram.ofDurfeeDecomp k (ofPartMult k m) ⊥
        (rowLen_zero_ofPartMult_le k m) (by simp)
      have hB0 : ∀ l, bottomRowMult μ l = 0 := fun l ↦ by
        dsimp only [μ]
        rw [bottomRowMult_def, YoungDiagram.durfeeBottomLeg_ofDurfeeDecomp, List.count_eq_zero]
        intro hm
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hm
        have hpos := YoungDiagram.pos_of_mem_rowLens ⊥ _ (List.getElem_mem hidx)
        rw [YoungDiagram.get_rowLens] at hpos
        exact YoungDiagram.notMem_bot (idx, 0) (YoungDiagram.mem_iff_lt_rowLen.mpr hpos)
      have hcard : μ.card = n := by
        rw [card_eq_durfee_sq_add_sum_mult, YoungDiagram.durfee_ofDurfeeDecomp]
        have hsum : ∑ l ∈ Finset.Icc 1 k, l * (rightColMult μ l + bottomRowMult μ l) = r := by
          dsimp only [r]
          rw [← hc.2]
          refine Finset.sum_bij (fun l hl ↦ ⟨l - 1, by rw [Finset.mem_Icc] at hl; omega⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun a ha b hb h ↦ by
              rw [Finset.mem_Icc] at ha hb
              have := congrArg Fin.val h; dsimp only at this; omega)
            (fun i _ ↦ ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
              Fin.ext (by dsimp only; omega)⟩)
            (fun l hl ↦ by
              rw [Finset.mem_Icc] at hl
              rw [hB0 l, add_zero, rightColMult_def]
              dsimp only [μ]
              rw [YoungDiagram.durfeeRightArm_ofDurfeeDecomp, count_rowLens_ofPartMult]
              have hsub : l - 1 + 1 = l := by omega
              simp [hl.1, hl.2, m, hsub])
        omega
      let p := μ.toPartition hcard
      have hp_prim : IsPrimary p := by
        rw [isPrimary_iff, YoungDiagram.ofPartition_toPartition]
        exact YoungDiagram.durfeeBottomLeg_ofDurfeeDecomp _ _ _ _ _
      have hp_card : p.parts.card = k := by
        rw [← rowLens_length_ofPartition, (isPrimary_iff_rowLens_length_eq_durfee p).mp hp_prim,
          Nat.Partition.durfee_def, YoungDiagram.ofPartition_toPartition,
          YoungDiagram.durfee_ofDurfeeDecomp]
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_prim, hp_card⟩, ?_⟩
      funext i
      apply Fin.ext
      dsimp only [p, μ]
      rw [YoungDiagram.ofPartition_toPartition, rightColMult_def,
        YoungDiagram.durfeeRightArm_ofDurfeeDecomp, count_rowLens_ofPartMult]
      have h1 : 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ k := ⟨by omega, by omega⟩
      simp [h1.1, h1.2, m]
    · intro p hp
      rw [Finset.mem_filter] at hp
      rw [primaryStrictCount_eq_rightColDistinct hp.2.1]
      congr 1
      have hd : (YoungDiagram.ofPartition p).durfee = k := by
        rw [Nat.Partition.durfee_ofPartition,
          ← (isPrimary_iff_rowLens_length_eq_durfee p).mp hp.2.1,
          rowLens_length_ofPartition, hp.2.2]
      refine Finset.card_bij
        (fun l hl ↦
          have hbd := rowLens_mem_bounds
            ((YoungDiagram.ofPartition p).durfeeRightArm_rowLen_zero_le.trans_eq hd)
            (List.mem_toFinset.mp hl)
          ⟨l - 1, by omega⟩)
        (fun l hl ↦ by
          rw [List.mem_toFinset] at hl
          have hbd := rowLens_mem_bounds
            ((YoungDiagram.ofPartition p).durfeeRightArm_rowLen_zero_le.trans_eq hd) hl
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          dsimp only
          have hsub : l - 1 + 1 = l := by omega
          rw [hsub, rightColMult_def]
          exact Nat.ne_of_gt (List.count_pos_iff.mpr hl))
        (fun l₁ hl₁ l₂ hl₂ h ↦ by
          have hb1 := rowLens_mem_bounds
            ((YoungDiagram.ofPartition p).durfeeRightArm_rowLen_zero_le.trans_eq hd)
            (List.mem_toFinset.mp hl₁)
          have hb2 := rowLens_mem_bounds
            ((YoungDiagram.ofPartition p).durfeeRightArm_rowLen_zero_le.trans_eq hd)
            (List.mem_toFinset.mp hl₂)
          have hv := congrArg Fin.val h
          dsimp only at hv
          omega)
        (fun i hi ↦ by
          rw [Finset.mem_filter] at hi
          dsimp only at hi
          rw [rightColMult_def] at hi
          refine ⟨i.1 + 1, List.mem_toFinset.mpr
            (List.count_pos_iff.mp (Nat.pos_of_ne_zero hi.2)), ?_⟩
          apply Fin.ext
          dsimp only
          omega)
  · simp only [hkn, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.mem_filter] at hp
    exfalso
    have hd : p.durfee = k := by
      rw [← (isPrimary_iff_rowLens_length_eq_durfee p).mp hp.2.1,
        rowLens_length_ofPartition, hp.2.2]
    have hsq := Nat.Partition.durfee_sq_le p
    rw [hd] at hsq
    omega

/-- Generating function of basis partitions with a $k \times k$ Durfee square:
$\sum_{n \ge 0} b(n; k) X^n = X^{k^2} (-X; X)_k (X; X)_k^{-1}$. -/
theorem eq_2_3_basis_series (R : Type*) [CommRing R] (k : ℕ) :
    PowerSeries.mk (fun n ↦ (basisCount n k : R)) =
      (PowerSeries.X : R⟦X⟧) ^ (k ^ 2) *
        QAnalogue.qPochhammer (-PowerSeries.X) PowerSeries.X k *
        qPochhammerInv R k := by
  have h := eq_5_2_basis_sig_series (R := R) k 1
  have hC : (-PowerSeries.C (1 : R) * (PowerSeries.X : R⟦X⟧)) = -PowerSeries.X := by simp
  rw [hC] at h
  rw [← h]
  congr 1
  funext n
  rw [basisCount_eq_sum_basisSigCount]
  simp

/-- Relation between Durfee-square and basis-partition generating functions:
$(X^2; X^2)_k \sum_{n \ge 0} p(n; k) X^n = \sum_{n \ge 0} b(n; k) X^n$. -/
theorem eq_2_2_durfee_from_basis (R : Type*) [CommRing R] (k : ℕ) :
    QAnalogue.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ 2) (PowerSeries.X ^ 2) k *
      PowerSeries.mk (fun n ↦ (durfeeCount n k : R)) =
      PowerSeries.mk (fun n ↦ (basisCount n k : R)) := by
  rw [eq_2_1_durfee_series, eq_2_3_basis_series]
  have hsq : QAnalogue.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ 2) (PowerSeries.X ^ 2) k =
      QAnalogue.qPochhammer PowerSeries.X PowerSeries.X k *
        QAnalogue.qPochhammer (-PowerSeries.X) PowerSeries.X k := by
    rw [QAnalogue.qPochhammer_def, QAnalogue.qPochhammer_def, QAnalogue.qPochhammer_def,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hp : ((PowerSeries.X : R⟦X⟧) ^ 2) ^ j = PowerSeries.X ^ (2 * j) :=
      (pow_mul PowerSeries.X 2 j).symm
    have hp2 : (PowerSeries.X : R⟦X⟧) ^ j * PowerSeries.X ^ j = PowerSeries.X ^ (2 * j) := by
      rw [← pow_add, two_mul]
    rw [hp]
    calc 1 - (PowerSeries.X : R⟦X⟧) ^ 2 * PowerSeries.X ^ (2 * j)
        = 1 - (PowerSeries.X * PowerSeries.X ^ j) * (PowerSeries.X * PowerSeries.X ^ j) := by
            rw [← hp2]; ring
      _ = (1 - PowerSeries.X * PowerSeries.X ^ j) *
            (1 - -PowerSeries.X * PowerSeries.X ^ j) := by ring
  have hinv := qPochhammer_mul_qPochhammerInv R k
  rw [hsq]
  calc (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X k *
          QAnalogue.qPochhammer (-PowerSeries.X) PowerSeries.X k) *
        (PowerSeries.X ^ (k ^ 2) * qPochhammerInv R k ^ 2)
      = PowerSeries.X ^ (k ^ 2) *
          QAnalogue.qPochhammer (-PowerSeries.X) PowerSeries.X k *
          qPochhammerInv R k *
          (QAnalogue.qPochhammer PowerSeries.X PowerSeries.X k * qPochhammerInv R k) := by ring
    _ = PowerSeries.X ^ (k ^ 2) *
          QAnalogue.qPochhammer (-PowerSeries.X) PowerSeries.X k *
          qPochhammerInv R k := by rw [hinv, mul_one]

/-- Partial theta series collapse at $z = -1$:
$\sum_{n \ge 0} (\sum_{k=0}^n \sum_{s=0}^k b(n, k, s) (-1)^s) X^n =
\sum_{n \ge 0} \mathbf{1}_{\mathrm{IsSquare}(n)} X^n$ in $R\llbracket X \rrbracket$. -/
theorem eq_5_3_theta_series (R : Type*) [CommRing R] :
    PowerSeries.mk (fun n ↦
      ∑ k ∈ Finset.range (n + 1),
        ∑ s ∈ Finset.range (k + 1), (basisSigCount n k s : R) * (-1 : R) ^ s) =
      PowerSeries.mk (fun n ↦ if IsSquare n then (1 : R) else 0) := by
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  have hterm : ∀ k : ℕ,
      (∑ s ∈ Finset.range (k + 1), (basisSigCount n k s : R) * (-1 : R) ^ s) =
        if n = k ^ 2 then 1 else 0 := by
    intro k
    have h := congrArg (PowerSeries.coeff n) (eq_5_2_basis_sig_series (R := R) k (-1 : R))
    rw [PowerSeries.coeff_mk] at h
    have hneg : (-PowerSeries.C (-1 : R) * (PowerSeries.X : R⟦X⟧)) = PowerSeries.X := by
      simp
    rw [hneg, mul_assoc, qPochhammer_mul_qPochhammerInv R k, mul_one,
      PowerSeries.coeff_X_pow] at h
    exact h
  simp_rw [hterm]
  by_cases hsq : IsSquare n
  · simp only [hsq, ↓reduceIte]
    obtain ⟨m, hm⟩ := hsq
    have hle : m ≤ n := by nlinarith
    have hm_mem : m ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single m]
    · have hmn : n = m ^ 2 := by rw [hm, sq]
      simp [hmn]
    · intro k _ hne
      have hnk : n ≠ k ^ 2 := by
        intro heq
        apply hne
        nlinarith
      simp [hnk]
    · intro hnot
      exact absurd hm_mem hnot
  · simp only [hsq, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro k _
    have hnk : n ≠ k ^ 2 := fun heq ↦ hsq ⟨k, by rw [heq, sq]⟩
    simp [hnk]

end Papers.arxiv_2507_14734
