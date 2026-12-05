module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Pan, Jeffrey Remmel, "Counting
   alternating permutations with restricted prefix and suffix", arXiv:2502.10727,
   https://arxiv.org/abs/2502.10727. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import PaperLib.Combinatorics.Analytic.GeneratingSeries
public import Papers.arxiv_2502_10727.PrefixAndSuffix

import PaperLib.Combinatorics.Enumerative.FelPolynomial.Identities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alternating Permutations with Restricted Prefix and Suffix of Length 4: EGFs and Initial Terms

Formalization of the exponential generating functions, equivalence-class EGF identities, 25-pair
EGF partition, and verified initial terms ($2n = 8, 10, 12, 14, 16$) for all 6 length-4
prefix-and-suffix classes in Section 4 (`main.tex:554-775`) of Ran Pan and Jeffrey Remmel,
*"Counting alternating permutations with restricted prefix and suffix"* (`arXiv:2502.10727`),
under standard Lean axioms.

## Main declarations

* `prefixSuffixEGF`, `prefixSuffixEGF_def`, `coeff_prefixSuffixEGF`: formal exponential generating
  series `∑_{n ≥ 4} |A^P_Q(2n)| x^{2n} / (2n)!`.
* `prefixSuffixEGF_class_1324_1324`, `prefixSuffixEGF_class_1423_1423`,
  `prefixSuffixEGF_class_2413_2413`, `prefixSuffixEGF_class_3412_1324`,
  `prefixSuffixEGF_class_3412_2413`: EGF equalities across the 5 multi-pair equivalence classes.
* `coeff_sum_prefixSuffixEGF_four`: 25-pair EGF sum `∑_{P, Q ∈ A_4} f^P_Q(x) = sec x` (`k ≥ 8`).
* `coeff_prefixSuffixEGF_pat1324_pat1324`, `coeff_prefixSuffixEGF_pat1423_pat1423`,
  `coeff_prefixSuffixEGF_pat2413_pat2413`, `coeff_prefixSuffixEGF_pat3412_pat1324`,
  `coeff_prefixSuffixEGF_pat3412_pat2413`, `coeff_prefixSuffixEGF_pat3412_pat3412`:
  closed-form EGF coefficient identities at degrees `k ≥ 8`.
* `card_prefixSuffixAltSet_pat1324_pat1324_initial`,
  `card_prefixSuffixAltSet_pat1423_pat1423_initial`,
  `card_prefixSuffixAltSet_pat2413_pat2413_initial`,
  `card_prefixSuffixAltSet_pat3412_pat1324_initial`,
  `card_prefixSuffixAltSet_pat3412_pat2413_initial`,
  `card_prefixSuffixAltSet_pat3412_pat3412_initial`:
  verified initial values at `2n = 8, 10, 12, 14, 16`.
-/

public section

namespace Papers.arxiv_2502_10727

open Equiv PowerSeries PaperLib PaperLib.PowerSeries

/-! ### Exponential generating series and class equalities -/

/-- The exponential generating series `∑_{n ≥ 4} |A^P_Q(2n)| x^{2n} / (2n)!` (supported on even
degrees `≥ 8` whenever `Q ∈ upDownPerms 4`). -/
noncomputable def prefixSuffixEGF (P Q : Perm (Fin 4)) : PowerSeries ℝ :=
  egf fun k ↦ if 8 ≤ k then ((prefixSuffixAltSet P Q k).card : ℝ) else 0

theorem prefixSuffixEGF_def (P Q : Perm (Fin 4)) :
    prefixSuffixEGF P Q =
      egf fun k ↦ if 8 ≤ k then ((prefixSuffixAltSet P Q k).card : ℝ) else 0 := by rfl

@[simp]
theorem coeff_prefixSuffixEGF (P Q : Perm (Fin 4)) (k : ℕ) :
    coeff k (prefixSuffixEGF P Q) =
      (if 8 ≤ k then ((prefixSuffixAltSet P Q k).card : ℝ) else 0) / (Nat.factorial k : ℝ) := by
  rw [prefixSuffixEGF_def, coeff_egf]; simp [div_eq_inv_mul]

private lemma prefixSuffixEGF_eq_of_even_eq {P Q P' Q' : Perm (Fin 4)}
    (hQ : Q ∈ Perm.upDownPerms 4) (hQ' : Q' ∈ Perm.upDownPerms 4)
    (heven : ∀ n, 4 ≤ n →
      (prefixSuffixAltSet P Q (2 * n)).card = (prefixSuffixAltSet P' Q' (2 * n)).card) :
    prefixSuffixEGF P Q = prefixSuffixEGF P' Q' := by
  ext k; rw [coeff_prefixSuffixEGF, coeff_prefixSuffixEGF]
  by_cases hk : 8 ≤ k
  · simp only [hk, ↓reduceIte]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show m + m = 2 * m by omega, heven m (by omega)]
    · rw [prefixSuffixAltSet_four_of_odd ⟨m, rfl⟩ P hQ,
        prefixSuffixAltSet_four_of_odd ⟨m, rfl⟩ P' hQ']
  · simp only [hk, ↓reduceIte]

/-- EGF equalities for the 4-pair equivalence class of `(pat1324, pat1324)` (`main.tex:588`). -/
theorem prefixSuffixEGF_class_1324_1324 :
    prefixSuffixEGF pat1324 pat1423 = prefixSuffixEGF pat1324 pat1324 ∧
    prefixSuffixEGF pat2314 pat1324 = prefixSuffixEGF pat1324 pat1324 ∧
    prefixSuffixEGF pat2314 pat1423 = prefixSuffixEGF pat1324 pat1324 :=
  ⟨prefixSuffixEGF_eq_of_even_eq pat1423_mem_upDownPerms pat1324_mem_upDownPerms
      fun _ hn ↦ (card_prefixSuffixAltSet_class_1324_1324 hn).1,
    prefixSuffixEGF_eq_of_even_eq pat1324_mem_upDownPerms pat1324_mem_upDownPerms
      fun _ hn ↦ (card_prefixSuffixAltSet_class_1324_1324 hn).2.1,
    prefixSuffixEGF_eq_of_even_eq pat1423_mem_upDownPerms pat1324_mem_upDownPerms
      fun _ hn ↦ (card_prefixSuffixAltSet_class_1324_1324 hn).2.2⟩

/-- EGF equalities for the 8-pair equivalence class of `(pat1423, pat1423)` (`main.tex:626-627`). -/
theorem prefixSuffixEGF_class_1423_1423 :
    prefixSuffixEGF pat1423 pat1324 = prefixSuffixEGF pat1423 pat1423 ∧
    prefixSuffixEGF pat2413 pat1423 = prefixSuffixEGF pat1423 pat1423 ∧
    prefixSuffixEGF pat2413 pat1324 = prefixSuffixEGF pat1423 pat1423 ∧
    prefixSuffixEGF pat2314 pat2314 = prefixSuffixEGF pat1423 pat1423 ∧
    prefixSuffixEGF pat1324 pat2314 = prefixSuffixEGF pat1423 pat1423 ∧
    prefixSuffixEGF pat1324 pat2413 = prefixSuffixEGF pat1423 pat1423 ∧
    prefixSuffixEGF pat2314 pat2413 = prefixSuffixEGF pat1423 pat1423 :=
  ⟨prefixSuffixEGF_eq_of_even_eq pat1324_mem_upDownPerms pat1423_mem_upDownPerms
      fun _ hn ↦ (card_prefixSuffixAltSet_class_1423_1423 hn).1,
    prefixSuffixEGF_eq_of_even_eq pat1423_mem_upDownPerms pat1423_mem_upDownPerms
      fun _ hn ↦ (card_prefixSuffixAltSet_class_1423_1423 hn).2.1,
    prefixSuffixEGF_eq_of_even_eq pat1324_mem_upDownPerms pat1423_mem_upDownPerms
      fun _ hn ↦ (card_prefixSuffixAltSet_class_1423_1423 hn).2.2.1,
    prefixSuffixEGF_eq_of_even_eq pat2314_mem_upDownPerms pat1423_mem_upDownPerms
      fun _ hn ↦ (card_prefixSuffixAltSet_class_1423_1423 hn).2.2.2.1,
    prefixSuffixEGF_eq_of_even_eq pat2314_mem_upDownPerms pat1423_mem_upDownPerms
      fun _ hn ↦ (card_prefixSuffixAltSet_class_1423_1423 hn).2.2.2.2.1,
    prefixSuffixEGF_eq_of_even_eq pat2413_mem_upDownPerms pat1423_mem_upDownPerms
      fun _ hn ↦ (card_prefixSuffixAltSet_class_1423_1423 hn).2.2.2.2.2.1,
    prefixSuffixEGF_eq_of_even_eq pat2413_mem_upDownPerms pat1423_mem_upDownPerms
      fun _ hn ↦ (card_prefixSuffixAltSet_class_1423_1423 hn).2.2.2.2.2.2⟩

/-- EGF equalities for the 4-pair equivalence class of `(pat2413, pat2413)` (`main.tex:676`). -/
theorem prefixSuffixEGF_class_2413_2413 :
    prefixSuffixEGF pat1423 pat2413 = prefixSuffixEGF pat2413 pat2413 ∧
    prefixSuffixEGF pat1423 pat2314 = prefixSuffixEGF pat2413 pat2413 ∧
    prefixSuffixEGF pat2413 pat2314 = prefixSuffixEGF pat2413 pat2413 :=
  ⟨prefixSuffixEGF_eq_of_even_eq pat2413_mem_upDownPerms pat2413_mem_upDownPerms
      fun _ hn ↦ (card_prefixSuffixAltSet_class_2413_2413 hn).1,
    prefixSuffixEGF_eq_of_even_eq pat2314_mem_upDownPerms pat2413_mem_upDownPerms
      fun _ hn ↦ (card_prefixSuffixAltSet_class_2413_2413 hn).2.1,
    prefixSuffixEGF_eq_of_even_eq pat2314_mem_upDownPerms pat2413_mem_upDownPerms
      fun _ hn ↦ (card_prefixSuffixAltSet_class_2413_2413 hn).2.2⟩

/-- EGF equalities for the 4-pair equivalence class of `(pat3412, pat1324)` (`main.tex:719`). -/
theorem prefixSuffixEGF_class_3412_1324 :
    prefixSuffixEGF pat3412 pat1423 = prefixSuffixEGF pat3412 pat1324 ∧
    prefixSuffixEGF pat1324 pat3412 = prefixSuffixEGF pat3412 pat1324 ∧
    prefixSuffixEGF pat2314 pat3412 = prefixSuffixEGF pat3412 pat1324 :=
  ⟨prefixSuffixEGF_eq_of_even_eq pat1423_mem_upDownPerms pat1324_mem_upDownPerms
      fun _ hn ↦ (card_prefixSuffixAltSet_class_3412_1324 hn).1,
    prefixSuffixEGF_eq_of_even_eq pat3412_mem_upDownPerms pat1324_mem_upDownPerms
      fun _ hn ↦ (card_prefixSuffixAltSet_class_3412_1324 hn).2.1,
    prefixSuffixEGF_eq_of_even_eq pat3412_mem_upDownPerms pat1324_mem_upDownPerms
      fun _ hn ↦ (card_prefixSuffixAltSet_class_3412_1324 hn).2.2⟩

/-- EGF equalities for the 4-pair equivalence class of `(pat3412, pat2413)` (`main.tex:754`). -/
theorem prefixSuffixEGF_class_3412_2413 :
    prefixSuffixEGF pat3412 pat2314 = prefixSuffixEGF pat3412 pat2413 ∧
    prefixSuffixEGF pat1423 pat3412 = prefixSuffixEGF pat3412 pat2413 ∧
    prefixSuffixEGF pat2413 pat3412 = prefixSuffixEGF pat3412 pat2413 :=
  ⟨prefixSuffixEGF_eq_of_even_eq pat2314_mem_upDownPerms pat2413_mem_upDownPerms
      fun _ hn ↦ (card_prefixSuffixAltSet_class_3412_2413 hn).1,
    prefixSuffixEGF_eq_of_even_eq pat3412_mem_upDownPerms pat2413_mem_upDownPerms
      fun _ hn ↦ (card_prefixSuffixAltSet_class_3412_2413 hn).2.1,
    prefixSuffixEGF_eq_of_even_eq pat3412_mem_upDownPerms pat2413_mem_upDownPerms
      fun _ hn ↦ (card_prefixSuffixAltSet_class_3412_2413 hn).2.2⟩

/-! ### Formal `sec`/`tan` power-series identities and closed-form EGFs -/

private noncomputable def secSeries : PowerSeries ℝ :=
  PowerSeries.mk fun k ↦ if Even k then (Nat.eulerZigzag k : ℝ) / (Nat.factorial k : ℝ) else 0

private noncomputable def tanSeries : PowerSeries ℝ :=
  PowerSeries.mk fun k ↦ if Even k then 0 else (Nat.eulerZigzag k : ℝ) / (Nat.factorial k : ℝ)

private noncomputable def P5 (a4 a2 a0 b3 b1 : ℝ) : PowerSeries ℝ :=
  C a4 * X ^ 4 + C a2 * X ^ 2 + C a0 + (C b3 * X ^ 3 + C b1 * X) * sin ℝ

@[simp]
private lemma coeff_secSeries (k : ℕ) : coeff k secSeries =
    if Even k then (Nat.eulerZigzag k : ℝ) / (Nat.factorial k : ℝ) else 0 := coeff_mk _ _

@[simp]
private lemma coeff_tanSeries (k : ℕ) : coeff k tanSeries =
    if Even k then 0 else (Nat.eulerZigzag k : ℝ) / (Nat.factorial k : ℝ) := coeff_mk _ _

private lemma coeff_cos_real (k : ℕ) : coeff k (cos ℝ) =
    if Even k then (-1 : ℝ) ^ (k / 2) / (Nat.factorial k : ℝ) else 0 := by
  rw [cos, coeff_mk]; split_ifs <;> simp

private lemma coeff_sin_real (k : ℕ) : coeff k (sin ℝ) =
    if Even k then 0 else (-1 : ℝ) ^ (k / 2) / (Nat.factorial k : ℝ) := by
  rw [sin, coeff_mk]; split_ifs <;> simp

private lemma secSeries_add_tanSeries : secSeries + tanSeries = eulerZigzagSeries ℝ := by
  ext k; rw [map_add, coeff_secSeries, coeff_tanSeries, coeff_eulerZigzagSeries]
  split_ifs <;> simp

private lemma coeff_mul_zero_of_parity {A B : PowerSeries ℝ} {k : ℕ}
    (h : ∀ p ∈ Finset.antidiagonal k, coeff p.1 A = 0 ∨ coeff p.2 B = 0) :
    coeff k (A * B) = 0 := by
  rw [coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
  rcases h p hp with h1 | h2
  · simp [h1]
  · simp [h2]

private lemma coeff_mul_zero_even {A B : PowerSeries ℝ} {m : ℕ}
    (hA : ∀ r, ¬ Even r → coeff r A = 0) (hB : ∀ r, Even r → coeff r B = 0) :
    coeff (2 * m) (A * B) = 0 :=
  coeff_mul_zero_of_parity fun p hp ↦ by
    by_cases h1 : Even p.1
    · right
      exact hB p.2 ((Nat.even_add.mp ((Finset.mem_antidiagonal.mp hp).symm ▸ even_two_mul m)).mp h1)
    · left; exact hA p.1 h1

private lemma coeff_mul_zero_odd {A B : PowerSeries ℝ} {k : ℕ} (hk : ¬ Even k)
    (hA : ∀ r, ¬ Even r → coeff r A = 0) (hB : ∀ r, ¬ Even r → coeff r B = 0) :
    coeff k (A * B) = 0 :=
  coeff_mul_zero_of_parity fun p hp ↦ by
    by_cases h1 : Even p.1
    · right; exact hB p.2 fun h2 ↦ hk ((Finset.mem_antidiagonal.mp hp) ▸ h1.add h2)
    · left; exact hA p.1 h1

private lemma coeff_mul_zero_odd_alt {A B : PowerSeries ℝ} {k : ℕ} (hk : ¬ Even k)
    (hA : ∀ r, Even r → coeff r A = 0) (hB : ∀ r, Even r → coeff r B = 0) :
    coeff k (A * B) = 0 :=
  coeff_mul_zero_of_parity fun p hp ↦ by
    by_cases h1 : Even p.1
    · left; exact hA p.1 h1
    · right; have hodd : ¬ Even (p.1 + p.2) := (Finset.mem_antidiagonal.mp hp).symm ▸ hk
      rw [Nat.even_add] at hodd; exact hB p.2 (by tauto)

private lemma cos_mul_secSeries : cos ℝ * secSeries = 1 := by
  have h := cos_mul_eulerZigzagSeries ℝ
  rw [← secSeries_add_tanSeries, mul_add] at h; ext k
  have hk := congrArg (coeff k) h; rw [map_add, map_add, coeff_one, coeff_sin_real] at hk
  by_cases he : Even k
  · rcases he with ⟨m, rfl⟩
    have htan : coeff (m + m) (cos ℝ * tanSeries) = 0 := by
      rw [show m + m = 2 * m by omega]
      exact coeff_mul_zero_even (fun r hr ↦ by simp [coeff_cos_real, hr])
        (fun r hr ↦ by simp [coeff_tanSeries, hr])
    have hm : Even (m + m) := ⟨m, rfl⟩
    simp only [htan, add_zero, hm, ↓reduceIte] at hk
    rwa [coeff_one]
  · rw [coeff_one, ite_eq_right_iff.mpr fun h0 ↦ absurd (by rw [h0]; exact Even.zero) he]
    exact coeff_mul_zero_odd he (fun r hr ↦ by simp [coeff_cos_real, hr])
      (fun r hr ↦ by simp [coeff_secSeries, hr])

private lemma sin_mul_secSeries : sin ℝ * secSeries = tanSeries := by
  have htan : cos ℝ * tanSeries = sin ℝ := by
    have h := cos_mul_eulerZigzagSeries ℝ
    rw [← secSeries_add_tanSeries, mul_add, cos_mul_secSeries] at h; exact add_left_cancel h
  have h := congrArg (· * secSeries) htan.symm
  rwa [mul_assoc, mul_comm tanSeries secSeries, ← mul_assoc, cos_mul_secSeries, one_mul] at h

private lemma secSeries_eq_inv_cos : secSeries = Ring.inverse (cos ℝ) := by
  have hunit : IsUnit (cos ℝ) := isUnit_iff_constantCoeff.mpr (by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_cos_real]; simp)
  rw [← one_mul (Ring.inverse (cos ℝ)), ← cos_mul_secSeries, mul_comm (cos ℝ) secSeries,
    mul_assoc, Ring.mul_inverse_cancel _ hunit, mul_one]

/-- 25-pair EGF partition identity (`main.tex:765`): for `k ≥ 8`,
`coeff k (∑_{P, Q ∈ A_4} f^P_Q) = coeff k (sec X)`. -/
theorem coeff_sum_prefixSuffixEGF_four {k : ℕ} (hk : 8 ≤ k) :
    coeff k (∑ P ∈ Perm.upDownPerms 4, ∑ Q ∈ Perm.upDownPerms 4, prefixSuffixEGF P Q) =
      coeff k (Ring.inverse (cos ℝ)) := by
  rw [← secSeries_eq_inv_cos]
  simp only [map_sum, coeff_prefixSuffixEGF, hk, ↓reduceIte, ← Finset.sum_div, ← Nat.cast_sum]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by omega, sum_card_prefixSuffixAltSet_four (by omega : 2 ≤ m),
      coeff_secSeries]
    simp
  · have hzero : ∑ P ∈ Perm.upDownPerms 4, ∑ Q ∈ Perm.upDownPerms 4,
        (prefixSuffixAltSet P Q (2 * m + 1)).card = 0 :=
      Finset.sum_eq_zero fun P _ ↦ Finset.sum_eq_zero fun Q hQ ↦ by
        rw [prefixSuffixAltSet_four_of_odd ⟨m, rfl⟩ P hQ, Finset.card_empty]
    rw [hzero, Nat.cast_zero, zero_div, coeff_secSeries]
    simp

private lemma smul_P5 (r a4 a2 a0 b3 b1 : ℝ) :
    r • P5 a4 a2 a0 b3 b1 = P5 (r * a4) (r * a2) (r * a0) (r * b3) (r * b1) := by
  simp only [P5, smul_eq_C_mul, map_mul]; ring

private lemma P5_sub (a4 a2 a0 b3 b1 a4' a2' a0' b3' b1' : ℝ) :
    P5 a4 a2 a0 b3 b1 - P5 a4' a2' a0' b3' b1' =
      P5 (a4 - a4') (a2 - a2') (a0 - a0') (b3 - b3') (b1 - b1') := by
  simp only [P5, map_sub]; ring

private lemma coeff_odd_P5 {a4 a2 a0 b3 b1 : ℝ} {r : ℕ} (hr : ¬ Even r) :
    coeff r (P5 a4 a2 a0 b3 b1) = 0 := by
  have hsin : coeff r ((C b3 * X ^ 3 + C b1 * X) * sin ℝ) = 0 :=
    coeff_mul_zero_odd_alt hr
      (fun s hs ↦ by
        have h3 : s ≠ 3 := fun h ↦ absurd (h ▸ hs) (by decide)
        have h1 : s ≠ 1 := fun h ↦ Nat.not_even_one (h ▸ hs)
        simp [map_add, coeff_C_mul, coeff_X_pow, coeff_X, h3, h1])
      (fun s hs ↦ by simp [coeff_sin_real, hs])
  have h4 : r ≠ 4 := fun h ↦ hr (h ▸ ⟨2, rfl⟩)
  have h2 : r ≠ 2 := fun h ↦ hr (h ▸ ⟨1, rfl⟩)
  have h0 : r ≠ 0 := fun h ↦ hr (h ▸ Even.zero)
  simp [P5, hsin, h4, h2, h0, coeff_C]

private lemma stepA_P5 (a2 a0 b1 : ℝ) :
    (C (1 / 2 : ℝ) * X ^ 2 - 1) * ((C a2 * X ^ 2 + C a0) * secSeries + (C b1 * X) * tanSeries) =
      P5 ((1 / 2) * a2) ((1 / 2) * a0 - a2) (-a0) ((1 / 2) * b1) (-b1) * secSeries := by
  rw [← sin_mul_secSeries]; simp only [P5, map_sub, map_neg, map_mul]; ring

private lemma stepB_P5 (a2 a0 b1 : ℝ) :
    X ^ 2 * ((C a2 * X ^ 2 + C a0) * secSeries + (C b1 * X) * tanSeries) -
      X * ((C a2 * X ^ 2 + C a0) * tanSeries + (C b1 * X) * secSeries) -
      C 3 * (P5 ((1 / 2) * a2) ((1 / 2) * a0 - a2) (-a0) ((1 / 2) * b1) (-b1) * secSeries) =
      P5 (-((1 / 2) * a2)) (3 * a2 - (1 / 2) * a0 - b1) (3 * a0)
        (-a2 - (1 / 2) * b1) (3 * b1 - a0) * secSeries := by
  rw [← sin_mul_secSeries]; simp only [P5, map_sub, map_neg, map_mul, map_ofNat]
  have hhalf : C (1 / 2 : ℝ) + C (1 / 2 : ℝ) = 1 := by rw [← map_add]; norm_num
  linear_combination -(C a2 * X ^ 4 + C a0 * X ^ 2 + C b1 * X ^ 3 * sin ℝ) * secSeries * hhalf

private lemma factorial_succ_cast (k : ℕ) :
    (Nat.factorial (k + 1) : ℝ) = (k + 1 : ℝ) * (Nat.factorial k : ℝ) := by
  rw [Nat.factorial_succ]; push_cast; ring

private lemma choose_two_cast (k : ℕ) (hk : 1 ≤ k) :
    (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  have h2 : (2 : ℝ) * (k.choose 2 : ℝ) = (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by
    have h := Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
    rw [← Nat.choose_two_right] at h; exact_mod_cast h
  rw [Nat.cast_sub hk, Nat.cast_one] at h2; linarith

private lemma coeff_split_even_odd {a : ℕ → ℕ} {c2 c1 c0 : ℝ}
    (hmain : ∀ k, 4 ≤ k → (a k : ℝ) / (Nat.factorial k : ℝ) =
      coeff k (((C c2 * X ^ 2 + C c0) + C c1 * X) * eulerZigzagSeries ℝ)) :
    (∀ m, 2 ≤ m → (a (2 * m) : ℝ) / (Nat.factorial (2 * m) : ℝ) =
      coeff (2 * m) ((C c2 * X ^ 2 + C c0) * secSeries + (C c1 * X) * tanSeries)) ∧
    (∀ m, 2 ≤ m → (a (2 * m + 1) : ℝ) / (Nat.factorial (2 * m + 1) : ℝ) =
      coeff (2 * m + 1) ((C c2 * X ^ 2 + C c0) * tanSeries + (C c1 * X) * secSeries)) := by
  have hA (k : ℕ) (hk : ¬ Even k) : coeff k (C c2 * X ^ 2 + C c0) = 0 := by
    simpa [P5] using coeff_odd_P5 (a4 := 0) (a2 := c2) (a0 := c0) (b3 := 0) (b1 := 0) hk
  have hB (k : ℕ) (hk : Even k) : coeff k (C c1 * X) = 0 := by
    rw [coeff_C_mul, coeff_X]; simp [show k ≠ 1 from fun h ↦ Nat.not_even_one (h ▸ hk)]
  let A : PowerSeries ℝ := C c2 * X ^ 2 + C c0
  let B : PowerSeries ℝ := C c1 * X
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · rw [hmain (2 * m) (by omega), ← secSeries_add_tanSeries]
    change coeff (2 * m) ((A + B) * (secSeries + tanSeries)) =
      coeff (2 * m) (A * secSeries + B * tanSeries)
    rw [show (A + B) * (secSeries + tanSeries) =
      A * secSeries + B * tanSeries + A * tanSeries + B * secSeries by ring, map_add, map_add,
      coeff_mul_zero_even hA (fun r hr ↦ by simp [coeff_tanSeries, hr]),
      coeff_mul_zero_of_parity fun p hp ↦ by
        by_cases he : Even p.1
        · left; exact hB p.1 he
        · right
          have h2 : ¬ Even p.2 := fun h2 ↦
            he ((Nat.even_add.mp ((Finset.mem_antidiagonal.mp hp).symm ▸ even_two_mul m)).mpr h2)
          simp [coeff_secSeries, h2],
      add_zero, add_zero]
  · rw [hmain (2 * m + 1) (by omega), ← secSeries_add_tanSeries]
    change coeff (2 * m + 1) ((A + B) * (secSeries + tanSeries)) =
      coeff (2 * m + 1) (A * tanSeries + B * secSeries)
    rw [show (A + B) * (secSeries + tanSeries) =
      A * tanSeries + B * secSeries + A * secSeries + B * tanSeries by ring, map_add, map_add,
      coeff_mul_zero_odd (Nat.not_even_two_mul_add_one m) hA
        (fun r hr ↦ by simp [coeff_secSeries, hr]),
      coeff_mul_zero_odd_alt (Nat.not_even_two_mul_add_one m) hB
        (fun r hr ↦ by simp [coeff_tanSeries, hr]), add_zero, add_zero]

private lemma coeff_egf_div_fact (f : ℕ → ℕ) (k : ℕ) :
    coeff k (egf fun m ↦ (f m : ℝ)) = (f k : ℝ) / (Nat.factorial k : ℝ) := by
  rw [coeff_egf]; simp [div_eq_inv_mul]

private lemma coeff_pat1324_even :
    ∀ m, 2 ≤ m → ((prefixAltSet pat1324 (2 * m)).card : ℝ) / (Nat.factorial (2 * m) : ℝ) =
      coeff (2 * m) ((C (1 / 2 : ℝ) * X ^ 2 + C (-1 : ℝ)) * secSeries + (C 0 * X) * tanSeries) :=
  (coeff_split_even_odd (a := fun k ↦ (prefixAltSet pat1324 k).card) (c2 := 1 / 2) (c1 := 0)
    (c0 := -1) fun k hk ↦ by
      rw [← coeff_egf_div_fact (fun m ↦ (prefixAltSet pat1324 m).card) k,
        coeff_egf_prefixAltSet_pat1324 hk]
      congr 1; simp only [smul_eq_C_mul, map_zero, map_neg, map_one]; ring_nf
      rw [show (2 : PowerSeries ℝ) = C 2 from (map_ofNat C 2).symm]
      have h : C (1 / 2 : ℝ) * C (2 : ℝ) = 1 := by rw [← map_mul]; norm_num
      linear_combination -(eulerZigzagSeries ℝ) * h).1

private lemma coeff_pat1423_pair :
    (∀ m, 2 ≤ m → ((prefixAltSet pat1423 (2 * m)).card : ℝ) / (Nat.factorial (2 * m) : ℝ) =
      coeff (2 * m) ((C (-1 / 2 : ℝ) * X ^ 2 + C 3) * secSeries + (C (-1 : ℝ) * X) * tanSeries)) ∧
    (∀ m, 2 ≤ m → ((prefixAltSet pat1423 (2 * m + 1)).card : ℝ) /
      (Nat.factorial (2 * m + 1) : ℝ) = coeff (2 * m + 1)
        ((C (-1 / 2 : ℝ) * X ^ 2 + C 3) * tanSeries + (C (-1 : ℝ) * X) * secSeries)) :=
  coeff_split_even_odd (a := fun k ↦ (prefixAltSet pat1423 k).card) (c2 := -1 / 2) (c1 := -1)
    (c0 := 3) fun k hk ↦ by
      rw [← coeff_egf_div_fact (fun m ↦ (prefixAltSet pat1423 m).card) k,
        coeff_egf_prefixAltSet_pat1423 hk]
      congr 1
      have h1 : (1 / 2 : ℝ) • (-X ^ 2 - 2 * X + 6 : PowerSeries ℝ) =
          (C (-1 / 2 : ℝ) * X ^ 2 + C 3) + C (-1 : ℝ) * X := by
        rw [smul_eq_C_mul, show (2 : PowerSeries ℝ) = C 2 from (map_ofNat C 2).symm,
          show (6 : PowerSeries ℝ) = C 6 from (map_ofNat C 6).symm]
        have ha : C (1 / 2 : ℝ) * C (2 : ℝ) = 1 := by rw [← map_mul]; norm_num
        have hb : C (1 / 2 : ℝ) * C (6 : ℝ) = C 3 := by rw [← map_mul]; norm_num
        have hc : C (-1 / 2 : ℝ) = -C (1 / 2 : ℝ) := by rw [← map_neg]; norm_num
        have hd : C (-1 : ℝ) = -1 := by rw [map_neg, map_one]
        rw [hc, hd]; linear_combination -X * ha + hb
      rw [h1]

private lemma coeff_pat3412_pair :
    (∀ m, 2 ≤ m → ((prefixAltSet pat3412 (2 * m)).card : ℝ) / (Nat.factorial (2 * m) : ℝ) =
      coeff (2 * m) ((C (0 : ℝ) * X ^ 2 + C (-3 : ℝ)) * secSeries + (C 2 * X) * tanSeries)) ∧
    (∀ m, 2 ≤ m → ((prefixAltSet pat3412 (2 * m + 1)).card : ℝ) /
      (Nat.factorial (2 * m + 1) : ℝ) = coeff (2 * m + 1)
        ((C (0 : ℝ) * X ^ 2 + C (-3 : ℝ)) * tanSeries + (C 2 * X) * secSeries)) :=
  coeff_split_even_odd (a := fun k ↦ (prefixAltSet pat3412 k).card) (c2 := 0) (c1 := 2)
    (c0 := -3) fun k hk ↦ by
      rw [← coeff_egf_div_fact (fun m ↦ (prefixAltSet pat3412 m).card) k,
        coeff_egf_prefixAltSet_pat3412 hk]
      congr 1; simp only [map_zero, map_neg, map_ofNat]; ring

private lemma egf_from_P5 {P Q : Perm (Fin 4)} {N : PowerSeries ℝ} {a4 a2 a0 b3 b1 : ℝ}
    (hQ : Q ∈ Perm.upDownPerms 4)
    (heven : ∀ m, 4 ≤ m → ((prefixSuffixAltSet P Q (2 * m)).card : ℝ) /
      (Nat.factorial (2 * m) : ℝ) = coeff (2 * m) (P5 a4 a2 a0 b3 b1 * secSeries))
    (hN : N = P5 a4 a2 a0 b3 b1) :
    ∀ k, 8 ≤ k → coeff k (prefixSuffixEGF P Q) = coeff k (N * Ring.inverse (cos ℝ)) := by
  intro k hk
  rw [hN, ← secSeries_eq_inv_cos, coeff_prefixSuffixEGF, ite_eq_left_iff.mpr fun h ↦ absurd hk h]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by omega]; exact heven m (by omega)
  · rw [prefixSuffixAltSet_four_of_odd ⟨m, rfl⟩ P hQ, Finset.card_empty, Nat.cast_zero, zero_div]
    exact (coeff_mul_zero_odd (Nat.not_even_two_mul_add_one m)
      (fun _ hr ↦ coeff_odd_P5 hr) (fun _ hr ↦ by simp [coeff_secSeries, hr])).symm

private lemma factorial_two_add_eight_cast (n : ℕ) :
    (Nat.factorial (2 * n + 8) : ℝ) =
      (2 * n + 8 : ℝ) * (2 * n + 7 : ℝ) * (Nat.factorial (2 * n + 6) : ℝ) ∧
    (Nat.factorial (2 * n + 8) : ℝ) = (2 * n + 8 : ℝ) * (Nat.factorial (2 * n + 7) : ℝ) ∧
    (Nat.factorial (2 * n + 7) : ℝ) = (2 * n + 7 : ℝ) * (Nat.factorial (2 * n + 6) : ℝ) := by
  have h8 : (Nat.factorial (2 * n + 8) : ℝ) =
      (2 * n + 8 : ℝ) * (Nat.factorial (2 * n + 7) : ℝ) := by
    have h := factorial_succ_cast (2 * n + 7)
    rwa [show 2 * n + 7 + 1 = 2 * n + 8 by omega,
      show ((2 * n + 7 : ℕ) : ℝ) + 1 = 2 * (n : ℝ) + 8 by push_cast; ring] at h
  have h7 : (Nat.factorial (2 * n + 7) : ℝ) =
      (2 * n + 7 : ℝ) * (Nat.factorial (2 * n + 6) : ℝ) := by
    have h := factorial_succ_cast (2 * n + 6)
    rwa [show 2 * n + 6 + 1 = 2 * n + 7 by omega,
      show ((2 * n + 6 : ℕ) : ℝ) + 1 = 2 * (n : ℝ) + 7 by push_cast; ring] at h
  exact ⟨by rw [h8, h7, mul_assoc], h8, h7⟩

private lemma egf_stepA (a b : ℕ → ℕ) {a2 a0 b1 : ℝ}
    (hrel : ∀ n, a (2 * n + 8) + b (2 * n + 8) = (2 * n + 8).choose 2 * b (2 * n + 6))
    (hb : ∀ m, 2 ≤ m → (b (2 * m) : ℝ) / (Nat.factorial (2 * m) : ℝ) =
      coeff (2 * m) ((C a2 * X ^ 2 + C a0) * secSeries + (C b1 * X) * tanSeries)) :
    ∀ m, 4 ≤ m → (a (2 * m) : ℝ) / (Nat.factorial (2 * m) : ℝ) =
      coeff (2 * m)
        (P5 ((1 / 2) * a2) ((1 / 2) * a0 - a2) (-a0) ((1 / 2) * b1) (-b1) * secSeries) := by
  intro m hm; obtain ⟨n, rfl⟩ : ∃ n, m = n + 4 := ⟨m - 4, by omega⟩
  rw [← stepA_P5, sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul,
    show 2 * (n + 4) = 2 * (n + 3) + 2 by omega, coeff_X_pow_mul,
    show 2 * (n + 3) + 2 = 2 * (n + 4) by omega, ← hb (n + 3) (by omega), ← hb (n + 4) (by omega)]
  have h1 : (a (2 * n + 8) : ℝ) + (b (2 * n + 8) : ℝ) =
      ((2 * n + 8).choose 2 : ℝ) * (b (2 * n + 6) : ℝ) := by exact_mod_cast hrel n
  have hch : ((2 * n + 8).choose 2 : ℝ) = (2 * n + 8 : ℝ) * (2 * n + 7 : ℝ) / 2 := by
    have := choose_two_cast (2 * n + 8) (by omega); push_cast at this; linarith
  rw [show 2 * (n + 4) = 2 * n + 8 by omega, show 2 * (n + 3) = 2 * n + 6 by omega,
    (factorial_two_add_eight_cast n).1]
  have hf : (Nat.factorial (2 * n + 6) : ℝ) ≠ 0 := by positivity
  have h8 : (2 * n + 8 : ℝ) ≠ 0 := by positivity
  have h7 : (2 * n + 7 : ℝ) ≠ 0 := by positivity
  rw [hch] at h1
  have ha : (a (2 * n + 8) : ℝ) =
      (2 * n + 8 : ℝ) * (2 * n + 7 : ℝ) / 2 * (b (2 * n + 6) : ℝ) - (b (2 * n + 8) : ℝ) := by
    linarith
  rw [ha]; field_simp

private lemma egf_stepB (a b c : ℕ → ℕ) {a2 a0 b1 : ℝ}
    (hrel : ∀ n, a (2 * n + 8) + (2 * n + 8) * b (2 * n + 7) + 3 * c (2 * n + 8) =
      (2 * n + 8) * (2 * n + 7) * b (2 * n + 6))
    (hbe : ∀ m, 2 ≤ m → (b (2 * m) : ℝ) / (Nat.factorial (2 * m) : ℝ) =
      coeff (2 * m) ((C a2 * X ^ 2 + C a0) * secSeries + (C b1 * X) * tanSeries))
    (hbo : ∀ m, 2 ≤ m → (b (2 * m + 1) : ℝ) / (Nat.factorial (2 * m + 1) : ℝ) =
      coeff (2 * m + 1) ((C a2 * X ^ 2 + C a0) * tanSeries + (C b1 * X) * secSeries))
    (hc : ∀ m, 4 ≤ m → (c (2 * m) : ℝ) / (Nat.factorial (2 * m) : ℝ) =
      coeff (2 * m)
        (P5 ((1 / 2) * a2) ((1 / 2) * a0 - a2) (-a0) ((1 / 2) * b1) (-b1) * secSeries)) :
    ∀ m, 4 ≤ m → (a (2 * m) : ℝ) / (Nat.factorial (2 * m) : ℝ) =
      coeff (2 * m) (P5 (-((1 / 2) * a2)) (3 * a2 - (1 / 2) * a0 - b1) (3 * a0)
        (-a2 - (1 / 2) * b1) (3 * b1 - a0) * secSeries) := by
  intro m hm; obtain ⟨n, rfl⟩ : ∃ n, m = n + 4 := ⟨m - 4, by omega⟩
  rw [← stepB_P5, map_sub, map_sub, coeff_C_mul,
    show 2 * (n + 4) = 2 * (n + 3) + 2 by omega, coeff_X_pow_mul,
    show 2 * (n + 3) + 2 = (2 * (n + 3) + 1) + 1 by omega,
    show coeff (2 * (n + 3) + 1 + 1) (X * _) = coeff (2 * (n + 3) + 1) _ from by
      simpa only [pow_one] using coeff_X_pow_mul _ 1 (2 * (n + 3) + 1),
    show 2 * (n + 3) + 1 + 1 = 2 * (n + 4) by omega,
    ← hbe (n + 3) (by omega), ← hbo (n + 3) (by omega), ← hc (n + 4) (by omega)]
  have h1 : (a (2 * n + 8) : ℝ) + (2 * n + 8 : ℝ) * (b (2 * n + 7) : ℝ) +
      3 * (c (2 * n + 8) : ℝ) = (2 * n + 8 : ℝ) * (2 * n + 7 : ℝ) * (b (2 * n + 6) : ℝ) := by
    exact_mod_cast hrel n
  rcases factorial_two_add_eight_cast n with ⟨_, hfac1, hfac2⟩
  rw [show 2 * (n + 4) = 2 * n + 8 by omega, show 2 * (n + 3) + 1 = 2 * n + 7 by omega,
    show 2 * (n + 3) = 2 * n + 6 by omega, hfac1, hfac2]
  have hf : (Nat.factorial (2 * n + 6) : ℝ) ≠ 0 := by positivity
  have h8 : (2 * n + 8 : ℝ) ≠ 0 := by positivity
  have h7 : (2 * n + 7 : ℝ) ≠ 0 := by positivity
  have ha : (a (2 * n + 8) : ℝ) = (2 * n + 8 : ℝ) * (2 * n + 7 : ℝ) * (b (2 * n + 6) : ℝ) -
      (2 * n + 8 : ℝ) * (b (2 * n + 7) : ℝ) - 3 * (c (2 * n + 8) : ℝ) := by linarith
  rw [ha]; field_simp

private lemma P5_congr {a4 a2 a0 b3 b1 a4' a2' a0' b3' b1' : ℝ}
    (h4 : a4 = a4') (h2 : a2 = a2') (h0 : a0 = a0') (hb3 : b3 = b3') (hb1 : b1 = b1') :
    P5 a4 a2 a0 b3 b1 = P5 a4' a2' a0' b3' b1' := by subst h4 h2 h0 hb3 hb1; rfl

private lemma egf_c1_even : ∀ m, 4 ≤ m →
    ((prefixSuffixAltSet pat1324 pat1324 (2 * m)).card : ℝ) / (Nat.factorial (2 * m) : ℝ) =
      coeff (2 * m) (P5 (1 / 4) (-1) 1 0 0 * secSeries) := by
  have h := egf_stepA (fun k ↦ (prefixSuffixAltSet pat1324 pat1324 k).card)
    (fun k ↦ (prefixAltSet pat1324 k).card)
    (fun n ↦ by simpa using card_prefixSuffixAltSet_pat1324_left_add pat1324 n) coeff_pat1324_even
  intro m hm; rw [h m hm]
  exact congrArg (fun p ↦ coeff (2 * m) (p * secSeries))
    (P5_congr (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

private lemma egf_c2_even : ∀ m, 4 ≤ m →
    ((prefixSuffixAltSet pat1423 pat1423 (2 * m)).card : ℝ) / (Nat.factorial (2 * m) : ℝ) =
      coeff (2 * m) (P5 (-1 / 4) 2 (-3) (-1 / 2) 1 * secSeries) := by
  have h := egf_stepA (fun k ↦ (prefixSuffixAltSet pat1423 pat1423 k).card)
    (fun k ↦ (prefixAltSet pat1423 k).card)
    card_prefixSuffixAltSet_pat1423_pat1423_add coeff_pat1423_pair.1
  intro m hm; rw [h m hm]
  exact congrArg (fun p ↦ coeff (2 * m) (p * secSeries))
    (P5_congr (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

private lemma egf_c3_even : ∀ m, 4 ≤ m →
    ((prefixSuffixAltSet pat2413 pat2413 (2 * m)).card : ℝ) / (Nat.factorial (2 * m) : ℝ) =
      coeff (2 * m) (P5 (1 / 4) (-2) 9 1 (-6) * secSeries) := by
  have h := egf_stepB (fun k ↦ (prefixSuffixAltSet pat2413 pat2413 k).card)
    (fun k ↦ (prefixAltSet pat1423 k).card)
    (fun k ↦ (prefixSuffixAltSet pat1423 pat1423 k).card)
    card_prefixSuffixAltSet_pat2413_pat2413_add coeff_pat1423_pair.1 coeff_pat1423_pair.2
    (egf_stepA (fun k ↦ (prefixSuffixAltSet pat1423 pat1423 k).card)
      (fun k ↦ (prefixAltSet pat1423 k).card)
      card_prefixSuffixAltSet_pat1423_pat1423_add coeff_pat1423_pair.1)
  intro m hm; rw [h m hm]
  exact congrArg (fun p ↦ coeff (2 * m) (p * secSeries))
    (P5_congr (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

private lemma egf_c4_even : ∀ m, 4 ≤ m →
    ((prefixSuffixAltSet pat3412 pat1324 (2 * m)).card : ℝ) / (Nat.factorial (2 * m) : ℝ) =
      coeff (2 * m) (P5 0 (-3 / 2) 3 1 (-2) * secSeries) := by
  have h := egf_stepA (fun k ↦ (prefixSuffixAltSet pat3412 pat1324 k).card)
    (fun k ↦ (prefixAltSet pat3412 k).card)
    card_prefixSuffixAltSet_pat3412_pat1324_add coeff_pat3412_pair.1
  intro m hm; rw [h m hm]
  exact congrArg (fun p ↦ coeff (2 * m) (p * secSeries))
    (P5_congr (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

private lemma egf_c5_even : ∀ m, 4 ≤ m →
    ((prefixSuffixAltSet pat3412 pat2413 (2 * m)).card : ℝ) / (Nat.factorial (2 * m) : ℝ) =
      coeff (2 * m) (P5 0 (-1 / 2) (-9) (-1) 9 * secSeries) := by
  have h := egf_stepB (fun k ↦ (prefixSuffixAltSet pat3412 pat2413 k).card)
    (fun k ↦ (prefixAltSet pat3412 k).card)
    (fun k ↦ (prefixSuffixAltSet pat3412 pat1324 k).card)
    card_prefixSuffixAltSet_pat3412_pat2413_add coeff_pat3412_pair.1 coeff_pat3412_pair.2
    (egf_stepA (fun k ↦ (prefixSuffixAltSet pat3412 pat1324 k).card)
      (fun k ↦ (prefixAltSet pat3412 k).card)
      card_prefixSuffixAltSet_pat3412_pat1324_add coeff_pat3412_pair.1)
  intro m hm; rw [h m hm]
  exact congrArg (fun p ↦ coeff (2 * m) (p * secSeries))
    (P5_congr (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

private lemma egf_c6_even : ∀ m, 4 ≤ m →
    ((prefixSuffixAltSet pat3412 pat3412 (2 * m)).card : ℝ) / (Nat.factorial (2 * m) : ℝ) =
      coeff (2 * m) (P5 0 4 9 0 (-12) * secSeries) := by
  intro m hm
  have hE : (Nat.eulerZigzag (2 * m) : ℝ) =
      4 * ((prefixSuffixAltSet pat1324 pat1324 (2 * m)).card : ℝ) +
      8 * ((prefixSuffixAltSet pat1423 pat1423 (2 * m)).card : ℝ) +
      4 * ((prefixSuffixAltSet pat2413 pat2413 (2 * m)).card : ℝ) +
      4 * ((prefixSuffixAltSet pat3412 pat1324 (2 * m)).card : ℝ) +
      4 * ((prefixSuffixAltSet pat3412 pat2413 (2 * m)).card : ℝ) +
      ((prefixSuffixAltSet pat3412 pat3412 (2 * m)).card : ℝ) := by
    exact_mod_cast eulerZigzag_eq_weighted_sum_prefixSuffixAltSet_four hm
  have hR : ((prefixSuffixAltSet pat3412 pat3412 (2 * m)).card : ℝ) =
      (Nat.eulerZigzag (2 * m) : ℝ) -
      4 * ((prefixSuffixAltSet pat1324 pat1324 (2 * m)).card : ℝ) -
      8 * ((prefixSuffixAltSet pat1423 pat1423 (2 * m)).card : ℝ) -
      4 * ((prefixSuffixAltSet pat2413 pat2413 (2 * m)).card : ℝ) -
      4 * ((prefixSuffixAltSet pat3412 pat1324 (2 * m)).card : ℝ) -
      4 * ((prefixSuffixAltSet pat3412 pat2413 (2 * m)).card : ℝ) := by linarith
  have hEsec : (Nat.eulerZigzag (2 * m) : ℝ) / (Nat.factorial (2 * m) : ℝ) =
      coeff (2 * m) (P5 0 0 1 0 0 * secSeries) := by
    rw [show P5 0 0 1 0 0 * secSeries = secSeries by simp [P5], coeff_secSeries]; simp
  rw [hR, sub_div, sub_div, sub_div, sub_div, sub_div, mul_div_assoc, mul_div_assoc,
    mul_div_assoc, mul_div_assoc, mul_div_assoc, hEsec, egf_c1_even m hm, egf_c2_even m hm,
    egf_c3_even m hm, egf_c4_even m hm, egf_c5_even m hm]
  have halg : P5 0 0 1 0 0 * secSeries - C 4 * (P5 (1 / 4) (-1) 1 0 0 * secSeries) -
      C 8 * (P5 (-1 / 4) 2 (-3) (-1 / 2) 1 * secSeries) -
      C 4 * (P5 (1 / 4) (-2) 9 1 (-6) * secSeries) -
      C 4 * (P5 0 (-3 / 2) 3 1 (-2) * secSeries) -
      C 4 * (P5 0 (-1 / 2) (-9) (-1) 9 * secSeries) = P5 0 4 9 0 (-12) * secSeries := by
    simp only [← mul_assoc, ← sub_mul, ← smul_eq_C_mul, smul_P5, P5_sub]
    exact congrArg (· * secSeries)
      (P5_congr (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  rw [← halg]; simp only [map_sub, coeff_C_mul]

/-- Closed-form EGF for `(pat1324, pat1324)`: for `k ≥ 8`, `coeff k` agrees with
`((1/2) • (X^2 - 2))^2 * sec X`. -/
theorem coeff_prefixSuffixEGF_pat1324_pat1324 {k : ℕ} (hk : 8 ≤ k) :
    coeff k (prefixSuffixEGF pat1324 pat1324) =
      coeff k ((((1 / 2 : ℝ) • (X ^ 2 - 2 : PowerSeries ℝ)) ^ 2) * Ring.inverse (cos ℝ)) :=
  egf_from_P5 pat1324_mem_upDownPerms egf_c1_even (by
    rw [smul_pow, show (X ^ 2 - 2 : PowerSeries ℝ) ^ 2 = P5 1 (-4) 4 0 0 by
      simp only [P5, map_zero, map_one, map_ofNat, map_neg]; ring, smul_P5]
    exact P5_congr (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) k hk

/-- Closed-form EGF for `(pat1423, pat1423)`: for `k ≥ 8`, `coeff k` agrees with
`((-1/4) • ((X^2 - 2)(X^2 + 2 X sin X - 6))) * sec X`. -/
theorem coeff_prefixSuffixEGF_pat1423_pat1423 {k : ℕ} (hk : 8 ≤ k) :
    coeff k (prefixSuffixEGF pat1423 pat1423) =
      coeff k (((-1 / 4 : ℝ) • ((X ^ 2 - 2) * (X ^ 2 + 2 * X * sin ℝ - 6)) : PowerSeries ℝ) *
        Ring.inverse (cos ℝ)) :=
  egf_from_P5 pat1423_mem_upDownPerms egf_c2_even (by
    rw [show ((X ^ 2 - 2) * (X ^ 2 + 2 * X * sin ℝ - 6) : PowerSeries ℝ) = P5 1 (-8) 12 2 (-4) by
      simp only [P5, map_one, map_ofNat, map_neg]; ring, smul_P5]
    exact P5_congr (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) k hk

/-- Closed-form EGF for `(pat2413, pat2413)`: for `k ≥ 8`, `coeff k` agrees with
`((1/4) • (X^4 - 8 X^2 + 36 + (4 X^3 - 24 X) sin X)) * sec X` (repaired from `main.tex:670`). -/
theorem coeff_prefixSuffixEGF_pat2413_pat2413 {k : ℕ} (hk : 8 ≤ k) :
    coeff k (prefixSuffixEGF pat2413 pat2413) =
      coeff k (((1 / 4 : ℝ) • (X ^ 4 - 8 * X ^ 2 + 36 + (4 * X ^ 3 - 24 * X) * sin ℝ) :
        PowerSeries ℝ) * Ring.inverse (cos ℝ)) :=
  egf_from_P5 pat2413_mem_upDownPerms egf_c3_even (by
    rw [show (X ^ 4 - 8 * X ^ 2 + 36 + (4 * X ^ 3 - 24 * X) * sin ℝ : PowerSeries ℝ) =
      P5 1 (-8) 36 4 (-24) by simp only [P5, map_one, map_ofNat, map_neg]; ring, smul_P5]
    exact P5_congr (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) k hk

/-- Closed-form EGF for `(pat3412, pat1324)`: for `k ≥ 8`, `coeff k` agrees with
`((1/2) • ((X^2 - 2)(2 X sin X - 3))) * sec X`. -/
theorem coeff_prefixSuffixEGF_pat3412_pat1324 {k : ℕ} (hk : 8 ≤ k) :
    coeff k (prefixSuffixEGF pat3412 pat1324) =
      coeff k (((1 / 2 : ℝ) • ((X ^ 2 - 2) * (2 * X * sin ℝ - 3)) : PowerSeries ℝ) *
        Ring.inverse (cos ℝ)) :=
  egf_from_P5 pat1324_mem_upDownPerms egf_c4_even (by
    rw [show ((X ^ 2 - 2) * (2 * X * sin ℝ - 3) : PowerSeries ℝ) = P5 0 (-3) 6 2 (-4) by
      simp only [P5, map_zero, map_ofNat, map_neg]; ring, smul_P5]
    exact P5_congr (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) k hk

/-- Closed-form EGF for `(pat3412, pat2413)`: for `k ≥ 8`, `coeff k` agrees with
`((-1/2) • (X^2 + 2(X^2 - 9) X sin X + 18)) * sec X`. -/
theorem coeff_prefixSuffixEGF_pat3412_pat2413 {k : ℕ} (hk : 8 ≤ k) :
    coeff k (prefixSuffixEGF pat3412 pat2413) =
      coeff k (((-1 / 2 : ℝ) • (X ^ 2 + 2 * (X ^ 2 - 9) * X * sin ℝ + 18) : PowerSeries ℝ) *
        Ring.inverse (cos ℝ)) :=
  egf_from_P5 pat2413_mem_upDownPerms egf_c5_even (by
    rw [show (X ^ 2 + 2 * (X ^ 2 - 9) * X * sin ℝ + 18 : PowerSeries ℝ) = P5 0 1 18 2 (-18) by
      simp only [P5, map_zero, map_one, map_ofNat, map_neg]; ring, smul_P5]
    exact P5_congr (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) k hk

/-- Closed-form EGF for `(pat3412, pat3412)`: for `k ≥ 8`, `coeff k` agrees with
`(4 X^2 - 12 X sin X + 9) * sec X`. -/
theorem coeff_prefixSuffixEGF_pat3412_pat3412 {k : ℕ} (hk : 8 ≤ k) :
    coeff k (prefixSuffixEGF pat3412 pat3412) =
      coeff k ((4 * X ^ 2 - 12 * X * sin ℝ + 9 : PowerSeries ℝ) * Ring.inverse (cos ℝ)) :=
  egf_from_P5 pat3412_mem_upDownPerms egf_c6_even
    (by simp only [P5, map_zero, map_ofNat, map_neg]; ring) k hk

/-! ### Exact initial values for `2n = 8, 10, 12, 14, 16` -/

private def eulerZigzagTable (n : ℕ) : ℕ :=
  ([1, 1, 1, 2, 5, 16, 61, 272, 1385, 7936, 50521, 353792, 2702765,
    22368256, 199360981, 1903757312, 19391512145] : List ℕ).getD n 0

private lemma eulerZigzagTable_rec : ∀ k : Fin 12,
    ∑ j ∈ Finset.range (k.val + 5), (k.val + 4).choose j * eulerZigzagTable j *
      eulerZigzagTable (k.val + 4 - j) = 2 * eulerZigzagTable (k.val + 5) := by decide

private lemma eulerZigzag_eq_table : ∀ n ≤ 16, Nat.eulerZigzag n = eulerZigzagTable n := by
  intro n hn; induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | _ | _ | _ | k
    · exact Nat.eulerZigzag_zero
    · exact Nat.eulerZigzag_one
    · exact Nat.eulerZigzag_two
    · exact Nat.eulerZigzag_three
    · exact Nat.eulerZigzag_four
    · have hk : k < 12 := by omega
      have hrec := Nat.two_mul_eulerZigzag_succ (n := k + 4) (by omega)
      have hs : ∑ j ∈ Finset.range (k + 5),
          (k + 4).choose j * Nat.eulerZigzag j * Nat.eulerZigzag (k + 4 - j) =
          ∑ j ∈ Finset.range (k + 5),
            (k + 4).choose j * eulerZigzagTable j * eulerZigzagTable (k + 4 - j) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hj4 : j ≤ k + 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [ih j (by omega) (by omega), ih (k + 4 - j) (by omega) (by omega)]
      rw [hs, show k + 4 + 1 = k + 5 by omega] at hrec
      have htab := eulerZigzagTable_rec ⟨k, hk⟩; dsimp only at htab
      rw [show k + 1 + 1 + 1 + 1 + 1 = k + 5 by omega]; omega

private lemma all_init_eval :
    let t := eulerZigzagTable
    let a1 n := n.choose 2 * t (n - 2) - t n
    let a2 n := 3 * t n - n * t (n - 1) - n.choose 2 * t (n - 2)
    let a3 n := 2 * n * t (n - 1) - 3 * t n
    let c1 n := n.choose 2 * a1 (n - 2) - a1 n
    let c2 n := n.choose 2 * a2 (n - 2) - a2 n
    let c3 n := n * (n - 1) * a2 (n - 2) - n * a2 (n - 1) - 3 * c2 n
    let c4 n := n.choose 2 * a3 (n - 2) - a3 n
    let c5 n := n * (n - 1) * a3 (n - 2) - n * a3 (n - 1) - 3 * c4 n
    let c6 n := t n - 4 * c1 n - 8 * c2 n - 4 * c3 n - 4 * c4 n - 4 * c5 n
    (c1 8 = 69 ∧ c1 10 = 2731 ∧ c1 12 = 147443 ∧ c1 14 = 10886877 ∧ c1 16 = 1059070505) ∧
    (c2 8 = 65 ∧ c2 10 = 2317 ∧ c2 12 = 123543 ∧ c2 14 = 9109111 ∧ c2 16 = 885987557) ∧
    (c3 8 = 53 ∧ c3 10 = 1929 ∧ c3 12 = 103287 ∧ c3 14 = 7619719 ∧ c3 16 = 741170433) ∧
    (c4 8 = 55 ∧ c4 10 = 1708 ∧ c4 12 = 89649 ∧ c4 14 = 6598658 ∧ c4 16 = 641689451) ∧
    (c5 8 = 35 ∧ c5 10 = 1386 ∧ c5 12 = 74745 ∧ c5 14 = 5518084 ∧ c5 16 = 536785743) ∧
    (c6 8 = 17 ∧ c6 10 = 969 ∧ c6 12 = 53925 ∧ c6 14 = 3994741 ∧ c6 16 = 388747161) := by
  decide

private lemma c1_eq_table (m : ℕ) (hm : m ≤ 4) :
    (prefixSuffixAltSet pat1324 pat1324 (2 * m + 8)).card =
      let a1 n := n.choose 2 * eulerZigzagTable (n - 2) - eulerZigzagTable n
      (2 * m + 8).choose 2 * a1 (2 * m + 6) - a1 (2 * m + 8) := by
  rw [card_prefixSuffixAltSet_pat1324_pat1324 m, show 2 * m + 6 = (2 * m + 2) + 4 by omega,
    card_prefixAltSet_pat1324, show 2 * m + 8 = (2 * m + 4) + 4 by omega,
    card_prefixAltSet_pat1324, eulerZigzag_eq_table (2 * m + 4) (by omega),
    eulerZigzag_eq_table (2 * m + 6) (by omega), eulerZigzag_eq_table (2 * m + 8) (by omega)]; rfl

private lemma c2_eq_table (m : ℕ) (hm : m ≤ 4) :
    (prefixSuffixAltSet pat1423 pat1423 (2 * m + 8)).card =
      let a2 n := 3 * eulerZigzagTable n - n * eulerZigzagTable (n - 1) -
        n.choose 2 * eulerZigzagTable (n - 2)
      (2 * m + 8).choose 2 * a2 (2 * m + 6) - a2 (2 * m + 8) := by
  rw [card_prefixSuffixAltSet_pat1423_pat1423 m, show 2 * m + 6 = (2 * m + 2) + 4 by omega,
    card_prefixAltSet_pat1423, show 2 * m + 8 = (2 * m + 4) + 4 by omega,
    card_prefixAltSet_pat1423, eulerZigzag_eq_table (2 * m + 4) (by omega),
    eulerZigzag_eq_table (2 * m + 5) (by omega), eulerZigzag_eq_table (2 * m + 6) (by omega),
    eulerZigzag_eq_table (2 * m + 7) (by omega), eulerZigzag_eq_table (2 * m + 8) (by omega)]; rfl

private lemma c3_eq_table (m : ℕ) (hm : m ≤ 4) :
    (prefixSuffixAltSet pat2413 pat2413 (2 * m + 8)).card =
      let t := eulerZigzagTable
      let a2 n := 3 * t n - n * t (n - 1) - n.choose 2 * t (n - 2)
      let c2 n := n.choose 2 * a2 (n - 2) - a2 n
      (2 * m + 8) * (2 * m + 7) * a2 (2 * m + 6) - (2 * m + 8) * a2 (2 * m + 7) -
        3 * c2 (2 * m + 8) := by
  rw [card_prefixSuffixAltSet_pat2413_pat2413_eq_pat1423 m, c2_eq_table m hm,
    show 2 * m + 6 = (2 * m + 2) + 4 by omega, card_prefixAltSet_pat1423,
    show 2 * m + 7 = (2 * m + 3) + 4 by omega, card_prefixAltSet_pat1423,
    eulerZigzag_eq_table (2 * m + 4) (by omega), eulerZigzag_eq_table (2 * m + 5) (by omega),
    eulerZigzag_eq_table (2 * m + 6) (by omega), eulerZigzag_eq_table (2 * m + 7) (by omega)]; rfl

private lemma c4_eq_table (m : ℕ) (hm : m ≤ 4) :
    (prefixSuffixAltSet pat3412 pat1324 (2 * m + 8)).card =
      let a3 n := 2 * n * eulerZigzagTable (n - 1) - 3 * eulerZigzagTable n
      (2 * m + 8).choose 2 * a3 (2 * m + 6) - a3 (2 * m + 8) := by
  rw [card_prefixSuffixAltSet_pat3412_pat1324 m, show 2 * m + 6 = (2 * m + 2) + 4 by omega,
    card_prefixAltSet_pat3412, show 2 * m + 8 = (2 * m + 4) + 4 by omega,
    card_prefixAltSet_pat3412, eulerZigzag_eq_table (2 * m + 5) (by omega),
    eulerZigzag_eq_table (2 * m + 6) (by omega), eulerZigzag_eq_table (2 * m + 7) (by omega),
    eulerZigzag_eq_table (2 * m + 8) (by omega)]; rfl

private lemma c5_eq_table (m : ℕ) (hm : m ≤ 4) :
    (prefixSuffixAltSet pat3412 pat2413 (2 * m + 8)).card =
      let t := eulerZigzagTable
      let a3 n := 2 * n * t (n - 1) - 3 * t n
      let c4 n := n.choose 2 * a3 (n - 2) - a3 n
      (2 * m + 8) * (2 * m + 7) * a3 (2 * m + 6) - (2 * m + 8) * a3 (2 * m + 7) -
        3 * c4 (2 * m + 8) := by
  rw [card_prefixSuffixAltSet_pat3412_pat2413 m, c4_eq_table m hm,
    show 2 * m + 6 = (2 * m + 2) + 4 by omega, card_prefixAltSet_pat3412,
    show 2 * m + 7 = (2 * m + 3) + 4 by omega, card_prefixAltSet_pat3412,
    eulerZigzag_eq_table (2 * m + 5) (by omega), eulerZigzag_eq_table (2 * m + 6) (by omega),
    eulerZigzag_eq_table (2 * m + 7) (by omega)]; rfl

/-- Verified initial values of `|A^{1324}_{1324}(2n)|` for `2n = 8, 10, 12, 14, 16`:
`69, 2731, 147443, 10886877, 1059070505`. -/
theorem card_prefixSuffixAltSet_pat1324_pat1324_initial :
    (prefixSuffixAltSet pat1324 pat1324 8).card = 69 ∧
    (prefixSuffixAltSet pat1324 pat1324 10).card = 2731 ∧
    (prefixSuffixAltSet pat1324 pat1324 12).card = 147443 ∧
    (prefixSuffixAltSet pat1324 pat1324 14).card = 10886877 ∧
    (prefixSuffixAltSet pat1324 pat1324 16).card = 1059070505 := by
  simpa only [c1_eq_table 0 (by omega), c1_eq_table 1 (by omega), c1_eq_table 2 (by omega),
    c1_eq_table 3 (by omega), c1_eq_table 4 (by omega)] using all_init_eval.1

/-- Verified initial values of `|A^{1423}_{1423}(2n)|` for `2n = 8, 10, 12, 14, 16`:
`65, 2317, 123543, 9109111, 885987557`. -/
theorem card_prefixSuffixAltSet_pat1423_pat1423_initial :
    (prefixSuffixAltSet pat1423 pat1423 8).card = 65 ∧
    (prefixSuffixAltSet pat1423 pat1423 10).card = 2317 ∧
    (prefixSuffixAltSet pat1423 pat1423 12).card = 123543 ∧
    (prefixSuffixAltSet pat1423 pat1423 14).card = 9109111 ∧
    (prefixSuffixAltSet pat1423 pat1423 16).card = 885987557 := by
  simpa only [c2_eq_table 0 (by omega), c2_eq_table 1 (by omega), c2_eq_table 2 (by omega),
    c2_eq_table 3 (by omega), c2_eq_table 4 (by omega)] using all_init_eval.2.1

/-- Verified initial values of `|A^{2413}_{2413}(2n)|` for `2n = 8, 10, 12, 14, 16`:
`53, 1929, 103287, 7619719, 741170433` (repaired from `741197433` at `main.tex:672`). -/
theorem card_prefixSuffixAltSet_pat2413_pat2413_initial :
    (prefixSuffixAltSet pat2413 pat2413 8).card = 53 ∧
    (prefixSuffixAltSet pat2413 pat2413 10).card = 1929 ∧
    (prefixSuffixAltSet pat2413 pat2413 12).card = 103287 ∧
    (prefixSuffixAltSet pat2413 pat2413 14).card = 7619719 ∧
    (prefixSuffixAltSet pat2413 pat2413 16).card = 741170433 := by
  simpa only [c3_eq_table 0 (by omega), c3_eq_table 1 (by omega), c3_eq_table 2 (by omega),
    c3_eq_table 3 (by omega), c3_eq_table 4 (by omega)] using all_init_eval.2.2.1

/-- Verified initial values of `|A^{3412}_{1324}(2n)|` for `2n = 8, 10, 12, 14, 16`:
`55, 1708, 89649, 6598658, 641689451`. -/
theorem card_prefixSuffixAltSet_pat3412_pat1324_initial :
    (prefixSuffixAltSet pat3412 pat1324 8).card = 55 ∧
    (prefixSuffixAltSet pat3412 pat1324 10).card = 1708 ∧
    (prefixSuffixAltSet pat3412 pat1324 12).card = 89649 ∧
    (prefixSuffixAltSet pat3412 pat1324 14).card = 6598658 ∧
    (prefixSuffixAltSet pat3412 pat1324 16).card = 641689451 := by
  simpa only [c4_eq_table 0 (by omega), c4_eq_table 1 (by omega), c4_eq_table 2 (by omega),
    c4_eq_table 3 (by omega), c4_eq_table 4 (by omega)] using all_init_eval.2.2.2.1

/-- Verified initial values of `|A^{3412}_{2413}(2n)|` for `2n = 8, 10, 12, 14, 16`:
`35, 1386, 74745, 5518084, 536785743`. -/
theorem card_prefixSuffixAltSet_pat3412_pat2413_initial :
    (prefixSuffixAltSet pat3412 pat2413 8).card = 35 ∧
    (prefixSuffixAltSet pat3412 pat2413 10).card = 1386 ∧
    (prefixSuffixAltSet pat3412 pat2413 12).card = 74745 ∧
    (prefixSuffixAltSet pat3412 pat2413 14).card = 5518084 ∧
    (prefixSuffixAltSet pat3412 pat2413 16).card = 536785743 := by
  simpa only [c5_eq_table 0 (by omega), c5_eq_table 1 (by omega), c5_eq_table 2 (by omega),
    c5_eq_table 3 (by omega), c5_eq_table 4 (by omega)] using all_init_eval.2.2.2.2.1

/-- Verified initial values of `|A^{3412}_{3412}(2n)|` for `2n = 8, 10, 12, 14, 16`:
`17, 969, 53925, 3994741, 388747161`. -/
theorem card_prefixSuffixAltSet_pat3412_pat3412_initial :
    (prefixSuffixAltSet pat3412 pat3412 8).card = 17 ∧
    (prefixSuffixAltSet pat3412 pat3412 10).card = 969 ∧
    (prefixSuffixAltSet pat3412 pat3412 12).card = 53925 ∧
    (prefixSuffixAltSet pat3412 pat3412 14).card = 3994741 ∧
    (prefixSuffixAltSet pat3412 pat3412 16).card = 388747161 := by
  have hc6 (m : ℕ) (hm : m ≤ 4) : (prefixSuffixAltSet pat3412 pat3412 (2 * m + 8)).card =
      let t := eulerZigzagTable
      let a1 n := n.choose 2 * t (n - 2) - t n
      let a2 n := 3 * t n - n * t (n - 1) - n.choose 2 * t (n - 2)
      let a3 n := 2 * n * t (n - 1) - 3 * t n
      let c1 n := n.choose 2 * a1 (n - 2) - a1 n
      let c2 n := n.choose 2 * a2 (n - 2) - a2 n
      let c3 n := n * (n - 1) * a2 (n - 2) - n * a2 (n - 1) - 3 * c2 n
      let c4 n := n.choose 2 * a3 (n - 2) - a3 n
      let c5 n := n * (n - 1) * a3 (n - 2) - n * a3 (n - 1) - 3 * c4 n
      t (2 * m + 8) - 4 * c1 (2 * m + 8) - 8 * c2 (2 * m + 8) - 4 * c3 (2 * m + 8) -
        4 * c4 (2 * m + 8) - 4 * c5 (2 * m + 8) := by
    rw [card_prefixSuffixAltSet_pat3412_pat3412 m, eulerZigzag_eq_table (2 * m + 8) (by omega),
      c1_eq_table m hm, c2_eq_table m hm, c3_eq_table m hm, c4_eq_table m hm, c5_eq_table m hm]
    rfl
  simpa only [hc6 0 (by omega), hc6 1 (by omega), hc6 2 (by omega), hc6 3 (by omega),
    hc6 4 (by omega)] using all_init_eval.2.2.2.2.2

end Papers.arxiv_2502_10727
