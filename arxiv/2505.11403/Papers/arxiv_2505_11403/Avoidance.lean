module

/- Source paper attribution (adapted work):
Title: Novel Constructions of Words with Strong Avoidance Properties and their
Combinatorial Analysis
Authors: Duaa Abdullah, Jasem Hamoud
Source: arXiv:2505.11403 (v1), https://arxiv.org/abs/2505.11403v1
Copyright: Copyright (c) 2025 Duaa Abdullah, Jasem Hamoud
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Mathlib.Data.Int.ModEq
public import Papers.arxiv_2505_11403.TwistedRepetition

import TauCeti.Data.Nat.Digits

/-!
# Strong (3, δ)-Avoidance of Cyclic Shift Words

Formalization of Theorem 2.6 and Lemma 2.7
(Synchronization Lemma) of Duaa Abdullah and Jasem Hamoud, *Novel Constructions of Words with Strong
Avoidance Properties and their Combinatorial Analysis* (`arXiv:2505.11403v1`, Section 2.1),
together with sharpness and proof-discrepancy witnesses.

## Main declarations

* `Papers.arxiv_2505_11403.cyclicShiftWord_synchronization_dichotomy`: constructive
  synchronization dichotomy — for an alphabet `α` of size `N ≥ 3`, single-cycle permutation `σ`,
  and any `j : ℕ`, every strongly `(3, σ ^ j)`-repetition in `cyclicShiftWord σ a₀` of block
  length `m > 1` has `Even m`, and either decomposes directly into three `cyclicShiftMorphism σ`-
  images whose preimage concatenation is again a factor of `cyclicShiftWord σ a₀` (when the
  starting index `r` is even) or produces a strictly shorter repetition of block length `m / 2`
  (when `r` is odd).
* `Papers.arxiv_2505_11403.synchronization_dichotomy_witness_fin3`: non-vacuity witness on
  `Fin 3` (`j = 1`, `r = 12`, `m = 2`) jointly inhabiting the hypotheses of
  `cyclicShiftWord_synchronization_dichotomy`.
* `Papers.arxiv_2505_11403.cyclicShiftWord_synchronization`: synchronization lemma — any
  minimal-length strongly `(3, σ ^ j)`-repetition `U = X₀ ++ X₁ ++ X₂` of block length `m > 1` in
  `cyclicShiftWord σ a₀` (`N ≥ 3`, `σ.IsCycleOn Set.univ`) has `Even m` and decomposes blockwise
  as `Xₖ = expandWord Yₖ` with `|Yₖ| = m / 2` and `Y₀ ++ Y₁ ++ Y₂` a factor of
  `cyclicShiftWord σ a₀`.
* `Papers.arxiv_2505_11403.cyclicShiftWord_isStronglyFreeInf_of_not_modEq`,
  `Papers.arxiv_2505_11403.cyclicShiftWord_isStronglyFreeInf_zpow`,
  `Papers.arxiv_2505_11403.cyclicShiftWord_isStronglyFreeInf`: main strong `(3, σ ^ j)`-avoidance
  theorems for `3 ≤ Fintype.card α`, `σ.IsCycleOn Set.univ`, and `j ≢ 1 (mod N)` (over `ℕ`, `ℤ`,
  and `1 ≤ j < N` with `j ≠ 1`).
* `Papers.arxiv_2505_11403.cyclicShiftWord_not_strongly_free_one`: sharpness of `j ≠ 1` on
  `Fin 3`, realized at index `6` by the factor `[2, 0, 1]`.
* `Papers.arxiv_2505_11403.erratum_case1_length_three_factor_counterexample`: counterexample to
  the Case 1 auxiliary claim that every length-`3` factor of `cyclicShiftWord σ a₀` has the form
  `[x, σ x, σ^2 x]`, realized by `[1, 1, 2]` at index `1` on `Fin 3`.

## Source correspondence

Corresponds to Section 2.1 of `full_research_paper.tex`
(`arXiv:2505.11403v1`):
* `\label{thm:fictional_avoidance_restated}` (Theorem 2.6):
  `Papers.arxiv_2505_11403.cyclicShiftWord_isStronglyFreeInf`,
  `Papers.arxiv_2505_11403.cyclicShiftWord_isStronglyFreeInf_of_not_modEq`,
  `Papers.arxiv_2505_11403.cyclicShiftWord_isStronglyFreeInf_zpow`.
* Lemma 2.7 (Synchronization Lemma): `Papers.arxiv_2505_11403.cyclicShiftWord_synchronization`,
  `Papers.arxiv_2505_11403.cyclicShiftWord_synchronization_dichotomy`,
  `Papers.arxiv_2505_11403.synchronization_dichotomy_witness_fin3`.
* Sharpness at `j = 1`: `Papers.arxiv_2505_11403.cyclicShiftWord_not_strongly_free_one`.

## Formalization Notes

* Proof of Theorem 2.6, Case 1 (`full_research_paper.tex`, line 217): claims that every factor of
  length `3` in $W_{A, \sigma, a_0}$ has the form $x \sigma(x) \sigma^2(x)$. This is false already
  for $N = 3$, $\sigma = \mathrm{addRight}\,1$, $a_0 = 0$: the slice at index `1` is `[1, 1, 2]`
  (`erratum_case1_length_three_factor_counterexample`), which crosses a 2-block boundary. The main
  avoidance statement remains true via a direct even/odd starting-index check for $m = 1$ combined
  with 2-adic valuation synchronization and infinite descent via `cyclicShiftWord_synchronization`
  for $m > 1$.
-/

@[expose] public section

namespace Papers.arxiv_2505_11403

section BinaryDigitSumStep

private lemma sum_digits_two_mul (n : ℕ) :
    (Nat.digits 2 (2 * n)).sum = (Nat.digits 2 n).sum := by
  have h := Nat.sum_digits_add_mul (b := 2) (j := 0) (by decide) n
  rwa [zero_add, zero_add] at h

private lemma sum_digits_two_mul_add_one (n : ℕ) :
    (Nat.digits 2 (2 * n + 1)).sum = (Nat.digits 2 n).sum + 1 := by
  have h := Nat.sum_digits_add_mul (b := 2) (j := 1) (by decide) n
  rw [add_comm 1 (2 * n)] at h
  omega

/-- Elementary 2-adic valuation on `ℕ` defined recursively on `n`: `0` at `0` or odd `n`, and
`1 + twoVal (n / 2)` for nonzero even `n`. -/
private def twoVal : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if (n + 1) % 2 = 0 then 1 + twoVal ((n + 1) / 2) else 0
termination_by n => n

private lemma twoVal_two_mul_add_one (n : ℕ) : twoVal (2 * n + 1) = 0 := by
  rw [twoVal]
  simp

private lemma twoVal_two_mul {n : ℕ} (hn : 0 < n) : twoVal (2 * n) = 1 + twoVal n := by
  cases n with
  | zero => omega
  | succ k =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, twoVal]
    have hmod : (2 * k + 1 + 1) % 2 = 0 := by omega
    have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true hmod), hdiv]

private lemma twoVal_pos_of_dvd {n : ℕ} (hn : 0 < n) (hdvd : 2 ∣ n) : 1 ≤ twoVal n := by
  have hk : 0 < n / 2 := by omega
  rw [show n = 2 * (n / 2) by omega, twoVal_two_mul hk]
  omega

private lemma pow_two_dvd_of_le_twoVal {n b : ℕ} (hle : b ≤ twoVal n) : 2 ^ b ∣ n := by
  induction n using Nat.strong_induction_on generalizing b with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · exact dvd_zero _
    · rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
      · have hk : 0 < n / 2 := by omega
        have hlt : n / 2 < n := by omega
        rw [show n = 2 * (n / 2) by omega] at hle ⊢
        rw [twoVal_two_mul hk] at hle
        cases b with
        | zero => simp
        | succ b =>
          rw [pow_succ']
          exact mul_dvd_mul_left 2 (ih (n / 2) hlt (by omega))
      · rw [show n = 2 * (n / 2) + 1 by omega, twoVal_two_mul_add_one] at hle
        obtain rfl : b = 0 := by omega
        simp

/-- Step formula for binary digit sums: `(Nat.digits 2 (n + 1)).sum + twoVal (n + 1) =
(Nat.digits 2 n).sum + 1`. -/
private lemma sum_digits_succ_add_twoVal (n : ℕ) :
    (Nat.digits 2 (n + 1)).sum + twoVal (n + 1) = (Nat.digits 2 n).sum + 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
    · have hk_eq : n = 2 * (n / 2) := by omega
      have hsucc : n + 1 = 2 * (n / 2) + 1 := by omega
      rw [hsucc, twoVal_two_mul_add_one, add_zero, sum_digits_two_mul_add_one]
      conv_rhs => rw [hk_eq, sum_digits_two_mul]
    · have hk_eq : n = 2 * (n / 2) + 1 := by omega
      have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
      have hlt : n / 2 < n := by omega
      have ih_val := ih (n / 2) hlt
      rw [hsucc, twoVal_two_mul (by omega), sum_digits_two_mul]
      conv_rhs => rw [hk_eq, sum_digits_two_mul_add_one]
      omega

private lemma int_modeq_one_sub_twoVal {α : Type*} [Fintype α]
    {σ : Equiv.Perm α} (hσ : σ.IsCycleOn Set.univ) {a₀ : α} {j : ℕ}
    {m r t : ℕ}
    (hstep : ∀ n : ℕ, r ≤ n → n < r + 2 * m →
      cyclicShiftWord σ a₀ (n + m) = (σ ^ j) (cyclicShiftWord σ a₀ n))
    (ht : t + 1 < 2 * m) :
    (1 : ℤ) - twoVal (r + t + 1) ≡
      (1 : ℤ) - twoVal (r + t + m + 1) [ZMOD Fintype.card α] := by
  have h1 := hstep (r + t) (by omega) (by omega)
  have h2 := hstep (r + t + 1) (by omega) (by omega)
  rw [cyclicShiftWord_eq_pow_sum_digits, cyclicShiftWord_eq_pow_sum_digits,
    ← Equiv.Perm.mul_apply, ← pow_add] at h1
  rw [cyclicShiftWord_eq_pow_sum_digits, cyclicShiftWord_eq_pow_sum_digits,
    ← Equiv.Perm.mul_apply, ← pow_add] at h2
  have h1' :
      ((σ ^ ((j + (Nat.digits 2 (r + t)).sum : ℕ) : ℤ)) a₀) =
        ((σ ^ (((Nat.digits 2 (r + t + m)).sum : ℕ) : ℤ)) a₀) := by
    rw [zpow_natCast, zpow_natCast]
    exact h1.symm
  have h2' :
      ((σ ^ ((j + (Nat.digits 2 (r + t + 1)).sum : ℕ) : ℤ)) a₀) =
        ((σ ^ (((Nat.digits 2 (r + t + 1 + m)).sum : ℕ) : ℤ)) a₀) := by
    rw [zpow_natCast, zpow_natCast]
    exact h2.symm
  have ha₀ : a₀ ∈ (Finset.univ : Finset α) := Finset.mem_univ a₀
  have hfin : σ.IsCycleOn (Finset.univ : Finset α) := by simpa using hσ
  have hmod1 : ((j + (Nat.digits 2 (r + t)).sum : ℕ) : ℤ) ≡
      ((Nat.digits 2 (r + t + m)).sum : ℕ) [ZMOD Fintype.card α] := by
    have hcz := (hfin.zpow_apply_eq_zpow_apply ha₀).mp h1'
    simpa [Finset.card_univ] using hcz
  have hmod2 : ((j + (Nat.digits 2 (r + t + 1)).sum : ℕ) : ℤ) ≡
      ((Nat.digits 2 (r + t + 1 + m)).sum : ℕ) [ZMOD Fintype.card α] := by
    have hcz := (hfin.zpow_apply_eq_zpow_apply ha₀).mp h2'
    simpa [Finset.card_univ] using hcz
  have hs1 := sum_digits_succ_add_twoVal (r + t)
  have hs2 := sum_digits_succ_add_twoVal (r + t + m)
  have hdiff := hmod2.sub hmod1
  have hrew1 : ((j + (Nat.digits 2 (r + t + 1)).sum : ℕ) : ℤ) -
      ((j + (Nat.digits 2 (r + t)).sum : ℕ) : ℤ) =
      (1 : ℤ) - (twoVal (r + t + 1) : ℤ) := by
    have hz1 : ((Nat.digits 2 (r + t + 1)).sum : ℤ) - ((Nat.digits 2 (r + t)).sum : ℤ) =
        (1 : ℤ) - (twoVal (r + t + 1) : ℤ) := by omega
    rw [Nat.cast_add, Nat.cast_add]
    omega
  have hrew2 : ((Nat.digits 2 (r + t + 1 + m)).sum : ℤ) -
      ((Nat.digits 2 (r + t + m)).sum : ℤ) =
      (1 : ℤ) - (twoVal (r + t + m + 1) : ℤ) := by
    have hadd : r + t + 1 + m = r + t + m + 1 := by omega
    rw [hadd]
    omega
  rwa [hrew1, hrew2] at hdiff

private lemma dvd_twoVal_of_even {α : Type*} [Fintype α]
    {σ : Equiv.Perm α} (hσ : σ.IsCycleOn Set.univ) {a₀ : α} {j : ℕ}
    {m r t : ℕ}
    (hstep : ∀ n : ℕ, r ≤ n → n < r + 2 * m →
      cyclicShiftWord σ a₀ (n + m) = (σ ^ j) (cyclicShiftWord σ a₀ n))
    (ht : t + 1 < 2 * m) (heven : (r + t) % 2 = 0) :
    Fintype.card α ∣ twoVal (r + t + m + 1) := by
  have hmod := int_modeq_one_sub_twoVal hσ hstep ht
  have hval0 : twoVal (r + t + 1) = 0 := by
    rw [show r + t + 1 = 2 * ((r + t) / 2) + 1 by omega, twoVal_two_mul_add_one]
  rw [hval0, Nat.cast_zero, sub_zero] at hmod
  have hsub : (1 : ℤ) - (1 : ℤ) ≡
      ((1 : ℤ) - (twoVal (r + t + m + 1) : ℤ)) - (1 : ℤ) [ZMOD Fintype.card α] :=
    hmod.sub_right 1
  have hdvd : (Fintype.card α : ℤ) ∣ (twoVal (r + t + m + 1) : ℤ) := by
    rw [← Int.modEq_zero_iff_dvd]
    simpa using hsub.neg.symm
  exact Int.ofNat_dvd.mp hdvd

private lemma dvd_twoVal_of_add_even {α : Type*} [Fintype α]
    {σ : Equiv.Perm α} (hσ : σ.IsCycleOn Set.univ) {a₀ : α} {j : ℕ}
    {m r t : ℕ}
    (hstep : ∀ n : ℕ, r ≤ n → n < r + 2 * m →
      cyclicShiftWord σ a₀ (n + m) = (σ ^ j) (cyclicShiftWord σ a₀ n))
    (ht : t + 1 < 2 * m) (heven : (r + t + m) % 2 = 0) :
    Fintype.card α ∣ twoVal (r + t + 1) := by
  have hmod := int_modeq_one_sub_twoVal hσ hstep ht
  have hval0 : twoVal (r + t + m + 1) = 0 := by
    rw [show r + t + m + 1 = 2 * ((r + t + m) / 2) + 1 by omega, twoVal_two_mul_add_one]
  rw [hval0, Nat.cast_zero, sub_zero] at hmod
  have hsub : ((1 : ℤ) - (twoVal (r + t + 1) : ℤ)) - (1 : ℤ) ≡
      (1 : ℤ) - (1 : ℤ) [ZMOD Fintype.card α] :=
    hmod.sub_right 1
  have hdvd : (Fintype.card α : ℤ) ∣ (twoVal (r + t + 1) : ℤ) := by
    rw [← Int.modEq_zero_iff_dvd]
    simpa using hsub.neg
  exact Int.ofNat_dvd.mp hdvd

private lemma not_strongly_repetition_three_base_one {α : Type*} [Fintype α]
    {σ : Equiv.Perm α} (hσ : σ.IsCycleOn Set.univ) (a₀ : α)
    {j : ℕ} (hj : ¬ j ≡ 1 [MOD Fintype.card α]) (r : ℕ) :
    ¬ IsStronglyRepetition 3 (σ ^ j) (List.infSlice (cyclicShiftWord σ a₀) r (3 * 1)) := by
  rw [isStronglyRepetition_three_infSlice_iff]
  rintro ⟨_, hstep⟩
  have ha₀ : a₀ ∈ (Finset.univ : Finset α) := Finset.mem_univ a₀
  have hfin : σ.IsCycleOn (Finset.univ : Finset α) := by simpa using hσ
  rcases Nat.mod_two_eq_zero_or_one r with hpar | hpar
  · have h0 := hstep r (by omega) (by omega)
    have hpow : (σ ^ (1 + (Nat.digits 2 (r / 2)).sum)) a₀ =
        (σ ^ (j + (Nat.digits 2 (r / 2)).sum)) a₀ := by
      have h0' : cyclicShiftWord σ a₀ (2 * (r / 2) + 1) =
          (σ ^ j) (cyclicShiftWord σ a₀ (2 * (r / 2))) := by
        have hr1 : r + 1 = 2 * (r / 2) + 1 := by omega
        have hr0 : r = 2 * (r / 2) := by omega
        rw [hr1] at h0
        conv at h0 => rhs; rw [hr0]
        exact h0
      rwa [cyclicShiftWord_two_mul_add_one, cyclicShiftWord_two_mul,
        cyclicShiftWord_eq_pow_sum_digits, ← Equiv.Perm.mul_apply, ← pow_succ',
        ← Equiv.Perm.mul_apply, ← pow_add, add_comm ((Nat.digits 2 (r / 2)).sum) 1] at h0'
    have hmod := (hfin.pow_apply_eq_pow_apply ha₀).mp hpow
    rw [Finset.card_univ] at hmod
    exact hj (Nat.ModEq.add_right_cancel' (Nat.digits 2 (r / 2)).sum hmod).symm
  · have h2 := hstep (r + 1) (by omega) (by omega)
    have hpow : (σ ^ (1 + (Nat.digits 2 (r / 2 + 1)).sum)) a₀ =
        (σ ^ (j + (Nat.digits 2 (r / 2 + 1)).sum)) a₀ := by
      have h2' : cyclicShiftWord σ a₀ (2 * (r / 2 + 1) + 1) =
          (σ ^ j) (cyclicShiftWord σ a₀ (2 * (r / 2 + 1))) := by
        have hr2 : r + 1 + 1 = 2 * (r / 2 + 1) + 1 := by omega
        have hr1 : r + 1 = 2 * (r / 2 + 1) := by omega
        rw [hr2, hr1] at h2
        exact h2
      rwa [cyclicShiftWord_two_mul_add_one, cyclicShiftWord_two_mul,
        cyclicShiftWord_eq_pow_sum_digits, ← Equiv.Perm.mul_apply, ← pow_succ',
        ← Equiv.Perm.mul_apply, ← pow_add, add_comm ((Nat.digits 2 (r / 2 + 1)).sum) 1] at h2'
    have hmod := (hfin.pow_apply_eq_pow_apply ha₀).mp hpow
    rw [Finset.card_univ] at hmod
    exact hj (Nat.ModEq.add_right_cancel' (Nat.digits 2 (r / 2 + 1)).sum hmod).symm

private lemma eight_dvd_of_even_odd {α : Type*} [Fintype α] (hcard : 3 ≤ Fintype.card α)
    {σ : Equiv.Perm α} (hσ : σ.IsCycleOn Set.univ) {a₀ : α} {j m r t : ℕ}
    (hstep : ∀ n : ℕ, r ≤ n → n < r + 2 * m →
      cyclicShiftWord σ a₀ (n + m) = (σ ^ j) (cyclicShiftWord σ a₀ n))
    (ht : t + 1 < 2 * m) (heven : (r + t) % 2 = 0) (hodd : (r + t + m) % 2 = 1) :
    8 ∣ r + t + m + 1 := by
  have hdvd := dvd_twoVal_of_even hσ hstep ht heven
  have hpos : 1 ≤ twoVal (r + t + m + 1) :=
    twoVal_pos_of_dvd (by omega) (by omega)
  have hle : Fintype.card α ≤ twoVal (r + t + m + 1) :=
    Nat.le_of_dvd hpos hdvd
  simpa using pow_two_dvd_of_le_twoVal (hcard.trans hle)

private lemma eight_dvd_of_odd_even {α : Type*} [Fintype α] (hcard : 3 ≤ Fintype.card α)
    {σ : Equiv.Perm α} (hσ : σ.IsCycleOn Set.univ) {a₀ : α} {j m r t : ℕ}
    (hstep : ∀ n : ℕ, r ≤ n → n < r + 2 * m →
      cyclicShiftWord σ a₀ (n + m) = (σ ^ j) (cyclicShiftWord σ a₀ n))
    (ht : t + 1 < 2 * m) (hodd : (r + t) % 2 = 1) (heven : (r + t + m) % 2 = 0) :
    8 ∣ r + t + 1 := by
  have hdvd := dvd_twoVal_of_add_even hσ hstep ht heven
  have hpos : 1 ≤ twoVal (r + t + 1) :=
    twoVal_pos_of_dvd (by omega) (by omega)
  have hle : Fintype.card α ≤ twoVal (r + t + 1) :=
    Nat.le_of_dvd hpos hdvd
  simpa using pow_two_dvd_of_le_twoVal (hcard.trans hle)

private lemma not_strongly_repetition_three_odd_ge_three {α : Type*} [Fintype α]
    (hcard : 3 ≤ Fintype.card α) {σ : Equiv.Perm α} (hσ : σ.IsCycleOn Set.univ) (a₀ : α)
    {j m r : ℕ} (hm3 : 3 ≤ m) (hmodd : m % 2 = 1) :
    ¬ IsStronglyRepetition 3 (σ ^ j) (List.infSlice (cyclicShiftWord σ a₀) r (3 * m)) := by
  rw [isStronglyRepetition_three_infSlice_iff]
  rintro ⟨_, hstep⟩
  rcases Nat.mod_two_eq_zero_or_one r with hr | hr
  · have h8_1 :=
      eight_dvd_of_odd_even hcard hσ hstep (t := 1) (by omega) (by omega) (by omega)
    by_cases hm3eq : m = 3
    · subst hm3eq
      have h8_0 :=
        eight_dvd_of_even_odd hcard hσ hstep (t := 0) (by omega) (by omega) (by omega)
      omega
    · have h8_3 :=
        eight_dvd_of_odd_even hcard hσ hstep (t := 3) (by omega) (by omega) (by omega)
      omega
  · have h8_0 :=
      eight_dvd_of_odd_even hcard hσ hstep (t := 0) (by omega) (by omega) (by omega)
    by_cases hm3eq : m = 3
    · subst hm3eq
      have h8_3 :=
        eight_dvd_of_even_odd hcard hσ hstep (t := 3) (by omega) (by omega) (by omega)
      omega
    · have h8_2 :=
        eight_dvd_of_odd_even hcard hσ hstep (t := 2) (by omega) (by omega) (by omega)
      omega

end BinaryDigitSumStep

section AvoidanceTheorems

private lemma cyclicShiftWord_two_mul_infSlice {α : Type*} (σ : Equiv.Perm α) (a₀ : α)
    (k p : ℕ) :
    (cyclicShiftMorphism σ).expandWord (List.infSlice (cyclicShiftWord σ a₀) k p) =
      List.infSlice (cyclicShiftWord σ a₀) (2 * k) (2 * p) := by
  refine List.ext_getElem (by simp) fun idx hidx₁ hidx₂ ↦ ?_
  have hlt : idx < 2 * p := by simpa using hidx₂
  rw [TauCeti.UniformMorphism.getElem_expandWord, List.getElem_infSlice, List.getElem_infSlice]
  rcases Nat.mod_two_eq_zero_or_one idx with hpar | hpar
  · have hd0 : (⟨idx % 2, TauCeti.UniformMorphism.mod_lt_of_lt_length_expandWord hidx₁⟩ :
        Fin 2) = 0 := Fin.ext hpar
    rw [hd0, cyclicShiftMorphism_block_zero,
      show 2 * k + idx = 2 * (k + idx / 2) by omega, cyclicShiftWord_two_mul]
  · have hd1 : (⟨idx % 2, TauCeti.UniformMorphism.mod_lt_of_lt_length_expandWord hidx₁⟩ :
        Fin 2) = 1 := Fin.ext hpar
    rw [hd1, cyclicShiftMorphism_block_one,
      show 2 * k + idx = 2 * (k + idx / 2) + 1 by omega, cyclicShiftWord_two_mul_add_one]

/-- Constructive synchronization dichotomy: for any finite alphabet `α` of size `N ≥ 3`,
single-cycle permutation `σ`, `a₀ : α`, and any `j : ℕ`, if a factor
`List.infSlice (cyclicShiftWord σ a₀) r (3 * m)` with `1 < m` is a strongly `(3, σ ^ j)`-repetition,
then `Even m`; moreover, either `r` is even and the factor decomposes into three
`cyclicShiftMorphism σ` images `expandWord Y₀ ++ expandWord Y₁ ++ expandWord Y₂` with
`|Yᵢ| = m / 2` and `Y₀ ++ Y₁ ++ Y₂` a factor of `cyclicShiftWord σ a₀`, or `r` is odd and a
strictly shorter strongly `(3, σ ^ j)`-repetition of block length `m / 2` occurs starting at
`r / 2 + 1`. -/
theorem cyclicShiftWord_synchronization_dichotomy {α : Type*} [Fintype α]
    (hcard : 3 ≤ Fintype.card α) {σ : Equiv.Perm α} (hσ : σ.IsCycleOn Set.univ) (a₀ : α)
    {j m r : ℕ} (hm : 1 < m)
    (hrep : IsStronglyRepetition 3 (σ ^ j) (List.infSlice (cyclicShiftWord σ a₀) r (3 * m))) :
    Even m ∧
      ((Even r ∧ ∃ Y₀ Y₁ Y₂ : List α,
          Y₀.length = m / 2 ∧ Y₁.length = m / 2 ∧ Y₂.length = m / 2 ∧
          List.IsFactorOfInf (Y₀ ++ Y₁ ++ Y₂) (cyclicShiftWord σ a₀) ∧
          List.infSlice (cyclicShiftWord σ a₀) r (3 * m) =
            (cyclicShiftMorphism σ).expandWord Y₀ ++
              (cyclicShiftMorphism σ).expandWord Y₁ ++
              (cyclicShiftMorphism σ).expandWord Y₂) ∨
        (Odd r ∧ IsStronglyRepetition 3 (σ ^ j)
          (List.infSlice (cyclicShiftWord σ a₀) (r / 2 + 1) (3 * (m / 2))))) := by
  have heven : Even m := by
    rcases Nat.even_or_odd m with hm_even | hm_odd
    · exact hm_even
    · exfalso
      have hm_odd_nat : m % 2 = 1 := Nat.odd_iff.mp hm_odd
      have hm3 : 3 ≤ m := by omega
      exact not_strongly_repetition_three_odd_ge_three hcard hσ a₀ hm3 hm_odd_nat hrep
  have hm_even_nat : m % 2 = 0 := Nat.even_iff.mp heven
  refine ⟨heven, ?_⟩
  rcases Nat.even_or_odd r with ⟨k, rfl⟩ | hr_odd
  · refine Or.inl ⟨⟨k, rfl⟩, ?_⟩
    obtain ⟨p, hp_eq⟩ := heven
    have hp_div : m / 2 = p := by omega
    let Y₀ := List.infSlice (cyclicShiftWord σ a₀) k p
    let Y₁ := List.infSlice (cyclicShiftWord σ a₀) (k + p) p
    let Y₂ := List.infSlice (cyclicShiftWord σ a₀) (k + 2 * p) p
    have hY_fac : List.IsFactorOfInf (Y₀ ++ Y₁ ++ Y₂) (cyclicShiftWord σ a₀) := by
      refine ⟨k, ?_⟩
      simp only [Y₀, Y₁, Y₂, List.length_append, List.length_infSlice]
      rw [← List.infSlice_add, show k + 2 * p = k + (p + p) by omega, ← List.infSlice_add]
    refine ⟨Y₀, Y₁, Y₂, by simp [Y₀, hp_div], by simp [Y₁, hp_div], by simp [Y₂, hp_div],
      hY_fac, ?_⟩
    rw [cyclicShiftWord_two_mul_infSlice, cyclicShiftWord_two_mul_infSlice,
      cyclicShiftWord_two_mul_infSlice, hp_eq,
      show 3 * (p + p) = 2 * p + 2 * p + 2 * p by omega,
      show k + k = 2 * k by omega, List.infSlice_add, List.infSlice_add]
    congr 1
    · congr 1
      · congr 1; omega
    · congr 1; omega
  · refine Or.inr ⟨hr_odd, ?_⟩
    have hr_odd_nat : r % 2 = 1 := Nat.odd_iff.mp hr_odd
    have hp : 1 ≤ m / 2 := by omega
    have hm_eq : m = 2 * (m / 2) := by omega
    have hrep' : IsStronglyRepetition 3 (σ ^ j)
        (List.infSlice (cyclicShiftWord σ a₀) r (3 * (2 * (m / 2)))) := by
      rwa [← hm_eq]
    rw [isStronglyRepetition_three_infSlice_iff] at hrep' ⊢
    refine ⟨hp, fun n hn1 hn2 ↦ ?_⟩
    have h2n := hrep'.2 (2 * n) (by omega) (by omega)
    rw [show 2 * n + 2 * (m / 2) = 2 * (n + m / 2) by omega,
      cyclicShiftWord_two_mul, cyclicShiftWord_two_mul] at h2n
    exact h2n

/-- Intended-domain non-vacuity witness for `cyclicShiftWord_synchronization_dichotomy`: on `Fin 3`
with `σ = Equiv.addRight 1`, `a₀ = 0`, `j = 1`, starting index `r = 12`, and block length `m = 2`
(`1 < m`), the slice `[2, 0, 0, 1, 1, 2]` is a strongly `(3, σ ^ 1)`-repetition. -/
theorem synchronization_dichotomy_witness_fin3 :
    IsStronglyRepetition 3 (Equiv.addRight (1 : Fin 3) ^ 1)
      (List.infSlice (cyclicShiftWord (Equiv.addRight (1 : Fin 3)) 0) 12 (3 * 2)) := by
  rw [isStronglyRepetition_three_infSlice_iff]
  refine ⟨by decide, fun n hn1 hn2 ↦ ?_⟩
  have hn_fin : ∃ t : Fin 4, n = 12 + (t : ℕ) := ⟨⟨n - 12, by omega⟩, by dsimp; omega⟩
  rcases hn_fin with ⟨t, rfl⟩
  rw [cyclicShiftWord_eq_pow_sum_digits, cyclicShiftWord_eq_pow_sum_digits]
  fin_cases t <;> decide

/-- Synchronization lemma for minimal strongly `(3, σ ^ j)`-repetitions: if `U = X₀ ++ X₁ ++ X₂`
with `X₁ = twistedWord (σ ^ j) X₀`, `X₂ = twistedWord ((σ ^ j) ^ 2) X₀`, and `1 < X₀.length` is a
minimal-length strongly `(3, σ ^ j)`-repetition in `cyclicShiftWord σ a₀` (`3 ≤ Fintype.card α`,
`σ.IsCycleOn Set.univ`), then `X₀.length` is even and there exist words `Y₀, Y₁, Y₂` of length
`X₀.length / 2` such that `X₀ = expandWord Y₀`, `X₁ = expandWord Y₁`, `X₂ = expandWord Y₂`, and
`Y₀ ++ Y₁ ++ Y₂` is a factor of `cyclicShiftWord σ a₀`. -/
theorem cyclicShiftWord_synchronization {α : Type*} [Fintype α]
    (hcard : 3 ≤ Fintype.card α) {σ : Equiv.Perm α} (hσ : σ.IsCycleOn Set.univ) (a₀ : α)
    {j : ℕ} {U X₀ : List α} (hU_fac : List.IsFactorOfInf U (cyclicShiftWord σ a₀))
    (hU_min : ∀ V : List α, List.IsFactorOfInf V (cyclicShiftWord σ a₀) →
      IsStronglyRepetition 3 (σ ^ j) V → U.length ≤ V.length)
    (hm : 1 < X₀.length)
    (hU_eq : U = X₀ ++ twistedWord (σ ^ j) X₀ ++ twistedWord ((σ ^ j) ^ 2) X₀) :
    Even X₀.length ∧ ∃ Y₀ Y₁ Y₂ : List α,
      Y₀.length = X₀.length / 2 ∧ Y₁.length = X₀.length / 2 ∧ Y₂.length = X₀.length / 2 ∧
      X₀ = (cyclicShiftMorphism σ).expandWord Y₀ ∧
      twistedWord (σ ^ j) X₀ = (cyclicShiftMorphism σ).expandWord Y₁ ∧
      twistedWord ((σ ^ j) ^ 2) X₀ = (cyclicShiftMorphism σ).expandWord Y₂ ∧
      List.IsFactorOfInf (Y₀ ++ Y₁ ++ Y₂) (cyclicShiftWord σ a₀) := by
  have hU_rep : IsStronglyRepetition 3 (σ ^ j) U :=
    isStronglyRepetition_three_iff.mpr ⟨X₀, by omega, hU_eq⟩
  have hlen : U.length = 3 * X₀.length := by
    rw [hU_eq, List.length_append, List.length_append, length_twistedWord, length_twistedWord]
    omega
  obtain ⟨r, hr⟩ := hU_fac
  rw [hlen] at hr
  have hrep_slice : IsStronglyRepetition 3 (σ ^ j)
      (List.infSlice (cyclicShiftWord σ a₀) r (3 * X₀.length)) := hr ▸ hU_rep
  obtain ⟨heven, hcases⟩ :=
    cyclicShiftWord_synchronization_dichotomy hcard hσ a₀ hm hrep_slice
  refine ⟨heven, ?_⟩
  rcases hcases with ⟨_, Y₀, Y₁, Y₂, h0, h1, h2, hY_fac, hslice⟩ | ⟨_, hshorter⟩
  · have hm_eq : 2 * (X₀.length / 2) = X₀.length := by
      have hm_mod : X₀.length % 2 = 0 := Nat.even_iff.mp heven
      omega
    have hlenE0 : ((cyclicShiftMorphism σ).expandWord Y₀).length = X₀.length := by
      rw [TauCeti.UniformMorphism.length_expandWord, h0, hm_eq]
    have hlenE1 : ((cyclicShiftMorphism σ).expandWord Y₁).length =
        (twistedWord (σ ^ j) X₀).length := by
      rw [TauCeti.UniformMorphism.length_expandWord, h1, hm_eq, length_twistedWord]
    have htot :
        (X₀ ++ twistedWord (σ ^ j) X₀) ++ twistedWord ((σ ^ j) ^ 2) X₀ =
          ((cyclicShiftMorphism σ).expandWord Y₀ ++ (cyclicShiftMorphism σ).expandWord Y₁) ++
            (cyclicShiftMorphism σ).expandWord Y₂ :=
      hU_eq.symm.trans (hr.symm.trans hslice)
    have hlen01 :
        (X₀ ++ twistedWord (σ ^ j) X₀).length =
          ((cyclicShiftMorphism σ).expandWord Y₀ ++ (cyclicShiftMorphism σ).expandWord Y₁).length :=
      by rw [List.length_append, List.length_append, hlenE0, hlenE1]
    obtain ⟨h01, hX₂⟩ := List.append_inj htot hlen01
    obtain ⟨hX₀, hX₁⟩ := List.append_inj h01 hlenE0.symm
    exact ⟨Y₀, Y₁, Y₂, h0, h1, h2, hX₀, hX₁, hX₂, hY_fac⟩
  · exfalso
    have hle := hU_min _ ⟨r / 2 + 1, by simp⟩ hshorter
    simp only [hlen, List.length_infSlice] at hle
    omega

/-- Strong `(3, σ ^ j)`-avoidance over `ℕ`: for any finite alphabet `α` of size `N ≥ 3`,
single-cycle permutation `σ`, initial symbol `a₀ : α`, and exponent `j : ℕ` with
`¬ j ≡ 1 [MOD Fintype.card α]`, the infinite word `cyclicShiftWord σ a₀` is strongly
`(3, σ ^ j)`-free. Proved by infinite descent via `cyclicShiftWord_synchronization` and commutation
of `σ` with `σ ^ j`. -/
theorem cyclicShiftWord_isStronglyFreeInf_of_not_modEq {α : Type*} [Fintype α]
    (hcard : 3 ≤ Fintype.card α) {σ : Equiv.Perm α} (hσ : σ.IsCycleOn Set.univ) (a₀ : α)
    {j : ℕ} (hj : ¬ j ≡ 1 [MOD Fintype.card α]) :
    IsStronglyFreeInf 3 (σ ^ j) (cyclicShiftWord σ a₀) := by
  classical
  by_contra hnot
  rw [isStronglyFreeInf_iff] at hnot
  push Not at hnot
  have hex : ∃ n : ℕ, ∃ U : List α, U.length = n ∧
      List.IsFactorOfInf U (cyclicShiftWord σ a₀) ∧ IsStronglyRepetition 3 (σ ^ j) U := by
    rcases hnot with ⟨U, hfac, hrep⟩
    exact ⟨U.length, U, rfl, hfac, hrep⟩
  obtain ⟨U, hU_len, hU_fac, hU_rep⟩ := Nat.find_spec hex
  have hU_min : ∀ V : List α, List.IsFactorOfInf V (cyclicShiftWord σ a₀) →
      IsStronglyRepetition 3 (σ ^ j) V → U.length ≤ V.length := by
    intro V hV_fac hV_rep
    rw [hU_len]
    exact Nat.find_min' hex ⟨V, rfl, hV_fac, hV_rep⟩
  obtain ⟨X₀, hm1, hU_eq⟩ := isStronglyRepetition_three_iff.mp hU_rep
  by_cases hm_gt : 1 < X₀.length
  · obtain ⟨heven, Y₀, Y₁, Y₂, hY₀, hY₁, hY₂, hX₀, hX₁, hX₂, hY_fac⟩ :=
      cyclicShiftWord_synchronization hcard hσ a₀ hU_fac hU_min hm_gt hU_eq
    have hcomm₁ : Commute σ (σ ^ j) := Commute.pow_right (Commute.refl σ) j
    have hcomm₂ : Commute σ ((σ ^ j) ^ 2) := Commute.pow_right hcomm₁ 2
    have hY₁_eq : Y₁ = twistedWord (σ ^ j) Y₀ := by
      apply expandWord_cyclicShiftMorphism_injective σ
      rw [← hX₁, hX₀, twistedWord_expandWord_cyclicShiftMorphism hcomm₁]
    have hY₂_eq : Y₂ = twistedWord ((σ ^ j) ^ 2) Y₀ := by
      apply expandWord_cyclicShiftMorphism_injective σ
      rw [← hX₂, hX₀, twistedWord_expandWord_cyclicShiftMorphism hcomm₂]
    have hp1 : 1 ≤ Y₀.length := by omega
    have hY_rep : IsStronglyRepetition 3 (σ ^ j) (Y₀ ++ Y₁ ++ Y₂) :=
      isStronglyRepetition_three_iff.mpr ⟨Y₀, hp1, by rw [hY₁_eq, hY₂_eq]⟩
    have hle := hU_min (Y₀ ++ Y₁ ++ Y₂) hY_fac hY_rep
    have hlenU : U.length = 3 * X₀.length := by
      rw [hU_eq, List.length_append, List.length_append, length_twistedWord, length_twistedWord]
      omega
    have hlenY : (Y₀ ++ Y₁ ++ Y₂).length = 3 * (X₀.length / 2) := by
      rw [List.length_append, List.length_append, hY₀, hY₁, hY₂]
      omega
    omega
  · have hm_eq1 : X₀.length = 1 := by omega
    obtain ⟨r, hr⟩ := hU_fac
    have hlenU : U.length = 3 * 1 := by
      rw [hU_eq, List.length_append, List.length_append, length_twistedWord, length_twistedWord,
        hm_eq1]
    rw [hlenU] at hr
    exact not_strongly_repetition_three_base_one hσ a₀ hj r (hr ▸ hU_rep)

/-- Strong `(3, σ ^ j)`-avoidance for arbitrary integer exponents `j : ℤ`: for any finite alphabet
`α` of size `N ≥ 3`, single-cycle permutation `σ`, initial symbol `a₀ : α`, and integer `j : ℤ`
with `¬ j ≡ 1 [ZMOD Fintype.card α]`, the infinite word `cyclicShiftWord σ a₀` is strongly
`(3, σ ^ j)`-free. -/
theorem cyclicShiftWord_isStronglyFreeInf_zpow {α : Type*} [Fintype α]
    (hcard : 3 ≤ Fintype.card α) {σ : Equiv.Perm α} (hσ : σ.IsCycleOn Set.univ) (a₀ : α)
    {j : ℤ} (hj : ¬ j ≡ 1 [ZMOD Fintype.card α]) :
    IsStronglyFreeInf 3 (σ ^ j) (cyclicShiftWord σ a₀) := by
  let N : ℕ := Fintype.card α
  have hN_pos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast (by omega : 0 < N)
  let j₀ : ℕ := (j % (N : ℤ)).toNat
  have hj₀_cast : (j₀ : ℤ) = j % (N : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg j hN_pos.ne')
  have hj₀_zmod : (j₀ : ℤ) ≡ j [ZMOD N] := by
    rw [hj₀_cast]
    exact Int.mod_modEq j N
  have hpow_eq : σ ^ j = σ ^ j₀ := by
    have hfin : σ.IsCycleOn (Finset.univ : Finset α) := by simpa using hσ
    ext x
    rw [← zpow_natCast]
    exact ((hfin.zpow_apply_eq_zpow_apply (Finset.mem_univ x)).mpr
      (by simpa [N, Finset.card_univ] using hj₀_zmod.symm))
  have hj₀_not_mod : ¬ j₀ ≡ 1 [MOD N] := by
    intro hmod
    have hz : (j₀ : ℤ) ≡ (1 : ℕ) [ZMOD N] := Int.natCast_modEq_iff.mpr hmod
    exact hj (hj₀_zmod.symm.trans hz)
  rw [hpow_eq]
  exact cyclicShiftWord_isStronglyFreeInf_of_not_modEq hcard hσ a₀ hj₀_not_mod

/-- For a finite alphabet `α` of size `N = Fintype.card α ≥ 3`, a single-cycle permutation
`σ : Equiv.Perm α` (`σ.IsCycleOn Set.univ`), any initial symbol `a₀ : α`, and any `j : ℕ` with
`j < N` and `j ≠ 1`, the infinite cyclic shift word `cyclicShiftWord σ a₀` is strongly
`(3, σ ^ j)`-free. -/
theorem cyclicShiftWord_isStronglyFreeInf {α : Type*} [Fintype α]
    (hcard : 3 ≤ Fintype.card α) {σ : Equiv.Perm α} (hσ : σ.IsCycleOn Set.univ) (a₀ : α)
    {j : ℕ} (hjN : j < Fintype.card α) (hj_ne : j ≠ 1) :
    IsStronglyFreeInf 3 (σ ^ j) (cyclicShiftWord σ a₀) := by
  refine cyclicShiftWord_isStronglyFreeInf_of_not_modEq hcard hσ a₀ fun hmod ↦ ?_
  exact hj_ne (hmod.eq_of_lt_of_lt hjN (by omega))

/-- Sharpness of `j ≠ 1`: on `Fin 3` with `σ = Equiv.addRight 1` and `a₀ = 0`, the factor
`[2, 0, 1]` at index `6` is a strongly `(3, σ ^ 1)`-repetition of block length `1`. -/
theorem cyclicShiftWord_not_strongly_free_one :
    ¬ IsStronglyFreeInf 3 (Equiv.addRight (1 : Fin 3) ^ 1)
      (cyclicShiftWord (Equiv.addRight (1 : Fin 3)) 0) := by
  intro hfree
  have hfac : List.IsFactorOfInf
      (List.infSlice (cyclicShiftWord (Equiv.addRight (1 : Fin 3)) 0) 6 3)
      (cyclicShiftWord (Equiv.addRight (1 : Fin 3)) 0) :=
    List.isFactorOfInf_infSlice _ 6 3
  refine hfree _ hfac ?_
  rw [isStronglyRepetition_three_iff]
  refine ⟨[2], le_rfl, ?_⟩
  simp only [pow_one, List.infSlice_succ, List.infSlice_zero_right, List.nil_append,
    List.singleton_append]
  have hw6 : cyclicShiftWord (Equiv.addRight (1 : Fin 3)) 0 6 = 2 := by
    rw [cyclicShiftWord_eq_pow_sum_digits]
    decide
  have hw7 : cyclicShiftWord (Equiv.addRight (1 : Fin 3)) 0 7 = 0 := by
    rw [cyclicShiftWord_eq_pow_sum_digits]
    decide
  have hw8 : cyclicShiftWord (Equiv.addRight (1 : Fin 3)) 0 8 = 1 := by
    rw [cyclicShiftWord_eq_pow_sum_digits]
    decide
  rw [hw6, hw7, hw8]
  decide

/-- Counterexample showing that on `Fin 3` with `σ = Equiv.addRight 1` and `a₀ = 0`, the length-`3`
factor starting at index `1` of `cyclicShiftWord σ 0` is `[1, 1, 2]`, which is not of the form
`[x, σ x, σ^2 x]` for any `x : Fin 3`. -/
theorem erratum_case1_length_three_factor_counterexample :
    List.IsFactorOfInf ([1, 1, 2] : List (Fin 3))
        (cyclicShiftWord (Equiv.addRight (1 : Fin 3)) 0) ∧
      ∀ x : Fin 3, ([1, 1, 2] : List (Fin 3)) ≠
        [x, Equiv.addRight (1 : Fin 3) x, (Equiv.addRight (1 : Fin 3) ^ 2) x] := by
  refine ⟨⟨1, ?_⟩, ?_⟩
  · have hw1 : cyclicShiftWord (Equiv.addRight (1 : Fin 3)) 0 1 = 1 := by
      rw [cyclicShiftWord_eq_pow_sum_digits]; decide
    have hw2 : cyclicShiftWord (Equiv.addRight (1 : Fin 3)) 0 2 = 1 := by
      rw [cyclicShiftWord_eq_pow_sum_digits]; decide
    have hw3 : cyclicShiftWord (Equiv.addRight (1 : Fin 3)) 0 3 = 2 := by
      rw [cyclicShiftWord_eq_pow_sum_digits]; decide
    simp only [List.length_cons, List.length_nil, List.infSlice_succ, List.infSlice_zero_right,
      List.nil_append, List.singleton_append]
    rw [hw1, hw2, hw3]
    rfl
  · intro x
    fin_cases x <;> decide

end AvoidanceTheorems

end Papers.arxiv_2505_11403
