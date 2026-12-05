module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chijul B. Tripathy, "The Strong Birthday
   Problem Revisited", arXiv:2510.26056, https://arxiv.org/abs/2510.26056. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_26056.Basic

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Sum

/-!
# Combinatorial Formula for the Strong Birthday Problem

Formalization of Section 2.1 of Chijul B. Tripathy,
*The Strong Birthday Problem Revisited* (`StrongBirthday.tex`).

Given $m$ days and $n$ people, `atLeastSingletonsCount m n j` formalizes the overcounting term
$M_{m,n,j} = \binom{m}{j} \binom{n}{j} j! (m - j)^{n - j}$ counting configurations where at
least a chosen subset $D$ of $j$ days are singleton birthdays, summed over all $j$-element
subsets $D$ of $\mathrm{Fin}\, m$. We establish the fixed-$D$ bijection
(`card_filter_subset_singletons_eq`) and the double-counting identity
(`sum_card_filter_subset_singletons_eq`), apply inclusion--exclusion via binomial inversion
(`card_filter_card_singletonDays_eq`) to obtain `exactSingletonsFormula`, specialize to $k = 0$
for the strong birthday event (`card_strongBirthday_eq_combinatorial`), derive the exact-singleton
and strong-birthday probability formulas (`sbpExactSingletonProb_eq_combinatorial`,
`sbpProb_eq_combinatorial`), and verify the $O(n)$ summation term count
(`combinatorialFormula_term_count_le`) together with small exact values.

## Main declarations

- `Papers.arxiv_2510_26056.atLeastSingletonsCount`,
  `Papers.arxiv_2510_26056.atLeastSingletonsCount_def`,
  `Papers.arxiv_2510_26056.atLeastSingletonsCount_zero`,
  `Papers.arxiv_2510_26056.atLeastSingletonsCount_eq_zero_of_lt_left`,
  `Papers.arxiv_2510_26056.atLeastSingletonsCount_eq_zero_of_lt_right`: the $M_{m,n,j}$ overcount
  term and its boundary vanishing identities.
- `Papers.arxiv_2510_26056.card_filter_subset_singletons_eq`,
  `Papers.arxiv_2510_26056.sum_card_filter_subset_singletons_eq`: fixed-subset singleton counting
  and the double-counting identity
  $\sum_{|D|=j} |C_D| = M_{m,n,j} = \sum_f \binom{|\mathrm{singletonDays}(f)|}{j}$.
- `Papers.arxiv_2510_26056.exactSingletonsFormula`,
  `Papers.arxiv_2510_26056.exactSingletonsFormula_def`,
  `Papers.arxiv_2510_26056.exactSingletonsFormula_eq_sum`,
  `Papers.arxiv_2510_26056.exactSingletonsFormula_eq_zero_of_lt`: the inclusion--exclusion closed
  form $N_{m,n,k}$.
- `Papers.arxiv_2510_26056.card_filter_card_singletonDays_eq`,
  `Papers.arxiv_2510_26056.instDecidablePredMemStrongBirthdayEvent`,
  `Papers.arxiv_2510_26056.card_strongBirthday_eq_combinatorial`: exact counts for $k$ singleton
  birthdays and for `strongBirthdayEvent`.
- `Papers.arxiv_2510_26056.sbpExactSingletonProb_eq_combinatorial`,
  `Papers.arxiv_2510_26056.sbpProb_eq_combinatorial`: exact-singleton and strong-birthday
  probability formulas for `1 ≤ m`.
- `Papers.arxiv_2510_26056.combinatorialFormula_term_count_le`,
  `Papers.arxiv_2510_26056.exactSingletonsFormula_two_two_zero`,
  `Papers.arxiv_2510_26056.exactSingletonsFormula_three_four_zero`,
  `Papers.arxiv_2510_26056.exactSingletonsFormula_three_four_two`,
  `Papers.arxiv_2510_26056.exactSingletonsFormula_two_three_four`,
  `Papers.arxiv_2510_26056.sbpProb_three_four_eq`: summation length bound and exact
  small-parameter witnesses.

## Source correspondence

- `StrongBirthday.tex` (`\label{subsec:combinatorialformula}`,
  lines 156--229):
  - Step 1 (lines 165--180): `Papers.arxiv_2510_26056.atLeastSingletonsCount`,
    `Papers.arxiv_2510_26056.card_filter_subset_singletons_eq`,
    `Papers.arxiv_2510_26056.sum_card_filter_subset_singletons_eq`.
  - Step 2 & `\label{eqn:inclusionExclusionFormula}` (lines 183--199):
    `Papers.arxiv_2510_26056.exactSingletonsFormula`,
    `Papers.arxiv_2510_26056.card_filter_card_singletonDays_eq`.
  - Step 3, & `\label{eqn:combinatorialFormulaForExactK}`
    (lines 158--160, 202--212): `Papers.arxiv_2510_26056.exactSingletonsFormula_eq_sum`,
    `Papers.arxiv_2510_26056.exactSingletonsFormula_eq_zero_of_lt`,
    `Papers.arxiv_2510_26056.card_strongBirthday_eq_combinatorial`.
  - `\label{eqn:probabilityFormulaForExactK}` (lines 216--219):
    `Papers.arxiv_2510_26056.sbpExactSingletonProb_eq_combinatorial`.
  - `\label{eqn:probabilityFormulaForSBP}` (lines 223--226):
    `Papers.arxiv_2510_26056.sbpProb_eq_combinatorial`.
  - Complexity analysis (line 228 & Table `\label{tab:complexity}`):
    `Papers.arxiv_2510_26056.combinatorialFormula_term_count_le`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2510_26056

/-! ### Step 1: Counting Configurations with at Least `j` Singleton Birthdays -/

section AtLeastSingletons

/-- The overcounting term `M_{m,n,j} = C(m, j) * C(n, j) * j! * (m - j) ^ (n - j)`, giving the
sum over all `j`-element day subsets `D` of the number of assignments `Fin n → Fin m` on which
every day in `D` is a singleton birthday. -/
def atLeastSingletonsCount (m n j : ℕ) : ℕ :=
  m.choose j * n.choose j * j.factorial * (m - j) ^ (n - j)

/-- Definitional unfolding of `atLeastSingletonsCount`. -/
theorem atLeastSingletonsCount_def (m n j : ℕ) :
    atLeastSingletonsCount m n j = m.choose j * n.choose j * j.factorial * (m - j) ^ (n - j) :=
  rfl

/-- With `j = 0`, `atLeastSingletonsCount m n 0` equals the total sample space size `m ^ n`. -/
@[simp]
theorem atLeastSingletonsCount_zero (m n : ℕ) :
    atLeastSingletonsCount m n 0 = m ^ n := by
  simp [atLeastSingletonsCount_def]

/-- `atLeastSingletonsCount m n j` vanishes whenever `m < j`. -/
theorem atLeastSingletonsCount_eq_zero_of_lt_left {m : ℕ} (n : ℕ) {j : ℕ} (hmj : m < j) :
    atLeastSingletonsCount m n j = 0 := by
  rw [atLeastSingletonsCount_def, Nat.choose_eq_zero_of_lt hmj]
  simp

/-- `atLeastSingletonsCount m n j` vanishes whenever `n < j`. -/
theorem atLeastSingletonsCount_eq_zero_of_lt_right (m : ℕ) {n j : ℕ} (hnj : n < j) :
    atLeastSingletonsCount m n j = 0 := by
  rw [atLeastSingletonsCount_def, Nat.choose_eq_zero_of_lt hnj]
  simp

private def peopleInDays {m n : ℕ} (D : Finset (Fin m)) (f : Fin n → Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ f i ∈ D

private lemma mem_peopleInDays {m n : ℕ} {D : Finset (Fin m)} {f : Fin n → Fin m} {i : Fin n} :
    i ∈ peopleInDays D f ↔ f i ∈ D := by
  simp [peopleInDays]

private lemma injOn_peopleInDays_of_forall_eq_one {m n : ℕ} {D : Finset (Fin m)}
    {f : Fin n → Fin m} (hf : ∀ d ∈ D, birthdayCount f d = 1) :
    Set.InjOn f (peopleInDays D f) := by
  intro i₁ hi₁ i₂ hi₂ hEq
  have hd : f i₁ ∈ D := (mem_peopleInDays.mp hi₁)
  have hcard : #(Finset.univ.filter fun x : Fin n ↦ f x = f i₁) = 1 := by
    rw [← birthdayCount_def]; exact hf (f i₁) hd
  have hm₁ : i₁ ∈ Finset.univ.filter (fun x : Fin n ↦ f x = f i₁) := by simp
  have hm₂ : i₂ ∈ Finset.univ.filter (fun x : Fin n ↦ f x = f i₁) := by
    simp [hEq.symm]
  exact Finset.card_le_one.mp hcard.le _ hm₁ _ hm₂

private lemma image_peopleInDays_eq_of_forall_eq_one {m n : ℕ} {D : Finset (Fin m)}
    {f : Fin n → Fin m} (hf : ∀ d ∈ D, birthdayCount f d = 1) :
    (peopleInDays D f).image f = D := by
  ext d
  simp only [Finset.mem_image, mem_peopleInDays]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact hi
  · intro hd
    have hpos : 0 < birthdayCount f d := by rw [hf d hd]; omega
    obtain ⟨i, hi⟩ := (birthdayCount_pos_iff_exists f d).mp hpos
    exact ⟨i, hi ▸ hd, hi⟩

private lemma card_peopleInDays_eq_of_forall_eq_one {m n : ℕ} {D : Finset (Fin m)}
    {f : Fin n → Fin m} (hf : ∀ d ∈ D, birthdayCount f d = 1) :
    #(peopleInDays D f) = #D := by
  conv_rhs => rw [← image_peopleInDays_eq_of_forall_eq_one hf]
  exact (Finset.card_image_of_injOn (injOn_peopleInDays_of_forall_eq_one hf)).symm

private noncomputable def fixedFiberEquiv {m n : ℕ} (D : Finset (Fin m)) (P : Finset (Fin n)) :
    {f : Fin n → Fin m // (∀ d ∈ D, birthdayCount f d = 1) ∧ peopleInDays D f = P} ≃
      (P ≃ D) × ({i : Fin n // i ∉ P} → {d : Fin m // d ∉ D}) where
  toFun := fun ⟨f, hf, hP⟩ ↦
    let toPD : P → D := fun ⟨i, hi⟩ ↦ ⟨f i, mem_peopleInDays.mp (hP ▸ hi)⟩
    let hbij : Function.Bijective toPD := by
      refine ⟨?_, ?_⟩
      · intro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ hEq
        have hfEq : f i₁ = f i₂ := congrArg Subtype.val hEq
        exact Subtype.ext (injOn_peopleInDays_of_forall_eq_one hf
          (hP ▸ hi₁) (hP ▸ hi₂) hfEq)
      · rintro ⟨d, hd⟩
        have hpos : 0 < birthdayCount f d := by rw [hf d hd]; omega
        obtain ⟨i, hi⟩ := (birthdayCount_pos_iff_exists f d).mp hpos
        have hiP : i ∈ P := hP ▸ mem_peopleInDays.mpr (hi ▸ hd)
        exact ⟨⟨i, hiP⟩, Subtype.ext hi⟩
    (Equiv.ofBijective toPD hbij,
      fun ⟨i, hi⟩ ↦ ⟨f i, fun hd ↦ hi (hP ▸ mem_peopleInDays.mpr hd)⟩)
  invFun := fun ⟨σ, r⟩ ↦
    let f : Fin n → Fin m := fun i ↦ if hi : i ∈ P then (σ ⟨i, hi⟩).1 else (r ⟨i, hi⟩).1
    have hP : peopleInDays D f = P := by
      ext i
      rw [mem_peopleInDays]
      by_cases hi : i ∈ P
      · simp only [f, dite_eq_left hi, hi, iff_true]
        exact (σ ⟨i, hi⟩).2
      · simp only [f, dite_eq_right hi, hi, iff_false]
        exact (r ⟨i, hi⟩).2
    have hf : ∀ d ∈ D, birthdayCount f d = 1 := by
      intro d hd
      let i₀ : Fin n := (σ.symm ⟨d, hd⟩).1
      have hfilt : (Finset.univ.filter fun i : Fin n ↦ f i = d) = {i₀} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hfi
          by_cases hi : i ∈ P
          · simp only [f, dite_eq_left hi] at hfi
            have hσ : σ ⟨i, hi⟩ = ⟨d, hd⟩ := Subtype.ext hfi
            have hsym := congrArg (fun x ↦ (σ.symm x).1) hσ
            simpa [i₀] using hsym
          · simp only [f, dite_eq_right hi] at hfi
            exact absurd (hfi ▸ hd) (r ⟨i, hi⟩).2
        · rintro rfl
          have hi₀ : i₀ ∈ P := (σ.symm ⟨d, hd⟩).2
          simp only [f, dite_eq_left hi₀]
          simp [i₀]
      rw [birthdayCount_def, hfilt, Finset.card_singleton]
    ⟨f, hf, hP⟩
  left_inv := fun ⟨f, _, _⟩ ↦ by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ P
    · simp only [dite_eq_left hi]; rfl
    · simp only [dite_eq_right hi]
  right_inv := fun ⟨σ, r⟩ ↦ by
    apply Prod.ext
    · ext ⟨i, hi⟩
      simp
    · funext ⟨i, hi⟩
      apply Subtype.ext
      simp [dite_eq_right hi]

private lemma card_fixedFiber_eq {m n j : ℕ} {D : Finset (Fin m)} (hD : #D = j)
    {P : Finset (Fin n)} (hP : #P = j) :
    #((Finset.univ.filter fun f : Fin n → Fin m ↦ ∀ d ∈ D, birthdayCount f d = 1).filter
        fun f ↦ peopleInDays D f = P) =
      j.factorial * (m - j) ^ (n - j) := by
  classical
  have hsub :
      #((Finset.univ.filter fun f : Fin n → Fin m ↦ ∀ d ∈ D, birthdayCount f d = 1).filter
          fun f ↦ peopleInDays D f = P) =
        Fintype.card
          {f : Fin n → Fin m // (∀ d ∈ D, birthdayCount f d = 1) ∧ peopleInDays D f = P} := by
    rw [Finset.filter_filter, Fintype.card_subtype]
  rw [hsub, Fintype.card_congr (fixedFiberEquiv D P), Fintype.card_prod]
  have hcardP : Fintype.card P = j := by simp [hP]
  have hcardD : Fintype.card D = j := by simp [hD]
  have he : P ≃ D := Fintype.equivOfCardEq (hcardP.trans hcardD.symm)
  have hperm : Fintype.card (P ≃ D) = j.factorial := by
    rw [Fintype.card_equiv he, hcardP]
  have hremP : Fintype.card {i : Fin n // i ∉ P} = n - j := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hP]
  have hremD : Fintype.card {d : Fin m // d ∉ D} = m - j := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hD]
  rw [hperm, Fintype.card_fun, hremP, hremD]

/-- Step 1 (fixed subset `D`): for any `j`-element subset `D` of `Fin m`, the number of
assignments `f : Fin n → Fin m` making every day in `D` a singleton birthday is
`n.choose j * j.factorial * (m - j) ^ (n - j)`. -/
theorem card_filter_subset_singletons_eq {m : ℕ} (n : ℕ) {j : ℕ} {D : Finset (Fin m)}
    (hD : #D = j) :
    #{f : Fin n → Fin m | ∀ d ∈ D, birthdayCount f d = 1} =
      n.choose j * j.factorial * (m - j) ^ (n - j) := by
  set S := Finset.univ.filter fun f : Fin n → Fin m ↦ ∀ d ∈ D, birthdayCount f d = 1
  have hmaps : ∀ f ∈ S, peopleInDays D f ∈ (Finset.univ : Finset (Fin n)).powersetCard j := by
    intro f hf
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [card_peopleInDays_eq_of_forall_eq_one (Finset.mem_filter.mp hf).2, hD]
  have hsum :
      #S = ∑ P ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
        #(S.filter fun f ↦ peopleInDays D f = P) :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hcongr :
      ∑ P ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
          #(S.filter fun f ↦ peopleInDays D f = P) =
        ∑ _P ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
          j.factorial * (m - j) ^ (n - j) := by
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    exact card_fixedFiber_eq hD (Finset.mem_powersetCard.mp hP).2
  rw [hsum, hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_assoc]

/-- Step 1 (sum over all `j`-subsets and double counting): summing `|C_D|` over all
`j`-element subsets `D` of `Fin m` equals `atLeastSingletonsCount m n j`, and also equals
`∑ f : Fin n → Fin m, (#(singletonDays f)).choose j`. -/
theorem sum_card_filter_subset_singletons_eq (m n j : ℕ) :
    (∑ D ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun D ↦ #D = j),
        #{f : Fin n → Fin m | ∀ d ∈ D, birthdayCount f d = 1}) = atLeastSingletonsCount m n j ∧
      (∑ D ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun D ↦ #D = j),
          #{f : Fin n → Fin m | ∀ d ∈ D, birthdayCount f d = 1}) =
        ∑ f : Fin n → Fin m, (#(singletonDays f)).choose j := by
  have hfilt :
      ((Finset.univ : Finset (Finset (Fin m))).filter fun D ↦ #D = j) =
        (Finset.univ : Finset (Fin m)).powersetCard j := by
    rw [Finset.powersetCard_eq_filter, Finset.powerset_univ]
  constructor
  · have hcongr :
        (∑ D ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun D ↦ #D = j),
            #{f : Fin n → Fin m | ∀ d ∈ D, birthdayCount f d = 1}) =
          ∑ _D ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun D ↦ #D = j),
            n.choose j * j.factorial * (m - j) ^ (n - j) :=
      Finset.sum_congr rfl fun D hD ↦
        card_filter_subset_singletons_eq n (Finset.mem_filter.mp hD).2
    rw [hcongr, Finset.sum_const, hfilt, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, atLeastSingletonsCount_def]
    ring
  · have hstep :
        (∑ D ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun D ↦ #D = j),
            #{f : Fin n → Fin m | ∀ d ∈ D, birthdayCount f d = 1}) =
          ∑ D ∈ (Finset.univ : Finset (Fin m)).powersetCard j,
            ∑ f : Fin n → Fin m, if D ⊆ singletonDays f then 1 else 0 := by
      rw [hfilt]
      refine Finset.sum_congr rfl fun D _ ↦ ?_
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      have hiff : (∀ d ∈ D, birthdayCount f d = 1) ↔ D ⊆ singletonDays f := by
        simp [Finset.subset_iff, mem_singletonDays_iff]
      simp [hiff]
    rw [hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hpow :
        (∑ D ∈ (Finset.univ : Finset (Fin m)).powersetCard j,
            if D ⊆ singletonDays f then 1 else 0) =
          #((singletonDays f).powersetCard j) := by
      rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
      congr 1
      ext D
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨fun ⟨hcard, hsub⟩ ↦ ⟨hsub, hcard⟩, fun ⟨hsub, hcard⟩ ↦ ⟨hcard, hsub⟩⟩
    rw [hpow, Finset.card_powersetCard]

end AtLeastSingletons

/-! ### Steps 2 & 3: Inclusion--Exclusion and Closed-Form Counting Formula -/

section ExactSingletons

/-- Closed-form inclusion--exclusion count `N_{m,n,k}` of assignments `Fin n → Fin m` with
exactly `k` singleton birthday days. -/
def exactSingletonsFormula (m n k : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc k (min m n),
    (-1 : ℤ) ^ (j - k) * (j.choose k : ℤ) * (atLeastSingletonsCount m n j : ℤ)

/-- Definitional unfolding of `exactSingletonsFormula`. -/
theorem exactSingletonsFormula_def (m n k : ℕ) :
    exactSingletonsFormula m n k =
      ∑ j ∈ Finset.Icc k (min m n),
        (-1 : ℤ) ^ (j - k) * (j.choose k : ℤ) * (atLeastSingletonsCount m n j : ℤ) :=
  rfl

/-- Expanded closed-form expression for `exactSingletonsFormula m n k`. -/
theorem exactSingletonsFormula_eq_sum (m n k : ℕ) :
    exactSingletonsFormula m n k =
      ∑ j ∈ Finset.Icc k (min m n),
        (-1 : ℤ) ^ (j - k) * (j.choose k : ℤ) * (m.choose j : ℤ) * (n.choose j : ℤ) *
          (j.factorial : ℤ) * ((m - j : ℕ) : ℤ) ^ (n - j) := by
  rw [exactSingletonsFormula_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [atLeastSingletonsCount_def]
  push_cast
  ring

/-- `exactSingletonsFormula m n k` vanishes whenever `min m n < k`. -/
theorem exactSingletonsFormula_eq_zero_of_lt {m n k : ℕ} (hk : min m n < k) :
    exactSingletonsFormula m n k = 0 := by
  rw [exactSingletonsFormula_def, Finset.Icc_eq_empty_of_lt hk, Finset.sum_empty]

private lemma card_singletonDays_le_min (m n : ℕ) (f : Fin n → Fin m) :
    #(singletonDays f) ≤ min m n := by
  refine le_min ?_ ?_
  · exact (Finset.card_le_univ (singletonDays f)).trans_eq (Fintype.card_fin m)
  · have hcap := two_mul_card_multiBirthdayDays_add_card_singletonDays_le f
    rw [Fintype.card_fin] at hcap
    omega

private lemma alternating_sum_Icc_choose (k s M : ℕ) (hs : s ≤ M) :
    (∑ j ∈ Finset.Icc k M,
        (-1 : ℤ) ^ (j - k) * (j.choose k : ℤ) * (s.choose j : ℤ)) =
      if s = k then 1 else 0 := by
  rcases lt_or_ge s k with hsk | hks
  · rw [ite_eq_right hsk.ne]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hkj : k ≤ j := (Finset.mem_Icc.mp hj).1
    rw [Nat.choose_eq_zero_of_lt (hsk.trans_le hkj)]
    simp
  · have hsub :
        (∑ j ∈ Finset.Icc k M,
            (-1 : ℤ) ^ (j - k) * (j.choose k : ℤ) * (s.choose j : ℤ)) =
          ∑ j ∈ Finset.Icc k s,
            (-1 : ℤ) ^ (j - k) * (j.choose k : ℤ) * (s.choose j : ℤ) := by
      refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hs) fun j hjM hjs ↦ ?_).symm
      have hkj : k ≤ j := (Finset.mem_Icc.mp hjM).1
      have hsj : s < j := by
        rw [Finset.mem_Icc] at hjs
        omega
      rw [Nat.choose_eq_zero_of_lt hsj]
      simp
    rw [hsub]
    have hmul :
        (∑ j ∈ Finset.Icc k s,
            (-1 : ℤ) ^ (j - k) * (j.choose k : ℤ) * (s.choose j : ℤ)) =
          (s.choose k : ℤ) *
            ∑ j ∈ Finset.Icc k s, (-1 : ℤ) ^ (j - k) * ((s - k).choose (j - k) : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hkj : k ≤ j := (Finset.mem_Icc.mp hj).1
      have hchoose : s.choose j * j.choose k = s.choose k * (s - k).choose (j - k) :=
        Nat.choose_mul hkj
      have hchooseZ :
          (j.choose k : ℤ) * (s.choose j : ℤ) =
            (s.choose k : ℤ) * ((s - k).choose (j - k) : ℤ) := by
        exact_mod_cast (mul_comm (j.choose k) (s.choose j)).trans hchoose
      calc
        (-1 : ℤ) ^ (j - k) * (j.choose k : ℤ) * (s.choose j : ℤ)
          = (-1 : ℤ) ^ (j - k) * ((j.choose k : ℤ) * (s.choose j : ℤ)) := by ring
        _ = (-1 : ℤ) ^ (j - k) * ((s.choose k : ℤ) * ((s - k).choose (j - k) : ℤ)) := by
            rw [hchooseZ]
        _ = (s.choose k : ℤ) * ((-1 : ℤ) ^ (j - k) * ((s - k).choose (j - k) : ℤ)) := by ring
    have hrange :
        (∑ j ∈ Finset.Icc k s, (-1 : ℤ) ^ (j - k) * ((s - k).choose (j - k) : ℤ)) =
          ∑ i ∈ Finset.range (s - k + 1), (-1 : ℤ) ^ i * ((s - k).choose i : ℤ) := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      have hlen : s + 1 - k = s - k + 1 := by omega
      rw [hlen]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    rw [hmul, hrange, Int.alternating_sum_range_choose]
    by_cases hsk_eq : s = k
    · subst hsk_eq
      simp
    · have hsub_ne : s - k ≠ 0 := by omega
      simp [hsk_eq, hsub_ne]

/-- Steps 2 & 3 (`\label{eqn:inclusionExclusionFormula}` and
`\label{eqn:combinatorialFormulaForExactK}`): for all `m n k : ℕ`, the number of assignments
`Fin n → Fin m` having exactly `k` singleton birthday days equals `exactSingletonsFormula m n k`. -/
theorem card_filter_card_singletonDays_eq (m n k : ℕ) :
    (#{f : Fin n → Fin m | #(singletonDays f) = k} : ℤ) = exactSingletonsFormula m n k := by
  have hatLeast :
      ∀ j : ℕ, (atLeastSingletonsCount m n j : ℤ) =
        ∑ f : Fin n → Fin m, ((#(singletonDays f)).choose j : ℤ) := by
    intro j
    have h := sum_card_filter_subset_singletons_eq m n j
    exact_mod_cast h.1.symm.trans h.2
  calc
    (#{f : Fin n → Fin m | #(singletonDays f) = k} : ℤ)
      = ∑ f : Fin n → Fin m, if #(singletonDays f) = k then (1 : ℤ) else 0 := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        split_ifs <;> simp
    _ = ∑ f : Fin n → Fin m, ∑ j ∈ Finset.Icc k (min m n),
          (-1 : ℤ) ^ (j - k) * (j.choose k : ℤ) * ((#(singletonDays f)).choose j : ℤ) := by
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        exact (alternating_sum_Icc_choose k (#(singletonDays f)) (min m n)
          (card_singletonDays_le_min m n f)).symm
    _ = ∑ j ∈ Finset.Icc k (min m n), ∑ f : Fin n → Fin m,
          (-1 : ℤ) ^ (j - k) * (j.choose k : ℤ) * ((#(singletonDays f)).choose j : ℤ) :=
        Finset.sum_comm
    _ = ∑ j ∈ Finset.Icc k (min m n),
          (-1 : ℤ) ^ (j - k) * (j.choose k : ℤ) * (atLeastSingletonsCount m n j : ℤ) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.mul_sum, hatLeast j]
    _ = exactSingletonsFormula m n k := (exactSingletonsFormula_def m n k).symm

/-- Membership in `strongBirthdayEvent ι κ` is decidable when `ι` and `κ` are finite and `κ`
has decidable equality. -/
instance instDecidablePredMemStrongBirthdayEvent {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] : DecidablePred (· ∈ strongBirthdayEvent ι κ) :=
  fun f ↦ decidable_of_iff (∀ d : κ, birthdayCount f d ≠ 1) mem_strongBirthdayEvent_iff.symm

/-- Setting `k = 0` counts `strongBirthdayEvent (Fin n) (Fin m)`: the number of assignments with
no singleton birthdays equals `exactSingletonsFormula m n 0`. -/
theorem card_strongBirthday_eq_combinatorial (m n : ℕ) :
    (#{f : Fin n → Fin m | f ∈ strongBirthdayEvent (Fin n) (Fin m)} : ℤ) =
      exactSingletonsFormula m n 0 := by
  have hcongr :
      (Finset.univ.filter fun f : Fin n → Fin m ↦ f ∈ strongBirthdayEvent (Fin n) (Fin m)) =
        Finset.univ.filter fun f : Fin n → Fin m ↦ #(singletonDays f) = 0 := by
    refine Finset.filter_congr fun f _ ↦ ?_
    rw [strongBirthdayEvent_eq_exactSingletonEvent_zero, mem_exactSingletonEvent_iff]
  rw [hcongr, card_filter_card_singletonDays_eq]

end ExactSingletons

/-! ### Probability Formulas and Complexity Term Count -/

section ProbabilityFormulas

/-- Combinatorial probability formula for having exactly `k` singleton birthdays when `1 ≤ m`. -/
theorem sbpExactSingletonProb_eq_combinatorial {m : ℕ} (hm : 1 ≤ m) (n k : ℕ) :
    sbpExactSingletonProb m n k = (exactSingletonsFormula m n k : ℝ) / (m : ℝ) ^ n := by
  rw [sbpExactSingletonProb_eq_card_div hm n k]
  congr 1
  rw [← Int.cast_natCast (#{f : Fin n → Fin m | #(singletonDays f) = k})]
  exact_mod_cast card_filter_card_singletonDays_eq m n k

/-- Closed-form combinatorial probability formula for the strong birthday problem when `1 ≤ m`. -/
theorem sbpProb_eq_combinatorial {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    sbpProb m n =
      (∑ j ∈ Finset.range (min m n + 1),
        (-1 : ℝ) ^ j * (m.choose j : ℝ) * (n.choose j : ℝ) * (j.factorial : ℝ) *
          ((m - j : ℕ) : ℝ) ^ (n - j)) / (m : ℝ) ^ n := by
  rw [sbpProb_eq_sbpExactSingletonProb_zero, sbpExactSingletonProb_eq_combinatorial hm n 0]
  congr 1
  rw [exactSingletonsFormula_eq_sum m n 0, ← Finset.Ico_add_one_right_eq_Icc,
    Nat.Ico_zero_eq_range, Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  push_cast
  ring

/-- The combinatorial formula sums over `min m n + 1` terms, which is at most `n + 1` terms
(`O(n)` under the unit-cost arithmetic model). -/
theorem combinatorialFormula_term_count_le (m n : ℕ) :
    (Finset.range (min m n + 1)).card = min m n + 1 ∧ min m n + 1 ≤ n + 1 :=
  ⟨Finset.card_range (min m n + 1), Nat.succ_le_succ (min_le_right m n)⟩

end ProbabilityFormulas

/-! ### Exact Small-Parameter Verification Witnesses -/

section Witnesses

/-- Exact combinatorial verification at `m = 2`, `n = 2`, `k = 0`: `N_{2,2,0} = 2`. -/
theorem exactSingletonsFormula_two_two_zero : exactSingletonsFormula 2 2 0 = 2 := by
  decide

/-- Exact combinatorial verification at `m = 3`, `n = 4`, `k = 0`: `N_{3,4,0} = 21`. -/
theorem exactSingletonsFormula_three_four_zero : exactSingletonsFormula 3 4 0 = 21 := by
  decide

/-- Exact combinatorial verification at `m = 3`, `n = 4`, `k = 2`: `N_{3,4,2} = 36`. -/
theorem exactSingletonsFormula_three_four_two : exactSingletonsFormula 3 4 2 = 36 := by
  decide

/-- Exact combinatorial verification beyond the support `min 2 3 < 4`: `N_{2,3,4} = 0`. -/
theorem exactSingletonsFormula_two_three_four : exactSingletonsFormula 2 3 4 = 0 := by
  decide

/-- Exact strong birthday probability at `m = 3`, `n = 4`: `sbpProb 3 4 = 7 / 27`. -/
theorem sbpProb_three_four_eq : sbpProb 3 4 = 7 / 27 := by
  rw [sbpProb_eq_sbpExactSingletonProb_zero,
    sbpExactSingletonProb_eq_combinatorial (by decide : 1 ≤ 3) 4 0,
    exactSingletonsFormula_three_four_zero]
  norm_num

end Witnesses

end Papers.arxiv_2510_26056

end
