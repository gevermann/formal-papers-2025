module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pablo Serra, "On the Number of Words of Length $N$ over a Three-Letter Alphabet",
arXiv:2512.22362 (v3), https://arxiv.org/abs/2512.22362v3. Original paper copyright (c) 2026
Pablo Serra, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.Multinomial.Trinomial
public import Papers.arxiv_2512_22362.MultinomialProfiles

import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases

/-!
# Trinomial Sum Counts for Mod-3 Three-Letter Word Classes (`3 ∣ N`)

This module formalizes the trinomial sum counts $C_{000}(n), C_{111}(n), C_{222}(n), C_{210}(n)$
(denoted `countA`–`countD`) from Section 1 (`SERRA-three_letters_alphabet.tex`, lines 118–205) of
Pablo Serra's paper *On the Number of Words of Length $N$ over a Three-Letter Alphabet*
(`arXiv:2512.22362v3`), proves that each equals the cardinality of the corresponding word class
(`IsCaseA`–`IsCaseD`), derives the total sum $C_A(n) + C_B(n) + C_C(n) + C_D(n) = 3^{3n}$
(line 191), and records the initial values used in Section 2.

## Main declarations

* `Papers.arxiv_2512_22362.countA`, `Papers.arxiv_2512_22362.countB`,
  `Papers.arxiv_2512_22362.countC`, `Papers.arxiv_2512_22362.countD`:
  trinomial-sum definitions of $C_{000}, C_{111}, C_{222}, C_{210}$.
* `Papers.arxiv_2512_22362.card_isCaseA_eq_countA`,
  `Papers.arxiv_2512_22362.card_isCaseB_eq_countB`,
  `Papers.arxiv_2512_22362.card_isCaseC_eq_countC`,
  `Papers.arxiv_2512_22362.card_isCaseD_eq_countD`: exact equality between word counts in each
  class and the trinomial sums $C_\alpha(n)$.
* `Papers.arxiv_2512_22362.countA_add_countB_add_countC_add_countD`: total sum identity
  `countA n + countB n + countC n + countD n = 3 ^ (3 * n)` (line 191).
* `Papers.arxiv_2512_22362.countA_zero`–`Papers.arxiv_2512_22362.countD_two`:
  exact initial evaluations at `n ≤ 4`.

## Source correspondence

* Section 1 (lines 125–205): `Papers.arxiv_2512_22362.countA`–`countD`,
  `Papers.arxiv_2512_22362.card_isCaseA_eq_countA`–`card_isCaseD_eq_countD`,
  `Papers.arxiv_2512_22362.countA_add_countB_add_countC_add_countD`.
* Section 2.2 and
  Section 2.3 (lines 397–525): `Papers.arxiv_2512_22362.countA_zero`–`countD_two`.
-/

namespace Papers.arxiv_2512_22362

open scoped Nat
open PaperLib

public section

/-! ### Trinomial sum definitions `countA`, `countB`, `countC`, `countD` -/

/-- The Case A count $C_A(n) = \sum_{k_1+k_2+k_3=n} \binom{3n}{3k_1, 3k_2, 3k_3}$ for
$n \in \mathbb{N}_0$. -/
def countA (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.finAntidiagonal 3 n, Nat.trinomial (3 * n) (3 * k 0) (3 * k 1)

/-- The Case B count $C_B(n) = \sum_{k_1+k_2+k_3=n-1} \binom{3n}{3k_1+1, 3k_2+1, 3k_3+1}$ for
$n \ge 1$, with $C_B(0) = 0$. -/
def countB (n : ℕ) : ℕ :=
  if n = 0 then 0 else
    ∑ k ∈ Finset.finAntidiagonal 3 (n - 1), Nat.trinomial (3 * n) (3 * k 0 + 1) (3 * k 1 + 1)

/-- The Case C count $C_C(n) = \sum_{k_1+k_2+k_3=n-2} \binom{3n}{3k_1+2, 3k_2+2, 3k_3+2}$ for
$n \ge 2$, with $C_C(0) = C_C(1) = 0$. -/
def countC (n : ℕ) : ℕ :=
  if n < 2 then 0 else
    ∑ k ∈ Finset.finAntidiagonal 3 (n - 2), Nat.trinomial (3 * n) (3 * k 0 + 2) (3 * k 1 + 2)

/-- The Case D count $C_D(n) = 6 \sum_{k_1+k_2+k_3=n-1} \binom{3n}{3k_1, 3k_2+1, 3k_3+2}$ for
$n \ge 1$, with $C_D(0) = 0$. -/
def countD (n : ℕ) : ℕ :=
  if n = 0 then 0 else
    6 * ∑ k ∈ Finset.finAntidiagonal 3 (n - 1), Nat.trinomial (3 * n) (3 * k 0) (3 * k 1 + 1)

/-- Unfolding formula for `countA`. -/
theorem countA_def (n : ℕ) :
    countA n = ∑ k ∈ Finset.finAntidiagonal 3 n, Nat.trinomial (3 * n) (3 * k 0) (3 * k 1) := by
  rfl

/-- Unfolding formula for `countB`. -/
theorem countB_def (n : ℕ) :
    countB n = if n = 0 then 0 else
      ∑ k ∈ Finset.finAntidiagonal 3 (n - 1),
        Nat.trinomial (3 * n) (3 * k 0 + 1) (3 * k 1 + 1) := by
  rfl

/-- Unfolding formula for `countC`. -/
theorem countC_def (n : ℕ) :
    countC n = if n < 2 then 0 else
      ∑ k ∈ Finset.finAntidiagonal 3 (n - 2),
        Nat.trinomial (3 * n) (3 * k 0 + 2) (3 * k 1 + 2) := by
  rfl

/-- Unfolding formula for `countD`. -/
theorem countD_def (n : ℕ) :
    countD n = if n = 0 then 0 else
      6 * ∑ k ∈ Finset.finAntidiagonal 3 (n - 1),
        Nat.trinomial (3 * n) (3 * k 0) (3 * k 1 + 1) := by
  rfl

@[simp, grind =] theorem countB_zero : countB 0 = 0 := by simp [countB_def]
@[simp, grind =] theorem countC_zero : countC 0 = 0 := by simp [countC_def]
@[simp, grind =] theorem countC_one : countC 1 = 0 := by simp [countC_def]
@[simp, grind =] theorem countD_zero : countD 0 = 0 := by simp [countD_def]

/-- Expression of `countA n` (Section 1, lines 199–203) in terms of `Nat.multinomial`. -/
theorem countA_eq_sum_multinomial (n : ℕ) :
    countA n =
      ∑ k ∈ Finset.finAntidiagonal 3 n,
        Nat.multinomial Finset.univ (fun i : Fin 3 ↦ 3 * k i) := by
  rw [countA_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_finAntidiagonal, Fin.sum_univ_three] at hk
  have hle : 3 * k 0 + 3 * k 1 ≤ 3 * n := by omega
  rw [Nat.trinomial_eq_multinomial hle]
  refine Nat.multinomial_congr fun i _ ↦ ?_
  fin_cases i
  · simp
  · simp
  · simp; omega

/-- Expression of `countB n` (Section 1, lines 199–203) in terms of `Nat.multinomial` for
`1 ≤ n`. -/
theorem countB_eq_sum_multinomial {n : ℕ} (hn : 1 ≤ n) :
    countB n =
      ∑ k ∈ Finset.finAntidiagonal 3 (n - 1),
        Nat.multinomial Finset.univ (fun i : Fin 3 ↦ 3 * k i + 1) := by
  rw [countB_def, ite_eq_right (by omega)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_finAntidiagonal, Fin.sum_univ_three] at hk
  have hle : (3 * k 0 + 1) + (3 * k 1 + 1) ≤ 3 * n := by omega
  rw [Nat.trinomial_eq_multinomial hle]
  refine Nat.multinomial_congr fun i _ ↦ ?_
  fin_cases i
  · simp
  · simp
  · simp; omega

/-- Expression of `countC n` (Section 1, lines 199–203) in terms of `Nat.multinomial` for
`2 ≤ n`. -/
theorem countC_eq_sum_multinomial {n : ℕ} (hn : 2 ≤ n) :
    countC n =
      ∑ k ∈ Finset.finAntidiagonal 3 (n - 2),
        Nat.multinomial Finset.univ (fun i : Fin 3 ↦ 3 * k i + 2) := by
  rw [countC_def, ite_eq_right (by omega)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_finAntidiagonal, Fin.sum_univ_three] at hk
  have hle : (3 * k 0 + 2) + (3 * k 1 + 2) ≤ 3 * n := by omega
  rw [Nat.trinomial_eq_multinomial hle]
  refine Nat.multinomial_congr fun i _ ↦ ?_
  fin_cases i
  · simp
  · simp
  · simp; omega

/-- Expression of `countD n` (Section 1, lines 199–203) in terms of `Nat.multinomial` for
`1 ≤ n`. -/
theorem countD_eq_sum_multinomial {n : ℕ} (hn : 1 ≤ n) :
    countD n =
      6 * ∑ k ∈ Finset.finAntidiagonal 3 (n - 1),
        Nat.multinomial Finset.univ ![3 * k 0, 3 * k 1 + 1, 3 * k 2 + 2] := by
  rw [countD_def, ite_eq_right (by omega)]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_finAntidiagonal, Fin.sum_univ_three] at hk
  have hle : 3 * k 0 + (3 * k 1 + 1) ≤ 3 * n := by omega
  rw [Nat.trinomial_eq_multinomial hle]
  refine Nat.multinomial_congr fun i _ ↦ ?_
  fin_cases i
  · simp
  · simp
  · simp; omega

/-! ### Equivalence between word-class cardinalities and `countA`–`countD` -/

private lemma card_words_filter_profile (n : ℕ) (P : (Fin 3 → ℕ) → Prop) [DecidablePred P] :
    Fintype.card { w : Fin (3 * n) → Fin 3 // P (letterCount w) } =
      ∑ c ∈ (Finset.finAntidiagonal 3 (3 * n)).filter P, Nat.multinomial Finset.univ c := by
  classical
  let e :
      { w : Fin (3 * n) → Fin 3 // P (letterCount w) } ≃
        Σ c : { c // c ∈ (Finset.finAntidiagonal 3 (3 * n)).filter P },
          { w : Fin (3 * n) → Fin 3 // ∀ i, letterCount w i = c.1 i } :=
    { toFun := fun w ↦
        ⟨⟨letterCount w.1, Finset.mem_filter.mpr
          ⟨Finset.mem_finAntidiagonal.mpr (sum_letterCount w.1), w.2⟩⟩, w.1, fun _ ↦ rfl⟩
      invFun := fun p ↦ ⟨p.2.1, by
        have hlc : letterCount p.2.1 = p.1.1 := funext p.2.2
        rw [hlc]
        exact (Finset.mem_filter.mp p.1.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨c, hc⟩, ⟨w, hw⟩⟩ ↦ by
        have hlc : letterCount w = c := funext hw
        subst hlc
        rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma, ← Finset.sum_coe_sort
    ((Finset.finAntidiagonal 3 (3 * n)).filter P)]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hc' : c.1 ∈ (Finset.finAntidiagonal 3 (3 * n)).filter P := c.2
  have hsum : ∑ i : Fin 3, c.1 i = 3 * n :=
    Finset.mem_finAntidiagonal.mp (Finset.mem_filter.mp hc').1
  exact card_words_with_letterCount_of_sum_eq hsum

private lemma card_words_subtype_congr {n : ℕ} (Q : (Fin (3 * n) → Fin 3) → Prop)
    [DecidablePred Q] (P : (Fin 3 → ℕ) → Prop) [DecidablePred P]
    (hiff : ∀ w : Fin (3 * n) → Fin 3, Q w ↔ P (letterCount w)) :
    Fintype.card { w : Fin (3 * n) → Fin 3 // Q w } =
      Fintype.card { w : Fin (3 * n) → Fin 3 // P (letterCount w) } :=
  Fintype.card_congr (Equiv.subtypeEquivRight hiff)

/-- The number of `3 * n`-letter words over a 3-letter alphabet in Case A equals `countA n`. -/
theorem card_isCaseA_eq_countA (n : ℕ) :
    Fintype.card { w : Fin (3 * n) → Fin 3 // IsCaseA w } = countA n := by
  rw [card_words_subtype_congr IsCaseA IsProfileA isCaseA_def]
  rw [card_words_filter_profile, countA_eq_sum_multinomial]
  refine (Finset.sum_bij (fun k _ i ↦ 3 * k i) ?_ ?_ ?_ ?_).symm
  · intro k hk
    rw [Finset.mem_finAntidiagonal] at hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_finAntidiagonal.mpr ?_,
      (isProfileA_iff _).mpr fun i ↦ dvd_mul_right 3 _⟩
    simp only [← Finset.mul_sum, hk]
  · intro k₁ _ k₂ _ h
    ext i
    have hi := congrFun h i
    omega
  · intro c hc
    obtain ⟨hc_sum, hcA⟩ := Finset.mem_filter.mp hc
    rw [Finset.mem_finAntidiagonal] at hc_sum
    have hcA' : ∀ i : Fin 3, 3 ∣ c i := (isProfileA_iff c).mp hcA
    refine ⟨fun i ↦ c i / 3, Finset.mem_finAntidiagonal.mpr ?_, ?_⟩
    · have hmul : 3 * ∑ i : Fin 3, c i / 3 = 3 * n := by
        rw [Finset.mul_sum, ← hc_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Nat.mul_div_cancel' (hcA' i)
      omega
    · ext i
      exact Nat.mul_div_cancel' (hcA' i)
  · intro _ _
    rfl

/-- The number of `3 * n`-letter words over a 3-letter alphabet in Case B equals `countB n`. -/
theorem card_isCaseB_eq_countB (n : ℕ) :
    Fintype.card { w : Fin (3 * n) → Fin 3 // IsCaseB w } = countB n := by
  rw [card_words_subtype_congr IsCaseB IsProfileB isCaseB_def]
  rw [card_words_filter_profile]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.mul_zero, countB_zero]
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    obtain ⟨hc_sum, hcB⟩ := Finset.mem_filter.mp hc
    rw [Finset.mem_finAntidiagonal, Fin.sum_univ_three] at hc_sum
    have := (isProfileB_iff c).mp hcB 0
    omega
  · rw [countB_eq_sum_multinomial hn]
    refine (Finset.sum_bij (fun k _ i ↦ 3 * k i + 1) ?_ ?_ ?_ ?_).symm
    · intro k hk
      rw [Finset.mem_finAntidiagonal, Fin.sum_univ_three] at hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_finAntidiagonal.mpr ?_,
        (isProfileB_iff _).mpr fun i ↦ ?_⟩
      · rw [Fin.sum_univ_three]
        omega
      · omega
    · intro k₁ _ k₂ _ h
      ext i
      have hi := congrFun h i
      omega
    · intro c hc
      obtain ⟨hc_sum, hcB⟩ := Finset.mem_filter.mp hc
      rw [Finset.mem_finAntidiagonal, Fin.sum_univ_three] at hc_sum
      have hcB' : ∀ i : Fin 3, c i % 3 = 1 := (isProfileB_iff c).mp hcB
      have hmod : ∀ i : Fin 3, 3 * (c i / 3) + 1 = c i := fun i ↦ by
        have := Nat.div_add_mod (c i) 3
        have := hcB' i
        omega
      refine ⟨fun i ↦ c i / 3, Finset.mem_finAntidiagonal.mpr ?_, funext hmod⟩
      rw [Fin.sum_univ_three]
      have := hmod 0; have := hmod 1; have := hmod 2
      omega
    · intro _ _
      rfl

/-- The number of `3 * n`-letter words over a 3-letter alphabet in Case C equals `countC n`. -/
theorem card_isCaseC_eq_countC (n : ℕ) :
    Fintype.card { w : Fin (3 * n) → Fin 3 // IsCaseC w } = countC n := by
  rw [card_words_subtype_congr IsCaseC IsProfileC isCaseC_def]
  rw [card_words_filter_profile]
  by_cases hn : n < 2
  · rw [countC_def, ite_eq_left hn]
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    obtain ⟨hc_sum, hcC⟩ := Finset.mem_filter.mp hc
    rw [Finset.mem_finAntidiagonal, Fin.sum_univ_three] at hc_sum
    have hcC' : ∀ i : Fin 3, c i % 3 = 2 := (isProfileC_iff c).mp hcC
    have h0 := hcC' 0; have h1 := hcC' 1; have h2 := hcC' 2
    have g0 : 2 ≤ c 0 := by omega
    have g1 : 2 ≤ c 1 := by omega
    have g2 : 2 ≤ c 2 := by omega
    omega
  · have hn2 : 2 ≤ n := Nat.le_of_not_lt hn
    rw [countC_eq_sum_multinomial hn2]
    refine (Finset.sum_bij (fun k _ i ↦ 3 * k i + 2) ?_ ?_ ?_ ?_).symm
    · intro k hk
      rw [Finset.mem_finAntidiagonal, Fin.sum_univ_three] at hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_finAntidiagonal.mpr ?_,
        (isProfileC_iff _).mpr fun i ↦ ?_⟩
      · rw [Fin.sum_univ_three]
        omega
      · omega
    · intro k₁ _ k₂ _ h
      ext i
      have hi := congrFun h i
      omega
    · intro c hc
      obtain ⟨hc_sum, hcC⟩ := Finset.mem_filter.mp hc
      rw [Finset.mem_finAntidiagonal, Fin.sum_univ_three] at hc_sum
      have hcC' : ∀ i : Fin 3, c i % 3 = 2 := (isProfileC_iff c).mp hcC
      have hmod : ∀ i : Fin 3, 3 * (c i / 3) + 2 = c i := fun i ↦ by
        have := Nat.div_add_mod (c i) 3
        have := hcC' i
        omega
      refine ⟨fun i ↦ c i / 3, Finset.mem_finAntidiagonal.mpr ?_, funext hmod⟩
      rw [Fin.sum_univ_three]
      have := hmod 0; have := hmod 1; have := hmod 2
      omega
    · intro _ _
      rfl

private lemma multinomial_comp_equiv (σ : Equiv.Perm (Fin 3)) (f : Fin 3 → ℕ) :
    Nat.multinomial Finset.univ (f ∘ σ) = Nat.multinomial Finset.univ f := by
  simp only [Nat.multinomial, Function.comp_apply]
  rw [Equiv.sum_comp σ f]
  congr 1
  exact Equiv.prod_comp σ (fun i ↦ (f i)!)

/-- The number of `3 * n`-letter words over a 3-letter alphabet in Case D equals `countD n`. -/
theorem card_isCaseD_eq_countD (n : ℕ) :
    Fintype.card { w : Fin (3 * n) → Fin 3 // IsCaseD w } = countD n := by
  rw [card_words_subtype_congr IsCaseD IsProfileD isCaseD_def]
  rw [card_words_filter_profile]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.mul_zero, countD_zero]
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    obtain ⟨hc_sum, hcD⟩ := Finset.mem_filter.mp hc
    rw [Finset.mem_finAntidiagonal, Fin.sum_univ_three] at hc_sum
    have h01 : c 0 % 3 = c 1 % 3 := by omega
    exact absurd ((isProfileD_iff c).mp hcD h01) (by decide)
  · rw [countD_eq_sum_multinomial hn]
    have hcard6 : (Finset.univ : Finset (Equiv.Perm (Fin 3))).card = 6 := by decide
    let S := (Finset.univ : Finset (Equiv.Perm (Fin 3))) ×ˢ Finset.finAntidiagonal 3 (n - 1)
    let g : Equiv.Perm (Fin 3) × (Fin 3 → ℕ) → (Fin 3 → ℕ) :=
      fun p i ↦ ![3 * p.2 0, 3 * p.2 1 + 1, 3 * p.2 2 + 2] (p.1 i)
    have hbij :
        ∑ p ∈ S, Nat.multinomial Finset.univ (g p) =
          ∑ c ∈ (Finset.finAntidiagonal 3 (3 * n)).filter IsProfileD,
            Nat.multinomial Finset.univ c := by
      refine Finset.sum_bij (fun p _ ↦ g p) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨_, hk⟩ := Finset.mem_product.mp hp
        rw [Finset.mem_finAntidiagonal, Fin.sum_univ_three] at hk
        refine Finset.mem_filter.mpr ⟨Finset.mem_finAntidiagonal.mpr ?_, ?_⟩
        · have hsum_perm :
              ∑ i : Fin 3, ![3 * p.2 0, 3 * p.2 1 + 1, 3 * p.2 2 + 2] (p.1 i) =
                ∑ i : Fin 3, ![3 * p.2 0, 3 * p.2 1 + 1, 3 * p.2 2 + 2] i :=
            Equiv.sum_comp p.1 ![3 * p.2 0, 3 * p.2 1 + 1, 3 * p.2 2 + 2]
          change ∑ i : Fin 3, ![3 * p.2 0, 3 * p.2 1 + 1, 3 * p.2 2 + 2] (p.1 i) = 3 * n
          rw [hsum_perm, Fin.sum_univ_three]
          dsimp
          omega
        · rw [isProfileD_iff]
          intro i j hij
          apply p.1.injective
          have hmod_vec : ∀ a b : Fin 3,
              (![3 * p.2 0, 3 * p.2 1 + 1, 3 * p.2 2 + 2] a) % 3 =
                (![3 * p.2 0, 3 * p.2 1 + 1, 3 * p.2 2 + 2] b) % 3 → a = b := by
            intro a b hab
            fin_cases a <;> fin_cases b <;> simp at hab ⊢
          exact hmod_vec (p.1 i) (p.1 j) hij
      · rintro ⟨σ₁, k₁⟩ _ ⟨σ₂, k₂⟩ _ h
        have hperm : σ₁ = σ₂ := by
          ext i
          have hi : g (σ₁, k₁) i % 3 = g (σ₂, k₂) i % 3 := congrArg (· % 3) (congrFun h i)
          have hmod_val : ∀ (σ : Equiv.Perm (Fin 3)) (k : Fin 3 → ℕ) (x : Fin 3),
              g (σ, k) x % 3 = (σ x : ℕ) := by
            intro σ k x
            dsimp [g]
            rcases Fin.eq_zero_or_eq_succ (σ x) with h0 | ⟨j, hj⟩
            · rw [h0]; simp
            · rcases Fin.eq_zero_or_eq_succ j with hj0 | ⟨j', hj'⟩
              · rw [hj, hj0]; simp
              · have hj'0 : j' = 0 := Subsingleton.elim j' 0
                rw [hj, hj', hj'0]; simp
          rw [hmod_val, hmod_val] at hi
          exact hi
        subst hperm
        refine Prod.ext rfl (funext fun i ↦ ?_)
        have hi := congrFun h (σ₁.symm i)
        dsimp [g] at hi
        simp only [Equiv.apply_symm_apply] at hi
        fin_cases i
        · change 3 * k₁ 0 = 3 * k₂ 0 at hi; change k₁ 0 = k₂ 0; omega
        · change 3 * k₁ 1 + 1 = 3 * k₂ 1 + 1 at hi; change k₁ 1 = k₂ 1; omega
        · change 3 * k₁ 2 + 2 = 3 * k₂ 2 + 2 at hi; change k₁ 2 = k₂ 2; omega
      · intro c hc
        obtain ⟨hc_sum, hcD⟩ := Finset.mem_filter.mp hc
        rw [Finset.mem_finAntidiagonal, Fin.sum_univ_three] at hc_sum
        have hcD' : Function.Injective (fun i : Fin 3 ↦ c i % 3) := (isProfileD_iff c).mp hcD
        have hmods : Function.Bijective
            (fun i : Fin 3 ↦ (⟨c i % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)) :=
          (Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun i j hij ↦ hcD' (congrArg Fin.val hij), rfl⟩
        let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective _ hmods
        let k : Fin 3 → ℕ := fun j ↦ c (σ.symm j) / 3
        have hmod_symm : ∀ r : Fin 3, c (σ.symm r) % 3 = (r : ℕ) := fun r ↦ by
          have hs : σ (σ.symm r) = r := σ.apply_symm_apply r
          exact congrArg Fin.val hs
        have hk_sum : ∑ j : Fin 3, k j = n - 1 := by
          have hsum_c : ∑ j : Fin 3, c (σ.symm j) = 3 * n := by
            rw [Equiv.sum_comp σ.symm c, Fin.sum_univ_three]
            exact hc_sum
          have hmod0 := hmod_symm 0
          have hmod1 := hmod_symm 1
          have hmod2 := hmod_symm 2
          rw [Fin.sum_univ_three] at hsum_c ⊢
          dsimp [k]
          omega
        refine ⟨(σ, k),
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_finAntidiagonal.mpr hk_sum⟩, ?_⟩
        ext i
        dsimp [g, k]
        have hdiv : 3 * (c i / 3) + c i % 3 = c i := by omega
        have hσi : (σ i : ℕ) = c i % 3 := rfl
        rcases Fin.eq_zero_or_eq_succ (σ i) with hsi0 | ⟨j, hsij⟩
        · have heq : σ.symm 0 = i := by rw [← hsi0, σ.symm_apply_apply]
          rw [hsi0]; change 3 * (c (σ.symm 0) / 3) = c i
          rw [heq]; rw [hsi0] at hσi; omega
        · rcases Fin.eq_zero_or_eq_succ j with hj0 | ⟨j', hj'⟩
          · have hsi1 : σ i = 1 := by rw [hsij, hj0]; rfl
            have heq : σ.symm 1 = i := by rw [← hsi1, σ.symm_apply_apply]
            rw [hsi1]; change 3 * (c (σ.symm 1) / 3) + 1 = c i
            rw [heq]; rw [hsi1] at hσi; omega
          · have hj'0 : j' = 0 := Subsingleton.elim j' 0
            have hsi2 : σ i = 2 := by rw [hsij, hj', hj'0]; rfl
            have heq : σ.symm 2 = i := by rw [← hsi2, σ.symm_apply_apply]
            rw [hsi2]; change 3 * (c (σ.symm 2) / 3) + 2 = c i
            rw [heq]; rw [hsi2] at hσi; omega
      · intro _ _; rfl
    rw [← hbij, Finset.sum_product]
    have hconst : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 3))),
        ∑ k ∈ Finset.finAntidiagonal 3 (n - 1), Nat.multinomial Finset.univ (g (σ, k)) =
          ∑ k ∈ Finset.finAntidiagonal 3 (n - 1),
            Nat.multinomial Finset.univ ![3 * k 0, 3 * k 1 + 1, 3 * k 2 + 2] := by
      intro σ _
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact multinomial_comp_equiv σ ![3 * k 0, 3 * k 1 + 1, 3 * k 2 + 2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard6, smul_eq_mul]

/-- The four counts sum to the total number of `3 * n`-letter words over a 3-letter alphabet:
`countA n + countB n + countC n + countD n = 3 ^ (3 * n)`. -/
theorem countA_add_countB_add_countC_add_countD (n : ℕ) :
    countA n + countB n + countC n + countD n = 3 ^ (3 * n) := by
  rw [← card_isCaseA_eq_countA, ← card_isCaseB_eq_countB,
      ← card_isCaseC_eq_countC, ← card_isCaseD_eq_countD]
  have htot : Fintype.card (Fin (3 * n) → Fin 3) = 3 ^ (3 * n) := by simp
  rw [← htot]
  let e :
      (Fin (3 * n) → Fin 3) ≃
        { w : Fin (3 * n) → Fin 3 // IsCaseA w } ⊕
        { w : Fin (3 * n) → Fin 3 // IsCaseB w } ⊕
        { w : Fin (3 * n) → Fin 3 // IsCaseC w } ⊕
        { w : Fin (3 * n) → Fin 3 // IsCaseD w } :=
    { toFun := fun w ↦
        if hA : IsCaseA w then Sum.inl ⟨w, hA⟩
        else if hB : IsCaseB w then Sum.inr (Sum.inl ⟨w, hB⟩)
        else if hC : IsCaseC w then Sum.inr (Sum.inr (Sum.inl ⟨w, hC⟩))
        else Sum.inr (Sum.inr (Sum.inr ⟨w, by
          rcases word_mod_three_partition w with h | h | h | h
          · exact absurd h hA
          · exact absurd h hB
          · exact absurd h hC
          · exact h⟩))
      invFun := fun s ↦ match s with
        | Sum.inl w => w.1
        | Sum.inr (Sum.inl w) => w.1
        | Sum.inr (Sum.inr (Sum.inl w)) => w.1
        | Sum.inr (Sum.inr (Sum.inr w)) => w.1
      left_inv := fun w ↦ by
        dsimp
        split_ifs <;> rfl
      right_inv := fun s ↦ by
        rcases s with ⟨w, hA⟩ | ⟨w, hB⟩ | ⟨w, hC⟩ | ⟨w, hD⟩
        · dsimp only
          rw [dite_eq_left hA]
        · dsimp only
          have hdisj := isCase_pairwise_disjoint w
          have hnotA : ¬ IsCaseA w := fun hA ↦ hdisj.1 ⟨hA, hB⟩
          rw [dite_eq_right hnotA, dite_eq_left hB]
        · dsimp only
          have hdisj := isCase_pairwise_disjoint w
          have hnotA : ¬ IsCaseA w := fun hA ↦ hdisj.2.1 ⟨hA, hC⟩
          have hnotB : ¬ IsCaseB w := fun hB ↦ hdisj.2.2.2.1 ⟨hB, hC⟩
          rw [dite_eq_right hnotA, dite_eq_right hnotB, dite_eq_left hC]
        · dsimp only
          have hdisj := isCase_pairwise_disjoint w
          have hnotA : ¬ IsCaseA w := fun hA ↦ hdisj.2.2.1 ⟨hA, hD⟩
          have hnotB : ¬ IsCaseB w := fun hB ↦ hdisj.2.2.2.2.1 ⟨hB, hD⟩
          have hnotC : ¬ IsCaseC w := fun hC ↦ hdisj.2.2.2.2.2 ⟨hC, hD⟩
          rw [dite_eq_right hnotA, dite_eq_right hnotB, dite_eq_right hnotC] }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sum]
  omega

/-! ### Initial evaluations -/

/-- Initial value `C_A(0) = 1` (Section 1, lines 125–130). -/
theorem countA_zero : countA 0 = 1 := by simp only [countA_def, Nat.trinomial_def]; decide

/-- Initial value `C_A(1) = 3`. -/
theorem countA_one : countA 1 = 3 := by simp only [countA_def, Nat.trinomial_def]; decide

/-- Initial value `C_A(2) = 63`. -/
theorem countA_two : countA 2 = 63 := by simp only [countA_def, Nat.trinomial_def]; decide

/-- Initial value `C_A(3) = 2187`. -/
theorem countA_three : countA 3 = 2187 := by simp only [countA_def, Nat.trinomial_def]; decide

/-- Base evaluation `C_A(4) = 59535` (Section 2.3, lines 397–405). -/
theorem countA_four : countA 4 = 59535 := by simp only [countA_def, Nat.trinomial_def]; decide

/-- Initial value `C_B(1) = 6`. -/
theorem countB_one : countB 1 = 6 := by simp only [countB_def, Nat.trinomial_def]; decide

/-- Initial value `C_B(2) = 90`. -/
theorem countB_two : countB 2 = 90 := by simp only [countB_def, Nat.trinomial_def]; decide

/-- Initial value `C_B(3) = 2106`. -/
theorem countB_three : countB 3 = 2106 := by simp only [countB_def, Nat.trinomial_def]; decide

/-- Base evaluation `C_B(4) = 58806` (Section 2.3, lines 431–440). -/
theorem countB_four : countB 4 = 58806 := by simp only [countB_def, Nat.trinomial_def]; decide

/-- Initial value `C_C(2) = 90`. -/
theorem countC_two : countC 2 = 90 := by simp only [countC_def, Nat.trinomial_def]; decide

/-- Initial value `C_C(3) = 2268`. -/
theorem countC_three : countC 3 = 2268 := by simp only [countC_def, Nat.trinomial_def]; decide

/-- Base evaluation `C_C(4) = 58806` (Section 2.3, lines 475–485). -/
theorem countC_four : countC 4 = 58806 := by simp only [countC_def, Nat.trinomial_def]; decide

/-- Initial value `C_D(1) = 18`. -/
theorem countD_one : countD 1 = 18 := by simp only [countD_def, Nat.trinomial_def]; decide

/-- Base evaluation `C_D(2) = 486` (Section 2.3, lines 520–524). -/
theorem countD_two : countD 2 = 486 := by simp only [countD_def, Nat.trinomial_def]; decide

end

end Papers.arxiv_2512_22362
