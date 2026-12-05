module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaël Dillies, Matthew Johnson, Aleksandra
   Kowalska, "A Generalisation of Sperner's Theorem Using Weighted Chains", arXiv:2509.26493,
   https://arxiv.org/abs/2509.26493. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.ModularBinomialSum
public import Papers.arxiv_2509_26493.Defs

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Binomial Sums and Inner-Layer Weight Positivity in the Ternary Cube

This module establishes the closed-form evaluations and monotonicity inequalities for the
shifted figurate sums `figurateSumS` and `figurateSumSPrime`, unfolds the recursive auxiliary
function `ternaryAuxU` into the generalized-binomial double sums `ternaryG` and `ternaryF`, and
proves positivity of inner-layer ternary chain weights by induction via exact symmetry
identities and a three-term recurrence under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_26493.figurateSumS_eq_closed_form`,
  `Papers.arxiv_2509_26493.figurateSumSPrime_eq_symm`,
  `Papers.arxiv_2509_26493.figurateSumSPrime_eq_closed_form`,
  `Papers.arxiv_2509_26493.figurateSumS_ge_pred`,
  `Papers.arxiv_2509_26493.figurateSumS_gt_pred`.
- `Papers.arxiv_2509_26493.ternaryG`,
  `Papers.arxiv_2509_26493.ternaryAuxU_sub_eq_ternaryG_sub`,
  `Papers.arxiv_2509_26493.ternaryG_eq_ternaryF`.
- `Papers.arxiv_2509_26493.ternaryF_zero_B`, `Papers.arxiv_2509_26493.ternaryF_zero_B_pos`,
  `Papers.arxiv_2509_26493.ternaryF_zero_B_ge_pred`,
  `Papers.arxiv_2509_26493.ternaryF_zero_B_gt_pred`,
  `Papers.arxiv_2509_26493.ternaryAuxU_zero_right`,
  `Papers.arxiv_2509_26493.ternaryF_neg_one_of_gt`,
  `Papers.arxiv_2509_26493.ternaryF_zero_C_nonneg`,
  `Papers.arxiv_2509_26493.ternaryF_zero_C_eq_zero_iff`.
- `Papers.arxiv_2509_26493.ternaryF_symm`,
  `Papers.arxiv_2509_26493.ternaryF_add_pred_B_symm`,
  `Papers.arxiv_2509_26493.ternaryF_succ_n`, `Papers.arxiv_2509_26493.ternaryF_ge_pred`,
  `Papers.arxiv_2509_26493.ternaryF_eq_pred_iff`,
  `Papers.arxiv_2509_26493.ternaryF_gt_pred`,
  `Papers.arxiv_2509_26493.ternaryAuxU_sub_nonneg`,
  `Papers.arxiv_2509_26493.ternaryAuxU_sub_pos`.

## Source correspondence

Source file: `main.tex` (`arXiv:2509.26493`):

- `\label{s_closed_form}`, and
  `\label{s_closed_form_prime}` (lines 668–728): `figurateSumS_eq_closed_form`,
  `figurateSumS_ge_pred`, `figurateSumS_gt_pred`, `figurateSumSPrime_eq_symm`,
  `figurateSumSPrime_eq_closed_form`.
- `\label{x_minus_x_weight_lemma}` and `\label{x_minus_x_other_formula}` (lines 792–830 and
  1013–1148): `ternaryG`, `ternaryAuxU_sub_eq_ternaryG_sub`, `ternaryG_eq_ternaryF`.
- `\label{b_is_0}`, and the inductive positivity of
  `ternaryF` (lines 839–936 and 1100–1121): `ternaryF_zero_B`, `ternaryF_zero_B_pos`,
  `ternaryF_zero_B_ge_pred`, `ternaryF_zero_B_gt_pred`, `ternaryAuxU_zero_right`,
  `ternaryF_neg_one_of_gt`, `ternaryF_zero_C_nonneg`, `ternaryF_zero_C_eq_zero_iff`,
  `ternaryF_symm`, `ternaryF_add_pred_B_symm`, `ternaryF_succ_n`, `ternaryF_ge_pred`,
  `ternaryF_eq_pred_iff`, `ternaryF_gt_pred`, `ternaryAuxU_sub_nonneg`, `ternaryAuxU_sub_pos`.

## Formalization notes

See `Papers/arxiv_2509_26493/README.md` (`## Formalization Notes`) for documented counterexamples
formalized here: `counterexample_unshifted_figurate_sum`,
`counterexample_claim_s_difference_boundary`, `counterexample_ternaryF_lower_index`,
`counterexample_symmetry_lemma_literal`, and `counterexample_lemma25_k_eq_one`.
-/

public section

namespace Papers.arxiv_2509_26493

open scoped Finset

/-! ### Generalized binomial, trinomial, and triangular-sum helpers -/

private theorem ring_choose_neg_eq (r : ℤ) (s : ℕ) :
    Ring.choose (-r) s = (-1 : ℤ) ^ s * Ring.choose (r + (s : ℤ) - 1) s := by
  simp [Ring.choose_neg, Units.smul_def, Int.negOnePow_def]

private theorem ring_add_choose_range (r s : ℤ) (m : ℕ) :
    Ring.choose (r + s) m =
      ∑ i ∈ Finset.range (m + 1), Ring.choose r i * Ring.choose s (m - i) := by
  rw [Ring.add_choose_eq m (Commute.all r s)]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ Ring.choose r i * Ring.choose s j) m

private theorem sum_triangle_symm (b : ℕ) (f : ℕ → ℕ → ℤ) :
    (∑ j ∈ Finset.range (b + 1), ∑ i ∈ Finset.range (b - j + 1), f j i) =
      ∑ i ∈ Finset.range (b + 1), ∑ j ∈ Finset.range (b - i + 1), f j i := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun s _ ↦ ⟨s.2, s.1⟩) ?_ ?_ ?_ ?_
  · intro s hs; simp only [Finset.mem_sigma, Finset.mem_range] at hs ⊢; omega
  · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  · intro s hs; simp only [Finset.mem_sigma, Finset.mem_range] at hs
    exact ⟨⟨s.2, s.1⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, rfl⟩
  · intro _ _; rfl

private theorem sum_triangle_add (b : ℕ) (f : ℕ → ℕ → ℤ) :
    (∑ j ∈ Finset.range (b + 1), ∑ i ∈ Finset.range (b - j + 1), f (j + i) j) =
      ∑ h ∈ Finset.range (b + 1), ∑ j ∈ Finset.range (h + 1), f h j := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun s _ ↦ ⟨s.1 + s.2, s.1⟩) ?_ ?_ ?_ ?_
  · intro s hs; simp only [Finset.mem_sigma, Finset.mem_range] at hs ⊢; omega
  · intro ⟨j₁, i₁⟩ _ ⟨j₂, i₂⟩ _ h
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    obtain ⟨h1, rfl⟩ := h
    have : i₁ = i₂ := by omega
    subst this; rfl
  · intro s hs; simp only [Finset.mem_sigma, Finset.mem_range] at hs
    exact ⟨⟨s.2, s.1 - s.2⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega,
      Sigma.ext (by dsimp; omega) (heq_of_eq rfl)⟩
  · intro _ _; rfl

private theorem trinomial_symm_aux (n : ℕ) (a c : ℤ) :
    trinomial n a c = trinomial n c a := by
  rw [trinomial_def, trinomial_def]
  by_cases h : 0 ≤ a ∧ 0 ≤ c ∧ a + c ≤ (n : ℤ)
  · have h' : 0 ≤ c ∧ 0 ≤ a ∧ c + a ≤ (n : ℤ) := ⟨h.2.1, h.1, by omega⟩
    rw [ite_eq_left_iff.mpr fun hc ↦ (hc h).elim, ite_eq_left_iff.mpr fun hc ↦ (hc h').elim]
    norm_cast
    have h1 := Nat.choose_mul (n := n) (k := a.toNat + c.toNat) (s := c.toNat) (by omega)
    have h2 := Nat.choose_mul (n := n) (k := a.toNat + c.toNat) (s := a.toNat) (by omega)
    rw [Nat.add_sub_cancel_right] at h1; rw [Nat.add_sub_cancel_left] at h2
    rw [← h1, ← h2, Nat.choose_symm_add]
  · have h' : ¬ (0 ≤ c ∧ 0 ≤ a ∧ c + a ≤ (n : ℤ)) := by omega
    rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim, ite_eq_right_iff.mpr fun hc ↦ (h' hc).elim]

/-! ### Closed forms and positivity of shifted figurate sums -/

/-- Closed-form evaluation of the shifted figurate trinomial sum $S(d, a, c)$ when
$a + c \le n$. -/
theorem figurateSumS_eq_closed_form {n d a c : ℕ} (hac : a + c ≤ n) :
    figurateSumS n d (a : ℤ) (c : ℤ) =
      (n.choose c : ℤ) * Ring.choose ((n : ℤ) - (c : ℤ) - (d : ℤ) - 1) (n - a - c) := by
  rw [figurateSumS_def, ite_eq_right_iff.mpr (by omega)]
  simp only [Int.toNat_natCast]
  set r := n - a - c
  have hsum_bij :
      (∑ i ∈ Finset.Icc a (n - c),
        if (a : ℤ) ≤ (i : ℤ) then
          ((((i : ℤ) - (a : ℤ)).toNat + d).choose d : ℤ) * trinomial n (i : ℤ) (c : ℤ) *
            (-1 : ℤ) ^ ((i : ℤ) - (a : ℤ)).toNat
        else 0) =
      ∑ s ∈ Finset.range (r + 1),
        (n.choose c : ℤ) *
          (Ring.choose (-(d : ℤ) - 1) s * Ring.choose ((n - c : ℕ) : ℤ) (r - s)) := by
    refine Finset.sum_bij (fun i _ ↦ i - a) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
    · intro i₁ hi₁ i₂ hi₂ _; rw [Finset.mem_Icc] at hi₁ hi₂; omega
    · intro s hs; rw [Finset.mem_range] at hs
      exact ⟨a + s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      rw [Finset.mem_Icc] at hi
      have hai : (a : ℤ) ≤ (i : ℤ) := by exact_mod_cast hi.1
      rw [ite_eq_left_iff.mpr fun h ↦ (h hai).elim,
        show ((i : ℤ) - (a : ℤ)).toNat = i - a by omega, trinomial_natCast (by omega),
        ← Nat.choose_symm_add (a := i - a) (b := d), ← Nat.choose_symm hi.2,
        show n - c - i = r - (i - a) by omega]
      have hneg := ring_choose_neg_eq ((d : ℤ) + 1) (i - a)
      rw [show -((d : ℤ) + 1) = -(d : ℤ) - 1 by ring,
        show (d : ℤ) + 1 + ((i - a : ℕ) : ℤ) - 1 = ((i - a + d : ℕ) : ℤ) by omega,
        Ring.choose_natCast] at hneg
      rw [← Ring.choose_natCast (n - c) (r - (i - a)), hneg]
      ring
  rw [hsum_bij, ← Finset.mul_sum, ← ring_add_choose_range]
  congr 2; omega

/-- Symmetry between the upper figurate trinomial sum $S'$ and the lower sum $S$. -/
theorem figurateSumSPrime_eq_symm (n d : ℕ) (a c : ℤ) :
    figurateSumSPrime n d a c = figurateSumS n d c a := by
  rw [figurateSumSPrime_def, figurateSumS_def]
  split_ifs with h
  · rfl
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hc
    · rw [trinomial_symm_aux]
    · rfl

/-- Closed-form evaluation of the upper shifted figurate trinomial sum $S'(d, a, c)$ for
$a + c \le n$. -/
theorem figurateSumSPrime_eq_closed_form {n d a c : ℕ} (hac : a + c ≤ n) :
    figurateSumSPrime n d (a : ℤ) (c : ℤ) =
      (n.choose a : ℤ) * Ring.choose ((n : ℤ) - (a : ℤ) - (d : ℤ) - 1) (n - a - c) := by
  rw [figurateSumSPrime_eq_symm, figurateSumS_eq_closed_form (by omega)]
  congr 2; omega

private theorem figurateSumS_lt_of_pos_c {n d a c : ℕ} (hac : a + c ≤ n) (hcd : c + d ≤ a)
    (hc : 1 ≤ c) :
    figurateSumS n d ((a : ℤ) + 1) ((c : ℤ) - 1) < figurateSumS n d (a : ℤ) (c : ℤ) := by
  rw [show (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) by push_cast; rfl,
    show (c : ℤ) - 1 = ((c - 1 : ℕ) : ℤ) by omega,
    figurateSumS_eq_closed_form (by omega), figurateSumS_eq_closed_form hac]
  set r := n - a - c
  set m := n - c - d - 1
  rw [show n - (a + 1) - (c - 1) = r by omega,
    show (n : ℤ) - ((c - 1 : ℕ) : ℤ) - (d : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) by omega,
    show (n : ℤ) - (c : ℤ) - (d : ℤ) - 1 = (m : ℤ) by omega,
    Ring.choose_natCast, Ring.choose_natCast]
  norm_cast
  have hpos_prod : 0 < n.choose (c - 1) * m.choose r :=
    Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  have habs1 : n.choose c * c = n.choose (c - 1) * (n - (c - 1)) := by
    simpa [show c - 1 + 1 = c by omega] using Nat.choose_succ_right_eq n (c - 1)
  have habs2 : (m + 1).choose r * (m + 1 - r) = m.choose r * (m + 1) := by
    simpa [mul_comm] using (Nat.choose_mul_succ_eq m r).symm
  refine lt_of_mul_lt_mul_right ?_ (Nat.zero_le (c * (m + 1 - r)))
  calc
    (n.choose (c - 1) * (m + 1).choose r) * (c * (m + 1 - r))
        = (n.choose (c - 1) * m.choose r) * (c * (m + 1)) := by
          calc _ = (n.choose (c - 1) * ((m + 1).choose r * (m + 1 - r))) * c := by ring
            _ = _ := by rw [habs2]; ring
    _ < (n.choose (c - 1) * m.choose r) * ((n - (c - 1)) * (m + 1 - r)) := by
        refine Nat.mul_lt_mul_of_pos_left ?_ hpos_prod
        have : c ≤ m + 1 - r := by omega
        have : m + 1 < n - (c - 1) := by omega
        nlinarith
    _ = (n.choose c * m.choose r) * (c * (m + 1 - r)) := by
        calc _ = ((n.choose (c - 1) * (n - (c - 1))) * m.choose r) * (m + 1 - r) := by ring
          _ = _ := by rw [← habs1]; ring

/-- Non-strict step monotonicity $S(d, a + 1, c - 1) \le S(d, a, c)$ when $a + c \le n$ and
$c + d \le a$. -/
theorem figurateSumS_ge_pred {n d a c : ℕ} (hac : a + c ≤ n) (hcd : c + d ≤ a) :
    figurateSumS n d ((a : ℤ) + 1) ((c : ℤ) - 1) ≤ figurateSumS n d (a : ℤ) (c : ℤ) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rw [figurateSumS_def, ite_eq_left_iff.mpr fun h ↦ (h (Or.inl (by omega))).elim,
      figurateSumS_eq_closed_form hac]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
    by_cases hdn : n = d
    · subst hdn; obtain rfl : a = n := by omega
      simp
    · rw [show (n : ℤ) - (0 : ℕ) - (d : ℤ) - 1 = ((n - d - 1 : ℕ) : ℤ) by omega,
        Ring.choose_natCast]
      exact Nat.cast_nonneg _
  · exact le_of_lt (figurateSumS_lt_of_pos_c hac hcd hc)

/-- Strict step monotonicity $S(d, a + 1, c - 1) < S(d, a, c)$ when $a + c \le n$ and
$c + d < a$. -/
theorem figurateSumS_gt_pred {n d a c : ℕ} (hac : a + c ≤ n) (hcd : c + d < a) :
    figurateSumS n d ((a : ℤ) + 1) ((c : ℤ) - 1) < figurateSumS n d (a : ℤ) (c : ℤ) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rw [figurateSumS_def, ite_eq_left_iff.mpr fun h ↦ (h (Or.inl (by omega))).elim,
      figurateSumS_eq_closed_form hac,
      show (n : ℤ) - (0 : ℕ) - (d : ℤ) - 1 = ((n - d - 1 : ℕ) : ℤ) by omega,
      Ring.choose_natCast]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
    exact_mod_cast Nat.choose_pos (by omega)
  · exact figurateSumS_lt_of_pos_c hac (by omega) hc

/-- Concrete counterexample showing that the unshifted figurate sum with factor $P_1(i) = i$
instead of $P_1(i - a + 1) = i - a + 1$ differs from
$\binom{n}{c} \binom{n - c - d - 1}{n - a - c}$ at $n = 5$, $d = 1$, $a = 2$, $c = 1$. -/
theorem counterexample_unshifted_figurate_sum :
    (∑ i ∈ Finset.Icc (2 : ℕ) 4, (i : ℤ) * trinomial 5 (i : ℤ) 1 * (-1 : ℤ) ^ (i - 2)) ≠
      ((5 : ℕ).choose 1 : ℤ) * Ring.choose (5 - 1 - 1 - 1 : ℤ) (5 - 2 - 1) := by
  rw [show Ring.choose (5 - 1 - 1 - 1 : ℤ) (5 - 2 - 1) = ((2 : ℕ).choose 2 : ℤ) from
    Ring.choose_natCast 2 2]
  simp only [trinomial_def]
  decide

/-- Concrete boundary counterexample showing that $S(d, a, c) = S(d, a + 1, c - 1)$ at
$n = 2$, $d = 0$, $a = 0$, $c = 0$, where $a \ge c + d$ holds with equality. -/
theorem counterexample_claim_s_difference_boundary :
    figurateSumS 2 0 0 0 = figurateSumS 2 0 1 (-1) := by
  simp only [figurateSumS_def, trinomial_def]
  decide

/-! ### Double-sum formulae for inner-layer differences of $U$ -/

/-- Double sum $G_k(n, B, C)$ appearing in the closed-form expansion of inner-layer differences
$U(A, C) - U(A - k, C + k)$, equal to $0$ when $B < 0$ and summing
$\binom{l_C(c)}{j} \binom{n}{c + j} \binom{n - c - j - l_C(c) - 1}{B - j}$ over
$c \equiv C \pmod{k + 1}$ and $0 \le j \le B$. -/
def ternaryG (k n : ℕ) (B C : ℤ) : ℤ :=
  if B < 0 then 0
  else
    ∑ c ∈ (Finset.Icc (-B) (n : ℤ)).filter
        (fun c : ℤ ↦ c ≡ C [ZMOD ((k + 1 : ℕ) : ℤ)]),
      let l : ℤ := (C - c) / ((k + 1 : ℕ) : ℤ)
      ∑ j ∈ Finset.range (B.toNat + 1),
        Ring.choose l j *
          (if 0 ≤ c + (j : ℤ) ∧ c + (j : ℤ) ≤ (n : ℤ) then
            (n.choose (c + (j : ℤ)).toNat : ℤ)
          else 0) *
          Ring.choose ((n : ℤ) - c - (j : ℤ) - l - 1) (B.toNat - j)

theorem ternaryG_def (k n : ℕ) (B C : ℤ) :
    ternaryG k n B C =
      if B < 0 then 0
      else
        ∑ c ∈ (Finset.Icc (-B) (n : ℤ)).filter
            (fun c : ℤ ↦ c ≡ C [ZMOD ((k + 1 : ℕ) : ℤ)]),
          let l : ℤ := (C - c) / ((k + 1 : ℕ) : ℤ)
          ∑ j ∈ Finset.range (B.toNat + 1),
            Ring.choose l j *
              (if 0 ≤ c + (j : ℤ) ∧ c + (j : ℤ) ≤ (n : ℤ) then
                (n.choose (c + (j : ℤ)).toNat : ℤ)
              else 0) *
              Ring.choose ((n : ℤ) - c - (j : ℤ) - l - 1) (B.toNat - j) := by rfl

@[simp]
theorem ternaryG_of_neg {k n : ℕ} {B C : ℤ} (hB : B < 0) : ternaryG k n B C = 0 := by
  rw [ternaryG_def]; split_ifs; rfl

private def chooseNat (n : ℕ) (x : ℤ) : ℤ :=
  if 0 ≤ x ∧ x ≤ (n : ℤ) then (n.choose x.toNat : ℤ) else 0

private theorem chooseNat_of_invalid {n : ℕ} {x : ℤ} (h : ¬ (0 ≤ x ∧ x ≤ (n : ℤ))) :
    chooseNat n x = 0 :=
  ite_eq_right_iff.mpr fun hx ↦ (h hx).elim

private theorem chooseNat_mul_ring_choose_eq_trinomial (n m : ℕ) (x y : ℤ)
    (hxy : x + y + (m : ℤ) = (n : ℤ)) :
    chooseNat n x * Ring.choose ((n : ℤ) - x) m = trinomial n x y := by
  by_cases hx : 0 ≤ x ∧ x ≤ (n : ℤ)
  · rw [chooseNat, ite_eq_left_iff.mpr fun h ↦ (h hx).elim,
      show (n : ℤ) - x = ((n - x.toNat : ℕ) : ℤ) by omega, Ring.choose_natCast]
    by_cases hy : 0 ≤ y
    · have hmem : 0 ≤ y ∧ 0 ≤ x ∧ y + x ≤ (n : ℤ) := ⟨hy, hx.1, by omega⟩
      rw [trinomial_symm_aux, trinomial_def, ite_eq_left_iff.mpr fun h ↦ (h hmem).elim,
        show m = n - x.toNat - y.toNat by omega, Nat.choose_symm (by omega)]
    · rw [trinomial_of_neg_right (not_le.mp hy),
        Nat.choose_eq_zero_of_lt (by omega : n - x.toNat < m)]
      simp
  · rw [chooseNat_of_invalid hx, zero_mul, trinomial_def]
    exact (ite_eq_right_iff.mpr fun h ↦ (hx ⟨h.1, by omega⟩).elim).symm

private theorem chooseNat_mul_ring_choose_shift (n : ℕ) (c : ℤ) {j h : ℕ} (hjh : j ≤ h) :
    chooseNat n (c + (j : ℤ)) * Ring.choose ((n : ℤ) - c - (j : ℤ)) (h - j) =
      chooseNat n (c + (h : ℤ)) * Ring.choose (c + (h : ℤ)) (h - j) := by
  by_cases hch : 0 ≤ c + (h : ℤ) ∧ c + (h : ℤ) ≤ (n : ℤ)
  · rw [chooseNat, chooseNat, ite_eq_left_iff.mpr fun hc ↦ (hc hch).elim]
    conv_rhs => rw [show c + (h : ℤ) = (((c + (h : ℤ)).toNat : ℕ) : ℤ) by omega,
      Ring.choose_natCast]
    by_cases hcj : 0 ≤ c + (j : ℤ)
    · have hcj' : 0 ≤ c + (j : ℤ) ∧ c + (j : ℤ) ≤ (n : ℤ) := ⟨hcj, by omega⟩
      rw [ite_eq_left_iff.mpr fun hc ↦ (hc hcj').elim,
        show (n : ℤ) - c - (j : ℤ) = ((n - (c + (j : ℤ)).toNat : ℕ) : ℤ) by omega,
        Ring.choose_natCast]
      norm_cast
      have hJH : (c + (j : ℤ)).toNat ≤ (c + (h : ℤ)).toNat := by omega
      rw [show h - j = (c + (h : ℤ)).toNat - (c + (j : ℤ)).toNat by omega, Nat.choose_symm hJH]
      exact (Nat.choose_mul hJH).symm
    · rw [ite_eq_right_iff.mpr fun hc ↦ (hcj hc.1).elim, zero_mul,
        Nat.choose_eq_zero_of_lt (by omega : (c + (h : ℤ)).toNat < h - j)]
      simp
  · rw [chooseNat, chooseNat, ite_eq_right_iff.mpr fun hc ↦ (hch hc).elim, zero_mul]
    by_cases hcj : 0 ≤ c + (j : ℤ) ∧ c + (j : ℤ) ≤ (n : ℤ)
    · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hcj).elim,
        show (n : ℤ) - c - (j : ℤ) = ((n - (c + (j : ℤ)).toNat : ℕ) : ℤ) by omega,
        Ring.choose_natCast,
        Nat.choose_eq_zero_of_lt (by omega : n - (c + (j : ℤ)).toNat < h - j)]
      simp
    · rw [ite_eq_right_iff.mpr fun hc ↦ (hcj hc).elim, zero_mul]

private def innerGR (n b : ℕ) (c l r : ℤ) : ℤ :=
  ∑ j ∈ Finset.range (b + 1),
    Ring.choose l j * chooseNat n (c + (j : ℤ)) *
      Ring.choose ((n : ℤ) - c - (j : ℤ) + r) (b - j)

private theorem ternaryG_eq_sum_innerGR (k n b : ℕ) (C : ℤ) :
    ternaryG k n (b : ℤ) C =
      ∑ c ∈ (Finset.Icc (-(b : ℤ)) (n : ℤ)).filter
          (fun c : ℤ ↦ c ≡ C [ZMOD ((k + 1 : ℕ) : ℤ)]),
        let l : ℤ := (C - c) / ((k + 1 : ℕ) : ℤ)
        innerGR n b c l (-l - 1) := by
  rw [ternaryG_def, ite_eq_right_iff.mpr (by omega)]
  simp only [Int.toNat_natCast]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [chooseNat]; congr 2; ring

private theorem innerGR_of_out_of_bounds {n b : ℕ} {c : ℤ} (h : c < -(b : ℤ) ∨ (n : ℤ) < c)
    (l r : ℤ) : innerGR n b c l r = 0 := by
  unfold innerGR
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [chooseNat_of_invalid (fun hc ↦ by omega), mul_zero, zero_mul]

private theorem sum_Icc_filter_innerGR (n b : ℕ) {lo hi : ℤ} (hlo : lo ≤ -(b : ℤ))
    (hhi : (n : ℤ) ≤ hi) (q D : ℤ) (g : ℤ → ℤ) :
    (∑ c ∈ (Finset.Icc lo hi).filter (fun c : ℤ ↦ c ≡ D [ZMOD q]),
      innerGR n b c ((D - c) / q) (g ((D - c) / q))) =
    ∑ c ∈ (Finset.Icc (-(b : ℤ)) (n : ℤ)).filter (fun c : ℤ ↦ c ≡ D [ZMOD q]),
      innerGR n b c ((D - c) / q) (g ((D - c) / q)) := by
  symm
  refine Finset.sum_subset (fun c hc ↦ ?_) (fun c hc hnot ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_Icc] at hc ⊢
    exact ⟨⟨by omega, by omega⟩, hc.2⟩
  · simp only [Finset.mem_filter, Finset.mem_Icc] at hc hnot
    have : ¬ (-(b : ℤ) ≤ c ∧ c ≤ (n : ℤ)) := fun h ↦ hnot ⟨h, hc.2⟩
    exact innerGR_of_out_of_bounds (by omega) _ _

private theorem innerGR_symm (n b : ℕ) (c l r : ℤ) :
    innerGR n b c l r = innerGR n b ((n : ℤ) - (b : ℤ) - c) r l := by
  have hexpand : ∀ (x u v : ℤ),
      innerGR n b x u v =
        ∑ j ∈ Finset.range (b + 1), ∑ i ∈ Finset.range (b - j + 1),
          Ring.choose u j * Ring.choose v i *
            trinomial n (x + (j : ℤ)) (((n : ℤ) - (b : ℤ) - x) + (i : ℤ)) := by
    intro x u v
    unfold innerGR
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [show (n : ℤ) - x - (j : ℤ) + v = v + ((n : ℤ) - (x + (j : ℤ))) by ring,
      ring_add_choose_range v ((n : ℤ) - (x + (j : ℤ))) (b - j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [← chooseNat_mul_ring_choose_eq_trinomial n (b - j - i) (x + (j : ℤ))
      (((n : ℤ) - (b : ℤ) - x) + (i : ℤ)) (by omega)]
    ring
  rw [hexpand c l r, hexpand ((n : ℤ) - (b : ℤ) - c) r l,
    show (n : ℤ) - (b : ℤ) - ((n : ℤ) - (b : ℤ) - c) = c by ring, sum_triangle_symm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [trinomial_symm_aux]; ring

private theorem innerGR_vanish_of_neg {n b k : ℕ} {M c : ℤ} (hM : M < 0) (hc : c ≤ M)
    (hmod : c ≡ M [ZMOD ((k + 1 : ℕ) : ℤ)]) (r : ℤ) :
    innerGR n b c ((M - c) / ((k + 1 : ℕ) : ℤ)) r = 0 := by
  set l : ℤ := (M - c) / ((k + 1 : ℕ) : ℤ)
  have hl_mul : l * ((k + 1 : ℕ) : ℤ) = M - c := Int.ediv_mul_cancel hmod.dvd
  have hl0 : 0 ≤ l := Int.ediv_nonneg (by omega) (by positivity)
  unfold innerGR
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hjl : j ≤ l.toNat
  · have : (j : ℤ) ≤ l * ((k + 1 : ℕ) : ℤ) := by
      calc (j : ℤ) ≤ (l.toNat : ℤ) := by exact_mod_cast hjl
        _ = l * 1 := by rw [Int.toNat_of_nonneg hl0]; ring
        _ ≤ l * ((k + 1 : ℕ) : ℤ) := mul_le_mul_of_nonneg_left (by omega) hl0
    rw [chooseNat_of_invalid (fun h ↦ by omega), mul_zero, zero_mul]
  · rw [(Int.toNat_of_nonneg hl0).symm, Ring.choose_natCast,
      Nat.choose_eq_zero_of_lt (by omega : l.toNat < j)]
    simp

private def auxD (n d : ℕ) (a c : ℤ) : ℤ :=
  figurateSumS n d a c - figurateSumS n d (a + 1) (c - 1)

private def auxR (n k d : ℕ) (a c : ℤ) : ℤ :=
  if c < 0 ∨ (n : ℤ) < c then 0
  else
    ∑ i ∈ Finset.Icc a.toNat (n - c.toNat),
      if a ≤ (i : ℤ) then
        (((i - a).toNat + d).choose d : ℤ) * ternaryAuxU n k (i : ℤ) c *
          (-1 : ℤ) ^ (i - a).toNat
      else 0

private theorem figurateSumS_of_invalid {n d : ℕ} {a c : ℤ} (ha : 0 ≤ a)
    (h : c < 0 ∨ (n : ℤ) < a + c) :
    figurateSumS n d a c = 0 := by
  rw [figurateSumS_def]
  split_ifs with hc
  · rfl
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    omega

private theorem auxR_of_invalid {n k d : ℕ} {a c : ℤ} (ha : 0 ≤ a)
    (h : c < 0 ∨ (n : ℤ) < a + c) :
    auxR n k d a c = 0 := by
  unfold auxR
  split_ifs with hc
  · rfl
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    omega

private theorem sum_Icc_sub_eq_range {a top r : ℕ} (htop : top = a + r) (c : ℤ) (d : ℕ)
    (g : ℤ → ℤ → ℤ) :
    (∑ i ∈ Finset.Icc a top,
      if (a : ℤ) ≤ (i : ℤ) then
        ((((i : ℤ) - (a : ℤ)).toNat + d).choose d : ℤ) * g (i : ℤ) c *
          (-1 : ℤ) ^ ((i : ℤ) - (a : ℤ)).toNat
      else 0) =
      ∑ s ∈ Finset.range (r + 1),
        ((s + d).choose d : ℤ) * g ((a + s : ℕ) : ℤ) c * (-1 : ℤ) ^ s := by
  subst htop
  refine Finset.sum_bij (fun i _ ↦ i - a) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
  · intro i₁ hi₁ i₂ hi₂ _; rw [Finset.mem_Icc] at hi₁ hi₂; omega
  · intro s hs; rw [Finset.mem_range] at hs
    exact ⟨a + s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i hi
    rw [Finset.mem_Icc] at hi
    have hai : (a : ℤ) ≤ (i : ℤ) := by exact_mod_cast hi.1
    rw [ite_eq_left_iff.mpr fun h ↦ (h hai).elim,
      show ((i : ℤ) - (a : ℤ)).toNat = i - a by omega, show a + (i - a) = i by omega]

private theorem figurateSumS_eq_sum_range {n d a : ℕ} {c : ℤ} (r : ℕ)
    (hrc : (a : ℤ) + c + (r : ℤ) = (n : ℤ)) :
    figurateSumS n d (a : ℤ) c =
      ∑ s ∈ Finset.range (r + 1),
        ((s + d).choose d : ℤ) * trinomial n ((a + s : ℕ) : ℤ) c * (-1 : ℤ) ^ s := by
  by_cases hc : 0 ≤ c
  · rw [figurateSumS_def, ite_eq_right_iff.mpr (by omega), Int.toNat_natCast]
    exact sum_Icc_sub_eq_range (by omega) c d (trinomial n)
  · rw [figurateSumS_of_invalid (by positivity) (Or.inl (not_le.mp hc))]
    exact (Finset.sum_eq_zero fun s _ ↦ by
      rw [trinomial_of_neg_right (not_le.mp hc)]; ring).symm

private theorem auxR_eq_sum_range {n k d a : ℕ} {c : ℤ} (r : ℕ)
    (hrc : (a : ℤ) + c + (r : ℤ) = (n : ℤ) ∨ (a : ℤ) + c + (r : ℤ) = (n : ℤ) + 1) :
    auxR n k d (a : ℤ) c =
      ∑ s ∈ Finset.range (r + 1),
        ((s + d).choose d : ℤ) * ternaryAuxU n k ((a + s : ℕ) : ℤ) c * (-1 : ℤ) ^ s := by
  by_cases hc : 0 ≤ c
  · rcases hrc with hrc | hrc
    · unfold auxR
      rw [ite_eq_right_iff.mpr (by omega), Int.toNat_natCast]
      exact sum_Icc_sub_eq_range (by omega) c d (ternaryAuxU n k)
    · rcases Nat.eq_zero_or_pos r with rfl | hr
      · rw [auxR_of_invalid (by positivity) (Or.inr (by omega)), Finset.range_one,
          Finset.sum_singleton, ternaryAuxU_of_invalid (by omega)]; ring
      · rw [Finset.sum_range_succ,
          ternaryAuxU_of_invalid (a := ((a + r : ℕ) : ℤ)) (c := c) (by omega),
          mul_zero, zero_mul, add_zero]
        unfold auxR
        rw [ite_eq_right_iff.mpr (by omega), Int.toNat_natCast]
        simpa [Nat.sub_add_cancel hr] using
          sum_Icc_sub_eq_range (r := r - 1) (by omega) c d (ternaryAuxU n k)
  · rw [auxR_of_invalid (by positivity) (Or.inl (not_le.mp hc))]
    exact (Finset.sum_eq_zero fun s _ ↦ by
      rw [ternaryAuxU_of_invalid (fun h ↦ hc h.2.1)]; ring).symm

private theorem ternaryAuxU_add_succ_eq {n k a₀ c₀ s : ℕ} (hca : c₀ ≤ a₀)
    (hs : a₀ + c₀ + s ≤ n) :
    ternaryAuxU n k ((a₀ + s : ℕ) : ℤ) (c₀ : ℤ) +
        ternaryAuxU n k ((a₀ + (s + 1) : ℕ) : ℤ) (c₀ : ℤ) =
      trinomial n ((a₀ + s : ℕ) : ℤ) (c₀ : ℤ) -
        trinomial n ((a₀ + 1 + s : ℕ) : ℤ) ((c₀ : ℤ) - 1) +
        ternaryAuxU n k ((a₀ + 1 + k + s : ℕ) : ℤ) ((c₀ : ℤ) - 1 - (k : ℤ)) +
        ternaryAuxU n k ((a₀ + 1 + k + s : ℕ) : ℤ) ((c₀ : ℤ) - (k : ℤ)) := by
  have hu := ternaryAuxU_of_ge (n := n) (k := k) (a := ((a₀ + s : ℕ) : ℤ)) (c := (c₀ : ℤ))
    (by positivity) (by positivity) (by omega) (by omega)
  rw [show ((a₀ + s : ℕ) : ℤ) + 1 + (k : ℤ) = ((a₀ + 1 + k + s : ℕ) : ℤ) by push_cast; ring,
    show ((a₀ + s : ℕ) : ℤ) + 1 = ((a₀ + (s + 1) : ℕ) : ℤ) by push_cast; ring] at hu
  rw [show ((a₀ + 1 + s : ℕ) : ℤ) = ((a₀ + (s + 1) : ℕ) : ℤ) by push_cast; ring]
  linarith

private theorem sum_choose_add_succ_U {n k a₀ c₀ : ℕ} (m : ℕ) (hca : c₀ ≤ a₀)
    (hac : a₀ + c₀ ≤ n) :
    (∑ s ∈ Finset.range (n - a₀ - c₀ + 1),
      ((s + m).choose m : ℤ) *
        (ternaryAuxU n k ((a₀ + s : ℕ) : ℤ) (c₀ : ℤ) +
          ternaryAuxU n k ((a₀ + (s + 1) : ℕ) : ℤ) (c₀ : ℤ)) * (-1 : ℤ) ^ s) =
      auxD n m (a₀ : ℤ) (c₀ : ℤ) +
        auxR n k m (((a₀ + 1 + k : ℕ) : ℤ)) ((c₀ : ℤ) - 1 - (k : ℤ)) +
        auxR n k m (((a₀ + 1 + k : ℕ) : ℤ)) ((c₀ : ℤ) - (k : ℤ)) := by
  set r := n - a₀ - c₀
  rw [auxD, figurateSumS_eq_sum_range r (by omega),
    show ((a₀ : ℤ) + 1) = ((a₀ + 1 : ℕ) : ℤ) by push_cast; rfl,
    figurateSumS_eq_sum_range r (by omega),
    auxR_eq_sum_range r (Or.inl (by omega)), auxR_eq_sum_range r (Or.inr (by omega))]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_range] at hs
  rw [ternaryAuxU_add_succ_eq hca (by omega)]; ring

private theorem sum_alt_add_succ (r : ℕ) (g : ℕ → ℤ) :
    (∑ s ∈ Finset.range (r + 1), (g s + g (s + 1)) * (-1 : ℤ) ^ s) =
      g 0 + g (r + 1) * (-1 : ℤ) ^ r := by
  induction r with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

private theorem sum_choose_alt_add_succ (d r : ℕ) (g : ℕ → ℤ) :
    (∑ s ∈ Finset.range (r + 1),
      ((s + (d + 1)).choose (d + 1) : ℤ) * (g s + g (s + 1)) * (-1 : ℤ) ^ s) =
      (∑ s ∈ Finset.range (r + 1), ((s + d).choose d : ℤ) * g s * (-1 : ℤ) ^ s) +
        ((r + (d + 1)).choose (d + 1) : ℤ) * g (r + 1) * (-1 : ℤ) ^ r := by
  induction r with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ _ (m + 1), ih, Finset.sum_range_succ _ (m + 1)]
    have hp : (m + 1 + (d + 1)).choose (d + 1) =
        (m + 1 + d).choose d + (m + (d + 1)).choose (d + 1) := by
      simpa [Nat.add_right_comm, Nat.add_assoc] using Nat.choose_succ_succ' (m + d + 1) d
    rw [hp, Nat.cast_add, pow_succ]; ring

private theorem ternaryAuxU_step_zero {n k : ℕ} {a c : ℤ} (ha : 0 ≤ a) (hca : c ≤ a) :
    ternaryAuxU n k a c =
      auxD n 0 a c + auxR n k 0 (a + 1 + (k : ℤ)) (c - 1 - (k : ℤ)) +
        auxR n k 0 (a + 1 + (k : ℤ)) (c - (k : ℤ)) := by
  by_cases hvalid : 0 ≤ c ∧ a + c ≤ (n : ℤ)
  · set a₀ := a.toNat; set c₀ := c.toNat; set r := n - a₀ - c₀
    rw [(Int.toNat_of_nonneg ha).symm, (Int.toNat_of_nonneg hvalid.1).symm,
      show (a₀ : ℤ) + 1 + (k : ℤ) = ((a₀ + 1 + k : ℕ) : ℤ) by push_cast; ring,
      ← sum_choose_add_succ_U 0 (by omega) (by omega)]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
    rw [sum_alt_add_succ r (fun s ↦ ternaryAuxU n k ((a₀ + s : ℕ) : ℤ) (c₀ : ℤ)),
      Nat.add_zero, ternaryAuxU_of_invalid (a := ((a₀ + (r + 1) : ℕ) : ℤ)) (by omega),
      zero_mul, add_zero]
  · rw [ternaryAuxU_of_invalid (by omega), auxD, figurateSumS_of_invalid ha (by omega),
      figurateSumS_of_invalid (by omega) (by omega), auxR_of_invalid (by omega) (by omega),
      auxR_of_invalid (by omega) (by omega)]; ring

private theorem auxR_step {n k : ℕ} (d : ℕ) {a c : ℤ} (ha : 0 ≤ a) (hca : c ≤ a) :
    auxR n k d a c =
      auxD n (d + 1) a c + auxR n k (d + 1) (a + 1 + (k : ℤ)) (c - 1 - (k : ℤ)) +
        auxR n k (d + 1) (a + 1 + (k : ℤ)) (c - (k : ℤ)) := by
  by_cases hvalid : 0 ≤ c ∧ a + c ≤ (n : ℤ)
  · set a₀ := a.toNat; set c₀ := c.toNat; set r := n - a₀ - c₀
    rw [(Int.toNat_of_nonneg ha).symm, (Int.toNat_of_nonneg hvalid.1).symm,
      show (a₀ : ℤ) + 1 + (k : ℤ) = ((a₀ + 1 + k : ℕ) : ℤ) by push_cast; ring,
      ← sum_choose_add_succ_U (d + 1) (by omega) (by omega),
      sum_choose_alt_add_succ d r (fun s ↦ ternaryAuxU n k ((a₀ + s : ℕ) : ℤ) (c₀ : ℤ)),
      auxR_eq_sum_range r (Or.inl (by omega)),
      ternaryAuxU_of_invalid (a := ((a₀ + (r + 1) : ℕ) : ℤ)) (c := (c₀ : ℤ)) (by omega),
      mul_zero, zero_mul, add_zero]
  · rw [auxR_of_invalid ha (by omega), auxD, figurateSumS_of_invalid ha (by omega),
      figurateSumS_of_invalid (by omega) (by omega), auxR_of_invalid (by omega) (by omega),
      auxR_of_invalid (by omega) (by omega)]; ring

private theorem sum_range_choose_add_succ (I : ℕ) (f : ℕ → ℤ) :
    (∑ j ∈ Finset.range (I + 1), (I.choose j : ℤ) * (f j + f (j + 1))) =
      ∑ j ∈ Finset.range (I + 2), ((I + 1).choose j : ℤ) * f j := by
  have h1 :
      (∑ j ∈ Finset.range (I + 1), (I.choose j : ℤ) * (f j + f (j + 1))) =
        (∑ j ∈ Finset.range (I + 1), (I.choose j : ℤ) * f j) +
          ∑ j ∈ Finset.range (I + 1), (I.choose j : ℤ) * f (j + 1) := by
    simp only [mul_add, Finset.sum_add_distrib]
  have hleft := Finset.sum_range_succ' (fun j ↦ (I.choose j : ℤ) * f j) I
  have hright := Finset.sum_range_succ (fun j ↦ (I.choose j : ℤ) * f (j + 1)) I
  have hgoal1 := Finset.sum_range_succ' (fun j ↦ ((I + 1).choose j : ℤ) * f j) (I + 1)
  have hgoal2 := Finset.sum_range_succ (fun j ↦ ((I + 1).choose (j + 1) : ℤ) * f (j + 1)) I
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul]
    at hleft hright hgoal1 hgoal2
  have hmid :
      (∑ j ∈ Finset.range I, (I.choose (j + 1) : ℤ) * f (j + 1)) +
          (∑ j ∈ Finset.range I, (I.choose j : ℤ) * f (j + 1)) =
        ∑ j ∈ Finset.range I, ((I + 1).choose (j + 1) : ℤ) * f (j + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.choose_succ_succ', Nat.cast_add]; ring
  linarith

private theorem ternaryAuxU_unfold_I {n k : ℕ} (hk : 1 ≤ k) {a c : ℤ} (ha : 0 ≤ a) (hca : c ≤ a)
    (I : ℕ) :
    ternaryAuxU n k a c =
      (∑ i ∈ Finset.range (I + 1), ∑ j ∈ Finset.range (i + 1),
        (i.choose j : ℤ) *
          auxD n i (a + (i : ℤ) * ((k : ℤ) + 1)) (c - (i : ℤ) * ((k : ℤ) + 1) + (j : ℤ))) +
      ∑ j ∈ Finset.range (I + 1),
        (I.choose j : ℤ) *
          (auxR n k I (a + ((I + 1 : ℕ) : ℤ) * ((k : ℤ) + 1))
              (c - ((I + 1 : ℕ) : ℤ) * ((k : ℤ) + 1) + (j : ℤ)) +
            auxR n k I (a + ((I + 1 : ℕ) : ℤ) * ((k : ℤ) + 1))
              (c - ((I + 1 : ℕ) : ℤ) * ((k : ℤ) + 1) + (j : ℤ) + 1)) := by
  induction I with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.cast_one,
      Nat.cast_zero, zero_mul, add_zero, sub_zero, one_mul, zero_add]
    rw [ternaryAuxU_step_zero ha hca, show a + ((k : ℤ) + 1) = a + 1 + (k : ℤ) by ring,
      show c - ((k : ℤ) + 1) + 1 = c - (k : ℤ) by ring,
      show c - ((k : ℤ) + 1) = c - 1 - (k : ℤ) by ring]; ring
  | succ I ih =>
    rw [ih, Finset.sum_range_succ _ (I + 1)]
    set a₁ : ℤ := a + ((I + 1 : ℕ) : ℤ) * ((k : ℤ) + 1)
    set c₁ : ℤ := c - ((I + 1 : ℕ) : ℤ) * ((k : ℤ) + 1)
    set a₂ : ℤ := a + ((I + 2 : ℕ) : ℤ) * ((k : ℤ) + 1)
    set c₂ : ℤ := c - ((I + 2 : ℕ) : ℤ) * ((k : ℤ) + 1)
    let g : ℕ → ℤ := fun j ↦
      auxD n (I + 1) a₁ (c₁ + (j : ℤ)) +
        (auxR n k (I + 1) a₂ (c₂ + (j : ℤ)) + auxR n k (I + 1) a₂ (c₂ + (j : ℤ) + 1))
    have hstep_j : ∀ j ∈ Finset.range (I + 1),
        (I.choose j : ℤ) *
            (auxR n k I a₁ (c₁ + (j : ℤ)) + auxR n k I a₁ (c₁ + (j : ℤ) + 1)) =
          (I.choose j : ℤ) * (g j + g (j + 1)) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hc₁_le : c₁ + (j : ℤ) + 1 ≤ a₁ := by
        dsimp [a₁, c₁]; nlinarith [show (1 : ℤ) ≤ (k : ℤ) by exact_mod_cast hk]
      have hr1 := auxR_step (n := n) (k := k) I (by positivity)
        (by linarith : c₁ + (j : ℤ) ≤ a₁)
      have hr2 := auxR_step (n := n) (k := k) I (by positivity) hc₁_le
      rw [show a₁ + 1 + (k : ℤ) = a₂ by dsimp [a₁, a₂]; ring,
        show c₁ + (j : ℤ) - 1 - (k : ℤ) = c₂ + (j : ℤ) by dsimp [c₁, c₂]; ring,
        show c₁ + (j : ℤ) - (k : ℤ) = c₂ + (j : ℤ) + 1 by dsimp [c₁, c₂]; ring] at hr1
      rw [show a₁ + 1 + (k : ℤ) = a₂ by dsimp [a₁, a₂]; ring,
        show c₁ + (j : ℤ) + 1 - 1 - (k : ℤ) = c₂ + ((j + 1 : ℕ) : ℤ) by dsimp [c₁, c₂]; ring,
        show c₁ + (j : ℤ) + 1 - (k : ℤ) = c₂ + ((j + 1 : ℕ) : ℤ) + 1 by dsimp [c₁, c₂]; ring]
        at hr2
      nth_rw 2 [show c₁ + (j : ℤ) + 1 = c₁ + ((j + 1 : ℕ) : ℤ) by push_cast; ring] at hr2
      rw [hr1, hr2]; dsimp only [g]; ring
    rw [Finset.sum_congr rfl hstep_j, sum_range_choose_add_succ I g]
    dsimp only [g]; simp only [mul_add, Finset.sum_add_distrib]; ring

private def ternaryGLower (k n b : ℕ) (C M : ℤ) : ℤ :=
  ∑ c ∈ (Finset.Icc (-(b : ℤ)) (n : ℤ)).filter
      (fun c : ℤ ↦ c ≡ C [ZMOD ((k + 1 : ℕ) : ℤ)] ∧ c ≤ M),
    let l : ℤ := (C - c) / ((k + 1 : ℕ) : ℤ)
    innerGR n b c l (-l - 1)

private def ternaryGUpper (k n b : ℕ) (C M : ℤ) : ℤ :=
  ∑ c ∈ (Finset.Icc (-(b : ℤ)) (n : ℤ)).filter
      (fun c : ℤ ↦ c ≡ C [ZMOD ((k + 1 : ℕ) : ℤ)] ∧ M < c),
    let l : ℤ := (C - c) / ((k + 1 : ℕ) : ℤ)
    innerGR n b c l (-l - 1)

private theorem ternaryG_eq_lower_add_upper (k n b : ℕ) (C : ℤ) :
    ternaryG k n (b : ℤ) C = ternaryGLower k n b C C + ternaryGUpper k n b C C := by
  rw [ternaryG_eq_sum_innerGR]
  unfold ternaryGLower ternaryGUpper
  have hpart := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.Icc (-(b : ℤ)) (n : ℤ)).filter
      (fun c : ℤ ↦ c ≡ C [ZMOD ((k + 1 : ℕ) : ℤ)]))
    (p := fun c : ℤ ↦ c ≤ C)
    (f := fun c : ℤ ↦ let l : ℤ := (C - c) / ((k + 1 : ℕ) : ℤ); innerGR n b c l (-l - 1))
  simp only [Finset.filter_filter, not_le] at hpart
  exact hpart.symm

private theorem ternaryGLower_of_neg {k n b : ℕ} {M : ℤ} (hM : M < 0) :
    ternaryGLower k n b M M = 0 := by
  unfold ternaryGLower
  refine Finset.sum_eq_zero fun c hc ↦ ?_
  simp only [Finset.mem_filter] at hc
  exact innerGR_vanish_of_neg hM hc.2.2 hc.2.1 _

private theorem ternaryGLower_eq_upper_dual (k n b : ℕ) (M₀ : ℤ) :
    ternaryGLower k n b M₀ M₀ =
      ternaryGUpper k n b ((n : ℤ) - (b : ℤ) - M₀ - (k : ℤ) - 1)
        ((n : ℤ) - (b : ℤ) - M₀ - (k : ℤ) - 1) := by
  set M₁ : ℤ := (n : ℤ) - (b : ℤ) - M₀ - (k : ℤ) - 1
  set q : ℤ := ((k + 1 : ℕ) : ℤ)
  unfold ternaryGLower ternaryGUpper
  refine Finset.sum_bij (fun a _ ↦ (n : ℤ) - (b : ℤ) - a) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha ⊢
    rw [Int.modEq_iff_dvd] at ha ⊢
    obtain ⟨t, ht⟩ := ha.2.1
    exact ⟨⟨by omega, by omega⟩, ⟨-t - 1, by dsimp [M₁, q] at ht ⊢; linarith⟩, by omega⟩
  · intro _ _ _ _ h; omega
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_Icc] at hc
    refine ⟨(n : ℤ) - (b : ℤ) - c, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    rw [Int.modEq_iff_dvd] at hc ⊢
    obtain ⟨t, ht⟩ := hc.2.1
    have hdiv : M₀ - ((n : ℤ) - (b : ℤ) - c) = q * (-t - 1) := by
      dsimp [M₁, q] at ht ⊢; linarith
    have hlt_t : 0 < -t := by nlinarith [show 0 < q by positivity, show M₁ - c < 0 by omega]
    have hprod : 0 ≤ q * (-t - 1) := mul_nonneg (by positivity) (by omega)
    exact ⟨⟨by omega, by omega⟩, ⟨-t - 1, hdiv⟩, by omega⟩
  · intro a ha
    simp only [Finset.mem_filter] at ha
    obtain ⟨t, ht⟩ := ha.2.1.dvd
    have hl0 : (M₀ - a) / q = t := by rw [ht, Int.mul_ediv_cancel_left _ (by positivity)]
    have hl1 : (M₁ - ((n : ℤ) - (b : ℤ) - a)) / q = -t - 1 := by
      rw [show M₁ - ((n : ℤ) - (b : ℤ) - a) = q * (-t - 1) by dsimp [M₁, q] at ht ⊢; linarith,
        Int.mul_ediv_cancel_left _ (by positivity)]
    dsimp only
    rw [hl0, hl1, innerGR_symm]; congr 1; ring

private theorem sum_figurateSumS_eq_ternaryGLower {n k A : ℕ} {C : ℤ} {I : ℕ}
    (hC_le : C ≤ (n : ℤ)) (hb : ℕ) (hACb : (A : ℤ) + C + (hb : ℤ) = (n : ℤ))
    (hI : C + (hb : ℤ) ≤ (I : ℤ) * ((k + 1 : ℕ) : ℤ)) :
    (∑ i ∈ Finset.range (I + 1), ∑ j ∈ Finset.range (i + 1),
      (i.choose j : ℤ) *
        figurateSumS n i ((A : ℤ) + (i : ℤ) * ((k : ℤ) + 1))
          (C - (i : ℤ) * ((k : ℤ) + 1) + (j : ℤ))) =
      ternaryGLower k n hb C C := by
  set q : ℤ := ((k + 1 : ℕ) : ℤ)
  have hterm : ∀ i : ℕ,
      (∑ j ∈ Finset.range (i + 1),
        (i.choose j : ℤ) *
          figurateSumS n i ((A : ℤ) + (i : ℤ) * ((k : ℤ) + 1))
            (C - (i : ℤ) * ((k : ℤ) + 1) + (j : ℤ))) =
        innerGR n hb (C - (i : ℤ) * q) (i : ℤ) (-(i : ℤ) - 1) := by
    intro i
    rw [show (k : ℤ) + 1 = q by rfl]
    unfold innerGR
    have hsum1 :
        (∑ j ∈ Finset.range (i + 1),
          (i.choose j : ℤ) *
            figurateSumS n i ((A : ℤ) + (i : ℤ) * q) (C - (i : ℤ) * q + (j : ℤ))) =
        ∑ j ∈ Finset.range (min i hb + 1),
          (i.choose j : ℤ) *
            figurateSumS n i ((A : ℤ) + (i : ℤ) * q) (C - (i : ℤ) * q + (j : ℤ)) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hnot ↦ ?_
      rw [Finset.mem_range] at hj hnot
      have : 0 ≤ (i : ℤ) * q := by positivity
      rw [figurateSumS_of_invalid (by positivity) (Or.inr (by omega)), mul_zero]
    have hsum2 :
        (∑ j ∈ Finset.range (hb + 1),
          Ring.choose (i : ℤ) j * chooseNat n (C - (i : ℤ) * q + (j : ℤ)) *
            Ring.choose ((n : ℤ) - (C - (i : ℤ) * q) - (j : ℤ) + (-(i : ℤ) - 1)) (hb - j)) =
        ∑ j ∈ Finset.range (min i hb + 1),
          Ring.choose (i : ℤ) j * chooseNat n (C - (i : ℤ) * q + (j : ℤ)) *
            Ring.choose ((n : ℤ) - (C - (i : ℤ) * q) - (j : ℤ) + (-(i : ℤ) - 1)) (hb - j) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hnot ↦ ?_
      rw [Finset.mem_range] at hj hnot
      rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega : i < j)]; simp
    rw [hsum1, hsum2]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [Ring.choose_natCast]
    have hiq : 0 ≤ (i : ℤ) * q := by positivity
    by_cases hcj : 0 ≤ C - (i : ℤ) * q + (j : ℤ)
    · set a' : ℕ := A + i * (k + 1)
      set c' : ℕ := (C - (i : ℤ) * q + (j : ℤ)).toNat
      have ha'_eq : (A : ℤ) + (i : ℤ) * q = (a' : ℤ) := by push_cast [a', q]; ring
      have hc'_eq : C - (i : ℤ) * q + (j : ℤ) = (c' : ℤ) := (Int.toNat_of_nonneg hcj).symm
      have hac'_sum : (a' : ℤ) + (c' : ℤ) = (A : ℤ) + C + (j : ℤ) := by linarith
      have hc'_le_n : 0 ≤ (c' : ℤ) ∧ (c' : ℤ) ≤ (n : ℤ) := ⟨by positivity, by omega⟩
      rw [ha'_eq, hc'_eq, figurateSumS_eq_closed_form (by omega), chooseNat,
        ite_eq_left_iff.mpr fun h ↦ (h hc'_le_n).elim, Int.toNat_natCast,
        show n - a' - c' = hb - j by omega,
        show (n : ℤ) - (c' : ℤ) - (i : ℤ) - 1 =
          (n : ℤ) - (C - (i : ℤ) * q) - (j : ℤ) + (-(i : ℤ) - 1) by linarith]; ring
    · rw [figurateSumS_of_invalid (by positivity) (Or.inl (not_le.mp hcj)),
        chooseNat_of_invalid (fun h ↦ hcj h.1)]; ring
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  unfold ternaryGLower
  have htail :
      (∑ i ∈ (Finset.range (I + 1)).filter (fun i : ℕ ↦ ¬ (-(hb : ℤ) ≤ C - (i : ℤ) * q)),
        innerGR n hb (C - (i : ℤ) * q) (i : ℤ) (-(i : ℤ) - 1)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦
      innerGR_of_out_of_bounds (Or.inl (not_le.mp (Finset.mem_filter.mp hi).2)) _ _
  rw [(Finset.sum_filter_add_sum_filter_not (s := Finset.range (I + 1))
    (p := fun i : ℕ ↦ -(hb : ℤ) ≤ C - (i : ℤ) * q)
    (f := fun i : ℕ ↦ innerGR n hb (C - (i : ℤ) * q) (i : ℤ) (-(i : ℤ) - 1))).symm,
    htail, add_zero]
  refine Finset.sum_bij (fun i _ ↦ C - (i : ℤ) * q) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hi ⊢
    have : 0 ≤ (i : ℤ) * q := by positivity
    exact ⟨⟨hi.2, by omega⟩, Int.modEq_iff_dvd.mpr ⟨i, by ring⟩, by omega⟩
  · intro i₁ _ i₂ _ h
    have : (i₁ : ℤ) - (i₂ : ℤ) = 0 :=
      (mul_eq_zero.mp (by linarith : ((i₁ : ℤ) - (i₂ : ℤ)) * q = 0)).resolve_right
        (by dsimp [q]; positivity)
    omega
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_Icc] at hc
    obtain ⟨t, ht⟩ := hc.2.1.dvd
    have ht0 : 0 ≤ t :=
      nonneg_of_mul_nonneg_right (by linarith [hc.2.2] : 0 ≤ q * t) (by dsimp [q]; positivity)
    have ht_le : t ≤ (I : ℤ) :=
      le_of_mul_le_mul_right (by linarith [hc.1.1, hI] : t * q ≤ (I : ℤ) * q)
        (by dsimp [q]; positivity)
    refine ⟨t.toNat, ?_, by rw [Int.toNat_of_nonneg ht0]; linarith⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by rw [Int.toNat_of_nonneg ht0]; linarith [hc.1.1]⟩
  · intro i _
    dsimp only
    rw [show C - (C - (i : ℤ) * q) = (i : ℤ) * q by ring,
      Int.mul_ediv_cancel _ (by dsimp [q]; positivity)]

private theorem ternaryAuxU_eq_ternaryGLower_sub {n k A C : ℕ} (hk : 1 ≤ k) (hAC : A + C ≤ n)
    (hlow : C ≤ A) :
    ternaryAuxU n k (A : ℤ) (C : ℤ) =
      ternaryGLower k n (n - A - C) (C : ℤ) (C : ℤ) -
        ternaryGLower k n (n - A - C) ((C : ℤ) - 1) ((C : ℤ) - 1) := by
  set b := n - A - C
  set I := C + b
  have hunf := ternaryAuxU_unfold_I (n := n) hk (a := (A : ℤ)) (c := (C : ℤ))
    (by positivity) (by exact_mod_cast hlow) I
  have hrem :
      (∑ j ∈ Finset.range (I + 1),
        (I.choose j : ℤ) *
          (auxR n k I ((A : ℤ) + ((I + 1 : ℕ) : ℤ) * ((k : ℤ) + 1))
              ((C : ℤ) - ((I + 1 : ℕ) : ℤ) * ((k : ℤ) + 1) + (j : ℤ)) +
            auxR n k I ((A : ℤ) + ((I + 1 : ℕ) : ℤ) * ((k : ℤ) + 1))
              ((C : ℤ) - ((I + 1 : ℕ) : ℤ) * ((k : ℤ) + 1) + (j : ℤ) + 1))) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have : ((I + 1 : ℕ) : ℤ) * 2 ≤ ((I + 1 : ℕ) : ℤ) * ((k : ℤ) + 1) :=
      mul_le_mul_of_nonneg_left (by omega) (by positivity)
    rw [auxR_of_invalid (by positivity) (Or.inl (by omega)),
      auxR_of_invalid (by positivity) (Or.inl (by omega))]; ring
  rw [hrem, add_zero] at hunf
  have hsplit :
      (∑ i ∈ Finset.range (I + 1), ∑ j ∈ Finset.range (i + 1),
        (i.choose j : ℤ) *
          auxD n i ((A : ℤ) + (i : ℤ) * ((k : ℤ) + 1))
            ((C : ℤ) - (i : ℤ) * ((k : ℤ) + 1) + (j : ℤ))) =
      (∑ i ∈ Finset.range (I + 1), ∑ j ∈ Finset.range (i + 1),
        (i.choose j : ℤ) *
          figurateSumS n i ((A : ℤ) + (i : ℤ) * ((k : ℤ) + 1))
            ((C : ℤ) - (i : ℤ) * ((k : ℤ) + 1) + (j : ℤ))) -
      (∑ i ∈ Finset.range (I + 1), ∑ j ∈ Finset.range (i + 1),
        (i.choose j : ℤ) *
          figurateSumS n i (((A + 1 : ℕ) : ℤ) + (i : ℤ) * ((k : ℤ) + 1))
            (((C : ℤ) - 1) - (i : ℤ) * ((k : ℤ) + 1) + (j : ℤ))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    unfold auxD
    rw [show (A : ℤ) + (i : ℤ) * ((k : ℤ) + 1) + 1 =
          ((A + 1 : ℕ) : ℤ) + (i : ℤ) * ((k : ℤ) + 1) by push_cast; ring,
      show (C : ℤ) - (i : ℤ) * ((k : ℤ) + 1) + (j : ℤ) - 1 =
          ((C : ℤ) - 1) - (i : ℤ) * ((k : ℤ) + 1) + (j : ℤ) by ring, mul_sub]
  rw [hunf, hsplit]
  have hI1 : (C : ℤ) + (b : ℤ) ≤ (I : ℤ) * ((k + 1 : ℕ) : ℤ) := by
    have : (I : ℤ) * 1 ≤ (I : ℤ) * ((k + 1 : ℕ) : ℤ) :=
      mul_le_mul_of_nonneg_left (by omega) (by positivity)
    dsimp [I] at this ⊢; linarith
  rw [sum_figurateSumS_eq_ternaryGLower (by omega) b (by omega) hI1,
    sum_figurateSumS_eq_ternaryGLower (A := A + 1) (C := (C : ℤ) - 1) (by omega) b
      (by push_cast; omega) (by linarith)]

/-- Double-sum expansion of $U(A, C) - U(A - k, C + k)$ for inner lower types $(A, C)$ with
$C \le A$, $A + C \le n$, and $A - C < k$. -/
theorem ternaryAuxU_sub_eq_ternaryG_sub {n k A C : ℕ} (hk : 1 ≤ k) (hAC : A + C ≤ n)
    (hlow : C ≤ A) (hinner : A - C < k) :
    ternaryAuxU n k (A : ℤ) (C : ℤ) -
        ternaryAuxU n k ((A : ℤ) - (k : ℤ)) ((C : ℤ) + (k : ℤ)) =
      ternaryG k n ((n - A - C : ℕ) : ℤ) (C : ℤ) -
        ternaryG k n ((n - A - C : ℕ) : ℤ) ((C : ℤ) - 1) := by
  set b := n - A - C
  have h1 := ternaryAuxU_eq_ternaryGLower_sub hk hAC hlow
  have h2 :
      ternaryAuxU n k ((A : ℤ) - (k : ℤ)) ((C : ℤ) + (k : ℤ)) =
        ternaryGLower k n b ((A : ℤ) - (k : ℤ)) ((A : ℤ) - (k : ℤ)) -
          ternaryGLower k n b ((A : ℤ) - (k : ℤ) - 1) ((A : ℤ) - (k : ℤ) - 1) := by
    by_cases hkA : k ≤ A
    · rw [show (A : ℤ) - (k : ℤ) = ((A - k : ℕ) : ℤ) by omega,
        show (C : ℤ) + (k : ℤ) = ((C + k : ℕ) : ℤ) by push_cast; rfl,
        ternaryAuxU_of_lt (by positivity) (by positivity) (by exact_mod_cast (by omega))
          (by exact_mod_cast (by omega)),
        ternaryAuxU_eq_ternaryGLower_sub hk (by omega : (C + k) + (A - k) ≤ n) (by omega),
        show n - (C + k) - (A - k) = b by omega]
    · rw [ternaryAuxU_of_invalid (by omega),
        ternaryGLower_of_neg (by omega), ternaryGLower_of_neg (by omega), sub_zero]
  have hd1 := ternaryGLower_eq_upper_dual k n b ((A : ℤ) - (k : ℤ))
  have hd2 := ternaryGLower_eq_upper_dual k n b ((A : ℤ) - (k : ℤ) - 1)
  rw [show (n : ℤ) - (b : ℤ) - ((A : ℤ) - (k : ℤ)) - (k : ℤ) - 1 = (C : ℤ) - 1 by omega] at hd1
  rw [show (n : ℤ) - (b : ℤ) - ((A : ℤ) - (k : ℤ) - 1) - (k : ℤ) - 1 = (C : ℤ) by omega] at hd2
  rw [h1, h2, hd1, hd2, ternaryG_eq_lower_add_upper k n b (C : ℤ),
    ternaryG_eq_lower_add_upper k n b ((C : ℤ) - 1)]; ring

/-- Equality between the double sums $G_k(n, B, C)$ and $F_k(n, B, C)$ for all
$k, n \in \mathbb{N}$ and $B, C \in \mathbb{Z}$. -/
theorem ternaryG_eq_ternaryF (k n : ℕ) (B C : ℤ) :
    ternaryG k n B C = ternaryF k n B C := by
  by_cases hB : B < 0
  · rw [ternaryG_of_neg hB, ternaryF_of_neg hB]
  · set b := B.toNat
    rw [(Int.toNat_of_nonneg (not_lt.mp hB)).symm, ternaryG_eq_sum_innerGR, ternaryF_def,
      ite_eq_right_iff.mpr (by omega)]
    simp only [Int.toNat_natCast]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    set l : ℤ := (C - c) / ((k + 1 : ℕ) : ℤ)
    unfold innerGR
    let term (h j : ℕ) : ℤ :=
      chooseNat n (c + (h : ℤ)) * Ring.choose (l + (b - h : ℕ)) (b - h) *
        (-1 : ℤ) ^ (b - h) * (Ring.choose l j * Ring.choose (c + (h : ℤ)) (h - j))
    have hj_exp : ∀ j ∈ Finset.range (b + 1),
        Ring.choose l j * chooseNat n (c + (j : ℤ)) *
            Ring.choose ((n : ℤ) - c - (j : ℤ) + (-l - 1)) (b - j) =
          ∑ i ∈ Finset.range (b - j + 1), term (j + i) j := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [ring_add_choose_range ((n : ℤ) - c - (j : ℤ)) (-l - 1) (b - j), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hshift := chooseNat_mul_ring_choose_shift n c (j := j) (h := j + i) (by omega)
      have hneg := ring_choose_neg_eq (l + 1) (b - j - i)
      rw [show j + i - j = i by omega] at hshift
      rw [show -(l + 1) = -l - 1 by ring,
        show l + 1 + ((b - j - i : ℕ) : ℤ) - 1 = l + ((b - (j + i) : ℕ) : ℤ) by omega,
        show b - j - i = b - (j + i) by omega] at hneg
      dsimp only [term]
      rw [show j + i - j = i by omega,
        show Ring.choose l j * chooseNat n (c + (j : ℤ)) *
            (Ring.choose ((n : ℤ) - c - (j : ℤ)) i * Ring.choose (-l - 1) (b - j - i)) =
          Ring.choose l j *
            (chooseNat n (c + (j : ℤ)) * Ring.choose ((n : ℤ) - c - (j : ℤ)) i) *
            Ring.choose (-l - 1) (b - (j + i)) by
          rw [show b - j - i = b - (j + i) by omega]; ring,
        hshift, hneg]
      ring
    rw [Finset.sum_congr rfl hj_exp, sum_triangle_add]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    dsimp only [term]
    rw [← Finset.mul_sum, ← ring_add_choose_range l (c + (h : ℤ)) h,
      show l + (c + (h : ℤ)) = c + l + (h : ℤ) by ring, chooseNat]
    ring

/-- Concrete inner-lower-layer counterexample at $k = 2$, $n = 5$, $B = 0$, $C = 2$ showing that
using $l_C(c)$ as the lower binomial index (with negative lower indices vanishing) differs from
$G_2(5, 0, 2)$. -/
theorem counterexample_ternaryF_lower_index :
    (∑ c ∈ (Finset.Icc (0 : ℤ) 5).filter (fun c : ℤ ↦ c ≡ 2 [ZMOD 3]),
      let l : ℤ := (2 - c) / 3
      ((5 : ℕ).choose c.toNat : ℤ) *
        (if 0 ≤ l then Ring.choose l l.toNat else 0) *
        (if 0 ≤ c + l then Ring.choose (c + l) (c + l).toNat else 0)) ≠
      ternaryG 2 5 0 2 := by
  rw [ternaryG_def]
  decide

/-! ### Base cases, exact symmetries, three-term recurrence, and positivity of $F_k(n, B, C)$ -/

/-- Evaluation of $F_k(n, 0, C)$ as the modular binomial sum $\sum_{c \equiv C \pmod{k + 1}}
\binom{n}{c}$. -/
theorem ternaryF_zero_B (k n : ℕ) (C : ℤ) :
    ternaryF k n 0 C = (Nat.modChooseSum (k + 1) n C : ℤ) := by
  rw [← ternaryG_eq_ternaryF, show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, ternaryG_eq_sum_innerGR,
    Nat.modChooseSum_def, Nat.modChooseIndices_def, Nat.cast_sum]
  symm
  refine Finset.sum_bij (fun i _ ↦ (i : ℤ)) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hi ⊢
    exact ⟨⟨by omega, by omega⟩, hi.2⟩
  · intro i₁ _ i₂ _ h; exact_mod_cast h
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_Icc] at hc
    refine ⟨c.toNat, ?_, Int.toNat_of_nonneg (by omega)⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    rw [Int.toNat_of_nonneg (by omega)]
    exact ⟨by omega, hc.2⟩
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    dsimp only
    unfold innerGR chooseNat
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Ring.choose_zero_right,
      Nat.cast_zero, add_zero, Nat.sub_zero, one_mul, mul_one, Int.toNat_natCast]
    exact (ite_eq_left_iff.mpr fun h ↦ (h ⟨by positivity, by omega⟩).elim).symm

/-- Strict positivity $F_k(n, 0, C) > 0$ when $0 \le C$ and $2 C \le n$. -/
theorem ternaryF_zero_B_pos {k n : ℕ} {C : ℤ} (hC0 : 0 ≤ C) (hhi : 2 * C ≤ (n : ℤ)) :
    0 < ternaryF k n 0 C := by
  rw [ternaryF_zero_B]
  exact_mod_cast Nat.modChooseSum_pos_iff.mpr
    ⟨C.toNat, Nat.mem_modChooseIndices.mpr ⟨by omega, by rw [Int.toNat_of_nonneg hC0]⟩⟩

/-- Non-strict step inequality $F_k(n, 0, C - 1) \le F_k(n, 0, C)$ for $1 \le k$ and
$n - k < 2 C \le n$. -/
theorem ternaryF_zero_B_ge_pred {k n : ℕ} (hk : 1 ≤ k) {C : ℤ}
    (hlo : (n : ℤ) - (k : ℤ) < 2 * C) (hhi : 2 * C ≤ (n : ℤ)) :
    ternaryF k n 0 (C - 1) ≤ ternaryF k n 0 C := by
  rw [ternaryF_zero_B, ternaryF_zero_B]
  exact_mod_cast Nat.modChooseSum_sub_one_le (q := k + 1) (by omega) (by omega) hhi

/-- Strict step inequality $F_k(n, 0, C - 1) < F_k(n, 0, C)$ for $2 \le k$, $0 \le C$, and
$n - k < 2 C \le n$. -/
theorem ternaryF_zero_B_gt_pred {k n : ℕ} (hk : 2 ≤ k) {C : ℤ} (hC0 : 0 ≤ C)
    (hlo : (n : ℤ) - (k : ℤ) < 2 * C) (hhi : 2 * C ≤ (n : ℤ)) :
    ternaryF k n 0 (C - 1) < ternaryF k n 0 C := by
  rw [ternaryF_zero_B, ternaryF_zero_B]
  exact_mod_cast Nat.modChooseSum_sub_one_lt (q := k + 1) (by omega) hC0 (by omega) hhi

/-- Closed form of $U(A, 0)$ for $1 \le k$ and $A \le n$: equal to $\binom{n - 1}{A - 1}$ for
$A \ge 1$, $1$ at $(n, A) = (0, 0)$, and $0$ at $A = 0 < n$. -/
theorem ternaryAuxU_zero_right {n k A : ℕ} (hk : 1 ≤ k) (hAn : A ≤ n) :
    ternaryAuxU n k (A : ℤ) 0 =
      if A = 0 then (if n = 0 then 1 else 0) else ((n - 1).choose (A - 1) : ℤ) := by
  have htri0 : ∀ m : ℕ, m ≤ n → trinomial n (m : ℤ) 0 = (n.choose m : ℤ) := fun m hm ↦ by
    simpa using trinomial_natCast (n := n) (a := m) (c := 0) (by omega)
  generalize hr : n - A = r
  induction r generalizing A with
  | zero =>
    obtain rfl : A = n := by omega
    rw [ternaryAuxU_of_ge (by positivity) (by positivity) (by omega) (by positivity),
      htri0 A le_rfl, trinomial_of_neg_right (by omega),
      ternaryAuxU_of_invalid (by omega), ternaryAuxU_of_invalid (by omega),
      ternaryAuxU_of_invalid (by omega)]
    rcases Nat.eq_zero_or_pos A with rfl | hpos
    · simp
    · simp [Nat.ne_of_gt hpos]
  | succ r ih =>
    have hlt : A < n := by omega
    rw [ternaryAuxU_of_ge (by positivity) (by positivity) (by omega) (by positivity),
      htri0 A (by omega), trinomial_of_neg_right (by omega),
      show ((A : ℤ) + 1) = ((A + 1 : ℕ) : ℤ) by push_cast; rfl,
      ih (A := A + 1) (by omega) (by omega),
      ternaryAuxU_of_invalid (by omega), ternaryAuxU_of_invalid (by omega)]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      sub_zero, add_zero]
    rcases Nat.eq_zero_or_pos A with rfl | hpos
    · simp [Nat.ne_of_gt hlt]
    · rw [ite_eq_right_iff.mpr (by omega)]
      have hpasc := Nat.choose_succ_succ' (n - 1) (A - 1)
      rw [show n - 1 + 1 = n by omega, show A - 1 + 1 = A by omega] at hpasc
      rw [hpasc, Nat.cast_add]; ring

/-- Vanishing $F_k(n, B, -1) = 0$ whenever $n - k < B$. -/
theorem ternaryF_neg_one_of_gt {k n B : ℕ} (hlo : (n : ℤ) - (k : ℤ) < (B : ℤ)) :
    ternaryF k n (B : ℤ) (-1) = 0 := by
  rw [← ternaryG_eq_ternaryF, ternaryG_eq_lower_add_upper, ternaryGLower_of_neg (by omega),
    zero_add]
  have hdual := ternaryGLower_eq_upper_dual k n B ((n : ℤ) - (B : ℤ) - (k : ℤ))
  rw [show (n : ℤ) - (B : ℤ) - ((n : ℤ) - (B : ℤ) - (k : ℤ)) - (k : ℤ) - 1 = -1 by ring]
    at hdual
  rw [← hdual, ternaryGLower_of_neg (by omega)]

private theorem ternaryF_zero_C_eq {k n B : ℕ} (hBn : B ≤ n)
    (hlo : (n : ℤ) - (k : ℤ) < (B : ℤ)) :
    ternaryF k n (B : ℤ) 0 =
      if B = n then (if n = 0 then 1 else 0) else ((n - 1).choose (n - B - 1) : ℤ) := by
  have hk : 1 ≤ k := by omega
  have hsub := ternaryAuxU_sub_eq_ternaryG_sub (n := n) hk (A := n - B) (C := 0) (by omega)
    (Nat.zero_le _) (by omega)
  rw [show n - (n - B) - 0 = B by omega, ternaryG_eq_ternaryF, ternaryG_eq_ternaryF] at hsub
  simp only [Nat.cast_zero, zero_sub, zero_add] at hsub
  rw [ternaryAuxU_of_invalid (a := ((n - B : ℕ) : ℤ) - (k : ℤ)) (by omega),
    ternaryF_neg_one_of_gt hlo, sub_zero, sub_zero] at hsub
  rw [← hsub, ternaryAuxU_zero_right hk (by omega)]
  by_cases hB : B = n <;> [simp [hB]; rw [ite_eq_right_iff.mpr (by omega),
    ite_eq_right_iff.mpr (by omega)]]

/-- Non-negativity $0 \le F_k(n, B, 0)$ for $B \le n$ and $n - k < B$. -/
theorem ternaryF_zero_C_nonneg {k n B : ℕ} (hBn : B ≤ n) (hlo : (n : ℤ) - (k : ℤ) < (B : ℤ)) :
    0 ≤ ternaryF k n (B : ℤ) 0 := by
  rw [ternaryF_zero_C_eq hBn hlo]; split_ifs <;> positivity

/-- Characterization $F_k(n, B, 0) = 0 \iff B = n$ for $1 \le n$, $B \le n$, and $n - k < B$. -/
theorem ternaryF_zero_C_eq_zero_iff {k n B : ℕ} (hn : 1 ≤ n) (hBn : B ≤ n)
    (hlo : (n : ℤ) - (k : ℤ) < (B : ℤ)) :
    ternaryF k n (B : ℤ) 0 = 0 ↔ B = n := by
  rw [ternaryF_zero_C_eq hBn hlo]
  by_cases hB : B = n
  · simp [hB, Nat.ne_of_gt hn]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hB h).elim)]
    have hpos : 0 < (n - 1).choose (n - B - 1) := Nat.choose_pos (by omega)
    exact ⟨fun h ↦ by omega, fun h ↦ (hB h).elim⟩

/-- Exact reflection symmetry $F_k(n, B, C) = F_k(n, B, n - B - C - k - 1)$. -/
theorem ternaryF_symm (k n : ℕ) (B C : ℤ) :
    ternaryF k n B C = ternaryF k n B ((n : ℤ) - B - C - (k : ℤ) - 1) := by
  by_cases hB : B < 0
  · rw [ternaryF_of_neg hB, ternaryF_of_neg hB]
  · rw [(Int.toNat_of_nonneg (not_lt.mp hB)).symm, ← ternaryG_eq_ternaryF,
      ← ternaryG_eq_ternaryF]
    set b := B.toNat
    set C' : ℤ := (n : ℤ) - (b : ℤ) - C - (k : ℤ) - 1
    have h1 := ternaryGLower_eq_upper_dual k n b C
    have h2 := ternaryGLower_eq_upper_dual k n b C'
    rw [show (n : ℤ) - (b : ℤ) - C' - (k : ℤ) - 1 = C by dsimp [C']; ring] at h2
    rw [ternaryG_eq_lower_add_upper k n b C, ternaryG_eq_lower_add_upper k n b C', h1, ← h2]
    ring

private theorem innerGR_pasc (m b : ℕ) (c l r : ℤ) :
    innerGR m (b + 1) c l r + innerGR m b c l r = innerGR m (b + 1) c l (r + 1) := by
  unfold innerGR
  rw [Finset.sum_range_succ _ (b + 1),
    Finset.sum_range_succ (fun j ↦ Ring.choose l j * chooseNat m (c + (j : ℤ)) *
      Ring.choose ((m : ℤ) - c - (j : ℤ) + (r + 1)) (b + 1 - j)) (b + 1)]
  simp only [Nat.sub_self, Ring.choose_zero_right, mul_one]
  have hmid :
      (∑ j ∈ Finset.range (b + 1),
        Ring.choose l j * chooseNat m (c + (j : ℤ)) *
          Ring.choose ((m : ℤ) - c - (j : ℤ) + r) (b + 1 - j)) +
      (∑ j ∈ Finset.range (b + 1),
        Ring.choose l j * chooseNat m (c + (j : ℤ)) *
          Ring.choose ((m : ℤ) - c - (j : ℤ) + r) (b - j)) =
      ∑ j ∈ Finset.range (b + 1),
        Ring.choose l j * chooseNat m (c + (j : ℤ)) *
          Ring.choose ((m : ℤ) - c - (j : ℤ) + (r + 1)) (b + 1 - j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hp := Ring.choose_succ_succ ((m : ℤ) - c - (j : ℤ) + r) (b - j)
    rw [show (m : ℤ) - c - (j : ℤ) + r + 1 = (m : ℤ) - c - (j : ℤ) + (r + 1) by ring,
      show b - j + 1 = b + 1 - j by omega] at hp
    rw [hp]; ring
  linarith

/-- Adjacent-$B$ reflection symmetry
$F_k(m, B, C) + F_k(m, B - 1, C) = F_k(m, B, m - B - C) + F_k(m, B - 1, m - B - C)$. -/
theorem ternaryF_add_pred_B_symm (k m : ℕ) (B C : ℤ) :
    ternaryF k m B C + ternaryF k m (B - 1) C =
      ternaryF k m B ((m : ℤ) - B - C) + ternaryF k m (B - 1) ((m : ℤ) - B - C) := by
  by_cases hB0 : B ≤ 0
  · rcases lt_or_eq_of_le hB0 with hneg | rfl
    · rw [ternaryF_of_neg hneg, ternaryF_of_neg (by omega), ternaryF_of_neg hneg,
        ternaryF_of_neg (by omega)]
    · rw [ternaryF_of_neg (by omega : (0 : ℤ) - 1 < 0),
        ternaryF_of_neg (by omega : (0 : ℤ) - 1 < 0), add_zero, add_zero, ternaryF_zero_B,
        ternaryF_zero_B, sub_zero]
      exact_mod_cast (Nat.modChooseSum_symm (k + 1) m C).symm
  · set b : ℕ := (B - 1).toNat
    rw [show B - 1 = (b : ℤ) by omega, show B = ((b + 1 : ℕ) : ℤ) by omega,
      ← ternaryG_eq_ternaryF, ← ternaryG_eq_ternaryF, ← ternaryG_eq_ternaryF,
      ← ternaryG_eq_ternaryF]
    set q : ℤ := ((k + 1 : ℕ) : ℤ)
    have hcomb : ∀ D : ℤ,
        ternaryG k m ((b + 1 : ℕ) : ℤ) D + ternaryG k m (b : ℤ) D =
          ∑ c ∈ (Finset.Icc (-((b + 1 : ℕ) : ℤ)) (m : ℤ)).filter (fun c : ℤ ↦ c ≡ D [ZMOD q]),
            innerGR m (b + 1) c ((D - c) / q) (-((D - c) / q)) := by
      intro D
      rw [ternaryG_eq_sum_innerGR, ternaryG_eq_sum_innerGR]
      dsimp only
      rw [← sum_Icc_filter_innerGR m b (lo := -((b + 1 : ℕ) : ℤ)) (hi := (m : ℤ)) (by omega)
          le_rfl q D (fun l ↦ -l - 1), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hp := innerGR_pasc m b c ((D - c) / q) (-((D - c) / q) - 1)
      rwa [show -((D - c) / q) - 1 + 1 = -((D - c) / q) by ring] at hp
    set C' : ℤ := (m : ℤ) - ((b + 1 : ℕ) : ℤ) - C
    rw [hcomb C, hcomb C']
    refine Finset.sum_bij (fun c _ ↦ (m : ℤ) - ((b + 1 : ℕ) : ℤ) - c) ?_ ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_Icc] at hc ⊢
      obtain ⟨t, ht⟩ := hc.2.dvd
      exact ⟨⟨by omega, by omega⟩, Int.modEq_iff_dvd.mpr ⟨-t, by dsimp [C']; linarith⟩⟩
    · intro _ _ _ _ h; omega
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha
      obtain ⟨t, ht⟩ := ha.2.dvd
      refine ⟨(m : ℤ) - ((b + 1 : ℕ) : ℤ) - a, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩,
        Int.modEq_iff_dvd.mpr ⟨-t, by push_cast [C'] at ht ⊢; linarith⟩⟩
    · intro c hc
      simp only [Finset.mem_filter] at hc
      obtain ⟨t, ht⟩ := hc.2.dvd
      have hl0 : (C - c) / q = t := by rw [ht, Int.mul_ediv_cancel_left _ (by positivity)]
      have hl1 : (C' - ((m : ℤ) - ((b + 1 : ℕ) : ℤ) - c)) / q = -t := by
        rw [show C' - ((m : ℤ) - ((b + 1 : ℕ) : ℤ) - c) = q * (-t) by dsimp [C']; linarith,
          Int.mul_ediv_cancel_left _ (by positivity)]
      rw [hl0, hl1, innerGR_symm, neg_neg]

/-- Concrete counterexample refuting the unshifted identity
$F_k(n, B, C) = F_k(n, B, n - B - C)$ at $k = 2$, $n = 6$, $B = 1$, $C = 0$ ($51 \ne 52$). -/
theorem counterexample_symmetry_lemma_literal :
    ternaryF 2 6 1 0 ≠ ternaryF 2 6 1 5 := by
  rw [ternaryF_def, ternaryF_def]; decide

private theorem chooseNat_succ (n : ℕ) (x : ℤ) :
    chooseNat (n + 1) x = chooseNat n x + chooseNat n (x - 1) := by
  by_cases hx0 : x ≤ 0
  · rcases lt_or_eq_of_le hx0 with hneg | rfl
    · rw [chooseNat_of_invalid (by omega), chooseNat_of_invalid (by omega),
        chooseNat_of_invalid (by omega), add_zero]
    · unfold chooseNat
      rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨le_rfl, by positivity⟩).elim,
        ite_eq_left_iff.mpr fun h ↦ (h ⟨le_rfl, by positivity⟩).elim,
        ite_eq_right_iff.mpr (by omega)]
      simp
  · by_cases hxn : x ≤ (n : ℤ)
    · unfold chooseNat
      rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨by omega, by omega⟩).elim,
        ite_eq_left_iff.mpr fun h ↦ (h ⟨by omega, hxn⟩).elim,
        ite_eq_left_iff.mpr fun h ↦ (h ⟨by omega, by omega⟩).elim,
        show x.toNat = (x - 1).toNat + 1 by omega, Nat.choose_succ_succ', Nat.cast_add,
        add_comm]
    · by_cases hxn1 : x = ((n + 1 : ℕ) : ℤ)
      · subst hxn1; unfold chooseNat
        rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨by positivity, le_rfl⟩).elim,
          ite_eq_right_iff.mpr (by omega),
          ite_eq_left_iff.mpr fun h ↦ (h ⟨by omega, by omega⟩).elim]
        simp
      · rw [chooseNat_of_invalid (by omega), chooseNat_of_invalid (by omega),
          chooseNat_of_invalid (by omega), add_zero]

/-- Three-term Pascal recurrence
$F_k(n + 1, B, C) = F_k(n, B, C) + F_k(n, B - 1, C) + F_k(n, B, C - 1)$. -/
theorem ternaryF_succ_n (k n : ℕ) (B C : ℤ) :
    ternaryF k (n + 1) B C =
      ternaryF k n B C + ternaryF k n (B - 1) C + ternaryF k n B (C - 1) := by
  by_cases hB0 : B ≤ 0
  · rcases lt_or_eq_of_le hB0 with hneg | rfl
    · rw [ternaryF_of_neg hneg, ternaryF_of_neg hneg, ternaryF_of_neg (by omega),
        ternaryF_of_neg hneg]; ring
    · rw [ternaryF_of_neg (by omega : (0 : ℤ) - 1 < 0), add_zero, ternaryF_zero_B,
        ternaryF_zero_B, ternaryF_zero_B]
      exact_mod_cast Nat.modChooseSum_succ (k + 1) n C
  · set b : ℕ := (B - 1).toNat
    rw [show B - 1 = (b : ℤ) by omega, show B = ((b + 1 : ℕ) : ℤ) by omega,
      ← ternaryG_eq_ternaryF, ← ternaryG_eq_ternaryF, ← ternaryG_eq_ternaryF,
      ← ternaryG_eq_ternaryF, ternaryG_eq_sum_innerGR, ternaryG_eq_sum_innerGR,
      ternaryG_eq_sum_innerGR, ternaryG_eq_sum_innerGR]
    dsimp only
    set q : ℤ := ((k + 1 : ℕ) : ℤ)
    set S_succ := (Finset.Icc (-((b + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ)).filter
      (fun c : ℤ ↦ c ≡ C [ZMOD q])
    have hsplit_inner : ∀ c ∈ S_succ,
        innerGR (n + 1) (b + 1) c ((C - c) / q) (-((C - c) / q) - 1) =
          (innerGR n (b + 1) c ((C - c) / q) (-((C - c) / q) - 1) +
            innerGR n b c ((C - c) / q) (-((C - c) / q) - 1)) +
          innerGR n (b + 1) (c - 1) ((C - c) / q) (-((C - c) / q) - 1) := by
      intro c _
      set l : ℤ := (C - c) / q
      have h1 : innerGR (n + 1) (b + 1) c l (-l - 1) =
          innerGR n (b + 1) c l (-l) + innerGR n (b + 1) (c - 1) l (-l - 1) := by
        unfold innerGR
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [chooseNat_succ n (c + (j : ℤ)), show c + (j : ℤ) - 1 = c - 1 + (j : ℤ) by ring,
          show ((n + 1 : ℕ) : ℤ) - c - (j : ℤ) + (-l - 1) =
            (n : ℤ) - c - (j : ℤ) + (-l) by push_cast; ring,
          show (n : ℤ) - (c - 1) - (j : ℤ) + (-l - 1) =
            (n : ℤ) - c - (j : ℤ) + (-l) by ring]
        ring
      have h2 := (innerGR_pasc n b c l (-l - 1)).symm
      rw [show -l - 1 + 1 = -l by ring] at h2
      rw [h1, h2]
    rw [Finset.sum_congr rfl hsplit_inner, Finset.sum_add_distrib, Finset.sum_add_distrib,
      sum_Icc_filter_innerGR n (b + 1) le_rfl (by omega) q C (fun l ↦ -l - 1),
      sum_Icc_filter_innerGR n b (by omega) (by omega) q C (fun l ↦ -l - 1)]
    congr 1
    have hshift :
        (∑ c ∈ S_succ, innerGR n (b + 1) (c - 1) ((C - c) / q) (-((C - c) / q) - 1)) =
        ∑ c' ∈ (Finset.Icc (-((b + 1 : ℕ) : ℤ) - 1) (n : ℤ)).filter
            (fun c' : ℤ ↦ c' ≡ C - 1 [ZMOD q]),
          innerGR n (b + 1) c' ((C - 1 - c') / q) (-((C - 1 - c') / q) - 1) := by
      refine Finset.sum_bij (fun c _ ↦ c - 1) ?_ ?_ ?_ ?_
      · intro c hc
        simp only [S_succ, Finset.mem_filter, Finset.mem_Icc] at hc ⊢
        exact ⟨⟨by omega, by omega⟩, hc.2.sub_right 1⟩
      · intro _ _ _ _ h; omega
      · intro c' hc'
        simp only [S_succ, Finset.mem_filter, Finset.mem_Icc] at hc' ⊢
        exact ⟨c' + 1, ⟨⟨by omega, by omega⟩, by simpa using hc'.2.add_right 1⟩, by ring⟩
      · intro c _
        rw [show C - 1 - (c - 1) = C - c by ring]
    rw [hshift, sum_Icc_filter_innerGR n (b + 1) (by omega) le_rfl q (C - 1) (fun l ↦ -l - 1)]

private theorem ternaryF_diff_succ_n (k n : ℕ) (B C : ℤ) :
    ternaryF k (n + 1) B C - ternaryF k (n + 1) B (C - 1) =
      (ternaryF k n B C - ternaryF k n B (C - 1)) +
        (ternaryF k n (B - 1) C - ternaryF k n (B - 1) (C - 1)) +
        (ternaryF k n B (C - 1) - ternaryF k n B (C - 2)) := by
  rw [ternaryF_succ_n k n B C, ternaryF_succ_n k n B (C - 1), show C - 1 - 1 = C - 2 by ring]
  ring

private theorem ternaryF_upper_boundary_cancel (k m : ℕ) (B C : ℤ)
    (hup : B + 2 * C = ((m + 1 : ℕ) : ℤ)) :
    (ternaryF k m B C - ternaryF k m B (C - 1)) +
      (ternaryF k m (B - 1) C - ternaryF k m (B - 1) (C - 1)) = 0 := by
  have hsym := ternaryF_add_pred_B_symm k m B C
  rw [show (m : ℤ) - B - C = C - 1 by omega] at hsym; linarith

private theorem ternaryF_lower_boundary_cancel (k m : ℕ) (B C : ℤ)
    (hlo : B + 2 * C = (m : ℤ) + 2 - (k : ℤ)) :
    ternaryF k m B (C - 1) - ternaryF k m B (C - 2) = 0 := by
  have hsym := ternaryF_symm k m B (C - 1)
  rw [show (m : ℤ) - B - (C - 1) - (k : ℤ) - 1 = C - 2 by omega] at hsym; linarith

/-- Non-strict inner-lower monotonicity $F_k(n, B, C - 1) \le F_k(n, B, C)$ for $1 \le k$ and
$n - k < B + 2 C \le n$. -/
theorem ternaryF_ge_pred {k n B C : ℕ} (hk : 1 ≤ k)
    (hlo : (n : ℤ) - (k : ℤ) < (B : ℤ) + 2 * (C : ℤ)) (hhi : B + 2 * C ≤ n) :
    ternaryF k n (B : ℤ) ((C : ℤ) - 1) ≤ ternaryF k n (B : ℤ) (C : ℤ) := by
  induction n generalizing B C with
  | zero =>
    obtain ⟨rfl, rfl⟩ : B = 0 ∧ C = 0 := by omega
    exact le_trans (le_of_eq (ternaryF_neg_one_of_gt hlo))
      (ternaryF_zero_C_nonneg (by omega) hlo)
  | succ m ih =>
    rcases Nat.eq_zero_or_pos C with rfl | hC
    · exact le_trans (le_of_eq (ternaryF_neg_one_of_gt (by omega)))
        (ternaryF_zero_C_nonneg (by omega) (by omega))
    · rcases Nat.eq_zero_or_pos B with rfl | hB
      · exact ternaryF_zero_B_ge_pred hk (by omega) (by omega)
      · rw [← sub_nonneg, ternaryF_diff_succ_n]
        have hB1 : (B : ℤ) - 1 = ((B - 1 : ℕ) : ℤ) := by omega
        have hC1 : (C : ℤ) - 1 = ((C - 1 : ℕ) : ℤ) := by omega
        have hC2 : (C : ℤ) - 2 = ((C - 1 : ℕ) : ℤ) - 1 := by omega
        by_cases hup : B + 2 * C = m + 1
        · rw [ternaryF_upper_boundary_cancel k m (B : ℤ) (C : ℤ) (by exact_mod_cast hup),
            zero_add]
          by_cases hlow_eq : (B : ℤ) + 2 * (C : ℤ) = (m : ℤ) + 2 - (k : ℤ)
          · rw [ternaryF_lower_boundary_cancel k m (B : ℤ) (C : ℤ) hlow_eq]
          · rw [hC1, hC2, sub_nonneg]
            exact ih (B := B) (C := C - 1) (by omega) (by omega)
        · have hd1 : 0 ≤ ternaryF k m (B : ℤ) (C : ℤ) - ternaryF k m (B : ℤ) ((C : ℤ) - 1) :=
            sub_nonneg.mpr (ih (B := B) (C := C) (by omega) (by omega))
          have hd2 : 0 ≤ ternaryF k m ((B : ℤ) - 1) (C : ℤ) -
              ternaryF k m ((B : ℤ) - 1) ((C : ℤ) - 1) := by
            rw [hB1]; exact sub_nonneg.mpr (ih (B := B - 1) (C := C) (by omega) (by omega))
          by_cases hlow_eq : (B : ℤ) + 2 * (C : ℤ) = (m : ℤ) + 2 - (k : ℤ)
          · rw [ternaryF_lower_boundary_cancel k m (B : ℤ) (C : ℤ) hlow_eq]; linarith
          · have hd3 : 0 ≤ ternaryF k m (B : ℤ) ((C : ℤ) - 1) -
                ternaryF k m (B : ℤ) ((C : ℤ) - 2) := by
              rw [hC1, hC2]
              exact sub_nonneg.mpr (ih (B := B) (C := C - 1) (by omega) (by omega))
            linarith

/-- Sharp equality characterization $F_k(n, B, C) = F_k(n, B, C - 1) \iff B = n \wedge C = 0$
for $2 \le k$, $1 \le n$, and $n - k < B + 2 C \le n$. -/
theorem ternaryF_eq_pred_iff {k n B C : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (hlo : (n : ℤ) - (k : ℤ) < (B : ℤ) + 2 * (C : ℤ)) (hhi : B + 2 * C ≤ n) :
    ternaryF k n (B : ℤ) (C : ℤ) = ternaryF k n (B : ℤ) ((C : ℤ) - 1) ↔ B = n ∧ C = 0 := by
  induction n generalizing B C with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos C with rfl | hC
    · simp only [Nat.cast_zero, zero_sub, and_true]
      rw [ternaryF_neg_one_of_gt (by omega)]
      exact ternaryF_zero_C_eq_zero_iff hn (by omega) (by omega)
    · have hne_rhs : ¬ (B = m + 1 ∧ C = 0) := fun h ↦ by omega
      suffices hgt : 0 < ternaryF k (m + 1) (B : ℤ) (C : ℤ) -
          ternaryF k (m + 1) (B : ℤ) ((C : ℤ) - 1) by
        exact ⟨fun h ↦ by linarith, fun h ↦ (hne_rhs h).elim⟩
      rcases Nat.eq_zero_or_pos B with rfl | hB
      · exact sub_pos.mpr (ternaryF_zero_B_gt_pred hk (by positivity) (by omega) (by omega))
      · have hm_pos : 1 ≤ m := by omega
        rw [ternaryF_diff_succ_n]
        have hB1 : (B : ℤ) - 1 = ((B - 1 : ℕ) : ℤ) := by omega
        have hC1 : (C : ℤ) - 1 = ((C - 1 : ℕ) : ℤ) := by omega
        have hC2 : (C : ℤ) - 2 = ((C - 1 : ℕ) : ℤ) - 1 := by omega
        by_cases hup : B + 2 * C = m + 1
        · rw [ternaryF_upper_boundary_cancel k m (B : ℤ) (C : ℤ) (by exact_mod_cast hup),
            zero_add, hC1, hC2]
          have hge := ternaryF_ge_pred (k := k) (n := m) (B := B) (C := C - 1) (by omega)
            (by omega) (by omega)
          have hne : ternaryF k m (B : ℤ) ((C - 1 : ℕ) : ℤ) ≠
              ternaryF k m (B : ℤ) (((C - 1 : ℕ) : ℤ) - 1) := fun heq ↦ by
            have := (ih hm_pos (B := B) (C := C - 1) (by omega) (by omega)).mp heq; omega
          omega
        · have hge1 := ternaryF_ge_pred (k := k) (n := m) (B := B) (C := C) (by omega)
            (by omega) (by omega)
          have hne1 : ternaryF k m (B : ℤ) (C : ℤ) ≠
              ternaryF k m (B : ℤ) ((C : ℤ) - 1) := fun heq ↦ by
            have := (ih hm_pos (B := B) (C := C) (by omega) (by omega)).mp heq; omega
          have hge2 : 0 ≤ ternaryF k m ((B : ℤ) - 1) (C : ℤ) -
              ternaryF k m ((B : ℤ) - 1) ((C : ℤ) - 1) := by
            rw [hB1]; exact sub_nonneg.mpr (ternaryF_ge_pred (by omega) (by omega) (by omega))
          by_cases hlow_eq : (B : ℤ) + 2 * (C : ℤ) = (m : ℤ) + 2 - (k : ℤ)
          · rw [ternaryF_lower_boundary_cancel k m (B : ℤ) (C : ℤ) hlow_eq, add_zero]; omega
          · have hge3 : 0 ≤ ternaryF k m (B : ℤ) ((C : ℤ) - 1) -
                ternaryF k m (B : ℤ) ((C : ℤ) - 2) := by
              rw [hC1, hC2]
              exact sub_nonneg.mpr (ternaryF_ge_pred (by omega) (by omega) (by omega))
            omega

/-- Strict inner-lower inequality $F_k(n, B, C - 1) < F_k(n, B, C)$ for $2 \le k$, $1 \le n$,
$n - k < B + 2 C \le n$, and $(B, C) \ne (n, 0)$. -/
theorem ternaryF_gt_pred {k n B C : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (hlo : (n : ℤ) - (k : ℤ) < (B : ℤ) + 2 * (C : ℤ)) (hhi : B + 2 * C ≤ n)
    (hne : ¬ (B = n ∧ C = 0)) :
    ternaryF k n (B : ℤ) ((C : ℤ) - 1) < ternaryF k n (B : ℤ) (C : ℤ) := by
  have hle := ternaryF_ge_pred (by omega) hlo hhi
  have hneq : ternaryF k n (B : ℤ) (C : ℤ) ≠ ternaryF k n (B : ℤ) ((C : ℤ) - 1) := fun heq ↦
    hne ((ternaryF_eq_pred_iff hk hn hlo hhi).mp heq)
  omega

/-- Non-negativity of $U(A, C) - U(A - k, C + k)$ on inner lower types $(A, C)$ for
$1 \le k$. -/
theorem ternaryAuxU_sub_nonneg {n k A C : ℕ} (hk : 1 ≤ k) (hAC : A + C ≤ n) (hlow : C ≤ A)
    (hinner : A - C < k) :
    0 ≤ ternaryAuxU n k (A : ℤ) (C : ℤ) -
      ternaryAuxU n k ((A : ℤ) - (k : ℤ)) ((C : ℤ) + (k : ℤ)) := by
  rw [ternaryAuxU_sub_eq_ternaryG_sub hk hAC hlow hinner, ternaryG_eq_ternaryF,
    ternaryG_eq_ternaryF, sub_nonneg]
  exact ternaryF_ge_pred hk (by omega) (by omega)

/-- Strict positivity of $U(A, C) - U(A - k, C + k)$ on inner lower types $(A, C) \ne (0, 0)$
for $2 \le k$ and $1 \le n$. -/
theorem ternaryAuxU_sub_pos {n k A C : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) (hAC : A + C ≤ n)
    (hlow : C ≤ A) (hinner : A - C < k) (hne : ¬ (A = 0 ∧ C = 0)) :
    0 < ternaryAuxU n k (A : ℤ) (C : ℤ) -
      ternaryAuxU n k ((A : ℤ) - (k : ℤ)) ((C : ℤ) + (k : ℤ)) := by
  rw [ternaryAuxU_sub_eq_ternaryG_sub (by omega) hAC hlow hinner, ternaryG_eq_ternaryF,
    ternaryG_eq_ternaryF, sub_pos]
  exact ternaryF_gt_pred hk hn (by omega) (by omega) (by omega)

/-- Concrete $k = 1$ boundary witness showing $F_1(2, 0, 1) = F_1(2, 0, 0)$ even though
$(B, C) = (0, 1) \ne (2, 0)$. -/
theorem counterexample_lemma25_k_eq_one :
    ternaryF 1 2 0 1 = ternaryF 1 2 0 0 := by
  rw [ternaryF_zero_B, ternaryF_zero_B, Nat.modChooseSum_def, Nat.modChooseSum_def,
    Nat.modChooseIndices_def, Nat.modChooseIndices_def]
  decide

end Papers.arxiv_2509_26493
