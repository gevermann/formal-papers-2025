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

public import Papers.arxiv_2509_26493.Defs
public import Papers.arxiv_2509_26493.TernaryBinomial

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Outer-Layer Recurrences, Figurate Unfoldings, and Inner-to-Auxiliary Weight Reduction

This module establishes coordinate-swap symmetry of `ternaryTypeWeightW` and `ternaryAuxU`,
derives the outer-layer and inner-layer step recurrences for `ternaryTypeWeightW` by comparing
covering chain orbits at adjacent types $(a, c)$ and $(a + 1, c - 1)$, proves the shifted
figurate unfoldings and strict positivity of outer-layer weights, proves the dual upper-type
equations, relates inner-layer weights $W$ to differences of the auxiliary weight $U$, and
deduces unified non-negativity and strict positivity of $W(a, c)$ across all valid ternary
types under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_26493.ternaryTypeWeightW_symm`,
  `Papers.arxiv_2509_26493.ternaryAuxU_symm`.
- `Papers.arxiv_2509_26493.ternaryTypeWeightW_outer_lower_eq`,
  `Papers.arxiv_2509_26493.ternaryTypeWeightW_eq_ternaryAuxU_of_outer`,
  `Papers.arxiv_2509_26493.figurateSumR_zero_outer`,
  `Papers.arxiv_2509_26493.figurateSumR_step`,
  `Papers.arxiv_2509_26493.figurateSumR_nonneg`,
  `Papers.arxiv_2509_26493.ternaryTypeWeightW_outer_pos`.
- `Papers.arxiv_2509_26493.ternaryTypeWeightW_outer_upper_eq`,
  `Papers.arxiv_2509_26493.figurateSumRPrime_eq_symm`,
  `Papers.arxiv_2509_26493.figurateSumRPrime_zero_outer`,
  `Papers.arxiv_2509_26493.figurateSumRPrime_step`.
- `Papers.arxiv_2509_26493.ternaryTypeWeightW_inner_lower_eq`,
  `Papers.arxiv_2509_26493.ternaryTypeWeightW_eq_sub_of_inner_lower`,
  `Papers.arxiv_2509_26493.ternaryTypeWeightW_eq_sub_of_inner_upper`.
- `Papers.arxiv_2509_26493.ternaryTypeWeightW_zero_zero`,
  `Papers.arxiv_2509_26493.ternaryTypeWeightW_nonneg`,
  `Papers.arxiv_2509_26493.ternaryTypeWeightW_pos`.

## Source correspondence

Source file: `main.tex` (`arXiv:2509.26493`):

- Section 4.5, and
  outer-type positivity (lines 539–688): `ternaryTypeWeightW_symm`,
  `ternaryTypeWeightW_outer_lower_eq`, `figurateSumR_zero_outer`, `figurateSumR_step`,
  `figurateSumR_nonneg`, `ternaryTypeWeightW_outer_pos`.
- Section 4.6, and
  `\label{eq_step_2_prime}` (lines 690–729): `ternaryTypeWeightW_outer_upper_eq`,
  `figurateSumRPrime_eq_symm`, `figurateSumRPrime_zero_outer`, `figurateSumRPrime_step`.
- Section 4.7, `\label{x_definition}` and the inner-type relation
  $W(a, c) = U(a, c) - U(a - k, c + k)$ (lines 730–779): `ternaryAuxU_symm`,
  `ternaryTypeWeightW_eq_ternaryAuxU_of_outer`, `ternaryTypeWeightW_inner_lower_eq`,
  `ternaryTypeWeightW_eq_sub_of_inner_lower`, `ternaryTypeWeightW_eq_sub_of_inner_upper`,
  `ternaryTypeWeightW_zero_zero`, `ternaryTypeWeightW_nonneg`, `ternaryTypeWeightW_pos`.

## Formalization notes

See `Papers/arxiv_2509_26493/README.md` (`## Formalization Notes`) for the shifted figurate index
$d + 1$ in `\label{eq_step_2}` and `\label{eq_step_2_prime}`, witnessed by
`counterexample_figurateSumR_step_unshifted_d` and `counterexample_figurateSumR_nonneg_boundary`.
-/

public section

namespace Papers.arxiv_2509_26493

open scoped Finset

/-! ### Coordinate-swap symmetry of `ternaryTypeWeightW` and `ternaryAuxU` -/

private theorem trinomial_symm (n : ℕ) (a c : ℤ) :
    trinomial n a c = trinomial n c a := by
  rw [trinomial_def, trinomial_def]
  by_cases h : 0 ≤ a ∧ 0 ≤ c ∧ a + c ≤ (n : ℤ)
  · have h' : 0 ≤ c ∧ 0 ≤ a ∧ c + a ≤ (n : ℤ) := ⟨h.2.1, h.1, by omega⟩
    rw [ite_eq_left_iff.mpr fun hc ↦ (hc h).elim, ite_eq_left_iff.mpr fun hc ↦ (hc h').elim]
    norm_cast
    have h1 := Nat.choose_mul (n := n) (k := a.toNat + c.toNat) (s := c.toNat) (by omega)
    have h2 := Nat.choose_mul (n := n) (k := a.toNat + c.toNat) (s := a.toNat) (by omega)
    rw [Nat.add_sub_cancel_right] at h1
    rw [Nat.add_sub_cancel_left] at h2
    rw [← h1, ← h2, Nat.choose_symm_add]
  · have h' : ¬ (0 ≤ c ∧ 0 ≤ a ∧ c + a ≤ (n : ℤ)) := by omega
    rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim, ite_eq_right_iff.mpr fun hc ↦ (h' hc).elim]

private theorem ternaryOrbitCovers_swap_of_outer {n k a₀ c₀ a c : ℕ}
    (hgt : Int.natAbs ((a : ℤ) - (c : ℤ)) < Int.natAbs ((a₀ : ℤ) - (c₀ : ℤ)))
    (hout : k < Int.natAbs ((a₀ : ℤ) - (c₀ : ℤ)))
    (hcov : ternaryOrbitCovers n k a₀ c₀ a c) :
    ternaryOrbitCovers n k c₀ a₀ c a := by
  rw [ternaryOrbitCovers_iff] at hcov ⊢
  rcases hcov with ⟨hsum, ⟨hle, hstep⟩ | ⟨hup, hstep⟩⟩
  · refine ⟨by omega, Or.inr ⟨by omega, ?_⟩⟩
    rcases hstep with ⟨rfl, rfl⟩ | ⟨t, ht, h1 | h2⟩
    · omega
    · rw [Finset.mem_Icc] at ht
      exact Or.inr ⟨t, Finset.mem_Icc.mpr ⟨ht.1, by omega⟩, Or.inl ⟨h1.2, h1.1⟩⟩
    · rw [Finset.mem_Icc] at ht
      exact Or.inr ⟨t, Finset.mem_Icc.mpr ⟨ht.1, by omega⟩, Or.inr ⟨h2.2, h2.1⟩⟩
  · refine ⟨by omega, Or.inl ⟨by omega, ?_⟩⟩
    rcases hstep with ⟨rfl, rfl⟩ | ⟨t, ht, h1 | h2⟩
    · omega
    · rw [Finset.mem_Icc] at ht
      exact Or.inr ⟨t, Finset.mem_Icc.mpr ⟨ht.1, by omega⟩, Or.inl ⟨h1.2, h1.1⟩⟩
    · rw [Finset.mem_Icc] at ht
      exact Or.inr ⟨t, Finset.mem_Icc.mpr ⟨ht.1, by omega⟩, Or.inr ⟨h2.2, h2.1⟩⟩

private theorem ternaryOrbitCovers_self_of_symm {n k a₀ c₀ a c : ℕ}
    (hgt : Int.natAbs ((a : ℤ) - (c : ℤ)) < Int.natAbs ((a₀ : ℤ) - (c₀ : ℤ)))
    (hsym : Int.natAbs ((a₀ : ℤ) - (c₀ : ℤ)) ≤ k)
    (hcov : ternaryOrbitCovers n k a₀ c₀ a c) :
    ternaryOrbitCovers n k a₀ c₀ c a := by
  rw [ternaryOrbitCovers_iff] at hcov ⊢
  rcases hcov with ⟨hsum, ⟨hle, hstep⟩ | ⟨hup, hstep⟩⟩
  · refine ⟨hsum, Or.inl ⟨hle, ?_⟩⟩
    rcases hstep with ⟨rfl, rfl⟩ | ⟨t, ht, ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩⟩
    · omega
    · rw [Finset.mem_Icc] at ht
      refine Or.inr ⟨a₀ - c₀ + 1 - t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Or.inl ⟨by omega, by omega⟩⟩
    · rw [Finset.mem_Icc] at ht
      have hne_end : t < a₀ - c₀ := by omega
      refine Or.inr ⟨a₀ - c₀ - t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Or.inr ⟨by omega, by omega⟩⟩
  · clear hstep
    omega

/-- Coordinate-swap symmetry $W(a, c) = W(c, a)$ of the recursive ternary type weight. -/
theorem ternaryTypeWeightW_symm (n k : ℕ) (a c : ℤ) :
    ternaryTypeWeightW n k a c = ternaryTypeWeightW n k c a := by
  by_cases hvalid : 0 ≤ a ∧ 0 ≤ c ∧ a + c ≤ (n : ℤ)
  · suffices hnat : ∀ (m a₀ c₀ : ℕ), a₀ + c₀ ≤ n →
        n - Int.natAbs ((a₀ : ℤ) - (c₀ : ℤ)) = m →
        ternaryTypeWeightW n k (a₀ : ℤ) (c₀ : ℤ) = ternaryTypeWeightW n k (c₀ : ℤ) (a₀ : ℤ) by
      rw [(Int.toNat_of_nonneg hvalid.1).symm, (Int.toNat_of_nonneg hvalid.2.1).symm]
      exact hnat _ a.toNat c.toNat (by omega) rfl
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro a₀ c₀ hsum hm
      rw [ternaryTypeWeightW_eq_of_mem hsum, ternaryTypeWeightW_eq_of_mem (by omega),
        trinomial_symm]
      congr 1
      let φ : ℕ × ℕ → ℕ × ℕ := fun p ↦
        if k < Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) then (p.2, p.1) else p
      refine Finset.sum_bij (fun p _ ↦ φ p) ?_ ?_ ?_ ?_
      · intro ⟨p₁, p₂⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
        dsimp only [φ]
        split_ifs with hout
        · exact ⟨⟨hp.1.2, hp.1.1⟩, by omega,
            ternaryOrbitCovers_swap_of_outer hp.2.1 hout hp.2.2⟩
        · exact ⟨hp.1, by omega,
            ternaryOrbitCovers_self_of_symm hp.2.1 (not_lt.mp hout) hp.2.2⟩
      · intro ⟨p₁, p₂⟩ _ ⟨q₁, q₂⟩ _ heq
        dsimp only [φ] at heq
        split_ifs at heq with h1 h2 <;> simp only [Prod.mk.injEq] at heq ⊢ <;> omega
      · intro ⟨q₁, q₂⟩ hq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
        refine ⟨φ (q₁, q₂), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          dsimp only [φ]
          split_ifs with hout
          · exact ⟨⟨hq.1.2, hq.1.1⟩, by omega,
              ternaryOrbitCovers_swap_of_outer hq.2.1 hout hq.2.2⟩
          · exact ⟨hq.1, by omega,
              ternaryOrbitCovers_self_of_symm hq.2.1 (not_lt.mp hout) hq.2.2⟩
        · by_cases h1 : k < Int.natAbs ((q₁ : ℤ) - (q₂ : ℤ))
          · have h2 : k < Int.natAbs ((q₂ : ℤ) - (q₁ : ℤ)) := by omega
            simp [φ, h1, h2]
          · simp [φ, h1]
      · intro ⟨p₁, p₂⟩ hp
        simp only [Finset.mem_filter] at hp
        have hp_sum : p₁ + p₂ ≤ n := (ternaryOrbitCovers_iff.mp hp.2.2).1
        dsimp only [φ]
        split_ifs with hout
        · exact ih (n - Int.natAbs ((p₁ : ℤ) - (p₂ : ℤ))) (by omega) p₁ p₂ hp_sum rfl
        · rfl
  · rw [ternaryTypeWeightW_of_invalid hvalid, ternaryTypeWeightW_of_invalid (by omega)]

/-- Coordinate-swap symmetry $U(a, c) = U(c, a)$ of the recursive auxiliary weight. -/
theorem ternaryAuxU_symm (n k : ℕ) (a c : ℤ) :
    ternaryAuxU n k a c = ternaryAuxU n k c a := by
  by_cases hvalid : 0 ≤ a ∧ 0 ≤ c ∧ a + c ≤ (n : ℤ)
  · rcases lt_trichotomy a c with hlt | rfl | hgt
    · exact ternaryAuxU_of_lt hvalid.1 hvalid.2.1 hvalid.2.2 hlt
    · rfl
    · exact (ternaryAuxU_of_lt hvalid.2.1 hvalid.1 (by omega) hgt).symm
  · rw [ternaryAuxU_of_invalid hvalid, ternaryAuxU_of_invalid (by omega)]

/-! ### Master lower-type recurrence and outer-layer agreement with `ternaryAuxU` -/

private def covSet (n k x y : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun p : ℕ × ℕ ↦
    Int.natAbs ((x : ℤ) - (y : ℤ)) < Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) ∧
      ternaryOrbitCovers n k p.1 p.2 x y

private theorem mem_covSet_iff {n k x y a₀ c₀ : ℕ} (hyx : y ≤ x) :
    (a₀, c₀) ∈ covSet n k x y ↔
      a₀ + c₀ ≤ n ∧ (a₀ + c₀ = x + y ∨ a₀ + c₀ = x + y + 1) ∧
        ((c₀ ≤ a₀ ∧ x + 1 ≤ a₀ ∧ a₀ ≤ x + k) ∨
          (a₀ + k < c₀ ∧ y + 1 ≤ c₀ ∧ c₀ ≤ y + k)) := by
  simp only [covSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    ternaryOrbitCovers_iff]
  constructor
  · rintro ⟨_, hdist, hsum, ⟨hle, hstep⟩ | ⟨hup, hstep⟩⟩
    · rcases hstep with ⟨rfl, rfl⟩ | ⟨t, ht, ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩⟩
      · omega
      · rw [Finset.mem_Icc] at ht
        exact ⟨hsum, Or.inr (by omega), Or.inl ⟨hle, by omega, by omega⟩⟩
      · rw [Finset.mem_Icc] at ht
        exact ⟨hsum, Or.inl (by omega), Or.inl ⟨hle, by omega, by omega⟩⟩
    · rcases hstep with ⟨rfl, rfl⟩ | ⟨t, ht, ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩⟩
      · omega
      · rw [Finset.mem_Icc] at ht
        exact ⟨hsum, Or.inr (by omega), Or.inr ⟨hup, by omega, by omega⟩⟩
      · rw [Finset.mem_Icc] at ht
        exact ⟨hsum, Or.inl (by omega), Or.inr ⟨hup, by omega, by omega⟩⟩
  · rintro ⟨hsum, hdiag, ⟨hle, hx1, hxk⟩ | ⟨hup, hy1, hyk⟩⟩
    · refine ⟨⟨by omega, by omega⟩, by omega, hsum, Or.inl ⟨hle, Or.inr ?_⟩⟩
      refine ⟨a₀ - x, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rcases hdiag with hd | hd
      · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inl ⟨by omega, by omega⟩
    · refine ⟨⟨by omega, by omega⟩, by omega, hsum, Or.inr ⟨hup, Or.inr ?_⟩⟩
      refine ⟨c₀ - y, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rcases hdiag with hd | hd
      · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inl ⟨by omega, by omega⟩

private theorem sum_sdiff_sub_sum_sdiff {α : Type*} [DecidableEq α] (s t : Finset α)
    (f : α → ℤ) :
    (∑ x ∈ s, f x) - (∑ x ∈ t, f x) = (∑ x ∈ s \ t, f x) - (∑ x ∈ t \ s, f x) := by
  have hs := Finset.sum_sdiff (f := f) (Finset.inter_subset_left (s₁ := s) (s₂ := t))
  have ht := Finset.sum_sdiff (f := f) (Finset.inter_subset_right (s₁ := s) (s₂ := t))
  rw [Finset.sdiff_inter_self_left] at hs
  rw [Finset.sdiff_inter_self_right] at ht
  linarith

private theorem eval_single_point_sum {n k : ℕ} (P : Prop) [Decidable P] (a₀ c₀ : ℕ)
    (A B : ℤ)
    (hvalid : P → (a₀ : ℤ) = A ∧ (c₀ : ℤ) = B ∧ a₀ + c₀ ≤ n)
    (hinvalid : ¬ P → ¬ (0 ≤ A ∧ 0 ≤ B ∧ A + B ≤ (n : ℤ))) :
    (∑ p ∈ (if P then ({(a₀, c₀)} : Finset (ℕ × ℕ)) else ∅),
      ternaryTypeWeightW n k (p.1 : ℤ) (p.2 : ℤ)) =
      ternaryTypeWeightW n k A B := by
  split_ifs with hp
  · obtain ⟨hA, hB, _⟩ := hvalid hp
    simp [hA, hB]
  · simp [ternaryTypeWeightW_of_invalid (hinvalid hp)]

private theorem ternaryTypeWeightW_lower_recurrence {n k a c : ℕ} (hk : 1 ≤ k)
    (hac : a + c ≤ n) (hca : c ≤ a) :
    ternaryTypeWeightW n k (a : ℤ) (c : ℤ) =
      trinomial n (a : ℤ) (c : ℤ) - trinomial n ((a : ℤ) + 1) ((c : ℤ) - 1) -
        ternaryTypeWeightW n k ((a : ℤ) + 1) (c : ℤ) +
        ternaryTypeWeightW n k ((a : ℤ) + 1 + (k : ℤ)) ((c : ℤ) - 1 - (k : ℤ)) +
        ternaryTypeWeightW n k ((a : ℤ) + 1 + (k : ℤ)) ((c : ℤ) - (k : ℤ)) -
        (if a - c < k then ternaryTypeWeightW n k ((a : ℤ) - (k : ℤ)) ((c : ℤ) + (k : ℤ))
          else 0) -
        (if a - c < k - 1 then
          ternaryTypeWeightW n k ((a : ℤ) - (k : ℤ) + 1) ((c : ℤ) + (k : ℤ)) else 0) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · have h0 := ternaryTypeWeightW_eq_of_mem (n := n) (k := k) hac
    change ternaryTypeWeightW n k (a : ℤ) (0 : ℕ) =
      trinomial n (a : ℤ) (0 : ℕ) -
        ∑ p ∈ covSet n k a 0, ternaryTypeWeightW n k (p.1 : ℤ) (p.2 : ℤ) at h0
    have hcov0 : covSet n k a 0 = if a + 1 ≤ n then {(a + 1, 0)} else ∅ := by
      ext ⟨a₀, c₀⟩
      rw [mem_covSet_iff (Nat.zero_le a)]
      split_ifs with ha1
      · simp only [Finset.mem_singleton, Prod.mk.injEq]
        omega
      · simp only [Finset.notMem_empty, iff_false]
        omega
    have hsum0 := eval_single_point_sum (n := n) (k := k) (a + 1 ≤ n) (a + 1) 0
      ((a : ℤ) + 1) 0 (fun h ↦ ⟨by push_cast; rfl, rfl, by omega⟩) (fun h ↦ by omega)
    rw [hcov0, hsum0] at h0
    rw [h0, trinomial_of_neg_right (by omega : ((0 : ℕ) : ℤ) - 1 < 0),
      ternaryTypeWeightW_of_invalid (c := ((0 : ℕ) : ℤ) - 1 - (k : ℤ)) (by omega),
      ternaryTypeWeightW_of_invalid (c := ((0 : ℕ) : ℤ) - (k : ℤ)) (by omega)]
    have h1 : (if a - 0 < k then ternaryTypeWeightW n k ((a : ℤ) - (k : ℤ)) (0 + (k : ℤ))
        else 0) = 0 := by
      split_ifs with hlt
      · exact ternaryTypeWeightW_of_invalid (by omega)
      · rfl
    have h2 : (if a - 0 < k - 1 then
        ternaryTypeWeightW n k ((a : ℤ) - (k : ℤ) + 1) (0 + (k : ℤ)) else 0) = 0 := by
      split_ifs with hlt
      · exact ternaryTypeWeightW_of_invalid (by omega)
      · rfl
    simp only [Nat.cast_zero] at h1 h2 ⊢
    rw [h1, h2]
    ring
  · have h1 := ternaryTypeWeightW_eq_of_mem (n := n) (k := k) hac
    have h2 :=
      ternaryTypeWeightW_eq_of_mem (n := n) (k := k) (a := a + 1) (c := c - 1) (by omega)
    change ternaryTypeWeightW n k (a : ℤ) (c : ℤ) =
      trinomial n (a : ℤ) (c : ℤ) -
        ∑ p ∈ covSet n k a c, ternaryTypeWeightW n k (p.1 : ℤ) (p.2 : ℤ) at h1
    change ternaryTypeWeightW n k ((a + 1 : ℕ) : ℤ) ((c - 1 : ℕ) : ℤ) =
      trinomial n ((a + 1 : ℕ) : ℤ) ((c - 1 : ℕ) : ℤ) -
        ∑ p ∈ covSet n k (a + 1) (c - 1), ternaryTypeWeightW n k (p.1 : ℤ) (p.2 : ℤ) at h2
    rw [show ((a + 1 : ℕ) : ℤ) = (a : ℤ) + 1 by push_cast; rfl,
      show ((c - 1 : ℕ) : ℤ) = (c : ℤ) - 1 by omega] at h2
    have hdiff := sum_sdiff_sub_sum_sdiff (covSet n k a c) (covSet n k (a + 1) (c - 1))
      (fun p ↦ ternaryTypeWeightW n k (p.1 : ℤ) (p.2 : ℤ))
    let S_add1 : Finset (ℕ × ℕ) := if 1 + k ≤ c then {(a + 1 + k, c - 1 - k)} else ∅
    let S_add2 : Finset (ℕ × ℕ) :=
      if k ≤ c ∧ a + c + 1 ≤ n then {(a + 1 + k, c - k)} else ∅
    have hmem_ite : ∀ (P : Prop) [Decidable P] (p q : ℕ × ℕ),
        p ∈ (if P then ({q} : Finset (ℕ × ℕ)) else ∅) ↔ P ∧ p = q := by
      intro P _ p q; split_ifs with hp <;> simp [hp]
    have hsdiff_right : covSet n k (a + 1) (c - 1) \ covSet n k a c = S_add1 ∪ S_add2 := by
      ext ⟨a₀, c₀⟩
      rw [Finset.mem_sdiff, mem_covSet_iff (by omega : c - 1 ≤ a + 1), mem_covSet_iff hca,
        Finset.mem_union, hmem_ite, hmem_ite]
      simp only [Prod.mk.injEq]
      omega
    have hdisj_right : Disjoint S_add1 S_add2 := by
      rw [Finset.disjoint_left]
      intro ⟨a₀, c₀⟩ hm1 hm2
      rw [hmem_ite] at hm1 hm2
      simp only [Prod.mk.injEq] at hm1 hm2
      omega
    have hsum_right :
        (∑ p ∈ covSet n k (a + 1) (c - 1) \ covSet n k a c,
          ternaryTypeWeightW n k (p.1 : ℤ) (p.2 : ℤ)) =
        ternaryTypeWeightW n k ((a : ℤ) + 1 + (k : ℤ)) ((c : ℤ) - 1 - (k : ℤ)) +
          ternaryTypeWeightW n k ((a : ℤ) + 1 + (k : ℤ)) ((c : ℤ) - (k : ℤ)) := by
      rw [hsdiff_right, Finset.sum_union hdisj_right]
      have hr1 := eval_single_point_sum (n := n) (k := k) (1 + k ≤ c) (a + 1 + k) (c - 1 - k)
        ((a : ℤ) + 1 + (k : ℤ)) ((c : ℤ) - 1 - (k : ℤ))
        (fun h ↦ ⟨by omega, by omega, by omega⟩) (fun h ↦ by omega)
      have hr2 := eval_single_point_sum (n := n) (k := k) (k ≤ c ∧ a + c + 1 ≤ n)
        (a + 1 + k) (c - k) ((a : ℤ) + 1 + (k : ℤ)) ((c : ℤ) - (k : ℤ))
        (fun h ↦ ⟨by omega, by omega, by omega⟩) (fun h ↦ by omega)
      rw [hr1, hr2]
    let L₀ : Finset (ℕ × ℕ) := {(a + 1, c - 1)}
    let L₁ : Finset (ℕ × ℕ) := if a + 1 + c ≤ n then {(a + 1, c)} else ∅
    let L₂ : Finset (ℕ × ℕ) := if k ≤ a ∧ a - c < k then {(a - k, c + k)} else ∅
    let L₃ : Finset (ℕ × ℕ) :=
      if k ≤ a + 1 ∧ a + c + 1 ≤ n ∧ a - c < k - 1 then {(a + 1 - k, c + k)} else ∅
    have hsdiff_left :
        covSet n k a c \ covSet n k (a + 1) (c - 1) = (L₀ ∪ L₁) ∪ (L₂ ∪ L₃) := by
      ext ⟨a₀, c₀⟩
      dsimp only [L₀, L₁, L₂, L₃]
      rw [Finset.mem_sdiff, mem_covSet_iff hca, mem_covSet_iff (by omega : c - 1 ≤ a + 1),
        Finset.mem_union, Finset.mem_union, Finset.mem_union, Finset.mem_singleton,
        hmem_ite, hmem_ite, hmem_ite]
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hsum, hdiag, hlow_br | hup_br⟩, hnot⟩
        · left; omega
        · right; omega
      · rintro ((⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩) |
            (⟨_, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩)) <;>
          omega
    have hdisj01 : Disjoint L₀ L₁ := by
      rw [Finset.disjoint_left]
      intro ⟨a₀, c₀⟩ hm0 hm1
      dsimp only [L₀, L₁] at hm0 hm1
      rw [Finset.mem_singleton] at hm0
      rw [hmem_ite] at hm1
      simp only [Prod.mk.injEq] at hm0 hm1
      omega
    have hdisj23 : Disjoint L₂ L₃ := by
      rw [Finset.disjoint_left]
      intro ⟨a₀, c₀⟩ hm2 hm3
      dsimp only [L₂, L₃] at hm2 hm3
      rw [hmem_ite] at hm2 hm3
      simp only [Prod.mk.injEq] at hm2 hm3
      omega
    have hdisj01_23 : Disjoint (L₀ ∪ L₁) (L₂ ∪ L₃) := by
      rw [Finset.disjoint_left]
      intro ⟨a₀, c₀⟩ hm01 hm23
      dsimp only [L₀, L₁, L₂, L₃] at hm01 hm23
      rw [Finset.mem_union, Finset.mem_singleton, hmem_ite] at hm01
      rw [Finset.mem_union, hmem_ite, hmem_ite] at hm23
      simp only [Prod.mk.injEq] at hm01 hm23
      omega
    have hsum_left :
        (∑ p ∈ covSet n k a c \ covSet n k (a + 1) (c - 1),
          ternaryTypeWeightW n k (p.1 : ℤ) (p.2 : ℤ)) =
        ternaryTypeWeightW n k ((a : ℤ) + 1) ((c : ℤ) - 1) +
          ternaryTypeWeightW n k ((a : ℤ) + 1) (c : ℤ) +
          (if a - c < k then ternaryTypeWeightW n k ((a : ℤ) - (k : ℤ)) ((c : ℤ) + (k : ℤ))
            else 0) +
          (if a - c < k - 1 then
            ternaryTypeWeightW n k ((a : ℤ) - (k : ℤ) + 1) ((c : ℤ) + (k : ℤ)) else 0) := by
      rw [hsdiff_left, Finset.sum_union hdisj01_23, Finset.sum_union hdisj01,
        Finset.sum_union hdisj23]
      have hl0 : (∑ p ∈ L₀, ternaryTypeWeightW n k (p.1 : ℤ) (p.2 : ℤ)) =
          ternaryTypeWeightW n k ((a : ℤ) + 1) ((c : ℤ) - 1) := by
        simp [L₀, show ((a + 1 : ℕ) : ℤ) = (a : ℤ) + 1 by push_cast; rfl,
          show ((c - 1 : ℕ) : ℤ) = (c : ℤ) - 1 by omega]
      have hl1 := eval_single_point_sum (n := n) (k := k) (a + 1 + c ≤ n) (a + 1) c
        ((a : ℤ) + 1) (c : ℤ) (fun h ↦ ⟨by omega, rfl, h⟩) (fun h ↦ by omega)
      have hl2 : (∑ p ∈ L₂, ternaryTypeWeightW n k (p.1 : ℤ) (p.2 : ℤ)) =
          if a - c < k then ternaryTypeWeightW n k ((a : ℤ) - (k : ℤ)) ((c : ℤ) + (k : ℤ))
          else 0 := by
        by_cases hlt : a - c < k
        · rw [ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]
          simpa [L₂, hlt] using eval_single_point_sum (n := n) (k := k) (k ≤ a) (a - k) (c + k)
            ((a : ℤ) - (k : ℤ)) ((c : ℤ) + (k : ℤ))
            (fun h ↦ ⟨by omega, by omega, by omega⟩) (fun h ↦ by omega)
        · simp [L₂, hlt]
      have hl3 : (∑ p ∈ L₃, ternaryTypeWeightW n k (p.1 : ℤ) (p.2 : ℤ)) =
          if a - c < k - 1 then
            ternaryTypeWeightW n k ((a : ℤ) - (k : ℤ) + 1) ((c : ℤ) + (k : ℤ)) else 0 := by
        by_cases hlt : a - c < k - 1
        · rw [ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]
          simpa [L₃, hlt] using eval_single_point_sum (n := n) (k := k)
            (k ≤ a + 1 ∧ a + c + 1 ≤ n) (a + 1 - k) (c + k)
            ((a : ℤ) - (k : ℤ) + 1) ((c : ℤ) + (k : ℤ))
            (fun h ↦ ⟨by omega, by omega, by omega⟩) (fun h ↦ by omega)
        · simp [L₃, hlt]
      rw [hl0, show (∑ p ∈ L₁, _) = _ from hl1, hl2, hl3]
      ring
    linarith

/-- Step recurrence for outer lower ternary types $(a, c)$ satisfying $a + c \le n$ and
$c + k \le a$. -/
theorem ternaryTypeWeightW_outer_lower_eq {n k a c : ℕ} (hk : 1 ≤ k) (hac : a + c ≤ n)
    (hout : c + k ≤ a) :
    ternaryTypeWeightW n k (a : ℤ) (c : ℤ) =
      trinomial n (a : ℤ) (c : ℤ) - trinomial n ((a : ℤ) + 1) ((c : ℤ) - 1) -
        ternaryTypeWeightW n k ((a : ℤ) + 1) (c : ℤ) +
        ternaryTypeWeightW n k ((a : ℤ) + 1 + (k : ℤ)) ((c : ℤ) - 1 - (k : ℤ)) +
        ternaryTypeWeightW n k ((a : ℤ) + 1 + (k : ℤ)) ((c : ℤ) - (k : ℤ)) := by
  rw [ternaryTypeWeightW_lower_recurrence hk hac (by omega),
    ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
  ring

/-- On all outer types $|a - c| \ge k$, the recursive type weight $W(a, c)$ agrees with the
auxiliary weight $U(a, c)$. -/
theorem ternaryTypeWeightW_eq_ternaryAuxU_of_outer {n k : ℕ} (hk : 1 ≤ k) {a c : ℤ}
    (hout : (k : ℤ) ≤ |a - c|) :
    ternaryTypeWeightW n k a c = ternaryAuxU n k a c := by
  have hlow : ∀ (m : ℕ) (x y : ℤ),
      0 ≤ y → y + (k : ℤ) ≤ x → n + 1 - x.toNat = m →
      ternaryTypeWeightW n k x y = ternaryAuxU n k x y := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro x y hy hkx hm
      have hx0 : 0 ≤ x := by omega
      by_cases hsum : x + y ≤ (n : ℤ)
      · have hx : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx0
        have hy_nat : (y.toNat : ℤ) = y := Int.toNat_of_nonneg hy
        rw [← hx, ← hy_nat, ternaryTypeWeightW_outer_lower_eq hk (by omega) (by omega),
          hx, hy_nat, ternaryAuxU_of_ge hx0 hy hsum (by omega)]
        have heq1 : ternaryTypeWeightW n k (x + 1) y = ternaryAuxU n k (x + 1) y := by
          by_cases hsum1 : (x + 1) + y ≤ (n : ℤ)
          · exact ih (n + 1 - (x + 1).toNat) (by omega) (x + 1) y hy (by omega) rfl
          · rw [ternaryTypeWeightW_of_invalid (by omega), ternaryAuxU_of_invalid (by omega)]
        have heq2 : ternaryTypeWeightW n k (x + 1 + (k : ℤ)) (y - 1 - (k : ℤ)) =
            ternaryAuxU n k (x + 1 + (k : ℤ)) (y - 1 - (k : ℤ)) := by
          by_cases hy2 : 0 ≤ y - 1 - (k : ℤ)
          · exact ih (n + 1 - (x + 1 + (k : ℤ)).toNat) (by omega)
              (x + 1 + (k : ℤ)) (y - 1 - (k : ℤ)) hy2 (by omega) rfl
          · rw [ternaryTypeWeightW_of_invalid (by omega), ternaryAuxU_of_invalid (by omega)]
        have heq3 : ternaryTypeWeightW n k (x + 1 + (k : ℤ)) (y - (k : ℤ)) =
            ternaryAuxU n k (x + 1 + (k : ℤ)) (y - (k : ℤ)) := by
          by_cases hy3 : 0 ≤ y - (k : ℤ)
          · exact ih (n + 1 - (x + 1 + (k : ℤ)).toNat) (by omega)
              (x + 1 + (k : ℤ)) (y - (k : ℤ)) hy3 (by omega) rfl
          · rw [ternaryTypeWeightW_of_invalid (by omega), ternaryAuxU_of_invalid (by omega)]
        rw [heq1, heq2, heq3]
      · rw [ternaryTypeWeightW_of_invalid (by omega), ternaryAuxU_of_invalid (by omega)]
  by_cases hvalid : 0 ≤ a ∧ 0 ≤ c ∧ a + c ≤ (n : ℤ)
  · by_cases hca : c ≤ a
    · have habs : |a - c| = a - c := abs_of_nonneg (by omega)
      exact hlow _ a c hvalid.2.1 (by omega) rfl
    · have habs : |a - c| = -(a - c) := abs_of_neg (by omega)
      rw [ternaryTypeWeightW_symm, ternaryAuxU_symm]
      exact hlow _ c a hvalid.1 (by omega) rfl
  · rw [ternaryTypeWeightW_of_invalid hvalid, ternaryAuxU_of_invalid hvalid]

/-! ### Shifted figurate unfoldings and strict positivity of outer-layer weights -/

private theorem figurateSumR_of_invalid {n k d : ℕ} {a c : ℤ} (ha : 0 ≤ a)
    (h : c < 0 ∨ (n : ℤ) < a + c) :
    figurateSumR n k d a c = 0 := by
  rw [figurateSumR_def]
  split_ifs with hc
  · rfl
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    omega

private theorem figurateSumS_of_invalid_outer {n d : ℕ} {a c : ℤ} (ha : 0 ≤ a)
    (h : c < 0 ∨ (n : ℤ) < a + c) :
    figurateSumS n d a c = 0 := by
  rw [figurateSumS_def]
  split_ifs with hc
  · rfl
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    omega

private theorem sum_Icc_sub_eq_range_outer {a top r : ℕ} (htop : top = a + r) (c : ℤ) (d : ℕ)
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

private theorem figurateSumS_eq_sum_range_outer {n d a : ℕ} {c : ℤ} (r : ℕ)
    (hrc : (a : ℤ) + c + (r : ℤ) = (n : ℤ)) :
    figurateSumS n d (a : ℤ) c =
      ∑ s ∈ Finset.range (r + 1),
        ((s + d).choose d : ℤ) * trinomial n ((a + s : ℕ) : ℤ) c * (-1 : ℤ) ^ s := by
  by_cases hc : 0 ≤ c
  · rw [figurateSumS_def, ite_eq_right_iff.mpr (by omega), Int.toNat_natCast]
    exact sum_Icc_sub_eq_range_outer (by omega) c d (trinomial n)
  · rw [figurateSumS_of_invalid_outer (by positivity) (Or.inl (not_le.mp hc))]
    exact (Finset.sum_eq_zero fun s _ ↦ by
      rw [trinomial_of_neg_right (not_le.mp hc)]; ring).symm

private theorem figurateSumR_eq_sum_range_outer {n k d a : ℕ} {c : ℤ} (r : ℕ)
    (hrc : (a : ℤ) + c + (r : ℤ) = (n : ℤ) ∨ (a : ℤ) + c + (r : ℤ) = (n : ℤ) + 1) :
    figurateSumR n k d (a : ℤ) c =
      ∑ s ∈ Finset.range (r + 1),
        ((s + d).choose d : ℤ) * ternaryTypeWeightW n k ((a + s : ℕ) : ℤ) c * (-1 : ℤ) ^ s := by
  by_cases hc : 0 ≤ c
  · rcases hrc with hrc | hrc
    · rw [figurateSumR_def, ite_eq_right_iff.mpr (by omega), Int.toNat_natCast]
      exact sum_Icc_sub_eq_range_outer (by omega) c d (ternaryTypeWeightW n k)
    · rcases Nat.eq_zero_or_pos r with rfl | hr
      · rw [figurateSumR_of_invalid (by positivity) (Or.inr (by omega)), Finset.range_one,
          Finset.sum_singleton, ternaryTypeWeightW_of_invalid (by omega)]; ring
      · rw [Finset.sum_range_succ,
          ternaryTypeWeightW_of_invalid (a := ((a + r : ℕ) : ℤ)) (c := c) (by omega),
          mul_zero, zero_mul, add_zero, figurateSumR_def,
          ite_eq_right_iff.mpr (by omega), Int.toNat_natCast]
        simpa [Nat.sub_add_cancel hr] using
          sum_Icc_sub_eq_range_outer (r := r - 1) (by omega) c d (ternaryTypeWeightW n k)
  · rw [figurateSumR_of_invalid (by positivity) (Or.inl (not_le.mp hc))]
    exact (Finset.sum_eq_zero fun s _ ↦ by
      rw [ternaryTypeWeightW_of_invalid (fun h ↦ hc h.2.1)]; ring).symm

private theorem sum_choose_add_succ_W {n k a₀ c₀ : ℕ} (hk : 1 ≤ k) (m : ℕ)
    (hout : c₀ + k ≤ a₀) (hac : a₀ + c₀ ≤ n) :
    (∑ s ∈ Finset.range (n - a₀ - c₀ + 1),
      ((s + m).choose m : ℤ) *
        (ternaryTypeWeightW n k ((a₀ + s : ℕ) : ℤ) (c₀ : ℤ) +
          ternaryTypeWeightW n k ((a₀ + (s + 1) : ℕ) : ℤ) (c₀ : ℤ)) * (-1 : ℤ) ^ s) =
      figurateSumS n m (a₀ : ℤ) (c₀ : ℤ) - figurateSumS n m ((a₀ : ℤ) + 1) ((c₀ : ℤ) - 1) +
        figurateSumR n k m (((a₀ + 1 + k : ℕ) : ℤ)) ((c₀ : ℤ) - 1 - (k : ℤ)) +
        figurateSumR n k m (((a₀ + 1 + k : ℕ) : ℤ)) ((c₀ : ℤ) - (k : ℤ)) := by
  set r := n - a₀ - c₀
  rw [figurateSumS_eq_sum_range_outer r (by omega),
    show ((a₀ : ℤ) + 1) = ((a₀ + 1 : ℕ) : ℤ) by push_cast; rfl,
    figurateSumS_eq_sum_range_outer r (by omega),
    figurateSumR_eq_sum_range_outer r (Or.inl (by omega)),
    figurateSumR_eq_sum_range_outer r (Or.inr (by omega))]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_range] at hs
  have hw := ternaryTypeWeightW_outer_lower_eq (n := n) hk (a := a₀ + s) (c := c₀)
    (by omega) (by omega)
  rw [show ((a₀ + s : ℕ) : ℤ) + 1 + (k : ℤ) = ((a₀ + 1 + k + s : ℕ) : ℤ) by push_cast; ring,
    show ((a₀ + s : ℕ) : ℤ) + 1 = ((a₀ + (s + 1) : ℕ) : ℤ) by push_cast; ring] at hw
  have hstep : ternaryTypeWeightW n k ((a₀ + s : ℕ) : ℤ) (c₀ : ℤ) +
      ternaryTypeWeightW n k ((a₀ + (s + 1) : ℕ) : ℤ) (c₀ : ℤ) =
      trinomial n ((a₀ + s : ℕ) : ℤ) (c₀ : ℤ) -
        trinomial n ((a₀ + 1 + s : ℕ) : ℤ) ((c₀ : ℤ) - 1) +
        ternaryTypeWeightW n k ((a₀ + 1 + k + s : ℕ) : ℤ) ((c₀ : ℤ) - 1 - (k : ℤ)) +
        ternaryTypeWeightW n k ((a₀ + 1 + k + s : ℕ) : ℤ) ((c₀ : ℤ) - (k : ℤ)) := by
    rw [show ((a₀ + 1 + s : ℕ) : ℤ) = ((a₀ + (s + 1) : ℕ) : ℤ) by push_cast; ring]
    linarith
  rw [hstep]
  ring

private theorem sum_alt_add_succ_outer (r : ℕ) (g : ℕ → ℤ) :
    (∑ s ∈ Finset.range (r + 1), (g s + g (s + 1)) * (-1 : ℤ) ^ s) =
      g 0 + g (r + 1) * (-1 : ℤ) ^ r := by
  induction r with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

private theorem sum_choose_alt_add_succ_outer (d r : ℕ) (g : ℕ → ℤ) :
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
    rw [hp, Nat.cast_add, pow_succ]
    ring

/-- First alternating unfolding of $W(a, c)$ on outer lower types into $S(0, \cdot)$ and
$R(0, \cdot)$. -/
theorem figurateSumR_zero_outer {n k : ℕ} (hk : 1 ≤ k) {a c : ℤ} (hc : 0 ≤ c)
    (hout : c + (k : ℤ) ≤ a) :
    ternaryTypeWeightW n k a c =
      figurateSumS n 0 a c - figurateSumS n 0 (a + 1) (c - 1) +
        figurateSumR n k 0 (a + 1 + (k : ℤ)) (c - 1 - (k : ℤ)) +
        figurateSumR n k 0 (a + 1 + (k : ℤ)) (c - (k : ℤ)) := by
  have ha : 0 ≤ a := by omega
  by_cases hsum : a + c ≤ (n : ℤ)
  · set a₀ := a.toNat
    set c₀ := c.toNat
    set r := n - a₀ - c₀
    rw [(Int.toNat_of_nonneg ha).symm, (Int.toNat_of_nonneg hc).symm,
      show (a₀ : ℤ) + 1 + (k : ℤ) = ((a₀ + 1 + k : ℕ) : ℤ) by push_cast; ring,
      ← sum_choose_add_succ_W hk 0 (by omega) (by omega)]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
    rw [sum_alt_add_succ_outer r (fun s ↦ ternaryTypeWeightW n k ((a₀ + s : ℕ) : ℤ) (c₀ : ℤ)),
      Nat.add_zero, ternaryTypeWeightW_of_invalid (a := ((a₀ + (r + 1) : ℕ) : ℤ)) (by omega),
      zero_mul, add_zero]
  · rw [ternaryTypeWeightW_of_invalid (by omega),
      figurateSumS_of_invalid_outer ha (Or.inr (by omega)),
      figurateSumS_of_invalid_outer (by omega) (by omega),
      figurateSumR_of_invalid (by omega) (by omega),
      figurateSumR_of_invalid (by omega) (by omega)]
    ring

/-- Recursive unfolding of the shifted figurate weight sum $R(d, a, c)$ on outer lower types
into $S(d + 1, \cdot)$ and $R(d + 1, \cdot)$. -/
theorem figurateSumR_step {n k : ℕ} (hk : 1 ≤ k) (d : ℕ) {a c : ℤ} (hc : 0 ≤ c)
    (hout : c + (k : ℤ) ≤ a) :
    figurateSumR n k d a c =
      figurateSumS n (d + 1) a c - figurateSumS n (d + 1) (a + 1) (c - 1) +
        figurateSumR n k (d + 1) (a + 1 + (k : ℤ)) (c - 1 - (k : ℤ)) +
        figurateSumR n k (d + 1) (a + 1 + (k : ℤ)) (c - (k : ℤ)) := by
  have ha : 0 ≤ a := by omega
  by_cases hsum : a + c ≤ (n : ℤ)
  · set a₀ := a.toNat
    set c₀ := c.toNat
    set r := n - a₀ - c₀
    rw [(Int.toNat_of_nonneg ha).symm, (Int.toNat_of_nonneg hc).symm,
      show (a₀ : ℤ) + 1 + (k : ℤ) = ((a₀ + 1 + k : ℕ) : ℤ) by push_cast; ring,
      ← sum_choose_add_succ_W hk (d + 1) (by omega) (by omega),
      sum_choose_alt_add_succ_outer d r
        (fun s ↦ ternaryTypeWeightW n k ((a₀ + s : ℕ) : ℤ) (c₀ : ℤ)),
      figurateSumR_eq_sum_range_outer r (Or.inl (by omega)),
      ternaryTypeWeightW_of_invalid (a := ((a₀ + (r + 1) : ℕ) : ℤ)) (c := (c₀ : ℤ)) (by omega),
      mul_zero, zero_mul, add_zero]
  · rw [figurateSumR_of_invalid ha (Or.inr (by omega)),
      figurateSumS_of_invalid_outer ha (Or.inr (by omega)),
      figurateSumS_of_invalid_outer (by omega) (by omega),
      figurateSumR_of_invalid (by omega) (by omega),
      figurateSumR_of_invalid (by omega) (by omega)]
    ring

/-- Concrete witness at $n = 2$, $k = 1$, $d = 0$, $a = 1$, $c = 0$ showing that unfolding
$R(d, a, c)$ shifts the figurate degree on $S$ to $d + 1$ rather than keeping $d$. -/
theorem counterexample_figurateSumR_step_unshifted_d :
    figurateSumR 2 1 0 1 0 ≠
      figurateSumS 2 0 1 0 - figurateSumS 2 0 2 (-1) +
        figurateSumR 2 1 1 3 (-2) + figurateSumR 2 1 1 3 (-1) := by
  have hR : figurateSumR 2 1 0 1 0 = figurateSumS 2 1 1 0 - figurateSumS 2 1 2 (-1) +
      figurateSumR 2 1 1 3 (-2) + figurateSumR 2 1 1 3 (-1) :=
    figurateSumR_step (n := 2) (k := 1) le_rfl 0 (by omega) (by omega)
  rw [hR, figurateSumR_of_invalid (by omega) (Or.inl (by omega)),
    figurateSumR_of_invalid (by omega) (Or.inl (by omega))]
  simp only [figurateSumS_def, trinomial_def]
  decide

/-- Concrete boundary witness at $n = 2$, $k = 1$, $d = 1$, $a = 1$, $c = 0$ showing that
$R(d, a, c) < 0$ can occur when $a = c + d$ ($R(1, 1, 0) = -1$), so $c + d + 1 \le a$ holds
sharply. -/
theorem counterexample_figurateSumR_nonneg_boundary :
    figurateSumR 2 1 1 1 0 < 0 := by
  have hR : figurateSumR 2 1 1 1 0 = figurateSumS 2 2 1 0 - figurateSumS 2 2 2 (-1) +
      figurateSumR 2 1 2 3 (-2) + figurateSumR 2 1 2 3 (-1) :=
    figurateSumR_step (n := 2) (k := 1) le_rfl 1 (by omega) (by omega)
  rw [hR, figurateSumS_def, figurateSumS_def,
    figurateSumR_of_invalid (by omega) (Or.inl (by omega)),
    figurateSumR_of_invalid (by omega) (Or.inl (by omega))]
  simp only [trinomial_def]
  decide

/-- Non-negativity $0 \le R(d, a, c)$ on outer lower types satisfying $0 \le c$, $c + k \le a$,
and the unfolding invariant $c + d + 1 \le a$ for $1 \le k$. -/
theorem figurateSumR_nonneg {n k : ℕ} (hk : 1 ≤ k) (d : ℕ) {a c : ℤ} (hc : 0 ≤ c)
    (hout : c + (k : ℤ) ≤ a) (hcd : c + (d : ℤ) + 1 ≤ a) :
    0 ≤ figurateSumR n k d a c := by
  suffices hnat : ∀ (m d' : ℕ) (a' c' : ℤ), 0 ≤ c' → c'.toNat = m →
      c' + (k : ℤ) ≤ a' → c' + (d' : ℤ) + 1 ≤ a' → 0 ≤ figurateSumR n k d' a' c' from
    hnat c.toNat d a c hc rfl hout hcd
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro d' a' c' hc' hm hout' hcd'
    have ha' : 0 ≤ a' := by omega
    by_cases hsum : a' + c' ≤ (n : ℤ)
    · rw [figurateSumR_step hk d' hc' hout']
      have hS : 0 ≤ figurateSumS n (d' + 1) a' c' -
          figurateSumS n (d' + 1) (a' + 1) (c' - 1) := by
        rw [(Int.toNat_of_nonneg ha').symm, (Int.toNat_of_nonneg hc').symm, sub_nonneg]
        exact figurateSumS_ge_pred (d := d' + 1) (by omega) (by omega)
      have hR1 : 0 ≤ figurateSumR n k (d' + 1) (a' + 1 + (k : ℤ)) (c' - 1 - (k : ℤ)) := by
        by_cases hc1 : 0 ≤ c' - 1 - (k : ℤ)
        · exact ih (c' - 1 - (k : ℤ)).toNat (by omega) (d' + 1) (a' + 1 + (k : ℤ))
            (c' - 1 - (k : ℤ)) hc1 rfl (by omega) (by omega)
        · rw [figurateSumR_of_invalid (by omega) (Or.inl (not_le.mp hc1))]
      have hR2 : 0 ≤ figurateSumR n k (d' + 1) (a' + 1 + (k : ℤ)) (c' - (k : ℤ)) := by
        by_cases hc2 : 0 ≤ c' - (k : ℤ)
        · exact ih (c' - (k : ℤ)).toNat (by omega) (d' + 1) (a' + 1 + (k : ℤ))
            (c' - (k : ℤ)) hc2 rfl (by omega) (by omega)
        · rw [figurateSumR_of_invalid (by omega) (Or.inl (not_le.mp hc2))]
      linarith
    · rw [figurateSumR_of_invalid ha' (Or.inr (by omega))]

/-- Strict positivity $0 < W(a, c)$ for all outer types $(a, c)$ ($a + c \le n$ and
$k \le |a - c|$) when $1 \le k$. -/
theorem ternaryTypeWeightW_outer_pos {n k a c : ℕ} (hk : 1 ≤ k) (hac : a + c ≤ n)
    (hout : k ≤ Int.natAbs ((a : ℤ) - (c : ℤ))) :
    0 < ternaryTypeWeightW n k (a : ℤ) (c : ℤ) := by
  have hlower : ∀ (x y : ℕ), x + y ≤ n → y + k ≤ x →
      0 < ternaryTypeWeightW n k (x : ℤ) (y : ℤ) := by
    intro x y hxy hyx
    rw [figurateSumR_zero_outer hk (by positivity) (by exact_mod_cast hyx)]
    have hS : figurateSumS n 0 ((x : ℤ) + 1) ((y : ℤ) - 1) <
        figurateSumS n 0 (x : ℤ) (y : ℤ) :=
      figurateSumS_gt_pred hxy (by omega)
    have hR1 : 0 ≤ figurateSumR n k 0 ((x : ℤ) + 1 + (k : ℤ)) ((y : ℤ) - 1 - (k : ℤ)) := by
      by_cases hy1 : 0 ≤ (y : ℤ) - 1 - (k : ℤ)
      · exact figurateSumR_nonneg hk 0 hy1 (by omega) (by omega)
      · rw [figurateSumR_of_invalid (by omega) (Or.inl (not_le.mp hy1))]
    have hR2 : 0 ≤ figurateSumR n k 0 ((x : ℤ) + 1 + (k : ℤ)) ((y : ℤ) - (k : ℤ)) := by
      by_cases hy2 : 0 ≤ (y : ℤ) - (k : ℤ)
      · exact figurateSumR_nonneg hk 0 hy2 (by omega) (by omega)
      · rw [figurateSumR_of_invalid (by omega) (Or.inl (not_le.mp hy2))]
    linarith
  by_cases hca : c ≤ a
  · exact hlower a c hac (by omega)
  · rw [ternaryTypeWeightW_symm]
    exact hlower c a (by omega) (by omega)

/-! ### Recursive equations and figurate unfoldings for outer upper types -/

/-- Step recurrence for outer upper ternary types $(a, c)$ satisfying $a + c \le n$ and
$a + k \le c$. -/
theorem ternaryTypeWeightW_outer_upper_eq {n k a c : ℕ} (hk : 1 ≤ k) (hac : a + c ≤ n)
    (hout : a + k ≤ c) :
    ternaryTypeWeightW n k (a : ℤ) (c : ℤ) =
      trinomial n (a : ℤ) (c : ℤ) - trinomial n ((a : ℤ) - 1) ((c : ℤ) + 1) -
        ternaryTypeWeightW n k (a : ℤ) ((c : ℤ) + 1) +
        ternaryTypeWeightW n k ((a : ℤ) - 1 - (k : ℤ)) ((c : ℤ) + 1 + (k : ℤ)) +
        ternaryTypeWeightW n k ((a : ℤ) - (k : ℤ)) ((c : ℤ) + 1 + (k : ℤ)) := by
  rw [ternaryTypeWeightW_symm n k (a : ℤ) (c : ℤ),
    ternaryTypeWeightW_outer_lower_eq hk (by omega) hout,
    trinomial_symm n (c : ℤ) (a : ℤ),
    trinomial_symm n ((c : ℤ) + 1) ((a : ℤ) - 1),
    ternaryTypeWeightW_symm n k ((c : ℤ) + 1) (a : ℤ),
    ternaryTypeWeightW_symm n k ((c : ℤ) + 1 + (k : ℤ)) ((a : ℤ) - 1 - (k : ℤ)),
    ternaryTypeWeightW_symm n k ((c : ℤ) + 1 + (k : ℤ)) ((a : ℤ) - (k : ℤ))]

/-- Symmetry between the upper figurate weight sum $R'(d, a, c)$ and the lower sum
$R(d, c, a)$. -/
theorem figurateSumRPrime_eq_symm (n k d : ℕ) (a c : ℤ) :
    figurateSumRPrime n k d a c = figurateSumR n k d c a := by
  rw [figurateSumRPrime_def, figurateSumR_def]
  split_ifs with h
  · rfl
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hc
    · rw [ternaryTypeWeightW_symm]
    · rfl

/-- First alternating unfolding of $W(a, c)$ on outer upper types into $S'(0, \cdot)$ and
$R'(0, \cdot)$. -/
theorem figurateSumRPrime_zero_outer {n k : ℕ} (hk : 1 ≤ k) {a c : ℤ} (ha : 0 ≤ a)
    (hout : a + (k : ℤ) ≤ c) :
    ternaryTypeWeightW n k a c =
      figurateSumSPrime n 0 a c - figurateSumSPrime n 0 (a - 1) (c + 1) +
        figurateSumRPrime n k 0 (a - 1 - (k : ℤ)) (c + 1 + (k : ℤ)) +
        figurateSumRPrime n k 0 (a - (k : ℤ)) (c + 1 + (k : ℤ)) := by
  rw [ternaryTypeWeightW_symm, figurateSumR_zero_outer hk ha hout,
    ← figurateSumSPrime_eq_symm, ← figurateSumSPrime_eq_symm,
    ← figurateSumRPrime_eq_symm, ← figurateSumRPrime_eq_symm]

/-- Recursive unfolding of the upper shifted figurate weight sum $R'(d, a, c)$ on outer upper
types into $S'(d + 1, \cdot)$ and $R'(d + 1, \cdot)$. -/
theorem figurateSumRPrime_step {n k : ℕ} (hk : 1 ≤ k) (d : ℕ) {a c : ℤ} (ha : 0 ≤ a)
    (hout : a + (k : ℤ) ≤ c) :
    figurateSumRPrime n k d a c =
      figurateSumSPrime n (d + 1) a c - figurateSumSPrime n (d + 1) (a - 1) (c + 1) +
        figurateSumRPrime n k (d + 1) (a - 1 - (k : ℤ)) (c + 1 + (k : ℤ)) +
        figurateSumRPrime n k (d + 1) (a - (k : ℤ)) (c + 1 + (k : ℤ)) := by
  rw [figurateSumRPrime_eq_symm, figurateSumR_step hk d ha hout,
    ← figurateSumSPrime_eq_symm, ← figurateSumSPrime_eq_symm,
    ← figurateSumRPrime_eq_symm, ← figurateSumRPrime_eq_symm]

/-! ### Inner-layer recurrence, reduction to $U$, and unified weight positivity -/

/-- Step recurrence for inner lower ternary types $(a, c)$ ($a + c \le n$, $c \le a$, and
$a - c < k$), accounting for strictly upper outer chains from $(a - k, c + k)$ and
$(a - k + 1, c + k)$. -/
theorem ternaryTypeWeightW_inner_lower_eq {n k a c : ℕ} (hk : 1 ≤ k) (hac : a + c ≤ n)
    (hca : c ≤ a) (hinner : a - c < k) :
    ternaryTypeWeightW n k (a : ℤ) (c : ℤ) =
      trinomial n (a : ℤ) (c : ℤ) - trinomial n ((a : ℤ) + 1) ((c : ℤ) - 1) -
        ternaryTypeWeightW n k ((a : ℤ) + 1) (c : ℤ) +
        ternaryTypeWeightW n k ((a : ℤ) + 1 + (k : ℤ)) ((c : ℤ) - 1 - (k : ℤ)) +
        ternaryTypeWeightW n k ((a : ℤ) + 1 + (k : ℤ)) ((c : ℤ) - (k : ℤ)) -
        ternaryTypeWeightW n k ((a : ℤ) - (k : ℤ)) ((c : ℤ) + (k : ℤ)) -
        (if a - c < k - 1 then
          ternaryTypeWeightW n k ((a : ℤ) - (k : ℤ) + 1) ((c : ℤ) + (k : ℤ)) else 0) := by
  rw [ternaryTypeWeightW_lower_recurrence hk hac hca,
    ite_eq_left_iff.mpr fun h ↦ (h hinner).elim]

/-- For every inner lower type $(a, c)$ ($a + c \le n$, $c \le a$, and $a - c < k$) with
$1 \le k$, the chain type weight satisfies $W(a, c) = U(a, c) - U(a - k, c + k)$. -/
theorem ternaryTypeWeightW_eq_sub_of_inner_lower {n k a c : ℕ} (hk : 1 ≤ k) (hac : a + c ≤ n)
    (hca : c ≤ a) (hinner : a - c < k) :
    ternaryTypeWeightW n k (a : ℤ) (c : ℤ) =
      ternaryAuxU n k (a : ℤ) (c : ℤ) -
        ternaryAuxU n k ((a : ℤ) - (k : ℤ)) ((c : ℤ) + (k : ℤ)) := by
  suffices hstep : ∀ (m x y : ℕ), x + y ≤ n → y ≤ x → x - y < k →
      k - 1 - (x - y) = m →
      ternaryTypeWeightW n k (x : ℤ) (y : ℤ) =
        ternaryAuxU n k (x : ℤ) (y : ℤ) -
          ternaryAuxU n k ((x : ℤ) - (k : ℤ)) ((y : ℤ) + (k : ℤ)) from
    hstep _ a c hac hca hinner rfl
  intro m
  induction m with
  | zero =>
    intro x y hxy hyx hxlt hm
    have hdiff : x - y = k - 1 := by omega
    rw [ternaryTypeWeightW_inner_lower_eq hk hxy hyx hxlt,
      ite_eq_right_iff.mpr (by omega), sub_zero,
      ternaryTypeWeightW_eq_ternaryAuxU_of_outer hk
        (a := (x : ℤ) + 1) (c := (y : ℤ)) (by rw [abs_of_nonneg (by omega)]; omega),
      ternaryTypeWeightW_eq_ternaryAuxU_of_outer hk
        (a := (x : ℤ) + 1 + (k : ℤ)) (c := (y : ℤ) - 1 - (k : ℤ))
        (by rw [abs_of_nonneg (by omega)]; omega),
      ternaryTypeWeightW_eq_ternaryAuxU_of_outer hk
        (a := (x : ℤ) + 1 + (k : ℤ)) (c := (y : ℤ) - (k : ℤ))
        (by rw [abs_of_nonneg (by omega)]; omega),
      ternaryTypeWeightW_eq_ternaryAuxU_of_outer hk
        (a := (x : ℤ) - (k : ℤ)) (c := (y : ℤ) + (k : ℤ))
        (by rw [abs_of_neg (by omega)]; omega),
      ← ternaryAuxU_of_ge (by positivity) (by positivity) (by exact_mod_cast hxy)
        (by exact_mod_cast hyx)]
  | succ m ih =>
    intro x y hxy hyx hxlt hm
    have hxlt1 : x - y < k - 1 := by omega
    rw [ternaryTypeWeightW_inner_lower_eq hk hxy hyx hxlt,
      ite_eq_left_iff.mpr fun h ↦ (h hxlt1).elim,
      ternaryTypeWeightW_eq_ternaryAuxU_of_outer hk
        (a := (x : ℤ) + 1 + (k : ℤ)) (c := (y : ℤ) - 1 - (k : ℤ))
        (by rw [abs_of_nonneg (by omega)]; omega),
      ternaryTypeWeightW_eq_ternaryAuxU_of_outer hk
        (a := (x : ℤ) + 1 + (k : ℤ)) (c := (y : ℤ) - (k : ℤ))
        (by rw [abs_of_nonneg (by omega)]; omega),
      ternaryTypeWeightW_eq_ternaryAuxU_of_outer hk
        (a := (x : ℤ) - (k : ℤ)) (c := (y : ℤ) + (k : ℤ))
        (by rw [abs_of_neg (by omega)]; omega),
      ternaryTypeWeightW_eq_ternaryAuxU_of_outer hk
        (a := (x : ℤ) - (k : ℤ) + 1) (c := (y : ℤ) + (k : ℤ))
        (by rw [abs_of_neg (by omega)]; omega)]
    have hW_next :
        ternaryTypeWeightW n k ((x : ℤ) + 1) (y : ℤ) =
          ternaryAuxU n k ((x : ℤ) + 1) (y : ℤ) -
            ternaryAuxU n k ((x : ℤ) - (k : ℤ) + 1) ((y : ℤ) + (k : ℤ)) := by
      by_cases hsum1 : x + 1 + y ≤ n
      · have hih := ih (x + 1) y hsum1 (by omega) (by omega) (by omega)
        simpa [show ((x + 1 : ℕ) : ℤ) = (x : ℤ) + 1 by push_cast; rfl,
          show (x : ℤ) + 1 - (k : ℤ) = (x : ℤ) - (k : ℤ) + 1 by ring] using hih
      · rw [ternaryTypeWeightW_of_invalid (by omega), ternaryAuxU_of_invalid (by omega),
          ternaryAuxU_of_invalid (by omega), sub_zero]
    rw [hW_next]
    have hU := ternaryAuxU_of_ge (n := n) (k := k) (a := (x : ℤ)) (c := (y : ℤ))
      (by positivity) (by positivity) (by exact_mod_cast hxy) (by exact_mod_cast hyx)
    linarith

/-- For every inner upper type $(a, c)$ ($a + c \le n$, $a \le c$, and $c - a < k$) with
$1 \le k$, the chain type weight satisfies $W(a, c) = U(a, c) - U(a + k, c - k)$. -/
theorem ternaryTypeWeightW_eq_sub_of_inner_upper {n k a c : ℕ} (hk : 1 ≤ k) (hac : a + c ≤ n)
    (hac_le : a ≤ c) (hinner : c - a < k) :
    ternaryTypeWeightW n k (a : ℤ) (c : ℤ) =
      ternaryAuxU n k (a : ℤ) (c : ℤ) -
        ternaryAuxU n k ((a : ℤ) + (k : ℤ)) ((c : ℤ) - (k : ℤ)) := by
  rw [ternaryTypeWeightW_symm,
    ternaryTypeWeightW_eq_sub_of_inner_lower hk (by omega) hac_le hinner,
    ternaryAuxU_symm n k (c : ℤ) (a : ℤ),
    ternaryAuxU_symm n k ((c : ℤ) - (k : ℤ)) ((a : ℤ) + (k : ℤ))]

/-- Exact evaluation of $W(0, 0)$ for $1 \le k$: equal to $1$ when $n = 0$, and $0$ for all
$n \ge 1$ (matching the zero weight assigned to the singleton chain $[(1, \dots, 1)]$). -/
theorem ternaryTypeWeightW_zero_zero {n k : ℕ} (hk : 1 ≤ k) :
    ternaryTypeWeightW n k 0 0 = if n = 0 then 1 else 0 := by
  have hsub := ternaryTypeWeightW_eq_sub_of_inner_lower (n := n) hk (a := 0) (c := 0)
    (Nat.zero_le n) le_rfl (by omega)
  have hU0 := ternaryAuxU_zero_right (n := n) hk (A := 0) (Nat.zero_le n)
  simp only [Nat.cast_zero, zero_sub, zero_add, ↓reduceIte] at hsub hU0
  rw [hsub, hU0, ternaryAuxU_of_invalid (by omega), sub_zero]

/-- Non-negativity $0 \le W(a, c)$ across all valid ternary types $a + c \le n$ when
$1 \le k$. -/
theorem ternaryTypeWeightW_nonneg {n k a c : ℕ} (hk : 1 ≤ k) (hac : a + c ≤ n) :
    0 ≤ ternaryTypeWeightW n k (a : ℤ) (c : ℤ) := by
  by_cases hout : k ≤ Int.natAbs ((a : ℤ) - (c : ℤ))
  · exact le_of_lt (ternaryTypeWeightW_outer_pos hk hac hout)
  · by_cases hca : c ≤ a
    · rw [ternaryTypeWeightW_eq_sub_of_inner_lower hk hac hca (by omega)]
      exact ternaryAuxU_sub_nonneg hk hac hca (by omega)
    · rw [ternaryTypeWeightW_symm,
        ternaryTypeWeightW_eq_sub_of_inner_lower hk (by omega) (by omega) (by omega)]
      exact ternaryAuxU_sub_nonneg hk (by omega) (by omega) (by omega)

/-- Strict positivity $0 < W(a, c)$ across all valid ternary types $a + c \le n$ with
$(a, c) \ne (0, 0)$ when $2 \le k$ and $1 \le n$. -/
theorem ternaryTypeWeightW_pos {n k a c : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) (hac : a + c ≤ n)
    (hne : ¬ (a = 0 ∧ c = 0)) :
    0 < ternaryTypeWeightW n k (a : ℤ) (c : ℤ) := by
  by_cases hout : k ≤ Int.natAbs ((a : ℤ) - (c : ℤ))
  · exact ternaryTypeWeightW_outer_pos (by omega) hac hout
  · by_cases hca : c ≤ a
    · rw [ternaryTypeWeightW_eq_sub_of_inner_lower (by omega) hac hca (by omega)]
      exact ternaryAuxU_sub_pos hk hn hac hca (by omega) hne
    · rw [ternaryTypeWeightW_symm,
        ternaryTypeWeightW_eq_sub_of_inner_lower (by omega) (by omega) (by omega) (by omega)]
      exact ternaryAuxU_sub_pos hk hn (by omega) (by omega) (by omega) (by omega)

end Papers.arxiv_2509_26493
