module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Namhun Koo, Soonhak Kwon, Minwoo Ko,
   Byunguk Kim, "Locally-APN Binomials with Low Boomerang Uniformity in Odd Characteristic",
   arXiv:2512.17603 (v2), https://arxiv.org/abs/2512.17603v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_17603.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Papers.arxiv_2512_17603.CharacterSums
import Papers.arxiv_2512_17603.DifferentialSpectrumThreeChar
import Papers.arxiv_2512_17603.DifferentialUniformity
import Papers.arxiv_2512_17603.Mod12Helpers

/-!
# Section 3.2: Differential Spectrum of `F_3`

This module formalizes Theorem 3.8 of Section 3.2 of Koo, Kwon, Ko, and Kim
(`arXiv:2512.17603v2`) over finite fields `F`
with `|F| ≡ 11 (mod 12)` and `|F| > 11`, building on the character-count lemmas in
`DifferentialSpectrumThreeChar`:

- `weil_bound_three_sum`: Weil character-sum bound establishing `ω_2 > 0` for `|F| > 160`.
- `small_mod12_omega2_pos`: finite verification of `ω_2 > 0` for `11 < |F| ≤ 160`.
- Theorem 3.8 (`ds_theorem_three`): locally-APN property, differential uniformity `(q + 1) / 4`,
  full differential spectrum `{ω_0, ω_1, ω_2, ω_{(q+1)/4} = 1}` in terms of
  `Γ = ∑_{x ∈ S} χ(x) χ(x - α)`, and positivity `ω_2 > 0` for all `q > 11`.

## Main declarations

- `Papers.arxiv_2512_17603.weil_bound_three_sum`
- `Papers.arxiv_2512_17603.small_mod12_omega2_pos`
- `Papers.arxiv_2512_17603.ds_theorem_three`

## Source correspondence

- `Locally-APNBinomialsR.tex`: Section 3.2, Theorem 3.8; Lemmas 3.6 and 3.7 are in
  `DifferentialSpectrumThreeChar`.

## Formalization Notes

- Lemma 3.6 (`Locally-APNBinomialsR.tex:594-603`) in `arXiv:2512.17603v2` states `q ≡ 3 (mod 4)`
  without excluding characteristic `3`; in characteristic `3` (`q = 27`), `3 = 0` in `𝔽_q` and
  the stated formula fails (`lemma36_counterexample_gf27` in `ErrataWitnesses.lean`). Formalized
  in `DifferentialSpectrumThreeChar` under `Fintype.card F % 4 = 3` and `ringChar F ≠ 3`.
-/

public section

namespace Papers.arxiv_2512_17603

open Finset Polynomial

section Section3_2

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Weil bound proof of `ω_2 > 0` for `F_3` when `|F| ≡ 11 (mod 12)` and `|F| > 160`. -/
lemma weil_bound_three_sum (hq : Fintype.card F % 12 = 11) (hq160 : 160 < Fintype.card F) :
    0 < diffSpectrumCount (fBinomial F 3) 2 := by
  have h2 := two_ne_zero_mod12 hq
  have h3 := three_ne_zero_mod12 hq
  have h6 := six_ne_zero_mod12 hq
  have hchar := char_ne_two (F := F) (by omega)
  set q := Fintype.card F
  set r' := (2 * q - 1) / 3
  set α := (2 : F) ^ r'
  have hα3 : α ^ 3 = 2 := pow_invThree_cube hq 2
  have hchi3 := chi_three_eq_one_mod12 hq
  let P1 : F[X] := X
  let P2 : F[X] := X ^ 3 - C 2
  let P3 : F[X] := C 2 * X ^ 3 - 1
  have hcop12 : IsCoprime P1 P2 := ⟨C 2⁻¹ * X ^ 2, -C 2⁻¹, by
    dsimp [P1, P2]
    calc C (2 : F)⁻¹ * X ^ 2 * X + -C 2⁻¹ * (X ^ 3 - C 2)
        = C (2⁻¹ * 2) := by rw [map_mul]; ring
      _ = 1 := by rw [inv_mul_cancel₀ h2, map_one]⟩
  have hcop13 : IsCoprime P1 P3 := ⟨C 2 * X ^ 2, -1, by
    dsimp [P1, P3]; ring⟩
  have hcop23 : IsCoprime P2 P3 := ⟨-C 3⁻¹ * C 2, C 3⁻¹, by
    dsimp [P2, P3]
    calc (-C (3 : F)⁻¹ * C 2) * (X ^ 3 - C 2) + C 3⁻¹ * (C 2 * X ^ 3 - 1)
        = C (3⁻¹ * (2 * 2 - 1)) := by simp only [map_sub, map_mul, map_one]; ring
      _ = 1 := by
        rw [show (2 : F) * 2 - 1 = 3 by ring, inv_mul_cancel₀ h3, map_one]⟩
  have hsqf1 : Squarefree P1 := Polynomial.irreducible_X.squarefree
  have hsqf2 : Squarefree P2 := squarefree_of_isCoprime_derivative ⟨-C 2⁻¹, C 6⁻¹ * X, by
    dsimp [P2]
    rw [derivative_sub, derivative_X_pow, derivative_C, sub_zero]
    calc -C (2 : F)⁻¹ * (X ^ 3 - C 2) + C 6⁻¹ * X * (C ↑3 * X ^ 2)
        = C (2⁻¹ * 2) + C (6⁻¹ * 3 - 2⁻¹) * X ^ 3 := by
          simp only [map_sub, map_mul]; ring
      _ = 1 := by
          have h63 : (6 : F)⁻¹ * 3 - 2⁻¹ = 0 := by field_simp; ring
          rw [h63, map_zero, zero_mul, add_zero, inv_mul_cancel₀ h2, map_one]⟩
  have hsqf3 : Squarefree P3 := squarefree_of_isCoprime_derivative ⟨-1, C 3⁻¹ * X, by
    dsimp [P3]
    rw [derivative_sub, derivative_C_mul, derivative_X_pow, derivative_one, sub_zero]
    calc -1 * (C (2 : F) * X ^ 3 - 1) + C 3⁻¹ * X * (C 2 * (C ↑3 * X ^ 2))
        = 1 + C (3⁻¹ * (2 * 3) - 2) * X ^ 3 := by
          simp only [map_sub, map_mul]; ring
      _ = 1 := by
          have h36 : (3 : F)⁻¹ * (2 * 3) - 2 = 0 := by field_simp; ring
          rw [h36, map_zero, zero_mul, add_zero]⟩
  have hrel_of_cop : ∀ {A B : F[X]}, IsCoprime A B → IsRelPrime A B := fun hcop d hd1 hd2 ↦ by
    obtain ⟨u, v, huv⟩ := hcop
    exact isUnit_of_dvd_one (by
      rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hd1 u) (dvd_mul_of_dvd_right hd2 v))
  have hsqf_big : Squarefree (P1 * P2 * P3) :=
    squarefree_mul_iff.mpr ⟨hrel_of_cop (IsCoprime.mul_left hcop13 hcop23),
      squarefree_mul_iff.mpr ⟨hrel_of_cop hcop12, hsqf1, hsqf2⟩, hsqf3⟩
  have hP2_fac : P2 = (X - C α) * (X ^ 2 + C α * X + C (α ^ 2)) := by
    dsimp [P2]; rw [← hα3]; simp only [map_pow]; ring
  let g1 : F[X] := X * (X - C α)
  let g2 : F[X] := X * (X - C α) * P3
  let g3 : F[X] := X * (X ^ 2 + C α * X + C (α ^ 2))
  let g4 : F[X] := X * (X ^ 2 + C α * X + C (α ^ 2)) * P3
  have hg1_dvd : g1 ∣ P1 * P2 * P3 := ⟨(X ^ 2 + C α * X + C (α ^ 2)) * P3, by
    dsimp [g1, P1]; rw [hP2_fac]; ring⟩
  have hg2_dvd : g2 ∣ P1 * P2 * P3 := ⟨X ^ 2 + C α * X + C (α ^ 2), by
    dsimp [g2, P1]; rw [hP2_fac]; ring⟩
  have hg3_dvd : g3 ∣ P1 * P2 * P3 := ⟨(X - C α) * P3, by
    dsimp [g3, P1]; rw [hP2_fac]; ring⟩
  have hg4_dvd : g4 ∣ P1 * P2 * P3 := ⟨X - C α, by
    dsimp [g4, P1]; rw [hP2_fac]; ring⟩
  have hdeg_g1 : g1.natDegree = 2 := by dsimp [g1]; compute_degree!
  have hdeg_g2 : g2.natDegree = 5 := by dsimp [g2, P3]; rw [sub_eq_add_neg]; compute_degree!
  have hdeg_g3 : g3.natDegree = 3 := by dsimp [g3]; compute_degree!
  have hdeg_g4 : g4.natDegree = 6 := by dsimp [g4, P3]; rw [sub_eq_add_neg]; compute_degree!
  have hb1 := abs_sum_quadraticChar_eval_le_of_squarefree hchar (by omega : 0 < g1.natDegree)
    (hsqf_big.squarefree_of_dvd hg1_dvd)
  have hb2 := abs_sum_quadraticChar_eval_le_of_squarefree hchar (by omega : 0 < g2.natDegree)
    (hsqf_big.squarefree_of_dvd hg2_dvd)
  have hb3 := abs_sum_quadraticChar_eval_le_of_squarefree hchar (by omega : 0 < g3.natDegree)
    (hsqf_big.squarefree_of_dvd hg3_dvd)
  have hb4 := abs_sum_quadraticChar_eval_le_of_squarefree hchar (by omega : 0 < g4.natDegree)
    (hsqf_big.squarefree_of_dvd hg4_dvd)
  rw [hdeg_g1] at hb1
  rw [hdeg_g2] at hb2
  rw [hdeg_g3] at hb3
  rw [hdeg_g4] at hb4
  have h3_split : ∀ u : F, u ≠ α →
      quadraticChar F (u * (u - α) * (2 * u ^ 3 - 4)) =
        quadraticChar F 2 * quadraticChar F (g3.eval u) := fun u hua ↦ by
    have hfac : u * (u - α) * (2 * u ^ 3 - 4) = 2 * (u - α) ^ 2 * g3.eval u := by
      dsimp [g3]
      simp only [eval_mul, eval_X, eval_add, eval_pow, eval_C]
      calc u * (u - α) * (2 * u ^ 3 - 4)
          = 2 * (u - α) * (u * (u ^ 3 - 2)) := by ring
        _ = 2 * (u - α) * (u * (u ^ 3 - α ^ 3)) := by rw [hα3]
        _ = 2 * (u - α) ^ 2 * (u * (u ^ 2 + α * u + α ^ 2)) := by ring
    rw [hfac, map_mul, map_mul, quadraticChar_sq_one' (sub_ne_zero.mpr hua), mul_one]
  have h4_split : ∀ u : F, u ≠ α →
      quadraticChar F (u * (u - α) * (2 * u ^ 3 - 1) * (2 * u ^ 3 - 4)) =
        quadraticChar F 2 * quadraticChar F (g4.eval u) := fun u hua ↦ by
    have hmul : u * (u - α) * (2 * u ^ 3 - 1) * (2 * u ^ 3 - 4) =
        (u * (u - α) * (2 * u ^ 3 - 4)) * (2 * u ^ 3 - 1) := by ring
    rw [hmul, map_mul, h3_split u hua, mul_assoc, ← map_mul]
    congr 1
    dsimp [g3, g4, P3]
    simp [eval_mul, eval_sub, eval_add, eval_C, eval_pow, eval_X]
  let S := Finset.univ.filter fun x : F ↦
    quadraticChar F (2 * x ^ 3 - 1) = 1 ∧ quadraticChar F (2 * x ^ 3 - 4) = 1
  have h4S : 4 * ∑ u ∈ S, quadraticChar F u * quadraticChar F (u - α) =
      ∑ u : F, quadraticChar F (g1.eval u) + ∑ u : F, quadraticChar F (g2.eval u) +
        quadraticChar F 2 * ∑ u : F, quadraticChar F (g3.eval u) +
        quadraticChar F 2 * ∑ u : F, quadraticChar F (g4.eval u) -
        quadraticChar F 2 * (quadraticChar F (g3.eval α) + quadraticChar F (g4.eval α)) := by
    have hfilt : 4 * ∑ u ∈ S, quadraticChar F u * quadraticChar F (u - α) =
        ∑ u : F, quadraticChar F (u * (u - α)) *
          (1 + quadraticChar F (2 * u ^ 3 - 1)) * (1 + quadraticChar F (2 * u ^ 3 - 4)) := by
      dsimp [S]
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [map_mul]
      by_cases h4z : 2 * u ^ 3 - 4 = 0
      · have huα : u = α := by
          have hu3 : u ^ 3 = 2 := mul_left_cancel₀ h2 (by linear_combination h4z)
          rw [← pow_cube_invThree hq u, hu3]
        simp [huα, sub_self]
      by_cases h1z : 2 * u ^ 3 - 1 = 0
      · have h2u4 : 2 * u ^ 3 - 4 = -3 := by linear_combination h1z
        have hc4 : quadraticChar F (2 * u ^ 3 - 4) = -1 := by
          rw [h2u4, chi_neg_eq (by omega), hchi3]
        simp [h1z, hc4]
      rcases quadraticChar_dichotomy h1z with c1 | c1 <;>
        rcases quadraticChar_dichotomy h4z with c2 | c2 <;> simp [c1, c2]
      ring
    rw [hfilt]
    have h0term : ∑ u : F, quadraticChar F (u * (u - α)) *
        quadraticChar F (2 * u ^ 3 - 1) * quadraticChar F (2 * u ^ 3 - 4) =
        quadraticChar F 2 * (∑ u : F, quadraticChar F (g4.eval u)) -
          quadraticChar F 2 * quadraticChar F (g4.eval α) := by
      rw [← Finset.add_sum_erase _ _ (mem_univ α),
        ← Finset.add_sum_erase (Finset.univ) (fun u ↦ quadraticChar F (g4.eval u)) (mem_univ α)]
      have h0a : quadraticChar F (α * (α - α)) *
          quadraticChar F (2 * α ^ 3 - 1) * quadraticChar F (2 * α ^ 3 - 4) = 0 := by
        simp [sub_self]
      rw [h0a, zero_add]
      have her : ∑ u ∈ Finset.univ.erase α, quadraticChar F (u * (u - α)) *
          quadraticChar F (2 * u ^ 3 - 1) * quadraticChar F (2 * u ^ 3 - 4) =
          ∑ u ∈ Finset.univ.erase α, quadraticChar F 2 * quadraticChar F (g4.eval u) := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [← map_mul, ← map_mul, h4_split u (mem_erase.mp hu).1]
      rw [her, ← Finset.mul_sum]
      ring
    have h1term : ∑ u : F, quadraticChar F (u * (u - α)) *
        quadraticChar F (2 * u ^ 3 - 4) =
        quadraticChar F 2 * (∑ u : F, quadraticChar F (g3.eval u)) -
          quadraticChar F 2 * quadraticChar F (g3.eval α) := by
      rw [← Finset.add_sum_erase _ _ (mem_univ α),
        ← Finset.add_sum_erase (Finset.univ) (fun u ↦ quadraticChar F (g3.eval u)) (mem_univ α)]
      have h1a : quadraticChar F (α * (α - α)) * quadraticChar F (2 * α ^ 3 - 4) = 0 := by
        simp [sub_self]
      rw [h1a, zero_add]
      have her : ∑ u ∈ Finset.univ.erase α, quadraticChar F (u * (u - α)) *
          quadraticChar F (2 * u ^ 3 - 4) =
          ∑ u ∈ Finset.univ.erase α, quadraticChar F 2 * quadraticChar F (g3.eval u) := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [← map_mul, h3_split u (mem_erase.mp hu).1]
      rw [her, ← Finset.mul_sum]
      ring
    have h2term : ∑ u : F, quadraticChar F (u * (u - α)) *
        quadraticChar F (2 * u ^ 3 - 1) = ∑ u : F, quadraticChar F (g2.eval u) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← map_mul]
      dsimp [g2, P3]
      simp [eval_mul, eval_sub, eval_C, eval_pow, eval_X]
    have h3term : ∑ u : F, quadraticChar F (u * (u - α)) =
        ∑ u : F, quadraticChar F (g1.eval u) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp [g1]
      simp [eval_mul, eval_sub, eval_C, eval_X]
    have hlin : ∑ u : F, quadraticChar F (u * (u - α)) *
          (1 + quadraticChar F (2 * u ^ 3 - 1)) * (1 + quadraticChar F (2 * u ^ 3 - 4)) =
        (∑ u : F, quadraticChar F (u * (u - α))) +
          (∑ u : F, quadraticChar F (u * (u - α)) * quadraticChar F (2 * u ^ 3 - 1)) +
          (∑ u : F, quadraticChar F (u * (u - α)) * quadraticChar F (2 * u ^ 3 - 4)) +
          (∑ u : F, quadraticChar F (u * (u - α)) *
            quadraticChar F (2 * u ^ 3 - 1) * quadraticChar F (2 * u ^ 3 - 4)) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hlin, h0term, h1term, h2term, h3term]
    ring
  have h8w : 8 * (diffSpectrumCount (fBinomial F 3) 2 : ℤ) =
      (q : ℤ) - 3 - 4 * ∑ u ∈ S, quadraticChar F u * quadraticChar F (u - α) :=
    card_filter_three_eq_two_mul_eight hq
  have hcast : (8 * (diffSpectrumCount (fBinomial F 3) 2 : ℤ) : ℝ) ≥
      (q : ℝ) - 5 - 12 * Real.sqrt q := by
    have h1 := (abs_le.mp hb1).2
    have h2' := (abs_le.mp hb2).2
    have h3' := abs_le.mp hb3
    have h4' := abs_le.mp hb4
    have hchi_le1 : ∀ z : F, (-1 : ℝ) ≤ (quadraticChar F z : ℝ) ∧ (quadraticChar F z : ℝ) ≤ 1 := by
      intro z
      by_cases hz0 : z = 0
      · simp [hz0]
      · rcases quadraticChar_dichotomy hz0 with hp | hp <;> simp [hp]
    have ha3 := hchi_le1 (g3.eval α)
    have ha4 := hchi_le1 (g4.eval α)
    have hc2_cases : (quadraticChar F 2 : ℝ) = 1 ∨ (quadraticChar F 2 : ℝ) = -1 := by
      rcases quadraticChar_dichotomy h2 with h2p | h2p <;> simp [h2p]
    have h8r : 8 * (diffSpectrumCount (fBinomial F 3) 2 : ℝ) =
        (q : ℝ) - 3 - ((∑ u : F, quadraticChar F (g1.eval u) : ℤ) : ℝ) -
          ((∑ u : F, quadraticChar F (g2.eval u) : ℤ) : ℝ) -
          (quadraticChar F 2 : ℝ) * ((∑ u : F, quadraticChar F (g3.eval u) : ℤ) : ℝ) -
          (quadraticChar F 2 : ℝ) * ((∑ u : F, quadraticChar F (g4.eval u) : ℤ) : ℝ) +
          (quadraticChar F 2 : ℝ) *
            ((quadraticChar F (g3.eval α) : ℝ) + (quadraticChar F (g4.eval α) : ℝ)) := by
      have h := congrArg (Int.cast : ℤ → ℝ) h8w
      rw [h4S] at h
      push_cast at h ⊢
      linarith
    dsimp [q] at *
    simp only [quadraticChar_apply] at h8r hc2_cases ha3 ha4
    rcases hc2_cases with h2p | h2p <;> rw [h2p] at h8r <;>
      norm_num at h1 h2' h3' h4' h8r ⊢ <;> linarith
  have hsqrt_lt : 12 * Real.sqrt q < (q : ℝ) - 5 := by
    have hq_pos : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hqr : (161 : ℝ) ≤ q := by exact_mod_cast hq160
    have hq5 : (0 : ℝ) ≤ (q : ℝ) - 5 := by linarith
    have hsq : (12 * Real.sqrt q) ^ 2 < ((q : ℝ) - 5) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hq_pos]
      nlinarith
    nlinarith [Real.sqrt_nonneg q, hq5]
  have hpos_r : (0 : ℝ) < (diffSpectrumCount (fBinomial F 3) 2 : ℝ) := by
    have : (0 : ℝ) < 8 * (diffSpectrumCount (fBinomial F 3) 2 : ℤ) := by linarith
    push_cast at this
    linarith
  exact_mod_cast hpos_r

/-- Finite verification of `ω_2 > 0` for `F_3` when `|F| ≡ 11 (mod 12)` and `11 < |F| ≤ 160`. -/
lemma small_mod12_omega2_pos (hq : Fintype.card F % 12 = 11) (hq11 : 11 < Fintype.card F)
    (hq160 : Fintype.card F ≤ 160) : 0 < diffSpectrumCount (fBinomial F 3) 2 := by
  classical
  set p := ringChar F
  have hp_prime : Nat.Prime p := CharP.char_is_prime F p
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have hp12 : p % 12 = 11 := ringChar_mod12_eq_eleven hq
  obtain ⟨n, hn⟩ := FiniteField.card F p
  have hcard_p : Fintype.card F = p ^ (n : ℕ) := hn.2
  have hn1 : (n : ℕ) = 1 := by
    by_contra hne
    have hn_pos : 0 < (n : ℕ) := n.pos
    have hn_ge2 : 2 ≤ (n : ℕ) := by omega
    have hp_ge11 : 11 ≤ p := hp12 ▸ Nat.mod_le p 12
    by_cases hn2 : (n : ℕ) = 2
    · rw [hn2, sq] at hcard_p
      rw [hcard_p, Nat.mul_mod, hp12] at hq
      omega
    · have hn_ge3 : 3 ≤ (n : ℕ) := by omega
      have h1331 : 1331 ≤ p ^ (n : ℕ) := by
        simpa using le_trans (Nat.pow_le_pow_left hp_ge11 3)
          (Nat.pow_le_pow_right (by omega) hn_ge3)
      omega
  have hcard_eq : Fintype.card F = p := by rw [hcard_p, hn1, pow_one]
  let e : ZMod p ≃+* F := FiniteField.ringEquivOfCardEq (by rw [ZMod.card, hcard_eq])
  have hf : ∀ u : ZMod p, fBinomial F 3 (e u) = e (fBinomial (ZMod p) 3 u) := by
    intro u
    have hchi_e : (quadraticChar F (e u) : F) = e (quadraticChar (ZMod p) u : ZMod p) := by
      simp only [quadraticChar_apply, quadraticCharFun, map_eq_zero_iff e e.injective]
      have hisq : IsSquare (e u) ↔ IsSquare u :=
        ⟨fun ⟨w, hw⟩ ↦ ⟨e.symm w, by simpa using congrArg e.symm hw⟩,
         fun ⟨w, hw⟩ ↦ ⟨e w, hw ▸ map_mul e w w⟩⟩
      by_cases hu0 : u = 0
      · subst hu0; simp
      · by_cases hsq : IsSquare u
        · have hesq : IsSquare (e u) := hisq.mpr hsq
          simp [hu0, hsq, hesq]
        · have hesq : ¬ IsSquare (e u) := mt hisq.mp hsq
          simp [hu0, hsq, hesq]
    simp only [fBinomial_apply, map_mul, map_pow, map_add, map_one, hchi_e]
  have hspec_eq : diffSpectrumCount (fBinomial F 3) 2 =
      diffSpectrumCount (fBinomial (ZMod p) 3) 2 := by
    rw [diffSpectrumCount_eq_card_filter, diffSpectrumCount_eq_card_filter]
    refine Finset.card_bij (fun b _ ↦ e.symm b) (fun b hb ↦ ?_)
      (fun _ _ _ _ h ↦ e.symm.injective h) (fun y hy ↦ ⟨e y, ?_, e.symm_apply_apply y⟩)
    · rw [mem_filter] at hb ⊢
      refine ⟨mem_univ _, ?_⟩
      have hd : Function.diffTableCount (fBinomial (ZMod p) 3) 1 (e.symm b) =
          Function.diffTableCount (fBinomial F 3) 1 b := by
        rw [Function.diffTableCount_eq_card_filter, Function.diffTableCount_eq_card_filter]
        refine Finset.card_bij (fun x _ ↦ e x) (fun x hx ↦ ?_)
          (fun _ _ _ _ h ↦ e.injective h) (fun z hz ↦ ⟨e.symm z, ?_, e.apply_symm_apply z⟩)
        · rw [mem_filter] at hx ⊢
          refine ⟨mem_univ _, ?_⟩
          simp only [Function.addDeriv_apply] at hx ⊢
          rw [← map_one e, ← map_add e, hf, hf, ← map_sub e, hx.2, e.apply_symm_apply]
        · rw [mem_filter] at hz ⊢
          refine ⟨mem_univ _, ?_⟩
          simp only [Function.addDeriv_apply] at hz ⊢
          apply e.injective
          rw [map_sub e, ← hf, ← hf, map_add e, map_one e, e.apply_symm_apply, hz.2,
            e.apply_symm_apply]
      rw [hd, hb.2]
    · rw [mem_filter] at hy ⊢
      refine ⟨mem_univ _, ?_⟩
      have hd : Function.diffTableCount (fBinomial (ZMod p) 3) 1 y =
          Function.diffTableCount (fBinomial F 3) 1 (e y) := by
        rw [Function.diffTableCount_eq_card_filter, Function.diffTableCount_eq_card_filter]
        refine Finset.card_bij (fun x _ ↦ e x) (fun x hx ↦ ?_)
          (fun _ _ _ _ h ↦ e.injective h) (fun z hz ↦ ⟨e.symm z, ?_, e.apply_symm_apply z⟩)
        · rw [mem_filter] at hx ⊢
          refine ⟨mem_univ _, ?_⟩
          simp only [Function.addDeriv_apply] at hx ⊢
          rw [← map_one e, ← map_add e, hf, hf, ← map_sub e, hx.2]
        · rw [mem_filter] at hz ⊢
          refine ⟨mem_univ _, ?_⟩
          simp only [Function.addDeriv_apply] at hz ⊢
          apply e.injective
          rw [map_sub e, ← hf, ← hf, map_add e, map_one e, e.apply_symm_apply, hz.2]
      rw [← hd, hy.2]
  rw [hspec_eq]
  have hp_mem : p ∈ ({23, 47, 59, 71, 83, 107, 131} : Finset ℕ) := by
    obtain ⟨k, hk⟩ : ∃ k, p = 12 * k + 11 := ⟨p / 12, by omega⟩
    have hk1 : 1 ≤ k := by omega
    have hk12 : k ≤ 12 := by omega
    interval_cases k <;> rw [hk] at hp_prime ⊢ <;>
      first | (simp only [mem_insert, mem_singleton]; decide) | exact absurd hp_prime (by decide)
  have hdecide_zmod : ∀ (m : ℕ) [Fact (Nat.Prime m)], m ≠ 2 → ∀ (b₀ : ZMod m),
      (Finset.univ.filter fun x : ZMod m ↦
        (if (x + 1) ^ (m / 2) = 1 then 2 * (x + 1) ^ 3 else 0) -
          (if x ^ (m / 2) = 1 then 2 * x ^ 3 else 0) = b₀).card = 2 →
      0 < diffSpectrumCount (fBinomial (ZMod m) 3) 2 := by
    intro m hm hm2 b₀ hcard_eq
    rw [diffSpectrumCount_eq_card_filter, Finset.card_pos]
    refine ⟨b₀, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    rw [Function.diffTableCount_eq_card_filter]
    convert hcard_eq using 2
    ext x
    have hcm : ringChar (ZMod m) ≠ 2 := by rw [ZMod.ringChar_zmod_n m]; exact hm2
    have hfb : ∀ z : ZMod m, fBinomial (ZMod m) 3 z =
        if z ^ (m / 2) = 1 then 2 * z ^ 3 else 0 := fun z ↦ by
      by_cases hz : z = 0
      · have hpos : 0 < m / 2 := Nat.div_pos hm.1.two_le (by decide)
        simp [hz, zero_pow hpos.ne']
      · rw [fBinomial_apply, quadraticChar_apply, quadraticCharFun_eq_pow_of_char_ne_two hcm hz,
          ZMod.card]
        split_ifs <;> [ring; norm_num]
    simp only [Function.addDeriv_apply, hfb]
  have hcongr : ∀ m [Fact (Nat.Prime m)], p = m →
      diffSpectrumCount (fBinomial (ZMod p) 3) 2 =
        diffSpectrumCount (fBinomial (ZMod m) 3) 2 := by
    intro m _ hpm
    subst hpm
    rfl
  simp only [mem_insert, mem_singleton] at hp_mem
  rcases hp_mem with h | h | h | h | h | h | h
  · rw [@hcongr 23 ⟨by decide⟩ h]; exact @hdecide_zmod 23 ⟨by decide⟩ (by decide) 5 (by decide)
  · rw [@hcongr 47 ⟨by decide⟩ h]; exact @hdecide_zmod 47 ⟨by decide⟩ (by decide) 4 (by decide)
  · rw [@hcongr 59 ⟨by decide⟩ h]; exact @hdecide_zmod 59 ⟨by decide⟩ (by decide) 15 (by decide)
  · rw [@hcongr 71 ⟨by decide⟩ h]; exact @hdecide_zmod 71 ⟨by decide⟩ (by decide) 3 (by decide)
  · rw [@hcongr 83 ⟨by decide⟩ h]; exact @hdecide_zmod 83 ⟨by decide⟩ (by decide) 1 (by decide)
  · rw [@hcongr 107 ⟨by decide⟩ h]; exact @hdecide_zmod 107 ⟨by decide⟩ (by decide) 10 (by decide)
  · rw [@hcongr 131 ⟨by decide⟩ h]; exact @hdecide_zmod 131 ⟨by decide⟩ (by decide) 1 (by decide)

/-- **Theorem 3.8**: for `q = |F| ≡ 11 (mod 12)` with `q > 11`,
`F_3(x) = x^3 + x^{(q+5)/2}` is locally-APN with `δ_{F_3} = (q + 1) / 4`, positive `ω_2 > 0`, and
differential spectrum `ω_0 = (3(q - 3) - 4Γ) / 8`, `ω_1 = (q + 1 + 2Γ) / 2`,
`ω_2 = (q - 3 - 4Γ) / 8`, `ω_{(q+1)/4} = 1`, where
`Γ = ∑_{x ∈ S} χ(x) χ(x - 2^{(2q-1)/3})` and `S = {x ∈ F | χ(2x^3 - 1) = χ(2x^3 - 4) = 1}`. -/
theorem ds_theorem_three (hq : Fintype.card F % 12 = 11) (hq11 : 11 < Fintype.card F) :
    let q := Fintype.card F
    let α := (2 : F) ^ ((2 * q - 1) / 3)
    let S := Finset.univ.filter fun x : F ↦
      quadraticChar F (2 * x ^ 3 - 1) = 1 ∧ quadraticChar F (2 * x ^ 3 - 4) = 1
    let Γ : ℤ := ∑ x ∈ S, quadraticChar F x * quadraticChar F (x - α)
    IsLocallyAPN (fBinomial F 3) ∧
      Function.differentialUniformity (fBinomial F 3) = (q + 1) / 4 ∧
      0 < diffSpectrumCount (fBinomial F 3) 2 ∧
      8 * (diffSpectrumCount (fBinomial F 3) 0 : ℤ) = 3 * ((q : ℤ) - 3) - 4 * Γ ∧
      2 * (diffSpectrumCount (fBinomial F 3) 1 : ℤ) = (q : ℤ) + 1 + 2 * Γ ∧
      8 * (diffSpectrumCount (fBinomial F 3) 2 : ℤ) = (q : ℤ) - 3 - 4 * Γ ∧
      diffSpectrumCount (fBinomial F 3) ((q + 1) / 4) = 1 ∧
      ∀ i : ℕ, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ (q + 1) / 4 →
        diffSpectrumCount (fBinomial F 3) i = 0 := by
  dsimp only
  set q := Fintype.card F
  obtain ⟨hle2, hdu, h0_val, hloc⟩ := du_theorem_table3_row3 hq
  have h8w2 : 8 * (diffSpectrumCount (fBinomial F 3) 2 : ℤ) =
      (q : ℤ) - 3 - 4 * ∑ x ∈ Finset.univ.filter (fun x : F ↦
        quadraticChar F (2 * x ^ 3 - 1) = 1 ∧ quadraticChar F (2 * x ^ 3 - 4) = 1),
        quadraticChar F x * quadraticChar F (x - (2 : F) ^ ((2 * q - 1) / 3)) :=
    card_filter_three_eq_two_mul_eight hq
  have hw2_pos : 0 < diffSpectrumCount (fBinomial F 3) 2 := by
    by_cases hq160 : 160 < q
    · exact weil_bound_three_sum hq hq160
    · exact small_mod12_omega2_pos hq hq11 (by omega)
  have hwmax : diffSpectrumCount (fBinomial F 3) ((q + 1) / 4) = 1 := by
    rw [diffSpectrumCount_eq_card_filter_of_iff (fBinomial F 3) ((q + 1) / 4) (fun _ ↦ Iff.rfl),
      Finset.card_eq_one]
    refine ⟨0, ?_⟩
    ext b
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hb
      by_contra hb0
      have := hle2 b hb0
      omega
    · rintro rfl; exact h0_val
  have htot : ∑ i ∈ range (q + 1), diffSpectrumCount (fBinomial F 3) i = q :=
    sum_diffSpectrumCount (fBinomial F 3)
  have hmul : ∑ i ∈ range (q + 1), i * diffSpectrumCount (fBinomial F 3) i = q :=
    sum_mul_diffSpectrumCount (fBinomial F 3)
  have hother : ∀ i : ℕ, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ (q + 1) / 4 →
      diffSpectrumCount (fBinomial F 3) i = 0 :=
    fun i hi0 hi1 hi2 himax ↦ spectrum_other_eq_zero h0_val hle2 hi0 hi1 hi2 himax
  have h4_sub : ({0, 1, 2, (q + 1) / 4} : Finset ℕ) ⊆ range (q + 1) := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rw [mem_range]
    rcases hi with rfl | rfl | rfl | rfl <;> omega
  have hd1 : (0 : ℕ) ∉ ({1, 2, (q + 1) / 4} : Finset ℕ) := by simp; omega
  have hd2 : (1 : ℕ) ∉ ({2, (q + 1) / 4} : Finset ℕ) := by simp; omega
  have hd3 : (2 : ℕ) ∉ ({(q + 1) / 4} : Finset ℕ) := by simp; omega
  have hsum_exact : diffSpectrumCount (fBinomial F 3) 0 + diffSpectrumCount (fBinomial F 3) 1 +
      diffSpectrumCount (fBinomial F 3) 2 + 1 = q := by
    have hs := Finset.sum_subset h4_sub fun i _ hi ↦ by
      simp only [mem_insert, mem_singleton, not_or] at hi
      exact hother i hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
    rw [Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_insert hd3,
      Finset.sum_singleton, hwmax, htot] at hs
    omega
  have hmul_exact : diffSpectrumCount (fBinomial F 3) 1 +
      2 * diffSpectrumCount (fBinomial F 3) 2 + (q + 1) / 4 = q := by
    have hm := Finset.sum_subset (f := fun i ↦ i * diffSpectrumCount (fBinomial F 3) i)
      h4_sub fun i _ hi ↦ by
      simp only [mem_insert, mem_singleton, not_or] at hi
      rw [hother i hi.1 hi.2.1 hi.2.2.1 hi.2.2.2, mul_zero]
    rw [Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_insert hd3,
      Finset.sum_singleton, hwmax, hmul] at hm
    simp only [zero_mul, one_mul, mul_one, zero_add] at hm
    omega
  have h4q : 4 * ((q + 1) / 4) = q + 1 := Nat.mul_div_cancel' (by omega)
  have h8w0 : 8 * (diffSpectrumCount (fBinomial F 3) 0 : ℤ) =
      3 * ((q : ℤ) - 3) -
        4 * ∑ x ∈ Finset.univ.filter (fun x : F ↦
          quadraticChar F (2 * x ^ 3 - 1) = 1 ∧ quadraticChar F (2 * x ^ 3 - 4) = 1),
          quadraticChar F x *
            quadraticChar F (x - (2 : F) ^ ((2 * q - 1) / 3)) := by
    have hs : (diffSpectrumCount (fBinomial F 3) 0 : ℤ) +
        (diffSpectrumCount (fBinomial F 3) 1 : ℤ) +
        (diffSpectrumCount (fBinomial F 3) 2 : ℤ) + 1 = (q : ℤ) := by exact_mod_cast hsum_exact
    have hm : (diffSpectrumCount (fBinomial F 3) 1 : ℤ) +
        2 * (diffSpectrumCount (fBinomial F 3) 2 : ℤ) +
        (((q + 1) / 4 : ℕ) : ℤ) = (q : ℤ) := by exact_mod_cast hmul_exact
    have h4qz : 4 * (((q + 1) / 4 : ℕ) : ℤ) = (q : ℤ) + 1 := by exact_mod_cast h4q
    linarith
  have h2w1 : 2 * (diffSpectrumCount (fBinomial F 3) 1 : ℤ) =
      (q : ℤ) + 1 +
        2 * ∑ x ∈ Finset.univ.filter (fun x : F ↦
          quadraticChar F (2 * x ^ 3 - 1) = 1 ∧ quadraticChar F (2 * x ^ 3 - 4) = 1),
          quadraticChar F x *
            quadraticChar F (x - (2 : F) ^ ((2 * q - 1) / 3)) := by
    have hs : (diffSpectrumCount (fBinomial F 3) 0 : ℤ) +
        (diffSpectrumCount (fBinomial F 3) 1 : ℤ) +
        (diffSpectrumCount (fBinomial F 3) 2 : ℤ) + 1 = (q : ℤ) := by exact_mod_cast hsum_exact
    linarith
  exact ⟨hloc, hdu, hw2_pos, h8w0, h2w1, h8w2, hwmax, hother⟩

end Section3_2

end Papers.arxiv_2512_17603
