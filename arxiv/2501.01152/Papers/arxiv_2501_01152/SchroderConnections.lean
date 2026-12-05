module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Yan, "Lattice paths enumerations
   weighted by ascent lengths", arXiv:2501.01152, https://arxiv.org/abs/2501.01152, DOI:
   https://doi.org/10.1016/j.disc.2025.114783. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01152.CatalanSetup
public import Papers.arxiv_2501_01152.SchroderMain

import Mathlib.RingTheory.PowerSeries.WellKnown
import Papers.arxiv_2501_01152.CatalanMain

/-!
# Generalized Schröder--Catalan Identifications and Erratum 3

This module formalizes the closing remarks of Section 4 of Jun Yan's *Lattice paths enumerations
weighted by ascent lengths* (`arXiv:2501.01152`) under standard Lean axioms, connecting
Corollary `\label{cor:schr}` to $2$-Schröder paths and Section 3's generalized Catalan
enumerations:

- **Erratum 3 (`cor_schr4_twoSchroder_erratum_size_n`,
  `cor_schr4_eq_card_twoSchroder_succ_head`)**: verifies that the size-$n$ claim at line 424
  fails at $n = 0$ ($1 \ne 0$) and $n = 1$ ($4 \ne 1$), and proves the repaired bijection matching
  `schroderWeightedSum 1 (fun ℓ ↦ 1 + 2 * ℓ) n` with the count of $2$-Schröder paths of size
  $n + 1$ beginning with a $(2, 1)$-step for every $n \ge 0$.
- **Section 3 identifications (`schroderWeightedSum_one_add_id_eq_sum_two`,
  `schroderWeightedSum_one_add_two_mul_id_eq_sum_four`,
  `schroder_one_add_id_eq_catalan_one_add_two_mul_id`,
  `schroder_one_add_two_mul_id_eq_catalan_four_mul_id`)**: identifies `\label{cor:schr3}` with
  `\label{cor:cat3}` at $m = 2$ and `\label{cor:schr4}` with `\label{cor:cat2}` at $m = 4$.

## Main declarations

- `Papers.arxiv_2501_01152.cor_schr4_eq_card_twoSchroder_succ_head`: repaired size-$(n + 1)$
  count of $2$-Schröder paths starting with $(2, 1)$.
- `Papers.arxiv_2501_01152.cor_schr4_twoSchroder_erratum_size_n`: compiling counterexample at
  $n = 0$ and $n = 1$ for Erratum 3.
- `Papers.arxiv_2501_01152.schroderWeightedSum_one_add_id_eq_sum_two`,
  `Papers.arxiv_2501_01152.schroderWeightedSum_one_add_two_mul_id_eq_sum_four`,
  `Papers.arxiv_2501_01152.schroder_one_add_id_eq_catalan_one_add_two_mul_id`,
  `Papers.arxiv_2501_01152.schroder_one_add_two_mul_id_eq_catalan_four_mul_id`: closed-form and
  path-sum equalities linking Section 4 and Section 3.

## Source correspondence

- `main.tex`, Section 4 (lines 422, 424):
  `cor_schr4_eq_card_twoSchroder_succ_head`, `cor_schr4_twoSchroder_erratum_size_n`,
  `schroderWeightedSum_one_add_id_eq_sum_two`,
  `schroderWeightedSum_one_add_two_mul_id_eq_sum_four`,
  `schroder_one_add_id_eq_catalan_one_add_two_mul_id`,
  `schroder_one_add_two_mul_id_eq_catalan_four_mul_id`.

## Formalization Notes

- **Erratum 3** (`main.tex`, Section 4, line 424): the text
  claims that at $k = 1$, `\label{cor:schr4}` counts $2$-Schröder paths of size $n$ starting with
  a $(2, 1)$-step, whereas $n = 0$ gives $1 \ne 0$ and $n = 1$ gives $4 \ne 1$
  (`cor_schr4_twoSchroder_erratum_size_n`); the exact match holds at size $n + 1$
  (`cor_schr4_eq_card_twoSchroder_succ_head`).
-/

public section

namespace Papers.arxiv_2501_01152

open Combinatorics Finset
open scoped PowerSeries

/-! ### Erratum 3, $2$-Schröder decomposition, and Section 3 closed-form matches -/

section ConnectionsAndErratum

private lemma inv_one_sub_X_eq_mk_one : (1 - PowerSeries.X : ℂ⟦X⟧)⁻¹ = PowerSeries.mk 1 := by
  rw [← weightSeries_const_one, weightSeries_const_one_eq_mk_one]

private lemma coeff_inv_one_sub_X_pow (B m : ℕ) :
    PowerSeries.coeff m ((1 - PowerSeries.X : ℂ⟦X⟧)⁻¹ ^ (B + 1)) =
      ((Nat.choose (B + m) B : ℕ) : ℂ) := by
  rw [inv_one_sub_X_eq_mk_one, PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_mk]

private lemma subst_one_add_X {y : ℂ⟦X⟧} (hy : PowerSeries.constantCoeff y = 0) :
    PowerSeries.subst y (1 + PowerSeries.X : ℂ⟦X⟧) = 1 + y := by
  have hsub := PowerSeries.HasSubst.of_constantCoeff_zero' hy
  rw [← PowerSeries.coe_substAlgHom hsub, map_add, map_one, PowerSeries.substAlgHom_X]

private lemma subst_inv_one_sub_X {y : ℂ⟦X⟧} (hy : PowerSeries.constantCoeff y = 0) :
    PowerSeries.subst y (1 - PowerSeries.X : ℂ⟦X⟧)⁻¹ = (1 - y)⁻¹ := by
  have hsub := PowerSeries.HasSubst.of_constantCoeff_zero' hy
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp [hy])]
  calc PowerSeries.subst y (1 - PowerSeries.X : ℂ⟦X⟧)⁻¹ * (1 - y)
      = PowerSeries.subst y (1 - PowerSeries.X : ℂ⟦X⟧)⁻¹ *
          PowerSeries.subst y (1 - PowerSeries.X : ℂ⟦X⟧) := by
        rw [← PowerSeries.coe_substAlgHom hsub, map_sub, map_one, PowerSeries.substAlgHom_X]
    _ = PowerSeries.subst y ((1 - PowerSeries.X : ℂ⟦X⟧)⁻¹ * (1 - PowerSeries.X)) :=
        (PowerSeries.subst_mul hsub _ _).symm
    _ = PowerSeries.subst y (1 : ℂ⟦X⟧) := by rw [PowerSeries.inv_mul_cancel _ (by simp)]
    _ = 1 := by simp [← PowerSeries.coe_substAlgHom hsub]

private lemma exists_first_neg_split {T : List (ℤ × ℤ)} {h : ℤ} (hh : 0 ≤ h)
    (hstep : ∀ s ∈ T, -1 ≤ s.2) (hend : (pathEnd (0, h) T).2 < 0) :
    ∃ (A B : List (ℤ × ℤ)) (d : ℤ × ℤ),
      T = A ++ d :: B ∧ d.2 = -1 ∧ (pathEnd (0, h) A).2 = 0 ∧
        ∀ R, R <+: A → 0 ≤ (pathEnd (0, h) R).2 := by
  induction T generalizing h with
  | nil => simp only [pathEnd_nil] at hend; omega
  | cons s ss ih =>
    have hs := hstep s (by simp)
    have hss : ∀ t ∈ ss, -1 ≤ t.2 := fun t ht ↦ hstep t (by simp [ht])
    simp only [pathEnd_cons, zero_add] at hend
    have htr : ∀ L : List (ℤ × ℤ), pathEnd (s.1, h + s.2) L =
        ((pathEnd (0, h + s.2) L).1 + s.1, (pathEnd (0, h + s.2) L).2) := fun L ↦ by
      simpa using pathEnd_translate (0, h + s.2) (s.1, 0) L
    rw [htr] at hend
    by_cases hneg : h + s.2 < 0
    · exact ⟨[], ss, s, rfl, by omega, by simp; omega, fun R hR ↦ by
        rw [List.prefix_nil.mp hR]; simp [hh]⟩
    · obtain ⟨A', B, d, hT, hd, hA', hpref⟩ := ih (by omega) hss hend
      refine ⟨s :: A', B, d, by simp [hT], hd, by simp only [pathEnd_cons, zero_add, htr, hA'],
        fun R hR ↦ ?_⟩
      cases R with
      | nil => simp [hh]
      | cons r rs =>
        have hrs := List.cons_prefix_cons.mp hR
        rw [hrs.1, pathEnd_cons, zero_add, htr]
        exact hpref rs hrs.2

private lemma not_lt_length_of_nonneg_append_cons {A₁ A₂ B₁ B₂ : List (ℤ × ℤ)}
    (hA₂ : IsNonnegLatticePath (schroderStepSet 2) (0, 0) ((pathEnd (0, 0) A₂).1, 0) A₂)
    (hA₁_end : (pathEnd (0, 0) A₁).2 = 0)
    (heq : A₁ ++ ((1 : ℤ), (-1 : ℤ)) :: B₁ = A₂ ++ ((1 : ℤ), (-1 : ℤ)) :: B₂) :
    ¬ A₁.length < A₂.length := by
  intro hlt
  have htake := congrArg (List.take (A₁.length + 1)) heq
  have h1 : (A₁ ++ ((1 : ℤ), (-1 : ℤ)) :: B₁).take (A₁.length + 1) = A₁ ++ [(1, -1)] := by
    rw [List.take_append, List.take_of_length_le (Nat.le_succ _), Nat.add_sub_cancel_left,
      List.take_succ_cons, List.take_zero]
  have h2 : (A₂ ++ ((1 : ℤ), (-1 : ℤ)) :: B₂).take (A₁.length + 1) = A₂.take (A₁.length + 1) :=
    List.take_append_of_le_length (by omega)
  rw [h1, h2] at htake
  have hnn := hA₂.prefix_nonneg (Q := A₁ ++ [(1, -1)]) (by rw [htake]; exact List.take_prefix _ _)
  rw [pathEnd_append, pathEnd_eq_add_pathEnd_zero, hA₁_end] at hnn
  simp at hnn

private lemma twoSchroder_succ_head_card_eq (n : ℕ) :
    ((schroderPathFinset 2 (n + 1)).filter
        (fun P ↦ P.head? = some ((2 : ℤ), (1 : ℤ)))).card =
      ∑ ab ∈ Finset.antidiagonal n,
        (schroderPathFinset 2 ab.1).card * (schroderPathFinset 2 ab.2).card := by
  let D := (Finset.antidiagonal n).sigma fun ab ↦
    schroderPathFinset 2 ab.1 ×ˢ schroderPathFinset 2 ab.2
  rw [show ∑ ab ∈ Finset.antidiagonal n,
      (schroderPathFinset 2 ab.1).card * (schroderPathFinset 2 ab.2).card = D.card by simp [D]]
  symm
  refine Finset.card_bij
    (fun x _ ↦ ((2 : ℤ), (1 : ℤ)) :: (x.2.1 ++ ((1 : ℤ), (-1 : ℤ)) :: x.2.2)) ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨A, B⟩⟩ hx
    simp only [D, Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
      mem_schroderPathFinset_iff] at hx
    rcases hx with ⟨hab, hA, hB⟩
    rw [Finset.mem_filter, mem_schroderPathFinset_iff, isNonnegLatticePath_iff]
    refine ⟨⟨fun s hs ↦ ?_, ?_, fun Q hQ ↦ ?_⟩, rfl⟩
    · rcases List.mem_cons.mp hs with rfl | hs'
      · exact mem_schroderStepSet_iff.mpr (Or.inr (Or.inl rfl))
      · rcases List.mem_append.mp hs' with hsA | hsB
        · exact hA.step_mem hsA
        · rcases List.mem_cons.mp hsB with rfl | hsB'
          · exact mem_schroderStepSet_iff.mpr (Or.inr (Or.inr rfl))
          · exact hB.step_mem hsB'
    · dsimp only
      rw [pathEnd_cons, zero_add, zero_add, pathEnd_append, pathEnd_eq_add_pathEnd_zero (2, 1) A,
        hA.pathEnd_eq, pathEnd_cons, pathEnd_eq_add_pathEnd_zero _ B, hB.pathEnd_eq]
      ext <;> dsimp only <;> push_cast; omega
    · cases Q with
      | nil => simp
      | cons q Q' =>
        dsimp only at hQ
        have hq := List.cons_prefix_cons.mp hQ
        rw [hq.1, pathEnd_cons, zero_add, zero_add]
        obtain ⟨T', hT'⟩ := hq.2
        rcases List.append_eq_append_iff.mp hT' with ⟨c, h1, _⟩ | ⟨c, h1, h2⟩
        · rw [pathEnd_eq_add_pathEnd_zero (2, 1) Q']
          have hnn := hA.prefix_nonneg ⟨c, h1.symm⟩
          dsimp only
          omega
        · rw [h1, pathEnd_append, pathEnd_eq_add_pathEnd_zero (2, 1) A, hA.pathEnd_eq]
          cases c with
          | nil => simp
          | cons b' B'' =>
            have hbc : b' = (1, -1) ∧ B'' <+: B := by
              injection h2 with hb' hB''
              exact ⟨hb'.symm, ⟨T', hB''.symm⟩⟩
            rw [hbc.1, pathEnd_cons, pathEnd_eq_add_pathEnd_zero _ B'']
            simpa using hB.prefix_nonneg hbc.2
  · rintro ⟨⟨a₁, b₁⟩, ⟨A₁, B₁⟩⟩ hx₁ ⟨⟨a₂, b₂⟩, ⟨A₂, B₂⟩⟩ hx₂ heq
    simp only [D, Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
      mem_schroderPathFinset_iff] at hx₁ hx₂
    dsimp only at heq
    injection heq with _ htail
    have hA₁e : (pathEnd (0, 0) A₁).2 = 0 := by rw [hx₁.2.1.pathEnd_eq]
    have hA₂e : (pathEnd (0, 0) A₂).2 = 0 := by rw [hx₂.2.1.pathEnd_eq]
    have hA₁p : IsNonnegLatticePath (schroderStepSet 2) (0, 0) ((pathEnd (0, 0) A₁).1, 0) A₁ := by
      rw [hx₁.2.1.pathEnd_eq]
      exact hx₁.2.1
    have hA₂p : IsNonnegLatticePath (schroderStepSet 2) (0, 0) ((pathEnd (0, 0) A₂).1, 0) A₂ := by
      rw [hx₂.2.1.pathEnd_eq]
      exact hx₂.2.1
    have hlen : A₁.length = A₂.length := Nat.le_antisymm
      (not_lt.mp (not_lt_length_of_nonneg_append_cons hA₁p hA₂e htail.symm))
      (not_lt.mp (not_lt_length_of_nonneg_append_cons hA₂p hA₁e htail))
    have hAB := List.append_inj htail hlen
    injection hAB.2 with _ hB
    have hA : A₁ = A₂ := hAB.1
    have ha : a₁ = a₂ := by
      have hend := congrArg (fun L ↦ (pathEnd (0, 0) L).1) hA
      rw [hx₁.2.1.pathEnd_eq, hx₂.2.1.pathEnd_eq] at hend
      simp only [PNat.val_ofNat] at hend
      omega
    have hb : b₁ = b₂ := by omega
    subst ha hb hA hB
    rfl
  · intro P hP
    rw [Finset.mem_filter, mem_schroderPathFinset_iff] at hP
    obtain ⟨hPpath, hhead⟩ := hP
    cases P with
    | nil => simp at hhead
    | cons s T =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      have hTstep : ∀ t ∈ T, t ∈ schroderStepSet 2 := fun t ht ↦ hPpath.step_mem (by simp [ht])
      have hTend : pathEnd (0, 0) T = (3 * ((n : ℤ) + 1) - 2, -1) := by
        have h := hPpath.pathEnd_eq
        rw [pathEnd_cons, zero_add, zero_add, pathEnd_eq_add_pathEnd_zero (2, 1) T] at h
        simp only [PNat.val_ofNat] at h
        ext <;> [have hc := congrArg Prod.fst h; have hc := congrArg Prod.snd h] <;>
          dsimp only at hc <;> omega
      obtain ⟨A, B, d, hT, hd2, hA0, hApref⟩ := exists_first_neg_split (T := T) (h := 0) le_rfl
        (fun t ht ↦ (schroderStepSet_bounds 2 (hTstep t ht)).2) (by rw [hTend]; norm_num)
      have hd_eq : d = (1, -1) := by
        rcases mem_schroderStepSet_iff.mp (hTstep d (by rw [hT]; simp)) with rfl | rfl | rfl <;>
          first | rfl | (exfalso; norm_num at hd2)
      subst hd_eq
      have hAstep : ∀ t ∈ A, t ∈ schroderStepSet 2 := fun t ht ↦ hTstep t (by rw [hT]; simp [ht])
      obtain ⟨hAdvd, _⟩ := dvd_pathEnd_fst_of_schroder 2 hAstep
      rw [hA0, add_zero] at hAdvd
      obtain ⟨a_int, ha_int⟩ := hAdvd
      have ha_nn : 0 ≤ a_int := by
        have := (dvd_pathEnd_fst_of_schroder 2 hAstep).2
        nlinarith
      let a := a_int.toNat
      have ha_eq : (pathEnd (0, 0) A).1 = ((((2 : ℕ) + 1) * a : ℕ) : ℤ) := by
        rw [ha_int, show a_int = (a : ℤ) from (Int.toNat_of_nonneg ha_nn).symm]
        push_cast
        ring
      have hA_end : pathEnd (0, 0) A = (((((2 : ℕ) + 1) * a : ℕ) : ℤ), 0) := Prod.ext ha_eq hA0
      have hBstep : ∀ t ∈ B, t ∈ schroderStepSet 2 := fun t ht ↦ hTstep t (by rw [hT]; simp [ht])
      have hBnonneg := (dvd_pathEnd_fst_of_schroder 2 hBstep).2
      have hB_end : pathEnd (0, 0) B = (3 * ((n : ℤ) - (a : ℤ)), 0) ∧ a ≤ n := by
        have hsum : pathEnd (0, 0) (A ++ (1, -1) :: B) = (3 * ((n : ℤ) + 1) - 2, -1) := by
          rw [← hT, hTend]
        rw [pathEnd_append, hA_end, pathEnd_cons, pathEnd_eq_add_pathEnd_zero _ B] at hsum
        have h1 := congrArg Prod.fst hsum
        have h2 := congrArg Prod.snd hsum
        dsimp only at h1 h2
        exact ⟨Prod.ext (by omega) (by omega), by omega⟩
      refine ⟨⟨(a, n - a), (A, B)⟩, ?_, by rw [hT]⟩
      simp only [D, Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
        mem_schroderPathFinset_iff, isNonnegLatticePath_iff]
      refine ⟨by omega, ⟨hAstep, hA_end, hApref⟩, hBstep, ?_, fun R hR ↦ ?_⟩
      · rw [hB_end.1]
        ext
        · dsimp only
          push_cast
          omega
        · rfl
      · obtain ⟨B_tail, rfl⟩ := hR
        have hpref : (2, 1) :: (A ++ (1, -1) :: R) <+: (2, 1) :: T :=
          ⟨B_tail, by rw [hT]; simp [List.append_assoc]⟩
        have hnn := hPpath.prefix_nonneg hpref
        rw [pathEnd_cons, zero_add, zero_add, pathEnd_eq_add_pathEnd_zero (2, 1), pathEnd_append,
          hA_end, pathEnd_cons, pathEnd_eq_add_pathEnd_zero _ R] at hnn
        dsimp only at hnn
        omega

/-- Repaired $2$-Schröder bijection for the $f(\ell) = 1 + 2\ell$ weight at `k = 1`: for every
`n : ℕ`, `schroderWeightedSum 1 (fun ℓ ↦ 1 + 2 * ℓ) n` equals the number of $2$-Schröder paths of
size `n + 1` starting with a `(2, 1)`-step. -/
theorem cor_schr4_eq_card_twoSchroder_succ_head (n : ℕ) :
    schroderWeightedSum 1 (fun ℓ ↦ 1 + 2 * (ℓ : ℂ)) n =
      (((schroderPathFinset 2 (n + 1)).filter
        (fun P ↦ P.head? = some ((2 : ℤ), (1 : ℤ)))).card : ℂ) := by
  let S₂ := schroderSeries 2 (fun _ ↦ (1 : ℂ))
  let Q : ℂ⟦X⟧ := PowerSeries.mk fun m ↦
    (((schroderPathFinset 2 (m + 1)).filter
      (fun P ↦ P.head? = some ((2 : ℤ), (1 : ℤ)))).card : ℂ)
  have hQ_eq : Q = S₂ ^ 2 := by
    ext m
    rw [PowerSeries.coeff_mk, twoSchroder_succ_head_card_eq m, Nat.cast_sum, sq,
      PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    rw [Nat.cast_mul, coeff_schroderSeries, coeff_schroderSeries,
      schroderWeightedSum_const_one_eq_card, schroderWeightedSum_const_one_eq_card]
  have hQ_fe : Q = (1 + PowerSeries.X * Q) ^ 2 * (1 - PowerSeries.X * Q)⁻¹ ^ 2 := by
    have hsq : S₂ ^ 2 = ((1 + PowerSeries.X * S₂ ^ 2) * (1 - PowerSeries.X * S₂ ^ 2)⁻¹) ^ 2 := by
      simpa [S₂] using congrArg (· ^ 2) (schroderSeries_const_one_eq 2)
    rw [← hQ_eq, mul_pow] at hsq
    exact hsq
  have hrewrite : ∀ T : ℂ⟦X⟧,
      (1 + PowerSeries.X * T) ^ 2 * (1 - PowerSeries.X * T)⁻¹ ^ 2 =
        PowerSeries.subst (PowerSeries.X * T)
          ((1 + PowerSeries.X : ℂ⟦X⟧) ^ 2 * (1 - PowerSeries.X)⁻¹ ^ 2) := fun T ↦ by
    have hsub := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp :
      PowerSeries.constantCoeff (PowerSeries.X * T) = 0)
    rw [PowerSeries.subst_mul hsub, PowerSeries.subst_pow hsub, PowerSeries.subst_pow hsub,
      subst_one_add_X (by simp), subst_inv_one_sub_X (by simp)]
  have hS₁ : schroderSeries 1 (fun ℓ ↦ 1 + 2 * (ℓ : ℂ)) =
      PowerSeries.subst (PowerSeries.X * schroderSeries 1 (fun ℓ ↦ 1 + 2 * (ℓ : ℂ)))
        ((1 + PowerSeries.X : ℂ⟦X⟧) ^ 2 * (1 - PowerSeries.X)⁻¹ ^ 2) := by
    have h := schroderSeries_one_add_two_mul_id_eq 1
    simp only [PNat.val_ofNat, pow_one] at h
    exact h.trans (hrewrite _)
  have heq := eq_of_eq_subst_X_mul_pow ((1 + PowerSeries.X : ℂ⟦X⟧) ^ 2 * (1 - PowerSeries.X)⁻¹ ^ 2)
    1 (by simpa using hS₁) (by simpa using hQ_fe.trans (hrewrite Q))
  simpa [Q] using congrArg (PowerSeries.coeff n) heq

/-- Boundary counterexample: at `k = 1`, `schroderWeightedSum 1 (fun ℓ ↦ 1 + 2 * ℓ) n` does not
count $2$-Schröder paths of size `n` starting with a `(2, 1)`-step at `n = 0` (`1 ≠ 0`) or
`n = 1` (`4 ≠ 1`). -/
theorem cor_schr4_twoSchroder_erratum_size_n :
    schroderWeightedSum 1 (fun ℓ ↦ 1 + 2 * (ℓ : ℂ)) 0 = 1 ∧
      (((schroderPathFinset 2 0).filter
        (fun P ↦ P.head? = some ((2 : ℤ), (1 : ℤ)))).card : ℂ) = 0 ∧
      schroderWeightedSum 1 (fun ℓ ↦ 1 + 2 * (ℓ : ℂ)) 0 ≠
        (((schroderPathFinset 2 0).filter
          (fun P ↦ P.head? = some ((2 : ℤ), (1 : ℤ)))).card : ℂ) ∧
      schroderWeightedSum 1 (fun ℓ ↦ 1 + 2 * (ℓ : ℂ)) 1 = 4 ∧
      (((schroderPathFinset 2 1).filter
        (fun P ↦ P.head? = some ((2 : ℤ), (1 : ℤ)))).card : ℂ) = 1 ∧
      schroderWeightedSum 1 (fun ℓ ↦ 1 + 2 * (ℓ : ℂ)) 1 ≠
        (((schroderPathFinset 2 1).filter
          (fun P ↦ P.head? = some ((2 : ℤ), (1 : ℤ)))).card : ℂ) := by
  have hL0 : schroderWeightedSum 1 (fun ℓ ↦ 1 + 2 * (ℓ : ℂ)) 0 = 1 :=
    schroderWeightedSum_zero 1 _
  have hR0 : (((schroderPathFinset 2 0).filter
      (fun P ↦ P.head? = some ((2 : ℤ), (1 : ℤ)))).card : ℂ) = 0 := by
    rw [schroderPathFinset_zero]
    simp
  have hL1 : schroderWeightedSum 1 (fun ℓ ↦ 1 + 2 * (ℓ : ℂ)) 1 = 4 := by
    rw [schroderWeightedSum_one_add_two_mul_id, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  have hR1 : (((schroderPathFinset 2 1).filter
      (fun P ↦ P.head? = some ((2 : ℤ), (1 : ℤ)))).card : ℂ) = 1 := by
    rw [← cor_schr4_eq_card_twoSchroder_succ_head 0, hL0]
  refine ⟨hL0, hR0, ?_, hL1, hR1, ?_⟩ <;> [rw [hL0, hR0]; rw [hL1, hR1]] <;> norm_num

/-- Closed-form match between `schroderWeightedSum k (fun ℓ ↦ 1 + ℓ) n` and the $m = 2$,
$f(\ell) = 1 + 2\ell$ Catalan binomial sum:
$$s_n = \frac{1}{kn + 1} \sum_{i=0}^n \binom{kn+1}{i} \binom{(2k+1)n - i + 1}{n - i} (2 - 1)^i.$$ -/
theorem schroderWeightedSum_one_add_id_eq_sum_two (k : ℕ+) (n : ℕ) :
    schroderWeightedSum k (fun ℓ ↦ 1 + (ℓ : ℂ)) n =
      (((k : ℕ) * n + 1 : ℕ) : ℂ)⁻¹ *
        ∑ i ∈ Finset.range (n + 1),
          ((((k : ℕ) * n + 1).choose i : ℕ) : ℂ) *
            ((((2 * (k : ℕ) + 1) * n - i + 1).choose (n - i) : ℕ) : ℂ) * (2 - 1 : ℂ) ^ i := by
  rw [schroderWeightedSum_one_add_id]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (2 - 1 : ℂ) = 1 by norm_num, one_pow, mul_one]

/-- Closed-form match for `1 ≤ n` between `schroderWeightedSum k (fun ℓ ↦ 1 + 2 * ℓ) n` and the
$m = 4$, $f(\ell) = 4\ell$ Catalan binomial sum:
$$s_n = \frac{1}{kn + 1} \sum_{i=1}^n \binom{kn+1}{i} \binom{n + i - 1}{n - i} 4^i.$$ -/
theorem schroderWeightedSum_one_add_two_mul_id_eq_sum_four (k : ℕ+) {n : ℕ} (hn : 1 ≤ n) :
    schroderWeightedSum k (fun ℓ ↦ 1 + 2 * (ℓ : ℂ)) n =
      (((k : ℕ) * n + 1 : ℕ) : ℂ)⁻¹ *
        ∑ i ∈ Finset.Icc 1 n,
          ((((k : ℕ) * n + 1).choose i : ℕ) : ℂ) *
            (((n + i - 1).choose (n - i) : ℕ) : ℂ) * (4 : ℂ) ^ i := by
  rw [schroderWeightedSum_eq, weightSeries_one_add_two_mul_id]
  have hid : (1 + PowerSeries.X : ℂ⟦X⟧) ^ ((k : ℕ) * n + 1) *
      ((1 + PowerSeries.X) * (1 - PowerSeries.X)⁻¹ ^ 2) ^ ((k : ℕ) * n + 1) =
      (1 + PowerSeries.C (4 : ℂ) * PowerSeries.X * (1 - PowerSeries.X)⁻¹ ^ 2) ^
        ((k : ℕ) * n + 1) := by
    have hcancel : (1 - PowerSeries.X : ℂ⟦X⟧) ^ 2 * (1 - PowerSeries.X : ℂ⟦X⟧)⁻¹ ^ 2 = 1 := by
      rw [← mul_pow, PowerSeries.mul_inv_cancel _ (by simp), one_pow]
    have hbase : (1 + PowerSeries.X : ℂ⟦X⟧) ^ 2 * (1 - PowerSeries.X : ℂ⟦X⟧)⁻¹ ^ 2 =
        1 + PowerSeries.C (4 : ℂ) * PowerSeries.X * (1 - PowerSeries.X : ℂ⟦X⟧)⁻¹ ^ 2 := by
      rw [map_ofNat]
      calc (1 + PowerSeries.X : ℂ⟦X⟧) ^ 2 * (1 - PowerSeries.X : ℂ⟦X⟧)⁻¹ ^ 2
          = ((1 - PowerSeries.X) ^ 2 + 4 * PowerSeries.X) * (1 - PowerSeries.X)⁻¹ ^ 2 := by ring
        _ = (1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X)⁻¹ ^ 2 +
              4 * PowerSeries.X * (1 - PowerSeries.X)⁻¹ ^ 2 := by ring
        _ = 1 + 4 * PowerSeries.X * (1 - PowerSeries.X : ℂ⟦X⟧)⁻¹ ^ 2 := by rw [hcancel]
    rw [← mul_pow, ← mul_assoc, ← sq, hbase]
  rw [hid, add_comm 1 _, add_pow, map_sum]
  congr 1
  have hterm : ∀ i : ℕ,
      (PowerSeries.C (4 : ℂ) * PowerSeries.X * (1 - PowerSeries.X : ℂ⟦X⟧)⁻¹ ^ 2) ^ i *
        (1 : ℂ⟦X⟧) ^ ((k : ℕ) * n + 1 - i) * ((((k : ℕ) * n + 1).choose i : ℕ) : ℂ⟦X⟧) =
      PowerSeries.X ^ i * (PowerSeries.C ((((k : ℕ) * n + 1).choose i : ℕ) : ℂ) *
        PowerSeries.C ((4 : ℂ) ^ i) * (1 - PowerSeries.X)⁻¹ ^ (2 * i)) := fun i ↦ by
    rw [one_pow, mul_one, mul_pow, mul_pow, ← pow_mul, ← map_natCast PowerSeries.C,
      ← map_pow PowerSeries.C (4 : ℂ) i]
    ring
  simp_rw [hterm, PowerSeries.coeff_X_pow_mul']
  have hsub : Finset.Icc 1 n ⊆ Finset.range ((k : ℕ) * n + 1 + 1) := fun i hi ↦ by
    rw [Finset.mem_Icc] at hi
    rw [Finset.mem_range]
    have hkn : n ≤ (k : ℕ) * n := Nat.le_mul_of_pos_left n k.pos
    omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [ite_eq_left hi.2, show (2 * i : ℕ) = (2 * i - 1) + 1 by omega, mul_assoc,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_inv_one_sub_X_pow (2 * i - 1) (n - i),
      show 2 * i - 1 + (n - i) = n + i - 1 by omega,
      ← Nat.choose_symm (by omega : 2 * i - 1 ≤ n + i - 1),
      show n + i - 1 - (2 * i - 1) = n - i by omega]
    ring
  · intro i _ hni
    rw [Finset.mem_Icc, not_and, not_le] at hni
    rcases eq_or_ne i 0 with rfl | hi0
    · simp [show n ≠ 0 by omega]
    · rw [ite_eq_right (by have := hni (Nat.one_le_iff_ne_zero.mpr hi0); omega)]

/-- Equality between `(1 + ℓ)`-weighted $k$-Schröder sums and `(1 + 2ℓ)`-weighted $k$-Catalan
sums for every `k : ℕ+` and `n : ℕ`. -/
theorem schroder_one_add_id_eq_catalan_one_add_two_mul_id (k : ℕ+) (n : ℕ) :
    schroderWeightedSum k (fun ℓ ↦ 1 + (ℓ : ℂ)) n =
      catalanWeightedSum k (fun ℓ ↦ 1 + 2 * (ℓ : ℂ)) n := by
  rw [schroderWeightedSum_one_add_id_eq_sum_two, catalanWeightedSum_one_add_mul_id]

/-- Equality between `(1 + 2ℓ)`-weighted $k$-Schröder sums and `(4ℓ)`-weighted $k$-Catalan sums
for every `k : ℕ+` and `n : ℕ`. -/
theorem schroder_one_add_two_mul_id_eq_catalan_four_mul_id (k : ℕ+) (n : ℕ) :
    schroderWeightedSum k (fun ℓ ↦ 1 + 2 * (ℓ : ℂ)) n =
      catalanWeightedSum k (fun ℓ ↦ 4 * (ℓ : ℂ)) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [schroderWeightedSum_one_add_two_mul_id_eq_sum_four k hn,
      catalanWeightedSum_mul_id_of_pos k 4 hn]

end ConnectionsAndErratum

end Papers.arxiv_2501_01152
