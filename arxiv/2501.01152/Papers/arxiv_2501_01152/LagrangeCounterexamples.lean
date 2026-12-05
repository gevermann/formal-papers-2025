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

public import Papers.arxiv_2501_01152.LagrangeFormula

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Hypotheses of the Lagrange Summation Formulas

This module proves by explicit counterexamples that the sharp hypotheses added in
`weightedPathSum_main_A1` and `weightedPathSum_main_A2` — `Function.Injective fun j ↦ (rV j, sV j)`
and `Disjoint (stepSetU rU sU) (stepSetV rV sV)` for Part A1, and
`Disjoint (stepSetU rU sU) (stepSetV rV sV)` for Part A2 — are necessary for
Theorem `\label{thm:main}` of Jun Yan's *Lattice paths enumerations weighted by ascent lengths*
(`arXiv:2501.01152`).

## Main declarations

- `Papers.arxiv_2501_01152.main_A1_false_without_disjoint_UV`: failure of `\label{main:1}` when
  `stepSetU rU sU` and `stepSetV rV sV` overlap while all remaining hypotheses hold.
- `Papers.arxiv_2501_01152.main_A1_false_without_stepV_injectivity`: failure of `\label{main:1}`
  when `fun j ↦ (rV j, sV j)` is not injective on `J` while all remaining hypotheses hold.
- `Papers.arxiv_2501_01152.main_A2_false_without_disjoint_UV`: failure of `\label{main:2}` when
  `stepSetU rU sU` and `stepSetV rV sV` overlap while all remaining hypotheses hold.

## Source correspondence

- `main.tex`, Section 2, `\label{thm:main}` (`\label{main:1}`, lines 138–146): necessity
  witnesses for `weightedPathSum_main_A1` and
  `weightedPathSum_main_A2`.

## Formalization Notes

- Theorem `\label{thm:main}` specializes `\label{thm:master}`: Part A1 sums over $J$ in $V(1, x)$
  and requires injectivity of `(rV, sV)` on `J` together with $\mathcal{U} \cap \mathcal{V} =
  \emptyset$, while Part A2 assumes singleton step sets and requires $\mathcal{U} \cap \mathcal{V}
  = \emptyset$.
-/

public section

namespace Papers.arxiv_2501_01152

open Combinatorics Finset
open scoped PowerSeries

section LagrangeCounterexamples

private abbrev ceR1 : Fin 1 → ℕ+ := fun _ ↦ 1
private abbrev ceS0 : Fin 1 → ℕ := fun _ ↦ 0
private abbrev ceF1 : ℕ+ → ℂ := fun _ ↦ 1

private lemma counterexample_lhs_eq_one_of {I J K : Type*}
    (rU : I → ℕ+) (sU : I → ℕ) (rV : J → ℕ+) (sV : J → ℕ) (rW : K → ℕ+)
    (hstep : ∀ s ∈ allowedStepSet rU sU rV sV rW, s.1 = 1)
    (h10 : ((1 : ℤ), (0 : ℤ)) ∈ allowedStepSet rU sU rV sV rW) :
    weightedPathSum rU sU rV sV rW ceF1 1 = 1 := by
  have hP1 : allowedPathFinset rU sU rV sV rW 1 = {[(1, 0)]} := by
    ext Q; rw [Finset.mem_singleton, mem_allowedPathFinset_iff, isNonnegLatticePath_iff]
    constructor
    · intro ⟨hmem, hend, _⟩
      have hsum : ∀ L : List (ℤ × ℤ), (∀ s ∈ L, s ∈ allowedStepSet rU sU rV sV rW) →
          (L.map Prod.fst).sum = (L.length : ℤ) := by
        intro L hL; induction L with
        | nil => simp
        | cons a as ih =>
          have ha := hstep a (hL a (by simp)); have ih' := ih fun t ht ↦ hL t (by simp [ht])
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          rw [ha, ih', add_comm]
      have hlen : Q.length = 1 := by
        have h3 := congrArg Prod.fst hend; rw [pathEnd_eq_sum, zero_add, hsum Q hmem] at h3; omega
      rcases Q with _ | ⟨a, _ | ⟨b, Q'⟩⟩ <;> simp at hlen
      have ha_end := congrArg Prod.snd hend; simp only [pathEnd_singleton, zero_add] at ha_end
      exact List.singleton_inj.mpr (Prod.ext (hstep a (hmem a (by simp))) ha_end)
    · rintro rfl
      refine ⟨fun s hs ↦ by rwa [List.mem_singleton.mp hs], by simp, fun R ⟨T, hT⟩ ↦ ?_⟩
      rcases R with _ | ⟨a, _ | ⟨b, R'⟩⟩
      · simp
      · have ha : a = (1, 0) := by simpa using congrArg List.head? hT
        simp [ha]
      · exfalso; have := congrArg List.length hT; simp at this
  rw [weightedPathSum_const_one_eq_card, hP1, Finset.card_singleton, Nat.cast_one]

private lemma counterexample_lhs_eq_one :
    weightedPathSum ceR1 ceS0 ceR1 ceS0 ceR1 ceF1 1 = 1 :=
  counterexample_lhs_eq_one_of ceR1 ceS0 ceR1 ceS0 ceR1
    (fun s hs ↦ by
      rcases mem_allowedStepSet_iff.mp hs with hsU | hsV | hsW
      · obtain ⟨_, hi⟩ := mem_stepSetU_iff.mp hsU; rw [← hi]; rfl
      · obtain ⟨_, hj⟩ := mem_stepSetV_iff.mp hsV; rw [← hj]; rfl
      · obtain ⟨_, hk⟩ := mem_stepSetW_iff.mp hsW; rw [← hk]; rfl)
    (mem_allowedStepSet_iff.mpr (Or.inl (mem_stepSetU_iff.mpr ⟨0, rfl⟩)))

private lemma evalFstOne_const_zero_fin1 :
    evalFstOne (bivariateStepSeries (R := ℂ) ceR1 ceS0) = 1 := by
  have hinjV : Function.Injective fun j ↦ (ceR1 j, ceS0 j) := fun _ _ _ ↦ Subsingleton.elim _ _
  ext k; cases k with
  | zero =>
    rw [coeff_evalFstOne_bivariateStepSeries_eq_one (fun _ ↦ rfl) hinjV (j₀ := 0) rfl,
      PowerSeries.coeff_one, ite_eq_left (rfl : (0 : ℕ) = 0)]
  | succ k =>
    rw [coeff_evalFstOne_bivariateStepSeries_eq_zero (k + 1) (fun j ↦ by simp [ceS0]),
      PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k)]

private lemma ce_stepSetU : stepSetU ceR1 ceS0 = {((1 : ℤ), (0 : ℤ))} := by
  ext ⟨a, b⟩; simp [ceR1, ceS0, eq_comm]

private lemma ce_stepSetW : stepSetW ceR1 = {((1 : ℤ), -1)} := by
  ext ⟨a, b⟩; simp [ceR1, eq_comm]

private lemma ce_coeff_weightSeries :
    PowerSeries.coeff 1 (weightSeries ceF1 ^ 1) = 1 ∧
      PowerSeries.coeff 0 (weightSeries ceF1 ^ 2) = 1 := by
  refine ⟨by simp [ceF1], ?_⟩
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, constantCoeff_weightSeries, one_pow]

/-- Counterexample showing that the singleton-`U` / singleton-`W` / `rV ≡ 1` summation formula
fails without `Disjoint (stepSetU rU sU) (stepSetV rV sV)`: taking `U = {(1, 0)}`, `V = {(1, 0)}`,
`W = {(1, -1)}`, `f ≡ 1`, and `n = 1` satisfies all remaining hypotheses while
`LHS = 1 ≠ 2 = RHS`. -/
theorem main_A1_false_without_disjoint_UV :
    let rU : Fin 1 → ℕ+ := fun _ ↦ 1; let sU : Fin 1 → ℕ := fun _ ↦ 0
    let rV : Fin 1 → ℕ+ := fun _ ↦ 1; let sV : Fin 1 → ℕ := fun _ ↦ 0
    let rW : Fin 1 → ℕ+ := fun _ ↦ 1; let f : ℕ+ → ℂ := fun _ ↦ 1
    Function.Injective (fun j ↦ (rV j, sV j)) ∧ stepSetU rU sU = {((1 : ℤ), (0 : ℤ))} ∧
      (∀ j, rV j = 1) ∧ stepSetW rW = {((1 : ℤ), -1)} ∧
      weightedPathSum rU sU rV sV rW f 1 ≠ ∑ i ∈ Finset.range (1 / (0 + 1) + 1),
        ((1 - i + 1 : ℕ) : ℂ)⁻¹ * PowerSeries.coeff i (weightSeries f ^ (1 - i + 1)) *
          PowerSeries.coeff (1 - (0 + 1) * i)
            ((1 + PowerSeries.X * evalFstOne (bivariateStepSeries rV sV)) ^ (1 - i + 1)) := by
  refine ⟨fun _ _ _ ↦ Subsingleton.elim _ _, ce_stepSetU, fun _ ↦ rfl, ce_stepSetW, ?_⟩
  change weightedPathSum ceR1 ceS0 ceR1 ceS0 ceR1 ceF1 1 ≠ _
  rw [counterexample_lhs_eq_one, evalFstOne_const_zero_fin1, mul_one]
  have hx1 : PowerSeries.coeff 1 ((1 + PowerSeries.X : ℂ⟦X⟧) ^ 2) = 2 := by
    rw [show (1 + PowerSeries.X : ℂ⟦X⟧) ^ 2 = 1 + 2 * PowerSeries.X + PowerSeries.X ^ 2 by ring]
    simp [PowerSeries.coeff_X_pow]
  have hx0 : PowerSeries.coeff 0 ((1 + PowerSeries.X : ℂ⟦X⟧) ^ 1) = 1 := by simp
  rw [show 1 / (0 + 1) + 1 = 2 by decide, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [ce_coeff_weightSeries.1, ce_coeff_weightSeries.2, hx1, hx0]

/-- Counterexample showing that the singleton-`U` / singleton-`W` / `rV ≡ 1` summation formula
fails without `Function.Injective fun j ↦ (rV j, sV j)`: taking `s = 1`, `U = {(1, 1)}`,
`V = {(1, 0), (1, 0)}` indexed by `Fin 2`, `W = {(1, -1)}`, `f ≡ 1`, and `n = 1` satisfies
disjointness and all step-set hypotheses while `LHS = 1 ≠ 2 = RHS`. -/
theorem main_A1_false_without_stepV_injectivity :
    let rU : Fin 1 → ℕ+ := fun _ ↦ 1; let sU : Fin 1 → ℕ := fun _ ↦ 1
    let rV : Fin 2 → ℕ+ := fun _ ↦ 1; let sV : Fin 2 → ℕ := fun _ ↦ 0
    let rW : Fin 1 → ℕ+ := fun _ ↦ 1; let f : ℕ+ → ℂ := fun _ ↦ 1
    Disjoint (stepSetU rU sU) (stepSetV rV sV) ∧ stepSetU rU sU = {((1 : ℤ), (1 : ℤ))} ∧
      (∀ j, rV j = 1) ∧ stepSetW rW = {((1 : ℤ), -1)} ∧
      weightedPathSum rU sU rV sV rW f 1 ≠ ∑ i ∈ Finset.range (1 / (1 + 1) + 1),
        ((1 - i + 1 : ℕ) : ℂ)⁻¹ * PowerSeries.coeff i (weightSeries f ^ (1 - i + 1)) *
          PowerSeries.coeff (1 - (1 + 1) * i)
            ((1 + PowerSeries.X * evalFstOne (bivariateStepSeries rV sV)) ^ (1 - i + 1)) := by
  let rU : Fin 1 → ℕ+ := fun _ ↦ 1; let sU : Fin 1 → ℕ := fun _ ↦ 1
  let rV : Fin 2 → ℕ+ := fun _ ↦ 1; let sV : Fin 2 → ℕ := fun _ ↦ 0
  let rW : Fin 1 → ℕ+ := fun _ ↦ 1
  have hdisj : Disjoint (stepSetU rU sU) (stepSetV rV sV) := by
    rw [Set.disjoint_left]; intro s hsU hsV
    obtain ⟨i, hi⟩ := mem_stepSetU_iff.mp hsU; obtain ⟨j, hj⟩ := mem_stepSetV_iff.mp hsV
    have := congrArg Prod.snd (hi.trans hj.symm); simp [sU, sV] at this
  have hU : stepSetU rU sU = {((1 : ℤ), (1 : ℤ))} := by ext ⟨a, b⟩; simp [rU, sU, eq_comm]
  refine ⟨hdisj, hU, fun _ ↦ rfl, ce_stepSetW, ?_⟩
  have hLHS : weightedPathSum rU sU rV sV rW ceF1 1 = 1 :=
    counterexample_lhs_eq_one_of rU sU rV sV rW (fun s hs ↦ by
      rcases mem_allowedStepSet_iff.mp hs with hsU | hsV | hsW
      · obtain ⟨_, rfl⟩ := mem_stepSetU_iff.mp hsU; rfl
      · obtain ⟨_, rfl⟩ := mem_stepSetV_iff.mp hsV; rfl
      · obtain ⟨_, rfl⟩ := mem_stepSetW_iff.mp hsW; rfl)
      (mem_allowedStepSet_iff.mpr (Or.inr (Or.inl (mem_stepSetV_iff.mpr ⟨0, rfl⟩))))
  have hV1 : evalFstOne (bivariateStepSeries (R := ℂ) rV sV) = 2 := by
    have hB : bivariateStepSeries (R := ℂ) rV sV =
        PowerSeries.C (PowerSeries.C (2 : ℂ) * (PowerSeries.X : ℂ⟦X⟧)) := by
      rw [bivariateStepSeries_eq_sum_of_fintype, Fin.sum_univ_two]
      simp only [rV, sV, PNat.val_ofNat, pow_one, pow_zero, mul_one]
      rw [← map_add PowerSeries.C]; congr 1
      rw [← two_mul, ← map_ofNat (PowerSeries.C : ℂ →+* ℂ⟦X⟧)]
    ext k; rw [coeff_evalFstOne, hB]
    have h2C : (2 : ℂ⟦X⟧) = PowerSeries.C (2 : ℂ) := (map_ofNat PowerSeries.C 2).symm
    cases k with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_C,
        finsum_eq_single _ 1, h2C]
      · simp [PowerSeries.coeff_C]
      · intro d hd
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_right hd, mul_zero]
    | succ k =>
      rw [PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero k), h2C, PowerSeries.coeff_C,
        ite_eq_right (Nat.succ_ne_zero k)]; simp
  have hx2 : PowerSeries.coeff 1 ((1 + PowerSeries.X * (2 : ℂ⟦X⟧)) ^ 2) = 4 := by
    rw [show (1 + PowerSeries.X * (2 : ℂ⟦X⟧)) ^ 2 =
        1 + PowerSeries.C 4 * PowerSeries.X + PowerSeries.C 4 * PowerSeries.X ^ 2 by
      rw [map_ofNat]; ring]
    simp [PowerSeries.coeff_X_pow]
  change weightedPathSum rU sU rV sV rW ceF1 1 ≠ _
  rw [hLHS, hV1, show 1 / (1 + 1) + 1 = 1 by decide, Finset.sum_range_one]
  norm_num [ce_coeff_weightSeries.2, hx2]

/-- Counterexample showing that the two-step singleton formula fails without
`Disjoint (stepSetU rU sU) (stepSetV rV sV)`: taking `U = {(1, 0)}`, `V = {(1, 0)}`,
`W = {(1, -1)}`, `f ≡ 1`, and `n = 1` satisfies all step-set conditions while
`LHS = 1 ≠ 2 = RHS`. -/
theorem main_A2_false_without_disjoint_UV :
    let rU : Fin 1 → ℕ+ := fun _ ↦ 1; let sU : Fin 1 → ℕ := fun _ ↦ 0
    let rV : Fin 1 → ℕ+ := fun _ ↦ 1; let sV : Fin 1 → ℕ := fun _ ↦ 0
    let rW : Fin 1 → ℕ+ := fun _ ↦ 1; let f : ℕ+ → ℂ := fun _ ↦ 1
    stepSetU rU sU = {(((1 : ℕ+) : ℤ), (0 : ℤ))} ∧
      stepSetV rV sV = {(((1 : ℕ+) : ℤ), (0 : ℤ))} ∧
      stepSetW rW = {(((1 : ℕ+) : ℤ), -1)} ∧
      weightedPathSum rU sU rV sV rW f 1 ≠
        ∑ ij ∈ (Finset.range (1 + 1) ×ˢ Finset.range (1 + 1)).filter
            (fun ij ↦ (((1 : ℕ+) : ℕ) * 0 + ((1 : ℕ+) : ℕ)) * ij.1 +
              (((1 : ℕ+) : ℕ) * 0 + ((1 : ℕ+) : ℕ)) * ij.2 = 1),
          ((0 * ij.1 + (0 + 1) * ij.2 + 1 : ℕ) : ℂ)⁻¹ *
            PowerSeries.coeff ij.1 (weightSeries f ^ (0 * ij.1 + (0 + 1) * ij.2 + 1)) *
            ((Nat.choose (0 * ij.1 + (0 + 1) * ij.2 + 1) ij.2 : ℕ) : ℂ) := by
  refine ⟨by simpa using ce_stepSetU, by simpa [stepSetV_eq_stepSetU] using ce_stepSetU,
    by simpa using ce_stepSetW, ?_⟩
  change weightedPathSum ceR1 ceS0 ceR1 ceS0 ceR1 ceF1 1 ≠ _
  rw [counterexample_lhs_eq_one]
  have hfilt : ((Finset.range (1 + 1) ×ˢ Finset.range (1 + 1)).filter
        (fun ij ↦ (((1 : ℕ+) : ℕ) * 0 + ((1 : ℕ+) : ℕ)) * ij.1 +
          (((1 : ℕ+) : ℕ) * 0 + ((1 : ℕ+) : ℕ)) * ij.2 = 1)) = {(0, 1), (1, 0)} := by decide
  rw [hfilt, Finset.sum_pair (by decide)]
  norm_num [ce_coeff_weightSeries.1, ce_coeff_weightSeries.2]

end LagrangeCounterexamples

end Papers.arxiv_2501_01152
