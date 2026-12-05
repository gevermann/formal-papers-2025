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

public import Mathlib.Combinatorics.Enumerative.Schroder
public import Papers.arxiv_2501_01152.SchroderSetup

import Mathlib.RingTheory.PowerSeries.Schroder
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.Ring
import Papers.arxiv_2501_01152.CatalanMain
import Papers.arxiv_2501_01152.LagrangeFormula

/-!
# Generalized Schröder Enumeration, Linear Weights, and Large-Schröder Bridge

This module formalizes Theorem `\label{thm:schroeder}` and Corollary `\label{cor:schr}` from
Section 4 of Jun Yan's *Lattice paths enumerations weighted by ascent lengths* (`arXiv:2501.01152`)
under standard Lean axioms, together with the $k = 1$ bridge to Mathlib's `Nat.largeSchroder`:

- **Theorem `\label{thm:schroeder}` and uniqueness**: `schroderWeightedSum_eq` proves
  $s_n = \frac{1}{k n + 1} [x^n] (1 + x)^{k n + 1} F(x)^{k n + 1}$, `schroderSeries_eq` proves
  $S(x) = F(x S(x)^k)(1 + x S(x)^k)$, and `eq_schroderSeries_of_eq_subst` establishes uniqueness.
- **Corollary `\label{cor:schr}` and `Nat.largeSchroder` bridge**: `card_schroderPathFinset`,
  `mul_card_schroderPathFinset_nat`, `card_schroderPathFinset_nat`, `schroderSeries_const_one_eq`,
  `schroderSeries_const_one_mul_eq`, `card_schroderPathFinset_one_eq_largeSchroder`,
  `schroderWeightedSum_id`, `schroderSeries_id_eq`, `schroderWeightedSum_one_add_id`,
  `schroderSeries_one_add_id_eq`, `schroderWeightedSum_one_add_two_mul_id`, and
  `schroderSeries_one_add_two_mul_id_eq`.

## Main declarations

- `Papers.arxiv_2501_01152.schroderWeightedSum_eq`,
  `Papers.arxiv_2501_01152.schroderSeries_eq`,
  `Papers.arxiv_2501_01152.eq_schroderSeries_of_eq_subst`: `\label{thm:schroeder}` and power
  series uniqueness.
- `Papers.arxiv_2501_01152.card_schroderPathFinset`,
  `Papers.arxiv_2501_01152.mul_card_schroderPathFinset_nat`,
  `Papers.arxiv_2501_01152.card_schroderPathFinset_nat`,
  `Papers.arxiv_2501_01152.schroderSeries_const_one_eq`,
  `Papers.arxiv_2501_01152.schroderSeries_const_one_mul_eq`,
  `Papers.arxiv_2501_01152.card_schroderPathFinset_one_eq_largeSchroder`: `\label{cor:schr1}`
  and classical $k = 1$ bridge to `Nat.largeSchroder`.
- `Papers.arxiv_2501_01152.schroderWeightedSum_id`,
  `Papers.arxiv_2501_01152.schroderSeries_id_eq`,
  `Papers.arxiv_2501_01152.schroderWeightedSum_one_add_id`,
  `Papers.arxiv_2501_01152.schroderSeries_one_add_id_eq`,
  `Papers.arxiv_2501_01152.schroderWeightedSum_one_add_two_mul_id`,
  `Papers.arxiv_2501_01152.schroderSeries_one_add_two_mul_id_eq`: `\label{cor:schr2}` through
  `\label{cor:schr4}`.

## Source correspondence

- `main.tex`, Section 4, `\label{thm:schroeder}` (lines 346–365)
  and `\label{cor:schr}` (lines 373–418).

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2501_01152

open Combinatorics Finset
open scoped PowerSeries

/-! ### Main weighted enumeration theorem and functional equation -/

section MainSchroder

private abbrev schroderRU' : Fin 1 → ℕ+ := fun _ ↦ 1
private abbrev schroderSU' (k : ℕ+) : Fin 1 → ℕ := fun _ ↦ (k : ℕ)
private abbrev schroderRV' : Fin 1 → ℕ+ := fun _ ↦ 2
private abbrev schroderSV' (k : ℕ+) : Fin 1 → ℕ := fun _ ↦ (k : ℕ) - 1
private abbrev schroderRW' : Fin 1 → ℕ+ := fun _ ↦ 1

private lemma schroder_stepSetU_eq (k : ℕ+) :
    stepSetU schroderRU' (schroderSU' k) = {((1 : ℤ), (k : ℤ))} := by
  ext s
  simp [mem_stepSetU_iff, eq_comm]

private lemma schroder_stepSetV_eq (k : ℕ+) :
    stepSetV schroderRV' (schroderSV' k) = {((2 : ℤ), (k : ℤ) - 1)} := by
  ext ⟨x, y⟩
  have hk1 : 1 ≤ (k : ℕ) := k.pos
  simp only [mem_stepSetV_iff, Set.mem_singleton_iff, PNat.val_ofNat, Nat.cast_ofNat,
    Prod.mk.injEq, schroderRV', schroderSV', exists_const]
  constructor <;> rintro ⟨rfl, h⟩ <;> exact ⟨rfl, by omega⟩

private lemma schroder_stepSetW_eq : stepSetW schroderRW' = {((1 : ℤ), -1)} := by
  ext s
  simp [mem_stepSetW_iff, eq_comm]

private lemma schroder_disjoint_UV (k : ℕ+) :
    Disjoint (stepSetU schroderRU' (schroderSU' k)) (stepSetV schroderRV' (schroderSV' k)) := by
  rw [schroder_stepSetU_eq, schroder_stepSetV_eq, Set.disjoint_singleton]
  intro h
  have h1 := congrArg Prod.fst h
  norm_num at h1

private lemma pathSeries_schroder_eq_subst (k : ℕ+) (f : ℕ+ → ℂ) :
    pathSeries schroderRU' (schroderSU' k) schroderRV' (schroderSV' k) schroderRW' f =
      (schroderSeries k f).subst (PowerSeries.X ^ ((k : ℕ) + 1)) := by
  ext m
  rw [coeff_pathSeries, PowerSeries.coeff_subst_X_pow (Nat.succ_ne_zero (k : ℕ)),
    Algebra.algebraMap_self, RingHom.id_apply]
  split_ifs with hdvd
  · obtain ⟨n, rfl⟩ := hdvd
    rw [Nat.mul_div_cancel_left n (Nat.succ_pos (k : ℕ)), coeff_schroderSeries,
      schroderWeightedSum_eq_weightedPathSum]
  · have hempty : allowedPathFinset schroderRU' (schroderSU' k) schroderRV' (schroderSV' k)
        schroderRW' m = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun P hP ↦ by
      rw [mem_allowedPathFinset_iff, ← schroderStepSet_eq_allowedStepSet] at hP
      have hd := (dvd_pathEnd_fst_of_schroder k hP.1).1
      rw [hP.pathEnd_eq, add_zero] at hd
      exact hdvd (Int.natCast_dvd_natCast.mp hd)
    rw [weightedPathSum_def, hempty, Finset.sum_empty]

/-- Explicit coefficient formula for ascent-weighted $k$-Schröder path sums:
$$s_n = \frac{1}{kn + 1} [x^n] (1 + x)^{kn + 1} F(x)^{kn + 1}.$$ -/
theorem schroderWeightedSum_eq (k : ℕ+) (f : ℕ+ → ℂ) (n : ℕ) :
    schroderWeightedSum k f n =
      (((k : ℕ) * n + 1 : ℕ) : ℂ)⁻¹ *
        PowerSeries.coeff n ((1 + PowerSeries.X) ^ ((k : ℕ) * n + 1) *
          weightSeries f ^ ((k : ℕ) * n + 1)) := by
  rw [schroderWeightedSum_eq_weightedPathSum,
    weightedPathSum_main_A2 schroderRU' (schroderSU' k) schroderRV' (schroderSV' k) schroderRW'
      (schroder_disjoint_UV k) 1 2 1 (k : ℕ) ((k : ℕ) - 1)
      (by simpa using schroder_stepSetU_eq k) (by simpa using schroder_stepSetV_eq k)
      (by simpa using schroder_stepSetW_eq) f (((k : ℕ) + 1) * n)]
  have hk1 : 1 ≤ (k : ℕ) := k.pos
  have hfilt :
      ((Finset.range (((k : ℕ) + 1) * n + 1) ×ˢ Finset.range (((k : ℕ) + 1) * n + 1)).filter
        (fun ij ↦ (((1 : ℕ+) : ℕ) * (k : ℕ) + ((1 : ℕ+) : ℕ)) * ij.1 +
          (((1 : ℕ+) : ℕ) * ((k : ℕ) - 1) + ((2 : ℕ+) : ℕ)) * ij.2 = ((k : ℕ) + 1) * n)) =
        (Finset.antidiagonal n).image Prod.swap := by
    ext ⟨i, j⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range, Finset.mem_image]
    simp only [Finset.mem_antidiagonal, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq,
      PNat.val_ofNat]
    have heq_iff :
        (1 * (k : ℕ) + 1) * i + (1 * ((k : ℕ) - 1) + 2) * j = ((k : ℕ) + 1) * n ↔
          i + j = n := by
      rw [show 1 * (k : ℕ) + 1 = (k : ℕ) + 1 by omega,
        show 1 * ((k : ℕ) - 1) + 2 = (k : ℕ) + 1 by omega, ← mul_add]
      exact ⟨Nat.mul_left_cancel (Nat.succ_pos (k : ℕ)), fun h ↦ by rw [h]⟩
    rw [heq_iff]
    constructor
    · rintro ⟨_, hij⟩
      exact ⟨j, i, add_comm j i ▸ hij, rfl, rfl⟩
    · rintro ⟨a, b, hab, rfl, rfl⟩
      have h1 : b ≤ ((k : ℕ) + 1) * n := le_trans (by omega) (Nat.le_mul_of_pos_left n (by omega))
      have h2 : a ≤ ((k : ℕ) + 1) * n := le_trans (by omega) (Nat.le_mul_of_pos_left n (by omega))
      exact ⟨⟨Nat.lt_succ_of_le h1, Nat.lt_succ_of_le h2⟩, by rw [add_comm, hab]⟩
  rw [hfilt, Finset.sum_image (fun _ _ _ _ h ↦ Prod.swap_injective h), PowerSeries.coeff_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  have hab' : ab.1 + ab.2 = n := Finset.mem_antidiagonal.mp hab
  have hexp : (k : ℕ) * ab.2 + ((k : ℕ) - 1 + 1) * ab.1 + 1 = (k : ℕ) * n + 1 := by
    rw [Nat.sub_add_cancel hk1, ← mul_add, add_comm ab.2 ab.1, hab']
  have h1X : PowerSeries.coeff ab.1 ((1 + PowerSeries.X : ℂ⟦X⟧) ^ ((k : ℕ) * n + 1)) =
      ((((k : ℕ) * n + 1).choose ab.1 : ℕ) : ℂ) := by
    rw [add_comm 1 _, add_pow, map_sum, Finset.sum_eq_single ab.1]
    · simp [PowerSeries.coeff_X_pow]
    · intro c _ hc
      simp [PowerSeries.coeff_X_pow, Ne.symm hc]
    · intro hnot
      have hgt : (k : ℕ) * n + 1 < ab.1 := by rw [Finset.mem_range, not_lt] at hnot; omega
      simp [Nat.choose_eq_zero_of_lt hgt]
  dsimp only [Prod.swap]
  rw [hexp, h1X]
  ring

/-- Functional equation satisfied by the ascent-weighted $k$-Schröder generating function:
$$S(x) = F(x S(x)^k)(1 + x S(x)^k).$$ -/
theorem schroderSeries_eq (k : ℕ+) (f : ℕ+ → ℂ) :
    schroderSeries k f =
      (weightSeries f).subst (PowerSeries.X * schroderSeries k f ^ (k : ℕ)) *
        (1 + PowerSeries.X * schroderSeries k f ^ (k : ℕ)) := by
  let P := pathSeries schroderRU' (schroderSU' k) schroderRV' (schroderSV' k) schroderRW' f
  have hmaster :=
    master_functional_equation schroderRU' (schroderSU' k) schroderRV' (schroderSV' k) schroderRW'
      (fun _ _ _ ↦ Subsingleton.elim _ _) (fun _ _ _ ↦ Subsingleton.elim _ _)
      (fun _ _ _ ↦ Subsingleton.elim _ _) (schroder_disjoint_UV k) f
  have hW : univarStepSeries (R := ℂ) schroderRW' = PowerSeries.X := by
    rw [univarStepSeries_eq_sum_of_fintype]
    simp
  have hy0 : PowerSeries.constantCoeff (univarStepSeries (R := ℂ) schroderRW' * P) = 0 := by
    simp [hW]
  have heval : ∀ (a b : ℕ), evalOuter (univarStepSeries schroderRW' * P)
      (PowerSeries.C (PowerSeries.X ^ a : ℂ⟦X⟧) * PowerSeries.X ^ b) =
      PowerSeries.X ^ a * (PowerSeries.X * P) ^ b := fun a b ↦ by
    rw [← evalOuterHom_apply _ hy0, map_mul, evalOuterHom_apply, evalOuter_C, map_pow,
      evalOuterHom_apply, evalOuter_X _ hy0, hW]
  have hU_eval : evalOuter (univarStepSeries schroderRW' * P)
      (bivariateStepSeries schroderRU' (schroderSU' k)) =
      PowerSeries.X ^ ((k : ℕ) + 1) * P ^ (k : ℕ) := by
    have hU : bivariateStepSeries (R := ℂ) schroderRU' (schroderSU' k) =
        PowerSeries.C (PowerSeries.X ^ 1 : ℂ⟦X⟧) * PowerSeries.X ^ (k : ℕ) := by
      rw [bivariateStepSeries_eq_sum_of_fintype]
      simp
    rw [hU, heval, pow_one, mul_pow, ← mul_assoc, ← pow_succ']
  have hV_eval : P * evalOuter (univarStepSeries schroderRW' * P)
      (bivariateStepSeries schroderRV' (schroderSV' k)) =
      PowerSeries.X ^ ((k : ℕ) + 1) * P ^ (k : ℕ) := by
    have hV : bivariateStepSeries (R := ℂ) schroderRV' (schroderSV' k) =
        PowerSeries.C (PowerSeries.X ^ 2 : ℂ⟦X⟧) * PowerSeries.X ^ ((k : ℕ) - 1) := by
      rw [bivariateStepSeries_eq_sum_of_fintype]
      simp
    have hk1 : 1 ≤ (k : ℕ) := k.pos
    rw [hV, heval, mul_pow]
    calc P * (PowerSeries.X ^ 2 * (PowerSeries.X ^ ((k : ℕ) - 1) * P ^ ((k : ℕ) - 1)))
        = (PowerSeries.X ^ 2 * PowerSeries.X ^ ((k : ℕ) - 1)) * (P * P ^ ((k : ℕ) - 1)) := by ring
      _ = PowerSeries.X ^ ((k : ℕ) + 1) * P ^ (k : ℕ) := by
          rw [← pow_add, ← pow_succ', show 2 + ((k : ℕ) - 1) = (k : ℕ) + 1 by omega,
            Nat.sub_add_cancel hk1]
  rw [hU_eval, hV_eval] at hmaster
  have hP_subst : P = (schroderSeries k f).subst (PowerSeries.X ^ ((k : ℕ) + 1)) :=
    pathSeries_schroder_eq_subst k f
  have hsubX : PowerSeries.HasSubst (PowerSeries.X ^ ((k : ℕ) + 1) : ℂ⟦X⟧) :=
    PowerSeries.HasSubst.X_pow (Nat.succ_ne_zero (k : ℕ))
  let Rhs : ℂ⟦X⟧ := (weightSeries f).subst (PowerSeries.X * schroderSeries k f ^ (k : ℕ)) *
    (1 + PowerSeries.X * schroderSeries k f ^ (k : ℕ))
  have hsubS : PowerSeries.HasSubst (PowerSeries.X * schroderSeries k f ^ (k : ℕ)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hRhs_subst : Rhs.subst (PowerSeries.X ^ ((k : ℕ) + 1) : ℂ⟦X⟧) = P := by
    dsimp only [Rhs]
    rw [PowerSeries.subst_mul hsubX, PowerSeries.subst_comp_subst_apply hsubS hsubX,
      ← PowerSeries.coe_substAlgHom hsubX, map_add, map_one, map_mul, map_pow,
      PowerSeries.substAlgHom_X, PowerSeries.coe_substAlgHom hsubX, ← hP_subst, ← hmaster]
  ext n
  have heq := congrArg (PowerSeries.coeff (((k : ℕ) + 1) * n)) (hRhs_subst.trans hP_subst)
  have hdvd : (k : ℕ).succ ∣ ((k : ℕ) + 1) * n := ⟨n, by rw [Nat.succ_eq_add_one, mul_comm]⟩
  rw [PowerSeries.coeff_subst_X_pow (Nat.succ_ne_zero (k : ℕ)),
    PowerSeries.coeff_subst_X_pow (Nat.succ_ne_zero (k : ℕ)),
    ite_eq_left hdvd, ite_eq_left hdvd,
    show ((k : ℕ) + 1) * n / (k : ℕ).succ = n from
      Nat.mul_div_cancel_left n (Nat.succ_pos (k : ℕ)),
    Algebra.algebraMap_self, RingHom.id_apply] at heq
  exact heq.symm

/-- Uniqueness of formal power series solutions to $Q(x) = F(x Q(x)^k)(1 + x Q(x)^k)$. -/
theorem eq_schroderSeries_of_eq_subst (k : ℕ+) (f : ℕ+ → ℂ) {Q : ℂ⟦X⟧}
    (hQ : Q = (weightSeries f).subst (PowerSeries.X * Q ^ (k : ℕ)) *
      (1 + PowerSeries.X * Q ^ (k : ℕ))) :
    Q = schroderSeries k f := by
  have hrewrite : ∀ S : ℂ⟦X⟧,
      (weightSeries f).subst (PowerSeries.X * S ^ (k : ℕ)) * (1 + PowerSeries.X * S ^ (k : ℕ)) =
        (weightSeries f * (1 + PowerSeries.X)).subst (PowerSeries.X * S ^ (k : ℕ)) := fun S ↦ by
    have hsub : PowerSeries.HasSubst (PowerSeries.X * S ^ (k : ℕ)) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
    rw [PowerSeries.subst_mul hsub, ← PowerSeries.coe_substAlgHom hsub, map_add, map_one,
      PowerSeries.substAlgHom_X]
  exact eq_of_eq_subst_X_mul_pow (weightSeries f * (1 + PowerSeries.X)) (k : ℕ)
    (hQ.trans (hrewrite Q)) ((schroderSeries_eq k f).trans (hrewrite (schroderSeries k f)))

end MainSchroder

/-! ### Explicit weighted specializations -/

section Corollaries

private lemma inv_one_sub_X_eq_mk_one : (1 - PowerSeries.X : ℂ⟦X⟧)⁻¹ = PowerSeries.mk 1 := by
  rw [← weightSeries_const_one, weightSeries_const_one_eq_mk_one]

private lemma coeff_inv_one_sub_X_pow (B m : ℕ) :
    PowerSeries.coeff m ((1 - PowerSeries.X : ℂ⟦X⟧)⁻¹ ^ (B + 1)) =
      ((Nat.choose (B + m) B : ℕ) : ℂ) := by
  rw [inv_one_sub_X_eq_mk_one, PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_mk]

private lemma coeff_one_add_X_pow_mul_inv_one_sub_X_pow (r A B n : ℕ) (hr : 1 ≤ r) :
    PowerSeries.coeff n
        ((1 + PowerSeries.X ^ r : ℂ⟦X⟧) ^ A * (1 - PowerSeries.X : ℂ⟦X⟧)⁻¹ ^ (B + 1)) =
      ∑ i ∈ Finset.range (n / r + 1),
        ((A.choose i : ℕ) : ℂ) * (((B + (n - r * i)).choose (n - r * i) : ℕ) : ℂ) := by
  have hpow : (1 + PowerSeries.X ^ r : ℂ⟦X⟧) ^ A = ∑ i ∈ Finset.range (A + 1),
      PowerSeries.C ((A.choose i : ℕ) : ℂ) * PowerSeries.X ^ (r * i) := by
    rw [add_comm 1 _, add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [one_pow, mul_one, ← pow_mul, ← map_natCast PowerSeries.C]
    ring
  rw [hpow, Finset.sum_mul, map_sum]
  simp_rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  let N := max (A + 1) (n / r + 1)
  have h1 :
      (∑ i ∈ Finset.range (A + 1), ((A.choose i : ℕ) : ℂ) * (if r * i ≤ n then
        PowerSeries.coeff (n - r * i) ((1 - PowerSeries.X : ℂ⟦X⟧)⁻¹ ^ (B + 1)) else 0)) =
      ∑ i ∈ Finset.range N, _ :=
    Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun i _ hiA ↦ by
      have hgt : A < i := by simp only [Finset.mem_range, not_lt] at hiA; omega
      rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_mul]
  rw [h1, ← Finset.sum_subset (Finset.range_mono (le_max_right _ _))]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hle : r * i ≤ n := by
      rw [Finset.mem_range] at hi
      simpa [mul_comm] using (Nat.le_div_iff_mul_le hr).mp (Nat.lt_succ_iff.mp hi)
    rw [ite_eq_left hle, coeff_inv_one_sub_X_pow,
      ← Nat.choose_symm (Nat.le_add_right B (n - r * i)), Nat.add_sub_cancel_left]
  · intro i _ hin
    have hgt : n / r < i := by simp only [Finset.mem_range, not_lt] at hin; omega
    have hnot : ¬ r * i ≤ n := fun hle ↦ by
      have hdiv : i ≤ n / r := (Nat.le_div_iff_mul_le hr).mpr (by simpa [mul_comm] using hle)
      omega
    rw [ite_eq_right hnot, mul_zero]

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

private lemma two_mul_add_one_sub_eq (k : ℕ+) {n r : ℕ} (hr : r ≤ n) :
    2 * (k : ℕ) * n + 1 + (n - r) = (2 * (k : ℕ) + 1) * n - r + 1 := by
  have h1 : (2 * (k : ℕ) + 1) * n = 2 * (k : ℕ) * n + n := by rw [add_mul, one_mul, mul_assoc]
  rw [h1]
  omega

/-- Explicit cardinality formula for $k$-Schröder paths of size `n` in `ℂ`:
$$|\mathcal{S}_n^{(k)}| = \frac{1}{kn + 1} \sum_{i=0}^n \binom{kn+1}{n-i} \binom{kn+i}{i}.$$ -/
theorem card_schroderPathFinset (k : ℕ+) (n : ℕ) :
    ((schroderPathFinset k n).card : ℂ) =
      (((k : ℕ) * n + 1 : ℕ) : ℂ)⁻¹ *
        ∑ i ∈ Finset.range (n + 1),
          ((((k : ℕ) * n + 1).choose (n - i) : ℕ) : ℂ) *
            ((((k : ℕ) * n + i).choose i : ℕ) : ℂ) := by
  rw [← schroderWeightedSum_const_one_eq_card, schroderWeightedSum_eq, weightSeries_const_one,
    show (1 + PowerSeries.X : ℂ⟦X⟧) = 1 + PowerSeries.X ^ 1 by simp,
    coeff_one_add_X_pow_mul_inv_one_sub_X_pow 1 ((k : ℕ) * n + 1) ((k : ℕ) * n) n le_rfl,
    Nat.div_one, ← Finset.sum_range_reflect]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [one_mul, show n + 1 - 1 - i = n - i by omega, Nat.sub_sub_self hi']

/-- Cleared-denominator natural-number cardinality formula for $k$-Schröder paths of size `n`:
$$(kn + 1) |\mathcal{S}_n^{(k)}| = \sum_{i=0}^n \binom{kn+1}{n-i} \binom{kn+i}{i}.$$ -/
theorem mul_card_schroderPathFinset_nat (k : ℕ+) (n : ℕ) :
    ((k : ℕ) * n + 1) * (schroderPathFinset k n).card =
      ∑ i ∈ Finset.range (n + 1),
        ((k : ℕ) * n + 1).choose (n - i) * ((k : ℕ) * n + i).choose i := by
  have hC := congrArg ((((k : ℕ) * n + 1 : ℕ) : ℂ) * ·) (card_schroderPathFinset k n)
  have hne : (((k : ℕ) * n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul] at hC
  exact_mod_cast hC

/-- Natural-number cardinality formula for $k$-Schröder paths of size `n`:
$$|\mathcal{S}_n^{(k)}| = \frac{1}{kn + 1} \sum_{i=0}^n \binom{kn+1}{n-i} \binom{kn+i}{i}.$$ -/
theorem card_schroderPathFinset_nat (k : ℕ+) (n : ℕ) :
    (schroderPathFinset k n).card =
      (∑ i ∈ Finset.range (n + 1),
        ((k : ℕ) * n + 1).choose (n - i) * ((k : ℕ) * n + i).choose i) / ((k : ℕ) * n + 1) := by
  rw [← mul_card_schroderPathFinset_nat, Nat.mul_div_cancel_left _ (Nat.succ_pos _)]

/-- Functional equation for the unweighted $k$-Schröder generating function:
$$S(x) = \frac{1 + x S(x)^k}{1 - x S(x)^k}.$$ -/
theorem schroderSeries_const_one_eq (k : ℕ+) :
    schroderSeries k (fun _ ↦ (1 : ℂ)) =
      (1 + PowerSeries.X * schroderSeries k (fun _ ↦ (1 : ℂ)) ^ (k : ℕ)) *
        (1 - PowerSeries.X * schroderSeries k (fun _ ↦ (1 : ℂ)) ^ (k : ℕ))⁻¹ := by
  have hS := schroderSeries_eq k (fun _ ↦ (1 : ℂ))
  rw [weightSeries_const_one, subst_inv_one_sub_X (by simp)] at hS
  exact hS.trans (mul_comm _ _)

/-- Cleared-denominator functional equation for the unweighted $k$-Schröder generating function:
$$S(x)(1 - x S(x)^k) = 1 + x S(x)^k.$$ -/
theorem schroderSeries_const_one_mul_eq (k : ℕ+) :
    schroderSeries k (fun _ ↦ (1 : ℂ)) *
        (1 - PowerSeries.X * schroderSeries k (fun _ ↦ (1 : ℂ)) ^ (k : ℕ)) =
      1 + PowerSeries.X * schroderSeries k (fun _ ↦ (1 : ℂ)) ^ (k : ℕ) :=
  (PowerSeries.eq_mul_inv_iff_mul_eq (by simp)).mp (schroderSeries_const_one_eq k)

/-- Canonical bridge: at $k = 1$, the number of classical Schröder paths `schroderPathFinset 1 n`
equals Mathlib's `Nat.largeSchroder n`. -/
theorem card_schroderPathFinset_one_eq_largeSchroder (n : ℕ) :
    (schroderPathFinset 1 n).card = Nat.largeSchroder n := by
  let f : ℕ →+* ℂ := Nat.castRingHom ℂ
  let L : ℂ⟦X⟧ := PowerSeries.largeSchroderSeries.map f
  have hL_quad : L = 1 + PowerSeries.X * L + PowerSeries.X * L ^ 2 := by
    have h := by
      open PowerSeries in
      exact congrArg (map f)
        largeSchroderSeries_eq_one_add_X_mul_largeSchroderSeries_add_X_mul_largeSchroderSeries_sq
    simpa [L, map_add, map_one, map_mul, map_pow, PowerSeries.map_X] using h
  have hL_mul : L * (1 - PowerSeries.X * L) = 1 + PowerSeries.X * L := by
    calc L * (1 - PowerSeries.X * L) = L - PowerSeries.X * L ^ 2 := by ring
      _ = (1 + PowerSeries.X * L + PowerSeries.X * L ^ 2) - PowerSeries.X * L ^ 2 := by
        nth_rw 1 [hL_quad]
      _ = 1 + PowerSeries.X * L := by ring
  have hL_inv : L = (1 + PowerSeries.X * L) * (1 - PowerSeries.X * L)⁻¹ :=
    (PowerSeries.eq_mul_inv_iff_mul_eq (by simp)).mpr hL_mul
  have hL_subst : L = (weightSeries (fun _ : ℕ+ ↦ (1 : ℂ))).subst (PowerSeries.X * L ^ 1) *
      (1 + PowerSeries.X * L ^ 1) := by
    rw [pow_one, weightSeries_const_one, subst_inv_one_sub_X (by simp), mul_comm]
    exact hL_inv
  have hL_eq : L = schroderSeries 1 (fun _ ↦ (1 : ℂ)) :=
    eq_schroderSeries_of_eq_subst 1 (fun _ ↦ (1 : ℂ)) hL_subst
  have hc := congrArg (PowerSeries.coeff n) hL_eq
  rw [PowerSeries.coeff_map, PowerSeries.coeff_largeSchroderSeries, coeff_schroderSeries,
    schroderWeightedSum_const_one_eq_card] at hc
  exact Nat.cast_injective hc.symm

/-- Explicit formula for $k$-Schröder paths weighted by the identity $f(\ell) = \ell$:
$$\sum_{S \in \mathcal{S}_n^{(k)}} \prod_{i=1}^{|\mathbf{u}(S)|} \mathbf{u}(S)_i =
\frac{1}{kn + 1} \sum_{i=0}^{\lfloor n/3 \rfloor}
\binom{kn+1}{i} \binom{(2k+1)n - 3i + 1}{n - 3i}.$$ -/
theorem schroderWeightedSum_id (k : ℕ+) (n : ℕ) :
    schroderWeightedSum k (fun ℓ ↦ (ℓ : ℂ)) n =
      (((k : ℕ) * n + 1 : ℕ) : ℂ)⁻¹ *
        ∑ i ∈ Finset.range (n / 3 + 1),
          ((((k : ℕ) * n + 1).choose i : ℕ) : ℂ) *
            ((((2 * (k : ℕ) + 1) * n - 3 * i + 1).choose (n - 3 * i) : ℕ) : ℂ) := by
  set kn := (k : ℕ) * n
  rw [schroderWeightedSum_eq, weightSeries_id,
    show (1 + PowerSeries.X : ℂ⟦X⟧) ^ (kn + 1) *
      ((1 - PowerSeries.X + PowerSeries.X ^ 2) * (1 - PowerSeries.X)⁻¹ ^ 2) ^ (kn + 1) =
      (1 + PowerSeries.X ^ 3) ^ (kn + 1) * (1 - PowerSeries.X)⁻¹ ^ ((2 * kn + 1) + 1) by
      rw [mul_pow, ← mul_assoc, ← mul_pow, show (1 + PowerSeries.X : ℂ⟦X⟧) *
        (1 - PowerSeries.X + PowerSeries.X ^ 2) = 1 + PowerSeries.X ^ 3 by ring, ← pow_mul,
        show 2 * (kn + 1) = (2 * kn + 1) + 1 by ring],
    coeff_one_add_X_pow_mul_inv_one_sub_X_pow 3 (kn + 1) (2 * kn + 1) n (by decide)]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : 3 * i ≤ n := by
    have h := (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mp
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    omega
  rw [show 2 * kn + 1 + (n - 3 * i) = 2 * (k : ℕ) * n + 1 + (n - 3 * i) by rw [mul_assoc],
    two_mul_add_one_sub_eq k hi']

/-- Functional equation for the $f(\ell) = \ell$ weighted $k$-Schröder generating function:
$$S(x) = \frac{1 + x^3 S(x)^{3k}}{(1 - x S(x)^k)^2}.$$ -/
theorem schroderSeries_id_eq (k : ℕ+) :
    schroderSeries k (fun ℓ ↦ (ℓ : ℂ)) =
      (1 + PowerSeries.X ^ 3 * schroderSeries k (fun ℓ ↦ (ℓ : ℂ)) ^ (3 * (k : ℕ))) *
        (1 - PowerSeries.X * schroderSeries k (fun ℓ ↦ (ℓ : ℂ)) ^ (k : ℕ))⁻¹ ^ 2 := by
  let S := schroderSeries k (fun ℓ ↦ (ℓ : ℂ))
  have hS : S = PowerSeries.subst (PowerSeries.X * S ^ (k : ℕ)) (weightSeries fun ℓ ↦ (ℓ : ℂ)) *
      (1 + PowerSeries.X * S ^ (k : ℕ)) := schroderSeries_eq k (fun ℓ ↦ (ℓ : ℂ))
  have hsub := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp :
    PowerSeries.constantCoeff (PowerSeries.X * S ^ (k : ℕ)) = 0)
  rw [weightSeries_id, PowerSeries.subst_mul hsub, PowerSeries.subst_pow hsub,
    subst_inv_one_sub_X (by simp)] at hS
  have h1X : PowerSeries.subst (PowerSeries.X * S ^ (k : ℕ))
      (1 - PowerSeries.X + PowerSeries.X ^ 2 : ℂ⟦X⟧) =
      1 - PowerSeries.X * S ^ (k : ℕ) + (PowerSeries.X * S ^ (k : ℕ)) ^ 2 := by
    rw [← PowerSeries.coe_substAlgHom hsub, map_add, map_sub, map_one, map_pow,
      PowerSeries.substAlgHom_X]
  rw [h1X] at hS
  change S = _
  conv_lhs => rw [hS]
  rw [show ((1 - PowerSeries.X * S ^ (k : ℕ) + (PowerSeries.X * S ^ (k : ℕ)) ^ 2) *
      (1 - PowerSeries.X * S ^ (k : ℕ))⁻¹ ^ 2 * (1 + PowerSeries.X * S ^ (k : ℕ))) =
      (1 + (PowerSeries.X * S ^ (k : ℕ)) ^ 3) * (1 - PowerSeries.X * S ^ (k : ℕ))⁻¹ ^ 2 by ring,
    mul_pow, ← pow_mul, mul_comm (k : ℕ) 3]

/-- Explicit formula for $k$-Schröder paths weighted by $f(\ell) = 1 + \ell$:
$$\sum_{S \in \mathcal{S}_n^{(k)}} \prod_{i=1}^{|\mathbf{u}(S)|} (1 + \mathbf{u}(S)_i) =
\frac{1}{kn + 1} \sum_{i=0}^n \binom{kn+1}{i} \binom{(2k+1)n - i + 1}{n - i}.$$ -/
theorem schroderWeightedSum_one_add_id (k : ℕ+) (n : ℕ) :
    schroderWeightedSum k (fun ℓ ↦ 1 + (ℓ : ℂ)) n =
      (((k : ℕ) * n + 1 : ℕ) : ℂ)⁻¹ *
        ∑ i ∈ Finset.range (n + 1),
          ((((k : ℕ) * n + 1).choose i : ℕ) : ℂ) *
            ((((2 * (k : ℕ) + 1) * n - i + 1).choose (n - i) : ℕ) : ℂ) := by
  set kn := (k : ℕ) * n
  rw [schroderWeightedSum_eq, weightSeries_one_add_id, ← pow_mul,
    show 2 * (kn + 1) = (2 * kn + 1) + 1 by ring,
    show (1 + PowerSeries.X : ℂ⟦X⟧) = 1 + PowerSeries.X ^ 1 by simp,
    coeff_one_add_X_pow_mul_inv_one_sub_X_pow 1 (kn + 1) (2 * kn + 1) n le_rfl, Nat.div_one]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [one_mul, show 2 * kn + 1 + (n - i) = 2 * (k : ℕ) * n + 1 + (n - i) by rw [mul_assoc],
    two_mul_add_one_sub_eq k hi']

/-- Functional equation for the $f(\ell) = 1 + \ell$ weighted $k$-Schröder generating function:
$$S(x) = \frac{1 + x S(x)^k}{(1 - x S(x)^k)^2}.$$ -/
theorem schroderSeries_one_add_id_eq (k : ℕ+) :
    schroderSeries k (fun ℓ ↦ 1 + (ℓ : ℂ)) =
      (1 + PowerSeries.X * schroderSeries k (fun ℓ ↦ 1 + (ℓ : ℂ)) ^ (k : ℕ)) *
        (1 - PowerSeries.X * schroderSeries k (fun ℓ ↦ 1 + (ℓ : ℂ)) ^ (k : ℕ))⁻¹ ^ 2 := by
  let S := schroderSeries k (fun ℓ ↦ 1 + (ℓ : ℂ))
  have hS := schroderSeries_eq k (fun ℓ ↦ 1 + (ℓ : ℂ))
  have hsub := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp :
    PowerSeries.constantCoeff (PowerSeries.X * S ^ (k : ℕ)) = 0)
  rw [weightSeries_one_add_id, PowerSeries.subst_pow hsub, subst_inv_one_sub_X (by simp)] at hS
  exact hS.trans (mul_comm _ _)

/-- Explicit formula for $k$-Schröder paths weighted by $f(\ell) = 1 + 2\ell$:
$$\sum_{S \in \mathcal{S}_n^{(k)}} \prod_{i=1}^{|\mathbf{u}(S)|} (1 + 2\mathbf{u}(S)_i) =
\frac{1}{kn + 1} \sum_{i=0}^n \binom{2kn+2}{i} \binom{(2k+1)n - i + 1}{n - i}.$$ -/
theorem schroderWeightedSum_one_add_two_mul_id (k : ℕ+) (n : ℕ) :
    schroderWeightedSum k (fun ℓ ↦ 1 + 2 * (ℓ : ℂ)) n =
      (((k : ℕ) * n + 1 : ℕ) : ℂ)⁻¹ *
        ∑ i ∈ Finset.range (n + 1),
          (((2 * (k : ℕ) * n + 2).choose i : ℕ) : ℂ) *
            ((((2 * (k : ℕ) + 1) * n - i + 1).choose (n - i) : ℕ) : ℂ) := by
  set kn := (k : ℕ) * n
  rw [schroderWeightedSum_eq, weightSeries_one_add_two_mul_id,
    show (1 + PowerSeries.X : ℂ⟦X⟧) ^ (kn + 1) *
      ((1 + PowerSeries.X) * (1 - PowerSeries.X)⁻¹ ^ 2) ^ (kn + 1) =
      (1 + PowerSeries.X ^ 1) ^ (2 * kn + 2) * (1 - PowerSeries.X)⁻¹ ^ ((2 * kn + 1) + 1) by
      rw [pow_one, mul_pow, ← mul_assoc, ← pow_add, ← pow_mul,
        show (kn + 1) + (kn + 1) = 2 * kn + 2 by ring,
        show 2 * (kn + 1) = (2 * kn + 1) + 1 by ring],
    coeff_one_add_X_pow_mul_inv_one_sub_X_pow 1 (2 * kn + 2) (2 * kn + 1) n le_rfl, Nat.div_one]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [one_mul, show 2 * (k : ℕ) * n = 2 * kn by rw [mul_assoc],
    show 2 * kn + 1 + (n - i) = 2 * (k : ℕ) * n + 1 + (n - i) by rw [mul_assoc],
    two_mul_add_one_sub_eq k hi']

/-- Functional equation for the $f(\ell) = 1 + 2\ell$ weighted $k$-Schröder generating function:
$$S(x) = \frac{(1 + x S(x)^k)^2}{(1 - x S(x)^k)^2}.$$ -/
theorem schroderSeries_one_add_two_mul_id_eq (k : ℕ+) :
    schroderSeries k (fun ℓ ↦ 1 + 2 * (ℓ : ℂ)) =
      (1 + PowerSeries.X * schroderSeries k (fun ℓ ↦ 1 + 2 * (ℓ : ℂ)) ^ (k : ℕ)) ^ 2 *
        (1 - PowerSeries.X * schroderSeries k (fun ℓ ↦ 1 + 2 * (ℓ : ℂ)) ^ (k : ℕ))⁻¹ ^ 2 := by
  let S := schroderSeries k (fun ℓ ↦ 1 + 2 * (ℓ : ℂ))
  have hS : S = PowerSeries.subst (PowerSeries.X * S ^ (k : ℕ))
      (weightSeries fun ℓ ↦ 1 + 2 * (ℓ : ℂ)) * (1 + PowerSeries.X * S ^ (k : ℕ)) :=
    schroderSeries_eq k (fun ℓ ↦ 1 + 2 * (ℓ : ℂ))
  have hsub := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp :
    PowerSeries.constantCoeff (PowerSeries.X * S ^ (k : ℕ)) = 0)
  rw [weightSeries_one_add_two_mul_id, PowerSeries.subst_mul hsub, PowerSeries.subst_pow hsub,
    subst_one_add_X (by simp), subst_inv_one_sub_X (by simp)] at hS
  change S = (1 + PowerSeries.X * S ^ (k : ℕ)) ^ 2 * (1 - PowerSeries.X * S ^ (k : ℕ))⁻¹ ^ 2
  conv_lhs => rw [hS]
  ring

end Corollaries

end Papers.arxiv_2501_01152
