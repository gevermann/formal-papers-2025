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

public import PaperLib.Combinatorics.Enumerative.Motzkin
public import Papers.arxiv_2501_01152.MotzkinOddSetup

import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.Ring
import Papers.arxiv_2501_01152.LagrangeFormula

/-!
# Ascent-Weighted Enumeration and Functional Equations for Odd $k$-Motzkin Paths

This module formalizes Section 5.1 (`\label{thm:motzkin}` and `\label{cor:motz}`) of Jun Yan's
*Lattice paths enumerations weighted by ascent lengths* (`arXiv:2501.01152`) under standard Lean
axioms:

- **Weighted enumeration and functional equation**:
  `oddMotzkinWeightedSum_eq`, `pathSeries_eq_subst_oddMotzkinSeries`, and `oddMotzkinSeries_eq`
  establish the explicit summation formula for $m_n$ and the functional equation
  $M(x) = F(x^2 M(x)^k)(1 + x M(x)^{\frac{k + 1}{2}})$ for odd $k \in \mathbb{Z}_+$.
- **Unweighted and $(1 + \ell)$-weighted specializations**: `card_oddMotzkinPathFinset`,
  `oddMotzkinSeries_const_one_eq`,
  `oddMotzkinSeries_const_one_mul_eq`, `card_oddMotzkinPathFinset_one_eq_motzkin`,
  `oddMotzkinWeightedSum_one_add_id`, `oddMotzkinSeries_one_add_id_eq`, and
  `oddMotzkinSeries_one_add_id_mul_eq` specialize to $f(\ell) = 1$ and $f(\ell) = 1 + \ell$, and
  identify the $k = 1$ unweighted count with `Nat.motzkin n`.

## Main declarations

- `Papers.arxiv_2501_01152.oddMotzkinWeightedSum_eq`: explicit ascent-weighted enumeration
  formula for odd $k$-Motzkin paths.
- `Papers.arxiv_2501_01152.pathSeries_eq_subst_oddMotzkinSeries`,
  `Papers.arxiv_2501_01152.oddMotzkinSeries_eq`: rescaled generating-series identity
  $P(x) = M(x^{\frac{k + 1}{2}})$ and functional equation for $M(x)$.
- `Papers.arxiv_2501_01152.card_oddMotzkinPathFinset`,
  `Papers.arxiv_2501_01152.oddMotzkinSeries_const_one_eq`,
  `Papers.arxiv_2501_01152.oddMotzkinSeries_const_one_mul_eq`,
  `Papers.arxiv_2501_01152.card_oddMotzkinPathFinset_one_eq_motzkin`: unweighted enumeration,
  rational functional equations, and canonical `Nat.motzkin` specialization at $k = 1$.
- `Papers.arxiv_2501_01152.oddMotzkinWeightedSum_one_add_id`,
  `Papers.arxiv_2501_01152.oddMotzkinSeries_one_add_id_eq`,
  `Papers.arxiv_2501_01152.oddMotzkinSeries_one_add_id_mul_eq`: $(1 + \ell)$-weighted
  enumeration and functional equations.

## Source correspondence

- `main.tex`, Section 5.1, `\label{thm:motzkin}` (lines 454–472):
  `oddMotzkinWeightedSum_eq`, `pathSeries_eq_subst_oddMotzkinSeries`, `oddMotzkinSeries_eq`.
- `main.tex`, Section 5.1, `\label{cor:motz}` (`\label{cor:motz1}`, lines 475–503):
  `card_oddMotzkinPathFinset`,
  `oddMotzkinSeries_const_one_eq`, `oddMotzkinSeries_const_one_mul_eq`,
  `card_oddMotzkinPathFinset_one_eq_motzkin`, `oddMotzkinWeightedSum_one_add_id`,
  `oddMotzkinSeries_one_add_id_eq`, `oddMotzkinSeries_one_add_id_mul_eq`.

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2501_01152

open Combinatorics Finset
open scoped PowerSeries

/-! ### Weighted enumeration and functional equation -/

section MainOddMotzkin

private lemma oddMotzkin_disjoint_UV (k : ℕ+) :
    Disjoint (stepSetU (fun _ : Fin 1 ↦ 1) (fun _ ↦ (k : ℕ)))
      (stepSetV (fun _ : Fin 1 ↦ 1) (fun _ ↦ ((k : ℕ) - 1) / 2)) := by
  rw [Set.disjoint_left]
  intro s hsU hsV
  obtain ⟨_, rfl⟩ := mem_stepSetU_iff.mp hsU
  obtain ⟨_, h⟩ := mem_stepSetV_iff.mp hsV
  have h2 := congrArg Prod.snd h
  dsimp only at h2
  have hk : 1 ≤ (k : ℕ) := k.pos
  omega

private lemma evalFstOne_single_fin1 (r : ℕ) :
    evalFstOne (bivariateStepSeries (R := ℂ) (fun _ : Fin 1 ↦ 1) (fun _ ↦ r)) =
      PowerSeries.X ^ r := by
  have hinj : Function.Injective (fun _ : Fin 1 ↦ ((1 : ℕ+), r)) :=
    fun _ _ _ ↦ Subsingleton.elim _ _
  ext d
  by_cases hd : d = r
  · subst hd
    rw [coeff_evalFstOne_bivariateStepSeries_eq_one (fun _ ↦ rfl) hinj (j₀ := 0) rfl,
      PowerSeries.coeff_X_pow_self]
  · rw [coeff_evalFstOne_bivariateStepSeries_eq_zero d (fun _ ↦ Ne.symm hd),
      PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h hd]

private lemma coeff_mul_one_add_X_pow_pow {m : ℕ} (hm : 1 ≤ m) (M a : ℕ) :
    PowerSeries.coeff (m * a) ((1 + (PowerSeries.X : ℂ⟦X⟧) ^ m) ^ M) =
      ((M.choose a : ℕ) : ℂ) := by
  rw [add_comm 1 _, add_pow, map_sum]
  have hterm : ∀ j ∈ Finset.range (M + 1),
      PowerSeries.coeff (m * a)
          (((PowerSeries.X : ℂ⟦X⟧) ^ m) ^ j * 1 ^ (M - j) * ((M.choose j : ℕ) : ℂ⟦X⟧)) =
        if j = a then ((M.choose a : ℕ) : ℂ) else 0 := by
    intro j _
    rw [one_pow, mul_one, ← pow_mul, ← map_natCast (PowerSeries.C (R := ℂ)),
      mul_comm ((PowerSeries.X : ℂ⟦X⟧) ^ (m * j)), PowerSeries.coeff_C_mul_X_pow]
    by_cases hj : j = a
    · subst hj; simp
    · have hne : m * a ≠ m * j := fun h ↦ hj (Nat.mul_left_cancel (by omega) h.symm)
      simp [hj, hne]
  rw [Finset.sum_congr rfl hterm]
  by_cases ha : a ∈ Finset.range (M + 1)
  · simp [ha]
  · have hlt : M < a := by rw [Finset.mem_range, not_lt] at ha; omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
    exact Finset.sum_eq_zero fun j hj ↦ ite_eq_right_iff.mpr fun hja ↦ absurd (hja ▸ hj) ha

/-- Explicit weighted enumeration formula for odd `k`-Motzkin paths: when `Odd (k : ℕ)`,
`oddMotzkinWeightedSum k f n` equals the sum over `i ≤ n / 2` of
`((k + 1) / 2 * n - i + 1)⁻¹ * choose ((k + 1) / 2 * n - i + 1) (n - 2 * i) *`
`coeff i (weightSeries f ^ ((k + 1) / 2 * n - i + 1))`. -/
theorem oddMotzkinWeightedSum_eq {k : ℕ+} (hk : Odd (k : ℕ)) (f : ℕ+ → ℂ) (n : ℕ) :
    oddMotzkinWeightedSum k f n =
      ∑ i ∈ Finset.range (n / 2 + 1),
        ((((k : ℕ) + 1) / 2 * n - i + 1 : ℕ) : ℂ)⁻¹ *
          ((((((k : ℕ) + 1) / 2 * n - i + 1).choose (n - 2 * i) : ℕ) : ℂ)) *
          PowerSeries.coeff i (weightSeries f ^ (((k : ℕ) + 1) / 2 * n - i + 1)) := by
  let rU : Fin 1 → ℕ+ := fun _ ↦ 1
  let sU : Fin 1 → ℕ := fun _ ↦ (k : ℕ)
  let rV : Fin 1 → ℕ+ := fun _ ↦ 1
  let sV : Fin 1 → ℕ := fun _ ↦ ((k : ℕ) - 1) / 2
  let rW : Fin 1 → ℕ+ := fun _ ↦ 1
  let m : ℕ := ((k : ℕ) + 1) / 2
  have hm_pos : 1 ≤ m := by have : 1 ≤ (k : ℕ) := k.pos; omega
  have hk_rel : (k : ℕ) + 1 = m * 2 ∧ ((k : ℕ) - 1) / 2 + 1 = m := by
    obtain ⟨r, hr⟩ := hk; dsimp only [m]; omega
  have hmain := weightedPathSum_main_A1 rU sU rV sV rW
    (fun _ _ _ ↦ Subsingleton.elim _ _) (oddMotzkin_disjoint_UV k) (k : ℕ)
    (by ext ⟨a, b⟩; simp [rU, sU, eq_comm]) (fun _ ↦ rfl) (by ext ⟨a, b⟩; simp [rW, eq_comm])
    f (m * n)
  rw [oddMotzkinWeightedSum_eq_weightedPathSum hk f n]
  change weightedPathSum rU sU rV sV rW f (m * n) = _
  rw [hmain]
  have hrange : (m * n) / ((k : ℕ) + 1) = n / 2 := by
    rw [hk_rel.1]
    exact Nat.mul_div_mul_left n 2 hm_pos
  rw [hrange]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hV1 : 1 + PowerSeries.X * evalFstOne (bivariateStepSeries (R := ℂ) rV sV) =
      1 + (PowerSeries.X : ℂ⟦X⟧) ^ m := by
    rw [evalFstOne_single_fin1, ← pow_succ', hk_rel.2]
  have hexp : m * n - ((k : ℕ) + 1) * i = m * (n - 2 * i) := by
    rw [hk_rel.1, mul_assoc m 2 i, ← Nat.mul_sub_left_distrib]
  rw [hV1, hexp, coeff_mul_one_add_X_pow_pow hm_pos]
  dsimp only [m]
  ring

/-- When `Odd (k : ℕ)`, the auxiliary `pathSeries` at `((k + 1) / 2)`-rescaled variable equals
`oddMotzkinSeries k f` composed with `X ^ ((k + 1) / 2)`. -/
theorem pathSeries_eq_subst_oddMotzkinSeries {k : ℕ+} (hk : Odd (k : ℕ)) (f : ℕ+ → ℂ) :
    pathSeries (fun _ : Fin 1 ↦ 1) (fun _ ↦ (k : ℕ))
        (fun _ : Fin 1 ↦ 1) (fun _ ↦ ((k : ℕ) - 1) / 2) (fun _ : Fin 1 ↦ 1) f =
      (oddMotzkinSeries k f).subst ((PowerSeries.X : ℂ⟦X⟧) ^ (((k : ℕ) + 1) / 2)) := by
  let m : ℕ := ((k : ℕ) + 1) / 2
  have hm : m ≠ 0 := by have : 1 ≤ (k : ℕ) := k.pos; omega
  ext x
  rw [coeff_pathSeries, PowerSeries.coeff_subst_X_pow hm, Algebra.algebraMap_self,
    RingHom.id_apply, coeff_oddMotzkinSeries]
  by_cases hdvd : m ∣ x
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdvd h]
    have hmul : ((k : ℕ) + 1) / 2 * (x / m) = x := Nat.mul_div_cancel' hdvd
    conv_lhs => rw [← hmul]
    exact (oddMotzkinWeightedSum_eq_weightedPathSum hk f (x / m)).symm
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdvd]
    have h_empty :
        allowedPathFinset (fun _ : Fin 1 ↦ 1) (fun _ ↦ (k : ℕ))
          (fun _ : Fin 1 ↦ 1) (fun _ ↦ ((k : ℕ) - 1) / 2) (fun _ : Fin 1 ↦ 1) x = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro P hP
      rw [mem_allowedPathFinset_iff, allowedStepSet_oddMotzkin_eq hk] at hP
      exact hdvd ((oddMotzkin_return_dvd_iff hk x).mpr ⟨⟨P, hP⟩⟩)
    rw [weightedPathSum_def, h_empty, Finset.sum_empty]

/-- Functional equation for the odd `k`-Motzkin weighted generating series: when `Odd (k : ℕ)`,
`M(x) = F(x^2 M(x)^k) (1 + x M(x)^((k + 1) / 2))`. -/
theorem oddMotzkinSeries_eq {k : ℕ+} (hk : Odd (k : ℕ)) (f : ℕ+ → ℂ) :
    oddMotzkinSeries k f =
      (weightSeries f).subst (PowerSeries.X ^ 2 * oddMotzkinSeries k f ^ (k : ℕ)) *
        (1 + PowerSeries.X * oddMotzkinSeries k f ^ (((k : ℕ) + 1) / 2)) := by
  let rU : Fin 1 → ℕ+ := fun _ ↦ 1
  let sU : Fin 1 → ℕ := fun _ ↦ (k : ℕ)
  let rV : Fin 1 → ℕ+ := fun _ ↦ 1
  let sV : Fin 1 → ℕ := fun _ ↦ ((k : ℕ) - 1) / 2
  let rW : Fin 1 → ℕ+ := fun _ ↦ 1
  let m : ℕ := ((k : ℕ) + 1) / 2
  have hm : 1 ≤ m := by have : 1 ≤ (k : ℕ) := k.pos; omega
  have hk_rel : (k : ℕ) + 1 = 2 * m ∧ ((k : ℕ) - 1) / 2 + 1 = m := by
    obtain ⟨r, hr⟩ := hk; dsimp only [m]; omega
  let P : ℂ⟦X⟧ := pathSeries rU sU rV sV rW f
  let M : ℂ⟦X⟧ := oddMotzkinSeries k f
  let RHS : ℂ⟦X⟧ := (weightSeries f).subst (PowerSeries.X ^ 2 * M ^ (k : ℕ)) *
    (1 + PowerSeries.X * M ^ m)
  have hP_subst : P = M.subst (PowerSeries.X ^ m) := pathSeries_eq_subst_oddMotzkinSeries hk f
  have hmaster := master_functional_equation rU sU rV sV rW
    (fun _ _ _ ↦ Subsingleton.elim _ _) (fun _ _ _ ↦ Subsingleton.elim _ _)
    (fun _ _ _ ↦ Subsingleton.elim _ _) (oddMotzkin_disjoint_UV k) f
  have hW_eq : univarStepSeries (R := ℂ) rW = PowerSeries.X := by
    rw [univarStepSeries_eq_sum_of_fintype]; simp [rW]
  have hU_eq : bivariateStepSeries (R := ℂ) rU sU =
      PowerSeries.C (PowerSeries.X : ℂ⟦X⟧) * PowerSeries.X ^ (k : ℕ) := by
    rw [bivariateStepSeries_eq_sum_of_fintype]; simp [rU, sU]
  have hV_eq : bivariateStepSeries (R := ℂ) rV sV =
      PowerSeries.C (PowerSeries.X : ℂ⟦X⟧) * PowerSeries.X ^ (((k : ℕ) - 1) / 2) := by
    rw [bivariateStepSeries_eq_sum_of_fintype]; simp [rV, sV]
  have hy0 : PowerSeries.constantCoeff (univarStepSeries (R := ℂ) rW * P) = 0 := by
    simp [map_mul, constantCoeff_univarStepSeries]
  have heU : evalOuter (univarStepSeries (R := ℂ) rW * P) (bivariateStepSeries rU sU) =
      PowerSeries.X ^ (2 * m) * P ^ (k : ℕ) := by
    rw [hU_eq, ← evalOuterHom_apply _ hy0, map_mul, map_pow, evalOuterHom_apply, evalOuter_C,
      evalOuterHom_apply, evalOuter_X _ hy0, hW_eq, mul_pow, ← mul_assoc, ← pow_succ', hk_rel.1]
  have heV : 1 + P * evalOuter (univarStepSeries (R := ℂ) rW * P) (bivariateStepSeries rV sV) =
      1 + PowerSeries.X ^ m * P ^ m := by
    rw [hV_eq, ← evalOuterHom_apply _ hy0, map_mul, map_pow, evalOuterHom_apply, evalOuter_C,
      evalOuterHom_apply, evalOuter_X _ hy0, hW_eq, mul_pow]
    have hexp : P * (PowerSeries.X * (PowerSeries.X ^ (((k : ℕ) - 1) / 2) *
        P ^ (((k : ℕ) - 1) / 2))) = PowerSeries.X ^ m * P ^ m := by
      rw [← hk_rel.2, pow_succ' (PowerSeries.X : ℂ⟦X⟧), pow_succ' P]; ring
    rw [hexp]
  have hP_eq : P = (weightSeries f).subst (PowerSeries.X ^ (2 * m) * P ^ (k : ℕ)) *
      (1 + PowerSeries.X ^ m * P ^ m) := by
    change P = _ at hmaster
    rwa [heU, heV] at hmaster
  have hsubX : PowerSeries.HasSubst ((PowerSeries.X : ℂ⟦X⟧) ^ m) :=
    PowerSeries.HasSubst.X_pow (by omega)
  have hsubU : PowerSeries.HasSubst (PowerSeries.X ^ 2 * M ^ (k : ℕ)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hRHS_subst : RHS.subst ((PowerSeries.X : ℂ⟦X⟧) ^ m) = P := by
    dsimp only [RHS]
    rw [PowerSeries.subst_mul hsubX, PowerSeries.subst_comp_subst_apply hsubU hsubX,
      PowerSeries.subst_mul hsubX, PowerSeries.subst_pow hsubX, PowerSeries.subst_pow hsubX,
      PowerSeries.subst_X hsubX, ← pow_mul, mul_comm m 2, ← hP_subst,
      PowerSeries.subst_add hsubX, ← PowerSeries.coe_substAlgHom hsubX, map_one,
      PowerSeries.coe_substAlgHom, PowerSeries.subst_mul hsubX, PowerSeries.subst_pow hsubX,
      PowerSeries.subst_X hsubX, ← hP_subst]
    exact hP_eq.symm
  have hsubst_eq : M.subst ((PowerSeries.X : ℂ⟦X⟧) ^ m) =
      RHS.subst ((PowerSeries.X : ℂ⟦X⟧) ^ m) :=
    hP_subst.symm.trans hRHS_subst.symm
  ext n
  have hc := congrArg (PowerSeries.coeff (m * n)) hsubst_eq
  rw [PowerSeries.coeff_subst_X_pow (by omega), PowerSeries.coeff_subst_X_pow (by omega),
    Algebra.algebraMap_self, RingHom.id_apply,
    ite_eq_left_iff.mpr (fun h ↦ absurd (dvd_mul_right m n) h),
    ite_eq_left_iff.mpr (fun h ↦ absurd (dvd_mul_right m n) h),
    Nat.mul_div_right n hm] at hc
  exact hc

end MainOddMotzkin

/-! ### Unweighted and `(1 + ℓ)`-weighted specializations -/

section Corollaries

private lemma weightSeries_one_add_id_eq_mk_one_sq :
    weightSeries (fun ℓ : ℕ+ ↦ (1 : ℂ) + ((ℓ : ℕ) : ℂ)) = PowerSeries.mk 1 ^ 2 := by
  rw [weightSeries_one_add_id, ← weightSeries_const_one, weightSeries_const_one_eq_mk_one]

private lemma subst_mk_one_eq_inv {u : ℂ⟦X⟧} (hu : PowerSeries.constantCoeff u = 0) :
    (PowerSeries.mk 1 : ℂ⟦X⟧).subst u = (1 - u)⁻¹ := by
  have hsub := PowerSeries.HasSubst.of_constantCoeff_zero' hu
  have h := congrArg (PowerSeries.substAlgHom hsub) (PowerSeries.mk_one_mul_one_sub_eq_one ℂ)
  simp only [map_mul, map_sub, map_one, PowerSeries.coe_substAlgHom,
    PowerSeries.subst_X hsub] at h
  exact (PowerSeries.eq_inv_iff_mul_eq_one (by simp [hu])).mpr h

/-- Unweighted odd `k`-Motzkin count: when `Odd (k : ℕ)`, the cardinality of
`oddMotzkinPathFinset k n` equals the sum over `i ≤ n / 2` of
`((k + 1) / 2 * n - i + 1)⁻¹ * choose ((k + 1) / 2 * n - i + 1) (n - 2 * i) *`
`choose ((k + 1) / 2 * n) i`. -/
theorem card_oddMotzkinPathFinset {k : ℕ+} (hk : Odd (k : ℕ)) (n : ℕ) :
    ((oddMotzkinPathFinset k n).card : ℂ) =
      ∑ i ∈ Finset.range (n / 2 + 1),
        ((((k : ℕ) + 1) / 2 * n - i + 1 : ℕ) : ℂ)⁻¹ *
          ((((((k : ℕ) + 1) / 2 * n - i + 1).choose (n - 2 * i) : ℕ) : ℂ)) *
          (((((k : ℕ) + 1) / 2 * n).choose i : ℕ) : ℂ) := by
  rw [← oddMotzkinWeightedSum_const_one_eq_card, oddMotzkinWeightedSum_eq hk _ n,
    weightSeries_const_one_eq_mk_one]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hm_pos : 1 ≤ ((k : ℕ) + 1) / 2 := by have : 1 ≤ (k : ℕ) := k.pos; omega
  have himn : i ≤ ((k : ℕ) + 1) / 2 * n :=
    le_trans (by omega : i ≤ n) (Nat.le_mul_of_pos_left n hm_pos)
  rw [PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_mk,
    Nat.sub_add_cancel himn, Nat.choose_symm himn]

/-- Functional equation for the unweighted odd `k`-Motzkin generating series: when
`Odd (k : ℕ)`, `M = (1 + X * M^((k + 1) / 2)) * (1 - X^2 * M^k)⁻¹`. -/
theorem oddMotzkinSeries_const_one_eq {k : ℕ+} (hk : Odd (k : ℕ)) :
    let M := oddMotzkinSeries k (fun _ ↦ 1)
    M = (1 + PowerSeries.X * M ^ (((k : ℕ) + 1) / 2)) *
      (1 - PowerSeries.X ^ 2 * M ^ (k : ℕ))⁻¹ := by
  intro M
  have hM := oddMotzkinSeries_eq hk (fun _ ↦ 1)
  have hu : PowerSeries.constantCoeff (PowerSeries.X ^ 2 * M ^ (k : ℕ)) = 0 := by simp
  rw [weightSeries_const_one_eq_mk_one, subst_mk_one_eq_inv hu, mul_comm] at hM
  exact hM

/-- Cleared-denominator functional equation for the unweighted odd `k`-Motzkin generating series:
when `Odd (k : ℕ)`, `M * (1 - X^2 * M^k) = 1 + X * M^((k + 1) / 2)`. -/
theorem oddMotzkinSeries_const_one_mul_eq {k : ℕ+} (hk : Odd (k : ℕ)) :
    let M := oddMotzkinSeries k (fun _ ↦ 1)
    M * (1 - PowerSeries.X ^ 2 * M ^ (k : ℕ)) =
      1 + PowerSeries.X * M ^ (((k : ℕ) + 1) / 2) := by
  intro M
  have hM := oddMotzkinSeries_const_one_eq hk
  dsimp only [M] at hM ⊢
  have hinv := PowerSeries.inv_mul_cancel
    (1 - PowerSeries.X ^ 2 * oddMotzkinSeries k (fun _ ↦ 1) ^ (k : ℕ)) (by simp)
  nth_rw 1 [hM]
  rw [mul_assoc, hinv, mul_one]

/-- At `k = 1`, the number of odd `1`-Motzkin paths of size `n` equals the `n`-th classical
Motzkin number `Nat.motzkin n`. -/
theorem card_oddMotzkinPathFinset_one_eq_motzkin (n : ℕ) :
    (oddMotzkinPathFinset 1 n).card = Nat.motzkin n := by
  have hM := oddMotzkinSeries_const_one_mul_eq (k := 1) ⟨0, rfl⟩
  dsimp only at hM
  have hk1 : ((1 : ℕ+) : ℕ) = 1 := rfl
  have hk2 : (1 + 1) / 2 = 1 := rfl
  rw [hk1, hk2, pow_one] at hM
  have hquad : PowerSeries.X ^ 2 * oddMotzkinSeries 1 (fun _ ↦ 1) ^ 2 +
      PowerSeries.X * oddMotzkinSeries 1 (fun _ ↦ 1) + 1 =
      oddMotzkinSeries 1 (fun _ ↦ 1) := by
    calc
      PowerSeries.X ^ 2 * oddMotzkinSeries 1 (fun _ ↦ 1) ^ 2 +
          PowerSeries.X * oddMotzkinSeries 1 (fun _ ↦ 1) + 1
        = (1 + PowerSeries.X * oddMotzkinSeries 1 (fun _ ↦ 1)) +
            PowerSeries.X ^ 2 * oddMotzkinSeries 1 (fun _ ↦ 1) ^ 2 := by ring
      _ = oddMotzkinSeries 1 (fun _ ↦ 1) *
            (1 - PowerSeries.X ^ 2 * oddMotzkinSeries 1 (fun _ ↦ 1)) +
            PowerSeries.X ^ 2 * oddMotzkinSeries 1 (fun _ ↦ 1) ^ 2 := by rw [← hM]
      _ = oddMotzkinSeries 1 (fun _ ↦ 1) := by ring
  have hser := PowerSeries.eq_motzkinSeries_iff.mpr hquad
  have hcoeff := congrArg (PowerSeries.coeff n) hser
  rw [coeff_oddMotzkinSeries, oddMotzkinWeightedSum_const_one_eq_card,
    PowerSeries.coeff_motzkinSeries] at hcoeff
  exact Nat.cast_injective hcoeff

/-- `(1 + ℓ)`-weighted odd `k`-Motzkin enumeration formula: when `Odd (k : ℕ)`,
`oddMotzkinWeightedSum k (fun ℓ ↦ 1 + ℓ) n` equals the sum over `i ≤ n / 2` of
`((k + 1) / 2 * n - i + 1)⁻¹ * choose ((k + 1) / 2 * n - i + 1) (n - 2 * i) *`
`choose ((k + 1) * n - i + 1) i`. -/
theorem oddMotzkinWeightedSum_one_add_id {k : ℕ+} (hk : Odd (k : ℕ)) (n : ℕ) :
    oddMotzkinWeightedSum k (fun ℓ : ℕ+ ↦ (1 : ℂ) + ((ℓ : ℕ) : ℂ)) n =
      ∑ i ∈ Finset.range (n / 2 + 1),
        ((((k : ℕ) + 1) / 2 * n - i + 1 : ℕ) : ℂ)⁻¹ *
          ((((((k : ℕ) + 1) / 2 * n - i + 1).choose (n - 2 * i) : ℕ) : ℂ)) *
          (((((k : ℕ) + 1) * n - i + 1).choose i : ℕ) : ℂ) := by
  rw [oddMotzkinWeightedSum_eq hk _ n, weightSeries_one_add_id_eq_mk_one_sq]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hm_pos : 1 ≤ ((k : ℕ) + 1) / 2 := by have : 1 ≤ (k : ℕ) := k.pos; omega
  have hk_rel : 2 * (((k : ℕ) + 1) / 2) = (k : ℕ) + 1 := by obtain ⟨r, hr⟩ := hk; omega
  have h2i_le : 2 * i ≤ ((k : ℕ) + 1) * n := by
    have h1 : 2 * i ≤ n := by omega
    have h2 : n ≤ ((k : ℕ) + 1) * n := Nat.le_mul_of_pos_left n (by omega)
    exact le_trans h1 h2
  have hexp : 2 * (((k : ℕ) + 1) / 2 * n - i + 1) = (((k : ℕ) + 1) * n - 2 * i + 1) + 1 := by
    have hmul : 2 * (((k : ℕ) + 1) / 2 * n) = ((k : ℕ) + 1) * n := by
      rw [← mul_assoc, hk_rel]
    omega
  have hsum : (((k : ℕ) + 1) * n - 2 * i + 1) + i = ((k : ℕ) + 1) * n - i + 1 := by omega
  have hsymm : ((k : ℕ) + 1) * n - 2 * i + 1 = ((k : ℕ) + 1) * n - i + 1 - i := by omega
  rw [← pow_mul, hexp, PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_mk, hsum,
    hsymm, Nat.choose_symm (by omega)]

/-- Functional equation for the `(1 + ℓ)`-weighted odd `k`-Motzkin generating series:
when `Odd (k : ℕ)`, `M = (1 + X * M^((k + 1) / 2)) * (1 - X^2 * M^k)⁻¹ ^ 2`. -/
theorem oddMotzkinSeries_one_add_id_eq {k : ℕ+} (hk : Odd (k : ℕ)) :
    let M := oddMotzkinSeries k (fun ℓ : ℕ+ ↦ (1 : ℂ) + ((ℓ : ℕ) : ℂ))
    M = (1 + PowerSeries.X * M ^ (((k : ℕ) + 1) / 2)) *
      (1 - PowerSeries.X ^ 2 * M ^ (k : ℕ))⁻¹ ^ 2 := by
  intro M
  have hM := oddMotzkinSeries_eq hk (fun ℓ : ℕ+ ↦ (1 : ℂ) + ((ℓ : ℕ) : ℂ))
  have hu : PowerSeries.constantCoeff (PowerSeries.X ^ 2 * M ^ (k : ℕ)) = 0 := by simp
  have hsub := PowerSeries.HasSubst.of_constantCoeff_zero' hu
  rw [weightSeries_one_add_id_eq_mk_one_sq, PowerSeries.subst_pow hsub, subst_mk_one_eq_inv hu,
    mul_comm] at hM
  exact hM

/-- Cleared-denominator functional equation for the `(1 + ℓ)`-weighted odd `k`-Motzkin generating
series: when `Odd (k : ℕ)`, `M * (1 - X^2 * M^k)^2 = 1 + X * M^((k + 1) / 2)`. -/
theorem oddMotzkinSeries_one_add_id_mul_eq {k : ℕ+} (hk : Odd (k : ℕ)) :
    let M := oddMotzkinSeries k (fun ℓ : ℕ+ ↦ (1 : ℂ) + ((ℓ : ℕ) : ℂ))
    M * (1 - PowerSeries.X ^ 2 * M ^ (k : ℕ)) ^ 2 =
      1 + PowerSeries.X * M ^ (((k : ℕ) + 1) / 2) := by
  intro M
  have hM := oddMotzkinSeries_one_add_id_eq hk
  dsimp only [M] at hM ⊢
  have hinv := PowerSeries.inv_mul_cancel
    (1 - PowerSeries.X ^ 2 * oddMotzkinSeries k (fun ℓ : ℕ+ ↦ (1 : ℂ) + ((ℓ : ℕ) : ℂ)) ^ (k : ℕ))
    (by simp)
  nth_rw 1 [hM]
  rw [mul_assoc, ← mul_pow, hinv, one_pow, mul_one]

end Corollaries

end Papers.arxiv_2501_01152
