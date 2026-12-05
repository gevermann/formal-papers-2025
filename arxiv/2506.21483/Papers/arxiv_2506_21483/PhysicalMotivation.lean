/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Werner, Jochen Schmid, Lorenz T.
   Biegler, Michael Bortz, "An equation-based batch distillation simulation to evaluate the
   effect of multiplicities in thermodynamic activity coefficients", arXiv:2506.21483v1,
   https://arxiv.org/abs/2506.21483v1, DOI: https://doi.org/10.1016/j.fluid.2025.114465. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Papers.arxiv_2506_21483.Equations
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Physics-Based Vapor-Holdup Motivation for the Perturbed DAE System

Formalization of Appendix A.4 (`app:physical-motivation`) of `arXiv:2506.21483v1`, deriving the
vapor-holdup perturbation fraction `β`, establishing the physical bound `β ∈ [0, 1 / 1000]`,
proving exact stage-wise and summed algebraic comparisons between the vapor-holdup component
balances `(1400)-(1402)` and the perturbed system `(454)-(458)` / `(480)-(484)`, and exhibiting a
physical-regime counterexample showing the stage `j ≥ 2` discrepancy.

## Main declarations

* `Papers.arxiv_2506_21483.vaporHoldupBeta`,
  `Papers.arxiv_2506_21483.vaporHoldupBeta_def`,
  `Papers.arxiv_2506_21483.vaporHoldupBeta_eq_nv_div`: vapor-holdup composition perturbation
  fraction `β = ν / ((ρ_l / ρ_v)(1 - ν) + ν)` (`eq:beta`).
* `Papers.arxiv_2506_21483.vaporHoldupBeta_le_one_div_thousand`,
  `Papers.arxiv_2506_21483.vaporHoldupBeta_mem_Icc`: physical regime bound `β ∈ [0, 1 / 1000]`
  when `ρ_l / ρ_v ≥ 1000` and `ν ∈ [0, 1 / 2]`.
* `Papers.arxiv_2506_21483.vaporHoldup_totalComp_eq`,
  `Papers.arxiv_2506_21483.sum_vaporHoldupDelta_eq_zero`: total stage composition expansion
  `z_i^j = x_i^j + β (y_i^j - x_i^j)` (`eq:z-small-perturbation-of-x`, `(1413)`) and vanishing sum
  of the vapor-holdup perturbations `δ_i^j = β (y_i^j - x_i^j)`.
* `Papers.arxiv_2506_21483.compNumVal_eq_vaporHoldup_sub`,
  `Papers.arxiv_2506_21483.sum_compNumVal_eq_vaporHoldup_sub`,
  `Papers.arxiv_2506_21483.sum_compNumVal_eq_vaporHoldup_sub_of_sum_delta_eq_zero`: exact
  component-wise and summed comparisons between `(n^j (x_i^j + δ_i^j))' = origCompVal` and
  `compNumVal`.
* `Papers.arxiv_2506_21483.vaporHoldup_stage_discrepancy_disproof`: physical-regime stage `j ≥ 2`
  discrepancy witness.

## Source correspondence

* `paper.tex` (`arXiv:2506.21483v1`): Section 2.3.1
  (`eq:comp-mole,x-sum-differentiation-perturbed`, `eq:aux-alg-eq,x-sum-differentiation-perturbed`,
  `(454)-(485)`) and Appendix A.4 (`app:physical-motivation`, `(1398)-(1416)`).

## Formalization notes

* `app:physical-motivation` (`(1416)`): substituting time-independent `z_i^j = x_i^j + δ_i^j` into
  `(1400)-(1402)` yields `compNumVal` identically on stage `j = 1` (`j.val = 0`), whereas on
  stages `j ≥ 2` (`0 < j.val`) it produces `compNumVal + L^{j-1} δ_i^j`
  (`compNumVal_eq_vaporHoldup_sub`, `vaporHoldup_stage_discrepancy_disproof`). Summing over
  components `i : Fin C` yields `(∑ i, compNumVal) + L^{j-1} ∑ i, δ_i^j`
  (`sum_compNumVal_eq_vaporHoldup_sub`), so the discrepancy vanishes upon summation whenever
  `∑ i, δ_i^j = 0`, matching `(480)-(484)` for `(1413)` when `∑ y^j = ∑ x^j = 1`
  (`sum_compNumVal_eq_vaporHoldup_sub_of_sum_delta_eq_zero`).
-/

public section

namespace Papers.arxiv_2506_21483

open BigOperators

/-! ### 1. Vapor-Holdup Perturbation Fraction (`eq:beta`) -/

section VaporHoldupFraction

/-- Vapor-holdup composition perturbation fraction `β = ν / ((ρ_l / ρ_v)(1 - ν) + ν)`
(`eq:beta`, `app:physical-motivation`). -/
@[expose] noncomputable def vaporHoldupBeta (rhoL rhoV nu : ℝ) : ℝ :=
  nu / ((rhoL / rhoV) * (1 - nu) + nu)

lemma vaporHoldupBeta_def (rhoL rhoV nu : ℝ) :
    vaporHoldupBeta rhoL rhoV nu = nu / ((rhoL / rhoV) * (1 - nu) + nu) := rfl

/-- Exact equality `n_v / (n_l + n_v) = vaporHoldupBeta ρ_l ρ_v ν` when
`n_l = vol · ρ_l · (1 - ν)` and `n_v = vol · ρ_v · ν` with `vol > 0` and `ρ_v > 0`. -/
theorem vaporHoldupBeta_eq_nv_div {vol rhoL rhoV nu : ℝ}
    (hvol : 0 < vol) (hrhoV : 0 < rhoV) :
    (vol * rhoV * nu) / (vol * rhoL * (1 - nu) + vol * rhoV * nu) =
      vaporHoldupBeta rhoL rhoV nu := by
  rw [vaporHoldupBeta_def]
  have hne : vol ≠ 0 := hvol.ne'
  have hrne : rhoV ≠ 0 := hrhoV.ne'
  field_simp

/-- Physical regime upper bound `β ≤ 1 / 1000` (`app:physical-motivation`) whenever
`ρ_l / ρ_v ≥ 1000` and `ν ≤ 1 / 2`. -/
theorem vaporHoldupBeta_le_one_div_thousand {rhoL rhoV nu : ℝ}
    (hmu : 1000 ≤ rhoL / rhoV) (hnuHalf : nu ≤ 1 / 2) :
    vaporHoldupBeta rhoL rhoV nu ≤ 1 / 1000 := by
  rw [vaporHoldupBeta_def]
  have h1nu : 1 / 2 ≤ 1 - nu := by linarith
  have hden : 0 < (rhoL / rhoV) * (1 - nu) + nu := by nlinarith
  rw [div_le_iff₀ hden]
  have hprod : 1000 * (1 / 2) ≤ (rhoL / rhoV) * (1 - nu) := by nlinarith
  linarith

/-- Physical regime interval bound `β ∈ [0, 1 / 1000]` whenever `ρ_l / ρ_v ≥ 1000` and
`ν ∈ [0, 1 / 2]`. -/
theorem vaporHoldupBeta_mem_Icc {rhoL rhoV nu : ℝ}
    (hmu : 1000 ≤ rhoL / rhoV) (hnu0 : 0 ≤ nu) (hnuHalf : nu ≤ 1 / 2) :
    vaporHoldupBeta rhoL rhoV nu ∈ Set.Icc 0 (1 / 1000) := by
  refine ⟨?_, vaporHoldupBeta_le_one_div_thousand hmu hnuHalf⟩
  rw [vaporHoldupBeta_def]
  have h1nu : 1 / 2 ≤ 1 - nu := by linarith
  have hden : 0 < (rhoL / rhoV) * (1 - nu) + nu := by nlinarith
  exact div_nonneg hnu0 hden.le

/-- Total stage composition formula `z_i^j = (n_l^j x_i^j + n_v^j y_i^j) / (n_l^j + n_v^j) =
x_i^j + β (y_i^j - x_i^j)` (`eq:z-small-perturbation-of-x`, `app:physical-motivation`). -/
theorem vaporHoldup_totalComp_eq {vol rhoL rhoV nu x y : ℝ}
    (hvol : 0 < vol) (hrhoV : 0 < rhoV)
    (hden : (rhoL / rhoV) * (1 - nu) + nu ≠ 0) :
    (vol * rhoL * (1 - nu) * x + vol * rhoV * nu * y) /
        (vol * rhoL * (1 - nu) + vol * rhoV * nu) =
      x + vaporHoldupBeta rhoL rhoV nu * (y - x) := by
  rw [vaporHoldupBeta_def]
  have hne : vol ≠ 0 := hvol.ne'
  have hrne : rhoV ≠ 0 := hrhoV.ne'
  have heq : vol * rhoL * (1 - nu) + vol * rhoV * nu =
      vol * rhoV * ((rhoL / rhoV) * (1 - nu) + nu) := by
    field_simp
  have hden' : vol * rhoL * (1 - nu) + vol * rhoV * nu ≠ 0 :=
    heq ▸ mul_ne_zero (mul_ne_zero hne hrne) hden
  rw [div_eq_iff hden', add_mul, heq]
  have hcancel : nu / ((rhoL / rhoV) * (1 - nu) + nu) * (y - x) *
      (vol * rhoV * ((rhoL / rhoV) * (1 - nu) + nu)) =
      nu * (y - x) * (vol * rhoV) := calc
    _ = (nu / ((rhoL / rhoV) * (1 - nu) + nu) * ((rhoL / rhoV) * (1 - nu) + nu)) *
          ((y - x) * (vol * rhoV)) := by ring
    _ = nu * ((y - x) * (vol * rhoV)) := by rw [div_mul_cancel₀ _ hden]
    _ = nu * (y - x) * (vol * rhoV) := by ring
  rw [hcancel, ← heq]
  ring

/-- When `∑_i x_i = 1` and `∑_i y_i = 1`, the vapor-holdup perturbation `δ_i = β (y_i - x_i)`
sums to `0` (`(1413)`). -/
theorem sum_vaporHoldupDelta_eq_zero {C : ℕ} (beta : ℝ) (x y : Fin C → ℝ)
    (hx : (∑ i : Fin C, x i) = 1) (hy : (∑ i : Fin C, y i) = 1) :
    (∑ i : Fin C, beta * (y i - x i)) = 0 := by
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, hx, hy, sub_self, mul_zero]

end VaporHoldupFraction

/-! ### 2. Comparison of `(1400)-(1402)` and `(454)-(458)` / `(480)-(484)` -/

section BalanceComparison

/-- Exact algebraic comparison between `(n^j (x_i^j + δ_i^j))' = origCompVal`
(`eq:comp-mole,vapor-holdup`) and `compNumVal` (`eq:comp-mole,x-sum-differentiation-perturbed`):
they agree on stage `j = 0`, while on every stage `j ≥ 1` (`j ∈ {2, ..., S}`) the left-hand
balance yields `compNumVal + L^{j-1} δ_i^j`. -/
theorem compNumVal_eq_vaporHoldup_sub {S C : ℕ} (hS : 2 ≤ S) (eps : ℝ)
    (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ) (x y δ : Fin S → Fin C → ℝ)
    (j : Fin S) (i : Fin C) :
    origCompVal eps L V x y j i - totMoleVal eps L V j * (x j i + δ j i) =
      compNumVal eps L V x y δ j i +
        if hj0 : 0 < j.val then L ⟨j.val - 1, by have := j.isLt; omega⟩ * δ j i else 0 := by
  rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
  · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
    rw [hj, origCompVal_pot hS, totMoleVal_pot hS, compNumVal_pot hS]
    simp only [lt_irrefl, ↓reduceDIte, add_zero]
    ring
  · by_cases hjS : j.val + 1 < S
    · rw [origCompVal_mid hjpos hjS, totMoleVal_mid hjpos hjS, compNumVal_mid hjpos hjS]
      simp only [hjpos, ↓reduceDIte]
      ring
    · have hj : j = ⟨S - 1, by omega⟩ := by
        apply Fin.ext
        dsimp only [Fin.val_mk]
        have hlt := j.isLt
        omega
      rw [hj, origCompVal_head hS, totMoleVal_head hS, compNumVal_head hS]
      have hpos' : 0 < (⟨S - 1, by omega⟩ : Fin S).val := by dsimp only; omega
      have hidx : (⟨(⟨S - 1, by omega⟩ : Fin S).val - 1, by omega⟩ : Fin (S - 1)) =
          ⟨S - 2, by omega⟩ := by
        apply Fin.ext
        dsimp only [Fin.val_mk]
        omega
      simp only [hpos', ↓reduceDIte, hidx]
      ring

/-- Summed comparison over components `i : Fin C` between `(1400)-(1402)` and `(480)-(484)`:
summing `origCompVal - totMoleVal * (x + δ)` equals `(∑ i, compNumVal) + L^{j-1} ∑ i, δ_i^j` on
stages `j ≥ 2` (`0 < j.val`). -/
theorem sum_compNumVal_eq_vaporHoldup_sub {S C : ℕ} (hS : 2 ≤ S) (eps : ℝ)
    (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ) (x y δ : Fin S → Fin C → ℝ)
    (j : Fin S) :
    (∑ i : Fin C, (origCompVal eps L V x y j i - totMoleVal eps L V j * (x j i + δ j i))) =
      (∑ i : Fin C, compNumVal eps L V x y δ j i) +
        if hj0 : 0 < j.val then L ⟨j.val - 1, by have := j.isLt; omega⟩ * ∑ i : Fin C, δ j i
        else 0 := by
  simp_rw [compNumVal_eq_vaporHoldup_sub hS eps L V x y δ j, Finset.sum_add_distrib]
  split_ifs with hj0
  · rw [Finset.mul_sum]
  · simp

/-- When `∑ i, δ_i^j = 0` (as in `(1413)` with `∑ y^j = ∑ x^j = 1`), the stage-`j ≥ 2` discrepancy
vanishes under summation over `i : Fin C`, matching `(480)-(484)`. -/
theorem sum_compNumVal_eq_vaporHoldup_sub_of_sum_delta_eq_zero {S C : ℕ} (hS : 2 ≤ S)
    (eps : ℝ) (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ) (x y δ : Fin S → Fin C → ℝ)
    (j : Fin S) (hdelta : (∑ i : Fin C, δ j i) = 0) :
    (∑ i : Fin C, (origCompVal eps L V x y j i - totMoleVal eps L V j * (x j i + δ j i))) =
      ∑ i : Fin C, compNumVal eps L V x y δ j i := by
  rw [sum_compNumVal_eq_vaporHoldup_sub hS eps L V x y δ j, hdelta]
  split_ifs <;> simp

/-- Stage `j ≥ 2` discrepancy witness (`app:physical-motivation`, `(1400)-(1402)` vs.
`(454)-(458)` / `(1413)`): substituting time-independent `z_i^j = x_i^j + δ_i^j` with
`δ_i^j = β (y_i^j - x_i^j)` (`∑_i δ_i^j = 0`, `|δ_i^j| ≤ 1 / 1000`) into `(1400)-(1402)` differs
from `(458)` on stage `j = 2` (`⟨1, _⟩`), even in the interior physical regime `ρ_v > 0`,
`ρ_l / ρ_v ≥ 1000`, `ν ∈ (0, 1 / 2)`, `ε ∈ (0, 1)`, `L > 0`, `V > 0`, and `x^j ≠ y^j` strictly
positive in `Convexity.StdSimplex`. -/
theorem vaporHoldup_stage_discrepancy_disproof :
    ∃ (rhoL rhoV nu eps : ℝ) (L : Fin 1 → ℝ) (V : Fin 2 → ℝ) (x y δ : Fin 2 → Fin 2 → ℝ),
      0 < rhoV ∧ 1000 ≤ rhoL / rhoV ∧ nu ∈ Set.Ioo 0 (1 / 2) ∧
      eps ∈ Set.Ioo 0 1 ∧
      (∀ j, 0 < L j) ∧
      (∀ j, 0 < V j) ∧
      (∀ j, x j ∈ Set.range
        (fun w : Convexity.StdSimplex ℝ (Fin 2) ↦ (w.weights : Fin 2 → ℝ))) ∧
      (∀ j, y j ∈ Set.range
        (fun w : Convexity.StdSimplex ℝ (Fin 2) ↦ (w.weights : Fin 2 → ℝ))) ∧
      (∀ j i, 0 < x j i ∧ 0 < y j i) ∧
      (∀ j, x j ≠ y j) ∧
      (∀ j i, δ j i = vaporHoldupBeta rhoL rhoV nu * (y j i - x j i)) ∧
      (∀ j, (∑ i : Fin 2, δ j i) = 0) ∧
      (∀ j i, |δ j i| ≤ 1 / 1000) ∧
      origCompVal eps L V x y ⟨1, by decide⟩ ⟨0, by decide⟩ -
        totMoleVal eps L V ⟨1, by decide⟩ *
          (x ⟨1, by decide⟩ ⟨0, by decide⟩ + δ ⟨1, by decide⟩ ⟨0, by decide⟩) ≠
      compNumVal eps L V x y δ ⟨1, by decide⟩ ⟨0, by decide⟩ := by
  let rhoL : ℝ := 1000
  let rhoV : ℝ := 1
  let nu : ℝ := 1 / 4
  let eps : ℝ := 1 / 2
  let L : Fin 1 → ℝ := fun _ ↦ 1
  let V : Fin 2 → ℝ := fun _ ↦ 1
  let x : Fin 2 → Fin 2 → ℝ := fun _ i ↦ if i.val = 0 then 1 / 4 else 3 / 4
  let y : Fin 2 → Fin 2 → ℝ := fun _ i ↦ if i.val = 0 then 3 / 4 else 1 / 4
  let δ : Fin 2 → Fin 2 → ℝ := fun j i ↦ vaporHoldupBeta rhoL rhoV nu * (y j i - x j i)
  have hxsum : ∀ j, (∑ i : Fin 2, x j i) = 1 := by
    intro _
    rw [Fin.sum_univ_two]
    norm_num [x]
  have hysum : ∀ j, (∑ i : Fin 2, y j i) = 1 := by
    intro _
    rw [Fin.sum_univ_two]
    norm_num [y]
  refine ⟨rhoL, rhoV, nu, eps, L, V, x, y, δ, by norm_num [rhoV], by norm_num [rhoL, rhoV],
    ⟨by norm_num [nu], by norm_num [nu]⟩, ⟨by norm_num [eps], by norm_num [eps]⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; norm_num [L]
  · intro _; norm_num [V]
  · intro j
    rw [Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num [x], hxsum j⟩
  · intro j
    rw [Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num [y], hysum j⟩
  · intro _ i
    fin_cases i <;> constructor <;> norm_num [x, y]
  · intro j hxy
    have h0 := congr_fun hxy ⟨0, by decide⟩
    norm_num [x, y] at h0
  · intro _ _; rfl
  · intro j
    exact sum_vaporHoldupDelta_eq_zero (vaporHoldupBeta rhoL rhoV nu) (x j) (y j)
      (hxsum j) (hysum j)
  · intro _ i
    fin_cases i <;> norm_num [δ, vaporHoldupBeta_def, rhoL, rhoV, nu, y, x]
  · rw [compNumVal_eq_vaporHoldup_sub (by decide)]
    norm_num [L, δ, vaporHoldupBeta_def, rhoL, rhoV, nu, y, x]

end BalanceComparison

end Papers.arxiv_2506_21483
