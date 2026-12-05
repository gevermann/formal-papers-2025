module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip S. Chodrow, "Equivalence of
   Informations Characterizes Bregman Divergences", arXiv:2501.02104 (v1),
   https://arxiv.org/abs/2501.02104. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02104.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Characterization of Bregman Divergences via Information Equivalence

This module formalizes the main characterization theorem of Philip S. Chodrow's preprint
*Equivalence of Informations Characterizes Bregman Divergences* (`arXiv:2501.02104v1`): any
divergence on a convex set `C` satisfying information equivalence with a strictly convex potential
`φ` (differentiable within `C` on `intrinsicInterior ℝ C`) coincides with the intrinsic Bregman
divergence `bregmanDivOn C φ` on `C × intrinsicInterior ℝ C`.

## Main declarations

- `Papers.arxiv_2501_02104.residualFn`, `Papers.arxiv_2501_02104.residualFn_def`,
  `Papers.arxiv_2501_02104.eq_add_residualFn`,
  `Papers.arxiv_2501_02104.residualFn_self_of_eq_zero`: residual function separating `d x y`
  from `φ x - φ y`.
- `Papers.arxiv_2501_02104.shiftedResidual`, `Papers.arxiv_2501_02104.shiftedResidual_def`,
  `Papers.arxiv_2501_02104.shiftedResidual_sub_eq`,
  `Papers.arxiv_2501_02104.shiftedResidual_zero_of_eq_zero`: anchor-shifted residual function.
- `Papers.arxiv_2501_02104.sum_mul_residualFn_eq_zero`,
  `Papers.arxiv_2501_02104.sum_mul_shiftedResidual_eq_zero`,
  `Papers.arxiv_2501_02104.shiftedResidual_zero`: zero-mean equations for the residual and
  shifted residual under information equivalence.
- `Papers.arxiv_2501_02104.shiftedResidual_neg`,
  `Papers.arxiv_2501_02104.shiftedResidual_neg_univ`,
  `Papers.arxiv_2501_02104.shiftedResidual_convexComb`,
  `Papers.arxiv_2501_02104.shiftedResidual_convexComb_univ`,
  `Papers.arxiv_2501_02104.shiftedResidual_smul`,
  `Papers.arxiv_2501_02104.shiftedResidual_smul_univ`,
  `Papers.arxiv_2501_02104.exists_pos_smul_add_mem_of_mem_intrinsicInterior`,
  `Papers.arxiv_2501_02104.shiftedResidualLinearMap`,
  `Papers.arxiv_2501_02104.shiftedResidualLinearMap_apply`,
  `Papers.arxiv_2501_02104.shiftedResidual_eq_linearMap_on`,
  `Papers.arxiv_2501_02104.shiftedResidual_linearComb`,
  `Papers.arxiv_2501_02104.shiftedResidualLinearMapUniv`,
  `Papers.arxiv_2501_02104.shiftedResidualLinearMapUniv_apply`,
  `Papers.arxiv_2501_02104.shiftedResidual_linearComb_univ`: oddness, homogeneity, convex-linear
  additivity, and linearity of the shifted residual on the affine direction of `C` and on
  `Set.univ`.
- `Papers.arxiv_2501_02104.eq_bregmanDivOn_of_informationEquivalence`,
  `Papers.arxiv_2501_02104.thm_main`, `Papers.arxiv_2501_02104.thm_main_relInt`,
  `Papers.arxiv_2501_02104.thm_main_bregmanDivergence`,
  `Papers.arxiv_2501_02104.thm_main_gradient`: the main characterization theorems identifying `d`
  with `bregmanDivOn C φ`, `bregmanDivergence φ`, and the Hilbert-space gradient form.

## Source correspondence

- `content.tex` (Section 3):
  - `\label{eq:introducing-f}`: `residualFn`, `shiftedResidual`, and basic identities.
  - `\label{eq:mean-f-is-0}`, `\label{eq:mean-g-is-0}`: `sum_mul_residualFn_eq_zero`,
    `sum_mul_shiftedResidual_eq_zero`, `shiftedResidual_zero`.
  - `\label{lm:tech-3}`: `shiftedResidual_neg`, `shiftedResidual_neg_univ`.
  - `\label{lm:almost-linear}`: `shiftedResidual_convexComb`, `shiftedResidual_convexComb_univ`.
  - `\label{lm:tech-4}`: `shiftedResidual_smul`, `shiftedResidual_smul_univ`.
  - `\label{lm:tech-2}`: `shiftedResidualLinearMap`, `shiftedResidual_eq_linearMap_on`,
    `shiftedResidual_linearComb`, `shiftedResidualLinearMapUniv`,
    `shiftedResidual_linearComb_univ`.
  - `\label{thm:main}`: `eq_bregmanDivOn_of_informationEquivalence`, `thm_main`, `thm_main_relInt`,
    `thm_main_bregmanDivergence`, `thm_main_gradient`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Finset
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2501_02104

section Residual

/-- The **residual function** `f(x, y) = d(x, y) - (φ(x) - φ(y))` measuring the departure of `d`
from the potential difference `φ(x) - φ(y)`. -/
def residualFn {E : Type*} (φ : E → ℝ) (d : E → E → ℝ) (x y : E) : ℝ :=
  d x y - (φ x - φ y)

/-- Definitional unfolding of `residualFn`. -/
theorem residualFn_def {E : Type*} (φ : E → ℝ) (d : E → E → ℝ) (x y : E) :
    residualFn φ d x y = d x y - (φ x - φ y) :=
  rfl

/-- Decomposition of `d x y` into `φ x - φ y` plus the residual `residualFn φ d x y`. -/
theorem eq_add_residualFn {E : Type*} (φ : E → ℝ) (d : E → E → ℝ) (x y : E) :
    d x y = φ x - φ y + residualFn φ d x y := by
  rw [residualFn_def]
  ring

/-- When `d y y = 0`, the residual vanishes on the diagonal at `y`. -/
theorem residualFn_self_of_eq_zero {E : Type*} (φ : E → ℝ) {d : E → E → ℝ} {y : E}
    (hy : d y y = 0) : residualFn φ d y y = 0 := by
  rw [residualFn_def, hy, sub_self, sub_zero]

/-- The **shifted residual function** `g_y(v) = f(v + y, y)` centered at anchor `y`. -/
def shiftedResidual {E : Type*} [Add E] (φ : E → ℝ) (d : E → E → ℝ) (y v : E) : ℝ :=
  residualFn φ d (v + y) y

/-- Definitional unfolding of `shiftedResidual`. -/
theorem shiftedResidual_def {E : Type*} [Add E] (φ : E → ℝ) (d : E → E → ℝ) (y v : E) :
    shiftedResidual φ d y v = residualFn φ d (v + y) y :=
  rfl

/-- Evaluating `shiftedResidual φ d y` at the displacement `x - y` recovers `residualFn φ d x y`. -/
theorem shiftedResidual_sub_eq {E : Type*} [AddGroup E] (φ : E → ℝ) (d : E → E → ℝ)
    (x y : E) : shiftedResidual φ d y (x - y) = residualFn φ d x y := by
  rw [shiftedResidual_def, sub_add_cancel]

/-- When `d y y = 0`, the shifted residual vanishes at `0`. -/
theorem shiftedResidual_zero_of_eq_zero {E : Type*} [AddZeroClass E] (φ : E → ℝ)
    {d : E → E → ℝ} {y : E} (hy : d y y = 0) : shiftedResidual φ d y 0 = 0 := by
  rw [shiftedResidual_def, zero_add, residualFn_self_of_eq_zero φ hy]

end Residual

section ZeroMean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Under information equivalence, the `μ`-weighted average of `residualFn φ d (X i) y` vanishes
whenever `X` takes values in `C` and the centroid `y = ∑ i, μ i • X i` lies in
`intrinsicInterior ℝ C`. -/
theorem sum_mul_residualFn_eq_zero {ι : Type*} [Fintype ι] {C : Set E} {φ : E → ℝ}
    {d : E → E → ℝ} (hIE : InformationEquivalence C φ d) {μ : ι → ℝ} (hμ₀ : ∀ i, 0 ≤ μ i)
    (hμ₁ : ∑ i, μ i = 1) {X : ι → E} (hX : ∀ i, X i ∈ C)
    (hy : (∑ i, μ i • X i) ∈ intrinsicInterior ℝ C) :
    ∑ i, μ i * residualFn φ d (X i) (∑ j, μ j • X j) = 0 := by
  have heq := hIE.eq_of_fintype hμ₀ hμ₁ hX hy
  rw [jensenGapInfo_def, divergenceInfo_def] at heq
  let y : E := ∑ j, μ j • X j
  have hsum_y : ∑ i, μ i * φ y = φ y := by
    rw [← Finset.sum_mul, hμ₁, one_mul]
  calc
    ∑ i, μ i * residualFn φ d (X i) y
        = ∑ i, (μ i * d (X i) y - (μ i * φ (X i) - μ i * φ y)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [residualFn_def]
          ring
    _ = (∑ i, μ i * d (X i) y) - ((∑ i, μ i * φ (X i)) - ∑ i, μ i * φ y) := by
          simp only [Finset.sum_sub_distrib]
    _ = (∑ i, μ i * d (X i) y) - ((∑ i, μ i * φ (X i)) - φ y) := by rw [hsum_y]
    _ = 0 := sub_eq_zero.mpr heq.symm

/-- Under information equivalence, any zero-mean convex combination of displacements `v i` with
`v i + y ∈ C` and `y ∈ intrinsicInterior ℝ C` has zero weighted average under
`shiftedResidual φ d y`. -/
theorem sum_mul_shiftedResidual_eq_zero {ι : Type*} [Fintype ι] {C : Set E} {φ : E → ℝ}
    {d : E → E → ℝ} {y : E} (hIE : InformationEquivalence C φ d)
    (hy : y ∈ intrinsicInterior ℝ C) {μ : ι → ℝ} (hμ₀ : ∀ i, 0 ≤ μ i) (hμ₁ : ∑ i, μ i = 1)
    {v : ι → E} (hv : ∀ i, v i + y ∈ C) (hsum : ∑ i, μ i • v i = 0) :
    ∑ i, μ i * shiftedResidual φ d y (v i) = 0 := by
  let X : ι → E := fun i ↦ v i + y
  have hcentroid : ∑ j, μ j • X j = y := by
    simp only [X, smul_add, Finset.sum_add_distrib, hsum, zero_add, ← Finset.sum_smul, hμ₁,
      one_smul]
  have heq := sum_mul_residualFn_eq_zero hIE hμ₀ hμ₁ hv (hcentroid.symm ▸ hy)
  rw [hcentroid] at heq
  simpa only [X, shiftedResidual_def] using heq

/-- Under information equivalence, `shiftedResidual φ d y` vanishes at `0` for any
`y ∈ intrinsicInterior ℝ C`, without requiring `d y y = 0`. -/
theorem shiftedResidual_zero {C : Set E} {φ : E → ℝ} {d : E → E → ℝ} {y : E}
    (hIE : InformationEquivalence C φ d) (hy : y ∈ intrinsicInterior ℝ C) :
    shiftedResidual φ d y 0 = 0 := by
  have heq := sum_mul_shiftedResidual_eq_zero hIE hy
    (μ := fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) (by simp)
    (v := fun _ : Fin 1 ↦ (0 : E)) (fun _ ↦ by simpa using intrinsicInterior_subset hy) (by simp)
  simpa using heq

end ZeroMean

section Linearity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Oddness of `shiftedResidual φ d y` whenever both `v + y` and `-v + y` lie in `C`. -/
theorem shiftedResidual_neg {C : Set E} {φ : E → ℝ} {d : E → E → ℝ} {y v : E}
    (hIE : InformationEquivalence C φ d) (hy : y ∈ intrinsicInterior ℝ C)
    (hv : v + y ∈ C) (hnv : -v + y ∈ C) :
    shiftedResidual φ d y (-v) = -shiftedResidual φ d y v := by
  let μ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let w : Fin 2 → E := ![v, -v]
  have hμ₀ : ∀ i, 0 ≤ μ i := by
    intro i
    fin_cases i <;> norm_num [μ]
  have hμ₁ : ∑ i, μ i = 1 := by
    rw [Fin.sum_univ_two]
    norm_num [μ]
  have hw : ∀ i, w i + y ∈ C := by
    intro i
    fin_cases i <;> simpa [w]
  have hsum : ∑ i, μ i • w i = 0 := by
    rw [Fin.sum_univ_two]
    simp only [μ, w, Matrix.cons_val_zero, Matrix.cons_val_one, smul_neg, add_neg_cancel]
  have heq := sum_mul_shiftedResidual_eq_zero hIE hy hμ₀ hμ₁ hw hsum
  rw [Fin.sum_univ_two] at heq
  simp only [μ, w, Matrix.cons_val_zero, Matrix.cons_val_one] at heq
  linarith

/-- Global oddness of `shiftedResidual φ d y` when `C = Set.univ`. -/
theorem shiftedResidual_neg_univ {φ : E → ℝ} {d : E → E → ℝ}
    (hIE : InformationEquivalence Set.univ φ d) (y v : E) :
    shiftedResidual φ d y (-v) = -shiftedResidual φ d y v :=
  shiftedResidual_neg hIE (by simp : y ∈ intrinsicInterior ℝ (Set.univ : Set E))
    (Set.mem_univ _) (Set.mem_univ _)

/-- Preservation of convex combinations by `shiftedResidual φ d y` on `{v | v + y ∈ C}` when `C` is
convex and `y ∈ intrinsicInterior ℝ C`. -/
theorem shiftedResidual_convexComb {ι : Type*} [Fintype ι] {C : Set E} {φ : E → ℝ}
    {d : E → E → ℝ} {y : E} (hIE : InformationEquivalence C φ d) (hC : Convex ℝ C)
    (hy : y ∈ intrinsicInterior ℝ C) {γ : ι → ℝ} (hγ₀ : ∀ i, 0 ≤ γ i)
    (hγ₁ : ∑ i, γ i = 1) {v : ι → E} (hv : ∀ i, v i + y ∈ C) :
    shiftedResidual φ d y (∑ i, γ i • v i) = ∑ i, γ i * shiftedResidual φ d y (v i) := by
  let u : E := ∑ i, γ i • v i
  have hu_add : u + y = ∑ i, γ i • (v i + y) := by
    calc
      u + y = (∑ i, γ i • v i) + (∑ i, γ i) • y := by rw [hγ₁, one_smul]
      _ = ∑ i, (γ i • v i + γ i • y) := by rw [Finset.sum_smul, Finset.sum_add_distrib]
      _ = ∑ i, γ i • (v i + y) := by simp only [smul_add]
  have huC : u + y ∈ C := by
    rw [hu_add]
    exact hC.sum_mem (fun i _ ↦ hγ₀ i) hγ₁ (fun i _ ↦ hv i)
  have hneg_dir : -u ∈ (affineSpan ℝ C).direction := by
    have hsub := AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ C (intrinsicInterior_subset hy)) (subset_affineSpan ℝ C huC)
    simpa [vsub_eq_sub] using hsub
  obtain ⟨ε, hεC, hεpos⟩ :=
    (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hy hneg_dir).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  replace hεpos : 0 < ε := mem_Ioi.1 hεpos
  have hεu : (-ε) • u + y ∈ C := by
    simpa [smul_neg, neg_smul, add_comm] using hεC
  let a : ℝ := 1 / (1 + ε)
  let b : ℝ := ε / (1 + ε)
  have h1ε : 0 < 1 + ε := by linarith
  have ha : 0 ≤ a := by positivity
  have hb : 0 < b := by positivity
  have hab : a + b = 1 := by
    simp only [a, b]
    field_simp
  have hcoeff : a * (-ε) + b = 0 := by
    simp only [a, b]
    field_simp
    ring
  let μ₁ : Option ι → ℝ := fun
    | none => a
    | some i => b * γ i
  let w₁ : Option ι → E := fun
    | none => (-ε) • u
    | some i => v i
  have hμ₁₀ : ∀ x, 0 ≤ μ₁ x := by
    rintro (_ | i)
    · exact ha
    · exact mul_nonneg hb.le (hγ₀ i)
  have hμ₁₁ : ∑ x, μ₁ x = 1 := by
    rw [Fintype.sum_option]
    dsimp only [μ₁]
    rw [← Finset.mul_sum, hγ₁, mul_one]
    exact hab
  have hw₁ : ∀ x, w₁ x + y ∈ C := by
    rintro (_ | i)
    · exact hεu
    · exact hv i
  have hsum₁ : ∑ x, μ₁ x • w₁ x = 0 := by
    rw [Fintype.sum_option]
    dsimp only [μ₁, w₁]
    simp only [mul_smul, ← Finset.smul_sum]
    change a • ((-ε) • u) + b • u = 0
    rw [smul_smul, ← add_smul, hcoeff, zero_smul]
  have heq₁ := sum_mul_shiftedResidual_eq_zero hIE hy hμ₁₀ hμ₁₁ hw₁ hsum₁
  rw [Fintype.sum_option] at heq₁
  dsimp only [μ₁, w₁] at heq₁
  simp only [mul_assoc, ← Finset.mul_sum] at heq₁
  let μ₂ : Fin 2 → ℝ := ![a, b]
  let w₂ : Fin 2 → E := ![(-ε) • u, u]
  have hμ₂₀ : ∀ i, 0 ≤ μ₂ i := by
    intro i
    fin_cases i
    · exact ha
    · exact hb.le
  have hμ₂₁ : ∑ i, μ₂ i = 1 := by
    rw [Fin.sum_univ_two]
    exact hab
  have hw₂ : ∀ i, w₂ i + y ∈ C := by
    intro i
    fin_cases i
    · exact hεu
    · exact huC
  have hsum₂ : ∑ i, μ₂ i • w₂ i = 0 := by
    rw [Fin.sum_univ_two]
    simp only [μ₂, w₂, Matrix.cons_val_zero, Matrix.cons_val_one, smul_smul, ← add_smul,
      hcoeff, zero_smul]
  have heq₂ := sum_mul_shiftedResidual_eq_zero hIE hy hμ₂₀ hμ₂₁ hw₂ hsum₂
  rw [Fin.sum_univ_two] at heq₂
  simp only [μ₂, w₂, Matrix.cons_val_zero, Matrix.cons_val_one] at heq₂
  have hmul : b * shiftedResidual φ d y u = b * ∑ i, γ i * shiftedResidual φ d y (v i) := by
    linarith
  exact mul_left_cancel₀ hb.ne' hmul

/-- Preservation of convex combinations by `shiftedResidual φ d y` when `C = Set.univ`. -/
theorem shiftedResidual_convexComb_univ {ι : Type*} [Fintype ι] {φ : E → ℝ} {d : E → E → ℝ}
    (hIE : InformationEquivalence Set.univ φ d) (y : E) {γ : ι → ℝ} (hγ₀ : ∀ i, 0 ≤ γ i)
    (hγ₁ : ∑ i, γ i = 1) (v : ι → E) :
    shiftedResidual φ d y (∑ i, γ i • v i) = ∑ i, γ i * shiftedResidual φ d y (v i) :=
  shiftedResidual_convexComb hIE convex_univ (by simp : y ∈ intrinsicInterior ℝ (Set.univ : Set E))
    hγ₀ hγ₁ (fun _ ↦ Set.mem_univ _)

/-- Helper lemma: positive homogeneity for strictly negative scalars when both endpoints lie in
`C`. -/
private lemma shiftedResidual_smul_of_neg {C : Set E} {φ : E → ℝ} {d : E → E → ℝ} {y v : E}
    (hIE : InformationEquivalence C φ d) (hy : y ∈ intrinsicInterior ℝ C)
    (hv : v + y ∈ C) {c : ℝ} (hc : c < 0) (hcv : c • v + y ∈ C) :
    shiftedResidual φ d y (c • v) = c * shiftedResidual φ d y v := by
  have hden : 0 < 1 - c := by linarith
  let a : ℝ := -c / (1 - c)
  let b : ℝ := 1 / (1 - c)
  let μ : Fin 2 → ℝ := ![a, b]
  let w : Fin 2 → E := ![v, c • v]
  have hμ₀ : ∀ i, 0 ≤ μ i := by
    intro i
    fin_cases i
    · exact div_nonneg (neg_nonneg.2 hc.le) hden.le
    · exact div_nonneg zero_le_one hden.le
  have hμ₁ : ∑ i, μ i = 1 := by
    rw [Fin.sum_univ_two]
    simp only [μ, Matrix.cons_val_zero, Matrix.cons_val_one, a, b]
    field_simp
    ring
  have hw : ∀ i, w i + y ∈ C := by
    intro i
    fin_cases i
    · exact hv
    · exact hcv
  have hsum : ∑ i, μ i • w i = 0 := by
    rw [Fin.sum_univ_two]
    simp only [μ, w, Matrix.cons_val_zero, Matrix.cons_val_one, smul_smul, ← add_smul]
    have hcoeff : a + b * c = 0 := by
      simp only [a, b]
      field_simp
      ring
    rw [hcoeff, zero_smul]
  have heq := sum_mul_shiftedResidual_eq_zero hIE hy hμ₀ hμ₁ hw hsum
  rw [Fin.sum_univ_two] at heq
  simp only [μ, w, Matrix.cons_val_zero, Matrix.cons_val_one, a, b] at heq
  have hmul : (1 - c) * ((-c / (1 - c)) * shiftedResidual φ d y v +
      (1 / (1 - c)) * shiftedResidual φ d y (c • v)) = 0 := by
    rw [heq, mul_zero]
  field_simp at hmul
  linarith

/-- Scalar homogeneity of `shiftedResidual φ d y` for arbitrary scalars `c : ℝ` whenever both
`v + y` and `c • v + y` belong to `C`. -/
theorem shiftedResidual_smul {C : Set E} {φ : E → ℝ} {d : E → E → ℝ} {y v : E}
    (hIE : InformationEquivalence C φ d) (hy : y ∈ intrinsicInterior ℝ C)
    (hv : v + y ∈ C) {c : ℝ} (hcv : c • v + y ∈ C) :
    shiftedResidual φ d y (c • v) = c * shiftedResidual φ d y v := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · exact shiftedResidual_smul_of_neg hIE hy hv hc hcv
  · rw [zero_smul, zero_mul, shiftedResidual_zero hIE hy]
  · have hneg_dir : -v ∈ (affineSpan ℝ C).direction := by
      have hsub := AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ C (intrinsicInterior_subset hy)) (subset_affineSpan ℝ C hv)
      simpa [vsub_eq_sub] using hsub
    obtain ⟨ε, hεC, hεpos⟩ :=
      (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hy hneg_dir).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
    replace hεpos : 0 < ε := mem_Ioi.1 hεpos
    have hεv : (-ε) • v + y ∈ C := by
      simpa [smul_neg, neg_smul, add_comm] using hεC
    have h1 := shiftedResidual_smul_of_neg hIE hy hv (by linarith) hεv
    have hneg_div : -ε / c < 0 := div_neg_of_neg_of_pos (by linarith) hc
    have hε_eq : (-ε) • v = (-ε / c) • (c • v) := by
      rw [smul_smul, div_mul_cancel₀ _ hc.ne']
    have hεv' : (-ε / c) • (c • v) + y ∈ C := hε_eq ▸ hεv
    have h2 := shiftedResidual_smul_of_neg hIE hy hcv hneg_div hεv'
    rw [← hε_eq, h1] at h2
    have hmul : c * ((-ε) * shiftedResidual φ d y v) =
        c * ((-ε / c) * shiftedResidual φ d y (c • v)) := by
      rw [h2]
    field_simp at hmul
    nlinarith

/-- Global scalar homogeneity of `shiftedResidual φ d y` when `C = Set.univ`. -/
theorem shiftedResidual_smul_univ {φ : E → ℝ} {d : E → E → ℝ}
    (hIE : InformationEquivalence Set.univ φ d) (y : E) (c : ℝ) (v : E) :
    shiftedResidual φ d y (c • v) = c * shiftedResidual φ d y v :=
  shiftedResidual_smul hIE (by simp : y ∈ intrinsicInterior ℝ (Set.univ : Set E))
    (Set.mem_univ _) (Set.mem_univ _)

/-- Helper lemma: the scaled evaluation `ε⁻¹ * shiftedResidual φ d y (ε • v)` is independent of
the choice of `ε > 0` keeping `ε • v + y ∈ C`. -/
private lemma shiftedResidual_inv_smul_eq {C : Set E} {φ : E → ℝ} {d : E → E → ℝ} {y v : E}
    (hIE : InformationEquivalence C φ d) (hy : y ∈ intrinsicInterior ℝ C)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hv₁ : ε₁ • v + y ∈ C)
    (hε₂ : 0 < ε₂) (hv₂ : ε₂ • v + y ∈ C) :
    ε₁⁻¹ * shiftedResidual φ d y (ε₁ • v) = ε₂⁻¹ * shiftedResidual φ d y (ε₂ • v) := by
  have h2_eq : ε₂ • v = (ε₂ / ε₁) • (ε₁ • v) := by
    rw [smul_smul, div_mul_cancel₀ _ hε₁.ne']
  have hsmul := shiftedResidual_smul hIE hy hv₁ (h2_eq ▸ hv₂)
  rw [← h2_eq] at hsmul
  rw [hsmul]
  field_simp

/-- For any direction vector `w ∈ (affineSpan ℝ C).direction` at an intrinsic interior point
`y ∈ intrinsicInterior ℝ C`, some positive scalar multiple `ε • w` satisfies `ε • w + y ∈ C`. -/
theorem exists_pos_smul_add_mem_of_mem_intrinsicInterior {C : Set E} {y : E}
    (hy : y ∈ intrinsicInterior ℝ C) {w : E} (hw : w ∈ (affineSpan ℝ C).direction) :
    ∃ ε : ℝ, 0 < ε ∧ ε • w + y ∈ C := by
  have hev := TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hy hw
  obtain ⟨ε, hεC, hεpos⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  exact ⟨ε, mem_Ioi.1 hεpos, by simpa [add_comm] using hεC⟩

/-- The linear functional on `(affineSpan ℝ C).direction` induced by `shiftedResidual φ d y` via
radial scaling from an intrinsic interior point `y ∈ intrinsicInterior ℝ C`. -/
noncomputable def shiftedResidualLinearMap {C : Set E} {φ : E → ℝ} {d : E → E → ℝ} {y : E}
    (hIE : InformationEquivalence C φ d) (hC : Convex ℝ C)
    (hy : y ∈ intrinsicInterior ℝ C) :
    (affineSpan ℝ C).direction →ₗ[ℝ] ℝ where
  toFun w :=
    let ε := Classical.choose (exists_pos_smul_add_mem_of_mem_intrinsicInterior hy w.2)
    ε⁻¹ * shiftedResidual φ d y (ε • (w : E))
  map_add' := by
    intro w₁ w₂
    have hev₁ := TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hy w₁.2
    have hev₂ := TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hy w₂.2
    obtain ⟨ε, ⟨hε₁C, hε₂C⟩, hεpos⟩ :=
      (((hev₁.and hev₂).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Ioi 0))).exists
    replace hεpos : 0 < ε := mem_Ioi.1 hεpos
    have hε₁ : ε • (w₁ : E) + y ∈ C := by simpa [add_comm] using hε₁C
    have hε₂ : ε • (w₂ : E) + y ∈ C := by simpa [add_comm] using hε₂C
    have hmid : (ε / 2) • ((w₁ + w₂ : (affineSpan ℝ C).direction) : E) + y ∈ C := by
      have hconv := hC hε₁ hε₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      convert hconv using 1
      simp only [Submodule.coe_add, smul_add]
      module
    have hcc := shiftedResidual_convexComb hIE hC hy (ι := Fin 2)
      (γ := ![1 / 2, 1 / 2]) (fun i ↦ by fin_cases i <;> norm_num)
      (by rw [Fin.sum_univ_two]; norm_num)
      (v := ![ε • (w₁ : E), ε • (w₂ : E)])
      (fun i ↦ by fin_cases i <;> simpa using ‹_›)
    have hsum_vec :
        (∑ i : Fin 2, (![(1 / 2 : ℝ), 1 / 2] i) • ![ε • (w₁ : E), ε • (w₂ : E)] i) =
          (ε / 2) • ((w₁ + w₂ : (affineSpan ℝ C).direction) : E) := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Submodule.coe_add, smul_add]
      module
    rw [hsum_vec, Fin.sum_univ_two] at hcc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hcc
    have hspec₁ := Classical.choose_spec (exists_pos_smul_add_mem_of_mem_intrinsicInterior hy w₁.2)
    have hspec₂ := Classical.choose_spec (exists_pos_smul_add_mem_of_mem_intrinsicInterior hy w₂.2)
    have hspec₁₂ :=
      Classical.choose_spec (exists_pos_smul_add_mem_of_mem_intrinsicInterior hy (w₁ + w₂).2)
    have hs₁ := shiftedResidual_inv_smul_eq hIE hy hspec₁.1 hspec₁.2 hεpos hε₁
    have hs₂ := shiftedResidual_inv_smul_eq hIE hy hspec₂.1 hspec₂.2 hεpos hε₂
    have hs₁₂ := shiftedResidual_inv_smul_eq hIE hy hspec₁₂.1 hspec₁₂.2 (by positivity) hmid
    dsimp only
    rw [hs₁, hs₂, hs₁₂, hcc]
    field_simp
  map_smul' := by
    intro c w
    have hspec₁ :=
      Classical.choose_spec (exists_pos_smul_add_mem_of_mem_intrinsicInterior hy w.2)
    have hspec₂ :=
      Classical.choose_spec (exists_pos_smul_add_mem_of_mem_intrinsicInterior hy (c • w).2)
    set ε₁ := Classical.choose (exists_pos_smul_add_mem_of_mem_intrinsicInterior hy w.2)
    set ε₂ := Classical.choose (exists_pos_smul_add_mem_of_mem_intrinsicInterior hy (c • w).2)
    dsimp only [RingHom.id_apply, smul_eq_mul]
    have heq_vec : ε₂ • ((c • w : (affineSpan ℝ C).direction) : E) =
        (ε₂ * c / ε₁) • (ε₁ • (w : E)) := by
      simp only [Submodule.coe_smul, smul_smul]
      rw [div_mul_cancel₀ _ hspec₁.1.ne']
    have hmem : (ε₂ * c / ε₁) • (ε₁ • (w : E)) + y ∈ C := by
      simpa [← heq_vec] using hspec₂.2
    have hsmul := shiftedResidual_smul hIE hy hspec₁.2 hmem
    rw [heq_vec, hsmul]
    have hε₁ne : ε₁ ≠ 0 := hspec₁.1.ne'
    have hε₂ne : ε₂ ≠ 0 := hspec₂.1.ne'
    field_simp

/-- On displacements `v` satisfying `v + y ∈ C`, `shiftedResidual φ d y v` agrees with
`shiftedResidualLinearMap hIE hC hy`. -/
theorem shiftedResidualLinearMap_apply {C : Set E} {φ : E → ℝ} {d : E → E → ℝ} {y : E}
    (hIE : InformationEquivalence C φ d) (hC : Convex ℝ C) (hy : y ∈ intrinsicInterior ℝ C)
    {v : E} (hv : v + y ∈ C) :
    shiftedResidual φ d y v =
      shiftedResidualLinearMap hIE hC hy
        ⟨v, by
          have h := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ C hv)
            (subset_affineSpan ℝ C (intrinsicInterior_subset hy))
          simpa [vsub_eq_sub, add_sub_cancel_right] using h⟩ := by
  let hvdir : v ∈ (affineSpan ℝ C).direction := by
    have h := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ C hv)
      (subset_affineSpan ℝ C (intrinsicInterior_subset hy))
    simpa [vsub_eq_sub, add_sub_cancel_right] using h
  let w : (affineSpan ℝ C).direction := ⟨v, hvdir⟩
  change shiftedResidual φ d y v = (shiftedResidualLinearMap hIE hC hy) w
  dsimp only [shiftedResidualLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  have hspec := Classical.choose_spec (exists_pos_smul_add_mem_of_mem_intrinsicInterior hy w.2)
  have h1 : (1 : ℝ) • (w : E) + y ∈ C := by simpa only [one_smul] using hv
  have hs := shiftedResidual_inv_smul_eq hIE hy hspec.1 hspec.2 one_pos h1
  rw [hs]
  simp [w]

/-- Existence of an ambient linear functional `T : E →ₗ[ℝ] ℝ` agreeing with
`shiftedResidual φ d y` on all displacements `v` with `v + y ∈ C`. -/
theorem shiftedResidual_eq_linearMap_on {C : Set E} {φ : E → ℝ} {d : E → E → ℝ} {y : E}
    (hIE : InformationEquivalence C φ d) (hC : Convex ℝ C) (hy : y ∈ intrinsicInterior ℝ C) :
    ∃ T : E →ₗ[ℝ] ℝ, ∀ v, v + y ∈ C → shiftedResidual φ d y v = T v := by
  obtain ⟨T, hT⟩ := (shiftedResidualLinearMap hIE hC hy).exists_extend
  refine ⟨T, fun v hv ↦ ?_⟩
  rw [shiftedResidualLinearMap_apply hIE hC hy hv, ← hT]
  rfl

/-- Full linearity on arbitrary finite linear combinations `∑ i, γ i • v i` whenever every
`v i + y` and `(∑ i, γ i • v i) + y` belong to `C`. -/
theorem shiftedResidual_linearComb {ι : Type*} [Fintype ι] {C : Set E} {φ : E → ℝ}
    {d : E → E → ℝ} {y : E} (hIE : InformationEquivalence C φ d) (hC : Convex ℝ C)
    (hy : y ∈ intrinsicInterior ℝ C) (γ : ι → ℝ) {v : ι → E} (hv : ∀ i, v i + y ∈ C)
    (hsum : (∑ i, γ i • v i) + y ∈ C) :
    shiftedResidual φ d y (∑ i, γ i • v i) = ∑ i, γ i * shiftedResidual φ d y (v i) := by
  let T := shiftedResidualLinearMap hIE hC hy
  have hvdir : ∀ i, v i ∈ (affineSpan ℝ C).direction := fun i ↦ by
    have h := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ C (hv i))
      (subset_affineSpan ℝ C (intrinsicInterior_subset hy))
    simpa [vsub_eq_sub, add_sub_cancel_right] using h
  have hsum_dir : (∑ i, γ i • v i) ∈ (affineSpan ℝ C).direction := by
    have h := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ C hsum)
      (subset_affineSpan ℝ C (intrinsicInterior_subset hy))
    simpa [vsub_eq_sub, add_sub_cancel_right] using h
  have hcoe : (⟨∑ i, γ i • v i, hsum_dir⟩ : (affineSpan ℝ C).direction) =
      ∑ i, γ i • ⟨v i, hvdir i⟩ := by
    ext
    simp
  rw [shiftedResidualLinearMap_apply hIE hC hy hsum]
  change T ⟨∑ i, γ i • v i, _⟩ = _
  rw [hcoe, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, shiftedResidualLinearMap_apply hIE hC hy (hv i)]

/-- When `C = Set.univ`, `shiftedResidual φ d y` is a global linear functional `E →ₗ[ℝ] ℝ`. -/
noncomputable def shiftedResidualLinearMapUniv {φ : E → ℝ} {d : E → E → ℝ}
    (hIE : InformationEquivalence Set.univ φ d) (y : E) : E →ₗ[ℝ] ℝ :=
  (shiftedResidualLinearMap hIE convex_univ
    (by simp : y ∈ intrinsicInterior ℝ (Set.univ : Set E))).comp
    ({ toFun := fun v ↦ ⟨v, by simp⟩
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : E →ₗ[ℝ] (affineSpan ℝ (Set.univ : Set E)).direction)

/-- Evaluation of `shiftedResidualLinearMapUniv hIE y` equals `shiftedResidual φ d y`. -/
@[simp]
theorem shiftedResidualLinearMapUniv_apply {φ : E → ℝ} {d : E → E → ℝ}
    (hIE : InformationEquivalence Set.univ φ d) (y v : E) :
    shiftedResidualLinearMapUniv hIE y v = shiftedResidual φ d y v :=
  (shiftedResidualLinearMap_apply hIE convex_univ
    (by simp : y ∈ intrinsicInterior ℝ (Set.univ : Set E)) (Set.mem_univ (v + y))).symm

/-- Global linearity of `shiftedResidual φ d y` on `Set.univ`. -/
theorem shiftedResidual_linearComb_univ {ι : Type*} [Fintype ι] {φ : E → ℝ} {d : E → E → ℝ}
    (hIE : InformationEquivalence Set.univ φ d) (y : E) (γ : ι → ℝ) (v : ι → E) :
    shiftedResidual φ d y (∑ i, γ i • v i) = ∑ i, γ i * shiftedResidual φ d y (v i) :=
  shiftedResidual_linearComb hIE convex_univ
    (by simp : y ∈ intrinsicInterior ℝ (Set.univ : Set E))
    γ (fun _ ↦ Set.mem_univ _) (Set.mem_univ _)

end Linearity

section MainTheorem

/-- General Bregman characterization on a convex set `C`: any relative-interior divergence `d` on
`C` satisfying information equivalence with a potential `φ` differentiable within `C` on
`intrinsicInterior ℝ C` equals `bregmanDivOn C φ` on `C × intrinsicInterior ℝ C`. -/
theorem eq_bregmanDivOn_of_informationEquivalence {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : Set E} {φ : E → ℝ} {d : E → E → ℝ} (hC : Convex ℝ C)
    (hdiff : ∀ y ∈ intrinsicInterior ℝ C, DifferentiableWithinAt ℝ φ C y)
    (hd : IsRelIntDivergenceOn C d) (hIE : InformationEquivalence C φ d) :
    ∀ x ∈ C, ∀ y ∈ intrinsicInterior ℝ C, d x y = bregmanDivOn C φ x y := by
  intro x hx y hy
  have hyC : y ∈ C := intrinsicInterior_subset hy
  let v : E := x - y
  have hv : v ∈ (affineSpan ℝ C).direction := by
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ C hx) (subset_affineSpan ℝ C hyC)
  let T := shiftedResidualLinearMap hIE hC hy
  let L : E →L[ℝ] ℝ := fderivWithin ℝ φ C y
  have hL : HasFDerivWithinAt φ L C y := (hdiff y hy).hasFDerivWithinAt
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hy hv)
  let ψ : ℝ → ℝ := fun t ↦ φ (y + t • v) - φ y + t * T ⟨v, hv⟩
  have hψ_eq : ∀ t ∈ Metric.ball (0 : ℝ) δ, ψ t = d (y + t • v) y := by
    intro t ht
    have htC : y + t • v ∈ C := hball ht
    have htC' : t • v + y ∈ C := by simpa [add_comm] using htC
    have hT : shiftedResidual φ d y (t • v) = t * T ⟨v, hv⟩ := by
      rw [shiftedResidualLinearMap_apply hIE hC hy htC']
      have hcoe : (⟨t • v, by
          have h := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ C htC')
            (subset_affineSpan ℝ C hyC)
          simpa [vsub_eq_sub, add_sub_cancel_right] using h⟩ : (affineSpan ℝ C).direction) =
          t • ⟨v, hv⟩ :=
        Subtype.ext rfl
      change T ⟨t • v, _⟩ = _
      rw [hcoe, map_smul, smul_eq_mul]
    rw [eq_add_residualFn φ d (y + t • v) y, ← shiftedResidual_sub_eq φ d (y + t • v) y,
      add_sub_cancel_left, hT]
  have hmin : IsLocalMin ψ 0 := by
    refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 hδ) fun t ht ↦ ?_
    change ψ 0 ≤ ψ t
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    rw [hψ0, hψ_eq t ht]
    exact (hd (y + t • v) (hball ht) y hy).1
  have hγ : HasDerivAt (fun t : ℝ ↦ y + t • v) v 0 := by
    have hsmul : HasDerivAt (fun t : ℝ ↦ t • v) ((1 : ℝ) • v) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const v
    rw [one_smul] at hsmul
    exact hsmul.const_add y
  have hL0 : HasFDerivWithinAt φ L C (y + (0 : ℝ) • v) := by simpa using hL
  have hcomp : HasDerivAt (fun t : ℝ ↦ φ (y + t • v)) (L v) 0 :=
    (hL0.comp_hasDerivWithinAt 0 hγ.hasDerivWithinAt hball).hasDerivAt
      (Metric.ball_mem_nhds 0 hδ)
  have hψ_deriv : HasDerivAt ψ (L v + T ⟨v, hv⟩) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ t * T ⟨v, hv⟩) (1 * T ⟨v, hv⟩) 0 :=
      (hasDerivAt_id (0 : ℝ)).mul_const (T ⟨v, hv⟩)
    rw [one_mul] at hlin
    exact (hcomp.sub_const (φ y)).add hlin
  have hzero : L v + T ⟨v, hv⟩ = 0 := hmin.hasDerivAt_eq_zero hψ_deriv
  have hTv : T ⟨v, hv⟩ = -L v := eq_neg_of_add_eq_zero_right hzero
  have hv_add : v + y ∈ C := by simpa [v, sub_add_cancel] using hx
  have hres : shiftedResidual φ d y v = T ⟨v, hv⟩ := by
    rw [shiftedResidualLinearMap_apply hIE hC hy hv_add]
  rw [eq_add_residualFn φ d x y, ← shiftedResidual_sub_eq φ d x y]
  change φ x - φ y + shiftedResidual φ d y v = _
  rw [hres, hTv, bregmanDivOn_eq_of_hasFDerivWithinAt hx hy hL]
  change φ x - φ y + -L (x - y) = φ x - φ y - L (x - y)
  ring

/-- **Main Characterization Theorem**: if `φ` is strictly convex on `C` and differentiable within
`C` on `intrinsicInterior ℝ C`, `d` is a divergence on `C`, and `(φ, d)` satisfies information
equivalence on `C`, then `d` coincides with the intrinsic Bregman divergence `bregmanDivOn C φ`
on `C × intrinsicInterior ℝ C`. -/
theorem thm_main {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    {φ : E → ℝ} {d : E → E → ℝ} (hφ : StrictConvexOn ℝ C φ)
    (hdiff : ∀ y ∈ intrinsicInterior ℝ C, DifferentiableWithinAt ℝ φ C y)
    (hd : IsDivergenceOn C d) (hIE : InformationEquivalence C φ d) :
    ∀ x ∈ C, ∀ y ∈ intrinsicInterior ℝ C, d x y = bregmanDivOn C φ x y :=
  eq_bregmanDivOn_of_informationEquivalence hφ.convexOn.1 hdiff hd.isRelIntDivergenceOn hIE

/-- Main characterization theorem weakened to relative-interior divergences
`IsRelIntDivergenceOn C d`. -/
theorem thm_main_relInt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    {φ : E → ℝ} {d : E → E → ℝ} (hφ : StrictConvexOn ℝ C φ)
    (hdiff : ∀ y ∈ intrinsicInterior ℝ C, DifferentiableWithinAt ℝ φ C y)
    (hd : IsRelIntDivergenceOn C d) (hIE : InformationEquivalence C φ d) :
    ∀ x ∈ C, ∀ y ∈ intrinsicInterior ℝ C, d x y = bregmanDivOn C φ x y :=
  eq_bregmanDivOn_of_informationEquivalence hφ.convexOn.1 hdiff hd hIE

/-- Main characterization theorem expressed in terms of the ambient `bregmanDivergence φ` when
`φ` is Fréchet differentiable on `intrinsicInterior ℝ C`. -/
theorem thm_main_bregmanDivergence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {φ : E → ℝ} {d : E → E → ℝ} (hφ : StrictConvexOn ℝ C φ)
    (hdiff : ∀ y ∈ intrinsicInterior ℝ C, DifferentiableAt ℝ φ y)
    (hd : IsDivergenceOn C d) (hIE : InformationEquivalence C φ d) :
    ∀ x ∈ C, ∀ y ∈ intrinsicInterior ℝ C, d x y = bregmanDivergence φ x y := by
  intro x hx y hy
  rw [thm_main hφ (fun z hz ↦ (hdiff z hz).differentiableWithinAt) hd hIE x hx y hy,
    bregmanDivOn_eq_bregmanDivergence (subset_affineSpan ℝ C hx)
      (subset_affineSpan ℝ C (intrinsicInterior_subset hy)) (hdiff y hy)]

/-- Main characterization theorem in a Hilbert space `H`, expressed using `gradient φ y` when
`φ` is Fréchet differentiable on `intrinsicInterior ℝ C`. -/
theorem thm_main_gradient {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {C : Set H} {φ : H → ℝ} {d : H → H → ℝ}
    (hφ : StrictConvexOn ℝ C φ)
    (hdiff : ∀ y ∈ intrinsicInterior ℝ C, DifferentiableAt ℝ φ y)
    (hd : IsDivergenceOn C d) (hIE : InformationEquivalence C φ d) :
    ∀ x ∈ C, ∀ y ∈ intrinsicInterior ℝ C, d x y = φ x - φ y - ⟪gradient φ y, x - y⟫_ℝ := by
  intro x hx y hy
  rw [thm_main hφ (fun z hz ↦ (hdiff z hz).differentiableWithinAt) hd hIE x hx y hy,
    bregmanDivOn_eq_sub_inner_gradient (subset_affineSpan ℝ C hx)
      (subset_affineSpan ℝ C (intrinsicInterior_subset hy)) (hdiff y hy)]

end MainTheorem

end Papers.arxiv_2501_02104
