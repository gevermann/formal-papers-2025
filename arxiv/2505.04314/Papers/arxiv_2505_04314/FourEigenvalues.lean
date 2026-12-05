module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiping Liu, Heng Zhang, "Monotonic
   normalized heat diffusion for distance-regular graphs with classical parameters of diameter
   $3$", arXiv:2505.04314, https://arxiv.org/abs/2505.04314, DOI:
   https://doi.org/10.1007/s00373-025-02969-8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DistanceRegular
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2505_04314.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Four-Eigenvalue Monotonicity Criterion and Distance-Regular Spectral Formulas

This module formalizes the formal scalar Wronskian identity, the sufficient condition for
monotonic normalized heat diffusion on connected regular graphs with four distinct Laplacian
eigenvalues, the bipartite four-eigenvalue spectral relations, and the distance-regular formulas
for $L^2$, $\Delta_i$, and $\Delta_{ij}$ from Sections 3 and 4 of Liu and Zhang
(`arXiv:2505.04314`), under standard Lean axioms.

## Source correspondence

Corresponds to `main.tex`:
- `\label{identity}`,
  Remark 2 (`main.tex:493-546`): `formalDelta`, `formalWronskian`, `formalDelta_part_eq`,
  `formalWronskian_part_eq`, `formalDelta_wronskian_identity`, `spectralDelta_wronskian_identity`.
- `\label{condition}` (`main.tex:549-635`): `monotoneOn_normalizedHeatKernel_case_one`,
  `monotoneOn_normalizedHeatKernel_case_two`, `monotoneOn_normalizedHeatKernel_case_three`,
  `monotoneOn_normalizedHeatKernel_of_four_eigenvalues`.
- Remark 4 (`main.tex:651-654`): `bipartite_mem_lapSpectrumFinset_iff`,
  `bipartite_four_eigenvalues_relations`, `bipartite_lapMatrix_sq_of_adj`,
  `bipartite_lapMatrix_sq_sub_mul_nonneg`.
- `\label{prop:L^2}`, `\label{eq:Deltaij_simple}`
  (`main.tex:666-690, 778-785, 951-972`): `lapMatrix_sq_of_isDistanceRegular`,
  `spectralDelta_of_isDistanceRegular`, `spectralWronskian_scaled_of_isDistanceRegular`.

## Formalization Notes

None.
-/

public section

open SimpleGraph
open scoped Matrix

namespace Papers.arxiv_2505_04314

/-! ### 1. Formal Scalar Algebraic Identity for $\Delta_i$ and $\Delta_{ij}$ -/

/-- Formal Lagrange expression for $\Delta_\mu(u, v)$ at scalars `d, x, y` and roots `μ, ν, ρ`. -/
noncomputable def formalDelta (d x y μ ν ρ : ℝ) : ℝ :=
  lagrangeCoeff μ ν ρ * (d ^ 2 + d - y + (x - d) * (ν + ρ) + ν * ρ)

/-- Unapplied definitional expansion of `formalDelta`. -/
theorem formalDelta_def : formalDelta = fun d x y μ ν ρ ↦
    lagrangeCoeff μ ν ρ * (d ^ 2 + d - y + (x - d) * (ν + ρ) + ν * ρ) := by rfl

/-- Pointwise evaluation of `formalDelta`. -/
@[simp, grind =] theorem formalDelta_apply (d x y μ ν ρ : ℝ) : formalDelta d x y μ ν ρ =
    lagrangeCoeff μ ν ρ * (d ^ 2 + d - y + (x - d) * (ν + ρ) + ν * ρ) := by rfl

/-- Formal Lagrange expression for $\Delta_{\mu,\nu}(u, v)$ at scalars `n, d, x, y` and `ρ`. -/
noncomputable def formalWronskian (n d x y μ ν ρ : ℝ) : ℝ :=
  lagrangeCoeff μ ν ρ * lagrangeCoeff ν μ ρ * (ν - μ) *
    ((d + (1 - n) / n * ρ) * y - (d ^ 2 + d + (1 - n) / n * ρ ^ 2) * x -
      1 / n * ((d ^ 2 + d) * ρ - d * ρ ^ 2))

/-- Unapplied definitional expansion of `formalWronskian`. -/
theorem formalWronskian_def : formalWronskian = fun n d x y μ ν ρ ↦
    lagrangeCoeff μ ν ρ * lagrangeCoeff ν μ ρ * (ν - μ) *
      ((d + (1 - n) / n * ρ) * y - (d ^ 2 + d + (1 - n) / n * ρ ^ 2) * x -
        1 / n * ((d ^ 2 + d) * ρ - d * ρ ^ 2)) := by rfl

/-- Pointwise evaluation of `formalWronskian`. -/
@[simp, grind =] theorem formalWronskian_apply (n d x y μ ν ρ : ℝ) :
    formalWronskian n d x y μ ν ρ = lagrangeCoeff μ ν ρ * lagrangeCoeff ν μ ρ * (ν - μ) *
      ((d + (1 - n) / n * ρ) * y - (d ^ 2 + d + (1 - n) / n * ρ ^ 2) * x -
        1 / n * ((d ^ 2 + d) * ρ - d * ρ ^ 2)) := by rfl

/-- Skew-symmetry of `formalWronskian` when swapping `μ` and `ν`. -/
theorem formalWronskian_swap (n d x y μ ν ρ : ℝ) :
    formalWronskian n d x y ν μ ρ = -formalWronskian n d x y μ ν ρ := by
  simp only [formalWronskian_apply]; ring

/-- Partial-fraction reduction of the weighted sum of the three formal $\Delta$-quantities. -/
theorem formalDelta_part_eq {n : ℝ} (d x y : ℝ) {μᵢ μⱼ μₖ : ℝ}
    (hn : n ≠ 0) (hij : μᵢ ≠ μⱼ) (hik : μᵢ ≠ μₖ) (hjk : μⱼ ≠ μₖ) :
    (μᵢ * μⱼ / n) * formalDelta d x y μᵢ μⱼ μₖ + (μⱼ * μᵢ / n) * formalDelta d x y μⱼ μᵢ μₖ +
      (μₖ * (μᵢ + μⱼ - μₖ) / n) * formalDelta d x y μₖ μᵢ μⱼ =
      -(1 / n) * (d + d ^ 2 - y + (x - d) * (μᵢ + μⱼ)) := by
  simp only [formalDelta_apply, lagrangeCoeff_apply]
  field_simp [hn, sub_ne_zero.mpr hij.symm, sub_ne_zero.mpr hik.symm, sub_ne_zero.mpr hij,
    sub_ne_zero.mpr hjk.symm, sub_ne_zero.mpr hik, sub_ne_zero.mpr hjk]; ring

/-- Partial-fraction reduction of the weighted sum of two formal Wronskian terms. -/
theorem formalWronskian_part_eq {n : ℝ} (d x y : ℝ) {μᵢ μⱼ μₖ : ℝ}
    (hn : n ≠ 0) (hij : μᵢ ≠ μⱼ) (hik : μᵢ ≠ μₖ) (hjk : μⱼ ≠ μₖ) :
    -(μₖ - μᵢ) * (μₖ - μⱼ) *
        (formalWronskian n d x y μᵢ μₖ μⱼ + formalWronskian n d x y μⱼ μₖ μᵢ) =
      1 / n * (-(1 - n) * (y - x * (μᵢ + μⱼ)) + d ^ 2 + d - d * (μᵢ + μⱼ)) := by
  simp only [formalWronskian_apply, lagrangeCoeff_apply]
  field_simp [hn, sub_ne_zero.mpr hij.symm, sub_ne_zero.mpr hik.symm, sub_ne_zero.mpr hij,
    sub_ne_zero.mpr hjk.symm, sub_ne_zero.mpr hik, sub_ne_zero.mpr hjk]; ring

/-- **Formal scalar Wronskian identity**: for `n ≠ 0`, arbitrary real scalars `d, x, y`, and
pairwise distinct `μᵢ, μⱼ, μₖ`, the formal sum equals `y - x * (μᵢ + μⱼ)`. -/
theorem formalDelta_wronskian_identity {n d x y μᵢ μⱼ μₖ : ℝ}
    (hn : n ≠ 0) (hij : μᵢ ≠ μⱼ) (hik : μᵢ ≠ μₖ) (hjk : μⱼ ≠ μₖ) :
    (μᵢ * μⱼ / n) * formalDelta d x y μᵢ μⱼ μₖ + (μⱼ * μᵢ / n) * formalDelta d x y μⱼ μᵢ μₖ +
      (μₖ * (μᵢ + μⱼ - μₖ) / n) * formalDelta d x y μₖ μᵢ μⱼ -
      (μₖ - μᵢ) * (μₖ - μⱼ) *
        (formalWronskian n d x y μᵢ μₖ μⱼ + formalWronskian n d x y μⱼ μₖ μᵢ) =
      y - x * (μᵢ + μⱼ) := by
  have h1 := formalDelta_part_eq d x y hn hij hik hjk
  have h2 := formalWronskian_part_eq d x y hn hij hik hjk
  have h3 : -(1 / n) * (d + d ^ 2 - y + (x - d) * (μᵢ + μⱼ)) +
      1 / n * (-(1 - n) * (y - x * (μᵢ + μⱼ)) + d ^ 2 + d - d * (μᵢ + μⱼ)) =
      y - x * (μᵢ + μⱼ) := by field_simp [hn]; ring
  linear_combination h1 + h2 + h3

private lemma ne_and_not_adj_of_two_le_dist {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : 2 ≤ G.dist u v) : u ≠ v ∧ ¬ G.Adj u v :=
  ⟨by rintro rfl; simp at h, fun hadj ↦ by rw [dist_eq_one_iff_adj.mpr hadj] at h; omega⟩

section GraphResults

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Graph-level spectral $\Delta$-Wronskian identity** on a connected `d`-regular graph with
four distinct Laplacian eigenvalues `0, μᵢ, μⱼ, μₖ` and distinct vertices `u ≠ v`. -/
theorem spectralDelta_wronskian_identity {d : ℕ} (hG : G.Connected) (hreg : G.IsRegularOfDegree d)
    {μᵢ μⱼ μₖ : ℝ} (hi0 : μᵢ ≠ 0) (hj0 : μⱼ ≠ 0) (hk0 : μₖ ≠ 0)
    (hij : μᵢ ≠ μⱼ) (hik : μᵢ ≠ μₖ) (hjk : μⱼ ≠ μₖ)
    (hspec : G.lapSpectrumFinset = {0, μᵢ, μⱼ, μₖ}) {u v : V} (huv : u ≠ v) :
    (μᵢ * μⱼ / (Fintype.card V : ℝ)) * spectralDelta G μᵢ u v +
      (μⱼ * μᵢ / (Fintype.card V : ℝ)) * spectralDelta G μⱼ u v +
      (μₖ * (μᵢ + μⱼ - μₖ) / (Fintype.card V : ℝ)) * spectralDelta G μₖ u v -
      (μₖ - μᵢ) * (μₖ - μⱼ) *
        (spectralWronskian G μᵢ μₖ u v + spectralWronskian G μⱼ μₖ u v) =
      ((G.lapMatrix ℝ) ^ 2) u v - G.lapMatrix ℝ u v * (μᵢ + μⱼ) := by
  have : Nonempty V := ⟨u⟩
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hj : G.lapSpectrumFinset = {0, μⱼ, μᵢ, μₖ} := by rw [hspec]; ext w; simp; tauto
  have hk : G.lapSpectrumFinset = {0, μₖ, μᵢ, μⱼ} := by rw [hspec]; ext w; simp; tauto
  have hik' : G.lapSpectrumFinset = {0, μᵢ, μₖ, μⱼ} := by rw [hspec]; ext w; simp; tauto
  have hjk' : G.lapSpectrumFinset = {0, μⱼ, μₖ, μᵢ} := by rw [hspec]; ext w; simp; tauto
  rw [spectralDelta_eq_lagrange hG hreg hi0 hj0 hk0 hij hik hjk hspec huv,
    spectralDelta_eq_lagrange hG hreg hj0 hi0 hk0 hij.symm hjk hik hj huv,
    spectralDelta_eq_lagrange hG hreg hk0 hi0 hj0 hik.symm hjk.symm hij hk huv,
    spectralWronskian_eq_lagrange hG hreg hi0 hk0 hj0 hik hij hjk.symm hik' huv,
    spectralWronskian_eq_lagrange hG hreg hj0 hk0 hi0 hjk hij.symm hik.symm hjk' huv]
  simpa only [formalDelta_apply, formalWronskian_apply] using
    formalDelta_wronskian_identity (d := (d : ℝ)) (x := G.lapMatrix ℝ u v)
      (y := ((G.lapMatrix ℝ) ^ 2) u v) hn hij hik hjk

/-! ### 2. Sufficient Condition for Four-Eigenvalue Regular Graphs -/

private lemma hasDerivAt_const_mul_exp (c a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * Real.exp (s * a)) (c * a * Real.exp (t * a)) t := by
  have h := (((hasDerivAt_id' t).mul_const a).exp).const_mul c
  rwa [show c * (Real.exp (t * a) * (1 * a)) = c * a * Real.exp (t * a) by ring] at h

private lemma exp_add_sub_mul (s a b : ℝ) :
    Real.exp (s * a) * Real.exp (-s * b) = Real.exp (s * (a - b)) := by
  rw [← Real.exp_add]; congr 1; ring

private lemma mul_le_mul_exp_of_sign {p q t : ℝ} (ht : 0 ≤ t)
    (hpq : (0 ≤ p ∧ 0 ≤ q) ∨ (p ≤ 0 ∧ q ≤ 0)) : p ≤ p * Real.exp (t * q) := by
  rcases hpq with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · exact le_mul_of_one_le_right hp (Real.one_le_exp (mul_nonneg ht hq))
  · have hexp := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht hq); nlinarith

private lemma nonneg_of_exp_mul_eq_sum5_const {h : ℝ → ℝ} (S σ : ℝ)
    (c₁ a₁ c₂ a₂ c₃ a₃ c₄ a₄ c₅ c₆ : ℝ) (hh0 : 0 ≤ h 0)
    (heq : ∀ t : ℝ, Real.exp (t * S) * h t = c₁ * Real.exp (t * a₁) + c₂ * Real.exp (t * a₂) +
      c₃ * Real.exp (t * a₃) + c₄ * Real.exp (t * a₄) + c₅ * Real.exp (t * σ) + c₆)
    (hs1 : 0 ≤ c₁ * a₁ ∧ 0 ≤ a₁ - σ) (hs2 : 0 ≤ c₂ * a₂ ∧ 0 ≤ a₂ - σ)
    (hs3 : 0 ≤ c₃ * a₃ ∧ 0 ≤ a₃ - σ)
    (hs4 : (0 ≤ c₄ * a₄ ∧ 0 ≤ a₄ - σ) ∨ (c₄ * a₄ ≤ 0 ∧ a₄ - σ ≤ 0))
    (hbase : 0 ≤ c₁ * a₁ + c₂ * a₂ + c₃ * a₃ + c₄ * a₄ + c₅ * σ) : ∀ t ≥ 0, 0 ≤ h t := by
  let F : ℝ → ℝ := fun t ↦ Real.exp (t * S) * h t
  let F' : ℝ → ℝ := fun t ↦ c₁ * a₁ * Real.exp (t * a₁) + c₂ * a₂ * Real.exp (t * a₂) +
    c₃ * a₃ * Real.exp (t * a₃) + c₄ * a₄ * Real.exp (t * a₄) + c₅ * σ * Real.exp (t * σ)
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (F' t) t := fun t ↦ by
    rw [show F = _ from funext heq]
    have hd := (((((hasDerivAt_const_mul_exp c₁ a₁ t).fun_add
      (hasDerivAt_const_mul_exp c₂ a₂ t)).fun_add (hasDerivAt_const_mul_exp c₃ a₃ t)).fun_add
      (hasDerivAt_const_mul_exp c₄ a₄ t)).fun_add (hasDerivAt_const_mul_exp c₅ σ t)).fun_add
      (hasDerivAt_const t c₆)
    rwa [add_zero] at hd
  have hF'_nn : ∀ t ≥ 0, 0 ≤ F' t := fun t ht ↦ by
    have re (a : ℝ) : Real.exp (-t * σ) * Real.exp (t * a) = Real.exp (t * (a - σ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have r5 : Real.exp (-t * σ) * Real.exp (t * σ) = 1 := by rw [re, sub_self, mul_zero]; simp
    have hscale : Real.exp (-t * σ) * F' t =
        c₁ * a₁ * Real.exp (t * (a₁ - σ)) + c₂ * a₂ * Real.exp (t * (a₂ - σ)) +
          c₃ * a₃ * Real.exp (t * (a₃ - σ)) + c₄ * a₄ * Real.exp (t * (a₄ - σ)) + c₅ * σ := by
      dsimp [F']; linear_combination c₁ * a₁ * re a₁ + c₂ * a₂ * re a₂ + c₃ * a₃ * re a₃ +
        c₄ * a₄ * re a₄ + c₅ * σ * r5
    have ht1 := mul_le_mul_exp_of_sign ht (Or.inl hs1)
    have ht2 := mul_le_mul_exp_of_sign ht (Or.inl hs2)
    have ht3 := mul_le_mul_exp_of_sign ht (Or.inl hs3)
    have ht4 := mul_le_mul_exp_of_sign ht hs4
    exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ Real.exp (-t * σ) * F' t) (Real.exp_pos _)
  have hmono := monotoneOn_Ici_of_hasDerivAt_nonneg (fun t _ ↦ hF_deriv t) hF'_nn
  intro t ht
  have hF0 : 0 ≤ F 0 := by dsimp [F]; rw [zero_mul, Real.exp_zero, one_mul]; exact hh0
  exact nonneg_of_mul_nonneg_right
    (hF0.trans (hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht)) (Real.exp_pos _)

private lemma monotoneOn_of_four_eig_branch (hG : G.Connected) {μ₁ μ₂ μ₃ : ℝ}
    (h01 : 0 < μ₁) (h12 : μ₁ < μ₂) (h23 : μ₂ < μ₃)
    (hspec : G.lapSpectrumFinset = {0, μ₁, μ₂, μ₃}) {u v : V} (huv : u ≠ v)
    (hΔ1 : 0 ≤ spectralDelta G μ₁ u v) (hΔ2 : 0 ≤ spectralDelta G μ₂ u v)
    (hΔ3 : 0 ≤ spectralDelta G μ₃ u v) (S σ c₄ a₄ c₅ c₆ : ℝ)
    (ha : 0 ≤ S - μ₁ ∧ σ ≤ S - μ₁ ∧ 0 ≤ S - μ₂ ∧ σ ≤ S - μ₂ ∧ 0 ≤ S - μ₃ ∧ σ ≤ S - μ₃)
    (hs4 : (0 ≤ c₄ * a₄ ∧ 0 ≤ a₄ - σ) ∨ (c₄ * a₄ ≤ 0 ∧ a₄ - σ ≤ 0))
    (hw : ∀ t : ℝ, (μ₂ - μ₁) * spectralWronskian G μ₁ μ₂ u v * Real.exp (t * (S - (μ₁ + μ₂))) +
      (μ₃ - μ₁) * spectralWronskian G μ₁ μ₃ u v * Real.exp (t * (S - (μ₁ + μ₃))) +
      (μ₃ - μ₂) * spectralWronskian G μ₂ μ₃ u v * Real.exp (t * (S - (μ₂ + μ₃))) =
      c₄ * Real.exp (t * a₄) + c₅ * Real.exp (t * σ) + c₆)
    (hbase : 0 ≤ (μ₁ / Fintype.card V) * spectralDelta G μ₁ u v * (S - μ₁) +
      (μ₂ / Fintype.card V) * spectralDelta G μ₂ u v * (S - μ₂) +
      (μ₃ / Fintype.card V) * spectralDelta G μ₃ u v * (S - μ₃) + c₄ * a₄ + c₅ * σ) :
    MonotoneOn (fun t : ℝ ↦ G.normalizedHeatKernel t u v) (Set.Ici 0) := by
  have : Nonempty V := ⟨u⟩
  have hd {μ a : ℝ} (hμ : 0 ≤ μ) (hΔ : 0 ≤ spectralDelta G μ u v) (ha : 0 ≤ a) :
      0 ≤ (μ / Fintype.card V) * spectralDelta G μ u v * a :=
    mul_nonneg (mul_nonneg (div_nonneg hμ (Nat.cast_nonneg _)) hΔ) ha
  rw [monotoneOn_normalizedHeatKernel_iff_heatRatioDerivNum_nonneg]
  refine nonneg_of_exp_mul_eq_sum5_const S σ
    ((μ₁ / Fintype.card V) * spectralDelta G μ₁ u v) (S - μ₁)
    ((μ₂ / Fintype.card V) * spectralDelta G μ₂ u v) (S - μ₂)
    ((μ₃ / Fintype.card V) * spectralDelta G μ₃ u v) (S - μ₃) c₄ a₄ c₅ c₆
    (heatRatioDerivNum_zero_nonneg G huv) (fun t ↦ ?_)
    ⟨hd h01.le hΔ1 ha.1, sub_nonneg.mpr ha.2.1⟩
    ⟨hd (by linarith) hΔ2 ha.2.2.1, sub_nonneg.mpr ha.2.2.2.1⟩
    ⟨hd (by linarith) hΔ3 ha.2.2.2.2.1, sub_nonneg.mpr ha.2.2.2.2.2⟩ hs4 hbase
  rw [heatRatioDerivNum_eq_four_eigenvalues hG h01 h12 h23 hspec u v t]
  linear_combination
    (μ₁ / (Fintype.card V : ℝ)) * spectralDelta G μ₁ u v * exp_add_sub_mul t S μ₁ +
    (μ₂ / (Fintype.card V : ℝ)) * spectralDelta G μ₂ u v * exp_add_sub_mul t S μ₂ +
    (μ₃ / (Fintype.card V : ℝ)) * spectralDelta G μ₃ u v * exp_add_sub_mul t S μ₃ +
    (μ₂ - μ₁) * spectralWronskian G μ₁ μ₂ u v * exp_add_sub_mul t S (μ₁ + μ₂) +
    (μ₃ - μ₁) * spectralWronskian G μ₁ μ₃ u v * exp_add_sub_mul t S (μ₁ + μ₃) +
    (μ₃ - μ₂) * spectralWronskian G μ₂ μ₃ u v * exp_add_sub_mul t S (μ₂ + μ₃) + hw t

/-- First sufficient branch: $L^2(u,v) - L(u,v)(\mu_2 + \mu_3) \ge 0$ and $\Delta_{12} \ge 0$. -/
theorem monotoneOn_normalizedHeatKernel_case_one {d : ℕ} (hG : G.Connected)
    (hreg : G.IsRegularOfDegree d) {μ₁ μ₂ μ₃ : ℝ} (h01 : 0 < μ₁) (h12 : μ₁ < μ₂) (h23 : μ₂ < μ₃)
    (hspec : G.lapSpectrumFinset = {0, μ₁, μ₂, μ₃}) {u v : V} (huv : u ≠ v)
    (hΔ1 : 0 ≤ spectralDelta G μ₁ u v) (hΔ2 : 0 ≤ spectralDelta G μ₂ u v)
    (hΔ3 : 0 ≤ spectralDelta G μ₃ u v)
    (hL : 0 ≤ ((G.lapMatrix ℝ) ^ 2) u v - G.lapMatrix ℝ u v * (μ₂ + μ₃))
    (hW12 : 0 ≤ spectralWronskian G μ₁ μ₂ u v) :
    MonotoneOn (fun t : ℝ ↦ G.normalizedHeatKernel t u v) (Set.Ici 0) := by
  have hspec231 : G.lapSpectrumFinset = {0, μ₂, μ₃, μ₁} := by rw [hspec]; ext w; simp; tauto
  have hid := spectralDelta_wronskian_identity hG hreg (ne_of_gt (h01.trans h12))
    (ne_of_gt ((h01.trans h12).trans h23)) (ne_of_gt h01) (ne_of_lt h23) (ne_of_gt h12)
    (ne_of_gt (h12.trans h23)) hspec231 huv
  rw [spectralWronskian_swap G μ₁ μ₂, spectralWronskian_swap G μ₁ μ₃] at hid
  exact monotoneOn_of_four_eig_branch hG h01 h12 h23 hspec huv hΔ1 hΔ2 hΔ3 (μ₂ + μ₃)
    ((μ₂ + μ₃) - (μ₁ + μ₃)) ((μ₂ - μ₁) * spectralWronskian G μ₁ μ₂ u v)
    ((μ₂ + μ₃) - (μ₁ + μ₂)) ((μ₃ - μ₁) * spectralWronskian G μ₁ μ₃ u v)
    ((μ₃ - μ₂) * spectralWronskian G μ₂ μ₃ u v) (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith)
    (Or.inl ⟨mul_nonneg (mul_nonneg (by linarith) hW12) (by linarith), by linarith⟩)
    (fun t ↦ by rw [sub_self, mul_zero, Real.exp_zero, mul_one])
    (by refine hL.trans_eq ?_; rw [← hid]; ring)

/-- Second sufficient branch: $L^2(u,v) - L(u,v)(\mu_1 + \mu_2) \ge 0$, $\Delta_{13} \le 0$, and
$\mu_1 + \mu_2 - \mu_3 \ge 0$. -/
theorem monotoneOn_normalizedHeatKernel_case_two {d : ℕ} (hG : G.Connected)
    (hreg : G.IsRegularOfDegree d) {μ₁ μ₂ μ₃ : ℝ} (h01 : 0 < μ₁) (h12 : μ₁ < μ₂) (h23 : μ₂ < μ₃)
    (hspec : G.lapSpectrumFinset = {0, μ₁, μ₂, μ₃}) {u v : V} (huv : u ≠ v)
    (hΔ1 : 0 ≤ spectralDelta G μ₁ u v) (hΔ2 : 0 ≤ spectralDelta G μ₂ u v)
    (hΔ3 : 0 ≤ spectralDelta G μ₃ u v)
    (hL : 0 ≤ ((G.lapMatrix ℝ) ^ 2) u v - G.lapMatrix ℝ u v * (μ₁ + μ₂))
    (hW13 : spectralWronskian G μ₁ μ₃ u v ≤ 0) (hsum : 0 ≤ μ₁ + μ₂ - μ₃) :
    MonotoneOn (fun t : ℝ ↦ G.normalizedHeatKernel t u v) (Set.Ici 0) := by
  have hid := spectralDelta_wronskian_identity hG hreg (ne_of_gt h01) (ne_of_gt (h01.trans h12))
    (ne_of_gt ((h01.trans h12).trans h23)) (ne_of_lt h12) (ne_of_lt (h12.trans h23))
    (ne_of_lt h23) hspec huv
  exact monotoneOn_of_four_eig_branch hG h01 h12 h23 hspec huv hΔ1 hΔ2 hΔ3 (μ₁ + μ₂)
    ((μ₁ + μ₂) - (μ₂ + μ₃)) ((μ₃ - μ₁) * spectralWronskian G μ₁ μ₃ u v)
    ((μ₁ + μ₂) - (μ₁ + μ₃)) ((μ₃ - μ₂) * spectralWronskian G μ₂ μ₃ u v)
    ((μ₂ - μ₁) * spectralWronskian G μ₁ μ₂ u v) (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith)
    (Or.inl ⟨mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) hW13) (by linarith), by linarith⟩)
    (fun t ↦ by rw [sub_self, mul_zero, Real.exp_zero]; ring)
    (by refine hL.trans_eq ?_; rw [← hid]; ring)

/-- Third sufficient branch: $L^2(u,v) - L(u,v)(\mu_1 + \mu_3) \ge 0$, $\Delta_{23} \ge 0$, and
$\mu_1 + \mu_2 - \mu_3 \ge 0$. -/
theorem monotoneOn_normalizedHeatKernel_case_three {d : ℕ} (hG : G.Connected)
    (hreg : G.IsRegularOfDegree d) {μ₁ μ₂ μ₃ : ℝ} (h01 : 0 < μ₁) (h12 : μ₁ < μ₂) (h23 : μ₂ < μ₃)
    (hspec : G.lapSpectrumFinset = {0, μ₁, μ₂, μ₃}) {u v : V} (huv : u ≠ v)
    (hΔ1 : 0 ≤ spectralDelta G μ₁ u v) (hΔ2 : 0 ≤ spectralDelta G μ₂ u v)
    (hΔ3 : 0 ≤ spectralDelta G μ₃ u v)
    (hL : 0 ≤ ((G.lapMatrix ℝ) ^ 2) u v - G.lapMatrix ℝ u v * (μ₁ + μ₃))
    (hW23 : 0 ≤ spectralWronskian G μ₂ μ₃ u v) (hsum : 0 ≤ μ₁ + μ₂ - μ₃) :
    MonotoneOn (fun t : ℝ ↦ G.normalizedHeatKernel t u v) (Set.Ici 0) := by
  have hspec132 : G.lapSpectrumFinset = {0, μ₁, μ₃, μ₂} := by rw [hspec]; ext w; simp; tauto
  have hid := spectralDelta_wronskian_identity hG hreg (ne_of_gt h01)
    (ne_of_gt ((h01.trans h12).trans h23)) (ne_of_gt (h01.trans h12))
    (ne_of_lt (h12.trans h23)) (ne_of_lt h12) (ne_of_gt h23) hspec132 huv
  rw [spectralWronskian_swap G μ₂ μ₃] at hid
  exact monotoneOn_of_four_eig_branch hG h01 h12 h23 hspec huv hΔ1 hΔ2 hΔ3 (μ₁ + μ₃)
    ((μ₁ + μ₃) - (μ₁ + μ₂)) ((μ₃ - μ₂) * spectralWronskian G μ₂ μ₃ u v)
    ((μ₁ + μ₃) - (μ₂ + μ₃)) ((μ₂ - μ₁) * spectralWronskian G μ₁ μ₂ u v)
    ((μ₃ - μ₁) * spectralWronskian G μ₁ μ₃ u v) (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith)
    (Or.inr ⟨mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) hW23) (by linarith),
      by linarith⟩)
    (fun t ↦ by rw [sub_self, mul_zero, Real.exp_zero]; ring)
    (by refine hL.trans_eq ?_; rw [← hid]; ring)

/-- **Four-eigenvalue monotonicity criterion** on connected `d`-regular graphs. -/
theorem monotoneOn_normalizedHeatKernel_of_four_eigenvalues {d : ℕ} (hG : G.Connected)
    (hreg : G.IsRegularOfDegree d) {μ₁ μ₂ μ₃ : ℝ} (h01 : 0 < μ₁) (h12 : μ₁ < μ₂) (h23 : μ₂ < μ₃)
    (hspec : G.lapSpectrumFinset = {0, μ₁, μ₂, μ₃}) {u v : V} (huv : u ≠ v)
    (hΔ1 : 0 ≤ spectralDelta G μ₁ u v) (hΔ2 : 0 ≤ spectralDelta G μ₂ u v)
    (hΔ3 : 0 ≤ spectralDelta G μ₃ u v)
    (hcond :
      (0 ≤ ((G.lapMatrix ℝ) ^ 2) u v - G.lapMatrix ℝ u v * (μ₂ + μ₃) ∧
        0 ≤ spectralWronskian G μ₁ μ₂ u v) ∨
      (0 ≤ ((G.lapMatrix ℝ) ^ 2) u v - G.lapMatrix ℝ u v * (μ₁ + μ₂) ∧
        spectralWronskian G μ₁ μ₃ u v ≤ 0 ∧ 0 ≤ μ₁ + μ₂ - μ₃) ∨
      (0 ≤ ((G.lapMatrix ℝ) ^ 2) u v - G.lapMatrix ℝ u v * (μ₁ + μ₃) ∧
        0 ≤ spectralWronskian G μ₂ μ₃ u v ∧ 0 ≤ μ₁ + μ₂ - μ₃)) :
    MonotoneOn (fun t : ℝ ↦ G.normalizedHeatKernel t u v) (Set.Ici 0) := by
  rcases hcond with ⟨hL, hW12⟩ | ⟨hL, hW13, hsum⟩ | ⟨hL, hW23, hsum⟩
  · exact monotoneOn_normalizedHeatKernel_case_one hG hreg h01 h12 h23 hspec huv hΔ1 hΔ2 hΔ3
      hL hW12
  · exact monotoneOn_normalizedHeatKernel_case_two hG hreg h01 h12 h23 hspec huv hΔ1 hΔ2 hΔ3
      hL hW13 hsum
  · exact monotoneOn_normalizedHeatKernel_case_three hG hreg h01 h12 h23 hspec huv hΔ1 hΔ2 hΔ3
      hL hW23 hsum

/-! ### 3. Regular Bipartite Graphs with Four Distinct Laplacian Eigenvalues -/

private lemma fin2_eq_zero_of_ne {a b : Fin 2} (ha : a ≠ 0) (hab : a ≠ b) : b = 0 := by
  fin_cases a <;> fin_cases b <;> simp_all

private lemma fin2_no_triangle {a b c : Fin 2} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) :
    False := by fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

private lemma mem_lapSpectrumFinset_two_mul_sub_of_mem {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hbip : G.IsBipartite) {μ : ℝ} (hμ : μ ∈ G.lapSpectrumFinset) :
    2 * (d : ℝ) - μ ∈ G.lapSpectrumFinset := by
  obtain ⟨c⟩ := hbip
  rw [G.mem_lapSpectrumFinset_iff, Submodule.ne_bot_iff] at hμ ⊢
  obtain ⟨x, hx_mem, hx_ne⟩ := hμ
  let s : V → ℝ := fun v ↦ if c v = 0 then 1 else -1
  have hs_adj : ∀ {v w}, G.Adj v w → s w = -s v := fun {v w} hadj ↦ by
    have hne := c.valid hadj; dsimp [s]
    by_cases hv : c v = 0
    · simp [hv, show c w ≠ 0 from fun h ↦ hne (hv.trans h.symm)]
    · simp [hv, fin2_eq_zero_of_ne hv hne]
  refine ⟨WithLp.toLp 2 (fun v ↦ s v * x v), ?_, fun hy0 ↦ hx_ne ?_⟩
  · rw [G.mem_lapEuclideanEigenspace_iff]; ext v
    have hxv := congrFun ((G.mem_lapEuclideanEigenspace_iff μ x).mp hx_mem) v
    simp only [Pi.smul_apply, smul_eq_mul] at hxv
    have hlap (g : V → ℝ) :
        (G.lapMatrix ℝ *ᵥ g) v = (d : ℝ) * g v - ∑ w : V, G.adjMatrix ℝ v w * g w := by
      rw [hreg.lapMatrix_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    change (G.lapMatrix ℝ *ᵥ fun w ↦ s w * x w) v = (2 * (d : ℝ) - μ) * (s v * x v)
    rw [hlap] at hxv; rw [hlap]
    have hsum : ∑ w : V, G.adjMatrix ℝ v w * (s w * x w) =
        -s v * ∑ w : V, G.adjMatrix ℝ v w * x w := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hadj : G.Adj v w
      · rw [hs_adj hadj]; ring
      · simp [adjMatrix_apply, hadj]
    rw [hsum]; linear_combination -s v * hxv
  · ext v
    have hfv : s v * x v = 0 := by simpa using congrArg (fun z : EuclideanSpace ℝ V ↦ z v) hy0
    have hs_sq : s v * s v = 1 := by dsimp [s]; split_ifs <;> ring
    simp only [WithLp.ofLp_zero, Pi.zero_apply]; linear_combination s v * hfv - x v * hs_sq

/-- On a `d`-regular bipartite finite simple graph, `μ ∈ sp(L) ↔ 2 * d - μ ∈ sp(L)`. -/
theorem bipartite_mem_lapSpectrumFinset_iff {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hbip : G.IsBipartite) (μ : ℝ) :
    μ ∈ G.lapSpectrumFinset ↔ 2 * (d : ℝ) - μ ∈ G.lapSpectrumFinset := by
  refine ⟨mem_lapSpectrumFinset_two_mul_sub_of_mem hreg hbip, fun h ↦ ?_⟩
  have h' := mem_lapSpectrumFinset_two_mul_sub_of_mem hreg hbip h
  rwa [show 2 * (d : ℝ) - (2 * (d : ℝ) - μ) = μ by ring] at h'

/-- On a connected `d`-regular bipartite graph with Laplacian eigenvalues `0 < μ₁ < μ₂ < μ₃`,
one has `μ₃ = 2 * d`, `μ₁ + μ₂ = 2 * d`, and `μ₁ + μ₂ - μ₃ = 0`. -/
theorem bipartite_four_eigenvalues_relations {d : ℕ} (hG : G.Connected)
    (hreg : G.IsRegularOfDegree d) (hbip : G.IsBipartite) {μ₁ μ₂ μ₃ : ℝ} (h01 : 0 < μ₁)
    (h12 : μ₁ < μ₂) (h23 : μ₂ < μ₃) (hspec : G.lapSpectrumFinset = {0, μ₁, μ₂, μ₃}) :
    μ₃ = 2 * (d : ℝ) ∧ μ₁ + μ₂ = 2 * (d : ℝ) ∧ μ₁ + μ₂ - μ₃ = 0 := by
  have : Nonempty V := hG.nonempty
  have hsym (μ : ℝ) (h : μ ∈ ({0, μ₁, μ₂, μ₃} : Finset ℝ)) :
      2 * (d : ℝ) - μ ∈ ({0, μ₁, μ₂, μ₃} : Finset ℝ) := by
    rwa [← hspec, ← bipartite_mem_lapSpectrumFinset_iff hreg hbip, hspec]
  have h2d : 2 * (d : ℝ) ∈ ({0, μ₁, μ₂, μ₃} : Finset ℝ) := by simpa using hsym 0 (by simp)
  have hnn := G.lapSpectrumFinset_nonneg (by rw [hspec]; exact hsym μ₃ (by simp))
  have h1_sym := hsym μ₁ (by simp); have h2_sym := hsym μ₂ (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h2d h1_sym h2_sym
  have h3_eq : μ₃ = 2 * (d : ℝ) := by rcases h2d with h | h | h | h <;> linarith
  have h12_eq : μ₁ + μ₂ = 2 * (d : ℝ) := by
    rcases h1_sym with ha | ha | ha | ha <;> rcases h2_sym with hb | hb | hb | hb <;> linarith
  exact ⟨h3_eq, h12_eq, by linarith⟩

/-- On a `d`-regular bipartite graph, adjacent vertices satisfy $L^2(u, v) = -2 d$. -/
theorem bipartite_lapMatrix_sq_of_adj {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hbip : G.IsBipartite) {u v : V} (hadj : G.Adj u v) :
    ((G.lapMatrix ℝ) ^ 2) u v = -2 * (d : ℝ) := by
  obtain ⟨c⟩ := hbip; rw [lapMatrix_sq_offDiag_of_regular hreg (G.ne_of_adj hadj)]
  have hsum0 : ∑ w ∈ (Finset.univ.erase u).erase v,
      G.adjMatrix ℝ u w * G.adjMatrix ℝ w v = 0 := Finset.sum_eq_zero fun w _ ↦ by
    by_cases huw : G.Adj u w
    · by_cases hwv : G.Adj w v
      · exact False.elim (fin2_no_triangle (c.valid hadj) (c.valid huw) (c.valid hwv).symm)
      · simp [adjMatrix_apply, hwv]
    · simp [adjMatrix_apply, huw]
  rw [show G.adjMatrix ℝ u v = 1 by simp [adjMatrix_apply, hadj], hsum0]; ring

/-- On a connected `d`-regular bipartite graph with Laplacian eigenvalues `0 < μ₁ < μ₂ < μ₃`,
all three $L^2(u, v) - L(u, v)(\mu_i + \mu_j) \ge 0$ conditions hold for every `u ≠ v`. -/
theorem bipartite_lapMatrix_sq_sub_mul_nonneg {d : ℕ} (hG : G.Connected)
    (hreg : G.IsRegularOfDegree d) (hbip : G.IsBipartite) {μ₁ μ₂ μ₃ : ℝ} (h01 : 0 < μ₁)
    (h12 : μ₁ < μ₂) (h23 : μ₂ < μ₃) (hspec : G.lapSpectrumFinset = {0, μ₁, μ₂, μ₃})
    {u v : V} (huv : u ≠ v) :
    0 ≤ ((G.lapMatrix ℝ) ^ 2) u v - G.lapMatrix ℝ u v * (μ₁ + μ₂) ∧
      0 ≤ ((G.lapMatrix ℝ) ^ 2) u v - G.lapMatrix ℝ u v * (μ₁ + μ₃) ∧
      0 ≤ ((G.lapMatrix ℝ) ^ 2) u v - G.lapMatrix ℝ u v * (μ₂ + μ₃) := by
  by_cases hadj : G.Adj u v
  · obtain ⟨h3, h12_sum, _⟩ := bipartite_four_eigenvalues_relations hG hreg hbip h01 h12 h23 hspec
    rw [bipartite_lapMatrix_sq_of_adj hreg hbip hadj, lapMatrix_of_adj hreg hadj]
    exact ⟨by linarith, by linarith, by linarith⟩
  · exact ⟨lapMatrix_sq_sub_mul_nonneg_of_not_adj hreg huv hadj (μ₁ + μ₂),
      lapMatrix_sq_sub_mul_nonneg_of_not_adj hreg huv hadj (μ₁ + μ₃),
      lapMatrix_sq_sub_mul_nonneg_of_not_adj hreg huv hadj (μ₂ + μ₃)⟩

/-! ### 4. Distance-Regular Formulas for $L^2$, $\Delta_\mu$, and $\Delta_{\mu,\nu}$ -/

private lemma sum_adjMatrix_mul_eq_neighborSphereCount_one (hG : G.Connected) {x y : V} :
    ∑ w ∈ (Finset.univ.erase x).erase y, G.adjMatrix ℝ x w * G.adjMatrix ℝ w y =
      (G.neighborSphereCount x y 1 : ℝ) := by
  rw [G.neighborSphereCount_eq_card_neighborSphereFinset]
  have hsub : G.neighborSphereFinset x y 1 ⊆ (Finset.univ.erase x).erase y := fun w hw ↦ by
    rw [hG.mem_neighborSphereFinset_iff, dist_eq_one_iff_adj] at hw
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hw.1).symm,
      Finset.mem_erase.mpr ⟨(G.ne_of_adj hw.2).symm, Finset.mem_univ w⟩⟩
  rw [← Finset.sum_subset hsub]
  · calc ∑ w ∈ G.neighborSphereFinset x y 1, G.adjMatrix ℝ x w * G.adjMatrix ℝ w y
        = ∑ _w ∈ G.neighborSphereFinset x y 1, (1 : ℝ) := Finset.sum_congr rfl fun w hw ↦ by
          rw [hG.mem_neighborSphereFinset_iff, dist_eq_one_iff_adj] at hw; simp [hw.2, hw.1.symm]
      _ = ((G.neighborSphereFinset x y 1).card : ℝ) := by simp
  · intro w _ hnot; rw [hG.mem_neighborSphereFinset_iff, dist_eq_one_iff_adj] at hnot
    by_cases hxw : G.Adj x w
    · simp [show ¬ G.Adj w y from fun h ↦ hnot ⟨h.symm, hxw⟩]
    · simp [hxw]

/-- **Squared-Laplacian entries on a distance-regular graph** at distances `0, 1, 2, ≥ 3`. -/
theorem lapMatrix_sq_of_isDistanceRegular {d D : ℕ} {arr : IntersectionArray D}
    (hDR : G.IsDistanceRegular d D arr) (x y : V) :
    (G.dist x y = 0 → ((G.lapMatrix ℝ) ^ 2) x y = (d : ℝ) ^ 2 + d) ∧
      (G.dist x y = 1 → ((G.lapMatrix ℝ) ^ 2) x y = -2 * (d : ℝ) + (arr.aVal d 1 : ℝ)) ∧
      (G.dist x y = 2 → ((G.lapMatrix ℝ) ^ 2) x y = (arr.cVal 2 : ℝ)) ∧
      (3 ≤ G.dist x y → ((G.lapMatrix ℝ) ^ 2) x y = 0) := by
  have hreg : G.IsRegularOfDegree d := hDR.isRegularOfDegree
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 ↦ ?_⟩
  · obtain rfl : x = y := hDR.connected.dist_eq_zero_iff.mp h0
    exact lapMatrix_sq_diag_of_regular hreg x
  · have hadj : G.Adj x y := dist_eq_one_iff_adj.mp h1
    rw [lapMatrix_sq_offDiag_of_regular hreg (G.ne_of_adj hadj),
      sum_adjMatrix_mul_eq_neighborSphereCount_one hDR.connected, hDR.aVal_spec h1]; simp [hadj]
  · obtain ⟨hxy, hnadj⟩ := ne_and_not_adj_of_two_le_dist h2.ge
    rw [lapMatrix_sq_offDiag_of_regular hreg hxy,
      sum_adjMatrix_mul_eq_neighborSphereCount_one hDR.connected,
      hDR.cVal_spec (by omega : 1 ≤ 2) h2]; simp [hnadj]
  · obtain ⟨hxy, hnadj⟩ := ne_and_not_adj_of_two_le_dist (Nat.le_of_succ_le h3)
    have hcount0 : G.neighborSphereCount x y 1 = 0 := by
      rw [G.neighborSphereCount_eq_card_neighborSphereFinset, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro w hw; rw [hDR.connected.mem_neighborSphereFinset_iff] at hw
      have hwy : G.dist w y = 1 := dist_eq_one_iff_adj.mpr hw.1.symm
      have htri : G.dist x y ≤ G.dist x w + G.dist w y := hDR.connected.dist_triangle; omega
    rw [lapMatrix_sq_offDiag_of_regular hreg hxy,
      sum_adjMatrix_mul_eq_neighborSphereCount_one hDR.connected, hcount0]; simp [hnadj]

/-- **Distance-regular formulas for $\Delta_\mu(u, v)$** at distances `1, 2, ≥ 3`. -/
theorem spectralDelta_of_isDistanceRegular {d D : ℕ} {arr : IntersectionArray D}
    (hDR : G.IsDistanceRegular d D arr) {μ ν ρ : ℝ}
    (hμ0 : μ ≠ 0) (hν0 : ν ≠ 0) (hρ0 : ρ ≠ 0) (hμν : μ ≠ ν) (hμρ : μ ≠ ρ) (hνρ : ν ≠ ρ)
    (hspec : G.lapSpectrumFinset = {0, μ, ν, ρ}) (u v : V) :
    (G.dist u v = 1 → spectralDelta G μ u v =
        lagrangeCoeff μ ν ρ * ((ν - d - 1) * (ρ - d - 1) + d - (arr.aVal d 1 : ℝ) - 1)) ∧
      (G.dist u v = 2 → spectralDelta G μ u v =
        lagrangeCoeff μ ν ρ * ((ν - d) * (ρ - d) + d - (arr.cVal 2 : ℝ))) ∧
      (3 ≤ G.dist u v → spectralDelta G μ u v =
        lagrangeCoeff μ ν ρ * ((ν - d) * (ρ - d) + d)) := by
  have hreg : G.IsRegularOfDegree d := hDR.isRegularOfDegree
  have hL2 := lapMatrix_sq_of_isDistanceRegular hDR u v
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 ↦ ?_⟩
  · have hadj : G.Adj u v := dist_eq_one_iff_adj.mp h1
    rw [spectralDelta_eq_lagrange hDR.connected hreg hμ0 hν0 hρ0 hμν hμρ hνρ hspec
      (G.ne_of_adj hadj), hL2.2.1 h1, lapMatrix_of_adj hreg hadj]; ring
  · obtain ⟨huv, hnadj⟩ := ne_and_not_adj_of_two_le_dist h2.ge
    rw [spectralDelta_eq_lagrange hDR.connected hreg hμ0 hν0 hρ0 hμν hμρ hνρ hspec huv,
      hL2.2.2.1 h2, lapMatrix_of_ne_of_not_adj hreg huv hnadj]; ring
  · obtain ⟨huv, hnadj⟩ := ne_and_not_adj_of_two_le_dist (Nat.le_of_succ_le h3)
    rw [spectralDelta_eq_lagrange hDR.connected hreg hμ0 hν0 hρ0 hμν hμρ hνρ hspec huv,
      hL2.2.2.2 h3, lapMatrix_of_ne_of_not_adj hreg huv hnadj]; ring

/-- **Distance-regular formulas for scaled $\Delta_{\mu,\nu}(u, v)$** at distances `1, 2, ≥ 3`. -/
theorem spectralWronskian_scaled_of_isDistanceRegular {d D : ℕ} {arr : IntersectionArray D}
    (hDR : G.IsDistanceRegular d D arr) {μ ν ρ : ℝ}
    (hμ0 : μ ≠ 0) (hν0 : ν ≠ 0) (hρ0 : ρ ≠ 0) (hμν : μ ≠ ν) (hμρ : μ ≠ ρ) (hνρ : ν ≠ ρ)
    (hspec : G.lapSpectrumFinset = {0, μ, ν, ρ}) (u v : V) :
    (G.dist u v = 1 → (Fintype.card V : ℝ) * spectralWronskian G μ ν u v /
          (lagrangeCoeff μ ν ρ * lagrangeCoeff ν μ ρ * (ν - μ)) =
        -((Fintype.card V : ℝ) - 1 - d) * ρ * (ρ - d - 1) +
          (((Fintype.card V : ℝ) - 1) * ρ - (Fintype.card V : ℝ) * d) * (arr.bVal 1 : ℝ)) ∧
      (G.dist u v = 2 → (Fintype.card V : ℝ) * spectralWronskian G μ ν u v /
          (lagrangeCoeff μ ν ρ * lagrangeCoeff ν μ ρ * (ν - μ)) =
        (d : ℝ) * ρ * (ρ - d - 1) -
          (((Fintype.card V : ℝ) - 1) * ρ - (Fintype.card V : ℝ) * d) * (arr.cVal 2 : ℝ)) ∧
      (3 ≤ G.dist u v → (Fintype.card V : ℝ) * spectralWronskian G μ ν u v /
          (lagrangeCoeff μ ν ρ * lagrangeCoeff ν μ ρ * (ν - μ)) =
        (d : ℝ) * ρ * (ρ - d - 1)) := by
  have : Nonempty V := ⟨u⟩
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hreg : G.IsRegularOfDegree d := hDR.isRegularOfDegree
  have hL2 := lapMatrix_sq_of_isDistanceRegular hDR u v
  have hc1 : lagrangeCoeff μ ν ρ ≠ 0 := by
    rw [lagrangeCoeff_apply]
    exact one_div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hμν.symm) (sub_ne_zero.mpr hμρ.symm))
  have hc2 : lagrangeCoeff ν μ ρ ≠ 0 := by
    rw [lagrangeCoeff_apply]
    exact one_div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hμν) (sub_ne_zero.mpr hνρ.symm))
  have hsc := mul_ne_zero (mul_ne_zero hc1 hc2) (sub_ne_zero.mpr hμν.symm)
  have hrew (huv : u ≠ v) :
      (Fintype.card V : ℝ) * spectralWronskian G μ ν u v /
          (lagrangeCoeff μ ν ρ * lagrangeCoeff ν μ ρ * (ν - μ)) =
        ((d : ℝ) + ((Fintype.card V : ℝ) - 1) * G.lapMatrix ℝ u v) * ρ ^ 2 -
          (((Fintype.card V : ℝ) - 1) * ((G.lapMatrix ℝ) ^ 2) u v + d ^ 2 + d) * ρ +
          (Fintype.card V : ℝ) * d *
            (((G.lapMatrix ℝ) ^ 2) u v - (d + 1) * G.lapMatrix ℝ u v) := by
    rw [spectralWronskian_eq_lagrange hDR.connected hreg hμ0 hν0 hρ0 hμν hμρ hνρ hspec huv,
      div_eq_iff hsc]
    field_simp [hn_ne]; ring
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 ↦ ?_⟩
  · have hadj : G.Adj u v := dist_eq_one_iff_adj.mp h1
    have hed : (1 : ℕ∞) ≤ (D : ℕ∞) := by
      calc (1 : ℕ∞) = (G.dist u v : ℕ∞) := by rw [h1, Nat.cast_one]
        _ = G.edist u v := (hDR.connected u v).coe_dist_eq_edist
        _ ≤ G.ediam := G.edist_le_ediam
        _ = (D : ℕ∞) := hDR.ediam_eq
    have hrow : (arr.bVal 1 : ℝ) + 1 + (arr.aVal d 1 : ℝ) = (d : ℝ) := by
      have hnat := hDR.bVal_add_cVal_add_aVal 1
      rw [hDR.cVal_one (by exact_mod_cast hed)] at hnat; exact_mod_cast hnat
    rw [hrew (G.ne_of_adj hadj), hL2.2.1 h1, lapMatrix_of_adj hreg hadj]
    linear_combination -(((Fintype.card V : ℝ) - 1) * ρ - (Fintype.card V : ℝ) * d) * hrow
  · obtain ⟨huv, hnadj⟩ := ne_and_not_adj_of_two_le_dist h2.ge
    rw [hrew huv, hL2.2.2.1 h2, lapMatrix_of_ne_of_not_adj hreg huv hnadj]; ring
  · obtain ⟨huv, hnadj⟩ := ne_and_not_adj_of_two_le_dist (Nat.le_of_succ_le h3)
    rw [hrew huv, hL2.2.2.2 h3, lapMatrix_of_ne_of_not_adj hreg huv hnadj]; ring

end GraphResults

end Papers.arxiv_2505_04314
