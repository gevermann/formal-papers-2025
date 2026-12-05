module

public import PaperLib.Analysis.BrouwerDegree.Basic
public import Papers.arxiv_2505_19704.GraphCalculus

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Topological Degree Calculations for the Tzitzéica and Generalized Tzitzéica Equations

This module formalizes the topological degree definitions, uniform $L^\infty$ a priori bounds,
homotopy deformations, degree evaluations, and existence and nonexistence corollaries for the
Tzitzéica equation
$$-\Delta u + h_1(x) e^{Au(x)} + h_2(x) e^{-Bu(x)} = 0$$
and the generalized Tzitzéica equation
$$-\Delta u + h_1(x) e^{Au(x)}(e^{Au(x)} - 1) + h_2(x) e^{-Bu(x)}(e^{-Bu(x)} - 1) = 0$$
on connected finite weighted graphs in Kaizhe Chen and Heng Zhang, *"Existence results for
Tzitzéica equation via topological degree method on graphs"* (`arXiv:2505.19704v1`), Sections 1–3.

## Main declarations

- **Asymptotic Brouwer degree invariants**:
  `Papers.arxiv_2505_19704.tzitzeicaDegree`, `Papers.arxiv_2505_19704.tzitzeicaDegree_def`,
  `Papers.arxiv_2505_19704.genTzitzeicaDegree`, `Papers.arxiv_2505_19704.genTzitzeicaDegree_def`.
- **Tzitzéica a priori bounds, degree dichotomy, and solution existence / nonexistence**:
  `Papers.arxiv_2505_19704.abs_le_of_tzitzeicaMap_eq_zero`,
  `Papers.arxiv_2505_19704.exists_abs_le_of_tzitzeicaMap_eq_zero`,
  `Papers.arxiv_2505_19704.eq_zero_of_tzitzeicaMap_const_eq_zero`,
  `Papers.arxiv_2505_19704.exists_radius_brouwerDegree_tzitzeicaMap_eq_one`,
  `Papers.arxiv_2505_19704.tendsto_brouwerDegree_tzitzeicaMap_atTop_eq_one`,
  `Papers.arxiv_2505_19704.tzitzeicaDegree_eq_one_of_neg`,
  `Papers.arxiv_2505_19704.tzitzeicaMap_ne_zero_of_nonneg`,
  `Papers.arxiv_2505_19704.brouwerDegree_tzitzeicaMap_eq_zero_of_pos`,
  `Papers.arxiv_2505_19704.tzitzeicaDegree_eq_zero_of_pos`,
  `Papers.arxiv_2505_19704.tzitzeicaDegree_cases`,
  `Papers.arxiv_2505_19704.exists_tzitzeicaMap_eq_zero_of_vertexSup_neg`,
  `Papers.arxiv_2505_19704.not_exists_tzitzeicaMap_eq_zero_of_vertexInf_nonneg`,
  `Papers.arxiv_2505_19704.not_exists_tzitzeicaMap_eq_zero_of_vertexInf_pos`,
  `Papers.arxiv_2505_19704.exists_tzitzeicaMap_eq_zero_with_vertexSup_pos_fin_two`.
- **Generalized Tzitzéica homotopy estimates and vanishing topological degree**:
  `Papers.arxiv_2505_19704.exists_abs_le_of_genTzitzeicaDeform_eq_zero`,
  `Papers.arxiv_2505_19704.exists_abs_le_of_genTzitzeicaMap_eq_zero`,
  `Papers.arxiv_2505_19704.exists_radius_brouwerDegree_genTzitzeicaMap_eq_zero`,
  `Papers.arxiv_2505_19704.tendsto_brouwerDegree_genTzitzeicaMap_atTop_eq_zero`,
  `Papers.arxiv_2505_19704.genTzitzeicaDegree_eq_zero`.

## Source correspondence

Anchored to `main.tex`:

- Section 1 topological degree definitions (lines 222 and 244):
  `Papers.arxiv_2505_19704.tzitzeicaDegree`, `Papers.arxiv_2505_19704.genTzitzeicaDegree`.
- Section 1 `\label{deg:T1}` and Kronecker existence / nonexistence corollaries (lines 225–234):
  `Papers.arxiv_2505_19704.tzitzeicaDegree_cases`,
  `Papers.arxiv_2505_19704.exists_tzitzeicaMap_eq_zero_of_vertexSup_neg`,
  `Papers.arxiv_2505_19704.not_exists_tzitzeicaMap_eq_zero_of_vertexInf_nonneg`,
  `Papers.arxiv_2505_19704.not_exists_tzitzeicaMap_eq_zero_of_vertexInf_pos`,
  `Papers.arxiv_2505_19704.exists_tzitzeicaMap_eq_zero_with_vertexSup_pos_fin_two`.
- Section 1 `\label{deg:T2}` (lines 248–252):
  `Papers.arxiv_2505_19704.genTzitzeicaDegree_eq_zero`.
- Section 2 `\label{priori1}`, `\label{thm1part1}`, and `\label{thm1part2}` (lines 301–356):
  `Papers.arxiv_2505_19704.abs_le_of_tzitzeicaMap_eq_zero`,
  `Papers.arxiv_2505_19704.exists_abs_le_of_tzitzeicaMap_eq_zero`,
  `Papers.arxiv_2505_19704.eq_zero_of_tzitzeicaMap_const_eq_zero`,
  `Papers.arxiv_2505_19704.exists_radius_brouwerDegree_tzitzeicaMap_eq_one`,
  `Papers.arxiv_2505_19704.tzitzeicaDegree_eq_one_of_neg`,
  `Papers.arxiv_2505_19704.tzitzeicaMap_ne_zero_of_nonneg`,
  `Papers.arxiv_2505_19704.brouwerDegree_tzitzeicaMap_eq_zero_of_pos`,
  `Papers.arxiv_2505_19704.tzitzeicaDegree_eq_zero_of_pos`.
- Section 3 `\label{priori3}`, `\label{priori2}`, and `\label{pri:defor:T2}` (lines 406–448):
  `Papers.arxiv_2505_19704.exists_abs_le_of_genTzitzeicaDeform_eq_zero`,
  `Papers.arxiv_2505_19704.exists_abs_le_of_genTzitzeicaMap_eq_zero`,
  `Papers.arxiv_2505_19704.exists_radius_brouwerDegree_genTzitzeicaMap_eq_zero`,
  `Papers.arxiv_2505_19704.genTzitzeicaDegree_eq_zero`.
-/

@[expose] public section

open Filter Metric Set TauCeti Topology

namespace Papers.arxiv_2505_19704

open SimpleGraph

/-! ### Section 1: Asymptotic Topological Degree Definitions -/

section DegreeDefs

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]

/-- Asymptotic Brouwer degree `d_{h₁, h₂} := lim_{R → +∞} deg(𝓕_{h₁, h₂}, B_R, 0)` of the nonlinear
Tzitzéica map `tzitzeicaMap` on `V → ℝ`. -/
noncomputable def tzitzeicaDegree
    (w : V → V → ℝ) (μ : V → ℝ) (A B : ℝ) (h₁ h₂ : V → ℝ) : ℤ :=
  limUnder Filter.atTop
    (fun R : ℝ ↦ TauCeti.brouwerDegree (tzitzeicaMap G w μ A B h₁ h₂) (Metric.ball 0 R) 0)

lemma tzitzeicaDegree_def (w : V → V → ℝ) (μ : V → ℝ) (A B : ℝ) (h₁ h₂ : V → ℝ) :
    tzitzeicaDegree G w μ A B h₁ h₂ =
      limUnder Filter.atTop
        (fun R : ℝ ↦ TauCeti.brouwerDegree (tzitzeicaMap G w μ A B h₁ h₂) (Metric.ball 0 R) 0) :=
  rfl

/-- Asymptotic Brouwer degree `d̃_{h₁, h₂} := lim_{R → +∞} deg(𝓖_{h₁, h₂}, B_R, 0)` of the
generalized Tzitzéica map `genTzitzeicaMap` on `V → ℝ`. -/
noncomputable def genTzitzeicaDegree
    (w : V → V → ℝ) (μ : V → ℝ) (A B : ℝ) (h₁ h₂ : V → ℝ) : ℤ :=
  limUnder Filter.atTop
    (fun R : ℝ ↦ TauCeti.brouwerDegree (genTzitzeicaMap G w μ A B h₁ h₂) (Metric.ball 0 R) 0)

lemma genTzitzeicaDegree_def (w : V → V → ℝ) (μ : V → ℝ) (A B : ℝ) (h₁ h₂ : V → ℝ) :
    genTzitzeicaDegree G w μ A B h₁ h₂ =
      limUnder Filter.atTop
        (fun R : ℝ ↦
          TauCeti.brouwerDegree (genTzitzeicaMap G w μ A B h₁ h₂) (Metric.ball 0 R) 0) :=
  rfl

end DegreeDefs

/-! ### Section 2: A Priori Bounds and Topological Degree of the Tzitzéica Operator -/

/-- Quantitative uniform $L^\infty$ bound for solutions of `tzitzeicaMap G w μ A B h₁ h₂ u = 0`
in terms of positive lower and upper bounds `0 < m₁ ≤ h₁ x ≤ M₁` and `0 < m₂ ≤ -h₂ x ≤ M₂`. -/
theorem abs_le_of_tzitzeicaMap_eq_zero
    {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {m₁ M₁ m₂ M₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    {h₁ h₂ : V → ℝ} (hh₁_lo : ∀ x, m₁ ≤ h₁ x) (hh₁_hi : ∀ x, h₁ x ≤ M₁)
    (hh₂_lo : ∀ x, m₂ ≤ -h₂ x) (hh₂_hi : ∀ x, -h₂ x ≤ M₂)
    {u : V → ℝ} (hu : tzitzeicaMap G w μ A B h₁ h₂ u = 0) (x : V) :
    |u x| ≤
      max (|(A + B)⁻¹ * Real.log (m₂ / M₁)|) (|(A + B)⁻¹ * Real.log (M₂ / m₁)|) := by
  cases nonempty_fintype V
  have hV : Nonempty V := ⟨x⟩
  have hAB : 0 < A + B := add_pos hA hB
  have hM₁ : 0 < M₁ := hm₁.trans_le ((hh₁_lo x).trans (hh₁_hi x))
  -- Lower bound at a global minimizer `x₀` of `u`.
  obtain ⟨x₀, hx₀⟩ := exists_eq_vertexInf u
  have hlap₀ : -G.weightedLaplacian w μ u x₀ ≤ 0 :=
    neg_weightedLaplacian_nonpos_of_forall_ge hw (hμ x₀) fun y ↦ hx₀.trans_le (vertexInf_le u y)
  have heq₀ : tzitzeicaMap G w μ A B h₁ h₂ u x₀ = 0 := congrFun hu x₀
  rw [tzitzeicaMap_apply] at heq₀
  have hsum₀ : 0 ≤ h₁ x₀ * Real.exp (A * u x₀) + h₂ x₀ * Real.exp (-B * u x₀) := by linarith
  have hmul₀ : -h₂ x₀ ≤ h₁ x₀ * Real.exp ((A + B) * u x₀) := by
    have hexpB : 0 < Real.exp (B * u x₀) := Real.exp_pos _
    have hm := mul_nonneg hsum₀ hexpB.le
    have hprodA : Real.exp (A * u x₀) * Real.exp (B * u x₀) = Real.exp ((A + B) * u x₀) := by
      rw [← Real.exp_add]; exact congrArg Real.exp (by ring)
    have hprodB : Real.exp (-B * u x₀) * Real.exp (B * u x₀) = 1 := by
      rw [← Real.exp_add]; simp
    have hcalc : (h₁ x₀ * Real.exp (A * u x₀) + h₂ x₀ * Real.exp (-B * u x₀)) *
        Real.exp (B * u x₀) = h₁ x₀ * Real.exp ((A + B) * u x₀) + h₂ x₀ := by
      calc
        (h₁ x₀ * Real.exp (A * u x₀) + h₂ x₀ * Real.exp (-B * u x₀)) * Real.exp (B * u x₀) =
            h₁ x₀ * (Real.exp (A * u x₀) * Real.exp (B * u x₀)) +
              h₂ x₀ * (Real.exp (-B * u x₀) * Real.exp (B * u x₀)) := by ring
        _ = h₁ x₀ * Real.exp ((A + B) * u x₀) + h₂ x₀ := by rw [hprodA, hprodB]; ring
    linarith
  have hh₁_x₀ : 0 < h₁ x₀ := hm₁.trans_le (hh₁_lo x₀)
  have hdiv₀ : m₂ / M₁ ≤ Real.exp ((A + B) * u x₀) := by
    have h1 : m₂ / M₁ ≤ (-h₂ x₀) / h₁ x₀ :=
      div_le_div₀ (hm₂.le.trans (hh₂_lo x₀)) (hh₂_lo x₀) hh₁_x₀ (hh₁_hi x₀)
    exact h1.trans ((div_le_iff₀' hh₁_x₀).mpr hmul₀)
  have hlog₀ : (A + B)⁻¹ * Real.log (m₂ / M₁) ≤ u x := by
    have hl : Real.log (m₂ / M₁) ≤ (A + B) * u x₀ := by
      have := Real.log_le_log (div_pos hm₂ hM₁) hdiv₀
      rwa [Real.log_exp] at this
    have hu₀ : (A + B)⁻¹ * Real.log (m₂ / M₁) ≤ u x₀ := by
      rw [inv_mul_eq_div, div_le_iff₀' hAB]; exact hl
    exact hu₀.trans (hx₀.trans_le (vertexInf_le u x))
  -- Upper bound at a global maximizer `x₁` of `u`.
  obtain ⟨x₁, hx₁⟩ := exists_eq_vertexSup u
  have hlap₁ : 0 ≤ -G.weightedLaplacian w μ u x₁ :=
    neg_weightedLaplacian_nonneg_of_forall_le hw (hμ x₁) fun y ↦
      (le_vertexSup u y).trans_eq hx₁.symm
  have heq₁ : tzitzeicaMap G w μ A B h₁ h₂ u x₁ = 0 := congrFun hu x₁
  rw [tzitzeicaMap_apply] at heq₁
  have hsum₁ : h₁ x₁ * Real.exp (A * u x₁) + h₂ x₁ * Real.exp (-B * u x₁) ≤ 0 := by linarith
  have hmul₁ : h₁ x₁ * Real.exp ((A + B) * u x₁) ≤ -h₂ x₁ := by
    have hexpB : 0 < Real.exp (B * u x₁) := Real.exp_pos _
    have hm := mul_nonpos_of_nonpos_of_nonneg hsum₁ hexpB.le
    have hprodA : Real.exp (A * u x₁) * Real.exp (B * u x₁) = Real.exp ((A + B) * u x₁) := by
      rw [← Real.exp_add]; exact congrArg Real.exp (by ring)
    have hprodB : Real.exp (-B * u x₁) * Real.exp (B * u x₁) = 1 := by
      rw [← Real.exp_add]; simp
    have hcalc : (h₁ x₁ * Real.exp (A * u x₁) + h₂ x₁ * Real.exp (-B * u x₁)) *
        Real.exp (B * u x₁) = h₁ x₁ * Real.exp ((A + B) * u x₁) + h₂ x₁ := by
      calc
        (h₁ x₁ * Real.exp (A * u x₁) + h₂ x₁ * Real.exp (-B * u x₁)) * Real.exp (B * u x₁) =
            h₁ x₁ * (Real.exp (A * u x₁) * Real.exp (B * u x₁)) +
              h₂ x₁ * (Real.exp (-B * u x₁) * Real.exp (B * u x₁)) := by ring
        _ = h₁ x₁ * Real.exp ((A + B) * u x₁) + h₂ x₁ := by rw [hprodA, hprodB]; ring
    linarith
  have hh₁_x₁ : 0 < h₁ x₁ := hm₁.trans_le (hh₁_lo x₁)
  have hdiv₁ : Real.exp ((A + B) * u x₁) ≤ M₂ / m₁ := by
    have h1 : Real.exp ((A + B) * u x₁) ≤ (-h₂ x₁) / h₁ x₁ := (le_div_iff₀' hh₁_x₁).mpr hmul₁
    exact h1.trans (div_le_div₀ (hm₂.le.trans ((hh₂_lo x₁).trans (hh₂_hi x₁))) (hh₂_hi x₁) hm₁
      (hh₁_lo x₁))
  have hlog₁ : u x ≤ (A + B)⁻¹ * Real.log (M₂ / m₁) := by
    have hl : (A + B) * u x₁ ≤ Real.log (M₂ / m₁) := by
      rw [← Real.log_exp ((A + B) * u x₁)]
      exact Real.log_le_log (Real.exp_pos _) hdiv₁
    have hu₁ : u x₁ ≤ (A + B)⁻¹ * Real.log (M₂ / m₁) := by
      rw [inv_mul_eq_div, le_div_iff₀' hAB]; exact hl
    exact ((le_vertexSup u x).trans_eq hx₁.symm).trans hu₁
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hle : -|(A + B)⁻¹ * Real.log (m₂ / M₁)| ≤ (A + B)⁻¹ * Real.log (m₂ / M₁) :=
      neg_abs_le _
    linarith [le_max_left (|(A + B)⁻¹ * Real.log (m₂ / M₁)|) (|(A + B)⁻¹ * Real.log (M₂ / m₁)|)]
  · exact hlog₁.trans ((le_abs_self _).trans (le_max_right _ _))

/-- Uniform $L^\infty$ a priori bound for solutions of the Tzitzéica equation
`-Δ u + h₁ e^{Au} + h₂ e^{-Bu} = 0` on a connected finite weighted graph when `h₁ > 0` and
`h₂ < 0`. -/
theorem exists_abs_le_of_tzitzeicaMap_eq_zero
    {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {h₁ h₂ : V → ℝ} (hh₁ : ∀ x, 0 < h₁ x) (hh₂ : ∀ x, h₂ x < 0) :
    ∃ K : ℝ, ∀ u : V → ℝ, tzitzeicaMap G w μ A B h₁ h₂ u = 0 → ∀ x : V, |u x| ≤ K := by
  cases nonempty_fintype V
  have := hG.nonempty
  have hm₁ : 0 < vertexInf h₁ := lt_vertexInf_iff.mpr hh₁
  have hm₂ : 0 < vertexInf (-h₂) := lt_vertexInf_iff.mpr fun x ↦ neg_pos.mpr (hh₂ x)
  exact ⟨_, fun u hu x ↦ abs_le_of_tzitzeicaMap_eq_zero hw hμ hA hB hm₁ hm₂
    (vertexInf_le h₁) (le_vertexSup h₁) (vertexInf_le (-h₂)) (le_vertexSup (-h₂)) hu x⟩

/-- For any positive constant `ε > 0` and positive exponents `A, B > 0`, `u = 0` is the unique
solution of `-Δ u + ε e^{Au} - ε e^{-Bu} = 0` on a finite weighted graph. -/
theorem eq_zero_of_tzitzeicaMap_const_eq_zero
    {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {A B ε : ℝ} (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε) {u : V → ℝ}
    (hu : tzitzeicaMap G w μ A B (fun _ ↦ ε) (fun _ ↦ -ε) u = 0) :
    u = 0 := by
  funext x
  have hb := abs_le_of_tzitzeicaMap_eq_zero hw hμ hA hB hε hε
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ ↦ (neg_neg ε).ge) (fun _ ↦ (neg_neg ε).le) hu x
  rw [div_self hε.ne', Real.log_one, mul_zero, abs_zero, max_self] at hb
  exact abs_nonpos_iff.mp hb

/-- When `h₁ > 0` and `h₂ < 0` on a connected finite weighted graph, there exists `K ≥ 0` such that
for every `R > K`, `SimpleGraph.tzitzeicaMap` has no zeros on `frontier (Metric.ball 0 R)` and its
Brouwer degree on `Metric.ball 0 R` at `0` equals `1`. -/
theorem exists_radius_brouwerDegree_tzitzeicaMap_eq_one
    {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {h₁ h₂ : V → ℝ} (hh₁ : ∀ x, 0 < h₁ x) (hh₂ : ∀ x, h₂ x < 0) :
    ∃ K ≥ 0, ∀ R > K,
      (∀ u ∈ frontier (Metric.ball 0 R), tzitzeicaMap G w μ A B h₁ h₂ u ≠ 0) ∧
        TauCeti.brouwerDegree (tzitzeicaMap G w μ A B h₁ h₂) (Metric.ball 0 R) 0 = 1 := by
  have := hG.nonempty
  let m₁ : ℝ := min 1 (vertexInf h₁)
  let M₁ : ℝ := max 1 (vertexSup h₁)
  let m₂ : ℝ := min 1 (vertexInf (-h₂))
  let M₂ : ℝ := max 1 (vertexSup (-h₂))
  have hm₁ : 0 < m₁ := lt_min one_pos (lt_vertexInf_iff.mpr hh₁)
  have hm₂ : 0 < m₂ := lt_min one_pos (lt_vertexInf_iff.mpr fun x ↦ neg_pos.mpr (hh₂ x))
  let K : ℝ := max (|(A + B)⁻¹ * Real.log (m₂ / M₁)|) (|(A + B)⁻¹ * Real.log (M₂ / m₁)|)
  have hK_nn : 0 ≤ K := (abs_nonneg _).trans (le_max_left _ _)
  let H : ℝ × (V → ℝ) → (V → ℝ) := fun tu ↦
    tzitzeicaMap G w μ A B
      (fun x ↦ tu.1 + (1 - tu.1) * h₁ x)
      (fun x ↦ -tu.1 + (1 - tu.1) * h₂ x)
      tu.2
  have hH_cont : Continuous H := by
    refine continuous_pi fun x ↦ ?_
    have hlin : Continuous fun tu : ℝ × (V → ℝ) ↦ -G.weightedLaplacian w μ tu.2 x :=
      ((ContinuousLinearMap.proj (R := ℝ) x).comp (negWeightedLaplacianCLM G w μ)).continuous.comp
        continuous_snd
    have hux : Continuous fun tu : ℝ × (V → ℝ) ↦ tu.2 x :=
      (ContinuousLinearMap.proj (R := ℝ) x).continuous.comp continuous_snd
    have hc₁ : Continuous fun tu : ℝ × (V → ℝ) ↦ tu.1 + (1 - tu.1) * h₁ x :=
      continuous_fst.add ((continuous_const.sub continuous_fst).mul continuous_const)
    have hc₂ : Continuous fun tu : ℝ × (V → ℝ) ↦ -tu.1 + (1 - tu.1) * h₂ x :=
      continuous_fst.neg.add ((continuous_const.sub continuous_fst).mul continuous_const)
    exact (hlin.add (hc₁.mul (Real.continuous_exp.comp (continuous_const.mul hux)))).add
      (hc₂.mul (Real.continuous_exp.comp (continuous_const.mul hux)))
  have hH_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u : V → ℝ, H (t, u) = 0 → ‖u‖ ≤ K := by
    intro t ht u htu
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    refine abs_le_iff.mp fun x ↦ abs_le_of_tzitzeicaMap_eq_zero hw hμ hA hB hm₁ hm₂
      (fun y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_) htu x
    · have h1 : m₁ ≤ 1 := min_le_left _ _
      have h2 : m₁ ≤ h₁ y := (min_le_right _ _).trans (vertexInf_le h₁ y)
      nlinarith
    · have h1 : 1 ≤ M₁ := le_max_left _ _
      have h2 : h₁ y ≤ M₁ := (le_vertexSup h₁ y).trans (le_max_right _ _)
      nlinarith
    · have h1 : m₂ ≤ 1 := min_le_left _ _
      have h2 : m₂ ≤ -h₂ y := (min_le_right _ _).trans (vertexInf_le (-h₂) y)
      nlinarith
    · have h1 : 1 ≤ M₂ := le_max_left _ _
      have h2 : -h₂ y ≤ M₂ := (le_vertexSup (-h₂) y).trans (le_max_right _ _)
      nlinarith
  have hH0 : (fun u ↦ H (0, u)) = tzitzeicaMap G w μ A B h₁ h₂ := by
    ext u x; simp [H]
  have hH1 : (fun u ↦ H (1, u)) = tzitzeicaMap G w μ A B (fun _ ↦ 1) (fun _ ↦ -1) := by
    ext u x; simp [H]
  refine ⟨K, hK_nn, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := hK_nn.trans_lt hR
  have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ frontier (Metric.ball (0 : V → ℝ) R), H (t, u) ≠ 0 := by
    intro t ht u hu hzero
    have hnorm : ‖u‖ = R := by simpa using frontier_ball_subset_sphere hu
    exact (hR.trans_le (hnorm ▸ hH_bound t ht u hzero)).false
  refine ⟨fun u hu ↦ congrFun hH0 u ▸ hne 0 ⟨le_rfl, zero_le_one⟩ u hu, ?_⟩
  have hhom := TauCeti.brouwerDegree_eq_of_homotopyOn isOpen_ball isBounded_ball
    hH_cont.continuousOn hne
  rw [hH0, hH1] at hhom
  rw [hhom]
  let f₁ := tzitzeicaMap G w μ A B (fun _ ↦ 1) (fun _ ↦ -1)
  let f₁' := negWeightedLaplacianCLM G w μ + (1 * (A + B)) • ContinuousLinearMap.id ℝ (V → ℝ)
  have hf₁0 : f₁ 0 = 0 := by ext x; simp [f₁]
  have huniq : ∀ u ∈ closure (Metric.ball (0 : V → ℝ) R), f₁ u = 0 → u = 0 := fun u _ hu ↦
    eq_zero_of_tzitzeicaMap_const_eq_zero hw hμ hA hB one_pos hu
  have hderiv : HasFDerivAt f₁ f₁' 0 := hasFDerivAt_tzitzeicaMap_zero_const G w μ A B 1
  have hdet_pos : 0 < f₁'.det :=
    det_negWeightedLaplacianCLM_add_smul_id_pos hw hμ (by linarith : 0 < 1 * (A + B))
  have hdeg1 := TauCeti.brouwerDegree_eq_sign_det_of_unique isOpen_ball isBounded_ball
    (continuous_tzitzeicaMap G w μ A B (fun _ ↦ 1) (fun _ ↦ -1)).continuousOn
    (Metric.mem_ball_self hR_pos) hf₁0 huniq hderiv hdet_pos.ne'
  rw [hdeg1, sign_pos hdet_pos]
  rfl

/-- As `R → +∞`, the ball Brouwer degree `deg(𝓕_{h₁, h₂}, B_R, 0)` stabilizes to `1` when
`h₁ > 0` and `h₂ < 0` on a connected finite weighted graph. -/
theorem tendsto_brouwerDegree_tzitzeicaMap_atTop_eq_one
    {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {h₁ h₂ : V → ℝ} (hh₁ : ∀ x, 0 < h₁ x) (hh₂ : ∀ x, h₂ x < 0) :
    Tendsto
      (fun R : ℝ ↦ TauCeti.brouwerDegree (tzitzeicaMap G w μ A B h₁ h₂) (Metric.ball 0 R) 0)
      atTop (𝓝 1) := by
  obtain ⟨K, _, hK⟩ := exists_radius_brouwerDegree_tzitzeicaMap_eq_one hG hw hμ hA hB hh₁ hh₂
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop K] with R hR
  exact (hK R hR).2.symm

/-- Topological degree evaluation `d_{h₁, h₂} = 1` for the Tzitzéica operator on a connected finite
weighted graph when `h₁ > 0` and `h₂ < 0`. -/
theorem tzitzeicaDegree_eq_one_of_neg
    {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {h₁ h₂ : V → ℝ} (hh₁ : ∀ x, 0 < h₁ x) (hh₂ : ∀ x, h₂ x < 0) :
    tzitzeicaDegree G w μ A B h₁ h₂ = 1 :=
  (tendsto_brouwerDegree_tzitzeicaMap_atTop_eq_one hG hw hμ hA hB hh₁ hh₂).limUnder_eq

/-- When `h₁ > 0` and `h₂ ≥ 0` on a nonempty finite weighted graph, `-Δ u + h₁ e^{Au} + h₂ e^{-Bu}`
never vanishes. -/
theorem tzitzeicaMap_ne_zero_of_nonneg
    {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V} [G.LocallyFinite]
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    (A B : ℝ) {h₁ h₂ : V → ℝ} (hh₁ : ∀ x, 0 < h₁ x) (hh₂ : ∀ x, 0 ≤ h₂ x) (u : V → ℝ) :
    tzitzeicaMap G w μ A B h₁ h₂ u ≠ 0 := by
  cases nonempty_fintype V
  intro hu
  let r : V → ℝ := fun x ↦ h₁ x * Real.exp (A * u x) + h₂ x * Real.exp (-B * u x)
  have hr_pos : ∀ x, 0 < r x := fun x ↦
    add_pos_of_pos_of_nonneg (mul_pos (hh₁ x) (Real.exp_pos _))
      (mul_nonneg (hh₂ x) (Real.exp_pos _).le)
  have hint_pos : 0 < muIntegral μ r := muIntegral_pos_of_pos hμ hr_pos
  have hdecomp : tzitzeicaMap G w μ A B h₁ h₂ u = -G.weightedLaplacian w μ u + r := by
    ext x; simp [tzitzeicaMap_apply, r, add_assoc]
  have hint_zero : muIntegral μ (tzitzeicaMap G w μ A B h₁ h₂ u) = 0 := by simp [hu]
  rw [hdecomp, muIntegral_add, muIntegral_neg,
    muIntegral_weightedLaplacian_eq_zero G hw.symm hμ u, neg_zero, zero_add] at hint_zero
  exact hint_pos.ne' hint_zero

/-- For `h₁ > 0`, `h₂ > 0`, and any radius `R : ℝ` on a nonempty finite weighted graph, the ball
Brouwer degree `deg(𝓕_{h₁, h₂}, B_R, 0)` vanishes. -/
theorem brouwerDegree_tzitzeicaMap_eq_zero_of_pos
    {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} [G.LocallyFinite]
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    (A B : ℝ) {h₁ h₂ : V → ℝ} (hh₁ : ∀ x, 0 < h₁ x) (hh₂ : ∀ x, 0 < h₂ x) (R : ℝ) :
    TauCeti.brouwerDegree (tzitzeicaMap G w μ A B h₁ h₂) (Metric.ball 0 R) 0 = 0 :=
  TauCeti.brouwerDegree_eq_zero_of_forall_ne fun u _ ↦
    tzitzeicaMap_ne_zero_of_nonneg hw hμ A B hh₁ (fun x ↦ (hh₂ x).le) u

/-- Topological degree evaluation `d_{h₁, h₂} = 0` for the Tzitzéica operator on a connected finite
weighted graph when `h₁ > 0` and `h₂ > 0`. -/
theorem tzitzeicaDegree_eq_zero_of_pos
    {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    (A B : ℝ) {h₁ h₂ : V → ℝ} (hh₁ : ∀ x, 0 < h₁ x) (hh₂ : ∀ x, 0 < h₂ x) :
    tzitzeicaDegree G w μ A B h₁ h₂ = 0 := by
  have := hG.nonempty
  have hlim : Tendsto
      (fun R : ℝ ↦ TauCeti.brouwerDegree (tzitzeicaMap G w μ A B h₁ h₂) (Metric.ball 0 R) 0)
      atTop (𝓝 0) := by
    simp [brouwerDegree_tzitzeicaMap_eq_zero_of_pos hw hμ A B hh₁ hh₂]
  exact hlim.limUnder_eq

/-- Topological degree dichotomy for the Tzitzéica operator on a connected finite weighted graph:
`d_{h₁, h₂} = 1` when `max_V h₂ < 0` and `d_{h₁, h₂} = 0` when `0 < min_V h₂`. -/
theorem tzitzeicaDegree_cases
    {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {h₁ : V → ℝ} (hh₁ : ∀ x, 0 < h₁ x) (h₂ : V → ℝ) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    have := hG.nonempty
    (vertexSup h₂ < 0 → tzitzeicaDegree G w μ A B h₁ h₂ = 1) ∧
      (0 < vertexInf h₂ → tzitzeicaDegree G w μ A B h₁ h₂ = 0) := by
  have := hG.nonempty
  exact ⟨fun hh₂ ↦ tzitzeicaDegree_eq_one_of_neg hG hw hμ hA hB hh₁ (vertexSup_lt_iff.mp hh₂),
    fun hh₂ ↦ tzitzeicaDegree_eq_zero_of_pos hG hw hμ A B hh₁ (lt_vertexInf_iff.mp hh₂)⟩

/-- Kronecker existence corollary for the Tzitzéica equation: when `h₁ > 0`, `A, B > 0`, and
`max_V h₂ < 0` on a connected finite weighted graph, `-Δ u + h₁ e^{Au} + h₂ e^{-Bu} = 0` admits at
least one solution `u : V → ℝ`. -/
theorem exists_tzitzeicaMap_eq_zero_of_vertexSup_neg
    {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {h₁ : V → ℝ} (hh₁ : ∀ x, 0 < h₁ x) {h₂ : V → ℝ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hh₂ : have := hG.nonempty; vertexSup h₂ < 0) :
    ∃ u : V → ℝ, tzitzeicaMap G w μ A B h₁ h₂ u = 0 := by
  have := hG.nonempty
  have hdeg : tzitzeicaDegree G w μ A B h₁ h₂ = 1 :=
    (tzitzeicaDegree_cases hG hw hμ hh₁ h₂ hA hB).1 hh₂
  obtain ⟨K, hK⟩ := exists_abs_le_of_tzitzeicaMap_eq_zero hG hw hμ hA hB hh₁
    (vertexSup_lt_iff.mp hh₂)
  have hK_norm : ∀ u : V → ℝ, tzitzeicaMap G w μ A B h₁ h₂ u = 0 → ‖u‖ ≤ K :=
    fun u hu ↦ abs_le_iff.mp (hK u hu)
  have hball :
      TauCeti.brouwerDegree (tzitzeicaMap G w μ A B h₁ h₂) (Metric.ball 0 (K + 1)) 0 = 1 := by
    rw [← TauCeti.limUnder_brouwerDegree_ball_eq (continuous_tzitzeicaMap G w μ A B h₁ h₂) hK_norm
      (lt_add_one K)]
    exact hdeg
  obtain ⟨u, -, hu⟩ := TauCeti.exists_mem_and_eq_of_brouwerDegree_ne_zero (by rw [hball]; norm_num)
  exact ⟨u, hu⟩

/-- Nonexistence of solutions to the Tzitzéica equation on a connected finite weighted graph when
`h₁ > 0` and `0 ≤ min_V h₂`. -/
theorem not_exists_tzitzeicaMap_eq_zero_of_vertexInf_nonneg
    {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {h₁ : V → ℝ} (hh₁ : ∀ x, 0 < h₁ x) {h₂ : V → ℝ} (A B : ℝ)
    (hh₂ : have := hG.nonempty; 0 ≤ vertexInf h₂) :
    ¬ ∃ u : V → ℝ, tzitzeicaMap G w μ A B h₁ h₂ u = 0 := by
  have := hG.nonempty
  rintro ⟨u, hu⟩
  exact tzitzeicaMap_ne_zero_of_nonneg hw hμ A B hh₁ (le_vertexInf_iff.mp hh₂) u hu

/-- Nonexistence of solutions to the Tzitzéica equation on a connected finite weighted graph when
`h₁ > 0` and `0 < min_V h₂`. -/
theorem not_exists_tzitzeicaMap_eq_zero_of_vertexInf_pos
    {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {h₁ : V → ℝ} (hh₁ : ∀ x, 0 < h₁ x) {h₂ : V → ℝ} (A B : ℝ)
    (hh₂ : have := hG.nonempty; 0 < vertexInf h₂) :
    ¬ ∃ u : V → ℝ, tzitzeicaMap G w μ A B h₁ h₂ u = 0 := by
  have := hG.nonempty
  exact not_exists_tzitzeicaMap_eq_zero_of_vertexInf_nonneg hG hw hμ hh₁ A B hh₂.le

/-- Concrete sign-changing `h₂` example on the connected complete graph `⊤ : SimpleGraph (Fin 2)`
with unit off-diagonal edge weights, unit vertex measure, `A = B = 1`, and `h₁ > 0`, showing that
`-Δ u + h₁ e^u + h₂ e^{-u} = 0` can admit a solution `u` while `0 < max_V h₂`. -/
theorem exists_tzitzeicaMap_eq_zero_with_vertexSup_pos_fin_two :
    (⊤ : SimpleGraph (Fin 2)).Connected ∧
      ∃ (w : Fin 2 → Fin 2 → ℝ) (μ h₁ h₂ u : Fin 2 → ℝ),
        (⊤ : SimpleGraph (Fin 2)).IsPosEdgeWeight w ∧
        (∀ x, 0 < μ x) ∧
        (∀ x, 0 < h₁ x) ∧
        0 < vertexSup h₂ ∧
        tzitzeicaMap (⊤ : SimpleGraph (Fin 2)) w μ 1 1 h₁ h₂ u = 0 := by
  have hconn : (⊤ : SimpleGraph (Fin 2)).Connected :=
    ⟨fun x y ↦ if h : x = y then h ▸ Reachable.refl x else Adj.reachable h⟩
  let w : Fin 2 → Fin 2 → ℝ := fun x y ↦ if x = y then 0 else 1
  let μ : Fin 2 → ℝ := fun _ ↦ 1
  let h₁ : Fin 2 → ℝ := ![1 / 2, 1]
  let h₂ : Fin 2 → ℝ := ![1 / 2, -Real.exp 1 * (1 + Real.exp 1)]
  let u : Fin 2 → ℝ := ![0, 1]
  refine ⟨hconn, w, μ, h₁, h₂, u, ?_, fun _ ↦ one_pos, ?_, ?_, ?_⟩
  · rw [isPosEdgeWeight_iff]
    refine ⟨fun x y hxy ↦ ?_, fun x y ↦ ?_⟩
    · have hne : x ≠ y := by simpa using hxy
      simp [w, hne]
    · dsimp [w]; simp only [eq_comm]
  · intro x; fin_cases x <;> norm_num [h₁]
  · have h0 : (0 : ℝ) < h₂ 0 := by norm_num [h₂]
    exact h0.trans_le (le_vertexSup h₂ 0)
  · have hnb0 : (⊤ : SimpleGraph (Fin 2)).neighborFinset 0 = {1} := by
      ext y; fin_cases y <;> simp
    have hnb1 : (⊤ : SimpleGraph (Fin 2)).neighborFinset 1 = {0} := by
      ext y; fin_cases y <;> simp
    ext x
    fin_cases x
    · simp [tzitzeicaMap_apply, weightedLaplacian_def, hnb0, w, μ, h₁, h₂, u]
      norm_num
    · simp only [Fin.mk_one, tzitzeicaMap_apply, weightedLaplacian_def, hnb1,
        Finset.sum_singleton, w, μ, h₁, h₂, u, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Pi.zero_apply]
      have hexp : Real.exp 1 * Real.exp (-1 : ℝ) = 1 := by
        rw [← Real.exp_add]; norm_num
      norm_num
      linear_combination -(1 + Real.exp 1) * hexp

/-! ### Section 3: Homotopy Estimate and Topological Degree of the Generalized Tzitzéica Operator -/

private lemma neg_quarter_sq_le_mul_sub (y t : ℝ) : -(t ^ 2 / 4) ≤ y * (y - t) := by
  nlinarith [sq_nonneg (y - t / 2)]

private lemma le_half_add_sqrt_of_mul_sub_le {y t K : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h : y * (y - t) ≤ K) :
    y ≤ 1 / 2 + Real.sqrt (K + 1 / 4) := by
  have hsq : (y - t / 2) ^ 2 ≤ K + 1 / 4 := by
    have ht_sq : t ^ 2 ≤ 1 := by nlinarith
    nlinarith [show (y - t / 2) ^ 2 = y * (y - t) + t ^ 2 / 4 by ring]
  have habs : y - t / 2 ≤ Real.sqrt (K + 1 / 4) := by
    calc
      y - t / 2 ≤ |y - t / 2| := le_abs_self _
      _ = Real.sqrt ((y - t / 2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (K + 1 / 4) := Real.sqrt_le_sqrt hsq
  linarith

private lemma one_le_half_add_sqrt {K : ℝ} (hK : 0 ≤ K) :
    1 ≤ 1 / 2 + Real.sqrt (K + 1 / 4) := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.sqrt (K + 1 / 4) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  linarith

/-- Uniform $L^\infty$ a priori bound for solutions of the homotopy deformation
`-Δ u + h₁ e^{Au}(e^{Au} - t) + h₂ e^{-Bu}(e^{-Bu} - t) = 0` across all `t ∈ [0, 1]` on a
connected finite weighted graph with `A, B > 0` and `h₁, h₂ > 0`. -/
theorem exists_abs_le_of_genTzitzeicaDeform_eq_zero
    {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {h₁ h₂ : V → ℝ} (hh₁ : ∀ x, 0 < h₁ x) (hh₂ : ∀ x, 0 < h₂ x) :
    ∃ L : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u : V → ℝ,
      genTzitzeicaDeform G w μ A B h₁ h₂ t u = 0 → ∀ x : V, |u x| ≤ L := by
  cases nonempty_fintype V
  have := hG.nonempty
  obtain ⟨x_inh⟩ := hG.nonempty
  have hinf_h₁ : 0 < vertexInf h₁ := lt_vertexInf_iff.mpr hh₁
  have hinf_h₂ : 0 < vertexInf h₂ := lt_vertexInf_iff.mpr hh₂
  have hinf_μ : 0 < vertexInf μ := lt_vertexInf_iff.mpr hμ
  have hsup_h₁ : 0 < vertexSup h₁ := (hh₁ x_inh).trans_le (le_vertexSup h₁ x_inh)
  have hsup_h₂ : 0 < vertexSup h₂ := (hh₂ x_inh).trans_le (le_vertexSup h₂ x_inh)
  have hvol : 0 < graphVol μ := graphVol_pos hμ
  let K₁ : ℝ := vertexSup h₂ / (4 * vertexInf h₁)
  have hK₁_nn : 0 ≤ K₁ := div_nonneg hsup_h₂.le (by positivity)
  let C₁ : ℝ := A⁻¹ * Real.log (1 / 2 + Real.sqrt (K₁ + 1 / 4))
  let C₂ : ℝ :=
    vertexSup h₂ * graphVol μ + vertexSup h₁ * max (1 / 4) (Real.exp (2 * A * C₁)) * graphVol μ
  have hC₂_nn : 0 ≤ C₂ := by
    have hmax_nn : (0 : ℝ) ≤ max (1 / 4) (Real.exp (2 * A * C₁)) :=
      (by norm_num : (0 : ℝ) ≤ 1 / 4).trans (le_max_left _ _)
    positivity
  let K₂ : ℝ := C₂ / (vertexInf h₂ * vertexInf μ)
  have hK₂_nn : 0 ≤ K₂ := div_nonneg hC₂_nn (mul_pos hinf_h₂ hinf_μ).le
  let C₃_pos : ℝ := B⁻¹ * Real.log (1 / 2 + Real.sqrt (K₂ + 1 / 4))
  refine ⟨max C₁ C₃_pos, fun t ht u hu x ↦ ?_⟩
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have ht_sq : t ^ 2 ≤ 1 := by nlinarith
  -- Step 1: Uniform upper bound `vertexSup u ≤ C₁` via the discrete maximum principle.
  have hsup_le : vertexSup u ≤ C₁ := by
    obtain ⟨x₀, hx₀⟩ := exists_eq_vertexSup u
    have hlap₀ : 0 ≤ -G.weightedLaplacian w μ u x₀ :=
      neg_weightedLaplacian_nonneg_of_forall_le hw (hμ x₀) fun y ↦
        (le_vertexSup u y).trans_eq hx₀.symm
    have heq₀ : genTzitzeicaDeform G w μ A B h₁ h₂ t u x₀ = 0 := congrFun hu x₀
    rw [genTzitzeicaDeform_apply] at heq₀
    have hq₂ : -(t ^ 2 / 4) ≤ Real.exp (-B * u x₀) * (Real.exp (-B * u x₀) - t) :=
      neg_quarter_sq_le_mul_sub _ t
    have hterm₂ : -(vertexSup h₂ / 4) ≤
        h₂ x₀ * Real.exp (-B * u x₀) * (Real.exp (-B * u x₀) - t) := by
      have h1 : -(h₂ x₀ * (t ^ 2 / 4)) ≤
          h₂ x₀ * (Real.exp (-B * u x₀) * (Real.exp (-B * u x₀) - t)) := by
        have := mul_le_mul_of_nonneg_left hq₂ (hh₂ x₀).le
        linarith
      have h2 : h₂ x₀ * (t ^ 2 / 4) ≤ vertexSup h₂ / 4 := by
        have := mul_le_mul (le_vertexSup h₂ x₀) (by linarith : t ^ 2 / 4 ≤ 1 / 4) (by positivity)
          hsup_h₂.le
        linarith
      linarith
    have hprod₁ : h₁ x₀ * (Real.exp (A * u x₀) * (Real.exp (A * u x₀) - t)) ≤
        vertexSup h₂ / 4 := by linarith
    have hdiv₁ : Real.exp (A * u x₀) * (Real.exp (A * u x₀) - t) ≤ K₁ := by
      have h1 : Real.exp (A * u x₀) * (Real.exp (A * u x₀) - t) ≤ (vertexSup h₂ / 4) / h₁ x₀ :=
        (le_div_iff₀' (hh₁ x₀)).mpr hprod₁
      have h2 : (vertexSup h₂ / 4) / h₁ x₀ ≤ K₁ := by
        dsimp [K₁]
        rw [div_div]
        exact div_le_div_of_nonneg_left hsup_h₂.le (by positivity)
          (by linarith [vertexInf_le h₁ x₀])
      exact h1.trans h2
    have hexp₁ : Real.exp (A * u x₀) ≤ 1 / 2 + Real.sqrt (K₁ + 1 / 4) :=
      le_half_add_sqrt_of_mul_sub_le ht0 ht1 hdiv₁
    have hlog₁ : A * u x₀ ≤ Real.log (1 / 2 + Real.sqrt (K₁ + 1 / 4)) := by
      rw [← Real.log_exp (A * u x₀)]
      exact Real.log_le_log (Real.exp_pos _) hexp₁
    rw [← hx₀]
    dsimp [C₁]
    rw [inv_mul_eq_div, le_div_iff₀' hA]
    exact hlog₁
  -- Step 2: Uniform lower bound `-C₃_pos ≤ vertexInf u` by integrating against `μ`.
  have hinf_ge : -C₃_pos ≤ vertexInf u := by
    have hC₃_nn : 0 ≤ C₃_pos :=
      mul_nonneg (inv_nonneg.mpr hB.le) (Real.log_nonneg (one_le_half_add_sqrt hK₂_nn))
    by_cases hmin_nn : 0 ≤ vertexInf u
    · linarith
    · push Not at hmin_nn
      obtain ⟨x₁, hx₁⟩ := exists_eq_vertexInf u
      let f₁ : V → ℝ := fun y ↦ h₁ y * Real.exp (A * u y) * (Real.exp (A * u y) - t)
      let f₂ : V → ℝ := fun y ↦ h₂ y * Real.exp (-B * u y) * (Real.exp (-B * u y) - t)
      have hint_zero : muIntegral μ f₁ + muIntegral μ f₂ = 0 := by
        have hfun : genTzitzeicaDeform G w μ A B h₁ h₂ t u =
            -G.weightedLaplacian w μ u + f₁ + f₂ := by
          ext y; simp [genTzitzeicaDeform_apply, f₁, f₂]
        have h0 : muIntegral μ (genTzitzeicaDeform G w μ A B h₁ h₂ t u) = 0 := by simp [hu]
        rw [hfun, muIntegral_add, muIntegral_add, muIntegral_neg,
          muIntegral_weightedLaplacian_eq_zero G hw.symm hμ u, neg_zero, zero_add] at h0
        exact h0
      have hf₁_pt : ∀ y, -(vertexSup h₁ / 4) ≤ f₁ y := fun y ↦ by
        have hq := mul_le_mul_of_nonneg_left (neg_quarter_sq_le_mul_sub (Real.exp (A * u y)) t)
          (hh₁ y).le
        have hhy : h₁ y * (t ^ 2 / 4) ≤ vertexSup h₁ / 4 := by
          have := mul_le_mul (le_vertexSup h₁ y) (by linarith : t ^ 2 / 4 ≤ 1 / 4) (by positivity)
            hsup_h₁.le
          linarith
        dsimp [f₁]; linarith
      have hf₁_int : -(vertexSup h₁ / 4) * graphVol μ ≤ muIntegral μ f₁ := by
        rw [← muIntegral_const μ (-(vertexSup h₁ / 4))]
        exact muIntegral_mono (fun y ↦ (hμ y).le) hf₁_pt
      let g₂ : V → ℝ := fun y ↦ f₂ y + vertexSup h₂ / 4
      have hg₂_nn : ∀ y, 0 ≤ g₂ y := fun y ↦ by
        have hq := mul_le_mul_of_nonneg_left (neg_quarter_sq_le_mul_sub (Real.exp (-B * u y)) t)
          (hh₂ y).le
        have hhy : h₂ y * (t ^ 2 / 4) ≤ vertexSup h₂ / 4 := by
          have := mul_le_mul (le_vertexSup h₂ y) (by linarith : t ^ 2 / 4 ≤ 1 / 4) (by positivity)
            hsup_h₂.le
          linarith
        dsimp [g₂, f₂]; linarith
      have hsingle : μ x₁ * g₂ x₁ ≤ muIntegral μ g₂ := by
        rw [muIntegral_def]
        exact Finset.single_le_sum (fun y _ ↦ mul_nonneg (hμ y).le (hg₂_nn y)) (Finset.mem_univ x₁)
      have hg₂_int : muIntegral μ g₂ = muIntegral μ f₂ + (vertexSup h₂ / 4) * graphVol μ := by
        change muIntegral μ (f₂ + fun _ ↦ vertexSup h₂ / 4) = _
        rw [muIntegral_add, muIntegral_const]
      have hC₂_dom : ((vertexSup h₁ + vertexSup h₂) / 4) * graphVol μ ≤ C₂ := by
        have hmax : (1 / 4 : ℝ) ≤ max (1 / 4) (Real.exp (2 * A * C₁)) := le_max_left _ _
        have h1 : (vertexSup h₁ / 4) * graphVol μ ≤
            vertexSup h₁ * max (1 / 4) (Real.exp (2 * A * C₁)) * graphVol μ := by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax hsup_h₁.le) hvol.le
          linarith
        have h2 : (vertexSup h₂ / 4) * graphVol μ ≤ vertexSup h₂ * graphVol μ :=
          mul_le_mul_of_nonneg_right (by linarith) hvol.le
        dsimp [C₂]; linarith
      have hf₂_x₁ : (h₂ x₁ * μ x₁) * (Real.exp (-B * u x₁) * (Real.exp (-B * u x₁) - t)) ≤ C₂ := by
        have hnn : 0 ≤ μ x₁ * (vertexSup h₂ / 4) := mul_nonneg (hμ x₁).le (by linarith)
        have hexp : μ x₁ * g₂ x₁ =
            (h₂ x₁ * μ x₁) * (Real.exp (-B * u x₁) * (Real.exp (-B * u x₁) - t)) +
              μ x₁ * (vertexSup h₂ / 4) := by dsimp [g₂, f₂]; ring
        linarith
      have hdiv₂ : Real.exp (-B * u x₁) * (Real.exp (-B * u x₁) - t) ≤ K₂ := by
        have h1 : Real.exp (-B * u x₁) * (Real.exp (-B * u x₁) - t) ≤ C₂ / (h₂ x₁ * μ x₁) :=
          (le_div_iff₀' (mul_pos (hh₂ x₁) (hμ x₁))).mpr hf₂_x₁
        have hden : vertexInf h₂ * vertexInf μ ≤ h₂ x₁ * μ x₁ :=
          mul_le_mul (vertexInf_le h₂ x₁) (vertexInf_le μ x₁) hinf_μ.le (hh₂ x₁).le
        exact h1.trans (div_le_div_of_nonneg_left hC₂_nn (mul_pos hinf_h₂ hinf_μ) hden)
      have hexp₂ : Real.exp (-B * u x₁) ≤ 1 / 2 + Real.sqrt (K₂ + 1 / 4) :=
        le_half_add_sqrt_of_mul_sub_le ht0 ht1 hdiv₂
      have hlog₂ : -B * u x₁ ≤ Real.log (1 / 2 + Real.sqrt (K₂ + 1 / 4)) := by
        rw [← Real.log_exp (-B * u x₁)]
        exact Real.log_le_log (Real.exp_pos _) hexp₂
      have hu₁ : -C₃_pos ≤ u x₁ := by
        have hdivB : -(u x₁) ≤ C₃_pos := by
          dsimp [C₃_pos]
          rw [inv_mul_eq_div, le_div_iff₀' hB]
          linarith
        linarith
      rwa [hx₁] at hu₁
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [vertexInf_le u x, le_max_right C₁ C₃_pos]
  · exact (le_vertexSup u x).trans (hsup_le.trans (le_max_left _ _))

/-- Uniform $L^\infty$ a priori bound for solutions of the generalized Tzitzéica equation
`-Δ u + h₁ e^{Au}(e^{Au} - 1) + h₂ e^{-Bu}(e^{-Bu} - 1) = 0` on a connected finite weighted graph
with `A, B > 0` and `h₁, h₂ > 0`. -/
theorem exists_abs_le_of_genTzitzeicaMap_eq_zero
    {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {h₁ h₂ : V → ℝ} (hh₁ : ∀ x, 0 < h₁ x) (hh₂ : ∀ x, 0 < h₂ x) :
    ∃ L : ℝ, ∀ u : V → ℝ, genTzitzeicaMap G w μ A B h₁ h₂ u = 0 → ∀ x : V, |u x| ≤ L := by
  obtain ⟨L, hL⟩ := exists_abs_le_of_genTzitzeicaDeform_eq_zero hG hw hμ hA hB hh₁ hh₂
  refine ⟨L, fun u hu ↦ hL 1 ⟨zero_le_one, le_rfl⟩ u ?_⟩
  rwa [genTzitzeicaDeform_one G]

/-- When `h₁ > 0`, `h₂ > 0`, and `A, B > 0` on a connected finite weighted graph, there exists
`L ≥ 0` such that for every `R > L`, `genTzitzeicaMap` avoids `0` on
`frontier (Metric.ball 0 R)` and has Brouwer degree `0` on `Metric.ball 0 R` at `0`. -/
theorem exists_radius_brouwerDegree_genTzitzeicaMap_eq_zero
    {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {h₁ h₂ : V → ℝ} (hh₁ : ∀ x, 0 < h₁ x) (hh₂ : ∀ x, 0 < h₂ x)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∃ L ≥ 0, ∀ R > L,
      (∀ u ∈ frontier (Metric.ball 0 R), genTzitzeicaMap G w μ A B h₁ h₂ u ≠ 0) ∧
        TauCeti.brouwerDegree (genTzitzeicaMap G w μ A B h₁ h₂) (Metric.ball 0 R) 0 = 0 := by
  have := hG.nonempty
  obtain ⟨L₀, hL₀⟩ := exists_abs_le_of_genTzitzeicaDeform_eq_zero hG hw hμ hA hB hh₁ hh₂
  let L : ℝ := max L₀ 0
  refine ⟨L, le_max_right _ _, fun R hR ↦ ?_⟩
  let H : ℝ × (V → ℝ) → (V → ℝ) := Function.uncurry (genTzitzeicaDeform G w μ A B h₁ h₂)
  have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ frontier (Metric.ball (0 : V → ℝ) R), H (t, u) ≠ 0 := by
    intro t ht u hu hzero
    have hnorm : ‖u‖ = R := by simpa using frontier_ball_subset_sphere hu
    have hle : ‖u‖ ≤ L :=
      (abs_le_iff.mp (hL₀ t ht u hzero)).trans (le_max_left _ _)
    exact (hR.trans_le (hnorm ▸ hle)).false
  have hH0 : (fun u ↦ H (0, u)) = tzitzeicaMap G w μ (2 * A) (2 * B) h₁ h₂ :=
    genTzitzeicaDeform_zero G w μ A B h₁ h₂
  have hH1 : (fun u ↦ H (1, u)) = genTzitzeicaMap G w μ A B h₁ h₂ :=
    genTzitzeicaDeform_one G w μ A B h₁ h₂
  refine ⟨fun u hu ↦ congrFun hH1 u ▸ hne 1 ⟨zero_le_one, le_rfl⟩ u hu, ?_⟩
  have hhom := TauCeti.brouwerDegree_eq_of_homotopyOn isOpen_ball isBounded_ball
    (continuous_uncurry_genTzitzeicaDeform G w μ A B h₁ h₂).continuousOn hne
  rw [hH0, hH1] at hhom
  rw [← hhom]
  exact brouwerDegree_tzitzeicaMap_eq_zero_of_pos hw hμ (2 * A) (2 * B) hh₁ hh₂ R

/-- As `R → +∞`, the ball Brouwer degree `deg(𝓖_{h₁, h₂}, B_R, 0)` stabilizes to `0` when
`h₁ > 0`, `h₂ > 0`, and `A, B > 0` on a connected finite weighted graph. -/
theorem tendsto_brouwerDegree_genTzitzeicaMap_atTop_eq_zero
    {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {h₁ h₂ : V → ℝ} (hh₁ : ∀ x, 0 < h₁ x) (hh₂ : ∀ x, 0 < h₂ x)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    Tendsto
      (fun R : ℝ ↦ TauCeti.brouwerDegree (genTzitzeicaMap G w μ A B h₁ h₂) (Metric.ball 0 R) 0)
      atTop (𝓝 0) := by
  obtain ⟨L, _, hL⟩ := exists_radius_brouwerDegree_genTzitzeicaMap_eq_zero hG hw hμ hh₁ hh₂ hA hB
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop L] with R hR
  exact (hL R hR).2.symm

/-- Vanishing topological degree `d̃_{h₁, h₂} = 0` for the generalized Tzitzéica operator on a
connected finite weighted graph with `h₁ > 0`, `h₂ > 0`, and `A, B > 0`. -/
theorem genTzitzeicaDegree_eq_zero
    {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {h₁ h₂ : V → ℝ} (hh₁ : ∀ x, 0 < h₁ x) (hh₂ : ∀ x, 0 < h₂ x)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    genTzitzeicaDegree G w μ A B h₁ h₂ = 0 :=
  (tendsto_brouwerDegree_genTzitzeicaMap_atTop_eq_zero hG hw hμ hh₁ hh₂ hA hB).limUnder_eq

end Papers.arxiv_2505_19704
