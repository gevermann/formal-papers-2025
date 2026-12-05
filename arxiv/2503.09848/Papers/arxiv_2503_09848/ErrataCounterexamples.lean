module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Elisa Calzola, "A
   second-order numerical scheme for optimal control of non-linear Fokker-Planck equations and
   applications in social dynamics", arXiv:2503.09848, https://arxiv.org/abs/2503.09848.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09848.ChangCooper2D
public import Papers.arxiv_2503_09848.SemiLagrangian

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples and Sharp Repairs for Compiled Source Discrepancies

This module formalizes compiling genuine-carrier counterexamples and sharp repairs for the four
compiled mathematical errata in `opinion_control_arxiv_v2.tex`
(`arXiv:2503.09848v2`), proved under standard Lean axioms:

1. **Double-counted diffusion derivative in the Chang–Cooper Péclet weight (Section 3.2, lines 424
   & 429)**: `paperDoubleCountedPeclet`, `paperDoubleCountedFlux`,
   `erratum_double_counted_peclet_flux_value`, `erratum_double_counted_peclet_counterexample`, and
   `repair_peclet_weight_annihilates_gibbs`.
2. **Grid origin typo $a_1$ instead of $a_k$ for $k = 2$ in `\eqref{eq:grid}` (Section 3, line
   301)**: `paperGridCoord2D`, `erratum_grid_origin_counterexample`, `repair_grid_origin_mem_rect`,
   and `repair_grid_origin_social_media_domain`.
3. **Zero-flux boundary face index $N_{v_1} + 1/2$ and omitted `= 0` in Remark 2 (Section 3.2, line
   472)**: `erratum_zero_flux_boundary_telescoping`, `erratum_periodic_flux_not_zero_flux`,
   `erratum_ghost_face_index_mismatch`, and `repair_zero_flux_boundary_conservation`.
4. **Missing indicator function $\chi(\cdot)$ in the bivariate interaction kernel (Section 4.3.3,
   eq. (32) / line 854)**: `bivariateConfidenceKernel`, `repair_bivariate_kernel_indicator_mem`,
   and `bivariateConfidenceKernel_polarized_clusters_eval`.
-/

public section

namespace Papers.arxiv_2503_09848

open NumericalAnalysis

/-! ### 1. Double-Counted Diffusion Derivative in the Chang–Cooper Péclet Weight -/

section DoubleCountedPecletErratum

/-- Printed Chang–Cooper Péclet parameter
$\lambda^{\mathrm{paper}} = \Delta v (\mathcal{A} + \partial_v \mathcal{D}) / \mathcal{D}$ from
Section 3.2 (lines 424 & 429), which adds $\partial_v \mathcal{D}$ a second time on top of
$\mathcal{A} = -\mathcal{P} - u + \partial_v \mathcal{D}$ (line 405). -/
@[expose] noncomputable def paperDoubleCountedPeclet (A dD D dv : ℝ) : ℝ :=
  dv * (A + dD) / D

/-- Definitional expansion of `paperDoubleCountedPeclet`. -/
theorem paperDoubleCountedPeclet_def (A dD D dv : ℝ) :
    paperDoubleCountedPeclet A dD D dv = dv * (A + dD) / D := rfl

@[simp]
theorem paperDoubleCountedPeclet_apply (A dD D dv : ℝ) :
    paperDoubleCountedPeclet A dD D dv = dv * (A + dD) / D := rfl

/-- Printed numerical interface flux `\eqref{eq:fluxes}` evaluated with the double-counted Péclet
weight `paperDoubleCountedPeclet`. -/
@[expose] noncomputable def paperDoubleCountedFlux (A dD D dv fL fR : ℝ) : ℝ :=
  A * changCooperInterp (paperDoubleCountedPeclet A dD D dv) fL fR + D * ((fR - fL) / dv)

/-- Definitional expansion of `paperDoubleCountedFlux`. -/
theorem paperDoubleCountedFlux_def (A dD D dv fL fR : ℝ) :
    paperDoubleCountedFlux A dD D dv fL fR =
      A * changCooperInterp (paperDoubleCountedPeclet A dD D dv) fL fR +
        D * ((fR - fL) / dv) := rfl

@[simp]
theorem paperDoubleCountedFlux_apply (A dD D dv fL fR : ℝ) :
    paperDoubleCountedFlux A dD D dv fL fR =
      A * changCooperInterp (paperDoubleCountedPeclet A dD D dv) fL fR +
        D * ((fR - fL) / dv) := rfl

/-- When the diffusion coefficient is spatially constant ($\partial_v \mathcal{D} = 0$), the
double-counted Péclet weight coincides with the true Chang–Cooper flux `changCooperFlux`. -/
theorem paperDoubleCountedFlux_eq_changCooperFlux_of_dD_eq_zero (A D dv fL fR : ℝ) :
    paperDoubleCountedFlux A 0 D dv fL fR = changCooperFlux A D dv fL fR := by
  simp [paperDoubleCountedFlux_apply, paperDoubleCountedPeclet_apply, changCooperFlux_def]

/-- Exact closed-form evaluation of `paperDoubleCountedFlux` at the variable-diffusion witness
$\Delta v_1 = 1$, $\mathcal{D}_1 = 1$, $\partial_{v_1}\mathcal{D}_1 = 1$, $\mathcal{P}_1 = u_1 = 0$
($\mathcal{A} = 1$), and discrete Gibbs equilibrium $f_0 = 1$, $f_1 = \exp(-1)$. -/
theorem erratum_double_counted_peclet_flux_value :
    paperDoubleCountedFlux (cc2DDriftCoeff 0 0 1) 1 1 1 1 (Real.exp (-1)) =
      (Real.exp (-1) + 2 - Real.exp 1) / (2 * (1 + Real.exp 1)) := by
  have hp : paperDoubleCountedPeclet (cc2DDriftCoeff 0 0 1) 1 1 1 = 2 := by
    simp only [paperDoubleCountedPeclet_apply, cc2DDriftCoeff_apply]
    norm_num
  have hne2 : (2 : ℝ) ≠ 0 := by norm_num
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hexp2 : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, sq]
  have h1_sub_exp2 : 1 - Real.exp 2 ≠ 0 := by
    rw [hexp2]
    have hgt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    nlinarith
  have h1_add_exp : 1 + Real.exp 1 ≠ 0 := by linarith
  have hexp_ne : Real.exp 1 ≠ 0 := hexp_pos.ne'
  rw [paperDoubleCountedFlux_apply, hp, changCooperInterp_def,
    changCooperWeight_of_ne_zero hne2, cc2DDriftCoeff_apply, hexp2, Real.exp_neg]
  field_simp [h1_sub_exp2, h1_add_exp, hexp_ne]
  ring

/-- **Counterexample to Erratum 1**: for spatially varying diffusion
($\partial_{v_1}\mathcal{D}_1 = 1$, $\mathcal{D}_1 = 1$, $\Delta v_1 = 1$,
$\mathcal{P}_1 = u_1 = 0$, so $\mathcal{A} = 1$), the printed formula `paperDoubleCountedFlux`
fails to annihilate the exact discrete Gibbs equilibrium $f_0 = 1$, $f_1 = \exp(-1)$. -/
theorem erratum_double_counted_peclet_counterexample :
    paperDoubleCountedFlux (cc2DDriftCoeff 0 0 1) 1 1 1 1 (Real.exp (-1)) ≠ 0 := by
  rw [erratum_double_counted_peclet_flux_value]
  have hexp_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hexp_pos : 0 < Real.exp 1 := by linarith
  have hexp_neg_lt : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ hexp_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have hnum_neg : Real.exp (-1) + 2 - Real.exp 1 < 0 := by linarith
  have hden_pos : 0 < 2 * (1 + Real.exp 1) := by linarith
  exact (div_neg_of_neg_of_pos hnum_neg hden_pos).ne

/-- **Sharp repair for Erratum 1**: using the single-counted Péclet weight
$\lambda = \Delta v \mathcal{A} / \mathcal{D}$ (`NumericalAnalysis.changCooperFlux`), the
numerical interface flux vanishes identically whenever $f_1 = \exp(-\Delta v \mathcal{A} /
\mathcal{D}) f_0$. -/
theorem repair_peclet_weight_annihilates_gibbs {A D dv f₀ f₁ : ℝ}
    (hD : 0 < D) (hdv : 0 < dv) (hf₁ : f₁ = Real.exp (-(dv * A / D)) * f₀) :
    changCooperFlux A D dv f₀ f₁ = 0 :=
  (changCooperFlux_eq_zero_iff hD hdv f₀ f₁).mpr hf₁

end DoubleCountedPecletErratum

/-! ### 2. Grid Origin Typo in `\eqref{eq:grid}` -/

section GridOriginErratum

/-- Printed 2D cell-centered grid coordinate from `\eqref{eq:grid}` (Section 3, line 301), which
erroneously uses the first-axis left endpoint $a_1$ for both axes $k = 1, 2$. -/
@[expose] noncomputable def paperGridCoord2D (a₁ dv₁ dv₂ : ℝ) (i j : ℕ) : ℝ × ℝ :=
  (gridCoord1D a₁ dv₁ i, gridCoord1D a₁ dv₂ j)

/-- Definitional expansion of `paperGridCoord2D`. -/
theorem paperGridCoord2D_def (a₁ dv₁ dv₂ : ℝ) (i j : ℕ) :
    paperGridCoord2D a₁ dv₁ dv₂ i j = (gridCoord1D a₁ dv₁ i, gridCoord1D a₁ dv₂ j) := rfl

@[simp]
theorem paperGridCoord2D_apply (a₁ dv₁ dv₂ : ℝ) (i j : ℕ) :
    paperGridCoord2D a₁ dv₁ dv₂ i j = (gridCoord1D a₁ dv₁ i, gridCoord1D a₁ dv₂ j) := rfl

/-- **Counterexample to Erratum 2**: on the computational domain
$\Omega_1 \times \Omega_2 = [-1, 1] \times [1, 40]$ of Section 4.3.2 (line 750) with
$\Delta v_1 = 2$ and $\Delta v_2 = 1$, the printed formula `paperGridCoord2D (-1) 2 1 0 0` places
the second coordinate at $-1/2 \notin [1, 40]$, outside $\Omega_1 \times \Omega_2$. -/
theorem erratum_grid_origin_counterexample :
    (paperGridCoord2D (-1) 2 1 0 0).2 = -1 / 2 ∧
      (paperGridCoord2D (-1) 2 1 0 0).2 ∉ Set.Icc (1 : ℝ) 40 ∧
      paperGridCoord2D (-1) 2 1 0 0 ∉ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 40 := by
  have hy : (paperGridCoord2D (-1) 2 1 0 0).2 = -1 / 2 := by
    simp only [paperGridCoord2D_apply, gridCoord1D_apply, Nat.cast_zero]
    norm_num
  have hnot_y : (paperGridCoord2D (-1) 2 1 0 0).2 ∉ Set.Icc (1 : ℝ) 40 := by
    rw [hy, Set.mem_Icc]
    norm_num
  exact ⟨hy, hnot_y, fun hmem ↦ hnot_y hmem.2⟩

/-- **Sharp repair for Erratum 2**: using axis-specific left endpoints `a₁` and `a₂` in
`gridPoint2D a₁ a₂ dv₁ dv₂ i j` (`SemiLagrangian.lean`), every cell center with $i < N_1$,
$j < N_2$ lies strictly inside $(a_1, b_1) \times (a_2, b_2)$. -/
theorem repair_grid_origin_mem_rect {a₁ b₁ a₂ b₂ dv₁ dv₂ : ℝ} {N₁ N₂ i j : ℕ}
    (hdv₁ : 0 < dv₁) (hdv₂ : 0 < dv₂) (hi : i < N₁) (hj : j < N₂)
    (hb₁ : b₁ - a₁ = (N₁ : ℝ) * dv₁) (hb₂ : b₂ - a₂ = (N₂ : ℝ) * dv₂) :
    gridPoint2D a₁ a₂ dv₁ dv₂ i j ∈ Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ :=
  gridPoint2D_mem_rect hdv₁ hdv₂ hi hj hb₁ hb₂

/-- Specialization of `repair_grid_origin_mem_rect` to the Section 4.3.2 domain
$[-1, 1] \times [1, 40]$ with $N_1 = 1, \Delta v_1 = 2$ and $N_2 = 39, \Delta v_2 = 1$, placing
the $(0, 0)$ cell center at $(0, 3/2) \in (-1, 1) \times (1, 40)$. -/
theorem repair_grid_origin_social_media_domain :
    gridPoint2D (-1) 1 2 1 0 0 = (0, 3 / 2) ∧
      gridPoint2D (-1) 1 2 1 0 0 ∈ Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (1 : ℝ) 40 := by
  refine ⟨?_, repair_grid_origin_mem_rect (N₁ := 1) (N₂ := 39)
    (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num)⟩
  ext <;> simp only [gridPoint2D_apply, gridCoord1D_apply, Nat.cast_zero] <;> norm_num

end GridOriginErratum

/-! ### 3. Zero-Flux Boundary Face Index and Omitted `= 0` in Remark 2 -/

section ZeroFluxBoundaryErratum

/-- **Telescoping identity for Erratum 3 (Section 3.2, Remark 2, line 472)**: indexing face
$k - 1/2$ by `F k` (`k = 0, ..., N`) across cells $i = 0, \dots, N - 1$, the net flux difference
telescopes to `F N - F 0`, so discrete mass conservation holds if and only if `F 0 = F N` (whereas
zero-flux requires `F 0 = 0 ∧ F N = 0`, at faces $-1/2$ and $(N - 1) + 1/2 = N - 1/2$). -/
theorem erratum_zero_flux_boundary_telescoping (F : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range N, (F (i + 1) - F i) = F N - F 0) ∧
      ((∑ i ∈ Finset.range N, (F (i + 1) - F i) = 0) ↔ F 0 = F N) := by
  have htel : ∑ i ∈ Finset.range N, (F (i + 1) - F i) = F N - F 0 :=
    Finset.sum_range_sub F N
  refine ⟨htel, ?_⟩
  rw [htel, sub_eq_zero, eq_comm]

/-- **Counterexample 3a (omitted `= 0`)**: periodic equality `F 0 = F N` across the boundary faces
conserves total mass (`∑ i ∈ Finset.range N, (F (i + 1) - F i) = 0`) without preventing boundary
outflow (`F 0 ≠ 0`). -/
theorem erratum_periodic_flux_not_zero_flux :
    ∃ F : ℕ → ℝ, F 0 = F 1 ∧ (∑ i ∈ Finset.range 1, (F (i + 1) - F i) = 0) ∧
      ¬ (F 0 = 0 ∧ F 1 = 0) := by
  refine ⟨fun _ ↦ 1, rfl, ?_, by norm_num⟩
  simp

/-- **Counterexample 3b (exterior ghost index $N + 1/2$ instead of $N - 1/2$)**: on any nonempty
grid (`0 < N`), setting `F 0 = 0` and exterior face `F (N + 1) = 0` leaves the true right-boundary
flux `F N` unconstrained, breaking discrete mass conservation whenever `F N ≠ 0`. -/
theorem erratum_ghost_face_index_mismatch {N : ℕ} (hN : 0 < N) :
    ∃ F : ℕ → ℝ, F 0 = 0 ∧ F (N + 1) = 0 ∧
      ∑ i ∈ Finset.range N, (F (i + 1) - F i) = 1 := by
  refine ⟨fun k ↦ if k = N then 1 else 0, ?_, ?_, ?_⟩
  · simp [hN.ne]
  · simp
  · rw [(erratum_zero_flux_boundary_telescoping (fun k ↦ if k = N then 1 else 0) N).1]
    simp [hN.ne]

/-- **Sharp repair for Erratum 3**: imposing zero flux at both true domain boundary faces
$-1/2$ (`F 0 = 0`) and $(N - 1) + 1/2 = N - 1/2$ (`F N = 0`) guarantees exact discrete mass
conservation `∑ i ∈ Finset.range N, (F (i + 1) - F i) = 0`. -/
theorem repair_zero_flux_boundary_conservation {F : ℕ → ℝ} {N : ℕ}
    (hL : F 0 = 0) (hR : F N = 0) :
    ∑ i ∈ Finset.range N, (F (i + 1) - F i) = 0 := by
  rw [(erratum_zero_flux_boundary_telescoping F N).2, hL, hR]

end ZeroFluxBoundaryErratum

/-! ### 4. Missing Indicator Function $\chi(\cdot)$ in the Bivariate Interaction Kernel -/

section BivariateKernelErratum

/-- Repaired bivariate bounded-confidence interaction kernel
$P_1(\mathbf{v}, \mathbf{v}^*) = P_2(\mathbf{v}, \mathbf{v}^*) =
\chi(\sqrt{(v_1 - v_1^*)^2 + (v_2 - v_2^*)^2} \le \Delta)$ from Section 4.3.3 (eq. (32) /
line 854), restoring the omitted indicator function $\chi(\cdot)$ via `Set.indicator`. -/
@[expose] noncomputable def bivariateConfidenceKernel (Δ : ℝ) (v vStar : ℝ × ℝ) : ℝ :=
  Set.indicator
    {p : (ℝ × ℝ) × (ℝ × ℝ) | Real.sqrt ((p.1.1 - p.2.1) ^ 2 + (p.1.2 - p.2.2) ^ 2) ≤ Δ}
    (fun _ ↦ (1 : ℝ)) (v, vStar)

/-- Definitional expansion of `bivariateConfidenceKernel`. -/
theorem bivariateConfidenceKernel_def (Δ : ℝ) (v vStar : ℝ × ℝ) :
    bivariateConfidenceKernel Δ v vStar =
      Set.indicator
        {p : (ℝ × ℝ) × (ℝ × ℝ) | Real.sqrt ((p.1.1 - p.2.1) ^ 2 + (p.1.2 - p.2.2) ^ 2) ≤ Δ}
        (fun _ ↦ (1 : ℝ)) (v, vStar) := rfl

@[simp]
theorem bivariateConfidenceKernel_apply (Δ : ℝ) (v vStar : ℝ × ℝ) :
    bivariateConfidenceKernel Δ v vStar =
      Set.indicator
        {p : (ℝ × ℝ) × (ℝ × ℝ) | Real.sqrt ((p.1.1 - p.2.1) ^ 2 + (p.1.2 - p.2.2) ^ 2) ≤ Δ}
        (fun _ ↦ (1 : ℝ)) (v, vStar) := rfl

/-- Characterization of when `bivariateConfidenceKernel` equals `1`. -/
theorem bivariateConfidenceKernel_eq_one_iff (Δ : ℝ) (v vStar : ℝ × ℝ) :
    bivariateConfidenceKernel Δ v vStar = 1 ↔
      Real.sqrt ((v.1 - vStar.1) ^ 2 + (v.2 - vStar.2) ^ 2) ≤ Δ := by
  simp only [bivariateConfidenceKernel_apply, Set.indicator_apply, Set.mem_ofPred_eq]
  split_ifs with h <;> simp [h]

/-- Characterization of when `bivariateConfidenceKernel` equals `0`. -/
theorem bivariateConfidenceKernel_eq_zero_iff (Δ : ℝ) (v vStar : ℝ × ℝ) :
    bivariateConfidenceKernel Δ v vStar = 0 ↔
      Δ < Real.sqrt ((v.1 - vStar.1) ^ 2 + (v.2 - vStar.2) ^ 2) := by
  simp only [bivariateConfidenceKernel_apply, Set.indicator_apply, Set.mem_ofPred_eq]
  split_ifs with h
  · simp [h]
  · simp [lt_of_not_ge h]

/-- Nonnegativity of `bivariateConfidenceKernel`. -/
theorem bivariateConfidenceKernel_nonneg (Δ : ℝ) (v vStar : ℝ × ℝ) :
    0 ≤ bivariateConfidenceKernel Δ v vStar := by
  simp only [bivariateConfidenceKernel_apply, Set.indicator_apply]
  split_ifs <;> norm_num

/-- Upper bound `bivariateConfidenceKernel Δ v vStar ≤ 1`. -/
theorem bivariateConfidenceKernel_le_one (Δ : ℝ) (v vStar : ℝ × ℝ) :
    bivariateConfidenceKernel Δ v vStar ≤ 1 := by
  simp only [bivariateConfidenceKernel_apply, Set.indicator_apply]
  split_ifs <;> norm_num

/-- **Sharp repair for Erratum 4**: restoring the indicator function $\chi(\cdot)$ in line 854
produces a well-typed real-valued interaction kernel taking values in $\{0, 1\}$ and symmetric in
$(\mathbf{v}, \mathbf{v}^*)$. -/
theorem repair_bivariate_kernel_indicator_mem (Δ : ℝ) (v vStar : ℝ × ℝ) :
    bivariateConfidenceKernel Δ v vStar ∈ ({0, 1} : Set ℝ) ∧
      bivariateConfidenceKernel Δ v vStar = bivariateConfidenceKernel Δ vStar v := by
  refine ⟨?_, ?_⟩
  · simp only [bivariateConfidenceKernel_apply, Set.indicator_apply, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    split_ifs <;> simp
  · have hdist :
        (v.1 - vStar.1) ^ 2 + (v.2 - vStar.2) ^ 2 =
          (vStar.1 - v.1) ^ 2 + (vStar.2 - v.2) ^ 2 := by ring
    simp only [bivariateConfidenceKernel_apply, Set.indicator_apply, Set.mem_ofPred_eq, hdist]

/-- Concrete evaluation of `bivariateConfidenceKernel` at confidence radius $\Delta = 1$
(Section 4.3.3, line 856): interacting opinions at distance $\sqrt{1/2} \le 1$ evaluate to `1`,
while polarized clusters $(-1/2, 1/2)$ and $(1/2, -1/2)$ at distance $\sqrt{2} > 1$ evaluate to
`0`. -/
theorem bivariateConfidenceKernel_polarized_clusters_eval :
    bivariateConfidenceKernel 1 (0, 0) (1 / 2, 1 / 2) = 1 ∧
      bivariateConfidenceKernel 1 (-1 / 2, 1 / 2) (1 / 2, -1 / 2) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [bivariateConfidenceKernel_eq_one_iff]
    have hsq : ((0 : ℝ) - 1 / 2) ^ 2 + ((0 : ℝ) - 1 / 2) ^ 2 ≤ 1 ^ 2 := by norm_num
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hsq
  · rw [bivariateConfidenceKernel_eq_zero_iff]
    have hsq : (1 : ℝ) ^ 2 < (-1 / 2 - 1 / 2) ^ 2 + (1 / 2 - -1 / 2) ^ 2 := by norm_num
    simpa [Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num) hsq

end BivariateKernelErratum

end Papers.arxiv_2503_09848
