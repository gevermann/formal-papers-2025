module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Selin Aslan, Tristan van Leeuwen, Allard
   Mosk, Palina Salanevich, "PtyGenography: using generative models for regularization of the
   phase retrieval problem", arXiv:2502.01338 (v1), https://arxiv.org/abs/2502.01338v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01338.ReconstructionError

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Unified Variational Reconstruction and Generic Optimization Reductions

This module formalizes Section II.C and the generic optimization framework of Section III of
`arXiv:2502.01338v1`:
1. the unified variational objective
   $$\min_{{\bf z}, {\bf f}} \|\mathcal{A}({\bf f}) - {\bf y}\|_2^2 +
     \lambda^2 \|\mathcal{G}({\bf z}) - {\bf f}\|_2^2,$$
   its exact $\lambda = 0$ reduction to the conventional objective and its rigorous
   $\lambda \to \infty$ penalty convergence to the generative objective;
2. Lemma 3:
   $$\|\tilde{\bf f} - {\bf f}_0\|_2 \le
     \lambda\alpha \|\mathcal{G}({\bf z}_0) - {\bf f}_0\|_2 +
     2\alpha \|\boldsymbol{\varepsilon}\|_2,$$
   with the repaired general residual bound and Remark 3's noise-proportional parameter regime
   $\lambda \propto \|\boldsymbol{\varepsilon}\|_2$ (including asymptotic vanishing as
   $\|\boldsymbol{\varepsilon}\|_2 \to 0$); and
3. the generic weighted non-linear least-squares formulation
   $$\min_{{\bf x} \in \mathbb{C}^d} \|\mathcal{A}(\mathcal{B}({\bf x})) - {\bf y}\|_2^2 +
     \lambda^2 \|{\bf w} \odot {\bf x}\|_2^2$$
   and its exact algebraic reductions to the conventional, generative, combined, and
   Tikhonov-regularized (${\bf w} = {\bf 1}$) variational problems.

## Main declarations

- `Papers.arxiv_2502_01338.combinedObjective`,
  `Papers.arxiv_2502_01338.combinedObjective_zero_lam`,
  `Papers.arxiv_2502_01338.combinedObjective_on_graph`,
  `Papers.arxiv_2502_01338.isMinOn_combinedObjective_zero_iff`,
  `Papers.arxiv_2502_01338.combinedObjective_penalty_le`,
  `Papers.arxiv_2502_01338.tendsto_penalty_zero_of_isMinOn_combinedObjective`,
  `Papers.arxiv_2502_01338.tendsto_iInf_combinedObjective_atTop`,
  `Papers.arxiv_2502_01338.tendsto_generativeObjective_of_isMinOn_combinedObjective`:
  unified variational objective and its $\lambda = 0$ and $\lambda \to \infty$ limiting regimes.
- `Papers.arxiv_2502_01338.unified_error_le_residual_add_noise`,
  `Papers.arxiv_2502_01338.unified_residual_sq_le`,
  `Papers.arxiv_2502_01338.unified_residual_le_sqrt_general`,
  `Papers.arxiv_2502_01338.unified_residual_le_sqrt`,
  `Papers.arxiv_2502_01338.unified_residual_le_bias_add_noise`,
  `Papers.arxiv_2502_01338.unified_reconstruction_error_bound_abs`,
  `Papers.arxiv_2502_01338.unified_reconstruction_error_bound`,
  `Papers.arxiv_2502_01338.unified_reconstruction_error_bound_bias`,
  `Papers.arxiv_2502_01338.unified_reconstruction_error_bound_euclidean`:
  Lemma 3 reconstruction error bound and its intermediate proof steps.
- `Papers.arxiv_2502_01338.unified_error_bound_proportional_lambda`,
  `Papers.arxiv_2502_01338.unified_error_bound_linear_noise`,
  `Papers.arxiv_2502_01338.unified_error_tendsto_zero_of_proportional_lambda`:
  Remark 3 noise-proportional parameter regime and vanishing-noise limit.
- `Papers.arxiv_2502_01338.hadamardProd`,
  `Papers.arxiv_2502_01338.unifiedGenericObjective`,
  `Papers.arxiv_2502_01338.unifiedGenericObjective_conventional`,
  `Papers.arxiv_2502_01338.isMinOn_conventionalObjective_iff_unifiedGenericObjective`,
  `Papers.arxiv_2502_01338.unifiedGenericObjective_generative`,
  `Papers.arxiv_2502_01338.isMinOn_generativeObjective_iff_unifiedGenericObjective`,
  `Papers.arxiv_2502_01338.fstBlock`, `Papers.arxiv_2502_01338.sndBlock`,
  `Papers.arxiv_2502_01338.pairBlock`, `Papers.arxiv_2502_01338.combinedWeight`,
  `Papers.arxiv_2502_01338.allOnesWeight`, `Papers.arxiv_2502_01338.combinedOperatorB`,
  `Papers.arxiv_2502_01338.combinedVarEquiv`,
  `Papers.arxiv_2502_01338.unifiedGenericObjective_combined`,
  `Papers.arxiv_2502_01338.isMinOn_combinedObjective_iff_unifiedGenericObjective`,
  `Papers.arxiv_2502_01338.unifiedGenericObjective_allOnes`,
  `Papers.arxiv_2502_01338.unifiedGenericObjective_combined_allOnes`:
  generic non-linear optimization formulation and its exact reductions.

## Source correspondence

- `SampTA_PtyGenography.tex` (`arXiv:2502.01338v1`):
  - Equation (3) (`\label{eq:combined}`, lines 228–231): `combinedObjective`,
    `combinedObjective_zero_lam`, `combinedObjective_on_graph`,
    `isMinOn_combinedObjective_zero_iff`, `combinedObjective_penalty_le`,
    `tendsto_penalty_zero_of_isMinOn_combinedObjective`, `tendsto_iInf_combinedObjective_atTop`,
    `tendsto_generativeObjective_of_isMinOn_combinedObjective`.
  - Section II.C Lemma 3 (`\label{lem: unified bound}`, lines 233–249):
    `unified_error_le_residual_add_noise`, `unified_residual_sq_le`,
    `unified_residual_le_sqrt_general`, `unified_residual_le_sqrt`,
    `unified_residual_le_bias_add_noise`, `unified_reconstruction_error_bound_abs`,
    `unified_reconstruction_error_bound`, `unified_reconstruction_error_bound_bias`,
    `unified_reconstruction_error_bound_euclidean`.
  - Section II.C Remark 3 (lines 251–264): `unified_error_bound_proportional_lambda`,
    `unified_error_bound_linear_noise`, `unified_error_tendsto_zero_of_proportional_lambda`.
  - Section III Equation (4) & Section III.A Tikhonov weights (`\label{eq: unified formulation}`,
    lines 268–277, 322): `hadamardProd`, `unifiedGenericObjective`,
    `unifiedGenericObjective_conventional`,
    `isMinOn_conventionalObjective_iff_unifiedGenericObjective`,
    `unifiedGenericObjective_generative`,
    `isMinOn_generativeObjective_iff_unifiedGenericObjective`,
    `combinedWeight`, `allOnesWeight`, `combinedOperatorB`, `combinedVarEquiv`,
    `unifiedGenericObjective_combined`, `isMinOn_combinedObjective_iff_unifiedGenericObjective`,
    `unifiedGenericObjective_allOnes`, `unifiedGenericObjective_combined_allOnes`.

## Formalization Notes

See `README.md#formalization-notes` for a minor proof-step note on the intermediate displayed
inequality in the proof of Lemma 3 (`SampTA_PtyGenography.tex:246`). Lemma 3 itself holds
unchanged via `unified_residual_le_sqrt_general` evaluated at `f = f₀`.
-/

public section

namespace Papers.arxiv_2502_01338

open Filter Function Set Topology
open scoped NNReal BigOperators

/-! ### Section II.C: Unified Variational Objective and Limiting Regimes -/

section CombinedObjective

variable {Z E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

/-- Combined variational objective
$\|\mathcal{A}({\bf f}) - {\bf y}\|_2^2 + \lambda^2 \|\mathcal{G}({\bf z}) - {\bf f}\|_2^2$
coupling the classical data-fidelity residual with a quadratic penalty towards the generative
prior. -/
def combinedObjective (A : E → F) (G : Z → E) (y : F) (lam : ℝ) (zf : Z × E) : ℝ :=
  ‖A zf.2 - y‖ ^ 2 + lam ^ 2 * ‖G zf.1 - zf.2‖ ^ 2

/-- Definitional unfolding of `combinedObjective`. -/
theorem combinedObjective_def (A : E → F) (G : Z → E) (y : F) (lam : ℝ) (zf : Z × E) :
    combinedObjective A G y lam zf = ‖A zf.2 - y‖ ^ 2 + lam ^ 2 * ‖G zf.1 - zf.2‖ ^ 2 :=
  by rfl

/-- Pointwise evaluation of `combinedObjective` on a pair `(z, f)`. -/
@[simp, grind =]
theorem combinedObjective_apply (A : E → F) (G : Z → E) (y : F) (lam : ℝ) (z : Z) (f : E) :
    combinedObjective A G y lam (z, f) = ‖A f - y‖ ^ 2 + lam ^ 2 * ‖G z - f‖ ^ 2 :=
  by rfl

/-- Nonnegativity of `combinedObjective`. -/
theorem combinedObjective_nonneg (A : E → F) (G : Z → E) (y : F) (lam : ℝ) (zf : Z × E) :
    0 ≤ combinedObjective A G y lam zf := by
  unfold combinedObjective
  positivity

/-- At $\lambda = 0$, the combined variational objective reduces to the conventional squared
objective $\|\mathcal{A}({\bf f}) - {\bf y}\|_2^2$. -/
theorem combinedObjective_zero_lam (A : E → F) (G : Z → E) (y : F) (z : Z) (f : E) :
    combinedObjective A G y 0 (z, f) = conventionalObjective A y f := by
  simp [combinedObjective]

/-- On the graph ${\bf f} = \mathcal{G}({\bf z})$ of the generative model, the combined
variational objective reduces to the generative squared objective
$\|\mathcal{A}(\mathcal{G}({\bf z})) - {\bf y}\|_2^2$. -/
theorem combinedObjective_on_graph (A : E → F) (G : Z → E) (y : F) (lam : ℝ) (z : Z) :
    combinedObjective A G y lam (z, G z) = generativeObjective A G y z := by
  simp [combinedObjective]

/-- Global minimization of `combinedObjective` at $\lambda = 0$ over `Z × E` is equivalent to
global minimization of `conventionalObjective` over `E`. -/
theorem isMinOn_combinedObjective_zero_iff {A : E → F} {G : Z → E} {y : F} {zHat : Z}
    {fHat : E} :
    IsMinOn (combinedObjective A G y 0) univ (zHat, fHat) ↔
      IsMinOn (conventionalObjective A y) univ fHat := by
  simp only [isMinOn_univ_iff, Prod.forall, combinedObjective_zero_lam]
  exact ⟨fun h f ↦ h zHat f, fun h _ f ↦ h f⟩

/-- Penalty-term decay for any global minimizer `(zHat, fHat)` of `combinedObjective A G y lam`
with `lam ≠ 0`: comparing against `(z, G z)` yields
$\|\mathcal{G}(\tilde{\bf z}) - \tilde{\bf f}\| \le
\|\mathcal{A}(\mathcal{G}({\bf z})) - {\bf y}\| / |\lambda|$. -/
theorem combinedObjective_penalty_le {A : E → F} {G : Z → E} {y : F} {lam : ℝ} {zHat : Z}
    {fHat : E} (hlam : lam ≠ 0)
    (hmin : IsMinOn (combinedObjective A G y lam) univ (zHat, fHat)) (z : Z) :
    ‖G zHat - fHat‖ ≤ ‖A (G z) - y‖ / |lam| := by
  have hle : lam ^ 2 * ‖G zHat - fHat‖ ^ 2 ≤ ‖A (G z) - y‖ ^ 2 := by
    have h1 := isMinOn_univ_iff.mp hmin (z, G z)
    simp only [combinedObjective_apply, sub_self, norm_zero, sq, mul_zero, add_zero] at h1
    have hnonneg : 0 ≤ ‖A fHat - y‖ * ‖A fHat - y‖ := mul_self_nonneg _
    nlinarith
  have hsq : (|lam| * ‖G zHat - fHat‖) ^ 2 ≤ ‖A (G z) - y‖ ^ 2 := by
    calc
      (|lam| * ‖G zHat - fHat‖) ^ 2 = lam ^ 2 * ‖G zHat - fHat‖ ^ 2 := by
        rw [mul_pow, sq_abs]
      _ ≤ ‖A (G z) - y‖ ^ 2 := hle
  have hmul : |lam| * ‖G zHat - fHat‖ ≤ ‖A (G z) - y‖ :=
    (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq
  exact (le_div_iff₀' (abs_pos.mpr hlam)).mpr hmul

/-- As $\lambda \to \infty$, the penalty mismatch $\|\mathcal{G}(\tilde{\bf z}_\lambda) -
\tilde{\bf f}_\lambda\|$ converges to $0$ along any family of minimizers of the combined
variational problem. -/
theorem tendsto_penalty_zero_of_isMinOn_combinedObjective [Nonempty Z] {A : E → F} {G : Z → E}
    {y : F} {zHat : ℝ → Z} {fHat : ℝ → E}
    (hmin : ∀ᶠ lam in atTop, IsMinOn (combinedObjective A G y lam) univ (zHat lam, fHat lam)) :
    Tendsto (fun lam ↦ ‖G (zHat lam) - fHat lam‖) atTop (nhds 0) := by
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  have hupper : Tendsto (fun lam : ℝ ↦ ‖A (G z₀) - y‖ / lam) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hmin, eventually_gt_atTop (0 : ℝ)] with lam hlam_min hlam_pos
  simpa [abs_of_pos hlam_pos] using combinedObjective_penalty_le hlam_pos.ne' hlam_min z₀

/-- The optimal value of the combined variational objective is bounded above by the optimal value
of the generative objective for every regularization parameter $\lambda \in \mathbb{R}$. -/
theorem iInf_combinedObjective_le_iInf_generativeObjective [Nonempty Z]
    (A : E → F) (G : Z → E) (y : F) (lam : ℝ) :
    (⨅ zf : Z × E, combinedObjective A G y lam zf) ≤ ⨅ z : Z, generativeObjective A G y z := by
  have hbdd : BddBelow (range fun zf : Z × E ↦ combinedObjective A G y lam zf) :=
    ⟨0, by rintro _ ⟨zf, rfl⟩; exact combinedObjective_nonneg A G y lam zf⟩
  refine le_ciInf fun z ↦ ?_
  exact (ciInf_le hbdd (z, G z)).trans_eq (combinedObjective_on_graph A G y lam z)

/-- Quantitative Cauchy-Schwarz comparison between `generativeObjective` and `combinedObjective`
under an `α`-Lipschitz forward map `A`: for every `lam ≠ 0` and `(z, f)`,
$\|\mathcal{A}(\mathcal{G}({\bf z})) - {\bf y}\|^2 \le
(1 + \alpha^2 / \lambda^2)\,(\|\mathcal{A}({\bf f}) - {\bf y}\|^2 +
\lambda^2 \|\mathcal{G}({\bf z}) - {\bf f}\|^2)$. -/
theorem generativeObjective_le_one_add_div_sq_mul_combinedObjective {α : ℝ≥0} {A : E → F}
    {G : Z → E} {y : F} {lam : ℝ} (hA : LipschitzWith α A) (hlam : lam ≠ 0) (z : Z) (f : E) :
    generativeObjective A G y z ≤
      (1 + (α : ℝ) ^ 2 / lam ^ 2) * combinedObjective A G y lam (z, f) := by
  have htri : ‖A (G z) - y‖ ≤ (α : ℝ) * ‖G z - f‖ + ‖A f - y‖ := by
    have h1 : ‖A (G z) - y‖ ≤ ‖A (G z) - A f‖ + ‖A f - y‖ :=
      norm_sub_le_norm_sub_add_norm_sub (A (G z)) (A f) y
    have h2 : ‖A (G z) - A f‖ ≤ (α : ℝ) * ‖G z - f‖ := by
      simpa only [dist_eq_norm] using hA.dist_le_mul (G z) f
    linarith
  have hsq : ‖A (G z) - y‖ ^ 2 ≤ ((α : ℝ) * ‖G z - f‖ + ‖A f - y‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htri
  have hcs : ((α : ℝ) * ‖G z - f‖ + ‖A f - y‖) ^ 2 ≤
      (1 + (α : ℝ) ^ 2 / lam ^ 2) * (‖A f - y‖ ^ 2 + lam ^ 2 * ‖G z - f‖ ^ 2) := by
    have hdiff :
        (1 + (α : ℝ) ^ 2 / lam ^ 2) * (‖A f - y‖ ^ 2 + lam ^ 2 * ‖G z - f‖ ^ 2) -
          ((α : ℝ) * ‖G z - f‖ + ‖A f - y‖) ^ 2 =
        (lam * ‖G z - f‖ - ((α : ℝ) / lam) * ‖A f - y‖) ^ 2 := by
      field_simp [hlam]
      ring
    linarith [sq_nonneg (lam * ‖G z - f‖ - ((α : ℝ) / lam) * ‖A f - y‖)]
  simpa only [generativeObjective_apply, combinedObjective_apply] using hsq.trans hcs

/-- Penalty-limit convergence of optimal values as $\lambda \to \infty$: when $\mathcal{A}$ is
$\alpha$-Lipschitz, the infimum of the combined variational objective `combinedObjective` converges
to the infimum of the generative objective `generativeObjective`. -/
theorem tendsto_iInf_combinedObjective_atTop [Nonempty Z] {α : ℝ≥0} {A : E → F} {G : Z → E}
    {y : F} (hA : LipschitzWith α A) :
    Tendsto (fun lam : ℝ ↦ ⨅ zf : Z × E, combinedObjective A G y lam zf) atTop
      (nhds (⨅ z : Z, generativeObjective A G y z)) := by
  set M : ℝ := ⨅ z : Z, generativeObjective A G y z
  have hbdd_gen : BddBelow (range fun z : Z ↦ generativeObjective A G y z) :=
    ⟨0, by rintro _ ⟨z, rfl⟩; simp only [generativeObjective_apply]; positivity⟩
  have hden_tendsto : Tendsto (fun lam : ℝ ↦ 1 + (α : ℝ) ^ 2 / lam ^ 2) atTop (nhds 1) := by
    have hsq_atTop : Tendsto (fun lam : ℝ ↦ lam ^ 2) atTop atTop :=
      Filter.Tendsto.atTop_mul_atTop₀ tendsto_id tendsto_id |>.congr (fun lam ↦ (sq lam).symm)
    have hdiv : Tendsto (fun lam : ℝ ↦ (α : ℝ) ^ 2 / lam ^ 2) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hsq_atTop
    simpa using tendsto_const_nhds.add hdiv
  have hlo_tendsto : Tendsto (fun lam : ℝ ↦ M / (1 + (α : ℝ) ^ 2 / lam ^ 2)) atTop (nhds M) := by
    simpa [div_eq_mul_inv] using (hden_tendsto.inv₀ one_ne_zero).const_mul M
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tendsto tendsto_const_nhds ?_
    (Eventually.of_forall fun lam ↦ iInf_combinedObjective_le_iInf_generativeObjective A G y lam)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam_pos
  have hden_pos : 0 < 1 + (α : ℝ) ^ 2 / lam ^ 2 := by positivity
  refine le_ciInf fun ⟨z, f⟩ ↦ ?_
  rw [div_le_iff₀' hden_pos]
  exact (ciInf_le hbdd_gen z).trans
    (generativeObjective_le_one_add_div_sq_mul_combinedObjective hA hlam_pos.ne' z f)

/-- Penalty-limit convergence along minimizers as $\lambda \to \infty$: when $\mathcal{A}$ is
$\alpha$-Lipschitz and `(zHat lam, fHat lam)` globally minimizes `combinedObjective A G y lam`, the
generative objective value `generativeObjective A G y (zHat lam)` converges to the infimum of
`generativeObjective A G y`. -/
theorem tendsto_generativeObjective_of_isMinOn_combinedObjective [Nonempty Z] {α : ℝ≥0}
    {A : E → F} {G : Z → E} {y : F} {zHat : ℝ → Z} {fHat : ℝ → E} (hA : LipschitzWith α A)
    (hmin : ∀ᶠ lam in atTop, IsMinOn (combinedObjective A G y lam) univ (zHat lam, fHat lam)) :
    Tendsto (fun lam : ℝ ↦ generativeObjective A G y (zHat lam)) atTop
      (nhds (⨅ z : Z, generativeObjective A G y z)) := by
  set M : ℝ := ⨅ z : Z, generativeObjective A G y z
  have hbdd_gen : BddBelow (range fun z : Z ↦ generativeObjective A G y z) :=
    ⟨0, by rintro _ ⟨z, rfl⟩; simp only [generativeObjective_apply]; positivity⟩
  have hden_tendsto : Tendsto (fun lam : ℝ ↦ 1 + (α : ℝ) ^ 2 / lam ^ 2) atTop (nhds 1) := by
    have hsq_atTop : Tendsto (fun lam : ℝ ↦ lam ^ 2) atTop atTop :=
      Filter.Tendsto.atTop_mul_atTop₀ tendsto_id tendsto_id |>.congr (fun lam ↦ (sq lam).symm)
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hsq_atTop)
  have hup_tendsto : Tendsto (fun lam : ℝ ↦ (1 + (α : ℝ) ^ 2 / lam ^ 2) * M) atTop (nhds M) := by
    simpa using hden_tendsto.mul_const M
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_tendsto
    (Eventually.of_forall fun lam ↦ ciInf_le hbdd_gen (zHat lam)) ?_
  filter_upwards [hmin, eventually_gt_atTop (0 : ℝ)] with lam hlam_min hlam_pos
  have hcomb_le_M : combinedObjective A G y lam (zHat lam, fHat lam) ≤ M := by
    refine le_ciInf fun z ↦ ?_
    exact (isMinOn_univ_iff.mp hlam_min (z, G z)).trans_eq (combinedObjective_on_graph A G y lam z)
  have h1 := generativeObjective_le_one_add_div_sq_mul_combinedObjective (G := G) (y := y)
    hA hlam_pos.ne' (zHat lam) (fHat lam)
  have hden_nonneg : 0 ≤ 1 + (α : ℝ) ^ 2 / lam ^ 2 := by positivity
  exact h1.trans (mul_le_mul_of_nonneg_left hcomb_le_M hden_nonneg)

/-! ### Section II.C: Lemma 3 and Remark 3 -/

/-- Bi-Lipschitz and reverse-triangle lower bound for the unified reconstruction error:
$\alpha^{-1} \|\tilde{\bf f} - {\bf f}_0\| \le
\|\mathcal{A}(\tilde{\bf f}) - {\bf y}\| + \|\boldsymbol{\varepsilon}\|$. -/
theorem unified_error_le_residual_add_noise {α : ℝ≥0} {A : E → F} {f₀ fHat : E} {y ε : F}
    (hA : BiLipschitzWith α α A) (hα : 0 < α) (hy : y = A f₀ + ε) :
    (α : ℝ)⁻¹ * ‖fHat - f₀‖ ≤ ‖A fHat - y‖ + ‖ε‖ := by
  have hlo := conventional_residual_lower_bound hA hα (fHat := fHat) hy
  linarith

/-- Optimality inequality for the combined variational estimator: if `(zHat, fHat)` globally
minimizes `combinedObjective A G y lam`, then for every candidate pair `(z, f)`,
$\|\mathcal{A}(\tilde{\bf f}) - {\bf y}\|^2 \le
\|\mathcal{A}({\bf f}) - {\bf y}\|^2 + \lambda^2 \|\mathcal{G}({\bf z}) - {\bf f}\|^2$. -/
theorem unified_residual_sq_le {A : E → F} {G : Z → E} {y : F} {lam : ℝ} {zHat : Z} {fHat : E}
    (hmin : IsMinOn (combinedObjective A G y lam) univ (zHat, fHat)) (z : Z) (f : E) :
    ‖A fHat - y‖ ^ 2 ≤ ‖A f - y‖ ^ 2 + lam ^ 2 * ‖G z - f‖ ^ 2 := by
  have h1 : ‖A fHat - y‖ ^ 2 ≤ combinedObjective A G y lam (zHat, fHat) := by
    simp only [combinedObjective_apply]
    have : 0 ≤ lam ^ 2 * ‖G zHat - fHat‖ ^ 2 := by positivity
    linarith
  exact h1.trans (isMinOn_univ_iff.mp hmin (z, f))

/-- Sharp general square-root residual bound for any candidate pair `(z, f)`:
$\|\mathcal{A}(\tilde{\bf f}) - {\bf y}\| \le
\sqrt{\|\mathcal{A}({\bf f}) - {\bf y}\|^2 + \lambda^2 \|\mathcal{G}({\bf z}) - {\bf f}\|^2}$.
At ${\bf f} = {\bf f}_0$ this specializes to `unified_residual_le_sqrt`, whereas splitting
$\|\mathcal{A}({\bf f}) - {\bf y}\|^2$ into
$\|\mathcal{A}({\bf f}) - \mathcal{A}({\bf f}_0)\|^2 + \|\boldsymbol{\varepsilon}\|^2$ fails for
general ${\bf f}$ (see `exists_counterexample_unified_residual_sqrt_step`). -/
theorem unified_residual_le_sqrt_general {A : E → F} {G : Z → E} {y : F} {lam : ℝ}
    {zHat : Z} {fHat : E}
    (hmin : IsMinOn (combinedObjective A G y lam) univ (zHat, fHat)) (z : Z) (f : E) :
    ‖A fHat - y‖ ≤ Real.sqrt (‖A f - y‖ ^ 2 + lam ^ 2 * ‖G z - f‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (A fHat - y))]
  exact Real.sqrt_le_sqrt (unified_residual_sq_le hmin z f)

/-- Square-root residual bound at ${\bf f} = {\bf f}_0$ for any global minimizer `(zHat, fHat)`
of `combinedObjective A G y lam`:
$\|\mathcal{A}(\tilde{\bf f}) - {\bf y}\| \le
\sqrt{\lambda^2 \|\mathcal{G}({\bf z}_0) - {\bf f}_0\|^2 + \|\boldsymbol{\varepsilon}\|^2}$. -/
theorem unified_residual_le_sqrt {A : E → F} {G : Z → E} {f₀ fHat : E} {z₀ zHat : Z}
    {y ε : F} {lam : ℝ} (hy : y = A f₀ + ε)
    (hmin : IsMinOn (combinedObjective A G y lam) univ (zHat, fHat)) :
    ‖A fHat - y‖ ≤ Real.sqrt (lam ^ 2 * ‖G z₀ - f₀‖ ^ 2 + ‖ε‖ ^ 2) := by
  have h := unified_residual_le_sqrt_general hmin z₀ f₀
  have hy₀ : ‖A f₀ - y‖ ^ 2 = ‖ε‖ ^ 2 := by
    rw [hy]
    simp
  rwa [hy₀, add_comm] at h

/-- Elementary subadditivity bound $\sqrt{a^2 + b^2} \le |a| + |b|$ for real numbers. -/
theorem sqrt_add_sq_le_abs_add_abs (a b : ℝ) :
    Real.sqrt (a ^ 2 + b ^ 2) ≤ |a| + |b| := by
  have hnonneg : 0 ≤ |a| + |b| := by positivity
  rw [← Real.sqrt_sq hnonneg]
  apply Real.sqrt_le_sqrt
  have : 0 ≤ 2 * |a| * |b| := by positivity
  calc
    a ^ 2 + b ^ 2 = |a| ^ 2 + |b| ^ 2 := by rw [sq_abs, sq_abs]
    _ ≤ |a| ^ 2 + |b| ^ 2 + 2 * |a| * |b| := by linarith
    _ = (|a| + |b|) ^ 2 := by ring

/-- Residual upper bound for arbitrary real $\lambda$:
$\|\mathcal{A}(\tilde{\bf f}) - {\bf y}\| \le
|\lambda| \|\mathcal{G}({\bf z}_0) - {\bf f}_0\| + \|\boldsymbol{\varepsilon}\|$. -/
theorem unified_residual_le_abs_bias_add_noise {A : E → F} {G : Z → E} {f₀ fHat : E} {z₀ zHat : Z}
    {y ε : F} {lam : ℝ} (hy : y = A f₀ + ε)
    (hmin : IsMinOn (combinedObjective A G y lam) univ (zHat, fHat)) :
    ‖A fHat - y‖ ≤ |lam| * ‖G z₀ - f₀‖ + ‖ε‖ := by
  have hsqrt := unified_residual_le_sqrt (z₀ := z₀) hy hmin
  have h1 : lam ^ 2 * ‖G z₀ - f₀‖ ^ 2 = (lam * ‖G z₀ - f₀‖) ^ 2 := by ring
  rw [h1] at hsqrt
  have h2 := sqrt_add_sq_le_abs_add_abs (lam * ‖G z₀ - f₀‖) ‖ε‖
  rw [abs_mul, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at h2
  exact hsqrt.trans h2

/-- Residual upper bound for the combined variational estimator: for $0 \le \lambda$ and any
reference latent vector ${\bf z}_0$,
$\|\mathcal{A}(\tilde{\bf f}) - {\bf y}\| \le
\lambda \|\mathcal{G}({\bf z}_0) - {\bf f}_0\| + \|\boldsymbol{\varepsilon}\|$. -/
theorem unified_residual_le_bias_add_noise {A : E → F} {G : Z → E} {f₀ fHat : E} {z₀ zHat : Z}
    {y ε : F} {lam : ℝ} (hlam : 0 ≤ lam) (hy : y = A f₀ + ε)
    (hmin : IsMinOn (combinedObjective A G y lam) univ (zHat, fHat)) :
    ‖A fHat - y‖ ≤ lam * ‖G z₀ - f₀‖ + ‖ε‖ := by
  simpa [abs_of_nonneg hlam] using unified_residual_le_abs_bias_add_noise (z₀ := z₀) hy hmin

/-- Reconstruction error bound for the combined variational approach valid for any real
$\lambda \in \mathbb{R}$:
$\|\tilde{\bf f} - {\bf f}_0\| \le
|\lambda|\alpha \|\mathcal{G}({\bf z}_0) - {\bf f}_0\| + 2\alpha \|\boldsymbol{\varepsilon}\|$. -/
theorem unified_reconstruction_error_bound_abs {α : ℝ≥0} {A : E → F} {G : Z → E} {f₀ fHat : E}
    {z₀ zHat : Z} {y ε : F} {lam : ℝ} (hA : BiLipschitzWith α α A) (hy : y = A f₀ + ε)
    (hmin : IsMinOn (combinedObjective A G y lam) univ (zHat, fHat)) :
    ‖fHat - f₀‖ ≤ |lam| * (α : ℝ) * ‖G z₀ - f₀‖ + 2 * (α : ℝ) * ‖ε‖ := by
  have hres := unified_residual_le_abs_bias_add_noise (z₀ := z₀) hy hmin
  have htri : ‖A fHat - A f₀‖ ≤ ‖A fHat - y‖ + ‖ε‖ := by
    have h1 : ‖A fHat - A f₀‖ - ‖ε‖ ≤ ‖A fHat - y‖ := by
      rw [hy, ← sub_sub]
      exact norm_sub_norm_le (A fHat - A f₀) ε
    linarith
  have hbilip : ‖fHat - f₀‖ ≤ (α : ℝ) * ‖A fHat - A f₀‖ :=
    norm_sub_le_mul_norm_sub_of_biLipschitzWith hA fHat f₀
  have hα_nonneg : (0 : ℝ) ≤ α := NNReal.coe_nonneg α
  calc
    ‖fHat - f₀‖ ≤ (α : ℝ) * ‖A fHat - A f₀‖ := hbilip
    _ ≤ (α : ℝ) * (‖A fHat - y‖ + ‖ε‖) := mul_le_mul_of_nonneg_left htri hα_nonneg
    _ ≤ (α : ℝ) * (|lam| * ‖G z₀ - f₀‖ + ‖ε‖ + ‖ε‖) := by gcongr
    _ = |lam| * (α : ℝ) * ‖G z₀ - f₀‖ + 2 * (α : ℝ) * ‖ε‖ := by ring

/-- Reconstruction error bound for the combined variational approach: if $\mathcal{A}$ is
$(\alpha, \alpha)$-bi-Lipschitz, ${\bf y} = \mathcal{A}({\bf f}_0) + \boldsymbol{\varepsilon}$,
$0 \le \lambda$, and `(zHat, fHat)` globally minimizes `combinedObjective A G y lam`, then for
every reference latent vector ${\bf z}_0$,
$\|\tilde{\bf f} - {\bf f}_0\| \le
\lambda\alpha \|\mathcal{G}({\bf z}_0) - {\bf f}_0\| + 2\alpha \|\boldsymbol{\varepsilon}\|$. -/
theorem unified_reconstruction_error_bound {α : ℝ≥0} {A : E → F} {G : Z → E} {f₀ fHat : E}
    {z₀ zHat : Z} {y ε : F} {lam : ℝ} (hA : BiLipschitzWith α α A) (hlam : 0 ≤ lam)
    (hy : y = A f₀ + ε) (hmin : IsMinOn (combinedObjective A G y lam) univ (zHat, fHat)) :
    ‖fHat - f₀‖ ≤ lam * (α : ℝ) * ‖G z₀ - f₀‖ + 2 * (α : ℝ) * ‖ε‖ := by
  simpa [abs_of_nonneg hlam] using unified_reconstruction_error_bound_abs hA (z₀ := z₀) hy hmin

/-- When ${\bf z}_0 \in \mathrm{arg\,min}_{\bf z} \|\mathcal{G}({\bf z}) - {\bf f}_0\|$ is a
best-approximating latent vector, the unified reconstruction error is bounded directly in terms of
the infimal bias `generativeBias G f₀`:
$\|\tilde{\bf f} - {\bf f}_0\| \le
\lambda\alpha \inf_{\bf z} \|\mathcal{G}({\bf z}) - {\bf f}_0\| +
2\alpha \|\boldsymbol{\varepsilon}\|$. -/
theorem unified_reconstruction_error_bound_bias {α : ℝ≥0} {A : E → F} {G : Z → E}
    {f₀ fHat : E} {z₀ zHat : Z} {y ε : F} {lam : ℝ} (hA : BiLipschitzWith α α A)
    (hlam : 0 ≤ lam) (hy : y = A f₀ + ε)
    (hmin : IsMinOn (combinedObjective A G y lam) univ (zHat, fHat))
    (hz₀ : IsMinOn (fun z ↦ ‖G z - f₀‖) univ z₀) :
    ‖fHat - f₀‖ ≤ lam * (α : ℝ) * generativeBias G f₀ + 2 * (α : ℝ) * ‖ε‖ := by
  rw [generativeBias_eq_of_isMinOn hz₀]
  exact unified_reconstruction_error_bound hA hlam hy hmin

/-- Concrete specialization of the unified reconstruction error bound to the Euclidean spaces
$\mathcal{G} : \mathbb{C}^k \to \mathbb{C}^n$ and $\mathcal{A} : \mathbb{C}^n \to \mathbb{C}^m$. -/
theorem unified_reconstruction_error_bound_euclidean {k n m : ℕ} {α : ℝ≥0}
    {A : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin m)}
    {G : EuclideanSpace ℂ (Fin k) → EuclideanSpace ℂ (Fin n)}
    {f₀ fHat : EuclideanSpace ℂ (Fin n)} {z₀ zHat : EuclideanSpace ℂ (Fin k)}
    {y ε : EuclideanSpace ℂ (Fin m)} {lam : ℝ} (hA : BiLipschitzWith α α A) (hlam : 0 ≤ lam)
    (hy : y = A f₀ + ε) (hmin : IsMinOn (combinedObjective A G y lam) univ (zHat, fHat)) :
    ‖fHat - f₀‖ ≤ lam * (α : ℝ) * ‖G z₀ - f₀‖ + 2 * (α : ℝ) * ‖ε‖ :=
  unified_reconstruction_error_bound hA hlam hy hmin

/-- When the regularization parameter is chosen proportional to the noise intensity
($\lambda = c \|\boldsymbol{\varepsilon}\|$ with $0 \le c$), the reconstruction error of the
combined estimator satisfies
$\|\tilde{\bf f} - {\bf f}_0\| \le
\alpha (c \|\mathcal{G}({\bf z}_0) - {\bf f}_0\| + 2) \|\boldsymbol{\varepsilon}\|$. -/
theorem unified_error_bound_proportional_lambda {α : ℝ≥0} {A : E → F} {G : Z → E}
    {f₀ fHat : E} {z₀ zHat : Z} {y ε : F} {lam c : ℝ} (hA : BiLipschitzWith α α A)
    (hc : 0 ≤ c) (hlam : lam = c * ‖ε‖) (hy : y = A f₀ + ε)
    (hmin : IsMinOn (combinedObjective A G y lam) univ (zHat, fHat)) :
    ‖fHat - f₀‖ ≤ ((α : ℝ) * (c * ‖G z₀ - f₀‖ + 2)) * ‖ε‖ := by
  have hlam_nonneg : 0 ≤ lam := by
    rw [hlam]
    exact mul_nonneg hc (norm_nonneg ε)
  have h := unified_reconstruction_error_bound hA (z₀ := z₀) hlam_nonneg hy hmin
  calc
    ‖fHat - f₀‖ ≤ lam * (α : ℝ) * ‖G z₀ - f₀‖ + 2 * (α : ℝ) * ‖ε‖ := h
    _ = ((α : ℝ) * (c * ‖G z₀ - f₀‖ + 2)) * ‖ε‖ := by rw [hlam]; ring

/-- Under proportional regularization $\lambda = c \|\boldsymbol{\varepsilon}\|$ ($0 \le c$),
the linear-noise constant $C = \alpha (c \|\mathcal{G}({\bf z}_0) - {\bf f}_0\| + 2)$ is
non-negative and satisfies $\|\tilde{\bf f} - {\bf f}_0\| \le C \|\boldsymbol{\varepsilon}\|$. -/
theorem unified_error_bound_linear_noise {α : ℝ≥0} {A : E → F} {G : Z → E}
    {f₀ fHat : E} {z₀ zHat : Z} {y ε : F} {lam c : ℝ} (hA : BiLipschitzWith α α A)
    (hc : 0 ≤ c) (hlam : lam = c * ‖ε‖) (hy : y = A f₀ + ε)
    (hmin : IsMinOn (combinedObjective A G y lam) univ (zHat, fHat)) :
    ‖fHat - f₀‖ ≤ ((α : ℝ) * (c * ‖G z₀ - f₀‖ + 2)) * ‖ε‖ ∧
      0 ≤ (α : ℝ) * (c * ‖G z₀ - f₀‖ + 2) :=
  ⟨unified_error_bound_proportional_lambda hA hc hlam hy hmin, by positivity⟩

/-- Vanishing-noise asymptotic consistency: under proportional regularization
$\lambda_t = c \|\boldsymbol{\varepsilon}_t\|$ ($0 \le c$), as $\|\boldsymbol{\varepsilon}_t\|
\to 0$ along any filter `l`, the reconstruction error $\|\tilde{\bf f}_t - {\bf f}_0\|$
converges to $0$. -/
theorem unified_error_tendsto_zero_of_proportional_lambda {ι : Type*} {l : Filter ι} {α : ℝ≥0}
    {A : E → F} {G : Z → E} {f₀ : E} {z₀ : Z} {y ε : ι → F} {lam : ι → ℝ} {zHat : ι → Z}
    {fHat : ι → E} {c : ℝ} (hA : BiLipschitzWith α α A) (hc : 0 ≤ c)
    (hlam : ∀ᶠ t in l, lam t = c * ‖ε t‖) (hy : ∀ᶠ t in l, y t = A f₀ + ε t)
    (hmin : ∀ᶠ t in l, IsMinOn (combinedObjective A G (y t) (lam t)) univ (zHat t, fHat t))
    (hε : Tendsto (fun t ↦ ‖ε t‖) l (nhds 0)) :
    Tendsto (fun t ↦ ‖fHat t - f₀‖) l (nhds 0) := by
  set C : ℝ := (α : ℝ) * (c * ‖G z₀ - f₀‖ + 2)
  have hup : Tendsto (fun t ↦ C * ‖ε t‖) l (nhds 0) := by
    simpa using hε.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hlam, hy, hmin] with t ht_lam ht_y ht_min
  exact unified_error_bound_proportional_lambda hA hc ht_lam ht_y ht_min

end CombinedObjective

/-! ### Section III: Generic Unified Optimization Problem and Exact Reductions -/

section GenericUnifiedFormulation

/-- Entrywise (Hadamard) product ${\bf w} \odot {\bf x}$ on `EuclideanSpace ℂ ι`. -/
def hadamardProd {ι : Type*} (w x : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (fun i ↦ w.ofLp i * x.ofLp i)

/-- Definitional unfolding of `hadamardProd`. -/
theorem hadamardProd_def {ι : Type*} (w x : EuclideanSpace ℂ ι) :
    hadamardProd w x = WithLp.toLp 2 (fun i ↦ w.ofLp i * x.ofLp i) :=
  by rfl

/-- Componentwise evaluation of `hadamardProd`. -/
@[simp, grind =]
theorem hadamardProd_ofLp_apply {ι : Type*} (w x : EuclideanSpace ℂ ι) (i : ι) :
    (hadamardProd w x).ofLp i = w.ofLp i * x.ofLp i :=
  by rfl

/-- Hadamard product with the zero weight vector yields zero. -/
@[simp, grind =]
theorem hadamardProd_zero_left {ι : Type*} (x : EuclideanSpace ℂ ι) :
    hadamardProd 0 x = 0 := by
  ext i
  simp

/-- Generic weighted non-linear optimization objective
$\|\mathcal{A}(\mathcal{B}({\bf x})) - {\bf y}\|_2^2 + \lambda^2 \|{\bf w} \odot {\bf x}\|_2^2$
on $\mathbb{C}^d$. -/
noncomputable def unifiedGenericObjective {d n m : ℕ}
    (A : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin m))
    (B : EuclideanSpace ℂ (Fin d) → EuclideanSpace ℂ (Fin n))
    (y : EuclideanSpace ℂ (Fin m)) (lam : ℝ)
    (w x : EuclideanSpace ℂ (Fin d)) : ℝ :=
  ‖A (B x) - y‖ ^ 2 + lam ^ 2 * ‖hadamardProd w x‖ ^ 2

/-- Definitional unfolding of `unifiedGenericObjective`. -/
theorem unifiedGenericObjective_def {d n m : ℕ}
    (A : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin m))
    (B : EuclideanSpace ℂ (Fin d) → EuclideanSpace ℂ (Fin n))
    (y : EuclideanSpace ℂ (Fin m)) (lam : ℝ)
    (w x : EuclideanSpace ℂ (Fin d)) :
    unifiedGenericObjective A B y lam w x =
      ‖A (B x) - y‖ ^ 2 + lam ^ 2 * ‖hadamardProd w x‖ ^ 2 :=
  by rfl

/-- Taking $d = n$, $\mathcal{B} = \mathrm{id}$, and $\lambda = 0$ in `unifiedGenericObjective`
recovers the conventional objective $\|\mathcal{A}({\bf f}) - {\bf y}\|_2^2$. -/
theorem unifiedGenericObjective_conventional {n m : ℕ}
    (A : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin m))
    (y : EuclideanSpace ℂ (Fin m)) (w f : EuclideanSpace ℂ (Fin n)) :
    unifiedGenericObjective A id y 0 w f = conventionalObjective A y f := by
  simp [unifiedGenericObjective]

/-- Equivalence of global minimizers between the conventional objective and
`unifiedGenericObjective` with $d = n$, $\mathcal{B} = \mathrm{id}$, and $\lambda = 0$. -/
theorem isMinOn_conventionalObjective_iff_unifiedGenericObjective {n m : ℕ}
    {A : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin m)}
    {y : EuclideanSpace ℂ (Fin m)} {w fHat : EuclideanSpace ℂ (Fin n)} :
    IsMinOn (conventionalObjective A y) univ fHat ↔
      IsMinOn (unifiedGenericObjective A id y 0 w) univ fHat := by
  simp only [isMinOn_univ_iff, unifiedGenericObjective_conventional]

/-- Taking $d = k$, $\mathcal{B} = \mathcal{G}$, and $\lambda = 0$ in `unifiedGenericObjective`
recovers the generative objective $\|\mathcal{A}(\mathcal{G}({\bf z})) - {\bf y}\|_2^2$. -/
@[simp, grind =]
theorem unifiedGenericObjective_generative {k n m : ℕ}
    (A : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin m))
    (G : EuclideanSpace ℂ (Fin k) → EuclideanSpace ℂ (Fin n))
    (y : EuclideanSpace ℂ (Fin m)) (w z : EuclideanSpace ℂ (Fin k)) :
    unifiedGenericObjective A G y 0 w z = generativeObjective A G y z := by
  simp [unifiedGenericObjective]

/-- Equivalence of global minimizers between the generative objective and
`unifiedGenericObjective` with $d = k$, $\mathcal{B} = \mathcal{G}$, and $\lambda = 0$. -/
theorem isMinOn_generativeObjective_iff_unifiedGenericObjective {k n m : ℕ}
    {A : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin m)}
    {G : EuclideanSpace ℂ (Fin k) → EuclideanSpace ℂ (Fin n)}
    {y : EuclideanSpace ℂ (Fin m)} {w zHat : EuclideanSpace ℂ (Fin k)} :
    IsMinOn (generativeObjective A G y) univ zHat ↔
      IsMinOn (unifiedGenericObjective A G y 0 w) univ zHat := by
  simp only [isMinOn_univ_iff, unifiedGenericObjective_generative]

/-- First block projection ${\bf x} \mapsto {\bf x}_1 \in \mathbb{C}^k$ from
$\mathbb{C}^{k + n}$ (`EuclideanSpace ℂ (Fin (k + n))`). -/
def fstBlock {k n : ℕ} (x : EuclideanSpace ℂ (Fin (k + n))) : EuclideanSpace ℂ (Fin k) :=
  WithLp.toLp 2 (fun i ↦ x.ofLp (Fin.castAdd n i))

/-- Second block projection ${\bf x} \mapsto {\bf x}_2 \in \mathbb{C}^n$ from
$\mathbb{C}^{k + n}$ (`EuclideanSpace ℂ (Fin (k + n))`). -/
def sndBlock {k n : ℕ} (x : EuclideanSpace ℂ (Fin (k + n))) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (fun j ↦ x.ofLp (Fin.natAdd k j))

/-- Block concatenation $({\bf x}_1, {\bf x}_2) \mapsto {\bf x} \in \mathbb{C}^{k + n}$ of
${\bf x}_1 \in \mathbb{C}^k$ and ${\bf x}_2 \in \mathbb{C}^n$. -/
def pairBlock {k n : ℕ} (x₁ : EuclideanSpace ℂ (Fin k)) (x₂ : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin (k + n)) :=
  WithLp.toLp 2 (Fin.addCases x₁.ofLp x₂.ofLp)

/-- Componentwise evaluation of `fstBlock`. -/
@[simp, grind =]
theorem fstBlock_ofLp_apply {k n : ℕ} (x : EuclideanSpace ℂ (Fin (k + n))) (i : Fin k) :
    (fstBlock x).ofLp i = x.ofLp (Fin.castAdd n i) :=
  by rfl

/-- Componentwise evaluation of `sndBlock`. -/
@[simp, grind =]
theorem sndBlock_ofLp_apply {k n : ℕ} (x : EuclideanSpace ℂ (Fin (k + n))) (j : Fin n) :
    (sndBlock x).ofLp j = x.ofLp (Fin.natAdd k j) :=
  by rfl

/-- Componentwise evaluation of `pairBlock` on the first block. -/
@[simp, grind =]
theorem pairBlock_ofLp_castAdd {k n : ℕ} (x₁ : EuclideanSpace ℂ (Fin k))
    (x₂ : EuclideanSpace ℂ (Fin n)) (i : Fin k) :
    (pairBlock x₁ x₂).ofLp (Fin.castAdd n i) = x₁.ofLp i := by
  simp [pairBlock]

/-- Componentwise evaluation of `pairBlock` on the second block. -/
@[simp, grind =]
theorem pairBlock_ofLp_natAdd {k n : ℕ} (x₁ : EuclideanSpace ℂ (Fin k))
    (x₂ : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    (pairBlock x₁ x₂).ofLp (Fin.natAdd k j) = x₂.ofLp j := by
  simp [pairBlock]

/-- Left block extraction from `pairBlock`. -/
@[simp, grind =]
theorem fstBlock_pairBlock {k n : ℕ} (x₁ : EuclideanSpace ℂ (Fin k))
    (x₂ : EuclideanSpace ℂ (Fin n)) :
    fstBlock (pairBlock x₁ x₂) = x₁ := by
  ext i
  simp

/-- Right block extraction from `pairBlock`. -/
@[simp, grind =]
theorem sndBlock_pairBlock {k n : ℕ} (x₁ : EuclideanSpace ℂ (Fin k))
    (x₂ : EuclideanSpace ℂ (Fin n)) :
    sndBlock (pairBlock x₁ x₂) = x₂ := by
  ext j
  simp

/-- Reassembling `(fstBlock x, sndBlock x)` via `pairBlock` recovers `x`. -/
@[simp, grind =]
theorem pairBlock_fstBlock_sndBlock {k n : ℕ} (x : EuclideanSpace ℂ (Fin (k + n))) :
    pairBlock (fstBlock x) (sndBlock x) = x := by
  ext t
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) t <;> simp

/-- Pythagorean decomposition of the squared Euclidean norm on `Fin (k + n)`. -/
theorem norm_sq_eq_fstBlock_add_sndBlock {k n : ℕ} (x : EuclideanSpace ℂ (Fin (k + n))) :
    ‖x‖ ^ 2 = ‖fstBlock x‖ ^ 2 + ‖sndBlock x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_add]
  simp

/-- Squared Euclidean norm of `pairBlock x₁ x₂`. -/
@[simp, grind =]
theorem norm_sq_pairBlock {k n : ℕ} (x₁ : EuclideanSpace ℂ (Fin k))
    (x₂ : EuclideanSpace ℂ (Fin n)) :
    ‖pairBlock x₁ x₂‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
  rw [norm_sq_eq_fstBlock_add_sndBlock, fstBlock_pairBlock, sndBlock_pairBlock]

/-- Block weight vector ${\bf w} \in \mathbb{C}^{k + n}$ defined by $w(t) = 0$ for $t \in [k]$
and $w(t) = 1$ for $t \in [k + n] \setminus [k]$. -/
def combinedWeight (k n : ℕ) : EuclideanSpace ℂ (Fin (k + n)) :=
  pairBlock 0 (WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℂ)))

/-- Evaluation of `combinedWeight k n` on the first $k$ coordinates gives $0$. -/
@[simp, grind =]
theorem combinedWeight_castAdd {k n : ℕ} (i : Fin k) :
    (combinedWeight k n).ofLp (Fin.castAdd n i) = 0 := by
  simp [combinedWeight]

/-- Evaluation of `combinedWeight k n` on the last $n$ coordinates gives $1$. -/
@[simp, grind =]
theorem combinedWeight_natAdd {k n : ℕ} (j : Fin n) :
    (combinedWeight k n).ofLp (Fin.natAdd k j) = 1 := by
  simp [combinedWeight]

/-- All-ones weight vector ${\bf 1} \in \mathbb{C}^d$ used for Tikhonov regularization. -/
def allOnesWeight (d : ℕ) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℂ))

/-- Componentwise evaluation of `allOnesWeight`. -/
@[simp, grind =]
theorem allOnesWeight_ofLp_apply {d : ℕ} (i : Fin d) :
    (allOnesWeight d).ofLp i = 1 :=
  by rfl

/-- Hadamard product with `allOnesWeight d` is the identity map. -/
@[simp, grind =]
theorem hadamardProd_allOnesWeight {d : ℕ} (x : EuclideanSpace ℂ (Fin d)) :
    hadamardProd (allOnesWeight d) x = x := by
  ext i
  simp

/-- For the block weight vector `combinedWeight k n`, the squared Euclidean norm of the Hadamard
product $\|{\bf w} \odot {\bf x}\|_2^2$ equals the squared Euclidean norm $\|{\bf x}_2\|_2^2$ of
the second block `sndBlock x`. -/
@[simp, grind =]
theorem norm_sq_hadamardProd_combinedWeight {k n : ℕ}
    (x : EuclideanSpace ℂ (Fin (k + n))) :
    ‖hadamardProd (combinedWeight k n) x‖ ^ 2 = ‖sndBlock x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_add]
  simp

/-- Combined operator $\mathcal{B} : \mathbb{C}^{k + n} \to \mathbb{C}^n$ given by
$\mathcal{B}({\bf x}_1, {\bf x}_2) = \mathcal{G}({\bf x}_1) + {\bf x}_2$. -/
def combinedOperatorB {k n : ℕ}
    (G : EuclideanSpace ℂ (Fin k) → EuclideanSpace ℂ (Fin n))
    (x : EuclideanSpace ℂ (Fin (k + n))) : EuclideanSpace ℂ (Fin n) :=
  G (fstBlock x) + sndBlock x

/-- Definitional unfolding of `combinedOperatorB`. -/
theorem combinedOperatorB_def {k n : ℕ}
    (G : EuclideanSpace ℂ (Fin k) → EuclideanSpace ℂ (Fin n))
    (x : EuclideanSpace ℂ (Fin (k + n))) :
    combinedOperatorB G x = G (fstBlock x) + sndBlock x :=
  by rfl

/-- Evaluation of `combinedOperatorB` on `pairBlock x₁ x₂`. -/
@[simp, grind =]
theorem combinedOperatorB_pairBlock {k n : ℕ}
    (G : EuclideanSpace ℂ (Fin k) → EuclideanSpace ℂ (Fin n))
    (x₁ : EuclideanSpace ℂ (Fin k)) (x₂ : EuclideanSpace ℂ (Fin n)) :
    combinedOperatorB G (pairBlock x₁ x₂) = G x₁ + x₂ := by
  simp [combinedOperatorB]

/-- Equivalence between pairs $({\bf z}, {\bf f}) \in \mathbb{C}^k \times \mathbb{C}^n$ and
combined optimization variables ${\bf x} = ({\bf x}_1, {\bf x}_2) \in \mathbb{C}^{k + n}$ given
by ${\bf x}_1 = {\bf z}$ and ${\bf x}_2 = {\bf f} - \mathcal{G}({\bf z})$, with inverse
$({\bf x}_1, \mathcal{G}({\bf x}_1) + {\bf x}_2)$. -/
def combinedVarEquiv {k n : ℕ}
    (G : EuclideanSpace ℂ (Fin k) → EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin n) ≃
      EuclideanSpace ℂ (Fin (k + n)) where
  toFun zf := pairBlock zf.1 (zf.2 - G zf.1)
  invFun x := (fstBlock x, combinedOperatorB G x)
  left_inv := fun ⟨z, f⟩ ↦ by simp [combinedOperatorB]
  right_inv x := by
    simp [combinedOperatorB, add_sub_cancel_left]

/-- Forward evaluation of `combinedVarEquiv`. -/
@[simp, grind =]
theorem combinedVarEquiv_apply {k n : ℕ}
    (G : EuclideanSpace ℂ (Fin k) → EuclideanSpace ℂ (Fin n))
    (z : EuclideanSpace ℂ (Fin k)) (f : EuclideanSpace ℂ (Fin n)) :
    combinedVarEquiv G (z, f) = pairBlock z (f - G z) :=
  by rfl

/-- Inverse evaluation of `combinedVarEquiv`. -/
@[simp, grind =]
theorem combinedVarEquiv_symm_apply {k n : ℕ}
    (G : EuclideanSpace ℂ (Fin k) → EuclideanSpace ℂ (Fin n))
    (x : EuclideanSpace ℂ (Fin (k + n))) :
    (combinedVarEquiv G).symm x = (fstBlock x, combinedOperatorB G x) :=
  by rfl

/-- Applying `combinedOperatorB G` to `combinedVarEquiv G (z, f)` recovers the signal `f`. -/
theorem combinedOperatorB_combinedVarEquiv {k n : ℕ}
    (G : EuclideanSpace ℂ (Fin k) → EuclideanSpace ℂ (Fin n))
    (z : EuclideanSpace ℂ (Fin k)) (f : EuclideanSpace ℂ (Fin n)) :
    combinedOperatorB G (combinedVarEquiv G (z, f)) = f := by
  simp

/-- With $d = k + n$, $\mathcal{B}({\bf x}_1, {\bf x}_2) = \mathcal{G}({\bf x}_1) + {\bf x}_2$,
weight vector `combinedWeight k n`, and ${\bf x} = ({\bf z}, {\bf f} - \mathcal{G}({\bf z}))$, the
generic unified objective equals the combined variational objective
`combinedObjective A G y lam (z, f)`. -/
theorem unifiedGenericObjective_combined {k n m : ℕ}
    (A : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin m))
    (G : EuclideanSpace ℂ (Fin k) → EuclideanSpace ℂ (Fin n))
    (y : EuclideanSpace ℂ (Fin m)) (lam : ℝ)
    (z : EuclideanSpace ℂ (Fin k)) (f : EuclideanSpace ℂ (Fin n)) :
    unifiedGenericObjective A (combinedOperatorB G) y lam (combinedWeight k n)
        (combinedVarEquiv G (z, f)) =
      combinedObjective A G y lam (z, f) := by
  simp [unifiedGenericObjective, combinedObjective, norm_sub_rev]

/-- Equivalence of global minimizers between the combined variational objective and its generic
non-linear optimization representation on $\mathbb{C}^{k + n}$. -/
theorem isMinOn_combinedObjective_iff_unifiedGenericObjective {k n m : ℕ}
    {A : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin m)}
    {G : EuclideanSpace ℂ (Fin k) → EuclideanSpace ℂ (Fin n)}
    {y : EuclideanSpace ℂ (Fin m)} {lam : ℝ}
    {zHat : EuclideanSpace ℂ (Fin k)} {fHat : EuclideanSpace ℂ (Fin n)} :
    IsMinOn (combinedObjective A G y lam) univ (zHat, fHat) ↔
      IsMinOn (unifiedGenericObjective A (combinedOperatorB G) y lam (combinedWeight k n))
        univ (combinedVarEquiv G (zHat, fHat)) := by
  simp only [isMinOn_univ_iff]
  constructor
  · intro h x
    obtain ⟨⟨z, f⟩, rfl⟩ := (combinedVarEquiv G).surjective x
    simpa only [unifiedGenericObjective_combined] using h (z, f)
  · intro h ⟨z, f⟩
    simpa only [unifiedGenericObjective_combined] using h (combinedVarEquiv G (z, f))

/-- Setting ${\bf w} = {\bf 1}$ in `unifiedGenericObjective` introduces standard Tikhonov
regularization $\lambda^2 \|{\bf x}\|_2^2$. -/
theorem unifiedGenericObjective_allOnes {d n m : ℕ}
    (A : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin m))
    (B : EuclideanSpace ℂ (Fin d) → EuclideanSpace ℂ (Fin n))
    (y : EuclideanSpace ℂ (Fin m)) (lam : ℝ) (x : EuclideanSpace ℂ (Fin d)) :
    unifiedGenericObjective A B y lam (allOnesWeight d) x =
      ‖A (B x) - y‖ ^ 2 + lam ^ 2 * ‖x‖ ^ 2 := by
  simp [unifiedGenericObjective]

/-- For the combined formulation with ${\bf w} = {\bf 1}$, evaluating at
${\bf x} = ({\bf z}, {\bf f} - \mathcal{G}({\bf z}))$ adds an additional Tikhonov regularization
term $\lambda^2 \|{\bf z}\|_2^2$ on the latent variable ${\bf z}$ to `combinedObjective`. -/
theorem unifiedGenericObjective_combined_allOnes {k n m : ℕ}
    (A : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin m))
    (G : EuclideanSpace ℂ (Fin k) → EuclideanSpace ℂ (Fin n))
    (y : EuclideanSpace ℂ (Fin m)) (lam : ℝ)
    (z : EuclideanSpace ℂ (Fin k)) (f : EuclideanSpace ℂ (Fin n)) :
    unifiedGenericObjective A (combinedOperatorB G) y lam (allOnesWeight (k + n))
        (combinedVarEquiv G (z, f)) =
      combinedObjective A G y lam (z, f) + lam ^ 2 * ‖z‖ ^ 2 := by
  rw [unifiedGenericObjective_allOnes, combinedOperatorB_combinedVarEquiv,
    combinedVarEquiv_apply, norm_sq_pairBlock, norm_sub_rev f (G z), combinedObjective_apply]
  ring

end GenericUnifiedFormulation

end Papers.arxiv_2502_01338
