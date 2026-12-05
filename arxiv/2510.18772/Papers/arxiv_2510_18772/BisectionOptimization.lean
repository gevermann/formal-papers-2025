module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miha Rot, Žiga Vaupotič, Andrej
   Kolar-Požun, Gregor Kosec, "Adaptive hyperviscosity stabilisation for the RBF-FD method in
   solving advection-dominated transport equations", arXiv:2510.18772,
   https://arxiv.org/abs/2510.18772, DOI: https://doi.org/10.1016/j.jcp.2026.114828. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18772.SpectralStability

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone

/-!
# Optimal Hyperviscosity Parameter, Affine Matrix Pencils, and Log-Scale Bisection

Formalization of the minimal stabilising hyperviscosity parameter $c_{\mathrm{opt}}$, affine
matrix-pencil $c$-decompositions, and the logarithmic-scale bisection method
(`stabilisationBisection`) from Subsection 3.1.3 (`\label{section:c}`, lines 350–387) and
Algorithm 1 (`\label{alg:bisection}`) of Miha Rot, Žiga Vaupotič, Andrej Kolar-Požun, and Gregor
Kosec, *Adaptive hyperviscosity stabilisation for the RBF-FD method in solving advection-dominated
transport equations* (`arXiv:2510.18772`):

1. **Optimal hyperviscosity parameter $c_{\mathrm{opt}}$ (`\label{eq:set_gamma}`)**:
   `stableHyperviscositySet`, `optimalHyperviscosityC`, closedness from
   `continuous_matrixSpectralRadius`, attainment of the minimum (`isLeast_optimalHyperviscosityC`),
   and critical unit-spectral-radius boundary attainment
   (`matrixSpectralRadius_optimalHyperviscosityC_eq_one`).
2. **Affine $c$-decomposition of evolution and implicit-Euler pencil matrices**:
   `affineHyperviscosityMatrix` ($S + \gamma(c) H$), continuity in $c$, compatibility with linear
   one-step schemes (`oneStepPolyEvolution 1`, `explicitRKPolyEvolution 1`), and continuity of the
   implicit Euler evolution matrix wherever nonsingular.
3. **Log-scale bisection (`\label{alg:bisection}`)**: geometric-mean midpoint `logMidpoint`,
   single-step update `stabilisationBisectionStep`, $k$-step iterate `stabilisationBisectionIter`
   with exact $2^{-k}$ log-width halving and loop-invariant preservation, terminating algorithm
   `stabilisationBisection`, output stability, critical-root bracketing with multiplicative error
   $[1, e^\Delta]$, global optimality bound $[c_{\mathrm{opt}}, e^\Delta c_{\mathrm{opt}}]$ under
   stability persistence, and $\sim 1\%$ accuracy at $\Delta = 10^{-2}$.
4. **End-to-end $2 \times 2$ skew-advection + hyperviscosity witness**: explicit $2 \times 2$
   forward Euler biharmonic system with exact spectral radius $\sqrt{(1 - c/2)^2 + 1/4}$ and
   $c_{\mathrm{opt}} = 2 - \sqrt{3}$ jointly instantiating all theorems.

## Main declarations

- `Papers.«arxiv-2510.18772».stableHyperviscositySet`,
  `Papers.«arxiv-2510.18772».optimalHyperviscosityC`,
  `Papers.«arxiv-2510.18772».isClosed_stableHyperviscositySet`,
  `Papers.«arxiv-2510.18772».isLeast_optimalHyperviscosityC`,
  `Papers.«arxiv-2510.18772».matrixSpectralRadius_optimalHyperviscosityC_eq_one`.
- `Papers.«arxiv-2510.18772».affineHyperviscosityMatrix`,
  `Papers.«arxiv-2510.18772».continuous_affineHyperviscosityMatrix`,
  `Papers.«arxiv-2510.18772».explicitRKPolyEvolution_one_eq_affineHyperviscosityMatrix`,
  `Papers.«arxiv-2510.18772».one_sub_smul_stabilisedDiffMatrix_eq_affineHyperviscosityMatrix`,
  `Papers.«arxiv-2510.18772».continuousAt_implicitEulerEvolution_hyperviscosityGamma`,
  `Papers.«arxiv-2510.18772».continuousOn_implicitEulerEvolution_hyperviscosityGamma`,
  `Papers.«arxiv-2510.18772».continuousOn_implicitEulerEvolution_hyperviscosityGamma_Ici`.
- `Papers.«arxiv-2510.18772».logMidpoint`, `Papers.«arxiv-2510.18772».stabilisationBisectionStep`,
  `Papers.«arxiv-2510.18772».stabilisationBisectionIter`,
  `Papers.«arxiv-2510.18772».stabilisationBisectionBracket`,
  `Papers.«arxiv-2510.18772».stabilisationBisection`,
  `Papers.«arxiv-2510.18772».stabilisationBisection_unfold`,
  `Papers.«arxiv-2510.18772».log_sub_stabilisationBisectionIter`,
  `Papers.«arxiv-2510.18772».exists_root_and_rel_error_stabilisationBisection`,
  `Papers.«arxiv-2510.18772».optimalHyperviscosityC_le_stabilisationBisection`,
  `Papers.«arxiv-2510.18772».exp_one_div_hundred_sub_one_lt`.
- `Papers.«arxiv-2510.18772».rotDilationMatrix2`,
  `Papers.«arxiv-2510.18772».skewAdvectionEulerEvolution`,
  `Papers.«arxiv-2510.18772».skewAdvectionEuler_witness`.

## Source correspondence

- `adaptiveHyperviscosity.tex` (`arXiv:2510.18772`), Subsection
  `\label{section:c}` and Algorithm `\label{alg:bisection}` (lines 350–387):
  - `\label{eq:set_gamma}` (lines 352–356): `stableHyperviscositySet`, `optimalHyperviscosityC`,
    `isClosed_stableHyperviscositySet`, `isLeast_optimalHyperviscosityC`,
    `matrixSpectralRadius_optimalHyperviscosityC_eq_one`.
  - Matrix pencil footnote (line 361): `affineHyperviscosityMatrix`,
    `continuous_affineHyperviscosityMatrix`,
    `oneStepPolyEvolution_one_eq_affineHyperviscosityMatrix`,
    `explicitRKPolyEvolution_one_eq_affineHyperviscosityMatrix`,
    `one_sub_smul_stabilisedDiffMatrix_eq_affineHyperviscosityMatrix`,
    `continuousAt_implicitEulerEvolution_hyperviscosityGamma`,
    `continuousOn_implicitEulerEvolution_hyperviscosityGamma`,
    `continuousOn_implicitEulerEvolution_hyperviscosityGamma_Ici`.
  - `\label{alg:bisection}`, `\label{alg:evoMatrix}`, `\label{alg:stability_crit}` (lines 359–386):
    `logMidpoint`, `stabilisationBisectionStep`, `stabilisationBisectionIter`,
    `stabilisationBisectionBracket`, `stabilisationBisection`, `stabilisationBisection_unfold`,
    `log_sub_stabilisationBisectionIter`, `stabilisationBisectionIter_invariant`,
    `matrixSpectralRadius_stabilisationBisection_le_one`,
    `exists_root_and_rel_error_stabilisationBisection`,
    `optimalHyperviscosityC_le_stabilisationBisection`, `exp_one_div_hundred_sub_one_lt`,
    `skewAdvectionEulerEvolution`, `skewAdvectionEuler_witness`.
-/

public section

namespace Papers.arxiv_2510_18772

open scoped Matrix Topology

/-! ### 1. Optimal Hyperviscosity Parameter $c_{\mathrm{opt}}$ -/

section OptimalParameter
variable {ν : Type*} [Fintype ν]

/-- Admissible nonnegative hyperviscosity scaling parameters producing a spectrally stable evolution
matrix: $\{c \ge 0 \mid \rho(G(c)) \le 1\}$. -/
def stableHyperviscositySet (G : ℝ → Matrix ν ν ℝ) : Set ℝ :=
  {c : ℝ | 0 ≤ c ∧ matrixSpectralRadius (G c) ≤ 1}

theorem stableHyperviscositySet_def (G : ℝ → Matrix ν ν ℝ) :
    stableHyperviscositySet G = {c : ℝ | 0 ≤ c ∧ matrixSpectralRadius (G c) ≤ 1} := by rfl

@[simp, grind =] theorem mem_stableHyperviscositySet_iff {G : ℝ → Matrix ν ν ℝ} {c : ℝ} :
    c ∈ stableHyperviscositySet G ↔ 0 ≤ c ∧ matrixSpectralRadius (G c) ≤ 1 := by rfl

/-- `stableHyperviscositySet G` is bounded below by $0$. -/
theorem bddBelow_stableHyperviscositySet (G : ℝ → Matrix ν ν ℝ) :
    BddBelow (stableHyperviscositySet G) := ⟨0, fun _ hc ↦ hc.1⟩

/-- Optimal hyperviscosity parameter $c_{\mathrm{opt}} = \inf \{c \ge 0 \mid \rho(G(c)) \le 1\}$. -/
noncomputable def optimalHyperviscosityC (G : ℝ → Matrix ν ν ℝ) : ℝ :=
  sInf (stableHyperviscositySet G)

theorem optimalHyperviscosityC_def (G : ℝ → Matrix ν ν ℝ) :
    optimalHyperviscosityC G = sInf (stableHyperviscositySet G) := by rfl

/-- `optimalHyperviscosityC G` is nonnegative for every matrix family `G`. -/
theorem optimalHyperviscosityC_nonneg (G : ℝ → Matrix ν ν ℝ) : 0 ≤ optimalHyperviscosityC G :=
  Real.sInf_nonneg fun _ hc ↦ hc.1

/-- **Closedness of `stableHyperviscositySet`**: when `G : ℝ → Matrix ν ν ℝ` is continuous on
$[0, \infty)$, `stableHyperviscositySet G` is closed in $\mathbb{R}$. -/
theorem isClosed_stableHyperviscositySet {G : ℝ → Matrix ν ν ℝ}
    (hG : ContinuousOn G (Set.Ici 0)) : IsClosed (stableHyperviscositySet G) := by
  rw [stableHyperviscositySet_def]
  exact (continuous_matrixSpectralRadius.comp_continuousOn hG).preimage_isClosed_of_isClosed
    isClosed_Ici isClosed_Iic

/-- **Existence and attainment of the minimum $c_{\mathrm{opt}}$**: if `G` is continuous on
$[0, \infty)$ and admits $c_{\mathrm{hi}} \ge 0$ with $\rho(G(c_{\mathrm{hi}})) \le 1$, then
`optimalHyperviscosityC G` is the least element of `stableHyperviscositySet G`. -/
theorem isLeast_optimalHyperviscosityC {G : ℝ → Matrix ν ν ℝ} (hG : ContinuousOn G (Set.Ici 0))
    (hstab : ∃ c_hi ≥ 0, matrixSpectralRadius (G c_hi) ≤ 1) :
    IsLeast (stableHyperviscositySet G) (optimalHyperviscosityC G) := by
  obtain ⟨c_hi, hc0, hc1⟩ := hstab
  have hbdd := bddBelow_stableHyperviscositySet G
  rw [optimalHyperviscosityC_def]
  exact ⟨(isClosed_stableHyperviscositySet hG).csInf_mem ⟨c_hi, hc0, hc1⟩ hbdd,
    fun _ hc ↦ csInf_le hbdd hc⟩

/-- Stability at `optimalHyperviscosityC G` when `G` is continuous on $[0, \infty)$ and
stabilisable. -/
theorem matrixSpectralRadius_optimalHyperviscosityC_le_one {G : ℝ → Matrix ν ν ℝ}
    (hG : ContinuousOn G (Set.Ici 0)) (hstab : ∃ c_hi ≥ 0, matrixSpectralRadius (G c_hi) ≤ 1) :
    matrixSpectralRadius (G (optimalHyperviscosityC G)) ≤ 1 :=
  (isLeast_optimalHyperviscosityC hG hstab).1.2

/-- Minimality of `optimalHyperviscosityC G` among all nonnegative stabilising parameters. -/
theorem optimalHyperviscosityC_le {G : ℝ → Matrix ν ν ℝ} {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : matrixSpectralRadius (G c) ≤ 1) : optimalHyperviscosityC G ≤ c :=
  csInf_le (bddBelow_stableHyperviscositySet G) ⟨hc0, hc1⟩

/-- **Critical spectral-radius boundary theorem**: if `G` is continuous on $[0, \infty)$, unstable
at $c = 0$ ($1 < \rho(G(0))$), and stabilisable for some $c_{\mathrm{hi}} \ge 0$, then
$0 < c_{\mathrm{opt}}$ and $\rho(G(c_{\mathrm{opt}})) = 1$. -/
theorem matrixSpectralRadius_optimalHyperviscosityC_eq_one {G : ℝ → Matrix ν ν ℝ}
    (hG : ContinuousOn G (Set.Ici 0)) (hstab : ∃ c_hi ≥ 0, matrixSpectralRadius (G c_hi) ≤ 1)
    (h0 : 1 < matrixSpectralRadius (G 0)) :
    0 < optimalHyperviscosityC G ∧ matrixSpectralRadius (G (optimalHyperviscosityC G)) = 1 := by
  set c_opt := optimalHyperviscosityC G
  obtain ⟨⟨hc_nonneg, hc_le⟩, hc_min⟩ := isLeast_optimalHyperviscosityC hG hstab
  have hc_pos : 0 < c_opt := lt_of_le_of_ne hc_nonneg fun heq ↦ h0.not_ge (heq ▸ hc_le)
  refine ⟨hc_pos, le_antisymm hc_le (not_lt.mp fun hlt ↦ ?_)⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
    (((continuous_matrixSpectralRadius.comp_continuousOn hG).continuousAt
      (Ici_mem_nhds hc_pos)).eventually (gt_mem_nhds hlt))
  let δ : ℝ := min (c_opt / 2) (ε / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hc_pos) (half_pos hε)
  have hc'_nonneg : 0 ≤ c_opt - δ := by linarith [min_le_left (c_opt / 2) (ε / 2)]
  have hc'_dist : dist (c_opt - δ) c_opt < ε := by
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos]
    linarith [min_le_right (c_opt / 2) (ε / 2)]
  exact (hc_min ⟨hc'_nonneg, (hball hc'_dist).le⟩).not_gt (by linarith)

/-- Bracketed critical-root attainment on $[c_{\mathrm{lo}}, c_{\mathrm{hi}}]$: if `G` is
continuous on $[c_{\mathrm{lo}}, c_{\mathrm{hi}}]$, $c_{\mathrm{lo}} \le c_{\mathrm{hi}}$,
$1 < \rho(G(c_{\mathrm{lo}}))$, and $\rho(G(c_{\mathrm{hi}})) \le 1$, then there exists
$c_\star \in (c_{\mathrm{lo}}, c_{\mathrm{hi}}]$ with $\rho(G(c_\star)) = 1$. -/
theorem exists_mem_Ioc_matrixSpectralRadius_eq_one {G : ℝ → Matrix ν ν ℝ} {c_lo c_hi : ℝ}
    (hG : ContinuousOn G (Set.Icc c_lo c_hi)) (hle : c_lo ≤ c_hi)
    (hlo : 1 < matrixSpectralRadius (G c_lo)) (hhi : matrixSpectralRadius (G c_hi) ≤ 1) :
    ∃ c_star ∈ Set.Ioc c_lo c_hi, matrixSpectralRadius (G c_star) = 1 := by
  obtain ⟨c_star, ⟨hlo_le, hle_hi⟩, hval⟩ := intermediate_value_Icc' hle
    (continuous_matrixSpectralRadius.comp_continuousOn hG) ⟨hhi, hlo.le⟩
  exact ⟨c_star, ⟨lt_of_le_of_ne hlo_le fun heq ↦ hlo.ne' (heq ▸ hval), hle_hi⟩, hval⟩

end OptimalParameter

/-! ### 2. Affine $c$-Decomposition of Evolution and Implicit-Euler Pencil Matrices -/

section AffineMatrixPencil

/-- Affine matrix pencil $G(c) = S + \gamma(c) H = S + (c h^{2\alpha}) H$ avoiding full matrix
reassembly when varying the hyperviscosity scaling parameter $c$. -/
def affineHyperviscosityMatrix {ν : Type*} (S H : Matrix ν ν ℝ) (h : ℝ) (α : ℕ) (c : ℝ) :
    Matrix ν ν ℝ := S + hyperviscosityGamma α c h • H

theorem affineHyperviscosityMatrix_def {ν : Type*} (S H : Matrix ν ν ℝ) (h : ℝ) (α : ℕ) (c : ℝ) :
    affineHyperviscosityMatrix S H h α c = S + hyperviscosityGamma α c h • H := by rfl

@[simp, grind =] theorem affineHyperviscosityMatrix_apply {ν : Type*} (S H : Matrix ν ν ℝ)
    (h : ℝ) (α : ℕ) (c : ℝ) (i j : ν) :
    affineHyperviscosityMatrix S H h α c i j = S i j + hyperviscosityGamma α c h * H i j := by rfl

@[simp, grind =] theorem affineHyperviscosityMatrix_zero {ν : Type*} (S H : Matrix ν ν ℝ)
    (h : ℝ) (α : ℕ) : affineHyperviscosityMatrix S H h α 0 = S := by
  simp [affineHyperviscosityMatrix_def]

/-- Explicit linear-in-$c$ form $S + c \cdot (h^{2\alpha} H)$. -/
theorem affineHyperviscosityMatrix_eq_add_smul_c {ν : Type*} (S H : Matrix ν ν ℝ) (h : ℝ)
    (α : ℕ) (c : ℝ) :
    affineHyperviscosityMatrix S H h α c = S + c • (h ^ (2 * α) • H) := by
  rw [affineHyperviscosityMatrix_def, hyperviscosityGamma_def, smul_smul]

/-- Continuity of `c ↦ affineHyperviscosityMatrix S H h α c`. -/
@[fun_prop] theorem continuous_affineHyperviscosityMatrix {ν : Type*} (S H : Matrix ν ν ℝ)
    (h : ℝ) (α : ℕ) : Continuous (affineHyperviscosityMatrix S H h α) := by
  rw [funext (affineHyperviscosityMatrix_def S H h α)]
  exact continuous_const.add ((continuous_hyperviscosityGamma_left α h).smul continuous_const)

/-- The implicit-Euler system pencil $I - \Delta t \, \hat{D}_h(\gamma(c))$ decomposes as
$(I + \Delta t \, D_h) + \gamma(c) (-\Delta t (-1)^{\alpha+1} D_h^{\mathrm{hip}})$. -/
theorem one_sub_smul_stabilisedDiffMatrix_eq_affineHyperviscosityMatrix {ν : Type*}
    [DecidableEq ν] (Δt h : ℝ) (α : ℕ) (D_h D_hip : Matrix ν ν ℝ) (c : ℝ) :
    1 - Δt • stabilisedDiffMatrix α (hyperviscosityGamma α c h) D_h D_hip =
      affineHyperviscosityMatrix (1 + Δt • D_h)
        ((-Δt * hyperviscositySign α) • D_hip) h α c := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, stabilisedDiffMatrix_apply,
    affineHyperviscosityMatrix_apply, hyperviscositySign_def, smul_eq_mul]; ring

section FinitePencilCompatibility
variable {ν : Type*} [Fintype ν] [DecidableEq ν]

/-- Compatibility of `oneStepPolyEvolution 1` with `affineHyperviscosityMatrix`. -/
theorem oneStepPolyEvolution_one_eq_affineHyperviscosityMatrix (ξ : ℕ → ℝ) (Δt h : ℝ) (α : ℕ)
    (D_h D_hip : Matrix ν ν ℝ) (c : ℝ) :
    oneStepPolyEvolution 1 ξ Δt
        (stabilisedDiffMatrix α (hyperviscosityGamma α c h) D_h D_hip) =
      affineHyperviscosityMatrix (ξ 0 • 1 - (ξ 1 * Δt) • D_h)
        ((ξ 1 * Δt * hyperviscositySign α) • D_hip) h α c := by
  ext i j
  simp only [oneStepPolyEvolution_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, pow_zero, pow_one, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    stabilisedDiffMatrix_apply, affineHyperviscosityMatrix_apply, hyperviscositySign_def,
    smul_eq_mul]; ring

/-- Forward Euler (`explicitRKPolyEvolution 1`) decomposes as
$(I - \Delta t \, D_h) + \gamma(c) (\Delta t (-1)^{\alpha+1} D_h^{\mathrm{hip}})$. -/
theorem explicitRKPolyEvolution_one_eq_affineHyperviscosityMatrix (Δt h : ℝ) (α : ℕ)
    (D_h D_hip : Matrix ν ν ℝ) (c : ℝ) :
    explicitRKPolyEvolution 1 Δt
        (stabilisedDiffMatrix α (hyperviscosityGamma α c h) D_h D_hip) =
      affineHyperviscosityMatrix (1 - Δt • D_h)
        ((Δt * hyperviscositySign α) • D_hip) h α c := by
  rw [explicitRKPolyEvolution_one_stage]; ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, stabilisedDiffMatrix_apply,
    affineHyperviscosityMatrix_apply, hyperviscositySign_def, smul_eq_mul]; ring

private lemma continuous_matrix_det : Continuous fun M : Matrix ν ν ℝ ↦ M.det := by
  rw [funext Matrix.det_apply]
  refine continuous_finsetSum _ fun σ _ ↦ Continuous.const_smul ?_ (Equiv.Perm.sign σ)
  exact continuous_finsetProd _ fun i _ ↦
    show Continuous fun M : Matrix ν ν ℝ ↦ M (σ i) i from
      (continuous_apply i).comp (continuous_apply (σ i))

private lemma continuousAt_matrix_inv {M₀ : Matrix ν ν ℝ} (hM₀ : IsUnit M₀) :
    ContinuousAt (fun M : Matrix ν ν ℝ ↦ M⁻¹) M₀ := by
  have hdet_ne : M₀.det ≠ 0 := isUnit_iff_ne_zero.mp (M₀.isUnit_iff_isUnit_det.mp hM₀)
  have hadj : Continuous fun M : Matrix ν ν ℝ ↦ M.adjugate := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    rw [funext fun M ↦ Matrix.adjugate_apply M i j]
    refine continuous_matrix_det.comp (continuous_pi fun r ↦ continuous_pi fun s ↦ ?_)
    by_cases hrj : r = j
    · subst hrj; simpa only [Matrix.updateRow_self] using continuous_const
    · simpa only [Matrix.updateRow_ne hrj] using
        (show Continuous fun M : Matrix ν ν ℝ ↦ M r s from
          (continuous_apply s).comp (continuous_apply r))
  rw [show (fun M : Matrix ν ν ℝ ↦ M⁻¹) = fun M ↦ (M.det)⁻¹ • M.adjugate by
    ext M i j; rw [Matrix.inv_def, Ring.inverse_eq_inv]]
  exact ((continuous_matrix_det.continuousAt).inv₀ hdet_ne).smul hadj.continuousAt

/-- **Continuity of the stabilised implicit Euler evolution matrix in $c$** at any parameter $c$
where $I - \Delta t \, \hat{D}_h(\gamma(c))$ is nonsingular. -/
theorem continuousAt_implicitEulerEvolution_hyperviscosityGamma (Δt h : ℝ) (α : ℕ)
    (D_h D_hip : Matrix ν ν ℝ) {c : ℝ}
    (hu : IsUnit (1 - Δt • stabilisedDiffMatrix α (hyperviscosityGamma α c h) D_h D_hip)) :
    ContinuousAt (fun c' ↦ implicitEulerEvolution Δt
      (stabilisedDiffMatrix α (hyperviscosityGamma α c' h) D_h D_hip)) c := by
  have hpencil : (fun c' ↦ implicitEulerEvolution Δt
        (stabilisedDiffMatrix α (hyperviscosityGamma α c' h) D_h D_hip)) =
      (fun M : Matrix ν ν ℝ ↦ M⁻¹) ∘
        affineHyperviscosityMatrix (1 + Δt • D_h) ((-Δt * hyperviscositySign α) • D_hip) h α := by
    ext c' i j; rw [implicitEulerEvolution_def, Function.comp_apply,
      one_sub_smul_stabilisedDiffMatrix_eq_affineHyperviscosityMatrix]
  have hu' : IsUnit (affineHyperviscosityMatrix (1 + Δt • D_h)
      ((-Δt * hyperviscositySign α) • D_hip) h α c) := by
    rwa [← one_sub_smul_stabilisedDiffMatrix_eq_affineHyperviscosityMatrix]
  rw [hpencil]
  exact (continuousAt_matrix_inv hu').comp
    (continuous_affineHyperviscosityMatrix _ _ h α).continuousAt

/-- Continuity of `c ↦ implicitEulerEvolution Δt (stabilisedDiffMatrix ...)` on any parameter
subset `s : Set ℝ` where the implicit-Euler pencil $I - \Delta t \, \hat{D}_h(\gamma(c))$ is
nonsingular. -/
theorem continuousOn_implicitEulerEvolution_hyperviscosityGamma (Δt h : ℝ) (α : ℕ)
    (D_h D_hip : Matrix ν ν ℝ) (s : Set ℝ)
    (hu : ∀ c ∈ s,
      IsUnit (1 - Δt • stabilisedDiffMatrix α (hyperviscosityGamma α c h) D_h D_hip)) :
    ContinuousOn (fun c ↦ implicitEulerEvolution Δt
      (stabilisedDiffMatrix α (hyperviscosityGamma α c h) D_h D_hip)) s :=
  fun c hc ↦ (continuousAt_implicitEulerEvolution_hyperviscosityGamma Δt h α D_h D_hip
    (hu c hc)).continuousWithinAt

/-- Continuity of `c ↦ implicitEulerEvolution Δt (stabilisedDiffMatrix ...)` on $[0, \infty)$
whenever the implicit-Euler pencil is nonsingular for all nonnegative $c \ge 0$. -/
theorem continuousOn_implicitEulerEvolution_hyperviscosityGamma_Ici (Δt h : ℝ) (α : ℕ)
    (D_h D_hip : Matrix ν ν ℝ)
    (hu : ∀ c ≥ 0,
      IsUnit (1 - Δt • stabilisedDiffMatrix α (hyperviscosityGamma α c h) D_h D_hip)) :
    ContinuousOn (fun c ↦ implicitEulerEvolution Δt
      (stabilisedDiffMatrix α (hyperviscosityGamma α c h) D_h D_hip)) (Set.Ici 0) :=
  continuousOn_implicitEulerEvolution_hyperviscosityGamma Δt h α D_h D_hip (Set.Ici 0) hu

end FinitePencilCompatibility
end AffineMatrixPencil

/-! ### 3. Logarithmic-Scale Bisection Algorithm (`stabilisationBisection`) -/

section LogBisection

/-- Logarithmic-scale midpoint $\exp((\ln c_{\mathrm{lo}} + \ln c_{\mathrm{hi}}) / 2)$. -/
noncomputable def logMidpoint (c_lo c_hi : ℝ) : ℝ :=
  Real.exp ((Real.log c_lo + Real.log c_hi) / 2)

theorem logMidpoint_def (c_lo c_hi : ℝ) :
    logMidpoint c_lo c_hi = Real.exp ((Real.log c_lo + Real.log c_hi) / 2) := by rfl

/-- `logMidpoint` is strictly positive for all real inputs. -/
theorem logMidpoint_pos (c_lo c_hi : ℝ) : 0 < logMidpoint c_lo c_hi := Real.exp_pos _

@[simp, grind =] theorem log_logMidpoint (c_lo c_hi : ℝ) :
    Real.log (logMidpoint c_lo c_hi) = (Real.log c_lo + Real.log c_hi) / 2 := Real.log_exp _

/-- Geometric-mean identity `logMidpoint c_lo c_hi = √(c_lo * c_hi)` for $c_{\mathrm{lo}},
c_{\mathrm{hi}} > 0$. -/
theorem logMidpoint_eq_sqrt_mul {c_lo c_hi : ℝ} (hlo : 0 < c_lo) (hhi : 0 < c_hi) :
    logMidpoint c_lo c_hi = Real.sqrt (c_lo * c_hi) := by
  refine (sq_eq_sq₀ (logMidpoint_pos c_lo c_hi).le (Real.sqrt_nonneg _)).mp ?_
  rw [Real.sq_sqrt (mul_nonneg hlo.le hhi.le), logMidpoint_def, sq, ← Real.exp_add, add_halves,
    Real.exp_add, Real.exp_log hlo, Real.exp_log hhi]

/-- Strict lower bound `c_lo < logMidpoint c_lo c_hi` when $0 < c_{\mathrm{lo}} < c_{\mathrm{hi}}$.
-/
theorem lt_logMidpoint {c_lo c_hi : ℝ} (hlo : 0 < c_lo) (hlt : c_lo < c_hi) :
    c_lo < logMidpoint c_lo c_hi := by
  simpa only [Real.exp_log hlo, logMidpoint_def] using Real.exp_lt_exp.mpr
    (show Real.log c_lo < (Real.log c_lo + Real.log c_hi) / 2 by linarith [Real.log_lt_log hlo hlt])

/-- Strict upper bound `logMidpoint c_lo c_hi < c_hi` when $0 < c_{\mathrm{lo}} < c_{\mathrm{hi}}$.
-/
theorem logMidpoint_lt {c_lo c_hi : ℝ} (hlo : 0 < c_lo) (hlt : c_lo < c_hi) :
    logMidpoint c_lo c_hi < c_hi := by
  simpa only [Real.exp_log (hlo.trans hlt), logMidpoint_def] using Real.exp_lt_exp.mpr
    (show (Real.log c_lo + Real.log c_hi) / 2 < Real.log c_hi by linarith [Real.log_lt_log hlo hlt])

section BisectionAlgorithm
variable {ν : Type*} [Fintype ν]

/-- Single log-scale bisection bracket update: evaluates `c_mid = logMidpoint b.1 b.2` and updates
the lower bound if `1 < matrixSpectralRadius (G c_mid)` or the upper bound otherwise. -/
noncomputable def stabilisationBisectionStep (G : ℝ → Matrix ν ν ℝ) (b : ℝ × ℝ) : ℝ × ℝ :=
  let c_mid := logMidpoint b.1 b.2
  if 1 < matrixSpectralRadius (G c_mid) then (c_mid, b.2) else (b.1, c_mid)

theorem stabilisationBisectionStep_def (G : ℝ → Matrix ν ν ℝ) (b : ℝ × ℝ) :
    stabilisationBisectionStep G b = (let c_mid := logMidpoint b.1 b.2
      if 1 < matrixSpectralRadius (G c_mid) then (c_mid, b.2) else (b.1, c_mid)) := by rfl

private lemma log_diff_stabilisationBisectionStep (G : ℝ → Matrix ν ν ℝ) (b : ℝ × ℝ) :
    Real.log (stabilisationBisectionStep G b).2 - Real.log (stabilisationBisectionStep G b).1 =
      (Real.log b.2 - Real.log b.1) / 2 := by
  rw [stabilisationBisectionStep_def]; dsimp only
  split_ifs <;> simp only [log_logMidpoint] <;> ring

/-- $k$-th bracket iterate `(lo_k, hi_k)` of `stabilisationBisectionStep G` from `(c_lo, c_hi)`. -/
noncomputable def stabilisationBisectionIter (G : ℝ → Matrix ν ν ℝ) (c_lo c_hi : ℝ) : ℕ → ℝ × ℝ
  | 0 => (c_lo, c_hi)
  | k + 1 => stabilisationBisectionStep G (stabilisationBisectionIter G c_lo c_hi k)

@[simp, grind =] theorem stabilisationBisectionIter_zero (G : ℝ → Matrix ν ν ℝ) (c_lo c_hi : ℝ) :
    stabilisationBisectionIter G c_lo c_hi 0 = (c_lo, c_hi) := by rfl

@[simp, grind =] theorem stabilisationBisectionIter_succ (G : ℝ → Matrix ν ν ℝ) (c_lo c_hi : ℝ)
    (k : ℕ) : stabilisationBisectionIter G c_lo c_hi (k + 1) =
      stabilisationBisectionStep G (stabilisationBisectionIter G c_lo c_hi k) := by rfl

private lemma stabilisationBisectionIter_step (G : ℝ → Matrix ν ν ℝ) (c_lo c_hi : ℝ) (k : ℕ) :
    stabilisationBisectionIter G (stabilisationBisectionStep G (c_lo, c_hi)).1
        (stabilisationBisectionStep G (c_lo, c_hi)).2 k =
      stabilisationBisectionIter G c_lo c_hi (k + 1) := by
  induction k with
  | zero => rw [stabilisationBisectionIter_zero, stabilisationBisectionIter_succ,
      stabilisationBisectionIter_zero, Prod.mk.eta]
  | succ j ih => rw [stabilisationBisectionIter_succ, ih, ← stabilisationBisectionIter_succ]

/-- **Exact log-width halving**: after $k$ steps of `stabilisationBisectionIter`, the logarithmic
bracket width equals $(\ln c_{\mathrm{hi}} - \ln c_{\mathrm{lo}}) / 2^k$. -/
theorem log_sub_stabilisationBisectionIter (G : ℝ → Matrix ν ν ℝ) (c_lo c_hi : ℝ) (k : ℕ) :
    Real.log (stabilisationBisectionIter G c_lo c_hi k).2 -
        Real.log (stabilisationBisectionIter G c_lo c_hi k).1 =
      (Real.log c_hi - Real.log c_lo) / (2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [stabilisationBisectionIter_succ, log_diff_stabilisationBisectionStep, ih, div_div,
      ← pow_succ]

/-- **Bisection loop invariant**: if $0 < c_{\mathrm{lo}} < c_{\mathrm{hi}}$,
$1 < \rho(G(c_{\mathrm{lo}}))$, and $\rho(G(c_{\mathrm{hi}})) \le 1$, every iterate preserves
positivity, strict ordering, inclusion in $[c_{\mathrm{lo}}, c_{\mathrm{hi}}]$, lower instability,
and upper stability. -/
theorem stabilisationBisectionIter_invariant (G : ℝ → Matrix ν ν ℝ) {c_lo c_hi : ℝ}
    (hlo_pos : 0 < c_lo) (hlt : c_lo < c_hi) (hlo_unstab : 1 < matrixSpectralRadius (G c_lo))
    (hhi_stab : matrixSpectralRadius (G c_hi) ≤ 1) (k : ℕ) :
    let b := stabilisationBisectionIter G c_lo c_hi k
    0 < b.1 ∧ b.1 < b.2 ∧ c_lo ≤ b.1 ∧ b.2 ≤ c_hi ∧
      1 < matrixSpectralRadius (G b.1) ∧ matrixSpectralRadius (G b.2) ≤ 1 := by
  induction k with
  | zero => exact ⟨hlo_pos, hlt, le_rfl, le_rfl, hlo_unstab, hhi_stab⟩
  | succ n ih =>
    obtain ⟨hb1_pos, hb_lt, hlo_le, hle_hi, hb1_unstab, hb2_stab⟩ := ih
    rw [stabilisationBisectionIter_succ, stabilisationBisectionStep_def]; dsimp only
    have hmid_gt := lt_logMidpoint hb1_pos hb_lt; have hmid_lt := logMidpoint_lt hb1_pos hb_lt
    split_ifs with hcrit
    · exact ⟨logMidpoint_pos _ _, hmid_lt, hlo_le.trans hmid_gt.le, hle_hi, hcrit, hb2_stab⟩
    · exact ⟨hb1_pos, hmid_gt, hlo_le, hmid_lt.le.trans hle_hi, hb1_unstab, not_lt.mp hcrit⟩

private lemma ceil_half_div_lt {w Δ : ℝ} (hΔ : 0 < Δ) (hw : Δ < w) :
    Nat.ceil ((w / 2) / Δ) < Nat.ceil (w / Δ) := by
  set x := w / Δ; set N := Nat.ceil x
  have hN2 : 2 ≤ N := by exact_mod_cast ((one_lt_div hΔ).mpr hw).trans_le (Nat.le_ceil x)
  have hhalf : (w / 2) / Δ ≤ ((N - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    linarith [Nat.le_ceil x, show (w / 2) / Δ = x / 2 by dsimp [x]; ring]
  exact (Nat.ceil_le.mpr hhalf).trans_lt (by omega)

/-- Terminating final bracket `(b_lo, b_hi)` of the log-scale bisection loop
(`\label{alg:bisection}`), halting once $\ln c_{\mathrm{hi}} - \ln c_{\mathrm{lo}} \le \Delta$
(guarded when $\Delta \le 0 \lor c_{\mathrm{lo}} \le 0 \lor c_{\mathrm{hi}} \le 0$). -/
noncomputable def stabilisationBisectionBracket (G : ℝ → Matrix ν ν ℝ) (c_lo c_hi Δ : ℝ) :
    ℝ × ℝ :=
  if Δ ≤ 0 ∨ c_lo ≤ 0 ∨ c_hi ≤ 0 ∨ Real.log c_hi - Real.log c_lo ≤ Δ then (c_lo, c_hi)
  else
    stabilisationBisectionBracket G (stabilisationBisectionStep G (c_lo, c_hi)).1
      (stabilisationBisectionStep G (c_lo, c_hi)).2 Δ
termination_by Nat.ceil ((Real.log c_hi - Real.log c_lo) / Δ)
decreasing_by
  have hguard := ‹¬ (Δ ≤ 0 ∨ c_lo ≤ 0 ∨ c_hi ≤ 0 ∨ Real.log c_hi - Real.log c_lo ≤ Δ)›
  push Not at hguard; rw [log_diff_stabilisationBisectionStep]
  exact ceil_half_div_lt hguard.1 hguard.2.2.2

/-- Log-scale bisection estimator `stabilisationBisection` returning the upper endpoint
$c_{\mathrm{hi}}$ of the final bracket once $\ln c_{\mathrm{hi}} - \ln c_{\mathrm{lo}} \le \Delta$.
-/
noncomputable def stabilisationBisection (G : ℝ → Matrix ν ν ℝ) (c_lo c_hi Δ : ℝ) : ℝ :=
  (stabilisationBisectionBracket G c_lo c_hi Δ).2

theorem stabilisationBisection_def (G : ℝ → Matrix ν ν ℝ) (c_lo c_hi Δ : ℝ) :
    stabilisationBisection G c_lo c_hi Δ = (stabilisationBisectionBracket G c_lo c_hi Δ).2 := by
  rfl

/-- **Exact `while`-loop unfolding equation** for `stabilisationBisection` on positive inputs
$\Delta > 0$, $c_{\mathrm{lo}} > 0$, $c_{\mathrm{hi}} > 0$. -/
theorem stabilisationBisection_unfold (G : ℝ → Matrix ν ν ℝ) {c_lo c_hi Δ : ℝ} (hΔ : 0 < Δ)
    (hlo : 0 < c_lo) (hhi : 0 < c_hi) :
    stabilisationBisection G c_lo c_hi Δ =
      if Real.log c_hi - Real.log c_lo ≤ Δ then c_hi
      else
        let c_mid := logMidpoint c_lo c_hi
        if 1 < matrixSpectralRadius (G c_mid) then stabilisationBisection G c_mid c_hi Δ
        else stabilisationBisection G c_lo c_mid Δ := by
  conv_lhs => rw [stabilisationBisection_def, stabilisationBisectionBracket]
  by_cases hstop : Real.log c_hi - Real.log c_lo ≤ Δ
  · simp [hstop]
  · simp only [not_le.mpr hΔ, not_le.mpr hlo, not_le.mpr hhi, hstop, or_self, ↓reduceIte,
      stabilisationBisectionStep_def]
    split_ifs <;> rfl

private lemma exists_iter_stabilisationBisectionBracket (G : ℝ → Matrix ν ν ℝ) :
    ∀ (N : ℕ) {c_lo c_hi Δ : ℝ}, Nat.ceil ((Real.log c_hi - Real.log c_lo) / Δ) ≤ N →
      0 < Δ → 0 < c_lo → 0 < c_hi →
      ∃ k : ℕ, stabilisationBisectionBracket G c_lo c_hi Δ =
          stabilisationBisectionIter G c_lo c_hi k ∧
        Real.log (stabilisationBisectionBracket G c_lo c_hi Δ).2 -
          Real.log (stabilisationBisectionBracket G c_lo c_hi Δ).1 ≤ Δ
  | N, c_lo, c_hi, Δ, hN, hΔ, hlo, hhi => by
    have hstep_eq : stabilisationBisectionBracket G c_lo c_hi Δ =
        if Δ ≤ 0 ∨ c_lo ≤ 0 ∨ c_hi ≤ 0 ∨ Real.log c_hi - Real.log c_lo ≤ Δ then (c_lo, c_hi)
        else stabilisationBisectionBracket G (stabilisationBisectionStep G (c_lo, c_hi)).1
          (stabilisationBisectionStep G (c_lo, c_hi)).2 Δ := by
      conv_lhs => rw [stabilisationBisectionBracket]
    rw [hstep_eq]
    by_cases hstop : Real.log c_hi - Real.log c_lo ≤ Δ
    · exact ⟨0, by simp [hstop], by simp [hstop]⟩
    · simp only [not_le.mpr hΔ, not_le.mpr hlo, not_le.mpr hhi, hstop, or_self, ↓reduceIte]
      set b₁ := stabilisationBisectionStep G (c_lo, c_hi)
      have hlt_ceil : Nat.ceil ((Real.log b₁.2 - Real.log b₁.1) / Δ) <
          Nat.ceil ((Real.log c_hi - Real.log c_lo) / Δ) := by
        rw [log_diff_stabilisationBisectionStep]; exact ceil_half_div_lt hΔ (not_le.mp hstop)
      cases N with
      | zero => omega
      | succ M =>
        have hb₁_pos : 0 < b₁.1 ∧ 0 < b₁.2 := by
          dsimp [b₁, stabilisationBisectionStep]
          split_ifs; exacts [⟨logMidpoint_pos _ _, hhi⟩, ⟨hlo, logMidpoint_pos _ _⟩]
        obtain ⟨k, hk_eq, hk_stop⟩ := exists_iter_stabilisationBisectionBracket G M
          (by omega) hΔ hb₁_pos.1 hb₁_pos.2
        exact ⟨k + 1, hk_eq.trans (stabilisationBisectionIter_step G c_lo c_hi k), hk_stop⟩

/-- **Final bracket invariants and stopping bound** for `stabilisationBisectionBracket`. -/
theorem stabilisationBisectionBracket_spec (G : ℝ → Matrix ν ν ℝ) {c_lo c_hi Δ : ℝ} (hΔ : 0 < Δ)
    (hlo_pos : 0 < c_lo) (hlt : c_lo < c_hi) (hlo_unstab : 1 < matrixSpectralRadius (G c_lo))
    (hhi_stab : matrixSpectralRadius (G c_hi) ≤ 1) :
    let b := stabilisationBisectionBracket G c_lo c_hi Δ
    0 < b.1 ∧ b.1 < b.2 ∧ c_lo ≤ b.1 ∧ b.2 ≤ c_hi ∧
      1 < matrixSpectralRadius (G b.1) ∧ matrixSpectralRadius (G b.2) ≤ 1 ∧
      Real.log b.2 - Real.log b.1 ≤ Δ := by
  obtain ⟨k, hk_eq, hk_stop⟩ := exists_iter_stabilisationBisectionBracket G _ le_rfl hΔ hlo_pos
    (hlo_pos.trans hlt)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    stabilisationBisectionIter_invariant G hlo_pos hlt hlo_unstab hhi_stab k
  dsimp only at h1 h2 h3 h4 h5 h6 ⊢; rw [hk_eq] at hk_stop ⊢
  exact ⟨h1, h2, h3, h4, h5, h6, hk_stop⟩

/-- **Output stability guarantee**: `stabilisationBisection G c_lo c_hi Δ` satisfies
$\rho(G(c_{\mathrm{out}})) \le 1$ under valid initial brackets. -/
theorem matrixSpectralRadius_stabilisationBisection_le_one (G : ℝ → Matrix ν ν ℝ)
    {c_lo c_hi Δ : ℝ} (hΔ : 0 < Δ) (hlo_pos : 0 < c_lo) (hlt : c_lo < c_hi)
    (hlo_unstab : 1 < matrixSpectralRadius (G c_lo))
    (hhi_stab : matrixSpectralRadius (G c_hi) ≤ 1) :
    matrixSpectralRadius (G (stabilisationBisection G c_lo c_hi Δ)) ≤ 1 :=
  (stabilisationBisectionBracket_spec G hΔ hlo_pos hlt hlo_unstab hhi_stab).2.2.2.2.2.1

/-- **Critical-root bracketing and multiplicative relative accuracy**: for continuous `G` on
$[c_{\mathrm{lo}}, c_{\mathrm{hi}}]$ and valid initial bounds,
`c_out = stabilisationBisection G c_lo c_hi Δ` is stable and brackets a critical parameter
`c_star ∈ Set.Ioc b_final.1 c_out` with $\rho(G(c_\star)) = 1$ and
$1 \le c_{\mathrm{out}} / c_\star \le e^\Delta$. -/
theorem exists_root_and_rel_error_stabilisationBisection {G : ℝ → Matrix ν ν ℝ}
    {c_lo c_hi Δ : ℝ} (hG : ContinuousOn G (Set.Icc c_lo c_hi)) (hΔ : 0 < Δ) (hlo_pos : 0 < c_lo)
    (hlt : c_lo < c_hi) (hlo_unstab : 1 < matrixSpectralRadius (G c_lo))
    (hhi_stab : matrixSpectralRadius (G c_hi) ≤ 1) :
    let b_final := stabilisationBisectionBracket G c_lo c_hi Δ
    let c_out := stabilisationBisection G c_lo c_hi Δ
    matrixSpectralRadius (G c_out) ≤ 1 ∧
      ∃ c_star ∈ Set.Ioc b_final.1 c_out, matrixSpectralRadius (G c_star) = 1 ∧
        1 ≤ c_out / c_star ∧ c_out / c_star ≤ Real.exp Δ := by
  obtain ⟨hb1_pos, hb_lt, hlo_b1, hb2_hi, hb1_unstab, hb2_stab, hlog_le⟩ :=
    stabilisationBisectionBracket_spec G hΔ hlo_pos hlt hlo_unstab hhi_stab
  obtain ⟨c_star, ⟨hlo_star, hstar_hi⟩, hroot⟩ :=
    exists_mem_Ioc_matrixSpectralRadius_eq_one
      (hG.mono (Set.Icc_subset_Icc hlo_b1 hb2_hi)) hb_lt.le hb1_unstab hb2_stab
  have hc_star_pos : 0 < c_star := hb1_pos.trans hlo_star
  have hc_out_pos : 0 < (stabilisationBisectionBracket G c_lo c_hi Δ).2 := hb1_pos.trans hb_lt
  refine ⟨hb2_stab, c_star, ⟨hlo_star, hstar_hi⟩, hroot, (one_le_div hc_star_pos).mpr hstar_hi, ?_⟩
  rw [stabilisationBisection_def, ← Real.exp_log hc_out_pos, ← Real.exp_log hc_star_pos,
    ← Real.exp_sub]
  exact Real.exp_le_exp.mpr (by linarith [Real.log_lt_log hb1_pos hlo_star])

/-- **Global optimality guarantee for `stabilisationBisection`**: if `G` is continuous on
$[0, \infty)$ and once stabilised on $[0, c_{\mathrm{hi}}]$ remains stable up to $c_{\mathrm{hi}}$,
then `c_out = stabilisationBisection G c_lo c_hi Δ` satisfies
`optimalHyperviscosityC G ≤ c_out ∧ c_out ≤ Real.exp Δ * optimalHyperviscosityC G`. -/
theorem optimalHyperviscosityC_le_stabilisationBisection {G : ℝ → Matrix ν ν ℝ}
    (hG : ContinuousOn G (Set.Ici 0)) {c_lo c_hi Δ : ℝ} (hΔ : 0 < Δ) (hlo_pos : 0 < c_lo)
    (hlt : c_lo < c_hi) (hlo_unstab : 1 < matrixSpectralRadius (G c_lo))
    (hhi_stab : matrixSpectralRadius (G c_hi) ≤ 1)
    (hpersist : ∀ ⦃c c' : ℝ⦄, 0 ≤ c → c ≤ c' → c' ≤ c_hi →
      matrixSpectralRadius (G c) ≤ 1 → matrixSpectralRadius (G c') ≤ 1) :
    let c_out := stabilisationBisection G c_lo c_hi Δ
    optimalHyperviscosityC G ≤ c_out ∧ c_out ≤ Real.exp Δ * optimalHyperviscosityC G := by
  obtain ⟨hb1_pos, hb_lt, _, hle_hi, hb1_unstab, hb2_stab, hlog_le⟩ :=
    stabilisationBisectionBracket_spec G hΔ hlo_pos hlt hlo_unstab hhi_stab
  set b_final := stabilisationBisectionBracket G c_lo c_hi Δ
  set c_opt := optimalHyperviscosityC G
  have hc_out_pos : 0 < b_final.2 := hb1_pos.trans hb_lt
  obtain ⟨⟨hc_opt_nonneg, hc_opt_stab⟩, hc_opt_min⟩ :=
    isLeast_optimalHyperviscosityC hG ⟨c_hi, (hlo_pos.trans hlt).le, hhi_stab⟩
  have hb1_lt_opt : b_final.1 < c_opt := by_contra fun hnot ↦
    hb1_unstab.not_ge (hpersist hc_opt_nonneg (not_lt.mp hnot) (hb_lt.le.trans hle_hi) hc_opt_stab)
  have hc_opt_pos : 0 < c_opt := hb1_pos.trans hb1_lt_opt
  have hexp : Real.exp (Real.log b_final.2 - Real.log c_opt) ≤ Real.exp Δ :=
    Real.exp_le_exp.mpr (by linarith [Real.log_lt_log hb1_pos hb1_lt_opt])
  rw [Real.exp_sub, Real.exp_log hc_out_pos, Real.exp_log hc_opt_pos,
    div_le_iff₀ hc_opt_pos] at hexp
  exact ⟨hc_opt_min ⟨hc_out_pos.le, hb2_stab⟩, hexp⟩

/-- **Numerical relative-accuracy bound at $\Delta = 10^{-2}$** ($e^{1/100} - 1 < 101 / 10000$). -/
theorem exp_one_div_hundred_sub_one_lt : Real.exp ((1 : ℝ) / 100) - 1 < 101 / 10000 := by
  have hbound := Real.exp_bound' (x := (1 : ℝ) / 100) (by norm_num) (by norm_num)
    (n := 2) (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    pow_one, Nat.factorial] at hbound
  norm_num at hbound ⊢; linarith

end BisectionAlgorithm
end LogBisection

/-! ### 4. Concrete $2 \times 2$ Skew-Advection + Hyperviscosity Non-Vacuity Witness -/

section SkewAdvectionWitness

/-- Real $2 \times 2$ rotation-dilation matrix $\begin{bmatrix} a & -b \\ b & a \end{bmatrix}$
with complex eigenvalues $a \pm i b$. -/
def rotDilationMatrix2 (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a, -b], ![b, a]]

theorem rotDilationMatrix2_def (a b : ℝ) :
    rotDilationMatrix2 a b = Matrix.of ![![a, -b], ![b, a]] := by rfl

/-- Exact spectral radius formula $\rho(\mathrm{rotDilationMatrix2}\,a\,b) = \sqrt{a^2 + b^2}$. -/
theorem matrixSpectralRadius_rotDilationMatrix2 (a b : ℝ) :
    matrixSpectralRadius (rotDilationMatrix2 a b) = Real.sqrt (a ^ 2 + b ^ 2) := by
  have hspec : ∀ μ : ℂ, μ ∈ spectrum ℂ ((rotDilationMatrix2 a b).map Complex.ofReal) ↔
      μ = (a : ℂ) + (b : ℂ) * Complex.I ∨ μ = (a : ℂ) - (b : ℂ) * Complex.I := fun μ ↦ by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, Matrix.eval_charpoly,
      Matrix.det_fin_two]
    simp only [rotDilationMatrix2_def, Matrix.sub_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply, ↓reduceIte, Fin.isValue, one_ne_zero, zero_ne_one, Matrix.map_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Complex.ofReal_neg, zero_sub, sub_neg_eq_add, zero_add]
    have hfac : (μ - (a : ℂ)) * (μ - (a : ℂ)) - (b : ℂ) * -(b : ℂ) =
        (μ - ((a : ℂ) + (b : ℂ) * Complex.I)) * (μ - ((a : ℂ) - (b : ℂ) * Complex.I)) := by
      calc (μ - (a : ℂ)) * (μ - (a : ℂ)) - (b : ℂ) * -(b : ℂ)
          = (μ - (a : ℂ)) ^ 2 - (b : ℂ) ^ 2 * Complex.I ^ 2 := by rw [Complex.I_sq]; ring
        _ = (μ - ((a : ℂ) + (b : ℂ) * Complex.I)) * (μ - ((a : ℂ) - (b : ℂ) * Complex.I)) := by ring
    rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  obtain ⟨μ, hμ, hnorm⟩ :=
    exists_mem_spectrum_norm_eq_matrixSpectralRadius (rotDilationMatrix2 a b)
  rw [← hnorm]; rcases (hspec μ).mp hμ with rfl | rfl <;>
    · rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq]; congr 1
      simp only [Complex.normSq_apply, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
        sub_self, add_zero, sub_zero, Complex.add_im, Complex.sub_im, Complex.mul_im,
        zero_add, zero_sub]
      ring

/-- Forward Euler evolution matrix family on `Fin 2` for skew-symmetric unit-frequency advection
`Matrix.of ![![0, 1], ![-1, 0]]` stabilised by biharmonic hyperviscosity ($\alpha = 2$, $h = 1$,
$\Delta t = 1 / 2$). -/
noncomputable def skewAdvectionEulerEvolution (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  explicitRKPolyEvolution 1 (1 / 2)
    (stabilisedDiffMatrix 2 (hyperviscosityGamma 2 c 1) (Matrix.of ![![0, 1], ![-1, 0]]) 1)

private lemma skewAdvectionEulerEvolution_eq_rotDilation (c : ℝ) :
    skewAdvectionEulerEvolution c = rotDilationMatrix2 (1 - c / 2) (1 / 2) := by
  rw [skewAdvectionEulerEvolution, explicitRKPolyEvolution_one_stage]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, rotDilationMatrix2_def, stabilisedDiffMatrix_def,
      hyperviscosityGamma_def, Fin.isValue, Matrix.add_apply, Matrix.one_apply, ↓reduceIte,
      one_ne_zero, zero_ne_one, Matrix.smul_apply, Matrix.neg_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul] <;> ring

private lemma matrixSpectralRadius_skewAdvectionEulerEvolution (c : ℝ) :
    matrixSpectralRadius (skewAdvectionEulerEvolution c) =
      Real.sqrt ((1 - c / 2) ^ 2 + 1 / 4) := by
  rw [skewAdvectionEulerEvolution_eq_rotDilation, matrixSpectralRadius_rotDilationMatrix2]; norm_num

/-- **End-to-end $2 \times 2$ skew-advection + hyperviscosity witness**: for
`skewAdvectionEulerEvolution` ($\Delta t = 1/2$, $h = 1$, $\alpha = 2$), unstabilised forward Euler
is unstable ($\rho(G(0)) = \sqrt{5}/2 > 1$), the exact optimal hyperviscosity parameter is
$c_{\mathrm{opt}} = 2 - \sqrt{3}$ with $\rho(G(c_{\mathrm{opt}})) = 1$, and
`c_out = stabilisationBisection skewAdvectionEulerEvolution (1 / 10) 2 (1 / 100)` is spectrally
stable and satisfies $2 - \sqrt{3} \le c_{\mathrm{out}} \le e^{1/100} (2 - \sqrt{3})$. -/
theorem skewAdvectionEuler_witness :
    let G := skewAdvectionEulerEvolution
    let c_out := stabilisationBisection G (1 / 10) 2 (1 / 100)
    1 < matrixSpectralRadius (G 0) ∧ IsLeast (stableHyperviscositySet G) (2 - Real.sqrt 3) ∧
      optimalHyperviscosityC G = 2 - Real.sqrt 3 ∧
      matrixSpectralRadius (G (optimalHyperviscosityC G)) = 1 ∧
      matrixSpectralRadius (G c_out) ≤ 1 ∧ 2 - Real.sqrt 3 ≤ c_out ∧
      c_out ≤ Real.exp (1 / 100) * (2 - Real.sqrt 3) := by
  set G := skewAdvectionEulerEvolution
  have hcont : Continuous G := by
    rw [show G = affineHyperviscosityMatrix
        (1 - (1 / 2 : ℝ) • Matrix.of ![![(0 : ℝ), 1], ![-1, 0]])
        (((1 / 2 : ℝ) * hyperviscositySign 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 2 from
      funext (explicitRKPolyEvolution_one_eq_affineHyperviscosityMatrix (1 / 2) 1 2 _ 1)]
    exact continuous_affineHyperviscosityMatrix _ _ 1 2
  have hsqrt3_lt : Real.sqrt 3 < 19 / 10 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 19 / 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h0_gt : 1 < matrixSpectralRadius (G 0) := by
    rw [matrixSpectralRadius_skewAdvectionEulerEvolution, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlo_gt : 1 < matrixSpectralRadius (G (1 / 10)) := by
    rw [matrixSpectralRadius_skewAdvectionEulerEvolution, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhi_le : matrixSpectralRadius (G 2) ≤ 1 := by
    rw [matrixSpectralRadius_skewAdvectionEulerEvolution, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hpersist : ∀ ⦃c c' : ℝ⦄, 0 ≤ c → c ≤ c' → c' ≤ 2 →
      matrixSpectralRadius (G c) ≤ 1 → matrixSpectralRadius (G c') ≤ 1 := fun c c' _ _ _ hρ ↦ by
    rw [matrixSpectralRadius_skewAdvectionEulerEvolution] at hρ ⊢
    exact (Real.sqrt_le_sqrt (by nlinarith)).trans hρ
  have hc_opt_eq : optimalHyperviscosityC G = 2 - Real.sqrt 3 := by
    refine le_antisymm (optimalHyperviscosityC_le (by linarith) ?_)
      (le_csInf ⟨2, by norm_num, hhi_le⟩ fun c ⟨_, hc_le⟩ ↦ ?_)
    · rw [matrixSpectralRadius_skewAdvectionEulerEvolution, show (1 - (2 - Real.sqrt 3) / 2) ^ 2 +
          1 / 4 = 1 by calc (1 - (2 - Real.sqrt 3) / 2) ^ 2 + 1 / 4
            = (Real.sqrt 3) ^ 2 / 4 + 1 / 4 := by ring
          _ = 1 := by rw [Real.sq_sqrt (by norm_num)]; norm_num, Real.sqrt_one]
    · rw [matrixSpectralRadius_skewAdvectionEulerEvolution] at hc_le
      have hc_sq : (1 - c / 2) ^ 2 + 1 / 4 ≤ 1 ^ 2 := (Real.sqrt_le_left zero_le_one).mp hc_le
      have hsq_le : (1 - c / 2) ^ 2 ≤ (Real.sqrt 3 / 2) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith
      linarith [(abs_le_of_sq_le_sq' hsq_le (div_nonneg (Real.sqrt_nonneg 3) (by norm_num))).2]
  have hleast := isLeast_optimalHyperviscosityC hcont.continuousOn ⟨2, by norm_num, hhi_le⟩
  have hcrit := (matrixSpectralRadius_optimalHyperviscosityC_eq_one hcont.continuousOn
    ⟨2, by norm_num, hhi_le⟩ h0_gt).2
  have hbis := optimalHyperviscosityC_le_stabilisationBisection hcont.continuousOn
    (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num) (by norm_num) hlo_gt hhi_le hpersist
  have hstab_out := matrixSpectralRadius_stabilisationBisection_le_one G
    (c_lo := 1 / 10) (c_hi := 2) (Δ := 1 / 100) (by norm_num) (by norm_num) (by norm_num)
    hlo_gt hhi_le
  exact ⟨h0_gt, hc_opt_eq ▸ hleast, hc_opt_eq, hcrit, hstab_out,
    hc_opt_eq ▸ hbis.1, hc_opt_eq ▸ hbis.2⟩

end SkewAdvectionWitness

end Papers.arxiv_2510_18772
