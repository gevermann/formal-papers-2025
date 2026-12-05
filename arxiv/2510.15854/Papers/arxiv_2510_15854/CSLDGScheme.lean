module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaofeng Cai, Linghui Kong, Dmitri Kuzmin,
   Li Shan, "Asymptotic-preserving conservative semi-Lagrangian discontinuous Galerkin schemes
   for the Vlasov-Poisson system in the quasi-neutral limit", arXiv:2510.15854v1 (submitted
   2025-10-17), https://arxiv.org/abs/2510.15854. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import PaperLib.NumericalAnalysis.FiniteElement.GaussLobatto1D.Reference
public import PaperLib.NumericalAnalysis.TimeIntegration.AdaptiveSplitting
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Conservative Semi-Lagrangian Discontinuous Galerkin Scheme (1D and 1D1V)

Discontinuous Galerkin spaces $V_h^k$ on 1D periodic meshes and tensor-product 1D1V phase-space
meshes $V_h^k(\mathcal{E})$, the 1D conservative linear transport PDE (`\eqref{trans1D}`),
adjoint characteristic test functions (`\eqref{adjont}`), the moving-interval Reynolds transport
derivation (`\eqref{SL}`) of the 1D CSLDG weak form (`\eqref{SLscheme}`), local and periodic global
mass conservation (Lemma 3.1), positivity-preserving scaling limiter (conservation, pointwise bound,
and smooth-solution accuracy), the 1D1V numerical splitting operators $\mathcal{S}_{\mathbf{f}}^h$,
$\mathcal{S}_{\mathbf{E}}^h$, AP-CSLDG-1 / AP-CSLDG-2, and particle-load conservation via
$(k+1)$-point Gauss–Legendre quadrature (Theorem 3.2).

## Main declarations

- `Papers.arxiv_2510_15854.PiecewisePolyDG`, `Papers.arxiv_2510_15854.TensorPolyDG`: 1D and
  1D1V piecewise polynomial discontinuous Galerkin spaces on partitions
  `FiniteElement.uniformMeshNode`.
- `Papers.arxiv_2510_15854.IsConservativeTransport1D`,
  `Papers.arxiv_2510_15854.IsAdjointCharTest`,
  `Papers.arxiv_2510_15854.reynolds_transport_deriv_eq_zero`,
  `Papers.arxiv_2510_15854.csldg1d_integral_conservation_of_conservativeTransport`,
  `Papers.arxiv_2510_15854.IsCSLDGStep1D`: 1D conservative transport (`\eqref{trans1D}`),
  adjoint test functions (`\eqref{adjont}`), Reynolds transport identity (`\eqref{SL}`), and
  CSLDG weak formulation (`\eqref{SLscheme}`).
- `Papers.arxiv_2510_15854.csldg1d_local_mass_conservation`,
  `Papers.arxiv_2510_15854.csldg1d_global_mass_conservation`: Lemma 3.1 (local and periodic
  global mass conservation).
- `Papers.arxiv_2510_15854.ppScalingFactor`, `Papers.arxiv_2510_15854.ppLimiterCell`,
  `Papers.arxiv_2510_15854.ppLimiterCell_integral_eq`,
  `Papers.arxiv_2510_15854.ppLimiterCell_lower_bound`,
  `Papers.arxiv_2510_15854.ppLimiterCell_accuracy`: positivity-preserving scaling limiter with
  exact cell-average conservation, pointwise lower bound `m0 ≤ ...`, and `O(Δx^{k+1})` accuracy.
- `Papers.arxiv_2510_15854.IsCSLDGStepX`, `Papers.arxiv_2510_15854.IsCSLDGStepV`,
  `Papers.arxiv_2510_15854.apCsldg1Step`, `Papers.arxiv_2510_15854.apCsldg2Step`,
  `Papers.arxiv_2510_15854.apCsldg1_particle_load_conservation`,
  `Papers.arxiv_2510_15854.apCsldg2_particle_load_conservation`: 1D1V directional CSLDG
  operators (`\eqref{Hhf}`, `\eqref{HhE}`), AP-CSLDG-1 / AP-CSLDG-2 steps, and Theorem 3.2
  (global particle-load conservation).

## Source correspondence

- `section3.tex` (`arXiv:2510.15854v1`):
  - Sec. 3.2 (`\label{trans1D}`, lines 106–153):
    `PiecewisePolyDG`, `IsConservativeTransport1D`, `IsAdjointCharTest`,
    `reynolds_transport_deriv_eq_zero`, `csldg1d_integral_conservation_of_conservativeTransport`,
    `IsCSLDGStep1D`.
  - Lemma 3.1 (lines 208–223): `csldg1d_local_mass_conservation`,
    `csldg1d_global_mass_conservation`.
  - Sec. 3.4 PP limiter (lines 242–269): `ppScalingFactor`, `ppLimiterCell`,
    `ppLimiterCell_integral_eq`, `ppLimiterCell_lower_bound`, `ppLimiterCell_accuracy`.
  - Sec. 3.5 Tensor-product DG, $\mathcal{S}_{\mathbf{f}}^h$, $\mathcal{S}_{\mathbf{E}}^h$,
    AP-CSLDG-1/2 (`\label{sec:algorithm}`, lines 271–359):
    `TensorPolyDG`, `IsCSLDGStepX`, `IsCSLDGStepV`, `apCsldg1Step`, `apCsldg2Step`.
  - Theorem 3.2 (lines 367–394): `apCsldg1_particle_load_conservation`,
    `apCsldg2_particle_load_conservation`.

## Formalization Notes

None in statements. In `section3.tex:264`, the display equation for the positivity-preserving
scaling limiter prints the cell average $\bar{f}_j$ as $\bar{f}$ outside the subscripted
difference.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators Polynomial

namespace Papers.arxiv_2510_15854

/-! ### 1D piecewise-polynomial DG space and CSLDG weak form -/

/-- A 1D piecewise polynomial of degree at most `k` on the `N`-cell uniform partition of
`[a, b]` (`FiniteElement.uniformMeshNode a b N`). -/
def PiecewisePolyDG (a b : ℝ) (N k : ℕ) (u : ℝ → ℝ) : Prop :=
  ∀ j : Fin N, ∃ p : ℝ[X], p.natDegree ≤ k ∧
    ∀ x ∈ Icc (FiniteElement.uniformMeshNode a b N j.val)
      (FiniteElement.uniformMeshNode a b N (j.val + 1)), u x = p.eval x

theorem piecewisePolyDG_def (a b : ℝ) (N k : ℕ) (u : ℝ → ℝ) :
    PiecewisePolyDG a b N k u = (∀ j : Fin N, ∃ p : ℝ[X], p.natDegree ≤ k ∧
      ∀ x ∈ Icc (FiniteElement.uniformMeshNode a b N j.val)
        (FiniteElement.uniformMeshNode a b N (j.val + 1)), u x = p.eval x) := rfl

@[simp, grind =]
theorem piecewisePolyDG_iff (a b : ℝ) (N k : ℕ) (u : ℝ → ℝ) :
    PiecewisePolyDG a b N k u ↔ ∀ j : Fin N, ∃ p : ℝ[X], p.natDegree ≤ k ∧
      ∀ x ∈ Icc (FiniteElement.uniformMeshNode a b N j.val)
        (FiniteElement.uniformMeshNode a b N (j.val + 1)), u x = p.eval x := Iff.rfl

/-- Constant functions belong to `PiecewisePolyDG a b N k`. -/
theorem piecewisePolyDG_const (a b c : ℝ) (N k : ℕ) :
    PiecewisePolyDG a b N k (fun _ ↦ c) := by
  intro _
  exact ⟨Polynomial.C c, by simp, fun x _ ↦ by simp⟩

/-- Physical quadrature nodes on cell `j` of a uniform `N`-cell partition of `[a, b]` using
the `(k + 1)`-point Gauss–Legendre unit rule `Quadrature.gaussLegendreUnitRule k`. -/
def cellGaussNode (a b : ℝ) (N k : ℕ) (j : Fin N) (q : Fin (k + 1)) : ℝ :=
  FiniteElement.uniformMeshNode a b N j.val +
    ((b - a) / (N : ℝ)) * Quadrature.gaussLegendreUnitNodes k q

theorem cellGaussNode_def (a b : ℝ) (N k : ℕ) (j : Fin N) (q : Fin (k + 1)) :
    cellGaussNode a b N k j q = FiniteElement.uniformMeshNode a b N j.val +
      ((b - a) / (N : ℝ)) * Quadrature.gaussLegendreUnitNodes k q := rfl

@[simp, grind =]
theorem cellGaussNode_apply (a b : ℝ) (N k : ℕ) (j : Fin N) (q : Fin (k + 1)) :
    cellGaussNode a b N k j q = FiniteElement.uniformMeshNode a b N j.val +
      ((b - a) / (N : ℝ)) * Quadrature.gaussLegendreUnitNodes k q := rfl

/-- Physical Gauss–Legendre quadrature weight on a cell of width `h = (b - a) / N`. -/
def cellGaussWeight (a b : ℝ) (N k : ℕ) (q : Fin (k + 1)) : ℝ :=
  ((b - a) / (N : ℝ)) * (Quadrature.gaussLegendreUnitRule k).weights q

theorem cellGaussWeight_def (a b : ℝ) (N k : ℕ) (q : Fin (k + 1)) :
    cellGaussWeight a b N k q =
      ((b - a) / (N : ℝ)) * (Quadrature.gaussLegendreUnitRule k).weights q := rfl

@[simp, grind =]
theorem cellGaussWeight_apply (a b : ℝ) (N k : ℕ) (q : Fin (k + 1)) :
    cellGaussWeight a b N k q =
      ((b - a) / (N : ℝ)) * (Quadrature.gaussLegendreUnitRule k).weights q := rfl

/-- Exact polynomial integration over cell `j` by `(k + 1)`-point Gauss–Legendre quadrature
for any polynomial of degree at most `2 * k + 1`. -/
theorem sum_cellGaussWeight_poly {a b : ℝ} {N k : ℕ} (j : Fin N) {p : ℝ[X]}
    (hp : p.natDegree ≤ 2 * k + 1) :
    ∑ q : Fin (k + 1), cellGaussWeight a b N k q * p.eval (cellGaussNode a b N k j q) =
      ∫ x in (FiniteElement.uniformMeshNode a b N j.val)..
        (FiniteElement.uniformMeshNode a b N (j.val + 1)), p.eval x := by
  have hexact := (Quadrature.isExactOfDegree_gaussLegendreUnitRule k).evalInterval_poly
    (FiniteElement.uniformMeshNode a b N j.val) ((b - a) / (N : ℝ)) hp
  rw [FiniteElement.uniformMeshNode_succ]
  rw [← hexact, Quadrature.UnitRule.evalInterval_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [cellGaussWeight_apply, cellGaussNode_apply, Quadrature.gaussLegendreUnitRule_nodes,
    smul_eq_mul]
  ring

/-- Time-dependent adjoint test function $\psi(x, t)$ satisfying $\psi_t + a(x, t)\psi_x = 0$
on `[t0, t1]` with terminal condition $\psi(\cdot, t_1) = \Psi$. -/
def IsAdjointCharTest (a : ℝ × ℝ → ℝ) (t0 t1 : ℝ) (psi : ℝ → ℝ → ℝ) (Psi : ℝ → ℝ) : Prop :=
  (∀ x, psi x t1 = Psi x) ∧
    ∀ x, ∀ t ∈ Icc t0 t1,
      DifferentiableAt ℝ (fun y ↦ psi y t) x ∧
      DifferentiableAt ℝ (psi x) t ∧
      deriv (psi x) t + a (x, t) * deriv (fun y ↦ psi y t) x = 0

theorem isAdjointCharTest_def (a : ℝ × ℝ → ℝ) (t0 t1 : ℝ) (psi : ℝ → ℝ → ℝ) (Psi : ℝ → ℝ) :
    IsAdjointCharTest a t0 t1 psi Psi = ((∀ x, psi x t1 = Psi x) ∧
      ∀ x, ∀ t ∈ Icc t0 t1,
        DifferentiableAt ℝ (fun y ↦ psi y t) x ∧
        DifferentiableAt ℝ (psi x) t ∧
        deriv (psi x) t + a (x, t) * deriv (fun y ↦ psi y t) x = 0) := rfl

@[simp, grind =]
theorem isAdjointCharTest_iff (a : ℝ × ℝ → ℝ) (t0 t1 : ℝ) (psi : ℝ → ℝ → ℝ) (Psi : ℝ → ℝ) :
    IsAdjointCharTest a t0 t1 psi Psi ↔ (∀ x, psi x t1 = Psi x) ∧
      ∀ x, ∀ t ∈ Icc t0 t1,
        DifferentiableAt ℝ (fun y ↦ psi y t) x ∧
        DifferentiableAt ℝ (psi x) t ∧
        deriv (psi x) t + a (x, t) * deriv (fun y ↦ psi y t) x = 0 := Iff.rfl

/-- Constant test function `Psi = fun _ ↦ 1` evolves to constant `psi = fun _ _ ↦ 1` under the
adjoint transport equation. -/
theorem isAdjointCharTest_one (a : ℝ × ℝ → ℝ) (t0 t1 : ℝ) :
    IsAdjointCharTest a t0 t1 (fun _ _ ↦ 1) (fun _ ↦ 1) := by
  refine ⟨fun _ ↦ rfl, fun _ _ _ ↦ ⟨differentiableAt_const _, differentiableAt_const _, ?_⟩⟩
  simp

/-- 1D conservative linear transport equation $u_t + (a(x, t) u)_x = 0$ on
$\mathbb{R} \times [t_0, t_1]$. -/
def IsConservativeTransport1D (a : ℝ × ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t0 t1 : ℝ) : Prop :=
  ∀ x, ∀ t ∈ Icc t0 t1,
    DifferentiableAt ℝ (u x) t ∧
    DifferentiableAt ℝ (fun y ↦ a (y, t) * u y t) x ∧
    deriv (u x) t + deriv (fun y ↦ a (y, t) * u y t) x = 0

theorem isConservativeTransport1D_def (a : ℝ × ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t0 t1 : ℝ) :
    IsConservativeTransport1D a u t0 t1 =
      (∀ x, ∀ t ∈ Icc t0 t1,
        DifferentiableAt ℝ (u x) t ∧
        DifferentiableAt ℝ (fun y ↦ a (y, t) * u y t) x ∧
        deriv (u x) t + deriv (fun y ↦ a (y, t) * u y t) x = 0) := rfl

@[simp, grind =]
theorem isConservativeTransport1D_iff (a : ℝ × ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t0 t1 : ℝ) :
    IsConservativeTransport1D a u t0 t1 ↔
      ∀ x, ∀ t ∈ Icc t0 t1,
        DifferentiableAt ℝ (u x) t ∧
        DifferentiableAt ℝ (fun y ↦ a (y, t) * u y t) x ∧
        deriv (u x) t + deriv (fun y ↦ a (y, t) * u y t) x = 0 := Iff.rfl

private lemma hasDerivAt_snd_of_contDiff {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (1 : ℕ) g) (x t : ℝ) :
    HasDerivAt (fun s ↦ g (x, s)) (fderiv ℝ g (x, t) (0, 1)) t := by
  have hd := (hg.differentiable one_ne_zero (x, t)).hasFDerivAt
  simpa [Function.comp_def] using
    hd.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))

private lemma hasDerivAt_fixed_intervalIntegral_t {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ (1 : ℕ) g) (a0 b0 t0 : ℝ) :
    HasDerivAt (fun t ↦ ∫ x in a0..b0, g (x, t))
      (∫ x in a0..b0, deriv (fun s ↦ g (x, s)) t0) t0 := by
  have hDg_cont : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ g p (0, 1)) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  let s : Set ℝ := Icc (t0 - 1) (t0 + 1)
  obtain ⟨M, hM⟩ := (isCompact_uIcc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := uIcc a0 b0 ×ˢ s) hDg_cont.continuousOn
  have hI := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Icc_mem_nhds (by linarith : t0 - 1 < t0) (by linarith : t0 < t0 + 1))
    (Filter.Eventually.of_forall fun t ↦
      (hg.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    ((hg.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable a0 b0)
    (hDg_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x hx t ht ↦ hM (x, t) ⟨uIoc_subset_uIcc hx, ht⟩)
    (intervalIntegrable_const (μ := volume))
    (Filter.Eventually.of_forall fun x _ t _ ↦ hasDerivAt_snd_of_contDiff hg x t)).2
  exact hI.congr_deriv (intervalIntegral.integral_congr fun x _ ↦
    (hasDerivAt_snd_of_contDiff hg x t0).deriv.symm)

private lemma hasDerivAt_upper_moving_intervalIntegral {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ (1 : ℕ) g) (a0 : ℝ) {b : ℝ → ℝ} {b' t0 : ℝ}
    (hb : HasDerivAt b b' t0) :
    HasDerivAt (fun t ↦ ∫ x in a0..b t, g (x, t))
      (g (b t0, t0) * b' + ∫ x in a0..b t0, deriv (fun s ↦ g (x, s)) t0) t0 := by
  have hterm1 := hasDerivAt_fixed_intervalIntegral_t hg a0 (b t0) t0
  have hterm2 : HasDerivAt (fun t ↦ ∫ x in b t0..b t, g (x, t0)) (g (b t0, t0) * b') t0 :=
    (((hg.continuous.comp (continuous_id.prodMk continuous_const)).integral_hasStrictDerivAt
      (b t0) (b t0)).hasDerivAt).comp t0 hb
  have hterm3 : HasDerivAt (fun t ↦ ∫ x in b t0..b t, (g (x, t) - g (x, t0))) 0 t0 := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    let M : ℝ := |b'| + 1
    have hM_pos : 0 < M := by positivity
    let eps : ℝ := c / (2 * M)
    have heps_pos : 0 < eps := by positivity
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
      (hg.continuous.continuousAt (x := (b t0, t0))) eps heps_pos
    have h_ev1 : ∀ᶠ t in nhds t0, |t - t0| < δ := by
      filter_upwards [Metric.ball_mem_nhds t0 hδ_pos] with t ht
      simpa [Metric.mem_ball, Real.dist_eq] using ht
    have h_ev2 : ∀ᶠ t in nhds t0, |b t - b t0| < δ := by
      filter_upwards [hb.continuousAt.eventually (Metric.ball_mem_nhds (b t0) hδ_pos)] with t ht
      simpa [Metric.mem_ball, Real.dist_eq] using ht
    have h_ev3 : ∀ᶠ t in nhds t0, |b t - b t0| ≤ M * |t - t0| := by
      filter_upwards [(Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hb)) zero_lt_one]
        with t ht
      simp only [smul_eq_mul, Real.norm_eq_abs, one_mul] at ht
      have htri : |b t - b t0| ≤ |b t - b t0 - (t - t0) * b'| + |(t - t0) * b'| := by
        simpa [sub_add_cancel] using abs_add_le (b t - b t0 - (t - t0) * b') ((t - t0) * b')
      rw [abs_mul] at htri; dsimp only [M]; nlinarith
    filter_upwards [h_ev1, h_ev2, h_ev3] with t ht1 ht2 ht3
    simp only [intervalIntegral.integral_same, sub_zero, smul_zero]
    have hbound_x : ∀ x ∈ uIoc (b t0) (b t), ‖g (x, t) - g (x, t0)‖ ≤ 2 * eps := by
      intro x hx
      have hx_mem : x ∈ uIcc (b t0) (b t) := uIoc_subset_uIcc hx
      have hx_dist : |x - b t0| < δ := by
        rcases le_total (b t0) (b t) with hle | hle
        · rw [uIcc_of_le hle] at hx_mem
          rw [abs_of_nonneg (sub_nonneg.mpr hx_mem.1)]
          exact (show x - b t0 ≤ b t - b t0 by linarith [hx_mem.2]).trans_lt
            (by simpa [abs_of_nonneg (sub_nonneg.mpr hle)] using ht2)
        · rw [uIcc_of_ge hle] at hx_mem
          rw [abs_of_nonpos (sub_nonpos.mpr hx_mem.2)]
          exact (show -(x - b t0) ≤ -(b t - b t0) by linarith [hx_mem.1]).trans_lt
            (by simpa [abs_of_nonpos (sub_nonpos.mpr hle)] using ht2)
      have h1 : |g (x, t) - g (b t0, t0)| < eps := by
        simpa [Real.dist_eq] using hδ (by
          rw [Prod.dist_eq, max_lt_iff]
          exact ⟨by simpa [Real.dist_eq] using hx_dist, by simpa [Real.dist_eq] using ht1⟩)
      have h2 : |g (x, t0) - g (b t0, t0)| < eps := by
        simpa [Real.dist_eq] using hδ (by
          rw [Prod.dist_eq, max_lt_iff]
          exact ⟨by simpa [Real.dist_eq] using hx_dist, by simpa [Real.dist_eq] using hδ_pos⟩)
      rw [Real.norm_eq_abs]
      have htri : |g (x, t) - g (x, t0)| ≤
          |g (x, t) - g (b t0, t0)| + |g (b t0, t0) - g (x, t0)| := by
        simpa [sub_add_sub_cancel] using
          abs_add_le (g (x, t) - g (b t0, t0)) (g (b t0, t0) - g (x, t0))
      rw [abs_sub_comm (g (b t0, t0)) (g (x, t0))] at htri; linarith
    calc
      ‖∫ x in b t0..b t, (g (x, t) - g (x, t0))‖
          ≤ (2 * eps) * |b t - b t0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hbound_x
      _ ≤ (2 * eps) * (M * |t - t0|) := mul_le_mul_of_nonneg_left ht3 (by positivity)
      _ = c * ‖t - t0‖ := by rw [Real.norm_eq_abs]; dsimp only [eps]; field_simp [hM_pos.ne']
  have hsum := (hterm1.add hterm2).add hterm3
  have heq_fn : (fun t ↦ ∫ x in a0..b t, g (x, t)) =
      fun t ↦ ((∫ x in a0..b t0, g (x, t)) + ∫ x in b t0..b t, g (x, t0)) +
        ∫ x in b t0..b t, (g (x, t) - g (x, t0)) := by
    ext t
    have hg_cont : Continuous (fun x ↦ g (x, t)) :=
      hg.continuous.comp (continuous_id.prodMk continuous_const)
    have hg0_cont : Continuous (fun x ↦ g (x, t0)) :=
      hg.continuous.comp (continuous_id.prodMk continuous_const)
    have hsub_cont : Continuous (fun x ↦ g (x, t) - g (x, t0)) := hg_cont.sub hg0_cont
    rw [add_assoc, ← intervalIntegral.integral_add
      (hg0_cont.intervalIntegrable _ _) (hsub_cont.intervalIntegrable _ _)]
    have hsimp : (fun x ↦ g (x, t0) + (g (x, t) - g (x, t0))) = fun x ↦ g (x, t) := by
      ext x; ring
    rw [hsimp, intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)]
  rw [heq_fn]
  convert hsum using 1
  ring

/-- Reynolds transport identity for 1D conservative transport with adjoint test functions:
if $u$ solves `IsConservativeTransport1D`, $\psi$ solves `IsAdjointCharTest`, and the moving cell
endpoints $x_L(t), x_R(t)$ follow the characteristic ODE $\dot{x}_{L,R}(t) = a(x_{L,R}(t), t)$,
then
$$\frac{\mathrm{d}}{\mathrm{d}t} \int_{x_L(t)}^{x_R(t)} u(x, t)\psi(x, t)\,\mathrm{d}x
  = \int_{x_L(t)}^{x_R(t)} \bigl((u\psi)_t + (a u \psi)_x\bigr)\,\mathrm{d}x = 0$$
for every $t \in [t_0, t_1]$. -/
theorem reynolds_transport_deriv_eq_zero {a : ℝ × ℝ → ℝ} {u psi : ℝ → ℝ → ℝ} {Psi : ℝ → ℝ}
    {xL xR : ℝ → ℝ} {t0 t1 : ℝ}
    (ha_cd : ContDiff ℝ (1 : ℕ) a)
    (hu_cd : ContDiff ℝ (1 : ℕ) (fun p : ℝ × ℝ ↦ u p.1 p.2))
    (hpsi_cd : ContDiff ℝ (1 : ℕ) (fun p : ℝ × ℝ ↦ psi p.1 p.2))
    (hu : IsConservativeTransport1D a u t0 t1)
    (hpsi : IsAdjointCharTest a t0 t1 psi Psi)
    (hxL : ∀ t ∈ Icc t0 t1, HasDerivAt xL (a (xL t, t)) t)
    (hxR : ∀ t ∈ Icc t0 t1, HasDerivAt xR (a (xR t, t)) t) :
    ∀ t ∈ Icc t0 t1,
      HasDerivAt (fun s ↦ ∫ x in xL s..xR s, u x s * psi x s) 0 t ∧
      (∫ x in xL t..xR t,
        (deriv (fun s ↦ u x s * psi x s) t +
          deriv (fun y ↦ a (y, t) * u y t * psi y t) x)) = 0 := by
  intro t ht
  let g : ℝ × ℝ → ℝ := fun p ↦ u p.1 p.2 * psi p.1 p.2
  have hg_cd : ContDiff ℝ (1 : ℕ) g := hu_cd.mul hpsi_cd
  have hdiff := (hasDerivAt_upper_moving_intervalIntegral hg_cd 0 (hxR t ht)).sub
    (hasDerivAt_upper_moving_intervalIntegral hg_cd 0 (hxL t ht))
  have heq_fn : (fun s ↦ ∫ x in xL s..xR s, u x s * psi x s) =
      fun s ↦ (∫ x in (0 : ℝ)..xR s, g (x, s)) - ∫ x in (0 : ℝ)..xL s, g (x, s) := by
    ext s
    have hcont : Continuous (fun x ↦ g (x, s)) :=
      hg_cd.continuous.comp (continuous_id.prodMk continuous_const)
    exact (intervalIntegral.integral_interval_sub_left
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have hdt_int : ∀ a' b', IntervalIntegrable (fun x ↦ deriv (fun s ↦ g (x, s)) t) volume a' b' := by
    intro a' b'
    have hcongr : (fun x ↦ deriv (fun s ↦ g (x, s)) t) = fun x ↦ fderiv ℝ g (x, t) (0, 1) :=
      funext fun x ↦ (hasDerivAt_snd_of_contDiff hg_cd x t).deriv
    rw [hcongr]
    exact (((hg_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
      (continuous_id.prodMk continuous_const)).intervalIntegrable a' b'
  have hflux_cd : ContDiff ℝ (1 : ℕ) (fun y ↦ a (y, t) * u y t * psi y t) :=
    ((ha_cd.comp (contDiff_id.prodMk contDiff_const)).mul
      (hu_cd.comp (contDiff_id.prodMk contDiff_const))).mul
      (hpsi_cd.comp (contDiff_id.prodMk contDiff_const))
  have h1_eq : ((1 : ℕ) : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 := by norm_cast
  have hflux_int : IntervalIntegrable
      (fun x ↦ deriv (fun y ↦ a (y, t) * u y t * psi y t) x) volume (xL t) (xR t) :=
    (h1_eq ▸ hflux_cd).deriv'.continuous.intervalIntegrable _ _
  have hftc : ∫ x in xL t..xR t, deriv (fun y ↦ a (y, t) * u y t * psi y t) x =
      a (xR t, t) * u (xR t) t * psi (xR t) t - a (xL t, t) * u (xL t) t * psi (xL t) t :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (hflux_cd.differentiable one_ne_zero x).hasDerivAt) hflux_int
  have hint_zero : ∀ x,
      deriv (fun s ↦ u x s * psi x s) t + deriv (fun y ↦ a (y, t) * u y t * psi y t) x = 0 := by
    intro x
    obtain ⟨hu_t, hau_x, hu_pde⟩ := hu x t ht
    obtain ⟨hpsi_x, hpsi_t, hpsi_pde⟩ := hpsi.2 x t ht
    have h1 : deriv (fun s ↦ u x s * psi x s) t =
        deriv (u x) t * psi x t + u x t * deriv (psi x) t :=
      (hu_t.hasDerivAt.mul hpsi_t.hasDerivAt).deriv
    have h2 : deriv (fun y ↦ a (y, t) * u y t * psi y t) x =
        deriv (fun y ↦ a (y, t) * u y t) x * psi x t +
          (a (x, t) * u x t) * deriv (fun y ↦ psi y t) x :=
      (hau_x.hasDerivAt.mul hpsi_x.hasDerivAt).deriv
    rw [h1, h2]
    linear_combination psi x t * hu_pde + u x t * hpsi_pde
  have hval_zero :
      (∫ x in xL t..xR t,
        (deriv (fun s ↦ u x s * psi x s) t +
          deriv (fun y ↦ a (y, t) * u y t * psi y t) x)) = 0 := by simp [hint_zero]
  refine ⟨?_, hval_zero⟩
  rw [heq_fn]
  refine hdiff.congr_deriv ?_
  have hsub_int := intervalIntegral.integral_interval_sub_left (hdt_int 0 (xR t)) (hdt_int 0 (xL t))
  have hcombine :
      (g (xR t, t) * a (xR t, t) + ∫ x in (0 : ℝ)..xR t, deriv (fun s ↦ g (x, s)) t) -
        (g (xL t, t) * a (xL t, t) + ∫ x in (0 : ℝ)..xL t, deriv (fun s ↦ g (x, s)) t) =
      ∫ x in xL t..xR t,
        (deriv (fun s ↦ u x s * psi x s) t +
          deriv (fun y ↦ a (y, t) * u y t * psi y t) x) := by
    rw [intervalIntegral.integral_add (hdt_int _ _) hflux_int, hftc, ← hsub_int]
    dsimp only [g]; ring
  rw [hcombine, hval_zero]

/-- Lagrangian integral conservation derived from `reynolds_transport_deriv_eq_zero`:
for $t_0 \le t_1$, any smooth solution $u$ of `IsConservativeTransport1D` and adjoint test
function $\psi$ of `IsAdjointCharTest` with terminal data $\psi(\cdot, t_1) = \Psi$ satisfy the
CSLDG weak identity
$$\int_{x_L(t_1)}^{x_R(t_1)} u(x, t_1) \Psi(x)\,\mathrm{d}x
  = \int_{x_L(t_0)}^{x_R(t_0)} u(x, t_0) \psi(x, t_0)\,\mathrm{d}x.$$ -/
theorem csldg1d_integral_conservation_of_conservativeTransport {a : ℝ × ℝ → ℝ}
    {u psi : ℝ → ℝ → ℝ} {Psi : ℝ → ℝ} {xL xR : ℝ → ℝ} {t0 t1 : ℝ} (ht : t0 ≤ t1)
    (ha_cd : ContDiff ℝ (1 : ℕ) a)
    (hu_cd : ContDiff ℝ (1 : ℕ) (fun p : ℝ × ℝ ↦ u p.1 p.2))
    (hpsi_cd : ContDiff ℝ (1 : ℕ) (fun p : ℝ × ℝ ↦ psi p.1 p.2))
    (hu : IsConservativeTransport1D a u t0 t1)
    (hpsi : IsAdjointCharTest a t0 t1 psi Psi)
    (hxL : ∀ t ∈ Icc t0 t1, HasDerivAt xL (a (xL t, t)) t)
    (hxR : ∀ t ∈ Icc t0 t1, HasDerivAt xR (a (xR t, t)) t) :
    ∫ x in xL t1..xR t1, u x t1 * Psi x = ∫ x in xL t0..xR t0, u x t0 * psi x t0 := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht' ↦ (reynolds_transport_deriv_eq_zero ha_cd hu_cd hpsi_cd hu hpsi hxL hxR t
      (uIcc_of_le ht ▸ ht')).1)
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  have hPsi_eq : (fun x ↦ u x t1 * Psi x) = fun x ↦ u x t1 * psi x t1 := funext fun x ↦ by
    rw [hpsi.1 x]
  rw [hPsi_eq]; linarith

/-- 1D CSLDG weak form advancing `uOld` to `uNew` on the uniform mesh of `[domL, domR]` with
upstream cells along characteristic flow `X` over `[t0, t1]`:
$\int_{I_j} u_{\mathrm{New}} \Psi = \int_{I_j^*} u_{\mathrm{Old}} \psi(\cdot, t_0)$ for every
piecewise-polynomial test function $\Psi$ with adjoint back-propagation $\psi$. -/
def IsCSLDGStep1D (a : ℝ × ℝ → ℝ) (domL domR : ℝ) (N k : ℕ) (t0 t1 : ℝ)
    (X : ℝ → ℝ → ℝ → ℝ) (uOld uNew : ℝ → ℝ) : Prop :=
  PiecewisePolyDG domL domR N k uNew ∧
    ∀ j : Fin N, ∀ Psi : ℝ → ℝ, PiecewisePolyDG domL domR N k Psi →
      ∀ psi : ℝ → ℝ → ℝ, IsAdjointCharTest a t0 t1 psi Psi →
        (∀ x, psi x t0 = Psi (X x t0 t1)) →
        ∫ x in (FiniteElement.uniformMeshNode domL domR N j.val)..
          (FiniteElement.uniformMeshNode domL domR N (j.val + 1)), uNew x * Psi x =
          ∫ x in (X (FiniteElement.uniformMeshNode domL domR N j.val) t1 t0)..
            (X (FiniteElement.uniformMeshNode domL domR N (j.val + 1)) t1 t0),
            uOld x * psi x t0

theorem isCSLDGStep1D_def (a : ℝ × ℝ → ℝ) (domL domR : ℝ) (N k : ℕ) (t0 t1 : ℝ)
    (X : ℝ → ℝ → ℝ → ℝ) (uOld uNew : ℝ → ℝ) :
    IsCSLDGStep1D a domL domR N k t0 t1 X uOld uNew =
      (PiecewisePolyDG domL domR N k uNew ∧
        ∀ j : Fin N, ∀ Psi : ℝ → ℝ, PiecewisePolyDG domL domR N k Psi →
          ∀ psi : ℝ → ℝ → ℝ, IsAdjointCharTest a t0 t1 psi Psi →
            (∀ x, psi x t0 = Psi (X x t0 t1)) →
            ∫ x in (FiniteElement.uniformMeshNode domL domR N j.val)..
              (FiniteElement.uniformMeshNode domL domR N (j.val + 1)), uNew x * Psi x =
              ∫ x in (X (FiniteElement.uniformMeshNode domL domR N j.val) t1 t0)..
                (X (FiniteElement.uniformMeshNode domL domR N (j.val + 1)) t1 t0),
                uOld x * psi x t0) := rfl

@[simp, grind =]
theorem isCSLDGStep1D_iff (a : ℝ × ℝ → ℝ) (domL domR : ℝ) (N k : ℕ) (t0 t1 : ℝ)
    (X : ℝ → ℝ → ℝ → ℝ) (uOld uNew : ℝ → ℝ) :
    IsCSLDGStep1D a domL domR N k t0 t1 X uOld uNew ↔
      PiecewisePolyDG domL domR N k uNew ∧
        ∀ j : Fin N, ∀ Psi : ℝ → ℝ, PiecewisePolyDG domL domR N k Psi →
          ∀ psi : ℝ → ℝ → ℝ, IsAdjointCharTest a t0 t1 psi Psi →
            (∀ x, psi x t0 = Psi (X x t0 t1)) →
            ∫ x in (FiniteElement.uniformMeshNode domL domR N j.val)..
              (FiniteElement.uniformMeshNode domL domR N (j.val + 1)), uNew x * Psi x =
              ∫ x in (X (FiniteElement.uniformMeshNode domL domR N j.val) t1 t0)..
                (X (FiniteElement.uniformMeshNode domL domR N (j.val + 1)) t1 t0),
                uOld x * psi x t0 := Iff.rfl

/-! ### Local and periodic global mass conservation -/

/-- Choosing $\Psi = 1$ and $\psi = 1$ in the 1D CSLDG weak form yields cellwise local mass
conservation $\int_{I_j} u^{n+1} \, \mathrm{d}x = \int_{I_j^*} u^n \, \mathrm{d}x$. -/
theorem csldg1d_local_mass_conservation {a : ℝ × ℝ → ℝ} {domL domR : ℝ} {N k : ℕ}
    {t0 t1 : ℝ} {X : ℝ → ℝ → ℝ → ℝ} {uOld uNew : ℝ → ℝ}
    (hstep : IsCSLDGStep1D a domL domR N k t0 t1 X uOld uNew) (j : Fin N) :
    ∫ x in (FiniteElement.uniformMeshNode domL domR N j.val)..
      (FiniteElement.uniformMeshNode domL domR N (j.val + 1)), uNew x =
      ∫ x in (X (FiniteElement.uniformMeshNode domL domR N j.val) t1 t0)..
        (X (FiniteElement.uniformMeshNode domL domR N (j.val + 1)) t1 t0), uOld x := by
  have h := hstep.2 j (fun _ ↦ 1) (piecewisePolyDG_const domL domR 1 N k)
    (fun _ _ ↦ 1) (isAdjointCharTest_one a t0 t1) (fun _ ↦ rfl)
  simpa only [mul_one] using h

private lemma poly_eval_continuous (P : ℝ[X]) : Continuous fun x : ℝ ↦ P.eval x :=
  P.continuous

private lemma integral_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    have hj_int : IntervalIntegrable (f j) volume a b := hf j (Finset.mem_insert_self j t)
    have ht_int : IntervalIntegrable (fun x ↦ ∑ i ∈ t, f i x) volume a b := by
      have hf_t : ∀ i ∈ t, IntervalIntegrable (f i) volume a b :=
        fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      clear hj ih hf hj_int
      induction t using Finset.induction_on with
      | empty => simp
      | insert i₀ s₀ hi₀ ih₀ =>
        have h1 := hf_t i₀ (Finset.mem_insert_self i₀ s₀)
        have h2 := ih₀ fun i hi ↦ hf_t i (Finset.mem_insert_of_mem hi)
        exact (h1.add h2).congr fun x _ ↦ (Finset.sum_insert hi₀).symm
    have hcongr : (∫ x in a..b, ∑ i ∈ insert j t, f i x) =
        ∫ x in a..b, (f j x + ∑ i ∈ t, f i x) :=
      intervalIntegral.integral_congr fun x _ ↦ Finset.sum_insert hj
    rw [hcongr, intervalIntegral.integral_add hj_int ht_int, Finset.sum_insert hj,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma sum_intervalIntegral_nodes {g : ℝ → ℝ} (x : ℕ → ℝ) (N : ℕ)
    (hi : ∀ j < N, IntervalIntegrable g volume (x j) (x (j + 1))) :
    ∑ j : Fin N, ∫ t in x j.val..x (j.val + 1), g t = ∫ t in x 0..x N, g t := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (fun j hj ↦ hi j (Nat.lt_succ_of_lt hj))]
    exact intervalIntegral.integral_add_adjacent_intervals
      (IntervalIntegrable.trans_iterate fun j hj ↦ hi j (Nat.lt_succ_of_lt hj))
      (hi m (Nat.lt_succ_self m))

/-- Periodic global mass conservation: when `uOld` is `(domR - domL)`-periodic and upstream
characteristics `X (·, t1, t0)` satisfy periodic endpoint shift
`X domR t1 t0 = X domL t1 t0 + (domR - domL)`, global mass over `[domL, domR]` is conserved:
$\int_{\mathrm{domL}}^{\mathrm{domR}} u_{\mathrm{New}} =
\int_{\mathrm{domL}}^{\mathrm{domR}} u_{\mathrm{Old}}$. -/
theorem csldg1d_global_mass_conservation {a : ℝ × ℝ → ℝ} {domL domR : ℝ} {N k : ℕ}
    (hN : 1 ≤ N) {t0 t1 : ℝ} {X : ℝ → ℝ → ℝ → ℝ} {uOld uNew : ℝ → ℝ}
    (hX_per : X domR t1 t0 = X domL t1 t0 + (domR - domL))
    (huOld_per : Function.Periodic uOld (domR - domL))
    (huOld_int : ∀ x y, IntervalIntegrable uOld volume x y)
    (huNew_int : ∀ x y, IntervalIntegrable uNew volume x y)
    (hstep : IsCSLDGStep1D a domL domR N k t0 t1 X uOld uNew) :
    ∫ x in domL..domR, uNew x = ∫ x in domL..domR, uOld x := by
  have hL : FiniteElement.uniformMeshNode domL domR N 0 = domL :=
    FiniteElement.uniformMeshNode_zero domL domR N
  have hR : FiniteElement.uniformMeshNode domL domR N N = domR :=
    FiniteElement.uniformMeshNode_last domL domR hN
  have hsum_new : ∑ j : Fin N, ∫ x in (FiniteElement.uniformMeshNode domL domR N j.val)..
      (FiniteElement.uniformMeshNode domL domR N (j.val + 1)), uNew x =
      ∫ x in domL..domR, uNew x := by
    have hs := sum_intervalIntegral_nodes (FiniteElement.uniformMeshNode domL domR N) N
      fun j _ ↦ huNew_int _ _
    rwa [hL, hR] at hs
  have hsum_old : ∑ j : Fin N,
      ∫ x in (X (FiniteElement.uniformMeshNode domL domR N j.val) t1 t0)..
        (X (FiniteElement.uniformMeshNode domL domR N (j.val + 1)) t1 t0), uOld x =
      ∫ x in (X domL t1 t0)..(X domR t1 t0), uOld x := by
    have hs := sum_intervalIntegral_nodes
      (fun j ↦ X (FiniteElement.uniformMeshNode domL domR N j) t1 t0) N
      fun j _ ↦ huOld_int _ _
    rwa [hL, hR] at hs
  have hcongr : ∑ j : Fin N, ∫ x in (FiniteElement.uniformMeshNode domL domR N j.val)..
      (FiniteElement.uniformMeshNode domL domR N (j.val + 1)), uNew x =
      ∑ j : Fin N, ∫ x in (X (FiniteElement.uniformMeshNode domL domR N j.val) t1 t0)..
        (X (FiniteElement.uniformMeshNode domL domR N (j.val + 1)) t1 t0), uOld x :=
    Finset.sum_congr rfl fun j _ ↦ csldg1d_local_mass_conservation hstep j
  rw [← hsum_new, hcongr, hsum_old, hX_per]
  simpa only [zero_add] using huOld_per.intervalIntegral_add_eq (X domL t1 t0) domL |>.trans
    (by rw [add_sub_cancel])

/-! ### Positivity-preserving (PP) scaling limiter -/

/-- Positivity-preserving scaling parameter
`\theta_j = \min(|(m_0 - \bar{f}_j) / (m_j' - \bar{f}_j)|, 1)`, returning `1` when
`m_j' = \bar{f}_j` or `m_j' ≥ m_0` (guarded against division by zero). -/
def ppScalingFactor (m0 fBar mMin : ℝ) : ℝ :=
  if mMin ≥ m0 ∨ mMin = fBar then 1 else min |(m0 - fBar) / (mMin - fBar)| 1

theorem ppScalingFactor_def (m0 fBar mMin : ℝ) :
    ppScalingFactor m0 fBar mMin =
      if mMin ≥ m0 ∨ mMin = fBar then 1 else min |(m0 - fBar) / (mMin - fBar)| 1 := rfl

@[simp, grind =]
theorem ppScalingFactor_apply (m0 fBar mMin : ℝ) :
    ppScalingFactor m0 fBar mMin =
      if mMin ≥ m0 ∨ mMin = fBar then 1 else min |(m0 - fBar) / (mMin - fBar)| 1 := rfl

/-- On a mesh cell, the positivity-preserving scaling limiter replaces `f` with
$\tilde{f}(x) = \theta_j (f(x) - \bar{f}_j) + \bar{f}_j$. -/
def ppLimiterCell (m0 fBar mMin : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ppScalingFactor m0 fBar mMin * (f x - fBar) + fBar

theorem ppLimiterCell_def (m0 fBar mMin : ℝ) (f : ℝ → ℝ) :
    ppLimiterCell m0 fBar mMin f =
      fun x ↦ ppScalingFactor m0 fBar mMin * (f x - fBar) + fBar := rfl

@[simp, grind =]
theorem ppLimiterCell_apply (m0 fBar mMin : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    ppLimiterCell m0 fBar mMin f x =
      ppScalingFactor m0 fBar mMin * (f x - fBar) + fBar := rfl

/-- The positivity-preserving scaling factor always lies in `[0, 1]`. -/
lemma ppScalingFactor_mem_Icc (m0 fBar mMin : ℝ) :
    ppScalingFactor m0 fBar mMin ∈ Icc (0 : ℝ) 1 := by
  rw [ppScalingFactor_apply]
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_min (abs_nonneg _) zero_le_one, min_le_right _ _⟩

/-- Positivity-preserving limiter conservation:
$\int_{x_L}^{x_R} \tilde{f}_h(x) \, \mathrm{d}x = \int_{x_L}^{x_R} f_h(x) \, \mathrm{d}x$
when $\bar{f}_j = \frac{1}{x_R - x_L} \int_{x_L}^{x_R} f_h(x) \, \mathrm{d}x$. -/
theorem ppLimiterCell_integral_eq {xL xR m0 mMin : ℝ} (hx : xL < xR) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume xL xR) :
    let fBar := (∫ x in xL..xR, f x) / (xR - xL)
    ∫ x in xL..xR, ppLimiterCell m0 fBar mMin f x = ∫ x in xL..xR, f x := by
  intro fBar
  set th := ppScalingFactor m0 fBar mMin
  have hlin : (fun x ↦ ppLimiterCell m0 fBar mMin f x) =
      fun x ↦ th * f x + (1 - th) * fBar := by
    ext x
    rw [ppLimiterCell_apply]
    ring
  rw [hlin, intervalIntegral.integral_add (hf.const_mul th) continuousOn_const.intervalIntegrable,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  have hdx : xR - xL ≠ 0 := (sub_pos.mpr hx).ne'
  have hfBar : (xR - xL) * fBar = ∫ x in xL..xR, f x := by
    dsimp [fBar]
    exact mul_div_cancel₀ _ hdx
  linear_combination (1 - th) * hfBar

/-- Positivity-preserving limiter lower-bound preservation: if `m0 ≤ fBar` and `mMin ≤ f x`,
then `m0 ≤ ppLimiterCell m0 fBar mMin f x` (in particular `0 ≤ ppLimiterCell ...` when `0 ≤ m0`). -/
theorem ppLimiterCell_lower_bound {m0 fBar mMin : ℝ} (hBar : m0 ≤ fBar)
    {f : ℝ → ℝ} {x : ℝ} (hmin : mMin ≤ f x) :
    m0 ≤ ppLimiterCell m0 fBar mMin f x := by
  rw [ppLimiterCell_apply, ppScalingFactor_apply]
  split_ifs with h
  · rw [one_mul, sub_add_cancel]
    rcases h with hge | heq
    · exact hge.trans hmin
    · linarith
  · push Not at h
    have hlt : mMin < m0 := h.1
    have hneg : mMin - fBar < 0 := by linarith
    have hpos : 0 < fBar - mMin := by linarith
    have hnum_nonpos : m0 - fBar ≤ 0 := by linarith
    have hratio_nonneg : 0 ≤ (m0 - fBar) / (mMin - fBar) :=
      div_nonneg_of_nonpos hnum_nonpos hneg.le
    have hratio_eq : (m0 - fBar) / (mMin - fBar) = (fBar - m0) / (fBar - mMin) := by
      have h1 : mMin - fBar ≠ 0 := hneg.ne
      have h2 : fBar - mMin ≠ 0 := hpos.ne'
      field_simp
      ring
    have hratio_le : (m0 - fBar) / (mMin - fBar) ≤ 1 := by
      rw [hratio_eq, div_le_one hpos]
      linarith
    have habs_eq : |(m0 - fBar) / (mMin - fBar)| = (m0 - fBar) / (mMin - fBar) :=
      abs_of_nonneg hratio_nonneg
    rw [habs_eq, min_eq_left hratio_le]
    have hstep1 : ((m0 - fBar) / (mMin - fBar)) * (f x - fBar) + fBar ≥
        ((m0 - fBar) / (mMin - fBar)) * (mMin - fBar) + fBar := by
      gcongr
    have hstep2 : ((m0 - fBar) / (mMin - fBar)) * (mMin - fBar) + fBar = m0 := by
      rw [div_mul_cancel₀ _ hneg.ne]
      ring
    linarith

/-- Positivity-preserving limiter smooth-region accuracy: when the true cell average satisfies
`m0 ≤ fBar`, the discrete minimum satisfies `m0 - B * dx ^ (k + 1) ≤ mMin` (`0 ≤ B`, `0 ≤ dx`),
and the cell oscillation ratio satisfies `|f x - fBar| ≤ R * (fBar - mMin)` (`0 ≤ R`), the
positivity-preserving scaling limiter perturbs `f` by at most `R * B * dx ^ (k + 1)`. -/
theorem ppLimiterCell_accuracy {m0 fBar mMin B R dx : ℝ} {k : ℕ}
    (hBar : m0 ≤ fBar) (hB : 0 ≤ B) (hR : 0 ≤ R) (hdx : 0 ≤ dx)
    (hmMin : m0 - B * dx ^ (k + 1) ≤ mMin)
    {f : ℝ → ℝ} {x : ℝ} (hosc : |f x - fBar| ≤ R * (fBar - mMin)) :
    |f x - ppLimiterCell m0 fBar mMin f x| ≤ R * B * dx ^ (k + 1) := by
  have hdiff : f x - ppLimiterCell m0 fBar mMin f x =
      (1 - ppScalingFactor m0 fBar mMin) * (f x - fBar) := by
    rw [ppLimiterCell_apply]
    ring
  rw [hdiff, abs_mul, ppScalingFactor_apply]
  split_ifs with h
  · rw [sub_self, abs_zero, zero_mul]
    exact mul_nonneg (mul_nonneg hR hB) (pow_nonneg hdx _)
  · push Not at h
    have hlt : mMin < m0 := h.1
    have hneg : mMin - fBar < 0 := by linarith
    have hpos : 0 < fBar - mMin := by linarith
    have hnum_nonpos : m0 - fBar ≤ 0 := by linarith
    have hratio_nonneg : 0 ≤ (m0 - fBar) / (mMin - fBar) :=
      div_nonneg_of_nonpos hnum_nonpos hneg.le
    have hratio_eq : (m0 - fBar) / (mMin - fBar) = (fBar - m0) / (fBar - mMin) := by
      have h1 : mMin - fBar ≠ 0 := hneg.ne
      have h2 : fBar - mMin ≠ 0 := hpos.ne'
      field_simp
      ring
    have hratio_le : (m0 - fBar) / (mMin - fBar) ≤ 1 := by
      rw [hratio_eq, div_le_one hpos]
      linarith
    have habs_eq : |(m0 - fBar) / (mMin - fBar)| = (m0 - fBar) / (mMin - fBar) :=
      abs_of_nonneg hratio_nonneg
    rw [habs_eq, min_eq_left hratio_le]
    have h1sub : 1 - (m0 - fBar) / (mMin - fBar) = (m0 - mMin) / (fBar - mMin) := by
      have hne1 : mMin - fBar ≠ 0 := hneg.ne
      have hne2 : fBar - mMin ≠ 0 := hpos.ne'
      field_simp
      ring
    have h1pos : 0 ≤ 1 - (m0 - fBar) / (mMin - fBar) := by linarith
    rw [abs_of_nonneg h1pos, h1sub]
    have hdiv_nn : 0 ≤ (m0 - mMin) / (fBar - mMin) := div_nonneg (by linarith) hpos.le
    calc
      (m0 - mMin) / (fBar - mMin) * |f x - fBar|
          ≤ (m0 - mMin) / (fBar - mMin) * (R * (fBar - mMin)) :=
            mul_le_mul_of_nonneg_left hosc hdiv_nn
      _ = R * (m0 - mMin) := by
            field_simp [hpos.ne']
      _ ≤ R * (B * dx ^ (k + 1)) :=
            mul_le_mul_of_nonneg_left (by linarith) hR
      _ = R * B * dx ^ (k + 1) := by ring

/-! ### Section 3.5: Tensor-product 1D1V DG space, directional CSLDG steps, and AP-CSLDG-1/2 -/

/-- Tensor-product discontinuous Galerkin space
$V_h^k(\mathcal{E}) = \mathcal{D}_k(\mathcal{E}_x) \otimes \mathcal{D}_k(\mathcal{E}_v)$
on $[x_L, x_R] \times [v_{\min}, v_{\max}]$ with $N_x \times N_v$ uniform rectangular cells: on
each cell $I_{x_j} \times I_{v_i}$, $f_h(x, v) = \sum_{a, b = 0}^k c_{a, b} x^a v^b$, hence has
degree at most $k$ separately in $x$ and in $v$ (`(k + 1)^2` degrees of freedom per element). -/
def TensorPolyDG (xL xR vMin vMax : ℝ) (Nx Nv k : ℕ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ j : Fin Nx, ∀ i : Fin Nv, ∃ c : Fin (k + 1) → Fin (k + 1) → ℝ,
    ∀ x ∈ Icc (FiniteElement.uniformMeshNode xL xR Nx j.val)
      (FiniteElement.uniformMeshNode xL xR Nx (j.val + 1)),
    ∀ v ∈ Icc (FiniteElement.uniformMeshNode vMin vMax Nv i.val)
      (FiniteElement.uniformMeshNode vMin vMax Nv (i.val + 1)),
      f x v = ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), c a b * x ^ a.val * v ^ b.val

theorem tensorPolyDG_def (xL xR vMin vMax : ℝ) (Nx Nv k : ℕ) (f : ℝ → ℝ → ℝ) :
    TensorPolyDG xL xR vMin vMax Nx Nv k f =
      (∀ j : Fin Nx, ∀ i : Fin Nv, ∃ c : Fin (k + 1) → Fin (k + 1) → ℝ,
        ∀ x ∈ Icc (FiniteElement.uniformMeshNode xL xR Nx j.val)
          (FiniteElement.uniformMeshNode xL xR Nx (j.val + 1)),
        ∀ v ∈ Icc (FiniteElement.uniformMeshNode vMin vMax Nv i.val)
          (FiniteElement.uniformMeshNode vMin vMax Nv (i.val + 1)),
          f x v = ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), c a b * x ^ a.val * v ^ b.val) := rfl

@[simp, grind =]
theorem tensorPolyDG_iff (xL xR vMin vMax : ℝ) (Nx Nv k : ℕ) (f : ℝ → ℝ → ℝ) :
    TensorPolyDG xL xR vMin vMax Nx Nv k f ↔
      ∀ j : Fin Nx, ∀ i : Fin Nv, ∃ c : Fin (k + 1) → Fin (k + 1) → ℝ,
        ∀ x ∈ Icc (FiniteElement.uniformMeshNode xL xR Nx j.val)
          (FiniteElement.uniformMeshNode xL xR Nx (j.val + 1)),
        ∀ v ∈ Icc (FiniteElement.uniformMeshNode vMin vMax Nv i.val)
          (FiniteElement.uniformMeshNode vMin vMax Nv (i.val + 1)),
          f x v = ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), c a b * x ^ a.val * v ^ b.val := Iff.rfl

/-- Constant phase-space functions belong to `TensorPolyDG`. -/
theorem tensorPolyDG_const (xL xR vMin vMax c₀ : ℝ) (Nx Nv k : ℕ) :
    TensorPolyDG xL xR vMin vMax Nx Nv k (fun _ _ ↦ c₀) := by
  intro _ _
  refine ⟨fun a b ↦ if a.val = 0 ∧ b.val = 0 then c₀ else 0, fun x _ v _ ↦ ?_⟩
  have ha0 : (∑ a : Fin (k + 1), ∑ b : Fin (k + 1),
      (if a.val = 0 ∧ b.val = 0 then c₀ else 0) * x ^ a.val * v ^ b.val) =
      c₀ * x ^ (0 : Fin (k + 1)).val * v ^ (0 : Fin (k + 1)).val := by
    rw [Finset.sum_eq_single (0 : Fin (k + 1))]
    · rw [Finset.sum_eq_single (0 : Fin (k + 1))]
      · simp
      · intro b _ hb
        have hb0 : b.val ≠ 0 := fun h ↦ hb (Fin.ext h)
        simp [hb0]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha
      have ha0' : a.val ≠ 0 := fun h ↦ ha (Fin.ext h)
      simp [ha0']
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [ha0]
  simp

/-- Every `f` in `TensorPolyDG xL xR vMin vMax Nx Nv k` is integrable on every cell, and on each
velocity cell `i`, `v ↦ ∫ x in xL..xR, f x v` is a polynomial of degree at most `k`. -/
theorem exists_poly_integral_x_of_tensorPolyDG {xL xR vMin vMax : ℝ} {Nx Nv k : ℕ}
    (hx : xL ≤ xR) (hNx : 1 ≤ Nx) {f : ℝ → ℝ → ℝ}
    (hf : TensorPolyDG xL xR vMin vMax Nx Nv k f) (i : Fin Nv) :
    ∃ P : ℝ[X], P.natDegree ≤ k ∧
      ∀ v ∈ Icc (FiniteElement.uniformMeshNode vMin vMax Nv i.val)
        (FiniteElement.uniformMeshNode vMin vMax Nv (i.val + 1)),
        (∫ x in xL..xR, f x v) = P.eval v := by
  have hchoose : ∀ j : Fin Nx, ∃ c : Fin (k + 1) → Fin (k + 1) → ℝ,
      ∀ x ∈ Icc (FiniteElement.uniformMeshNode xL xR Nx j.val)
        (FiniteElement.uniformMeshNode xL xR Nx (j.val + 1)),
      ∀ v ∈ Icc (FiniteElement.uniformMeshNode vMin vMax Nv i.val)
        (FiniteElement.uniformMeshNode vMin vMax Nv (i.val + 1)),
        f x v = ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), c a b * x ^ a.val * v ^ b.val :=
    fun j ↦ hf j i
  choose c hc using hchoose
  let cellCoeff : Fin Nx → Fin (k + 1) → ℝ := fun j b ↦
    ∑ a : Fin (k + 1), c j a b *
      (∫ x in (FiniteElement.uniformMeshNode xL xR Nx j.val)..
        (FiniteElement.uniformMeshNode xL xR Nx (j.val + 1)), x ^ a.val)
  let P : ℝ[X] := ∑ b : Fin (k + 1),
    Polynomial.C (∑ j : Fin Nx, cellCoeff j b) * Polynomial.X ^ b.val
  refine ⟨P, ?_, fun v hv_mem ↦ ?_⟩
  · refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le k, fun b _ ↦ ?_⟩
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp b.isLt)
  · have hL : FiniteElement.uniformMeshNode xL xR Nx 0 = xL :=
      FiniteElement.uniformMeshNode_zero xL xR Nx
    have hR : FiniteElement.uniformMeshNode xL xR Nx Nx = xR :=
      FiniteElement.uniformMeshNode_last xL xR hNx
    have hint_cell : ∀ j < Nx,
        IntervalIntegrable (fun x ↦ f x v) volume
          (FiniteElement.uniformMeshNode xL xR Nx j)
          (FiniteElement.uniformMeshNode xL xR Nx (j + 1)) := by
      intro j hj
      let jf : Fin Nx := ⟨j, hj⟩
      have hnode_le : FiniteElement.uniformMeshNode xL xR Nx j ≤
          FiniteElement.uniformMeshNode xL xR Nx (j + 1) := by
        rw [FiniteElement.uniformMeshNode_succ]
        have hnonneg : 0 ≤ (xR - xL) / (Nx : ℝ) :=
          div_nonneg (sub_nonneg.mpr hx) (Nat.cast_nonneg Nx)
        linarith
      have hcont : ContinuousOn
          (fun x : ℝ ↦ ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), c jf a b * x ^ a.val * v ^ b.val)
          (uIcc (FiniteElement.uniformMeshNode xL xR Nx j)
            (FiniteElement.uniformMeshNode xL xR Nx (j + 1))) :=
        (by fun_prop : Continuous _).continuousOn
      refine (hcont.congr fun x hxu ↦ ?_).intervalIntegrable
      rw [uIcc_of_le hnode_le] at hxu
      exact hc jf x hxu v hv_mem
    have hsum : (∫ x in xL..xR, f x v) =
        ∑ j : Fin Nx, ∫ x in (FiniteElement.uniformMeshNode xL xR Nx j.val)..
          (FiniteElement.uniformMeshNode xL xR Nx (j.val + 1)), f x v := by
      have hs := sum_intervalIntegral_nodes (FiniteElement.uniformMeshNode xL xR Nx) Nx hint_cell
      rw [hL, hR] at hs
      exact hs.symm
    rw [hsum]
    have hcell : ∀ j : Fin Nx,
        (∫ x in (FiniteElement.uniformMeshNode xL xR Nx j.val)..
          (FiniteElement.uniformMeshNode xL xR Nx (j.val + 1)), f x v) =
          ∑ b : Fin (k + 1), cellCoeff j b * v ^ b.val := by
      intro j
      have hnode_le : FiniteElement.uniformMeshNode xL xR Nx j.val ≤
          FiniteElement.uniformMeshNode xL xR Nx (j.val + 1) := by
        rw [FiniteElement.uniformMeshNode_succ]
        have hnonneg : 0 ≤ (xR - xL) / (Nx : ℝ) :=
          div_nonneg (sub_nonneg.mpr hx) (Nat.cast_nonneg Nx)
        linarith
      have hcongr : (∫ x in (FiniteElement.uniformMeshNode xL xR Nx j.val)..
          (FiniteElement.uniformMeshNode xL xR Nx (j.val + 1)), f x v) =
          ∫ x in (FiniteElement.uniformMeshNode xL xR Nx j.val)..
            (FiniteElement.uniformMeshNode xL xR Nx (j.val + 1)),
            ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), c j a b * x ^ a.val * v ^ b.val := by
        refine intervalIntegral.integral_congr fun x hxu ↦ ?_
        rw [uIcc_of_le hnode_le] at hxu
        exact hc j x hxu v hv_mem
      rw [hcongr, integral_finset_sum_real _ (fun a _ ↦
        Continuous.intervalIntegrable (by fun_prop) _ _)]
      have hinner_sum : ∀ a : Fin (k + 1),
          (∫ x in (FiniteElement.uniformMeshNode xL xR Nx j.val)..
            (FiniteElement.uniformMeshNode xL xR Nx (j.val + 1)),
            ∑ b : Fin (k + 1), c j a b * x ^ a.val * v ^ b.val) =
          ∑ b : Fin (k + 1), ∫ x in (FiniteElement.uniformMeshNode xL xR Nx j.val)..
            (FiniteElement.uniformMeshNode xL xR Nx (j.val + 1)),
            c j a b * x ^ a.val * v ^ b.val := fun a ↦
        integral_finset_sum_real _ fun b _ ↦
          ((continuous_const.mul (continuous_pow _)).mul continuous_const).intervalIntegrable _ _
      simp_rw [hinner_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      dsimp [cellCoeff]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hint : (∫ x in (FiniteElement.uniformMeshNode xL xR Nx j.val)..
          (FiniteElement.uniformMeshNode xL xR Nx (j.val + 1)),
          c j a b * x ^ a.val * v ^ b.val) =
          (c j a b * v ^ b.val) * ∫ x in (FiniteElement.uniformMeshNode xL xR Nx j.val)..
            (FiniteElement.uniformMeshNode xL xR Nx (j.val + 1)), x ^ a.val := by
        have heq : (fun x : ℝ ↦ c j a b * x ^ a.val * v ^ b.val) =
            fun x ↦ (c j a b * v ^ b.val) * x ^ a.val := by ext x; ring
        rw [heq, intervalIntegral.integral_const_mul]
      rw [hint]
      ring
    simp_rw [hcell]
    rw [Finset.sum_comm]
    have heval_sum : ∀ (s : Finset (Fin (k + 1))) (g : Fin (k + 1) → ℝ[X]),
        (∑ b ∈ s, g b).eval v = ∑ b ∈ s, (g b).eval v := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | insert b0 t hb0 ih =>
        rw [Finset.sum_insert hb0, Polynomial.eval_add, Finset.sum_insert hb0, ih]
    dsimp [P]
    rw [heval_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]

/-- Symmetric counterpart: for `f` in `TensorPolyDG xL xR vMin vMax Nx Nv k`, on each spatial
cell `j`, `x ↦ ∫ v in vMin..vMax, f x v` is a polynomial of degree at most `k`. -/
theorem exists_poly_integral_v_of_tensorPolyDG {xL xR vMin vMax : ℝ} {Nx Nv k : ℕ}
    (hv : vMin ≤ vMax) (hNv : 1 ≤ Nv) {f : ℝ → ℝ → ℝ}
    (hf : TensorPolyDG xL xR vMin vMax Nx Nv k f) (j : Fin Nx) :
    ∃ P : ℝ[X], P.natDegree ≤ k ∧
      ∀ x ∈ Icc (FiniteElement.uniformMeshNode xL xR Nx j.val)
        (FiniteElement.uniformMeshNode xL xR Nx (j.val + 1)),
        (∫ v in vMin..vMax, f x v) = P.eval x := by
  have hflip : TensorPolyDG vMin vMax xL xR Nv Nx k (fun v x ↦ f x v) := by
    intro i j'
    obtain ⟨c, hc⟩ := hf j' i
    refine ⟨fun b a ↦ c a b, fun v hv_m x hx_m ↦ ?_⟩
    dsimp only
    rw [hc x hx_m v hv_m, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  exact exists_poly_integral_x_of_tensorPolyDG hv hNv hflip j

/-- Fubini identity for `TensorPolyDG` functions over `[xL, xR] × [vMin, vMax]`:
`∫ v in vMin..vMax, ∫ x in xL..xR, f x v = ∫ x in xL..xR, ∫ v in vMin..vMax, f x v`. -/
theorem integral_comm_of_tensorPolyDG {xL xR vMin vMax : ℝ} {Nx Nv k : ℕ}
    (hx : xL ≤ xR) (hv : vMin ≤ vMax) (hNx : 1 ≤ Nx) (hNv : 1 ≤ Nv)
    {f : ℝ → ℝ → ℝ} (hf : TensorPolyDG xL xR vMin vMax Nx Nv k f) :
    (∫ v in vMin..vMax, ∫ x in xL..xR, f x v) =
      ∫ x in xL..xR, ∫ v in vMin..vMax, f x v := by
  have hchoose : ∀ j : Fin Nx, ∀ i : Fin Nv, ∃ c : Fin (k + 1) → Fin (k + 1) → ℝ,
      ∀ x ∈ Icc (FiniteElement.uniformMeshNode xL xR Nx j.val)
        (FiniteElement.uniformMeshNode xL xR Nx (j.val + 1)),
      ∀ v ∈ Icc (FiniteElement.uniformMeshNode vMin vMax Nv i.val)
        (FiniteElement.uniformMeshNode vMin vMax Nv (i.val + 1)),
        f x v = ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), c a b * x ^ a.val * v ^ b.val := hf
  choose c hc using hchoose
  have hx_le : ∀ j : ℕ, FiniteElement.uniformMeshNode xL xR Nx j ≤
      FiniteElement.uniformMeshNode xL xR Nx (j + 1) := fun j ↦ by
    rw [FiniteElement.uniformMeshNode_succ]
    have hnonneg : 0 ≤ (xR - xL) / (Nx : ℝ) :=
      div_nonneg (sub_nonneg.mpr hx) (Nat.cast_nonneg Nx)
    linarith
  have hv_le : ∀ i : ℕ, FiniteElement.uniformMeshNode vMin vMax Nv i ≤
      FiniteElement.uniformMeshNode vMin vMax Nv (i + 1) := fun i ↦ by
    rw [FiniteElement.uniformMeshNode_succ]
    have hnonneg : 0 ≤ (vMax - vMin) / (Nv : ℝ) :=
      div_nonneg (sub_nonneg.mpr hv) (Nat.cast_nonneg Nv)
    linarith
  have hx0 : FiniteElement.uniformMeshNode xL xR Nx 0 = xL :=
    FiniteElement.uniformMeshNode_zero xL xR Nx
  have hxN : FiniteElement.uniformMeshNode xL xR Nx Nx = xR :=
    FiniteElement.uniformMeshNode_last xL xR hNx
  have hv0 : FiniteElement.uniformMeshNode vMin vMax Nv 0 = vMin :=
    FiniteElement.uniformMeshNode_zero vMin vMax Nv
  have hvN : FiniteElement.uniformMeshNode vMin vMax Nv Nv = vMax :=
    FiniteElement.uniformMeshNode_last vMin vMax hNv
  have hint_outer_v : ∀ i < Nv,
      IntervalIntegrable (fun v ↦ ∫ x in xL..xR, f x v) volume
        (FiniteElement.uniformMeshNode vMin vMax Nv i)
        (FiniteElement.uniformMeshNode vMin vMax Nv (i + 1)) := by
    intro i hi
    obtain ⟨P, _, hP⟩ := exists_poly_integral_x_of_tensorPolyDG hx hNx hf ⟨i, hi⟩
    have hcont : ContinuousOn (fun v ↦ P.eval v)
        (uIcc (FiniteElement.uniformMeshNode vMin vMax Nv i)
          (FiniteElement.uniformMeshNode vMin vMax Nv (i + 1))) :=
      (poly_eval_continuous P).continuousOn
    refine (hcont.congr fun v hvu ↦ ?_).intervalIntegrable
    rw [uIcc_of_le (hv_le i)] at hvu
    exact hP v hvu
  have hint_outer_x : ∀ j < Nx,
      IntervalIntegrable (fun x ↦ ∫ v in vMin..vMax, f x v) volume
        (FiniteElement.uniformMeshNode xL xR Nx j)
        (FiniteElement.uniformMeshNode xL xR Nx (j + 1)) := by
    intro j hj
    obtain ⟨P, _, hP⟩ := exists_poly_integral_v_of_tensorPolyDG hv hNv hf ⟨j, hj⟩
    have hcont : ContinuousOn (fun x ↦ P.eval x)
        (uIcc (FiniteElement.uniformMeshNode xL xR Nx j)
          (FiniteElement.uniformMeshNode xL xR Nx (j + 1))) :=
      (poly_eval_continuous P).continuousOn
    refine (hcont.congr fun x hxu ↦ ?_).intervalIntegrable
    rw [uIcc_of_le (hx_le j)] at hxu
    exact hP x hxu
  have hLHS : (∫ v in vMin..vMax, ∫ x in xL..xR, f x v) =
      ∑ i : Fin Nv, ∑ j : Fin Nx,
        ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), c j i a b *
          (∫ x in (FiniteElement.uniformMeshNode xL xR Nx j.val)..
            (FiniteElement.uniformMeshNode xL xR Nx (j.val + 1)), x ^ a.val) *
          (∫ v in (FiniteElement.uniformMeshNode vMin vMax Nv i.val)..
            (FiniteElement.uniformMeshNode vMin vMax Nv (i.val + 1)), v ^ b.val) := by
    have hs_v := (sum_intervalIntegral_nodes _ Nv hint_outer_v).symm
    rw [hv0, hvN] at hs_v
    rw [hs_v]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner : ∀ v ∈ uIcc (FiniteElement.uniformMeshNode vMin vMax Nv i.val)
        (FiniteElement.uniformMeshNode vMin vMax Nv (i.val + 1)),
        (∫ x in xL..xR, f x v) =
          ∑ j : Fin Nx, ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), c j i a b *
            (∫ x in (FiniteElement.uniformMeshNode xL xR Nx j.val)..
              (FiniteElement.uniformMeshNode xL xR Nx (j.val + 1)), x ^ a.val) * v ^ b.val := by
      intro v hvu
      rw [uIcc_of_le (hv_le i.val)] at hvu
      have hint_x_v : ∀ j < Nx, IntervalIntegrable (fun x ↦ f x v) volume
          (FiniteElement.uniformMeshNode xL xR Nx j)
          (FiniteElement.uniformMeshNode xL xR Nx (j + 1)) := by
        intro j hj
        have hcont : ContinuousOn
            (fun x : ℝ ↦ ∑ a : Fin (k + 1), ∑ b : Fin (k + 1),
              c ⟨j, hj⟩ i a b * x ^ a.val * v ^ b.val)
            (uIcc (FiniteElement.uniformMeshNode xL xR Nx j)
              (FiniteElement.uniformMeshNode xL xR Nx (j + 1))) :=
          (by fun_prop : Continuous _).continuousOn
        refine (hcont.congr fun x hxu ↦ ?_).intervalIntegrable
        rw [uIcc_of_le (hx_le j)] at hxu
        exact hc ⟨j, hj⟩ i x hxu v hvu
      have hs_x := (sum_intervalIntegral_nodes _ Nx hint_x_v).symm
      rw [hx0, hxN] at hs_x
      rw [hs_x]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcongr_x : (∫ x in (FiniteElement.uniformMeshNode xL xR Nx j.val)..
          (FiniteElement.uniformMeshNode xL xR Nx (j.val + 1)), f x v) =
          ∫ x in (FiniteElement.uniformMeshNode xL xR Nx j.val)..
            (FiniteElement.uniformMeshNode xL xR Nx (j.val + 1)),
            ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), c j i a b * x ^ a.val * v ^ b.val := by
        refine intervalIntegral.integral_congr fun x hxu ↦ ?_
        rw [uIcc_of_le (hx_le j.val)] at hxu
        exact hc j i x hxu v hvu
      rw [hcongr_x, integral_finset_sum_real _ (fun a _ ↦
        Continuous.intervalIntegrable (by fun_prop) _ _)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [integral_finset_sum_real _ (fun b _ ↦
        Continuous.intervalIntegrable (by fun_prop) _ _)]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have heq : (fun x : ℝ ↦ c j i a b * x ^ a.val * v ^ b.val) =
          fun x ↦ (c j i a b * v ^ b.val) * x ^ a.val := by ext x; ring
      rw [heq, intervalIntegral.integral_const_mul]
      ring
    rw [intervalIntegral.integral_congr hinner]
    rw [integral_finset_sum_real _ (fun j _ ↦
      Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finset_sum_real _ (fun a _ ↦
      Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finset_sum_real _ (fun b _ ↦
      Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
  have hRHS : (∫ x in xL..xR, ∫ v in vMin..vMax, f x v) =
      ∑ j : Fin Nx, ∑ i : Fin Nv,
        ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), c j i a b *
          (∫ x in (FiniteElement.uniformMeshNode xL xR Nx j.val)..
            (FiniteElement.uniformMeshNode xL xR Nx (j.val + 1)), x ^ a.val) *
          (∫ v in (FiniteElement.uniformMeshNode vMin vMax Nv i.val)..
            (FiniteElement.uniformMeshNode vMin vMax Nv (i.val + 1)), v ^ b.val) := by
    have hs_x := (sum_intervalIntegral_nodes _ Nx hint_outer_x).symm
    rw [hx0, hxN] at hs_x
    rw [hs_x]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hinner : ∀ x ∈ uIcc (FiniteElement.uniformMeshNode xL xR Nx j.val)
        (FiniteElement.uniformMeshNode xL xR Nx (j.val + 1)),
        (∫ v in vMin..vMax, f x v) =
          ∑ i : Fin Nv, ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), c j i a b * x ^ a.val *
            (∫ v in (FiniteElement.uniformMeshNode vMin vMax Nv i.val)..
              (FiniteElement.uniformMeshNode vMin vMax Nv (i.val + 1)), v ^ b.val) := by
      intro x hxu
      rw [uIcc_of_le (hx_le j.val)] at hxu
      have hint_v_x : ∀ i < Nv, IntervalIntegrable (fun v ↦ f x v) volume
          (FiniteElement.uniformMeshNode vMin vMax Nv i)
          (FiniteElement.uniformMeshNode vMin vMax Nv (i + 1)) := by
        intro i hi
        have hcont : ContinuousOn
            (fun v : ℝ ↦ ∑ a : Fin (k + 1), ∑ b : Fin (k + 1),
              c j ⟨i, hi⟩ a b * x ^ a.val * v ^ b.val)
            (uIcc (FiniteElement.uniformMeshNode vMin vMax Nv i)
              (FiniteElement.uniformMeshNode vMin vMax Nv (i + 1))) :=
          (by fun_prop : Continuous _).continuousOn
        refine (hcont.congr fun v hvu ↦ ?_).intervalIntegrable
        rw [uIcc_of_le (hv_le i)] at hvu
        exact hc j ⟨i, hi⟩ x hxu v hvu
      have hs_v := (sum_intervalIntegral_nodes _ Nv hint_v_x).symm
      rw [hv0, hvN] at hs_v
      rw [hs_v]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcongr_v : (∫ v in (FiniteElement.uniformMeshNode vMin vMax Nv i.val)..
          (FiniteElement.uniformMeshNode vMin vMax Nv (i.val + 1)), f x v) =
          ∫ v in (FiniteElement.uniformMeshNode vMin vMax Nv i.val)..
            (FiniteElement.uniformMeshNode vMin vMax Nv (i.val + 1)),
            ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), c j i a b * x ^ a.val * v ^ b.val := by
        refine intervalIntegral.integral_congr fun v hvu ↦ ?_
        rw [uIcc_of_le (hv_le i.val)] at hvu
        exact hc j i x hxu v hvu
      rw [hcongr_v, integral_finset_sum_real _ (fun a _ ↦
        Continuous.intervalIntegrable (by fun_prop) _ _)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [integral_finset_sum_real _ (fun b _ ↦
        Continuous.intervalIntegrable (by fun_prop) _ _)]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_congr hinner]
    rw [integral_finset_sum_real _ (fun i _ ↦
      Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finset_sum_real _ (fun a _ ↦
      Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finset_sum_real _ (fun b _ ↦
      Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have heq : (fun x : ℝ ↦ c j i a b * x ^ a.val *
        ∫ v in (FiniteElement.uniformMeshNode vMin vMax Nv i.val)..
          (FiniteElement.uniformMeshNode vMin vMax Nv (i.val + 1)), v ^ b.val) =
        fun x ↦ (c j i a b * ∫ v in (FiniteElement.uniformMeshNode vMin vMax Nv i.val)..
          (FiniteElement.uniformMeshNode vMin vMax Nv (i.val + 1)), v ^ b.val) * x ^ a.val := by
      ext x; ring
    rw [heq, intervalIntegral.integral_const_mul]
    ring
  rw [hLHS, hRHS, Finset.sum_comm]

/-- Exactness of `(k + 1)`-point cellwise Gauss–Legendre quadrature over `[a, b]` on functions
that agree with a polynomial of degree at most `2 * k + 1` on each cell of the uniform `N`-cell
partition (`1 ≤ N`, `a ≤ b`). -/
theorem sum_cellGauss_eq_integral_of_cellPoly {a b : ℝ} {N k : ℕ} (hab : a ≤ b) (hN : 1 ≤ N)
    {g : ℝ → ℝ}
    (hpoly : ∀ i : Fin N, ∃ P : ℝ[X], P.natDegree ≤ 2 * k + 1 ∧
      ∀ z ∈ Icc (FiniteElement.uniformMeshNode a b N i.val)
        (FiniteElement.uniformMeshNode a b N (i.val + 1)), g z = P.eval z) :
    ∑ i : Fin N, ∑ p : Fin (k + 1),
      cellGaussWeight a b N k p * g (cellGaussNode a b N k i p) = ∫ z in a..b, g z := by
  have hL : FiniteElement.uniformMeshNode a b N 0 = a :=
    FiniteElement.uniformMeshNode_zero a b N
  have hR : FiniteElement.uniformMeshNode a b N N = b :=
    FiniteElement.uniformMeshNode_last a b hN
  have hstep : 0 ≤ (b - a) / (N : ℝ) := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg N)
  have hg_int : ∀ i < N, IntervalIntegrable g volume
      (FiniteElement.uniformMeshNode a b N i)
      (FiniteElement.uniformMeshNode a b N (i + 1)) := by
    intro i hi
    obtain ⟨P, _, hPeq⟩ := hpoly ⟨i, hi⟩
    have hcell_le : FiniteElement.uniformMeshNode a b N i ≤
        FiniteElement.uniformMeshNode a b N (i + 1) := by
      rw [FiniteElement.uniformMeshNode_succ]; linarith
    refine ((poly_eval_continuous P).continuousOn.congr fun z hzu ↦ ?_).intervalIntegrable
    rw [uIcc_of_le hcell_le] at hzu
    exact hPeq z hzu
  have hs := (sum_intervalIntegral_nodes (FiniteElement.uniformMeshNode a b N) N hg_int).symm
  rw [hL, hR] at hs
  rw [hs]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨P, hPdeg, hPeq⟩ := hpoly i
  have hnode_mem : ∀ p : Fin (k + 1), cellGaussNode a b N k i p ∈
      Icc (FiniteElement.uniformMeshNode a b N i.val)
        (FiniteElement.uniformMeshNode a b N (i.val + 1)) := by
    intro p
    have hp_mem := Set.Ioo_subset_Icc_self (Quadrature.gaussLegendreUnitNodes_mem_Ioo k p)
    rw [cellGaussNode_apply, FiniteElement.uniformMeshNode_succ]
    refine ⟨by linarith [mul_nonneg hstep hp_mem.1], ?_⟩
    have hle : ((b - a) / (N : ℝ)) * Quadrature.gaussLegendreUnitNodes k p ≤
        ((b - a) / (N : ℝ)) * 1 := mul_le_mul_of_nonneg_left hp_mem.2 hstep
    linarith
  have hsum_eq : ∑ p : Fin (k + 1), cellGaussWeight a b N k p * g (cellGaussNode a b N k i p) =
      ∑ p : Fin (k + 1), cellGaussWeight a b N k p * P.eval (cellGaussNode a b N k i p) :=
    Finset.sum_congr rfl fun p _ ↦ by rw [hPeq _ (hnode_mem p)]
  rw [hsum_eq, sum_cellGaussWeight_poly i hPdeg]
  have hcell_le : FiniteElement.uniformMeshNode a b N i.val ≤
      FiniteElement.uniformMeshNode a b N (i.val + 1) := by
    rw [FiniteElement.uniformMeshNode_succ]; linarith
  refine intervalIntegral.integral_congr fun z hzu ↦ ?_
  rw [uIcc_of_le hcell_le] at hzu
  exact (hPeq z hzu).symm

/-- Directional $x$-advection CSLDG operator $\mathcal{S}_{\mathbf{f}}^h(\Delta t)$: advances
`fOld` to `fStar ∈ TensorPolyDG` so that at every velocity Gauss–Legendre node `v_{i, p}`,
`x ↦ fStar x v_{i, p}` satisfies the 1D CSLDG weak form with constant velocity `v_{i, p}` and
exact backward characteristic `X(x, s, τ) = x + v_{i, p} * (τ - s)` over `[t0, t0 + dt]`. -/
def IsCSLDGStepX (xL xR vMin vMax : ℝ) (Nx Nv k : ℕ) (t0 dt : ℝ)
    (fOld fStar : ℝ → ℝ → ℝ) : Prop :=
  TensorPolyDG xL xR vMin vMax Nx Nv k fStar ∧
    ∀ i : Fin Nv, ∀ p : Fin (k + 1),
      let vip := cellGaussNode vMin vMax Nv k i p
      IsCSLDGStep1D (fun _ ↦ vip) xL xR Nx k t0 (t0 + dt)
        (fun x s τ ↦ x + vip * (τ - s))
        (fun x ↦ fOld x vip) (fun x ↦ fStar x vip)

theorem isCSLDGStepX_def (xL xR vMin vMax : ℝ) (Nx Nv k : ℕ) (t0 dt : ℝ)
    (fOld fStar : ℝ → ℝ → ℝ) :
    IsCSLDGStepX xL xR vMin vMax Nx Nv k t0 dt fOld fStar =
      (TensorPolyDG xL xR vMin vMax Nx Nv k fStar ∧
        ∀ i : Fin Nv, ∀ p : Fin (k + 1),
          let vip := cellGaussNode vMin vMax Nv k i p
          IsCSLDGStep1D (fun _ ↦ vip) xL xR Nx k t0 (t0 + dt)
            (fun x s τ ↦ x + vip * (τ - s))
            (fun x ↦ fOld x vip) (fun x ↦ fStar x vip)) := rfl

@[simp, grind =]
theorem isCSLDGStepX_iff (xL xR vMin vMax : ℝ) (Nx Nv k : ℕ) (t0 dt : ℝ)
    (fOld fStar : ℝ → ℝ → ℝ) :
    IsCSLDGStepX xL xR vMin vMax Nx Nv k t0 dt fOld fStar ↔
      TensorPolyDG xL xR vMin vMax Nx Nv k fStar ∧
        ∀ i : Fin Nv, ∀ p : Fin (k + 1),
          let vip := cellGaussNode vMin vMax Nv k i p
          IsCSLDGStep1D (fun _ ↦ vip) xL xR Nx k t0 (t0 + dt)
            (fun x s τ ↦ x + vip * (τ - s))
            (fun x ↦ fOld x vip) (fun x ↦ fStar x vip) := Iff.rfl

/-- Directional $v$-advection CSLDG operator $\mathcal{S}_{\mathbf{E}}^h(\Delta t)$: given frozen
electric-field values `dphiX x` (`= ∂_x φ`), advances `fStar` to `fNew ∈ TensorPolyDG` so that at
every spatial Gauss–Legendre node `x_{j, q}`, `v ↦ fNew x_{j, q} v` satisfies the 1D CSLDG weak
form with constant velocity `dphiX x_{j, q}` and exact backward characteristic
`V(v, s, τ) = v + dphiX x_{j, q} * (τ - s)`. -/
def IsCSLDGStepV (xL xR vMin vMax : ℝ) (Nx Nv k : ℕ) (t0 dt : ℝ)
    (dphiX : ℝ → ℝ) (fStar fNew : ℝ → ℝ → ℝ) : Prop :=
  TensorPolyDG xL xR vMin vMax Nx Nv k fNew ∧
    ∀ j : Fin Nx, ∀ q : Fin (k + 1),
      let xjq := cellGaussNode xL xR Nx k j q
      IsCSLDGStep1D (fun _ ↦ dphiX xjq) vMin vMax Nv k t0 (t0 + dt)
        (fun v s τ ↦ v + dphiX xjq * (τ - s))
        (fun v ↦ fStar xjq v) (fun v ↦ fNew xjq v)

theorem isCSLDGStepV_def (xL xR vMin vMax : ℝ) (Nx Nv k : ℕ) (t0 dt : ℝ)
    (dphiX : ℝ → ℝ) (fStar fNew : ℝ → ℝ → ℝ) :
    IsCSLDGStepV xL xR vMin vMax Nx Nv k t0 dt dphiX fStar fNew =
      (TensorPolyDG xL xR vMin vMax Nx Nv k fNew ∧
        ∀ j : Fin Nx, ∀ q : Fin (k + 1),
          let xjq := cellGaussNode xL xR Nx k j q
          IsCSLDGStep1D (fun _ ↦ dphiX xjq) vMin vMax Nv k t0 (t0 + dt)
            (fun v s τ ↦ v + dphiX xjq * (τ - s))
            (fun v ↦ fStar xjq v) (fun v ↦ fNew xjq v)) := rfl

@[simp, grind =]
theorem isCSLDGStepV_iff (xL xR vMin vMax : ℝ) (Nx Nv k : ℕ) (t0 dt : ℝ)
    (dphiX : ℝ → ℝ) (fStar fNew : ℝ → ℝ → ℝ) :
    IsCSLDGStepV xL xR vMin vMax Nx Nv k t0 dt dphiX fStar fNew ↔
      TensorPolyDG xL xR vMin vMax Nx Nv k fNew ∧
        ∀ j : Fin Nx, ∀ q : Fin (k + 1),
          let xjq := cellGaussNode xL xR Nx k j q
          IsCSLDGStep1D (fun _ ↦ dphiX xjq) vMin vMax Nv k t0 (t0 + dt)
            (fun v s τ ↦ v + dphiX xjq * (τ - s))
            (fun v ↦ fStar xjq v) (fun v ↦ fNew xjq v) := Iff.rfl

/-- One time step of AP-CSLDG-1 (Lie splitting): `apCsldg1Step Sf SE dt f = SE dt (Sf dt f)`. -/
def apCsldg1Step {X : Type*} (Sf SE : ℝ → X → X) (dt : ℝ) (f : X) : X :=
  strangCombinedInteriorStep Sf SE dt f

theorem apCsldg1Step_def {X : Type*} (Sf SE : ℝ → X → X) (dt : ℝ) (f : X) :
    apCsldg1Step Sf SE dt f = SE dt (Sf dt f) := rfl

@[simp, grind =]
theorem apCsldg1Step_apply {X : Type*} (Sf SE : ℝ → X → X) (dt : ℝ) (f : X) :
    apCsldg1Step Sf SE dt f = SE dt (Sf dt f) := rfl

/-- One time step of AP-CSLDG-2 (Strang splitting):
`apCsldg2Step Sf SE dt f = Sf (dt / 2) (SE dt (Sf (dt / 2) f))`, expressed via
`strangSplitStep`. -/
def apCsldg2Step {X : Type*} (Sf SE : ℝ → X → X) (dt : ℝ) (f : X) : X :=
  strangSplitStep Sf SE dt f

theorem apCsldg2Step_def {X : Type*} (Sf SE : ℝ → X → X) (dt : ℝ) (f : X) :
    apCsldg2Step Sf SE dt f = Sf (dt / 2) (SE dt (Sf (dt / 2) f)) := rfl

@[simp, grind =]
theorem apCsldg2Step_apply {X : Type*} (Sf SE : ℝ → X → X) (dt : ℝ) (f : X) :
    apCsldg2Step Sf SE dt f = Sf (dt / 2) (SE dt (Sf (dt / 2) f)) := rfl

/-- Particle-load conservation of the $x$-advection CSLDG operator $\mathcal{S}_{\mathbf{f}}^h$. -/
theorem csldgStepX_mass_conservation {xL xR vMin vMax : ℝ} {Nx Nv k : ℕ}
    (hx : xL ≤ xR) (hv : vMin ≤ vMax) (hNx : 1 ≤ Nx) (hNv : 1 ≤ Nv)
    {t0 dt : ℝ} {fOld fStar : ℝ → ℝ → ℝ}
    (hfOld_dg : TensorPolyDG xL xR vMin vMax Nx Nv k fOld)
    (hfOld_per_x : ∀ v, Function.Periodic (fun x ↦ fOld x v) (xR - xL))
    (hfOld_int : ∀ v a b, IntervalIntegrable (fun x ↦ fOld x v) volume a b)
    (hfStar_int_x : ∀ v a b, IntervalIntegrable (fun x ↦ fStar x v) volume a b)
    (hstepX : IsCSLDGStepX xL xR vMin vMax Nx Nv k t0 dt fOld fStar) :
    (∫ v in vMin..vMax, ∫ x in xL..xR, fStar x v) =
      ∫ v in vMin..vMax, ∫ x in xL..xR, fOld x v := by
  have hk_le : k ≤ 2 * k + 1 := by omega
  have h_x_slice : ∀ i : Fin Nv, ∀ p : Fin (k + 1),
      (∫ x in xL..xR, fStar x (cellGaussNode vMin vMax Nv k i p)) =
        ∫ x in xL..xR, fOld x (cellGaussNode vMin vMax Nv k i p) := by
    intro i p
    set vip := cellGaussNode vMin vMax Nv k i p
    exact csldg1d_global_mass_conservation hNx (by ring) (hfOld_per_x vip)
      (hfOld_int vip) (hfStar_int_x vip) (hstepX.2 i p)
  have hStar_poly_v : ∀ i : Fin Nv, ∃ P : ℝ[X], P.natDegree ≤ 2 * k + 1 ∧
      ∀ v ∈ Icc (FiniteElement.uniformMeshNode vMin vMax Nv i.val)
        (FiniteElement.uniformMeshNode vMin vMax Nv (i.val + 1)),
        (∫ x in xL..xR, fStar x v) = P.eval v := by
    intro i
    obtain ⟨P, hPdeg, hP⟩ := exists_poly_integral_x_of_tensorPolyDG hx hNx hstepX.1 i
    exact ⟨P, hPdeg.trans hk_le, hP⟩
  have hOld_poly_v : ∀ i : Fin Nv, ∃ P : ℝ[X], P.natDegree ≤ 2 * k + 1 ∧
      ∀ v ∈ Icc (FiniteElement.uniformMeshNode vMin vMax Nv i.val)
        (FiniteElement.uniformMeshNode vMin vMax Nv (i.val + 1)),
        (∫ x in xL..xR, fOld x v) = P.eval v := by
    intro i
    obtain ⟨P, hPdeg, hP⟩ := exists_poly_integral_x_of_tensorPolyDG hx hNx hfOld_dg i
    exact ⟨P, hPdeg.trans hk_le, hP⟩
  rw [← sum_cellGauss_eq_integral_of_cellPoly hv hNv hStar_poly_v,
    ← sum_cellGauss_eq_integral_of_cellPoly hv hNv hOld_poly_v]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ by rw [h_x_slice i p]

/-- Particle-load conservation of the $v$-advection CSLDG operator $\mathcal{S}_{\mathbf{E}}^h$. -/
theorem csldgStepV_mass_conservation {xL xR vMin vMax : ℝ} {Nx Nv k : ℕ}
    (hx : xL ≤ xR) (hv : vMin ≤ vMax) (hNx : 1 ≤ Nx) (hNv : 1 ≤ Nv)
    {t0 dt : ℝ} {dphiX : ℝ → ℝ} {fStar fNew : ℝ → ℝ → ℝ}
    (hfStar_dg : TensorPolyDG xL xR vMin vMax Nx Nv k fStar)
    (hfStar_per_v : ∀ x, Function.Periodic (fun v ↦ fStar x v) (vMax - vMin))
    (hfStar_int_v : ∀ x a b, IntervalIntegrable (fun v ↦ fStar x v) volume a b)
    (hfNew_int_v : ∀ x a b, IntervalIntegrable (fun v ↦ fNew x v) volume a b)
    (hstepV : IsCSLDGStepV xL xR vMin vMax Nx Nv k t0 dt dphiX fStar fNew) :
    (∫ x in xL..xR, ∫ v in vMin..vMax, fNew x v) =
      ∫ x in xL..xR, ∫ v in vMin..vMax, fStar x v := by
  have hk_le : k ≤ 2 * k + 1 := by omega
  have h_v_slice : ∀ j : Fin Nx, ∀ q : Fin (k + 1),
      (∫ v in vMin..vMax, fNew (cellGaussNode xL xR Nx k j q) v) =
        ∫ v in vMin..vMax, fStar (cellGaussNode xL xR Nx k j q) v := by
    intro j q
    set xjq := cellGaussNode xL xR Nx k j q
    exact csldg1d_global_mass_conservation hNv (by ring) (hfStar_per_v xjq)
      (hfStar_int_v xjq) (hfNew_int_v xjq) (hstepV.2 j q)
  have hNew_poly_x : ∀ j : Fin Nx, ∃ P : ℝ[X], P.natDegree ≤ 2 * k + 1 ∧
      ∀ x ∈ Icc (FiniteElement.uniformMeshNode xL xR Nx j.val)
        (FiniteElement.uniformMeshNode xL xR Nx (j.val + 1)),
        (∫ v in vMin..vMax, fNew x v) = P.eval x := by
    intro j
    obtain ⟨P, hPdeg, hP⟩ := exists_poly_integral_v_of_tensorPolyDG hv hNv hstepV.1 j
    exact ⟨P, hPdeg.trans hk_le, hP⟩
  have hStar_poly_x : ∀ j : Fin Nx, ∃ P : ℝ[X], P.natDegree ≤ 2 * k + 1 ∧
      ∀ x ∈ Icc (FiniteElement.uniformMeshNode xL xR Nx j.val)
        (FiniteElement.uniformMeshNode xL xR Nx (j.val + 1)),
        (∫ v in vMin..vMax, fStar x v) = P.eval x := by
    intro j
    obtain ⟨P, hPdeg, hP⟩ := exists_poly_integral_v_of_tensorPolyDG hv hNv hfStar_dg j
    exact ⟨P, hPdeg.trans hk_le, hP⟩
  rw [← sum_cellGauss_eq_integral_of_cellPoly hx hNx hNew_poly_x,
    ← sum_cellGauss_eq_integral_of_cellPoly hx hNx hStar_poly_x]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun q _ ↦ by rw [h_v_slice j q]

/-- Global particle-load conservation for AP-CSLDG-1: for `fOld` in
`TensorPolyDG xL xR vMin vMax Nx Nv k`, if `fStar` is produced by `IsCSLDGStepX` (under spatial
`(xR - xL)`-periodicity) and `fNew` is produced by `IsCSLDGStepV` (under velocity
`(vMax - vMin)`-periodicity), then the global particle load is conserved:
$$\int_{v_{\min}}^{v_{\max}} \int_{x_L}^{x_R} f_h^{n+1}(x, v) \, \mathrm{d}x \, \mathrm{d}v =
  \int_{v_{\min}}^{v_{\max}} \int_{x_L}^{x_R} f_h^n(x, v) \, \mathrm{d}x \, \mathrm{d}v.$$ -/
theorem apCsldg1_particle_load_conservation {xL xR vMin vMax : ℝ} {Nx Nv k : ℕ}
    (hx : xL ≤ xR) (hv : vMin ≤ vMax) (hNx : 1 ≤ Nx) (hNv : 1 ≤ Nv)
    {t0 dt : ℝ} {dphiX : ℝ → ℝ} {fOld fStar fNew : ℝ → ℝ → ℝ}
    (hfOld_dg : TensorPolyDG xL xR vMin vMax Nx Nv k fOld)
    (hfOld_per_x : ∀ v, Function.Periodic (fun x ↦ fOld x v) (xR - xL))
    (hfStar_per_v : ∀ x, Function.Periodic (fun v ↦ fStar x v) (vMax - vMin))
    (hfOld_int : ∀ v a b, IntervalIntegrable (fun x ↦ fOld x v) volume a b)
    (hfStar_int_x : ∀ v a b, IntervalIntegrable (fun x ↦ fStar x v) volume a b)
    (hfStar_int_v : ∀ x a b, IntervalIntegrable (fun v ↦ fStar x v) volume a b)
    (hfNew_int_v : ∀ x a b, IntervalIntegrable (fun v ↦ fNew x v) volume a b)
    (hstepX : IsCSLDGStepX xL xR vMin vMax Nx Nv k t0 dt fOld fStar)
    (hstepV : IsCSLDGStepV xL xR vMin vMax Nx Nv k t0 dt dphiX fStar fNew) :
    (∫ v in vMin..vMax, ∫ x in xL..xR, fNew x v) =
      ∫ v in vMin..vMax, ∫ x in xL..xR, fOld x v := by
  have hStep1 := csldgStepX_mass_conservation hx hv hNx hNv hfOld_dg hfOld_per_x hfOld_int
    hfStar_int_x hstepX
  have hStep2 := csldgStepV_mass_conservation hx hv hNx hNv hstepX.1 hfStar_per_v hfStar_int_v
    hfNew_int_v hstepV
  rw [integral_comm_of_tensorPolyDG hx hv hNx hNv hstepV.1, hStep2,
    ← integral_comm_of_tensorPolyDG hx hv hNx hNv hstepX.1, hStep1]

/-- Global particle-load conservation for AP-CSLDG-2 (Strang splitting): composing a half-step
`IsCSLDGStepX (dt / 2)`, a full velocity step `IsCSLDGStepV dt`, and a second half-step
`IsCSLDGStepX (dt / 2)` preserves the total phase-space integral. -/
theorem apCsldg2_particle_load_conservation {xL xR vMin vMax : ℝ} {Nx Nv k : ℕ}
    (hx : xL ≤ xR) (hv : vMin ≤ vMax) (hNx : 1 ≤ Nx) (hNv : 1 ≤ Nv)
    {t0 dt : ℝ} {dphiX : ℝ → ℝ} {fOld fStar fStar2 fNew : ℝ → ℝ → ℝ}
    (hfOld_dg : TensorPolyDG xL xR vMin vMax Nx Nv k fOld)
    (hfOld_per_x : ∀ v, Function.Periodic (fun x ↦ fOld x v) (xR - xL))
    (hfStar_per_v : ∀ x, Function.Periodic (fun v ↦ fStar x v) (vMax - vMin))
    (hfStar2_per_x : ∀ v, Function.Periodic (fun x ↦ fStar2 x v) (xR - xL))
    (hfOld_int : ∀ v a b, IntervalIntegrable (fun x ↦ fOld x v) volume a b)
    (hfStar_int_x : ∀ v a b, IntervalIntegrable (fun x ↦ fStar x v) volume a b)
    (hfStar_int_v : ∀ x a b, IntervalIntegrable (fun v ↦ fStar x v) volume a b)
    (hfStar2_int_v : ∀ x a b, IntervalIntegrable (fun v ↦ fStar2 x v) volume a b)
    (hfStar2_int_x : ∀ v a b, IntervalIntegrable (fun x ↦ fStar2 x v) volume a b)
    (hfNew_int_x : ∀ v a b, IntervalIntegrable (fun x ↦ fNew x v) volume a b)
    (hstepX1 : IsCSLDGStepX xL xR vMin vMax Nx Nv k t0 (dt / 2) fOld fStar)
    (hstepV : IsCSLDGStepV xL xR vMin vMax Nx Nv k t0 dt dphiX fStar fStar2)
    (hstepX2 : IsCSLDGStepX xL xR vMin vMax Nx Nv k (t0 + dt / 2) (dt / 2) fStar2 fNew) :
    (∫ v in vMin..vMax, ∫ x in xL..xR, fNew x v) =
      ∫ v in vMin..vMax, ∫ x in xL..xR, fOld x v := by
  have h1 := csldgStepX_mass_conservation hx hv hNx hNv hfOld_dg hfOld_per_x hfOld_int
    hfStar_int_x hstepX1
  have h2 := csldgStepV_mass_conservation hx hv hNx hNv hstepX1.1 hfStar_per_v hfStar_int_v
    hfStar2_int_v hstepV
  have h3 := csldgStepX_mass_conservation hx hv hNx hNv hstepV.1 hfStar2_per_x hfStar2_int_x
    hfNew_int_x hstepX2
  rw [h3, integral_comm_of_tensorPolyDG hx hv hNx hNv hstepV.1, h2,
    ← integral_comm_of_tensorPolyDG hx hv hNx hNv hstepX1.1, h1]

/-! ### Concrete non-vacuity witnesses for CSLDG steps -/

/-- Exact 1D CSLDG shift step for a constant profile `u(x) = c₀` under constant speed `a`:
when the upstream characteristic flow is `X x s τ = x + a * (τ - s)`, any smooth adjoint test
function `psi` solving the adjoint transport equation with `psi x t0 = Psi (x + a * (t1 - t0))`
satisfies the exact change-of-variables conservation identity. -/
theorem isCSLDGStep1D_const_speed_const_profile (a domL domR c₀ : ℝ) (N k : ℕ) (t0 t1 : ℝ) :
    IsCSLDGStep1D (fun _ ↦ a) domL domR N k t0 t1
      (fun x s τ ↦ x + a * (τ - s)) (fun _ ↦ c₀) (fun _ ↦ c₀) := by
  refine ⟨piecewisePolyDG_const domL domR c₀ N k, fun j Psi _ psi _ hpsi0 ↦ ?_⟩
  simp_rw [hpsi0]
  have hshift := intervalIntegral.integral_comp_add_right
    (fun y ↦ c₀ * Psi y) (a * (t1 - t0))
    (a := FiniteElement.uniformMeshNode domL domR N j.val + a * (t0 - t1))
    (b := FiniteElement.uniformMeshNode domL domR N (j.val + 1) + a * (t0 - t1))
  have ha1 : FiniteElement.uniformMeshNode domL domR N j.val + a * (t0 - t1) +
      a * (t1 - t0) = FiniteElement.uniformMeshNode domL domR N j.val := by ring
  have hb1 : FiniteElement.uniformMeshNode domL domR N (j.val + 1) + a * (t0 - t1) +
      a * (t1 - t0) = FiniteElement.uniformMeshNode domL domR N (j.val + 1) := by ring
  rw [ha1, hb1] at hshift
  exact hshift.symm

/-- Non-constant 1D CSLDG shift witness: for any constant speed `a` and shift `s = a * (t1 - t0)`,
a non-constant linear profile `uOld(x) = x` shifted to `uNew(x) = x - a * (t1 - t0)` belongs to
`PiecewisePolyDG domL domR N k` (`1 ≤ k`) and satisfies the exact 1D CSLDG weak form. -/
theorem isCSLDGStep1D_linear_shift_witness (a domL domR : ℝ) (N k : ℕ) (hk : 1 ≤ k) (t0 t1 : ℝ) :
    IsCSLDGStep1D (fun _ ↦ a) domL domR N k t0 t1
      (fun x s τ ↦ x + a * (τ - s))
      (fun x ↦ x) (fun x ↦ x - a * (t1 - t0)) := by
  refine ⟨fun _ ↦ ⟨Polynomial.X - Polynomial.C (a * (t1 - t0)), ?_, fun x _ ↦ by simp⟩,
    fun j Psi _ psi _ hpsi0 ↦ ?_⟩
  · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · simpa only [Polynomial.natDegree_X] using hk
    · simp only [Polynomial.natDegree_C, Nat.zero_le]
  · simp_rw [hpsi0]
    have hshift := intervalIntegral.integral_comp_add_right
      (fun y ↦ (y - a * (t1 - t0)) * Psi y) (a * (t1 - t0))
      (a := FiniteElement.uniformMeshNode domL domR N j.val + a * (t0 - t1))
      (b := FiniteElement.uniformMeshNode domL domR N (j.val + 1) + a * (t0 - t1))
    have ha1 : FiniteElement.uniformMeshNode domL domR N j.val + a * (t0 - t1) +
        a * (t1 - t0) = FiniteElement.uniformMeshNode domL domR N j.val := by ring
    have hb1 : FiniteElement.uniformMeshNode domL domR N (j.val + 1) + a * (t0 - t1) +
        a * (t1 - t0) = FiniteElement.uniformMeshNode domL domR N (j.val + 1) := by ring
    rw [ha1, hb1] at hshift
    simpa [add_sub_cancel_right] using hshift.symm

/-- Joint intended-domain non-vacuity witness for `IsCSLDGStepX` and `IsCSLDGStepV` on a
multi-cell phase-space mesh (`Nx = 4, Nv = 4, k = 2`) with nontrivial electric field
`dphiX x = Real.sin x`. -/
theorem isCSLDGStepX_and_V_const_witness (c₀ t0 dt : ℝ) :
    IsCSLDGStepX 0 (2 * Real.pi) (-5) 5 4 4 2 t0 dt (fun _ _ ↦ c₀) (fun _ _ ↦ c₀) ∧
      IsCSLDGStepV 0 (2 * Real.pi) (-5) 5 4 4 2 t0 dt Real.sin (fun _ _ ↦ c₀) (fun _ _ ↦ c₀) := by
  refine ⟨⟨tensorPolyDG_const 0 (2 * Real.pi) (-5) 5 c₀ 4 4 2, fun i p ↦
    isCSLDGStep1D_const_speed_const_profile _ 0 (2 * Real.pi) c₀ 4 2 t0 (t0 + dt)⟩,
    ⟨tensorPolyDG_const 0 (2 * Real.pi) (-5) 5 c₀ 4 4 2, fun j q ↦
    isCSLDGStep1D_const_speed_const_profile _ (-5) 5 c₀ 4 2 t0 (t0 + dt)⟩⟩

end Papers.arxiv_2510_15854

end
