/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bisna Mary Eldo, Sarbendu Rakshit, Naoki
   Masuda, "Dimensional reduction of dynamical systems on graphons", arXiv:2503.17268,
   https://arxiv.org/abs/2503.17268. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17268.Defs
public import Papers.arxiv_2503_17268.ExistenceBoundedness

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.ODE.Gronwall.Interior
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Continuum Limit, Weak Solutions, and Galerkin Equivalence (Section 3.2–3.3)

This module formalizes the convergence of finite-network dynamical systems to the graphon
continuum limit and the equivalence between Galerkin approximations and the induced finite-network
ODEs in *Dimensional reduction of dynamical systems on graphons* (`arXiv:2503.17268v2`; see
`InvariantConvergence.lean` for the bounded-domain invariant-set versions matching v2
Assumptions 1–2).

## Main declarations

- **Equipartition $L^2(I)$ projection**: `cellAvgStep`, `cellAvgStepLp`,
  `cellAvgStep_eq_inner_div`, `inner_cellAvgStepLp_stepFunLp`, `norm_cellAvgStepLp_le`,
  `tendsto_cellAvgStepLp_L2`.
- **Induced step graphon convergence**: `integral_sq_inducedStepGraphon_sub_le`,
  `inducedStepGraphon_tendsto_L2`, `tendsto_inducedStepGraphon_toLp`,
  `ae_tendsto_inducedStepGraphon_of_aeContinuous`.
- **Finite-network solutions and continuum limit**: `finiteNetworkRHS_lipschitzWith`,
  `finiteNetworkSolution`, `isFiniteNetworkSolution_finiteNetworkSolution`,
  `isGraphonSolution_stepFunLp_finiteNetworkSolution`, `lpTopToTwo`, `graphonSolution_lpTopToTwo`,
  `norm_graphonRHSLp_sub_graphonRHSLp_le_coupling`, `lemma_1_convergence`,
  `theorem_3_convergence`, `theorem_3_convergence_cellAvg`.
- **Weak solution bridge and Galerkin equivalence**: `isWeakSolution_of_isGraphonSolution`,
  `inner_graphonRHSLp_stepFunLp_single`, `theorem_4_galerkin_equiv`,
  `theorem_4_galerkin_equiv_deriv`, `galerkin_unnormalized_counterexample`.

## Source correspondence

- `arXiv_v2.tex` (`arXiv:2503.17268v2`):
  - Section 3.2, Appendix A,
    and Appendix B: `lemma_1_convergence`,
    `inducedStepGraphon_tendsto_L2` (`\eqref{eq:step_graphon_cgs}`),
    `theorem_3_convergence` (`\label{thm:convergence}`, v2 Theorem 2).
  - Section 3.3: Definition 1 `isWeakSolution_of_isGraphonSolution`, `cellAvgStep_eq_inner_div`
    (`\eqref{eq_19a}`, `\eqref{eq_20b}`), and
    `theorem_4_galerkin_equiv` (`\eqref{eq_19}`, `\eqref{eq:galerkin_approx}`, v2 Theorem 3).

## Formalization notes

- Mean-field $1/N$ scaling in `\eqref{eq_20}`: `theorem_4_galerkin_equiv` establishes equivalence
  with the $1/N$-normalized `finiteNetworkRHS` (matching `\eqref{eq_1}` in `arXiv_v2.tex`),
  whereas `galerkin_unnormalized_counterexample` refutes literal unnormalized `\eqref{eq_20}`
  without $1/N$.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.DenseGraphLimits TauCeti.unitInterval
open scoped ENNReal InnerProductSpace NNReal Topology unitInterval

namespace Papers.arxiv_2503_17268

/-! ### 1. Equipartition Cell-Average Projection and $L^2(I)$ Convergence -/

section CellAverageProjection

private lemma measurableSet_cellFin_singleton (N : ℕ) [NeZero N] (i : Fin N) :
    MeasurableSet (cellFin N ⁻¹' {i}) := by
  rw [preimage_cellFin_singleton]
  exact measurableSet_preimage_cellIdx N (i : ℕ)

private lemma volume_real_cellFin_singleton (N : ℕ) [NeZero N] (i : Fin N) :
    (volume : Measure I).real (cellFin N ⁻¹' {i}) = (N : ℝ)⁻¹ := by
  rw [measureReal_def, preimage_cellFin_singleton, volume_preimage_cellIdx i.isLt,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]

private lemma pairwiseDisjoint_cellFin (N : ℕ) [NeZero N] :
    ((Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint
      (fun i ↦ cellFin N ⁻¹' {i}) := by
  intro i _ j _ hij
  rw [Function.onFun, Set.disjoint_left]
  intro y hyi hyj
  exact hij ((Set.mem_singleton_iff.mp hyi).symm.trans (Set.mem_singleton_iff.mp hyj))

private lemma iUnion_cellFin (N : ℕ) [NeZero N] :
    (⋃ i ∈ (Finset.univ : Finset (Fin N)), cellFin N ⁻¹' {i}) = Set.univ := by
  ext y
  simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_preimage, Set.mem_singleton_iff,
    exists_true_left, Set.mem_univ, iff_true]
  exact ⟨cellFin N y, rfl⟩

private lemma dist_le_inv_of_cellFin_eq {N : ℕ} [NeZero N] {y y' : I}
    (h : cellFin N y = cellFin N y') : dist y y' ≤ (N : ℝ)⁻¹ := by
  have hidx : cellIdx N y = cellIdx N y' := by
    rw [← coe_cellFin (m := N) y, ← coe_cellFin (m := N) y', h]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hy1 := cellIdx_div_le N y
  have hy2 := le_cellIdx_add_one_div (NeZero.pos N) y
  have hy'1 : (cellIdx N y : ℝ) / N ≤ (y' : ℝ) := hidx ▸ cellIdx_div_le N y'
  have hy'2 : (y' : ℝ) ≤ ((cellIdx N y : ℝ) + 1) / N :=
    hidx ▸ le_cellIdx_add_one_div (NeZero.pos N) y'
  rw [Subtype.dist_eq, Real.dist_eq, abs_le]
  have hdiv : ((cellIdx N y : ℝ) + 1) / N - (cellIdx N y : ℝ) / N = (N : ℝ)⁻¹ := by
    field_simp [hN_pos.ne']; ring
  constructor <;> linarith

private lemma dist_lt_of_cellFin_eq {N : ℕ} {δ : ℝ} (hδ : ((N : ℝ) + 1)⁻¹ < δ) {y y' : I}
    (h : cellFin (N + 1) y = cellFin (N + 1) y') : dist y y' < δ := by
  have h1 : dist y y' ≤ ((N + 1 : ℕ) : ℝ)⁻¹ := dist_le_inv_of_cellFin_eq h
  have h2 : ((N + 1 : ℕ) : ℝ)⁻¹ = ((N : ℝ) + 1)⁻¹ := by push_cast; rfl
  linarith

/-- Equipartition cell-average vector `(N : ℝ) * ∫ y in I_{N,i}, g y` on `Fin N`. -/
def cellAvgStep (N : ℕ) [NeZero N] (g : I → ℝ) (i : Fin N) : ℝ :=
  (N : ℝ) * ∫ y in cellFin N ⁻¹' {i}, g y

theorem cellAvgStep_def (N : ℕ) [NeZero N] (g : I → ℝ) :
    cellAvgStep N g = fun i ↦ (N : ℝ) * ∫ y in cellFin N ⁻¹' {i}, g y := by
  funext i; rw [cellAvgStep]

theorem cellAvgStep_apply (N : ℕ) [NeZero N] (g : I → ℝ) (i : Fin N) :
    cellAvgStep N g i = (N : ℝ) * ∫ y in cellFin N ⁻¹' {i}, g y := by
  rw [cellAvgStep]

/-- Piecewise-constant $L^2(I)$ orthogonal projection onto `span { χ_{I_{N,i}} }`. -/
def cellAvgStepLp (N : ℕ) [NeZero N] (g : Lp ℝ 2 (volume : Measure I)) :
    Lp ℝ 2 (volume : Measure I) :=
  stepFunLp 2 (cellAvgStep N g)

theorem cellAvgStepLp_def (N : ℕ) [NeZero N] (g : Lp ℝ 2 (volume : Measure I)) :
    cellAvgStepLp N g = stepFunLp 2 (cellAvgStep N g) := by
  rw [cellAvgStepLp]

private lemma inner_stepFunLp_single_self (N : ℕ) [NeZero N] (i : Fin N) :
    ⟪stepFunLp 2 (Pi.single i (1 : ℝ)), stepFunLp 2 (Pi.single i (1 : ℝ))⟫_ℝ = (N : ℝ)⁻¹ := by
  classical
  rw [inner_stepFunLp_eq, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]

private lemma inner_lp_stepFunLp_single (N : ℕ) [NeZero N]
    (g : Lp ℝ 2 (volume : Measure I)) (i : Fin N) :
    ⟪g, stepFunLp 2 (Pi.single i (1 : ℝ))⟫_ℝ = ∫ y in cellFin N ⁻¹' {i}, (g : I → ℝ) y := by
  classical
  rw [L2.inner_def]
  have hcongr : ∫ y : I, ⟪(g : I → ℝ) y, (stepFunLp 2 (Pi.single i (1 : ℝ)) : I → ℝ) y⟫_ℝ =
      ∫ y : I, (cellFin N ⁻¹' {i}).indicator (fun y ↦ (g : I → ℝ) y) y := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_stepFunLp 2 (Pi.single i (1 : ℝ))] with y hy
    rw [hy, stepFun_apply, RCLike.inner_apply, conj_trivial]
    by_cases hyi : cellFin N y = i
    · rw [Set.indicator_of_mem hyi, hyi, Pi.single_eq_same, one_mul]
    · rw [Set.indicator_of_notMem hyi, Pi.single_eq_of_ne hyi, zero_mul]
  rw [hcongr, integral_indicator (measurableSet_cellFin_singleton N i)]

/-- Projection formula `\eqref{eq_19a}` / `\eqref{eq_20b}`:
`cellAvgStep N g i = ⟪g, χ_{I_{N,i}}⟫ / ⟪χ_{I_{N,i}}, χ_{I_{N,i}}⟫`. -/
theorem cellAvgStep_eq_inner_div (N : ℕ) [NeZero N]
    (g : Lp ℝ 2 (volume : Measure I)) (i : Fin N) :
    cellAvgStep N g i =
      ⟪g, stepFunLp 2 (Pi.single i (1 : ℝ))⟫_ℝ /
        ⟪stepFunLp 2 (Pi.single i (1 : ℝ)), stepFunLp 2 (Pi.single i (1 : ℝ))⟫_ℝ := by
  rw [cellAvgStep_apply, inner_lp_stepFunLp_single, inner_stepFunLp_single_self, div_inv_eq_mul,
    mul_comm]

/-- Orthogonality of `g - cellAvgStepLp N g` to the step-function subspace
`span { χ_{I_{N,i}} }`. -/
theorem inner_cellAvgStepLp_stepFunLp (N : ℕ) [NeZero N]
    (g : Lp ℝ 2 (volume : Measure I)) (v : Fin N → ℝ) :
    ⟪g, stepFunLp 2 v⟫_ℝ = ⟪cellAvgStepLp N g, stepFunLp 2 v⟫_ℝ := by
  classical
  have hv : v = ∑ i : Fin N, v i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hstep : stepFunLp 2 v = ∑ i : Fin N, v i • stepFunLp 2 (Pi.single i (1 : ℝ)) := by
    calc stepFunLp 2 v = stepFunLpCLM 2 v := (stepFunLpCLM_apply 2 v).symm
      _ = stepFunLpCLM 2 (∑ i : Fin N, v i • Pi.single i (1 : ℝ)) := by rw [← hv]
      _ = ∑ i : Fin N, v i • stepFunLp 2 (Pi.single i (1 : ℝ)) := by simp [map_sum, map_smul]
  conv_lhs => rw [hstep, inner_sum]
  rw [cellAvgStepLp_def, inner_stepFunLp_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_right, inner_lp_stepFunLp_single, cellAvgStep_apply]
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne N)]

/-- `cellAvgStep N` recovers `u` on `stepFunLp 2 u`. -/
theorem cellAvgStep_stepFunLp (N : ℕ) [NeZero N] (u : Fin N → ℝ) :
    cellAvgStep N (stepFunLp 2 u) = u := by
  funext i
  rw [cellAvgStep_apply]
  have hcongr : ∫ y in cellFin N ⁻¹' {i}, (stepFunLp 2 u : I → ℝ) y =
      ∫ y in cellFin N ⁻¹' {i}, stepFun u y := by
    refine setIntegral_congr_ae (measurableSet_cellFin_singleton N i) ?_
    filter_upwards [coeFn_stepFunLp 2 u] with y hy _; exact hy
  rw [hcongr, setIntegral_cell_stepFun, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)), one_mul]

/-- `stepFunLp 2` is injective on `Fin N → ℝ`. -/
theorem stepFunLp_injective (N : ℕ) [NeZero N] :
    Function.Injective (stepFunLp 2 (N := N)) := fun _ _ huv ↦ by
  simpa only [Function.comp_apply, cellAvgStep_stepFunLp] using
    congrArg (cellAvgStep N ∘ (⇑)) huv

/-- Subtraction linearity of `cellAvgStepLp`. -/
theorem cellAvgStepLp_sub (N : ℕ) [NeZero N] (g h : Lp ℝ 2 (volume : Measure I)) :
    cellAvgStepLp N (g - h) = cellAvgStepLp N g - cellAvgStepLp N h := by
  rw [cellAvgStepLp_def, cellAvgStepLp_def, cellAvgStepLp_def]
  have hsub : cellAvgStep N (g - h : Lp ℝ 2 (volume : Measure I)) =
      cellAvgStep N (g : Lp ℝ 2 (volume : Measure I)) -
        cellAvgStep N (h : Lp ℝ 2 (volume : Measure I)) := by
    funext i
    rw [Pi.sub_apply, cellAvgStep_apply, cellAvgStep_apply, cellAvgStep_apply, ← mul_sub]
    congr 1
    have hcongr : ∫ y in cellFin N ⁻¹' {i},
          ((g - h : Lp ℝ 2 (volume : Measure I)) : I → ℝ) y =
        ∫ y in cellFin N ⁻¹' {i}, ((g : I → ℝ) y - (h : I → ℝ) y) := by
      refine setIntegral_congr_ae (measurableSet_cellFin_singleton N i) ?_
      filter_upwards [Lp.coeFn_sub g h] with y hy _; rw [hy, Pi.sub_apply]
    rw [hcongr, integral_sub ((Lp.memLp g).integrable one_le_two).integrableOn
      ((Lp.memLp h).integrable one_le_two).integrableOn]
  rw [hsub, ← stepFunLpCLM_apply 2, ← stepFunLpCLM_apply 2, ← stepFunLpCLM_apply 2, map_sub]

/-- Contraction bound `‖cellAvgStepLp N g‖ ≤ ‖g‖` in $L^2(I)$. -/
theorem norm_cellAvgStepLp_le (N : ℕ) [NeZero N] (g : Lp ℝ 2 (volume : Measure I)) :
    ‖cellAvgStepLp N g‖ ≤ ‖g‖ := by
  have hinner : ⟪g, cellAvgStepLp N g⟫_ℝ = ‖cellAvgStepLp N g‖ ^ 2 := by
    rw [cellAvgStepLp_def, inner_cellAvgStepLp_stepFunLp, ← cellAvgStepLp_def,
      real_inner_self_eq_norm_sq]
  have hsq : ‖cellAvgStepLp N g‖ ^ 2 ≤ ‖g‖ ^ 2 := by
    linarith [norm_sub_sq_real g (cellAvgStepLp N g), sq_nonneg ‖g - cellAvgStepLp N g‖]
  nlinarith [norm_nonneg (cellAvgStepLp N g), norm_nonneg g]

private lemma tendsto_cellAvgStepLp_continuousMap (φ : C(I, ℝ)) :
    Filter.Tendsto
      (fun N : ℕ ↦ cellAvgStepLp (N + 1) (ContinuousMap.toLp 2 (volume : Measure I) ℝ φ))
      atTop (𝓝 (ContinuousMap.toLp 2 (volume : Measure I) ℝ φ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous φ.continuous) (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hδ
  refine ⟨N₀, fun N hN ↦ ?_⟩
  let fLp : Lp ℝ 2 (volume : Measure I) := ContinuousMap.toLp 2 (volume : Measure I) ℝ φ
  have hdist_le : ((N : ℝ) + 1)⁻¹ < δ := by
    have hle : ((N : ℝ) + 1)⁻¹ ≤ ((N₀ : ℝ) + 1)⁻¹ := by gcongr
    linarith [one_div ((N₀ : ℝ) + 1)]
  have hbd : ∀ᵐ y ∂(volume : Measure I),
      ‖((cellAvgStepLp (N + 1) fLp - fLp : Lp ℝ 2 (volume : Measure I)) : I → ℝ) y‖ ≤ ε / 2 := by
    filter_upwards [Lp.coeFn_sub (cellAvgStepLp (N + 1) fLp) fLp,
      coeFn_stepFunLp 2 (cellAvgStep (N + 1) fLp),
      ContinuousMap.coeFn_toLp (p := 2) (μ := (volume : Measure I)) (𝕜 := ℝ) φ] with
      y hsub hstep hfLp
    have hstep' : (cellAvgStepLp (N + 1) fLp : I → ℝ) y =
        cellAvgStep (N + 1) fLp (cellFin (N + 1) y) := by
      rw [cellAvgStepLp_def, hstep, stepFun_apply]
    rw [hsub, Pi.sub_apply, hstep', hfLp, Real.norm_eq_abs]
    let i := cellFin (N + 1) y
    have hm := measurableSet_cellFin_singleton (N + 1) i
    have hN1_pos : (0 : ℝ) < (N + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos N)
    have hphi_int : IntegrableOn (fun y' : I ↦ φ y') (cellFin (N + 1) ⁻¹' {i}) volume :=
      (φ.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integrableOn
    have hfLp_int : ∫ y' in cellFin (N + 1) ⁻¹' {i}, (fLp : I → ℝ) y' =
        ∫ y' in cellFin (N + 1) ⁻¹' {i}, φ y' := by
      refine setIntegral_congr_ae hm ?_
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := (volume : Measure I))
        (𝕜 := ℝ) φ] with y' hy' _
      exact hy'
    have hdiff_eq : cellAvgStep (N + 1) fLp i - φ y =
        ((N + 1 : ℕ) : ℝ) * ∫ y' in cellFin (N + 1) ⁻¹' {i}, (φ y' - φ y) := by
      rw [cellAvgStep_apply, hfLp_int,
        integral_sub hphi_int (integrableOn_const (measure_ne_top _ _)), setIntegral_const,
        smul_eq_mul, volume_real_cellFin_singleton, mul_sub, ← mul_assoc,
        mul_inv_cancel₀ hN1_pos.ne', one_mul]
    rw [hdiff_eq, abs_mul, abs_of_pos hN1_pos]
    have h_abs_int : |∫ y' in cellFin (N + 1) ⁻¹' {i}, (φ y' - φ y)| ≤
        ∫ y' in cellFin (N + 1) ⁻¹' {i}, |φ y' - φ y| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y' : I ↦ φ y' - φ y)
    have h_mono : ∫ y' in cellFin (N + 1) ⁻¹' {i}, |φ y' - φ y| ≤
        ((N + 1 : ℕ) : ℝ)⁻¹ * (ε / 2) := by
      have h1 : ∫ y' in cellFin (N + 1) ⁻¹' {i}, |φ y' - φ y| ≤
          ∫ _ in cellFin (N + 1) ⁻¹' {i}, (ε / 2) :=
        setIntegral_mono_on (hphi_int.sub (integrableOn_const (measure_ne_top _ _))).norm
          (integrableOn_const (measure_ne_top _ _)) hm fun y' hy' ↦
          (hδ_prop (dist_lt_of_cellFin_eq hdist_le hy')).le
      simpa only [setIntegral_const, smul_eq_mul, volume_real_cellFin_singleton] using h1
    calc ((N + 1 : ℕ) : ℝ) * |∫ y' in cellFin (N + 1) ⁻¹' {i}, (φ y' - φ y)|
        ≤ ((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ)⁻¹ * (ε / 2)) := by
          gcongr; exact h_abs_int.trans h_mono
      _ = ε / 2 := by rw [← mul_assoc, mul_inv_cancel₀ hN1_pos.ne', one_mul]
  have hnorm : ‖cellAvgStepLp (N + 1) fLp - fLp‖ ≤ ε / 2 := by
    simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound (half_pos hε).le hbd
  rw [dist_eq_norm]; linarith

/-- $L^2(I)$ convergence of the equipartition projection: for every `g ∈ L^2(I)`,
`cellAvgStepLp (N + 1) g → g` as `N → ∞`. -/
theorem tendsto_cellAvgStepLp_L2 (g : Lp ℝ 2 (volume : Measure I)) :
    Filter.Tendsto (fun N : ℕ ↦ cellAvgStepLp (N + 1) g) atTop (𝓝 g) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hdense : DenseRange (ContinuousMap.toLp (2 : ℝ≥0∞) (volume : Measure I) ℝ) :=
    ContinuousMap.toLp_denseRange (α := I) (E := ℝ) (μ := (volume : Measure I)) (𝕜 := ℝ)
      (by norm_num)
  obtain ⟨φ, hφ⟩ := hdense.exists_dist_lt g (show 0 < ε / 3 by positivity)
  rw [dist_comm] at hφ
  let h : Lp ℝ 2 (volume : Measure I) := ContinuousMap.toLp 2 (volume : Measure I) ℝ φ
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp (tendsto_cellAvgStepLp_continuousMap φ)) (ε / 3)
    (by positivity)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have h1 : dist (cellAvgStepLp (N + 1) g) (cellAvgStepLp (N + 1) h) ≤ dist h g := by
    rw [dist_eq_norm, dist_eq_norm, ← cellAvgStepLp_sub, norm_sub_rev h g]
    exact norm_cellAvgStepLp_le (N + 1) (g - h)
  have h2 := hN₀ N hN
  calc dist (cellAvgStepLp (N + 1) g) g
      ≤ dist (cellAvgStepLp (N + 1) g) (cellAvgStepLp (N + 1) h) +
          dist (cellAvgStepLp (N + 1) h) h + dist h g := dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

end CellAverageProjection

/-! ### 2. Induced Step Graphon $L^2(I^2)$ and A.E. Convergence -/

section StepGraphonConvergence

private lemma measurableSet_cellFin_rect (N : ℕ) [NeZero N] (i j : Fin N) :
    MeasurableSet ((cellFin N ⁻¹' {i}) ×ˢ (cellFin N ⁻¹' {j})) :=
  (measurableSet_cellFin_singleton N i).prod (measurableSet_cellFin_singleton N j)

private lemma volume_real_cellFin_rect (N : ℕ) [NeZero N] (i j : Fin N) :
    ((volume : Measure I).prod (volume : Measure I)).real
      ((cellFin N ⁻¹' {i}) ×ˢ (cellFin N ⁻¹' {j})) = ((N : ℝ) ^ 2)⁻¹ := by
  rw [measureReal_def, Measure.prod_prod, preimage_cellFin_singleton, preimage_cellFin_singleton,
    volume_preimage_cellIdx i.isLt, volume_preimage_cellIdx j.isLt, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]
  ring

private lemma pairwiseDisjoint_cellFin_rect (N : ℕ) [NeZero N] :
    ((Finset.univ : Finset (Fin N × Fin N)) : Set (Fin N × Fin N)).PairwiseDisjoint
      (fun ij : Fin N × Fin N ↦ (cellFin N ⁻¹' {ij.1}) ×ˢ (cellFin N ⁻¹' {ij.2})) := by
  intro ij₁ _ ij₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro p hp₁ hp₂
  simp only [Set.mem_prod, Set.mem_preimage, Set.mem_singleton_iff] at hp₁ hp₂
  exact hne (Prod.ext (hp₁.1.symm.trans hp₂.1) (hp₁.2.symm.trans hp₂.2))

private lemma iUnion_cellFin_rect (N : ℕ) [NeZero N] :
    (⋃ ij ∈ (Finset.univ : Finset (Fin N × Fin N)),
      (cellFin N ⁻¹' {ij.1}) ×ˢ (cellFin N ⁻¹' {ij.2})) = Set.univ := by
  ext p
  simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_prod, Set.mem_preimage,
    Set.mem_singleton_iff, exists_true_left, Set.mem_univ, iff_true]
  exact ⟨(cellFin N p.1, cellFin N p.2), rfl, rfl⟩

private lemma abs_graphon_sub_le (W₁ W₂ : Graphon I (volume : Measure I)) (y y' : I) :
    |W₁ y y' - W₂ y y'| ≤ 2 := by
  have h1 : |W₁ y y'| ≤ 1 := by rw [abs_of_nonneg (W₁.nonneg y y')]; exact W₁.le_one y y'
  have h2 : |W₂ y y'| ≤ 1 := by rw [abs_of_nonneg (W₂.nonneg y y')]; exact W₂.le_one y y'
  linarith [abs_sub (W₁ y y') (W₂ y y')]

private lemma integrable_graphon_sub_sq (W₁ W₂ : Graphon I (volume : Measure I)) :
    Integrable (fun p : I × I ↦ (W₁ p.1 p.2 - W₂ p.1 p.2) ^ 2)
      ((volume : Measure I).prod (volume : Measure I)) := by
  refine Integrable.of_bound ((W₁.measurable.sub W₂.measurable).pow_const 2).aestronglyMeasurable
    4 (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_sq]
  have h1 := abs_graphon_sub_le W₁ W₂ p.1 p.2
  nlinarith [abs_nonneg (W₁ p.1 p.2 - W₂ p.1 p.2), sq_abs (W₁ p.1 p.2 - W₂ p.1 p.2)]

/-- Orthogonal-projection optimality of `inducedStepGraphon W N` in $L^2(I^2)$: for any
$N \times N$ block matrix `B`, the squared $L^2(I^2)$ approximation error of
`inducedStepGraphon W N` is at most that of the step function induced by `B`. -/
theorem integral_sq_inducedStepGraphon_sub_le (W : Graphon I (volume : Measure I))
    (N : ℕ) [NeZero N] (B : Fin N → Fin N → ℝ) :
    ∫ p : I × I, (inducedStepGraphon W N p.1 p.2 - W p.1 p.2) ^ 2
        ∂((volume : Measure I).prod (volume : Measure I)) ≤
      ∫ p : I × I, (B (cellFin N p.1) (cellFin N p.2) - W p.1 p.2) ^ 2
        ∂((volume : Measure I).prod (volume : Measure I)) := by
  classical
  let μ₂ : Measure (I × I) := (volume : Measure I).prod (volume : Measure I)
  let W_N : I × I → ℝ := fun p ↦ inducedStepGraphon W N p.1 p.2
  let W₀ : I × I → ℝ := fun p ↦ W p.1 p.2
  let S : I × I → ℝ := fun p ↦ B (cellFin N p.1) (cellFin N p.2)
  have hS_meas : Measurable S :=
    (measurable_of_countable (fun ij : Fin N × Fin N ↦ B ij.1 ij.2)).comp
      ((measurable_cellFin.comp measurable_fst).prodMk (measurable_cellFin.comp measurable_snd))
  let CS : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun ij : Fin N × Fin N ↦ |B ij.1 ij.2|)
  have hCS : ∀ p : I × I, |S p| ≤ CS := fun p ↦
    Finset.le_sup' (fun ij : Fin N × Fin N ↦ |B ij.1 ij.2|)
      (Finset.mem_univ (cellFin N p.1, cellFin N p.2))
  have hCS_nn : 0 ≤ CS := (abs_nonneg _).trans (hCS (0, 0))
  have hSW_bd : ∀ p : I × I, |S p - W_N p| ≤ CS + 1 := fun p ↦
    (abs_sub _ _).trans (add_le_add (hCS p)
      (by rw [abs_of_nonneg ((inducedStepGraphon W N).nonneg p.1 p.2)]
          exact (inducedStepGraphon W N).le_one p.1 p.2))
  have hint_cross : Integrable (fun p : I × I ↦ (S p - W_N p) * (W_N p - W₀ p)) μ₂ := by
    refine Integrable.of_bound
      ((hS_meas.sub (inducedStepGraphon W N).measurable).mul
        ((inducedStepGraphon W N).measurable.sub W.measurable)).aestronglyMeasurable
      ((CS + 1) * 2) (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hSW_bd p) (abs_graphon_sub_le (inducedStepGraphon W N) W p.1 p.2)
      (abs_nonneg _) (by linarith)
  have hint_sq1 : Integrable (fun p : I × I ↦ (S p - W_N p) ^ 2) μ₂ := by
    refine Integrable.of_bound
      ((hS_meas.sub (inducedStepGraphon W N).measurable).pow_const 2).aestronglyMeasurable
      ((CS + 1) ^ 2) (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_sq]
    have h := abs_le.mp (hSW_bd p)
    exact sq_le_sq' h.1 h.2
  have hint_sq2 : Integrable (fun p : I × I ↦ (W_N p - W₀ p) ^ 2) μ₂ :=
    integrable_graphon_sub_sq (inducedStepGraphon W N) W
  have h_orth : ∫ p : I × I, (S p - W_N p) * (W_N p - W₀ p) ∂μ₂ = 0 := by
    rw [← setIntegral_univ, ← iUnion_cellFin_rect N,
      integral_biUnion_finset Finset.univ (fun ij _ ↦ measurableSet_cellFin_rect N ij.1 ij.2)
        (pairwiseDisjoint_cellFin_rect N) (fun _ _ ↦ hint_cross.integrableOn)]
    refine Finset.sum_eq_zero fun ij _ ↦ ?_
    let s := (cellFin N ⁻¹' {ij.1}) ×ˢ (cellFin N ⁻¹' {ij.2})
    let c : ℝ := B ij.1 ij.2 - (inducedBlockMatrix W N ij.1 ij.2 : ℝ)
    have hconst : EqOn (fun p : I × I ↦ (S p - W_N p) * (W_N p - W₀ p))
        (fun p : I × I ↦ c * (W_N p - W₀ p)) s := fun p hp ↦ by
      simp only [s, Set.mem_prod, Set.mem_preimage, Set.mem_singleton_iff] at hp
      dsimp only [S, W_N, c]
      rw [inducedStepGraphon_apply, hp.1, hp.2]
    have h_int_WN : IntegrableOn W_N s μ₂ :=
      (inducedStepGraphon W N).toSymmKernel.integrable_uncurry.integrableOn
    have h_int_W₀ : IntegrableOn W₀ s μ₂ := W.toSymmKernel.integrable_uncurry.integrableOn
    have hrect : ∫ p in s, W_N p ∂μ₂ = ∫ p in s, W₀ p ∂μ₂ := by
      dsimp only [W_N, W₀, s, μ₂]; exact rectIntegral_inducedStepGraphon W N ij.1 ij.2
    rw [setIntegral_congr_fun (measurableSet_cellFin_rect N ij.1 ij.2) hconst,
      integral_const_mul, integral_sub h_int_WN h_int_W₀, hrect, sub_self, mul_zero]
  have hadd : ∫ p : I × I, (S p - W₀ p) ^ 2 ∂μ₂ =
      ∫ p : I × I, (S p - W_N p) ^ 2 ∂μ₂ + 2 * ∫ p : I × I, (S p - W_N p) * (W_N p - W₀ p) ∂μ₂ +
        ∫ p : I × I, (W_N p - W₀ p) ^ 2 ∂μ₂ := by
    have hexpand : (fun p : I × I ↦ (S p - W₀ p) ^ 2) = fun p : I × I ↦
        ((S p - W_N p) ^ 2 + 2 * ((S p - W_N p) * (W_N p - W₀ p))) + (W_N p - W₀ p) ^ 2 := by
      funext p; ring
    have hadd1 := integral_add hint_sq1 (hint_cross.const_mul 2)
    have hadd2 := integral_add (hint_sq1.add (hint_cross.const_mul 2)) hint_sq2
    simp only [Pi.add_apply] at hadd1 hadd2
    rw [hexpand, hadd2, hadd1, integral_const_mul]
  change ∫ p : I × I, (W_N p - W₀ p) ^ 2 ∂μ₂ ≤ ∫ p : I × I, (S p - W₀ p) ^ 2 ∂μ₂
  rw [hadd, h_orth, mul_zero, add_zero]
  linarith [integral_nonneg (μ := μ₂) (fun p : I × I ↦ sq_nonneg (S p - W_N p))]

/-- For every graphon $W$ on $I$, `inducedStepGraphon W (N + 1)` converges to $W$ in $L^2(I^2)$
(`\eqref{eq:step_graphon_cgs}`). -/
theorem inducedStepGraphon_tendsto_L2 (W : Graphon I (volume : Measure I)) :
    Filter.Tendsto
      (fun N : ℕ ↦
        ∫ p : I × I, (inducedStepGraphon W (N + 1) p.1 p.2 - W p.1 p.2) ^ 2
          ∂((volume : Measure I).prod (volume : Measure I)))
      atTop (𝓝 0) := by
  let μ₂ : Measure (I × I) := (volume : Measure I).prod (volume : Measure I)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := Real.sqrt ε / 3
  have hη : 0 < η := div_pos (Real.sqrt_pos.mpr hε) (by norm_num)
  have hdense : DenseRange (ContinuousMap.toLp (2 : ℝ≥0∞) μ₂ ℝ) :=
    ContinuousMap.toLp_denseRange (α := I × I) (E := ℝ) (μ := μ₂) (𝕜 := ℝ) (by norm_num)
  let WLp : Lp ℝ 2 μ₂ := (memLp_graphon W 2).toLp (Function.uncurry ⇑W)
  obtain ⟨Φ, hΦ⟩ := hdense.exists_dist_lt WLp hη
  rw [dist_comm] at hΦ
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous Φ.continuous) η hη
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hδ
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hdist_le : ((N : ℝ) + 1)⁻¹ < δ := by
    have hle : ((N : ℝ) + 1)⁻¹ ≤ ((N₀ : ℝ) + 1)⁻¹ := by gcongr
    linarith [one_div ((N₀ : ℝ) + 1)]
  let y_rep : Fin (N + 1) → I := fun i ↦ (cellFin_surjective (m := N + 1) i).choose
  have hy_rep : ∀ i : Fin (N + 1), cellFin (N + 1) (y_rep i) = i := fun i ↦
    (cellFin_surjective (m := N + 1) i).choose_spec
  let B : Fin (N + 1) → Fin (N + 1) → ℝ := fun i j ↦ Φ (y_rep i, y_rep j)
  let S : I × I → ℝ := fun p ↦ B (cellFin (N + 1) p.1) (cellFin (N + 1) p.2)
  have hS_meas : Measurable S :=
    (measurable_of_countable (fun ij : Fin (N + 1) × Fin (N + 1) ↦ B ij.1 ij.2)).comp
      ((measurable_cellFin.comp measurable_fst).prodMk (measurable_cellFin.comp measurable_snd))
  have hS_mem : MemLp S 2 μ₂ := by
    let CS : ℝ := Finset.univ.sup' Finset.univ_nonempty
      (fun ij : Fin (N + 1) × Fin (N + 1) ↦ |B ij.1 ij.2|)
    refine MemLp.of_bound hS_meas.aestronglyMeasurable CS (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    exact Finset.le_sup' (fun ij : Fin (N + 1) × Fin (N + 1) ↦ |B ij.1 ij.2|)
      (Finset.mem_univ (cellFin (N + 1) p.1, cellFin (N + 1) p.2))
  let SLp : Lp ℝ 2 μ₂ := hS_mem.toLp S
  let ΦLp : Lp ℝ 2 μ₂ := ContinuousMap.toLp 2 μ₂ ℝ Φ
  have hS_bd : ∀ᵐ p ∂μ₂, ‖((SLp - ΦLp : Lp ℝ 2 μ₂) : I × I → ℝ) p‖ ≤ η := by
    filter_upwards [Lp.coeFn_sub SLp ΦLp, hS_mem.coeFn_toLp,
      ContinuousMap.coeFn_toLp (p := 2) (μ := μ₂) (𝕜 := ℝ) Φ] with p hsub hSLp hΦLp
    rw [hsub, Pi.sub_apply, hSLp, hΦLp, Real.norm_eq_abs]
    have hdpq : dist (y_rep (cellFin (N + 1) p.1), y_rep (cellFin (N + 1) p.2)) p < δ := by
      rw [Prod.dist_eq]
      exact max_lt (dist_lt_of_cellFin_eq hdist_le (hy_rep _))
        (dist_lt_of_cellFin_eq hdist_le (hy_rep _))
    exact (hδ_prop hdpq).le
  have hSΦ_norm : dist SLp ΦLp ≤ η := by
    have hvol : measureUnivNNReal μ₂ = 1 := by ext; simp [measureUnivNNReal, μ₂]
    rw [dist_eq_norm]; simpa [hvol] using Lp.norm_le_of_ae_bound hη.le hS_bd
  have hSW_norm : ‖SLp - WLp‖ < 2 * η := by
    rw [← dist_eq_norm]; linarith [dist_triangle SLp ΦLp WLp]
  have hSW_sq : ∫ p : I × I, (S p - W p.1 p.2) ^ 2 ∂μ₂ < (2 * η) ^ 2 := by
    have hnorm_sq : ‖SLp - WLp‖ ^ 2 = ∫ p : I × I, (S p - W p.1 p.2) ^ 2 ∂μ₂ := by
      rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub SLp WLp, hS_mem.coeFn_toLp,
        (memLp_graphon W 2).coeFn_toLp] with p hsub hSLp hWLp
      rw [hsub, Pi.sub_apply, hSLp, hWLp, Function.uncurry_apply_pair, Real.norm_eq_abs, sq_abs]
    rw [← hnorm_sq]
    exact sq_lt_sq' (by linarith [norm_nonneg (SLp - WLp)]) hSW_norm
  have h_err : (2 * η) ^ 2 < ε := by
    dsimp only [η]
    rw [show (2 * (Real.sqrt ε / 3)) ^ 2 = (4 / 9 : ℝ) * (Real.sqrt ε) ^ 2 by ring,
      Real.sq_sqrt hε.le]
    linarith
  have hnn : 0 ≤ ∫ p : I × I, (inducedStepGraphon W (N + 1) p.1 p.2 - W p.1 p.2) ^ 2 ∂μ₂ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact (integral_sq_inducedStepGraphon_sub_le W (N + 1) B).trans_lt (hSW_sq.trans h_err)

/-- $L^2(I^2)$ norm convergence of `inducedStepGraphon W (N + 1)` to `W` as bundled elements of
`Lp ℝ 2 (volume.prod volume)`. -/
theorem tendsto_inducedStepGraphon_toLp (W : Graphon I (volume : Measure I)) :
    Filter.Tendsto
      (fun N : ℕ ↦
        ‖(memLp_graphon (inducedStepGraphon W (N + 1)) 2).toLp
            (Function.uncurry ⇑(inducedStepGraphon W (N + 1))) -
          (memLp_graphon W 2).toLp (Function.uncurry ⇑W)‖)
      atTop (𝓝 0) := by
  let μ₂ : Measure (I × I) := (volume : Measure I).prod (volume : Measure I)
  have hsq : ∀ N : ℕ,
      ‖(memLp_graphon (inducedStepGraphon W (N + 1)) 2).toLp
          (Function.uncurry ⇑(inducedStepGraphon W (N + 1))) -
        (memLp_graphon W 2).toLp (Function.uncurry ⇑W)‖ =
        Real.sqrt (∫ p : I × I, (inducedStepGraphon W (N + 1) p.1 p.2 - W p.1 p.2) ^ 2 ∂μ₂) := by
    intro N
    have hnorm_sq :
        ‖(memLp_graphon (inducedStepGraphon W (N + 1)) 2).toLp
            (Function.uncurry ⇑(inducedStepGraphon W (N + 1))) -
          (memLp_graphon W 2).toLp (Function.uncurry ⇑W)‖ ^ 2 =
          ∫ p : I × I, (inducedStepGraphon W (N + 1) p.1 p.2 - W p.1 p.2) ^ 2 ∂μ₂ := by
      rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub
          ((memLp_graphon (inducedStepGraphon W (N + 1)) 2).toLp
            (Function.uncurry ⇑(inducedStepGraphon W (N + 1))))
          ((memLp_graphon W 2).toLp (Function.uncurry ⇑W)),
        (memLp_graphon (inducedStepGraphon W (N + 1)) 2).coeFn_toLp,
        (memLp_graphon W 2).coeFn_toLp] with p hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2, Function.uncurry_apply_pair, Function.uncurry_apply_pair,
        Real.norm_eq_abs, sq_abs]
    rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
  simp_rw [hsq]
  have hcomp := (Real.continuous_sqrt.tendsto 0).comp (inducedStepGraphon_tendsto_L2 W)
  rwa [Real.sqrt_zero] at hcomp

/-- Almost-everywhere pointwise convergence of `inducedStepGraphon W (N + 1)` to `W` under
Assumption 3 (`IsGraphonAEContinuous W`). -/
theorem ae_tendsto_inducedStepGraphon_of_aeContinuous (W : Graphon I (volume : Measure I))
    (hW : IsGraphonAEContinuous W) :
    ∀ᵐ p : I × I ∂((volume : Measure I).prod (volume : Measure I)),
      Filter.Tendsto (fun N : ℕ ↦ inducedStepGraphon W (N + 1) p.1 p.2) atTop (𝓝 (W p.1 p.2)) := by
  let μ₂ : Measure (I × I) := (volume : Measure I).prod (volume : Measure I)
  rw [isGraphonAEContinuous_iff] at hW
  filter_upwards [hW] with p hp
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.continuousAt_iff.mp hp (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hδ
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hdist_le : ((N : ℝ) + 1)⁻¹ < δ := by
    have hle : ((N : ℝ) + 1)⁻¹ ≤ ((N₀ : ℝ) + 1)⁻¹ := by gcongr
    linarith [one_div ((N₀ : ℝ) + 1)]
  let i := cellFin (N + 1) p.1
  let j := cellFin (N + 1) p.2
  let s := (cellFin (N + 1) ⁻¹' {i}) ×ˢ (cellFin (N + 1) ⁻¹' {j})
  have hs_meas : MeasurableSet s := measurableSet_cellFin_rect (N + 1) i j
  have hs_vol : μ₂.real s = (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ := volume_real_cellFin_rect (N + 1) i j
  have hN1_sq_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have hW_int : IntegrableOn (fun q : I × I ↦ W q.1 q.2) s μ₂ :=
    W.toSymmKernel.integrable_uncurry.integrableOn
  have hdiff_eq : inducedStepGraphon W (N + 1) p.1 p.2 - W p.1 p.2 =
      ((N + 1 : ℕ) : ℝ) ^ 2 * ∫ q in s, (W q.1 q.2 - W p.1 p.2) ∂μ₂ := by
    rw [inducedStepGraphon_apply, inducedBlockMatrix_apply,
      integral_sub hW_int (integrableOn_const (measure_ne_top _ _)),
      setIntegral_const, smul_eq_mul, hs_vol, mul_sub, ← mul_assoc,
      mul_inv_cancel₀ hN1_sq_pos.ne', one_mul]
  rw [Real.dist_eq, hdiff_eq, abs_mul, abs_of_pos hN1_sq_pos]
  have h_abs_int : |∫ q in s, (W q.1 q.2 - W p.1 p.2) ∂μ₂| ≤
      ∫ q in s, |W q.1 q.2 - W p.1 p.2| ∂μ₂ := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun q : I × I ↦ W q.1 q.2 - W p.1 p.2)
  have h_mono : ∫ q in s, |W q.1 q.2 - W p.1 p.2| ∂μ₂ ≤
      (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ * (ε / 2) := by
    have h1 : ∫ q in s, |W q.1 q.2 - W p.1 p.2| ∂μ₂ ≤ ∫ _ in s, (ε / 2) ∂μ₂ := by
      refine setIntegral_mono_on (hW_int.sub (integrableOn_const (measure_ne_top _ _))).norm
        (integrableOn_const (measure_ne_top _ _)) hs_meas fun q hq ↦ ?_
      simp only [s, Set.mem_prod, Set.mem_preimage, Set.mem_singleton_iff] at hq
      have hdpq : dist q p < δ := by
        rw [Prod.dist_eq]
        exact max_lt (dist_lt_of_cellFin_eq hdist_le hq.1) (dist_lt_of_cellFin_eq hdist_le hq.2)
      exact (hδ_prop hdpq).le
    simpa only [setIntegral_const, smul_eq_mul, hs_vol] using h1
  calc ((N + 1 : ℕ) : ℝ) ^ 2 * |∫ q in s, (W q.1 q.2 - W p.1 p.2) ∂μ₂|
      ≤ ((N + 1 : ℕ) : ℝ) ^ 2 * ((((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ * (ε / 2)) := by
        gcongr; exact h_abs_int.trans h_mono
    _ = ε / 2 := by rw [← mul_assoc, mul_inv_cancel₀ hN1_sq_pos.ne', one_mul]
    _ < ε := half_lt_self hε

end StepGraphonConvergence

/-! ### 3. Finite-Network Solutions, Lemma 1, and Theorem 3 -/

section ConvergenceTheorems

/-- The finite-network ODE vector field `finiteNetworkRHS f G A` is globally Lipschitz on
`Fin N → ℝ` with constant `Lf + 2 * LG` whenever `A i j ∈ [0, 1]`. -/
theorem finiteNetworkRHS_lipschitzWith (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    {N : ℕ} (A : Fin N → Fin N → ℝ) (hA : ∀ i j, A i j ∈ I) :
    LipschitzWith ⟨Lf + 2 * LG, by linarith [hf.nonneg, hG.nonneg]⟩
      (finiteNetworkRHS f G A) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  have hK : 0 ≤ (Lf + 2 * LG) * dist u v :=
    mul_nonneg (by linarith [hf.nonneg, hG.nonneg]) dist_nonneg
  change dist (finiteNetworkRHS f G A u) (finiteNetworkRHS f G A v) ≤ (Lf + 2 * LG) * dist u v
  rw [dist_pi_le_iff hK]
  intro i
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos i).ne')
  rw [Real.dist_eq, finiteNetworkRHS_def, finiteNetworkRHS_def]
  dsimp only
  have hf_le : |f (u i) - f (v i)| ≤ Lf * dist u v :=
    ((isSelfLipschitz_iff f Lf).mp hf (u i) (v i)).trans (mul_le_mul_of_nonneg_left
      ((Real.dist_eq _ _).symm ▸ dist_le_pi_dist u v i) hf.nonneg)
  have hG_le : ∀ j : Fin N, |A i j * G (u i) (u j) - A i j * G (v i) (v j)| ≤
      2 * LG * dist u v := fun j ↦ by
    rw [← mul_sub, abs_mul, abs_of_nonneg (hA i j).1]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hA i j).2).trans ?_
    calc |G (u i) (u j) - G (v i) (v j)|
        ≤ LG * (|u i - v i| + |u j - v j|) := hG.abs_sub_le_add (u i) (u j) (v i) (v j)
      _ ≤ LG * (dist u v + dist u v) := by
          gcongr
          · exact hG.nonneg
          · exact (Real.dist_eq _ _).symm ▸ dist_le_pi_dist u v i
          · exact (Real.dist_eq _ _).symm ▸ dist_le_pi_dist u v j
      _ = 2 * LG * dist u v := by ring
  have hsum_le : |(N : ℝ)⁻¹ * ∑ j : Fin N, A i j * G (u i) (u j) -
      (N : ℝ)⁻¹ * ∑ j : Fin N, A i j * G (v i) (v j)| ≤ 2 * LG * dist u v := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]
    calc (N : ℝ)⁻¹ * |∑ j : Fin N, (A i j * G (u i) (u j) - A i j * G (v i) (v j))|
        ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, |A i j * G (u i) (u j) - A i j * G (v i) (v j)| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (N : ℝ)⁻¹ * ∑ _ : Fin N, (2 * LG * dist u v) := by gcongr with j _; exact hG_le j
      _ = 2 * LG * dist u v := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hN_pos.ne', one_mul]
  calc |(f (u i) + (N : ℝ)⁻¹ * ∑ j : Fin N, A i j * G (u i) (u j)) -
        (f (v i) + (N : ℝ)⁻¹ * ∑ j : Fin N, A i j * G (v i) (v j))|
      = |(f (u i) - f (v i)) + ((N : ℝ)⁻¹ * ∑ j : Fin N, A i j * G (u i) (u j) -
          (N : ℝ)⁻¹ * ∑ j : Fin N, A i j * G (v i) (v j))| := by ring_nf
    _ ≤ |f (u i) - f (v i)| + |(N : ℝ)⁻¹ * ∑ j : Fin N, A i j * G (u i) (u j) -
          (N : ℝ)⁻¹ * ∑ j : Fin N, A i j * G (v i) (v j)| := abs_add_le _ _
    _ ≤ Lf * dist u v + 2 * LG * dist u v := add_le_add hf_le hsum_le
    _ = (Lf + 2 * LG) * dist u v := by ring

/-- Canonical global solution trajectory `ℝ → (Fin N → ℝ)` of the finite-network ODE IVP
`\eqref{eq_1}` with $1/N$ scaling and initial condition `gN`. -/
def finiteNetworkSolution (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG) {N : ℕ}
    (A : Fin N → Fin N → ℝ) (hA : ∀ i j, A i j ∈ I) (gN : Fin N → ℝ) :
    ℝ → Fin N → ℝ :=
  ODE.globalSolution (finiteNetworkRHS f G A)
    (finiteNetworkRHS_lipschitzWith f G hf hG A hA) gN

theorem finiteNetworkSolution_def (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG) {N : ℕ}
    (A : Fin N → Fin N → ℝ) (hA : ∀ i j, A i j ∈ I) (gN : Fin N → ℝ) :
    finiteNetworkSolution f G hf hG A hA gN =
      ODE.globalSolution (finiteNetworkRHS f G A)
        (finiteNetworkRHS_lipschitzWith f G hf hG A hA) gN := by
  rw [finiteNetworkSolution]

@[simp]
theorem finiteNetworkSolution_zero (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG) {N : ℕ}
    (A : Fin N → Fin N → ℝ) (hA : ∀ i j, A i j ∈ I) (gN : Fin N → ℝ) :
    finiteNetworkSolution f G hf hG A hA gN 0 = gN := by
  rw [finiteNetworkSolution_def]; exact ODE.globalSolution_zero _ _ gN

/-- `finiteNetworkSolution` is everywhere differentiable with derivative `finiteNetworkRHS`. -/
theorem hasDerivAt_finiteNetworkSolution (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG) {N : ℕ}
    (A : Fin N → Fin N → ℝ) (hA : ∀ i j, A i j ∈ I) (gN : Fin N → ℝ) (t : ℝ) :
    HasDerivAt (finiteNetworkSolution f G hf hG A hA gN)
      (finiteNetworkRHS f G A (finiteNetworkSolution f G hf hG A hA gN t)) t := by
  rw [finiteNetworkSolution_def]; exact ODE.hasDerivAt_globalSolution _ _ gN t

/-- `finiteNetworkSolution` satisfies `IsFiniteNetworkSolution`. -/
theorem isFiniteNetworkSolution_finiteNetworkSolution (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG) {N : ℕ}
    (A : Fin N → Fin N → ℝ) (hA : ∀ i j, A i j ∈ I) (gN : Fin N → ℝ) :
    IsFiniteNetworkSolution f G A gN (finiteNetworkSolution f G hf hG A hA gN) := by
  rw [isFiniteNetworkSolution_iff]
  exact ⟨finiteNetworkSolution_zero f G hf hG A hA gN,
    hasDerivAt_finiteNetworkSolution f G hf hG A hA gN⟩

/-- Uniqueness of solutions to `IsFiniteNetworkSolution`. -/
theorem eq_finiteNetworkSolution (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG) {N : ℕ}
    (A : Fin N → Fin N → ℝ) (hA : ∀ i j, A i j ∈ I) {gN : Fin N → ℝ}
    {xN : ℝ → Fin N → ℝ} (hxN : IsFiniteNetworkSolution f G A gN xN) :
    xN = finiteNetworkSolution f G hf hG A hA gN := by
  rw [isFiniteNetworkSolution_iff] at hxN
  rw [finiteNetworkSolution_def, ← hxN.1]
  exact ODE.eq_globalSolution _ _ hxN.2

/-- Exact compatibility between `graphonRHSLp` for `stepGraphonMap A hA` and `finiteNetworkRHS`
under the step-function embedding `stepFunLp q`. -/
theorem graphonRHSLp_stepFunLp (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG) {N : ℕ} [NeZero N]
    (A : Fin N → Fin N → I) (hA : ∀ i j, A i j = A j i)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (u : Fin N → ℝ) :
    graphonRHSLp f G hf hG (stepGraphonMap A hA) q (stepFunLp q u) =
      stepFunLp q (finiteNetworkRHS f G (fun i j ↦ (A i j : ℝ)) u) := by
  apply Lp.ext
  filter_upwards [coeFn_graphonRHSLp f G hf hG (stepGraphonMap A hA) q (stepFunLp q u),
    coeFn_stepFunLp q u,
    coeFn_stepFunLp q (finiteNetworkRHS f G (fun i j ↦ (A i j : ℝ)) u)] with y hRHS hu hres
  rw [hRHS, hres, graphonRHSMap_def, graphonCouplingMap_def]
  dsimp only
  rw [hu, stepFun_apply, stepFun_apply, finiteNetworkRHS_def]
  dsimp only
  congr 1
  have hcongr : ∫ y' : I, stepGraphonMap A hA y y' *
        G (u (cellFin N y)) ((stepFunLp q u : I → ℝ) y') =
      ∫ y' : I, stepFun (fun j ↦ (A (cellFin N y) j : ℝ) * G (u (cellFin N y)) (u j)) y' := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_stepFunLp q u] with y' hy'
    rw [hy', stepFun_apply, stepFun_apply, stepGraphonMap_apply]
  rw [hcongr, integral_stepFun]

/-- Any `IsFiniteNetworkSolution` for `inducedBlockMatrix W N` lifts via `stepFunLp 2` to an
`IsGraphonSolution` for `inducedStepGraphon W N`. -/
theorem isGraphonSolution_stepFunLp_of_isFiniteNetworkSolution (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ)
    {Lf LG : ℝ} (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    {N : ℕ} [NeZero N] (W : Graphon I (volume : Measure I))
    (gN : Fin N → ℝ) (xN : ℝ → Fin N → ℝ)
    (hxN : IsFiniteNetworkSolution f G (fun i j ↦ (inducedBlockMatrix W N i j : ℝ)) gN xN) :
    IsGraphonSolution f G hf hG (inducedStepGraphon W N) 2 (stepFunLp 2 gN)
      (fun t ↦ stepFunLp 2 (xN t)) := by
  rw [isFiniteNetworkSolution_iff] at hxN
  rw [isGraphonSolution_iff]
  refine ⟨by rw [hxN.1], fun t ↦ ?_⟩
  have hcomp : HasDerivAt (fun s ↦ stepFunLpCLM 2 (xN s))
      (stepFunLpCLM 2 (finiteNetworkRHS f G
        (fun i j ↦ (inducedBlockMatrix W N i j : ℝ)) (xN t))) t :=
    (stepFunLpCLM 2).hasFDerivAt.comp_hasDerivAt t (hxN.2 t)
  simp only [stepFunLpCLM_apply] at hcomp
  rw [inducedStepGraphon_def,
    graphonRHSLp_stepFunLp f G hf hG (inducedBlockMatrix W N) (inducedBlockMatrix_symm W N) 2]
  exact hcomp

/-- The canonical `finiteNetworkSolution` lifts via `stepFunLp 2` to an `IsGraphonSolution` for
`inducedStepGraphon W N`. -/
theorem isGraphonSolution_stepFunLp_finiteNetworkSolution (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG) {N : ℕ} [NeZero N]
    (W : Graphon I (volume : Measure I)) (gN : Fin N → ℝ) :
    IsGraphonSolution f G hf hG (inducedStepGraphon W N) 2 (stepFunLp 2 gN)
      (fun t ↦ stepFunLp 2
        (finiteNetworkSolution f G hf hG (fun i j ↦ (inducedBlockMatrix W N i j : ℝ))
          (fun i j ↦ (inducedBlockMatrix W N i j).2) gN t)) :=
  isGraphonSolution_stepFunLp_of_isFiniteNetworkSolution f G hf hG W gN _
    (isFiniteNetworkSolution_finiteNetworkSolution f G hf hG _ _ gN)

private def lpTopToTwoFun (g : Lp ℝ ∞ (volume : Measure I)) : Lp ℝ 2 (volume : Measure I) :=
  ((Lp.memLp g).mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ∞)).toLp (g : I → ℝ)

private lemma coeFn_lpTopToTwoFun (g : Lp ℝ ∞ (volume : Measure I)) :
    (lpTopToTwoFun g : I → ℝ) =ᵐ[volume] (g : I → ℝ) :=
  ((Lp.memLp g).mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ∞)).coeFn_toLp

/-- Canonical continuous linear embedding `L^∞(I) →L[ℝ] L^2(I)` preserving `coeFn` a.e. -/
def lpTopToTwo : Lp ℝ ∞ (volume : Measure I) →L[ℝ] Lp ℝ 2 (volume : Measure I) :=
  LinearMap.mkContinuous
    { toFun := lpTopToTwoFun
      map_add' := fun g₁ g₂ ↦ by
        apply Lp.ext
        filter_upwards [coeFn_lpTopToTwoFun (g₁ + g₂), Lp.coeFn_add g₁ g₂,
          Lp.coeFn_add (lpTopToTwoFun g₁) (lpTopToTwoFun g₂),
          coeFn_lpTopToTwoFun g₁, coeFn_lpTopToTwoFun g₂] with y h12 hadd hadd2 h1 h2
        rw [h12, hadd, hadd2, Pi.add_apply, Pi.add_apply, h1, h2]
      map_smul' := fun c g ↦ by
        apply Lp.ext
        filter_upwards [coeFn_lpTopToTwoFun (c • g), Lp.coeFn_smul c g,
          Lp.coeFn_smul c (lpTopToTwoFun g), coeFn_lpTopToTwoFun g] with y hcg h1 h2 hg
        rw [hcg, h1, RingHom.id_apply, h2, Pi.smul_apply, Pi.smul_apply, hg] }
    1 fun g ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul]
      have hbd : ∀ᵐ y ∂(volume : Measure I), ‖(lpTopToTwoFun g : I → ℝ) y‖ ≤ ‖g‖ := by
        filter_upwards [coeFn_lpTopToTwoFun g, Lp.ae_norm_le_norm_top g] with y hy hg
        rw [hy]; exact hg
      simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound (norm_nonneg g) hbd

theorem lpTopToTwo_def (g : Lp ℝ ∞ (volume : Measure I)) :
    lpTopToTwo g = ((Lp.memLp g).mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ∞)).toLp (g : I → ℝ) := by
  rw [lpTopToTwo]; rfl

theorem coeFn_lpTopToTwo (g : Lp ℝ ∞ (volume : Measure I)) :
    (lpTopToTwo g : I → ℝ) =ᵐ[volume] (g : I → ℝ) := by
  rw [lpTopToTwo_def]; exact ((Lp.memLp g).mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ∞)).coeFn_toLp

theorem norm_lpTopToTwo_le (g : Lp ℝ ∞ (volume : Measure I)) :
    ‖lpTopToTwo g‖ ≤ ‖g‖ :=
  (ContinuousLinearMap.le_opNorm lpTopToTwo g).trans <|
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ zero_le_one _)
      (norm_nonneg g)).trans_eq (one_mul _)

private theorem graphonRHSLp_lpTopToTwo (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    (W : Graphon I (volume : Measure I)) (u : Lp ℝ ∞ (volume : Measure I)) :
    lpTopToTwo (graphonRHSLp f G hf hG W ∞ u) = graphonRHSLp f G hf hG W 2 (lpTopToTwo u) := by
  apply Lp.ext
  filter_upwards [coeFn_lpTopToTwo (graphonRHSLp f G hf hG W ∞ u),
    coeFn_graphonRHSLp f G hf hG W ∞ u, coeFn_graphonRHSLp f G hf hG W 2 (lpTopToTwo u),
    coeFn_lpTopToTwo u] with y hL hRinf hR2 hu
  rw [hL, hRinf, hR2, graphonRHSMap_def, graphonRHSMap_def,
    graphonCouplingMap_def, graphonCouplingMap_def]
  dsimp only
  rw [hu]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [coeFn_lpTopToTwo u] with y' hy'
  rw [hy']

/-- Compatibility of `graphonSolution` between $L^\infty(I)$ and $L^2(I)$ under `lpTopToTwo`. -/
theorem graphonSolution_lpTopToTwo (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    (W : Graphon I (volume : Measure I)) (g : Lp ℝ ∞ (volume : Measure I)) (t : ℝ) :
    graphonSolution f G hf hG W 2 (lpTopToTwo g) t =
      lpTopToTwo (graphonSolution f G hf hG W ∞ g t) := by
  have hsol : IsGraphonSolution f G hf hG W 2 (lpTopToTwo g)
      (fun s ↦ lpTopToTwo (graphonSolution f G hf hG W ∞ g s)) := by
    rw [isGraphonSolution_iff]
    refine ⟨by rw [graphonSolution_zero], fun s ↦ ?_⟩
    have hcomp := lpTopToTwo.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_graphonSolution f G hf hG W ∞ g s)
    simpa only [Function.comp_def, ContinuousLinearMap.fderiv,
      graphonRHSLp_lpTopToTwo] using hcomp
  exact (congrFun (eq_graphonSolution f G hf hG W 2 hsol) t).symm

/-- Coupling-difference estimate in $L^2(I)$ when $G(x(y), x(y'))$ is bounded a.e. by `C₁`. -/
theorem norm_graphonRHSLp_sub_graphonRHSLp_le_coupling (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    (W : Graphon I (volume : Measure I)) (N : ℕ) [NeZero N]
    (x : Lp ℝ 2 (volume : Measure I)) {C₁ : ℝ}
    (hGbd : ∀ᵐ p : I × I ∂((volume : Measure I).prod (volume : Measure I)),
      |G (x p.1) (x p.2)| ≤ C₁) :
    ‖graphonRHSLp f G hf hG (inducedStepGraphon W N) 2 x -
        graphonRHSLp f G hf hG W 2 x‖ ≤
      C₁ * Real.sqrt (∫ p : I × I, (inducedStepGraphon W N p.1 p.2 - W p.1 p.2) ^ 2
        ∂((volume : Measure I).prod (volume : Measure I))) := by
  let μ₂ : Measure (I × I) := (volume : Measure I).prod (volume : Measure I)
  let W_N := inducedStepGraphon W N
  let d := graphonRHSLp f G hf hG W_N 2 x - graphonRHSLp f G hf hG W 2 x
  have hC₁ : 0 ≤ C₁ := by
    obtain ⟨_, hp⟩ := Filter.Eventually.exists hGbd
    exact (abs_nonneg _).trans hp
  have hx1 : Integrable (fun y' : I ↦ |x y'|) volume := ((Lp.memLp x).integrable one_le_two).norm
  have hslice_int : ∀ (V : Graphon I (volume : Measure I)) (y : I),
      Integrable (fun y' : I ↦ V y y' * G (x y) (x y')) volume := fun V y ↦ by
    have hmeas : AEStronglyMeasurable (fun y' : I ↦ V y y' * G (x y) (x y')) volume :=
      ((V.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mul
        ((hG.continuous.comp (continuous_const.prodMk continuous_id)).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable x))
    refine ((integrable_const (|G 0 0| + LG * |x y|)).add
      (hx1.const_mul LG)).mono' hmeas (ae_of_all _ fun y' ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (V.nonneg y y')]
    exact (mul_le_of_le_one_left (abs_nonneg _) (V.le_one y y')).trans
      ((hG.abs_le (x y) (x y')).trans_eq (by simp only [Pi.add_apply]; ring))
  have hpt : ∀ᵐ y : I ∂volume,
      ‖(d : I → ℝ) y‖ ^ 2 ≤ C₁ ^ 2 * ∫ y' : I, (W_N y y' - W y y') ^ 2 := by
    filter_upwards [Lp.coeFn_sub (graphonRHSLp f G hf hG W_N 2 x) (graphonRHSLp f G hf hG W 2 x),
      coeFn_graphonRHSLp f G hf hG W_N 2 x, coeFn_graphonRHSLp f G hf hG W 2 x,
      Measure.ae_ae_of_ae_prod hGbd] with y hsub hWN hW hy'
    rw [hsub, Pi.sub_apply, hWN, hW, graphonRHSMap_def, graphonRHSMap_def,
      graphonCouplingMap_def, graphonCouplingMap_def]
    dsimp only
    have hdiff : (f (x y) + ∫ y' : I, W_N y y' * G (x y) (x y')) -
        (f (x y) + ∫ y' : I, W y y' * G (x y) (x y')) =
        ∫ y' : I, (W_N y y' - W y y') * G (x y) (x y') := by
      rw [add_sub_add_left_eq_sub, ← integral_sub (hslice_int W_N y) (hslice_int W y)]
      refine integral_congr_ae (ae_of_all _ fun y' ↦ ?_); ring
    rw [hdiff, Real.norm_eq_abs, sq_abs]
    have hW_slice_meas : Measurable (fun y' : I ↦ |W_N y y' - W y y'|) :=
      continuous_abs.measurable.comp
        ((W_N.measurable.comp (measurable_const.prodMk measurable_id)).sub
          (W.measurable.comp (measurable_const.prodMk measurable_id)))
    have h_abs_le : |∫ y' : I, (W_N y y' - W y y') * G (x y) (x y')| ≤
        C₁ * ∫ y' : I, |W_N y y' - W y y'| := by
      have hint_prod : Integrable (fun y' : I ↦ (W_N y y' - W y y') * G (x y) (x y')) volume :=
        ((hslice_int W_N y).sub (hslice_int W y)).congr (ae_of_all _ fun y' ↦ by dsimp; ring)
      have h_abs_int : Integrable (fun y' : I ↦ |W_N y y' - W y y'| * C₁) volume := by
        refine Integrable.of_bound (hW_slice_meas.mul_const C₁).aestronglyMeasurable (2 * C₁)
          (ae_of_all _ fun y' ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hC₁]
        exact mul_le_mul_of_nonneg_right (abs_graphon_sub_le W_N W y y') hC₁
      have h_int_norm : |∫ y' : I, (W_N y y' - W y y') * G (x y) (x y')| ≤
          ∫ y' : I, |(W_N y y' - W y y') * G (x y) (x y')| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun y' : I ↦ (W_N y y' - W y y') * G (x y) (x y'))
      calc |∫ y' : I, (W_N y y' - W y y') * G (x y) (x y')|
          ≤ ∫ y' : I, |(W_N y y' - W y y') * G (x y) (x y')| := h_int_norm
        _ ≤ ∫ y' : I, |W_N y y' - W y y'| * C₁ := by
            refine integral_mono_ae hint_prod.norm h_abs_int ?_
            filter_upwards [hy'] with y' hy'_bd
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy'_bd (abs_nonneg _)
        _ = C₁ * ∫ y' : I, |W_N y y' - W y y'| := by rw [integral_mul_const, mul_comm]
    have hcs : (∫ y' : I, |W_N y y' - W y y'|) ^ 2 ≤ ∫ y' : I, (W_N y y' - W y y') ^ 2 := by
      have hm1 : MemLp (fun y' : I ↦ |W_N y y' - W y y'|) 2 volume :=
        MemLp.of_bound hW_slice_meas.aestronglyMeasurable 2 (ae_of_all _ fun y' ↦ by
          rw [Real.norm_eq_abs, abs_abs]; exact abs_graphon_sub_le W_N W y y')
      simpa only [mul_one, one_pow, integral_const, smul_eq_mul, measureReal_def, measure_univ,
        ENNReal.toReal_one, sq_abs] using
        TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hm1 (memLp_const 1)
    have hsq_le : (∫ y' : I, (W_N y y' - W y y') * G (x y) (x y')) ^ 2 ≤
        (C₁ * ∫ y' : I, |W_N y y' - W y y'|) ^ 2 :=
      sq_le_sq.mpr <| (abs_of_nonneg (mul_nonneg hC₁
        (integral_nonneg fun _ ↦ abs_nonneg _))).symm ▸ h_abs_le
    calc (∫ y' : I, (W_N y y' - W y y') * G (x y) (x y')) ^ 2
        ≤ (C₁ * ∫ y' : I, |W_N y y' - W y y'|) ^ 2 := hsq_le
      _ = C₁ ^ 2 * (∫ y' : I, |W_N y y' - W y y'|) ^ 2 := by ring
      _ ≤ C₁ ^ 2 * ∫ y' : I, (W_N y y' - W y y') ^ 2 := by gcongr
  have hprod_int := integrable_graphon_sub_sq W_N W
  have hd_int : Integrable (fun y : I ↦ ‖(d : I → ℝ) y‖ ^ 2) volume := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (Lp.memLp d).integrable_norm_rpow two_ne_zero (by norm_num)
  have hnorm_sq : ‖d‖ ^ 2 ≤ C₁ ^ 2 * ∫ p : I × I, (W_N p.1 p.2 - W p.1 p.2) ^ 2 ∂μ₂ := by
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
    calc ∫ y : I, ‖(d : I → ℝ) y‖ ^ 2
        ≤ ∫ y : I, C₁ ^ 2 * ∫ y' : I, (W_N y y' - W y y') ^ 2 :=
          integral_mono_ae hd_int ((hprod_int.integral_prod_left).const_mul (C₁ ^ 2)) hpt
      _ = C₁ ^ 2 * ∫ y : I, ∫ y' : I, (W_N y y' - W y y') ^ 2 := integral_const_mul _ _
      _ = C₁ ^ 2 * ∫ p : I × I, (W_N p.1 p.2 - W p.1 p.2) ^ 2 ∂μ₂ := by
          rw [integral_prod _ hprod_int]
  calc ‖d‖ = Real.sqrt (‖d‖ ^ 2) := (Real.sqrt_sq (norm_nonneg d)).symm
    _ ≤ Real.sqrt (C₁ ^ 2 * ∫ p : I × I, (W_N p.1 p.2 - W p.1 p.2) ^ 2 ∂μ₂) :=
        Real.sqrt_le_sqrt hnorm_sq
    _ = C₁ * Real.sqrt (∫ p : I × I, (W_N p.1 p.2 - W p.1 p.2) ^ 2 ∂μ₂) := by
        rw [Real.sqrt_mul (sq_nonneg C₁), Real.sqrt_sq hC₁]

/-- Lemma 1 (`\label{lemma_1}`, Appendix A): quantitative Grönwall error estimate between the
induced finite-network trajectory `stepFunLp 2 (xN t)` and the graphon trajectory `x t` on
`[0, T]`. -/
theorem lemma_1_convergence (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    {T : ℝ} (hT : 0 ≤ T) (W : Graphon I (volume : Measure I)) (N : ℕ) [NeZero N]
    (gN : Fin N → ℝ) (xN : ℝ → Fin N → ℝ)
    (hxN : IsFiniteNetworkSolution f G (fun i j ↦ (inducedBlockMatrix W N i j : ℝ)) gN xN)
    (g : Lp ℝ 2 (volume : Measure I)) (x : ℝ → Lp ℝ 2 (volume : Measure I))
    (hx : IsGraphonSolution f G hf hG W 2 g x) {C₁ : ℝ}
    (hGbd : ∀ t ∈ Icc (0 : ℝ) T,
      ∀ᵐ p : I × I ∂((volume : Measure I).prod (volume : Measure I)),
        |G (x t p.1) (x t p.2)| ≤ C₁) :
    ∀ t ∈ Icc (0 : ℝ) T,
      ‖stepFunLp 2 (xN t) - x t‖ ≤
        (‖stepFunLp 2 gN - g‖ +
          C₁ * Real.sqrt (∫ p : I × I, (inducedStepGraphon W N p.1 p.2 - W p.1 p.2) ^ 2
            ∂((volume : Measure I).prod (volume : Measure I))) * T) *
          Real.exp (3 * max Lf LG * T) := by
  let z : ℝ → Lp ℝ 2 (volume : Measure I) := fun t ↦ stepFunLp 2 (xN t) - x t
  let W_N := inducedStepGraphon W N
  let z' : ℝ → Lp ℝ 2 (volume : Measure I) :=
    fun t ↦ graphonRHSLp f G hf hG W_N 2 (stepFunLp 2 (xN t)) - graphonRHSLp f G hf hG W 2 (x t)
  have hxN_sol := isGraphonSolution_stepFunLp_of_isFiniteNetworkSolution f G hf hG W gN xN hxN
  rw [isGraphonSolution_iff] at hxN_sol hx
  have hz_deriv : ∀ t : ℝ, HasDerivAt z (z' t) t := fun t ↦ (hxN_sol.2 t).sub (hx.2 t)
  have hz_cont : ContinuousOn z (Icc 0 T) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hz_deriv t).continuousAt).continuousOn
  have hz_init : ‖z 0‖ ≤ ‖stepFunLp 2 gN - g‖ := by simp only [z, hxN_sol.1, hx.1, le_rfl]
  let K : ℝ := 3 * max Lf LG
  let ε : ℝ := C₁ * Real.sqrt (∫ p : I × I, (W_N p.1 p.2 - W p.1 p.2) ^ 2
    ∂((volume : Measure I).prod (volume : Measure I)))
  have hK_nn : 0 ≤ K := mul_nonneg (by norm_num) (le_trans hf.nonneg (le_max_left Lf LG))
  have hC₁_nn : 0 ≤ C₁ := by
    obtain ⟨_, hp⟩ := Filter.Eventually.exists (hGbd 0 ⟨le_rfl, hT⟩)
    exact (abs_nonneg _).trans hp
  have hε_nn : 0 ≤ ε := mul_nonneg hC₁_nn (Real.sqrt_nonneg _)
  have hderiv_bound : ∀ t ∈ Ioo (0 : ℝ) T, ‖z' t‖ ≤ K * ‖z t‖ + ε := fun t ht ↦ by
    have hsplit : z' t =
        (graphonRHSLp f G hf hG W_N 2 (stepFunLp 2 (xN t)) - graphonRHSLp f G hf hG W_N 2 (x t)) +
          (graphonRHSLp f G hf hG W_N 2 (x t) - graphonRHSLp f G hf hG W 2 (x t)) := by
      dsimp only [z']; abel
    have h1 : ‖graphonRHSLp f G hf hG W_N 2 (stepFunLp 2 (xN t)) -
        graphonRHSLp f G hf hG W_N 2 (x t)‖ ≤ K * ‖z t‖ := by
      have hlip := (lipschitzWith_three_max_graphonRHSLp f G hf hG W_N 2).dist_le_mul
        (stepFunLp 2 (xN t)) (x t)
      rw [dist_eq_norm, dist_eq_norm] at hlip
      exact hlip
    have h2 := norm_graphonRHSLp_sub_graphonRHSLp_le_coupling f G hf hG W N (x t)
      (hGbd t ⟨ht.1.le, ht.2.le⟩)
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  intro t ht
  have hgron := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (t₀ := 0) ⟨le_rfl, hT⟩ hz_cont
    (fun s _ ↦ hz_deriv s) hz_init hderiv_bound t ht
  rw [sub_zero, abs_of_nonneg ht.1] at hgron
  have hmono := gronwallBound_mono (norm_nonneg (stepFunLp 2 gN - g)) hε_nn hK_nn ht.2
  have hdecomp : gronwallBound ‖stepFunLp 2 gN - g‖ K ε T =
      ‖stepFunLp 2 gN - g‖ * Real.exp (K * T) + gronwallBound 0 K ε T := by
    by_cases hK0 : K = 0
    · simp [gronwallBound_K0, hK0]
    · simp only [gronwallBound_of_K_ne_0 hK0, zero_mul, zero_add]
  have hzero_bound := TauCeti.gronwallBound_zero_le_mul_exp hK_nn hε_nn (x := T)
  calc ‖z t‖ ≤ gronwallBound ‖stepFunLp 2 gN - g‖ K ε T := hgron.trans hmono
    _ = ‖stepFunLp 2 gN - g‖ * Real.exp (K * T) + gronwallBound 0 K ε T := hdecomp
    _ ≤ ‖stepFunLp 2 gN - g‖ * Real.exp (K * T) + ε * T * Real.exp (K * T) := by linarith
    _ = (‖stepFunLp 2 gN - g‖ + ε * T) * Real.exp (K * T) := by ring

/-- v2 Theorem 2 (`\label{thm:convergence}`, Appendix B): uniform convergence on `[0, T]` in
$L^2(I)$ of the induced finite-network ODE solution to the continuum graphon solution whenever the
initial conditions converge in $L^2(I)$. -/
theorem theorem_3_convergence (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    {T : ℝ} (hT : 0 < T) (W : Graphon I (volume : Measure I))
    (g : Lp ℝ ∞ (volume : Measure I)) (gN : (N : ℕ) → Fin (N + 1) → ℝ)
    (hgN : Filter.Tendsto (fun N : ℕ ↦ ‖stepFunLp 2 (gN N) - lpTopToTwo g‖) atTop (𝓝 0)) :
    Filter.Tendsto
      (fun N : ℕ ↦ ⨆ t : Icc (0 : ℝ) T,
        ‖stepFunLp 2
            (finiteNetworkSolution f G hf hG
              (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ))
              (fun i j ↦ (inducedBlockMatrix W (N + 1) i j).2) (gN N) t.1) -
          graphonSolution f G hf hG W 2 (lpTopToTwo g) t.1‖)
      atTop (𝓝 0) := by
  let M₀ : ℝ := Real.exp ((Lf + 2 * LG) * T) * ‖g‖ +
    (|f 0| + |G 0 0|) * T * Real.exp ((Lf + 2 * LG) * T)
  let C₁ : ℝ := |G 0 0| + 2 * LG * M₀
  have hx_inf_bd := theorem_2_global_gronwall_bound f G hf hG hT W g
    (graphonSolution f G hf hG W ∞ g) (isGraphonSolution_graphonSolution f G hf hG W ∞ g)
  have hGbd : ∀ t ∈ Icc (0 : ℝ) T,
      ∀ᵐ p : I × I ∂((volume : Measure I).prod (volume : Measure I)),
        |G (graphonSolution f G hf hG W 2 (lpTopToTwo g) t p.1)
          (graphonSolution f G hf hG W 2 (lpTopToTwo g) t p.2)| ≤ C₁ := fun t ht ↦ by
    have hy_bd : ∀ᵐ y : I ∂volume,
        |(graphonSolution f G hf hG W 2 (lpTopToTwo g) t : I → ℝ) y| ≤ M₀ := by
      filter_upwards [coeFn_lpTopToTwo (graphonSolution f G hf hG W ∞ g t),
        Lp.ae_norm_le_norm_top (graphonSolution f G hf hG W ∞ g t)] with y hy hnorm
      rw [graphonSolution_lpTopToTwo, hy]
      exact (Real.norm_eq_abs _ ▸ hnorm).trans (hx_inf_bd t ht)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hy_bd,
      Measure.quasiMeasurePreserving_snd.ae hy_bd] with p hp1 hp2
    calc |G (graphonSolution f G hf hG W 2 (lpTopToTwo g) t p.1)
          (graphonSolution f G hf hG W 2 (lpTopToTwo g) t p.2)|
        ≤ |G 0 0| + LG * (|(graphonSolution f G hf hG W 2 (lpTopToTwo g) t : I → ℝ) p.1| +
            |(graphonSolution f G hf hG W 2 (lpTopToTwo g) t : I → ℝ) p.2|) := hG.abs_le _ _
      _ ≤ |G 0 0| + LG * (M₀ + M₀) := by gcongr; exact hG.nonneg
      _ = C₁ := by dsimp only [C₁]; ring
  let err : ℕ → Icc (0 : ℝ) T → ℝ := fun N t ↦
    ‖stepFunLp 2
        (finiteNetworkSolution f G hf hG (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ))
          (fun i j ↦ (inducedBlockMatrix W (N + 1) i j).2) (gN N) t.1) -
      graphonSolution f G hf hG W 2 (lpTopToTwo g) t.1‖
  let B : ℕ → ℝ := fun N ↦
    (‖stepFunLp 2 (gN N) - lpTopToTwo g‖ +
      C₁ * Real.sqrt (∫ p : I × I, (inducedStepGraphon W (N + 1) p.1 p.2 - W p.1 p.2) ^ 2
        ∂((volume : Measure I).prod (volume : Measure I))) * T) *
      Real.exp (3 * max Lf LG * T)
  have hB_bound : ∀ N : ℕ, ∀ t : Icc (0 : ℝ) T, err N t ≤ B N := fun N t ↦
    lemma_1_convergence f G hf hG hT.le W (N + 1) (gN N) _
      (isFiniteNetworkSolution_finiteNetworkSolution f G hf hG _ _ (gN N))
      (lpTopToTwo g) (graphonSolution f G hf hG W 2 (lpTopToTwo g))
      (isGraphonSolution_graphonSolution f G hf hG W 2 (lpTopToTwo g)) hGbd t.1 t.2
  have hB_tendsto : Filter.Tendsto B atTop (𝓝 0) := by
    have hW_sqrt : Filter.Tendsto (fun N : ℕ ↦ Real.sqrt (∫ p : I × I,
        (inducedStepGraphon W (N + 1) p.1 p.2 - W p.1 p.2) ^ 2
          ∂((volume : Measure I).prod (volume : Measure I)))) atTop (𝓝 0) := by
      have hc := (Real.continuous_sqrt.tendsto 0).comp (inducedStepGraphon_tendsto_L2 W)
      rwa [Real.sqrt_zero] at hc
    simpa only [mul_zero, zero_mul, add_zero] using
      ((hgN.add ((hW_sqrt.const_mul C₁).mul_const T)).mul_const _ : Filter.Tendsto B atTop _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB_tendsto
    (fun N ↦ le_ciSup_of_le ⟨B N, Set.forall_mem_range.mpr (hB_bound N)⟩
      ⟨0, le_rfl, hT.le⟩ (norm_nonneg _))
    fun N ↦ Real.iSup_le (hB_bound N) ((norm_nonneg _).trans (hB_bound N ⟨0, le_rfl, hT.le⟩))

/-- Corollary of Theorem 3 for cell-averaged initial data `cellAvgStep (N + 1) (lpTopToTwo g)`. -/
theorem theorem_3_convergence_cellAvg (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    {T : ℝ} (hT : 0 < T) (W : Graphon I (volume : Measure I))
    (g : Lp ℝ ∞ (volume : Measure I)) :
    Filter.Tendsto
      (fun N : ℕ ↦ ⨆ t : Icc (0 : ℝ) T,
        ‖stepFunLp 2
            (finiteNetworkSolution f G hf hG
              (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ))
              (fun i j ↦ (inducedBlockMatrix W (N + 1) i j).2)
              (cellAvgStep (N + 1) (lpTopToTwo g)) t.1) -
          graphonSolution f G hf hG W 2 (lpTopToTwo g) t.1‖)
      atTop (𝓝 0) := by
  refine theorem_3_convergence f G hf hG hT W g (fun N ↦ cellAvgStep (N + 1) (lpTopToTwo g)) ?_
  have htend := tendsto_cellAvgStepLp_L2 (lpTopToTwo g)
  rw [tendsto_iff_norm_sub_tendsto_zero] at htend
  simpa only [cellAvgStepLp_def] using htend

end ConvergenceTheorems

/-! ### 4. Definition 1 Weak Solution Bridge and Theorem 4 Galerkin Equivalence -/

section WeakAndGalerkin

/-- Bridge to Definition 1: every $L^2(I)$ graphon solution on $[0, T]$ defines
an element of `TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ (Lp ℝ 2 volume)) 0 T` solving
`IsWeakSolution` and agreeing with `x` a.e. on `(0, T)` and pointwise on `[0, T]`. -/
theorem isWeakSolution_of_isGraphonSolution (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    (W : Graphon I (volume : Measure I)) {T : ℝ} (hT : 0 < T)
    (g : Lp ℝ 2 (volume : Measure I)) (x : ℝ → Lp ℝ 2 (volume : Measure I))
    (hx : IsGraphonSolution f G hf hG W 2 g x) :
    ∃ u : TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume : Measure I))) 0 T,
      IsWeakSolution f G hf hG W hT g u ∧
        TauCeti.EvolutionSpace.value u =ᵐ[volume.restrict (Ioo 0 T)] x ∧
        ∀ t : Icc (0 : ℝ) T, TauCeti.EvolutionSpace.toContinuousMap hT u t = x t.1 := by
  let H := Lp ℝ 2 (volume : Measure I)
  let ι : H →L[ℝ] H := ContinuousLinearMap.id ℝ H
  let μT : Measure ℝ := volume.restrict (Ioo 0 T)
  rw [isGraphonSolution_iff] at hx
  have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun t ↦ (hx.2 t).continuousAt
  let x' : ℝ → H := fun t ↦ graphonRHSLp f G hf hG W 2 (x t)
  have hx'_cont : Continuous x' :=
    (lipschitzWith_graphonRHSLp f G hf hG W 2).continuous.comp hx_cont
  have mem_Ioo : ∀ {E : Type} [NormedAddCommGroup E] (φ : ℝ → E), Continuous φ →
      MemLp φ 2 μT := fun φ hφ ↦ by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ.continuousOn
    refine MemLp.of_bound hφ.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hC t ⟨ht.1.le, ht.2.le⟩
  have hx_mem : MemLp x 2 μT := mem_Ioo x hx_cont
  have hd_mem : MemLp (fun t ↦ ι.gelfandDual (x' t)) 2 μT :=
    mem_Ioo _ (ι.gelfandDual.continuous.comp hx'_cont)
  let uLp : Lp H 2 μT := hx_mem.toLp x
  let dLp : Lp (StrongDual ℝ H) 2 μT := hd_mem.toLp (fun t ↦ ι.gelfandDual (x' t))
  have hweak_raw : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (x t)) (fun t ↦ ι.gelfandDual (x' t)) 1 := by
    refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      ((ι.gelfandDual.continuous.comp hx_cont).locallyIntegrable.locallyIntegrableOn (Ioo 0 T))
      ((ι.gelfandDual.continuous.comp hx'_cont).locallyIntegrable.locallyIntegrableOn (Ioo 0 T))
      fun t _ ↦ ?_
    have hd : HasDerivAt (fun s ↦ ι.gelfandDual (x s)) (ι.gelfandDual (x' t)) t :=
      ι.gelfandDual.hasFDerivAt.comp_hasDerivAt t (hx.2 t)
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      hd.hasFDerivAt.hasLineDerivAt 1
  have hu_ae : (fun t ↦ ι.gelfandDual (x t)) =ᵐ[μT] fun t ↦ ι.gelfandDual (ι (uLp t)) := by
    filter_upwards [hx_mem.coeFn_toLp] with t ht
    change ι.gelfandDual (x t) = ι.gelfandDual (uLp t); rw [ht]
  let u : TauCeti.EvolutionSpace ι 0 T := TauCeti.EvolutionSpace.mk uLp dLp
    ((hweak_raw.congr_ae hu_ae).congr_ae_deriv hd_mem.coeFn_toLp.symm)
  have hval_ae : (TauCeti.EvolutionSpace.value u : ℝ → H) =ᵐ[μT] x := by
    rw [TauCeti.EvolutionSpace.value_mk]; exact hx_mem.coeFn_toLp
  have hderiv_ae : (TauCeti.EvolutionSpace.timeDeriv u : ℝ → StrongDual ℝ H) =ᵐ[μT]
      fun t ↦ ι.gelfandDual (x' t) := by
    rw [TauCeti.EvolutionSpace.timeDeriv_mk]; exact hd_mem.coeFn_toLp
  have hw : TauCeti.EvolutionSpace.toContinuousMap hT u =
      ⟨fun t : Icc (0 : ℝ) T ↦ x t.1, hx_cont.comp continuous_subtype_val⟩ := by
    rw [TauCeti.EvolutionSpace.toContinuousMap_eq_iff]
    filter_upwards [hval_ae, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    change ι (TauCeti.EvolutionSpace.value u t) = x (projIcc 0 T hT.le t).1
    rw [congrArg Subtype.val (Set.projIcc_of_mem hT.le ⟨hmem.1.le, hmem.2.le⟩)]; exact ht
  have htoCont : ∀ t : Icc (0 : ℝ) T, TauCeti.EvolutionSpace.toContinuousMap hT u t = x t.1 :=
    fun t ↦ by rw [hw]; rfl
  refine ⟨u, ?_, hval_ae, htoCont⟩
  rw [isWeakSolution_iff]
  refine ⟨by rw [htoCont ⟨0, le_rfl, hT.le⟩, hx.1], ?_⟩
  filter_upwards [hval_ae, hderiv_ae] with t hvt hdt v
  rw [hdt, ContinuousLinearMap.gelfandDual_apply, hvt]
  change ⟪x' t, v⟫_ℝ - ⟪graphonRHSLp f G hf hG W 2 (x t), v⟫_ℝ = 0
  exact sub_self _

/-- Inner product of `graphonRHSLp ... (stepFunLp 2 u)` against the $i$-th basis indicator
`stepFunLp 2 (Pi.single i 1)` equals `N⁻¹ * finiteNetworkRHS ... u i`, proving the $1/N$
normalization in v2 Theorem 3 (`\eqref{eq_19}`–`\eqref{eq_20}`). -/
theorem inner_graphonRHSLp_stepFunLp_single (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    (W : Graphon I (volume : Measure I)) {N : ℕ} [NeZero N]
    (u : Fin N → ℝ) (i : Fin N) :
    ⟪graphonRHSLp f G hf hG W 2 (stepFunLp 2 u), stepFunLp 2 (Pi.single i (1 : ℝ))⟫_ℝ =
      (N : ℝ)⁻¹ *
        finiteNetworkRHS f G (fun j k ↦ (inducedBlockMatrix W N j k : ℝ)) u i := by
  classical
  rw [L2.inner_def]
  have hf_slice : ∀ y : I, Integrable (fun y' : I ↦ W y y' * G (u (cellFin N y)) (stepFun u y'))
      volume := fun y ↦ by
    have hmeas : AEStronglyMeasurable
        (fun y' : I ↦ W y y' * G (u (cellFin N y)) (stepFun u y')) volume :=
      ((W.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mul
        ((hG.continuous.comp (continuous_const.prodMk continuous_id)).comp_aestronglyMeasurable
          (measurable_stepFun u).aestronglyMeasurable)
    let M : ℝ := |G 0 0| + LG * (|u (cellFin N y)| +
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |u j|))
    refine Integrable.of_bound hmeas M (ae_of_all _ fun y' ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (W.nonneg y y')]
    refine (mul_le_of_le_one_left (abs_nonneg _) (W.le_one y y')).trans ((hG.abs_le _ _).trans ?_)
    have hsup : |stepFun u y'| ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |u j|) := by
      rw [stepFun_apply]
      exact Finset.le_sup' (fun j ↦ |u j|) (Finset.mem_univ (cellFin N y'))
    dsimp only [M]
    gcongr
    exact hG.nonneg
  have hcongr : ∫ y : I, ⟪(graphonRHSLp f G hf hG W 2 (stepFunLp 2 u) : I → ℝ) y,
        (stepFunLp 2 (Pi.single i (1 : ℝ)) : I → ℝ) y⟫_ℝ =
      ∫ y : I, (cellFin N ⁻¹' {i}).indicator
        (fun y ↦ f (u i) + ∫ y' : I, W y y' * G (u i) (stepFun u y')) y := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_graphonRHSLp f G hf hG W 2 (stepFunLp 2 u),
      coeFn_stepFunLp 2 u, coeFn_stepFunLp 2 (Pi.single i (1 : ℝ))] with y hRHS hu hchi
    rw [hRHS, hchi, graphonRHSMap_def, graphonCouplingMap_def]
    dsimp only
    rw [hu, stepFun_apply, stepFun_apply, RCLike.inner_apply, conj_trivial]
    have hint_y' : ∫ y' : I, W y y' * G (u (cellFin N y)) ((stepFunLp 2 u : I → ℝ) y') =
        ∫ y' : I, W y y' * G (u (cellFin N y)) (stepFun u y') := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_stepFunLp 2 u] with y' hy'; rw [hy']
    rw [hint_y']
    by_cases hyi : cellFin N y = i
    · rw [Set.indicator_of_mem hyi, hyi, Pi.single_eq_same, one_mul]
    · rw [Set.indicator_of_notMem hyi, Pi.single_eq_of_ne hyi, zero_mul]
  rw [hcongr, integral_indicator (measurableSet_cellFin_singleton N i)]
  have h_split_y' : ∀ y ∈ cellFin N ⁻¹' {i},
      ∫ y' : I, W y y' * G (u i) (stepFun u y') =
        ∑ j : Fin N, G (u i) (u j) * ∫ y' in cellFin N ⁻¹' {j}, W y y' := fun y hy ↦ by
    have hyi : cellFin N y = i := hy
    rw [← setIntegral_univ, ← iUnion_cellFin N,
      integral_biUnion_finset Finset.univ (fun j _ ↦ measurableSet_cellFin_singleton N j)
        (pairwiseDisjoint_cellFin N) (fun _ _ ↦ (hyi ▸ hf_slice y).integrableOn)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hconst : EqOn (fun y' : I ↦ W y y' * G (u i) (stepFun u y'))
        (fun y' : I ↦ G (u i) (u j) * W y y') (cellFin N ⁻¹' {j}) := fun y' hy' ↦ by
      have hyj : cellFin N y' = j := hy'; dsimp only; rw [stepFun_apply, hyj, mul_comm]
    rw [setIntegral_congr_fun (measurableSet_cellFin_singleton N j) hconst, integral_const_mul]
  have h_outer : ∫ y in cellFin N ⁻¹' {i},
      (f (u i) + ∫ y' : I, W y y' * G (u i) (stepFun u y')) =
      ∫ y in cellFin N ⁻¹' {i}, (f (u i) +
        ∑ j : Fin N, G (u i) (u j) * ∫ y' in cellFin N ⁻¹' {j}, W y y') :=
    setIntegral_congr_fun (measurableSet_cellFin_singleton N i) fun y hy ↦ by rw [h_split_y' y hy]
  have hW_slice_int : ∀ j : Fin N,
      IntegrableOn (fun y : I ↦ G (u i) (u j) * ∫ y' in cellFin N ⁻¹' {j}, W y y')
        (cellFin N ⁻¹' {i}) volume := fun j ↦ by
    have hmeas_y : AEStronglyMeasurable
        (fun y : I ↦ ∫ y' in cellFin N ⁻¹' {j}, W y y') (volume.restrict (cellFin N ⁻¹' {i})) := by
      have hW_sub : AEStronglyMeasurable
          (fun p : I × I ↦ (Set.univ ×ˢ (cellFin N ⁻¹' {j})).indicator
            (Function.uncurry ⇑W) p) (volume.prod volume) :=
        W.measurable.aestronglyMeasurable.indicator
          (MeasurableSet.univ.prod (measurableSet_cellFin_singleton N j))
      have heq : (fun y : I ↦ ∫ y' in cellFin N ⁻¹' {j}, W y y') =
          fun y : I ↦ ∫ y' : I,
            (Set.univ ×ˢ (cellFin N ⁻¹' {j})).indicator (Function.uncurry ⇑W) (y, y') := by
        funext y
        rw [← integral_indicator (measurableSet_cellFin_singleton N j)]
        congr 1; funext y'
        by_cases h : y' ∈ cellFin N ⁻¹' {j}
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem (Set.mk_mem_prod trivial h),
            Function.uncurry_apply_pair]
        · rw [Set.indicator_of_notMem h,
            Set.indicator_of_notMem (fun hm ↦ h (Set.mem_prod.mp hm).2)]
      rw [heq]; exact hW_sub.integral_prod_right'.restrict
    refine (Integrable.of_bound hmeas_y 1 (ae_of_all _ fun y ↦ ?_)).const_mul (G (u i) (u j))
    rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg
      (measurableSet_cellFin_singleton N j) fun y' _ ↦ W.nonneg y y')]
    have hW_int_y : IntegrableOn (fun y' : I ↦ W y y') (cellFin N ⁻¹' {j}) volume :=
      Integrable.of_bound
        (W.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.restrict
        1 (ae_of_all _ fun y' ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (W.nonneg y y')]; exact W.le_one y y')
    have hslice_le : ∫ y' in cellFin N ⁻¹' {j}, W y y' ≤ ∫ _ in cellFin N ⁻¹' {j}, (1 : ℝ) :=
      setIntegral_mono_on hW_int_y (integrableOn_const (measure_ne_top _ _))
        (measurableSet_cellFin_singleton N j) fun y' _ ↦ W.le_one y y'
    rw [setIntegral_const, smul_eq_mul, volume_real_cellFin_singleton, mul_one] at hslice_le
    exact hslice_le.trans (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (NeZero.pos N)))
  have hsum_int : Integrable (fun y : I ↦
      ∑ j : Fin N, G (u i) (u j) * ∫ y' in cellFin N ⁻¹' {j}, W y y')
      (volume.restrict (cellFin N ⁻¹' {i})) :=
    MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hW_slice_int j
  rw [h_outer, integral_add (integrableOn_const (measure_ne_top _ _)) hsum_int,
    setIntegral_const, smul_eq_mul, volume_real_cellFin_singleton,
    integral_finsetSum _ (fun j _ ↦ hW_slice_int j), finiteNetworkRHS_def]
  dsimp only
  rw [mul_add, mul_left_comm]
  congr 1
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul,
    (setIntegral_prod (fun p : I × I ↦ W p.1 p.2)
      W.toSymmKernel.integrable_uncurry.integrableOn).symm,
    inducedBlockMatrix_apply]
  field_simp [hN]

private def cellAvgCLM (N : ℕ) [NeZero N] :
    Lp ℝ 2 (volume : Measure I) →L[ℝ] (Fin N → ℝ) where
  toFun g i := (N : ℝ) * ⟪g, stepFunLp 2 (Pi.single i (1 : ℝ))⟫_ℝ
  map_add' g₁ g₂ := by ext i; simp [inner_add_left, mul_add]
  map_smul' c g := by ext i; simp [inner_smul_left, mul_left_comm]
  cont := continuous_pi fun _ ↦ continuous_const.mul (continuous_id.inner continuous_const)

private lemma cellAvgCLM_apply (N : ℕ) [NeZero N] (g : Lp ℝ 2 (volume : Measure I)) :
    cellAvgCLM N g = cellAvgStep N g := by
  ext i
  change (N : ℝ) * ⟪g, stepFunLp 2 (Pi.single i (1 : ℝ))⟫_ℝ = cellAvgStep N g i
  rw [inner_lp_stepFunLp_single, cellAvgStep_apply]

private lemma cellAvgCLM_stepFunLp (N : ℕ) [NeZero N] (u : Fin N → ℝ) :
    cellAvgCLM N (stepFunLp 2 u) = u := by
  rw [cellAvgCLM_apply, cellAvgStep_stepFunLp]

/-- v2 Theorem 3 (`\label{sec_galerkin}`, `\eqref{eq_19}`–`\eqref{eq:galerkin_approx}`): a curve
`t ↦ stepFunLp 2 (xN t)` in `span { χ_{I_{N,i}} }` solves the Galerkin projection of
`\eqref{eq_18b}` onto `span { χ_{I_{N,i}} }` with projected initial value `cellAvgStepLp N g`
if and only if `xN` solves the $1/N$-normalized finite-network IVP `IsFiniteNetworkSolution` for
`inducedBlockMatrix W N` with initial value `cellAvgStep N g`. -/
theorem theorem_4_galerkin_equiv (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    (W : Graphon I (volume : Measure I)) {N : ℕ} [NeZero N]
    (g : Lp ℝ 2 (volume : Measure I)) (xN : ℝ → Fin N → ℝ) :
    (stepFunLp 2 (xN 0) = cellAvgStepLp N g ∧
      ∃ xN_deriv : ℝ → Fin N → ℝ, ∀ t : ℝ,
        HasDerivAt (fun s ↦ stepFunLp 2 (xN s)) (stepFunLp 2 (xN_deriv t)) t ∧
          ∀ i : Fin N,
            ⟪stepFunLp 2 (xN_deriv t) - graphonRHSLp f G hf hG W 2 (stepFunLp 2 (xN t)),
              stepFunLp 2 (Pi.single i (1 : ℝ))⟫_ℝ = 0) ↔
      IsFiniteNetworkSolution f G (fun i j ↦ (inducedBlockMatrix W N i j : ℝ))
        (cellAvgStep N g) xN := by
  classical
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsum_single : ∀ (v : Fin N → ℝ) (i : Fin N),
      ∑ j : Fin N, v j * (Pi.single i (1 : ℝ) : Fin N → ℝ) j = v i := fun v i ↦ by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  constructor
  · rintro ⟨h0, xN_deriv, hgal⟩
    rw [isFiniteNetworkSolution_iff]
    refine ⟨?_, fun t ↦ ?_⟩
    · rw [cellAvgStepLp_def] at h0; exact stepFunLp_injective N h0
    · obtain ⟨hderiv_lp, hproj⟩ := hgal t
      have hderiv_coord := (cellAvgCLM N).hasFDerivAt.comp_hasDerivAt t hderiv_lp
      change HasDerivAt (fun s ↦ cellAvgCLM N (stepFunLp 2 (xN s)))
        (cellAvgCLM N (stepFunLp 2 (xN_deriv t))) t at hderiv_coord
      simp only [cellAvgCLM_stepFunLp] at hderiv_coord
      have hrhs_eq : xN_deriv t =
          finiteNetworkRHS f G (fun i j ↦ (inducedBlockMatrix W N i j : ℝ)) (xN t) := by
        ext i
        have hi := hproj i
        rw [inner_sub_left, sub_eq_zero, inner_stepFunLp_eq,
          inner_graphonRHSLp_stepFunLp_single, hsum_single] at hi
        exact mul_left_cancel₀ (inv_ne_zero hN) hi
      rwa [hrhs_eq] at hderiv_coord
  · intro hxN
    rw [isFiniteNetworkSolution_iff] at hxN
    refine ⟨by rw [hxN.1, cellAvgStepLp_def],
      fun t ↦ finiteNetworkRHS f G (fun i j ↦ (inducedBlockMatrix W N i j : ℝ)) (xN t),
      fun t ↦ ⟨?_, fun i ↦ ?_⟩⟩
    · have hcomp := (stepFunLpCLM 2 (N := N)).hasFDerivAt.comp_hasDerivAt t (hxN.2 t)
      change HasDerivAt (fun s ↦ stepFunLpCLM 2 (xN s))
        (stepFunLpCLM 2 (finiteNetworkRHS f G
          (fun i j ↦ (inducedBlockMatrix W N i j : ℝ)) (xN t))) t at hcomp
      simpa only [stepFunLpCLM_apply] using hcomp
    · rw [inner_sub_left, inner_stepFunLp_eq, inner_graphonRHSLp_stepFunLp_single,
        hsum_single, sub_self]

/-- Derivative-free-of-witness variant of `theorem_4_galerkin_equiv` expressed directly using
`DifferentiableAt` and `deriv` of `t ↦ stepFunLp 2 (xN t)`. -/
theorem theorem_4_galerkin_equiv_deriv (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    (W : Graphon I (volume : Measure I)) {N : ℕ} [NeZero N]
    (g : Lp ℝ 2 (volume : Measure I)) (xN : ℝ → Fin N → ℝ) :
    (stepFunLp 2 (xN 0) = cellAvgStepLp N g ∧
      ∀ t : ℝ,
        DifferentiableAt ℝ (fun s ↦ stepFunLp 2 (xN s)) t ∧
          ∀ i : Fin N,
            ⟪deriv (fun s ↦ stepFunLp 2 (xN s)) t -
                graphonRHSLp f G hf hG W 2 (stepFunLp 2 (xN t)),
              stepFunLp 2 (Pi.single i (1 : ℝ))⟫_ℝ = 0) ↔
      IsFiniteNetworkSolution f G (fun i j ↦ (inducedBlockMatrix W N i j : ℝ))
        (cellAvgStep N g) xN := by
  rw [← theorem_4_galerkin_equiv f G hf hG W g xN]
  constructor
  · rintro ⟨h0, hdiff⟩
    refine ⟨h0, fun t ↦ deriv xN t, fun t ↦ ?_⟩
    have hcoord_diff : DifferentiableAt ℝ xN t := by
      have hc := (cellAvgCLM N).differentiableAt.comp t (hdiff t).1
      change DifferentiableAt ℝ (fun s ↦ cellAvgCLM N (stepFunLp 2 (xN s))) t at hc
      simpa only [cellAvgCLM_stepFunLp] using hc
    have hlp_deriv : HasDerivAt (fun s ↦ stepFunLp 2 (xN s)) (stepFunLp 2 (deriv xN t)) t := by
      have hc := (stepFunLpCLM 2 (N := N)).hasFDerivAt.comp_hasDerivAt t hcoord_diff.hasDerivAt
      change HasDerivAt (fun s ↦ stepFunLpCLM 2 (xN s)) (stepFunLpCLM 2 (deriv xN t)) t at hc
      simpa only [stepFunLpCLM_apply] using hc
    exact ⟨hlp_deriv, fun i ↦ by rw [← hlp_deriv.deriv]; exact (hdiff t).2 i⟩
  · rintro ⟨h0, xN_deriv, hgal⟩
    exact ⟨h0, fun t ↦ ⟨(hgal t).1.differentiableAt, fun i ↦ by
      rw [(hgal t).1.deriv]; exact (hgal t).2 i⟩⟩

/-- Counterexample showing that the literal unnormalized finite-network RHS `\eqref{eq_20}` fails
the Galerkin projection equivalence (`\eqref{eq_19}`): for $N = 2$, $W \equiv 1$, $f \equiv 0$,
$G \equiv 1$, and $\mathbf{u} = 0$, the unnormalized RHS evaluates to $2 \ne 1$, and its step
embedding violates both equality with `graphonRHSLp` and orthogonality of the Galerkin residual. -/
theorem galerkin_unnormalized_counterexample :
    let W : Graphon I (volume : Measure I) := Graphon.const volume 1
    let f : ℝ → ℝ := fun _ ↦ 0
    let G : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    have hf : IsSelfLipschitz f 0 := (isSelfLipschitz_iff f 0).mpr fun _ _ ↦ by simp [f]
    have hG : IsCouplingLipschitz G 0 :=
      (isCouplingLipschitz_iff G 0).mpr fun _ _ _ _ ↦ by simp [G]
    let A : Fin 2 → Fin 2 → ℝ := fun i j ↦ (inducedBlockMatrix W 2 i j : ℝ)
    let u₀ : Fin 2 → ℝ := 0
    IsGraphonAEContinuous W ∧
      unnormalizedFiniteNetworkRHS f G A u₀ 0 = 2 ∧
      finiteNetworkRHS f G A u₀ 0 = 1 ∧
      unnormalizedFiniteNetworkRHS f G A u₀ 0 ≠ finiteNetworkRHS f G A u₀ 0 ∧
      stepFunLp 2 (unnormalizedFiniteNetworkRHS f G A u₀) ≠
        graphonRHSLp f G hf hG W 2 (stepFunLp 2 u₀) ∧
      ⟪stepFunLp 2 (unnormalizedFiniteNetworkRHS f G A u₀) -
          graphonRHSLp f G hf hG W 2 (stepFunLp 2 u₀),
        stepFunLp 2 (Pi.single (0 : Fin 2) (1 : ℝ))⟫_ℝ ≠ 0 := by
  intro W f G hf hG A u₀
  have hW_cont : IsGraphonAEContinuous W := by
    rw [isGraphonAEContinuous_iff]
    have hW_eq : (fun q : I × I ↦ W q.1 q.2) = fun _ ↦ (1 : ℝ) := by
      funext q; dsimp [W]; rw [Graphon.const_apply]; rfl
    rw [hW_eq]; exact ae_of_all _ fun _ ↦ continuousAt_const
  have hA : ∀ i j : Fin 2, A i j = 1 := fun i j ↦ by
    dsimp only [A]; rw [inducedBlockMatrix_eq_setAverage]
    have hconst : ∀ᵐ p : I × I ∂((volume : Measure I).prod (volume : Measure I)),
        p ∈ (cellFin 2 ⁻¹' {i}) ×ˢ (cellFin 2 ⁻¹' {j}) → W p.1 p.2 = (1 : ℝ) :=
      ae_of_all _ fun p _ ↦ by dsimp [W]; rw [Graphon.const_apply]; rfl
    have hvol : ((volume : Measure I).prod (volume : Measure I))
        ((cellFin 2 ⁻¹' {i}) ×ˢ (cellFin 2 ⁻¹' {j})) ≠ 0 := by
      rw [Measure.prod_prod, preimage_cellFin_singleton, preimage_cellFin_singleton,
        volume_preimage_cellIdx i.isLt, volume_preimage_cellIdx j.isLt]; norm_num
    rw [setAverage_congr_fun (measurableSet_cellFin_rect 2 i j) hconst,
      setAverage_const hvol (measure_ne_top _ _)]
  have hunnorm : unnormalizedFiniteNetworkRHS f G A u₀ 0 = 2 := by
    rw [unnormalizedFiniteNetworkRHS_def]; simp [f, G, hA]
  have hnorm : finiteNetworkRHS f G A u₀ 0 = 1 := by
    rw [finiteNetworkRHS_def]; simp [f, G, hA]
  have hinner :
      ⟪stepFunLp 2 (unnormalizedFiniteNetworkRHS f G A u₀) -
          graphonRHSLp f G hf hG W 2 (stepFunLp 2 u₀),
        stepFunLp 2 (Pi.single (0 : Fin 2) (1 : ℝ))⟫_ℝ = 1 / 2 := by
    rw [inner_sub_left, inner_stepFunLp_eq, inner_graphonRHSLp_stepFunLp_single]
    have hsum : ∑ j : Fin 2, unnormalizedFiniteNetworkRHS f G A u₀ j *
        (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) j =
        unnormalizedFiniteNetworkRHS f G A u₀ 0 := by rw [Fin.sum_univ_two]; simp
    rw [hsum, hunnorm, hnorm]; norm_num
  have hinner_ne :
      ⟪stepFunLp 2 (unnormalizedFiniteNetworkRHS f G A u₀) -
          graphonRHSLp f G hf hG W 2 (stepFunLp 2 u₀),
        stepFunLp 2 (Pi.single (0 : Fin 2) (1 : ℝ))⟫_ℝ ≠ 0 := by rw [hinner]; norm_num
  have hstep_ne : stepFunLp 2 (unnormalizedFiniteNetworkRHS f G A u₀) ≠
      graphonRHSLp f G hf hG W 2 (stepFunLp 2 u₀) := fun heq ↦ by
    apply hinner_ne; rw [heq, sub_self, inner_zero_left]
  exact ⟨hW_cont, hunnorm, hnorm, by rw [hunnorm, hnorm]; norm_num, hstep_ne, hinner_ne⟩

end WeakAndGalerkin

end Papers.arxiv_2503_17268
