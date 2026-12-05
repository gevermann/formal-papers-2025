module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Ghergu, Nikos I. Kavallaris,
   Yasuhito Miyamoto, "The Gierer-Meinhardt system in the entire space with non-local
   proliferation rates", arXiv:2506.12426, https://arxiv.org/abs/2506.12426, DOI:
   https://doi.org/10.1016/j.jde.2025.113559. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Papers.arxiv_2506_12426.Defs

import PaperLib.Analysis.EllipticPDE.SemilinearDirichlet
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Compact
import Papers.arxiv_2506_12426.DecoupledOperator
import Papers.arxiv_2506_12426.KernelAsymptotics
import Papers.arxiv_2506_12426.KernelHolder
import Papers.arxiv_2506_12426.ParameterThresholds
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Topology.ContinuousMap.Ascoli
import TauCeti.Topology.MetricSpace.Holder

/-!
# Exhausting-Ball $C^2$ Limit, Unified Existence Engine, and Exponential-Decay Solutions

This module completes the exhausting-ball diagonal compactness and Lebesgue dominated convergence
passage to the whole-space limit on $\mathbb{R}^N$, establishes a unified profile-convolution
existence theorem for positive classical solutions of the steady-state non-local Gierer-Meinhardt
system, and proves the main existence theorem under exponential kernel decay together with a
concrete multidimensional $\mathbb{R}^3$ witness (`arXiv:2506.12426v1`), proved under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2506.12426».exists_isPositiveClassicalSolution_of_profile_conv`: unified
  whole-space existence engine producing mortality thresholds $c, C > 0$ such that whenever
  $\lambda > 0$, $\mu \ge C$, and $\lambda^{p(s+1)/q - m} \ge c \mu$, the non-local
  Gierer-Meinhardt system admits a positive classical solution $(u, v) \in C^2(\mathbb{R}^N) \times
  C^2(\mathbb{R}^N)$ vanishing at infinity.
* `Papers.«arxiv-2506.12426».exists_isPositiveClassicalSolution_expKernel`: existence of positive
  classical solutions on $\mathbb{R}^N$ in the anti-Turing regime $0 < \sigma \le 1$ when the
  inhomogeneity satisfies $\rho(x) \simeq (1 + \|x\|)^{-a} e^{-b \|x\|}$ ($a \ge 0$, $b > 0$) and
  the admissible kernel $J$ satisfies exponential decay with threshold $M_J > (a + b) \max\{m, p\}$.
* `Papers.«arxiv-2506.12426».expKernel_existence_witness_dim3`: concrete joint satisfiability and
  existence witness on $\mathbb{R}^3$ for the benchmark kernel $J(y) = (1 + \|y\|)^{-1} e^{-5\|y\|}$
  and source profile $\rho = \Psi_{1,1}$.

## Source correspondence

* Section 2, Theorem 2.1 (`\label{ths}`, `\eqref{ro}`, `\eqref{mj}`, `\eqref{lm}`, lines 289–303):
  `exists_isPositiveClassicalSolution_expKernel`, `expKernel_existence_witness_dim3`.
* Section 4, exhausting-ball compactness and dominated-convergence limit (`\eqref{eqws}`,
  `\eqref{eqi3}`–`\eqref{eqi4}`, lines 913–959):
  `exists_isPositiveClassicalSolution_of_profile_conv`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_12426

open Filter Function InnerProductSpace Laplacian MeasureTheory Metric Real Set TauCeti TauCeti.PDE
open scoped ContDiff NNReal ENNReal Topology

/-! ### 1. Whole-space 2-jet diagonal compactness on exhausting balls -/

private abbrev WholeJetSpace (d m : ℕ) :=
  Fin m → ℝ × (EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ)

private lemma equicontinuous_of_lip_add_holder {X Y ι : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : ι → C(X, Y)} {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    {α : ℝ} (hα : 0 < α)
    (hdist : ∀ j x y, dist (f j x) (f j y) ≤ C₁ * dist x y + C₂ * dist x y ^ α) :
    Equicontinuous fun j ↦ ⇑(f j) := by
  intro x
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  let D : ℝ := 2 * (C₁ + C₂ + 1)
  have hD : 0 < D := by positivity
  refine ⟨min (ε / D) ((ε / D) ^ α⁻¹),
    lt_min (div_pos hε hD) (Real.rpow_pos_of_pos (div_pos hε hD) _), fun y hy j ↦ ?_⟩
  rw [dist_comm] at hy
  have hy1 : dist x y ≤ ε / D := hy.le.trans (min_le_left _ _)
  have hy2 : dist x y ^ α ≤ ε / D :=
    (Real.rpow_le_rpow dist_nonneg (hy.le.trans (min_le_right _ _)) hα.le).trans_eq
      (by rw [← Real.rpow_mul (div_nonneg hε.le hD.le), inv_mul_cancel₀ hα.ne', Real.rpow_one])
  calc dist (f j x) (f j y) ≤ C₁ * dist x y + C₂ * dist x y ^ α := hdist j x y
    _ ≤ (C₁ + C₂) * (ε / D) := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hy1 hC₁) (mul_le_mul_of_nonneg_left hy2 hC₂)
    _ < D * (ε / D) := mul_lt_mul_of_pos_right (by change C₁ + C₂ < 2 * (C₁ + C₂ + 1); linarith)
        (div_pos hε hD)
    _ = ε := mul_div_cancel₀ ε hD.ne'

private def wholeJetOnBall {d m : ℕ}
    {w : ℕ → EuclideanSpace ℝ (Fin (d + 1)) → (Fin m → ℝ)}
    (hw_cd : ∀ k, ContDiff ℝ 2 (w k)) (M k : ℕ) :
    C(closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) ((M : ℝ) + 1), WholeJetSpace d m) :=
  ⟨fun x i ↦ (w k x.1 i, fderiv ℝ (fun y ↦ w k y i) x.1,
      fderiv ℝ (fderiv ℝ (fun y ↦ w k y i)) x.1), by
    refine continuous_pi fun i ↦ ?_
    have hcd := contDiff_pi.mp (hw_cd k) i
    have hf1 : ContDiff ℝ 1 (fderiv ℝ (fun y ↦ w k y i)) :=
      ((contDiff_succ_iff_fderiv (n := (1 : ℕ))).mp hcd).2.2
    exact (hcd.continuous.comp continuous_subtype_val).prodMk
      ((hf1.continuous.comp continuous_subtype_val).prodMk
        ((hf1.continuous_fderiv one_ne_zero).comp continuous_subtype_val))⟩

private def shiftedJetOnBall {d m : ℕ}
    {w : ℕ → EuclideanSpace ℝ (Fin (d + 1)) → (Fin m → ℝ)}
    (hw_cd : ∀ k, ContDiff ℝ 2 (w k)) (M k : ℕ) :
    C(closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) ((M : ℝ) + 1), WholeJetSpace d m) :=
  wholeJetOnBall hw_cd M (max k M)

private lemma isCompact_closure_range_shiftedJetOnBall {d m : ℕ}
    {w : ℕ → EuclideanSpace ℝ (Fin (d + 1)) → (Fin m → ℝ)}
    (hw_cd : ∀ k, ContDiff ℝ 2 (w k))
    {M₀ : ℝ} (hw_bdd : ∀ k x, ‖w k x‖ ≤ M₀)
    {ν : ℝ≥0} (hν : 0 < ν) {M₁ M₂ K₂ : ℕ → ℝ}
    (hM₁ : ∀ (M k : ℕ), M ≤ k → ∀ x ∈ closedBall 0 ((M : ℝ) + 1), ∀ i : Fin m,
      ‖fderiv ℝ (fun y ↦ w k y i) x‖ ≤ M₁ M)
    (hM₂ : ∀ (M k : ℕ), M ≤ k → ∀ x ∈ closedBall 0 ((M : ℝ) + 1), ∀ i : Fin m,
      ‖iteratedFDeriv ℝ 2 (fun y ↦ w k y i) x‖ ≤ M₂ M)
    (hK₂ : ∀ (M k : ℕ), M ≤ k → ∀ i : Fin m,
      HolderOnWith (K₂ M).toNNReal ν (iteratedFDeriv ℝ 2 (fun y ↦ w k y i))
        (closedBall 0 ((M : ℝ) + 1)))
    (M : ℕ) :
    IsCompact (closure (range (shiftedJetOnBall hw_cd M))) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let B : Set E := closedBall 0 ((M : ℝ) + 1)
  let C₁ : ℝ := max (max (M₁ M) 0) (max (M₂ M) 0)
  let C₂ : ℝ := max (K₂ M) 0
  let Q_rad : ℝ := max (max M₀ 0) C₁
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := by positivity
  have hQ : 0 ≤ Q_rad := by positivity
  refine ArzelaAscoli.isCompact_closure_range_of_equicontinuous
    (equicontinuous_of_lip_add_holder hC₁ hC₂ (NNReal.coe_pos.mpr hν) fun k x y ↦ ?_)
    fun x ↦ ⟨closedBall 0 Q_rad, isCompact_closedBall 0 Q_rad, fun k ↦ ?_⟩
  · set j := max k M
    have hj : M ≤ j := le_max_right k M
    rw [dist_pi_le_iff (by positivity)]
    intro i
    change dist (w j x.1 i, fderiv ℝ (fun z ↦ w j z i) x.1,
        fderiv ℝ (fderiv ℝ (fun z ↦ w j z i)) x.1)
      (w j y.1 i, fderiv ℝ (fun z ↦ w j z i) y.1,
        fderiv ℝ (fderiv ℝ (fun z ↦ w j z i)) y.1) ≤ _
    rw [Prod.dist_eq, Prod.dist_eq]
    have hcd_i := contDiff_pi.mp (hw_cd j) i
    have hf1_i : ContDiff ℝ 1 (fderiv ℝ (fun z ↦ w j z i)) :=
      ((contDiff_succ_iff_fderiv (n := (1 : ℕ))).mp hcd_i).2.2
    have hlip0 : LipschitzOnWith C₁.toNNReal (fun z ↦ w j z i) B :=
      Convex.lipschitzOnWith_of_nnNorm_fderiv_le
        (fun z _ ↦ hcd_i.differentiable two_ne_zero z)
        (fun z hz ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hC₁]
          exact (hM₁ M j hj z hz i).trans ((le_max_left _ _).trans (le_max_left _ _)))
        (convex_closedBall 0 _)
    have hlip1 : LipschitzOnWith C₁.toNNReal (fderiv ℝ (fun z ↦ w j z i)) B :=
      Convex.lipschitzOnWith_of_nnNorm_fderiv_le
        (fun z _ ↦ hf1_i.differentiable one_ne_zero z)
        (fun z hz ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hC₁,
            ← continuousMultilinearCurryFin2_iteratedFDeriv_two (𝕜 := ℝ),
            LinearIsometryEquiv.norm_map]
          exact (hM₂ M j hj z hz i).trans ((le_max_left _ _).trans (le_max_right _ _)))
        (convex_closedBall 0 _)
    have hd0 : dist (w j x.1 i) (w j y.1 i) ≤ C₁ * dist x y := by
      simpa only [Real.coe_toNNReal _ hC₁, Subtype.dist_eq] using
        hlip0.dist_le_mul x.1 x.2 y.1 y.2
    have hd1 : dist (fderiv ℝ (fun z ↦ w j z i) x.1)
        (fderiv ℝ (fun z ↦ w j z i) y.1) ≤ C₁ * dist x y := by
      simpa only [Real.coe_toNNReal _ hC₁, Subtype.dist_eq] using
        hlip1.dist_le_mul x.1 x.2 y.1 y.2
    have hd2 : dist (fderiv ℝ (fderiv ℝ (fun z ↦ w j z i)) x.1)
        (fderiv ℝ (fderiv ℝ (fun z ↦ w j z i)) y.1) ≤ C₂ * dist x y ^ (ν : ℝ) := by
      have hh := ((holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two _).mpr
        (hK₂ M j hj i)).dist_le x.2 y.2
      refine hh.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _))
      rw [← Real.coe_toNNReal C₂ hC₂]
      exact NNReal.coe_le_coe.mpr (Real.toNNReal_mono (le_max_left _ _))
    have h1n : 0 ≤ C₁ * dist x y := mul_nonneg hC₁ dist_nonneg
    have h2n : 0 ≤ C₂ * dist x y ^ (ν : ℝ) := mul_nonneg hC₂ (Real.rpow_nonneg dist_nonneg _)
    exact max_le (hd0.trans (le_add_of_nonneg_right h2n))
      (max_le (hd1.trans (le_add_of_nonneg_right h2n)) (hd2.trans (le_add_of_nonneg_left h1n)))
  · set j := max k M
    have hj : M ≤ j := le_max_right k M
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hQ]
    intro i
    change ‖(w j x.1 i, fderiv ℝ (fun z ↦ w j z i) x.1,
      fderiv ℝ (fderiv ℝ (fun z ↦ w j z i)) x.1)‖ ≤ Q_rad
    rw [Prod.norm_def, Prod.norm_def]
    dsimp only
    refine max_le (((norm_le_pi_norm (w j x.1) i).trans (hw_bdd j x.1)).trans
      ((le_max_left M₀ 0).trans (le_max_left _ _))) (max_le ?_ ?_)
    · exact (hM₁ M j hj x.1 x.2 i).trans
        (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
    · rw [← continuousMultilinearCurryFin2_iteratedFDeriv_two (𝕜 := ℝ),
        LinearIsometryEquiv.norm_map]
      exact (hM₂ M j hj x.1 x.2 i).trans
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))

private lemma contDiff_two_of_uniform_wholeJet {d m : ℕ}
    {w : ℕ → EuclideanSpace ℝ (Fin (d + 1)) → (Fin m → ℝ)}
    (hw_cd : ∀ k, ContDiff ℝ 2 (w k))
    {φ : ℕ → ℕ}
    {v : EuclideanSpace ℝ (Fin (d + 1)) → (Fin m → ℝ)}
    {g₁ : EuclideanSpace ℝ (Fin (d + 1)) → Fin m → (EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ)}
    {g₂ : EuclideanSpace ℝ (Fin (d + 1)) → Fin m →
      (EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ)}
    (hunif_BM : ∀ M : ℕ,
      TendstoUniformlyOn (fun k ↦ w (φ k)) v atTop (closedBall 0 ((M : ℝ) + 1)) ∧
      ∀ i : Fin m,
        TendstoUniformlyOn (fun k ↦ fderiv ℝ (fun y ↦ w (φ k) y i))
          (fun x ↦ g₁ x i) atTop (closedBall 0 ((M : ℝ) + 1)) ∧
        TendstoUniformlyOn (fun k ↦ fderiv ℝ (fderiv ℝ (fun y ↦ w (φ k) y i)))
          (fun x ↦ g₂ x i) atTop (closedBall 0 ((M : ℝ) + 1)))
    (hg₂_cont : ∀ (M : ℕ) (i : Fin m),
      ContinuousOn (fun y ↦ g₂ y i) (closedBall 0 ((M : ℝ) + 1))) :
    ContDiff ℝ 2 v ∧
      ∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin (d + 1))),
        fderiv ℝ (fderiv ℝ (fun y ↦ v y i)) x = g₂ x i := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  have hv_d1 : ∀ (i : Fin m) (x : E), HasFDerivAt (fun y ↦ v y i) (g₁ x i) x := fun i x ↦ by
    let M : ℕ := ⌊‖x‖⌋₊
    have hx : x ∈ ball (0 : E) ((M : ℝ) + 1) := by
      rw [mem_ball, dist_zero_right]; exact Nat.lt_floor_add_one ‖x‖
    exact hasFDerivAt_of_tendstoUniformlyOn isOpen_ball
      (((hunif_BM M).2 i).1.mono ball_subset_closedBall)
      (fun k y _ ↦ ((contDiff_pi.mp (hw_cd (φ k)) i).differentiable two_ne_zero y).hasFDerivAt)
      (fun y hy ↦ (continuous_apply i).continuousAt.tendsto.comp
        ((hunif_BM M).1.tendsto_at (ball_subset_closedBall hy))) hx
  have hv_d2 : ∀ (i : Fin m) (x : E), HasFDerivAt (fun y ↦ g₁ y i) (g₂ x i) x := fun i x ↦ by
    let M : ℕ := ⌊‖x‖⌋₊
    have hx : x ∈ ball (0 : E) ((M : ℝ) + 1) := by
      rw [mem_ball, dist_zero_right]; exact Nat.lt_floor_add_one ‖x‖
    exact hasFDerivAt_of_tendstoUniformlyOn isOpen_ball
      (((hunif_BM M).2 i).2.mono ball_subset_closedBall)
      (fun k y _ ↦ ((((contDiff_succ_iff_fderiv (n := (1 : ℕ))).mp
        (contDiff_pi.mp (hw_cd (φ k)) i)).2.2).differentiable one_ne_zero y).hasFDerivAt)
      (fun y hy ↦ (((hunif_BM M).2 i).1.tendsto_at (ball_subset_closedBall hy))) hx
  have hf1_eq : ∀ (i : Fin m) (x : E), fderiv ℝ (fun y ↦ v y i) x = g₁ x i :=
    fun i x ↦ (hv_d1 i x).fderiv
  have hf2_eq : ∀ (i : Fin m) (x : E), fderiv ℝ (fderiv ℝ (fun y ↦ v y i)) x = g₂ x i :=
    fun i x ↦ by
      rw [show fderiv ℝ (fun y ↦ v y i) = fun y ↦ g₁ y i from funext (hf1_eq i)]
      exact (hv_d2 i x).fderiv
  refine ⟨contDiff_pi.mpr fun i ↦ ?_, hf2_eq⟩
  refine (contDiff_succ_iff_fderiv (n := (1 : ℕ))).mpr
    ⟨fun x ↦ (hv_d1 i x).differentiableAt, by simp, ?_⟩
  refine (contDiff_succ_iff_fderiv (n := (0 : ℕ))).mpr ⟨fun x ↦ by
    rw [show fderiv ℝ (fun y ↦ v y i) = fun y ↦ g₁ y i from funext (hf1_eq i)]
    exact (hv_d2 i x).differentiableAt, by simp, ?_⟩
  rw [Nat.cast_zero, contDiff_zero, continuous_iff_continuousAt]
  intro x
  exact ((hg₂_cont ⌊‖x‖⌋₊ i).congr fun y _ ↦ hf2_eq i y).continuousAt
    (Filter.mem_of_superset (isOpen_ball.mem_nhds (by
      rw [mem_ball, dist_zero_right]; exact Nat.lt_floor_add_one ‖x‖)) ball_subset_closedBall)

/-- Diagonal Arzelà-Ascoli compactness on exhausting closed balls for a sequence of entire
$C^2(\mathbb{R}^{d+1}; \mathbb{R}^m)$ maps with uniform $L^\infty$ bound and local interior
$C^{2,\nu}$ bounds on $\overline{B_{M+1}(0)}$ for $k \ge M$. -/
private theorem exists_contDiff_two_subseq_of_c2alpha_bounds {d m : ℕ}
    {w : ℕ → EuclideanSpace ℝ (Fin (d + 1)) → (Fin m → ℝ)}
    (hw_cd : ∀ k, ContDiff ℝ 2 (w k))
    {M₀ : ℝ} (hw_bdd : ∀ k x, ‖w k x‖ ≤ M₀)
    {ν : ℝ≥0} (hν : 0 < ν)
    {M₁ M₂ K₂ : ℕ → ℝ}
    (hM₁ : ∀ (M k : ℕ), M ≤ k → ∀ x ∈ closedBall 0 ((M : ℝ) + 1), ∀ i : Fin m,
      ‖fderiv ℝ (fun y ↦ w k y i) x‖ ≤ M₁ M)
    (hM₂ : ∀ (M k : ℕ), M ≤ k → ∀ x ∈ closedBall 0 ((M : ℝ) + 1), ∀ i : Fin m,
      ‖iteratedFDeriv ℝ 2 (fun y ↦ w k y i) x‖ ≤ M₂ M)
    (hK₂ : ∀ (M k : ℕ), M ≤ k → ∀ i : Fin m,
      HolderOnWith (K₂ M).toNNReal ν (iteratedFDeriv ℝ 2 (fun y ↦ w k y i))
        (closedBall 0 ((M : ℝ) + 1))) :
    ∃ (w_lim : EuclideanSpace ℝ (Fin (d + 1)) → (Fin m → ℝ)) (φ : ℕ → ℕ),
      StrictMono φ ∧
      ContDiff ℝ 2 w_lim ∧
      (∀ x (i : Fin m), Tendsto (fun k ↦ w (φ k) x i) atTop (𝓝 (w_lim x i))) ∧
      (∀ x (i : Fin m),
        Tendsto (fun k ↦ Δ (fun y ↦ w (φ k) y i) x) atTop (𝓝 (Δ (fun y ↦ w_lim y i) x))) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let B : ℕ → Set E := fun M ↦ closedBall 0 ((M : ℝ) + 1)
  have hKM_cpt : ∀ M : ℕ, IsCompact (closure (range (shiftedJetOnBall hw_cd M))) :=
    isCompact_closure_range_shiftedJetOnBall hw_cd hw_bdd hν hM₁ hM₂ hK₂
  obtain ⟨j_lim, -, φ, hφ, hlim_pi⟩ := (isCompact_univ_pi hKM_cpt).tendsto_subseq
    fun k M _ ↦ subset_closure ⟨k, rfl⟩
  have hlim_shifted : ∀ M : ℕ,
      Tendsto (fun k ↦ shiftedJetOnBall hw_cd M (φ k)) atTop (𝓝 (j_lim M)) :=
    tendsto_pi_nhds.mp hlim_pi
  have hlim_M : ∀ M : ℕ, Tendsto (fun k ↦ wholeJetOnBall hw_cd M (φ k)) atTop (𝓝 (j_lim M)) :=
    fun M ↦ (hlim_shifted M).congr' (by
      filter_upwards [eventually_ge_atTop M] with k hk
      dsimp only [shiftedJetOnBall]
      rw [max_eq_left (hk.trans (hφ.id_le k))])
  have hj_compat : ∀ {M₁' M₂' : ℕ} {x : E} (hx1 : x ∈ B M₁') (hx2 : x ∈ B M₂'),
      j_lim M₁' ⟨x, hx1⟩ = j_lim M₂' ⟨x, hx2⟩ := fun {M₁' M₂'} {x} hx1 hx2 ↦
    tendsto_nhds_unique
      (((ContinuousMap.evalCLM ℝ (⟨x, hx1⟩ : B M₁')).continuous.tendsto _).comp (hlim_M M₁'))
      (((ContinuousMap.evalCLM ℝ (⟨x, hx2⟩ : B M₂')).continuous.tendsto _).comp (hlim_M M₂'))
  let Mx : E → ℕ := fun x ↦ ⌊‖x‖⌋₊
  have hx_mem : ∀ x : E, x ∈ B (Mx x) := fun x ↦ by
    rw [mem_closedBall, dist_zero_right]; exact (Nat.lt_floor_add_one ‖x‖).le
  let w_lim : E → (Fin m → ℝ) := fun x i ↦ (j_lim (Mx x) ⟨x, hx_mem x⟩ i).1
  let g₁ : E → Fin m → (E →L[ℝ] ℝ) := fun x i ↦ (j_lim (Mx x) ⟨x, hx_mem x⟩ i).2.1
  let g₂ : E → Fin m → (E →L[ℝ] E →L[ℝ] ℝ) := fun x i ↦ (j_lim (Mx x) ⟨x, hx_mem x⟩ i).2.2
  have hj_eq : ∀ (M : ℕ) (x : B M) (i : Fin m),
      j_lim M x i = (w_lim x.1 i, g₁ x.1 i, g₂ x.1 i) := fun M x i ↦
    congrFun (hj_compat x.2 (hx_mem x.1)) i
  have hunif_BM : ∀ M : ℕ,
      TendstoUniformlyOn (fun k ↦ w (φ k)) w_lim atTop (B M) ∧
      ∀ i : Fin m,
        TendstoUniformlyOn (fun k ↦ fderiv ℝ (fun y ↦ w (φ k) y i))
          (fun x ↦ g₁ x i) atTop (B M) ∧
        TendstoUniformlyOn (fun k ↦ fderiv ℝ (fderiv ℝ (fun y ↦ w (φ k) y i)))
          (fun x ↦ g₂ x i) atTop (B M) := fun M ↦ by
    have hcomp_lt : ∀ {k : ℕ} {ε : ℝ} (hε : 0 < ε),
        dist (wholeJetOnBall hw_cd M (φ k)) (j_lim M) < ε →
        ∀ x (hx : x ∈ B M) (i : Fin m),
          dist (w (φ k) x i) (w_lim x i) < ε ∧
          dist (fderiv ℝ (fun y ↦ w (φ k) y i) x) (g₁ x i) < ε ∧
          dist (fderiv ℝ (fderiv ℝ (fun y ↦ w (φ k) y i)) x) (g₂ x i) < ε := by
      intro k ε hε hd x hx i
      have hpt := (ContinuousMap.dist_apply_le_dist (⟨x, hx⟩ : B M)).trans_lt hd
      rw [dist_pi_lt_iff hε] at hpt
      have hi := hpt i
      rw [hj_eq M ⟨x, hx⟩ i] at hi
      change dist (w (φ k) x i, fderiv ℝ (fun y ↦ w (φ k) y i) x,
          fderiv ℝ (fderiv ℝ (fun y ↦ w (φ k) y i)) x)
        (w_lim x i, g₁ x i, g₂ x i) < ε at hi
      rw [Prod.dist_eq, Prod.dist_eq] at hi
      exact ⟨(le_max_left _ _).trans_lt hi,
        ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hi,
        ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hi⟩
    refine ⟨Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
      (Metric.tendsto_nhds.mp (hlim_M M) ε hε).mono fun k hd x hx ↦ by
        rw [dist_comm, dist_pi_lt_iff hε]; exact fun i ↦ (hcomp_lt hε hd x hx i).1,
      fun i ↦ ⟨Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
        (Metric.tendsto_nhds.mp (hlim_M M) ε hε).mono fun k hd x hx ↦ by
          rw [dist_comm]; exact (hcomp_lt hε hd x hx i).2.1,
        Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
          (Metric.tendsto_nhds.mp (hlim_M M) ε hε).mono fun k hd x hx ↦ by
            rw [dist_comm]; exact (hcomp_lt hε hd x hx i).2.2⟩⟩
  have hg₂_cont : ∀ (M : ℕ) (i : Fin m), ContinuousOn (fun y : E ↦ g₂ y i) (B M) := fun M i ↦
    continuousOn_iff_continuous_domRestrict.mpr
      ((continuous_snd.comp (continuous_snd.comp
        ((continuous_apply i).comp (j_lim M).continuous))).congr
        fun y ↦ congrArg (fun p ↦ p.2.2) (hj_eq M y i))
  obtain ⟨hw_lim_cd, hf2_eq⟩ := contDiff_two_of_uniform_wholeJet hw_cd hunif_BM hg₂_cont
  refine ⟨w_lim, φ, hφ, hw_lim_cd, fun x i ↦ ?_, fun x i ↦ ?_⟩
  · exact (continuous_apply i).continuousAt.tendsto.comp
      ((hunif_BM (Mx x)).1.tendsto_at (hx_mem x))
  · rw [laplacian_eq_traceL (fun y ↦ w_lim y i) x, hf2_eq i x]
    exact ((traceL.continuous.tendsto _).comp
      (((hunif_BM (Mx x)).2 i).2.tendsto_at (hx_mem x))).congr
      fun k ↦ (laplacian_eq_traceL (fun y ↦ w (φ k) y i) x).symm

/-! ### 2. Uniform local Hölder algebra and dominated-convergence helpers -/

private lemma holderOnWith_closedBall_mono_exp {N : ℕ} {C ν μ : ℝ≥0} {R : ℝ} (hR : 0 < R)
    (hνμ : ν ≤ μ) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : HolderOnWith C μ f (closedBall 0 R)) :
    HolderOnWith (C * (2 * R).toNNReal ^ ((μ : ℝ) - (ν : ℝ))) ν f (closedBall 0 R) := by
  have h2R : 0 ≤ 2 * R := by positivity
  have hdiff : 0 ≤ (μ : ℝ) - (ν : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hνμ)
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  have hd_orig := hf.dist_le hx hy
  by_cases hd0 : dist x y = 0
  · rw [hd0] at hd_orig ⊢
    rcases eq_or_lt_of_le μ.coe_nonneg with hμ0 | hμ_pos
    · have hν0 : (ν : ℝ) = 0 := le_antisymm ((NNReal.coe_le_coe.mpr hνμ).trans hμ0.symm.le)
        ν.coe_nonneg
      rw [← hμ0, Real.rpow_zero, mul_one] at hd_orig
      rw [← hμ0, hν0, sub_self, NNReal.rpow_zero, mul_one, Real.rpow_zero, mul_one]
      exact hd_orig
    · rw [Real.zero_rpow hμ_pos.ne', mul_zero] at hd_orig
      exact hd_orig.trans (by positivity)
  have hd_pos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
  have hd_le_2R : dist x y ≤ 2 * R := by
    linarith [dist_triangle_right x y 0, mem_closedBall.mp hx, mem_closedBall.mp hy]
  have hrpow_split : dist x y ^ (μ : ℝ) = dist x y ^ ((μ : ℝ) - (ν : ℝ)) * dist x y ^ (ν : ℝ) := by
    rw [← Real.rpow_add hd_pos, sub_add_cancel]
  calc dist (f x) (f y) ≤ (C : ℝ) * dist x y ^ (μ : ℝ) := hd_orig
    _ = (C : ℝ) * (dist x y ^ ((μ : ℝ) - (ν : ℝ)) * dist x y ^ (ν : ℝ)) := by rw [hrpow_split]
    _ ≤ (C : ℝ) * ((2 * R) ^ ((μ : ℝ) - (ν : ℝ)) * dist x y ^ (ν : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd_pos.le hd_le_2R hdiff)
            (Real.rpow_nonneg dist_nonneg _)) C.coe_nonneg
    _ = ((C * (2 * R).toNNReal ^ ((μ : ℝ) - (ν : ℝ)) : ℝ≥0) : ℝ) * dist x y ^ (ν : ℝ) := by
        rw [NNReal.coe_mul, NNReal.coe_rpow, Real.coe_toNNReal _ h2R, mul_assoc]

private lemma holderOnWith_mul_of_abs_le {X : Type*} [PseudoMetricSpace X]
    {Cf Cg ν : ℝ≥0} {Mf Mg : ℝ} (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg)
    {s : Set X} {f g : X → ℝ}
    (hf : HolderOnWith Cf ν f s) (hg : HolderOnWith Cg ν g s)
    (hf_bdd : ∀ x ∈ s, |f x| ≤ Mf) (hg_bdd : ∀ x ∈ s, |g x| ≤ Mg) :
    HolderOnWith (Mf.toNNReal * Cg + Mg.toNNReal * Cf) ν (fun x ↦ f x * g x) s := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [Real.dist_eq]
  have hsplit : f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y := by ring
  have hdf : |f x - f y| ≤ (Cf : ℝ) * dist x y ^ (ν : ℝ) := by
    simpa only [Real.dist_eq] using hf.dist_le hx hy
  have hdg : |g x - g y| ≤ (Cg : ℝ) * dist x y ^ (ν : ℝ) := by
    simpa only [Real.dist_eq] using hg.dist_le hx hy
  calc |f x * g x - f y * g y|
      ≤ |f x * (g x - g y)| + |(f x - f y) * g y| := by rw [hsplit]; exact abs_add_le _ _
    _ = |f x| * |g x - g y| + |f x - f y| * |g y| := by rw [abs_mul, abs_mul]
    _ ≤ Mf * ((Cg : ℝ) * dist x y ^ (ν : ℝ)) + ((Cf : ℝ) * dist x y ^ (ν : ℝ)) * Mg :=
        add_le_add (mul_le_mul (hf_bdd x hx) hdg (abs_nonneg _) hMf)
          (mul_le_mul hdf (hg_bdd y hy) (abs_nonneg _)
            (mul_nonneg Cf.coe_nonneg (Real.rpow_nonneg dist_nonneg _)))
    _ = ((Mf.toNNReal * Cg + Mg.toNNReal * Cf : ℝ≥0) : ℝ) * dist x y ^ (ν : ℝ) := by
        push_cast
        rw [Real.coe_toNNReal _ hMf, Real.coe_toNNReal _ hMg]
        ring

private lemma holderOnWith_linear_sub_sub {X : Type*} [PseudoMetricSpace X]
    {Cu Cq Cρ ν : ℝ≥0} {c : ℝ} (hc : 0 ≤ c) {s : Set X} {u qf ρ : X → ℝ}
    (hu : HolderOnWith Cu ν u s) (hq : HolderOnWith Cq ν qf s) (hρ : HolderOnWith Cρ ν ρ s) :
    HolderOnWith (c.toNNReal * Cu + Cq + Cρ) ν (fun x ↦ c * u x - qf x - ρ x) s := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [Real.dist_eq]
  have hsplit : (c * u x - qf x - ρ x) - (c * u y - qf y - ρ y) =
      c * (u x - u y) - (qf x - qf y) - (ρ x - ρ y) := by ring
  have hdu : |u x - u y| ≤ (Cu : ℝ) * dist x y ^ (ν : ℝ) := by
    simpa only [Real.dist_eq] using hu.dist_le hx hy
  have hdq : |qf x - qf y| ≤ (Cq : ℝ) * dist x y ^ (ν : ℝ) := by
    simpa only [Real.dist_eq] using hq.dist_le hx hy
  have hdρ : |ρ x - ρ y| ≤ (Cρ : ℝ) * dist x y ^ (ν : ℝ) := by
    simpa only [Real.dist_eq] using hρ.dist_le hx hy
  have htri : |c * (u x - u y) - (qf x - qf y) - (ρ x - ρ y)| ≤
      c * |u x - u y| + |qf x - qf y| + |ρ x - ρ y| := by
    calc |c * (u x - u y) - (qf x - qf y) - (ρ x - ρ y)|
        ≤ |c * (u x - u y) - (qf x - qf y)| + |ρ x - ρ y| := abs_sub _ _
      _ ≤ |c * (u x - u y)| + |qf x - qf y| + |ρ x - ρ y| :=
          add_le_add (abs_sub _ _) le_rfl
      _ = c * |u x - u y| + |qf x - qf y| + |ρ x - ρ y| := by rw [abs_mul, abs_of_nonneg hc]
  calc |(c * u x - qf x - ρ x) - (c * u y - qf y - ρ y)|
      ≤ c * |u x - u y| + |qf x - qf y| + |ρ x - ρ y| := by rw [hsplit]; exact htri
    _ ≤ c * ((Cu : ℝ) * dist x y ^ (ν : ℝ)) + (Cq : ℝ) * dist x y ^ (ν : ℝ) +
          (Cρ : ℝ) * dist x y ^ (ν : ℝ) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hdu hc) hdq) hdρ
    _ = ((c.toNNReal * Cu + Cq + Cρ : ℝ≥0) : ℝ) * dist x y ^ (ν : ℝ) := by
        push_cast; rw [Real.coe_toNNReal _ hc]; ring

private lemma lipschitzOnWith_rpow_of_bounds {X : Type*} [PseudoMetricSpace X]
    {L_v : ℝ≥0} {v_low v_high : ℝ} (hv_low : 0 < v_low) (κ : ℝ) {s : Set X} {V : X → ℝ}
    (hV_lip : LipschitzOnWith L_v V s)
    (hV_bds : ∀ x ∈ s, v_low ≤ V x ∧ V x ≤ v_high) :
    LipschitzOnWith
      ((|κ| * max (v_low ^ (κ - 1)) (v_high ^ (κ - 1))).toNNReal * L_v)
      (fun x ↦ (V x) ^ κ) s ∧
      ∀ x ∈ s, |(V x) ^ κ| ≤ max (v_low ^ κ) (v_high ^ κ) := by
  set K_pow : ℝ := |κ| * max (v_low ^ (κ - 1)) (v_high ^ (κ - 1))
  have hK_nn : 0 ≤ K_pow := mul_nonneg (abs_nonneg κ)
    ((Real.rpow_nonneg hv_low.le _).trans (le_max_left _ _))
  have hlip_Icc : LipschitzOnWith K_pow.toNNReal (fun t : ℝ ↦ t ^ κ) (Icc v_low v_high) := by
    refine (convex_Icc v_low v_high).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t ht ↦ (Real.hasDerivAt_rpow_const (p := κ)
        (Or.inl (lt_of_lt_of_le hv_low ht.1).ne')).hasDerivWithinAt) fun t ht ↦ ?_
    have ht_pos : 0 < t := lt_of_lt_of_le hv_low ht.1
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hK_nn, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos ht_pos (κ - 1))]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg κ)
    rcases le_total 0 (κ - 1) with hκ1 | hκ1
    · exact (Real.rpow_le_rpow ht_pos.le ht.2 hκ1).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hv_low ht.1 hκ1).trans (le_max_left _ _)
  refine ⟨hlip_Icc.comp hV_lip (fun x hx ↦ hV_bds x hx), fun x hx ↦ ?_⟩
  have hVx_pos : 0 < V x := lt_of_lt_of_le hv_low (hV_bds x hx).1
  rw [abs_of_pos (Real.rpow_pos_of_pos hVx_pos κ)]
  rcases le_total 0 κ with hκ0 | hκ0
  · exact (Real.rpow_le_rpow hVx_pos.le (hV_bds x hx).2 hκ0).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos hv_low (hV_bds x hx).1 hκ0).trans (le_max_left _ _)

private lemma holderWith_kernelConv_uniform_of_profile_bounds {N : ℕ}
    {θ κ a b r D : ℝ} {J : EuclideanSpace ℝ (Fin N) → ℝ}
    (hJ : IsAdmissibleKernel θ J) (hκ : 0 < κ) (hD : 0 < D)
    (hr1 : 1 < r) (hr_low : θ - 1 < (N : ℝ) / r) (hr_high : (N : ℝ) / r < θ)
    (hLp : MeasureTheory.MemLp (psiProfile (N := N) (a * κ) (b * κ))
      (ENNReal.ofReal r) MeasureTheory.volume) :
    ∃ K_conv : ℝ≥0, ∀ u : EuclideanSpace ℝ (Fin N) → ℝ,
      Continuous u →
      (∀ z, 0 < u z ∧ u z ≤ D * psiProfile a b z) →
      MeasureTheory.Integrable (fun z ↦ J (0 - z) * (u z) ^ κ) MeasureTheory.volume →
      HolderWith K_conv (θ - (N : ℝ) / r).toNNReal (kernelConv J (fun z ↦ (u z) ^ κ)) := by
  obtain ⟨C_kh, hC_kh_pos, hC_kh⟩ := integrable_kernelConv_and_abs_sub_le hJ hr1 hr_low hr_high
  set ψ_lp : ℝ := (eLpNorm (psiProfile (N := N) (a * κ) (b * κ)) (ENNReal.ofReal r) volume).toReal
  set K_real : ℝ := C_kh * (D ^ κ * ψ_lp)
  have hK_nn : 0 ≤ K_real := by dsimp only [K_real, ψ_lp]; positivity
  have hν_nn : 0 ≤ θ - (N : ℝ) / r := (sub_pos.mpr hr_high).le
  refine ⟨K_real.toNNReal, fun u hu_cont hu_bds hu_int0 ↦ ?_⟩
  have huκ_hi : ∀ z, (u z) ^ κ ≤ D ^ κ * psiProfile (a * κ) (b * κ) z := fun z ↦ by
    calc (u z) ^ κ ≤ (D * psiProfile a b z) ^ κ :=
          Real.rpow_le_rpow (hu_bds z).1.le (hu_bds z).2 hκ.le
      _ = D ^ κ * psiProfile (a * κ) (b * κ) z := by
          rw [Real.mul_rpow hD.le (psiProfile_pos a b z).le, psiProfile_rpow]
  have huκ_meas : AEStronglyMeasurable (fun z ↦ (u z) ^ κ) volume :=
    (hu_cont.rpow_const fun z ↦ Or.inl (hu_bds z).1.ne').aestronglyMeasurable
  have huκ_Lp : MemLp (fun z ↦ (u z) ^ κ) (ENNReal.ofReal r) volume := by
    refine (hLp.const_mul (D ^ κ)).mono' huκ_meas (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hu_bds z).1.le _)]
    exact huκ_hi z
  have hnorm_le :
      (eLpNorm (fun z ↦ (u z) ^ κ) (ENNReal.ofReal r) volume).toReal ≤ D ^ κ * ψ_lp := by
    have hel : eLpNorm (fun z ↦ (u z) ^ κ) (ENNReal.ofReal r) volume ≤
        ENNReal.ofReal (D ^ κ) *
          eLpNorm (psiProfile (N := N) (a * κ) (b * κ)) (ENNReal.ofReal r) volume := by
      calc eLpNorm (fun z ↦ (u z) ^ κ) (ENNReal.ofReal r) volume
          ≤ eLpNorm ((D ^ κ) • psiProfile (N := N) (a * κ) (b * κ))
              (ENNReal.ofReal r) volume := by
            refine MeasureTheory.eLpNorm_mono huκ_meas fun z ↦ ?_
            rw [Pi.smul_apply, smul_eq_mul,
              Real.norm_of_nonneg (Real.rpow_nonneg (hu_bds z).1.le _),
              Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hD.le _)
                (psiProfile_pos _ _ z).le)]
            exact huκ_hi z
        _ = ‖D ^ κ‖ₑ *
              eLpNorm (psiProfile (N := N) (a * κ) (b * κ)) (ENNReal.ofReal r) volume :=
            eLpNorm_const_smul (D ^ κ) (psiProfile (N := N) (a * κ) (b * κ))
              (ENNReal.ofReal r) volume
        _ = ENNReal.ofReal (D ^ κ) *
              eLpNorm (psiProfile (N := N) (a * κ) (b * κ)) (ENNReal.ofReal r) volume := by
            rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hD.le _)]
    have htop : ENNReal.ofReal (D ^ κ) *
        eLpNorm (psiProfile (N := N) (a * κ) (b * κ)) (ENNReal.ofReal r) volume ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hLp.eLpNorm_lt_top.ne
    exact (ENNReal.toReal_mono htop hel).trans_eq
      (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hD.le _)])
  rw [← holderOnWith_univ]
  refine HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hK_nn, Real.coe_toNNReal _ hν_nn]
  calc |kernelConv J (fun z ↦ (u z) ^ κ) x - kernelConv J (fun z ↦ (u z) ^ κ) y|
      ≤ C_kh * ‖x - y‖ ^ (θ - (N : ℝ) / r) *
          (eLpNorm (fun z ↦ (u z) ^ κ) (ENNReal.ofReal r) volume).toReal :=
        (hC_kh _ huκ_Lp ⟨0, hu_int0⟩).2 x y
    _ ≤ C_kh * ‖x - y‖ ^ (θ - (N : ℝ) / r) * (D ^ κ * ψ_lp) :=
        mul_le_mul_of_nonneg_left hnorm_le
          (mul_nonneg hC_kh_pos.le (Real.rpow_nonneg (norm_nonneg _) _))
    _ = K_real * ‖x - y‖ ^ (θ - (N : ℝ) / r) := by dsimp only [K_real]; ring

private lemma integrable_and_tendsto_kernelConv_rpow {N : ℕ}
    {θ κ a b D : ℝ} {J : EuclideanSpace ℝ (Fin N) → ℝ}
    (hJ : IsAdmissibleKernel θ J) (hκ : 0 < κ) (hD : 0 < D)
    (hconv_int : ∀ x,
      MeasureTheory.Integrable (fun z ↦ J (x - z) * psiProfile (a * κ) (b * κ) z)
        MeasureTheory.volume)
    {u_seq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ} {U : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_seq_int : ∀ k x,
      MeasureTheory.Integrable (fun z ↦ J (x - z) * (u_seq k z) ^ κ) MeasureTheory.volume)
    (hu_seq_bds : ∀ k z, 0 < u_seq k z ∧ u_seq k z ≤ D * psiProfile a b z)
    (hU_bds : ∀ z, 0 < U z ∧ U z ≤ D * psiProfile a b z)
    (hu_pt : ∀ z, Tendsto (fun k ↦ u_seq k z) atTop (𝓝 (U z)))
    (x : EuclideanSpace ℝ (Fin N)) :
    MeasureTheory.Integrable (fun z ↦ J (x - z) * (U z) ^ κ) MeasureTheory.volume ∧
      Tendsto (fun k ↦ kernelConv J (fun z ↦ (u_seq k z) ^ κ) x) atTop
        (𝓝 (kernelConv J (fun z ↦ (U z) ^ κ) x)) := by
  have hN : 1 ≤ N := hJ.one_le_dim
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hJ_nn : ∀ z ≠ 0, 0 ≤ J z := fun z hz ↦ ((isAdmissibleKernel_iff.mp hJ).2.2.2.1 z hz).le
  let bound : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun z ↦ D ^ κ * (J (x - z) * psiProfile (a * κ) (b * κ) z)
  have hbound_int : Integrable bound volume := (hconv_int x).const_mul (D ^ κ)
  have hdom_rpow : ∀ {w : ℝ}, 0 < w → ∀ z : EuclideanSpace ℝ (Fin N), w ≤ D * psiProfile a b z →
      w ^ κ ≤ D ^ κ * psiProfile (a * κ) (b * κ) z := fun {w} hw z hw_le ↦ by
    calc w ^ κ ≤ (D * psiProfile a b z) ^ κ := Real.rpow_le_rpow hw.le hw_le hκ.le
      _ = D ^ κ * psiProfile (a * κ) (b * κ) z := by
          rw [Real.mul_rpow hD.le (psiProfile_pos a b z).le, psiProfile_rpow]
  have hF_pt : ∀ z, Tendsto (fun k ↦ J (x - z) * (u_seq k z) ^ κ) atTop
      (𝓝 (J (x - z) * (U z) ^ κ)) := fun z ↦
    tendsto_const_nhds.mul ((hu_pt z).rpow_const (Or.inl (hU_bds z).1.ne'))
  have hF_dom : ∀ k, ∀ᵐ z ∂volume, ‖J (x - z) * (u_seq k z) ^ κ‖ ≤ bound z := fun k ↦ by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x)] with z hzx
    have hJz : 0 ≤ J (x - z) := hJ_nn (x - z) (sub_ne_zero.mpr (Ne.symm hzx))
    rw [Real.norm_of_nonneg (mul_nonneg hJz (Real.rpow_nonneg (hu_seq_bds k z).1.le _))]
    exact (mul_le_mul_of_nonneg_left (hdom_rpow (hu_seq_bds k z).1 z (hu_seq_bds k z).2)
      hJz).trans_eq (by dsimp only [bound]; ring)
  have hf_meas : AEStronglyMeasurable (fun z ↦ J (x - z) * (U z) ^ κ) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun k ↦ (hu_seq_int k x).aestronglyMeasurable) (Filter.Eventually.of_forall hF_pt)
  have hf_int : Integrable (fun z ↦ J (x - z) * (U z) ^ κ) volume := by
    refine hbound_int.mono' hf_meas ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x)] with z hzx
    have hJz : 0 ≤ J (x - z) := hJ_nn (x - z) (sub_ne_zero.mpr (Ne.symm hzx))
    rw [Real.norm_of_nonneg (mul_nonneg hJz (Real.rpow_nonneg (hU_bds z).1.le _))]
    exact (mul_le_mul_of_nonneg_left (hdom_rpow (hU_bds z).1 z (hU_bds z).2)
      hJz).trans_eq (by dsimp only [bound]; ring)
  refine ⟨hf_int, ?_⟩
  simp_rw [kernelConv_apply]
  exact tendsto_integral_of_dominated_convergence bound
    (fun k ↦ (hu_seq_int k x).aestronglyMeasurable) hbound_int hF_dom
    (Filter.Eventually.of_forall hF_pt)

/-! ### 3. Unified profile-convolution existence engine -/

/-- Unified whole-space existence engine for the steady-state non-local Gierer-Meinhardt system:
given an admissible kernel $J$, anti-Turing reaction exponents $\sigma \le 1$, decay parameters
$(a, b)$, $(a_p, b_p)$, $(a_m, b_m)$ satisfying $a \le a_p - (a_m / (1 + s)) q$ and
$b \le b_p - (b_m / (1 + s)) q$, $L^r$ integrability of $\Psi_{ap,bp}$ and $\Psi_{am,bm}$, a locally
$\gamma$-Hölder inhomogeneity $\rho \simeq \Psi_{a,b}$, and asymptotic profile bounds
$J * \Psi_{ap,bp} \simeq \Psi_{a_p,b_p}$ and $J * \Psi_{am,bm} \simeq \Psi_{a_m,b_m}$, there exist
mortality thresholds $c, C > 0$ such that for all $\lambda > 0$, $\mu \ge C$, and
$\lambda^{p(s+1)/q - m} \ge c \mu$, the system admits a positive classical solution on
$\mathbb{R}^N$. -/
theorem exists_isPositiveClassicalSolution_of_profile_conv {N : ℕ}
    {θ p q m s a b a_p b_p a_m b_m r : ℝ} {γ : ℝ≥0}
    {J ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hJ : IsAdmissibleKernel θ J)
    (hp : 1 < p) (hq : 0 < q) (hm : 0 < m) (hs : 0 ≤ s)
    (hσ : turingSigma p q m s ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b)
    (ha_m : 0 ≤ a_m) (hb_m : 0 ≤ b_m) (hab_m : 0 < a_m + b_m)
    (h_compat_a : a ≤ a_p - (a_m / (1 + s)) * q)
    (h_compat_b : b ≤ b_p - (b_m / (1 + s)) * q)
    (hr1 : 1 < r) (hr_low : θ - 1 < (N : ℝ) / r) (hr_high : (N : ℝ) / r < θ)
    (hLp_p : MeasureTheory.MemLp (psiProfile (N := N) (a * p) (b * p))
      (ENNReal.ofReal r) MeasureTheory.volume)
    (hLp_m : MeasureTheory.MemLp (psiProfile (N := N) (a * m) (b * m))
      (ENNReal.ofReal r) MeasureTheory.volume)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hρ_hol : IsLocHolder γ ρ) (hρ_asymp : AsympEquiv ρ (psiProfile a b))
    (hconv_p_int : ∀ x,
      MeasureTheory.Integrable (fun z ↦ J (x - z) * psiProfile (a * p) (b * p) z)
        MeasureTheory.volume)
    (hconv_p_asymp : AsympEquiv (kernelConv J (psiProfile (a * p) (b * p))) (psiProfile a_p b_p))
    (hconv_m_int : ∀ x,
      MeasureTheory.Integrable (fun z ↦ J (x - z) * psiProfile (a * m) (b * m) z)
        MeasureTheory.volume)
    (hconv_m_asymp : AsympEquiv (kernelConv J (psiProfile (a * m) (b * m))) (psiProfile a_m b_m)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ lam μ : ℝ, 0 < lam → C ≤ μ →
        c * μ ≤ lam ^ deathRateExponent p q m s →
        ∃ u v : EuclideanSpace ℝ (Fin N) → ℝ,
          IsPositiveClassicalSolution J ρ p q m s lam μ u v := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, N = d + 1 := ⟨N - 1, by have := hJ.one_le_dim; omega⟩
  let E := EuclideanSpace ℝ (Fin (d + 1))
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hs1_pos : 0 < 1 + s := by linarith
  set A : ℝ := a_m / (1 + s)
  set B : ℝ := b_m / (1 + s)
  have hA_nn : 0 ≤ A := div_nonneg ha_m hs1_pos.le
  have hB_nn : 0 ≤ B := div_nonneg hb_m hs1_pos.le
  have hAB_pos : 0 < A + B := by dsimp only [A, B]; rw [← add_div]; exact div_pos hab_m hs1_pos
  have ha_p : 0 ≤ a_p := by linarith [mul_nonneg hA_nn hq.le]
  have hb_p : 0 ≤ b_p := by linarith [mul_nonneg hB_nn hq.le]
  set ν₀ : ℝ≥0 := (θ - ((d + 1 : ℕ) : ℝ) / r).toNNReal
  have hν₀_pos : 0 < ν₀ := Real.toNNReal_pos.mpr (sub_pos.mpr hr_high)
  set ν : ℝ≥0 := min ν₀ γ
  have hν0 : 0 < ν := lt_min hν₀_pos hγ0
  have hν1 : ν < 1 := (min_le_right ν₀ γ).trans_lt hγ1
  have hν_le_ν₀ : ν ≤ ν₀ := min_le_left ν₀ γ
  have hν_le_r : (ν : ℝ) ≤ θ - ((d + 1 : ℕ) : ℝ) / r :=
    (NNReal.coe_le_coe.mpr hν_le_ν₀).trans_eq (Real.coe_toNNReal _ (sub_pos.mpr hr_high).le)
  have hρ_ν : IsLocHolder ν ρ := hρ_hol.mono_exponent (min_le_right ν₀ γ)
  obtain ⟨α, β, hα, hαβ, hρ_bounds⟩ := hρ_asymp.exists_strict_bounds
  obtain ⟨c₁, C₁, hc₁, hc₁C₁, hconv_p_bounds⟩ := hconv_p_asymp.exists_strict_bounds
  obtain ⟨c₂, C₂, hc₂, hc₂C₂, hconv_m_bounds⟩ := hconv_m_asymp.exists_strict_bounds
  set lam₀ : ℝ := max (2 * a + 2 * (a + b) ^ 2) (((d + 1 : ℕ) : ℝ) * (a + b))
  set μ₀ : ℝ := max (2 * a_m / (1 + s) + 2 * ((a_m + b_m) / (1 + s)) ^ 2)
    (((d + 1 : ℕ) : ℝ) * ((a_m + b_m) / (1 + s)))
  obtain ⟨c, C, hc, hC, hthresh⟩ :=
    exists_mortality_thresholds_invariantBox_and_gt hp hq hm hs hσ hα hαβ hc₁ hc₁C₁ hc₂ hc₂C₂
      lam₀ μ₀
  refine ⟨c, C, hc, hC, fun lam μ hlam hCμ hcurve ↦ ?_⟩
  obtain ⟨hlam_bar, hμ_bar, hbox⟩ := hthresh lam μ hlam hCμ hcurve
  have hμ_pos : 0 < μ := hC.trans_le hCμ
  set d₁ : ℝ := boxLowerU α lam
  set D₁ : ℝ := boxUpperU α C₁ c₂ p q m s lam μ
  set d₂ : ℝ := boxLowerV α c₂ m s lam μ
  set D₂ : ℝ := boxUpperV α C₁ c₂ C₂ p q m s lam μ
  let R_seq : ℕ → ℝ := fun k ↦ (k : ℝ) + 4
  have hdec_ball : ∀ k : ℕ, ∃ U_R V_R u_t v_t : E → ℝ,
      (ContDiff ℝ 2 U_R ∧ ContDiff ℝ 2 V_R) ∧
      (InProfileBox ν a b A B d₁ D₁ d₂ D₂ U_R V_R ∧
        InProfileBox ν a b A B d₁ D₁ d₂ D₂ u_t v_t) ∧
      (∀ x ∈ closedBall 0 (R_seq k), u_t x = U_R x ∧ v_t x = V_R x) ∧
      (∀ x, Integrable (fun z ↦ J (x - z) * (u_t z) ^ p) volume ∧
        Integrable (fun z ↦ J (x - z) * (u_t z) ^ m) volume) ∧
      (∀ x, |U_R x| ≤ D₁ ∧ |Δ U_R x| ≤ lam * D₁ + (lam / 2) * D₁ ∧
        |V_R x| ≤ D₂ ∧ |Δ V_R x| ≤ μ * D₂ + C₂ * D₁ ^ m / d₂ ^ s) ∧
      (∀ x ∈ closedBall 0 (R_seq k), -Δ U_R x + lam * U_R x =
        kernelConv J (fun z ↦ (u_t z) ^ p) x / (V_R x) ^ q + ρ x) ∧
      (∀ x, -Δ V_R x + μ * V_R x =
        kernelConv J (fun z ↦ (u_t z) ^ m) x / (V_R x) ^ s) := fun k ↦ by
    obtain ⟨U_R, V_R, u_t, v_t, hcd, hboxes, heq, hint, hlap, _, hpde_u_b, hpde_v⟩ :=
      exists_ball_fixedPoint_decoupled (R := R_seq k) (by dsimp only [R_seq]; positivity)
        hJ hp hq hm hs ha hb hab ha_m hb_m hab_m h_compat_a h_compat_b hr1 hr_low hr_high
        hLp_p hLp_m hν0 hν_le_r hν1 hρ_ν hρ_bounds hconv_p_int hconv_p_bounds
        hconv_m_int hconv_m_bounds hlam_bar hμ_bar hbox
    exact ⟨U_R, V_R, u_t, v_t, hcd, hboxes, heq, hint, hlap, hpde_u_b, hpde_v⟩
  choose U_k V_k u_tk v_tk hspec_k using hdec_ball
  set M_Fu : ℝ := lam * D₁ + (lam / 2) * D₁
  set M_Fv : ℝ := μ * D₂ + C₂ * D₁ ^ m / d₂ ^ s
  have hMFu_nn : 0 ≤ M_Fu := add_nonneg (mul_nonneg hlam.le hbox.D₁_pos.le)
    (mul_nonneg (half_pos hlam).le hbox.D₁_pos.le)
  have hMFv_nn : 0 ≤ M_Fv := add_nonneg (mul_nonneg hμ_pos.le hbox.D₂_pos.le)
    (div_nonneg (mul_nonneg hbox.C₂_pos.le (Real.rpow_nonneg hbox.D₁_pos.le _))
      (Real.rpow_nonneg hbox.d₂_pos.le _))
  obtain ⟨C_grad, hC_grad_pos, hC_grad⟩ := exists_norm_fderiv_le_closedBall_sub_one d
  obtain ⟨C_c2, hC_c2_pos, hC_c2⟩ := exists_c2alpha_closedBall_sub_two d hν0 hν1
  obtain ⟨K_conv_p, hK_conv_p⟩ := holderWith_kernelConv_uniform_of_profile_bounds hJ hp_pos
    hbox.D₁_pos hr1 hr_low hr_high hLp_p
  obtain ⟨K_conv_m, hK_conv_m⟩ := holderWith_kernelConv_uniform_of_profile_bounds hJ hm
    hbox.D₁_pos hr1 hr_low hr_high hLp_m
  set L_u : ℝ≥0 := (C_grad * (D₁ + M_Fu)).toNNReal
  set L_v : ℝ≥0 := (C_grad * (D₂ + M_Fv)).toNNReal
  have hgrad_uv : ∀ (M k : ℕ), ∀ x ∈ closedBall (0 : E) ((M : ℝ) + 2),
      ‖fderiv ℝ (U_k k) x‖ ≤ C_grad * (D₁ + M_Fu) ∧
        ‖fderiv ℝ (V_k k) x‖ ≤ C_grad * (D₂ + M_Fv) := fun M k x hx ↦ by
    have hL1 : 1 < (M : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) M]
    have hx' : x ∈ closedBall (0 : E) (((M : ℝ) + 3) - 1) := by
      simpa only [show ((M : ℝ) + 3) - 1 = (M : ℝ) + 2 by ring] using hx
    exact ⟨hC_grad hL1 hbox.D₁_pos.le hMFu_nn (hspec_k k).1.1.contDiffOn
        (fun y _ ↦ ((hspec_k k).2.2.2.2.1 y).1) (fun y _ ↦ ((hspec_k k).2.2.2.2.1 y).2.1) x hx',
      hC_grad hL1 hbox.D₂_pos.le hMFv_nn (hspec_k k).1.2.contDiffOn
        (fun y _ ↦ ((hspec_k k).2.2.2.2.1 y).2.2.1)
        (fun y _ ↦ ((hspec_k k).2.2.2.2.1 y).2.2.2) x hx'⟩
  have hc2_bounds : ∀ M : ℕ, ∃ K_Δ : ℝ, 0 ≤ K_Δ ∧ ∀ k : ℕ, M ≤ k →
      HolderOnWith K_Δ.toNNReal ν (Δ (U_k k)) (closedBall 0 ((M : ℝ) + 2)) ∧
      HolderOnWith K_Δ.toNNReal ν (Δ (V_k k)) (closedBall 0 ((M : ℝ) + 2)) := fun M ↦ by
    let B2 : Set E := closedBall 0 ((M : ℝ) + 2)
    have hR2 : 0 < (M : ℝ) + 2 := by positivity
    obtain ⟨z_min, _, hz_min⟩ := (isCompact_closedBall (0 : E) ((M : ℝ) + 2)).exists_isMinOn
      ⟨0, mem_closedBall_self hR2.le⟩ (contDiff_psiProfile A B).continuous.continuousOn
    set v_low : ℝ := d₂ * psiProfile A B z_min
    have hv_low_pos : 0 < v_low := mul_pos hbox.d₂_pos (psiProfile_pos A B z_min)
    obtain ⟨C_ρ, hC_ρ⟩ := isLocHolder_iff.mp hρ_ν ((M : ℝ) + 2) hR2
    set H_u : ℝ≥0 := L_u * (2 * ((M : ℝ) + 2)).toNNReal ^ ((1 : ℝ≥0) - (ν : ℝ))
    set H_v : ℝ≥0 := L_v * (2 * ((M : ℝ) + 2)).toNNReal ^ ((1 : ℝ≥0) - (ν : ℝ))
    set L_vq : ℝ≥0 :=
      (|-q| * max (v_low ^ (-q - 1)) (D₂ ^ (-q - 1))).toNNReal * L_v
    set L_vs : ℝ≥0 :=
      (|-s| * max (v_low ^ (-s - 1)) (D₂ ^ (-s - 1))).toNNReal * L_v
    set H_vq : ℝ≥0 := L_vq * (2 * ((M : ℝ) + 2)).toNNReal ^ ((1 : ℝ≥0) - (ν : ℝ))
    set H_vs : ℝ≥0 := L_vs * (2 * ((M : ℝ) + 2)).toNNReal ^ ((1 : ℝ≥0) - (ν : ℝ))
    set H_cp : ℝ≥0 := K_conv_p * (2 * ((M : ℝ) + 2)).toNNReal ^ ((ν₀ : ℝ) - (ν : ℝ))
    set H_cm : ℝ≥0 := K_conv_m * (2 * ((M : ℝ) + 2)).toNNReal ^ ((ν₀ : ℝ) - (ν : ℝ))
    set M_cp : ℝ := C₁ * D₁ ^ p
    set M_cm : ℝ := C₂ * D₁ ^ m
    set M_vq : ℝ := max (v_low ^ (-q)) (D₂ ^ (-q))
    set M_vs : ℝ := max (v_low ^ (-s)) (D₂ ^ (-s))
    set K_qu : ℝ≥0 := M_cp.toNNReal * H_vq + M_vq.toNNReal * H_cp
    set K_qv : ℝ≥0 := M_cm.toNNReal * H_vs + M_vs.toNNReal * H_cm
    set K_u_tot : ℝ≥0 := lam.toNNReal * H_u + K_qu + C_ρ
    set K_v_tot : ℝ≥0 := μ.toNNReal * H_v + K_qv + 0
    set K_Δ : ℝ := ↑(max K_u_tot K_v_tot)
    refine ⟨K_Δ, NNReal.coe_nonneg _, fun k hk ↦ ?_⟩
    have hB2_sub_Rk : B2 ⊆ closedBall 0 (R_seq k) :=
      closedBall_subset_closedBall (by
        have : (M : ℝ) ≤ k := Nat.cast_le.mpr hk
        dsimp only [R_seq]; linarith)
    have hlip_u : LipschitzOnWith L_u (U_k k) B2 :=
      Convex.lipschitzOnWith_of_nnNorm_fderiv_le
        (fun x _ ↦ ((hspec_k k).1.1.of_le one_le_two).differentiable one_ne_zero x)
        (fun x hx ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm,
            Real.coe_toNNReal _ (mul_nonneg hC_grad_pos.le (add_nonneg hbox.D₁_pos.le hMFu_nn))]
          exact (hgrad_uv M k x hx).1)
        (convex_closedBall 0 _)
    have hlip_v : LipschitzOnWith L_v (V_k k) B2 :=
      Convex.lipschitzOnWith_of_nnNorm_fderiv_le
        (fun x _ ↦ ((hspec_k k).1.2.of_le one_le_two).differentiable one_ne_zero x)
        (fun x hx ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm,
            Real.coe_toNNReal _ (mul_nonneg hC_grad_pos.le (add_nonneg hbox.D₂_pos.le hMFv_nn))]
          exact (hgrad_uv M k x hx).2)
        (convex_closedBall 0 _)
    have hV_bds_B2 : ∀ x ∈ B2, v_low ≤ V_k k x ∧ V_k k x ≤ D₂ := fun x hx ↦ by
      have hbV := (hspec_k k).2.1.1.bounds_v x
      refine ⟨(mul_le_mul_of_nonneg_left (isMinOn_iff.mp hz_min x hx) hbox.d₂_pos.le).trans hbV.1,
        hbV.2.trans ?_⟩
      exact (mul_le_mul_of_nonneg_left (psiProfile_le_one hA_nn hB_nn x)
        hbox.D₂_pos.le).trans_eq (mul_one D₂)
    obtain ⟨hlip_vq, hbdd_vq⟩ := lipschitzOnWith_rpow_of_bounds hv_low_pos (-q) hlip_v hV_bds_B2
    obtain ⟨hlip_vs, hbdd_vs⟩ := lipschitzOnWith_rpow_of_bounds hv_low_pos (-s) hlip_v hV_bds_B2
    have hhol_u : HolderOnWith H_u ν (U_k k) B2 :=
      holderOnWith_closedBall_mono_exp hR2 hν1.le hlip_u.holderOnWith
    have hhol_v : HolderOnWith H_v ν (V_k k) B2 :=
      holderOnWith_closedBall_mono_exp hR2 hν1.le hlip_v.holderOnWith
    have hhol_vq : HolderOnWith H_vq ν (fun x ↦ (V_k k x) ^ (-q)) B2 :=
      holderOnWith_closedBall_mono_exp hR2 hν1.le hlip_vq.holderOnWith
    have hhol_vs : HolderOnWith H_vs ν (fun x ↦ (V_k k x) ^ (-s)) B2 :=
      holderOnWith_closedBall_mono_exp hR2 hν1.le hlip_vs.holderOnWith
    have hutk_cont : Continuous (u_tk k) := (hspec_k k).2.1.2.locHolder_u.continuous hν0
    have hutk_bds : ∀ z, 0 < u_tk k z ∧ u_tk k z ≤ D₁ * psiProfile a b z := fun z ↦
      ⟨(hspec_k k).2.1.2.pos_u hbox.d₁_pos z, ((hspec_k k).2.1.2.bounds_u z).2⟩
    have hhol_cp : HolderOnWith H_cp ν (kernelConv J (fun z ↦ (u_tk k z) ^ p)) B2 :=
      holderOnWith_closedBall_mono_exp hR2 hν_le_ν₀
        ((hK_conv_p (u_tk k) hutk_cont hutk_bds ((hspec_k k).2.2.2.1 0).1).holderOnWith B2)
    have hhol_cm : HolderOnWith H_cm ν (kernelConv J (fun z ↦ (u_tk k z) ^ m)) B2 :=
      holderOnWith_closedBall_mono_exp hR2 hν_le_ν₀
        ((hK_conv_m (u_tk k) hutk_cont hutk_bds ((hspec_k k).2.2.2.1 0).2).holderOnWith B2)
    have hcp_abs : ∀ x ∈ B2, |kernelConv J (fun z ↦ (u_tk k z) ^ p) x| ≤ M_cp := fun x _ ↦ by
      obtain ⟨_, _, hconv_b, _⟩ := memLp_and_kernelConv_bounds_of_profile_bounds hJ hp_pos
        hbox.d₁_pos hr1 hr_low hr_high hLp_p hν_le_r hconv_p_int hconv_p_bounds hutk_cont
        (hspec_k k).2.1.2.bounds_u
      have hpos : 0 ≤ kernelConv J (fun z ↦ (u_tk k z) ^ p) x :=
        le_trans (by have := hbox.c₁_pos; have := hbox.d₁_pos; have := psiProfile_pos a_p b_p x
                     positivity) (hconv_b x).1
      rw [abs_of_nonneg hpos]
      exact (hconv_b x).2.trans
        ((mul_le_mul_of_nonneg_left (psiProfile_le_one ha_p hb_p x)
          (mul_nonneg hbox.C₁_pos.le (Real.rpow_nonneg hbox.D₁_pos.le _))).trans_eq (mul_one _))
    have hcm_abs : ∀ x ∈ B2, |kernelConv J (fun z ↦ (u_tk k z) ^ m) x| ≤ M_cm := fun x _ ↦ by
      obtain ⟨_, _, hconv_b, _⟩ := memLp_and_kernelConv_bounds_of_profile_bounds hJ hm
        hbox.d₁_pos hr1 hr_low hr_high hLp_m hν_le_r hconv_m_int hconv_m_bounds hutk_cont
        (hspec_k k).2.1.2.bounds_u
      have hpos : 0 ≤ kernelConv J (fun z ↦ (u_tk k z) ^ m) x :=
        le_trans (by have := hbox.c₂_pos; have := hbox.d₁_pos; have := psiProfile_pos a_m b_m x
                     positivity) (hconv_b x).1
      rw [abs_of_nonneg hpos]
      exact (hconv_b x).2.trans
        ((mul_le_mul_of_nonneg_left (psiProfile_le_one ha_m hb_m x)
          (mul_nonneg hbox.C₂_pos.le (Real.rpow_nonneg hbox.D₁_pos.le _))).trans_eq (mul_one _))
    have hMcp_nn : 0 ≤ M_cp := mul_nonneg hbox.C₁_pos.le (Real.rpow_nonneg hbox.D₁_pos.le _)
    have hMcm_nn : 0 ≤ M_cm := mul_nonneg hbox.C₂_pos.le (Real.rpow_nonneg hbox.D₁_pos.le _)
    have hMvq_nn : 0 ≤ M_vq := (Real.rpow_nonneg hv_low_pos.le _).trans (le_max_left _ _)
    have hMvs_nn : 0 ≤ M_vs := (Real.rpow_nonneg hv_low_pos.le _).trans (le_max_left _ _)
    have hhol_qu := holderOnWith_mul_of_abs_le hMcp_nn hMvq_nn hhol_cp hhol_vq hcp_abs hbdd_vq
    have hhol_qv := holderOnWith_mul_of_abs_le hMcm_nn hMvs_nn hhol_cm hhol_vs hcm_abs hbdd_vs
    have hhol_Δu_rhs := holderOnWith_linear_sub_sub hlam.le hhol_u hhol_qu hC_ρ
    have hhol_Δv_rhs := holderOnWith_linear_sub_sub hμ_pos.le hhol_v hhol_qv
      (HolderOnWith.of_dist_le (C := 0) (r := ν) (s := B2) (f := fun _ ↦ (0 : ℝ))
        fun _ _ _ _ ↦ by simp)
    have hΔu_eq : EqOn (Δ (U_k k))
        (fun x ↦ lam * U_k k x -
          kernelConv J (fun z ↦ (u_tk k z) ^ p) x * (V_k k x) ^ (-q) - ρ x) B2 := fun x hx ↦ by
      dsimp only
      have hpde := (hspec_k k).2.2.2.2.2.1 x (hB2_sub_Rk hx)
      have hVz_pos : 0 < V_k k x := (hspec_k k).2.1.1.pos_v hbox.d₂_pos x
      rw [Real.rpow_neg hVz_pos.le, ← div_eq_mul_inv]
      linarith
    have hΔv_eq : EqOn (Δ (V_k k))
        (fun x ↦ μ * V_k k x -
          kernelConv J (fun z ↦ (u_tk k z) ^ m) x * (V_k k x) ^ (-s) - 0) B2 := fun x _ ↦ by
      dsimp only
      have hpde := (hspec_k k).2.2.2.2.2.2 x
      have hVz_pos : 0 < V_k k x := (hspec_k k).2.1.1.pos_v hbox.d₂_pos x
      rw [Real.rpow_neg hVz_pos.le, ← div_eq_mul_inv, sub_zero]
      linarith
    rw [show K_Δ.toNNReal = max K_u_tot K_v_tot from Real.toNNReal_coe]
    exact ⟨HolderOnWith.of_dist_le fun x hx y hy ↦ by
        rw [hΔu_eq hx, hΔu_eq hy]
        exact (hhol_Δu_rhs.mono_const (le_max_left _ _)).dist_le hx hy,
      HolderOnWith.of_dist_le fun x hx y hy ↦ by
        rw [hΔv_eq hx, hΔv_eq hy]
        exact (hhol_Δv_rhs.mono_const (le_max_right _ _)).dist_le hx hy⟩
  choose K_Δ hK_Δ_nn hK_Δ_hol using hc2_bounds
  let w_seq : ℕ → E → (Fin 2 → ℝ) := fun k x ↦ ![U_k k x, V_k k x]
  have hw_cd : ∀ k, ContDiff ℝ 2 (w_seq k) := fun k ↦
    contDiff_pi.mpr (Fin.forall_fin_two.mpr ⟨(hspec_k k).1.1, (hspec_k k).1.2⟩)
  set M₀ : ℝ := max D₁ D₂
  have hw_bdd : ∀ k x, ‖w_seq k x‖ ≤ M₀ := fun k x ↦ by
    rw [pi_norm_le_iff_of_nonneg (hbox.D₁_pos.le.trans (le_max_left D₁ D₂))]
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · dsimp only [w_seq]
      rw [Matrix.cons_val_zero, Real.norm_eq_abs]
      exact (((hspec_k k).2.2.2.2.1 x).1).trans (le_max_left D₁ D₂)
    · dsimp only [w_seq]
      rw [Matrix.cons_val_one, Real.norm_eq_abs]
      exact (((hspec_k k).2.2.2.2.1 x).2.2.1).trans (le_max_right D₁ D₂)
  let M₁_seq : ℕ → ℝ := fun _ ↦ max (C_grad * (D₁ + M_Fu)) (C_grad * (D₂ + M_Fv))
  let M₂_seq : ℕ → ℝ := fun M ↦
    C_c2 * (max D₁ D₂ + max M_Fu M_Fv + K_Δ M)
  have hM₁_w : ∀ (M k : ℕ), M ≤ k → ∀ x ∈ closedBall (0 : E) ((M : ℝ) + 1), ∀ i : Fin 2,
      ‖fderiv ℝ (fun y ↦ w_seq k y i) x‖ ≤ M₁_seq M := fun M k _ x hx ↦ by
    have hx2 : x ∈ closedBall (0 : E) ((M : ℝ) + 2) :=
      closedBall_subset_closedBall (by linarith) hx
    exact Fin.forall_fin_two.mpr
      ⟨(hgrad_uv M k x hx2).1.trans (le_max_left _ _),
       (hgrad_uv M k x hx2).2.trans (le_max_right _ _)⟩
  have hM₂_K₂_w : ∀ (M k : ℕ), M ≤ k → ∀ i : Fin 2,
      (∀ x ∈ closedBall (0 : E) ((M : ℝ) + 1),
        ‖iteratedFDeriv ℝ 2 (fun y ↦ w_seq k y i) x‖ ≤ M₂_seq M) ∧
      HolderOnWith (M₂_seq M).toNNReal ν (iteratedFDeriv ℝ 2 (fun y ↦ w_seq k y i))
        (closedBall 0 ((M : ℝ) + 1)) := fun M k hk ↦ by
    have hL2 : 2 < (M : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) M]
    have hsub1 : ((M : ℝ) + 3) - 1 = (M : ℝ) + 2 := by ring
    have hsub2 : ((M : ℝ) + 3) - 2 = (M : ℝ) + 1 := by ring
    obtain ⟨hhol_u, hhol_v⟩ := hK_Δ_hol M k hk
    have hc2_u := hC_c2 (L := (M : ℝ) + 3) hL2 hbox.D₁_pos.le hMFu_nn (hK_Δ_nn M)
      (hspec_k k).1.1.contDiffOn
      (fun y _ ↦ ((hspec_k k).2.2.2.2.1 y).1)
      (fun y _ ↦ ((hspec_k k).2.2.2.2.1 y).2.1)
      (by rw [hsub1]; exact hhol_u.mono ball_subset_closedBall)
    have hc2_v := hC_c2 (L := (M : ℝ) + 3) hL2 hbox.D₂_pos.le hMFv_nn (hK_Δ_nn M)
      (hspec_k k).1.2.contDiffOn
      (fun y _ ↦ ((hspec_k k).2.2.2.2.1 y).2.2.1)
      (fun y _ ↦ ((hspec_k k).2.2.2.2.1 y).2.2.2)
      (by rw [hsub1]; exact hhol_v.mono ball_subset_closedBall)
    rw [hsub2] at hc2_u hc2_v
    have hle_u : C_c2 * (D₁ + M_Fu + K_Δ M) ≤ M₂_seq M :=
      mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (le_max_left D₁ D₂) (le_max_left M_Fu M_Fv)) le_rfl)
        hC_c2_pos.le
    have hle_v : C_c2 * (D₂ + M_Fv + K_Δ M) ≤ M₂_seq M :=
      mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (le_max_right D₁ D₂) (le_max_right M_Fu M_Fv)) le_rfl)
        hC_c2_pos.le
    exact Fin.forall_fin_two.mpr
      ⟨⟨fun x hx ↦ (hc2_u.1 x hx).trans hle_u,
          hc2_u.2.mono_const (Real.toNNReal_mono hle_u)⟩,
       ⟨fun x hx ↦ (hc2_v.1 x hx).trans hle_v,
          hc2_v.2.mono_const (Real.toNNReal_mono hle_v)⟩⟩
  obtain ⟨w_lim, φ, hφ, hw_lim_cd, hw_pt, hΔw_pt⟩ :=
    exists_contDiff_two_subseq_of_c2alpha_bounds hw_cd hw_bdd hν0 hM₁_w
      (fun M k hk x hx i ↦ (hM₂_K₂_w M k hk i).1 x hx)
      (fun M k hk i ↦ (hM₂_K₂_w M k hk i).2)
  let U : E → ℝ := fun x ↦ w_lim x 0
  let V : E → ℝ := fun x ↦ w_lim x 1
  have hU_cd : ContDiff ℝ 2 U := contDiff_pi.mp hw_lim_cd 0
  have hV_cd : ContDiff ℝ 2 V := contDiff_pi.mp hw_lim_cd 1
  have hU_pt : ∀ x, Tendsto (fun k ↦ U_k (φ k) x) atTop (𝓝 (U x)) := fun x ↦ hw_pt x 0
  have hV_pt : ∀ x, Tendsto (fun k ↦ V_k (φ k) x) atTop (𝓝 (V x)) := fun x ↦ hw_pt x 1
  have hΔU_pt : ∀ x, Tendsto (fun k ↦ Δ (U_k (φ k)) x) atTop (𝓝 (Δ U x)) := fun x ↦ hΔw_pt x 0
  have hΔV_pt : ∀ x, Tendsto (fun k ↦ Δ (V_k (φ k)) x) atTop (𝓝 (Δ V x)) := fun x ↦ hΔw_pt x 1
  have hU_bds : ∀ x, d₁ * psiProfile a b x ≤ U x ∧ U x ≤ D₁ * psiProfile a b x := fun x ↦
    ⟨ge_of_tendsto (hU_pt x) (Filter.Eventually.of_forall fun k ↦
        ((hspec_k (φ k)).2.1.1.bounds_u x).1),
     le_of_tendsto (hU_pt x) (Filter.Eventually.of_forall fun k ↦
        ((hspec_k (φ k)).2.1.1.bounds_u x).2)⟩
  have hV_bds : ∀ x, d₂ * psiProfile A B x ≤ V x ∧ V x ≤ D₂ * psiProfile A B x := fun x ↦
    ⟨ge_of_tendsto (hV_pt x) (Filter.Eventually.of_forall fun k ↦
        ((hspec_k (φ k)).2.1.1.bounds_v x).1),
     le_of_tendsto (hV_pt x) (Filter.Eventually.of_forall fun k ↦
        ((hspec_k (φ k)).2.1.1.bounds_v x).2)⟩
  have hU_pos : ∀ x, 0 < U x := fun x ↦
    lt_of_lt_of_le (mul_pos hbox.d₁_pos (psiProfile_pos a b x)) (hU_bds x).1
  have hV_pos : ∀ x, 0 < V x := fun x ↦
    lt_of_lt_of_le (mul_pos hbox.d₂_pos (psiProfile_pos A B x)) (hV_bds x).1
  have hev_ball : ∀ z : E, ∀ᶠ k in atTop, z ∈ closedBall 0 (R_seq (φ k)) := fun z ↦ by
    filter_upwards [eventually_ge_atTop ⌈‖z‖⌉₊] with k hk
    rw [mem_closedBall_zero_iff]
    have h1 : ‖z‖ ≤ (⌈‖z‖⌉₊ : ℝ) := Nat.le_ceil ‖z‖
    have h2 : (⌈‖z‖⌉₊ : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (hk.trans (hφ.id_le k))
    dsimp only [R_seq]; linarith
  have hutk_pt : ∀ z, Tendsto (fun k ↦ u_tk (φ k) z) atTop (𝓝 (U z)) := fun z ↦
    (hU_pt z).congr' ((hev_ball z).mono fun k hkz ↦ ((hspec_k (φ k)).2.2.1 z hkz).1.symm)
  have hdct_p := integrable_and_tendsto_kernelConv_rpow hJ hp_pos hbox.D₁_pos hconv_p_int
    (fun k x ↦ ((hspec_k (φ k)).2.2.2.1 x).1)
    (fun k z ↦ ⟨(hspec_k (φ k)).2.1.2.pos_u hbox.d₁_pos z,
      ((hspec_k (φ k)).2.1.2.bounds_u z).2⟩)
    (fun z ↦ ⟨hU_pos z, (hU_bds z).2⟩) hutk_pt
  have hdct_m := integrable_and_tendsto_kernelConv_rpow hJ hm hbox.D₁_pos hconv_m_int
    (fun k x ↦ ((hspec_k (φ k)).2.2.2.1 x).2)
    (fun k z ↦ ⟨(hspec_k (φ k)).2.1.2.pos_u hbox.d₁_pos z,
      ((hspec_k (φ k)).2.1.2.bounds_u z).2⟩)
    (fun z ↦ ⟨hU_pos z, (hU_bds z).2⟩) hutk_pt
  refine ⟨U, V, ?_⟩
  rw [isPositiveClassicalSolution_iff]
  refine ⟨hU_cd, hV_cd, hU_pos, hV_pos, fun x ↦ ⟨(hdct_p x).1, (hdct_m x).1⟩,
    fun x ↦ ?_, fun x ↦ ?_, ?_, ?_⟩
  · have hlhs : Tendsto (fun k ↦ -Δ (U_k (φ k)) x + lam * U_k (φ k) x) atTop
        (𝓝 (-Δ U x + lam * U x)) :=
      (hΔU_pt x).neg.add (tendsto_const_nhds.mul (hU_pt x))
    have hrhs : Tendsto
        (fun k ↦ kernelConv J (fun z ↦ (u_tk (φ k) z) ^ p) x / (V_k (φ k) x) ^ q + ρ x) atTop
        (𝓝 (kernelConv J (fun z ↦ (U z) ^ p) x / (V x) ^ q + ρ x)) :=
      ((hdct_p x).2.div ((hV_pt x).rpow_const (Or.inl (hV_pos x).ne'))
        (Real.rpow_pos_of_pos (hV_pos x) q).ne').add tendsto_const_nhds
    exact tendsto_nhds_unique hlhs
      (hrhs.congr' ((hev_ball x).mono fun k hkx ↦ ((hspec_k (φ k)).2.2.2.2.2.1 x hkx).symm))
  · have hlhs : Tendsto (fun k ↦ -Δ (V_k (φ k)) x + μ * V_k (φ k) x) atTop
        (𝓝 (-Δ V x + μ * V x)) :=
      (hΔV_pt x).neg.add (tendsto_const_nhds.mul (hV_pt x))
    have hrhs : Tendsto
        (fun k ↦ kernelConv J (fun z ↦ (u_tk (φ k) z) ^ m) x / (V_k (φ k) x) ^ s) atTop
        (𝓝 (kernelConv J (fun z ↦ (U z) ^ m) x / (V x) ^ s)) :=
      (hdct_m x).2.div ((hV_pt x).rpow_const (Or.inl (hV_pos x).ne'))
        (Real.rpow_pos_of_pos (hV_pos x) s).ne'
    exact tendsto_nhds_unique hlhs
      (hrhs.congr' (Filter.Eventually.of_forall fun k ↦ ((hspec_k (φ k)).2.2.2.2.2.2 x).symm))
  · refine squeeze_zero (fun x ↦ (hU_pos x).le) (fun x ↦ (hU_bds x).2) ?_
    simpa only [mul_zero] using
      (tendsto_psiProfile_cocompact_zero ha hb hab).const_mul D₁
  · refine squeeze_zero (fun x ↦ (hV_pos x).le) (fun x ↦ (hV_bds x).2) ?_
    simpa only [mul_zero] using
      (tendsto_psiProfile_cocompact_zero hA_nn hB_nn hAB_pos).const_mul D₂

/-! ### 4. Main existence theorem under exponential kernel decay and $\mathbb{R}^3$ witness -/

private lemma compat_sub_of_turingSigma_le_one {p q m s c : ℝ}
    (hp : 1 < p) (hs : 0 ≤ s) (hσ : turingSigma p q m s ≤ 1) (hc : 0 ≤ c) :
    c ≤ c * p - (c * m / (1 + s)) * q := by
  have hp1 : 0 < p - 1 := by linarith
  have hs1 : 0 < 1 + s := by linarith
  rw [turingSigma_apply] at hσ
  have hmq : m * q ≤ (p - 1) * (s + 1) :=
    (div_le_one (mul_pos hp1 (by linarith))).mp hσ
  have hdiv : m * q / (1 + s) ≤ p - 1 :=
    (div_le_iff₀ hs1).mpr (by linarith)
  have hmul : (c * m / (1 + s)) * q ≤ c * (p - 1) := by
    calc (c * m / (1 + s)) * q = c * (m * q / (1 + s)) := by ring
      _ ≤ c * (p - 1) := mul_le_mul_of_nonneg_left hdiv hc
  linarith

/-- Main existence theorem for the steady-state non-local Gierer-Meinhardt system under exponential
kernel decay: in the anti-Turing regime $0 < \sigma \le 1$, if $\rho \in C^{0,\gamma}(\mathbb{R}^N)$
($0 < \gamma < 1$) satisfies $\rho(x) \simeq (1 + \|x\|)^{-a} e^{-b \|x\|}$ with $a \ge 0$ and
$b > 0$, and $J$ is an admissible kernel satisfying the exponential decay condition with threshold
$M_J > (a + b) \max\{m, p\}$, then there exist $c, C > 0$ such that for all $\lambda > 0$,
$\mu \ge C$, and $\lambda^{p(s+1)/q - m} \ge c \mu$, the system has a positive classical solution on
$\mathbb{R}^N$. -/
theorem exists_isPositiveClassicalSolution_expKernel {N : ℕ}
    {θ p q m s a b M_J : ℝ} {γ : ℝ≥0} {J ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hp : 1 < p) (hq : 0 < q) (hm : 0 < m) (hs : 0 < s)
    (hσ : turingSigma p q m s ≤ 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hρ_hol : MemHolder γ ρ)
    (ha : 0 ≤ a) (hb : 0 < b)
    (hρ_asymp : AsympEquiv ρ (expPowerWeight a b))
    (hJ : IsAdmissibleKernel θ J) (hE : HasExpKernelDecay J M_J)
    (hMJ : (a + b) * max m p < M_J) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ lam μ : ℝ, 0 < lam → C ≤ μ →
        c * μ ≤ lam ^ deathRateExponent p q m s →
        ∃ u v : EuclideanSpace ℝ (Fin N) → ℝ,
          IsPositiveClassicalSolution J ρ p q m s lam μ u v := by
  have hN : 1 ≤ N := hJ.one_le_dim
  obtain ⟨hθ0, hθN, hJ_cd, hJ_pos, _⟩ := isAdmissibleKernel_iff.mp hJ
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hab : 0 < a + b := by linarith
  have ha_m : 0 ≤ a * m := mul_nonneg ha hm.le
  have hb_m_pos : 0 < b * m := mul_pos hb hm
  have hab_m : 0 < a * m + b * m := by linarith
  have ha_p : 0 ≤ a * p := mul_nonneg ha hp0.le
  have hb_p_pos : 0 < b * p := mul_pos hb hp0
  set ξ : ℝ := (max (θ - 1) 0 + θ) / 2
  have hξ_pos : 0 < ξ := by
    dsimp only [ξ]
    linarith [le_max_right (θ - 1) 0]
  have hξ_gt : max (θ - 1) 0 < ξ := by
    dsimp only [ξ]
    linarith [max_lt (by linarith : θ - 1 < θ) hθ0]
  have hξ_lt_θ : ξ < θ := by
    dsimp only [ξ]
    linarith [max_lt (by linarith : θ - 1 < θ) hθ0]
  set r : ℝ := (N : ℝ) / ξ
  have hr1 : 1 < r := (one_lt_div hξ_pos).mpr (hξ_lt_θ.trans hθN)
  have hNr_eq : (N : ℝ) / r = ξ := div_div_cancel₀ (hθ0.trans hθN).ne'
  have hr_low : θ - 1 < (N : ℝ) / r := by
    rw [hNr_eq]
    exact (le_max_left (θ - 1) 0).trans_lt hξ_gt
  have hr_high : (N : ℝ) / r < θ := by rw [hNr_eq]; exact hξ_lt_θ
  have hLp_p : MemLp (psiProfile (N := N) (a * p) (b * p)) (ENNReal.ofReal r) volume :=
    memLp_psiProfile_of_pos_exp ha_p hb_p_pos (ENNReal.one_le_ofReal.mpr hr1.le)
      ENNReal.ofReal_ne_top
  have hLp_m : MemLp (psiProfile (N := N) (a * m) (b * m)) (ENNReal.ofReal r) volume :=
    memLp_psiProfile_of_pos_exp ha_m hb_m_pos (ENNReal.one_le_ofReal.mpr hr1.le)
      ENNReal.ofReal_ne_top
  have hab_p_MJ : a * p + b * p < M_J := by
    calc a * p + b * p = (a + b) * p := by ring
      _ ≤ (a + b) * max m p := mul_le_mul_of_nonneg_left (le_max_right m p) hab.le
      _ < M_J := hMJ
  have hab_m_MJ : a * m + b * m < M_J := by
    calc a * m + b * m = (a + b) * m := by ring
      _ ≤ (a + b) * max m p := mul_le_mul_of_nonneg_left (le_max_left m p) hab.le
      _ < M_J := hMJ
  obtain ⟨hconv_p_int, hconv_p_asymp⟩ :=
    asympEquiv_kernelConv_psiProfile_of_hasExpKernelDecay hN hJ_cd hJ_pos hE
      (contDiff_psiProfile (a * p) (b * p)).continuous.aestronglyMeasurable
      (AsympEquiv.refl_of_pos (psiProfile_pos (a * p) (b * p)))
      ha_p hb_p_pos.le hab_p_MJ
  obtain ⟨hconv_m_int, hconv_m_asymp⟩ :=
    asympEquiv_kernelConv_psiProfile_of_hasExpKernelDecay hN hJ_cd hJ_pos hE
      (contDiff_psiProfile (a * m) (b * m)).continuous.aestronglyMeasurable
      (AsympEquiv.refl_of_pos (psiProfile_pos (a * m) (b * m)))
      ha_m hb_m_pos.le hab_m_MJ
  exact exists_isPositiveClassicalSolution_of_profile_conv hJ hp hq hm hs.le hσ
    ha hb.le hab ha_m hb_m_pos.le hab_m
    (compat_sub_of_turingSigma_le_one hp hs.le hσ ha)
    (compat_sub_of_turingSigma_le_one hp hs.le hσ hb.le)
    hr1 hr_low hr_high hLp_p hLp_m hγ0 hγ1
    (IsLocHolder.of_memHolder hρ_hol)
    (hρ_asymp.trans (asympEquiv_psiProfile_expPowerWeight ha hb.le).symm)
    hconv_p_int hconv_p_asymp hconv_m_int hconv_m_asymp

/-- Concrete multidimensional witness on $\mathbb{R}^3$ verifying joint satisfiability of all
hypotheses of `exists_isPositiveClassicalSolution_expKernel` (with $p = 2$, $q = m = s = 1$,
$\sigma = 1/2$, $\gamma = 1/2$, $a = b = 1$, $\theta = 1$, $M_J = 5$,
$J(y) = (1 + \|y\|)^{-1} e^{-5 \|y\|}$, and $\rho = \Psi_{1,1}$) and producing positive mortality
rates $(\lambda, \mu)$ and a genuine positive classical solution $(u, v)$ on $\mathbb{R}^3$. -/
theorem expKernel_existence_witness_dim3 :
    let J : EuclideanSpace ℝ (Fin 3) → ℝ := expPowerKernel 1 5
    let ρ : EuclideanSpace ℝ (Fin 3) → ℝ := psiProfile 1 1
    0 < turingSigma 2 1 1 1 ∧ turingSigma 2 1 1 1 ≤ 1 ∧
      MemHolder (1 / 2) ρ ∧ AsympEquiv ρ (expPowerWeight 1 1) ∧
      IsAdmissibleKernel 1 J ∧ HasExpKernelDecay J 5 ∧
      ((1 : ℝ) + 1) * max (1 : ℝ) 2 < 5 ∧
      ∃ lam μ : ℝ, 0 < lam ∧ 0 < μ ∧
        ∃ u v : EuclideanSpace ℝ (Fin 3) → ℝ,
          IsPositiveClassicalSolution J ρ 2 1 1 1 lam μ u v := by
  intro J ρ
  have hσ_pos : 0 < turingSigma 2 1 1 1 := by rw [turingSigma_apply]; norm_num
  have hσ_le : turingSigma 2 1 1 1 ≤ 1 := by rw [turingSigma_apply]; norm_num
  have hρ_hol : MemHolder (1 / 2) ρ :=
    memHolder_psiProfile (by norm_num) (by norm_num) (by norm_num)
  have hρ_asymp : AsympEquiv ρ (expPowerWeight 1 1) :=
    asympEquiv_psiProfile_expPowerWeight (by norm_num) (by norm_num)
  have hJ_adm : IsAdmissibleKernel 1 J :=
    isAdmissibleKernel_expPowerKernel (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hJ_exp : HasExpKernelDecay J 5 :=
    hasExpKernelDecay_expPowerKernel (by norm_num) (by norm_num)
  have hMJ : ((1 : ℝ) + 1) * max (1 : ℝ) 2 < 5 := by norm_num
  obtain ⟨c, C, hc, hC, hex⟩ :=
    exists_isPositiveClassicalSolution_expKernel
      (p := 2) (q := 1) (m := 1) (s := 1) (γ := (1 / 2 : ℝ≥0))
      (a := 1) (b := 1) (θ := 1) (M_J := 5) (J := J) (ρ := ρ)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hσ_le
      (by norm_num) (by norm_num) hρ_hol (by norm_num) (by norm_num)
      hρ_asymp hJ_adm hJ_exp hMJ
  set lam : ℝ := c * C + 1
  have hlam : 0 < lam := by positivity
  have hcurve : c * C ≤ lam ^ deathRateExponent 2 1 1 1 := by
    rw [deathRateExponent_apply]
    norm_num
    have hcc : 0 < c * C := mul_pos hc hC
    dsimp only [lam]
    nlinarith [sq_nonneg (c * C)]
  obtain ⟨u, v, huv⟩ := hex lam C hlam le_rfl hcurve
  exact ⟨hσ_pos, hσ_le, hρ_hol, hρ_asymp, hJ_adm, hJ_exp, hMJ, ⟨lam, C, hlam, hC, u, v, huv⟩⟩

end Papers.arxiv_2506_12426
