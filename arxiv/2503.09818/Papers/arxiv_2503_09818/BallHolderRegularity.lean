module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Negar Mohammadnejad, "Positive singular
   solutions of a certain elliptic PDE", arXiv:2503.09818, https://arxiv.org/abs/2503.09818,
   DOI: https://doi.org/10.1016/j.jmaa.2025.130033. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2503_09818.Defs

import PaperLib.Analysis.EllipticPDE.BoundaryEstimate
import PaperLib.Analysis.EllipticPDE.DirichletPoisson
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.Sobolev.GraphStep.ScalarProjection
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.Morrey
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.Analysis.Sobolev.Wkp.Laplacian

/-!
# Global Ball $C^{1, 1/2}$ Regularity and Smooth Cutoff Localization for Weak Poisson Equations

This module proves under standard Lean axioms the global `C^{1, 1/2}` gradient estimate on the
Euclidean unit ball
`Metric.ball 0 1` for `C¹` weak solutions of `-Δ v = g` vanishing continuously on the unit sphere,
together with dilation and smooth-cutoff localization lemmas for `solvesNegLaplacianOn`.

## Main declarations

- `Papers.arxiv_2503_09818.exists_holderOnWith_gradient_ball`: global `1 / 2`-Hölder estimate on
  `Metric.ball 0 1` for gradients of bounded `C¹` weak Dirichlet solutions of `-Δ v = g` with
  bounded right-hand side, proved via `H¹_0` uniqueness, `H²` Dirichlet solvability, iterated
  Calderón–Zygmund `W^{2, 2N}` bootstrap, global `W^{2, 2N}` a priori bounds, and Morrey's
  supercritical embedding on Lipschitz balls.
- `Papers.arxiv_2503_09818.solvesNegLaplacianOn_comp_smul`: scaling law for weak solutions of
  `-Δ u = g` under positive dilations `z ↦ a • z`.
- `Papers.arxiv_2503_09818.solvesNegLaplacianOn_cutoff_mul`: weak Poisson product formula for
  `x ↦ χ x * u x` when `(Ω : Set _) ∩ tsupport χ ⊆ U`.

## Source correspondence

Supports the elliptic `C^{1, λ}` regularity and shell localization steps in Theorem 2.5 and
Proposition 2.2 of
`main.tex`.

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace

namespace Papers.arxiv_2503_09818

/-! ### 1. Coordinate Splitting Isometry & $L^p$ Helpers on the Unit Ball -/

private noncomputable def ballSplitEquiv (m : ℕ) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) where
  toFun z := WithLp.toLp 2 (Fin.cons (WithLp.ofLp z).1 (WithLp.ofLp (WithLp.ofLp z).2))
  invFun x := WithLp.toLp 2 (x 0, WithLp.toLp 2 fun i : Fin m ↦ x i.succ)
  left_inv z := by
    obtain ⟨⟨t, y⟩⟩ := z
    apply WithLp.ofLp_injective
    ext <;> simp
  right_inv x := by
    ext j
    refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp
  map_add' _ _ := by
    ext j
    refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp
  map_smul' _ _ := by
    ext j
    refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_succ, WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq]
    simp

private lemma preimage_ballSplitEquiv_unitBall (m : ℕ) :
    (Metric.ball (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) 1 : Set _) =
      ballSplitEquiv m ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
  ext z
  simp

private lemma finrank_withLp_prod_euclidean (m : ℕ) :
    finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) = m + 1 :=
  (ballSplitEquiv m).toLinearEquiv.finrank_eq.trans (finrank_euclideanSpace_fin (𝕜 := ℝ))

private lemma continuousOn_eq_of_ae_restrict_open {E F : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : Measure E) [μ.IsOpenPosMeasure] [TopologicalSpace F] [T2Space F]
    {U : Set E} (hU : IsOpen U) {f₁ f₂ : E → F}
    (h₁ : ContinuousOn f₁ U) (h₂ : ContinuousOn f₂ U)
    (hae : f₁ =ᵐ[μ.restrict U] f₂) :
    Set.EqOn f₁ f₂ U := by
  intro x₀ hx₀
  by_contra hne
  let W : Set E := {x ∈ U | f₁ x ≠ f₂ x}
  have hW_open : IsOpen W := by
    have heq : W = U ∩ {x | (f₁ x, f₂ x) ∈ diagonal F}ᶜ := by ext x; simp [W]
    rw [heq]
    exact (h₁.prodMk h₂).isOpen_inter_preimage hU isClosed_diagonal.isOpen_compl
  have hW_pos : 0 < μ W := hW_open.measure_pos μ ⟨x₀, hx₀, hne⟩
  have hW_zero : μ W = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [(ae_restrict_iff' hU.measurableSet).mp hae] with x hx hxW
    exact hxW.2 (hx hxW.1)
  exact hW_pos.ne' hW_zero

private instance instIsFiniteMeasureRestrictUnitBall (m : ℕ) :
    IsFiniteMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).restrict (Metric.ball 0 1)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩

private lemma memLp_of_aestronglyMeasurable_bdd_ball {m : ℕ} {F : Type*}
    [NormedAddCommGroup F] {M : ℝ} (_hM : 0 ≤ M) {p : ℝ≥0∞} (_hp_top : p ≠ ⊤)
    {h : EuclideanSpace ℝ (Fin (m + 1)) → F}
    (hm : AEStronglyMeasurable h
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)))
    (hbdd : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, ‖h x‖ ≤ M) :
    ∃ hmem : MemLp h p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)),
      ‖hmem.toLp h‖ ≤
        M * ‖Lp.const p
          (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) (1 : ℝ)‖ := by
  have hmem : MemLp h p (volume.restrict (Metric.ball 0 1)) :=
    MemLp.of_bound hm M (by
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      exact hbdd x hx)
  refine ⟨hmem, Lp.norm_le_mul_norm_of_ae_le_mul ?_⟩
  filter_upwards [hmem.coeFn_toLp, Lp.coeFn_const p (volume.restrict (Metric.ball 0 1)) (1 : ℝ),
    ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx h1 hxB
  rw [hx, h1]; simpa using hbdd x hxB

private lemma aestronglyMeasurable_restrict_ball_of_locallyIntegrableOn {m : ℕ}
    {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hg : LocallyIntegrableOn g (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) volume) :
    AEStronglyMeasurable g
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) := by
  let K : ℕ → Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    fun k ↦ Metric.closedBall 0 (1 - 1 / ((k : ℝ) + 2))
  have hK_sub : ∀ k, K k ⊆ Metric.ball 0 1 := fun k x hx ↦ by
    have hlt : 1 - 1 / ((k : ℝ) + 2) < 1 := sub_lt_self 1 (by positivity)
    exact (Metric.mem_closedBall.mp hx).trans_lt hlt
  have hcov : Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 = ⋃ k : ℕ, K k := by
    ext x
    simp only [mem_ball, dist_zero_right, mem_iUnion, K, mem_closedBall]
    refine ⟨fun hx ↦ ?_, fun ⟨k, hk⟩ ↦
      hk.trans_lt (sub_lt_self 1 (by positivity))⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - ‖x‖))
    have h1x : 0 < 1 - ‖x‖ := sub_pos.mpr hx
    have hk2 : 1 / (1 - ‖x‖) < (k : ℝ) + 2 := hk.trans (by linarith)
    have hdiv : 1 / ((k : ℝ) + 2) < 1 - ‖x‖ := (div_lt_comm₀ h1x (by positivity)).mp hk2
    exact ⟨k, by linarith⟩
  rw [hcov, aestronglyMeasurable_iUnion_iff]
  intro k
  exact (hg.integrableOn_compact_subset (hK_sub k) (isCompact_closedBall _ _)).aestronglyMeasurable

/-! ### 2. Weak Dirichlet Identification & Coordinate $W^{1, Q}$ Projection -/

private lemma setIntegral_gradient_ofTestFunction_dotProduct {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (φ : 𝓓(Ω, ℝ)) (u : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) Ω 2)
    {G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hG : (TauCeti.W1p.gradient u : _ → _) =ᵐ[volume.restrict Ω] G) :
    ∫ x in (Ω : Set _),
      TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) x ⬝ᵥ
        TauCeti.W1p.gradient u x =
      ∫ x, ⟪∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x, G x⟫_ℝ := by
  have hgrad_φ : (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) : _ → _)
      =ᵐ[volume.restrict Ω] ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) := by
    rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
    exact TauCeti.gradientTestFunctionLp_apply_ae 2 φ
  calc ∫ x in (Ω : Set _),
          TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) x ⬝ᵥ
            TauCeti.W1p.gradient u x
      = ∫ x in (Ω : Set _), ⟪∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x, G x⟫_ℝ := by
        refine integral_congr_ae ?_
        filter_upwards [hgrad_φ, hG] with x hxφ hxu
        rw [hxφ, hxu, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    _ = ∫ x, ⟪∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x, G x⟫_ℝ :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          have hnot : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :=
            fun ht ↦ hx (φ.tsupport_subset ht)
          have hfd : fderiv ℝ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x = 0 := by
            rw [(notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq]
            exact fderiv_const_apply (0 : ℝ)
          simp [gradient, hfd]

private lemma eq_firstOrder_poisson_solution {m : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {v g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hsol : solvesNegLaplacianOn ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ v g)
    (hv_cont : ContinuousOn v (Metric.closedBall 0 1))
    (hv_bdry : ∀ x ∈ Metric.sphere 0 1, v x = 0)
    (hbdd : ∀ x ∈ Metric.ball 0 1, |v x| ≤ M ∧ ‖∇ v x‖ ≤ M ∧ |g x| ≤ M)
    (w₂ : TauCeti.PDE.DirichletW2p.ZeroTraceW2p
      (volume : Measure (EuclideanSpace ℝ (Fin (m + 1))))
      ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ 2)
    (f₂ : Lp ℝ 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)))
    (hf₂ : (f₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
      =ᵐ[volume.restrict (Metric.ball 0 1)] -g)
    (hw₂_pde : TauCeti.PDE.strongNonDivergenceOp (fun _ ↦ 1) 0 0 w₂.1
      =ᵐ[volume.restrict (Metric.ball 0 1)] f₂) :
    (TauCeti.Wkp.value 2 w₂.1 : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
      =ᵐ[volume.restrict (Metric.ball 0 1)] v := by
  let Ω : Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  rw [solvesNegLaplacianOn_def] at hsol
  obtain ⟨hv_c1, _, hv_test⟩ := hsol
  have hv_grad_cont : ContinuousOn (∇ v) Ω :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1)))).symm.continuous.comp_continuousOn
      (hv_c1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl)
  obtain ⟨hv_mem, -⟩ := memLp_of_aestronglyMeasurable_bdd_ball (p := 2) hM ENNReal.ofNat_ne_top
    (hv_c1.continuousOn.aestronglyMeasurable Metric.isOpen_ball.measurableSet)
    (fun x hx ↦ by simpa only [Real.norm_eq_abs] using (hbdd x hx).1)
  obtain ⟨hgv_mem, -⟩ := memLp_of_aestronglyMeasurable_bdd_ball (p := 2) hM ENNReal.ofNat_ne_top
    (hv_grad_cont.aestronglyMeasurable Metric.isOpen_ball.measurableSet)
    (fun x hx ↦ (hbdd x hx).2.1)
  have hw_v : TauCeti.HasWeakFDerivOn volume Ω (hv_mem.toLp v)
      (fun x ↦ innerSL ℝ (hgv_mem.toLp (∇ v) x)) :=
    ((TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) hv_c1).congr_ae
      hv_mem.coeFn_toLp.symm).congr_ae_deriv
        (by filter_upwards [hgv_mem.coeFn_toLp] with x hx; rw [hx])
  let u₁_raw : TauCeti.W1p volume Ω 2 := TauCeti.W1p.mk (hv_mem.toLp v) (hgv_mem.toLp (∇ v)) hw_v
  have hu₁_val : (TauCeti.W1p.value u₁_raw : _ → ℝ) =ᵐ[volume.restrict Ω] v := by
    rw [TauCeti.W1p.value_mk]; exact hv_mem.coeFn_toLp
  have hu₁_grad : (TauCeti.W1p.gradient u₁_raw : _ → _) =ᵐ[volume.restrict Ω] ∇ v := by
    rw [TauCeti.W1p.gradient_mk]; exact hgv_mem.coeFn_toLp
  have hu₁_0 : u₁_raw ∈ TauCeti.w1p0Submodule volume Ω 2 :=
    TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure ENNReal.ofNat_ne_top
      Metric.isBounded_ball
      (by
        change ContinuousOn v (closure (Metric.ball 0 1))
        rwa [closure_ball (0 : EuclideanSpace ℝ (Fin (m + 1))) one_ne_zero])
      (by
        change ∀ x ∈ frontier (Metric.ball 0 1), v x = 0
        rwa [frontier_ball (0 : EuclideanSpace ℝ (Fin (m + 1))) one_ne_zero]) hu₁_val
  let u₁ : TauCeti.W1p0 volume Ω 2 := ⟨u₁_raw, hu₁_0⟩
  let w₂_1 : TauCeti.W1p0 volume Ω 2 :=
    ⟨TauCeti.Wkp.firstOrder 1 w₂.1, TauCeti.PDE.DirichletW2p.mem_zeroTraceW2pSubmodule.mp w₂.2⟩
  have h1_ell := TauCeti.PDE.uniformlyEllipticOn_const_one_one (n := Fin (m + 1))
    (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
  have hcoeff := TauCeti.PDE.memLp_energyIntegrand_of_bounds (mu := volume) (Omega := Ω)
    (a := fun _ ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ))
    (b := (0 : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))))
    (c := (0 : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) (beta := 0) (gamma := 0) h1_ell.upper_nonneg
    aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _x hx η ξ ↦ h1_ell.upper_bound hx η ξ) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  have hu₁_weak : TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 (-f₂) u₁ := by
    rw [TauCeti.PDE.isWeakSolutionDirichlet_iff_forall_testFunction hcoeff (-f₂) u₁]
    intro φ
    rw [TauCeti.PDE.energyFormH1_one_zero_zero_apply]
    have hlhs := setIntegral_gradient_ofTestFunction_dotProduct φ u₁_raw hu₁_grad
    have hrhs : ∫ x in (Ω : Set _), (-f₂ : Lp ℝ 2 _) x * φ x =
        ∫ x, (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x * g x := by
      calc ∫ x in (Ω : Set _), (-f₂ : Lp ℝ 2 _) x * φ x
          = ∫ x in (Ω : Set _), (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x * g x := by
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_neg f₂, hf₂] with x hneg hfx
            rw [hneg, Pi.neg_apply, hfx, Pi.neg_apply, neg_neg, mul_comm]
        _ = ∫ x, (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x * g x :=
            setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
              simp [φ.zero_on_compl hx]
    exact hlhs.trans ((hv_test φ).trans hrhs.symm)
  have hw₂_weak : TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 (-f₂) w₂_1 := by
    rw [TauCeti.PDE.isWeakSolutionDirichlet_iff_forall_testFunction hcoeff (-f₂) w₂_1]
    intro φ
    rw [TauCeti.PDE.energyFormH1_one_zero_zero_apply]
    have htr_ae : (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (m + 1)))
        (TauCeti.Wkp.iteratedGradient 1 w₂.1 x)) =ᵐ[volume.restrict Ω] f₂ := by
      filter_upwards [hw₂_pde] with x hx
      have hid : TauCeti.PDE.DirichletW2p.matrixToCLM (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) =
          ContinuousLinearMap.id ℝ _ := by
        ext ξ i; simp [TauCeti.PDE.DirichletW2p.matrixToCLM_apply, Matrix.one_apply]
      have htr := TauCeti.PDE.DirichletW2p.traceCLM_matrixToCLM_comp
        (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (TauCeti.Wkp.iteratedGradient 1 w₂.1 x)
      rw [hid, ContinuousLinearMap.id_comp, TauCeti.traceCLM_apply] at htr
      rw [TauCeti.PDE.strongNonDivergenceOp_apply, ← htr] at hx
      simpa using hx
    have hlap := (TauCeti.Wkp.forall_integral_laplacian_smul_value_eq_iff w₂.1
      (locallyIntegrableOn_of_locallyIntegrable_restrict
        ((Lp.memLp f₂).locallyIntegrable (by norm_num)))).mpr htr_ae φ
    have hw_val : TauCeti.HasWeakFDerivOn volume Ω (TauCeti.Wkp.value 2 w₂.1)
        (fun x ↦ innerSL ℝ (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w₂.1) x)) := by
      have h0 := TauCeti.Wkp.hasWeakFDerivOn_value (TauCeti.Wkp.lowerOrder 1 w₂.1)
      rw [← TauCeti.Wkp.value_succ 1 w₂.1] at h0
      exact h0.congr_ae_deriv (Eventually.of_forall fun x ↦ by
        dsimp only; rw [TauCeti.Wkp.gradient_firstOrder_one])
    rw [hw_val.integral_laplacian_smul_eq_neg_integral_inner φ] at hlap
    have hlhs := setIntegral_gradient_ofTestFunction_dotProduct φ
      (TauCeti.Wkp.firstOrder 1 w₂.1) EventuallyEq.rfl
    have hrhs : ∫ x in (Ω : Set _), (-f₂ : Lp ℝ 2 _) x * φ x =
        -∫ x, (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x • f₂ x := by
      rw [← integral_neg]
      calc ∫ x in (Ω : Set _), (-f₂ : Lp ℝ 2 _) x * φ x
          = ∫ x in (Ω : Set _), -((φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x • f₂ x) := by
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_neg f₂] with x hneg
            rw [hneg, Pi.neg_apply, smul_eq_mul]
            ring
        _ = ∫ x, -((φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x • f₂ x) :=
            setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
              simp [φ.zero_on_compl hx]
    rw [hlhs, hrhs]
    linarith [hlap]
  obtain ⟨u_uniq, -, hu_uniq⟩ :=
    TauCeti.PDE.existsUnique_isWeakSolutionDirichlet_laplacian_of_subset_ball
      (z := (0 : EuclideanSpace ℝ (Fin (m + 1)))) (R := 1)
      (Subset.rfl : (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆ Metric.ball 0 1) (-f₂)
  have hw₂_eq_u₁ : TauCeti.Wkp.firstOrder 1 w₂.1 = u₁_raw :=
    congrArg Subtype.val ((hu_uniq w₂_1 hw₂_weak).trans (hu_uniq u₁ hu₁_weak).symm)
  have hval_eq : TauCeti.Wkp.value 2 w₂.1 = TauCeti.W1p.value u₁_raw := by
    rw [← TauCeti.Wkp.value_firstOrder 1 w₂.1, hw₂_eq_u₁]
  rw [hval_eq]
  exact hu₁_val

private noncomputable def coordGradW1p {m : ℕ} {Q : ℝ≥0∞} [Fact (1 ≤ Q)]
    {Ω : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (w : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) Ω Q 2)
    (i : Fin (m + 1)) :
    TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) Ω Q := by
  let μ_Ω := (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).restrict (Ω : Set _)
  let ℓ : TauCeti.IteratedGradient (EuclideanSpace ℝ (Fin (m + 1))) 0 →L[ℝ] ℝ :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)
  let val_i := ℓ.compLpL Q μ_Ω (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w))
  let grad_i := (TauCeti.scalarGradientL ℓ).compLpL Q μ_Ω (TauCeti.Wkp.iteratedGradient 1 w)
  have hw_i : TauCeti.HasWeakFDerivOn volume Ω val_i (fun x ↦ innerSL ℝ (grad_i x)) := by
    refine (((TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0 w).clm_comp ℓ).congr_ae
      (ℓ.coeFn_compLpL _).symm).congr_ae_deriv ?_
    filter_upwards [(TauCeti.scalarGradientL ℓ).coeFn_compLpL
      (TauCeti.Wkp.iteratedGradient 1 w)] with x hx
    ext h
    rw [hx, innerSL_apply_apply, TauCeti.inner_scalarGradientL_apply,
      ContinuousLinearMap.comp_apply]
  exact TauCeti.W1p.mk val_i grad_i hw_i

private lemma coordGradW1p_value_ae_and_norm_le {m : ℕ} {Q : ℝ≥0∞} [Fact (1 ≤ Q)]
    {Ω : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (w : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) Ω Q 2)
    (i : Fin (m + 1)) :
    ((TauCeti.W1p.value (coordGradW1p w i) : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
      =ᵐ[volume.restrict Ω]
        fun x ↦ (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w) x) i) ∧
    ‖coordGradW1p w i‖ ≤
      ‖TauCeti.Wkp.iteratedGradient 1 w‖ +
        ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w)‖ := by
  let μ_Ω := (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).restrict (Ω : Set _)
  let ℓ : TauCeti.IteratedGradient (EuclideanSpace ℝ (Fin (m + 1))) 0 →L[ℝ] ℝ :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)
  have hℓ_norm : ‖ℓ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound ℓ zero_le_one fun x ↦ by
      rw [one_mul]
      change ‖(x : EuclideanSpace ℝ (Fin (m + 1))) i‖ ≤ ‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖
      exact PiLp.norm_apply_le (x : EuclideanSpace ℝ (Fin (m + 1))) i
  constructor
  · dsimp only [coordGradW1p]
    rw [TauCeti.W1p.value_mk]
    exact ℓ.coeFn_compLpL _
  · have h1 := TauCeti.W1p.norm_le_norm_value_add_norm_gradient (coordGradW1p w i)
    have hval_eq : TauCeti.W1p.value (coordGradW1p w i) =
        ℓ.compLpL Q μ_Ω (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w)) := by
      dsimp only [coordGradW1p]; exact TauCeti.W1p.value_mk _ _ _
    have hgrad_eq : TauCeti.W1p.gradient (coordGradW1p w i) =
        (TauCeti.scalarGradientL ℓ).compLpL Q μ_Ω (TauCeti.Wkp.iteratedGradient 1 w) := by
      dsimp only [coordGradW1p]; exact TauCeti.W1p.gradient_mk _ _ _
    rw [hval_eq, hgrad_eq] at h1
    have hv : ‖ℓ.compLpL Q μ_Ω
        (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w))‖ ≤
        ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w)‖ := by
      calc ‖ℓ.compLpL Q μ_Ω
              (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w))‖
          ≤ ‖ℓ.compLpL Q μ_Ω‖ *
              ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w)‖ :=
            mul_le_mul_of_nonneg_right (ℓ.norm_compLpL_le.trans hℓ_norm) (norm_nonneg _)
        _ = ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w)‖ := one_mul _
    have hg : ‖(TauCeti.scalarGradientL ℓ).compLpL Q μ_Ω
        (TauCeti.Wkp.iteratedGradient 1 w)‖ ≤
        ‖TauCeti.Wkp.iteratedGradient 1 w‖ := by
      calc ‖(TauCeti.scalarGradientL ℓ).compLpL Q μ_Ω
              (TauCeti.Wkp.iteratedGradient 1 w)‖
          ≤ ‖(TauCeti.scalarGradientL ℓ).compLpL Q μ_Ω‖ *
              ‖TauCeti.Wkp.iteratedGradient 1 w‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖TauCeti.Wkp.iteratedGradient 1 w‖ :=
            mul_le_mul_of_nonneg_right
              (((TauCeti.scalarGradientL ℓ).norm_compLpL_le.trans
                (TauCeti.norm_scalarGradientL_le ℓ)).trans hℓ_norm) (norm_nonneg _)
        _ = ‖TauCeti.Wkp.iteratedGradient 1 w‖ := one_mul _
    linarith

private lemma coordGrad_morrey_eqOn {m : ℕ} {q_nn : ℝ≥0} [Fact (1 ≤ (q_nn : ℝ≥0∞))]
    {v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hv_c1 : ContDiffOn ℝ 1 v (Metric.ball 0 1))
    (w_Q : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin (m + 1))))
      ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ (q_nn : ℝ≥0∞) 2)
    (hwQ_grad : (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w_Q) : _ → _)
      =ᵐ[volume.restrict (Metric.ball 0 1)] ∇ v)
    (T_morrey : TauCeti.W1p (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))
        ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ (q_nn : ℝ≥0∞) →L[ℝ]
      TauCeti.HolderSpace (1 - finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) / q_nn)
        (closure (Metric.ball (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) 1)) ℝ)
    (hT_morrey : ∀ u : TauCeti.W1p (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))
        ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ (q_nn : ℝ≥0∞),
      ∀ᵐ z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) ∂volume,
        ∀ hz : z ∈ (⟨Metric.ball 0 1, Metric.isOpen_ball⟩ :
          Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))),
          (T_morrey u) ⟨z, subset_closure hz⟩ = TauCeti.W1p.value u z)
    (i : Fin (m + 1)) :
    let Ω : Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let Ω_split : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) :=
      ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let d'_i : TauCeti.W1p volume Ω_split (q_nn : ℝ≥0∞) :=
      TauCeti.W1p.compAffineIsometryEquivL (ballSplitEquiv m).toAffineIsometryEquiv
        (preimage_ballSplitEquiv_unitBall m) (coordGradW1p (Ω := Ω) w_Q i)
    ∀ {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ Metric.ball 0 1),
      (∇ v x) i =
        (T_morrey d'_i) ⟨(ballSplitEquiv m).symm x, subset_closure (by
          change ‖(ballSplitEquiv m).symm x - 0‖ < 1
          simpa [(ballSplitEquiv m).symm.norm_map] using hx)⟩ := by
  classical
  dsimp only
  let Ω : Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let Ω_split : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) :=
    ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let e := ballSplitEquiv m
  let d_i := coordGradW1p (Ω := Ω) w_Q i
  let d'_i : TauCeti.W1p volume Ω_split (q_nn : ℝ≥0∞) :=
    TauCeti.W1p.compAffineIsometryEquivL e.toAffineIsometryEquiv
      (preimage_ballSplitEquiv_unitBall m) d_i
  let H_i := T_morrey d'_i
  have hd_val := (coordGradW1p_value_ae_and_norm_le w_Q i).1
  have hd_ae_grad : (TauCeti.W1p.value d_i : _ → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun z ↦ (∇ v z) i := by
    filter_upwards [hd_val, hwQ_grad] with z h1 h2
    rw [h1, h2]
  have hmp : MeasurePreserving e (volume.restrict (Ω_split : Set _))
      (volume.restrict (Ω : Set _)) := by
    change MeasurePreserving e
      (volume.restrict (Metric.ball (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) 1))
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))
    rw [preimage_ballSplitEquiv_unitBall m]
    exact e.measurePreserving.restrict_preimage Metric.isOpen_ball.measurableSet
  have hd'_ae : (TauCeti.W1p.value d'_i : _ → ℝ) =ᵐ[volume.restrict (Ω_split : Set _)]
      fun z ↦ (∇ v (e z)) i := by
    filter_upwards [TauCeti.W1p.value_compAffineIsometryEquivL_ae e.toAffineIsometryEquiv
        (preimage_ballSplitEquiv_unitBall m) d_i,
      hmp.quasiMeasurePreserving.ae hd_ae_grad] with z h1 h2
    exact h1.trans h2
  let g₁ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) → ℝ :=
    fun z ↦ if hz : z ∈ closure (Ω_split : Set _) then H_i ⟨z, hz⟩ else 0
  have hg₁_val : ∀ (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) (hz : z ∈ (Ω_split : Set _)),
      g₁ z = H_i ⟨z, subset_closure hz⟩ := fun z hz ↦ by
    dsimp only [g₁]
    split_ifs with hmem
    · rfl
    · exact False.elim (hmem (subset_closure hz))
  have hg₁_cont : ContinuousOn g₁ (Ω_split : Set _) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq_res : ((Ω_split : Set _).domRestrict g₁) =
        fun z : (Ω_split : Set _) ↦ H_i ⟨z.1, subset_closure z.2⟩ :=
      funext fun z ↦ hg₁_val z.1 z.2
    rw [heq_res]
    exact H_i.continuous.comp (continuous_subtype_val.subtype_mk fun z ↦ subset_closure z.2)
  have hg₂_cont : ContinuousOn (fun z ↦ (∇ v (e z)) i) (Ω_split : Set _) := by
    have hgv_cont : ContinuousOn (∇ v) (Ω : Set _) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1)))).symm.continuous
        |>.comp_continuousOn (hv_c1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl)
    have hmaps : MapsTo e (Ω_split : Set _) (Ω : Set _) := fun z hz ↦ by
      change z ∈ Metric.ball 0 1 at hz
      rw [preimage_ballSplitEquiv_unitBall m] at hz
      exact hz
    exact (PiLp.continuous_apply 2 _ i).comp_continuousOn
      (hgv_cont.comp e.continuous.continuousOn hmaps)
  have hg_ae : g₁ =ᵐ[volume.restrict (Ω_split : Set _)] fun z ↦ (∇ v (e z)) i := by
    have hae1 : g₁ =ᵐ[volume.restrict (Ω_split : Set _)] TauCeti.W1p.value d'_i := by
      refine (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mpr ?_
      filter_upwards [hT_morrey d'_i] with z hz hzΩ
      exact (hg₁_val z hzΩ).trans (hz hzΩ)
    exact hae1.trans hd'_ae
  have hg_eq : Set.EqOn g₁ (fun z ↦ (∇ v (e z)) i) (Ω_split : Set _) :=
    continuousOn_eq_of_ae_restrict_open volume Metric.isOpen_ball hg₁_cont hg₂_cont hg_ae
  intro x hx
  have hx' : e.symm x ∈ (Ω_split : Set _) := by
    change ‖e.symm x - 0‖ < 1; simpa [e.symm.norm_map] using hx
  have h := (hg₁_val _ hx').symm.trans (hg_eq hx')
  simpa [e.apply_symm_apply] using h.symm

private lemma holderSpace_dist_le_norm {α : ℝ≥0} {X : Type*} [MetricSpace X]
    (hα : α = 1 / 2) (f : TauCeti.HolderSpace α X ℝ) {B : ℝ} (hf : ‖f‖ ≤ B) (p q : X)
    {d : ℝ} (hd : dist p q = d) :
    dist (f p) (f q) ≤ B * d ^ ((1 / 2 : ℝ≥0) : ℝ) := by
  have h1 : dist (f p) (f q) ≤
      (nnHolderNorm α (f : X → ℝ) : ℝ) * dist p q ^ (α : ℝ) :=
    f.holderWith.dist_le p q
  have h2 : (nnHolderNorm α (f : X → ℝ) : ℝ) ≤ ‖f‖ := by
    rw [TauCeti.HolderSpace.norm_def, TauCeti.HolderSpace.coe_toBoundedContinuousFunction]
    exact le_add_of_nonneg_left (norm_nonneg f.toBoundedContinuousFunction)
  have h3 : (nnHolderNorm α (f : X → ℝ) : ℝ) ≤ B := h2.trans hf
  have h4 : (nnHolderNorm α (f : X → ℝ) : ℝ) * d ^ ((1 / 2 : ℝ≥0) : ℝ) ≤
      B * d ^ ((1 / 2 : ℝ≥0) : ℝ) :=
    mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (hd ▸ dist_nonneg) _)
  have hd1 : dist p q ^ (α : ℝ) = d ^ ((1 / 2 : ℝ≥0) : ℝ) := by rw [hd, hα]
  rw [hd1] at h1
  exact h1.trans h4

private lemma coord_holder_of_wkp2_ball {m : ℕ} {q_nn : ℝ≥0}
    [Fact (1 ≤ (q_nn : ℝ≥0∞))]
    {v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hv_c1 : ContDiffOn ℝ 1 v (Metric.ball 0 1))
    (w_Q : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin (m + 1))))
      ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ (q_nn : ℝ≥0∞) 2)
    (hwQ_grad : (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w_Q) : _ → _)
      =ᵐ[volume.restrict (Metric.ball 0 1)] ∇ v)
    (T_morrey : TauCeti.W1p (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))
        ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ (q_nn : ℝ≥0∞) →L[ℝ]
      TauCeti.HolderSpace (1 - finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) / q_nn)
        (closure (Metric.ball (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) 1)) ℝ)
    (hT_morrey : ∀ u : TauCeti.W1p (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))
        ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ (q_nn : ℝ≥0∞),
      ∀ᵐ z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) ∂volume,
        ∀ hz : z ∈ (⟨Metric.ball 0 1, Metric.isOpen_ball⟩ :
          Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))),
          (T_morrey u) ⟨z, subset_closure hz⟩ = TauCeti.W1p.value u z)
    {B_est : ℝ}
    (hwQ_est : ‖TauCeti.Wkp.iteratedGradient 1 w_Q‖ +
      ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w_Q)‖ ≤ B_est)
    (hexp : (1 - finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) / q_nn : ℝ≥0) = 1 / 2)
    (i : Fin (m + 1)) {x y : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : x ∈ Metric.ball 0 1) (hy : y ∈ Metric.ball 0 1) :
    |(∇ v x) i - (∇ v y) i| ≤
      (‖T_morrey‖ * B_est) * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := by
  let Ω : Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let Ω_split : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) :=
    ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let e := ballSplitEquiv m
  let d_i := coordGradW1p (Ω := Ω) w_Q i
  let d'_i : TauCeti.W1p volume Ω_split (q_nn : ℝ≥0∞) :=
    TauCeti.W1p.compAffineIsometryEquivL e.toAffineIsometryEquiv
      (preimage_ballSplitEquiv_unitBall m) d_i
  have hd'_norm : ‖d'_i‖ ≤ B_est :=
    (TauCeti.W1p.norm_compAffineIsometryEquivL_le _ _ d_i).trans
      ((coordGradW1p_value_ae_and_norm_le w_Q i).2.trans hwQ_est)
  let H_i := T_morrey d'_i
  have hHi_norm : ‖H_i‖ ≤ ‖T_morrey‖ * B_est :=
    (T_morrey.le_opNorm d'_i).trans
      (mul_le_mul_of_nonneg_left hd'_norm (norm_nonneg T_morrey))
  have hx' : e.symm x ∈ (Ω_split : Set _) := by
    change ‖e.symm x - 0‖ < 1; simpa [e.symm.norm_map] using hx
  have hy' : e.symm y ∈ (Ω_split : Set _) := by
    change ‖e.symm y - 0‖ < 1; simpa [e.symm.norm_map] using hy
  have hex := coordGrad_morrey_eqOn hv_c1 w_Q hwQ_grad T_morrey hT_morrey i hx
  have hey := coordGrad_morrey_eqOn hv_c1 w_Q hwQ_grad T_morrey hT_morrey i hy
  let px : closure (Ω_split : Set _) := ⟨e.symm x, subset_closure hx'⟩
  let py : closure (Ω_split : Set _) := ⟨e.symm y, subset_closure hy'⟩
  have hdist_xy : dist px py = dist x y := by
    change dist (e.symm x) (e.symm y) = dist x y
    exact e.symm.isometry.dist_eq x y
  rw [hex, hey, ← Real.dist_eq]
  exact holderSpace_dist_le_norm hexp H_i hHi_norm px py hdist_xy

/-! ### 3. Global $C^{1, 1/2}$ Estimate on `Metric.ball 0 1` -/

/-- **Global `C^{1, 1/2}` gradient estimate on `Metric.ball 0 1` for weak Dirichlet Poisson
solutions.** For `1 ≤ N`, there exists a constant `C > 0` depending only on `N` such that for
every `M ≥ 0` and every `v, g : EuclideanSpace ℝ (Fin N) → ℝ` solving `-Δ v = g` weakly on
`Metric.ball 0 1`, continuous on `Metric.closedBall 0 1`, vanishing on `Metric.sphere 0 1`, and
bounded on `Metric.ball 0 1` by `|v x| ≤ M`, `‖∇ v x‖ ≤ M`, and `|g x| ≤ M`, the gradient `∇ v`
is `(1 / 2)`-Hölder on `Metric.ball 0 1` with constant `Real.toNNReal (C * M)`. -/
theorem exists_holderOnWith_gradient_ball {N : ℕ} (hN : 1 ≤ N) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : ℝ}, 0 ≤ M →
        ∀ {v g : EuclideanSpace ℝ (Fin N) → ℝ},
          solvesNegLaplacianOn ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ v g →
          ContinuousOn v (Metric.closedBall 0 1) →
          (∀ x ∈ Metric.sphere 0 1, v x = 0) →
          (∀ x ∈ Metric.ball 0 1, |v x| ≤ M ∧ ‖∇ v x‖ ≤ M ∧ |g x| ≤ M) →
          HolderOnWith (Real.toNNReal (C * M)) (1 / 2 : ℝ≥0) (∇ v) (Metric.ball 0 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hN)
  let Ω : Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let Ω_split : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) :=
    ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let q_nn : ℝ≥0 := 2 * ((m + 1 : ℕ) : ℝ≥0)
  let Q : ℝ≥0∞ := (q_nn : ℝ≥0∞)
  have hq_gt1 : (1 : ℝ≥0) < q_nn := by
    dsimp only [q_nn]; exact_mod_cast (by omega : 1 < 2 * (m + 1))
  have hQ_gt1 : 1 < Q := by
    rw [← ENNReal.coe_one]; exact ENNReal.coe_lt_coe.mpr hq_gt1
  let _ : Fact (1 ≤ Q) := ⟨hQ_gt1.le⟩
  have hQ_top : Q ≠ ⊤ := ENNReal.coe_ne_top
  have hq_morrey : (finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) : ℝ≥0) < q_nn := by
    rw [finrank_withLp_prod_euclidean]
    dsimp only [q_nn]
    exact_mod_cast (by omega : m + 1 < 2 * (m + 1))
  have hΩ_c11 : TauCeti.PDE.IsC11Domain (Nat.succ_pos m) (Ω : Set _) :=
    TauCeti.PDE.isC11Domain_ball (Nat.succ_pos m) 0 zero_lt_one
  obtain ⟨C_cz, hC_cz_pos, hcz⟩ := TauCeti.PDE.calderonZygmund_global_w2p_volume_estimate
    (Nat.succ_pos m) hQ_gt1 hQ_top hΩ_c11 (a := fun _ ↦ 1) (lam := 1) (Lam := 1) (β := 0) (γ := 0)
    continuousOn_const (TauCeti.PDE.uniformlyEllipticOn_const_one_one _) le_rfl le_rfl
  have hΩ_lip :
      (Metric.ball (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) 1).IsLipschitzDomainWith 1 :=
    TauCeti.isLipschitzDomainWith_ball 0 zero_lt_one zero_lt_one
  have hΩ_bdd : Bornology.IsBounded (Ω_split : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) :=
    Metric.isBounded_ball
  obtain ⟨T_morrey, hT_morrey⟩ :=
    TauCeti.W1p.exists_morreyEmbeddingL_of_isLipschitzDomainWith (Ω := Ω_split) (p := q_nn)
      hq_morrey hΩ_lip hΩ_bdd
  have hexp_eq : (1 - (finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) : ℝ≥0) / q_nn : ℝ≥0) =
      (1 / 2 : ℝ≥0) := by
    rw [finrank_withLp_prod_euclidean]
    apply NNReal.eq
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hdiv : (((m + 1 : ℕ) : ℝ≥0) / q_nn : ℝ≥0) ≤ 1 := by
      dsimp only [q_nn]
      rw [div_le_one₀ (by positivity)]
      exact_mod_cast (by omega : m + 1 ≤ 2 * (m + 1))
    rw [NNReal.coe_sub hdiv]
    have hq_coe : (q_nn : ℝ) = 2 * ((m : ℝ) + 1) := by dsimp only [q_nn]; push_cast; ring
    push_cast
    rw [hq_coe]
    field_simp [hm1]
    ring
  let V_Q : ℝ :=
    ‖Lp.const Q (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) (1 : ℝ)‖
  let C : ℝ := ((m + 1 : ℕ) : ℝ) * (‖T_morrey‖ * (C_cz * (2 * V_Q))) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ ((m + 1 : ℕ) : ℝ) * (‖T_morrey‖ * (C_cz * (2 * V_Q))) := by positivity
    linarith
  refine ⟨C, hC_pos, fun {M} hM {v g} hsol hv_cont hv_bdry hbdd ↦ ?_⟩
  have hg_loc : LocallyIntegrableOn g Ω volume := (solvesNegLaplacianOn_def Ω v g).mp hsol |>.2.1
  have hg_meas : AEStronglyMeasurable (-g) (volume.restrict (Ω : Set _)) :=
    (aestronglyMeasurable_restrict_ball_of_locallyIntegrableOn hg_loc).neg
  obtain ⟨hg2_mem, -⟩ := memLp_of_aestronglyMeasurable_bdd_ball (p := 2) hM ENNReal.ofNat_ne_top
    hg_meas fun x hx ↦ by
      simpa only [Pi.neg_apply, Real.norm_eq_abs, abs_neg] using (hbdd x hx).2.2
  obtain ⟨hgQ_mem, hgQ_norm⟩ := memLp_of_aestronglyMeasurable_bdd_ball (p := Q) hM hQ_top
    hg_meas fun x hx ↦ by
      simpa only [Pi.neg_apply, Real.norm_eq_abs, abs_neg] using (hbdd x hx).2.2
  let f₂ : Lp ℝ 2 (volume.restrict (Ω : Set _)) := hg2_mem.toLp (-g)
  let fQ : Lp ℝ Q (volume.restrict (Ω : Set _)) := hgQ_mem.toLp (-g)
  obtain ⟨w₂, hw₂_pde⟩ :=
    TauCeti.PDE.DirichletW2p.exists_poisson_h2_solution (Nat.succ_pos m) hΩ_c11 f₂
  have hw₂_val : (TauCeti.Wkp.value 2 w₂.1 : _ → ℝ) =ᵐ[volume.restrict (Ω : Set _)] v :=
    eq_firstOrder_poisson_solution hM hsol hv_cont hv_bdry hbdd w₂ f₂ hg2_mem.coeFn_toLp hw₂_pde
  obtain ⟨w_Q, hwQ_0, hwQ_w₂⟩ := TauCeti.PDE.DirichletW2p.exists_wkp2_bootstrap
    (Nat.succ_pos m) ENNReal.one_lt_two ENNReal.ofNat_ne_top hQ_gt1 hQ_top hΩ_c11
    continuousOn_const (TauCeti.PDE.uniformlyEllipticOn_const_one_one _)
    (b := 0) aestronglyMeasurable_const (β := 0) (Eventually.of_forall fun _ ↦ by simp)
    (c := 0) aestronglyMeasurable_const (γ := 0) (Eventually.of_forall fun _ ↦ by simp)
    hgQ_mem w₂.1 (TauCeti.PDE.DirichletW2p.mem_zeroTraceW2pSubmodule.mp w₂.2)
    (hw₂_pde.trans hg2_mem.coeFn_toLp)
  have hwQ_val : (TauCeti.Wkp.value 2 w_Q : _ → ℝ) =ᵐ[volume.restrict (Ω : Set _)] v :=
    hwQ_w₂.trans hw₂_val
  obtain ⟨hwQ_grad_w₂, hwQ_hess_w₂⟩ :=
    TauCeti.PDE.DirichletW2p.wkp2_ae_eq_of_value_ae_eq hwQ_w₂
  have hwQ_pde : TauCeti.PDE.strongNonDivergenceOp (fun _ ↦ 1) 0 0 w_Q
      =ᵐ[volume.restrict Ω] fQ := by
    filter_upwards [hwQ_w₂, hwQ_grad_w₂, hwQ_hess_w₂, hw₂_pde, hg2_mem.coeFn_toLp,
      hgQ_mem.coeFn_toLp] with x h1 h2 h3 h4 h5 h6
    have heq_w₂ : (TauCeti.PDE.strongNonDivergenceOp (fun _ ↦ 1) 0 0 w₂.1 x) =
        (TauCeti.PDE.strongNonDivergenceOp (fun _ ↦ 1) 0 0 w_Q x) := by
      rw [TauCeti.PDE.strongNonDivergenceOp_apply, TauCeti.PDE.strongNonDivergenceOp_apply,
        h1, h2, h3]
    rw [← heq_w₂, h4, h5, h6]
  have hv_c1 : ContDiffOn ℝ 1 v Ω := (solvesNegLaplacianOn_def Ω v g).mp hsol |>.1
  have hwQ_grad : (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w_Q) : _ → _)
      =ᵐ[volume.restrict (Ω : Set _)] ∇ v := by
    have hval1 : (TauCeti.Wkp.value 1 (TauCeti.Wkp.lowerOrder 1 w_Q) : _ → ℝ)
        =ᵐ[volume.restrict Ω] v := by
      simpa only [TauCeti.Wkp.value_succ] using hwQ_val
    have h := (TauCeti.Wkp.hasWeakFDerivOn_value (TauCeti.Wkp.lowerOrder 1 w_Q)).ae_eq
      ((TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) hv_c1).congr_ae hval1.symm)
    filter_upwards [h] with x hx
    exact innerSL_inj.mp hx
  have hwQ_val_norm : ‖TauCeti.Wkp.value 2 w_Q‖ ≤ M * V_Q := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [hwQ_val,
      Lp.coeFn_const Q (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))
        (1 : ℝ),
      ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hxv h1 hxB
    rw [hxv, h1]
    simpa [Real.norm_eq_abs] using (hbdd x hxB).1
  have hwQ_est : ‖TauCeti.Wkp.iteratedGradient 1 w_Q‖ +
      ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w_Q)‖ ≤
      C_cz * (2 * V_Q) * M := by
    have h1 := hcz w_Q fQ (b := 0) (c := 0) aestronglyMeasurable_const
      (Eventually.of_forall fun _ ↦ by simp) aestronglyMeasurable_const
      (Eventually.of_forall fun _ ↦ by simp) hwQ_0 hwQ_pde
    have hsum : ‖fQ‖ + ‖TauCeti.Wkp.value 2 w_Q‖ ≤ 2 * V_Q * M := by
      dsimp only [fQ, V_Q] at hgQ_norm hwQ_val_norm ⊢
      linarith
    calc ‖TauCeti.Wkp.iteratedGradient 1 w_Q‖ +
            ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w_Q)‖
        ≤ C_cz * (‖fQ‖ + ‖TauCeti.Wkp.value 2 w_Q‖) := h1
      _ ≤ C_cz * (2 * V_Q * M) := mul_le_mul_of_nonneg_left hsum hC_cz_pos.le
      _ = C_cz * (2 * V_Q) * M := by ring
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [Real.coe_toNNReal _ (mul_nonneg hC_pos.le hM), dist_eq_norm]
  have hnorm_sum : ‖∇ v x - ∇ v y‖ ≤ ∑ i : Fin (m + 1), |(∇ v x) i - (∇ v y) i| := by
    have hrepr : ∇ v x - ∇ v y =
        ∑ i : Fin (m + 1), ((∇ v x) i - (∇ v y) i) • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hrepr]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
  calc ‖∇ v x - ∇ v y‖
      ≤ ∑ i : Fin (m + 1), |(∇ v x) i - (∇ v y) i| := hnorm_sum
    _ ≤ ∑ _i : Fin (m + 1),
          (‖T_morrey‖ * (C_cz * (2 * V_Q) * M)) * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ) :=
        Finset.sum_le_sum fun i _ ↦
          coord_holder_of_wkp2_ball hv_c1 w_Q hwQ_grad T_morrey hT_morrey hwQ_est hexp_eq i hx hy
    _ = (((m + 1 : ℕ) : ℝ) * (‖T_morrey‖ * (C_cz * (2 * V_Q))) * M) *
          dist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ (C * M) * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _)
        dsimp only [C]
        nlinarith

/-! ### 4. Dilation & Smooth Cutoff Localization of Weak Poisson Solutions -/

private lemma gradient_eq_zero_of_eventuallyEq_zero {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (h : f =ᶠ[𝓝 x] 0) : ∇ f x = 0 := by
  have hfd : fderiv ℝ f x = 0 := by
    rw [h.fderiv_eq]
    exact fderiv_const_apply (0 : ℝ)
  simp [gradient, hfd]

/-- **Dilation scaling of `solvesNegLaplacianOn`.** If `0 < a`, `(U : Set _) = (a • ·) ⁻¹' V`, and
`solvesNegLaplacianOn V u g`, then `z ↦ u (a • z)` solves
`-Δ (u (a • ·)) = a ^ 2 * g (a • ·)` weakly on `U`. -/
theorem solvesNegLaplacianOn_comp_smul {N : ℕ} {a : ℝ} (ha : 0 < a)
    {U V : Opens (EuclideanSpace ℝ (Fin N))}
    (hUV : (U : Set (EuclideanSpace ℝ (Fin N))) = (fun z ↦ a • z) ⁻¹' (V : Set _))
    {u g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hsol : solvesNegLaplacianOn V u g) :
    solvesNegLaplacianOn U (fun z ↦ u (a • z)) (fun z ↦ a ^ 2 * g (a • z)) := by
  rw [solvesNegLaplacianOn_def] at hsol ⊢
  obtain ⟨hu_c1, hg_loc, htest⟩ := hsol
  have hmaps : MapsTo (fun z : EuclideanSpace ℝ (Fin N) ↦ a • z) U V :=
    fun z hz ↦ by rwa [hUV] at hz
  refine ⟨hu_c1.comp (contDiff_id.const_smul a).contDiffOn hmaps,
    (hg_loc.comp_smul_of_mapsTo ha.ne' hmaps).smul (a ^ 2), fun η ↦ ?_⟩
  let K_img : Set (EuclideanSpace ℝ (Fin N)) :=
    (fun z : EuclideanSpace ℝ (Fin N) ↦ a • z) '' tsupport (η : EuclideanSpace ℝ (Fin N) → ℝ)
  have hK_cpt : IsCompact K_img :=
    η.hasCompactSupport.image (continuous_id.const_smul a)
  have hsupp_sub : Function.support (fun y : EuclideanSpace ℝ (Fin N) ↦ η (a⁻¹ • y)) ⊆ K_img :=
    fun y hy ↦ ⟨a⁻¹ • y, subset_tsupport _ hy, smul_inv_smul₀ ha.ne' y⟩
  have htsupp_sub : tsupport (fun y : EuclideanSpace ℝ (Fin N) ↦ η (a⁻¹ • y)) ⊆ V := by
    refine (closure_minimal hsupp_sub hK_cpt.isClosed).trans ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hmaps (η.tsupport_subset hz)
  let ψ : 𝓓(V, ℝ) :=
    ⟨fun y ↦ η (a⁻¹ • y), η.contDiff.comp (contDiff_id.const_smul a⁻¹),
      HasCompactSupport.of_support_subset_isCompact hK_cpt hsupp_sub, htsupp_sub⟩
  have hgrad_ψ : ∀ y, ∇ (ψ : EuclideanSpace ℝ (Fin N) → ℝ) y =
      a⁻¹ • ∇ (η : EuclideanSpace ℝ (Fin N) → ℝ) (a⁻¹ • y) := fun y ↦ by
    have hf : fderiv ℝ (ψ : EuclideanSpace ℝ (Fin N) → ℝ) y =
        a⁻¹ • fderiv ℝ (η : EuclideanSpace ℝ (Fin N) → ℝ) (a⁻¹ • y) := by
      have hsm : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin N) ↦ a⁻¹ • w)
          (a⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) y :=
        (hasFDerivAt_id y).const_smul a⁻¹
      have hc : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin N) ↦ η (a⁻¹ • w))
          ((fderiv ℝ (η : EuclideanSpace ℝ (Fin N) → ℝ) (a⁻¹ • y)).comp
            (a⁻¹ • ContinuousLinearMap.id ℝ _)) y :=
        ((η.contDiff.differentiable (by simp) _).hasFDerivAt).comp y hsm
      change fderiv ℝ (fun w : EuclideanSpace ℝ (Fin N) ↦ η (a⁻¹ • w)) y = _
      rw [hc.fderiv]
      ext ξ; simp
    simp [gradient, hf]
  have hpt_lhs : ∀ z : EuclideanSpace ℝ (Fin N),
      ⟪∇ (η : EuclideanSpace ℝ (Fin N) → ℝ) z, ∇ (fun w ↦ u (a • w)) z⟫_ℝ =
        a ^ 2 * ⟪∇ (ψ : EuclideanSpace ℝ (Fin N) → ℝ) (a • z), ∇ u (a • z)⟫_ℝ := fun z ↦ by
    by_cases hz : z ∈ (U : Set (EuclideanSpace ℝ (Fin N)))
    · have hdu : DifferentiableAt ℝ u (a • z) :=
        (hu_c1.differentiableOn one_ne_zero).differentiableAt (V.isOpen.mem_nhds (hmaps hz))
      have hgrad_u : ∇ (fun w ↦ u (a • w)) z = a • ∇ u (a • z) := by
        have hsm : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin N) ↦ a • w)
            (a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) z :=
          (hasFDerivAt_id z).const_smul a
        have hc : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin N) ↦ u (a • w))
            ((fderiv ℝ u (a • z)).comp (a • ContinuousLinearMap.id ℝ _)) z :=
          hdu.hasFDerivAt.comp z hsm
        have hf : fderiv ℝ (fun w : EuclideanSpace ℝ (Fin N) ↦ u (a • w)) z =
            a • fderiv ℝ u (a • z) := by
          rw [hc.fderiv]
          ext ξ; simp
        simp [gradient, hf]
      rw [hgrad_u, hgrad_ψ (a • z), inv_smul_smul₀ ha.ne', inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      field_simp [ha.ne']
    · have hnot : z ∉ tsupport (η : EuclideanSpace ℝ (Fin N) → ℝ) :=
        fun ht ↦ hz (η.tsupport_subset ht)
      have hg0 := gradient_eq_zero_of_eventuallyEq_zero (notMem_tsupport_iff_eventuallyEq.mp hnot)
      rw [hgrad_ψ (a • z), inv_smul_smul₀ ha.ne', hg0]
      simp
  have hscale_lhs := Measure.integral_comp_smul (volume : Measure (EuclideanSpace ℝ (Fin N)))
    (fun y ↦ ⟪∇ (ψ : EuclideanSpace ℝ (Fin N) → ℝ) y, ∇ u y⟫_ℝ) a
  have hscale_rhs := Measure.integral_comp_smul (volume : Measure (EuclideanSpace ℝ (Fin N)))
    (fun y ↦ (ψ : EuclideanSpace ℝ (Fin N) → ℝ) y * g y) a
  simp_rw [hpt_lhs]
  rw [integral_const_mul, hscale_lhs, htest ψ, ← hscale_rhs, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only [ψ]
  simp only [TestFunction.coe_mk, inv_smul_smul₀ ha.ne']
  ring

private lemma tsupport_gradient_subset {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    tsupport (∇ f) ⊆ tsupport f := by
  refine closure_minimal (fun y hy ↦ ?_) (isClosed_tsupport f)
  by_contra hnot
  exact hy (gradient_eq_zero_of_eventuallyEq_zero (notMem_tsupport_iff_eventuallyEq.mp hnot))

private lemma trace_fderiv_gradient_eq_laplacian {N : ℕ}
    {χ : EuclideanSpace ℝ (Fin N) → ℝ} (hχ : ContDiff ℝ ∞ χ) (x : EuclideanSpace ℝ (Fin N)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))
      (fderiv ℝ (∇ χ) x).toLinearMap = Δ χ x := by
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin N))
  rw [LinearMap.trace_eq_sum_inner _ b, laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hf_eq : fderiv ℝ χ =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).toContinuousLinearMap ∘ ∇ χ := by
    ext y ξ; simp [toDual_gradient]
  have hd_grad : DifferentiableAt ℝ (∇ χ) x :=
    ((hχ.gradient_right (m := ∞) (by simp)).differentiable (by simp)) x
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hf_eq,
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).toContinuousLinearMap.hasFDerivAt.comp
      x hd_grad.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
  exact real_inner_comm _ _

/-- **Smooth cutoff localization of `solvesNegLaplacianOn`.** If `solvesNegLaplacianOn U u g`,
`χ` is smooth (`ContDiff ℝ ∞ χ`), and `(Ω : Set _) ∩ tsupport χ ⊆ U`, then `x ↦ χ x * u x` solves
`-Δ (χ u) = h` weakly on `Ω`, where `h x = χ x * g x - 2 * ⟪∇ χ x, ∇ u x⟫_ℝ - Δ χ x * u x` on `U`
and `0` outside `U`. -/
theorem solvesNegLaplacianOn_cutoff_mul {N : ℕ}
    {Ω U : Opens (EuclideanSpace ℝ (Fin N))}
    {u g χ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hsol : solvesNegLaplacianOn U u g)
    (hχ : ContDiff ℝ ∞ χ)
    (hsupp : (Ω : Set (EuclideanSpace ℝ (Fin N))) ∩ tsupport χ ⊆ (U : Set _)) :
    solvesNegLaplacianOn Ω (fun x ↦ χ x * u x)
      (Set.indicator (U : Set _)
        (fun x ↦ χ x * g x - 2 * ⟪∇ χ x, ∇ u x⟫_ℝ - Δ χ x * u x)) := by
  classical
  rw [solvesNegLaplacianOn_def] at hsol ⊢
  obtain ⟨hu_c1, hg_loc, htest⟩ := hsol
  have hv_c1 : ContDiffOn ℝ 1 (fun x ↦ χ x * u x) Ω := by
    intro x hxΩ
    by_cases hxU : x ∈ (U : Set (EuclideanSpace ℝ (Fin N)))
    · exact (((hχ.of_le (by simp)).contDiffAt.mul
        (hu_c1.contDiffAt (U.isOpen.mem_nhds hxU)))).contDiffWithinAt
    · have hnot : x ∉ tsupport χ := fun ht ↦ hxU (hsupp ⟨hxΩ, ht⟩)
      have hev : (fun y ↦ χ y * u y) =ᶠ[𝓝 x] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with y hy
        simp [hy]
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  have hgrad_u_cont : ContinuousOn (∇ u) U :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp_continuousOn
      (hu_c1.continuousOn_fderiv_of_isOpen U.isOpen le_rfl)
  have hgu_cont : ContinuousOn (fun x ↦ 2 * ⟪∇ χ x, ∇ u x⟫_ℝ + Δ χ x * u x) U := by
    have hgrad_χ : Continuous (∇ χ) := (hχ.gradient_right (m := ∞) (by simp)).continuous
    have hlap_χ : Continuous (Δ χ) := (hχ.laplacian (m := ∞) (by simp)).continuous
    exact (continuousOn_const.mul (hgrad_χ.continuousOn.inner hgrad_u_cont)).add
      (hlap_χ.continuousOn.mul hu_c1.continuousOn)
  have hh_loc_U : LocallyIntegrableOn
      (fun x ↦ χ x * g x - 2 * ⟪∇ χ x, ∇ u x⟫_ℝ - Δ χ x * u x) U volume := by
    have h1 : LocallyIntegrableOn (fun x ↦ χ x * g x) U volume := by
      simpa only [smul_eq_mul] using
        hg_loc.continuousOn_smul_of_isOpen U.isOpen hχ.continuous.continuousOn
    have h2 : LocallyIntegrableOn (fun x ↦ 2 * ⟪∇ χ x, ∇ u x⟫_ℝ + Δ χ x * u x) U volume :=
      hgu_cont.locallyIntegrableOn U.isOpen.measurableSet
    exact (h1.sub h2).congr (by
      filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x _
      dsimp only [Pi.sub_apply]
      ring)
  have hh_loc_Ω : LocallyIntegrableOn
      (Set.indicator (U : Set _)
        (fun x ↦ χ x * g x - 2 * ⟪∇ χ x, ∇ u x⟫_ℝ - Δ χ x * u x)) Ω volume := by
    intro x hxΩ
    by_cases hxU : x ∈ (U : Set (EuclideanSpace ℝ (Fin N)))
    · obtain ⟨W, hW_nhds, hW_int⟩ := hh_loc_U x hxU
      rw [nhdsWithin_eq_nhds.mpr (U.isOpen.mem_nhds hxU)] at hW_nhds
      have hWU : W ∩ U ∈ 𝓝[Ω] x :=
        nhdsWithin_le_nhds (Filter.inter_mem hW_nhds (U.isOpen.mem_nhds hxU))
      refine ⟨W ∩ U, hWU, (hW_int.mono_set inter_subset_left).congr ?_⟩
      filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right
        (ae_restrict_mem U.isOpen.measurableSet)] with y hyU
      exact (Set.indicator_of_mem hyU
        (fun z ↦ χ z * g z - 2 * ⟪∇ χ z, ∇ u z⟫_ℝ - Δ χ z * u z)).symm
    · have hnot : x ∉ tsupport χ := fun ht ↦ hxU (hsupp ⟨hxΩ, ht⟩)
      let W : Set (EuclideanSpace ℝ (Fin N)) := (Ω : Set _) ∩ (tsupport χ)ᶜ
      have hW_open : IsOpen W := Ω.isOpen.inter (isClosed_tsupport χ).isOpen_compl
      refine ⟨W, nhdsWithin_le_nhds (hW_open.mem_nhds ⟨hxΩ, hnot⟩), ?_⟩
      refine integrableOn_zero.congr ?_
      filter_upwards [ae_restrict_mem hW_open.measurableSet] with y hyW
      by_cases hyU : y ∈ (U : Set _)
      · have h0 : χ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hyW.2
        have hχ0 : χ y = 0 := h0.eq_of_nhds
        have hgχ0 : ∇ χ y = 0 := gradient_eq_zero_of_eventuallyEq_zero h0
        have hΔχ0 : Δ χ y = 0 :=
          image_eq_zero_of_notMem_tsupport fun ht ↦ hyW.2 (TauCeti.tsupport_laplacian_subset χ ht)
        simp [Set.indicator_of_mem hyU, hχ0, hgχ0, hΔχ0]
      · simp [Set.indicator_of_notMem hyU]
  refine ⟨hv_c1, hh_loc_Ω, fun η ↦ ?_⟩
  have htsupp_χη : tsupport (fun x ↦ χ x * (η : EuclideanSpace ℝ (Fin N) → ℝ) x) ⊆ U :=
    fun x hx ↦ hsupp ⟨η.tsupport_subset (tsupport_mul_subset_right hx),
      tsupport_mul_subset_left hx⟩
  let ψ : 𝓓(U, ℝ) :=
    ⟨fun x ↦ χ x * η x, hχ.mul η.contDiff, η.hasCompactSupport.mul_left, htsupp_χη⟩
  have htsupp_Φ : tsupport (fun x ↦ (η : EuclideanSpace ℝ (Fin N) → ℝ) x • ∇ χ x) ⊆ U :=
    fun x hx ↦ hsupp ⟨η.tsupport_subset (tsupport_smul_subset_left _ _ hx),
      tsupport_gradient_subset χ (tsupport_smul_subset_right _ _ hx)⟩
  let Φ : 𝓓(U, EuclideanSpace ℝ (Fin N)) :=
    ⟨fun x ↦ η x • ∇ χ x, η.contDiff.smul (hχ.gradient_right (m := ∞) (by simp)),
      η.hasCompactSupport.smul_right, htsupp_Φ⟩
  have htsupp_lap : tsupport (fun x ↦ (η : EuclideanSpace ℝ (Fin N) → ℝ) x * Δ χ x) ⊆ U :=
    fun x hx ↦ hsupp ⟨η.tsupport_subset (tsupport_mul_subset_left hx),
      TauCeti.tsupport_laplacian_subset χ (tsupport_mul_subset_right hx)⟩
  let ξ_lap : 𝓓(U, ℝ) :=
    ⟨fun x ↦ η x * Δ χ x, η.contDiff.mul (hχ.laplacian (m := ∞) (by simp)),
      η.hasCompactSupport.mul_right, htsupp_lap⟩
  have hw_u := TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) hu_c1
  have hdiv_ibp := hw_u.integral_divergenceCLM_smul_eq_neg_integral Φ
  have hdiv_eq : ∀ x, TestFunction.divergenceCLM Φ x =
      (η : EuclideanSpace ℝ (Fin N) → ℝ) x * Δ χ x +
        ⟪∇ (η : EuclideanSpace ℝ (Fin N) → ℝ) x, ∇ χ x⟫_ℝ := fun x ↦ by
    rw [TestFunction.divergenceCLM_apply]
    change LinearMap.trace ℝ _
      (fderiv ℝ (fun y ↦ (η : EuclideanSpace ℝ (Fin N) → ℝ) y • ∇ χ y) x).toLinearMap = _
    rw [TauCeti.trace_fderiv_smul (η.contDiff.differentiable (by simp) x)
      ((hχ.gradient_right (m := ∞) (by simp)).differentiable (by simp) x),
      trace_fderiv_gradient_eq_laplacian hχ x, inner_gradient_left]
  have hu_loc : LocallyIntegrableOn u U volume :=
    hu_c1.continuousOn.locallyIntegrableOn U.isOpen.measurableSet
  have hint_div : Integrable (fun x ↦ TestFunction.divergenceCLM Φ x * u x) volume := by
    simpa only [smul_eq_mul] using (TestFunction.divergenceCLM Φ).integrable_smul hu_loc
  have hint_lap : Integrable (fun x ↦ (η : _ → ℝ) x * Δ χ x * u x) volume := by
    simpa only [ξ_lap, TestFunction.coe_mk, smul_eq_mul] using ξ_lap.integrable_smul hu_loc
  have hint_Φu : Integrable (fun x ↦ (η : _ → ℝ) x * ⟪∇ χ x, ∇ u x⟫_ℝ) volume := by
    have heq_sum : (fun x ↦ (η : _ → ℝ) x * ⟪∇ χ x, ∇ u x⟫_ℝ) =
        fun x ↦ ∑ i : Fin N,
          ((TestFunction.postcompCLM (EuclideanSpace.proj (𝕜 := ℝ) i) Φ : 𝓓(U, ℝ)) x *
            (∇ u x) i) := by
      ext x
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (η : _ → ℝ) x * ((∇ u x) i * (∇ χ x) i) = ((η : _ → ℝ) x * (∇ χ x) i) * (∇ u x) i
      ring
    rw [heq_sum]
    refine integrable_finsetSum _ fun i _ ↦ ?_
    have hgu_i : LocallyIntegrableOn (fun x ↦ (∇ u x) i) U volume :=
      ((PiLp.continuous_apply 2 _ i).comp_continuousOn hgrad_u_cont).locallyIntegrableOn
        U.isOpen.measurableSet
    simpa only [smul_eq_mul] using
      (TestFunction.postcompCLM (EuclideanSpace.proj (𝕜 := ℝ) i) Φ).integrable_smul hgu_i
  have hint_ψu : Integrable (fun x ↦ ⟪∇ (ψ : _ → ℝ) x, ∇ u x⟫_ℝ) volume := by
    have heq_sum : (fun x ↦ ⟪∇ (ψ : _ → ℝ) x, ∇ u x⟫_ℝ) =
        fun x ↦ ∑ i : Fin N, (∇ (ψ : _ → ℝ) x) i * (∇ u x) i := by
      ext x
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, mul_comm]
    rw [heq_sum]
    refine integrable_finsetSum _ fun i _ ↦ ?_
    have hsupp_i : Function.support (fun x ↦ (∇ (ψ : _ → ℝ) x) i) ⊆ tsupport (ψ : _ → ℝ) := by
      intro x hx
      refine tsupport_gradient_subset (ψ : _ → ℝ) (subset_tsupport _ ?_)
      rw [Function.mem_support] at hx ⊢
      intro h0
      exact hx (by simp [h0])
    let θ_i : 𝓓(U, ℝ) :=
      ⟨fun x ↦ (∇ (ψ : _ → ℝ) x) i,
        (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
          (ψ.contDiff.gradient_right (m := ∞) (by simp)),
        HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport hsupp_i,
        (closure_minimal hsupp_i (isClosed_tsupport ψ)).trans ψ.tsupport_subset⟩
    have hgu_i : LocallyIntegrableOn (fun x ↦ (∇ u x) i) U volume :=
      ((PiLp.continuous_apply 2 _ i).comp_continuousOn hgrad_u_cont).locallyIntegrableOn
        U.isOpen.measurableSet
    have hint_i := θ_i.integrable_smul hgu_i
    refine hint_i.congr (ae_of_all _ fun x ↦ ?_)
    change (θ_i : _ → ℝ) x * (∇ u x) i = (∇ (ψ : _ → ℝ) x) i * (∇ u x) i
    rfl
  have hint_ψg : Integrable (fun x ↦ χ x * (η : _ → ℝ) x * g x) volume := by
    simpa only [ψ, TestFunction.coe_mk, smul_eq_mul] using ψ.integrable_smul hg_loc
  have hpt_lhs : ∀ x : EuclideanSpace ℝ (Fin N),
      ⟪∇ (η : _ → ℝ) x, ∇ (fun y ↦ χ y * u y) x⟫_ℝ =
        ((⟪∇ (ψ : _ → ℝ) x, ∇ u x⟫_ℝ - (η : _ → ℝ) x * ⟪∇ χ x, ∇ u x⟫_ℝ) +
          TestFunction.divergenceCLM Φ x * u x) - ((η : _ → ℝ) x * Δ χ x * u x) := fun x ↦ by
    by_cases hxU : x ∈ (U : Set (EuclideanSpace ℝ (Fin N)))
    · have hdu : DifferentiableAt ℝ u x :=
        (hu_c1.differentiableOn one_ne_zero).differentiableAt (U.isOpen.mem_nhds hxU)
      have hdχ : DifferentiableAt ℝ χ x := hχ.differentiable (by simp) x
      have hdη : DifferentiableAt ℝ (η : _ → ℝ) x := η.contDiff.differentiable (by simp) x
      have hg_χu : ∇ (fun y ↦ χ y * u y) x = u x • ∇ χ x + χ x • ∇ u x := by
        rw [gradient, show (fun y ↦ χ y * u y) = χ * u from rfl, fderiv_mul hdχ hdu]
        simp [gradient, map_add, map_smul, add_comm]
      have hg_ψ : ∇ (ψ : _ → ℝ) x = (η : _ → ℝ) x • ∇ χ x + χ x • ∇ (η : _ → ℝ) x := by
        rw [gradient, show (ψ : _ → ℝ) = χ * (η : _ → ℝ) from rfl, fderiv_mul hdχ hdη]
        simp [gradient, map_add, map_smul, add_comm]
      rw [hg_χu, hg_ψ, hdiv_eq x]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial]
      ring
    · have hnot_η_or_χ : x ∉ (Ω : Set _) ∨ x ∉ tsupport χ := by
        by_contra hall; push Not at hall; exact hxU (hsupp hall)
      have hψ0 : ∇ (ψ : _ → ℝ) x = 0 :=
        gradient_eq_zero_of_eventuallyEq_zero
          (notMem_tsupport_iff_eventuallyEq.mp fun ht ↦ hxU (ψ.tsupport_subset ht))
      have hdiv0 : TestFunction.divergenceCLM Φ x = 0 :=
        image_eq_zero_of_notMem_tsupport fun ht ↦
          hxU ((TestFunction.divergenceCLM Φ).tsupport_subset ht)
      rcases hnot_η_or_χ with hxΩ | hxχ
      · have hnotη : x ∉ tsupport (η : _ → ℝ) := fun ht ↦ hxΩ (η.tsupport_subset ht)
        have hη0 : (η : _ → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport hnotη
        have hgη0 : ∇ (η : _ → ℝ) x = 0 :=
          gradient_eq_zero_of_eventuallyEq_zero (notMem_tsupport_iff_eventuallyEq.mp hnotη)
        simp [hη0, hgη0, hψ0, hdiv0]
      · have hevχ : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxχ
        have hev_χu : (fun y ↦ χ y * u y) =ᶠ[𝓝 x] 0 := by
          filter_upwards [hevχ] with y hy; simp [hy]
        have hg_χu0 : ∇ (fun y ↦ χ y * u y) x = 0 := gradient_eq_zero_of_eventuallyEq_zero hev_χu
        have hgχ0 : ∇ χ x = 0 := gradient_eq_zero_of_eventuallyEq_zero hevχ
        have hΔχ0 : Δ χ x = 0 :=
          image_eq_zero_of_notMem_tsupport fun ht ↦ hxχ (TauCeti.tsupport_laplacian_subset χ ht)
        simp [hg_χu0, hgχ0, hΔχ0, hψ0, hdiv0]
  have hdiv_ibp' : ∫ x, TestFunction.divergenceCLM Φ x * u x =
      -∫ x, (η : _ → ℝ) x * ⟪∇ χ x, ∇ u x⟫_ℝ := by
    simpa only [Φ, TestFunction.coe_mk, smul_eq_mul, innerSL_apply_apply, inner_smul_right,
      real_inner_comm (∇ u _)] using hdiv_ibp
  have hint_sub1 : Integrable
      (fun x ↦ ⟪∇ (ψ : _ → ℝ) x, ∇ u x⟫_ℝ - (η : _ → ℝ) x * ⟪∇ χ x, ∇ u x⟫_ℝ) volume :=
    hint_ψu.sub hint_Φu
  have hint_add1 : Integrable
      (fun x ↦ (⟪∇ (ψ : _ → ℝ) x, ∇ u x⟫_ℝ - (η : _ → ℝ) x * ⟪∇ χ x, ∇ u x⟫_ℝ) +
        TestFunction.divergenceCLM Φ x * u x) volume :=
    hint_sub1.add hint_div
  have hlhs_calc : ∫ x, ⟪∇ (η : _ → ℝ) x, ∇ (fun y ↦ χ y * u y) x⟫_ℝ =
      (∫ x, χ x * (η : _ → ℝ) x * g x) - 2 * (∫ x, (η : _ → ℝ) x * ⟪∇ χ x, ∇ u x⟫_ℝ) -
        ∫ x, (η : _ → ℝ) x * Δ χ x * u x := by
    simp_rw [hpt_lhs]
    have h1 := integral_sub hint_add1 hint_lap
    have h2 := integral_add hint_sub1 hint_div
    have h3 := integral_sub hint_ψu hint_Φu
    have hψ_rhs : ∫ x, (ψ : EuclideanSpace ℝ (Fin N) → ℝ) x * g x =
        ∫ x, χ x * (η : EuclideanSpace ℝ (Fin N) → ℝ) x * g x := rfl
    rw [h1, h2, h3, htest ψ, hψ_rhs, hdiv_ibp']
    ring
  have hrhs_eq : ∀ x, (η : _ → ℝ) x *
      Set.indicator (U : Set _)
        (fun y ↦ χ y * g y - 2 * ⟪∇ χ y, ∇ u y⟫_ℝ - Δ χ y * u y) x =
      ((χ x * (η : _ → ℝ) x * g x) - 2 * ((η : _ → ℝ) x * ⟪∇ χ x, ∇ u x⟫_ℝ)) -
        ((η : _ → ℝ) x * Δ χ x * u x) := fun x ↦ by
    by_cases hxU : x ∈ (U : Set _)
    · rw [Set.indicator_of_mem hxU]; ring
    · rw [Set.indicator_of_notMem hxU, mul_zero]
      by_cases hxΩ : x ∈ (Ω : Set _)
      · have hxχ : x ∉ tsupport χ := fun ht ↦ hxU (hsupp ⟨hxΩ, ht⟩)
        have hevχ : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxχ
        have hχ0 : χ x = 0 := hevχ.eq_of_nhds
        have hgχ0 : ∇ χ x = 0 := gradient_eq_zero_of_eventuallyEq_zero hevχ
        have hΔχ0 : Δ χ x = 0 :=
          image_eq_zero_of_notMem_tsupport fun ht ↦ hxχ (TauCeti.tsupport_laplacian_subset χ ht)
        simp [hχ0, hgχ0, hΔχ0]
      · simp [η.zero_on_compl hxΩ]
  have hint_sub2 : Integrable
      (fun x ↦ χ x * (η : _ → ℝ) x * g x - 2 * ((η : _ → ℝ) x * ⟪∇ χ x, ∇ u x⟫_ℝ)) volume :=
    hint_ψg.sub (hint_Φu.const_mul 2)
  simp_rw [hrhs_eq]
  have h4 := integral_sub hint_sub2 hint_lap
  have h5 := integral_sub hint_ψg (hint_Φu.const_mul 2)
  have h6 : ∫ x, (2 : ℝ) * ((η : EuclideanSpace ℝ (Fin N) → ℝ) x * ⟪∇ χ x, ∇ u x⟫_ℝ) =
      2 * ∫ x, (η : EuclideanSpace ℝ (Fin N) → ℝ) x * ⟪∇ χ x, ∇ u x⟫_ℝ :=
    integral_const_mul (2 : ℝ)
      (fun x ↦ (η : EuclideanSpace ℝ (Fin N) → ℝ) x * ⟪∇ χ x, ∇ u x⟫_ℝ)
  rw [h4, h5, h6, hlhs_calc]

end Papers.arxiv_2503_09818

