/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryo Ikehata, "Local energy decay for 2-D
   wave equations with variable coefficients", arXiv:2509.13640,
   https://arxiv.org/abs/2509.13640, DOI: https://doi.org/10.1016/j.jmaa.2026.130554. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_13640.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Wave.EuclideanWave
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Joint Non-Vacuity and Variable-Coefficient Witnesses (`arXiv:2509.13640`)

Explicit non-trivial witnesses demonstrating joint satisfiability of the standing Cauchy-problem
hypotheses and strict separation among the variable-coefficient classes `(K-2)`, `(K-4)`, and
`(K-5)`:

1. `Papers.arxiv_2509_13640.non_vacuity_joint_hypotheses`: a genuinely non-zero, compactly
   supported smooth classical Cauchy solution on `ℝ × ℝ²` for `K ≡ 1`, constructed by 3D-to-2D
   descent of `TauCeti.kirchhoffWaveOp`, with `u₀(0) = 1 ≠ 0` and strictly positive total energy.
2. `Papers.arxiv_2509_13640.decRadialK` and
   `Papers.arxiv_2509_13640.nonconstant_K2_witness`: a non-constant radially decreasing
   coefficient `K ∈ BC¹(ℝ²)` satisfying `(K-1)`, `(K-2)`, and `(K-3)`.
3. `Papers.arxiv_2509_13640.remark42K` and `Papers.arxiv_2509_13640.remark4_2_K4_witness`:
   the smooth Remark 4.2 coefficient satisfying `K(x) = (1 + ‖x‖²)^(γ₀ / 2)` on `‖x‖ ≤ r₀ / 2`,
   `BC¹`, `(K-1)`, `(K-3)`, and `(K-4)` for any `γ₀ ∈ (0, 1)` and `r₀ > 0`, while violating
   `(K-2)`.
4. `Papers.arxiv_2509_13640.lipPerturbK` and
   `Papers.arxiv_2509_13640.nonconstant_K5_witness`: a non-constant `(K-5)` Lipschitz
   perturbation satisfying `BC¹`, `(K-1)`, `(K-3)`, and `η₀ < 1`.

## Source correspondence

`2025-local_decay.tex`, Section 1 (`(I-1)`, `(K-1)`–`(K-3)`),
Remark 4.2 (`2025-local_decay.tex:496-505`), and Section 5 (`(K-5)`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_13640

open InnerProductSpace Laplacian MeasureTheory Metric Set VariableWave
open scoped ContDiff Gradient RealInnerProductSpace

section JointNonVacuity

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

private def proj2LM : E3 →ₗ[ℝ] E2 where
  toFun x := WithLp.toLp 2 (fun i : Fin 2 ↦ x i.castSucc)
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp

private def proj2 : E3 →L[ℝ] E2 :=
  proj2LM.toContinuousLinearMap

private def embed3LM : E2 →ₗ[ℝ] E3 where
  toFun x := WithLp.toLp 2 (fun i : Fin 3 ↦ if h : i.val < 2 then x ⟨i.val, h⟩ else 0)
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp

private def embed3 : E2 →L[ℝ] E3 :=
  embed3LM.toContinuousLinearMap

private lemma proj2_apply (x : E3) (i : Fin 2) :
    proj2 x i = x i.castSucc :=
  rfl

private lemma proj2_embed3 (x : E2) :
    proj2 (embed3 x) = x := by
  ext i
  fin_cases i <;> rfl

private lemma proj2_add_smul_e2 (y : E3) (z : ℝ) :
    proj2 (y + z • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = proj2 y := by
  ext i
  fin_cases i <;> simp [proj2_apply]

private lemma eq_embed3_proj2_add_e2 (y : E3) :
    y = embed3 (proj2 y) + (y 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [embed3, embed3LM, proj2_apply]

private lemma proj2_basisFun_zero :
    proj2 (EuclideanSpace.basisFun (Fin 3) ℝ 0) = EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
  ext i
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply, proj2_apply]

private lemma proj2_basisFun_one :
    proj2 (EuclideanSpace.basisFun (Fin 3) ℝ 1) = EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
  ext i
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply, proj2_apply]

private lemma proj2_basisFun_two :
    proj2 (EuclideanSpace.basisFun (Fin 3) ℝ 2) = 0 := by
  ext i
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply, proj2_apply]

private def witnessWave (u₀ : E2 → ℝ) (t : ℝ) (x : E2) : ℝ :=
  TauCeti.kirchhoffWaveOp (u₀ ∘ proj2) 0 0 t (embed3 x)

private lemma witnessWave_def (u₀ : E2 → ℝ) (t : ℝ) (x : E2) :
    witnessWave u₀ t x = TauCeti.kirchhoffWaveOp (u₀ ∘ proj2) 0 0 t (embed3 x) :=
  rfl

private lemma kirchhoff_proj2_add_e2 (u₀ : E2 → ℝ) (t : ℝ) (y : E3) (z : ℝ) :
    TauCeti.kirchhoffWaveOp (u₀ ∘ proj2) 0 0 t
        (y + z • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) =
      TauCeti.kirchhoffWaveOp (u₀ ∘ proj2) 0 0 t y := by
  have hmean : ∀ r : ℝ,
      TauCeti.sphericalMean (u₀ ∘ proj2) r
          (y + z • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) =
        TauCeti.sphericalMean (u₀ ∘ proj2) r y := fun r ↦ by
    rw [TauCeti.sphericalMean_def, TauCeti.sphericalMean_def]
    congr 1
    ext θ
    simp only [Function.comp_apply]
    congr 1
    rw [add_right_comm, proj2_add_smul_e2]
  simp only [TauCeti.kirchhoffWaveOp_def, TauCeti.sphericalMean_zero, smul_zero, add_zero]
  congr 1
  ext s
  rw [hmean (s - 0)]

private lemma kirchhoff_proj2_eq_witnessWave (u₀ : E2 → ℝ) (t : ℝ) (y : E3) :
    TauCeti.kirchhoffWaveOp (u₀ ∘ proj2) 0 0 t y = witnessWave u₀ t (proj2 y) := by
  conv_lhs => rw [eq_embed3_proj2_add_e2 y]
  rw [kirchhoff_proj2_add_e2, witnessWave_def]

private lemma laplacian_comp_proj2 {v : E2 → ℝ} (hv : ContDiff ℝ 2 v) (x : E2) :
    Δ (v ∘ proj2) (embed3 x) = Δ v x := by
  have hcd3 : ContDiff ℝ 2 (v ∘ proj2) := hv.comp proj2.contDiff
  have hdiff3 : DifferentiableAt ℝ (fderiv ℝ (v ∘ proj2)) (embed3 x) :=
    (hcd3.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero (embed3 x)
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ v) x :=
    (hv.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x
  have hfd_fun : ∀ w : E3,
      fderiv ℝ (fun y ↦ fderiv ℝ (v ∘ proj2) y w) (embed3 x) w =
        fderiv ℝ (fun z ↦ fderiv ℝ v z (proj2 w)) x (proj2 w) := fun w ↦ by
    have h1 : (fun y : E3 ↦ fderiv ℝ (v ∘ proj2) y w) =
        (fun z : E2 ↦ fderiv ℝ v z (proj2 w)) ∘ proj2 := by
      ext y
      have hv_diff : DifferentiableAt ℝ v (proj2 y) :=
        hv.differentiable (by norm_num) (proj2 y)
      rw [Function.comp_apply, (hv_diff.hasFDerivAt.comp y proj2.hasFDerivAt).fderiv,
        ContinuousLinearMap.comp_apply]
    rw [h1]
    have h_inner_diff : DifferentiableAt ℝ (fun z : E2 ↦ fderiv ℝ v z (proj2 w))
        (proj2 (embed3 x)) := by
      rw [proj2_embed3]
      exact hdiff2.clm_apply (differentiableAt_const (proj2 w))
    have hcomp := (h_inner_diff.hasFDerivAt.comp (embed3 x) proj2.hasFDerivAt).fderiv
    rw [proj2_embed3] at hcomp
    rw [hcomp, ContinuousLinearMap.comp_apply]
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ) hdiff3,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hdiff2,
    Fin.sum_univ_three, Fin.sum_univ_two]
  simp only [hfd_fun, proj2_basisFun_zero, proj2_basisFun_one, proj2_basisFun_two, map_zero]
  ring

private theorem witnessWave_isClassicalWaveCauchy {u₀ : E2 → ℝ} (hu₀ : ContDiff ℝ ∞ u₀) :
    IsClassicalWaveCauchy (fun _ : E2 ↦ (1 : ℝ)) u₀ 0 (witnessWave u₀) := by
  have hu₀3 : ContDiff ℝ (3 : ℕ∞) (u₀ ∘ proj2) :=
    (hu₀.of_le (WithTop.coe_le_coe.mpr le_top)).comp proj2.contDiff
  have hcd3 : ContDiff ℝ (2 : ℕ∞)
      (fun p : ℝ × E3 ↦ TauCeti.kirchhoffWaveOp (u₀ ∘ proj2) 0 0 p.1 p.2) :=
    TauCeti.contDiff_kirchhoffWaveOp (k := 2) hu₀3 contDiff_const 0
  have hcd2 : ContDiff ℝ 2 (Function.uncurry (witnessWave u₀)) := by
    have heq : Function.uncurry (witnessWave u₀) =
        fun p : ℝ × E2 ↦ TauCeti.kirchhoffWaveOp (u₀ ∘ proj2) 0 0 p.1 (embed3 p.2) := by
      ext ⟨t, x⟩
      exact witnessWave_def u₀ t x
    rw [heq]
    exact hcd3.comp (contDiff_fst.prodMk (embed3.contDiff.comp contDiff_snd))
  refine ⟨⟨hcd2, fun t _ x ↦ ?_⟩, ?_, ?_⟩
  · have hweq := TauCeti.kirchhoffWaveOp_waveEq (by simp : Module.finrank ℝ E3 = 3)
      hu₀3 (contDiff_const : ContDiff ℝ 2 (0 : E3 → ℝ)) 0 t (embed3 x)
    have hslice_cd : ContDiff ℝ 2 (witnessWave u₀ t) := contDiff_slice hcd2 t
    have hlap_eq : Δ (fun y ↦ TauCeti.kirchhoffWaveOp (u₀ ∘ proj2) 0 0 t y) (embed3 x) =
        Δ (witnessWave u₀ t) x := by
      have hfun : (fun y : E3 ↦ TauCeti.kirchhoffWaveOp (u₀ ∘ proj2) 0 0 t y) =
          witnessWave u₀ t ∘ proj2 :=
        funext fun y ↦ kirchhoff_proj2_eq_witnessWave u₀ t y
      rw [hfun]
      exact laplacian_comp_proj2 hslice_cd x
    have hdiv_eq : divWaveOp (fun _ : E2 ↦ (1 : ℝ)) (witnessWave u₀ t) x =
        Δ (witnessWave u₀ t) x := by
      have hgrad1 : ∇ (fun _ : E2 ↦ (1 : ℝ)) x = 0 := by simp [gradient]
      rw [divWaveOp_eq_inner_add_mul_laplacian_of_contDiff contDiff_const hslice_cd x,
        hgrad1, inner_zero_left, zero_add, one_mul]
    have htt_eq : timeDeriv (timeDeriv (witnessWave u₀)) t x =
        deriv (deriv (fun s ↦ TauCeti.kirchhoffWaveOp (u₀ ∘ proj2) 0 0 s (embed3 x))) t := by
      simp only [timeDeriv_def, witnessWave_def]
    rw [htt_eq, hdiv_eq, ← hlap_eq]
    exact hweq
  · ext x
    rw [witnessWave_def,
      TauCeti.kirchhoffWaveOp_self (hu₀3.of_le (by norm_num)) 0 0 (embed3 x)]
    simp [proj2_embed3]
  · ext x
    rw [timeDeriv_def]
    simp_rw [witnessWave_def]
    exact TauCeti.deriv_kirchhoffWaveOp_self (hu₀3.of_le (by norm_num))
      (contDiff_const : ContDiff ℝ 1 (0 : E3 → ℝ)) 0 (embed3 x)

/-- Joint non-vacuity witness for the 2-D wave Cauchy problem: for `K ≡ 1`, a smooth compactly
supported bump initial position `u₀` with `u₀(0) = 1`, and `u₁ ≡ 0`, the 3D-to-2D descended
Kirchhoff solution `witnessWave u₀` jointly satisfies `BC¹`, `(K-1)`–`(K-5)`, `(I-1)`, the
classical Cauchy PDE, `r₀ < R`, `u₀(0) ≠ 0`, and strictly positive initial total energy. -/
theorem non_vacuity_joint_hypotheses :
    ∃ (K u₀ u₁ : E2 → ℝ) (u : ℝ → E2 → ℝ) (k_m k₀ r₀ L R : ℝ),
      IsBC1 K ∧ HasK1 K k_m ∧ HasK2 K ∧ HasK3 K k₀ r₀ ∧ HasK4 K 0 ∧ HasK5 K k_m r₀ ∧
        HasInitialData L u₀ u₁ ∧ IsClassicalWaveCauchy K u₀ u₁ u ∧ r₀ < R ∧
        u₀ 0 ≠ 0 ∧ 0 < totalEnergy K u 0 := by
  let b : ContDiffBump (0 : E2) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let u₀ : E2 → ℝ := b
  let K : E2 → ℝ := fun _ ↦ 1
  let u : ℝ → E2 → ℝ := witnessWave u₀
  have hu₀_cd : ContDiff ℝ ∞ u₀ := b.contDiff
  have hbc : IsBC1 K := isBC1_const 1
  have hK1 : HasK1 K 1 := hasK1_const one_pos
  have hK2 : HasK2 K := hasK2_const 1
  have hK3 : HasK3 K 1 1 := hasK3_const 1 one_pos
  have hK4 : HasK4 K 0 := hasK4_of_hasK2 hK2
  have hK5 : HasK5 K 1 1 := by
    rw [hasK5_iff]
    have hbd : BddAbove (Set.range fun x : E2 ↦ ‖∇ K x‖) := ((isBC1_iff K).mp hbc).2.2
    have hgl : gradLinfNorm K = 0 := by
      rw [gradLinfNorm_def]
      simp [K, gradient]
    have heta : eta0 K 1 1 = 0 := by
      rw [eta0_def, hgl]
      norm_num
    exact ⟨hbd, heta ▸ le_rfl, heta ▸ one_pos⟩
  have hinit : HasInitialData 1 u₀ 0 := by
    rw [hasInitialData_iff]
    refine ⟨one_pos, hu₀_cd, contDiff_const, ?_, by simp⟩
    rw [b.support_eq]
    exact Metric.ball_subset_closedBall
  have hcauchy : IsClassicalWaveCauchy K u₀ 0 u := witnessWave_isClassicalWaveCauchy hu₀_cd
  have hu0_at_0 : u₀ 0 = 1 :=
    b.one_of_mem_closedBall (mem_closedBall_self (by norm_num))
  have henergy_pos : 0 < totalEnergy K u 0 := by
    let e₀ : E2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let g : ℝ → ℝ := fun s ↦ u₀ (s • e₀)
    have hg_cd : ContDiff ℝ 1 g :=
      (hu₀_cd.of_le (by norm_num)).comp (contDiff_id.smul contDiff_const)
    have hderiv_g : ∀ s : ℝ, HasDerivAt g (⟪∇ u₀ (s • e₀), e₀⟫_ℝ) s := fun s ↦ by
      have hfd := (hu₀_cd.differentiable (by simp) (s • e₀)).hasFDerivAt
      have hcurve := hfd.comp_hasDerivAt s ((hasDerivAt_id' s).smul_const e₀)
      simpa only [g, Function.comp_def, one_smul, inner_gradient_left] using hcurve
    have hg0 : g 0 = 1 := by
      dsimp only [g]
      rw [zero_smul]
      exact hu0_at_0
    have hg1 : g 1 = 0 := by
      dsimp only [g]
      rw [one_smul]
      apply b.zero_of_le_dist
      rw [dist_zero_right]
      have hnorm : ‖e₀‖ = 1 := by simp [e₀]
      rw [hnorm]
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun s ↦ ⟪∇ u₀ (s • e₀), e₀⟫_ℝ)
      zero_lt_one hg_cd.continuous.continuousOn (fun s _ ↦ hderiv_g s)
    have hgrad_ne : ∇ u₀ (c • e₀) ≠ 0 := by
      intro hzero
      rw [hzero, inner_zero_left, hg0, hg1] at hc
      norm_num at hc
    have hdens_pos : 0 < energyDensity K (u 0) (timeDeriv u 0) (c • e₀) := by
      rw [energyDensity_def, hcauchy.initial_pos, hcauchy.initial_vel]
      have hnorm_pos : 0 < ‖∇ u₀ (c • e₀)‖ := norm_pos_iff.mpr hgrad_ne
      dsimp only [K]
      positivity
    have hint : Integrable (fun x ↦ energyDensity K (u 0) (timeDeriv u 0) x) :=
      integrable_energyDensity hbc hK1 hinit hcauchy le_rfl
    have hcont : Continuous (fun x ↦ energyDensity K (u 0) (timeDeriv u 0) x) := by
      have heq : (fun x ↦ energyDensity K (u 0) (timeDeriv u 0) x) =
          fun x ↦ (1 / 2 : ℝ) * (0 ^ 2 + 1 * ‖∇ u₀ x‖ ^ 2) := by
        ext x
        rw [energyDensity_def, hcauchy.initial_pos, hcauchy.initial_vel]
        simp [K]
      rw [heq]
      have hgrad_cont : Continuous (fun x ↦ ∇ u₀ x) := hu₀_cd.continuous_gradient (by simp)
      exact continuous_const.mul
        (continuous_const.add (continuous_const.mul (hgrad_cont.norm.pow 2)))
    have hsupp_pos : 0 < volume (Function.support
        (fun x ↦ energyDensity K (u 0) (timeDeriv u 0) x)) :=
      hcont.isOpen_support.measure_pos volume
        ⟨c • e₀, Function.mem_support.mpr hdens_pos.ne'⟩
    rw [totalEnergy_def]
    exact (MeasureTheory.integral_pos_iff_support_of_nonneg
      (fun x ↦ energyDensity_nonneg (hK1.nonneg x)) hint).mpr hsupp_pos
  exact ⟨K, u₀, 0, u, 1, 1, 1, 1, 2, hbc, hK1, hK2, hK3, hK4, hK5, hinit, hcauchy,
    by norm_num, by rw [hu0_at_0]; norm_num, henergy_pos⟩

end JointNonVacuity

section CoefficientWitnesses

private lemma hasGradientAt_norm_sq (x : E2) :
    HasGradientAt (fun y : E2 ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
  simpa only [sub_zero] using TauCeti.hasGradientAt_norm_sq_sub (0 : E2) x

private lemma hasGradientAt_radial {f : ℝ → ℝ} {f' : ℝ} {x : E2}
    (hf : HasDerivAt f f' (‖x‖ ^ 2)) :
    HasGradientAt (fun y : E2 ↦ f (‖y‖ ^ 2)) ((2 * f') • x) x := by
  have h : HasGradientAt (f ∘ fun y : E2 ↦ ‖y‖ ^ 2) (f' • ((2 : ℝ) • x)) x :=
    HasDerivAt.comp_hasGradientAt (g := fun y : E2 ↦ ‖y‖ ^ 2) hf (hasGradientAt_norm_sq x)
  rwa [Function.comp_def, smul_smul, mul_comm f' 2] at h

private lemma contDiff_norm_sq_e2 :
    ContDiff ℝ ∞ (fun y : E2 ↦ ‖y‖ ^ 2) := by
  have heq : (fun y : E2 ↦ ‖y‖ ^ 2) = fun y : E2 ↦ ⟪y, y⟫_ℝ :=
    funext fun y ↦ (real_inner_self_eq_norm_sq y).symm
  rw [heq]
  exact contDiff_id.inner ℝ contDiff_id

private lemma norm_two_smul_e0 :
    ‖(2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 2 := by
  have hsingle : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : E2)‖ = 1 := by simp
  rw [norm_smul, hsingle, mul_one, Real.norm_of_nonneg (by norm_num)]

/-- Radially decreasing smooth coefficient `K_dec(x) = 2 - smoothTransition(‖x‖²)`. -/
def decRadialK (x : E2) : ℝ :=
  2 - Real.smoothTransition (‖x‖ ^ 2)

theorem decRadialK_def (x : E2) :
    decRadialK x = 2 - Real.smoothTransition (‖x‖ ^ 2) := by
  rw [decRadialK]

/-- Non-constant radial witness for `(K-1)`, `(K-2)`, `(K-3)`, and `BC¹`. -/
theorem nonconstant_K2_witness :
    IsBC1 decRadialK ∧ HasK1 decRadialK 1 ∧ HasK2 decRadialK ∧ HasK3 decRadialK 1 1 ∧
      decRadialK 0 ≠ decRadialK ((2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  have hcd : ContDiff ℝ 1 decRadialK := by
    have heq : decRadialK = fun x ↦ 2 - Real.smoothTransition (‖x‖ ^ 2) :=
      funext decRadialK_def
    rw [heq]
    exact contDiff_const.sub
      ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).comp
        (contDiff_norm_sq_e2.of_le (by norm_num)))
  have hK3 : HasK3 decRadialK 1 1 := by
    rw [hasK3_iff]
    refine ⟨one_pos, fun x hx ↦ ?_⟩
    have hsq : 1 ≤ ‖x‖ ^ 2 := by nlinarith
    rw [decRadialK_def, Real.smoothTransition.one_of_one_le hsq]
    norm_num
  have hbc : IsBC1 decRadialK := isBC1_of_contDiff_hasK3 hcd hK3
  have hK1 : HasK1 decRadialK 1 := by
    rw [hasK1_iff]
    refine ⟨one_pos, fun x ↦ ?_⟩
    rw [decRadialK_def]
    linarith [Real.smoothTransition.le_one (‖x‖ ^ 2)]
  have hK2 : HasK2 decRadialK := by
    rw [hasK2_iff]
    intro x
    have hderiv_st : HasDerivAt (fun t : ℝ ↦ 2 - Real.smoothTransition t)
        (-deriv Real.smoothTransition (‖x‖ ^ 2)) (‖x‖ ^ 2) :=
      (((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable one_ne_zero
        (‖x‖ ^ 2)).hasDerivAt.neg.add_const (2 : ℝ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t ↦ by simp [sub_eq_add_neg, add_comm])
    have hgrad_dec : HasGradientAt decRadialK
        ((2 * -deriv Real.smoothTransition (‖x‖ ^ 2)) • x) x := by
      have heq : decRadialK = fun y : E2 ↦ 2 - Real.smoothTransition (‖y‖ ^ 2) :=
        funext decRadialK_def
      rw [heq]
      exact hasGradientAt_radial hderiv_st
    rw [hgrad_dec.gradient, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hd_nn : 0 ≤ deriv Real.smoothTransition (‖x‖ ^ 2) :=
      Real.smoothTransition.monotone.deriv_nonneg
    nlinarith [sq_nonneg ‖x‖]
  have hneq :
      decRadialK 0 ≠ decRadialK ((2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
    have h0 : decRadialK 0 = 2 := by
      rw [decRadialK_def]
      simp
    have h2 : decRadialK ((2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 1 :=
      ((hasK3_iff _ _ _).mp hK3).2 _ (by rw [norm_two_smul_e0]; norm_num)
    rw [h0, h2]
    norm_num
  exact ⟨hbc, hK1, hK2, hK3, hneq⟩

/-- Smooth cutoff `ψ₀(s) = 1 - smoothTransition((s - 1/4) / (3/4))` for Remark 4.2. -/
def remark42Psi (s : ℝ) : ℝ :=
  1 - Real.smoothTransition ((s - 1 / 4) / (3 / 4))

theorem remark42Psi_def (s : ℝ) :
    remark42Psi s = 1 - Real.smoothTransition ((s - 1 / 4) / (3 / 4)) := by
  rw [remark42Psi]

/-- Primitive `Φ(s) = ∫₀ˢ ψ₀(v) dv` for the smooth Remark 4.2 construction. -/
def remark42Phi (s : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..s, remark42Psi v

theorem remark42Phi_def (s : ℝ) :
    remark42Phi s = ∫ v in (0 : ℝ)..s, remark42Psi v := by
  rw [remark42Phi]

/-- Smooth Remark 4.2 variable bulk modulus `K(x) = (1 + r₀² Φ(‖x‖² / r₀²))^(γ₀ / 2)`. -/
def remark42K (γ₀ r₀ : ℝ) (x : E2) : ℝ :=
  (1 + r₀ ^ 2 * remark42Phi (‖x‖ ^ 2 / r₀ ^ 2)) ^ (γ₀ / 2)

theorem remark42K_def (γ₀ r₀ : ℝ) (x : E2) :
    remark42K γ₀ r₀ x = (1 + r₀ ^ 2 * remark42Phi (‖x‖ ^ 2 / r₀ ^ 2)) ^ (γ₀ / 2) := by
  rw [remark42K]

private lemma remark42Psi_contDiff : ContDiff ℝ ∞ remark42Psi := by
  have heq : remark42Psi = fun s ↦ 1 - Real.smoothTransition ((s - 1 / 4) / (3 / 4)) :=
    funext remark42Psi_def
  rw [heq]
  exact contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))

private lemma remark42Psi_nonneg (s : ℝ) : 0 ≤ remark42Psi s := by
  rw [remark42Psi_def]
  linarith [Real.smoothTransition.le_one ((s - 1 / 4) / (3 / 4))]

private lemma remark42Psi_antitone : Antitone remark42Psi := by
  intro a b hab
  rw [remark42Psi_def, remark42Psi_def]
  have harg : (a - 1 / 4) / (3 / 4) ≤ (b - 1 / 4) / (3 / 4) := by linarith
  exact sub_le_sub_left (Real.smoothTransition.monotone harg) 1

private lemma remark42Psi_eq_one_of_le {s : ℝ} (hs : s ≤ 1 / 4) : remark42Psi s = 1 := by
  rw [remark42Psi_def, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

private lemma remark42Psi_eq_zero_of_one_le {s : ℝ} (hs : 1 ≤ s) : remark42Psi s = 0 := by
  rw [remark42Psi_def, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

private lemma remark42Phi_hasDerivAt (s : ℝ) :
    HasDerivAt remark42Phi (remark42Psi s) s := by
  have heq : remark42Phi = fun u ↦ ∫ v in (0 : ℝ)..u, remark42Psi v :=
    funext remark42Phi_def
  rw [heq]
  exact intervalIntegral.integral_hasDerivAt_right
    (remark42Psi_contDiff.continuous.intervalIntegrable 0 s)
    (remark42Psi_contDiff.continuous.stronglyMeasurableAtFilter _ _)
    remark42Psi_contDiff.continuous.continuousAt

private lemma remark42Phi_contDiff_one : ContDiff ℝ 1 remark42Phi := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (remark42Phi_hasDerivAt s).differentiableAt, ?_⟩
  have hderiv : deriv remark42Phi = remark42Psi :=
    funext fun s ↦ (remark42Phi_hasDerivAt s).deriv
  rw [hderiv]
  exact remark42Psi_contDiff.continuous

private lemma remark42Phi_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ remark42Phi s := by
  rw [remark42Phi_def]
  exact intervalIntegral.integral_nonneg hs fun v _ ↦ remark42Psi_nonneg v

private lemma remark42Phi_eq_self_of_mem {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 4) :
    remark42Phi s = s := by
  rw [remark42Phi_def]
  have hcongr : EqOn remark42Psi (fun _ ↦ (1 : ℝ)) (uIcc 0 s) := fun v hv ↦ by
    rw [uIcc_of_le hs0] at hv
    exact remark42Psi_eq_one_of_le (hv.2.trans hs1)
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma remark42Phi_eq_one_of_one_le {s : ℝ} (hs : 1 ≤ s) :
    remark42Phi s = remark42Phi 1 := by
  rw [remark42Phi_def, remark42Phi_def]
  have hint1 : IntervalIntegrable remark42Psi volume 0 1 :=
    remark42Psi_contDiff.continuous.intervalIntegrable 0 1
  have hint2 : IntervalIntegrable remark42Psi volume 1 s :=
    remark42Psi_contDiff.continuous.intervalIntegrable 1 s
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hcongr : EqOn remark42Psi (fun _ ↦ (0 : ℝ)) (uIcc 1 s) := fun v hv ↦ by
    rw [uIcc_of_le hs] at hv
    exact remark42Psi_eq_zero_of_one_le hv.1
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero, add_zero]

private lemma mul_remark42Psi_le_remark42Phi {u : ℝ} (hu : 0 ≤ u) :
    u * remark42Psi u ≤ remark42Phi u := by
  rw [remark42Phi_def]
  have hmono : ∫ _ in (0 : ℝ)..u, remark42Psi u ≤ ∫ v in (0 : ℝ)..u, remark42Psi v := by
    refine intervalIntegral.integral_mono_on hu intervalIntegrable_const
      (remark42Psi_contDiff.continuous.intervalIntegrable 0 u) ?_
    intro v hv
    exact remark42Psi_antitone hv.2
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
  exact hmono

/-- **Remark 4.2 strict separation witness (`2025-local_decay.tex:496-505`)**: for any
`γ₀ ∈ (0, 1)` and `r₀ > 0`, `remark42K γ₀ r₀` equals `(1 + ‖x‖²)^(γ₀ / 2)` on `‖x‖ ≤ r₀ / 2`,
satisfies `BC¹`, `(K-1)`, `(K-3)`, and `(K-4)` with exponent `γ₀`, yet fails `(K-2)`. -/
theorem remark4_2_K4_witness {γ₀ r₀ : ℝ} (hγ0 : 0 < γ₀) (hγ1 : γ₀ < 1) (hr₀ : 0 < r₀) :
    (∀ x : E2, ‖x‖ ≤ r₀ / 2 → remark42K γ₀ r₀ x = (1 + ‖x‖ ^ 2) ^ (γ₀ / 2)) ∧
      IsBC1 (remark42K γ₀ r₀) ∧
      HasK1 (remark42K γ₀ r₀) 1 ∧
      HasK3 (remark42K γ₀ r₀) ((1 + r₀ ^ 2 * remark42Phi 1) ^ (γ₀ / 2)) r₀ ∧
      HasK4 (remark42K γ₀ r₀) γ₀ ∧
      ¬ HasK2 (remark42K γ₀ r₀) := by
  let base : E2 → ℝ := fun x ↦ 1 + r₀ ^ 2 * remark42Phi (‖x‖ ^ 2 / r₀ ^ 2)
  have hr2_pos : 0 < r₀ ^ 2 := sq_pos_of_pos hr₀
  have hbase_ge_one : ∀ x : E2, 1 ≤ base x := fun x ↦ by
    dsimp only [base]
    have hu : 0 ≤ ‖x‖ ^ 2 / r₀ ^ 2 := div_nonneg (sq_nonneg _) hr2_pos.le
    linarith [mul_nonneg hr2_pos.le (remark42Phi_nonneg hu)]
  have hbase_pos : ∀ x : E2, 0 < base x := fun x ↦ lt_of_lt_of_le one_pos (hbase_ge_one x)
  have hmatch : ∀ x : E2, ‖x‖ ≤ r₀ / 2 →
      remark42K γ₀ r₀ x = (1 + ‖x‖ ^ 2) ^ (γ₀ / 2) := by
    intro x hx
    have hu0 : 0 ≤ ‖x‖ ^ 2 / r₀ ^ 2 := div_nonneg (sq_nonneg _) hr2_pos.le
    have hu1 : ‖x‖ ^ 2 / r₀ ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hr2_pos (by norm_num)]
      nlinarith [norm_nonneg x]
    rw [remark42K_def, remark42Phi_eq_self_of_mem hu0 hu1, mul_div_cancel₀ _ hr2_pos.ne']
  have hcd : ContDiff ℝ 1 (remark42K γ₀ r₀) := by
    have heq : remark42K γ₀ r₀ = fun x ↦ base x ^ (γ₀ / 2) := funext fun x ↦ remark42K_def γ₀ r₀ x
    rw [heq, contDiff_iff_contDiffAt]
    intro x
    have hbase_cd : ContDiffAt ℝ 1 base x :=
      (contDiffAt_const.add (contDiffAt_const.mul
        ((remark42Phi_contDiff_one.contDiffAt).comp x
          ((contDiff_norm_sq_e2.of_le (by norm_num)).contDiffAt.div_const (r₀ ^ 2)))))
    exact hbase_cd.rpow contDiffAt_const (hbase_pos x).ne'
  have hK3 : HasK3 (remark42K γ₀ r₀) ((1 + r₀ ^ 2 * remark42Phi 1) ^ (γ₀ / 2)) r₀ := by
    rw [hasK3_iff]
    refine ⟨hr₀, fun x hx ↦ ?_⟩
    have hu : 1 ≤ ‖x‖ ^ 2 / r₀ ^ 2 := by
      rw [one_le_div hr2_pos]
      nlinarith [sq_nonneg (‖x‖ - r₀)]
    rw [remark42K_def, remark42Phi_eq_one_of_one_le hu]
  have hbc : IsBC1 (remark42K γ₀ r₀) := isBC1_of_contDiff_hasK3 hcd hK3
  have hK1 : HasK1 (remark42K γ₀ r₀) 1 := by
    rw [hasK1_iff]
    refine ⟨one_pos, fun x ↦ ?_⟩
    rw [remark42K_def]
    exact Real.one_le_rpow (hbase_ge_one x) (by linarith)
  have hgrad_inner : ∀ x : E2, ⟪x, ∇ (remark42K γ₀ r₀) x⟫_ℝ =
      γ₀ * remark42K γ₀ r₀ x * (remark42Psi (‖x‖ ^ 2 / r₀ ^ 2) * ‖x‖ ^ 2) / base x := by
    intro x
    let radBase : ℝ → ℝ := fun t ↦ 1 + r₀ ^ 2 * remark42Phi (t / r₀ ^ 2)
    have h1 : HasDerivAt (fun t : ℝ ↦ t / r₀ ^ 2) (r₀ ^ 2)⁻¹ (‖x‖ ^ 2) := by
      simpa only [one_div] using (hasDerivAt_id' (‖x‖ ^ 2)).div_const (r₀ ^ 2)
    have h2 : HasDerivAt (fun t : ℝ ↦ remark42Phi (t / r₀ ^ 2))
        (remark42Psi (‖x‖ ^ 2 / r₀ ^ 2) * (r₀ ^ 2)⁻¹) (‖x‖ ^ 2) := by
      change HasDerivAt (remark42Phi ∘ fun t : ℝ ↦ t / r₀ ^ 2) _ _
      exact (remark42Phi_hasDerivAt (‖x‖ ^ 2 / r₀ ^ 2)).comp (‖x‖ ^ 2) h1
    have h3 : HasDerivAt radBase
        (r₀ ^ 2 * (remark42Psi (‖x‖ ^ 2 / r₀ ^ 2) * (r₀ ^ 2)⁻¹)) (‖x‖ ^ 2) := by
      have hmul := (h2.const_mul (r₀ ^ 2)).add_const (1 : ℝ)
      exact hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ add_comm _ _)
    have hrpow : HasDerivAt (fun t : ℝ ↦ radBase t ^ (γ₀ / 2))
        ((r₀ ^ 2 * (remark42Psi (‖x‖ ^ 2 / r₀ ^ 2) * (r₀ ^ 2)⁻¹)) * (γ₀ / 2) *
          radBase (‖x‖ ^ 2) ^ (γ₀ / 2 - 1)) (‖x‖ ^ 2) :=
      h3.rpow_const (Or.inl (hbase_pos x).ne')
    have h4 : HasGradientAt (remark42K γ₀ r₀)
        ((2 * ((r₀ ^ 2 * (remark42Psi (‖x‖ ^ 2 / r₀ ^ 2) * (r₀ ^ 2)⁻¹)) * (γ₀ / 2) *
          radBase (‖x‖ ^ 2) ^ (γ₀ / 2 - 1))) • x) x := by
      have heq : remark42K γ₀ r₀ = fun y : E2 ↦ radBase (‖y‖ ^ 2) ^ (γ₀ / 2) :=
        funext fun y ↦ remark42K_def γ₀ r₀ y
      rw [heq]
      exact hasGradientAt_radial hrpow
    rw [h4.gradient, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hrad_eq : radBase (‖x‖ ^ 2) = base x := rfl
    have hpow : radBase (‖x‖ ^ 2) ^ (γ₀ / 2 - 1) = remark42K γ₀ r₀ x / base x := by
      rw [hrad_eq, Real.rpow_sub (hbase_pos x), Real.rpow_one, remark42K_def]
    rw [hpow]
    have hbx_ne : base x ≠ 0 := (hbase_pos x).ne'
    have hr2_ne : r₀ ^ 2 ≠ 0 := hr2_pos.ne'
    field_simp
  have hK4 : HasK4 (remark42K γ₀ r₀) γ₀ := by
    rw [hasK4_iff]
    refine ⟨hγ0.le, hγ1, fun x ↦ ?_⟩
    rw [hgrad_inner x]
    set u : ℝ := ‖x‖ ^ 2 / r₀ ^ 2
    have hu : 0 ≤ u := div_nonneg (sq_nonneg _) hr2_pos.le
    have hle_phi : remark42Psi u * ‖x‖ ^ 2 ≤ r₀ ^ 2 * remark42Phi u := by
      have hx_eq : ‖x‖ ^ 2 = r₀ ^ 2 * u := by
        dsimp only [u]
        field_simp [hr2_pos.ne']
      rw [hx_eq, show remark42Psi u * (r₀ ^ 2 * u) = r₀ ^ 2 * (u * remark42Psi u) by ring]
      exact mul_le_mul_of_nonneg_left (mul_remark42Psi_le_remark42Phi hu) hr2_pos.le
    have hle_base : remark42Psi u * ‖x‖ ^ 2 ≤ base x := by
      dsimp only [base]
      linarith
    have hK_nn : 0 ≤ remark42K γ₀ r₀ x := (hK1.nonneg x)
    have hdiv_le : (remark42Psi u * ‖x‖ ^ 2) / base x ≤ 1 :=
      (div_le_one (hbase_pos x)).mpr hle_base
    rw [show γ₀ * remark42K γ₀ r₀ x * (remark42Psi u * ‖x‖ ^ 2) / base x =
        (γ₀ * remark42K γ₀ r₀ x) * ((remark42Psi u * ‖x‖ ^ 2) / base x) by ring]
    exact (mul_le_mul_of_nonneg_left hdiv_le (mul_nonneg hγ0.le hK_nn)).trans_eq (mul_one _)
  have hnotK2 : ¬ HasK2 (remark42K γ₀ r₀) := by
    intro hK2
    let x₀ : E2 := (r₀ / 4) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have hx₀_norm : ‖x₀‖ = r₀ / 4 := by
      have hsingle : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : E2)‖ = 1 := by simp
      rw [norm_smul, hsingle, mul_one, Real.norm_of_nonneg (by positivity)]
    have hx₀_sq : ‖x₀‖ ^ 2 = r₀ ^ 2 / 16 := by
      rw [hx₀_norm]
      ring
    have hu₀ : ‖x₀‖ ^ 2 / r₀ ^ 2 = 1 / 16 := by
      rw [hx₀_sq]
      field_simp [hr2_pos.ne']
    have hpsi_val : remark42Psi (‖x₀‖ ^ 2 / r₀ ^ 2) = 1 := by
      rw [hu₀]
      exact remark42Psi_eq_one_of_le (by norm_num)
    have hpos_inner : 0 < ⟪x₀, ∇ (remark42K γ₀ r₀) x₀⟫_ℝ := by
      rw [hgrad_inner x₀, hpsi_val, one_mul, hx₀_sq]
      have hK_pos : 0 < remark42K γ₀ r₀ x₀ :=
        lt_of_lt_of_le one_pos (((hasK1_iff _ _).mp hK1).2 x₀)
      have hbx : 0 < base x₀ := hbase_pos x₀
      positivity
    exact hpos_inner.not_ge ((hasK2_iff _).mp hK2 x₀)
  exact ⟨hmatch, hbc, hK1, hK3, hK4, hnotK2⟩

/-- Lipschitz perturbation `(K-5)` witness:
`K_lip(x) = 1 + ε * (1 - smoothTransition(‖x‖²))` with
`ε = (2 * (1 + ‖∇(1 - smoothTransition(‖·‖²))‖_∞))⁻¹`. -/
def lipPerturbK (x : E2) : ℝ :=
  1 + (2 * (1 + gradLinfNorm (fun y : E2 ↦ 1 - Real.smoothTransition (‖y‖ ^ 2))))⁻¹ *
    (1 - Real.smoothTransition (‖x‖ ^ 2))

theorem lipPerturbK_def (x : E2) :
    lipPerturbK x =
      1 + (2 * (1 + gradLinfNorm (fun y : E2 ↦ 1 - Real.smoothTransition (‖y‖ ^ 2))))⁻¹ *
        (1 - Real.smoothTransition (‖x‖ ^ 2)) := by
  rw [lipPerturbK]

/-- Non-constant `(K-5)` Lipschitz perturbation witness satisfying `BC¹`, `(K-1)`, `(K-3)`,
and `η₀ < 1`. -/
theorem nonconstant_K5_witness :
    IsBC1 lipPerturbK ∧ HasK1 lipPerturbK 1 ∧ HasK3 lipPerturbK 1 1 ∧
      HasK5 lipPerturbK 1 1 ∧
      lipPerturbK 0 ≠ lipPerturbK ((2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  let ψ : E2 → ℝ := fun y ↦ 1 - Real.smoothTransition (‖y‖ ^ 2)
  let G : ℝ := gradLinfNorm ψ
  let ε : ℝ := (2 * (1 + G))⁻¹
  have hψ_cd : ContDiff ℝ 1 ψ :=
    contDiff_const.sub ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).comp
      (contDiff_norm_sq_e2.of_le (by norm_num)))
  have hψ_K3 : HasK3 ψ 0 1 := by
    rw [hasK3_iff]
    refine ⟨one_pos, fun x hx ↦ ?_⟩
    have hsq : 1 ≤ ‖x‖ ^ 2 := by nlinarith
    dsimp only [ψ]
    rw [Real.smoothTransition.one_of_one_le hsq, sub_self]
  have hψ_bc : IsBC1 ψ := isBC1_of_contDiff_hasK3 hψ_cd hψ_K3
  have hψ_grad_bd : BddAbove (Set.range fun x : E2 ↦ ‖∇ ψ x‖) := ((isBC1_iff ψ).mp hψ_bc).2.2
  have hG_nn : 0 ≤ G := gradLinfNorm_nonneg hψ_grad_bd
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    positivity
  have hlip_eq : lipPerturbK = fun x ↦ 1 + ε * ψ x := funext fun x ↦ lipPerturbK_def x
  have hcd : ContDiff ℝ 1 lipPerturbK := by
    rw [hlip_eq]
    exact contDiff_const.add (contDiff_const.mul hψ_cd)
  have hK3 : HasK3 lipPerturbK 1 1 := by
    rw [hasK3_iff]
    refine ⟨one_pos, fun x hx ↦ ?_⟩
    rw [lipPerturbK_def]
    have hψ0 : ψ x = 0 := ((hasK3_iff _ _ _).mp hψ_K3).2 x hx
    dsimp only [ψ] at hψ0
    rw [hψ0, mul_zero, add_zero]
  have hbc : IsBC1 lipPerturbK := isBC1_of_contDiff_hasK3 hcd hK3
  have hlip_grad_bd : BddAbove (Set.range fun x : E2 ↦ ‖∇ lipPerturbK x‖) :=
    ((isBC1_iff lipPerturbK).mp hbc).2.2
  have hK1 : HasK1 lipPerturbK 1 := by
    rw [hasK1_iff]
    refine ⟨one_pos, fun x ↦ ?_⟩
    rw [lipPerturbK_def]
    have hψ_nn : 0 ≤ 1 - Real.smoothTransition (‖x‖ ^ 2) :=
      sub_nonneg.mpr (Real.smoothTransition.le_one _)
    linarith [mul_nonneg hε_pos.le hψ_nn]
  have hgrad_eq : ∀ x : E2, ∇ lipPerturbK x = ε • ∇ ψ x := fun x ↦ by
    have heq : lipPerturbK = (fun _ : E2 ↦ (1 : ℝ)) + ε • ψ := funext fun y ↦ by
      rw [lipPerturbK_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hgrad1 : ∇ (fun _ : E2 ↦ (1 : ℝ)) x = 0 := by simp [gradient]
    rw [heq, TauCeti.gradient_add (differentiableAt_const (1 : ℝ))
      ((hψ_cd.differentiable one_ne_zero x).const_smul ε),
      hgrad1, zero_add, TauCeti.gradient_const_smul]
    simp
  have hK5 : HasK5 lipPerturbK 1 1 := by
    rw [hasK5_iff]
    have hgl_nn : 0 ≤ gradLinfNorm lipPerturbK := gradLinfNorm_nonneg hlip_grad_bd
    have hgl_lt : gradLinfNorm lipPerturbK < 1 := by
      have hbound : gradLinfNorm lipPerturbK ≤ ε * G := by
        rw [gradLinfNorm_def]
        refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨x, rfl⟩
        dsimp only
        rw [hgrad_eq x, norm_smul, Real.norm_of_nonneg hε_pos.le]
        exact mul_le_mul_of_nonneg_left (norm_grad_le_gradLinfNorm hψ_grad_bd x) hε_pos.le
      have hεG : ε * G < 1 := by
        dsimp only [ε]
        rw [inv_mul_eq_div, div_lt_one (by positivity)]
        linarith
      exact hbound.trans_lt hεG
    have heta_eq : eta0 lipPerturbK 1 1 = gradLinfNorm lipPerturbK := by
      rw [eta0_def]
      ring
    exact ⟨hlip_grad_bd, heta_eq ▸ hgl_nn, heta_eq ▸ hgl_lt⟩
  have hneq :
      lipPerturbK 0 ≠ lipPerturbK ((2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
    have h0 : lipPerturbK 0 = 1 + ε := by
      rw [lipPerturbK_def]
      simp [ε, G, ψ]
    have h2 : lipPerturbK ((2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 1 :=
      ((hasK3_iff _ _ _).mp hK3).2 _ (by rw [norm_two_smul_e0]; norm_num)
    rw [h0, h2]
    linarith
  exact ⟨hbc, hK1, hK3, hK5, hneq⟩

end CoefficientWitnesses

end Papers.arxiv_2509_13640

end
