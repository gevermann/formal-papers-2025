module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Ouattara Kouma, Gossrin Jean-Marc
   Bomisso, Bérenger Akon Kpata, Kidjégbo Augustin Touré, "Analysis of the weak formulation
   of a coupled nonlinear parabolic system modeling a heat exchanger", arXiv:2505.06623,
   https://arxiv.org/abs/2505.06623. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06623.ParabolicRegularity
public import Papers.arxiv_2505_06623.EllipticRegularity
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import PaperLib.Analysis.Sobolev.Duality.Basic

/-!
# Space-time gain of regularity for the coaxial heat exchanger (Section 5)

This file formalizes **Theorem 5.1 (`\label{theoreme5}`, Gain of regularity)** of Kouma et al.,
*Analysis of the weak formulation of a coupled nonlinear parabolic system modeling a heat
exchanger* (`arXiv:2505.06623`):

Let $T > 0$ be fixed. Assume $\hat{\mathbf{U}}_0 \in \mathcal{V}$,
$\mathbb{S} \in L^2(0,T;\mathbb{H}_2)$, and $\hat{\mathbf{U}} \in L^2(0,T;\mathcal{V})$ with
$\partial_t \hat{\mathbf{U}} \in L^2(0,T;\mathcal{V}')$ is the weak solution to `(3.3)`–`(3.4)`.
Then
$$
  \hat{\mathbf{U}} \in L^2\bigl(0,T;(H^2(0,1))^4\bigr) \cap L^\infty(0,T;\mathcal{V}),
  \qquad
  \partial_t \hat{\mathbf{U}} \in L^2(0,T;\mathbb{H}_2),
$$
and there exists a constant $C > 0$ depending only on the thermophysical coefficients and $T$
such that
$$
  \underset{0 \le t \le T}{\mathrm{ess\,sup}}\, \|\hat{\mathbf{U}}(t)\|_{\mathcal{V}}
  + \|\hat{\mathbf{U}}\|_{L^2(0,T;(H^2(0,1))^4)}
  + \|\partial_t \hat{\mathbf{U}}\|_{L^2(0,T;\mathbb{H}_2)}
  \le C \Bigl( \|\mathbb{S}\|_{L^2(0,T;\mathbb{H}_2)} + \|\hat{\mathbf{U}}_0\|_{\mathcal{V}} \Bigr).
$$

## Main declarations

* `Papers.«arxiv-2505.06623».gain_of_regularity`: Theorem 5.1 (`\label{theoreme5}`).
* `Papers.«arxiv-2505.06623».exampleInitV` and
  `Papers.«arxiv-2505.06623».exampleCoeff_wellPosed_and_regular`: non-degenerate instantiation
  witnessing joint satisfiability of well-posedness and higher regularity.

## Source correspondence

* Section 5 (`kouma_projet2.tex`, lines 678–752): Theorem 5.1 (`\label{theoreme5}`) and
  estimate `(5.0)` (`\label{e35}`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter intervalIntegral TopologicalSpace
open scoped InnerProductSpace ENNReal ContDiff Topology BoundedContinuousFunction

namespace Papers.arxiv_2505_06623

/-! ### Density extension to general $L^2(0,T;\mathbb{H}_2)$ forcing -/

private lemma toContinuousMap_sub_apply {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ι : V →L[ℝ] H) {T : ℝ} (hT : 0 < T)
    (U₁ U₂ : TauCeti.EvolutionSpace ι 0 T) (x : Icc (0 : ℝ) T) :
    TauCeti.EvolutionSpace.toContinuousMap hT (U₁ - U₂) x =
      TauCeti.EvolutionSpace.toContinuousMap hT U₁ x -
        TauCeti.EvolutionSpace.toContinuousMap hT U₂ x := by
  let c₁ := TauCeti.EvolutionSpace.toContinuousMap hT U₁
  let c₂ := TauCeti.EvolutionSpace.toContinuousMap hT U₂
  let w : C(Icc (0 : ℝ) T, H) := ⟨fun y => c₁ y - c₂ y, c₁.continuous.sub c₂.continuous⟩
  have heq : TauCeti.EvolutionSpace.toContinuousMap hT (U₁ - U₂) = w := by
    refine (TauCeti.EvolutionSpace.toContinuousMap_eq_iff hT (U₁ - U₂) w).2 ?_
    filter_upwards [Lp.coeFn_sub (TauCeti.EvolutionSpace.value U₁)
        (TauCeti.EvolutionSpace.value U₂),
      TauCeti.EvolutionSpace.value_ae_eq_toContinuousMap hT U₁,
      TauCeti.EvolutionSpace.value_ae_eq_toContinuousMap hT U₂] with t hsub ht1 ht2
    calc ι (TauCeti.EvolutionSpace.value (U₁ - U₂) t)
        = ι ((TauCeti.EvolutionSpace.value U₁ - TauCeti.EvolutionSpace.value U₂) t) :=
          congrArg (fun u : Lp V 2 _ => ι (u t)) (TauCeti.EvolutionSpace.value_sub U₁ U₂)
      _ = ι (TauCeti.EvolutionSpace.value U₁ t - TauCeti.EvolutionSpace.value U₂ t) :=
          congrArg ι hsub
      _ = ι (TauCeti.EvolutionSpace.value U₁ t) - ι (TauCeti.EvolutionSpace.value U₂ t) :=
          map_sub ι _ _
      _ = c₁ (projIcc 0 T hT.le t) - c₂ (projIcc 0 T hT.le t) :=
          congrArg₂ (· - ·) ht1 ht2
  exact congrArg (fun c : C(Icc (0 : ℝ) T, H) => c x) heq

private theorem gelfandDual_weak_timeDeriv_limit {V H : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : V →L[ℝ] H) {T : ℝ}
    (U : TauCeti.EvolutionSpace ι 0 T) (Un : ℕ → TauCeti.EvolutionSpace ι 0 T)
    (dn : ℕ → Lp H 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (dLim : Lp H 2 (volume.restrict (Ioo (0 : ℝ) T))) (φ : ℕ → ℕ)
    (hUn_conv : Tendsto (fun k => TauCeti.EvolutionSpace.value (Un (φ k)))
      atTop (𝓝 (TauCeti.EvolutionSpace.value U)))
    (hd_weak : ∀ y : Lp H 2 (volume.restrict (Ioo (0 : ℝ) T)),
      Tendsto (fun k => ⟪dn (φ k), y⟫_ℝ) atTop (𝓝 ⟪dLim, y⟫_ℝ))
    (hdn_eq : ∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      TauCeti.EvolutionSpace.timeDeriv (Un n) t = ι.gelfandDual (dn n t)) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      TauCeti.EvolutionSpace.timeDeriv U t = ι.gelfandDual (dLim t) := by
  let μ := volume.restrict (Ioo (0 : ℝ) T)
  let dDualLim : Lp (StrongDual ℝ V) 2 μ := ι.gelfandDual.compLp dLim
  have hd_weak_lim : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩
      (fun t => ι.gelfandDual (ι (TauCeti.EvolutionSpace.value U t)))
      dDualLim 1 := by
    have hG : LocallyIntegrableOn
        (fun t => ι.gelfandDual (ι (TauCeti.EvolutionSpace.value U t))) (Ioo (0 : ℝ) T) :=
      IntegrableOn.locallyIntegrableOn
        (((ι.gelfandDual.comp ι).comp_memLp'
          (Lp.memLp (TauCeti.EvolutionSpace.value U))).integrable one_le_two)
    have hg : LocallyIntegrableOn (dDualLim : ℝ → StrongDual ℝ V) (Ioo (0 : ℝ) T) :=
      IntegrableOn.locallyIntegrableOn ((Lp.memLp dDualLim).integrable one_le_two)
    refine TauCeti.hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance, hG, hg, fun ψ => ?_⟩
    rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul,
      ← TauCeti.setIntegral_smul_eq_integral_smul]
    ext v
    have hψ1 : ContDiff ℝ 1 (ψ : ℝ → ℝ) := ψ.contDiff.of_le (by norm_num)
    have hm_test : MemLp (fun t => (ψ : ℝ → ℝ) t • v) 2 μ :=
      continuousOn_Icc_memLp_Ioo (T := T)
        (hψ1.continuous.smul (continuous_const : Continuous fun _ : ℝ => v)).continuousOn
    have hm_dtest : MemLp (fun t => deriv (ψ : ℝ → ℝ) t • v) 2 μ :=
      continuousOn_Icc_memLp_Ioo (T := T)
        ((hψ1.continuous_deriv le_rfl).smul
          (continuous_const : Continuous fun _ : ℝ => v)).continuousOn
    have hI : Integrable (fun t => (ψ : ℝ → ℝ) t * dDualLim t v) μ := by
      have hae : (fun t => (ψ : ℝ → ℝ) t * dDualLim t v) =ᵐ[μ]
          fun t => ⟪dLim t, ι ((ψ : ℝ → ℝ) t • v)⟫_ℝ := by
        filter_upwards [ι.gelfandDual.coeFn_compLp dLim] with t ht
        dsimp only [dDualLim]
        simp only [ht, ContinuousLinearMap.gelfandDual_apply, map_smul, inner_smul_right]
      refine Integrable.congr ?_ hae.symm
      refine (((Lp.memLp dLim).norm.integrable_mul hm_test.norm).const_mul ‖ι‖).mono' ?_
        (ae_of_all _ fun t => by
          have h1 : ‖⟪dLim t, ι ((ψ : ℝ → ℝ) t • v)⟫_ℝ‖ ≤
              ‖dLim t‖ * ‖ι ((ψ : ℝ → ℝ) t • v)‖ := norm_inner_le_norm _ _
          have h2 : ‖ι ((ψ : ℝ → ℝ) t • v)‖ ≤ ‖ι‖ * ‖(ψ : ℝ → ℝ) t • v‖ := ι.le_opNorm _
          dsimp only [Pi.mul_apply]
          rw [mul_left_comm]
          exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)))
      exact (Lp.aestronglyMeasurable dLim).inner
        (ι.continuous.comp_aestronglyMeasurable hm_test.aestronglyMeasurable)
    have hI' : Integrable (fun t => deriv (ψ : ℝ → ℝ) t *
        ⟪ι (TauCeti.EvolutionSpace.value U t), ι v⟫_ℝ) μ := by
      have h_lin : AEStronglyMeasurable
          (fun t => ⟪ι (TauCeti.EvolutionSpace.value U t), ι v⟫_ℝ) μ :=
        (((innerSL ℝ (ι v)).comp ι).continuous.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable (TauCeti.EvolutionSpace.value U))).congr
          (ae_of_all _ fun t => by simp [real_inner_comm])
      have h_deriv_meas : AEStronglyMeasurable (deriv (ψ : ℝ → ℝ)) μ :=
        (hψ1.continuous_deriv le_rfl).aestronglyMeasurable
      have hm_all : AEStronglyMeasurable
          (fun t => ⟪ι (TauCeti.EvolutionSpace.value U t),
            ι (deriv (ψ : ℝ → ℝ) t • v)⟫_ℝ) μ :=
        (h_deriv_meas.mul h_lin).congr
          (ae_of_all _ fun t => by simp [map_smul, inner_smul_right])
      have hi := (((Lp.memLp (TauCeti.EvolutionSpace.value U)).norm.integrable_mul
        hm_dtest.norm).const_mul (‖ι‖ ^ 2)).mono' hm_all
        (ae_of_all _ fun t => by
          have h1 : ‖⟪ι (TauCeti.EvolutionSpace.value U t),
              ι (deriv (ψ : ℝ → ℝ) t • v)⟫_ℝ‖ ≤
              ‖ι (TauCeti.EvolutionSpace.value U t)‖ *
                ‖ι (deriv (ψ : ℝ → ℝ) t • v)‖ := norm_inner_le_norm _ _
          have h2 : ‖ι (TauCeti.EvolutionSpace.value U t)‖ ≤
              ‖ι‖ * ‖TauCeti.EvolutionSpace.value U t‖ := ι.le_opNorm _
          have h3 : ‖ι (deriv (ψ : ℝ → ℝ) t • v)‖ ≤
              ‖ι‖ * ‖deriv (ψ : ℝ → ℝ) t • v‖ := ι.le_opNorm _
          dsimp only [Pi.mul_apply]
          rw [sq, mul_mul_mul_comm]
          exact h1.trans (mul_le_mul h2 h3 (norm_nonneg _) (by positivity)))
      refine hi.congr (ae_of_all _ fun t => ?_)
      simp [map_smul, inner_smul_right]
    rw [ContinuousLinearMap.integral_apply
        ((TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hG ψ 1).restrict) v,
      neg_apply, ContinuousLinearMap.integral_apply ((ψ.integrable_smul hg).restrict) v]
    let embTest : Lp H 2 μ := ι.compLp (hm_test.toLp (fun t => (ψ : ℝ → ℝ) t • v))
    have hd_lim : Tendsto (fun k => ⟪dn (φ k), embTest⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo (0 : ℝ) T, (ψ : ℝ → ℝ) t * dDualLim t v)) := by
      have heq_lim : ⟪dLim, embTest⟫_ℝ =
          ∫ t in Ioo (0 : ℝ) T, (ψ : ℝ → ℝ) t * dDualLim t v := by
        rw [L2.inner_def]
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [ι.coeFn_compLp (hm_test.toLp (fun t => (ψ : ℝ → ℝ) t • v)),
          hm_test.coeFn_toLp, ι.gelfandDual.coeFn_compLp dLim] with t ht1 ht2 ht3
        dsimp only [dDualLim]
        rw [ht1, ht2, ht3, ContinuousLinearMap.gelfandDual_apply, map_smul,
          inner_smul_right, real_inner_comm]
      rw [← heq_lim]
      exact hd_weak embTest
    have hU_lim : Tendsto
        (fun k => ∫ t in Ioo (0 : ℝ) T, deriv (ψ : ℝ → ℝ) t *
          ⟪ι (TauCeti.EvolutionSpace.value (Un (φ k)) t), ι v⟫_ℝ)
        atTop
        (𝓝 (∫ t in Ioo (0 : ℝ) T, deriv (ψ : ℝ → ℝ) t *
          ⟪ι (TauCeti.EvolutionSpace.value U t), ι v⟫_ℝ)) := by
      let dtestL2 : Lp V 2 μ := hm_dtest.toLp (fun t => deriv (ψ : ℝ → ℝ) t • v)
      have hi_dt : ∀ w : Lp V 2 μ, Integrable (fun t =>
          deriv (ψ : ℝ → ℝ) t * ⟪ι (w t), ι v⟫_ℝ) μ := fun w => by
        have h_lin : AEStronglyMeasurable (fun t => ⟪ι (w t), ι v⟫_ℝ) μ :=
          (((innerSL ℝ (ι v)).comp ι).continuous.comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable w)).congr
            (ae_of_all _ fun t => by simp [real_inner_comm])
        have hm_all : AEStronglyMeasurable
            (fun t => ⟪ι (w t), ι (deriv (ψ : ℝ → ℝ) t • v)⟫_ℝ) μ :=
          ((hψ1.continuous_deriv le_rfl).aestronglyMeasurable.mul h_lin).congr
            (ae_of_all _ fun t => by simp [map_smul, inner_smul_right])
        have h1 := (((Lp.memLp w).norm.integrable_mul hm_dtest.norm).const_mul
          (‖ι‖ ^ 2)).mono' hm_all
          (ae_of_all _ fun t => by
            have ha : ‖⟪ι (w t), ι (deriv (ψ : ℝ → ℝ) t • v)⟫_ℝ‖ ≤
                ‖ι (w t)‖ * ‖ι (deriv (ψ : ℝ → ℝ) t • v)‖ := norm_inner_le_norm _ _
            have hb : ‖ι (w t)‖ ≤ ‖ι‖ * ‖w t‖ := ι.le_opNorm _
            have hc : ‖ι (deriv (ψ : ℝ → ℝ) t • v)‖ ≤
                ‖ι‖ * ‖deriv (ψ : ℝ → ℝ) t • v‖ := ι.le_opNorm _
            dsimp only [Pi.mul_apply]
            rw [sq, mul_mul_mul_comm]
            exact ha.trans (mul_le_mul hb hc (norm_nonneg _) (by positivity)))
        refine h1.congr (ae_of_all _ fun t => ?_)
        simp [map_smul, inner_smul_right]
      let L_dt : Lp V 2 μ →L[ℝ] ℝ :=
        LinearMap.mkContinuous
          { toFun := fun u => ∫ t in Ioo (0 : ℝ) T, deriv (ψ : ℝ → ℝ) t *
              ⟪ι (u t), ι v⟫_ℝ
            map_add' := fun u₁ u₂ => by
              have hadd : (∫ t in Ioo (0 : ℝ) T,
                  (deriv (ψ : ℝ → ℝ) t * ⟪ι (u₁ t), ι v⟫_ℝ +
                    deriv (ψ : ℝ → ℝ) t * ⟪ι (u₂ t), ι v⟫_ℝ)) =
                  (∫ t in Ioo (0 : ℝ) T, deriv (ψ : ℝ → ℝ) t * ⟪ι (u₁ t), ι v⟫_ℝ) +
                  (∫ t in Ioo (0 : ℝ) T, deriv (ψ : ℝ → ℝ) t * ⟪ι (u₂ t), ι v⟫_ℝ) :=
                MeasureTheory.integral_add (hi_dt u₁) (hi_dt u₂)
              refine (MeasureTheory.integral_congr_ae ?_).trans hadd
              filter_upwards [Lp.coeFn_add u₁ u₂] with t ht
              rw [ht, Pi.add_apply, map_add, inner_add_left]; ring
            map_smul' := fun r u => by
              simp only [RingHom.id_apply, smul_eq_mul]
              have hsm : (∫ t in Ioo (0 : ℝ) T,
                  r * (deriv (ψ : ℝ → ℝ) t * ⟪ι (u t), ι v⟫_ℝ)) =
                  r * ∫ t in Ioo (0 : ℝ) T, deriv (ψ : ℝ → ℝ) t * ⟪ι (u t), ι v⟫_ℝ :=
                MeasureTheory.integral_const_mul r _
              refine (MeasureTheory.integral_congr_ae ?_).trans hsm
              filter_upwards [Lp.coeFn_smul r u] with t ht
              simp [ht, map_smul, inner_smul_left]; ring }
          (‖ι‖ ^ 2 * ‖dtestL2‖)
          (fun u => by
            calc |∫ t in Ioo (0 : ℝ) T, deriv (ψ : ℝ → ℝ) t * ⟪ι (u t), ι v⟫_ℝ|
                ≤ ∫ t in Ioo (0 : ℝ) T, ‖deriv (ψ : ℝ → ℝ) t * ⟪ι (u t), ι v⟫_ℝ‖ :=
                  abs_integral_le_integral_abs
              _ ≤ ∫ t in Ioo (0 : ℝ) T, ‖ι‖ ^ 2 * (‖u t‖ * ‖dtestL2 t‖) := by
                  refine integral_mono_ae (hi_dt u).norm
                    (((Lp.memLp u).norm.integrable_mul (Lp.memLp dtestL2).norm).const_mul
                      (‖ι‖ ^ 2)) ?_
                  filter_upwards [hm_dtest.coeFn_toLp] with t ht
                  rw [ht, norm_mul, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs]
                  have ha : |deriv (ψ : ℝ → ℝ) t| * ‖⟪ι (u t), ι v⟫_ℝ‖ ≤
                      |deriv (ψ : ℝ → ℝ) t| * (‖ι (u t)‖ * ‖ι v‖) :=
                    mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (abs_nonneg _)
                  have hb : ‖ι (u t)‖ * ‖ι v‖ ≤ (‖ι‖ * ‖u t‖) * (‖ι‖ * ‖v‖) :=
                    mul_le_mul (ι.le_opNorm _) (ι.le_opNorm _) (norm_nonneg _) (by positivity)
                  calc |deriv (ψ : ℝ → ℝ) t| * ‖⟪ι (u t), ι v⟫_ℝ‖
                      ≤ |deriv (ψ : ℝ → ℝ) t| * ((‖ι‖ * ‖u t‖) * (‖ι‖ * ‖v‖)) :=
                        ha.trans (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
                    _ = ‖ι‖ ^ 2 * (‖u t‖ * (|deriv (ψ : ℝ → ℝ) t| * ‖v‖)) := by ring
              _ = ‖ι‖ ^ 2 * ∫ t in Ioo (0 : ℝ) T, ‖u t‖ * ‖dtestL2 t‖ :=
                  MeasureTheory.integral_const_mul _ _
              _ ≤ ‖ι‖ ^ 2 * (‖u‖ * ‖dtestL2‖) :=
                  mul_le_mul_of_nonneg_left (l2_integral_norm_mul_le u dtestL2) (sq_nonneg _)
              _ = ‖ι‖ ^ 2 * ‖dtestL2‖ * ‖u‖ := by ring)
      exact (L_dt.continuous.tendsto _).comp hUn_conv
    have hzero_k : ∀ k : ℕ,
        ⟪dn (φ k), embTest⟫_ℝ +
          (∫ t in Ioo (0 : ℝ) T, deriv (ψ : ℝ → ℝ) t *
            ⟪ι (TauCeti.EvolutionSpace.value (Un (φ k)) t), ι v⟫_ℝ) = 0 := by
      intro k
      have hwk := TauCeti.EvolutionSpace.hasWeakLineDerivOn (Un (φ k))
      have hibp := hwk.integral_lineDeriv_smul_eq_neg_integral_smul ψ
      have hev := congrArg (fun L : StrongDual ℝ V => L v) hibp
      have hG_k : LocallyIntegrableOn
          (fun t => ι.gelfandDual (ι (TauCeti.EvolutionSpace.value (Un (φ k)) t)))
          (Ioo (0 : ℝ) T) :=
        IntegrableOn.locallyIntegrableOn
          (((ι.gelfandDual.comp ι).comp_memLp' (Lp.memLp _)).integrable one_le_two)
      have hg_k : LocallyIntegrableOn
          (TauCeti.EvolutionSpace.timeDeriv (Un (φ k)) : ℝ → StrongDual ℝ V) (Ioo (0 : ℝ) T) :=
        IntegrableOn.locallyIntegrableOn ((Lp.memLp _).integrable one_le_two)
      rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul,
        ← TauCeti.setIntegral_smul_eq_integral_smul,
        ContinuousLinearMap.integral_apply
          ((TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hG_k ψ 1).restrict) v,
        neg_apply, ContinuousLinearMap.integral_apply ((ψ.integrable_smul hg_k).restrict) v]
        at hev
      change ∫ t in Ioo (0 : ℝ) T, (lineDeriv ℝ (ψ : ℝ → ℝ) t 1 •
          ι.gelfandDual (ι (TauCeti.EvolutionSpace.value (Un (φ k)) t))) v =
        -∫ t in Ioo (0 : ℝ) T, ((ψ : ℝ → ℝ) t •
          TauCeti.EvolutionSpace.timeDeriv (Un (φ k)) t) v at hev
      have h1 : ⟪dn (φ k), embTest⟫_ℝ =
          ∫ t in Ioo (0 : ℝ) T, ((ψ : ℝ → ℝ) t •
            TauCeti.EvolutionSpace.timeDeriv (Un (φ k)) t) v := by
        rw [L2.inner_def]
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [ι.coeFn_compLp (hm_test.toLp (fun t => (ψ : ℝ → ℝ) t • v)),
          hm_test.coeFn_toLp, hdn_eq (φ k)] with t ht1 ht2 ht3
        rw [ht1, ht2, ht3, smul_apply, smul_eq_mul,
          ContinuousLinearMap.gelfandDual_apply, map_smul, inner_smul_right, real_inner_comm]
      have h2 : (∫ t in Ioo (0 : ℝ) T, deriv (ψ : ℝ → ℝ) t *
          ⟪ι (TauCeti.EvolutionSpace.value (Un (φ k)) t), ι v⟫_ℝ) =
          ∫ t in Ioo (0 : ℝ) T, (lineDeriv ℝ (ψ : ℝ → ℝ) t 1 •
            ι.gelfandDual (ι (TauCeti.EvolutionSpace.value (Un (φ k)) t))) v := by
        refine MeasureTheory.integral_congr_ae (ae_of_all _ fun t => ?_)
        simp [TauCeti.lineDeriv_one, ContinuousLinearMap.gelfandDual_apply]
      rw [h1, h2]
      linarith
    have hlim0 : (∫ t in Ioo (0 : ℝ) T, (ψ : ℝ → ℝ) t * dDualLim t v) +
        (∫ t in Ioo (0 : ℝ) T, deriv (ψ : ℝ → ℝ) t *
          ⟪ι (TauCeti.EvolutionSpace.value U t), ι v⟫_ℝ) = 0 :=
      tendsto_nhds_unique (hd_lim.add hU_lim)
        (tendsto_const_nhds.congr fun k => (hzero_k k).symm)
    change ∫ t in Ioo (0 : ℝ) T, (lineDeriv ℝ (ψ : ℝ → ℝ) t 1 •
        ι.gelfandDual (ι (TauCeti.EvolutionSpace.value U t))) v =
      -∫ t in Ioo (0 : ℝ) T, ((ψ : ℝ → ℝ) t • dDualLim t) v
    have hLHS_eq : (∫ t in Ioo (0 : ℝ) T, (lineDeriv ℝ (ψ : ℝ → ℝ) t 1 •
          ι.gelfandDual (ι (TauCeti.EvolutionSpace.value U t))) v) =
        ∫ t in Ioo (0 : ℝ) T, deriv (ψ : ℝ → ℝ) t *
          ⟪ι (TauCeti.EvolutionSpace.value U t), ι v⟫_ℝ := by
      refine MeasureTheory.integral_congr_ae (ae_of_all _ fun t => ?_)
      simp [TauCeti.lineDeriv_one, ContinuousLinearMap.gelfandDual_apply]
    have hRHS_eq : (∫ t in Ioo (0 : ℝ) T, ((ψ : ℝ → ℝ) t • dDualLim t) v) =
        ∫ t in Ioo (0 : ℝ) T, (ψ : ℝ → ℝ) t * dDualLim t v := rfl
    rw [hLHS_eq, hRHS_eq]
    linarith
  have hae_dual := (TauCeti.EvolutionSpace.hasWeakLineDerivOn U).ae_eq hd_weak_lim
  filter_upwards [hae_dual, ι.gelfandDual.coeFn_compLp dLim] with t ht1 ht2
  rw [ht1, ht2]

private theorem gelfandDual_diff_bound {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ι : V →L[ℝ] H) (B : V →L[ℝ] StrongDual ℝ V) {T : ℝ} (hT : 0 < T)
    {f₁ f₂ : ℝ → StrongDual ℝ V}
    (hf_diff : MemLp (fun t => f₁ t - f₂ t) 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (U₀ : H) {U₁ U₂ : TauCeti.EvolutionSpace ι 0 T}
    (heq₁ : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      TauCeti.EvolutionSpace.timeDeriv U₁ t + B (TauCeti.EvolutionSpace.value U₁ t) = f₁ t)
    (heq₂ : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      TauCeti.EvolutionSpace.timeDeriv U₂ t + B (TauCeti.EvolutionSpace.value U₂ t) = f₂ t)
    (h₀₁ : TauCeti.EvolutionSpace.toContinuousMap hT U₁ ⟨0, left_mem_Icc.2 hT.le⟩ = U₀)
    (h₀₂ : TauCeti.EvolutionSpace.toContinuousMap hT U₂ ⟨0, left_mem_Icc.2 hT.le⟩ = U₀)
    {α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 ≤ β₀)
    (hB : ∀ v : V, α₀ * ‖v‖ ^ 2 - β₀ * ‖ι v‖ ^ 2 ≤ B v v) :
    α₀ * ‖TauCeti.EvolutionSpace.value U₁ - TauCeti.EvolutionSpace.value U₂‖ ^ 2 ≤
      Real.exp (2 * β₀ * T) * (α₀⁻¹ * ∫ s in (0 : ℝ)..T, ‖f₁ s - f₂ s‖ ^ 2) := by
  let μ := volume.restrict (Ioo (0 : ℝ) T)
  obtain ⟨Vn, hVn⟩ : ∃ Vn : TauCeti.EvolutionSpace ι 0 T, Vn = U₁ - U₂ := ⟨_, rfl⟩
  have heq_Vn : ∀ᵐ t ∂μ,
      TauCeti.EvolutionSpace.timeDeriv Vn t +
        B (TauCeti.EvolutionSpace.value Vn t) = f₁ t - f₂ t := by
    filter_upwards [heq₁, heq₂,
      Lp.coeFn_sub (TauCeti.EvolutionSpace.timeDeriv U₁) (TauCeti.EvolutionSpace.timeDeriv U₂),
      Lp.coeFn_sub (TauCeti.EvolutionSpace.value U₁) (TauCeti.EvolutionSpace.value U₂)]
      with t ht1 ht2 hsub_dt hsub_val
    rw [hVn, TauCeti.EvolutionSpace.timeDeriv_sub, TauCeti.EvolutionSpace.value_sub,
      hsub_dt, hsub_val, Pi.sub_apply, Pi.sub_apply, map_sub]
    calc (TauCeti.EvolutionSpace.timeDeriv U₁ t - TauCeti.EvolutionSpace.timeDeriv U₂ t) +
          (B (TauCeti.EvolutionSpace.value U₁ t) - B (TauCeti.EvolutionSpace.value U₂ t))
        = (TauCeti.EvolutionSpace.timeDeriv U₁ t + B (TauCeti.EvolutionSpace.value U₁ t)) -
          (TauCeti.EvolutionSpace.timeDeriv U₂ t + B (TauCeti.EvolutionSpace.value U₂ t)) := by abel
      _ = f₁ t - f₂ t := by rw [ht1, ht2]
  obtain ⟨cVn, hcVn⟩ : ∃ cVn : C(Icc (0 : ℝ) T, H),
      cVn = TauCeti.EvolutionSpace.toContinuousMap hT Vn := ⟨_, rfl⟩
  have hwVn0 : (cVn ∘ projIcc 0 T hT.le) 0 = 0 := by
    rw [Function.comp_apply, projIcc_of_mem hT.le (left_mem_Icc.2 hT.le), hcVn, hVn,
      toContinuousMap_sub_apply, h₀₁, h₀₂, sub_self]
  have hae_cVn : ∀ᵐ t ∂μ,
      ι (TauCeti.EvolutionSpace.value Vn t) = (cVn ∘ projIcc 0 T hT.le) t := by
    rw [hcVn]
    exact TauCeti.EvolutionSpace.value_ae_eq_toContinuousMap hT Vn
  have hen := TauCeti.HasWeakLineDerivOn.norm_sq_add_mul_integral_le_of_gelfandDual
    (TauCeti.EvolutionSpace.hasWeakLineDerivOn Vn)
    (Lp.memLp _) (Lp.memLp _) hf_diff hα₀ hβ₀ (ae_of_all _ fun _ => hB)
    heq_Vn (cVn.continuous.comp continuous_projIcc).continuousOn
    hae_cVn (right_mem_Icc.2 hT.le)
  rw [hwVn0, norm_zero, zero_pow two_ne_zero, zero_add, sub_zero] at hen
  have hLHS_eq : ‖TauCeti.EvolutionSpace.value U₁ - TauCeti.EvolutionSpace.value U₂‖ ^ 2 =
      ∫ s in (0 : ℝ)..T, ‖TauCeti.EvolutionSpace.value Vn s‖ ^ 2 := by
    rw [← TauCeti.EvolutionSpace.value_sub, ← hVn, ← Lp.integral_norm_sq_eq_norm_sq,
      intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
  calc α₀ * ‖TauCeti.EvolutionSpace.value U₁ - TauCeti.EvolutionSpace.value U₂‖ ^ 2
      = α₀ * ∫ s in (0 : ℝ)..T, ‖TauCeti.EvolutionSpace.value Vn s‖ ^ 2 := by rw [hLHS_eq]
    _ ≤ ‖(cVn ∘ projIcc 0 T hT.le) T‖ ^ 2 +
          α₀ * ∫ s in (0 : ℝ)..T, ‖TauCeti.EvolutionSpace.value Vn s‖ ^ 2 :=
        le_add_of_nonneg_left (sq_nonneg _)
    _ ≤ Real.exp (2 * β₀ * T) * (α₀⁻¹ * ∫ s in (0 : ℝ)..T, ‖f₁ s - f₂ s‖ ^ 2) := hen

/-- Parabolic $L^\infty(0,T;\mathcal{V}) \cap H^1(0,T;\mathbb{H}_2)$ regularity under the
Section 1 hypotheses (`HeatExchangerCoeff`), without requiring $E_\alpha \in C^1([0,1])$. -/
theorem parabolic_linfty_h1_regularity (C : HeatExchangerCoeff)
    {T : ℝ} (hT : 0 < T) :
    ∃ C_reg : ℝ, 0 < C_reg ∧ ∀ {S : ℝ → H2Space}
      (_ : MemLp S 2 (volume.restrict (Ioo (0 : ℝ) T))) (U₀ : RegionProd C)
      {U : TauCeti.EvolutionSpace (embedV C) 0 T}
      (_ : IsWeakSolution C T hT S (embedV C U₀) U),
      ∃ dU : Lp H2Space 2 (volume.restrict (Ioo (0 : ℝ) T)),
        (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
          ‖TauCeti.EvolutionSpace.value U t‖ ^ 2 ≤
            C_reg * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2)) ∧
        ‖dU‖ ^ 2 ≤ C_reg * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2) ∧
        (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
          TauCeti.EvolutionSpace.timeDeriv U t = (embedV C).gelfandDual (dU t)) := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  obtain ⟨B⟩ := exists_joint_galerkin_basis C
  obtain ⟨C_gal, hC_gal, hgal_cont⟩ := galerkin_limit_regularity_continuous C B hT
  obtain ⟨α₀, β₀, hα₀, hβ₀, hgarding⟩ := garding_coupledOp C
  refine ⟨C_gal, hC_gal, fun {S} hS U₀ {U} hU => ?_⟩
  let SLp : Lp H2Space 2 μ := hS.toLp S
  have hdense := BoundedContinuousFunction.toLp_denseRange H2Space μ ℝ
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have happrox : ∀ n : ℕ, ∃ g : ℝ →ᵇ H2Space,
      ‖BoundedContinuousFunction.toLp 2 μ ℝ g - SLp‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨_, ⟨g, rfl⟩, hg⟩ := (Metric.mem_closure_iff.1 (hdense SLp)) _ hpos
    rw [dist_comm, dist_eq_norm] at hg
    exact ⟨g, hg⟩
  choose Sn hSn_dist using happrox
  have hSn_tendsto :
      Tendsto (fun n => BoundedContinuousFunction.toLp 2 μ ℝ (Sn n)) atTop (𝓝 SLp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hSn_dist n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hSn_int_tendsto : Tendsto (fun n => ∫ s in (0 : ℝ)..T, ‖Sn n s‖ ^ 2)
      atTop (𝓝 (∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2)) := by
    have hnorm_tendsto :
        Tendsto (fun n => ‖BoundedContinuousFunction.toLp 2 μ ℝ (Sn n)‖ ^ 2)
          atTop (𝓝 (‖SLp‖ ^ 2)) :=
      (continuous_pow 2).continuousAt.tendsto.comp
        (continuous_norm.continuousAt.tendsto.comp hSn_tendsto)
    have heq_n : ∀ n : ℕ, ‖BoundedContinuousFunction.toLp 2 μ ℝ (Sn n)‖ ^ 2 =
        ∫ s in (0 : ℝ)..T, ‖Sn n s‖ ^ 2 := by
      intro n
      rw [← Lp.integral_norm_sq_eq_norm_sq, intervalIntegral.integral_of_le hT.le,
        integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [BoundedContinuousFunction.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) (Sn n)]
        with s hs
      rw [hs]
    have heq_S : ‖SLp‖ ^ 2 = ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq, intervalIntegral.integral_of_le hT.le,
        integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hS.coeFn_toLp] with s hs
      rw [hs]
    simpa [heq_n, heq_S] using hnorm_tendsto
  have hsol_n : ∀ n : ℕ, ∃ Un : TauCeti.EvolutionSpace (embedV C) 0 T,
      IsWeakSolution C T hT (Sn n) (embedV C U₀) Un := fun n =>
    exists_weakSolution C hT (continuousOn_Icc_memLp_Ioo (Sn n).continuous.continuousOn)
      (embedV C U₀)
  choose Un hUn using hsol_n
  have hreg_n : ∀ n : ℕ, ∃ dn : Lp H2Space 2 μ,
      (∀ᵐ t ∂μ, ‖TauCeti.EvolutionSpace.value (Un n) t‖ ^ 2 ≤
        C_gal * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖Sn n s‖ ^ 2)) ∧
      ‖dn‖ ^ 2 ≤ C_gal * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖Sn n s‖ ^ 2) ∧
      (∀ᵐ t ∂μ, TauCeti.EvolutionSpace.timeDeriv (Un n) t = (embedV C).gelfandDual (dn t)) :=
    fun n => hgal_cont (Sn n).continuous U₀ (hUn n)
  choose dn hUn_ae hdn_norm hdn_eq using hreg_n
  -- Strong convergence `Un n → U` in `L²(0,T;V)` via `gelfandDual_diff_bound`
  have hUn_conv : Tendsto (fun n => TauCeti.EvolutionSpace.value (Un n))
      atTop (𝓝 (TauCeti.EvolutionSpace.value U)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let K_en := Real.exp (2 * β₀ * T) * α₀⁻¹ * ‖(embedV C).gelfandDual‖ ^ 2 / α₀
    have hK_nn : 0 ≤ K_en := by positivity
    have hdiff_bound : ∀ n : ℕ,
        ‖TauCeti.EvolutionSpace.value (Un n) - TauCeti.EvolutionSpace.value U‖ ^ 2 ≤
          K_en * ‖BoundedContinuousFunction.toLp 2 μ ℝ (Sn n) - SLp‖ ^ 2 := by
      intro n
      have hSn_mem := continuousOn_Icc_memLp_Ioo (T := T) (Sn n).continuous.continuousOn
      have hf_diff : MemLp
          (fun t => (embedV C).gelfandDual (Sn n t) - (embedV C).gelfandDual (S t)) 2 μ := by
        have h1 : (fun t => (embedV C).gelfandDual (Sn n t) - (embedV C).gelfandDual (S t)) =
            fun t => (embedV C).gelfandDual (Sn n t - S t) := funext fun t => (map_sub _ _ _).symm
        rw [h1]
        exact (hSn_mem.sub hS).of_le_mul
          ((embedV C).gelfandDual.continuous.comp_aestronglyMeasurable
            (hSn_mem.sub hS).aestronglyMeasurable)
          (ae_of_all _ fun t => (embedV C).gelfandDual.le_opNorm _)
      have hen := gelfandDual_diff_bound (embedV C) (coupledOp C) hT hf_diff (embedV C U₀)
        ((hUn n).1.mono fun _ ht => (forall_region_eq_iff_dual_eq C _ _ _).1 ht)
        (hU.1.mono fun _ ht => (forall_region_eq_iff_dual_eq C _ _ _).1 ht)
        (hUn n).2 hU.2 hα₀ hβ₀ hgarding
      have hRHS_le : ∫ s in (0 : ℝ)..T,
            ‖(embedV C).gelfandDual (Sn n s) - (embedV C).gelfandDual (S s)‖ ^ 2 ≤
          ‖(embedV C).gelfandDual‖ ^ 2 *
            ‖BoundedContinuousFunction.toLp 2 μ ℝ (Sn n) - SLp‖ ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq, intervalIntegral.integral_of_le hT.le,
          integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_const_mul]
        refine integral_mono_ae (hf_diff.norm.integrable_sq)
          ((Lp.memLp _).norm.integrable_sq.const_mul _) ?_
        filter_upwards [Lp.coeFn_sub (BoundedContinuousFunction.toLp 2 μ ℝ (Sn n)) SLp,
          BoundedContinuousFunction.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) (Sn n),
          hS.coeFn_toLp] with s hs1 hs2 hs3
        rw [hs1, Pi.sub_apply, hs2, hs3, ← map_sub]
        have h1 : ‖(embedV C).gelfandDual (Sn n s - S s)‖ ≤
            ‖(embedV C).gelfandDual‖ * ‖Sn n s - S s‖ :=
          (embedV C).gelfandDual.le_opNorm _
        calc ‖(embedV C).gelfandDual (Sn n s - S s)‖ ^ 2
            ≤ (‖(embedV C).gelfandDual‖ * ‖Sn n s - S s‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ = ‖(embedV C).gelfandDual‖ ^ 2 * ‖Sn n s - S s‖ ^ 2 := by ring
      have hmul : α₀ * ‖TauCeti.EvolutionSpace.value (Un n) - TauCeti.EvolutionSpace.value U‖ ^ 2 ≤
          Real.exp (2 * β₀ * T) * (α₀⁻¹ *
            (‖(embedV C).gelfandDual‖ ^ 2 *
              ‖BoundedContinuousFunction.toLp 2 μ ℝ (Sn n) - SLp‖ ^ 2)) :=
        hen.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hRHS_le (inv_nonneg.2 hα₀.le))
          (Real.exp_nonneg _))
      dsimp only [K_en]
      rw [div_mul_eq_mul_div, le_div_iff₀ hα₀]
      linarith
    have hnorm_lim : Tendsto
        (fun n => ‖TauCeti.EvolutionSpace.value (Un n) - TauCeti.EvolutionSpace.value U‖ ^ 2)
        atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => sq_nonneg _) hdiff_bound ?_
      have h1 : Tendsto (fun n => ‖BoundedContinuousFunction.toLp 2 μ ℝ (Sn n) - SLp‖ ^ 2)
          atTop (𝓝 (0 ^ 2)) :=
        (continuous_pow 2).continuousAt.tendsto.comp
          (tendsto_iff_norm_sub_tendsto_zero.1 hSn_tendsto)
      rw [zero_pow two_ne_zero] at h1
      simpa using tendsto_const_nhds.mul h1
    have hsqrt_lim := Real.continuous_sqrt.continuousAt.tendsto.comp hnorm_lim
    rw [Real.sqrt_zero] at hsqrt_lim
    refine hsqrt_lim.congr fun n => ?_
    exact Real.sqrt_sq (norm_nonneg _)
  -- Extract a subsequence along which `dn` converges weakly in `Lp H2Space 2 μ`
  -- and `Un` converges pointwise a.e.
  obtain ⟨φ₁, hφ₁_mono, hUn_ae_conv⟩ :=
    (MeasureTheory.tendstoInMeasure_of_tendsto_Lp hUn_conv).exists_seq_tendsto_ae
  have hS_nn : 0 ≤ ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun _ _ => sq_nonneg _
  have hdn_bdd : ∃ M : ℝ, ∀ k : ℕ, ‖dn (φ₁ k)‖ ≤ M := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hSn_int_tendsto 1 zero_lt_one
    let fInt : ℕ → ℝ := fun n => ∫ s in (0 : ℝ)..T, ‖Sn n s‖ ^ 2
    let initMax := (Finset.range (N + 1)).sup'
      ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ N)⟩ (fun n => |fInt n|)
    let M_S := max (|∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2| + 1) initMax
    have hM_S_nn : 0 ≤ M_S := le_trans (by positivity) (le_max_left _ _)
    refine ⟨Real.sqrt (C_gal * (‖U₀‖ ^ 2 + M_S)), fun k => ?_⟩
    have hSk : fInt (φ₁ k) ≤ M_S := by
      rcases le_or_gt N (φ₁ k) with hge | hlt
      · have hdist : |fInt (φ₁ k) - ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2| < 1 := by
          simpa [Real.dist_eq] using hN (φ₁ k) hge
        have h1 : fInt (φ₁ k) - (∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2) ≤ 1 :=
          (le_abs_self _).trans hdist.le
        have h2 : (∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2) ≤ |∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2| :=
          le_abs_self _
        exact (by linarith : fInt (φ₁ k) ≤ |∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2| + 1).trans
          (le_max_left _ _)
      · have hmem : φ₁ k ∈ Finset.range (N + 1) :=
          Finset.mem_range.2 (Nat.lt_succ_of_lt hlt)
        exact ((le_abs_self _).trans
          (Finset.le_sup' (f := fun n => |fInt n|) hmem)).trans (le_max_right _ _)
    rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
    exact (hdn_norm (φ₁ k)).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right hSk (‖U₀‖ ^ 2)) hC_gal.le)
  obtain ⟨M_d, hM_d⟩ := hdn_bdd
  have : SeparableSpace L2Space := separableSpace_lp_two_Ioo zero_lt_one
  let eH2 := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Region => L2Space)
  have : SeparableSpace H2Space :=
    eH2.symm.surjective.denseRange.separableSpace eH2.symm.continuous
  have : SeparableSpace (Lp H2Space 2 μ) := separableSpace_lp_two_Ioo hT
  obtain ⟨dLim, φ₂, hφ₂_mono, hd_weak⟩ :=
    exists_subseq_weak_tendsto (fun k => dn (φ₁ k)) hM_d
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hφ₂_mono
  -- Pointwise a.e. `L^\infty(V)` bound for `U`
  have hU_linfty : ∀ᵐ t ∂μ,
      ‖TauCeti.EvolutionSpace.value U t‖ ^ 2 ≤
        C_gal * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2) := by
    have hall : ∀ᵐ t ∂μ, ∀ k : ℕ,
        ‖TauCeti.EvolutionSpace.value (Un (φ k)) t‖ ^ 2 ≤
          C_gal * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖Sn (φ k) s‖ ^ 2) :=
      ae_all_iff.2 fun k => hUn_ae (φ k)
    filter_upwards [hall, hUn_ae_conv] with t ht_all ht_lim
    have ht_lim' : Tendsto (fun k => ‖TauCeti.EvolutionSpace.value (Un (φ k)) t‖ ^ 2)
        atTop (𝓝 (‖TauCeti.EvolutionSpace.value U t‖ ^ 2)) :=
      ((continuous_pow 2).continuousAt.tendsto.comp
        (continuous_norm.continuousAt.tendsto.comp ht_lim)).comp hφ₂_mono.tendsto_atTop
    have hrhs_lim : Tendsto
        (fun k => C_gal * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖Sn (φ k) s‖ ^ 2))
        atTop (𝓝 (C_gal * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add (hSn_int_tendsto.comp hφ_mono.tendsto_atTop))
    exact le_of_tendsto_of_tendsto' ht_lim' hrhs_lim ht_all
  -- Weak-limit norm bound for `dLim`
  have hdLim_norm_sq : ‖dLim‖ ^ 2 ≤ C_gal * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2) := by
    have hlim1 : Tendsto (fun k => ⟪dn (φ k), dLim⟫_ℝ) atTop (𝓝 (‖dLim‖ ^ 2)) := by
      have h0 := hd_weak dLim
      rw [real_inner_self_eq_norm_sq] at h0
      exact h0
    have hlim2 : Tendsto
        (fun k => Real.sqrt (C_gal * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖Sn (φ k) s‖ ^ 2)) * ‖dLim‖)
        atTop (𝓝 (Real.sqrt (C_gal * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2)) * ‖dLim‖)) :=
      ((Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul (tendsto_const_nhds.add
          (hSn_int_tendsto.comp hφ_mono.tendsto_atTop)))).mul tendsto_const_nhds)
    have hle_k : ∀ k : ℕ, ⟪dn (φ k), dLim⟫_ℝ ≤
        Real.sqrt (C_gal * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖Sn (φ k) s‖ ^ 2)) * ‖dLim‖ := by
      intro k
      have h1 : ‖dn (φ k)‖ ≤
          Real.sqrt (C_gal * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖Sn (φ k) s‖ ^ 2)) := by
        have hSn_nn : 0 ≤ ∫ s in (0 : ℝ)..T, ‖Sn (φ k) s‖ ^ 2 :=
          intervalIntegral.integral_nonneg hT.le fun _ _ => sq_nonneg _
        rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
        exact hdn_norm (φ k)
      calc ⟪dn (φ k), dLim⟫_ℝ ≤ ‖dn (φ k)‖ * ‖dLim‖ := real_inner_le_norm _ _
        _ ≤ Real.sqrt (C_gal * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖Sn (φ k) s‖ ^ 2)) * ‖dLim‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have hle := le_of_tendsto_of_tendsto' hlim1 hlim2 hle_k
    have hR_nn : 0 ≤ Real.sqrt (C_gal * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2)) :=
      Real.sqrt_nonneg _
    have hsq : ‖dLim‖ ≤ Real.sqrt (C_gal * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2)) := by
      nlinarith [norm_nonneg dLim]
    rw [← sq_le_sq₀ (norm_nonneg _) hR_nn, Real.sq_sqrt (by positivity)] at hsq
    exact hsq
  -- Identify `TauCeti.EvolutionSpace.timeDeriv U` with `(embedV C).gelfandDual ∘ dLim`
  have hdt_eq : ∀ᵐ t ∂μ,
      TauCeti.EvolutionSpace.timeDeriv U t = (embedV C).gelfandDual (dLim t) :=
    gelfandDual_weak_timeDeriv_limit (embedV C) U Un dn dLim φ
      (hUn_conv.comp hφ_mono.tendsto_atTop) hd_weak hdn_eq
  exact ⟨dLim, hU_linfty, hdLim_norm_sq, hdt_eq⟩

/-! ### Theorem 5.1 (`\label{theoreme5}`): Space-time gain of regularity -/

/-- **Theorem 5.1 (`\label{theoreme5}`, Gain of regularity)**:
Let $T > 0$ be fixed and assume $E_\alpha \in C^1([0,1])$ for every $\alpha \in \mathcal{I}$.
Assume $\hat{\mathbf{U}}_0 \in \mathcal{V}$, $\mathbb{S} \in L^2(0,T;\mathbb{H}_2)$, and
$\hat{\mathbf{U}}$ is the weak solution to `(3.3)`–`(3.4)`. Then
* $\hat{\mathbf{U}} \in L^\infty(0,T;\mathcal{V})$,
* $\partial_t \hat{\mathbf{U}} \in L^2(0,T;\mathbb{H}_2)$ (represented via
  `dU : ℝ → H2Space` with `MemLp dU 2 (volume.restrict (Ioo 0 T))`), and
* $\hat{\mathbf{U}} \in L^2(0,T;(H^2(0,1))^4)$ (represented via
  `uH2 : ℝ → H2SobolevVec` with `MemLp uH2 2 (volume.restrict (Ioo 0 T))`),
satisfying the quantitative regularity estimate `(5.0)` (`\label{e35}`):
$$
  \underset{0 \le t \le T}{\mathrm{ess\,sup}}\, \|\hat{\mathbf{U}}(t)\|_{\mathcal{V}}
  + \|\hat{\mathbf{U}}\|_{L^2(0,T;(H^2(0,1))^4)}
  + \|\partial_t \hat{\mathbf{U}}\|_{L^2(0,T;\mathbb{H}_2)}
  \le C \Bigl( \|\mathbb{S}\|_{L^2(0,T;\mathbb{H}_2)} + \|\hat{\mathbf{U}}_0\|_{\mathcal{V}} \Bigr)
$$
for a constant $C > 0$ depending only on `C` and `T`. -/
theorem gain_of_regularity (C : HeatExchangerCoeff)
    (hdiff : ∀ α : Region, ContDiffOn ℝ 1 (C.diff α) (Icc 0 1)) {T : ℝ} (hT : 0 < T) :
    ∃ C_reg : ℝ, 0 < C_reg ∧ ∀ {S : ℝ → H2Space}
      (_ : MemLp S 2 (volume.restrict (Ioo (0 : ℝ) T))) (U₀ : RegionProd C)
      {U : TauCeti.EvolutionSpace (embedV C) 0 T}
      (_ : IsWeakSolution C T hT S (embedV C U₀) U),
      ∃ (dU : ℝ → H2Space) (uH2 : ℝ → H2SobolevVec),
        MemLp dU 2 (volume.restrict (Ioo (0 : ℝ) T)) ∧
        MemLp uH2 2 (volume.restrict (Ioo (0 : ℝ) T)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
          TauCeti.EvolutionSpace.timeDeriv U t = (embedV C).gelfandDual (dU t)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), ∀ α : Region,
          TauCeti.Wkp.lowerOrder 1 (uH2 t α) = (TauCeti.EvolutionSpace.value U t α).val.1) ∧
        essSup (fun t => ‖TauCeti.EvolutionSpace.value U t‖)
          (volume.restrict (Ioo (0 : ℝ) T)) +
          Real.sqrt (∫ t in (0 : ℝ)..T, ‖uH2 t‖ ^ 2) +
          Real.sqrt (∫ t in (0 : ℝ)..T, ‖dU t‖ ^ 2) ≤
          C_reg * (Real.sqrt (∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2) + ‖U₀‖) := by
  have _instSep_H1 : SeparableSpace H1Space :=
    TauCeti.W1p.separableSpace (by norm_num)
  have _instSC_H1 : SecondCountableTopology H1Space :=
    UniformSpace.secondCountable_of_separable H1Space
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  obtain ⟨C₁, hC₁, hpar⟩ := parabolic_linfty_h1_regularity C hT
  obtain ⟨C_ell, hC_ell, hell⟩ := elliptic_regularity_H2 C hdiff
  let K_H2 := Real.sqrt (C_ell * (2 + 2 * C₁ + T * C₁))
  let C_tot := Real.sqrt C₁ + K_H2 + Real.sqrt C₁
  refine ⟨C_tot, by positivity, fun {S} hS U₀ {U} hU => ?_⟩
  obtain ⟨dULp, hU_linfty, hdU_norm, hdt_eq⟩ := hpar hS U₀ hU
  let R := Real.sqrt (C₁ * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2))
  have hS_nn : 0 ≤ ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun _ _ => sq_nonneg _
  have hR_sq : R ^ 2 = C₁ * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2) :=
    Real.sq_sqrt (by positivity)
  have hR_le : R ≤ Real.sqrt C₁ * (Real.sqrt (∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2) + ‖U₀‖) := by
    have hsq : R ^ 2 ≤
        (Real.sqrt C₁ * (Real.sqrt (∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2) + ‖U₀‖)) ^ 2 := by
      rw [hR_sq, mul_pow, Real.sq_sqrt hC₁.le]
      have hcross : 0 ≤ 2 * Real.sqrt (∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2) * ‖U₀‖ := by positivity
      have hS_sq : Real.sqrt (∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2) ^ 2 =
          ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2 := Real.sq_sqrt hS_nn
      nlinarith
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1 hsq
  have hU_ae_R : ∀ᵐ t ∂μ, ‖TauCeti.EvolutionSpace.value U t‖ ≤ R := by
    filter_upwards [hU_linfty] with t ht
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1 (ht.trans hR_sq.symm.le)
  have : NeZero μ := ⟨by simp [μ, hT]⟩
  have hessSup_le : essSup (fun t => ‖TauCeti.EvolutionSpace.value U t‖) μ ≤ R :=
    essSup_le_of_ae_le R hU_ae_R
      (hfbdd := Filter.isCoboundedUnder_le_of_eventually_le (ae μ)
        (ae_of_all _ fun _ => norm_nonneg _))
  have hdU_int_le : ∫ t in (0 : ℝ)..T, ‖(dULp : ℝ → H2Space) t‖ ^ 2 ≤ R ^ 2 := by
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo,
      Lp.integral_norm_sq_eq_norm_sq dULp]
    exact hdU_norm.trans hR_sq.symm.le
  -- Pointwise a.e. elliptic H^2(0,1)^4 lift
  have hell_ae : ∀ᵐ t ∂μ, ∃ uH2t : H2SobolevVec,
      (∀ α : Region, TauCeti.Wkp.lowerOrder 1 (uH2t α) =
        (TauCeti.EvolutionSpace.value U t α).val.1) ∧
      ‖uH2t‖ ^ 2 ≤ C_ell * (‖S t - (dULp : ℝ → H2Space) t‖ ^ 2 +
        ‖TauCeti.EvolutionSpace.value U t‖ ^ 2) := by
    filter_upwards [hU.1, hdt_eq] with t ht_weak ht_dt
    have hdual : coupledOp C (TauCeti.EvolutionSpace.value U t) =
        (embedV C).gelfandDual (S t - (dULp : ℝ → H2Space) t) := by
      have h1 := (forall_region_eq_iff_dual_eq C _ _ _).1 ht_weak
      rw [ht_dt] at h1
      rw [map_sub]
      exact eq_sub_of_add_eq' h1
    exact hell (TauCeti.EvolutionSpace.value U t) (S t - (dULp : ℝ → H2Space) t) hdual
  classical
  let uH2 : ℝ → H2SobolevVec := fun t =>
    if h : ∃ uH2t : H2SobolevVec,
        (∀ α : Region, TauCeti.Wkp.lowerOrder 1 (uH2t α) =
          (TauCeti.EvolutionSpace.value U t α).val.1) ∧
        ‖uH2t‖ ^ 2 ≤ C_ell * (‖S t - (dULp : ℝ → H2Space) t‖ ^ 2 +
          ‖TauCeti.EvolutionSpace.value U t‖ ^ 2)
    then h.choose else 0
  have huH2_spec : ∀ᵐ t ∂μ,
      (∀ α : Region, TauCeti.Wkp.lowerOrder 1 (uH2 t α) =
        (TauCeti.EvolutionSpace.value U t α).val.1) ∧
      ‖uH2 t‖ ^ 2 ≤ C_ell * (‖S t - (dULp : ℝ → H2Space) t‖ ^ 2 +
        ‖TauCeti.EvolutionSpace.value U t‖ ^ 2) := by
    filter_upwards [hell_ae] with t ht
    dsimp only [uH2]
    rw [dite_eq_left ht]
    exact ht.choose_spec
  -- Measurability and `MemLp uH2 2 μ` via the injective continuous map `lowerOrderVecL`
  let H1Vec := PiLp 2 (fun _ : Region => H1Space)
  let lowerOrderVecL : H2SobolevVec →L[ℝ] H1Vec :=
    LinearMap.mkContinuous
      { toFun := fun v => WithLp.toLp 2 fun α => TauCeti.Wkp.lowerOrder 1 (v α)
        map_add' := fun v₁ v₂ => by
          refine PiLp.ext fun α => ?_
          change TauCeti.Wkp.lowerOrder 1 (v₁ α + v₂ α) =
            TauCeti.Wkp.lowerOrder 1 (v₁ α) + TauCeti.Wkp.lowerOrder 1 (v₂ α)
          rw [← TauCeti.Wkp.lowerOrderL_apply, ← TauCeti.Wkp.lowerOrderL_apply,
            ← TauCeti.Wkp.lowerOrderL_apply, map_add]
        map_smul' := fun r v => by
          refine PiLp.ext fun α => ?_
          change TauCeti.Wkp.lowerOrder 1 (r • v α) = r • TauCeti.Wkp.lowerOrder 1 (v α)
          rw [← TauCeti.Wkp.lowerOrderL_apply, ← TauCeti.Wkp.lowerOrderL_apply, map_smul] }
      1
      (fun v => by
        rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
          PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_le_sum fun α _ => ?_
        exact pow_le_pow_left₀ (norm_nonneg _) (TauCeti.Wkp.norm_lowerOrder_le 1 (v α)) 2)
  have hlower_inj : Function.Injective lowerOrderVecL := by
    intro v₁ v₂ h
    ext α
    have hα : TauCeti.Wkp.lowerOrder 1 (v₁ α) = TauCeti.Wkp.lowerOrder 1 (v₂ α) :=
      congrFun (congrArg WithLp.ofLp h) α
    exact TauCeti.Wkp.ext_lowerOrder 1 hα
  have hH2_sep : SeparableSpace H2SobolevSpace := by
    let jetMap : H2SobolevSpace → H1Space × Lp (ℝ →L[ℝ] ℝ) 2 mu01 := fun v =>
      (TauCeti.Wkp.lowerOrder 1 v, TauCeti.Wkp.iteratedGradient 1 v)
    let loL : H2SobolevSpace →L[ℝ] H1Space := TauCeti.Wkp.lowerOrderL 1
    let grL : H2SobolevSpace →L[ℝ] Lp (ℝ →L[ℝ] ℝ) 2 mu01 := TauCeti.Wkp.iteratedGradientL 1
    have hlo_cont : Continuous (fun v : H2SobolevSpace => TauCeti.Wkp.lowerOrder 1 v) := by
      have heq : (fun v : H2SobolevSpace => TauCeti.Wkp.lowerOrder 1 v) = loL :=
        funext fun v => (TauCeti.Wkp.lowerOrderL_apply 1 v).symm
      rw [heq]
      exact loL.continuous
    have hgr_cont : Continuous (fun v : H2SobolevSpace => TauCeti.Wkp.iteratedGradient 1 v) := by
      have heq : (fun v : H2SobolevSpace => TauCeti.Wkp.iteratedGradient 1 v) = grL :=
        funext fun v => (TauCeti.Wkp.iteratedGradientL_apply 1 v).symm
      rw [heq]
      exact grL.continuous
    have hjet_cont : Continuous jetMap := hlo_cont.prodMk hgr_cont
    have hjet_ind : Topology.IsInducing jetMap := by
      rw [Topology.isInducing_iff_nhds]
      intro v
      refine le_antisymm hjet_cont.continuousAt.tendsto.le_comap fun s hs => ?_
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hs
      refine Filter.mem_comap.2 ⟨Metric.ball (jetMap v) (ε / 2),
        Metric.ball_mem_nhds _ (half_pos hε), fun w hw => hball ?_⟩
      rw [Set.mem_preimage, Metric.mem_ball, Prod.dist_eq, dist_eq_norm, dist_eq_norm,
        max_lt_iff] at hw
      rw [Metric.mem_ball, dist_eq_norm]
      have hlo_sub : TauCeti.Wkp.lowerOrder 1 (w - v) =
          TauCeti.Wkp.lowerOrder 1 w - TauCeti.Wkp.lowerOrder 1 v := by
        rw [← TauCeti.Wkp.lowerOrderL_apply 1 (w - v),
          ← TauCeti.Wkp.lowerOrderL_apply 1 w,
          ← TauCeti.Wkp.lowerOrderL_apply 1 v]
        exact map_sub loL w v
      have hgr_sub : TauCeti.Wkp.iteratedGradient 1 (w - v) =
          TauCeti.Wkp.iteratedGradient 1 w - TauCeti.Wkp.iteratedGradient 1 v := by
        rw [← TauCeti.Wkp.iteratedGradientL_apply 1 (w - v),
          ← TauCeti.Wkp.iteratedGradientL_apply 1 w,
          ← TauCeti.Wkp.iteratedGradientL_apply 1 v]
        exact map_sub grL w v
      calc ‖w - v‖ ≤ ‖TauCeti.Wkp.lowerOrder 1 (w - v)‖ +
            ‖TauCeti.Wkp.iteratedGradient 1 (w - v)‖ :=
            TauCeti.Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 _
        _ = ‖TauCeti.Wkp.lowerOrder 1 w - TauCeti.Wkp.lowerOrder 1 v‖ +
              ‖TauCeti.Wkp.iteratedGradient 1 w - TauCeti.Wkp.iteratedGradient 1 v‖ := by
            rw [hlo_sub, hgr_sub]
        _ < ε / 2 + ε / 2 := add_lt_add hw.1 hw.2
        _ = ε := add_halves ε
    have _instSep_grad : SeparableSpace (Lp (ℝ →L[ℝ] ℝ) 2 mu01) :=
      separableSpace_lp_two_Ioo zero_lt_one
    have _instSC_prod : SecondCountableTopology (H1Space × Lp (ℝ →L[ℝ] ℝ) 2 mu01) :=
      UniformSpace.secondCountable_of_separable _
    have _instSC_H2S : SecondCountableTopology H2SobolevSpace :=
      hjet_ind.secondCountableTopology
    infer_instance
  let eH2 := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Region => H2SobolevSpace)
  have hH2Vec_sep : SeparableSpace H2SobolevVec :=
    eH2.symm.surjective.denseRange.separableSpace eH2.symm.continuous
  have hH2Vec_sc : SecondCountableTopology H2SobolevVec :=
    UniformSpace.secondCountable_of_separable H2SobolevVec
  let eH1 := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Region => H1Space)
  have hH1Vec_sep : SeparableSpace H1Vec :=
    eH1.symm.surjective.denseRange.separableSpace eH1.symm.continuous
  have hH1Vec_sc : SecondCountableTopology H1Vec :=
    UniformSpace.secondCountable_of_separable H1Vec
  let _instMS_H2 : MeasurableSpace H2SobolevVec := borel H2SobolevVec
  have _instBS_H2 : BorelSpace H2SobolevVec := ⟨rfl⟩
  let _instMS_H1 : MeasurableSpace H1Vec := borel H1Vec
  have _instBS_H1 : BorelSpace H1Vec := ⟨rfl⟩
  have hmeas_emb : MeasurableEmbedding lowerOrderVecL :=
    lowerOrderVecL.continuous.measurableEmbedding hlower_inj
  let projH1 : RegionProd C →L[ℝ] H1Vec :=
    LinearMap.mkContinuous
      { toFun := fun v => WithLp.toLp 2 fun α => (v α).val.1
        map_add' := fun v₁ v₂ => by ext α; rfl
        map_smul' := fun r v => by ext α; rfl }
      (Real.sqrt C.vNormMin⁻¹)
      (fun v => by
        let c := C.vNormMin
        have hc : 0 < c := C.vNormMin_pos
        rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), PiLp.norm_sq_eq_of_L2, mul_pow,
          Real.sq_sqrt (inv_nonneg.2 hc.le), PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
        refine Finset.sum_le_sum fun α _ => ?_
        have hlow := RegionSpace.lower_norm_sq (v α)
        rw [inv_mul_eq_div, le_div_iff₀ hc]
        simpa [mul_comm, c] using hlow)
  have huH2_aemeas : AEStronglyMeasurable uH2 μ := by
    have hcomp_ae : (fun t => lowerOrderVecL (uH2 t)) =ᵐ[μ]
        fun t => projH1 (TauCeti.EvolutionSpace.value U t) := by
      filter_upwards [huH2_spec] with t ht
      refine PiLp.ext fun α => ?_
      exact ht.1 α
    have hm1 : AEStronglyMeasurable (fun t => projH1 (TauCeti.EvolutionSpace.value U t)) μ :=
      projH1.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
    have hm2 : AEStronglyMeasurable (fun t => lowerOrderVecL (uH2 t)) μ :=
      hm1.congr hcomp_ae.symm
    exact (hmeas_emb.aemeasurable_comp_iff.1 hm2.aemeasurable).aestronglyMeasurable
  have huH2_bound_ae : ∀ᵐ t ∂μ,
      ‖uH2 t‖ ^ 2 ≤ C_ell * (2 * ‖S t‖ ^ 2 + 2 * ‖(dULp : ℝ → H2Space) t‖ ^ 2 + R ^ 2) := by
    filter_upwards [huH2_spec, hU_ae_R] with t ht1 ht2
    have hsub_sq : ‖S t - (dULp : ℝ → H2Space) t‖ ^ 2 ≤
        2 * ‖S t‖ ^ 2 + 2 * ‖(dULp : ℝ → H2Space) t‖ ^ 2 := by
      have h1 : ‖S t - (dULp : ℝ → H2Space) t‖ ≤ ‖S t‖ + ‖(dULp : ℝ → H2Space) t‖ :=
        norm_sub_le _ _
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖S t‖ - ‖(dULp : ℝ → H2Space) t‖)]
    have hU_sq : ‖TauCeti.EvolutionSpace.value U t‖ ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ht2 2
    calc ‖uH2 t‖ ^ 2 ≤ C_ell * (‖S t - (dULp : ℝ → H2Space) t‖ ^ 2 +
          ‖TauCeti.EvolutionSpace.value U t‖ ^ 2) := ht1.2
      _ ≤ C_ell * (2 * ‖S t‖ ^ 2 + 2 * ‖(dULp : ℝ → H2Space) t‖ ^ 2 + R ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add hsub_sq hU_sq) hC_ell.le
  have huH2_memLp : MemLp uH2 2 μ := by
    rw [memLp_two_iff_integrable_sq_norm huH2_aemeas]
    have hdom : Integrable (fun t =>
        C_ell * (2 * ‖S t‖ ^ 2 + 2 * ‖(dULp : ℝ → H2Space) t‖ ^ 2 + R ^ 2)) μ :=
      (((hS.norm.integrable_sq.const_mul 2).add
        ((Lp.memLp dULp).norm.integrable_sq.const_mul 2)).add
        (integrableOn_const measure_Ioo_lt_top.ne)).const_mul C_ell
    refine hdom.mono' (huH2_aemeas.norm.pow 2) ?_
    filter_upwards [huH2_bound_ae] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact ht
  have huH2_int_le : ∫ t in (0 : ℝ)..T, ‖uH2 t‖ ^ 2 ≤
      (K_H2 * (Real.sqrt (∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2) + ‖U₀‖)) ^ 2 := by
    have h1 : ∫ t in (0 : ℝ)..T, ‖uH2 t‖ ^ 2 ≤
        ∫ t in (0 : ℝ)..T,
          C_ell * (2 * ‖S t‖ ^ 2 + 2 * ‖(dULp : ℝ → H2Space) t‖ ^ 2 + R ^ 2) := by
      rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine integral_mono_ae (huH2_memLp.norm.integrable_sq) ?_ huH2_bound_ae
      exact (((hS.norm.integrable_sq.const_mul 2).add
        ((Lp.memLp dULp).norm.integrable_sq.const_mul 2)).add
        (integrableOn_const measure_Ioo_lt_top.ne)).const_mul C_ell
    have h2 : ∫ t in (0 : ℝ)..T,
        C_ell * (2 * ‖S t‖ ^ 2 + 2 * ‖(dULp : ℝ → H2Space) t‖ ^ 2 + R ^ 2) =
        C_ell * (2 * (∫ t in (0 : ℝ)..T, ‖S t‖ ^ 2) +
          2 * (∫ t in (0 : ℝ)..T, ‖(dULp : ℝ → H2Space) t‖ ^ 2) + T * R ^ 2) := by
      rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo,
        MeasureTheory.integral_const_mul,
        integral_add
          (f := fun t => 2 * ‖S t‖ ^ 2 + 2 * ‖(dULp : ℝ → H2Space) t‖ ^ 2)
          (g := fun _ => R ^ 2)
          ((hS.norm.integrable_sq.const_mul 2).add
            ((Lp.memLp dULp).norm.integrable_sq.const_mul 2))
          (integrableOn_const measure_Ioo_lt_top.ne),
        integral_add
          (f := fun t => 2 * ‖S t‖ ^ 2) (g := fun t => 2 * ‖(dULp : ℝ → H2Space) t‖ ^ 2)
          (hS.norm.integrable_sq.const_mul 2)
          ((Lp.memLp dULp).norm.integrable_sq.const_mul 2),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        setIntegral_const, Real.volume_real_Ioo_of_le hT.le, smul_eq_mul,
        intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
      ring
    rw [h2] at h1
    have h3 : C_ell * (2 * (∫ t in (0 : ℝ)..T, ‖S t‖ ^ 2) +
          2 * (∫ t in (0 : ℝ)..T, ‖(dULp : ℝ → H2Space) t‖ ^ 2) + T * R ^ 2) ≤
        (K_H2 * (Real.sqrt (∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2) + ‖U₀‖)) ^ 2 := by
      dsimp only [K_H2]
      rw [hR_sq, mul_pow, Real.sq_sqrt (by positivity), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC_ell.le
      have hdU_b : ∫ t in (0 : ℝ)..T, ‖(dULp : ℝ → H2Space) t‖ ^ 2 ≤
          C₁ * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2) := hR_sq ▸ hdU_int_le
      have hS_sq : Real.sqrt (∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2) ^ 2 =
          ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2 := Real.sq_sqrt hS_nn
      have hcross : 0 ≤ 2 * Real.sqrt (∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2) * ‖U₀‖ := by positivity
      have hsum_le : ‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2 ≤
          (Real.sqrt (∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2) + ‖U₀‖) ^ 2 := by
        nlinarith [hS_sq, hcross]
      have hS_le : ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2 ≤
          (Real.sqrt (∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2) + ‖U₀‖) ^ 2 := by
        nlinarith [sq_nonneg ‖U₀‖]
      calc 2 * (∫ t in (0 : ℝ)..T, ‖S t‖ ^ 2) +
            2 * (∫ t in (0 : ℝ)..T, ‖(dULp : ℝ → H2Space) t‖ ^ 2) +
            T * (C₁ * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2))
          ≤ 2 * (∫ t in (0 : ℝ)..T, ‖S t‖ ^ 2) +
              2 * (C₁ * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2)) +
              T * (C₁ * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2)) := by linarith
        _ ≤ 2 * (Real.sqrt (∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2) + ‖U₀‖) ^ 2 +
              2 * (C₁ * (Real.sqrt (∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2) + ‖U₀‖) ^ 2) +
              T * (C₁ * (Real.sqrt (∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2) + ‖U₀‖) ^ 2) := by
            have h1' := mul_le_mul_of_nonneg_left hS_le (by norm_num : (0 : ℝ) ≤ 2)
            have h2' := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsum_le hC₁.le) (by norm_num : (0 : ℝ) ≤ 2)
            have h3' := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsum_le hC₁.le) hT.le
            linarith
        _ = (2 + 2 * C₁ + T * C₁) *
              (Real.sqrt (∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2) + ‖U₀‖) ^ 2 := by ring
    exact h1.trans h3
  have huH2_sqrt : Real.sqrt (∫ t in (0 : ℝ)..T, ‖uH2 t‖ ^ 2) ≤
      K_H2 * (Real.sqrt (∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2) + ‖U₀‖) := by
    rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity),
      Real.sq_sqrt (intervalIntegral.integral_nonneg hT.le fun _ _ => sq_nonneg _)]
    exact huH2_int_le
  have hdU_sqrt : Real.sqrt (∫ t in (0 : ℝ)..T, ‖(dULp : ℝ → H2Space) t‖ ^ 2) ≤ R := by
    rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
      Real.sq_sqrt (intervalIntegral.integral_nonneg hT.le fun _ _ => sq_nonneg _)]
    exact hdU_int_le
  refine ⟨(dULp : ℝ → H2Space), uH2, Lp.memLp dULp, huH2_memLp, hdt_eq, ?_, ?_⟩
  · filter_upwards [huH2_spec] with t ht
    exact ht.1
  · dsimp only [C_tot]
    nlinarith

/-! ### Non-degenerate physical instantiation (`HeatExchangerCoeff.exampleCoeff`) -/

/-- Non-trivial boundary-compatible initial state $\hat{\mathbf{U}}_0 \in \mathcal{V}$ for
`HeatExchangerCoeff.exampleCoeff`:
$\hat{U}_{0,f}(x) = x$ (vanishing at $x = 0$), $\hat{U}_{0,s}(x) = 1$,
$\hat{U}_{0,g}(x) = 1 - x$ (vanishing at $x = 1$), and $\hat{U}_{0,p}(x) = 1$. -/
def exampleInitV : RegionProd HeatExchangerCoeff.exampleCoeff :=
  have : IsFiniteMeasure (volume.restrict (omega01 : Set ℝ)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  WithLp.toLp 2 fun α => match α with
    | .f => ⟨⟨TauCeti.W1p.intervalLiftL (p := 2) 0 1 (0, 1), by
        rw [mem_regionSubmodule_f_iff,
          TauCeti.W1p.intervalTraceL_intervalLiftL zero_lt_one (0, 1)]⟩⟩
    | .s => ⟨⟨TauCeti.W1p.const 1, mem_regionSubmodule_s _⟩⟩
    | .g => ⟨⟨TauCeti.W1p.intervalLiftL (p := 2) 0 1 (1, 0), by
        rw [mem_regionSubmodule_g_iff,
          TauCeti.W1p.intervalTraceL_intervalLiftL zero_lt_one (1, 0)]⟩⟩
    | .p => ⟨⟨TauCeti.W1p.const 1, mem_regionSubmodule_p _⟩⟩

/-- Concrete well-posedness and higher-regularity sanity check on `HeatExchangerCoeff.exampleCoeff`
with $T = 1$, non-zero boundary-compatible initial data `exampleInitV`, and time-varying shifted
source `shiftedSource HeatExchangerCoeff.exampleCoeff (fun _ t => t)`. -/
theorem exampleCoeff_wellPosed_and_regular :
    let C := HeatExchangerCoeff.exampleCoeff
    let S : ℝ → H2Space := shiftedSource C (fun _ t => t)
    ∃! U : TauCeti.EvolutionSpace (embedV C) 0 1,
      IsWeakSolution C 1 zero_lt_one S (embedV C exampleInitV) U ∧
      ∃ (dU : ℝ → H2Space) (uH2 : ℝ → H2SobolevVec),
        MemLp dU 2 (volume.restrict (Ioo (0 : ℝ) 1)) ∧
        MemLp uH2 2 (volume.restrict (Ioo (0 : ℝ) 1)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), ∀ α : Region,
          TauCeti.Wkp.lowerOrder 1 (uH2 t α) = (TauCeti.EvolutionSpace.value U t α).val.1) := by
  let C := HeatExchangerCoeff.exampleCoeff
  let S : ℝ → H2Space := shiftedSource C (fun _ t => t)
  let eH2 := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Region => L2Space)
  have : NeZero mu01 := ⟨by change volume.restrict (Ioo (0 : ℝ) 1) ≠ 0; simp⟩
  have hS_cont : Continuous S := by
    refine eH2.symm.continuous.comp (continuous_pi fun α => ?_)
    -- `shiftedSource` is continuous in `t` because `S_raw _ t = t` enters affinely
    have hdiff : ∀ t₁ t₂ : ℝ, ‖S t₁ α - S t₂ α‖ ≤ |t₁ - t₂| := by
      intro t₁ t₂
      have hae : (S t₁ α - S t₂ α : ℝ → ℝ) =ᵐ[mu01] fun _ => t₁ - t₂ := by
        filter_upwards [(memLp_shiftedSourceFun C (fun _ t => t) t₁ α).coeFn_toLp,
          (memLp_shiftedSourceFun C (fun _ t => t) t₂ α).coeFn_toLp] with x h1 h2
        have e1 : S t₁ α x = shiftedSourceFun C (fun _ t => t) t₁ α x := h1
        have e2 : S t₂ α x = shiftedSourceFun C (fun _ t => t) t₂ α x := h2
        rw [Pi.sub_apply, e1, e2]
        cases α
        · change (-C.inletFluid * C.exchange 0 x + t₁) -
            (-C.inletFluid * C.exchange 0 x + t₂) = t₁ - t₂; ring
        · change (C.inletFluid * C.exchange 1 x + C.inletGas * C.exchange 2 x + t₁) -
            (C.inletFluid * C.exchange 1 x + C.inletGas * C.exchange 2 x + t₂) = t₁ - t₂; ring
        · change (-C.inletGas * (C.exchange 3 x + C.exchange 4 x) + t₁) -
            (-C.inletGas * (C.exchange 3 x + C.exchange 4 x) + t₂) = t₁ - t₂; ring
        · change (C.inletGas * C.exchange 5 x + t₁) -
            (C.inletGas * C.exchange 5 x + t₂) = t₁ - t₂; ring
      have heq : S t₁ α - S t₂ α = Lp.const 2 mu01 (t₁ - t₂) := by
        apply Lp.ext
        filter_upwards [Lp.coeFn_sub (S t₁ α) (S t₂ α), hae,
          Lp.coeFn_const 2 mu01 (t₁ - t₂)] with x hsub h1 h2
        rw [hsub, h1, h2]
        rfl
      have hnorm : ‖Lp.const (p := 2) (μ := mu01) (t₁ - t₂)‖ =
          ‖t₁ - t₂‖ * mu01.real Set.univ ^ (1 / (2 : ℝ≥0∞).toReal) :=
        Lp.norm_const (p := 2) (μ := mu01) (t₁ - t₂) (by norm_num)
      rw [heq, hnorm]
      have hmu : mu01.real Set.univ = 1 := by
        change (volume.restrict (Ioo (0 : ℝ) 1)).real Set.univ = 1
        simp
      rw [hmu]
      simp [Real.norm_eq_abs]
    refine Metric.continuous_iff.2 fun t ε hε => ⟨ε, hε, fun s hs => ?_⟩
    rw [dist_eq_norm]
    exact (hdiff s t).trans_lt (by simpa [Real.dist_eq] using hs)
  have hS_memLp : MemLp S 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    continuousOn_Icc_memLp_Ioo hS_cont.continuousOn
  obtain ⟨U, hU, huniq⟩ := existsUnique_weakSolution C zero_lt_one hS_memLp (embedV C exampleInitV)
  obtain ⟨_, _, hreg⟩ := gain_of_regularity C HeatExchangerCoeff.exampleCoeff_diff_contDiffOn
    zero_lt_one
  obtain ⟨dU, uH2, hdU, huH2, _, hlo, _⟩ := hreg hS_memLp exampleInitV hU
  exact ⟨U, ⟨hU, dU, uH2, hdU, huH2, hlo⟩, fun V hV => huniq V hV.1⟩

end Papers.arxiv_2505_06623
