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

public import Papers.arxiv_2505_06623.Regularity
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Galerkin limit passage for $L^\infty(0,T;\mathcal{V}) \cap H^1(0,T;\mathbb{H}_2)$ regularity

This file formalizes the weak-compactness limit passage as $m \to \infty$ in Section 5 of Kouma
et al., *Analysis of the weak formulation of a coupled nonlinear parabolic system modeling a heat
exchanger* (`arXiv:2505.06623`): for continuous forcing $\mathbb{S} \in C(\mathbb{R};\mathbb{H}_2)$
and initial data $\hat{\mathbf{U}}_0 \in \mathcal{V}$, passing to a weakly convergent subsequence
of the Galerkin approximations $\hat{\mathbf{U}}^m$ transfers the uniform
$L^\infty(0,T;\mathcal{V}) \cap H^1(0,T;\mathbb{H}_2)$ energy bound `(5.2)` (`\label{e37}`) to
the unique weak solution $\hat{\mathbf{U}}$.

## Main declarations

* `Papers.«arxiv-2505.06623».galerkin_limit_regularity_continuous`: $L^\infty(0,T;\mathcal{V})$
  and $H^1(0,T;\mathbb{H}_2)$ regularity estimate for continuous forcing via Galerkin compactness.

## Source correspondence

* Section 5 (`kouma_projet2.tex`, lines 714–737): weak limit passage from `(5.2)` (`\label{e37}`)
  to $\hat{\mathbf{U}} \in L^\infty(0,T;\mathcal{V})$ and
  $\partial_t \hat{\mathbf{U}} \in L^2(0,T;\mathbb{H}_2)$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter intervalIntegral TopologicalSpace
open scoped InnerProductSpace ENNReal ContDiff Topology

namespace Papers.arxiv_2505_06623

/-- Sequential weak compactness of norm-bounded sequences in separable real Hilbert spaces. -/
theorem exists_subseq_weak_tendsto {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
    (x : ℕ → E) {M : ℝ} (hM : ∀ n, ‖x n‖ ≤ M) :
    ∃ (xLim : E) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ y : E, Tendsto (fun k => ⟪x (φ k), y⟫_ℝ) atTop (𝓝 ⟪xLim, y⟫_ℝ) := by
  let toW : E → WeakDual ℝ E := fun z => StrongDual.toWeakDual (InnerProductSpace.toDual ℝ E z)
  have hmem : ∀ n,
      toW (x n) ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) M := by
    intro n
    simp only [toW, Set.mem_preimage, StrongDual.toStrongDual_toWeakDual, Metric.mem_closedBall,
      dist_zero_right, LinearIsometryEquiv.norm_map]
    exact hM n
  obtain ⟨wLim, _, φ, hφ_mono, hφ_tendsto⟩ :=
    (WeakDual.isSeqCompact_closedBall ℝ E (0 : StrongDual ℝ E) M) hmem
  let xLim : E := (InnerProductSpace.toDual ℝ E).symm wLim.toStrongDual
  refine ⟨xLim, φ, hφ_mono, fun y => ?_⟩
  have heval := (WeakDual.eval_continuous y).continuousAt.tendsto.comp hφ_tendsto
  have hlim : wLim y = ⟪xLim, y⟫_ℝ := by
    simp [xLim, WeakDual.toStrongDual_apply, InnerProductSpace.toDual_symm_apply]
  rwa [hlim] at heval

/-- Weak lower semicontinuity of the Hilbert norm along a weakly convergent subsequence. -/
theorem weak_limit_norm_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x : ℕ → E} {xLim : E} {φ : ℕ → ℕ}
    (hweak : ∀ y : E, Tendsto (fun k => ⟪x (φ k), y⟫_ℝ) atTop (𝓝 ⟪xLim, y⟫_ℝ))
    {M : ℝ} (hM : ∀ n, ‖x n‖ ≤ M) :
    ‖xLim‖ ≤ M := by
  have hM0 : 0 ≤ M := (norm_nonneg (x 0)).trans (hM 0)
  have hlim : Tendsto (fun k => ⟪x (φ k), xLim⟫_ℝ) atTop (𝓝 (‖xLim‖ ^ 2)) := by
    simpa [real_inner_self_eq_norm_sq] using hweak xLim
  have hle : ‖xLim‖ ^ 2 ≤ M * ‖xLim‖ := by
    refine le_of_tendsto' hlim fun k => ?_
    calc ⟪x (φ k), xLim⟫_ℝ ≤ ‖x (φ k)‖ * ‖xLim‖ := real_inner_le_norm _ _
      _ ≤ M * ‖xLim‖ := mul_le_mul_of_nonneg_right (hM (φ k)) (norm_nonneg _)
  nlinarith [norm_nonneg xLim, hM0]

/-- Pointwise a.e. norm bound in $L^2(0,T;V)$ from testing against $L^2(0,T;V)$ elements. -/
theorem ae_norm_le_of_inner_le_integral_norm {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {T R : ℝ} (hR : 0 ≤ R)
    (u : Lp V 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hbound : ∀ g : Lp V 2 (volume.restrict (Ioo (0 : ℝ) T)),
      ⟪u, g⟫_ℝ ≤ R * ∫ t in Ioo (0 : ℝ) T, ‖g t‖) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), ‖u t‖ ≤ R := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  let A : Set ℝ := {t | R < ‖u t‖}
  have hA_meas : MeasurableSet A :=
    measurableSet_lt measurable_const (Lp.stronglyMeasurable u).norm.measurable
  let gFun : ℝ → V := A.indicator (u : ℝ → V)
  have hg_memLp : MemLp gFun 2 μ := (Lp.memLp u).indicator hA_meas.nullMeasurableSet
  let g : Lp V 2 μ := hg_memLp.toLp gFun
  have hinner : ⟪u, g⟫_ℝ = ∫ t in A, ‖u t‖ ^ 2 ∂μ := by
    rw [L2.inner_def, ← MeasureTheory.integral_indicator hA_meas]
    refine integral_congr_ae ?_
    filter_upwards [hg_memLp.coeFn_toLp] with t ht
    rw [ht]; by_cases htA : t ∈ A <;> simp [gFun, htA]
  have hrhs : R * ∫ t in Ioo (0 : ℝ) T, ‖g t‖ = ∫ t in A, R * ‖u t‖ ∂μ := by
    change R * ∫ t, ‖g t‖ ∂μ = _
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_indicator hA_meas]
    refine integral_congr_ae ?_
    filter_upwards [hg_memLp.coeFn_toLp] with t ht
    rw [ht]; by_cases htA : t ∈ A <;> simp [gFun, htA]
  have hb := hbound g
  rw [hinner, hrhs] at hb
  have hdiff_nn : ∀ t ∈ A, 0 ≤ ‖u t‖ ^ 2 - R * ‖u t‖ := fun t htA => by
    have : R < ‖u t‖ := htA; nlinarith [norm_nonneg (u t)]
  have hint_pos : IntegrableOn (fun t => ‖u t‖ ^ 2 - R * ‖u t‖) A μ :=
    (Lp.memLp u).norm.integrable_sq.integrableOn.sub
      (((Lp.memLp u).integrable one_le_two).norm.const_mul R).integrableOn
  have hint_le : ∫ t in A, (‖u t‖ ^ 2 - R * ‖u t‖) ∂μ ≤ 0 := by
    rw [integral_sub (Lp.memLp u).norm.integrable_sq.integrableOn
      (((Lp.memLp u).integrable one_le_two).norm.const_mul R).integrableOn]
    linarith
  have hae_zero : ∀ᵐ t ∂μ.restrict A, ‖u t‖ ^ 2 - R * ‖u t‖ = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae ((ae_restrict_iff' hA_meas).2 (ae_of_all _ hdiff_nn))
      hint_pos).1 (le_antisymm hint_le (setIntegral_nonneg hA_meas hdiff_nn))
  have hμA : μ A = 0 := by
    by_contra hne
    have hsub : {t | ¬(t ∈ A → ‖u t‖ ^ 2 - R * ‖u t‖ = 0)} = A := by
      ext t; simp only [Set.mem_ofPred_eq, not_imp]
      exact ⟨fun h => h.1, fun htA => ⟨htA, by have : R < ‖u t‖ := htA; nlinarith⟩⟩
    have hae' : ∀ᵐ t ∂μ, t ∈ A → ‖u t‖ ^ 2 - R * ‖u t‖ = 0 :=
      (ae_restrict_iff' hA_meas).1 hae_zero
    rw [ae_iff, hsub] at hae'; exact hne hae'
  dsimp only [μ] at hμA
  rw [ae_iff]; simpa [A, not_le] using hμA

/-- Separability of $L^2((0,T); E)$ for separable Banach spaces $E$. -/
theorem separableSpace_lp_two_Ioo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SeparableSpace E] {T : ℝ} (hT : 0 < T) :
    SeparableSpace (Lp E 2 (volume.restrict (Ioo (0 : ℝ) T))) := by
  have : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  let K := Icc (0 : ℝ) T
  let ν : Measure K := (volume : Measure ℝ).comap Subtype.val
  let μK : Measure ℝ := volume.restrict K
  have hmp_val : MeasurePreserving (Subtype.val : K → ℝ) ν μK :=
    ⟨measurable_subtype_coe,
      ((MeasurableEmbedding.subtype_coe measurableSet_Icc).map_comap volume).trans
        (by rw [Subtype.range_coe])⟩
  have hmp_proj : MeasurePreserving (projIcc 0 T hT.le) μK ν := by
    refine ⟨continuous_projIcc.measurable, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply continuous_projIcc.measurable hs,
      (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,
      Measure.restrict_apply (continuous_projIcc.measurable hs)]
    congr 1; ext x
    simp only [mem_inter_iff, mem_preimage, mem_image, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨hx, hK⟩ => ⟨hK, by simpa [projIcc_of_mem hT.le hK] using hx⟩,
      fun ⟨hK, hx⟩ => ⟨by simpa [projIcc_of_mem hT.le hK] using hx, hK⟩⟩
  have hfg : (Subtype.val : K → ℝ) ∘ projIcc 0 T hT.le =ᵐ[μK] id := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simp [projIcc_of_mem hT.le ht]
  have hfin_ν : IsFiniteMeasure ν :=
    ⟨by
      rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply, Set.image_univ,
        Subtype.range_coe]
      exact measure_Icc_lt_top (μ := (volume : Measure ℝ))⟩
  have hdense : DenseRange (ContinuousMap.toLp 2 ν ℝ : C(K, E) →L[ℝ] Lp E 2 ν) :=
    ContinuousMap.toLp_denseRange E ν ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have hsep_ν : SeparableSpace (Lp E 2 ν) :=
    hdense.separableSpace (ContinuousMap.toLp 2 ν ℝ).continuous
  let e : Lp E 2 μK ≃ₗᵢ[ℝ] Lp E 2 ν := Lp.compMeasurePreservingₗᵢEquiv ℝ hmp_val hmp_proj hfg
  have hsep_μK : SeparableSpace (Lp E 2 μK) :=
    e.symm.surjective.denseRange.separableSpace e.symm.continuous
  have hμ_eq : volume.restrict (Ioo (0 : ℝ) T) = μK := Measure.restrict_congr_set Ioo_ae_eq_Icc
  rwa [hμ_eq]

/-- Functions continuous on $[0,T]$ belong to $L^2((0,T); E)$. -/
theorem continuousOn_Icc_memLp_Ioo {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {f : ℝ → E} (hf : ContinuousOn f (Icc (0 : ℝ) T)) :
    MemLp f 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hmeas : AEStronglyMeasurable f (volume.restrict (Ioo (0 : ℝ) T)) :=
    (hf.aestronglyMeasurable_of_isCompact isCompact_Icc measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  refine MemLp.of_bound hmeas M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hM t (Ioo_subset_Icc_self ht)

/-- Cauchy-Schwarz inequality $\int \|u(t)\|\,\|v(t)\|\,d\mu \le \|u\|_{L^2}\|v\|_{L^2}$. -/
theorem l2_integral_norm_mul_le {E : Type*} [NormedAddCommGroup E]
    {μ : Measure ℝ} (u v : Lp E 2 μ) :
    ∫ t, ‖u t‖ * ‖v t‖ ∂μ ≤ ‖u‖ * ‖v‖ := by
  have hu_sq : Integrable (fun t => ‖u t‖ ^ 2) μ := (Lp.memLp u).norm.integrable_sq
  have hv_sq : Integrable (fun t => ‖v t‖ ^ 2) μ := (Lp.memLp v).norm.integrable_sq
  have huv : Integrable (fun t => ‖u t‖ * ‖v t‖) μ :=
    (Lp.memLp u).norm.integrable_mul (Lp.memLp v).norm
  have hnn0 : (0 : ℝ) ≤ ∫ t, (‖v‖ * ‖u t‖ - ‖u‖ * ‖v t‖) ^ 2 ∂μ :=
    integral_nonneg fun _ => sq_nonneg _
  have hnn : (0 : ℝ) ≤ ∫ t, ((‖v‖ ^ 2 * ‖u t‖ ^ 2 - 2 * ‖u‖ * ‖v‖ * (‖u t‖ * ‖v t‖)) +
      ‖u‖ ^ 2 * ‖v t‖ ^ 2) ∂μ :=
    hnn0.trans_eq (integral_congr_ae (ae_of_all _ fun t => by ring))
  have h1 : Integrable (fun t => ‖v‖ ^ 2 * ‖u t‖ ^ 2 - 2 * ‖u‖ * ‖v‖ * (‖u t‖ * ‖v t‖)) μ :=
    (hu_sq.const_mul _).sub (huv.const_mul _)
  rw [integral_add h1 (hv_sq.const_mul _),
    integral_sub (hu_sq.const_mul _) (huv.const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul,
    Lp.integral_norm_sq_eq_norm_sq u, Lp.integral_norm_sq_eq_norm_sq v] at hnn
  rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hu_pos
  · have hae0 : ∀ᵐ t ∂μ, u t = 0 := (Lp.eq_zero_iff_ae_eq_zero).1 (norm_eq_zero.1 hu0.symm)
    rw [← hu0, zero_mul, integral_eq_zero_of_ae (hae0.mono fun t ht => by simp [ht])]
  · rcases eq_or_lt_of_le (norm_nonneg v) with hv0 | hv_pos
    · have hae0 : ∀ᵐ t ∂μ, v t = 0 := (Lp.eq_zero_iff_ae_eq_zero).1 (norm_eq_zero.1 hv0.symm)
      rw [← hv0, mul_zero, integral_eq_zero_of_ae (hae0.mono fun t ht => by simp [ht])]
    · have hprod : 0 < 2 * ‖u‖ * ‖v‖ := by positivity
      nlinarith

private theorem integrable_coupledOp_smul (C : HeatExchangerCoeff) {T : ℝ}
    (uLim : Lp (RegionProd C) 2 (volume.restrict (Ioo (0 : ℝ) T)))
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (w : RegionProd C) :
    Integrable (fun t => coupledOp C (uLim t) (ψ t • w)) (volume.restrict (Ioo (0 : ℝ) T)) := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  have hm1 : MemLp (fun t => ψ t • w) 2 μ :=
    continuousOn_Icc_memLp_Ioo (hψ.continuous.smul continuous_const).continuousOn
  have h_lin : AEStronglyMeasurable (fun t => coupledOp C (uLim t) w) μ :=
    ((ContinuousLinearMap.apply ℝ ℝ w).comp (coupledOp C)).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable uLim)
  have hm : AEStronglyMeasurable (fun t => coupledOp C (uLim t) (ψ t • w)) μ :=
    (hψ.continuous.aestronglyMeasurable.mul h_lin).congr
      (ae_of_all _ fun t => by simp [map_smul, smul_eq_mul])
  exact (((Lp.memLp uLim).norm.integrable_mul hm1.norm).const_mul ‖coupledOp C‖).mono' hm
    (ae_of_all _ fun t => ((coupledOp C).le_opNorm₂ _ _).trans_eq (mul_assoc _ _ _))

private theorem integrable_inner_embedV_deriv_smul (C : HeatExchangerCoeff) {T : ℝ}
    (uLim : Lp (RegionProd C) 2 (volume.restrict (Ioo (0 : ℝ) T)))
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (w : RegionProd C) :
    Integrable (fun t => ⟪embedV C (uLim t), embedV C (deriv ψ t • w)⟫_ℝ)
      (volume.restrict (Ioo (0 : ℝ) T)) := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  have hm2 : MemLp (fun t => deriv ψ t • w) 2 μ :=
    continuousOn_Icc_memLp_Ioo ((hψ.continuous_deriv le_rfl).smul continuous_const).continuousOn
  have h_lin : AEStronglyMeasurable (fun t => ⟪embedV C (uLim t), embedV C w⟫_ℝ) μ :=
    (((innerSL ℝ (embedV C w)).comp (embedV C)).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable uLim)).congr (ae_of_all _ fun t => by simp [real_inner_comm])
  have hm : AEStronglyMeasurable (fun t => ⟪embedV C (uLim t), embedV C (deriv ψ t • w)⟫_ℝ) μ :=
    ((hψ.continuous_deriv le_rfl).aestronglyMeasurable.mul h_lin).congr
      (ae_of_all _ fun t => by simp [map_smul, inner_smul_right])
  refine (((Lp.memLp uLim).norm.integrable_mul hm2.norm).const_mul (‖embedV C‖ ^ 2)).mono' hm
    (ae_of_all _ fun t => ?_)
  have h1 := norm_inner_le_norm (𝕜 := ℝ) (embedV C (uLim t)) (embedV C (deriv ψ t • w))
  have h2 : ‖embedV C (uLim t)‖ ≤ ‖embedV C‖ * ‖uLim t‖ := (embedV C).le_opNorm _
  have h3 : ‖embedV C (deriv ψ t • w)‖ ≤ ‖embedV C‖ * ‖deriv ψ t • w‖ := (embedV C).le_opNorm _
  dsimp only [Pi.mul_apply]
  rw [sq, mul_mul_mul_comm]
  exact h1.trans (mul_le_mul h2 h3 (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

private theorem integrable_inner_dLim_smul (C : HeatExchangerCoeff) {T : ℝ}
    (dLim : Lp H2Space 2 (volume.restrict (Ioo (0 : ℝ) T)))
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (w : RegionProd C) :
    Integrable (fun t => ⟪dLim t, embedV C (ψ t • w)⟫_ℝ) (volume.restrict (Ioo (0 : ℝ) T)) := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  have hm1 : MemLp (fun t => ψ t • w) 2 μ :=
    continuousOn_Icc_memLp_Ioo (hψ.continuous.smul continuous_const).continuousOn
  refine (((Lp.memLp dLim).norm.integrable_mul hm1.norm).const_mul ‖embedV C‖).mono' ?_
    (ae_of_all _ fun t => by
      have h1 := norm_inner_le_norm (𝕜 := ℝ) (dLim t) (embedV C (ψ t • w))
      have h2 : ‖embedV C (ψ t • w)‖ ≤ ‖embedV C‖ * ‖ψ t • w‖ := (embedV C).le_opNorm _
      dsimp only [Pi.mul_apply]
      rw [mul_left_comm]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)))
  exact (Lp.aestronglyMeasurable dLim).inner (𝕜 := ℝ)
    ((embedV C).continuous.comp_aestronglyMeasurable hm1.aestronglyMeasurable)

/-- Extending the weak variational identities from basis elements to all $v \in \mathcal{V}$. -/
private theorem weakForm_extend_const (C : HeatExchangerCoeff)
    (B : JointGalerkinBasis C) {T : ℝ} (hT : 0 < T)
    {S : ℝ → H2Space} (hS : Continuous S) (U₀ : RegionProd C)
    (uLim : Lp (RegionProd C) 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (dLim : Lp H2Space 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hvar_basis : ∀ (ψ : ℝ → ℝ), ContDiff ℝ 1 ψ → ψ T = 0 →
      ∀ (α : Region) (i : ℕ),
        (∫ t in Ioo (0 : ℝ) T,
          (coupledOp C (uLim t) (ψ t • singleV C α (B.eigvec α i)) -
            ⟪embedV C (uLim t), embedV C (deriv ψ t • singleV C α (B.eigvec α i))⟫_ℝ)) =
        (∫ t in Ioo (0 : ℝ) T,
          ((embedV C).gelfandDual (S t)) (ψ t • singleV C α (B.eigvec α i))) +
          ⟪embedV C U₀, embedV C (ψ 0 • singleV C α (B.eigvec α i))⟫_ℝ ∧
        (∫ t in Ioo (0 : ℝ) T,
          (⟪dLim t, embedV C (ψ t • singleV C α (B.eigvec α i))⟫_ℝ +
            ⟪embedV C (uLim t), embedV C (deriv ψ t • singleV C α (B.eigvec α i))⟫_ℝ)) =
        -⟪embedV C U₀, embedV C (ψ 0 • singleV C α (B.eigvec α i))⟫_ℝ) :
    ∀ (ψ : ℝ → ℝ), ContDiff ℝ 1 ψ → ψ T = 0 →
      ∀ (v : RegionProd C),
        (∫ t in Ioo (0 : ℝ) T,
          (coupledOp C (uLim t) (ψ t • v) -
            ⟪embedV C (uLim t), embedV C (deriv ψ t • v)⟫_ℝ)) =
        (∫ t in Ioo (0 : ℝ) T, ((embedV C).gelfandDual (S t)) (ψ t • v)) +
          ⟪embedV C U₀, embedV C (ψ 0 • v)⟫_ℝ ∧
        (∫ t in Ioo (0 : ℝ) T,
          (⟪dLim t, embedV C (ψ t • v)⟫_ℝ +
            ⟪embedV C (uLim t), embedV C (deriv ψ t • v)⟫_ℝ)) =
        -⟪embedV C U₀, embedV C (ψ 0 • v)⟫_ℝ := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  let fDual : ℝ → DualRegionProd C := fun t => (embedV C).gelfandDual (S t)
  intro ψ hψ hψT
  let M1 : ℝ := sSup ((fun t => |ψ t|) '' Icc 0 T)
  let M2 : ℝ := sSup ((fun t => |deriv ψ t|) '' Icc 0 T)
  let Mf : ℝ := sSup ((fun t => ‖fDual t‖ * |ψ t|) '' Icc 0 T)
  have hM1 : ∀ t ∈ Icc (0 : ℝ) T, |ψ t| ≤ M1 := fun t ht =>
    le_csSup (isCompact_Icc.image_of_continuousOn hψ.continuous.norm.continuousOn).bddAbove
      ⟨t, ht, by simp⟩
  have hM2 : ∀ t ∈ Icc (0 : ℝ) T, |deriv ψ t| ≤ M2 := fun t ht =>
    le_csSup (isCompact_Icc.image_of_continuousOn
      (hψ.continuous_deriv le_rfl).norm.continuousOn).bddAbove ⟨t, ht, by simp⟩
  have hMf : ∀ t ∈ Icc (0 : ℝ) T, ‖fDual t‖ * |ψ t| ≤ Mf := fun t ht =>
    le_csSup (isCompact_Icc.image_of_continuousOn
      (((embedV C).gelfandDual.continuous.comp hS).norm.mul
        hψ.continuous.norm).continuousOn).bddAbove ⟨t, ht, by simp⟩
  have hM1_nn : 0 ≤ M1 := (abs_nonneg _).trans (hM1 0 (left_mem_Icc.2 hT.le))
  have hM2_nn : 0 ≤ M2 := (abs_nonneg _).trans (hM2 0 (left_mem_Icc.2 hT.le))
  have hMf_nn : 0 ≤ Mf :=
    (mul_nonneg (norm_nonneg _) (abs_nonneg _)).trans (hMf 0 (left_mem_Icc.2 hT.le))
  have hconst_T : (μ Set.univ ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal = Real.sqrt T := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    simp only [μ, MeasurableSet.univ, Measure.restrict_apply, univ_inter, Real.volume_Ioo,
      sub_zero, h2]
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hT.le, Real.sqrt_eq_rpow]
    norm_num
  have hint_u : ∫ t in Ioo (0 : ℝ) T, ‖uLim t‖ ≤ Real.sqrt T * ‖uLim‖ := by
    have h1 := Lp.integral_norm_le_mul_norm uLim
    rwa [hconst_T] at h1
  have hint_d : ∫ t in Ioo (0 : ℝ) T, ‖dLim t‖ ≤ Real.sqrt T * ‖dLim‖ := by
    have h1 := Lp.integral_norm_le_mul_norm dLim
    rwa [hconst_T] at h1
  have hi_A : ∀ w : RegionProd C, Integrable (fun t => coupledOp C (uLim t) (ψ t • w)) μ :=
    fun w => integrable_coupledOp_smul C uLim hψ w
  have hi_dt_u : ∀ w : RegionProd C,
      Integrable (fun t => ⟪embedV C (uLim t), embedV C (deriv ψ t • w)⟫_ℝ) μ :=
    fun w => integrable_inner_embedV_deriv_smul C uLim hψ w
  have hi_d : ∀ w : RegionProd C,
      Integrable (fun t => ⟪dLim t, embedV C (ψ t • w)⟫_ℝ) μ :=
    fun w => integrable_inner_dLim_smul C dLim hψ w
  have hi_f : ∀ w : RegionProd C, Integrable (fun t => fDual t (ψ t • w)) μ := fun w => by
    have h_lin : Continuous (fun t => fDual t w) :=
      ((ContinuousLinearMap.apply ℝ ℝ w).comp (embedV C).gelfandDual).continuous.comp hS
    have hcont : Continuous (fun t => fDual t (ψ t • w)) :=
      (hψ.continuous.mul h_lin).congr fun t => by simp [map_smul, smul_eq_mul]
    exact (hcont.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  let LHS₁ : RegionProd C →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun v => ∫ t in Ioo (0 : ℝ) T,
          (coupledOp C (uLim t) (ψ t • v) - ⟪embedV C (uLim t), embedV C (deriv ψ t • v)⟫_ℝ)
        map_add' := fun v₁ v₂ => by
          have hadd :
              (∫ t in Ioo (0 : ℝ) T,
                ((coupledOp C (uLim t) (ψ t • v₁) -
                    ⟪embedV C (uLim t), embedV C (deriv ψ t • v₁)⟫_ℝ) +
                  (coupledOp C (uLim t) (ψ t • v₂) -
                    ⟪embedV C (uLim t), embedV C (deriv ψ t • v₂)⟫_ℝ))) =
              (∫ t in Ioo (0 : ℝ) T,
                (coupledOp C (uLim t) (ψ t • v₁) -
                  ⟪embedV C (uLim t), embedV C (deriv ψ t • v₁)⟫_ℝ)) +
              (∫ t in Ioo (0 : ℝ) T,
                (coupledOp C (uLim t) (ψ t • v₂) -
                  ⟪embedV C (uLim t), embedV C (deriv ψ t • v₂)⟫_ℝ)) :=
            MeasureTheory.integral_add ((hi_A v₁).sub (hi_dt_u v₁)) ((hi_A v₂).sub (hi_dt_u v₂))
          refine (MeasureTheory.integral_congr_ae (ae_of_all _ fun t => ?_)).trans hadd
          simp only [smul_add, map_add, inner_add_right]; ring
        map_smul' := fun r v => by
          simp only [RingHom.id_apply, smul_eq_mul]
          have hsm :
              (∫ t in Ioo (0 : ℝ) T,
                r * (coupledOp C (uLim t) (ψ t • v) -
                  ⟪embedV C (uLim t), embedV C (deriv ψ t • v)⟫_ℝ)) =
              r * ∫ t in Ioo (0 : ℝ) T,
                (coupledOp C (uLim t) (ψ t • v) -
                  ⟪embedV C (uLim t), embedV C (deriv ψ t • v)⟫_ℝ) :=
            MeasureTheory.integral_const_mul r _
          refine (MeasureTheory.integral_congr_ae (ae_of_all _ fun t => ?_)).trans hsm
          simp only [smul_comm (ψ t) r, smul_comm (deriv ψ t) r, map_smul,
            inner_smul_right, smul_eq_mul]; ring }
      ((‖coupledOp C‖ * M1 + ‖embedV C‖ ^ 2 * M2) * Real.sqrt T * ‖uLim‖)
      (fun v => by
        rw [Real.norm_eq_abs]
        let C₁ := (‖coupledOp C‖ * M1 + ‖embedV C‖ ^ 2 * M2) * ‖v‖
        have hC₁_nn : 0 ≤ C₁ :=
          mul_nonneg (add_nonneg (mul_nonneg (norm_nonneg _) hM1_nn)
            (mul_nonneg (sq_nonneg _) hM2_nn)) (norm_nonneg _)
        calc |∫ t in Ioo (0 : ℝ) T,
              (coupledOp C (uLim t) (ψ t • v) -
                ⟪embedV C (uLim t), embedV C (deriv ψ t • v)⟫_ℝ)|
            ≤ ∫ t in Ioo (0 : ℝ) T,
              ‖coupledOp C (uLim t) (ψ t • v) -
                ⟪embedV C (uLim t), embedV C (deriv ψ t • v)⟫_ℝ‖ := abs_integral_le_integral_abs
          _ ≤ ∫ t in Ioo (0 : ℝ) T, C₁ * ‖uLim t‖ := by
              refine integral_mono_ae ((hi_A v).sub (hi_dt_u v)).norm
                (((Lp.memLp uLim).integrable one_le_two).norm.const_mul C₁) ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
              have htc := Ioo_subset_Icc_self ht
              have h1 : ‖coupledOp C (uLim t) (ψ t • v)‖ ≤
                  ‖coupledOp C‖ * ‖uLim t‖ * (M1 * ‖v‖) := by
                have h1a : ‖coupledOp C (uLim t) (ψ t • v)‖ ≤
                    ‖coupledOp C‖ * ‖uLim t‖ * (|ψ t| * ‖v‖) := by
                  simpa only [norm_smul, Real.norm_eq_abs] using
                    (coupledOp C).le_opNorm₂ (uLim t) (ψ t • v)
                exact h1a.trans (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (hM1 t htc) (norm_nonneg _))
                  (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
              have h2 : ‖⟪embedV C (uLim t), embedV C (deriv ψ t • v)⟫_ℝ‖ ≤
                  (‖embedV C‖ * ‖uLim t‖) * (‖embedV C‖ * (M2 * ‖v‖)) := by
                have ha := norm_inner_le_norm (𝕜 := ℝ)
                  (embedV C (uLim t)) (embedV C (deriv ψ t • v))
                have hb : ‖embedV C (uLim t)‖ ≤ ‖embedV C‖ * ‖uLim t‖ := (embedV C).le_opNorm _
                have hc : ‖embedV C (deriv ψ t • v)‖ ≤ ‖embedV C‖ * (M2 * ‖v‖) := by
                  have hc0 : ‖embedV C (deriv ψ t • v)‖ ≤ ‖embedV C‖ * (|deriv ψ t| * ‖v‖) := by
                    simpa only [norm_smul, Real.norm_eq_abs] using
                      (embedV C).le_opNorm (deriv ψ t • v)
                  exact hc0.trans (mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right (hM2 t htc) (norm_nonneg _)) (norm_nonneg _))
                exact ha.trans (mul_le_mul hb hc (norm_nonneg _)
                  (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
              calc ‖coupledOp C (uLim t) (ψ t • v) -
                    ⟪embedV C (uLim t), embedV C (deriv ψ t • v)⟫_ℝ‖
                  ≤ ‖coupledOp C (uLim t) (ψ t • v)‖ +
                      ‖⟪embedV C (uLim t), embedV C (deriv ψ t • v)⟫_ℝ‖ := norm_sub_le _ _
                _ ≤ C₁ * ‖uLim t‖ := by
                    have hsum := add_le_add h1 h2
                    have hring : ‖coupledOp C‖ * ‖uLim t‖ * (M1 * ‖v‖) +
                        (‖embedV C‖ * ‖uLim t‖) * (‖embedV C‖ * (M2 * ‖v‖)) =
                        C₁ * ‖uLim t‖ := by dsimp only [C₁]; ring
                    rwa [hring] at hsum
          _ = C₁ * ∫ t in Ioo (0 : ℝ) T, ‖uLim t‖ := MeasureTheory.integral_const_mul _ _
          _ ≤ C₁ * (Real.sqrt T * ‖uLim‖) := mul_le_mul_of_nonneg_left hint_u hC₁_nn
          _ = (‖coupledOp C‖ * M1 + ‖embedV C‖ ^ 2 * M2) * Real.sqrt T * ‖uLim‖ * ‖v‖ := by
              dsimp only [C₁]; ring)
  let L0 : RegionProd C →L[ℝ] ℝ := (innerSL ℝ (embedV C U₀)).comp (embedV C)
  let RHS₁ : RegionProd C →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun v => (∫ t in Ioo (0 : ℝ) T, fDual t (ψ t • v)) +
          ⟪embedV C U₀, embedV C (ψ 0 • v)⟫_ℝ
        map_add' := fun v₁ v₂ => by
          have hadd : (∫ t in Ioo (0 : ℝ) T, (fDual t (ψ t • v₁) + fDual t (ψ t • v₂))) =
              (∫ t in Ioo (0 : ℝ) T, fDual t (ψ t • v₁)) +
                (∫ t in Ioo (0 : ℝ) T, fDual t (ψ t • v₂)) :=
            MeasureTheory.integral_add (hi_f v₁) (hi_f v₂)
          have hsum : (∫ t in Ioo (0 : ℝ) T, fDual t (ψ t • (v₁ + v₂))) =
              (∫ t in Ioo (0 : ℝ) T, fDual t (ψ t • v₁)) +
                (∫ t in Ioo (0 : ℝ) T, fDual t (ψ t • v₂)) :=
            (MeasureTheory.integral_congr_ae (ae_of_all _ fun t => by
              simp only [smul_add, map_add])).trans hadd
          have hinit : ⟪embedV C U₀, embedV C (ψ 0 • (v₁ + v₂))⟫_ℝ =
              ⟪embedV C U₀, embedV C (ψ 0 • v₁)⟫_ℝ + ⟪embedV C U₀, embedV C (ψ 0 • v₂)⟫_ℝ := by
            simp only [smul_add, map_add, inner_add_right]
          linarith
        map_smul' := fun r v => by
          have hmul : (∫ t in Ioo (0 : ℝ) T, r * fDual t (ψ t • v)) =
              r * ∫ t in Ioo (0 : ℝ) T, fDual t (ψ t • v) :=
            MeasureTheory.integral_const_mul r _
          have hsm : (∫ t in Ioo (0 : ℝ) T, fDual t (ψ t • (r • v))) =
              r * ∫ t in Ioo (0 : ℝ) T, fDual t (ψ t • v) :=
            (MeasureTheory.integral_congr_ae (ae_of_all _ fun t => by
              simp only [smul_comm (ψ t) r, map_smul, smul_eq_mul])).trans hmul
          have hinit : ⟪embedV C U₀, embedV C (ψ 0 • (r • v))⟫_ℝ =
              r * ⟪embedV C U₀, embedV C (ψ 0 • v)⟫_ℝ := by
            simp only [smul_comm (ψ 0) r, map_smul, inner_smul_right]
          simp only [RingHom.id_apply, smul_eq_mul]
          linarith }
      (Mf * T + ‖L0‖ * |ψ 0|)
      (fun v => by
        rw [Real.norm_eq_abs]
        have h1 : |∫ t in Ioo (0 : ℝ) T, fDual t (ψ t • v)| ≤ Mf * T * ‖v‖ := by
          calc |∫ t in Ioo (0 : ℝ) T, fDual t (ψ t • v)|
              ≤ ∫ t in Ioo (0 : ℝ) T, ‖fDual t (ψ t • v)‖ := abs_integral_le_integral_abs
            _ ≤ ∫ _ in Ioo (0 : ℝ) T, Mf * ‖v‖ := by
                refine integral_mono_ae (hi_f v).norm (integrableOn_const measure_Ioo_lt_top.ne) ?_
                filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
                calc ‖fDual t (ψ t • v)‖ ≤ ‖fDual t‖ * ‖ψ t • v‖ := (fDual t).le_opNorm _
                  _ = (‖fDual t‖ * |ψ t|) * ‖v‖ := by
                      rw [norm_smul, Real.norm_eq_abs]; ring
                  _ ≤ Mf * ‖v‖ := mul_le_mul_of_nonneg_right
                    (hMf t (Ioo_subset_Icc_self ht)) (norm_nonneg _)
            _ = Mf * T * ‖v‖ := by
                rw [setIntegral_const, Real.volume_real_Ioo_of_le hT.le, smul_eq_mul]; ring
        have h2 : |⟪embedV C U₀, embedV C (ψ 0 • v)⟫_ℝ| ≤ ‖L0‖ * |ψ 0| * ‖v‖ := by
          change |L0 (ψ 0 • v)| ≤ _
          rw [← Real.norm_eq_abs]
          calc ‖L0 (ψ 0 • v)‖ ≤ ‖L0‖ * ‖ψ 0 • v‖ := L0.le_opNorm _
            _ = ‖L0‖ * (|ψ 0| * ‖v‖) := by rw [norm_smul, Real.norm_eq_abs]
            _ = ‖L0‖ * |ψ 0| * ‖v‖ := by ring
        calc |(∫ t in Ioo (0 : ℝ) T, fDual t (ψ t • v)) + ⟪embedV C U₀, embedV C (ψ 0 • v)⟫_ℝ|
            ≤ |∫ t in Ioo (0 : ℝ) T, fDual t (ψ t • v)| +
                |⟪embedV C U₀, embedV C (ψ 0 • v)⟫_ℝ| := abs_add_le _ _
          _ ≤ (Mf * T + ‖L0‖ * |ψ 0|) * ‖v‖ := by
              have hsum := add_le_add h1 h2
              have hring : Mf * T * ‖v‖ + ‖L0‖ * |ψ 0| * ‖v‖ =
                  (Mf * T + ‖L0‖ * |ψ 0|) * ‖v‖ := by ring
              rwa [hring] at hsum)
  let LHS₂ : RegionProd C →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun v => ∫ t in Ioo (0 : ℝ) T,
          (⟪dLim t, embedV C (ψ t • v)⟫_ℝ + ⟪embedV C (uLim t), embedV C (deriv ψ t • v)⟫_ℝ)
        map_add' := fun v₁ v₂ => by
          have hadd :
              (∫ t in Ioo (0 : ℝ) T,
                ((⟪dLim t, embedV C (ψ t • v₁)⟫_ℝ +
                    ⟪embedV C (uLim t), embedV C (deriv ψ t • v₁)⟫_ℝ) +
                  (⟪dLim t, embedV C (ψ t • v₂)⟫_ℝ +
                    ⟪embedV C (uLim t), embedV C (deriv ψ t • v₂)⟫_ℝ))) =
              (∫ t in Ioo (0 : ℝ) T,
                (⟪dLim t, embedV C (ψ t • v₁)⟫_ℝ +
                  ⟪embedV C (uLim t), embedV C (deriv ψ t • v₁)⟫_ℝ)) +
              (∫ t in Ioo (0 : ℝ) T,
                (⟪dLim t, embedV C (ψ t • v₂)⟫_ℝ +
                  ⟪embedV C (uLim t), embedV C (deriv ψ t • v₂)⟫_ℝ)) :=
            MeasureTheory.integral_add ((hi_d v₁).add (hi_dt_u v₁)) ((hi_d v₂).add (hi_dt_u v₂))
          refine (MeasureTheory.integral_congr_ae (ae_of_all _ fun t => ?_)).trans hadd
          simp only [smul_add, map_add, inner_add_right]; ring
        map_smul' := fun r v => by
          simp only [RingHom.id_apply, smul_eq_mul]
          have hsm :
              (∫ t in Ioo (0 : ℝ) T,
                r * (⟪dLim t, embedV C (ψ t • v)⟫_ℝ +
                  ⟪embedV C (uLim t), embedV C (deriv ψ t • v)⟫_ℝ)) =
              r * ∫ t in Ioo (0 : ℝ) T,
                (⟪dLim t, embedV C (ψ t • v)⟫_ℝ +
                  ⟪embedV C (uLim t), embedV C (deriv ψ t • v)⟫_ℝ) :=
            MeasureTheory.integral_const_mul r _
          refine (MeasureTheory.integral_congr_ae (ae_of_all _ fun t => ?_)).trans hsm
          simp only [smul_comm (ψ t) r, smul_comm (deriv ψ t) r, map_smul,
            inner_smul_right]; ring }
      ((‖embedV C‖ * M1 * ‖dLim‖ + ‖embedV C‖ ^ 2 * M2 * ‖uLim‖) * Real.sqrt T)
      (fun v => by
        rw [Real.norm_eq_abs]
        let A₂ := ‖embedV C‖ * M1 * ‖v‖
        let B₂ := ‖embedV C‖ ^ 2 * M2 * ‖v‖
        have hA₂_nn : 0 ≤ A₂ := mul_nonneg (mul_nonneg (norm_nonneg _) hM1_nn) (norm_nonneg _)
        have hB₂_nn : 0 ≤ B₂ := mul_nonneg (mul_nonneg (sq_nonneg _) hM2_nn) (norm_nonneg _)
        calc |∫ t in Ioo (0 : ℝ) T,
              (⟪dLim t, embedV C (ψ t • v)⟫_ℝ + ⟪embedV C (uLim t), embedV C (deriv ψ t • v)⟫_ℝ)|
            ≤ ∫ t in Ioo (0 : ℝ) T,
              ‖⟪dLim t, embedV C (ψ t • v)⟫_ℝ +
                ⟪embedV C (uLim t), embedV C (deriv ψ t • v)⟫_ℝ‖ :=
              abs_integral_le_integral_abs
          _ ≤ ∫ t in Ioo (0 : ℝ) T, (A₂ * ‖dLim t‖ + B₂ * ‖uLim t‖) := by
              refine integral_mono_ae ((hi_d v).add (hi_dt_u v)).norm
                ((((Lp.memLp dLim).integrable one_le_two).norm.const_mul A₂).add
                  (((Lp.memLp uLim).integrable one_le_two).norm.const_mul B₂)) ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
              have htc := Ioo_subset_Icc_self ht
              have h1 : ‖⟪dLim t, embedV C (ψ t • v)⟫_ℝ‖ ≤
                  ‖dLim t‖ * (‖embedV C‖ * (M1 * ‖v‖)) := by
                have ha := norm_inner_le_norm (𝕜 := ℝ) (dLim t) (embedV C (ψ t • v))
                have hb : ‖embedV C (ψ t • v)‖ ≤ ‖embedV C‖ * (M1 * ‖v‖) := by
                  have hb0 : ‖embedV C (ψ t • v)‖ ≤ ‖embedV C‖ * (|ψ t| * ‖v‖) := by
                    simpa only [norm_smul, Real.norm_eq_abs] using (embedV C).le_opNorm (ψ t • v)
                  exact hb0.trans (mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right (hM1 t htc) (norm_nonneg _)) (norm_nonneg _))
                exact ha.trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
              have h2 : ‖⟪embedV C (uLim t), embedV C (deriv ψ t • v)⟫_ℝ‖ ≤
                  (‖embedV C‖ * ‖uLim t‖) * (‖embedV C‖ * (M2 * ‖v‖)) := by
                have ha := norm_inner_le_norm (𝕜 := ℝ)
                  (embedV C (uLim t)) (embedV C (deriv ψ t • v))
                have hb : ‖embedV C (uLim t)‖ ≤ ‖embedV C‖ * ‖uLim t‖ := (embedV C).le_opNorm _
                have hc : ‖embedV C (deriv ψ t • v)‖ ≤ ‖embedV C‖ * (M2 * ‖v‖) := by
                  have hc0 : ‖embedV C (deriv ψ t • v)‖ ≤ ‖embedV C‖ * (|deriv ψ t| * ‖v‖) := by
                    simpa only [norm_smul, Real.norm_eq_abs] using
                      (embedV C).le_opNorm (deriv ψ t • v)
                  exact hc0.trans (mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right (hM2 t htc) (norm_nonneg _)) (norm_nonneg _))
                exact ha.trans (mul_le_mul hb hc (norm_nonneg _)
                  (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
              calc ‖⟪dLim t, embedV C (ψ t • v)⟫_ℝ +
                  ⟪embedV C (uLim t), embedV C (deriv ψ t • v)⟫_ℝ‖
                  ≤ ‖⟪dLim t, embedV C (ψ t • v)⟫_ℝ‖ +
                      ‖⟪embedV C (uLim t), embedV C (deriv ψ t • v)⟫_ℝ‖ := norm_add_le _ _
                _ ≤ A₂ * ‖dLim t‖ + B₂ * ‖uLim t‖ := by
                    have hsum := add_le_add h1 h2
                    have hring : ‖dLim t‖ * (‖embedV C‖ * (M1 * ‖v‖)) +
                        (‖embedV C‖ * ‖uLim t‖) * (‖embedV C‖ * (M2 * ‖v‖)) =
                        A₂ * ‖dLim t‖ + B₂ * ‖uLim t‖ := by dsimp only [A₂, B₂]; ring
                    rwa [hring] at hsum
          _ = A₂ * (∫ t in Ioo (0 : ℝ) T, ‖dLim t‖) +
                B₂ * ∫ t in Ioo (0 : ℝ) T, ‖uLim t‖ := by
              rw [integral_add (((Lp.memLp dLim).integrable one_le_two).norm.const_mul A₂)
                (((Lp.memLp uLim).integrable one_le_two).norm.const_mul B₂),
                MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
          _ ≤ A₂ * (Real.sqrt T * ‖dLim‖) + B₂ * (Real.sqrt T * ‖uLim‖) :=
              add_le_add (mul_le_mul_of_nonneg_left hint_d hA₂_nn)
                (mul_le_mul_of_nonneg_left hint_u hB₂_nn)
          _ = (‖embedV C‖ * M1 * ‖dLim‖ + ‖embedV C‖ ^ 2 * M2 * ‖uLim‖) *
              Real.sqrt T * ‖v‖ := by dsimp only [A₂, B₂]; ring)
  let RHS₂ : RegionProd C →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun v => -⟪embedV C U₀, embedV C (ψ 0 • v)⟫_ℝ
        map_add' := fun v₁ v₂ => by simp only [smul_add, map_add, inner_add_right]; ring
        map_smul' := fun r v => by
          simp only [RingHom.id_apply, smul_eq_mul, smul_comm (ψ 0) r, map_smul,
            inner_smul_right]; ring }
      (‖L0‖ * |ψ 0|)
      (fun v => by
        rw [Real.norm_eq_abs]
        change |-L0 (ψ 0 • v)| ≤ _
        rw [abs_neg, ← Real.norm_eq_abs]
        calc ‖L0 (ψ 0 • v)‖ ≤ ‖L0‖ * ‖ψ 0 • v‖ := L0.le_opNorm _
          _ = ‖L0‖ * (|ψ 0| * ‖v‖) := by rw [norm_smul, Real.norm_eq_abs]
          _ = ‖L0‖ * |ψ 0| * ‖v‖ := by ring)
  have hcl₁ : (⊤ : Set (RegionProd C)) ⊆ LinearMap.eqLocus LHS₁.toLinearMap RHS₁.toLinearMap := by
    rw [Set.top_eq_univ, ← B.dense_span_V.closure_eq]
    refine closure_minimal (Submodule.span_le.2 ?_)
      (isClosed_eq LHS₁.continuous RHS₁.continuous)
    rintro _ ⟨⟨α, i⟩, rfl⟩
    exact (hvar_basis ψ hψ hψT α i).1
  have hcl₂ : (⊤ : Set (RegionProd C)) ⊆ LinearMap.eqLocus LHS₂.toLinearMap RHS₂.toLinearMap := by
    rw [Set.top_eq_univ, ← B.dense_span_V.closure_eq]
    refine closure_minimal (Submodule.span_le.2 ?_)
      (isClosed_eq LHS₂.continuous RHS₂.continuous)
    rintro _ ⟨⟨α, i⟩, rfl⟩
    exact (hvar_basis ψ hψ hψT α i).2
  intro v
  exact ⟨hcl₁ trivial, hcl₂ trivial⟩

/-- Upgrading the weak variational identities from separated test functions $\psi(t)\,v$ to all
$C^1([0,T];\mathcal{V})$ test functions $\varphi$ vanishing at $t = T$. -/
private theorem weakForm_extend_all (C : HeatExchangerCoeff)
    (B : JointGalerkinBasis C) {T : ℝ} (U₀ : RegionProd C)
    (uLim : Lp (RegionProd C) 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (dLim : Lp H2Space 2 (volume.restrict (Ioo (0 : ℝ) T)))
    {fDual : ℝ → DualRegionProd C} (hfDual_memLp : MemLp fDual 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hvar_const : ∀ (ψ : ℝ → ℝ), ContDiff ℝ 1 ψ → ψ T = 0 →
      ∀ (v : RegionProd C),
        (∫ t in Ioo (0 : ℝ) T,
          (coupledOp C (uLim t) (ψ t • v) -
            ⟪embedV C (uLim t), embedV C (deriv ψ t • v)⟫_ℝ)) =
        (∫ t in Ioo (0 : ℝ) T, fDual t (ψ t • v)) +
          ⟪embedV C U₀, embedV C (ψ 0 • v)⟫_ℝ ∧
        (∫ t in Ioo (0 : ℝ) T,
          (⟪dLim t, embedV C (ψ t • v)⟫_ℝ +
            ⟪embedV C (uLim t), embedV C (deriv ψ t • v)⟫_ℝ)) =
        -⟪embedV C U₀, embedV C (ψ 0 • v)⟫_ℝ) :
    ∀ (φ : ℝ → RegionProd C), ContDiff ℝ 1 φ → φ T = 0 →
      (∫ t in Ioo (0 : ℝ) T,
        (coupledOp C (uLim t) (φ t) -
          ⟪embedV C (uLim t), embedV C (deriv φ t)⟫_ℝ)) =
      (∫ t in Ioo (0 : ℝ) T, fDual t (φ t)) +
        ⟪embedV C U₀, embedV C (φ 0)⟫_ℝ ∧
      (∫ t in Ioo (0 : ℝ) T,
        (⟪dLim t, embedV C (φ t)⟫_ℝ +
          ⟪embedV C (uLim t), embedV C (deriv φ t)⟫_ℝ)) =
      -⟪embedV C U₀, embedV C (φ 0)⟫_ℝ := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  let rawV : Region × ℕ → RegionProd C := fun p => singleV C p.1 (B.eigvec p.1 p.2)
  let normV : Region × ℕ → RegionProd C := fun p => (‖rawV p‖)⁻¹ • rawV p
  have horthoV : Orthonormal ℝ normV := by
    rw [orthonormal_iff_ite]
    intro p q
    by_cases hpq : p = q
    · subst hpq
      simp only [normV, ite_true, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq]
      have hn : ‖rawV p‖ ≠ 0 := norm_ne_zero_iff.2 (B.ne_zero_V p)
      field_simp [hn]
    · simp only [normV, ite_eq_right_iff.mpr fun h => absurd h hpq,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      rw [B.orthogonal_V hpq, mul_zero, mul_zero]
  have htopV : ⊤ ≤ (Submodule.span ℝ (Set.range normV)).topologicalClosure := by
    intro x _
    have hx : x ∈ closure (Submodule.span ℝ (Set.range rawV) : Set (RegionProd C)) := by
      rw [B.dense_span_V.closure_eq]; trivial
    refine closure_mono (Submodule.span_le.2 ?_) hx
    rintro _ ⟨p, rfl⟩
    have hmem : normV p ∈ Submodule.span ℝ (Set.range normV) := Submodule.subset_span ⟨p, rfl⟩
    have hsm : ‖rawV p‖ • normV p ∈ Submodule.span ℝ (Set.range normV) :=
      Submodule.smul_mem _ _ hmem
    have hn : ‖rawV p‖ ≠ 0 := norm_ne_zero_iff.2 (B.ne_zero_V p)
    simpa [normV, smul_smul, mul_inv_cancel₀ hn] using hsm
  let eV : HilbertBasis (Region × ℕ) ℝ (RegionProd C) := HilbertBasis.mk horthoV htopV
  let enc : Encodable (Region × ℕ) := Encodable.ofCountable (Region × ℕ)
  let ι := Region × ℕ
  let sSeq : ℕ → Finset ι := fun n =>
    (Finset.range n).biUnion fun k => (enc.decode k).toFinset
  intro φ hφ hφT
  have hφ'_cont : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  let cFun : ι → ℝ → ℝ := fun b t => ⟪eV b, φ t⟫_ℝ
  have hcFun_cd : ∀ b : ι, ContDiff ℝ 1 (cFun b) := fun b =>
    (innerSL ℝ (eV b)).contDiff.comp hφ
  have hcFun_T : ∀ b : ι, cFun b T = 0 := fun b => by simp [cFun, hφT]
  have hcFun_deriv : ∀ b t, deriv (cFun b) t = ⟪eV b, deriv φ t⟫_ℝ := fun b t =>
    ((innerSL ℝ (eV b)).hasFDerivAt.comp_hasDerivAt t
      ((hφ.differentiable one_ne_zero t).hasDerivAt)).deriv
  let φn : ℕ → ℝ → RegionProd C := fun n t => ∑ b ∈ sSeq n, cFun b t • eV b
  let dφn : ℕ → ℝ → RegionProd C := fun n t => ∑ b ∈ sSeq n, ⟪eV b, deriv φ t⟫_ℝ • eV b
  have hproj_norm : ∀ (s : Finset ι) (x : RegionProd C), ‖∑ b ∈ s, ⟪eV b, x⟫_ℝ • eV b‖ ≤ ‖x‖ := by
    intro s x
    have hsq_eq : ‖∑ b ∈ s, ⟪eV b, x⟫_ℝ • eV b‖ ^ 2 = ∑ b ∈ s, ‖⟪eV b, x⟫_ℝ‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [inner_sum, Finset.sum_eq_single b]
      · rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
          real_inner_self_eq_norm_sq, eV.orthonormal.1 b, one_pow, mul_one,
          Real.norm_eq_abs, sq_abs]
        ring
      · intro b' _ hb'b
        rw [inner_smul_left, inner_smul_right, eV.orthonormal.2 hb'b.symm, mul_zero, mul_zero]
      · intro hmem; exact (hmem hb).elim
    have hbessel : ∑ b ∈ s, ‖⟪eV b, x⟫_ℝ‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      simpa [HilbertBasis.repr_apply_apply] using lp.sum_rpow_le_norm_rpow hp2 (eV.repr x) s
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (hsq_eq.trans_le hbessel)
  have hproj_tendsto : ∀ x : RegionProd C,
      Tendsto (fun n => ∑ b ∈ sSeq n, ⟪eV b, x⟫_ℝ • eV b) atTop (𝓝 x) := by
    intro x
    have hsum : HasSum (fun b => ⟪eV b, x⟫_ℝ • eV b) x := by
      simpa [HilbertBasis.repr_apply_apply] using eV.hasSum_repr x
    rw [HasSum] at hsum
    refine hsum.comp (tendsto_atTop_atTop.2 fun s₀ => ?_)
    refine ⟨s₀.sup (fun b => enc.encode b + 1), fun n hn b hb => ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨enc.encode b, Finset.mem_range.2 ?_, by simp⟩
    exact lt_of_lt_of_le (Nat.lt_succ_self _) ((Finset.le_sup hb).trans hn)
  let Mφ := sSup ((fun t => ‖φ t‖) '' Icc 0 T)
  let Mdφ := sSup ((fun t => ‖deriv φ t‖) '' Icc 0 T)
  have hMφ : ∀ t ∈ Icc (0 : ℝ) T, ‖φ t‖ ≤ Mφ := fun t ht =>
    le_csSup (isCompact_Icc.image_of_continuousOn hφ.continuous.norm.continuousOn).bddAbove
      ⟨t, ht, by simp⟩
  have hMdφ : ∀ t ∈ Icc (0 : ℝ) T, ‖deriv φ t‖ ≤ Mdφ := fun t ht =>
    le_csSup (isCompact_Icc.image_of_continuousOn hφ'_cont.norm.continuousOn).bddAbove
      ⟨t, ht, by simp⟩
  have hi_bA : ∀ b : ι, Integrable (fun t => coupledOp C (uLim t) (cFun b t • eV b)) μ :=
    fun b => integrable_coupledOp_smul C uLim (hcFun_cd b) (eV b)
  have hi_bdt : ∀ b : ι,
      Integrable (fun t => ⟪embedV C (uLim t), embedV C (deriv (cFun b) t • eV b)⟫_ℝ) μ :=
    fun b => integrable_inner_embedV_deriv_smul C uLim (hcFun_cd b) (eV b)
  have hi_bd : ∀ b : ι, Integrable (fun t => ⟪dLim t, embedV C (cFun b t • eV b)⟫_ℝ) μ :=
    fun b => integrable_inner_dLim_smul C dLim (hcFun_cd b) (eV b)
  have hi_bf : ∀ b : ι, Integrable (fun t => fDual t (cFun b t • eV b)) μ := fun b => by
    have hm1 : MemLp (fun t => cFun b t • eV b) 2 μ :=
      continuousOn_Icc_memLp_Ioo ((hcFun_cd b).continuous.smul continuous_const).continuousOn
    have h_lin : AEStronglyMeasurable (fun t => fDual t (eV b)) μ :=
      (ContinuousLinearMap.apply ℝ ℝ (eV b)).continuous.comp_aestronglyMeasurable
        hfDual_memLp.aestronglyMeasurable
    have hm : AEStronglyMeasurable (fun t => fDual t (cFun b t • eV b)) μ :=
      ((hcFun_cd b).continuous.aestronglyMeasurable.mul h_lin).congr
        (ae_of_all _ fun t => by simp [map_smul, smul_eq_mul])
    exact (hfDual_memLp.norm.integrable_mul hm1.norm).mono' hm
      (ae_of_all _ fun t => (fDual t).le_opNorm _)
  have hint_int_sum : ∀ (s : Finset ι) (f : ι → ℝ → ℝ),
      (∀ b ∈ s, Integrable (f b) μ) → Integrable (fun t => ∑ b ∈ s, f b t) μ := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
    | insert a s ha ih =>
      have h1 := (hf a (Finset.mem_insert_self a s)).add
        (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))
      refine h1.congr (ae_of_all _ fun t => ?_)
      simp [Finset.sum_insert ha]
  have hint_sum : ∀ (s : Finset ι) (f : ι → ℝ → ℝ),
      (∀ b ∈ s, Integrable (f b) μ) →
      ∑ b ∈ s, ∫ t in Ioo (0 : ℝ) T, f b t = ∫ t in Ioo (0 : ℝ) T, ∑ b ∈ s, f b t := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, ih fun b hb => hf b (Finset.mem_insert_of_mem hb),
        ← MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
          (hint_int_sum s f fun b hb => hf b (Finset.mem_insert_of_mem hb))]
      refine MeasureTheory.integral_congr_ae (ae_of_all _ fun t => ?_)
      simp [Finset.sum_insert ha]
  have hid_n : ∀ n : ℕ,
      (∫ t in Ioo (0 : ℝ) T,
        (coupledOp C (uLim t) (φn n t) -
          ⟪embedV C (uLim t), embedV C (dφn n t)⟫_ℝ)) =
      (∫ t in Ioo (0 : ℝ) T, fDual t (φn n t)) +
        ⟪embedV C U₀, embedV C (φn n 0)⟫_ℝ ∧
      (∫ t in Ioo (0 : ℝ) T,
        (⟪dLim t, embedV C (φn n t)⟫_ℝ +
          ⟪embedV C (uLim t), embedV C (dφn n t)⟫_ℝ)) =
      -⟪embedV C U₀, embedV C (φn n 0)⟫_ℝ := by
    intro n
    constructor
    · have hs1 : ∑ b ∈ sSeq n, (∫ t in Ioo (0 : ℝ) T,
          (coupledOp C (uLim t) (cFun b t • eV b) -
            ⟪embedV C (uLim t), embedV C (deriv (cFun b) t • eV b)⟫_ℝ)) =
          ∫ t in Ioo (0 : ℝ) T,
            (coupledOp C (uLim t) (φn n t) -
              ⟪embedV C (uLim t), embedV C (dφn n t)⟫_ℝ) := by
        rw [hint_sum (sSeq n) (fun b t => coupledOp C (uLim t) (cFun b t • eV b) -
          ⟪embedV C (uLim t), embedV C (deriv (cFun b) t • eV b)⟫_ℝ)
          (fun b _ => (hi_bA b).sub (hi_bdt b))]
        refine MeasureTheory.integral_congr_ae (ae_of_all _ fun t => ?_)
        simp only [φn, dφn, hcFun_deriv, map_sum, Finset.sum_sub_distrib, inner_sum]
      have hs2 : ∑ b ∈ sSeq n, (∫ t in Ioo (0 : ℝ) T, fDual t (cFun b t • eV b)) =
          ∫ t in Ioo (0 : ℝ) T, fDual t (φn n t) := by
        rw [hint_sum _ _ fun b _ => hi_bf b]
        refine MeasureTheory.integral_congr_ae (ae_of_all _ fun t => ?_)
        simp only [φn, map_sum]
      have hs3 : ∑ b ∈ sSeq n, ⟪embedV C U₀, embedV C (cFun b 0 • eV b)⟫_ℝ =
          ⟪embedV C U₀, embedV C (φn n 0)⟫_ℝ := by
        simp only [φn, map_sum, inner_sum]
      calc ∫ t in Ioo (0 : ℝ) T,
            (coupledOp C (uLim t) (φn n t) - ⟪embedV C (uLim t), embedV C (dφn n t)⟫_ℝ)
          = ∑ b ∈ sSeq n, (∫ t in Ioo (0 : ℝ) T,
              (coupledOp C (uLim t) (cFun b t • eV b) -
                ⟪embedV C (uLim t), embedV C (deriv (cFun b) t • eV b)⟫_ℝ)) := hs1.symm
        _ = ∑ b ∈ sSeq n, ((∫ t in Ioo (0 : ℝ) T, fDual t (cFun b t • eV b)) +
              ⟪embedV C U₀, embedV C (cFun b 0 • eV b)⟫_ℝ) :=
            Finset.sum_congr rfl fun b _ => (hvar_const (cFun b) (hcFun_cd b) (hcFun_T b) (eV b)).1
        _ = (∑ b ∈ sSeq n, ∫ t in Ioo (0 : ℝ) T, fDual t (cFun b t • eV b)) +
              ∑ b ∈ sSeq n, ⟪embedV C U₀, embedV C (cFun b 0 • eV b)⟫_ℝ :=
            Finset.sum_add_distrib
        _ = (∫ t in Ioo (0 : ℝ) T, fDual t (φn n t)) +
              ⟪embedV C U₀, embedV C (φn n 0)⟫_ℝ := by rw [hs2, hs3]
    · have hs1 : ∑ b ∈ sSeq n, (∫ t in Ioo (0 : ℝ) T,
          (⟪dLim t, embedV C (cFun b t • eV b)⟫_ℝ +
            ⟪embedV C (uLim t), embedV C (deriv (cFun b) t • eV b)⟫_ℝ)) =
          ∫ t in Ioo (0 : ℝ) T,
            (⟪dLim t, embedV C (φn n t)⟫_ℝ +
              ⟪embedV C (uLim t), embedV C (dφn n t)⟫_ℝ) := by
        rw [hint_sum (sSeq n) (fun b t => ⟪dLim t, embedV C (cFun b t • eV b)⟫_ℝ +
          ⟪embedV C (uLim t), embedV C (deriv (cFun b) t • eV b)⟫_ℝ)
          (fun b _ => (hi_bd b).add (hi_bdt b))]
        refine MeasureTheory.integral_congr_ae (ae_of_all _ fun t => ?_)
        simp only [φn, dφn, hcFun_deriv, map_sum, Finset.sum_add_distrib, inner_sum]
      have hs3 : ∑ b ∈ sSeq n, (-⟪embedV C U₀, embedV C (cFun b 0 • eV b)⟫_ℝ) =
          -⟪embedV C U₀, embedV C (φn n 0)⟫_ℝ := by
        simp only [φn, map_sum, inner_sum, Finset.sum_neg_distrib]
      calc ∫ t in Ioo (0 : ℝ) T,
            (⟪dLim t, embedV C (φn n t)⟫_ℝ + ⟪embedV C (uLim t), embedV C (dφn n t)⟫_ℝ)
          = ∑ b ∈ sSeq n, (∫ t in Ioo (0 : ℝ) T,
              (⟪dLim t, embedV C (cFun b t • eV b)⟫_ℝ +
                ⟪embedV C (uLim t), embedV C (deriv (cFun b) t • eV b)⟫_ℝ)) := hs1.symm
        _ = ∑ b ∈ sSeq n, (-⟪embedV C U₀, embedV C (cFun b 0 • eV b)⟫_ℝ) :=
            Finset.sum_congr rfl fun b _ => (hvar_const (cFun b) (hcFun_cd b) (hcFun_T b) (eV b)).2
        _ = -⟪embedV C U₀, embedV C (φn n 0)⟫_ℝ := hs3
  have hlim_LHS1 : Tendsto (fun n => ∫ t in Ioo (0 : ℝ) T,
      (coupledOp C (uLim t) (φn n t) - ⟪embedV C (uLim t), embedV C (dφn n t)⟫_ℝ))
      atTop (𝓝 (∫ t in Ioo (0 : ℝ) T,
        (coupledOp C (uLim t) (φ t) - ⟪embedV C (uLim t), embedV C (deriv φ t)⟫_ℝ))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun t => (‖coupledOp C‖ * Mφ + ‖embedV C‖ ^ 2 * Mdφ) * ‖uLim t‖) ?_ ?_ ?_ ?_
    · intro n
      exact (hint_int_sum (sSeq n) _ fun b _ =>
        (hi_bA b).sub (hi_bdt b)).aestronglyMeasurable.congr
        (ae_of_all _ fun t => by
          simp only [φn, dφn, hcFun_deriv, map_sum, inner_sum, Pi.sub_apply,
            Finset.sum_sub_distrib])
    · exact ((Lp.memLp uLim).integrable one_le_two).norm.const_mul _
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have htc := Ioo_subset_Icc_self ht
      have h1 : ‖φn n t‖ ≤ Mφ := (hproj_norm (sSeq n) (φ t)).trans (hMφ t htc)
      have h2 : ‖dφn n t‖ ≤ Mdφ := (hproj_norm (sSeq n) (deriv φ t)).trans (hMdφ t htc)
      have ha : ‖coupledOp C (uLim t) (φn n t)‖ ≤ ‖coupledOp C‖ * ‖uLim t‖ * Mφ :=
        ((coupledOp C).le_opNorm₂ _ _).trans
          (mul_le_mul_of_nonneg_left h1 (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      have hb : ‖⟪embedV C (uLim t), embedV C (dφn n t)⟫_ℝ‖ ≤
          (‖embedV C‖ * ‖uLim t‖) * (‖embedV C‖ * Mdφ) :=
        (norm_inner_le_norm (𝕜 := ℝ) _ _).trans (mul_le_mul ((embedV C).le_opNorm _)
          (((embedV C).le_opNorm _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)))
          (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      calc ‖coupledOp C (uLim t) (φn n t) - ⟪embedV C (uLim t), embedV C (dφn n t)⟫_ℝ‖
          ≤ ‖coupledOp C (uLim t) (φn n t)‖ +
              ‖⟪embedV C (uLim t), embedV C (dφn n t)⟫_ℝ‖ := norm_sub_le _ _
        _ ≤ (‖coupledOp C‖ * Mφ + ‖embedV C‖ ^ 2 * Mdφ) * ‖uLim t‖ := by
            have hsum := add_le_add ha hb
            have hring : ‖coupledOp C‖ * ‖uLim t‖ * Mφ +
                (‖embedV C‖ * ‖uLim t‖) * (‖embedV C‖ * Mdφ) =
                (‖coupledOp C‖ * Mφ + ‖embedV C‖ ^ 2 * Mdφ) * ‖uLim t‖ := by ring
            rwa [hring] at hsum
    · filter_upwards with t
      exact (((coupledOp C (uLim t)).continuous.tendsto _).comp (hproj_tendsto (φ t))).sub
        (tendsto_const_nhds.inner
          (((embedV C).continuous.tendsto _).comp (hproj_tendsto (deriv φ t))))
  have hlim_RHS1 : Tendsto (fun n => (∫ t in Ioo (0 : ℝ) T, fDual t (φn n t)) +
      ⟪embedV C U₀, embedV C (φn n 0)⟫_ℝ)
      atTop (𝓝 ((∫ t in Ioo (0 : ℝ) T, fDual t (φ t)) +
        ⟪embedV C U₀, embedV C (φ 0)⟫_ℝ)) := by
    refine Tendsto.add ?_ ?_
    · refine tendsto_integral_of_dominated_convergence (fun t => ‖fDual t‖ * Mφ) ?_ ?_ ?_ ?_
      · intro n
        exact (hint_int_sum (sSeq n) _ fun b _ =>
          hi_bf b).aestronglyMeasurable.congr (ae_of_all _ fun t => by simp only [φn, map_sum])
      · exact (hfDual_memLp.integrable one_le_two).norm.mul_const Mφ
      · intro n
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have h1 : ‖φn n t‖ ≤ Mφ :=
          (hproj_norm (sSeq n) (φ t)).trans (hMφ t (Ioo_subset_Icc_self ht))
        exact ((fDual t).le_opNorm _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
      · filter_upwards with t
        exact ((fDual t).continuous.tendsto _).comp (hproj_tendsto (φ t))
    · exact tendsto_const_nhds.inner
        (((embedV C).continuous.tendsto _).comp (hproj_tendsto (φ 0)))
  have hlim_LHS2 : Tendsto (fun n => ∫ t in Ioo (0 : ℝ) T,
      (⟪dLim t, embedV C (φn n t)⟫_ℝ + ⟪embedV C (uLim t), embedV C (dφn n t)⟫_ℝ))
      atTop (𝓝 (∫ t in Ioo (0 : ℝ) T,
        (⟪dLim t, embedV C (φ t)⟫_ℝ + ⟪embedV C (uLim t), embedV C (deriv φ t)⟫_ℝ))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun t => ‖embedV C‖ * Mφ * ‖dLim t‖ + ‖embedV C‖ ^ 2 * Mdφ * ‖uLim t‖) ?_ ?_ ?_ ?_
    · intro n
      exact (hint_int_sum (sSeq n) _ fun b _ =>
        (hi_bd b).add (hi_bdt b)).aestronglyMeasurable.congr
        (ae_of_all _ fun t => by
          simp only [φn, dφn, hcFun_deriv, map_sum, inner_sum, Pi.add_apply,
            Finset.sum_add_distrib])
    · exact (((Lp.memLp dLim).integrable one_le_two).norm.const_mul _).add
        (((Lp.memLp uLim).integrable one_le_two).norm.const_mul _)
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have htc := Ioo_subset_Icc_self ht
      have h1 : ‖φn n t‖ ≤ Mφ := (hproj_norm (sSeq n) (φ t)).trans (hMφ t htc)
      have h2 : ‖dφn n t‖ ≤ Mdφ := (hproj_norm (sSeq n) (deriv φ t)).trans (hMdφ t htc)
      have ha : ‖⟪dLim t, embedV C (φn n t)⟫_ℝ‖ ≤ ‖dLim t‖ * (‖embedV C‖ * Mφ) :=
        (norm_inner_le_norm (𝕜 := ℝ) _ _).trans (mul_le_mul_of_nonneg_left
          (((embedV C).le_opNorm _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)))
          (norm_nonneg _))
      have hb : ‖⟪embedV C (uLim t), embedV C (dφn n t)⟫_ℝ‖ ≤
          (‖embedV C‖ * ‖uLim t‖) * (‖embedV C‖ * Mdφ) :=
        (norm_inner_le_norm (𝕜 := ℝ) _ _).trans (mul_le_mul ((embedV C).le_opNorm _)
          (((embedV C).le_opNorm _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)))
          (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      calc ‖⟪dLim t, embedV C (φn n t)⟫_ℝ + ⟪embedV C (uLim t), embedV C (dφn n t)⟫_ℝ‖
          ≤ ‖⟪dLim t, embedV C (φn n t)⟫_ℝ‖ +
              ‖⟪embedV C (uLim t), embedV C (dφn n t)⟫_ℝ‖ := norm_add_le _ _
        _ ≤ ‖embedV C‖ * Mφ * ‖dLim t‖ + ‖embedV C‖ ^ 2 * Mdφ * ‖uLim t‖ := by
            have hsum := add_le_add ha hb
            have hring : ‖dLim t‖ * (‖embedV C‖ * Mφ) +
                (‖embedV C‖ * ‖uLim t‖) * (‖embedV C‖ * Mdφ) =
                ‖embedV C‖ * Mφ * ‖dLim t‖ + ‖embedV C‖ ^ 2 * Mdφ * ‖uLim t‖ := by ring
            rwa [hring] at hsum
    · filter_upwards with t
      exact (tendsto_const_nhds.inner (((embedV C).continuous.tendsto _).comp
        (hproj_tendsto (φ t)))).add
        (tendsto_const_nhds.inner (((embedV C).continuous.tendsto _).comp
          (hproj_tendsto (deriv φ t))))
  have hlim_RHS2 : Tendsto (fun n => -⟪embedV C U₀, embedV C (φn n 0)⟫_ℝ)
      atTop (𝓝 (-⟪embedV C U₀, embedV C (φ 0)⟫_ℝ)) :=
    (tendsto_const_nhds.inner (((embedV C).continuous.tendsto _).comp (hproj_tendsto (φ 0)))).neg
  exact ⟨tendsto_nhds_unique hlim_LHS1 (hlim_RHS1.congr fun n => (hid_n n).1.symm),
    tendsto_nhds_unique hlim_LHS2 (hlim_RHS2.congr fun n => (hid_n n).2.symm)⟩

/-- Weak time-derivative identity for `(embedV C).gelfandDual ∘ embedV C ∘ uLim`. -/
private theorem weakDeriv_gelfandDual_comp (C : HeatExchangerCoeff)
    {T : ℝ} (U₀ : RegionProd C)
    (uLim : Lp (RegionProd C) 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (dLim : Lp H2Space 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hvar_dt : ∀ (φ : ℝ → RegionProd C), ContDiff ℝ 1 φ → φ T = 0 →
      (∫ t in Ioo (0 : ℝ) T,
        (⟪dLim t, embedV C (φ t)⟫_ℝ +
          ⟪embedV C (uLim t), embedV C (deriv φ t)⟫_ℝ)) =
      -⟪embedV C U₀, embedV C (φ 0)⟫_ℝ) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩
      (fun t => (embedV C).gelfandDual (embedV C (uLim t)))
      ((embedV C).gelfandDual.compLp dLim) 1 := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  let dDualLp : Lp (DualRegionProd C) 2 μ := (embedV C).gelfandDual.compLp dLim
  have hG : LocallyIntegrableOn (fun t => (embedV C).gelfandDual (embedV C (uLim t)))
      (Ioo (0 : ℝ) T) :=
    IntegrableOn.locallyIntegrableOn
      ((((embedV C).gelfandDual.comp (embedV C)).comp_memLp' (Lp.memLp uLim)).integrable one_le_two)
  have hg : LocallyIntegrableOn (dDualLp : ℝ → DualRegionProd C) (Ioo (0 : ℝ) T) :=
    IntegrableOn.locallyIntegrableOn ((Lp.memLp dDualLp).integrable one_le_two)
  refine TauCeti.hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance, hG, hg, fun ψ => ?_⟩
  rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul,
    ← TauCeti.setIntegral_smul_eq_integral_smul]
  ext v
  have hψ1 : ContDiff ℝ 1 (ψ : ℝ → ℝ) := ψ.contDiff.of_le (by norm_num)
  have hI : Integrable (fun t => (ψ : ℝ → ℝ) t * dDualLp t v) μ := by
    have hae : (fun t => (ψ : ℝ → ℝ) t * dDualLp t v) =ᵐ[μ]
        fun t => ⟪dLim t, embedV C ((ψ : ℝ → ℝ) t • v)⟫_ℝ := by
      filter_upwards [(embedV C).gelfandDual.coeFn_compLp dLim] with t ht
      dsimp only [dDualLp]
      simp only [ht, ContinuousLinearMap.gelfandDual_apply, map_smul, inner_smul_right]
    exact (integrable_inner_dLim_smul C dLim hψ1 v).congr hae.symm
  have hI' : Integrable
      (fun t => deriv (ψ : ℝ → ℝ) t * ⟪embedV C (uLim t), embedV C v⟫_ℝ) μ := by
    refine (integrable_inner_embedV_deriv_smul C uLim hψ1 v).congr
      (ae_of_all _ fun t => ?_)
    simp [map_smul, inner_smul_right]
  rw [ContinuousLinearMap.integral_apply
      ((TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hG ψ 1).restrict) v,
    neg_apply, ContinuousLinearMap.integral_apply ((ψ.integrable_smul hg).restrict) v]
  have h0T : (ψ : ℝ → ℝ) T = 0 := image_eq_zero_of_notMem_tsupport fun h =>
    (by simp : T ∉ Ioo (0 : ℝ) T) (ψ.tsupport_subset h)
  have h00 : (ψ : ℝ → ℝ) 0 = 0 := image_eq_zero_of_notMem_tsupport fun h =>
    (by simp : (0 : ℝ) ∉ Ioo (0 : ℝ) T) (ψ.tsupport_subset h)
  have h2 := hvar_dt (fun t => (ψ : ℝ → ℝ) t • v) (hψ1.smul contDiff_const) (by simp [h0T])
  have hd : ∀ t, deriv (fun s => (ψ : ℝ → ℝ) s • v) t = deriv (ψ : ℝ → ℝ) t • v := fun t =>
    deriv_smul_const ((hψ1.differentiable one_ne_zero) t) v
  simp only [hd, h00, zero_smul, map_zero, inner_zero_right, neg_zero] at h2
  have hae_sum : ∀ᵐ t ∂μ,
      ⟪dLim t, embedV C ((ψ : ℝ → ℝ) t • v)⟫_ℝ +
        ⟪embedV C (uLim t), embedV C (deriv (ψ : ℝ → ℝ) t • v)⟫_ℝ =
      (ψ : ℝ → ℝ) t * dDualLp t v +
        deriv (ψ : ℝ → ℝ) t * ⟪embedV C (uLim t), embedV C v⟫_ℝ := by
    filter_upwards [(embedV C).gelfandDual.coeFn_compLp dLim] with t ht
    dsimp only [dDualLp]
    simp only [ht, ContinuousLinearMap.gelfandDual_apply, map_smul, inner_smul_right,
      real_inner_comm]
  rw [MeasureTheory.integral_congr_ae hae_sum, integral_add hI hI'] at h2
  change (∫ t in Ioo (0 : ℝ) T, (ψ : ℝ → ℝ) t * dDualLp t v) +
    (∫ t in Ioo (0 : ℝ) T, deriv (ψ : ℝ → ℝ) t * ⟪embedV C (uLim t), embedV C v⟫_ℝ) = 0 at h2
  change ∫ t in Ioo (0 : ℝ) T, (lineDeriv ℝ (ψ : ℝ → ℝ) t 1 •
      (embedV C).gelfandDual (embedV C (uLim t))) v =
    -∫ t in Ioo (0 : ℝ) T, ((ψ : ℝ → ℝ) t • dDualLp t) v
  have hLHS_eq : (∫ t in Ioo (0 : ℝ) T, (lineDeriv ℝ (ψ : ℝ → ℝ) t 1 •
        (embedV C).gelfandDual (embedV C (uLim t))) v) =
      ∫ t in Ioo (0 : ℝ) T, deriv (ψ : ℝ → ℝ) t * ⟪embedV C (uLim t), embedV C v⟫_ℝ := by
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun t => ?_)
    simp [TauCeti.lineDeriv_one, ContinuousLinearMap.gelfandDual_apply]
  have hRHS_eq : (∫ t in Ioo (0 : ℝ) T, ((ψ : ℝ → ℝ) t • dDualLp t) v) =
      ∫ t in Ioo (0 : ℝ) T, (ψ : ℝ → ℝ) t * dDualLp t v := rfl
  rw [hLHS_eq, hRHS_eq]
  linarith

/-- Constructing the `EvolutionSpace` weak solution from the variational identities satisfied by
the weak limits `uLim` and `dLim`. -/
private theorem weakSolution_of_galerkin_limit (C : HeatExchangerCoeff)
    {T : ℝ} (hT : 0 < T) (S : ℝ → H2Space) (U₀ : RegionProd C)
    (uLim : Lp (RegionProd C) 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (dLim : Lp H2Space 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hfDual_memLp : MemLp (fun t => (embedV C).gelfandDual (S t)) 2
      (volume.restrict (Ioo (0 : ℝ) T)))
    (hvar_all : ∀ (φ : ℝ → RegionProd C), ContDiff ℝ 1 φ → φ T = 0 →
      (∫ t in Ioo (0 : ℝ) T,
        (coupledOp C (uLim t) (φ t) -
          ⟪embedV C (uLim t), embedV C (deriv φ t)⟫_ℝ)) =
      (∫ t in Ioo (0 : ℝ) T, ((embedV C).gelfandDual (S t)) (φ t)) +
        ⟪embedV C U₀, embedV C (φ 0)⟫_ℝ ∧
      (∫ t in Ioo (0 : ℝ) T,
        (⟪dLim t, embedV C (φ t)⟫_ℝ +
          ⟪embedV C (uLim t), embedV C (deriv φ t)⟫_ℝ)) =
      -⟪embedV C U₀, embedV C (φ 0)⟫_ℝ) :
    IsWeakSolution C T hT S (embedV C U₀)
      (TauCeti.EvolutionSpace.mk uLim ((embedV C).gelfandDual.compLp dLim)
        (weakDeriv_gelfandDual_comp C U₀ uLim dLim fun φ hφ hφT => (hvar_all φ hφ hφT).2)) := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  let fDual : ℝ → DualRegionProd C := fun t => (embedV C).gelfandDual (S t)
  let dDualLp : Lp (DualRegionProd C) 2 μ := (embedV C).gelfandDual.compLp dLim
  let hd_weak2 := weakDeriv_gelfandDual_comp C U₀ uLim dLim fun φ hφ hφT => (hvar_all φ hφ hφT).2
  let U_gal : TauCeti.EvolutionSpace (embedV C) 0 T :=
    TauCeti.EvolutionSpace.mk uLim dDualLp hd_weak2
  have hd_weak1 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩
      (fun t => (embedV C).gelfandDual (embedV C (uLim t)))
      (fun t => fDual t - coupledOp C (uLim t)) 1 :=
    TauCeti.hasWeakLineDerivOn_gelfandDual_of_forall_setIntegral_eq_add_inner
      (fun _ _ => aestronglyMeasurable_const) (ae_of_all _ fun _ => le_rfl)
      hfDual_memLp (Lp.memLp uLim) fun φ hφ hφT => (hvar_all φ hφ hφT).1
  have hd_ae : (fun t => fDual t - coupledOp C (uLim t)) =ᵐ[μ] dDualLp :=
    hd_weak1.ae_eq hd_weak2
  refine ⟨?_, ?_⟩
  · filter_upwards [hd_ae] with t hdt
    rw [forall_region_eq_iff_dual_eq]
    have hval : TauCeti.EvolutionSpace.value U_gal t = uLim t := by
      dsimp only [U_gal]; rw [TauCeti.EvolutionSpace.value_mk]
    have hder : TauCeti.EvolutionSpace.timeDeriv U_gal t = dDualLp t := by
      dsimp only [U_gal]; rw [TauCeti.EvolutionSpace.timeDeriv_mk]
    rw [hval, hder, ← hdt, sub_add_cancel]
  · have hu'_memLp : MemLp (fun t => fDual t - coupledOp C (uLim t)) 2
        (volume.restrict (Ioo (0 : ℝ) T)) :=
      hfDual_memLp.sub ((coupledOp C).comp_memLp' (Lp.memLp uLim))
    obtain ⟨w, hw, hae⟩ :=
      TauCeti.HasWeakLineDerivOn.exists_continuousOn_ae_eq_of_gelfandDual
        (V := RegionProd C) (H := H2Space) (ι := embedV C)
        (u := (uLim : ℝ → RegionProd C))
        (u' := fun t => fDual t - coupledOp C (uLim t))
        hd_weak1 (Lp.memLp uLim) hu'_memLp
    have hw0 : w 0 = embedV C U₀ :=
      (embedV C).gelfandDual_injective (embedV_denseRange C)
        (TauCeti.gelfandDual_eq_of_forall_setIntegral_eq_add_inner
          (V := RegionProd C) (H := H2Space) (ι := embedV C)
          (A := fun _ => coupledOp C) (Λ := ‖coupledOp C‖)
          (u := (uLim : ℝ → RegionProd C)) (f := fDual) (w := w) hT
          (fun _ _ => aestronglyMeasurable_const) (ae_of_all _ fun _ => le_rfl)
          hfDual_memLp (Lp.memLp uLim) (fun φ hφ hφT => (hvar_all φ hφ hφT).1) hw hae)
    have hmap : TauCeti.EvolutionSpace.toContinuousMap hT U_gal =
        (⟨fun t => w t, hw.domRestrict⟩ : C(Icc (0 : ℝ) T, H2Space)) := by
      rw [TauCeti.EvolutionSpace.toContinuousMap_eq_iff]
      filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t haet hmem
      have hval : TauCeti.EvolutionSpace.value U_gal t = uLim t := by
        dsimp only [U_gal]; rw [TauCeti.EvolutionSpace.value_mk]
      rw [hval, haet, projIcc_of_mem hT.le (Ioo_subset_Icc_self hmem)]; rfl
    exact hmap ▸ hw0

/-! ### Passage to the limit for continuous forcing (`Continuous S`) -/

/-- **Galerkin limit regularity for continuous forcing (`Section 5`)**:
When $\hat{\mathbf{U}}_0 \in \mathcal{V}$ and $\mathbb{S} \in C(\mathbb{R};\mathbb{H}_2)$,
passing to a weakly convergent Galerkin subsequence yields a uniform constant $C_{\mathrm{gal}} > 0$
such that the weak solution $\hat{\mathbf{U}}$ satisfies
$\|\hat{\mathbf{U}}(t)\|_{\mathcal{V}}^2 \le C_{\mathrm{gal}}
(\|\hat{\mathbf{U}}_0\|_{\mathcal{V}}^2 + \int_0^T \|\mathbb{S}(s)\|_{\mathbb{H}_2}^2\,ds)$
a.e. on $(0,T)$ and $\partial_t \hat{\mathbf{U}} \in L^2(0,T;\mathbb{H}_2)$ with the same bound. -/
theorem galerkin_limit_regularity_continuous (C : HeatExchangerCoeff)
    (B : JointGalerkinBasis C) {T : ℝ} (hT : 0 < T) :
    ∃ C_gal : ℝ, 0 < C_gal ∧ ∀ {S : ℝ → H2Space} (_ : Continuous S) (U₀ : RegionProd C)
      {U : TauCeti.EvolutionSpace (embedV C) 0 T}
      (_ : IsWeakSolution C T hT S (embedV C U₀) U),
      ∃ dU : Lp H2Space 2 (volume.restrict (Ioo (0 : ℝ) T)),
        (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
          ‖TauCeti.EvolutionSpace.value U t‖ ^ 2 ≤
            C_gal * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2)) ∧
        ‖dU‖ ^ 2 ≤ C_gal * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2) ∧
        (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
          TauCeti.EvolutionSpace.timeDeriv U t = (embedV C).gelfandDual (dU t)) := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have : SeparableSpace L2Space := separableSpace_lp_two_Ioo zero_lt_one
  let eH2 := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Region => L2Space)
  have : SeparableSpace H2Space :=
    eH2.symm.surjective.denseRange.separableSpace eH2.symm.continuous
  have : SeparableSpace (Lp (RegionProd C) 2 μ) := separableSpace_lp_two_Ioo hT
  have : SeparableSpace (Lp H2Space 2 μ) := separableSpace_lp_two_Ioo hT
  obtain ⟨C_gal, hC_gal, hgal_est⟩ := galerkinApprox_regularity_est_contDiff C B hT
  refine ⟨C_gal, hC_gal, fun {S} hS U₀ {U} hU => ?_⟩
  have happrox : ∀ m : ℕ, ∃ c : ℝ → Region × Fin m → ℝ,
      ContDiff ℝ 1 c ∧
      (∀ (α : Region) (j : Fin m),
        c 0 (α, j) = opL (embedV C U₀) (embedV C (singleV C α (B.eigvec α j.1))) α) ∧
      (∀ t : ℝ, deriv c t + Matrix.mulVec (galerkinMatrix C B m) (c t) =
        galerkinSource B m S t) := fun m =>
    exists_contDiff_galerkinApprox C B m hS (embedV C U₀)
  choose cm hcm1 hcm0 hcm_ode using happrox
  let Um : ℕ → ℝ → RegionProd C := fun m t => galerkinTrialMap B m (cm m t)
  let dw : ℕ → ℝ → H2Space := fun m t => embedV C (galerkinTrialMap B m (deriv (cm m) t))
  let R : ℝ := Real.sqrt (C_gal * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2))
  have hS_nn : 0 ≤ ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun _ _ => sq_nonneg _
  have hR_sq : R ^ 2 = C_gal * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2) :=
    Real.sq_sqrt (by positivity)
  have hUm_pt : ∀ m : ℕ, ∀ t ∈ Icc (0 : ℝ) T, ‖Um m t‖ ≤ R := fun m t ht =>
    (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
      (((hgal_est hS U₀ m (cm m) (hcm0 m) (hcm_ode m) (hcm1 m)).1 t ht).trans hR_sq.symm.le)
  have hdw_int : ∀ m : ℕ, ∫ t in (0 : ℝ)..T, ‖dw m t‖ ^ 2 ≤ R ^ 2 := fun m =>
    ((hgal_est hS U₀ m (cm m) (hcm0 m) (hcm_ode m) (hcm1 m)).2).trans hR_sq.symm.le
  have hUm_cont : ∀ m : ℕ, Continuous (Um m) := fun m =>
    (galerkinTrialMap B m).continuous.comp (hcm1 m).continuous
  have hdw_cont : ∀ m : ℕ, Continuous (dw m) := fun m =>
    ((embedV C).comp (galerkinTrialMap B m)).continuous.comp ((hcm1 m).continuous_deriv le_rfl)
  let UmLp : ℕ → Lp (RegionProd C) 2 μ := fun m =>
    (continuousOn_Icc_memLp_Ioo (hUm_cont m).continuousOn).toLp (Um m)
  let dwLp : ℕ → Lp H2Space 2 μ := fun m =>
    (continuousOn_Icc_memLp_Ioo (hdw_cont m).continuousOn).toLp (dw m)
  have hUmLp_norm : ∀ m : ℕ, ‖UmLp m‖ ≤ Real.sqrt T * R := by
    intro m
    have hmem : MemLp (Um m) 2 μ := continuousOn_Icc_memLp_Ioo (hUm_cont m).continuousOn
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), ← Lp.integral_norm_sq_eq_norm_sq,
      mul_pow, Real.sq_sqrt hT.le]
    have hmono : ∫ t, ‖UmLp m t‖ ^ 2 ∂μ ≤ ∫ _ in Ioo (0 : ℝ) T, R ^ 2 := by
      refine MeasureTheory.integral_mono_ae (Lp.memLp (UmLp m)).norm.integrable_sq
        (integrableOn_const measure_Ioo_lt_top.ne) ?_
      filter_upwards [hmem.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with t ht hmemt
      rw [ht]; exact pow_le_pow_left₀ (norm_nonneg _) (hUm_pt m t (Ioo_subset_Icc_self hmemt)) 2
    simpa [setIntegral_const, Real.volume_real_Ioo_of_le hT.le, smul_eq_mul] using hmono
  have hdwLp_norm : ∀ m : ℕ, ‖dwLp m‖ ≤ R := by
    intro m
    have hmem : MemLp (dw m) 2 μ := continuousOn_Icc_memLp_Ioo (hdw_cont m).continuousOn
    rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), ← Lp.integral_norm_sq_eq_norm_sq]
    have heq : ∫ t, ‖dwLp m t‖ ^ 2 ∂μ = ∫ t in (0 : ℝ)..T, ‖dw m t‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_; filter_upwards [hmem.coeFn_toLp] with t ht; rw [ht]
    rw [heq]; exact hdw_int m
  obtain ⟨uLim, φ₁, hφ₁_mono, hφ₁_weak⟩ := exists_subseq_weak_tendsto UmLp hUmLp_norm
  obtain ⟨dLim, φ₂, hφ₂_mono, hφ₂_weak⟩ :=
    exists_subseq_weak_tendsto (fun k => dwLp (φ₁ k)) (fun k => hdwLp_norm (φ₁ k))
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hφ₂_mono
  have hu_weak : ∀ y : Lp (RegionProd C) 2 μ,
      Tendsto (fun k => ⟪UmLp (φ k), y⟫_ℝ) atTop (𝓝 ⟪uLim, y⟫_ℝ) := fun y =>
    (hφ₁_weak y).comp hφ₂_mono.tendsto_atTop
  have hd_weak : ∀ y : Lp H2Space 2 μ,
      Tendsto (fun k => ⟪dwLp (φ k), y⟫_ℝ) atTop (𝓝 ⟪dLim, y⟫_ℝ) := hφ₂_weak
  have hdLim_norm : ‖dLim‖ ≤ R :=
    weak_limit_norm_le (x := fun k => dwLp (φ₁ k)) hφ₂_weak (fun k => hdwLp_norm (φ₁ k))
  have huLim_ae : ∀ᵐ t ∂μ, ‖uLim t‖ ≤ R := by
    refine ae_norm_le_of_inner_le_integral_norm (Real.sqrt_nonneg _) uLim fun g => ?_
    refine le_of_tendsto' (hu_weak g) fun k => ?_
    have hmem : MemLp (Um (φ k)) 2 μ := continuousOn_Icc_memLp_Ioo (hUm_cont (φ k)).continuousOn
    have hint_in : Integrable (fun t => ⟪UmLp (φ k) t, g t⟫_ℝ) μ :=
      ((Lp.memLp (UmLp (φ k))).norm.integrable_mul (Lp.memLp g).norm).mono'
        ((Lp.aestronglyMeasurable (UmLp (φ k))).inner (Lp.aestronglyMeasurable g))
        (ae_of_all _ fun t => norm_inner_le_norm _ _)
    rw [L2.inner_def, ← MeasureTheory.integral_const_mul]
    refine integral_mono_ae hint_in (((Lp.memLp g).integrable one_le_two).norm.const_mul R) ?_
    filter_upwards [hmem.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with t ht hmemt
    rw [ht]
    calc ⟪Um (φ k) t, g t⟫_ℝ ≤ ‖Um (φ k) t‖ * ‖g t‖ := real_inner_le_norm _ _
      _ ≤ R * ‖g t‖ :=
          mul_le_mul_of_nonneg_right (hUm_pt (φ k) t (Ioo_subset_Icc_self hmemt)) (norm_nonneg _)
  let fDual : ℝ → DualRegionProd C := fun t => (embedV C).gelfandDual (S t)
  have hfDual_memLp : MemLp fDual 2 μ := by
    have hS_mem : MemLp S 2 μ := continuousOn_Icc_memLp_Ioo hS.continuousOn
    exact hS_mem.of_le_mul ((embedV C).gelfandDual.continuous.comp_aestronglyMeasurable
      hS_mem.aestronglyMeasurable) (ae_of_all _ fun t => (embedV C).gelfandDual.le_opNorm _)
  -- Pass to the limit on basis elements `ψ(t) • singleV C α (B.eigvec α i)`
  have hvar_basis : ∀ (ψ : ℝ → ℝ), ContDiff ℝ 1 ψ → ψ T = 0 →
      ∀ (α : Region) (i : ℕ),
        (∫ t in Ioo (0 : ℝ) T,
          (coupledOp C (uLim t) (ψ t • singleV C α (B.eigvec α i)) -
            ⟪embedV C (uLim t), embedV C (deriv ψ t • singleV C α (B.eigvec α i))⟫_ℝ)) =
        (∫ t in Ioo (0 : ℝ) T, fDual t (ψ t • singleV C α (B.eigvec α i))) +
          ⟪embedV C U₀, embedV C (ψ 0 • singleV C α (B.eigvec α i))⟫_ℝ ∧
        (∫ t in Ioo (0 : ℝ) T,
          (⟪dLim t, embedV C (ψ t • singleV C α (B.eigvec α i))⟫_ℝ +
            ⟪embedV C (uLim t), embedV C (deriv ψ t • singleV C α (B.eigvec α i))⟫_ℝ)) =
        -⟪embedV C U₀, embedV C (ψ 0 • singleV C α (B.eigvec α i))⟫_ℝ := by
    intro ψ hψ hψT α i
    let v : RegionProd C := singleV C α (B.eigvec α i)
    let ψ' : ℝ → ℝ := deriv ψ
    have hψ'_cont : Continuous ψ' := hψ.continuous_deriv le_rfl
    have hψ_mem : MemLp (fun t => ψ t • v) 2 μ :=
      continuousOn_Icc_memLp_Ioo (hψ.continuous.smul continuous_const).continuousOn
    have hψ'_mem : MemLp (fun t => ψ' t • v) 2 μ :=
      continuousOn_Icc_memLp_Ioo (hψ'_cont.smul continuous_const).continuousOn
    let testL2 : Lp (RegionProd C) 2 μ := hψ_mem.toLp (fun t => ψ t • v)
    let dtestL2 : Lp (RegionProd C) 2 μ := hψ'_mem.toLp (fun t => ψ' t • v)
    let embTest : Lp H2Space 2 μ := (embedV C).compLp testL2
    have hi_A0 : ∀ w : Lp (RegionProd C) 2 μ,
        Integrable (fun t => coupledOp C (w t) (ψ t • v)) μ :=
      fun w => integrable_coupledOp_smul C w hψ v
    let fA : Lp (RegionProd C) 2 μ →ₗ[ℝ] ℝ :=
      { toFun := fun u => ∫ t, coupledOp C (u t) (ψ t • v) ∂μ
        map_add' := fun u₁ u₂ => by
          rw [← integral_add (hi_A0 u₁) (hi_A0 u₂)]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add u₁ u₂] with t ht
          rw [ht, Pi.add_apply, map_add, add_apply]
        map_smul' := fun r u => by
          simp only [RingHom.id_apply, smul_eq_mul, ← MeasureTheory.integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul r u] with t ht
          simp [ht, map_smul, smul_eq_mul]; ring }
    let L_A : Lp (RegionProd C) 2 μ →L[ℝ] ℝ :=
      fA.mkContinuous (‖coupledOp C‖ * ‖testL2‖) (fun u => by
        calc |fA u|
            ≤ ∫ t, ‖coupledOp C (u t) (ψ t • v)‖ ∂μ := abs_integral_le_integral_abs
          _ ≤ ∫ t, ‖coupledOp C‖ * (‖u t‖ * ‖testL2 t‖) ∂μ := by
              refine integral_mono_ae (hi_A0 u).norm
                (((Lp.memLp u).norm.integrable_mul (Lp.memLp testL2).norm).const_mul
                  ‖coupledOp C‖) ?_
              filter_upwards [hψ_mem.coeFn_toLp] with t ht
              rw [ht]
              exact ((coupledOp C).le_opNorm₂ _ _).trans_eq (mul_assoc _ _ _)
          _ = ‖coupledOp C‖ * ∫ t, ‖u t‖ * ‖testL2 t‖ ∂μ :=
              MeasureTheory.integral_const_mul _ _
          _ ≤ ‖coupledOp C‖ * (‖u‖ * ‖testL2‖) :=
              mul_le_mul_of_nonneg_left (l2_integral_norm_mul_le u testL2) (norm_nonneg _)
          _ = ‖coupledOp C‖ * ‖testL2‖ * ‖u‖ := by ring)
    let L_dt : Lp (RegionProd C) 2 μ →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun u => ∫ t, ⟪embedV C (u t), embedV C (ψ' t • v)⟫_ℝ ∂μ
          map_add' := fun u₁ u₂ => by
            rw [← integral_add (integrable_inner_embedV_deriv_smul C u₁ hψ v)
              (integrable_inner_embedV_deriv_smul C u₂ hψ v)]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_add u₁ u₂] with t ht
            rw [ht, Pi.add_apply, map_add, inner_add_left]
          map_smul' := fun r u => by
            simp only [RingHom.id_apply, smul_eq_mul, ← MeasureTheory.integral_const_mul]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_smul r u] with t ht
            rw [ht, Pi.smul_apply, map_smul, inner_smul_left, RCLike.conj_to_real] }
        (‖embedV C‖ ^ 2 * ‖dtestL2‖)
        (fun u => by
          calc |∫ t in Ioo (0 : ℝ) T, ⟪embedV C (u t), embedV C (ψ' t • v)⟫_ℝ|
              ≤ ∫ t in Ioo (0 : ℝ) T, ‖⟪embedV C (u t), embedV C (ψ' t • v)⟫_ℝ‖ :=
                abs_integral_le_integral_abs
            _ ≤ ∫ t in Ioo (0 : ℝ) T, ‖embedV C‖ ^ 2 * (‖u t‖ * ‖dtestL2 t‖) := by
                refine integral_mono_ae (integrable_inner_embedV_deriv_smul C u hψ v).norm
                  (((Lp.memLp u).norm.integrable_mul (Lp.memLp dtestL2).norm).const_mul
                    (‖embedV C‖ ^ 2)) ?_
                filter_upwards [hψ'_mem.coeFn_toLp] with t ht
                rw [ht, sq, mul_mul_mul_comm]
                exact (norm_inner_le_norm _ _).trans (mul_le_mul ((embedV C).le_opNorm _)
                  ((embedV C).le_opNorm _) (norm_nonneg _) (by positivity))
            _ = ‖embedV C‖ ^ 2 * ∫ t in Ioo (0 : ℝ) T, ‖u t‖ * ‖dtestL2 t‖ :=
                MeasureTheory.integral_const_mul _ _
            _ ≤ ‖embedV C‖ ^ 2 * (‖u‖ * ‖dtestL2‖) :=
                mul_le_mul_of_nonneg_left (l2_integral_norm_mul_le u dtestL2) (sq_nonneg _)
            _ = ‖embedV C‖ ^ 2 * ‖dtestL2‖ * ‖u‖ := by ring)
    have hweak_clm : ∀ L : Lp (RegionProd C) 2 μ →L[ℝ] ℝ,
        Tendsto (fun k => L (UmLp (φ k))) atTop (𝓝 (L uLim)) := by
      intro L
      let r := (InnerProductSpace.toDual ℝ (Lp (RegionProd C) 2 μ)).symm L
      have heq : ∀ w : Lp (RegionProd C) 2 μ, L w = ⟪w, r⟫_ℝ := fun w => by
        rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
      simp_rw [heq]; exact hu_weak r
    have hLA_tendsto := hweak_clm L_A
    have hLdt_tendsto := hweak_clm L_dt
    have hdw_tendsto : Tendsto (fun k => ⟪dwLp (φ k), embTest⟫_ℝ) atTop (𝓝 ⟪dLim, embTest⟫_ℝ) :=
      hd_weak embTest
    have hibp_k : ∀ k : ℕ,
        ⟪dwLp (φ k), embTest⟫_ℝ + L_dt (UmLp (φ k)) =
          -⟪embedV C (Um (φ k) 0), embedV C (ψ 0 • v)⟫_ℝ := by
      intro k
      have hmemU : MemLp (Um (φ k)) 2 μ := continuousOn_Icc_memLp_Ioo (hUm_cont (φ k)).continuousOn
      have hmemD : MemLp (dw (φ k)) 2 μ := continuousOn_Icc_memLp_Ioo (hdw_cont (φ k)).continuousOn
      have h1 : ⟪dwLp (φ k), embTest⟫_ℝ =
          ∫ t in Ioo (0 : ℝ) T, ⟪dw (φ k) t, embedV C (ψ t • v)⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hmemD.coeFn_toLp, (embedV C).coeFn_compLp testL2, hψ_mem.coeFn_toLp]
          with t htD htE htT
        rw [htD, htE, htT, real_inner_comm]
      have h2 : L_dt (UmLp (φ k)) =
          ∫ t in Ioo (0 : ℝ) T, ⟪embedV C (Um (φ k) t), embedV C (ψ' t • v)⟫_ℝ := by
        refine integral_congr_ae ?_
        filter_upwards [hmemU.coeFn_toLp] with t ht
        rw [ht]
      have hibp : ∫ t in Ioo (0 : ℝ) T,
          (⟪dw (φ k) t, embedV C (ψ t • v)⟫_ℝ +
            ⟪embedV C (Um (φ k) t), embedV C (ψ' t • v)⟫_ℝ) =
          -⟪embedV C (Um (φ k) 0), embedV C (ψ 0 • v)⟫_ℝ := by
        have hderiv : ∀ t : ℝ,
            HasDerivAt (fun s => ⟪embedV C (Um (φ k) s), embedV C (ψ s • v)⟫_ℝ)
              (⟪dw (φ k) t, embedV C (ψ t • v)⟫_ℝ +
                ⟪embedV C (Um (φ k) t), embedV C (ψ' t • v)⟫_ℝ) t := by
          intro t
          have ha : HasDerivAt (fun s => embedV C (Um (φ k) s)) (dw (φ k) t) t :=
            ((embedV C).comp (galerkinTrialMap B (φ k))).hasFDerivAt.comp_hasDerivAt t
              (((hcm1 (φ k)).differentiable one_ne_zero t).hasDerivAt)
          have hb : HasDerivAt (fun s => embedV C (ψ s • v)) (embedV C (ψ' t • v)) t :=
            (embedV C).hasFDerivAt.comp_hasDerivAt t
              (((hψ.differentiable one_ne_zero t).hasDerivAt).smul_const v)
          exact (ha.inner ℝ hb).congr_deriv (add_comm _ _)
        have hc_int : Continuous (fun t =>
            ⟪dw (φ k) t, embedV C (ψ t • v)⟫_ℝ +
              ⟪embedV C (Um (φ k) t), embedV C (ψ' t • v)⟫_ℝ) := by
          have ha : Continuous (dw (φ k)) := hdw_cont (φ k)
          have hb : Continuous (Um (φ k)) := hUm_cont (φ k)
          have hc : Continuous ψ := hψ.continuous
          fun_prop
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => hderiv t) (hc_int.intervalIntegrable 0 T)
        rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo] at hftc
        rw [hftc, hψT, zero_smul, map_zero, inner_zero_right, zero_sub]
      have hi1 : Integrable (fun t => ⟪dw (φ k) t, embedV C (ψ t • v)⟫_ℝ) μ :=
        (((hdw_cont (φ k)).inner ((embedV C).continuous.comp
          (hψ.continuous.smul continuous_const))).continuousOn.integrableOn_Icc).mono_set
          Ioo_subset_Icc_self
      have hi2 : Integrable (fun t => ⟪embedV C (Um (φ k) t), embedV C (ψ' t • v)⟫_ℝ) μ :=
        ((((embedV C).continuous.comp (hUm_cont (φ k))).inner ((embedV C).continuous.comp
          (hψ'_cont.smul continuous_const))).continuousOn.integrableOn_Icc).mono_set
          Ioo_subset_Icc_self
      rw [h1, h2, ← integral_add hi1 hi2]
      exact hibp
    have hev : ∀ᶠ k in atTop,
        ⟪embedV C (Um (φ k) 0), embedV C (ψ 0 • v)⟫_ℝ =
          ⟪embedV C U₀, embedV C (ψ 0 • v)⟫_ℝ ∧
        ⟪dwLp (φ k), embTest⟫_ℝ + L_A (UmLp (φ k)) =
          ∫ t in Ioo (0 : ℝ) T, fDual t (ψ t • v) := by
      filter_upwards [eventually_gt_atTop i] with k hk
      have hik : i < φ k := lt_of_lt_of_le hk (hφ_mono.id_le k)
      let idx : Fin (φ k) := ⟨i, hik⟩
      have h0 : ⟪embedV C (Um (φ k) 0), embedV C v⟫_ℝ = ⟪embedV C U₀, embedV C v⟫_ℝ := by
        have hm :=
          embedV_galerkinTrialMap_inner B (φ k) (cm (φ k) 0) (Pi.single (α, idx) 1)
        rw [galerkinTrialMap_single, Finset.sum_eq_single (α, idx)] at hm
        · simp only [Pi.single_eq_same, mul_one] at hm
          rw [hcm0 (φ k) α idx, PiLp.inner_apply, Finset.sum_eq_single α] at hm
          · rw [PiLp.inner_apply, Finset.sum_eq_single α]
            · rw [PiLp.inner_apply, Finset.sum_eq_single α]
              · have hopL : opL (embedV C U₀) (embedV C (singleV C α (B.eigvec α idx.1))) α =
                    ⟪embedV C U₀ α, embedV C (singleV C α (B.eigvec α idx.1)) α⟫_ℝ := rfl
                rw [hopL] at hm
                simpa [Um, v, idx, real_inner_comm] using hm
              · intro β _ hβα; simp [v, singleV_apply_ne C hβα]
              · intro hmem'; exact (hmem' (Finset.mem_univ α)).elim
            · intro β _ hβα; simp [v, singleV_apply_ne C hβα]
            · intro hmem'; exact (hmem' (Finset.mem_univ α)).elim
          · intro β _ hβα; simp [singleV_apply_ne C hβα]
          · intro hmem'; exact (hmem' (Finset.mem_univ α)).elim
        · intro q _ hq; simp [hq]
        · intro hmem'; exact (hmem' (Finset.mem_univ (α, idx))).elim
      refine ⟨by simp only [map_smul, inner_smul_right, h0], ?_⟩
      have hmemU : MemLp (Um (φ k)) 2 μ := continuousOn_Icc_memLp_Ioo (hUm_cont (φ k)).continuousOn
      have hmemD : MemLp (dw (φ k)) 2 μ := continuousOn_Icc_memLp_Ioo (hdw_cont (φ k)).continuousOn
      have h1 : ⟪dwLp (φ k), embTest⟫_ℝ =
          ∫ t in Ioo (0 : ℝ) T, ⟪dw (φ k) t, embedV C (ψ t • v)⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hmemD.coeFn_toLp, (embedV C).coeFn_compLp testL2, hψ_mem.coeFn_toLp]
          with t htD htE htT
        rw [htD, htE, htT, real_inner_comm]
      have h2 : L_A (UmLp (φ k)) =
          ∫ t in Ioo (0 : ℝ) T, coupledOp C (Um (φ k) t) (ψ t • v) := by
        refine integral_congr_ae ?_
        filter_upwards [hmemU.coeFn_toLp] with t ht
        rw [ht]
      have hi1 : Integrable (fun t => ⟪dw (φ k) t, embedV C (ψ t • v)⟫_ℝ) μ :=
        (((hdw_cont (φ k)).inner ((embedV C).continuous.comp
          (hψ.continuous.smul continuous_const))).continuousOn.integrableOn_Icc).mono_set
          Ioo_subset_Icc_self
      have hi3 : Integrable (fun t => coupledOp C (Um (φ k) t) (ψ t • v)) μ :=
        (((coupledOp C).continuous₂.comp ((hUm_cont (φ k)).prodMk
          (hψ.continuous.smul continuous_const))).continuousOn.integrableOn_Icc).mono_set
          Ioo_subset_Icc_self
      rw [h1, h2, ← integral_add hi1 hi3]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      have heq := congrFun (hcm_ode (φ k) t) (α, idx)
      simp only [Pi.add_apply] at heq
      have hm : ⟪dw (φ k) t, embedV C v⟫_ℝ = deriv (cm (φ k)) t (α, idx) := by
        have h1' :=
          embedV_galerkinTrialMap_inner B (φ k) (deriv (cm (φ k)) t) (Pi.single (α, idx) 1)
        rw [galerkinTrialMap_single, Finset.sum_eq_single (α, idx)] at h1'
        · simpa [dw, v, idx] using h1'
        · intro q _ hq; simp [hq]
        · intro hmem'; exact (hmem' (Finset.mem_univ (α, idx))).elim
      have hmat : coupledOp C (Um (φ k) t) v =
          Matrix.mulVec (galerkinMatrix C B (φ k)) (cm (φ k) t) (α, idx) := by
        have hgMat : ∀ q, galerkinMatrix C B (φ k) (α, idx) q =
            coupledOp C (singleV C q.1 (B.eigvec q.1 q.2.1))
              (singleV C α (B.eigvec α idx.1)) := fun _ => rfl
        change coupledOp C (∑ q : Region × Fin (φ k),
          cm (φ k) t q • singleV C q.1 (B.eigvec q.1 q.2.1))
          (singleV C α (B.eigvec α idx.1)) = _
        rw [map_sum]
        simp only [sum_apply, map_smul, smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, hgMat]
        refine Finset.sum_congr rfl fun q _ => mul_comm _ _
      have hrhs : fDual t v = galerkinSource B (φ k) S t (α, idx) := by
        have hgSrc : galerkinSource B (φ k) S t (α, idx) =
            ⟪S t α, embedV C (singleV C α (B.eigvec α idx.1)) α⟫_ℝ := rfl
        rw [ContinuousLinearMap.gelfandDual_apply, PiLp.inner_apply, Finset.sum_eq_single α]
        · exact hgSrc.symm
        · intro β _ hβα; simp [v, singleV_apply_ne C hβα]
        · intro hmem'; exact (hmem' (Finset.mem_univ α)).elim
      have hbase : ⟪dw (φ k) t, embedV C v⟫_ℝ + coupledOp C (Um (φ k) t) v = fDual t v := by
        rw [hm, hmat, hrhs]; exact heq
      calc ⟪dw (φ k) t, embedV C (ψ t • v)⟫_ℝ + coupledOp C (Um (φ k) t) (ψ t • v)
          = ψ t * (⟪dw (φ k) t, embedV C v⟫_ℝ + coupledOp C (Um (φ k) t) v) := by
            simp [map_smul, inner_smul_right, smul_eq_mul]; ring
        _ = ψ t * fDual t v := by rw [hbase]
        _ = fDual t (ψ t • v) := by simp [map_smul, smul_eq_mul]
    have hlim_dt : ⟪dLim, embTest⟫_ℝ + L_dt uLim = -⟪embedV C U₀, embedV C (ψ 0 • v)⟫_ℝ :=
      tendsto_nhds_unique (hdw_tendsto.add hLdt_tendsto)
        (tendsto_const_nhds.congr' (hev.mono fun k hk => ((hibp_k k).trans (by rw [hk.1])).symm))
    have hlim_A : ⟪dLim, embTest⟫_ℝ + L_A uLim = ∫ t in Ioo (0 : ℝ) T, fDual t (ψ t • v) :=
      tendsto_nhds_unique (hdw_tendsto.add hLA_tendsto)
        (tendsto_const_nhds.congr' (hev.mono fun k hk => hk.2.symm))
    have hd_eq : ⟪dLim, embTest⟫_ℝ = ∫ t in Ioo (0 : ℝ) T, ⟪dLim t, embedV C (ψ t • v)⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(embedV C).coeFn_compLp testL2, hψ_mem.coeFn_toLp] with t htE htT
      rw [htE, htT, real_inner_comm]
    have hiA := integrable_coupledOp_smul C uLim hψ v
    have hidt := integrable_inner_embedV_deriv_smul C uLim hψ v
    have hid := integrable_inner_dLim_smul C dLim hψ v
    change ⟪dLim, embTest⟫_ℝ +
        ∫ t in Ioo (0 : ℝ) T, ⟪embedV C (uLim t), embedV C (ψ' t • v)⟫_ℝ =
      -⟪embedV C U₀, embedV C (ψ 0 • v)⟫_ℝ at hlim_dt
    change ⟪dLim, embTest⟫_ℝ + ∫ t in Ioo (0 : ℝ) T, coupledOp C (uLim t) (ψ t • v) =
      ∫ t in Ioo (0 : ℝ) T, fDual t (ψ t • v) at hlim_A
    rw [hd_eq] at hlim_dt hlim_A
    rw [integral_sub hiA hidt, integral_add hid hidt]
    dsimp only [ψ'] at hlim_dt
    exact ⟨by linarith, hlim_dt⟩
  have hvar_const := weakForm_extend_const C B hT hS U₀ uLim dLim hvar_basis
  have hvar_all := weakForm_extend_all C B U₀ uLim dLim hfDual_memLp hvar_const
  have hU_gal_weak := weakSolution_of_galerkin_limit C hT S U₀ uLim dLim hfDual_memLp hvar_all
  have hU_eq : U = TauCeti.EvolutionSpace.mk uLim ((embedV C).gelfandDual.compLp dLim)
      (weakDeriv_gelfandDual_comp C U₀ uLim dLim fun φ hφ hφT => (hvar_all φ hφ hφT).2) :=
    unique_weakSolution C hT S (embedV C U₀) hU hU_gal_weak
  refine ⟨dLim, ?_, ?_, ?_⟩
  · filter_upwards [huLim_ae] with t ht
    rw [hU_eq, TauCeti.EvolutionSpace.value_mk]
    exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans hR_sq.le
  · exact (pow_le_pow_left₀ (norm_nonneg _) hdLim_norm 2).trans hR_sq.le
  · filter_upwards [(embedV C).gelfandDual.coeFn_compLp dLim] with t ht
    rw [hU_eq, TauCeti.EvolutionSpace.timeDeriv_mk]
    exact ht

end Papers.arxiv_2505_06623
