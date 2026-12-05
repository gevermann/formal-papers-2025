module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Huang, Christian Rohde, "Numerical
   approximations to statistical conservation laws for scalar hyperbolic equations",
   arXiv:2509.05039, https://arxiv.org/abs/2509.05039. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Probability.HasLaw

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Pi
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Statistical Conservation Laws for 1D Hyperbolic Systems

Formalization of Appendix A (, lines 850–888) of Qian Huang and Christian Rohde,
*Numerical approximations to statistical conservation laws for scalar hyperbolic equations*
(`arXiv:2509.05039`, `SPP_scalar.tex`).

## Main declarations

* **1D hyperbolic systems (`app:sys`, lines 850–888)**: `systemCondDriftMulti`,
  `systemCondDriftOne`, `systemCondDrift_mul_density`, `systemMultiFluxDiv`, `systemMultiPdfOp`,
  `systemSingleFluxDiv`, `systemSinglePdfOp`, `system_single_pdf_weak_of_pde`,
  `system_linear_advection_sign_erratum`, `systemMarginalPdf`, `systemMarginalFlux`,
  `deriv_x_systemMarginalPdf_eq_neg_deriv_v`, `system_marginal_integral_eq_zero`.

## Source correspondence & notes

* `SPP_scalar.tex`, Appendix A (lines 850–888).
* **Convective divergence sign (`app:sys`, lines 864 & 876)**: For the 1D conservation system
  $\partial_t u + \partial_x g(u) = \partial_x(\bm{\epsilon}\partial_x u)$,
  substituting $\partial_t u = -Dg(u)\partial_x u + \partial_x(\bm{\epsilon}\partial_x u)$ into the
  chain rule $\partial_t f^{(K)} = -\sum_i \nabla_{v_i}\cdot \mathbb{E}[\partial_t u_i \prod_j
  \delta(u_j - v_j)]$ yields a **minus** sign on the convective flux divergence:
  $\partial_t f^{(K)} - \sum_i \nabla_{v_i}\cdot(Dg(v_i)\mathcal{B}_i) + \sum_i
  \nabla_{v_i}\cdot(m_i f^{(K)}) = 0$ (and for $K=1$:
  $\partial_t f - \nabla_v\cdot(Dg(v)\mathcal{B}) + \nabla_v\cdot(m f) = 0$). Lines 864 and 876
  print a $+$ sign before the $Dg$ divergence term; `systemMultiPdfOp`, `systemSinglePdfOp`,
  `system_single_pdf_weak_of_pde`, and `system_linear_advection_sign_erratum` formalize the
  mathematically consistent $-$ sign.
-/

public section
noncomputable section
namespace Papers.arxiv_2509_05039

open Filter MeasureTheory Set ProbabilityTheory
open scoped Topology ENNReal

/-! ### Appendix A: Statistical conservation laws for 1D hyperbolic systems (`app:sys`) -/

section HyperbolicSystems1D

/-- Multi-point conditional viscous drift $m_i$ for a 1D conservation system (`line 866`). -/
@[expose] def systemCondDriftMulti {Ω : Type*} [MeasurableSpace Ω] {K n : ℕ} (P : Measure Ω)
    (U : Ω → Fin K → Fin n → ℝ) (visc : Ω → Fin n → ℝ) : Ω → Fin n → ℝ :=
  fun ω ↦ P[visc | MeasurableSpace.comap U inferInstance] ω

/-- Single-point conditional viscous drift $m$ for a 1D conservation system (`line 879`). -/
@[expose] def systemCondDriftOne {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (u visc : Ω → Fin n → ℝ) : Ω → Fin n → ℝ :=
  fun ω ↦ P[visc | MeasurableSpace.comap u inferInstance] ω

/-- Radon–Nikodym density identity for `systemCondDriftOne` (`line 879`). -/
theorem systemCondDrift_mul_density {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {u visc : Ω → Fin n → ℝ}
    {𝔭 : (Fin n → ℝ) × (Fin n → ℝ) → ℝ} {f : (Fin n → ℝ) → ℝ} {m : (Fin n → ℝ) → Fin n → ℝ}
    (hu : Measurable u) (hvisc : Integrable visc P)
    (h𝔭_meas : AEMeasurable 𝔭 volume) (h𝔭_nn : 0 ≤ᵐ[volume] 𝔭)
    (h𝔭 : HasLaw (fun ω ↦ (visc ω, u ω)) (volume.withDensity fun p ↦ ENNReal.ofReal (𝔭 p)) P)
    (hf_meas : AEMeasurable f volume) (hf_nn : 0 ≤ᵐ[volume] f)
    (hf : HasLaw u (volume.withDensity fun v ↦ ENNReal.ofReal (f v)) P)
    (hm_meas : Measurable m) (hm_eq : (fun ω ↦ m (u ω)) =ᵐ[P] systemCondDriftOne P u visc)
    {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) (j : Fin n) :
    ∫ v in S, m v j * f v = ∫ v in S, ∫ a : Fin n → ℝ, a j * 𝔭 (a, v) := by
  rw [Measure.volume_eq_prod] at h𝔭_meas h𝔭_nn h𝔭
  have hS_comap : MeasurableSet[MeasurableSpace.comap u inferInstance] (u ⁻¹' S) := ⟨S, hS, rfl⟩
  have hm_int : Integrable (fun ω ↦ m (u ω)) P := integrable_condExp.congr hm_eq.symm
  let pr : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j
  have hce : ∫ ω in u ⁻¹' S, m (u ω) j ∂P = ∫ ω in u ⁻¹' S, visc ω j ∂P := by
    have h1 : pr (∫ ω in u ⁻¹' S, m (u ω) ∂P) = pr (∫ ω in u ⁻¹' S, visc ω ∂P) := by
      change (∫ ω in u ⁻¹' S, m (u ω) ∂P) j = (∫ ω in u ⁻¹' S, visc ω ∂P) j
      rw [setIntegral_congr_ae (hu hS) (hm_eq.mono fun ω hω _ ↦ hω)]
      exact congrArg (fun vec : Fin n → ℝ ↦ vec j) (setIntegral_condExp hu.comap_le hvisc hS_comap)
    rw [← pr.integral_comp_comm hm_int.integrableOn,
      ← pr.integral_comp_comm hvisc.integrableOn] at h1
    exact h1
  have hlhs : ∫ ω in u ⁻¹' S, m (u ω) j ∂P = ∫ v in S, m v j * f v := by
    rw [← integral_indicator (hu hS)]
    have hcomp := hf.integral_comp
      ((((measurable_pi_apply j).comp hm_meas).indicator hS).aestronglyMeasurable)
    have h_eq : (fun ω ↦ S.indicator (fun v ↦ m v j) (u ω)) =
        (u ⁻¹' S).indicator (fun ω ↦ m (u ω) j) := by
      ext ω; by_cases hω : u ω ∈ S <;> simp [hω]
    rw [← h_eq, show (fun ω ↦ S.indicator (fun v ↦ m v j) (u ω)) =
      (S.indicator ((fun f ↦ f j) ∘ m)) ∘ u from rfl, hcomp,
      TauCeti.Probability.integral_withDensity_ofReal hf_meas hf_nn]
    simp_rw [smul_eq_mul, ← S.indicator_mul_right]
    rw [integral_indicator hS]
    refine setIntegral_congr_fun hS fun v _ ↦ by simp [mul_comm]
  have hrhs : ∫ ω in u ⁻¹' S, visc ω j ∂P = ∫ v in S, ∫ a : Fin n → ℝ, a j * 𝔭 (a, v) := by
    have hvisc_j : Integrable (fun ω ↦ visc ω j) P := pr.integrable_comp hvisc
    rw [← integral_indicator (hu hS)]
    let g2 : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun p ↦ S.indicator (fun _ ↦ p.1 j) p.2
    have hg2_meas : AEStronglyMeasurable g2
        ((volume.prod volume).withDensity fun p ↦ ENNReal.ofReal (𝔭 p)) :=
      (((continuous_apply j).comp continuous_fst).measurable.indicator
        (measurable_snd hS)).aestronglyMeasurable
    have hcomp := h𝔭.integral_comp (f := g2) hg2_meas
    have h_eq : g2 ∘ (fun ω ↦ (visc ω, u ω)) = (u ⁻¹' S).indicator (fun ω ↦ visc ω j) := by
      ext ω; by_cases hω : u ω ∈ S <;> simp [g2, hω]
    rw [← h_eq, hcomp, TauCeti.Probability.integral_withDensity_ofReal h𝔭_meas h𝔭_nn]
    have hint_prod : Integrable (fun p ↦ g2 p * 𝔭 p) (volume.prod volume) := by
      have hg2_int :
          Integrable g2 ((volume.prod volume).withDensity fun p ↦ ENNReal.ofReal (𝔭 p)) := by
        rw [← h𝔭.map_eq] at hg2_meas ⊢
        exact (integrable_map_measure hg2_meas h𝔭.aemeasurable).mpr
          (by rw [h_eq]; exact hvisc_j.indicator (hu hS))
      have h1 : Integrable (fun p ↦ 𝔭 p • g2 p) (volume.prod volume) :=
        (TauCeti.Probability.integrable_withDensity_ofReal_iff h𝔭_meas h𝔭_nn).mp hg2_int
      exact h1.congr (Eventually.of_forall fun p ↦ by simp [smul_eq_mul, mul_comm])
    simp_rw [smul_eq_mul, mul_comm (𝔭 _)]
    rw [integral_prod _ hint_prod, integral_integral_swap hint_prod]
    have h_out : (fun v : Fin n → ℝ ↦ ∫ a : Fin n → ℝ, g2 (a, v) * 𝔭 (a, v)) =
        S.indicator (fun v : Fin n → ℝ ↦ ∫ a : Fin n → ℝ, a j * 𝔭 (a, v)) := by
      ext v; by_cases hv : v ∈ S <;> simp [g2, hv]
    rw [h_out, integral_indicator hS]
  rw [← hlhs, hce, hrhs]

/-- Multi-point flux divergence $\sum_{i=1}^K \nabla_{v_i}\cdot(Dg(v_i)\mathcal{B}_i)$
for a 1D hyperbolic conservation system (`line 864`). -/
@[expose] def systemMultiFluxDiv {K n : ℕ} (g : (Fin n → ℝ) → Fin n → ℝ)
    (B : Fin K → ℝ → (Fin K → Fin n → ℝ) → Fin n → ℝ)
    (t : ℝ) (v : Fin K → Fin n → ℝ) : ℝ :=
  ∑ i : Fin K, ∑ a : Fin n,
    deriv (fun s ↦ ∑ b : Fin n,
      deriv (fun r ↦ g (Function.update (Function.update (v i) a s) b r) a)
          (Function.update (v i) a s b) *
        B i t (Function.update v i (Function.update (v i) a s)) b) (v i a)

/-- Multi-point PDF evolution operator for a 1D hyperbolic conservation system (`line 864`),
using the mathematically consistent minus sign on the flux divergence (see formalization notes). -/
@[expose] def systemMultiPdfOp {K n : ℕ} (g : (Fin n → ℝ) → Fin n → ℝ)
    (B : Fin K → ℝ → (Fin K → Fin n → ℝ) → Fin n → ℝ)
    (m : Fin K → ℝ → (Fin K → Fin n → ℝ) → Fin n → ℝ)
    (fK : ℝ → (Fin K → Fin n → ℝ) → ℝ)
    (t : ℝ) (v : Fin K → Fin n → ℝ) : ℝ :=
  deriv (fun s ↦ fK s v) t - systemMultiFluxDiv g B t v +
    ∑ i : Fin K, ∑ a : Fin n,
      deriv (fun s ↦
        m i t (Function.update v i (Function.update (v i) a s)) a *
          fK t (Function.update v i (Function.update (v i) a s))) (v i a)

/-- Single-point flux divergence $\nabla_v\cdot(Dg(v)\mathcal{B}(t,x,v))$ (`line 876`). -/
@[expose] def systemSingleFluxDiv {n : ℕ} (g : (Fin n → ℝ) → Fin n → ℝ)
    (B : ℝ → ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (t x : ℝ) (v : Fin n → ℝ) : ℝ :=
  ∑ a : Fin n,
    deriv (fun s ↦ ∑ b : Fin n,
      deriv (fun r ↦ g (Function.update (Function.update v a s) b r) a)
          (Function.update v a s b) *
        B t x (Function.update v a s) b) (v a)

/-- Single-point PDF evolution operator for a 1D hyperbolic conservation system (`line 876`),
using the mathematically consistent minus sign on the flux divergence. -/
@[expose] def systemSinglePdfOp {n : ℕ} (g : (Fin n → ℝ) → Fin n → ℝ)
    (B : ℝ → ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (m : ℝ → ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (f : ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (t x : ℝ) (v : Fin n → ℝ) : ℝ :=
  deriv (fun s ↦ f s x v) t - systemSingleFluxDiv g B t x v +
    ∑ a : Fin n,
      deriv (fun s ↦ m t x (Function.update v a s) a * f t x (Function.update v a s)) (v a)

private lemma contDiff_piCoord {n : ℕ} (a : Fin n) :
    ContDiff ℝ 1 (fun v : Fin n → ℝ ↦ v a) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) a).contDiff

private lemma hasDerivAt_update_pi {n : ℕ} (v : Fin n → ℝ) (a : Fin n) (s : ℝ) :
    HasDerivAt (fun r ↦ Function.update v a r) (Pi.single a (1 : ℝ)) s := by
  have hfun : (fun r ↦ Function.update v a r) =
      fun r ↦ Function.update v a 0 + r • Pi.single a (1 : ℝ) := by
    ext r b
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Function.update_apply]
    split_ifs <;> simp
  rw [hfun]
  refine ((hasDerivAt_const s (Function.update v a 0)).add
    ((hasDerivAt_id s).smul_const (Pi.single a (1 : ℝ)))).congr_deriv ?_
  simp [zero_add, one_smul]

private lemma deriv_update_pi_eq {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : (Fin n → ℝ) → E} (hG : ContDiff ℝ 1 G) (v : Fin n → ℝ) (a : Fin n) :
    deriv (fun s ↦ G (Function.update v a s)) (v a) = fderiv ℝ G v (Pi.single a (1 : ℝ)) := by
  have hd : HasDerivAt (fun s ↦ G (Function.update v a s))
      (fderiv ℝ G v (Pi.single a (1 : ℝ))) (v a) := by
    have := (hG.differentiable one_ne_zero (Function.update v a (v a))).hasFDerivAt.comp_hasDerivAt
      (v a) (hasDerivAt_update_pi v a (v a))
    simpa only [Function.comp_def, Function.update_eq_self] using this
  exact hd.deriv

private lemma continuous_deriv_update_pi {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : (Fin n → ℝ) → E} (hG : ContDiff ℝ 1 G) (a : Fin n) :
    Continuous (fun v : Fin n → ℝ ↦ deriv (fun s ↦ G (Function.update v a s)) (v a)) := by
  rw [show (fun v : Fin n → ℝ ↦ deriv (fun s ↦ G (Function.update v a s)) (v a)) =
    fun v ↦ fderiv ℝ G v (Pi.single a (1 : ℝ)) from funext fun v ↦ deriv_update_pi_eq hG v a]
  exact (hG.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma hasCompactSupport_deriv_update_pi {n : ℕ} {φ : (Fin n → ℝ) → ℝ}
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ) (a : Fin n) :
    HasCompactSupport (fun v : Fin n → ℝ ↦ deriv (fun s ↦ φ (Function.update v a s)) (v a)) := by
  rw [show (fun v : Fin n → ℝ ↦ deriv (fun s ↦ φ (Function.update v a s)) (v a)) =
    fun v ↦ fderiv ℝ φ v (Pi.single a (1 : ℝ)) from funext fun v ↦ deriv_update_pi_eq hφ_cd v a]
  exact (hφ_supp.fderiv ℝ).comp_left (g := fun L ↦ L (Pi.single a (1 : ℝ))) (zero_apply _)

private lemma integral_pi_deriv_update_mul_eq_neg_compact {n : ℕ} (a : Fin n)
    {φ G : (Fin n → ℝ) → ℝ} (hφ_cd : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ)
    (hG_cont : Continuous G) (hG_diff : ∀ v, Differentiable ℝ (fun s ↦ G (Function.update v a s)))
    (hdG_cont : Continuous (fun v ↦ deriv (fun s ↦ G (Function.update v a s)) (v a))) :
    ∫ v : Fin n → ℝ, deriv (fun s ↦ φ (Function.update v a s)) (v a) * G v =
      - ∫ v : Fin n → ℝ, φ v * deriv (fun s ↦ G (Function.update v a s)) (v a) := by
  cases n with
  | zero => exact Fin.elim0 a
  | succ m =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) a
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) a
    let f1 : (Fin (m + 1) → ℝ) → ℝ := fun v ↦ deriv (fun s ↦ φ (Function.update v a s)) (v a) * G v
    let f2 : (Fin (m + 1) → ℝ) → ℝ := fun v ↦ φ v * deriv (fun s ↦ G (Function.update v a s)) (v a)
    have h1_e : Integrable (fun q : ℝ × (Fin m → ℝ) ↦ f1 (e.symm q)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
        (((continuous_deriv_update_pi hφ_cd a).mul hG_cont).integrable_of_hasCompactSupport
          (hasCompactSupport_deriv_update_pi hφ_cd hφ_supp a).mul_right)
    have h2_e : Integrable (fun q : ℝ × (Fin m → ℝ) ↦ f2 (e.symm q)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
        ((hφ_cd.continuous.mul hdG_cont).integrable_of_hasCompactSupport hφ_supp.mul_right)
    rw [← hmp.symm.integral_comp' f1, ← hmp.symm.integral_comp' f2, Measure.volume_eq_prod,
      integral_prod_symm _ h1_e, integral_prod_symm _ h2_e, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [h1_e.prod_left_ae, h2_e.prod_left_ae] with w hw1 hw2
    have hφ_line : ∀ t : ℝ, HasDerivAt (fun s ↦ φ (a.insertNth s w))
        (deriv (fun s ↦ φ (Function.update (a.insertNth t w) a s)) t) t := fun t ↦ by
      rw [show (fun s ↦ φ (a.insertNth s w)) = fun s ↦ φ (Function.update (a.insertNth t w) a s)
        from funext fun s ↦ by rw [Fin.update_insertNth]]
      exact ((hφ_cd.differentiable one_ne_zero (Function.update (a.insertNth t w) a t)).comp t
        (hasDerivAt_update_pi (a.insertNth t w) a t).differentiableAt).hasDerivAt
    have hG_line : ∀ t : ℝ, HasDerivAt (fun s ↦ G (a.insertNth s w))
        (deriv (fun s ↦ G (Function.update (a.insertNth t w) a s)) t) t := fun t ↦ by
      rw [show (fun s ↦ G (a.insertNth s w)) = fun s ↦ G (Function.update (a.insertNth t w) a s)
        from funext fun s ↦ by rw [Fin.update_insertNth]]
      exact (hG_diff (a.insertNth t w) t).hasDerivAt
    obtain ⟨R, hR⟩ := hφ_supp.isBounded.subset_closedBall 0
    have hprod_int : Integrable (fun t : ℝ ↦ φ (a.insertNth t w) * G (a.insertNth t w)) := by
      have hins : Continuous (fun t : ℝ ↦ (a.insertNth t w : Fin (m + 1) → ℝ)) :=
        continuous_pi fun j ↦ by
          rcases eq_or_ne j a with rfl | hne
          · simpa using continuous_id'
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne; simpa using continuous_const
      refine ((hφ_cd.continuous.comp hins).mul (hG_cont.comp hins)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) R)
          fun t ht ↦ ?_)
      have hmem := hR (subset_tsupport φ (a := a.insertNth t w) fun h0 ↦ ht (by
        dsimp; rw [h0, zero_mul]))
      have h1 := norm_le_pi_norm (a.insertNth (α := fun _ ↦ ℝ) t w) a
      simp only [Fin.insertNth_apply_same, Real.norm_eq_abs] at h1
      simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using
        h1.trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hmem)
    have hw1' : Integrable (fun t : ℝ ↦
        deriv (fun s ↦ φ (Function.update (a.insertNth t w) a s)) t * G (a.insertNth t w)) := by
      simpa [f1, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_apply_same] using hw1
    have hw2' : Integrable (fun t : ℝ ↦ φ (a.insertNth t w) *
        deriv (fun s ↦ G (Function.update (a.insertNth t w) a s)) t) := by
      simpa [f2, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_apply_same] using hw2
    have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun t _ ↦ hφ_line t) (fun t _ ↦ hG_line t) hw2' hw1' hprod_int
    simp only [f1, f2, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
      Fin.insertNth_apply_same]
    linarith [hibp]

/-- Weak single-point PDF identity (`line 876`) derived from `eq:system`
$\partial_t u + Dg(u)\partial_x u = \partial_x(\bm{\epsilon}\partial_x u)$ and `eq:chain`,
confirming the minus sign in front of $\nabla_v\cdot(Dg(v)\mathcal{B})$. -/
theorem system_single_pdf_weak_of_pde {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
    {u u_t u_x visc : Ω → Fin n → ℝ}
    {g : (Fin n → ℝ) → Fin n → ℝ}
    {f : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {B m : ℝ → ℝ → (Fin n → ℝ) → Fin n → ℝ}
    {t x : ℝ}
    (hpde : ∀ᵐ ω ∂P, ∀ a : Fin n,
      u_t ω a + ∑ b : Fin n, deriv (fun r ↦ g (Function.update (u ω) b r) a) (u ω b) * u_x ω b =
        visc ω a)
    (hB_law : ∀ Ψ : (Fin n → ℝ) → Fin n → ℝ, Continuous Ψ → HasCompactSupport Ψ →
      ∫ v : Fin n → ℝ, ∑ b : Fin n, Ψ v b * B t x v b = ∫ ω, ∑ b : Fin n, Ψ (u ω) b * u_x ω b ∂P)
    (hm_law : ∀ Ψ : (Fin n → ℝ) → Fin n → ℝ, Continuous Ψ → HasCompactSupport Ψ →
      ∫ v : Fin n → ℝ, ∑ a : Fin n, Ψ v a * (m t x v a * f t x v) =
        ∫ ω, ∑ a : Fin n, Ψ (u ω) a * visc ω a ∂P)
    {φ : (Fin n → ℝ) → ℝ} (hφ_cd : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ)
    (hg_cd : ContDiff ℝ 2 g) (hB_cd : ContDiff ℝ 1 (B t x)) (hm_cd : ContDiff ℝ 1 (m t x))
    (hf_cd : ContDiff ℝ 1 (f t x))
    (hint1 : Integrable (fun ω ↦ ∑ a : Fin n,
      deriv (fun s ↦ φ (Function.update (u ω) a s)) (u ω a) *
        (∑ b : Fin n, deriv (fun r ↦ g (Function.update (u ω) b r) a) (u ω b) * u_x ω b)) P)
    (hint2 : Integrable (fun ω ↦ ∑ a : Fin n,
      deriv (fun s ↦ φ (Function.update (u ω) a s)) (u ω a) * visc ω a) P) :
    ∫ ω, ∑ a : Fin n, deriv (fun s ↦ φ (Function.update (u ω) a s)) (u ω a) * u_t ω a ∂P =
      ∫ v : Fin n → ℝ, φ v * (systemSingleFluxDiv g B t x v -
        ∑ a : Fin n, deriv (fun s ↦ m t x (Function.update v a s) a *
          f t x (Function.update v a s)) (v a)) := by
  have hga_cd : ∀ a : Fin n, ContDiff ℝ 1 (fun v : Fin n → ℝ ↦ g v a) := fun a ↦
    (contDiff_piCoord a).comp (hg_cd.of_le one_le_two)
  have hDg_cd : ∀ a b : Fin n, ContDiff ℝ 1
      (fun v : Fin n → ℝ ↦ deriv (fun r ↦ g (Function.update v b r) a) (v b)) := fun a b ↦ by
    have heq : (fun v : Fin n → ℝ ↦ deriv (fun r ↦ g (Function.update v b r) a) (v b)) =
        fun v ↦ fderiv ℝ g v (Pi.single b (1 : ℝ)) a := funext fun v ↦ by
      rw [deriv_update_pi_eq (hga_cd a) v b]
      have hfd := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) a).hasFDerivAt.comp
        v ((hg_cd.of_le one_le_two).differentiable one_ne_zero v).hasFDerivAt).fderiv
      change fderiv ℝ
          (⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) a) ∘ g) v
          (Pi.single b (1 : ℝ)) = _
      rw [hfd]; rfl
    rw [heq]
    exact (contDiff_piCoord a).comp ((hg_cd.fderiv_right (m :=
      1) (by norm_num)).clm_apply contDiff_const)
  have hBa_cd : ∀ b : Fin n, ContDiff ℝ 1 (fun v : Fin n → ℝ ↦ B t x v b) := fun b ↦
    (contDiff_piCoord b).comp hB_cd
  have hma_cd : ∀ a : Fin n, ContDiff ℝ 1 (fun v : Fin n → ℝ ↦ m t x v a) := fun a ↦
    (contDiff_piCoord a).comp hm_cd
  let G1 : Fin n → (Fin n → ℝ) → ℝ := fun a v ↦
    ∑ b : Fin n, deriv (fun r ↦ g (Function.update v b r) a) (v b) * B t x v b
  have hG1_cd : ∀ a : Fin n, ContDiff ℝ 1 (G1 a) := fun a ↦
    ContDiff.sum fun b _ ↦ (hDg_cd a b).mul (hBa_cd b)
  let G2 : Fin n → (Fin n → ℝ) → ℝ := fun a v ↦ m t x v a * f t x v
  have hG2_cd : ∀ a : Fin n, ContDiff ℝ 1 (G2 a) := fun a ↦ (hma_cd a).mul hf_cd
  have hpt : (fun ω ↦ ∑ a : Fin n,
      deriv (fun s ↦ φ (Function.update (u ω) a s)) (u ω a) * u_t ω a) =ᵐ[P]
      fun ω ↦
        -(∑ a : Fin n, deriv (fun s ↦ φ (Function.update (u ω) a s)) (u ω a) *
            ∑ b : Fin n, deriv (fun r ↦ g (Function.update (u ω) b r) a) (u ω b) * u_x ω b) +
          ∑ a : Fin n, deriv (fun s ↦ φ (Function.update (u ω) a s)) (u ω a) * visc ω a := by
    refine hpde.mono fun ω hω ↦ ?_
    have hsum : ∑ a : Fin n, deriv (fun s ↦ φ (Function.update (u ω) a s)) (u ω a) *
        (u_t ω a + ∑ b : Fin n, deriv (fun r ↦ g (Function.update (u ω) b r) a) (u ω b) * u_x ω b) =
        ∑ a : Fin n, deriv (fun s ↦ φ (Function.update (u ω) a s)) (u ω a) * visc ω a :=
      Finset.sum_congr rfl fun a _ ↦ by rw [hω a]
    simp only [mul_add, Finset.sum_add_distrib] at hsum; linarith
  have hneg_add : (∫ ω, (-(∑ a : Fin n, deriv (fun s ↦ φ (Function.update (u ω) a s)) (u ω a) *
        ∑ b : Fin n, deriv (fun r ↦ g (Function.update (u ω) b r) a) (u ω b) * u_x ω b) +
      ∑ a : Fin n, deriv (fun s ↦ φ (Function.update (u ω) a s)) (u ω a) * visc ω a) ∂P) =
      (- ∫ ω, ∑ a : Fin n, deriv (fun s ↦ φ (Function.update (u ω) a s)) (u ω a) *
        ∑ b : Fin n, deriv (fun r ↦ g (Function.update (u ω) b r) a) (u ω b) * u_x ω b ∂P) +
      ∫ ω, ∑ a : Fin n, deriv (fun s ↦ φ (Function.update (u ω) a s)) (u ω a) * visc ω a ∂P := by
    simpa only [Pi.neg_apply, integral_neg] using integral_add hint1.neg hint2
  have hswap_ω : (∫ ω, ∑ a : Fin n, deriv (fun s ↦ φ (Function.update (u ω) a s)) (u ω a) *
      ∑ b : Fin n, deriv (fun r ↦ g (Function.update (u ω) b r) a) (u ω b) * u_x ω b ∂P) =
      ∫ ω, ∑ b : Fin n, (∑ a : Fin n,
        deriv (fun s ↦ φ (Function.update (u ω) a s)) (u ω a) *
          deriv (fun r ↦ g (Function.update (u ω) b r) a) (u ω b)) * u_x ω b ∂P := by
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by ring
  let Ψm : (Fin n → ℝ) → Fin n → ℝ := fun v a ↦ deriv (fun s ↦ φ (Function.update v a s)) (v a)
  have hΨm_cont : Continuous Ψm := continuous_pi fun a ↦ continuous_deriv_update_pi hφ_cd a
  have hΨm_supp : HasCompactSupport Ψm :=
    HasCompactSupport.of_support_subset_isCompact (hφ_supp.fderiv ℝ) fun v hv ↦ by
      by_contra hnot
      have h0 : fderiv ℝ φ v = 0 := image_eq_zero_of_notMem_tsupport hnot
      exact hv (funext fun a ↦ by simp [Ψm, deriv_update_pi_eq hφ_cd v a, h0])
  let ΨB : (Fin n → ℝ) → Fin n → ℝ := fun v b ↦
    ∑ a : Fin n, deriv (fun s ↦ φ (Function.update v a s)) (v a) *
      deriv (fun r ↦ g (Function.update v b r) a) (v b)
  have hΨB_cont : Continuous ΨB := continuous_pi fun b ↦
    continuous_finsetSum Finset.univ fun a _ ↦
      (continuous_deriv_update_pi hφ_cd a).mul (hDg_cd a b).continuous
  have hΨB_supp : HasCompactSupport ΨB :=
    HasCompactSupport.of_support_subset_isCompact (hφ_supp.fderiv ℝ) fun v hv ↦ by
      by_contra hnot
      have h0 : fderiv ℝ φ v = 0 := image_eq_zero_of_notMem_tsupport hnot
      exact hv (funext fun b ↦ Finset.sum_eq_zero fun a _ ↦ by
        simp [deriv_update_pi_eq hφ_cd v a, h0])
  have hB_eq : - ∫ v : Fin n → ℝ, ∑ b : Fin n, ΨB v b * B t x v b =
      ∫ v : Fin n → ℝ, φ v * systemSingleFluxDiv g B t x v := by
    have hswap_v : (∫ v : Fin n → ℝ, ∑ b : Fin n, ΨB v b * B t x v b) =
        ∫ v : Fin n → ℝ, ∑ a : Fin n,
          deriv (fun s ↦ φ (Function.update v a s)) (v a) * G1 a v := by
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      simp only [ΨB, G1, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hint_B : ∀ a : Fin n, Integrable (fun v : Fin n → ℝ ↦
        deriv (fun s ↦ φ (Function.update v a s)) (v a) * G1 a v) volume := fun a ↦
      ((continuous_deriv_update_pi hφ_cd a).mul
        (hG1_cd a).continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_deriv_update_pi hφ_cd hφ_supp a).mul_right
    have hint_F : ∀ a : Fin n, Integrable (fun v : Fin n → ℝ ↦
        φ v * deriv (fun s ↦ G1 a (Function.update v a s)) (v a)) volume := fun a ↦
      (hφ_cd.continuous.mul
        (continuous_deriv_update_pi (hG1_cd a) a)).integrable_of_hasCompactSupport
        hφ_supp.mul_right
    rw [hswap_v, integral_finsetSum Finset.univ fun a _ ↦ hint_B a, ← Finset.sum_neg_distrib]
    simp_rw [integral_pi_deriv_update_mul_eq_neg_compact _ hφ_cd hφ_supp (hG1_cd _).continuous
      (fun v s ↦ (hG1_cd _).differentiable one_ne_zero (Function.update v _ s) |>.comp s
        (hasDerivAt_update_pi v _ s).differentiableAt)
      (continuous_deriv_update_pi (hG1_cd _) _), neg_neg,
      ← integral_finsetSum Finset.univ fun a _ ↦ hint_F a]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    simp [systemSingleFluxDiv, G1, Finset.mul_sum]
  have hm_eq : ∫ v : Fin n → ℝ, ∑ a : Fin n, Ψm v a * (m t x v a * f t x v) =
      - ∫ v : Fin n → ℝ, φ v * ∑ a : Fin n,
        deriv (fun s ↦ m t x (Function.update v a s) a * f t x (Function.update v a s)) (v a) := by
    have hint_m : ∀ a : Fin n, Integrable (fun v : Fin n → ℝ ↦
        deriv (fun s ↦ φ (Function.update v a s)) (v a) * G2 a v) volume := fun a ↦
      ((continuous_deriv_update_pi hφ_cd a).mul
        (hG2_cd a).continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_deriv_update_pi hφ_cd hφ_supp a).mul_right
    have hint_F : ∀ a : Fin n, Integrable (fun v : Fin n → ℝ ↦
        φ v * deriv (fun s ↦ G2 a (Function.update v a s)) (v a)) volume := fun a ↦
      (hφ_cd.continuous.mul
        (continuous_deriv_update_pi (hG2_cd a) a)).integrable_of_hasCompactSupport
        hφ_supp.mul_right
    rw [show (fun v : Fin n → ℝ ↦ ∑ a : Fin n, Ψm v a * (m t x v a * f t x v)) =
      fun v ↦ ∑ a : Fin n, deriv (fun s ↦ φ (Function.update v a s)) (v a) * G2 a v from rfl,
      integral_finsetSum Finset.univ fun a _ ↦ hint_m a]
    simp_rw [integral_pi_deriv_update_mul_eq_neg_compact _ hφ_cd hφ_supp (hG2_cd _).continuous
      (fun v s ↦ (hG2_cd _).differentiable one_ne_zero (Function.update v _ s) |>.comp s
        (hasDerivAt_update_pi v _ s).differentiableAt)
      (continuous_deriv_update_pi (hG2_cd _) _), Finset.sum_neg_distrib,
      ← integral_finsetSum Finset.univ fun a _ ↦ hint_F a]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    simp [G2, Finset.mul_sum]
  have hflux_int : Integrable (fun v : Fin n → ℝ ↦ φ v * systemSingleFluxDiv g B t x v) volume :=
    (hφ_cd.continuous.mul (continuous_finsetSum Finset.univ fun a _ ↦
      continuous_deriv_update_pi (hG1_cd a) a)).integrable_of_hasCompactSupport hφ_supp.mul_right
  have hm_int : Integrable (fun v : Fin n → ℝ ↦ φ v * ∑ a : Fin n,
      deriv (fun s ↦ m t x (Function.update v a s) a * f t x (Function.update v a s)) (v a))
      volume :=
    (hφ_cd.continuous.mul (continuous_finsetSum Finset.univ fun a _ ↦
      continuous_deriv_update_pi (hG2_cd a) a)).integrable_of_hasCompactSupport hφ_supp.mul_right
  rw [integral_congr_ae hpt, hneg_add, hswap_ω, ← hB_law ΨB hΨB_cont hΨB_supp,
    ← hm_law Ψm hΨm_cont hΨm_supp, hB_eq, hm_eq]
  simp_rw [mul_sub]
  rw [integral_sub hflux_int hm_int]; ring

-- Non-vacuity check (`n = 2` smooth Gaussian field with nonlinear coupled flux $g$ and nonzero
-- $f, \mathcal{B}, m$) for `system_single_pdf_weak_of_pde`.
example (t x : ℝ) :
    let f₀ : (Fin 2 → ℝ) → ℝ := fun v ↦ ∏ i : Fin 2, gaussianPDFReal 0 1 (v i)
    let P : Measure (Fin 2 → ℝ) := volume.withDensity (fun v ↦ ENNReal.ofReal (f₀ v))
    let u : (Fin 2 → ℝ) → Fin 2 → ℝ := id
    let u_x : (Fin 2 → ℝ) → Fin 2 → ℝ := id
    let visc : (Fin 2 → ℝ) → Fin 2 → ℝ := fun ω a ↦ (ω a) ^ 2 + 1
    let g : (Fin 2 → ℝ) → Fin 2 → ℝ := fun v a ↦ (v a) ^ 2 / 2 + v 0 * v 1
    let u_t : (Fin 2 → ℝ) → Fin 2 → ℝ := fun ω a ↦
      visc ω a - ∑ b : Fin 2, deriv (fun r ↦ g (Function.update (u ω) b r) a) (u ω b) * u_x ω b
    let f : ℝ → ℝ → (Fin 2 → ℝ) → ℝ := fun _ _ v ↦ f₀ v
    let B : ℝ → ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ := fun _ _ v b ↦ v b * f₀ v
    let m : ℝ → ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ := fun _ _ v a ↦ (v a) ^ 2 + 1
    let b : ContDiffBump (0 : Fin 2 → ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    let φ : (Fin 2 → ℝ) → ℝ := b
    IsProbabilityMeasure P ∧ φ 0 = 1 ∧ f t x 0 ≠ 0 ∧
      (∫ ω, ∑ a : Fin 2, deriv (fun s ↦ φ (Function.update (u ω) a s)) (u ω a) * u_t ω a ∂P =
        ∫ v : Fin 2 → ℝ, φ v * (systemSingleFluxDiv g B t x v -
          ∑ a : Fin 2, deriv (fun s ↦ m t x (Function.update v a s) a *
            f t x (Function.update v a s)) (v a))) := by
  intro f₀ P u u_x visc g u_t f B m b φ
  have hf_cd : ContDiff ℝ 1 f₀ := by
    rw [show f₀ = fun v : Fin 2 → ℝ ↦ gaussianPDFReal 0 1 (v 0) * gaussianPDFReal 0 1 (v 1) from
      funext fun v ↦ Fin.prod_univ_two _]
    exact ((TauCeti.Probability.contDiff_gaussianPDFReal 0 1).comp (contDiff_piCoord 0)).mul
      ((TauCeti.Probability.contDiff_gaussianPDFReal 0 1).comp (contDiff_piCoord 1))
  have hf_meas : AEMeasurable f₀ volume := hf_cd.continuous.measurable.aemeasurable
  have hf_nn : 0 ≤ᵐ[volume] f₀ :=
    Eventually.of_forall fun v ↦ Finset.prod_nonneg fun i _ ↦ gaussianPDFReal_nonneg 0 1 (v i)
  have hP : IsProbabilityMeasure P := by
    have hint : Integrable f₀ volume :=
      Integrable.fintype_prod fun _ ↦ integrable_gaussianPDFReal 0 1
    have htot : ∫ v : Fin 2 → ℝ, f₀ v = 1 := by
      rw [integral_fintype_prod_volume_eq_pow, integral_gaussianPDFReal_eq_one 0 one_ne_zero,
        one_pow]
    exact ⟨by rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint hf_nn, htot, ENNReal.ofReal_one]⟩
  have hB_law : ∀ Ψ : (Fin 2 → ℝ) → Fin 2 → ℝ, Continuous Ψ → HasCompactSupport Ψ →
      ∫ v : Fin 2 → ℝ, ∑ b : Fin 2, Ψ v b * B t x v b =
        ∫ ω, ∑ b : Fin 2, Ψ (u ω) b * u_x ω b ∂P := fun Ψ _ _ ↦ by
    rw [TauCeti.Probability.integral_withDensity_ofReal hf_meas hf_nn]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    simp [B, u, u_x, smul_eq_mul]; ring
  have hm_law : ∀ Ψ : (Fin 2 → ℝ) → Fin 2 → ℝ, Continuous Ψ → HasCompactSupport Ψ →
      ∫ v : Fin 2 → ℝ, ∑ a : Fin 2, Ψ v a * (m t x v a * f t x v) =
        ∫ ω, ∑ a : Fin 2, Ψ (u ω) a * visc ω a ∂P := fun Ψ _ _ ↦ by
    rw [TauCeti.Probability.integral_withDensity_ofReal hf_meas hf_nn]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    simp [m, f, u, visc, smul_eq_mul]; ring
  have hg_cd : ContDiff ℝ 2 g := contDiff_pi.mpr fun a ↦
    ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) a).contDiff).pow 2).div_const
      2).add
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff).mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff))
  have hB_cd : ContDiff ℝ 1 (B t x) := contDiff_pi.mpr fun j ↦ (contDiff_piCoord j).mul hf_cd
  have hm_cd : ContDiff ℝ 1 (m t x) :=
    contDiff_pi.mpr fun a ↦ ((contDiff_piCoord a).pow 2).add contDiff_const
  have hφ_cd : ContDiff ℝ 1 φ := b.contDiff
  have hφ_supp : HasCompactSupport φ := b.hasCompactSupport
  have hint1 : Integrable (fun ω ↦ ∑ a : Fin 2,
      deriv (fun s ↦ φ (Function.update (u ω) a s)) (u ω a) *
        (∑ b : Fin 2, deriv (fun r ↦ g (Function.update (u ω) b r) a) (u ω b) * u_x ω b)) P := by
    have hcont : Continuous (fun ω : Fin 2 → ℝ ↦ ∑ a : Fin 2,
        deriv (fun s ↦ φ (Function.update ω a s)) (ω a) *
          (∑ b : Fin 2, deriv (fun r ↦ g (Function.update ω b r) a) (ω b) * ω b)) :=
      continuous_finsetSum Finset.univ fun a _ ↦ (continuous_deriv_update_pi hφ_cd a).mul
        (continuous_finsetSum Finset.univ fun b _ ↦ (continuous_deriv_update_pi
          ((contDiff_piCoord a).comp (hg_cd.of_le one_le_two)) b).mul (continuous_apply b))
    have hsupp : HasCompactSupport (fun ω : Fin 2 → ℝ ↦ ∑ a : Fin 2,
        deriv (fun s ↦ φ (Function.update ω a s)) (ω a) *
          (∑ b : Fin 2, deriv (fun r ↦ g (Function.update ω b r) a) (ω b) * ω b)) :=
      HasCompactSupport.of_support_subset_isCompact (hφ_supp.fderiv ℝ) fun v hv ↦ by
        by_contra hnot
        have h0 : fderiv ℝ φ v = 0 := image_eq_zero_of_notMem_tsupport hnot
        exact hv (Finset.sum_eq_zero fun a _ ↦ by simp [deriv_update_pi_eq hφ_cd v a, h0])
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hint2 : Integrable (fun ω ↦ ∑ a : Fin 2,
      deriv (fun s ↦ φ (Function.update (u ω) a s)) (u ω a) * visc ω a) P := by
    have hcont : Continuous (fun ω : Fin 2 → ℝ ↦ ∑ a : Fin 2,
        deriv (fun s ↦ φ (Function.update ω a s)) (ω a) * ((ω a) ^ 2 + 1)) :=
      continuous_finsetSum Finset.univ fun a _ ↦
        (continuous_deriv_update_pi hφ_cd a).mul (((continuous_apply a).pow 2).add continuous_const)
    have hsupp : HasCompactSupport (fun ω : Fin 2 → ℝ ↦ ∑ a : Fin 2,
        deriv (fun s ↦ φ (Function.update ω a s)) (ω a) * ((ω a) ^ 2 + 1)) :=
      HasCompactSupport.of_support_subset_isCompact (hφ_supp.fderiv ℝ) fun v hv ↦ by
        by_contra hnot
        have h0 : fderiv ℝ φ v = 0 := image_eq_zero_of_notMem_tsupport hnot
        exact hv (Finset.sum_eq_zero fun a _ ↦ by simp [deriv_update_pi_eq hφ_cd v a, h0])
    exact hcont.integrable_of_hasCompactSupport hsupp
  refine ⟨hP, b.one_of_mem_closedBall (by simp [b]), ?_,
    system_single_pdf_weak_of_pde (Eventually.of_forall fun ω a ↦ by simp [u_t])
      hB_law hm_law hφ_cd hφ_supp hg_cd hB_cd hm_cd hf_cd hint1 hint2⟩
  simp only [f, f₀, Fin.prod_univ_two, Pi.zero_apply]
  exact mul_ne_zero (gaussianPDFReal_pos 0 1 0 one_ne_zero).ne'
    (gaussianPDFReal_pos 0 1 0 one_ne_zero).ne'

/-- Explicit 1D linear advection witness (`n = 1`, `g(v) = c * v`, `m = 0`,
`B(t,x,v) = -∂_x F(t,x,v)` where `∂_v F = f`): the true operator `systemSinglePdfOp` vanishes
whereas the printed `+` sign in `SPP_scalar.tex` lines 864 & 876 leaves a nonzero residual
`-2 * c * ∂_x f`. -/
theorem system_linear_advection_sign_erratum {c : ℝ} {F f : ℝ → ℝ → (Fin 1 → ℝ) → ℝ}
    {t x : ℝ} {v : Fin 1 → ℝ}
    (hf : ∀ s y w, deriv (fun r ↦ F s y (Function.update w 0 r)) (w 0) = f s y w)
    (hF_adv : ∀ w, deriv (fun s ↦ F s x w) t + c * deriv (fun y ↦ F t y w) x = 0)
    (hF_tx : HasDerivAt (fun s ↦ deriv (fun r ↦ F s x (Function.update v 0 r)) (v 0))
      (deriv (fun r ↦ deriv (fun s ↦ F s x (Function.update v 0 r)) t) (v 0)) t)
    (hF_vx : HasDerivAt (fun r ↦ deriv (fun y ↦ F t y (Function.update v 0 r)) x)
      (deriv (fun y ↦ deriv (fun r ↦ F t y (Function.update v 0 r)) (v 0)) x) (v 0))
    (hF_vx2 : HasDerivAt (fun y ↦ deriv (fun r ↦ F t y (Function.update v 0 r)) (v 0))
      (deriv (fun r ↦ deriv (fun y ↦ F t y (Function.update v 0 r)) x) (v 0)) x) :
    systemSinglePdfOp (fun w _ ↦ c * w 0)
      (fun s y w _ ↦ -deriv (fun z ↦ F s z w) y) (fun _ _ _ _ ↦ 0) f t x v = 0 ∧
      deriv (fun s ↦ f s x v) t +
        systemSingleFluxDiv (fun w _ ↦ c * w 0)
          (fun s y w _ ↦ -deriv (fun z ↦ F s z w) y) t x v =
        -2 * c * deriv (fun y ↦ f t y v) x := by
  have hx : deriv (fun y ↦ f t y v) x =
      deriv (fun y ↦ deriv (fun r ↦ F t y (Function.update v 0 r)) (v 0)) x := by
    congr 1; ext y; exact (hf t y v).symm
  have hflux : systemSingleFluxDiv (fun w _ ↦ c * w 0)
      (fun s y w _ ↦ -deriv (fun z ↦ F s z w) y) t x v =
      -c * deriv (fun y ↦ f t y v) x := by
    simp only [systemSingleFluxDiv, Fin.sum_univ_one, Function.update_self, deriv_const_mul_field,
      deriv_id'']
    rw [deriv.fun_neg, hx, hF_vx2.deriv]; ring
  have hdt : deriv (fun s ↦ f s x v) t = -c * deriv (fun y ↦ f t y v) x := by
    have ht : deriv (fun s ↦ f s x v) t =
        deriv (fun s ↦ deriv (fun r ↦ F s x (Function.update v 0 r)) (v 0)) t := by
      congr 1; ext s; exact (hf s x v).symm
    have hfun : (fun r ↦ deriv (fun s ↦ F s x (Function.update v 0 r)) t) =
        fun r ↦ (-c) * deriv (fun y ↦ F t y (Function.update v 0 r)) x := by
      ext r; linarith [hF_adv (Function.update v 0 r)]
    rw [ht, hF_tx.deriv, hfun, deriv_const_mul _ hF_vx.differentiableAt, hx, hF_vx2.deriv]
  have hm0 : (∑ a : Fin 1,
      deriv (fun s ↦ (0 : ℝ) * f t x (Function.update v a s)) (v a)) = 0 := by
    simp
  refine ⟨?_, ?_⟩
  · simp only [systemSinglePdfOp, hm0, add_zero, hdt, hflux]; ring
  · rw [hdt, hflux]; ring

/-- Marginal single-point PDF $f^j(t,x,v^j) = \int_{\mathbb{R}^m} f(t,x,v)\, \prod_{i\ne j} dv^i$
(`line 883`). -/
@[expose] noncomputable def systemMarginalPdf {m : ℕ} (f : ℝ → ℝ → (Fin (m + 1) → ℝ) → ℝ)
    (j : Fin (m + 1)) (t x vj : ℝ) : ℝ :=
  ∫ w : Fin m → ℝ, f t x (Fin.insertNth (α := fun _ ↦ ℝ) j vj w)

/-- Marginal single-point flux $\int_{\mathbb{R}^m} B^j(t,x,v)\, \prod_{i\ne j} dv^i$
(`line 883`). -/
@[expose] noncomputable def systemMarginalFlux {m : ℕ}
    (B : ℝ → ℝ → (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ)
    (j : Fin (m + 1)) (t x vj : ℝ) : ℝ :=
  ∫ w : Fin m → ℝ, B t x (Fin.insertNth (α := fun _ ↦ ℝ) j vj w) j

/-- Marginal transport identity $\partial_x f^j = -\partial_{v^j} \int_{\mathbb{R}^m} B^j
\prod_{i\ne j} dv^i$ (`line 883`). -/
theorem deriv_x_systemMarginalPdf_eq_neg_deriv_v {m : ℕ}
    {f : ℝ → ℝ → (Fin (m + 1) → ℝ) → ℝ}
    {B : ℝ → ℝ → (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ}
    (j : Fin (m + 1)) (t x vj : ℝ)
    (hx_int : HasDerivAt (fun y ↦ systemMarginalPdf f j t y vj)
      (∫ w : Fin m → ℝ, deriv (fun y ↦ f t y (Fin.insertNth (α := fun _ ↦ ℝ) j vj w)) x) x)
    (hv_int : HasDerivAt (fun r ↦ systemMarginalFlux B j t x r)
      (∫ w : Fin m → ℝ, deriv (fun r ↦ B t x (Fin.insertNth (α := fun _ ↦ ℝ) j r w) j) vj) vj)
    (hdiv : ∀ w : Fin m → ℝ,
      deriv (fun y ↦ f t y (Fin.insertNth (α := fun _ ↦ ℝ) j vj w)) x =
        - ∑ a : Fin (m + 1),
            deriv (fun r ↦ B t x
              (Function.update (Fin.insertNth (α := fun _ ↦ ℝ) j vj w) a r) a)
              (Fin.insertNth (α := fun _ ↦ ℝ) j vj w a))
    (hint_div : ∀ a : Fin (m + 1), Integrable (fun w : Fin m → ℝ ↦
      deriv (fun r ↦ B t x
        (Function.update (Fin.insertNth (α := fun _ ↦ ℝ) j vj w) a r) a)
        (Fin.insertNth (α := fun _ ↦ ℝ) j vj w a)) volume)
    (hvanish : ∀ a : Fin (m + 1), a ≠ j →
      ∫ w : Fin m → ℝ,
        deriv (fun r ↦ B t x
          (Function.update (Fin.insertNth (α := fun _ ↦ ℝ) j vj w) a r) a)
          (Fin.insertNth (α := fun _ ↦ ℝ) j vj w a) = 0) :
    deriv (fun y ↦ systemMarginalPdf f j t y vj) x =
      - deriv (fun r ↦ systemMarginalFlux B j t x r) vj := by
  rw [hx_int.deriv, hv_int.deriv]
  have hsum : ∫ w : Fin m → ℝ, deriv (fun y ↦ f t y (Fin.insertNth (α := fun _ ↦ ℝ) j vj w)) x =
      - ∑ a : Fin (m + 1), ∫ w : Fin m → ℝ,
          deriv (fun r ↦ B t x
            (Function.update (Fin.insertNth (α := fun _ ↦ ℝ) j vj w) a r) a)
            (Fin.insertNth (α := fun _ ↦ ℝ) j vj w a) := by
    simp_rw [hdiv]
    rw [integral_neg, integral_finsetSum Finset.univ fun a _ ↦ hint_div a]
  rw [hsum, Finset.sum_eq_single j (fun a _ ha ↦ hvanish a ha)
    (fun h ↦ absurd (Finset.mem_univ j) h)]
  have hupd : ∀ w r,
      Function.update (Fin.insertNth (α := fun _ ↦ ℝ) j vj w) j r =
        Fin.insertNth (α := fun _ ↦ ℝ) j r w := by
    intro w r; ext i; refine Fin.succAboveCases j ?_ ?_ i <;> simp
  simp_rw [hupd, Fin.insertNth_apply_same]

/-- Marginal integral relation (`line 885`):
$\int_{\mathbb{R}^m} \bigl(B^j + \int_{-\infty}^{v^j}
\partial_x f(t,x,v^1,\dots,\tilde{v}^j,\dots,v^n)\, d\tilde{v}^j\bigr) \prod_{i\ne j} dv^i = 0$. -/
theorem system_marginal_integral_eq_zero {m : ℕ}
    {f : ℝ → ℝ → (Fin (m + 1) → ℝ) → ℝ}
    {B : ℝ → ℝ → (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ}
    (j : Fin (m + 1)) (t x vj : ℝ)
    (hdiv : ∀ (w : Fin m → ℝ) (r : ℝ),
      deriv (fun y ↦ f t y (Fin.insertNth (α := fun _ ↦ ℝ) j r w)) x =
        -(deriv (fun s ↦ B t x (Fin.insertNth (α := fun _ ↦ ℝ) j s w) j) r +
            ∑ a ∈ Finset.univ.erase j,
              deriv (fun s ↦ B t x
                (Function.update (Fin.insertNth (α := fun _ ↦ ℝ) j r w) a s) a)
                (Fin.insertNth (α := fun _ ↦ ℝ) j r w a)))
    (hB_deriv : ∀ (w : Fin m → ℝ) (r : ℝ),
      HasDerivAt (fun s ↦ B t x (Fin.insertNth (α := fun _ ↦ ℝ) j s w) j)
        (deriv (fun s ↦ B t x (Fin.insertNth (α := fun _ ↦ ℝ) j s w) j) r) r)
    (hB_int : ∀ w : Fin m → ℝ,
      IntegrableOn (fun r ↦ deriv (fun s ↦ B t x
        (Fin.insertNth (α := fun _ ↦ ℝ) j s w) j) r) (Set.Iic vj))
    (hB_bot : ∀ w : Fin m → ℝ,
      Filter.Tendsto (fun r ↦ B t x (Fin.insertNth (α := fun _ ↦ ℝ) j r w) j) Filter.atBot (𝓝 0))
    (hcross_int : ∀ w : Fin m → ℝ,
      IntegrableOn (fun r ↦ ∑ a ∈ Finset.univ.erase j,
        deriv (fun s ↦ B t x
          (Function.update (Fin.insertNth (α := fun _ ↦ ℝ) j r w) a s) a)
          (Fin.insertNth (α := fun _ ↦ ℝ) j r w a)) (Set.Iic vj))
    (hcross_zero : ∫ w : Fin m → ℝ,
      ∫ r in Set.Iic vj, ∑ a ∈ Finset.univ.erase j,
        deriv (fun s ↦ B t x
          (Function.update (Fin.insertNth (α := fun _ ↦ ℝ) j r w) a s) a)
          (Fin.insertNth (α := fun _ ↦ ℝ) j r w a) = 0) :
    ∫ w : Fin m → ℝ,
      (B t x (Fin.insertNth (α := fun _ ↦ ℝ) j vj w) j +
        ∫ r in Set.Iic vj, deriv (fun y ↦ f t y (Fin.insertNth (α := fun _ ↦ ℝ) j r w)) x) = 0 := by
  have hpt : ∀ w : Fin m → ℝ,
      B t x (Fin.insertNth (α := fun _ ↦ ℝ) j vj w) j +
        ∫ r in Set.Iic vj, deriv (fun y ↦ f t y (Fin.insertNth (α := fun _ ↦ ℝ) j r w)) x =
      - ∫ r in Set.Iic vj, ∑ a ∈ Finset.univ.erase j,
          deriv (fun s ↦ B t x
            (Function.update (Fin.insertNth (α := fun _ ↦ ℝ) j r w) a s) a)
            (Fin.insertNth (α := fun _ ↦ ℝ) j r w a) := by
    intro w
    have hftc := integral_Iic_of_hasDerivAt_of_tendsto'
      (fun r _ ↦ hB_deriv w r) (hB_int w) (hB_bot w)
    rw [sub_zero] at hftc
    have hfx : ∫ r in Set.Iic vj, deriv (fun y ↦ f t y (Fin.insertNth (α := fun _ ↦ ℝ) j r w)) x =
        - B t x (Fin.insertNth (α := fun _ ↦ ℝ) j vj w) j -
          ∫ r in Set.Iic vj, ∑ a ∈ Finset.univ.erase j,
            deriv (fun s ↦ B t x
              (Function.update (Fin.insertNth (α := fun _ ↦ ℝ) j r w) a s) a)
              (Fin.insertNth (α := fun _ ↦ ℝ) j r w a) := by
      simp_rw [hdiv w]
      rw [integral_neg, integral_add (hB_int w) (hcross_int w), hftc]
      ring
    linarith
  simp_rw [hpt]
  rw [integral_neg, hcross_zero, neg_zero]

end HyperbolicSystems1D

end Papers.arxiv_2509_05039
end
