module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Paddeu, Alessandro Socionovo,
   "Strictly Abnormal Geodesics with a Degeneracy Point in the Interior of Their Domain",
   arXiv:2505.11284v1, https://arxiv.org/abs/2505.11284v1, DOI: https://doi.org/10.1137/25m1793997.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11284.MartinetSurface

import PaperLib.Optimization.Control.MaximumPrinciple.Nonlinear
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Papers.arxiv_2505_11284.PontryaginControl

/-!
# Theorem 2.2: Pontryagin Maximum Principle for Sub-Riemannian Minimizers

Proves **Theorem 2.2 (Pontryagin Maximum Principle)** (`\label{thm:pmp}`,
`main.tex:270–286`) under standard Lean axioms by embedding the
energy-minimization problem for constant-speed horizontal curves on `cylinderOpens Ω` into the
fixed-horizon nonlinear Pontryagin Maximum Principle
(`Dynamics.pontryagin_maximum_principle_fixedHorizon`), and exports the geodesic corollary.

## Main declarations

- `Papers.«arxiv-2505.11284».pontryagin_maximum_principle_normal_or_abnormal`:
  every length-minimizing horizontal curve parametrized by a constant multiple of arc-length on
  `[t₁, t₂]` is either normal or abnormal on `[t₁, t₂]`.
- `Papers.«arxiv-2505.11284».IsSubRiemannianGeodesicOn.isNormalCurveOn_or_isAbnormalCurveOn`:
  every sub-Riemannian geodesic on `[t₁, t₂]` (`t₁ ≤ t₂`) is either normal or abnormal on
  `[t₁, t₂]`.

## Source correspondence

- `main.tex` Section 2, Theorem 2.2 (`\label{thm:pmp}`,
  `main.tex:270–286`): `pontryagin_maximum_principle_normal_or_abnormal`,
  `IsSubRiemannianGeodesicOn.isNormalCurveOn_or_isAbnormalCurveOn`.
-/

public section

noncomputable section

open Bundle ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace
open scoped Bundle ContDiff ENNReal Manifold Topology

namespace Papers.arxiv_2505_11284

section MainTheorem

private def pX1 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
private def pX2 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
private def pX3 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
private def planeInl : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ))

private def evalBilin (u : ℝ × ℝ) : ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ u).comp (ContinuousLinearMap.apply ℝ ((ℝ × ℝ) →L[ℝ] ℝ) u)

private lemma interior_max_quad_linear {g0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}
    (hsymm : ∀ u v, g0 u v = g0 v u) {R lam a b : ℝ} {u₀ : ℝ × ℝ} (hu₀ : ‖u₀‖ < R)
    (hmax : ∀ v ∈ Metric.closedBall (0 : ℝ × ℝ) R,
      a * v.1 + b * v.2 - (lam / 2) * g0 v v ≤ a * u₀.1 + b * u₀.2 - (lam / 2) * g0 u₀ u₀) :
    ∀ w : ℝ × ℝ, a * w.1 + b * w.2 = lam * g0 u₀ w := by
  intro w
  let φ : ℝ → ℝ := fun s ↦
    a * (u₀ + s • w).1 + b * (u₀ + s • w).2 - (lam / 2) * g0 (u₀ + s • w) (u₀ + s • w)
  have hpoly : ∀ s : ℝ, φ s =
      (a * u₀.1 + b * u₀.2 - (lam / 2) * g0 u₀ u₀) +
        s * (a * w.1 + b * w.2 - lam * g0 u₀ w) - (lam / 2) * g0 w w * s ^ 2 := fun s ↦ by
    simp only [φ, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_add,
      map_smul, add_apply, smul_apply, hsymm w u₀]
    ring
  have hloc : IsLocalMax φ 0 := by
    have hδ : 0 < (R - ‖u₀‖) / (‖w‖ + 1) := div_pos (sub_pos.mpr hu₀) (by positivity)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
    have hmem : u₀ + s • w ∈ Metric.closedBall (0 : ℝ × ℝ) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : |s| * ‖w‖ ≤ |s| * (‖w‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg s)
      have h2 : |s| * (‖w‖ + 1) < R - ‖u₀‖ := (lt_div_iff₀ (by positivity)).mp hs
      calc ‖u₀ + s • w‖ ≤ ‖u₀‖ + ‖s • w‖ := norm_add_le _ _
        _ = ‖u₀‖ + |s| * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ R := by linarith
    simpa only [φ, zero_smul, add_zero] using hmax (u₀ + s • w) hmem
  have hd : HasDerivAt φ (a * w.1 + b * w.2 - lam * g0 u₀ w) 0 := by
    rw [funext hpoly]
    have h1 := ((hasDerivAt_const (0 : ℝ) (a * u₀.1 + b * u₀.2 - (lam / 2) * g0 u₀ u₀)).add
      ((hasDerivAt_id (0 : ℝ)).mul_const (a * w.1 + b * w.2 - lam * g0 u₀ w))).sub
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul ((lam / 2) * g0 w w))
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
  exact sub_eq_zero.mp (IsLocalMax.hasDerivAt_eq_zero hloc hd)

private lemma coord_normal_of_positive_multiplier {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (cylinderOpens Ω)) (hg : IsSmoothHorizMetricOn Ω g)
    {η : ℝ → ℝ × ℝ × ℝ} {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    (hhor : IsHorizontalACCurveOn Ω ψ η t₁ t₂)
    {p : ℝ → EuclideanSpace ℝ (Fin 4)} (hp_cont : ContinuousOn p (Icc t₁ t₂))
    {lam : ℝ} (hlam : 0 < lam)
    (hu_ae : ∀ᵐ t ∂volume.restrict (Icc t₁ t₂),
      ∀ w : ℝ × ℝ, p t 0 * w.1 + (p t 1 + p t 2 * ψ (η t)) * w.2 =
        lam * g (η t) (horizControl η t) w)
    (hp_int : ∀ t ∈ Icc t₁ t₂, ∀ h : ℝ × ℝ × ℝ,
      p t 0 * h.1 + p t 1 * h.2.1 + p t 2 * h.2.2 =
        (p t₂ 0 * h.1 + p t₂ 1 * h.2.1 + p t₂ 2 * h.2.2) +
          ∫ s in t..t₂, (p s 2 * (horizControl η s).2 * fderiv ℝ ψ (η s) h -
            (lam / 2) * fderiv ℝ g (η s) h (horizControl η s) (horizControl η s))) :
    IsNormalCurveOn Ω ψ g η (Icc t₁ t₂) := by
  rcases isHorizontalACCurveOn_iff.mp hhor with ⟨_, hmem, hac, _⟩
  have hη_cont : ContinuousOn η (Icc t₁ t₂) := by
    simpa [uIcc_of_le ht.le] using hac.continuousOn
  let q : ℝ → (ℝ × ℝ × ℝ) →L[ℝ] ℝ := fun t ↦
    (p t 0 / lam) • pX1 + (p t 1 / lam) • pX2 + (p t 2 / lam) • pX3
  let u_c : ℝ → ℝ × ℝ := fun t ↦ (g (η t)).inverse ((q t).comp (horizEmbedCLM ψ (η t)))
  have hq_cont : ContinuousOn q (Icc t₁ t₂) :=
    ((((EuclideanSpace.proj (0 : Fin 4)).continuous.comp_continuousOn hp_cont).div_const lam).smul
        continuousOn_const).add
      ((((EuclideanSpace.proj (1 : Fin 4)).continuous.comp_continuousOn hp_cont).div_const lam).smul
        continuousOn_const) |>.add
      ((((EuclideanSpace.proj (2 : Fin 4)).continuous.comp_continuousOn hp_cont).div_const lam).smul
        continuousOn_const)
  have hu_c_cont : ContinuousOn u_c (Icc t₁ t₂) := by
    have hginv : ContinuousOn (fun t ↦ (g (η t)).inverse) (Icc t₁ t₂) := fun t htI ↦
      ((((hg.contDiffOn (η t) (hmem t htI)).contDiffAt
        ((cylinderOpens Ω).isOpen.mem_nhds (hmem t htI))).clm_inverse
        (hg.isInvertible (hmem t htI))).continuousAt.comp_continuousWithinAt (hη_cont t htI))
    have hqH : ContinuousOn (fun t ↦ (q t).comp (horizEmbedCLM ψ (η t))) (Icc t₁ t₂) := by
      have hemb : ContinuousOn (fun t ↦ horizEmbedCLM ψ (η t)) (Icc t₁ t₂) := by
        have hψc : ContinuousOn (fun t ↦ ψ (η t)) (Icc t₁ t₂) :=
          hψ.continuousOn.comp hη_cont fun t htI ↦ hmem t htI
        let L₀ : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) := fun s ↦
          planeInl + s • ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod
            ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)))
        have hL₀ : Continuous L₀ := continuous_const.add (continuous_id.smul continuous_const)
        refine (hL₀.comp_continuousOn hψc).congr fun t _ ↦ ?_
        refine ContinuousLinearMap.ext fun v ↦ ?_; ext <;> simp [L₀, planeInl]
      exact (ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × ℝ × ℝ) ℝ).continuous₂.comp_continuousOn
        (hq_cont.prodMk hemb)
    exact hginv.clm_apply hqH
  have hu_ae_eq : ∀ᵐ t ∂volume.restrict (Icc t₁ t₂), horizControl η t = u_c t := by
    filter_upwards [hu_ae, ae_restrict_mem measurableSet_Icc] with t htw htI
    have hgu : g (η t) (horizControl η t) = (q t).comp (horizEmbedCLM ψ (η t)) := by
      refine ContinuousLinearMap.ext fun w ↦ ?_
      have hw := htw w
      simp only [q, comp_apply, add_apply, smul_apply, pX1, pX2, pX3,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', horizEmbedCLM_apply,
        smul_eq_mul]
      field_simp [hlam.ne']; linarith
    have hinv := (hg.isInvertible (hmem t htI)).inverse_apply_self (horizControl η t)
    rw [hgu] at hinv; exact hinv.symm
  let Fη : ℝ → ℝ × ℝ × ℝ := fun t ↦ horizEmbedCLM ψ (η t) (u_c t)
  have hFη_cont : ContinuousOn Fη (Icc t₁ t₂) := by
    have hψc : ContinuousOn (fun t ↦ ψ (η t)) (Icc t₁ t₂) :=
      hψ.continuousOn.comp hη_cont fun t htI ↦ hmem t htI
    refine ((continuousOn_fst.comp hu_c_cont (mapsTo_univ _ _)).prodMk
      ((continuousOn_snd.comp hu_c_cont (mapsTo_univ _ _)).prodMk
        (hψc.mul (continuousOn_snd.comp hu_c_cont (mapsTo_univ _ _))))).congr fun t _ ↦ ?_
    simp [Fη, horizEmbedCLM_apply]
  have hη_int : ∀ t ∈ Icc t₁ t₂, η t = η t₁ + ∫ s in t₁..t, Fη s := fun t htI ↦ by
    have hsub : uIcc t₁ t ⊆ uIcc t₁ t₂ := by
      rw [uIcc_of_le htI.1, uIcc_of_le ht.le]; exact Icc_subset_Icc_right htI.2
    have h1 := integral_deriv_sub_triple (hac.mono hsub)
    have h2 : ∫ s in t₁..t, deriv η s = ∫ s in t₁..t, Fη s := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae : ∀ᵐ s ∂volume.restrict (uIoc t₁ t),
          deriv η s = (horizControl η s).1 • horizFrame ψ 0 (η s) +
            (horizControl η s).2 • horizFrame ψ 1 (η s) ∧ horizControl η s = u_c s :=
        ae_restrict_of_ae_restrict_of_subset
          (by rw [uIoc_of_le htI.1]; exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right htI.2))
          (hhor.ae_deriv_eq_horizControl.and hu_ae_eq)
      rw [ae_restrict_iff' measurableSet_uIoc] at hae
      filter_upwards [hae] with s hs hsI
      rw [(hs hsI).1, (hs hsI).2, ← horizEmbedCLM_eq_smul_horizFrame]
    rw [h2] at h1; exact eq_add_of_sub_eq' h1.symm
  let Fq : ℝ → (ℝ × ℝ × ℝ) →L[ℝ] ℝ := fun t ↦
    (q t (0, 0, 1) * (u_c t).2) • fderiv ℝ ψ (η t) -
      (1 / 2 : ℝ) • (((ContinuousLinearMap.apply ℝ ℝ (u_c t)).comp
        (ContinuousLinearMap.apply ℝ ((ℝ × ℝ) →L[ℝ] ℝ) (u_c t))).comp (fderiv ℝ g (η t)))
  have hFq_cont : ContinuousOn Fq (Icc t₁ t₂) := by
    have hdψ : ContinuousOn (fun t ↦ fderiv ℝ ψ (η t)) (Icc t₁ t₂) := fun t htI ↦
      ((((hψ (η t) (hmem t htI)).contDiffAt
        ((cylinderOpens Ω).isOpen.mem_nhds (hmem t htI))).continuousAt_fderiv
        (by simp)).comp_continuousWithinAt (hη_cont t htI))
    have hdg : ContinuousOn (fun t ↦ fderiv ℝ g (η t)) (Icc t₁ t₂) := fun t htI ↦
      ((((hg.contDiffOn (η t) (hmem t htI)).contDiffAt
        ((cylinderOpens Ω).isOpen.mem_nhds (hmem t htI))).continuousAt_fderiv
        (by simp)).comp_continuousWithinAt (hη_cont t htI))
    have hq3 : ContinuousOn (fun t ↦ q t (0, 0, 1)) (Icc t₁ t₂) :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn
        hq_cont
    have hev_c : ContinuousOn (fun t ↦ evalBilin (u_c t)) (Icc t₁ t₂) := by
      have h1 : Continuous (fun u : ℝ × ℝ ↦ ContinuousLinearMap.apply ℝ ℝ u) :=
        (ContinuousLinearMap.flip (ContinuousLinearMap.id ℝ ((ℝ × ℝ) →L[ℝ] ℝ))).continuous
      have h2 : Continuous (fun u : ℝ × ℝ ↦ ContinuousLinearMap.apply ℝ ((ℝ × ℝ) →L[ℝ] ℝ) u) :=
        (ContinuousLinearMap.flip
          (ContinuousLinearMap.id ℝ ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ))).continuous
      exact ((ContinuousLinearMap.compL ℝ ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) ((ℝ × ℝ) →L[ℝ] ℝ) ℝ
        ).continuous₂.comp (h1.prodMk h2)).comp_continuousOn hu_c_cont
    have hterm2 := (ContinuousLinearMap.compL ℝ (ℝ × ℝ × ℝ)
      ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) ℝ).continuous₂.comp_continuousOn (hev_c.prodMk hdg)
    exact ((hq3.mul (continuousOn_snd.comp hu_c_cont (mapsTo_univ _ _))).smul hdψ).sub
      ((continuousOn_const (c := (1 / 2 : ℝ))).smul hterm2)
  have hq_int : ∀ t ∈ Icc t₁ t₂, q t = q t₂ + ∫ s in t..t₂, Fq s := fun t htI ↦ by
    refine ContinuousLinearMap.ext fun h ↦ ?_
    have hint_Fq : IntervalIntegrable Fq volume t t₂ :=
      (hFq_cont.mono (Icc_subset_Icc_left htI.1)).intervalIntegrable_of_Icc htI.2
    change q t h = q t₂ h + (ContinuousLinearMap.apply ℝ ℝ h) (∫ s in t..t₂, Fq s)
    rw [← (ContinuousLinearMap.apply ℝ ℝ h).intervalIntegral_comp_comm hint_Fq]
    have hLHS : q t h = (p t 0 * h.1 + p t 1 * h.2.1 + p t 2 * h.2.2) / lam := by
      simp only [q, add_apply, smul_apply, comp_apply, pX1, pX2, pX3,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]; ring
    have hRHS0 : q t₂ h = (p t₂ 0 * h.1 + p t₂ 1 * h.2.1 + p t₂ 2 * h.2.2) / lam := by
      simp only [q, add_apply, smul_apply, comp_apply, pX1, pX2, pX3,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]; ring
    rw [hLHS, hRHS0, hp_int t htI h, add_div, ← intervalIntegral.integral_div]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ s ∂volume.restrict (uIoc t t₂), horizControl η s = u_c s :=
      ae_restrict_of_ae_restrict_of_subset
        (by rw [uIoc_of_le htI.2]; exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_left htI.1))
        hu_ae_eq
    rw [ae_restrict_iff' measurableSet_uIoc] at hae
    filter_upwards [hae] with s hs hsI
    rw [hs hsI]
    simp only [Fq, q, apply_apply, sub_apply, add_apply, smul_apply, comp_apply,
      pX1, pX2, pX3, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      mul_zero, zero_add, mul_one]
    field_simp [hlam.ne']
  have hη_deriv : ∀ t ∈ Icc t₁ t₂, HasDerivWithinAt η (Fη t) (Icc t₁ t₂) t := fun t htI ↦
    ((hasDerivWithinAt_integral_right_of_continuousOn ht.le hFη_cont htI).const_add (η t₁)).congr
      (fun s hs ↦ hη_int s hs) (hη_int t htI)
  have hq_deriv : ∀ t ∈ Icc t₁ t₂, HasDerivWithinAt q (-Fq t) (Icc t₁ t₂) t := fun t htI ↦
    ((hasDerivWithinAt_integral_left_of_continuousOn ht.le hFq_cont htI).const_add (q t₂)).congr
      (fun s hs ↦ hq_int s hs) (hq_int t htI)
  let lift : ℝ → TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω) := fun t ↦ by
    classical
    exact if h : η t ∈ cylinderOpens Ω then cotangentOfCoord (cylinderOpens Ω) (η t) h (q t)
      else cotangentOfCoord (cylinderOpens Ω) (η t₁) (hmem t₁ (left_mem_Icc.mpr ht.le)) 0
  refine isNormalCurveOn_iff.mpr ⟨(isHorizontalOnInterval_Icc_iff ht.le).mpr hhor, lift,
    isCotangentLiftOn_iff.mpr fun t htI ↦ by
      simp only [lift, hmem t htI, ↓reduceDIte, proj_cotangentOfCoord], ?_⟩
  rw [solvesHamiltonEquationsOn_iff_hasDerivWithinAt]
  intro t htI
  have hco : ∀ s ∈ Icc t₁ t₂, cotangentCoord (cylinderOpens Ω) (lift s) = (η s, q s) :=
    fun s hs ↦ by simp only [lift, hmem s hs, ↓reduceDIte, cotangentCoord_cotangentOfCoord]
  rw [hco t htI, hamiltonianVectorField_coordHamiltonian_normalKinetic hψ hg (hmem t htI) (q t)]
  have hprod : HasDerivWithinAt (fun s ↦ (η s, q s)) (Fη t, -Fq t) (Icc t₁ t₂) t :=
    (hη_deriv t htI).prodMk (hq_deriv t htI)
  exact hprod.congr hco (hco t htI)

private lemma abnormal_of_zero_multiplier {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}
    {ζ : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω) ℝ 1}
    (hψ : ContDiffOn ℝ ∞ ψ (cylinderOpens Ω))
    (hζ : IsAnnihilatingOneForm Ω ψ ζ)
    {η : ℝ → ℝ × ℝ × ℝ} {t₁ t₂ c : ℝ} (ht : t₁ < t₂) (hc : 0 < c)
    (hhor : IsHorizontalACCurveOn Ω ψ η t₁ t₂)
    (hspeed : ∀ᵐ t ∂volume.restrict (Icc t₁ t₂), horizSpeed g η t = c)
    {p : ℝ → EuclideanSpace ℝ (Fin 4)} (hp_cont : ContinuousOn p (Icc t₁ t₂))
    (hp_ne : ∀ t ∈ Icc t₁ t₂, p t ≠ 0)
    (hp3 : ∀ t ∈ Icc t₁ t₂, p t 3 = 0)
    (hmax0 : ∀ᵐ t ∂volume.restrict (Icc t₁ t₂),
      p t 0 = 0 ∧ p t 1 + p t 2 * ψ (η t) = 0)
    (hp_deriv : ∀ᵐ t ∂volume.restrict (Ioo t₁ t₂),
      HasDerivAt (fun s ↦ p s 0) (-(p t 2 * partialX1 ψ (η t) * (horizControl η t).2)) t ∧
      HasDerivAt (fun s ↦ p s 1) (-(p t 2 * partialX2 ψ (η t) * (horizControl η t).2)) t ∧
      HasDerivAt (fun s ↦ p s 2) (-(p t 2 * partialX3 ψ (η t) * (horizControl η t).2)) t) :
    IsAbnormalCurveOn ψ ζ η (Icc t₁ t₂) := by
  rcases isHorizontalACCurveOn_iff.mp hhor with ⟨_, hmem, hac, _⟩
  have hη_cont : ContinuousOn η (Icc t₁ t₂) := by
    simpa [uIcc_of_le ht.le] using hac.continuousOn
  have hp0_all : ∀ t ∈ Icc t₁ t₂, p t 0 = 0 :=
    eq_zero_of_continuousOn_of_ae_zero ht
      ((EuclideanSpace.proj (0 : Fin 4)).continuous.comp_continuousOn hp_cont)
      (hmax0.mono fun _ h ↦ h.1)
  have hcomb_all : ∀ t ∈ Icc t₁ t₂, p t 1 + p t 2 * ψ (η t) = 0 :=
    eq_zero_of_continuousOn_of_ae_zero ht
      (((EuclideanSpace.proj (1 : Fin 4)).continuous.comp_continuousOn hp_cont).add
        (((EuclideanSpace.proj (2 : Fin 4)).continuous.comp_continuousOn hp_cont).mul
          (hψ.continuousOn.comp hη_cont fun t htI ↦ hmem t htI)))
      (hmax0.mono fun _ h ↦ h.2)
  have hp2_ne : ∀ t ∈ Icc t₁ t₂, p t 2 ≠ 0 := fun t htI hp20 ↦ by
    apply hp_ne t htI
    ext i; fin_cases i
    · exact hp0_all t htI
    · have h1 := hcomb_all t htI; rw [hp20, zero_mul, add_zero] at h1; exact h1
    · exact hp20
    · exact hp3 t htI
  have hη_ae_d : ∀ᵐ t ∂volume.restrict (Ioo t₁ t₂),
      HasDerivAt η ((horizControl η t).1, (horizControl η t).2,
        ψ (η t) * (horizControl η t).2) t := by
    have hd := ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
      ((ae_restrict_iff' measurableSet_Icc).mpr (ae_diff_triple hac |>.mono fun t ht' hI ↦
        ht' (by rwa [uIcc_of_le ht.le])) |>.and hhor.ae_deriv_eq_horizControl)
    filter_upwards [hd] with t ⟨hdiff, hhor_t⟩
    have heq : deriv η t = ((horizControl η t).1, (horizControl η t).2,
        ψ (η t) * (horizControl η t).2) := by
      rw [hhor_t]; ext <;> simp [mul_comm]
    exact heq ▸ hdiff.hasDerivAt
  have hpx1_ae : ∀ᵐ t ∂volume.restrict (Icc t₁ t₂), partialX1 ψ (η t) = 0 := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    have hsp_oo := ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hspeed
    filter_upwards [hp_deriv, hη_ae_d, hsp_oo, ae_restrict_mem measurableSet_Ioo] with
      t ⟨hd0, hd1, hd2⟩ hηd hsp ht_oo
    have htI : t ∈ Icc t₁ t₂ := Ioo_subset_Icc_self ht_oo
    have hev0 : (fun s ↦ p s 0) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht_oo] with s hs using hp0_all s (Ioo_subset_Icc_self hs)
    have h0_zero : -(p t 2 * partialX1 ψ (η t) * (horizControl η t).2) = 0 :=
      hd0.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev0)
    have hev1 : (fun s ↦ p s 1 + p s 2 * ψ (η s)) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht_oo] with s hs using
        hcomb_all s (Ioo_subset_Icc_self hs)
    have hψ_diff : DifferentiableAt ℝ ψ (η t) :=
      ((hψ (η t) (hmem t htI)).contDiffAt
        ((cylinderOpens Ω).isOpen.mem_nhds (hmem t htI))).differentiableAt (by simp)
    have hψ_comp : HasDerivAt (fun s ↦ ψ (η s))
        ((horizControl η t).1 * partialX1 ψ (η t) + (horizControl η t).2 * partialX2 ψ (η t) +
          (ψ (η t) * (horizControl η t).2) * partialX3 ψ (η t)) t :=
      (hψ_diff.hasFDerivAt.comp_hasDerivAt t hηd).congr_deriv (fderiv_apply_eq_partials hψ_diff _)
    have hcomb_d := hd1.add (hd2.mul hψ_comp)
    have h1_zero := hcomb_d.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev1)
    have hu_ne : horizControl η t ≠ 0 := by
      intro hu0
      have hsq : horizSpeed g η t = 0 := by
        rw [horizSpeed_apply, horizMetricEval_apply, ← horizControl_apply, hu0]; simp
      linarith
    have h1_simp : p t 2 * partialX1 ψ (η t) * (horizControl η t).1 = 0 := by linarith
    have h2_simp : p t 2 * partialX1 ψ (η t) * (horizControl η t).2 = 0 := by linarith
    have hp2_t := hp2_ne t htI
    by_contra hpx
    have hu1 : (horizControl η t).1 = 0 :=
      (mul_eq_zero.mp h1_simp).resolve_left (mul_ne_zero hp2_t hpx)
    have hu2 : (horizControl η t).2 = 0 :=
      (mul_eq_zero.mp h2_simp).resolve_left (mul_ne_zero hp2_t hpx)
    exact hu_ne (Prod.ext hu1 hu2)
  have hpx1_cont : ContinuousOn (fun t ↦ partialX1 ψ (η t)) (Icc t₁ t₂) := by
    have hfd : ContinuousOn (fun t ↦ fderiv ℝ ψ (η t) (1, 0, 0)) (Icc t₁ t₂) := fun t htI ↦
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ), (0 : ℝ))).continuous.continuousAt.comp
        (((hψ (η t) (hmem t htI)).contDiffAt
          ((cylinderOpens Ω).isOpen.mem_nhds (hmem t htI))).continuousAt_fderiv
          (by simp))).comp_continuousWithinAt (hη_cont t htI)
    refine hfd.congr fun t htI ↦ ?_
    exact partialX1_eq_fderiv (((hψ (η t) (hmem t htI)).contDiffAt
      ((cylinderOpens Ω).isOpen.mem_nhds (hmem t htI))).differentiableAt (by simp))
  exact (isAbnormalCurveOn_iff_partialX1_eq_zero hψ hζ).mpr
    ⟨(isHorizontalOnInterval_Icc_iff ht.le).mpr hhor,
      eq_zero_of_continuousOn_of_ae_zero ht hpx1_cont hpx1_ae⟩

/-- Pontryagin Maximum Principle for rank-`2` cylinder sub-Riemannian manifolds: every
length-minimizing horizontal curve `η : [t₁, t₂] → M` parametrized by a multiple of arc-length is
either normal (admitting a cotangent lift solving Hamilton's equations for
`normalKineticHamiltonian Ω ψ g`) or abnormal (supported in `martinetSurface ζ`). -/
theorem pontryagin_maximum_principle_normal_or_abnormal
    {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}
    {ζ : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω) ℝ 1}
    (hψ : ContDiffOn ℝ ∞ ψ (cylinderOpens Ω))
    (hg : IsSmoothHorizMetricOn Ω g)
    (hζ : IsAnnihilatingOneForm Ω ψ ζ)
    {η : ℝ → ℝ × ℝ × ℝ} {t₁ t₂ : ℝ}
    (hmin : IsLengthMinimizerOn Ω ψ g η t₁ t₂)
    (hspeed : IsArcLengthMultipleOn g η t₁ t₂) :
    IsNormalCurveOn Ω ψ g η (Icc t₁ t₂) ∨ IsAbnormalCurveOn ψ ζ η (Icc t₁ t₂) := by
  have hhor : IsHorizontalACCurveOn Ω ψ η t₁ t₂ := (isLengthMinimizerOn_iff.mp hmin).1
  rcases isHorizontalACCurveOn_iff.mp hhor with ⟨hle, hmem, hac, _⟩
  rcases hle.eq_or_lt with rfl | ht
  · exact Or.inl (isNormalCurveOn_of_const_curve hψ hg hhor fun t htI ↦ by
      rw [Icc_self, mem_singleton_iff] at htI; rw [htI])
  rcases isArcLengthMultipleOn_iff.mp hspeed with ⟨c, hc_nn, hc_ae⟩
  rcases hc_nn.eq_or_lt with rfl | hc
  · exact Or.inl (isNormalCurveOn_of_zero_speed hψ hg hhor hc_ae)
  have hη_cont : ContinuousOn η (Icc t₁ t₂) := by
    simpa [uIcc_of_le ht.le] using hac.continuousOn
  let K : Set (ℝ × ℝ × ℝ) := η '' Icc t₁ t₂
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn hη_cont
  have hKU : K ⊆ (cylinderOpens Ω : Set (ℝ × ℝ × ℝ)) := by
    rintro _ ⟨t, htI, rfl⟩; exact hmem t htI
  obtain ⟨χ, W, hW_open, hKW, hχ_cd, hχ_cs, hχ_supp, _, hχ_one⟩ :=
    exists_smooth_cutoff_on_compact hK (cylinderOpens Ω).isOpen hKU
  obtain ⟨μ, hμ, hcoerc⟩ := exists_uniform_coercivity_on_compact hg hK hKU
  let R : ℝ := c / Real.sqrt μ + 1
  have hR_pos : 0 < R := by positivity
  let U := ↥(Metric.closedBall (0 : ℝ × ℝ) R)
  let ψext := extendByZero (cylinderOpens Ω) χ ψ
  let gext := extendByZero (cylinderOpens Ω) (fun x ↦ χ x ^ 2) g
  have hψext_cd : ContDiff ℝ ∞ ψext :=
    contDiff_extendByZero (cylinderOpens Ω).isOpen hχ_cd hχ_supp hψ
  have hχsq_supp : tsupport (fun x ↦ χ x ^ 2) ⊆ tsupport χ :=
    closure_mono fun x (hx : x ∈ Function.support (fun y ↦ χ y ^ 2)) h0 ↦ hx (by simp [h0])
  have hgext_cd : ContDiff ℝ ∞ gext :=
    contDiff_extendByZero (cylinderOpens Ω).isOpen (hχ_cd.pow 2)
      (hχsq_supp.trans hχ_supp) hg.contDiffOn
  have hψext_cs : HasCompactSupport ψext :=
    hχ_cs.of_isClosed_subset isClosed_closure (tsupport_extendByZero_subset _ _ _)
  have hgext_cs : HasCompactSupport gext :=
    hχ_cs.of_isClosed_subset isClosed_closure ((tsupport_extendByZero_subset _ _ _).trans hχsq_supp)
  obtain ⟨M, L, hf⟩ := exists_isRegularControlField_pmpControlField hχ_cd hψext_cd hgext_cd
    hχ_cs hψext_cs hgext_cs hR_pos.le
  let clamp : (ℝ × ℝ) → U := fun v ↦
    ⟨(R / max ‖v‖ R) • v, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hmax : 0 < max ‖v‖ R := lt_of_lt_of_le hR_pos (le_max_right _ _)
      rw [div_mul_eq_mul_div, div_le_iff₀ hmax]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) hR_pos.le⟩
  have hclamp_cont : Continuous clamp :=
    Continuous.subtype_mk
      ((continuous_const.div (continuous_norm.max continuous_const) fun v ↦
        (lt_of_lt_of_le hR_pos (le_max_right _ _)).ne').smul continuous_id) _
  have hclamp_eq : ∀ v : ℝ × ℝ, ‖v‖ ≤ R → (clamp v : ℝ × ℝ) = v := fun v hv ↦ by
    simp [clamp, max_eq_right hv, div_self hR_pos.ne']
  have hraw_meas : AEStronglyMeasurable (horizControl η) (volume.restrict (Icc t₁ t₂)) := by
    have hd_meas : AEStronglyMeasurable (deriv η) (volume.restrict (Icc t₁ t₂)) := by
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact (intervalIntegrable_deriv_triple hac).1.aestronglyMeasurable
    have heq : horizControl η = fun x ↦ (pX1.prod pX2) (deriv η x) :=
      funext fun x ↦ by simp [horizControl_apply, pX1, pX2]
    rw [heq]
    exact (pX1.prod pX2).continuous.comp_aestronglyMeasurable hd_meas
  let u_bar : Dynamics.EkelandControl t₁ t₂ U :=
    Dynamics.EkelandControl.mk (fun t ↦ clamp (horizControl η t))
      (hclamp_cont.comp_aestronglyMeasurable hraw_meas)
  have hu_bound : ∀ᵐ t ∂volume.restrict (Icc t₁ t₂),
      ‖horizControl η t‖ ≤ c / Real.sqrt μ ∧ (u_bar.rep t : ℝ × ℝ) = horizControl η t := by
    filter_upwards [hc_ae, Dynamics.EkelandControl.rep_mk_ae (fun t ↦ clamp (horizControl η t))
        (hclamp_cont.comp_aestronglyMeasurable hraw_meas),
      ae_restrict_mem measurableSet_Icc] with t hsp hrep htI
    have hgu : g (η t) (horizControl η t) (horizControl η t) = c ^ 2 := by
      have hsq : horizSpeed g η t ^ 2 = c ^ 2 := by rw [hsp]
      simpa [horizSpeed_apply, horizMetricEval_apply, horizControl_apply,
        Real.sq_sqrt (hg.nonneg (hmem t htI) _)] using hsq
    have hle_sq : μ * ‖horizControl η t‖ ^ 2 ≤ c ^ 2 :=
      hgu ▸ hcoerc (η t) ⟨t, htI, rfl⟩ (horizControl η t)
    have hnorm : ‖horizControl η t‖ ≤ c / Real.sqrt μ := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hμ)]
      have hsq := Real.sqrt_le_sqrt hle_sq
      rwa [Real.sqrt_mul hμ.le, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hc.le, mul_comm] at hsq
    refine ⟨hnorm, ?_⟩
    rw [hrep, hclamp_eq _ (by dsimp only [R]; linarith)]
  let x₀ : EuclideanSpace ℝ (Fin 4) := pmpToState (η t₁) 0
  let y_ref : ℝ → EuclideanSpace ℝ (Fin 4) := fun t ↦ pmpToState (η t) ((c ^ 2 / 2) * (t - t₁))
  have hy_ref_cont : ContinuousOn y_ref (Icc t₁ t₂) := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).symm.continuous.comp_continuousOn ?_
    refine continuousOn_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact (pX1.continuous.comp_continuousOn hη_cont).congr fun t _ ↦ by simp [pX1]
    · exact (pX2.continuous.comp_continuousOn hη_cont).congr fun t _ ↦ by simp [pX2]
    · exact (pX3.continuous.comp_continuousOn hη_cont).congr fun t _ ↦ by simp [pX3]
    · exact (((continuous_const (y := c ^ 2 / 2)).mul
        (continuous_id.sub (continuous_const (y := t₁)))).continuousOn).congr fun t _ ↦ by simp
  have hy_bar_eq : EqOn y_ref (Dynamics.controlTraj hf ht.le x₀ u_bar) (Icc t₁ t₂) := by
    refine Dynamics.eqOn_controlTraj_of_eq_add_intervalIntegral hf ht.le hy_ref_cont fun t htI ↦ ?_
    have hint_y : IntervalIntegrable (fun s ↦ pmpControlField χ ψext gext (y_ref s, u_bar.rep s))
        volume t₁ t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le htI.1).mpr
        (((hf.isCaratheodoryLipschitzOn_control ht.le u_bar.aestronglyMeasurable_rep
          ).integrableOn_comp hy_ref_cont).mono_set (Icc_subset_Icc_right htI.2))
    have hsub : uIcc t₁ t ⊆ uIcc t₁ t₂ := by
      rw [uIcc_of_le htI.1, uIcc_of_le ht.le]; exact Icc_subset_Icc_right htI.2
    have hη_sub := integral_deriv_sub_triple (hac.mono hsub)
    have hae_s : ∀ᵐ s ∂volume.restrict (uIoc t₁ t),
        pmpControlField χ ψext gext (y_ref s, u_bar.rep s) 0 = (deriv η s).1 ∧
        pmpControlField χ ψext gext (y_ref s, u_bar.rep s) 1 = (deriv η s).2.1 ∧
        pmpControlField χ ψext gext (y_ref s, u_bar.rep s) 2 = (deriv η s).2.2 ∧
        pmpControlField χ ψext gext (y_ref s, u_bar.rep s) 3 = c ^ 2 / 2 := by
      have hae : ∀ᵐ s ∂volume.restrict (uIoc t₁ t),
          (‖horizControl η s‖ ≤ c / Real.sqrt μ ∧ (u_bar.rep s : ℝ × ℝ) = horizControl η s) ∧
          deriv η s = (horizControl η s).1 • horizFrame ψ 0 (η s) +
            (horizControl η s).2 • horizFrame ψ 1 (η s) ∧
          horizSpeed g η s = c ∧ s ∈ Icc t₁ t₂ :=
        ae_restrict_of_ae_restrict_of_subset
          (by rw [uIoc_of_le htI.1]; exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right htI.2))
          (hu_bound.and (hhor.ae_deriv_eq_horizControl.and (hc_ae.and
            (ae_restrict_mem measurableSet_Icc))))
      filter_upwards [hae] with s ⟨⟨_, hrep⟩, hdh, hsp, hsI⟩
      have hc_eq := pmpControlField_coords χ ψext gext (y_ref s) (u_bar.rep s)
      have hχ1 : χ (η s) = 1 := hχ_one (η s) (hKW ⟨s, hsI, rfl⟩)
      have hψ1 : ψext (η s) = ψ (η s) := by
        dsimp only [ψext]; rw [extendByZero_of_mem (hmem s hsI), hχ1, smul_eq_mul, one_mul]
      have hg1 : gext (η s) = g (η s) := by
        dsimp only [gext]; rw [extendByZero_of_mem (hmem s hsI), hχ1, one_pow, one_smul]
      have hxs : pmpStateX (y_ref s) = η s := pmpStateX_pmpToState _ _
      have hgu : g (η s) (horizControl η s) (horizControl η s) = c ^ 2 := by
        have hsq : horizSpeed g η s ^ 2 = c ^ 2 := by rw [hsp]
        simpa [horizSpeed_apply, horizMetricEval_apply, horizControl_apply,
          Real.sq_sqrt (hg.nonneg (hmem s hsI) _)] using hsq
      have hd3 : (deriv η s).2.2 = ψ (η s) * (horizControl η s).2 := by
        have := congrArg (fun q : ℝ × ℝ × ℝ ↦ q.2.2) hdh; simpa [mul_comm] using this
      rw [hc_eq.1, hc_eq.2.1, hc_eq.2.2.1, hc_eq.2.2.2, hxs, hχ1, hψ1, hg1, hrep, hgu]
      exact ⟨by simp [horizControl_apply], by simp [horizControl_apply], hd3.symm, by ring⟩
    rw [ae_restrict_iff' measurableSet_uIoc] at hae_s
    ext i
    rw [PiLp.add_apply]
    change (y_ref t) i = x₀ i +
      (EuclideanSpace.proj (𝕜 := ℝ) i)
        (∫ s in t₁..t, pmpControlField χ ψext gext (y_ref s, u_bar.rep s))
    rw [← (EuclideanSpace.proj (𝕜 := ℝ) i).intervalIntegral_comp_comm hint_y]
    fin_cases i
    · change (y_ref t) 0 =
        x₀ 0 + ∫ s in t₁..t, pmpControlField χ ψext gext (y_ref s, u_bar.rep s) 0
      have h0 := congrArg pX1 hη_sub
      rw [← pX1.intervalIntegral_comp_comm (intervalIntegrable_deriv_triple (hac.mono hsub))] at h0
      rw [intervalIntegral.integral_congr_ae (hae_s.mono fun s hs hI ↦ (hs hI).1)]
      simpa [y_ref, x₀, pX1] using (eq_add_of_sub_eq' h0.symm)
    · change (y_ref t) 1 =
        x₀ 1 + ∫ s in t₁..t, pmpControlField χ ψext gext (y_ref s, u_bar.rep s) 1
      have h1 := congrArg pX2 hη_sub
      rw [← pX2.intervalIntegral_comp_comm (intervalIntegrable_deriv_triple (hac.mono hsub))] at h1
      rw [intervalIntegral.integral_congr_ae (hae_s.mono fun s hs hI ↦ (hs hI).2.1)]
      simpa [y_ref, x₀, pX2] using (eq_add_of_sub_eq' h1.symm)
    · change (y_ref t) 2 =
        x₀ 2 + ∫ s in t₁..t, pmpControlField χ ψext gext (y_ref s, u_bar.rep s) 2
      have h2 := congrArg pX3 hη_sub
      rw [← pX3.intervalIntegral_comp_comm (intervalIntegrable_deriv_triple (hac.mono hsub))] at h2
      rw [intervalIntegral.integral_congr_ae (hae_s.mono fun s hs hI ↦ (hs hI).2.2.1)]
      simpa [y_ref, x₀, pX3] using (eq_add_of_sub_eq' h2.symm)
    · change (y_ref t) 3 =
        x₀ 3 + ∫ s in t₁..t, pmpControlField χ ψext gext (y_ref s, u_bar.rep s) 3
      rw [intervalIntegral.integral_congr_ae (hae_s.mono fun s hs hI ↦ (hs hI).2.2.2)]
      simp [y_ref, x₀]; ring
  let e3 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 3 1
  let φ : EuclideanSpace ℝ (Fin 4) → ℝ := fun y ↦ inner ℝ e3 y
  have hφ_cd : ContDiff ℝ 1 φ := (innerSL ℝ e3).contDiff
  have hφ_grad : ∀ y : EuclideanSpace ℝ (Fin 4), gradient φ y = e3 := fun y ↦
    (show HasGradientAt φ e3 y from (innerSL ℝ e3).hasFDerivAt).gradient
  let S : Fin 4 → Set ℝ := fun i ↦
    match i with
    | 0 => {(η t₂).1}
    | 1 => {(η t₂).2.1}
    | 2 => {(η t₂).2.2}
    | 3 => Set.univ
  let C₂ : Set (EuclideanSpace ℝ (Fin 4)) := WithLp.ofLp ⁻¹' (Set.univ.pi S)
  let C : Set (WithLp 2 (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))) :=
    WithLp.ofLp ⁻¹' ({x₀} ×ˢ C₂)
  have hC_closed : IsClosed C := by
    have hS : ∀ i : Fin 4, IsClosed (S i) := fun i ↦ by
      fin_cases i <;> [exact isClosed_singleton; exact isClosed_singleton;
        exact isClosed_singleton; exact isClosed_univ]
    have hC₂ : IsClosed C₂ :=
      (isClosed_set_pi fun i _ ↦ hS i).preimage
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).continuous
    exact (isClosed_singleton.prod hC₂).preimage
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 4))
        (EuclideanSpace ℝ (Fin 4))).continuous
  have h_feas : WithLp.toLp 2 (Dynamics.controlTraj hf ht.le x₀ u_bar t₁,
      Dynamics.controlTraj hf ht.le x₀ u_bar t₂) ∈ C := by
    refine ⟨Dynamics.controlTraj_initial hf ht.le x₀ u_bar, fun i _ ↦ ?_⟩
    rw [← hy_bar_eq (right_mem_Icc.mpr ht.le)]
    fin_cases i <;> simp [S, y_ref]
  have h_opt : ∀ (y₀ : EuclideanSpace ℝ (Fin 4)) (u : Dynamics.EkelandControl t₁ t₂ U),
      WithLp.toLp 2 (y₀, Dynamics.controlTraj hf ht.le y₀ u t₂) ∈ C →
        φ (Dynamics.controlTraj hf ht.le x₀ u_bar t₂) ≤
          φ (Dynamics.controlTraj hf ht.le y₀ u t₂) := by
    intro y₀ u hCmem
    have hy₀ : y₀ = x₀ := hCmem.1
    subst hy₀
    have hend : pmpStateX (Dynamics.controlTraj hf ht.le x₀ u t₂) = η t₂ := by
      have h0 : Dynamics.controlTraj hf ht.le x₀ u t₂ 0 = (η t₂).1 := hCmem.2 0 trivial
      have h1 : Dynamics.controlTraj hf ht.le x₀ u t₂ 1 = (η t₂).2.1 := hCmem.2 1 trivial
      have h2 : Dynamics.controlTraj hf ht.le x₀ u t₂ 2 = (η t₂).2.2 := hCmem.2 2 trivial
      ext <;> simp [h0, h1, h2]
    have hφ_eval : ∀ y : EuclideanSpace ℝ (Fin 4), φ y = y 3 := fun y ↦ by
      simp [φ, e3, EuclideanSpace.inner_single_left]
    rw [hφ_eval, hφ_eval, ← hy_bar_eq (right_mem_Icc.mpr ht.le)]
    dsimp only [y_ref]; rw [pmpToState_apply_three]
    have hx₀_supp : η t₁ ∈ tsupport χ := subset_closure (by
      rw [Function.mem_support, hχ_one (η t₁) (hKW ⟨t₁, left_mem_Icc.mpr ht.le, rfl⟩)]
      exact one_ne_zero)
    exact feasible_traj_energy_lower_bound hg hχ_supp ht.le hc.le hf hmin hc_ae hx₀_supp u hend
  obtain ⟨lam, p, hlam_nn, hnontriv, hp_ac, hp_sol, htrans, hmax_ae⟩ :=
    Dynamics.pontryagin_maximum_principle_fixedHorizon ht hf hφ_cd hC_closed x₀ u_bar h_feas h_opt
  have hp_cont : ContinuousOn p (Icc t₁ t₂) := hp_ac.continuousOn.mono (by rw [uIcc_of_le ht.le])
  have hpt₂3 : p t₂ 3 = -lam := by
    have h2 := (VariationalAnalysis.mem_innerLimitingNormalCone_prodLp_iff.mp htrans).2
    have h3 := (VariationalAnalysis.mem_innerLimitingNormalCone_piLp_iff.mp h2) 3
    change (-(p t₂) - lam • gradient φ (Dynamics.controlTraj hf ht.le x₀ u_bar t₂)) 3 ∈
      VariationalAnalysis.innerLimitingNormalCone Set.univ _ at h3
    rw [VariationalAnalysis.innerLimitingNormalCone_univ, mem_singleton_iff, hφ_grad] at h3
    simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, e3,
      PiLp.single_apply, ↓reduceIte, mul_one] at h3
    linarith
  have hjac_eval : ∀ s ∈ Icc t₁ t₂, ∀ h : EuclideanSpace ℝ (Fin 4),
      inner ℝ (p s) (Dynamics.controlJacobian hf ht.le x₀ u_bar s h) =
        p s 2 * ((u_bar.rep s).1.2 * fderiv ℝ ψ (η s) (pmpStateX h)) +
          p s 3 * ((1 / 2 : ℝ) * fderiv ℝ g (η s) (pmpStateX h)
            (u_bar.rep s).1 (u_bar.rep s).1) := by
    intro s hs h
    rw [Dynamics.controlJacobian_def, ← hy_bar_eq hs,
      (hasFDerivAt_pmpControlField hχ_cd hψext_cd hgext_cd (y_ref s) (u_bar.rep s)).fderiv,
      pmpControlFieldFDeriv_apply]
    have hxs : pmpStateX (y_ref s) = η s := pmpStateX_pmpToState _ _
    have hW_mem : η s ∈ W := hKW ⟨s, hs, rfl⟩
    have hdχ0 : fderiv ℝ χ (η s) = 0 := by
      have hev : χ =ᶠ[𝓝 (η s)] fun _ ↦ (1 : ℝ) := by
        filter_upwards [hW_open.mem_nhds hW_mem] with y hy using hχ_one y hy
      rw [hev.fderiv_eq]; exact fderiv_const_apply 1
    have hdψ_eq : fderiv ℝ ψext (η s) = fderiv ℝ ψ (η s) := by
      have hev : ψext =ᶠ[𝓝 (η s)] ψ := by
        filter_upwards [hW_open.mem_nhds hW_mem,
          (cylinderOpens Ω).isOpen.mem_nhds (hmem s hs)] with y hyW hyU
        dsimp only [ψext]; rw [extendByZero_of_mem hyU, hχ_one y hyW, smul_eq_mul, one_mul]
      exact hev.fderiv_eq
    have hdg_eq : fderiv ℝ gext (η s) = fderiv ℝ g (η s) := by
      have hev : gext =ᶠ[𝓝 (η s)] g := by
        filter_upwards [hW_open.mem_nhds hW_mem,
          (cylinderOpens Ω).isOpen.mem_nhds (hmem s hs)] with y hyW hyU
        dsimp only [gext]; rw [extendByZero_of_mem hyU, hχ_one y hyW, one_pow, one_smul]
      exact hev.fderiv_eq
    rw [hxs, hdχ0, hdψ_eq, hdg_eq]
    simp only [zero_apply, mul_zero, zero_smul, zero_add, inner_add_right, inner_smul_right,
      EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial]
    ring
  have hint_adj : ∀ t ∈ Icc t₁ t₂, IntervalIntegrable
      (fun s ↦ (Dynamics.controlJacobian hf ht.le x₀ u_bar s).adjoint (p s)) volume t t₂ := by
    intro t htI
    have hcar := ODE.isCaratheodoryLipschitzOn_neg_adjoint ht.le
      (Dynamics.aestronglyMeasurable_controlJacobian hf ht.le x₀ u_bar)
      (Dynamics.integrableOn_norm_controlJacobian hf ht.le x₀ u_bar)
      (integrableOn_zero (μ := volume))
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le htI.2).mpr
      (((hcar.integrableOn_comp hp_cont).neg.congr_fun
        (fun _ _ ↦ by simp) measurableSet_Icc).mono_set (Icc_subset_Icc_left htI.1))
  have hp3_all : ∀ t ∈ Icc t₁ t₂, p t 3 = -lam := fun t htI ↦ by
    have hval := congrArg (innerSL ℝ e3) (hp_sol t htI)
    rw [map_add, ← (innerSL ℝ e3).intervalIntegral_comp_comm (hint_adj t htI)] at hval
    have h0 : ∀ s ∈ uIcc t t₂,
        (innerSL ℝ e3) ((Dynamics.controlJacobian hf ht.le x₀ u_bar s).adjoint (p s)) = 0 := by
      intro s hs
      rw [uIcc_of_le htI.2] at hs
      rw [innerSL_apply_apply, real_inner_comm, ContinuousLinearMap.adjoint_inner_left,
        hjac_eval s ⟨htI.1.trans hs.1, hs.2⟩ e3]
      have hx3 : pmpStateX e3 = 0 := by ext <;> simp [e3]
      rw [hx3, map_zero, map_zero]; simp
    have hint0 : ∫ s in t..t₂,
        (innerSL ℝ e3) ((Dynamics.controlJacobian hf ht.le x₀ u_bar s).adjoint (p s)) = 0 := by
      rw [intervalIntegral.integral_congr h0]; simp
    have he3_eval : ∀ v : EuclideanSpace ℝ (Fin 4), (innerSL ℝ e3) v = v 3 := fun v ↦ by
      simp [e3, EuclideanSpace.inner_single_left]
    rw [he3_eval, he3_eval, hint0, add_zero, hpt₂3] at hval
    exact hval
  have hmax_lin : ∀ᵐ t ∂volume.restrict (Icc t₁ t₂),
      ∀ w : ℝ × ℝ, p t 0 * w.1 + (p t 1 + p t 2 * ψ (η t)) * w.2 =
        lam * g (η t) (horizControl η t) w := by
    filter_upwards [hmax_ae, hu_bound, ae_restrict_mem measurableSet_Icc] with
      t hmax_t ⟨hnorm_t, hrep_t⟩ htI
    have hu_lt : ‖horizControl η t‖ < R := by dsimp only [R]; linarith
    refine interior_max_quad_linear (hg.symm (hmem t htI)) hu_lt fun v hv ↦ ?_
    have h1 := hmax_t ⟨v, hv⟩
    rw [← hy_bar_eq htI] at h1
    have hc_v := pmpControlField_coords χ ψext gext (y_ref t) ⟨v, hv⟩
    have hc_u := pmpControlField_coords χ ψext gext (y_ref t) (u_bar.rep t)
    have hxs : pmpStateX (y_ref t) = η t := pmpStateX_pmpToState _ _
    have hχ1 : χ (η t) = 1 := hχ_one (η t) (hKW ⟨t, htI, rfl⟩)
    have hψ1 : ψext (η t) = ψ (η t) := by
      dsimp only [ψext]; rw [extendByZero_of_mem (hmem t htI), hχ1, smul_eq_mul, one_mul]
    have hg1 : gext (η t) = g (η t) := by
      dsimp only [gext]; rw [extendByZero_of_mem (hmem t htI), hχ1, one_pow, one_smul]
    simp only [PiLp.inner_apply, Fin.sum_univ_four, RCLike.inner_apply, starRingEnd_apply,
      star_trivial, hc_v.1, hc_v.2.1, hc_v.2.2.1, hc_v.2.2.2, hc_u.1, hc_u.2.1, hc_u.2.2.1,
      hc_u.2.2.2, hxs, hχ1, hψ1, hg1, hrep_t, hp3_all t htI, one_mul] at h1
    linarith
  rcases hlam_nn.eq_or_lt with rfl | hlam_pos
  · right
    have hpb_ne : p t₂ ≠ 0 := fun h0 ↦ hnontriv (by simp [h0])
    have hp_ne : ∀ t ∈ Icc t₁ t₂, p t ≠ 0 := fun t htI hpt0 ↦ hpb_ne <|
      ODE.eqOn_zero_of_backwardAdjoint_eq_zero ht.le
        (Dynamics.aestronglyMeasurable_controlJacobian hf ht.le x₀ u_bar)
        (Dynamics.integrableOn_norm_controlJacobian hf ht.le x₀ u_bar) hp_cont hp_sol htI hpt0
        t₂ (right_mem_Icc.mpr ht.le)
    obtain ⟨p', _, _, hp'_sol, hp'_deriv, hp'_uniq⟩ :=
      Dynamics.existsUnique_controlAdjoint hf ht.le x₀ u_bar (p t₂)
    have hp_eq_p' : EqOn p p' (Icc t₁ t₂) := hp'_uniq p hp_cont hp_sol
    have hp_deriv : ∀ᵐ t ∂volume.restrict (Ioo t₁ t₂),
        HasDerivAt (fun s ↦ p s 0) (-(p t 2 * partialX1 ψ (η t) * (horizControl η t).2)) t ∧
        HasDerivAt (fun s ↦ p s 1) (-(p t 2 * partialX2 ψ (η t) * (horizControl η t).2)) t ∧
        HasDerivAt (fun s ↦ p s 2) (-(p t 2 * partialX3 ψ (η t) * (horizControl η t).2)) t := by
      have hae := ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
        (hp'_deriv.and hu_bound)
      filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ⟨hd', _, hrep_t⟩ ht_oo
      have htI : t ∈ Icc t₁ t₂ := Ioo_subset_Icc_self ht_oo
      have hev : p =ᶠ[𝓝 t] p' := by
        filter_upwards [isOpen_Ioo.mem_nhds ht_oo] with s hs using
          hp_eq_p' (Ioo_subset_Icc_self hs)
      have hdp : HasDerivAt p
          (-(Dynamics.controlJacobian hf ht.le x₀ u_bar t).adjoint (p t)) t := by
        rw [hp_eq_p' htI]; exact hd'.congr_of_eventuallyEq hev
      have hψ_d : DifferentiableAt ℝ ψ (η t) :=
        ((hψ (η t) (hmem t htI)).contDiffAt
          ((cylinderOpens Ω).isOpen.mem_nhds (hmem t htI))).differentiableAt (by simp)
      have hcoord : ∀ (i : Fin 4),
          HasDerivAt (fun s ↦ p s i)
            (-(p t 2 * ((horizControl η t).2 *
              fderiv ℝ ψ (η t) (pmpStateX (EuclideanSpace.single i (1 : ℝ)))))) t := by
        intro i
        let ei : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single i 1
        have h1 : HasDerivAt (fun s ↦ p s i)
            ((innerSL ℝ ei)
              (-(Dynamics.controlJacobian hf ht.le x₀ u_bar t).adjoint (p t))) t :=
          ((innerSL ℝ ei).hasFDerivAt.comp_hasDerivAt t hdp).congr_of_eventuallyEq
            (Eventually.of_forall fun s ↦ by simp [ei, EuclideanSpace.inner_single_left])
        rw [innerSL_apply_apply, inner_neg_right, real_inner_comm,
          ContinuousLinearMap.adjoint_inner_left, hjac_eval t htI ei, hp3_all t htI, neg_zero,
          zero_mul, add_zero, hrep_t] at h1
        exact h1
      have hX0 : pmpStateX (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) = (1, 0, 0) := by
        ext <;> simp
      have hX1 : pmpStateX (EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) = (0, 1, 0) := by
        ext <;> simp
      have hX2 : pmpStateX (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) = (0, 0, 1) := by
        ext <;> simp
      refine ⟨(hcoord 0).congr_deriv (by rw [hX0, ← partialX1_eq_fderiv hψ_d]; ring),
        (hcoord 1).congr_deriv (by rw [hX1, ← partialX2_eq_fderiv hψ_d]; ring),
        (hcoord 2).congr_deriv (by rw [hX2, ← partialX3_eq_fderiv hψ_d]; ring)⟩
    exact abnormal_of_zero_multiplier hψ hζ ht hc hhor hc_ae hp_cont hp_ne
      (fun t htI ↦ by simpa using hp3_all t htI)
      (hmax_lin.mono fun t htw ↦ ⟨by simpa using htw (1, 0), by simpa using htw (0, 1)⟩)
      hp_deriv
  · left
    refine coord_normal_of_positive_multiplier hψ hg ht hhor hp_cont hlam_pos hmax_lin ?_
    intro t htI h
    let vh : EuclideanSpace ℝ (Fin 4) := pmpToState h 0
    have hval := congrArg (innerSL ℝ vh) (hp_sol t htI)
    rw [map_add, ← (innerSL ℝ vh).intervalIntegral_comp_comm (hint_adj t htI)] at hval
    have hvh_eval : ∀ v : EuclideanSpace ℝ (Fin 4),
        (innerSL ℝ vh) v = v 0 * h.1 + v 1 * h.2.1 + v 2 * h.2.2 := fun v ↦ by
      simp [vh, pmpToState_def, PiLp.inner_apply, Fin.sum_univ_four]
    rw [hvh_eval, hvh_eval] at hval
    rw [hval]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ s ∂volume.restrict (uIoc t t₂),
        ‖horizControl η s‖ ≤ c / Real.sqrt μ ∧ (u_bar.rep s : ℝ × ℝ) = horizControl η s :=
      ae_restrict_of_ae_restrict_of_subset
        (by rw [uIoc_of_le htI.2]; exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_left htI.1))
        hu_bound
    rw [ae_restrict_iff' measurableSet_uIoc] at hae
    filter_upwards [hae] with s hs hsI
    have hsIcc : s ∈ Icc t₁ t₂ := ⟨htI.1.trans (uIoc_of_le htI.2 ▸ hsI).1.le,
      (uIoc_of_le htI.2 ▸ hsI).2⟩
    rw [innerSL_apply_apply, real_inner_comm, ContinuousLinearMap.adjoint_inner_left,
      hjac_eval s hsIcc vh, pmpStateX_pmpToState, (hs hsI).2, hp3_all s hsIcc]
    ring

/-- **Corollary (Pontryagin Maximum Principle for Geodesics)**:
every sub-Riemannian geodesic `η` on `[t₁, t₂]` (`t₁ ≤ t₂`) is either normal or abnormal on
`[t₁, t₂]`. -/
theorem IsSubRiemannianGeodesicOn.isNormalCurveOn_or_isAbnormalCurveOn
    {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}
    {ζ : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω) ℝ 1}
    (hψ : ContDiffOn ℝ ∞ ψ (cylinderOpens Ω))
    (hg : IsSmoothHorizMetricOn Ω g)
    (hζ : IsAnnihilatingOneForm Ω ψ ζ)
    {η : ℝ → ℝ × ℝ × ℝ} {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂)
    (hgeo : IsSubRiemannianGeodesicOn Ω ψ g η (Icc t₁ t₂)) :
    IsNormalCurveOn Ω ψ g η (Icc t₁ t₂) ∨ IsAbnormalCurveOn ψ ζ η (Icc t₁ t₂) :=
  pontryagin_maximum_principle_normal_or_abnormal hψ hg hζ
    (hgeo.isLengthMinimizerOn hg hψ.continuousOn (left_mem_Icc.mpr hle)
      (right_mem_Icc.mpr hle) hle)
    (isArcLengthMultipleOn_iff.mpr ⟨1, zero_le_one,
      hgeo.ae_horizSpeed_eq_one hg hψ.continuousOn (left_mem_Icc.mpr hle)
        (right_mem_Icc.mpr hle) hle⟩)

end MainTheorem

end Papers.arxiv_2505_11284
