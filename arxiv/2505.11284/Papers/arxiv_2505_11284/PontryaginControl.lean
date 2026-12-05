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

public import PaperLib.Optimization.Control.MaximumPrinciple.Nonlinear
public import Papers.arxiv_2505_11284.MartinetSurface

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Auxiliary Control-System and Hamiltonian Infrastructure for Theorem 2.2

Supporting analytical lemmas, smooth compactly supported extensions, normal kinetic Hamiltonian
derivatives, constant-curve normality, and regular augmented control-system bounds used in the
proof of **Theorem 2.2 (Pontryagin Maximum Principle)** (`\label{thm:pmp}`,
`main.tex:270–286`) in `Papers/arxiv-2505.11284/Pontryagin.lean`.

## Main declarations

- `Papers.«arxiv-2505.11284».hamiltonianVectorField_coordHamiltonian_normalKinetic`:
  explicit symplectic Hamiltonian vector field of `normalKineticHamiltonian Ω ψ g` in ambient
  cotangent coordinates.
- `Papers.«arxiv-2505.11284».isNormalCurveOn_of_const_curve`,
  `Papers.«arxiv-2505.11284».isNormalCurveOn_of_zero_speed`:
  normality of degenerate constant and zero-speed horizontal curves.
- `Papers.«arxiv-2505.11284».exists_smooth_cutoff_on_compact`,
  `Papers.«arxiv-2505.11284».pmpControlField`,
  `Papers.«arxiv-2505.11284».exists_isRegularControlField_pmpControlField`,
  `Papers.«arxiv-2505.11284».feasible_traj_energy_lower_bound`:
  globally regular augmented control field on `EuclideanSpace ℝ (Fin 4)` and energy lower bound
  for competing trajectories.

## Source correspondence

- `main.tex` Section 2 (`\label{thm:pmp}`, `main.tex:270–286`):
  analytical infrastructure supporting `Papers.«arxiv-2505.11284».Pontryagin`.
-/

public section

noncomputable section

open Bundle ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace
open scoped Bundle ContDiff ENNReal Manifold Topology

namespace Papers.arxiv_2505_11284

/-! ### Section 1: Elementary Analysis, Normal Hamiltonian Vector Field, and Constant Curves -/

section HamiltonianAndAnalysis

private def pX1 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
private def pX2 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
private def pX3 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
private def planeInl : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ))

/-- Almost-everywhere differentiability of an absolutely continuous curve `η : ℝ → ℝ³`. -/
theorem ae_diff_triple {η : ℝ → ℝ × ℝ × ℝ} {a b : ℝ}
    (h : AbsolutelyContinuousOnInterval η a b) :
    ∀ᵐ t, t ∈ uIcc a b → DifferentiableAt ℝ η t := by
  have h1 := pX1.lipschitzWith.comp_absolutelyContinuousOnInterval h
  have h2 := pX2.lipschitzWith.comp_absolutelyContinuousOnInterval h
  have h3 := pX3.lipschitzWith.comp_absolutelyContinuousOnInterval h
  filter_upwards [h1.ae_differentiableAt, h2.ae_differentiableAt, h3.ae_differentiableAt] with
    t d1 d2 d3 ht using (d1 ht).prodMk ((d2 ht).prodMk (d3 ht))

/-- Interval integrability of the derivative of an absolutely continuous curve `η : ℝ → ℝ³`. -/
theorem intervalIntegrable_deriv_triple {η : ℝ → ℝ × ℝ × ℝ} {a b : ℝ}
    (h : AbsolutelyContinuousOnInterval η a b) : IntervalIntegrable (deriv η) volume a b := by
  have i1 := (pX1.lipschitzWith.comp_absolutelyContinuousOnInterval h).intervalIntegrable_deriv
  have i2 := (pX2.lipschitzWith.comp_absolutelyContinuousOnInterval h).intervalIntegrable_deriv
  have i3 := (pX3.lipschitzWith.comp_absolutelyContinuousOnInterval h).intervalIntegrable_deriv
  have hp : IntervalIntegrable (fun t ↦ (deriv (fun r ↦ (η r).1) t,
      deriv (fun r ↦ (η r).2.1) t, deriv (fun r ↦ (η r).2.2) t)) volume a b :=
    ⟨i1.1.prodMk (i2.1.prodMk i3.1), i1.2.prodMk (i2.2.prodMk i3.2)⟩
  refine hp.congr_ae ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [ae_diff_triple h] with t ht hmem
  have hd := (ht (uIoc_subset_uIcc hmem)).hasDerivAt
  exact Prod.ext (pX1.hasFDerivAt.comp_hasDerivAt t hd).deriv
    (Prod.ext (pX2.hasFDerivAt.comp_hasDerivAt t hd).deriv
      (pX3.hasFDerivAt.comp_hasDerivAt t hd).deriv)

/-- Fundamental theorem of calculus for an absolutely continuous curve `η : ℝ → ℝ³`. -/
theorem integral_deriv_sub_triple {η : ℝ → ℝ × ℝ × ℝ} {a b : ℝ}
    (h : AbsolutelyContinuousOnInterval η a b) : ∫ t in a..b, deriv η t = η b - η a := by
  have hint := intervalIntegrable_deriv_triple h
  have hL : ∀ (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ), L (∫ t in a..b, deriv η t) = L (η b - η a) := fun L ↦ by
    rw [← L.intervalIntegral_comp_comm hint, map_sub, intervalIntegral.integral_congr_ae (by
      filter_upwards [ae_diff_triple h] with t ht hmem
      exact (L.hasFDerivAt.comp_hasDerivAt t (ht (uIoc_subset_uIcc hmem)).hasDerivAt).deriv.symm)]
    exact (L.lipschitzWith.comp_absolutelyContinuousOnInterval h).integral_deriv_eq_sub
  exact Prod.ext (hL pX1) (Prod.ext (hL pX2) (hL pX3))

/-- A continuous real function on `[a, b]` (`a < b`) that vanishes a.e. vanishes identically. -/
theorem eq_zero_of_continuousOn_of_ae_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hae : ∀ᵐ t ∂volume.restrict (Icc a b), f t = 0) :
    ∀ t ∈ Icc a b, f t = 0 := by
  intro t ht
  by_contra hne
  have hpos : 0 < |f t| := abs_pos.mpr hne
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hf t ht) |f t| hpos
  let l := max a (t - δ / 2)
  let r := min b (t + δ / 2)
  have hlt : l < r := by
    dsimp only [l, r]; simp only [max_lt_iff, lt_min_iff]
    exact ⟨⟨hab, by linarith [ht.1, ht.2, hδ]⟩, ⟨by linarith [ht.1, ht.2, hδ], by linarith [hδ]⟩⟩
  have hsub : Ioo l r ⊆ Icc a b ∩ {s | f s ≠ 0} := fun s hs ↦ by
    have hsIcc : s ∈ Icc a b := ⟨(le_max_left _ _).trans hs.1.le, hs.2.le.trans (min_le_left _ _)⟩
    refine ⟨hsIcc, fun h0 ↦ ?_⟩
    have hdist : dist s t < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : t - δ / 2 < s := lt_of_le_of_lt (le_max_right _ _) hs.1
      have h2 : s < t + δ / 2 := lt_of_lt_of_le hs.2 (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    have hlt' := hball hsIcc hdist
    rw [h0, Real.dist_eq, zero_sub, abs_neg] at hlt'
    exact lt_irrefl _ hlt'
  have hzero : volume.restrict (Icc a b) (Ioo l r) = 0 := by
    rw [ae_iff] at hae
    exact measure_mono_null (fun s hs ↦ (hsub hs).2) hae
  rw [Measure.restrict_apply measurableSet_Ioo,
    inter_eq_left.mpr (fun s hs ↦ (hsub hs).1), Real.volume_Ioo] at hzero
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)).ne' hzero

/-- Right-endpoint FTC within `[a, b]` for a continuous integrand `F : ℝ → E`. -/
theorem hasDerivWithinAt_integral_right_of_continuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ → E} {a b t : ℝ} (hab : a ≤ b) (hF : ContinuousOn F (Icc a b)) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun r ↦ ∫ s in a..r, F s) (F t) (Icc a b) t := by
  let clampI : ℝ → ℝ := fun r ↦ max a (min r b)
  have hmaps : ∀ r : ℝ, clampI r ∈ Icc a b := fun r ↦
    ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hcl_eq : ∀ r ∈ Icc a b, clampI r = r := fun r hr ↦ by
    simp [clampI, min_eq_left hr.2, max_eq_right hr.1]
  let G : ℝ → E := F ∘ clampI
  have hG_cont : Continuous G :=
    hF.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hmaps
  have hGd : HasDerivAt (fun r ↦ ∫ s in a..r, G s) (G t) t :=
    intervalIntegral.integral_hasDerivAt_right (hG_cont.intervalIntegrable a t)
      (hG_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hG_cont.continuousAt
  have heq : ∀ r ∈ Icc a b, ∫ s in a..r, F s = ∫ s in a..r, G s := fun r hr ↦ by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hr.1] at hs
    simp [G, hcl_eq s ⟨hs.1, hs.2.trans hr.2⟩]
  have hGt : G t = F t := by simp [G, hcl_eq t ht]
  exact (hGt ▸ hGd.hasDerivWithinAt).congr heq (heq t ht)

/-- Left-endpoint FTC within `[a, b]` for a continuous integrand `F : ℝ → E`. -/
theorem hasDerivWithinAt_integral_left_of_continuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ → E} {a b t : ℝ} (hab : a ≤ b) (hF : ContinuousOn F (Icc a b)) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun r ↦ ∫ s in r..b, F s) (-F t) (Icc a b) t := by
  let clampI : ℝ → ℝ := fun r ↦ max a (min r b)
  have hmaps : ∀ r : ℝ, clampI r ∈ Icc a b := fun r ↦
    ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hcl_eq : ∀ r ∈ Icc a b, clampI r = r := fun r hr ↦ by
    simp [clampI, min_eq_left hr.2, max_eq_right hr.1]
  let G : ℝ → E := F ∘ clampI
  have hG_cont : Continuous G :=
    hF.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hmaps
  have hGd : HasDerivAt (fun r ↦ ∫ s in r..b, G s) (-G t) t :=
    intervalIntegral.integral_hasDerivAt_left (hG_cont.intervalIntegrable t b)
      (hG_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hG_cont.continuousAt
  have heq : ∀ r ∈ Icc a b, ∫ s in r..b, F s = ∫ s in r..b, G s := fun r hr ↦ by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hr.2] at hs
    simp [G, hcl_eq s ⟨hr.1.trans hs.1, hs.2⟩]
  have hGt : -G t = -F t := by simp [G, hcl_eq t ht]
  exact (hGt ▸ hGd.hasDerivWithinAt).congr heq (heq t ht)

private lemma inv_bilin_symm {A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}
    (hsymm : ∀ u v, A u v = A v u) (hinv : A.IsInvertible)
    (α β : (ℝ × ℝ) →L[ℝ] ℝ) : α (A.inverse β) = β (A.inverse α) := by
  have hα : A (A.inverse α) = α := hinv.self_apply_inverse α
  have hβ : A (A.inverse β) = β := hinv.self_apply_inverse β
  conv_lhs => rw [← hα]
  rw [hsymm, hβ]

private def normalHamDeriv {ψ : (ℝ × ℝ × ℝ) → ℝ}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}
    (x : ℝ × ℝ × ℝ) (q : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) :
    ((ℝ × ℝ × ℝ) × ((ℝ × ℝ × ℝ) →L[ℝ] ℝ)) →L[ℝ] ℝ :=
  let u : ℝ × ℝ := (g x).inverse (q.comp (horizEmbedCLM ψ x))
  ((q (0, 0, 1) * u.2) • fderiv ℝ ψ x -
      (1 / 2 : ℝ) • (((ContinuousLinearMap.apply ℝ ℝ u).comp
        (ContinuousLinearMap.apply ℝ ((ℝ × ℝ) →L[ℝ] ℝ) u)).comp (fderiv ℝ g x))).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) ((ℝ × ℝ × ℝ) →L[ℝ] ℝ)) +
    (ContinuousLinearMap.apply ℝ ℝ (horizEmbedCLM ψ x u)).comp
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) ((ℝ × ℝ × ℝ) →L[ℝ] ℝ))

private lemma hasFDerivAt_coordHamiltonian_normalKinetic {Ω : Opens (ℝ × ℝ)}
    {ψ : (ℝ × ℝ × ℝ) → ℝ} {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (cylinderOpens Ω)) (hg : IsSmoothHorizMetricOn Ω g)
    {x : ℝ × ℝ × ℝ} (hx : x ∈ cylinderOpens Ω) (q : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) :
    HasFDerivAt (coordHamiltonian (cylinderOpens Ω) (normalKineticHamiltonian Ω ψ g))
      (normalHamDeriv (ψ := ψ) (g := g) x q) (x, q) := by
  let Z := (ℝ × ℝ × ℝ) × ((ℝ × ℝ × ℝ) →L[ℝ] ℝ)
  let qH : Z → ((ℝ × ℝ) →L[ℝ] ℝ) := fun z ↦ z.2.comp (horizEmbedCLM ψ z.1)
  let Haux : Z → ℝ := fun z ↦ (1 / 2 : ℝ) * qH z ((g z.1).inverse (qH z))
  have hev : coordHamiltonian (cylinderOpens Ω) (normalKineticHamiltonian Ω ψ g) =ᶠ[𝓝 (x, q)]
      Haux := by
    have hopen : IsOpen ((cylinderOpens Ω : Set (ℝ × ℝ × ℝ)) ×ˢ
        (univ : Set ((ℝ × ℝ × ℝ) →L[ℝ] ℝ))) := (cylinderOpens Ω).isOpen.prod isOpen_univ
    filter_upwards [hopen.mem_nhds ⟨hx, trivial⟩] with z hz
    rw [coordHamiltonian_apply_of_mem (cylinderOpens Ω) _ hz.1, normalKineticHamiltonian_apply,
      proj_cotangentOfCoord]
    have hcov : horizCovector Ω ψ (cotangentOfCoord (cylinderOpens Ω) z.1 hz.1 z.2) = qH z := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      rw [horizCovector_apply, ← cotangentCoord_snd_apply,
        cotangentCoord_cotangentOfCoord (cylinderOpens Ω) z.1 hz.1 z.2, proj_cotangentOfCoord]
      rfl
    rw [hcov]
  refine HasFDerivAt.congr_of_eventuallyEq ?_ hev
  have hψ_d : DifferentiableAt ℝ ψ x :=
    ((hψ x hx).contDiffAt ((cylinderOpens Ω).isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hg_d : DifferentiableAt ℝ g x :=
    ((hg.contDiffOn x hx).contDiffAt ((cylinderOpens Ω).isOpen.mem_nhds hx)).differentiableAt
      (by simp)
  have hinv := hg.isInvertible hx
  let L1 : Z →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) :=
    ((ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × ℝ × ℝ) ℝ).flip planeInl).comp
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) ((ℝ × ℝ × ℝ) →L[ℝ] ℝ))
  let Lsc : Z →L[ℝ] ℝ :=
    (q (0, 0, 1)) • ((fderiv ℝ ψ x).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) ((ℝ × ℝ × ℝ) →L[ℝ] ℝ))) +
      (ψ x) • ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (0 : ℝ), (1 : ℝ))).comp
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) ((ℝ × ℝ × ℝ) →L[ℝ] ℝ)))
  let LqH : Z →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) :=
    L1 + Lsc.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hqH_eq : qH = fun z : Z ↦
      L1 z + (ψ z.1 * z.2 (0, 0, 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    funext z; refine ContinuousLinearMap.ext fun u ↦ ?_
    have hu : horizEmbedCLM ψ z.1 u =
        planeInl u + (ψ z.1 * u.2) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
      ext <;> simp [planeInl]
    change z.2 (horizEmbedCLM ψ z.1 u) = z.2 (planeInl u) + (ψ z.1 * z.2 (0, 0, 1)) * u.2
    rw [hu, map_add, map_smul, smul_eq_mul]; ring
  have hsc_d : HasFDerivAt (fun z : Z ↦ ψ z.1 * z.2 (0, 0, 1)) Lsc (x, q) := by
    have h1 : HasFDerivAt (fun z : Z ↦ ψ z.1)
        ((fderiv ℝ ψ x).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) ((ℝ × ℝ × ℝ) →L[ℝ] ℝ)))
        (x, q) := hψ_d.hasFDerivAt.comp (x, q) (hasFDerivAt_fst (𝕜 := ℝ))
    have h2 : HasFDerivAt (fun z : Z ↦ z.2 (0, 0, 1))
        ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (0 : ℝ), (1 : ℝ))).comp
          (ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) ((ℝ × ℝ × ℝ) →L[ℝ] ℝ))) (x, q) :=
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (0 : ℝ), (1 : ℝ))).comp
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) ((ℝ × ℝ × ℝ) →L[ℝ] ℝ))).hasFDerivAt
    refine (h1.mul h2).congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
    change ψ x * δ.2 (0, 0, 1) + q (0, 0, 1) * fderiv ℝ ψ x δ.1 =
      q (0, 0, 1) * fderiv ℝ ψ x δ.1 + ψ x * δ.2 (0, 0, 1)
    ring
  have hqH_d : HasFDerivAt qH LqH (x, q) := by
    rw [hqH_eq]
    exact L1.hasFDerivAt.add (hsc_d.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hg_comp : HasFDerivAt (fun z : Z ↦ g z.1)
      ((fderiv ℝ g x).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) ((ℝ × ℝ × ℝ) →L[ℝ] ℝ))) (x, q) :=
    hg_d.hasFDerivAt.comp (x, q) (hasFDerivAt_fst (𝕜 := ℝ))
  have hginv_d := hg_comp.clm_inverse_of_completeSpace hinv
  have hH_d := (hqH_d.clm_apply (hginv_d.clm_apply hqH_d)).const_mul (1 / 2 : ℝ)
  refine hH_d.congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
  set u : ℝ × ℝ := (g x).inverse (qH (x, q))
  have hLqH_u : LqH δ u = δ.2 (horizEmbedCLM ψ x u) + q (0, 0, 1) * u.2 * fderiv ℝ ψ x δ.1 := by
    have hu : horizEmbedCLM ψ x u = planeInl u + (ψ x * u.2) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
      ext <;> simp [planeInl]
    change δ.2 (planeInl u) + (q (0, 0, 1) * fderiv ℝ ψ x δ.1 + ψ x * δ.2 (0, 0, 1)) * u.2 = _
    rw [hu, map_add, map_smul, smul_eq_mul]; ring
  have hsymm1 : qH (x, q) ((g x).inverse (LqH δ)) = LqH δ u :=
    inv_bilin_symm (hg.symm hx) hinv (qH (x, q)) (LqH δ)
  have hsymm2 : qH (x, q) ((g x).inverse ((fderiv ℝ g x δ.1) u)) = (fderiv ℝ g x δ.1) u u :=
    inv_bilin_symm (hg.symm hx) hinv (qH (x, q)) ((fderiv ℝ g x δ.1) u)
  have hbilin : (((-(ContinuousLinearMap.bilinearRestrictScalars ℝ
      (ContinuousLinearMap.compL ℝ ((ℝ × ℝ) →L[ℝ] ℝ) ((ℝ × ℝ) →L[ℝ] ℝ) (ℝ × ℝ))) (g x).inverse
      ∘L (ContinuousLinearMap.bilinearRestrictScalars ℝ
        (ContinuousLinearMap.compL ℝ ((ℝ × ℝ) →L[ℝ] ℝ) (ℝ × ℝ) ((ℝ × ℝ) →L[ℝ] ℝ))).flip
        (g x).inverse
      ∘L (fderiv ℝ g x ∘L ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) ((ℝ × ℝ × ℝ) →L[ℝ] ℝ))) δ)
      (qH (x, q))) = -((g x).inverse ((fderiv ℝ g x δ.1) u)) := by
    simp only [neg_apply, comp_apply, flip_apply, bilinearRestrictScalars_apply_apply, compL_apply]
    rfl
  change (1 / 2 : ℝ) * (qH (x, q) ((g x).inverse (LqH δ) +
      ((-(ContinuousLinearMap.bilinearRestrictScalars ℝ
        (ContinuousLinearMap.compL ℝ ((ℝ × ℝ) →L[ℝ] ℝ) ((ℝ × ℝ) →L[ℝ] ℝ) (ℝ × ℝ))) (g x).inverse
        ∘L (ContinuousLinearMap.bilinearRestrictScalars ℝ
          (ContinuousLinearMap.compL ℝ ((ℝ × ℝ) →L[ℝ] ℝ) (ℝ × ℝ) ((ℝ × ℝ) →L[ℝ] ℝ))).flip
          (g x).inverse
        ∘L (fderiv ℝ g x ∘L ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) ((ℝ × ℝ × ℝ) →L[ℝ] ℝ))) δ)
        (qH (x, q))) + LqH δ u) =
      ((q (0, 0, 1) * u.2) * fderiv ℝ ψ x δ.1 - (1 / 2 : ℝ) * (fderiv ℝ g x δ.1) u u) +
        δ.2 (horizEmbedCLM ψ x u)
  rw [hbilin, map_add, map_neg, hsymm1, hsymm2, hLqH_u]
  ring

/-- Explicit linear symplectic Hamiltonian vector field of `normalKineticHamiltonian Ω ψ g` in
ambient cotangent coordinates `(x, q)` for `x ∈ cylinderOpens Ω`. -/
theorem hamiltonianVectorField_coordHamiltonian_normalKinetic {Ω : Opens (ℝ × ℝ)}
    {ψ : (ℝ × ℝ × ℝ) → ℝ} {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (cylinderOpens Ω)) (hg : IsSmoothHorizMetricOn Ω g)
    {x : ℝ × ℝ × ℝ} (hx : x ∈ cylinderOpens Ω) (q : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) :
    let u : ℝ × ℝ := (g x).inverse (q.comp (horizEmbedCLM ψ x))
    (TauCeti.strongDualCotangentSymplecticForm (V := ℝ × ℝ × ℝ)).hamiltonianVectorField
        (coordHamiltonian (cylinderOpens Ω) (normalKineticHamiltonian Ω ψ g)) (x, q) =
      (horizEmbedCLM ψ x u,
        -((q (0, 0, 1) * u.2) • fderiv ℝ ψ x -
          (1 / 2 : ℝ) • (((ContinuousLinearMap.apply ℝ ℝ u).comp
            (ContinuousLinearMap.apply ℝ ((ℝ × ℝ) →L[ℝ] ℝ) u)).comp (fderiv ℝ g x)))) := by
  intro u
  symm
  rw [TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff]
  intro v
  rw [(hasFDerivAt_coordHamiltonian_normalKinetic hψ hg hx q).fderiv,
    TauCeti.strongDualCotangentSymplecticForm_apply]
  change v.2 (horizEmbedCLM ψ x u) -
      -(((q (0, 0, 1) * u.2) * fderiv ℝ ψ x v.1 - (1 / 2 : ℝ) * (fderiv ℝ g x v.1) u u)) =
    ((q (0, 0, 1) * u.2) * fderiv ℝ ψ x v.1 - (1 / 2 : ℝ) * (fderiv ℝ g x v.1) u u) +
      v.2 (horizEmbedCLM ψ x u)
  ring

/-- Any horizontal AC curve constant on `[t₁, t₂]` is normal (with the constant zero lift). -/
theorem isNormalCurveOn_of_const_curve {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (cylinderOpens Ω)) (hg : IsSmoothHorizMetricOn Ω g)
    {η : ℝ → ℝ × ℝ × ℝ} {t₁ t₂ : ℝ} (hhor : IsHorizontalACCurveOn Ω ψ η t₁ t₂)
    (hconst : ∀ t ∈ Icc t₁ t₂, η t = η t₁) :
    IsNormalCurveOn Ω ψ g η (Icc t₁ t₂) := by
  rcases isHorizontalACCurveOn_iff.mp hhor with ⟨hle, hmem, _, _⟩
  have hx₀ : η t₁ ∈ cylinderOpens Ω := hmem t₁ (left_mem_Icc.mpr hle)
  refine isNormalCurveOn_iff.mpr ⟨(isHorizontalOnInterval_Icc_iff hle).mpr hhor,
    fun _ ↦ cotangentOfCoord (cylinderOpens Ω) (η t₁) hx₀ 0,
    isCotangentLiftOn_iff.mpr fun t ht ↦ by simp [hconst t ht], ?_⟩
  rw [solvesHamiltonEquationsOn_iff_hasDerivWithinAt]
  intro t _
  have hvf : (TauCeti.strongDualCotangentSymplecticForm (V := ℝ × ℝ × ℝ)).hamiltonianVectorField
      (coordHamiltonian (cylinderOpens Ω) (normalKineticHamiltonian Ω ψ g)) (η t₁, 0) = 0 := by
    rw [hamiltonianVectorField_coordHamiltonian_normalKinetic hψ hg hx₀ 0]
    refine Prod.ext (by simp) (ContinuousLinearMap.ext fun v ↦ by simp)
  have hcoord : (fun _ : ℝ ↦ cotangentCoord (cylinderOpens Ω)
      (cotangentOfCoord (cylinderOpens Ω) (η t₁) hx₀ 0)) =
      fun _ ↦ (η t₁, (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ)) :=
    funext fun _ ↦ cotangentCoord_cotangentOfCoord (cylinderOpens Ω) (η t₁) hx₀ 0
  rw [hcoord, cotangentCoord_cotangentOfCoord, hvf]
  exact hasDerivWithinAt_const t (Icc t₁ t₂) (η t₁, (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ))

/-- Any horizontal AC curve with zero horizontal speed a.e. on `[t₁, t₂]` is constant and hence
normal on `[t₁, t₂]`. -/
theorem isNormalCurveOn_of_zero_speed {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (cylinderOpens Ω)) (hg : IsSmoothHorizMetricOn Ω g)
    {η : ℝ → ℝ × ℝ × ℝ} {t₁ t₂ : ℝ} (hhor : IsHorizontalACCurveOn Ω ψ η t₁ t₂)
    (hzero : ∀ᵐ t ∂volume.restrict (Icc t₁ t₂), horizSpeed g η t = 0) :
    IsNormalCurveOn Ω ψ g η (Icc t₁ t₂) := by
  rcases isHorizontalACCurveOn_iff.mp hhor with ⟨hle, hmem, hac, _⟩
  refine isNormalCurveOn_of_const_curve hψ hg hhor fun t ht ↦ ?_
  have hderiv0 : ∀ᵐ s ∂volume.restrict (Icc t₁ t₂), deriv η s = 0 := by
    filter_upwards [hzero, hhor.ae_deriv_eq_horizControl, ae_restrict_mem measurableSet_Icc] with
      s hs_sp hs_hor hsI
    have hgu0 : g (η s) (horizControl η s) (horizControl η s) = 0 := by
      have hsq : horizSpeed g η s ^ 2 = 0 := by rw [hs_sp]; ring
      simpa [horizSpeed_apply, horizMetricEval_apply, horizControl_apply,
        Real.sq_sqrt (hg.nonneg (hmem s hsI) _)] using hsq
    have hu0 : horizControl η s = 0 := by
      by_contra hne
      exact (hg.pos (hmem s hsI) hne).ne' hgu0
    rw [hs_hor, hu0]; simp
  have hsub : uIcc t₁ t ⊆ uIcc t₁ t₂ := by
    rw [uIcc_of_le ht.1, uIcc_of_le hle]; exact Icc_subset_Icc_right ht.2
  have hint := integral_deriv_sub_triple (hac.mono hsub)
  have h0 : ∫ s in t₁..t, deriv η s = 0 := by
    rw [← intervalIntegral.integral_zero (a := t₁) (b := t)]
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ s ∂volume.restrict (uIoc t₁ t), deriv η s = 0 :=
      ae_restrict_of_ae_restrict_of_subset
        (by rw [uIoc_of_le ht.1]; exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
        hderiv0
    rwa [ae_restrict_iff' measurableSet_uIoc] at hae
  rw [h0] at hint
  exact sub_eq_zero.mp hint.symm

end HamiltonianAndAnalysis

/-! ### Section 2: Smooth Compact Cutoff and Globally Regular Control Field -/

section ControlFieldConstruction

/-- Smooth compactly supported cutoff `χ : ℝ³ → [0, 1]` equal to `1` on an open neighborhood `W`
of a compact subset `K` of an open set `U ⊆ ℝ³`, with `tsupport χ ⊆ U`. -/
theorem exists_smooth_cutoff_on_compact {K U : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (χ : (ℝ × ℝ × ℝ) → ℝ) (W : Set (ℝ × ℝ × ℝ)),
      IsOpen W ∧ K ⊆ W ∧ ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
        (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x ∈ W, χ x = 1) := by
  have hball : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ Metric.closedBall x (2 * r) ⊆ U := fun x hx ↦ by
    obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hU x (hKU hx)
    refine ⟨δ / 3, by positivity, fun y hy ↦ hδU ?_⟩
    rw [Metric.mem_ball]; exact (Metric.mem_closedBall.mp hy).trans_lt (by linarith)
  choose r hr_pos hr_sub using hball
  let b : (x : K) → ContDiffBump (x : ℝ × ℝ × ℝ) := fun x ↦
    ⟨r x.1 x.2, 2 * r x.1 x.2, hr_pos x.1 x.2, by linarith [hr_pos x.1 x.2]⟩
  have hcov : K ⊆ ⋃ x : K, Metric.ball (x : ℝ × ℝ × ℝ) (b x).rIn := fun y hy ↦
    mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (b ⟨y, hy⟩).rIn_pos⟩
  obtain ⟨s, hs_cov⟩ := hK.elim_finite_subcover (fun x : K ↦ Metric.ball (x : ℝ × ℝ × ℝ) (b x).rIn)
    (fun _ ↦ Metric.isOpen_ball) hcov
  let W : Set (ℝ × ℝ × ℝ) := ⋃ x ∈ s, Metric.ball (x : ℝ × ℝ × ℝ) (b x).rIn
  let χ : (ℝ × ℝ × ℝ) → ℝ := fun y ↦ 1 - ∏ x ∈ s, (1 - (b x) y)
  have hprod_cd : ∀ t : Finset K, ContDiff ℝ ∞ (fun y : ℝ × ℝ × ℝ ↦ ∏ x ∈ t, (1 - (b x) y)) := by
    intro t
    classical
    refine Finset.induction_on t ?_ ?_
    · simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ × ℝ × ℝ ↦ (1 : ℝ)))
    · intro a t' ha ih
      simpa [Finset.prod_insert ha] using (contDiff_const.sub (b a).contDiff).mul ih
  have hsupp : Function.support χ ⊆ ⋃ x ∈ s, Metric.closedBall (x : ℝ × ℝ × ℝ) (b x).rOut := by
    intro y hy
    by_contra hnot
    simp only [mem_iUnion, exists_prop, not_exists, not_and] at hnot
    have hprod : ∏ x ∈ s, (1 - (b x) y) = 1 := by
      refine Finset.prod_eq_one fun x hx ↦ ?_
      have h0 : (b x) y = 0 := by
        by_contra hne
        have hmem : y ∈ Function.support (b x) := hne
        rw [(b x).support_eq] at hmem
        exact hnot x hx (Metric.ball_subset_closedBall hmem)
      rw [h0, sub_zero]
    exact hy (by simp [χ, hprod])
  have hKbig_comp : IsCompact (⋃ x ∈ s, Metric.closedBall (x : ℝ × ℝ × ℝ) (b x).rOut) :=
    s.isCompact_biUnion fun x _ ↦ isCompact_closedBall _ _
  have htsupp : tsupport χ ⊆ ⋃ x ∈ s, Metric.closedBall (x : ℝ × ℝ × ℝ) (b x).rOut :=
    hKbig_comp.isClosed.closure_subset_iff.mpr hsupp
  refine ⟨χ, W, isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball, hs_cov,
    contDiff_const.sub (hprod_cd s), hKbig_comp.of_isClosed_subset isClosed_closure htsupp,
    htsupp.trans (iUnion₂_subset fun x _ ↦ hr_sub x.1 x.2), fun y ↦ ?_, fun y hy ↦ ?_⟩
  · have hprod_bounds : ∀ t : Finset K,
        0 ≤ ∏ x ∈ t, (1 - (b x) y) ∧ ∏ x ∈ t, (1 - (b x) y) ≤ 1 := by
      intro t
      classical
      refine Finset.induction_on t ⟨by norm_num, by norm_num⟩ fun a t' ha ⟨h0, h1⟩ ↦ ?_
      rw [Finset.prod_insert ha]
      have ha0 : 0 ≤ 1 - (b a) y := sub_nonneg.mpr (b a).le_one
      have ha1 : 1 - (b a) y ≤ 1 := by linarith [(b a).nonneg (x := y)]
      exact ⟨mul_nonneg ha0 h0, by nlinarith⟩
    have ⟨h0, h1⟩ := hprod_bounds s
    exact ⟨by dsimp only [χ]; linarith, by dsimp only [χ]; linarith⟩
  · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp hy
    have hbx : (b x) y = 1 := (b x).one_of_mem_closedBall (Metric.ball_subset_closedBall hyx)
    have hprod0 : ∏ z ∈ s, (1 - (b z) y) = 0 :=
      Finset.prod_eq_zero hx (by rw [hbx, sub_self])
    simp [χ, hprod0]

/-- Extension by zero of `φ • F` outside `U ⊆ ℝ³`. -/
def extendByZero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (U : Set (ℝ × ℝ × ℝ)) (φ : (ℝ × ℝ × ℝ) → ℝ) (F : (ℝ × ℝ × ℝ) → V)
    (x : ℝ × ℝ × ℝ) : V := by
  classical
  exact if x ∈ U then φ x • F x else 0

theorem extendByZero_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (U : Set (ℝ × ℝ × ℝ)) (φ : (ℝ × ℝ × ℝ) → ℝ) (F : (ℝ × ℝ × ℝ) → V) (x : ℝ × ℝ × ℝ) :
    extendByZero U φ F x = @ite V (x ∈ U) (Classical.propDecidable _) (φ x • F x) 0 := by rfl

theorem extendByZero_of_mem {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set (ℝ × ℝ × ℝ)} {φ : (ℝ × ℝ × ℝ) → ℝ} {F : (ℝ × ℝ × ℝ) → V}
    {x : ℝ × ℝ × ℝ} (hx : x ∈ U) : extendByZero U φ F x = φ x • F x := by
  simp only [extendByZero_def, hx, ↓reduceIte]

theorem extendByZero_of_notMem {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set (ℝ × ℝ × ℝ)} {φ : (ℝ × ℝ × ℝ) → ℝ} {F : (ℝ × ℝ × ℝ) → V}
    {x : ℝ × ℝ × ℝ} (hx : x ∉ U) : extendByZero U φ F x = 0 := by
  simp only [extendByZero_def, hx, ↓reduceIte]

/-- The topological support of `extendByZero U φ F` is contained in `tsupport φ`. -/
theorem tsupport_extendByZero_subset {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (U : Set (ℝ × ℝ × ℝ)) (φ : (ℝ × ℝ × ℝ) → ℝ) (F : (ℝ × ℝ × ℝ) → V) :
    tsupport (extendByZero U φ F) ⊆ tsupport φ := by
  refine closure_mono fun x hx ↦ ?_
  by_contra hnot
  have hφ0 : φ x = 0 := Function.notMem_support.mp hnot
  apply hx
  by_cases hU : x ∈ U
  · rw [extendByZero_of_mem hU, hφ0, zero_smul]
  · exact extendByZero_of_notMem hU

/-- Global smoothness of `extendByZero U φ F` when `tsupport φ ⊆ U` and `F` is `C^∞` on open `U`. -/
theorem contDiff_extendByZero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U) {φ : (ℝ × ℝ × ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : tsupport φ ⊆ U) {F : (ℝ × ℝ × ℝ) → V} (hF : ContDiffOn ℝ ∞ F U) :
    ContDiff ℝ ∞ (extendByZero U φ F) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · have hev : extendByZero U φ F =ᶠ[𝓝 x] fun y ↦ φ y • F y := by
      filter_upwards [hU.mem_nhds hx] with y hy using extendByZero_of_mem hy
    exact (hφ.contDiffAt.smul ((hF x hx).contDiffAt (hU.mem_nhds hx))).congr_of_eventuallyEq hev
  · have hnot : x ∉ tsupport φ := fun h ↦ hx (hsupp h)
    have hev : extendByZero U φ F =ᶠ[𝓝 x] 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with y hy
      have hφ0 : φ y = 0 := Function.notMem_support.mp (fun h ↦ hy (subset_closure h))
      by_cases hyU : y ∈ U
      · rw [extendByZero_of_mem hyU, hφ0, zero_smul]; rfl
      · exact extendByZero_of_notMem hyU
    exact contDiffAt_const.congr_of_eventuallyEq hev

private lemma exists_norm_bound_of_hasCompactSupport {V : Type*} [NormedAddCommGroup V]
    {f : (ℝ × ℝ × ℝ) → V} (hf : Continuous f) (hsupp : HasCompactSupport f) :
    ∃ C ≥ 0, ∀ x, ‖f x‖ ≤ C := by
  have hbdd : BddAbove (range fun x ↦ ‖f x‖) :=
    hf.norm.bddAbove_range_of_hasCompactSupport (hsupp.comp_left norm_zero)
  obtain ⟨C, hC⟩ := hbdd
  exact ⟨max C 0, le_max_right _ _, fun x ↦ (hC (mem_range_self x)).trans (le_max_left _ _)⟩

/-- Projection `y ↦ (y 0, y 1, y 2)` from augmented PMP state space `EuclideanSpace ℝ (Fin 4)`
to ambient `ℝ × ℝ × ℝ`. -/
def pmpStateX : EuclideanSpace ℝ (Fin 4) →L[ℝ] (ℝ × ℝ × ℝ) :=
  (EuclideanSpace.proj (0 : Fin 4)).prod
    ((EuclideanSpace.proj (1 : Fin 4)).prod (EuclideanSpace.proj (2 : Fin 4)))

theorem pmpStateX_def :
    pmpStateX = (EuclideanSpace.proj (0 : Fin 4)).prod
      ((EuclideanSpace.proj (1 : Fin 4)).prod (EuclideanSpace.proj (2 : Fin 4))) := by rfl

@[simp, grind =] theorem pmpStateX_apply (y : EuclideanSpace ℝ (Fin 4)) :
    pmpStateX y = (y 0, y 1, y 2) := by rfl

/-- Embedding `(x, z) ↦ ![x₁, x₂, x₃, z]` into `EuclideanSpace ℝ (Fin 4)`. -/
def pmpToState (x : ℝ × ℝ × ℝ) (z : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![x.1, x.2.1, x.2.2, z]

theorem pmpToState_def (x : ℝ × ℝ × ℝ) (z : ℝ) :
    pmpToState x z = WithLp.toLp 2 ![x.1, x.2.1, x.2.2, z] := by rfl

theorem pmpStateX_pmpToState (x : ℝ × ℝ × ℝ) (z : ℝ) :
    pmpStateX (pmpToState x z) = x := by
  rcases x with ⟨a, b, c⟩; ext <;> simp [pmpStateX_apply, pmpToState_def]

@[simp, grind =] theorem pmpToState_apply_zero (x : ℝ × ℝ × ℝ) (z : ℝ) :
    pmpToState x z 0 = x.1 := by rfl
@[simp, grind =] theorem pmpToState_apply_one (x : ℝ × ℝ × ℝ) (z : ℝ) :
    pmpToState x z 1 = x.2.1 := by rfl
@[simp, grind =] theorem pmpToState_apply_two (x : ℝ × ℝ × ℝ) (z : ℝ) :
    pmpToState x z 2 = x.2.2 := by rfl
@[simp, grind =] theorem pmpToState_apply_three (x : ℝ × ℝ × ℝ) (z : ℝ) :
    pmpToState x z 3 = z := by rfl

private def e0 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
private def e1 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 1 1
private def e2 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 2 1
private def e3 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 3 1

private def evalBilinCLM (u : ℝ × ℝ) : ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ u).comp (ContinuousLinearMap.apply ℝ ((ℝ × ℝ) →L[ℝ] ℝ) u)

/-- Augmented control vector field on `EuclideanSpace ℝ (Fin 4)` for cutoff `χ` and compactly
supported extensions `ψext`, `gext`. -/
def pmpControlField (χ ψext : (ℝ × ℝ × ℝ) → ℝ)
    (gext : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) {R : ℝ}
    (yu : EuclideanSpace ℝ (Fin 4) × ↥(Metric.closedBall (0 : ℝ × ℝ) R)) :
    EuclideanSpace ℝ (Fin 4) :=
  let x := pmpStateX yu.1
  let u := (yu.2 : ℝ × ℝ)
  (χ x * u.1) • e0 + (χ x * u.2) • e1 + (ψext x * u.2) • e2 + ((1 / 2 : ℝ) * gext x u u) • e3

theorem pmpControlField_def (χ ψext : (ℝ × ℝ × ℝ) → ℝ)
    (gext : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) {R : ℝ}
    (yu : EuclideanSpace ℝ (Fin 4) × ↥(Metric.closedBall (0 : ℝ × ℝ) R)) :
    pmpControlField χ ψext gext yu =
      (χ (pmpStateX yu.1) * yu.2.1.1) • EuclideanSpace.single 0 1 +
      (χ (pmpStateX yu.1) * yu.2.1.2) • EuclideanSpace.single 1 1 +
      (ψext (pmpStateX yu.1) * yu.2.1.2) • EuclideanSpace.single 2 1 +
      ((1 / 2 : ℝ) * gext (pmpStateX yu.1) yu.2.1 yu.2.1) • EuclideanSpace.single 3 1 := by rfl

/-- Coordinate formulas for `pmpControlField`. -/
theorem pmpControlField_coords (χ ψext : (ℝ × ℝ × ℝ) → ℝ)
    (gext : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) {R : ℝ}
    (y : EuclideanSpace ℝ (Fin 4)) (u : ↥(Metric.closedBall (0 : ℝ × ℝ) R)) :
    pmpControlField χ ψext gext (y, u) 0 = χ (pmpStateX y) * u.1.1 ∧
    pmpControlField χ ψext gext (y, u) 1 = χ (pmpStateX y) * u.1.2 ∧
    pmpControlField χ ψext gext (y, u) 2 = ψext (pmpStateX y) * u.1.2 ∧
    pmpControlField χ ψext gext (y, u) 3 = (1 / 2 : ℝ) * gext (pmpStateX y) u.1 u.1 := by
  simp [pmpControlField_def]

/-- Explicit state-Jacobian formula for `pmpControlField`. -/
def pmpControlFieldFDeriv (χ ψext : (ℝ × ℝ × ℝ) → ℝ)
    (gext : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) {R : ℝ}
    (y : EuclideanSpace ℝ (Fin 4)) (u : ↥(Metric.closedBall (0 : ℝ × ℝ) R)) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  let x := pmpStateX y
  (u.1.1 • ((fderiv ℝ χ x).comp pmpStateX)).smulRight e0 +
  (u.1.2 • ((fderiv ℝ χ x).comp pmpStateX)).smulRight e1 +
  (u.1.2 • ((fderiv ℝ ψext x).comp pmpStateX)).smulRight e2 +
  ((1 / 2 : ℝ) • ((evalBilinCLM u.1).comp ((fderiv ℝ gext x).comp pmpStateX))).smulRight e3

theorem pmpControlFieldFDeriv_apply (χ ψext : (ℝ × ℝ × ℝ) → ℝ)
    (gext : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) {R : ℝ}
    (y h : EuclideanSpace ℝ (Fin 4)) (u : ↥(Metric.closedBall (0 : ℝ × ℝ) R)) :
    pmpControlFieldFDeriv χ ψext gext y u h =
      (u.1.1 * fderiv ℝ χ (pmpStateX y) (pmpStateX h)) • EuclideanSpace.single 0 1 +
      (u.1.2 * fderiv ℝ χ (pmpStateX y) (pmpStateX h)) • EuclideanSpace.single 1 1 +
      (u.1.2 * fderiv ℝ ψext (pmpStateX y) (pmpStateX h)) • EuclideanSpace.single 2 1 +
      ((1 / 2 : ℝ) * fderiv ℝ gext (pmpStateX y) (pmpStateX h) u.1 u.1) •
        EuclideanSpace.single 3 1 := by
  rfl

/-- `pmpControlFieldFDeriv` is the Fréchet derivative in state of `pmpControlField`. -/
theorem hasFDerivAt_pmpControlField {χ ψext : (ℝ × ℝ × ℝ) → ℝ}
    {gext : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hψ : ContDiff ℝ ∞ ψext) (hg : ContDiff ℝ ∞ gext)
    {R : ℝ} (y : EuclideanSpace ℝ (Fin 4)) (u : ↥(Metric.closedBall (0 : ℝ × ℝ) R)) :
    HasFDerivAt (fun z ↦ pmpControlField χ ψext gext (z, u))
      (pmpControlFieldFDeriv χ ψext gext y u) y := by
  have hdχ : HasFDerivAt (fun z ↦ χ (pmpStateX z)) ((fderiv ℝ χ (pmpStateX y)).comp pmpStateX) y :=
    ((hχ.differentiable (by simp)) (pmpStateX y)).hasFDerivAt.comp y pmpStateX.hasFDerivAt
  have hdψ : HasFDerivAt (fun z ↦ ψext (pmpStateX z))
      ((fderiv ℝ ψext (pmpStateX y)).comp pmpStateX) y :=
    ((hψ.differentiable (by simp)) (pmpStateX y)).hasFDerivAt.comp y pmpStateX.hasFDerivAt
  have hdg : HasFDerivAt (fun z ↦ gext (pmpStateX z) u.1 u.1)
      ((evalBilinCLM u.1).comp ((fderiv ℝ gext (pmpStateX y)).comp pmpStateX)) y :=
    (evalBilinCLM u.1).hasFDerivAt.comp y
      (((hg.differentiable (by simp)) (pmpStateX y)).hasFDerivAt.comp y pmpStateX.hasFDerivAt)
  have h0 : HasFDerivAt (fun z ↦ (χ (pmpStateX z) * u.1.1) • e0)
      ((u.1.1 • ((fderiv ℝ χ (pmpStateX y)).comp pmpStateX)).smulRight e0) y :=
    ((hdχ.mul_const u.1.1).congr_fderiv (ContinuousLinearMap.ext fun h ↦ by
      simp)).smul_const e0
  have h1 : HasFDerivAt (fun z ↦ (χ (pmpStateX z) * u.1.2) • e1)
      ((u.1.2 • ((fderiv ℝ χ (pmpStateX y)).comp pmpStateX)).smulRight e1) y :=
    ((hdχ.mul_const u.1.2).congr_fderiv (ContinuousLinearMap.ext fun h ↦ by
      simp)).smul_const e1
  have h2 : HasFDerivAt (fun z ↦ (ψext (pmpStateX z) * u.1.2) • e2)
      ((u.1.2 • ((fderiv ℝ ψext (pmpStateX y)).comp pmpStateX)).smulRight e2) y :=
    ((hdψ.mul_const u.1.2).congr_fderiv (ContinuousLinearMap.ext fun h ↦ by
      simp)).smul_const e2
  have h3 := (hdg.const_mul (1 / 2 : ℝ)).smul_const e3
  exact ((h0.add h1).add h2).add h3

private lemma continuous_pmpControlField {χ ψext : (ℝ × ℝ × ℝ) → ℝ}
    {gext : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hψ : ContDiff ℝ ∞ ψext) (hg : ContDiff ℝ ∞ gext) {R : ℝ} :
    Continuous (pmpControlField χ ψext gext (R := R)) := by
  let U := ↥(Metric.closedBall (0 : ℝ × ℝ) R)
  have hX : Continuous (fun p : EuclideanSpace ℝ (Fin 4) × U ↦ pmpStateX p.1) :=
    pmpStateX.continuous.comp continuous_fst
  have hU : Continuous (fun p : EuclideanSpace ℝ (Fin 4) × U ↦ (p.2 : ℝ × ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hU1 : Continuous (fun p : EuclideanSpace ℝ (Fin 4) × U ↦ p.2.1.1) :=
    continuous_fst.comp hU
  have hU2 : Continuous (fun p : EuclideanSpace ℝ (Fin 4) × U ↦ p.2.1.2) :=
    continuous_snd.comp hU
  have hg_eval : Continuous (fun p : EuclideanSpace ℝ (Fin 4) × U ↦
      gext (pmpStateX p.1) p.2.1 p.2.1) := (((hg.continuous.comp hX).clm_apply hU).clm_apply hU)
  exact (((((hχ.continuous.comp hX).mul hU1).smul (continuous_const (y := e0))).add
    (((hχ.continuous.comp hX).mul hU2).smul (continuous_const (y := e1)))).add
    (((hψ.continuous.comp hX).mul hU2).smul (continuous_const (y := e2)))).add
    (((continuous_const (y := (1 / 2 : ℝ))).mul hg_eval).smul (continuous_const (y := e3)))

private lemma continuous_evalBilinCLM : Continuous evalBilinCLM := by
  have h1 : Continuous (fun u : ℝ × ℝ ↦ ContinuousLinearMap.apply ℝ ℝ u) :=
    (ContinuousLinearMap.flip (ContinuousLinearMap.id ℝ ((ℝ × ℝ) →L[ℝ] ℝ))).continuous
  have h2 : Continuous (fun u : ℝ × ℝ ↦ ContinuousLinearMap.apply ℝ ((ℝ × ℝ) →L[ℝ] ℝ) u) :=
    (ContinuousLinearMap.flip
      (ContinuousLinearMap.id ℝ ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ))).continuous
  exact (ContinuousLinearMap.compL ℝ ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) ((ℝ × ℝ) →L[ℝ] ℝ) ℝ
    ).continuous₂.comp (h1.prodMk h2)

private lemma continuous_pmpControlFieldFDeriv {χ ψext : (ℝ × ℝ × ℝ) → ℝ}
    {gext : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hψ : ContDiff ℝ ∞ ψext) (hg : ContDiff ℝ ∞ gext) {R : ℝ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin 4) × ↥(Metric.closedBall (0 : ℝ × ℝ) R) ↦
      pmpControlFieldFDeriv χ ψext gext p.1 p.2) := by
  let E := EuclideanSpace ℝ (Fin 4)
  let U := ↥(Metric.closedBall (0 : ℝ × ℝ) R)
  have hX : Continuous (fun p : E × U ↦ pmpStateX p.1) := pmpStateX.continuous.comp continuous_fst
  have hU : Continuous (fun p : E × U ↦ (p.2 : ℝ × ℝ)) := continuous_subtype_val.comp continuous_snd
  have hU1 : Continuous (fun p : E × U ↦ p.2.1.1) := continuous_fst.comp hU
  have hU2 : Continuous (fun p : E × U ↦ p.2.1.2) := continuous_snd.comp hU
  have hsm : ∀ v : E, Continuous (fun L : E →L[ℝ] ℝ ↦ L.smulRight v) := fun v ↦
    ((ContinuousLinearMap.smulRightL ℝ E E).flip v).continuous
  have hcR : Continuous (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ ↦ L.comp pmpStateX) :=
    ((ContinuousLinearMap.compL ℝ E (ℝ × ℝ × ℝ) ℝ).flip pmpStateX).continuous
  have hcB : Continuous (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) ↦
      L.comp pmpStateX) :=
    ((ContinuousLinearMap.compL ℝ E (ℝ × ℝ × ℝ)
      ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ)).flip pmpStateX).continuous
  have hdχ : Continuous (fun p : E × U ↦ (fderiv ℝ χ (pmpStateX p.1)).comp pmpStateX) :=
    hcR.comp ((hχ.continuous_fderiv (by simp)).comp hX)
  have hdψ : Continuous (fun p : E × U ↦ (fderiv ℝ ψext (pmpStateX p.1)).comp pmpStateX) :=
    hcR.comp ((hψ.continuous_fderiv (by simp)).comp hX)
  have hdg : Continuous (fun p : E × U ↦
      (evalBilinCLM p.2.1).comp ((fderiv ℝ gext (pmpStateX p.1)).comp pmpStateX)) :=
    (ContinuousLinearMap.compL ℝ E ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) ℝ).continuous₂.comp
      ((continuous_evalBilinCLM.comp hU).prodMk
        (hcB.comp ((hg.continuous_fderiv (by simp)).comp hX)))
  exact ((((hsm e0).comp (hU1.smul hdχ)).add ((hsm e1).comp (hU2.smul hdχ))).add
    ((hsm e2).comp (hU2.smul hdψ))).add
      ((hsm e3).comp ((continuous_const (y := (1 / 2 : ℝ))).smul hdg))

/-- `pmpControlField χ ψext gext` is a globally regular control field on `EuclideanSpace ℝ (Fin 4)`
with control set `Metric.closedBall (0 : ℝ × ℝ) R`. -/
theorem exists_isRegularControlField_pmpControlField {χ ψext : (ℝ × ℝ × ℝ) → ℝ}
    {gext : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hψ : ContDiff ℝ ∞ ψext) (hg : ContDiff ℝ ∞ gext)
    (hsχ : HasCompactSupport χ) (hsψ : HasCompactSupport ψext) (hsg : HasCompactSupport gext)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ M L : ℝ, Dynamics.IsRegularControlField (pmpControlField χ ψext gext (R := R)) M L := by
  let U := ↥(Metric.closedBall (0 : ℝ × ℝ) R)
  have hu_le : ∀ u : U, ‖(u : ℝ × ℝ)‖ ≤ R := fun u ↦ by
    have h := u.2; rwa [Metric.mem_closedBall, dist_zero_right] at h
  have hu1_le : ∀ u : U, |u.1.1| ≤ R := fun u ↦
    (by simp [Prod.norm_def] : |u.1.1| ≤ ‖(u : ℝ × ℝ)‖).trans (hu_le u)
  have hu2_le : ∀ u : U, |u.1.2| ≤ R := fun u ↦
    (by simp [Prod.norm_def] : |u.1.2| ≤ ‖(u : ℝ × ℝ)‖).trans (hu_le u)
  have he_norm : ∀ i : Fin 4, ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 4)).1
  obtain ⟨Cχ, hCχ0, hCχ⟩ := exists_norm_bound_of_hasCompactSupport hχ.continuous hsχ
  obtain ⟨Cψ, hCψ0, hCψ⟩ := exists_norm_bound_of_hasCompactSupport hψ.continuous hsψ
  obtain ⟨Cg, hCg0, hCg⟩ := exists_norm_bound_of_hasCompactSupport hg.continuous hsg
  obtain ⟨Dχ, hDχ0, hDχ⟩ := exists_norm_bound_of_hasCompactSupport
    (hχ.continuous_fderiv (by simp)) (hsχ.fderiv ℝ)
  obtain ⟨Dψ, hDψ0, hDψ⟩ := exists_norm_bound_of_hasCompactSupport
    (hψ.continuous_fderiv (by simp)) (hsψ.fderiv ℝ)
  obtain ⟨Dg, hDg0, hDg⟩ := exists_norm_bound_of_hasCompactSupport
    (hg.continuous_fderiv (by simp)) (hsg.fderiv ℝ)
  let M : ℝ := Cχ * R + Cχ * R + Cψ * R + (1 / 2) * (Cg * R * R)
  let L : ℝ := R * (Dχ * ‖pmpStateX‖) + R * (Dχ * ‖pmpStateX‖) + R * (Dψ * ‖pmpStateX‖) +
    (1 / 2) * (R * R * (Dg * ‖pmpStateX‖))
  have hfd_eq : (fun p : EuclideanSpace ℝ (Fin 4) × U ↦
      fderiv ℝ (fun z ↦ pmpControlField χ ψext gext (z, p.2)) p.1) =
      fun p ↦ pmpControlFieldFDeriv χ ψext gext p.1 p.2 :=
    funext fun p ↦ (hasFDerivAt_pmpControlField hχ hψ hg p.1 p.2).fderiv
  refine ⟨M, L, by positivity, by positivity, continuous_pmpControlField hχ hψ hg, fun u ↦ ?_,
    hfd_eq ▸ continuous_pmpControlFieldFDeriv hχ hψ hg, ?_, ?_⟩
  · have hXc : ContDiff ℝ 1 (pmpStateX : EuclideanSpace ℝ (Fin 4) → ℝ × ℝ × ℝ) := pmpStateX.contDiff
    have hge : ContDiff ℝ 1 (fun z ↦ gext (pmpStateX z) u.1 u.1) :=
      (evalBilinCLM u.1).contDiff.comp ((hg.of_le (by simp)).comp hXc)
    have h0 : ContDiff ℝ 1 (fun z ↦ (χ (pmpStateX z) * u.1.1) • e0) :=
      (((hχ.of_le (by simp)).comp hXc).mul contDiff_const).smul contDiff_const
    have h1 : ContDiff ℝ 1 (fun z ↦ (χ (pmpStateX z) * u.1.2) • e1) :=
      (((hχ.of_le (by simp)).comp hXc).mul contDiff_const).smul contDiff_const
    have h2 : ContDiff ℝ 1 (fun z ↦ (ψext (pmpStateX z) * u.1.2) • e2) :=
      (((hψ.of_le (by simp)).comp hXc).mul contDiff_const).smul contDiff_const
    have h3 : ContDiff ℝ 1 (fun z ↦ ((1 / 2 : ℝ) * gext (pmpStateX z) u.1 u.1) • e3) :=
      (contDiff_const.mul hge).smul contDiff_const
    dsimp only [pmpControlField]
    exact ((h0.add h1).add h2).add h3
  · intro y u
    have h0 : ‖(χ (pmpStateX y) * u.1.1) • e0‖ ≤ Cχ * R := by
      rw [norm_smul, show ‖e0‖ = 1 from he_norm 0, mul_one, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using hCχ (pmpStateX y)) (hu1_le u)
        (abs_nonneg _) hCχ0
    have h1 : ‖(χ (pmpStateX y) * u.1.2) • e1‖ ≤ Cχ * R := by
      rw [norm_smul, show ‖e1‖ = 1 from he_norm 1, mul_one, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using hCχ (pmpStateX y)) (hu2_le u)
        (abs_nonneg _) hCχ0
    have h2 : ‖(ψext (pmpStateX y) * u.1.2) • e2‖ ≤ Cψ * R := by
      rw [norm_smul, show ‖e2‖ = 1 from he_norm 2, mul_one, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using hCψ (pmpStateX y)) (hu2_le u)
        (abs_nonneg _) hCψ0
    have h3 : ‖((1 / 2 : ℝ) * gext (pmpStateX y) u.1 u.1) • e3‖ ≤ (1 / 2) * (Cg * R * R) := by
      rw [norm_smul, show ‖e3‖ = 1 from he_norm 3, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hgb : ‖gext (pmpStateX y) u.1 u.1‖ ≤ Cg * R * R :=
        ((gext (pmpStateX y) u.1).le_opNorm u.1).trans
          (mul_le_mul (((gext (pmpStateX y)).le_opNorm u.1).trans
            (mul_le_mul (hCg (pmpStateX y)) (hu_le u) (norm_nonneg _) hCg0))
            (hu_le u) (norm_nonneg _) (mul_nonneg hCg0 hR))
      simpa [Real.norm_eq_abs] using hgb
    dsimp only [pmpControlField, M]
    linarith [norm_add_le
      ((χ (pmpStateX y) * u.1.1) • e0 + (χ (pmpStateX y) * u.1.2) • e1 +
        (ψext (pmpStateX y) * u.1.2) • e2) (((1 / 2 : ℝ) * gext (pmpStateX y) u.1 u.1) • e3),
      norm_add_le ((χ (pmpStateX y) * u.1.1) • e0 + (χ (pmpStateX y) * u.1.2) • e1)
        ((ψext (pmpStateX y) * u.1.2) • e2),
      norm_add_le ((χ (pmpStateX y) * u.1.1) • e0) ((χ (pmpStateX y) * u.1.2) • e1)]
  · intro y u
    rw [(hasFDerivAt_pmpControlField hχ hψ hg y u).fderiv]
    have hsm_le : ∀ (φ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) (i : Fin 4),
        ‖φ.smulRight (EuclideanSpace.single i (1 : ℝ))‖ ≤ ‖φ‖ := fun φ i ↦ by
      rw [ContinuousLinearMap.norm_smulRight_apply, he_norm i, mul_one]
    have h0 : ‖(u.1.1 • ((fderiv ℝ χ (pmpStateX y)).comp pmpStateX)).smulRight e0‖ ≤
        R * (Dχ * ‖pmpStateX‖) :=
      (hsm_le _ 0).trans (by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hu1_le u) ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (hDχ _) (norm_nonneg _))) (norm_nonneg _) hR)
    have h1 : ‖(u.1.2 • ((fderiv ℝ χ (pmpStateX y)).comp pmpStateX)).smulRight e1‖ ≤
        R * (Dχ * ‖pmpStateX‖) :=
      (hsm_le _ 1).trans (by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hu2_le u) ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (hDχ _) (norm_nonneg _))) (norm_nonneg _) hR)
    have h2 : ‖(u.1.2 • ((fderiv ℝ ψext (pmpStateX y)).comp pmpStateX)).smulRight e2‖ ≤
        R * (Dψ * ‖pmpStateX‖) :=
      (hsm_le _ 2).trans (by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hu2_le u) ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (hDψ _) (norm_nonneg _))) (norm_nonneg _) hR)
    have hev_norm : ‖evalBilinCLM u.1‖ ≤ R * R := by
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hR hR) fun B ↦ ?_
      change ‖B u.1 u.1‖ ≤ R * R * ‖B‖
      calc ‖B u.1 u.1‖ ≤ ‖B u.1‖ * ‖u.1‖ := (B u.1).le_opNorm u.1
        _ ≤ (‖B‖ * ‖u.1‖) * ‖u.1‖ := mul_le_mul_of_nonneg_right (B.le_opNorm u.1) (norm_nonneg _)
        _ ≤ (‖B‖ * R) * R := mul_le_mul (mul_le_mul_of_nonneg_left (hu_le u) (norm_nonneg _))
            (hu_le u) (norm_nonneg _) (mul_nonneg (norm_nonneg _) hR)
        _ = R * R * ‖B‖ := by ring
    have h3 : ‖((1 / 2 : ℝ) • ((evalBilinCLM u.1).comp
        ((fderiv ℝ gext (pmpStateX y)).comp pmpStateX))).smulRight e3‖ ≤
        (1 / 2) * (R * R * (Dg * ‖pmpStateX‖)) :=
      (hsm_le _ 3).trans (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul hev_norm ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_right (hDg _) (norm_nonneg _)))
            (norm_nonneg _) (mul_nonneg hR hR))) (by norm_num))
    dsimp only [pmpControlFieldFDeriv, L]
    linarith [norm_add_le
      ((u.1.1 • ((fderiv ℝ χ (pmpStateX y)).comp pmpStateX)).smulRight e0 +
        (u.1.2 • ((fderiv ℝ χ (pmpStateX y)).comp pmpStateX)).smulRight e1 +
        (u.1.2 • ((fderiv ℝ ψext (pmpStateX y)).comp pmpStateX)).smulRight e2)
      (((1 / 2 : ℝ) • ((evalBilinCLM u.1).comp
        ((fderiv ℝ gext (pmpStateX y)).comp pmpStateX))).smulRight e3),
      norm_add_le
        ((u.1.1 • ((fderiv ℝ χ (pmpStateX y)).comp pmpStateX)).smulRight e0 +
          (u.1.2 • ((fderiv ℝ χ (pmpStateX y)).comp pmpStateX)).smulRight e1)
        ((u.1.2 • ((fderiv ℝ ψext (pmpStateX y)).comp pmpStateX)).smulRight e2),
      norm_add_le
        ((u.1.1 • ((fderiv ℝ χ (pmpStateX y)).comp pmpStateX)).smulRight e0)
        ((u.1.2 • ((fderiv ℝ χ (pmpStateX y)).comp pmpStateX)).smulRight e1)]

/-- Backward Grönwall support invariance: any controlled trajectory of `pmpControlField` starting
in `tsupport χ` remains in `tsupport χ` throughout `[t₁, t₂]`. -/
theorem controlTraj_mem_tsupport {χ ψext : (ℝ × ℝ × ℝ) → ℝ}
    {gext : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}
    (hψsupp : tsupport ψext ⊆ tsupport χ) (hgsupp : tsupport gext ⊆ tsupport χ)
    {R M L t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hf : Dynamics.IsRegularControlField (pmpControlField χ ψext gext (R := R)) M L)
    {x₀ : EuclideanSpace ℝ (Fin 4)} (hx₀ : pmpStateX x₀ ∈ tsupport χ)
    (u : Dynamics.EkelandControl t₁ t₂ ↥(Metric.closedBall (0 : ℝ × ℝ) R)) :
    ∀ t ∈ Icc t₁ t₂, pmpStateX (Dynamics.controlTraj hf ht x₀ u t) ∈ tsupport χ := by
  set y := Dynamics.controlTraj hf ht x₀ u
  intro tstar htstar
  by_contra hnot
  have hf_zero : ∀ v : ↥(Metric.closedBall (0 : ℝ × ℝ) R),
      pmpControlField χ ψext gext (y tstar, v) = 0 := fun v ↦ by
    have hχ0 : χ (pmpStateX (y tstar)) = 0 :=
      Function.notMem_support.mp fun h ↦ hnot (subset_closure h)
    have hψ0 : ψext (pmpStateX (y tstar)) = 0 :=
      Function.notMem_support.mp fun h ↦ hnot (hψsupp (subset_closure h))
    have hg0 : gext (pmpStateX (y tstar)) = 0 :=
      Function.notMem_support.mp fun h ↦ hnot (hgsupp (subset_closure h))
    rw [pmpControlField_def, hχ0, hψ0, hg0]; simp
  have hy_cont : ContinuousOn y (Icc t₁ t₂) := Dynamics.continuousOn_controlTraj hf ht x₀ u
  have hint_all :=
    (hf.isCaratheodoryLipschitzOn_control ht u.aestronglyMeasurable_rep).integrableOn_comp hy_cont
  have hsub : Icc t₁ tstar ⊆ Icc t₁ t₂ := Icc_subset_Icc_right htstar.2
  have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_right (a := t₁) (b := tstar)
    (C := 0) (u := fun t ↦ ‖y t - y tstar‖) (k := fun _ ↦ L)
    ((hy_cont.mono hsub).sub continuousOn_const).norm
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ hf.nonneg_lip)
    (fun t htI ↦ by
      rw [zero_add]
      have hdiff : y t - y tstar =
          -∫ s in t..tstar, pmpControlField χ ψext gext (y s, u.rep s) := by
        have h1 := Dynamics.controlTraj_eq_add_intervalIntegral hf ht x₀ u t (hsub htI)
        have h2 := Dynamics.controlTraj_eq_add_intervalIntegral hf ht x₀ u tstar htstar
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Icc_of_le htI.1).mpr
            (hint_all.mono_set (Icc_subset_Icc_right (htI.2.trans htstar.2))))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le htI.2).mpr
            (hint_all.mono_set (Icc_subset_Icc htI.1 htstar.2)))
        change y t = x₀ + ∫ s in t₁..t, pmpControlField χ ψext gext (y s, u.rep s) at h1
        change y tstar = x₀ + ∫ s in t₁..tstar, pmpControlField χ ψext gext (y s, u.rep s) at h2
        rw [h1, h2, ← hadj]; abel
      rw [hdiff, norm_neg]
      have hku_int : IntervalIntegrable (fun s ↦ L * ‖y s - y tstar‖) volume t tstar :=
        (((hy_cont.mono hsub).sub continuousOn_const).norm.mono
          (Icc_subset_Icc_left htI.1)).intervalIntegrable_of_Icc htI.2 |>.const_mul L
      refine intervalIntegral.norm_integral_le_of_norm_le htI.2 (Eventually.of_forall fun s _ ↦ ?_)
        hku_int
      have hlip := hf.lipschitz_state (y s) (y tstar) (u.rep s)
      rwa [hf_zero (u.rep s), sub_zero] at hlip)
    t₁ (left_mem_Icc.mpr htstar.1)
  rw [zero_mul] at hgr
  have hy0 : y t₁ = y tstar := sub_eq_zero.mp (norm_le_zero_iff.mp hgr)
  rw [show y t₁ = x₀ from Dynamics.controlTraj_initial hf ht x₀ u] at hy0
  exact hnot (hy0 ▸ hx₀)

/-- Energy lower bound `(c² / 2) * (t₂ - t₁) ≤ y(t₂)₃` for any feasible competing controlled
trajectory matching the endpoints of a constant-speed length minimizer `η`. -/
theorem feasible_traj_energy_lower_bound {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} (hg : IsSmoothHorizMetricOn Ω g)
    {χ : (ℝ × ℝ × ℝ) → ℝ} (hχ_supp : tsupport χ ⊆ (cylinderOpens Ω : Set (ℝ × ℝ × ℝ)))
    {R M L t₁ t₂ c : ℝ} (ht : t₁ ≤ t₂) (hc : 0 ≤ c)
    (hf : Dynamics.IsRegularControlField
      (pmpControlField χ (extendByZero (cylinderOpens Ω) χ ψ)
        (extendByZero (cylinderOpens Ω) (fun x ↦ χ x ^ 2) g) (R := R)) M L)
    {η : ℝ → ℝ × ℝ × ℝ} (hmin : IsLengthMinimizerOn Ω ψ g η t₁ t₂)
    (hspeed : ∀ᵐ t ∂volume.restrict (Icc t₁ t₂), horizSpeed g η t = c)
    (hx₀ : η t₁ ∈ tsupport χ)
    (u : Dynamics.EkelandControl t₁ t₂ ↥(Metric.closedBall (0 : ℝ × ℝ) R))
    (h_end : pmpStateX (Dynamics.controlTraj hf ht (pmpToState (η t₁) 0) u t₂) = η t₂) :
    (c ^ 2 / 2) * (t₂ - t₁) ≤ Dynamics.controlTraj hf ht (pmpToState (η t₁) 0) u t₂ 3 := by
  let ψext := extendByZero (cylinderOpens Ω) χ ψ
  let gext := extendByZero (cylinderOpens Ω) (fun x ↦ χ x ^ 2) g
  set x₀ := pmpToState (η t₁) 0
  set y := Dynamics.controlTraj hf ht x₀ u
  set w : ℝ → ℝ × ℝ × ℝ := fun t ↦ pmpStateX (y t)
  have hψs : tsupport ψext ⊆ tsupport χ := tsupport_extendByZero_subset _ _ _
  have hgs : tsupport gext ⊆ tsupport χ :=
    (tsupport_extendByZero_subset _ _ _).trans (closure_mono fun x hx h0 ↦ hx (by simp [h0]))
  have hts : ∀ t ∈ Icc t₁ t₂, w t ∈ tsupport χ :=
    controlTraj_mem_tsupport hψs hgs ht hf (by rwa [pmpStateX_pmpToState]) u
  have hw_mem : ∀ t ∈ Icc t₁ t₂, w t ∈ cylinderOpens Ω := fun t htI ↦ hχ_supp (hts t htI)
  have hw_ac : AbsolutelyContinuousOnInterval w t₁ t₂ :=
    pmpStateX.lipschitzWith.comp_absolutelyContinuousOnInterval
      (Dynamics.absolutelyContinuousOnInterval_controlTraj hf ht x₀ u)
  have hw_deriv : ∀ᵐ t ∂volume.restrict (Icc t₁ t₂),
      deriv w t = (χ (w t) * (u.rep t).1.1, χ (w t) * (u.rep t).1.2,
        ψ (w t) * (χ (w t) * (u.rep t).1.2)) ∧
      pmpControlField χ ψext gext (y t, u.rep t) 3 = (1 / 2 : ℝ) * (horizSpeed g w t) ^ 2 := by
    filter_upwards [Dynamics.ae_hasDerivAt_controlTraj hf ht x₀ u,
      ae_restrict_mem measurableSet_Icc] with t hdy htI
    have hdw : deriv w t = pmpStateX (pmpControlField χ ψext gext (y t, u.rep t)) :=
      (pmpStateX.hasFDerivAt.comp_hasDerivAt t hdy).deriv
    have hc_eq := pmpControlField_coords χ ψext gext (y t) (u.rep t)
    have hψw : ψext (w t) = χ (w t) * ψ (w t) := extendByZero_of_mem (hw_mem t htI)
    have hgw : gext (w t) = (χ (w t) ^ 2) • g (w t) := extendByZero_of_mem (hw_mem t htI)
    have hdw_eq : deriv w t = (χ (w t) * (u.rep t).1.1, χ (w t) * (u.rep t).1.2,
        ψ (w t) * (χ (w t) * (u.rep t).1.2)) := by
      rw [hdw, pmpStateX_apply]
      refine Prod.ext hc_eq.1 (Prod.ext hc_eq.2.1 ?_)
      change pmpControlField χ ψext gext (y t, u.rep t) 2 = _
      rw [hc_eq.2.2.1]; change ψext (w t) * (u.rep t).1.2 = _; rw [hψw]; ring
    refine ⟨hdw_eq, ?_⟩
    rw [hc_eq.2.2.2]; change (1 / 2 : ℝ) * gext (w t) (u.rep t).1 (u.rep t).1 = _
    rw [hgw, horizSpeed_apply, horizMetricEval_apply,
      Real.sq_sqrt (hg.nonneg (hw_mem t htI) _), hdw_eq]
    have hsm : (χ (w t) * (u.rep t).1.1, χ (w t) * (u.rep t).1.2) = χ (w t) • (u.rep t).1 := by
      ext <;> simp
    rw [hsm]; simp only [smul_apply, map_smul, smul_eq_mul]; ring
  have hw_hor : IsHorizontalACCurveOn Ω ψ w t₁ t₂ :=
    isHorizontalACCurveOn_iff.mpr ⟨ht, hw_mem, hw_ac, hw_deriv.mono fun t ht' ↦ by
      rw [mem_frameDistribution_horizFrame_iff, ht'.1]; ring⟩
  have hlen_η : subRiemannianLengthOn g η t₁ t₂ = c * (t₂ - t₁) := by
    rw [subRiemannianLengthOn_apply]
    have hae : ∀ᵐ t ∂volume.restrict (uIoc t₁ t₂), horizSpeed g η t = c :=
      ae_restrict_of_ae_restrict_of_subset (by rw [uIoc_of_le ht]; exact Ioc_subset_Icc_self) hspeed
    rw [ae_restrict_iff' measurableSet_uIoc] at hae
    rw [intervalIntegral.integral_congr_ae hae]; simp [mul_comm]
  have hlen_le : c * (t₂ - t₁) ≤ subRiemannianLengthOn g w t₁ t₂ := by
    have hdist_le := subRiemannianEDist_le_length_on (g := g) hw_hor
    have hw0 : w t₁ = η t₁ := by simp [w, y, x₀]
    have hw2 : w t₂ = η t₂ := h_end
    rw [hw0, hw2, ← (isLengthMinimizerOn_iff.mp hmin).2, hlen_η] at hdist_le
    exact (ENNReal.ofReal_le_ofReal_iff (subRiemannianLengthOn_nonneg ht)).mp hdist_le
  let pr3 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)
  have hint_all : IntervalIntegrable (fun s ↦ pmpControlField χ ψext gext (y s, u.rep s))
      volume t₁ t₂ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
      ((hf.isCaratheodoryLipschitzOn_control ht u.aestronglyMeasurable_rep).integrableOn_comp
        (Dynamics.continuousOn_controlTraj hf ht x₀ u))
  have hy3 : y t₂ 3 = ∫ s in t₁..t₂, pmpControlField χ ψext gext (y s, u.rep s) 3 := by
    have hsol := Dynamics.controlTraj_eq_add_intervalIntegral hf ht x₀ u t₂ (right_mem_Icc.mpr ht)
    have hval := congrArg pr3 hsol
    rw [map_add, ← pr3.intervalIntegral_comp_comm hint_all] at hval
    simpa [pr3, y, x₀, pmpToState_apply_three] using hval
  have hint_f3 : IntervalIntegrable (fun s ↦ pmpControlField χ ψext gext (y s, u.rep s) 3)
      volume t₁ t₂ :=
    ⟨pr3.integrable_comp hint_all.1, pr3.integrable_comp hint_all.2⟩
  have hint_sp := intervalIntegrable_horizSpeed hg ht hw_mem hw_ac
  have hineq := intervalIntegral.integral_mono_ae_restrict ht
    ((hint_sp.const_mul c).sub (intervalIntegrable_const (c := c ^ 2 / 2))) hint_f3
    (hw_deriv.mono fun s hs ↦ by
      change c * horizSpeed g w s - c ^ 2 / 2 ≤ pmpControlField χ ψext gext (y s, u.rep s) 3
      rw [hs.2]; nlinarith [sq_nonneg (horizSpeed g w s - c)])
  rw [intervalIntegral.integral_sub (hint_sp.const_mul c)
      (intervalIntegrable_const (c := c ^ 2 / 2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    ← subRiemannianLengthOn_apply, ← hy3] at hineq
  nlinarith [mul_le_mul_of_nonneg_left hlen_le hc]

end ControlFieldConstruction

end Papers.arxiv_2505_11284
