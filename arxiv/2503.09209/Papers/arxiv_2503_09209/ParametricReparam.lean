module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Urs Frauenfelder, "Periodic orbits in
   time-dependent planar Stark-Zeeman systems", arXiv:2503.09209v1,
   https://arxiv.org/abs/2503.09209v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2503_09209.TimeReparam

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Calculus.Deriv.AddCircle
import TauCeti.Topology.Instances.AddCircle.Lift

/-!
# Parametric Smooth Inverse Theorem for Circle Time Reparametrizations

This module proves the joint $C^\infty$ smoothness in finite-dimensional Euclidean parameters
and time for both the forward and inverse Sundman time reparametrizations and the symmetric
inverse-norm time reparametrization for Urs Frauenfelder, *Periodic orbits in time-dependent
planar Stark-Zeeman systems* (`arXiv:2503.09209v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_09209.contDiff_parametric_reparamInv`: joint $C^\infty$ smoothness of
  $(u, t) \mapsto \tau_{Z(u, \cdot)}(t)$.
* `Papers.arxiv_2503_09209.invNormReparamLift`,
  `Papers.arxiv_2503_09209.invNormReparamInvLift`,
  `Papers.arxiv_2503_09209.invNormReparamInvLift_spec`,
  `Papers.arxiv_2503_09209.contDiff_parametric_invNormReparamInv`: forward/inverse
  inverse-norm circle reparametrizations and their joint $C^\infty$ dependence on parameters.

## Source correspondence

* Section 7 (`\label{correspondence}`, lines 537–556, diffeomorphisms $\Sigma_n$): joint smooth
  dependence of $\tau_z$ and $\tau_q^{-1}$ on finite-dimensional parameters.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2503_09209

private noncomputable def shearCLE (k : ℕ) (L : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ)
    (c : ℝ) (hc : c ≠ 0) :
    (EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ] (EuclideanSpace ℝ (Fin k) × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ (p.1, L p.1 + c * p.2)
      invFun := fun q ↦ (q.1, c⁻¹ * (q.2 - L q.1))
      map_add' := fun p₁ p₂ ↦ Prod.ext rfl (by dsimp; rw [map_add]; ring)
      map_smul' := fun r p ↦ Prod.ext rfl (by dsimp; rw [map_smul]; ring)
      left_inv := fun p ↦ Prod.ext rfl (by dsimp; field_simp [hc]; ring)
      right_inv := fun q ↦ Prod.ext rfl (by dsimp; field_simp [hc]; ring) }

private lemma contDiff_parametric_cumul_ratio {k : ℕ}
    {w : EuclideanSpace ℝ (Fin k) × ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hw_pos : ∀ u τ, 0 < w (u, τ)) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin k) × ℝ ↦
      (∫ s in (0 : ℝ)..p.2, w (p.1, s)) / (∫ s in (0 : ℝ)..1, w (p.1, s))) := by
  have hDen_pos : ∀ u : EuclideanSpace ℝ (Fin k), 0 < ∫ s in (0 : ℝ)..1, w (u, s) := fun u ↦
    intervalIntegral.integral_pos zero_lt_one
      (show Continuous (fun s ↦ w (u, s)) from
        hw.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun s _ ↦ (hw_pos u s).le) ⟨0, ⟨le_rfl, zero_le_one⟩, hw_pos u 0⟩
  have hDen_cd : ContDiff ℝ ∞ (fun u : EuclideanSpace ℝ (Fin k) ↦ ∫ s in (0 : ℝ)..1, w (u, s)) :=
    hw.parametric_intervalIntegral (μ := volume) (a := 0) (b := 1)
  have hNum_eq : (fun p : EuclideanSpace ℝ (Fin k) × ℝ ↦ ∫ s in (0 : ℝ)..p.2, w (p.1, s)) =
      fun p ↦ p.2 * ∫ θ in (0 : ℝ)..1, w (p.1, θ * p.2) := by
    ext ⟨u, τ⟩
    rcases eq_or_ne τ 0 with rfl | hτ
    · simp
    · have hw_u : Continuous (fun s ↦ w (u, s)) :=
        hw.continuous.comp (continuous_const.prodMk continuous_id)
      have hcov := intervalIntegral.integral_comp_mul_deriv
        (a := (0 : ℝ)) (b := 1) (f := fun θ : ℝ ↦ θ * τ) (f' := fun _ ↦ τ)
        (g := fun s ↦ w (u, s))
        (fun θ _ ↦ by simpa using (hasDerivAt_id θ).mul_const τ) continuousOn_const hw_u
      simp only [zero_mul, one_mul, Function.comp_apply] at hcov
      calc (∫ s in (0 : ℝ)..τ, w (u, s))
          = ∫ θ in (0 : ℝ)..1, w (u, θ * τ) * τ := hcov.symm
        _ = ∫ θ in (0 : ℝ)..1, τ * w (u, θ * τ) := by congr 1; ext θ; ring
        _ = τ * ∫ θ in (0 : ℝ)..1, w (u, θ * τ) := intervalIntegral.integral_const_mul _ _
  have hNum_cd : ContDiff ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin k) × ℝ ↦ ∫ s in (0 : ℝ)..p.2, w (p.1, s)) := by
    rw [hNum_eq]
    have hinner : ContDiff ℝ ∞
        (fun q : (EuclideanSpace ℝ (Fin k) × ℝ) × ℝ ↦ w (q.1.1, q.2 * q.1.2)) :=
      hw.comp ((contDiff_fst.comp contDiff_fst).prodMk
        (contDiff_snd.mul (contDiff_snd.comp contDiff_fst)))
    exact contDiff_snd.mul (hinner.parametric_intervalIntegral (μ := volume) (a := 0) (b := 1))
  exact hNum_cd.div (hDen_cd.comp contDiff_fst) fun p ↦ (hDen_pos p.1).ne'

private lemma contDiff_parametric_weight_inv {k : ℕ}
    {w : EuclideanSpace ℝ (Fin k) × ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hw_pos : ∀ u τ, 0 < w (u, τ))
    {Ψ : EuclideanSpace ℝ (Fin k) → ℝ → ℝ}
    (hleft : ∀ u τ,
      Ψ u ((∫ s in (0 : ℝ)..τ, w (u, s)) / (∫ s in (0 : ℝ)..1, w (u, s))) = τ)
    (hright : ∀ u t,
      (∫ s in (0 : ℝ)..(Ψ u t), w (u, s)) / (∫ s in (0 : ℝ)..1, w (u, s)) = t) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin k) × ℝ ↦ Ψ p.1 p.2) := by
  let Φ : EuclideanSpace ℝ (Fin k) × ℝ → ℝ := fun p ↦
    (∫ s in (0 : ℝ)..p.2, w (p.1, s)) / (∫ s in (0 : ℝ)..1, w (p.1, s))
  have hΦ_cd : ContDiff ℝ ∞ Φ := contDiff_parametric_cumul_ratio hw hw_pos
  let F : EuclideanSpace ℝ (Fin k) × ℝ → EuclideanSpace ℝ (Fin k) × ℝ := fun p ↦ (p.1, Φ p)
  have hF_cd : ContDiff ℝ ∞ F := contDiff_fst.prodMk hΦ_cd
  let G : EuclideanSpace ℝ (Fin k) × ℝ → EuclideanSpace ℝ (Fin k) × ℝ :=
    fun q ↦ (q.1, Ψ q.1 q.2)
  have hGF : ∀ p, G (F p) = p := fun ⟨u, τ⟩ ↦ Prod.ext rfl (hleft u τ)
  have hFG : ∀ q, F (G q) = q := fun ⟨u, t⟩ ↦ Prod.ext rfl (hright u t)
  refine contDiff_iff_contDiffAt.mpr fun q₀ ↦ ?_
  let p₀ := G q₀
  have hDen_pos : 0 < ∫ s in (0 : ℝ)..1, w (p₀.1, s) :=
    intervalIntegral.integral_pos zero_lt_one
      (show Continuous (fun s ↦ w (p₀.1, s)) from
        hw.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun s _ ↦ (hw_pos p₀.1 s).le) ⟨0, ⟨le_rfl, zero_le_one⟩, hw_pos p₀.1 0⟩
  have hΦ_u_diff : DifferentiableAt ℝ (fun u ↦ Φ (u, p₀.2)) p₀.1 :=
    ((hΦ_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)).differentiableAt
  let L : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ := fderiv ℝ (fun u ↦ Φ (u, p₀.2)) p₀.1
  let c : ℝ := w (p₀.1, p₀.2) / ∫ s in (0 : ℝ)..1, w (p₀.1, s)
  have hc_pos : 0 < c := div_pos (hw_pos p₀.1 p₀.2) hDen_pos
  have hΦ_τ_deriv : HasDerivAt (fun τ ↦ Φ (p₀.1, τ)) c p₀.2 := by
    have hw_cont : Continuous (fun s ↦ w (p₀.1, s)) :=
      hw.continuous.comp (continuous_const.prodMk continuous_id)
    exact ((hw_cont.integral_hasStrictDerivAt 0 p₀.2).hasDerivAt).div_const
      (∫ s in (0 : ℝ)..1, w (p₀.1, s))
  have hΦ_fderiv : HasFDerivAt Φ
      (L.comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin k)) ℝ) +
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin k)) ℝ).smulRight c) p₀ := by
    have hd_tot : HasFDerivAt Φ (fderiv ℝ Φ p₀) p₀ :=
      (hΦ_cd.differentiable (by simp)).differentiableAt.hasFDerivAt
    have hd_u : HasFDerivAt (fun u ↦ Φ (u, p₀.2)) L p₀.1 := hΦ_u_diff.hasFDerivAt
    have hd_u' : HasFDerivAt (fun u ↦ Φ (u, p₀.2))
        ((fderiv ℝ Φ p₀).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin k)) ℝ)) p₀.1 :=
      HasFDerivAt.comp (f := fun e : EuclideanSpace ℝ (Fin k) ↦ (e, p₀.2)) (g := Φ)
        p₀.1 hd_tot (hasFDerivAt_prodMk_left (𝕜 := ℝ) p₀.1 p₀.2)
    have hL_eq := hd_u'.unique hd_u
    have hd_τ' : HasDerivAt (fun τ ↦ Φ (p₀.1, τ)) ((fderiv ℝ Φ p₀) (0, 1)) p₀.2 :=
      (HasFDerivAt.comp (f := fun τ : ℝ ↦ (p₀.1, τ)) (g := Φ)
        p₀.2 hd_tot (hasFDerivAt_prodMk_right (𝕜 := ℝ) p₀.1 p₀.2)).hasDerivAt
    have hc_eq : (fderiv ℝ Φ p₀) (0, 1) = c := hd_τ'.unique hΦ_τ_deriv
    refine hd_tot.congr_fderiv (ContinuousLinearMap.ext fun ⟨du, dτ⟩ ↦ ?_)
    have hdecomp : (du, dτ) = (du, (0 : ℝ)) + dτ • ((0 : EuclideanSpace ℝ (Fin k)), (1 : ℝ)) := by
      ext <;> simp
    rw [hdecomp, map_add, map_smul]
    have hinl : (fderiv ℝ Φ p₀) (du, 0) = L du := by rw [← hL_eq]; rfl
    simp [hinl, hc_eq]
  let ev := shearCLE k L c hc_pos.ne'
  have hF_fderiv : HasFDerivAt F
      (ev : EuclideanSpace ℝ (Fin k) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin k) × ℝ) p₀ := by
    refine (hasFDerivAt_fst.prodMk hΦ_fderiv).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨du, dτ⟩ ↦ Prod.ext rfl ?_)
    change L du + dτ * c = L du + c * dτ; ring
  have hF_at : ContDiffAt ℝ (∞ : WithTop ℕ∞) F p₀ := hF_cd.contDiffAt
  have hF_strict : HasStrictFDerivAt F
      (ev : EuclideanSpace ℝ (Fin k) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin k) × ℝ) p₀ :=
    hF_at.hasStrictFDerivAt hF_fderiv (by simp)
  have heq_G : G =ᶠ[𝓝 (F p₀)] hF_at.localInverse hF_fderiv (by simp) :=
    hF_strict.localInverse_unique (Eventually.of_forall hGF)
  have hG_cd : ContDiffAt ℝ ∞ G q₀ := by
    rw [← hFG q₀]
    exact (hF_at.to_localInverse hF_fderiv (by simp)).congr_of_eventuallyEq heq_G
  exact contDiff_snd.contDiffAt.comp q₀ hG_cd

/-- Smooth parametric inverse function theorem for Sundman time reparametrizations: for a smooth
family $Z : \mathbb{R}^k \times \mathbb{R} \to \mathbb{C}$ of nonvanishing curves with 1-periodic
norm, $(u, t) \mapsto \tau_{Z(u, \cdot)}(t)$ is jointly $C^\infty$. -/
theorem contDiff_parametric_reparamInv {k : ℕ}
    {Z : EuclideanSpace ℝ (Fin k) × ℝ → ℂ}
    (hZ : ContDiff ℝ ∞ Z) (hne : ∀ u τ, Z (u, τ) ≠ 0)
    (hper : ∀ u τ, ‖Z (u, τ + 1)‖ = ‖Z (u, τ)‖) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin k) × ℝ ↦
      reparamInvLift (fun τ ↦ Z (p.1, τ)) p.2) := by
  refine contDiff_parametric_weight_inv (hZ.norm_sq ℂ)
    (fun u τ ↦ sq_pos_of_pos (norm_pos_iff.mpr (hne u τ)))
    (Ψ := fun u t ↦ reparamInvLift (fun τ ↦ Z (u, τ)) t) ?_ ?_
  · intro u τ
    have hZu : ContDiff ℝ ∞ (fun s ↦ Z (u, s)) := hZ.comp (contDiff_const.prodMk contDiff_id)
    have h := reparamInvLift_reparamLift hZu (hper u)
      (normSqIntegral_pos_of_ne_zero hZu.continuous (hne u))
      (finite_zeros_of_ne_zero (hne u)) τ
    rwa [reparamLift_def, normSqIntegral_def] at h
  · intro u t
    have hZu : ContDiff ℝ ∞ (fun s ↦ Z (u, s)) := hZ.comp (contDiff_const.prodMk contDiff_id)
    have h := reparamLift_reparamInvLift hZu (hper u)
      (normSqIntegral_pos_of_ne_zero hZu.continuous (hne u))
      (finite_zeros_of_ne_zero (hne u)) t
    rwa [reparamLift_def, normSqIntegral_def] at h

/-- Forward inverse-norm time reparametrization
$\tau_Q(t) = \left(\int_0^t |q(s)|^{-1}\,ds\right) / \left(\int_0^1 |q(s)|^{-1}\,ds\right)$
for a nonvanishing curve $q : \mathbb{R} \to \mathbb{C}$. -/
noncomputable def invNormReparamLift (q : ℝ → ℂ) (t : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..t, (‖q s‖)⁻¹) / (∫ s in (0 : ℝ)..1, (‖q s‖)⁻¹)

theorem invNormReparamLift_def (q : ℝ → ℂ) (t : ℝ) :
    invNormReparamLift q t =
      (∫ s in (0 : ℝ)..t, (‖q s‖)⁻¹) / (∫ s in (0 : ℝ)..1, (‖q s‖)⁻¹) := by rfl

/-- Inverse of `invNormReparamLift q`, defined via the order-isomorphism inverse when
`invNormReparamLift q` is strictly monotone and surjective, and `id` otherwise. -/
noncomputable def invNormReparamInvLift (q : ℝ → ℂ) : ℝ → ℝ :=
  @dite _ (StrictMono (invNormReparamLift q) ∧ Surjective (invNormReparamLift q))
    (Classical.propDecidable _)
    (fun h ↦ ⇑(StrictMono.orderIsoOfSurjective (invNormReparamLift q) h.1 h.2).symm)
    (fun _ ↦ id)

theorem invNormReparamInvLift_def (q : ℝ → ℂ) :
    invNormReparamInvLift q =
      @dite _ (StrictMono (invNormReparamLift q) ∧ Surjective (invNormReparamLift q))
        (Classical.propDecidable _)
        (fun h ↦ ⇑(StrictMono.orderIsoOfSurjective (invNormReparamLift q) h.1 h.2).symm)
        (fun _ ↦ id) := by rfl

/-- Left and right inverse and shift properties of `invNormReparamInvLift q` for a smooth
nonvanishing curve $q$ with 1-periodic norm. -/
theorem invNormReparamInvLift_spec {q : ℝ → ℂ} (hq : ContDiff ℝ ∞ q)
    (hper : ∀ s, ‖q (s + 1)‖ = ‖q s‖) (hne : ∀ s, q s ≠ 0) :
    StrictMono (invNormReparamLift q) ∧
      (∀ t, invNormReparamInvLift q (invNormReparamLift q t) = t) ∧
      (∀ τ, invNormReparamLift q (invNormReparamInvLift q τ) = τ) ∧
      (∀ τ, invNormReparamInvLift q (τ + 1) = invNormReparamInvLift q τ + 1) := by
  have hw_cont : Continuous (fun s ↦ (‖q s‖)⁻¹) :=
    hq.continuous.norm.inv₀ fun s ↦ norm_ne_zero_iff.mpr (hne s)
  have hden_pos : 0 < ∫ s in (0 : ℝ)..1, (‖q s‖)⁻¹ :=
    intervalIntegral.integral_pos zero_lt_one hw_cont.continuousOn
      (fun s _ ↦ inv_nonneg.mpr (norm_nonneg _))
      ⟨0, ⟨le_rfl, zero_le_one⟩, inv_pos.mpr (norm_pos_iff.mpr (hne 0))⟩
  have hderiv : ∀ t, HasDerivAt (invNormReparamLift q)
      ((‖q t‖)⁻¹ / ∫ s in (0 : ℝ)..1, (‖q s‖)⁻¹) t := fun t ↦
    ((hw_cont.integral_hasStrictDerivAt 0 t).hasDerivAt).div_const _
  have hmono : StrictMono (invNormReparamLift q) :=
    strictMono_of_hasDerivAt_pos hderiv fun t ↦
      div_pos (inv_pos.mpr (norm_pos_iff.mpr (hne t))) hden_pos
  have hper_w : Periodic (fun s ↦ (‖q s‖)⁻¹) 1 := fun s ↦ by simp [hper s]
  have hshift_one : ∀ t, invNormReparamLift q (t + 1) = invNormReparamLift q t + 1 := fun t ↦ by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hw_cont.intervalIntegrable (μ := volume) 0 t)
      (hw_cont.intervalIntegrable (μ := volume) t (t + 1))
    have ht1 : (∫ s in t..(t + 1), (‖q s‖)⁻¹) = ∫ s in (0 : ℝ)..1, (‖q s‖)⁻¹ := by
      simpa [zero_add] using hper_w.intervalIntegral_add_eq t 0
    rw [invNormReparamLift_def, invNormReparamLift_def, ← hadj, ht1, add_div,
      div_self hden_pos.ne']
  obtain ⟨_, _, hFG, _, _⟩ := AddCircle.exists_lift_inverse (T := 1) hderiv hshift_one
    fun t ↦ div_pos (inv_pos.mpr (norm_pos_iff.mpr (hne t))) hden_pos
  have hsurj : Surjective (invNormReparamLift q) := hFG.surjective
  have heq : invNormReparamInvLift q =
      ⇑(StrictMono.orderIsoOfSurjective (invNormReparamLift q) hmono hsurj).symm := by
    rw [invNormReparamInvLift_def]
    split_ifs with h
    · rfl
    · exact (h ⟨hmono, hsurj⟩).elim
  have hleft : ∀ t, invNormReparamInvLift q (invNormReparamLift q t) = t := fun t ↦ by
    rw [heq]; exact StrictMono.orderIsoOfSurjective_symm_apply_self _ hmono hsurj t
  have hright : ∀ τ, invNormReparamLift q (invNormReparamInvLift q τ) = τ := fun τ ↦ by
    rw [heq]; exact (StrictMono.orderIsoOfSurjective _ hmono hsurj).apply_symm_apply τ
  refine ⟨hmono, hleft, hright, fun τ ↦ hmono.injective ?_⟩
  rw [hright, hshift_one, hright]

/-- Symmetric smooth parametric inverse function theorem for inverse-norm circle
reparametrizations: for a smooth family $Q : \mathbb{R}^k \times \mathbb{R} \to \mathbb{C}$ of
nonvanishing curves with 1-periodic norm, $(u, \tau) \mapsto \tau_{Q(u, \cdot)}^{-1}(\tau)$ is
jointly $C^\infty$, and so is the forward family $(u, t) \mapsto \tau_{Q(u, \cdot)}(t)$. -/
theorem contDiff_parametric_invNormReparamInv {k : ℕ}
    {Q : EuclideanSpace ℝ (Fin k) × ℝ → ℂ}
    (hQ : ContDiff ℝ ∞ Q) (hne : ∀ u t, Q (u, t) ≠ 0)
    (hper : ∀ u t, ‖Q (u, t + 1)‖ = ‖Q (u, t)‖) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin k) × ℝ ↦
      invNormReparamLift (fun t ↦ Q (p.1, t)) p.2) ∧
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin k) × ℝ ↦
      invNormReparamInvLift (fun t ↦ Q (p.1, t)) p.2) := by
  have hw_cd : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin k) × ℝ ↦ (‖Q p‖)⁻¹) :=
    (hQ.norm ℂ fun p ↦ hne p.1 p.2).inv fun p ↦ norm_ne_zero_iff.mpr (hne p.1 p.2)
  have hw_pos : ∀ u t, 0 < (‖Q (u, t)‖)⁻¹ := fun u t ↦
    inv_pos.mpr (norm_pos_iff.mpr (hne u t))
  refine ⟨contDiff_parametric_cumul_ratio hw_cd hw_pos,
    contDiff_parametric_weight_inv hw_cd hw_pos
      (Ψ := fun u τ ↦ invNormReparamInvLift (fun t ↦ Q (u, t)) τ) ?_ ?_⟩
  · intro u t
    have hQu : ContDiff ℝ ∞ (fun s ↦ Q (u, s)) := hQ.comp (contDiff_const.prodMk contDiff_id)
    exact (invNormReparamInvLift_spec hQu (hper u) (hne u)).2.1 t
  · intro u τ
    have hQu : ContDiff ℝ ∞ (fun s ↦ Q (u, s)) := hQ.comp (contDiff_const.prodMk contDiff_id)
    exact (invNormReparamInvLift_spec hQu (hper u) (hne u)).2.2.1 τ

end Papers.arxiv_2503_09209
