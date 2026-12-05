module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Antonio Bueno, Rafael
   López, "Extension of a problem of Euler in $\mathbb{H}^2$ and in $\mathbb{S}^2$",
   arXiv:2510.00544, https://arxiv.org/abs/2510.00544. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_00544.Hyperbolic.ConstCurvature
public import Papers.arxiv_2510_00544.Variational

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Hyperbolic Stationary Curve Parametrizations and Admissible Domains

Formalizes Section 2.4 of `arXiv:2510.00544v1`: the conserved angular first integral
`hypFirstIntegral`, the reduced first- and second-order radial ODE along unit-speed `α`-stationary
curves in `HypPlane`, non-vanishing of the first integral and density of `{t ∈ I | deriv u t ≠ 0}`
for curves not of constant curvature (via ODE uniqueness), the explicit integral parametrization
and local inverse parametrization `t(u), v(u)`, and the complete trichotomy classifying the
admissible radial domain `hypAdmissibleDomain α c = {u > 0 | c < u ^ α * sinh u}` for `α = -1`,
`α > -1`, and `α < -1`.

## Main declarations

- `hypFirstIntegral`, `hypFirstIntegral_def`, `hypFirstIntegral_const_on`
- `hyp_radial_ode_of_stationary`, `hypFirstIntegral_ne_zero_of_not_constCurvature`,
  `hyp_deriv_u_ne_zero_dense_of_not_constCurvature`
- `hyp_stationary_param_integrals`, `hyp_stationary_param_inverse`
- `hypParamFunc`, `hypParamFunc_def`, `hypAdmissibleDomain`, `hypAdmissibleDomain_def`,
  `mem_hypAdmissibleDomain`, `hypParamFunc_sq_sub_pos_iff`, `hasDerivAt_hypParamFunc`
- `strictMonoOn_hypParamFunc_neg_one`, `tendsto_hypParamFunc_neg_one_zero`,
  `tendsto_hypParamFunc_atTop`, `hypAdmissibleDomain_neg_one_of_le_one`,
  `hypAdmissibleDomain_neg_one_of_gt_one`
- `strictMonoOn_hypParamFunc_of_gt_neg_one`, `tendsto_hypParamFunc_zero_of_gt_neg_one`,
  `hypAdmissibleDomain_of_gt_neg_one`
- `tendsto_hypParamFunc_zero_of_lt_neg_one`, `existsUnique_critPt_hypParamFunc_of_lt_neg_one`,
  `hypAdmissibleDomain_of_lt_neg_one_lt`, `hypAdmissibleDomain_of_lt_neg_one_eq`,
  `hypAdmissibleDomain_of_lt_neg_one_gt`

## Source correspondence

Read against `stationary-curves-s2h2-submission.tex`
(`arXiv:2510.00544v1`):
- Section 2.4, Theorem `t29` (`\eqref{classif-h}`, `\eqref{uvs-h}`): `hypFirstIntegral`,
  `hypFirstIntegral_const_on`, `hypFirstIntegral_ne_zero_of_not_constCurvature`,
  `hyp_deriv_u_ne_zero_dense_of_not_constCurvature`, `hyp_stationary_param_integrals`,
  `hyp_stationary_param_inverse`.
- Section 2.4, admissible domain analysis (Cases 1–3): `hypParamFunc`, `hypAdmissibleDomain`,
  `hypParamFunc_sq_sub_pos_iff`, `strictMonoOn_hypParamFunc_neg_one`,
  `tendsto_hypParamFunc_neg_one_zero`, `tendsto_hypParamFunc_atTop`,
  `hypAdmissibleDomain_neg_one_of_le_one`, `hypAdmissibleDomain_neg_one_of_gt_one`,
  `strictMonoOn_hypParamFunc_of_gt_neg_one`, `tendsto_hypParamFunc_zero_of_gt_neg_one`,
  `hypAdmissibleDomain_of_gt_neg_one`, `tendsto_hypParamFunc_zero_of_lt_neg_one`,
  `existsUnique_critPt_hypParamFunc_of_lt_neg_one`, `hypAdmissibleDomain_of_lt_neg_one_lt`,
  `hypAdmissibleDomain_of_lt_neg_one_eq`, `hypAdmissibleDomain_of_lt_neg_one_gt`.
- Section 2.4, Remark following Case 3 (radial ODE): `hyp_radial_ode_of_stationary`.
-/

@[expose] public section

namespace Papers.arxiv_2510_00544

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Interval

/-! ### First integral, radial ODE, and non-constant-curvature locus -/

/-- Angular first integral `u(t) ^ α * Real.sinh (u t) ^ 2 * deriv v t` along a polar-parametrized
curve in `HypPlane`. -/
noncomputable def hypFirstIntegral (α : ℝ) (u v : ℝ → ℝ) (t : ℝ) : ℝ :=
  u t ^ α * Real.sinh (u t) ^ 2 * deriv v t

/-- Definitional unfolding of `hypFirstIntegral`. -/
theorem hypFirstIntegral_def (α : ℝ) (u v : ℝ → ℝ) (t : ℝ) :
    hypFirstIntegral α u v t = u t ^ α * Real.sinh (u t) ^ 2 * deriv v t := rfl

private lemma polarSpeedSq_eq_one_of_hypSpeed {u v : ℝ → ℝ} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t)
    (hunit : hypSpeed (fun s ↦ hypPsi (u s) (v s)) t = 1) :
    polarSpeedSq Real.sinh (u t) (deriv u t) (deriv v t) = 1 := by
  rw [hypSpeed_hypPsi hu hv] at hunit
  have hsq := congrArg (· ^ 2) hunit
  rw [Real.sq_sqrt (by positivity), one_pow] at hsq
  simpa [polarSpeedSq_def] using hsq

private lemma polarCurvatureBracket_eq_zero_of_hypStationary {α : ℝ} {u v : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hu : ∀ t ∈ I, ContDiffAt ℝ 2 u t) (hv : ∀ t ∈ I, ContDiffAt ℝ 2 v t)
    (hu_pos : ∀ t ∈ I, 0 < u t)
    (hunit : ∀ t ∈ I, hypSpeed (fun s ↦ hypPsi (u s) (v s)) t = 1)
    (hstat : IsHyperbolicStationary α (fun s ↦ hypPsi (u s) (v s)) I) {t : ℝ} (ht : t ∈ I) :
    polarCurvatureBracket α Real.sinh Real.cosh (u t) (deriv u t) (deriv (deriv u) t)
      (deriv v t) (deriv (deriv v) t) = 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hI_open t ht
  set a : ℝ := t - ε / 2
  set b : ℝ := t + ε / 2
  have hab : a < b := by dsimp only [a, b]; linarith
  have hsub : Set.Icc a b ⊆ I := fun s hs ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    dsimp only [a, b] at hs; constructor <;> linarith [hs.1, hs.2]
  have ht_mem : t ∈ Set.Icc a b := ⟨by dsimp only [a]; linarith, by dsimp only [b]; linarith⟩
  have hOn := ((isHyperbolicStationary_def α _ I).mp hstat).2.2.2 a b hab hsub
  have hpol := isHyperbolicStationaryOn_imp_polar hOn (fun s hs ↦ hu s (hsub hs))
    (fun s hs ↦ hv s (hsub hs)) (fun s hs ↦ ⟨hu_pos s (hsub hs), rfl⟩)
  exact (isPolarStationary_iff_polarCurvatureBracket α hab Real.contDiff_sinh Real.hasDerivAt_sinh
    (fun s hs ↦ hu s (hsub hs)) (fun s hs ↦ hv s (hsub hs)) (fun s hs ↦ hu_pos s (hsub hs))
    (fun s hs ↦ Real.sinh_pos_iff.mpr (hu_pos s (hsub hs))) fun s hs ↦ by
      rw [polarSpeedSq_eq_one_of_hypSpeed ((hu s (hsub hs)).differentiableAt (by decide))
        ((hv s (hsub hs)).differentiableAt (by decide)) (hunit s (hsub hs))]
      exact zero_lt_one).mp hpol t ht_mem

/-- Constancy of the angular first integral `hypFirstIntegral α u v` on any convex open interval
`I` along a unit-speed `α`-stationary curve `t ↦ hypPsi (u t) (v t)`. -/
theorem hypFirstIntegral_const_on {α : ℝ} {u v : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hI_open : IsOpen I) (hu : ∀ t ∈ I, ContDiffAt ℝ 2 u t) (hv : ∀ t ∈ I, ContDiffAt ℝ 2 v t)
    (hu_pos : ∀ t ∈ I, 0 < u t)
    (hunit : ∀ t ∈ I, hypSpeed (fun s ↦ hypPsi (u s) (v s)) t = 1)
    (hstat : IsHyperbolicStationary α (fun s ↦ hypPsi (u s) (v s)) I)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    hypFirstIntegral α u v t₁ = hypFirstIntegral α u v t₂ :=
  polarFirstIntegral_const_on α hI (fun t _ ↦ Real.hasDerivAt_sinh (u t)) hu hv hu_pos
    (fun t ht ↦ polarSpeedSq_eq_one_of_hypSpeed ((hu t ht).differentiableAt (by decide))
      ((hv t ht).differentiableAt (by decide)) (hunit t ht))
    (fun t ht ↦ polarCurvatureBracket_eq_zero_of_hypStationary hI_open hu hv hu_pos hunit hstat ht)
    ht₁ ht₂

/-- Reduced angular derivative and first- and second-order radial ODEs along a unit-speed
`α`-stationary curve `t ↦ hypPsi (u t) (v t)` on an open interval `I`, given the first-integral
value `c₀ = hypFirstIntegral α u v t`. -/
theorem hyp_radial_ode_of_stationary {α c₀ : ℝ} {u v : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hu : ∀ t ∈ I, ContDiffAt ℝ 2 u t) (hv : ∀ t ∈ I, ContDiffAt ℝ 2 v t)
    (hu_pos : ∀ t ∈ I, 0 < u t)
    (hunit : ∀ t ∈ I, hypSpeed (fun s ↦ hypPsi (u s) (v s)) t = 1)
    (hstat : IsHyperbolicStationary α (fun s ↦ hypPsi (u s) (v s)) I)
    {t : ℝ} (ht : t ∈ I) (hc₀ : hypFirstIntegral α u v t = c₀) :
    deriv v t = c₀ / (u t ^ α * Real.sinh (u t) ^ 2) ∧
      deriv u t ^ 2 + c₀ ^ 2 / (u t ^ (2 * α) * Real.sinh (u t) ^ 2) = 1 ∧
      deriv (deriv u) t = c₀ ^ 2 / (u t ^ (2 * α + 1) * Real.sinh (u t) ^ 2) *
        (α + u t * Real.coth (u t)) := by
  have hu_t : 0 < u t := hu_pos t ht
  have hsh_pos : 0 < Real.sinh (u t) := Real.sinh_pos_iff.mpr hu_t
  have hden_ne : u t ^ α * Real.sinh (u t) ^ 2 ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos hu_t α).ne' (pow_ne_zero 2 hsh_pos.ne')
  have hdv : deriv v t = c₀ / (u t ^ α * Real.sinh (u t) ^ 2) := by
    rw [eq_div_iff hden_ne, mul_comm]; exact hc₀
  have hspeed_ev : ∀ᶠ s in 𝓝 t, polarSpeedSq Real.sinh (u s) (deriv u s) (deriv v s) = 1 :=
    Filter.eventually_of_mem (hI_open.mem_nhds ht) fun s hs ↦
      polarSpeedSq_eq_one_of_hypSpeed ((hu s hs).differentiableAt (by decide))
        ((hv s hs).differentiableAt (by decide)) (hunit s hs)
  have hode := polar_unitSpeed_ode_of_firstIntegral α c₀ hc₀ (Real.hasDerivAt_sinh (u t))
    (hu t ht) (hv t ht) hu_t hsh_pos.ne' hspeed_ev
    (polarCurvatureBracket_eq_zero_of_hypStationary hI_open hu hv hu_pos hunit hstat ht)
  rw [← Real.coth_def] at hode
  exact ⟨hdv, hode.1, hode.2⟩

/-- Along a unit-speed `α`-stationary curve on a convex open interval `I` that does not have
constant geodesic curvature, the conserved first integral `hypFirstIntegral α u v` never vanishes
on `I`. -/
theorem hypFirstIntegral_ne_zero_of_not_constCurvature {α : ℝ} {u v : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hI_open : IsOpen I)
    (hu : ∀ t ∈ I, ContDiffAt ℝ 2 u t) (hv : ∀ t ∈ I, ContDiffAt ℝ 2 v t)
    (hu_pos : ∀ t ∈ I, 0 < u t)
    (hunit : ∀ t ∈ I, hypSpeed (fun s ↦ hypPsi (u s) (v s)) t = 1)
    (hstat : IsHyperbolicStationary α (fun s ↦ hypPsi (u s) (v s)) I)
    (hnc : ¬ ∃ κ₀ : ℝ, ∀ t ∈ I, hypCurvature (fun s ↦ hypPsi (u s) (v s)) t = κ₀)
    {t : ℝ} (ht : t ∈ I) : hypFirstIntegral α u v t ≠ 0 := by
  intro hzero
  have hdv_zero : ∀ s ∈ I, deriv v s = 0 := fun s hs ↦ by
    have hfi : hypFirstIntegral α u v s = 0 :=
      (hypFirstIntegral_const_on hI hI_open hu hv hu_pos hunit hstat hs ht).trans hzero
    have hden_ne : u s ^ α * Real.sinh (u s) ^ 2 ≠ 0 :=
      mul_ne_zero (Real.rpow_pos_of_pos (hu_pos s hs) α).ne'
        (pow_ne_zero 2 (Real.sinh_pos_iff.mpr (hu_pos s hs)).ne')
    exact (mul_eq_zero.mp hfi).resolve_left hden_ne
  apply hnc
  refine ⟨0, fun s hs ↦ ?_⟩
  have hd2v : deriv (deriv v) s = 0 := by
    have hev : deriv v =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (hI_open.mem_nhds hs) fun r hr ↦ hdv_zero r hr
    rw [hev.deriv_eq, deriv_const]
  rw [hypCurvature_eq_coord_of_contDiffAt (hu s hs) (hv s hs), hdv_zero s hs, hd2v]
  simp

private lemma radialODE_rhs_contDiffAt (α c₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦
      (p.2, c₀ ^ 2 / (p.1 ^ (2 * α + 1) * Real.sinh p.1 ^ 2) *
        (α + Real.mulCoth p.1))) (r, (0 : ℝ)) := by
  have hfst : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ p.1) (r, (0 : ℝ)) := contDiff_fst.contDiffAt
  have hsnd : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ p.2) (r, (0 : ℝ)) := contDiff_snd.contDiffAt
  have hrpow : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ p.1 ^ (2 * α + 1)) (r, (0 : ℝ)) :=
    hfst.rpow_const_of_ne hr.ne'
  have hsinh2 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ Real.sinh p.1 ^ 2) (r, (0 : ℝ)) :=
    (Real.contDiff_sinh.comp contDiff_fst).contDiffAt.pow 2
  have hden_ne : r ^ (2 * α + 1) * Real.sinh r ^ 2 ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos hr _).ne' (pow_ne_zero 2 (Real.sinh_pos_iff.mpr hr).ne')
  have hmulcoth : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ α + Real.mulCoth p.1) (r, (0 : ℝ)) :=
    contDiffAt_const.add ((Real.contDiff_mulCoth (m := 1)).comp contDiff_fst).contDiffAt
  exact hsnd.prodMk ((contDiffAt_const.div (hrpow.mul hsinh2) hden_ne).mul hmulcoth)

/-- Along a unit-speed `α`-stationary curve on a convex open interval `I` that does not have
constant geodesic curvature, the set `{t ∈ I | deriv u t ≠ 0}` is dense in `I`. -/
theorem hyp_deriv_u_ne_zero_dense_of_not_constCurvature {α : ℝ} {u v : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hI_open : IsOpen I)
    (hu : ∀ t ∈ I, ContDiffAt ℝ 2 u t) (hv : ∀ t ∈ I, ContDiffAt ℝ 2 v t)
    (hu_pos : ∀ t ∈ I, 0 < u t)
    (hunit : ∀ t ∈ I, hypSpeed (fun s ↦ hypPsi (u s) (v s)) t = 1)
    (hstat : IsHyperbolicStationary α (fun s ↦ hypPsi (u s) (v s)) I)
    (hnc : ¬ ∃ κ₀ : ℝ, ∀ t ∈ I, hypCurvature (fun s ↦ hypPsi (u s) (v s)) t = κ₀) :
    I ⊆ closure {t ∈ I | deriv u t ≠ 0} := by
  intro t₀ ht₀
  by_contra hnot
  have hopen_c : IsOpen (I ∩ (closure {t ∈ I | deriv u t ≠ 0})ᶜ) :=
    hI_open.inter isClosed_closure.isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen_c t₀ ⟨ht₀, hnot⟩
  have hball_I : Metric.ball t₀ ε ⊆ I := fun t ht ↦ (hball ht).1
  have hdu_ball : ∀ t ∈ Metric.ball t₀ ε, deriv u t = 0 := fun t ht ↦ by
    by_contra hne
    exact (hball ht).2 (subset_closure ⟨hball_I ht, hne⟩)
  set r : ℝ := u t₀
  have hr : 0 < r := hu_pos t₀ ht₀
  have hu_t₀_zero : deriv u t₀ = 0 := hdu_ball t₀ (Metric.mem_ball_self hε)
  have hd2u_t₀ : deriv (deriv u) t₀ = 0 := by
    have hev : deriv u =ᶠ[𝓝 t₀] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds t₀ hε) hdu_ball
    rw [hev.deriv_eq, deriv_const]
  set c₀ : ℝ := hypFirstIntegral α u v t₀
  have hc₀_ne : c₀ ≠ 0 :=
    hypFirstIntegral_ne_zero_of_not_constCurvature hI hI_open hu hv hu_pos hunit hstat hnc ht₀
  have hc₀_all : ∀ t ∈ I, hypFirstIntegral α u v t = c₀ := fun t ht ↦
    hypFirstIntegral_const_on hI hI_open hu hv hu_pos hunit hstat ht ht₀
  have hode_t₀ :=
    hyp_radial_ode_of_stationary hI_open hu hv hu_pos hunit hstat ht₀ (hc₀_all t₀ ht₀)
  have hcrit : α + r * Real.coth r = 0 := by
    have hfac_ne : c₀ ^ 2 / (r ^ (2 * α + 1) * Real.sinh r ^ 2) ≠ 0 :=
      div_ne_zero (pow_ne_zero 2 hc₀_ne)
        (mul_ne_zero (Real.rpow_pos_of_pos hr _).ne' (pow_ne_zero 2 (Real.sinh_pos_iff.mpr hr).ne'))
    have h0 := hode_t₀.2.2
    rw [hd2u_t₀] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left hfac_ne
  let F : ℝ × ℝ → ℝ × ℝ := fun p ↦
    (p.2, c₀ ^ 2 / (p.1 ^ (2 * α + 1) * Real.sinh p.1 ^ 2) * (α + Real.mulCoth p.1))
  have hF_eq : F (r, 0) = (0, 0) := by
    dsimp only [F]; rw [Real.mulCoth_of_ne_zero hr.ne', hcrit, mul_zero]
  obtain ⟨K, s, hs_nhds, hFlip⟩ := (radialODE_rhs_contDiffAt α c₀ hr).exists_lipschitzOnWith
  let f : ℝ → ℝ × ℝ := fun t ↦ (u t, deriv u t)
  have hf_cont : ContinuousOn f I := fun t ht ↦
    ((hu t ht).continuousAt.prodMk
      ((hu t ht).derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).continuousAt).continuousWithinAt
  have hf_deriv : ∀ t ∈ I, HasDerivAt f (F (f t)) t := fun t ht ↦ by
    have hu1 : HasDerivAt u (deriv u t) t := ((hu t ht).differentiableAt (by decide)).hasDerivAt
    have hu2 : HasDerivAt (deriv u) (deriv (deriv u) t) t :=
      (((hu t ht).derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt
        (by decide)).hasDerivAt
    have hode := hyp_radial_ode_of_stationary hI_open hu hv hu_pos hunit hstat ht (hc₀_all t ht)
    have hu2' : HasDerivAt (deriv u) (F (f t)).2 t := by
      dsimp only [F, f]
      rw [Real.mulCoth_of_ne_zero (hu_pos t ht).ne', ← hode.2.2]
      exact hu2
    exact hu1.prodMk hu2'
  let S : Set ℝ := {t ∈ I | f t = (r, 0)}
  let T : Set ℝ := {t ∈ I | f t ≠ (r, 0)}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]; intro t₁ ht₁
    have hmem_s : ∀ᶠ t in 𝓝 t₁, f t ∈ s :=
      ((hf_cont t₁ ht₁.1).continuousAt (hI_open.mem_nhds ht₁.1)).eventually
        (by rw [ht₁.2]; exact hs_nhds)
    have hf_ev : ∀ᶠ t in 𝓝 t₁, HasDerivAt f (F (f t)) t ∧ f t ∈ s :=
      (Filter.eventually_of_mem (hI_open.mem_nhds ht₁.1) hf_deriv).and hmem_s
    have hg_ev : ∀ᶠ t in 𝓝 t₁,
        HasDerivAt (fun _ : ℝ ↦ (r, (0 : ℝ))) (F (r, (0 : ℝ))) t ∧ (r, (0 : ℝ)) ∈ s :=
      Filter.Eventually.of_forall fun t ↦ ⟨by rw [hF_eq]; exact hasDerivAt_const t _,
        mem_of_mem_nhds hs_nhds⟩
    have heq_ev : f =ᶠ[𝓝 t₁] fun _ : ℝ ↦ (r, (0 : ℝ)) :=
      ODE_solution_unique_of_eventually (v := fun _ p ↦ F p) (s := fun _ ↦ s) (K := K)
        (Filter.Eventually.of_forall fun _ ↦ hFlip) hf_ev hg_ev ht₁.2
    exact Filter.mem_of_superset (Filter.inter_mem (hI_open.mem_nhds ht₁.1) heq_ev)
      fun t ⟨htI, hft⟩ ↦ ⟨htI, hft⟩
  have hT_open : IsOpen T := by
    rw [isOpen_iff_mem_nhds]; intro t₁ ht₁
    have hne_ev : ∀ᶠ t in 𝓝 t₁, f t ≠ (r, 0) :=
      ((hf_cont t₁ ht₁.1).continuousAt (hI_open.mem_nhds ht₁.1)).eventually_ne ht₁.2
    exact Filter.mem_of_superset (Filter.inter_mem (hI_open.mem_nhds ht₁.1) hne_ev)
      fun t ⟨htI, hne⟩ ↦ ⟨htI, hne⟩
  have hIS : I ⊆ S := hI.isPreconnected.subset_left_of_subset_union hS_open hT_open
    (Set.disjoint_left.mpr fun t htS htT ↦ htT.2 htS.2)
    (fun t ht ↦ by by_cases h : f t = (r, 0) <;> [exact Or.inl ⟨ht, h⟩; exact Or.inr ⟨ht, h⟩])
    ⟨t₀, ht₀, ht₀, Prod.ext rfl hu_t₀_zero⟩
  have hu_const : ∀ t ∈ I, u t = r := fun t ht ↦ congrArg Prod.fst (hIS ht).2
  set v₁ : ℝ := c₀ / (r ^ α * Real.sinh r ^ 2)
  have hdv_const : ∀ t ∈ I, deriv v t = v₁ := fun t ht ↦ by
    have hode := hyp_radial_ode_of_stationary hI_open hu hv hu_pos hunit hstat ht (hc₀_all t ht)
    rw [hode.1, hu_const t ht]
  apply hnc
  refine ⟨v₁ * Real.cosh r * (v₁ ^ 2 * Real.sinh r ^ 2), fun t ht ↦ ?_⟩
  have hdu_t : deriv u t = 0 := congrArg Prod.snd (hIS ht).2
  have hd2u_t : deriv (deriv u) t = 0 := by
    have hev : deriv u =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (hI_open.mem_nhds ht) fun s hs ↦ congrArg Prod.snd (hIS hs).2
    rw [hev.deriv_eq, deriv_const]
  have hd2v_t : deriv (deriv v) t = 0 := by
    have hev : deriv v =ᶠ[𝓝 t] fun _ ↦ v₁ :=
      Filter.eventually_of_mem (hI_open.mem_nhds ht) hdv_const
    rw [hev.deriv_eq, deriv_const]
  rw [hypCurvature_eq_coord_of_contDiffAt (hu t ht) (hv t ht), hu_const t ht, hdu_t, hd2u_t,
    hdv_const t ht, hd2v_t, hunit t ht]
  ring

/-! ### Explicit integral parametrization and local inverse parametrization -/

private lemma deriv_u_const_sign_on {u : ℝ → ℝ} {J : Set ℝ} (hJ : Convex ℝ J)
    (hcont : ContinuousOn (deriv u) J) (hdu_ne : ∀ t ∈ J, deriv u t ≠ 0) :
    (∀ t ∈ J, 0 < deriv u t) ∨ (∀ t ∈ J, deriv u t < 0) := by
  by_contra h; push Not at h
  obtain ⟨⟨t₁, ht₁, hle⟩, ⟨t₂, ht₂, hge⟩⟩ := h
  have h0_mem : (0 : ℝ) ∈ Set.uIcc (deriv u t₁) (deriv u t₂) := by
    rw [Set.uIcc_of_le (hle.trans hge)]; exact ⟨hle, hge⟩
  obtain ⟨s, hs, hs0⟩ := intermediate_value_uIcc
    (hcont.mono (hJ.ordConnected.uIcc_subset ht₁ ht₂)) h0_mem
  exact hdu_ne s (hJ.ordConnected.uIcc_subset ht₁ ht₂ hs) hs0

private lemma continuousAt_param_integrands {α c s : ℝ} (hs : 0 < s)
    (hrad : 0 < s ^ (2 * α) * Real.sinh s ^ 2 - c ^ 2) :
    ContinuousAt (fun r : ℝ ↦ r ^ α * Real.sinh r /
        Real.sqrt (r ^ (2 * α) * Real.sinh r ^ 2 - c ^ 2)) s ∧
      ContinuousAt (fun r : ℝ ↦ c /
        (Real.sinh r * Real.sqrt (r ^ (2 * α) * Real.sinh r ^ 2 - c ^ 2))) s := by
  have hrα := Real.continuousAt_rpow_const s α (Or.inl hs.ne')
  have hr2α := Real.continuousAt_rpow_const s (2 * α) (Or.inl hs.ne')
  have hsh := Real.continuous_sinh.continuousAt (x := s)
  have hsqrt := ((hr2α.mul (hsh.pow 2)).sub (continuousAt_const (y := c ^ 2))).sqrt
  have hsqrt_ne : Real.sqrt (s ^ (2 * α) * Real.sinh s ^ 2 - c ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr hrad).ne'
  exact ⟨(hrα.mul hsh).div hsqrt hsqrt_ne,
    continuousAt_const.div (hsh.mul hsqrt) (mul_ne_zero (Real.sinh_pos_iff.mpr hs).ne' hsqrt_ne)⟩

/-- Integral parametrization of non-constant-curvature unit-speed `α`-stationary curves in
`HypPlane`: there exist `c > 0` and a sign `σv ∈ {1, -1}` fixing `hypFirstIntegral α u v = σv * c`
on `I` such that on every convex subinterval `J ⊆ I` where `deriv u ≠ 0`, a sign `σu ∈ {1, -1}`
yields the explicit formulas for `deriv u`, `deriv v`, and the integral equations for `t` and `v`
in terms of `u`. -/
theorem hyp_stationary_param_integrals {α : ℝ} {u v : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hI_open : IsOpen I)
    (hu : ∀ t ∈ I, ContDiffAt ℝ 2 u t) (hv : ∀ t ∈ I, ContDiffAt ℝ 2 v t)
    (hu_pos : ∀ t ∈ I, 0 < u t)
    (hunit : ∀ t ∈ I, hypSpeed (fun s ↦ hypPsi (u s) (v s)) t = 1)
    (hstat : IsHyperbolicStationary α (fun s ↦ hypPsi (u s) (v s)) I)
    (hnc : ¬ ∃ κ₀ : ℝ, ∀ t ∈ I, hypCurvature (fun s ↦ hypPsi (u s) (v s)) t = κ₀) :
    ∃ c σv : ℝ, 0 < c ∧ (σv = 1 ∨ σv = -1) ∧
      (∀ t ∈ I, hypFirstIntegral α u v t = σv * c) ∧
      ∀ J : Set ℝ, Convex ℝ J → J ⊆ I → (∀ t ∈ J, deriv u t ≠ 0) →
        ∃ σu : ℝ, (σu = 1 ∨ σu = -1) ∧
          (∀ t ∈ J, 0 < u t ^ (2 * α) * Real.sinh (u t) ^ 2 - c ^ 2 ∧
            deriv u t = σu * Real.sqrt (u t ^ (2 * α) * Real.sinh (u t) ^ 2 - c ^ 2) /
              (u t ^ α * Real.sinh (u t)) ∧
            deriv v t = σv * c / (u t ^ α * Real.sinh (u t) ^ 2)) ∧
          (∀ t₁ ∈ J, ∀ t₂ ∈ J,
            t₂ - t₁ = σu * ∫ s in u t₁..u t₂,
              s ^ α * Real.sinh s / Real.sqrt (s ^ (2 * α) * Real.sinh s ^ 2 - c ^ 2) ∧
            v t₂ - v t₁ = (σu * σv) * ∫ s in u t₁..u t₂,
              c / (Real.sinh s * Real.sqrt (s ^ (2 * α) * Real.sinh s ^ 2 - c ^ 2))) := by
  obtain ⟨t₀, ht₀⟩ : I.Nonempty := by by_contra h; exact hnc ⟨0, fun t ht ↦ absurd ⟨t, ht⟩ h⟩
  set c₀ : ℝ := hypFirstIntegral α u v t₀
  have hc₀_ne : c₀ ≠ 0 :=
    hypFirstIntegral_ne_zero_of_not_constCurvature hI hI_open hu hv hu_pos hunit hstat hnc ht₀
  set c : ℝ := |c₀|
  have hc_pos : 0 < c := abs_pos.mpr hc₀_ne
  obtain ⟨σv, hσv, hc₀_eq⟩ : ∃ σv : ℝ, (σv = 1 ∨ σv = -1) ∧ c₀ = σv * c := by
    rcases lt_or_gt_of_ne hc₀_ne with hneg | hpos
    · exact ⟨-1, Or.inr rfl, by rw [show c = -c₀ from abs_of_neg hneg]; ring⟩
    · exact ⟨1, Or.inl rfl, by rw [show c = c₀ from abs_of_pos hpos, one_mul]⟩
  have hσv_sq : σv ^ 2 = 1 := by rcases hσv with h | h <;> simp [h]
  have hfi : ∀ t ∈ I, hypFirstIntegral α u v t = σv * c := fun t ht ↦
    (hypFirstIntegral_const_on hI hI_open hu hv hu_pos hunit hstat ht ht₀).trans hc₀_eq
  refine ⟨c, σv, hc_pos, hσv, hfi, fun J hJ hJI hdu_ne ↦ ?_⟩
  have hdu_cont : ContinuousOn (deriv u) J := fun t ht ↦
    ((hu t (hJI ht)).derivWithin
      (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).continuousAt.continuousWithinAt
  obtain ⟨σu, hσu, hdu_abs⟩ : ∃ σu : ℝ, (σu = 1 ∨ σu = -1) ∧
      ∀ t ∈ J, deriv u t = σu * |deriv u t| := by
    rcases deriv_u_const_sign_on hJ hdu_cont hdu_ne with hpos | hneg
    · exact ⟨1, Or.inl rfl, fun t ht ↦ by rw [one_mul, abs_of_pos (hpos t ht)]⟩
    · exact ⟨-1, Or.inr rfl, fun t ht ↦ by rw [abs_of_neg (hneg t ht)]; ring⟩
  have hpt : ∀ t ∈ J, 0 < u t ^ (2 * α) * Real.sinh (u t) ^ 2 - c ^ 2 ∧
      deriv u t = σu * Real.sqrt (u t ^ (2 * α) * Real.sinh (u t) ^ 2 - c ^ 2) /
        (u t ^ α * Real.sinh (u t)) ∧
      deriv v t = σv * c / (u t ^ α * Real.sinh (u t) ^ 2) := fun t ht ↦ by
    have htI : t ∈ I := hJI ht
    have hu_t : 0 < u t := hu_pos t htI
    have hD_pos : 0 < u t ^ α * Real.sinh (u t) :=
      mul_pos (Real.rpow_pos_of_pos hu_t α) (Real.sinh_pos_iff.mpr hu_t)
    have hD_sq : (u t ^ α * Real.sinh (u t)) ^ 2 = u t ^ (2 * α) * Real.sinh (u t) ^ 2 := by
      rw [mul_pow, ← Real.rpow_two, ← Real.rpow_mul hu_t.le, mul_comm α 2]
    have hode := hyp_radial_ode_of_stationary hI_open hu hv hu_pos hunit hstat htI (hfi t htI)
    have hsq_eq : deriv u t ^ 2 * (u t ^ α * Real.sinh (u t)) ^ 2 =
        u t ^ (2 * α) * Real.sinh (u t) ^ 2 - c ^ 2 := by
      have h1 := hode.2.1; rw [mul_pow, hσv_sq, one_mul, ← hD_sq] at h1
      have h2 := congrArg (· * (u t ^ α * Real.sinh (u t)) ^ 2) h1
      rw [add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hD_pos.ne'), one_mul] at h2; linarith [hD_sq]
    have hrad : 0 < u t ^ (2 * α) * Real.sinh (u t) ^ 2 - c ^ 2 := by
      rw [← hsq_eq]; exact mul_pos (sq_pos_of_ne_zero (hdu_ne t ht)) (sq_pos_of_pos hD_pos)
    have hsqrt : Real.sqrt (u t ^ (2 * α) * Real.sinh (u t) ^ 2 - c ^ 2) =
        |deriv u t| * (u t ^ α * Real.sinh (u t)) := by
      rw [← hsq_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_sq hD_pos.le]
    refine ⟨hrad, ?_, hode.1⟩
    rw [hsqrt]
    conv_lhs => rw [hdu_abs t ht]
    field_simp [hD_pos.ne']
  refine ⟨σu, hσu, hpt, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  have hsubJ : Set.uIcc t₁ t₂ ⊆ J := hJ.ordConnected.uIcc_subset ht₁ ht₂
  have hu_deriv : ∀ t ∈ Set.uIcc t₁ t₂, HasDerivAt u (deriv u t) t := fun t ht ↦
    ((hu t (hJI (hsubJ ht))).differentiableAt (by decide)).hasDerivAt
  let g₁ : ℝ → ℝ := fun s ↦
    s ^ α * Real.sinh s / Real.sqrt (s ^ (2 * α) * Real.sinh s ^ 2 - c ^ 2)
  let g₂ : ℝ → ℝ := fun s ↦
    c / (Real.sinh s * Real.sqrt (s ^ (2 * α) * Real.sinh s ^ 2 - c ^ 2))
  have hcov₁ := intervalIntegral.integral_comp_mul_deriv' hu_deriv (hdu_cont.mono hsubJ)
    (g := g₁) fun s ⟨t, ht, hs⟩ ↦ hs ▸ (continuousAt_param_integrands
      (hu_pos t (hJI (hsubJ ht))) (hpt t (hsubJ ht)).1).1.continuousWithinAt
  have hcov₂ := intervalIntegral.integral_comp_mul_deriv' hu_deriv (hdu_cont.mono hsubJ)
    (g := g₂) fun s ⟨t, ht, hs⟩ ↦ hs ▸ (continuousAt_param_integrands
      (hu_pos t (hJI (hsubJ ht))) (hpt t (hsubJ ht)).1).2.continuousWithinAt
  have halg : ∀ t ∈ Set.uIcc t₁ t₂, σu * ((g₁ ∘ u) t * deriv u t) = 1 ∧
      (σu * σv) * ((g₂ ∘ u) t * deriv u t) = deriv v t := fun t ht ↦ by
    obtain ⟨hrad, hdu_eq, hdv_eq⟩ := hpt t (hsubJ ht)
    have hu_t : 0 < u t := hu_pos t (hJI (hsubJ ht))
    have hsh_ne : Real.sinh (u t) ≠ 0 := (Real.sinh_pos_iff.mpr hu_t).ne'
    have huα_ne : u t ^ α ≠ 0 := (Real.rpow_pos_of_pos hu_t α).ne'
    set R : ℝ := Real.sqrt (u t ^ (2 * α) * Real.sinh (u t) ^ 2 - c ^ 2)
    have hR_ne : R ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
    simp only [Function.comp_apply, g₁, g₂, hdu_eq, hdv_eq]
    constructor
    · change σu * (u t ^ α * Real.sinh (u t) / R * (σu * R / (u t ^ α * Real.sinh (u t)))) = 1
      rcases hσu with rfl | rfl <;> field_simp [hsh_ne, huα_ne, hR_ne]
    · change σu * σv * (c / (Real.sinh (u t) * R) * (σu * R / (u t ^ α * Real.sinh (u t)))) =
        σv * c / (u t ^ α * Real.sinh (u t) ^ 2)
      rcases hσu with rfl | rfl <;> field_simp [hsh_ne, huα_ne, hR_ne]
  constructor
  · rw [← hcov₁, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_congr fun t ht ↦ (halg t ht).1, intervalIntegral.integral_const,
      smul_eq_mul, mul_one]
  · rw [← hcov₂, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_congr fun t ht ↦ (halg t ht).2]
    have hv_deriv : ∀ t ∈ Set.uIcc t₁ t₂, HasDerivAt v (deriv v t) t := fun t ht ↦
      ((hv t (hJI (hsubJ ht))).differentiableAt (by decide)).hasDerivAt
    have hdv_cont : ContinuousOn (deriv v) (Set.uIcc t₁ t₂) := fun t ht ↦
      ((hv t (hJI (hsubJ ht))).derivWithin
        (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).continuousAt.continuousWithinAt
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hv_deriv
      hdv_cont.intervalIntegrable).symm

private lemma open_image_and_continuousAt_inv_of_strictMonoOn {f : ℝ → ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hf_cont : ContinuousOn f J) (hf_mono : StrictMonoOn f J) :
    ∃ g : ℝ → ℝ, IsOpen (f '' J) ∧ (∀ t ∈ J, g (f t) = t) ∧
      (∀ s ∈ f '' J, f (g s) = s ∧ g s ∈ J) ∧ ∀ s ∈ f '' J, ContinuousAt g s := by
  classical
  let g : ℝ → ℝ := fun s ↦ if h : s ∈ f '' J then h.choose else 0
  have hg_right : ∀ s ∈ f '' J, f (g s) = s ∧ g s ∈ J := fun s hs ↦ by
    dsimp only [g]; rw [dite_eq_left hs]; exact ⟨hs.choose_spec.2, hs.choose_spec.1⟩
  have hg_left : ∀ t ∈ J, g (f t) = t := fun t ht ↦ by
    have hmem : f t ∈ f '' J := ⟨t, ht, rfl⟩
    exact hf_mono.injOn (hg_right (f t) hmem).2 ht (hg_right (f t) hmem).1
  have hlocal : ∀ s ∈ f '' J, ∀ ε > 0,
      ∃ a b : ℝ, a < s ∧ s < b ∧ Set.Ioo a b ⊆ f '' J ∧
        ∀ s' ∈ Set.Ioo a b, g s' ∈ Metric.ball (g s) ε := fun s hs ε hε ↦ by
    set t : ℝ := g s
    have htJ : t ∈ J := (hg_right s hs).2
    have hft : f t = s := (hg_right s hs).1
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hJ_open t htJ
    set δ : ℝ := min (r / 2) (ε / 2)
    have hδ : 0 < δ := lt_min (half_pos hr) (half_pos hε)
    have hsub : Set.Icc (t - δ) (t + δ) ⊆ J := fun x hx ↦ hball <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      have hδr : δ ≤ r / 2 := min_le_left _ _
      constructor <;> linarith [hx.1, hx.2]
    have hlt_l : f (t - δ) < s := hft ▸ hf_mono (hsub ⟨le_rfl, by linarith⟩) htJ (by linarith)
    have hlt_r : s < f (t + δ) := hft ▸ hf_mono htJ (hsub ⟨by linarith, le_rfl⟩) (by linarith)
    have himg : Set.Ioo (f (t - δ)) (f (t + δ)) ⊆ f '' J := fun s' hs' ↦ by
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc (by linarith : t - δ ≤ t + δ)
        (hf_cont.mono hsub) ⟨hs'.1.le, hs'.2.le⟩
      exact ⟨x, hsub hx, hfx⟩
    refine ⟨f (t - δ), f (t + δ), hlt_l, hlt_r, himg, fun s' hs' ↦ ?_⟩
    have hgs'_mem : g s' ∈ J := (hg_right s' (himg hs')).2
    have hfgs' : f (g s') = s' := (hg_right s' (himg hs')).1
    have h1 : t - δ < g s' := (hf_mono.lt_iff_lt (hsub ⟨le_rfl, by linarith⟩) hgs'_mem).mp
      (hfgs'.symm ▸ hs'.1)
    have h2 : g s' < t + δ := (hf_mono.lt_iff_lt hgs'_mem (hsub ⟨by linarith, le_rfl⟩)).mp
      (hfgs'.symm ▸ hs'.2)
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    have hδε : δ ≤ ε / 2 := min_le_right _ _
    constructor <;> linarith
  refine ⟨g, ?_, hg_left, hg_right, ?_⟩
  · rw [isOpen_iff_mem_nhds]; intro s hs
    obtain ⟨a, b, ha, hb, himg, -⟩ := hlocal s hs 1 zero_lt_one
    exact Filter.mem_of_superset (Ioo_mem_nhds ha hb) himg
  · intro s hs
    rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨a, b, ha, hb, -, hmaps⟩ := hlocal s hs ε hε
    obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.mp (Ioo_mem_nhds ha hb)
    exact ⟨ρ, hρ, fun s' hs' ↦ hmaps s' (hρ_sub hs')⟩

/-- Local inverse parametrization `t(u), v(u)` on any open convex subinterval `J ⊆ I` where
`deriv u ≠ 0`: `u` is strictly monotone (or strictly antitone) onto the open interval `u '' J`
and admits a differentiable inverse `tOfU` satisfying the exact derivative and integral formulas
for `t(u)` and `v(u) = (v ∘ tOfU)(u)`. -/
theorem hyp_stationary_param_inverse {α : ℝ} {u v : ℝ → ℝ} {I J : Set ℝ}
    (hI : Convex ℝ I) (hI_open : IsOpen I)
    (hu : ∀ t ∈ I, ContDiffAt ℝ 2 u t) (hv : ∀ t ∈ I, ContDiffAt ℝ 2 v t)
    (hu_pos : ∀ t ∈ I, 0 < u t)
    (hunit : ∀ t ∈ I, hypSpeed (fun s ↦ hypPsi (u s) (v s)) t = 1)
    (hstat : IsHyperbolicStationary α (fun s ↦ hypPsi (u s) (v s)) I)
    (hnc : ¬ ∃ κ₀ : ℝ, ∀ t ∈ I, hypCurvature (fun s ↦ hypPsi (u s) (v s)) t = κ₀)
    (hJ : Convex ℝ J) (hJ_open : IsOpen J) (hJI : J ⊆ I)
    (hdu_ne : ∀ t ∈ J, deriv u t ≠ 0) :
    ∃ (c σv σu : ℝ) (tOfU : ℝ → ℝ), 0 < c ∧ (σv = 1 ∨ σv = -1) ∧ (σu = 1 ∨ σu = -1) ∧
      (∀ t ∈ I, hypFirstIntegral α u v t = σv * c) ∧
      ((σu = 1 ∧ StrictMonoOn u J) ∨ (σu = -1 ∧ StrictAntiOn u J)) ∧
      IsOpen (u '' J) ∧
      (∀ t ∈ J, tOfU (u t) = t ∧ (v ∘ tOfU) (u t) = v t) ∧
      (∀ s ∈ u '' J, u (tOfU s) = s ∧ tOfU s ∈ J) ∧
      (∀ s ∈ u '' J, 0 < s ^ (2 * α) * Real.sinh s ^ 2 - c ^ 2) ∧
      (∀ s ∈ u '' J, HasDerivAt tOfU
        (σu * (s ^ α * Real.sinh s / Real.sqrt (s ^ (2 * α) * Real.sinh s ^ 2 - c ^ 2))) s) ∧
      (∀ s ∈ u '' J, HasDerivAt (v ∘ tOfU)
        ((σu * σv) * (c / (Real.sinh s * Real.sqrt (s ^ (2 * α) * Real.sinh s ^ 2 - c ^ 2)))) s) ∧
      (∀ u₁ ∈ u '' J, ∀ u₂ ∈ u '' J,
        tOfU u₂ - tOfU u₁ = σu * ∫ s in u₁..u₂,
          s ^ α * Real.sinh s / Real.sqrt (s ^ (2 * α) * Real.sinh s ^ 2 - c ^ 2) ∧
        (v ∘ tOfU) u₂ - (v ∘ tOfU) u₁ = (σu * σv) * ∫ s in u₁..u₂,
          c / (Real.sinh s * Real.sqrt (s ^ (2 * α) * Real.sinh s ^ 2 - c ^ 2))) := by
  obtain ⟨c, σv, hc_pos, hσv, hfi, hparam⟩ :=
    hyp_stationary_param_integrals hI hI_open hu hv hu_pos hunit hstat hnc
  obtain ⟨σu, hσu, hpt, hint⟩ := hparam J hJ hJI hdu_ne
  have hu_cont : ContinuousOn u J := fun t ht ↦ (hu t (hJI ht)).continuousAt.continuousWithinAt
  have hmono_or : (σu = 1 ∧ StrictMonoOn u J) ∨ (σu = -1 ∧ StrictAntiOn u J) := by
    rcases hσu with rfl | rfl
    · left; refine ⟨rfl, strictMonoOn_of_deriv_pos hJ hu_cont fun t ht ↦ ?_⟩
      have htJ : t ∈ J := interior_subset ht
      obtain ⟨hrad, hdu_eq, -⟩ := hpt t htJ
      rw [hdu_eq, one_mul]
      exact div_pos (Real.sqrt_pos.mpr hrad)
        (mul_pos (Real.rpow_pos_of_pos (hu_pos t (hJI htJ)) α)
          (Real.sinh_pos_iff.mpr (hu_pos t (hJI htJ))))
    · right; refine ⟨rfl, strictAntiOn_of_deriv_neg hJ hu_cont fun t ht ↦ ?_⟩
      have htJ : t ∈ J := interior_subset ht
      obtain ⟨hrad, hdu_eq, -⟩ := hpt t htJ
      rw [hdu_eq, neg_one_mul, neg_div]
      exact neg_lt_zero.mpr <| div_pos (Real.sqrt_pos.mpr hrad)
        (mul_pos (Real.rpow_pos_of_pos (hu_pos t (hJI htJ)) α)
          (Real.sinh_pos_iff.mpr (hu_pos t (hJI htJ))))
  have hinv_data : ∃ tOfU : ℝ → ℝ, IsOpen (u '' J) ∧ (∀ t ∈ J, tOfU (u t) = t) ∧
      (∀ s ∈ u '' J, u (tOfU s) = s ∧ tOfU s ∈ J) ∧ ∀ s ∈ u '' J, ContinuousAt tOfU s := by
    rcases hmono_or with ⟨-, hmono⟩ | ⟨-, hanti⟩
    · exact open_image_and_continuousAt_inv_of_strictMonoOn hJ_open hu_cont hmono
    · obtain ⟨g', hopen', hleft', hright', hcont'⟩ :=
        open_image_and_continuousAt_inv_of_strictMonoOn hJ_open hu_cont.neg
          (fun a ha b hb hab ↦ neg_lt_neg (hanti ha hb hab))
      have himg_eq : u '' J = Neg.neg ⁻¹' ((fun t ↦ -u t) '' J) := by
        ext s; simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, ht, by linarith⟩, fun ⟨t, ht, h⟩ ↦ ⟨t, ht, by linarith⟩⟩
      refine ⟨fun s ↦ g' (-s), himg_eq ▸ hopen'.preimage continuous_neg,
        fun t ht ↦ hleft' t ht, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
      · have hs' : -s ∈ (fun t ↦ -u t) '' J := by rwa [himg_eq] at hs
        have h1 : -u (g' (-s)) = -s := (hright' (-s) hs').1
        exact ⟨by linarith, (hright' (-s) hs').2⟩
      · have hs' : -s ∈ (fun t ↦ -u t) '' J := by rwa [himg_eq] at hs
        exact (hcont' (-s) hs').comp continuous_neg.continuousAt
  obtain ⟨tOfU, hopen_uJ, hleft, hright, hcont_inv⟩ := hinv_data
  have htOfU_deriv : ∀ s ∈ u '' J, HasDerivAt tOfU
      (σu * (s ^ α * Real.sinh s / Real.sqrt (s ^ (2 * α) * Real.sinh s ^ 2 - c ^ 2))) s := by
    intro s hs
    obtain ⟨hust, htJ⟩ := hright s hs
    have hdu_has : HasDerivAt u (deriv u (tOfU s)) (tOfU s) :=
      ((hu (tOfU s) (hJI htJ)).differentiableAt (by decide)).hasDerivAt
    have hinv_d : HasDerivAt tOfU (deriv u (tOfU s))⁻¹ s :=
      hdu_has.of_local_left_inverse (hcont_inv s hs) (hdu_ne (tOfU s) htJ)
        (Filter.eventually_of_mem (hopen_uJ.mem_nhds hs) fun y hy ↦ (hright y hy).1)
    convert hinv_d using 1
    obtain ⟨hrad, hdu_eq, -⟩ := hpt (tOfU s) htJ
    rw [hust] at hdu_eq hrad
    set R : ℝ := Real.sqrt (s ^ (2 * α) * Real.sinh s ^ 2 - c ^ 2)
    have hR_ne : R ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
    rw [hdu_eq, inv_div]
    rcases hσu with rfl | rfl <;> field_simp [hR_ne]
  refine ⟨c, σv, σu, tOfU, hc_pos, hσv, hσu, hfi, hmono_or, hopen_uJ,
    fun t ht ↦ ⟨hleft t ht, by simp [hleft t ht]⟩, hright,
    fun s hs ↦ by obtain ⟨hust, htJ⟩ := hright s hs; simpa [hust] using (hpt (tOfU s) htJ).1,
    htOfU_deriv, fun s hs ↦ ?_, fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
  · obtain ⟨hust, htJ⟩ := hright s hs
    have hv_d : HasDerivAt v (deriv v (tOfU s)) (tOfU s) :=
      ((hv (tOfU s) (hJI htJ)).differentiableAt (by decide)).hasDerivAt
    convert hv_d.comp s (htOfU_deriv s hs) using 1
    obtain ⟨hrad, -, hdv_eq⟩ := hpt (tOfU s) htJ
    have hs_pos : 0 < s := hust ▸ hu_pos (tOfU s) (hJI htJ)
    have hsα_ne : s ^ α ≠ 0 := (Real.rpow_pos_of_pos hs_pos α).ne'
    have hsh_ne : Real.sinh s ≠ 0 := (Real.sinh_pos_iff.mpr hs_pos).ne'
    set R : ℝ := Real.sqrt (s ^ (2 * α) * Real.sinh s ^ 2 - c ^ 2)
    have hR_ne : R ≠ 0 := (Real.sqrt_pos.mpr (hust ▸ hrad)).ne'
    rw [hust] at hdv_eq
    rw [hdv_eq]; field_simp [hsα_ne, hsh_ne, hR_ne]
  · obtain ⟨hu₁_eq, ht₁J⟩ := hright u₁ hu₁
    obtain ⟨hu₂_eq, ht₂J⟩ := hright u₂ hu₂
    simpa only [Function.comp_apply, hu₁_eq, hu₂_eq] using hint (tOfU u₁) ht₁J (tOfU u₂) ht₂J

/-! ### Admissible radial domain classification for `u ^ α * sinh u > c` -/

/-- The radial admissibility function `f(u) = u ^ α * Real.sinh u` for hyperbolic stationary
curves. -/
noncomputable def hypParamFunc (α u : ℝ) : ℝ := u ^ α * Real.sinh u

/-- Definitional unfolding of `hypParamFunc`. -/
theorem hypParamFunc_def (α u : ℝ) : hypParamFunc α u = u ^ α * Real.sinh u := rfl

/-- Admissible radial domain `{u > 0 | c < hypParamFunc α u}` where the hyperbolic parametrization
radicand `u ^ (2 * α) * Real.sinh u ^ 2 - c ^ 2` is strictly positive. -/
def hypAdmissibleDomain (α c : ℝ) : Set ℝ := {u : ℝ | 0 < u ∧ c < hypParamFunc α u}

/-- Definitional unfolding of `hypAdmissibleDomain`. -/
theorem hypAdmissibleDomain_def (α c : ℝ) :
    hypAdmissibleDomain α c = {u : ℝ | 0 < u ∧ c < hypParamFunc α u} := rfl

/-- Membership characterization of `hypAdmissibleDomain`. -/
@[simp]
theorem mem_hypAdmissibleDomain {α c u : ℝ} :
    u ∈ hypAdmissibleDomain α c ↔ 0 < u ∧ c < hypParamFunc α u := Iff.rfl

/-- For `u > 0` and `c > 0`, positivity of the parametrization radicand
`u ^ (2 * α) * Real.sinh u ^ 2 - c ^ 2` is equivalent to `u ∈ hypAdmissibleDomain α c`. -/
theorem hypParamFunc_sq_sub_pos_iff {α c u : ℝ} (hu : 0 < u) (hc : 0 < c) :
    0 < u ^ (2 * α) * Real.sinh u ^ 2 - c ^ 2 ↔ u ∈ hypAdmissibleDomain α c := by
  have hsq : u ^ (2 * α) * Real.sinh u ^ 2 = hypParamFunc α u ^ 2 := by
    rw [hypParamFunc_def, mul_pow,
      (by rw [mul_comm, Real.rpow_mul hu.le, Real.rpow_two] : u ^ (2 * α) = (u ^ α) ^ 2)]
  have hf_pos : 0 < hypParamFunc α u :=
    mul_pos (Real.rpow_pos_of_pos hu α) (Real.sinh_pos_iff.mpr hu)
  rw [hsq, mem_hypAdmissibleDomain, and_iff_right hu]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- Derivative of `hypParamFunc α` at every `u > 0`. -/
theorem hasDerivAt_hypParamFunc (α : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (hypParamFunc α) (u ^ (α - 1) * (α * Real.sinh u + u * Real.cosh u)) u := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ α) (α * u ^ (α - 1)) u := by
    simpa using (hasDerivAt_id' u).rpow_const (p := α) (Or.inl hu.ne')
  have hmul : HasDerivAt (fun s : ℝ ↦ s ^ α * Real.sinh s)
      ((α * u ^ (α - 1)) * Real.sinh u + u ^ α * Real.cosh u) u :=
    h1.fun_mul (Real.hasDerivAt_sinh u)
  change HasDerivAt (fun s : ℝ ↦ s ^ α * Real.sinh s) _ u
  convert hmul using 1
  rw [Real.rpow_sub_one hu.ne' α]; field_simp [hu.ne']

private lemma continuousOn_hypParamFunc_Ioi (α : ℝ) :
    ContinuousOn (hypParamFunc α) (Set.Ioi 0) := fun _ hu ↦
  (hasDerivAt_hypParamFunc α hu).continuousAt.continuousWithinAt

private lemma strictMonoOn_hypParamFunc_of_neg_one_le {α : ℝ} (hα : -1 ≤ α) :
    StrictMonoOn (hypParamFunc α) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (continuousOn_hypParamFunc_Ioi α) fun u hu ↦ ?_
  rw [interior_Ioi] at hu
  rw [(hasDerivAt_hypParamFunc α hu).deriv]
  have hmc : 1 < u * Real.coth u := by
    simpa [Real.mulCoth_of_ne_zero hu.ne'] using Real.one_lt_mulCoth_of_ne_zero hu.ne'
  have hsh : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
  have hterm : 0 < α * Real.sinh u + u * Real.cosh u := by
    rw [Real.coth_def, mul_div_assoc', lt_div_iff₀ hsh] at hmc
    nlinarith
  exact mul_pos (Real.rpow_pos_of_pos hu (α - 1)) hterm

/-- For every `α : ℝ`, `hypParamFunc α u = u ^ α * Real.sinh u` diverges to `+∞` as `u → +∞`. -/
theorem tendsto_hypParamFunc_atTop (α : ℝ) : Tendsto (hypParamFunc α) atTop atTop := by
  set n : ℕ := ⌈max 0 (-α)⌉₊
  have hn : -α ≤ (n : ℝ) := (le_max_right 0 (-α)).trans (Nat.le_ceil _)
  have hlin : Tendsto (fun u : ℝ ↦ u / (4 * ((n + 1).factorial : ℝ))) atTop atTop :=
    tendsto_id.atTop_div_const (by positivity)
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
  have hu_pos : 0 < u := zero_lt_one.trans_le hu
  have hexp1 : (2 : ℝ) ≤ Real.exp u := by
    calc (2 : ℝ) = 1 + 1 := by norm_num
      _ ≤ Real.exp 1 := Real.add_one_le_exp 1
      _ ≤ Real.exp u := Real.exp_le_exp.mpr hu
  have hsinh_lb : Real.exp u / 4 ≤ Real.sinh u := by
    have hinv : Real.exp (-u) ≤ 1 := by
      rw [Real.exp_neg]; exact inv_le_one_of_one_le₀ (by linarith)
    rw [Real.sinh_eq]; linarith
  have hpow_le : u ^ (n + 1) / ((n + 1).factorial : ℝ) ≤ Real.exp u :=
    Real.pow_div_factorial_le_exp u hu_pos.le (n + 1)
  have hrpow_le : (u ^ n)⁻¹ ≤ u ^ α := by
    rw [← Real.rpow_natCast u n, ← Real.rpow_neg hu_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le hu (by linarith)
  have hfrac : u / (4 * ((n + 1).factorial : ℝ)) =
      (u ^ n)⁻¹ * (u ^ (n + 1) / ((n + 1).factorial : ℝ) / 4) := by
    rw [pow_succ]; field_simp [pow_ne_zero n hu_pos.ne']
  rw [hypParamFunc_def, hfrac]
  exact mul_le_mul hrpow_le (by linarith) (by positivity) (Real.rpow_pos_of_pos hu_pos α).le

/-- Limit at `0+` for `α = -1`: `u ^ (-1) * Real.sinh u → 1` as `u → 0+`. -/
theorem tendsto_hypParamFunc_neg_one_zero : Tendsto (hypParamFunc (-1)) (𝓝[>] 0) (𝓝 1) := by
  have hslope : Tendsto (slope Real.sinh 0) (𝓝[≠] 0) (𝓝 1) := by
    simpa [Real.cosh_zero] using hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_sinh 0)
  have hgt : Tendsto (slope Real.sinh 0) (𝓝[>] 0) (𝓝 1) :=
    hslope.mono_left (nhdsWithin_mono 0 fun x hx ↦ ne_of_gt hx)
  refine hgt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  simp only [Set.mem_Ioi] at hu
  rw [slope_def_field, hypParamFunc_def, Real.rpow_neg_one, sub_zero, Real.sinh_zero, sub_zero,
    div_eq_inv_mul]

/-- For `α = -1`, `hypParamFunc (-1)` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_hypParamFunc_neg_one : StrictMonoOn (hypParamFunc (-1)) (Set.Ioi 0) :=
  strictMonoOn_hypParamFunc_of_neg_one_le le_rfl

/-- Case `α = -1`, `c ≤ 1`: the admissible radial domain is all of `(0, ∞)`. -/
theorem hypAdmissibleDomain_neg_one_of_le_one {c : ℝ} (hc : c ≤ 1) :
    hypAdmissibleDomain (-1) c = Set.Ioi 0 := by
  ext u; simp only [mem_hypAdmissibleDomain, Set.mem_Ioi, and_iff_left_iff_imp]; intro hu
  have hg : StrictMonoOn (fun t : ℝ ↦ Real.sinh t - t) (Set.Icc 0 u) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 u) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Icc] at ht; rw [((Real.hasDerivAt_sinh t).fun_sub (hasDerivAt_id' t)).deriv]
    nlinarith [Real.cosh_sq_sub_sinh_sq t, Real.cosh_pos t,
      sq_pos_of_pos (Real.sinh_pos_iff.mpr ht.1)]
  have hlt : u < Real.sinh u := by
    have := hg (Set.left_mem_Icc.mpr hu.le) (Set.right_mem_Icc.mpr hu.le) hu
    simp only [Real.sinh_zero, sub_zero] at this; linarith
  exact hc.trans_lt (by rw [hypParamFunc_def, Real.rpow_neg_one, ← div_eq_inv_mul, one_lt_div hu]
                        exact hlt)

private lemma existsUnique_admissible_of_strictMonoOn {α c L : ℝ}
    (hmono : StrictMonoOn (hypParamFunc α) (Set.Ioi 0))
    (htend0 : Tendsto (hypParamFunc α) (𝓝[>] 0) (𝓝 L)) (hLc : L < c) :
    ∃! u₀ : ℝ, u₀ ∈ Set.Ioi (0 : ℝ) ∧ hypParamFunc α u₀ = c ∧
      hypAdmissibleDomain α c = Set.Ioi u₀ := by
  have hev0 : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u ∧ hypParamFunc α u < c :=
    Filter.inter_mem self_mem_nhdsWithin (htend0.eventually (Iio_mem_nhds hLc))
  obtain ⟨a, ha_pos, ha_lt⟩ := hev0.exists
  obtain ⟨b, hab, hb_gt⟩ := ((eventually_gt_atTop a).and
    ((tendsto_hypParamFunc_atTop α).eventually (eventually_gt_atTop c))).exists
  obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ := intermediate_value_Icc hab.le
    ((continuousOn_hypParamFunc_Ioi α).mono fun s hs ↦ ha_pos.trans_le hs.1) ⟨ha_lt.le, hb_gt.le⟩
  have hu₀_pos : 0 < u₀ := ha_pos.trans_le hu₀_mem.1
  have hdom : hypAdmissibleDomain α c = Set.Ioi u₀ := by
    ext u; simp only [mem_hypAdmissibleDomain, Set.mem_Ioi]
    exact ⟨fun ⟨hu, hlt⟩ ↦ (hmono.lt_iff_lt hu₀_pos hu).mp (hu₀_eq.symm ▸ hlt),
      fun hlt ↦ ⟨hu₀_pos.trans hlt, hu₀_eq ▸ hmono hu₀_pos (hu₀_pos.trans hlt) hlt⟩⟩
  exact ⟨u₀, ⟨hu₀_pos, hu₀_eq, hdom⟩, fun y ⟨hy_pos, hy_eq, _⟩ ↦
    hmono.injOn hy_pos hu₀_pos (hy_eq.trans hu₀_eq.symm)⟩

/-- Case `α = -1`, `c > 1`: there is a unique `u₀ > 0` with `hypParamFunc (-1) u₀ = c`, and the
admissible radial domain is `(u₀, ∞)`. -/
theorem hypAdmissibleDomain_neg_one_of_gt_one {c : ℝ} (hc : 1 < c) :
    ∃! u₀ : ℝ, u₀ ∈ Set.Ioi (0 : ℝ) ∧ hypParamFunc (-1) u₀ = c ∧
      hypAdmissibleDomain (-1) c = Set.Ioi u₀ :=
  existsUnique_admissible_of_strictMonoOn strictMonoOn_hypParamFunc_neg_one
    tendsto_hypParamFunc_neg_one_zero hc

/-- For `α > -1`, `hypParamFunc α` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_hypParamFunc_of_gt_neg_one {α : ℝ} (hα : -1 < α) :
    StrictMonoOn (hypParamFunc α) (Set.Ioi 0) :=
  strictMonoOn_hypParamFunc_of_neg_one_le hα.le

/-- Limit at `0+` for `α > -1`: `u ^ α * Real.sinh u → 0` as `u → 0+`. -/
theorem tendsto_hypParamFunc_zero_of_gt_neg_one {α : ℝ} (hα : -1 < α) :
    Tendsto (hypParamFunc α) (𝓝[>] 0) (𝓝 0) := by
  have hpow : Tendsto (fun u : ℝ ↦ u ^ (α + 1)) (𝓝[>] 0) (𝓝 0) := by
    have hc := (Real.continuousAt_rpow_const (0 : ℝ) (α + 1) (Or.inr (by linarith))).tendsto
    rw [Real.zero_rpow (by linarith)] at hc; exact hc.mono_left nhdsWithin_le_nhds
  have hmul := hpow.mul tendsto_hypParamFunc_neg_one_zero
  rw [zero_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [hypParamFunc_def, hypParamFunc_def, ← mul_assoc, ← Real.rpow_add hu]; ring_nf

/-- Case `α > -1`, `c > 0`: there is a unique `u₀ > 0` with `hypParamFunc α u₀ = c`, and the
admissible radial domain is `(u₀, ∞)`. -/
theorem hypAdmissibleDomain_of_gt_neg_one {α c : ℝ} (hα : -1 < α) (hc : 0 < c) :
    ∃! u₀ : ℝ, u₀ ∈ Set.Ioi (0 : ℝ) ∧ hypParamFunc α u₀ = c ∧
      hypAdmissibleDomain α c = Set.Ioi u₀ :=
  existsUnique_admissible_of_strictMonoOn (strictMonoOn_hypParamFunc_of_gt_neg_one hα)
    (tendsto_hypParamFunc_zero_of_gt_neg_one hα) hc

/-- Limit at `0+` for `α < -1`: `u ^ α * Real.sinh u → +∞` as `u → 0+`. -/
theorem tendsto_hypParamFunc_zero_of_lt_neg_one {α : ℝ} (hα : α < -1) :
    Tendsto (hypParamFunc α) (𝓝[>] 0) atTop := by
  have hpos_exp : 0 < -(α + 1) := by linarith
  have hpow : Tendsto (fun u : ℝ ↦ u ^ (-(α + 1))) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin fun u hu ↦ Real.rpow_pos_of_pos hu _⟩
    have hc := (Real.continuousAt_rpow_const (0 : ℝ) (-(α + 1)) (Or.inr hpos_exp.le)).tendsto
    rw [Real.zero_rpow hpos_exp.ne'] at hc; exact hc.mono_left nhdsWithin_le_nhds
  have hmul := Filter.Tendsto.atTop_mul_pos zero_lt_one hpow.inv_tendsto_nhdsGT_zero
    tendsto_hypParamFunc_neg_one_zero
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [Pi.inv_apply, hypParamFunc_def, hypParamFunc_def, ← Real.rpow_neg hu.le, ← mul_assoc,
    ← Real.rpow_add hu]
  ring_nf

private lemma strictMonoOn_mul_coth_Ioi :
    StrictMonoOn (fun u : ℝ ↦ u * Real.coth u) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun u hu ↦ (continuous_id.continuousAt.mul
      (Real.continuousAt_coth (Set.mem_Ioi.mp hu).ne')).continuousWithinAt) fun u hu ↦ ?_
  rw [interior_Ioi] at hu; have hsh : Real.sinh u ≠ 0 := (Real.sinh_pos_iff.mpr hu).ne'
  have hd : HasDerivAt (fun s : ℝ ↦ s * Real.coth s)
      ((Real.sinh u * Real.cosh u - u) / Real.sinh u ^ 2) u := by
    convert (hasDerivAt_id' u).mul (Real.hasDerivAt_coth hu.ne') using 1
    rw [Real.coth_def]; field_simp [hsh]; ring
  rw [hd.deriv]
  have hg : StrictMonoOn (fun s : ℝ ↦ Real.sinh s * Real.cosh s - s) (Set.Icc 0 u) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 u) (by fun_prop) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    have hds : HasDerivAt (fun t : ℝ ↦ Real.sinh t * Real.cosh t - t)
        (2 * Real.sinh s ^ 2) s := by
      convert ((Real.hasDerivAt_sinh s).fun_mul (Real.hasDerivAt_cosh s)).fun_sub
        (hasDerivAt_id' s) using 1
      linarith [Real.cosh_sq_sub_sinh_sq s]
    have hsh_s : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs.1
    rw [hds.deriv]; positivity
  have hnum : 0 < Real.sinh u * Real.cosh u - u := by
    simpa using hg (Set.left_mem_Icc.mpr hu.le) (Set.right_mem_Icc.mpr hu.le) hu
  exact div_pos hnum (sq_pos_of_ne_zero hsh)

private lemma critPt_eq_neg_alpha {α u₀ : ℝ} (hu₀ : 0 < u₀)
    (hcrit : α * Real.sinh u₀ + u₀ * Real.cosh u₀ = 0) : u₀ * Real.coth u₀ = -α := by
  rw [Real.coth_def, mul_div_assoc', div_eq_iff (Real.sinh_pos_iff.mpr hu₀).ne']; linarith

private lemma hypParamFunc_critPt_mono {α u₀ : ℝ} (hu₀ : 0 < u₀)
    (hcrit : α * Real.sinh u₀ + u₀ * Real.cosh u₀ = 0) :
    α < -1 ∧ deriv (hypParamFunc α) u₀ = 0 ∧
      StrictAntiOn (hypParamFunc α) (Set.Ioc 0 u₀) ∧
      StrictMonoOn (hypParamFunc α) (Set.Ici u₀) := by
  have hmc_eq : u₀ * Real.coth u₀ = -α := critPt_eq_neg_alpha hu₀ hcrit
  have hα : α < -1 := by
    have h1 := Real.one_lt_mulCoth_of_ne_zero hu₀.ne'
    rw [Real.mulCoth_of_ne_zero hu₀.ne', hmc_eq] at h1; linarith
  have hd0 : deriv (hypParamFunc α) u₀ = 0 := by
    rw [(hasDerivAt_hypParamFunc α hu₀).deriv, hcrit, mul_zero]
  have hanti : StrictAntiOn (hypParamFunc α) (Set.Ioc 0 u₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 u₀)
      ((continuousOn_hypParamFunc_Ioi α).mono Set.Ioc_subset_Ioi_self) fun u hu ↦ ?_
    rw [interior_Ioc] at hu; rw [(hasDerivAt_hypParamFunc α hu.1).deriv]
    have hlt : u * Real.coth u < -α := hmc_eq ▸ strictMonoOn_mul_coth_Ioi hu.1 hu₀ hu.2
    rw [Real.coth_def, mul_div_assoc', div_lt_iff₀ (Real.sinh_pos_iff.mpr hu.1)] at hlt
    exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hu.1 (α - 1)) (by linarith)
  have hmono : StrictMonoOn (hypParamFunc α) (Set.Ici u₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici u₀)
      ((continuousOn_hypParamFunc_Ioi α).mono fun u hu ↦ hu₀.trans_le hu) fun u hu ↦ ?_
    rw [interior_Ici] at hu; have hu_pos : 0 < u := hu₀.trans hu
    rw [(hasDerivAt_hypParamFunc α hu_pos).deriv]
    have hgt : -α < u * Real.coth u := hmc_eq ▸ strictMonoOn_mul_coth_Ioi hu₀ hu_pos hu
    rw [Real.coth_def, mul_div_assoc', lt_div_iff₀ (Real.sinh_pos_iff.mpr hu_pos)] at hgt
    exact mul_pos (Real.rpow_pos_of_pos hu_pos (α - 1)) (by linarith)
  exact ⟨hα, hd0, hanti, hmono⟩

/-- Case `α < -1`: `hypParamFunc α` admits a unique critical point `u₀ > 0`, solving
`α * Real.sinh u₀ + u₀ * Real.cosh u₀ = 0`, at which `deriv (hypParamFunc α) u₀ = 0`; moreover
`hypParamFunc α` is strictly decreasing on `(0, u₀]` and strictly increasing on `[u₀, ∞)`. -/
theorem existsUnique_critPt_hypParamFunc_of_lt_neg_one {α : ℝ} (hα : α < -1) :
    ∃! u₀ : ℝ, u₀ ∈ Set.Ioi (0 : ℝ) ∧ α * Real.sinh u₀ + u₀ * Real.cosh u₀ = 0 ∧
      deriv (hypParamFunc α) u₀ = 0 ∧
      StrictAntiOn (hypParamFunc α) (Set.Ioc 0 u₀) ∧
      StrictMonoOn (hypParamFunc α) (Set.Ici u₀) := by
  have hb_pos : 0 < -α := by linarith
  have hmc_b : -α < Real.mulCoth (-α) := by
    have h := Real.mulCoth_sub_abs_pos (-α); rw [abs_of_pos hb_pos] at h; linarith
  obtain ⟨u₀, hu₀_mem, hmc_u₀⟩ := intermediate_value_Icc hb_pos.le
    Real.continuous_mulCoth.continuousOn ⟨by rw [Real.mulCoth_zero]; linarith, hmc_b.le⟩
  have hu₀_pos : 0 < u₀ := lt_of_le_of_ne hu₀_mem.1 fun h ↦ by
    rw [← h, Real.mulCoth_zero] at hmc_u₀; linarith
  have hcrit : α * Real.sinh u₀ + u₀ * Real.cosh u₀ = 0 := by
    rw [Real.mulCoth_of_ne_zero hu₀_pos.ne', Real.coth_def, mul_div_assoc',
      div_eq_iff (Real.sinh_pos_iff.mpr hu₀_pos).ne'] at hmc_u₀
    linarith
  obtain ⟨-, hd0, hanti, hmono⟩ := hypParamFunc_critPt_mono hu₀_pos hcrit
  refine ⟨u₀, ⟨hu₀_pos, hcrit, hd0, hanti, hmono⟩, fun y ⟨hy_pos, hy_crit, _⟩ ↦ ?_⟩
  exact strictMonoOn_mul_coth_Ioi.injOn hy_pos hu₀_pos
    ((critPt_eq_neg_alpha hy_pos hy_crit).trans (critPt_eq_neg_alpha hu₀_pos hcrit).symm)

/-- Case `α < -1`, `c < f(u₀)`: the admissible radial domain is all of `(0, ∞)`. -/
theorem hypAdmissibleDomain_of_lt_neg_one_lt {α c u₀ : ℝ} (hu₀ : 0 < u₀)
    (hcrit : α * Real.sinh u₀ + u₀ * Real.cosh u₀ = 0) (hc : c < hypParamFunc α u₀) :
    hypAdmissibleDomain α c = Set.Ioi 0 := by
  obtain ⟨-, -, hanti, hmono⟩ := hypParamFunc_critPt_mono hu₀ hcrit
  ext u; simp only [mem_hypAdmissibleDomain, Set.mem_Ioi, and_iff_left_iff_imp]; intro hu
  rcases le_total u u₀ with hle | hge
  · exact hc.trans_le (hanti.antitoneOn ⟨hu, hle⟩ ⟨hu₀, le_rfl⟩ hle)
  · exact hc.trans_le (hmono.monotoneOn le_rfl hge hge)

/-- Case `α < -1`, `c = f(u₀)`: the admissible radial domain is `(0, ∞) \ {u₀}`. -/
theorem hypAdmissibleDomain_of_lt_neg_one_eq {α c u₀ : ℝ} (hu₀ : 0 < u₀)
    (hcrit : α * Real.sinh u₀ + u₀ * Real.cosh u₀ = 0) (hc : c = hypParamFunc α u₀) :
    hypAdmissibleDomain α c = Set.Ioi 0 \ {u₀} := by
  obtain ⟨-, -, hanti, hmono⟩ := hypParamFunc_critPt_mono hu₀ hcrit
  subst hc; ext u
  simp only [mem_hypAdmissibleDomain, Set.mem_sdiff, Set.mem_Ioi, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hu, hlt⟩; exact ⟨hu, fun h ↦ by subst h; exact lt_irrefl _ hlt⟩
  · rintro ⟨hu, hne⟩; refine ⟨hu, ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hanti ⟨hu, hlt.le⟩ ⟨hu₀, le_rfl⟩ hlt
    · exact hmono le_rfl hgt.le hgt

/-- Case `α < -1`, `c > f(u₀)`: there exist unique solutions `a ∈ (0, u₀)` and `b ∈ (u₀, ∞)` of
`hypParamFunc α u = c`, and the admissible radial domain is `(0, a) ∪ (b, ∞)`. -/
theorem hypAdmissibleDomain_of_lt_neg_one_gt {α c u₀ : ℝ} (hu₀ : 0 < u₀)
    (hcrit : α * Real.sinh u₀ + u₀ * Real.cosh u₀ = 0) (hc : hypParamFunc α u₀ < c) :
    (∃! a : ℝ, a ∈ Set.Ioo 0 u₀ ∧ hypParamFunc α a = c) ∧
      (∃! b : ℝ, b ∈ Set.Ioi u₀ ∧ hypParamFunc α b = c) ∧
      ∀ a ∈ Set.Ioo 0 u₀, ∀ b ∈ Set.Ioi u₀, hypParamFunc α a = c → hypParamFunc α b = c →
        hypAdmissibleDomain α c = Set.Ioo 0 a ∪ Set.Ioi b := by
  obtain ⟨hα, -, hanti, hmono⟩ := hypParamFunc_critPt_mono hu₀ hcrit
  have ha_ex : ∃! a : ℝ, a ∈ Set.Ioo 0 u₀ ∧ hypParamFunc α a = c := by
    have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Set.Ioo 0 u₀ ∧ c < hypParamFunc α u :=
      Filter.inter_mem (Ioo_mem_nhdsGT hu₀)
        ((tendsto_hypParamFunc_zero_of_lt_neg_one hα).eventually (eventually_gt_atTop c))
    obtain ⟨a₁, ha₁_mem, ha₁_gt⟩ := hev.exists
    obtain ⟨a, ha_mem, ha_eq⟩ := intermediate_value_Icc' ha₁_mem.2.le
      ((continuousOn_hypParamFunc_Ioi α).mono fun s hs ↦ ha₁_mem.1.trans_le hs.1) ⟨hc.le, ha₁_gt.le⟩
    have ha_in : a ∈ Set.Ioo 0 u₀ :=
      ⟨ha₁_mem.1.trans_le ha_mem.1, lt_of_le_of_ne ha_mem.2 fun h ↦ by subst h; linarith⟩
    exact ⟨a, ⟨ha_in, ha_eq⟩, fun y ⟨hy_in, hy_eq⟩ ↦
      hanti.injOn ⟨hy_in.1, hy_in.2.le⟩ ⟨ha_in.1, ha_in.2.le⟩ (hy_eq.trans ha_eq.symm)⟩
  have hb_ex : ∃! b : ℝ, b ∈ Set.Ioi u₀ ∧ hypParamFunc α b = c := by
    obtain ⟨b₁, hb₁_gt, hfb₁_gt⟩ := ((eventually_gt_atTop u₀).and
      ((tendsto_hypParamFunc_atTop α).eventually (eventually_gt_atTop c))).exists
    obtain ⟨b, hb_mem, hb_eq⟩ := intermediate_value_Icc hb₁_gt.le
      ((continuousOn_hypParamFunc_Ioi α).mono fun s hs ↦ hu₀.trans_le hs.1) ⟨hc.le, hfb₁_gt.le⟩
    have hb_in : b ∈ Set.Ioi u₀ :=
      lt_of_le_of_ne hb_mem.1 fun h ↦ by rw [← h] at hb_eq; linarith
    exact ⟨b, ⟨hb_in, hb_eq⟩, fun y ⟨hy_in, hy_eq⟩ ↦
      hmono.injOn (le_of_lt hy_in) (le_of_lt hb_in) (hy_eq.trans hb_eq.symm)⟩
  refine ⟨ha_ex, hb_ex, fun a ha b hb hfa hfb ↦ ?_⟩
  ext u; simp only [mem_hypAdmissibleDomain, Set.mem_union, Set.mem_Ioo, Set.mem_Ioi]
  constructor
  · rintro ⟨hu, hlt⟩
    rcases le_total u u₀ with hle | hge
    · left; refine ⟨hu, ?_⟩
      by_contra hge_a; push Not at hge_a
      linarith [hanti.antitoneOn ⟨ha.1, ha.2.le⟩ ⟨hu, hle⟩ hge_a]
    · right
      by_contra hle_b; push Not at hle_b
      linarith [hmono.monotoneOn hge hb.le hle_b]
  · rintro (⟨hu, hua⟩ | hub)
    · exact ⟨hu, hfa ▸ hanti ⟨hu, hua.le.trans ha.2.le⟩ ⟨ha.1, ha.2.le⟩ hua⟩
    · exact ⟨hu₀.trans (hb.trans hub), hfb ▸ hmono hb.le (hb.le.trans hub.le) hub⟩

end Papers.arxiv_2510_00544
