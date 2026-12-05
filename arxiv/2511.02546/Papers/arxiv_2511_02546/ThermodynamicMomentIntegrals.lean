module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. H. Naghizadeh Ardabili, Omid Yahyayi
   Monem, Morteza Nattagh Najafi, Hosein Mohammadzadeh, "Haldane-Inspired Generalized
   Statistics", arXiv:2511.02546 (v1), https://arxiv.org/abs/2511.02546v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2511_02546.ThermodynamicIntegrals

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Energy-Space Moment Integrals, Unconditional IBP, and Sylvester Positivity

Provides the moment-integral, $w$-space change-of-variables, unconditional integration-by-parts,
and Sylvester Fisher-Rao metric positivity foundation for Section 6 of M. H. Naghizadeh Ardabili,
Omid Yahyayi Monem, M. Nattagh Najafi, and H. Mohammadzadeh, *Haldane-Inspired Generalized
Statistics* (`arXiv:2511.02546v1`, `BPT.tex:251-383`).

## Main declarations

* `momentIntegral`, `negDerivMomentIntegral`, `secondDerivMomentIntegral`: energy-space moment
  integrals $M_p$, $J_p$, and $K_p$ with `integrableOn_*` and `contDiffOn_*` smoothness on
  `inPhiDomain`.
* `hasDerivAt_momentIntegral`, `hasDerivAt_negDerivMomentIntegral`,
  `negDerivMomentIntegral_eq_mul_momentIntegral`, `hasDerivAt_momentIntegral_of_pos`: parametric
  $\gamma$-derivatives and energy-space integration by parts.
* `momentIntegral_eq_wIntegral`, `negDerivMomentIntegral_eq_wIntegral`,
  `secondDerivMomentIntegral_eq_wIntegral`: exact equivalences with $w$-space integrals.
* `ibp_particleNumber_gamma_uncond`, `ibp_metricGG_gamma_uncond`: unconditional $w$-space
  integration-by-parts identities.
* `momentIntegral_pos`, `negDeriv_nOfPhi_pos`, `negDerivMomentIntegral_pos`,
  `sylvester_moment_det_pos`: positivity of $g_{\beta\beta} > 0$ and
  $(s + 1) M_s J_{s - 1} - s^2 M_{s - 1}^2 > 0$.
-/

public section

namespace Papers.arxiv_2511_02546

open MeasureTheory Filter Set Topology
open scoped ContDiff

/-! ### Energy-space moment integrals, smoothness, and $w$-space equivalences -/

/-- Energy-space moment integral
$M_p(\alpha, \gamma) = \int_0^\infty n(\alpha, E + \gamma) E^p \, dE$ (`BPT.tex:251-258`). -/
@[expose] noncomputable def momentIntegral (alpha p gamma : ℝ) : ℝ :=
  ∫ E in Ioi (0 : ℝ), nOfPhi alpha (E + gamma) * E ^ p

theorem momentIntegral_def (alpha p gamma : ℝ) :
    momentIntegral alpha p gamma = ∫ E in Ioi (0 : ℝ), nOfPhi alpha (E + gamma) * E ^ p := rfl

/-- First $\gamma$-moment integral
$J_p(\alpha, \gamma) = \int_0^\infty (-\partial_y n(\alpha, E + \gamma)) E^p \, dE$
(`BPT.tex:352-356`). -/
@[expose] noncomputable def negDerivMomentIntegral (alpha p gamma : ℝ) : ℝ :=
  ∫ E in Ioi (0 : ℝ), (-deriv (nOfPhi alpha) (E + gamma)) * E ^ p

theorem negDerivMomentIntegral_def (alpha p gamma : ℝ) :
    negDerivMomentIntegral alpha p gamma =
      ∫ E in Ioi (0 : ℝ), (-deriv (nOfPhi alpha) (E + gamma)) * E ^ p := rfl

/-- Second $\gamma$-moment integral
$K_p(\alpha, \gamma) = \int_0^\infty (-\partial_y^2 n(\alpha, E + \gamma)) E^p \, dE$
(`BPT.tex:378-383`). -/
@[expose] noncomputable def secondDerivMomentIntegral (alpha p gamma : ℝ) : ℝ :=
  ∫ E in Ioi (0 : ℝ), (-iteratedDeriv 2 (nOfPhi alpha) (E + gamma)) * E ^ p

theorem secondDerivMomentIntegral_def (alpha p gamma : ℝ) :
    secondDerivMomentIntegral alpha p gamma =
      ∫ E in Ioi (0 : ℝ), (-iteratedDeriv 2 (nOfPhi alpha) (E + gamma)) * E ^ p := rfl

private noncomputable def derivMomentIntegral (k : ℕ) (alpha p gamma : ℝ) : ℝ :=
  ∫ E in Ioi (0 : ℝ), iteratedDeriv k (nOfPhi alpha) (E + gamma) * E ^ p

private theorem exists_lt_inPhiDomain {alpha gamma : ℝ} (hgamma : inPhiDomain alpha gamma) :
    ∃ γ₁ < gamma, inPhiDomain alpha γ₁ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_inPhiDomain alpha) gamma hgamma
  refine ⟨gamma - r / 2, by linarith, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith

private theorem integrableOn_derivMomentIntegral {k : ℕ} {alpha p gamma : ℝ}
    (hp : -1 < p) (hgamma : inPhiDomain alpha gamma) :
    IntegrableOn (fun E : ℝ ↦ iteratedDeriv k (nOfPhi alpha) (E + gamma) * E ^ p) (Ioi 0) := by
  obtain ⟨C, _, hbd⟩ := norm_iteratedDeriv_nOfPhi_le hgamma k
  have hdom : IntegrableOn (fun E : ℝ ↦ (C * Real.exp (-gamma)) *
      (E ^ ((p + 1) - 1) * Real.exp (-(1 * E)))) (Ioi 0) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith) zero_lt_one).const_mul _
  have hcont : ContinuousOn (fun E : ℝ ↦ iteratedDeriv k (nOfPhi alpha) (E + gamma) * E ^ p)
      (Ioi 0) := by
    refine ContinuousOn.mul (fun E hE ↦ ?_) (fun E hE ↦
      (Real.continuousAt_rpow_const E p (Or.inl (mem_Ioi.mp hE).ne')).continuousWithinAt)
    have hc : ContinuousAt (iteratedDeriv k (nOfPhi alpha)) (E + gamma) :=
      (contDiffOn_iteratedDeriv_nOfPhi alpha k).continuousOn.continuousAt
        ((isOpen_inPhiDomain alpha).mem_nhds (hgamma.mono (by linarith [mem_Ioi.mp hE])))
    exact (hc.comp_of_eq (continuousAt_id.add continuousAt_const) rfl).continuousWithinAt
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun E hE ↦ ?_)
  have hE_pos : 0 < E := mem_Ioi.mp hE
  rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hE_pos.le p)]
  calc ‖iteratedDeriv k (nOfPhi alpha) (E + gamma)‖ * E ^ p
      ≤ (C * Real.exp (-(E + gamma))) * E ^ p :=
        mul_le_mul_of_nonneg_right (hbd (E + gamma) (by linarith)) (Real.rpow_nonneg hE_pos.le p)
    _ = (C * Real.exp (-gamma)) * (E ^ ((p + 1) - 1) * Real.exp (-(1 * E))) := by
        rw [show -(E + gamma) = -gamma + -(1 * E) by ring, Real.exp_add, add_sub_cancel_right]; ring

theorem integrableOn_momentIntegral {alpha p gamma : ℝ} (hp : -1 < p)
    (hgamma : inPhiDomain alpha gamma) :
    IntegrableOn (fun E : ℝ ↦ nOfPhi alpha (E + gamma) * E ^ p) (Ioi 0) := by
  simpa [iteratedDeriv_zero] using integrableOn_derivMomentIntegral (k := 0) hp hgamma

theorem integrableOn_negDerivMomentIntegral {alpha p gamma : ℝ} (hp : -1 < p)
    (hgamma : inPhiDomain alpha gamma) :
    IntegrableOn (fun E : ℝ ↦ (-deriv (nOfPhi alpha) (E + gamma)) * E ^ p) (Ioi 0) :=
  (integrableOn_derivMomentIntegral (k := 1) hp hgamma).neg.congr_fun
    (fun E _ ↦ by simp [iteratedDeriv_one, neg_mul]) measurableSet_Ioi

theorem integrableOn_secondDerivMomentIntegral {alpha p gamma : ℝ} (hp : -1 < p)
    (hgamma : inPhiDomain alpha gamma) :
    IntegrableOn (fun E : ℝ ↦ (-iteratedDeriv 2 (nOfPhi alpha) (E + gamma)) * E ^ p) (Ioi 0) :=
  (integrableOn_derivMomentIntegral (k := 2) hp hgamma).neg.congr_fun
    (fun E _ ↦ by simp [neg_mul]) measurableSet_Ioi

private theorem hasDerivAt_derivMomentIntegral {k : ℕ} {alpha p gamma : ℝ}
    (hp : -1 < p) (hgamma : inPhiDomain alpha gamma) :
    HasDerivAt (derivMomentIntegral k alpha p)
      (derivMomentIntegral (k + 1) alpha p gamma) gamma := by
  obtain ⟨γ₁, hγ₁_lt, hγ₁⟩ := exists_lt_inPhiDomain hgamma
  obtain ⟨C, _, hbd⟩ := norm_iteratedDeriv_nOfPhi_le hγ₁ (k + 1)
  let F : ℝ → ℝ → ℝ := fun γ E ↦ iteratedDeriv k (nOfPhi alpha) (E + γ) * E ^ p
  let F' : ℝ → ℝ → ℝ := fun γ E ↦ iteratedDeriv (k + 1) (nOfPhi alpha) (E + γ) * E ^ p
  let bound : ℝ → ℝ := fun E ↦ (C * Real.exp (-γ₁)) * (E ^ ((p + 1) - 1) * Real.exp (-(1 * E)))
  have hs : Ioi γ₁ ∈ 𝓝 gamma := isOpen_Ioi.mem_nhds hγ₁_lt
  have hF_meas : ∀ᶠ γ in 𝓝 gamma, AEStronglyMeasurable (F γ) (volume.restrict (Ioi (0 : ℝ))) :=
    Filter.eventually_of_mem hs fun _ hγ ↦
      (integrableOn_derivMomentIntegral (k := k) hp (hγ₁.mono (mem_Ioi.mp hγ).le)).1
  have h_bound : ∀ᵐ E ∂(volume.restrict (Ioi (0 : ℝ))), ∀ γ ∈ Ioi γ₁, ‖F' γ E‖ ≤ bound E := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun E hE γ hγ ↦ ?_
    have hE_pos : 0 < E := mem_Ioi.mp hE
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hE_pos.le p)]
    calc ‖iteratedDeriv (k + 1) (nOfPhi alpha) (E + γ)‖ * E ^ p
        ≤ (C * Real.exp (-(E + γ))) * E ^ p :=
          mul_le_mul_of_nonneg_right (hbd (E + γ) (by linarith [mem_Ioi.mp hγ]))
            (Real.rpow_nonneg hE_pos.le p)
      _ ≤ (C * Real.exp (-γ₁ + -(1 * E))) * E ^ p := by gcongr; linarith [mem_Ioi.mp hγ]
      _ = bound E := by dsimp [bound]; rw [Real.exp_add, add_sub_cancel_right]; ring
  have h_diff : ∀ᵐ E ∂(volume.restrict (Ioi (0 : ℝ))), ∀ γ ∈ Ioi γ₁,
      HasDerivAt (fun γ' ↦ F γ' E) (F' γ E) γ := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun E hE γ hγ ↦ ?_
    have hmem : inPhiDomain alpha (E + γ) := hγ₁.mono (by linarith [mem_Ioi.mp hE, mem_Ioi.mp hγ])
    have hdiff_k : DifferentiableAt ℝ (iteratedDeriv k (nOfPhi alpha)) (E + γ) :=
      ((contDiffOn_iteratedDeriv_nOfPhi alpha k).differentiableOn (by simp)).differentiableAt
        ((isOpen_inPhiDomain alpha).mem_nhds hmem)
    refine ((hdiff_k.hasDerivAt.comp γ ((hasDerivAt_id γ).const_add E)).mul_const
      (E ^ p)).congr_deriv ?_
    dsimp [F']; rw [← iteratedDeriv_succ, mul_one]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas
    (integrableOn_derivMomentIntegral (k := k) hp hgamma)
    (integrableOn_derivMomentIntegral (k := k + 1) hp hgamma).1 h_bound
    ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith) zero_lt_one).const_mul _)
    h_diff).2

private theorem contDiffOn_derivMomentIntegral {alpha p : ℝ} (hp : -1 < p) (k : ℕ) :
    ContDiffOn ℝ ∞ (derivMomentIntegral k alpha p) {gamma : ℝ | inPhiDomain alpha gamma} := by
  let Ydom : Set ℝ := {gamma : ℝ | inPhiDomain alpha gamma}
  have hnat : ∀ m k : ℕ, ContDiffOn ℝ m (derivMomentIntegral k alpha p) Ydom := fun m ↦ by
    induction m with
    | zero => intro k; exact contDiffOn_zero.mpr fun _ hγ ↦
        (hasDerivAt_derivMomentIntegral hp hγ).continuousAt.continuousWithinAt
    | succ m ih =>
      intro k; rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen
        (isOpen_inPhiDomain alpha)]
      exact ⟨fun _ hγ ↦
          (hasDerivAt_derivMomentIntegral hp hγ).differentiableAt.differentiableWithinAt,
        fun hω ↦ absurd hω (by simp),
        (ih (k + 1)).congr fun _ hγ ↦ (hasDerivAt_derivMomentIntegral hp hγ).deriv⟩
  exact contDiffOn_infty.mpr fun m ↦ hnat m k

theorem contDiffOn_momentIntegral {alpha p : ℝ} (hp : -1 < p) :
    ContDiffOn ℝ ∞ (momentIntegral alpha p) {gamma : ℝ | inPhiDomain alpha gamma} := by
  rw [show momentIntegral alpha p = derivMomentIntegral 0 alpha p from
    funext fun γ ↦ by simp [momentIntegral, derivMomentIntegral]]
  exact contDiffOn_derivMomentIntegral hp 0

theorem contDiffOn_negDerivMomentIntegral {alpha p : ℝ} (hp : -1 < p) :
    ContDiffOn ℝ ∞ (negDerivMomentIntegral alpha p) {gamma : ℝ | inPhiDomain alpha gamma} := by
  rw [show negDerivMomentIntegral alpha p = fun γ ↦ -derivMomentIntegral 1 alpha p γ from
    funext fun γ ↦ by simp [negDerivMomentIntegral, derivMomentIntegral, ← integral_neg, neg_mul]]
  exact (contDiffOn_derivMomentIntegral hp 1).neg

theorem contDiffOn_secondDerivMomentIntegral {alpha p : ℝ} (hp : -1 < p) :
    ContDiffOn ℝ ∞ (secondDerivMomentIntegral alpha p) {gamma : ℝ | inPhiDomain alpha gamma} := by
  rw [show secondDerivMomentIntegral alpha p = fun γ ↦ -derivMomentIntegral 2 alpha p γ from
    funext fun γ ↦ by simp [secondDerivMomentIntegral, derivMomentIntegral, ← integral_neg,
      neg_mul]]
  exact (contDiffOn_derivMomentIntegral hp 2).neg

theorem hasDerivAt_momentIntegral {alpha p gamma : ℝ} (hp : -1 < p)
    (hgamma : inPhiDomain alpha gamma) :
    HasDerivAt (momentIntegral alpha p) (-negDerivMomentIntegral alpha p gamma) gamma := by
  rw [show momentIntegral alpha p = derivMomentIntegral 0 alpha p from
    funext fun γ ↦ by simp [momentIntegral, derivMomentIntegral]]
  refine (hasDerivAt_derivMomentIntegral hp hgamma).congr_deriv ?_
  simp [negDerivMomentIntegral, derivMomentIntegral, ← integral_neg, neg_mul]

theorem hasDerivAt_negDerivMomentIntegral {alpha p gamma : ℝ} (hp : -1 < p)
    (hgamma : inPhiDomain alpha gamma) :
    HasDerivAt (negDerivMomentIntegral alpha p)
      (secondDerivMomentIntegral alpha p gamma) gamma := by
  rw [show negDerivMomentIntegral alpha p = fun γ ↦ -derivMomentIntegral 1 alpha p γ from
    funext fun γ ↦ by simp [negDerivMomentIntegral, derivMomentIntegral, ← integral_neg, neg_mul]]
  refine (hasDerivAt_derivMomentIntegral hp hgamma).neg.congr_deriv ?_
  simp [secondDerivMomentIntegral, derivMomentIntegral, ← integral_neg, neg_mul]

/-- Integration by parts in energy space: for $p > 0$,
$\int_0^\infty (-\partial_y n(\alpha, E + \gamma)) E^p \, dE = p M_{p - 1}(\alpha, \gamma)$
(`BPT.tex:251-258,342-356`). -/
theorem negDerivMomentIntegral_eq_mul_momentIntegral {alpha p gamma : ℝ} (hp : 0 < p)
    (hgamma : inPhiDomain alpha gamma) :
    negDerivMomentIntegral alpha p gamma = p * momentIntegral alpha (p - 1) gamma := by
  let u : ℝ → ℝ := fun E ↦ nOfPhi alpha (E + gamma)
  let u' : ℝ → ℝ := fun E ↦ deriv (nOfPhi alpha) (E + gamma)
  let v : ℝ → ℝ := fun E ↦ E ^ p
  let v' : ℝ → ℝ := fun E ↦ p * E ^ (p - 1)
  have hu : ∀ E ∈ Ioi (0 : ℝ), HasDerivAt u (u' E) E := fun E hE ↦ by
    have hmem : inPhiDomain alpha (E + gamma) := hgamma.mono (by linarith [mem_Ioi.mp hE])
    have hcomp := (hasDerivAt_nOfPhi hmem).comp E ((hasDerivAt_id E).add_const gamma)
    rw [mul_one, ← (hasDerivAt_nOfPhi hmem).deriv] at hcomp; exact hcomp
  have hv : ∀ E ∈ Ioi (0 : ℝ), HasDerivAt v (v' E) E := fun E hE ↦
    ((hasDerivAt_id E).rpow_const (Or.inl (mem_Ioi.mp hE).ne')).congr_deriv (by dsimp [v']; ring)
  have huv' : IntegrableOn (u * v') (Ioi 0) := IntegrableOn.congr_fun
    ((integrableOn_momentIntegral (alpha := alpha) (p := p - 1) (gamma := gamma)
      (by linarith) hgamma).const_mul p)
    (fun E _ ↦ by dsimp [u, v']; ring) measurableSet_Ioi
  have hu'v : IntegrableOn (u' * v) (Ioi 0) :=
    (integrableOn_negDerivMomentIntegral (alpha := alpha) (p := p) (gamma := gamma) (by linarith)
      hgamma).neg.congr_fun (fun E _ ↦ by dsimp [u', v]; ring) measurableSet_Ioi
  have h_zero : Tendsto (u * v) (𝓝[>] 0) (𝓝 0) := by
    have hu0 : Tendsto u (𝓝[>] 0) (𝓝 (nOfPhi alpha gamma)) := by
      have hc : ContinuousAt (nOfPhi alpha) (0 + gamma) :=
        (continuousOn_nOfPhi alpha).continuousAt
          ((isOpen_inPhiDomain alpha).mem_nhds (by simpa using hgamma))
      have h : ContinuousAt u 0 := hc.comp_of_eq (continuousAt_id.add continuousAt_const) rfl
      simpa [u, zero_add] using h.continuousWithinAt.tendsto
    have hv0 : Tendsto v (𝓝[>] 0) (𝓝 0) := by
      have hc := Real.continuousAt_rpow_const 0 p (Or.inr hp.le)
      rw [ContinuousAt, Real.zero_rpow hp.ne'] at hc; exact hc.mono_left nhdsWithin_le_nhds
    simpa [Pi.mul_def] using hu0.mul hv0
  have h_infty : Tendsto (u * v) atTop (𝓝 0) := by
    obtain ⟨C, _, hbd⟩ := norm_iteratedDeriv_nOfPhi_le hgamma 0
    have ht : Tendsto (fun E : ℝ ↦ (C * Real.exp (-gamma)) * (E ^ p * Real.exp (-1 * E)))
        atTop (𝓝 0) := by
      simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p 1 zero_lt_one).const_mul
        (C * Real.exp (-gamma))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with E hE
      exact mul_nonneg (nOfPhi_pos (hgamma.mono (by linarith))).le (Real.rpow_nonneg hE p)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with E hE
      have hle := hbd (E + gamma) (by linarith)
      rw [iteratedDeriv_zero,
        Real.norm_of_nonneg (nOfPhi_pos (hgamma.mono (by linarith))).le] at hle
      calc u E * v E ≤ (C * Real.exp (-(E + gamma))) * E ^ p :=
            mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hE p)
        _ = (C * Real.exp (-gamma)) * (E ^ p * Real.exp (-1 * E)) := by
            rw [show -(E + gamma) = -gamma + -1 * E by ring, Real.exp_add]; ring
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v h_zero h_infty
  simp only [sub_self, zero_sub] at hibp
  calc negDerivMomentIntegral alpha p gamma
      = - ∫ E in Ioi (0 : ℝ), u' E * v E := by
        rw [negDerivMomentIntegral_def, ← integral_neg]
        exact setIntegral_congr_fun measurableSet_Ioi fun E _ ↦ by dsimp [u', v]; ring
    _ = ∫ E in Ioi (0 : ℝ), u E * v' E := hibp.symm
    _ = p * momentIntegral alpha (p - 1) gamma := by
        rw [momentIntegral_def, ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun E _ ↦ by dsimp [u, v']; ring

theorem hasDerivAt_momentIntegral_of_pos {alpha p gamma : ℝ} (hp : 0 < p)
    (hgamma : inPhiDomain alpha gamma) :
    HasDerivAt (momentIntegral alpha p) (-p * momentIntegral alpha (p - 1) gamma) gamma := by
  have hd := hasDerivAt_momentIntegral (by linarith : -1 < p) hgamma
  rw [negDerivMomentIntegral_eq_mul_momentIntegral hp hgamma] at hd
  simpa [neg_mul] using hd

private theorem epsOfW_one_exp_neg_eq {alpha gamma w : ℝ} (hw : wLowerBound alpha < w) :
    epsOfW alpha 1 (Real.exp (-gamma)) w = phiAlpha alpha w - gamma := by
  rcases eq_or_ne alpha 0 with rfl | ha
  · rw [wLowerBound_zero] at hw
    rw [epsOfW_zero, phiAlpha_zero, inv_one, one_mul,
      Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]; ring
  · have hw1 : 1 < w := lt_of_le_of_lt (wLowerBound_pos_of_ne_zero ha).1 hw
    have hp1 : 0 < (w + 1) ^ (1 - alpha) := Real.rpow_pos_of_pos (by linarith) _
    have hp2 : 0 < (w - 1) ^ alpha := Real.rpow_pos_of_pos (by linarith) _
    rw [epsOfW_def, phiAlpha_def, inv_one, one_mul,
      Real.log_mul (mul_pos hp1 hp2).ne' (Real.exp_pos _).ne',
      Real.log_mul hp1.ne' hp2.ne', Real.log_rpow (by linarith), Real.log_rpow (by linarith),
      Real.log_exp]; ring

private theorem epsOfW_image_Ioi_of_inPhiDomain {alpha gamma : ℝ}
    (hgamma : inPhiDomain alpha gamma) :
    epsOfW alpha 1 (Real.exp (-gamma)) '' Ioi (wOfPhi alpha gamma) = Ioi 0 := by
  have heps0 : epsOfW alpha 1 (Real.exp (-gamma)) (wOfPhi alpha gamma) = 0 := by
    rw [epsOfW_one_exp_neg_eq (wOfPhi_gt hgamma), phiAlpha_wOfPhi hgamma, sub_self]
  have hdom : inPhiDomain alpha gamma := hgamma
  rcases hdom with ⟨ha0, _⟩ | ⟨rfl, _⟩ | ⟨ha0, _⟩
  · exact epsOfW_image_Ioi ha0.le zero_lt_one (Real.exp_pos _) (wOfPhi_one_lt ha0.ne' hgamma) heps0
  · exact epsOfW_image_Ioi_zero zero_lt_one (Real.exp_pos _) (wOfPhi_pos hgamma) heps0
  · exact epsOfW_image_Ioi_of_neg ha0 zero_lt_one (Real.exp_pos _)
      (wOfPhi_pole_lt ha0.ne hgamma).le heps0

private theorem hasDerivWithinAt_epsOfW_inPhiDomain {alpha gamma : ℝ}
    (hgamma : inPhiDomain alpha gamma) :
    ∀ w ∈ Ioi (wOfPhi alpha gamma),
      HasDerivWithinAt (epsOfW alpha 1 (Real.exp (-gamma)))
        (if alpha = 0 then (w + 1)⁻¹ else (w + 2 * alpha - 1) / (w ^ 2 - 1))
        (Ioi (wOfPhi alpha gamma)) w := fun w hw ↦ by
  have hw_gt : wLowerBound alpha < w := lt_trans (wOfPhi_gt hgamma) (mem_Ioi.mp hw)
  rcases eq_or_ne alpha 0 with rfl | ha
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; rw [wLowerBound_zero] at hw_gt
    simpa using (hasDerivAt_epsOfW_zero (beta := 1) (z := Real.exp (-gamma)) hw_gt
      (Real.exp_pos _)).hasDerivWithinAt
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha]
    have hw1 : 1 < w := lt_of_le_of_lt (wLowerBound_pos_of_ne_zero ha).1 hw_gt
    simpa [dEpsDw_def] using (hasDerivAt_epsOfW (alpha := alpha) (beta := 1)
      (z := Real.exp (-gamma)) hw1 (Real.exp_pos _)).hasDerivWithinAt

private theorem injOn_epsOfW_inPhiDomain {alpha gamma : ℝ} (hgamma : inPhiDomain alpha gamma) :
    InjOn (epsOfW alpha 1 (Real.exp (-gamma))) (Ioi (wOfPhi alpha gamma)) := by
  have hdom : inPhiDomain alpha gamma := hgamma
  rcases hdom with ⟨ha0, _⟩ | ⟨rfl, _⟩ | ⟨ha0, _⟩
  · exact (epsOfW_strictMonoOn ha0.le zero_lt_one (Real.exp_pos _)).injOn.mono
      (Ioi_subset_Ioi (wOfPhi_one_lt ha0.ne' hgamma).le)
  · exact (epsOfW_strictMonoOn_zero zero_lt_one (Real.exp_pos _)).injOn.mono
      (Ioi_subset_Ioi (wOfPhi_pos hgamma).le)
  · exact (epsOfW_strictMonoOn_of_neg ha0 zero_lt_one (Real.exp_pos _)).injOn.mono
      (Ioi_subset_Ioi (wOfPhi_pole_lt ha0.ne hgamma).le)

private theorem inPhiDomain_epsOfW_add_gamma {alpha gamma w : ℝ} (hgamma : inPhiDomain alpha gamma)
    (hw : wOfPhi alpha gamma < w) :
    inPhiDomain alpha (epsOfW alpha 1 (Real.exp (-gamma)) w + gamma) := by
  have hwb := lt_trans (wOfPhi_gt hgamma) hw
  rw [epsOfW_one_exp_neg_eq hwb, sub_add_cancel]
  exact phiAlpha_mem_inPhiDomain (inPhiDomain_le_one hgamma) hwb

private theorem wOfPhi_epsOfW_add_gamma {alpha gamma w : ℝ} (hgamma : inPhiDomain alpha gamma)
    (hw : wOfPhi alpha gamma < w) :
    wOfPhi alpha (epsOfW alpha 1 (Real.exp (-gamma)) w + gamma) = w := by
  have hwb := lt_trans (wOfPhi_gt hgamma) hw
  rw [epsOfW_one_exp_neg_eq hwb, sub_add_cancel]
  exact wOfPhi_phiAlpha (inPhiDomain_le_one hgamma) hwb

/-- Change-of-variables equivalence equating `momentIntegral alpha p gamma` with the
$w$-space integral on $(w_0(\alpha, \gamma), \infty)$ (`BPT.tex:251-258`). -/
theorem momentIntegral_eq_wIntegral {alpha p gamma : ℝ} (hgamma : inPhiDomain alpha gamma) :
    momentIntegral alpha p gamma =
      ∫ w in Ioi (wOfPhi alpha gamma),
        w⁻¹ * (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * Real.exp (-gamma))) ^ p *
          ((w + 2 * alpha - 1) / (w ^ 2 - 1)) := by
  rw [momentIntegral_def, ← epsOfW_image_Ioi_of_inPhiDomain hgamma,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (hasDerivWithinAt_epsOfW_inPhiDomain hgamma) (injOn_epsOfW_inPhiDomain hgamma)]
  refine setIntegral_congr_ae measurableSet_Ioi ?_
  filter_upwards [ae_iff.mpr (by simp : volume {w : ℝ | ¬w ≠ 1} = 0)] with w hw_ne hw
  have hw_wb := lt_trans (wOfPhi_gt hgamma) (mem_Ioi.mp hw)
  rw [smul_eq_mul, nOfPhi_def, wOfPhi_epsOfW_add_gamma hgamma (mem_Ioi.mp hw)]
  rcases eq_or_ne alpha 0 with rfl | ha
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      abs_of_pos (inv_pos.mpr (by linarith [wLowerBound_zero ▸ hw_wb]))]
    have hrat : (w + 2 * 0 - 1) / (w ^ 2 - 1) = (w + 1)⁻¹ := by
      have h1 := dEpsDw_zero_eq (beta := 1) hw_ne (by linarith [wLowerBound_zero ▸ hw_wb])
      rwa [dEpsDw_def, inv_one, one_mul, one_div] at h1
    rw [hrat, epsOfW_def, inv_one, one_mul]; ring
  · have hw1 : 1 < w := lt_of_le_of_lt (wLowerBound_pos_of_ne_zero ha).1 hw_wb
    have hpole : 0 < w + 2 * alpha - 1 := by linarith [(wLowerBound_pos_of_ne_zero ha).2, hw_wb]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha, abs_of_pos (div_pos hpole (by nlinarith)),
      epsOfW_def, inv_one, one_mul]; ring

private noncomputable def negNDerivW (alpha w : ℝ) : ℝ :=
  if alpha = 0 then (w + 1) / w ^ 2 else (w ^ 2 - 1) / (w ^ 2 * (w + 2 * alpha - 1))

private theorem neg_deriv_nOfPhi_eq_negNDerivW {alpha y : ℝ} (h : inPhiDomain alpha y) :
    -deriv (nOfPhi alpha) y = negNDerivW alpha (wOfPhi alpha y) := by
  rw [(hasDerivAt_nOfPhi h).deriv]
  have hw_pos : 0 < wOfPhi alpha y := wOfPhi_pos h
  rcases eq_or_ne alpha 0 with rfl | ha
  · simp only [nDerivRhs_zero, negNDerivW, ↓reduceIte, nOfPhi_def]; field_simp [hw_pos.ne']
  · set w := wOfPhi alpha y
    set p := w + 2 * alpha - 1
    have hpole : p ≠ 0 := by dsimp [p, w]; linarith [wOfPhi_pole_lt ha h]
    have hden : 1 + (2 * alpha - 1) * w⁻¹ = p / w := by
      dsimp [p]; field_simp [hw_pos.ne']; ring
    simp only [nDerivRhs_def, negNDerivW, ha, ↓reduceIte, nOfPhi_def]
    change -(-(w⁻¹) * (1 - (w⁻¹) ^ 2) / (1 + (2 * alpha - 1) * w⁻¹)) = (w ^ 2 - 1) / (w ^ 2 * p)
    rw [hden]
    field_simp [hw_pos.ne', hpole]

/-- Change-of-variables equivalence equating `negDerivMomentIntegral alpha p gamma` with the
$w$-space $g_{\gamma\gamma}$-type integral on $(w_0(\alpha, \gamma), \infty)$
(`BPT.tex:352-356`). -/
theorem negDerivMomentIntegral_eq_wIntegral {alpha p gamma : ℝ} (hgamma : inPhiDomain alpha gamma) :
    negDerivMomentIntegral alpha p gamma =
      ∫ w in Ioi (wOfPhi alpha gamma),
        (1 / w ^ 2) *
          (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * Real.exp (-gamma))) ^ p := by
  rw [negDerivMomentIntegral_def, ← epsOfW_image_Ioi_of_inPhiDomain hgamma,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (hasDerivWithinAt_epsOfW_inPhiDomain hgamma) (injOn_epsOfW_inPhiDomain hgamma)]
  refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
  have hw_wb := lt_trans (wOfPhi_gt hgamma) (mem_Ioi.mp hw)
  have hw_pos : 0 < w := lt_of_le_of_lt (wLowerBound_nonneg alpha) hw_wb
  rw [smul_eq_mul,
    neg_deriv_nOfPhi_eq_negNDerivW (inPhiDomain_epsOfW_add_gamma hgamma (mem_Ioi.mp hw)),
    wOfPhi_epsOfW_add_gamma hgamma (mem_Ioi.mp hw)]
  rcases eq_or_ne alpha 0 with rfl | ha
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, negNDerivW,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, abs_of_pos (inv_pos.mpr (by linarith)),
      epsOfW_def, inv_one, one_mul]
    field_simp [hw_pos.ne', (by linarith : w + 1 ≠ 0)]
  · have hw1 : 1 < w := lt_of_le_of_lt (wLowerBound_pos_of_ne_zero ha).1 hw_wb
    have hpole : 0 < w + 2 * alpha - 1 := by linarith [(wLowerBound_pos_of_ne_zero ha).2, hw_wb]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha, abs_of_pos (div_pos hpole (by nlinarith)),
      negNDerivW, ite_eq_right_iff.mpr fun h ↦ absurd h ha, epsOfW_def, inv_one, one_mul]
    field_simp [hpole.ne', (by nlinarith : w ^ 2 - 1 ≠ 0), hw_pos.ne']

private theorem hasDerivAt_negNDerivW {alpha w : ℝ} (hw : wLowerBound alpha < w) :
    HasDerivAt (negNDerivW alpha)
      (if alpha = 0 then -((w + 2) / w ^ 3)
       else -((w ^ 3 - 3 * w - 4 * alpha + 2) / (w ^ 3 * (w + 2 * alpha - 1) ^ 2))) w := by
  have hw_pos : 0 < w := lt_of_le_of_lt (wLowerBound_nonneg alpha) hw
  rcases eq_or_ne alpha 0 with rfl | ha
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, show negNDerivW 0 = fun x ↦ (x + 1) / x ^ 2 from
      funext fun x ↦ by simp [negNDerivW]]
    refine (((hasDerivAt_id w).add_const 1).div ((hasDerivAt_id w).pow 2)
      (pow_ne_zero 2 hw_pos.ne')).congr_deriv ?_
    dsimp; field_simp [hw_pos.ne']; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha, show negNDerivW alpha = fun x ↦
      (x ^ 2 - 1) / (x ^ 2 * (x + 2 * alpha - 1)) from funext fun x ↦ by simp [negNDerivW, ha]]
    have hpole : w + 2 * alpha - 1 ≠ 0 := by linarith [(wLowerBound_pos_of_ne_zero ha).2, hw]
    have hden1 := ((hasDerivAt_id w).pow 2).sub_const 1
    have hden2 :=
      ((hasDerivAt_id w).pow 2).mul (((hasDerivAt_id w).add_const (2 * alpha)).sub_const 1)
    refine (hden1.div hden2 (mul_ne_zero (pow_ne_zero 2 hw_pos.ne') hpole)).congr_deriv ?_
    simp; field_simp [hw_pos.ne', hpole]; ring

/-- Change-of-variables equivalence equating `secondDerivMomentIntegral alpha p gamma` with
the $w$-space $g_{\gamma\gamma,\gamma}$-type integral (matching the exact `BPT.tex:378` minus
sign) on $(w_0(\alpha, \gamma), \infty)$. -/
theorem secondDerivMomentIntegral_eq_wIntegral {alpha p gamma : ℝ}
    (hgamma : inPhiDomain alpha gamma) :
    secondDerivMomentIntegral alpha p gamma =
      -∫ w in Ioi (wOfPhi alpha gamma),
        ((w ^ 3 - 3 * w - 4 * alpha + 2) / (w ^ 3 * (w + 2 * alpha - 1) ^ 2)) *
          (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * Real.exp (-gamma))) ^ p := by
  rw [secondDerivMomentIntegral_def, ← epsOfW_image_Ioi_of_inPhiDomain hgamma,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (hasDerivWithinAt_epsOfW_inPhiDomain hgamma) (injOn_epsOfW_inPhiDomain hgamma),
    ← integral_neg]
  refine setIntegral_congr_ae measurableSet_Ioi ?_
  filter_upwards [ae_iff.mpr (by simp : volume {w : ℝ | ¬w ≠ 1} = 0)] with w hw_ne hw
  have hw_wb := lt_trans (wOfPhi_gt hgamma) (mem_Ioi.mp hw)
  have hw_pos : 0 < w := lt_of_le_of_lt (wLowerBound_nonneg alpha) hw_wb
  set y : ℝ := epsOfW alpha 1 (Real.exp (-gamma)) w + gamma
  have hy_dom := inPhiDomain_epsOfW_add_gamma hgamma (mem_Ioi.mp hw)
  have hwy := wOfPhi_epsOfW_add_gamma hgamma (mem_Ioi.mp hw)
  have heq_f : (fun t ↦ -deriv (nOfPhi alpha) t) =ᶠ[𝓝 y]
      (fun t ↦ negNDerivW alpha (wOfPhi alpha t)) :=
    Filter.eventuallyEq_of_mem ((isOpen_inPhiDomain alpha).mem_nhds hy_dom)
      fun _ ht ↦ neg_deriv_nOfPhi_eq_negNDerivW ht
  have hd_comp := (hasDerivAt_negNDerivW (alpha := alpha) (w := w) hw_wb)
  rw [← hwy] at hd_comp
  have hd_comp' := hd_comp.comp y (hasDerivAt_wOfPhi hy_dom)
  rw [hwy] at hd_comp'
  have h2_eq : -iteratedDeriv 2 (nOfPhi alpha) y = deriv (fun t ↦ -deriv (nOfPhi alpha) t) y := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    change -deriv (deriv (nOfPhi alpha)) y = deriv (-deriv (nOfPhi alpha)) y
    rw [deriv.neg]
  rw [smul_eq_mul, h2_eq, heq_f.deriv_eq]
  rw [show deriv (fun t ↦ negNDerivW alpha (wOfPhi alpha t)) y = _ from by
    simpa [Function.comp_def] using hd_comp'.deriv]
  rcases eq_or_ne alpha 0 with rfl | ha
  · simp only [↓reduceIte]
    rw [abs_of_pos (inv_pos.mpr (by linarith)), epsOfW_def, inv_one, one_mul]
    field_simp [hw_pos.ne', (by linarith : w + 1 ≠ 0), sub_ne_zero.mpr hw_ne]; ring
  · have hw1 : 1 < w := lt_of_le_of_lt (wLowerBound_pos_of_ne_zero ha).1 hw_wb
    have hpole : 0 < w + 2 * alpha - 1 := by linarith [(wLowerBound_pos_of_ne_zero ha).2, hw_wb]
    simp only [ha, ↓reduceIte]
    rw [abs_of_pos (div_pos hpole (by nlinarith)), epsOfW_def, inv_one, one_mul]
    field_simp [hpole.ne', (by nlinarith : w ^ 2 - 1 ≠ 0), hw_pos.ne']

/-! ### Unconditional $w$-space integration-by-parts identities -/

private theorem epsOfW_strictMonoOn_of_pole {alpha z w0 : ℝ} (hz : 0 < z) (hw0 : 1 < w0)
    (hpole : 1 - 2 * alpha ≤ w0) : StrictMonoOn (epsOfW alpha 1 z) (Ici w0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici w0) (fun x hx ↦
    (hasDerivAt_epsOfW (lt_of_lt_of_le hw0 (mem_Ici.mp hx)) hz).continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hx1 : 1 < x := lt_trans hw0 (mem_Ioi.mp hx)
  rw [(hasDerivAt_epsOfW hx1 hz).deriv]
  exact dEpsDw_pos_of_gt zero_lt_one hx1 (lt_of_le_of_lt hpole (mem_Ioi.mp hx))

private theorem logBracket_pos_of_pole {alpha z w0 w : ℝ} (hz : 0 < z) (hw0 : 1 < w0)
    (hpole : 1 - 2 * alpha ≤ w0) (heps0 : epsOfW alpha 1 z w0 = 0) (hw : w0 < w) :
    0 < Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z) := by
  have hlt := epsOfW_strictMonoOn_of_pole hz hw0 hpole self_mem_Ici (mem_Ici.mpr hw.le) hw
  rwa [heps0, epsOfW_def, inv_one, one_mul] at hlt

private theorem logBracket_le_mul_log {alpha z w : ℝ} (hz : 0 < z) (hw : 2 ≤ w) :
    Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z) ≤
      (2 * |1 - alpha| + 2 * |alpha| + |Real.log z| / Real.log 2 + 1) * Real.log w := by
  have hw1 : 0 < w + 1 := by linarith
  have hwm1 : 0 < w - 1 := by linarith
  have hp1 : 0 < (w + 1) ^ (1 - alpha) := Real.rpow_pos_of_pos hw1 _
  have hp2 : 0 < (w - 1) ^ alpha := Real.rpow_pos_of_pos hwm1 _
  rw [Real.log_mul (mul_pos hp1 hp2).ne' hz.ne', Real.log_mul hp1.ne' hp2.ne',
    Real.log_rpow hw1, Real.log_rpow hwm1]
  have h2log : Real.log (w + 1) ≤ 2 * Real.log w := by
    have hle := Real.log_le_log (by linarith) (by linarith : w + 1 ≤ 2 * w)
    rw [Real.log_mul (by norm_num) (by linarith)] at hle
    linarith [Real.log_le_log (by norm_num) hw]
  have h1 : (1 - alpha) * Real.log (w + 1) ≤ |1 - alpha| * (2 * Real.log w) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.log_nonneg (by linarith))).trans
      (mul_le_mul_of_nonneg_left h2log (abs_nonneg _))
  have h2 : alpha * Real.log (w - 1) ≤ |alpha| * (2 * Real.log w) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.log_nonneg (by linarith))).trans
      (mul_le_mul_of_nonneg_left ((Real.log_le_log hwm1 (by linarith)).trans h2log) (abs_nonneg _))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : Real.log z ≤ (|Real.log z| / Real.log 2) * Real.log w := by
    have hone : 1 ≤ Real.log w / Real.log 2 :=
      (one_le_div hlog2).mpr (Real.log_le_log (by norm_num) hw)
    calc Real.log z ≤ |Real.log z| * 1 := by rw [mul_one]; exact le_abs_self _
      _ ≤ |Real.log z| * (Real.log w / Real.log 2) := mul_le_mul_of_nonneg_left hone (abs_nonneg _)
      _ = (|Real.log z| / Real.log 2) * Real.log w := by ring
  linarith [Real.log_pos (by linarith : 1 < w)]

private theorem logBracket_rpow_bound_atTop {alpha z p : ℝ} (hz : 0 < z) (hp : 0 < p) :
    ∃ M1 ≥ 2, ∀ w, M1 ≤ w →
      1 ≤ Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z) ∧
        (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ p ≤
          (2 * |1 - alpha| + 2 * |alpha| + |Real.log z| / Real.log 2 + 1) ^ p *
            w ^ ((1 : ℝ) / 2) := by
  let CL : ℝ := 2 * |1 - alpha| + 2 * |alpha| + |Real.log z| / Real.log 2 + 1
  have hCL : 0 < CL := by positivity
  obtain ⟨M0, hM0⟩ := Filter.tendsto_atTop_atTop.mp
    (tendsto_epsOfW_atTop (alpha := alpha) zero_lt_one hz) 1
  obtain ⟨M2, hM2⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop p (by norm_num : (0 : ℝ) < 1 / 2)).bound zero_lt_one)
  refine ⟨max (max 2 M0) M2, le_trans (le_max_left _ _) (le_max_left _ _), fun w hw ↦ ?_⟩
  have hw2 : 2 ≤ w := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hw
  have hL_ge : (1 : ℝ) ≤ Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z) := by
    simpa [epsOfW_def] using hM0 w (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hw)
  refine ⟨hL_ge, ?_⟩
  have h1 : (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ p ≤
      (CL * Real.log w) ^ p :=
    Real.rpow_le_rpow (by linarith) (logBracket_le_mul_log hz hw2) hp.le
  rw [Real.mul_rpow hCL.le (Real.log_nonneg (by linarith))] at h1
  have h2 := hM2 w (le_trans (le_max_right _ _) hw)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg (by linarith)) p),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ w) _), one_mul] at h2
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hCL.le p))

private theorem continuousOn_logBracket {alpha z w0 : ℝ} (hz : 0 < z) (hw0 : 1 < w0) :
    ContinuousOn (fun w ↦ Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) (Ici w0) := by
  refine ContinuousOn.log (fun x hx ↦ ?_) fun x hx ↦ ?_
  · have hx1 : 1 < x := lt_of_lt_of_le hw0 (mem_Ici.mp hx)
    exact ((((continuousAt_id.add continuousAt_const).rpow_const (Or.inl (by dsimp; linarith))).mul
      ((continuousAt_id.sub continuousAt_const).rpow_const (Or.inl (by dsimp; linarith)))).mul
      continuousAt_const).continuousWithinAt
  · have hx1 : 1 < x := lt_of_lt_of_le hw0 (mem_Ici.mp hx)
    exact (mul_pos (mul_pos (Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_pos_of_pos (by linarith) _)) hz).ne'

private theorem integrableOn_Ioi_rpow_logBracket_mul_invSq {alpha z w0 M p Crat : ℝ}
    (hz : 0 < z) (hw0 : 1 < w0) (hpole : 1 - 2 * alpha ≤ w0)
    (heps0 : epsOfW alpha 1 z w0 = 0) (hw0_lt_M : w0 < M)
    (hCrat : 0 ≤ Crat) {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Ioi w0))
    (hg_bound : ∀ w : ℝ, M < w → ‖g w‖ ≤ Crat * w ^ (-2 : ℝ) *
      (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ p) :
    IntegrableOn g (Ioi M) := by
  let L : ℝ → ℝ := fun w ↦ Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)
  have hL_pos : ∀ w, M ≤ w → 0 < L w := fun w hw ↦
    logBracket_pos_of_pole hz hw0 hpole heps0 (lt_of_lt_of_le hw0_lt_M hw)
  have hL_mono : ∀ w, M < w → L M ≤ L w := fun w hw ↦ by
    simpa [L, epsOfW_def] using (epsOfW_strictMonoOn_of_pole hz hw0 hpole).monotoneOn
      (mem_Ici.mpr hw0_lt_M.le) (mem_Ici.mpr (lt_trans hw0_lt_M hw).le) hw.le
  rcases le_or_gt p 0 with hp_le | hp_pos
  · have hint : IntegrableOn (fun w : ℝ ↦ (Crat * (L M) ^ p) * w ^ (-2 : ℝ)) (Ioi M) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by linarith)).const_mul _
    refine hint.mono' ((hg_cont.mono (Ioi_subset_Ioi hw0_lt_M.le)).aestronglyMeasurable
      measurableSet_Ioi) (ae_restrict_of_forall_mem measurableSet_Ioi fun w hw ↦ ?_)
    have hLw := Real.rpow_le_rpow_of_nonpos (hL_pos M le_rfl) (hL_mono w hw) hp_le
    calc ‖g w‖ ≤ Crat * w ^ (-2 : ℝ) * (L w) ^ p := hg_bound w hw
      _ ≤ Crat * w ^ (-2 : ℝ) * (L M) ^ p := mul_le_mul_of_nonneg_left hLw
          (mul_nonneg hCrat (Real.rpow_nonneg (by linarith [mem_Ioi.mp hw]) _))
      _ = (Crat * (L M) ^ p) * w ^ (-2 : ℝ) := by ring
  · obtain ⟨M1, _, hM1⟩ := logBracket_rpow_bound_atTop (alpha := alpha) hz hp_pos
    let M2 : ℝ := max M M1
    have hM_le_M2 : M ≤ M2 := le_max_left _ _
    have hint_Ioc : IntegrableOn g (Ioc M M2) := (hg_cont.mono fun _ (hw : _ ∈ Icc M M2) ↦
      lt_of_lt_of_le hw0_lt_M hw.1).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    let CL : ℝ := 2 * |1 - alpha| + 2 * |alpha| + |Real.log z| / Real.log 2 + 1
    have hint_Ioi : IntegrableOn g (Ioi M2) := by
      have hint_rpow : IntegrableOn (fun w : ℝ ↦ (Crat * CL ^ p) * w ^ (-(3 : ℝ) / 2)) (Ioi M2) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 : ℝ) / 2 < -1)
          (by linarith [lt_of_lt_of_le hw0_lt_M hM_le_M2])).const_mul _
      refine hint_rpow.mono' ((hg_cont.mono (Ioi_subset_Ioi
        (lt_of_lt_of_le hw0_lt_M hM_le_M2).le)).aestronglyMeasurable measurableSet_Ioi)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun w hw ↦ ?_)
      have hw_gt_M : M < w := lt_of_le_of_lt hM_le_M2 hw
      have hw_pos : 0 < w := by linarith
      have hLw_le := (hM1 w (le_trans (le_max_right M M1) (mem_Ioi.mp hw).le)).2
      have hpow : w ^ ((1 : ℝ) / 2) * w ^ (-2 : ℝ) = w ^ (-(3 : ℝ) / 2) := by
        rw [← Real.rpow_add hw_pos]; congr 1; ring
      calc ‖g w‖ ≤ Crat * w ^ (-2 : ℝ) * (L w) ^ p := hg_bound w hw_gt_M
        _ ≤ Crat * w ^ (-2 : ℝ) * (CL ^ p * w ^ ((1 : ℝ) / 2)) := by gcongr
        _ = (Crat * CL ^ p) * w ^ (-(3 : ℝ) / 2) := by rw [← hpow]; ring
    rw [← Set.Ioc_union_Ioi_eq_Ioi hM_le_M2]; exact hint_Ioc.union hint_Ioi

private theorem integrableOn_w_invSq_mul_logBracket_rpow {alpha z w0 p : ℝ}
    (hz : 0 < z) (hw0 : 1 < w0) (hpole : 1 - 2 * alpha < w0)
    (heps0 : epsOfW alpha 1 z w0 = 0) (hp : -1 < p) :
    IntegrableOn
      (fun w ↦ w ^ (-2 : ℝ) * (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ p)
      (Ioi w0) := by
  let M : ℝ := w0 + 1
  let L : ℝ → ℝ := fun w ↦ Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)
  let L' : ℝ → ℝ := fun w ↦ (w + 2 * alpha - 1) / (w ^ 2 - 1)
  have hw0_lt_M : w0 < M := by dsimp [M]; linarith
  have hL_cont : ContinuousOn L (Ici w0) := continuousOn_logBracket hz hw0
  have hL_pos : ∀ w, w0 < w → 0 < L w := fun w hw ↦ logBracket_pos_of_pole hz hw0 hpole.le heps0 hw
  have hf_cont : ContinuousOn (fun w ↦ w ^ (-2 : ℝ) * (L w) ^ p) (Ioi w0) :=
    (ContinuousOn.rpow_const continuousOn_id
      fun _ hw ↦ Or.inl (by dsimp; linarith [mem_Ioi.mp hw])).mul
      (ContinuousOn.rpow_const (hL_cont.mono Ioi_subset_Ici_self)
        fun w hw ↦ Or.inl (hL_pos w (mem_Ioi.mp hw)).ne')
  have hint_Ioc : IntegrableOn (fun w ↦ w ^ (-2 : ℝ) * (L w) ^ p) (Ioc w0 M) := by
    let q : ℝ := p + 1
    have hq : 0 < q := by linarith
    have hG_cont : ContinuousOn (fun w ↦ q⁻¹ * (L w) ^ q) (Icc w0 M) :=
      continuousOn_const.mul ((continuous_iff_continuousAt.mpr
        (fun x ↦ Real.continuousAt_rpow_const x q (Or.inr hq.le))).comp_continuousOn
          (hL_cont.mono Icc_subset_Ici_self))
    have hG_deriv : ∀ w ∈ Ioo w0 M, HasDerivAt (fun w ↦ q⁻¹ * (L w) ^ q) ((L w) ^ p * L' w) w :=
      fun w hw ↦ by
        have hd : HasDerivAt L (L' w) w := by
          rw [show L = epsOfW alpha 1 z from funext fun x ↦ by simp [L, epsOfW_def]]
          simpa [L', dEpsDw_def] using hasDerivAt_epsOfW (alpha := alpha) (beta := 1) (z := z)
            (lt_trans hw0 hw.1) hz
        refine ((hd.rpow_const (p := q) (Or.inl (hL_pos w hw.1).ne')).const_mul q⁻¹).congr_deriv ?_
        rw [show q - 1 = p by dsimp [q]; ring]; field_simp [hq.ne']
    have hint_G' := intervalIntegral.integrableOn_deriv_of_nonneg hG_cont hG_deriv fun w hw ↦
      mul_nonneg (Real.rpow_nonneg (hL_pos w hw.1).le p)
        (div_nonneg (by linarith [hw.1]) (by nlinarith [lt_trans hw0 hw.1]))
    have hrat_cont : ContinuousOn (fun w ↦ w ^ (-2 : ℝ) / L' w) (Icc w0 M) :=
      (ContinuousOn.rpow_const continuousOn_id
        fun _ hw ↦ Or.inl (by dsimp; linarith [hw.1])).div
        (ContinuousOn.div ((continuous_id.add continuous_const).sub continuous_const).continuousOn
          ((continuous_id.pow 2).sub continuous_const).continuousOn fun x hx ↦ by
            have hx1 : 1 < x := lt_of_lt_of_le hw0 hx.1; dsimp; nlinarith)
        fun x hx ↦ (div_pos (by linarith [hx.1])
          (by have hx1 : 1 < x := lt_of_lt_of_le hw0 hx.1; nlinarith)).ne'
    obtain ⟨w_max, _, hw_max⟩ := isCompact_Icc.exists_isMaxOn ⟨w0, left_mem_Icc.mpr hw0_lt_M.le⟩
      hrat_cont.norm
    refine (hint_G'.const_mul ‖w_max ^ (-2 : ℝ) / L' w_max‖).mono'
      ((hf_cont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun w hw ↦ ?_)
    have hw_pos : 0 < w := by linarith [hw.1]
    have hL'_pos : 0 < L' w := div_pos (by linarith [hw.1]) (by nlinarith [lt_trans hw0 hw.1])
    have heq : w ^ (-2 : ℝ) * (L w) ^ p = (w ^ (-2 : ℝ) / L' w) * ((L w) ^ p * L' w) := by
      field_simp [hL'_pos.ne']
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hw_pos.le _)
      (Real.rpow_nonneg (hL_pos w hw.1).le p)), heq]
    exact mul_le_mul (le_trans (le_abs_self _) (hw_max ⟨hw.1.le, hw.2⟩)) le_rfl
      (mul_nonneg (Real.rpow_nonneg (hL_pos w hw.1).le p) hL'_pos.le) (norm_nonneg _)
  have hint_Ioi : IntegrableOn (fun w ↦ w ^ (-2 : ℝ) * (L w) ^ p) (Ioi M) :=
    integrableOn_Ioi_rpow_logBracket_mul_invSq (M := M) (p := p) hz hw0 hpole.le heps0 hw0_lt_M
      zero_le_one hf_cont fun w hw ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg
          (Real.rpow_nonneg (by linarith [lt_trans hw0_lt_M hw]) _)
          (Real.rpow_nonneg (hL_pos w (lt_trans hw0_lt_M hw)).le p)), one_mul]
  rw [← Set.Ioc_union_Ioi_eq_Ioi hw0_lt_M.le]; exact hint_Ioc.union hint_Ioi

private theorem tendsto_logBracket_rpow_atTop_mul_inv {alpha z p : ℝ} (hz : 0 < z) (hp : 0 < p) :
    Tendsto (fun w : ℝ ↦ w⁻¹ * (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ p)
      atTop (𝓝 0) := by
  let CL : ℝ := 2 * |1 - alpha| + 2 * |alpha| + |Real.log z| / Real.log 2 + 1
  obtain ⟨M1, _, hM1⟩ := logBracket_rpow_bound_atTop (alpha := alpha) hz hp
  have ht : Tendsto (fun w : ℝ ↦ CL ^ p * w ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa [neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (CL ^ p)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [eventually_ge_atTop M1] with w hw
    exact mul_nonneg (inv_nonneg.mpr (by linarith))
      (Real.rpow_nonneg (by linarith [(hM1 w hw).1]) p)
  · filter_upwards [eventually_ge_atTop M1] with w hw
    have hw_pos : 0 < w := by linarith
    have hpow : w⁻¹ * w ^ ((1 : ℝ) / 2) = w ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hw_pos]; congr 1; ring
    calc w⁻¹ * (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ p
        ≤ w⁻¹ * (CL ^ p * w ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (hM1 w hw).2 (inv_nonneg.mpr hw_pos.le)
      _ = CL ^ p * w ^ (-(1 / 2 : ℝ)) := by rw [← hpow]; ring

private theorem tendsto_logBracket_rpow_nhdsWithin {alpha z s w0 : ℝ}
    (hs : 1 < s) (hz : 0 < z) (hw0 : 1 < w0) (heps0 : epsOfW alpha 1 z w0 = 0) :
    Tendsto (fun w ↦ (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ (s - 1))
      (𝓝[>] w0) (𝓝 0) := by
  have hL0 : Tendsto (fun w ↦ Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z))
      (𝓝[>] w0) (𝓝 0) := by
    have h0 : Real.log ((w0 + 1) ^ (1 - alpha) * (w0 - 1) ^ alpha * z) = 0 := by
      simpa [epsOfW_def] using heps0
    rw [← h0]
    exact ((continuousOn_logBracket hz hw0).continuousWithinAt self_mem_Ici).mono_left
      (nhdsWithin_mono w0 Ioi_subset_Ici_self)
  have hc := Real.continuousAt_rpow_const 0 (s - 1) (Or.inr (by linarith))
  rw [ContinuousAt, Real.zero_rpow (by linarith : s - 1 ≠ 0)] at hc; exact hc.comp hL0

/-- Unconditional $w$-space integration by parts for $\partial N / \partial \gamma$
(`BPT.tex:352-360,375-377`), eliminating all external integrability and boundary hypotheses. -/
theorem ibp_particleNumber_gamma_uncond {alpha z s w0 : ℝ}
    (hs : 1 < s) (hz : 0 < z) (hw0 : 1 < w0) (hpole : 1 - 2 * alpha ≤ w0)
    (heps0 : epsOfW alpha 1 z w0 = 0) :
    (∫ w in Ioi w0,
      w⁻¹ * ((s - 1) *
        (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ (s - 2) *
        ((w + 2 * alpha - 1) / (w ^ 2 - 1)))) =
    ∫ w in Ioi w0,
      (1 / w ^ 2) * (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ (s - 1) := by
  let L : ℝ → ℝ := fun w ↦ Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)
  let M : ℝ := w0 + 1
  have hw0_lt_M : w0 < M := by dsimp [M]; linarith
  have hu : ∀ w ∈ Ioi w0, HasDerivAt (fun x : ℝ ↦ x⁻¹) (-w ^ (-2 : ℝ)) w := fun w hw ↦ by
    have hw_pos : 0 < w := lt_trans (by linarith) (mem_Ioi.mp hw)
    refine (hasDerivAt_inv hw_pos.ne').congr_deriv ?_
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hw_pos.le, Real.rpow_natCast]
  have hv : ∀ w ∈ Ioi w0, HasDerivAt (fun x ↦ (L x) ^ (s - 1))
      ((s - 1) * (L w) ^ (s - 2) * ((w + 2 * alpha - 1) / (w ^ 2 - 1))) w := fun w hw ↦ by
    have hd_eps : HasDerivAt L ((w + 2 * alpha - 1) / (w ^ 2 - 1)) w := by
      rw [show L = epsOfW alpha 1 z from funext fun x ↦ by simp [L, epsOfW_def]]
      simpa [dEpsDw_def] using hasDerivAt_epsOfW (alpha := alpha) (beta := 1) (z := z)
        (lt_trans hw0 (mem_Ioi.mp hw)) hz
    refine (hd_eps.rpow_const
      (Or.inl (logBracket_pos_of_pole hz hw0 hpole heps0 hw).ne')).congr_deriv ?_
    rw [show s - 1 - 1 = s - 2 by ring]; ring
  have huv' : IntegrableOn (fun w ↦ w⁻¹ * ((s - 1) * (L w) ^ (s - 2) *
      ((w + 2 * alpha - 1) / (w ^ 2 - 1)))) (Ioi w0) := IntegrableOn.congr_fun
    ((integrableOn_particleNumberW (D := s - 1) (sigma := 1) (alpha := alpha) (beta := 1)
      (z := z) (w0 := w0) (by simpa using (by linarith : 0 < s - 1)) zero_lt_one hz hw0 hpole
      (by simpa [epsOfW_def] using heps0)).const_mul (s - 1))
    (fun _ _ ↦ by simp only [div_one, L]; ring) measurableSet_Ioi
  have hu'v : IntegrableOn (fun w ↦ (-w ^ (-2 : ℝ)) * (L w) ^ (s - 1)) (Ioi w0) := by
    have hf_cont : ContinuousOn (fun w ↦ w ^ (-2 : ℝ) * (L w) ^ (s - 1)) (Ici w0) :=
      (ContinuousOn.rpow_const continuousOn_id
        fun _ hw ↦ Or.inl (by dsimp; linarith [mem_Ici.mp hw])).mul
        ((continuous_iff_continuousAt.mpr fun x ↦
          Real.continuousAt_rpow_const x (s - 1) (Or.inr (by linarith))).comp_continuousOn
            (continuousOn_logBracket hz hw0))
    have hint_Ioc : IntegrableOn (fun w ↦ w ^ (-2 : ℝ) * (L w) ^ (s - 1)) (Ioc w0 M) :=
      (hf_cont.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hint_Ioi : IntegrableOn (fun w ↦ w ^ (-2 : ℝ) * (L w) ^ (s - 1)) (Ioi M) :=
      integrableOn_Ioi_rpow_logBracket_mul_invSq (M := M) (p := s - 1) hz hw0 hpole heps0
        hw0_lt_M zero_le_one (hf_cont.mono Ioi_subset_Ici_self) fun w hw ↦ by
          have hw' := lt_trans hw0_lt_M hw
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _)
            (Real.rpow_nonneg (logBracket_pos_of_pole hz hw0 hpole heps0 hw').le _)), one_mul]
    exact (Set.Ioc_union_Ioi_eq_Ioi hw0_lt_M.le ▸ hint_Ioc.union hint_Ioi).neg.congr_fun
      (fun _ _ ↦ by simp only [Pi.neg_apply]; ring) measurableSet_Ioi
  have h_zero : Tendsto ((fun w : ℝ ↦ w⁻¹) * fun w ↦ (L w) ^ (s - 1)) (𝓝[>] w0) (𝓝 0) := by
    simpa [Pi.mul_def] using
      (continuousAt_inv₀ (by linarith : w0 ≠ 0)).continuousWithinAt.tendsto.mul
        (tendsto_logBracket_rpow_nhdsWithin hs hz hw0 heps0)
  rw [integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v h_zero
    (tendsto_logBracket_rpow_atTop_mul_inv hz (by linarith))]
  simp only [sub_self, zero_sub, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
  have hw_pos : 0 < w := lt_trans (by linarith) (mem_Ioi.mp hw)
  rw [show w ^ (-2 : ℝ) = 1 / w ^ 2 by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hw_pos.le,
      Real.rpow_natCast, one_div]]
  ring

/-- Unconditional $w$-space integration by parts for $\partial g_{\gamma\gamma} / \partial \gamma$
(`BPT.tex:378-383`), eliminating all external integrability and boundary hypotheses. -/
theorem ibp_metricGG_gamma_uncond {alpha z s w0 : ℝ}
    (hs : 1 < s) (hz : 0 < z) (hw0 : 1 < w0) (hpole : 1 - 2 * alpha < w0)
    (heps0 : epsOfW alpha 1 z w0 = 0) :
    (∫ w in Ioi w0,
      (1 / w ^ 2) * ((s - 1) *
        (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ (s - 2))) =
    ∫ w in Ioi w0,
      ((w ^ 3 - 3 * w - 4 * alpha + 2) / (w ^ 3 * (w + 2 * alpha - 1) ^ 2)) *
        (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ (s - 1) := by
  let L : ℝ → ℝ := fun w ↦ Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)
  let u : ℝ → ℝ := fun w ↦ (w ^ 2 - 1) / (w ^ 2 * (w + 2 * alpha - 1))
  let u' : ℝ → ℝ := fun w ↦ -((w ^ 3 - 3 * w - 4 * alpha + 2) / (w ^ 3 * (w + 2 * alpha - 1) ^ 2))
  let v' : ℝ → ℝ := fun w ↦ (s - 1) * (L w) ^ (s - 2) * ((w + 2 * alpha - 1) / (w ^ 2 - 1))
  let M : ℝ := max (w0 + 1) (max 2 (2 * |2 * alpha - 1| + 2))
  have hw0_lt_M : w0 < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hM_ge2 : 2 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM_pole : 2 * |2 * alpha - 1| + 2 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hu : ∀ w ∈ Ioi w0, HasDerivAt u (u' w) w := fun w hw ↦ by
    have hw_ne : w ≠ 0 := by linarith [mem_Ioi.mp hw]
    have hp : w + 2 * alpha - 1 ≠ 0 := by linarith [mem_Ioi.mp hw]
    have hnum := ((hasDerivAt_id' w).pow 2).sub_const 1
    have hden := ((hasDerivAt_id' w).pow 2).mul
      (((hasDerivAt_id' w).add_const (2 * alpha)).sub_const 1)
    refine (hnum.div hden (mul_ne_zero (pow_ne_zero 2 hw_ne) hp)).congr_deriv ?_
    dsimp [u']; simp only [pow_one, mul_one]
    set p := w + 2 * alpha - 1
    have hp' : p ≠ 0 := hp
    field_simp [hw_ne, hp']; dsimp [p]; ring
  have hv : ∀ w ∈ Ioi w0, HasDerivAt (fun x ↦ (L x) ^ (s - 1)) (v' w) w := fun w hw ↦ by
    have hd_eps : HasDerivAt L ((w + 2 * alpha - 1) / (w ^ 2 - 1)) w := by
      rw [show L = epsOfW alpha 1 z from funext fun x ↦ by simp [L, epsOfW_def]]
      simpa [dEpsDw_def] using hasDerivAt_epsOfW (alpha := alpha) (beta := 1) (z := z)
        (lt_trans hw0 (mem_Ioi.mp hw)) hz
    refine (hd_eps.rpow_const
      (Or.inl (logBracket_pos_of_pole hz hw0 hpole.le heps0 hw).ne')).congr_deriv ?_
    dsimp [v']; rw [show s - 1 - 1 = s - 2 by ring]; ring
  have huv' : IntegrableOn (u * v') (Ioi w0) := IntegrableOn.congr_fun
    ((integrableOn_w_invSq_mul_logBracket_rpow hz hw0 hpole heps0
      (by linarith : -1 < s - 2)).const_mul (s - 1))
    (fun w hw ↦ by
      have hw_gt1 : 1 < w := lt_trans hw0 (mem_Ioi.mp hw)
      have hw2 : w ^ 2 - 1 ≠ 0 := by nlinarith
      have hw_ne : w ≠ 0 := by linarith
      have hp : w + 2 * alpha - 1 ≠ 0 := by linarith [mem_Ioi.mp hw]
      dsimp [u, v', L]
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (by linarith : 0 ≤ w), Real.rpow_natCast]
      set p := w + 2 * alpha - 1
      have hp' : p ≠ 0 := hp
      field_simp [hw_ne, hp', hw2])
    measurableSet_Ioi
  have hu'v : IntegrableOn (u' * fun w ↦ (L w) ^ (s - 1)) (Ioi w0) := by
    have hcont_u' : ContinuousOn u' (Ici w0) := ContinuousOn.neg <| ContinuousOn.div
      ((((continuous_id.pow 3).sub (continuous_const.mul continuous_id)).sub
        continuous_const).add continuous_const).continuousOn
      ((continuous_id.pow 3).mul
        (((continuous_id.add continuous_const).sub continuous_const).pow 2)).continuousOn
      fun _ hw ↦ mul_ne_zero (pow_ne_zero 3 (by dsimp; linarith [mem_Ici.mp hw]))
        (pow_ne_zero 2 (by dsimp; linarith [mem_Ici.mp hw]))
    have hcont_prod : ContinuousOn (fun w ↦ u' w * (L w) ^ (s - 1)) (Ici w0) := hcont_u'.mul
      ((continuous_iff_continuousAt.mpr fun x ↦
        Real.continuousAt_rpow_const x (s - 1) (Or.inr (by linarith))).comp_continuousOn
          (continuousOn_logBracket hz hw0))
    have hint_Ioc : IntegrableOn (u' * fun w ↦ (L w) ^ (s - 1)) (Ioc w0 M) :=
      (hcont_prod.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    let Crat : ℝ := 4 * (6 + 4 * |alpha|)
    have hint_Ioi : IntegrableOn (u' * fun w ↦ (L w) ^ (s - 1)) (Ioi M) := by
      refine integrableOn_Ioi_rpow_logBracket_mul_invSq (M := M) (p := s - 1) (Crat := Crat)
        hz hw0 hpole.le heps0 hw0_lt_M (by positivity) (hcont_prod.mono Ioi_subset_Ici_self)
        fun w hw ↦ ?_
      have hw2 : 2 < w := lt_of_le_of_lt hM_ge2 hw
      have hwpole : w / 2 ≤ w + 2 * alpha - 1 := by
        linarith [neg_abs_le (2 * alpha - 1), le_trans hM_pole hw.le]
      have hnum : |w ^ 3 - 3 * w - 4 * alpha + 2| ≤ (6 + 4 * |alpha|) * w ^ 3 := by
        have hw3 : w ≤ w ^ 3 := by nlinarith [show 1 ≤ w ^ 2 by nlinarith]
        have h1w : 1 ≤ w ^ 3 := by nlinarith
        have htri1 := abs_add_le (w ^ 3 - 3 * w - 4 * alpha) 2
        have htri2 := abs_sub (w ^ 3 - 3 * w) (4 * alpha)
        have htri3 := abs_sub (w ^ 3) (3 * w)
        have ha3 : |4 * alpha| ≤ 4 * |alpha| * w ^ 3 := by
          rw [abs_mul, abs_of_pos (by norm_num)]; nlinarith [abs_nonneg alpha]
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri1
        rw [abs_of_pos (by positivity : 0 < w ^ 3), abs_of_pos (by positivity : 0 < 3 * w)] at htri3
        linarith
      have hu'_bd : ‖u' w‖ ≤ Crat * w ^ (-2 : ℝ) := by
        rw [Real.norm_eq_abs]; dsimp [u']
        rw [abs_neg, abs_div,
          abs_of_pos (mul_pos (by positivity : 0 < w ^ 3) (sq_pos_of_pos (by linarith)))]
        calc |w ^ 3 - 3 * w - 4 * alpha + 2| / (w ^ 3 * (w + 2 * alpha - 1) ^ 2)
            ≤ ((6 + 4 * |alpha|) * w ^ 3) / (w ^ 3 * (w ^ 2 / 4)) :=
              div_le_div₀ (by positivity) hnum (by positivity)
                (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
          _ = Crat * w ^ (-2 : ℝ) := by
              rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith),
                Real.rpow_natCast]
              dsimp [Crat]; field_simp [(by linarith : w ≠ 0)]
      have hL_nn : 0 ≤ (L w) ^ (s - 1) :=
        Real.rpow_nonneg (logBracket_pos_of_pole hz hw0 hpole.le heps0 (lt_trans hw0_lt_M hw)).le _
      rw [Pi.mul_apply, norm_mul, Real.norm_of_nonneg hL_nn]
      exact mul_le_mul_of_nonneg_right hu'_bd hL_nn
    rw [← Set.Ioc_union_Ioi_eq_Ioi hw0_lt_M.le]; exact hint_Ioc.union hint_Ioi
  have h_zero : Tendsto (u * fun w ↦ (L w) ^ (s - 1)) (𝓝[>] w0) (𝓝 0) := by
    have hu_cont : ContinuousAt u w0 := ContinuousAt.div
      ((continuousAt_id.pow 2).sub continuousAt_const)
      ((continuousAt_id.pow 2).mul
        ((continuousAt_id.add continuousAt_const).sub continuousAt_const))
      (mul_ne_zero (pow_ne_zero 2 (by linarith)) (by linarith))
    simpa [Pi.mul_def] using hu_cont.continuousWithinAt.tendsto.mul
      (tendsto_logBracket_rpow_nhdsWithin hs hz hw0 heps0)
  have h_infty : Tendsto (u * fun w ↦ (L w) ^ (s - 1)) atTop (𝓝 0) := by
    have ht : Tendsto (fun w : ℝ ↦ 2 * (w⁻¹ * (L w) ^ (s - 1))) atTop (𝓝 0) := by
      simpa using (tendsto_logBracket_rpow_atTop_mul_inv (alpha := alpha) (z := z) hz
        (by linarith : 0 < s - 1)).const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
    · filter_upwards [eventually_gt_atTop M] with w hw
      have hwpole : w / 2 ≤ w + 2 * alpha - 1 := by
        linarith [neg_abs_le (2 * alpha - 1), le_trans hM_pole hw.le]
      have hw2 : 2 < w := lt_of_le_of_lt hM_ge2 hw
      have hw' := lt_trans hw0_lt_M hw
      exact mul_nonneg (div_nonneg (by nlinarith) (mul_nonneg (sq_nonneg _) (by linarith)))
        (Real.rpow_nonneg (logBracket_pos_of_pole hz hw0 hpole.le heps0 hw').le _)
    · filter_upwards [eventually_gt_atTop M] with w hw
      have hwpole : w / 2 ≤ w + 2 * alpha - 1 := by
        linarith [neg_abs_le (2 * alpha - 1), le_trans hM_pole hw.le]
      have hw2 : 2 < w := lt_of_le_of_lt hM_ge2 hw
      have hu_le : u w ≤ 2 * w⁻¹ := by
        dsimp [u]
        calc (w ^ 2 - 1) / (w ^ 2 * (w + 2 * alpha - 1))
            ≤ w ^ 2 / (w ^ 2 * (w / 2)) :=
              div_le_div₀ (by nlinarith) (by linarith) (by positivity)
                (mul_le_mul_of_nonneg_left hwpole (sq_nonneg _))
          _ = 2 * w⁻¹ := by field_simp [(by linarith : w ≠ 0)]
      have hw' := lt_trans hw0_lt_M hw
      exact (mul_le_mul_of_nonneg_right hu_le (Real.rpow_nonneg
        (logBracket_pos_of_pole hz hw0 hpole.le heps0 hw').le _)).trans_eq (by ring)
  have h_congr : (∫ w in Ioi w0, (1 / w ^ 2) * ((s - 1) * (L w) ^ (s - 2))) =
      ∫ w in Ioi w0, u w * v' w := setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ by
    have hw_gt1 : 1 < w := lt_trans hw0 (mem_Ioi.mp hw)
    have hw2 : w ^ 2 - 1 ≠ 0 := by nlinarith
    have hw_ne : w ≠ 0 := by linarith
    have hp : w + 2 * alpha - 1 ≠ 0 := by linarith [mem_Ioi.mp hw]
    dsimp [u, v']; set p := w + 2 * alpha - 1; have hp' : p ≠ 0 := hp
    field_simp [hw_ne, hw2, hp']
  rw [h_congr, integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v h_zero h_infty]
  simp only [sub_self, zero_sub, ← integral_neg]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by dsimp [u', L]; ring

/-! ### Sylvester positivity of the Fisher-Rao thermodynamic metric -/

private theorem setIntegral_Ioi_pos_of_pos {f : ℝ → ℝ} (hint : IntegrableOn f (Ioi 0))
    (hpos : ∀ E ∈ Ioi (0 : ℝ), 0 < f E) : 0 < ∫ E in Ioi (0 : ℝ), f E := by
  have hsupp : Function.support f ∩ Ioi 0 = Ioi 0 := by
    ext E; simp only [mem_inter_iff, Function.mem_support]
    exact ⟨fun h ↦ h.2, fun hE ↦ ⟨(hpos E hE).ne', hE⟩⟩
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun E hE ↦ (hpos E hE).le) hint).mpr ?_
  rw [hsupp, Real.volume_Ioi]; exact ENNReal.zero_lt_top

theorem momentIntegral_pos {alpha p gamma : ℝ} (hp : -1 < p)
    (hgamma : inPhiDomain alpha gamma) : 0 < momentIntegral alpha p gamma :=
  setIntegral_Ioi_pos_of_pos (integrableOn_momentIntegral hp hgamma) fun E hE ↦
    mul_pos (nOfPhi_pos (hgamma.mono (by linarith [mem_Ioi.mp hE])))
      (Real.rpow_pos_of_pos (mem_Ioi.mp hE) p)

theorem negDeriv_nOfPhi_pos {alpha y : ℝ} (h : inPhiDomain alpha y) :
    0 < -deriv (nOfPhi alpha) y := by
  rw [neg_deriv_nOfPhi_eq_negNDerivW h]
  rcases eq_or_ne alpha 0 with rfl | ha
  · simp only [negNDerivW, ↓reduceIte]
    exact div_pos (by linarith [wOfPhi_pos h]) (sq_pos_of_pos (wOfPhi_pos h))
  · simp only [negNDerivW, ha, ↓reduceIte]
    have hw1 : 1 < wOfPhi alpha y := wOfPhi_one_lt ha h
    have hpole : 0 < wOfPhi alpha y + 2 * alpha - 1 := by linarith [wOfPhi_pole_lt ha h]
    exact div_pos (by nlinarith) (mul_pos (sq_pos_of_pos (wOfPhi_pos h)) hpole)

theorem negDerivMomentIntegral_pos {alpha p gamma : ℝ} (hp : -1 < p)
    (hgamma : inPhiDomain alpha gamma) : 0 < negDerivMomentIntegral alpha p gamma :=
  setIntegral_Ioi_pos_of_pos (integrableOn_negDerivMomentIntegral hp hgamma) fun E hE ↦
    mul_pos (negDeriv_nOfPhi_pos (hgamma.mono (by linarith [mem_Ioi.mp hE])))
      (Real.rpow_pos_of_pos (mem_Ioi.mp hE) p)

/-- Sylvester positivity of the 2D Fisher-Rao thermodynamic metric for all $s = D/\sigma > 0$ and
all physical parameters $\mathrm{inPhiDomain}(\alpha, \gamma)$: $M_s > 0$ (hence
$g_{\beta\beta} > 0$) and $(s + 1) M_s J_{s - 1} - s^2 M_{s - 1}^2 > 0$ (hence $\det g > 0$)
(`BPT.tex:330-356`). -/
theorem sylvester_moment_det_pos {alpha s gamma : ℝ} (hs : 0 < s)
    (hgamma : inPhiDomain alpha gamma) :
    0 < momentIntegral alpha s gamma ∧
      0 < (s + 1) * momentIntegral alpha s gamma * negDerivMomentIntegral alpha (s - 1) gamma -
        s ^ 2 * (momentIntegral alpha (s - 1) gamma) ^ 2 := by
  refine ⟨momentIntegral_pos (by linarith) hgamma, ?_⟩
  let I₀ : ℝ := momentIntegral alpha (s - 1) gamma
  let I₁ : ℝ := momentIntegral alpha s gamma
  let J₀ : ℝ := negDerivMomentIntegral alpha (s - 1) gamma
  have hJ₀_pos : 0 < J₀ := negDerivMomentIntegral_pos (by linarith) hgamma
  have hJ₁ : negDerivMomentIntegral alpha s gamma = s * I₀ :=
    negDerivMomentIntegral_eq_mul_momentIntegral hs hgamma
  have hJ₂ : negDerivMomentIntegral alpha (s + 1) gamma = (s + 1) * I₁ := by
    simpa [add_sub_cancel_right] using
      negDerivMomentIntegral_eq_mul_momentIntegral (by linarith : 0 < s + 1) hgamma
  let c : ℝ := s * I₀ / J₀
  let h : ℝ → ℝ := fun E ↦ (-deriv (nOfPhi alpha) (E + gamma)) * E ^ (s - 1)
  let g : ℝ → ℝ := fun E ↦ (E - c) ^ 2 * h E
  have hE1 : ∀ {E : ℝ}, 0 < E → E * E ^ (s - 1) = E ^ s := fun {E} hE ↦ by
    rw [mul_comm, ← Real.rpow_add_one hE.ne', sub_add_cancel]
  have hE2 : ∀ {E : ℝ}, 0 < E → E ^ 2 * E ^ (s - 1) = E ^ (s + 1) := fun {E} hE ↦ by
    rw [mul_comm, ← Real.rpow_natCast E 2, ← Real.rpow_add hE]; congr 1; ring
  have hh0 : IntegrableOn h (Ioi 0) := integrableOn_negDerivMomentIntegral (by linarith) hgamma
  have hh1 : IntegrableOn (fun E ↦ E * h E) (Ioi 0) :=
    (integrableOn_negDerivMomentIntegral (alpha := alpha) (p := s) (gamma := gamma) (by linarith)
      hgamma).congr_fun (fun E hE ↦ by dsimp [h]; rw [mul_left_comm, hE1 (mem_Ioi.mp hE)])
      measurableSet_Ioi
  have hh2 : IntegrableOn (fun E ↦ E ^ 2 * h E) (Ioi 0) :=
    (integrableOn_negDerivMomentIntegral (alpha := alpha) (p := s + 1) (gamma := gamma)
      (by linarith) hgamma).congr_fun
      (fun E hE ↦ by dsimp [h]; rw [mul_left_comm, hE2 (mem_Ioi.mp hE)]) measurableSet_Ioi
  have hg_eq : ∀ E : ℝ, g E = (E ^ 2 * h E + (-2 * c) * (E * h E)) + c ^ 2 * h E := fun E ↦ by
    dsimp [g]; ring
  have hg_int : IntegrableOn g (Ioi 0) :=
    ((hh2.add (hh1.const_mul (-2 * c))).add (hh0.const_mul (c ^ 2))).congr_fun
      (fun E _ ↦ (hg_eq E).symm) measurableSet_Ioi
  have hg_val : ∫ E in Ioi (0 : ℝ), g E = (s + 1) * I₁ - 2 * c * (s * I₀) + c ^ 2 * J₀ := by
    have h1 : ∫ E in Ioi (0 : ℝ), E ^ 2 * h E = (s + 1) * I₁ := by
      rw [← hJ₂, negDerivMomentIntegral_def]
      exact setIntegral_congr_fun measurableSet_Ioi fun E hE ↦ by
        dsimp [h]; rw [mul_left_comm, hE2 (mem_Ioi.mp hE)]
    have h2 : ∫ E in Ioi (0 : ℝ), E * h E = s * I₀ := by
      rw [← hJ₁, negDerivMomentIntegral_def]
      exact setIntegral_congr_fun measurableSet_Ioi fun E hE ↦ by
        dsimp [h]; rw [mul_left_comm, hE1 (mem_Ioi.mp hE)]
    have hadd1 := integral_add (μ := volume.restrict (Ioi (0 : ℝ)))
      (hh2.add (hh1.const_mul (-2 * c))) (hh0.const_mul (c ^ 2))
    have hadd2 := integral_add (μ := volume.restrict (Ioi (0 : ℝ))) hh2 (hh1.const_mul (-2 * c))
    simp only [Pi.add_apply] at hadd1 hadd2
    calc ∫ E in Ioi (0 : ℝ), g E
        = ∫ E in Ioi (0 : ℝ), ((E ^ 2 * h E + (-2 * c) * (E * h E)) + c ^ 2 * h E) :=
          setIntegral_congr_fun measurableSet_Ioi fun E _ ↦ hg_eq E
      _ = (∫ E in Ioi (0 : ℝ), E ^ 2 * h E) + (-2 * c) * (∫ E in Ioi (0 : ℝ), E * h E) +
          c ^ 2 * (∫ E in Ioi (0 : ℝ), h E) := by
          rw [hadd1, hadd2, integral_const_mul, integral_const_mul]
      _ = (s + 1) * I₁ - 2 * c * (s * I₀) + c ^ 2 * J₀ := by
          rw [h1, h2]; change (s + 1) * I₁ + -2 * c * (s * I₀) + c ^ 2 * J₀ = _; ring
  have hg_pos : 0 < ∫ E in Ioi (0 : ℝ), g E := by
    have hnn : ∀ E ∈ Ioi (0 : ℝ), 0 ≤ g E := fun E hE ↦ mul_nonneg (sq_nonneg _)
      (mul_pos (negDeriv_nOfPhi_pos (hgamma.mono (by linarith [mem_Ioi.mp hE])))
        (Real.rpow_pos_of_pos (mem_Ioi.mp hE) _)).le
    have hsub : Ioi (max 0 c) ⊆ Function.support g ∩ Ioi 0 := fun E hE ↦ by
      have hE0 : 0 < E := lt_of_le_of_lt (le_max_left 0 c) (mem_Ioi.mp hE)
      have hEc : c < E := lt_of_le_of_lt (le_max_right 0 c) (mem_Ioi.mp hE)
      exact ⟨Function.mem_support.mpr (mul_pos (sq_pos_of_pos (sub_pos.mpr hEc))
        (mul_pos (negDeriv_nOfPhi_pos (hgamma.mono (by linarith)))
          (Real.rpow_pos_of_pos hE0 _))).ne', hE0⟩
    exact (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi hnn) hg_int).mpr
      (lt_of_lt_of_le (by rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top) (measure_mono hsub))
  have hmul : J₀ * ((s + 1) * I₁ - 2 * c * (s * I₀) + c ^ 2 * J₀) =
      (s + 1) * I₁ * J₀ - s ^ 2 * I₀ ^ 2 := by dsimp [c]; field_simp [hJ₀_pos.ne']; ring
  rw [← hmul]; exact mul_pos hJ₀_pos (hg_val ▸ hg_pos)

end Papers.arxiv_2511_02546
