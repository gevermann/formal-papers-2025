module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Rajesh Hossain,
   Xiaoyuan Wang, "Pre-Schwarzian and Schwarzian norm Estimates for Robertson class",
   arXiv:2511.16702, https://arxiv.org/abs/2511.16702. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16702.Defs
public import Papers.arxiv_2511_16702.Extremals
public import Papers.arxiv_2511_16702.PreSchwarzianNorm

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Schwarzian Norm Estimates and Refutations for the Robertson Class

Formalizes the Schwarzian derivative representation, Möbius identity, formal refutations,
repaired upper bounds, sharp convex specialization, and candidate extremal computation for the
Robertson class $\mathcal{S}_\alpha$:

- `Papers.arxiv_2511_16702.schwarzian_eq_robertsonSchurMap`: exact Schwarzian formula in
  terms of `robertsonSchurMap α f`.
- `Papers.arxiv_2511_16702.norm_one_sub_exp_neg_I_mul_cos` and
  `Papers.arxiv_2511_16702.one_sub_norm_sq_psi_eq`: sharp modulus $|1 - e^{-i\alpha}\cos\alpha|
  = |\sin\alpha|$ and auxiliary Möbius identity.
- `Papers.arxiv_2511_16702.theorem_2_4_refuted`,
  `Papers.arxiv_2511_16702.theorem_2_4_norm_refuted`, and
  `Papers.arxiv_2511_16702.theorem_2_4_repaired_upper_bound`: formal disproof of the claimed
  bound $2\cos\alpha(2 - \cos\alpha)$ for every $\alpha \neq 0$ (even with $f''(0) = 0$) and the
  repaired upper bound $2\cos\alpha(1 + |\sin\alpha|)$.
- `Papers.arxiv_2511_16702.corollary_2_4` and `Papers.arxiv_2511_16702.corollary_2_4_sharp`:
  unconditional sharp bound $\|S_f\| \le 2$ for convex functions $\mathcal{S}_0$.
- `Papers.arxiv_2511_16702.example_2_1_schwarzianNorm`: exact Schwarzian norm
  $2\cos\alpha(2 - \cos\alpha)$ of `paperCandidateExtremal α`.
- `Papers.arxiv_2511_16702.theorem_2_5_refuted`,
  `Papers.arxiv_2511_16702.theorem_2_5_repaired`, and
  `Papers.arxiv_2511_16702.corollary_2_5_at_zero`: formal disproof and repaired $\gamma$-dependent
  pointwise Schwarzian bound, with specialization at $\alpha = 0$.
-/

public section

namespace Papers.arxiv_2511_16702

open Complex PaperLib Filter Metric Set Topology
open scoped Real

private lemma norm_exp_neg_I_mul'' (α : ℝ) : ‖Complex.exp (-(Complex.I * α))‖ = 1 := by
  rw [show -(Complex.I * (α : ℂ)) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (-α)

private lemma exp_neg_I_mul_re (α : ℝ) : (Complex.exp (-(Complex.I * α))).re = Real.cos α := by
  rw [show -(Complex.I * (α : ℂ)) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]

private lemma exp_neg_I_mul_im (α : ℝ) : (Complex.exp (-(Complex.I * α))).im = -Real.sin α := by
  rw [show -(Complex.I * (α : ℂ)) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I]
  simp [Complex.sin_ofReal_re, Complex.cos_ofReal_im]

/-! ### Exact Schwarzian representation and Möbius identities -/

/-- Exact Schwarzian derivative of $f \in \mathcal{S}_\alpha$ in terms of the associated Schur
function `robertsonSchurMap α f` on `Metric.ball (0 : ℂ) 1`. -/
theorem schwarzian_eq_robertsonSchurMap {α : ℝ}
    (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) {f : ℂ → ℂ} (hf : IsRobertson α f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    TauCeti.schwarzian f z =
      2 * Complex.exp (-(Complex.I * α)) * Real.cos α *
        (deriv (robertsonSchurMap α f) z +
          (1 - Complex.exp (-(Complex.I * α)) * Real.cos α) * robertsonSchurMap α f z ^ 2) /
        (1 - z * robertsonSchurMap α f z) ^ 2 := by
  have hana : AnalyticAt ℂ f z :=
    hf.isNormalizedAnalytic.differentiableOn.analyticAt (isOpen_ball.mem_nhds hz)
  have hne_df : deriv f z ≠ 0 := hf.isLocallyUnivalent.deriv_ne_zero hz
  rw [TauCeti.schwarzian_eq_deriv_logDeriv_deriv_sub hana hne_df]
  set φ : ℂ → ℂ := robertsonSchurMap α f
  set c : ℂ := Complex.exp (-(Complex.I * α)) * Real.cos α
  have hS := isSchurClass_iff.mp (isSchurClass_robertsonSchurMap hα hf)
  have hφ_deriv : HasDerivAt φ (deriv φ z) z :=
    (hS.1.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hne : (1 : ℂ) - z * φ z ≠ 0 := one_sub_mul_robertsonSchurMap_ne_zero hα hf hz
  have hlog : Set.EqOn (logDeriv (deriv f))
      (fun w ↦ 2 * c * φ w / (1 - w * φ w)) (Metric.ball 0 1) := by
    intro w hw
    rw [logDeriv_apply, ← Complex.preSchwarzian_apply,
      preSchwarzian_eq_robertsonSchurMap hα hf hw]
    dsimp only [c, φ]
    ring
  have hderiv_log : deriv (logDeriv (deriv f)) z =
      2 * c * (deriv φ z + φ z ^ 2) / (1 - z * φ z) ^ 2 := by
    rw [(hlog.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]
    have hnum : HasDerivAt (fun w ↦ 2 * c * φ w) (2 * c * deriv φ z) z :=
      hφ_deriv.const_mul (2 * c)
    have hden : HasDerivAt (fun w ↦ 1 - w * φ w) (-(1 * φ z + z * deriv φ z)) z := by
      simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub ((hasDerivAt_id z).fun_mul hφ_deriv)
    have hq := (hnum.fun_div hden hne).deriv
    rw [hq]
    field_simp [hne]
    ring
  rw [hderiv_log, hlog hz]
  field_simp [hne]
  ring

/-- Exact modulus identity `‖1 - exp (-I * α) * cos α‖ = |sin α|` for all real $\alpha$. -/
theorem norm_one_sub_exp_neg_I_mul_cos (α : ℝ) :
    ‖(1 : ℂ) - Complex.exp (-(Complex.I * α)) * Real.cos α‖ = |Real.sin α| := by
  have hsq : ‖(1 : ℂ) - Complex.exp (-(Complex.I * α)) * Real.cos α‖ ^ 2 = |Real.sin α| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq_abs]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, exp_neg_I_mul_re, exp_neg_I_mul_im,
      mul_zero, sub_zero, zero_sub]
    have hsc := Real.sin_sq_add_cos_sq α
    nlinarith
  nlinarith [norm_nonneg ((1 : ℂ) - Complex.exp (-(Complex.I * α)) * Real.cos α),
    abs_nonneg (Real.sin α)]

/-- Auxiliary Möbius identity for `‖z‖ < 1` and `‖w‖ < 1`:
`1 - ‖(starRingEnd ℂ z - w) / (1 - z * w)‖ ^ 2 = (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - z * w‖ ^ 2`.
-/
theorem one_sub_norm_sq_psi_eq {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    1 - ‖(starRingEnd ℂ z - w) / (1 - z * w)‖ ^ 2 =
      (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - z * w‖ ^ 2 := by
  have hne : (1 : ℂ) - z * w ≠ 0 := by
    intro h0
    have hlt : ‖z * w‖ < 1 := by
      rw [norm_mul]
      nlinarith [norm_nonneg z, norm_nonneg w]
    have heq : z * w = 1 := (sub_eq_zero.mp h0).symm
    rw [heq, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hD_pos : 0 < ‖(1 : ℂ) - z * w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hid := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub w (starRingEnd ℂ z)
  simp only [RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.norm_conj] at hid
  have hnorm_symm : ‖w - starRingEnd ℂ z‖ = ‖starRingEnd ℂ z - w‖ := norm_sub_rev _ _
  rw [hnorm_symm] at hid
  rw [norm_div, div_pow, one_sub_div hD_pos.ne', hid]

/-! ### Repaired pointwise Schwarzian bound (depending on `γ = ‖f''(0)‖ / (2 * cos α)`) -/

/-- Repaired pointwise Schwarzian bound for $f \in \mathcal{S}_\alpha$ with
$\gamma = |f''(0)| / (2\cos\alpha) < 1$:
`(1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖ ≤ 2 * cos α * (1 + |sin α| * ((1 + γ) / (1 - γ)))`.
-/
theorem theorem_2_5_repaired {α : ℝ}
    (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) {f : ℂ → ℂ} (hf : IsRobertson α f)
    {γ : ℝ} (hγ_def : γ = ‖deriv (deriv f) 0‖ / (2 * Real.cos α)) (hγ : γ < 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖ ≤
      2 * Real.cos α * (1 + |Real.sin α| * ((1 + γ) / (1 - γ))) := by
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo hα
  set φ : ℂ → ℂ := robertsonSchurMap α f
  have hS := isSchurClass_iff.mp (isSchurClass_robertsonSchurMap hα hf)
  have hφ0_norm : ‖φ 0‖ = γ := by
    rw [hγ_def]
    exact norm_robertsonSchurMap_zero hα hf.isNormalizedAnalytic
  have hγ_nonneg : 0 ≤ γ := by rw [← hφ0_norm]; exact norm_nonneg _
  have hmaps : Set.MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1) := by
    intro w hw
    rw [mem_ball_zero_iff]
    exact norm_robertsonSchurMap_lt_one_of_zero hα hf (by rw [hφ0_norm]; exact hγ) hw
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hφz1 : ‖φ z‖ < 1 := mem_ball_zero_iff.mp (hmaps hz)
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz1
  have h1φ_pos : 0 < 1 - ‖φ z‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hφz1
  have hne : (1 : ℂ) - z * φ z ≠ 0 := one_sub_mul_robertsonSchurMap_ne_zero hα hf hz
  have hden_pos : 0 < ‖(1 : ℂ) - z * φ z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hsp : ‖deriv φ z‖ ≤ (1 - ‖φ z‖ ^ 2) / (1 - ‖z‖ ^ 2) := by
    have hle := TauCeti.norm_deriv_div_one_sub_norm_sq_le hS.1 hmaps hz
    have hmul := (div_le_div_iff₀ h1φ_pos h1z_pos).mp hle
    exact (le_div_iff₀ h1z_pos).mpr (by linarith)
  have hpsi := one_sub_norm_sq_psi_eq hz1 hφz1
  have hpsi_le : (1 - ‖φ z‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖(1 : ℂ) - z * φ z‖ ^ 2 ≤ 1 := by
    rw [← hpsi]
    linarith [sq_nonneg ‖(starRingEnd ℂ z - φ z) / (1 - z * φ z)‖]
  have hpsi_pos : 0 < (1 - ‖φ z‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖(1 : ℂ) - z * φ z‖ ^ 2 := by
    positivity
  have hlemA := lemma_A_carrasco_hernandez hS.1 hmaps hz
  rw [hφ0_norm] at hlemA
  have h1γ2_pos : 0 < 1 - γ ^ 2 := by nlinarith
  have hterm2 : (1 - ‖z‖ ^ 2) * (‖φ z‖ ^ 2 / (1 - ‖φ z‖ ^ 2)) ≤ (1 + γ) / (1 - γ) := by
    have h1 : (1 - ‖z‖ ^ 2) * (‖φ z‖ ^ 2 / (1 - ‖φ z‖ ^ 2)) ≤
        (1 - ‖z‖ ^ 2) * ((γ + ‖z‖) ^ 2 / ((1 - γ ^ 2) * (1 - ‖z‖ ^ 2))) :=
      mul_le_mul_of_nonneg_left hlemA h1z_pos.le
    have h2 : (1 - ‖z‖ ^ 2) * ((γ + ‖z‖) ^ 2 / ((1 - γ ^ 2) * (1 - ‖z‖ ^ 2))) =
        (γ + ‖z‖) ^ 2 / (1 - γ ^ 2) := by
      field_simp [h1z_pos.ne', h1γ2_pos.ne']
    have h3 : (γ + ‖z‖) ^ 2 / (1 - γ ^ 2) ≤ (1 + γ) ^ 2 / (1 - γ ^ 2) := by
      apply div_le_div_of_nonneg_right _ h1γ2_pos.le
      nlinarith [norm_nonneg z]
    have h4 : (1 + γ) ^ 2 / (1 - γ ^ 2) = (1 + γ) / (1 - γ) := by
      have h1m : 1 - γ ≠ 0 := by linarith
      have h1p : 1 + γ ≠ 0 := by linarith
      have hfac : 1 - γ ^ 2 = (1 - γ) * (1 + γ) := by ring
      rw [hfac, sq, mul_div_mul_right _ _ h1p]
    linarith
  have hS_norm : (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖ =
      2 * Real.cos α * ((1 - ‖z‖ ^ 2) ^ 2 / ‖(1 : ℂ) - z * φ z‖ ^ 2) *
        ‖deriv φ z + (1 - Complex.exp (-(Complex.I * α)) * Real.cos α) * φ z ^ 2‖ := by
    rw [schwarzian_eq_robertsonSchurMap hα hf hz, norm_div, norm_mul, norm_mul, norm_mul,
      Complex.norm_ofNat, norm_exp_neg_I_mul'', mul_one, Complex.norm_real,
      Real.norm_of_nonneg hcos.le, norm_pow]
    ring
  rw [hS_norm]
  have htri : ‖deriv φ z + (1 - Complex.exp (-(Complex.I * α)) * Real.cos α) * φ z ^ 2‖ ≤
      (1 - ‖φ z‖ ^ 2) / (1 - ‖z‖ ^ 2) + |Real.sin α| * ‖φ z‖ ^ 2 := by
    have h1 := norm_add_le (deriv φ z)
      ((1 - Complex.exp (-(Complex.I * α)) * Real.cos α) * φ z ^ 2)
    rw [norm_mul, norm_one_sub_exp_neg_I_mul_cos, norm_pow] at h1
    linarith
  have hfac_eq : (1 - ‖z‖ ^ 2) ^ 2 / ‖(1 : ℂ) - z * φ z‖ ^ 2 *
      ((1 - ‖φ z‖ ^ 2) / (1 - ‖z‖ ^ 2) + |Real.sin α| * ‖φ z‖ ^ 2) =
      ((1 - ‖φ z‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖(1 : ℂ) - z * φ z‖ ^ 2) *
        (1 + |Real.sin α| * ((1 - ‖z‖ ^ 2) * (‖φ z‖ ^ 2 / (1 - ‖φ z‖ ^ 2)))) := by
    field_simp [h1z_pos.ne', h1φ_pos.ne', hden_pos.ne']
  have hnonneg_fac : 0 ≤ 2 * Real.cos α * ((1 - ‖z‖ ^ 2) ^ 2 / ‖(1 : ℂ) - z * φ z‖ ^ 2) := by
    positivity
  calc 2 * Real.cos α * ((1 - ‖z‖ ^ 2) ^ 2 / ‖(1 : ℂ) - z * φ z‖ ^ 2) *
          ‖deriv φ z + (1 - Complex.exp (-(Complex.I * α)) * Real.cos α) * φ z ^ 2‖
      ≤ 2 * Real.cos α * ((1 - ‖z‖ ^ 2) ^ 2 / ‖(1 : ℂ) - z * φ z‖ ^ 2) *
          ((1 - ‖φ z‖ ^ 2) / (1 - ‖z‖ ^ 2) + |Real.sin α| * ‖φ z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left htri hnonneg_fac
    _ = 2 * Real.cos α *
          (((1 - ‖φ z‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖(1 : ℂ) - z * φ z‖ ^ 2) *
            (1 + |Real.sin α| * ((1 - ‖z‖ ^ 2) * (‖φ z‖ ^ 2 / (1 - ‖φ z‖ ^ 2))))) := by
          rw [mul_assoc, hfac_eq]
    _ ≤ 2 * Real.cos α *
          (1 * (1 + |Real.sin α| * ((1 + γ) / (1 - γ)))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hinner_nonneg :
              0 ≤ 1 + |Real.sin α| * ((1 - ‖z‖ ^ 2) * (‖φ z‖ ^ 2 / (1 - ‖φ z‖ ^ 2))) := by
            positivity
          have hinner_le :
              1 + |Real.sin α| * ((1 - ‖z‖ ^ 2) * (‖φ z‖ ^ 2 / (1 - ‖φ z‖ ^ 2))) ≤
                1 + |Real.sin α| * ((1 + γ) / (1 - γ)) := by
            have := mul_le_mul_of_nonneg_left hterm2 (abs_nonneg (Real.sin α))
            linarith
          exact mul_le_mul hpsi_le hinner_le hinner_nonneg zero_le_one
    _ = 2 * Real.cos α * (1 + |Real.sin α| * ((1 + γ) / (1 - γ))) := by ring

/-! ### Repaired upper bound and formal refutations for Theorem 2.4 & Theorem 2.5 -/

/-- Repaired Schwarzian norm upper bound for $f \in \mathcal{S}_\alpha$ with $f''(0) = 0$:
`‖S_f‖ ≤ 2 * cos α * (1 + |sin α|)`. -/
theorem theorem_2_4_repaired_upper_bound {α : ℝ}
    (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) {f : ℂ → ℂ} (hf : IsRobertson α f)
    (h0 : deriv (deriv f) 0 = 0) :
    IsSchwarzianBoundedBy f (2 * Real.cos α * (1 + |Real.sin α|)) ∧
      schwarzianNorm f ≤ 2 * Real.cos α * (1 + |Real.sin α|) := by
  have hbd : IsSchwarzianBoundedBy f (2 * Real.cos α * (1 + |Real.sin α|)) := by
    rw [isSchwarzianBoundedBy_iff]
    intro z hz
    have hγ_def : (0 : ℝ) = ‖deriv (deriv f) 0‖ / (2 * Real.cos α) := by
      rw [h0, norm_zero, zero_div]
    have h := theorem_2_5_repaired hα hf hγ_def one_pos hz
    simpa using h
  exact ⟨hbd, hbd.schwarzianNorm_le⟩

/-- Formal disproof of the claimed Schwarzian bound $2\cos\alpha(2 - \cos\alpha)$:
for every $\alpha \in (-\pi/2, \pi/2)$ with $\alpha \neq 0$, there exist $f \in \mathcal{S}_\alpha$
with $f''(0) = 0$ (namely `robertsonOddExtremal α 1`) and $z \in \mathbb{D}$ violating the bound
strictly. -/
theorem theorem_2_4_refuted {α : ℝ}
    (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hα0 : α ≠ 0) :
    ∃ f : ℂ → ℂ, IsRobertson α f ∧ deriv (deriv f) 0 = 0 ∧
      ∃ z ∈ Metric.ball (0 : ℂ) 1,
        2 * Real.cos α * (2 - Real.cos α) < (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖ := by
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo hα
  have hsin_ne : Real.sin α ≠ 0 := by
    rcases lt_or_gt_of_ne hα0 with hneg | hpos
    · have h1 : 0 < Real.sin (-α) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hα.1, Real.pi_pos])
      rw [Real.sin_neg] at h1
      linarith
    · exact (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [hα.2, Real.pi_pos])).ne'
  have hcos_lt : Real.cos α < 1 := by
    have hsc := Real.sin_sq_add_cos_sq α
    have hsin2 : 0 < Real.sin α ^ 2 := sq_pos_of_ne_zero hsin_ne
    nlinarith
  have h1 : ‖(1 : ℂ)‖ ≤ 1 := by simp
  refine ⟨robertsonOddExtremal α 1, isRobertson_robertsonOddExtremal hα h1,
    deriv_deriv_robertsonOddExtremal_zero h1, ?_⟩
  set c : ℝ := Real.cos α
  set t : ℝ := (2 + c) / (2 * (1 + c))
  have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
  have ht_lt : t < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  set r : ℝ := Real.sqrt t
  have hr_pos : 0 < r := Real.sqrt_pos.mpr ht_pos
  have hr_sq : r ^ 2 = t := Real.sq_sqrt ht_pos.le
  have hr_lt : r < 1 := by nlinarith
  have hz : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    exact hr_lt
  refine ⟨(r : ℂ), hz, ?_⟩
  have hval : (1 - ‖(r : ℂ)‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian (robertsonOddExtremal α 1) (r : ℂ)‖ =
      2 * c * ‖(1 : ℂ) + (1 - Complex.exp (-(Complex.I * α)) * (c : ℂ)) * (r : ℂ) ^ 2‖ := by
    rw [schwarzian_robertsonOddExtremal h1 hz, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      one_mul, mul_one, mul_one, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      norm_exp_neg_I_mul'', mul_one, Complex.norm_real, Real.norm_of_nonneg hcos.le, norm_pow]
    have h1r2 : ‖(1 : ℂ) - (r : ℂ) ^ 2‖ = 1 - r ^ 2 := by
      rw [show (1 : ℂ) - (r : ℂ) ^ 2 = ((1 - r ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]
    rw [h1r2]
    have hne : (1 - r ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (by nlinarith)
    exact mul_div_cancel₀ _ hne
  rw [hval]
  have hnorm_sq : ‖(1 : ℂ) + (1 - Complex.exp (-(Complex.I * α)) * (c : ℂ)) * (r : ℂ) ^ 2‖ ^ 2 =
      1 + 2 * Real.sin α ^ 2 * t + Real.sin α ^ 2 * t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hr2_re : ((r : ℂ) ^ 2).re = t := by
      rw [show (r : ℂ) ^ 2 = ((r ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re, hr_sq]
    have hr2_im : ((r : ℂ) ^ 2).im = 0 := by
      rw [show (r : ℂ) ^ 2 = ((r ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_im]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, Complex.mul_re,
      Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      exp_neg_I_mul_re, exp_neg_I_mul_im, hr2_re, hr2_im, mul_zero, sub_zero, zero_add, zero_sub]
    have hsc : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
    have h1c : 1 - Real.cos α * Real.cos α = Real.sin α ^ 2 := by nlinarith
    dsimp only [c]
    rw [h1c]
    linear_combination (Real.sin α ^ 2 * t ^ 2) * hsc
  have hstrict_sq : (2 - c) ^ 2 <
      ‖(1 : ℂ) + (1 - Complex.exp (-(Complex.I * α)) * (c : ℂ)) * (r : ℂ) ^ 2‖ ^ 2 := by
    rw [hnorm_sq]
    have hsc : Real.sin α ^ 2 = 1 - c ^ 2 := by linarith [Real.sin_sq_add_cos_sq α]
    rw [hsc]
    have h1t : 1 - t = c / (2 * (1 + c)) := by
      dsimp only [t]
      have h1c : 2 * (1 + c) ≠ 0 := by linarith
      field_simp [h1c]
      ring
    have hdiff_id : 1 + 2 * (1 - c ^ 2) * t + (1 - c ^ 2) * t ^ 2 - (2 - c) ^ 2 =
        4 * c * (1 - c) - (1 - c ^ 2) * (1 - t) * (3 + t) := by
      ring
    have hprod : (1 - c ^ 2) * (1 - t) = c * (1 - c) / 2 := by
      rw [h1t]
      have h1c : 1 + c ≠ 0 := by linarith
      field_simp [h1c]
      ring
    have hbound : (1 - c ^ 2) * (1 - t) * (3 + t) < 4 * c * (1 - c) := by
      rw [hprod]
      have hpos_cc : 0 < c * (1 - c) := mul_pos hcos (by linarith)
      nlinarith
    linarith
  have hstrict : 2 - c <
      ‖(1 : ℂ) + (1 - Complex.exp (-(Complex.I * α)) * (c : ℂ)) * (r : ℂ) ^ 2‖ := by
    nlinarith [norm_nonneg ((1 : ℂ) + (1 - Complex.exp (-(Complex.I * α)) * (c : ℂ)) * (r : ℂ) ^ 2)]
  nlinarith

/-- Norm-level formal disproof of the claimed Schwarzian norm bound
$2\cos\alpha(2 - \cos\alpha)$ for every $\alpha \in (-\pi/2, \pi/2) \setminus \{0\}$. -/
theorem theorem_2_4_norm_refuted {α : ℝ}
    (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hα0 : α ≠ 0) :
    ∃ f : ℂ → ℂ, IsRobertson α f ∧ deriv (deriv f) 0 = 0 ∧ HasFiniteSchwarzianNorm f ∧
      2 * Real.cos α * (2 - Real.cos α) < schwarzianNorm f := by
  obtain ⟨f, hf, h0, z, hz, hlt⟩ := theorem_2_4_refuted hα hα0
  have hfin : HasFiniteSchwarzianNorm f :=
    (theorem_2_4_repaired_upper_bound hα hf h0).1.hasFiniteSchwarzianNorm
  exact ⟨f, hf, h0, hfin, lt_of_lt_of_le hlt (le_schwarzianNorm_of_mem_ball hfin hz)⟩

/-- Formal disproof of the claimed $\gamma$-dependent pointwise Schwarzian bound for every
$\alpha \in (-\pi/2, \pi/2) \setminus \{0\}$ (with $\gamma = 0$). -/
theorem theorem_2_5_refuted {α : ℝ}
    (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hα0 : α ≠ 0) :
    ∃ f : ℂ → ℂ, ∃ γ : ℝ, IsRobertson α f ∧
      γ = ‖deriv (deriv f) 0‖ / (2 * Real.cos α) ∧ γ = 0 ∧ 0 ≤ γ ∧ γ < 1 ∧
      ∃ z ∈ Metric.ball (0 : ℂ) 1,
        2 * Real.cos α * (1 + (1 - Real.cos α) * ((1 + γ) / (1 - γ))) <
          (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖ := by
  obtain ⟨f, hf, h0, z, hz, hlt⟩ := theorem_2_4_refuted hα hα0
  refine ⟨f, 0, hf, by rw [h0, norm_zero, zero_div], rfl, le_rfl, one_pos, z, hz, ?_⟩
  have hsimp : 2 * Real.cos α * (1 + (1 - Real.cos α) * ((1 + (0 : ℝ)) / (1 - (0 : ℝ)))) =
      2 * Real.cos α * (2 - Real.cos α) := by ring
  rw [hsimp]
  exact hlt

/-! ### Exact Schwarzian norm of `paperCandidateExtremal α` (Example 2.1) -/

/-- Exact Schwarzian norm of the candidate family `paperCandidateExtremal α` for every
$\alpha \in (-\pi/2, \pi/2)$: `schwarzianNorm (paperCandidateExtremal α) = 2 * cos α * (2 - cos α)`.
-/
theorem example_2_1_schwarzianNorm {α : ℝ}
    (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    IsSchwarzianBoundedBy (paperCandidateExtremal α) (2 * Real.cos α * (2 - Real.cos α)) ∧
      schwarzianNorm (paperCandidateExtremal α) = 2 * Real.cos α * (2 - Real.cos α) := by
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo hα
  have hcos_le : Real.cos α ≤ 1 := Real.cos_le_one α
  have hbd : IsSchwarzianBoundedBy (paperCandidateExtremal α)
      (2 * Real.cos α * (2 - Real.cos α)) := by
    rw [isSchwarzianBoundedBy_iff]
    intro z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz1
    have hden_ge : 1 - ‖z‖ ^ 2 ≤ ‖(1 : ℂ) - z ^ 2‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (z ^ 2)
      simpa [norm_pow] using h
    have hden_sq : (1 - ‖z‖ ^ 2) ^ 2 ≤ ‖(1 : ℂ) - z ^ 2‖ ^ 2 := by
      nlinarith [norm_nonneg ((1 : ℂ) - z ^ 2)]
    have hnum_le : ‖(1 : ℂ) + (1 - (Real.cos α : ℂ)) * z ^ 2‖ ≤ 2 - Real.cos α := by
      calc ‖(1 : ℂ) + (1 - (Real.cos α : ℂ)) * z ^ 2‖
          ≤ ‖(1 : ℂ)‖ + ‖(1 - (Real.cos α : ℂ)) * z ^ 2‖ := norm_add_le _ _
        _ = 1 + (1 - Real.cos α) * ‖z‖ ^ 2 := by
              rw [norm_one, norm_mul, norm_pow,
                show (1 : ℂ) - (Real.cos α : ℂ) = ((1 - Real.cos α : ℝ) : ℂ) by push_cast; ring,
                Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        _ ≤ 2 - Real.cos α := by nlinarith [norm_nonneg z]
    rw [schwarzian_paperCandidateExtremal α hz, norm_div, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg hcos.le, norm_pow]
    have hdiv : 2 * Real.cos α * ‖(1 : ℂ) + (1 - (Real.cos α : ℂ)) * z ^ 2‖ /
        ‖(1 : ℂ) - z ^ 2‖ ^ 2 ≤ 2 * Real.cos α * (2 - Real.cos α) / (1 - ‖z‖ ^ 2) ^ 2 := by
      exact div_le_div₀ (mul_nonneg (by positivity) (by linarith))
        (mul_le_mul_of_nonneg_left hnum_le (by positivity)) (sq_pos_of_pos h1z_pos) hden_sq
    calc (1 - ‖z‖ ^ 2) ^ 2 *
            (2 * Real.cos α * ‖(1 : ℂ) + (1 - (Real.cos α : ℂ)) * z ^ 2‖ /
              ‖(1 : ℂ) - z ^ 2‖ ^ 2)
        ≤ (1 - ‖z‖ ^ 2) ^ 2 * (2 * Real.cos α * (2 - Real.cos α) / (1 - ‖z‖ ^ 2) ^ 2) :=
            mul_le_mul_of_nonneg_left hdiv (sq_nonneg _)
      _ = 2 * Real.cos α * (2 - Real.cos α) :=
            mul_div_cancel₀ _ (sq_pos_of_pos h1z_pos).ne'
  refine ⟨hbd, le_antisymm hbd.schwarzianNorm_le ?_⟩
  have hfin : HasFiniteSchwarzianNorm (paperCandidateExtremal α) := hbd.hasFiniteSchwarzianNorm
  set s : ℝ := schwarzianNorm (paperCandidateExtremal α)
  have h0_le : 2 * Real.cos α ≤ s := by
    have h0 := le_schwarzianNorm_of_mem_ball hfin (mem_ball_self one_pos)
    rw [schwarzian_paperCandidateExtremal α (mem_ball_self one_pos)] at h0
    simp only [norm_zero, zero_pow two_ne_zero, sub_zero, one_pow, one_mul, mul_zero, add_zero,
      mul_one, div_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hcos.le] at h0
    exact h0
  rcases eq_or_lt_of_le hcos_le with hcos1 | hcos_lt
  · rw [hcos1]; linarith
  by_contra hlt
  push Not at hlt
  set d : ℝ := (2 * Real.cos α * (2 - Real.cos α) - s) / (4 * Real.cos α * (1 - Real.cos α))
  have hd_pos : 0 < d := div_pos (by linarith) (by nlinarith)
  have hd_le : d ≤ 1 / 2 := by
    dsimp only [d]
    rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
    nlinarith
  set t : ℝ := 1 - d
  have ht_pos : 0 < t := by dsimp only [t]; linarith
  have ht_lt : t < 1 := by dsimp only [t]; linarith
  set r : ℝ := Real.sqrt t
  have hr_pos : 0 < r := Real.sqrt_pos.mpr ht_pos
  have hr_sq : r ^ 2 = t := Real.sq_sqrt ht_pos.le
  have hr_lt : r < 1 := by nlinarith
  have hz : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    exact hr_lt
  have hle_s := le_schwarzianNorm_of_mem_ball hfin hz
  rw [schwarzian_paperCandidateExtremal α hz, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
    norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg hcos.le, norm_pow] at hle_s
  have hnum_r : ‖(1 : ℂ) + (1 - (Real.cos α : ℂ)) * (r : ℂ) ^ 2‖ =
      1 + (1 - Real.cos α) * r ^ 2 := by
    rw [show (1 : ℂ) + (1 - (Real.cos α : ℂ)) * (r : ℂ) ^ 2 =
        ((1 + (1 - Real.cos α) * r ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]
  have hden_r : ‖(1 : ℂ) - (r : ℂ) ^ 2‖ = 1 - r ^ 2 := by
    rw [show (1 : ℂ) - (r : ℂ) ^ 2 = ((1 - r ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]
  rw [hnum_r, hden_r] at hle_s
  have hne : (1 - r ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (by nlinarith)
  have hsimp : (1 - r ^ 2) ^ 2 * (2 * Real.cos α * (1 + (1 - Real.cos α) * r ^ 2) /
      (1 - r ^ 2) ^ 2) = 2 * Real.cos α * (1 + (1 - Real.cos α) * t) := by
    rw [mul_div_cancel₀ _ hne, hr_sq]
  rw [hsimp] at hle_s
  have hd_eq : d * (4 * Real.cos α * (1 - Real.cos α)) =
      2 * Real.cos α * (2 - Real.cos α) - s :=
    div_mul_cancel₀ _ (by nlinarith)
  have hgt : s < 2 * Real.cos α * (1 + (1 - Real.cos α) * t) := by
    dsimp only [t]
    nlinarith
  linarith

/-! ### Convex specialization ($\alpha = 0$): Corollary 2.4 & Corollary 2.5 -/

/-- Unconditional sharp Schwarzian norm bound for all convex functions $f \in \mathcal{S}_0$
(without assuming $f''(0) = 0$): `‖S_f‖ ≤ 2`. -/
theorem corollary_2_4 {f : ℂ → ℂ} (hf : IsRobertson 0 f) :
    IsSchwarzianBoundedBy f 2 ∧ schwarzianNorm f ≤ 2 := by
  have hIoo : (0 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [Real.pi_pos]
  set φ : ℂ → ℂ := robertsonSchurMap 0 f
  have hS := isSchurClass_iff.mp (isSchurClass_robertsonSchurMap hIoo hf)
  have hbd : IsSchwarzianBoundedBy f 2 := by
    rw [isSchwarzianBoundedBy_iff]
    intro z hz
    by_cases h0 : ‖φ 0‖ < 1
    · have hγ_def : ‖φ 0‖ = ‖deriv (deriv f) 0‖ / (2 * Real.cos 0) :=
        norm_robertsonSchurMap_zero hIoo hf.isNormalizedAnalytic
      have h := theorem_2_5_repaired hIoo hf hγ_def h0 hz
      simpa [Real.cos_zero, Real.sin_zero] using h
    · have h0_eq : ‖φ 0‖ = 1 := le_antisymm (hS.2 0 (mem_ball_self one_pos)) (not_lt.mp h0)
      have hmax : IsMaxOn (norm ∘ φ) (Metric.ball 0 1) 0 := by
        intro w hw
        change ‖φ w‖ ≤ ‖φ 0‖
        rw [h0_eq]
        exact hS.2 w hw
      have hconst : Set.EqOn φ (fun _ ↦ φ 0) (Metric.ball 0 1) :=
        Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
          isOpen_ball hS.1 (mem_ball_self one_pos) hmax
      have hdφ : deriv φ z = 0 := by
        rw [(hconst.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq, deriv_const]
      have hSz : TauCeti.schwarzian f z = 0 := by
        rw [schwarzian_eq_robertsonSchurMap hIoo hf hz]
        change 2 * Complex.exp (-(Complex.I * (0 : ℝ))) * Real.cos 0 *
            (deriv φ z + (1 - Complex.exp (-(Complex.I * (0 : ℝ))) * Real.cos 0) * φ z ^ 2) /
            (1 - z * φ z) ^ 2 = 0
        rw [hdφ]
        simp [Real.cos_zero]
      rw [hSz, norm_zero, mul_zero]
      norm_num
  exact ⟨hbd, hbd.schwarzianNorm_le⟩

/-- Sharpness of the convex Schwarzian norm bound `‖S_f‖ ≤ 2` via `paperCandidateExtremal 0`. -/
theorem corollary_2_4_sharp :
    IsRobertson 0 (paperCandidateExtremal 0) ∧ schwarzianNorm (paperCandidateExtremal 0) = 2 := by
  have hIoo : (0 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [Real.pi_pos]
  refine ⟨corollary_2_3_repaired_sharp.1, ?_⟩
  have h := (example_2_1_schwarzianNorm hIoo).2
  norm_num [Real.cos_zero] at h
  exact h

/-- Pointwise Schwarzian bound at $\alpha = 0$: for every convex $f \in \mathcal{S}_0$
and $z \in \mathbb{D}$, `(1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖ ≤ 2`. -/
theorem corollary_2_5_at_zero {f : ℂ → ℂ} (hf : IsRobertson 0 f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖ ≤ 2 :=
  (isSchwarzianBoundedBy_iff.mp (corollary_2_4 hf).1) z hz

end Papers.arxiv_2511_16702
