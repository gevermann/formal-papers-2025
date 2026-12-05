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

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic

/-!
# Pre-Schwarzian Norm Estimates for the Robertson Class

Formalizes Lemma A (Carrasco–Hernández), Theorem 2.3 (pre-Schwarzian norm estimates for
$\mathcal{S}_\alpha$), and Corollary 2.3 (the convex case $\alpha = 0$), including:

- `Papers.arxiv_2511_16702.lemma_A_carrasco_hernandez` and
  `Papers.arxiv_2511_16702.lemma_A_weaker_denom`: Schwarz–Pick hyperbolic bound on
  $|\phi(z)|^2 / (1 - |\phi(z)|^2)$.
- `Papers.arxiv_2511_16702.theorem_2_3_literal_false`: formal disproof of the unconditioned
  bound $\|P_f\| \le 2 \cos \alpha$ without $f''(0) = 0$.
- `Papers.arxiv_2511_16702.theorem_2_3_repaired_bound` and
  `Papers.arxiv_2511_16702.theorem_2_3_repaired_sharp`: the sharp bound
  $\|P_f\| \le 2 \cos \alpha$ under $f''(0) = 0$, attained by `robertsonOddExtremal α 1`.
- `Papers.arxiv_2511_16702.theorem_2_3_general_bound` and
  `Papers.arxiv_2511_16702.theorem_2_3_general_sharp`: the unconditional sharp bound
  $\|P_f\| \le 4 \cos \alpha$ for all $f \in \mathcal{S}_\alpha$, attained by
  `robertsonExtremal α 1`.
- `Papers.arxiv_2511_16702.corollary_2_3_repaired` and
  `Papers.arxiv_2511_16702.corollary_2_3_repaired_sharp`: the convex specialization $\alpha = 0$
  with $f''(0) = 0$, attained by `paperCandidateExtremal 0`.
- `Papers.arxiv_2511_16702.paperCandidateExtremal_not_isRobertson`: formal disproof showing
  the paper's candidate extremal $f_\alpha$ fails to belong to $\mathcal{S}_\alpha$ for every
  $\alpha \in (-\pi/2, \pi/2) \setminus \{0\}$.
-/

public section

namespace Papers.arxiv_2511_16702

open Complex PaperLib Filter Metric Set Topology
open scoped Real

/-! ### Lemma A (Carrasco–Hernández) -/

private lemma norm_exp_neg_I_mul' (α : ℝ) : ‖Complex.exp (-(Complex.I * α))‖ = 1 := by
  rw [show -(Complex.I * (α : ℂ)) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (-α)

private lemma norm_sq_one_add_conj_mul_sub_norm_sq_add (a u : ℂ) :
    ‖(1 : ℂ) + starRingEnd ℂ a * u‖ ^ 2 - ‖a + u‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖u‖ ^ 2) := by
  have h := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub (-u) a
  have h1 : (1 : ℂ) - starRingEnd ℂ a * (-u) = 1 + starRingEnd ℂ a * u := by ring
  have h2 : ‖-u - a‖ = ‖a + u‖ := by
    rw [show -u - a = -(a + u) by ring, norm_neg]
  rw [h1, h2, norm_neg] at h
  linarith

/-- Carrasco–Hernández (2023) Schwarz–Pick estimate (sharper denominator): for any analytic
self-map $\phi : \mathbb{D} \to \mathbb{D}$ and $z \in \mathbb{D}$,
`‖φ z‖ ^ 2 / (1 - ‖φ z‖ ^ 2) ≤ (‖φ 0‖ + ‖z‖) ^ 2 / ((1 - ‖φ 0‖ ^ 2) * (1 - ‖z‖ ^ 2))`. -/
theorem lemma_A_carrasco_hernandez {φ : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hmaps : Set.MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖φ z‖ ^ 2 / (1 - ‖φ z‖ ^ 2) ≤
      (‖φ 0‖ + ‖z‖) ^ 2 / ((1 - ‖φ 0‖ ^ 2) * (1 - ‖z‖ ^ 2)) := by
  set a : ℂ := φ 0
  set w : ℂ := φ z
  have ha : ‖a‖ < 1 := mem_ball_zero_iff.mp (hmaps (mem_ball_self one_pos))
  have hw : ‖w‖ < 1 := mem_ball_zero_iff.mp (hmaps hz)
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  set u : ℂ := (w - a) / (1 - starRingEnd ℂ a * w)
  have hph : ‖u‖ ≤ ‖z‖ := by
    have hle := TauCeti.pseudoHyperbolicExpr_map_le hdiff hmaps hz (mem_ball_self one_pos)
    rw [TauCeti.pseudoHyperbolicExpr_def, TauCeti.pseudoHyperbolicExpr_zero_right] at hle
    exact hle
  have hu1 : ‖u‖ < 1 := lt_of_le_of_lt hph hz1
  have hden_aw : (1 : ℂ) - starRingEnd ℂ a * w ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hw.le ha
  have hden_au : (1 : ℂ) + starRingEnd ℂ a * u ≠ 0 := by
    intro h0
    have hlt : ‖starRingEnd ℂ a * u‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      nlinarith [norm_nonneg a, norm_nonneg u]
    have heq : starRingEnd ℂ a * u = -1 := eq_neg_of_add_eq_zero_right h0
    rw [heq, norm_neg, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have h1a2 : (1 : ℂ) - starRingEnd ℂ a * a ≠ 0 := by
    have h := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one ha.le ha
    exact h
  have hw_eq : w = (a + u) / (1 + starRingEnd ℂ a * u) := by
    dsimp only [u]
    have hnum : a + (w - a) / (1 - starRingEnd ℂ a * w) =
        (1 - starRingEnd ℂ a * a) * w / (1 - starRingEnd ℂ a * w) := by
      rw [eq_div_iff hden_aw, add_mul, div_mul_cancel₀ _ hden_aw]
      ring
    have hden : 1 + starRingEnd ℂ a * ((w - a) / (1 - starRingEnd ℂ a * w)) =
        (1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * w) := by
      rw [mul_div_assoc', one_add_div hden_aw]
      congr 1
      ring
    rw [hnum, hden, div_div_div_cancel_right₀ hden_aw, mul_div_cancel_left₀ _ h1a2]
  have hD_pos : 0 < ‖(1 : ℂ) + starRingEnd ℂ a * u‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hden_au)
  have h1a_pos : 0 < 1 - ‖a‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha
  have h1u_pos : 0 < 1 - ‖u‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hu1
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz1
  have h1w_eq : 1 - ‖w‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖u‖ ^ 2) / ‖(1 : ℂ) + starRingEnd ℂ a * u‖ ^ 2 := by
    rw [hw_eq, norm_div, div_pow, ← norm_sq_one_add_conj_mul_sub_norm_sq_add a u,
      one_sub_div hD_pos.ne']
  have hratio : ‖w‖ ^ 2 / (1 - ‖w‖ ^ 2) =
      ‖a + u‖ ^ 2 / ((1 - ‖a‖ ^ 2) * (1 - ‖u‖ ^ 2)) := by
    rw [h1w_eq, hw_eq, norm_div, div_pow, div_div_div_cancel_right₀ hD_pos.ne']
  rw [hratio]
  have hnum_le : ‖a + u‖ ^ 2 ≤ (‖a‖ + ‖z‖) ^ 2 := by
    have h1 : ‖a + u‖ ≤ ‖a‖ + ‖z‖ := (norm_add_le a u).trans (by linarith)
    nlinarith [norm_nonneg (a + u), norm_nonneg a, norm_nonneg z]
  have hden_le : (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) ≤ (1 - ‖a‖ ^ 2) * (1 - ‖u‖ ^ 2) := by
    have hu_sq : ‖u‖ ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [norm_nonneg u, norm_nonneg z]
    exact mul_le_mul_of_nonneg_left (by linarith) h1a_pos.le
  exact div_le_div₀ (sq_nonneg _) hnum_le (mul_pos h1a_pos h1z_pos) hden_le

/-- Carrasco–Hernández (2023) Schwarz–Pick estimate (weaker $(1 - |\phi(0)|)^2$ denominator):
for any analytic self-map $\phi : \mathbb{D} \to \mathbb{D}$ and $z \in \mathbb{D}$,
`‖φ z‖ ^ 2 / (1 - ‖φ z‖ ^ 2) ≤ (‖φ 0‖ + ‖z‖) ^ 2 / ((1 - ‖φ 0‖) ^ 2 * (1 - ‖z‖ ^ 2))`. -/
theorem lemma_A_weaker_denom {φ : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hmaps : Set.MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖φ z‖ ^ 2 / (1 - ‖φ z‖ ^ 2) ≤
      (‖φ 0‖ + ‖z‖) ^ 2 / ((1 - ‖φ 0‖) ^ 2 * (1 - ‖z‖ ^ 2)) := by
  have ha : ‖φ 0‖ < 1 := mem_ball_zero_iff.mp (hmaps (mem_ball_self one_pos))
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz1
  have h1a_sq_pos : 0 < (1 - ‖φ 0‖) ^ 2 := sq_pos_of_pos (by linarith)
  have hden_le : (1 - ‖φ 0‖) ^ 2 * (1 - ‖z‖ ^ 2) ≤ (1 - ‖φ 0‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
    have hle : (1 - ‖φ 0‖) ^ 2 ≤ 1 - ‖φ 0‖ ^ 2 := by
      nlinarith [norm_nonneg (φ 0)]
    exact mul_le_mul_of_nonneg_right hle h1z_pos.le
  exact (lemma_A_carrasco_hernandez hdiff hmaps hz).trans
    (div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos h1a_sq_pos h1z_pos) hden_le)

/-! ### General pre-Schwarzian bound `4 * cos α` and sharpness -/

/-- Unconditional pre-Schwarzian norm bound for the full Robertson class $\mathcal{S}_\alpha$
(without assuming $f''(0) = 0$): `‖P_f‖ ≤ 4 * cos α`. -/
theorem theorem_2_3_general_bound {α : ℝ}
    (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) {f : ℂ → ℂ} (hf : IsRobertson α f) :
    Complex.IsPreSchwarzianBoundedBy f (4 * Real.cos α) ∧
      Complex.preSchwarzianNorm f ≤ 4 * Real.cos α := by
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo hα
  have hS := isSchurClass_iff.mp (isSchurClass_robertsonSchurMap hα hf)
  have hbd : Complex.IsPreSchwarzianBoundedBy f (4 * Real.cos α) := by
    rw [Complex.isPreSchwarzianBoundedBy_iff]
    intro z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hφ : ‖robertsonSchurMap α f z‖ ≤ 1 := hS.2 z hz
    have hden_ge : 1 - ‖z‖ ≤ ‖(1 : ℂ) - z * robertsonSchurMap α f z‖ := by
      have h1 : 1 - ‖z * robertsonSchurMap α f z‖ ≤ ‖(1 : ℂ) - z * robertsonSchurMap α f z‖ := by
        simpa using norm_sub_norm_le (1 : ℂ) (z * robertsonSchurMap α f z)
      have h2 : ‖z * robertsonSchurMap α f z‖ ≤ ‖z‖ := by
        rw [norm_mul]
        nlinarith [norm_nonneg z]
      linarith
    have hden_pos : 0 < 1 - ‖z‖ := by linarith
    have hden_norm_pos : 0 < ‖(1 : ℂ) - z * robertsonSchurMap α f z‖ :=
      lt_of_lt_of_le hden_pos hden_ge
    rw [preSchwarzian_eq_robertsonSchurMap hα hf hz, norm_div, norm_mul, norm_mul, norm_mul,
      Complex.norm_ofNat, norm_exp_neg_I_mul', Complex.norm_real,
      Real.norm_of_nonneg hcos.le, mul_one]
    have hdiv : 2 * Real.cos α * ‖robertsonSchurMap α f z‖ /
        ‖(1 : ℂ) - z * robertsonSchurMap α f z‖ ≤ 2 * Real.cos α / (1 - ‖z‖) := by
      have hnum : 2 * Real.cos α * ‖robertsonSchurMap α f z‖ ≤ 2 * Real.cos α := by
        nlinarith [norm_nonneg (robertsonSchurMap α f z)]
      exact div_le_div₀ (by positivity) hnum hden_pos hden_ge
    calc (1 - ‖z‖ ^ 2) * (2 * Real.cos α * ‖robertsonSchurMap α f z‖ /
            ‖(1 : ℂ) - z * robertsonSchurMap α f z‖)
        ≤ (1 - ‖z‖ ^ 2) * (2 * Real.cos α / (1 - ‖z‖)) :=
            mul_le_mul_of_nonneg_left hdiv (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz1).le
      _ = 2 * Real.cos α * (1 + ‖z‖) := by
            field_simp [hden_pos.ne']
            ring
      _ ≤ 4 * Real.cos α := by nlinarith
  exact ⟨hbd, hbd.preSchwarzianNorm_le⟩

/-- Exact pre-Schwarzian norm of `robertsonExtremal α ζ` for `‖ζ‖ = 1`:
`Complex.preSchwarzianNorm (robertsonExtremal α ζ) = 4 * Real.cos α`. -/
theorem preSchwarzianNorm_robertsonExtremal {α : ℝ}
    (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    Complex.preSchwarzianNorm (robertsonExtremal α ζ) = 4 * Real.cos α := by
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo hα
  have hf : IsRobertson α (robertsonExtremal α ζ) := isRobertson_robertsonExtremal hα hζ
  have hgen := theorem_2_3_general_bound hα hf
  refine le_antisymm hgen.2 ?_
  by_contra hlt
  push Not at hlt
  set s : ℝ := Complex.preSchwarzianNorm (robertsonExtremal α ζ)
  have hs_nonneg : 0 ≤ s := Complex.preSchwarzianNorm_nonneg _
  set δ : ℝ := (4 * Real.cos α - s) / (4 * Real.cos α)
  have hδ_pos : 0 < δ := div_pos (by linarith) (by positivity)
  have hδ_le : δ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  set r : ℝ := 1 - δ / 2
  have hr_pos : 0 < r := by dsimp only [r]; linarith
  have hr_lt : r < 1 := by dsimp only [r]; linarith
  set z : ℂ := (r : ℂ) * starRingEnd ℂ ζ
  have hz_norm : ‖z‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, Complex.norm_conj, hζ, mul_one]
  have hz : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hz_norm]; exact hr_lt
  have hζz : ζ * z = (r : ℂ) := by
    dsimp only [z]
    have hmul : ζ * starRingEnd ℂ ζ = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]
      norm_num
    linear_combination (r : ℂ) * hmul
  have hval : (1 - ‖z‖ ^ 2) * ‖Complex.preSchwarzian (robertsonExtremal α ζ) z‖ =
      2 * Real.cos α * (1 + r) := by
    rw [preSchwarzian_robertsonExtremal hζ hz, hζz, hz_norm, norm_div, norm_mul, norm_mul,
      norm_mul, Complex.norm_ofNat, hζ, mul_one, norm_exp_neg_I_mul', mul_one, Complex.norm_real,
      Real.norm_of_nonneg hcos.le]
    have h1r : ‖(1 : ℂ) - (r : ℂ)‖ = 1 - r := by
      rw [show (1 : ℂ) - (r : ℂ) = ((1 - r : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    rw [h1r]
    have hne : 1 - r ≠ 0 := by linarith
    field_simp [hne]
    ring
  have hle_s : (1 - ‖z‖ ^ 2) * ‖Complex.preSchwarzian (robertsonExtremal α ζ) z‖ ≤ s := by
    have hbdd : BddAbove ((fun w : ℂ ↦ (1 - ‖w‖ ^ 2) *
        ‖Complex.preSchwarzian (robertsonExtremal α ζ) w‖) '' Metric.ball 0 1) :=
      (Complex.hasFinitePreSchwarzianNorm_def _).mp hgen.1.hasFinitePreSchwarzianNorm
    rw [show s = sSup _ from Complex.preSchwarzianNorm_def _]
    exact le_csSup hbdd ⟨z, hz, rfl⟩
  rw [hval] at hle_s
  have hgt : s < 2 * Real.cos α * (1 + r) := by
    have hδ_eq : δ * (4 * Real.cos α) = 4 * Real.cos α - s := div_mul_cancel₀ _ (by positivity)
    dsimp only [r]
    nlinarith
  linarith

/-- Sharpness of the unconditional bound `4 * cos α` for $\mathcal{S}_\alpha$ via
`robertsonExtremal α 1`. -/
theorem theorem_2_3_general_sharp {α : ℝ}
    (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    IsRobertson α (robertsonExtremal α 1) ∧
      Complex.preSchwarzianNorm (robertsonExtremal α 1) = 4 * Real.cos α :=
  ⟨isRobertson_robertsonExtremal hα norm_one, preSchwarzianNorm_robertsonExtremal hα norm_one⟩

/-! ### Theorem 2.3 (literal disproof and repaired sharp bound under `f''(0) = 0`) -/

/-- Formal disproof of the unconditioned pre-Schwarzian bound `‖P_f‖ ≤ 2 * cos α` (without
$f''(0) = 0$): at $\alpha = 0$, `robertsonExtremal 0 1` lies in $\mathcal{S}_0$ yet has
pre-Schwarzian norm `4 > 2 = 2 * Real.cos 0`. -/
theorem theorem_2_3_literal_false :
    ∃ f : ℂ → ℂ, IsRobertson 0 f ∧ 2 * Real.cos 0 < Complex.preSchwarzianNorm f := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [Real.pi_pos]
  refine ⟨robertsonExtremal 0 1, isRobertson_robertsonExtremal h0 norm_one, ?_⟩
  rw [preSchwarzianNorm_robertsonExtremal h0 norm_one, Real.cos_zero]
  norm_num

/-- Sharp pre-Schwarzian norm bound for $\alpha \in (-\pi/2, \pi/2)$ and $f \in \mathcal{S}_\alpha$
satisfying $f''(0) = 0$: `‖P_f‖ ≤ 2 * cos α`. -/
theorem theorem_2_3_repaired_bound {α : ℝ}
    (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) {f : ℂ → ℂ} (hf : IsRobertson α f)
    (h0 : deriv (deriv f) 0 = 0) :
    Complex.IsPreSchwarzianBoundedBy f (2 * Real.cos α) ∧
      Complex.preSchwarzianNorm f ≤ 2 * Real.cos α := by
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo hα
  have hS := isSchurClass_iff.mp (isSchurClass_robertsonSchurMap hα hf)
  have hφ0 : robertsonSchurMap α f 0 = 0 := by
    rw [robertsonSchurMap_zero hf.isNormalizedAnalytic, h0, zero_div]
  have hmaps : Set.MapsTo (robertsonSchurMap α f) (Metric.ball 0 1) (Metric.ball 0 1) := by
    intro w hw
    rw [mem_ball_zero_iff]
    exact norm_robertsonSchurMap_lt_one_of_zero hα hf (by rw [hφ0, norm_zero]; exact one_pos) hw
  have hbd : Complex.IsPreSchwarzianBoundedBy f (2 * Real.cos α) := by
    rw [Complex.isPreSchwarzianBoundedBy_iff]
    intro z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hφ_le : ‖robertsonSchurMap α f z‖ ≤ ‖z‖ := by
      have hle := TauCeti.pseudoHyperbolicExpr_map_le hS.1 hmaps hz (mem_ball_self one_pos)
      rw [hφ0, TauCeti.pseudoHyperbolicExpr_zero_right,
        TauCeti.pseudoHyperbolicExpr_zero_right] at hle
      exact hle
    have hden_ge : 1 - ‖z‖ ^ 2 ≤ ‖(1 : ℂ) - z * robertsonSchurMap α f z‖ := by
      have h1 : 1 - ‖z * robertsonSchurMap α f z‖ ≤ ‖(1 : ℂ) - z * robertsonSchurMap α f z‖ := by
        simpa using norm_sub_norm_le (1 : ℂ) (z * robertsonSchurMap α f z)
      have h2 : ‖z * robertsonSchurMap α f z‖ ≤ ‖z‖ ^ 2 := by
        rw [norm_mul, sq]
        exact mul_le_mul_of_nonneg_left hφ_le (norm_nonneg z)
      linarith
    have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz1
    rw [preSchwarzian_eq_robertsonSchurMap hα hf hz, norm_div, norm_mul, norm_mul, norm_mul,
      Complex.norm_ofNat, norm_exp_neg_I_mul', Complex.norm_real,
      Real.norm_of_nonneg hcos.le, mul_one]
    have hdiv : 2 * Real.cos α * ‖robertsonSchurMap α f z‖ /
        ‖(1 : ℂ) - z * robertsonSchurMap α f z‖ ≤ 2 * Real.cos α * ‖z‖ / (1 - ‖z‖ ^ 2) := by
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left hφ_le (by positivity)) h1z_pos hden_ge
    calc (1 - ‖z‖ ^ 2) * (2 * Real.cos α * ‖robertsonSchurMap α f z‖ /
            ‖(1 : ℂ) - z * robertsonSchurMap α f z‖)
        ≤ (1 - ‖z‖ ^ 2) * (2 * Real.cos α * ‖z‖ / (1 - ‖z‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hdiv h1z_pos.le
      _ = 2 * Real.cos α * ‖z‖ := mul_div_cancel₀ _ h1z_pos.ne'
      _ ≤ 2 * Real.cos α := by nlinarith
  exact ⟨hbd, hbd.preSchwarzianNorm_le⟩

/-- Sharpness of the pre-Schwarzian bound `2 * cos α` under $f''(0) = 0$: for every
$\alpha \in (-\pi/2, \pi/2)$, the odd extremal `robertsonOddExtremal α 1` belongs to
$\mathcal{S}_\alpha$, satisfies $g''(0) = 0$, and attains
`Complex.preSchwarzianNorm (robertsonOddExtremal α 1) = 2 * Real.cos α`. -/
theorem theorem_2_3_repaired_sharp {α : ℝ}
    (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    IsRobertson α (robertsonOddExtremal α 1) ∧
      deriv (deriv (robertsonOddExtremal α 1)) 0 = 0 ∧
      Complex.preSchwarzianNorm (robertsonOddExtremal α 1) = 2 * Real.cos α := by
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo hα
  have h1 : ‖(1 : ℂ)‖ ≤ 1 := by simp
  have hf : IsRobertson α (robertsonOddExtremal α 1) := isRobertson_robertsonOddExtremal hα h1
  have h0 : deriv (deriv (robertsonOddExtremal α 1)) 0 = 0 :=
    deriv_deriv_robertsonOddExtremal_zero h1
  have hup := theorem_2_3_repaired_bound hα hf h0
  refine ⟨hf, h0, le_antisymm hup.2 ?_⟩
  by_contra hlt
  push Not at hlt
  set s : ℝ := Complex.preSchwarzianNorm (robertsonOddExtremal α 1)
  have hs_nonneg : 0 ≤ s := Complex.preSchwarzianNorm_nonneg _
  set δ : ℝ := (2 * Real.cos α - s) / (2 * Real.cos α)
  have hδ_pos : 0 < δ := div_pos (by linarith) (by positivity)
  have hδ_le : δ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  set r : ℝ := 1 - δ / 2
  have hr_pos : 0 < r := by dsimp only [r]; linarith
  have hr_lt : r < 1 := by dsimp only [r]; linarith
  have hz : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    exact hr_lt
  have hval : (1 - ‖(r : ℂ)‖ ^ 2) *
      ‖Complex.preSchwarzian (robertsonOddExtremal α 1) (r : ℂ)‖ = 2 * Real.cos α * r := by
    rw [preSchwarzian_robertsonOddExtremal h1 hz, Complex.norm_real,
      Real.norm_of_nonneg hr_pos.le, one_mul, mul_one, norm_div, norm_mul, norm_mul, norm_mul,
      Complex.norm_ofNat, norm_exp_neg_I_mul', mul_one, Complex.norm_real,
      Real.norm_of_nonneg hcos.le, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have h1r2 : ‖(1 : ℂ) - (r : ℂ) ^ 2‖ = 1 - r ^ 2 := by
      rw [show (1 : ℂ) - (r : ℂ) ^ 2 = ((1 - r ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]
    rw [h1r2]
    have hne : 1 - r ^ 2 ≠ 0 := by nlinarith
    field_simp [hne]
  have hle_s : (1 - ‖(r : ℂ)‖ ^ 2) *
      ‖Complex.preSchwarzian (robertsonOddExtremal α 1) (r : ℂ)‖ ≤ s := by
    have hbdd : BddAbove ((fun w : ℂ ↦ (1 - ‖w‖ ^ 2) *
        ‖Complex.preSchwarzian (robertsonOddExtremal α 1) w‖) '' Metric.ball 0 1) :=
      (Complex.hasFinitePreSchwarzianNorm_def _).mp hup.1.hasFinitePreSchwarzianNorm
    rw [show s = sSup _ from Complex.preSchwarzianNorm_def _]
    exact le_csSup hbdd ⟨(r : ℂ), hz, rfl⟩
  rw [hval] at hle_s
  have hgt : s < 2 * Real.cos α * r := by
    have hδ_eq : δ * (2 * Real.cos α) = 2 * Real.cos α - s := div_mul_cancel₀ _ (by positivity)
    dsimp only [r]
    nlinarith
  linarith

/-! ### Corollary 2.3 (convex case $\alpha = 0$) and refutation of paper's candidate extremal -/

/-- At $\alpha = 0$, `paperCandidateExtremal 0` agrees with `robertsonOddExtremal 0 1` on
`Metric.ball (0 : ℂ) 1`. -/
theorem paperCandidateExtremal_zero_eqOn_robertsonOddExtremal :
    Set.EqOn (paperCandidateExtremal 0) (robertsonOddExtremal 0 1) (Metric.ball 0 1) := by
  have h1 : ‖(1 : ℂ)‖ ≤ 1 := by simp
  have hsub : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (fun w ↦ paperCandidateExtremal 0 w - robertsonOddExtremal 0 1 w) 0 z := by
    intro z hz
    refine ((hasDerivAt_paperCandidateExtremal 0 hz).fun_sub
      (hasDerivAt_robertsonOddExtremal h1 hz)).congr_deriv ?_
    simp
  have hdiff : DifferentiableOn ℂ
      (fun w ↦ paperCandidateExtremal 0 w - robertsonOddExtremal 0 1 w) (Metric.ball 0 1) :=
    fun z hz ↦ (hsub z hz).differentiableAt.differentiableWithinAt
  intro z hz
  have hconst := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
    hdiff (fun w hw ↦ (hsub w hw).deriv) hz (mem_ball_self one_pos)
  simp only [paperCandidateExtremal_zero, robertsonOddExtremal_zero h1, sub_self] at hconst
  exact sub_eq_zero.mp hconst

/-- Sharp pre-Schwarzian norm bound for convex $f \in \mathcal{S}_0$ with $f''(0) = 0$:
`‖P_f‖ ≤ 2`. -/
theorem corollary_2_3_repaired {f : ℂ → ℂ} (hf : IsRobertson 0 f) (h0 : deriv (deriv f) 0 = 0) :
    Complex.IsPreSchwarzianBoundedBy f 2 ∧ Complex.preSchwarzianNorm f ≤ 2 := by
  have hIoo : (0 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [Real.pi_pos]
  have h := theorem_2_3_repaired_bound hIoo hf h0
  simpa [Real.cos_zero] using h

/-- Sharpness of the convex pre-Schwarzian norm bound `‖P_f‖ ≤ 2` under $f''(0) = 0$ via
`paperCandidateExtremal 0` (which equals $\frac{1}{2}\log\frac{1+z}{1-z}$ on $\mathbb{D}$). -/
theorem corollary_2_3_repaired_sharp :
    IsRobertson 0 (paperCandidateExtremal 0) ∧
      deriv (deriv (paperCandidateExtremal 0)) 0 = 0 ∧
      Complex.preSchwarzianNorm (paperCandidateExtremal 0) = 2 := by
  have hIoo : (0 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [Real.pi_pos]
  have hsharp := theorem_2_3_repaired_sharp hIoo
  have heq := paperCandidateExtremal_zero_eqOn_robertsonOddExtremal
  have hmem : IsRobertson 0 (paperCandidateExtremal 0) := hsharp.1.congr heq.symm
  have hd2 : deriv (deriv (paperCandidateExtremal 0)) 0 = 0 := by
    have hd1 : Set.EqOn (deriv (paperCandidateExtremal 0)) (deriv (robertsonOddExtremal 0 1))
        (Metric.ball 0 1) := fun w hw ↦
      (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw)).deriv_eq
    rw [(hd1.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))).deriv_eq]
    exact hsharp.2.1
  have hnorm : Complex.preSchwarzianNorm (paperCandidateExtremal 0) = 2 := by
    rw [Complex.preSchwarzianNorm_congr_ball heq, hsharp.2.2, Real.cos_zero, mul_one]
  exact ⟨hmem, hd2, hnorm⟩

/-- Formal disproof that the paper's proposed extremal
$f_\alpha(z) = \int_0^z (1 - \xi^2)^{-\cos\alpha}\,d\xi$ belongs to $\mathcal{S}_\alpha$:
for every $\alpha \in (-\pi/2, \pi/2)$ with $\alpha \neq 0$,
`¬ IsRobertson α (paperCandidateExtremal α)`. -/
theorem paperCandidateExtremal_not_isRobertson {α : ℝ}
    (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hα0 : α ≠ 0) :
    ¬ IsRobertson α (paperCandidateExtremal α) := by
  intro hf
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo hα
  have hsin : Real.sin α ≠ 0 := by
    rcases lt_or_gt_of_ne hα0 with hneg | hpos
    · have h1 : 0 < Real.sin (-α) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hα.1, Real.pi_pos])
      rw [Real.sin_neg] at h1
      linarith
    · exact (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [hα.2, Real.pi_pos])).ne'
  set t : ℝ := (Real.sin α)⁻¹
  set w : ℂ := ((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hw_re : w.re = -1 / 4 := by
    dsimp only [w]; simp
  have hw_im : w.im = t := by
    dsimp only [w]; simp
  have h1w_ne : (1 : ℂ) + w ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re, hw_re] at hre
    norm_num at hre
  have hw_ne : w ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    simp only [Complex.zero_re, hw_re] at hre
    norm_num at hre
  set u : ℂ := w / (1 + w)
  have hu_ne : u ≠ 0 := div_ne_zero hw_ne h1w_ne
  have hu_norm : ‖u‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr h1w_ne)]
    have hsq : ‖w‖ ^ 2 < ‖(1 : ℂ) + w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add, hw_re,
        hw_im]
      nlinarith
    nlinarith [norm_nonneg w, norm_nonneg ((1 : ℂ) + w)]
  set z : ℂ := Complex.exp (Complex.log u / 2)
  have hz_sq : z ^ 2 = u := by
    dsimp only [z]
    rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hu_ne]
  have hz_mem : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    have hsq : ‖z‖ ^ 2 < 1 := by
      rw [← norm_pow, hz_sq]
      exact hu_norm
    nlinarith [norm_nonneg z]
  have h1u_ne : (1 : ℂ) - u ≠ 0 := by
    dsimp only [u]
    have heq : (1 : ℂ) - w / (1 + w) = 1 / (1 + w) := by
      field_simp [h1w_ne]; ring
    rw [heq]
    exact one_div_ne_zero h1w_ne
  have hfrac : z ^ 2 / (1 - z ^ 2) = w := by
    rw [hz_sq]
    dsimp only [u]
    field_simp [h1w_ne, h1u_ne]
    ring
  have hre_pos := hf.re_pos hz_mem
  rw [preSchwarzian_paperCandidateExtremal α hz_mem] at hre_pos
  have hexpr : 1 + z * (2 * (Real.cos α : ℂ) * z / (1 - z ^ 2)) =
      1 + 2 * (Real.cos α : ℂ) * w := by
    rw [← hfrac]
    ring
  rw [hexpr] at hre_pos
  have hexp_re : (Complex.exp (Complex.I * α)).re = Real.cos α := by
    rw [mul_comm, Complex.exp_mul_I]; simp [Complex.cos_ofReal_re]
  have hexp_im : (Complex.exp (Complex.I * α)).im = Real.sin α := by
    rw [mul_comm, Complex.exp_mul_I]; simp [Complex.sin_ofReal_re, Complex.cos_ofReal_im]
  have hre_calc : (Complex.exp (Complex.I * α) * (1 + 2 * (Real.cos α : ℂ) * w)).re =
      Real.cos α * (1 - Real.cos α / 2) - 2 * Real.cos α := by
    rw [Complex.mul_re, hexp_re, hexp_im]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, Complex.mul_re,
      Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im,
      hw_re, hw_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add]
    have hst : Real.sin α * t = 1 := mul_inv_cancel₀ hsin
    linear_combination -2 * Real.cos α * hst
  rw [hre_calc] at hre_pos
  nlinarith

end Papers.arxiv_2511_16702
