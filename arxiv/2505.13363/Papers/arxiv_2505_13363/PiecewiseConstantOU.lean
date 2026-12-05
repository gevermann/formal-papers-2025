module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Pacheco-Pozo, Igor M. Sokolov, Ralf
   Metzler, Diego Krapf, "Heterogeneous diffusion in an harmonic potential: the role of the
   interpretation", arXiv:2505.13363 (v1), https://arxiv.org/abs/2505.13363. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_13363.HomogeneousOU

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Piecewise-Constant Heterogeneous Ornstein–Uhlenbeck Process

Formalizes Section 4 (`adrian_ou.tex`, lines 279–498,
Eqs. (16)–(20), (25)) and Appendix A(i) (lines 775–787) of `arXiv:2505.13363v1`.

## Main declarations

- `piecewiseDiffusivity`: two-phase diffusion landscape $D(x) = D_+$ for $x \ge 0$ and
  $D(x) = D_-$ for $x < 0$ (Eq. (16)).
- `negHalfLineProbConstTau`: stationary and time-independent negative half-line probability
  $\beta(\alpha) = [1 + (D_- / D_+)^{1/2 - \alpha}]^{-1}$ (Eq. (18)), with Itô ($\alpha = 0$),
  Stratonovich ($\alpha = 1/2$), and Hänggi–Klimontovich ($\alpha = 1$) specializations and
  monotonicity in $\alpha$.
- `piecewiseStationaryPdf`, `piecewiseBrownianPdf`, `piecewiseTimePdf`: stationary two-piece
  Gaussian PDF (Eq. (17)), zero-potential Brownian PDF (Eq. (19)), and exact time-dependent
  PDF for $x_0 = 0$ (Eq. (20)).
- `piecewiseTimePdf_interface_jump`, `piecewiseTimePdf_solves_fokkerPlanck_neg`,
  `piecewiseTimePdf_solves_fokkerPlanck_pos`, `tendsto_piecewiseTimePdf_atTop`,
  `tendsto_piecewiseTimePdf_zero_potential`, `tendsto_piecewiseTimePdf_short_time_ratio`:
  interface jump $D_+^{1-\alpha} p(0_+, t) = D_-^{1-\alpha} p(0_-, t)$, piecewise Fokker–Planck
  PDE verification, and short-time ($t \to 0^+$), zero-potential ($\tau \to \infty$), and
  long-time ($t \to \infty$) asymptotics.
- `offOriginShortTimePdf`, `integral_offOriginShortTimePdf_eq_one`: short-time Gaussian
  approximation for $x_0 \ne 0$ (Eq. (25)).

## Source correspondence

- `adrian_ou.tex` Section 4 (lines 279–498), Eqs. (16)–(20), (25):
  `\label{eq:piecewise}`, `\label{eq:stat_sol}`, `\label{eq:beta}`, `\label{eq:BM_sol}`,
  `\label{eq:gen_PDF}`, `\label{eq:free_OU}`.
- `adrian_ou.tex` Appendix A(i) (lines 775–787).

## Formalization notes

- Appendix A(i) (line 782) prints $D_-$ instead of $D_+$ in the denominator of $p(0_+, t)$;
  `piecewiseTimePdf_interface_jump` formalizes the corrected limit
  $p(0_+, t) = 2[1 - \beta(\alpha)] / \sqrt{2\pi D_+ \tau S(t)}$ consistent with Eq. (20).
-/

@[expose] public section

namespace Papers.arxiv_2505_13363

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped NNReal ENNReal

/-- Piecewise-constant diffusion coefficient with interface at $x = 0$ (Eq. (16)):
$D(x) = D_+$ for $x \ge 0$ and $D(x) = D_-$ for $x < 0$. -/
noncomputable def piecewiseDiffusivity (DMinus DPlus x : ℝ) : ℝ :=
  if 0 ≤ x then DPlus else DMinus

lemma piecewiseDiffusivity_def (DMinus DPlus : ℝ) :
    piecewiseDiffusivity DMinus DPlus = fun x ↦ if 0 ≤ x then DPlus else DMinus := rfl

@[simp]
lemma piecewiseDiffusivity_of_nonneg {DMinus DPlus x : ℝ} (hx : 0 ≤ x) :
    piecewiseDiffusivity DMinus DPlus x = DPlus :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

@[simp]
lemma piecewiseDiffusivity_of_neg {DMinus DPlus x : ℝ} (hx : x < 0) :
    piecewiseDiffusivity DMinus DPlus x = DMinus :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)

/-- Probability $\beta(\alpha) = [1 + (D_- / D_+)^{1/2 - \alpha}]^{-1}$ of finding the particle
in $x < 0$ for the constant-$\tau$ piecewise-constant heterogeneous OU process (Eq. (18)). -/
noncomputable def negHalfLineProbConstTau (DMinus DPlus α : ℝ) : ℝ :=
  (1 + (DMinus / DPlus) ^ (1 / 2 - α))⁻¹

lemma negHalfLineProbConstTau_def (DMinus DPlus : ℝ) :
    negHalfLineProbConstTau DMinus DPlus =
      fun α ↦ (1 + (DMinus / DPlus) ^ (1 / 2 - α))⁻¹ := rfl

lemma negHalfLineProbConstTau_apply (DMinus DPlus α : ℝ) :
    negHalfLineProbConstTau DMinus DPlus α =
      (1 + (DMinus / DPlus) ^ (1 / 2 - α))⁻¹ := rfl

/-- Bounds $0 < \beta(\alpha) < 1$ for $D_- > 0$ and $D_+ > 0$. -/
theorem negHalfLineProbConstTau_mem_Ioo {DMinus DPlus : ℝ} (hDm : 0 < DMinus) (hDp : 0 < DPlus)
    (α : ℝ) :
    negHalfLineProbConstTau DMinus DPlus α ∈ Ioo (0 : ℝ) 1 := by
  have hr : 0 < (DMinus / DPlus) ^ (1 / 2 - α) := Real.rpow_pos_of_pos (div_pos hDm hDp) _
  rw [mem_Ioo, negHalfLineProbConstTau_apply]
  exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩

/-- Complementary probability $1 - \beta(\alpha)$ on $x \ge 0$. -/
theorem one_sub_negHalfLineProbConstTau {DMinus DPlus : ℝ} (hDm : 0 < DMinus) (hDp : 0 < DPlus)
    (α : ℝ) :
    1 - negHalfLineProbConstTau DMinus DPlus α =
      (DMinus / DPlus) ^ (1 / 2 - α) * negHalfLineProbConstTau DMinus DPlus α := by
  have hr : 0 < (DMinus / DPlus) ^ (1 / 2 - α) := Real.rpow_pos_of_pos (div_pos hDm hDp) _
  have hne : 1 + (DMinus / DPlus) ^ (1 / 2 - α) ≠ 0 := by linarith
  rw [negHalfLineProbConstTau_apply]
  field_simp [hne]
  ring

/-- Symmetry under swapping $D_-$ and $D_+$:
$1 - \beta(D_-, D_+, \alpha) = \beta(D_+, D_-, \alpha)$. -/
theorem one_sub_negHalfLineProbConstTau_swap {DMinus DPlus : ℝ} (hDm : 0 < DMinus)
    (hDp : 0 < DPlus) (α : ℝ) :
    1 - negHalfLineProbConstTau DMinus DPlus α =
      negHalfLineProbConstTau DPlus DMinus α := by
  rw [one_sub_negHalfLineProbConstTau hDm hDp α, negHalfLineProbConstTau_apply,
    negHalfLineProbConstTau_apply]
  have hinv : (DPlus / DMinus) ^ (1 / 2 - α) = ((DMinus / DPlus) ^ (1 / 2 - α))⁻¹ := by
    rw [← Real.inv_rpow (div_nonneg hDm.le hDp.le), inv_div]
  have hr : 0 < (DMinus / DPlus) ^ (1 / 2 - α) := Real.rpow_pos_of_pos (div_pos hDm hDp) _
  rw [hinv]
  field_simp [hr.ne']
  ring

/-- Itô specialization ($\alpha = 0$): $\beta(0) = \sqrt{D_+} / (\sqrt{D_+} + \sqrt{D_-})$. -/
theorem negHalfLineProbConstTau_ito {DMinus DPlus : ℝ} (hDm : 0 < DMinus) (hDp : 0 < DPlus) :
    negHalfLineProbConstTau DMinus DPlus 0 =
      Real.sqrt DPlus / (Real.sqrt DPlus + Real.sqrt DMinus) := by
  rw [negHalfLineProbConstTau_apply, sub_zero, ← Real.sqrt_eq_rpow,
    Real.sqrt_div hDm.le]
  have hDp_ne : Real.sqrt DPlus ≠ 0 := Real.sqrt_ne_zero'.mpr hDp
  have hsum_ne : Real.sqrt DPlus + Real.sqrt DMinus ≠ 0 := by positivity
  field_simp [hDp_ne, hsum_ne]

/-- Stratonovich specialization ($\alpha = 1 / 2$): $\beta(1/2) = 1 / 2$ independent of $D_\pm$. -/
theorem negHalfLineProbConstTau_stratonovich (DMinus DPlus : ℝ) :
    negHalfLineProbConstTau DMinus DPlus (1 / 2) = 1 / 2 := by
  rw [negHalfLineProbConstTau_apply, sub_self, Real.rpow_zero]
  norm_num

/-- Hänggi–Klimontovich specialization ($\alpha = 1$):
$\beta(1) = \sqrt{D_-} / (\sqrt{D_+} + \sqrt{D_-})$. -/
theorem negHalfLineProbConstTau_hanggiKlimontovich {DMinus DPlus : ℝ} (hDm : 0 < DMinus)
    (hDp : 0 < DPlus) :
    negHalfLineProbConstTau DMinus DPlus 1 =
      Real.sqrt DMinus / (Real.sqrt DPlus + Real.sqrt DMinus) := by
  rw [negHalfLineProbConstTau_apply]
  have hexp : (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) := by norm_num
  rw [hexp, Real.rpow_neg (div_nonneg hDm.le hDp.le), ← Real.sqrt_eq_rpow,
    Real.sqrt_div hDm.le, inv_div]
  have hDm_ne : Real.sqrt DMinus ≠ 0 := Real.sqrt_ne_zero'.mpr hDm
  have hsum_ne : Real.sqrt DPlus + Real.sqrt DMinus ≠ 0 := by positivity
  field_simp [hDm_ne, hsum_ne]
  ring

/-- Strict monotonicity of $\alpha \mapsto \beta(\alpha)$ when $D_- > D_+ > 0$: increasing the
interpretation weight $\alpha$ shifts probability mass into the higher-diffusivity region. -/
theorem negHalfLineProbConstTau_strictMono_of_gt {DMinus DPlus : ℝ} (hDp : 0 < DPlus)
    (hgt : DPlus < DMinus) :
    StrictMono (negHalfLineProbConstTau DMinus DPlus) := by
  intro α₁ α₂ hα
  have hr : 1 < DMinus / DPlus := (one_lt_div hDp).mpr hgt
  have hpow : (DMinus / DPlus) ^ (1 / 2 - α₂) < (DMinus / DPlus) ^ (1 / 2 - α₁) :=
    Real.rpow_lt_rpow_of_exponent_lt hr (by linarith)
  have hp2 : 0 < 1 + (DMinus / DPlus) ^ (1 / 2 - α₂) := by
    linarith [Real.rpow_pos_of_pos (zero_lt_one.trans hr) (1 / 2 - α₂)]
  rw [negHalfLineProbConstTau_apply, negHalfLineProbConstTau_apply]
  exact inv_strictAnti₀ hp2 (by linarith)

/-- Strict anti-monotonicity of $\alpha \mapsto \beta(\alpha)$ when $0 < D_- < D_+$. -/
theorem negHalfLineProbConstTau_strictAnti_of_lt {DMinus DPlus : ℝ} (hDm : 0 < DMinus)
    (hlt : DMinus < DPlus) :
    StrictAnti (negHalfLineProbConstTau DMinus DPlus) := by
  intro α₁ α₂ hα
  have hr0 : 0 < DMinus / DPlus := div_pos hDm (hDm.trans hlt)
  have hr1 : DMinus / DPlus < 1 := (div_lt_one (hDm.trans hlt)).mpr hlt
  have hpow : (DMinus / DPlus) ^ (1 / 2 - α₁) < (DMinus / DPlus) ^ (1 / 2 - α₂) :=
    Real.rpow_lt_rpow_of_exponent_gt hr0 hr1 (by linarith)
  have hp1 : 0 < 1 + (DMinus / DPlus) ^ (1 / 2 - α₁) := by
    linarith [Real.rpow_pos_of_pos hr0 (1 / 2 - α₁)]
  rw [negHalfLineProbConstTau_apply, negHalfLineProbConstTau_apply]
  exact inv_strictAnti₀ hp1 (by linarith)

/-- Stationary two-piece Gaussian PDF for the piecewise-constant heterogeneous OU process
(Eq. (17)). -/
noncomputable def piecewiseStationaryPdf (DMinus DPlus τ α x : ℝ) : ℝ :=
  if x < 0 then
    2 * negHalfLineProbConstTau DMinus DPlus α * homogeneousOUStationaryPdf DMinus τ x
  else
    2 * (1 - negHalfLineProbConstTau DMinus DPlus α) * homogeneousOUStationaryPdf DPlus τ x

lemma piecewiseStationaryPdf_def (DMinus DPlus τ α : ℝ) :
    piecewiseStationaryPdf DMinus DPlus τ α = fun x ↦
      if x < 0 then
        2 * negHalfLineProbConstTau DMinus DPlus α * homogeneousOUStationaryPdf DMinus τ x
      else
        2 * (1 - negHalfLineProbConstTau DMinus DPlus α) *
          homogeneousOUStationaryPdf DPlus τ x := rfl

@[simp]
lemma piecewiseStationaryPdf_of_neg {DMinus DPlus τ α x : ℝ} (hx : x < 0) :
    piecewiseStationaryPdf DMinus DPlus τ α x =
      2 * negHalfLineProbConstTau DMinus DPlus α * homogeneousOUStationaryPdf DMinus τ x :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

@[simp]
lemma piecewiseStationaryPdf_of_nonneg {DMinus DPlus τ α x : ℝ} (hx : 0 ≤ x) :
    piecewiseStationaryPdf DMinus DPlus τ α x =
      2 * (1 - negHalfLineProbConstTau DMinus DPlus α) * homogeneousOUStationaryPdf DPlus τ x :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)

/-- Zero-potential ($\tau \to \infty$) heterogeneous Brownian motion PDF (Eq. (19)). -/
noncomputable def piecewiseBrownianPdf (DMinus DPlus α t x : ℝ) : ℝ :=
  if x < 0 then
    (2 * negHalfLineProbConstTau DMinus DPlus α / Real.sqrt (4 * Real.pi * DMinus * t)) *
      Real.exp (-(x ^ 2) / (4 * DMinus * t))
  else
    (2 * (1 - negHalfLineProbConstTau DMinus DPlus α) / Real.sqrt (4 * Real.pi * DPlus * t)) *
      Real.exp (-(x ^ 2) / (4 * DPlus * t))

lemma piecewiseBrownianPdf_def (DMinus DPlus α t : ℝ) :
    piecewiseBrownianPdf DMinus DPlus α t = fun x ↦
      if x < 0 then
        (2 * negHalfLineProbConstTau DMinus DPlus α / Real.sqrt (4 * Real.pi * DMinus * t)) *
          Real.exp (-(x ^ 2) / (4 * DMinus * t))
      else
        (2 * (1 - negHalfLineProbConstTau DMinus DPlus α) / Real.sqrt (4 * Real.pi * DPlus * t)) *
          Real.exp (-(x ^ 2) / (4 * DPlus * t)) := rfl

@[simp]
lemma piecewiseBrownianPdf_of_neg {DMinus DPlus α t x : ℝ} (hx : x < 0) :
    piecewiseBrownianPdf DMinus DPlus α t x =
      (2 * negHalfLineProbConstTau DMinus DPlus α / Real.sqrt (4 * Real.pi * DMinus * t)) *
        Real.exp (-(x ^ 2) / (4 * DMinus * t)) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

@[simp]
lemma piecewiseBrownianPdf_of_nonneg {DMinus DPlus α t x : ℝ} (hx : 0 ≤ x) :
    piecewiseBrownianPdf DMinus DPlus α t x =
      (2 * (1 - negHalfLineProbConstTau DMinus DPlus α) / Real.sqrt (4 * Real.pi * DPlus * t)) *
        Real.exp (-(x ^ 2) / (4 * DPlus * t)) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)

/-- Exact time-dependent PDF $p_{x_0=0}(x,t)$ for the piecewise-constant heterogeneous OU
process starting at $x_0 = 0$ (Eq. (20)). -/
noncomputable def piecewiseTimePdf (DMinus DPlus τ α t x : ℝ) : ℝ :=
  if x < 0 then
    2 * negHalfLineProbConstTau DMinus DPlus α * homogeneousOUPdf DMinus τ t x
  else
    2 * (1 - negHalfLineProbConstTau DMinus DPlus α) * homogeneousOUPdf DPlus τ t x

lemma piecewiseTimePdf_def (DMinus DPlus τ α t : ℝ) :
    piecewiseTimePdf DMinus DPlus τ α t = fun x ↦
      if x < 0 then
        2 * negHalfLineProbConstTau DMinus DPlus α * homogeneousOUPdf DMinus τ t x
      else
        2 * (1 - negHalfLineProbConstTau DMinus DPlus α) * homogeneousOUPdf DPlus τ t x := rfl

@[simp]
lemma piecewiseTimePdf_of_neg {DMinus DPlus τ α t x : ℝ} (hx : x < 0) :
    piecewiseTimePdf DMinus DPlus τ α t x =
      2 * negHalfLineProbConstTau DMinus DPlus α * homogeneousOUPdf DMinus τ t x :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

@[simp]
lemma piecewiseTimePdf_of_nonneg {DMinus DPlus τ α t x : ℝ} (hx : 0 ≤ x) :
    piecewiseTimePdf DMinus DPlus τ α t x =
      2 * (1 - negHalfLineProbConstTau DMinus DPlus α) * homogeneousOUPdf DPlus τ t x :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)

/-- Interface jump condition $D_+^{1-\alpha} p_{x_0=0}(0_+, t) = D_-^{1-\alpha} p_{x_0=0}(0_-, t)$
and algebraic equivalence with $\beta(\alpha)$ (Appendix A(i)). -/
theorem piecewiseTimePdf_interface_jump {DMinus DPlus τ t : ℝ} (hDm : 0 < DMinus)
    (hDp : 0 < DPlus) (hτ : 0 < τ) (ht : 0 < t) (α : ℝ) :
    DPlus ^ (1 - α) * (2 * (1 - negHalfLineProbConstTau DMinus DPlus α) /
        Real.sqrt (2 * Real.pi * DPlus * τ * ouTimeScale τ t)) =
      DMinus ^ (1 - α) * (2 * negHalfLineProbConstTau DMinus DPlus α /
        Real.sqrt (2 * Real.pi * DMinus * τ * ouTimeScale τ t)) := by
  have hS : 0 < ouTimeScale τ t := ouTimeScale_pos hτ ht
  have h1m := one_sub_negHalfLineProbConstTau hDm hDp α
  rw [h1m]
  have hDp_split : DPlus ^ (1 - α) = DPlus ^ (1 / 2 - α) * Real.sqrt DPlus := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hDp]
    congr 1
    ring
  have hDm_split : DMinus ^ (1 - α) = DMinus ^ (1 / 2 - α) * Real.sqrt DMinus := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hDm]
    congr 1
    ring
  have hsqrt_p : Real.sqrt (2 * Real.pi * DPlus * τ * ouTimeScale τ t) =
      Real.sqrt DPlus * Real.sqrt (2 * Real.pi * τ * ouTimeScale τ t) := by
    rw [← Real.sqrt_mul hDp.le]
    congr 1
    ring
  have hsqrt_m : Real.sqrt (2 * Real.pi * DMinus * τ * ouTimeScale τ t) =
      Real.sqrt DMinus * Real.sqrt (2 * Real.pi * τ * ouTimeScale τ t) := by
    rw [← Real.sqrt_mul hDm.le]
    congr 1
    ring
  rw [hDp_split, hDm_split, hsqrt_p, hsqrt_m, Real.div_rpow hDm.le hDp.le]
  have hDp_pow_ne : DPlus ^ (1 / 2 - α) ≠ 0 := (Real.rpow_pos_of_pos hDp _).ne'
  have hDp_s_ne : Real.sqrt DPlus ≠ 0 := Real.sqrt_ne_zero'.mpr hDp
  have hDm_s_ne : Real.sqrt DMinus ≠ 0 := Real.sqrt_ne_zero'.mpr hDm
  have hrest_ne : Real.sqrt (2 * Real.pi * τ * ouTimeScale τ t) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by positivity)
  field_simp [hDp_pow_ne, hDp_s_ne, hDm_s_ne, hrest_ne]

/-- Pointwise Fokker–Planck PDE verification for `piecewiseTimePdf` on $x < 0$. -/
theorem piecewiseTimePdf_solves_fokkerPlanck_neg {DMinus DPlus τ t x : ℝ} (hDm : 0 < DMinus)
    (hτ : 0 < τ) (ht : 0 < t) (hx : x < 0) (α : ℝ) :
    deriv (fun s ↦ piecewiseTimePdf DMinus DPlus τ α s x) t =
      (1 / τ) * deriv (fun y ↦ y * piecewiseTimePdf DMinus DPlus τ α t y) x +
        DMinus * deriv (deriv (piecewiseTimePdf DMinus DPlus τ α t)) x := by
  set β := negHalfLineProbConstTau DMinus DPlus α
  have hev_t : (fun s ↦ piecewiseTimePdf DMinus DPlus τ α s x) =
      fun s ↦ (2 * β) * homogeneousOUPdf DMinus τ s x := by
    ext s
    rw [piecewiseTimePdf_of_neg hx]
  have hdt : deriv (fun s ↦ piecewiseTimePdf DMinus DPlus τ α s x) t =
      (2 * β) * deriv (fun s ↦ homogeneousOUPdf DMinus τ s x) t := by
    rw [hev_t]
    exact deriv_const_mul_field (2 * β)
  have hdx_eq : deriv (piecewiseTimePdf DMinus DPlus τ α t) =ᶠ[𝓝 x]
      fun y ↦ (2 * β) * deriv (homogeneousOUPdf DMinus τ t) y := by
    filter_upwards [eventually_lt_nhds hx] with y hy
    have hloc : piecewiseTimePdf DMinus DPlus τ α t =ᶠ[𝓝 y]
        fun z ↦ (2 * β) * homogeneousOUPdf DMinus τ t z := by
      filter_upwards [eventually_lt_nhds hy] with z hz
      rw [piecewiseTimePdf_of_neg hz]
    rw [hloc.deriv_eq]
    exact deriv_const_mul_field (2 * β)
  have hdxx : deriv (deriv (piecewiseTimePdf DMinus DPlus τ α t)) x =
      (2 * β) * deriv (deriv (homogeneousOUPdf DMinus τ t)) x := by
    rw [hdx_eq.deriv_eq]
    exact deriv_const_mul_field (2 * β)
  have hdrift : deriv (fun y ↦ y * piecewiseTimePdf DMinus DPlus τ α t y) x =
      (2 * β) * deriv (fun y ↦ y * homogeneousOUPdf DMinus τ t y) x := by
    have hloc : (fun y ↦ y * piecewiseTimePdf DMinus DPlus τ α t y) =ᶠ[𝓝 x]
        fun y ↦ (2 * β) * (y * homogeneousOUPdf DMinus τ t y) := by
      filter_upwards [eventually_lt_nhds hx] with y hy
      rw [piecewiseTimePdf_of_neg hy]
      ring
    rw [hloc.deriv_eq]
    exact deriv_const_mul_field (2 * β)
  rw [hdt, hdrift, hdxx, homogeneousOUPdf_solves_fokkerPlanck hDm hτ ht x]
  ring

/-- Pointwise Fokker–Planck PDE verification for `piecewiseTimePdf` on $x > 0$. -/
theorem piecewiseTimePdf_solves_fokkerPlanck_pos {DMinus DPlus τ t x : ℝ} (hDp : 0 < DPlus)
    (hτ : 0 < τ) (ht : 0 < t) (hx : 0 < x) (α : ℝ) :
    deriv (fun s ↦ piecewiseTimePdf DMinus DPlus τ α s x) t =
      (1 / τ) * deriv (fun y ↦ y * piecewiseTimePdf DMinus DPlus τ α t y) x +
        DPlus * deriv (deriv (piecewiseTimePdf DMinus DPlus τ α t)) x := by
  set c := 2 * (1 - negHalfLineProbConstTau DMinus DPlus α)
  have hev_t : (fun s ↦ piecewiseTimePdf DMinus DPlus τ α s x) =
      fun s ↦ c * homogeneousOUPdf DPlus τ s x := by
    ext s
    rw [piecewiseTimePdf_of_nonneg hx.le]
  have hdt : deriv (fun s ↦ piecewiseTimePdf DMinus DPlus τ α s x) t =
      c * deriv (fun s ↦ homogeneousOUPdf DPlus τ s x) t := by
    rw [hev_t]
    exact deriv_const_mul_field c
  have hdx_eq : deriv (piecewiseTimePdf DMinus DPlus τ α t) =ᶠ[𝓝 x]
      fun y ↦ c * deriv (homogeneousOUPdf DPlus τ t) y := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    have hloc : piecewiseTimePdf DMinus DPlus τ α t =ᶠ[𝓝 y]
        fun z ↦ c * homogeneousOUPdf DPlus τ t z := by
      filter_upwards [eventually_gt_nhds hy] with z hz
      rw [piecewiseTimePdf_of_nonneg hz.le]
    rw [hloc.deriv_eq]
    exact deriv_const_mul_field c
  have hdxx : deriv (deriv (piecewiseTimePdf DMinus DPlus τ α t)) x =
      c * deriv (deriv (homogeneousOUPdf DPlus τ t)) x := by
    rw [hdx_eq.deriv_eq]
    exact deriv_const_mul_field c
  have hdrift : deriv (fun y ↦ y * piecewiseTimePdf DMinus DPlus τ α t y) x =
      c * deriv (fun y ↦ y * homogeneousOUPdf DPlus τ t y) x := by
    have hloc : (fun y ↦ y * piecewiseTimePdf DMinus DPlus τ α t y) =ᶠ[𝓝 x]
        fun y ↦ c * (y * homogeneousOUPdf DPlus τ t y) := by
      filter_upwards [eventually_gt_nhds hx] with y hy
      rw [piecewiseTimePdf_of_nonneg hy.le]
      ring
    rw [hloc.deriv_eq]
    exact deriv_const_mul_field c
  rw [hdt, hdrift, hdxx, homogeneousOUPdf_solves_fokkerPlanck hDp hτ ht x]
  ring

/-- Long-time convergence $\lim_{t \to \infty} p_{x_0=0}(x,t) = p_{\mathrm{st}}(x)$ (Eqs. (17),
(20)). -/
theorem tendsto_piecewiseTimePdf_atTop {DMinus DPlus τ : ℝ} (hDm : 0 < DMinus) (hDp : 0 < DPlus)
    (hτ : 0 < τ) (α x : ℝ) :
    Tendsto (fun t ↦ piecewiseTimePdf DMinus DPlus τ α t x) atTop
      (𝓝 (piecewiseStationaryPdf DMinus DPlus τ α x)) := by
  by_cases hx : x < 0
  · simp only [piecewiseTimePdf_of_neg hx, piecewiseStationaryPdf_of_neg hx]
    exact (tendsto_homogeneousOUPdf_atTop hDm hτ x).const_mul _
  · have hx' : 0 ≤ x := not_lt.mp hx
    simp only [piecewiseTimePdf_of_nonneg hx', piecewiseStationaryPdf_of_nonneg hx']
    exact (tendsto_homogeneousOUPdf_atTop hDp hτ x).const_mul _

/-- Zero-potential limit $\lim_{\tau \to \infty} p_{x_0=0}(x,t) = p_{\tau\to\infty}(x,t)$
(Eqs. (19)–(20)). -/
theorem tendsto_piecewiseTimePdf_zero_potential {DMinus DPlus t : ℝ} (hDm : 0 < DMinus)
    (hDp : 0 < DPlus) (ht : 0 < t) (α x : ℝ) :
    Tendsto (fun τ ↦ piecewiseTimePdf DMinus DPlus τ α t x) atTop
      (𝓝 (piecewiseBrownianPdf DMinus DPlus α t x)) := by
  have hτS := tendsto_mul_ouTimeScale_zero_potential t
  have hhom : ∀ {D : ℝ}, 0 < D →
      Tendsto (fun τ ↦ homogeneousOUPdf D τ t x) atTop
        (𝓝 ((1 / Real.sqrt (4 * Real.pi * D * t)) * Real.exp (-(x ^ 2) / (4 * D * t)))) := by
    intro D hD
    have hv : Tendsto (fun τ ↦ D * (τ * ouTimeScale τ t)) atTop (𝓝 (D * (2 * t))) :=
      hτS.const_mul D
    have h2πv : Tendsto (fun τ ↦ 2 * Real.pi * (D * (τ * ouTimeScale τ t))) atTop
        (𝓝 (4 * Real.pi * D * t)) := by
      have h := hv.const_mul (2 * Real.pi)
      convert h using 2
      ring
    have hsqrt : Tendsto (fun τ ↦ Real.sqrt (2 * Real.pi * D * τ * ouTimeScale τ t)) atTop
        (𝓝 (Real.sqrt (4 * Real.pi * D * t))) := by
      have hs := h2πv.sqrt
      convert hs using 2
      ring_nf
    have hpre : Tendsto (fun τ ↦ 1 / Real.sqrt (2 * Real.pi * D * τ * ouTimeScale τ t)) atTop
        (𝓝 (1 / Real.sqrt (4 * Real.pi * D * t))) := by
      simpa [one_div] using hsqrt.inv₀ (Real.sqrt_ne_zero'.mpr (by positivity))
    have hexp_arg : Tendsto (fun τ ↦ -(x ^ 2) / (2 * D * τ * ouTimeScale τ t)) atTop
        (𝓝 (-(x ^ 2) / (4 * D * t))) := by
      have hd2 : Tendsto (fun τ ↦ 2 * (D * (τ * ouTimeScale τ t))) atTop (𝓝 (4 * D * t)) := by
        have h := hv.const_mul 2
        convert h using 2
        ring
      have hinv := (hd2.inv₀ (by positivity)).const_mul (-(x ^ 2))
      convert hinv using 2
      · ring
      · ring
    have hexp := (Real.continuous_exp.tendsto _).comp hexp_arg
    simpa [homogeneousOUPdf_apply] using hpre.mul hexp
  by_cases hx : x < 0
  · simp only [piecewiseTimePdf_of_neg hx, piecewiseBrownianPdf_of_neg hx]
    have h := (hhom hDm).const_mul (2 * negHalfLineProbConstTau DMinus DPlus α)
    convert h using 2
    ring
  · have hx' : 0 ≤ x := not_lt.mp hx
    simp only [piecewiseTimePdf_of_nonneg hx', piecewiseBrownianPdf_of_nonneg hx']
    have h := (hhom hDp).const_mul (2 * (1 - negHalfLineProbConstTau DMinus DPlus α))
    convert h using 2
    ring

/-- Short-time Gaussian approximation for an off-origin initial condition
$x_0 \ne 0$ (Eq. (25)), selecting $D_+$ when $x_0 \ge 0$ and $D_-$ when $x_0 < 0$. -/
noncomputable def offOriginShortTimePdf (DMinus DPlus τ x₀ t x : ℝ) : ℝ :=
  shiftedOUPdf (piecewiseDiffusivity DMinus DPlus x₀) τ x₀ t x

lemma offOriginShortTimePdf_def (DMinus DPlus τ x₀ t : ℝ) :
    offOriginShortTimePdf DMinus DPlus τ x₀ t =
      shiftedOUPdf (piecewiseDiffusivity DMinus DPlus x₀) τ x₀ t := rfl

@[simp]
lemma offOriginShortTimePdf_apply (DMinus DPlus τ x₀ t x : ℝ) :
    offOriginShortTimePdf DMinus DPlus τ x₀ t x =
      shiftedOUPdf (piecewiseDiffusivity DMinus DPlus x₀) τ x₀ t x := rfl

/-- Total normalization $\int_{-\infty}^\infty p_{t\to 0}(x,t)\,dx = 1$ for any $x_0 \in \mathbb{R}$
when $D_\pm > 0, \tau > 0, t > 0$ (Eq. (25)). -/
theorem integral_offOriginShortTimePdf_eq_one {DMinus DPlus τ t : ℝ} (hDm : 0 < DMinus)
    (hDp : 0 < DPlus) (hτ : 0 < τ) (ht : 0 < t) (x₀ : ℝ) :
    ∫ x, offOriginShortTimePdf DMinus DPlus τ x₀ t x = 1 := by
  have hD : 0 < piecewiseDiffusivity DMinus DPlus x₀ := by
    by_cases hx : 0 ≤ x₀
    · simp [hx, hDp]
    · simp [not_le.mp hx, hDm]
  have hv_pos : 0 < (ornsteinUhlenbeckVar (1 / τ)
      (Real.sqrt (2 * piecewiseDiffusivity DMinus DPlus x₀)) t : ℝ) := by
    rw [coe_ornsteinUhlenbeckVar (one_div_pos.mpr hτ) ht.le, Real.sq_sqrt (by positivity)]
    have hS := ouTimeScale_pos hτ ht
    rw [ouTimeScale_apply] at hS
    have hτ0 : τ ≠ 0 := hτ.ne'
    have hval : 2 * piecewiseDiffusivity DMinus DPlus x₀ / (2 * (1 / τ)) *
        (1 - Real.exp (-2 * (1 / τ) * t)) =
        piecewiseDiffusivity DMinus DPlus x₀ * τ * (1 - Real.exp (-2 * t / τ)) := by
      have hexp : -2 * (1 / τ) * t = -2 * t / τ := by ring
      rw [hexp]
      field_simp [hτ0]
    rw [hval]
    positivity
  have hv_ne : ornsteinUhlenbeckVar (1 / τ)
      (Real.sqrt (2 * piecewiseDiffusivity DMinus DPlus x₀)) t ≠ 0 := by
    intro h0
    rw [h0, NNReal.coe_zero] at hv_pos
    exact lt_irrefl 0 hv_pos
  have hfun : offOriginShortTimePdf DMinus DPlus τ x₀ t =
      gaussianPDFReal (ornsteinUhlenbeckMean (1 / τ) 0 t x₀)
        (ornsteinUhlenbeckVar (1 / τ)
          (Real.sqrt (2 * piecewiseDiffusivity DMinus DPlus x₀)) t) := by
    ext x
    exact shiftedOUPdf_eq_gaussianPDFReal hD hτ x₀ ht.le x
  rw [hfun]
  exact integral_gaussianPDFReal_eq_one _ hv_ne

end Papers.arxiv_2505_13363
