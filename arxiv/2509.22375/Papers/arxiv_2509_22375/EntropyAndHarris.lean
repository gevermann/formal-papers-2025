module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Crowley, Iñaki Esnaola, "Symmetry
   of concentration and scaling for self-bounding functions", arXiv:2509.22375,
   https://arxiv.org/abs/2509.22375. Original paper copyright (c) 2025 George Crowley,
   Iñaki Esnaola, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.LogSobolev.Entropy
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic

import PaperLib.Probability.Independence.PositiveAssociation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Modified Logarithmic Sobolev Inequality, Harris's Inequality, and Cumulant Properties

This module formalizes the analytic, entropic, and positive-association preliminaries used in the
proof of symmetric concentration for $(M, a, b)$ self-bounding functions in Crowley–Esnaola
(`arXiv:2509.22375`):

1. **Exponential cumulant kernel $\psi(x) = e^x - x - 1$ and normalized slope
   $\alpha(x, \lambda)$**:
   nonnegativity, strict positivity away from zero, global convexity, quadratic bounds for
   $\psi(-x)$, monotonicity of $x \mapsto \alpha(x, \lambda)$ on $(0, M]$ for
   $\lambda \neq 0$, its exact first derivative formula, and the linear upper bound
   $\psi(-\lambda x) \leq x\,\psi(-\lambda M)/M$ on $[0, M]$.
2. **Modified logarithmic Sobolev inequality**: product-space formulation via entropy
   tensorization (`MeasureTheory.Measure.entropy_pi_le`) and the single-coordinate Bregman defect
   bound (`MeasureTheory.Measure.entropy_le_integral_entropyDefect`), lifted to arbitrary mutually
   independent families (`ProbabilityTheory.iIndepFun`).
3. **Harris's monotone and antitone association inequalities**: covariance bounds on finite
   product measures `Measure.pi` and for mutually independent real-valued random variables via
   `ProbabilityTheory.IsPosAssociated`.
4. **Centered cumulant-generating function properties**: nonnegativity of
   $G(\lambda) = \log \mathbb{E}[e^{\lambda (Z - \mathbb{E}[Z])}]$ via Jensen's inequality, its
   derivative formula, and sign properties $G'(\lambda) \geq 0$ for $\lambda > 0$ and
   $G'(\lambda) \leq 0$ for $\lambda < 0$.

## Main declarations

* `Papers.«arxiv-2509.22375».psi`, `Papers.«arxiv-2509.22375».psi_def`,
  `Papers.«arxiv-2509.22375».psi_apply`, `Papers.«arxiv-2509.22375».psi_zero`,
  `Papers.«arxiv-2509.22375».psi_nonneg`, `Papers.«arxiv-2509.22375».psi_pos_of_ne_zero`,
  `Papers.«arxiv-2509.22375».convexOn_psi`, `Papers.«arxiv-2509.22375».psi_neg_le_half_sq`,
  `Papers.«arxiv-2509.22375».half_sq_le_psi_neg`.
* `Papers.«arxiv-2509.22375».alpha`, `Papers.«arxiv-2509.22375».alpha_def`,
  `Papers.«arxiv-2509.22375».alpha_apply`, `Papers.«arxiv-2509.22375».alpha_le_alpha_of_mem_Ioc`,
  `Papers.«arxiv-2509.22375».hasDerivAt_alpha`, `Papers.«arxiv-2509.22375».psi_neg_mul_le`.
* `Papers.«arxiv-2509.22375».modified_log_sobolev_pi`,
  `Papers.«arxiv-2509.22375».modified_log_sobolev_iIndepFun`.
* `Papers.«arxiv-2509.22375».harris_ineq_pi`, `Papers.«arxiv-2509.22375».harris_ineq_antitone_pi`,
  `Papers.«arxiv-2509.22375».harris_ineq_iIndepFun`,
  `Papers.«arxiv-2509.22375».harris_ineq_antitone_iIndepFun`.
* `Papers.«arxiv-2509.22375».cgf_sub_integral_nonneg`,
  `Papers.«arxiv-2509.22375».hasDerivAt_cgf_sub_integral`,
  `Papers.«arxiv-2509.22375».deriv_cgf_sub_integral_nonneg_of_pos`,
  `Papers.«arxiv-2509.22375».deriv_cgf_sub_integral_nonpos_of_neg`.

## Source correspondence

- `Draft.tex`, Section 4.1
  (`\subsection{Proof of Theorem \ref{theorem:M_symmetry}}`, lines 217–288):
  - `\label{theorem:sobolev}`: `Papers.«arxiv-2509.22375».modified_log_sobolev_pi`,
    `Papers.«arxiv-2509.22375».modified_log_sobolev_iIndepFun`.
  - `\label{lemma:alpha_increasing}`: `Papers.«arxiv-2509.22375».psi`,
    `Papers.«arxiv-2509.22375».alpha`, `Papers.«arxiv-2509.22375».alpha_le_alpha_of_mem_Ioc`,
    `Papers.«arxiv-2509.22375».hasDerivAt_alpha`.
  - `\label{remark:alpha_M}`: `Papers.«arxiv-2509.22375».psi_neg_mul_le`.
  - `\label{theorem:Harris_inequality}`: `Papers.«arxiv-2509.22375».harris_ineq_pi`,
    `Papers.«arxiv-2509.22375».harris_ineq_antitone_pi`,
    `Papers.«arxiv-2509.22375».harris_ineq_iIndepFun`,
    `Papers.«arxiv-2509.22375».harris_ineq_antitone_iIndepFun`.
  - `\label{corollary:cumulant_props}`: `Papers.«arxiv-2509.22375».cgf_sub_integral_nonneg`,
    `Papers.«arxiv-2509.22375».hasDerivAt_cgf_sub_integral`,
    `Papers.«arxiv-2509.22375».deriv_cgf_sub_integral_nonneg_of_pos`,
    `Papers.«arxiv-2509.22375».deriv_cgf_sub_integral_nonpos_of_neg`.
-/

public section

namespace Papers.arxiv_2509_22375

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Exponential cumulant kernel `psi` and normalized slope `alpha` -/

section PsiAndAlpha

/-- The exponential cumulant kernel $\psi(x) = e^x - x - 1$. -/
noncomputable def psi (x : ℝ) : ℝ :=
  Real.exp x - x - 1

/-- Function-level unfolding of `psi`. -/
theorem psi_def : psi = fun x ↦ Real.exp x - x - 1 := (rfl)

/-- Pointwise evaluation of `psi`. -/
@[simp, grind =]
theorem psi_apply (x : ℝ) : psi x = Real.exp x - x - 1 := (rfl)

/-- The cumulant kernel $\psi$ vanishes at zero. -/
theorem psi_zero : psi 0 = 0 := by
  simp [psi]

/-- The cumulant kernel $\psi(x) = e^x - x - 1$ is everywhere nonnegative. -/
theorem psi_nonneg (x : ℝ) : 0 ≤ psi x := by
  dsimp only [psi]
  linarith [Real.add_one_le_exp x]

/-- The cumulant kernel $\psi(x) = e^x - x - 1$ is strictly positive for $x \neq 0$. -/
theorem psi_pos_of_ne_zero {x : ℝ} (hx : x ≠ 0) : 0 < psi x := by
  dsimp only [psi]
  linarith [Real.add_one_lt_exp hx]

/-- Global convexity of $\psi(x) = e^x - x - 1$ on $\mathbb{R}$. -/
theorem convexOn_psi : ConvexOn ℝ univ psi := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hexp := convexOn_exp.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [psi_apply, smul_eq_mul] at hexp ⊢
  have haff : a * x + b * y + 1 = a * (x + 1) + b * (y + 1) := by
    calc a * x + b * y + 1
        = a * x + b * y + (a + b) * 1 := by rw [hab, one_mul]
      _ = a * (x + 1) + b * (y + 1) := by ring
  linarith

private lemma monotone_half_sq_sub_psi_neg :
    Monotone (fun t : ℝ ↦ t ^ 2 / 2 - psi (-t)) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 - psi (-s)) (psi (-t)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      simpa using (hasDerivAt_pow 2 t).div_const 2
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have h3 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) - (-s) - 1) (-Real.exp (-t) + 1) t := by
      convert (h2.sub (hasDerivAt_neg t)).sub (hasDerivAt_const t (1 : ℝ)) using 1
      ring
    convert h1.sub h3 using 1
    · ext s; simp [psi_apply]
    · simp [psi_apply]; ring
  exact monotone_of_deriv_nonneg (fun t ↦ (hd t).differentiableAt)
    (fun t ↦ by rw [(hd t).deriv]; exact psi_nonneg (-t))

/-- Sub-quadratic upper bound $\psi(-x) \leq x^2 / 2$ for $x \geq 0$. -/
theorem psi_neg_le_half_sq {x : ℝ} (hx : 0 ≤ x) : psi (-x) ≤ x ^ 2 / 2 := by
  have h := monotone_half_sq_sub_psi_neg hx
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero, psi_zero,
    sub_self] at h
  linarith

/-- Super-quadratic lower bound $x^2 / 2 \leq \psi(-x)$ for $x \leq 0$. -/
theorem half_sq_le_psi_neg {x : ℝ} (hx : x ≤ 0) : x ^ 2 / 2 ≤ psi (-x) := by
  have h := monotone_half_sq_sub_psi_neg hx
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero, psi_zero,
    sub_self] at h
  linarith

/-- The normalized cumulant slope $\alpha(x, \lambda) = \frac{\psi(-\lambda x)}{x\,\psi(-\lambda)}$.
-/
noncomputable def alpha (x lam : ℝ) : ℝ :=
  psi (-lam * x) / (x * psi (-lam))

/-- Function-level unfolding of `alpha`. -/
theorem alpha_def : alpha = fun x lam ↦ psi (-lam * x) / (x * psi (-lam)) := (rfl)

/-- Pointwise evaluation of `alpha`. -/
@[simp, grind =]
theorem alpha_apply (x lam : ℝ) : alpha x lam = psi (-lam * x) / (x * psi (-lam)) := (rfl)

/-- Monotonicity of $x \mapsto \alpha(x, \lambda)$ on $(0, M]$ for every $\lambda \neq 0$. -/
theorem alpha_le_alpha_of_mem_Ioc {x M lam : ℝ} (hx : 0 < x) (hxM : x ≤ M) (hlam : lam ≠ 0) :
    alpha x lam ≤ alpha M lam := by
  have hM : 0 < M := hx.trans_le hxM
  have hpsi_lam : 0 < psi (-lam) := psi_pos_of_ne_zero (neg_ne_zero.mpr hlam)
  set t : ℝ := x / M
  have ht0 : 0 ≤ t := div_nonneg hx.le hM.le
  have ht1 : t ≤ 1 := (div_le_one hM).mpr hxM
  have hconv := convexOn_psi.2 (mem_univ (-lam * M)) (mem_univ (0 : ℝ))
    ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1)
  have hcomb : t * (-lam * M) = -lam * x := by
    dsimp only [t]
    rw [show (x / M) * (-lam * M) = -lam * ((x / M) * M) by ring, div_mul_cancel₀ _ hM.ne']
  simp only [smul_eq_mul, psi_zero, mul_zero, add_zero] at hconv
  rw [hcomb] at hconv
  simp only [alpha_apply]
  have hden_pos : 0 < x * psi (-lam) := mul_pos hx hpsi_lam
  calc psi (-lam * x) / (x * psi (-lam))
      ≤ (t * psi (-lam * M)) / (x * psi (-lam)) :=
        div_le_div_of_nonneg_right hconv hden_pos.le
    _ = psi (-lam * M) / (M * psi (-lam)) := by
        dsimp only [t]
        field_simp [hx.ne', hM.ne', hpsi_lam.ne']

/-- Exact partial derivative of $x \mapsto \alpha(x, \lambda)$ for $x \neq 0$ and
$\lambda \neq 0$. -/
theorem hasDerivAt_alpha {x lam : ℝ} (hx : x ≠ 0) (hlam : lam ≠ 0) :
    HasDerivAt (fun x ↦ alpha x lam)
      ((Real.exp (lam * x) - lam * x - 1) * Real.exp (lam - lam * x) /
        (((lam - 1) * Real.exp lam + 1) * x ^ 2)) x := by
  have hpsi_lam : psi (-lam) ≠ 0 := (psi_pos_of_ne_zero (neg_ne_zero.mpr hlam)).ne'
  have hden : x * psi (-lam) ≠ 0 := mul_ne_zero hx hpsi_lam
  have hnum : HasDerivAt (fun s : ℝ ↦ psi (-lam * s)) (-lam * Real.exp (-lam * x) + lam) x := by
    have hmul : HasDerivAt (fun s : ℝ ↦ -lam * s) (-lam) x := by
      simpa using (hasDerivAt_id x).const_mul (-lam)
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-lam * s)) (Real.exp (-lam * x) * (-lam)) x :=
      (Real.hasDerivAt_exp (-lam * x)).comp x hmul
    convert (hexp.sub hmul).sub (hasDerivAt_const x (1 : ℝ)) using 1
    · ext s; simp [psi_apply]
    · ring
  have hden_deriv : HasDerivAt (fun s : ℝ ↦ s * psi (-lam)) (psi (-lam)) x := by
    simpa using (hasDerivAt_id x).mul_const (psi (-lam))
  convert hnum.div hden_deriv hden using 1
  · ext s; rfl
  have hexp_lam : Real.exp lam * Real.exp (-lam) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexp_lx : Real.exp (lam * x) * Real.exp (-lam * x) = 1 := by
    rw [← Real.exp_add, show lam * x + -lam * x = 0 by ring, Real.exp_zero]
  have hexp_diff : Real.exp (lam - lam * x) * Real.exp (-lam) = Real.exp (-lam * x) := by
    rw [← Real.exp_add]; congr 1; ring
  have hden_fac : ((lam - 1) * Real.exp lam + 1) * Real.exp (-lam) = psi (-lam) := by
    simp only [psi_apply]
    calc ((lam - 1) * Real.exp lam + 1) * Real.exp (-lam)
        = (lam - 1) * (Real.exp lam * Real.exp (-lam)) + Real.exp (-lam) := by ring
      _ = Real.exp (-lam) - -lam - 1 := by rw [hexp_lam]; ring
  have hnum_fac : ((Real.exp (lam * x) - lam * x - 1) * Real.exp (lam - lam * x)) *
      Real.exp (-lam) = 1 + (-lam * x - 1) * Real.exp (-lam * x) := by
    calc ((Real.exp (lam * x) - lam * x - 1) * Real.exp (lam - lam * x)) * Real.exp (-lam)
        = (Real.exp (lam * x) - lam * x - 1) * (Real.exp (lam - lam * x) * Real.exp (-lam)) := by
            ring
      _ = Real.exp (lam * x) * Real.exp (-lam * x) + (-lam * x - 1) * Real.exp (-lam * x) := by
            rw [hexp_diff]; ring
      _ = 1 + (-lam * x - 1) * Real.exp (-lam * x) := by rw [hexp_lx]
  have hexp_ne : Real.exp (-lam) ≠ 0 := (Real.exp_pos (-lam)).ne'
  rw [← mul_div_mul_right _ _ hexp_ne, hnum_fac,
    show (((lam - 1) * Real.exp lam + 1) * x ^ 2) * Real.exp (-lam) =
      (((lam - 1) * Real.exp lam + 1) * Real.exp (-lam)) * x ^ 2 by ring,
    hden_fac]
  field_simp [hx, hpsi_lam]
  simp only [psi_apply]
  ring

/-- Linear upper bound $\psi(-\lambda x) \leq x\,\frac{\psi(-\lambda M)}{M}$ for $x \in [0, M]$
and arbitrary $\lambda \in \mathbb{R}$. -/
theorem psi_neg_mul_le {x M : ℝ} (hM : 0 < M) (hx0 : 0 ≤ x) (hxM : x ≤ M) (lam : ℝ) :
    psi (-lam * x) ≤ x * (psi (-lam * M) / M) := by
  rcases eq_or_ne lam 0 with rfl | hlam
  · simp
  · rcases hx0.eq_or_lt with rfl | hx
    · simp
    · have halpha := alpha_le_alpha_of_mem_Ioc hx hxM hlam
      simp only [alpha_apply] at halpha
      have hpsi_lam : 0 < psi (-lam) := psi_pos_of_ne_zero (neg_ne_zero.mpr hlam)
      have hden_pos : 0 < x * psi (-lam) := mul_pos hx hpsi_lam
      have hmul := (div_le_iff₀ hden_pos).mp halpha
      calc psi (-lam * x)
          ≤ psi (-lam * M) / (M * psi (-lam)) * (x * psi (-lam)) := hmul
        _ = x * (psi (-lam * M) / M) := by
            field_simp [hx.ne', hM.ne', hpsi_lam.ne']

end PsiAndAlpha

/-! ### 2. Modified logarithmic Sobolev inequality -/

section ModifiedLogSobolev

private lemma nonempty_of_isProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] : Nonempty Ω := by
  by_contra hne
  have h1 : P Set.univ = 1 := measure_univ
  simp [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hne)] at h1

private lemma integrable_exp_mul_of_bdd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z) {C : ℝ} (hC : ∀ ω, |Z ω| ≤ C)
    (lam : ℝ) :
    Integrable (fun ω ↦ Real.exp (lam * Z ω)) P := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (nonempty_of_isProb (P := P)).some)
  refine Integrable.of_bound ((hZ.const_mul lam).exp.aestronglyMeasurable)
    (Real.exp (|lam| * C)) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC ω) (abs_nonneg lam)))

private lemma integrable_mul_exp_mul_of_bdd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z) {C : ℝ} (hC : ∀ ω, |Z ω| ≤ C)
    (lam : ℝ) :
    Integrable (fun ω ↦ Z ω * Real.exp (lam * Z ω)) P := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (nonempty_of_isProb (P := P)).some)
  refine Integrable.of_bound ((hZ.mul (hZ.const_mul lam).exp).aestronglyMeasurable)
    (C * Real.exp (|lam| * C)) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_mul (hC ω) (Real.exp_le_exp.mpr ((le_abs_self _).trans
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC ω) (abs_nonneg lam))))
    (Real.exp_nonneg _) hC0

/-- **Modified logarithmic Sobolev inequality on product spaces**: for any finite family of
probability spaces, any bounded measurable observable $f$, any coordinate-independent bounded
measurable observables $g_i$ (satisfying $g_i(\mathrm{update}(x, i, y)) = g_i(x)$), and any
$\lambda \in \mathbb{R}$,
$$\lambda\,\mathbb{E}[f e^{\lambda f}] - \mathbb{E}[e^{\lambda f}]\log \mathbb{E}[e^{\lambda f}]
  \leq \sum_i \mathbb{E}[e^{\lambda f}\,\psi(-\lambda(f - g_i))].$$ -/
theorem modified_log_sobolev_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C)
    {g : ι → (∀ j, α j) → ℝ} (hg : ∀ i, Measurable (g i))
    (hg_indep : ∀ i x y, g i (Function.update x i y) = g i x)
    (hg_bdd : ∃ C', ∀ i x, |g i x| ≤ C') (lam : ℝ) :
    lam * ∫ x, f x * Real.exp (lam * f x) ∂(Measure.pi μ) -
        (∫ x, Real.exp (lam * f x) ∂(Measure.pi μ)) *
          Real.log (∫ x, Real.exp (lam * f x) ∂(Measure.pi μ)) ≤
      ∑ i : ι, ∫ x, Real.exp (lam * f x) * psi (-lam * (f x - g i x)) ∂(Measure.pi μ) := by
  obtain ⟨C, hC⟩ := hf_bdd
  obtain ⟨C', hC'⟩ := hg_bdd
  let P : Measure (∀ i, α i) := Measure.pi μ
  let E : (∀ i, α i) → ℝ := fun x ↦ Real.exp (lam * f x)
  have hE_meas : Measurable E := (hf.const_mul lam).exp
  have hE_int : Integrable E P := integrable_exp_mul_of_bdd hf hC lam
  have hfE_int : Integrable (fun x ↦ f x * E x) P := integrable_mul_exp_mul_of_bdd hf hC lam
  have hElog_eq : (fun x ↦ E x * Real.log (E x)) = fun x ↦ lam * (f x * E x) := by
    ext x
    dsimp only [E]
    rw [Real.log_exp]
    ring
  have hElog_int : Integrable (fun x ↦ E x * Real.log (E x)) P := by
    rw [hElog_eq]
    exact hfE_int.const_mul lam
  have hlhs : P.entropy E =
      lam * ∫ x, f x * E x ∂P - (∫ x, E x ∂P) * Real.log (∫ x, E x ∂P) := by
    rw [Measure.entropy_def, hElog_eq, integral_const_mul]
  rw [← hlhs]
  refine (Measure.entropy_pi_le μ (fun _ ↦ (Real.exp_pos _).le) hE_int hElog_int).trans ?_
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let H : (∀ j, α j) → ℝ := fun x ↦ E x * psi (-lam * (f x - g i x))
  have hH_meas : Measurable H := by
    have hdiff : Measurable (fun x ↦ -lam * (f x - g i x)) :=
      (hf.sub (hg i)).const_mul (-lam)
    exact hE_meas.mul ((hdiff.exp.sub hdiff).sub measurable_const)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC fun j ↦ (nonempty_of_isProb (P := μ j)).some)
  have hC'0 : 0 ≤ C' :=
    (abs_nonneg _).trans (hC' i fun j ↦ (nonempty_of_isProb (P := μ j)).some)
  have hB_nn : 0 ≤ Real.exp (|lam| * (C + C')) + |lam| * (C + C') + 1 := by positivity
  have hH_int : Integrable H P := by
    refine Integrable.of_bound hH_meas.aestronglyMeasurable
      (Real.exp (|lam| * C) * (Real.exp (|lam| * (C + C')) + |lam| * (C + C') + 1))
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (psi_nonneg _))]
    have hE_le : E x ≤ Real.exp (|lam| * C) :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans
        (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg lam)))
    have harg : |-lam * (f x - g i x)| ≤ |lam| * (C + C') := by
      rw [abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_left
        ((abs_sub _ _).trans (add_le_add (hC x) (hC' i x))) (abs_nonneg lam)
    have hpsi_le : psi (-lam * (f x - g i x)) ≤
        Real.exp (|lam| * (C + C')) + |lam| * (C + C') + 1 := by
      dsimp only [psi]
      have h1 : Real.exp (-lam * (f x - g i x)) ≤ Real.exp (|lam| * (C + C')) :=
        Real.exp_le_exp.mpr ((le_abs_self _).trans harg)
      have h2 : -(-lam * (f x - g i x)) ≤ |lam| * (C + C') := (neg_le_abs _).trans harg
      linarith
    exact mul_le_mul hE_le hpsi_le (psi_nonneg _) (Real.exp_nonneg _)
  have hmp := TauCeti.measurePreserving_update_prod_pi μ i
  have hH_comp : Integrable (fun p : (∀ j, α j) × α i ↦ H (Function.update p.1 i p.2))
      (P.prod (μ i)) :=
    hmp.integrable_comp_of_integrable hH_int
  have hlhs_int : Integrable (fun x ↦ (μ i).entropy (fun y ↦ E (Function.update x i y))) P :=
    Measure.integrable_entropy_update_pi μ (fun _ ↦ (Real.exp_pos _).le) hE_int hElog_int i
  have hslice_le : ∀ x, (μ i).entropy (fun y ↦ E (Function.update x i y)) ≤
      ∫ y, H (Function.update x i y) ∂(μ i) := by
    intro x
    have hslice_E : Integrable (fun y ↦ E (Function.update x i y)) (μ i) :=
      integrable_exp_mul_of_bdd (hf.comp (measurable_update x)) (fun y ↦ hC _) lam
    have hslice_Elog : Integrable
        (fun y ↦ E (Function.update x i y) * Real.log (E (Function.update x i y))) (μ i) := by
      have heq : (fun y ↦ E (Function.update x i y) * Real.log (E (Function.update x i y))) =
          fun y ↦ lam * (f (Function.update x i y) * E (Function.update x i y)) := by
        ext y; dsimp only [E]; rw [Real.log_exp]; ring
      rw [heq]
      exact (integrable_mul_exp_mul_of_bdd (hf.comp (measurable_update x))
        (fun y ↦ hC _) lam).const_mul lam
    refine (Measure.entropy_le_integral_entropyDefect (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      hslice_E hslice_Elog (Real.exp_pos (lam * g i x))).trans_eq ?_
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    set x' := Function.update x i y
    have hgx' : g i x' = g i x := hg_indep i x y
    have hexp_t : E x' * Real.exp (-lam * (f x' - g i x')) = Real.exp (lam * g i x) := by
      dsimp only [E]
      rw [← Real.exp_add, ← hgx']
      congr 1
      ring
    dsimp only [E, H]
    rw [entropyDefect_apply, Real.log_exp, Real.log_exp, psi_apply, hgx']
    have hmul : Real.exp (lam * f x') *
        (Real.exp (-lam * (f x' - g i x)) - -lam * (f x' - g i x) - 1) =
        Real.exp (lam * f x') * Real.exp (-lam * (f x' - g i x)) +
        Real.exp (lam * f x') * (lam * f x') -
        Real.exp (lam * f x') * (lam * g i x) - Real.exp (lam * f x') := by ring
    rw [hmul, ← hgx', hexp_t]
    dsimp only [x']
    rw [hgx']
    ring
  calc ∫ x, (μ i).entropy (fun y ↦ E (Function.update x i y)) ∂P
      ≤ ∫ x, (∫ y, H (Function.update x i y) ∂(μ i)) ∂P :=
        integral_mono hlhs_int hH_comp.integral_prod_left hslice_le
    _ = ∫ x, H x ∂P :=
        TauCeti.integral_integral_update_pi μ i hH_int

/-- **Modified logarithmic Sobolev inequality for mutually independent random variables**:
for any finite family of mutually independent random variables $X_i : \Omega \to \alpha_i$, any
bounded measurable $f : (\prod_i \alpha_i) \to \mathbb{R}$, any coordinate-independent bounded
measurable $g_i$, and any $\lambda \in \mathbb{R}$,
$$\lambda\,\mathbb{E}[f(X) e^{\lambda f(X)}] -
    \mathbb{E}[e^{\lambda f(X)}]\log \mathbb{E}[e^{\lambda f(X)}]
  \leq \sum_i \mathbb{E}[e^{\lambda f(X)}\,\psi(-\lambda(f(X) - g_i(X)))].$$ -/
theorem modified_log_sobolev_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {P : Measure Ω} {X : ∀ i, Ω → α i}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C)
    {g : ι → (∀ j, α j) → ℝ} (hg : ∀ i, Measurable (g i))
    (hg_indep : ∀ i x y, g i (Function.update x i y) = g i x)
    (hg_bdd : ∃ C', ∀ i x, |g i x| ≤ C') (lam : ℝ) :
    lam * ∫ ω, f (fun j ↦ X j ω) * Real.exp (lam * f (fun j ↦ X j ω)) ∂P -
        (∫ ω, Real.exp (lam * f (fun j ↦ X j ω)) ∂P) *
          Real.log (∫ ω, Real.exp (lam * f (fun j ↦ X j ω)) ∂P) ≤
      ∑ i : ι, ∫ ω, Real.exp (lam * f (fun j ↦ X j ω)) *
        psi (-lam * (f (fun j ↦ X j ω) - g i (fun j ↦ X j ω))) ∂P := by
  have hP_prob : IsProbabilityMeasure P := hX_indep.isProbabilityMeasure
  let Φ : Ω → ∀ i, α i := fun ω i ↦ X i ω
  have hΦ : Measurable Φ := measurable_pi_iff.mpr hX_meas
  let μ : ∀ i, Measure (α i) := fun i ↦ P.map (X i)
  have hμ_prob : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦
    ⟨by rw [Measure.map_apply_of_aemeasurable (hX_meas i).aemeasurable .univ,
      Set.preimage_univ, measure_univ]⟩
  have hmap : P.map Φ = Measure.pi μ :=
    hX_indep.map_fun_eq_pi_map fun i ↦ (hX_meas i).aemeasurable
  have h_push : ∀ {φ : (∀ i, α i) → ℝ}, Measurable φ →
      ∫ ω, φ (Φ ω) ∂P = ∫ x, φ x ∂(Measure.pi μ) := by
    intro φ hφ
    rw [← hmap, integral_map hΦ.aemeasurable hφ.aestronglyMeasurable]
  have h1 : ∫ ω, f (Φ ω) * Real.exp (lam * f (Φ ω)) ∂P =
      ∫ x, f x * Real.exp (lam * f x) ∂(Measure.pi μ) :=
    h_push (hf.mul (hf.const_mul lam).exp)
  have h2 : ∫ ω, Real.exp (lam * f (Φ ω)) ∂P =
      ∫ x, Real.exp (lam * f x) ∂(Measure.pi μ) :=
    h_push ((hf.const_mul lam).exp)
  have h3 : ∀ i : ι, ∫ ω, Real.exp (lam * f (Φ ω)) * psi (-lam * (f (Φ ω) - g i (Φ ω))) ∂P =
      ∫ x, Real.exp (lam * f x) * psi (-lam * (f x - g i x)) ∂(Measure.pi μ) := by
    intro i
    have hdiff : Measurable (fun x ↦ -lam * (f x - g i x)) :=
      (hf.sub (hg i)).const_mul (-lam)
    exact h_push ((hf.const_mul lam).exp.mul ((hdiff.exp.sub hdiff).sub measurable_const))
  dsimp only [Φ] at h1 h2 h3
  rw [h1, h2]
  simp_rw [h3]
  exact modified_log_sobolev_pi μ hf hf_bdd hg hg_indep hg_bdd lam

end ModifiedLogSobolev

/-! ### 3. Harris's monotone and antitone inequalities -/

section HarrisInequality

private lemma memLp_two_of_bdd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Ω → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ ω, |F ω| ≤ C) :
    MemLp F 2 P :=
  MemLp.of_bound hF.aestronglyMeasurable C
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hC ω)

/-- **Harris's monotone inequality on product spaces**: for bounded measurable coordinatewise
nondecreasing functions $f, g : (\iota \to \mathbb{R}) \to \mathbb{R}$ under a finite product of
probability measures on $\mathbb{R}$,
$\mathbb{E}[f]\,\mathbb{E}[g] \leq \mathbb{E}[f\,g]$. -/
theorem harris_ineq_pi {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {f g : (ι → ℝ) → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_bdd : ∃ C, ∀ x, |f x| ≤ C) (hg_bdd : ∃ C', ∀ x, |g x| ≤ C')
    (hf_mono : Monotone f) (hg_mono : Monotone g) :
    (∫ x, f x ∂Measure.pi μ) * (∫ x, g x ∂Measure.pi μ) ≤
      ∫ x, f x * g x ∂Measure.pi μ := by
  obtain ⟨C, hC⟩ := hf_bdd
  obtain ⟨C', hC'⟩ := hg_bdd
  have hf2 : MemLp f 2 (Measure.pi μ) := memLp_two_of_bdd hf_meas hC
  have hg2 : MemLp g 2 (Measure.pi μ) := memLp_two_of_bdd hg_meas hC'
  have hcov := (isPosAssociated_pi μ).covariance_comp_fintype_nonneg
    hf_mono hg_mono hf_meas hg_meas hf2 hg2
  rw [covariance_eq_sub hf2 hg2] at hcov
  dsimp only [Pi.mul_apply] at hcov
  linarith

/-- **Harris's antitone inequality on product spaces**: if $f$ is coordinatewise nonincreasing and
$g$ is coordinatewise nondecreasing (both bounded and measurable), then
$\mathbb{E}[f\,g] \leq \mathbb{E}[f]\,\mathbb{E}[g]$. -/
theorem harris_ineq_antitone_pi {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {f g : (ι → ℝ) → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_bdd : ∃ C, ∀ x, |f x| ≤ C) (hg_bdd : ∃ C', ∀ x, |g x| ≤ C')
    (hf_anti : Antitone f) (hg_mono : Monotone g) :
    ∫ x, f x * g x ∂Measure.pi μ ≤
      (∫ x, f x ∂Measure.pi μ) * (∫ x, g x ∂Measure.pi μ) := by
  obtain ⟨C, hC⟩ := hf_bdd
  have h := harris_ineq_pi μ hf_meas.neg hg_meas
    ⟨C, fun x ↦ by simpa [abs_neg] using hC x⟩ hg_bdd hf_anti.neg hg_mono
  simp_rw [Pi.neg_apply, neg_mul, integral_neg] at h
  linarith

/-- **Harris's monotone inequality for mutually independent real-valued random variables**:
if $X_i : \Omega \to \mathbb{R}$ are mutually independent and $f, g : (\iota \to \mathbb{R}) \to
\mathbb{R}$ are bounded measurable coordinatewise nondecreasing functions, then
$\mathbb{E}[f(X)]\,\mathbb{E}[g(X)] \leq \mathbb{E}[f(X)\,g(X)]$. -/
theorem harris_ineq_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {P : Measure Ω} {X : ι → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    {f g : (ι → ℝ) → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_bdd : ∃ C, ∀ x, |f x| ≤ C) (hg_bdd : ∃ C', ∀ x, |g x| ≤ C')
    (hf_mono : Monotone f) (hg_mono : Monotone g) :
    (∫ ω, f (fun i ↦ X i ω) ∂P) * (∫ ω, g (fun i ↦ X i ω) ∂P) ≤
      ∫ ω, f (fun i ↦ X i ω) * g (fun i ↦ X i ω) ∂P := by
  have hP_prob : IsProbabilityMeasure P := hX_indep.isProbabilityMeasure
  obtain ⟨C, hC⟩ := hf_bdd
  obtain ⟨C', hC'⟩ := hg_bdd
  have hΦ : Measurable (fun ω (i : ι) ↦ X i ω) := measurable_pi_iff.mpr hX_meas
  have hf2 : MemLp (fun ω ↦ f (fun i ↦ X i ω)) 2 P :=
    memLp_two_of_bdd (hf_meas.comp hΦ) (fun ω ↦ hC _)
  have hg2 : MemLp (fun ω ↦ g (fun i ↦ X i ω)) 2 P :=
    memLp_two_of_bdd (hg_meas.comp hΦ) (fun ω ↦ hC' _)
  have hcov :=
    (hX_indep.isPosAssociated fun i ↦ (hX_meas i).aemeasurable).covariance_comp_fintype_nonneg
      hf_mono hg_mono hf_meas hg_meas hf2 hg2
  rw [covariance_eq_sub hf2 hg2] at hcov
  dsimp only [Pi.mul_apply] at hcov
  linarith

/-- **Harris's antitone inequality for mutually independent real-valued random variables**:
if $X_i : \Omega \to \mathbb{R}$ are mutually independent, $f$ is coordinatewise nonincreasing, and
$g$ is coordinatewise nondecreasing (both bounded and measurable), then
$\mathbb{E}[f(X)\,g(X)] \leq \mathbb{E}[f(X)]\,\mathbb{E}[g(X)]$. -/
theorem harris_ineq_antitone_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {P : Measure Ω} {X : ι → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    {f g : (ι → ℝ) → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_bdd : ∃ C, ∀ x, |f x| ≤ C) (hg_bdd : ∃ C', ∀ x, |g x| ≤ C')
    (hf_anti : Antitone f) (hg_mono : Monotone g) :
    ∫ ω, f (fun i ↦ X i ω) * g (fun i ↦ X i ω) ∂P ≤
      (∫ ω, f (fun i ↦ X i ω) ∂P) * (∫ ω, g (fun i ↦ X i ω) ∂P) := by
  obtain ⟨C, hC⟩ := hf_bdd
  have h := harris_ineq_iIndepFun hX_meas hX_indep hf_meas.neg hg_meas
    ⟨C, fun x ↦ by simpa [abs_neg] using hC x⟩ hg_bdd hf_anti.neg hg_mono
  simp_rw [Pi.neg_apply, neg_mul, integral_neg] at h
  linarith

end HarrisInequality

/-! ### 4. Centered cumulant-generating function properties -/

section CenteredCGF

private lemma centered_bdd_props {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z) (hZ_bdd : ∃ C, ∀ ω, |Z ω| ≤ C) :
    let Y : Ω → ℝ := fun ω ↦ Z ω - ∫ y, Z y ∂P
    Measurable Y ∧ (∃ M, ∀ ω, |Y ω| ≤ M) ∧ ∫ ω, Y ω ∂P = 0 := by
  obtain ⟨C, hC⟩ := hZ_bdd
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (nonempty_of_isProb (P := P)).some)
  have hZ_int : Integrable Z P := Integrable.of_bound hZ.aestronglyMeasurable C
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hC ω)
  have hm_le : |∫ y, Z y ∂P| ≤ C := by
    calc |∫ y, Z y ∂P|
        ≤ ∫ y, ‖Z y‖ ∂P := norm_integral_le_integral_norm Z
      _ ≤ ∫ _, C ∂P := integral_mono hZ_int.norm (integrable_const C)
            (fun y ↦ by rw [Real.norm_eq_abs]; exact hC y)
      _ = C := by simp
  refine ⟨hZ.sub measurable_const, ⟨2 * C, fun ω ↦ ?_⟩, ?_⟩
  · calc |Z ω - ∫ y, Z y ∂P|
        ≤ |Z ω| + |∫ y, Z y ∂P| := abs_sub _ _
      _ ≤ 2 * C := by linarith [hC ω]
  · rw [integral_sub hZ_int (integrable_const _)]
    simp

/-- Nonnegativity of the centered cumulant-generating function
$G(\lambda) = \log \mathbb{E}[e^{\lambda (Z - \mathbb{E}[Z])}]$ for all $\lambda \in \mathbb{R}$. -/
theorem cgf_sub_integral_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z)
    (hZ_bdd : ∃ C, ∀ ω, |Z ω| ≤ C) (lam : ℝ) :
    0 ≤ cgf (fun ω ↦ Z ω - ∫ y, Z y ∂P) P lam := by
  obtain ⟨hY_meas, ⟨M, hM⟩, hY_mean⟩ := centered_bdd_props P hZ hZ_bdd
  let Y : Ω → ℝ := fun ω ↦ Z ω - ∫ y, Z y ∂P
  have hY_int : Integrable Y P := Integrable.of_bound hY_meas.aestronglyMeasurable M
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hM ω)
  have hE_int : Integrable (fun ω ↦ Real.exp (lam * Y ω)) P :=
    integrable_exp_mul_of_bdd hY_meas hM lam
  have hjensen : Real.exp (∫ ω, lam * Y ω ∂P) ≤ ∫ ω, Real.exp (lam * Y ω) ∂P :=
    convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ ↦ mem_univ _) (hY_int.const_mul lam) hE_int
  rw [integral_const_mul, hY_mean, mul_zero, Real.exp_zero] at hjensen
  exact Real.log_nonneg hjensen

/-- Exact derivative formula for the centered cumulant-generating function
$G(\lambda) = \log \mathbb{E}[e^{\lambda (Z - \mathbb{E}[Z])}]$. -/
theorem hasDerivAt_cgf_sub_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z)
    (hZ_bdd : ∃ C, ∀ ω, |Z ω| ≤ C) (lam : ℝ) :
    HasDerivAt (fun s ↦ cgf (fun ω ↦ Z ω - ∫ y, Z y ∂P) P s)
      ((∫ ω, (Z ω - ∫ y, Z y ∂P) * Real.exp (lam * (Z ω - ∫ y, Z y ∂P)) ∂P) /
        mgf (fun ω ↦ Z ω - ∫ y, Z y ∂P) P lam) lam := by
  obtain ⟨hY_meas, ⟨M, hM⟩, _⟩ := centered_bdd_props P hZ hZ_bdd
  let Y : Ω → ℝ := fun ω ↦ Z ω - ∫ y, Z y ∂P
  have hint_all : integrableExpSet Y P = univ := by
    ext s
    simp only [integrableExpSet, Set.mem_ofPred_eq, mem_univ, iff_true]
    exact integrable_exp_mul_of_bdd hY_meas hM s
  have hmem : lam ∈ interior (integrableExpSet Y P) := by
    rw [hint_all, interior_univ]
    exact mem_univ lam
  have hpos : mgf Y P lam ≠ 0 := (mgf_pos (integrable_exp_mul_of_bdd hY_meas hM lam)).ne'
  exact (hasDerivAt_mgf hmem).log hpos

/-- Nonnegativity of the derivative of the centered cumulant-generating function for $\lambda > 0$.
-/
theorem deriv_cgf_sub_integral_nonneg_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z)
    (hZ_bdd : ∃ C, ∀ ω, |Z ω| ≤ C) {lam : ℝ} (hlam : 0 < lam) :
    0 ≤ deriv (fun s ↦ cgf (fun ω ↦ Z ω - ∫ y, Z y ∂P) P s) lam := by
  rw [(hasDerivAt_cgf_sub_integral hZ hZ_bdd lam).deriv]
  obtain ⟨hY_meas, ⟨M, hM⟩, hY_mean⟩ := centered_bdd_props P hZ hZ_bdd
  let Y : Ω → ℝ := fun ω ↦ Z ω - ∫ y, Z y ∂P
  have hE_int : Integrable (fun ω ↦ Real.exp (lam * Y ω)) P :=
    integrable_exp_mul_of_bdd hY_meas hM lam
  have hmgf_pos : 0 < mgf Y P lam := mgf_pos hE_int
  refine div_nonneg ?_ hmgf_pos.le
  have hY2 : MemLp Y 2 P := memLp_two_of_bdd hY_meas hM
  have hE2 : MemLp (fun ω ↦ Real.exp (lam * Y ω)) 2 P := by
    refine MemLp.of_bound ((hY_meas.const_mul lam).exp.aestronglyMeasurable)
      (Real.exp (|lam| * M)) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM ω) (abs_nonneg lam)))
  have hmono_exp : Monotone (fun x : ℝ ↦ Real.exp (lam * x)) :=
    fun a b hab ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab hlam.le)
  have hcov := (monotone_id (α := ℝ)).covariance_comp_nonneg hmono_exp Y hY2 hE2
  dsimp only [id_eq] at hcov
  rw [covariance_eq_sub hY2 hE2, hY_mean, zero_mul, sub_zero] at hcov
  dsimp only [Pi.mul_apply] at hcov
  exact hcov

/-- Nonpositivity of the derivative of the centered cumulant-generating function for $\lambda < 0$.
-/
theorem deriv_cgf_sub_integral_nonpos_of_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z)
    (hZ_bdd : ∃ C, ∀ ω, |Z ω| ≤ C) {lam : ℝ} (hlam : lam < 0) :
    deriv (fun s ↦ cgf (fun ω ↦ Z ω - ∫ y, Z y ∂P) P s) lam ≤ 0 := by
  rw [(hasDerivAt_cgf_sub_integral hZ hZ_bdd lam).deriv]
  obtain ⟨hY_meas, ⟨M, hM⟩, hY_mean⟩ := centered_bdd_props P hZ hZ_bdd
  let Y : Ω → ℝ := fun ω ↦ Z ω - ∫ y, Z y ∂P
  have hE_int : Integrable (fun ω ↦ Real.exp (lam * Y ω)) P :=
    integrable_exp_mul_of_bdd hY_meas hM lam
  have hmgf_pos : 0 < mgf Y P lam := mgf_pos hE_int
  refine div_nonpos_of_nonpos_of_nonneg ?_ hmgf_pos.le
  have hY2 : MemLp Y 2 P := memLp_two_of_bdd hY_meas hM
  have hE2 : MemLp (fun ω ↦ Real.exp (lam * Y ω)) 2 P := by
    refine MemLp.of_bound ((hY_meas.const_mul lam).exp.aestronglyMeasurable)
      (Real.exp (|lam| * M)) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM ω) (abs_nonneg lam)))
  have hanti_exp : Antitone (fun x : ℝ ↦ Real.exp (lam * x)) :=
    fun a b hab ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hab hlam.le)
  have hcov := (monotone_id (α := ℝ)).covariance_comp_nonneg hanti_exp.neg Y hY2 hE2.neg
  dsimp only [id_eq] at hcov
  change 0 ≤ cov[Y, -(fun ω ↦ Real.exp (lam * Y ω)); P] at hcov
  rw [covariance_neg_right, covariance_eq_sub hY2 hE2, hY_mean, zero_mul, sub_zero] at hcov
  dsimp only [Pi.mul_apply] at hcov
  linarith

end CenteredCGF

end Papers.arxiv_2509_22375
