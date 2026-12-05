module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsukasa Yoshida, Kazuho Watanabe,
   "Empirical Bayes Estimation for Lasso-Type Regularizers: Analysis of Automatic Relevance
   Determination", arXiv:2501.11280v2, https://arxiv.org/abs/2501.11280v2. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ScaledErfc

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue

/-!
# Three-Dimensional Group-Lasso Marginal Likelihood Profiles and Sign Analysis

Defines the dimensionless three-dimensional profiles
$f(\Lambda) = \Lambda^3\bigl((2\Lambda^2 + 1)\mathrm{erfcx}(\Lambda) -
\frac{2}{\sqrt{\pi}}\Lambda\bigr)$ and
$g_M(\Lambda) = \Lambda^3\bigl((\Lambda + M)\mathrm{erfcx}(\Lambda + M) -
(\Lambda - M)\mathrm{erfcx}(\Lambda - M)\bigr)$ for $m = 3$ group-lasso empirical Bayes marginal
likelihoods, derives their first derivatives and `atTop` limits, and proves the complete
Appendix D sign analysis: strict positivity of $f'$ on $(0, \infty)$, strict positivity of $g_M'$
on $(0, \infty)$ when $2M^2 \le 3$, and strict unimodality of $g_M$ with unique critical point
$\Lambda^* \in (0, 3/\sqrt{2M^2 - 3})$ when $2M^2 > 3$ (Yoshida and Watanabe,
`main.tex`, Appendix D).

## Main declarations

- `Papers.arxiv_2501_11280.glDimThreeProfileZero`,
  `Papers.arxiv_2501_11280.glDimThreeProfileZero_def`: zero-signal dimensionless $m = 3$
  profile $f(\Lambda)$.
- `Papers.arxiv_2501_11280.glDimThreeProfileNonzero`,
  `Papers.arxiv_2501_11280.glDimThreeProfileNonzero_def`: nonzero-signal dimensionless $m = 3$
  profile $g_M(\Lambda)$.
- `Papers.arxiv_2501_11280.hasDerivAt_glDimThreeProfileZero`,
  `Papers.arxiv_2501_11280.deriv_glDimThreeProfileZero_pos`,
  `Papers.arxiv_2501_11280.tendsto_glDimThreeProfileZero_atTop`: calculus, positivity of $f'$
  on $(0, \infty)$, and asymptotic limit $1/\sqrt{\pi}$ for the zero-signal profile.
- `Papers.arxiv_2501_11280.hasDerivAt_glDimThreeProfileNonzero`,
  `Papers.arxiv_2501_11280.tendsto_glDimThreeProfileNonzero_atTop`: first derivative and
  asymptotic limit $2M/\sqrt{\pi}$ for the nonzero-signal profile.
- `Papers.arxiv_2501_11280.deriv_glDimThreeProfileNonzero_pos_of_two_mul_sq_le_three`,
  `Papers.arxiv_2501_11280.exists_unimodal_glDimThreeProfileNonzero`: Appendix D(B) dichotomy
  at $2M^2 \le 3$ vs. $2M^2 > 3$.

## Source correspondence (`main.tex`)

- Appendix D, Case (A) (lines 614–625): `glDimThreeProfileZero`,
  `hasDerivAt_glDimThreeProfileZero`, `deriv_glDimThreeProfileZero_pos`.
- Appendix D, Case (B) (lines 627–735): `glDimThreeProfileNonzero`,
  `hasDerivAt_glDimThreeProfileNonzero`,
  `deriv_glDimThreeProfileNonzero_pos_of_two_mul_sq_le_three`,
  `exists_unimodal_glDimThreeProfileNonzero`.

## Formalization notes

- Appendix D, Eq. at `main.tex:619` omits the exponential factor $e^{\Lambda^2}$ in front of
  $u(\Lambda)$; the exact factorization is
  $f'(\Lambda) = \frac{2}{\sqrt{\pi}}\Lambda^2(4\Lambda^4+12\Lambda^2+3)e^{\Lambda^2}u(\Lambda)$.
- Appendix D, Eq. at `main.tex:643` prints a `+` sign before
  $\Lambda^2 P_2(\Lambda)\mathrm{erfcx}(\Lambda - M)$; the exact derivative has a `-` sign,
  matching $\phi_1(\Lambda)\phi_2(\Lambda)$ in `main.tex:644`–`652`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2501_11280

/-! ### Dimensionless `m = 3` profiles, derivatives, and asymptotic limits -/

/-- Dimensionless `m = 3` zero-signal marginal likelihood profile
`f(Λ) = Λ^3 * ((2 * Λ^2 + 1) * erfcx Λ - 2 / √π * Λ)`. -/
def glDimThreeProfileZero (Lam : ℝ) : ℝ :=
  Lam ^ 3 * ((2 * Lam ^ 2 + 1) * Real.erfcx Lam - 2 / Real.sqrt Real.pi * Lam)

/-- Unfolding formula for `glDimThreeProfileZero`. -/
theorem glDimThreeProfileZero_def (Lam : ℝ) :
    glDimThreeProfileZero Lam =
      Lam ^ 3 * ((2 * Lam ^ 2 + 1) * Real.erfcx Lam - 2 / Real.sqrt Real.pi * Lam) := by
  rw [glDimThreeProfileZero]

/-- Dimensionless `m = 3` nonzero-signal marginal likelihood profile
`g_M(Λ) = Λ^3 * ((Λ + M) * erfcx (Λ + M) - (Λ - M) * erfcx (Λ - M))`. -/
def glDimThreeProfileNonzero (M Lam : ℝ) : ℝ :=
  Lam ^ 3 * ((Lam + M) * Real.erfcx (Lam + M) - (Lam - M) * Real.erfcx (Lam - M))

/-- Unfolding formula for `glDimThreeProfileNonzero`. -/
theorem glDimThreeProfileNonzero_def (M Lam : ℝ) :
    glDimThreeProfileNonzero M Lam =
      Lam ^ 3 * ((Lam + M) * Real.erfcx (Lam + M) - (Lam - M) * Real.erfcx (Lam - M)) := by
  rw [glDimThreeProfileNonzero]

private def tailInt (a : ℝ) : ℝ := ∫ t in Ioi a, Real.exp (-t ^ 2)

private lemma tailInt_eq_erfcx (a : ℝ) :
    tailInt a = Real.sqrt Real.pi / 2 * Real.exp (-a ^ 2) * Real.erfcx a := by
  dsimp only [tailInt]
  rw [TauCeti.Real.integral_Ioi_exp_neg_sq, Real.erfcx_def]
  calc
    Real.sqrt Real.pi / 2 * TauCeti.Real.erfc a
        = Real.sqrt Real.pi / 2 * (Real.exp (-a ^ 2) * Real.exp (a ^ 2)) *
            TauCeti.Real.erfc a := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = Real.sqrt Real.pi / 2 * Real.exp (-a ^ 2) *
          (Real.exp (a ^ 2) * TauCeti.Real.erfc a) := by ring

private lemma hasDerivAt_tailInt (a : ℝ) :
    HasDerivAt tailInt (-Real.exp (-a ^ 2)) a := by
  have heq : tailInt = fun x : ℝ ↦ Real.sqrt Real.pi / 2 * TauCeti.Real.erfc x := by
    ext x; exact TauCeti.Real.integral_Ioi_exp_neg_sq x
  rw [heq]
  have hd := (TauCeti.Real.hasStrictDerivAt_erfc a).hasDerivAt.const_mul (Real.sqrt Real.pi / 2)
  refine hd.congr_deriv ?_
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi]

private lemma tailInt_pos (a : ℝ) : 0 < tailInt a := by
  rw [tailInt_eq_erfcx]
  exact mul_pos (mul_pos (by positivity) (Real.exp_pos _)) (Real.erfcx_pos a)

private lemma tendsto_tailInt_atTop : Tendsto tailInt atTop (𝓝 0) := by
  have hprod : Tendsto (fun x : ℝ ↦ Real.sqrt Real.pi / 2 * Real.exp (-x ^ 2) * Real.erfcx x)
      atTop (𝓝 (Real.sqrt Real.pi / 2 * 0 * 0)) :=
    ((tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero)))).mul
        Real.tendsto_erfcx_atTop)
  rw [mul_zero] at hprod
  exact hprod.congr fun x ↦ (tailInt_eq_erfcx x).symm

/-- Exact first derivative of `glDimThreeProfileZero` on `ℝ`. -/
theorem hasDerivAt_glDimThreeProfileZero (Lam : ℝ) :
    HasDerivAt glDimThreeProfileZero
      (Lam ^ 2 * (4 * Lam ^ 4 + 12 * Lam ^ 2 + 3) * Real.erfcx Lam -
        2 / Real.sqrt Real.pi * Lam ^ 3 * (2 * Lam ^ 2 + 5)) Lam := by
  have hpoly : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2 + 1) (4 * Lam) Lam :=
    ((((hasDerivAt_pow 2 Lam).const_mul 2).add_const 1).congr_deriv (by ring))
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 / Real.sqrt Real.pi * x) (2 / Real.sqrt Real.pi) Lam :=
    ((hasDerivAt_id Lam).const_mul (2 / Real.sqrt Real.pi)).congr_deriv (by ring)
  have hd_inner := (hpoly.mul (Real.hasDerivAt_erfcx Lam)).sub hlin
  have hd_cub : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * Lam ^ 2) Lam :=
    (hasDerivAt_pow 3 Lam).congr_deriv (by ring)
  have hd := hd_cub.mul hd_inner
  have hfun : ((fun x : ℝ ↦ x ^ 3) *
      ((fun x : ℝ ↦ 2 * x ^ 2 + 1) * Real.erfcx - fun x : ℝ ↦ 2 / Real.sqrt Real.pi * x)) =
      glDimThreeProfileZero := by
    ext x; simp [glDimThreeProfileZero_def]
  rw [hfun] at hd
  exact hd.congr_deriv (by dsimp; ring)

private def uZero (Lam : ℝ) : ℝ :=
  tailInt Lam - Lam * (2 * Lam ^ 2 + 5) / (4 * Lam ^ 4 + 12 * Lam ^ 2 + 3) * Real.exp (-Lam ^ 2)

private lemma hasDerivAt_uZero (Lam : ℝ) :
    HasDerivAt uZero
      (-24 / (4 * Lam ^ 4 + 12 * Lam ^ 2 + 3) ^ 2 * Real.exp (-Lam ^ 2)) Lam := by
  have hden_pos : 0 < 4 * Lam ^ 4 + 12 * Lam ^ 2 + 3 := by positivity
  have hd_num : HasDerivAt (fun x : ℝ ↦ x * (2 * x ^ 2 + 5)) (6 * Lam ^ 2 + 5) Lam := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2 + 5) (4 * Lam) Lam :=
      (((hasDerivAt_pow 2 Lam).const_mul 2).add_const 5).congr_deriv (by ring)
    exact ((hasDerivAt_id Lam).mul h1).congr_deriv (by dsimp [id]; ring)
  have hd_den : HasDerivAt (fun x : ℝ ↦ 4 * x ^ 4 + 12 * x ^ 2 + 3)
      (16 * Lam ^ 3 + 24 * Lam) Lam :=
    ((((hasDerivAt_pow 4 Lam).const_mul 4).add
      ((hasDerivAt_pow 2 Lam).const_mul 12)).add_const 3).congr_deriv (by ring)
  have hd_exp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2))
      ((-2 * Lam) * Real.exp (-Lam ^ 2)) Lam :=
    ((hasDerivAt_pow 2 Lam).neg.exp).congr_deriv (by dsimp; ring)
  have hd_all := (hasDerivAt_tailInt Lam).sub ((hd_num.div hd_den hden_pos.ne').mul hd_exp)
  have hfun : (tailInt -
      ((fun x : ℝ ↦ x * (2 * x ^ 2 + 5)) / fun x : ℝ ↦ 4 * x ^ 4 + 12 * x ^ 2 + 3) *
        fun x : ℝ ↦ Real.exp (-x ^ 2)) = uZero := by
    ext x; simp [uZero]
  rw [hfun] at hd_all
  refine hd_all.congr_deriv ?_
  simp only [Pi.div_apply]
  field_simp [hden_pos.ne']
  ring

private lemma tendsto_uZero_atTop : Tendsto uZero atTop (𝓝 0) := by
  have h_bd : ∀ᶠ Lam : ℝ in atTop,
      |Lam * (2 * Lam ^ 2 + 5) / (4 * Lam ^ 4 + 12 * Lam ^ 2 + 3) * Real.exp (-Lam ^ 2)| ≤
        Real.exp (-Lam ^ 2) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with Lam hLam
    have hden_pos : 0 < 4 * Lam ^ 4 + 12 * Lam ^ 2 + 3 := by positivity
    have hnum_le : Lam * (2 * Lam ^ 2 + 5) ≤ 4 * Lam ^ 4 + 12 * Lam ^ 2 + 3 := by
      have hsq : 0 ≤ (2 * Lam ^ 2 - Lam / 2) ^ 2 + (47 / 4 * Lam ^ 2 - 5 * Lam + 3) := by
        nlinarith [sq_nonneg (Lam - 5 / 24), sq_nonneg (2 * Lam ^ 2 - Lam / 2)]
      linarith
    rw [abs_mul, abs_div, abs_of_nonneg (by positivity), abs_of_pos hden_pos,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le ((div_le_one hden_pos).mpr hnum_le)
  have hexp0 : Tendsto (fun Lam : ℝ ↦ Real.exp (-Lam ^ 2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero))
  have hterm : Tendsto
      (fun Lam : ℝ ↦ Lam * (2 * Lam ^ 2 + 5) / (4 * Lam ^ 4 + 12 * Lam ^ 2 + 3) *
        Real.exp (-Lam ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hexp0
    filter_upwards [h_bd] with Lam hLam; rwa [Real.norm_eq_abs]
  have hsub := tendsto_tailInt_atTop.sub hterm
  rw [sub_zero] at hsub
  exact hsub.congr fun _ ↦ rfl

/-- Strict positivity of `deriv glDimThreeProfileZero` on `(0, ∞)`. -/
theorem deriv_glDimThreeProfileZero_pos {Lam : ℝ} (hLam : 0 < Lam) :
    0 < deriv glDimThreeProfileZero Lam := by
  have hu_anti : StrictAnti uZero := strictAnti_of_deriv_neg fun t ↦ by
    rw [(hasDerivAt_uZero t).deriv]
    have hden_pos : 0 < (4 * t ^ 4 + 12 * t ^ 2 + 3) ^ 2 := by positivity
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) hden_pos) (Real.exp_pos _)
  have hu_pos : 0 < uZero Lam := by
    have hlt : uZero (Lam + 1) < uZero Lam := hu_anti (by linarith)
    have hge : 0 ≤ uZero (Lam + 1) := le_of_tendsto tendsto_uZero_atTop
      (eventually_ge_atTop (Lam + 1) |>.mono fun s hs ↦ hu_anti.antitone hs)
    linarith
  have hfactor :
      Lam ^ 2 * (4 * Lam ^ 4 + 12 * Lam ^ 2 + 3) * Real.erfcx Lam -
        2 / Real.sqrt Real.pi * Lam ^ 3 * (2 * Lam ^ 2 + 5) =
        2 / Real.sqrt Real.pi * Lam ^ 2 * (4 * Lam ^ 4 + 12 * Lam ^ 2 + 3) *
          Real.exp (Lam ^ 2) * uZero Lam := by
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hden : 4 * Lam ^ 4 + 12 * Lam ^ 2 + 3 ≠ 0 := by positivity
    have hexp : Real.exp (Lam ^ 2) * Real.exp (-Lam ^ 2) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    dsimp only [uZero]; rw [tailInt_eq_erfcx]
    calc
      Lam ^ 2 * (4 * Lam ^ 4 + 12 * Lam ^ 2 + 3) * Real.erfcx Lam -
          2 / Real.sqrt Real.pi * Lam ^ 3 * (2 * Lam ^ 2 + 5)
          = 2 / Real.sqrt Real.pi * Lam ^ 2 * (4 * Lam ^ 4 + 12 * Lam ^ 2 + 3) *
              ((Real.sqrt Real.pi / 2) * (Real.exp (Lam ^ 2) * Real.exp (-Lam ^ 2)) *
                  Real.erfcx Lam -
                Lam * (2 * Lam ^ 2 + 5) / (4 * Lam ^ 4 + 12 * Lam ^ 2 + 3) *
                  (Real.exp (Lam ^ 2) * Real.exp (-Lam ^ 2))) := by
        rw [hexp]; field_simp [hpi, hden]
      _ = _ := by ring
  rw [(hasDerivAt_glDimThreeProfileZero Lam).deriv, hfactor]
  have hpoly_pos : 0 < 4 * Lam ^ 4 + 12 * Lam ^ 2 + 3 := by positivity
  positivity

private lemma erfcAsympCoeff_vals :
    TauCeti.Real.erfcAsympCoeff 1 = 1 / 2 ∧
      TauCeti.Real.erfcAsympCoeff 2 = 3 / 4 ∧
      TauCeti.Real.erfcAsympCoeff 3 = 15 / 8 := by
  simp only [TauCeti.Real.erfcAsympCoeff_succ, TauCeti.Real.erfcAsympCoeff_zero]; norm_num

/-- Asymptotic limit `glDimThreeProfileZero Λ → 1 / √π` as `Λ → +∞`. -/
theorem tendsto_glDimThreeProfileZero_atTop :
    Tendsto glDimThreeProfileZero atTop (𝓝 (1 / Real.sqrt Real.pi)) := by
  let A3 : ℝ → ℝ := fun x ↦
    1 / (Real.sqrt Real.pi * x) * (1 - 1 / (2 * x ^ 2) + 3 / (4 * x ^ 4))
  have h_asymp : ∀ {x : ℝ}, 0 < x →
      |Real.erfcx x - A3 x| < 15 / (8 * Real.sqrt Real.pi) / x ^ 7 := fun {x} hx ↦ by
    have hlt := TauCeti.Real.abs_erfc_sub_erfcAsympSum_lt 3 hx
    have hsum3 : TauCeti.Real.erfcAsympSum 3 x = Real.exp (-x ^ 2) * A3 x := by
      simp only [TauCeti.Real.erfcAsympSum_def, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, TauCeti.Real.erfcAsympCoeff_zero,
        erfcAsympCoeff_vals.1, erfcAsympCoeff_vals.2.1]
      dsimp only [A3]; ring
    rw [hsum3, erfcAsympCoeff_vals.2.2] at hlt
    have hexp_pos : 0 < Real.exp (x ^ 2) := Real.exp_pos _
    have hmul := mul_lt_mul_of_pos_left hlt hexp_pos
    have hlhs : Real.exp (x ^ 2) * |TauCeti.Real.erfc x - Real.exp (-x ^ 2) * A3 x| =
        |Real.erfcx x - A3 x| := by
      rw [← abs_of_pos hexp_pos, ← abs_mul, mul_sub, Real.erfcx_def, ← mul_assoc,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    have hrhs : Real.exp (x ^ 2) *
        (Real.exp (-x ^ 2) / (Real.sqrt Real.pi * x) * (15 / 8 / x ^ (2 * 3))) =
        15 / (8 * Real.sqrt Real.pi) / x ^ 7 := by
      calc Real.exp (x ^ 2) * (Real.exp (-x ^ 2) / (Real.sqrt Real.pi * x) *
            (15 / 8 / x ^ (2 * 3)))
          = (Real.exp (x ^ 2) * Real.exp (-x ^ 2)) * 15 /
              (8 * Real.sqrt Real.pi * (x * x ^ 6)) := by ring
        _ = 15 / (8 * Real.sqrt Real.pi) / x ^ 7 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]; ring
    rwa [hlhs, hrhs] at hmul
  have h_bd : ∀ᶠ x : ℝ in atTop,
      |glDimThreeProfileZero x - 1 / Real.sqrt Real.pi| ≤
        51 / (8 * Real.sqrt Real.pi) / x ^ 2 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
    have hx_pos : 0 < x := zero_lt_one.trans_le hx1
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hsplit : glDimThreeProfileZero x - 1 / Real.sqrt Real.pi =
        x ^ 3 * (2 * x ^ 2 + 1) * (Real.erfcx x - A3 x) +
          3 / (4 * Real.sqrt Real.pi * x ^ 2) := by
      rw [glDimThreeProfileZero_def]; dsimp only [A3]; field_simp [hx_pos.ne', hpi_ne]; ring
    have hpoly_le : 2 * x ^ 2 + 1 ≤ 3 * x ^ 2 := by nlinarith
    have h_err : |x ^ 3 * (2 * x ^ 2 + 1) * (Real.erfcx x - A3 x)| ≤
        45 / (8 * Real.sqrt Real.pi) / x ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc x ^ 3 * (2 * x ^ 2 + 1) * |Real.erfcx x - A3 x|
          ≤ x ^ 3 * (3 * x ^ 2) * (15 / (8 * Real.sqrt Real.pi) / x ^ 7) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpoly_le (by positivity))
              (h_asymp hx_pos).le (abs_nonneg _) (by positivity)
        _ = 45 / (8 * Real.sqrt Real.pi) / x ^ 2 := by field_simp [hx_pos.ne', hpi_ne]; ring
    have h_rem : |3 / (4 * Real.sqrt Real.pi * x ^ 2)| = 6 / (8 * Real.sqrt Real.pi) / x ^ 2 := by
      rw [abs_of_pos (by positivity)]; ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (by linarith [h_err, h_rem,
      show (45 / (8 * Real.sqrt Real.pi) / x ^ 2 + 6 / (8 * Real.sqrt Real.pi) / x ^ 2 : ℝ) =
        51 / (8 * Real.sqrt Real.pi) / x ^ 2 by ring])
  have hlim : Tendsto (fun x : ℝ ↦ 51 / (8 * Real.sqrt Real.pi) / x ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  refine tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' ?_ hlim)
  filter_upwards [h_bd] with x hx; rwa [Real.norm_eq_abs]

private def p1Poly (M Lam : ℝ) : ℝ :=
  2 * Lam ^ 3 + 4 * M * Lam ^ 2 + 2 * (M ^ 2 + 2) * Lam + 3 * M

private def p2Poly (M Lam : ℝ) : ℝ :=
  2 * Lam ^ 3 - 4 * M * Lam ^ 2 + 2 * (M ^ 2 + 2) * Lam - 3 * M

private def p3Poly (M Lam : ℝ) : ℝ :=
  4 * Lam ^ 6 - 4 * (2 * M ^ 2 - 3) * Lam ^ 4 + (4 * M ^ 4 - 4 * M ^ 2 + 15) * Lam ^ 2 -
    6 * (2 * M ^ 2 + 1)

private def p4Poly (M Lam : ℝ) : ℝ :=
  2 * Lam ^ 5 + 2 * M * Lam ^ 4 - (2 * M ^ 2 - 5) * Lam ^ 3 -
    (2 * M ^ 2 - 3) * M * Lam ^ 2 + 6 * Lam + 6 * M

private def p5Poly (M Lam : ℝ) : ℝ := (2 * M ^ 2 - 3) * Lam ^ 2 - 9

private lemma p1Poly_pos {M Lam : ℝ} (hM : 0 < M) (hLam : 0 ≤ Lam) : 0 < p1Poly M Lam := by
  dsimp only [p1Poly]; positivity

/-- Exact first derivative of `glDimThreeProfileNonzero M` on `ℝ`. -/
theorem hasDerivAt_glDimThreeProfileNonzero (M Lam : ℝ) :
    HasDerivAt (glDimThreeProfileNonzero M)
      (Lam ^ 2 * (2 * Lam ^ 3 + 4 * M * Lam ^ 2 + 2 * (M ^ 2 + 2) * Lam + 3 * M) *
          Real.erfcx (Lam + M) -
        Lam ^ 2 * (2 * Lam ^ 3 - 4 * M * Lam ^ 2 + 2 * (M ^ 2 + 2) * Lam - 3 * M) *
          Real.erfcx (Lam - M) -
        4 / Real.sqrt Real.pi * M * Lam ^ 3) Lam := by
  have hd_add : HasDerivAt (fun x : ℝ ↦ (x + M) * Real.erfcx (x + M))
      (Real.erfcx (Lam + M) +
        (Lam + M) * (2 * (Lam + M) * Real.erfcx (Lam + M) - 2 / Real.sqrt Real.pi)) Lam := by
    have hx : HasDerivAt (fun x : ℝ ↦ x + M) 1 Lam := (hasDerivAt_id Lam).add_const M
    have he : HasDerivAt (fun x : ℝ ↦ Real.erfcx (x + M))
        (2 * (Lam + M) * Real.erfcx (Lam + M) - 2 / Real.sqrt Real.pi) Lam :=
      ((Real.hasDerivAt_erfcx (Lam + M)).comp Lam hx).congr_deriv (by ring)
    exact (hx.mul he).congr_deriv (by ring)
  have hd_sub : HasDerivAt (fun x : ℝ ↦ (x - M) * Real.erfcx (x - M))
      (Real.erfcx (Lam - M) +
        (Lam - M) * (2 * (Lam - M) * Real.erfcx (Lam - M) - 2 / Real.sqrt Real.pi)) Lam := by
    have hx : HasDerivAt (fun x : ℝ ↦ x - M) 1 Lam := (hasDerivAt_id Lam).sub_const M
    have he : HasDerivAt (fun x : ℝ ↦ Real.erfcx (x - M))
        (2 * (Lam - M) * Real.erfcx (Lam - M) - 2 / Real.sqrt Real.pi) Lam :=
      ((Real.hasDerivAt_erfcx (Lam - M)).comp Lam hx).congr_deriv (by ring)
    exact (hx.mul he).congr_deriv (by ring)
  have hd_cub : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * Lam ^ 2) Lam :=
    (hasDerivAt_pow 3 Lam).congr_deriv (by ring)
  have hd := hd_cub.mul (hd_add.sub hd_sub)
  have hfun : ((fun x : ℝ ↦ x ^ 3) *
      ((fun x : ℝ ↦ (x + M) * Real.erfcx (x + M)) -
        fun x : ℝ ↦ (x - M) * Real.erfcx (x - M))) = glDimThreeProfileNonzero M := by
    ext x; simp [glDimThreeProfileNonzero_def]
  rw [hfun] at hd
  exact hd.congr_deriv (by dsimp; ring)

/-- Asymptotic limit `glDimThreeProfileNonzero M Λ → 2 * M / √π` as `Λ → +∞` for `M > 0`. -/
theorem tendsto_glDimThreeProfileNonzero_atTop {M : ℝ} (hM : 0 < M) :
    Tendsto (glDimThreeProfileNonzero M) atTop (𝓝 (2 * M / Real.sqrt Real.pi)) := by
  let A2 : ℝ → ℝ := fun y ↦ 1 / (Real.sqrt Real.pi * y) * (1 - 1 / (2 * y ^ 2))
  have h_asymp : ∀ {y : ℝ}, 0 < y →
      |Real.erfcx y - A2 y| < 3 / (4 * Real.sqrt Real.pi) / y ^ 5 := fun {y} hy ↦ by
    have hlt := TauCeti.Real.abs_erfc_sub_erfcAsympSum_lt 2 hy
    have hsum2 : TauCeti.Real.erfcAsympSum 2 y = Real.exp (-y ^ 2) * A2 y := by
      simp only [TauCeti.Real.erfcAsympSum_def, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, TauCeti.Real.erfcAsympCoeff_zero, erfcAsympCoeff_vals.1]
      dsimp only [A2]; ring
    rw [hsum2, erfcAsympCoeff_vals.2.1] at hlt
    have hexp_pos : 0 < Real.exp (y ^ 2) := Real.exp_pos _
    have hmul := mul_lt_mul_of_pos_left hlt hexp_pos
    have hlhs : Real.exp (y ^ 2) * |TauCeti.Real.erfc y - Real.exp (-y ^ 2) * A2 y| =
        |Real.erfcx y - A2 y| := by
      rw [← abs_of_pos hexp_pos, ← abs_mul, mul_sub, Real.erfcx_def, ← mul_assoc,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    have hrhs : Real.exp (y ^ 2) *
        (Real.exp (-y ^ 2) / (Real.sqrt Real.pi * y) * (3 / 4 / y ^ (2 * 2))) =
        3 / (4 * Real.sqrt Real.pi) / y ^ 5 := by
      calc Real.exp (y ^ 2) * (Real.exp (-y ^ 2) / (Real.sqrt Real.pi * y) *
            (3 / 4 / y ^ (2 * 2)))
          = (Real.exp (y ^ 2) * Real.exp (-y ^ 2)) * 3 /
              (4 * Real.sqrt Real.pi * (y * y ^ 4)) := by ring
        _ = 3 / (4 * Real.sqrt Real.pi) / y ^ 5 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]; ring
    rwa [hlhs, hrhs] at hmul
  let mainTerm : ℝ → ℝ := fun Lam ↦
    2 * M / Real.sqrt Real.pi / ((1 - M / Lam) ^ 2 * (1 + M / Lam) ^ 2)
  have hmain_tend : Tendsto mainTerm atTop (𝓝 (2 * M / Real.sqrt Real.pi)) := by
    have h1 : Tendsto (fun Lam : ℝ ↦ 1 - M / Lam) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    have h2 : Tendsto (fun Lam : ℝ ↦ 1 + M / Lam) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    have hden := (h1.pow 2).mul (h2.pow 2)
    rw [sub_zero, add_zero, one_pow, mul_one] at hden
    have hdiv : Tendsto (fun Lam : ℝ ↦ 2 * M / Real.sqrt Real.pi /
        ((1 - M / Lam) ^ 2 * (1 + M / Lam) ^ 2)) atTop (𝓝 ((2 * M / Real.sqrt Real.pi) / 1)) :=
      tendsto_const_nhds.div hden one_ne_zero
    rwa [div_one] at hdiv
  let err1 : ℝ → ℝ := fun Lam ↦ Lam ^ 3 * (Lam + M) * (Real.erfcx (Lam + M) - A2 (Lam + M))
  let err2 : ℝ → ℝ := fun Lam ↦ Lam ^ 3 * (Lam - M) * (Real.erfcx (Lam - M) - A2 (Lam - M))
  have herr1 : Tendsto err1 atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (tendsto_const_nhds.div_atTop tendsto_id :
        Tendsto (fun Lam : ℝ ↦ 3 / (4 * Real.sqrt Real.pi) / Lam) atTop (𝓝 0))
    filter_upwards [eventually_gt_atTop (2 * M)] with Lam hLam
    have hL_pos : 0 < Lam := by linarith
    have hp_pos : 0 < Lam + M := by linarith
    have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    rw [Real.norm_eq_abs]; dsimp only [err1]; rw [abs_mul, abs_of_pos (by positivity)]
    calc Lam ^ 3 * (Lam + M) * |Real.erfcx (Lam + M) - A2 (Lam + M)|
        ≤ Lam ^ 3 * (Lam + M) * (3 / (4 * Real.sqrt Real.pi) / (Lam + M) ^ 5) :=
          mul_le_mul_of_nonneg_left (h_asymp hp_pos).le (by positivity)
      _ = 3 / (4 * Real.sqrt Real.pi) * (Lam ^ 3 / (Lam + M) ^ 4) := by
          field_simp [hp_pos.ne', hpi_pos.ne']
      _ ≤ 3 / (4 * Real.sqrt Real.pi) * (Lam ^ 3 / Lam ^ 4) := by gcongr; linarith
      _ = 3 / (4 * Real.sqrt Real.pi) / Lam := by field_simp [hL_pos.ne', hpi_pos.ne']
  have herr2 : Tendsto err2 atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (tendsto_const_nhds.div_atTop tendsto_id :
        Tendsto (fun Lam : ℝ ↦ 12 / Real.sqrt Real.pi / Lam) atTop (𝓝 0))
    filter_upwards [eventually_gt_atTop (2 * M)] with Lam hLam
    have hL_pos : 0 < Lam := by linarith
    have hm_pos : 0 < Lam - M := by linarith
    have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hpow4 : (Lam / 2) ^ 4 ≤ (Lam - M) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
    rw [Real.norm_eq_abs]; dsimp only [err2]; rw [abs_mul, abs_of_pos (by positivity)]
    calc Lam ^ 3 * (Lam - M) * |Real.erfcx (Lam - M) - A2 (Lam - M)|
        ≤ Lam ^ 3 * (Lam - M) * (3 / (4 * Real.sqrt Real.pi) / (Lam - M) ^ 5) :=
          mul_le_mul_of_nonneg_left (h_asymp hm_pos).le (by positivity)
      _ = 3 / (4 * Real.sqrt Real.pi) * (Lam ^ 3 / (Lam - M) ^ 4) := by
          field_simp [hm_pos.ne', hpi_pos.ne']
      _ ≤ 3 / (4 * Real.sqrt Real.pi) * (Lam ^ 3 / (Lam / 2) ^ 4) := by gcongr
      _ = 12 / Real.sqrt Real.pi / Lam := by field_simp [hL_pos.ne', hpi_pos.ne']; ring
  have hsum := (hmain_tend.add herr1).sub herr2
  rw [add_zero, sub_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (2 * M)] with Lam hLam
  have hL_pos : 0 < Lam := by linarith
  have hp_pos : 0 < Lam + M := by linarith
  have hm_pos : 0 < Lam - M := by linarith
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h1m : 1 - M / Lam ≠ 0 := by
    rw [show 1 - M / Lam = (Lam - M) / Lam by field_simp [hL_pos.ne']]
    exact div_ne_zero hm_pos.ne' hL_pos.ne'
  have h1p : 1 + M / Lam ≠ 0 := by
    rw [show 1 + M / Lam = (Lam + M) / Lam by field_simp [hL_pos.ne']]
    exact div_ne_zero hp_pos.ne' hL_pos.ne'
  rw [glDimThreeProfileNonzero_def]
  dsimp only [mainTerm, err1, err2, A2]
  field_simp [hL_pos.ne', hp_pos.ne', hm_pos.ne', hpi_ne, h1m, h1p]
  ring

/-! ### Factorization via `ϕ₂` and `ψ₂` and polynomial root / sign lemmas (Appendix D(B)) -/

private def phi2DimThree (M Lam : ℝ) : ℝ :=
  tailInt (Lam + M) -
    (p2Poly M Lam / p1Poly M Lam) * Real.exp (-4 * M * Lam) * tailInt (Lam - M) -
    (2 * M * Lam / p1Poly M Lam) * Real.exp (-(Lam + M) ^ 2)

private def h2DimThree (M Lam : ℝ) : ℝ :=
  p3Poly M Lam * tailInt (Lam - M) - p4Poly M Lam * Real.exp (-(Lam - M) ^ 2)

private def psi2DimThree (M Lam : ℝ) : ℝ := h2DimThree M Lam / p3Poly M Lam

private lemma glDimThreeProfileNonzero_deriv_eq_phi2 {M Lam : ℝ} (hP1 : p1Poly M Lam ≠ 0) :
    Lam ^ 2 * p1Poly M Lam * Real.erfcx (Lam + M) -
        Lam ^ 2 * p2Poly M Lam * Real.erfcx (Lam - M) -
        4 / Real.sqrt Real.pi * M * Lam ^ 3 =
      (2 / Real.sqrt Real.pi) * Lam ^ 2 * p1Poly M Lam * Real.exp ((Lam + M) ^ 2) *
        phi2DimThree M Lam := by
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hexp1 : Real.exp ((Lam + M) ^ 2) * Real.exp (-(Lam + M) ^ 2) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexp2 :
      Real.exp ((Lam + M) ^ 2) * Real.exp (-4 * M * Lam) * Real.exp (-(Lam - M) ^ 2) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    have h0 : (Lam + M) ^ 2 + -4 * M * Lam + -(Lam - M) ^ 2 = 0 := by ring
    rw [h0, Real.exp_zero]
  dsimp only [phi2DimThree]
  rw [tailInt_eq_erfcx (Lam + M), tailInt_eq_erfcx (Lam - M)]
  calc Lam ^ 2 * p1Poly M Lam * Real.erfcx (Lam + M) -
        Lam ^ 2 * p2Poly M Lam * Real.erfcx (Lam - M) - 4 / Real.sqrt Real.pi * M * Lam ^ 3
      = (2 / Real.sqrt Real.pi) * Lam ^ 2 * p1Poly M Lam *
          ((Real.sqrt Real.pi / 2) * (Real.exp ((Lam + M) ^ 2) * Real.exp (-(Lam + M) ^ 2)) *
              Real.erfcx (Lam + M) -
            (p2Poly M Lam / p1Poly M Lam) * (Real.sqrt Real.pi / 2) *
              (Real.exp ((Lam + M) ^ 2) * Real.exp (-4 * M * Lam) *
                Real.exp (-(Lam - M) ^ 2)) * Real.erfcx (Lam - M) -
            (2 * M * Lam / p1Poly M Lam) *
              (Real.exp ((Lam + M) ^ 2) * Real.exp (-(Lam + M) ^ 2))) := by
        rw [hexp1, hexp2]; field_simp [hpi, hP1]; ring
    _ = _ := by ring

private lemma phi2DimThree_zero_pos {M : ℝ} (hM : 0 < M) : 0 < phi2DimThree M 0 := by
  dsimp only [phi2DimThree, p1Poly, p2Poly]
  have h1 : tailInt (0 + M) -
      (2 * (0 : ℝ) ^ 3 - 4 * M * 0 ^ 2 + 2 * (M ^ 2 + 2) * 0 - 3 * M) /
        (2 * 0 ^ 3 + 4 * M * 0 ^ 2 + 2 * (M ^ 2 + 2) * 0 + 3 * M) *
        Real.exp (-4 * M * 0) * tailInt (0 - M) -
      2 * M * 0 / (2 * 0 ^ 3 + 4 * M * 0 ^ 2 + 2 * (M ^ 2 + 2) * 0 + 3 * M) *
        Real.exp (-(0 + M) ^ 2) = tailInt M + tailInt (-M) := by
    have hM_ne : M ≠ 0 := hM.ne'
    simp only [zero_add, zero_sub, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero, sub_zero, zero_div, mul_one, Real.exp_zero]
    field_simp [hM_ne]; ring
  rw [h1]
  exact add_pos (tailInt_pos M) (tailInt_pos (-M))

private lemma tendsto_phi2DimThree_atTop {M : ℝ} (hM : 0 < M) :
    Tendsto (phi2DimThree M) atTop (𝓝 0) := by
  have ht1 : Tendsto (fun Lam : ℝ ↦ tailInt (Lam + M)) atTop (𝓝 0) :=
    tendsto_tailInt_atTop.comp (tendsto_atTop_add_const_right atTop M tendsto_id)
  have ht_sub : Tendsto (fun Lam : ℝ ↦ tailInt (Lam - M)) atTop (𝓝 0) :=
    (tendsto_tailInt_atTop.comp (tendsto_atTop_add_const_right atTop (-M) tendsto_id)).congr
      fun Lam ↦ by rw [sub_eq_add_neg]; rfl
  have h_bd_p2 : ∀ᶠ Lam : ℝ in atTop,
      |p2Poly M Lam / p1Poly M Lam * Real.exp (-4 * M * Lam)| ≤ 1 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with Lam hLam
    have hP1 : 0 < p1Poly M Lam := p1Poly_pos hM hLam
    have h_abs : |p2Poly M Lam| ≤ p1Poly M Lam := by
      rw [abs_le]; dsimp only [p1Poly, p2Poly]
      constructor <;> nlinarith [sq_nonneg Lam, mul_nonneg hM.le hLam]
    have hexp_le : Real.exp (-4 * M * Lam) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
    rw [abs_mul, abs_div, abs_of_pos hP1, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul ((div_le_one hP1).mpr h_abs) hexp_le (Real.exp_pos _).le zero_le_one).trans
      (by norm_num)
  have ht2 : Tendsto
      (fun Lam : ℝ ↦ (p2Poly M Lam / p1Poly M Lam) * Real.exp (-4 * M * Lam) *
        tailInt (Lam - M)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa using ht_sub.abs : Tendsto (fun x : ℝ ↦ |tailInt (x - M)|) atTop (𝓝 0))
    filter_upwards [h_bd_p2] with Lam hLam
    rw [Real.norm_eq_abs, abs_mul]; nlinarith [abs_nonneg (tailInt (Lam - M))]
  have ht3 : Tendsto
      (fun Lam : ℝ ↦ (2 * M * Lam / p1Poly M Lam) * Real.exp (-(Lam + M) ^ 2)) atTop (𝓝 0) := by
    have h_bd : ∀ᶠ Lam : ℝ in atTop,
        |(2 * M * Lam / p1Poly M Lam) * Real.exp (-(Lam + M) ^ 2)| ≤
          Real.exp (-(Lam + M) ^ 2) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with Lam hLam
      have hP1 : 0 < p1Poly M Lam := p1Poly_pos hM hLam
      have h_le : 2 * M * Lam ≤ p1Poly M Lam := by
        dsimp only [p1Poly]
        nlinarith [sq_nonneg (M - 1 / 2), pow_nonneg hLam 3, mul_nonneg hM.le (sq_nonneg Lam)]
      rw [abs_mul, abs_div, abs_of_nonneg (by positivity), abs_of_pos hP1,
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (Real.exp_pos _).le ((div_le_one hP1).mpr h_le)
    have hexp0 : Tendsto (fun Lam : ℝ ↦ Real.exp (-(Lam + M) ^ 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_right atTop M tendsto_id)))
    refine squeeze_zero_norm' ?_ hexp0
    filter_upwards [h_bd] with Lam hLam; rwa [Real.norm_eq_abs]
  have hsum := (ht1.sub ht2).sub ht3
  rw [sub_zero, sub_zero] at hsum
  exact hsum.congr fun _ ↦ rfl

private lemma hasDerivAt_phi2DimThree {M Lam : ℝ} (hM : 0 < M) (hLam : 0 ≤ Lam) :
    HasDerivAt (phi2DimThree M)
      ((4 * M / (p1Poly M Lam) ^ 2) * Real.exp (-4 * M * Lam) * h2DimThree M Lam) Lam := by
  have hP1 : p1Poly M Lam ≠ 0 := (p1Poly_pos hM hLam).ne'
  have hd_p1 : HasDerivAt (p1Poly M) (6 * Lam ^ 2 + 8 * M * Lam + 2 * (M ^ 2 + 2)) Lam :=
    ((((((hasDerivAt_pow 3 Lam).const_mul 2).add
      ((hasDerivAt_pow 2 Lam).const_mul (4 * M))).add
        ((hasDerivAt_id Lam).const_mul (2 * (M ^ 2 + 2)))).add
          (hasDerivAt_const Lam (3 * M)))).congr_deriv (by dsimp [id]; ring)
  have hd_p2 : HasDerivAt (p2Poly M) (6 * Lam ^ 2 - 8 * M * Lam + 2 * (M ^ 2 + 2)) Lam :=
    ((((((hasDerivAt_pow 3 Lam).const_mul 2).sub
      ((hasDerivAt_pow 2 Lam).const_mul (4 * M))).add
        ((hasDerivAt_id Lam).const_mul (2 * (M ^ 2 + 2)))).sub
          (hasDerivAt_const Lam (3 * M)))).congr_deriv (by dsimp [id]; ring)
  have hd_t1 : HasDerivAt (fun x : ℝ ↦ tailInt (x + M)) (-Real.exp (-(Lam + M) ^ 2)) Lam :=
    ((hasDerivAt_tailInt (Lam + M)).comp (h := fun x : ℝ ↦ x + M) Lam
      ((hasDerivAt_id Lam).add_const M)).congr_deriv (by ring)
  have hd_t2 : HasDerivAt (fun x : ℝ ↦ tailInt (x - M)) (-Real.exp (-(Lam - M) ^ 2)) Lam :=
    ((hasDerivAt_tailInt (Lam - M)).comp (h := fun x : ℝ ↦ x - M) Lam
      ((hasDerivAt_id Lam).sub_const M)).congr_deriv (by ring)
  have hd_e4 : HasDerivAt (fun x : ℝ ↦ Real.exp (-4 * M * x))
      ((-4 * M) * Real.exp (-4 * M * Lam)) Lam :=
    ((hasDerivAt_id Lam).const_mul (-4 * M)).exp.congr_deriv (by dsimp [id]; ring)
  have hd_ep : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x + M) ^ 2))
      ((-2 * (Lam + M)) * Real.exp (-(Lam + M) ^ 2)) Lam :=
    ((((hasDerivAt_id Lam).add_const M).pow 2).neg.exp).congr_deriv (by dsimp [id]; ring)
  have hd_all := (hd_t1.sub (((hd_p2.div hd_p1 hP1).mul hd_e4).mul hd_t2)).sub
    ((((hasDerivAt_id Lam).const_mul (2 * M)).div hd_p1 hP1).mul hd_ep)
  have hfun : (((fun x ↦ tailInt (x + M)) -
        (p2Poly M / p1Poly M * fun x ↦ Real.exp (-4 * M * x)) * fun x ↦ tailInt (x - M)) -
        (fun y ↦ 2 * M * id y) / p1Poly M * fun x ↦ Real.exp (-(x + M) ^ 2)) =
      phi2DimThree M := by ext x; simp [phi2DimThree]
  rw [hfun] at hd_all
  refine hd_all.congr_deriv ?_
  have hexp_rel :
      Real.exp (-(Lam + M) ^ 2) = Real.exp (-4 * M * Lam) * Real.exp (-(Lam - M) ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [Pi.mul_apply, Pi.div_apply, id]
  rw [hexp_rel]
  dsimp only [h2DimThree, p1Poly, p2Poly, p3Poly, p4Poly]
  field_simp [hP1]
  ring

private lemma hasDerivAt_psi2DimThree {M Lam : ℝ} (hP3 : p3Poly M Lam ≠ 0) :
    HasDerivAt (psi2DimThree M)
      (-8 * Lam * p1Poly M Lam * p5Poly M Lam / (p3Poly M Lam) ^ 2 *
        Real.exp (-(Lam - M) ^ 2)) Lam := by
  have hd_p3 : HasDerivAt (p3Poly M)
      (24 * Lam ^ 5 - 16 * (2 * M ^ 2 - 3) * Lam ^ 3 +
        2 * (4 * M ^ 4 - 4 * M ^ 2 + 15) * Lam) Lam :=
    ((((((hasDerivAt_pow 6 Lam).const_mul 4).sub
      ((hasDerivAt_pow 4 Lam).const_mul (4 * (2 * M ^ 2 - 3)))).add
        ((hasDerivAt_pow 2 Lam).const_mul (4 * M ^ 4 - 4 * M ^ 2 + 15))).sub
          (hasDerivAt_const Lam (6 * (2 * M ^ 2 + 1))))).congr_deriv (by ring)
  have hd_p4 : HasDerivAt (p4Poly M)
      (10 * Lam ^ 4 + 8 * M * Lam ^ 3 - 3 * (2 * M ^ 2 - 5) * Lam ^ 2 -
        2 * (2 * M ^ 2 - 3) * M * Lam + 6) Lam :=
    (((((((hasDerivAt_pow 5 Lam).const_mul 2).add
      ((hasDerivAt_pow 4 Lam).const_mul (2 * M))).sub
        ((hasDerivAt_pow 3 Lam).const_mul (2 * M ^ 2 - 5))).sub
          ((hasDerivAt_pow 2 Lam).const_mul ((2 * M ^ 2 - 3) * M))).add
            ((hasDerivAt_id Lam).const_mul 6)).add
              (hasDerivAt_const Lam (6 * M))).congr_deriv (by dsimp [id]; ring)
  have hd_t : HasDerivAt (fun x : ℝ ↦ tailInt (x - M)) (-Real.exp (-(Lam - M) ^ 2)) Lam :=
    ((hasDerivAt_tailInt (Lam - M)).comp (h := fun x : ℝ ↦ x - M) Lam
      ((hasDerivAt_id Lam).sub_const M)).congr_deriv (by ring)
  have hd_e : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x - M) ^ 2))
      ((-2 * (Lam - M)) * Real.exp (-(Lam - M) ^ 2)) Lam :=
    ((((hasDerivAt_id Lam).sub_const M).pow 2).neg.exp).congr_deriv (by dsimp [id]; ring)
  have hd_h2 : HasDerivAt (h2DimThree M)
      (((24 * Lam ^ 5 - 16 * (2 * M ^ 2 - 3) * Lam ^ 3 +
          2 * (4 * M ^ 4 - 4 * M ^ 2 + 15) * Lam) * tailInt (Lam - M) +
          p3Poly M Lam * (-Real.exp (-(Lam - M) ^ 2))) -
        ((10 * Lam ^ 4 + 8 * M * Lam ^ 3 - 3 * (2 * M ^ 2 - 5) * Lam ^ 2 -
            2 * (2 * M ^ 2 - 3) * M * Lam + 6) * Real.exp (-(Lam - M) ^ 2) +
          p4Poly M Lam * ((-2 * (Lam - M)) * Real.exp (-(Lam - M) ^ 2)))) Lam :=
    (hd_p3.mul hd_t).sub (hd_p4.mul hd_e)
  have hd := hd_h2.div hd_p3 hP3
  refine hd.congr_deriv ?_
  dsimp only [h2DimThree, p1Poly, p3Poly, p4Poly, p5Poly]
  field_simp [hP3]
  ring

private def q3Poly (M u : ℝ) : ℝ :=
  4 * u ^ 3 - 4 * (2 * M ^ 2 - 3) * u ^ 2 + (4 * M ^ 4 - 4 * M ^ 2 + 15) * u -
    6 * (2 * M ^ 2 + 1)

private lemma p3Poly_eq_q3Poly (M Lam : ℝ) : p3Poly M Lam = q3Poly M (Lam ^ 2) := by
  dsimp only [p3Poly, q3Poly]; ring

private lemma q3Poly_ge_three_of_three_halves_le (M : ℝ) {u : ℝ} (hu : 3 / 2 ≤ u) :
    3 ≤ q3Poly M u := by
  have hid : q3Poly M u =
      u * (2 * u - (2 * M ^ 2 - 3)) ^ 2 + (8 * M ^ 2 + 6) * (u - 3 / 2) + 3 := by
    dsimp only [q3Poly]; ring
  rw [hid]
  nlinarith [sq_nonneg (2 * u - (2 * M ^ 2 - 3)), sq_nonneg M]

private lemma strictMonoOn_q3Poly (M : ℝ) : StrictMonoOn (q3Poly M) (Icc 0 (3 / 2)) := by
  have hcont : ContinuousOn (q3Poly M) (Icc 0 (3 / 2)) := by
    change ContinuousOn (fun u : ℝ ↦
      4 * u ^ 3 - 4 * (2 * M ^ 2 - 3) * u ^ 2 + (4 * M ^ 4 - 4 * M ^ 2 + 15) * u -
        6 * (2 * M ^ 2 + 1)) (Icc 0 (3 / 2))
    fun_prop
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (3 / 2)) hcont fun u hu ↦ ?_
  rw [interior_Icc] at hu
  have hd : HasDerivAt (q3Poly M)
      (12 * u ^ 2 - 8 * (2 * M ^ 2 - 3) * u + (4 * M ^ 4 - 4 * M ^ 2 + 15)) u :=
    ((((hasDerivAt_pow 3 u).const_mul 4).sub
      ((hasDerivAt_pow 2 u).const_mul (4 * (2 * M ^ 2 - 3)))).add
        ((hasDerivAt_id u).const_mul (4 * M ^ 4 - 4 * M ^ 2 + 15))).sub
          (hasDerivAt_const u (6 * (2 * M ^ 2 + 1))) |>.congr_deriv (by dsimp [id]; ring)
  rw [hd.deriv]
  have hid : 12 * u ^ 2 - 8 * (2 * M ^ 2 - 3) * u + (4 * M ^ 4 - 4 * M ^ 2 + 15) =
      ((2 * M ^ 2 - 3) - (4 * u - 2)) ^ 2 + (14 + 4 * u * (4 - u)) := by ring
  rw [hid]
  nlinarith [sq_nonneg ((2 * M ^ 2 - 3) - (4 * u - 2)), hu.1, hu.2]

private lemma tendsto_psi2DimThree_atTop (M : ℝ) :
    Tendsto (psi2DimThree M) atTop (𝓝 0) := by
  have ht_sub : Tendsto (fun Lam : ℝ ↦ tailInt (Lam - M)) atTop (𝓝 0) :=
    (tendsto_tailInt_atTop.comp (tendsto_atTop_add_const_right atTop (-M) tendsto_id)).congr
      fun Lam ↦ by rw [sub_eq_add_neg]; rfl
  have h_p3_ge : ∀ᶠ Lam : ℝ in atTop, Lam ^ 6 ≤ p3Poly M Lam := by
    filter_upwards [eventually_ge_atTop (max 2 (|2 * M ^ 2 - 3| + 1))] with Lam hLam
    have hL2 : 2 ≤ Lam := (le_max_left _ _).trans hLam
    have hL_abs : |2 * M ^ 2 - 3| + 1 ≤ Lam := (le_max_right _ _).trans hLam
    have hu_ge_32 : 3 / 2 ≤ Lam ^ 2 := by nlinarith
    have hu_ge_D : 2 * M ^ 2 - 3 ≤ Lam ^ 2 :=
      (le_abs_self _).trans (by nlinarith [le_of_lt (by linarith : |2 * M ^ 2 - 3| < Lam)])
    have hid : p3Poly M Lam =
        Lam ^ 2 * (2 * Lam ^ 2 - (2 * M ^ 2 - 3)) ^ 2 +
          (8 * M ^ 2 + 6) * (Lam ^ 2 - 3 / 2) + 3 := by
      rw [p3Poly_eq_q3Poly]; dsimp [q3Poly]; ring
    have hsq : (Lam ^ 2) ^ 2 ≤ (2 * Lam ^ 2 - (2 * M ^ 2 - 3)) ^ 2 := by nlinarith
    rw [hid]; nlinarith [sq_nonneg M, sq_nonneg Lam]
  let C4 : ℝ := 2 + 2 * |M| + |2 * M ^ 2 - 5| + |(2 * M ^ 2 - 3) * M| + 6 + 6 * |M|
  have h_rat_exp : Tendsto
      (fun Lam : ℝ ↦ (p4Poly M Lam / p3Poly M Lam) * Real.exp (-(Lam - M) ^ 2)) atTop (𝓝 0) := by
    have h_bd : ∀ᶠ Lam : ℝ in atTop,
        |(p4Poly M Lam / p3Poly M Lam) * Real.exp (-(Lam - M) ^ 2)| ≤
          C4 * Real.exp (-(Lam - M) ^ 2) := by
      filter_upwards [h_p3_ge, eventually_ge_atTop (1 : ℝ)] with Lam hp3 hLam1
      have hL_pos : 0 < Lam := zero_lt_one.trans_le hLam1
      have hp3_pos : 0 < p3Poly M Lam := lt_of_lt_of_le (by positivity) hp3
      have h_abs_p4 : |p4Poly M Lam| ≤ C4 * Lam ^ 6 := by
        have hL5 : Lam ^ 5 ≤ Lam ^ 6 := by nlinarith [pow_nonneg hL_pos.le 5]
        have hL4 : Lam ^ 4 ≤ Lam ^ 6 := by nlinarith [pow_nonneg hL_pos.le 4]
        have hL3 : Lam ^ 3 ≤ Lam ^ 6 := by nlinarith [pow_nonneg hL_pos.le 3]
        have hL2 : Lam ^ 2 ≤ Lam ^ 6 := by nlinarith [pow_nonneg hL_pos.le 2]
        have hL1 : Lam ≤ Lam ^ 6 := by nlinarith [pow_nonneg hL_pos.le 5]
        have hL0 : (1 : ℝ) ≤ Lam ^ 6 := one_le_pow₀ hLam1
        have b4a := mul_le_mul_of_nonneg_right (le_abs_self M) (pow_nonneg hL_pos.le 4)
        have b4b := mul_le_mul_of_nonneg_right (neg_abs_le M) (pow_nonneg hL_pos.le 4)
        have b3a := mul_le_mul_of_nonneg_right (le_abs_self (2 * M ^ 2 - 5))
          (pow_nonneg hL_pos.le 3)
        have b3b := mul_le_mul_of_nonneg_right (neg_abs_le (2 * M ^ 2 - 5))
          (pow_nonneg hL_pos.le 3)
        have b2a := mul_le_mul_of_nonneg_right (le_abs_self ((2 * M ^ 2 - 3) * M)) (sq_nonneg Lam)
        have b2b := mul_le_mul_of_nonneg_right (neg_abs_le ((2 * M ^ 2 - 3) * M)) (sq_nonneg Lam)
        have m4 := mul_le_mul_of_nonneg_left hL4 (abs_nonneg M)
        have m3 := mul_le_mul_of_nonneg_left hL3 (abs_nonneg (2 * M ^ 2 - 5))
        have m2 := mul_le_mul_of_nonneg_left hL2 (abs_nonneg ((2 * M ^ 2 - 3) * M))
        have m0 := mul_le_mul_of_nonneg_left hL0 (abs_nonneg M)
        dsimp only [p4Poly, C4]
        rw [abs_le]
        constructor <;>
          linarith [le_abs_self M, neg_abs_le M, pow_nonneg hL_pos.le 5, hL_pos,
            pow_nonneg hL_pos.le 6]
      rw [abs_mul, abs_div, abs_of_pos hp3_pos, abs_of_pos (Real.exp_pos _)]
      have hdiv : |p4Poly M Lam| / p3Poly M Lam ≤ C4 := by
        rw [div_le_iff₀ hp3_pos]
        exact h_abs_p4.trans (mul_le_mul_of_nonneg_left hp3 (by dsimp [C4]; positivity))
      exact mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le
    have hexp0 : Tendsto (fun Lam : ℝ ↦ C4 * Real.exp (-(Lam - M) ^ 2)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ C4 * Real.exp (-(x + -M) ^ 2)) atTop (𝓝 (C4 * 0)) :=
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          ((tendsto_pow_atTop two_ne_zero).comp
            (tendsto_atTop_add_const_right atTop (-M) tendsto_id)))).const_mul C4
      rw [mul_zero] at h0
      exact h0.congr fun Lam ↦ by rw [sub_eq_add_neg]
    refine squeeze_zero_norm' ?_ hexp0
    filter_upwards [h_bd] with Lam hLam; rwa [Real.norm_eq_abs]
  have hsum := ht_sub.sub h_rat_exp
  rw [sub_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [h_p3_ge, eventually_ge_atTop (1 : ℝ)] with Lam hp3 hLam1
  have hp3_ne : p3Poly M Lam ≠ 0 := (lt_of_lt_of_le (by positivity) hp3).ne'
  dsimp only [psi2DimThree, h2DimThree]
  field_simp [hp3_ne]

private lemma exists_unique_root_p3Poly (M : ℝ) :
    ∃ sP3 ∈ Ioo (0 : ℝ) (Real.sqrt (3 / 2)),
      p3Poly M sP3 = 0 ∧ (∀ t ∈ Ico 0 sP3, p3Poly M t < 0) ∧
        (∀ t ∈ Ioi sP3, 0 < p3Poly M t) := by
  have h0_neg : q3Poly M 0 < 0 := by dsimp only [q3Poly]; nlinarith [sq_nonneg M]
  have h32_pos : 0 < q3Poly M (3 / 2) := by
    linarith [q3Poly_ge_three_of_three_halves_le M (le_refl (3 / 2 : ℝ))]
  have hcont : ContinuousOn (q3Poly M) (Icc 0 (3 / 2)) := by
    change ContinuousOn (fun u : ℝ ↦
      4 * u ^ 3 - 4 * (2 * M ^ 2 - 3) * u ^ 2 + (4 * M ^ 4 - 4 * M ^ 2 + 15) * u -
        6 * (2 * M ^ 2 + 1)) (Icc 0 (3 / 2))
    fun_prop
  obtain ⟨u0, ⟨hu0_lo, hu0_hi⟩, hu0_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 3 / 2)
    hcont ⟨h0_neg.le, h32_pos.le⟩
  have hu0_pos : 0 < u0 := hu0_lo.lt_of_ne fun h ↦ by subst h; linarith
  have hu0_lt : u0 < 3 / 2 := hu0_hi.lt_of_ne fun h ↦ by linarith [h ▸ hu0_eq]
  have hmono := strictMonoOn_q3Poly M
  refine ⟨Real.sqrt u0, ⟨Real.sqrt_pos.mpr hu0_pos, Real.sqrt_lt_sqrt hu0_pos.le hu0_lt⟩, ?_,
    fun t ⟨ht0, hts⟩ ↦ ?_, fun t hts ↦ ?_⟩
  · rw [p3Poly_eq_q3Poly, Real.sq_sqrt hu0_pos.le, hu0_eq]
  · have ht_sq_lt : t ^ 2 < u0 :=
      (pow_lt_pow_left₀ hts ht0 two_ne_zero).trans_eq (Real.sq_sqrt hu0_pos.le)
    rw [p3Poly_eq_q3Poly, ← hu0_eq]
    exact hmono ⟨sq_nonneg t, ht_sq_lt.le.trans hu0_lt.le⟩ ⟨hu0_pos.le, hu0_lt.le⟩ ht_sq_lt
  · have ht_sq_gt : u0 < t ^ 2 := (Real.sq_sqrt hu0_pos.le).symm.trans_lt
      (pow_lt_pow_left₀ hts (Real.sqrt_nonneg _) two_ne_zero)
    rw [p3Poly_eq_q3Poly]
    rcases le_or_gt (t ^ 2) (3 / 2) with hle | hgt
    · rw [← hu0_eq]; exact hmono ⟨hu0_pos.le, hu0_lt.le⟩ ⟨sq_nonneg t, hle⟩ ht_sq_gt
    · linarith [q3Poly_ge_three_of_three_halves_le M hgt.le]

private lemma p4Poly_pos_at_root_p3Poly {M sP3 : ℝ} (hM : 0 < M) (hs : 0 < sP3)
    (hp3 : p3Poly M sP3 = 0) : 0 < p4Poly M sP3 := by
  set D : ℝ := 2 * M ^ 2 - 3
  set u : ℝ := sP3 ^ 2
  have hu_pos : 0 < u := sq_pos_of_pos hs
  have hq3_u : q3Poly M u = 0 := by rw [← p3Poly_eq_q3Poly]; exact hp3
  have hu_lt : u < 3 / 2 := by
    by_contra h_not; push Not at h_not; linarith [q3Poly_ge_three_of_three_halves_le M h_not]
  have hp4_id : p4Poly M sP3 = (2 * u ^ 2 - D * u + 6) * (sP3 + M) + 2 * sP3 ^ 3 := by
    dsimp only [p4Poly, u, D]; ring
  have hR_pos : 0 < 2 * u ^ 2 - D * u + 6 := by
    rcases lt_or_ge (D ^ 2) 48 with hdisc_lt | hdisc_ge
    · rw [show 2 * u ^ 2 - D * u + 6 = 2 * (u - D / 4) ^ 2 + (48 - D ^ 2) / 8 by ring]
      nlinarith [sq_nonneg (u - D / 4)]
    · have hD_pos : 0 < D := by
        by_contra h_not; push Not at h_not
        have hD_lo : -3 < D := by dsimp only [D]; nlinarith
        nlinarith [mul_self_nonneg D]
      set S : ℝ := Real.sqrt (D ^ 2 - 48)
      have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
      have hS_sq : S ^ 2 = D ^ 2 - 48 := Real.sq_sqrt (sub_nonneg.mpr hdisc_ge)
      have hS_lt_D : S < D := by nlinarith [show S ^ 2 < D ^ 2 by rw [hS_sq]; linarith]
      set sc : ℝ := (D - S) / 4
      have hsc_pos : 0 < sc := by dsimp only [sc]; linarith
      have hR_sc : 2 * sc ^ 2 - D * sc + 6 = 0 := by
        calc 2 * ((D - S) / 4) ^ 2 - D * ((D - S) / 4) + 6 = (S ^ 2 - (D ^ 2 - 48)) / 8 := by
              ring
          _ = 0 := by rw [hS_sq]; ring
      have hq3_sc_id : q3Poly M sc =
          (2 * sc - D) * (2 * sc ^ 2 - D * sc + 6) + (4 * D + 6) * sc - 24 := by
        dsimp only [q3Poly, D]; ring
      have hq3_sc_pos : 0 < q3Poly M sc := by
        rw [hq3_sc_id, hR_sc, mul_zero, zero_add]
        have h_lhs_pos : 0 < (2 * D + 3) * D - 48 := by nlinarith
        have h_sq_diff : ((2 * D + 3) * D - 48) ^ 2 - ((2 * D + 3) * S) ^ 2 =
            48 * (6 * D + 57) := by
          calc ((2 * D + 3) * D - 48) ^ 2 - ((2 * D + 3) * S) ^ 2
              = (2 * D + 3) ^ 2 * D ^ 2 - 96 * (2 * D + 3) * D + 2304 -
                  (2 * D + 3) ^ 2 * S ^ 2 := by ring
            _ = 48 * (6 * D + 57) := by rw [hS_sq]; ring
        have h_ineq : (2 * D + 3) * S < (2 * D + 3) * D - 48 := by
          nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * D + 3) hS_nn]
        dsimp only [sc]; linarith
      have hu_lt_sc : u < sc := by
        by_contra h_not; push Not at h_not
        have hle := (strictMonoOn_q3Poly M).monotoneOn
          ⟨hsc_pos.le, h_not.trans hu_lt.le⟩ ⟨hu_pos.le, hu_lt.le⟩ h_not
        linarith
      have h_fact : 2 * u ^ 2 - D * u + 6 = 2 * (u - sc) * (u - (D + S) / 4) := by
        have hid : 2 * u ^ 2 - D * u + 6 - 2 * (u - sc) * (u - (D + S) / 4) =
            (S ^ 2 - (D ^ 2 - 48)) / 8 := by dsimp only [sc]; ring
        rw [hS_sq] at hid; linarith
      rw [h_fact]
      have h_lt2 : u < (D + S) / 4 := by dsimp only [sc] at hu_lt_sc; linarith
      nlinarith [mul_pos_of_neg_of_neg (sub_neg.mpr hu_lt_sc) (sub_neg.mpr h_lt2)]
  rw [hp4_id]
  nlinarith [mul_pos hR_pos (by linarith : 0 < sP3 + M), show 0 < 2 * sP3 ^ 3 by positivity]

private lemma strictMonoOn_psi2DimThree {M : ℝ} (hM : 0 < M) {s : Set ℝ} (hs : Convex ℝ s)
    (hs_pos : ∀ t ∈ interior s, 0 < t) (hp3 : ∀ t ∈ s, p3Poly M t ≠ 0)
    (hp5 : ∀ t ∈ interior s, p5Poly M t < 0) : StrictMonoOn (psi2DimThree M) s := by
  refine strictMonoOn_of_deriv_pos hs
    (fun t ht ↦ (hasDerivAt_psi2DimThree
      (hp3 t ht)).differentiableAt.continuousAt.continuousWithinAt)
    fun t ht ↦ ?_
  have hts := interior_subset ht
  rw [(hasDerivAt_psi2DimThree (hp3 t hts)).deriv]
  have ht0 : 0 < t := hs_pos t ht
  have hp1 := p1Poly_pos hM ht0.le
  have hp3_sq : 0 < (p3Poly M t) ^ 2 := sq_pos_of_ne_zero (hp3 t hts)
  have hnum : 0 < -8 * t * p1Poly M t * p5Poly M t := by
    have hneg : 8 * t * p1Poly M t * p5Poly M t < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (hp5 t ht)
    linarith
  exact mul_pos (div_pos hnum hp3_sq) (Real.exp_pos _)

private lemma strictAntiOn_psi2DimThree {M : ℝ} (hM : 0 < M) {s : Set ℝ} (hs : Convex ℝ s)
    (hs_pos : ∀ t ∈ s, 0 < t) (hp3 : ∀ t ∈ s, p3Poly M t ≠ 0)
    (hp5 : ∀ t ∈ interior s, 0 < p5Poly M t) : StrictAntiOn (psi2DimThree M) s := by
  refine strictAntiOn_of_deriv_neg hs
    (fun t ht ↦ (hasDerivAt_psi2DimThree
      (hp3 t ht)).differentiableAt.continuousAt.continuousWithinAt)
    fun t ht ↦ ?_
  have hts := interior_subset ht
  rw [(hasDerivAt_psi2DimThree (hp3 t hts)).deriv]
  have ht0 : 0 < t := hs_pos t hts
  have hp1 := p1Poly_pos hM ht0.le
  have hp3_sq : 0 < (p3Poly M t) ^ 2 := sq_pos_of_ne_zero (hp3 t hts)
  have hnum : -8 * t * p1Poly M t * p5Poly M t < 0 := by
    have hpos : 0 < 8 * t * p1Poly M t * p5Poly M t := mul_pos (by positivity) (hp5 t ht)
    linarith
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hnum hp3_sq) (Real.exp_pos _)

private lemma pos_of_strictAntiOn_tendsto_zero {f : ℝ → ℝ} {a t : ℝ} (ha : a ≤ t)
    (hanti : StrictAntiOn f (Ici a)) (htend : Tendsto f atTop (𝓝 0)) : 0 < f t := by
  have hlt : f (t + 1) < f t := hanti ha (mem_Ici.mpr (by linarith)) (by linarith)
  have hge : 0 ≤ f (t + 1) := le_of_tendsto htend
    (eventually_ge_atTop (t + 1) |>.mono fun s hs ↦
      hanti.antitoneOn (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) hs)
  linarith

private lemma neg_of_strictMonoOn_tendsto_zero {f : ℝ → ℝ} {a t : ℝ} (ha : a ≤ t)
    (hmono : StrictMonoOn f (Ici a)) (htend : Tendsto f atTop (𝓝 0)) : f t < 0 := by
  have hlt : f t < f (t + 1) := hmono ha (mem_Ici.mpr (by linarith)) (by linarith)
  have hle : f (t + 1) ≤ 0 := ge_of_tendsto htend
    (eventually_ge_atTop (t + 1) |>.mono fun s hs ↦
      hmono.monotoneOn (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) hs)
  linarith

private lemma neg_of_strictMonoOn_Ioi_tendsto_zero {f : ℝ → ℝ} {a t : ℝ} (ha : a < t)
    (hmono : StrictMonoOn f (Ioi a)) (htend : Tendsto f atTop (𝓝 0)) : f t < 0 := by
  have hlt : f t < f (t + 1) := hmono ha (mem_Ioi.mpr (by linarith)) (by linarith)
  have hle : f (t + 1) ≤ 0 := ge_of_tendsto htend
    (eventually_ge_atTop (t + 1) |>.mono fun s hs ↦
      hmono.monotoneOn (mem_Ioi.mpr (by linarith)) (mem_Ioi.mpr (by linarith)) hs)
  linarith

private lemma psi2DimThree_zero_pos {M : ℝ} (hM : 0 < M) : 0 < psi2DimThree M 0 := by
  have hp3_0 : p3Poly M 0 = -6 * (2 * M ^ 2 + 1) := by dsimp only [p3Poly]; ring
  have hp4_0 : p4Poly M 0 = 6 * M := by dsimp only [p4Poly]; ring
  have hh2_0 : h2DimThree M 0 < 0 := by
    dsimp only [h2DimThree]; rw [hp3_0, hp4_0, zero_sub, neg_sq]
    have h1 : 0 < 6 * (2 * M ^ 2 + 1) * tailInt (-M) := mul_pos (by positivity) (tailInt_pos (-M))
    have h2 : 0 < 6 * M * Real.exp (-M ^ 2) := mul_pos (by positivity) (Real.exp_pos _)
    linarith
  have hp3_neg : p3Poly M 0 < 0 := by rw [hp3_0]; nlinarith [sq_nonneg M]
  exact div_pos_of_neg_of_neg hh2_0 hp3_neg

/-! ### Case (B-1) (`2M^2 ≤ 3`) and Case (B-2) (`2M^2 > 3`) sign charts -/

/-- When `0 < M` and `2 * M ^ 2 ≤ 3`, `deriv (glDimThreeProfileNonzero M) Λ > 0` for all
`Λ > 0`. -/
theorem deriv_glDimThreeProfileNonzero_pos_of_two_mul_sq_le_three {M : ℝ} (hM0 : 0 < M)
    (hM1 : 2 * M ^ 2 ≤ 3) {Lam : ℝ} (hLam : 0 < Lam) :
    0 < deriv (glDimThreeProfileNonzero M) Lam := by
  obtain ⟨sP3, ⟨hsP3_pos, _⟩, hp3_eq, hp3_neg, hp3_pos⟩ := exists_unique_root_p3Poly M
  have hp4_pos : 0 < p4Poly M sP3 := p4Poly_pos_at_root_p3Poly hM0 hsP3_pos hp3_eq
  have hp5_neg : ∀ t : ℝ, p5Poly M t < 0 := fun t ↦ by
    dsimp only [p5Poly]
    have h1 : (2 * M ^ 2 - 3) * t ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg t)
    linarith
  have hpsi_mono_left : StrictMonoOn (psi2DimThree M) (Ico 0 sP3) :=
    strictMonoOn_psi2DimThree hM0 (convex_Ico 0 sP3)
      (fun t ht ↦ by rw [interior_Ico] at ht; exact ht.1)
      (fun t ht ↦ (hp3_neg t ht).ne) fun t _ ↦ hp5_neg t
  have hpsi_mono_right : StrictMonoOn (psi2DimThree M) (Ioi sP3) :=
    strictMonoOn_psi2DimThree hM0 (convex_Ioi sP3)
      (fun t ht ↦ by rw [interior_Ioi] at ht; exact hsP3_pos.trans ht)
      (fun t ht ↦ (hp3_pos t ht).ne') fun t _ ↦ hp5_neg t
  have hh2_neg : ∀ t ≥ 0, h2DimThree M t < 0 := fun t ht ↦ by
    rcases lt_trichotomy t sP3 with hlt | rfl | hgt
    · have hpsi_pos : 0 < psi2DimThree M t := by
        rcases ht.eq_or_lt with rfl | ht_pos
        · exact psi2DimThree_zero_pos hM0
        · exact (psi2DimThree_zero_pos hM0).trans
            (hpsi_mono_left ⟨le_rfl, hsP3_pos⟩ ⟨ht_pos.le, hlt⟩ ht_pos)
      rw [← mul_div_cancel₀ (h2DimThree M t) (hp3_neg t ⟨ht, hlt⟩).ne]
      exact mul_neg_of_neg_of_pos (hp3_neg t ⟨ht, hlt⟩) hpsi_pos
    · dsimp only [h2DimThree]; rw [hp3_eq, zero_mul, zero_sub, neg_lt_zero]
      exact mul_pos hp4_pos (Real.exp_pos _)
    · have hpsi_neg : psi2DimThree M t < 0 :=
        neg_of_strictMonoOn_Ioi_tendsto_zero hgt hpsi_mono_right (tendsto_psi2DimThree_atTop M)
      rw [← mul_div_cancel₀ (h2DimThree M t) (hp3_pos t hgt).ne']
      exact mul_neg_of_pos_of_neg (hp3_pos t hgt) hpsi_neg
  have hphi2_anti : StrictAntiOn (phi2DimThree M) (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0)
      (fun t ht ↦
        (hasDerivAt_phi2DimThree hM0 ht).differentiableAt.continuousAt.continuousWithinAt)
      fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hasDerivAt_phi2DimThree hM0 (mem_Ioi.mp ht).le).deriv]
    have hp1 := p1Poly_pos hM0 (mem_Ioi.mp ht).le
    exact mul_neg_of_pos_of_neg (by positivity) (hh2_neg t (mem_Ioi.mp ht).le)
  have hphi2_pos : 0 < phi2DimThree M Lam :=
    pos_of_strictAntiOn_tendsto_zero hLam.le hphi2_anti (tendsto_phi2DimThree_atTop hM0)
  have hP1 : 0 < p1Poly M Lam := p1Poly_pos hM0 hLam.le
  rw [(hasDerivAt_glDimThreeProfileNonzero M Lam).deriv]
  change 0 < Lam ^ 2 * p1Poly M Lam * Real.erfcx (Lam + M) -
      Lam ^ 2 * p2Poly M Lam * Real.erfcx (Lam - M) - 4 / Real.sqrt Real.pi * M * Lam ^ 3
  rw [glDimThreeProfileNonzero_deriv_eq_phi2 hP1.ne']
  positivity

private lemma exists_sign_change_h2DimThree {M : ℝ} (hM0 : 0 < M) (hM2 : 3 < 2 * M ^ 2) :
    ∃ sPsi2 ∈ Ioo (0 : ℝ) (3 / Real.sqrt (2 * M ^ 2 - 3)),
      (∀ t ∈ Ico 0 sPsi2, h2DimThree M t < 0) ∧
        ∀ t ∈ Ioi sPsi2, 0 < h2DimThree M t := by
  set D : ℝ := 2 * M ^ 2 - 3
  have hD_pos : 0 < D := sub_pos.mpr hM2
  set sP5 : ℝ := 3 / Real.sqrt D
  have hsP5_pos : 0 < sP5 := div_pos three_pos (Real.sqrt_pos.mpr hD_pos)
  have hsP5_sq : sP5 ^ 2 = 9 / D := by
    dsimp only [sP5]; rw [div_pow, Real.sq_sqrt hD_pos.le]; norm_num
  obtain ⟨sP3, ⟨hsP3_pos, _⟩, hp3_eq, hp3_neg, hp3_pos⟩ := exists_unique_root_p3Poly M
  have hp4_pos : 0 < p4Poly M sP3 := p4Poly_pos_at_root_p3Poly hM0 hsP3_pos hp3_eq
  have hp3_sP5_pos : 0 < p3Poly M sP5 := by
    rw [p3Poly_eq_q3Poly, hsP5_sq]
    have hmul : D ^ 3 * q3Poly M (9 / D) =
        3 * ((D ^ 2 + 2 * D - 29) ^ 2 + 116 * D + 131) := by
      dsimp only [q3Poly, D]; field_simp [hD_pos.ne']; ring
    have hrhs : 0 < 3 * ((D ^ 2 + 2 * D - 29) ^ 2 + 116 * D + 131) := by
      nlinarith [sq_nonneg (D ^ 2 + 2 * D - 29)]
    exact (mul_pos_iff_of_pos_left (pow_pos hD_pos 3)).mp (by linarith)
  have hsP3_lt_sP5 : sP3 < sP5 := by
    by_contra h_not; push Not at h_not
    rcases h_not.eq_or_lt with heq | hlt
    · linarith [heq ▸ hp3_eq]
    · linarith [hp3_neg sP5 ⟨hsP5_pos.le, hlt⟩]
  have hp5_neg : ∀ t ∈ Ico 0 sP5, p5Poly M t < 0 := fun t ⟨ht0, hlt⟩ ↦ by
    dsimp only [p5Poly]
    have h1 : t ^ 2 < sP5 ^ 2 := pow_lt_pow_left₀ hlt ht0 two_ne_zero
    have h2 : D * t ^ 2 < 9 :=
      (mul_lt_mul_of_pos_left h1 hD_pos).trans_eq (by rw [hsP5_sq]; field_simp [hD_pos.ne'])
    dsimp only [D] at h2; linarith
  have hp5_pos : ∀ t > sP5, 0 < p5Poly M t := fun t ht ↦ by
    dsimp only [p5Poly]
    have h1 : sP5 ^ 2 < t ^ 2 := pow_lt_pow_left₀ ht hsP5_pos.le two_ne_zero
    have h2 : 9 < D * t ^ 2 :=
      (by rw [hsP5_sq]; field_simp [hD_pos.ne'] : 9 = D * sP5 ^ 2).symm ▸
        mul_lt_mul_of_pos_left h1 hD_pos
    dsimp only [D] at h2; linarith
  have hpsi_mono_left : StrictMonoOn (psi2DimThree M) (Ico 0 sP3) :=
    strictMonoOn_psi2DimThree hM0 (convex_Ico 0 sP3)
      (fun t ht ↦ by rw [interior_Ico] at ht; exact ht.1)
      (fun t ht ↦ (hp3_neg t ht).ne) fun t ht ↦ by
        rw [interior_Ico] at ht; exact hp5_neg t ⟨ht.1.le, ht.2.trans hsP3_lt_sP5⟩
  have hpsi_anti_right : StrictAntiOn (psi2DimThree M) (Ici sP5) :=
    strictAntiOn_psi2DimThree hM0 (convex_Ici sP5) (fun _ ht ↦ hsP5_pos.trans_le ht)
      (fun t ht ↦ (hp3_pos t (hsP3_lt_sP5.trans_le ht)).ne') fun t ht ↦ by
        rw [interior_Ici] at ht; exact hp5_pos t ht
  have hpsi_pos_right : ∀ t ≥ sP5, 0 < psi2DimThree M t := fun t ht ↦
    pos_of_strictAntiOn_tendsto_zero ht hpsi_anti_right (tendsto_psi2DimThree_atTop M)
  have hh2_cont : Continuous (h2DimThree M) := by
    have ht_cont : Continuous (fun t : ℝ ↦ tailInt (t - M)) := Differentiable.continuous fun t ↦
      ((hasDerivAt_tailInt (t - M)).comp (h := fun x : ℝ ↦ x - M) t
        ((hasDerivAt_id t).sub_const M)).differentiableAt
    have hp3_cont : Continuous (p3Poly M) := by
      change Continuous fun t : ℝ ↦ 4 * t ^ 6 - 4 * (2 * M ^ 2 - 3) * t ^ 4 +
        (4 * M ^ 4 - 4 * M ^ 2 + 15) * t ^ 2 - 6 * (2 * M ^ 2 + 1); fun_prop
    have hp4_cont : Continuous (p4Poly M) := by
      change Continuous fun t : ℝ ↦ 2 * t ^ 5 + 2 * M * t ^ 4 - (2 * M ^ 2 - 5) * t ^ 3 -
        (2 * M ^ 2 - 3) * M * t ^ 2 + 6 * t + 6 * M; fun_prop
    exact (hp3_cont.mul ht_cont).sub (hp4_cont.mul (by fun_prop))
  have hh2_sP3_neg : h2DimThree M sP3 < 0 := by
    dsimp only [h2DimThree]; rw [hp3_eq, zero_mul, zero_sub, neg_lt_zero]
    exact mul_pos hp4_pos (Real.exp_pos _)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp hh2_cont.continuousAt
    (-h2DimThree M sP3) (by linarith)
  set s1 : ℝ := sP3 + min (δ / 2) ((sP5 - sP3) / 2)
  have hs1_gt : sP3 < s1 := by
    have hm : 0 < min (δ / 2) ((sP5 - sP3) / 2) := lt_min (by positivity) (by linarith)
    dsimp only [s1]; linarith
  have hs1_lt : s1 < sP5 := by
    have hm : min (δ / 2) ((sP5 - sP3) / 2) ≤ (sP5 - sP3) / 2 := min_le_right _ _
    dsimp only [s1]; linarith
  have hh2_s1_neg : h2DimThree M s1 < 0 := by
    have hdist : dist s1 sP3 < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      have hm : min (δ / 2) ((sP5 - sP3) / 2) ≤ δ / 2 := min_le_left _ _
      dsimp only [s1]; linarith
    have hdiff := hδ_ball hdist
    rw [Real.dist_eq] at hdiff
    linarith [(abs_lt.mp hdiff).2]
  have hpsi_s1_neg : psi2DimThree M s1 < 0 :=
    div_neg_of_neg_of_pos hh2_s1_neg (hp3_pos s1 hs1_gt)
  have hpsi_mono_mid : StrictMonoOn (psi2DimThree M) (Ioc sP3 sP5) :=
    strictMonoOn_psi2DimThree hM0 (convex_Ioc sP3 sP5)
      (fun t ht ↦ by rw [interior_Ioc] at ht; exact hsP3_pos.trans ht.1)
      (fun t ht ↦ (hp3_pos t ht.1).ne') fun t ht ↦ by
        rw [interior_Ioc] at ht; exact hp5_neg t ⟨(hsP3_pos.trans ht.1).le, ht.2⟩
  have hpsi_cont_mid : ContinuousOn (psi2DimThree M) (Icc s1 sP5) := fun t ht ↦
    (hasDerivAt_psi2DimThree
      (hp3_pos t (hs1_gt.trans_le ht.1)).ne').differentiableAt.continuousAt.continuousWithinAt
  obtain ⟨sPsi2, ⟨hsPsi_lo, hsPsi_hi⟩, hsPsi_eq⟩ := intermediate_value_Icc hs1_lt.le
    hpsi_cont_mid ⟨hpsi_s1_neg.le, (hpsi_pos_right sP5 le_rfl).le⟩
  have hsPsi_gt_s1 : s1 < sPsi2 := hsPsi_lo.lt_of_ne fun h ↦ by linarith [h ▸ hsPsi_eq]
  have hsPsi_lt_sP5 : sPsi2 < sP5 := hsPsi_hi.lt_of_ne fun h ↦ by
    have hpos := hpsi_pos_right sP5 le_rfl; linarith [h ▸ hsPsi_eq]
  have hsPsi_gt_sP3 : sP3 < sPsi2 := hs1_gt.trans hsPsi_gt_s1
  refine ⟨sPsi2, ⟨hsP3_pos.trans hsPsi_gt_sP3, hsPsi_lt_sP5⟩, fun t ⟨ht0, ht_lt⟩ ↦ ?_,
    fun t ht_gt ↦ ?_⟩
  · rcases lt_trichotomy t sP3 with hlt | rfl | hgt
    · have hpsi_pos : 0 < psi2DimThree M t := by
        rcases ht0.eq_or_lt with rfl | ht_pos
        · exact psi2DimThree_zero_pos hM0
        · exact (psi2DimThree_zero_pos hM0).trans
            (hpsi_mono_left ⟨le_rfl, hsP3_pos⟩ ⟨ht_pos.le, hlt⟩ ht_pos)
      rw [← mul_div_cancel₀ (h2DimThree M t) (hp3_neg t ⟨ht0, hlt⟩).ne]
      exact mul_neg_of_neg_of_pos (hp3_neg t ⟨ht0, hlt⟩) hpsi_pos
    · exact hh2_sP3_neg
    · have hpsi_neg : psi2DimThree M t < 0 := hsPsi_eq ▸
        hpsi_mono_mid ⟨hgt, ht_lt.le.trans hsPsi_lt_sP5.le⟩
          ⟨hsPsi_gt_sP3, hsPsi_lt_sP5.le⟩ ht_lt
      rw [← mul_div_cancel₀ (h2DimThree M t) (hp3_pos t hgt).ne']
      exact mul_neg_of_pos_of_neg (hp3_pos t hgt) hpsi_neg
  · have ht_gt_sP3 : sP3 < t := hsPsi_gt_sP3.trans ht_gt
    have hpsi_pos : 0 < psi2DimThree M t := by
      rcases le_or_gt t sP5 with hle | hgt
      · exact hsPsi_eq ▸
          hpsi_mono_mid ⟨hsPsi_gt_sP3, hsPsi_lt_sP5.le⟩ ⟨ht_gt_sP3, hle⟩ ht_gt
      · exact hpsi_pos_right t hgt.le
    rw [← mul_div_cancel₀ (h2DimThree M t) (hp3_pos t ht_gt_sP3).ne']
    exact mul_pos (hp3_pos t ht_gt_sP3) hpsi_pos

/-- When `0 ≤ M` and `3 < 2 * M ^ 2`, `glDimThreeProfileNonzero M` is strictly unimodal on
`(0, ∞)` with a unique critical point `Λ^* ∈ (0, 3 / √(2 * M ^ 2 - 3))`. -/
theorem exists_unimodal_glDimThreeProfileNonzero {M : ℝ} (hM2 : 3 < 2 * M ^ 2) (hM0 : 0 ≤ M) :
    ∃ LamStar ∈ Ioo (0 : ℝ) (3 / Real.sqrt (2 * M ^ 2 - 3)),
      (∀ Lam ∈ Ioo 0 LamStar, 0 < deriv (glDimThreeProfileNonzero M) Lam) ∧
        deriv (glDimThreeProfileNonzero M) LamStar = 0 ∧
        ∀ Lam ∈ Ioi LamStar, deriv (glDimThreeProfileNonzero M) Lam < 0 := by
  have hM_pos : 0 < M := by
    rcases hM0.eq_or_lt with rfl | hpos
    · norm_num at hM2
    · exact hpos
  obtain ⟨sPsi2, ⟨hsP_pos, hsP_lt⟩, hh2_neg, hh2_pos⟩ := exists_sign_change_h2DimThree hM_pos hM2
  have hphi_cont : ContinuousOn (phi2DimThree M) (Ici 0) := fun t ht ↦
    (hasDerivAt_phi2DimThree hM_pos ht).differentiableAt.continuousAt.continuousWithinAt
  have hphi_anti : StrictAntiOn (phi2DimThree M) (Icc 0 sPsi2) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 sPsi2) (hphi_cont.mono Icc_subset_Ici_self)
      fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hasDerivAt_phi2DimThree hM_pos ht.1.le).deriv]
    have hp1 := p1Poly_pos hM_pos ht.1.le
    exact mul_neg_of_pos_of_neg (by positivity) (hh2_neg t ⟨ht.1.le, ht.2⟩)
  have hphi_mono : StrictMonoOn (phi2DimThree M) (Ici sPsi2) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici sPsi2)
      (hphi_cont.mono (Ici_subset_Ici.mpr hsP_pos.le)) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have ht0 : 0 < t := hsP_pos.trans ht
    rw [(hasDerivAt_phi2DimThree hM_pos ht0.le).deriv]
    have hp1 := p1Poly_pos hM_pos ht0.le
    exact mul_pos (by positivity) (hh2_pos t ht)
  have hphi_neg_right : ∀ t ≥ sPsi2, phi2DimThree M t < 0 := fun t ht ↦
    neg_of_strictMonoOn_tendsto_zero ht hphi_mono (tendsto_phi2DimThree_atTop hM_pos)
  obtain ⟨LamStar, ⟨hL0, hLsP⟩, hL_eq⟩ := intermediate_value_Icc' hsP_pos.le
    (hphi_cont.mono Icc_subset_Ici_self)
    ⟨(hphi_neg_right sPsi2 le_rfl).le, (phi2DimThree_zero_pos hM_pos).le⟩
  have hL_pos : 0 < LamStar := hL0.lt_of_ne fun h ↦ by
    subst h; linarith [phi2DimThree_zero_pos hM_pos]
  have hL_lt_sP : LamStar < sPsi2 := hLsP.lt_of_ne fun h ↦ by
    have hneg := hphi_neg_right sPsi2 le_rfl; linarith [h ▸ hL_eq]
  have hderiv_sign : ∀ Lam ≥ 0,
      deriv (glDimThreeProfileNonzero M) Lam =
        (2 / Real.sqrt Real.pi) * Lam ^ 2 * p1Poly M Lam * Real.exp ((Lam + M) ^ 2) *
          phi2DimThree M Lam := fun Lam hLam ↦ by
    rw [(hasDerivAt_glDimThreeProfileNonzero M Lam).deriv]
    exact glDimThreeProfileNonzero_deriv_eq_phi2 (p1Poly_pos hM_pos hLam).ne'
  refine ⟨LamStar, ⟨hL_pos, hL_lt_sP.trans hsP_lt⟩, fun Lam hLam ↦ ?_, ?_, fun Lam hLam ↦ ?_⟩
  · rw [hderiv_sign Lam hLam.1.le]
    have hphi_pos : 0 < phi2DimThree M Lam :=
      hL_eq ▸ hphi_anti ⟨hLam.1.le, hLam.2.le.trans hL_lt_sP.le⟩ ⟨hL_pos.le, hL_lt_sP.le⟩ hLam.2
    have hp1 := p1Poly_pos hM_pos hLam.1.le
    have hL2 : 0 < Lam ^ 2 := sq_pos_of_pos hLam.1
    positivity
  · rw [hderiv_sign LamStar hL_pos.le, hL_eq, mul_zero]
  · have hLam_pos : 0 < Lam := hL_pos.trans hLam
    rw [hderiv_sign Lam hLam_pos.le]
    have hphi_neg : phi2DimThree M Lam < 0 := by
      rcases le_or_gt Lam sPsi2 with hle | hgt
      · exact hL_eq ▸ hphi_anti ⟨hL_pos.le, hL_lt_sP.le⟩ ⟨hLam_pos.le, hle⟩ hLam
      · exact hphi_neg_right Lam hgt.le
    have hp1 := p1Poly_pos hM_pos hLam_pos.le
    have hL2 : 0 < Lam ^ 2 := sq_pos_of_pos hLam_pos
    exact mul_neg_of_pos_of_neg (by positivity) hphi_neg

end Papers.arxiv_2501_11280

end
