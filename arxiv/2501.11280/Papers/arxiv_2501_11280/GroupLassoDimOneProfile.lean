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
# One-Dimensional Group-Lasso Marginal Likelihood Profile and Sign Analysis

Defines the dimensionless one-dimensional profile
$G_1(M, \Lambda) = \Lambda\bigl(\mathrm{erfcx}(\Lambda + M) + \mathrm{erfcx}(\Lambda - M)\bigr)$
for $m = 1$ group-lasso and lasso empirical Bayes marginal likelihoods, derives its derivative
factorization via $\phi_2$ and $\psi_2$, and establishes strict monotonicity on $(0, \infty)$ when
$2M^2 \le 1$ and strict unimodality with unique critical point
$\Lambda^* \in \bigl(0, \sqrt{2 / (2M^2 - 1)}\bigr)$ when $2M^2 > 1$ (supporting Eq. (7),
Proposition 4, and Theorem 1 at $m = 1$ of Yoshida and Watanabe,
`main.tex`).

## Main declarations

- `Papers.arxiv_2501_11280.glDimOneProfile`: dimensionless $m = 1$ profile
  $\Lambda\bigl(\mathrm{erfcx}(\Lambda + M) + \mathrm{erfcx}(\Lambda - M)\bigr)$.
- `Papers.arxiv_2501_11280.hasDerivAt_glDimOneProfile`: explicit first derivative in $\Lambda$.
- `Papers.arxiv_2501_11280.tendsto_glDimOneProfile_atTop`: asymptotic limit $2/\sqrt{\pi}$ as
  $\Lambda \to +\infty$.
- `Papers.arxiv_2501_11280.deriv_glDimOneProfile_pos_of_two_mul_sq_le_one`: strictly positive
  derivative on $(0, \infty)$ for $0 \le M$ and $2M^2 \le 1$.
- `Papers.arxiv_2501_11280.exists_unimodal_glDimOneProfile`: unique critical point
  $\Lambda^* \in (0, \sqrt{2 / (2M^2 - 1)})$ and sign chart of $\partial_\Lambda G_1$ for
  $2M^2 > 1$.

## Source correspondence (`main.tex`)

- Eq. (7) (`\label{eq: empirical Bayes estimator for lasso}`, lines 220–235), Proposition 4
  (`m = 1`, lines 350–355), and Theorem 1 (`m = 1`, lines 273–295): profile calculus extracted for
  downstream use in `GroupLassoDimOne.lean`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2501_11280

/-! ### Dimensionless `m = 1` profile, derivative, and asymptotic limit -/

/-- Dimensionless `m = 1` group-lasso / lasso marginal likelihood profile
`G_1(M, Λ) = Λ * (erfcx (Λ + M) + erfcx (Λ - M))`. -/
def glDimOneProfile (M Lam : ℝ) : ℝ :=
  Lam * (Real.erfcx (Lam + M) + Real.erfcx (Lam - M))

/-- Unfolding formula for `glDimOneProfile`. -/
theorem glDimOneProfile_def (M Lam : ℝ) :
    glDimOneProfile M Lam = Lam * (Real.erfcx (Lam + M) + Real.erfcx (Lam - M)) := by
  rw [glDimOneProfile]

private def q1Poly (M Lam : ℝ) : ℝ := 2 * Lam ^ 2 + 2 * M * Lam + 1
private def q2Poly (M Lam : ℝ) : ℝ := 2 * Lam ^ 2 - 2 * M * Lam + 1
private def q3Poly (M Lam : ℝ) : ℝ := -4 * Lam ^ 4 + (4 * M ^ 2 - 2) * Lam ^ 2 - 2
private def q4Poly (M Lam : ℝ) : ℝ := 2 * Lam ^ 3 + 2 * M * Lam ^ 2 - 1 / M

private lemma q1Poly_pos {M Lam : ℝ} (hM : 0 ≤ M) (hLam : 0 ≤ Lam) : 0 < q1Poly M Lam := by
  dsimp only [q1Poly]
  positivity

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
    ext x
    exact TauCeti.Real.integral_Ioi_exp_neg_sq x
  rw [heq]
  have hd := (TauCeti.Real.hasStrictDerivAt_erfc a).hasDerivAt.const_mul (Real.sqrt Real.pi / 2)
  refine hd.congr_deriv ?_
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi]

private lemma tailInt_pos (a : ℝ) : 0 < tailInt a := by
  rw [tailInt_eq_erfcx]
  exact mul_pos (mul_pos (by positivity) (Real.exp_pos _)) (Real.erfcx_pos a)

private def phi2DimOne (M Lam : ℝ) : ℝ :=
  tailInt (Lam + M) + (q2Poly M Lam / q1Poly M Lam) * Real.exp (-4 * M * Lam) * tailInt (Lam - M) -
    (2 * Lam / q1Poly M Lam) * Real.exp (-(Lam + M) ^ 2)

private def h2DimOne (M Lam : ℝ) : ℝ :=
  q3Poly M Lam * tailInt (Lam - M) + q4Poly M Lam * Real.exp (-(Lam - M) ^ 2)

private def psi2DimOne (M Lam : ℝ) : ℝ := h2DimOne M Lam / q3Poly M Lam

/-- Exact first derivative of `glDimOneProfile M` on `ℝ`. -/
theorem hasDerivAt_glDimOneProfile (M Lam : ℝ) :
    HasDerivAt (glDimOneProfile M)
      ((2 * Lam ^ 2 + 2 * M * Lam + 1) * Real.erfcx (Lam + M) +
        (2 * Lam ^ 2 - 2 * M * Lam + 1) * Real.erfcx (Lam - M) -
        4 * Lam / Real.sqrt Real.pi) Lam := by
  have hd_add : HasDerivAt (fun x : ℝ ↦ Real.erfcx (x + M))
      (2 * (Lam + M) * Real.erfcx (Lam + M) - 2 / Real.sqrt Real.pi) Lam := by
    have h := (Real.hasDerivAt_erfcx (Lam + M)).comp (h := fun x : ℝ ↦ x + M) Lam
      ((hasDerivAt_id Lam).add (hasDerivAt_const Lam M))
    exact h.congr_deriv (by ring)
  have hd_sub : HasDerivAt (fun x : ℝ ↦ Real.erfcx (x - M))
      (2 * (Lam - M) * Real.erfcx (Lam - M) - 2 / Real.sqrt Real.pi) Lam := by
    have h := (Real.hasDerivAt_erfcx (Lam - M)).comp (h := fun x : ℝ ↦ x - M) Lam
      ((hasDerivAt_id Lam).sub (hasDerivAt_const Lam M))
    exact h.congr_deriv (by ring)
  have hd := (hasDerivAt_id Lam).mul (hd_add.add hd_sub)
  have hfun : (id * ((fun x : ℝ ↦ Real.erfcx (x + M)) + fun x : ℝ ↦ Real.erfcx (x - M))) =
      glDimOneProfile M := by
    ext x
    simp [glDimOneProfile_def]
  rw [hfun] at hd
  refine hd.congr_deriv ?_
  change 1 * (Real.erfcx (Lam + M) + Real.erfcx (Lam - M)) +
      Lam * (2 * (Lam + M) * Real.erfcx (Lam + M) - 2 / Real.sqrt Real.pi +
        (2 * (Lam - M) * Real.erfcx (Lam - M) - 2 / Real.sqrt Real.pi)) = _
  ring

private lemma glDimOneProfile_deriv_eq_phi2 {M Lam : ℝ} (hQ1 : q1Poly M Lam ≠ 0) :
    q1Poly M Lam * Real.erfcx (Lam + M) + q2Poly M Lam * Real.erfcx (Lam - M) -
      4 * Lam / Real.sqrt Real.pi =
      (2 / Real.sqrt Real.pi) * Real.exp ((Lam + M) ^ 2) * q1Poly M Lam * phi2DimOne M Lam := by
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  dsimp only [phi2DimOne]
  rw [tailInt_eq_erfcx (Lam + M), tailInt_eq_erfcx (Lam - M)]
  have hexp1 : Real.exp ((Lam + M) ^ 2) * Real.exp (-(Lam + M) ^ 2) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexp2 :
      Real.exp ((Lam + M) ^ 2) * Real.exp (-4 * M * Lam) * Real.exp (-(Lam - M) ^ 2) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    have h0 : (Lam + M) ^ 2 + -4 * M * Lam + -(Lam - M) ^ 2 = 0 := by ring
    rw [h0, Real.exp_zero]
  calc
    q1Poly M Lam * Real.erfcx (Lam + M) + q2Poly M Lam * Real.erfcx (Lam - M) -
        4 * Lam / Real.sqrt Real.pi
        = (2 / Real.sqrt Real.pi) * q1Poly M Lam *
            ((Real.sqrt Real.pi / 2) * (Real.exp ((Lam + M) ^ 2) * Real.exp (-(Lam + M) ^ 2)) *
                Real.erfcx (Lam + M) +
              (q2Poly M Lam / q1Poly M Lam) * (Real.sqrt Real.pi / 2) *
                (Real.exp ((Lam + M) ^ 2) * Real.exp (-4 * M * Lam) *
                  Real.exp (-(Lam - M) ^ 2)) * Real.erfcx (Lam - M) -
              (2 * Lam / q1Poly M Lam) *
                (Real.exp ((Lam + M) ^ 2) * Real.exp (-(Lam + M) ^ 2))) := by
      rw [hexp1, hexp2]
      field_simp [hpi, hQ1]
      ring
    _ = _ := by ring

/-- Asymptotic limit `glDimOneProfile M Λ → 2 / √π` as `Λ → +∞`. -/
theorem tendsto_glDimOneProfile_atTop (M : ℝ) :
    Tendsto (glDimOneProfile M) atTop (𝓝 (2 / Real.sqrt Real.pi)) := by
  have h_shift : ∀ c : ℝ, Tendsto (fun Lam : ℝ ↦ Lam * Real.erfcx (Lam + c)) atTop
      (𝓝 (1 / Real.sqrt Real.pi)) := fun c ↦ by
    have heq : ∀ᶠ Lam : ℝ in atTop,
        Lam * Real.erfcx (Lam + c) =
          (Lam / (Lam + c)) * ((Lam + c) * Real.erfcx (Lam + c)) := by
      filter_upwards [eventually_gt_atTop (-c)] with Lam hLam
      field_simp [(by linarith : Lam + c ≠ 0)]
    have hrat : Tendsto (fun Lam : ℝ ↦ Lam / (Lam + c)) atTop (𝓝 1) := by
      have hq : ∀ᶠ Lam : ℝ in atTop, Lam / (Lam + c) = 1 / (1 + c / Lam) := by
        filter_upwards [eventually_gt_atTop (max 0 (-c))] with Lam hLam
        have h0 : 0 < Lam := (le_max_left 0 (-c)).trans_lt hLam
        have hc : -c < Lam := (le_max_right 0 (-c)).trans_lt hLam
        field_simp [h0.ne', (by linarith : Lam + c ≠ 0)]
      have ht : Tendsto (fun Lam : ℝ ↦ 1 / (1 + c / Lam)) atTop (𝓝 (1 / (1 + 0))) :=
        tendsto_const_nhds.div
          (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)) (by norm_num)
      rw [add_zero, div_one] at ht
      exact ht.congr' (EventuallyEq.symm hq)
    have herf : Tendsto (fun Lam : ℝ ↦ (Lam + c) * Real.erfcx (Lam + c)) atTop
        (𝓝 (1 / Real.sqrt Real.pi)) :=
      Real.tendsto_mul_erfcx_atTop.comp (tendsto_atTop_add_const_right atTop c tendsto_id)
    have hprod := hrat.mul herf
    rw [one_mul] at hprod
    exact hprod.congr' (EventuallyEq.symm heq)
  have hsum := (h_shift M).add (h_shift (-M))
  rw [show 1 / Real.sqrt Real.pi + 1 / Real.sqrt Real.pi = 2 / Real.sqrt Real.pi by ring] at hsum
  refine hsum.congr fun Lam ↦ ?_
  rw [glDimOneProfile_def, sub_eq_add_neg, mul_add]

private lemma tendsto_tailInt_atTop : Tendsto tailInt atTop (𝓝 0) := by
  have hprod : Tendsto (fun x : ℝ ↦ Real.sqrt Real.pi / 2 * Real.exp (-x ^ 2) * Real.erfcx x)
      atTop (𝓝 (Real.sqrt Real.pi / 2 * 0 * 0)) :=
    ((tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero)))).mul
        Real.tendsto_erfcx_atTop)
  rw [mul_zero] at hprod
  exact hprod.congr fun x ↦ (tailInt_eq_erfcx x).symm

private lemma tendsto_phi2DimOne_atTop {M : ℝ} (hM : 0 ≤ M) :
    Tendsto (phi2DimOne M) atTop (𝓝 0) := by
  have ht1 : Tendsto (fun Lam : ℝ ↦ tailInt (Lam + M)) atTop (𝓝 0) :=
    tendsto_tailInt_atTop.comp (tendsto_atTop_add_const_right atTop M tendsto_id)
  have ht_sub : Tendsto (fun Lam : ℝ ↦ tailInt (Lam - M)) atTop (𝓝 0) :=
    (tendsto_tailInt_atTop.comp (tendsto_atTop_add_const_right atTop (-M) tendsto_id)).congr
      fun Lam ↦ by rw [sub_eq_add_neg]; rfl
  have h_bounded_q2 : ∀ᶠ Lam : ℝ in atTop,
      |q2Poly M Lam / q1Poly M Lam * Real.exp (-4 * M * Lam)| ≤ 1 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with Lam hLam
    have hQ1_pos : 0 < q1Poly M Lam := q1Poly_pos hM hLam
    have h_abs_q2 : |q2Poly M Lam| ≤ q1Poly M Lam := by
      rw [abs_le]; dsimp only [q1Poly, q2Poly]
      constructor <;> nlinarith [sq_nonneg (Lam - M), sq_nonneg (Lam + M)]
    have hexp_le : Real.exp (-4 * M * Lam) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
    rw [abs_mul, abs_div, abs_of_pos hQ1_pos, abs_of_pos (Real.exp_pos _)]
    calc
      |q2Poly M Lam| / q1Poly M Lam * Real.exp (-4 * M * Lam)
          ≤ 1 * 1 := mul_le_mul ((div_le_one hQ1_pos).mpr h_abs_q2) hexp_le
            (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
  have ht2 : Tendsto
      (fun Lam : ℝ ↦ (q2Poly M Lam / q1Poly M Lam) * Real.exp (-4 * M * Lam) * tailInt (Lam - M))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa using ht_sub.abs : Tendsto (fun x : ℝ ↦ |tailInt (x - M)|) atTop (𝓝 0))
    filter_upwards [h_bounded_q2] with Lam hLam
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [abs_nonneg (tailInt (Lam - M))]
  have ht3 : Tendsto (fun Lam : ℝ ↦ (2 * Lam / q1Poly M Lam) * Real.exp (-(Lam + M) ^ 2))
      atTop (𝓝 0) := by
    have h_bd : ∀ᶠ Lam : ℝ in atTop,
        |(2 * Lam / q1Poly M Lam) * Real.exp (-(Lam + M) ^ 2)| ≤ Real.exp (-(Lam + M) ^ 2) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with Lam hLam
      have hQ1_pos : 0 < q1Poly M Lam := q1Poly_pos hM hLam
      have h2L : 2 * Lam ≤ q1Poly M Lam := by
        dsimp only [q1Poly]; nlinarith [sq_nonneg (Lam - 1), mul_nonneg hM hLam]
      rw [abs_mul, abs_div, abs_of_nonneg (by positivity), abs_of_pos hQ1_pos,
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (Real.exp_pos _).le ((div_le_one hQ1_pos).mpr h2L)
    have hexp0 : Tendsto (fun Lam : ℝ ↦ Real.exp (-(Lam + M) ^ 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_right atTop M tendsto_id)))
    refine squeeze_zero_norm' ?_ hexp0
    filter_upwards [h_bd] with Lam hLam
    rwa [Real.norm_eq_abs]
  have hsum := (ht1.add ht2).sub ht3
  rw [add_zero, sub_zero] at hsum
  exact hsum.congr fun _ ↦ rfl

private lemma hasDerivAt_phi2DimOne {M Lam : ℝ} (hM : 0 < M) (hLam : 0 ≤ Lam) :
    HasDerivAt (phi2DimOne M)
      ((4 * M / (q1Poly M Lam) ^ 2) * Real.exp (-4 * M * Lam) * h2DimOne M Lam) Lam := by
  have hQ1 : q1Poly M Lam ≠ 0 := (q1Poly_pos hM.le hLam).ne'
  have hd_q1 : HasDerivAt (q1Poly M) (4 * Lam + 2 * M) Lam :=
    ((((hasDerivAt_pow 2 Lam).const_mul 2).add
      ((hasDerivAt_id Lam).const_mul (2 * M))).add (hasDerivAt_const Lam 1)).congr_deriv (by ring)
  have hd_q2 : HasDerivAt (q2Poly M) (4 * Lam - 2 * M) Lam :=
    ((((hasDerivAt_pow 2 Lam).const_mul 2).sub
      ((hasDerivAt_id Lam).const_mul (2 * M))).add (hasDerivAt_const Lam 1)).congr_deriv (by ring)
  have hd_t1 : HasDerivAt (fun x : ℝ ↦ tailInt (x + M)) (-Real.exp (-(Lam + M) ^ 2)) Lam :=
    ((hasDerivAt_tailInt (Lam + M)).comp (h := fun x : ℝ ↦ x + M) Lam
      ((hasDerivAt_id Lam).add (hasDerivAt_const Lam M))).congr_deriv (by ring)
  have hd_t2 : HasDerivAt (fun x : ℝ ↦ tailInt (x - M)) (-Real.exp (-(Lam - M) ^ 2)) Lam :=
    ((hasDerivAt_tailInt (Lam - M)).comp (h := fun x : ℝ ↦ x - M) Lam
      ((hasDerivAt_id Lam).sub (hasDerivAt_const Lam M))).congr_deriv (by ring)
  have hd_e4 : HasDerivAt (fun x : ℝ ↦ Real.exp (-4 * M * x))
      ((-4 * M) * Real.exp (-4 * M * Lam)) Lam :=
    ((hasDerivAt_id Lam).const_mul (-4 * M)).exp.congr_deriv (by dsimp [id]; ring)
  have hd_e_plus : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x + M) ^ 2))
      ((-2 * (Lam + M)) * Real.exp (-(Lam + M) ^ 2)) Lam := by
    have harg : HasDerivAt (fun x : ℝ ↦ -(x + M) ^ 2) (-2 * (Lam + M)) Lam := by
      have h1 := (((hasDerivAt_id Lam).add (hasDerivAt_const Lam M)).pow 2).neg
      exact h1.congr_deriv (by simp only [Pi.add_apply, id]; ring)
    exact harg.exp.congr_deriv (by ring)
  have hd_all := (hd_t1.add (((hd_q2.div hd_q1 hQ1).mul hd_e4).mul hd_t2)).sub
    ((((hasDerivAt_id Lam).const_mul 2).div hd_q1 hQ1).mul hd_e_plus)
  have hfun : (((fun x ↦ tailInt (x + M)) +
        (q2Poly M / q1Poly M * fun x ↦ Real.exp (-4 * M * x)) * fun x ↦ tailInt (x - M)) -
        (fun y ↦ 2 * id y) / q1Poly M * fun x ↦ Real.exp (-(x + M) ^ 2)) = phi2DimOne M := by
    ext x; simp [phi2DimOne]
  rw [hfun] at hd_all
  refine hd_all.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.div_apply, id]
  have hexp_rel :
      Real.exp (-(Lam + M) ^ 2) = Real.exp (-4 * M * Lam) * Real.exp (-(Lam - M) ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_rel]
  dsimp only [h2DimOne, q1Poly, q2Poly, q3Poly, q4Poly]
  have hM_ne : M ≠ 0 := hM.ne'
  field_simp [hQ1, hM_ne]
  ring

private lemma hasDerivAt_psi2DimOne {M Lam : ℝ} (hM : 0 < M) (hQ3 : q3Poly M Lam ≠ 0) :
    HasDerivAt (psi2DimOne M)
      (Real.exp (-(Lam - M) ^ 2) / (q3Poly M Lam) ^ 2 *
        (4 * Lam * q1Poly M Lam / M) * ((2 * M ^ 2 - 1) * Lam ^ 2 - 2)) Lam := by
  have hd_q3 : HasDerivAt (q3Poly M) (-16 * Lam ^ 3 + 2 * (4 * M ^ 2 - 2) * Lam) Lam :=
    ((((hasDerivAt_pow 4 Lam).const_mul (-4)).add
      ((hasDerivAt_pow 2 Lam).const_mul (4 * M ^ 2 - 2))).sub
        (hasDerivAt_const Lam 2)).congr_deriv (by ring)
  have hd_q4 : HasDerivAt (q4Poly M) (6 * Lam ^ 2 + 4 * M * Lam) Lam :=
    ((((hasDerivAt_pow 3 Lam).const_mul 2).add
      ((hasDerivAt_pow 2 Lam).const_mul (2 * M))).sub
        (hasDerivAt_const Lam (1 / M))).congr_deriv (by ring)
  have hd_t : HasDerivAt (fun x : ℝ ↦ tailInt (x - M)) (-Real.exp (-(Lam - M) ^ 2)) Lam :=
    ((hasDerivAt_tailInt (Lam - M)).comp (h := fun x : ℝ ↦ x - M) Lam
      ((hasDerivAt_id Lam).sub (hasDerivAt_const Lam M))).congr_deriv (by ring)
  have hd_e : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x - M) ^ 2))
      ((-2 * (Lam - M)) * Real.exp (-(Lam - M) ^ 2)) Lam := by
    have harg : HasDerivAt (fun x : ℝ ↦ -(x - M) ^ 2) (-2 * (Lam - M)) Lam := by
      have h1 := (((hasDerivAt_id Lam).sub (hasDerivAt_const Lam M)).pow 2).neg
      exact h1.congr_deriv (by simp only [Pi.sub_apply, id]; ring)
    exact harg.exp.congr_deriv (by ring)
  have hd_h2 : HasDerivAt (h2DimOne M)
      (((-16 * Lam ^ 3 + 2 * (4 * M ^ 2 - 2) * Lam) * tailInt (Lam - M) +
          q3Poly M Lam * (-Real.exp (-(Lam - M) ^ 2))) +
        ((6 * Lam ^ 2 + 4 * M * Lam) * Real.exp (-(Lam - M) ^ 2) +
          q4Poly M Lam * ((-2 * (Lam - M)) * Real.exp (-(Lam - M) ^ 2)))) Lam :=
    (hd_q3.mul hd_t).add (hd_q4.mul hd_e)
  have hd := hd_h2.div hd_q3 hQ3
  refine hd.congr_deriv ?_
  dsimp only [h2DimOne, q1Poly, q3Poly, q4Poly]
  have hM_ne : M ≠ 0 := hM.ne'
  field_simp [hQ3, hM_ne]
  ring

private lemma tendsto_psi2DimOne_atTop (M : ℝ) :
    Tendsto (psi2DimOne M) atTop (𝓝 0) := by
  have ht_sub : Tendsto (fun Lam : ℝ ↦ tailInt (Lam - M)) atTop (𝓝 0) :=
    (tendsto_tailInt_atTop.comp (tendsto_atTop_add_const_right atTop (-M) tendsto_id)).congr
      fun Lam ↦ by rw [sub_eq_add_neg]; rfl
  have h_q3_lt : ∀ᶠ Lam : ℝ in atTop, q3Poly M Lam ≤ -Lam ^ 4 := by
    filter_upwards [eventually_ge_atTop (max 1 |4 * M ^ 2 - 2|)] with Lam hLam
    have h1 : 1 ≤ Lam := (le_max_left _ _).trans hLam
    have h3 : 4 * M ^ 2 - 2 ≤ Lam := (le_abs_self _).trans ((le_max_right _ _).trans hLam)
    have h4 : (4 * M ^ 2 - 2) * Lam ^ 2 ≤ 3 * Lam ^ 4 := by
      have hLam2 : 0 ≤ Lam ^ 2 := sq_nonneg Lam
      calc
        (4 * M ^ 2 - 2) * Lam ^ 2 ≤ Lam * Lam ^ 2 := mul_le_mul_of_nonneg_right h3 hLam2
        _ ≤ Lam ^ 2 * Lam ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) hLam2
        _ ≤ 3 * Lam ^ 4 := by nlinarith [pow_nonneg (by linarith : 0 ≤ Lam) 4]
    dsimp only [q3Poly]
    linarith
  have h_rat_exp : Tendsto (fun Lam : ℝ ↦ (q4Poly M Lam / q3Poly M Lam) * Real.exp (-(Lam - M) ^ 2))
      atTop (𝓝 0) := by
    set C4 : ℝ := 2 + 2 * |M| + |1 / M|
    have h_bd : ∀ᶠ Lam : ℝ in atTop,
        |(q4Poly M Lam / q3Poly M Lam) * Real.exp (-(Lam - M) ^ 2)| ≤
          C4 * Real.exp (-(Lam - M) ^ 2) := by
      filter_upwards [h_q3_lt, eventually_ge_atTop (1 : ℝ)] with Lam hq3 hLam1
      have hLam_pos : 0 < Lam := zero_lt_one.trans_le hLam1
      have hq3_neg : q3Poly M Lam < 0 := by
        have hL4 : 0 < Lam ^ 4 := by positivity
        linarith
      have h_abs_q3 : Lam ^ 4 ≤ |q3Poly M Lam| := by rw [abs_of_neg hq3_neg]; linarith
      have h_abs_q4 : |q4Poly M Lam| ≤ C4 * Lam ^ 4 := by
        dsimp only [q4Poly, C4]
        have hL3 : Lam ^ 3 ≤ Lam ^ 4 := by nlinarith [pow_nonneg hLam_pos.le 3]
        have hL2 : Lam ^ 2 ≤ Lam ^ 4 := by nlinarith [sq_nonneg Lam]
        have hL0 : (1 : ℝ) ≤ Lam ^ 4 := one_le_pow₀ hLam1
        have htri : |2 * Lam ^ 3 + 2 * M * Lam ^ 2 - 1 / M| ≤
            2 * Lam ^ 3 + 2 * |M| * Lam ^ 2 + |1 / M| := by
          have ha1 : |2 * Lam ^ 3| = 2 * Lam ^ 3 := abs_of_pos (by positivity)
          have ha2 : |2 * M * Lam ^ 2| = 2 * |M| * Lam ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (sq_pos_of_pos hLam_pos)]
          calc
            |2 * Lam ^ 3 + 2 * M * Lam ^ 2 - 1 / M|
                ≤ |2 * Lam ^ 3 + 2 * M * Lam ^ 2| + |1 / M| := abs_sub _ _
            _ ≤ |2 * Lam ^ 3| + |2 * M * Lam ^ 2| + |1 / M| := by
                linarith [abs_add_le (2 * Lam ^ 3) (2 * M * Lam ^ 2)]
            _ = 2 * Lam ^ 3 + 2 * |M| * Lam ^ 2 + |1 / M| := by rw [ha1, ha2]
        nlinarith [abs_nonneg M, abs_nonneg (1 / M)]
      rw [abs_mul, abs_div, abs_of_pos (Real.exp_pos _)]
      have hdiv : |q4Poly M Lam| / |q3Poly M Lam| ≤ C4 := by
        rw [div_le_iff₀ (abs_pos.mpr hq3_neg.ne)]
        calc
          |q4Poly M Lam| ≤ C4 * Lam ^ 4 := h_abs_q4
          _ ≤ C4 * |q3Poly M Lam| := mul_le_mul_of_nonneg_left h_abs_q3 (by dsimp [C4]; positivity)
      exact mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le
    have hexp0 : Tendsto (fun Lam : ℝ ↦ C4 * Real.exp (-(Lam - M) ^ 2)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ C4 * Real.exp (-(x + -M) ^ 2)) atTop (𝓝 (C4 * 0)) :=
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          ((tendsto_pow_atTop two_ne_zero).comp
            (tendsto_atTop_add_const_right atTop (-M) tendsto_id)))).const_mul C4
      rw [mul_zero] at h0
      exact h0.congr fun Lam ↦ by rw [sub_eq_add_neg]
    refine squeeze_zero_norm' ?_ hexp0
    filter_upwards [h_bd] with Lam hLam
    rwa [Real.norm_eq_abs]
  have hsum := ht_sub.add h_rat_exp
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [h_q3_lt, eventually_ge_atTop (1 : ℝ)] with Lam hq3 hLam1
  have hq3_ne : q3Poly M Lam ≠ 0 := by
    have hL4 : 0 < Lam ^ 4 := by positivity
    linarith
  dsimp only [psi2DimOne, h2DimOne]
  field_simp [hq3_ne]

/-! ### Helper monotonicity/tendsto lemmas for `psi2DimOne` and `phi2DimOne` -/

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

private lemma strictAntiOn_psi2DimOne {M : ℝ} (hM : 0 < M) {s : Set ℝ} (hs : Convex ℝ s)
    (hs_pos : ∀ t ∈ interior s, 0 < t) (hq3 : ∀ t ∈ s, q3Poly M t ≠ 0)
    (hpoly : ∀ t ∈ interior s, (2 * M ^ 2 - 1) * t ^ 2 - 2 < 0) :
    StrictAntiOn (psi2DimOne M) s := by
  refine strictAntiOn_of_deriv_neg hs
    (fun t ht ↦ (hasDerivAt_psi2DimOne hM
      (hq3 t ht)).differentiableAt.continuousAt.continuousWithinAt)
    fun t ht ↦ ?_
  have hts := interior_subset ht
  rw [(hasDerivAt_psi2DimOne hM (hq3 t hts)).deriv]
  have ht0 : 0 < t := hs_pos t ht
  have hq1 := q1Poly_pos hM.le ht0.le
  have hq3_sq : 0 < (q3Poly M t) ^ 2 := sq_pos_of_ne_zero (hq3 t hts)
  exact mul_neg_of_pos_of_neg (by positivity) (hpoly t ht)

private lemma strictMonoOn_psi2DimOne {M : ℝ} (hM : 0 < M) {s : Set ℝ} (hs : Convex ℝ s)
    (hs0 : ∀ t ∈ s, 0 < t) (hq3 : ∀ t ∈ s, q3Poly M t ≠ 0)
    (hpoly : ∀ t ∈ interior s, 0 < (2 * M ^ 2 - 1) * t ^ 2 - 2) :
    StrictMonoOn (psi2DimOne M) s := by
  refine strictMonoOn_of_deriv_pos hs
    (fun t ht ↦ (hasDerivAt_psi2DimOne hM
      (hq3 t ht)).differentiableAt.continuousAt.continuousWithinAt)
    fun t ht ↦ ?_
  have hts := interior_subset ht
  rw [(hasDerivAt_psi2DimOne hM (hq3 t hts)).deriv]
  have hq1 := q1Poly_pos hM.le (hs0 t hts).le
  have hq3_sq : 0 < (q3Poly M t) ^ 2 := sq_pos_of_ne_zero (hq3 t hts)
  have ht0 : 0 < t := hs0 t hts
  exact mul_pos (by positivity) (hpoly t ht)

/-! ### Case 1 (`2M^2 ≤ 1`) and Case 2 (`2M^2 > 1`) sign charts -/

/-- When `0 ≤ M` and `2 * M ^ 2 ≤ 1`, `deriv (glDimOneProfile M) Λ > 0` for all `Λ > 0`. -/
theorem deriv_glDimOneProfile_pos_of_two_mul_sq_le_one {M : ℝ} (hM0 : 0 ≤ M)
    (hM1 : 2 * M ^ 2 ≤ 1) {Lam : ℝ} (hLam : 0 < Lam) :
    0 < deriv (glDimOneProfile M) Lam := by
  rw [(hasDerivAt_glDimOneProfile M Lam).deriv]
  rcases hM0.eq_or_lt with rfl | hM_pos
  · rw [add_zero, sub_zero]
    have hkom := Real.two_mul_sq_add_one_mul_erfcx_gt hLam.le
    have hdiv : 4 * Lam / Real.sqrt Real.pi = 2 * (2 / Real.sqrt Real.pi * Lam) := by ring
    linarith
  · have hq3_neg : ∀ t : ℝ, q3Poly M t < 0 := fun t ↦ by
      dsimp only [q3Poly]
      have h1 : (4 * M ^ 2 - 2) * t ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg t)
      have h2 : 0 ≤ t ^ 4 := by positivity
      linarith
    have hpsi_anti : StrictAntiOn (psi2DimOne M) (Ici (0 : ℝ)) :=
      strictAntiOn_psi2DimOne hM_pos (convex_Ici 0) (fun t ht ↦ by rwa [interior_Ici] at ht)
        (fun t _ ↦ (hq3_neg t).ne) fun t _ ↦ by
          have : (2 * M ^ 2 - 1) * t ^ 2 ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg t)
          linarith
    have hh2_neg : ∀ t > 0, h2DimOne M t < 0 := fun t ht ↦ by
      have hpsi_pos : 0 < psi2DimOne M t :=
        pos_of_strictAntiOn_tendsto_zero ht.le hpsi_anti (tendsto_psi2DimOne_atTop M)
      have hmul : h2DimOne M t = q3Poly M t * psi2DimOne M t :=
        (mul_div_cancel₀ _ (hq3_neg t).ne).symm
      rw [hmul]
      exact mul_neg_of_neg_of_pos (hq3_neg t) hpsi_pos
    have hphi2_anti : StrictAntiOn (phi2DimOne M) (Ici 0) := by
      refine strictAntiOn_of_deriv_neg (convex_Ici 0)
        (fun t ht ↦
          (hasDerivAt_phi2DimOne hM_pos ht).differentiableAt.continuousAt.continuousWithinAt)
        fun t ht ↦ ?_
      rw [interior_Ici] at ht
      rw [(hasDerivAt_phi2DimOne hM_pos (mem_Ioi.mp ht).le).deriv]
      have hq1 := q1Poly_pos hM_pos.le (mem_Ioi.mp ht).le
      exact mul_neg_of_pos_of_neg (by positivity) (hh2_neg t ht)
    have hphi2_pos : 0 < phi2DimOne M Lam :=
      pos_of_strictAntiOn_tendsto_zero hLam.le hphi2_anti (tendsto_phi2DimOne_atTop hM_pos.le)
    have hQ1_pos : 0 < q1Poly M Lam := q1Poly_pos hM_pos.le hLam.le
    change 0 < q1Poly M Lam * Real.erfcx (Lam + M) + q2Poly M Lam * Real.erfcx (Lam - M) -
      4 * Lam / Real.sqrt Real.pi
    rw [glDimOneProfile_deriv_eq_phi2 hQ1_pos.ne']
    positivity

private lemma h2DimOne_zero_neg_of_pos {M : ℝ} (hM_pos : 0 < M) : h2DimOne M 0 < 0 := by
  dsimp only [h2DimOne, q3Poly, q4Poly]
  rw [zero_sub, neg_sq]
  have h1 : (-4 * (0 : ℝ) ^ 4 + (4 * M ^ 2 - 2) * 0 ^ 2 - 2) * tailInt (-M) +
      (2 * 0 ^ 3 + 2 * M * 0 ^ 2 - 1 / M) * Real.exp (-M ^ 2) =
      -2 * tailInt (-M) - (1 / M) * Real.exp (-M ^ 2) := by ring
  rw [h1]
  have ht : 0 < tailInt (-M) := tailInt_pos (-M)
  have he : 0 < (1 / M) * Real.exp (-M ^ 2) := by positivity
  linarith

private lemma exists_sign_change_h2DimOne {M : ℝ} (hM_pos : 0 < M) (hM2 : 1 < 2 * M ^ 2) :
    ∃ sH ∈ Ioo (0 : ℝ) (Real.sqrt (2 / (2 * M ^ 2 - 1))),
      (∀ t ∈ Ioo 0 sH, h2DimOne M t < 0) ∧
        ∀ t ∈ Ioi sH, 0 < h2DimOne M t := by
  set D : ℝ := 2 * M ^ 2 - 1
  have hD_pos : 0 < D := sub_pos.mpr hM2
  set sQ5 : ℝ := Real.sqrt (2 / D)
  have hsQ5_pos : 0 < sQ5 := Real.sqrt_pos.mpr (div_pos two_pos hD_pos)
  have hsQ5_sq : sQ5 ^ 2 = 2 / D := Real.sq_sqrt (div_pos two_pos hD_pos).le
  rcases lt_or_ge (D ^ 2) 8 with hdisc_lt | hdisc_ge
  · have hq3_neg : ∀ t : ℝ, q3Poly M t < 0 := fun t ↦ by
      have hcomp : q3Poly M t = -((2 * t ^ 2 - D / 2) ^ 2 + (8 - D ^ 2) / 4) := by
        dsimp only [q3Poly, D]; ring
      rw [hcomp]; nlinarith [sq_nonneg (2 * t ^ 2 - D / 2)]
    have hpsi_anti : StrictAntiOn (psi2DimOne M) (Icc 0 sQ5) :=
      strictAntiOn_psi2DimOne hM_pos (convex_Icc 0 sQ5)
        (fun t ht ↦ by rw [interior_Icc] at ht; exact ht.1)
        (fun t _ ↦ (hq3_neg t).ne) fun t ht ↦ by
          rw [interior_Icc] at ht
          have ht_sq : t ^ 2 < 2 / D := hsQ5_sq ▸ pow_lt_pow_left₀ ht.2 ht.1.le two_ne_zero
          have := (lt_div_iff₀ hD_pos).mp ht_sq
          linarith [mul_comm D (t ^ 2)]
    have hpsi_mono : StrictMonoOn (psi2DimOne M) (Ici sQ5) :=
      strictMonoOn_psi2DimOne hM_pos (convex_Ici sQ5) (fun _ ht ↦ hsQ5_pos.trans_le ht)
        (fun t _ ↦ (hq3_neg t).ne) fun t ht ↦ by
          rw [interior_Ici] at ht
          have ht_sq : 2 / D < t ^ 2 := hsQ5_sq ▸ pow_lt_pow_left₀ ht hsQ5_pos.le two_ne_zero
          have := (div_lt_iff₀ hD_pos).mp ht_sq
          linarith [mul_comm (t ^ 2) D]
    have hpsi_neg : ∀ t ≥ sQ5, psi2DimOne M t < 0 := fun t ht ↦
      neg_of_strictMonoOn_tendsto_zero ht hpsi_mono (tendsto_psi2DimOne_atTop M)
    have hpsi0_pos : 0 < psi2DimOne M 0 :=
      div_pos_of_neg_of_neg (h2DimOne_zero_neg_of_pos hM_pos) (hq3_neg 0)
    have hpsi_cont : Continuous (psi2DimOne M) := Differentiable.continuous fun t ↦
      (hasDerivAt_psi2DimOne hM_pos (hq3_neg t).ne).differentiableAt
    obtain ⟨sH, ⟨hsH0, hsH1⟩, hsH_eq⟩ := intermediate_value_Icc' hsQ5_pos.le hpsi_cont.continuousOn
      ⟨(hpsi_neg sQ5 le_rfl).le, hpsi0_pos.le⟩
    have hsH_pos : 0 < sH := hsH0.lt_of_ne fun h ↦ by subst h; linarith
    have hsH_lt : sH < sQ5 := hsH1.lt_of_ne fun h ↦ by
      have hneg := hpsi_neg sQ5 le_rfl
      linarith [h ▸ hsH_eq]
    refine ⟨sH, ⟨hsH_pos, hsH_lt⟩, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hpsi_pos : 0 < psi2DimOne M t :=
        hsH_eq ▸ hpsi_anti ⟨ht.1.le, ht.2.le.trans hsH_lt.le⟩ ⟨hsH_pos.le, hsH_lt.le⟩ ht.2
      have hmul : h2DimOne M t = q3Poly M t * psi2DimOne M t :=
        (mul_div_cancel₀ _ (hq3_neg t).ne).symm
      rw [hmul]
      exact mul_neg_of_neg_of_pos (hq3_neg t) hpsi_pos
    · have hpsi_lt : psi2DimOne M t < 0 := by
        rcases le_or_gt t sQ5 with hle | hgt
        · exact hsH_eq ▸ hpsi_anti ⟨hsH_pos.le, hsH_lt.le⟩ ⟨(hsH_pos.trans ht).le, hle⟩ ht
        · exact hpsi_neg t hgt.le
      have hmul : h2DimOne M t = q3Poly M t * psi2DimOne M t :=
        (mul_div_cancel₀ _ (hq3_neg t).ne).symm
      rw [hmul]
      exact mul_pos_of_neg_of_neg (hq3_neg t) hpsi_lt
  · set S : ℝ := Real.sqrt (D ^ 2 - 8)
    have hS_nonneg : 0 ≤ S := Real.sqrt_nonneg _
    have hS_sq : S ^ 2 = D ^ 2 - 8 := Real.sq_sqrt (sub_nonneg.mpr hdisc_ge)
    have hS_lt_D : S < D := by nlinarith [show S ^ 2 < D ^ 2 by rw [hS_sq]; linarith]
    set u1 : ℝ := (D - S) / 4
    set u2 : ℝ := (D + S) / 4
    have hu1_pos : 0 < u1 := by dsimp only [u1]; linarith
    have hu2_pos : 0 < u2 := by dsimp only [u2]; linarith
    have hu1_le_u2 : u1 ≤ u2 := by dsimp only [u1, u2]; linarith
    have hu1_mul_u2 : u1 * u2 = 1 / 2 := by
      calc (D - S) / 4 * ((D + S) / 4) = (D ^ 2 - S ^ 2) / 16 := by ring
        _ = 1 / 2 := by rw [hS_sq]; ring
    have hq3_factor : ∀ t : ℝ, q3Poly M t = -4 * (t ^ 2 - u1) * (t ^ 2 - u2) := fun t ↦ by
      have hu_sum : u1 + u2 = D / 2 := by dsimp only [u1, u2]; ring
      calc q3Poly M t = -4 * (t ^ 4 - (D / 2) * t ^ 2 + (1 / 2 : ℝ)) := by
            dsimp only [q3Poly, D]; ring
        _ = -4 * (t ^ 4 - (u1 + u2) * t ^ 2 + u1 * u2) := by rw [hu_sum, hu1_mul_u2]
        _ = -4 * (t ^ 2 - u1) * (t ^ 2 - u2) := by ring
    set r1 : ℝ := Real.sqrt u1
    set r2 : ℝ := Real.sqrt u2
    have hr1_pos : 0 < r1 := Real.sqrt_pos.mpr hu1_pos
    have hr2_pos : 0 < r2 := Real.sqrt_pos.mpr hu2_pos
    have hr1_sq : r1 ^ 2 = u1 := Real.sq_sqrt hu1_pos.le
    have hr2_sq : r2 ^ 2 = u2 := Real.sq_sqrt hu2_pos.le
    have hr1_le_r2 : r1 ≤ r2 := Real.sqrt_le_sqrt hu1_le_u2
    have hq3_at_sQ5 : 0 ≤ q3Poly M sQ5 := by
      have hval : q3Poly M sQ5 = (2 * D ^ 2 - 16) / D ^ 2 := by
        dsimp only [q3Poly]
        have hD_def : 4 * M ^ 2 - 2 = 2 * D := by dsimp only [D]; ring
        rw [hD_def, show sQ5 ^ 4 = (sQ5 ^ 2) ^ 2 by ring, hsQ5_sq]
        field_simp [hD_pos.ne']; ring
      rw [hval]; exact div_nonneg (by linarith) (sq_nonneg D)
    have hr1_le_sQ5 : r1 ≤ sQ5 := by
      by_contra h_not; push Not at h_not
      have h1 : 2 / D < u1 := hsQ5_sq ▸ hr1_sq ▸ pow_lt_pow_left₀ h_not hsQ5_pos.le two_ne_zero
      have hneg : q3Poly M sQ5 < 0 := by
        rw [hq3_factor sQ5, hsQ5_sq]
        nlinarith [mul_pos_of_neg_of_neg (sub_neg.mpr h1) (sub_neg.mpr (h1.trans_le hu1_le_u2))]
      linarith
    have hsQ5_le_r2 : sQ5 ≤ r2 := by
      by_contra h_not; push Not at h_not
      have h2 : u2 < 2 / D := hr2_sq ▸ hsQ5_sq ▸ pow_lt_pow_left₀ h_not hr2_pos.le two_ne_zero
      have hneg : q3Poly M sQ5 < 0 := by
        rw [hq3_factor sQ5, hsQ5_sq]
        nlinarith [mul_pos (sub_pos.mpr (hu1_le_u2.trans_lt h2)) (sub_pos.mpr h2)]
      linarith
    have hu1_gt_inv : 1 / (2 * M ^ 2) < u1 := by
      by_contra h_not; push Not at h_not
      have h_inv_lt : 1 / (2 * M ^ 2) < 2 / D := by
        rw [div_lt_div_iff₀ (by positivity) hD_pos]; dsimp only [D]; nlinarith
      have h_inv_u2 : 1 / (2 * M ^ 2) < u2 :=
        h_inv_lt.trans_le (hsQ5_sq ▸ hr2_sq ▸ pow_le_pow_left₀ hsQ5_pos.le hsQ5_le_r2 2)
      have hge0 : 0 ≤ -4 * (1 / (2 * M ^ 2) - u1) * (1 / (2 * M ^ 2) - u2) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_neg.mpr h_inv_u2).le
      have halg : -4 * (1 / (2 * M ^ 2) - u1) * (1 / (2 * M ^ 2) - u2) =
          -(M ^ 2 + 1) / M ^ 4 := by
        have hu_sum : u1 + u2 = D / 2 := by dsimp only [u1, u2]; ring
        calc -4 * (1 / (2 * M ^ 2) - u1) * (1 / (2 * M ^ 2) - u2)
            = -4 * ((1 / (2 * M ^ 2)) ^ 2 - (u1 + u2) * (1 / (2 * M ^ 2)) + u1 * u2) := by ring
          _ = -(M ^ 2 + 1) / M ^ 4 := by
              rw [hu_sum, hu1_mul_u2]; dsimp only [D]; field_simp [hM_pos.ne']; ring
      have hneg : -(M ^ 2 + 1) / M ^ 4 < 0 := div_neg_of_neg_of_pos (by nlinarith) (by positivity)
      linarith
    have hq4_pos : ∀ t ≥ r1, 0 < q4Poly M t := fun t ht ↦ by
      have ht_pos : 0 < t := hr1_pos.trans_le ht
      have ht_sq : 1 / (2 * M ^ 2) < t ^ 2 :=
        hu1_gt_inv.trans_le (hr1_sq ▸ pow_le_pow_left₀ hr1_pos.le ht 2)
      have hmul := mul_lt_mul_of_pos_left ht_sq (by positivity : 0 < 2 * M)
      have hsimp : 2 * M * (1 / (2 * M ^ 2)) = 1 / M := by field_simp [hM_pos.ne']
      rw [hsimp] at hmul
      dsimp only [q4Poly]
      have ht3 : 0 < 2 * t ^ 3 := by positivity
      linarith
    have hq3_neg_left : ∀ t ∈ Ico 0 r1, q3Poly M t < 0 := fun t ⟨ht0, htr1⟩ ↦ by
      rw [hq3_factor t]
      have h1 : t ^ 2 < u1 := hr1_sq ▸ pow_lt_pow_left₀ htr1 ht0 two_ne_zero
      nlinarith [mul_pos_of_neg_of_neg (sub_neg.mpr h1) (sub_neg.mpr (h1.trans_le hu1_le_u2))]
    have hh2_pos_mid : ∀ t ∈ Icc r1 r2, 0 < h2DimOne M t := fun t ⟨ht1, ht2⟩ ↦ by
      have hq3_nn : 0 ≤ q3Poly M t := by
        rw [hq3_factor t]
        nlinarith [mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr (hr1_sq ▸ pow_le_pow_left₀ hr1_pos.le ht1 2))
          (sub_nonpos.mpr (hr2_sq ▸ pow_le_pow_left₀ (hr1_pos.le.trans ht1) ht2 2))]
      dsimp only [h2DimOne]
      have h1 : 0 ≤ q3Poly M t * tailInt (t - M) := mul_nonneg hq3_nn (tailInt_pos _).le
      have h2 : 0 < q4Poly M t * Real.exp (-(t - M) ^ 2) := mul_pos (hq4_pos t ht1) (Real.exp_pos _)
      linarith
    have hq3_neg_right : ∀ t ∈ Ioi r2, q3Poly M t < 0 := fun t ht ↦ by
      rw [hq3_factor t]
      have h2 : u2 < t ^ 2 := hr2_sq ▸ pow_lt_pow_left₀ ht hr2_pos.le two_ne_zero
      nlinarith [mul_pos (sub_pos.mpr (hu1_le_u2.trans_lt h2)) (sub_pos.mpr h2)]
    have hpsi_mono_right : StrictMonoOn (psi2DimOne M) (Ioi r2) :=
      strictMonoOn_psi2DimOne hM_pos (convex_Ioi r2) (fun _ ht ↦ hr2_pos.trans ht)
        (fun t ht ↦ (hq3_neg_right t ht).ne) fun t ht ↦ by
          rw [interior_Ioi] at ht
          have ht_sq : 2 / D < t ^ 2 := hsQ5_sq ▸
            pow_lt_pow_left₀ (hsQ5_le_r2.trans_lt ht) hsQ5_pos.le two_ne_zero
          have := (div_lt_iff₀ hD_pos).mp ht_sq; linarith [mul_comm (t ^ 2) D]
    have hh2_pos_right : ∀ t > r2, 0 < h2DimOne M t := fun t ht ↦ by
      have hpsi_neg := neg_of_strictMonoOn_tendsto_zero le_rfl
        (hpsi_mono_right.mono (Ici_subset_Ioi.mpr ht)) (tendsto_psi2DimOne_atTop M)
      have hmul : h2DimOne M t = q3Poly M t * psi2DimOne M t :=
        (mul_div_cancel₀ _ (hq3_neg_right t ht).ne).symm
      rw [hmul]
      exact mul_pos_of_neg_of_neg (hq3_neg_right t ht) hpsi_neg
    have hh2_cont : Continuous (h2DimOne M) := by
      have ht_cont : Continuous (fun t : ℝ ↦ tailInt (t - M)) := Differentiable.continuous fun t ↦
        ((hasDerivAt_tailInt (t - M)).comp (h := fun x : ℝ ↦ x - M) t
          ((hasDerivAt_id t).sub (hasDerivAt_const t M))).differentiableAt
      have hq3_cont : Continuous (q3Poly M) := by
        change Continuous fun t : ℝ ↦ -4 * t ^ 4 + (4 * M ^ 2 - 2) * t ^ 2 - 2; fun_prop
      have hq4_cont : Continuous (q4Poly M) := by
        change Continuous fun t : ℝ ↦ 2 * t ^ 3 + 2 * M * t ^ 2 - 1 / M; fun_prop
      exact (hq3_cont.mul ht_cont).add (hq4_cont.mul (by fun_prop))
    obtain ⟨sH, ⟨hsH0, hsHr1⟩, hsH_eq⟩ := intermediate_value_Icc hr1_pos.le hh2_cont.continuousOn
      ⟨(h2DimOne_zero_neg_of_pos hM_pos).le, (hh2_pos_mid r1 ⟨le_rfl, hr1_le_r2⟩).le⟩
    have hsH_pos : 0 < sH := hsH0.lt_of_ne fun h ↦ by
      subst h; linarith [h2DimOne_zero_neg_of_pos hM_pos]
    have hsH_lt_r1 : sH < r1 := hsHr1.lt_of_ne fun h ↦ by
      have hpos := hh2_pos_mid r1 ⟨le_rfl, hr1_le_r2⟩
      linarith [h ▸ hsH_eq]
    have hpsi_anti_left : StrictAntiOn (psi2DimOne M) (Ico 0 r1) :=
      strictAntiOn_psi2DimOne hM_pos (convex_Ico 0 r1)
        (fun t ht ↦ by rw [interior_Ico] at ht; exact ht.1)
        (fun t ht ↦ (hq3_neg_left t ht).ne) fun t ht ↦ by
          rw [interior_Ico] at ht
          have ht_sq : t ^ 2 < 2 / D :=
            hsQ5_sq ▸ pow_lt_pow_left₀ (ht.2.trans_le hr1_le_sQ5) ht.1.le two_ne_zero
          have := (lt_div_iff₀ hD_pos).mp ht_sq; linarith [mul_comm D (t ^ 2)]
    have hpsi_sH : psi2DimOne M sH = 0 := by dsimp only [psi2DimOne]; rw [hsH_eq, zero_div]
    refine ⟨sH, ⟨hsH_pos, hsH_lt_r1.trans_le hr1_le_sQ5⟩, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have ht_r1 : t < r1 := ht.2.trans hsH_lt_r1
      have hpsi_pos : 0 < psi2DimOne M t :=
        hpsi_sH ▸ hpsi_anti_left ⟨ht.1.le, ht_r1⟩ ⟨hsH_pos.le, hsH_lt_r1⟩ ht.2
      have hmul : h2DimOne M t = q3Poly M t * psi2DimOne M t :=
        (mul_div_cancel₀ _ (hq3_neg_left t ⟨ht.1.le, ht_r1⟩).ne).symm
      rw [hmul]
      exact mul_neg_of_neg_of_pos (hq3_neg_left t ⟨ht.1.le, ht_r1⟩) hpsi_pos
    · rcases lt_or_ge t r1 with htr1 | htr1
      · have hpsi_neg : psi2DimOne M t < 0 :=
          hpsi_sH ▸ hpsi_anti_left ⟨hsH_pos.le, hsH_lt_r1⟩ ⟨(hsH_pos.trans ht).le, htr1⟩ ht
        have hmul : h2DimOne M t = q3Poly M t * psi2DimOne M t :=
          (mul_div_cancel₀ _ (hq3_neg_left t ⟨(hsH_pos.trans ht).le, htr1⟩).ne).symm
        rw [hmul]
        exact mul_pos_of_neg_of_neg (hq3_neg_left t ⟨(hsH_pos.trans ht).le, htr1⟩) hpsi_neg
      · rcases le_or_gt t r2 with htr2 | htr2
        · exact hh2_pos_mid t ⟨htr1, htr2⟩
        · exact hh2_pos_right t htr2

/-- When `0 ≤ M` and `1 < 2 * M ^ 2`, `glDimOneProfile M` is strictly unimodal on `(0, ∞)` with a
unique critical point `Λ^* ∈ (0, √(2 / (2 * M ^ 2 - 1)))`. -/
theorem exists_unimodal_glDimOneProfile {M : ℝ} (hM2 : 1 < 2 * M ^ 2) (hM0 : 0 ≤ M) :
    ∃ LamStar ∈ Ioo (0 : ℝ) (Real.sqrt (2 / (2 * M ^ 2 - 1))),
      (∀ Lam ∈ Ioo 0 LamStar, 0 < deriv (glDimOneProfile M) Lam) ∧
        deriv (glDimOneProfile M) LamStar = 0 ∧
        ∀ Lam ∈ Ioi LamStar, deriv (glDimOneProfile M) Lam < 0 := by
  have hM_pos : 0 < M := by
    rcases hM0.eq_or_lt with rfl | hpos
    · norm_num at hM2
    · exact hpos
  obtain ⟨sH, ⟨hsH_pos, hsH_lt⟩, hh2_neg, hh2_pos⟩ := exists_sign_change_h2DimOne hM_pos hM2
  have hphi_cont : ContinuousOn (phi2DimOne M) (Ici 0) := fun t ht ↦
    (hasDerivAt_phi2DimOne hM_pos ht).differentiableAt.continuousAt.continuousWithinAt
  have hphi_anti : StrictAntiOn (phi2DimOne M) (Icc 0 sH) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 sH) (hphi_cont.mono Icc_subset_Ici_self)
      fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hasDerivAt_phi2DimOne hM_pos ht.1.le).deriv]
    have hq1 := q1Poly_pos hM_pos.le ht.1.le
    exact mul_neg_of_pos_of_neg (by positivity) (hh2_neg t ht)
  have hphi_mono : StrictMonoOn (phi2DimOne M) (Ici sH) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici sH)
      (hphi_cont.mono (Ici_subset_Ici.mpr hsH_pos.le)) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have ht0 : 0 < t := hsH_pos.trans ht
    rw [(hasDerivAt_phi2DimOne hM_pos ht0.le).deriv]
    have hq1 := q1Poly_pos hM_pos.le ht0.le
    exact mul_pos (by positivity) (hh2_pos t ht)
  have hphi_neg_right : ∀ t ≥ sH, phi2DimOne M t < 0 := fun t ht ↦
    neg_of_strictMonoOn_tendsto_zero ht hphi_mono (tendsto_phi2DimOne_atTop hM_pos.le)
  have hphi0_pos : 0 < phi2DimOne M 0 := by
    dsimp only [phi2DimOne, q1Poly, q2Poly]
    have hsimp : tailInt (0 + M) +
        (2 * (0 : ℝ) ^ 2 - 2 * M * 0 + 1) / (2 * 0 ^ 2 + 2 * M * 0 + 1) *
          Real.exp (-4 * M * 0) * tailInt (0 - M) -
        2 * 0 / (2 * 0 ^ 2 + 2 * M * 0 + 1) * Real.exp (-(0 + M) ^ 2) =
        tailInt M + tailInt (-M) := by simp
    rw [hsimp]
    exact add_pos (tailInt_pos M) (tailInt_pos (-M))
  obtain ⟨LamStar, ⟨hL0, hLsH⟩, hL_eq⟩ := intermediate_value_Icc' hsH_pos.le
    (hphi_cont.mono Icc_subset_Ici_self) ⟨(hphi_neg_right sH le_rfl).le, hphi0_pos.le⟩
  have hL_pos : 0 < LamStar := hL0.lt_of_ne fun h ↦ by subst h; linarith
  have hL_lt_sH : LamStar < sH := hLsH.lt_of_ne fun h ↦ by
    have hneg := hphi_neg_right sH le_rfl
    linarith [h ▸ hL_eq]
  have hderiv_sign : ∀ Lam ≥ 0,
      deriv (glDimOneProfile M) Lam =
        (2 / Real.sqrt Real.pi) * Real.exp ((Lam + M) ^ 2) * q1Poly M Lam * phi2DimOne M Lam :=
    fun Lam hLam ↦ by
      rw [(hasDerivAt_glDimOneProfile M Lam).deriv]
      exact glDimOneProfile_deriv_eq_phi2 (q1Poly_pos hM_pos.le hLam).ne'
  refine ⟨LamStar, ⟨hL_pos, hL_lt_sH.trans hsH_lt⟩, fun Lam hLam ↦ ?_, ?_, fun Lam hLam ↦ ?_⟩
  · rw [hderiv_sign Lam hLam.1.le]
    have hphi_pos : 0 < phi2DimOne M Lam :=
      hL_eq ▸ hphi_anti ⟨hLam.1.le, hLam.2.le.trans hL_lt_sH.le⟩ ⟨hL_pos.le, hL_lt_sH.le⟩ hLam.2
    have hq1 := q1Poly_pos hM_pos.le hLam.1.le
    positivity
  · rw [hderiv_sign LamStar hL_pos.le, hL_eq, mul_zero]
  · have hLam_pos : 0 < Lam := hL_pos.trans hLam
    rw [hderiv_sign Lam hLam_pos.le]
    have hphi_neg : phi2DimOne M Lam < 0 := by
      rcases le_or_gt Lam sH with hle | hgt
      · exact hL_eq ▸ hphi_anti ⟨hL_pos.le, hL_lt_sH.le⟩ ⟨hLam_pos.le, hle⟩ hLam
      · exact hphi_neg_right Lam hgt.le
    have hq1 := q1Poly_pos hM_pos.le hLam_pos.le
    exact mul_neg_of_pos_of_neg (by positivity) hphi_neg

end Papers.arxiv_2501_11280

end
