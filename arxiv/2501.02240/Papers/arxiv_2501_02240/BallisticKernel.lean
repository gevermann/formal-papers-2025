module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhe Xue, Weiran Sun, Zhennan Zhou, Min
   Tang, "Crossover from ballistic transport to normal diffusion: a kinetic view",
   arXiv:2501.02240 (v1), https://arxiv.org/abs/2501.02240. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02240.Defs
public import TauCeti.Analysis.Complex.Sqrt
public import TauCeti.Probability.Distributions.Levy.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import TauCeti.Probability.Distributions.Levy.Transforms

/-!
# Self-Similar Ballistic Kernel and Lévy-1/2 Complex Laplace Transform

Defines the self-similar Laplace–Fourier ballistic kernel `ballisticH` from `\eqref{Hrho}`,
proves its origin value, reality, denominator positivity, real-radical identity, and scaling
identity `2 s⁻¹ H(s⁻¹ ξ)`, and establishes the complex Laplace transform and differentiated first
moment of `TauCeti.Probability.levyMeasure 0 (1 / 2)` on `{z : ℂ | 0 < z.re}`.

## Main declarations

- `Papers.«arxiv-2501.02240».ballisticH`, `Papers.«arxiv-2501.02240».ballisticH_zero`,
  `Papers.«arxiv-2501.02240».ballisticH_im_eq_zero`,
  `Papers.«arxiv-2501.02240».ballisticH_denom_re_pos`: kernel definition and basic properties.
- `Papers.«arxiv-2501.02240».ballisticH_eq_paper_formula`,
  `Papers.«arxiv-2501.02240».two_div_s_mul_ballisticH_eq`: real-radical formula and scaling
  identity `\eqref{Hrho}` / `\eqref{transportasy}`.
- `Papers.«arxiv-2501.02240».integral_cexp_neg_mul_levyMeasure`,
  `Papers.«arxiv-2501.02240».integral_mul_cexp_neg_mul_levyMeasure`,
  `Papers.«arxiv-2501.02240».integrable_mul_cexp_neg_mul_levyMeasure`: complex Laplace transform
  and moment of `levyMeasure 0 (1 / 2)`.

## Source correspondence

In `main.tex` (`\S4.2`): `\eqref{laplacefourierF}`, `\eqref{Hrho}`,
`\eqref{transportasy}`.
-/

public section

namespace Papers.arxiv_2501_02240

open MeasureTheory ProbabilityTheory Complex Real Filter Topology Set
open scoped RealInnerProductSpace InnerProductSpace

noncomputable section

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Self-similar ballistic kernel `ballisticH` -/

/-- Self-similar Laplace–Fourier ballistic kernel
`H(\eta) = \frac{1}{2} (\int_{\mathbb{V}} (1 + i \langle \eta, v \rangle)^{-1/2} \, dv) /
(\int_{\mathbb{V}} (1 + i \langle \eta, v \rangle)^{1/2} \, dv)` from `\eqref{Hrho}`. -/
def ballisticH (d : ℕ) (eta : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (1 / 2 : ℂ) *
    (∫ v : VelocitySpace d,
      (Complex.sqrt (1 + Complex.I * ⟪eta, (v : EuclideanSpace ℝ (Fin d))⟫))⁻¹
        ∂velocityMeasure d) /
    (∫ v : VelocitySpace d,
      Complex.sqrt (1 + Complex.I * ⟪eta, (v : EuclideanSpace ℝ (Fin d))⟫)
        ∂velocityMeasure d)

/-- Unfolding lemma for `ballisticH`. -/
lemma ballisticH_def (d : ℕ) (eta : EuclideanSpace ℝ (Fin d)) :
    ballisticH d eta =
      (1 / 2 : ℂ) *
        (∫ v : VelocitySpace d,
          (Complex.sqrt (1 + Complex.I * ⟪eta, (v : EuclideanSpace ℝ (Fin d))⟫))⁻¹
            ∂velocityMeasure d) /
        (∫ v : VelocitySpace d,
          Complex.sqrt (1 + Complex.I * ⟪eta, (v : EuclideanSpace ℝ (Fin d))⟫)
            ∂velocityMeasure d) := by rfl

lemma sqrt_one_add_I_re_pos (r : ℝ) : 0 < (Complex.sqrt (1 + Complex.I * r)).re :=
  (Complex.sqrt_re_pos_iff _).mpr (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp)))

lemma sqrt_one_add_I_ne_zero (r : ℝ) : Complex.sqrt (1 + Complex.I * r) ≠ 0 := fun h ↦ by
  have hp := sqrt_one_add_I_re_pos r; rw [h, Complex.zero_re] at hp; linarith

private lemma sqrt_eq_of_sq_eq {a b : ℂ} (hsq : a ^ 2 = b ^ 2) (ha : 0 ≤ a.re) (hb : 0 < b.re) :
    a = b := by
  rcases mul_eq_zero.mp (show (a - b) * (a + b) = 0 by linear_combination hsq) with h | h
  · exact sub_eq_zero.mp h
  · have h0 := congrArg Complex.re h; simp only [Complex.add_re, Complex.zero_re] at h0; linarith

lemma sqrt_conj_of_re_pos' {w : ℂ} (hw : 0 < w.re) :
    Complex.sqrt (starRingEnd ℂ w) = starRingEnd ℂ (Complex.sqrt w) :=
  sqrt_eq_of_sq_eq (by rw [Complex.sq_sqrt, ← map_pow, Complex.sq_sqrt]) (Complex.sqrt_re_nonneg _)
    ((Complex.sqrt_re_pos_iff w).mpr (Complex.mem_slitPlane_iff.mpr (Or.inl hw)))

lemma sqrt_mul_of_pos {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : 0 < w.re) :
    Complex.sqrt ((a : ℂ) * w) = (Real.sqrt a : ℂ) * Complex.sqrt w :=
  sqrt_eq_of_sq_eq
    (by rw [Complex.sq_sqrt, mul_pow, Complex.sq_sqrt, ← Complex.ofReal_pow, Real.sq_sqrt ha.le])
    (Complex.sqrt_re_nonneg _) (by
      rw [Complex.re_ofReal_mul]; exact mul_pos (Real.sqrt_pos.mpr ha)
        ((Complex.sqrt_re_pos_iff w).mpr (Complex.mem_slitPlane_iff.mpr (Or.inl hw))))

lemma cont_sqrt_inner {d : ℕ} (eta : EuclideanSpace ℝ (Fin d)) :
    Continuous fun v : VelocitySpace d ↦
      Complex.sqrt (1 + Complex.I * ⟪eta, (v : EuclideanSpace ℝ (Fin d))⟫) :=
  continuous_iff_continuousAt.mpr fun _ ↦ (Complex.continuousAt_sqrt (Or.inl (by simp))).comp
    (by fun_prop : Continuous fun v : VelocitySpace d ↦
      (1 : ℂ) + Complex.I * ⟪eta, (v : Vec d)⟫).continuousAt

lemma cont_inv_sqrt_inner {d : ℕ} (eta : EuclideanSpace ℝ (Fin d)) :
    Continuous fun v : VelocitySpace d ↦
      (Complex.sqrt (1 + Complex.I * ⟪eta, (v : EuclideanSpace ℝ (Fin d))⟫))⁻¹ :=
  (cont_sqrt_inner eta).inv₀ fun _ ↦ sqrt_one_add_I_ne_zero _

lemma integrable_vel {d : ℕ} [NeZero d] {f : VelocitySpace d → ℂ} (hf : Continuous f) :
    Integrable f (velocityMeasure d) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma integral_re_vel {d : ℕ} [NeZero d] {f : VelocitySpace d → ℂ} (hf : Continuous f) :
    (∫ v : VelocitySpace d, f v ∂velocityMeasure d).re =
      ∫ v : VelocitySpace d, (f v).re ∂velocityMeasure d := by
  simpa using (Complex.reCLM.integral_comp_comm (integrable_vel hf)).symm

/-- Canonical base unit velocity `e_0 \in S^{d-1} \subset \mathbb{R}^d` (`d \ge 1`). -/
def baseVel (d : ℕ) [NeZero d] : VelocitySpace d :=
  ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ 1, by simp⟩

lemma baseVel_coe (d : ℕ) [NeZero d] :
    ((baseVel d : VelocitySpace d) : EuclideanSpace ℝ (Fin d)) =
      EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ 1 := by
  rfl

lemma add_I_mul_ne_zero {s : ℝ} (hs : 0 < s) (r : ℝ) :
    (s : ℂ) + Complex.I * (r : ℂ) ≠ 0 := fun h0 ↦ by
  have hre := congrArg Complex.re h0; simp at hre; linarith

lemma norm_inv_add_I_mul_le {s : ℝ} (hs : 0 < s) (r : ℝ) :
    ‖((s : ℂ) + Complex.I * (r : ℂ))⁻¹‖ ≤ s⁻¹ := by
  rw [norm_inv]
  exact inv_anti₀ hs ((show s = ((s : ℂ) + Complex.I * r).re by simp).trans_le
    (Complex.re_le_norm _))

lemma cont_inv_add_inner {d : ℕ} {s : ℝ} (hs : 0 < s) (xi : EuclideanSpace ℝ (Fin d)) :
    Continuous fun y : EuclideanSpace ℝ (Fin d) ↦ ((s : ℂ) + Complex.I * ⟪xi, y⟫)⁻¹ :=
  Continuous.inv₀ (by fun_prop) fun _ ↦ add_I_mul_ne_zero hs _

/-- Value of `ballisticH` at the origin: `H(0) = 1 / 2`. -/
@[simp]
lemma ballisticH_zero (d : ℕ) [NeZero d] : ballisticH d 0 = 1 / 2 := by
  rw [ballisticH_def]; simp [integral_const]

/-- Strict positivity of the real part of the denominator of `ballisticH`. -/
lemma ballisticH_denom_re_pos {d : ℕ} [NeZero d] (eta : EuclideanSpace ℝ (Fin d)) :
    0 < (∫ v : VelocitySpace d,
      Complex.sqrt (1 + Complex.I * ⟪eta, (v : EuclideanSpace ℝ (Fin d))⟫)
        ∂velocityMeasure d).re := by
  have hc := cont_sqrt_inner eta; rw [integral_re_vel hc]
  obtain ⟨v₀, -, hv₀⟩ := isCompact_univ.exists_isMinOn ⟨baseVel d, Set.mem_univ _⟩
    (Complex.continuous_re.comp hc).continuousOn
  have hle := integral_mono (integrable_const _) (integrable_vel hc).re fun v ↦ hv₀ (Set.mem_univ v)
  rw [integral_const, probReal_univ, one_smul] at hle; exact (sqrt_one_add_I_re_pos _).trans_le hle

private lemma integral_im_eq_zero_of_antipodal_conj {d : ℕ} (Φ : VelocitySpace d → ℂ)
    (hconj : ∀ v : VelocitySpace d, Φ (-v) = starRingEnd ℂ (Φ v)) :
    (∫ v : VelocitySpace d, Φ v ∂velocityMeasure d).im = 0 :=
  Complex.conj_eq_iff_im.mp <| (show ∫ v : VelocitySpace d, Φ (-v) ∂velocityMeasure d =
    starRingEnd ℂ (∫ v : VelocitySpace d, Φ v ∂velocityMeasure d) by
    simp_rw [hconj]; exact integral_conj).symm.trans (integral_neg_velocityMeasure Φ)

private lemma sqrt_inner_neg_conj {d : ℕ} (eta : Vec d) (v : VelocitySpace d) :
    Complex.sqrt (1 + Complex.I * ⟪eta, ((-v : VelocitySpace d) : Vec d)⟫) =
      starRingEnd ℂ (Complex.sqrt (1 + Complex.I * ⟪eta, (v : Vec d)⟫)) := by
  rw [show (1 : ℂ) + Complex.I * ⟪eta, ((-v : VelocitySpace d) : Vec d)⟫ =
    starRingEnd ℂ ((1 : ℂ) + Complex.I * ⟪eta, (v : Vec d)⟫) by simp [inner_neg_right],
    sqrt_conj_of_re_pos' (by simp)]

/-- Reality of `ballisticH d eta` via antipodal symmetry `v ↦ -v` on `VelocitySpace d`. -/
lemma ballisticH_im_eq_zero (d : ℕ) (eta : EuclideanSpace ℝ (Fin d)) :
    (ballisticH d eta).im = 0 := by
  have hn := integral_im_eq_zero_of_antipodal_conj
    (fun v : VelocitySpace d ↦ (Complex.sqrt (1 + Complex.I * ⟪eta, (v : Vec d)⟫))⁻¹)
    fun v ↦ by rw [sqrt_inner_neg_conj eta v, map_inv₀]
  have hd := integral_im_eq_zero_of_antipodal_conj
    (fun v : VelocitySpace d ↦ Complex.sqrt (1 + Complex.I * ⟪eta, (v : Vec d)⟫))
    (sqrt_inner_neg_conj eta)
  rw [ballisticH_def, Complex.div_im]; simp [hn, hd]

lemma sqrt_one_add_I_re_eq (r : ℝ) :
    (Complex.sqrt (1 + Complex.I * r)).re = Real.sqrt ((1 + Real.sqrt (1 + r ^ 2)) / 2) := by
  rw [Complex.sqrt, Complex.cpow_inv_two_re,
    show ‖(1 : ℂ) + Complex.I * r‖ = Real.sqrt (1 + r ^ 2) by
      rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]]; simp [add_comm]

lemma normSq_sqrt_one_add_I (r : ℝ) :
    Complex.normSq (Complex.sqrt (1 + Complex.I * r)) = Real.sqrt (1 + r ^ 2) := by
  have h := congrArg Complex.normSq (Complex.sq_sqrt ((1 : ℂ) + Complex.I * r))
  rw [map_pow, show Complex.normSq ((1 : ℂ) + Complex.I * r) = 1 + r ^ 2 by
    rw [Complex.normSq_apply]; simp [sq], ← Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + r ^ 2)] at h
  nlinarith [Complex.normSq_nonneg (Complex.sqrt (1 + Complex.I * r)), Real.sqrt_nonneg (1 + r ^ 2)]

private lemma inv_sqrt_one_add_I_re_eq (r : ℝ) :
    ((Complex.sqrt (1 + Complex.I * r))⁻¹).re =
      Real.sqrt 2 * (1 + Real.sqrt (1 + r ^ 2)) ^ (3 / 2 : ℝ) /
        ((1 + Real.sqrt (1 + r ^ 2)) ^ 2 + r ^ 2) := by
  set u := 1 + Real.sqrt (1 + r ^ 2)
  have h1 : (1 : ℝ) ≤ Real.sqrt (1 + r ^ 2) := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg r])
  have hup : 0 < u := by linarith
  have hu1 : 0 < u - 1 := by linarith
  have hr2 : r ^ 2 = u ^ 2 - 2 * u := by
    have : (u - 1) ^ 2 = 1 + r ^ 2 := by
      rw [show u - 1 = Real.sqrt (1 + r ^ 2) by dsimp [u]; ring, Real.sq_sqrt (by positivity)]
    linarith
  rw [Complex.inv_def, Complex.re_mul_ofReal, Complex.conj_re, sqrt_one_add_I_re_eq,
    normSq_sqrt_one_add_I, show Real.sqrt (1 + r ^ 2) = u - 1 by dsimp [u]; ring,
    show 1 + (u - 1) = u by ring, ← div_eq_mul_inv, show u ^ 2 + r ^ 2 = 2 * u * (u - 1) by
      linarith, Real.sqrt_div hup.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hup,
    Real.rpow_one, ← Real.sqrt_eq_rpow]
  field_simp [hup.ne', hu1.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
  rw [Real.sq_sqrt (by norm_num)]

/-- Exact real-radical representation `\eqref{Hrho}` of `ballisticH d eta`. -/
theorem ballisticH_eq_paper_formula {d : ℕ} [NeZero d] (eta : EuclideanSpace ℝ (Fin d)) :
    ballisticH d eta =
      (((∫ v : VelocitySpace d,
          (1 + Real.sqrt (1 + ⟪eta, (v : EuclideanSpace ℝ (Fin d))⟫ ^ 2)) ^ (3 / 2 : ℝ) /
            ((1 + Real.sqrt (1 + ⟪eta, (v : EuclideanSpace ℝ (Fin d))⟫ ^ 2)) ^ 2 +
              ⟪eta, (v : EuclideanSpace ℝ (Fin d))⟫ ^ 2) ∂velocityMeasure d) /
        (∫ v : VelocitySpace d,
          (1 + Real.sqrt (1 + ⟪eta, (v : EuclideanSpace ℝ (Fin d))⟫ ^ 2)) ^ (1 / 2 : ℝ)
            ∂velocityMeasure d) : ℝ) : ℂ) := by
  set Nc := ∫ v : VelocitySpace d,
    (Complex.sqrt (1 + Complex.I * ⟪eta, (v : Vec d)⟫))⁻¹ ∂velocityMeasure d
  set Dc := ∫ v : VelocitySpace d,
    Complex.sqrt (1 + Complex.I * ⟪eta, (v : Vec d)⟫) ∂velocityMeasure d
  have hNeq : Nc = (Nc.re : ℂ) := Complex.ext rfl (integral_im_eq_zero_of_antipodal_conj _
    fun v ↦ by rw [sqrt_inner_neg_conj eta v, map_inv₀])
  have hDeq : Dc = (Dc.re : ℂ) :=
    Complex.ext rfl (integral_im_eq_zero_of_antipodal_conj _ (sqrt_inner_neg_conj eta))
  have hDp := ballisticH_denom_re_pos eta
  have hNr : Nc.re = Real.sqrt 2 * ∫ v : VelocitySpace d,
      (1 + Real.sqrt (1 + ⟪eta, (v : Vec d)⟫ ^ 2)) ^ (3 / 2 : ℝ) /
        ((1 + Real.sqrt (1 + ⟪eta, (v : Vec d)⟫ ^ 2)) ^ 2 + ⟪eta, (v : Vec d)⟫ ^ 2)
        ∂velocityMeasure d := by
    rw [integral_re_vel (cont_inv_sqrt_inner eta)]
    simp_rw [inv_sqrt_one_add_I_re_eq, mul_div_assoc]; exact integral_const_mul _ _
  have hDr : Dc.re = (Real.sqrt 2)⁻¹ * ∫ v : VelocitySpace d,
      (1 + Real.sqrt (1 + ⟪eta, (v : Vec d)⟫ ^ 2)) ^ (1 / 2 : ℝ) ∂velocityMeasure d := by
    rw [integral_re_vel (cont_sqrt_inner eta)]
    simp_rw [show ∀ v : VelocitySpace d, (Complex.sqrt (1 + Complex.I * ⟪eta, (v : Vec d)⟫)).re =
        (Real.sqrt 2)⁻¹ * (1 + Real.sqrt (1 + ⟪eta, (v : Vec d)⟫ ^ 2)) ^ (1 / 2 : ℝ) from fun v ↦ by
      rw [sqrt_one_add_I_re_eq, Real.sqrt_div (by positivity), Real.sqrt_eq_rpow, div_eq_inv_mul]]
    exact integral_const_mul _ _
  rw [ballisticH_def]; change (1 / 2 : ℂ) * Nc / Dc = _
  rw [hNeq, hDeq, show (1 / 2 : ℂ) * (Nc.re : ℂ) / (Dc.re : ℂ) =
      (((1 / 2 : ℝ) * Nc.re / Dc.re : ℝ) : ℂ) by push_cast; rfl]
  congr 1; rw [hNr, hDr]
  generalize (∫ v : VelocitySpace d,
    (1 + Real.sqrt (1 + ⟪eta, (v : Vec d)⟫ ^ 2)) ^ (1 / 2 : ℝ) ∂velocityMeasure d) = b at hDr ⊢
  have hb : b ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hDr; linarith
  field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne', hb]
  rw [Real.sq_sqrt (by norm_num)]

/-- Scaling identity `\eqref{Hrho}` relating `2 s⁻¹ H(s⁻¹ ξ)` for `s > 0` to the unscaled
`(s, ξ)` spherical ratio in `\eqref{transportasy}`. -/
theorem two_div_s_mul_ballisticH_eq {d : ℕ} [NeZero d] {s : ℝ} (hs : 0 < s)
    (xi : EuclideanSpace ℝ (Fin d)) :
    2 * ((s : ℂ))⁻¹ * ballisticH d (s⁻¹ • xi) =
      ((2 * (∫ v : VelocitySpace d,
          (s + Real.sqrt (s ^ 2 + ⟪xi, (v : EuclideanSpace ℝ (Fin d))⟫ ^ 2)) ^ (3 / 2 : ℝ) /
            ((s + Real.sqrt (s ^ 2 + ⟪xi, (v : EuclideanSpace ℝ (Fin d))⟫ ^ 2)) ^ 2 +
              ⟪xi, (v : EuclideanSpace ℝ (Fin d))⟫ ^ 2) ∂velocityMeasure d) /
        (∫ v : VelocitySpace d,
          (s + Real.sqrt (s ^ 2 + ⟪xi, (v : EuclideanSpace ℝ (Fin d))⟫ ^ 2)) ^ (1 / 2 : ℝ)
            ∂velocityMeasure d) : ℝ) : ℂ) := by
  rw [ballisticH_eq_paper_formula, show (2 : ℂ) * ((s : ℂ))⁻¹ = ((2 * s⁻¹ : ℝ) : ℂ) by
    push_cast; rfl, ← Complex.ofReal_mul]; congr 1
  have hrad : ∀ v : VelocitySpace d, s + Real.sqrt (s ^ 2 + ⟪xi, (v : Vec d)⟫ ^ 2) =
      s * (1 + Real.sqrt (1 + ⟪s⁻¹ • xi, (v : Vec d)⟫ ^ 2)) := fun v ↦ by
    rw [real_inner_smul_left, show s ^ 2 + ⟪xi, (v : Vec d)⟫ ^ 2 =
        s ^ 2 * (1 + (s⁻¹ * ⟪xi, (v : Vec d)⟫) ^ 2) by field_simp [hs.ne'],
      Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]; ring
  simp_rw [show ∀ v : VelocitySpace d,
      (s + Real.sqrt (s ^ 2 + ⟪xi, (v : Vec d)⟫ ^ 2)) ^ (3 / 2 : ℝ) /
        ((s + Real.sqrt (s ^ 2 + ⟪xi, (v : Vec d)⟫ ^ 2)) ^ 2 + ⟪xi, (v : Vec d)⟫ ^ 2) =
        s ^ (-(1 / 2 : ℝ)) * ((1 + Real.sqrt (1 + ⟪s⁻¹ • xi, (v : Vec d)⟫ ^ 2)) ^ (3 / 2 : ℝ) /
          ((1 + Real.sqrt (1 + ⟪s⁻¹ • xi, (v : Vec d)⟫ ^ 2)) ^ 2 + ⟪s⁻¹ • xi, (v : Vec d)⟫ ^ 2))
      from fun v ↦ by
        rw [hrad v, Real.mul_rpow hs.le (by positivity)]
        set A := 1 + Real.sqrt (1 + ⟪s⁻¹ • xi, (v : Vec d)⟫ ^ 2)
        rw [show (s * A) ^ 2 + ⟪xi, (v : Vec d)⟫ ^ 2 = s ^ 2 * (A ^ 2 + ⟪s⁻¹ • xi, (v : Vec d)⟫ ^ 2)
            by rw [real_inner_smul_left]; field_simp [hs.ne'],
          ← div_mul_div_comm, ← Real.rpow_natCast s 2, ← Real.rpow_sub hs]; norm_num,
    show ∀ v : VelocitySpace d,
      (s + Real.sqrt (s ^ 2 + ⟪xi, (v : Vec d)⟫ ^ 2)) ^ (1 / 2 : ℝ) =
        s ^ (1 / 2 : ℝ) * (1 + Real.sqrt (1 + ⟪s⁻¹ • xi, (v : Vec d)⟫ ^ 2)) ^ (1 / 2 : ℝ)
      from fun v ↦ by rw [hrad v, Real.mul_rpow hs.le (by positivity)], integral_const_mul]
  rw [show s⁻¹ = s ^ (-(1 / 2 : ℝ)) / s ^ (1 / 2 : ℝ) by
    rw [← Real.rpow_sub hs, show -(1 / 2 : ℝ) - 1 / 2 = -1 by norm_num, Real.rpow_neg_one]]; ring

/-! ### Complex Laplace transform and first moment of `levyMeasure 0 (1 / 2)` -/

private noncomputable instance instIsProbLevyHalf :
    IsProbabilityMeasure (TauCeti.Probability.levyMeasure 0 (1 / 2)) :=
  TauCeti.Probability.isProbabilityMeasure_levyMeasure (by norm_num) 0

lemma mul_exp_neg_mul_le_inv {c x : ℝ} (hc : 0 < c) : x * Real.exp (-c * x) ≤ c⁻¹ := by
  rcases le_or_gt x 0 with hx | hx
  · exact (mul_nonpos_of_nonpos_of_nonneg hx (Real.exp_pos _).le).trans (inv_nonneg.mpr hc.le)
  · have h1 : c * x ≤ Real.exp (c * x) := by linarith [Real.add_one_le_exp (c * x)]
    have h2 : (c * x) * Real.exp (-c * x) ≤ 1 :=
      (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; simp)
    exact ((le_div_iff₀' hc).mpr (by simpa [mul_assoc] using h2)).trans_eq (one_div c)

private lemma hasDerivAt_integral_cexp_neg_mul_levyMeasure {z : ℂ} (hz : 0 < z.re) :
    Integrable (fun x : ℝ ↦ -(x : ℂ) * Complex.exp (-z * (x : ℂ)))
      (TauCeti.Probability.levyMeasure 0 (1 / 2)) ∧
    HasDerivAt (fun w : ℂ ↦ ∫ x : ℝ, Complex.exp (-w * (x : ℂ))
      ∂(TauCeti.Probability.levyMeasure 0 (1 / 2)))
      (∫ x : ℝ, -(x : ℂ) * Complex.exp (-z * (x : ℂ))
        ∂(TauCeti.Probability.levyMeasure 0 (1 / 2))) z := by
  set r := z.re / 2; have hr : 0 < r := half_pos hz
  have hae := TauCeti.Probability.ae_lt_levyMeasure 0 (1 / 2)
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (E := ℂ)
    (F := fun w x ↦ Complex.exp (-w * (x : ℂ)))
    (F' := fun w x ↦ -(x : ℂ) * Complex.exp (-w * (x : ℂ)))
    (μ := TauCeti.Probability.levyMeasure 0 (1 / 2))
    (bound := fun _ ↦ r⁻¹) (Metric.ball_mem_nhds z hr)
    (Filter.Eventually.of_forall fun w ↦ (by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (-w * (x : ℂ))).aestronglyMeasurable) ?_
    (by fun_prop : Continuous fun x : ℝ ↦
      -(x : ℂ) * Complex.exp (-z * (x : ℂ))).aestronglyMeasurable ?_ (integrable_const r⁻¹) ?_
  · refine (integrable_const (1 : ℝ)).mono'
      (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-z * (x : ℂ))).aestronglyMeasurable ?_
    filter_upwards [hae] with x hx
    rw [Complex.norm_exp, show (-z * (x : ℂ)).re = -z.re * x by simp]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  · filter_upwards [hae] with x hx w hw
    have hd := (abs_lt.mp ((Complex.abs_re_le_norm (w - z)).trans_lt
      (by simpa [dist_eq_norm] using hw))).1
    have hwr : r < w.re := by dsimp [r] at hd ⊢; linarith
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hx.le, Complex.norm_exp,
      show (-w * (x : ℂ)).re = -w.re * x by simp]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hx.le).trans
      (mul_exp_neg_mul_le_inv hr)
  · filter_upwards [hae] with x _ w _
    simpa [mul_comm] using (((hasDerivAt_id w).neg.mul_const (x : ℂ)).cexp)

/-- Complex Laplace transform of `levyMeasure 0 (1 / 2)` on `{z : ℂ | 0 < z.re}`:
`\int_{\mathbb{R}} e^{-z x} \, d\mathrm{Levy}(0, 1/2)(x) = e^{-\sqrt{z}}`. -/
theorem integral_cexp_neg_mul_levyMeasure {z : ℂ} (hz : 0 < z.re) :
    ∫ x : ℝ, Complex.exp (-z * (x : ℂ)) ∂(TauCeti.Probability.levyMeasure 0 (1 / 2)) =
      Complex.exp (-Complex.sqrt z) := by
  set U : Set ℂ := {w : ℂ | 0 < w.re}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  set F : ℂ → ℂ := fun w ↦
    ∫ x : ℝ, Complex.exp (-w * (x : ℂ)) ∂(TauCeti.Probability.levyMeasure 0 (1 / 2))
  set G : ℂ → ℂ := fun w ↦ Complex.exp (-Complex.sqrt w)
  have hFd : DifferentiableOn ℂ F U := fun _ hw ↦
    (hasDerivAt_integral_cexp_neg_mul_levyMeasure hw).2.differentiableAt.differentiableWithinAt
  have hGd : DifferentiableOn ℂ G U := fun _ hw ↦
    ((Complex.differentiableAt_sqrt
      (Complex.mem_slitPlane_iff.mpr (Or.inl hw))).neg.cexp).differentiableWithinAt
  have hUc : Convex ℝ U := (convex_halfSpace_re_gt 0)
  have hr : ∀ t : ℝ, 0 < t → F (t : ℂ) = G (t : ℂ) := fun t ht ↦ by
    have hmgf := TauCeti.Probability.mgf_id_levyMeasure (c := 1 / 2) (by norm_num) 0
      (neg_nonpos.mpr ht.le)
    rw [ProbabilityTheory.mgf] at hmgf
    have hint : Integrable (fun x : ℝ ↦ Real.exp (-t * x))
        (TauCeti.Probability.levyMeasure 0 (1 / 2)) :=
      (integrable_const (1 : ℝ)).mono' (by fun_prop : Continuous _).aestronglyMeasurable
        (by filter_upwards [TauCeti.Probability.ae_lt_levyMeasure 0 (1 / 2)] with x hx
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_one_iff.mpr (by nlinarith))
    have hF : F (t : ℂ) = ((∫ x : ℝ, Real.exp (-t * x)
        ∂(TauCeti.Probability.levyMeasure 0 (1 / 2)) : ℝ) : ℂ) := by
      simpa only [F, Complex.ofRealCLM_apply, Complex.ofReal_exp, Complex.ofReal_mul,
        Complex.ofReal_neg] using Complex.ofRealCLM.integral_comp_comm hint
    rw [hF, show (∫ x : ℝ, Real.exp (-t * x) ∂(TauCeti.Probability.levyMeasure 0 (1 / 2))) =
        Real.exp (-Real.sqrt t) by simpa [id_eq, show -2 * (1 / 2 : ℝ) * -t = t by ring] using hmgf]
    dsimp [G]; rw [Complex.sqrt_of_nonneg (by exact_mod_cast ht.le), ← Complex.ofReal_neg,
      Complex.ofReal_exp]; simp
  have hcl : (1 : ℂ) ∈ closure ({w : ℂ | F w = G w} \ {(1 : ℂ)}) := by
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun n : ℕ ↦ ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ), fun n ↦ ⟨hr _ (by positivity), by
      simp only [mem_singleton_iff, ← Complex.ofReal_one, Complex.ofReal_inj]
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith⟩, (Complex.continuous_ofReal.tendsto 1).comp <| by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (1 : ℝ)⟩
  exact (hFd.analyticOnNhd hUo).eqOn_of_preconnected_of_mem_closure
    (hGd.analyticOnNhd hUo) hUc.isPreconnected (by simp [U]) hcl hz

/-- Differentiated complex Laplace transform of `levyMeasure 0 (1 / 2)` on `{z : ℂ | 0 < z.re}`:
`\int_{\mathbb{R}} x e^{-z x} \, d\mathrm{Levy}(0, 1/2)(x) = (2 \sqrt{z})^{-1} e^{-\sqrt{z}}`. -/
theorem integral_mul_cexp_neg_mul_levyMeasure {z : ℂ} (hz : 0 < z.re) :
    ∫ x : ℝ, (x : ℂ) * Complex.exp (-z * (x : ℂ)) ∂(TauCeti.Probability.levyMeasure 0 (1 / 2)) =
      (2 * Complex.sqrt z)⁻¹ * Complex.exp (-Complex.sqrt z) := by
  have hd2 : HasDerivAt (fun w : ℂ ↦ Complex.exp (-Complex.sqrt w))
      (-(z ^ (-1 / 2 : ℂ) / 2) * Complex.exp (-Complex.sqrt z)) z := by
    simpa [mul_comm] using
      ((Complex.hasDerivAt_sqrt (Complex.mem_slitPlane_iff.mpr (Or.inl hz))).neg).cexp
  have hdeq := (hasDerivAt_integral_cexp_neg_mul_levyMeasure hz).2.unique
    (hd2.congr_of_eventuallyEq <| by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with w hw
      exact integral_cexp_neg_mul_levyMeasure hw)
  rw [show (∫ x : ℝ, -(x : ℂ) * Complex.exp (-z * (x : ℂ))
      ∂(TauCeti.Probability.levyMeasure 0 (1 / 2))) = -(∫ x : ℝ, (x : ℂ) *
        Complex.exp (-z * (x : ℂ)) ∂(TauCeti.Probability.levyMeasure 0 (1 / 2))) by
      simp_rw [neg_mul]; exact integral_neg _,
    show z ^ (-1 / 2 : ℂ) / 2 = (2 * Complex.sqrt z)⁻¹ by
      rw [Complex.sqrt, show (-1 / 2 : ℂ) = -(2⁻¹ : ℂ) by norm_num, Complex.cpow_neg,
        div_eq_mul_inv, mul_inv, mul_comm]] at hdeq
  linear_combination -hdeq

/-- Integrability of `x ↦ x * exp(-z * x)` under `levyMeasure 0 (1 / 2)` for `0 < z.re`. -/
lemma integrable_mul_cexp_neg_mul_levyMeasure {z : ℂ} (hz : 0 < z.re) :
    Integrable (fun x : ℝ ↦ (x : ℂ) * Complex.exp (-z * (x : ℂ)))
      (TauCeti.Probability.levyMeasure 0 (1 / 2)) :=
  ((hasDerivAt_integral_cexp_neg_mul_levyMeasure hz).1.neg).congr
    (Filter.Eventually.of_forall fun _ ↦ by simp)

end

end Papers.arxiv_2501_02240
