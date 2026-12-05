module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton A. Gerasimov, Dmitry R. Lebedev,
   and Sergey V. Oblezin, "Global $GL_2$ Hecke-Baxter operator", arXiv:2507.09979 (v2),
   https://arxiv.org/abs/2507.09979. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_09979.GL2Archimedean
public import Papers.arxiv_2507_09979.GL2BorelCosets
public import Papers.arxiv_2507_09979.GL2Quotient

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Quotient $\mathrm{GL}_2$ Zeta Integral, Domain Splitting, and Iwasawa Boundary Analysis

Formalizes the quotient descent of $\Theta$, $\Theta^*$, $\Xi$ on
$\mathrm{GL}_2(\mathbb{R}) / \mathrm{GL}_2(\mathbb{Z})$, unfolding and evaluation of
`gl2ZetaQuotientIntegral`, the Riemann--Godement--Jacquet split across $\mathcal{H}_{\le}$ and
$\mathcal{H}_{\ge}$, and singular-orbit Iwasawa integrals from Section 4 and Section 5 of
Anton A. Gerasimov, Dmitry R. Lebedev, and Sergey V. Oblezin,
*Global $\mathrm{GL}_2$ Hecke-Baxter operator* (`arXiv:2507.09979v2`), under standard Lean axioms.

## Source correspondence and errata (`HBGL2Qv2.tex`)

- **Eq. (4.39) (`\label{ALL}`), eqs. (5.1)--(5.2) (`\label{ALL123}`), Prop. 5.1 (`\label{ALL5}`)**:
  `gl2ZetaQuotientIntegral w = Λ(w) * Λ(w - 1)` for $\mathrm{Re}(w) > 2$
  (`HeckeBaxter.gl2ZetaQuotientIntegral_eq_completedRiemannZeta_mul`) with symmetry
  $w \mapsto 2 - w$ (`HeckeBaxter.unshiftedGL2CompletedZeta_two_sub`), rather than $\Lambda(w)^2$
  or $w \mapsto 1 - w$ (`HeckeBaxter.gl2ZetaQuotientIntegral_three_ne_gl2CompletedZeta_zero`,
  `HeckeBaxter.unshiftedGL2CompletedZeta_one_sub_three_ne`); shifting $w = s + 1/2$ yields
  `HeckeBaxter.gl2ZetaQuotientIntegral_add_half`.
- **Eqs. (5.3)--(5.15) (`\label{Theta25}`, `\label{Xi}`, `\label{ModTr5}`)**:
  `HeckeBaxter.quotientTheta_gramInvQuot` and
  `HeckeBaxter.gl2ZetaQuotientIntegral_eq_split_quotientGeOne`.
- **Eqs. (5.27), (5.31), (5.34), (5.35) (`\label{Z20}`, `\label{Z10}`, `\label{Z21}`,
  `\label{Z11}`)**: Orbit II integrates $a_2 \in (0, \infty)$ (`HeckeBaxter.orbitII_iwasawa_le_one`,
  `HeckeBaxter.orbitII_iwasawa_ge_one`) vs. $(0, 1)$ (`HeckeBaxter.orbitII_truncated_Ioo_ne_full`);
  Orbit I cusp integral diverges (`HeckeBaxter.lintegral_orbitI_z10_eq_top`).
-/

public section
noncomputable section

namespace Papers.arxiv_2507_09979
namespace HeckeBaxter

open MeasureTheory Measure Set Filter Real TopologicalSpace
open scoped ENNReal NNReal Matrix Topology Papers.arxiv_2507_09979.HeckeBaxter

/-! ### 1. Quotient descent of $\Theta$, $\Theta^*$, and $\Xi$ on `GL (Fin 2) ℝ ⧸ gl2ZSubgroup` -/

private lemma gram_posDef (g : GL (Fin 2) ℝ) :
    ((g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (g : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.conjTranspose_mul_self (g : Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix.mulVec_injective_of_isUnit g.isUnit)
private lemma gram_mul_gl2Z_eq {g₁ g₂ : GL (Fin 2) ℝ}
    (h : QuotientGroup.leftRel gl2ZSubgroup g₁ g₂) :
    ∃ γ : GL (Fin 2) ℤ, (g₂ : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (g₂ : Matrix (Fin 2) (Fin 2) ℝ) =
      ((γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ))ᵀ *
        ((g₁ : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (g₁ : Matrix (Fin 2) (Fin 2) ℝ)) *
        ((γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ)) := by
  obtain ⟨γ, hγ⟩ := (mem_gl2ZSubgroup_iff _).mp (QuotientGroup.leftRel_apply.mp h)
  have hg₂ : g₂ = g₁ * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ := by
    rw [hγ, mul_inv_cancel_left]
  refine ⟨γ, ?_⟩; rw [hg₂, Units.val_mul, show ((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ)
    γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = (γ : Matrix (Fin 2) (Fin 2) ℤ).map Int.cast
    from rfl, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
private lemma quotient_lift_congr (f : Matrix (Fin 2) (Fin 2) ℝ → ℂ)
    (hf : ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (γ : GL (Fin 2) ℤ),
      f (((γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ))ᵀ * A *
        ((γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ))) = f A)
    {g₁ g₂ : GL (Fin 2) ℝ} (h : QuotientGroup.leftRel gl2ZSubgroup g₁ g₂) :
    f ((g₁ : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (g₁ : Matrix (Fin 2) (Fin 2) ℝ)) =
      f ((g₂ : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (g₂ : Matrix (Fin 2) (Fin 2) ℝ)) := by
  obtain ⟨γ, hγ⟩ := gram_mul_gl2Z_eq h; rw [hγ, hf]

/-- Full $2 \times 2$ integer-matrix theta series $\Theta(0 \mid \imath g^\top g)$ on
`GL (Fin 2) ℝ ⧸ gl2ZSubgroup`. -/
def quotientTheta : GL (Fin 2) ℝ ⧸ gl2ZSubgroup → ℂ :=
  Quotient.lift (fun g : GL (Fin 2) ℝ ↦
      gl2Theta ((g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (g : Matrix (Fin 2) (Fin 2) ℝ)))
    fun _ _ ↦ quotient_lift_congr gl2Theta gl2Theta_conj_gl2Z
/-- Evaluation of `quotientTheta` on a coset representative. -/
@[simp] theorem quotientTheta_mk (g : GL (Fin 2) ℝ) :
    quotientTheta (g : GL (Fin 2) ℝ ⧸ gl2ZSubgroup) =
      gl2Theta ((g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (g : Matrix (Fin 2) (Fin 2) ℝ)) := by rfl
/-- Nonsingular-matrix theta series $\Theta^*(0 \mid \imath g^\top g)$ on
`GL (Fin 2) ℝ ⧸ gl2ZSubgroup`. -/
def quotientThetaStar : GL (Fin 2) ℝ ⧸ gl2ZSubgroup → ℂ :=
  Quotient.lift (fun g : GL (Fin 2) ℝ ↦
      gl2ThetaStar ((g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (g : Matrix (Fin 2) (Fin 2) ℝ)))
    fun _ _ ↦ quotient_lift_congr gl2ThetaStar gl2ThetaStar_conj_gl2Z
/-- Evaluation of `quotientThetaStar` on a coset representative. -/
@[simp] theorem quotientThetaStar_mk (g : GL (Fin 2) ℝ) :
    quotientThetaStar (g : GL (Fin 2) ℝ ⧸ gl2ZSubgroup) =
      gl2ThetaStar ((g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (g : Matrix (Fin 2) (Fin 2) ℝ)) := by rfl
/-- Singular-matrix theta series $\Xi(0 \mid \imath g^\top g)$ on `GL (Fin 2) ℝ ⧸ gl2ZSubgroup`. -/
def quotientThetaSingular : GL (Fin 2) ℝ ⧸ gl2ZSubgroup → ℂ :=
  Quotient.lift (fun g : GL (Fin 2) ℝ ↦
      gl2ThetaSingular ((g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (g : Matrix (Fin 2) (Fin 2) ℝ)))
    fun _ _ ↦ quotient_lift_congr gl2ThetaSingular gl2ThetaSingular_conj_gl2Z
/-- Evaluation of `quotientThetaSingular` on a coset representative. -/
@[simp] theorem quotientThetaSingular_mk (g : GL (Fin 2) ℝ) :
    quotientThetaSingular (g : GL (Fin 2) ℝ ⧸ gl2ZSubgroup) =
      gl2ThetaSingular ((g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (g : Matrix (Fin 2) (Fin 2) ℝ)) := by rfl
private lemma measurable_quotient_tsum {ι : Type*} [Countable ι]
    (M : ι → Matrix (Fin 2) (Fin 2) ℝ) (f : GL (Fin 2) ℝ ⧸ gl2ZSubgroup → ℂ)
    (hf : ∀ g : GL (Fin 2) ℝ, f (g : GL (Fin 2) ℝ ⧸ gl2ZSubgroup) = ∑' i : ι,
      Complex.exp (-(Real.pi : ℂ) * ((((g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
        (g : Matrix (Fin 2) (Fin 2) ℝ)) * M i * (M i)ᵀ).trace : ℝ))) : Measurable f := by
  refine QuotientGroup.measurable_from_quotient.mpr ?_
  rw [show f ∘ (@QuotientGroup.mk (GL (Fin 2) ℝ) _ gl2ZSubgroup) = _ from funext hf]
  exact Measurable.tsum fun i ↦ (Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (Continuous.matrix_trace
      (((((Continuous.matrix_transpose Units.continuous_val).mul Units.continuous_val).mul
        continuous_const).mul continuous_const)))))).measurable
/-- `quotientTheta` is measurable on `GL (Fin 2) ℝ ⧸ gl2ZSubgroup`. -/
@[fun_prop] theorem measurable_quotientTheta : Measurable quotientTheta :=
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  measurable_quotient_tsum (fun α : Matrix (Fin 2) (Fin 2) ℤ ↦ α.map Int.cast) _
    fun g ↦ by rw [quotientTheta_mk, gl2Theta_def]
/-- `quotientThetaStar` is measurable on `GL (Fin 2) ℝ ⧸ gl2ZSubgroup`. -/
@[fun_prop] theorem measurable_quotientThetaStar : Measurable quotientThetaStar :=
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  measurable_quotient_tsum
    (fun α : { α : Matrix (Fin 2) (Fin 2) ℤ // α.det ≠ 0 } ↦ α.1.map Int.cast) _
    fun g ↦ by rw [quotientThetaStar_mk, gl2ThetaStar_def]
/-- `quotientThetaSingular` is measurable on `GL (Fin 2) ℝ ⧸ gl2ZSubgroup`. -/
@[fun_prop] theorem measurable_quotientThetaSingular : Measurable quotientThetaSingular :=
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  measurable_quotient_tsum
    (fun α : { α : Matrix (Fin 2) (Fin 2) ℤ // α.det = 0 } ↦ α.1.map Int.cast) _
    fun g ↦ by rw [quotientThetaSingular_mk, gl2ThetaSingular_def]
/-- Decomposition $\Theta(x) = \Theta^*(x) + \Xi(x)$ on `GL (Fin 2) ℝ ⧸ gl2ZSubgroup`. -/
theorem quotientTheta_eq_add (x : GL (Fin 2) ℝ ⧸ gl2ZSubgroup) :
    quotientTheta x = quotientThetaStar x + quotientThetaSingular x := by
  induction x using QuotientGroup.induction_on with | H g => exact gl2Theta_eq_add (gram_posDef g)
/-- Subtraction form $\Theta^*(x) = \Theta(x) - \Xi(x)$ on `GL (Fin 2) ℝ ⧸ gl2ZSubgroup`. -/
theorem quotientThetaStar_eq_sub (x : GL (Fin 2) ℝ ⧸ gl2ZSubgroup) :
    quotientThetaStar x = quotientTheta x - quotientThetaSingular x :=
  eq_sub_of_add_eq (quotientTheta_eq_add x).symm
/-- Modular transformation law $\Theta(J(x)) = |\det x|^2\,\Theta(x)$ under `gramInvQuot`. -/
theorem quotientTheta_gramInvQuot (x : GL (Fin 2) ℝ ⧸ gl2ZSubgroup) :
    quotientTheta (gramInvQuot x) = ((quotientAbsDet x : ℝ) ^ 2 : ℂ) * quotientTheta x := by
  induction x using QuotientGroup.induction_on with | H g =>
    rw [gramInvQuot_mk, quotientTheta_mk, quotientTheta_mk, quotientAbsDet_mk,
      gramInvGL_transpose_mul_self, gl2Theta_inv_gram, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      sq_abs]
/-- `quotientThetaStar` equals the `gl2ZSubgroup`-automorphization of $\Theta^{**}$. -/
theorem quotientThetaStar_eq_automorphize :
    quotientThetaStar = QuotientGroup.automorphize (Γ := gl2ZSubgroup)
      (fun g : GL (Fin 2) ℝ ↦ gl2ThetaDoubleStar
        ((g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (g : Matrix (Fin 2) (Fin 2) ℝ))) := by
  ext x; induction x using QuotientGroup.induction_on with | H g =>
    rw [quotientThetaStar_mk, QuotientGroup.automorphize_mk_eq_tsum_mul,
      tsum_gl2ZSubgroup_gl2ThetaDoubleStar_gram]

/-! ### 2. Unfolding and evaluation of the quotient $\mathrm{GL}_2$ zeta integral -/

/-- Quotient $\mathrm{GL}_2$ zeta integral $\int |\det x|^w\,\Theta^*(x)\,\mathrm{d}\mu(x)$. -/
def gl2ZetaQuotientIntegral (w : ℂ) : ℂ :=
  ∫ x : GL (Fin 2) ℝ ⧸ gl2ZSubgroup,
    ((quotientAbsDet x : ℝ) : ℂ) ^ w * quotientThetaStar x ∂gl2QuotientHaar
/-- Defining equation for `gl2ZetaQuotientIntegral`. -/
theorem gl2ZetaQuotientIntegral_def (w : ℂ) :
    gl2ZetaQuotientIntegral w = ∫ x : GL (Fin 2) ℝ ⧸ gl2ZSubgroup,
      ((quotientAbsDet x : ℝ) : ℂ) ^ w * quotientThetaStar x ∂gl2QuotientHaar := by rfl
private def unfoldedZetaIntegrand (w : ℂ) (g : GL (Fin 2) ℝ) : ℂ :=
  ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ w *
    gl2ThetaDoubleStar ((g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (g : Matrix (Fin 2) (Fin 2) ℝ))
private def gaussianGLIntegrand (w : ℂ) (h : GL (Fin 2) ℝ) : ℂ :=
  ((|(h : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ w *
    (Real.exp (-Real.pi * ((h : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
      (h : Matrix (Fin 2) (Fin 2) ℝ)).trace) : ℂ)
private lemma automorphize_unfoldedZetaIntegrand (w : ℂ) :
    QuotientGroup.automorphize (Γ := gl2ZSubgroup) (unfoldedZetaIntegrand w) =
      fun x : GL (Fin 2) ℝ ⧸ gl2ZSubgroup ↦
        ((quotientAbsDet x : ℝ) : ℂ) ^ w * quotientThetaStar x := by
  ext x; induction x using QuotientGroup.induction_on with | H g =>
    rw [QuotientGroup.automorphize_mk_eq_tsum_mul, quotientAbsDet_mk, quotientThetaStar_mk,
      ← tsum_gl2ZSubgroup_gl2ThetaDoubleStar_gram, ← tsum_mul_left]
    refine tsum_congr fun γ ↦ ?_; dsimp only [unfoldedZetaIntegrand]
    rw [Units.val_mul, Matrix.det_mul, abs_mul, gl2ZSubgroup_det_abs, mul_one]
private lemma unfoldedZetaIntegrand_eq_tsum (w : ℂ) (g : GL (Fin 2) ℝ) :
    unfoldedZetaIntegrand w g = ∑' t : Mat2StarRepIndex,
      ((t.1.1 * t.1.2.2 : ℕ) : ℂ) ^ (-w) * gaussianGLIntegrand w (g * mat2StarRepGL t) := by
  dsimp only [unfoldedZetaIntegrand, gaussianGLIntegrand]
  rw [gl2ThetaDoubleStar_def, ← tsum_mul_left]; refine tsum_congr fun t ↦ ?_
  set N : ℕ := t.1.1 * t.1.2.2; let gm : Matrix (Fin 2) (Fin 2) ℝ := g
  let rm : Matrix (Fin 2) (Fin 2) ℝ := (mat2StarRepMat t).map Int.cast
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (mul_pos t.2.1 t.2.2.1).ne'
  have hg_pos : 0 < |gm.det| := abs_pos.mpr (Matrix.GeneralLinearGroup.det_ne_zero g)
  have hcpow : ((|((g * mat2StarRepGL t : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) :
      ℂ) ^ w = ((|gm.det| : ℝ) : ℂ) ^ w * (N : ℂ) ^ w := by
    rw [Units.val_mul, Matrix.det_mul, abs_mul, mat2StarRepGL_det_abs, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg hg_pos.le (Nat.cast_nonneg N), Complex.ofReal_natCast]
  have htr : (((g * mat2StarRepGL t : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
      ((g * mat2StarRepGL t : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)).trace =
      ((gmᵀ * gm) * rm * rmᵀ).trace := by
    rw [Units.val_mul, mat2StarRepGL_coe, Matrix.transpose_mul]
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm rmᵀ (gmᵀ * gm * rm)
  have hcancel : (N : ℂ) ^ (-w) * (N : ℂ) ^ w = 1 := by
    rw [← Complex.cpow_add _ _ hN_ne, neg_add_cancel, Complex.cpow_zero]
  rw [hcpow, htr, Complex.ofReal_exp]; push_cast
  rw [← mul_one (((|gm.det| : ℝ) : ℂ) ^ w * _), ← hcancel]; ring
private lemma integrable_tsum_gl2Haar {ι : Type*} [Countable ι]
    {F : ι → GL (Fin 2) ℝ → ℂ} (hF : ∀ i, Integrable (F i) gl2Haar)
    (hsum : Summable fun i ↦ ∫ g, ‖F i g‖ ∂gl2Haar) : Integrable (fun g ↦ ∑' i, F i g) gl2Haar := by
  refine ⟨AEStronglyMeasurable.tsum fun i ↦ (hF i).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  refine (lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm).trans_lt ?_
  rw [lintegral_tsum fun i ↦ (hF i).aestronglyMeasurable.eNorm]
  have heq : ∀ i : ι, (∫⁻ g, ‖F i g‖ₑ ∂gl2Haar) = ENNReal.ofReal (∫ g, ‖F i g‖ ∂gl2Haar) :=
    fun i ↦ by rw [integral_norm_eq_lintegral_eNorm (hF i).aestronglyMeasurable,
      ENNReal.ofReal_toReal (hF i).hasFiniteIntegral.ne]
  simp_rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    hsum]; exact ENNReal.ofReal_lt_top
private lemma integrable_and_integral_unfoldedZetaIntegrand {w : ℂ} (hw : 2 < w.re) :
    Integrable (unfoldedZetaIntegrand w) gl2Haar ∧
      ∫ g : GL (Fin 2) ℝ, unfoldedZetaIntegrand w g ∂gl2Haar =
        gl2Zeta (w - 1 / 2) * (Complex.Gammaℝ w * Complex.Gammaℝ (w - 1)) := by
  have : Countable Mat2StarRepIndex :=
    inferInstanceAs (Countable { t : ℕ × ℕ × ℕ // 0 < t.1 ∧ 0 < t.2.2 ∧ t.2.1 < t.2.2 })
  have hw1 : 1 < w.re := by linarith
  have hG_int : Integrable (gaussianGLIntegrand w) gl2Haar :=
    integrable_gl2Haar_det_cpow_exp_neg_trace hw1
  have hG_val : ∫ h, gaussianGLIntegrand w h ∂gl2Haar = Complex.Gammaℝ w * Complex.Gammaℝ (w - 1) :=
    integral_gl2Haar_det_cpow_exp_neg_trace hw1
  let F : Mat2StarRepIndex → GL (Fin 2) ℝ → ℂ := fun t g ↦
    ((t.1.1 * t.1.2.2 : ℕ) : ℂ) ^ (-w) * gaussianGLIntegrand w (g * mat2StarRepGL t)
  have hF_int : ∀ t, Integrable (F t) gl2Haar :=
    fun t ↦ (hG_int.comp_mul_right (mat2StarRepGL t)).const_mul _
  have hzeta_sum : Summable fun t : Mat2StarRepIndex ↦ ‖((t.1.1 * t.1.2.2 : ℕ) : ℂ) ^ (-w)‖ :=
    (summable_gl2Zeta (s := w - 1 / 2) (by simp; linarith)).norm.congr fun _ ↦ by congr 2; ring
  have hF_norm_sum : Summable fun t : Mat2StarRepIndex ↦ ∫ g, ‖F t g‖ ∂gl2Haar := by
    refine (hzeta_sum.mul_right (∫ h, ‖gaussianGLIntegrand w h‖ ∂gl2Haar)).congr fun t ↦ ?_
    dsimp only [F]; simp_rw [norm_mul, integral_const_mul]
    rw [integral_mul_right_eq_self (fun h ↦ ‖gaussianGLIntegrand w h‖) (mat2StarRepGL t)]
  have hfun : unfoldedZetaIntegrand w = fun g ↦ ∑' t, F t g :=
    funext (unfoldedZetaIntegrand_eq_tsum w)
  refine ⟨hfun ▸ integrable_tsum_gl2Haar hF_int hF_norm_sum, ?_⟩
  rw [hfun, ← integral_tsum_of_summable_integral_norm hF_int hF_norm_sum]
  have hterm : ∀ t : Mat2StarRepIndex, (∫ g, F t g ∂gl2Haar) =
      ((t.1.1 * t.1.2.2 : ℕ) : ℂ) ^ (-(w - 1 / 2 + 1 / 2)) *
        (Complex.Gammaℝ w * Complex.Gammaℝ (w - 1)) := fun t ↦ by
    dsimp only [F]; rw [integral_const_mul,
      integral_mul_right_eq_self (gaussianGLIntegrand w) (mat2StarRepGL t), hG_val]; congr 2; ring
  simp_rw [hterm, tsum_mul_right, ← gl2Zeta_def]
/-- Integrability of $|\det x|^w\,\Theta^*(x)$ under `gl2QuotientHaar` for $\mathrm{Re}(w) > 2$. -/
theorem integrable_gl2ZetaQuotientIntegral {w : ℂ} (hw : 2 < w.re) :
    Integrable (fun x : GL (Fin 2) ℝ ⧸ gl2ZSubgroup ↦
      ((quotientAbsDet x : ℝ) : ℂ) ^ w * quotientThetaStar x) gl2QuotientHaar := by
  rw [← automorphize_unfoldedZetaIntegrand w, gl2QuotientHaar_def]
  exact QuotientGroup.integrable_automorphize isFundamentalDomain_gl2ZFundDomain
    (integrable_and_integral_unfoldedZetaIntegrand hw).1
private lemma completedRiemannZeta_eq_Gammaℝ_mul {z : ℂ} (hz_re : 0 < z.re) :
    completedRiemannZeta z = Complex.Gammaℝ z * riemannZeta z := by
  have hz : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hz_re; linarith
  rw [riemannZeta_def_of_ne_zero hz, mul_div_cancel₀ _ (Complex.Gammaℝ_ne_zero_of_re_pos hz_re)]
/-- Exact evaluation `gl2ZetaQuotientIntegral w = Λ(w) * Λ(w - 1)` for $\mathrm{Re}(w) > 2$. -/
theorem gl2ZetaQuotientIntegral_eq_completedRiemannZeta_mul {w : ℂ} (hw : 2 < w.re) :
    gl2ZetaQuotientIntegral w = completedRiemannZeta w * completedRiemannZeta (w - 1) := by
  obtain ⟨hint, hval⟩ := integrable_and_integral_unfoldedZetaIntegrand hw
  have hquot : gl2ZetaQuotientIntegral w = ∫ g, unfoldedZetaIntegrand w g ∂gl2Haar := by
    rw [gl2ZetaQuotientIntegral_def, ← automorphize_unfoldedZetaIntegrand w, gl2QuotientHaar_def]
    exact QuotientGroup.integral_automorphize isFundamentalDomain_gl2ZFundDomain hint
  rw [hquot, hval, gl2Zeta_eq_riemannZeta_mul (by simp; linarith),
    show w - 1 / 2 + 1 / 2 = w by ring, show w - 1 / 2 - 1 / 2 = w - 1 by ring,
    completedRiemannZeta_eq_Gammaℝ_mul (by linarith),
    completedRiemannZeta_eq_Gammaℝ_mul (by simp; linarith)]; ring
/-- Shifted evaluation at $s + 1/2$ for $\mathrm{Re}(s) > 3/2$, matching
$\xi^{\mathrm{GL}_2}(s \mid (-\imath/2, \imath/2)) = \Lambda(s - 1/2)\,\Lambda(s + 1/2)$. -/
theorem gl2ZetaQuotientIntegral_add_half {s : ℂ} (hs : 3 / 2 < s.re) :
    gl2ZetaQuotientIntegral (s + 1 / 2) = gl2CompletedZeta s (-Complex.I / 2) (Complex.I / 2) := by
  rw [gl2ZetaQuotientIntegral_eq_completedRiemannZeta_mul (by simp; linarith),
    gl2CompletedZeta_trivialRep, show s + 1 / 2 - 1 = s - 1 / 2 by ring, mul_comm]
/-- Meromorphic continuation $\Lambda(w)\,\Lambda(w - 1)$ of `gl2ZetaQuotientIntegral w`. -/
def unshiftedGL2CompletedZeta (w : ℂ) : ℂ :=
  completedRiemannZeta w * completedRiemannZeta (w - 1)
/-- Defining equation for `unshiftedGL2CompletedZeta`. -/
theorem unshiftedGL2CompletedZeta_def (w : ℂ) :
    unshiftedGL2CompletedZeta w = completedRiemannZeta w * completedRiemannZeta (w - 1) := by rfl
/-- On $\mathrm{Re}(w) > 2$, `gl2ZetaQuotientIntegral w` equals `unshiftedGL2CompletedZeta w`. -/
theorem gl2ZetaQuotientIntegral_eq_unshiftedGL2CompletedZeta {w : ℂ} (hw : 2 < w.re) :
    gl2ZetaQuotientIntegral w = unshiftedGL2CompletedZeta w :=
  gl2ZetaQuotientIntegral_eq_completedRiemannZeta_mul hw
/-- Functional equation $\Lambda(2 - w)\,\Lambda(1 - w) = \Lambda(w)\,\Lambda(w - 1)$ for
`unshiftedGL2CompletedZeta` (reflection $w \mapsto 2 - w$). -/
theorem unshiftedGL2CompletedZeta_two_sub (w : ℂ) :
    unshiftedGL2CompletedZeta (2 - w) = unshiftedGL2CompletedZeta w := by
  rw [unshiftedGL2CompletedZeta_def, unshiftedGL2CompletedZeta_def,
    show (2 - w : ℂ) - 1 = 1 - w by ring, show (2 - w : ℂ) = 1 - (w - 1) by ring,
    completedRiemannZeta_one_sub, completedRiemannZeta_one_sub, mul_comm]

private lemma completedRiemannZeta_two_eq : completedRiemannZeta 2 = ((Real.pi / 6 : ℝ) : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [completedRiemannZeta_eq_Gammaℝ_mul (by norm_num), Complex.Gammaℝ_def, riemannZeta_two,
    show -(2 : ℂ) / 2 = -1 by ring, show (2 : ℂ) / 2 = 1 by ring, Complex.cpow_neg_one,
    Complex.Gamma_one, mul_one]; push_cast; field_simp
private lemma completedRiemannZeta_four_eq :
    completedRiemannZeta 4 = ((Real.pi ^ 2 / 90 : ℝ) : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [completedRiemannZeta_eq_Gammaℝ_mul (by norm_num), Complex.Gammaℝ_def, riemannZeta_four,
    show -(4 : ℂ) / 2 = -((2 : ℕ) : ℂ) by norm_num, show (4 : ℂ) / 2 = 1 + 1 by norm_num,
    Complex.cpow_neg, Complex.cpow_natCast, Complex.Gamma_add_one 1 one_ne_zero, Complex.Gamma_one,
    one_mul, mul_one]; push_cast; field_simp
private lemma completedRiemannZeta_three_bounds :
    completedRiemannZeta 3 ≠ 0 ∧ completedRiemannZeta 3 ≠ completedRiemannZeta 2 := by
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hΓ3 : Complex.Gammaℝ 3 = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.Gammaℝ_def, show (3 : ℂ) / 2 = 1 / 2 + 1 by ring,
      Complex.Gamma_add_one (1 / 2) (by norm_num), Complex.Gamma_one_half_eq,
      mul_left_comm _ (1 / 2 : ℂ) _, ← Complex.cpow_add _ _ hpi_ne,
      show -(3 : ℂ) / 2 + 1 / 2 = -1 by ring, Complex.cpow_neg_one]; push_cast; field_simp
  let f3 : ℕ → ℝ := fun n ↦ 1 / (n : ℝ) ^ 3
  have hf3_le : ∀ n : ℕ, f3 n ≤ 1 / (n : ℝ) ^ 2 := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn; · simp [f3]
    exact one_div_le_one_div_of_le (by positivity)
      (by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn); nlinarith)
  have hf3_sum : Summable f3 :=
    Summable.of_nonneg_of_le (fun _ ↦ by dsimp [f3]; positivity) hf3_le hasSum_zeta_two.summable
  have hzeta3 : riemannZeta 3 = ((∑' n : ℕ, f3 n : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_cpow (by norm_num : 1 < (3 : ℂ).re), Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_; dsimp [f3]
    rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; push_cast; rfl
  have hc3 : completedRiemannZeta 3 = ((((2 * Real.pi)⁻¹ * ∑' n : ℕ, f3 n) : ℝ) : ℂ) := by
    rw [completedRiemannZeta_eq_Gammaℝ_mul (by norm_num), hΓ3, hzeta3, Complex.ofReal_mul]
  have hge1 : 1 ≤ ∑' n : ℕ, f3 n := by
    simpa [f3] using hf3_sum.le_tsum (1 : ℕ) fun _ _ ↦ by dsimp [f3]; positivity
  have hle_z2 := (Summable.tsum_le_tsum hf3_le hf3_sum hasSum_zeta_two.summable).trans_eq
    hasSum_zeta_two.tsum_eq
  have hpi_pos := Real.pi_pos
  refine ⟨by rw [hc3, ne_eq, Complex.ofReal_eq_zero]
             exact (mul_pos (inv_pos.mpr (by positivity)) (by linarith)).ne', ?_⟩
  rw [hc3, completedRiemannZeta_two_eq, ne_eq, Complex.ofReal_inj]; intro heq
  have hle : (2 * Real.pi)⁻¹ * ∑' n : ℕ, f3 n ≤ Real.pi / 12 :=
    (mul_le_mul_of_nonneg_left hle_z2 (inv_nonneg.mpr (by positivity))).trans_eq
      (by field_simp; ring)
  linarith

/-- Concrete convergent-regime witness at $w = 3$ showing `gl2ZetaQuotientIntegral 3` does not
equal `gl2CompletedZeta 3 0 0` ($\Lambda(3)^2$). -/
theorem gl2ZetaQuotientIntegral_three_ne_gl2CompletedZeta_zero :
    gl2ZetaQuotientIntegral 3 ≠ gl2CompletedZeta 3 0 0 := by
  obtain ⟨hc3_ne, hc3_ne2⟩ := completedRiemannZeta_three_bounds
  rw [gl2ZetaQuotientIntegral_eq_completedRiemannZeta_mul (by norm_num : 2 < (3 : ℂ).re),
    show (3 : ℂ) - 1 = 2 by norm_num, gl2CompletedZeta_zero, sq]
  exact fun h ↦ hc3_ne2 (mul_left_cancel₀ hc3_ne h).symm

/-- Concrete witness at $w = 3$ showing `unshiftedGL2CompletedZeta` is not invariant under
$w \mapsto 1 - w$. -/
theorem unshiftedGL2CompletedZeta_one_sub_three_ne :
    unshiftedGL2CompletedZeta (1 - 3) ≠ unshiftedGL2CompletedZeta 3 := by
  obtain ⟨hc3_ne, _⟩ := completedRiemannZeta_three_bounds
  rw [unshiftedGL2CompletedZeta_def, unshiftedGL2CompletedZeta_def,
    show (1 - 3 : ℂ) - 1 = 1 - 4 by norm_num, completedRiemannZeta_one_sub 3,
    completedRiemannZeta_one_sub 4, show (3 : ℂ) - 1 = 2 by norm_num]
  intro h; have h42 := mul_left_cancel₀ hc3_ne h
  rw [completedRiemannZeta_four_eq, completedRiemannZeta_two_eq, Complex.ofReal_inj] at h42
  nlinarith [Real.pi_pos, Real.pi_lt_four]

/-! ### 3. Domain splitting $\mathcal{H}_\le \sqcup \mathcal{H}_\ge$ and split zeta integral -/

/-- Lower determinant region $\mathcal{H}_\le = \{x \mid |\det x| \le 1\}$. -/
def quotientLeOne : Set (GL (Fin 2) ℝ ⧸ gl2ZSubgroup) := { x | quotientAbsDet x ≤ 1 }
/-- Defining equation for `quotientLeOne`. -/
theorem quotientLeOne_def :
    quotientLeOne = { x : GL (Fin 2) ℝ ⧸ gl2ZSubgroup | quotientAbsDet x ≤ 1 } := by rfl
/-- Membership characterization for `quotientLeOne`. -/
@[simp] theorem mem_quotientLeOne {x : GL (Fin 2) ℝ ⧸ gl2ZSubgroup} :
    x ∈ quotientLeOne ↔ quotientAbsDet x ≤ 1 := Iff.rfl
/-- Upper determinant region $\mathcal{H}_\ge = \{x \mid 1 \le |\det x|\}$. -/
def quotientGeOne : Set (GL (Fin 2) ℝ ⧸ gl2ZSubgroup) := { x | 1 ≤ quotientAbsDet x }
/-- Defining equation for `quotientGeOne`. -/
theorem quotientGeOne_def :
    quotientGeOne = { x : GL (Fin 2) ℝ ⧸ gl2ZSubgroup | 1 ≤ quotientAbsDet x } := by rfl
/-- Membership characterization for `quotientGeOne`. -/
@[simp] theorem mem_quotientGeOne {x : GL (Fin 2) ℝ ⧸ gl2ZSubgroup} :
    x ∈ quotientGeOne ↔ 1 ≤ quotientAbsDet x := Iff.rfl
/-- `quotientLeOne` is measurable. -/
theorem measurableSet_quotientLeOne : MeasurableSet quotientLeOne :=
  measurable_quotientAbsDet measurableSet_Iic
/-- `quotientGeOne` is measurable. -/
theorem measurableSet_quotientGeOne : MeasurableSet quotientGeOne :=
  measurable_quotientAbsDet measurableSet_Ici
/-- `quotientLeOne` and `quotientGeOne` cover `GL (Fin 2) ℝ ⧸ gl2ZSubgroup`. -/
theorem quotientLeOne_union_quotientGeOne : quotientLeOne ∪ quotientGeOne = Set.univ := by
  ext x; simp [le_total]
/-- `gramInvQuot` pulls `quotientLeOne` back to `quotientGeOne`. -/
theorem gramInvQuot_preimage_quotientLeOne : gramInvQuot ⁻¹' quotientLeOne = quotientGeOne := by
  ext x; simp only [Set.mem_preimage, mem_quotientLeOne, mem_quotientGeOne,
    quotientAbsDet_gramInvQuot, inv_le_one₀ (quotientAbsDet_pos x)]
/-- `gramInvQuot` pulls `quotientGeOne` back to `quotientLeOne`. -/
theorem gramInvQuot_preimage_quotientGeOne : gramInvQuot ⁻¹' quotientGeOne = quotientLeOne := by
  ext x; simp only [Set.mem_preimage, mem_quotientGeOne, mem_quotientLeOne,
    quotientAbsDet_gramInvQuot, one_le_inv₀ (quotientAbsDet_pos x)]
private lemma abs_det_orthogonal_eq_one {k : GL (Fin 2) ℝ}
    (hk : (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ) :
    |(k : Matrix (Fin 2) (Fin 2) ℝ).det| = 1 := by
  rw [Matrix.mem_orthogonalGroup_iff'] at hk
  have hsq : |(k : Matrix (Fin 2) (Fin 2) ℝ).det| ^ 2 = 1 := by
    rw [sq_abs, sq, ← Matrix.det_transpose ((k : Matrix (Fin 2) (Fin 2) ℝ))]
    conv_lhs => rhs; rw [Matrix.det_transpose]
    rw [← Matrix.det_mul, hk, Matrix.det_one]
  nlinarith [abs_nonneg (k : Matrix (Fin 2) (Fin 2) ℝ).det]

/-- The boundary locus $\{x \mid |\det x| = 1\}$ has `gl2QuotientHaar`-measure zero. -/
theorem measure_quotientAbsDet_eq_one : gl2QuotientHaar { x | quotientAbsDet x = 1 } = 0 := by
  let S : Set (GL (Fin 2) ℝ) := { g | |(g : Matrix (Fin 2) (Fin 2) ℝ).det| = 1 }
  have hS : MeasurableSet S := (continuous_abs.comp
    (Continuous.matrix_det Units.continuous_val)).measurable (measurableSet_singleton 1)
  have hle : gl2QuotientHaar { x | quotientAbsDet x = 1 } ≤ gl2Haar S := by
    rw [gl2QuotientHaar_def, show { x : GL (Fin 2) ℝ ⧸ gl2ZSubgroup | quotientAbsDet x = 1 } =
      quotientAbsDet ⁻¹' {1} from rfl, QuotientGroup.quotientMeasure_apply
        (measurable_quotientAbsDet (measurableSet_singleton 1))]
    exact measure_mono fun g hg ↦ by simpa [S] using hg.1
  refine nonpos_iff_eq_zero.mp (hle.trans_eq ?_)
  rw [← lintegral_indicator_one hS,
    lintegral_gl2Haar_of_left_orthogonal_upper (measurable_one.indicator hS) fun k g hk ↦ by
      simp only [Set.indicator_apply, S, Set.mem_ofPred_eq, Pi.one_apply, Units.val_mul,
        Matrix.det_mul, abs_mul, abs_det_orthogonal_eq_one hk, one_mul],
    setLIntegral_congr_fun measurableSet_Ioi fun a₁ (ha₁ : 0 < a₁) ↦ ?_, lintegral_zero]
  have hae : ∀ᵐ a₂ ∂volume.restrict (Ioi (0 : ℝ)), a₂ ≠ a₁⁻¹ := by
    rw [ae_iff]; exact nonpos_iff_eq_zero.mp (((measure_mono fun _ h ↦ not_not.mp h).trans
      (Measure.restrict_apply_le _ _)).trans_eq (measure_singleton a₁⁻¹))
  have hzero : (fun a₂ : ℝ ↦ ∫⁻ x : ℝ,
      ENNReal.ofReal (4 * a₂ ^ (-2 : ℝ)) * S.indicator 1 (upperBorelGL a₁ a₂ x)) =ᵐ[
        volume.restrict (Ioi (0 : ℝ))] (fun _ ↦ 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hae] with a₂ (ha₂ : 0 < a₂) ha₂_ne
    have hind : ∀ x : ℝ, S.indicator (1 : GL (Fin 2) ℝ → ℝ≥0∞) (upperBorelGL a₁ a₂ x) = 0 :=
      fun x ↦ Set.indicator_of_notMem (by
        simp only [S, Set.mem_ofPred_eq, upperBorelGL_coe_of_pos ha₁ ha₂, Matrix.det_fin_two_of,
          mul_zero, sub_zero, abs_of_pos (mul_pos ha₁ ha₂)]
        exact fun h1 ↦ ha₂_ne (eq_inv_of_mul_eq_one_right h1)) _
    simp [hind]
  rw [lintegral_congr_ae hzero, lintegral_zero]
/-- `quotientLeOne` and `quotientGeOne` are almost-everywhere disjoint under `gl2QuotientHaar`. -/
theorem aedisjoint_quotientLeOne_quotientGeOne :
    AEDisjoint gl2QuotientHaar quotientLeOne quotientGeOne := by
  change gl2QuotientHaar (quotientLeOne ∩ quotientGeOne) = 0
  rw [show quotientLeOne ∩ quotientGeOne = { x | quotientAbsDet x = 1 } by
    ext x; simp [le_antisymm_iff]]; exact measure_quotientAbsDet_eq_one
/-- Any `gl2QuotientHaar`-integrable function splits additively across `quotientLeOne` and
`quotientGeOne`. -/
theorem integral_eq_add_quotientLeOne_quotientGeOne
    {f : GL (Fin 2) ℝ ⧸ gl2ZSubgroup → ℂ} (hf : Integrable f gl2QuotientHaar) :
    ∫ x, f x ∂gl2QuotientHaar = (∫ x in quotientLeOne, f x ∂gl2QuotientHaar) +
      ∫ x in quotientGeOne, f x ∂gl2QuotientHaar := by
  have hnull : ∀ᵐ x ∂gl2QuotientHaar, x ∉ quotientLeOne ∩ quotientGeOne := by
    rw [ae_iff, show {a | ¬a ∉ quotientLeOne ∩ quotientGeOne} = quotientLeOne ∩ quotientGeOne by
      ext x; simp]; exact aedisjoint_quotientLeOne_quotientGeOne
  have hae : f =ᵐ[gl2QuotientHaar]
      fun x ↦ quotientLeOne.indicator f x + quotientGeOne.indicator f x := by
    filter_upwards [hnull] with x hx; rcases le_total (quotientAbsDet x) 1 with hle | hge
    · simp [hle, mem_quotientGeOne.mp.mt fun hg ↦ hx ⟨hle, hg⟩]
    · simp [mem_quotientLeOne.mp.mt fun hl ↦ hx ⟨hl, hge⟩, hge]
  rw [integral_congr_ae hae, integral_add
    ((integrable_indicator_iff measurableSet_quotientLeOne).mpr hf.integrableOn)
    ((integrable_indicator_iff measurableSet_quotientGeOne).mpr hf.integrableOn),
    integral_indicator measurableSet_quotientLeOne, integral_indicator measurableSet_quotientGeOne]
/-- For every $w \in \mathbb{C}$, $|\det x|^w\,\Theta^*(x)$ is integrable on `quotientGeOne`. -/
theorem integrableOn_quotientGeOne_thetaStar (w : ℂ) :
    IntegrableOn (fun x : GL (Fin 2) ℝ ⧸ gl2ZSubgroup ↦
      ((quotientAbsDet x : ℝ) : ℂ) ^ w * quotientThetaStar x) quotientGeOne gl2QuotientHaar := by
  set M : ℝ := max w.re 3
  have hM2 : 2 < ((M : ℂ)).re := by
    rw [Complex.ofReal_re]; exact lt_of_lt_of_le (by norm_num) (le_max_right w.re 3)
  refine Integrable.mono' (integrable_gl2ZetaQuotientIntegral hM2).norm.integrableOn
    (((Complex.continuous_ofReal.measurable.comp measurable_quotientAbsDet).pow_const w).mul
      measurable_quotientThetaStar).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_quotientGeOne] with x hx
  have hpos := quotientAbsDet_pos x
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hpos,
    Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hx (le_max_left w.re 3)) (norm_nonneg _)
private lemma setIntegral_quotientLeOne_eq_quotientGeOne
    (f : GL (Fin 2) ℝ ⧸ gl2ZSubgroup → ℂ) :
    (IntegrableOn f quotientLeOne gl2QuotientHaar ↔
      IntegrableOn (fun x ↦ f (gramInvQuot x)) quotientGeOne gl2QuotientHaar) ∧
    (∫ y in quotientLeOne, f y ∂gl2QuotientHaar) =
      ∫ x in quotientGeOne, f (gramInvQuot x) ∂gl2QuotientHaar := by
  let e : (GL (Fin 2) ℝ ⧸ gl2ZSubgroup) ≃ᵐ (GL (Fin 2) ℝ ⧸ gl2ZSubgroup) :=
    ⟨gramInvQuot, measurable_gramInvQuot, by rw [gramInvQuot_symm]; exact measurable_gramInvQuot⟩
  have hmp : MeasurePreserving e gl2QuotientHaar gl2QuotientHaar := measurePreserving_gramInvQuot
  have hind : (quotientLeOne.indicator f) ∘ e =
      quotientGeOne.indicator (fun x ↦ f (gramInvQuot x)) := by
    ext x; by_cases hx : x ∈ quotientGeOne
    · simp [Function.comp_apply, e, hx,
        show gramInvQuot x ∈ quotientLeOne by rwa [← gramInvQuot_preimage_quotientLeOne] at hx]
    · simp [Function.comp_apply, e, hx,
        show gramInvQuot x ∉ quotientLeOne by rwa [← gramInvQuot_preimage_quotientLeOne] at hx]
  exact ⟨by rw [← integrable_indicator_iff measurableSet_quotientLeOne,
      ← integrable_indicator_iff measurableSet_quotientGeOne,
      ← hmp.integrable_comp_emb e.measurableEmbedding, hind],
    by rw [← integral_indicator measurableSet_quotientLeOne,
      ← integral_indicator measurableSet_quotientGeOne,
      ← hmp.integral_comp e.measurableEmbedding (quotientLeOne.indicator f)]
       exact congrArg (fun g ↦ ∫ x, g x ∂gl2QuotientHaar) hind⟩
private lemma gramInvQuot_thetaStar_decomp (w : ℂ) (x : GL (Fin 2) ℝ ⧸ gl2ZSubgroup) :
    ((quotientAbsDet (gramInvQuot x) : ℝ) : ℂ) ^ w * quotientThetaStar (gramInvQuot x) =
      ((quotientAbsDet x : ℝ) : ℂ) ^ (2 - w) * quotientThetaStar x +
        (((quotientAbsDet x : ℝ) : ℂ) ^ (2 - w) * quotientThetaSingular x -
          ((quotientAbsDet x : ℝ) : ℂ) ^ (-w) * quotientThetaSingular (gramInvQuot x)) := by
  set d : ℝ := quotientAbsDet x; have hd_pos : 0 < d := quotientAbsDet_pos x
  have hpow_inv : ((quotientAbsDet (gramInvQuot x) : ℝ) : ℂ) ^ w = (d : ℂ) ^ (-w) := by
    rw [quotientAbsDet_gramInvQuot, Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg hd_pos.le,
      ← Complex.cpow_neg]
  have hpow_two : (d : ℂ) ^ (-w) * ((d : ℝ) ^ 2 : ℂ) = (d : ℂ) ^ (2 - w) := by
    rw [← Complex.cpow_natCast (d : ℂ) 2,
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hd_pos.ne')]; congr 1; push_cast; ring
  rw [hpow_inv, quotientThetaStar_eq_sub (gramInvQuot x), quotientTheta_gramInvQuot,
    quotientTheta_eq_add x, mul_sub, ← mul_assoc, hpow_two, mul_add]; ring
/-- For $\mathrm{Re}(w) > 2$, $|\det x|^{2 - w}\,\Xi(x) - |\det x|^{-w}\,\Xi(J(x))$ is integrable on
`quotientGeOne`. -/
theorem integrableOn_quotientGeOne_singular_diff {w : ℂ} (hw : 2 < w.re) :
    IntegrableOn (fun x : GL (Fin 2) ℝ ⧸ gl2ZSubgroup ↦
      ((quotientAbsDet x : ℝ) : ℂ) ^ (2 - w) * quotientThetaSingular x -
        ((quotientAbsDet x : ℝ) : ℂ) ^ (-w) * quotientThetaSingular (gramInvQuot x))
      quotientGeOne gl2QuotientHaar := by
  have hpull := (setIntegral_quotientLeOne_eq_quotientGeOne (fun x ↦
    ((quotientAbsDet x : ℝ) : ℂ) ^ w * quotientThetaStar x)).1.mp
    (integrable_gl2ZetaQuotientIntegral hw).integrableOn
  refine (hpull.sub (integrableOn_quotientGeOne_thetaStar (2 - w))).congr_fun (fun x _ ↦ ?_)
    measurableSet_quotientGeOne
  dsimp only [Pi.sub_apply]; linear_combination gramInvQuot_thetaStar_decomp w x
/-- Convergent Riemann--Godement--Jacquet split-integral representation of
`gl2ZetaQuotientIntegral w` over `quotientGeOne` for $\mathrm{Re}(w) > 2$. -/
theorem gl2ZetaQuotientIntegral_eq_split_quotientGeOne {w : ℂ} (hw : 2 < w.re) :
    gl2ZetaQuotientIntegral w =
      (∫ x in quotientGeOne,
        (((quotientAbsDet x : ℝ) : ℂ) ^ w + ((quotientAbsDet x : ℝ) : ℂ) ^ (2 - w)) *
          quotientThetaStar x ∂gl2QuotientHaar) +
      ∫ x in quotientGeOne,
        (((quotientAbsDet x : ℝ) : ℂ) ^ (2 - w) * quotientThetaSingular x -
          ((quotientAbsDet x : ℝ) : ℂ) ^ (-w) *
            quotientThetaSingular (gramInvQuot x)) ∂gl2QuotientHaar := by
  rw [gl2ZetaQuotientIntegral_def,
    integral_eq_add_quotientLeOne_quotientGeOne (integrable_gl2ZetaQuotientIntegral hw),
    (setIntegral_quotientLeOne_eq_quotientGeOne _).2]
  simp_rw [gramInvQuot_thetaStar_decomp w, add_mul]
  rw [integral_add (integrableOn_quotientGeOne_thetaStar (2 - w))
      (integrableOn_quotientGeOne_singular_diff hw),
    integral_add (integrableOn_quotientGeOne_thetaStar w)
      (integrableOn_quotientGeOne_thetaStar (2 - w))]; ring
/-- Shifted split-integral representation of $\xi^{\mathrm{GL}_2}(s \mid (-\imath/2, \imath/2))$ on
`quotientGeOne` for $\mathrm{Re}(s) > 3/2$, with $(s \leftrightarrow 1 - s)$-even $\Theta^*$
kernel. -/
theorem gl2CompletedZeta_trivialRep_eq_split_quotientGeOne {s : ℂ} (hs : 3 / 2 < s.re) :
    gl2CompletedZeta s (-Complex.I / 2) (Complex.I / 2) =
      (∫ x in quotientGeOne,
        (((quotientAbsDet x : ℝ) : ℂ) ^ (s + 1 / 2) +
          ((quotientAbsDet x : ℝ) : ℂ) ^ ((1 - s) + 1 / 2)) *
          quotientThetaStar x ∂gl2QuotientHaar) +
      ∫ x in quotientGeOne,
        (((quotientAbsDet x : ℝ) : ℂ) ^ ((1 - s) + 1 / 2) * quotientThetaSingular x -
          ((quotientAbsDet x : ℝ) : ℂ) ^ (-(s + 1 / 2)) *
            quotientThetaSingular (gramInvQuot x)) ∂gl2QuotientHaar := by
  rw [← gl2ZetaQuotientIntegral_add_half hs,
    gl2ZetaQuotientIntegral_eq_split_quotientGeOne (by simp; linarith),
    show (2 : ℂ) - (s + 1 / 2) = (1 - s) + 1 / 2 by ring]

/-! ### 4. Singular-orbit Iwasawa boundary integrals and cusp divergence -/

private lemma hasDerivAt_neg_inv_two_pi_exp (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -(2 * Real.pi)⁻¹ * Real.exp (-Real.pi * t ^ 2))
      (x * Real.exp (-Real.pi * x ^ 2)) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ -Real.pi * t ^ 2) (-Real.pi * (2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_mul (-Real.pi)
  refine ((hd.exp).const_mul (-(2 * Real.pi)⁻¹)).congr_deriv ?_
  have hpi := Real.pi_ne_zero; field_simp
private lemma cexp_neg_pi_sq_eq (x : ℝ) :
    (x : ℂ) * Complex.exp (-(Real.pi : ℂ) * x ^ 2) =
      RCLike.ofReal (K := ℂ) (x * Real.exp (-Real.pi * x ^ 2)) := by
  change _ = ((x * Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ)
  rw [Complex.ofReal_mul, Complex.ofReal_exp]; congr 2; push_cast; ring
private lemma integral_Ioi_mul_cexp_neg_pi_sq :
    (∫ a₂ in Ioi (0 : ℝ), (a₂ : ℂ) * Complex.exp (-(Real.pi : ℂ) * a₂ ^ 2)) =
      1 / (2 * (Real.pi : ℂ)) := by
  simp_rw [cexp_neg_pi_sq_eq]; rw [integral_ofReal]
  have htend : Tendsto (fun t : ℝ ↦ -(2 * Real.pi)⁻¹ * Real.exp (-Real.pi * t ^ 2)) atTop
      (𝓝 0) := by
    rw [show (0 : ℝ) = -(2 * Real.pi)⁻¹ * 0 by ring]
    exact Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr Real.pi_pos)
        (tendsto_pow_atTop (by norm_num))))
  have hreal : (∫ x in Ioi (0 : ℝ), x * Real.exp (-Real.pi * x ^ 2)) = (2 * Real.pi)⁻¹ := by
    simpa using integral_Ioi_of_hasDerivAt_of_nonneg
      (hasDerivAt_neg_inv_two_pi_exp 0).continuousAt.continuousWithinAt
      (fun x _ ↦ hasDerivAt_neg_inv_two_pi_exp x)
      (fun _ hx ↦ mul_nonneg (le_of_lt hx) (Real.exp_pos _).le) htend
  rw [hreal]; change (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = _; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
private lemma integral_Ioo_one_mul_cexp_neg_pi_sq :
    (∫ a₂ in Ioo (0 : ℝ) 1, (a₂ : ℂ) * Complex.exp (-(Real.pi : ℂ) * a₂ ^ 2)) =
      (1 - Complex.exp (-(Real.pi : ℂ))) / (2 * (Real.pi : ℂ)) := by
  simp_rw [cexp_neg_pi_sq_eq]
  rw [integral_ofReal, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_neg_inv_two_pi_exp x)
      ((continuous_id.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_pow 2)))).intervalIntegrable 0 1)]
  change ((-(2 * Real.pi)⁻¹ * Real.exp (-Real.pi * 1 ^ 2) -
      -(2 * Real.pi)⁻¹ * Real.exp (-Real.pi * 0 ^ 2) : ℝ) : ℂ) = _
  simp only [one_pow, zero_pow (by norm_num : 2 ≠ 0), mul_one, mul_zero, Real.exp_zero]
  push_cast [Complex.ofReal_exp]; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]; ring
private lemma orbitII_integrand_factor {a₂ : ℝ} (ha₂ : 0 < a₂) (u v c : ℂ) (huv : u + v = 1) :
    (a₂ : ℂ) ^ u * Complex.exp (-(Real.pi : ℂ) * a₂ ^ 2) * ((a₂ : ℂ) ^ v * c⁻¹) =
      c⁻¹ * ((a₂ : ℂ) * Complex.exp (-(Real.pi : ℂ) * a₂ ^ 2)) := by
  have hpow : (a₂ : ℂ) ^ u * (a₂ : ℂ) ^ v = (a₂ : ℂ) := by
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ha₂.ne'), huv, Complex.cpow_one]
  calc (a₂ : ℂ) ^ u * Complex.exp (-(Real.pi : ℂ) * a₂ ^ 2) * ((a₂ : ℂ) ^ v * c⁻¹)
      = c⁻¹ * (((a₂ : ℂ) ^ u * (a₂ : ℂ) ^ v) * Complex.exp (-(Real.pi : ℂ) * a₂ ^ 2)) := by ring
    _ = _ := by rw [hpow]
private lemma orbitII_le_one_integrand_eq {s : ℂ} (hs : 1 < s.re) {a₂ : ℝ} (ha₂ : 0 < a₂) :
    (a₂ : ℂ) ^ s * Complex.exp (-(Real.pi : ℂ) * a₂ ^ 2) *
      (∫ a₁ in Ioo (0 : ℝ) a₂⁻¹, (a₁ : ℂ) ^ (s - 2)) =
      (s - 1)⁻¹ * ((a₂ : ℂ) * Complex.exp (-(Real.pi : ℂ) * a₂ ^ 2)) := by
  have hs1 : s - 1 ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; simp at this; linarith
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (inv_pos.mpr ha₂).le,
    integral_cpow (Or.inl (by simp; linarith)), show s - 2 + 1 = s - 1 by ring,
    Complex.ofReal_zero, Complex.zero_cpow hs1, sub_zero, Complex.ofReal_inv,
    Complex.inv_cpow_ofReal_nonneg ha₂.le, ← Complex.cpow_neg, show -(s - 1) = 1 - s by ring,
    div_eq_mul_inv]
  exact orbitII_integrand_factor ha₂ s (1 - s) (s - 1) (by ring)
/-- Orbit II Iwasawa integral on $\{(a_1, a_2) \in \mathbb{R}_+^2 \mid a_1 a_2 \le 1\}$: for
$\mathrm{Re}(s) > 1$, integrating $a_1$ over $(0, a_2^{-1})$ and $a_2$ over $(0, \infty)$ gives
$\frac{1}{2\pi(s - 1)}$. -/
theorem orbitII_iwasawa_le_one {s : ℂ} (hs : 1 < s.re) :
    (∫ a₂ in Ioi (0 : ℝ), (a₂ : ℂ) ^ s * Complex.exp (-(Real.pi : ℂ) * a₂ ^ 2) *
      (∫ a₁ in Ioo (0 : ℝ) a₂⁻¹, (a₁ : ℂ) ^ (s - 2))) = 1 / (2 * (Real.pi : ℂ) * (s - 1)) := by
  have hs1 : s - 1 ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; simp at this; linarith
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [setIntegral_congr_fun measurableSet_Ioi fun _ ha₂ ↦ orbitII_le_one_integrand_eq hs ha₂,
    integral_const_mul, integral_Ioi_mul_cexp_neg_pi_sq]; field_simp
/-- Truncating the outer $a_2$-integral in `orbitII_iwasawa_le_one` from $(0, \infty)$ to $(0, 1)$
yields $\frac{1 - e^{-\pi}}{2\pi(s - 1)} \ne \frac{1}{2\pi(s - 1)}$ for $\mathrm{Re}(s) > 1$. -/
theorem orbitII_truncated_Ioo_ne_full {s : ℂ} (hs : 1 < s.re) :
    (∫ a₂ in Ioo (0 : ℝ) 1, (a₂ : ℂ) ^ s * Complex.exp (-(Real.pi : ℂ) * a₂ ^ 2) *
      (∫ a₁ in Ioo (0 : ℝ) a₂⁻¹, (a₁ : ℂ) ^ (s - 2))) =
      (1 - Complex.exp (-(Real.pi : ℂ))) / (2 * (Real.pi : ℂ) * (s - 1)) ∧
    (1 - Complex.exp (-(Real.pi : ℂ))) / (2 * (Real.pi : ℂ) * (s - 1)) ≠
      1 / (2 * (Real.pi : ℂ) * (s - 1)) := by
  have hs1 : s - 1 ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; simp at this; linarith
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  refine ⟨by rw [setIntegral_congr_fun measurableSet_Ioo fun _ ha₂ ↦
      orbitII_le_one_integrand_eq hs ha₂.1, integral_const_mul,
      integral_Ioo_one_mul_cexp_neg_pi_sq]; field_simp, fun heq ↦ ?_⟩
  have hnum := (div_left_inj₀ (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hs1)).mp heq
  exact Complex.exp_ne_zero (-(Real.pi : ℂ)) (by linear_combination -hnum)
/-- Orbit II Iwasawa integral on $\{(a_1, a_2) \in \mathbb{R}_+^2 \mid a_1 a_2 \ge 1\}$: for
$\mathrm{Re}(\tilde{s}) < 1$, integrating $a_1$ over $(a_2^{-1}, \infty)$ and $a_2$ over
$(0, \infty)$ gives $\frac{1}{2\pi(1 - \tilde{s})}$. -/
theorem orbitII_iwasawa_ge_one {sTilde : ℂ} (hsTilde : sTilde.re < 1) :
    (∫ a₂ in Ioi (0 : ℝ), (a₂ : ℂ) ^ sTilde * Complex.exp (-(Real.pi : ℂ) * a₂ ^ 2) *
      (∫ a₁ in Ioi a₂⁻¹, (a₁ : ℂ) ^ (sTilde - 2))) = 1 / (2 * (Real.pi : ℂ) * (1 - sTilde)) := by
  have hs1 : 1 - sTilde ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; simp at this; linarith
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcongr : ∀ a₂ ∈ Ioi (0 : ℝ), (a₂ : ℂ) ^ sTilde * Complex.exp (-(Real.pi : ℂ) * a₂ ^ 2) *
      (∫ a₁ in Ioi a₂⁻¹, (a₁ : ℂ) ^ (sTilde - 2)) =
      (1 - sTilde)⁻¹ * ((a₂ : ℂ) * Complex.exp (-(Real.pi : ℂ) * a₂ ^ 2)) :=
    fun a₂ (ha₂ : 0 < a₂) ↦ by
      rw [integral_Ioi_cpow_of_lt (by simp; linarith) (inv_pos.mpr ha₂),
        show sTilde - 2 + 1 = -(1 - sTilde) by ring, Complex.ofReal_inv,
        Complex.inv_cpow_ofReal_nonneg ha₂.le, ← Complex.cpow_neg, neg_neg, neg_div_neg_eq,
        div_eq_mul_inv]
      exact orbitII_integrand_factor ha₂ sTilde (1 - sTilde) (1 - sTilde) (by ring)
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_Ioi_mul_cexp_neg_pi_sq]; field_simp
private lemma summable_orbitI_term {a₁ : ℝ} (ha₁ : 0 < a₁) :
    Summable fun p : ℕ+ × ℤ ↦
      Real.exp (-Real.pi * (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * a₁ ^ 2)) := by
  have hlat := (summable_lattice2DTheta_term
    ((Matrix.PosDef.one (n := Fin 2) (R := ℝ)).smul (sq_pos_of_pos ha₁))).norm
  let emb : ℕ+ × ℤ → (Fin 2 → ℤ) := fun p ↦ ![((p.1 : ℕ) : ℤ), p.2]
  have hemb : Function.Injective emb := fun _ _ h ↦
    Prod.ext (PNat.coe_injective (Int.ofNat.inj (congr_fun h 0))) (congr_fun h 1)
  refine (hlat.comp_injective hemb).congr fun p ↦ ?_
  simp only [Function.comp_apply, emb, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Complex.norm_exp, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ite_true, zero_ne_one,
    one_ne_zero, ite_false, mul_one, mul_zero, Int.cast_natCast,
    ← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.ofReal_re]; ring_nf
private lemma lintegral_orbitI_single_ge {R : ℝ} (hR : 1 ≤ R) :
    ENNReal.ofReal (Real.exp (-Real.pi) / (4 * R)) ≤
      ∫⁻ a₁ in Ioo (0 : ℝ) 1, ENNReal.ofReal (a₁ * Real.exp (-Real.pi * (R * a₁ ^ 2))) := by
  have hR_pos : 0 < R := by linarith
  have hsR_ge1 := Real.one_le_sqrt.mpr hR; have hsR_pos : 0 < Real.sqrt R := by linarith
  set c : ℝ := 1 / (2 * Real.sqrt R); set d : ℝ := 1 / Real.sqrt R
  have hd_pos : 0 < d := by positivity
  have hsub : Ioo c d ⊆ Ioo (0 : ℝ) 1 := fun x hx ↦
    ⟨lt_trans (by positivity) hx.1, lt_of_lt_of_le hx.2 (div_le_one_of_le₀ hsR_ge1 hsR_pos.le)⟩
  have hmono : ∀ x ∈ Ioo c d, ENNReal.ofReal (c * Real.exp (-Real.pi)) ≤
      ENNReal.ofReal (x * Real.exp (-Real.pi * (R * x ^ 2))) := fun x hx ↦ by
    have hx_pos : 0 < x := lt_trans (by positivity) hx.1
    have hRx2 : R * x ^ 2 ≤ 1 :=
      (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hx.2.le) hR_pos.le).trans_eq
        (by rw [one_div_pow, Real.sq_sqrt hR_pos.le, mul_one_div_cancel hR_pos.ne'])
    exact ENNReal.ofReal_le_ofReal (mul_le_mul hx.1.le
      (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) (Real.exp_pos _).le hx_pos.le)
  calc ENNReal.ofReal (Real.exp (-Real.pi) / (4 * R))
      = ENNReal.ofReal (c * Real.exp (-Real.pi)) * volume (Ioo c d) := by
        rw [Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp [c, d]
        have hsq := Real.sq_sqrt hR_pos.le; field_simp; rw [hsq]; ring
    _ = ∫⁻ _ in Ioo c d, ENNReal.ofReal (c * Real.exp (-Real.pi)) := by rw [setLIntegral_const]
    _ ≤ _ := (setLIntegral_mono' measurableSet_Ioo hmono).trans (lintegral_mono_set hsub)

/-- Divergence of the decoupled singular-orbit Iwasawa cusp integral:
$\int_0^1 a_1 \sum_{a \in \mathbb{Z}_+,\, b \in \mathbb{Z}} \exp(-\pi (a^2 + b^2) a_1^2)\,
\mathrm{d}a_1 = +\infty$. -/
theorem lintegral_orbitI_z10_eq_top :
    (∫⁻ a₁ in Ioo (0 : ℝ) 1, ENNReal.ofReal (a₁ * ∑' p : ℕ+ × ℤ,
      Real.exp (-Real.pi * (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * a₁ ^ 2)))) = ⊤ := by
  let G : ℕ+ × ℤ → ℝ≥0∞ := fun p ↦ ∫⁻ a₁ in Ioo (0 : ℝ) 1,
    ENNReal.ofReal (a₁ * Real.exp (-Real.pi * (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * a₁ ^ 2)))
  have hrew : (∫⁻ a₁ in Ioo (0 : ℝ) 1, ENNReal.ofReal (a₁ * ∑' p : ℕ+ × ℤ,
      Real.exp (-Real.pi * (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * a₁ ^ 2)))) = ∑' p, G p := by
    rw [setLIntegral_congr_fun measurableSet_Ioo fun a₁ ha₁ ↦ by
      rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg ha₁.1.le
        (Real.exp_pos _).le) ((summable_orbitI_term ha₁.1).mul_left a₁)]]
    exact lintegral_tsum fun _ ↦ (continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.mul (continuous_pow 2))))).measurable.ennreal_ofReal.aemeasurable
  rw [hrew, tsum_prod']; by_contra hne
  have hrow : ∀ n : ℕ, ENNReal.ofReal ((Real.exp (-Real.pi) / 8) * (n + 1 : ℝ)⁻¹) ≤
      ∑' b : ℤ, G (⟨n + 1, n.succ_pos⟩, b) := fun n ↦ by
    refine le_trans ?_ (sum_le_tsum ((Finset.range (n + 1)).map ⟨Nat.cast, Nat.cast_injective⟩))
    rw [Finset.sum_map]
    calc ENNReal.ofReal ((Real.exp (-Real.pi) / 8) * (n + 1 : ℝ)⁻¹)
        = ∑ _ ∈ Finset.range (n + 1),
            ENNReal.ofReal (Real.exp (-Real.pi) / (8 * (n + 1 : ℝ) ^ 2)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity)]; congr 1; push_cast; field_simp
      _ ≤ _ := Finset.sum_le_sum fun b hb ↦ by
          change _ ≤ ∫⁻ a₁ in Ioo (0 : ℝ) 1, ENNReal.ofReal (a₁ * Real.exp
            (-Real.pi * ((((n + 1 : ℕ) : ℝ) ^ 2 + ((b : ℤ) : ℝ) ^ 2) * a₁ ^ 2)))
          have hb_le : (b : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast (Finset.mem_range.mp hb).le
          have hR1 : 1 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 + ((b : ℤ) : ℝ) ^ 2 := by
            push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
          have hR2 : ((n + 1 : ℕ) : ℝ) ^ 2 + ((b : ℤ) : ℝ) ^ 2 ≤ 2 * (n + 1 : ℝ) ^ 2 := by
            push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) b]
          exact (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (Real.exp_pos _).le
            (by positivity) (by linarith))).trans (lintegral_orbitI_single_ge hR1)
  have hsum_inv : Summable fun n : ℕ ↦ (n + 1 : ℝ)⁻¹ := by
    refine summable_of_sum_range_le (fun _ ↦ by positivity)
      (c := (∑' a : ℕ+, ∑' b : ℤ, G (a, b)).toReal / (Real.exp (-Real.pi) / 8)) fun N ↦ ?_
    let e : ℕ ↪ ℕ+ := ⟨fun n ↦ ⟨n + 1, n.succ_pos⟩, fun _ _ h ↦ Nat.succ.inj (congrArg PNat.val h)⟩
    have hmap := (Finset.sum_map (Finset.range N) e fun a : ℕ+ ↦ ∑' b : ℤ, G (a, b)).symm
    have hN : ENNReal.ofReal ((Real.exp (-Real.pi) / 8) * ∑ n ∈ Finset.range N, (n + 1 : ℝ)⁻¹) ≤
        ∑' a : ℕ+, ∑' b : ℤ, G (a, b) := by
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
      exact (Finset.sum_le_sum fun n _ ↦ hrow n).trans (hmap.trans_le (sum_le_tsum _))
    have hle := ENNReal.toReal_mono hne hN
    rw [ENNReal.toReal_ofReal (by positivity)] at hle; exact (le_div_iff₀' (by positivity)).mpr hle
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ)⁻¹) 1).mp
    (hsum_inv.congr fun n ↦ by push_cast; rfl))

end HeckeBaxter
end Papers.arxiv_2507_09979
