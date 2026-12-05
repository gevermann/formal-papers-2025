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

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# $GL_1$-Automorphic Forms and Global Hecke-Baxter Operator (arXiv:2507.09979, Section 2)

Formalization of Section 2 of Anton A. Gerasimov, Dmitry R. Lebedev, and Sergey V. Oblezin,
*Global $GL_2$ Hecke-Baxter operator* (`HBGL2Qv2.tex`,
lines 514–968, `arXiv:2507.09979v2`), under standard Lean axioms.

The $GL_1$-automorphic functions on $GL_1(\mathbb{Z}) \backslash GL_1(\mathbb{R}) / O_1$ are
modeled as $\mu_2$-invariant functions on $\mathbb{R}^*$, equipped with the unsigned Haar
measure $\mathrm{d}y / |y|$ on $\mathbb{R}^*$.

## Main declarations

- **Principal series matrix elements ($GL_1$ Eisenstein functions)**:
  `HeckeBaxter.gl1Eisenstein`, `HeckeBaxter.gl1Eisenstein_neg`, `HeckeBaxter.gl1Eisenstein_mul`,
  `HeckeBaxter.gl1Eisenstein_neg_inv`, `HeckeBaxter.gl1Eisenstein_ne_zero`,
  `HeckeBaxter.norm_gl1Eisenstein`.
- **Hecke operators and discrete / Archimedean / global Hecke-Baxter operators**:
  `HeckeBaxter.gl1HeckeRatOp`, `HeckeBaxter.gl1HeckeRatOp_comp`,
  `HeckeBaxter.gl1HeckeIntOp`, `HeckeBaxter.gl1DiscreteOp`,
  `HeckeBaxter.gl1ArchKernel`, `HeckeBaxter.gl1ArchOp`, `HeckeBaxter.gl1ArchOp_neg`,
  `HeckeBaxter.gl1ThetaStar`, `HeckeBaxter.gl1ThetaDoubleStar`,
  `HeckeBaxter.gl1ThetaStar_eq_re_jacobiTheta₂_sub_one`,
  `HeckeBaxter.gl1ThetaDoubleStar_eq_re_jacobiTheta₂_sub_one_div_two`,
  `HeckeBaxter.gl1ThetaStar_eq_two_mul_gl1ThetaDoubleStar`,
  `HeckeBaxter.gl1GlobalKernel`, `HeckeBaxter.gl1GlobalKernel_eq_gl1ThetaStar`,
  `HeckeBaxter.gl1GlobalKernel_eq_gl1ThetaDoubleStar`,
  `HeckeBaxter.gl1GlobalOp`, `HeckeBaxter.gl1GlobalOp_neg`.
- **Eigenfunction identities**:
  `HeckeBaxter.gl1DiscreteOp_gl1Eisenstein`, `HeckeBaxter.gl1ArchOp_gl1Eisenstein`,
  `HeckeBaxter.gl1GlobalOp_gl1Eisenstein`, `HeckeBaxter.completedRiemannZeta_eq_integral_Ioi`.
- **Functional equations and Riemann's split-integral representation**:
  `HeckeBaxter.gl1GlobalKernel_functional_equation`,
  `HeckeBaxter.completedRiemannZeta_eq_split_integral`,
  `HeckeBaxter.completedRiemannZeta_functional_equation`.
- **Congruence-semigroup interpolation and Archimedean limit**:
  `HeckeBaxter.gl1CongruenceOp`, `HeckeBaxter.gl1CongruenceOp_gl1Eisenstein`,
  `HeckeBaxter.thetaLevel`, `HeckeBaxter.gl1CongruenceTheta`,
  `HeckeBaxter.gl1CongruenceTheta_eq_thetaLevel`, `HeckeBaxter.gl1CongruenceKernel`,
  `HeckeBaxter.tendsto_gl1CongruenceTheta_atTop`,
  `HeckeBaxter.tendsto_gl1CongruenceKernel_atTop`.

## Source correspondence

- `HBGL2Qv2.tex`, Section 2 (`arXiv:2507.09979v2`,
  lines 514–968):
  - `\label{RepGL1}`, `\label{ME1}`, `\label{ME11}`, `\label{ME12}`:
    `HeckeBaxter.gl1Eisenstein`, `HeckeBaxter.gl1Eisenstein_neg`,
    `HeckeBaxter.gl1Eisenstein_mul`, `HeckeBaxter.gl1Eisenstein_neg_inv`.
  - Equations (2.10)–(2.12), `\label{Subs}`, `\label{Tn}`, `\label{Tnx}`, `\label{GenZ}`:
    `HeckeBaxter.gl1HeckeRatOp`, `HeckeBaxter.gl1HeckeRatOp_comp`,
    `HeckeBaxter.gl1HeckeIntOp`, `HeckeBaxter.gl1DiscreteOp`.
  - Equation (2.18), `\label{ArKernel}`: `HeckeBaxter.gl1ArchKernel`, `HeckeBaxter.gl1ArchOp`.
  - Proposition 2.1: `HeckeBaxter.gl1DiscreteOp_gl1Eisenstein`,
    `HeckeBaxter.gl1ArchOp_gl1Eisenstein`.
  - `\label{GLB}`, `\label{Tconst}`, `\label{Tconst12}`, `\label{Tconst123}`:
    `HeckeBaxter.gl1ThetaStar`, `HeckeBaxter.gl1ThetaDoubleStar`,
    `HeckeBaxter.gl1ThetaStar_eq_re_jacobiTheta₂_sub_one`,
    `HeckeBaxter.gl1ThetaStar_eq_two_mul_gl1ThetaDoubleStar`,
    `HeckeBaxter.gl1GlobalKernel`, `HeckeBaxter.gl1GlobalKernel_eq_gl1ThetaStar`,
    `HeckeBaxter.gl1GlobalKernel_eq_gl1ThetaDoubleStar`, `HeckeBaxter.gl1GlobalOp`.
  - Proposition 2.2 (`\label{GL1act}`, `\label{ZetaInt}`):
    `HeckeBaxter.gl1GlobalOp_gl1Eisenstein`, `HeckeBaxter.completedRiemannZeta_eq_integral_Ioi`.
  - Equations (2.29), (2.33), `\label{FR1}`, `\label{ModTr}`, `\label{FR2}`:
    `HeckeBaxter.completedRiemannZeta_eq_split_integral`,
    `HeckeBaxter.completedRiemannZeta_functional_equation`,
    `HeckeBaxter.gl1GlobalKernel_functional_equation`.
  - Equations (2.36)–(2.41), `\label{GLBN}`: `HeckeBaxter.gl1CongruenceOp`,
    `HeckeBaxter.thetaLevel`, `HeckeBaxter.gl1CongruenceTheta`,
    `HeckeBaxter.gl1CongruenceTheta_eq_thetaLevel`, `HeckeBaxter.gl1CongruenceKernel`,
    `HeckeBaxter.tendsto_gl1CongruenceTheta_atTop`,
    `HeckeBaxter.tendsto_gl1CongruenceKernel_atTop`,
    `HeckeBaxter.gl1CongruenceKernel_limit_ne_gl1ArchKernel`,
    `HeckeBaxter.gl1CongruenceKernel_limit_zero_one_ne`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_09979
namespace HeckeBaxter

open Complex MeasureTheory Set Filter
open scoped Real Topology

/-! ### Helper lemmas for even integrals and Jacobi theta on the imaginary axis -/

private lemma integrable_of_even_integrableOn_Ioi {f : ℝ → ℂ} (hf_even : ∀ y, f (-y) = f y)
    (hf_int : IntegrableOn f (Ioi 0)) : Integrable f := by
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, hf_int⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simp only [Function.comp_def, neg_preimage, neg_Iio, neg_zero]
  simpa only [hf_even] using hf_int

private lemma integral_even_eq_two_mul_Ioi {f : ℝ → ℂ} (hf_even : ∀ y, f (-y) = f y)
    (hf_int : IntegrableOn f (Ioi 0)) :
    ∫ y : ℝ, f y = 2 * ∫ y in Ioi (0 : ℝ), f y := by
  have h_all : Integrable f := integrable_of_even_integrableOn_Ioi hf_even hf_int
  have h_iic : ∫ y in Iic (0 : ℝ), f y = ∫ y in Ioi (0 : ℝ), f y := by
    have hneg := integral_comp_neg_Ioi (0 : ℝ) f
    simp only [neg_zero] at hneg
    rw [← hneg]
    exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ hf_even y
  rw [← integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi h_all, compl_Ioi, h_iic,
    ← two_mul]

private lemma ofReal_evenKernel_zero (t : ℝ) :
    ((HurwitzZeta.evenKernel 0 t : ℝ) : ℂ) = jacobiTheta (Complex.I * (t : ℂ)) := by
  rw [← QuotientAddGroup.mk_zero, HurwitzZeta.evenKernel_def, jacobiTheta_eq_jacobiTheta₂]
  simp

private lemma jacobiTheta_I_mul_inv {t : ℝ} (ht : 0 < t) :
    jacobiTheta (Complex.I * (t : ℂ)) =
      (t : ℂ) ^ (-(1 / 2 : ℂ)) * jacobiTheta (Complex.I * ((1 / t : ℝ) : ℂ)) := by
  have hfe := HurwitzZeta.evenKernel_functional_equation 0 t
  rw [HurwitzZeta.evenKernel_eq_cosKernel_of_zero, ← HurwitzZeta.evenKernel_eq_cosKernel_of_zero]
    at hfe
  have hcast := congrArg (fun r : ℝ ↦ (r : ℂ)) hfe
  rw [ofReal_evenKernel_zero t, ofReal_mul, ofReal_evenKernel_zero (1 / t),
    ofReal_div, ofReal_one, ofReal_cpow ht.le] at hcast
  push_cast at hcast ⊢
  rwa [cpow_neg, ← one_div]

/-! ### $GL_1$-Eisenstein Functions -/

/-- The $GL_1(\mathbb{R})$-Eisenstein function (spherical principal series matrix element)
$\psi_\gamma(x) = |x|^{i \gamma}$ on $\mathbb{R}^*$. -/
@[expose] def gl1Eisenstein (γ : ℝ) (x : ℝ) : ℂ := ((|x| : ℝ) : ℂ) ^ (Complex.I * γ)

/-- Definitional equation for `gl1Eisenstein`. -/
theorem gl1Eisenstein_def (γ x : ℝ) :
    gl1Eisenstein γ x = ((|x| : ℝ) : ℂ) ^ (Complex.I * γ) := rfl

/-- Sign invariance of `gl1Eisenstein` under $O_1 = \{\pm 1\}$. -/
@[simp] theorem gl1Eisenstein_neg (γ x : ℝ) : gl1Eisenstein γ (-x) = gl1Eisenstein γ x := by
  simp only [gl1Eisenstein_def, abs_neg]

/-- Absolute-value invariance of `gl1Eisenstein`. -/
@[simp] theorem gl1Eisenstein_abs (γ x : ℝ) : gl1Eisenstein γ |x| = gl1Eisenstein γ x := by
  simp only [gl1Eisenstein_def, abs_abs]

/-- Normalization of `gl1Eisenstein` at the identity $x = 1$. -/
@[simp] theorem gl1Eisenstein_one (γ : ℝ) : gl1Eisenstein γ 1 = 1 := by
  simp only [gl1Eisenstein_def, abs_one, ofReal_one, one_cpow]

/-- Trivial representation $\gamma = 0$ evaluates to $1$. -/
@[simp] theorem gl1Eisenstein_zero_left (x : ℝ) : gl1Eisenstein 0 x = 1 := by
  simp only [gl1Eisenstein_def, ofReal_zero, mul_zero, cpow_zero]

/-- Multiplicativity of the $GL_1(\mathbb{R})$ character $\psi_\gamma$. -/
theorem gl1Eisenstein_mul (γ x y : ℝ) :
    gl1Eisenstein γ (x * y) = gl1Eisenstein γ x * gl1Eisenstein γ y := by
  simp only [gl1Eisenstein_def, abs_mul, ofReal_mul,
    mul_cpow_ofReal_nonneg (abs_nonneg x) (abs_nonneg y)]

/-- Inversion law $\psi_\gamma(x^{-1}) = \psi_\gamma(x)^{-1}$. -/
theorem gl1Eisenstein_inv (γ x : ℝ) : gl1Eisenstein γ x⁻¹ = (gl1Eisenstein γ x)⁻¹ := by
  simp only [gl1Eisenstein_def, abs_inv, ofReal_inv, inv_cpow_ofReal_nonneg (abs_nonneg x)]

/-- Negating the spectral parameter inverts `gl1Eisenstein`. -/
theorem gl1Eisenstein_neg_left (γ x : ℝ) : gl1Eisenstein (-γ) x = (gl1Eisenstein γ x)⁻¹ := by
  simp only [gl1Eisenstein_def, ofReal_neg, mul_neg, cpow_neg]

/-- Unitarity of $\psi_\gamma(x)$ for $x \neq 0$: $\|\psi_\gamma(x)\| = 1$. -/
theorem norm_gl1Eisenstein (γ : ℝ) {x : ℝ} (hx : x ≠ 0) : ‖gl1Eisenstein γ x‖ = 1 := by
  rw [gl1Eisenstein_def, norm_cpow_eq_rpow_re_of_pos (abs_pos.mpr hx)]; simp

/-- Nonvanishing of $\psi_\gamma(x)$ for $x \neq 0$. -/
theorem gl1Eisenstein_ne_zero (γ : ℝ) {x : ℝ} (hx : x ≠ 0) : gl1Eisenstein γ x ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_gl1Eisenstein γ hx]; exact one_ne_zero

/-- Reflection symmetry $\psi_{-\gamma}(x^{-1}) = \psi_\gamma(x)$ on $\mathbb{R}^*$. -/
theorem gl1Eisenstein_neg_inv (γ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    gl1Eisenstein (-γ) x⁻¹ = gl1Eisenstein γ x := by
  have hx_pos : 0 < |x| := abs_pos.mpr hx
  have hxc : ((|x| : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx_pos.ne'
  have hxinv_c : ((|x⁻¹| : ℝ) : ℂ) ≠ 0 := by simpa only [abs_inv, ofReal_inv] using inv_ne_zero hxc
  rw [gl1Eisenstein_def, gl1Eisenstein_def, cpow_def_of_ne_zero hxinv_c, cpow_def_of_ne_zero hxc]
  congr 1
  rw [abs_inv, ← ofReal_log (inv_pos.mpr hx_pos).le, Real.log_inv, ofReal_neg,
    ← ofReal_log hx_pos.le, ofReal_neg, mul_neg, neg_mul_neg]

/-! ### $GL_1$ Hecke Operators and Discrete Generating Series -/

/-- Rational $GL_1$ Hecke operator $(T_r \cdot f)(x) = f(r x)$ for $r \in \mathbb{Q}$. -/
@[expose] def gl1HeckeRatOp (r : ℚ) (f : ℝ → ℂ) (x : ℝ) : ℂ := f ((r : ℝ) * x)

/-- Definitional equation for `gl1HeckeRatOp`. -/
theorem gl1HeckeRatOp_def (r : ℚ) (f : ℝ → ℂ) (x : ℝ) :
    gl1HeckeRatOp r f x = f ((r : ℝ) * x) := rfl

/-- The unit rational Hecke operator $T_1$ acts as the identity. -/
@[simp] theorem gl1HeckeRatOp_one (f : ℝ → ℂ) (x : ℝ) : gl1HeckeRatOp 1 f x = f x := by
  simp only [gl1HeckeRatOp_def, Rat.cast_one, one_mul]

/-- Multiplicative composition law $T_{r_1} \circ T_{r_2} = T_{r_1 r_2}$ for rational $GL_1$
Hecke operators. -/
@[simp] theorem gl1HeckeRatOp_comp (r₁ r₂ : ℚ) (f : ℝ → ℂ) (x : ℝ) :
    gl1HeckeRatOp r₁ (gl1HeckeRatOp r₂ f) x = gl1HeckeRatOp (r₁ * r₂) f x := by
  simp only [gl1HeckeRatOp_def, Rat.cast_mul]; rw [← mul_assoc, mul_comm (r₂ : ℝ) (r₁ : ℝ)]

/-- Action of a rational Hecke operator on `gl1Eisenstein`. -/
theorem gl1HeckeRatOp_gl1Eisenstein (r : ℚ) (γ x : ℝ) :
    gl1HeckeRatOp r (gl1Eisenstein γ) x = gl1Eisenstein γ (r : ℝ) * gl1Eisenstein γ x := by
  rw [gl1HeckeRatOp_def, gl1Eisenstein_mul]

/-- Integral $GL_1$ Hecke operator $(T_n \cdot f)(x) = f(n x)$ for $n \in \mathbb{N}$. -/
@[expose] def gl1HeckeIntOp (n : ℕ) (f : ℝ → ℂ) (x : ℝ) : ℂ := f ((n : ℝ) * x)

/-- Definitional equation for `gl1HeckeIntOp`. -/
theorem gl1HeckeIntOp_def (n : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    gl1HeckeIntOp n f x = f ((n : ℝ) * x) := rfl

/-- The unit integral Hecke operator $T_1$ acts as the identity. -/
@[simp] theorem gl1HeckeIntOp_one (f : ℝ → ℂ) (x : ℝ) : gl1HeckeIntOp 1 f x = f x := by
  simp only [gl1HeckeIntOp_def, Nat.cast_one, one_mul]

/-- Composition law $T_m \circ T_n = T_{m n}$ for integral $GL_1$ Hecke operators. -/
@[simp] theorem gl1HeckeIntOp_comp (m n : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    gl1HeckeIntOp m (gl1HeckeIntOp n f) x = gl1HeckeIntOp (m * n) f x := by
  simp only [gl1HeckeIntOp_def, Nat.cast_mul]; rw [← mul_assoc, mul_comm (n : ℝ) (m : ℝ)]

/-- Compatibility between integral and rational $GL_1$ Hecke operators. -/
theorem gl1HeckeIntOp_eq_gl1HeckeRatOp (n : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    gl1HeckeIntOp n f x = gl1HeckeRatOp (n : ℚ) f x := by
  simp only [gl1HeckeIntOp_def, gl1HeckeRatOp_def, Rat.cast_natCast]

/-- Action of $T_n$ on `gl1Eisenstein`:
$(T_n \cdot \psi_\gamma)(x) = n^{i \gamma} \psi_\gamma(x)$. -/
theorem gl1HeckeIntOp_gl1Eisenstein (n : ℕ) (γ x : ℝ) :
    gl1HeckeIntOp n (gl1Eisenstein γ) x = (n : ℂ) ^ (Complex.I * γ) * gl1Eisenstein γ x := by
  rw [gl1HeckeIntOp_def, gl1Eisenstein_mul, gl1Eisenstein_def, abs_of_nonneg n.cast_nonneg,
    ofReal_natCast]

/-- Discrete $GL_1(\mathbb{Z})$ Hecke-Baxter generating operator
$(Q_s^{GL_1(\mathbb{Z})} \cdot f)(x) = \sum_{n=0}^{\infty} (n + 1)^{-s} f((n + 1) x)$. -/
@[expose] def gl1DiscreteOp (s : ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑' n : ℕ, ((n + 1 : ℂ) ^ (-s)) * gl1HeckeIntOp (n + 1) f x

/-- Definitional equation for `gl1DiscreteOp`. -/
theorem gl1DiscreteOp_def (s : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    gl1DiscreteOp s f x = ∑' n : ℕ, ((n + 1 : ℂ) ^ (-s)) * gl1HeckeIntOp (n + 1) f x := rfl

/-- Summability of the discrete Hecke-Baxter series applied to `gl1Eisenstein` for
$1 < \mathrm{Re}(s)$. -/
theorem summable_gl1DiscreteOp_gl1Eisenstein {s : ℂ} (hs : 1 < s.re) (γ x : ℝ) :
    Summable fun n : ℕ ↦ (n + 1 : ℂ) ^ (-s) * gl1HeckeIntOp (n + 1) (gl1Eisenstein γ) x := by
  have hre : 1 < (s - Complex.I * γ).re := by simpa using hs
  have hsum := (Complex.summable_one_div_nat_cpow.mpr hre).comp_injective Nat.succ_injective
  refine (hsum.mul_right (gl1Eisenstein γ x)).congr fun n ↦ ?_
  rw [Function.comp_apply, gl1HeckeIntOp_gl1Eisenstein]
  push_cast
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [one_div, ← cpow_neg, ← mul_assoc, ← cpow_add _ _ hn]
  congr 2
  ring

/-- Eigenfunction identity for the discrete $GL_1(\mathbb{Z})$ Hecke-Baxter operator on
`gl1Eisenstein` when $1 < \mathrm{Re}(s)$ and $x \neq 0$. -/
theorem gl1DiscreteOp_gl1Eisenstein {s : ℂ} (hs : 1 < s.re) (γ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    gl1DiscreteOp s (gl1Eisenstein γ) x =
      riemannZeta (s - Complex.I * γ) * gl1Eisenstein γ x := by
  have hre : 1 < (s - Complex.I * γ).re := by simpa using hs
  have hψ : gl1Eisenstein γ x ≠ 0 := gl1Eisenstein_ne_zero γ hx
  refine (div_eq_iff hψ).mp ?_
  have hdiv := ((summable_gl1DiscreteOp_gl1Eisenstein hs γ x).hasSum.div_const
    (gl1Eisenstein γ x)).tsum_eq
  rw [gl1DiscreteOp_def, ← hdiv, zeta_eq_tsum_one_div_nat_add_one_cpow hre]
  refine tsum_congr fun n ↦ ?_
  rw [gl1HeckeIntOp_gl1Eisenstein, ← mul_assoc, mul_div_cancel_right₀ _ hψ]
  push_cast
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [one_div, ← cpow_neg, ← cpow_add _ _ hn]
  congr 2
  ring

/-! ### Archimedean Hecke-Baxter Kernel and Operator -/

/-- Archimedean $GL_1(\mathbb{R})$ Hecke-Baxter integral kernel
$Q_s^{GL_1(\mathbb{R})}(y) = |y|^s e^{-\pi y^2}$. -/
@[expose] def gl1ArchKernel (s : ℂ) (y : ℝ) : ℂ :=
  ((|y| : ℝ) : ℂ) ^ s * (Real.exp (-Real.pi * y ^ 2) : ℂ)

/-- Definitional equation for `gl1ArchKernel`. -/
theorem gl1ArchKernel_def (s : ℂ) (y : ℝ) :
    gl1ArchKernel s y = ((|y| : ℝ) : ℂ) ^ s * (Real.exp (-Real.pi * y ^ 2) : ℂ) := rfl

/-- Evenness of the Archimedean kernel under $O_1 = \{\pm 1\}$. -/
@[simp] theorem gl1ArchKernel_neg (s : ℂ) (y : ℝ) : gl1ArchKernel s (-y) = gl1ArchKernel s y := by
  simp only [gl1ArchKernel_def, abs_neg, neg_sq]

/-- Archimedean $GL_1(\mathbb{R})$ Hecke-Baxter convolution operator with respect to the unsigned
Haar measure $\mathrm{d}y / |y|$ on $\mathbb{R}^*$. -/
@[expose] def gl1ArchOp (s : ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y : ℝ, ((|y| : ℝ) : ℂ)⁻¹ * gl1ArchKernel s y * f (y⁻¹ * x)

/-- Definitional equation for `gl1ArchOp`. -/
theorem gl1ArchOp_def (s : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    gl1ArchOp s f x = ∫ y : ℝ, ((|y| : ℝ) : ℂ)⁻¹ * gl1ArchKernel s y * f (y⁻¹ * x) := rfl

/-- Sign invariance of `gl1ArchOp` under $O_1 = \{\pm 1\}$. -/
@[simp] theorem gl1ArchOp_neg (s : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    gl1ArchOp s f (-x) = gl1ArchOp s f x := by
  rw [gl1ArchOp_def, gl1ArchOp_def, ← integral_neg_eq_self]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by
    simp only [abs_neg, gl1ArchKernel_neg, inv_neg, neg_mul_neg])

private lemma integrableOn_Ioi_cpow_mul_gaussian {w : ℂ} (hw : 0 < w.re) :
    IntegrableOn
      (fun y : ℝ ↦ ((|y| : ℝ) : ℂ) ^ (w - 1) * (Real.exp (-Real.pi * y ^ 2) : ℂ)) (Ioi 0) := by
  have hreal : IntegrableOn (fun y : ℝ ↦ y ^ (w.re - 1) * Real.exp (-Real.pi * y ^ 2)) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_sq Real.pi_pos (by linarith)
  have hmeas : AEStronglyMeasurable
      (fun y : ℝ ↦ ((|y| : ℝ) : ℂ) ^ (w - 1) * (Real.exp (-Real.pi * y ^ 2) : ℂ))
      (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.mul (continuousOn_of_forall_continuousAt fun y hy ↦ ?_) (by fun_prop)
    have hcont := continuousAt_ofReal_cpow_const |y| (w - 1)
      (Or.inr (abs_pos.mpr (ne_of_gt hy)).ne')
    exact hcont.comp continuous_abs.continuousAt
  refine hreal.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy0 : 0 < y := hy
  rw [abs_of_pos hy0, norm_mul, norm_cpow_eq_rpow_re_of_pos hy0, sub_re, one_re, norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

private lemma archIntegrand_eq_of_ne_zero (s : ℂ) (γ x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    ((|y| : ℝ) : ℂ)⁻¹ * gl1ArchKernel s y * gl1Eisenstein γ (y⁻¹ * x) =
      (((|y| : ℝ) : ℂ) ^ (s - Complex.I * γ - 1) * (Real.exp (-Real.pi * y ^ 2) : ℂ)) *
        gl1Eisenstein γ x := by
  have hy_ne : ((|y| : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (abs_pos.mpr hy).ne'
  rw [gl1ArchKernel_def, gl1Eisenstein_mul, gl1Eisenstein_inv, gl1Eisenstein_def,
    ← cpow_neg_one ((|y| : ℝ) : ℂ), ← cpow_neg]
  calc
    ((|y| : ℝ) : ℂ) ^ (-1 : ℂ) * (((|y| : ℝ) : ℂ) ^ s * (Real.exp (-Real.pi * y ^ 2) : ℂ)) *
        (((|y| : ℝ) : ℂ) ^ (-(Complex.I * γ)) * gl1Eisenstein γ x)
      = (((|y| : ℝ) : ℂ) ^ (-1 : ℂ) * ((|y| : ℝ) : ℂ) ^ s *
          ((|y| : ℝ) : ℂ) ^ (-(Complex.I * γ))) *
          (Real.exp (-Real.pi * y ^ 2) : ℂ) * gl1Eisenstein γ x := by ring
    _ = (((|y| : ℝ) : ℂ) ^ (s - Complex.I * γ - 1) * (Real.exp (-Real.pi * y ^ 2) : ℂ)) *
          gl1Eisenstein γ x := by
        rw [← cpow_add _ _ hy_ne, ← cpow_add _ _ hy_ne]
        congr 3
        ring

/-- Integrability of the Archimedean Hecke-Baxter convolution integrand on `gl1Eisenstein` for
$0 < \mathrm{Re}(s)$. -/
theorem integrable_gl1ArchOp_gl1Eisenstein {s : ℂ} (hs : 0 < s.re) (γ x : ℝ) :
    Integrable fun y : ℝ ↦ ((|y| : ℝ) : ℂ)⁻¹ * gl1ArchKernel s y * gl1Eisenstein γ (y⁻¹ * x) := by
  have hw : 0 < (s - Complex.I * γ).re := by simpa using hs
  have heven : ∀ y : ℝ,
      ((|-y| : ℝ) : ℂ) ^ (s - Complex.I * γ - 1) * (Real.exp (-Real.pi * (-y) ^ 2) : ℂ) =
        ((|y| : ℝ) : ℂ) ^ (s - Complex.I * γ - 1) * (Real.exp (-Real.pi * y ^ 2) : ℂ) := by
    intro y
    simp only [abs_neg, neg_sq]
  have hint_core :=
    integrable_of_even_integrableOn_Ioi heven (integrableOn_Ioi_cpow_mul_gaussian hw)
  refine (hint_core.mul_const (gl1Eisenstein γ x)).congr ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with y hy
  exact (archIntegrand_eq_of_ne_zero s γ x hy).symm

private lemma two_mul_rpow_sub_one_smul_sq {y : ℝ} (hy : 0 < y) (z : ℂ) (a : ℂ) :
    ((2 : ℝ) * y ^ ((2 : ℝ) - 1)) • (((y ^ (2 : ℝ) : ℝ) : ℂ) ^ (z / 2 - 1) * a) =
      2 * ((y : ℂ) ^ (z - 1) * a) := by
  have hyc : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  have h21 : (2 : ℝ) - 1 = 1 := by norm_num
  rw [h21, Real.rpow_one, Real.rpow_two, real_smul, ofReal_mul, ofReal_ofNat, ofReal_pow,
    ← cpow_nat_mul' (x := (y : ℂ)) (n := 2)
      (by simp [arg_ofReal_of_nonneg hy.le, Real.pi_pos])
      (by simp [arg_ofReal_of_nonneg hy.le, Real.pi_pos.le])]
  have hpow : (y : ℂ) * (y : ℂ) ^ ((2 : ℕ) * (z / 2 - 1)) = (y : ℂ) ^ (z - 1) := by
    nth_rw 1 [← cpow_one (y : ℂ)]
    rw [← cpow_add _ _ hyc]
    congr 1
    ring
  calc
    2 * (y : ℂ) * ((y : ℂ) ^ ((2 : ℕ) * (z / 2 - 1)) * a)
      = 2 * (((y : ℂ) * (y : ℂ) ^ ((2 : ℕ) * (z / 2 - 1))) * a) := by ring
    _ = 2 * ((y : ℂ) ^ (z - 1) * a) := by rw [hpow]

private lemma integral_abs_cpow_sub_one_mul_gaussian {w : ℂ} (hw : 0 < w.re) :
    ∫ y : ℝ, ((|y| : ℝ) : ℂ) ^ (w - 1) * (Real.exp (-Real.pi * y ^ 2) : ℂ) =
      Complex.Gammaℝ w := by
  have heven : ∀ y : ℝ,
      ((|-y| : ℝ) : ℂ) ^ (w - 1) * (Real.exp (-Real.pi * (-y) ^ 2) : ℂ) =
        ((|y| : ℝ) : ℂ) ^ (w - 1) * (Real.exp (-Real.pi * y ^ 2) : ℂ) := by
    intro y
    simp only [abs_neg, neg_sq]
  rw [integral_even_eq_two_mul_Ioi heven (integrableOn_Ioi_cpow_mul_gaussian hw)]
  have hsub := integral_comp_rpow_Ioi_of_pos
    (g := fun t : ℝ ↦ (t : ℂ) ^ (w / 2 - 1) * (Real.exp (-Real.pi * t) : ℂ)) zero_lt_two
  have hleft :
      2 * ∫ y in Ioi (0 : ℝ), ((|y| : ℝ) : ℂ) ^ (w - 1) * (Real.exp (-Real.pi * y ^ 2) : ℂ) =
        ∫ y in Ioi (0 : ℝ),
          ((2 : ℝ) * y ^ ((2 : ℝ) - 1)) •
            (((y ^ (2 : ℝ) : ℝ) : ℂ) ^ (w / 2 - 1) *
              (Real.exp (-Real.pi * y ^ (2 : ℝ)) : ℂ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have hy0 : 0 < y := hy
    rw [two_mul_rpow_sub_one_smul_sq hy0 w, abs_of_pos hy0, Real.rpow_two]
  rw [hleft, hsub]
  have hw2 : 0 < (w / 2).re := by
    rw [div_ofNat_re]
    exact half_pos hw
  have hgamma := Complex.integral_cpow_mul_exp_neg_mul_Ioi hw2 Real.pi_pos
  have hcong :
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (w / 2 - 1) * (Real.exp (-Real.pi * t) : ℂ) =
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (w / 2 - 1) * Complex.exp (-(Real.pi * (t : ℂ))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [ofReal_exp, ofReal_neg, ofReal_mul, neg_mul]
  rw [hcong, hgamma, Complex.Gammaℝ_def, one_div,
    inv_cpow_ofReal_nonneg Real.pi_pos.le, ← cpow_neg, neg_div]

/-- Eigenfunction identity for the Archimedean $GL_1(\mathbb{R})$ Hecke-Baxter operator on
`gl1Eisenstein` for $0 < \mathrm{Re}(s)$ and $x \neq 0$. -/
theorem gl1ArchOp_gl1Eisenstein {s : ℂ} (hs : 0 < s.re) (γ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    gl1ArchOp s (gl1Eisenstein γ) x =
      Complex.Gammaℝ (s - Complex.I * γ) * gl1Eisenstein γ x := by
  have hw : 0 < (s - Complex.I * γ).re := by simpa using hs
  have hψ : gl1Eisenstein γ x ≠ 0 := gl1Eisenstein_ne_zero γ hx
  refine (div_eq_iff hψ).mp ?_
  rw [gl1ArchOp_def, ← integral_div]
  have hae :
      ∫ y : ℝ, ((|y| : ℝ) : ℂ)⁻¹ * gl1ArchKernel s y * gl1Eisenstein γ (y⁻¹ * x) /
          gl1Eisenstein γ x =
        ∫ y : ℝ,
          ((|y| : ℝ) : ℂ) ^ (s - Complex.I * γ - 1) * (Real.exp (-Real.pi * y ^ 2) : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with y hy
    rw [archIntegrand_eq_of_ne_zero s γ x hy, mul_div_cancel_right₀ _ hψ]
  rw [hae, integral_abs_cpow_sub_one_mul_gaussian hw]

/-! ### Global $GL_1$ Hecke-Baxter Kernel, Operator, and Completed Zeta -/

/-- Global $GL_1$ Hecke-Baxter integral kernel
$\widehat{Q}_s^{GL_1}(x) = \frac{1}{2} |x|^s \bigl(\Theta(0 \mid i x^2) - 1\bigr)$. -/
@[expose] def gl1GlobalKernel (s : ℂ) (x : ℝ) : ℂ :=
  (1 / 2 : ℂ) * ((|x| : ℝ) : ℂ) ^ s * (jacobiTheta (Complex.I * (x ^ 2 : ℝ)) - 1)

/-- Definitional equation for `gl1GlobalKernel`. -/
theorem gl1GlobalKernel_def (s : ℂ) (x : ℝ) :
    gl1GlobalKernel s x =
      (1 / 2 : ℂ) * ((|x| : ℝ) : ℂ) ^ s * (jacobiTheta (Complex.I * (x ^ 2 : ℝ)) - 1) := rfl

/-- Evenness of `gl1GlobalKernel` under $O_1 = \{\pm 1\}$. -/
@[simp]
theorem gl1GlobalKernel_neg (s : ℂ) (x : ℝ) : gl1GlobalKernel s (-x) = gl1GlobalKernel s x := by
  simp only [gl1GlobalKernel_def, abs_neg, neg_sq]

/-- Modified $GL_1$ theta-series $\Theta^*(0 \mid i t) = \sum_{n \neq 0} e^{-\pi t n^2}$
(`\label{Tconst12}`, eq. (2.22)), summed over
$\mathrm{Mat}_1^*(\mathbb{Z}) = \mathbb{Z} \setminus \{0\}$. -/
@[expose] def gl1ThetaStar (t : ℝ) : ℝ :=
  ∑' n : { n : ℤ // n ≠ 0 }, Real.exp (-Real.pi * t * (n.1 : ℝ) ^ 2)

/-- Definitional equation for `gl1ThetaStar`. -/
theorem gl1ThetaStar_def (t : ℝ) :
    gl1ThetaStar t = ∑' n : { n : ℤ // n ≠ 0 }, Real.exp (-Real.pi * t * (n.1 : ℝ) ^ 2) := rfl

/-- Quotient $GL_1$ theta-series $\Theta^{**}(0 \mid i t) = \sum_{n=1}^\infty e^{-\pi t n^2}$
(`\label{Tconst123}`, eq. (2.23)), summed over
$GL_1(\mathbb{Z}) \backslash \mathrm{Mat}_1^*(\mathbb{Z}) \simeq \mathbb{Z}_{>0}$. -/
@[expose] def gl1ThetaDoubleStar (t : ℝ) : ℝ :=
  ∑' n : ℕ, Real.exp (-Real.pi * t * ((n : ℝ) + 1) ^ 2)

/-- Definitional equation for `gl1ThetaDoubleStar`. -/
theorem gl1ThetaDoubleStar_def (t : ℝ) :
    gl1ThetaDoubleStar t = ∑' n : ℕ, Real.exp (-Real.pi * t * ((n : ℝ) + 1) ^ 2) := rfl

/-- Bridge identity (`\label{Tconst12}`, eq. (2.22)): for $0 < t$,
$\Theta^*(0 \mid i t) = \mathrm{Re}\,\Theta(0 \mid i t) - 1$. -/
theorem gl1ThetaStar_eq_re_jacobiTheta₂_sub_one {t : ℝ} (ht : 0 < t) :
    gl1ThetaStar t = (jacobiTheta₂ 0 (Complex.I * t)).re - 1 := by
  have hev : HurwitzZeta.evenKernel 0 t = (jacobiTheta₂ 0 (Complex.I * t)).re := by
    simpa only [ofReal_re, jacobiTheta_eq_jacobiTheta₂] using
      congrArg Complex.re (ofReal_evenKernel_zero t)
  have h0 := (HurwitzZeta.hasSum_int_evenKernel₀ 0 ht).tsum_eq
  rw [QuotientAddGroup.mk_zero, ite_eq_left rfl, hev] at h0
  have hsub : gl1ThetaStar t = ∑' n : ℤ,
      ({ n : ℤ | n ≠ 0 }).indicator (fun n : ℤ ↦ Real.exp (-Real.pi * t * (n : ℝ) ^ 2)) n :=
    tsum_subtype { n : ℤ | n ≠ 0 } (fun n : ℤ ↦ Real.exp (-Real.pi * t * (n : ℝ) ^ 2))
  rw [hsub, ← h0]
  refine tsum_congr fun n ↦ ?_
  by_cases hn : n = 0
  · simp [hn]
  · have hn' : (n : ℝ) + 0 ≠ 0 := by simpa using (Int.cast_ne_zero (α := ℝ)).mpr hn
    rw [Set.indicator_of_mem (s := { n : ℤ | n ≠ 0 }) hn, ite_eq_right hn']; ring_nf

/-- Evaluation of `gl1ThetaDoubleStar` (`\label{Tconst123}`, eq. (2.23)) for $0 < t$ as
$\frac{1}{2}\bigl(\mathrm{Re}\,\Theta(0 \mid i t) - 1\bigr)$. -/
theorem gl1ThetaDoubleStar_eq_re_jacobiTheta₂_sub_one_div_two {t : ℝ} (ht : 0 < t) :
    gl1ThetaDoubleStar t = ((jacobiTheta₂ 0 (Complex.I * t)).re - 1) / 2 := by
  have him : 0 < (Complex.I * (t : ℂ)).im := by simp [ht]
  have hre := ((hasSum_nat_jacobiTheta him).map Complex.reCLM Complex.reCLM.continuous).tsum_eq
  have hterm (n : ℕ) :
      (Complex.exp (Real.pi * Complex.I * ((n : ℂ) + 1) ^ 2 * (Complex.I * (t : ℂ)))).re =
        Real.exp (-Real.pi * t * ((n : ℝ) + 1) ^ 2) := by
    have hc : Complex.exp (Real.pi * Complex.I * ((n : ℂ) + 1) ^ 2 * (Complex.I * (t : ℂ))) =
        (Real.exp (-Real.pi * t * ((n : ℝ) + 1) ^ 2) : ℂ) := by
      rw [ofReal_exp]; congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [hc, ofReal_re]
  rw [gl1ThetaDoubleStar_def, ← tsum_congr hterm]
  simpa only [Function.comp_def, Complex.reCLM_apply, div_ofNat_re, sub_re, one_re,
    jacobiTheta_eq_jacobiTheta₂] using hre

/-- Bridge identity (`\label{Tconst123}`, eq. (2.23)): for $0 < t$,
$\Theta^*(0 \mid i t) = 2 \Theta^{**}(0 \mid i t)$. -/
theorem gl1ThetaStar_eq_two_mul_gl1ThetaDoubleStar {t : ℝ} (ht : 0 < t) :
    gl1ThetaStar t = 2 * gl1ThetaDoubleStar t := by
  rw [gl1ThetaStar_eq_re_jacobiTheta₂_sub_one ht,
    gl1ThetaDoubleStar_eq_re_jacobiTheta₂_sub_one_div_two ht]
  ring

/-- Representation of `gl1GlobalKernel` (`\label{GLB}`, eq. (2.19)) via `gl1ThetaStar`
(`\label{Tconst12}`): for $x \neq 0$,
$\widehat{Q}_s^{GL_1}(x) = \frac{1}{2} |x|^s \Theta^*(0 \mid i x^2)$. -/
theorem gl1GlobalKernel_eq_gl1ThetaStar (s : ℂ) {x : ℝ} (hx : x ≠ 0) :
    gl1GlobalKernel s x = (1 / 2 : ℂ) * ((|x| : ℝ) : ℂ) ^ s * (gl1ThetaStar (x ^ 2) : ℂ) := by
  have hxsq : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hev : HurwitzZeta.evenKernel 0 (x ^ 2) = (jacobiTheta₂ 0 (Complex.I * (x ^ 2 : ℝ))).re := by
    simpa only [ofReal_re, jacobiTheta_eq_jacobiTheta₂] using
      congrArg Complex.re (ofReal_evenKernel_zero (x ^ 2))
  rw [gl1GlobalKernel_def, gl1ThetaStar_eq_re_jacobiTheta₂_sub_one hxsq, ← ofReal_evenKernel_zero,
    hev, ofReal_sub, ofReal_one]

/-- Representation of `gl1GlobalKernel` (`\label{GLB}`, eq. (2.19)) via `gl1ThetaDoubleStar`
(`\label{Tconst123}`): for $x \neq 0$,
$\widehat{Q}_s^{GL_1}(x) = |x|^s \Theta^{**}(0 \mid i x^2)$. -/
theorem gl1GlobalKernel_eq_gl1ThetaDoubleStar (s : ℂ) {x : ℝ} (hx : x ≠ 0) :
    gl1GlobalKernel s x = ((|x| : ℝ) : ℂ) ^ s * (gl1ThetaDoubleStar (x ^ 2) : ℂ) := by
  rw [gl1GlobalKernel_eq_gl1ThetaStar s hx,
    gl1ThetaStar_eq_two_mul_gl1ThetaDoubleStar (sq_pos_of_ne_zero hx), ofReal_mul, ofReal_ofNat]
  ring

/-- Global $GL_1$ Hecke-Baxter convolution operator
$(\widehat{Q}_s^{GL_1} \cdot f)(x) = \int_{\mathbb{R}^*} \frac{\mathrm{d}y}{|y|} \,
\widehat{Q}_s^{GL_1}(y) f(y^{-1} x)$. -/
@[expose] def gl1GlobalOp (s : ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y : ℝ, ((|y| : ℝ) : ℂ)⁻¹ * gl1GlobalKernel s y * f (y⁻¹ * x)

/-- Definitional equation for `gl1GlobalOp`. -/
theorem gl1GlobalOp_def (s : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    gl1GlobalOp s f x = ∫ y : ℝ, ((|y| : ℝ) : ℂ)⁻¹ * gl1GlobalKernel s y * f (y⁻¹ * x) := rfl

/-- Sign invariance of `gl1GlobalOp` under $O_1 = \{\pm 1\}$. -/
@[simp]
theorem gl1GlobalOp_neg (s : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    gl1GlobalOp s f (-x) = gl1GlobalOp s f x := by
  rw [gl1GlobalOp_def, gl1GlobalOp_def, ← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [abs_neg, gl1GlobalKernel_neg, inv_neg, neg_mul_neg]

/-- Integrability of the Mellin integrand of `(jacobiTheta (I * t) - 1) / 2` on $(0, \infty)$ for
$1 < \mathrm{Re}(s)$. -/
theorem integrableOn_completedRiemannZeta_integrand {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s / 2 - 1) * ((jacobiTheta (Complex.I * t) - 1) / 2))
      (Ioi 0) := by
  have hk : (HurwitzZeta.hurwitzEvenFEPair 0).k < (s / 2).re := by
    change (1 / 2 : ℝ) < (s / 2).re
    rw [div_ofNat_re]
    linarith
  have hm := ((HurwitzZeta.hurwitzEvenFEPair 0).hasMellin hk).1
  have hdiv : IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (s / 2 - 1) * (((HurwitzZeta.evenKernel 0 t : ℝ) : ℂ) - 1) / 2)
      (Ioi 0) := by
    have hmul := hm.div_const (2 : ℂ)
    simp only [MellinConvergent, HurwitzZeta.hurwitzEvenFEPair, Function.comp_apply, ite_true,
      smul_eq_mul] at hmul
    exact hmul.congr_fun (fun t _ ↦ (mul_div_assoc _ _ _).symm) measurableSet_Ioi
  refine hdiv.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [mul_div_assoc, ofReal_evenKernel_zero t]

/-- Mellin integral representation of the completed Riemann zeta function for $1 < \mathrm{Re}(s)$:
$\xi(s) = \int_0^\infty t^{s/2 - 1} \frac{\Theta(0 \mid i t) - 1}{2} \, \mathrm{d}t$. -/
theorem completedRiemannZeta_eq_integral_Ioi {s : ℂ} (hs : 1 < s.re) :
    completedRiemannZeta s =
      ∫ t in Set.Ioi (0 : ℝ),
        (t : ℂ) ^ (s / 2 - 1) * ((jacobiTheta (Complex.I * t) - 1) / 2) := by
  have hk : (HurwitzZeta.hurwitzEvenFEPair 0).k < (s / 2).re := by
    change (1 / 2 : ℝ) < (s / 2).re
    rw [div_ofNat_re]
    linarith
  have hm := ((HurwitzZeta.hurwitzEvenFEPair 0).hasMellin hk).2
  rw [← HurwitzZeta.completedHurwitzZetaEven_zero, HurwitzZeta.completedHurwitzZetaEven, ← hm,
    mellin, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [HurwitzZeta.hurwitzEvenFEPair, Function.comp_apply, ite_true, smul_eq_mul,
    mul_div_assoc]
  rw [ofReal_evenKernel_zero t]

private lemma integrableOn_Ioi_globalIntegrand {w : ℂ} (hw : 1 < w.re) :
    IntegrableOn
      (fun y : ℝ ↦
        ((|y| : ℝ) : ℂ) ^ (w - 1) * ((jacobiTheta (Complex.I * (y ^ 2 : ℝ)) - 1) / 2))
      (Ioi 0) := by
  have h1 : IntegrableOn
      (fun y : ℝ ↦
        (|(2 : ℝ)| * y ^ ((2 : ℝ) - 1)) •
          (((y ^ (2 : ℝ) : ℝ) : ℂ) ^ (w / 2 - 1) *
            ((jacobiTheta (Complex.I * ((y ^ (2 : ℝ) : ℝ) : ℂ)) - 1) / 2)))
      (Ioi 0) :=
    (integrableOn_Ioi_comp_rpow_iff _ two_ne_zero).mpr
      (integrableOn_completedRiemannZeta_integrand hw)
  have h2 : IntegrableOn
      (fun y : ℝ ↦
        (1 / 2 : ℂ) *
          ((|(2 : ℝ)| * y ^ ((2 : ℝ) - 1)) •
            (((y ^ (2 : ℝ) : ℝ) : ℂ) ^ (w / 2 - 1) *
              ((jacobiTheta (Complex.I * ((y ^ (2 : ℝ) : ℝ) : ℂ)) - 1) / 2))))
      (Ioi 0) := h1.const_mul (1 / 2 : ℂ)
  refine h2.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
  have hy0 : 0 < y := hy
  dsimp only
  rw [abs_of_pos zero_lt_two, two_mul_rpow_sub_one_smul_sq hy0 w, abs_of_pos hy0, Real.rpow_two]
  ring

private lemma globalIntegrand_eq_of_ne_zero (s : ℂ) (γ x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    ((|y| : ℝ) : ℂ)⁻¹ * gl1GlobalKernel s y * gl1Eisenstein γ (y⁻¹ * x) =
      (((|y| : ℝ) : ℂ) ^ (s - Complex.I * γ - 1) *
        ((jacobiTheta (Complex.I * (y ^ 2 : ℝ)) - 1) / 2)) * gl1Eisenstein γ x := by
  have hy_ne : ((|y| : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (abs_pos.mpr hy).ne'
  rw [gl1GlobalKernel_def, gl1Eisenstein_mul, gl1Eisenstein_inv, gl1Eisenstein_def,
    ← cpow_neg_one ((|y| : ℝ) : ℂ), ← cpow_neg]
  calc
    ((|y| : ℝ) : ℂ) ^ (-1 : ℂ) *
          ((1 / 2 : ℂ) * ((|y| : ℝ) : ℂ) ^ s * (jacobiTheta (Complex.I * (y ^ 2 : ℝ)) - 1)) *
          (((|y| : ℝ) : ℂ) ^ (-(Complex.I * γ)) * gl1Eisenstein γ x)
      = (((|y| : ℝ) : ℂ) ^ (-1 : ℂ) * ((|y| : ℝ) : ℂ) ^ s *
          ((|y| : ℝ) : ℂ) ^ (-(Complex.I * γ))) *
          ((jacobiTheta (Complex.I * (y ^ 2 : ℝ)) - 1) / 2) * gl1Eisenstein γ x := by ring
    _ = (((|y| : ℝ) : ℂ) ^ (s - Complex.I * γ - 1) *
          ((jacobiTheta (Complex.I * (y ^ 2 : ℝ)) - 1) / 2)) * gl1Eisenstein γ x := by
        rw [← cpow_add _ _ hy_ne, ← cpow_add _ _ hy_ne]
        congr 3
        ring

/-- Integrability of the global Hecke-Baxter convolution integrand on `gl1Eisenstein` for
$1 < \mathrm{Re}(s)$. -/
theorem integrable_gl1GlobalOp_gl1Eisenstein {s : ℂ} (hs : 1 < s.re) (γ x : ℝ) :
    Integrable fun y : ℝ ↦
      ((|y| : ℝ) : ℂ)⁻¹ * gl1GlobalKernel s y * gl1Eisenstein γ (y⁻¹ * x) := by
  have hw : 1 < (s - Complex.I * γ).re := by simpa using hs
  have heven : ∀ y : ℝ,
      ((|-y| : ℝ) : ℂ) ^ (s - Complex.I * γ - 1) *
          ((jacobiTheta (Complex.I * ((-y) ^ 2 : ℝ)) - 1) / 2) =
        ((|y| : ℝ) : ℂ) ^ (s - Complex.I * γ - 1) *
          ((jacobiTheta (Complex.I * (y ^ 2 : ℝ)) - 1) / 2) := by
    intro y
    simp only [abs_neg, neg_sq]
  have hint_core :=
    integrable_of_even_integrableOn_Ioi heven (integrableOn_Ioi_globalIntegrand hw)
  refine (hint_core.mul_const (gl1Eisenstein γ x)).congr ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with y hy
  exact (globalIntegrand_eq_of_ne_zero s γ x hy).symm

/-- Eigenfunction identity for the global $GL_1$ Hecke-Baxter operator on `gl1Eisenstein` when
$1 < \mathrm{Re}(s)$ and $x \neq 0$:
$(\widehat{Q}_s^{GL_1} \cdot \psi_\gamma)(x) = \xi(s - i \gamma) \psi_\gamma(x)$. -/
theorem gl1GlobalOp_gl1Eisenstein {s : ℂ} (hs : 1 < s.re) (γ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    gl1GlobalOp s (gl1Eisenstein γ) x =
      completedRiemannZeta (s - Complex.I * γ) * gl1Eisenstein γ x := by
  have hw : 1 < (s - Complex.I * γ).re := by simpa using hs
  have hψ : gl1Eisenstein γ x ≠ 0 := gl1Eisenstein_ne_zero γ hx
  refine (div_eq_iff hψ).mp ?_
  rw [gl1GlobalOp_def, ← integral_div]
  have hae :
      ∫ y : ℝ, ((|y| : ℝ) : ℂ)⁻¹ * gl1GlobalKernel s y * gl1Eisenstein γ (y⁻¹ * x) /
          gl1Eisenstein γ x =
        ∫ y : ℝ,
          ((|y| : ℝ) : ℂ) ^ (s - Complex.I * γ - 1) *
            ((jacobiTheta (Complex.I * (y ^ 2 : ℝ)) - 1) / 2) := by
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with y hy
    rw [globalIntegrand_eq_of_ne_zero s γ x hy, mul_div_cancel_right₀ _ hψ]
  rw [hae]
  have heven : ∀ y : ℝ,
      ((|-y| : ℝ) : ℂ) ^ (s - Complex.I * γ - 1) *
          ((jacobiTheta (Complex.I * ((-y) ^ 2 : ℝ)) - 1) / 2) =
        ((|y| : ℝ) : ℂ) ^ (s - Complex.I * γ - 1) *
          ((jacobiTheta (Complex.I * (y ^ 2 : ℝ)) - 1) / 2) := by
    intro y
    simp only [abs_neg, neg_sq]
  rw [integral_even_eq_two_mul_Ioi heven (integrableOn_Ioi_globalIntegrand hw)]
  have hsub := integral_comp_rpow_Ioi_of_pos
    (g := fun t : ℝ ↦ (t : ℂ) ^ ((s - Complex.I * γ) / 2 - 1) *
      ((jacobiTheta (Complex.I * t) - 1) / 2)) zero_lt_two
  have hleft :
      2 * ∫ y in Ioi (0 : ℝ),
          ((|y| : ℝ) : ℂ) ^ (s - Complex.I * γ - 1) *
            ((jacobiTheta (Complex.I * (y ^ 2 : ℝ)) - 1) / 2) =
        ∫ y in Ioi (0 : ℝ),
          ((2 : ℝ) * y ^ ((2 : ℝ) - 1)) •
            (((y ^ (2 : ℝ) : ℝ) : ℂ) ^ ((s - Complex.I * γ) / 2 - 1) *
              ((jacobiTheta (Complex.I * ((y ^ (2 : ℝ) : ℝ) : ℂ)) - 1) / 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have hy0 : 0 < y := hy
    rw [two_mul_rpow_sub_one_smul_sq hy0 (s - Complex.I * γ), abs_of_pos hy0, Real.rpow_two]
  rw [hleft, hsub, ← completedRiemannZeta_eq_integral_Ioi hw]

/-! ### Functional Equations and Riemann's Split-Integral Representation -/

/-- Functional equation for the global $GL_1$ Hecke-Baxter integral kernel:
$\widehat{Q}_{1-s}^{GL_1}(x^{-1}) + \frac{1}{2}|x^{-1}|^{1-s} =
\widehat{Q}_s^{GL_1}(x) + \frac{1}{2}|x|^s$ for $x \neq 0$. -/
theorem gl1GlobalKernel_functional_equation (s : ℂ) {x : ℝ} (hx : x ≠ 0) :
    gl1GlobalKernel (1 - s) x⁻¹ + (1 / 2 : ℂ) * ((|x⁻¹| : ℝ) : ℂ) ^ (1 - s) =
      gl1GlobalKernel s x + (1 / 2 : ℂ) * ((|x| : ℝ) : ℂ) ^ s := by
  have hxsq : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hxabs : 0 < |x| := abs_pos.mpr hx
  have hxabs_ne : ((|x| : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hxabs.ne'
  have htheta := jacobiTheta_I_mul_inv hxsq
  have hsq_half : ((x ^ 2 : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) = ((|x| : ℝ) : ℂ)⁻¹ := by
    have hreal : (x ^ 2 : ℝ) ^ (-(1 / 2 : ℝ)) = |x|⁻¹ := by
      rw [← sq_abs x, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg x),
        show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    have hcast := congrArg (fun r : ℝ ↦ (r : ℂ)) hreal
    rw [ofReal_cpow hxsq.le, ofReal_inv] at hcast
    push_cast at hcast
    simpa only [← ofReal_pow] using hcast
  have hinv_theta :
      jacobiTheta (Complex.I * ((x⁻¹) ^ 2 : ℝ)) =
        ((|x| : ℝ) : ℂ) * jacobiTheta (Complex.I * (x ^ 2 : ℝ)) := by
    rw [inv_pow, ← one_div]
    rw [htheta, hsq_half, ← mul_assoc, mul_inv_cancel₀ hxabs_ne, one_mul]
  rw [gl1GlobalKernel_def, gl1GlobalKernel_def]
  have hlhs :
      (1 / 2 : ℂ) * ((|x⁻¹| : ℝ) : ℂ) ^ (1 - s) *
            (jacobiTheta (Complex.I * ((x⁻¹) ^ 2 : ℝ)) - 1) +
          (1 / 2 : ℂ) * ((|x⁻¹| : ℝ) : ℂ) ^ (1 - s) =
        (1 / 2 : ℂ) * ((|x⁻¹| : ℝ) : ℂ) ^ (1 - s) * jacobiTheta (Complex.I * ((x⁻¹) ^ 2 : ℝ)) := by
    ring
  have hrhs :
      (1 / 2 : ℂ) * ((|x| : ℝ) : ℂ) ^ s * (jacobiTheta (Complex.I * (x ^ 2 : ℝ)) - 1) +
          (1 / 2 : ℂ) * ((|x| : ℝ) : ℂ) ^ s =
        (1 / 2 : ℂ) * ((|x| : ℝ) : ℂ) ^ s * jacobiTheta (Complex.I * (x ^ 2 : ℝ)) := by
    ring
  rw [hlhs, hrhs, hinv_theta, abs_inv, ofReal_inv, inv_cpow_ofReal_nonneg (abs_nonneg x),
    ← cpow_neg]
  have hpow : ((|x| : ℝ) : ℂ) ^ (-(1 - s)) * ((|x| : ℝ) : ℂ) = ((|x| : ℝ) : ℂ) ^ s := by
    nth_rw 2 [← cpow_one ((|x| : ℝ) : ℂ)]
    rw [← cpow_add _ _ hxabs_ne]
    congr 1
    ring
  calc
    (1 / 2 : ℂ) * ((|x| : ℝ) : ℂ) ^ (-(1 - s)) *
          (((|x| : ℝ) : ℂ) * jacobiTheta (Complex.I * (x ^ 2 : ℝ)))
      = (1 / 2 : ℂ) * (((|x| : ℝ) : ℂ) ^ (-(1 - s)) * ((|x| : ℝ) : ℂ)) *
          jacobiTheta (Complex.I * (x ^ 2 : ℝ)) := by ring
    _ = (1 / 2 : ℂ) * ((|x| : ℝ) : ℂ) ^ s * jacobiTheta (Complex.I * (x ^ 2 : ℝ)) := by
        rw [hpow]

private lemma integrableOn_cpow_mul_thetaTail_Ioi_one (z : ℂ) :
    IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) * ((jacobiTheta (Complex.I * t) - 1) / 2)) (Ioi 1) := by
  have hm : IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) * (HurwitzZeta.hurwitzEvenFEPair 0).f_modif t) (Ioi 0) := by
    have hconv := (HurwitzZeta.hurwitzEvenFEPair 0).isStrongFEPair_toStrongFEPair.hasMellin z
    simpa only [MellinConvergent, WeakFEPair.toStrongFEPair, smul_eq_mul] using hconv.1
  have h1 : IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) * (HurwitzZeta.hurwitzEvenFEPair 0).f_modif t / 2)
      (Ioi 1) :=
    (hm.mono_set (Ioi_subset_Ioi zero_le_one)).div_const (2 : ℂ)
  refine h1.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  simp only [WeakFEPair.f_modif, HurwitzZeta.hurwitzEvenFEPair, Pi.add_apply,
    Function.comp_apply, ite_true, indicator_of_mem ht,
    indicator_of_notMem (notMem_Ioo_of_ge (le_of_lt ht)), add_zero, mul_div_assoc]
  rw [ofReal_evenKernel_zero t]

/-- Integrability of Riemann's folded Mellin integrand
$\bigl(t^{(1-s)/2 - 1} + t^{s/2 - 1}\bigr) \frac{\Theta(0 \mid i t) - 1}{2}$ on $(1, \infty)$
for every $s \in \mathbb{C}$. -/
theorem integrableOn_riemannSplitIntegrand (s : ℂ) :
    IntegrableOn
      (fun t : ℝ ↦
        ((t : ℂ) ^ ((1 - s) / 2 - 1) + (t : ℂ) ^ (s / 2 - 1)) *
          ((jacobiTheta (Complex.I * t) - 1) / 2))
      (Ioi (1 : ℝ)) := by
  have h := (integrableOn_cpow_mul_thetaTail_Ioi_one ((1 - s) / 2)).add
    (integrableOn_cpow_mul_thetaTail_Ioi_one (s / 2))
  refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only [Pi.add_apply]
  ring

/-- Riemann's split-integral representation of the completed Riemann zeta function for all
$s \in \mathbb{C}$:
$\xi(s) = -\bigl(\frac{1}{s} + \frac{1}{1 - s}\bigr) + \int_1^\infty
\bigl(t^{(1-s)/2 - 1} + t^{s/2 - 1}\bigr) \frac{\Theta(0 \mid i t) - 1}{2} \, \mathrm{d}t$. -/
theorem completedRiemannZeta_eq_split_integral (s : ℂ) :
    completedRiemannZeta s =
      -(1 / s + 1 / (1 - s)) +
        ∫ t in Set.Ioi (1 : ℝ),
          ((t : ℂ) ^ ((1 - s) / 2 - 1) + (t : ℂ) ^ (s / 2 - 1)) *
            ((jacobiTheta (Complex.I * t) - 1) / 2) := by
  let h : ℝ → ℂ := (Ioi (1 : ℝ)).indicator fun t : ℝ ↦ (jacobiTheta (Complex.I * t) - 1) / 2
  have hconv_modif :
      MellinConvergent (fun t : ℝ ↦ (HurwitzZeta.hurwitzEvenFEPair 0).f_modif t / 2) (s / 2) := by
    have hconv := (HurwitzZeta.hurwitzEvenFEPair 0).isStrongFEPair_toStrongFEPair.hasMellin (s / 2)
    have h0 :
        IntegrableOn
          (fun t : ℝ ↦ (t : ℂ) ^ (s / 2 - 1) * (HurwitzZeta.hurwitzEvenFEPair 0).f_modif t)
          (Ioi 0) := by
      simpa only [MellinConvergent, WeakFEPair.toStrongFEPair, smul_eq_mul] using hconv.1
    have hdiv0 : IntegrableOn
        (fun t : ℝ ↦ (t : ℂ) ^ (s / 2 - 1) * (HurwitzZeta.hurwitzEvenFEPair 0).f_modif t / 2)
        (Ioi 0) := h0.div_const (2 : ℂ)
    have hdiv : IntegrableOn
        (fun t : ℝ ↦ (t : ℂ) ^ (s / 2 - 1) * ((HurwitzZeta.hurwitzEvenFEPair 0).f_modif t / 2))
        (Ioi 0) :=
      hdiv0.congr_fun (fun t _ ↦ mul_div_assoc _ _ _) measurableSet_Ioi
    simpa only [MellinConvergent, smul_eq_mul] using hdiv
  have hconv₁ : MellinConvergent h (s / 2) := by
    have hi := integrableOn_cpow_mul_thetaTail_Ioi_one (s / 2)
    have hind : IntegrableOn ((Ioi (1 : ℝ)).indicator
        fun t : ℝ ↦ (t : ℂ) ^ (s / 2 - 1) * ((jacobiTheta (Complex.I * t) - 1) / 2)) (Ioi 0) :=
      (integrableOn_indicator_iff (measurableSet_Ioi (a := (1 : ℝ))).nullMeasurableSet).mpr
        (hi.mono_set inter_subset_left)
    refine hind.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp only [h, smul_eq_mul, indicator_mul_right]
  have hmodif :
      ∀ᵐ t : ℝ ∂volume.restrict (Ioi (0 : ℝ)),
        (HurwitzZeta.hurwitzEvenFEPair 0).f_modif t / 2 =
          h t + (t : ℂ) ^ (-(1 / 2 : ℂ)) * h (1 / t) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t ht1 ht0
    rcases lt_or_gt_of_ne (mem_compl_singleton_iff.mp ht1) with hlt | hgt
    · have hinv_gt : 1 < 1 / t := (one_lt_div ht0).mpr hlt
      simp only [WeakFEPair.f_modif, HurwitzZeta.hurwitzEvenFEPair, Pi.add_apply,
        Function.comp_apply, ite_true, h, indicator_of_notMem (notMem_Ioi.mpr hlt.le),
        indicator_of_mem (mem_Ioo.mpr ⟨ht0, hlt⟩), indicator_of_mem (mem_Ioi.mpr hinv_gt),
        zero_add, one_mul, smul_eq_mul]
      rw [ofReal_evenKernel_zero t, jacobiTheta_I_mul_inv ht0, ofReal_cpow ht0.le]
      push_cast
      ring
    · have hinv_lt : 1 / t < 1 := (div_lt_one ht0).mpr hgt
      simp only [WeakFEPair.f_modif, HurwitzZeta.hurwitzEvenFEPair, Pi.add_apply,
        Function.comp_apply, ite_true, h, indicator_of_mem (mem_Ioi.mpr hgt),
        indicator_of_notMem (notMem_Ioo_of_ge hgt.le),
        indicator_of_notMem (notMem_Ioi.mpr hinv_lt.le), add_zero, mul_zero]
      rw [ofReal_evenKernel_zero t]
  have hconv₂ : MellinConvergent (fun t : ℝ ↦ (t : ℂ) ^ (-(1 / 2 : ℂ)) * h (1 / t)) (s / 2) := by
    have hsub := (hasMellin_sub hconv_modif hconv₁).1
    refine hsub.congr ?_
    filter_upwards [hmodif] with t ht
    simp only [smul_eq_mul, ht, add_sub_cancel_left]
  have hmellin_inv :
      mellin (fun t : ℝ ↦ (t : ℂ) ^ (-(1 / 2 : ℂ)) * h (1 / t)) (s / 2) =
        mellin h ((1 - s) / 2) := by
    have hstep1 : mellin (fun t : ℝ ↦ h (1 / t)) (-((1 - s) / 2)) = mellin h ((1 - s) / 2) := by
      simpa only [one_div, neg_neg] using mellin_comp_inv h (-((1 - s) / 2))
    have hstep2 := mellin_cpow_smul (fun t : ℝ ↦ h (1 / t)) (s / 2) (-(1 / 2 : ℂ))
    have hexp : s / 2 + (-(1 / 2 : ℂ)) = -((1 - s) / 2) := by ring
    rw [hexp, hstep1] at hstep2
    simpa only [smul_eq_mul] using hstep2
  have hmellin_h : ∀ z : ℂ,
      mellin h z =
        ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (z - 1) * ((jacobiTheta (Complex.I * t) - 1) / 2) := by
    intro z
    rw [mellin]
    have heq : (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) • h t) =
        (Ioi 1).indicator
          (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) * ((jacobiTheta (Complex.I * t) - 1) / 2)) := by
      ext t
      simp only [h, smul_eq_mul, indicator_mul_right]
    rw [heq, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one)]
  have hzeta0 :
      completedRiemannZeta₀ s =
        ∫ t in Ioi (1 : ℝ),
          ((t : ℂ) ^ ((1 - s) / 2 - 1) + (t : ℂ) ^ (s / 2 - 1)) *
            ((jacobiTheta (Complex.I * t) - 1) / 2) := by
    calc
      completedRiemannZeta₀ s
        = mellin (fun t : ℝ ↦ (HurwitzZeta.hurwitzEvenFEPair 0).f_modif t / 2) (s / 2) := by
          rw [← HurwitzZeta.completedHurwitzZetaEven₀_zero, HurwitzZeta.completedHurwitzZetaEven₀,
            WeakFEPair.Λ₀, mellin_div_const]
      _ = mellin (fun t : ℝ ↦ h t + (t : ℂ) ^ (-(1 / 2 : ℂ)) * h (1 / t)) (s / 2) := by
          refine integral_congr_ae ?_
          filter_upwards [hmodif] with t ht
          rw [ht]
      _ = mellin h (s / 2) + mellin (fun t : ℝ ↦ (t : ℂ) ^ (-(1 / 2 : ℂ)) * h (1 / t)) (s / 2) :=
          (hasMellin_add hconv₁ hconv₂).2
      _ = mellin h ((1 - s) / 2) + mellin h (s / 2) := by rw [hmellin_inv, add_comm]
      _ = (∫ t in Ioi (1 : ℝ),
              (t : ℂ) ^ ((1 - s) / 2 - 1) * ((jacobiTheta (Complex.I * t) - 1) / 2)) +
            ∫ t in Ioi (1 : ℝ),
              (t : ℂ) ^ (s / 2 - 1) * ((jacobiTheta (Complex.I * t) - 1) / 2) := by
          rw [hmellin_h ((1 - s) / 2), hmellin_h (s / 2)]
      _ = ∫ t in Ioi (1 : ℝ),
            ((t : ℂ) ^ ((1 - s) / 2 - 1) + (t : ℂ) ^ (s / 2 - 1)) *
              ((jacobiTheta (Complex.I * t) - 1) / 2) := by
          rw [← integral_add (integrableOn_cpow_mul_thetaTail_Ioi_one ((1 - s) / 2))
            (integrableOn_cpow_mul_thetaTail_Ioi_one (s / 2))]
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
          ring
  rw [completedRiemannZeta_eq, hzeta0]
  ring

/-- Functional equation $\xi(1 - s) = \xi(s)$ for the completed Riemann zeta function, proved
from Riemann's split-integral representation. -/
theorem completedRiemannZeta_functional_equation (s : ℂ) :
    completedRiemannZeta (1 - s) = completedRiemannZeta s := by
  rw [completedRiemannZeta_eq_split_integral (1 - s), completedRiemannZeta_eq_split_integral s,
    sub_sub_cancel, add_comm (1 / (1 - s)) (1 / s)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [add_comm ((t : ℂ) ^ (s / 2 - 1))]

/-! ### Congruence-Semigroup Interpolation and Archimedean Limit -/

/-- Congruence-semigroup $GL_1(\mathbb{Z})$ generating operator
$Q_{s, N}^{GL_1(\mathbb{Z})} = \sum_{n=0}^{\infty} (1 + n N)^{-s} T_{1 + n N}$. -/
@[expose] def gl1CongruenceOp (N : ℕ) (s : ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑' n : ℕ, ((1 + n * N : ℂ) ^ (-s)) * gl1HeckeIntOp (1 + n * N) f x

/-- Definitional equation for `gl1CongruenceOp`. -/
theorem gl1CongruenceOp_def (N : ℕ) (s : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    gl1CongruenceOp N s f x =
      ∑' n : ℕ, ((1 + n * N : ℂ) ^ (-s)) * gl1HeckeIntOp (1 + n * N) f x := rfl

/-- At level $N = 1$, `gl1CongruenceOp 1` coincides with `gl1DiscreteOp`. -/
@[simp]
theorem gl1CongruenceOp_one (s : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    gl1CongruenceOp 1 s f x = gl1DiscreteOp s f x := by
  rw [gl1CongruenceOp_def, gl1DiscreteOp_def]
  refine tsum_congr fun n ↦ ?_
  simp only [Nat.cast_one, mul_one, add_comm (1 : ℂ), add_comm 1 n]

/-- Summability of the congruence-semigroup operator series on `gl1Eisenstein` for $N \neq 0$ and
$1 < \mathrm{Re}(s)$. -/
theorem summable_gl1CongruenceOp_gl1Eisenstein {N : ℕ} (hN : N ≠ 0) {s : ℂ} (hs : 1 < s.re)
    (γ x : ℝ) :
    Summable fun n : ℕ ↦
      ((1 + n * N : ℂ) ^ (-s)) * gl1HeckeIntOp (1 + n * N) (gl1Eisenstein γ) x := by
  have hinj : Function.Injective (fun n : ℕ ↦ 1 + n * N) := by
    intro a b hab
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hN) (add_left_cancel hab)
  have hre : 1 < (s - Complex.I * γ).re := by simpa using hs
  have hsum := (Complex.summable_one_div_nat_cpow.mpr hre).comp_injective hinj
  refine (hsum.mul_right (gl1Eisenstein γ x)).congr fun n ↦ ?_
  rw [Function.comp_apply, gl1HeckeIntOp_gl1Eisenstein]
  have hpos : (1 + n * N : ℂ) ≠ 0 := by exact_mod_cast (by omega : 1 + n * N ≠ 0)
  push_cast
  rw [one_div, ← cpow_neg, ← mul_assoc, ← cpow_add _ _ hpos]
  congr 2
  ring

/-- Eigenfunction action of `gl1CongruenceOp` on `gl1Eisenstein` for $N \neq 0$ and
$1 < \mathrm{Re}(s)$. -/
theorem gl1CongruenceOp_gl1Eisenstein {N : ℕ} (hN : N ≠ 0) {s : ℂ} (hs : 1 < s.re)
    (γ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    gl1CongruenceOp N s (gl1Eisenstein γ) x =
      (∑' n : ℕ, (1 + n * N : ℂ) ^ (-(s - Complex.I * γ))) * gl1Eisenstein γ x := by
  have hψ : gl1Eisenstein γ x ≠ 0 := gl1Eisenstein_ne_zero γ hx
  refine (div_eq_iff hψ).mp ?_
  have hdiv := ((summable_gl1CongruenceOp_gl1Eisenstein hN hs γ x).hasSum.div_const
    (gl1Eisenstein γ x)).tsum_eq
  rw [gl1CongruenceOp_def, ← hdiv]
  refine tsum_congr fun n ↦ ?_
  rw [gl1HeckeIntOp_gl1Eisenstein, ← mul_assoc, mul_div_cancel_right₀ _ hψ]
  have hpos : (1 + n * N : ℂ) ≠ 0 := by exact_mod_cast (by omega : 1 + n * N ≠ 0)
  push_cast
  rw [← cpow_add _ _ hpos]
  congr 2
  ring

/-- Level-$k$ Jacobi theta function
$\Theta_k(z \mid \tau) = \sum_{n \in \mathbb{Z}} \exp(i \pi k \tau n^2 + 2 \pi i k n z)$. -/
@[expose] def thetaLevel (k : ℕ) (z τ : ℂ) : ℂ :=
  ∑' n : ℤ, Complex.exp (Complex.I * Real.pi * k * τ * (n : ℂ) ^ 2 +
    2 * Real.pi * Complex.I * k * n * z)

/-- Definitional equation for `thetaLevel`. -/
theorem thetaLevel_def (k : ℕ) (z τ : ℂ) :
    thetaLevel k z τ =
      ∑' n : ℤ, Complex.exp (Complex.I * Real.pi * k * τ * (n : ℂ) ^ 2 +
        2 * Real.pi * Complex.I * k * n * z) := rfl

/-- Identification of `thetaLevel` with Mathlib's two-variable `jacobiTheta₂`:
$\Theta_k(z \mid \tau) = \theta_2(k z, k \tau)$. -/
theorem thetaLevel_eq_jacobiTheta₂ (k : ℕ) (z τ : ℂ) :
    thetaLevel k z τ = jacobiTheta₂ ((k : ℂ) * z) ((k : ℂ) * τ) := by
  rw [thetaLevel_def, jacobiTheta₂]
  exact tsum_congr fun n ↦ by rw [jacobiTheta₂_term]; congr 1; ring

/-- Summability of the level-$k$ theta series for $k \neq 0$ and $0 < \mathrm{Im}(\tau)$. -/
theorem summable_thetaLevel {k : ℕ} (hk : k ≠ 0) (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun n : ℤ ↦
      Complex.exp (Complex.I * Real.pi * k * τ * (n : ℂ) ^ 2 +
        2 * Real.pi * Complex.I * k * n * z) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have him : 0 < ((k : ℂ) * τ).im := by
    rw [← ofReal_natCast, im_ofReal_mul]; exact mul_pos hk_pos hτ
  refine ((summable_jacobiTheta₂_term_iff ((k : ℂ) * z) ((k : ℂ) * τ)).mpr him).congr fun n ↦ ?_
  rw [jacobiTheta₂_term]; congr 1; ring

/-- Congruence theta-constant
$\Theta^{(N)}(0 \mid \tau) = \sum_{n \in \mathbb{Z}} \exp(i \pi \tau (1 + N n)^2)$. -/
@[expose] def gl1CongruenceTheta (N : ℕ) (τ : ℂ) : ℂ :=
  ∑' n : ℤ, Complex.exp (Complex.I * Real.pi * τ * (1 + N * n : ℂ) ^ 2)

/-- Definitional equation for `gl1CongruenceTheta`. -/
theorem gl1CongruenceTheta_def (N : ℕ) (τ : ℂ) :
    gl1CongruenceTheta N τ =
      ∑' n : ℤ, Complex.exp (Complex.I * Real.pi * τ * (1 + N * n : ℂ) ^ 2) := rfl

/-- Summability of `gl1CongruenceTheta` for $N \neq 0$ and $0 < \mathrm{Im}(\tau)$. -/
theorem summable_gl1CongruenceTheta {N : ℕ} (hN : N ≠ 0) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun n : ℤ ↦ Complex.exp (Complex.I * Real.pi * τ * (1 + N * n : ℂ) ^ 2) := by
  have hN2 : N ^ 2 ≠ 0 := pow_ne_zero 2 hN
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  refine ((summable_thetaLevel hN2 (τ / N) hτ).mul_left
    (Complex.exp (Complex.I * Real.pi * τ))).congr fun n ↦ ?_
  rw [← Complex.exp_add]; congr 1; push_cast; field_simp; ring

/-- Relation between the congruence theta-constant and the level-$N^2$ Jacobi theta function:
$\Theta^{(N)}(0 \mid \tau) = e^{i \pi \tau} \Theta_{N^2}(\tau / N \mid \tau)$
for $N \neq 0$ and $0 < \mathrm{Im}(\tau)$. -/
theorem gl1CongruenceTheta_eq_thetaLevel {N : ℕ} (hN : N ≠ 0) {τ : ℂ} (hτ : 0 < τ.im) :
    gl1CongruenceTheta N τ =
      Complex.exp (Complex.I * Real.pi * τ) * thetaLevel (N ^ 2) (τ / N) τ := by
  have hN2 : N ^ 2 ≠ 0 := pow_ne_zero 2 hN
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [gl1CongruenceTheta_def, thetaLevel_def,
    ← (summable_thetaLevel hN2 (τ / N) hτ).tsum_mul_left]
  exact tsum_congr fun n ↦ by rw [← Complex.exp_add]; congr 1; push_cast; field_simp; ring

/-- Modified congruence-semigroup global Hecke-Baxter kernel
$\widehat{Q}_{s, N}^{GL_1}(x) = \frac{1}{2} |x|^s \Theta^{(N)}(0 \mid i x^2)$. -/
@[expose] def gl1CongruenceKernel (N : ℕ) (s : ℂ) (x : ℝ) : ℂ :=
  (1 / 2 : ℂ) * ((|x| : ℝ) : ℂ) ^ s * gl1CongruenceTheta N (Complex.I * (x ^ 2 : ℝ))

/-- Definitional equation for `gl1CongruenceKernel`. -/
theorem gl1CongruenceKernel_def (N : ℕ) (s : ℂ) (x : ℝ) :
    gl1CongruenceKernel N s x =
      (1 / 2 : ℂ) * ((|x| : ℝ) : ℂ) ^ s * gl1CongruenceTheta N (Complex.I * (x ^ 2 : ℝ)) := rfl

/-- Evenness of `gl1CongruenceKernel` under $O_1 = \{\pm 1\}$. -/
@[simp]
theorem gl1CongruenceKernel_neg (N : ℕ) (s : ℂ) (x : ℝ) :
    gl1CongruenceKernel N s (-x) = gl1CongruenceKernel N s x := by
  simp only [gl1CongruenceKernel_def, abs_neg, neg_sq]

private lemma sq_le_sq_one_add_mul {N : ℕ} (hN : 2 ≤ N) (n : ℤ) :
    (n : ℝ) ^ 2 ≤ (1 + (N : ℝ) * n) ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hN1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have hlow : |(n : ℝ)| ≤ |1 + (N : ℝ) * n| := by
      rcases lt_or_gt_of_ne hn with hneg | hpos
      · have hneg' : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
        have hpos_m : (1 : ℝ) ≤ -(n : ℝ) := by linarith
        have hprod : (N : ℝ) * (-(n : ℝ)) - 1 ≥ -(n : ℝ) := by nlinarith
        rw [abs_of_neg (by exact_mod_cast hneg), abs_of_nonpos (by nlinarith)]
        linarith
      · have hpos' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hpos
        rw [abs_of_pos (by exact_mod_cast hpos), abs_of_nonneg (by positivity)]
        nlinarith
    calc
      (n : ℝ) ^ 2 = |(n : ℝ)| ^ 2 := (sq_abs _).symm
      _ ≤ |1 + (N : ℝ) * n| ^ 2 := by gcongr
      _ = (1 + (N : ℝ) * n) ^ 2 := sq_abs _

/-- Limit of the congruence theta-constant as $N \to \infty$ for $x \neq 0$:
$\lim_{N \to \infty} \Theta^{(N)}(0 \mid i x^2) = e^{-\pi x^2}$. -/
theorem tendsto_gl1CongruenceTheta_atTop {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun N : ℕ ↦ gl1CongruenceTheta N (Complex.I * (x ^ 2 : ℝ)))
      atTop (nhds (Complex.exp (-(Real.pi : ℂ) * (x ^ 2 : ℝ)))) := by
  have hxsq : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  let f : ℕ → ℤ → ℂ := fun N n ↦
    Complex.exp (Complex.I * Real.pi * (Complex.I * (x ^ 2 : ℝ)) * (1 + N * n : ℂ) ^ 2)
  let g : ℤ → ℂ := fun n ↦ if n = 0 then Complex.exp (-(Real.pi : ℂ) * (x ^ 2 : ℝ)) else 0
  let bound : ℤ → ℝ := fun n ↦ Real.exp (-Real.pi * x ^ 2 * (n : ℝ) ^ 2)
  have hf_eq (N : ℕ) (n : ℤ) :
      f N n = (Real.exp (-Real.pi * x ^ 2 * (1 + (N : ℝ) * n) ^ 2) : ℂ) := by
    simp only [f, ofReal_exp]
    congr 1
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hsum_bound : Summable bound := by
    have him : 0 < (Complex.I * ((x ^ 2 : ℝ) : ℂ)).im := by
      rw [mul_comm, im_ofReal_mul, I_im, mul_one]
      exact hxsq
    have h0 := (summable_jacobiTheta₂_term_iff 0 (Complex.I * ((x ^ 2 : ℝ) : ℂ))).mpr him
    refine h0.norm.congr fun n ↦ ?_
    rw [norm_jacobiTheta₂_term, zero_im, mul_zero, sub_zero, mul_comm Complex.I _, im_ofReal_mul,
      I_im, mul_one]
    simp only [bound]
    ring_nf
  have hlim : ∀ n : ℤ, Tendsto (fun N : ℕ ↦ f N n) atTop (nhds (g n)) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [f, g, ↓reduceIte, Int.cast_zero, mul_zero, add_zero, one_pow, mul_one]
      have hc :
          Complex.I * Real.pi * (Complex.I * (x ^ 2 : ℝ)) = -(Real.pi : ℂ) * (x ^ 2 : ℝ) := by
        ring_nf
        rw [Complex.I_sq]
        ring
      rw [hc]
      exact tendsto_const_nhds
    · simp only [g, hn, ↓reduceIte]
      have hre : Tendsto (fun N : ℕ ↦ -Real.pi * x ^ 2 * (1 + (N : ℝ) * n) ^ 2) atTop atBot := by
        have hlin : Tendsto (fun N : ℕ ↦ |(1 + (N : ℝ) * n)|) atTop atTop := by
          have hn_abs : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
          refine tendsto_atTop_mono (fun N : ℕ ↦ ?_)
            ((tendsto_natCast_atTop_atTop.atTop_mul_const hn_abs).atTop_add
              (tendsto_const_nhds (x := (-1 : ℝ))))
          calc
            (N : ℝ) * |(n : ℝ)| + (-1) = |(N : ℝ) * n| - |1| := by
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N), abs_one, sub_eq_add_neg]
            _ ≤ |(N : ℝ) * n + 1| := abs_sub_abs_le_abs_add ((N : ℝ) * n) 1
            _ = |1 + (N : ℝ) * n| := by rw [add_comm]
        have hsq : Tendsto (fun N : ℕ ↦ (1 + (N : ℝ) * n) ^ 2) atTop atTop := by
          have hpow := (tendsto_pow_atTop two_ne_zero).comp hlin
          simpa only [Function.comp_def, sq_abs] using hpow
        have hneg : -Real.pi * x ^ 2 < 0 := by nlinarith [Real.pi_pos, hxsq]
        exact hsq.const_mul_atTop_of_neg hneg
      have hexp : Tendsto (fun N : ℕ ↦ Real.exp (-Real.pi * x ^ 2 * (1 + (N : ℝ) * n) ^ 2))
          atTop (nhds 0) := Real.tendsto_exp_atBot.comp hre
      have hc : Tendsto (fun N : ℕ ↦ (Real.exp (-Real.pi * x ^ 2 * (1 + (N : ℝ) * n) ^ 2) : ℂ))
          atTop (nhds ((0 : ℝ) : ℂ)) := (Complex.continuous_ofReal.tendsto 0).comp hexp
      rw [ofReal_zero] at hc
      exact hc.congr fun N ↦ (hf_eq N n).symm
  have hbound : ∀ᶠ N : ℕ in atTop, ∀ n : ℤ, ‖f N n‖ ≤ bound n := by
    filter_upwards [eventually_ge_atTop 2] with N hN n
    rw [hf_eq N n, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    have hsq := sq_le_sq_one_add_mul hN n
    nlinarith [mul_pos Real.pi_pos hxsq]
  have htannery := tendsto_tsum_of_dominated_convergence hsum_bound hlim hbound
  have hsum_g : ∑' n : ℤ, g n = Complex.exp (-(Real.pi : ℂ) * (x ^ 2 : ℝ)) := by
    simp [g, tsum_ite_eq]
  rw [hsum_g] at htannery
  exact htannery.congr fun N ↦ (gl1CongruenceTheta_def N _).symm

/-- Regularization limit of the modified congruence-semigroup global kernel as $N \to \infty$:
$\lim_{N \to \infty} \widehat{Q}_{s, N}^{GL_1}(x) = \frac{1}{2} Q_s^{GL_1(\mathbb{R})}(x)$
for $x \neq 0$ and all $s \in \mathbb{C}$. -/
theorem tendsto_gl1CongruenceKernel_atTop (s : ℂ) {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun N : ℕ ↦ gl1CongruenceKernel N s x)
      atTop (nhds ((1 / 2 : ℂ) * gl1ArchKernel s x)) := by
  have htheta := (tendsto_gl1CongruenceTheta_atTop hx).const_mul ((1 / 2 : ℂ) * ((|x| : ℝ) : ℂ) ^ s)
  have hlim :
      (1 / 2 : ℂ) * ((|x| : ℝ) : ℂ) ^ s * Complex.exp (-(Real.pi : ℂ) * (x ^ 2 : ℝ)) =
        (1 / 2 : ℂ) * gl1ArchKernel s x := by
    rw [gl1ArchKernel_def, ofReal_exp]
    push_cast
    ring
  rw [hlim] at htheta
  exact htheta.congr fun N ↦ (gl1CongruenceKernel_def N s x).symm

/-- Discrepancy witness for eq. `(2.41)` / lines 963–965: for every $s \in \mathbb{C}$ and
$x \ne 0$, the $N \to \infty$ limit $\frac{1}{2} Q_s^{GL_1(\mathbb{R})}(x)$ of
$\widehat{Q}_{s,N}^{GL_1}(x)$ differs from $Q_s^{GL_1(\mathbb{R})}(x)$. -/
theorem gl1CongruenceKernel_limit_ne_gl1ArchKernel (s : ℂ) {x : ℝ} (hx : x ≠ 0) :
    (1 / 2 : ℂ) * gl1ArchKernel s x ≠ gl1ArchKernel s x := by
  intro h
  have h0 : gl1ArchKernel s x = 0 := by linear_combination -2 * h
  rw [gl1ArchKernel_def] at h0
  rcases mul_eq_zero.mp h0 with hpow | hexp
  · exact (Complex.cpow_ne_zero_iff.mpr
      (Or.inl (Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hx)))) hpow
  · exact Real.exp_ne_zero _ (Complex.ofReal_eq_zero.mp hexp)

/-- Concrete evaluation at $s = 0$, $x = 1$: the $N \to \infty$ limit of
$\widehat{Q}_{0,N}^{GL_1}(1)$ is $\frac{1}{2} e^{-\pi} \ne e^{-\pi}$. -/
theorem gl1CongruenceKernel_limit_zero_one_ne :
    (1 / 2 : ℂ) * gl1ArchKernel 0 1 ≠ gl1ArchKernel 0 1 :=
  gl1CongruenceKernel_limit_ne_gl1ArchKernel 0 one_ne_zero

end HeckeBaxter
end Papers.arxiv_2507_09979

end
