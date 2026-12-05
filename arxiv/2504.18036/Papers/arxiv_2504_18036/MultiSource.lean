module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Won-Kwang Park, "Direct sampling method to
   retrieve small objects from two-dimensional limited-aperture scattered field data",
   arXiv:2504.18036 (v1), https://arxiv.org/abs/2504.18036, DOI:
   https://doi.org/10.3390/math13182923. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_18036.SingleSource

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Multi-Source DSM Indicator Function and Asymptotic Structure (Theorem 4.1)

This module formalizes Sections 4.1–4.2 of Won-Kwang Park, *Direct sampling method to retrieve
small objects from two-dimensional limited-aperture scattered field data* (`arXiv:2504.18036v1`),
covering the multi-source indicator $\mathfrak{F}_{\mathrm{MSM}}(\mathbf{r}, C)$, the
Fourier-Bessel orthogonality identities `\eqref{Term1}`–`\eqref{Term4}`, and **Theorem 4.1**
(`\label{Theorem_Multiple}`, `\eqref{Structure_Multiple}`).

## Main declarations

* **Multi-source vectors and indicator (`\label{sec:4}`, `\eqref{TestVector_Transmitter}`,
  `\eqref{IndicatorFunction_Multiple}`)**:
  - `multiSourceVec`: multi-source measurement arrangement $\mathbb{M}(C) \in \mathbb{C}^M$ with
    entries $\langle \mathbb{S}(C, m), \mathbb{Q}(\mathbf{r}) \rangle_{\ell^2(\mathcal{Q})}$.
  - `txTestVec`: transmitter Green's test vector $\mathbb{P}(\mathbf{r}) =
    (G(\mathbf{p}_m, \mathbf{r}))_{m=1}^M$.
  - `dsmIndicatorMultiple`, `dsmIndicatorMultiple_mem_Icc`: multi-source limited-aperture DSM
    indicator $\mathfrak{F}_{\mathrm{MSM}}(\mathbf{r}, C) \in [0, 1]$.
* **Structural kernels and Fourier orthogonality**:
  - `multiSourceLambda`, `multiSourceLambdaPaper`: target-contribution integral
    $\Lambda(\mathbf{r})$ (both the exact series with $+1$ coefficients from `disturbFactor1`
    and the un-alternated $(-1)^p$ series written on line 427 of `DSM.tex`).
  - `multiSourceGamma`, `multiSourceGammaPaper`,
    `norm_multiSourceGamma_eq_norm_multiSourceGammaPaper`: converted-constant artifact term
    $\Gamma(\mathbf{r})$ with exact phase $-i e^{-ik(P+Q)}$ versus the unphased form on line 429
    of `DSM.tex`.
  - `integral_cexp_inner_unitVec2D_eq_besselJ_zero`, `integral_cexp_inner_unitVec2D_mul_cos_eq`,
    `integral_activeArc_angular_avg_eq`, `integral_missingArc_angular_avg_eq`: exact $2\pi$-periodic
    Fourier orthogonality identities `\eqref{Term1}`–`\eqref{Term4}`.
  - `norm_l2Inner_multiSource_sub_asymp_le`, `abs_dsmIndicatorMultiple_sub_structure_le`:
    **Theorem 4.1** (`\eqref{Structure_Multiple}`) establishing the asymptotic Bessel-squared
    structure of $\mathfrak{F}_{\mathrm{MSM}}(\mathbf{r}, C)$ in the far-field dense-aperture
    regime with explicit quantitative error bounds.

## Source correspondence

* `DSM.tex` (`arXiv:2504.18036v1`):
  - Section 4.1 (`\eqref{TestVector_Transmitter}`, `\eqref{IndicatorFunction_Multiple}`,
    lines 385–417): `multiSourceVec`, `txTestVec`, `dsmIndicatorMultiple`.
  - Section 4.2 (`\label{Theorem_Multiple}`, `\eqref{Structure_Multiple}`, `\eqref{Term}`,
    `\eqref{Term1}`–`\eqref{Term4}`, lines 421–467): `multiSourceLambda`, `multiSourceGamma`,
    `integral_activeArc_angular_avg_eq`, `integral_missingArc_angular_avg_eq`,
    `norm_l2Inner_multiSource_sub_asymp_le`, `abs_dsmIndicatorMultiple_sub_structure_le`.

## Formalization Notes

See `README.md#formalization-notes` regarding the $(-1)^p$ vs $+1$ coefficient in
$\Lambda(\mathbf{r})$ (`DSM.tex` line 427) and the unit-modulus phase $-i e^{-ik(P+Q)}$ in
$\Gamma(\mathbf{r})$ (`DSM.tex` line 429).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped InnerProductSpace Real RealInnerProductSpace Topology

namespace Papers.arxiv_2504_18036

/-! ### Multi-source DSM vectors and indicator -/

/-- Multi-source measurement arrangement $\mathbb{M}(C) \in \mathbb{C}^M$ (`DSM.tex` lines
387–392) whose $m$-th component is
$\langle \mathbb{S}(C, m), \mathbb{Q}(\mathbf{r}) \rangle_{\ell^2(\mathcal{Q})}$. -/
def multiSourceVec {M N : ℕ} (uScat : Fin N → Fin M → ℂ) (k Q α : ℝ) (C : ℂ)
    (r : EuclideanSpace ℝ (Fin 2)) : Fin M → ℂ :=
  fun m ↦ l2Inner (convertedMeasurement uScat α C m) (rxTestVec k Q N r)

/-- Entry formula for `multiSourceVec`. -/
@[simp]
theorem multiSourceVec_apply {M N : ℕ} (uScat : Fin N → Fin M → ℂ) (k Q α : ℝ) (C : ℂ)
    (r : EuclideanSpace ℝ (Fin 2)) (m : Fin M) :
    multiSourceVec uScat k Q α C r m =
      l2Inner (convertedMeasurement uScat α C m) (rxTestVec k Q N r) :=
  rfl

/-- Transmitter Green's test vector $\mathbb{P}(\mathbf{r}) =
(G(\mathbf{p}_m, \mathbf{r}))_{m=1}^M$ (`\eqref{TestVector_Transmitter}`, line 403). -/
def txTestVec (k P : ℝ) (M : ℕ) (r : EuclideanSpace ℝ (Fin 2)) : Fin M → ℂ :=
  fun m ↦ helmholtzGreen2D k (txPos P M m) r

/-- Entry formula for `txTestVec`. -/
@[simp]
theorem txTestVec_apply (k P : ℝ) (M : ℕ) (r : EuclideanSpace ℝ (Fin 2)) (m : Fin M) :
    txTestVec k P M r m = helmholtzGreen2D k (txPos P M m) r :=
  rfl

/-- Multi-source limited-aperture DSM indicator function
$\mathfrak{F}_{\mathrm{MSM}}(\mathbf{r}, C)$ (`\eqref{IndicatorFunction_Multiple}`, line 415). -/
def dsmIndicatorMultiple {M N : ℕ} (uScat : Fin N → Fin M → ℂ) (k P Q α : ℝ) (C : ℂ)
    (r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  classicalIndicator (multiSourceVec uScat k Q α C r) (txTestVec k P M r)

/-- Definitional unfolding of `dsmIndicatorMultiple`. -/
@[simp]
theorem dsmIndicatorMultiple_def {M N : ℕ} (uScat : Fin N → Fin M → ℂ) (k P Q α : ℝ) (C : ℂ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    dsmIndicatorMultiple uScat k P Q α C r =
      classicalIndicator (multiSourceVec uScat k Q α C r) (txTestVec k P M r) :=
  rfl

/-- Boundedness $0 \le \mathfrak{F}_{\mathrm{MSM}}(\mathbf{r}, C) \le 1$. -/
theorem dsmIndicatorMultiple_mem_Icc {M N : ℕ} (uScat : Fin N → Fin M → ℂ) (k P Q α : ℝ)
    (C : ℂ) (r : EuclideanSpace ℝ (Fin 2)) :
    dsmIndicatorMultiple uScat k P Q α C r ∈ Icc 0 1 :=
  ⟨classicalIndicator_nonneg _ _, classicalIndicator_le_one _ _⟩

/-! ### Multi-source structural kernels $\Lambda$ and $\Gamma$ -/

/-- Exact multi-source target-contribution integral $\Lambda_{\mathrm{exact}}(\mathbf{r})$
obtained from averaging $e^{ik\langle\boldsymbol{\vartheta}_m, \mathbf{r}-\mathbf{r}'\rangle}
(J_0(k\|\mathbf{r}-\mathbf{r}'\|) + \mathcal{E}_{1,\mathrm{exact}})$ over $\vartheta_m$ (where
$(-i)^p i^p = 1$):
$$\Lambda_{\mathrm{exact}}(\mathbf{r}) = \frac{\#[\mathcal{I}(m)]}{8\sqrt{PQ}\pi}
  \int_D \mathcal{O}(\mathbf{r}')\left(J_0(k\|\mathbf{r}-\mathbf{r}'\|)^2 +
  2\sum_{p=1}^\infty J_p(k\|\mathbf{r}-\mathbf{r}'\|)^2 \mathrm{sinc}(p(\pi-\alpha))\right)
  \,\mathrm{d}\mathbf{r}'.$$ -/
def multiSourceLambda (k P Q : ℝ) (activeCount : ℕ) (D : Set (EuclideanSpace ℝ (Fin 2)))
    (O : EuclideanSpace ℝ (Fin 2) → ℝ) (α : ℝ) (r : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (((activeCount : ℝ) / (8 * Real.sqrt (P * Q) * Real.pi) : ℝ) : ℂ) *
    ∫ r' in D, (O r' : ℂ) *
      (((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) ^ 2) +
        2 * ∑' p : ℕ, ((Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖) : ℂ) ^ 2) *
          (Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α)) : ℂ))

/-- Definitional unfolding of `multiSourceLambda`. -/
theorem multiSourceLambda_def (k P Q : ℝ) (activeCount : ℕ) (D : Set (EuclideanSpace ℝ (Fin 2)))
    (O : EuclideanSpace ℝ (Fin 2) → ℝ) (α : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    multiSourceLambda k P Q activeCount D O α r =
      (((activeCount : ℝ) / (8 * Real.sqrt (P * Q) * Real.pi) : ℝ) : ℂ) *
        ∫ r' in D, (O r' : ℂ) *
          (((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) ^ 2) +
            2 * ∑' p : ℕ, ((Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖) : ℂ) ^ 2) *
              (Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α)) : ℂ)) :=
  rfl

/-- Multi-source target integral $\Lambda(\mathbf{r})$ as written on line 427 of `DSM.tex`
(with alternating $(-1)^p$ inherited from `disturbFactor1Paper`). -/
def multiSourceLambdaPaper (k P Q : ℝ) (activeCount : ℕ) (D : Set (EuclideanSpace ℝ (Fin 2)))
    (O : EuclideanSpace ℝ (Fin 2) → ℝ) (α : ℝ) (r : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (((activeCount : ℝ) / (8 * Real.sqrt (P * Q) * Real.pi) : ℝ) : ℂ) *
    ∫ r' in D, (O r' : ℂ) *
      (((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) ^ 2) +
        2 * ∑' p : ℕ, (-1 : ℂ) ^ (p + 1) *
          ((Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖) : ℂ) ^ 2) *
          (Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α)) : ℂ))

/-- Phase-exact multi-source converted-constant term $\Gamma_{\mathrm{exact}}(\mathbf{r})$
obtained by dividing `\eqref{Term}` (`DSM.tex` line 464) by $\frac{M}{8\pi\sqrt{PQ}}$:
$$\Gamma_{\mathrm{exact}}(\mathbf{r}) =
  \frac{-i C \#[\mathcal{J}(m)] e^{-i k (P + Q)}}{k}
  \left(J_0(k\|\mathbf{r}\|)^2 +
  2\sum_{q=1}^\infty (-1)^q J_q(k\|\mathbf{r}\|)^2 \mathrm{sinc}(q\alpha)\right).$$ -/
def multiSourceGamma (k P Q : ℝ) (missingCount : ℕ) (C : ℂ) (α : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (-I * C * (missingCount : ℂ) * Complex.exp (-I * ((k * (P + Q) : ℝ) : ℂ)) / (k : ℂ)) *
    (((Real.besselJ 0 (k * ‖r‖) : ℂ) ^ 2) +
      2 * ∑' q : ℕ, (-1 : ℂ) ^ (q + 1) *
        ((Real.besselJ ((q + 1 : ℕ) : ℝ) (k * ‖r‖) : ℂ) ^ 2) *
        (Real.sinc (((q + 1 : ℕ) : ℝ) * α) : ℂ))

/-- Definitional unfolding of `multiSourceGamma`. -/
theorem multiSourceGamma_def (k P Q : ℝ) (missingCount : ℕ) (C : ℂ) (α : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    multiSourceGamma k P Q missingCount C α r =
      (-I * C * (missingCount : ℂ) * Complex.exp (-I * ((k * (P + Q) : ℝ) : ℂ)) / (k : ℂ)) *
        (((Real.besselJ 0 (k * ‖r‖) : ℂ) ^ 2) +
          2 * ∑' q : ℕ, (-1 : ℂ) ^ (q + 1) *
            ((Real.besselJ ((q + 1 : ℕ) : ℝ) (k * ‖r‖) : ℂ) ^ 2) *
            (Real.sinc (((q + 1 : ℕ) : ℝ) * α) : ℂ)) :=
  rfl

/-- Unphased multi-source converted-constant term $\Gamma(\mathbf{r})$ as written on line 429 of
`DSM.tex`. -/
def multiSourceGammaPaper (k : ℝ) (missingCount : ℕ) (C : ℂ) (α : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (C * (missingCount : ℂ) / (k : ℂ)) *
    (((Real.besselJ 0 (k * ‖r‖) : ℂ) ^ 2) +
      2 * ∑' q : ℕ, (-1 : ℂ) ^ (q + 1) *
        ((Real.besselJ ((q + 1 : ℕ) : ℝ) (k * ‖r‖) : ℂ) ^ 2) *
        (Real.sinc (((q + 1 : ℕ) : ℝ) * α) : ℂ))

/-- Definitional unfolding lemma for `multiSourceGammaPaper`. -/
theorem multiSourceGammaPaper_def (k : ℝ) (missingCount : ℕ) (C : ℂ) (α : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    multiSourceGammaPaper k missingCount C α r =
      (C * (missingCount : ℂ) / (k : ℂ)) *
        (((Real.besselJ 0 (k * ‖r‖) : ℂ) ^ 2) +
          2 * ∑' q : ℕ, (-1 : ℂ) ^ (q + 1) *
            ((Real.besselJ ((q + 1 : ℕ) : ℝ) (k * ‖r‖) : ℂ) ^ 2) *
            (Real.sinc (((q + 1 : ℕ) : ℝ) * α) : ℂ)) := rfl

/-- Both forms of $\Gamma(\mathbf{r})$ vanish identically when $C = 0$. -/
@[simp]
theorem multiSourceGamma_zero_C (k P Q : ℝ) (missingCount : ℕ) (α : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    multiSourceGamma k P Q missingCount 0 α r = 0 := by
  simp [multiSourceGamma]

/-- Unphased $\Gamma(\mathbf{r})$ also vanishes identically when $C = 0$. -/
@[simp]
theorem multiSourceGammaPaper_zero_C (k : ℝ) (missingCount : ℕ) (α : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    multiSourceGammaPaper k missingCount 0 α r = 0 := by
  simp [multiSourceGammaPaper]

/-- Equality of moduli $\|\Gamma_{\mathrm{exact}}(\mathbf{r})\| = \|\Gamma(\mathbf{r})\|$ for
all parameters. -/
theorem norm_multiSourceGamma_eq_norm_multiSourceGammaPaper (k P Q : ℝ) (missingCount : ℕ)
    (C : ℂ) (α : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    ‖multiSourceGamma k P Q missingCount C α r‖ =
      ‖multiSourceGammaPaper k missingCount C α r‖ := by
  have hexp : ‖Complex.exp (-I * ((k * (P + Q) : ℝ) : ℂ))‖ = 1 := by
    rw [show -I * ((k * (P + Q) : ℝ) : ℂ) = ((-(k * (P + Q)) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  simp only [multiSourceGamma, multiSourceGammaPaper, norm_div, norm_mul, norm_neg,
    Complex.norm_I, one_mul, hexp, mul_one]

/-- Summability of the Bessel-squared series in `multiSourceLambda`. -/
theorem summable_multiSourceLambda_series (x a : ℝ) :
    Summable fun p : ℕ ↦
      ((Real.besselJ ((p + 1 : ℕ) : ℝ) x : ℂ) ^ 2) *
        (Real.sinc (((p + 1 : ℕ) : ℝ) * a) : ℂ) := by
  refine Summable.of_norm ((summable_abs_besselJ_succ x).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun p ↦ ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_eq_abs]
  calc |Real.besselJ ((p + 1 : ℕ) : ℝ) x| ^ 2 * |Real.sinc (((p + 1 : ℕ) : ℝ) * a)|
      = |Real.besselJ ((p + 1 : ℕ) : ℝ) x| *
          (|Real.besselJ ((p + 1 : ℕ) : ℝ) x| * |Real.sinc (((p + 1 : ℕ) : ℝ) * a)|) := by ring
    _ ≤ |Real.besselJ ((p + 1 : ℕ) : ℝ) x| * (1 * 1) := by
        gcongr
        · exact Real.abs_besselJ_natCast_le_one (p + 1) x
        · exact Real.abs_sinc_le_one _
    _ = |Real.besselJ ((p + 1 : ℕ) : ℝ) x| := by ring

/-- Summability of the alternating Bessel-squared series in `multiSourceGamma`. -/
theorem summable_multiSourceGamma_series (x a : ℝ) :
    Summable fun q : ℕ ↦
      (-1 : ℂ) ^ (q + 1) * ((Real.besselJ ((q + 1 : ℕ) : ℝ) x : ℂ) ^ 2) *
        (Real.sinc (((q + 1 : ℕ) : ℝ) * a) : ℂ) := by
  refine Summable.of_norm ((summable_abs_besselJ_succ x).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun q ↦ ?_)
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs]
  calc |Real.besselJ ((q + 1 : ℕ) : ℝ) x| ^ 2 * |Real.sinc (((q + 1 : ℕ) : ℝ) * a)|
      = |Real.besselJ ((q + 1 : ℕ) : ℝ) x| *
          (|Real.besselJ ((q + 1 : ℕ) : ℝ) x| * |Real.sinc (((q + 1 : ℕ) : ℝ) * a)|) := by ring
    _ ≤ |Real.besselJ ((q + 1 : ℕ) : ℝ) x| * (1 * 1) := by
        gcongr
        · exact Real.abs_besselJ_natCast_le_one (q + 1) x
        · exact Real.abs_sinc_le_one _
    _ = |Real.besselJ ((q + 1 : ℕ) : ℝ) x| := by ring

/-! ### Fourier orthogonality identities (`\eqref{Term1}`–`\eqref{Term4}`) -/

/-- Zeroth-order Bessel angular average (`\eqref{Term1}`, `\eqref{Term3}`, lines 442 & 454):
$$\frac{1}{2\pi}\int_0^{2\pi} e^{i k \langle \boldsymbol{\vartheta}, \mathbf{v} \rangle}
\,\mathrm{d}\vartheta = J_0(k\|\mathbf{v}\|).$$ -/
theorem integral_cexp_inner_unitVec2D_eq_besselJ_zero (k : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (I * (k : ℂ) * (⟪unitVec2D θ, v⟫_ℝ : ℂ)) =
      (Real.besselJ 0 (k * ‖v‖) : ℂ) := by
  have hfun : (fun θ : ℝ ↦ Complex.exp (I * (k : ℂ) * (⟪unitVec2D θ, v⟫_ℝ : ℂ))) =
      fun θ : ℝ ↦
        Complex.exp (I * ((k * ‖v‖ : ℝ) : ℂ) * (Real.cos (θ - polarAngle v) : ℂ)) := by
    ext θ
    rw [inner_unitVec2D_eq_norm_mul_cos θ v]
    congr 1
    push_cast
    ring
  rw [hfun, Real.integral_exp_I_mul_cos_sub (k * ‖v‖) (polarAngle v)]
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity [Real.pi_pos])
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp [hpi]

/-- Higher-order Fourier-Bessel orthogonality (`\eqref{Term2}`, `\eqref{Term4}`, lines 447 & 458):
$$\frac{1}{2\pi}\int_0^{2\pi} e^{i k \langle \boldsymbol{\vartheta}, \mathbf{v} \rangle}
\cos\big(q(\vartheta - \phi)\big)\,\mathrm{d}\vartheta = i^q J_q(k\|\mathbf{v}\|)$$
for $\mathbf{v} = \|\mathbf{v}\|(\cos\phi, \sin\phi)$. -/
theorem integral_cexp_inner_unitVec2D_mul_cos_eq (k : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (q : ℕ) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (I * (k : ℂ) * (⟪unitVec2D θ, v⟫_ℝ : ℂ)) *
          (Real.cos ((q : ℝ) * (θ - polarAngle v)) : ℂ) =
      I ^ q * (Real.besselJ (q : ℝ) (k * ‖v‖) : ℂ) := by
  let g (θ : ℝ) : ℂ :=
    Complex.exp (I * (q : ℂ) * ((θ : ℂ) - (polarAngle v : ℂ))) *
      Complex.exp (I * ((k * ‖v‖ : ℝ) : ℂ) * (Real.cos (θ - polarAngle v) : ℂ))
  have hg_cont : Continuous g := by
    dsimp only [g]
    fun_prop
  have hg_per : Function.Periodic g (2 * Real.pi) := by
    intro θ
    dsimp only [g]
    have h1 : Complex.exp (I * (q : ℂ) * (((θ + 2 * Real.pi : ℝ) : ℂ) - (polarAngle v : ℂ))) =
        Complex.exp (I * (q : ℂ) * ((θ : ℂ) - (polarAngle v : ℂ))) := by
      have hexp : I * (q : ℂ) * (((θ + 2 * Real.pi : ℝ) : ℂ) - (polarAngle v : ℂ)) =
          I * (q : ℂ) * ((θ : ℂ) - (polarAngle v : ℂ)) + (q : ℕ) * (2 * Real.pi * I) := by
        push_cast; ring
      rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    have h2 : Real.cos (θ + 2 * Real.pi - polarAngle v) = Real.cos (θ - polarAngle v) := by
      rw [show θ + 2 * Real.pi - polarAngle v = (θ - polarAngle v) + 2 * Real.pi by ring,
        Real.cos_add_two_pi]
    rw [h1, h2]
  have hg_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ =
      2 * (Real.pi : ℂ) * I ^ q * (Real.besselJ (q : ℝ) (k * ‖v‖) : ℂ) :=
    Real.integral_jacobiAnger_sub q (k * ‖v‖) (polarAngle v)
  have hg_refl : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-I * (q : ℂ) * ((θ : ℂ) - (polarAngle v : ℂ))) *
        Complex.exp (I * ((k * ‖v‖ : ℝ) : ℂ) * (Real.cos (θ - polarAngle v) : ℂ)) =
      2 * (Real.pi : ℂ) * I ^ q * (Real.besselJ (q : ℝ) (k * ‖v‖) : ℂ) := by
    have hsub : (fun θ : ℝ ↦
        Complex.exp (-I * (q : ℂ) * ((θ : ℂ) - (polarAngle v : ℂ))) *
          Complex.exp (I * ((k * ‖v‖ : ℝ) : ℂ) * (Real.cos (θ - polarAngle v) : ℂ))) =
        fun θ : ℝ ↦ g (2 * polarAngle v - θ) := by
      ext θ
      dsimp only [g]
      have h1 :
          Complex.exp (I * (q : ℂ) * (((2 * polarAngle v - θ : ℝ) : ℂ) - (polarAngle v : ℂ))) =
          Complex.exp (-I * (q : ℂ) * ((θ : ℂ) - (polarAngle v : ℂ))) := by
        congr 1; push_cast; ring
      have h2 : Real.cos (2 * polarAngle v - θ - polarAngle v) = Real.cos (θ - polarAngle v) := by
        rw [show 2 * polarAngle v - θ - polarAngle v = -(θ - polarAngle v) by ring, Real.cos_neg]
      rw [h1, h2]
    rw [hsub, intervalIntegral.integral_comp_sub_left g (2 * polarAngle v),
      show 2 * polarAngle v - 0 = (2 * polarAngle v - 2 * Real.pi) + 2 * Real.pi by ring,
      hg_per.intervalIntegral_add_eq (2 * polarAngle v - 2 * Real.pi) 0, zero_add, hg_int]
  have hfun : (fun θ : ℝ ↦
      Complex.exp (I * (k : ℂ) * (⟪unitVec2D θ, v⟫_ℝ : ℂ)) *
        (Real.cos ((q : ℝ) * (θ - polarAngle v)) : ℂ)) =
      fun θ : ℝ ↦ (g θ +
        Complex.exp (-I * (q : ℂ) * ((θ : ℂ) - (polarAngle v : ℂ))) *
          Complex.exp (I * ((k * ‖v‖ : ℝ) : ℂ) * (Real.cos (θ - polarAngle v) : ℂ))) / 2 := by
    ext θ
    rw [inner_unitVec2D_eq_norm_mul_cos θ v]
    have hcos : (Real.cos ((q : ℝ) * (θ - polarAngle v)) : ℂ) =
        (Complex.exp (I * (q : ℂ) * ((θ : ℂ) - (polarAngle v : ℂ))) +
          Complex.exp (-I * (q : ℂ) * ((θ : ℂ) - (polarAngle v : ℂ)))) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos]
      congr 2 <;> congr 1 <;> push_cast <;> ring
    rw [hcos]
    dsimp only [g]
    have hexp : Complex.exp (I * (k : ℂ) * ((‖v‖ * Real.cos (θ - polarAngle v) : ℝ) : ℂ)) =
        Complex.exp (I * ((k * ‖v‖ : ℝ) : ℂ) * (Real.cos (θ - polarAngle v) : ℂ)) := by
      congr 1; push_cast; ring
    rw [hexp]
    ring
  have hint1 : IntervalIntegrable g volume 0 (2 * Real.pi) := hg_cont.intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun θ : ℝ ↦
      Complex.exp (-I * (q : ℂ) * ((θ : ℂ) - (polarAngle v : ℂ))) *
        Complex.exp (I * ((k * ‖v‖ : ℝ) : ℂ) * (Real.cos (θ - polarAngle v) : ℂ)))
      volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [hfun, intervalIntegral.integral_div, intervalIntegral.integral_add hint1 hint2,
    hg_int, hg_refl]
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity [Real.pi_pos])
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp [hpi]
  ring

private lemma integral_series_angular_avg_eq (k : ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (c : ℕ → ℂ) (hc : ∀ p : ℕ, ‖c p‖ ≤ 2 * |Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖v‖)|) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ ϑ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (I * (k : ℂ) * (⟪unitVec2D ϑ, v⟫_ℝ : ℂ)) *
          ((Real.besselJ 0 (k * ‖v‖) : ℂ) +
            ∑' p : ℕ, c p * (Real.cos (((p + 1 : ℕ) : ℝ) * (ϑ - polarAngle v)) : ℂ)) =
      ((Real.besselJ 0 (k * ‖v‖) : ℂ) ^ 2) +
        ∑' p : ℕ, c p * I ^ (p + 1) * (Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖v‖) : ℂ) := by
  let E (ϑ : ℝ) : ℂ := Complex.exp (I * (k : ℂ) * (⟪unitVec2D ϑ, v⟫_ℝ : ℂ))
  have hE_cont : Continuous E := by
    dsimp only [E]
    have h1 : Continuous fun ϑ : ℝ ↦ ⟪unitVec2D ϑ, v⟫_ℝ :=
      continuous_unitVec2D.inner continuous_const
    fun_prop
  have hE_norm : ∀ ϑ : ℝ, ‖E ϑ‖ = 1 := fun ϑ ↦ by
    dsimp only [E]
    rw [show I * (k : ℂ) * (⟪unitVec2D ϑ, v⟫_ℝ : ℂ) =
      ((k * ⟪unitVec2D ϑ, v⟫_ℝ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  let f (p : ℕ) (ϑ : ℝ) : ℂ :=
    E ϑ * (c p * (Real.cos (((p + 1 : ℕ) : ℝ) * (ϑ - polarAngle v)) : ℂ))
  have hf_cont : ∀ p : ℕ, Continuous (f p) := fun p ↦ by
    dsimp only [f]
    fun_prop
  have hf_bd : ∀ (p : ℕ) (ϑ : ℝ), ‖f p ϑ‖ ≤ 2 * |Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖v‖)| := by
    intro p ϑ
    dsimp only [f]
    rw [norm_mul, hE_norm, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖c p‖ * |Real.cos (((p + 1 : ℕ) : ℝ) * (ϑ - polarAngle v))|
        ≤ (2 * |Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖v‖)|) * 1 :=
          mul_le_mul (hc p) (Real.abs_cos_le_one _) (abs_nonneg _)
            (mul_nonneg zero_le_two (abs_nonneg _))
      _ = 2 * |Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖v‖)| := mul_one _
  have htsum_cont : Continuous (fun ϑ : ℝ ↦ ∑' p : ℕ, f p ϑ) :=
    continuous_tsum hf_cont ((summable_abs_besselJ_succ (k * ‖v‖)).mul_left 2) hf_bd
  have hrew : (fun ϑ : ℝ ↦
      Complex.exp (I * (k : ℂ) * (⟪unitVec2D ϑ, v⟫_ℝ : ℂ)) *
        ((Real.besselJ 0 (k * ‖v‖) : ℂ) +
          ∑' p : ℕ, c p * (Real.cos (((p + 1 : ℕ) : ℝ) * (ϑ - polarAngle v)) : ℂ))) =
      fun ϑ : ℝ ↦ E ϑ * (Real.besselJ 0 (k * ‖v‖) : ℂ) + ∑' p : ℕ, f p ϑ := by
    ext ϑ
    change E ϑ * _ = _
    rw [mul_add, ← tsum_mul_left]
  have h1_int : IntervalIntegrable (fun ϑ : ℝ ↦ E ϑ * (Real.besselJ 0 (k * ‖v‖) : ℂ))
      volume 0 (2 * Real.pi) :=
    (hE_cont.mul continuous_const).intervalIntegrable _ _
  have h2_int : IntervalIntegrable (fun ϑ : ℝ ↦ ∑' p : ℕ, f p ϑ) volume 0 (2 * Real.pi) :=
    htsum_cont.intervalIntegrable _ _
  rw [hrew, intervalIntegral.integral_add h1_int h2_int, mul_add]
  congr 1
  · rw [intervalIntegral.integral_mul_const, ← mul_assoc,
      integral_cexp_inner_unitVec2D_eq_besselJ_zero k v, sq]
  · rw [intervalIntegral.integral_of_le (by positivity [Real.pi_pos])]
    have hlint : (∑' p : ℕ, ∫⁻ ϑ in Ioc (0 : ℝ) (2 * Real.pi), ‖f p ϑ‖ₑ) ≠ ⊤ := by
      have hterm_le : ∀ p : ℕ,
          ∫⁻ ϑ in Ioc (0 : ℝ) (2 * Real.pi), ‖f p ϑ‖ₑ ≤
            ENNReal.ofReal (2 * |Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖v‖)| * (2 * Real.pi)) := by
        intro p
        calc ∫⁻ ϑ in Ioc (0 : ℝ) (2 * Real.pi), ‖f p ϑ‖ₑ
            ≤ ∫⁻ _ in Ioc (0 : ℝ) (2 * Real.pi),
                ENNReal.ofReal (2 * |Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖v‖)|) := by
              refine setLIntegral_mono' measurableSet_Ioc fun ϑ _ ↦ ?_
              exact ofReal_norm (f p ϑ) ▸ ENNReal.ofReal_le_ofReal (hf_bd p ϑ)
          _ = ENNReal.ofReal (2 * |Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖v‖)|) *
                volume (Ioc (0 : ℝ) (2 * Real.pi)) := by
              rw [setLIntegral_const]
          _ = ENNReal.ofReal (2 * |Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖v‖)| * (2 * Real.pi)) := by
              rw [Real.volume_Ioc, sub_zero,
                ← ENNReal.ofReal_mul (mul_nonneg zero_le_two (abs_nonneg _))]
      have hsum_fin :
          (∑' p : ℕ, ENNReal.ofReal
            (2 * |Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖v‖)| * (2 * Real.pi))) < ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun p ↦ by positivity)
          (((summable_abs_besselJ_succ (k * ‖v‖)).mul_left 2).mul_right (2 * Real.pi))]
        exact ENNReal.ofReal_lt_top
      exact ne_of_lt ((tsum_le_tsum hterm_le).trans_lt hsum_fin)
    rw [MeasureTheory.integral_tsum (fun p ↦ (hf_cont p).aestronglyMeasurable) hlint,
      ← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    rw [← intervalIntegral.integral_of_le (by positivity [Real.pi_pos])]
    have hf_pull : ∫ ϑ in (0 : ℝ)..(2 * Real.pi), f p ϑ =
        c p * ∫ ϑ in (0 : ℝ)..(2 * Real.pi),
          E ϑ * (Real.cos (((p + 1 : ℕ) : ℝ) * (ϑ - polarAngle v)) : ℂ) := by
      have hfun : f p = fun ϑ ↦
          c p * (E ϑ * (Real.cos (((p + 1 : ℕ) : ℝ) * (ϑ - polarAngle v)) : ℂ)) := by
        ext ϑ; dsimp only [f]; ring
      rw [hfun, intervalIntegral.integral_const_mul]
    rw [hf_pull, ← mul_assoc, mul_comm (((2 * Real.pi : ℝ) : ℂ)⁻¹) (c p), mul_assoc (c p),
      integral_cexp_inner_unitVec2D_mul_cos_eq k v (p + 1), Nat.cast_add, Nat.cast_one]
    ring

/-- Exact angular average for the active-arc kernel (`\eqref{Term1}`–`\eqref{Term2}`):
$$\frac{1}{2\pi}\int_0^{2\pi} e^{i k \langle \boldsymbol{\vartheta}, \mathbf{v} \rangle}
\Big(J_0(k\|\mathbf{v}\|) +
\mathcal{E}_{1,\mathrm{exact}}(\mathbf{v}, \mathbf{0}, \vartheta, \alpha)\Big)
\,\mathrm{d}\vartheta = J_0(k\|\mathbf{v}\|)^2 +
2\sum_{p=1}^\infty J_p(k\|\mathbf{v}\|)^2 \mathrm{sinc}(p(\pi - \alpha)).$$ -/
theorem integral_activeArc_angular_avg_eq (k α : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ ϑ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (I * (k : ℂ) * (⟪unitVec2D ϑ, v⟫_ℝ : ℂ)) *
          ((Real.besselJ 0 (k * ‖v‖) : ℂ) + disturbFactor1 k v 0 ϑ α) =
      ((Real.besselJ 0 (k * ‖v‖) : ℂ) ^ 2) +
        2 * ∑' p : ℕ, ((Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖v‖) : ℂ) ^ 2) *
          (Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α)) : ℂ) := by
  let c (p : ℕ) : ℂ :=
    2 * (-I) ^ (p + 1) * (Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖v‖) : ℂ) *
      (Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α)) : ℂ)
  have hc : ∀ p : ℕ, ‖c p‖ ≤ 2 * |Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖v‖)| := by
    intro p
    dsimp only [c]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, norm_neg, Complex.norm_I,
      one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs]
    calc 2 * |Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖v‖)| *
            |Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α))|
        ≤ 2 * |Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖v‖)| * 1 := by
          gcongr
          exact Real.abs_sinc_le_one _
      _ = 2 * |Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖v‖)| := mul_one _
  have hdist : ∀ ϑ : ℝ, disturbFactor1 k v 0 ϑ α =
      ∑' p : ℕ, c p * (Real.cos (((p + 1 : ℕ) : ℝ) * (ϑ - polarAngle v)) : ℂ) := by
    intro ϑ
    rw [disturbFactor1_def, sub_zero]
    refine tsum_congr fun p ↦ ?_
    dsimp only [c]
    ring
  simp_rw [hdist]
  rw [integral_series_angular_avg_eq k v c hc, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun p ↦ ?_
  dsimp only [c]
  have hpow : (-I) ^ (p + 1) * I ^ (p + 1) = 1 := by
    rw [← mul_pow]
    have hII : (-I) * I = (1 : ℂ) := by linear_combination -I_sq
    rw [hII, one_pow]
  calc 2 * (-I) ^ (p + 1) * (Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖v‖) : ℂ) *
        (Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α)) : ℂ) *
        I ^ (p + 1) * (Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖v‖) : ℂ)
      = 2 * ((-I) ^ (p + 1) * I ^ (p + 1)) *
          ((Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖v‖) : ℂ) ^ 2) *
          (Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α)) : ℂ) := by ring
    _ = 2 * (((Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖v‖) : ℂ) ^ 2) *
          (Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α)) : ℂ)) := by rw [hpow]; ring

/-- Exact angular average for the missing-arc kernel (`\eqref{Term3}`–`\eqref{Term4}`):
$$\frac{1}{2\pi}\int_0^{2\pi} e^{i k \langle \boldsymbol{\vartheta}, \mathbf{r} \rangle}
\Big(J_0(k\|\mathbf{r}\|) + \mathcal{E}_2(\mathbf{r}, \vartheta, \alpha)\Big)
\,\mathrm{d}\vartheta = J_0(k\|\mathbf{r}\|)^2 +
2\sum_{q=1}^\infty (-1)^q J_q(k\|\mathbf{r}\|)^2 \mathrm{sinc}(q\alpha).$$ -/
theorem integral_missingArc_angular_avg_eq (k α : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ ϑ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (I * (k : ℂ) * (⟪unitVec2D ϑ, r⟫_ℝ : ℂ)) *
          ((Real.besselJ 0 (k * ‖r‖) : ℂ) + disturbFactor2 k r ϑ α) =
      ((Real.besselJ 0 (k * ‖r‖) : ℂ) ^ 2) +
        2 * ∑' q : ℕ, (-1 : ℂ) ^ (q + 1) *
          ((Real.besselJ ((q + 1 : ℕ) : ℝ) (k * ‖r‖) : ℂ) ^ 2) *
          (Real.sinc (((q + 1 : ℕ) : ℝ) * α) : ℂ) := by
  let c (q : ℕ) : ℂ :=
    2 * I ^ (q + 1) * (Real.besselJ ((q + 1 : ℕ) : ℝ) (k * ‖r‖) : ℂ) *
      (Real.sinc (((q + 1 : ℕ) : ℝ) * α) : ℂ)
  have hc : ∀ q : ℕ, ‖c q‖ ≤ 2 * |Real.besselJ ((q + 1 : ℕ) : ℝ) (k * ‖r‖)| := by
    intro q
    dsimp only [c]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_I,
      one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs]
    calc 2 * |Real.besselJ ((q + 1 : ℕ) : ℝ) (k * ‖r‖)| *
            |Real.sinc (((q + 1 : ℕ) : ℝ) * α)|
        ≤ 2 * |Real.besselJ ((q + 1 : ℕ) : ℝ) (k * ‖r‖)| * 1 := by
          gcongr
          exact Real.abs_sinc_le_one _
      _ = 2 * |Real.besselJ ((q + 1 : ℕ) : ℝ) (k * ‖r‖)| := mul_one _
  have hdist : ∀ ϑ : ℝ, disturbFactor2 k r ϑ α =
      ∑' q : ℕ, c q * (Real.cos (((q + 1 : ℕ) : ℝ) * (ϑ - polarAngle r)) : ℂ) := by
    intro ϑ
    rw [disturbFactor2_def]
    refine tsum_congr fun q ↦ ?_
    dsimp only [c]
    ring
  simp_rw [hdist]
  rw [integral_series_angular_avg_eq k r c hc, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun q ↦ ?_
  dsimp only [c]
  have hpow : I ^ (q + 1) * I ^ (q + 1) = (-1 : ℂ) ^ (q + 1) := by
    rw [← mul_pow, I_mul_I]
  calc 2 * I ^ (q + 1) * (Real.besselJ ((q + 1 : ℕ) : ℝ) (k * ‖r‖) : ℂ) *
        (Real.sinc (((q + 1 : ℕ) : ℝ) * α) : ℂ) *
        I ^ (q + 1) * (Real.besselJ ((q + 1 : ℕ) : ℝ) (k * ‖r‖) : ℂ)
      = 2 * ((I ^ (q + 1) * I ^ (q + 1)) *
          ((Real.besselJ ((q + 1 : ℕ) : ℝ) (k * ‖r‖) : ℂ) ^ 2) *
          (Real.sinc (((q + 1 : ℕ) : ℝ) * α) : ℂ)) := by ring
    _ = 2 * ((-1 : ℂ) ^ (q + 1) *
          ((Real.besselJ ((q + 1 : ℕ) : ℝ) (k * ‖r‖) : ℂ) ^ 2) *
          (Real.sinc (((q + 1 : ℕ) : ℝ) * α) : ℂ)) := by rw [hpow]

/-! ### Theorem 4.1: Multi-source asymptotic structure -/

/-- **Theorem 4.1 (Multi-source inner product asymptotic, `\eqref{Structure_Multiple}`)**
(`DSM.tex` lines 421–467): when every transmitter $m \in \mathrm{Fin}\,M$ has uniform active
receiver count $\#[\mathcal{I}(m)] = I_{\mathrm{card}}$ (hence missing receiver count
$N - I_{\mathrm{card}}$) and $0 < \alpha < \pi$, the discrete multi-source inner product
$\langle \mathbb{M}(C), \mathbb{P}(\mathbf{r}) \rangle_{\ell^2(\mathcal{P})}$ is approximated by
$\frac{M}{8\pi\sqrt{PQ}}\big(\Lambda_{\mathrm{exact}}(\mathbf{r}) +
\Gamma_{\mathrm{exact}}(\mathbf{r})\big)$ with explicit single-source, far-field $O(P^{-3/2})$, and
transmitter quadrature error bounds. -/
theorem norm_l2Inner_multiSource_sub_asymp_le
    {k P Q rMax M_O volD ε_ss C_ff Gp_bound δ_tx : ℝ}
    (hk : 0 < k) (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hr : 0 ≤ rMax) (hMO : 0 ≤ M_O) (hvol : 0 ≤ volD)
    (hε_ss : 0 ≤ ε_ss) (hC_ff : 0 ≤ C_ff) (hGp : 0 ≤ Gp_bound) (hδ_tx : 0 ≤ δ_tx)
    {M N I_card : ℕ} (uScat : Fin N → Fin M → ℂ) {α : ℝ} (hα0 : 0 < α) (hαπ : α < Real.pi)
    {C : ℂ}
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD_meas : MeasurableSet D) (hD_fin : volume D ≠ ⊤)
    (hD_sub : ∀ r' ∈ D, ‖r'‖ ≤ rMax) (hD_vol : volume.real D ≤ volD)
    {O : EuclideanSpace ℝ (Fin 2) → ℝ} (hO_bd : ∀ r' ∈ D, |O r'| ≤ M_O)
    {r : EuclideanSpace ℝ (Fin 2)} (hr_norm : ‖r‖ ≤ rMax)
    (hss : ∀ m : Fin M,
      ‖l2Inner (convertedMeasurement uScat α C m) (rxTestVec k Q N r) -
          (1 / (4 * (Real.sqrt (k * Q * Real.pi) : ℂ))) *
            (singleSourcePhi k Q I_card D O (txPos P M m) (txAngle M m) α r +
              singleSourcePsi k Q (N - I_card) C (txAngle M m) α r)‖ ≤ ε_ss)
    (hGp_r : ∀ m : Fin M, ‖star (helmholtzGreen2D k (txPos P M m) r)‖ ≤ Gp_bound)
    (hGp_r' : ∀ m : Fin M, ∀ r' ∈ D, ‖helmholtzGreen2D k (txPos P M m) r'‖ ≤ Gp_bound)
    (hff_p_r : ∀ m : Fin M,
      ‖star (helmholtzGreen2D k (txPos P M m) r) -
          (-(1 - I) * Complex.exp (-I * ((k * P : ℝ) : ℂ)) /
              (4 * (Real.sqrt (k * P * Real.pi) : ℂ))) *
            Complex.exp (I * ((k * ⟪unitVec2D (txAngle M m), r⟫_ℝ : ℝ) : ℂ))‖ ≤
        C_ff * P ^ (-(3 / 2 : ℝ)))
    (hff_p_r' : ∀ m : Fin M, ∀ r' ∈ D,
      ‖helmholtzGreen2D k (txPos P M m) r' -
          (-(1 + I) * Complex.exp (I * ((k * P : ℝ) : ℂ)) /
              (4 * (Real.sqrt (k * P * Real.pi) : ℂ))) *
            Complex.exp (-I * ((k * ⟪unitVec2D (txAngle M m), r'⟫_ℝ : ℝ) : ℂ))‖ ≤
        C_ff * P ^ (-(3 / 2 : ℝ)))
    (hint_phi : ∀ m : Fin M, IntegrableOn
      (fun r' ↦ (O r' : ℂ) * helmholtzGreen2D k (txPos P M m) r' *
        ((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) + disturbFactor1 k r r' (txAngle M m) α)) D)
    (hint_ff : ∀ m : Fin M, IntegrableOn
      (fun r' ↦ (O r' : ℂ) *
        Complex.exp (-I * ((k * ⟪unitVec2D (txAngle M m), r'⟫_ℝ : ℝ) : ℂ)) *
        ((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) + disturbFactor1 k r r' (txAngle M m) α)) D)
    (hint_lam : IntegrableOn
      (fun r' ↦ (O r' : ℂ) *
        (((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) ^ 2) +
          2 * ∑' p : ℕ, ((Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖) : ℂ) ^ 2) *
            (Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α)) : ℂ))) D)
    (hquad_lam : ∀ r' ∈ D,
      ‖(∑ m : Fin M, Complex.exp (I * (k : ℂ) * (⟪unitVec2D (txAngle M m), r - r'⟫_ℝ : ℂ)) *
          ((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) + disturbFactor1 k r r' (txAngle M m) α)) -
        (M : ℂ) * (((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) ^ 2) +
          2 * ∑' p : ℕ, ((Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖) : ℂ) ^ 2) *
            (Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α)) : ℂ))‖ ≤
        (M : ℝ) * δ_tx)
    (hquad_gam :
      ‖(∑ m : Fin M, Complex.exp (I * (k : ℂ) * (⟪unitVec2D (txAngle M m), r⟫_ℝ : ℂ)) *
          ((Real.besselJ 0 (k * ‖r‖) : ℂ) + disturbFactor2 k r (txAngle M m) α)) -
        (M : ℂ) * (((Real.besselJ 0 (k * ‖r‖) : ℂ) ^ 2) +
          2 * ∑' q : ℕ, (-1 : ℂ) ^ (q + 1) *
            ((Real.besselJ ((q + 1 : ℕ) : ℝ) (k * ‖r‖) : ℂ) ^ 2) *
            (Real.sinc (((q + 1 : ℕ) : ℝ) * α) : ℂ))‖ ≤
        (M : ℝ) * δ_tx) :
    ‖l2Inner (multiSourceVec uScat k Q α C r) (txTestVec k P M r) -
        (((M : ℝ) / (8 * Real.pi * Real.sqrt (P * Q)) : ℝ) : ℂ) *
          (multiSourceLambda k P Q I_card D O α r +
            multiSourceGamma k P Q (N - I_card) C α r)‖ ≤
      (M : ℝ) * (ε_ss * Gp_bound +
        (((k ^ 2 * (I_card : ℝ) / (8 * k * Q * Real.pi)) * M_O * Gp_bound * volD +
          (Real.sqrt 2 * ‖C‖ * ((N - I_card : ℕ) : ℝ) / (4 * Real.sqrt (k * Q * Real.pi)))) *
          (C_ff * P ^ (-(3 / 2 : ℝ)))) +
        (k ^ 2 * (I_card : ℝ) / (64 * k ^ 2 * P * Q * Real.pi ^ 2)) * M_O * volD *
          (C_ff * P ^ (-(3 / 2 : ℝ))) * (4 * Real.sqrt (k * P * Real.pi)) +
        ((I_card : ℝ) / (64 * P * Q * Real.pi ^ 2)) * M_O * volD * δ_tx +
        (‖C‖ * ((N - I_card : ℕ) : ℝ) / (8 * k * Real.pi * Real.sqrt (P * Q))) * δ_tx) := by
  have _ := hr; have _ := hD_sub; have _ := hr_norm
  have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have hkPpi_pos : 0 < k * P * Real.pi := mul_pos (mul_pos hk hP_pos) Real.pi_pos
  have hkQpi_pos : 0 < k * Q * Real.pi := mul_pos (mul_pos hk hQ_pos) Real.pi_pos
  have hPQ_pos : 0 < P * Q := mul_pos hP_pos hQ_pos
  have hsqrtP_pos : 0 < Real.sqrt (k * P * Real.pi) := Real.sqrt_pos.mpr hkPpi_pos
  have hsqrtQ_pos : 0 < Real.sqrt (k * Q * Real.pi) := Real.sqrt_pos.mpr hkQpi_pos
  have hsqrtPQ_pos : 0 < Real.sqrt (P * Q) := Real.sqrt_pos.mpr hPQ_pos
  have hsqrtP_ne : (Real.sqrt (k * P * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hsqrtP_pos.ne'
  have hsqrtQ_ne : (Real.sqrt (k * Q * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hsqrtQ_pos.ne'
  have hsqrtPQ_ne : (Real.sqrt (P * Q) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hsqrtPQ_pos.ne'
  have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1mI : ‖(1 - I : ℂ)‖ = Real.sqrt 2 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; norm_num
  let B_q : ℂ := -(1 - I) * Complex.exp (-I * ((k * P : ℝ) : ℂ)) /
    (4 * (Real.sqrt (k * P * Real.pi) : ℂ))
  let B_p : ℂ := -(1 + I) * Complex.exp (I * ((k * P : ℝ) : ℂ)) /
    (4 * (Real.sqrt (k * P * Real.pi) : ℂ))
  have hBq_norm : ‖B_q‖ = Real.sqrt 2 / (4 * Real.sqrt (k * P * Real.pi)) := by
    dsimp only [B_q]
    have hexp : ‖Complex.exp (-I * ((k * P : ℝ) : ℂ))‖ = 1 := by
      rw [show -I * ((k * P : ℝ) : ℂ) = ((-(k * P) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_div, norm_mul, norm_neg, h1mI, hexp, mul_one,
      norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hsqrtP_pos.le]
  have hBpBq : B_p * B_q = 1 / (8 * (k : ℂ) * (P : ℂ) * (Real.pi : ℂ)) := by
    dsimp only [B_p, B_q]
    have hexp : Complex.exp (I * ((k * P : ℝ) : ℂ)) * Complex.exp (-I * ((k * P : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
    have h1I : (-(1 + I : ℂ)) * (-(1 - I : ℂ)) = 2 := by linear_combination -I_sq
    have hsq : (Real.sqrt (k * P * Real.pi) : ℂ) * (Real.sqrt (k * P * Real.pi) : ℂ) =
        (k : ℂ) * (P : ℂ) * (Real.pi : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hkPpi_pos.le
    calc (-(1 + I) * Complex.exp (I * ((k * P : ℝ) : ℂ)) /
            (4 * (Real.sqrt (k * P * Real.pi) : ℂ))) *
          (-(1 - I) * Complex.exp (-I * ((k * P : ℝ) : ℂ)) /
            (4 * (Real.sqrt (k * P * Real.pi) : ℂ)))
        = ((-(1 + I)) * (-(1 - I)) *
            (Complex.exp (I * ((k * P : ℝ) : ℂ)) * Complex.exp (-I * ((k * P : ℝ) : ℂ)))) /
          (16 * ((Real.sqrt (k * P * Real.pi) : ℂ) * (Real.sqrt (k * P * Real.pi) : ℂ))) := by
          ring
      _ = (2 * 1) / (16 * ((k : ℂ) * (P : ℂ) * (Real.pi : ℂ))) := by rw [h1I, hexp, hsq]
      _ = 1 / (8 * (k : ℂ) * (P : ℂ) * (Real.pi : ℂ)) := by ring
  let S_m (m : Fin M) : ℂ := l2Inner (convertedMeasurement uScat α C m) (rxTestVec k Q N r)
  let A_m (m : Fin M) : ℂ :=
    (1 / (4 * (Real.sqrt (k * Q * Real.pi) : ℂ))) *
      (singleSourcePhi k Q I_card D O (txPos P M m) (txAngle M m) α r +
        singleSourcePsi k Q (N - I_card) C (txAngle M m) α r)
  let P_m (m : Fin M) : ℂ := star (helmholtzGreen2D k (txPos P M m) r)
  let P_ff (m : Fin M) : ℂ :=
    B_q * Complex.exp (I * ((k * ⟪unitVec2D (txAngle M m), r⟫_ℝ : ℝ) : ℂ))
  have hAm_norm : ∀ m : Fin M,
      ‖A_m m‖ ≤ (k ^ 2 * (I_card : ℝ) / (8 * k * Q * Real.pi)) * M_O * Gp_bound * volD +
        Real.sqrt 2 * ‖C‖ * ((N - I_card : ℕ) : ℝ) / (4 * Real.sqrt (k * Q * Real.pi)) := by
    intro m
    dsimp only [A_m]
    rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hsqrtQ_pos.le]
    have hphi_bd : ‖singleSourcePhi k Q I_card D O (txPos P M m) (txAngle M m) α r‖ ≤
        (k ^ 2 * (I_card : ℝ) / (2 * Real.sqrt (k * Q * Real.pi))) * M_O * Gp_bound * volD := by
      rw [singleSourcePhi_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hint_bd :
          ‖∫ r' in D, (O r' : ℂ) * helmholtzGreen2D k (txPos P M m) r' *
            ((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) +
              disturbFactor1 k r r' (txAngle M m) α)‖ ≤
          M_O * Gp_bound * volD := by
        calc ‖∫ r' in D, (O r' : ℂ) * helmholtzGreen2D k (txPos P M m) r' *
              ((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) +
                disturbFactor1 k r r' (txAngle M m) α)‖
            ≤ (M_O * Gp_bound * 1) * volume.real D := by
              refine norm_setIntegral_le_of_norm_le_const hD_fin.lt_top fun r' hr' ↦ ?_
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul (mul_le_mul (hO_bd r' hr') (hGp_r' m r' hr')
                (norm_nonneg _) hMO)
                (norm_besselJ_zero_add_disturbFactor1_le_one k r r' (txAngle M m) hαπ)
                (norm_nonneg _) (mul_nonneg hMO hGp)
          _ ≤ (M_O * Gp_bound * 1) * volD :=
              mul_le_mul_of_nonneg_left hD_vol (mul_nonneg (mul_nonneg hMO hGp) zero_le_one)
          _ = M_O * Gp_bound * volD := by ring
      calc (k ^ 2 * (I_card : ℝ) / (2 * Real.sqrt (k * Q * Real.pi))) *
            ‖∫ r' in D, (O r' : ℂ) * helmholtzGreen2D k (txPos P M m) r' *
              ((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) +
                disturbFactor1 k r r' (txAngle M m) α)‖
          ≤ (k ^ 2 * (I_card : ℝ) / (2 * Real.sqrt (k * Q * Real.pi))) *
              (M_O * Gp_bound * volD) := by
            gcongr
        _ = (k ^ 2 * (I_card : ℝ) / (2 * Real.sqrt (k * Q * Real.pi))) *
              M_O * Gp_bound * volD := by ring
    have hpsi_bd : ‖singleSourcePsi k Q (N - I_card) C (txAngle M m) α r‖ ≤
        Real.sqrt 2 * ‖C‖ * ((N - I_card : ℕ) : ℝ) := by
      rw [singleSourcePsi_def, norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, h1mI]
      have hexp : ‖Complex.exp (-I * ((k * Q : ℝ) : ℂ))‖ = 1 := by
        rw [show -I * ((k * Q : ℝ) : ℂ) = ((-(k * Q) : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [hexp, mul_one, Complex.norm_natCast]
      calc ‖C‖ * Real.sqrt 2 * ((N - I_card : ℕ) : ℝ) *
            ‖(Real.besselJ 0 (k * ‖r‖) : ℂ) + disturbFactor2 k r (txAngle M m) α‖
          ≤ ‖C‖ * Real.sqrt 2 * ((N - I_card : ℕ) : ℝ) * 1 := by
            gcongr
            exact norm_besselJ_zero_add_disturbFactor2_le_one k r (txAngle M m) hα0
        _ = Real.sqrt 2 * ‖C‖ * ((N - I_card : ℕ) : ℝ) := by ring
    calc (1 / (4 * Real.sqrt (k * Q * Real.pi))) *
          ‖singleSourcePhi k Q I_card D O (txPos P M m) (txAngle M m) α r +
            singleSourcePsi k Q (N - I_card) C (txAngle M m) α r‖
        ≤ (1 / (4 * Real.sqrt (k * Q * Real.pi))) *
            (‖singleSourcePhi k Q I_card D O (txPos P M m) (txAngle M m) α r‖ +
              ‖singleSourcePsi k Q (N - I_card) C (txAngle M m) α r‖) := by
          gcongr
          exact norm_add_le _ _
      _ ≤ (1 / (4 * Real.sqrt (k * Q * Real.pi))) *
            (((k ^ 2 * (I_card : ℝ) / (2 * Real.sqrt (k * Q * Real.pi))) *
              M_O * Gp_bound * volD) +
              Real.sqrt 2 * ‖C‖ * ((N - I_card : ℕ) : ℝ)) := by
          gcongr
      _ = (k ^ 2 * (I_card : ℝ) / (8 * k * Q * Real.pi)) * M_O * Gp_bound * volD +
            Real.sqrt 2 * ‖C‖ * ((N - I_card : ℕ) : ℝ) / (4 * Real.sqrt (k * Q * Real.pi)) := by
          have h1 : (1 / (4 * Real.sqrt (k * Q * Real.pi))) *
              ((k ^ 2 * (I_card : ℝ) / (2 * Real.sqrt (k * Q * Real.pi))) *
                M_O * Gp_bound * volD) =
              (k ^ 2 * (I_card : ℝ) / (8 * k * Q * Real.pi)) * M_O * Gp_bound * volD := by
            have hsqQ : Real.sqrt (k * Q * Real.pi) * Real.sqrt (k * Q * Real.pi) =
                k * Q * Real.pi := Real.mul_self_sqrt hkQpi_pos.le
            calc (1 / (4 * Real.sqrt (k * Q * Real.pi))) *
                  ((k ^ 2 * (I_card : ℝ) / (2 * Real.sqrt (k * Q * Real.pi))) *
                    M_O * Gp_bound * volD)
                = (k ^ 2 * (I_card : ℝ) * M_O * Gp_bound * volD) /
                  (8 * (Real.sqrt (k * Q * Real.pi) * Real.sqrt (k * Q * Real.pi))) := by ring
              _ = (k ^ 2 * (I_card : ℝ) / (8 * k * Q * Real.pi)) * M_O * Gp_bound * volD := by
                  rw [hsqQ]; ring
          rw [mul_add, h1]
          ring
  have h1 :
      ‖(∑ m : Fin M, S_m m * P_m m) - (∑ m : Fin M, A_m m * P_ff m)‖ ≤
        (M : ℝ) * (ε_ss * Gp_bound +
          (((k ^ 2 * (I_card : ℝ) / (8 * k * Q * Real.pi)) * M_O * Gp_bound * volD +
            (Real.sqrt 2 * ‖C‖ * ((N - I_card : ℕ) : ℝ) / (4 * Real.sqrt (k * Q * Real.pi)))) *
            (C_ff * P ^ (-(3 / 2 : ℝ))))) := by
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ m : Fin M, (S_m m * P_m m - A_m m * P_ff m)‖
        ≤ ∑ m : Fin M, ‖S_m m * P_m m - A_m m * P_ff m‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin M, (ε_ss * Gp_bound +
            (((k ^ 2 * (I_card : ℝ) / (8 * k * Q * Real.pi)) * M_O * Gp_bound * volD +
              (Real.sqrt 2 * ‖C‖ * ((N - I_card : ℕ) : ℝ) / (4 * Real.sqrt (k * Q * Real.pi)))) *
              (C_ff * P ^ (-(3 / 2 : ℝ))))) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          have hsp : S_m m * P_m m - A_m m * P_ff m =
              (S_m m - A_m m) * P_m m + A_m m * (P_m m - P_ff m) := by ring
          rw [hsp]
          calc ‖(S_m m - A_m m) * P_m m + A_m m * (P_m m - P_ff m)‖
              ≤ ‖(S_m m - A_m m) * P_m m‖ + ‖A_m m * (P_m m - P_ff m)‖ := norm_add_le _ _
            _ = ‖S_m m - A_m m‖ * ‖P_m m‖ + ‖A_m m‖ * ‖P_m m - P_ff m‖ := by
                rw [norm_mul, norm_mul]
            _ ≤ ε_ss * Gp_bound +
                  (((k ^ 2 * (I_card : ℝ) / (8 * k * Q * Real.pi)) * M_O * Gp_bound * volD +
                    (Real.sqrt 2 * ‖C‖ * ((N - I_card : ℕ) : ℝ) /
                      (4 * Real.sqrt (k * Q * Real.pi)))) *
                    (C_ff * P ^ (-(3 / 2 : ℝ)))) :=
                add_le_add
                  (mul_le_mul (hss m) (hGp_r m) (norm_nonneg _) hε_ss)
                  (mul_le_mul (hAm_norm m) (hff_p_r m) (norm_nonneg _) (by positivity))
      _ = (M : ℝ) * _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  let Φ_ff (m : Fin M) : ℂ :=
    ((k ^ 2 * (I_card : ℝ) / (2 * Real.sqrt (k * Q * Real.pi)) : ℝ) : ℂ) *
      ∫ r' in D, (O r' : ℂ) *
        (B_p * Complex.exp (-I * ((k * ⟪unitVec2D (txAngle M m), r'⟫_ℝ : ℝ) : ℂ))) *
        ((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) + disturbFactor1 k r r' (txAngle M m) α)
  let A_ff (m : Fin M) : ℂ :=
    (1 / (4 * (Real.sqrt (k * Q * Real.pi) : ℂ))) *
      (Φ_ff m + singleSourcePsi k Q (N - I_card) C (txAngle M m) α r)
  have h2 :
      ‖(∑ m : Fin M, A_m m * P_ff m) - (∑ m : Fin M, A_ff m * P_ff m)‖ ≤
        (M : ℝ) * ((k ^ 2 * (I_card : ℝ) / (64 * k ^ 2 * P * Q * Real.pi ^ 2)) * M_O * volD *
          (C_ff * P ^ (-(3 / 2 : ℝ))) * (4 * Real.sqrt (k * P * Real.pi))) := by
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ m : Fin M, (A_m m * P_ff m - A_ff m * P_ff m)‖
        ≤ ∑ m : Fin M, ‖A_m m * P_ff m - A_ff m * P_ff m‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin M, ((k ^ 2 * (I_card : ℝ) / (64 * k ^ 2 * P * Q * Real.pi ^ 2)) *
            M_O * volD * (C_ff * P ^ (-(3 / 2 : ℝ))) * (4 * Real.sqrt (k * P * Real.pi))) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          have hsub : A_m m * P_ff m - A_ff m * P_ff m =
              (1 / (4 * (Real.sqrt (k * Q * Real.pi) : ℂ))) *
                (singleSourcePhi k Q I_card D O (txPos P M m) (txAngle M m) α r - Φ_ff m) *
                P_ff m := by
            dsimp only [A_m, A_ff]; ring
          have hPff_norm : ‖P_ff m‖ = Real.sqrt 2 / (4 * Real.sqrt (k * P * Real.pi)) := by
            dsimp only [P_ff]
            have hexp : ‖Complex.exp (I * ((k * ⟪unitVec2D (txAngle M m), r⟫_ℝ : ℝ) : ℂ))‖ = 1 := by
              rw [show I * ((k * ⟪unitVec2D (txAngle M m), r⟫_ℝ : ℝ) : ℂ) =
                ((k * ⟪unitVec2D (txAngle M m), r⟫_ℝ : ℝ) : ℂ) * I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I]
            rw [norm_mul, hBq_norm, hexp, mul_one]
          have hint_ff' : IntegrableOn
              (fun r' ↦ (O r' : ℂ) *
                (B_p * Complex.exp (-I * ((k * ⟪unitVec2D (txAngle M m), r'⟫_ℝ : ℝ) : ℂ))) *
                ((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) +
                  disturbFactor1 k r r' (txAngle M m) α)) D := by
            have hfun : (fun r' ↦ (O r' : ℂ) *
                (B_p * Complex.exp (-I * ((k * ⟪unitVec2D (txAngle M m), r'⟫_ℝ : ℝ) : ℂ))) *
                ((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) +
                  disturbFactor1 k r r' (txAngle M m) α)) =
              fun r' ↦ B_p * ((O r' : ℂ) *
                Complex.exp (-I * ((k * ⟪unitVec2D (txAngle M m), r'⟫_ℝ : ℝ) : ℂ)) *
                ((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) +
                  disturbFactor1 k r r' (txAngle M m) α)) := by ext r'; ring
            rw [hfun]
            exact (hint_ff m).const_mul B_p
          have hphi_diff :
              ‖singleSourcePhi k Q I_card D O (txPos P M m) (txAngle M m) α r - Φ_ff m‖ ≤
                (k ^ 2 * (I_card : ℝ) / (2 * Real.sqrt (k * Q * Real.pi))) *
                  (M_O * (C_ff * P ^ (-(3 / 2 : ℝ))) * volD) := by
            rw [singleSourcePhi_def]
            dsimp only [Φ_ff]
            rw [← mul_sub, ← integral_sub (hint_phi m) hint_ff', norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (by positivity)]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc ‖∫ r' in D, ((O r' : ℂ) * helmholtzGreen2D k (txPos P M m) r' *
                    ((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) +
                      disturbFactor1 k r r' (txAngle M m) α) -
                  (O r' : ℂ) *
                    (B_p * Complex.exp (-I * ((k * ⟪unitVec2D (txAngle M m), r'⟫_ℝ : ℝ) : ℂ))) *
                    ((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) +
                      disturbFactor1 k r r' (txAngle M m) α))‖
                ≤ (M_O * (C_ff * P ^ (-(3 / 2 : ℝ))) * 1) * volume.real D := by
                  refine norm_setIntegral_le_of_norm_le_const hD_fin.lt_top fun r' hr' ↦ ?_
                  have hfac :
                      (O r' : ℂ) * helmholtzGreen2D k (txPos P M m) r' *
                        ((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) +
                          disturbFactor1 k r r' (txAngle M m) α) -
                      (O r' : ℂ) *
                        (B_p * Complex.exp (-I * ((k * ⟪unitVec2D (txAngle M m), r'⟫_ℝ : ℝ) : ℂ))) *
                        ((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) +
                          disturbFactor1 k r r' (txAngle M m) α) =
                      (O r' : ℂ) *
                        (helmholtzGreen2D k (txPos P M m) r' -
                          B_p * Complex.exp
                            (-I * ((k * ⟪unitVec2D (txAngle M m), r'⟫_ℝ : ℝ) : ℂ))) *
                        ((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) +
                          disturbFactor1 k r r' (txAngle M m) α) := by ring
                  rw [hfac, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
                  exact mul_le_mul (mul_le_mul (hO_bd r' hr') (hff_p_r' m r' hr')
                    (norm_nonneg _) hMO)
                    (norm_besselJ_zero_add_disturbFactor1_le_one k r r' (txAngle M m) hαπ)
                    (norm_nonneg _) (mul_nonneg hMO (by positivity))
              _ ≤ (M_O * (C_ff * P ^ (-(3 / 2 : ℝ))) * 1) * volD :=
                  mul_le_mul_of_nonneg_left hD_vol
                    (mul_nonneg (mul_nonneg hMO (by positivity)) zero_le_one)
              _ = M_O * (C_ff * P ^ (-(3 / 2 : ℝ))) * volD := by ring
          have h2_le : Real.sqrt 2 ≤ 2 := by
            nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
          rw [hsub, norm_mul, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
            Complex.norm_real, Real.norm_of_nonneg hsqrtQ_pos.le, hPff_norm]
          calc (1 / (4 * Real.sqrt (k * Q * Real.pi))) *
                ‖singleSourcePhi k Q I_card D O (txPos P M m) (txAngle M m) α r - Φ_ff m‖ *
                (Real.sqrt 2 / (4 * Real.sqrt (k * P * Real.pi)))
              ≤ (1 / (4 * Real.sqrt (k * Q * Real.pi))) *
                  ((k ^ 2 * (I_card : ℝ) / (2 * Real.sqrt (k * Q * Real.pi))) *
                    (M_O * (C_ff * P ^ (-(3 / 2 : ℝ))) * volD)) *
                  (2 / (4 * Real.sqrt (k * P * Real.pi))) := by
                gcongr
            _ = (k ^ 2 * (I_card : ℝ) / (64 * k ^ 2 * P * Q * Real.pi ^ 2)) *
                  M_O * volD * (C_ff * P ^ (-(3 / 2 : ℝ))) * (4 * Real.sqrt (k * P * Real.pi)) := by
                have h1 : (1 / (4 * Real.sqrt (k * Q * Real.pi))) *
                    ((k ^ 2 * (I_card : ℝ) / (2 * Real.sqrt (k * Q * Real.pi))) *
                      (M_O * (C_ff * P ^ (-(3 / 2 : ℝ))) * volD)) *
                    (2 / (4 * Real.sqrt (k * P * Real.pi))) =
                    (2 * (k ^ 2 * (I_card : ℝ) * (M_O * (C_ff * P ^ (-(3 / 2 : ℝ))) * volD))) /
                    (32 * (Real.sqrt (k * Q * Real.pi) ^ 2) *
                      Real.sqrt (k * P * Real.pi)) := by ring
                rw [h1, Real.sq_sqrt hkQpi_pos.le, div_mul_eq_mul_div, div_mul_eq_mul_div,
                  div_mul_eq_mul_div, div_mul_eq_mul_div]
                rw [div_eq_div_iff (by positivity) (by positivity)]
                calc 2 * (k ^ 2 * (I_card : ℝ) * (M_O * (C_ff * P ^ (-(3 / 2 : ℝ))) * volD)) *
                      (64 * k ^ 2 * P * Q * Real.pi ^ 2)
                    = (k ^ 2 * (I_card : ℝ) * M_O * volD * (C_ff * P ^ (-(3 / 2 : ℝ))) * 4) *
                      (32 * (k * Q * Real.pi) * (k * P * Real.pi)) := by ring
                  _ = (k ^ 2 * (I_card : ℝ) * M_O * volD * (C_ff * P ^ (-(3 / 2 : ℝ))) *
                        (4 * Real.sqrt (k * P * Real.pi))) *
                      (32 * (k * Q * Real.pi) * Real.sqrt (k * P * Real.pi)) := by
                      have hsqP : Real.sqrt (k * P * Real.pi) * Real.sqrt (k * P * Real.pi) =
                          k * P * Real.pi := Real.mul_self_sqrt hkPpi_pos.le
                      calc (k ^ 2 * (I_card : ℝ) * M_O * volD * (C_ff * P ^ (-(3 / 2 : ℝ))) * 4) *
                            (32 * (k * Q * Real.pi) * (k * P * Real.pi))
                          = (k ^ 2 * (I_card : ℝ) * M_O * volD * (C_ff * P ^ (-(3 / 2 : ℝ))) * 4) *
                            (32 * (k * Q * Real.pi) *
                              (Real.sqrt (k * P * Real.pi) * Real.sqrt (k * P * Real.pi))) := by
                            rw [hsqP]
                        _ = (k ^ 2 * (I_card : ℝ) * M_O * volD * (C_ff * P ^ (-(3 / 2 : ℝ))) *
                              (4 * Real.sqrt (k * P * Real.pi))) *
                            (32 * (k * Q * Real.pi) * Real.sqrt (k * P * Real.pi)) := by ring
      _ = (M : ℝ) * _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_split :
      (∑ m : Fin M, A_ff m * P_ff m) =
        (((I_card : ℝ) / (64 * P * Q * Real.pi ^ 2) : ℝ) : ℂ) *
          (∫ r' in D, (O r' : ℂ) *
            (∑ m : Fin M, Complex.exp (I * (k : ℂ) * (⟪unitVec2D (txAngle M m), r - r'⟫_ℝ : ℂ)) *
              ((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) + disturbFactor1 k r r' (txAngle M m) α))) +
        (-I * C * ((N - I_card : ℕ) : ℂ) * Complex.exp (-I * ((k * (P + Q) : ℝ) : ℂ)) /
          (8 * (k : ℂ) * (Real.pi : ℂ) * (Real.sqrt (P * Q) : ℂ))) *
          (∑ m : Fin M, Complex.exp (I * (k : ℂ) * (⟪unitVec2D (txAngle M m), r⟫_ℝ : ℂ)) *
            ((Real.besselJ 0 (k * ‖r‖) : ℂ) + disturbFactor2 k r (txAngle M m) α)) := by
    have hterm_split : ∀ m : Fin M, A_ff m * P_ff m =
        (((I_card : ℝ) / (64 * P * Q * Real.pi ^ 2) : ℝ) : ℂ) *
          (∫ r' in D, (O r' : ℂ) *
            (Complex.exp (I * (k : ℂ) * (⟪unitVec2D (txAngle M m), r - r'⟫_ℝ : ℂ)) *
              ((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) + disturbFactor1 k r r' (txAngle M m) α))) +
        (-I * C * ((N - I_card : ℕ) : ℂ) * Complex.exp (-I * ((k * (P + Q) : ℝ) : ℂ)) /
          (8 * (k : ℂ) * (Real.pi : ℂ) * (Real.sqrt (P * Q) : ℂ))) *
          (Complex.exp (I * (k : ℂ) * (⟪unitVec2D (txAngle M m), r⟫_ℝ : ℂ)) *
            ((Real.besselJ 0 (k * ‖r‖) : ℂ) + disturbFactor2 k r (txAngle M m) α)) := by
      intro m
      dsimp only [A_ff, Φ_ff, P_ff]
      rw [singleSourcePsi_def, mul_add, add_mul]
      congr 1
      · have hpull :
            (∫ r' in D, (O r' : ℂ) *
              (B_p * Complex.exp (-I * ((k * ⟪unitVec2D (txAngle M m), r'⟫_ℝ : ℝ) : ℂ))) *
              ((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) + disturbFactor1 k r r' (txAngle M m) α)) *
              (B_q * Complex.exp (I * ((k * ⟪unitVec2D (txAngle M m), r⟫_ℝ : ℝ) : ℂ))) =
            (B_p * B_q) *
              ∫ r' in D, (O r' : ℂ) *
                (Complex.exp (I * (k : ℂ) * (⟪unitVec2D (txAngle M m), r - r'⟫_ℝ : ℂ)) *
                  ((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) +
                    disturbFactor1 k r r' (txAngle M m) α)) := by
          rw [mul_comm _ (B_q * _), ← integral_const_mul, ← integral_const_mul]
          refine setIntegral_congr_fun hD_meas fun r' _ ↦ ?_
          rw [inner_sub_right, Complex.ofReal_sub, mul_sub, Complex.exp_sub, div_eq_mul_inv,
            ← Complex.exp_neg]
          have he1 : Complex.exp (-(I * (k : ℂ) * (⟪unitVec2D (txAngle M m), r'⟫_ℝ : ℂ))) =
              Complex.exp (-I * ((k * ⟪unitVec2D (txAngle M m), r'⟫_ℝ : ℝ) : ℂ)) := by
            congr 1; push_cast; ring
          have he2 : Complex.exp (I * ((k * ⟪unitVec2D (txAngle M m), r⟫_ℝ : ℝ) : ℂ)) =
              Complex.exp (I * (k : ℂ) * (⟪unitVec2D (txAngle M m), r⟫_ℝ : ℂ)) := by
            congr 1; push_cast; ring
          rw [he1, he2]
          ring
        have hrearr :
            1 / (4 * (Real.sqrt (k * Q * Real.pi) : ℂ)) *
              (((k ^ 2 * (I_card : ℝ) / (2 * Real.sqrt (k * Q * Real.pi)) : ℝ) : ℂ) *
                ∫ r' in D, (O r' : ℂ) *
                  (B_p * Complex.exp (-I * ((k * ⟪unitVec2D (txAngle M m), r'⟫_ℝ : ℝ) : ℂ))) *
                  ((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) + disturbFactor1 k r r' (txAngle M m) α)) *
              (B_q * Complex.exp (I * ((k * ⟪unitVec2D (txAngle M m), r⟫_ℝ : ℝ) : ℂ))) =
            (1 / (4 * (Real.sqrt (k * Q * Real.pi) : ℂ)) *
              ((k ^ 2 * (I_card : ℝ) / (2 * Real.sqrt (k * Q * Real.pi)) : ℝ) : ℂ)) *
              ((∫ r' in D, (O r' : ℂ) *
                (B_p * Complex.exp (-I * ((k * ⟪unitVec2D (txAngle M m), r'⟫_ℝ : ℝ) : ℂ))) *
                ((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) + disturbFactor1 k r r' (txAngle M m) α)) *
                (B_q * Complex.exp (I * ((k * ⟪unitVec2D (txAngle M m), r⟫_ℝ : ℝ) : ℂ)))) := by ring
        rw [hrearr, hpull, ← mul_assoc, hBpBq]
        congr 1
        have hsqQ : (Real.sqrt (k * Q * Real.pi) : ℂ) * (Real.sqrt (k * Q * Real.pi) : ℂ) =
            (k : ℂ) * (Q : ℂ) * (Real.pi : ℂ) := by
          exact_mod_cast Real.mul_self_sqrt hkQpi_pos.le
        push_cast
        rw [show 64 * (P : ℂ) * (Q : ℂ) * (Real.pi : ℂ) ^ 2 =
          64 * (P : ℂ) * (Real.pi : ℂ) * ((k : ℂ) * (Q : ℂ) * (Real.pi : ℂ)) / (k : ℂ) by
            field_simp [hk_ne], ← hsqQ]
        field_simp [hsqrtQ_ne, hk_ne, hpi_ne]
        ring
      · dsimp only [B_q]
        have h1I : (1 - I : ℂ) * (1 - I : ℂ) = -2 * I := by linear_combination I_sq
        have hexp : Complex.exp (-I * ((k * Q : ℝ) : ℂ)) *
            Complex.exp (-I * ((k * P : ℝ) : ℂ)) =
            Complex.exp (-I * ((k * (P + Q) : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        have hsqPQ : (Real.sqrt (k * Q * Real.pi) : ℂ) * (Real.sqrt (k * P * Real.pi) : ℂ) =
            (k : ℂ) * (Real.pi : ℂ) * (Real.sqrt (P * Q) : ℂ) := by
          have hreal : Real.sqrt (k * Q * Real.pi) * Real.sqrt (k * P * Real.pi) =
              k * Real.pi * Real.sqrt (P * Q) := by
            rw [← Real.sqrt_mul hkQpi_pos.le,
              show k * Q * Real.pi * (k * P * Real.pi) = (k * Real.pi) ^ 2 * (P * Q) by ring,
              Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
          exact_mod_cast hreal
        have hexp_r : Complex.exp (I * ((k * ⟪unitVec2D (txAngle M m), r⟫_ℝ : ℝ) : ℂ)) =
            Complex.exp (I * (k : ℂ) * (⟪unitVec2D (txAngle M m), r⟫_ℝ : ℂ)) := by
          congr 1; push_cast; ring
        calc 1 / (4 * (Real.sqrt (k * Q * Real.pi) : ℂ)) *
              (-C * (1 - I) * Complex.exp (-I * ((k * Q : ℝ) : ℂ)) *
                ((N - I_card : ℕ) : ℂ) *
                ((Real.besselJ 0 (k * ‖r‖) : ℂ) + disturbFactor2 k r (txAngle M m) α)) *
              (-(1 - I) * Complex.exp (-I * ((k * P : ℝ) : ℂ)) /
                (4 * (Real.sqrt (k * P * Real.pi) : ℂ)) *
                Complex.exp (I * ((k * ⟪unitVec2D (txAngle M m), r⟫_ℝ : ℝ) : ℂ)))
            = (C * ((N - I_card : ℕ) : ℂ) * ((1 - I) * (1 - I)) *
                (Complex.exp (-I * ((k * Q : ℝ) : ℂ)) * Complex.exp (-I * ((k * P : ℝ) : ℂ)))) /
              (16 * ((Real.sqrt (k * Q * Real.pi) : ℂ) * (Real.sqrt (k * P * Real.pi) : ℂ))) *
              (Complex.exp (I * ((k * ⟪unitVec2D (txAngle M m), r⟫_ℝ : ℝ) : ℂ)) *
                ((Real.besselJ 0 (k * ‖r‖) : ℂ) + disturbFactor2 k r (txAngle M m) α)) := by
              ring
          _ = (C * ((N - I_card : ℕ) : ℂ) * (-2 * I) *
                Complex.exp (-I * ((k * (P + Q) : ℝ) : ℂ))) /
              (16 * ((k : ℂ) * (Real.pi : ℂ) * (Real.sqrt (P * Q) : ℂ))) *
              (Complex.exp (I * ((k * ⟪unitVec2D (txAngle M m), r⟫_ℝ : ℝ) : ℂ)) *
                ((Real.besselJ 0 (k * ‖r‖) : ℂ) + disturbFactor2 k r (txAngle M m) α)) := by
              rw [h1I, hexp, hsqPQ]
          _ = (-I * C * ((N - I_card : ℕ) : ℂ) * Complex.exp (-I * ((k * (P + Q) : ℝ) : ℂ)) /
                (8 * (k : ℂ) * (Real.pi : ℂ) * (Real.sqrt (P * Q) : ℂ))) *
              (Complex.exp (I * (k : ℂ) * (⟪unitVec2D (txAngle M m), r⟫_ℝ : ℂ)) *
                ((Real.besselJ 0 (k * ‖r‖) : ℂ) + disturbFactor2 k r (txAngle M m) α)) := by
              rw [hexp_r]
              ring
    simp_rw [hterm_split]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    congr 2
    have hint_m : ∀ m : Fin M, IntegrableOn
        (fun r' ↦ (O r' : ℂ) *
          (Complex.exp (I * (k : ℂ) * (⟪unitVec2D (txAngle M m), r - r'⟫_ℝ : ℂ)) *
            ((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) + disturbFactor1 k r r' (txAngle M m) α))) D := by
      intro m
      have hfun : (fun r' ↦ (O r' : ℂ) *
          (Complex.exp (I * (k : ℂ) * (⟪unitVec2D (txAngle M m), r - r'⟫_ℝ : ℂ)) *
            ((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) + disturbFactor1 k r r' (txAngle M m) α))) =
        fun r' ↦ Complex.exp (I * (k : ℂ) * (⟪unitVec2D (txAngle M m), r⟫_ℝ : ℂ)) *
          ((O r' : ℂ) * Complex.exp (-I * ((k * ⟪unitVec2D (txAngle M m), r'⟫_ℝ : ℝ) : ℂ)) *
            ((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) + disturbFactor1 k r r' (txAngle M m) α)) := by
        ext r'
        rw [inner_sub_right, Complex.ofReal_sub, mul_sub, Complex.exp_sub, div_eq_mul_inv,
          ← Complex.exp_neg]
        have he1 : Complex.exp (-(I * (k : ℂ) * (⟪unitVec2D (txAngle M m), r'⟫_ℝ : ℂ))) =
            Complex.exp (-I * ((k * ⟪unitVec2D (txAngle M m), r'⟫_ℝ : ℝ) : ℂ)) := by
          congr 1; push_cast; ring
        rw [he1]; ring
      rw [hfun]
      exact (hint_ff m).const_mul _
    have hint_s : ∀ s : Finset (Fin M), IntegrableOn
        (fun r' ↦ ∑ m ∈ s, (O r' : ℂ) *
          (Complex.exp (I * (k : ℂ) * (⟪unitVec2D (txAngle M m), r - r'⟫_ℝ : ℂ)) *
            ((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) + disturbFactor1 k r r' (txAngle M m) α))) D := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hint_m a).add ih
    have hsum_int :
        (∑ m : Fin M, ∫ r' in D, (O r' : ℂ) *
          (Complex.exp (I * (k : ℂ) * (⟪unitVec2D (txAngle M m), r - r'⟫_ℝ : ℂ)) *
            ((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) + disturbFactor1 k r r' (txAngle M m) α))) =
        ∫ r' in D, ∑ m : Fin M, (O r' : ℂ) *
          (Complex.exp (I * (k : ℂ) * (⟪unitVec2D (txAngle M m), r - r'⟫_ℝ : ℂ)) *
            ((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) + disturbFactor1 k r r' (txAngle M m) α)) := by
      induction (Finset.univ : Finset (Fin M)) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        rw [ih, integral_add (hint_m a) (hint_s s)]
    rw [hsum_int]
    refine setIntegral_congr_fun hD_meas fun r' _ ↦ ?_
    rw [Finset.mul_sum]
  have hmain_split :
      (((M : ℝ) / (8 * Real.pi * Real.sqrt (P * Q)) : ℝ) : ℂ) *
        (multiSourceLambda k P Q I_card D O α r +
          multiSourceGamma k P Q (N - I_card) C α r) =
      (((I_card : ℝ) / (64 * P * Q * Real.pi ^ 2) : ℝ) : ℂ) *
        (∫ r' in D, (O r' : ℂ) * ((M : ℂ) *
          (((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) ^ 2) +
            2 * ∑' p : ℕ, ((Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖) : ℂ) ^ 2) *
              (Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α)) : ℂ)))) +
      (-I * C * ((N - I_card : ℕ) : ℂ) * Complex.exp (-I * ((k * (P + Q) : ℝ) : ℂ)) /
        (8 * (k : ℂ) * (Real.pi : ℂ) * (Real.sqrt (P * Q) : ℂ))) *
        ((M : ℂ) * (((Real.besselJ 0 (k * ‖r‖) : ℂ) ^ 2) +
          2 * ∑' q : ℕ, (-1 : ℂ) ^ (q + 1) *
            ((Real.besselJ ((q + 1 : ℕ) : ℝ) (k * ‖r‖) : ℂ) ^ 2) *
            (Real.sinc (((q + 1 : ℕ) : ℝ) * α) : ℂ))) := by
    rw [multiSourceLambda_def, multiSourceGamma_def, mul_add]
    congr 1
    · have hpull :
          ∫ r' in D, (O r' : ℂ) * ((M : ℂ) *
            (((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) ^ 2) +
              2 * ∑' p : ℕ, ((Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖) : ℂ) ^ 2) *
                (Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α)) : ℂ))) =
          (M : ℂ) * ∫ r' in D, (O r' : ℂ) *
            (((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) ^ 2) +
              2 * ∑' p : ℕ, ((Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖) : ℂ) ^ 2) *
                (Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α)) : ℂ)) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun hD_meas fun r' _ ↦ by ring
      rw [hpull, ← mul_assoc, ← mul_assoc]
      congr 1
      have hsq : (Real.sqrt (P * Q) : ℂ) * (Real.sqrt (P * Q) : ℂ) = (P : ℂ) * (Q : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt hPQ_pos.le
      push_cast
      rw [show 64 * (P : ℂ) * (Q : ℂ) * (Real.pi : ℂ) ^ 2 =
        64 * ((P : ℂ) * (Q : ℂ)) * (Real.pi : ℂ) ^ 2 by ring, ← hsq]
      field_simp [hsqrtPQ_ne, hpi_ne]
      ring
    · push_cast
      ring
  have h3 :
      ‖(∑ m : Fin M, A_ff m * P_ff m) -
          (((M : ℝ) / (8 * Real.pi * Real.sqrt (P * Q)) : ℝ) : ℂ) *
            (multiSourceLambda k P Q I_card D O α r +
              multiSourceGamma k P Q (N - I_card) C α r)‖ ≤
        (M : ℝ) * (((I_card : ℝ) / (64 * P * Q * Real.pi ^ 2)) * M_O * volD * δ_tx +
          (‖C‖ * ((N - I_card : ℕ) : ℝ) / (8 * k * Real.pi * Real.sqrt (P * Q))) * δ_tx) := by
    have hsplit3 :
        (∑ m : Fin M, A_ff m * P_ff m) -
          (((M : ℝ) / (8 * Real.pi * Real.sqrt (P * Q)) : ℝ) : ℂ) *
            (multiSourceLambda k P Q I_card D O α r +
              multiSourceGamma k P Q (N - I_card) C α r) =
        ((((I_card : ℝ) / (64 * P * Q * Real.pi ^ 2) : ℝ) : ℂ) *
            (∫ r' in D, (O r' : ℂ) *
              (∑ m : Fin M, Complex.exp (I * (k : ℂ) * (⟪unitVec2D (txAngle M m), r - r'⟫_ℝ : ℂ)) *
                ((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) + disturbFactor1 k r r' (txAngle M m) α))) -
          (((I_card : ℝ) / (64 * P * Q * Real.pi ^ 2) : ℝ) : ℂ) *
            (∫ r' in D, (O r' : ℂ) * ((M : ℂ) *
              (((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) ^ 2) +
                2 * ∑' p : ℕ, ((Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖) : ℂ) ^ 2) *
                  (Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α)) : ℂ))))) +
        ((-I * C * ((N - I_card : ℕ) : ℂ) * Complex.exp (-I * ((k * (P + Q) : ℝ) : ℂ)) /
              (8 * (k : ℂ) * (Real.pi : ℂ) * (Real.sqrt (P * Q) : ℂ))) *
            (∑ m : Fin M, Complex.exp (I * (k : ℂ) * (⟪unitVec2D (txAngle M m), r⟫_ℝ : ℂ)) *
              ((Real.besselJ 0 (k * ‖r‖) : ℂ) + disturbFactor2 k r (txAngle M m) α)) -
          (-I * C * ((N - I_card : ℕ) : ℂ) * Complex.exp (-I * ((k * (P + Q) : ℝ) : ℂ)) /
              (8 * (k : ℂ) * (Real.pi : ℂ) * (Real.sqrt (P * Q) : ℂ))) *
            ((M : ℂ) * (((Real.besselJ 0 (k * ‖r‖) : ℂ) ^ 2) +
              2 * ∑' q : ℕ, (-1 : ℂ) ^ (q + 1) *
                ((Real.besselJ ((q + 1 : ℕ) : ℝ) (k * ‖r‖) : ℂ) ^ 2) *
                (Real.sinc (((q + 1 : ℕ) : ℝ) * α) : ℂ)))) := by
      rw [hsum_split, hmain_split]
      exact add_sub_add_comm _ _ _ _
    rw [hsplit3]
    have hint_sum_lam : IntegrableOn
        (fun r' ↦ (O r' : ℂ) *
          (∑ m : Fin M, Complex.exp (I * (k : ℂ) * (⟪unitVec2D (txAngle M m), r - r'⟫_ℝ : ℂ)) *
            ((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) + disturbFactor1 k r r' (txAngle M m) α))) D := by
      have hfun : (fun r' ↦ (O r' : ℂ) *
          (∑ m : Fin M, Complex.exp (I * (k : ℂ) * (⟪unitVec2D (txAngle M m), r - r'⟫_ℝ : ℂ)) *
            ((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) + disturbFactor1 k r r' (txAngle M m) α))) =
        fun r' ↦ ∑ m : Fin M, Complex.exp (I * (k : ℂ) * (⟪unitVec2D (txAngle M m), r⟫_ℝ : ℂ)) *
          ((O r' : ℂ) * Complex.exp (-I * ((k * ⟪unitVec2D (txAngle M m), r'⟫_ℝ : ℝ) : ℂ)) *
            ((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) + disturbFactor1 k r r' (txAngle M m) α)) := by
        ext r'
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [inner_sub_right, Complex.ofReal_sub, mul_sub, Complex.exp_sub, div_eq_mul_inv,
          ← Complex.exp_neg]
        have he1 : Complex.exp (-(I * (k : ℂ) * (⟪unitVec2D (txAngle M m), r'⟫_ℝ : ℂ))) =
            Complex.exp (-I * ((k * ⟪unitVec2D (txAngle M m), r'⟫_ℝ : ℝ) : ℂ)) := by
          congr 1; push_cast; ring
        rw [he1]; ring
      rw [hfun]
      induction (Finset.univ : Finset (Fin M)) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((hint_ff a).const_mul _).add ih
    have hlam_part :
        ‖(((I_card : ℝ) / (64 * P * Q * Real.pi ^ 2) : ℝ) : ℂ) *
            (∫ r' in D, (O r' : ℂ) *
              (∑ m : Fin M, Complex.exp (I * (k : ℂ) * (⟪unitVec2D (txAngle M m), r - r'⟫_ℝ : ℂ)) *
                ((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) + disturbFactor1 k r r' (txAngle M m) α))) -
          (((I_card : ℝ) / (64 * P * Q * Real.pi ^ 2) : ℝ) : ℂ) *
            (∫ r' in D, (O r' : ℂ) * ((M : ℂ) *
              (((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) ^ 2) +
                2 * ∑' p : ℕ, ((Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖) : ℂ) ^ 2) *
                  (Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α)) : ℂ))))‖ ≤
        (M : ℝ) * (((I_card : ℝ) / (64 * P * Q * Real.pi ^ 2)) * M_O * volD * δ_tx) := by
      have hint_lam_M : IntegrableOn
          (fun r' ↦ (O r' : ℂ) * ((M : ℂ) *
            (((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) ^ 2) +
              2 * ∑' p : ℕ, ((Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖) : ℂ) ^ 2) *
                (Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α)) : ℂ)))) D := by
        have heq : (fun r' ↦ (O r' : ℂ) * ((M : ℂ) *
            (((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) ^ 2) +
              2 * ∑' p : ℕ, ((Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖) : ℂ) ^ 2) *
                (Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α)) : ℂ)))) =
          fun r' ↦ (M : ℂ) * ((O r' : ℂ) *
            (((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) ^ 2) +
              2 * ∑' p : ℕ, ((Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖) : ℂ) ^ 2) *
                (Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α)) : ℂ))) := by
          ext r'; ring
        rw [heq]
        exact hint_lam.const_mul (M : ℂ)
      rw [← mul_sub, ← integral_sub hint_sum_lam hint_lam_M, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc ((I_card : ℝ) / (64 * P * Q * Real.pi ^ 2)) *
            ‖∫ r' in D, ((O r' : ℂ) *
                (∑ m : Fin M,
                  Complex.exp (I * (k : ℂ) * (⟪unitVec2D (txAngle M m), r - r'⟫_ℝ : ℂ)) *
                    ((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) + disturbFactor1 k r r' (txAngle M m) α)) -
              (O r' : ℂ) * ((M : ℂ) *
                (((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) ^ 2) +
                  2 * ∑' p : ℕ, ((Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖) : ℂ) ^ 2) *
                    (Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α)) : ℂ))))‖
          ≤ ((I_card : ℝ) / (64 * P * Q * Real.pi ^ 2)) *
              ((M_O * ((M : ℝ) * δ_tx)) * volume.real D) := by
            refine mul_le_mul_of_nonneg_left
              (norm_setIntegral_le_of_norm_le_const hD_fin.lt_top fun r' hr' ↦ ?_) (by positivity)
            rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul (hO_bd r' hr') (hquad_lam r' hr') (norm_nonneg _) hMO
        _ ≤ ((I_card : ℝ) / (64 * P * Q * Real.pi ^ 2)) * ((M_O * ((M : ℝ) * δ_tx)) * volD) := by
            gcongr
        _ = (M : ℝ) * (((I_card : ℝ) / (64 * P * Q * Real.pi ^ 2)) * M_O * volD * δ_tx) := by ring
    have hgam_part :
        ‖(-I * C * ((N - I_card : ℕ) : ℂ) * Complex.exp (-I * ((k * (P + Q) : ℝ) : ℂ)) /
              (8 * (k : ℂ) * (Real.pi : ℂ) * (Real.sqrt (P * Q) : ℂ))) *
            (∑ m : Fin M, Complex.exp (I * (k : ℂ) * (⟪unitVec2D (txAngle M m), r⟫_ℝ : ℂ)) *
              ((Real.besselJ 0 (k * ‖r‖) : ℂ) + disturbFactor2 k r (txAngle M m) α)) -
          (-I * C * ((N - I_card : ℕ) : ℂ) * Complex.exp (-I * ((k * (P + Q) : ℝ) : ℂ)) /
              (8 * (k : ℂ) * (Real.pi : ℂ) * (Real.sqrt (P * Q) : ℂ))) *
            ((M : ℂ) * (((Real.besselJ 0 (k * ‖r‖) : ℂ) ^ 2) +
              2 * ∑' q : ℕ, (-1 : ℂ) ^ (q + 1) *
                ((Real.besselJ ((q + 1 : ℕ) : ℝ) (k * ‖r‖) : ℂ) ^ 2) *
                (Real.sinc (((q + 1 : ℕ) : ℝ) * α) : ℂ)))‖ ≤
        (M : ℝ) *
          ((‖C‖ * ((N - I_card : ℕ) : ℝ) / (8 * k * Real.pi * Real.sqrt (P * Q))) * δ_tx) := by
      have hexp : ‖Complex.exp (-I * ((k * (P + Q) : ℝ) : ℂ))‖ = 1 := by
        rw [show -I * ((k * (P + Q) : ℝ) : ℂ) = ((-(k * (P + Q)) : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [← mul_sub, norm_mul, norm_div, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I,
        one_mul, Complex.norm_natCast, hexp, mul_one, norm_mul, norm_mul, norm_mul,
        Complex.norm_ofNat, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hk.le, Real.norm_of_nonneg Real.pi_pos.le,
        Real.norm_of_nonneg hsqrtPQ_pos.le]
      calc (‖C‖ * ((N - I_card : ℕ) : ℝ) / (8 * k * Real.pi * Real.sqrt (P * Q))) *
            ‖(∑ m : Fin M, Complex.exp (I * (k : ℂ) * (⟪unitVec2D (txAngle M m), r⟫_ℝ : ℂ)) *
                ((Real.besselJ 0 (k * ‖r‖) : ℂ) + disturbFactor2 k r (txAngle M m) α)) -
              (M : ℂ) * (((Real.besselJ 0 (k * ‖r‖) : ℂ) ^ 2) +
                2 * ∑' q : ℕ, (-1 : ℂ) ^ (q + 1) *
                  ((Real.besselJ ((q + 1 : ℕ) : ℝ) (k * ‖r‖) : ℂ) ^ 2) *
                  (Real.sinc (((q + 1 : ℕ) : ℝ) * α) : ℂ))‖
          ≤ (‖C‖ * ((N - I_card : ℕ) : ℝ) / (8 * k * Real.pi * Real.sqrt (P * Q))) *
              ((M : ℝ) * δ_tx) := by
            gcongr
        _ = (M : ℝ) * ((‖C‖ * ((N - I_card : ℕ) : ℝ) / (8 * k * Real.pi * Real.sqrt (P * Q))) *
              δ_tx) := by ring
    calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ (M : ℝ) * (((I_card : ℝ) / (64 * P * Q * Real.pi ^ 2)) * M_O * volD * δ_tx) +
            (M : ℝ) * ((‖C‖ * ((N - I_card : ℕ) : ℝ) /
              (8 * k * Real.pi * Real.sqrt (P * Q))) * δ_tx) := add_le_add hlam_part hgam_part
      _ = (M : ℝ) * (((I_card : ℝ) / (64 * P * Q * Real.pi ^ 2)) * M_O * volD * δ_tx +
            (‖C‖ * ((N - I_card : ℕ) : ℝ) / (8 * k * Real.pi * Real.sqrt (P * Q))) * δ_tx) := by
          ring
  have hl2_eq : l2Inner (multiSourceVec uScat k Q α C r) (txTestVec k P M r) =
      ∑ m : Fin M, S_m m * P_m m := by
    rw [l2Inner_def]
    rfl
  rw [hl2_eq]
  have htri :
      (∑ m : Fin M, S_m m * P_m m) -
        (((M : ℝ) / (8 * Real.pi * Real.sqrt (P * Q)) : ℝ) : ℂ) *
          (multiSourceLambda k P Q I_card D O α r +
            multiSourceGamma k P Q (N - I_card) C α r) =
      ((∑ m : Fin M, S_m m * P_m m) - (∑ m : Fin M, A_m m * P_ff m)) +
        (((∑ m : Fin M, A_m m * P_ff m) - (∑ m : Fin M, A_ff m * P_ff m)) +
          ((∑ m : Fin M, A_ff m * P_ff m) -
            (((M : ℝ) / (8 * Real.pi * Real.sqrt (P * Q)) : ℝ) : ℂ) *
              (multiSourceLambda k P Q I_card D O α r +
                multiSourceGamma k P Q (N - I_card) C α r))) := by ring
  rw [htri]
  calc ‖_ + (_ + _)‖
      ≤ ‖(∑ m : Fin M, S_m m * P_m m) - (∑ m : Fin M, A_m m * P_ff m)‖ +
          (‖(∑ m : Fin M, A_m m * P_ff m) - (∑ m : Fin M, A_ff m * P_ff m)‖ +
            ‖(∑ m : Fin M, A_ff m * P_ff m) -
              (((M : ℝ) / (8 * Real.pi * Real.sqrt (P * Q)) : ℝ) : ℂ) *
                (multiSourceLambda k P Q I_card D O α r +
                  multiSourceGamma k P Q (N - I_card) C α r)‖) :=
        (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ _ := add_le_add h1 (add_le_add h2 h3)
    _ = _ := by ring

/-- **Theorem 4.1 (Normalized indicator approximation, `\eqref{Structure_Multiple}`)**
(`DSM.tex` line 424): specialization of `abs_classicalIndicator_sub_structure_le` to
$\mathfrak{F}_{\mathrm{MSM}}(\mathbf{r}, C)$ and
$\Lambda_{\mathrm{exact}}(\mathbf{r}) + \Gamma_{\mathrm{exact}}(\mathbf{r})$. -/
theorem abs_dsmIndicatorMultiple_sub_structure_le {M N : ℕ} (uScat : Fin N → Fin M → ℂ)
    (k P Q α : ℝ) (C : ℂ) (r : EuclideanSpace ℝ (Fin 2)) (Λ Γ : ℂ) {c M_max ε_ip : ℝ}
    (hc : 0 ≤ c)
    (hM : 0 < l2Norm (multiSourceVec uScat k Q α C r))
    (hP : 0 < l2Norm (txTestVec k P M r))
    (hnorm : ‖l2Inner (multiSourceVec uScat k Q α C r) (txTestVec k P M r) -
      (c : ℂ) * (Λ + Γ)‖ ≤ ε_ip) :
    |dsmIndicatorMultiple uScat k P Q α C r - ‖Λ + Γ‖ / M_max| ≤
      ε_ip / (l2Norm (multiSourceVec uScat k Q α C r) * l2Norm (txTestVec k P M r)) +
        ‖Λ + Γ‖ *
          |c / (l2Norm (multiSourceVec uScat k Q α C r) * l2Norm (txTestVec k P M r)) -
            1 / M_max| :=
  abs_classicalIndicator_sub_structure_le _ _ _ hc hM hP hnorm

end Papers.arxiv_2504_18036
