module

public import PaperLib.Analysis.Gabor.GaussianWindow

/-!
# Wavelet Scaling Calculus and Periodized Parseval Decomposition

Wavelet scaling operator $D_c f(x) := c^{1/2} f(c x)$ ($c > 0$) on $\mathbb{R}$ and
$L^2(\mathbb{R}, \mathbb{C})$, irregular and standard wavelet systems, diagonal and off-diagonal
frequency correlation sums, and the periodized Parseval inner-product identity on $[0, b^{-1})$.

## Main declarations

- Wavelet scaling & systems: `waveletScaleFun`, `waveletScaleFun_def`, `waveletScaleFun_apply`,
  `waveletScaleFun_one`, `waveletScaleFun_mul`, `waveletScaleLp`, `waveletScaleLp_def`,
  `coeFn_waveletScaleLp`, `coeFn_waveletScaleLp_toLp`, `waveletScaleLp_one`, `waveletScaleLp_mul`,
  `waveletScaleLp_symm`, `waveletScaleLp_eq_dilateLp`, `fourierTransform_waveletScaleLp`,
  `coeFn_fourierTransform_waveletScaleLp_translateLp`, `irregWaveletSystemLp`,
  `irregWaveletSystemLp_def`, `irregWaveletSystemLp_apply`, `waveletSystemLp`,
  `waveletSystemLp_def`, `waveletSystemLp_apply`.
- Frequency correlation sums and `ℝ≥0∞` frame bounds: `waveletDiagSum`, `waveletDiagSum_def`,
  `waveletDiagSum_apply`, `waveletOffDiagSum`, `waveletOffDiagSum_def`, `waveletOffDiagSum_apply`,
  `waveletUpperBoundENN`, `waveletUpperBoundENN_def`, `waveletLowerBoundENN`,
  `waveletLowerBoundENN_def`, `waveletDiagSum_congr_ae`, `waveletOffDiagSum_congr_ae`.
- Periodized Parseval inner-product decomposition: `wavelet_inner_sq_tsum_eq`,
  `wavelet_periodized_integral_decomp`.

## Source correspondence

From `2025Wavelets-arXive-Version.tex` (`arXiv:2509.07503v1`,
Subsection 1.2 `\label{242507c}`):
- Scaling and wavelet systems: `waveletScaleFun`, `waveletScaleLp`,
  `irregWaveletSystemLp`, `waveletSystemLp`.
- Frequency correlation sums and bounds: `waveletDiagSum`,
  `waveletOffDiagSum`, `waveletUpperBoundENN`, `waveletLowerBoundENN`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2509_07503

public section
noncomputable section

open MeasureTheory Set Filter Topology Gabor
open scoped ENNReal NNReal FourierTransform InnerProductSpace ComplexConjugate

/-! ### Wavelet scaling operator `D_c f(x) = c^{1/2} f(c x)` -/

/-- Pointwise wavelet scaling `(D_c f)(x) = c^{1/2} * f (c * x)` on `ℝ → ℂ`. -/
def waveletScaleFun (c : ℝ) (f : ℝ → ℂ) : ℝ → ℂ := fun x ↦ (Real.sqrt c : ℂ) * f (c * x)

/-- Definitional equation for `waveletScaleFun`. -/
theorem waveletScaleFun_def (c : ℝ) (f : ℝ → ℂ) :
    waveletScaleFun c f = fun x ↦ (Real.sqrt c : ℂ) * f (c * x) := by rfl

/-- Evaluation formula for `waveletScaleFun`. -/
@[simp, grind =] theorem waveletScaleFun_apply (c : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    waveletScaleFun c f x = (Real.sqrt c : ℂ) * f (c * x) := by rfl

/-- Scaling by `1` acts as the identity on `ℝ → ℂ`. -/
@[simp, grind =] theorem waveletScaleFun_one (f : ℝ → ℂ) : waveletScaleFun 1 f = f := by
  funext x; simp [waveletScaleFun_apply]

/-- Multiplicative composition law `D_{c₁} (D_{c₂} f) = D_{c₁ * c₂} f` for `0 ≤ c₁, c₂`. -/
theorem waveletScaleFun_mul {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (_hc₂ : 0 ≤ c₂) (f : ℝ → ℂ) :
    waveletScaleFun c₁ (waveletScaleFun c₂ f) = waveletScaleFun (c₁ * c₂) f := by
  funext x; simp only [waveletScaleFun_apply]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.sqrt_mul hc₁ c₂,
    show c₂ * (c₁ * x) = c₁ * c₂ * x by ring]

/-- Unitary `L²` wavelet scaling `D_c : L²(ℝ, ℂ) ≃ₗᵢ[ℂ] L²(ℝ, ℂ)` for `c > 0`, acting a.e. by
`f ↦ c^{1/2} * f (c * ·)`. -/
def waveletScaleLp (c : ℝ) (hc : 0 < c) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.dilateLinearIsometryEquiv ℝ ℂ c hc.ne'

/-- Definitional equation for `waveletScaleLp`. -/
theorem waveletScaleLp_def (c : ℝ) (hc : 0 < c) :
    waveletScaleLp c hc = Lp.dilateLinearIsometryEquiv ℝ ℂ c hc.ne' := by rfl

/-- Almost-everywhere evaluation formula for `waveletScaleLp`. -/
theorem coeFn_waveletScaleLp {c : ℝ} (hc : 0 < c) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(waveletScaleLp c hc f) : ℝ → ℂ) =ᵐ[volume] waveletScaleFun c f := by
  filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv c hc.ne' f] with x hx
  simp only [waveletScaleLp_def, waveletScaleFun_apply, Complex.real_smul, smul_eq_mul] at hx ⊢
  rw [hx, Module.finrank_self, Nat.cast_one, abs_of_pos hc, ← Real.sqrt_eq_rpow]

/-- Almost-everywhere evaluation of `waveletScaleLp c hc` on `hg.toLp g`. -/
theorem coeFn_waveletScaleLp_toLp {c : ℝ} (hc : 0 < c) {g : ℝ → ℂ} (hg : MemLp g 2 volume) :
    (⇑(waveletScaleLp c hc (hg.toLp g)) : ℝ → ℂ) =ᵐ[volume] waveletScaleFun c g := by
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc.ne'
  filter_upwards [coeFn_waveletScaleLp hc (hg.toLp g), hqmp.ae_eq_comp hg.coeFn_toLp] with
    x hx hcomp
  simp only [Function.comp_apply, smul_eq_mul] at hcomp
  simp only [waveletScaleFun_apply] at hx ⊢; rw [hx, hcomp]

/-- Wavelet scaling by `1` is the identity on `L²(ℝ, ℂ)`. -/
@[simp, grind =] theorem waveletScaleLp_one (f : Lp ℂ 2 (volume : Measure ℝ)) :
    waveletScaleLp 1 one_pos f = f := by
  rw [waveletScaleLp_def]
  simpa only [LinearIsometryEquiv.coe_refl, id_eq] using
    DFunLike.congr_fun (Lp.dilateLinearIsometryEquiv_one (E := ℝ) (H := ℂ)) f

/-- Multiplicative composition law `D_{c₁} (D_{c₂} f) = D_{c₁ * c₂} f` on `L²(ℝ, ℂ)`. -/
theorem waveletScaleLp_mul {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    waveletScaleLp c₁ hc₁ (waveletScaleLp c₂ hc₂ f) =
      waveletScaleLp (c₁ * c₂) (mul_pos hc₁ hc₂) f := by
  rw [waveletScaleLp_def, waveletScaleLp_def, waveletScaleLp_def,
    ← LinearIsometryEquiv.trans_apply, Lp.dilateLinearIsometryEquiv_trans]
  congr 1; simp only [mul_comm]

/-- The inverse of `waveletScaleLp c hc` is `waveletScaleLp c⁻¹ (inv_pos.mpr hc)`. -/
@[simp, grind =] theorem waveletScaleLp_symm {c : ℝ} (hc : 0 < c) :
    (waveletScaleLp c hc).symm = waveletScaleLp c⁻¹ (inv_pos.mpr hc) := by
  rw [waveletScaleLp_def, waveletScaleLp_def, Lp.dilateLinearIsometryEquiv_symm]

/-- Relation to `Gabor.dilateLp`: `waveletScaleLp c hc = Gabor.dilateLp c⁻¹ (inv_pos.mpr hc)`. -/
theorem waveletScaleLp_eq_dilateLp {c : ℝ} (hc : 0 < c) :
    waveletScaleLp c hc = Gabor.dilateLp c⁻¹ (inv_pos.mpr hc) := by
  rw [waveletScaleLp_def, Gabor.dilateLp_def]; simp only [inv_inv]

/-- Fourier intertwining of wavelet scaling on `L²(ℝ, ℂ)`:
`𝓕 (D_c f) = D_{c⁻¹} (𝓕 f)` for `c > 0`. -/
theorem fourierTransform_waveletScaleLp {c : ℝ} (hc : 0 < c) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp.fourierTransformₗᵢ ℝ ℂ (waveletScaleLp c hc f) =
      waveletScaleLp c⁻¹ (inv_pos.mpr hc) (Lp.fourierTransformₗᵢ ℝ ℂ f) := by
  rw [waveletScaleLp_eq_dilateLp hc, waveletScaleLp_eq_dilateLp (inv_pos.mpr hc)]
  simpa only [inv_inv] using Gabor.fourierTransform_dilateLp (inv_pos.mpr hc) f

/-- Almost-everywhere Fourier evaluation of a scaled and translated `L²(ℝ, ℂ)` function:
`𝓕 (D_lam (T_y ψ)) γ = lam^{-1/2} * exp (-2π i y (γ / lam)) * (𝓕 ψ) (γ / lam)` a.e. -/
theorem coeFn_fourierTransform_waveletScaleLp_translateLp {lam : ℝ} (hlam : 0 < lam) (y : ℝ)
    (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(Lp.fourierTransformₗᵢ ℝ ℂ
      (waveletScaleLp lam hlam (Gabor.translateLp y ψ))) : ℝ → ℂ) =ᵐ[volume]
      fun γ ↦ ((Real.sqrt lam)⁻¹ : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (y : ℂ) * ((γ / lam : ℝ) : ℂ)) *
        (Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) (γ / lam) := by
  have h1 : Lp.fourierTransformₗᵢ ℝ ℂ (waveletScaleLp lam hlam (Gabor.translateLp y ψ)) =
      waveletScaleLp lam⁻¹ (inv_pos.mpr hlam)
        (Gabor.modulateLp (-y) (Lp.fourierTransformₗᵢ ℝ ℂ ψ)) := by
    rw [fourierTransform_waveletScaleLp, Gabor.fourierTransform_translateLp]
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hlam.ne')
  filter_upwards [Lp.ext_iff.mp h1,
    coeFn_waveletScaleLp (inv_pos.mpr hlam)
      (Gabor.modulateLp (-y) (Lp.fourierTransformₗᵢ ℝ ℂ ψ)),
    hqmp.ae_eq_comp
      (Gabor.coeFn_modulateLp (-y) (Lp.fourierTransformₗᵢ ℝ ℂ ψ))] with γ h_eq h_sc h_mod
  simp only [Function.comp_apply, smul_eq_mul, inv_mul_eq_div, waveletScaleFun_apply,
    Gabor.modulateFun_apply] at h_eq h_sc h_mod
  rw [h_eq, h_sc, h_mod, Real.sqrt_inv, Complex.ofReal_inv, ← mul_assoc]
  exact congrArg (· * _)
    (congrArg (((Real.sqrt lam)⁻¹ : ℂ) * ·) (congrArg Complex.exp (by push_cast; ring)))

/-! ### Irregular and standard wavelet systems -/

/-- The irregular wavelet system `{(D_{lam j} T_{k * b} ψ)}_{(j, k) ∈ ℤ × ℤ}` in `L²(ℝ, ℂ)`. -/
def irregWaveletSystemLp (ψ : Lp ℂ 2 (volume : Measure ℝ)) (lam : ℤ → ℝ)
    (hlam : ∀ j, 0 < lam j) (b : ℝ) : ℤ × ℤ → Lp ℂ 2 (volume : Measure ℝ) :=
  fun jk ↦ waveletScaleLp (lam jk.1) (hlam jk.1) (Gabor.translateLp ((jk.2 : ℝ) * b) ψ)

/-- Definitional equation for `irregWaveletSystemLp`. -/
theorem irregWaveletSystemLp_def (ψ : Lp ℂ 2 (volume : Measure ℝ)) (lam : ℤ → ℝ)
    (hlam : ∀ j, 0 < lam j) (b : ℝ) :
    irregWaveletSystemLp ψ lam hlam b = fun jk ↦
      waveletScaleLp (lam jk.1) (hlam jk.1) (Gabor.translateLp ((jk.2 : ℝ) * b) ψ) := by rfl

/-- Evaluation formula for `irregWaveletSystemLp`. -/
@[simp, grind =] theorem irregWaveletSystemLp_apply (ψ : Lp ℂ 2 (volume : Measure ℝ))
    (lam : ℤ → ℝ) (hlam : ∀ j, 0 < lam j) (b : ℝ) (jk : ℤ × ℤ) :
    irregWaveletSystemLp ψ lam hlam b jk =
      waveletScaleLp (lam jk.1) (hlam jk.1) (Gabor.translateLp ((jk.2 : ℝ) * b) ψ) := by rfl

/-- The standard wavelet system `{(D_{a ^ j} T_{k * b} ψ)}_{(j, k) ∈ ℤ × ℤ}` in `L²(ℝ, ℂ)`. -/
def waveletSystemLp (ψ : Lp ℂ 2 (volume : Measure ℝ)) (a : ℝ) (ha : 0 < a) (b : ℝ) :
    ℤ × ℤ → Lp ℂ 2 (volume : Measure ℝ) :=
  irregWaveletSystemLp ψ (fun j ↦ a ^ j) (fun j ↦ zpow_pos ha j) b

/-- Definitional equation for `waveletSystemLp`. -/
theorem waveletSystemLp_def (ψ : Lp ℂ 2 (volume : Measure ℝ)) (a : ℝ) (ha : 0 < a) (b : ℝ) :
    waveletSystemLp ψ a ha b =
      irregWaveletSystemLp ψ (fun j ↦ a ^ j) (fun j ↦ zpow_pos ha j) b := by rfl

/-- Evaluation formula for `waveletSystemLp`. -/
@[simp, grind =] theorem waveletSystemLp_apply (ψ : Lp ℂ 2 (volume : Measure ℝ)) (a : ℝ)
    (ha : 0 < a) (b : ℝ) (jk : ℤ × ℤ) :
    waveletSystemLp ψ a ha b jk =
      waveletScaleLp (a ^ jk.1) (zpow_pos ha jk.1) (Gabor.translateLp ((jk.2 : ℝ) * b) ψ) := by rfl

/-! ### Diagonal and off-diagonal wavelet sums and `ℝ≥0∞` bounds -/

/-- The diagonal Calderon-type sum `∑' j : ℤ, ‖φ (γ / lam j)‖ₑ ^ 2` in `ℝ≥0∞`. -/
def waveletDiagSum (φ : ℝ → ℂ) (lam : ℤ → ℝ) (γ : ℝ) : ℝ≥0∞ :=
  ∑' j : ℤ, ‖φ (γ / lam j)‖ₑ ^ 2

/-- Definitional equation for `waveletDiagSum`. -/
theorem waveletDiagSum_def (φ : ℝ → ℂ) (lam : ℤ → ℝ) (γ : ℝ) :
    waveletDiagSum φ lam γ = ∑' j : ℤ, ‖φ (γ / lam j)‖ₑ ^ 2 := by rfl

/-- Evaluation formula for `waveletDiagSum`. -/
@[simp, grind =] theorem waveletDiagSum_apply (φ : ℝ → ℂ) (lam : ℤ → ℝ) (γ : ℝ) :
    waveletDiagSum φ lam γ = ∑' j : ℤ, ‖φ (γ / lam j)‖ₑ ^ 2 := by rfl

/-- The off-diagonal wavelet cross-sum
`∑' k : {k : ℤ // k ≠ 0}, ∑' j : ℤ, ‖φ (γ / lam j) * φ (γ / lam j + k / b)‖ₑ` in `ℝ≥0∞`. -/
def waveletOffDiagSum (φ : ℝ → ℂ) (lam : ℤ → ℝ) (b : ℝ) (γ : ℝ) : ℝ≥0∞ :=
  ∑' k : {k : ℤ // k ≠ 0}, ∑' j : ℤ, ‖φ (γ / lam j) * φ (γ / lam j + (k.1 : ℝ) / b)‖ₑ

/-- Definitional equation for `waveletOffDiagSum`. -/
theorem waveletOffDiagSum_def (φ : ℝ → ℂ) (lam : ℤ → ℝ) (b : ℝ) (γ : ℝ) :
    waveletOffDiagSum φ lam b γ = ∑' k : {k : ℤ // k ≠ 0}, ∑' j : ℤ,
      ‖φ (γ / lam j) * φ (γ / lam j + (k.1 : ℝ) / b)‖ₑ := by rfl

/-- Evaluation formula for `waveletOffDiagSum`. -/
@[simp, grind =] theorem waveletOffDiagSum_apply (φ : ℝ → ℂ) (lam : ℤ → ℝ) (b : ℝ) (γ : ℝ) :
    waveletOffDiagSum φ lam b γ = ∑' k : {k : ℤ // k ≠ 0}, ∑' j : ℤ,
      ‖φ (γ / lam j) * φ (γ / lam j + (k.1 : ℝ) / b)‖ₑ := by rfl

/-- The `ℝ≥0∞`-valued upper frame bound
`b⁻¹ * essSup_γ (waveletDiagSum ψ̂ lam γ + waveletOffDiagSum ψ̂ lam b γ)`. -/
def waveletUpperBoundENN (ψ : Lp ℂ 2 (volume : Measure ℝ)) (lam : ℤ → ℝ) (b : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal b⁻¹ *
    essSup (fun γ ↦ waveletDiagSum (Lp.fourierTransformₗᵢ ℝ ℂ ψ) lam γ +
      waveletOffDiagSum (Lp.fourierTransformₗᵢ ℝ ℂ ψ) lam b γ) volume

/-- Definitional equation for `waveletUpperBoundENN`. -/
theorem waveletUpperBoundENN_def (ψ : Lp ℂ 2 (volume : Measure ℝ)) (lam : ℤ → ℝ) (b : ℝ) :
    waveletUpperBoundENN ψ lam b =
      ENNReal.ofReal b⁻¹ *
        essSup (fun γ ↦ waveletDiagSum (Lp.fourierTransformₗᵢ ℝ ℂ ψ) lam γ +
          waveletOffDiagSum (Lp.fourierTransformₗᵢ ℝ ℂ ψ) lam b γ) volume := by rfl

/-- The `ℝ≥0∞`-valued lower frame bound
`b⁻¹ * essInf_γ (waveletDiagSum ψ̂ lam γ - waveletOffDiagSum ψ̂ lam b γ)`. -/
def waveletLowerBoundENN (ψ : Lp ℂ 2 (volume : Measure ℝ)) (lam : ℤ → ℝ) (b : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal b⁻¹ *
    essInf (fun γ ↦ waveletDiagSum (Lp.fourierTransformₗᵢ ℝ ℂ ψ) lam γ -
      waveletOffDiagSum (Lp.fourierTransformₗᵢ ℝ ℂ ψ) lam b γ) volume

/-- Definitional equation for `waveletLowerBoundENN`. -/
theorem waveletLowerBoundENN_def (ψ : Lp ℂ 2 (volume : Measure ℝ)) (lam : ℤ → ℝ) (b : ℝ) :
    waveletLowerBoundENN ψ lam b =
      ENNReal.ofReal b⁻¹ *
        essInf (fun γ ↦ waveletDiagSum (Lp.fourierTransformₗᵢ ℝ ℂ ψ) lam γ -
          waveletOffDiagSum (Lp.fourierTransformₗᵢ ℝ ℂ ψ) lam b γ) volume := by rfl

private lemma qmp_div_const {c : ℝ} (hc : c ≠ 0) :
    QuasiMeasurePreserving (fun γ : ℝ ↦ γ / c) (volume : Measure ℝ) volume := by
  have h : (fun γ : ℝ ↦ γ / c) = fun γ : ℝ ↦ c⁻¹ • γ :=
    funext fun γ ↦ by rw [div_eq_inv_mul, smul_eq_mul]
  rw [h]
  exact Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hc)

private lemma qmp_div_add_const {c d : ℝ} (hc : c ≠ 0) :
    QuasiMeasurePreserving (fun γ : ℝ ↦ γ / c + d) (volume : Measure ℝ) volume :=
  (measurePreserving_add_right volume d).quasiMeasurePreserving.comp (qmp_div_const hc)

/-- Almost-everywhere congruence for `waveletDiagSum`. -/
theorem waveletDiagSum_congr_ae {φ₁ φ₂ : ℝ → ℂ} (hφ : φ₁ =ᵐ[volume] φ₂)
    {lam : ℤ → ℝ} (hlam : ∀ j, lam j ≠ 0) :
    waveletDiagSum φ₁ lam =ᵐ[volume] waveletDiagSum φ₂ lam := by
  have hall : ∀ j : ℤ, ∀ᵐ γ ∂volume, φ₁ (γ / lam j) = φ₂ (γ / lam j) :=
    fun j ↦ (qmp_div_const (hlam j)).ae_eq_comp hφ
  filter_upwards [ae_all_iff.mpr hall] with γ hγ
  simp only [waveletDiagSum_apply]
  exact tsum_congr fun j ↦ by rw [hγ j]

/-- Almost-everywhere congruence for `waveletOffDiagSum`. -/
theorem waveletOffDiagSum_congr_ae {φ₁ φ₂ : ℝ → ℂ} (hφ : φ₁ =ᵐ[volume] φ₂)
    {lam : ℤ → ℝ} (hlam : ∀ j, lam j ≠ 0) (b : ℝ) :
    waveletOffDiagSum φ₁ lam b =ᵐ[volume] waveletOffDiagSum φ₂ lam b := by
  have hall₁ : ∀ j : ℤ, ∀ᵐ γ ∂volume, φ₁ (γ / lam j) = φ₂ (γ / lam j) :=
    fun j ↦ (qmp_div_const (hlam j)).ae_eq_comp hφ
  have hall₂ : ∀ p : {k : ℤ // k ≠ 0} × ℤ, ∀ᵐ γ ∂volume,
      φ₁ (γ / lam p.2 + (p.1.1 : ℝ) / b) = φ₂ (γ / lam p.2 + (p.1.1 : ℝ) / b) :=
    fun p ↦ (qmp_div_add_const (hlam p.2)).ae_eq_comp hφ
  filter_upwards [ae_all_iff.mpr hall₁, ae_all_iff.mpr hall₂] with γ hγ₁ hγ₂
  simp only [waveletOffDiagSum_apply]
  exact tsum_congr fun k ↦ tsum_congr fun j ↦ by rw [hγ₁ j, hγ₂ (k, j)]

/-! ### Periodized inner-product and Parseval calculation on `[0, 1/b)` -/

private lemma exp_two_pi_I_mul_int (m : ℤ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I m

private lemma iUnion_Ico_mul (b : ℝ) (hb : 0 < b) :
    (⋃ m : ℤ, Set.Ico ((m : ℝ) * b⁻¹) (((m : ℝ) + 1) * b⁻¹)) = Set.univ := by
  ext ω
  refine ⟨fun _ ↦ trivial, fun _ ↦ mem_iUnion.mpr ⟨⌊ω * b⌋, ?_, ?_⟩⟩
  · rw [← le_div_iff₀ (inv_pos.mpr hb), div_inv_eq_mul]; exact Int.floor_le _
  · rw [← div_lt_iff₀ (inv_pos.mpr hb), div_inv_eq_mul]; exact Int.lt_floor_add_one _

private lemma pairwiseDisjoint_Ico_mul (b : ℝ) (hb : 0 < b) :
    Pairwise (Function.onFun Disjoint fun m : ℤ ↦
      Set.Ico ((m : ℝ) * b⁻¹) (((m : ℝ) + 1) * b⁻¹)) := by
  intro j k _
  rw [Function.onFun, Set.disjoint_left]
  intro ω ⟨hj1, hj2⟩ ⟨hk1, hk2⟩
  have hb_inv : 0 < b⁻¹ := inv_pos.mpr hb
  have h1 : j < k + 1 := by exact_mod_cast (lt_of_mul_lt_mul_right (hj1.trans_lt hk2) hb_inv.le)
  have h2 : k < j + 1 := by exact_mod_cast (lt_of_mul_lt_mul_right (hk1.trans_lt hj2) hb_inv.le)
  omega

private lemma setIntegral_Ico_add_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {b : ℝ} (hb : 0 < b) (m : ℤ) :
    ∫ ω in Set.Ico ((m : ℝ) * b⁻¹) (((m : ℝ) + 1) * b⁻¹), f ω ∂volume =
      ∫ ω in Set.Ico (0 : ℝ) b⁻¹, f (ω + (m : ℝ) * b⁻¹) ∂volume := by
  have hpre : (fun ω : ℝ ↦ ω + (m : ℝ) * b⁻¹) ⁻¹' Set.Ico ((m : ℝ) * b⁻¹) (((m : ℝ) + 1) * b⁻¹) =
      Set.Ico (0 : ℝ) b⁻¹ := by
    ext ω; simp only [mem_preimage, mem_Ico]
    have hb_inv : 0 < b⁻¹ := inv_pos.mpr hb
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩
  rw [← (measurePreserving_add_right volume ((m : ℝ) * b⁻¹)).setIntegral_preimage_emb
    (measurableEmbedding_addRight ((m : ℝ) * b⁻¹)), hpre]

private lemma wavelet_compact_support_finset {R c b : ℝ} (hc : 0 < c) (hb : 0 < b)
    {G : ℝ → ℂ} (hG_supp : ∀ γ : ℝ, R < |γ| → G γ = 0) :
    let N : ℕ := ⌈(R / c) * b⌉₊ + 2
    let S : Finset ℤ := Finset.Icc (-(N : ℤ)) N
    (∀ ω : ℝ, G (c * ω) ≠ 0 → ∃ m ∈ S, ω ∈ Set.Ico ((m : ℝ) * b⁻¹) (((m : ℝ) + 1) * b⁻¹)) ∧
    (∀ ω ∈ Set.Icc (0 : ℝ) b⁻¹, ∀ m : ℤ, m ∉ S → G (c * (ω + (m : ℝ) * b⁻¹)) = 0) := by
  intro N S
  have hN_gt : (R / c) * b + 1 < (N : ℝ) := by
    have h1 : (R / c) * b ≤ (⌈(R / c) * b⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (N : ℝ) = (⌈(R / c) * b⌉₊ : ℝ) + 2 := by simp [N]
    linarith
  refine ⟨fun ω hne ↦ ?_, fun ω hω m hm ↦ ?_⟩
  · have hle : |ω| ≤ R / c := by
      have hle' : |c * ω| ≤ R := by
        by_contra hgt; exact hne (hG_supp (c * ω) (lt_of_not_ge hgt))
      rwa [abs_mul, abs_of_pos hc, mul_comm, ← le_div_iff₀ hc] at hle'
    let m : ℤ := ⌊ω * b⌋
    have hm1 : (m : ℝ) * b⁻¹ ≤ ω := by
      rw [← le_div_iff₀ (inv_pos.mpr hb), div_inv_eq_mul]; exact Int.floor_le _
    have hm2 : ω < ((m : ℝ) + 1) * b⁻¹ := by
      rw [← div_lt_iff₀ (inv_pos.mpr hb), div_inv_eq_mul]; exact Int.lt_floor_add_one _
    have hwb : |ω * b| ≤ (R / c) * b := by
      rw [abs_mul, abs_of_pos hb]; exact mul_le_mul_of_nonneg_right hle hb.le
    rw [abs_le] at hwb
    have hm_abs : |(m : ℝ)| ≤ (R / c) * b + 1 := abs_le.mpr
      ⟨by linarith [Int.sub_one_lt_floor (ω * b)], by linarith [Int.floor_le (ω * b)]⟩
    have hlt : |(m : ℝ)| < (N : ℝ) := hm_abs.trans_lt hN_gt
    rw [abs_lt] at hlt
    exact ⟨m, Finset.mem_Icc.mpr ⟨by exact_mod_cast hlt.1.le, by exact_mod_cast hlt.2.le⟩, hm1, hm2⟩
  · by_contra hne
    have hle : |c * (ω + (m : ℝ) * b⁻¹)| ≤ R := by
      by_contra hgt; exact hne (hG_supp _ (lt_of_not_ge hgt))
    rw [abs_mul, abs_of_pos hc, mul_comm, ← le_div_iff₀ hc] at hle
    have hm_abs : |(m : ℝ)| * b⁻¹ ≤ R / c + b⁻¹ := by
      have h1 : |(m : ℝ) * b⁻¹| ≤ |ω + (m : ℝ) * b⁻¹| + |ω| := by
        simpa [add_sub_cancel_left] using abs_sub (ω + (m : ℝ) * b⁻¹) ω
      have h2 : |ω| ≤ b⁻¹ := abs_le.mpr ⟨by linarith [hω.1, inv_pos.mpr hb], hω.2⟩
      rw [abs_mul, abs_of_pos (inv_pos.mpr hb)] at h1; linarith
    have hm_bound : |(m : ℝ)| ≤ (R / c) * b + 1 := by
      have h3 := mul_le_mul_of_nonneg_right hm_abs hb.le
      rwa [mul_assoc, inv_mul_cancel₀ hb.ne', mul_one, add_mul, inv_mul_cancel₀ hb.ne'] at h3
    have hlt : |(m : ℝ)| < (N : ℝ) := hm_bound.trans_lt hN_gt
    rw [abs_lt] at hlt
    exact hm (Finset.mem_Icc.mpr ⟨by exact_mod_cast hlt.1.le, by exact_mod_cast hlt.2.le⟩)

/-- `L²`-membership under positive dilation `ω ↦ G (c * ω)`. -/
theorem memLp_comp_mul_pos {G : ℝ → ℂ} (hG : MemLp G 2 volume) {c : ℝ} (hc : 0 < c) :
    MemLp (fun ω : ℝ ↦ G (c * ω)) 2 volume := by
  have hsc := hG.unitaryDilate hc.ne'
  have hpos : 0 < |c| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) :=
    Real.rpow_pos_of_pos (abs_pos.mpr hc.ne') _
  refine (hsc.const_smul (|c| ^ ((Module.finrank ℝ ℝ : ℝ) / 2))⁻¹).ae_eq (.of_forall fun ω ↦ ?_)
  dsimp only [Pi.smul_apply]
  rw [smul_eq_mul, Complex.real_smul, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hpos.ne', Complex.ofReal_one, one_mul]

/-- `L²` and `L¹` integrability of the frequency product `ω ↦ star (ψ̂ ω) * G (c * ω)`. -/
theorem wavelet_hj_memLp {c M : ℝ} (hc : 0 < c) (hM : 0 < M)
    (ψ : Lp ℂ 2 (volume : Measure ℝ)) {G : ℝ → ℂ} (hG_meas : Measurable G)
    (hG_mem : MemLp G 2 volume) (hG_bd : ∀ γ : ℝ, ‖G γ‖ ≤ M) :
    MemLp (fun ω ↦ star ((Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) ω) * G (c * ω)) 2 volume ∧
    Integrable (fun ω ↦ star ((Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) ω) * G (c * ω)) volume := by
  have hψ_mem : MemLp (Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) 2 volume := Lp.memLp _
  have hψ_meas : Measurable (Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) :=
    (Lp.stronglyMeasurable _).measurable
  have hstar : MemLp (fun ω : ℝ ↦ star ((Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) ω)) 2 volume :=
    hψ_mem.norm.mono' (continuous_star.comp_aestronglyMeasurable hψ_meas.aestronglyMeasurable)
      (.of_forall fun _ ↦ by simp)
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ star ((Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) ω) * G (c * ω)) volume :=
    hstar.aestronglyMeasurable.mul (hG_meas.comp (measurable_const_mul c)).aestronglyMeasurable
  have hmem : MemLp (fun ω ↦ star ((Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) ω) * G (c * ω)) 2 volume :=
    (hψ_mem.const_mul (M : ℂ)).norm.mono' hmeas (.of_forall fun ω ↦ by
      simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg hM.le]
      rw [mul_comm M]
      exact mul_le_mul_of_nonneg_left (hG_bd (c * ω)) (norm_nonneg _))
  exact ⟨hmem, hstar.integrable_mul (memLp_comp_mul_pos hG_mem hc)⟩

/-- Periodized Parseval formula for a single scale `c > 0` across all shifts `k ∈ ℤ`. -/
theorem wavelet_inner_sq_tsum_eq {c b R M : ℝ} (hc : 0 < c) (hb : 0 < b)
    (hM : 0 < M) (ψ g : Lp ℂ 2 (volume : Measure ℝ)) {G : ℝ → ℂ}
    (hG_ae : G =ᵐ[volume] (g : ℝ → ℂ)) (hG_meas : Measurable G) (hG_mem : MemLp G 2 volume)
    (hG_supp : ∀ γ : ℝ, R < |γ| → G γ = 0) (hG_bd : ∀ γ : ℝ, ‖G γ‖ ≤ M) :
    HasSum (fun k : ℤ ↦
        ‖⟪Lp.fourierTransformₗᵢ ℝ ℂ (waveletScaleLp c hc (Gabor.translateLp ((k : ℝ) * b) ψ)),
          g⟫_ℂ‖ ^ 2)
      ((c / b) * ∫ ω in Set.Ico (0 : ℝ) b⁻¹,
        ‖∑ m ∈ Finset.Icc (-(⌈(R / c) * b⌉₊ + 2 : ℤ)) (⌈(R / c) * b⌉₊ + 2),
          star ((Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) (ω + (m : ℝ) * b⁻¹)) *
            G (c * (ω + (m : ℝ) * b⁻¹))‖ ^ 2 ∂volume) := by
  let ψhat : ℝ → ℂ := (Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ)
  let h_j : ℝ → ℂ := fun ω ↦ star (ψhat ω) * G (c * ω)
  let N : ℕ := ⌈(R / c) * b⌉₊ + 2
  let S : Finset ℤ := Finset.Icc (-(N : ℤ)) N
  let F : ℝ → ℂ := fun ω ↦ ∑ m ∈ S, h_j (ω + (m : ℝ) * b⁻¹)
  obtain ⟨h_hj_mem, h_hj_int⟩ := wavelet_hj_memLp hc hM ψ hG_meas hG_mem hG_bd
  have hF_mem : MemLp F 2 (volume.restrict (Set.Ioc 0 b⁻¹)) :=
    memLp_finsetSum S fun m _ ↦ (h_hj_mem.comp_measurePreserving
      (measurePreserving_add_right volume ((m : ℝ) * b⁻¹))).restrict (Set.Ioc 0 b⁻¹)
  have hinner : ∀ k : ℤ,
      ⟪Lp.fourierTransformₗᵢ ℝ ℂ (waveletScaleLp c hc (Gabor.translateLp ((k : ℝ) * b) ψ)), g⟫_ℂ =
        (Real.sqrt c : ℂ) * (b⁻¹ : ℂ) * fourierCoeffOn (inv_pos.mpr hb) F (-k) := fun k ↦ by
    have hinner_eq : ⟪Lp.fourierTransformₗᵢ ℝ ℂ (waveletScaleLp c hc
          (Gabor.translateLp ((k : ℝ) * b) ψ)), g⟫_ℂ =
        ((Real.sqrt c)⁻¹ : ℂ) * ∫ γ : ℝ,
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (b : ℂ) * ((γ / c : ℝ) : ℂ)) *
            h_j (γ / c) ∂volume := by
      rw [L2.inner_def, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_fourierTransform_waveletScaleLp_translateLp hc ((k : ℝ) * b) ψ,
        hG_ae] with γ hft hGγ
      rw [hft, ← hGγ, RCLike.inner_apply, starRingEnd_apply]
      have hstar_sqrt : star (((Real.sqrt c)⁻¹ : ℂ)) = ((Real.sqrt c)⁻¹ : ℂ) := by
        rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
      have hstar_exp : star (Complex.exp (-2 * Real.pi * Complex.I * (((k : ℝ) * b : ℝ) : ℂ) *
          ((γ / c : ℝ) : ℂ))) =
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (b : ℂ) * ((γ / c : ℝ) : ℂ)) := by
        rw [Complex.star_def, ← Complex.exp_conj]
        congr 1; simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
        push_cast; ring
      simp only [star_mul', hstar_sqrt, hstar_exp, h_j, mul_div_cancel₀ _ hc.ne']; ring
    have hcov : ∫ γ : ℝ, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (b : ℂ) *
          ((γ / c : ℝ) : ℂ)) * h_j (γ / c) ∂volume =
        (c : ℂ) * ∫ ω : ℝ, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (b : ℂ) * (ω : ℂ)) *
          h_j ω ∂volume := by
      simpa only [abs_of_pos hc, Complex.real_smul] using Measure.integral_comp_div
        (fun ω : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (b : ℂ) * (ω : ℂ)) * h_j ω) c
    have hsqrt_c : ((Real.sqrt c)⁻¹ : ℂ) * (c : ℂ) = (Real.sqrt c : ℂ) := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_eq_div, Real.div_sqrt]
    have hsupp := (wavelet_compact_support_finset hc hb hG_supp).1
    have hcont_exp : Continuous fun ω : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (b : ℂ) * (ω : ℂ)) := by fun_prop
    have hint_exp : Integrable (fun ω : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (b : ℂ) * (ω : ℂ)) * h_j ω) volume :=
      h_hj_int.norm.mono' (hcont_exp.aestronglyMeasurable.mul h_hj_int.aestronglyMeasurable)
        (.of_forall fun ω ↦ by
          rw [norm_mul, show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (b : ℂ) * (ω : ℂ) =
            ((2 * Real.pi * (k : ℝ) * b * ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul])
    have hsplit := integral_iUnion (fun _ ↦ measurableSet_Ico) (pairwiseDisjoint_Ico_mul b hb)
      hint_exp.integrableOn
    rw [iUnion_Ico_mul b hb, Measure.restrict_univ] at hsplit
    have hfin_sum : ∑' m : ℤ, ∫ ω in Set.Ico ((m : ℝ) * b⁻¹) (((m : ℝ) + 1) * b⁻¹),
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (b : ℂ) * (ω : ℂ)) * h_j ω ∂volume =
        ∑ m ∈ S, ∫ ω in Set.Ico ((m : ℝ) * b⁻¹) (((m : ℝ) + 1) * b⁻¹),
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (b : ℂ) * (ω : ℂ)) * h_j ω ∂volume :=
      tsum_eq_sum fun m hm ↦ setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ by
        have hG0 : G (c * ω) = 0 := by
          by_contra hne; obtain ⟨m', hm', hω'⟩ := hsupp ω hne
          exact (Set.disjoint_left.mp (pairwiseDisjoint_Ico_mul b hb (by rintro rfl; exact hm hm')))
            hω hω'
        simp [h_j, hG0]
    have hshift_sum : ∑ m ∈ S, ∫ ω in Set.Ico ((m : ℝ) * b⁻¹) (((m : ℝ) + 1) * b⁻¹),
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (b : ℂ) * (ω : ℂ)) * h_j ω ∂volume =
        ∫ ω in Set.Ico (0 : ℝ) b⁻¹,
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (b : ℂ) * (ω : ℂ)) * F ω ∂volume := by
      have hshift : ∀ m : ℤ, ∫ ω in Set.Ico ((m : ℝ) * b⁻¹) (((m : ℝ) + 1) * b⁻¹),
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (b : ℂ) * (ω : ℂ)) * h_j ω ∂volume =
          ∫ ω in Set.Ico (0 : ℝ) b⁻¹,
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (b : ℂ) * (ω : ℂ)) *
              h_j (ω + (m : ℝ) * b⁻¹) ∂volume := fun m ↦ by
        rw [setIntegral_Ico_add_mul _ hb m]
        refine setIntegral_congr_fun measurableSet_Ico fun ω _ ↦ ?_
        rw [show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (b : ℂ) * ((ω + (m : ℝ) * b⁻¹ : ℝ) : ℂ) =
            2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (b : ℂ) * (ω : ℂ) +
              2 * (Real.pi : ℂ) * Complex.I * ((k * m : ℤ) : ℂ) by push_cast; field_simp [hb.ne'],
          Complex.exp_add, exp_two_pi_I_mul_int, mul_one]
      have hint_term : ∀ m ∈ S, IntegrableOn (fun ω : ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (b : ℂ) * (ω : ℂ)) *
            h_j (ω + (m : ℝ) * b⁻¹)) (Set.Ico (0 : ℝ) b⁻¹) volume := fun m _ ↦ by
        have h_int_m := h_hj_int.comp_add_right ((m : ℝ) * b⁻¹)
        refine (h_int_m.norm.mono' (hcont_exp.aestronglyMeasurable.mul
          h_int_m.aestronglyMeasurable) (.of_forall fun ω ↦ by
          rw [Pi.mul_apply, norm_mul,
            show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (b : ℂ) * (ω : ℂ) =
              ((2 * Real.pi * (k : ℝ) * b * ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul])).integrableOn
      simp_rw [hshift]; rw [← integral_finsetSum S hint_term]
      exact setIntegral_congr_fun measurableSet_Ico fun ω _ ↦ by simp only [F, Finset.mul_sum]
    have hfcoeff : (b⁻¹ : ℂ) * fourierCoeffOn (inv_pos.mpr hb) F (-k) =
        ∫ ω in Set.Ico (0 : ℝ) b⁻¹,
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (b : ℂ) * (ω : ℂ)) * F ω ∂volume := by
      rw [fourierCoeffOn_eq_integral, sub_zero, one_div, inv_inv, Complex.real_smul,
        ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hb.ne',
        Complex.ofReal_one, one_mul, intervalIntegral.integral_of_le (inv_pos.mpr hb).le,
        ← Measure.restrict_congr_set Ico_ae_eq_Ioc]
      refine setIntegral_congr_fun measurableSet_Ico fun ω _ ↦ ?_
      rw [neg_neg, fourier_coe_apply, smul_eq_mul]; congr 2; push_cast; field_simp [hb.ne']
    rw [hinner_eq, hcov, ← mul_assoc, hsqrt_c, hsplit, hfin_sum, hshift_sum, ← hfcoeff, mul_assoc]
  have hP := hasSum_sq_fourierCoeffOn (inv_pos.mpr hb) hF_mem
  rw [sub_zero, inv_inv, intervalIntegral.integral_of_le (inv_pos.mpr hb).le,
    ← Measure.restrict_congr_set Ico_ae_eq_Ioc, smul_eq_mul] at hP
  have hP_neg : HasSum (fun k : ℤ ↦ ‖fourierCoeffOn (inv_pos.mpr hb) F (-k)‖ ^ 2)
      (b * ∫ ω in Set.Ico (0 : ℝ) b⁻¹, ‖F ω‖ ^ 2 ∂volume) := (Equiv.neg ℤ).hasSum_iff.mpr hP
  have hmul := hP_neg.mul_left (c * (b⁻¹) ^ 2)
  rw [show c * (b⁻¹) ^ 2 * (b * ∫ ω in Set.Ico (0 : ℝ) b⁻¹, ‖F ω‖ ^ 2 ∂volume) =
      (c / b) * ∫ ω in Set.Ico (0 : ℝ) b⁻¹, ‖F ω‖ ^ 2 ∂volume by field_simp [hb.ne']] at hmul
  refine hmul.congr_fun fun k ↦ ?_
  rw [hinner k, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg c),
    norm_inv, Complex.norm_real, Real.norm_of_nonneg hb.le, mul_pow, mul_pow,
    Real.sq_sqrt hc.le, mul_assoc]

/-- Diagonal-plus-off-diagonal expansion of the periodized integral on `[0, b⁻¹)`. -/
theorem wavelet_periodized_integral_decomp {c b R M : ℝ} (hc : 0 < c) (hb : 0 < b)
    (hM : 0 < M) (ψ : Lp ℂ 2 (volume : Measure ℝ)) {G : ℝ → ℂ}
    (hG_meas : Measurable G) (hG_mem : MemLp G 2 volume)
    (hG_supp : ∀ γ : ℝ, R < |γ| → G γ = 0) (hG_bd : ∀ γ : ℝ, ‖G γ‖ ≤ M) :
    let ψhat : ℝ → ℂ := (Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ)
    let h_j : ℝ → ℂ := fun ω ↦ star (ψhat ω) * G (c * ω)
    let N : ℕ := ⌈(R / c) * b⌉₊ + 2
    let S : Finset ℤ := Finset.Icc (-(N : ℤ)) N
    let F : ℝ → ℂ := fun ω ↦ ∑ m ∈ S, h_j (ω + (m : ℝ) * b⁻¹)
    let K : Finset ℤ := (Finset.Icc (-(2 * (N : ℤ))) (2 * (N : ℤ))).erase 0
    (c / b) * ∫ ω in Set.Ico (0 : ℝ) b⁻¹, ‖F ω‖ ^ 2 ∂volume =
      (b⁻¹ * ∫ γ : ℝ, ‖ψhat (γ / c)‖ ^ 2 * ‖G γ‖ ^ 2 ∂volume) +
      (c / b) * ∑ k ∈ K, ∫ ω : ℝ, RCLike.re (h_j ω * star (h_j (ω + (k : ℝ) / b))) ∂volume := by
  intro ψhat h_j N S F K
  obtain ⟨h_hj_mem, _⟩ := wavelet_hj_memLp hc hM ψ hG_meas hG_mem hG_bd
  have h_prod_int : ∀ m m' : ℤ, IntegrableOn (fun ω : ℝ ↦
      RCLike.re (h_j (ω + (m : ℝ) * b⁻¹) * star (h_j (ω + (m' : ℝ) * b⁻¹))))
      (Set.Ico (0 : ℝ) b⁻¹) volume := fun m m' ↦ by
    have h1 := h_hj_mem.comp_measurePreserving (measurePreserving_add_right volume ((m : ℝ) * b⁻¹))
    have h2₀ := h_hj_mem.comp_measurePreserving
      (measurePreserving_add_right volume ((m' : ℝ) * b⁻¹))
    exact (h1.integrable_mul (h2₀.norm.mono'
      (continuous_star.comp_aestronglyMeasurable h2₀.aestronglyMeasurable)
      (.of_forall fun _ ↦ by simp))).re.integrableOn
  have hnorm_sq_expand : ∀ ω : ℝ, ‖F ω‖ ^ 2 =
      ∑ m ∈ S, ‖h_j (ω + (m : ℝ) * b⁻¹)‖ ^ 2 +
      ∑ m ∈ S, ∑ m' ∈ S.erase m,
        RCLike.re (h_j (ω + (m : ℝ) * b⁻¹) * star (h_j (ω + (m' : ℝ) * b⁻¹))) := fun ω ↦ by
    have hre : ‖F ω‖ ^ 2 = RCLike.re (F ω * star (F ω)) := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.inner_apply, starRingEnd_apply, mul_comm]
    rw [hre]; simp only [F, Finset.sum_mul, map_sum]
    have hmul_sum : ∀ m ∈ S, RCLike.re (h_j (ω + (m : ℝ) * b⁻¹) *
          star (∑ m' ∈ S, h_j (ω + (m' : ℝ) * b⁻¹))) =
        ‖h_j (ω + (m : ℝ) * b⁻¹)‖ ^ 2 + ∑ m' ∈ S.erase m,
          RCLike.re (h_j (ω + (m : ℝ) * b⁻¹) * star (h_j (ω + (m' : ℝ) * b⁻¹))) := fun m hm ↦ by
      rw [star_sum, Finset.mul_sum, map_sum, ← Finset.add_sum_erase S _ hm]; congr 1
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.inner_apply, starRingEnd_apply, mul_comm]
    rw [Finset.sum_congr rfl hmul_sum, Finset.sum_add_distrib]
  have hF_int : ∫ ω in Set.Ico (0 : ℝ) b⁻¹, ‖F ω‖ ^ 2 ∂volume =
      (∑ m ∈ S, ∫ ω in Set.Ico (0 : ℝ) b⁻¹, ‖h_j (ω + (m : ℝ) * b⁻¹)‖ ^ 2 ∂volume) +
      (∑ m ∈ S, ∑ m' ∈ S.erase m, ∫ ω in Set.Ico (0 : ℝ) b⁻¹,
        RCLike.re (h_j (ω + (m : ℝ) * b⁻¹) * star (h_j (ω + (m' : ℝ) * b⁻¹))) ∂volume) := by
    have hdiag_i : ∀ m : ℤ, IntegrableOn (fun ω : ℝ ↦ ‖h_j (ω + (m : ℝ) * b⁻¹)‖ ^ 2)
        (Set.Ico (0 : ℝ) b⁻¹) volume := fun m ↦
      (h_hj_mem.comp_measurePreserving
        (measurePreserving_add_right volume ((m : ℝ) * b⁻¹))).norm.integrable_sq.integrableOn
    have h2 : ∫ ω in Set.Ico (0 : ℝ) b⁻¹, ∑ m ∈ S, ∑ m' ∈ S.erase m,
          RCLike.re (h_j (ω + (m : ℝ) * b⁻¹) * star (h_j (ω + (m' : ℝ) * b⁻¹))) ∂volume =
        ∑ m ∈ S, ∑ m' ∈ S.erase m, ∫ ω in Set.Ico (0 : ℝ) b⁻¹,
          RCLike.re (h_j (ω + (m : ℝ) * b⁻¹) * star (h_j (ω + (m' : ℝ) * b⁻¹))) ∂volume := by
      rw [integral_finsetSum S fun m _ ↦
        integrable_finsetSum (S.erase m) fun m' _ ↦ h_prod_int m m']
      exact Finset.sum_congr rfl fun m _ ↦ integral_finsetSum (S.erase m) fun m' _ ↦ h_prod_int m m'
    rw [setIntegral_congr_fun measurableSet_Ico (fun ω _ ↦ hnorm_sq_expand ω),
      integral_add (integrable_finsetSum S fun m _ ↦ hdiag_i m)
        (integrable_finsetSum S fun m _ ↦
          integrable_finsetSum (S.erase m) fun m' _ ↦ h_prod_int m m'),
      integral_finsetSum S (fun m _ ↦ hdiag_i m), h2]
  have hsupp := wavelet_compact_support_finset hc hb hG_supp
  have hdiag : (c / b) * (∑ m ∈ S, ∫ ω in Set.Ico (0 : ℝ) b⁻¹,
        ‖h_j (ω + (m : ℝ) * b⁻¹)‖ ^ 2 ∂volume) =
      b⁻¹ * ∫ γ : ℝ, ‖ψhat (γ / c)‖ ^ 2 * ‖G γ‖ ^ 2 ∂volume := by
    have h_each : ∀ m : ℤ, ∫ ω in Set.Ico (0 : ℝ) b⁻¹, ‖h_j (ω + (m : ℝ) * b⁻¹)‖ ^ 2 ∂volume =
        ∫ ω in Set.Ico ((m : ℝ) * b⁻¹) (((m : ℝ) + 1) * b⁻¹), ‖h_j ω‖ ^ 2 ∂volume :=
      fun m ↦ (setIntegral_Ico_add_mul (fun ω ↦ ‖h_j ω‖ ^ 2) hb m).symm
    have hsplit_all := integral_iUnion (fun _ ↦ measurableSet_Ico) (pairwiseDisjoint_Ico_mul b hb)
      h_hj_mem.norm.integrable_sq.integrableOn
    rw [iUnion_Ico_mul b hb, Measure.restrict_univ] at hsplit_all
    have htsum_eq : ∑' m : ℤ, ∫ ω in Set.Ico ((m : ℝ) * b⁻¹) (((m : ℝ) + 1) * b⁻¹),
          ‖h_j ω‖ ^ 2 ∂volume =
        ∑ m ∈ S, ∫ ω in Set.Ico ((m : ℝ) * b⁻¹) (((m : ℝ) + 1) * b⁻¹), ‖h_j ω‖ ^ 2 ∂volume :=
      tsum_eq_sum fun m hm ↦ setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ by
        have hG0 : G (c * ω) = 0 := by
          by_contra hne; obtain ⟨m', hm', hω'⟩ := hsupp.1 ω hne
          exact (Set.disjoint_left.mp (pairwiseDisjoint_Ico_mul b hb (by rintro rfl; exact hm hm')))
            hω hω'
        simp only [h_j, hG0, mul_zero, norm_zero, zero_pow two_ne_zero]
    simp_rw [h_each, ← htsum_eq]
    rw [← hsplit_all]
    have h_hj_norm : ∀ ω : ℝ, ‖h_j (ω / c)‖ ^ 2 = ‖ψhat (ω / c)‖ ^ 2 * ‖G ω‖ ^ 2 := fun ω ↦ by
      simp only [h_j, norm_mul, norm_star, mul_pow, mul_div_cancel₀ _ hc.ne']
    have h2 := Measure.integral_comp_div (fun ω : ℝ ↦ ‖h_j ω‖ ^ 2) c
    simp only [abs_of_pos hc, smul_eq_mul, h_hj_norm] at h2
    rw [h2, div_eq_mul_inv, mul_comm c b⁻¹, mul_assoc]
  have hoff : ∑ m ∈ S, ∑ m' ∈ S.erase m, ∫ ω in Set.Ico (0 : ℝ) b⁻¹,
        RCLike.re (h_j (ω + (m : ℝ) * b⁻¹) * star (h_j (ω + (m' : ℝ) * b⁻¹))) ∂volume =
      ∑ k ∈ K, ∫ ω : ℝ, RCLike.re (h_j ω * star (h_j (ω + (k : ℝ) / b))) ∂volume := by
    let I : ℤ → ℤ → ℝ := fun m m' ↦ ∫ ω in Set.Ico (0 : ℝ) b⁻¹,
      RCLike.re (h_j (ω + (m : ℝ) * b⁻¹) * star (h_j (ω + (m' : ℝ) * b⁻¹))) ∂volume
    have hreidx : ∀ m ∈ S, ∑ m' ∈ S.erase m, I m m' = ∑ k ∈ K, I m (m + k) := fun m hm ↦ by
      have hsub : S.erase m ⊆ K.image (fun k ↦ m + k) := fun m' hm' ↦ by
        obtain ⟨hne, hm'S⟩ := Finset.mem_erase.mp hm'
        have hm1 := Finset.mem_Icc.mp hm; have hm2 := Finset.mem_Icc.mp hm'S
        exact Finset.mem_image.mpr ⟨m' - m, Finset.mem_erase.mpr
          ⟨sub_ne_zero.mpr hne, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, add_sub_cancel m m'⟩
      rw [Finset.sum_subset hsub fun m' hm'_img hm'_not ↦ ?_]
      · exact Finset.sum_image fun _ _ _ _ h ↦ add_left_cancel h
      · obtain ⟨k, hkK, rfl⟩ := Finset.mem_image.mp hm'_img
        have hk0 : k ≠ 0 := (Finset.mem_erase.mp hkK).1
        have hmk_not : m + k ∉ S := fun h ↦ hm'_not (Finset.mem_erase.mpr ⟨by omega, h⟩)
        exact setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ by
          simp only [h_j, hsupp.2 ω ⟨hω.1, hω.2.le⟩ (m + k) hmk_not, mul_zero, star_zero,
            map_zero]
    rw [Finset.sum_congr rfl fun m hm ↦ hreidx m hm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h_each : ∀ m : ℤ, I m (m + k) =
        ∫ ω in Set.Ico ((m : ℝ) * b⁻¹) (((m : ℝ) + 1) * b⁻¹),
          RCLike.re (h_j ω * star (h_j (ω + (k : ℝ) / b))) ∂volume := fun m ↦ by
      dsimp only [I]
      rw [setIntegral_Ico_add_mul (fun ω ↦ RCLike.re (h_j ω * star (h_j (ω + (k : ℝ) / b)))) hb m]
      refine setIntegral_congr_fun measurableSet_Ico fun ω _ ↦ ?_
      rw [show ω + (m : ℝ) * b⁻¹ + (k : ℝ) / b = ω + ((m + k : ℤ) : ℝ) * b⁻¹ by push_cast; ring]
    have hint_k : Integrable
        (fun ω : ℝ ↦ RCLike.re (h_j ω * star (h_j (ω + (k : ℝ) / b)))) volume :=
      (h_hj_mem.integrable_mul ((h_hj_mem.comp_measurePreserving
        (measurePreserving_add_right volume ((k : ℝ) / b))).norm.mono'
        (continuous_star.comp_aestronglyMeasurable
          (h_hj_mem.comp_measurePreserving
            (measurePreserving_add_right volume ((k : ℝ) / b))).aestronglyMeasurable)
        (.of_forall fun _ ↦ by simp))).re
    have hsplit_k := integral_iUnion (fun _ ↦ measurableSet_Ico) (pairwiseDisjoint_Ico_mul b hb)
      hint_k.integrableOn
    rw [iUnion_Ico_mul b hb, Measure.restrict_univ] at hsplit_k
    have htsum_k : ∑' m : ℤ, ∫ ω in Set.Ico ((m : ℝ) * b⁻¹) (((m : ℝ) + 1) * b⁻¹),
          RCLike.re (h_j ω * star (h_j (ω + (k : ℝ) / b))) ∂volume =
        ∑ m ∈ S, ∫ ω in Set.Ico ((m : ℝ) * b⁻¹) (((m : ℝ) + 1) * b⁻¹),
          RCLike.re (h_j ω * star (h_j (ω + (k : ℝ) / b))) ∂volume :=
      tsum_eq_sum fun m hm ↦ setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ by
        have hG0 : G (c * ω) = 0 := by
          by_contra hne; obtain ⟨m', hm', hω'⟩ := hsupp.1 ω hne
          exact (Set.disjoint_left.mp (pairwiseDisjoint_Ico_mul b hb (by rintro rfl; exact hm hm')))
            hω hω'
        simp only [h_j, hG0, mul_zero, zero_mul, map_zero]
    simp_rw [h_each, ← htsum_k, ← hsplit_k]
  rw [hF_int, mul_add, hdiag, hoff]

end
end

end Papers.arxiv_2509_07503
