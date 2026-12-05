module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Probst, Cornelia Schneider,
   "Improved universal approximation with neural networks studied via affine-invariant subspaces
   of $L_2(\mathbb{R}^n)$", arXiv:2504.02445 (v1), https://arxiv.org/abs/2504.02445v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.L2Multiplier
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Function.Lp.Precomposition

/-!
# Wiener's $L^2$ Translation-Invariant Subspace Theorem and Fourier Linear Covariance

This module formalizes under standard Lean axioms the harmonic-analysis ingredients on
$L_2(\mathbb{R}^n)$ used in the classification of closed affine-invariant subspaces of
$L_2(\mathbb{R}^n)$ by Probst and Schneider (`arXiv:2504.02445v1`):

1. **Real and complex $L_2(\mathbb{R}^n)$ and the Plancherel transform**: isometric embedding
   `toComplexL2` of real $L_2(\mathbb{R}^n)$ into complex $L_2(\mathbb{R}^n)$ together with real
   and imaginary projections `reL2` and `imL2`, and the Plancherel Fourier transform
   `fourierL2Real` on real $L_2(\mathbb{R}^n)$ agreeing on
   $L_1(\mathbb{R}^n) \cap L_2(\mathbb{R}^n)$ with the Bochner Fourier integral.
2. **Translation operators and translation-invariant subspaces**: isometric shift equivalences
   `translateL2` and `translateL2Complex` sending $f$ to $x \mapsto f(x - \theta)$, the predicates
   `IsTranslationInvariant` and `IsTranslationInvariantComplex`, and the $L_2$ Fourier modulation
   identity for translations.
3. **Spectral zero-set subspaces and Wiener's $L_2$ translation-invariant subspace theorem**:
   the closed translation-invariant subspaces `zeroFourierSubspace E` and
   `zeroFourierSubspaceComplex E` of functions whose Plancherel Fourier transform vanishes almost
   everywhere on $E$, and the full proof under standard Lean axioms that every closed
   translation-invariant subspace of $L_2(\mathbb{R}^n)$ has the form $\mathcal{U}(E)$ for a
   measurable subset $E \subseteq \mathbb{R}^n$.
4. **Zero-free spectral sets and linear change-of-variables**: the convention `HasNoZerosIn` for an
   $L_2$ equivalence class having no zeros on $E$, the disjointness-up-to-null-sets lemma on
   $M \cap E$ for $f \in \mathcal{U}(E)$ whose Fourier transform has no zeros in $M$, bounded
   linear precomposition equivalences `compCLEReal` and `compCLEComplex`, and the $L_2$ Fourier
   covariance formula under invertible linear maps.

## Main declarations

* `Papers.arxiv_2504_02445.toComplexL2`, `Papers.arxiv_2504_02445.reL2`,
  `Papers.arxiv_2504_02445.imL2`: continuous $\mathbb{R}$-linear complexification and
  real/imaginary-part maps between real and complex $L_2(\mathbb{R}^n)$.
* `Papers.arxiv_2504_02445.fourierL2Real`: Plancherel Fourier transform on real
  $L_2(\mathbb{R}^n)$, with `norm_fourierL2Real` and `coeFn_fourierL2Real_toLp`.
* `Papers.arxiv_2504_02445.translateL2`, `Papers.arxiv_2504_02445.translateL2Complex`:
  linear isometric translation equivalences $f \mapsto f(\cdot - \theta)$ on real and complex
  $L_2(\mathbb{R}^n)$, with `coeFn_fourier_translateL2Complex`.
* `Papers.arxiv_2504_02445.IsTranslationInvariant`,
  `Papers.arxiv_2504_02445.IsTranslationInvariantComplex`: translation invariance of submodules
  of real and complex $L_2(\mathbb{R}^n)$.
* `Papers.arxiv_2504_02445.zeroFourierSubspace`,
  `Papers.arxiv_2504_02445.zeroFourierSubspaceComplex`: spectral zero-set subspaces
  $\mathcal{U}(E) = \{f \in L_2(\mathbb{R}^n) : \widehat{f}|_E = 0\}$.
* `Papers.arxiv_2504_02445.exists_measurableSet_eq_zeroFourierSubspace`,
  `Papers.arxiv_2504_02445.exists_measurableSet_eq_zeroFourierSubspaceComplex`: every closed
  translation-invariant subspace of real or complex $L_2(\mathbb{R}^n)$ equals $\mathcal{U}(E)$
  for some measurable set $E \subseteq \mathbb{R}^n$.
* `Papers.arxiv_2504_02445.HasNoZerosIn`: representative-independent predicate stating that an
  $L_2(\mathbb{R}^n)$ class has almost-everywhere nonzero values on $E$.
* `Papers.arxiv_2504_02445.volume_inter_eq_zero_of_mem_zeroFourierSubspace`: if
  $f \in \mathcal{U}(E)$ and $\widehat{f}$ has no zeros in $M$, then $\mathcal{L}^n(M \cap E) = 0$.
* `Papers.arxiv_2504_02445.compCLEReal`, `Papers.arxiv_2504_02445.compCLEComplex`: continuous
  linear precomposition equivalences $f \mapsto f \circ A$ on $L_2(\mathbb{R}^n)$.
* `Papers.arxiv_2504_02445.coeFn_fourierL2Real_compCLEReal`,
  `Papers.arxiv_2504_02445.hasNoZerosIn_fourierL2Real_compCLEReal`: $L_2$ Fourier linear
  change-of-variables formula and transport of zero-free spectral sets along $A^\top$.

## Source correspondence

* Section 2, `\label{thm:wtt}` and translation-invariance definition (lines 179–190 of
  `main.tex`): `IsTranslationInvariant`, `zeroFourierSubspace`,
  `exists_measurableSet_eq_zeroFourierSubspace`, and
  `exists_measurableSet_eq_zeroFourierSubspaceComplex`.
* Section 2, convention "has no zeros in $E$" (lines 327–330 of `main.tex`): `HasNoZerosIn`,
  `hasNoZerosIn_def`, `hasNoZerosIn_iff_forall_rep`, and `hasNoZerosIn_iff_ae`.
* Section 2, `\label{lemma:crisp}` (lines 331–336 of `main.tex`):
  `volume_inter_eq_zero_of_mem_zeroFourierSubspace` and
  `volume_inter_eq_zero_of_mem_zeroFourierSubspaceComplex`.
* Section 2, Fourier Plancherel nonvanishing, linear change-of-variables equation (lines 340–346),
  and null-set triviality $\mathcal{U}(E) = L_2(\mathbb{R}^n)$ when $\mathcal{L}^n(E) = 0$
  (lines 354–357 of `main.tex`): `exists_measurableSet_pos_hasNoZerosIn_fourierL2Real`,
  `compCLEReal`, `coeFn_fourierL2Real_compCLEReal`, `hasNoZerosIn_fourierL2Real_compCLEReal`, and
  `zeroFourierSubspace_eq_top_of_volume_eq_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_2504_02445

/-! ### 1. Real and Complex $L_2(\mathbb{R}^n)$ and the Plancherel Transform -/

/-- Continuous $\mathbb{R}$-linear isometric embedding of real $L_2(\mathbb{R}^n)$ into complex
$L_2(\mathbb{R}^n)$ induced pointwise by `Complex.ofReal`. -/
def toComplexL2 {n : ℕ} :
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℝ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  Complex.ofRealCLM.compLpL 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))

/-- Continuous $\mathbb{R}$-linear projection taking the pointwise real part of an element of
complex $L_2(\mathbb{R}^n)$. -/
def reL2 {n : ℕ} :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℝ]
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  Complex.reCLM.compLpL 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))

/-- Continuous $\mathbb{R}$-linear projection taking the pointwise imaginary part of an element of
complex $L_2(\mathbb{R}^n)$. -/
def imL2 {n : ℕ} :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℝ]
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  Complex.imCLM.compLpL 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))

/-- Unfolding identity for `toComplexL2`. -/
theorem toComplexL2_def {n : ℕ} :
    toComplexL2 (n := n) =
      Complex.ofRealCLM.compLpL 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := by rfl

/-- Unfolding identity for `reL2`. -/
theorem reL2_def {n : ℕ} :
    reL2 (n := n) =
      Complex.reCLM.compLpL 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := by rfl

/-- Unfolding identity for `imL2`. -/
theorem imL2_def {n : ℕ} :
    imL2 (n := n) =
      Complex.imCLM.compLpL 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := by rfl

/-- Pointwise almost-everywhere coercion formula for `toComplexL2`. -/
theorem coeFn_toComplexL2 {n : ℕ} (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ⇑(toComplexL2 f) =ᵐ[volume] fun x ↦ (f x : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL f

/-- Pointwise almost-everywhere coercion formula for `reL2`. -/
theorem coeFn_reL2 {n : ℕ} (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ⇑(reL2 g) =ᵐ[volume] fun x ↦ (g x).re :=
  Complex.reCLM.coeFn_compLpL g

/-- Pointwise almost-everywhere coercion formula for `imL2`. -/
theorem coeFn_imL2 {n : ℕ} (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ⇑(imL2 g) =ᵐ[volume] fun x ↦ (g x).im :=
  Complex.imCLM.coeFn_compLpL g

/-- Taking the real part of `toComplexL2 f` recovers `f`. -/
@[simp, grind =]
theorem reL2_toComplexL2 {n : ℕ} (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    reL2 (toComplexL2 f) = f := by
  apply Lp.ext
  filter_upwards [coeFn_reL2 (toComplexL2 f), coeFn_toComplexL2 f] with x hre hc
  simp [hre, hc]

/-- Taking the imaginary part of `toComplexL2 f` yields `0`. -/
@[simp, grind =]
theorem imL2_toComplexL2 {n : ℕ} (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    imL2 (toComplexL2 f) = 0 := by
  apply Lp.ext
  filter_upwards [coeFn_imL2 (toComplexL2 f), coeFn_toComplexL2 f] with x him hc
  simp [him, hc]

/-- Every element of complex $L_2(\mathbb{R}^n)$ decomposes into its real and imaginary parts via
`toComplexL2`. -/
theorem toComplexL2_reL2_add_I_smul_toComplexL2_imL2 {n : ℕ}
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    toComplexL2 (reL2 g) + Complex.I • toComplexL2 (imL2 g) = g := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (toComplexL2 (reL2 g)) (Complex.I • toComplexL2 (imL2 g)),
    Lp.coeFn_smul Complex.I (toComplexL2 (imL2 g)), coeFn_toComplexL2 (reL2 g),
    coeFn_toComplexL2 (imL2 g), coeFn_reL2 g, coeFn_imL2 g] with x hadd hsmul hc₁ hc₂ hre him
  rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hc₁, hc₂, hre, him, smul_eq_mul, mul_comm]
  exact Complex.re_add_im (g x)

/-- Real part of a complex scalar multiple in $L_2(\mathbb{R}^n)$. -/
theorem reL2_smul {n : ℕ} (c : ℂ) (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    reL2 (c • g) = c.re • reL2 g - c.im • imL2 g := by
  apply Lp.ext
  filter_upwards [coeFn_reL2 (c • g), Lp.coeFn_smul c g,
    Lp.coeFn_sub (c.re • reL2 g) (c.im • imL2 g), Lp.coeFn_smul c.re (reL2 g),
    Lp.coeFn_smul c.im (imL2 g), coeFn_reL2 g, coeFn_imL2 g]
    with x hre hcg hsub hsm₁ hsm₂ hreg himg
  simp only [hre, hcg, hsub, hsm₁, hsm₂, hreg, himg, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Complex.mul_re]

/-- Imaginary part of a complex scalar multiple in $L_2(\mathbb{R}^n)$. -/
theorem imL2_smul {n : ℕ} (c : ℂ) (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    imL2 (c • g) = c.im • reL2 g + c.re • imL2 g := by
  apply Lp.ext
  filter_upwards [coeFn_imL2 (c • g), Lp.coeFn_smul c g,
    Lp.coeFn_add (c.im • reL2 g) (c.re • imL2 g), Lp.coeFn_smul c.im (reL2 g),
    Lp.coeFn_smul c.re (imL2 g), coeFn_reL2 g, coeFn_imL2 g]
    with x him hcg hadd hsm₁ hsm₂ hreg himg
  simp only [him, hcg, hadd, hsm₁, hsm₂, hreg, himg, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Complex.mul_im]
  ring

/-- The embedding `toComplexL2` preserves the $L_2$ norm. -/
@[simp, grind =]
theorem norm_toComplexL2 {n : ℕ} (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖toComplexL2 f‖ = ‖f‖ := by
  have hle₁ : ‖Complex.ofRealCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  have hle₂ : ‖Complex.reCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa using Complex.abs_re_le_norm z
  refine le_antisymm ?_ ?_
  · exact (Complex.ofRealCLM.norm_compLp_le f).trans
      ((mul_le_mul_of_nonneg_right hle₁ (norm_nonneg f)).trans_eq (one_mul _))
  · nth_rw 1 [← reL2_toComplexL2 f]
    exact (Complex.reCLM.norm_compLp_le (toComplexL2 f)).trans
      ((mul_le_mul_of_nonneg_right hle₂ (norm_nonneg _)).trans_eq (one_mul _))

/-- The embedding `toComplexL2` is injective. -/
theorem toComplexL2_injective {n : ℕ} : Function.Injective (toComplexL2 (n := n)) :=
  Function.LeftInverse.injective reL2_toComplexL2

/-- Characterization of vanishing of `toComplexL2 f`. -/
@[simp, grind =]
theorem toComplexL2_eq_zero_iff {n : ℕ}
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))} :
    toComplexL2 f = 0 ↔ f = 0 :=
  ⟨fun h ↦ toComplexL2_injective (h.trans (map_zero toComplexL2).symm),
    fun h ↦ h ▸ map_zero toComplexL2⟩

/-- The Plancherel Fourier transform on real $L_2(\mathbb{R}^n)$, taking values in complex
$L_2(\mathbb{R}^n)$ via complexification followed by the unitary $L_2$ Fourier transform. -/
def fourierL2Real {n : ℕ} (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  𝓕 (toComplexL2 f)

/-- Unfolding identity for `fourierL2Real`. -/
theorem fourierL2Real_def {n : ℕ} (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    fourierL2Real f = 𝓕 (toComplexL2 f) := by rfl

/-- The Plancherel Fourier transform of `0` in real $L_2(\mathbb{R}^n)$ is `0`. -/
@[simp, grind =]
theorem fourierL2Real_zero {n : ℕ} :
    fourierL2Real (0 : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) = 0 := by
  simp [fourierL2Real_def]

/-- Additivity of `fourierL2Real`. -/
@[simp, grind =]
theorem fourierL2Real_add {n : ℕ}
    (f g : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    fourierL2Real (f + g) = fourierL2Real f + fourierL2Real g := by
  rw [fourierL2Real_def, map_add, FourierTransform.fourier_add]; rfl

/-- Negation invariance of `fourierL2Real`. -/
@[simp, grind =]
theorem fourierL2Real_neg {n : ℕ} (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    fourierL2Real (-f) = -fourierL2Real f := by
  have hneg : (-toComplexL2 f : Lp ℂ 2 _) = (-1 : ℂ) • toComplexL2 f := (neg_one_smul ℂ _).symm
  rw [fourierL2Real_def, map_neg, hneg, FourierTransform.fourier_smul, neg_one_smul]; rfl

/-- Compatibility of `fourierL2Real` with subtraction. -/
@[simp, grind =]
theorem fourierL2Real_sub {n : ℕ}
    (f g : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    fourierL2Real (f - g) = fourierL2Real f - fourierL2Real g := by
  rw [sub_eq_add_neg, fourierL2Real_add, fourierL2Real_neg, sub_eq_add_neg]

/-- Real-scalar homogeneity of `fourierL2Real`. -/
@[simp, grind =]
theorem fourierL2Real_smul {n : ℕ} (c : ℝ)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    fourierL2Real (c • f) = c • fourierL2Real f := by
  rw [fourierL2Real_def, map_smul]
  exact ((Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ).toLinearEquiv
    |>.toLinearMap.restrictScalars ℝ).map_smul c (toComplexL2 f)

/-- Plancherel's theorem on real $L_2(\mathbb{R}^n)$: `fourierL2Real` preserves the $L_2$ norm. -/
@[simp, grind =]
theorem norm_fourierL2Real {n : ℕ} (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖fourierL2Real f‖ = ‖f‖ := by
  rw [fourierL2Real_def, Lp.norm_fourier_eq, norm_toComplexL2]

/-- Injectivity of `fourierL2Real` on real $L_2(\mathbb{R}^n)$. -/
theorem fourierL2Real_injective {n : ℕ} : Function.Injective (fourierL2Real (n := n)) :=
  (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ).injective.comp toComplexL2_injective

/-- A real $L_2(\mathbb{R}^n)$ function has zero Plancherel Fourier transform if and only if it is
zero. -/
@[simp, grind =]
theorem fourierL2Real_eq_zero_iff {n : ℕ}
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))} :
    fourierL2Real f = 0 ↔ f = 0 :=
  ⟨fun h ↦ fourierL2Real_injective (h.trans fourierL2Real_zero.symm),
    fun h ↦ h ▸ fourierL2Real_zero⟩

/-- On $L_1(\mathbb{R}^n) \cap L_2(\mathbb{R}^n)$, `fourierL2Real` agrees almost everywhere with
the classical Bochner Fourier integral of `Complex.ofReal ∘ φ`. -/
theorem coeFn_fourierL2Real_toLp {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ₁ : Integrable φ volume) (hφ₂ : MemLp φ 2 volume) :
    ⇑(fourierL2Real (hφ₂.toLp φ)) =ᵐ[volume] 𝓕 (Complex.ofReal ∘ φ) := by
  have hφ₁c : Integrable (Complex.ofReal ∘ φ) volume := Complex.ofRealCLM.integrable_comp hφ₁
  have hφ₂c : MemLp (Complex.ofReal ∘ φ) 2 volume := hφ₂.ofReal
  have heq : toComplexL2 (hφ₂.toLp φ) = hφ₂c.toLp (Complex.ofReal ∘ φ) := by
    apply Lp.ext
    filter_upwards [coeFn_toComplexL2 (hφ₂.toLp φ), hφ₂.coeFn_toLp, hφ₂c.coeFn_toLp]
      with x hc h₁ h₂
    simp [hc, h₁, h₂]
  rw [fourierL2Real_def, heq]
  exact hφ₁c.coeFn_fourier_toLp hφ₂c

/-! ### 2. Translation Operators and Translation-Invariant Subspaces -/

private lemma measurePreserving_sub_right_volume {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    MeasurePreserving (fun x ↦ x - θ) (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  simpa only [sub_eq_add_neg] using
    measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin n))) (-θ)

/-- Isometric translation operator on real $L_2(\mathbb{R}^n)$ sending $f$ almost everywhere to
$x \mapsto f(x - \theta)$. -/
def translateL2 {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ (measurePreserving_sub_right_volume θ)
    (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin n))) θ)
    (EventuallyEq.of_eq (funext fun x ↦ add_sub_cancel_right x θ))

/-- Isometric translation operator on complex $L_2(\mathbb{R}^n)$ sending $f$ almost everywhere to
$x \mapsto f(x - \theta)$. -/
def translateL2Complex {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_sub_right_volume θ)
    (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin n))) θ)
    (EventuallyEq.of_eq (funext fun x ↦ add_sub_cancel_right x θ))

/-- Pointwise almost-everywhere formula for `translateL2`: it acts as $x \mapsto f(x - \theta)$. -/
theorem coeFn_translateL2 {n : ℕ} (θ : EuclideanSpace ℝ (Fin n))
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ⇑(translateL2 θ f) =ᵐ[volume] fun x ↦ f (x - θ) := by
  rw [translateL2]; exact Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ _ _ _ f

/-- Pointwise almost-everywhere formula for `translateL2Complex`: it acts as
$x \mapsto f(x - \theta)$. -/
theorem coeFn_translateL2Complex {n : ℕ} (θ : EuclideanSpace ℝ (Fin n))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ⇑(translateL2Complex θ f) =ᵐ[volume] fun x ↦ f (x - θ) := by
  rw [translateL2Complex]; exact Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ _ _ _ f

/-- Translation by `0` on real $L_2(\mathbb{R}^n)$ is the identity. -/
@[simp, grind =]
theorem translateL2_zero {n : ℕ} (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    translateL2 0 f = f := by
  apply Lp.ext
  filter_upwards [coeFn_translateL2 0 f] with x hx
  simpa only [sub_zero] using hx

/-- Translation by `0` on complex $L_2(\mathbb{R}^n)$ is the identity. -/
@[simp, grind =]
theorem translateL2Complex_zero {n : ℕ}
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    translateL2Complex 0 f = f := by
  apply Lp.ext
  filter_upwards [coeFn_translateL2Complex 0 f] with x hx
  simpa only [sub_zero] using hx

/-- Group action law for `translateL2`: translating by $\theta_1 + \theta_2$ equals translating by
$\theta_2$ and then by $\theta_1$. -/
theorem translateL2_add {n : ℕ} (θ₁ θ₂ : EuclideanSpace ℝ (Fin n))
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    translateL2 (θ₁ + θ₂) f = translateL2 θ₁ (translateL2 θ₂ f) := by
  apply Lp.ext
  filter_upwards [coeFn_translateL2 (θ₁ + θ₂) f, coeFn_translateL2 θ₁ (translateL2 θ₂ f),
    (measurePreserving_sub_right_volume θ₁).quasiMeasurePreserving.ae_eq_comp
      (coeFn_translateL2 θ₂ f)] with x h₁₂ h₁ h₂
  simp only [Function.comp_apply] at h₂
  rw [h₁₂, h₁, h₂, sub_sub]

/-- Group action law for `translateL2Complex`: translating by $\theta_1 + \theta_2$ equals
translating by $\theta_2$ and then by $\theta_1$. -/
theorem translateL2Complex_add {n : ℕ} (θ₁ θ₂ : EuclideanSpace ℝ (Fin n))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    translateL2Complex (θ₁ + θ₂) f = translateL2Complex θ₁ (translateL2Complex θ₂ f) := by
  apply Lp.ext
  filter_upwards [coeFn_translateL2Complex (θ₁ + θ₂) f,
    coeFn_translateL2Complex θ₁ (translateL2Complex θ₂ f),
    (measurePreserving_sub_right_volume θ₁).quasiMeasurePreserving.ae_eq_comp
      (coeFn_translateL2Complex θ₂ f)] with x h₁₂ h₁ h₂
  simp only [Function.comp_apply] at h₂
  rw [h₁₂, h₁, h₂, sub_sub]

/-- Inverse of `translateL2 θ` is `translateL2 (-θ)`. -/
@[simp, grind =]
theorem translateL2_symm {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    (translateL2 θ).symm = translateL2 (-θ) :=
  LinearIsometryEquiv.ext fun f ↦ (translateL2 θ).symm_apply_eq.2 <| by
    rw [← translateL2_add, add_neg_cancel, translateL2_zero]

/-- Inverse of `translateL2Complex θ` is `translateL2Complex (-θ)`. -/
@[simp, grind =]
theorem translateL2Complex_symm {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    (translateL2Complex θ).symm = translateL2Complex (-θ) :=
  LinearIsometryEquiv.ext fun f ↦ (translateL2Complex θ).symm_apply_eq.2 <| by
    rw [← translateL2Complex_add, add_neg_cancel, translateL2Complex_zero]

/-- Complexification commutes with translation on $L_2(\mathbb{R}^n)$. -/
@[simp, grind =]
theorem toComplexL2_translateL2 {n : ℕ} (θ : EuclideanSpace ℝ (Fin n))
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    toComplexL2 (translateL2 θ f) = translateL2Complex θ (toComplexL2 f) := by
  apply Lp.ext
  filter_upwards [coeFn_toComplexL2 (translateL2 θ f), coeFn_translateL2 θ f,
    coeFn_translateL2Complex θ (toComplexL2 f),
    (measurePreserving_sub_right_volume θ).quasiMeasurePreserving.ae_eq_comp
      (coeFn_toComplexL2 f)] with x hc htr htrc hcomp
  simp only [Function.comp_apply] at hcomp
  rw [hc, htr, htrc, hcomp]

/-- Taking real parts commutes with translation on $L_2(\mathbb{R}^n)$. -/
@[simp, grind =]
theorem reL2_translateL2Complex {n : ℕ} (θ : EuclideanSpace ℝ (Fin n))
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    reL2 (translateL2Complex θ g) = translateL2 θ (reL2 g) := by
  apply Lp.ext
  filter_upwards [coeFn_reL2 (translateL2Complex θ g), coeFn_translateL2Complex θ g,
    coeFn_translateL2 θ (reL2 g),
    (measurePreserving_sub_right_volume θ).quasiMeasurePreserving.ae_eq_comp
      (coeFn_reL2 g)] with x hre htrc htr hcomp
  simp only [Function.comp_apply] at hcomp
  rw [hre, htrc, htr, hcomp]

/-- Taking imaginary parts commutes with translation on $L_2(\mathbb{R}^n)$. -/
@[simp, grind =]
theorem imL2_translateL2Complex {n : ℕ} (θ : EuclideanSpace ℝ (Fin n))
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    imL2 (translateL2Complex θ g) = translateL2 θ (imL2 g) := by
  apply Lp.ext
  filter_upwards [coeFn_imL2 (translateL2Complex θ g), coeFn_translateL2Complex θ g,
    coeFn_translateL2 θ (imL2 g),
    (measurePreserving_sub_right_volume θ).quasiMeasurePreserving.ae_eq_comp
      (coeFn_imL2 g)] with x him htrc htr hcomp
  simp only [Function.comp_apply] at hcomp
  rw [him, htrc, htr, hcomp]

/-- A subspace $U \subseteq L_2(\mathbb{R}^n)$ is translation-invariant if $f \in U$ implies
$f(\cdot - \theta) \in U$ for every $\theta \in \mathbb{R}^n$. -/
def IsTranslationInvariant {n : ℕ}
    (U : Submodule ℝ (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))) : Prop :=
  ∀ f ∈ U, ∀ θ : EuclideanSpace ℝ (Fin n), translateL2 θ f ∈ U

/-- Unfolding identity for `IsTranslationInvariant`. -/
theorem isTranslationInvariant_def {n : ℕ}
    (U : Submodule ℝ (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))) :
    IsTranslationInvariant U =
      (∀ f ∈ U, ∀ θ : EuclideanSpace ℝ (Fin n), translateL2 θ f ∈ U) := by rfl

/-- Membership characterization of `IsTranslationInvariant`. -/
@[simp, grind =]
theorem isTranslationInvariant_iff {n : ℕ}
    {U : Submodule ℝ (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))} :
    IsTranslationInvariant U ↔
      ∀ f ∈ U, ∀ θ : EuclideanSpace ℝ (Fin n), translateL2 θ f ∈ U := by rfl

/-- A complex subspace $U \subseteq L_2(\mathbb{R}^n; \mathbb{C})$ is translation-invariant if
$f \in U$ implies $f(\cdot - \theta) \in U$ for every $\theta \in \mathbb{R}^n$. -/
def IsTranslationInvariantComplex {n : ℕ}
    (U : Submodule ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))) : Prop :=
  ∀ f ∈ U, ∀ θ : EuclideanSpace ℝ (Fin n), translateL2Complex θ f ∈ U

/-- Unfolding identity for `IsTranslationInvariantComplex`. -/
theorem isTranslationInvariantComplex_def {n : ℕ}
    (U : Submodule ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))) :
    IsTranslationInvariantComplex U =
      (∀ f ∈ U, ∀ θ : EuclideanSpace ℝ (Fin n), translateL2Complex θ f ∈ U) := by rfl

/-- Membership characterization of `IsTranslationInvariantComplex`. -/
@[simp, grind =]
theorem isTranslationInvariantComplex_iff {n : ℕ}
    {U : Submodule ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))} :
    IsTranslationInvariantComplex U ↔
      ∀ f ∈ U, ∀ θ : EuclideanSpace ℝ (Fin n), translateL2Complex θ f ∈ U := by rfl

private lemma memLp_top_fourierChar_neg_inner {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (Real.fourierChar (-⟪θ, ξ⟫_ℝ) : ℂ)) ∞ volume := by
  have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (Real.fourierChar (-⟪θ, ξ⟫_ℝ) : ℂ)) := by fun_prop
  exact memLp_top_of_bound hcont.aestronglyMeasurable 1
    (Eventually.of_forall fun ξ ↦ (Circle.norm_coe _).le)

private lemma fourier_sub_right {n : ℕ} (θ : EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (ξ : EuclideanSpace ℝ (Fin n)) :
    𝓕 (fun x ↦ φ (x - θ)) ξ = (Real.fourierChar (-⟪θ, ξ⟫_ℝ) : ℂ) * 𝓕 φ ξ := by
  simp only [Real.fourier_eq]
  have hshift := integral_sub_right_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (fun y ↦ Real.fourierChar (-⟪y + θ, ξ⟫_ℝ) • φ y) θ
  simp only [sub_add_cancel] at hshift
  rw [hshift, ← integral_const_mul]
  congr 1 with y
  have hinner : -⟪y + θ, ξ⟫_ℝ = -⟪θ, ξ⟫_ℝ + -⟪y, ξ⟫_ℝ := by rw [inner_add_left]; ring
  rw [← smul_eq_mul, ← Circle.smul_def, smul_smul, ← AddChar.map_add_eq_mul, ← hinner]

private lemma translateL2Complex_eq_fourierMultiplierCLM {n : ℕ} (θ : EuclideanSpace ℝ (Fin n))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    translateL2Complex θ f =
      Lp.fourierMultiplierCLM ℂ (memLp_top_fourierChar_neg_inner θ).toLp f := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume
  let m := (memLp_top_fourierChar_neg_inner θ).toLp
  let T₁ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
    (translateL2Complex θ).toContinuousLinearEquiv.toContinuousLinearMap
  let T₂ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := Lp.fourierMultiplierCLM ℂ m
  change T₁ f = T₂ f
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (E := EuclideanSpace ℝ (Fin n)) (F := ℂ)
      (p := 2) (μ := μ) ENNReal.ofNat_ne_top) f
    (isClosed_eq T₁.continuous T₂.continuous) fun φ ↦ ?_
  apply (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ).injective
  change 𝓕 (translateL2Complex θ (φ.toLp 2 μ)) = 𝓕 (Lp.fourierMultiplierCLM ℂ m (φ.toLp 2 μ))
  rw [Lp.fourier_fourierMultiplierCLM, SchwartzMap.toLp_fourier_eq]
  have hφ_sub_int : Integrable (fun x ↦ φ (x - θ)) μ := (φ.integrable (μ := μ)).comp_sub_right θ
  have hφ_sub_mem : MemLp (fun x ↦ φ (x - θ)) 2 μ :=
    (φ.memLp 2 μ).comp_measurePreserving (measurePreserving_sub_right_volume θ)
  have htr_eq : translateL2Complex θ (φ.toLp 2 μ) = hφ_sub_mem.toLp (fun x ↦ φ (x - θ)) := by
    apply Lp.ext
    filter_upwards [coeFn_translateL2Complex θ (φ.toLp 2 μ), hφ_sub_mem.coeFn_toLp,
      (measurePreserving_sub_right_volume θ).quasiMeasurePreserving.ae_eq_comp
        (φ.coeFn_toLp 2 μ)] with x h₁ h₂ h₃
    simp only [Function.comp_apply] at h₃
    rw [h₁, h₃, h₂]
  rw [htr_eq]
  apply Lp.ext
  filter_upwards [hφ_sub_int.coeFn_fourier_toLp hφ_sub_mem,
    Lp.coeFn_lpSMul (r := 2) m ((𝓕 φ).toLp 2 μ), (memLp_top_fourierChar_neg_inner θ).coeFn_toLp,
    (𝓕 φ).coeFn_toLp 2 μ] with ξ h₁ h₂ h₃ h₄
  rw [h₁, h₂, Pi.smul_apply', h₃, h₄, SchwartzMap.fourier_coe, smul_eq_mul, fourier_sub_right]

/-- Translation in complex $L_2(\mathbb{R}^n)$ corresponds on the Fourier side to multiplication by
the character $\xi \mapsto e^{-2\pi i \langle \theta, \xi \rangle}$. -/
theorem coeFn_fourier_translateL2Complex {n : ℕ} (θ : EuclideanSpace ℝ (Fin n))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ⇑(𝓕 (translateL2Complex θ f) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
      =ᵐ[volume] fun ξ ↦ (Real.fourierChar (-⟪θ, ξ⟫_ℝ) : ℂ) *
        (𝓕 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ξ := by
  rw [translateL2Complex_eq_fourierMultiplierCLM, Lp.fourier_fourierMultiplierCLM]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (memLp_top_fourierChar_neg_inner θ).toLp (𝓕 f),
    (memLp_top_fourierChar_neg_inner θ).coeFn_toLp] with ξ h₁ h₂
  rw [h₁, Pi.smul_apply', h₂, smul_eq_mul]

/-- Translation in real $L_2(\mathbb{R}^n)$ corresponds under `fourierL2Real` to multiplication by
the character $\xi \mapsto e^{-2\pi i \langle \theta, \xi \rangle}$. -/
theorem coeFn_fourierL2Real_translateL2 {n : ℕ} (θ : EuclideanSpace ℝ (Fin n))
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ⇑(fourierL2Real (translateL2 θ f)) =ᵐ[volume]
      fun ξ ↦ (Real.fourierChar (-⟪θ, ξ⟫_ℝ) : ℂ) * fourierL2Real f ξ := by
  rw [fourierL2Real_def, toComplexL2_translateL2]
  exact coeFn_fourier_translateL2Complex θ (toComplexL2 f)

/-! ### 3. Spectral Zero-Set Subspaces and Wiener's $L^2$ Subspace Theorem -/

/-- The complex spectral zero-set subspace
$\mathcal{U}_{\mathbb{C}}(E) = \{f \in L_2(\mathbb{R}^n; \mathbb{C}) : \widehat{f}|_E = 0\}$. -/
def zeroFourierSubspaceComplex {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) :
    Submodule ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) where
  carrier := {f | ∀ᵐ ξ ∂volume, ξ ∈ E →
    (𝓕 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ξ = 0}
  zero_mem' := by
    have h0 : (𝓕 (0 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) = 0 :=
      map_zero (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ)
    rw [Set.mem_ofPred_eq, h0]; filter_upwards with ξ _; simp
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq, FourierTransform.fourier_add]
    filter_upwards [Lp.coeFn_add (𝓕 f) (𝓕 g), hf, hg] with ξ hadd hfξ hgξ hE
    rw [hadd, Pi.add_apply, hfξ hE, hgξ hE, add_zero]
  smul_mem' c {f} hf := by
    rw [Set.mem_ofPred_eq, FourierTransform.fourier_smul]
    filter_upwards [Lp.coeFn_smul c (𝓕 f), hf] with ξ hsmul hfξ hE
    rw [hsmul, Pi.smul_apply, hfξ hE, smul_zero]

/-- The real spectral zero-set subspace
$\mathcal{U}(E) = \{f \in L_2(\mathbb{R}^n) : \widehat{f}|_E = 0\}$. -/
def zeroFourierSubspace {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) :
    Submodule ℝ (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) where
  carrier := {f | ∀ᵐ ξ ∂volume, ξ ∈ E → fourierL2Real f ξ = 0}
  zero_mem' := by rw [Set.mem_ofPred_eq, fourierL2Real_zero]; filter_upwards with ξ _; simp
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq, fourierL2Real_add]
    filter_upwards [Lp.coeFn_add (fourierL2Real f) (fourierL2Real g), hf, hg]
      with ξ hadd hfξ hgξ hE
    rw [hadd, Pi.add_apply, hfξ hE, hgξ hE, add_zero]
  smul_mem' c {f} hf := by
    rw [Set.mem_ofPred_eq, fourierL2Real_smul]
    filter_upwards [Lp.coeFn_smul c (fourierL2Real f), hf] with ξ hsmul hfξ hE
    rw [hsmul, Pi.smul_apply, hfξ hE, smul_zero]

/-- Membership in `zeroFourierSubspaceComplex E` unfolded. -/
@[simp, grind =]
theorem mem_zeroFourierSubspaceComplex {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))} :
    f ∈ zeroFourierSubspaceComplex E ↔ ∀ᵐ ξ ∂volume, ξ ∈ E →
      (𝓕 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ξ = 0 := by rfl

/-- Membership in `zeroFourierSubspace E` unfolded. -/
@[simp, grind =]
theorem mem_zeroFourierSubspace {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))} :
    f ∈ zeroFourierSubspace E ↔ ∀ᵐ ξ ∂volume, ξ ∈ E → fourierL2Real f ξ = 0 := by rfl

/-- Compatibility between `zeroFourierSubspace` and `zeroFourierSubspaceComplex` under
`toComplexL2`. -/
@[grind =]
theorem toComplexL2_mem_zeroFourierSubspaceComplex_iff {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))} :
    toComplexL2 f ∈ zeroFourierSubspaceComplex E ↔ f ∈ zeroFourierSubspace E := by rfl

/-- Membership in `zeroFourierSubspaceComplex E` is equivalent to almost-everywhere vanishing of
`𝓕 f` with respect to the restricted measure `volume.restrict E`. -/
theorem mem_zeroFourierSubspaceComplex_iff_ae_restrict {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))} :
    f ∈ zeroFourierSubspaceComplex E ↔ ∀ᵐ ξ ∂(volume.restrict E),
      (𝓕 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ξ = 0 := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume
  rw [mem_zeroFourierSubspaceComplex, ae_iff, ae_iff]
  have ht : NullMeasurableSet {ξ | (𝓕 f : Lp ℂ 2 μ) ξ ≠ 0} μ :=
    (Lp.aestronglyMeasurable (𝓕 f)).aemeasurable.nullMeasurable (measurableSet_singleton 0).compl
  have hset : {ξ | ¬(ξ ∈ E → (𝓕 f : Lp ℂ 2 μ) ξ = 0)} = {ξ | (𝓕 f : Lp ℂ 2 μ) ξ ≠ 0} ∩ E := by
    ext ξ; simp [and_comm]
  rw [hset, ← Measure.restrict_apply_eq_zero ht]

/-- Membership in `zeroFourierSubspace E` is equivalent to almost-everywhere vanishing of
`fourierL2Real f` with respect to the restricted measure `volume.restrict E`. -/
theorem mem_zeroFourierSubspace_iff_ae_restrict {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))} :
    f ∈ zeroFourierSubspace E ↔ ∀ᵐ ξ ∂(volume.restrict E), fourierL2Real f ξ = 0 :=
  mem_zeroFourierSubspaceComplex_iff_ae_restrict

/-- Every spectral zero-set subspace `zeroFourierSubspaceComplex E` is closed in
$L_2(\mathbb{R}^n; \mathbb{C})$. -/
theorem isClosed_zeroFourierSubspaceComplex {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) :
    IsClosed (zeroFourierSubspaceComplex E :
      Set (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))) := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume
  have hle : μ.restrict E ≤ (1 : ℝ≥0∞) • μ := by simpa using Measure.restrict_le_self
  let R := Lp.LpToLpOfMeasureLeSMul (E := ℂ) (p := 2) ENNReal.one_ne_top hle
  let Φ : Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ :=
    (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ).toContinuousLinearEquiv
      |>.toContinuousLinearMap.restrictScalars ℝ
  have hker : (zeroFourierSubspaceComplex E : Set (Lp ℂ 2 μ)) = (R.comp Φ) ⁻¹' {0} := by
    ext f
    rw [SetLike.mem_coe, mem_zeroFourierSubspaceComplex_iff_ae_restrict, mem_preimage,
      mem_singleton_iff, ContinuousLinearMap.comp_apply, Lp.ext_iff]
    have hae := Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℂ) (p := 2) ENNReal.one_ne_top hle (𝓕 f)
    have hzero := Lp.coeFn_zero ℂ 2 (μ.restrict E)
    refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
    · filter_upwards [hae, hzero, hf] with ξ h₁ hz h₂; exact h₁.trans (h₂.trans hz.symm)
    · filter_upwards [hae, hzero, hf] with ξ h₁ hz h₂; exact h₁.symm.trans (h₂.trans hz)
  rw [hker]
  exact isClosed_singleton.preimage (R.comp Φ).continuous

/-- Every spectral zero-set subspace `zeroFourierSubspace E` is closed in $L_2(\mathbb{R}^n)$. -/
theorem isClosed_zeroFourierSubspace {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) :
    IsClosed (zeroFourierSubspace E :
      Set (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))) :=
  (isClosed_zeroFourierSubspaceComplex E).preimage toComplexL2.continuous

/-- Every spectral zero-set subspace `zeroFourierSubspaceComplex E` is translation-invariant. -/
theorem isTranslationInvariantComplex_zeroFourierSubspaceComplex {n : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin n))) :
    IsTranslationInvariantComplex (zeroFourierSubspaceComplex E) := by
  intro f hf θ
  rw [mem_zeroFourierSubspaceComplex] at hf ⊢
  filter_upwards [coeFn_fourier_translateL2Complex θ f, hf] with ξ htr hfξ hE
  rw [htr, hfξ hE, mul_zero]

/-- Every spectral zero-set subspace `zeroFourierSubspace E` is translation-invariant. -/
theorem isTranslationInvariant_zeroFourierSubspace {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) :
    IsTranslationInvariant (zeroFourierSubspace E) := by
  intro f hf θ
  rw [← toComplexL2_mem_zeroFourierSubspaceComplex_iff, toComplexL2_translateL2]
  exact isTranslationInvariantComplex_zeroFourierSubspaceComplex E (toComplexL2 f) hf θ

/-- If $E$ has Lebesgue measure zero, then $\mathcal{U}_{\mathbb{C}}(E)$ is the entire space
$L_2(\mathbb{R}^n; \mathbb{C})$. -/
theorem zeroFourierSubspaceComplex_eq_top_of_volume_eq_zero {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : volume E = 0) :
    zeroFourierSubspaceComplex E = ⊤ := by
  rw [Submodule.eq_top_iff']; intro f
  rw [mem_zeroFourierSubspaceComplex_iff_ae_restrict, Measure.restrict_zero_set hE]; simp

/-- If $E$ has Lebesgue measure zero, then $\mathcal{U}(E) = L_2(\mathbb{R}^n)$. -/
theorem zeroFourierSubspace_eq_top_of_volume_eq_zero {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : volume E = 0) :
    zeroFourierSubspace E = ⊤ := by
  rw [Submodule.eq_top_iff']; intro f
  rw [mem_zeroFourierSubspace_iff_ae_restrict, Measure.restrict_zero_set hE]; simp

private lemma ae_eq_zero_of_integrable_of_fourier_eq_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f volume) (h𝓕 : 𝓕 f = 0) :
    f =ᵐ[volume] 0 := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume
  have hf₁ : MemLp f 1 μ := memLp_one_iff_integrable.2 hf
  let u : Lp ℂ 1 μ := hf₁.toLp f
  have h𝓕u : (𝓕 (u : TemperedDistribution (EuclideanSpace ℝ (Fin n)) ℂ) :
      TemperedDistribution (EuclideanSpace ℝ (Fin n)) ℂ) = 0 := by
    ext φ; rw [Lp.fourier_toTemperedDistribution_apply u hf hf₁.coeFn_toLp φ, h𝓕]; simp
  have hu0 : (u : TemperedDistribution (EuclideanSpace ℝ (Fin n)) ℂ) = 0 := by
    rw [← FourierTransform.fourierInv_fourier_eq
      (F := TemperedDistribution (EuclideanSpace ℝ (Fin n)) ℂ)
      (u : TemperedDistribution (EuclideanSpace ℝ (Fin n)) ℂ), h𝓕u,
      FourierTransform.fourierInv_zero]
  have huae : (u : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[μ] (0 : EuclideanSpace ℝ (Fin n) → ℂ) :=
    Lp.ae_eq_of_toTemperedDistribution_apply_eq u (locallyIntegrable_const 0) fun φ ↦ by simp [hu0]
  exact hf₁.coeFn_toLp.symm.trans huae

private lemma ae_or_eq_zero_of_mem_fourier_image_and_orthogonal {n : ℕ}
    {U : Submodule ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))}
    (hU_trans : IsTranslationInvariantComplex U)
    {g h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hg : g ∈ U.map
      (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ).toLinearEquiv.toLinearMap)
    (hh : h ∈ (U.map
      (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ).toLinearEquiv.toLinearMap)ᗮ) :
    ∀ᵐ ξ ∂volume, g ξ = 0 ∨ h ξ = 0 := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume
  rcases Submodule.mem_map.1 hg with ⟨f, hfU, rfl⟩
  change ∀ᵐ ξ ∂μ, (𝓕 f : Lp ℂ 2 μ) ξ = 0 ∨ h ξ = 0
  let ψ : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ ↦ ⟪(𝓕 f : Lp ℂ 2 μ) ξ, h ξ⟫_ℂ
  have hψ_int : Integrable ψ μ := L2.integrable_inner (𝓕 f) h
  have h𝓕ψ : 𝓕 ψ = 0 := by
    ext θ
    have huW : 𝓕 (translateL2Complex (-θ) f) ∈ U.map
        (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ).toLinearEquiv.toLinearMap :=
      Submodule.mem_map_of_mem (hU_trans f hfU (-θ))
    have horth : ⟪(𝓕 (translateL2Complex (-θ) f) : Lp ℂ 2 μ), h⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ h).1 hh _ huW
    rw [Pi.zero_apply, Real.fourier_eq, ← horth, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_fourier_translateL2Complex (-θ) f] with ξ htr
    rw [htr, inner_neg_left, neg_neg, ← smul_eq_mul, inner_smul_left, Circle.smul_def, smul_eq_mul]
    congr 1
    simp only [Real.fourierChar_apply, ← Complex.exp_conj, real_inner_comm θ ξ]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  filter_upwards [ae_eq_zero_of_integrable_of_fourier_eq_zero hψ_int h𝓕ψ] with ξ hξ
  change ⟪(𝓕 f : Lp ℂ 2 μ) ξ, h ξ⟫_ℂ = 0 at hξ
  rw [RCLike.inner_apply, mul_eq_zero, map_eq_zero] at hξ
  exact hξ.symm

private lemma exists_mem_L2_ae_ne_zero {n : ℕ} :
    ∃ w : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))), ∀ᵐ ξ ∂volume, w ξ ≠ 0 := by
  let w_fn : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ ↦ Complex.exp (-(‖ξ‖ : ℂ) ^ 2)
  have hw_cont : Continuous w_fn := by fun_prop
  have hw_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖w_fn ξ‖ ^ 2) volume := by
    have hgauss := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := EuclideanSpace ℝ (Fin n)) (b := 2) (by norm_num) 0 0
    refine hgauss.norm.congr (Eventually.of_forall fun ξ ↦ ?_)
    simp only [w_fn, zero_mul, add_zero, Complex.norm_exp]
    rw [← Real.rpow_natCast (Real.exp _) 2, ← Real.exp_mul]
    congr 1
    simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero, sq, Complex.ofReal_re]
    ring
  have hw_mem : MemLp w_fn 2 volume :=
    (memLp_two_iff_integrable_sq_norm hw_cont.aestronglyMeasurable).2 hw_int
  refine ⟨hw_mem.toLp w_fn, ?_⟩
  filter_upwards [hw_mem.coeFn_toLp] with ξ hξ
  rw [hξ]; exact Complex.exp_ne_zero _

/-- Wiener's $L_2$ translation-invariant subspace theorem over $\mathbb{C}$: every closed
translation-invariant $\mathbb{C}$-subspace of $L_2(\mathbb{R}^n; \mathbb{C})$ is the spectral
zero-set subspace `zeroFourierSubspaceComplex E` of a measurable subset
$E \subseteq \mathbb{R}^n$. -/
theorem exists_measurableSet_eq_zeroFourierSubspaceComplex {n : ℕ}
    {U : Submodule ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))}
    (hU_closed : IsClosed (U : Set (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))))
    (hU_trans : IsTranslationInvariantComplex U) :
    ∃ E : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet E ∧ U = zeroFourierSubspaceComplex E := by
  have : CompleteSpace U := hU_closed.completeSpace_coe
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume
  let Φ := Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ
  let W : Submodule ℂ (Lp ℂ 2 μ) := U.map Φ.toLinearEquiv.toLinearMap
  obtain ⟨w, hw_ne⟩ := exists_mem_L2_ae_ne_zero (n := n)
  let p : Lp ℂ 2 μ := W.starProjection w
  let q : Lp ℂ 2 μ := w - p
  have hpW : p ∈ W := W.starProjection_apply_mem w
  have hqW : q ∈ Wᗮ := W.sub_starProjection_mem_orthogonal w
  let p_mk := (Lp.aestronglyMeasurable p).mk p
  let E : Set (EuclideanSpace ℝ (Fin n)) := {ξ | p_mk ξ = 0}
  have hE_meas : MeasurableSet E :=
    (Lp.aestronglyMeasurable p).stronglyMeasurable_mk.measurable (measurableSet_singleton 0)
  have hE_iff : ∀ᵐ ξ ∂μ, ξ ∈ E ↔ p ξ = 0 := by
    filter_upwards [(Lp.aestronglyMeasurable p).ae_eq_mk] with ξ hξ
    change p_mk ξ = 0 ↔ p ξ = 0; rw [hξ]
  have hq_ne : ∀ᵐ ξ ∂μ, ξ ∈ E → q ξ ≠ 0 := by
    filter_upwards [hw_ne, hE_iff, Lp.coeFn_sub w p] with ξ hwξ hEξ hsub hξE
    rw [hsub, Pi.sub_apply, hEξ.1 hξE, sub_zero]; exact hwξ
  have hW_char : ∀ g : Lp ℂ 2 μ, g ∈ W ↔ ∀ᵐ ξ ∂μ, ξ ∈ E → g ξ = 0 := fun g ↦ by
    refine ⟨fun hgW ↦ ?_, fun hgE ↦ ?_⟩
    · filter_upwards [ae_or_eq_zero_of_mem_fourier_image_and_orthogonal hU_trans hgW hqW, hq_ne]
        with ξ hgq hqξ hξE
      exact hgq.resolve_right (hqξ hξE)
    · rw [← W.orthogonal_orthogonal, Submodule.mem_orthogonal]
      intro h hhW; rw [L2.inner_def]; refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_or_eq_zero_of_mem_fourier_image_and_orthogonal hU_trans hpW hhW,
        hE_iff, hgE] with ξ hph hEξ hgξ
      by_cases hξE : ξ ∈ E
      · simp [hgξ hξE]
      · simp [hph.resolve_left fun hp0 ↦ hξE (hEξ.2 hp0)]
  refine ⟨E, hE_meas, ?_⟩
  ext f
  have hfW : f ∈ U ↔ Φ f ∈ W := by
    rw [Submodule.mem_map]
    exact ⟨fun hf ↦ ⟨f, hf, rfl⟩, fun ⟨f', hf', hff'⟩ ↦ Φ.injective hff' ▸ hf'⟩
  rw [hfW, hW_char (Φ f), mem_zeroFourierSubspaceComplex]; rfl

/-- Wiener's $L_2$ translation-invariant subspace theorem over $\mathbb{R}$: every closed
translation-invariant subspace $U \subseteq L_2(\mathbb{R}^n)$ equals the spectral zero-set
subspace $\mathcal{U}(E)$ for some measurable subset $E \subseteq \mathbb{R}^n$. -/
theorem exists_measurableSet_eq_zeroFourierSubspace {n : ℕ}
    {U : Submodule ℝ (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))}
    (hU_closed : IsClosed (U : Set (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))))
    (hU_trans : IsTranslationInvariant U) :
    ∃ E : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet E ∧ U = zeroFourierSubspace E := by
  let Uℂ : Submodule ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :=
    { carrier := {h | reL2 h ∈ U ∧ imL2 h ∈ U}
      zero_mem' := ⟨by simp [U.zero_mem], by simp [U.zero_mem]⟩
      add_mem' := fun {h₁ h₂} hh₁ hh₂ ↦
        ⟨by simpa only [map_add] using U.add_mem hh₁.1 hh₂.1,
         by simpa only [map_add] using U.add_mem hh₁.2 hh₂.2⟩
      smul_mem' := fun c {h} hh ↦
        ⟨by rw [reL2_smul]; exact U.sub_mem (U.smul_mem c.re hh.1) (U.smul_mem c.im hh.2),
         by rw [imL2_smul]; exact U.add_mem (U.smul_mem c.im hh.1) (U.smul_mem c.re hh.2)⟩ }
  have hUℂ_closed :
      IsClosed (Uℂ : Set (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))) := by
    have hset : (Uℂ : Set (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))) =
        reL2 ⁻¹' (U : Set _) ∩ imL2 ⁻¹' (U : Set _) := rfl
    rw [hset]
    exact (hU_closed.preimage reL2.continuous).inter (hU_closed.preimage imL2.continuous)
  have hUℂ_trans : IsTranslationInvariantComplex Uℂ := fun h hh θ ↦
    ⟨by rw [reL2_translateL2Complex]; exact hU_trans (reL2 h) hh.1 θ,
     by rw [imL2_translateL2Complex]; exact hU_trans (imL2 h) hh.2 θ⟩
  obtain ⟨E, hE_meas, hUℂ_eq⟩ :=
    exists_measurableSet_eq_zeroFourierSubspaceComplex hUℂ_closed hUℂ_trans
  refine ⟨E, hE_meas, ?_⟩
  ext f
  have hf_mem : f ∈ U ↔ toComplexL2 f ∈ Uℂ := by
    change f ∈ U ↔ reL2 (toComplexL2 f) ∈ U ∧ imL2 (toComplexL2 f) ∈ U; simp [U.zero_mem]
  rw [hf_mem, hUℂ_eq, toComplexL2_mem_zeroFourierSubspaceComplex_iff]

/-! ### 4. Zero-Free Spectral Sets and Linear Change-of-Variables on $L_2(\mathbb{R}^n)$ -/

/-- An $L_2(\mathbb{R}^n)$ equivalence class `f` has no zeros in $E \subseteq \mathbb{R}^n$ if for
some representative $\varphi$ of `f` the zero set $\varphi^{-1}(\{0\}) \cap E$ has Lebesgue measure
zero. -/
def HasNoZerosIn {n : ℕ} {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    (f : Lp 𝕜 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (E : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin n) → 𝕜,
    (f : EuclideanSpace ℝ (Fin n) → 𝕜) =ᵐ[volume] φ ∧ volume (φ ⁻¹' {0} ∩ E) = 0

/-- Unfolding identity for `HasNoZerosIn`. -/
theorem hasNoZerosIn_def {n : ℕ} {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    (f : Lp 𝕜 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (E : Set (EuclideanSpace ℝ (Fin n))) :
    HasNoZerosIn f E = (∃ φ : EuclideanSpace ℝ (Fin n) → 𝕜,
      (f : EuclideanSpace ℝ (Fin n) → 𝕜) =ᵐ[volume] φ ∧ volume (φ ⁻¹' {0} ∩ E) = 0) := by rfl

/-- Almost-everywhere characterization of `HasNoZerosIn`: `f` has no zeros in $E$ if and only if
$f(x) \neq 0$ for almost every $x \in E$. -/
@[simp, grind =]
theorem hasNoZerosIn_iff_ae {n : ℕ} {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    {f : Lp 𝕜 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    {E : Set (EuclideanSpace ℝ (Fin n))} :
    HasNoZerosIn f E ↔ ∀ᵐ x ∂volume, x ∈ E → f x ≠ 0 := by
  refine ⟨?_, fun h ↦ ⟨⇑f, EventuallyEq.rfl, ?_⟩⟩
  · rintro ⟨φ, hφ, hvol⟩
    have hset : {x | ¬x ∉ φ ⁻¹' {0} ∩ E} = φ ⁻¹' {0} ∩ E := by ext x; simp
    have hφE : ∀ᵐ x ∂volume, x ∉ φ ⁻¹' {0} ∩ E := by rw [ae_iff, hset]; exact hvol
    filter_upwards [hφ, hφE] with x hfx hx hxE hfx0
    exact hx ⟨by rw [mem_preimage, mem_singleton_iff, ← hfx, hfx0], hxE⟩
  · have hset : (⇑f) ⁻¹' {0} ∩ E = {x | ¬(x ∈ E → f x ≠ 0)} := by ext x; simp [and_comm]
    rwa [hset, ← ae_iff]

/-- Representative-independence of `HasNoZerosIn`: the condition holds for some representative of
`f` if and only if it holds for every representative of `f`. -/
theorem hasNoZerosIn_iff_forall_rep {n : ℕ} {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    (f : Lp 𝕜 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (E : Set (EuclideanSpace ℝ (Fin n))) :
    HasNoZerosIn f E ↔ ∀ φ : EuclideanSpace ℝ (Fin n) → 𝕜,
      (f : EuclideanSpace ℝ (Fin n) → 𝕜) =ᵐ[volume] φ → volume (φ ⁻¹' {0} ∩ E) = 0 := by
  refine ⟨fun h φ hφ ↦ ?_, fun h ↦ ⟨⇑f, EventuallyEq.rfl, h ⇑f EventuallyEq.rfl⟩⟩
  rw [hasNoZerosIn_iff_ae] at h
  have hφ_ae : ∀ᵐ x ∂volume, x ∈ E → φ x ≠ 0 := by
    filter_upwards [h, hφ] with x hx hfx hxE; rw [← hfx]; exact hx hxE
  have hset : φ ⁻¹' {0} ∩ E = {x | ¬(x ∈ E → φ x ≠ 0)} := by ext x; simp [and_comm]
  rwa [hset, ← ae_iff]

/-- Any nonzero element of $L_2(\mathbb{R}^n)$ admits a measurable set of positive Lebesgue measure
on which it has no zeros. -/
theorem exists_measurableSet_pos_hasNoZerosIn {n : ℕ} {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    {g : Lp 𝕜 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))} (hg : g ≠ 0) :
    ∃ A : Set (EuclideanSpace ℝ (Fin n)),
      MeasurableSet A ∧ 0 < volume A ∧ HasNoZerosIn g A := by
  let φ := (Lp.aestronglyMeasurable g).mk g
  let A : Set (EuclideanSpace ℝ (Fin n)) := {x | ‖φ x‖ ≠ 0}
  have hA_meas : MeasurableSet A :=
    (Lp.aestronglyMeasurable g).stronglyMeasurable_mk.norm.measurable
      (measurableSet_singleton 0).compl
  have hA_pos : 0 < volume A := by
    rw [pos_iff_ne_zero]; intro hvol; apply hg; apply Lp.ext
    have hφ0 : ∀ᵐ x ∂volume, ‖φ x‖ = 0 := by rwa [ae_iff]
    filter_upwards [(Lp.aestronglyMeasurable g).ae_eq_mk, hφ0] with x hgx hφx
    simp [hgx.trans (norm_eq_zero.1 hφx)]
  have hnz : HasNoZerosIn g A := by
    refine ⟨φ, (Lp.aestronglyMeasurable g).ae_eq_mk, ?_⟩
    have hempty : φ ⁻¹' {0} ∩ A = ∅ := by ext x; simp [A]
    simp [hempty]
  exact ⟨A, hA_meas, hA_pos, hnz⟩

/-- For any nonzero $f \in L_2(\mathbb{R}^n)$, Plancherel's theorem yields a measurable set
$A \subseteq \mathbb{R}^n$ of positive Lebesgue measure such that $\widehat{f}$ has no zeros in
$A$. -/
theorem exists_measurableSet_pos_hasNoZerosIn_fourierL2Real {n : ℕ}
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))} (hf : f ≠ 0) :
    ∃ A : Set (EuclideanSpace ℝ (Fin n)),
      MeasurableSet A ∧ 0 < volume A ∧ HasNoZerosIn (fourierL2Real f) A :=
  exists_measurableSet_pos_hasNoZerosIn (fourierL2Real_eq_zero_iff.not.2 hf)

/-- If $f \in \mathcal{U}_{\mathbb{C}}(E)$ for measurable $E$ and $\widehat{f}$ has no zeros in a
measurable set $M$, then $\mathcal{L}^n(M \cap E) = 0$. -/
theorem volume_inter_eq_zero_of_mem_zeroFourierSubspaceComplex {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : MeasurableSet E)
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hf : f ∈ zeroFourierSubspaceComplex E)
    {M : Set (EuclideanSpace ℝ (Fin n))} (hM : MeasurableSet M)
    (hnz : HasNoZerosIn (𝓕 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) M) :
    volume (M ∩ E) = 0 := by
  have hME : MeasurableSet (M ∩ E) := hM.inter hE
  have hzero : ∀ᵐ x ∂volume.restrict (M ∩ E),
      (𝓕 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) x = 0 :=
    (ae_restrict_iff' hME).2 ((mem_zeroFourierSubspaceComplex.1 hf).mono fun x hx hxME ↦ hx hxME.2)
  have hne : ∀ᵐ x ∂volume.restrict (M ∩ E),
      (𝓕 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) x ≠ 0 :=
    (ae_restrict_iff' hME).2 ((hasNoZerosIn_iff_ae.1 hnz).mono fun x hx hxME ↦ hx hxME.1)
  have hfalse : ∀ᵐ _ ∂volume.restrict (M ∩ E), False := by
    filter_upwards [hzero, hne] with x h₁ h₂; exact h₂ h₁
  rw [← Measure.restrict_apply_univ (M ∩ E)]
  simpa using ae_iff.1 hfalse

/-- If $f \in \mathcal{U}(E)$ for measurable $E$ and $\widehat{f}$ has no zeros in a measurable set
$M$, then $\mathcal{L}^n(M \cap E) = 0$. -/
theorem volume_inter_eq_zero_of_mem_zeroFourierSubspace {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : MeasurableSet E)
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))} (hf : f ∈ zeroFourierSubspace E)
    {M : Set (EuclideanSpace ℝ (Fin n))} (hM : MeasurableSet M)
    (hnz : HasNoZerosIn (fourierL2Real f) M) :
    volume (M ∩ E) = 0 :=
  volume_inter_eq_zero_of_mem_zeroFourierSubspaceComplex hE hf hM hnz

private lemma map_volume_le_smul_of_cle {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).map A ≤
      ENNReal.ofReal |(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹| •
        (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (EuclideanSpace ℝ (Fin n)))
    A.toLinearEquiv.isUnit_det'.ne_zero).le

/-- Continuous $\mathbb{R}$-linear equivalence on real $L_2(\mathbb{R}^n)$ given almost everywhere
by precomposition $f \mapsto f \circ A$ with a continuous linear equivalence $A$ on
$\mathbb{R}^n$. -/
def compCLEReal {n : ℕ} (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) ≃L[ℝ]
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  Lp.compEquivOfMapLeSmul ℝ
    A.continuous.measurable ENNReal.ofReal_ne_top (map_volume_le_smul_of_cle A)
    A.symm.continuous.measurable ENNReal.ofReal_ne_top (map_volume_le_smul_of_cle A.symm)
    (fun x ↦ A.symm_apply_apply x) (fun x ↦ A.apply_symm_apply x)

/-- Continuous $\mathbb{C}$-linear equivalence on complex $L_2(\mathbb{R}^n)$ given almost
everywhere by precomposition $f \mapsto f \circ A$ with a continuous linear equivalence $A$ on
$\mathbb{R}^n$. -/
def compCLEComplex {n : ℕ} (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) ≃L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  Lp.compEquivOfMapLeSmul ℂ
    A.continuous.measurable ENNReal.ofReal_ne_top (map_volume_le_smul_of_cle A)
    A.symm.continuous.measurable ENNReal.ofReal_ne_top (map_volume_le_smul_of_cle A.symm)
    (fun x ↦ A.symm_apply_apply x) (fun x ↦ A.apply_symm_apply x)

/-- Pointwise almost-everywhere formula for `compCLEReal`: it acts as precomposition $f \circ A$. -/
theorem coeFn_compCLEReal {n : ℕ} (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ⇑(compCLEReal A f) =ᵐ[volume] ⇑f ∘ A := by
  rw [compCLEReal, Lp.compEquivOfMapLeSmul_apply]; exact Lp.coeFn_compOfMapLeSmul _ _ _ f

/-- Pointwise almost-everywhere formula for `compCLEComplex`: it acts as precomposition
$f \circ A$. -/
theorem coeFn_compCLEComplex {n : ℕ} (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ⇑(compCLEComplex A f) =ᵐ[volume] ⇑f ∘ A := by
  rw [compCLEComplex, Lp.compEquivOfMapLeSmul_apply]; exact Lp.coeFn_compOfMapLeSmul _ _ _ f

/-- Precomposition with the identity linear equivalence on real $L_2(\mathbb{R}^n)$ is the
identity. -/
@[simp, grind =]
theorem compCLEReal_refl {n : ℕ} (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    compCLEReal (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) f = f := by
  apply Lp.ext
  filter_upwards [coeFn_compCLEReal (ContinuousLinearEquiv.refl ℝ _) f] with x hx; exact hx

/-- Contravariance of `compCLEReal` under composition of linear equivalences. -/
theorem compCLEReal_trans {n : ℕ} (A B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    compCLEReal (A.trans B) f = compCLEReal A (compCLEReal B f) := by
  have hqmp : QuasiMeasurePreserving A volume volume :=
    QuasiMeasurePreserving.of_map_le_smul A.continuous.measurable (map_volume_le_smul_of_cle A)
  apply Lp.ext
  filter_upwards [coeFn_compCLEReal (A.trans B) f, coeFn_compCLEReal A (compCLEReal B f),
    hqmp.ae_eq_comp (coeFn_compCLEReal B f)] with x hab ha hb
  simp only [Function.comp_apply, ContinuousLinearEquiv.trans_apply] at hab ha hb
  rw [hab, ha, hb]

/-- Inverse of `compCLEReal A` is `compCLEReal A.symm`. -/
@[simp, grind =]
theorem compCLEReal_symm {n : ℕ} (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (compCLEReal A).symm = compCLEReal A.symm := by
  ext1; ext1 f
  rw [ContinuousLinearEquiv.symm_apply_eq, ← compCLEReal_trans,
    ContinuousLinearEquiv.self_trans_symm, compCLEReal_refl]

/-- Complexification commutes with linear precomposition on $L_2(\mathbb{R}^n)$. -/
@[simp, grind =]
theorem toComplexL2_compCLEReal {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    toComplexL2 (compCLEReal A f) = compCLEComplex A (toComplexL2 f) := by
  have hqmp : QuasiMeasurePreserving A volume volume :=
    QuasiMeasurePreserving.of_map_le_smul A.continuous.measurable (map_volume_le_smul_of_cle A)
  apply Lp.ext
  filter_upwards [coeFn_toComplexL2 (compCLEReal A f), coeFn_compCLEReal A f,
    coeFn_compCLEComplex A (toComplexL2 f), hqmp.ae_eq_comp (coeFn_toComplexL2 f)]
    with x hc hcompR hcompC hcomp
  simp only [Function.comp_apply] at hcompR hcompC hcomp
  rw [hc, hcompR, hcompC, hcomp]

private def adjointSymmCLE {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.adjoint
      (A.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (ContinuousLinearMap.adjoint
      (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (fun x ↦ ext_inner_left ℝ fun w ↦ by
      rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]; simp)
    (fun x ↦ ext_inner_left ℝ fun w ↦ by
      rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]; simp)

private lemma integrable_comp_cle {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : Integrable φ volume) :
    Integrable (φ ∘ A) volume := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar μ A.toLinearEquiv.isUnit_det'.ne_zero
  simp only [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv] at hmap
  have hemb : MeasurableEmbedding A := A.toHomeomorph.measurableEmbedding
  rw [← hemb.integrable_map_iff (μ := μ), hmap]
  exact hφ.smul_measure ENNReal.ofReal_ne_top

private lemma fourier_compCLEComplex_eq {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (𝓕 (compCLEComplex A g) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) =
      |LinearMap.det A.toLinearEquiv.toLinearMap|⁻¹ •
        compCLEComplex (adjointSymmCLE A) (𝓕 g) := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume
  let B := adjointSymmCLE A
  let c : ℝ := |LinearMap.det A.toLinearEquiv.toLinearMap|⁻¹
  let Φ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
    (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ).toContinuousLinearEquiv
      |>.toContinuousLinearMap
  let L₁ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := Φ.comp (compCLEComplex A).toContinuousLinearMap
  let L₂ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
    (c : ℂ) • ((compCLEComplex B).toContinuousLinearMap.comp Φ)
  have key : L₁ g = L₂ g := by
    refine DenseRange.induction_on
      (SchwartzMap.denseRange_toLpCLM (E := EuclideanSpace ℝ (Fin n)) (F := ℂ)
        (p := 2) (μ := μ) ENNReal.ofNat_ne_top) g
      (isClosed_eq L₁.continuous L₂.continuous) fun φ ↦ ?_
    have hφA_int : Integrable (⇑φ ∘ A) μ := integrable_comp_cle A (φ.integrable (μ := μ))
    have hqmpA : QuasiMeasurePreserving A μ μ :=
      QuasiMeasurePreserving.of_map_le_smul A.continuous.measurable (map_volume_le_smul_of_cle A)
    have hqmpB : QuasiMeasurePreserving B μ μ :=
      QuasiMeasurePreserving.of_map_le_smul B.continuous.measurable (map_volume_le_smul_of_cle B)
    have hφA_ae : ⇑(compCLEComplex A (φ.toLp 2 μ)) =ᵐ[μ] ⇑φ ∘ A :=
      (coeFn_compCLEComplex A (φ.toLp 2 μ)).trans (hqmpA.ae_eq_comp (φ.coeFn_toLp 2 μ))
    have hφA_mem : MemLp (⇑φ ∘ A) 2 μ :=
      (Lp.memLp (compCLEComplex A (φ.toLp 2 μ))).ae_eq hφA_ae
    have hcomp_eq : compCLEComplex A (φ.toLp 2 μ) = hφA_mem.toLp (⇑φ ∘ A) :=
      Lp.ext (hφA_ae.trans hφA_mem.coeFn_toLp.symm)
    change (𝓕 (compCLEComplex A (φ.toLp 2 μ)) : Lp ℂ 2 μ) =
      (c : ℂ) • compCLEComplex B (𝓕 (φ.toLp 2 μ))
    rw [hcomp_eq, SchwartzMap.toLp_fourier_eq]
    apply Lp.ext
    filter_upwards [hφA_int.coeFn_fourier_toLp hφA_mem,
      Lp.coeFn_smul (c : ℂ) (compCLEComplex B ((𝓕 φ).toLp 2 μ)),
      coeFn_compCLEComplex B ((𝓕 φ).toLp 2 μ), hqmpB.ae_eq_comp ((𝓕 φ).coeFn_toLp 2 μ)]
      with x h₁ h₂ h₃ h₄
    simp only [Function.comp_apply] at h₃ h₄
    rw [h₁, A.fourier_comp ⇑φ x, h₂, Pi.smul_apply, h₃, h₄, SchwartzMap.fourier_coe,
      Complex.coe_smul]
    rfl
  have key' : (𝓕 (compCLEComplex A g) : Lp ℂ 2 μ) = (c : ℂ) • compCLEComplex B (𝓕 g) := key
  rwa [Complex.coe_smul] at key'

/-- Linear change-of-variables formula for the $L_2$ Fourier transform on complex
$L_2(\mathbb{R}^n)$: $\widehat{g \circ A}(x) = |\det A|^{-1} \widehat{g}(A^{-\top} x)$ almost
everywhere. -/
theorem coeFn_fourier_compCLEComplex {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ⇑(𝓕 (compCLEComplex A g) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) =ᵐ[volume]
      fun x ↦ |LinearMap.det A.toLinearEquiv.toLinearMap|⁻¹ •
        ⇑(𝓕 g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
          (ContinuousLinearMap.adjoint
            (A.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x) := by
  rw [fourier_compCLEComplex_eq A g]
  filter_upwards [Lp.coeFn_smul |LinearMap.det A.toLinearEquiv.toLinearMap|⁻¹
      (compCLEComplex (adjointSymmCLE A) (𝓕 g)),
    coeFn_compCLEComplex (adjointSymmCLE A) (𝓕 g)] with x hsmul hcomp
  rw [hsmul, Pi.smul_apply, hcomp]; rfl

/-- Linear change-of-variables formula for the Plancherel Fourier transform on real
$L_2(\mathbb{R}^n)$: $\widehat{f \circ A}(x) = |\det A|^{-1} \widehat{f}(A^{-\top} x)$ almost
everywhere. -/
theorem coeFn_fourierL2Real_compCLEReal {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ⇑(fourierL2Real (compCLEReal A f)) =ᵐ[volume]
      fun x ↦ |LinearMap.det A.toLinearEquiv.toLinearMap|⁻¹ •
        ⇑(fourierL2Real f)
          (ContinuousLinearMap.adjoint
            (A.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x) := by
  rw [fourierL2Real_def, toComplexL2_compCLEReal]
  exact coeFn_fourier_compCLEComplex A (toComplexL2 f)

/-- Transport of zero-free spectral sets under linear precomposition: if $\widehat{f}$ has no zeros
in $S$, then $\widehat{f \circ A}$ has no zeros in $A^\top(S)$. -/
theorem hasNoZerosIn_fourierL2Real_compCLEReal {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : HasNoZerosIn (fourierL2Real f) S) :
    HasNoZerosIn (fourierL2Real (compCLEReal A f))
      (ContinuousLinearMap.adjoint
        (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) '' S) := by
  rw [hasNoZerosIn_iff_ae] at hS ⊢
  let B := adjointSymmCLE A
  have hqmpB : QuasiMeasurePreserving B volume volume :=
    QuasiMeasurePreserving.of_map_le_smul B.continuous.measurable (map_volume_le_smul_of_cle B)
  have hBS : ∀ᵐ x ∂volume, B x ∈ S → fourierL2Real f (B x) ≠ 0 :=
    hqmpB.tendsto_ae.eventually hS
  have hdet : |LinearMap.det A.toLinearEquiv.toLinearMap|⁻¹ ≠ 0 :=
    inv_ne_zero (abs_ne_zero.2 A.toLinearEquiv.isUnit_det'.ne_zero)
  filter_upwards [coeFn_fourierL2Real_compCLEReal A f, hBS] with x hcov hBx hxIm
  rcases hxIm with ⟨y, hyS, rfl⟩
  have hByS : B (ContinuousLinearMap.adjoint
      (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) y) ∈ S := by
    change B (B.symm y) ∈ S; rwa [B.apply_symm_apply]
  rw [hcov]
  exact smul_ne_zero hdet (hBx hByS)

end Papers.arxiv_2504_02445
