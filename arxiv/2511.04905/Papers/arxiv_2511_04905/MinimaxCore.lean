module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Luz, Mykhailo Moklyachuk, "Robust
   Forecasting of Sequences with Periodically Stationary Long Memory Multiplicative Seasonal
   Increments Observed with Noise and Cointegrated Sequences", arXiv:2511.04905,
   https://arxiv.org/abs/2511.04905v1, DOI: https://doi.org/10.19139/soic-2310-5070-1408. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.TimeSeries.SpectralRepresentation
public import Papers.arxiv_2511_04905.Defs
public import Papers.arxiv_2511_04905.FactorizedMSE
public import Papers.arxiv_2511_04905.OperatorFactorization
public import Papers.arxiv_2511_04905.SpectralTheory
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Core Minimax-Robust Forecasting Theory

Formalizes the general minimax-robust forecasting theory of Section 4 of Luz and Moklyachuk
(`arXiv:2511.04905`, lines 1970--2223):
- Section 1: Spectral MSE functional $\Delta(h; f, g)$, past spectral subspace
  $L_2^{0-}(f + |\beta^{(d)}|^2 g)$, admissible characteristics $H_{\mathcal{D}}$, and optimality.
- Section 2: Least favorable densities, minimax-robust spectral characteristics, saddle-point
  equivalence, and the convex-class converse via orthogonal projection and Fatou's lemma.
- Section 3: Subdifferential characterization
  $0 \in \partial(\widetilde{\Delta} + \delta_{\mathcal{D}})$ via
  `TauCeti.Analysis.Convex.Subdifferential`.
- Section 4: Classical operator MSE and Lemma 4.1 (`minimax1`).

Factorized Lemmas 4.2--4.4 and linearized MSE functionals live in
`Papers.«arxiv-2511.04905».MinimaxFactorized`.
-/

public section

open ComplexConjugate Filter MeasureTheory Matrix ProbabilityTheory
open scoped ComplexOrder ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2511_04905

/-! ### Section 1: Spectral MSE Functional and Past Spectral Subspace -/

section MSEFunctional
variable {r T : ℕ}

/-- Signal residual vector
$(\chi_{\overline{\mu}}^{(d)} / \beta^{(d)})\vec{B}_{\overline{\mu}} - h$. -/
noncomputable def vecResidF (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (h : ℝ → Fin T → ℂ)
    (lam : ℝ) : Fin T → ℂ :=
  (gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam / gmBeta d s lam) •
      antiCausalVecSeries (gmCoeffTransform d s μ a) lam - h lam
/-- Definitional unfolding of `vecResidF`. -/
lemma vecResidF_def (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (h : ℝ → Fin T → ℂ) :
    vecResidF d s μ a h = fun lam ↦
      (gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam / gmBeta d s lam) •
        antiCausalVecSeries (gmCoeffTransform d s μ a) lam - h lam := by rfl
/-- Pointwise evaluation of `vecResidF`. -/
@[simp] lemma vecResidF_apply (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (h : ℝ → Fin T → ℂ)
    (lam : ℝ) : vecResidF d s μ a h lam =
      (gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam / gmBeta d s lam) •
        antiCausalVecSeries (gmCoeffTransform d s μ a) lam - h lam := by rfl

/-- Noise residual vector $\beta^{(d)}(i\lambda)\vec{r}_f(h)(\lambda) - \vec{A}(e^{i\lambda})$. -/
noncomputable def vecResidG (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (h : ℝ → Fin T → ℂ)
    (lam : ℝ) : Fin T → ℂ :=
  gmBeta d s lam • vecResidF d s μ a h lam - antiCausalVecSeries a lam
/-- Definitional unfolding of `vecResidG`. -/
lemma vecResidG_def (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (h : ℝ → Fin T → ℂ) :
    vecResidG d s μ a h =
      fun lam ↦ gmBeta d s lam • vecResidF d s μ a h lam - antiCausalVecSeries a lam := by rfl
/-- Pointwise evaluation of `vecResidG`. -/
@[simp] lemma vecResidG_apply (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (h : ℝ → Fin T → ℂ)
    (lam : ℝ) : vecResidG d s μ a h lam =
      gmBeta d s lam • vecResidF d s μ a h lam - antiCausalVecSeries a lam := by rfl

/-- Pointwise spectral MSE integrand for $\Delta(h; f, g)$. -/
noncomputable def minimaxMSEIntegrand (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (h : ℝ → Fin T → ℂ)
    (f g : ℝ → Matrix (Fin T) (Fin T) ℂ) (lam : ℝ) : ℝ :=
  (vecResidF d s μ a h lam ⬝ᵥ (f lam *ᵥ star (vecResidF d s μ a h lam))).re +
    (vecResidG d s μ a h lam ⬝ᵥ (g lam *ᵥ star (vecResidG d s μ a h lam))).re
/-- Definitional unfolding of `minimaxMSEIntegrand`. -/
lemma minimaxMSEIntegrand_def (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (h : ℝ → Fin T → ℂ)
    (f g : ℝ → Matrix (Fin T) (Fin T) ℂ) (lam : ℝ) :
    minimaxMSEIntegrand d s μ a h f g lam =
      (vecResidF d s μ a h lam ⬝ᵥ (f lam *ᵥ star (vecResidF d s μ a h lam))).re +
        (vecResidG d s μ a h lam ⬝ᵥ (g lam *ᵥ star (vecResidG d s μ a h lam))).re := by rfl

/-- Spectral mean-square forecasting error functional $\Delta(h; f, g)$ on $[-\pi, \pi]$. -/
noncomputable def minimaxMSE (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (h : ℝ → Fin T → ℂ)
    (f g : ℝ → Matrix (Fin T) (Fin T) ℂ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, minimaxMSEIntegrand d s μ a h f g lam
/-- Definitional unfolding of `minimaxMSE`. -/
lemma minimaxMSE_def (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (h : ℝ → Fin T → ℂ)
    (f g : ℝ → Matrix (Fin T) (Fin T) ℂ) :
    minimaxMSE d s μ a h f g =
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, minimaxMSEIntegrand d s μ a h f g lam := by
  rfl

private lemma quad_re_nonneg_of_posSemidef {M : Matrix (Fin T) (Fin T) ℂ} (hM : M.PosSemidef)
    (v : Fin T → ℂ) : 0 ≤ (v ⬝ᵥ (M *ᵥ star v)).re := by
  have hq := hM.dotProduct_mulVec_nonneg (star v); rw [star_star] at hq
  exact (Complex.nonneg_iff.mp hq).1

private lemma quad_eq_trace_vecMulVec (M : Matrix (Fin T) (Fin T) ℂ) (v : Fin T → ℂ) :
    v ⬝ᵥ (M *ᵥ star v) = (Matrix.vecMulVec (star v) v * M).trace := by
  simp only [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma intervalIntegral_eq_integral_spectralBaseMeasure (φ : ℝ → ℝ) :
    (2 * Real.pi)⁻¹ * (∫ lam in (-Real.pi)..Real.pi, φ lam) =
      ∫ lam, φ lam ∂spectralBaseMeasure := by
  rw [spectralBaseMeasure_def, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (by positivity)), smul_eq_mul,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Icc_eq_integral_Ioc]

private lemma ae_spectralBaseMeasure_of_Icc {P : ℝ → Prop}
    (h : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), P lam) :
    ∀ᵐ lam ∂spectralBaseMeasure, P lam := by
  rw [spectralBaseMeasure_def, ae_iff, smul_apply, smul_eq_mul, ae_iff.mp h, mul_zero]

private lemma integrable_sb_of_ii {φ : ℝ → ℝ}
    (h : IntervalIntegrable φ volume (-Real.pi) Real.pi) : Integrable φ spectralBaseMeasure := by
  rw [spectralBaseMeasure_def]
  exact ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [Real.pi_pos])).mp
    h).smul_measure ENNReal.ofReal_ne_top

/-- Nonnegativity $\Delta(h; f, g) \ge 0$ whenever $f, g \succeq 0$ a.e. on $[-\pi, \pi]$. -/
theorem minimaxMSE_nonneg (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (h : ℝ → Fin T → ℂ)
    {f g : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hf : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (f lam).PosSemidef)
    (hg : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (g lam).PosSemidef) :
    0 ≤ minimaxMSE d s μ a h f g := by
  rw [minimaxMSE_def, intervalIntegral_eq_integral_spectralBaseMeasure]
  refine integral_nonneg_of_ae (ae_spectralBaseMeasure_of_Icc
    ((hf.and hg).mono fun lam ⟨h1, h2⟩ ↦ ?_))
  exact add_nonneg (quad_re_nonneg_of_posSemidef h1 _) (quad_re_nonneg_of_posSemidef h2 _)

/-- Additivity of $\Delta(h; f, g)$ in the density pair $(f, g)$. -/
theorem minimaxMSE_add (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (h : ℝ → Fin T → ℂ)
    {f₁ f₂ g₁ g₂ : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (h₁ : IntervalIntegrable (minimaxMSEIntegrand d s μ a h f₁ g₁) volume (-Real.pi) Real.pi)
    (h₂ : IntervalIntegrable (minimaxMSEIntegrand d s μ a h f₂ g₂) volume (-Real.pi) Real.pi) :
    minimaxMSE d s μ a h (f₁ + f₂) (g₁ + g₂) =
      minimaxMSE d s μ a h f₁ g₁ + minimaxMSE d s μ a h f₂ g₂ := by
  rw [minimaxMSE_def, minimaxMSE_def, minimaxMSE_def, ← mul_add,
    ← intervalIntegral.integral_add h₁ h₂]
  refine congrArg ((2 * Real.pi)⁻¹ * ·) (intervalIntegral.integral_congr fun lam _ ↦ ?_)
  simp only [minimaxMSEIntegrand_def, Pi.add_apply, Matrix.add_mulVec, dotProduct_add,
    Complex.add_re]; ring

/-- Real homogeneity $\Delta(h; c f, c g) = c\,\Delta(h; f, g)$ for $c \in \mathbb{R}$. -/
theorem minimaxMSE_smul (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (h : ℝ → Fin T → ℂ) (c : ℝ)
    (f g : ℝ → Matrix (Fin T) (Fin T) ℂ) :
    minimaxMSE d s μ a h (fun lam ↦ (c : ℂ) • f lam) (fun lam ↦ (c : ℂ) • g lam) =
      c * minimaxMSE d s μ a h f g := by
  rw [minimaxMSE_def, minimaxMSE_def]
  have heq : minimaxMSEIntegrand d s μ a h (fun l ↦ (c : ℂ) • f l) (fun l ↦ (c : ℂ) • g l) =
      fun lam ↦ c * minimaxMSEIntegrand d s μ a h f g lam := funext fun lam ↦ by
    simp only [minimaxMSEIntegrand_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.re_ofReal_mul]; ring
  rw [heq, intervalIntegral.integral_const_mul]; ring

/-- Linearity of $\Delta(h; f, g)$ under real linear/convex combinations of density pairs. -/
theorem minimaxMSE_convexComb (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (h : ℝ → Fin T → ℂ)
    (α β : ℝ) {f₁ f₂ g₁ g₂ : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (h₁ : IntervalIntegrable (minimaxMSEIntegrand d s μ a h f₁ g₁) volume (-Real.pi) Real.pi)
    (h₂ : IntervalIntegrable (minimaxMSEIntegrand d s μ a h f₂ g₂) volume (-Real.pi) Real.pi) :
    minimaxMSE d s μ a h (fun lam ↦ (α : ℂ) • f₁ lam + (β : ℂ) • f₂ lam)
        (fun lam ↦ (α : ℂ) • g₁ lam + (β : ℂ) • g₂ lam) =
      α * minimaxMSE d s μ a h f₁ g₁ + β * minimaxMSE d s μ a h f₂ g₂ := by
  have hsc : ∀ (c : ℝ) {f' g' : ℝ → Matrix (Fin T) (Fin T) ℂ},
      IntervalIntegrable (minimaxMSEIntegrand d s μ a h f' g') volume (-Real.pi) Real.pi →
      IntervalIntegrable (minimaxMSEIntegrand d s μ a h
        (fun l ↦ (c : ℂ) • f' l) (fun l ↦ (c : ℂ) • g' l)) volume (-Real.pi) Real.pi :=
    fun c _ _ hi ↦ (hi.const_mul c).congr fun lam _ ↦ by
      simp only [minimaxMSEIntegrand_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        Complex.re_ofReal_mul]; ring
  change minimaxMSE d s μ a h ((fun l ↦ (α : ℂ) • f₁ l) + (fun l ↦ (β : ℂ) • f₂ l))
      ((fun l ↦ (α : ℂ) • g₁ l) + (fun l ↦ (β : ℂ) • g₂ l)) = _
  rw [minimaxMSE_add d s μ a h (hsc α h₁) (hsc β h₂), minimaxMSE_smul, minimaxMSE_smul]

/-- Trace-integral identity for $\Delta(h; f, g)$ via rank-one Hermitian weight matrices. -/
theorem minimaxMSE_eq_trace_integral (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (h : ℝ → Fin T → ℂ)
    (f g : ℝ → Matrix (Fin T) (Fin T) ℂ) :
    minimaxMSE d s μ a h f g = (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
      ((Matrix.vecMulVec (star (vecResidF d s μ a h lam))
          (vecResidF d s μ a h lam) * f lam).trace.re +
        (Matrix.vecMulVec (star (vecResidG d s μ a h lam))
          (vecResidG d s μ a h lam) * g lam).trace.re) := by
  rw [minimaxMSE_def]
  refine congrArg ((2 * Real.pi)⁻¹ * ·) (intervalIntegral.integral_congr fun lam _ ↦ ?_)
  rw [minimaxMSEIntegrand_def, quad_eq_trace_vecMulVec, quad_eq_trace_vecMulVec]

/-- Past spectral basis generator $e^{-i\lambda(k+1)}(\chi_{\overline{\mu}}^{(d)} / \beta^{(d)})
\vec{\delta}_l$ (Section 3.1, L683). -/
noncomputable def pastSpectralGen (d s μ : Fin r → ℕ) (k : ℕ) (l : Fin T) (lam : ℝ) :
    Fin T → ℂ :=
  Pi.single l (Complex.exp (-Complex.I * (lam : ℂ) * ((k + 1 : ℕ) : ℂ)) *
    (gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam / gmBeta d s lam))
/-- Definitional unfolding of `pastSpectralGen`. -/
lemma pastSpectralGen_def (d s μ : Fin r → ℕ) (k : ℕ) (l : Fin T) (lam : ℝ) :
    pastSpectralGen d s μ k l lam =
      Pi.single l (Complex.exp (-Complex.I * (lam : ℂ) * ((k + 1 : ℕ) : ℂ)) *
        (gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam / gmBeta d s lam)) := by rfl

/-- Membership $h \in L_2^{0-}(f(\lambda) + |\beta^{(d)}(i\lambda)|^2 g(\lambda))$. -/
def InPastSpectralSubspace (d s μ : Fin r → ℕ) (f g : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (h : ℝ → Fin T → ℂ) : Prop :=
  let p := combinedSpectralDensity d s f g
  ∃ hmem : MemLp (spectralSqrtApply p h) 2 spectralBaseMeasure,
    hmem.toLp (spectralSqrtApply p h) ∈
      (Submodule.span ℂ {u : Lp (EuclideanSpace ℂ (Fin T)) 2 spectralBaseMeasure |
        ∃ (k : ℕ) (l : Fin T)
          (hm : MemLp (spectralSqrtApply p (pastSpectralGen d s μ k l)) 2 spectralBaseMeasure),
          u = hm.toLp (spectralSqrtApply p (pastSpectralGen d s μ k l))}).topologicalClosure
/-- Unfolding of `InPastSpectralSubspace`. -/
lemma inPastSpectralSubspace_iff (d s μ : Fin r → ℕ) (f g : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (h : ℝ → Fin T → ℂ) :
    InPastSpectralSubspace d s μ f g h ↔
      let p := combinedSpectralDensity d s f g
      ∃ hmem : MemLp (spectralSqrtApply p h) 2 spectralBaseMeasure,
        hmem.toLp (spectralSqrtApply p h) ∈
          (Submodule.span ℂ {u : Lp (EuclideanSpace ℂ (Fin T)) 2 spectralBaseMeasure |
            ∃ (k : ℕ) (l : Fin T)
              (hm : MemLp (spectralSqrtApply p (pastSpectralGen d s μ k l)) 2 spectralBaseMeasure),
              u = hm.toLp (spectralSqrtApply p (pastSpectralGen d s μ k l))}).topologicalClosure :=
  Iff.rfl

private lemma spectralSqrtApply_add (p : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (h₁ h₂ : ℝ → Fin T → ℂ) (lam : ℝ) :
    spectralSqrtApply p (h₁ + h₂) lam =
      spectralSqrtApply p h₁ lam + spectralSqrtApply p h₂ lam := by
  ext i; simp [spectralSqrtApply_def, Matrix.mulVec_add]

private lemma spectralSqrtApply_smul (p : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (c : ℂ) (h : ℝ → Fin T → ℂ) (lam : ℝ) :
    spectralSqrtApply p (c • h) lam = c • spectralSqrtApply p h lam := by
  ext i; simp [spectralSqrtApply_def, Matrix.mulVec_smul]

/-- The zero spectral characteristic belongs to every past spectral subspace $L_2^{0-}$. -/
theorem inPastSpectralSubspace_zero (d s μ : Fin r → ℕ) (f g : ℝ → Matrix (Fin T) (Fin T) ℂ) :
    InPastSpectralSubspace d s μ f g 0 := by
  let p := combinedSpectralDensity d s f g
  have hz : spectralSqrtApply p 0 = 0 := funext (spectralSqrtApply_zero p)
  have hm : MemLp (spectralSqrtApply p 0) 2 spectralBaseMeasure := by rw [hz]; exact MemLp.zero
  refine ⟨hm, ?_⟩
  have hto : hm.toLp _ = 0 := Lp.ext <| by
    filter_upwards [hm.coeFn_toLp, Lp.coeFn_zero (EuclideanSpace ℂ (Fin T)) 2 spectralBaseMeasure]
      with lam h1 h2; rw [h1, h2, hz]
  rw [hto]; exact Submodule.zero_mem _

/-- Closure of `InPastSpectralSubspace` under addition. -/
theorem InPastSpectralSubspace.add {d s μ : Fin r → ℕ} {f g : ℝ → Matrix (Fin T) (Fin T) ℂ}
    {h₁ h₂ : ℝ → Fin T → ℂ} (hh₁ : InPastSpectralSubspace d s μ f g h₁)
    (hh₂ : InPastSpectralSubspace d s μ f g h₂) : InPastSpectralSubspace d s μ f g (h₁ + h₂) := by
  obtain ⟨m₁, hm₁⟩ := hh₁; obtain ⟨m₂, hm₂⟩ := hh₂
  have heq : spectralSqrtApply (combinedSpectralDensity d s f g) (h₁ + h₂) =
      spectralSqrtApply (combinedSpectralDensity d s f g) h₁ +
        spectralSqrtApply (combinedSpectralDensity d s f g) h₂ :=
    funext (spectralSqrtApply_add _ h₁ h₂)
  have m₁₂ : MemLp (spectralSqrtApply (combinedSpectralDensity d s f g) (h₁ + h₂))
      2 spectralBaseMeasure := by rw [heq]; exact m₁.add m₂
  refine ⟨m₁₂, ?_⟩
  have hto : m₁₂.toLp _ = m₁.toLp _ + m₂.toLp _ := Lp.ext <| by
    filter_upwards [m₁₂.coeFn_toLp, Lp.coeFn_add (m₁.toLp _) (m₂.toLp _),
      m₁.coeFn_toLp, m₂.coeFn_toLp] with lam h0 ha h1 h2
    rw [h0, ha, Pi.add_apply, h1, h2, heq, Pi.add_apply]
  rw [hto]; exact Submodule.add_mem _ hm₁ hm₂

/-- Closure of `InPastSpectralSubspace` under complex scalar multiplication. -/
theorem InPastSpectralSubspace.smul {d s μ : Fin r → ℕ} {f g : ℝ → Matrix (Fin T) (Fin T) ℂ}
    {h : ℝ → Fin T → ℂ} (hh : InPastSpectralSubspace d s μ f g h) (c : ℂ) :
    InPastSpectralSubspace d s μ f g (c • h) := by
  obtain ⟨m, hm⟩ := hh
  have heq : spectralSqrtApply (combinedSpectralDensity d s f g) (c • h) =
      c • spectralSqrtApply (combinedSpectralDensity d s f g) h :=
    funext (spectralSqrtApply_smul _ c h)
  have mc : MemLp (spectralSqrtApply (combinedSpectralDensity d s f g) (c • h))
      2 spectralBaseMeasure := by rw [heq]; exact m.const_smul c
  refine ⟨mc, ?_⟩
  have hto : mc.toLp _ = c • m.toLp _ := Lp.ext <| by
    filter_upwards [mc.coeFn_toLp, Lp.coeFn_smul c (m.toLp _), m.coeFn_toLp] with lam h0 hs h1
    rw [h0, hs, Pi.smul_apply, h1, heq, Pi.smul_apply]
  rw [hto]; exact Submodule.smul_mem _ c hm

/-- Closure of `InPastSpectralSubspace` under subtraction. -/
theorem InPastSpectralSubspace.sub {d s μ : Fin r → ℕ} {f g : ℝ → Matrix (Fin T) (Fin T) ℂ}
    {h₁ h₂ : ℝ → Fin T → ℂ} (hh₁ : InPastSpectralSubspace d s μ f g h₁)
    (hh₂ : InPastSpectralSubspace d s μ f g h₂) : InPastSpectralSubspace d s μ f g (h₁ - h₂) := by
  rw [sub_eq_add_neg, show -h₂ = (-1 : ℂ) • h₂ by funext lam p; simp]
  exact hh₁.add (InPastSpectralSubspace.smul hh₂ (-1))

/-- Admissible spectral characteristics
$H_{\mathcal{D}} = \bigcap_{(f,g)\in\mathcal{D}} L_2^{0-}$. -/
def AdmissibleSpectralChars (d s μ : Fin r → ℕ)
    (Df Dg : Set (ℝ → Matrix (Fin T) (Fin T) ℂ)) : Set (ℝ → Fin T → ℂ) :=
  {h | ∀ f ∈ Df, ∀ g ∈ Dg, InPastSpectralSubspace d s μ f g h}
/-- Membership characterization for `AdmissibleSpectralChars`. -/
@[simp] lemma mem_admissibleSpectralChars_iff (d s μ : Fin r → ℕ)
    (Df Dg : Set (ℝ → Matrix (Fin T) (Fin T) ℂ)) (h : ℝ → Fin T → ℂ) :
    h ∈ AdmissibleSpectralChars d s μ Df Dg ↔
      ∀ f ∈ Df, ∀ g ∈ Dg, InPastSpectralSubspace d s μ f g h := by rfl

/-- Optimality of $h_0 \in L_2^{0-}(f + |\beta^{(d)}|^2 g)$ minimizing $\Delta(h; f, g)$. -/
def IsOptimalSpectralChar (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ)
    (f g : ℝ → Matrix (Fin T) (Fin T) ℂ) (h₀ : ℝ → Fin T → ℂ) : Prop :=
  InPastSpectralSubspace d s μ f g h₀ ∧
    ∀ h, InPastSpectralSubspace d s μ f g h →
      minimaxMSE d s μ a h₀ f g ≤ minimaxMSE d s μ a h f g
/-- Unfolding of `IsOptimalSpectralChar`. -/
lemma isOptimalSpectralChar_iff (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ)
    (f g : ℝ → Matrix (Fin T) (Fin T) ℂ) (h₀ : ℝ → Fin T → ℂ) :
    IsOptimalSpectralChar d s μ a f g h₀ ↔
      InPastSpectralSubspace d s μ f g h₀ ∧
        ∀ h, InPastSpectralSubspace d s μ f g h →
          minimaxMSE d s μ a h₀ f g ≤ minimaxMSE d s μ a h f g := by rfl

end MSEFunctional

/-! ### Section 2: Least Favorable Densities, Minimax-Robustness, and Saddle Points -/

section MinimaxSaddlePoint
variable {r T : ℕ}

/-- Least favorable spectral densities $(f^0, g^0) \in \mathcal{D}_f \times \mathcal{D}_g$
(Section 4, L1997--2007). -/
def IsLeastFavorable (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ)
    (Df Dg : Set (ℝ → Matrix (Fin T) (Fin T) ℂ))
    (hOpt : (ℝ → Matrix (Fin T) (Fin T) ℂ) → (ℝ → Matrix (Fin T) (Fin T) ℂ) → (ℝ → Fin T → ℂ))
    (f₀ g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) : Prop :=
  f₀ ∈ Df ∧ g₀ ∈ Dg ∧
    ∀ f ∈ Df, ∀ g ∈ Dg, minimaxMSE d s μ a (hOpt f g) f g ≤ minimaxMSE d s μ a (hOpt f₀ g₀) f₀ g₀
/-- Unfolding of `IsLeastFavorable`. -/
lemma isLeastFavorable_iff (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ)
    (Df Dg : Set (ℝ → Matrix (Fin T) (Fin T) ℂ))
    (hOpt : (ℝ → Matrix (Fin T) (Fin T) ℂ) → (ℝ → Matrix (Fin T) (Fin T) ℂ) → (ℝ → Fin T → ℂ))
    (f₀ g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) :
    IsLeastFavorable d s μ a Df Dg hOpt f₀ g₀ ↔
      f₀ ∈ Df ∧ g₀ ∈ Dg ∧ ∀ f ∈ Df, ∀ g ∈ Dg,
        minimaxMSE d s μ a (hOpt f g) f g ≤ minimaxMSE d s μ a (hOpt f₀ g₀) f₀ g₀ := by rfl

/-- Worst-case mean-square error $\sup_{(f, g) \in \mathcal{D}_f \times \mathcal{D}_g}
\Delta(h; f, g)$. -/
noncomputable def worstCaseMSE (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ)
    (Df Dg : Set (ℝ → Matrix (Fin T) (Fin T) ℂ)) (h : ℝ → Fin T → ℂ) : ℝ :=
  sSup {x : ℝ | ∃ f ∈ Df, ∃ g ∈ Dg, x = minimaxMSE d s μ a h f g}
/-- Definitional unfolding of `worstCaseMSE`. -/
lemma worstCaseMSE_def (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ)
    (Df Dg : Set (ℝ → Matrix (Fin T) (Fin T) ℂ)) (h : ℝ → Fin T → ℂ) :
    worstCaseMSE d s μ a Df Dg h =
      sSup {x : ℝ | ∃ f ∈ Df, ∃ g ∈ Dg, x = minimaxMSE d s μ a h f g} := by rfl

/-- Minimax-robust spectral characteristic $h^0 \in H_{\mathcal{D}}$ minimizing the worst-case MSE
(Section 4, L2009--2017), guarded against unbounded `sSup` totalization. -/
def IsMinimaxRobust (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ)
    (Df Dg : Set (ℝ → Matrix (Fin T) (Fin T) ℂ)) (h₀ : ℝ → Fin T → ℂ) : Prop :=
  h₀ ∈ AdmissibleSpectralChars d s μ Df Dg ∧
    BddAbove {x : ℝ | ∃ f ∈ Df, ∃ g ∈ Dg, x = minimaxMSE d s μ a h₀ f g} ∧
    ∀ h ∈ AdmissibleSpectralChars d s μ Df Dg, ∀ M : ℝ,
      (∀ f ∈ Df, ∀ g ∈ Dg, minimaxMSE d s μ a h f g ≤ M) →
        worstCaseMSE d s μ a Df Dg h₀ ≤ M
/-- Unfolding of `IsMinimaxRobust`. -/
lemma isMinimaxRobust_iff (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ)
    (Df Dg : Set (ℝ → Matrix (Fin T) (Fin T) ℂ)) (h₀ : ℝ → Fin T → ℂ) :
    IsMinimaxRobust d s μ a Df Dg h₀ ↔
      h₀ ∈ AdmissibleSpectralChars d s μ Df Dg ∧
        BddAbove {x : ℝ | ∃ f ∈ Df, ∃ g ∈ Dg, x = minimaxMSE d s μ a h₀ f g} ∧
        ∀ h ∈ AdmissibleSpectralChars d s μ Df Dg, ∀ M : ℝ,
          (∀ f ∈ Df, ∀ g ∈ Dg, minimaxMSE d s μ a h f g ≤ M) →
            worstCaseMSE d s μ a Df Dg h₀ ≤ M := by rfl

/-- Saddle-point condition $\Delta(h^0; f, g) \le \Delta(h^0; f^0, g^0) \le \Delta(h; f^0, g^0)$
(Section 4, L2134--2137). -/
def IsSaddlePoint (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ)
    (Df Dg : Set (ℝ → Matrix (Fin T) (Fin T) ℂ))
    (h₀ : ℝ → Fin T → ℂ) (f₀ g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) : Prop :=
  h₀ ∈ AdmissibleSpectralChars d s μ Df Dg ∧ f₀ ∈ Df ∧ g₀ ∈ Dg ∧
    (∀ h ∈ AdmissibleSpectralChars d s μ Df Dg,
      minimaxMSE d s μ a h₀ f₀ g₀ ≤ minimaxMSE d s μ a h f₀ g₀) ∧
    (∀ f ∈ Df, ∀ g ∈ Dg, minimaxMSE d s μ a h₀ f g ≤ minimaxMSE d s μ a h₀ f₀ g₀)
/-- Unfolding of `IsSaddlePoint`. -/
lemma isSaddlePoint_iff (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ)
    (Df Dg : Set (ℝ → Matrix (Fin T) (Fin T) ℂ))
    (h₀ : ℝ → Fin T → ℂ) (f₀ g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) :
    IsSaddlePoint d s μ a Df Dg h₀ f₀ g₀ ↔
      h₀ ∈ AdmissibleSpectralChars d s μ Df Dg ∧ f₀ ∈ Df ∧ g₀ ∈ Dg ∧
        (∀ h ∈ AdmissibleSpectralChars d s μ Df Dg,
          minimaxMSE d s μ a h₀ f₀ g₀ ≤ minimaxMSE d s μ a h f₀ g₀) ∧
        (∀ f ∈ Df, ∀ g ∈ Dg, minimaxMSE d s μ a h₀ f g ≤ minimaxMSE d s μ a h₀ f₀ g₀) := by rfl

/-- Any saddle point $(h^0, f^0, g^0)$ yields least favorable densities $(f^0, g^0)$ and a
minimax-robust spectral characteristic $h^0$ with worst-case MSE $\Delta(h^0; f^0, g^0)$. -/
theorem isSaddlePoint_implies_leastFavorable_and_minimaxRobust
    {d s μ : Fin r → ℕ} {a : ℕ → Fin T → ℂ} {Df Dg : Set (ℝ → Matrix (Fin T) (Fin T) ℂ)}
    {hOpt : (ℝ → Matrix (Fin T) (Fin T) ℂ) → (ℝ → Matrix (Fin T) (Fin T) ℂ) → (ℝ → Fin T → ℂ)}
    {h₀ : ℝ → Fin T → ℂ} {f₀ g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hsaddle : IsSaddlePoint d s μ a Df Dg h₀ f₀ g₀)
    (hOpt_opt : ∀ f ∈ Df, ∀ g ∈ Dg, IsOptimalSpectralChar d s μ a f g (hOpt f g))
    (hOpt_mem : hOpt f₀ g₀ ∈ AdmissibleSpectralChars d s μ Df Dg) :
    IsLeastFavorable d s μ a Df Dg hOpt f₀ g₀ ∧ IsMinimaxRobust d s μ a Df Dg h₀ ∧
      worstCaseMSE d s μ a Df Dg h₀ = minimaxMSE d s μ a h₀ f₀ g₀ := by
  obtain ⟨hh₀, hf₀, hg₀, hleft, hright⟩ := hsaddle
  have hS_ne : {x : ℝ | ∃ f ∈ Df, ∃ g ∈ Dg, x = minimaxMSE d s μ a h₀ f g}.Nonempty :=
    ⟨minimaxMSE d s μ a h₀ f₀ g₀, f₀, hf₀, g₀, hg₀, rfl⟩
  have hS_bdd : BddAbove {x : ℝ | ∃ f ∈ Df, ∃ g ∈ Dg, x = minimaxMSE d s μ a h₀ f g} :=
    ⟨minimaxMSE d s μ a h₀ f₀ g₀, fun _ ⟨f, hf, g, hg, hx⟩ ↦ hx ▸ hright f hf g hg⟩
  have hwc : worstCaseMSE d s μ a Df Dg h₀ = minimaxMSE d s μ a h₀ f₀ g₀ :=
    le_antisymm (csSup_le hS_ne fun _ ⟨f, hf, g, hg, hx⟩ ↦ hx ▸ hright f hf g hg)
      (le_csSup hS_bdd ⟨f₀, hf₀, g₀, hg₀, rfl⟩)
  refine ⟨⟨hf₀, hg₀, fun f hf g hg ↦ ?_⟩, ⟨hh₀, hS_bdd, fun h hh M hM ↦ ?_⟩, hwc⟩
  · calc minimaxMSE d s μ a (hOpt f g) f g
        ≤ minimaxMSE d s μ a h₀ f g := (hOpt_opt f hf g hg).2 h₀ (hh₀ f hf g hg)
      _ ≤ minimaxMSE d s μ a h₀ f₀ g₀ := hright f hf g hg
      _ ≤ minimaxMSE d s μ a (hOpt f₀ g₀) f₀ g₀ := hleft (hOpt f₀ g₀) hOpt_mem
  · rw [hwc]; exact (hleft h hh).trans (hM f₀ hf₀ g₀ hg₀)

section ConvexConverseHelpers
open scoped MatrixOrder Matrix.Norms.L2Operator

private lemma posSemidef_combined {d s : Fin r → ℕ} {f g : ℝ → Matrix (Fin T) (Fin T) ℂ}
    {lam : ℝ} (hf : (f lam).PosSemidef) (hg : (g lam).PosSemidef) :
    (combinedSpectralDensity d s f g lam).PosSemidef := by
  rw [combinedSpectralDensity_apply, Complex.coe_smul]; exact hf.add (hg.smul (sq_nonneg _))

private lemma spectralSqrtApply_norm_sq_combined {d s : Fin r → ℕ}
    {f g : ℝ → Matrix (Fin T) (Fin T) ℂ} {lam : ℝ}
    (hf : (f lam).PosSemidef) (hg : (g lam).PosSemidef) (v : ℝ → Fin T → ℂ) :
    ‖spectralSqrtApply (combinedSpectralDensity d s f g) v lam‖ ^ 2 =
      (v lam ⬝ᵥ (f lam *ᵥ star (v lam))).re +
        ((gmBeta d s lam • v lam) ⬝ᵥ (g lam *ᵥ star (gmBeta d s lam • v lam))).re := by
  rw [spectralSqrtApply_norm_sq (posSemidef_combined hf hg) v]
  have hdot : ∑ i : Fin T, ∑ j : Fin T,
      star (v lam j) * combinedSpectralDensity d s f g lam i j * v lam i =
      v lam ⬝ᵥ (f lam *ᵥ star (v lam)) +
        (gmBeta d s lam • v lam) ⬝ᵥ (g lam *ᵥ star (gmBeta d s lam • v lam)) := by
    simp only [combinedSpectralDensity_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      dotProduct, Matrix.mulVec, Pi.star_apply, Pi.smul_apply, star_mul', Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [show ((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ) = gmBeta d s lam * star (gmBeta d s lam) by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]]; ring
  rw [hdot, Complex.add_re]

private lemma measurable_matrix_inv : Measurable (fun M : Matrix (Fin T) (Fin T) ℂ ↦ M⁻¹) := by
  rw [show (fun M : Matrix (Fin T) (Fin T) ℂ ↦ M⁻¹) = fun M ↦ (M.det)⁻¹ • M.adjugate from
    funext fun M ↦ by rw [Matrix.inv_def, Ring.inverse_eq_inv']]
  have hadj : Continuous (Matrix.adjugate : Matrix (Fin T) (Fin T) ℂ → Matrix (Fin T) (Fin T) ℂ) :=
    continuous_matrix fun i j ↦ by
      simp only [Matrix.adjugate_apply]
      exact (Continuous.matrix_det (continuous_matrix fun a b ↦ by
        simp only [Matrix.updateRow_apply]; split_ifs
        · exact continuous_const
        · exact (continuous_apply b).comp (continuous_apply a)))
  exact (measurable_inv.comp (Continuous.matrix_det continuous_id).measurable).smul hadj.measurable

private lemma aestronglyMeasurable_matrix_sqrt_local {p : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hp : AEMeasurable p spectralBaseMeasure) :
    AEStronglyMeasurable (fun lam ↦ CFC.sqrt (p lam)) spectralBaseMeasure := by
  let : NormedSpace ℝ (Matrix (Fin T) (Fin T) ℂ) :=
    NormedSpace.restrictScalars ℝ ℂ (Matrix (Fin T) (Fin T) ℂ)
  exact (CFC.measurable_sqrt.comp_aemeasurable hp).aestronglyMeasurable

private lemma isUnit_det_sqrt_transpose {M : Matrix (Fin T) (Fin T) ℂ} (hM : M.PosDef) :
    IsUnit (CFC.sqrt M)ᵀ.det := by
  have hsq : CFC.sqrt M * CFC.sqrt M = M :=
    CFC.sqrt_mul_sqrt_self M (Matrix.nonneg_iff_posSemidef.mpr hM.posSemidef)
  have hMne : M.det ≠ 0 := fun h0 ↦ by
    have hu := hM.isUnit.map Matrix.detMonoidHom
    rw [Matrix.coe_detMonoidHom, h0] at hu; exact not_isUnit_zero hu
  rw [Matrix.det_transpose]
  exact isUnit_iff_ne_zero.mpr fun h0 ↦ hMne (by rw [← hsq, Matrix.det_mul, h0, zero_mul])

private lemma aestronglyMeasurable_of_memLp_sqrt_posDef {p : ℝ → Matrix (Fin T) (Fin T) ℂ}
    {h : ℝ → Fin T → ℂ} (hp_meas : AEMeasurable p spectralBaseMeasure)
    (hp_pd : ∀ᵐ lam ∂spectralBaseMeasure, (p lam).PosDef)
    (hmem : MemLp (spectralSqrtApply p h) 2 spectralBaseMeasure) :
    AEStronglyMeasurable h spectralBaseMeasure := by
  have htr : Continuous (Matrix.transpose : Matrix (Fin T) (Fin T) ℂ → Matrix (Fin T) (Fin T) ℂ) :=
    continuous_matrix fun i j ↦ (continuous_apply i).comp (continuous_apply j)
  have hinv := measurable_matrix_inv.comp_aemeasurable
    (htr.measurable.comp_aemeasurable (aestronglyMeasurable_matrix_sqrt_local hp_meas).aemeasurable)
  have hmv : Continuous (fun q : Matrix (Fin T) (Fin T) ℂ × (Fin T → ℂ) ↦ q.1 *ᵥ q.2) :=
    continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun j _ ↦
      ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst)).mul
        ((continuous_apply j).comp continuous_snd)
  refine (hmv.measurable.comp_aemeasurable (hinv.prodMk
    ((PiLp.continuous_ofLp 2 (fun _ : Fin T ↦ ℂ)).measurable.comp_aemeasurable
      hmem.aestronglyMeasurable.aemeasurable))).aestronglyMeasurable.congr
        (hp_pd.mono fun lam hpd ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [spectralSqrtApply_def, WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_det_sqrt_transpose hpd), Matrix.one_mulVec]

private lemma aestronglyMeasurable_spectralSqrtApply {p : ℝ → Matrix (Fin T) (Fin T) ℂ}
    {h : ℝ → Fin T → ℂ} (hp_meas : AEMeasurable p spectralBaseMeasure)
    (hh_meas : AEStronglyMeasurable h spectralBaseMeasure) :
    AEStronglyMeasurable (spectralSqrtApply p h) spectralBaseMeasure := by
  have hmv : Continuous (fun q : Matrix (Fin T) (Fin T) ℂ × (Fin T → ℂ) ↦ q.1ᵀ *ᵥ q.2) :=
    continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun j _ ↦
      (Continuous.comp (f := fun q : Matrix (Fin T) (Fin T) ℂ × (Fin T → ℂ) ↦ q.1 j)
        (g := fun v : Fin T → ℂ ↦ v i) (continuous_apply i)
        ((continuous_apply j).comp continuous_fst)).mul ((continuous_apply j).comp continuous_snd)
  rw [show spectralSqrtApply p h = fun x ↦ WithLp.toLp 2 ((CFC.sqrt (p x))ᵀ *ᵥ h x) from
    funext fun _ ↦ spectralSqrtApply_def ..]
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin T ↦ ℂ)).comp hmv).comp_aestronglyMeasurable
    ((aestronglyMeasurable_matrix_sqrt_local hp_meas).prodMk hh_meas)

private lemma continuous_antiCausalVecSeries_local {m : ℕ} {v : ℕ → Fin m → ℂ}
    (hv : ∀ p, Summable fun k ↦ ‖v k p‖) : Continuous (antiCausalVecSeries v) :=
  continuous_pi fun p ↦ by
    have heq : (fun lam : ℝ ↦ antiCausalVecSeries v lam p) =
        fun lam : ℝ ↦ ∑' k : ℕ, Complex.exp (Complex.I * (lam : ℂ) * (k : ℂ)) * v k p :=
      funext fun lam ↦ by
        rw [antiCausalVecSeries_def]
        exact vec_tsum_entry (fun q ↦ Summable.of_norm <| (hv q).congr fun k ↦ by
          rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_exp,
            show (Complex.I * (lam : ℂ) * (k : ℂ)).re = 0 by simp, Real.exp_zero, one_mul]) p
    rw [heq]; exact continuous_tsum (fun _ ↦ by fun_prop) (hv p) fun k lam ↦ by
      rw [norm_mul, Complex.norm_exp,
        show (Complex.I * (lam : ℂ) * (k : ℂ)).re = 0 by simp, Real.exp_zero, one_mul]

private lemma summable_vec_entry_of_admissible {v : ℕ → Fin T → ℂ}
    (hv : IsAdmissibleForecastCoeff v) (p : Fin T) : Summable fun k ↦ ‖v k p‖ :=
  (isAdmissibleForecastCoeff_iff.mp hv).1.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun k ↦ norm_le_pi_norm (v k) p

private lemma aestronglyMeasurable_minimaxMSEIntegrand {d s μ : Fin r → ℕ} {a : ℕ → Fin T → ℂ}
    (ha : IsAdmissibleForecastCoeff a) (hb : IsAdmissibleForecastCoeff (gmCoeffTransform d s μ a))
    {f g : ℝ → Matrix (Fin T) (Fin T) ℂ} {h : ℝ → Fin T → ℂ}
    (hf_m : AEMeasurable f spectralBaseMeasure) (hg_m : AEMeasurable g spectralBaseMeasure)
    (hh_m : AEStronglyMeasurable h spectralBaseMeasure) :
    AEStronglyMeasurable (minimaxMSEIntegrand d s μ a h f g) spectralBaseMeasure := by
  have hrat : AEMeasurable (fun lam ↦ gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam / gmBeta d s lam)
      spectralBaseMeasure :=
    ((continuous_gmFreqChar d s _).measurable.div (continuous_gmBeta d s).measurable).aemeasurable
  have hrf : AEStronglyMeasurable (vecResidF d s μ a h) spectralBaseMeasure := by
    rw [vecResidF_def]
    exact (hrat.aestronglyMeasurable.smul (continuous_antiCausalVecSeries_local
      (summable_vec_entry_of_admissible hb)).aestronglyMeasurable).sub hh_m
  have hrg : AEStronglyMeasurable (vecResidG d s μ a h) spectralBaseMeasure := by
    rw [vecResidG_def]
    exact ((continuous_gmBeta d s).aestronglyMeasurable.smul hrf).sub
      (continuous_antiCausalVecSeries_local
        (summable_vec_entry_of_admissible ha)).aestronglyMeasurable
  have hq : Continuous (fun p : (Fin T → ℂ) × Matrix (Fin T) (Fin T) ℂ ↦
      (p.1 ⬝ᵥ (p.2 *ᵥ star p.1)).re) :=
    Complex.continuous_re.comp (continuous_finsetSum Finset.univ fun i _ ↦
      ((continuous_apply i).comp continuous_fst).mul (continuous_finsetSum Finset.univ fun j _ ↦
        ((continuous_apply j).comp ((continuous_apply i).comp continuous_snd)).mul
          (continuous_star.comp ((continuous_apply j).comp continuous_fst))))
  exact (hq.comp_aestronglyMeasurable (hrf.prodMk hf_m.aestronglyMeasurable)).add
    (hq.comp_aestronglyMeasurable (hrg.prodMk hg_m.aestronglyMeasurable))

private lemma quad_sub_le_two_mul {M : Matrix (Fin T) (Fin T) ℂ} (hM : M.PosSemidef)
    (u v : Fin T → ℂ) :
    ((u - v) ⬝ᵥ (M *ᵥ star (u - v))).re ≤
      2 * (u ⬝ᵥ (M *ᵥ star u)).re + 2 * (v ⬝ᵥ (M *ᵥ star v)).re := by
  have hadd := quad_re_nonneg_of_posSemidef hM (u + v)
  have hre := congrArg Complex.re (show (u + v) ⬝ᵥ (M *ᵥ star (u + v)) +
      (u - v) ⬝ᵥ (M *ᵥ star (u - v)) =
      2 * (u ⬝ᵥ (M *ᵥ star u)) + 2 * (v ⬝ᵥ (M *ᵥ star v)) by
    simp only [star_add, star_sub, Matrix.mulVec_add, Matrix.mulVec_sub, add_dotProduct,
      sub_dotProduct, dotProduct_add, dotProduct_sub]; ring)
  simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero] at hre
  linarith

private lemma integrable_minimaxMSEIntegrand_of_memLp {d s μ : Fin r → ℕ} {a : ℕ → Fin T → ℂ}
    (ha : IsAdmissibleForecastCoeff a) (hb : IsAdmissibleForecastCoeff (gmCoeffTransform d s μ a))
    {f g : ℝ → Matrix (Fin T) (Fin T) ℂ} {h : ℝ → Fin T → ℂ}
    (hf_psd : ∀ᵐ lam ∂spectralBaseMeasure, (f lam).PosSemidef)
    (hg_psd : ∀ᵐ lam ∂spectralBaseMeasure, (g lam).PosSemidef)
    (hf_m : AEMeasurable f spectralBaseMeasure) (hg_m : AEMeasurable g spectralBaseMeasure)
    (hh_m : AEStronglyMeasurable h spectralBaseMeasure)
    (h0 : IntervalIntegrable (minimaxMSEIntegrand d s μ a 0 f g) volume (-Real.pi) Real.pi)
    (hmem : MemLp (spectralSqrtApply (combinedSpectralDensity d s f g) h) 2 spectralBaseMeasure) :
    IntervalIntegrable (minimaxMSEIntegrand d s μ a h f g) volume (-Real.pi) Real.pi := by
  have hint_sb : Integrable (minimaxMSEIntegrand d s μ a h f g) spectralBaseMeasure := by
    refine (((integrable_sb_of_ii h0).const_mul 2).add (hmem.norm.integrable_sq.const_mul 2)).mono'
      (aestronglyMeasurable_minimaxMSEIntegrand ha hb hf_m hg_m hh_m) ?_
    filter_upwards [hf_psd, hg_psd] with lam hf hg
    have hnn : 0 ≤ minimaxMSEIntegrand d s μ a h f g lam := by
      rw [minimaxMSEIntegrand_def]
      exact add_nonneg (quad_re_nonneg_of_posSemidef hf _) (quad_re_nonneg_of_posSemidef hg _)
    rw [Real.norm_of_nonneg hnn]
    have hrf : vecResidF d s μ a h lam = vecResidF d s μ a 0 lam - h lam := by
      simp [vecResidF_apply]
    have hrg : vecResidG d s μ a h lam = vecResidG d s μ a 0 lam - gmBeta d s lam • h lam := by
      rw [vecResidG_apply, vecResidG_apply, hrf, smul_sub]; abel
    have h1 := quad_sub_le_two_mul hf (vecResidF d s μ a 0 lam) (h lam)
    have h2 := quad_sub_le_two_mul hg (vecResidG d s μ a 0 lam) (gmBeta d s lam • h lam)
    have hsq := spectralSqrtApply_norm_sq_combined (d := d) (s := s) hf hg h
    change minimaxMSEIntegrand d s μ a h f g lam ≤
      2 * minimaxMSEIntegrand d s μ a 0 f g lam +
        2 * ‖spectralSqrtApply (combinedSpectralDensity d s f g) h lam‖ ^ 2
    rw [minimaxMSEIntegrand_def, minimaxMSEIntegrand_def, hrf, hrg, hsq]
    linarith
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [Real.pi_pos])]
  rw [spectralBaseMeasure_def] at hint_sb
  exact (integrable_smul_measure (ENNReal.ofReal_pos.mpr (inv_pos.mpr (by positivity))).ne'
    ENNReal.ofReal_ne_top).mp hint_sb

private lemma minimaxMSE_pythagorean {d s μ : Fin r → ℕ} {a : ℕ → Fin T → ℂ}
    (ha : IsAdmissibleForecastCoeff a) (hb : IsAdmissibleForecastCoeff (gmCoeffTransform d s μ a))
    {f g : ℝ → Matrix (Fin T) (Fin T) ℂ} {h₀ h : ℝ → Fin T → ℂ}
    (hf_psd : ∀ᵐ lam ∂spectralBaseMeasure, (f lam).PosSemidef)
    (hg_psd : ∀ᵐ lam ∂spectralBaseMeasure, (g lam).PosSemidef)
    (hf_m : AEMeasurable f spectralBaseMeasure) (hg_m : AEMeasurable g spectralBaseMeasure)
    (hh₀_m : AEStronglyMeasurable h₀ spectralBaseMeasure)
    (hh_m : AEStronglyMeasurable h spectralBaseMeasure)
    (h0_int : IntervalIntegrable (minimaxMSEIntegrand d s μ a 0 f g) volume (-Real.pi) Real.pi)
    (hopt : IsOptimalSpectralChar d s μ a f g h₀)
    (hh : InPastSpectralSubspace d s μ f g h) :
    minimaxMSE d s μ a h f g = minimaxMSE d s μ a h₀ f g +
      ∫ lam, ‖spectralSqrtApply (combinedSpectralDensity d s f g) (h - h₀) lam‖ ^ 2
        ∂spectralBaseMeasure := by
  let δ := h - h₀; let p := combinedSpectralDensity d s f g
  have hδ_sub : InPastSpectralSubspace d s μ f g δ := hh.sub hopt.1
  have ⟨mδ, _⟩ := hδ_sub
  have hint_t : ∀ t : ℝ, Integrable (minimaxMSEIntegrand d s μ a (h₀ + (t : ℂ) • δ) f g)
      spectralBaseMeasure := fun t ↦ by
    obtain ⟨mt, _⟩ := hopt.1.add (InPastSpectralSubspace.smul hδ_sub (t : ℂ))
    exact integrable_sb_of_ii (integrable_minimaxMSEIntegrand_of_memLp ha hb hf_psd hg_psd hf_m
      hg_m (hh₀_m.add ((hh_m.sub hh₀_m).const_smul (t : ℂ))) h0_int mt)
  let q_fn : ℝ → ℝ := fun lam ↦ ‖spectralSqrtApply p δ lam‖ ^ 2
  let c_fn : ℝ → ℝ := fun lam ↦
    (vecResidF d s μ a h₀ lam ⬝ᵥ (f lam *ᵥ star (δ lam))).re +
      (vecResidG d s μ a h₀ lam ⬝ᵥ (g lam *ᵥ star (gmBeta d s lam • δ lam))).re
  have hquad_exp : ∀ t : ℝ, ∀ᵐ lam ∂spectralBaseMeasure,
      minimaxMSEIntegrand d s μ a (h₀ + (t : ℂ) • δ) f g lam =
        minimaxMSEIntegrand d s μ a h₀ f g lam - 2 * t * c_fn lam + t ^ 2 * q_fn lam := fun t ↦ by
    filter_upwards [hf_psd, hg_psd] with lam hf hg
    have hrf : vecResidF d s μ a (h₀ + (t : ℂ) • δ) lam =
        vecResidF d s μ a h₀ lam - (t : ℂ) • δ lam := by simp [vecResidF_apply]; abel
    have hrg : vecResidG d s μ a (h₀ + (t : ℂ) • δ) lam =
        vecResidG d s μ a h₀ lam - (t : ℂ) • (gmBeta d s lam • δ lam) := by
      rw [vecResidG_apply, vecResidG_apply, hrf, smul_sub, smul_comm (gmBeta d s lam) (t : ℂ)]; abel
    have hcross : ∀ (M : Matrix (Fin T) (Fin T) ℂ), M.IsHermitian → ∀ u v : Fin T → ℂ,
        ((u - (t : ℂ) • v) ⬝ᵥ (M *ᵥ star (u - (t : ℂ) • v))).re =
          (u ⬝ᵥ (M *ᵥ star u)).re - 2 * t * (u ⬝ᵥ (M *ᵥ star v)).re +
            t ^ 2 * (v ⬝ᵥ (M *ᵥ star v)).re := fun M hMH u v ↦ by
      have hsym : (v ⬝ᵥ (M *ᵥ star u)).re = (u ⬝ᵥ (M *ᵥ star v)).re := by
        have hst : star (u ⬝ᵥ (M *ᵥ star v)) = v ⬝ᵥ (M *ᵥ star u) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, star_sum, star_mul',
            star_star]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
            rw [show star (M i j) = M j i by
              simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hMH j) i]; ring
        rw [← hst, Complex.star_def, Complex.conj_re]
      simp only [star_sub, star_smul, Complex.star_def, Complex.conj_ofReal, Matrix.mulVec_sub,
        Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul, hsym]; ring
    rw [minimaxMSEIntegrand_def, hrf, hrg, hcross (f lam) hf.1, hcross (g lam) hg.1,
      minimaxMSEIntegrand_def, show q_fn lam = (δ lam ⬝ᵥ (f lam *ᵥ star (δ lam))).re +
        ((gmBeta d s lam • δ lam) ⬝ᵥ (g lam *ᵥ star (gmBeta d s lam • δ lam))).re from
        spectralSqrtApply_norm_sq_combined hf hg δ]
    dsimp only [c_fn]; ring
  have hI0 : Integrable (minimaxMSEIntegrand d s μ a h₀ f g) spectralBaseMeasure := by
    simpa using hint_t 0
  have hIq : Integrable q_fn spectralBaseMeasure := mδ.norm.integrable_sq
  have hIc : Integrable c_fn spectralBaseMeasure :=
    (((hI0.add hIq).sub (hint_t 1)).div_const 2).congr ((hquad_exp 1).mono fun lam hlam ↦ by
      simp only [Pi.sub_apply, Pi.add_apply]; linarith)
  have hpoly : ∀ t : ℝ, minimaxMSE d s μ a (h₀ + (t : ℂ) • δ) f g =
      minimaxMSE d s μ a h₀ f g - 2 * t * (∫ lam, c_fn lam ∂spectralBaseMeasure) +
        t ^ 2 * (∫ lam, q_fn lam ∂spectralBaseMeasure) := fun t ↦ by
    have hsub : Integrable (fun lam ↦ minimaxMSEIntegrand d s μ a h₀ f g lam - 2 * t * c_fn lam)
        spectralBaseMeasure := hI0.sub (hIc.const_mul (2 * t))
    rw [minimaxMSE_def, intervalIntegral_eq_integral_spectralBaseMeasure, minimaxMSE_def,
      intervalIntegral_eq_integral_spectralBaseMeasure, integral_congr_ae (hquad_exp t),
      integral_add hsub (hIq.const_mul (t ^ 2)), integral_sub hI0 (hIc.const_mul (2 * t)),
      integral_const_mul, integral_const_mul]
  have hc_zero : ∫ lam, c_fn lam ∂spectralBaseMeasure = 0 := by
    set L := ∫ lam, c_fn lam ∂spectralBaseMeasure; set Q := ∫ lam, q_fn lam ∂spectralBaseMeasure
    have hQ : 0 ≤ Q := integral_nonneg fun _ ↦ sq_nonneg _
    by_contra hL
    have hle := hopt.2 (h₀ + ((L / (Q + 1) : ℝ) : ℂ) • δ)
      (hopt.1.add (InPastSpectralSubspace.smul hδ_sub _))
    rw [hpoly] at hle
    have hpos : 0 < Q + 1 := by linarith
    have hcalc : -2 * (L / (Q + 1)) * L + (L / (Q + 1)) ^ 2 * Q =
        -(L ^ 2 * (Q + 2)) / (Q + 1) ^ 2 := by field_simp [hpos.ne']; ring
    have hneg : -(L ^ 2 * (Q + 2)) / (Q + 1) ^ 2 < 0 :=
      div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos (sq_pos_of_ne_zero hL) (by linarith)))
        (sq_pos_of_pos hpos)
    linarith
  have h1 := hpoly 1
  rw [Complex.ofReal_one, one_smul, show h₀ + δ = h by funext lam i; simp [δ]] at h1
  rw [h1, hc_zero]; ring

private lemma measurable_pastSpectralGen (d s μ : Fin r → ℕ) (k : ℕ) (l : Fin T) :
    Measurable (pastSpectralGen d s μ k l) :=
  measurable_pi_iff.mpr fun q ↦ by
    by_cases hq : q = l
    · subst hq; simp only [pastSpectralGen_def, Pi.single_eq_same]
      exact ((by fun_prop : Continuous fun lam : ℝ ↦
        Complex.exp (-Complex.I * (lam : ℂ) * ((k + 1 : ℕ) : ℂ))).measurable).mul
        ((continuous_gmFreqChar d s _).measurable.div (continuous_gmBeta d s).measurable)
    · simp only [pastSpectralGen_def, Pi.single_eq_of_ne hq]; exact measurable_const

private lemma inPastSpectralSubspace_of_le_smul {d s μ : Fin r → ℕ}
    {f₁ g₁ f₂ g₂ : ℝ → Matrix (Fin T) (Fin T) ℂ} {h : ℝ → Fin T → ℂ} {c : ℝ} (hc : 0 < c)
    (hp₁_psd : ∀ᵐ lam ∂spectralBaseMeasure, (combinedSpectralDensity d s f₁ g₁ lam).PosSemidef)
    (hp₂_psd : ∀ᵐ lam ∂spectralBaseMeasure, (combinedSpectralDensity d s f₂ g₂ lam).PosSemidef)
    (hp₁_m : AEMeasurable (combinedSpectralDensity d s f₁ g₁) spectralBaseMeasure)
    (hh_m : AEStronglyMeasurable h spectralBaseMeasure)
    (hle : ∀ᵐ lam ∂spectralBaseMeasure,
      ((c : ℂ) • combinedSpectralDensity d s f₂ g₂ lam -
        combinedSpectralDensity d s f₁ g₁ lam).PosSemidef)
    (hh₂ : InPastSpectralSubspace d s μ f₂ g₂ h) : InPastSpectralSubspace d s μ f₁ g₁ h := by
  let p₁ := combinedSpectralDensity d s f₁ g₁; let p₂ := combinedSpectralDensity d s f₂ g₂
  have hdom : ∀ u : ℝ → Fin T → ℂ, ∀ᵐ lam ∂spectralBaseMeasure,
      ‖spectralSqrtApply p₁ u lam‖ ^ 2 ≤ c * ‖spectralSqrtApply p₂ u lam‖ ^ 2 := fun u ↦ by
    filter_upwards [hp₁_psd, hp₂_psd, hle] with lam h1 h2 hd
    rw [spectralSqrtApply_norm_sq h1 u, spectralSqrtApply_norm_sq h2 u]
    have hq := quad_re_nonneg_of_posSemidef hd (u lam)
    have hd' : ∀ M : Matrix (Fin T) (Fin T) ℂ, u lam ⬝ᵥ (M *ᵥ star (u lam)) =
        ∑ i : Fin T, ∑ j : Fin T, star (u lam j) * M i j * u lam i := fun M ↦ by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul, hd'] at hq
    linarith
  have hmem_of : ∀ u : ℝ → Fin T → ℂ, AEStronglyMeasurable u spectralBaseMeasure →
      MemLp (spectralSqrtApply p₂ u) 2 spectralBaseMeasure →
      MemLp (spectralSqrtApply p₁ u) 2 spectralBaseMeasure := fun u hu_m hu2 ↦ by
    have haesm := aestronglyMeasurable_spectralSqrtApply hp₁_m hu_m
    rw [memLp_two_iff_integrable_sq_norm haesm]
    refine (hu2.norm.integrable_sq.const_mul c).mono' (haesm.norm.pow 2) ?_
    filter_upwards [hdom u] with lam hlam; rwa [Real.norm_of_nonneg (sq_nonneg _)]
  obtain ⟨m₂, hm₂⟩ := hh₂
  have m₁ : MemLp (spectralSqrtApply p₁ h) 2 spectralBaseMeasure := hmem_of h hh_m m₂
  refine ⟨m₁, ?_⟩
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hm₂ ⊢
  intro ε hε
  obtain ⟨y, hy_span, hdist⟩ := hm₂ (ε / Real.sqrt c) (div_pos hε (Real.sqrt_pos.mpr hc))
  let S (p' : ℝ → Matrix (Fin T) (Fin T) ℂ) := Submodule.span ℂ
    {u : Lp (EuclideanSpace ℂ (Fin T)) 2 spectralBaseMeasure |
      ∃ (k : ℕ) (l : Fin T)
        (hm : MemLp (spectralSqrtApply p' (pastSpectralGen d s μ k l)) 2 spectralBaseMeasure),
        u = hm.toLp (spectralSqrtApply p' (pastSpectralGen d s μ k l))}
  have hlift : ∀ z ∈ S p₂, ∃ (v : ℝ → Fin T → ℂ) (hv_m : AEStronglyMeasurable v spectralBaseMeasure)
      (hm₂v : MemLp (spectralSqrtApply p₂ v) 2 spectralBaseMeasure),
      z = hm₂v.toLp _ ∧ (hmem_of v hv_m hm₂v).toLp _ ∈ S p₁ := fun z hz ↦ by
    induction hz using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨k, l, hm, rfl⟩ := hu
      have hgm : AEStronglyMeasurable (pastSpectralGen d s μ k l) spectralBaseMeasure :=
        (measurable_pastSpectralGen d s μ k l).aestronglyMeasurable
      exact ⟨_, hgm, hm, rfl, Submodule.subset_span ⟨k, l, hmem_of _ hgm hm, rfl⟩⟩
    | zero =>
      have hm0 : MemLp (spectralSqrtApply p₂ 0) 2 spectralBaseMeasure := by
        rw [show spectralSqrtApply p₂ 0 = 0 from funext (spectralSqrtApply_zero p₂)]
        exact MemLp.zero
      refine ⟨0, aestronglyMeasurable_const, hm0, Lp.ext ?_, ?_⟩
      · filter_upwards [Lp.coeFn_zero (EuclideanSpace ℂ (Fin T)) 2 spectralBaseMeasure,
          hm0.coeFn_toLp] with lam h1 h2; rw [h1, h2, spectralSqrtApply_zero]; rfl
      · convert Submodule.zero_mem (S p₁); apply Lp.ext
        filter_upwards [(hmem_of 0 aestronglyMeasurable_const hm0).coeFn_toLp,
          Lp.coeFn_zero (EuclideanSpace ℂ (Fin T)) 2 spectralBaseMeasure] with lam h1 h2
        rw [h1, h2, spectralSqrtApply_zero]; rfl
    | add x y _ _ ihx ihy =>
      obtain ⟨vx, hvxm, hmx, rfl, hx1⟩ := ihx; obtain ⟨vy, hvym, hmy, rfl, hy1⟩ := ihy
      have hmxy : MemLp (spectralSqrtApply p₂ (vx + vy)) 2 spectralBaseMeasure := by
        rw [show spectralSqrtApply p₂ (vx + vy) = spectralSqrtApply p₂ vx + spectralSqrtApply p₂ vy
          from funext (spectralSqrtApply_add p₂ vx vy)]; exact hmx.add hmy
      refine ⟨vx + vy, hvxm.add hvym, hmxy, Lp.ext ?_, ?_⟩
      · filter_upwards [Lp.coeFn_add (hmx.toLp _) (hmy.toLp _), hmx.coeFn_toLp, hmy.coeFn_toLp,
          hmxy.coeFn_toLp] with lam ha h1 h2 h3
        rw [ha, Pi.add_apply, h1, h2, h3, spectralSqrtApply_add]
      · convert Submodule.add_mem (S p₁) hx1 hy1; apply Lp.ext
        filter_upwards [(hmem_of (vx + vy) (hvxm.add hvym) hmxy).coeFn_toLp,
          Lp.coeFn_add ((hmem_of vx hvxm hmx).toLp _) ((hmem_of vy hvym hmy).toLp _),
          (hmem_of vx hvxm hmx).coeFn_toLp, (hmem_of vy hvym hmy).coeFn_toLp] with lam h0 ha h1 h2
        rw [h0, ha, Pi.add_apply, h1, h2, spectralSqrtApply_add]
    | smul a x _ ihx =>
      obtain ⟨vx, hvxm, hmx, rfl, hx1⟩ := ihx
      have hmax : MemLp (spectralSqrtApply p₂ (a • vx)) 2 spectralBaseMeasure := by
        rw [show spectralSqrtApply p₂ (a • vx) = a • spectralSqrtApply p₂ vx from
          funext (spectralSqrtApply_smul p₂ a vx)]; exact hmx.const_smul a
      refine ⟨a • vx, hvxm.const_smul a, hmax, Lp.ext ?_, ?_⟩
      · filter_upwards [Lp.coeFn_smul a (hmx.toLp _), hmx.coeFn_toLp, hmax.coeFn_toLp]
          with lam hs h1 h2; rw [hs, Pi.smul_apply, h1, h2, spectralSqrtApply_smul]
      · convert Submodule.smul_mem (S p₁) a hx1; apply Lp.ext
        filter_upwards [(hmem_of (a • vx) (hvxm.const_smul a) hmax).coeFn_toLp,
          Lp.coeFn_smul a ((hmem_of vx hvxm hmx).toLp _), (hmem_of vx hvxm hmx).coeFn_toLp]
          with lam h0 hs h1; rw [h0, hs, Pi.smul_apply, h1, spectralSqrtApply_smul]
  obtain ⟨v, hv_m, hm₂v, rfl, hv₁_mem⟩ := hlift y hy_span
  refine ⟨(hmem_of v hv_m hm₂v).toLp _, hv₁_mem, ?_⟩
  have hnorm_sq : ∀ {p' : ℝ → Matrix (Fin T) (Fin T) ℂ}
      (mA : MemLp (spectralSqrtApply p' h) 2 spectralBaseMeasure)
      (mB : MemLp (spectralSqrtApply p' v) 2 spectralBaseMeasure),
      ‖mA.toLp _ - mB.toLp _‖ ^ 2 =
        ∫ lam, ‖spectralSqrtApply p' (h - v) lam‖ ^ 2 ∂spectralBaseMeasure := fun mA mB ↦ by
    rw [@norm_sq_eq_re_inner ℂ, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (mA.toLp _) (mB.toLp _), mA.coeFn_toLp, mB.coeFn_toLp]
      with lam hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2, ← spectralSqrtApply_sub, @norm_sq_eq_re_inner ℂ]
  have hm1d : MemLp (spectralSqrtApply p₁ (h - v)) 2 spectralBaseMeasure := by
    rw [show spectralSqrtApply p₁ (h - v) = spectralSqrtApply p₁ h - spectralSqrtApply p₁ v from
      funext (spectralSqrtApply_sub p₁ h v)]; exact m₁.sub (hmem_of v hv_m hm₂v)
  have hm2d : MemLp (spectralSqrtApply p₂ (h - v)) 2 spectralBaseMeasure := by
    rw [show spectralSqrtApply p₂ (h - v) = spectralSqrtApply p₂ h - spectralSqrtApply p₂ v from
      funext (spectralSqrtApply_sub p₂ h v)]; exact m₂.sub hm₂v
  have hsq_le : ‖m₁.toLp _ - (hmem_of v hv_m hm₂v).toLp _‖ ^ 2 ≤
      c * ‖m₂.toLp _ - hm₂v.toLp _‖ ^ 2 := by
    rw [hnorm_sq m₁ (hmem_of v hv_m hm₂v), hnorm_sq m₂ hm₂v, ← integral_const_mul]
    exact integral_mono_ae hm1d.norm.integrable_sq (hm2d.norm.integrable_sq.const_mul c) (hdom _)
  rw [dist_eq_norm] at hdist ⊢
  have hlt : ‖m₂.toLp _ - hm₂v.toLp _‖ * Real.sqrt c < ε :=
    (lt_div_iff₀ (Real.sqrt_pos.mpr hc)).mp hdist
  have hsq_lt : c * ‖m₂.toLp _ - hm₂v.toLp _‖ ^ 2 < ε ^ 2 := by
    have hsq := sq_lt_sq'
      (by nlinarith [norm_nonneg (m₂.toLp _ - hm₂v.toLp _), Real.sqrt_nonneg c]) hlt
    rwa [mul_pow, Real.sq_sqrt hc.le, mul_comm] at hsq
  nlinarith [norm_nonneg (m₁.toLp _ - (hmem_of v hv_m hm₂v).toLp _)]

end ConvexConverseHelpers

/-- **Convex-class converse**: if $\mathcal{D}_f, \mathcal{D}_g$ are convex classes of
positive-semidefinite measurable spectral densities with $f^0 + |\beta^{(d)}|^2 g^0 \succ 0$ a.e.
and finite $\Delta(0; f, g)$, any least favorable pair $(f^0, g^0)$ with $h^0 \in H_{\mathcal{D}}$
forms a saddle point $(h^0, f^0, g^0)$ (proved via orthogonal projection and Fatou's lemma). -/
theorem isLeastFavorable_implies_saddlePoint_of_convex
    {d s μ : Fin r → ℕ} {a : ℕ → Fin T → ℂ} {Df Dg : Set (ℝ → Matrix (Fin T) (Fin T) ℂ)}
    {hOpt : (ℝ → Matrix (Fin T) (Fin T) ℂ) → (ℝ → Matrix (Fin T) (Fin T) ℂ) → (ℝ → Fin T → ℂ)}
    {f₀ g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (ha : IsAdmissibleForecastCoeff a) (hb : IsAdmissibleForecastCoeff (gmCoeffTransform d s μ a))
    (hDf_conv : Convex ℝ Df) (hDg_conv : Convex ℝ Dg)
    (hDf_psd : ∀ f ∈ Df,
      (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (f lam).PosSemidef) ∧
      (∀ i j, AEMeasurable (fun lam ↦ f lam i j) (volume.restrict (Set.Icc (-Real.pi) Real.pi))))
    (hDg_psd : ∀ g ∈ Dg,
      (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (g lam).PosSemidef) ∧
      (∀ i j, AEMeasurable (fun lam ↦ g lam i j) (volume.restrict (Set.Icc (-Real.pi) Real.pi))))
    (hp₀_pd : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      (combinedSpectralDensity d s f₀ g₀ lam).PosDef)
    (hfin : ∀ f ∈ Df, ∀ g ∈ Dg,
      IntervalIntegrable (minimaxMSEIntegrand d s μ a 0 f g) volume (-Real.pi) Real.pi)
    (hOpt_opt : ∀ f ∈ Df, ∀ g ∈ Dg, IsOptimalSpectralChar d s μ a f g (hOpt f g))
    (hlf : IsLeastFavorable d s μ a Df Dg hOpt f₀ g₀)
    (hadm : hOpt f₀ g₀ ∈ AdmissibleSpectralChars d s μ Df Dg) :
    IsSaddlePoint d s μ a Df Dg (hOpt f₀ g₀) f₀ g₀ := by
  open scoped MatrixOrder Matrix.Norms.L2Operator in
  obtain ⟨hf₀, hg₀, hmax⟩ := hlf
  let h₀ := hOpt f₀ g₀; let p₀ := combinedSpectralDensity d s f₀ g₀
  have hmeas_sb : ∀ {M : ℝ → Matrix (Fin T) (Fin T) ℂ},
      (∀ i j, AEMeasurable (fun lam ↦ M lam i j) (volume.restrict (Set.Icc (-Real.pi) Real.pi))) →
      AEMeasurable M spectralBaseMeasure := fun hM ↦
    (Matrix.ofMeasurableEquiv (Fin T) (Fin T) ℂ).measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ by
        rw [spectralBaseMeasure_def]; exact (hM i j).smul_measure _)
  have hcomb_m : ∀ {f g : ℝ → Matrix (Fin T) (Fin T) ℂ}, f ∈ Df → g ∈ Dg →
      AEMeasurable (combinedSpectralDensity d s f g) spectralBaseMeasure := fun hf hg ↦ by
    rw [combinedSpectralDensity_def]
    exact (hmeas_sb (hDf_psd _ hf).2).add
      (((Complex.continuous_ofReal.comp
        ((continuous_gmBeta d s).norm.pow 2)).measurable.aemeasurable).smul
          (hmeas_sb (hDg_psd _ hg).2))
  have hf₀_psd := ae_spectralBaseMeasure_of_Icc (hDf_psd f₀ hf₀).1
  have hg₀_psd := ae_spectralBaseMeasure_of_Icc (hDg_psd g₀ hg₀).1
  have hp₀_psd : ∀ᵐ lam ∂spectralBaseMeasure, (p₀ lam).PosSemidef :=
    (hf₀_psd.and hg₀_psd).mono fun _ ⟨h1, h2⟩ ↦ posSemidef_combined h1 h2
  have hp₀_pd_sb := ae_spectralBaseMeasure_of_Icc hp₀_pd
  have hh₀_m : AEStronglyMeasurable h₀ spectralBaseMeasure :=
    let ⟨m₀, _⟩ := (hOpt_opt f₀ hf₀ g₀ hg₀).1
    aestronglyMeasurable_of_memLp_sqrt_posDef (hcomb_m hf₀ hg₀) hp₀_pd_sb m₀
  refine ⟨hadm, hf₀, hg₀, fun h hh ↦ (hOpt_opt f₀ hf₀ g₀ hg₀).2 h (hh f₀ hf₀ g₀ hg₀), ?_⟩
  intro f hf g hg
  have hf_psd := ae_spectralBaseMeasure_of_Icc (hDf_psd f hf).1
  have hg_psd := ae_spectralBaseMeasure_of_Icc (hDg_psd g hg).1
  have hf_m := hmeas_sb (hDf_psd f hf).2; have hg_m := hmeas_sb (hDg_psd g hg).2
  have hp_psd : ∀ᵐ lam ∂spectralBaseMeasure, (combinedSpectralDensity d s f g lam).PosSemidef :=
    (hf_psd.and hg_psd).mono fun _ ⟨h1, h2⟩ ↦ posSemidef_combined h1 h2
  let ε : ℕ → ℝ := fun n ↦ ((n + 2 : ℕ) : ℝ)⁻¹
  have hε_pos : ∀ n, 0 < ε n := fun _ ↦ inv_pos.mpr (by positivity)
  have h1mε_pos : ∀ n, 0 < 1 - ε n :=
    fun n ↦ sub_pos.mpr (inv_lt_one_of_one_lt₀ (by norm_cast; omega))
  let fn : ℕ → ℝ → Matrix (Fin T) (Fin T) ℂ :=
    fun n lam ↦ ((1 - ε n : ℝ) : ℂ) • f₀ lam + ((ε n : ℝ) : ℂ) • f lam
  let gn : ℕ → ℝ → Matrix (Fin T) (Fin T) ℂ :=
    fun n lam ↦ ((1 - ε n : ℝ) : ℂ) • g₀ lam + ((ε n : ℝ) : ℂ) • g lam
  have hfn_mem : ∀ n, fn n ∈ Df := fun n ↦ by
    have heq : fn n = (1 - ε n) • f₀ + ε n • f := by
      funext lam; ext i j; simp [fn, Complex.coe_smul]
    rw [heq]; exact hDf_conv hf₀ hf (h1mε_pos n).le (hε_pos n).le (sub_add_cancel ..)
  have hgn_mem : ∀ n, gn n ∈ Dg := fun n ↦ by
    have heq : gn n = (1 - ε n) • g₀ + ε n • g := by
      funext lam; ext i j; simp [gn, Complex.coe_smul]
    rw [heq]; exact hDg_conv hg₀ hg (h1mε_pos n).le (hε_pos n).le (sub_add_cancel ..)
  let hn : ℕ → ℝ → Fin T → ℂ := fun n ↦ hOpt (fn n) (gn n)
  have hpn_eq : ∀ n lam, combinedSpectralDensity d s (fn n) (gn n) lam =
      ((1 - ε n : ℝ) : ℂ) • p₀ lam + ((ε n : ℝ) : ℂ) • combinedSpectralDensity d s f g lam :=
    fun n lam ↦ by
      simp only [combinedSpectralDensity_apply, fn, gn, p₀, smul_add, smul_smul]
      rw [mul_comm ((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ), mul_comm ((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ)]
      abel
  have hpn_pd : ∀ n, ∀ᵐ lam ∂spectralBaseMeasure,
      (combinedSpectralDensity d s (fn n) (gn n) lam).PosDef := fun n ↦
    (hp₀_pd_sb.and hp_psd).mono fun lam ⟨h1, h2⟩ ↦ by
      rw [hpn_eq n lam, Complex.coe_smul, Complex.coe_smul]
      exact (h1.smul (h1mε_pos n)).add_posSemidef (h2.smul (hε_pos n).le)
  have hhn_m : ∀ n, AEStronglyMeasurable (hn n) spectralBaseMeasure := fun n ↦
    let ⟨mn, _⟩ := (hOpt_opt (fn n) (hfn_mem n) (gn n) (hgn_mem n)).1
    aestronglyMeasurable_of_memLp_sqrt_posDef (hcomb_m (hfn_mem n) (hgn_mem n)) (hpn_pd n) mn
  have hhn_in0 : ∀ n, InPastSpectralSubspace d s μ f₀ g₀ (hn n) := fun n ↦
    inPastSpectralSubspace_of_le_smul (inv_pos.mpr (h1mε_pos n)) hp₀_psd
      ((hpn_pd n).mono fun _ h ↦ h.posSemidef) (hcomb_m hf₀ hg₀) (hhn_m n)
      (hp_psd.mono fun lam h2 ↦ by
        rw [hpn_eq n lam, smul_add, smul_smul, smul_smul, ← Complex.ofReal_mul,
          ← Complex.ofReal_mul, inv_mul_cancel₀ (h1mε_pos n).ne', Complex.ofReal_one, one_smul,
          add_sub_cancel_left, Complex.coe_smul]
        exact h2.smul (mul_nonneg (inv_nonneg.mpr (h1mε_pos n).le) (hε_pos n).le))
      (hOpt_opt (fn n) (hfn_mem n) (gn n) (hgn_mem n)).1
  have hhn_inf : ∀ n, InPastSpectralSubspace d s μ f g (hn n) := fun n ↦
    inPastSpectralSubspace_of_le_smul (inv_pos.mpr (hε_pos n)) hp_psd
      ((hpn_pd n).mono fun _ h ↦ h.posSemidef) (hcomb_m hf hg) (hhn_m n)
      (hp₀_psd.mono fun lam h1 ↦ by
        rw [hpn_eq n lam, smul_add, smul_smul, smul_smul, ← Complex.ofReal_mul,
          ← Complex.ofReal_mul, inv_mul_cancel₀ (hε_pos n).ne', Complex.ofReal_one, one_smul,
          add_sub_cancel_right, Complex.coe_smul]
        exact h1.smul (mul_nonneg (inv_nonneg.mpr (hε_pos n).le) (h1mε_pos n).le))
      (hOpt_opt (fn n) (hfn_mem n) (gn n) (hgn_mem n)).1
  have hkey : ∀ n, (1 - ε n) * (∫ lam, ‖spectralSqrtApply p₀ (hn n - h₀) lam‖ ^ 2
      ∂spectralBaseMeasure) + ε n * minimaxMSE d s μ a (hn n) f g ≤
      ε n * minimaxMSE d s μ a h₀ f₀ g₀ := fun n ↦ by
    have hle_lf := hmax (fn n) (hfn_mem n) (gn n) (hgn_mem n)
    obtain ⟨mn0, _⟩ := hhn_in0 n; obtain ⟨mnf, _⟩ := hhn_inf n
    have hi0 := integrable_minimaxMSEIntegrand_of_memLp ha hb hf₀_psd hg₀_psd
      (hmeas_sb (hDf_psd f₀ hf₀).2) (hmeas_sb (hDg_psd g₀ hg₀).2) (hhn_m n) (hfin f₀ hf₀ g₀ hg₀) mn0
    have hif := integrable_minimaxMSEIntegrand_of_memLp ha hb hf_psd hg_psd hf_m hg_m
      (hhn_m n) (hfin f hf g hg) mnf
    have hpyth := minimaxMSE_pythagorean ha hb hf₀_psd hg₀_psd (hmeas_sb (hDf_psd f₀ hf₀).2)
      (hmeas_sb (hDg_psd g₀ hg₀).2) hh₀_m (hhn_m n) (hfin f₀ hf₀ g₀ hg₀)
      (hOpt_opt f₀ hf₀ g₀ hg₀) (hhn_in0 n)
    dsimp only [fn, gn] at hle_lf
    rw [minimaxMSE_convexComb d s μ a (hn n) (1 - ε n) (ε n) hi0 hif, hpyth] at hle_lf
    linarith
  have hmse_le : ∀ n, minimaxMSE d s μ a (hn n) f g ≤ minimaxMSE d s μ a h₀ f₀ g₀ := fun n ↦ by
    have hq_nn : 0 ≤ ∫ lam, ‖spectralSqrtApply p₀ (hn n - h₀) lam‖ ^ 2 ∂spectralBaseMeasure :=
      integral_nonneg fun _ ↦ sq_nonneg _
    exact le_of_mul_le_mul_left (by nlinarith [hkey n, h1mε_pos n]) (hε_pos n)
  have hmem_diff : ∀ n, MemLp (spectralSqrtApply p₀ (hn n - h₀)) 2 spectralBaseMeasure :=
    fun n ↦ let ⟨md, _⟩ := (hhn_in0 n).sub (hOpt_opt f₀ hf₀ g₀ hg₀).1; md
  let uLp : ℕ → Lp (EuclideanSpace ℂ (Fin T)) 2 spectralBaseMeasure :=
    fun n ↦ (hmem_diff n).toLp _
  have hL2_tendsto : Tendsto uLp atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hε_t : Tendsto ε atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
    have hsq_t : Tendsto (fun n ↦ ‖uLp n‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (g := fun n ↦ (ε n / (1 - ε n)) * minimaxMSE d s μ a h₀ f₀ g₀)
        (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) ?_
      · have hnorm : ‖uLp n‖ ^ 2 =
            ∫ lam, ‖spectralSqrtApply p₀ (hn n - h₀) lam‖ ^ 2 ∂spectralBaseMeasure := by
          rw [@norm_sq_eq_re_inner ℂ, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
          refine integral_congr_ae ((hmem_diff n).coeFn_toLp.mono fun lam hlam ↦ ?_)
          change RCLike.re ⟪(uLp n : ℝ → EuclideanSpace ℂ (Fin T)) lam, _⟫_ℂ =
            ‖spectralSqrtApply p₀ (hn n - h₀) lam‖ ^ 2
          rw [show (uLp n : ℝ → EuclideanSpace ℂ (Fin T)) lam =
            spectralSqrtApply p₀ (hn n - h₀) lam from hlam, @norm_sq_eq_re_inner ℂ]
        have hnn := minimaxMSE_nonneg d s μ a (hn n) (hDf_psd f hf).1 (hDg_psd g hg).1
        rw [hnorm, div_mul_eq_mul_div, le_div_iff₀' (h1mε_pos n)]
        nlinarith [hkey n, hε_pos n]
      · simpa using (hε_t.div (tendsto_const_nhds.sub hε_t) (by norm_num)).mul_const
          (minimaxMSE d s μ a h₀ f₀ g₀)
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_t
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n ↦ by simp [Function.comp_apply, Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨ns, -, hae_lp⟩ := (tendstoInMeasure_of_tendsto_Lp hL2_tendsto).exists_seq_tendsto_ae
  have hae_h : ∀ᵐ lam ∂spectralBaseMeasure, Tendsto (fun k ↦ hn (ns k) lam) atTop (𝓝 (h₀ lam)) := by
    filter_upwards [hae_lp, ae_all_iff.mpr fun k ↦ (hmem_diff (ns k)).coeFn_toLp,
      Lp.coeFn_zero (EuclideanSpace ℂ (Fin T)) 2 spectralBaseMeasure, hp₀_pd_sb]
      with lam hlim hcoe hz hpd
    have hpd' : (p₀ lam).PosDef := hpd
    rw [hz, Pi.zero_apply] at hlim
    have hlim' : Tendsto (fun k ↦ (CFC.sqrt (p₀ lam))ᵀ *ᵥ (hn (ns k) lam - h₀ lam)) atTop (𝓝 0) :=
      ((PiLp.continuous_ofLp 2 (fun _ : Fin T ↦ ℂ)).continuousAt.tendsto.comp hlim).congr fun k ↦ by
        dsimp only [Function.comp_apply]
        rw [hcoe k, spectralSqrtApply_def, WithLp.ofLp_toLp]; rfl
    have hcont : Continuous (fun v : Fin T → ℂ ↦ (CFC.sqrt (p₀ lam))ᵀ⁻¹ *ᵥ v) :=
      continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun j _ ↦
        continuous_const.mul (continuous_apply j)
    have hdiff : Tendsto (fun k ↦ hn (ns k) lam - h₀ lam) atTop (𝓝 0) := by
      have h1 := (hcont.tendsto 0).comp hlim'; simp only [Matrix.mulVec_zero] at h1
      refine h1.congr fun k ↦ ?_
      dsimp only [Function.comp_apply]
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_det_sqrt_transpose hpd'),
        Matrix.one_mulVec]
    simpa [sub_add_cancel] using hdiff.add_const (h₀ lam)
  have hae_int : ∀ᵐ lam ∂spectralBaseMeasure,
      Tendsto (fun k ↦ ENNReal.ofReal (minimaxMSEIntegrand d s μ a (hn (ns k)) f g lam)) atTop
        (𝓝 (ENNReal.ofReal (minimaxMSEIntegrand d s μ a h₀ f g lam))) :=
    hae_h.mono fun lam hlim ↦ by
      have hq : ∀ M : Matrix (Fin T) (Fin T) ℂ,
          Continuous (fun w : Fin T → ℂ ↦ (w ⬝ᵥ (M *ᵥ star w)).re) := fun M ↦
        Complex.continuous_re.comp (continuous_finsetSum Finset.univ fun i _ ↦
          (continuous_apply i).mul (continuous_finsetSum Finset.univ fun j _ ↦
            continuous_const.mul (continuous_star.comp (continuous_apply j))))
      have hrf : Continuous (fun v : Fin T → ℂ ↦
          (gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam / gmBeta d s lam) •
            antiCausalVecSeries (gmCoeffTransform d s μ a) lam - v) :=
        continuous_const.sub continuous_id
      have hrg : Continuous (fun v : Fin T → ℂ ↦
          gmBeta d s lam • ((gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam / gmBeta d s lam) •
            antiCausalVecSeries (gmCoeffTransform d s μ a) lam - v) -
            antiCausalVecSeries a lam) :=
        (hrf.const_smul (gmBeta d s lam)).sub continuous_const
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((((hq (f lam)).comp hrf).add ((hq (g lam)).comp hrg)).continuousAt.tendsto.comp hlim)
  have hfatou : ∫⁻ lam, ENNReal.ofReal (minimaxMSEIntegrand d s μ a h₀ f g lam)
        ∂spectralBaseMeasure ≤
      liminf (fun k ↦ ∫⁻ lam, ENNReal.ofReal (minimaxMSEIntegrand d s μ a (hn (ns k)) f g lam)
        ∂spectralBaseMeasure) atTop := by
    rw [lintegral_congr_ae (hae_int.mono fun _ hlim ↦ hlim.liminf_eq.symm)]
    exact lintegral_liminf_le' fun k ↦
      (aestronglyMeasurable_minimaxMSEIntegrand ha hb hf_m hg_m
        (hhn_m (ns k))).aemeasurable.ennreal_ofReal
  have hlim_le : liminf (fun k ↦ ∫⁻ lam, ENNReal.ofReal
      (minimaxMSEIntegrand d s μ a (hn (ns k)) f g lam) ∂spectralBaseMeasure) atTop ≤
      ENNReal.ofReal (minimaxMSE d s μ a h₀ f₀ g₀) := by
    refine Filter.liminf_le_of_le (by isBoundedDefault) fun b hb_ev ↦ ?_
    obtain ⟨k, hk⟩ := hb_ev.exists; refine hk.trans ?_
    obtain ⟨mnf, _⟩ := hhn_inf (ns k)
    have hint_k := integrable_sb_of_ii (integrable_minimaxMSEIntegrand_of_memLp ha hb hf_psd hg_psd
      hf_m hg_m (hhn_m (ns k)) (hfin f hf g hg) mnf)
    have hnn_k : 0 ≤ᵐ[spectralBaseMeasure] minimaxMSEIntegrand d s μ a (hn (ns k)) f g :=
      (hf_psd.and hg_psd).mono fun _ ⟨h1, h2⟩ ↦
        add_nonneg (quad_re_nonneg_of_posSemidef h1 _) (quad_re_nonneg_of_posSemidef h2 _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_k hnn_k,
      ← intervalIntegral_eq_integral_spectralBaseMeasure, ← minimaxMSE_def]
    exact ENNReal.ofReal_le_ofReal (hmse_le (ns k))
  obtain ⟨m0f, _⟩ := hadm f hf g hg
  have hint_0 := integrable_sb_of_ii (integrable_minimaxMSEIntegrand_of_memLp ha hb hf_psd hg_psd
    hf_m hg_m hh₀_m (hfin f hf g hg) m0f)
  have hnn_0 : 0 ≤ᵐ[spectralBaseMeasure] minimaxMSEIntegrand d s μ a h₀ f g :=
    (hf_psd.and hg_psd).mono fun _ ⟨h1, h2⟩ ↦
      add_nonneg (quad_re_nonneg_of_posSemidef h1 _) (quad_re_nonneg_of_posSemidef h2 _)
  have hle_ofReal : ENNReal.ofReal (minimaxMSE d s μ a h₀ f g) ≤
      ENNReal.ofReal (minimaxMSE d s μ a h₀ f₀ g₀) := by
    rw [minimaxMSE_def, intervalIntegral_eq_integral_spectralBaseMeasure,
      ofReal_integral_eq_lintegral_ofReal hint_0 hnn_0]
    exact hfatou.trans hlim_le
  exact (ENNReal.ofReal_le_ofReal_iff
    (minimaxMSE_nonneg d s μ a h₀ (hDf_psd f₀ hf₀).1 (hDg_psd g₀ hg₀).1)).mp hle_ofReal

end MinimaxSaddlePoint

/-! ### Section 3: Subdifferential Characterization via `TauCeti.Analysis.Convex.Subdifferential` -/

section SubdifferentialCharacterization

/-- Extended-real constrained objective $u + \delta_{\mathcal{D}}$ (Section 4, L2213--2217). -/
noncomputable def constrainedObj {E : Type*} (D : Set E) (u : E → ℝ) (x : E) : EReal :=
  @ite EReal (x ∈ D) (Classical.propDecidable _) (u x : EReal) ⊤
/-- Definitional unfolding of `constrainedObj`. -/
lemma constrainedObj_def {E : Type*} (D : Set E) (u : E → ℝ) (x : E) :
    constrainedObj D u x = @ite EReal (x ∈ D) (Classical.propDecidable _) (u x : EReal) ⊤ := by rfl
/-- Evaluation of `constrainedObj` inside $\mathcal{D}$. -/
@[simp] lemma constrainedObj_apply_of_mem {E : Type*} {D : Set E} {u : E → ℝ} {x : E}
    (hx : x ∈ D) : constrainedObj D u x = (u x : EReal) := by
  simp [constrainedObj_def, hx]
/-- Evaluation of `constrainedObj` outside $\mathcal{D}$. -/
@[simp] lemma constrainedObj_apply_of_notMem {E : Type*} {D : Set E} {u : E → ℝ} {x : E}
    (hx : x ∉ D) : constrainedObj D u x = ⊤ := by
  simp [constrainedObj_def, hx]

/-- Fermat's rule via `TauCeti.subdifferential`: $0 \in \partial(u + \delta_{\mathcal{D}})(x_0)$
iff $x_0 \in \mathcal{D}$ minimizes $u$ on $\mathcal{D}$ (Section 4, L2218--2221). -/
theorem zero_mem_subdifferential_iff_isMinOn {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (D : Set E) (u : E → ℝ) {x₀ : E} :
    (0 : F) ∈ TauCeti.subdifferential B (constrainedObj D u) x₀ ↔ x₀ ∈ D ∧ IsMinOn u D x₀ := by
  rw [TauCeti.mem_subdifferential_iff]
  constructor
  · rintro ⟨-, hnt, hle⟩
    have hx₀ : x₀ ∈ D := by
      by_contra hnot; exact hnt (constrainedObj_apply_of_notMem hnot)
    refine ⟨hx₀, fun x hx ↦ ?_⟩
    have h1 := hle x
    rw [constrainedObj_apply_of_mem hx₀, constrainedObj_apply_of_mem hx, map_zero,
      EReal.coe_zero, add_zero, EReal.coe_le_coe_iff] at h1
    exact h1
  · rintro ⟨hx₀, hmin⟩
    rw [constrainedObj_apply_of_mem hx₀]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun x ↦ ?_⟩
    rw [map_zero, EReal.coe_zero, add_zero]
    by_cases hx : x ∈ D
    · rw [constrainedObj_apply_of_mem hx, EReal.coe_le_coe_iff]; exact hmin hx
    · rw [constrainedObj_apply_of_notMem hx]; exact le_top

/-- Subdifferential optimality for $z \mapsto -B(z, q)$ on $\mathcal{D}$. -/
theorem zero_mem_subdifferential_neg_linear_iff {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (D : Set E) (q : F) {x₀ : E} :
    (0 : F) ∈ TauCeti.subdifferential B (constrainedObj D (fun z ↦ -B z q)) x₀ ↔
      x₀ ∈ D ∧ ∀ x ∈ D, B x q ≤ B x₀ q := by
  rw [zero_mem_subdifferential_iff_isMinOn]
  exact and_congr_right fun _ ↦
    ⟨fun h x hx ↦ neg_le_neg_iff.mp (h hx), fun h x hx ↦ neg_le_neg_iff.mpr (h x hx)⟩

/-- Normal-cone equivalence: $0 \in \partial(-B(\cdot, q) + \delta_{\mathcal{D}})(x_0)$ iff
$q \in \partial\delta_{\mathcal{D}}(x_0)$. -/
theorem zero_mem_subdifferential_neg_linear_iff_mem_normalCone {E F : Type*} [AddCommGroup E]
    [Module ℝ E] [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (D : Set E) (q : F)
    {x₀ : E} :
    (0 : F) ∈ TauCeti.subdifferential B (constrainedObj D (fun z ↦ -B z q)) x₀ ↔
      q ∈ TauCeti.subdifferential B (constrainedObj D 0) x₀ := by
  rw [zero_mem_subdifferential_neg_linear_iff, TauCeti.mem_subdifferential_iff]
  constructor
  · rintro ⟨hx₀, hmax⟩
    rw [constrainedObj_apply_of_mem hx₀]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun x ↦ ?_⟩
    by_cases hx : x ∈ D
    · rw [constrainedObj_apply_of_mem hx]
      simp only [Pi.zero_apply, EReal.coe_zero, zero_add, map_sub, LinearMap.sub_apply]
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
      linarith [hmax x hx]
    · rw [constrainedObj_apply_of_notMem hx]; exact le_top
  · rintro ⟨-, hnt, hle⟩
    have hx₀ : x₀ ∈ D := by
      by_contra hnot; exact hnt (constrainedObj_apply_of_notMem hnot)
    refine ⟨hx₀, fun x hx ↦ ?_⟩
    have h1 := hle x
    rw [constrainedObj_apply_of_mem hx₀, constrainedObj_apply_of_mem hx] at h1
    simp only [Pi.zero_apply, EReal.coe_zero, zero_add, map_sub, LinearMap.sub_apply] at h1
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at h1
    linarith

/-- Saddle-point sufficiency from $0 \in \partial\Delta_{\mathcal{D}}(f^0, g^0)$
(Section 4, L2137--2222). -/
theorem isSaddlePoint_of_zero_mem_subdifferential {r T : ℕ} {F : Type*} [AddCommMonoid F]
    [Module ℝ F]
    (B : ((ℝ → Matrix (Fin T) (Fin T) ℂ) × (ℝ → Matrix (Fin T) (Fin T) ℂ)) →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    {d s μ : Fin r → ℕ} {a : ℕ → Fin T → ℂ} {Df Dg : Set (ℝ → Matrix (Fin T) (Fin T) ℂ)}
    {h₀ : ℝ → Fin T → ℂ} {f₀ g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hadm : h₀ ∈ AdmissibleSpectralChars d s μ Df Dg)
    (hopt : IsOptimalSpectralChar d s μ a f₀ g₀ h₀)
    (hsub : (0 : F) ∈ TauCeti.subdifferential B
      (constrainedObj (Df ×ˢ Dg) (fun fg ↦ -minimaxMSE d s μ a h₀ fg.1 fg.2)) (f₀, g₀)) :
    IsSaddlePoint d s μ a Df Dg h₀ f₀ g₀ := by
  obtain ⟨-, hnt, hle⟩ := (TauCeti.mem_subdifferential_iff B).mp hsub
  have hmem0 : (f₀, g₀) ∈ Df ×ˢ Dg := by
    by_contra hnot; exact hnt (constrainedObj_apply_of_notMem hnot)
  refine ⟨hadm, hmem0.1, hmem0.2,
    fun h hh ↦ hopt.2 h (hh f₀ hmem0.1 g₀ hmem0.2), fun f hf g hg ↦ ?_⟩
  have h1 := hle (f, g)
  have hmem : (f, g) ∈ Df ×ˢ Dg := ⟨hf, hg⟩
  rw [constrainedObj_apply_of_mem hmem0, constrainedObj_apply_of_mem hmem, map_zero,
    EReal.coe_zero, add_zero, EReal.coe_le_coe_iff] at h1
  exact neg_le_neg_iff.mp h1

end SubdifferentialCharacterization

/-! ### Section 4: Classical Operator MSE and Lemma 4.1 (`minimax1`) -/

section MinimaxLemma1
variable {r T : ℕ}

/-- Classical operator-form mean-square forecasting error (Section 4, L2041--2048). -/
noncomputable def classicalOperatorMSE (d s μ : Fin r → ℕ)
    (f g : ℝ → Matrix (Fin T) (Fin T) ℂ) (Pinv : ℕ → ℕ → Matrix (Fin T) (Fin T) ℂ)
    (a : ℕ → Fin T → ℂ) : ℝ :=
  let v : ℕ → Fin T → ℂ := fun k ↦ gmCoeffTransform d s μ a k -
    blockMulVec (fourierT d s (fun j ↦ (μ j : ℤ)) f g) (gmFilteredCoeff d s μ a) k
  (seqInner v (blockMulVec Pinv v) + seqInner (blockMulVec (fourierQ d s f g) a) a).re
/-- Definitional unfolding of `classicalOperatorMSE`. -/
lemma classicalOperatorMSE_def (d s μ : Fin r → ℕ)
    (f g : ℝ → Matrix (Fin T) (Fin T) ℂ) (Pinv : ℕ → ℕ → Matrix (Fin T) (Fin T) ℂ)
    (a : ℕ → Fin T → ℂ) :
    classicalOperatorMSE d s μ f g Pinv a =
      let v : ℕ → Fin T → ℂ := fun k ↦ gmCoeffTransform d s μ a k -
        blockMulVec (fourierT d s (fun j ↦ (μ j : ℤ)) f g) (gmFilteredCoeff d s μ a) k
      (seqInner v (blockMulVec Pinv v) + seqInner (blockMulVec (fourierQ d s f g) a) a).re := by
  rfl

/-- **Lemma 4.1 (`minimax1`, L2022--2048)**: $(f^0, g^0)$ are least favorable if they maximize
`classicalOperatorMSE` over $\mathcal{D}_f \times \mathcal{D}_g$. -/
theorem lemma_minimax1 {d s μ : Fin r → ℕ} {a : ℕ → Fin T → ℂ}
    {Df Dg : Set (ℝ → Matrix (Fin T) (Fin T) ℂ)}
    {hOpt : (ℝ → Matrix (Fin T) (Fin T) ℂ) → (ℝ → Matrix (Fin T) (Fin T) ℂ) → (ℝ → Fin T → ℂ)}
    {Pinv : (ℝ → Matrix (Fin T) (Fin T) ℂ) → (ℝ → Matrix (Fin T) (Fin T) ℂ) →
      ℕ → ℕ → Matrix (Fin T) (Fin T) ℂ}
    {f₀ g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hf₀ : f₀ ∈ Df) (hg₀ : g₀ ∈ Dg)
    (hMSE_eq : ∀ f ∈ Df, ∀ g ∈ Dg,
      minimaxMSE d s μ a (hOpt f g) f g = classicalOperatorMSE d s μ f g (Pinv f g) a)
    (hmax : ∀ f ∈ Df, ∀ g ∈ Dg,
      classicalOperatorMSE d s μ f g (Pinv f g) a ≤
        classicalOperatorMSE d s μ f₀ g₀ (Pinv f₀ g₀) a) :
    IsLeastFavorable d s μ a Df Dg hOpt f₀ g₀ :=
  ⟨hf₀, hg₀, fun f hf g hg ↦ by
    rw [hMSE_eq f hf g hg, hMSE_eq f₀ hf₀ g₀ hg₀]; exact hmax f hf g hg⟩

/-- **Lemma 4.1, Part 2 (L2049--2050)**: under convexity of $\mathcal{D}_f, \mathcal{D}_g$, if
$h_{\overline{\mu}}(f^0, g^0) \in H_{\mathcal{D}}$, it is minimax-robust. -/
theorem lemma_minimax1_minimaxRobust {d s μ : Fin r → ℕ} {a : ℕ → Fin T → ℂ}
    {Df Dg : Set (ℝ → Matrix (Fin T) (Fin T) ℂ)}
    {hOpt : (ℝ → Matrix (Fin T) (Fin T) ℂ) → (ℝ → Matrix (Fin T) (Fin T) ℂ) → (ℝ → Fin T → ℂ)}
    {Pinv : (ℝ → Matrix (Fin T) (Fin T) ℂ) → (ℝ → Matrix (Fin T) (Fin T) ℂ) →
      ℕ → ℕ → Matrix (Fin T) (Fin T) ℂ}
    {f₀ g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (ha : IsAdmissibleForecastCoeff a) (hb : IsAdmissibleForecastCoeff (gmCoeffTransform d s μ a))
    (hDf_conv : Convex ℝ Df) (hDg_conv : Convex ℝ Dg)
    (hDf_psd : ∀ f ∈ Df,
      (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (f lam).PosSemidef) ∧
      (∀ i j, AEMeasurable (fun lam ↦ f lam i j) (volume.restrict (Set.Icc (-Real.pi) Real.pi))))
    (hDg_psd : ∀ g ∈ Dg,
      (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (g lam).PosSemidef) ∧
      (∀ i j, AEMeasurable (fun lam ↦ g lam i j) (volume.restrict (Set.Icc (-Real.pi) Real.pi))))
    (hp₀_pd : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      (combinedSpectralDensity d s f₀ g₀ lam).PosDef)
    (hfin : ∀ f ∈ Df, ∀ g ∈ Dg,
      IntervalIntegrable (minimaxMSEIntegrand d s μ a 0 f g) volume (-Real.pi) Real.pi)
    (hOpt_opt : ∀ f ∈ Df, ∀ g ∈ Dg, IsOptimalSpectralChar d s μ a f g (hOpt f g))
    (hf₀ : f₀ ∈ Df) (hg₀ : g₀ ∈ Dg)
    (hMSE_eq : ∀ f ∈ Df, ∀ g ∈ Dg,
      minimaxMSE d s μ a (hOpt f g) f g = classicalOperatorMSE d s μ f g (Pinv f g) a)
    (hmax : ∀ f ∈ Df, ∀ g ∈ Dg,
      classicalOperatorMSE d s μ f g (Pinv f g) a ≤
        classicalOperatorMSE d s μ f₀ g₀ (Pinv f₀ g₀) a)
    (hadm : hOpt f₀ g₀ ∈ AdmissibleSpectralChars d s μ Df Dg) :
    IsMinimaxRobust d s μ a Df Dg (hOpt f₀ g₀) := by
  have hlf := lemma_minimax1 hf₀ hg₀ hMSE_eq hmax
  have hsad := isLeastFavorable_implies_saddlePoint_of_convex ha hb hDf_conv hDg_conv hDf_psd
    hDg_psd hp₀_pd hfin hOpt_opt hlf hadm
  exact (isSaddlePoint_implies_leastFavorable_and_minimaxRobust hsad hOpt_opt hadm).2.1

end MinimaxLemma1

end Papers.arxiv_2511_04905
