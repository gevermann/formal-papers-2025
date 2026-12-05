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

public import Papers.arxiv_2511_04905.OperatorFactorization

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Spectral Characteristic Transformations and Factorized MSE

Spectral characteristic transformations and factorized mean-square error identities for
periodically stationary generalized multiple increment forecasting, together with a
counterexample to the printed factorized MSE display.

Corresponds to `ArXiv-Luz-Mokl-Extrapol.tex` (`arXiv:2511.04905`), Section 3.2
(`\label{simple_sp_char_part1}`, `\label{simple_sp_char_part2}`,
`\label{simple_spectr A_e_st.n_d}`, `\label{simple_poh A_e_st.n_d}`). In
`\label{simple_poh A_e_st.n_d}`, the first two norm terms write $\mathbf{a}_{\overline{\mu}}$ in
place of $\mathbf{a}$ and the cross-terms omit $2\,\mathrm{Re}$; disproved in
`counterexample_printed_simple_poh` and repaired in `factorizedMSE_eq_integral`.
-/

public section

open ComplexConjugate MeasureTheory Matrix
open scoped ComplexOrder InnerProductSpace Topology

namespace Papers.arxiv_2511_04905

/-! ### Section 4: Spectral Characteristic Transformations and Factorized MSE -/

section SpectralAndMSE
variable {m n r T q q' : ℕ}

/-- Anti-causal vector Fourier series $\sum_{k=0}^{\infty} v(k) e^{i\lambda k}$. -/
noncomputable def antiCausalVecSeries (v : ℕ → Fin m → ℂ) (lam : ℝ) : Fin m → ℂ :=
  ∑' k : ℕ, Complex.exp (Complex.I * (lam : ℂ) * (k : ℂ)) • v k
lemma antiCausalVecSeries_def (v : ℕ → Fin m → ℂ) : antiCausalVecSeries v =
    fun lam : ℝ ↦ ∑' k : ℕ, Complex.exp (Complex.I * (lam : ℂ) * (k : ℂ)) • v k := by rfl
@[simp] lemma antiCausalVecSeries_apply (v : ℕ → Fin m → ℂ) (lam : ℝ) :
    antiCausalVecSeries v lam = ∑' k : ℕ, Complex.exp (Complex.I * (lam : ℂ) * (k : ℂ)) • v k :=
  by rfl
/-- Strictly causal vector Fourier series $\sum_{m=1}^{\infty} v(m) e^{-i\lambda m}$. -/
noncomputable def strictCausalVecSeries (v : ℕ → Fin m → ℂ) (lam : ℝ) : Fin m → ℂ :=
  ∑' k : ℕ, Complex.exp (-Complex.I * (lam : ℂ) * ((k + 1 : ℕ) : ℂ)) • v (k + 1)
lemma strictCausalVecSeries_def (v : ℕ → Fin m → ℂ) : strictCausalVecSeries v =
    fun lam : ℝ ↦ ∑' k : ℕ, Complex.exp (-Complex.I * (lam : ℂ) * ((k + 1 : ℕ) : ℂ)) • v (k + 1) :=
  by rfl
@[simp] lemma strictCausalVecSeries_apply (v : ℕ → Fin m → ℂ) (lam : ℝ) :
    strictCausalVecSeries v lam =
      ∑' k : ℕ, Complex.exp (-Complex.I * (lam : ℂ) * ((k + 1 : ℕ) : ℂ)) • v (k + 1) := by rfl
/-- Coefficient sequence $(\theta_{\overline{\mu}}^{\top} D^{\overline{\mu}}\mathbf{a})_m$. -/
noncomputable def rMuCoeff (θ : ℕ → Matrix (Fin T) (Fin q) ℂ) (d s μ : Fin r → ℕ)
    (a : ℕ → Fin T → ℂ) (m : ℕ) : Fin q → ℂ := ∑' p : ℕ, (θ p)ᵀ *ᵥ gmCoeffTransform d s μ a (p + m)
lemma rMuCoeff_def (θ : ℕ → Matrix (Fin T) (Fin q) ℂ) (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ)
    (m : ℕ) : rMuCoeff θ d s μ a m = ∑' p : ℕ, (θ p)ᵀ *ᵥ gmCoeffTransform d s μ a (p + m) := by rfl
/-- Causal coefficient sequence
$(\theta_{\overline{\mu}}^{\top}\widetilde{\mathbf{B}}_{\overline{\mu}})_m$. -/
noncomputable def cMu1Coeff (θ : ℕ → Matrix (Fin T) (Fin q) ℂ) (d s μ : Fin r → ℕ)
    (a : ℕ → Fin T → ℂ) (m : ℕ) : Fin q → ℂ := ∑' p : ℕ, (θ (m + p))ᵀ *ᵥ gmCoeffTransform d s μ a p
lemma cMu1Coeff_def (θ : ℕ → Matrix (Fin T) (Fin q) ℂ) (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ)
    (m : ℕ) : cMu1Coeff θ d s μ a m = ∑' p : ℕ, (θ (m + p))ᵀ *ᵥ gmCoeffTransform d s μ a p := by rfl
/-- Coefficient sequence $(\widetilde{\Phi}\mathbf{x})_m = \sum_k \phi(m+k)^{\top}\mathbf{x}(k)$. -/
noncomputable def phiTildeCoeff (φ : ℕ → Matrix (Fin T) (Fin q') ℂ) (x : ℕ → Fin T → ℂ) (m : ℕ) :
    Fin q' → ℂ := ∑' k : ℕ, (φ (m + k))ᵀ *ᵥ x k
lemma phiTildeCoeff_def (φ : ℕ → Matrix (Fin T) (Fin q') ℂ) (x : ℕ → Fin T → ℂ) (m : ℕ) :
    phiTildeCoeff φ x m = ∑' k : ℕ, (φ (m + k))ᵀ *ᵥ x k := by rfl
/-- Coefficient sequence $(\overline{\psi}_{\overline{\mu}}\mathbf{C}_{\mu, g})_m$. -/
noncomputable def cMuGCoeff (ψ : ℕ → Matrix (Fin q) (Fin T) ℂ) (φ : ℕ → Matrix (Fin T) (Fin q') ℂ)
    (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (m : ℕ) : Fin q → ℂ :=
  ∑' k : ℕ, (ψ k).map star *ᵥ
    ∑' l : ℕ, (noiseAutocovCoeff φ ((k + m + l : ℕ) : ℤ)).map star *ᵥ gmFilteredCoeff d s μ a l
lemma cMuGCoeff_def (ψ : ℕ → Matrix (Fin q) (Fin T) ℂ) (φ : ℕ → Matrix (Fin T) (Fin q') ℂ)
    (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (m : ℕ) :
    cMuGCoeff ψ φ d s μ a m = ∑' k : ℕ, (ψ k).map star *ᵥ ∑' l : ℕ,
      (noiseAutocovCoeff φ ((k + m + l : ℕ) : ℤ)).map star *ᵥ gmFilteredCoeff d s μ a l := by rfl
/-- Classical spectral characteristic $\vec{h}_{\overline{\mu}}(\lambda)$ of the optimal
linear forecast functional. -/
noncomputable def classicalSpectralChar (d s μ : Fin r → ℕ) (f g : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (θ : ℕ → Matrix (Fin T) (Fin q) ℂ) (a : ℕ → Fin T → ℂ) (lam : ℝ) : Fin T → ℂ :=
  let μz : Fin r → ℤ := fun j ↦ (μ j : ℤ)
  let Q := blockMatMul (blockConj (lowerBlockToeplitz θ)) (blockTranspose (lowerBlockToeplitz θ))
  (gmFreqChar d s μz lam / gmBeta d s lam) • antiCausalVecSeries (gmCoeffTransform d s μ a) lam -
    (starRingEnd ℂ (gmBeta d s lam) / starRingEnd ℂ (gmFreqChar d s μz lam)) •
      ((combinedSpectralDensity d s f g lam)⁻¹ᵀ *ᵥ
        ((g lam)ᵀ *ᵥ antiCausalVecSeries (gmFilteredCoeff d s μ a) lam +
          antiCausalVecSeries (fun k ↦ blockMulVec Q (gmCoeffTransform d s μ a) k -
            blockMulVec (blockMatMul Q (fourierT d s μz f g)) (gmFilteredCoeff d s μ a) k) lam))
lemma classicalSpectralChar_def (d s μ : Fin r → ℕ) (f g : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (θ : ℕ → Matrix (Fin T) (Fin q) ℂ) (a : ℕ → Fin T → ℂ) (lam : ℝ) :
    classicalSpectralChar d s μ f g θ a lam =
      let μz : Fin r → ℤ := fun j ↦ (μ j : ℤ)
      let Q := blockMatMul (blockConj (lowerBlockToeplitz θ))
        (blockTranspose (lowerBlockToeplitz θ))
      (gmFreqChar d s μz lam / gmBeta d s lam) •
          antiCausalVecSeries (gmCoeffTransform d s μ a) lam -
        (starRingEnd ℂ (gmBeta d s lam) / starRingEnd ℂ (gmFreqChar d s μz lam)) •
          ((combinedSpectralDensity d s f g lam)⁻¹ᵀ *ᵥ
            ((g lam)ᵀ *ᵥ antiCausalVecSeries (gmFilteredCoeff d s μ a) lam +
              antiCausalVecSeries (fun k ↦ blockMulVec Q (gmCoeffTransform d s μ a) k -
                blockMulVec (blockMatMul Q (fourierT d s μz f g))
                  (gmFilteredCoeff d s μ a) k) lam)) := by rfl
/-- Factorized spectral characteristic $\vec{h}_{\overline{\mu}}(\lambda)$ expressed via the
canonical spectral factors. -/
noncomputable def factorizedSpectralChar (d s μ : Fin r → ℕ) (ψ : ℕ → Matrix (Fin q) (Fin T) ℂ)
    (θ : ℕ → Matrix (Fin T) (Fin q) ℂ) (φ : ℕ → Matrix (Fin T) (Fin q') ℂ)
    (a : ℕ → Fin T → ℂ) (lam : ℝ) : Fin T → ℂ :=
  (gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam / gmBeta d s lam) • ((causalMatrixSeries ψ lam)ᵀ *ᵥ
    (strictCausalVecSeries (cMu1Coeff θ d s μ a) lam -
      strictCausalVecSeries (cMuGCoeff ψ φ d s μ a) lam))
lemma factorizedSpectralChar_def (d s μ : Fin r → ℕ) (ψ : ℕ → Matrix (Fin q) (Fin T) ℂ)
    (θ : ℕ → Matrix (Fin T) (Fin q) ℂ) (φ : ℕ → Matrix (Fin T) (Fin q') ℂ) (a : ℕ → Fin T → ℂ)
    (lam : ℝ) : factorizedSpectralChar d s μ ψ θ φ a lam =
      (gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam / gmBeta d s lam) • ((causalMatrixSeries ψ lam)ᵀ *ᵥ
        (strictCausalVecSeries (cMu1Coeff θ d s μ a) lam -
          strictCausalVecSeries (cMuGCoeff ψ φ d s μ a) lam)) := by rfl
/-- Residual spectral characteristic $\widetilde{\vec{h}}_{\overline{\mu}}(\lambda)$. -/
noncomputable def factorizedResidualSpectralChar (d s μ : Fin r → ℕ)
    (ψ : ℕ → Matrix (Fin q) (Fin T) ℂ) (θ : ℕ → Matrix (Fin T) (Fin q) ℂ)
    (φ : ℕ → Matrix (Fin T) (Fin q') ℂ) (a : ℕ → Fin T → ℂ) (lam : ℝ) : Fin T → ℂ :=
  (gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam / gmBeta d s lam) • ((causalMatrixSeries ψ lam)ᵀ *ᵥ
    (antiCausalVecSeries (rMuCoeff θ d s μ a) lam +
      strictCausalVecSeries (cMuGCoeff ψ φ d s μ a) lam))
lemma factorizedResidualSpectralChar_def (d s μ : Fin r → ℕ) (ψ : ℕ → Matrix (Fin q) (Fin T) ℂ)
    (θ : ℕ → Matrix (Fin T) (Fin q) ℂ) (φ : ℕ → Matrix (Fin T) (Fin q') ℂ) (a : ℕ → Fin T → ℂ)
    (lam : ℝ) : factorizedResidualSpectralChar d s μ ψ θ φ a lam =
      (gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam / gmBeta d s lam) • ((causalMatrixSeries ψ lam)ᵀ *ᵥ
        (antiCausalVecSeries (rMuCoeff θ d s μ a) lam +
          strictCausalVecSeries (cMuGCoeff ψ φ d s μ a) lam)) := by rfl
/-- Sequence $\ell^2$ norm squared $\|\mathbf{x}\|^2 = \sum_{k=0}^{\infty}\sum_p |x(k)_p|^2$. -/
noncomputable def seqL2NormSq (x : ℕ → Fin m → ℂ) : ℝ := ∑' k : ℕ, ∑ p : Fin m, ‖x k p‖ ^ 2
lemma seqL2NormSq_def (x : ℕ → Fin m → ℂ) : seqL2NormSq x = ∑' k, ∑ p, ‖x k p‖ ^ 2 := by rfl
/-- Tail $\ell^2$ norm squared $\|\mathbf{x}\|_1^2 = \sum_{k=1}^{\infty}\sum_p |x(k)_p|^2$. -/
noncomputable def seqL2NormSqOne (x : ℕ → Fin m → ℂ) : ℝ := ∑' k : ℕ, ∑ p : Fin m, ‖x (k + 1) p‖ ^ 2
lemma seqL2NormSqOne_def (x : ℕ → Fin m → ℂ) :
    seqL2NormSqOne x = ∑' k, ∑ p, ‖x (k + 1) p‖ ^ 2 := by rfl
/-- Sequence $\ell^2$ inner product $\langle\mathbf{x}, \mathbf{y}\rangle$. -/
noncomputable def seqInner (x y : ℕ → Fin m → ℂ) : ℂ := ∑' k : ℕ, ∑ p : Fin m, x k p * star (y k p)
lemma seqInner_def (x y : ℕ → Fin m → ℂ) : seqInner x y = ∑' k, ∑ p, x k p * star (y k p) := by rfl
/-- Tail $\ell^2$ inner product $\langle\mathbf{x}, \mathbf{y}\rangle_1$. -/
noncomputable def seqInnerOne (x y : ℕ → Fin m → ℂ) : ℂ :=
  ∑' k : ℕ, ∑ p : Fin m, x (k + 1) p * star (y (k + 1) p)
lemma seqInnerOne_def (x y : ℕ → Fin m → ℂ) :
    seqInnerOne x y = ∑' k, ∑ p, x (k + 1) p * star (y (k + 1) p) := by rfl
/-- Four-term spectral integral representation of the mean-square forecasting error. -/
noncomputable def factorizedMSEIntegral (d s μ : Fin r → ℕ) (f g : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (ψ : ℕ → Matrix (Fin q) (Fin T) ℂ) (θ : ℕ → Matrix (Fin T) (Fin q) ℂ)
    (φ : ℕ → Matrix (Fin T) (Fin q') ℂ) (a : ℕ → Fin T → ℂ) : ℂ :=
  let μz : Fin r → ℤ := fun j ↦ (μ j : ℤ); let c := ((2 * Real.pi : ℝ) : ℂ)⁻¹
  let ht := factorizedResidualSpectralChar d s μ ψ θ φ a
  c * (∫ lam in (-Real.pi)..Real.pi,
      antiCausalVecSeries a lam ⬝ᵥ (g lam *ᵥ star (antiCausalVecSeries a lam))) +
    c * (∫ lam in (-Real.pi)..Real.pi,
      ht lam ⬝ᵥ (combinedSpectralDensity d s f g lam *ᵥ star (ht lam))) -
    c * (∫ lam in (-Real.pi)..Real.pi, (gmBeta d s lam / gmFreqChar d s μz lam) *
      (ht lam ⬝ᵥ (g lam *ᵥ star (antiCausalVecSeries (gmFilteredCoeff d s μ a) lam)))) -
    c * (∫ lam in (-Real.pi)..Real.pi,
      (starRingEnd ℂ (gmBeta d s lam) / starRingEnd ℂ (gmFreqChar d s μz lam)) *
        (antiCausalVecSeries (gmFilteredCoeff d s μ a) lam ⬝ᵥ (g lam *ᵥ star (ht lam))))
lemma factorizedMSEIntegral_def (d s μ : Fin r → ℕ) (f g : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (ψ : ℕ → Matrix (Fin q) (Fin T) ℂ) (θ : ℕ → Matrix (Fin T) (Fin q) ℂ)
    (φ : ℕ → Matrix (Fin T) (Fin q') ℂ) (a : ℕ → Fin T → ℂ) :
    factorizedMSEIntegral d s μ f g ψ θ φ a =
      let μz : Fin r → ℤ := fun j ↦ (μ j : ℤ); let c := ((2 * Real.pi : ℝ) : ℂ)⁻¹
      let ht := factorizedResidualSpectralChar d s μ ψ θ φ a
      c * (∫ lam in (-Real.pi)..Real.pi,
          antiCausalVecSeries a lam ⬝ᵥ (g lam *ᵥ star (antiCausalVecSeries a lam))) +
        c * (∫ lam in (-Real.pi)..Real.pi,
          ht lam ⬝ᵥ (combinedSpectralDensity d s f g lam *ᵥ star (ht lam))) -
        c * (∫ lam in (-Real.pi)..Real.pi, (gmBeta d s lam / gmFreqChar d s μz lam) *
          (ht lam ⬝ᵥ (g lam *ᵥ star (antiCausalVecSeries (gmFilteredCoeff d s μ a) lam)))) -
        c * (∫ lam in (-Real.pi)..Real.pi,
          (starRingEnd ℂ (gmBeta d s lam) / starRingEnd ℂ (gmFreqChar d s μz lam)) *
            (antiCausalVecSeries (gmFilteredCoeff d s μ a) lam ⬝ᵥ (g lam *ᵥ star (ht lam)))) :=
  by rfl
/-- Exact factorized mean-square error formula: $\|\Phi^{\top}\mathbf{a}\|^2 +
\|\widetilde{\Phi}\mathbf{a}\|_1^2 + \|\theta^{\top}D^{\overline{\mu}}\mathbf{a}\|^2 -
\|\overline{\psi}\mathbf{C}_{\mu,g}\|_1^2 -
2\,\mathrm{Re}\langle\theta^{\top}D^{\overline{\mu}}\mathbf{a},
\mathbf{Z}\mathbf{a}_{\overline{\mu}}\rangle$. -/
noncomputable def factorizedMSE (d s μ : Fin r → ℕ) (ψ : ℕ → Matrix (Fin q) (Fin T) ℂ)
    (θ : ℕ → Matrix (Fin T) (Fin q) ℂ) (φ : ℕ → Matrix (Fin T) (Fin q') ℂ)
    (a : ℕ → Fin T → ℂ) : ℝ :=
  seqL2NormSq (blockMulVec (blockTranspose (lowerBlockToeplitz φ)) a) +
    seqL2NormSqOne (phiTildeCoeff φ a) + seqL2NormSq (rMuCoeff θ d s μ a) -
    seqL2NormSqOne (cMuGCoeff ψ φ d s μ a) -
    2 * (seqInner (rMuCoeff θ d s μ a) (blockMulVec (blockZ ψ φ) (gmFilteredCoeff d s μ a))).re
lemma factorizedMSE_def (d s μ : Fin r → ℕ) (ψ : ℕ → Matrix (Fin q) (Fin T) ℂ)
    (θ : ℕ → Matrix (Fin T) (Fin q) ℂ) (φ : ℕ → Matrix (Fin T) (Fin q') ℂ) (a : ℕ → Fin T → ℂ) :
    factorizedMSE d s μ ψ θ φ a =
      seqL2NormSq (blockMulVec (blockTranspose (lowerBlockToeplitz φ)) a) +
        seqL2NormSqOne (phiTildeCoeff φ a) + seqL2NormSq (rMuCoeff θ d s μ a) -
        seqL2NormSqOne (cMuGCoeff ψ φ d s μ a) - 2 * (seqInner (rMuCoeff θ d s μ a)
          (blockMulVec (blockZ ψ φ) (gmFilteredCoeff d s μ a))).re := by rfl

section
variable {d s : Fin r → ℕ} {f g : ℝ → Matrix (Fin T) (Fin T) ℂ}
  {ψ : ℕ → Matrix (Fin q) (Fin T) ℂ} {θ : ℕ → Matrix (Fin T) (Fin q) ℂ}
  {φ : ℕ → Matrix (Fin T) (Fin q') ℂ} {a x : ℕ → Fin T → ℂ}

private lemma norm_exp_I_int (lam : ℝ) (k : ℤ) :
    ‖Complex.exp (Complex.I * (lam : ℂ) * (k : ℂ))‖ = 1 := by
  rw [Complex.norm_exp, show (Complex.I * (lam : ℂ) * (k : ℂ)).re = 0 by simp, Real.exp_zero]
private lemma norm_exp_neg_I_nat (lam : ℝ) (k : ℕ) :
    ‖Complex.exp (-Complex.I * (lam : ℂ) * (k : ℂ))‖ = 1 := by
  simpa [mul_neg, neg_mul] using norm_exp_I_int lam (-(k : ℤ))
private lemma summable_vec_entry_norm_of_l1 {v : ℕ → Fin m → ℂ} (hv : Summable fun k ↦ ‖v k‖)
    (p : Fin m) : Summable fun k ↦ ‖v k p‖ :=
  hv.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ norm_le_pi_norm (v k) p
private lemma antiCausalVecSeries_entry {v : ℕ → Fin m → ℂ} (hv : ∀ p, Summable fun k ↦ ‖v k p‖)
    (lam : ℝ) (p : Fin m) : antiCausalVecSeries v lam p =
      ∑' k : ℕ, Complex.exp (Complex.I * (lam : ℂ) * (k : ℂ)) * v k p :=
  vec_tsum_entry (fun a ↦ Summable.of_norm <| (hv a).congr fun k ↦ by
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, show ‖Complex.exp (Complex.I * (lam : ℂ) *
      ((k : ℕ) : ℂ))‖ = 1 by simpa using norm_exp_I_int lam k, one_mul]) p
private lemma strictCausalVecSeries_entry {v : ℕ → Fin m → ℂ} (hv : ∀ p, Summable fun k ↦ ‖v k p‖)
    (lam : ℝ) (p : Fin m) : strictCausalVecSeries v lam p =
      ∑' k : ℕ, Complex.exp (-Complex.I * (lam : ℂ) * ((k + 1 : ℕ) : ℂ)) * v (k + 1) p :=
  vec_tsum_entry (fun a ↦ Summable.of_norm <| ((summable_nat_add_iff 1).mpr (hv a)).congr fun k ↦ by
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_exp_neg_I_nat lam, one_mul]) p
private lemma antiCausalVecSeries_sub {u v : ℕ → Fin m → ℂ} (hu : ∀ p, Summable fun k ↦ ‖u k p‖)
    (hv : ∀ p, Summable fun k ↦ ‖v k p‖) (lam : ℝ) :
    antiCausalVecSeries (fun k ↦ u k - v k) lam =
      antiCausalVecSeries u lam - antiCausalVecSeries v lam := by
  have hs : ∀ {w : ℕ → Fin m → ℂ}, (∀ p, Summable fun k ↦ ‖w k p‖) →
      Summable fun k : ℕ ↦ Complex.exp (Complex.I * (lam : ℂ) * (k : ℂ)) • w k := fun hw ↦
    Pi.summable.mpr fun p ↦ Summable.of_norm <| (hw p).congr fun k ↦ by
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, show ‖Complex.exp (Complex.I * (lam : ℂ) *
        ((k : ℕ) : ℂ))‖ = 1 by simpa using norm_exp_I_int lam k, one_mul]
  rw [antiCausalVecSeries_apply, antiCausalVecSeries_apply, antiCausalVecSeries_apply,
    ← (hs hu).tsum_sub (hs hv)]
  exact tsum_congr fun _ ↦ smul_sub _ _ _
private def vecPosCoeff (v : ℕ → Fin m → ℂ) (k : ℤ) : Fin m → ℂ := if 0 ≤ k then v k.toNat else 0
private lemma summable_vecPosCoeff {v : ℕ → Fin m → ℂ} (hv : ∀ p, Summable fun k ↦ ‖v k p‖)
    (p : Fin m) : Summable fun k : ℤ ↦ ‖vecPosCoeff v k p‖ :=
  (summable_int_ite_nonneg (hv p)).congr fun k ↦ by by_cases hk : 0 ≤ k <;> simp [vecPosCoeff, hk]
private lemma antiCausalVecSeries_eq_twoSided {v : ℕ → Fin m → ℂ}
    (hv : ∀ p, Summable fun k ↦ ‖v k p‖) (lam : ℝ) :
    antiCausalVecSeries v lam = twoSidedVec (vecPosCoeff v) lam := by
  ext p; rw [antiCausalVecSeries_entry hv, twoSidedVec_apply,
    tsum_int_of_nonneg (fun _ hk ↦ by simp [vecPosCoeff, not_le.mpr hk])]
  exact tsum_congr fun _ ↦ by simp [vecPosCoeff]
private lemma twoSidedVec_split {w : ℤ → Fin m → ℂ} (hw : ∀ p, Summable fun k : ℤ ↦ ‖w k p‖)
    (lam : ℝ) : twoSidedVec w lam = antiCausalVecSeries (fun k ↦ w (k : ℤ)) lam +
      strictCausalVecSeries (fun k ↦ w (-(k : ℤ))) lam := by
  ext p; rw [twoSidedVec_apply, Pi.add_apply,
    antiCausalVecSeries_entry (v := fun k ↦ w (k : ℤ))
      (fun a ↦ ((hw a).comp_injective Int.ofNat_injective).congr fun _ ↦ rfl),
    strictCausalVecSeries_entry (v := fun k ↦ w (-(k : ℤ)))
      (fun a ↦ (((Equiv.neg ℤ).summable_iff.mpr (hw a)).comp_injective Int.ofNat_injective).congr
        fun _ ↦ rfl), tsum_int_split (by simpa [norm_exp_I_int lam] using hw p)]
  exact congrArg (_ + ·) (tsum_congr fun _ ↦ by
    simp only [Int.cast_neg, Int.cast_natCast]; congr 2; ring)
private def glueSeq (u₁ u₂ : ℕ → Fin m → ℂ) (k : ℤ) : Fin m → ℂ :=
  if 0 ≤ k then u₁ k.toNat else u₂ (-k).toNat
private lemma glueSeq_neg_succ (u₁ u₂ : ℕ → Fin m → ℂ) (n : ℕ) :
    glueSeq u₁ u₂ (-((n + 1 : ℕ) : ℤ)) = u₂ (n + 1) := by
  rw [glueSeq, ite_eq_right_iff.mpr (by omega), neg_neg, Int.toNat_natCast]
private lemma twoSidedVec_split_parseval {u₁ u₂ v₁ v₂ : ℕ → Fin m → ℂ}
    (hu₁ : ∀ p, Summable fun k ↦ ‖u₁ k p‖) (hu₂ : ∀ p, Summable fun k ↦ ‖u₂ k p‖)
    (hv₁ : ∀ p, Summable fun k ↦ ‖v₁ k p‖) (hv₂ : ∀ p, Summable fun k ↦ ‖v₂ k p‖) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ lam in (-Real.pi)..Real.pi,
      (antiCausalVecSeries u₁ lam + strictCausalVecSeries u₂ lam) ⬝ᵥ
        star (antiCausalVecSeries v₁ lam + strictCausalVecSeries v₂ lam)) =
      seqInner u₁ v₁ + seqInnerOne u₂ v₂ := by
  have hg : ∀ (w₁ w₂ : ℕ → Fin m → ℂ), (∀ p, Summable fun k ↦ ‖w₁ k p‖) →
      (∀ p, Summable fun k ↦ ‖w₂ k p‖) → (∀ p, Summable fun k : ℤ ↦ ‖glueSeq w₁ w₂ k p‖) ∧
      ∀ lam, antiCausalVecSeries w₁ lam + strictCausalVecSeries w₂ lam =
        twoSidedVec (glueSeq w₁ w₂) lam := fun w₁ w₂ h1 h2 ↦
    have hs : ∀ p, Summable fun k : ℤ ↦ ‖glueSeq w₁ w₂ k p‖ := fun p ↦
      summable_int_iff_summable_nat_and_neg.mpr ⟨by simpa [glueSeq] using h1 p,
        (summable_nat_add_iff 1).mp <| ((summable_nat_add_iff 1).mpr (h2 p)).congr fun n ↦ by
          rw [glueSeq_neg_succ]⟩
    ⟨hs, fun lam ↦ by
      rw [twoSidedVec_split hs]; exact congrArg₂ (· + ·)
        (congrArg (fun f ↦ antiCausalVecSeries f lam) (funext fun _ ↦ by simp [glueSeq]))
        (by rw [strictCausalVecSeries_apply, strictCausalVecSeries_apply]
            exact tsum_congr fun _ ↦ by rw [glueSeq_neg_succ])⟩
  have ⟨hu, hsu⟩ := hg u₁ u₂ hu₁ hu₂; have ⟨hv, hsv⟩ := hg v₁ v₂ hv₁ hv₂
  simp_rw [hsu, hsv, twoSidedVec_parseval hu hv]
  rw [tsum_int_split ((summable_sum fun p _ ↦ (summable_norm_mul_right (hu p)
        (C := ∑' j : ℤ, ‖glueSeq v₁ v₂ j p‖) fun k ↦ by
          simpa using Summable.le_tsum (hv p) k fun _ _ ↦ norm_nonneg _).congr fun _ ↦ by simp
      ).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun _ ↦ norm_sum_le _ _),
    seqInner_def, seqInnerOne_def]
  exact congrArg₂ (· + ·) (tsum_congr fun _ ↦ by simp [glueSeq])
    (tsum_congr fun _ ↦ by rw [glueSeq_neg_succ, glueSeq_neg_succ])
private lemma seqInner_self_eq_seqL2NormSq (v : ℕ → Fin m → ℂ) :
    seqInner v v = (seqL2NormSq v : ℂ) := by
  rw [seqInner_def, seqL2NormSq_def, Complex.ofReal_tsum]
  exact tsum_congr fun _ ↦ by
    rw [Complex.ofReal_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
private lemma seqInnerOne_self_eq_seqL2NormSqOne (v : ℕ → Fin m → ℂ) :
    seqInnerOne v v = (seqL2NormSqOne v : ℂ) := by
  simpa only [seqInnerOne_def, seqL2NormSqOne_def, seqInner_def, seqL2NormSq_def] using
    seqInner_self_eq_seqL2NormSq (fun k ↦ v (k + 1))
private lemma blockMulVec_transpose_lowerBlockToeplitz (c : ℕ → Matrix (Fin m) (Fin n) ℂ)
    (v : ℕ → Fin m → ℂ) (p : ℕ) :
    blockMulVec (blockTranspose (lowerBlockToeplitz c)) v p = ∑' k : ℕ, (c k)ᵀ *ᵥ v (k + p) := by
  rw [blockMulVec_apply, ← tsum_ite_le p fun k ↦ (c k)ᵀ *ᵥ v (k + p)]
  exact tsum_congr fun l ↦ by by_cases hpl : p ≤ l <;> simp [hpl, Nat.sub_add_cancel]

private lemma causal_mulVec_antiCausal {c : ℕ → Matrix (Fin m) (Fin n) ℂ} {v : ℕ → Fin m → ℂ}
    (hc : IsSummableMatrixSeq c) (hv : ∀ b, Summable fun j ↦ ‖v j b‖) :
    (∀ a, Summable fun p ↦ ‖(∑' k : ℕ, (c k)ᵀ *ᵥ v (k + p)) a‖) ∧
      (∀ a, Summable fun p ↦ ‖(∑' k : ℕ, (c (p + k))ᵀ *ᵥ v k) a‖) ∧
      ∀ lam : ℝ, (causalMatrixSeries c lam)ᵀ *ᵥ antiCausalVecSeries v lam =
        antiCausalVecSeries (fun p ↦ ∑' k : ℕ, (c k)ᵀ *ᵥ v (k + p)) lam +
          strictCausalVecSeries (fun p ↦ ∑' k : ℕ, (c (p + k))ᵀ *ᵥ v k) lam := by
  have ⟨hCs, hCser⟩ := twoSidedMat_mulVec (A := fun l ↦ (causalNegCoeff c l)ᵀ)
    (fun a u ↦ summable_causalNegCoeff hc u a) (summable_vecPosCoeff hv)
  have hstep : ∀ (k : ℤ) (a : Fin n), twoSidedVecConv (fun l ↦ (causalNegCoeff c l)ᵀ)
      (vecPosCoeff v) k a = ∑ u : Fin m, ∑' p : ℕ, (c p)ᵀ a u * vecPosCoeff v (k + (p : ℤ)) u :=
    fun k a ↦ by
      rw [twoSidedVecConv_apply]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp_rw [Matrix.transpose_apply]; rw [causalNegCoeff_tsum_mul]
      exact tsum_congr fun _ ↦ by simp [sub_neg_eq_add]
  have hfwd : ∀ p : ℕ, twoSidedVecConv (fun l ↦ (causalNegCoeff c l)ᵀ) (vecPosCoeff v) (p : ℤ) =
      ∑' k : ℕ, (c k)ᵀ *ᵥ v (k + p) := fun p ↦ by
    ext a; rw [hstep, vec_tsum_mulVec_entry (F := fun k ↦ (c k)ᵀ) (v := fun k ↦ v (k + p))
      (fun a u ↦ summable_norm_mul_right (hc.summable_entry_norm u a) fun k ↦
        Summable.le_tsum (hv u) (k + p) fun _ _ ↦ norm_nonneg _) a]
    exact Finset.sum_congr rfl fun _ _ ↦ tsum_congr fun k ↦ by
      simp [vecPosCoeff, show (0 : ℤ) ≤ (p : ℤ) + (k : ℤ) by omega,
        show ((p : ℤ) + (k : ℤ)).toNat = k + p by omega]
  have hbwd : ∀ j : ℕ, twoSidedVecConv (fun l ↦ (causalNegCoeff c l)ᵀ) (vecPosCoeff v)
      (-((j + 1 : ℕ) : ℤ)) = ∑' k : ℕ, (c (j + 1 + k))ᵀ *ᵥ v k := fun j ↦ by
    ext a; rw [hstep, vec_tsum_mulVec_entry (F := fun k ↦ (c (j + 1 + k))ᵀ) (v := v)
      (fun a u ↦ summable_norm_mul_left (hv u) fun _ ↦
        Summable.le_tsum (hc.summable_entry_norm u a) _ fun _ _ ↦ norm_nonneg _) a]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← tsum_ite_le (j + 1) fun k ↦ (c (j + 1 + k))ᵀ a u * v k u]
    exact tsum_congr fun p ↦ by
      by_cases hp : j + 1 ≤ p
      · simp only [vecPosCoeff, hp, ↓reduceIte,
          show (0 : ℤ) ≤ -((j + 1 : ℕ) : ℤ) + (p : ℤ) by omega,
          show (-((j + 1 : ℕ) : ℤ) + (p : ℤ)).toNat = p - (j + 1) by omega,
          show j + 1 + (p - (j + 1)) = p by omega]
      · simp only [vecPosCoeff, hp, ↓reduceIte,
          show ¬ (0 : ℤ) ≤ -((j + 1 : ℕ) : ℤ) + (p : ℤ) by omega, Pi.zero_apply, mul_zero]
  refine ⟨fun a ↦ ((hCs a).comp_injective Int.ofNat_injective).congr fun p ↦ by simp [hfwd p],
    fun a ↦ (summable_nat_add_iff 1).mp <| ((hCs a).comp_injective
      fun x y (h : -((x + 1 : ℕ) : ℤ) = -((y + 1 : ℕ) : ℤ)) ↦ by omega).congr fun j ↦ by
        dsimp only [Function.comp_apply]; rw [hbwd j], fun lam ↦ ?_⟩
  rw [causalMatrixSeries_transpose_eq_twoSided hc, antiCausalVecSeries_eq_twoSided hv, hCser,
    twoSidedVec_split hCs]
  exact congrArg₂ (· + ·) (congrArg (fun f ↦ antiCausalVecSeries f lam) (funext hfwd))
    (by rw [strictCausalVecSeries_apply, strictCausalVecSeries_apply]
        exact tsum_congr fun j ↦ by rw [hbwd j])

private lemma antiCausal_conj_blockMulVec {c : ℕ → Matrix (Fin m) (Fin n) ℂ} {v : ℕ → Fin n → ℂ}
    (hc : IsSummableMatrixSeq c) (hv : ∀ b, Summable fun j ↦ ‖v j b‖) :
    (∀ a, Summable fun k ↦ ‖blockMulVec (blockConj (lowerBlockToeplitz c)) v k a‖) ∧
      ∀ lam : ℝ, antiCausalVecSeries (blockMulVec (blockConj (lowerBlockToeplitz c)) v) lam =
        (causalMatrixSeries c lam).map star *ᵥ antiCausalVecSeries v lam := by
  have ⟨hCs, hser⟩ := twoSidedMat_mulVec (summable_causalPosConjCoeff hc) (summable_vecPosCoeff hv)
  have hconv : ∀ k : ℤ, twoSidedVecConv (causalPosConjCoeff c) (vecPosCoeff v) k =
      vecPosCoeff (blockMulVec (blockConj (lowerBlockToeplitz c)) v) k := fun k ↦ by
    ext a; rw [twoSidedVecConv_apply]; by_cases hk : 0 ≤ k
    · rw [show vecPosCoeff (blockMulVec (blockConj (lowerBlockToeplitz c)) v) k a =
          ∑ j ∈ Finset.range (k.toNat + 1), ∑ u : Fin n, (c (k.toNat - j)).map star a u * v j u by
            rw [vecPosCoeff, ite_eq_left_iff.mpr fun h ↦ absurd hk h, blockMulVec_apply,
              tsum_eq_sum (s := Finset.range (k.toNat + 1)) fun j hj ↦ by
                rw [Finset.mem_range, not_lt] at hj; simp [show ¬ j ≤ k.toNat by omega]]
            simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, blockConj_apply,
              lowerBlockToeplitz_apply]
            exact Finset.sum_congr rfl fun j hj ↦ by
              rw [Finset.mem_range] at hj; simp [show j ≤ k.toNat by omega], Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [causalPosConjCoeff_tsum_mul, tsum_eq_sum (s := Finset.range (k.toNat + 1)) fun l hl ↦ by
          rw [Finset.mem_range, not_lt] at hl
          simp only [vecPosCoeff, show ¬ 0 ≤ k - (l : ℤ) by omega, ↓reduceIte, Pi.zero_apply,
            mul_zero],
        ← Finset.sum_range_reflect]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [Finset.mem_range] at hj
        simp only [vecPosCoeff, show k.toNat + 1 - 1 - j = k.toNat - j by omega,
          show 0 ≤ k - ((k.toNat - j : ℕ) : ℤ) by omega, ↓reduceIte,
          show (k - ((k.toNat - j : ℕ) : ℤ)).toNat = j by omega]
    · rw [show vecPosCoeff (blockMulVec (blockConj (lowerBlockToeplitz c)) v) k a = 0 by
        simp [vecPosCoeff, hk]]
      exact Finset.sum_eq_zero fun _ _ ↦ (tsum_congr fun l ↦ by
        by_cases hl : 0 ≤ l
        · simp only [vecPosCoeff, show ¬ 0 ≤ k - l by omega, ↓reduceIte, Pi.zero_apply, mul_zero]
        · simp [causalPosConjCoeff_apply, hl]).trans tsum_zero
  have hsum : ∀ a, Summable fun k ↦ ‖blockMulVec (blockConj (lowerBlockToeplitz c)) v k a‖ :=
    fun a ↦ ((hCs a).comp_injective Int.ofNat_injective).congr fun _ ↦ by simp [hconv, vecPosCoeff]
  exact ⟨hsum, fun lam ↦ by
    rw [antiCausalVecSeries_eq_twoSided hsum, causalMatrixSeries_conj_eq_twoSided hc,
      antiCausalVecSeries_eq_twoSided hv, hser]
    exact congrArg (fun f ↦ twoSidedVec f lam) (funext hconv).symm⟩

private lemma zSeq_mulVec_antiCausal (hψ : IsSummableMatrixSeq ψ) (hφ : IsSummableMatrixSeq φ)
    (hx : ∀ b, Summable fun j ↦ ‖x j b‖) :
    let cG : ℕ → Fin q → ℂ := fun m ↦ ∑' k : ℕ, (ψ k).map star *ᵥ
      ∑' l : ℕ, (noiseAutocovCoeff φ ((k + m + l : ℕ) : ℤ)).map star *ᵥ x l
    (∀ a, Summable fun k ↦ ‖blockMulVec (blockZ ψ φ) x k a‖) ∧ (∀ a, Summable fun m ↦ ‖cG m a‖) ∧
      ∀ lam : ℝ, twoSidedMat (zSeq ψ φ) lam *ᵥ antiCausalVecSeries x lam =
        antiCausalVecSeries (blockMulVec (blockZ ψ φ) x) lam + strictCausalVecSeries cG lam := by
  intro cG; have ⟨hg_sum, _⟩ := causalMatrixSeries_mul_conjTranspose_eq_noiseAutocov hφ
  have ⟨hz_sum, hbz, _⟩ := psi_conj_mul_g_conj_eq_zSeq_series hψ hφ
  have ⟨hCs, hCser⟩ := twoSidedMat_mulVec hz_sum (summable_vecPosCoeff hx)
  have hshift : ∀ (m : ℤ) (a : Fin q), twoSidedVecConv (zSeq ψ φ) (vecPosCoeff x) m a =
      ∑ u : Fin T, ∑' j : ℕ, zSeq ψ φ (m - (j : ℤ)) a u * x j u := fun m a ↦ by
    rw [twoSidedVecConv_apply]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← (Equiv.subLeft m).tsum_eq,
      tsum_int_of_nonneg (fun _ hj ↦ by simp [vecPosCoeff, not_le.mpr hj])]
    exact tsum_congr fun _ ↦ by simp [vecPosCoeff]
  have hpos : ∀ k : ℕ, twoSidedVecConv (zSeq ψ φ) (vecPosCoeff x) (k : ℤ) =
      blockMulVec (blockZ ψ φ) x k := fun k ↦ by
    ext a; rw [hshift, blockMulVec_apply, vec_tsum_mulVec_entry (fun a u ↦
      summable_norm_mul_left (hx u) fun j ↦ by
        rw [hbz k j]; exact Summable.le_tsum (hz_sum a u) _ fun _ _ ↦ norm_nonneg _) a]
    exact Finset.sum_congr rfl fun _ _ ↦ tsum_congr fun j ↦ by rw [hbz k j]
  have hneg : ∀ j₀ : ℕ, twoSidedVecConv (zSeq ψ φ) (vecPosCoeff x) (-((j₀ + 1 : ℕ) : ℤ)) =
      cG (j₀ + 1) := fun j₀ ↦ by
    let G : ℕ → ℕ → Matrix (Fin T) (Fin T) ℂ :=
      fun k j ↦ (noiseAutocovCoeff φ ((k + (j₀ + 1) + j : ℕ) : ℤ)).map star
    let C : Fin T → Fin T → ℝ := fun v u ↦ ∑' n : ℤ, ‖noiseAutocovCoeff φ n v u‖
    have hGbd : ∀ k j v u, ‖G k j v u‖ ≤ C v u := fun _ _ v u ↦ by
      simpa [G, C] using Summable.le_tsum (hg_sum v u) _ fun _ _ ↦ norm_nonneg _
    have hGx : ∀ k v u, Summable fun j ↦ ‖G k j v u‖ * ‖x j u‖ :=
      fun k v u ↦ summable_norm_mul_left (hx u) fun j ↦ hGbd k j v u
    have houter : ∀ a v, Summable fun k ↦ ‖(ψ k).map star a v‖ * ‖(∑' j, G k j *ᵥ x j) v‖ :=
      fun a v ↦ summable_norm_mul_right (by simpa using hψ.summable_entry_norm a v) fun k ↦ by
        rw [vec_tsum_mulVec_entry (hGx k) v]
        exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun u _ ↦
          (norm_tsum_le_tsum_norm ((hGx k v u).congr fun _ ↦ (norm_mul _ _).symm)).trans <|
            (Summable.tsum_le_tsum (fun j ↦ by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hGbd k j v u) (norm_nonneg _))
              ((hGx k v u).congr fun _ ↦ (norm_mul _ _).symm) ((hx u).mul_left _)).trans
              (le_of_eq tsum_mul_left)
    ext a; rw [hshift]; dsimp only [cG]; rw [vec_tsum_mulVec_entry houter a]
    have hz_eq : ∀ (j : ℕ) u, zSeq ψ φ (-((j₀ + 1 : ℕ) : ℤ) - (j : ℤ)) a u =
        ∑ v : Fin T, ∑' k : ℕ, (ψ k).map star a v * G k j v u := fun j u ↦ by
      rw [zSeq_def, show (∑' k : ℕ, (ψ k).map star *
          (noiseAutocovCoeff φ ((k : ℤ) - (-((j₀ + 1 : ℕ) : ℤ) - (j : ℤ)))).map star) =
          ∑' k : ℕ, (ψ k).map star * G k j from tsum_congr fun k ↦ by
            congr 2; dsimp [G]; congr 1; omega,
        matrix_tsum_mul_entry (fun x' v b ↦ summable_norm_mul_right
          (by simpa using hψ.summable_entry_norm x' v) fun k ↦ hGbd k j v b) a u]
    simp_rw [hz_eq, Finset.sum_mul, ← tsum_mul_right, vec_tsum_mulVec_entry (hGx _) _,
      Finset.mul_sum, ← tsum_mul_left, ← mul_assoc]
    exact scalar_triple_sum_swap
      (f := fun v u k j ↦ (ψ k).map star a v * G k j v u * x j u) fun v u ↦
      (((hψ.summable_entry_norm a v).mul_right (C v u)).mul_of_nonneg (hx u) (fun _ ↦ by positivity)
        (fun _ ↦ norm_nonneg _)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨k, j⟩ ↦ by
          simp only [norm_mul, Matrix.map_apply, norm_star]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hGbd k j v u)
            (norm_nonneg _)) (norm_nonneg _)
  refine ⟨fun a ↦ ((hCs a).comp_injective Int.ofNat_injective).congr fun k ↦ by simp [hpos k],
    fun a ↦ (summable_nat_add_iff 1).mp <| ((hCs a).comp_injective
      fun x y (h : -((x + 1 : ℕ) : ℤ) = -((y + 1 : ℕ) : ℤ)) ↦ by omega).congr fun j₀ ↦ by
        dsimp only [Function.comp_apply]; rw [hneg j₀], fun lam ↦ ?_⟩
  rw [antiCausalVecSeries_eq_twoSided hx, hCser, twoSidedVec_split hCs]
  exact congrArg₂ (· + ·) (congrArg (fun f ↦ antiCausalVecSeries f lam) (funext hpos))
    (by rw [strictCausalVecSeries_apply, strictCausalVecSeries_apply]
        exact tsum_congr fun j₀ ↦ by rw [hneg j₀])

private lemma summable_gmFilteredCoeff {μ : Fin r → ℕ} (ha : ∀ p, Summable fun j ↦ ‖a j p‖)
    (p : Fin T) : Summable fun m ↦ ‖gmFilteredCoeff d s μ a m p‖ := by
  let N := gmLagDegree d s μ
  refine (summable_sum (s := Finset.range (N + 1))
      (f := fun k m ↦ if k ≤ m then ‖(gmCoeff d s μ k : ℂ)‖ * ‖a (m - k) p‖ else 0) fun k _ ↦
        (summable_nat_add_iff k).mp <| ((ha p).mul_left ‖(gmCoeff d s μ k : ℂ)‖).congr fun _ ↦ by
          simp).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  rw [gmFilteredCoeff_eq_sum_range, show (∑ l ∈ Finset.range (m + 1), (gmCoeff d s μ (m - l) : ℂ) *
      a l p) = ∑ k ∈ Finset.range (N + 1),
        if k ≤ m then (gmCoeff d s μ k : ℂ) * a (m - k) p else 0 by
      rw [← Finset.sum_range_reflect (fun k ↦ (gmCoeff d s μ (m - k) : ℂ) * a k p) (m + 1),
        ← Finset.sum_filter]
      refine (Finset.sum_congr rfl fun k hk ↦ by
          rw [Finset.mem_range] at hk; simp [Nat.sub_sub_self (show k ≤ m by omega)]).trans
        (Finset.sum_subset
          (fun k hk ↦ by
            rw [Finset.mem_filter, Finset.mem_range] at hk; rw [Finset.mem_range]; omega)
          fun k hk hn ↦ by
            rw [Finset.mem_range] at hk; rw [Finset.mem_filter, Finset.mem_range] at hn
            rw [gmCoeff_eq_zero_of_gt d s μ (by omega)]; simp).symm]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> simp)

private lemma map_star_mul (A : Matrix (Fin m) (Fin r) ℂ) (B : Matrix (Fin r) (Fin n) ℂ) :
    (A * B).map star = A.map star * B.map star := by ext i j; simp [Matrix.mul_apply]
private lemma map_star_one : (1 : Matrix (Fin q) (Fin q) ℂ).map star = 1 := by
  ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
private lemma ratio_conj_eq {χ β : ℂ} (hχ : χ ≠ 0) (hβ : β ≠ 0) :
    starRingEnd ℂ β / starRingEnd ℂ χ = (χ / β) * ((‖β‖ ^ 2 / ‖χ‖ ^ 2 : ℝ) : ℂ) := by
  have hsq : ∀ z : ℂ, (‖z‖ ^ 2 : ℂ) = z * starRingEnd ℂ z := fun z ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hχ' : starRingEnd ℂ χ ≠ 0 := (map_ne_zero _).mpr hχ
  push_cast; rw [hsq β, hsq χ]; field_simp [hχ, hβ, hχ']
private lemma blockMulVec_Q_eq {b : ℕ → Fin T → ℂ} (hθ : IsSummableMatrixSeq θ)
    (hb : ∀ p, Summable fun j ↦ ‖b j p‖) :
    blockMulVec (blockMatMul (blockConj (lowerBlockToeplitz θ))
        (blockTranspose (lowerBlockToeplitz θ))) b =
      blockMulVec (blockConj (lowerBlockToeplitz θ)) (fun p ↦ ∑' k : ℕ, (θ k)ᵀ *ᵥ b (k + p)) :=
  funext fun i ↦ by
    rw [blockMulVec_lowerTri_mul (fun l hl ↦ by simp [show ¬ l ≤ i by omega]) fun l a' u ↦
        summable_norm_mul_left (hb u) (C := ∑' k : ℕ, ‖θ k u a'‖) fun j ↦ by
          by_cases h : l ≤ j
          · simp only [blockTranspose_apply, Matrix.transpose_apply,
              lowerBlockToeplitz_apply, h, ↓reduceIte]
            exact Summable.le_tsum (hθ.summable_entry_norm u a') _ fun _ _ ↦ norm_nonneg _
          · simp [h, tsum_nonneg fun _ ↦ norm_nonneg _],
      show blockMulVec (blockTranspose (lowerBlockToeplitz θ)) b =
        fun p ↦ ∑' k : ℕ, (θ k)ᵀ *ᵥ b (k + p) from
        funext fun p ↦ blockMulVec_transpose_lowerBlockToeplitz _ _ p]

/-- Spectral transformation identity mapping the inverse-density action on the
$\mathbf{P}_{\overline{\mu}}^{-1}\mathbf{T}_{\overline{\mu}}\mathbf{x}$ series to
$\Psi_{\overline{\mu}}^{\top}$ times the $\mathbf{Z}_{\overline{\mu}}\mathbf{x}$ series. -/
theorem simple_sp_char_part1 {μ : Fin r → ℤ} (hψ : IsCanonicalFactorInv d s μ f g ψ)
    (hθ : IsSummableMatrixSeq θ) (hφ : IsCanonicalFactorNoise g φ) (hinv : IsLeftInverseFactor ψ θ)
    (hx : ∀ b : Fin T, Summable fun j ↦ ‖x j b‖) :
    ∀ᵐ lam ∂(volume.restrict (Set.Icc (-Real.pi) Real.pi)),
      let Q := blockMatMul (blockConj (lowerBlockToeplitz θ))
        (blockTranspose (lowerBlockToeplitz θ))
      ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s μ lam‖ ^ 2 : ℝ) : ℂ) •
          ((combinedSpectralDensity d s f g lam)⁻¹ᵀ *ᵥ
            antiCausalVecSeries (blockMulVec (blockMatMul Q (fourierT d s μ f g)) x) lam) =
        (causalMatrixSeries ψ lam)ᵀ *ᵥ antiCausalVecSeries (blockMulVec (blockZ ψ φ) x) lam := by
  have hQTx : blockMulVec (blockMatMul (blockMatMul (blockConj (lowerBlockToeplitz θ))
      (blockTranspose (lowerBlockToeplitz θ))) (fourierT d s μ f g)) x =
      blockMulVec (blockConj (lowerBlockToeplitz θ)) (blockMulVec (blockZ ψ φ) x) :=
    funext fun i ↦ blockMulVec_fourierPInv_fourierT hψ hθ hφ hinv hx i
  filter_upwards [isCanonicalFactorInv_transpose hψ] with lam htr
  dsimp only
  rw [hQTx, (antiCausal_conj_blockMulVec hθ
      (zSeq_mulVec_antiCausal (isCanonicalFactorInv_iff.mp hψ).1
        (isCanonicalFactorNoise_iff.mp hφ).1 hx).1).2 lam,
    ← Matrix.smul_mulVec, htr, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← map_star_mul,
    isLeftInverseFactor_iff.mp hinv lam, map_star_one, Matrix.mul_one]

/-- Spectral transformation identity decomposing the inverse-density action on the noise-weighted
anti-causal series into its anti-causal ($\mathbf{Z}_{\overline{\mu}}\mathbf{x}$) and strictly
causal components. -/
theorem simple_sp_char_part2 {μ : Fin r → ℤ} (hψ : IsCanonicalFactorInv d s μ f g ψ)
    (hφ : IsCanonicalFactorNoise g φ) (hx : ∀ b : Fin T, Summable fun j ↦ ‖x j b‖) :
    ∀ᵐ lam ∂(volume.restrict (Set.Icc (-Real.pi) Real.pi)),
      ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s μ lam‖ ^ 2 : ℝ) : ℂ) •
          ((combinedSpectralDensity d s f g lam)⁻¹ᵀ *ᵥ ((g lam)ᵀ *ᵥ antiCausalVecSeries x lam)) =
        (causalMatrixSeries ψ lam)ᵀ *ᵥ (antiCausalVecSeries (blockMulVec (blockZ ψ φ) x) lam +
          strictCausalVecSeries (fun m ↦ ∑' k : ℕ, (ψ k).map star *ᵥ
            ∑' l : ℕ, (noiseAutocovCoeff φ ((k + m + l : ℕ) : ℤ)).map star *ᵥ x l) lam) := by
  have ⟨hψ1, _⟩ := isCanonicalFactorInv_iff.mp hψ
  have ⟨hφ1, hφ2⟩ := isCanonicalFactorNoise_iff.mp hφ
  filter_upwards [isCanonicalFactorInv_transpose hψ, hφ2] with lam htr hg
  rw [← Matrix.smul_mulVec, htr, hg,
    transpose_eq_map_star_of_isHermitian (Matrix.isHermitian_mul_conjTranspose_self _),
    Matrix.mulVec_mulVec, Matrix.mul_assoc, (psi_conj_mul_g_conj_eq_zSeq_series hψ1 hφ1).2.2 lam,
    ← Matrix.mulVec_mulVec, (zSeq_mulVec_antiCausal hψ1 hφ1 hx).2.2 lam]

section
variable {μ : Fin r → ℕ}

/-- Factorized representation of the first spectral characteristic component
$\vec{h}_{\overline{\mu}}^1$. -/
theorem spectralCharPart1_eq_factorized (hψ : IsCanonicalFactorInv d s (fun j ↦ (μ j : ℤ)) f g ψ)
    (hθ : IsSummableMatrixSeq θ) (htwo : IsTwoSidedInverseFactor ψ θ)
    (hb : ∀ p : Fin T, Summable fun j ↦ ‖gmCoeffTransform d s μ a j p‖)
    (hw : ∀ᵐ lam ∂(volume.restrict (Set.Icc (-Real.pi) Real.pi)),
      gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam ≠ 0 ∧ gmBeta d s lam ≠ 0) :
    ∀ᵐ lam ∂(volume.restrict (Set.Icc (-Real.pi) Real.pi)),
      let μz : Fin r → ℤ := fun j ↦ (μ j : ℤ)
      let Q := blockMatMul (blockConj (lowerBlockToeplitz θ))
        (blockTranspose (lowerBlockToeplitz θ))
      (gmFreqChar d s μz lam / gmBeta d s lam) •
          antiCausalVecSeries (gmCoeffTransform d s μ a) lam -
        (starRingEnd ℂ (gmBeta d s lam) / starRingEnd ℂ (gmFreqChar d s μz lam)) •
          ((combinedSpectralDensity d s f g lam)⁻¹ᵀ *ᵥ
            antiCausalVecSeries (blockMulVec Q (gmCoeffTransform d s μ a)) lam) =
        (gmFreqChar d s μz lam / gmBeta d s lam) •
          ((causalMatrixSeries ψ lam)ᵀ *ᵥ strictCausalVecSeries (cMu1Coeff θ d s μ a) lam) := by
  have ⟨htwo1, htwo2⟩ := isTwoSidedInverseFactor_iff.mp htwo
  have ⟨(hr_s : ∀ p, Summable fun m ↦ ‖rMuCoeff θ d s μ a m p‖), _, hcm⟩ :=
    causal_mulVec_antiCausal hθ hb
  have hQb : blockMulVec (blockMatMul (blockConj (lowerBlockToeplitz θ))
      (blockTranspose (lowerBlockToeplitz θ))) (gmCoeffTransform d s μ a) =
      blockMulVec (blockConj (lowerBlockToeplitz θ)) (rMuCoeff θ d s μ a) := blockMulVec_Q_eq hθ hb
  filter_upwards [isCanonicalFactorInv_transpose hψ, hw] with lam htr ⟨hchi, hbeta⟩
  dsimp only; rw [ratio_conj_eq hchi hbeta, mul_smul, ← Matrix.smul_mulVec, htr, hQb,
    (antiCausal_conj_blockMulVec hθ hr_s).2 lam, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    ← map_star_mul, isLeftInverseFactor_iff.mp htwo1 lam, map_star_one, Matrix.mul_one, ← smul_sub]
  congr 1; rw [show antiCausalVecSeries (gmCoeffTransform d s μ a) lam =
      (causalMatrixSeries ψ lam)ᵀ *ᵥ
        ((causalMatrixSeries θ lam)ᵀ *ᵥ antiCausalVecSeries (gmCoeffTransform d s μ a) lam) by
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, htwo2 lam, Matrix.transpose_one,
      Matrix.one_mulVec], hcm lam, ← Matrix.mulVec_sub]; congr 1
  exact add_sub_cancel_left (antiCausalVecSeries (rMuCoeff θ d s μ a) lam) _

/-- Factorized representation of the second spectral characteristic component
$\vec{h}_{\overline{\mu}}^2$. -/
theorem spectralCharPart2_eq_factorized (hψ : IsCanonicalFactorInv d s (fun j ↦ (μ j : ℤ)) f g ψ)
    (hθ : IsSummableMatrixSeq θ) (hφ : IsCanonicalFactorNoise g φ) (hinv : IsLeftInverseFactor ψ θ)
    (ha : ∀ p : Fin T, Summable fun j ↦ ‖a j p‖)
    (hw : ∀ᵐ lam ∂(volume.restrict (Set.Icc (-Real.pi) Real.pi)),
      gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam ≠ 0 ∧ gmBeta d s lam ≠ 0) :
    ∀ᵐ lam ∂(volume.restrict (Set.Icc (-Real.pi) Real.pi)),
      let μz : Fin r → ℤ := fun j ↦ (μ j : ℤ)
      let Q := blockMatMul (blockConj (lowerBlockToeplitz θ))
        (blockTranspose (lowerBlockToeplitz θ))
      let Aμ := antiCausalVecSeries (gmFilteredCoeff d s μ a) lam
      (starRingEnd ℂ (gmBeta d s lam) / starRingEnd ℂ (gmFreqChar d s μz lam)) •
          ((combinedSpectralDensity d s f g lam)⁻¹ᵀ *ᵥ ((g lam)ᵀ *ᵥ Aμ - antiCausalVecSeries
            (blockMulVec (blockMatMul Q (fourierT d s μz f g)) (gmFilteredCoeff d s μ a)) lam)) =
        (gmFreqChar d s μz lam / gmBeta d s lam) •
          ((causalMatrixSeries ψ lam)ᵀ *ᵥ strictCausalVecSeries (cMuGCoeff ψ φ d s μ a) lam) := by
  have haμ := summable_gmFilteredCoeff (d := d) (s := s) (μ := μ) ha
  filter_upwards [simple_sp_char_part1 hψ hθ hφ hinv haμ,
    simple_sp_char_part2 hψ hφ haμ, hw] with lam hp1 hp2 ⟨hchi, hbeta⟩
  dsimp only at hp1 hp2 ⊢
  rw [ratio_conj_eq hchi hbeta, mul_smul, Matrix.mulVec_sub, smul_sub, hp2, hp1,
    ← Matrix.mulVec_sub]; congr 2; exact add_sub_cancel_left _ _

/-- Equivalence of the classical and factorized spectral characteristics of the optimal forecast. -/
theorem factorizedSpectralChar_eq_classical
    (hψ : IsCanonicalFactorInv d s (fun j ↦ (μ j : ℤ)) f g ψ)
    (hθ : IsSummableMatrixSeq θ) (hφ : IsCanonicalFactorNoise g φ)
    (htwo : IsTwoSidedInverseFactor ψ θ) (ha : IsAdmissibleForecastCoeff a)
    (hb : IsAdmissibleForecastCoeff (gmCoeffTransform d s μ a))
    (hw : ∀ᵐ lam ∂(volume.restrict (Set.Icc (-Real.pi) Real.pi)),
      gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam ≠ 0 ∧ gmBeta d s lam ≠ 0) :
    ∀ᵐ lam ∂(volume.restrict (Set.Icc (-Real.pi) Real.pi)),
      classicalSpectralChar d s μ f g θ a lam = factorizedSpectralChar d s μ ψ θ φ a lam := by
  have htwo1 := (isTwoSidedInverseFactor_iff.mp htwo).1
  have ha1 := summable_vec_entry_norm_of_l1 (isAdmissibleForecastCoeff_iff.mp ha).1
  have hb1 := summable_vec_entry_norm_of_l1 (isAdmissibleForecastCoeff_iff.mp hb).1
  have haμ := summable_gmFilteredCoeff (d := d) (s := s) (μ := μ) ha1
  have hQb_s : ∀ p, Summable fun k ↦ ‖blockMulVec (blockMatMul (blockConj (lowerBlockToeplitz θ))
      (blockTranspose (lowerBlockToeplitz θ))) (gmCoeffTransform d s μ a) k p‖ := by
    rw [blockMulVec_Q_eq hθ hb1]
    exact (antiCausal_conj_blockMulVec hθ (causal_mulVec_antiCausal hθ hb1).1).1
  have hQTa_s : ∀ p, Summable fun k ↦ ‖blockMulVec (blockMatMul (blockMatMul
      (blockConj (lowerBlockToeplitz θ)) (blockTranspose (lowerBlockToeplitz θ)))
      (fourierT d s (fun j ↦ (μ j : ℤ)) f g)) (gmFilteredCoeff d s μ a) k p‖ := fun p ↦
    ((antiCausal_conj_blockMulVec hθ
      (zSeq_mulVec_antiCausal (isCanonicalFactorInv_iff.mp hψ).1
        (isCanonicalFactorNoise_iff.mp hφ).1 haμ).1).1 p).congr fun k ↦
      by rw [blockMulVec_fourierPInv_fourierT hψ hθ hφ htwo1 haμ k]
  filter_upwards [spectralCharPart1_eq_factorized hψ hθ htwo hb1 hw,
    spectralCharPart2_eq_factorized hψ hθ hφ htwo1 ha1 hw] with lam h1 h2
  dsimp only at h1 h2; rw [classicalSpectralChar_def, factorizedSpectralChar_def]; dsimp only
  rw [antiCausalVecSeries_sub hQb_s hQTa_s lam, Matrix.mulVec_sub, smul_sub, ← h1, ← h2]
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, smul_add, smul_sub]; abel

/-- Residual decomposition $\vec{h}_{\overline{\mu}} = (\chi/\beta)\vec{B}_{\overline{\mu}} -
\widetilde{\vec{h}}_{\overline{\mu}}$. -/
theorem factorizedSpectralChar_eq_sub_residual (hθ : IsSummableMatrixSeq θ)
    (htwo : IsTwoSidedInverseFactor ψ θ)
    (hb : ∀ p : Fin T, Summable fun j ↦ ‖gmCoeffTransform d s μ a j p‖) (lam : ℝ) :
    factorizedSpectralChar d s μ ψ θ φ a lam =
      (gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam / gmBeta d s lam) •
          antiCausalVecSeries (gmCoeffTransform d s μ a) lam -
        factorizedResidualSpectralChar d s μ ψ θ φ a lam := by
  rw [factorizedSpectralChar_def, factorizedResidualSpectralChar_def, ← smul_sub]; congr 1
  rw [show antiCausalVecSeries (gmCoeffTransform d s μ a) lam = (causalMatrixSeries ψ lam)ᵀ *ᵥ
      ((causalMatrixSeries θ lam)ᵀ *ᵥ antiCausalVecSeries (gmCoeffTransform d s μ a) lam) by
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, (isTwoSidedInverseFactor_iff.mp htwo).2 lam,
      Matrix.transpose_one, Matrix.one_mulVec],
    (causal_mulVec_antiCausal hθ hb).2.2 lam, ← Matrix.mulVec_sub]; congr 1
  change strictCausalVecSeries (cMu1Coeff θ d s μ a) lam -
      strictCausalVecSeries (cMuGCoeff ψ φ d s μ a) lam =
    (antiCausalVecSeries (rMuCoeff θ d s μ a) lam +
        strictCausalVecSeries (cMu1Coeff θ d s μ a) lam) -
    (antiCausalVecSeries (rMuCoeff θ d s μ a) lam +
        strictCausalVecSeries (cMuGCoeff ψ φ d s μ a) lam); abel

private lemma dot_mul_conjTranspose_mulVec (M : Matrix (Fin m) (Fin n) ℂ) (x y : Fin m → ℂ) :
    x ⬝ᵥ ((M * Mᴴ) *ᵥ star y) = (Mᵀ *ᵥ x) ⬝ᵥ star (Mᵀ *ᵥ y) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  congr 1; ext i; simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
private lemma dot_transpose_mulVec_eq_dot_star_conj (M : Matrix (Fin q) (Fin T) ℂ)
    (G : Matrix (Fin T) (Fin T) ℂ) (u : Fin q → ℂ) (v : Fin T → ℂ) :
    (Mᵀ *ᵥ u) ⬝ᵥ (G *ᵥ star v) = u ⬝ᵥ star ((M.map star * G.map star) *ᵥ v) := by
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← map_star_mul]
  congr 1; ext i; simp only [Pi.star_apply, Matrix.mulVec, dotProduct, RCLike.star_def, map_sum,
    map_mul, Matrix.map_apply, Complex.conj_conj]
private lemma star_dot_hermitian_mulVec {G : Matrix (Fin T) (Fin T) ℂ} (hG : G.IsHermitian)
    (x y : Fin T → ℂ) : star (x ⬝ᵥ (G *ᵥ star y)) = y ⬝ᵥ (G *ᵥ star x) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, star_sum, star_mul',
    star_star]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
    rw [show star (G i j) = G j i by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hG j) i]; ring

/-- Exact identity equating the four-term spectral MSE integral to the factorized $\ell^2$ norm
and inner-product expression. -/
theorem factorizedMSE_eq_integral (hθ : IsCanonicalFactorCombined d s (fun j ↦ (μ j : ℤ)) f g θ)
    (hψ : IsSummableMatrixSeq ψ) (hφ : IsCanonicalFactorNoise g φ) (hinv : IsLeftInverseFactor ψ θ)
    (ha : IsAdmissibleForecastCoeff a) (hb : IsAdmissibleForecastCoeff (gmCoeffTransform d s μ a))
    (hw : ∀ᵐ lam ∂(volume.restrict (Set.Icc (-Real.pi) Real.pi)),
      gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam ≠ 0 ∧ gmBeta d s lam ≠ 0) :
    factorizedMSEIntegral d s μ f g ψ θ φ a = (factorizedMSE d s μ ψ θ φ a : ℂ) := by
  have ⟨hθ1, hθ2⟩ := isCanonicalFactorCombined_iff.mp hθ
  have ⟨hφ1, hφ2⟩ := isCanonicalFactorNoise_iff.mp hφ
  let μz : Fin r → ℤ := fun j ↦ (μ j : ℤ); let c := ((2 * Real.pi : ℝ) : ℂ)⁻¹
  let rμ := rMuCoeff θ d s μ a; let cG := cMuGCoeff ψ φ d s μ a; let aμ := gmFilteredCoeff d s μ a
  let Za := blockMulVec (blockZ ψ φ) aμ; let ht := factorizedResidualSpectralChar d s μ ψ θ φ a
  let Φa := blockMulVec (blockTranspose (lowerBlockToeplitz φ)) a
  have ha1 := summable_vec_entry_norm_of_l1 (isAdmissibleForecastCoeff_iff.mp ha).1
  have hb1 := summable_vec_entry_norm_of_l1 (isAdmissibleForecastCoeff_iff.mp hb).1
  have haμ := summable_gmFilteredCoeff (d := d) (s := s) (μ := μ) ha1
  have ⟨hφa_s, (hφt_s : ∀ p, Summable fun k ↦ ‖phiTildeCoeff φ a k p‖), hφa_eq⟩ :=
    causal_mulVec_antiCausal hφ1 ha1
  have hr_s : ∀ p, Summable fun k ↦ ‖rμ k p‖ := (causal_mulVec_antiCausal hθ1 hb1).1
  have ⟨hZa_s, (hcG_s : ∀ p, Summable fun k ↦ ‖cG k p‖), hz_mv⟩ :=
    zSeq_mulVec_antiCausal hψ hφ1 haμ
  have hΦa_eq : (fun p ↦ ∑' k : ℕ, (φ k)ᵀ *ᵥ a (k + p)) = Φa :=
    (funext fun p ↦ blockMulVec_transpose_lowerBlockToeplitz φ a p).symm
  have hΦa_s : ∀ p, Summable fun k ↦ ‖Φa k p‖ :=
    fun p ↦ (hφa_s p).congr fun _ ↦ by rw [← blockMulVec_transpose_lowerBlockToeplitz]
  have hI1 : c * (∫ lam in (-Real.pi)..Real.pi,
      antiCausalVecSeries a lam ⬝ᵥ (g lam *ᵥ star (antiCausalVecSeries a lam))) =
      (seqL2NormSq Φa : ℂ) + (seqL2NormSqOne (phiTildeCoeff φ a) : ℂ) := by
    rw [intervalIntegral_congr_ae_Icc (g := fun lam ↦ (antiCausalVecSeries Φa lam +
          strictCausalVecSeries (phiTildeCoeff φ a) lam) ⬝ᵥ
            star (antiCausalVecSeries Φa lam + strictCausalVecSeries (phiTildeCoeff φ a) lam))
        (hφ2.mono fun lam hfg ↦ by
          rw [hfg, dot_mul_conjTranspose_mulVec, hφa_eq lam, hΦa_eq]; rfl),
      twoSidedVec_split_parseval hΦa_s hφt_s hΦa_s hφt_s,
      seqInner_self_eq_seqL2NormSq, seqInnerOne_self_eq_seqL2NormSqOne]
  have hI2 : c * (∫ lam in (-Real.pi)..Real.pi,
      ht lam ⬝ᵥ (combinedSpectralDensity d s f g lam *ᵥ star (ht lam))) =
      (seqL2NormSq rμ : ℂ) + (seqL2NormSqOne cG : ℂ) := by
    rw [intervalIntegral_congr_ae_Icc (g := fun lam ↦ (antiCausalVecSeries rμ lam +
          strictCausalVecSeries cG lam) ⬝ᵥ
            star (antiCausalVecSeries rμ lam + strictCausalVecSeries cG lam))
        ((hθ2.and hw).mono fun lam ⟨hfac, _⟩ ↦ by
          dsimp only [ht]; rw [factorizedResidualSpectralChar_def, Pi.star_def]
          set sl := gmFreqChar d s μz lam / gmBeta d s lam
          set u := antiCausalVecSeries rμ lam + strictCausalVecSeries cG lam
          rw [show (fun x ↦ star ((sl • ((causalMatrixSeries ψ lam)ᵀ *ᵥ u)) x)) =
              star sl • star ((causalMatrixSeries ψ lam)ᵀ *ᵥ u) by ext; simp,
            Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
            ← mul_assoc, mul_comm (star sl) sl,
            show sl * star sl = (gmSpectralWeight d s μz lam : ℂ) by
              rw [gmSpectralWeight_def, RCLike.star_def, Complex.mul_conj,
                Complex.normSq_eq_norm_sq, norm_div, div_pow, Complex.ofReal_div,
                Complex.ofReal_pow, Complex.ofReal_pow],
            ← smul_eq_mul, ← dotProduct_smul, ← Matrix.smul_mulVec, hfac,
            dot_mul_conjTranspose_mulVec, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
            isLeftInverseFactor_iff.mp hinv lam, Matrix.transpose_one, Matrix.one_mulVec]),
      twoSidedVec_split_parseval hr_s hcG_s hr_s hcG_s,
      seqInner_self_eq_seqL2NormSq, seqInnerOne_self_eq_seqL2NormSqOne]
  have hI3 : c * (∫ lam in (-Real.pi)..Real.pi, (gmBeta d s lam / gmFreqChar d s μz lam) *
      (ht lam ⬝ᵥ (g lam *ᵥ star (antiCausalVecSeries aμ lam)))) =
      seqInner rμ Za + (seqL2NormSqOne cG : ℂ) := by
    rw [intervalIntegral_congr_ae_Icc (g := fun lam ↦ (antiCausalVecSeries rμ lam +
          strictCausalVecSeries cG lam) ⬝ᵥ
            star (antiCausalVecSeries Za lam + strictCausalVecSeries cG lam))
        ((hφ2.and hw).mono fun lam ⟨hfg, hchi, hbeta⟩ ↦ by
          dsimp only [ht]; have hchi' : gmFreqChar d s μz lam ≠ 0 := hchi
          rw [factorizedResidualSpectralChar_def, ← smul_eq_mul, ← smul_dotProduct, smul_smul,
            show (gmBeta d s lam / gmFreqChar d s μz lam) *
              (gmFreqChar d s μz lam / gmBeta d s lam) = 1 by field_simp [hchi', hbeta],
            one_smul, dot_transpose_mulVec_eq_dot_star_conj, hfg,
            (psi_conj_mul_g_conj_eq_zSeq_series hψ hφ1).2.2 lam, hz_mv lam]; rfl),
      twoSidedVec_split_parseval hr_s hcG_s hZa_s hcG_s, seqInnerOne_self_eq_seqL2NormSqOne]
  have hI4 : c * (∫ lam in (-Real.pi)..Real.pi,
      (starRingEnd ℂ (gmBeta d s lam) / starRingEnd ℂ (gmFreqChar d s μz lam)) *
        (antiCausalVecSeries aμ lam ⬝ᵥ (g lam *ᵥ star (ht lam)))) =
      starRingEnd ℂ (seqInner rμ Za) + (seqL2NormSqOne cG : ℂ) := by
    rw [intervalIntegral_congr_ae_Icc
        (g := fun lam ↦ starRingEnd ℂ ((gmBeta d s lam / gmFreqChar d s μz lam) *
          (ht lam ⬝ᵥ (g lam *ᵥ star (antiCausalVecSeries aμ lam)))))
        (hφ2.mono fun lam hfg ↦ by
          rw [map_mul, map_div₀, ← RCLike.star_def,
            star_dot_hermitian_mulVec (hfg ▸ Matrix.isHermitian_mul_conjTranspose_self _)]),
      intervalIntegral.intervalIntegral_conj,
      show ∀ z : ℂ, c * starRingEnd ℂ z = starRingEnd ℂ (c * z) from fun _ ↦ by
        rw [map_mul, map_inv₀, Complex.conj_ofReal], hI3, map_add, Complex.conj_ofReal]
  rw [factorizedMSEIntegral_def]; dsimp only; rw [hI1, hI2, hI3, hI4, factorizedMSE_def]
  have hre : seqInner rμ Za + starRingEnd ℂ (seqInner rμ Za) =
      (2 : ℂ) * ((seqInner rμ Za).re : ℂ) := by
    rw [Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
  push_cast; linear_combination -hre
end
end

end SpectralAndMSE

/-! ### Section 5: Counterexample to the Printed Factorized MSE Display -/

section Erratum1Counterexample
variable {r T q q' : ℕ}

/-- The printed factorized MSE display using $\mathbf{a}_{\overline{\mu}}$ in the first two norm
terms and omitting $2\,\mathrm{Re}$ on the cross-term. -/
noncomputable def printedFactorizedMSE (d s μ : Fin r → ℕ) (ψ : ℕ → Matrix (Fin q) (Fin T) ℂ)
    (θ : ℕ → Matrix (Fin T) (Fin q) ℂ) (φ : ℕ → Matrix (Fin T) (Fin q') ℂ)
    (a : ℕ → Fin T → ℂ) : ℂ :=
  let aμ := gmFilteredCoeff d s μ a; let rμ := rMuCoeff θ d s μ a
  let cG0 : ℕ → Fin q → ℂ := fun m ↦ if m = 0 then 0 else cMuGCoeff ψ φ d s μ a m
  let Za := blockMulVec (blockZ ψ φ) aμ
  (seqL2NormSq (blockMulVec (blockTranspose (lowerBlockToeplitz φ)) aμ) : ℂ) +
    (seqL2NormSqOne (phiTildeCoeff φ aμ) : ℂ) +
    seqInner (fun m ↦ rμ m - cG0 m) rμ - seqInner rμ Za - seqInnerOne Za cG0
lemma printedFactorizedMSE_def (d s μ : Fin r → ℕ) (ψ : ℕ → Matrix (Fin q) (Fin T) ℂ)
    (θ : ℕ → Matrix (Fin T) (Fin q) ℂ) (φ : ℕ → Matrix (Fin T) (Fin q') ℂ) (a : ℕ → Fin T → ℂ) :
    printedFactorizedMSE d s μ ψ θ φ a =
      let aμ := gmFilteredCoeff d s μ a; let rμ := rMuCoeff θ d s μ a
      let cG0 : ℕ → Fin q → ℂ := fun m ↦ if m = 0 then 0 else cMuGCoeff ψ φ d s μ a m
      let Za := blockMulVec (blockZ ψ φ) aμ
      (seqL2NormSq (blockMulVec (blockTranspose (lowerBlockToeplitz φ)) aμ) : ℂ) +
        (seqL2NormSqOne (phiTildeCoeff φ aμ) : ℂ) +
        seqInner (fun m ↦ rμ m - cG0 m) rμ - seqInner rμ Za - seqInnerOne Za cG0 := by rfl

/-- Counterexample showing that `printedFactorizedMSE` disagrees with `factorizedMSEIntegral`:
for $r = T = q = 1$, $d = s = \mu = 1$, $a(k) = \delta_{k,0}$, $g = 1$, and
$|\chi|^2|\beta|^{-2} f = 1$, all admissibility, minimality, and canonical factorization hypotheses
hold, the true MSE equals $(1 + \sqrt{5})/2$, while `printedFactorizedMSE` equals
$(5 + \sqrt{5})/2$. -/
theorem counterexample_printed_simple_poh :
    let d : Fin 1 → ℕ := ![1]; let s : Fin 1 → ℕ := ![1]; let μ : Fin 1 → ℕ := ![1]
    let μz : Fin 1 → ℤ := fun j ↦ (μ j : ℤ)
    let a : ℕ → Fin 1 → ℂ := fun k _ ↦ if k = 0 then 1 else 0
    let g : ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
    let f : ℝ → Matrix (Fin 1) (Fin 1) ℂ :=
      fun lam ↦ ((if lam = 0 then (1 : ℝ) else (gmSpectralWeight d s μz lam)⁻¹) : ℂ) • 1
    let ρ : ℝ := (3 - Real.sqrt 5) / 2; let α : ℝ := Real.sqrt ((3 + Real.sqrt 5) / 2)
    let θ : ℕ → Matrix (Fin 1) (Fin 1) ℂ := fun k ↦ match k with
      | 0 => (α : ℂ) • 1 | 1 => (-(α * ρ) : ℂ) • 1 | _ + 2 => 0
    let ψ : ℕ → Matrix (Fin 1) (Fin 1) ℂ := fun k ↦ ((ρ ^ k / α : ℝ) : ℂ) • 1
    let φ : ℕ → Matrix (Fin 1) (Fin 1) ℂ := fun k ↦ if k = 0 then 1 else 0
    IsAdmissibleForecastCoeff a ∧ IsAdmissibleForecastCoeff (gmCoeffTransform d s μ a) ∧
      MinimalityCondition d s μz f g ∧ IsCanonicalFactorCombined d s μz f g θ ∧
      IsCanonicalFactorInv d s μz f g ψ ∧ IsCanonicalFactorNoise g φ ∧
      IsTwoSidedInverseFactor ψ θ ∧ factorizedMSE d s μ ψ θ φ a = (1 + Real.sqrt 5) / 2 ∧
      factorizedMSEIntegral d s μ f g ψ θ φ a = (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) ∧
      printedFactorizedMSE d s μ ψ θ φ a = (((5 + Real.sqrt 5) / 2 : ℝ) : ℂ) ∧
      printedFactorizedMSE d s μ ψ θ φ a ≠ factorizedMSEIntegral d s μ f g ψ θ φ a := by
  intro d s μ μz a g f ρ α θ ψ φ
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hα_sq : α ^ 2 = (3 + Real.sqrt 5) / 2 := Real.sq_sqrt (by positivity)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by positivity)
  have hρ_pos : 0 < ρ := by dsimp [ρ]; nlinarith [hs5, Real.sqrt_nonneg 5]
  have hρ_lt1 : ρ < 1 := by dsimp [ρ]; nlinarith [hs5, Real.sqrt_nonneg 5]
  have hα2ρ : α ^ 2 * ρ = 1 := by rw [hα_sq]; dsimp [ρ]; nlinarith [hs5]
  have hα2ρ2 : α ^ 2 * (1 + ρ ^ 2) = 3 := by rw [hα_sq]; dsimp [ρ]; nlinarith [hs5]
  have hgmPoly : gmPoly d s μ = 1 - Polynomial.X := by simp [gmPoly_def, d, s, μ]
  have hb_eq : gmCoeffTransform d s μ a = a := funext fun k ↦ funext fun _ ↦ by
    rw [gmCoeffTransform_def]; simp_rw [show ∀ j, gmInvCoeff d s μ j = 1 from fun j ↦ by
      simp [gmInvCoeff_def, gmInvSeries_def, d, s, μ], Int.cast_one, one_mul]
    cases k with | zero => rw [tsum_eq_single 0 fun m hm ↦ by simp [a, hm]] | succ _ => simp [a]
  have haμ_eq : ∀ k (p : Fin 1), gmFilteredCoeff d s μ a k p =
      if k = 0 then 1 else if k = 1 then -1 else 0 := fun k _ ↦ by
    rw [gmFilteredCoeff_eq_sum_range]
    rcases k with _ | _ | k
    · simp [a, gmCoeff_def, hgmPoly]
    · rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [a, gmCoeff_def, hgmPoly, Polynomial.coeff_one]
    · exact Finset.sum_eq_zero fun l _ ↦ by
        by_cases hl : l = 0
        · subst hl; simp [gmCoeff_eq_zero_of_gt d s μ (show gmLagDegree d s μ < k + 2 by
            simp [gmLagDegree_def, d, s, μ])]
        · simp [a, hl]
  have hχ_eq : ∀ lam : ℝ, gmFreqChar d s μz lam = 1 - Complex.exp (-Complex.I * (lam : ℂ)) :=
    fun _ ↦ by simp [gmFreqChar_def, d, s, μ, μz]
  have hae : ∀ᵐ lam ∂(volume.restrict (Set.Icc (-Real.pi) Real.pi)),
      lam ≠ 0 ∧ gmFreqChar d s μz lam ≠ 0 ∧ gmBeta d s lam ≠ 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with lam h0 hmem
    refine ⟨h0, fun hz ↦ ?_, by simpa [gmBeta_def, d, s, Complex.I_ne_zero] using h0⟩
    rw [hχ_eq, sub_eq_zero] at hz; rcases Complex.exp_eq_one_iff.mp hz.symm with ⟨n, hn⟩
    have hr : -lam = (n : ℝ) * (2 * Real.pi) := by
      exact_mod_cast mul_left_cancel₀ Complex.I_ne_zero (show Complex.I * (-(lam : ℂ)) =
        Complex.I * ((n : ℂ) * (2 * (Real.pi : ℂ))) by linear_combination hn)
    have hlo : (-1 : ℤ) < n := by
      exact_mod_cast (show (-1 : ℝ) < n by nlinarith [hmem.2, Real.pi_pos])
    have hhi : n < (1 : ℤ) := by
      exact_mod_cast (show (n : ℝ) < 1 by nlinarith [hmem.1, Real.pi_pos])
    have hn0 : n = 0 := by omega
    subst hn0; exact h0 (by simpa using hr)
  have hw := hae.mono fun _ h ↦ h.2
  have hw_pos : ∀ lam, gmFreqChar d s μz lam ≠ 0 → gmBeta d s lam ≠ 0 →
      0 < gmSpectralWeight d s μz lam := fun _ hchi hbeta ↦ by
    rw [gmSpectralWeight_def]
    exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hchi)) (sq_pos_of_pos (norm_pos_iff.mpr hbeta))
  have hθ_sum : IsSummableMatrixSeq θ := isSummableMatrixSeq_iff.mpr <|
    summable_of_ne_finset_zero (s := Finset.range 2) fun k hk ↦
      by rw [Finset.mem_range, not_lt] at hk; match k, hk with | _ + 2, _ => simp [θ]
  have hψ_sum : IsSummableMatrixSeq ψ := isSummableMatrixSeq_iff.mpr <|
    ((summable_geometric_of_lt_one hρ_pos.le hρ_lt1).mul_right |α⁻¹|).congr fun _ ↦ by
      simp [ψ, div_eq_mul_inv, abs_of_pos hρ_pos]
  have hφ_sum : IsSummableMatrixSeq φ := isSummableMatrixSeq_iff.mpr <|
    summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp [φ, mt Finset.mem_singleton.mpr hk]
  have hnorm_e : ∀ lam : ℝ, ‖Complex.exp (-Complex.I * (lam : ℂ))‖ = 1 := fun lam ↦ by
    simpa using norm_exp_neg_I_nat lam 1
  let w : ℝ → ℂ := fun lam ↦ (α : ℂ) * (1 - (ρ : ℂ) * Complex.exp (-Complex.I * (lam : ℂ)))
  have hw_ne : ∀ lam : ℝ, w lam ≠ 0 := fun lam ↦ mul_ne_zero (Complex.ofReal_ne_zero.mpr hα_pos.ne')
    fun h ↦ by
      have hn := congrArg norm (sub_eq_zero.mp h).symm
      rw [norm_mul, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos, hnorm_e,
        mul_one] at hn; linarith
  have hθ_ser : ∀ lam : ℝ, causalMatrixSeries θ lam = w lam • 1 := fun lam ↦ by
    rw [causalMatrixSeries_apply, tsum_eq_sum (s := Finset.range 2) fun k hk ↦ by
        rw [Finset.mem_range, not_lt] at hk; match k, hk with | _ + 2, _ => simp [θ],
      Finset.sum_range_succ, Finset.sum_range_one]
    ext i j; fin_cases i; fin_cases j; simp [θ, w]; ring
  have hψ_ser : ∀ lam : ℝ, causalMatrixSeries ψ lam = (w lam)⁻¹ • 1 := fun lam ↦ by
    ext i j; fin_cases i; fin_cases j; change causalMatrixSeries ψ lam 0 0 = _
    rw [causalMatrixSeries_entry hψ_sum lam 0 0, show (∑' k : ℕ,
        Complex.exp (-Complex.I * (lam : ℂ) * (k : ℂ)) * ψ k 0 0) =
      ((α : ℂ)⁻¹) * ∑' k : ℕ, ((ρ : ℂ) * Complex.exp (-Complex.I * (lam : ℂ))) ^ k by
        rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by
          simp only [ψ, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, mul_pow,
            ← Complex.exp_nat_mul]; push_cast; ring_nf,
      tsum_geometric_of_norm_lt_one (by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hρ_pos, hnorm_e, mul_one]; exact hρ_lt1)]; simp [w, mul_comm]
  have hinv_l : IsLeftInverseFactor ψ θ := isLeftInverseFactor_iff.mpr fun lam ↦ by
    rw [hψ_ser, hθ_ser, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul,
      inv_mul_cancel₀ (hw_ne lam), one_smul]
  have hcomb : IsCanonicalFactorCombined d s μz f g θ := by
    refine isCanonicalFactorCombined_iff.mpr ⟨hθ_sum, hae.mono fun lam ⟨h0, hchi, hbeta⟩ ↦ ?_⟩
    have hθ_sq : causalMatrixSeries θ lam * (causalMatrixSeries θ lam)ᴴ =
        (((1 + ‖1 - Complex.exp (-Complex.I * (lam : ℂ))‖ ^ 2 : ℝ) : ℂ)) • 1 := by
      rw [hθ_ser, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, Matrix.one_mul]; congr 1
      set z := Complex.exp (-Complex.I * (lam : ℂ))
      have hzz : z * starRingEnd ℂ z = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm_e]; norm_num
      have h1z : ((‖1 - z‖ ^ 2 : ℝ) : ℂ) = (1 - z) * (1 - starRingEnd ℂ z) := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub, map_one]
      rw [Complex.ofReal_add, Complex.ofReal_one, h1z, RCLike.star_def, map_mul, map_sub, map_one,
        map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
      linear_combination -(z + starRingEnd ℂ z) * (by exact_mod_cast hα2ρ : (α : ℂ) ^ 2 * ρ = 1) +
        (by exact_mod_cast hα2ρ2 : (α : ℂ) ^ 2 * (1 + (ρ : ℂ) ^ 2) = 3) +
        ((α : ℂ) ^ 2 * (ρ : ℂ) ^ 2 - 1) * hzz
    rw [combinedSpectralDensity_apply, smul_add, hθ_sq]; dsimp only [f, g]
    simp only [h0, ↓reduceIte, smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (hw_pos lam hchi hbeta).ne']
    rw [gmSpectralWeight_def, div_mul_cancel₀ _ (sq_pos_of_pos (norm_pos_iff.mpr hbeta)).ne',
      hχ_eq, ← add_smul, Complex.ofReal_add, Complex.ofReal_one]
  have hinv_fac := isCanonicalFactorInv_of_leftInverse hcomb hψ_sum hinv_l hw
  have hnoise : IsCanonicalFactorNoise g φ := isCanonicalFactorNoise_iff.mpr
    ⟨hφ_sum, Filter.Eventually.of_forall fun lam ↦ by
      rw [show causalMatrixSeries φ lam = 1 by
        rw [causalMatrixSeries_apply, tsum_eq_single 0 fun k hk ↦ by simp [φ, hk]]; simp [φ],
        Matrix.conjTranspose_one, Matrix.mul_one]⟩
  have hmin : MinimalityCondition d s μz f g := by
    rw [minimalityCondition_iff, minimalityConditionDensity_iff]
    refine ⟨hae.mono fun lam ⟨h0, hchi, hbeta⟩ ↦ ?_, ?_⟩
    · rw [show combinedSpectralDensity d s f g lam = (((gmSpectralWeight d s μz lam)⁻¹ +
        ‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ) • 1 by
          rw [combinedSpectralDensity_apply]; dsimp only [f, g]
          simp [h0, add_smul, Complex.ofReal_add]]
      exact Matrix.PosDef.smul Matrix.PosDef.one (by
        have := hw_pos lam hchi hbeta; exact_mod_cast (by positivity : (0 : ℝ) < _))
    · have hcont : Continuous fun lam : ℝ ↦ (star (w lam)⁻¹ * (w lam)⁻¹).re :=
        Complex.continuous_re.comp
          ((continuous_star.comp ((by fun_prop : Continuous w).inv₀ hw_ne)).mul
            ((by fun_prop : Continuous w).inv₀ hw_ne))
      refine (hcont.intervalIntegrable (-Real.pi) Real.pi).congr_ae ?_
      rw [Set.uIoc_of_le (by linarith [Real.pi_pos])]
      exact (ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self
        (isCanonicalFactorInv_iff.mp hinv_fac).2).mono fun lam h ↦ by
        have htr := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M.trace.re) h
        rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, hψ_ser,
          Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
          Nat.cast_one, smul_eq_mul, mul_one] at htr; exact htr.symm
  have ha_adm : IsAdmissibleForecastCoeff a :=
    isAdmissibleForecastCoeff_of_finite_support 0 fun k hk ↦ by ext _; simp [a, Nat.ne_of_gt hk]
  have hb_adm : IsAdmissibleForecastCoeff (gmCoeffTransform d s μ a) := by rwa [hb_eq]
  have hΦ : ∀ v : ℕ → Fin 1 → ℂ, blockMulVec (blockTranspose (lowerBlockToeplitz φ)) v = v :=
    fun v ↦ funext fun _ ↦ by
      rw [blockMulVec_transpose_lowerBlockToeplitz, tsum_eq_single 0 fun j hj ↦ by simp [φ, hj]]
      simp [φ]
  have hN2 : ∀ v : ℕ → Fin 1 → ℂ, seqL2NormSqOne (phiTildeCoeff φ v) = 0 := fun _ ↦
    (tsum_congr fun _ ↦ by
      rw [phiTildeCoeff_def, (tsum_congr fun _ ↦ by simp [φ]).trans tsum_zero]
      simp).trans tsum_zero
  have hrμ : ∀ m, rMuCoeff θ d s μ a m = if m = 0 then fun _ ↦ (α : ℂ) else (0 : Fin 1 → ℂ) :=
    fun m ↦ by
      rw [rMuCoeff_def, hb_eq]; cases m with
      | zero => rw [tsum_eq_single 0 fun p hp ↦ by ext _; simp [a, hp, Matrix.mulVec, dotProduct]]
                ext j; fin_cases j; simp [θ, a, Matrix.mulVec, dotProduct]
      | succ m => rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m)]
                  exact (tsum_congr fun _ ↦ by ext _; simp [a, Matrix.mulVec, dotProduct]).trans
                    tsum_zero
  have hg_cov : ∀ k : ℤ, noiseAutocovCoeff φ k = if k = 0 then 1 else 0 := fun k ↦ by
    rw [noiseAutocovCoeff_def, tsum_eq_single 0 fun m hm ↦ by split_ifs <;> simp [φ, hm]]
    by_cases hk : k = 0
    · subst hk; simp [φ]
    · by_cases hpos : 0 ≤ k <;> simp [hk, hpos, φ, show 0 ≤ k → k ≠ 0 → k.toNat ≠ 0 by omega]
  have hcG_pos : ∀ m, m ≠ 0 → cMuGCoeff ψ φ d s μ a m = 0 := fun m hm ↦
    (tsum_congr fun k ↦ by
      rw [(tsum_congr fun l ↦ by
            rw [hg_cov, ite_eq_right_iff.mpr (by omega)]; simp).trans tsum_zero,
        Matrix.mulVec_zero]).trans tsum_zero
  have hZa0 : blockMulVec (blockZ ψ φ) (gmFilteredCoeff d s μ a) 0 = fun _ ↦ ((α⁻¹ : ℝ) : ℂ) := by
    rw [blockMulVec_apply, tsum_eq_single 0 fun j hj ↦ by
      rw [blockZ_apply, (tsum_congr fun l ↦ by
        by_cases hjl : j ≤ l
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hjl h), hg_cov, ite_eq_right_iff.mpr (by omega)]
          simp
        · simp [hjl]).trans tsum_zero, Matrix.zero_mulVec],
      blockZ_apply, tsum_eq_single 0 fun l hl ↦ by rw [hg_cov]; simp [hl]]
    ext j; fin_cases j; simp [hg_cov, haμ_eq, ψ, Matrix.mulVec, dotProduct]
  have hIn : seqInner (rMuCoeff θ d s μ a)
      (blockMulVec (blockZ ψ φ) (gmFilteredCoeff d s μ a)) = 1 := by
    rw [seqInner_def, tsum_eq_single 0 fun k hk ↦ by simp [hrμ, hk]]
    simp only [hrμ, ↓reduceIte, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [hZa0]; simp [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hα_pos.ne')]
  have hMSE : factorizedMSE d s μ ψ θ φ a = (1 + Real.sqrt 5) / 2 := by
    rw [factorizedMSE_def, hΦ, hN2, hIn,
      show seqL2NormSq a = 1 by
        rw [seqL2NormSq_def, tsum_eq_single 0 fun k hk ↦ by simp [a, hk]]; simp [a],
      show seqL2NormSq (rMuCoeff θ d s μ a) = (3 + Real.sqrt 5) / 2 by
        rw [seqL2NormSq_def, tsum_eq_single 0 fun k hk ↦ by simp [hrμ, hk]]
        simp [hrμ, abs_of_pos hα_pos, hα_sq],
      show seqL2NormSqOne (cMuGCoeff ψ φ d s μ a) = 0 from
        (tsum_congr fun k ↦ by simp [hcG_pos (k + 1) (by omega)]).trans tsum_zero]
    simp; ring
  have hInt : factorizedMSEIntegral d s μ f g ψ θ φ a = (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) := by
    rw [factorizedMSE_eq_integral hcomb hψ_sum hnoise hinv_l ha_adm hb_adm hw, hMSE]
  have hPr : printedFactorizedMSE d s μ ψ θ φ a = (((5 + Real.sqrt 5) / 2 : ℝ) : ℂ) := by
    rw [printedFactorizedMSE_def]; dsimp only
    rw [hΦ, hN2, hIn,
      show seqL2NormSq (gmFilteredCoeff d s μ a) = 2 by
        rw [seqL2NormSq_def, tsum_eq_sum (s := Finset.range 2) fun k hk ↦ by
            rw [Finset.mem_range, not_lt] at hk
            simp [haμ_eq, show k ≠ 0 by omega, show k ≠ 1 by omega],
          Finset.sum_range_succ, Finset.sum_range_one]; simp [haμ_eq]; norm_num,
      show seqInner (fun m ↦ rMuCoeff θ d s μ a m - if m = 0 then 0 else cMuGCoeff ψ φ d s μ a m)
          (rMuCoeff θ d s μ a) = (((3 + Real.sqrt 5) / 2 : ℝ) : ℂ) by
        rw [seqInner_def, tsum_eq_single 0 fun k hk ↦ by simp [hrμ, hk]]
        simp only [hrμ, ↓reduceIte, sub_zero, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, RCLike.star_def, Complex.conj_ofReal, ← sq, ← Complex.ofReal_pow,
          hα_sq],
      show seqInnerOne (blockMulVec (blockZ ψ φ) (gmFilteredCoeff d s μ a))
          (fun m ↦ if m = 0 then 0 else cMuGCoeff ψ φ d s μ a m) = 0 from
        (tsum_congr fun k ↦ by simp [hcG_pos (k + 1) (by omega)]).trans tsum_zero]
    push_cast; ring
  refine ⟨ha_adm, hb_adm, hmin, hcomb, hinv_fac, hnoise,
    isTwoSidedInverseFactor_of_leftInverse_sq hinv_l, hMSE, hInt, hPr, ?_⟩
  rw [hPr, hInt]; intro h; have := Complex.ofReal_injective h; linarith

end Erratum1Counterexample

end Papers.arxiv_2511_04905
