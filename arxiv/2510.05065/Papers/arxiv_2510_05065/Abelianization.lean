module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Abhinav, Partha Guha, Indranil
   Mukherjee, "Quasi-integrability from PT-symmetry", arXiv:2510.05065 (v1),
   https://arxiv.org/abs/2510.05065. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05065.Defs

import Papers.arxiv_2510_05065.IntegrablePT
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# $\mathfrak{sl}(2)$ Loop Algebra and Abelianization $\mathcal{PT}$-Symmetry (Subsection 2.3)

Formalizes the $\mathfrak{sl}(2)$ loop-algebra commutators (`E57`), $\mathcal{PT}$-parities
(`E58`), and Abelianization gauge-rotation $\mathcal{PT}$-preservation (`63`, `NEq6`, `E60`, `E65`)
in Subsection 2.3 of `arXiv:2510.05065v1`.

## Main declarations

- `lieBracket_loopF_loopFPlus`, `lieBracket_loopF_loopFMinus`, `lieBracket_loopFMinus_loopFPlus`:
  $\mathfrak{sl}(2)$ loop-algebra brackets (`E57`).
- `ptMat_loopF`, `ptMat_loopFPlus`, `ptMat_loopFMinus`: $\mathcal{PT}$-parities of the
  $\mathfrak{sl}(2)$ loop-algebra generators (`E58`).
- `isPTEvenField_abelianizationGen`, `ptMat_exp`, `isPTEvenField_abelianizationGauge`,
  `isUnit_abelianizationGauge`, `isPTOddField_gaugeTransformLax`,
  `isPTOddField_gaugeTransformLax_exp`, `isPTEvenField_gaugeConjCurvature`,
  `isPTOddScalar_abelianizationAnomaly`: $\mathcal{PT}$-preservation across the Abelianization
  gauge transformation (`63`, `NEq6`, `E60`, `E65`).

## Source correspondence

- `MS_arxiv_Final.tex` (`arXiv:2510.05065v1`), Subsection 2.3
  (`\label{Se2}`, lines 317–346, equations `E57`, `E58`, `63`, `NEq6`, `E60`, `E65`).
-/

namespace Papers.arxiv_2510_05065

open Complex Matrix

public section

/-! ### $\mathfrak{sl}(2)$ loop-algebra commutators (`E57`) and $\mathcal{PT}$-parities (`E58`) -/

/-- Commutator $[F^m, F_+^n] = 2 F_-^{m+n}$ in the $\mathfrak{sl}(2)$ loop algebra (`E57`). -/
theorem lieBracket_loopF_loopFPlus {lam : ℝ} (hlam : lam ≠ 0) (m n : ℤ) :
    lieBracket (loopF lam m) (loopFPlus lam n) = (2 : ℂ) • loopFMinus lam (m + n) := by
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lieBracket_def, loopF_def, loopFPlus_def, loopFMinus_def, zpow_add₀ hlamC] <;>
    ring

/-- Commutator $[F^m, F_-^n] = 2 F_+^{m+n}$ in the $\mathfrak{sl}(2)$ loop algebra (`E57`). -/
theorem lieBracket_loopF_loopFMinus {lam : ℝ} (hlam : lam ≠ 0) (m n : ℤ) :
    lieBracket (loopF lam m) (loopFMinus lam n) = (2 : ℂ) • loopFPlus lam (m + n) := by
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lieBracket_def, loopF_def, loopFPlus_def, loopFMinus_def, zpow_add₀ hlamC] <;>
    ring

/-- Commutator $[F_-^m, F_+^n] = F^{m+n+1}$ in the $\mathfrak{sl}(2)$ loop algebra (`E57`). -/
theorem lieBracket_loopFMinus_loopFPlus {lam : ℝ} (hlam : lam ≠ 0) (m n : ℤ) :
    lieBracket (loopFMinus lam m) (loopFPlus lam n) = loopF lam (m + n + 1) := by
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [sq]
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  ext i j
  fin_cases i <;> fin_cases j
  · suffices ((lam : ℂ) ^ m / (Real.sqrt 2 : ℂ)) *
        ((lam : ℂ) ^ n / (Real.sqrt 2 : ℂ) * (lam : ℂ)) +
      ((lam : ℂ) ^ n / (Real.sqrt 2 : ℂ)) *
        ((lam : ℂ) ^ m / (Real.sqrt 2 : ℂ) * (lam : ℂ)) =
      (lam : ℂ) ^ m * (lam : ℂ) ^ n * (lam : ℂ) by
      simpa [lieBracket_def, loopF_def, loopFPlus_def, loopFMinus_def, zpow_add₀ hlamC] using this
    calc
      ((lam : ℂ) ^ m / (Real.sqrt 2 : ℂ)) *
          ((lam : ℂ) ^ n / (Real.sqrt 2 : ℂ) * (lam : ℂ)) +
        ((lam : ℂ) ^ n / (Real.sqrt 2 : ℂ)) *
          ((lam : ℂ) ^ m / (Real.sqrt 2 : ℂ) * (lam : ℂ))
        = (2 * ((lam : ℂ) ^ m * (lam : ℂ) ^ n * (lam : ℂ))) / (Real.sqrt 2 : ℂ) ^ 2 := by ring
      _ = (lam : ℂ) ^ m * (lam : ℂ) ^ n * (lam : ℂ) := by rw [hsq]; ring
  · simp [lieBracket_def, loopF_def, loopFPlus_def, loopFMinus_def]
  · simp [lieBracket_def, loopF_def, loopFPlus_def, loopFMinus_def]
  · suffices -((lam : ℂ) ^ m / (Real.sqrt 2 : ℂ) * (lam : ℂ) *
        ((lam : ℂ) ^ n / (Real.sqrt 2 : ℂ))) -
      ((lam : ℂ) ^ n / (Real.sqrt 2 : ℂ) * (lam : ℂ)) *
        ((lam : ℂ) ^ m / (Real.sqrt 2 : ℂ)) =
      -((lam : ℂ) ^ m * (lam : ℂ) ^ n * (lam : ℂ)) by
      simpa [lieBracket_def, loopF_def, loopFPlus_def, loopFMinus_def, zpow_add₀ hlamC] using this
    calc
      -((lam : ℂ) ^ m / (Real.sqrt 2 : ℂ) * (lam : ℂ) *
          ((lam : ℂ) ^ n / (Real.sqrt 2 : ℂ))) -
        ((lam : ℂ) ^ n / (Real.sqrt 2 : ℂ) * (lam : ℂ)) *
          ((lam : ℂ) ^ m / (Real.sqrt 2 : ℂ))
        = -(2 * ((lam : ℂ) ^ m * (lam : ℂ) ^ n * (lam : ℂ))) / (Real.sqrt 2 : ℂ) ^ 2 := by ring
      _ = -((lam : ℂ) ^ m * (lam : ℂ) ^ n * (lam : ℂ)) := by rw [hsq]; ring

/-- Diagonal loop-algebra generator $F^n$ is $\mathcal{PT}$-even for $\lambda \in \mathbb{R}$
(`E58`). -/
theorem ptMat_loopF (lam : ℝ) (n : ℤ) : ptMat (loopF lam n) = loopF lam n := by
  rw [loopF_def, ptMat_smul_complex, ptMat_sigmaZ]
  simp [Complex.conj_ofReal]

/-- Off-diagonal loop-algebra generator $F_+^n$ is $\mathcal{PT}$-odd for $\lambda \in \mathbb{R}$
(`E58`). -/
theorem ptMat_loopFPlus (lam : ℝ) (n : ℤ) : ptMat (loopFPlus lam n) = -loopFPlus lam n := by
  rw [loopFPlus_def, ptMat_smul_complex, ptMat_add, ptMat_sigmaPlus, ptMat_smul_complex,
    ptMat_sigmaMinus]
  have hc : star (((lam : ℂ) ^ n) / (Real.sqrt 2 : ℂ)) = ((lam : ℂ) ^ n) / (Real.sqrt 2 : ℂ) := by
    simp [Complex.conj_ofReal]
  have hl : star (lam : ℂ) = (lam : ℂ) := by simp [Complex.conj_ofReal]
  rw [hc, hl]
  module

/-- Off-diagonal loop-algebra generator $F_-^n$ is $\mathcal{PT}$-odd for $\lambda \in \mathbb{R}$
(`E58`). -/
theorem ptMat_loopFMinus (lam : ℝ) (n : ℤ) : ptMat (loopFMinus lam n) = -loopFMinus lam n := by
  rw [loopFMinus_def, ptMat_smul_complex, ptMat_sub, ptMat_sigmaPlus, ptMat_smul_complex,
    ptMat_sigmaMinus]
  have hc :
      star (((lam : ℂ) ^ n) / (Real.sqrt 2 : ℂ)) =
        ((lam : ℂ) ^ n) / (Real.sqrt 2 : ℂ) := by
    simp [Complex.conj_ofReal]
  have hl : star (lam : ℂ) = (lam : ℂ) := by simp [Complex.conj_ofReal]
  rw [hc, hl]
  module

/-! ### Abelianization gauge rotation (`NEq6`, `E60`, `63`, `E65`) -/

private lemma ptMat_one_local : ptMat 1 = (1 : Mat2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ptMat_def, matConj_def, Matrix.mul_apply]

/-- Matrix $\mathcal{PT}$-conjugation commutes with the matrix exponential:
$\mathcal{PT}(\exp(M)) = \exp(\mathcal{PT}(M))$ (`E60`). -/
theorem ptMat_exp (M : Mat2) : ptMat (NormedSpace.exp M) = NormedSpace.exp (ptMat M) := by
  have hmc : ∀ A : Mat2, matConj A = (Aᴴ)ᵀ := fun A ↦ by
    ext i j
    rfl
  have hsz_sq : sigmaZ * sigmaZ = (1 : Mat2) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hsz_inv : sigmaZ⁻¹ = sigmaZ := Matrix.inv_eq_right_inv hsz_sq
  have hsz_unit : IsUnit sigmaZ := isUnit_iff_exists_inv.mpr ⟨sigmaZ, hsz_sq⟩
  have h1 := Matrix.exp_conj sigmaZ (matConj M) hsz_unit
  rw [hsz_inv, ← ptMat_def] at h1
  rw [ptMat_def, hmc (NormedSpace.exp M), ← Matrix.exp_conjTranspose, ← Matrix.exp_transpose,
    ← hmc M, ← h1]

/-- When $\alpha_{-n}$ is $\mathcal{PT}$-odd and $\beta_{-n}$ is $\mathcal{PT}$-even (`NEq6`),
the Abelianization generator $G = \sum_{n=1}^N (\alpha_{-n} F_-^{-n} + \beta_{-n} F^{-n})$ is
$\mathcal{PT}$-even (`E60`). -/
theorem isPTEvenField_abelianizationGen (N : ℕ) {alpha beta : ℤ → ℝ → ℝ → ℂ}
    (halpha : ∀ n : ℕ, IsPTOddScalar (alpha (-(n : ℤ))))
    (hbeta : ∀ n : ℕ, IsPTEvenScalar (beta (-(n : ℤ))))
    (lam : ℝ) :
    IsPTEvenField (abelianizationGen N alpha beta lam) := by
  intro x t
  simp only [ptField_apply, abelianizationGen_def]
  have hsum : ∀ s : Finset ℕ,
      ptMat (∑ n ∈ s, (alpha (-(n : ℤ)) (-x) (-t) • loopFMinus lam (-(n : ℤ)) +
        beta (-(n : ℤ)) (-x) (-t) • loopF lam (-(n : ℤ)))) =
      ∑ n ∈ s, ptMat (alpha (-(n : ℤ)) (-x) (-t) • loopFMinus lam (-(n : ℤ)) +
        beta (-(n : ℤ)) (-x) (-t) • loopF lam (-(n : ℤ))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [ptMat_zero]
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ptMat_add, ih]
  rw [hsum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [ptMat_add, ptMat_smul_complex, ptMat_smul_complex, ptMat_loopFMinus, ptMat_loopF]
  have ha := halpha n x t
  have hb := hbeta n x t
  simp only [ptScalar_apply] at ha hb
  rw [ha, hb]
  module

/-- If the Abelianization generator $G$ is $\mathcal{PT}$-even, then the gauge group element
$g = \exp(G)$ is $\mathcal{PT}$-even (`E60`). -/
theorem isPTEvenField_abelianizationGauge {G : ℝ → ℝ → Mat2} (hG : IsPTEvenField G) :
    IsPTEvenField (abelianizationGauge G) := by
  intro x t
  simp only [ptField_apply, abelianizationGauge_def, ptMat_exp]
  rw [← ptField_apply, hG x t]

/-- Every Abelianization gauge group element $g(x, t) = \exp(G(x, t))$ is invertible. -/
theorem isUnit_abelianizationGauge (G : ℝ → ℝ → Mat2) (x t : ℝ) :
    IsUnit (abelianizationGauge G x t) :=
  Matrix.isUnit_exp (G x t)

private lemma ptMat_inv_of_ptEven {g : ℝ → ℝ → Mat2} (hg : IsPTEvenField g)
    (hg_unit : ∀ x t : ℝ, IsUnit (g x t)) (x t : ℝ) :
    ptMat ((g (-x) (-t))⁻¹) = (g x t)⁻¹ := by
  rcases (hg_unit (-x) (-t)).exists_left_inv with ⟨u, hu⟩
  have hdet1 : IsUnit (g (-x) (-t)).det := (Matrix.isUnit_iff_isUnit_det _).mp (hg_unit (-x) (-t))
  have hdet2 : IsUnit (g x t).det := (Matrix.isUnit_iff_isUnit_det _).mp (hg_unit x t)
  have hinv_eq : (g (-x) (-t))⁻¹ = u := by
    calc
      (g (-x) (-t))⁻¹ = (u * g (-x) (-t)) * (g (-x) (-t))⁻¹ := by rw [hu, one_mul]
      _ = u * (g (-x) (-t) * (g (-x) (-t))⁻¹) := by rw [Matrix.mul_assoc]
      _ = u := by rw [Matrix.mul_nonsing_inv _ hdet1, mul_one]
  have hu_pt : ptMat u * g x t = 1 := by
    have h := congrArg ptMat hu
    rw [ptMat_mul, ptMat_one_local] at h
    have hg_eq : ptMat (g (-x) (-t)) = g x t := hg x t
    rwa [hg_eq] at h
  rw [hinv_eq]
  calc
    ptMat u = ptMat u * (g x t * (g x t)⁻¹) := by rw [Matrix.mul_nonsing_inv _ hdet2, mul_one]
    _ = (ptMat u * g x t) * (g x t)⁻¹ := by rw [Matrix.mul_assoc]
    _ = (g x t)⁻¹ := by rw [hu_pt, one_mul]

/-- Under a $\mathcal{PT}$-even gauge element $g$ with $\mathcal{PT}$-odd derivative
$\partial_\mu g$, gauge rotation $\tilde{L}^d_\mu = g L^d_\mu g^{-1} + (\partial_\mu g) g^{-1}$
preserves $\mathcal{PT}$-oddness of the Lax pair (`63`, `E60`). -/
theorem isPTOddField_gaugeTransformLax {g dL dG : ℝ → ℝ → Mat2}
    (hg : IsPTEvenField g) (hdL : IsPTOddField dL) (hdG : IsPTOddField dG)
    (hg_unit : ∀ x t : ℝ, IsUnit (g x t)) :
    IsPTOddField (fun x t ↦ gaugeTransformLax (g x t) (dL x t) (dG x t)) := by
  intro x t
  have hinv_pt := ptMat_inv_of_ptEven hg hg_unit x t
  simp only [ptField_apply, gaugeTransformLax_def, ptMat_add, ptMat_mul, hinv_pt]
  have hg' : ptMat (g (-x) (-t)) = g x t := hg x t
  have hdL' : ptMat (dL (-x) (-t)) = -dL x t := hdL x t
  have hdG' : ptMat (dG (-x) (-t)) = -dG x t := hdG x t
  rw [hg', hdL', hdG']
  noncomm_ring

/-- End-to-end $\mathcal{PT}$-oddness of the gauge-rotated spatial and temporal Lax components
$\tilde{A}_d = g A_d g^{-1} + (\partial_x g) g^{-1}$ and
$\tilde{B}_d = g B_d g^{-1} + (\partial_t g) g^{-1}$ for $g = \exp(G)$ with $\mathcal{PT}$-even
generator $G$ (`63`, `NEq6`, `E60`). -/
theorem isPTOddField_gaugeTransformLax_exp {G Ad Bd : ℝ → ℝ → Mat2}
    (hG : IsPTEvenField G) (hAd : IsPTOddField Ad) (hBd : IsPTOddField Bd) :
    IsPTOddField (fun x t ↦
        gaugeTransformLax (abelianizationGauge G x t) (Ad x t)
          (fieldDerivX (abelianizationGauge G) x t)) ∧
      IsPTOddField (fun x t ↦
        gaugeTransformLax (abelianizationGauge G x t) (Bd x t)
          (fieldDerivT (abelianizationGauge G) x t)) := by
  have hg : IsPTEvenField (abelianizationGauge G) := isPTEvenField_abelianizationGauge hG
  have hg_fun : ptField (abelianizationGauge G) = abelianizationGauge G :=
    funext fun y ↦ funext (hg y)
  have hdx : IsPTOddField (fieldDerivX (abelianizationGauge G)) := by
    intro x t
    have h := fieldDerivX_ptField (abelianizationGauge G) x t
    rw [hg_fun] at h
    exact neg_eq_iff_eq_neg.mp h.symm
  have hdt : IsPTOddField (fieldDerivT (abelianizationGauge G)) := by
    intro x t
    have h := fieldDerivT_ptField (abelianizationGauge G) x t
    rw [hg_fun] at h
    exact neg_eq_iff_eq_neg.mp h.symm
  exact ⟨isPTOddField_gaugeTransformLax hg hAd hdx (isUnit_abelianizationGauge G),
    isPTOddField_gaugeTransformLax hg hBd hdt (isUnit_abelianizationGauge G)⟩

/-- Under a $\mathcal{PT}$-even gauge element $g$, conjugation $g F_{tx} g^{-1}$ preserves
$\mathcal{PT}$-evenness of the curvature tensor (`E65`). -/
theorem isPTEvenField_gaugeConjCurvature {g F : ℝ → ℝ → Mat2}
    (hg : IsPTEvenField g) (hF : IsPTEvenField F)
    (hg_unit : ∀ x t : ℝ, IsUnit (g x t)) :
    IsPTEvenField (fun x t ↦ g x t * F x t * (g x t)⁻¹) := by
  intro x t
  have hinv_pt := ptMat_inv_of_ptEven hg hg_unit x t
  simp only [ptField_apply, ptMat_mul, hinv_pt]
  have hg' : ptMat (g (-x) (-t)) = g x t := hg x t
  have hF' : ptMat (F (-x) (-t)) = F x t := hF x t
  rw [hg', hF']

/-- In the Abelianized charge variation $\frac{d}{dt} Q^n(t) = \int dx\, f_n^+ \mathcal{X}$
(`E65`), when $f_n^+$ is $\mathcal{PT}$-odd and $\mathcal{X}$ is $\mathcal{PT}$-even, the
anomalous integrand $f_n^+ \mathcal{X}$ is $\mathcal{PT}$-odd. -/
theorem isPTOddScalar_abelianizationAnomaly {fnPlus X : ℝ → ℝ → ℂ}
    (hfn : IsPTOddScalar fnPlus) (hX : IsPTEvenScalar X) :
    IsPTOddScalar (fun x t ↦ fnPlus x t * X x t) := by
  intro x t
  simp only [ptScalar_apply, star_mul]
  rw [← ptScalar_apply fnPlus x t, ← ptScalar_apply X x t, hfn x t, hX x t]
  ring

end

end Papers.arxiv_2510_05065
