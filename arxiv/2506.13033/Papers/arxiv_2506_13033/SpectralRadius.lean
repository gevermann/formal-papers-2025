module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao V. Cavalcanti, Laurent Lessard, Ashia
   C. Wilson, "Adaptive Acceleration Without Strong Convexity Priors Or Restarts",
   arXiv:2506.13033v3, https://arxiv.org/abs/2506.13033v3. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_13033.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FinCases

/-!
# Mode Matrices and Spectral Radius Bounds

Spectral analysis of the `2 × 2` mode transition matrices `G_i(m_t)` and conjugate `[y, x]^⊤`
mode matrices governing NAG-free along Hessian eigendirections of `f ∈ \mathcal{S}(L, m)`,
closed-form spectral radius and eigenvalue separation bounds, and accelerated-rate bounds for
accurate curvature estimates (`appendices/app_local_acceleration.tex`, lines 196–312, 325–568,
591–745) in *Adaptive Acceleration Without Strong Convexity Priors Or Restarts*
(`arXiv:2506.13033v3`).
-/

public section

namespace Papers.arxiv_2506_13033

noncomputable section

open Polynomial Set
open scoped Matrix

/-! ### 2×2 Mode Matrices, Discriminant, and Eigenvalues -/

/-- Companion matrix `G_i(s)` (`\eqref{la:def:Git}`) governing `[x_{i, t-1}, x_{i, t}]^⊤`. -/
def companionMat (LBar s ℓ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1],
    ![-nagFreeMomentum LBar s * (1 - ℓ / LBar),
      (1 + nagFreeMomentum LBar s) * (1 - ℓ / LBar)]]

@[simp] theorem companionMat_zero_zero (LBar s ℓ : ℝ) : companionMat LBar s ℓ 0 0 = 0 := by rfl
@[simp] theorem companionMat_zero_one (LBar s ℓ : ℝ) : companionMat LBar s ℓ 0 1 = 1 := by rfl
@[simp] theorem companionMat_one_zero (LBar s ℓ : ℝ) :
    companionMat LBar s ℓ 1 0 = -nagFreeMomentum LBar s * (1 - ℓ / LBar) := by rfl
@[simp] theorem companionMat_one_one (LBar s ℓ : ℝ) :
    companionMat LBar s ℓ 1 1 = (1 + nagFreeMomentum LBar s) * (1 - ℓ / LBar) := by rfl
@[simp] theorem companionMat_mulVec_zero (LBar s ℓ : ℝ) (v : Fin 2 → ℝ) :
    (companionMat LBar s ℓ *ᵥ v) 0 = v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
@[simp] theorem companionMat_mulVec_one (LBar s ℓ : ℝ) (v : Fin 2 → ℝ) :
    (companionMat LBar s ℓ *ᵥ v) 1 =
      -nagFreeMomentum LBar s * (1 - ℓ / LBar) * v 0 +
        (1 + nagFreeMomentum LBar s) * (1 - ℓ / LBar) * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Conjugate `2 × 2` mode transition matrix governing `[y_{i, t}, x_{i, t}]^⊤` for all `t ≥ 0`. -/
def modeMat (LBar s ℓ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1 - ℓ / LBar],
    ![-nagFreeMomentum LBar s, (1 + nagFreeMomentum LBar s) * (1 - ℓ / LBar)]]

@[simp] theorem modeMat_zero_zero (LBar s ℓ : ℝ) : modeMat LBar s ℓ 0 0 = 0 := by rfl
@[simp] theorem modeMat_zero_one (LBar s ℓ : ℝ) : modeMat LBar s ℓ 0 1 = 1 - ℓ / LBar := by rfl
@[simp] theorem modeMat_one_zero (LBar s ℓ : ℝ) :
    modeMat LBar s ℓ 1 0 = -nagFreeMomentum LBar s := by rfl
@[simp] theorem modeMat_one_one (LBar s ℓ : ℝ) :
    modeMat LBar s ℓ 1 1 = (1 + nagFreeMomentum LBar s) * (1 - ℓ / LBar) := by rfl

/-- Diagonal scaling matrix `S = \mathrm{diag}(1 - ℓ / LBar, 1)`. -/
def modeScaleMat (LBar ℓ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 - ℓ / LBar, 0], ![0, 1]]

theorem modeScaleMat_mul_companionMat (LBar s ℓ : ℝ) :
    modeScaleMat LBar ℓ * companionMat LBar s ℓ = modeMat LBar s ℓ * modeScaleMat LBar ℓ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [modeScaleMat, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

@[simp] theorem trace_companionMat (LBar s ℓ : ℝ) :
    (companionMat LBar s ℓ).trace = (1 + nagFreeMomentum LBar s) * (1 - ℓ / LBar) := by
  simp [Matrix.trace, Fin.sum_univ_two]
@[simp] theorem det_companionMat (LBar s ℓ : ℝ) :
    (companionMat LBar s ℓ).det = nagFreeMomentum LBar s * (1 - ℓ / LBar) := by
  simp [Matrix.det_fin_two]

/-- Discriminant `\Delta(LBar, s, ℓ)` (`\eqref{la:def:Delta}`). -/
def nagDiscriminant (LBar s ℓ : ℝ) : ℝ :=
  (1 + nagFreeMomentum LBar s) ^ 2 / 4 * (1 - ℓ / LBar) ^ 2 -
    nagFreeMomentum LBar s * (1 - ℓ / LBar)

theorem one_add_nagFreeMomentum {LBar : ℝ} (hL : 0 < LBar) (s : ℝ) :
    1 + nagFreeMomentum LBar s = 2 * Real.sqrt LBar / (Real.sqrt LBar + Real.sqrt s) := by
  have hden : Real.sqrt LBar + Real.sqrt s ≠ 0 :=
    (add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hL) (Real.sqrt_nonneg s)).ne'
  rw [nagFreeMomentum_def]; field_simp; ring

theorem nagFreeMomentum_pos {LBar s : ℝ} (hs : 0 ≤ s) (hlt : s < LBar) :
    0 < nagFreeMomentum LBar s := by
  rw [nagFreeMomentum_def]
  exact div_pos (sub_pos.mpr (Real.sqrt_lt_sqrt hs hlt))
    (add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (hs.trans_lt hlt)) (Real.sqrt_nonneg s))

/-- Identity `\eqref{la:id:beta-ratio}`:
`4 \beta(LBar, s) LBar / (1 + \beta(LBar, s))^2 = LBar - s`. -/
theorem nagFreeMomentum_ratio_eq {LBar s : ℝ} (hL : 0 < LBar) (hs : 0 ≤ s) :
    4 * nagFreeMomentum LBar s * LBar / (1 + nagFreeMomentum LBar s) ^ 2 = LBar - s := by
  have hden := add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hL) (Real.sqrt_nonneg s)
  have hsqL : Real.sqrt LBar ^ 2 = LBar := Real.sq_sqrt hL.le
  have hsqs : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs
  rw [one_add_nagFreeMomentum hL s, nagFreeMomentum_def]; field_simp; nlinarith [hsqL, hsqs]

/-- Factored algebraic form
`\Delta(LBar, s, ℓ) = (LBar - ℓ)(s - ℓ) / (LBar (\sqrt{LBar} + \sqrt{s})^2)`. -/
theorem nagDiscriminant_eq {LBar s ℓ : ℝ} (hL : 0 < LBar) (hs : 0 ≤ s) :
    nagDiscriminant LBar s ℓ =
      (LBar - ℓ) * (s - ℓ) / (LBar * (Real.sqrt LBar + Real.sqrt s) ^ 2) := by
  have hden := add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hL) (Real.sqrt_nonneg s)
  have hsqL : Real.sqrt LBar ^ 2 = LBar := Real.sq_sqrt hL.le
  have hsqs : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs
  rw [nagDiscriminant, one_add_nagFreeMomentum hL s, nagFreeMomentum_def]; field_simp
  rw [show (Real.sqrt LBar + Real.sqrt s) * 4 * LBar * (Real.sqrt LBar - Real.sqrt s) =
    4 * LBar * (LBar - s) by nlinarith [hsqL, hsqs], hsqL]; ring

theorem nagDiscriminant_neg_iff {LBar s ℓ : ℝ} (hL : 0 < LBar) (hs : 0 ≤ s) (hℓ : ℓ ≤ LBar) :
    nagDiscriminant LBar s ℓ < 0 ↔ s < ℓ ∧ ℓ < LBar := by
  have hden := mul_pos hL
    (sq_pos_of_pos (add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hL) (Real.sqrt_nonneg s)))
  rw [nagDiscriminant_eq hL hs, div_lt_iff₀ hden, zero_mul]
  refine ⟨fun hnum ↦ ?_, fun ⟨hsℓ, hℓL⟩ ↦ mul_neg_of_pos_of_neg (sub_pos.mpr hℓL) (sub_neg.mpr hsℓ)⟩
  have hLℓ : 0 < LBar - ℓ := by
    rcases (sub_nonneg.mpr hℓ).eq_or_lt with hEq | hpos
    · rw [← hEq, zero_mul] at hnum; exact (lt_irrefl 0 hnum).elim
    · exact hpos
  have hsℓ : s - ℓ < 0 := by nlinarith
  exact ⟨by linarith, by linarith⟩

theorem nagDiscriminant_nonneg_iff {LBar s ℓ : ℝ} (hL : 0 < LBar) (hs : 0 ≤ s) (hℓ : ℓ ≤ LBar) :
    0 ≤ nagDiscriminant LBar s ℓ ↔ ¬ (s < ℓ ∧ ℓ < LBar) := by
  rw [← not_lt, nagDiscriminant_neg_iff hL hs hℓ]

/-- Plus-branch eigenvalue `\zeta(LBar, s, ℓ) \in ℂ` (`\eqref{la:id:eig}`). -/
def nagEigPlus (LBar s ℓ : ℝ) : ℂ :=
  let trHalf : ℝ := (1 + nagFreeMomentum LBar s) / 2 * (1 - ℓ / LBar)
  let Δ : ℝ := nagDiscriminant LBar s ℓ
  if 0 ≤ Δ then ((trHalf + Real.sqrt Δ : ℝ) : ℂ) else ⟨trHalf, Real.sqrt (-Δ)⟩

/-- Minus-branch eigenvalue `\xi(LBar, s, ℓ) \in ℂ` (`\eqref{la:id:eig}`). -/
def nagEigMinus (LBar s ℓ : ℝ) : ℂ :=
  let trHalf : ℝ := (1 + nagFreeMomentum LBar s) / 2 * (1 - ℓ / LBar)
  let Δ : ℝ := nagDiscriminant LBar s ℓ
  if 0 ≤ Δ then ((trHalf - Real.sqrt Δ : ℝ) : ℂ) else ⟨trHalf, -Real.sqrt (-Δ)⟩

theorem nagEigPlus_add_nagEigMinus (LBar s ℓ : ℝ) :
    nagEigPlus LBar s ℓ + nagEigMinus LBar s ℓ =
      (((companionMat LBar s ℓ).trace : ℝ) : ℂ) := by
  rw [nagEigPlus, nagEigMinus, trace_companionMat]
  split_ifs with hΔ
  · push_cast; ring
  · apply Complex.ext
    · simp [Complex.add_re]; ring
    · simp [Complex.add_im]

theorem nagEigPlus_mul_nagEigMinus (LBar s ℓ : ℝ) :
    nagEigPlus LBar s ℓ * nagEigMinus LBar s ℓ =
      (((companionMat LBar s ℓ).det : ℝ) : ℂ) := by
  rw [nagEigPlus, nagEigMinus, det_companionMat]
  split_ifs with hΔ
  · rw [← Complex.ofReal_mul]; congr 1
    calc
      _ = ((1 + nagFreeMomentum LBar s) / 2 * (1 - ℓ / LBar)) ^ 2 -
            Real.sqrt (nagDiscriminant LBar s ℓ) ^ 2 := by ring
      _ = nagFreeMomentum LBar s * (1 - ℓ / LBar) := by
          rw [Real.sq_sqrt hΔ, nagDiscriminant]; ring
  · push Not at hΔ; apply Complex.ext
    · simp only [Complex.mul_re, mul_neg, sub_neg_eq_add, Complex.ofReal_re]
      calc
        _ = ((1 + nagFreeMomentum LBar s) / 2 * (1 - ℓ / LBar)) ^ 2 +
              Real.sqrt (-nagDiscriminant LBar s ℓ) ^ 2 := by ring
        _ = nagFreeMomentum LBar s * (1 - ℓ / LBar) := by
            rw [Real.sq_sqrt (by linarith), nagDiscriminant]; ring
    · simp only [Complex.mul_im, mul_neg, Complex.ofReal_im]; ring

theorem charpoly_companionMat (LBar s ℓ : ℝ) :
    ((companionMat LBar s ℓ).map Complex.ofReal).charpoly =
      (X - C (nagEigPlus LBar s ℓ)) * (X - C (nagEigMinus LBar s ℓ)) := by
  rw [Matrix.charpoly_fin_two]
  have htr : ((companionMat LBar s ℓ).map Complex.ofReal).trace =
      nagEigPlus LBar s ℓ + nagEigMinus LBar s ℓ := by
    rw [nagEigPlus_add_nagEigMinus, Matrix.trace, Fin.sum_univ_two, trace_companionMat]; simp
  have hdet : ((companionMat LBar s ℓ).map Complex.ofReal).det =
      nagEigPlus LBar s ℓ * nagEigMinus LBar s ℓ := by
    rw [nagEigPlus_mul_nagEigMinus, Matrix.det_fin_two, det_companionMat]; simp
  rw [htr, hdet, map_add, map_mul]; ring

theorem charpoly_modeMat (LBar s ℓ : ℝ) :
    ((modeMat LBar s ℓ).map Complex.ofReal).charpoly =
      (X - C (nagEigPlus LBar s ℓ)) * (X - C (nagEigMinus LBar s ℓ)) := by
  rw [Matrix.charpoly_fin_two, ← charpoly_companionMat, Matrix.charpoly_fin_two]
  congr 2
  rw [Matrix.det_fin_two, Matrix.det_fin_two]; simp; ring

/-- Spectral radius `\rho(LBar, s, ℓ)` (`\eqref{la:def:rho}`). -/
def nagSpectralRadius (LBar s ℓ : ℝ) : ℝ :=
  max ‖nagEigPlus LBar s ℓ‖ ‖nagEigMinus LBar s ℓ‖

theorem nagSpectralRadius_nonneg (LBar s ℓ : ℝ) : 0 ≤ nagSpectralRadius LBar s ℓ :=
  (norm_nonneg _).trans (le_max_left _ _)
theorem norm_nagEigPlus_le_nagSpectralRadius (LBar s ℓ : ℝ) :
    ‖nagEigPlus LBar s ℓ‖ ≤ nagSpectralRadius LBar s ℓ := le_max_left _ _
theorem norm_nagEigMinus_le_nagSpectralRadius (LBar s ℓ : ℝ) :
    ‖nagEigMinus LBar s ℓ‖ ≤ nagSpectralRadius LBar s ℓ := le_max_right _ _

/-! ### Properties of the Spectral Radius `\rho`: Closed Form, Monotonicity, and Separation -/

private lemma sqrt_nagDiscriminant_le_trHalf {LBar s ℓ : ℝ} (hL : 0 < LBar) (hs : s ≤ LBar)
    (hℓ : ℓ ≤ LBar) :
    Real.sqrt (nagDiscriminant LBar s ℓ) ≤
      (1 + nagFreeMomentum LBar s) / 2 * (1 - ℓ / LBar) := by
  have hβ := nagFreeMomentum_nonneg hs
  have hq : 0 ≤ 1 - ℓ / LBar := sub_nonneg.mpr ((div_le_one hL).mpr hℓ)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩; rw [nagDiscriminant]; nlinarith

private lemma norm_complex_mk_eq_sqrt (a b : ℝ) :
    ‖(⟨a, b⟩ : ℂ)‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_mk]; ring_nf

theorem norm_nagEigPlus_eq_nagSpectralRadius {LBar s ℓ : ℝ} (hL : 0 < LBar) (hs : s ≤ LBar)
    (hℓ : ℓ ≤ LBar) :
    ‖nagEigPlus LBar s ℓ‖ = nagSpectralRadius LBar s ℓ := by
  rw [nagSpectralRadius, nagEigPlus, nagEigMinus]
  split_ifs with hΔ
  · have hle := sqrt_nagDiscriminant_le_trHalf hL hs hℓ
    have hsq0 := Real.sqrt_nonneg (nagDiscriminant LBar s ℓ)
    rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg (by linarith), max_eq_left (by linarith)]
  · rw [norm_complex_mk_eq_sqrt, norm_complex_mk_eq_sqrt]; simp

theorem nagEig_im_ne_zero_iff {LBar s ℓ : ℝ} (hL : 0 < LBar) (hs : 0 ≤ s) (hℓ : ℓ ≤ LBar) :
    (nagEigPlus LBar s ℓ).im ≠ 0 ↔ s < ℓ ∧ ℓ < LBar := by
  rw [← nagDiscriminant_neg_iff hL hs hℓ, nagEigPlus]
  split_ifs with hΔ
  · simp [not_lt.mpr hΔ]
  · push Not at hΔ; simp [(Real.sqrt_pos.mpr (neg_pos.mpr hΔ)).ne', hΔ]

theorem nagSpectralRadius_of_not_lt {LBar s ℓ : ℝ} (hL : 0 < LBar) (hs0 : 0 ≤ s) (hs : s ≤ LBar)
    (hℓ : ℓ ≤ LBar) (hnot : ¬ (s < ℓ ∧ ℓ < LBar)) :
    nagSpectralRadius LBar s ℓ =
      (1 + nagFreeMomentum LBar s) / 2 * (1 - ℓ / LBar) +
        Real.sqrt (nagDiscriminant LBar s ℓ) := by
  have hΔ := (nagDiscriminant_nonneg_iff hL hs0 hℓ).mpr hnot
  rw [← norm_nagEigPlus_eq_nagSpectralRadius hL hs hℓ, nagEigPlus]; split_ifs
  have hle := sqrt_nagDiscriminant_le_trHalf hL hs hℓ
  have hsq0 := Real.sqrt_nonneg (nagDiscriminant LBar s ℓ)
  rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]

theorem nagSpectralRadius_eq_real_of_le {LBar s ℓ : ℝ} (hL : 0 < LBar) (hℓ0 : 0 ≤ ℓ)
    (hℓs : ℓ ≤ s) (hs : s ≤ LBar) :
    nagSpectralRadius LBar s ℓ =
      (1 + nagFreeMomentum LBar s) / 2 * (1 - ℓ / LBar) +
        Real.sqrt (nagDiscriminant LBar s ℓ) :=
  nagSpectralRadius_of_not_lt hL (hℓ0.trans hℓs) hs (hℓs.trans hs) (fun h ↦ by linarith [h.1])

/-- Closed-form spectral radius for `0 ≤ ℓ ≤ s ≤ LBar`. -/
theorem nagSpectralRadius_of_le {LBar s ℓ : ℝ} (hL : 0 < LBar) (hℓ0 : 0 ≤ ℓ) (hℓs : ℓ ≤ s)
    (hs : s ≤ LBar) :
    nagSpectralRadius LBar s ℓ =
      Real.sqrt (LBar - ℓ) / Real.sqrt LBar *
        (Real.sqrt (LBar - ℓ) + Real.sqrt (s - ℓ)) / (Real.sqrt LBar + Real.sqrt s) := by
  have hden := add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hL) (Real.sqrt_nonneg s)
  have hLℓ0 : 0 ≤ LBar - ℓ := sub_nonneg.mpr (hℓs.trans hs)
  have hsqL2 : Real.sqrt LBar ^ 2 = LBar := Real.sq_sqrt hL.le
  have hsqLℓ2 : Real.sqrt (LBar - ℓ) ^ 2 = LBar - ℓ := Real.sq_sqrt hLℓ0
  rw [nagSpectralRadius_eq_real_of_le hL hℓ0 hℓs hs, one_add_nagFreeMomentum hL s,
    nagDiscriminant_eq hL (hℓ0.trans hℓs),
    Real.sqrt_div (mul_nonneg hLℓ0 (sub_nonneg.mpr hℓs)), Real.sqrt_mul hLℓ0,
    Real.sqrt_mul hL.le, Real.sqrt_sq hden.le]
  field_simp; nlinarith [hsqL2, hsqLℓ2]

/-- Under-damped spectral radius expression `\eqref{la:id:rho-expression-complex}`. -/
theorem nagSpectralRadius_of_ge {LBar s ℓ : ℝ} (hL : 0 < LBar) (hs0 : 0 ≤ s) (hsℓ : s ≤ ℓ)
    (hℓ : ℓ ≤ LBar) :
    nagSpectralRadius LBar s ℓ = Real.sqrt (nagFreeMomentum LBar s * (1 - ℓ / LBar)) := by
  rw [← norm_nagEigPlus_eq_nagSpectralRadius hL (hsℓ.trans hℓ) hℓ, nagEigPlus]
  split_ifs with hΔ
  · have hnot := (nagDiscriminant_nonneg_iff hL hs0 hℓ).mp hΔ
    rcases hsℓ.eq_or_lt with rfl | hslt
    · have hΔ0 : nagDiscriminant LBar s s = 0 := by rw [nagDiscriminant_eq hL hs0]; simp
      have hsqL := Real.sqrt_pos.mpr hL
      have hden := add_pos_of_pos_of_nonneg hsqL (Real.sqrt_nonneg s)
      have hsqL2 : Real.sqrt LBar ^ 2 = LBar := Real.sq_sqrt hL.le
      have hsqs2 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0
      have hdiff : (Real.sqrt LBar - Real.sqrt s) * (Real.sqrt LBar + Real.sqrt s) = LBar - s := by
        nlinarith [hsqL2, hsqs2]
      have h1 : (1 + nagFreeMomentum LBar s) / 2 * (1 - s / LBar) =
          (Real.sqrt LBar - Real.sqrt s) / Real.sqrt LBar := by
        rw [one_add_nagFreeMomentum hL s]; field_simp; nlinarith [hsqL2, hsqs2]
      have h2 : nagFreeMomentum LBar s * (1 - s / LBar) =
          ((Real.sqrt LBar - Real.sqrt s) / Real.sqrt LBar) ^ 2 := by
        rw [nagFreeMomentum_def]; field_simp
        rw [show (Real.sqrt LBar - Real.sqrt s) ^ 2 * (Real.sqrt LBar + Real.sqrt s) * LBar =
          LBar * (Real.sqrt LBar - Real.sqrt s) *
            ((Real.sqrt LBar - Real.sqrt s) * (Real.sqrt LBar + Real.sqrt s)) by ring,
          hdiff, hsqL2]
      have hnn := div_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt (hsℓ.trans hℓ))) hsqL.le
      rw [hΔ0, Real.sqrt_zero, add_zero, h1, h2, Complex.norm_real, Real.norm_of_nonneg hnn,
        Real.sqrt_sq hnn]
    · have hℓEq : ℓ = LBar := by by_contra hne; exact hnot ⟨hslt, lt_of_le_of_ne hℓ hne⟩
      subst hℓEq; simp [nagDiscriminant, div_self hL.ne']
  · push Not at hΔ
    rw [norm_complex_mk_eq_sqrt]; congr 1; rw [Real.sq_sqrt (by linarith), nagDiscriminant]; ring

theorem nagSpectralRadius_of_lt {LBar s ℓ : ℝ} (hs0 : 0 ≤ s) (hsℓ : s < ℓ) (hℓ : ℓ < LBar) :
    nagSpectralRadius LBar s ℓ = Real.sqrt (nagFreeMomentum LBar s * (1 - ℓ / LBar)) :=
  nagSpectralRadius_of_ge (hs0.trans_lt (hsℓ.trans hℓ)) hs0 hsℓ.le hℓ.le

@[simp] theorem nagSpectralRadius_self_right {LBar s : ℝ} (hL : 0 < LBar) :
    nagSpectralRadius LBar s LBar = 0 := by
  simp [nagSpectralRadius, nagEigPlus, nagEigMinus, nagDiscriminant, hL.ne']

theorem nagSpectralRadius_self {LBar s : ℝ} (hL : 0 < LBar) (hs0 : 0 < s) (hs : s ≤ LBar) :
    nagSpectralRadius LBar s s = accRate (LBar / s) := by
  rw [nagSpectralRadius_of_le hL hs0.le le_rfl hs, accRate_apply]
  have hden := add_pos (Real.sqrt_pos.mpr hL) (Real.sqrt_pos.mpr hs0)
  have hsqL2 : Real.sqrt LBar ^ 2 = LBar := Real.sq_sqrt hL.le
  have hsqs2 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0.le
  rw [sub_self, Real.sqrt_zero, add_zero, Real.sqrt_div hL.le]
  field_simp; nlinarith [Real.sq_sqrt (sub_nonneg.mpr hs), hsqL2, hsqs2]

/-- Spectral characterization of `companionMat LBar s ℓ`. -/
theorem companionMat_eig_properties {LBar s ℓ : ℝ} (hL : 0 < LBar) (hs : s ∈ Ioc 0 LBar)
    (hℓ : ℓ ∈ Ioc 0 LBar) :
    ((nagEigPlus LBar s ℓ).im ≠ 0 ↔ s < ℓ ∧ ℓ < LBar) ∧
      (ℓ < LBar → (nagEigPlus LBar s ℓ = nagEigMinus LBar s ℓ ↔ s = ℓ)) ∧
      (ℓ < s →
        (nagEigPlus LBar s ℓ).im = 0 ∧
          (nagEigMinus LBar s ℓ).im = 0 ∧
          nagEigPlus LBar s ℓ ≠ nagEigMinus LBar s ℓ ∧
          0 ≤ (nagEigMinus LBar s ℓ).re ∧
          (nagEigMinus LBar s ℓ).re < (nagEigPlus LBar s ℓ).re ∧
          (1 - (nagEigPlus LBar s ℓ).re) * (1 - (nagEigMinus LBar s ℓ).re) = ℓ / LBar ∧
          (0 < (nagEigMinus LBar s ℓ).re ↔ s < LBar)) := by
  refine ⟨nagEig_im_ne_zero_iff hL hs.1.le hℓ.2, ?_, ?_⟩
  · intro hℓL; constructor
    · intro hEq
      rw [nagEigPlus, nagEigMinus] at hEq
      split_ifs at hEq with hΔ
      · have hre := congr_arg Complex.re hEq; simp only [Complex.ofReal_re] at hre
        have hΔ0 : nagDiscriminant LBar s ℓ = 0 := by
          have := congr_arg (· ^ 2) (show Real.sqrt (nagDiscriminant LBar s ℓ) = 0 by linarith)
          simpa [Real.sq_sqrt hΔ] using this
        rw [nagDiscriminant_eq hL hs.1.le, div_eq_zero_iff] at hΔ0
        have : 0 < Real.sqrt LBar + Real.sqrt s :=
          add_pos (Real.sqrt_pos.mpr hL) (Real.sqrt_pos.mpr hs.1)
        rcases hΔ0 with hmul | hbad
        · rcases mul_eq_zero.mp hmul with h1 | h2 <;> linarith
        · exact ((by positivity : LBar * (Real.sqrt LBar + Real.sqrt s) ^ 2 ≠ 0) hbad).elim
      · push Not at hΔ; have him := congr_arg Complex.im hEq; dsimp only at him
        have := Real.sqrt_pos.mpr (neg_pos.mpr hΔ); linarith
    · rintro rfl
      have hΔ0 : nagDiscriminant LBar s s = 0 := by rw [nagDiscriminant_eq hL hs.1.le]; simp
      simp [nagEigPlus, nagEigMinus, hΔ0]
  · intro hℓs
    have hℓL : ℓ < LBar := hℓs.trans_le hs.2
    have hΔ_pos : 0 < nagDiscriminant LBar s ℓ := by
      rw [nagDiscriminant_eq hL hs.1.le]
      have : 0 < Real.sqrt LBar + Real.sqrt s :=
        add_pos (Real.sqrt_pos.mpr hL) (Real.sqrt_pos.mpr hs.1)
      exact div_pos (mul_pos (sub_pos.mpr hℓL) (sub_pos.mpr hℓs)) (by positivity)
    have hΔ := hΔ_pos.le
    rw [nagEigPlus, nagEigMinus]
    split_ifs with hΔ'
    · simp only [Complex.ofReal_im, Complex.ofReal_re, ne_eq, Complex.ofReal_inj, true_and]
      have hsq_pos := Real.sqrt_pos.mpr hΔ_pos
      have hnn_re : 0 ≤ (1 + nagFreeMomentum LBar s) / 2 * (1 - ℓ / LBar) -
          Real.sqrt (nagDiscriminant LBar s ℓ) := by
        linarith [sqrt_nagDiscriminant_le_trHalf hL hs.2 hℓL.le]
      have hprod : ((1 + nagFreeMomentum LBar s) / 2 * (1 - ℓ / LBar) +
            Real.sqrt (nagDiscriminant LBar s ℓ)) *
          ((1 + nagFreeMomentum LBar s) / 2 * (1 - ℓ / LBar) -
            Real.sqrt (nagDiscriminant LBar s ℓ)) =
          nagFreeMomentum LBar s * (1 - ℓ / LBar) := by
        calc
          _ = ((1 + nagFreeMomentum LBar s) / 2 * (1 - ℓ / LBar)) ^ 2 -
                Real.sqrt (nagDiscriminant LBar s ℓ) ^ 2 := by ring
          _ = nagFreeMomentum LBar s * (1 - ℓ / LBar) := by
              rw [Real.sq_sqrt hΔ, nagDiscriminant]; ring
      refine ⟨by linarith, hnn_re, by linarith, by linarith, ?_, ?_⟩
      · intro hpos
        rcases hs.2.eq_or_lt with rfl | hslt
        · exfalso
          have hq_nn : 0 ≤ (1 - ℓ / s) / 2 :=
            div_nonneg (sub_nonneg.mpr ((div_le_one hs.1).mpr hℓs.le)) zero_le_two
          have : Real.sqrt (nagDiscriminant s s ℓ) = (1 - ℓ / s) / 2 := by
            rw [nagDiscriminant, nagFreeMomentum_self,
              show (1 + (0 : ℝ)) ^ 2 / 4 * (1 - ℓ / s) ^ 2 - 0 * (1 - ℓ / s) =
                ((1 - ℓ / s) / 2) ^ 2 by ring, Real.sqrt_sq hq_nn]
          rw [nagFreeMomentum_self] at hpos; linarith
        · exact hslt
      · intro hslt
        have hp : 0 < nagFreeMomentum LBar s * (1 - ℓ / LBar) :=
          mul_pos (nagFreeMomentum_pos hs.1.le hslt) (sub_pos.mpr ((div_lt_one hL).mpr hℓL))
        exact lt_of_le_of_ne hnn_re (fun h0 ↦ by rw [← h0, mul_zero] at hprod; linarith)
    · exact (hΔ' hΔ).elim

/-- Strict decrease of `ℓ ↦ nagSpectralRadius LBar s ℓ` on `[0, LBar]`. -/
theorem nagSpectralRadius_strictAntiOn {LBar s : ℝ} (hs : s ∈ Ioc 0 LBar) :
    StrictAntiOn (nagSpectralRadius LBar s) (Icc 0 LBar) := by
  have hL := hs.1.trans_le hs.2
  have hcase_le : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a < b → b ≤ s →
      nagSpectralRadius LBar s b < nagSpectralRadius LBar s a := by
    intro a b ha hab hbs
    rw [nagSpectralRadius_of_le hL (ha.trans hab.le) hbs hs.2,
      nagSpectralRadius_of_le hL ha (hab.le.trans hbs) hs.2]
    have hsqL := Real.sqrt_pos.mpr hL
    have h1 : Real.sqrt (LBar - b) < Real.sqrt (LBar - a) :=
      Real.sqrt_lt_sqrt (by linarith [hs.2]) (by linarith)
    have h2 : Real.sqrt (s - b) < Real.sqrt (s - a) :=
      Real.sqrt_lt_sqrt (by linarith) (by linarith)
    exact (div_lt_div_iff_of_pos_right (add_pos hsqL (Real.sqrt_pos.mpr hs.1))).mpr
      (mul_lt_mul'' ((div_lt_div_iff_of_pos_right hsqL).mpr h1) (add_lt_add h1 h2)
        (by positivity) (by positivity))
  have hcase_ge : ∀ ⦃a b : ℝ⦄, s ≤ a → a < b → b ≤ LBar →
      nagSpectralRadius LBar s b < nagSpectralRadius LBar s a := by
    intro a b hsa hab hbL
    rw [nagSpectralRadius_of_ge hL hs.1.le (hsa.trans hab.le) hbL,
      nagSpectralRadius_of_ge hL hs.1.le hsa (hab.le.trans hbL)]
    have hβ := nagFreeMomentum_pos hs.1.le ((hsa.trans_lt hab).trans_le hbL)
    have hq_lt : 1 - b / LBar < 1 - a / LBar := by
      have := (div_lt_div_iff_of_pos_right hL).mpr hab; linarith
    exact Real.sqrt_lt_sqrt (mul_nonneg hβ.le (sub_nonneg.mpr ((div_le_one hL).mpr hbL)))
      (mul_lt_mul_of_pos_left hq_lt hβ)
  intro a ha b hb hab
  rcases le_or_gt b s with hbs | hsb
  · exact hcase_le ha.1 hab hbs
  · rcases le_or_gt s a with hsa | has
    · exact hcase_ge hsa hab hb.2
    · exact (hcase_ge le_rfl hsb hb.2).trans (hcase_le ha.1 has le_rfl)

theorem nagSpectralRadius_le_of_le {LBar s a b : ℝ} (hs : s ∈ Ioc 0 LBar) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ LBar) :
    nagSpectralRadius LBar s b ≤ nagSpectralRadius LBar s a :=
  (nagSpectralRadius_strictAntiOn hs).antitoneOn ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ hab

theorem monotoneOn_nagSpectralRadius_snd {LBar ℓ : ℝ} (hL : 0 < LBar) (hℓ0 : 0 ≤ ℓ)
    (_hℓL : ℓ ≤ LBar) :
    MonotoneOn (fun s ↦ nagSpectralRadius LBar s ℓ) (Icc ℓ LBar) := by
  intro s₁ hs₁ s₂ hs₂ hs₁₂; dsimp only
  rcases hs₁₂.eq_or_lt with rfl | hlt
  · exact le_rfl
  · rw [nagSpectralRadius_of_le hL hℓ0 hs₁.1 hs₁.2, nagSpectralRadius_of_le hL hℓ0 hs₂.1 hs₂.2]
    have hsqL := Real.sqrt_pos.mpr hL
    rw [mul_div_assoc, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Real.sqrt_nonneg _) hsqL.le)
    rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg hsqL (Real.sqrt_nonneg s₁))
      (add_pos_of_pos_of_nonneg hsqL (Real.sqrt_nonneg s₂))]
    obtain ⟨hs₁0, hs₂0⟩ : 0 ≤ s₁ ∧ 0 ≤ s₂ := ⟨hℓ0.trans hs₁.1, hℓ0.trans hs₂.1⟩
    have hp₁ : Real.sqrt s₂ * Real.sqrt (s₁ - ℓ) ≤ Real.sqrt s₁ * Real.sqrt (s₂ - ℓ) := by
      rw [← Real.sqrt_mul hs₂0, ← Real.sqrt_mul hs₁0]; exact Real.sqrt_le_sqrt (by nlinarith)
    have hp₂ : Real.sqrt (LBar - ℓ) * (Real.sqrt s₂ - Real.sqrt s₁) ≤
        Real.sqrt LBar * (Real.sqrt (s₂ - ℓ) - Real.sqrt (s₁ - ℓ)) := by
      have hsub₁ : 0 ≤ s₁ - ℓ := sub_nonneg.mpr hs₁.1
      have hsub₂ : 0 < s₂ - ℓ := sub_pos.mpr (hs₁.1.trans_lt hlt)
      have hid₁ : (Real.sqrt (s₂ - ℓ) - Real.sqrt (s₁ - ℓ)) *
          (Real.sqrt (s₂ - ℓ) + Real.sqrt (s₁ - ℓ)) = s₂ - s₁ := by
        have := Real.sq_sqrt hsub₂.le; have := Real.sq_sqrt hsub₁; nlinarith
      have hid₂ : (Real.sqrt s₂ - Real.sqrt s₁) * (Real.sqrt s₂ + Real.sqrt s₁) = s₂ - s₁ := by
        have := Real.sq_sqrt hs₂0; have := Real.sq_sqrt hs₁0; nlinarith
      have hsum_pos : 0 < Real.sqrt (s₂ - ℓ) + Real.sqrt (s₁ - ℓ) :=
        add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hsub₂) (Real.sqrt_nonneg _)
      have hsum_le : Real.sqrt (s₂ - ℓ) + Real.sqrt (s₁ - ℓ) ≤ Real.sqrt s₂ + Real.sqrt s₁ :=
        add_le_add (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt (by linarith))
      exact mul_le_mul (Real.sqrt_le_sqrt (by linarith)) (by nlinarith)
        (sub_nonneg.mpr (Real.sqrt_le_sqrt hlt.le)) hsqL.le
    linarith

theorem nagSpectralRadius_le_gdRate_of_mem_Icc {LBar m s ℓ : ℝ} (hm : 0 < m)
    (hs : s ∈ Icc m LBar) (hℓ : ℓ ∈ Icc m LBar) :
    nagSpectralRadius LBar s ℓ ≤ gdRate (LBar / m) := by
  have hmL := hs.1.trans hs.2; have hL := hm.trans_le hmL
  have h3 : nagSpectralRadius LBar LBar m = gdRate (LBar / m) := by
    rw [nagSpectralRadius_of_le hL hm.le hmL le_rfl, gdRate_apply]
    have hsqL := Real.sqrt_pos.mpr hL
    have hsqL2 : Real.sqrt LBar ^ 2 = LBar := Real.sq_sqrt hL.le
    field_simp; nlinarith [Real.sq_sqrt (sub_nonneg.mpr hmL), hsqL2]
  exact ((nagSpectralRadius_le_of_le ⟨hm.trans_le hs.1, hs.2⟩ hm.le hℓ.1 hℓ.2).trans
    (monotoneOn_nagSpectralRadius_snd hL hm.le hmL hs ⟨hmL, le_rfl⟩ hs.2)).trans_eq h3

theorem nagSpectralRadius_le_sqrt_gdRate {LBar m s ℓ : ℝ} (hm : 0 < m) (hs : s ∈ Ioc 0 LBar)
    (hℓ : ℓ ∈ Icc m LBar) :
    nagSpectralRadius LBar s ℓ ≤ Real.sqrt (gdRate (LBar / m)) := by
  have hmL := hℓ.1.trans hℓ.2; have hL := hm.trans_le hmL
  have hgd_eq : gdRate (LBar / m) = 1 - m / LBar := by rw [gdRate_apply]; field_simp
  have hgd_nn : 0 ≤ gdRate (LBar / m) := by
    rw [hgd_eq]; exact sub_nonneg.mpr ((div_le_one hL).mpr hmL)
  have hgd_le1 : gdRate (LBar / m) ≤ 1 := by rw [hgd_eq]; linarith [div_pos hm hL]
  rcases le_or_gt m s with hms | hsm
  · exact (nagSpectralRadius_le_gdRate_of_mem_Icc hm ⟨hms, hs.2⟩ hℓ).trans
      (Real.le_sqrt_of_sq_le (by nlinarith))
  · have h1 := nagSpectralRadius_le_of_le hs hm.le hℓ.1 hℓ.2
    rw [nagSpectralRadius_of_ge hL hs.1.le hsm.le hmL, ← hgd_eq] at h1
    have hβ_lt := (nagFreeMomentum_lt_one LBar hs.1).le
    exact h1.trans (Real.sqrt_le_sqrt (by nlinarith))

/-- Accelerated contraction bound in the underestimate regime `m / \gamma ≤ s ≤ m ≤ LBar`. -/
theorem nagSpectralRadius_le_accRate_mul_of_lt {LBar m γ s : ℝ} (hm : 0 < m) (hγ : 1 < γ)
    (hs_lo : m / γ ≤ s) (hs_hi : s ≤ m) (hmL : m ≤ LBar) :
    nagSpectralRadius LBar s m ≤ accRate (γ * (LBar / m)) := by
  have hγ0 := zero_lt_one.trans hγ; have hL := hm.trans_le hmL
  have hs0 := (div_pos hm hγ0).trans_le hs_lo
  rw [nagSpectralRadius_of_ge hL hs0.le hs_hi hmL]
  set z : ℝ := γ * (LBar / m)
  have hz1 : 1 < z := by dsimp [z]; have := (one_le_div hm).mpr hmL; nlinarith
  have hz0 := zero_lt_one.trans hz1
  have hsqz1 : 1 < Real.sqrt z := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hz1
  have hacc_nn : 0 ≤ accRate z := by
    rw [accRate_apply]; exact div_nonneg (by linarith) (Real.sqrt_nonneg z)
  rw [← Real.sqrt_sq hacc_nn]
  refine Real.sqrt_le_sqrt ?_
  have hβ_le : nagFreeMomentum LBar s ≤ (Real.sqrt z - 1) / (Real.sqrt z + 1) := by
    rw [nagFreeMomentum_def]
    have hsqL := Real.sqrt_pos.mpr hL; have hs_sq := Real.sqrt_le_sqrt hs_lo
    have hmγ := Real.sqrt_pos.mpr (div_pos hm hγ0)
    rw [show Real.sqrt z = Real.sqrt LBar / Real.sqrt (m / γ) by
      rw [show z = LBar / (m / γ) by dsimp [z]; field_simp, Real.sqrt_div hL.le],
      show (Real.sqrt LBar / Real.sqrt (m / γ) - 1) / (Real.sqrt LBar / Real.sqrt (m / γ) + 1) =
        (Real.sqrt LBar - Real.sqrt (m / γ)) / (Real.sqrt LBar + Real.sqrt (m / γ)) by field_simp,
      div_le_div_iff₀ (add_pos hsqL (Real.sqrt_pos.mpr hs0)) (add_pos hsqL hmγ)]
    nlinarith
  have hq_le : 1 - m / LBar ≤ (z - 1) / z := by
    have hmz : 1 / z ≤ m / LBar := by
      rw [show 1 / z = m / (γ * LBar) by dsimp [z]; field_simp]
      exact div_le_div_of_nonneg_left hm.le hL (by nlinarith)
    have hz_eq : (z - 1) / z = 1 - 1 / z := by field_simp
    linarith
  have hmul_le := mul_le_mul hβ_le hq_le (sub_nonneg.mpr ((div_le_one hL).mpr hmL))
    (div_nonneg (by linarith) (by linarith))
  have hrhs_eq : (Real.sqrt z - 1) / (Real.sqrt z + 1) * ((z - 1) / z) = accRate z ^ 2 := by
    rw [accRate_apply]
    have : Real.sqrt z ≠ 0 := (Real.sqrt_pos.mpr hz0).ne'; have : Real.sqrt z + 1 ≠ 0 := by linarith
    field_simp; nlinarith [Real.sq_sqrt hz0.le]
  exact hmul_le.trans_eq hrhs_eq

theorem norm_nagEig_sub_eq {LBar s : ℝ} (hL : 0 < LBar) (hs : 0 ≤ s) (ℓ : ℝ) :
    ‖nagEigPlus LBar s ℓ - nagEigMinus LBar s ℓ‖ =
      (1 + nagFreeMomentum LBar s) / LBar * Real.sqrt |(LBar - ℓ) * (s - ℓ)| := by
  have hnorm : ‖nagEigPlus LBar s ℓ - nagEigMinus LBar s ℓ‖ =
      2 * Real.sqrt |nagDiscriminant LBar s ℓ| := by
    rw [nagEigPlus, nagEigMinus]
    split_ifs with hΔ
    · have hsub : (((1 + nagFreeMomentum LBar s) / 2 * (1 - ℓ / LBar) +
            Real.sqrt (nagDiscriminant LBar s ℓ) : ℝ) : ℂ) -
          (((1 + nagFreeMomentum LBar s) / 2 * (1 - ℓ / LBar) -
            Real.sqrt (nagDiscriminant LBar s ℓ) : ℝ) : ℂ) =
          ((2 * Real.sqrt (nagDiscriminant LBar s ℓ) : ℝ) : ℂ) := by push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_of_nonneg (by positivity), abs_of_nonneg hΔ]
    · push Not at hΔ
      have hsub : (⟨(1 + nagFreeMomentum LBar s) / 2 * (1 - ℓ / LBar),
            Real.sqrt (-nagDiscriminant LBar s ℓ)⟩ : ℂ) -
          ⟨(1 + nagFreeMomentum LBar s) / 2 * (1 - ℓ / LBar),
            -Real.sqrt (-nagDiscriminant LBar s ℓ)⟩ =
          ⟨0, 2 * Real.sqrt (-nagDiscriminant LBar s ℓ)⟩ := by
        apply Complex.ext <;> simp [Complex.sub_im]; ring
      rw [hsub, norm_complex_mk_eq_sqrt, abs_of_neg hΔ]
      have hnn : 0 ≤ 2 * Real.sqrt (-nagDiscriminant LBar s ℓ) := by positivity
      rw [show 0 ^ 2 + (2 * Real.sqrt (-nagDiscriminant LBar s ℓ)) ^ 2 =
        (2 * Real.sqrt (-nagDiscriminant LBar s ℓ)) ^ 2 by ring, Real.sqrt_sq hnn]
  rw [hnorm, nagDiscriminant_eq hL hs, one_add_nagFreeMomentum hL s]
  have hden := add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hL) (Real.sqrt_nonneg s)
  have hsqL2 : Real.sqrt LBar ^ 2 = LBar := Real.sq_sqrt hL.le
  rw [abs_div, abs_of_pos (mul_pos hL (sq_pos_of_pos hden)), Real.sqrt_div (abs_nonneg _),
    Real.sqrt_mul hL.le, Real.sqrt_sq hden.le]
  field_simp; rw [hsqL2]; ring

/-- Sharp eigenvalue separation lower bound. -/
theorem norm_nagEig_sub_ge {L LBar s ℓ δLam : ℝ} (hL : 0 < L) (hLLBar : L ≤ LBar)
    (hs : s ∈ Ioc 0 LBar) (hℓ : ℓ ≤ L) (hδ0 : 0 ≤ δLam) (hsep : δLam * L ≤ |s - ℓ|) :
    Real.sqrt ((LBar - L) / LBar * δLam * (L / LBar)) ≤
      ‖nagEigPlus LBar s ℓ - nagEigMinus LBar s ℓ‖ := by
  have hLBar := hL.trans_le hLLBar
  rw [norm_nagEig_sub_eq hLBar hs.1.le]
  have hβ_nn := nagFreeMomentum_nonneg hs.2
  have habs_ge : (LBar - L) * (δLam * L) ≤ |(LBar - ℓ) * (s - ℓ)| := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_mul (by linarith) hsep (by positivity) (by linarith)
  rw [show Real.sqrt ((LBar - L) / LBar * δLam * (L / LBar)) =
      1 / LBar * Real.sqrt ((LBar - L) * (δLam * L)) by
    rw [show (LBar - L) / LBar * δLam * (L / LBar) =
      (1 / LBar) ^ 2 * ((LBar - L) * (δLam * L)) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]]
  have hdiv_le : 1 / LBar ≤ (1 + nagFreeMomentum LBar s) / LBar :=
    div_le_div_of_nonneg_right (by linarith) hLBar.le
  exact mul_le_mul hdiv_le (Real.sqrt_le_sqrt habs_ge) (Real.sqrt_nonneg _) (by positivity)

/-! ### Sufficiently Accurate `m_t` Estimates -/

/-- Relative-precision momentum parameter `\beta_\delta(z)` (`\eqref{la:id:rhogeps-short}`). -/
def betaDelta (δ z : ℝ) : ℝ :=
  (Real.sqrt z - Real.sqrt (1 + δ)) / (Real.sqrt z + Real.sqrt (1 + δ))

/-- Relative-precision contraction rate `r_\delta(z)` (`\eqref{la:id:rhogeps-short}`). -/
def rDelta (δ z : ℝ) : ℝ :=
  Real.sqrt (z - 1) / Real.sqrt z * (Real.sqrt (z - 1) + Real.sqrt δ) /
    (Real.sqrt z + Real.sqrt (1 + δ))

theorem nagSpectralRadius_mul_eq_rDelta {LBar m δ : ℝ} (hm : 0 < m) (hδ : 0 ≤ δ)
    (hL : (1 + δ) * m ≤ LBar) :
    nagSpectralRadius LBar ((1 + δ) * m) m = rDelta δ (LBar / m) := by
  have hL0 : 0 < LBar := by nlinarith
  have hms : m ≤ (1 + δ) * m := by nlinarith
  rw [nagSpectralRadius_of_le hL0 hm.le hms hL, rDelta]
  have hz1_nn : 0 ≤ LBar / m - 1 := by
    have : 1 ≤ LBar / m := (one_le_div hm).mpr (hms.trans hL); linarith
  rw [show LBar - m = (LBar / m - 1) * m by field_simp,
    show (1 + δ) * m - m = δ * m by ring,
    Real.sqrt_mul hz1_nn, Real.sqrt_mul hδ, Real.sqrt_mul (by positivity : 0 ≤ 1 + δ)]
  conv_lhs => rw [show LBar = LBar / m * m by field_simp, Real.sqrt_mul (div_nonneg hL0.le hm.le)]
  have hden : 0 < Real.sqrt (LBar / m) + Real.sqrt (1 + δ) :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (by linarith))
  have hsqz := Real.sqrt_pos.mpr (div_pos hL0 hm)
  have hsqm := Real.sqrt_pos.mpr hm
  field_simp

/-- Upper bound `\rho(LBar, s, m) ≤ r_\delta(LBar / m)`. -/
theorem nagSpectralRadius_le_rDelta {LBar m δ s : ℝ} (hm : 0 < m) (hδ : 0 ≤ δ) (hms : m ≤ s)
    (hsδ : s ≤ (1 + δ) * m) (hL : (1 + δ) * m ≤ LBar) :
    nagSpectralRadius LBar s m ≤ rDelta δ (LBar / m) := by
  have hmono : nagSpectralRadius LBar s m ≤ nagSpectralRadius LBar ((1 + δ) * m) m :=
    monotoneOn_nagSpectralRadius_snd (by nlinarith) hm.le (hms.trans (hsδ.trans hL))
      ⟨hms, hsδ.trans hL⟩ ⟨by nlinarith, hL⟩ hsδ
  exact hmono.trans_eq (nagSpectralRadius_mul_eq_rDelta hm hδ hL)

theorem accRate_monotoneOn : MonotoneOn accRate (Ici 1) := by
  intro a ha b hb hab
  rw [accRate_apply, accRate_apply,
    div_le_div_iff₀ (Real.sqrt_pos.mpr (zero_lt_one.trans_le ha))
      (Real.sqrt_pos.mpr (zero_lt_one.trans_le hb))]
  linarith [Real.sqrt_le_sqrt hab]

theorem accRate_mem_Ioo {z : ℝ} (hz : 1 < z) : accRate z ∈ Ioo 0 1 := by
  have hsq1 : 1 < Real.sqrt z := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hz
  have hsq0 := zero_lt_one.trans hsq1
  rw [mem_Ioo, accRate_apply, div_lt_one hsq0]
  exact ⟨div_pos (by linarith) hsq0, by linarith⟩

theorem rDelta_le_accRate_of_sqrt_bound {δ κ σ : ℝ} (hδ : 0 ≤ δ) (hκ : 1 + δ ≤ κ)
    (hσ : Real.sqrt (1 + δ) + Real.sqrt δ ≤ Real.sqrt σ) :
    rDelta δ κ ≤ accRate (σ * κ) := by
  set u := Real.sqrt (1 + δ); set v := Real.sqrt δ
  set k := Real.sqrt κ; set w := Real.sqrt (κ - 1); set s := Real.sqrt σ
  obtain ⟨hu1, hv0⟩ : 1 ≤ u ∧ 0 ≤ v := ⟨Real.one_le_sqrt.mpr (by linarith), Real.sqrt_nonneg δ⟩
  obtain ⟨hk1, hw0⟩ : 1 ≤ k ∧ 0 ≤ w :=
    ⟨Real.one_le_sqrt.mpr (by linarith), Real.sqrt_nonneg (κ - 1)⟩
  have hs1 : 1 ≤ s := by linarith
  have hσ0 : 0 ≤ σ := by
    by_contra hneg; push Not at hneg
    have : s = 0 := Real.sqrt_eq_zero_of_nonpos hneg.le; linarith
  have hu_sq : u ^ 2 = 1 + v ^ 2 := by
    dsimp [u, v]; rw [Real.sq_sqrt (by linarith), Real.sq_sqrt hδ]
  have hk_sq : k ^ 2 = 1 + w ^ 2 := by
    dsimp [k, w]; rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
  obtain ⟨hkw, huv⟩ : w ≤ k ∧ v ≤ u := ⟨by nlinarith, by nlinarith⟩
  rw [rDelta, accRate_apply, Real.sqrt_mul hσ0]
  change w / k * (w + v) / (k + u) ≤ (s * k - 1) / (s * k)
  have hk_pos := zero_lt_one.trans_le hk1
  rw [show w / k * (w + v) / (k + u) = w * (w + v) / (k * (k + u)) by field_simp,
    div_le_div_iff₀ (mul_pos hk_pos (by linarith)) (mul_pos (zero_lt_one.trans_le hs1) hk_pos)]
  have hkey : (s * k - 1) * (k + u) - s * (w * (w + v)) =
      (s - (u + v)) * (1 + k * u - w * v) + v * (1 + (k - w) * (u + v)) := by
    nlinarith [hu_sq, hk_sq]
  have hku_wv := mul_le_mul hkw huv hv0 hk_pos.le
  have hpos1 : 0 ≤ (s - (u + v)) * (1 + k * u - w * v) := mul_nonneg (by linarith) (by linarith)
  have hpos2 : 0 ≤ v * (1 + (k - w) * (u + v)) := mul_nonneg hv0 (by nlinarith)
  nlinarith

/-- Accelerated-rate bound `\label{la:cor:rho-leq-racc}` (`\sigma_\delta = 1 + 2\delta +
2\sqrt{\delta(1+\delta)}`). -/
theorem nagSpectralRadius_le_accRate_of_delta {LBar m δ δ' σ s : ℝ} (hm : 0 < m) (hδ'0 : 0 ≤ δ')
    (hδ'δ : δ' ≤ δ) (hσ : 1 + 2 * δ + 2 * Real.sqrt (δ * (1 + δ)) ≤ σ) (hms : m ≤ s)
    (hsδ : s ≤ (1 + δ') * m) (hL : (1 + δ') * m ≤ LBar) :
    nagSpectralRadius LBar s m ≤ accRate (σ * (LBar / m)) := by
  refine (nagSpectralRadius_le_rDelta hm hδ'0 hms hsδ hL).trans
    (rDelta_le_accRate_of_sqrt_bound hδ'0 ((le_div_iff₀ hm).mpr hL) ?_)
  have hδ0 := hδ'0.trans hδ'δ
  have h1 := add_le_add (Real.sqrt_le_sqrt (by linarith : 1 + δ' ≤ 1 + δ)) (Real.sqrt_le_sqrt hδ'δ)
  have hsq : (Real.sqrt (1 + δ) + Real.sqrt δ) ^ 2 = 1 + 2 * δ + 2 * Real.sqrt (δ * (1 + δ)) := by
    have := Real.sq_sqrt (by linarith : 0 ≤ 1 + δ)
    have := Real.sq_sqrt hδ0
    have : Real.sqrt (1 + δ) * Real.sqrt δ = Real.sqrt (δ * (1 + δ)) := by
      rw [← Real.sqrt_mul (by linarith : 0 ≤ 1 + δ), mul_comm]
    nlinarith
  have hsq_nn : 0 ≤ Real.sqrt (1 + δ) + Real.sqrt δ := by positivity
  exact h1.trans (by rw [← Real.sqrt_sq hsq_nn, hsq]; exact Real.sqrt_le_sqrt hσ)

end

end Papers.arxiv_2506_13033
