module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratik Vernekar, "Nonlinear Feedback
   Linearization and LQG/LTR Control: A Comparative Study for a Single-Machine Infinite-Bus
   System", arXiv:2502.10889 (v1), https://arxiv.org/abs/2502.10889v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.LoopTransferRecovery.TransferFunction
public import PaperLib.Optimization.Control.LoopTransferRecovery.TransferRecovery
public import Papers.arxiv_2502_10889.SMIBLinearization

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# LTR Kalman Filter CARE and High-Gain Covariance Asymptotics for the SMIB CDM

Formalization of the parameterized Loop Transfer Recovery (LTR) Kalman filter continuous-time
algebraic Riccati equation (CARE), the dual LQR completion-of-squares proof that
$q^{-2} \Psi(q) \to 0$ and $q^{-2} H(q) V_2 H(q)^{\mathrm{T}} \to B V B^{\mathrm{T}}$ as
$q \to \infty$ from the SMIB observability/minimum-phase structure, and the ideal asymptotic
filter gain identities for the fifth-order SMIB control-design model.

## Main declarations

- **Filter CARE**: `smibFilterProcessCov`, `smibFilterGain`, `smib_existsUnique_ltrFilterCARE`,
  `smibFilterCARE_div_sq`.
- **High-gain asymptotic limit**: `smib_tendsto_filterCARE_div_sq_zero`,
  `smibFilterGain_asymptotic_cov`, `smib_ltrFilterCARE_tendsto`.
- **Ideal filter gain**: `smibIdealFilterGain`, `smibIdealFilterGain_inv_smul_eq`,
  `tendsto_smibIdealFilterGain_div_atTop`, `smibIdealFilterGain_cov_eq_of_mul_transpose`,
  `smibIdealFilterGain_cov_eq_of_isSymm`, `tendsto_smibIdealFilterGain_cov_atTop`.

## Source correspondence

- Pratik Vernekar, *Nonlinear Feedback Linearization and LQG/LTR Control: A Comparative Study
  for a Single-Machine Infinite-Bus System*, `arXiv:2502.10889v1`: Section V, Step 2
  (`\eqref{LTR1}`–`\eqref{LTR5}`).
-/

public section

namespace Papers.arxiv_2502_10889

open Filter Matrix Topology

/-! ### 1. Kalman Filter CARE Definitions and Uniqueness -/

/-- Parameterized LTR process noise covariance $V_1(q) = V_{10} + q^2 B V B^{\mathrm{T}}$. -/
def smibFilterProcessCov (B : Matrix (Fin 5) (Fin 2) ℝ) (V10 : Matrix (Fin 5) (Fin 5) ℝ)
    (V : Matrix (Fin 2) (Fin 2) ℝ) (q : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  V10 + q ^ 2 • (B * V * Bᵀ)

/-- Definitional equation for `smibFilterProcessCov`. -/
theorem smibFilterProcessCov_def (B : Matrix (Fin 5) (Fin 2) ℝ) (V10 : Matrix (Fin 5) (Fin 5) ℝ)
    (V : Matrix (Fin 2) (Fin 2) ℝ) (q : ℝ) :
    smibFilterProcessCov B V10 V q = V10 + q ^ 2 • (B * V * Bᵀ) := by rfl

@[simp, grind =]
theorem smibFilterProcessCov_apply (B : Matrix (Fin 5) (Fin 2) ℝ) (V10 : Matrix (Fin 5) (Fin 5) ℝ)
    (V : Matrix (Fin 2) (Fin 2) ℝ) (q : ℝ) (i j : Fin 5) :
    smibFilterProcessCov B V10 V q i j = (V10 + q ^ 2 • (B * V * Bᵀ)) i j := by rfl

/-- Kalman filter gain $H = \Psi C^{\mathrm{T}} V_2^{-1}$. -/
noncomputable def smibFilterGain (C : Matrix (Fin 2) (Fin 5) ℝ) (V2 : Matrix (Fin 2) (Fin 2) ℝ)
    (Psi : Matrix (Fin 5) (Fin 5) ℝ) : Matrix (Fin 5) (Fin 2) ℝ :=
  Psi * Cᵀ * V2⁻¹

/-- Definitional equation for `smibFilterGain`. -/
theorem smibFilterGain_def (C : Matrix (Fin 2) (Fin 5) ℝ) (V2 : Matrix (Fin 2) (Fin 2) ℝ)
    (Psi : Matrix (Fin 5) (Fin 5) ℝ) : smibFilterGain C V2 Psi = Psi * Cᵀ * V2⁻¹ := by rfl

@[simp, grind =]
theorem smibFilterGain_apply (C : Matrix (Fin 2) (Fin 5) ℝ) (V2 : Matrix (Fin 2) (Fin 2) ℝ)
    (Psi : Matrix (Fin 5) (Fin 5) ℝ) (i : Fin 5) (j : Fin 2) :
    smibFilterGain C V2 Psi i j = (Psi * Cᵀ * V2⁻¹) i j := by rfl

/-- Existence, uniqueness, positive definiteness, and observer Hurwitz stability for the LTR
Kalman filter CARE around any observable operating point `x0`. -/
theorem smib_existsUnique_ltrFilterCARE (c : CDMParams) (x0 : Fin 5 → ℝ)
    {V10 : Matrix (Fin 5) (Fin 5) ℝ} {V V2 : Matrix (Fin 2) (Fin 2) ℝ}
    (hf42 : c.f42 ≠ 0) (hf28 : c.f28 ≠ 0) (hT1 : smibLinearT1 c x0 ≠ 0)
    (hdet : c.f11 * smibLinearT2 c x0 - smibDf1Dx3 c x0 * smibLinearT1 c x0 ≠ 0)
    (hV10 : V10.PosDef) (hV : V.PosSemidef) (hV2 : V2.PosDef) (q : ℝ) :
    (∃! Ψ : Matrix (Fin 5) (Fin 5) ℝ, Ψ.PosDef ∧ smibLinearA c x0 * Ψ + Ψ * (smibLinearA c x0)ᵀ +
      smibFilterProcessCov (smibLinearB c) V10 V q -
      Ψ * (smibLinearC c x0)ᵀ * V2⁻¹ * smibLinearC c x0 * Ψ = 0) ∧
    ∀ Ψ : Matrix (Fin 5) (Fin 5) ℝ, Ψ.PosDef → smibLinearA c x0 * Ψ + Ψ * (smibLinearA c x0)ᵀ +
      smibFilterProcessCov (smibLinearB c) V10 V q -
      Ψ * (smibLinearC c x0)ᵀ * V2⁻¹ * smibLinearC c x0 * Ψ = 0 →
      (smibLinearA c x0 -
        smibFilterGain (smibLinearC c x0) V2 Ψ * smibLinearC c x0).IsHurwitzStable := by
  have hobs := smibLinear_isObservable c x0 hf42 hf28 hT1 hdet
  simpa only [smibFilterProcessCov_def, smibFilterGain_def] using
    Matrix.existsUnique_posDef_ltrFilterCARE
      (smibLinearB c) hV10 hV hV2 hobs.isContinuousDetectable q

/-- Scaling of the SMIB LTR Kalman filter CARE by $q^{-2}$ for $q \neq 0$. -/
theorem smibFilterCARE_div_sq (c : CDMParams) (x0 : Fin 5 → ℝ)
    (V10 : Matrix (Fin 5) (Fin 5) ℝ) (V V2 : Matrix (Fin 2) (Fin 2) ℝ)
    (Ψ : Matrix (Fin 5) (Fin 5) ℝ) {q : ℝ} (hq : q ≠ 0)
    (hCARE : smibLinearA c x0 * Ψ + Ψ * (smibLinearA c x0)ᵀ +
      smibFilterProcessCov (smibLinearB c) V10 V q -
      Ψ * (smibLinearC c x0)ᵀ * V2⁻¹ * smibLinearC c x0 * Ψ = 0) :
    smibLinearA c x0 * ((q ^ 2)⁻¹ • Ψ) + ((q ^ 2)⁻¹ • Ψ) * (smibLinearA c x0)ᵀ +
      (q ^ 2)⁻¹ • V10 + smibLinearB c * V * (smibLinearB c)ᵀ -
      (q⁻¹ • Ψ) * (smibLinearC c x0)ᵀ * V2⁻¹ * smibLinearC c x0 * (q⁻¹ • Ψ) = 0 := by
  rw [smibFilterProcessCov_def, ← add_assoc] at hCARE
  exact Matrix.filterCARE_div_sq (smibLinearA c x0) (smibLinearB c) (smibLinearC c x0)
    V10 V V2 Ψ hq hCARE

/-! ### 2. Dual Steering Helpers and Proof of $q^{-2} \Psi(q) \to 0$ -/

private lemma hasDerivAt_if_le {f g f' g' : ℝ → ℝ} {ε : ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hg : ∀ t, HasDerivAt g (g' t) t)
    (hval : f ε = g ε) (hder : f' ε = g' ε) (t : ℝ) :
    HasDerivAt (fun s ↦ if s ≤ ε then f s else g s) (if t ≤ ε then f' t else g' t) t := by
  rcases lt_trichotomy t ε with hlt | rfl | hgt
  · rw [ite_eq_left hlt.le]
    exact (hf t).congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds hlt) fun s hs ↦ ite_eq_left hs.le)
  · rw [ite_eq_left le_rfl]
    have hL : HasDerivWithinAt (fun s ↦ if s ≤ t then f s else g s) (f' t) (Set.Iic t) t :=
      (hf t).hasDerivWithinAt.congr (fun s hs ↦ ite_eq_left hs) (ite_eq_left le_rfl)
    have hR : HasDerivWithinAt (fun s ↦ if s ≤ t then f s else g s) (f' t) (Set.Ici t) t := by
      rw [hder]
      refine (hg t).hasDerivWithinAt.congr (fun s hs ↦ ?_) ((ite_eq_left le_rfl).trans hval)
      rcases eq_or_lt_of_le hs with rfl | hlt
      · exact (ite_eq_left le_rfl).trans hval
      · exact ite_eq_right hlt.not_ge
    rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
    exact hL.union hR
  · rw [ite_eq_right hgt.not_ge]
    exact (hg t).congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds hgt) fun s hs ↦ ite_eq_right hs.not_ge)

private lemma vec5_0 {α : Type*} (a b c d e : α) : ![a, b, c, d, e] 0 = a := rfl
private lemma vec5_1 {α : Type*} (a b c d e : α) : ![a, b, c, d, e] 1 = b := rfl
private lemma vec5_2 {α : Type*} (a b c d e : α) : ![a, b, c, d, e] 2 = c := rfl
private lemma vec5_3 {α : Type*} (a b c d e : α) : ![a, b, c, d, e] 3 = d := rfl
private lemma vec5_4 {α : Type*} (a b c d e : α) : ![a, b, c, d, e] 4 = e := rfl
private lemma vec2_0 {α : Type*} (a b : α) : ![a, b] 0 = a := rfl
private lemma vec2_1 {α : Type*} (a b : α) : ![a, b] 1 = b := rfl

private noncomputable def stX4 (a0 a1 a2 ε t : ℝ) : ℝ :=
  a0 * (1 - t / ε) ^ 4 + a1 * (1 - t / ε) ^ 5 + a2 * (1 - t / ε) ^ 6

private noncomputable def stDX4 (a0 a1 a2 ε t : ℝ) : ℝ :=
  -ε⁻¹ * (4 * a0 * (1 - t / ε) ^ 3 + 5 * a1 * (1 - t / ε) ^ 4 + 6 * a2 * (1 - t / ε) ^ 5)

private noncomputable def stD2X4 (a0 a1 a2 ε t : ℝ) : ℝ :=
  ε⁻¹ ^ 2 * (12 * a0 * (1 - t / ε) ^ 2 + 20 * a1 * (1 - t / ε) ^ 3 + 30 * a2 * (1 - t / ε) ^ 4)

private noncomputable def stD3X4 (a0 a1 a2 ε t : ℝ) : ℝ :=
  -(ε⁻¹ ^ 3) * (24 * a0 * (1 - t / ε) + 60 * a1 * (1 - t / ε) ^ 2 + 120 * a2 * (1 - t / ε) ^ 3)

private noncomputable def stIntX4 (a0 a1 a2 ε t : ℝ) : ℝ :=
  -ε * (a0 / 5 * ((1 - t / ε) ^ 5 - 1) + a1 / 6 * ((1 - t / ε) ^ 6 - 1) +
    a2 / 7 * ((1 - t / ε) ^ 7 - 1))

private lemma hasDerivAt_sub_div (ε t : ℝ) :
    HasDerivAt (fun s ↦ 1 - s / ε) (-ε⁻¹) t := by
  refine ((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).div_const ε)).congr_deriv ?_
  ring

private lemma hasDerivAt_stX4 (a0 a1 a2 ε t : ℝ) :
    HasDerivAt (stX4 a0 a1 a2 ε) (stDX4 a0 a1 a2 ε t) t := by
  have hs := hasDerivAt_sub_div ε t
  have h4 := ((hs.fun_pow 4).const_mul a0)
  have h5 := ((hs.fun_pow 5).const_mul a1)
  have h6 := ((hs.fun_pow 6).const_mul a2)
  refine ((h4.fun_add h5).fun_add h6).congr_deriv ?_
  simp only [stDX4]; ring

private lemma hasDerivAt_stDX4 (a0 a1 a2 ε t : ℝ) :
    HasDerivAt (stDX4 a0 a1 a2 ε) (stD2X4 a0 a1 a2 ε t) t := by
  have hs := hasDerivAt_sub_div ε t
  have h3 := ((hs.fun_pow 3).const_mul (4 * a0))
  have h4 := ((hs.fun_pow 4).const_mul (5 * a1))
  have h5 := ((hs.fun_pow 5).const_mul (6 * a2))
  refine (((h3.fun_add h4).fun_add h5).const_mul (-ε⁻¹)).congr_deriv ?_
  simp only [stD2X4]; ring

private lemma hasDerivAt_stD2X4 (a0 a1 a2 ε t : ℝ) :
    HasDerivAt (stD2X4 a0 a1 a2 ε) (stD3X4 a0 a1 a2 ε t) t := by
  have hs := hasDerivAt_sub_div ε t
  have h2 := ((hs.fun_pow 2).const_mul (12 * a0))
  have h3 := ((hs.fun_pow 3).const_mul (20 * a1))
  have h4 := ((hs.fun_pow 4).const_mul (30 * a2))
  refine (((h2.fun_add h3).fun_add h4).const_mul (ε⁻¹ ^ 2)).congr_deriv ?_
  simp only [stD3X4]; ring

private lemma continuous_stD3X4 (a0 a1 a2 ε : ℝ) : Continuous (stD3X4 a0 a1 a2 ε) := by
  unfold stD3X4
  have hs : Continuous (fun t : ℝ ↦ 1 - t / ε) := continuous_const.sub (continuous_id.div_const ε)
  exact continuous_const.mul
    (((continuous_const.mul hs).add (continuous_const.mul (hs.pow 2))).add
      (continuous_const.mul (hs.pow 3)))

private lemma hasDerivAt_stIntX4 (a0 a1 a2 ε : ℝ) (hε : ε ≠ 0) (t : ℝ) :
    HasDerivAt (stIntX4 a0 a1 a2 ε) (stX4 a0 a1 a2 ε t) t := by
  have hs := hasDerivAt_sub_div ε t
  have h5 := (((hs.fun_pow 5).sub_const 1).const_mul (a0 / 5))
  have h6 := (((hs.fun_pow 6).sub_const 1).const_mul (a1 / 6))
  have h7 := (((hs.fun_pow 7).sub_const 1).const_mul (a2 / 7))
  refine (((h5.fun_add h6).fun_add h7).const_mul (-ε)).congr_deriv ?_
  simp only [stX4, show (5 - 1 : ℕ) = 4 from rfl, show (6 - 1 : ℕ) = 5 from rfl,
    show (7 - 1 : ℕ) = 6 from rfl]
  have h1 : ε⁻¹ * ε = 1 := inv_mul_cancel₀ hε
  linear_combination (a0 * (1 - t / ε) ^ 4 + a1 * (1 - t / ε) ^ 5 + a2 * (1 - t / ε) ^ 6) * h1

private def qStep (r : ℝ) : ℝ := 1 - 10 * r ^ 3 + 15 * r ^ 4 - 6 * r ^ 5
private def qStepD (r : ℝ) : ℝ := -30 * r ^ 2 + 60 * r ^ 3 - 30 * r ^ 4
private def qStepDD (r : ℝ) : ℝ := -60 * r + 180 * r ^ 2 - 120 * r ^ 3

private lemma hasDerivAt_qStep (r : ℝ) : HasDerivAt qStep (qStepD r) r := by
  have h3 := (hasDerivAt_pow 3 r).const_mul 10
  have h4 := (hasDerivAt_pow 4 r).const_mul 15
  have h5 := (hasDerivAt_pow 5 r).const_mul 6
  refine ((((hasDerivAt_const r (1 : ℝ)).fun_sub h3).fun_add h4).fun_sub h5).congr_deriv ?_
  simp only [qStepD]; ring

private lemma hasDerivAt_qStepD (r : ℝ) : HasDerivAt qStepD (qStepDD r) r := by
  have h2 := (hasDerivAt_pow 2 r).const_mul (-30)
  have h3 := (hasDerivAt_pow 3 r).const_mul 60
  have h4 := (hasDerivAt_pow 4 r).const_mul 30
  refine ((h2.fun_add h3).fun_sub h4).congr_deriv ?_
  simp only [qStepDD]; ring

private lemma continuous_qStepDD : Continuous qStepDD := by
  unfold qStepDD
  exact ((continuous_const.mul continuous_id).add
    (continuous_const.mul (continuous_id.pow 2))).sub
    (continuous_const.mul (continuous_id.pow 3))

private lemma st_quad_V_le (c : CDMParams) (V : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 5 → ℝ) :
    v ⬝ᵥ ((smibLinearB c * V * (smibLinearB c)ᵀ) *ᵥ v) ≤
      (|V 0 0| + |V 0 1| + |V 1 0| + |V 1 1|) * (c.g11 ^ 2 + c.g55 ^ 2) *
        (v 0 ^ 2 + v 4 ^ 2) := by
  set y := (smibLinearB c)ᵀ *ᵥ v
  have hy0 : y 0 = c.g11 * v 0 := by
    change (∑ k : Fin 5, (smibLinearB c)ᵀ 0 k * v k) = c.g11 * v 0
    rw [Fin.sum_univ_five]
    simp only [Matrix.transpose_apply, smibLinearB_apply, cdmInput_def, Matrix.of_apply,
      vec5_0, vec5_1, vec5_2, vec5_3, vec5_4, vec2_0]
    ring
  have hy1 : y 1 = c.g55 * v 4 := by
    change (∑ k : Fin 5, (smibLinearB c)ᵀ 1 k * v k) = c.g55 * v 4
    rw [Fin.sum_univ_five]
    simp only [Matrix.transpose_apply, smibLinearB_apply, cdmInput_def, Matrix.of_apply,
      vec5_0, vec5_1, vec5_2, vec5_3, vec5_4, vec2_1]
    ring
  have hquad : v ⬝ᵥ ((smibLinearB c * V * (smibLinearB c)ᵀ) *ᵥ v) = y ⬝ᵥ (V *ᵥ y) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
  have hy_sum : y ⬝ᵥ (V *ᵥ y) =
      V 0 0 * (y 0 * y 0) + V 0 1 * (y 0 * y 1) +
      V 1 0 * (y 1 * y 0) + V 1 1 * (y 1 * y 1) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  have hy00 : V 0 0 * (y 0 * y 0) ≤ |V 0 0| * (y 0 ^ 2 + y 1 ^ 2) := by
    calc V 0 0 * (y 0 * y 0) ≤ |V 0 0 * (y 0 * y 0)| := le_abs_self _
      _ = |V 0 0| * y 0 ^ 2 := by rw [abs_mul, ← sq, abs_sq]
      _ ≤ |V 0 0| * (y 0 ^ 2 + y 1 ^ 2) := by gcongr; linarith [sq_nonneg (y 1)]
  have hy01 : V 0 1 * (y 0 * y 1) ≤ |V 0 1| * (y 0 ^ 2 + y 1 ^ 2) := by
    calc V 0 1 * (y 0 * y 1) ≤ |V 0 1| * |y 0 * y 1| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ |V 0 1| * (y 0 ^ 2 + y 1 ^ 2) := by
          gcongr; rw [abs_le]; constructor <;>
            nlinarith [sq_nonneg (y 0 + y 1), sq_nonneg (y 0 - y 1)]
  have hy10 : V 1 0 * (y 1 * y 0) ≤ |V 1 0| * (y 0 ^ 2 + y 1 ^ 2) := by
    calc V 1 0 * (y 1 * y 0) ≤ |V 1 0| * |y 1 * y 0| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ |V 1 0| * (y 0 ^ 2 + y 1 ^ 2) := by
          gcongr; rw [abs_le]; constructor <;>
            nlinarith [sq_nonneg (y 0 + y 1), sq_nonneg (y 0 - y 1)]
  have hy11 : V 1 1 * (y 1 * y 1) ≤ |V 1 1| * (y 0 ^ 2 + y 1 ^ 2) := by
    calc V 1 1 * (y 1 * y 1) ≤ |V 1 1 * (y 1 * y 1)| := le_abs_self _
      _ = |V 1 1| * y 1 ^ 2 := by rw [abs_mul, ← sq, abs_sq]
      _ ≤ |V 1 1| * (y 0 ^ 2 + y 1 ^ 2) := by gcongr; linarith [sq_nonneg (y 0)]
  have hy_bd : y 0 ^ 2 + y 1 ^ 2 ≤ (c.g11 ^ 2 + c.g55 ^ 2) * (v 0 ^ 2 + v 4 ^ 2) := by
    rw [hy0, hy1]
    nlinarith [sq_nonneg c.g11, sq_nonneg c.g55, sq_nonneg (v 0), sq_nonneg (v 4)]
  rw [hquad, hy_sum]
  calc V 0 0 * (y 0 * y 0) + V 0 1 * (y 0 * y 1) + V 1 0 * (y 1 * y 0) + V 1 1 * (y 1 * y 1)
      ≤ (|V 0 0| + |V 0 1| + |V 1 0| + |V 1 1|) * (y 0 ^ 2 + y 1 ^ 2) := by linarith
    _ ≤ (|V 0 0| + |V 0 1| + |V 1 0| + |V 1 1|) *
        ((c.g11 ^ 2 + c.g55 ^ 2) * (v 0 ^ 2 + v 4 ^ 2)) := by gcongr
    _ = (|V 0 0| + |V 0 1| + |V 1 0| + |V 1 1|) * (c.g11 ^ 2 + c.g55 ^ 2) *
        (v 0 ^ 2 + v 4 ^ 2) := by ring

private lemma abs_stX4_le {a0 a1 a2 Abd ε t : ℝ} (hε : 0 < ε) (ht0 : 0 ≤ t) (htε : t ≤ ε)
    (ha : |a0| + |a1| + |a2| ≤ Abd) : |stX4 a0 a1 a2 ε t| ≤ Abd := by
  have hσ0 : 0 ≤ 1 - t / ε := sub_nonneg.mpr ((div_le_one hε).mpr htε)
  have hσ1 : 1 - t / ε ≤ 1 := sub_le_self 1 (div_nonneg ht0 hε.le)
  set σ := 1 - t / ε
  have h4 : σ ^ 4 ≤ 1 := pow_le_one₀ hσ0 hσ1
  have h5 : σ ^ 5 ≤ 1 := pow_le_one₀ hσ0 hσ1
  have h6 : σ ^ 6 ≤ 1 := pow_le_one₀ hσ0 hσ1
  change |a0 * σ ^ 4 + a1 * σ ^ 5 + a2 * σ ^ 6| ≤ Abd
  calc |a0 * σ ^ 4 + a1 * σ ^ 5 + a2 * σ ^ 6|
      ≤ |a0 * σ ^ 4 + a1 * σ ^ 5| + |a2 * σ ^ 6| := abs_add_le _ _
    _ ≤ |a0 * σ ^ 4| + |a1 * σ ^ 5| + |a2 * σ ^ 6| := by gcongr; exact abs_add_le _ _
    _ = |a0| * σ ^ 4 + |a1| * σ ^ 5 + |a2| * σ ^ 6 := by
        simp only [abs_mul, abs_pow, abs_of_nonneg hσ0]
    _ ≤ |a0| * 1 + |a1| * 1 + |a2| * 1 := by gcongr
    _ ≤ Abd := by linarith

private lemma abs_qStepD_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : |qStepD r| ≤ 30 := by
  have heq : qStepD r = -30 * (r * (1 - r)) ^ 2 := by simp only [qStepD]; ring
  have hprod_nn : 0 ≤ r * (1 - r) := mul_nonneg hr0 (sub_nonneg.mpr hr1)
  have hprod_le : r * (1 - r) ≤ 1 := by
    calc r * (1 - r) ≤ 1 * 1 := by gcongr; linarith
      _ = 1 := one_mul 1
  have hsq : (r * (1 - r)) ^ 2 ≤ 1 := pow_le_one₀ hprod_nn hprod_le
  rw [heq, abs_mul, abs_neg, show |(30 : ℝ)| = 30 by norm_num, abs_of_nonneg (sq_nonneg _)]
  linarith

private lemma fun_fin5_eq {f g : Fin 5 → ℝ}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) (h4 : f 4 = g 4) :
    f = g := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

private lemma hasDerivAt_fin5 {f0 f1 f2 f3 f4 : ℝ → ℝ} {d0 d1 d2 d3 d4 t : ℝ}
    (h0 : HasDerivAt f0 d0 t) (h1 : HasDerivAt f1 d1 t) (h2 : HasDerivAt f2 d2 t)
    (h3 : HasDerivAt f3 d3 t) (h4 : HasDerivAt f4 d4 t) :
    HasDerivAt (fun s ↦ ![f0 s, f1 s, f2 s, f3 s, f4 s]) ![d0, d1, d2, d3, d4] t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

private lemma smib_transpose_mulVec_add (c : CDMParams) (x0 : Fin 5 → ℝ)
    (v : Fin 5 → ℝ) (u : Fin 2 → ℝ) :
    (smibLinearA c x0)ᵀ *ᵥ v + (smibLinearC c x0)ᵀ *ᵥ u =
      ![c.f11 * v 0 + smibDf2Dx1 c x0 * v 1 + smibLinearT1 c x0 * u 0,
        c.f27 * v 1 + v 2 + c.f51 * v 4 + u 1,
        smibDf1Dx3 c x0 * v 0 + smibDf2Dx3 c x0 * v 1 + smibLinearT2 c x0 * u 0,
        c.f28 * v 1 + c.f41 * v 3,
        c.f42 * v 3 + c.f52 * v 4] := by
  refine fun_fin5_eq ?_ ?_ ?_ ?_ ?_
  · change (∑ k : Fin 5, (smibLinearA c x0)ᵀ 0 k * v k) +
        (∑ k : Fin 2, (smibLinearC c x0)ᵀ 0 k * u k) = _
    rw [Fin.sum_univ_five, Fin.sum_univ_two]
    simp only [Matrix.transpose_apply, smibLinearA_apply, smibLinearC_apply,
      vec5_0, vec5_1, vec5_2, vec5_3, vec5_4, vec2_0, vec2_1]
    ring
  · change (∑ k : Fin 5, (smibLinearA c x0)ᵀ 1 k * v k) +
        (∑ k : Fin 2, (smibLinearC c x0)ᵀ 1 k * u k) = _
    rw [Fin.sum_univ_five, Fin.sum_univ_two]
    simp only [Matrix.transpose_apply, smibLinearA_apply, smibLinearC_apply,
      vec5_0, vec5_1, vec5_2, vec5_3, vec5_4, vec2_0, vec2_1]
    ring
  · change (∑ k : Fin 5, (smibLinearA c x0)ᵀ 2 k * v k) +
        (∑ k : Fin 2, (smibLinearC c x0)ᵀ 2 k * u k) = _
    rw [Fin.sum_univ_five, Fin.sum_univ_two]
    simp only [Matrix.transpose_apply, smibLinearA_apply, smibLinearC_apply,
      vec5_0, vec5_1, vec5_2, vec5_3, vec5_4, vec2_0, vec2_1]
    ring
  · change (∑ k : Fin 5, (smibLinearA c x0)ᵀ 3 k * v k) +
        (∑ k : Fin 2, (smibLinearC c x0)ᵀ 3 k * u k) = _
    rw [Fin.sum_univ_five, Fin.sum_univ_two]
    simp only [Matrix.transpose_apply, smibLinearA_apply, smibLinearC_apply,
      vec5_0, vec5_1, vec5_2, vec5_3, vec5_4, vec2_0, vec2_1]
    ring
  · change (∑ k : Fin 5, (smibLinearA c x0)ᵀ 4 k * v k) +
        (∑ k : Fin 2, (smibLinearC c x0)ᵀ 4 k * u k) = _
    rw [Fin.sum_univ_five, Fin.sum_univ_two]
    simp only [Matrix.transpose_apply, smibLinearA_apply, smibLinearC_apply,
      vec5_0, vec5_1, vec5_2, vec5_3, vec5_4, vec2_0, vec2_1]
    ring

private lemma st_left_int_le {f : ℝ → ℝ} {ε C : ℝ} (hε : 0 ≤ ε)
    (hf_int : IntervalIntegrable f MeasureTheory.volume 0 ε)
    (hf_bd : ∀ t ∈ Set.Icc (0 : ℝ) ε, f t ≤ C) :
    (∫ t in (0 : ℝ)..ε, f t) ≤ ε * C := by
  calc (∫ t in (0 : ℝ)..ε, f t) ≤ ∫ _ in (0 : ℝ)..ε, C :=
        intervalIntegral.integral_mono_on hε hf_int intervalIntegrable_const hf_bd
    _ = ε * C := by simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

private lemma st_right_int_le {f : ℝ → ℝ} {ε T N D : ℝ} (hT : 0 < T) (hD : D ≠ 0)
    (hf_int : IntervalIntegrable f MeasureTheory.volume ε (ε + T))
    (hf_bd : ∀ t ∈ Set.Icc ε (ε + T), f t ≤ (N / (D * T)) ^ 2) :
    (∫ t in ε..(ε + T), f t) ≤ (N / D) ^ 2 / T := by
  calc (∫ t in ε..(ε + T), f t) ≤ ∫ _ in ε..(ε + T), (N / (D * T)) ^ 2 :=
        intervalIntegral.integral_mono_on (by linarith) hf_int intervalIntegrable_const hf_bd
    _ = T * (N / (D * T)) ^ 2 := by
        simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
    _ = (N / D) ^ 2 / T := by field_simp [hT.ne', hD]

private lemma st_x0R_abs_le {wε κ T qval Wbd : ℝ} (hT : 0 < T) (hw : |wε| ≤ Wbd)
    (hq : |qval| ≤ 30) :
    |(wε / (κ * T)) * qval| ≤ 30 * Wbd / (|κ| * T) := by
  have hWbd : 0 ≤ Wbd := (abs_nonneg _).trans hw
  calc |(wε / (κ * T)) * qval|
      = |wε| / (|κ| * T) * |qval| := by rw [abs_mul, abs_div, abs_mul, abs_of_pos hT]
    _ ≤ Wbd / (|κ| * T) * 30 := by gcongr
    _ = 30 * Wbd / (|κ| * T) := by ring

private lemma st_wε_abs_le {w₀ κ v₀₀ μ₁ f42 f28 f41 f52 ε d₁ u₀ a₀ a₁ a₂ Abd : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (ha : |a₀| + |a₁| + |a₂| ≤ Abd) :
    |w₀ + κ * (ε / 3 * v₀₀) + (μ₁ / (f42 * f28)) *
        (-d₁ + (f41 + f52) * u₀ + f41 * f52 * ε * (a₀ / 5 + a₁ / 6 + a₂ / 7))| ≤
      |w₀| + |κ| * |v₀₀| / 3 + |μ₁ / (f42 * f28)| *
        (|d₁| + |f41 + f52| * |u₀| + |f41 * f52| * Abd) := by
  have hAbd_nn : 0 ≤ Abd := le_trans (by positivity) ha
  have hsum7 : |a₀ / 5 + a₁ / 6 + a₂ / 7| ≤ Abd := by
    calc |a₀ / 5 + a₁ / 6 + a₂ / 7|
        ≤ |a₀ / 5 + a₁ / 6| + |a₂ / 7| := abs_add_le _ _
      _ ≤ (|a₀ / 5| + |a₁ / 6|) + |a₂ / 7| := by gcongr; exact abs_add_le _ _
      _ = |a₀| / 5 + |a₁| / 6 + |a₂| / 7 := by simp only [abs_div]; norm_num
      _ ≤ |a₀| + |a₁| + |a₂| := by linarith [abs_nonneg a₀, abs_nonneg a₁, abs_nonneg a₂]
      _ ≤ Abd := ha
  have hε_ab : |f41 * f52 * ε * (a₀ / 5 + a₁ / 6 + a₂ / 7)| ≤ |f41 * f52| * Abd := by
    rw [abs_mul, abs_mul, abs_of_pos hε]
    calc |f41 * f52| * ε * |a₀ / 5 + a₁ / 6 + a₂ / 7|
        ≤ |f41 * f52| * 1 * Abd := by gcongr
      _ = |f41 * f52| * Abd := by ring
  have hcore : |-d₁ + (f41 + f52) * u₀ + f41 * f52 * ε * (a₀ / 5 + a₁ / 6 + a₂ / 7)| ≤
      |d₁| + |f41 + f52| * |u₀| + |f41 * f52| * Abd := by
    calc |-d₁ + (f41 + f52) * u₀ + f41 * f52 * ε * (a₀ / 5 + a₁ / 6 + a₂ / 7)|
        ≤ |-d₁ + (f41 + f52) * u₀| +
            |f41 * f52 * ε * (a₀ / 5 + a₁ / 6 + a₂ / 7)| := abs_add_le _ _
      _ ≤ (|-d₁| + |(f41 + f52) * u₀|) + |f41 * f52| * Abd := by
          gcongr; exact abs_add_le _ _
      _ = |d₁| + |f41 + f52| * |u₀| + |f41 * f52| * Abd := by simp only [abs_mul, abs_neg]
  have hterm1 : |κ * (ε / 3 * v₀₀)| ≤ |κ| * |v₀₀| / 3 := by
    rw [abs_mul, abs_mul, abs_div, abs_of_pos hε, show |(3 : ℝ)| = 3 by norm_num]
    calc |κ| * (ε / 3 * |v₀₀|) ≤ |κ| * (1 / 3 * |v₀₀|) := by gcongr
      _ = |κ| * |v₀₀| / 3 := by ring
  calc |w₀ + κ * (ε / 3 * v₀₀) + (μ₁ / (f42 * f28)) *
        (-d₁ + (f41 + f52) * u₀ + f41 * f52 * ε * (a₀ / 5 + a₁ / 6 + a₂ / 7))|
      ≤ |w₀ + κ * (ε / 3 * v₀₀)| + |(μ₁ / (f42 * f28)) *
        (-d₁ + (f41 + f52) * u₀ + f41 * f52 * ε * (a₀ / 5 + a₁ / 6 + a₂ / 7))| := abs_add_le _ _
    _ ≤ (|w₀| + |κ * (ε / 3 * v₀₀)|) + |μ₁ / (f42 * f28)| *
        |-d₁ + (f41 + f52) * u₀ + f41 * f52 * ε * (a₀ / 5 + a₁ / 6 + a₂ / 7)| := by
        rw [abs_mul]; gcongr; exact abs_add_le _ _
    _ ≤ |w₀| + |κ| * |v₀₀| / 3 + |μ₁ / (f42 * f28)| *
        (|d₁| + |f41 + f52| * |u₀| + |f41 * f52| * Abd) := by gcongr

private lemma smib_dual_steering_trajectory (c : CDMParams) (x0 v₀ : Fin 5 → ℝ)
    (hf42 : c.f42 ≠ 0) (hf28 : c.f28 ≠ 0) (hT1 : smibLinearT1 c x0 ≠ 0)
    (hdet : c.f11 * smibLinearT2 c x0 - smibDf1Dx3 c x0 * smibLinearT1 c x0 ≠ 0) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {ε T : ℝ}, 0 < ε → ε ≤ 1 → 1 ≤ T →
        ∃ (ξ : ℝ → Fin 5 → ℝ) (η : ℝ → Fin 2 → ℝ),
          ξ 0 = v₀ ∧ ξ (ε + T) = 0 ∧ Continuous ξ ∧ Continuous η ∧
          (∀ t : ℝ, HasDerivAt ξ ((smibLinearA c x0)ᵀ *ᵥ ξ t + (smibLinearC c x0)ᵀ *ᵥ η t) t) ∧
          (∀ V : Matrix (Fin 2) (Fin 2) ℝ,
            (∫ t in (0 : ℝ)..(ε + T), ξ t ⬝ᵥ ((smibLinearB c * V * (smibLinearB c)ᵀ) *ᵥ ξ t)) ≤
              (|V 0 0| + |V 0 1| + |V 1 0| + |V 1 1|) * (c.g11 ^ 2 + c.g55 ^ 2) *
                (ε * C₁ + C₂ / T)) := by
  set a02 := smibDf1Dx3 c x0
  set a10 := smibDf2Dx1 c x0
  set a12 := smibDf2Dx3 c x0
  set T1 := smibLinearT1 c x0
  set T2 := smibLinearT2 c x0
  let κ := a02 - c.f11 * (T2 / T1)
  let μ₁ := a12 - a10 * (T2 / T1)
  have hκ : κ ≠ 0 := by
    have hκ_eq : κ = -(c.f11 * T2 - a02 * T1) / T1 := by
      dsimp only [κ]; field_simp [hT1]; ring
    rw [hκ_eq]
    exact div_ne_zero (neg_ne_zero.mpr hdet) hT1
  let w₀ := v₀ 2 - (T2 / T1) * v₀ 0
  let u₀ := v₀ 4
  let d₁ := c.f42 * v₀ 3 + c.f52 * v₀ 4
  let d₂ := c.f42 * (c.f28 * v₀ 1 + c.f41 * v₀ 3) + c.f52 * d₁
  let Abd := (15 * |u₀| + 5 * |d₁| + |d₂| / 2) + (24 * |u₀| + 9 * |d₁| + |d₂|) +
    (10 * |u₀| + 4 * |d₁| + |d₂| / 2)
  let Wbd := |w₀| + |κ| * |v₀ 0| / 3 + |μ₁ / (c.f42 * c.f28)| *
    (|d₁| + |c.f41 + c.f52| * |u₀| + |c.f41 * c.f52| * Abd)
  refine ⟨v₀ 0 ^ 2 + Abd ^ 2, (30 * Wbd / |κ|) ^ 2, by positivity, by positivity, ?_⟩
  intro ε T hε hε1 hT
  have hT_pos : 0 < T := by linarith
  let p₁ := -ε * d₁
  let p₂ := ε ^ 2 * d₂
  let a₀ := 15 * u₀ - 5 * p₁ + p₂ / 2
  let a₁ := -24 * u₀ + 9 * p₁ - p₂
  let a₂ := 10 * u₀ - 4 * p₁ + p₂ / 2
  have hp1 : |p₁| ≤ |d₁| := by
    rw [show p₁ = -ε * d₁ from rfl, abs_mul, abs_neg, abs_of_pos hε]
    exact mul_le_of_le_one_left (abs_nonneg d₁) hε1
  have hp2 : |p₂| ≤ |d₂| := by
    rw [show p₂ = ε ^ 2 * d₂ from rfl, abs_mul, abs_pow, abs_of_pos hε]
    exact mul_le_of_le_one_left (abs_nonneg d₂) (pow_le_one₀ hε.le hε1)
  have ha0_le : |a₀| ≤ 15 * |u₀| + 5 * |d₁| + |d₂| / 2 := by
    calc |a₀| = |15 * u₀ + (-5 * p₁ + p₂ / 2)| := by simp only [a₀]; ring_nf
      _ ≤ |15 * u₀| + (|-5 * p₁| + |p₂ / 2|) :=
          (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
      _ = 15 * |u₀| + 5 * |p₁| + |p₂| / 2 := by simp [abs_mul, abs_div, abs_neg]; ring
      _ ≤ 15 * |u₀| + 5 * |d₁| + |d₂| / 2 := by linarith
  have ha1_le : |a₁| ≤ 24 * |u₀| + 9 * |d₁| + |d₂| := by
    calc |a₁| = |-24 * u₀ + (9 * p₁ - p₂)| := by simp only [a₁]; ring_nf
      _ ≤ |-24 * u₀| + (|9 * p₁| + |p₂|) :=
          (abs_add_le _ _).trans (by gcongr; simpa using abs_sub_le (9 * p₁) (0 : ℝ) p₂)
      _ = 24 * |u₀| + 9 * |p₁| + |p₂| := by simp [abs_mul, abs_neg]; ring
      _ ≤ 24 * |u₀| + 9 * |d₁| + |d₂| := by linarith
  have ha2_le : |a₂| ≤ 10 * |u₀| + 4 * |d₁| + |d₂| / 2 := by
    calc |a₂| = |10 * u₀ + (-4 * p₁ + p₂ / 2)| := by simp only [a₂]; ring_nf
      _ ≤ |10 * u₀| + (|-4 * p₁| + |p₂ / 2|) :=
          (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
      _ = 10 * |u₀| + 4 * |p₁| + |p₂| / 2 := by simp [abs_mul, abs_div, abs_neg]; ring
      _ ≤ 10 * |u₀| + 4 * |d₁| + |d₂| / 2 := by linarith
  have ha_sum : |a₀| + |a₁| + |a₂| ≤ Abd := by dsimp only [Abd]; linarith
  let x4L : ℝ → ℝ := stX4 a₀ a₁ a₂ ε
  let dx4L : ℝ → ℝ := stDX4 a₀ a₁ a₂ ε
  let d2x4L : ℝ → ℝ := stD2X4 a₀ a₁ a₂ ε
  let d3x4L : ℝ → ℝ := stD3X4 a₀ a₁ a₂ ε
  let x3L : ℝ → ℝ := fun t ↦ (dx4L t - c.f52 * x4L t) / c.f42
  let dx3L : ℝ → ℝ := fun t ↦ (d2x4L t - c.f52 * dx4L t) / c.f42
  let x1L : ℝ → ℝ := fun t ↦ (dx3L t - c.f41 * x3L t) / c.f28
  let dx1L : ℝ → ℝ := fun t ↦
    (d3x4L t - (c.f41 + c.f52) * d2x4L t + c.f41 * c.f52 * dx4L t) / (c.f42 * c.f28)
  let x0L : ℝ → ℝ := fun t ↦ v₀ 0 * (1 - t / ε) ^ 2
  let dx0L : ℝ → ℝ := fun t ↦ -2 * ε⁻¹ * v₀ 0 * (1 - t / ε)
  let wL : ℝ → ℝ := fun t ↦
    w₀ + κ * (ε / 3 * v₀ 0 * (1 - (1 - t / ε) ^ 3)) +
      (μ₁ / (c.f42 * c.f28)) *
        ((dx4L t - d₁) - (c.f41 + c.f52) * (x4L t - u₀) +
          c.f41 * c.f52 * stIntX4 a₀ a₁ a₂ ε t)
  let wε := wL ε
  let wR : ℝ → ℝ := fun t ↦ wε * qStep ((t - ε) / T)
  let x0R : ℝ → ℝ := fun t ↦ (wε / (κ * T)) * qStepD ((t - ε) / T)
  let dx0R : ℝ → ℝ := fun t ↦ (wε / (κ * T ^ 2)) * qStepDD ((t - ε) / T)
  let ξ0 : ℝ → ℝ := fun t ↦ if t ≤ ε then x0L t else x0R t
  let ξ1 : ℝ → ℝ := fun t ↦ if t ≤ ε then x1L t else 0
  let ξ3 : ℝ → ℝ := fun t ↦ if t ≤ ε then x3L t else 0
  let ξ4 : ℝ → ℝ := fun t ↦ if t ≤ ε then x4L t else 0
  let w : ℝ → ℝ := fun t ↦ if t ≤ ε then wL t else wR t
  let ξ2 : ℝ → ℝ := fun t ↦ w t + (T2 / T1) * ξ0 t
  let ξ : ℝ → Fin 5 → ℝ := fun t ↦ ![ξ0 t, ξ1 t, ξ2 t, ξ3 t, ξ4 t]
  let dξ0 : ℝ → ℝ := fun t ↦ if t ≤ ε then dx0L t else dx0R t
  let dξ1 : ℝ → ℝ := fun t ↦ if t ≤ ε then dx1L t else 0
  let η0 : ℝ → ℝ := fun t ↦ (dξ0 t - c.f11 * ξ0 t - a10 * ξ1 t) / T1
  let η1 : ℝ → ℝ := fun t ↦ dξ1 t - c.f27 * ξ1 t - ξ2 t - c.f51 * ξ4 t
  let η : ℝ → Fin 2 → ℝ := fun t ↦ ![η0 t, η1 t]
  have hσ_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ 1 - s / ε) (-ε⁻¹) t := hasDerivAt_sub_div ε
  have hρ_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ (s - ε) / T) T⁻¹ t := fun t ↦ by
    simpa [one_div] using ((hasDerivAt_id t).sub_const ε).div_const T
  have hx4L_deriv : ∀ t : ℝ, HasDerivAt x4L (dx4L t) t := hasDerivAt_stX4 a₀ a₁ a₂ ε
  have hdx4L_deriv : ∀ t : ℝ, HasDerivAt dx4L (d2x4L t) t := hasDerivAt_stDX4 a₀ a₁ a₂ ε
  have hd2x4L_deriv : ∀ t : ℝ, HasDerivAt d2x4L (d3x4L t) t := hasDerivAt_stD2X4 a₀ a₁ a₂ ε
  have hx3L_deriv : ∀ t : ℝ, HasDerivAt x3L (dx3L t) t := fun t ↦
    ((hdx4L_deriv t).fun_sub ((hx4L_deriv t).const_mul c.f52)).div_const c.f42
  have hx1L_eq : ∀ t : ℝ,
      x1L t = (d2x4L t - (c.f41 + c.f52) * dx4L t + c.f41 * c.f52 * x4L t) / (c.f42 * c.f28) :=
    fun t ↦ by simp only [x1L, dx3L, x3L]; field_simp [hf42, hf28]; ring
  have hx1L_deriv : ∀ t : ℝ, HasDerivAt x1L (dx1L t) t := fun t ↦ by
    have hfun : x1L = fun s ↦
        (d2x4L s - (c.f41 + c.f52) * dx4L s + c.f41 * c.f52 * x4L s) / (c.f42 * c.f28) :=
      funext hx1L_eq
    rw [hfun]
    exact (((hd2x4L_deriv t).fun_sub ((hdx4L_deriv t).const_mul (c.f41 + c.f52))).fun_add
      ((hx4L_deriv t).const_mul (c.f41 * c.f52))).div_const (c.f42 * c.f28)
  have hx0L_deriv : ∀ t : ℝ, HasDerivAt x0L (dx0L t) t := fun t ↦ by
    refine (((hσ_deriv t).fun_pow 2).const_mul (v₀ 0)).congr_deriv ?_; simp only [dx0L]; ring
  have hwL_deriv : ∀ t : ℝ, HasDerivAt wL (κ * x0L t + μ₁ * x1L t) t := fun t ↦ by
    have hA : HasDerivAt (fun s ↦ w₀ + κ * (ε / 3 * v₀ 0 * (1 - (1 - s / ε) ^ 3)))
        (κ * x0L t) t := by
      have h3 := ((hasDerivAt_const t (1 : ℝ)).fun_sub ((hσ_deriv t).fun_pow 3)).const_mul
        (κ * (ε / 3 * v₀ 0))
      have hsum := ((hasDerivAt_const t w₀).fun_add h3)
      have hfun : (fun s ↦ w₀ + κ * (ε / 3 * v₀ 0) * (1 - (1 - s / ε) ^ 3)) =
          fun s ↦ w₀ + κ * (ε / 3 * v₀ 0 * (1 - (1 - s / ε) ^ 3)) := by
        funext s; ring
      rw [hfun] at hsum
      refine hsum.congr_deriv ?_
      dsimp only [x0L]
      rw [show (3 - 1 : ℕ) = 2 from rfl]
      have h1 : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
      linear_combination (κ * v₀ 0 * (1 - t / ε) ^ 2) * h1
    have hJ : HasDerivAt (stIntX4 a₀ a₁ a₂ ε) (x4L t) t :=
      hasDerivAt_stIntX4 a₀ a₁ a₂ ε hε.ne' t
    have hB : HasDerivAt (fun s ↦
        (μ₁ / (c.f42 * c.f28)) *
          ((dx4L s - d₁) - (c.f41 + c.f52) * (x4L s - u₀) +
            c.f41 * c.f52 * stIntX4 a₀ a₁ a₂ ε s)) (μ₁ * x1L t) t := by
      have hcore := (((hdx4L_deriv t).sub_const d₁).fun_sub
        (((hx4L_deriv t).sub_const u₀).const_mul (c.f41 + c.f52))).fun_add
          (hJ.const_mul (c.f41 * c.f52))
      refine (hcore.const_mul (μ₁ / (c.f42 * c.f28))).congr_deriv ?_
      rw [hx1L_eq]; field_simp [hf42, hf28]
    exact hA.fun_add hB
  have hwR_deriv : ∀ t : ℝ, HasDerivAt wR (κ * x0R t) t := fun t ↦ by
    refine (((hasDerivAt_qStep ((t - ε) / T)).comp t (hρ_deriv t)).const_mul wε).congr_deriv ?_
    simp only [x0R]; field_simp [hκ, hT_pos.ne']
  have hx0R_deriv : ∀ t : ℝ, HasDerivAt x0R (dx0R t) t := fun t ↦ by
    refine (((hasDerivAt_qStepD ((t - ε) / T)).comp t (hρ_deriv t)).const_mul
      (wε / (κ * T))).congr_deriv ?_
    simp only [dx0R]; field_simp [hκ, hT_pos.ne']
  have hσε : 1 - ε / ε = 0 := by simp [div_self hε.ne']
  have hx4L0 : x4L 0 = v₀ 4 := by
    simp only [x4L, stX4, zero_div, sub_zero, one_pow, mul_one, a₀, a₁, a₂, u₀]; ring
  have hdx4L0 : dx4L 0 = d₁ := by
    simp only [dx4L, stDX4, zero_div, sub_zero, one_pow, mul_one, a₀, a₁, a₂, p₁]
    field_simp [hε.ne']; ring
  have hd2x4L0 : d2x4L 0 = d₂ := by
    simp only [d2x4L, stD2X4, zero_div, sub_zero, one_pow, mul_one, a₀, a₁, a₂, p₂]
    field_simp [hε.ne']; ring
  have hx3L0 : x3L 0 = v₀ 3 := by
    simp only [x3L, hdx4L0, hx4L0, d₁]; field_simp [hf42]; ring
  have hx1L0 : x1L 0 = v₀ 1 := by
    rw [hx1L_eq, hd2x4L0, hdx4L0, hx4L0]
    simp only [d₂, d₁]; field_simp [hf42, hf28]; ring
  have hx0L0 : x0L 0 = v₀ 0 := by simp only [x0L, zero_div, sub_zero, one_pow, mul_one]
  have hwL0 : wL 0 = w₀ := by
    simp only [wL, stIntX4, zero_div, sub_zero, one_pow, sub_self, hdx4L0, hx4L0]; ring
  have hx4Lε : x4L ε = 0 := by simp [x4L, stX4, hσε]
  have hdx4Lε : dx4L ε = 0 := by simp [dx4L, stDX4, hσε]
  have hd2x4Lε : d2x4L ε = 0 := by simp [d2x4L, stD2X4, hσε]
  have hd3x4Lε : d3x4L ε = 0 := by simp [d3x4L, stD3X4, hσε]
  have hx3Lε : x3L ε = 0 := by simp [x3L, hx4Lε, hdx4Lε]
  have hdx3Lε : dx3L ε = 0 := by simp [dx3L, hd2x4Lε, hdx4Lε]
  have hx1Lε : x1L ε = 0 := by simp [x1L, hx3Lε, hdx3Lε]
  have hdx1Lε : dx1L ε = 0 := by simp [dx1L, hd3x4Lε, hd2x4Lε, hdx4Lε]
  have hx0Lε : x0L ε = 0 := by simp [x0L, hσε]
  have hdx0Lε : dx0L ε = 0 := by simp [dx0L, hσε]
  have hx0Rε : x0R ε = 0 := by simp [x0R, qStepD]
  have hdx0Rε : dx0R ε = 0 := by simp [dx0R, qStepDD]
  have hwRε : wR ε = wε := by simp [wR, qStep]
  have hξ0_deriv : ∀ t, HasDerivAt ξ0 (dξ0 t) t :=
    hasDerivAt_if_le hx0L_deriv hx0R_deriv (hx0Lε.trans hx0Rε.symm) (hdx0Lε.trans hdx0Rε.symm)
  have hξ1_deriv : ∀ t, HasDerivAt ξ1 (dξ1 t) t :=
    hasDerivAt_if_le hx1L_deriv (fun t ↦ hasDerivAt_const t (0 : ℝ)) hx1Lε hdx1Lε
  have hξ3_deriv : ∀ t, HasDerivAt ξ3 (if t ≤ ε then dx3L t else 0) t :=
    hasDerivAt_if_le hx3L_deriv (fun t ↦ hasDerivAt_const t (0 : ℝ)) hx3Lε hdx3Lε
  have hξ4_deriv : ∀ t, HasDerivAt ξ4 (if t ≤ ε then dx4L t else 0) t :=
    hasDerivAt_if_le hx4L_deriv (fun t ↦ hasDerivAt_const t (0 : ℝ)) hx4Lε hdx4Lε
  have hw_deriv : ∀ t, HasDerivAt w (κ * ξ0 t + μ₁ * ξ1 t) t := fun t ↦ by
    have hd := hasDerivAt_if_le hwL_deriv hwR_deriv hwRε.symm
      (by simp [hx0Lε, hx1Lε, hx0Rε]) t
    refine hd.congr_deriv ?_
    by_cases ht : t ≤ ε <;> simp [ht, ξ0, ξ1]
  have hξ2_deriv : ∀ t, HasDerivAt ξ2 (κ * ξ0 t + μ₁ * ξ1 t + (T2 / T1) * dξ0 t) t :=
    fun t ↦ (hw_deriv t).fun_add ((hξ0_deriv t).const_mul (T2 / T1))
  have hξ_0 : ξ 0 = v₀ := by
    have h0ε : (0 : ℝ) ≤ ε := hε.le
    refine fun_fin5_eq ?_ ?_ ?_ ?_ ?_
    · simp [ξ, ξ0, h0ε, hx0L0]
    · simp [ξ, ξ1, h0ε, hx1L0]
    · simp [ξ, ξ2, w, ξ0, h0ε, hwL0, hx0L0, w₀]
    · simp [ξ, ξ3, h0ε, hx3L0]
    · simp [ξ, ξ4, h0ε, hx4L0]
  have hξ_T : ξ (ε + T) = 0 := by
    have hnot : ¬ (ε + T ≤ ε) := by linarith
    refine fun_fin5_eq ?_ ?_ ?_ ?_ ?_
    · simp [ξ, ξ0, hnot, x0R, qStepD, div_self hT_pos.ne']; norm_num
    · simp [ξ, ξ1, hnot]
    · simp [ξ, ξ2, w, ξ0, hnot, wR, x0R, qStep, qStepD, div_self hT_pos.ne']; norm_num
    · simp [ξ, ξ3, hnot]
    · simp [ξ, ξ4, hnot]
  have hξ_deriv : ∀ t : ℝ,
      HasDerivAt ξ ((smibLinearA c x0)ᵀ *ᵥ ξ t + (smibLinearC c x0)ᵀ *ᵥ η t) t := fun t ↦ by
    rw [smib_transpose_mulVec_add]
    refine hasDerivAt_fin5 ?_ ?_ ?_ ?_ ?_
    · refine (hξ0_deriv t).congr_deriv ?_
      dsimp only [ξ, η, η0, a10, T1]; rw [vec5_0, vec5_1, vec2_0, div_eq_mul_inv]
      have hT1' : smibLinearT1 c x0 * (smibLinearT1 c x0)⁻¹ = 1 :=
        mul_inv_cancel₀ (show smibLinearT1 c x0 ≠ 0 from hT1)
      linear_combination -(dξ0 t - c.f11 * ξ0 t - smibDf2Dx1 c x0 * ξ1 t) * hT1'
    · refine (hξ1_deriv t).congr_deriv ?_
      dsimp only [ξ, η, η1]; rw [vec5_1, vec5_2, vec5_4, vec2_1]; ring
    · refine (hξ2_deriv t).congr_deriv ?_
      dsimp only [ξ, η, η0, κ, μ₁, a02, a10, a12, T1, T2]
      rw [vec5_0, vec5_1, vec2_0, div_eq_mul_inv]; ring
    · refine (hξ3_deriv t).congr_deriv ?_
      by_cases ht : t ≤ ε
      · dsimp only [ξ, ξ1, ξ3, dx3L, x1L, x3L]
        rw [vec5_1, vec5_3]; simp only [ite_eq_left ht]; field_simp [hf42, hf28]; ring
      · dsimp only [ξ, ξ1, ξ3]
        rw [vec5_1, vec5_3]; simp only [ite_eq_right ht]; ring
    · refine (hξ4_deriv t).congr_deriv ?_
      by_cases ht : t ≤ ε
      · dsimp only [ξ, ξ3, ξ4, x3L]
        rw [vec5_3, vec5_4]; simp only [ite_eq_left ht]; field_simp [hf42]; ring
      · dsimp only [ξ, ξ3, ξ4]
        rw [vec5_3, vec5_4]; simp only [ite_eq_right ht]; ring
  have hξ_cont : Continuous ξ := continuous_iff_continuousAt.mpr fun t ↦
    (hξ_deriv t).continuousAt
  have hdx0L_cont : Continuous dx0L :=
    continuous_const.mul (continuous_const.sub (continuous_id.div_const ε))
  have hdx0R_cont : Continuous dx0R :=
    continuous_const.mul
      (continuous_qStepDD.comp ((continuous_id.sub continuous_const).div_const T))
  have hdξ0_cont : Continuous dξ0 :=
    Continuous.if_le hdx0L_cont hdx0R_cont continuous_id continuous_const fun t ht ↦ by
      rw [ht, hdx0Lε, hdx0Rε]
  have hdx4L_cont : Continuous dx4L :=
    continuous_iff_continuousAt.mpr fun t ↦ (hdx4L_deriv t).continuousAt
  have hd2x4L_cont : Continuous d2x4L :=
    continuous_iff_continuousAt.mpr fun t ↦ (hd2x4L_deriv t).continuousAt
  have hd3x4L_cont : Continuous d3x4L := continuous_stD3X4 a₀ a₁ a₂ ε
  have hdx1L_cont : Continuous dx1L :=
    ((hd3x4L_cont.sub (continuous_const.mul hd2x4L_cont)).add
      (continuous_const.mul hdx4L_cont)).div_const (c.f42 * c.f28)
  have hdξ1_cont : Continuous dξ1 :=
    Continuous.if_le hdx1L_cont continuous_const continuous_id continuous_const fun t ht ↦ by
      rw [ht, hdx1Lε]
  have hη_cont : Continuous η := by
    have hξ0_cont : Continuous ξ0 := (continuous_apply 0).comp hξ_cont
    have hξ1_cont : Continuous ξ1 := (continuous_apply 1).comp hξ_cont
    have hξ2_cont : Continuous ξ2 := (continuous_apply 2).comp hξ_cont
    have hξ4_cont : Continuous ξ4 := (continuous_apply 4).comp hξ_cont
    have hη0_cont : Continuous η0 :=
      ((hdξ0_cont.sub (continuous_const.mul hξ0_cont)).sub
        (continuous_const.mul hξ1_cont)).div_const T1
    have hη1_cont : Continuous η1 :=
      ((hdξ1_cont.sub (continuous_const.mul hξ1_cont)).sub hξ2_cont).sub
        (continuous_const.mul hξ4_cont)
    refine continuous_pi fun i ↦ ?_; fin_cases i <;> assumption
  have hwε_le : |wε| ≤ Wbd := by
    have hwε_eq : wε = w₀ + κ * (ε / 3 * v₀ 0) + (μ₁ / (c.f42 * c.f28)) *
        (-d₁ + (c.f41 + c.f52) * u₀ + c.f41 * c.f52 * ε * (a₀ / 5 + a₁ / 6 + a₂ / 7)) := by
      simp only [wε, wL, stIntX4, hσε, hdx4Lε, hx4Lε]; ring
    rw [hwε_eq]
    exact st_wε_abs_le hε hε1 ha_sum
  refine ⟨ξ, η, hξ_0, hξ_T, hξ_cont, hη_cont, hξ_deriv, fun V ↦ ?_⟩
  have hξ0_cont : Continuous ξ0 := (continuous_apply 0).comp hξ_cont
  have hξ4_cont : Continuous ξ4 := (continuous_apply 4).comp hξ_cont
  have hsum_int : ∀ a b : ℝ,
      IntervalIntegrable (fun t ↦ ξ0 t ^ 2 + ξ4 t ^ 2) MeasureTheory.volume a b :=
    fun a b ↦ ((hξ0_cont.pow 2).add (hξ4_cont.pow 2)).intervalIntegrable a b
  have hint_BV : IntervalIntegrable
      (fun t ↦ ξ t ⬝ᵥ ((smibLinearB c * V * (smibLinearB c)ᵀ) *ᵥ ξ t))
      MeasureTheory.volume 0 (ε + T) :=
    (hξ_cont.dotProduct (continuous_const.matrix_mulVec hξ_cont)).intervalIntegrable 0 (ε + T)
  have hle_int :
      (∫ t in (0 : ℝ)..(ε + T), ξ t ⬝ᵥ ((smibLinearB c * V * (smibLinearB c)ᵀ) *ᵥ ξ t)) ≤
        (|V 0 0| + |V 0 1| + |V 1 0| + |V 1 1|) * (c.g11 ^ 2 + c.g55 ^ 2) *
          ((∫ t in (0 : ℝ)..ε, (ξ0 t ^ 2 + ξ4 t ^ 2)) +
            ∫ t in ε..(ε + T), (ξ0 t ^ 2 + ξ4 t ^ 2)) := by
    have h1 := intervalIntegral.integral_mono_on (by linarith) hint_BV
      ((hsum_int 0 (ε + T)).const_mul
        ((|V 0 0| + |V 0 1| + |V 1 0| + |V 1 1|) * (c.g11 ^ 2 + c.g55 ^ 2)))
      fun t _ ↦ st_quad_V_le c V (ξ t)
    rw [intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add_adjacent_intervals (hsum_int 0 ε) (hsum_int ε (ε + T))] at h1
    exact h1
  have hleft_int : (∫ t in (0 : ℝ)..ε, (ξ0 t ^ 2 + ξ4 t ^ 2)) ≤ ε * (v₀ 0 ^ 2 + Abd ^ 2) := by
    refine st_left_int_le hε.le (hsum_int 0 ε) fun t ⟨ht0, htε⟩ ↦ ?_
    have h0L : ξ0 t ^ 2 ≤ v₀ 0 ^ 2 := by
      rw [show ξ0 t = x0L t from ite_eq_left htε]
      have hσ0 : 0 ≤ 1 - t / ε := sub_nonneg.mpr ((div_le_one hε).mpr htε)
      have hσ1 : 1 - t / ε ≤ 1 := sub_le_self 1 (div_nonneg ht0 hε.le)
      have hpow : ((1 - t / ε) ^ 2) ^ 2 ≤ 1 := pow_le_one₀ (sq_nonneg _) (pow_le_one₀ hσ0 hσ1)
      calc (v₀ 0 * (1 - t / ε) ^ 2) ^ 2 = v₀ 0 ^ 2 * ((1 - t / ε) ^ 2) ^ 2 := by ring
        _ ≤ v₀ 0 ^ 2 * 1 := by gcongr
        _ = v₀ 0 ^ 2 := mul_one _
    have h4L : |ξ4 t| ≤ Abd := by
      rw [show ξ4 t = x4L t from ite_eq_left htε]
      exact abs_stX4_le hε ht0 htε ha_sum
    exact add_le_add h0L (by rw [← sq_abs (ξ4 t)]; exact pow_le_pow_left₀ (abs_nonneg _) h4L 2)
  have hright_int : (∫ t in ε..(ε + T), (ξ0 t ^ 2 + ξ4 t ^ 2)) ≤ (30 * Wbd / |κ|) ^ 2 / T := by
    refine st_right_int_le hT_pos (abs_ne_zero.mpr hκ) (hsum_int ε (ε + T)) fun t ⟨htε, htT⟩ ↦ ?_
    rcases eq_or_lt_of_le htε with rfl | hgt
    · have h0 : ξ0 ε = 0 := (ite_eq_left le_rfl).trans hx0Lε
      have h4 : ξ4 ε = 0 := (ite_eq_left le_rfl).trans hx4Lε
      rw [h0, h4, zero_pow two_ne_zero, add_zero]
      exact sq_nonneg _
    · have hr0 : 0 ≤ (t - ε) / T := div_nonneg (sub_nonneg.mpr htε) hT_pos.le
      have hr1 : (t - ε) / T ≤ 1 := (div_le_one hT_pos).mpr (by linarith)
      have h0R : |ξ0 t| ≤ 30 * Wbd / (|κ| * T) := by
        rw [show ξ0 t = x0R t from ite_eq_right hgt.not_ge]
        exact st_x0R_abs_le hT_pos hwε_le (abs_qStepD_le hr0 hr1)
      have h4R : ξ4 t = 0 := ite_eq_right hgt.not_ge
      rw [h4R, zero_pow two_ne_zero, add_zero, ← sq_abs (ξ0 t)]
      exact pow_le_pow_left₀ (abs_nonneg _) h0R 2
  have hcoef_nn : 0 ≤ (|V 0 0| + |V 0 1| + |V 1 0| + |V 1 1|) * (c.g11 ^ 2 + c.g55 ^ 2) := by
    positivity
  exact hle_int.trans (mul_le_mul_of_nonneg_left (add_le_add hleft_int hright_int) hcoef_nn)

/-- **Asymptotic $q^{-2} \Psi(q) \to 0$ limit for the SMIB LTR Kalman filter CARE**, proved
directly via the dual LQR completion-of-squares variational bound
(`integral_stageCost_eq_of_isContinuousARE`) and explicit polynomial-quintic steering trajectories
on `(Aᵀ, Cᵀ)`. -/
theorem smib_tendsto_filterCARE_div_sq_zero (c : CDMParams) (x0 : Fin 5 → ℝ)
    (V10 : Matrix (Fin 5) (Fin 5) ℝ) (V : Matrix (Fin 2) (Fin 2) ℝ)
    {V2 : Matrix (Fin 2) (Fin 2) ℝ}
    (hf42 : c.f42 ≠ 0) (hf28 : c.f28 ≠ 0) (hT1 : smibLinearT1 c x0 ≠ 0)
    (hdet : c.f11 * smibLinearT2 c x0 - smibDf1Dx3 c x0 * smibLinearT1 c x0 ≠ 0)
    (hV2 : V2.PosDef) (Ψ : ℝ → Matrix (Fin 5) (Fin 5) ℝ)
    (hΨ_psd : ∀ᶠ q in atTop, (Ψ q).PosSemidef)
    (hCARE : ∀ᶠ q in atTop, smibLinearA c x0 * Ψ q + Ψ q * (smibLinearA c x0)ᵀ +
      smibFilterProcessCov (smibLinearB c) V10 V q -
      Ψ q * (smibLinearC c x0)ᵀ * V2⁻¹ * smibLinearC c x0 * Ψ q = 0) :
    Tendsto (fun q : ℝ ↦ (q ^ 2)⁻¹ • Ψ q) atTop (𝓝 0) := by
  have hquad_zero : ∀ v₀ : Fin 5 → ℝ,
      Tendsto (fun q : ℝ ↦ v₀ ⬝ᵥ (((q ^ 2)⁻¹ • Ψ q) *ᵥ v₀)) atTop (𝓝 0) := by
    intro v₀
    obtain ⟨C₁, C₂, hC1_nn, hC2_nn, hsteer⟩ :=
      smib_dual_steering_trajectory c x0 v₀ hf42 hf28 hT1 hdet
    rw [Metric.tendsto_atTop]
    intro δ hδ
    let KV := (|V 0 0| + |V 0 1| + |V 1 0| + |V 1 1|) * (c.g11 ^ 2 + c.g55 ^ 2)
    have hKV_nn : 0 ≤ KV := by positivity
    let ε : ℝ := min 1 (δ / (4 * (KV * C₁ + 1)))
    let T : ℝ := max 1 (4 * (KV * C₂ + 1) / δ)
    have hε_pos : 0 < ε := lt_min one_pos (by positivity)
    have hε_le : ε ≤ 1 := min_le_left _ _
    have hT_ge : 1 ≤ T := le_max_left _ _
    have hT_pos : 0 < T := by linarith
    obtain ⟨ξ, η, hξ0, hξT, hξ_cont, hη_cont, hξ_deriv, hBV_bound⟩ :=
      hsteer hε_pos hε_le hT_ge
    have hBV_delta :
        (∫ t in (0 : ℝ)..(ε + T),
          ξ t ⬝ᵥ ((smibLinearB c * V * (smibLinearB c)ᵀ) *ᵥ ξ t)) ≤ δ / 2 := by
      have h1 : KV * (ε * C₁) ≤ δ / 4 := by
        have hε_frac : ε ≤ δ / (4 * (KV * C₁ + 1)) := min_le_right _ _
        calc KV * (ε * C₁) = (KV * C₁) * ε := by ring
          _ ≤ (KV * C₁) * (δ / (4 * (KV * C₁ + 1))) := by gcongr
          _ ≤ (KV * C₁ + 1) * (δ / (4 * (KV * C₁ + 1))) := by gcongr; linarith
          _ = δ / 4 := by field_simp [show KV * C₁ + 1 ≠ 0 by positivity]
      have h2 : KV * (C₂ / T) ≤ δ / 4 := by
        have hT_frac : 4 * (KV * C₂ + 1) / δ ≤ T := le_max_right _ _
        have hrec : 1 / T ≤ δ / (4 * (KV * C₂ + 1)) := by
          rw [div_le_div_iff₀ hT_pos (by positivity)]
          calc 1 * (4 * (KV * C₂ + 1)) = (4 * (KV * C₂ + 1) / δ) * δ := by
                field_simp [hδ.ne']
            _ ≤ T * δ := by gcongr
            _ = δ * T := mul_comm T δ
        calc KV * (C₂ / T) = (KV * C₂) * (1 / T) := by ring
          _ ≤ (KV * C₂) * (δ / (4 * (KV * C₂ + 1))) := by gcongr
          _ ≤ (KV * C₂ + 1) * (δ / (4 * (KV * C₂ + 1))) := by gcongr; linarith
          _ = δ / 4 := by field_simp [show KV * C₂ + 1 ≠ 0 by positivity]
      calc (∫ t in (0 : ℝ)..(ε + T),
            ξ t ⬝ᵥ ((smibLinearB c * V * (smibLinearB c)ᵀ) *ᵥ ξ t))
          ≤ KV * (ε * C₁ + C₂ / T) := hBV_bound V
        _ = KV * (ε * C₁) + KV * (C₂ / T) := by ring
        _ ≤ δ / 4 + δ / 4 := add_le_add h1 h2
        _ = δ / 2 := by ring
    let Irem : ℝ := ∫ t in (0 : ℝ)..(ε + T), (ξ t ⬝ᵥ (V10 *ᵥ ξ t) + η t ⬝ᵥ (V2 *ᵥ η t))
    have hrem_int : IntervalIntegrable
        (fun t ↦ ξ t ⬝ᵥ (V10 *ᵥ ξ t) + η t ⬝ᵥ (V2 *ᵥ η t)) MeasureTheory.volume 0 (ε + T) :=
      ((hξ_cont.dotProduct (continuous_const.matrix_mulVec hξ_cont)).add
        (hη_cont.dotProduct (continuous_const.matrix_mulVec hη_cont))).intervalIntegrable
        0 (ε + T)
    have hBV_int : IntervalIntegrable
        (fun t ↦ ξ t ⬝ᵥ ((smibLinearB c * V * (smibLinearB c)ᵀ) *ᵥ ξ t))
        MeasureTheory.volume 0 (ε + T) :=
      (hξ_cont.dotProduct (continuous_const.matrix_mulVec hξ_cont)).intervalIntegrable 0 (ε + T)
    have hev_cond : ∀ᶠ q : ℝ in atTop, (0 : ℝ) < q ∧
        (Ψ q).PosSemidef ∧
        (smibLinearA c x0 * Ψ q + Ψ q * (smibLinearA c x0)ᵀ +
          smibFilterProcessCov (smibLinearB c) V10 V q -
          Ψ q * (smibLinearC c x0)ᵀ * V2⁻¹ * smibLinearC c x0 * Ψ q = 0) ∧
        (q ^ 2)⁻¹ * |Irem| < δ / 2 := by
      have hq_big : ∀ᶠ q : ℝ in atTop, (q ^ 2)⁻¹ * |Irem| < δ / 2 := by
        have hq0 : Tendsto (fun q : ℝ ↦ (q ^ 2)⁻¹ * |Irem|) atTop (𝓝 0) := by
          have h0 : Tendsto (fun q : ℝ ↦ (q⁻¹) ^ 2) atTop (𝓝 ((0 : ℝ) ^ 2)) :=
            tendsto_inv_atTop_zero.pow 2
          simpa using h0.mul_const |Irem|
        exact hq0.eventually (Iio_mem_nhds (by positivity))
      exact (eventually_gt_atTop (0 : ℝ)).and (hΨ_psd.and (hCARE.and hq_big))
    obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp hev_cond
    refine ⟨Q₀, fun q hq ↦ ?_⟩
    rcases hQ₀ q hq with ⟨hq_pos, hΨq_psd, hΨq_care, hq_rem⟩
    have hq2_pos : 0 < q ^ 2 := sq_pos_of_pos hq_pos
    let Pdual := (q ^ 2)⁻¹ • Ψ q
    let Rdual := (q ^ 2)⁻¹ • V2
    let Qdual := (q ^ 2)⁻¹ • V10 + smibLinearB c * V * (smibLinearB c)ᵀ
    have hRdual_pos : Rdual.PosDef := hV2.smul (inv_pos.mpr hq2_pos)
    have hRdual_inv : Rdual⁻¹ = q ^ 2 • V2⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [show Rdual = (q ^ 2)⁻¹ • V2 from rfl, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        inv_mul_cancel₀ hq2_pos.ne', one_smul,
        Matrix.mul_nonsing_inv V2 ((Matrix.isUnit_iff_isUnit_det V2).mp hV2.isUnit)]
    have hPdual_care : Matrix.IsContinuousARE (smibLinearA c x0)ᵀ (smibLinearC c x0)ᵀ
        Rdual Qdual Pdual := by
      refine ⟨hΨq_psd.isHermitian.isSymm.smul _, ?_⟩
      have hdiv := smibFilterCARE_div_sq c x0 V10 V V2 (Ψ q) hq_pos.ne' hΨq_care
      have hquad : Pdual * (smibLinearC c x0)ᵀ * Rdual⁻¹ * ((smibLinearC c x0)ᵀ)ᵀ * Pdual =
          (q⁻¹ • Ψ q) * (smibLinearC c x0)ᵀ * V2⁻¹ * smibLinearC c x0 * (q⁻¹ • Ψ q) := by
        rw [hRdual_inv, Matrix.transpose_transpose]
        simp only [Pdual, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        congr 1; field_simp [hq_pos.ne']
      rw [Matrix.careResidual_def, Matrix.transpose_transpose, hquad]
      calc smibLinearA c x0 * Pdual + Pdual * (smibLinearA c x0)ᵀ -
            (q⁻¹ • Ψ q) * (smibLinearC c x0)ᵀ * V2⁻¹ * smibLinearC c x0 * (q⁻¹ • Ψ q) + Qdual
          = smibLinearA c x0 * ((q ^ 2)⁻¹ • Ψ q) +
              ((q ^ 2)⁻¹ • Ψ q) * (smibLinearA c x0)ᵀ + (q ^ 2)⁻¹ • V10 +
              smibLinearB c * V * (smibLinearB c)ᵀ -
              (q⁻¹ • Ψ q) * (smibLinearC c x0)ᵀ * V2⁻¹ * smibLinearC c x0 * (q⁻¹ • Ψ q) := by
            dsimp only [Pdual, Qdual]; abel
        _ = 0 := hdiv
    have hint_stage : IntervalIntegrable
        (fun t ↦ ξ t ⬝ᵥ (Qdual *ᵥ ξ t) + η t ⬝ᵥ (Rdual *ᵥ η t)) MeasureTheory.volume 0 (ε + T) := by
      have heq : (fun t ↦ ξ t ⬝ᵥ (Qdual *ᵥ ξ t) + η t ⬝ᵥ (Rdual *ᵥ η t)) =
          fun t ↦ ξ t ⬝ᵥ ((smibLinearB c * V * (smibLinearB c)ᵀ) *ᵥ ξ t) +
            (q ^ 2)⁻¹ * (ξ t ⬝ᵥ (V10 *ᵥ ξ t) + η t ⬝ᵥ (V2 *ᵥ η t)) := by
        funext t
        simp only [Qdual, Rdual, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
          dotProduct_smul, smul_eq_mul]
        ring
      rw [heq]
      exact hBV_int.add (hrem_int.const_mul (q ^ 2)⁻¹)
    have hint_res : IntervalIntegrable
        (fun t ↦ (η t + Matrix.careGain (smibLinearC c x0)ᵀ Rdual Pdual *ᵥ ξ t) ⬝ᵥ
          (Rdual *ᵥ (η t + Matrix.careGain (smibLinearC c x0)ᵀ Rdual Pdual *ᵥ ξ t)))
        MeasureTheory.volume 0 (ε + T) := by
      have hcont : Continuous
          (fun t ↦ (η t + Matrix.careGain (smibLinearC c x0)ᵀ Rdual Pdual *ᵥ ξ t) ⬝ᵥ
            (Rdual *ᵥ (η t + Matrix.careGain (smibLinearC c x0)ᵀ Rdual Pdual *ᵥ ξ t))) := by
        have hg : Continuous
            (fun t ↦ η t + Matrix.careGain (smibLinearC c x0)ᵀ Rdual Pdual *ᵥ ξ t) :=
          hη_cont.add (continuous_const.matrix_mulVec hξ_cont)
        exact hg.dotProduct (continuous_const.matrix_mulVec hg)
      exact hcont.intervalIntegrable 0 (ε + T)
    have hcomp := Matrix.integral_stageCost_eq_of_isContinuousARE hPdual_care hRdual_pos
      (fun t _ ↦ hξ_deriv t) hint_stage hint_res
    have hres_nn : 0 ≤ ∫ t in (0 : ℝ)..(ε + T),
        (η t + Matrix.careGain (smibLinearC c x0)ᵀ Rdual Pdual *ᵥ ξ t) ⬝ᵥ
          (Rdual *ᵥ (η t + Matrix.careGain (smibLinearC c x0)ᵀ Rdual Pdual *ᵥ ξ t)) := by
      refine intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ ?_
      simpa only [star_trivial] using hRdual_pos.posSemidef.dotProduct_mulVec_nonneg _
    have hstage_eq :
        (∫ t in (0 : ℝ)..(ε + T), (ξ t ⬝ᵥ (Qdual *ᵥ ξ t) + η t ⬝ᵥ (Rdual *ᵥ η t))) =
          (∫ t in (0 : ℝ)..(ε + T), ξ t ⬝ᵥ ((smibLinearB c * V * (smibLinearB c)ᵀ) *ᵥ ξ t)) +
            (q ^ 2)⁻¹ * Irem := by
      have heq : (fun t ↦ ξ t ⬝ᵥ (Qdual *ᵥ ξ t) + η t ⬝ᵥ (Rdual *ᵥ η t)) =
          fun t ↦ ξ t ⬝ᵥ ((smibLinearB c * V * (smibLinearB c)ᵀ) *ᵥ ξ t) +
            (q ^ 2)⁻¹ * (ξ t ⬝ᵥ (V10 *ᵥ ξ t) + η t ⬝ᵥ (V2 *ᵥ η t)) := by
        funext t
        simp only [Qdual, Rdual, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
          dotProduct_smul, smul_eq_mul]
        ring
      rw [heq, intervalIntegral.integral_add hBV_int (hrem_int.const_mul (q ^ 2)⁻¹),
        intervalIntegral.integral_const_mul]
    rw [hξ0, hξT, Matrix.mulVec_zero, dotProduct_zero, sub_zero] at hcomp
    have hquad_nn : 0 ≤ v₀ ⬝ᵥ (Pdual *ᵥ v₀) := by
      have h0 : 0 ≤ v₀ ⬝ᵥ (Ψ q *ᵥ v₀) := by
        simpa only [star_trivial] using hΨq_psd.dotProduct_mulVec_nonneg v₀
      rw [show Pdual = (q ^ 2)⁻¹ • Ψ q from rfl, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr (sq_nonneg q)) h0
    have hquad_lt : v₀ ⬝ᵥ (Pdual *ᵥ v₀) < δ := by
      have hrem_bd : (q ^ 2)⁻¹ * Irem ≤ (q ^ 2)⁻¹ * |Irem| :=
        mul_le_mul_of_nonneg_left (le_abs_self Irem) (inv_nonneg.mpr hq2_pos.le)
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hquad_nn]
    exact hquad_lt
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  let u : Fin 5 → ℝ := Pi.single i 1 + Pi.single j 1
  let w : Fin 5 → ℝ := Pi.single i 1 - Pi.single j 1
  have hpol : ∀ q : ℝ, (Ψ q).IsSymm →
      ((q ^ 2)⁻¹ • Ψ q) i j =
        (u ⬝ᵥ (((q ^ 2)⁻¹ • Ψ q) *ᵥ u) - w ⬝ᵥ (((q ^ 2)⁻¹ • Ψ q) *ᵥ w)) / 4 := by
    intro q hsymm
    let M := (q ^ 2)⁻¹ • Ψ q
    have hs : M.IsSymm := hsymm.smul _
    have hij : M j i = M i j := congrFun (congrFun hs.eq i) j
    have hm : ∀ a b : Fin 5, Pi.single a (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single b 1) = M a b :=
      fun a b ↦ by simp [Matrix.mulVec_single, single_dotProduct]
    change M i j = (u ⬝ᵥ (M *ᵥ u) - w ⬝ᵥ (M *ᵥ w)) / 4
    simp only [u, w, Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, dotProduct_sub,
      add_dotProduct, sub_dotProduct, hm]
    rw [hij]; ring
  have hlim4 : Tendsto (fun q : ℝ ↦
      (u ⬝ᵥ (((q ^ 2)⁻¹ • Ψ q) *ᵥ u) - w ⬝ᵥ (((q ^ 2)⁻¹ • Ψ q) *ᵥ w)) / 4) atTop (𝓝 0) := by
    simpa using ((hquad_zero u).sub (hquad_zero w)).div_const 4
  exact hlim4.congr' (hΨ_psd.mono fun q hq ↦ (hpol q hq.isHermitian.isSymm).symm)

/-- **High-gain asymptotic covariance limit** for the SMIB LTR Kalman filter CARE: under the
SMIB observability/minimum-phase conditions (`f42, f28, T1 ≠ 0` and nonzero observability
determinant) and `V2.PosDef`, any eventually positive semidefinite CARE family `Ψ q` with
`H q = smibFilterGain (smibLinearC c x0) V2 (Ψ q)` satisfies
`Ψ q * Cᵀ * V2⁻¹ * C * ((q ^ 2)⁻¹ • Ψ q) → B * V * Bᵀ` and
`((q ^ 2)⁻¹ • (H q * V2 * (H q)ᵀ)) → B * V * Bᵀ` as `q → ∞`. -/
theorem smibFilterGain_asymptotic_cov (c : CDMParams) (x0 : Fin 5 → ℝ)
    (V10 : Matrix (Fin 5) (Fin 5) ℝ) (V : Matrix (Fin 2) (Fin 2) ℝ)
    {V2 : Matrix (Fin 2) (Fin 2) ℝ}
    (hf42 : c.f42 ≠ 0) (hf28 : c.f28 ≠ 0) (hT1 : smibLinearT1 c x0 ≠ 0)
    (hdet : c.f11 * smibLinearT2 c x0 - smibDf1Dx3 c x0 * smibLinearT1 c x0 ≠ 0)
    (hV2 : V2.PosDef) (Ψ : ℝ → Matrix (Fin 5) (Fin 5) ℝ) (H : ℝ → Matrix (Fin 5) (Fin 2) ℝ)
    (hΨ_psd : ∀ᶠ q in atTop, (Ψ q).PosSemidef)
    (hCARE : ∀ᶠ q in atTop, smibLinearA c x0 * Ψ q + Ψ q * (smibLinearA c x0)ᵀ +
      smibFilterProcessCov (smibLinearB c) V10 V q -
      Ψ q * (smibLinearC c x0)ᵀ * V2⁻¹ * smibLinearC c x0 * Ψ q = 0)
    (hH : ∀ᶠ q in atTop, H q = smibFilterGain (smibLinearC c x0) V2 (Ψ q)) :
    Tendsto (fun q : ℝ ↦
        Ψ q * (smibLinearC c x0)ᵀ * V2⁻¹ * smibLinearC c x0 * ((q ^ 2)⁻¹ • Ψ q))
        atTop (𝓝 (smibLinearB c * V * (smibLinearB c)ᵀ)) ∧
      Tendsto (fun q : ℝ ↦ (q ^ 2)⁻¹ • (H q * V2 * (H q)ᵀ))
        atTop (𝓝 (smibLinearB c * V * (smibLinearB c)ᵀ)) := by
  have hlim := smib_tendsto_filterCARE_div_sq_zero c x0 V10 V hf42 hf28 hT1 hdet hV2 Ψ hΨ_psd hCARE
  have hΨ_symm : ∀ᶠ q in atTop, (Ψ q).IsSymm := hΨ_psd.mono fun _ h ↦ h.isHermitian.isSymm
  have hCARE' : ∀ᶠ q in atTop, smibLinearA c x0 * Ψ q + Ψ q * (smibLinearA c x0)ᵀ + V10 +
      q ^ 2 • (smibLinearB c * V * (smibLinearB c)ᵀ) -
      Ψ q * (smibLinearC c x0)ᵀ * V2⁻¹ * smibLinearC c x0 * Ψ q = 0 := by
    simpa only [smibFilterProcessCov_def, ← add_assoc] using hCARE
  have hH' : ∀ᶠ q in atTop, H q = Ψ q * (smibLinearC c x0)ᵀ * V2⁻¹ := by
    simpa only [smibFilterGain_def] using hH
  have hlimHVH := Matrix.tendsto_filterGain_mul_noise_mul_transpose_atTop
    (smibLinearA c x0) (smibLinearB c) (smibLinearC c x0) V10 V hV2.isHermitian.isSymm
    Ψ H hΨ_symm hCARE' hH' hlim
  have heq : ∀ᶠ q : ℝ in atTop,
      Ψ q * (smibLinearC c x0)ᵀ * V2⁻¹ * smibLinearC c x0 * ((q ^ 2)⁻¹ • Ψ q) =
        (q ^ 2)⁻¹ • (H q * V2 * (H q)ᵀ) := by
    filter_upwards [hΨ_symm, hH'] with q hsymm hHq
    have hH_tr : (H q)ᵀ = V2⁻¹ * smibLinearC c x0 * Ψ q := by
      rw [hHq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_nonsing_inv, hV2.isHermitian.isSymm.eq, hsymm.eq, Matrix.mul_assoc]
    have hinv : V2⁻¹ * V2 * V2⁻¹ = V2⁻¹ := by
      rw [Matrix.nonsing_inv_mul V2 ((Matrix.isUnit_iff_isUnit_det V2).mp hV2.isUnit),
        Matrix.one_mul]
    rw [hH_tr, hHq, Matrix.mul_smul]; congr 1
    calc Ψ q * (smibLinearC c x0)ᵀ * V2⁻¹ * smibLinearC c x0 * Ψ q
        = Ψ q * (smibLinearC c x0)ᵀ * (V2⁻¹ * V2 * V2⁻¹) * smibLinearC c x0 * Ψ q := by rw [hinv]
      _ = Ψ q * (smibLinearC c x0)ᵀ * V2⁻¹ * V2 * (V2⁻¹ * smibLinearC c x0 * Ψ q) := by
          simp only [Matrix.mul_assoc]
  exact ⟨hlimHVH.congr' (heq.mono fun _ h ↦ h.symm), hlimHVH⟩

/-- Combined existence, uniqueness, observer Hurwitz stability, and high-gain asymptotic limits
`Ψ(q)/q² → 0` and `H(q) V₂ H(q)ᵀ / q² → B V Bᵀ` for the canonical SMIB LTR Kalman filter CARE. -/
theorem smib_ltrFilterCARE_tendsto (c : CDMParams) (x0 : Fin 5 → ℝ)
    {V10 : Matrix (Fin 5) (Fin 5) ℝ} {V V2 : Matrix (Fin 2) (Fin 2) ℝ}
    (hf42 : c.f42 ≠ 0) (hf28 : c.f28 ≠ 0) (hT1 : smibLinearT1 c x0 ≠ 0)
    (hdet : c.f11 * smibLinearT2 c x0 - smibDf1Dx3 c x0 * smibLinearT1 c x0 ≠ 0)
    (hV10 : V10.PosDef) (hV : V.PosSemidef) (hV2 : V2.PosDef) :
    ∃ Ψ : ℝ → Matrix (Fin 5) (Fin 5) ℝ,
      (∀ q : ℝ, (Ψ q).PosDef ∧
        (smibLinearA c x0 * Ψ q + Ψ q * (smibLinearA c x0)ᵀ +
          smibFilterProcessCov (smibLinearB c) V10 V q -
          Ψ q * (smibLinearC c x0)ᵀ * V2⁻¹ * smibLinearC c x0 * Ψ q = 0) ∧
        (∀ Ψ' : Matrix (Fin 5) (Fin 5) ℝ, Ψ'.PosDef →
          smibLinearA c x0 * Ψ' + Ψ' * (smibLinearA c x0)ᵀ +
            smibFilterProcessCov (smibLinearB c) V10 V q -
            Ψ' * (smibLinearC c x0)ᵀ * V2⁻¹ * smibLinearC c x0 * Ψ' = 0 →
          Ψ' = Ψ q) ∧
        (smibLinearA c x0 -
          smibFilterGain (smibLinearC c x0) V2 (Ψ q) * smibLinearC c x0).IsHurwitzStable) ∧
      Tendsto (fun q : ℝ ↦ (q ^ 2)⁻¹ • Ψ q) atTop (𝓝 0) ∧
      Tendsto (fun q : ℝ ↦
          (q ^ 2)⁻¹ • (smibFilterGain (smibLinearC c x0) V2 (Ψ q) * V2 *
            (smibFilterGain (smibLinearC c x0) V2 (Ψ q))ᵀ))
        atTop (𝓝 (smibLinearB c * V * (smibLinearB c)ᵀ)) := by
  have hall := fun q ↦ smib_existsUnique_ltrFilterCARE c x0 hf42 hf28 hT1 hdet hV10 hV hV2 q
  choose Ψ hΨ_ex hΨ_uniq using fun q ↦ (hall q).1
  refine ⟨Ψ, fun q ↦ ?_, ?_, ?_⟩
  · exact ⟨(hΨ_ex q).1, (hΨ_ex q).2, fun Ψ' h1 h2 ↦ hΨ_uniq q Ψ' ⟨h1, h2⟩,
      (hall q).2 (Ψ q) (hΨ_ex q).1 (hΨ_ex q).2⟩
  · exact smib_tendsto_filterCARE_div_sq_zero c x0 V10 V hf42 hf28 hT1 hdet hV2 Ψ
      (Eventually.of_forall fun q ↦ (hΨ_ex q).1.posSemidef)
      (Eventually.of_forall fun q ↦ (hΨ_ex q).2)
  · exact (smibFilterGain_asymptotic_cov c x0 V10 V hf42 hf28 hT1 hdet hV2 Ψ
      (fun q ↦ smibFilterGain (smibLinearC c x0) V2 (Ψ q))
      (Eventually.of_forall fun q ↦ (hΨ_ex q).1.posSemidef)
      (Eventually.of_forall fun q ↦ (hΨ_ex q).2)
      (Eventually.of_forall fun _ ↦ rfl)).2

/-! ### 3. Ideal High-Gain LTR Filter Gain -/

/-- Ideal high-gain LTR filter gain $H_{\mathrm{ideal}}(q) = q B V^{1/2} (V_2^{1/2})^{-1}$. -/
noncomputable def smibIdealFilterGain (B : Matrix (Fin 5) (Fin 2) ℝ)
    (V_half V2_half : Matrix (Fin 2) (Fin 2) ℝ) (q : ℝ) : Matrix (Fin 5) (Fin 2) ℝ :=
  q • (B * V_half * V2_half⁻¹)

/-- Definitional equation for `smibIdealFilterGain`. -/
theorem smibIdealFilterGain_def (B : Matrix (Fin 5) (Fin 2) ℝ)
    (V_half V2_half : Matrix (Fin 2) (Fin 2) ℝ) (q : ℝ) :
    smibIdealFilterGain B V_half V2_half q = q • (B * V_half * V2_half⁻¹) := by rfl

@[simp, grind =]
theorem smibIdealFilterGain_apply (B : Matrix (Fin 5) (Fin 2) ℝ)
    (V_half V2_half : Matrix (Fin 2) (Fin 2) ℝ) (q : ℝ) (i : Fin 5) (j : Fin 2) :
    smibIdealFilterGain B V_half V2_half q i j = (q • (B * V_half * V2_half⁻¹)) i j := by rfl

/-- Rescaled ideal filter gain $q^{-1} H_{\mathrm{ideal}}(q) = B V^{1/2} (V_2^{1/2})^{-1}$. -/
theorem smibIdealFilterGain_inv_smul_eq (B : Matrix (Fin 5) (Fin 2) ℝ)
    (V_half V2_half : Matrix (Fin 2) (Fin 2) ℝ) {q : ℝ} (hq : q ≠ 0) :
    q⁻¹ • smibIdealFilterGain B V_half V2_half q = B * (V_half * V2_half⁻¹) := by
  rw [smibIdealFilterGain_def, smul_smul, inv_mul_cancel₀ hq, one_smul, Matrix.mul_assoc]

/-- High-gain limit $q^{-1} H_{\mathrm{ideal}}(q) \to B (V^{1/2} (V_2^{1/2})^{-1})$. -/
theorem tendsto_smibIdealFilterGain_div_atTop (B : Matrix (Fin 5) (Fin 2) ℝ)
    (V_half V2_half : Matrix (Fin 2) (Fin 2) ℝ) :
    Tendsto (fun q : ℝ ↦ q⁻¹ • smibIdealFilterGain B V_half V2_half q)
      atTop (𝓝 (B * (V_half * V2_half⁻¹))) :=
  (tendsto_const_nhds (x := B * (V_half * V2_half⁻¹))).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hq ↦
      (smibIdealFilterGain_inv_smul_eq B V_half V2_half hq.ne').symm)

/-- Exact covariance identity $(q^2)^{-1} (H_{\mathrm{ideal}}(q) V_2 H_{\mathrm{ideal}}(q)^T) =
B V B^T$ under factorizations $V_{1/2} V_{1/2}^T = V$ and $V_{2,1/2} V_{2,1/2}^T = V_2$. -/
theorem smibIdealFilterGain_cov_eq_of_mul_transpose (B : Matrix (Fin 5) (Fin 2) ℝ)
    {V V2 V_half V2_half : Matrix (Fin 2) (Fin 2) ℝ} (hV : V_half * V_halfᵀ = V)
    (hV2 : V2_half * V2_halfᵀ = V2) (hV2u : IsUnit V2_half.det) {q : ℝ} (hq : q ≠ 0) :
    (q ^ 2)⁻¹ • (smibIdealFilterGain B V_half V2_half q * V2 *
      (smibIdealFilterGain B V_half V2_half q)ᵀ) = B * V * Bᵀ := by
  have hV2t_u : IsUnit V2_halfᵀ.det := by simpa [Matrix.det_transpose] using hV2u
  have hmid : V2_half⁻¹ * V2 * (V2_half⁻¹)ᵀ = 1 := by
    rw [← hV2, Matrix.transpose_nonsing_inv]
    calc V2_half⁻¹ * (V2_half * V2_halfᵀ) * (V2_halfᵀ)⁻¹
        = (V2_half⁻¹ * V2_half) * (V2_halfᵀ * (V2_halfᵀ)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.nonsing_inv_mul _ hV2u, Matrix.mul_nonsing_inv _ hV2t_u, Matrix.mul_one]
  rw [smibIdealFilterGain_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, smul_smul, mul_assoc, ← sq,
    inv_mul_cancel₀ (pow_ne_zero 2 hq), one_smul, Matrix.transpose_mul, Matrix.transpose_mul]
  calc B * V_half * V2_half⁻¹ * V2 * ((V2_half⁻¹)ᵀ * (V_halfᵀ * Bᵀ))
      = B * V_half * (V2_half⁻¹ * V2 * (V2_half⁻¹)ᵀ) * V_halfᵀ * Bᵀ := by
        simp only [Matrix.mul_assoc]
    _ = B * (V_half * V_halfᵀ) * Bᵀ := by rw [hmid, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = B * V * Bᵀ := by rw [hV]

/-- Corollary of `smibIdealFilterGain_cov_eq_of_mul_transpose` for symmetric matrix square roots. -/
theorem smibIdealFilterGain_cov_eq_of_isSymm (B : Matrix (Fin 5) (Fin 2) ℝ)
    {V V2 V_half V2_half : Matrix (Fin 2) (Fin 2) ℝ} (hVs : V_half.IsSymm)
    (hV : V_halfᵀ * V_half = V) (hV2s : V2_half.IsSymm) (hV2 : V2_halfᵀ * V2_half = V2)
    (hV2u : IsUnit V2_half.det) {q : ℝ} (hq : q ≠ 0) :
    (q ^ 2)⁻¹ • (smibIdealFilterGain B V_half V2_half q * V2 *
      (smibIdealFilterGain B V_half V2_half q)ᵀ) = B * V * Bᵀ :=
  smibIdealFilterGain_cov_eq_of_mul_transpose B (by simpa [hVs.eq] using hV)
    (by simpa [hV2s.eq] using hV2) hV2u hq

/-- High-gain covariance limit $(q^2)^{-1} (H_{\mathrm{ideal}}(q) V_2 H_{\mathrm{ideal}}(q)^T)
\to B V B^T$ under symmetric square roots. -/
theorem tendsto_smibIdealFilterGain_cov_atTop (B : Matrix (Fin 5) (Fin 2) ℝ)
    {V V2 V_half V2_half : Matrix (Fin 2) (Fin 2) ℝ} (hVs : V_half.IsSymm)
    (hV : V_halfᵀ * V_half = V) (hV2s : V2_half.IsSymm) (hV2 : V2_halfᵀ * V2_half = V2)
    (hV2u : IsUnit V2_half.det) :
    Tendsto (fun q : ℝ ↦ (q ^ 2)⁻¹ • (smibIdealFilterGain B V_half V2_half q * V2 *
      (smibIdealFilterGain B V_half V2_half q)ᵀ)) atTop (𝓝 (B * V * Bᵀ)) :=
  (tendsto_const_nhds (x := B * V * Bᵀ)).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ hq ↦
    (smibIdealFilterGain_cov_eq_of_isSymm B hVs hV hV2s hV2 hV2u hq.ne').symm)

end Papers.arxiv_2502_10889

end
