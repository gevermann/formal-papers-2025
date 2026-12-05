module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuoqing Zheng, Tao Liu, Xuyang Wu,
   "Primal-Dual Bundle Methods for Linear Equality-Constrained Problems", arXiv:2511.14069 (v1),
   https://arxiv.org/abs/2511.14069. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MinSingularValue
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Papers.arxiv_2511_14069.AssistingLemmas
public import Papers.arxiv_2511_14069.ModelProperties

import PaperLib.Analysis.Convex.ConjugateSmoothness
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Convergence Analysis of Bundle Method of Multipliers (BMM and BMM-D)

Smoothness of `-q_ρ`, sublinear (`O(1 / k)` ergodic average and `o(1 / k)` running minimum) and
linear convergence of BMM (`IsBMMSeq`) and BMM-D (`IsBMMDSeq`), Remark 3 specializations to
linearized MM (`IsBMMPSeq`) and classical MM (`IsMMSeq`), and a non-degenerate witness for
`arXiv:2511.14069v1` (*Primal-Dual Bundle Methods for Linear Equality-Constrained Problems* by
Zhuoqing Zheng, Tao Liu, and Xuyang Wu), verified under standard Lean axioms.

## Main declarations & source correspondence (`main.tex`)

* **Section 3.3 & Appendix B.4**: `isBetaSmooth_neg_augDualFunc_of_mm_minimizer`,
  `neg_augLagrangian_step_descent`.
* **Section 3.3 Theorem 3.3 & Appendix B.3**: `bmmLinearRate`, `bmmLinearRate_def`,
  `bmmLinearRate_mem_Ioo`,
  `bmm_lyapunov_step`, `thm_BMM_sublinear`, `thm_BMM_linear`, `thm_BMM`.
* **Section 3.3 Theorem 3.4 & Appendix B.4**: `bmmdLinearRate`, `bmmdLinearRate_def`,
  `bmmdLinearRate_pos`,
  `bmmd_lyapunov_step`, `thm_BMM_D_sublinear`, `thm_BMM_D_linear`, `thm_BMM_D`.
* **Section 3.3 Remark 3 (lines 859–861) & intended-domain witness**:
  `isBMMPSeq_iff_isBMMSeq_approxAugDualCut`, `linearizedMM_satisfies_bmm_assumptions`,
  `isMMSeq_iff_isBMMDSeq_approxAugDualCut`, `mm_sublinear`, `mm_linear`,
  `exists_nontrivial_bmm_witness`.

## Formalization Notes

Composite sublinear theorems include `HasSlaterQualification h A b` when invoking KKT multiplier
existence for general proper convex `h` (automatic when `h = 0`); see `KKTDuality.lean` and
`README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_14069

open Set Filter Asymptotics
open scoped RealInnerProductSpace Matrix Pointwise Topology Matrix.Norms.L2Operator

/-! ### 1. Smoothness of the negated augmented dual function and linear rate constants -/

/-- `(1 / ρ)`-smoothness and gradient characterization of the negated augmented dual function
`-q_ρ` whenever the augmented Lagrangian admits a global primal minimizer `xMap v` at each `v`. -/
theorem isBetaSmooth_neg_augDualFunc_of_mm_minimizer {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {h : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ConvexOn ℝ univ f) (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | h p.1 ≤ (p.2 : EReal)})
    (xMap : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (hxMap : ∀ v, IsMMPrimalStep f h A b ρ v (xMap v)) :
    (∀ v, h (xMap v) ≠ ⊥ ∧ h (xMap v) ≠ ⊤ ∧
      ((realAugLagrangian f h A b ρ (xMap v) v : ℝ) : EReal) = augDualFunc f h A b ρ v) ∧
      (∀ v, HasGradientAt (fun w ↦ -realAugLagrangian f h A b ρ (xMap w) w)
        (-(A.toEuclideanLin (xMap v) - b)) v) ∧
      IsBetaSmooth (1 / ρ) (fun w ↦ -realAugLagrangian f h A b ρ (xMap w) w) := by
  let ψ : EuclideanSpace ℝ (Fin m) → ℝ := fun w ↦ -realAugLagrangian f h A b ρ (xMap w) w
  have hfoc := fun v ↦ exists_subgrad_of_isMMPrimalStep hf hh_prop hh_conv (hxMap v)
  have haug : ∀ v, ((realAugLagrangian f h A b ρ (xMap v) v : ℝ) : EReal) =
      augDualFunc f h A b ρ v := fun v ↦ by
    rw [(hxMap v).augDualFunc_eq,
      augLagrangian_eq_coe_realAugLagrangian (hfoc v).1 (hfoc v).2.1]
  have hAx_lip : ∀ v₁ v₂,
      ‖A.toEuclideanLin (xMap v₁) - A.toEuclideanLin (xMap v₂)‖ ≤ (1 / ρ) * ‖v₁ - v₂‖ := by
    intro v₁ v₂
    obtain ⟨_, h1_top, g₁, hg₁, hsum₁⟩ := hfoc v₁
    obtain ⟨_, h2_top, g₂, hg₂, hsum₂⟩ := hfoc v₂
    have hFbot := TauCeti.erealCompositeObj_ne_bot (f := f) hh_prop.ne_bot
    have hF1 := mt (TauCeti.erealCompositeObj_eq_top_iff (f := f)).mp h1_top
    have hF2 := mt (TauCeti.erealCompositeObj_eq_top_iff (f := f)).mp h2_top
    have hsub1 := (TauCeti.mem_subdifferential_iff_forall_toReal_add_le
      (innerₗ (EuclideanSpace ℝ (Fin n))) hFbot hF1).mp hg₁ (xMap v₂) hF2
    have hsub2 := (TauCeti.mem_subdifferential_iff_forall_toReal_add_le
      (innerₗ (EuclideanSpace ℝ (Fin n))) hFbot hF2).mp hg₂ (xMap v₁) hF1
    rw [innerₗ_apply_apply, real_inner_comm] at hsub1 hsub2
    have hmono : 0 ≤ ⟪g₁ - g₂, xMap v₁ - xMap v₂⟫ := by
      have hid : ⟪g₁ - g₂, xMap v₁ - xMap v₂⟫ =
          -(⟪g₁, xMap v₂ - xMap v₁⟫ + ⟪g₂, xMap v₁ - xMap v₂⟫) := by
        rw [inner_sub_left, show ⟪g₁, xMap v₂ - xMap v₁⟫ = -⟪g₁, xMap v₁ - xMap v₂⟫ by
          rw [← inner_neg_right, neg_sub]]; ring
      linarith
    have hg_diff : g₁ - g₂ = -Aᵀ.toEuclideanLin (v₁ - v₂) -
        ρ • Aᵀ.toEuclideanLin (A.toEuclideanLin (xMap v₁) - A.toEuclideanLin (xMap v₂)) := by
      have hs1 := eq_neg_of_add_eq_zero_left (by rw [← hsum₁]; abel :
        g₁ + (Aᵀ.toEuclideanLin v₁ + ρ • Aᵀ.toEuclideanLin (A.toEuclideanLin (xMap v₁) - b)) = 0)
      have hs2 := eq_neg_of_add_eq_zero_left (by rw [← hsum₂]; abel :
        g₂ + (Aᵀ.toEuclideanLin v₂ + ρ • Aᵀ.toEuclideanLin (A.toEuclideanLin (xMap v₂) - b)) = 0)
      simp only [hs1, hs2, map_sub, smul_sub]; abel
    rw [hg_diff, inner_sub_left, inner_neg_left, real_inner_smul_left,
      real_inner_comm (xMap v₁ - xMap v₂), real_inner_comm (xMap v₁ - xMap v₂),
      inner_toEuclideanLin_transpose, inner_toEuclideanLin_transpose,
      map_sub A.toEuclideanLin (xMap v₁) (xMap v₂),
      real_inner_self_eq_norm_sq,
      real_inner_comm (v₁ - v₂)] at hmono
    have hcs := real_inner_le_norm (-(v₁ - v₂))
      (A.toEuclideanLin (xMap v₁) - A.toEuclideanLin (xMap v₂))
    rw [inner_neg_left, norm_neg] at hcs
    have hsq : ρ * ‖A.toEuclideanLin (xMap v₁) - A.toEuclideanLin (xMap v₂)‖ ^ 2 ≤
        ‖v₁ - v₂‖ * ‖A.toEuclideanLin (xMap v₁) - A.toEuclideanLin (xMap v₂)‖ := by linarith
    rcases eq_or_lt_of_le (norm_nonneg (A.toEuclideanLin (xMap v₁) - A.toEuclideanLin (xMap v₂)))
      with h0 | hpos
    · rw [← h0]; positivity
    · rw [one_div_mul_eq_div, le_div_iff₀ hρ, mul_comm]; nlinarith only [hsq, hpos]
  have hgrad : ∀ v, HasGradientAt ψ (-(A.toEuclideanLin (xMap v) - b)) v := fun v ↦ by
    have hmin : ∀ w z,
        realAugLagrangian f h A b ρ (xMap w) w ≤ realAugLagrangian f h A b ρ (xMap z) w :=
      fun w z ↦ by
        have hle := isMinOn_univ_iff.mp (isMMPrimalStep_iff.mp (hxMap w)) (xMap z)
        rwa [augLagrangian_eq_coe_realAugLagrangian (hfoc w).1 (hfoc w).2.1,
          augLagrangian_eq_coe_realAugLagrangian (hfoc z).1 (hfoc z).2.1,
          EReal.coe_le_coe_iff] at hle
    have hlow : ∀ w, 0 ≤ ψ w - ψ v - ⟪-(A.toEuclideanLin (xMap v) - b), w - v⟫ := fun w ↦ by
      have h1 := hmin w v
      have hid : ⟪A.toEuclideanLin (xMap v) - b, w - v⟫ =
          ⟪w, A.toEuclideanLin (xMap v) - b⟫ - ⟪v, A.toEuclideanLin (xMap v) - b⟫ := by
        rw [real_inner_comm, inner_sub_left]
      simp only [ψ, realAugLagrangian_apply, inner_neg_left] at h1 ⊢; linarith
    have hupp : ∀ w, ψ w - ψ v - ⟪-(A.toEuclideanLin (xMap v) - b), w - v⟫ ≤
        1 / ρ * ‖w - v‖ ^ 2 := fun w ↦ by
      have hvw := hmin v w
      have hcs : -⟪A.toEuclideanLin (xMap w) - A.toEuclideanLin (xMap v), w - v⟫ ≤
          1 / ρ * ‖w - v‖ ^ 2 := by
        have h := real_inner_le_norm (-(A.toEuclideanLin (xMap w) - A.toEuclideanLin (xMap v)))
          (w - v)
        rw [inner_neg_left, norm_neg] at h
        exact h.trans ((mul_le_mul_of_nonneg_right (hAx_lip w v) (norm_nonneg _)).trans_eq
          (by ring))
      have hid : ⟪v, A.toEuclideanLin (xMap w) - b⟫ - ⟪w, A.toEuclideanLin (xMap w) - b⟫ +
          ⟪A.toEuclideanLin (xMap v) - b, w - v⟫ =
          -⟪A.toEuclideanLin (xMap w) - A.toEuclideanLin (xMap v), w - v⟫ := by
        rw [← inner_sub_left, real_inner_comm (A.toEuclideanLin (xMap w) - b),
          show v - w = -(w - v) by abel, inner_neg_right,
          inner_sub_left, inner_sub_left, inner_sub_left]
        ring
      simp only [ψ, realAugLagrangian_apply, inner_neg_left] at hvw ⊢; linarith
    rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    refine fun c hc ↦ Metric.eventually_nhds_iff.mpr ⟨c * ρ, mul_pos hc hρ, fun w hw ↦ ?_⟩
    rw [dist_eq_norm] at hw
    rw [InnerProductSpace.toDual_apply_apply, Real.norm_of_nonneg (hlow w)]
    calc
      ψ w - ψ v - ⟪-(A.toEuclideanLin (xMap v) - b), w - v⟫ ≤ 1 / ρ * ‖w - v‖ ^ 2 := hupp w
      _ = (1 / ρ * ‖w - v‖) * ‖w - v‖ := by ring
      _ ≤ c * ‖w - v‖ := mul_le_mul_of_nonneg_right
          ((one_div_mul_eq_div _ _).trans_le ((div_le_iff₀ hρ).mpr hw.le)) (norm_nonneg _)
  refine ⟨fun v ↦ ⟨(hfoc v).1, (hfoc v).2.1, haug v⟩, hgrad, isBetaSmooth_iff.mpr ⟨by positivity,
    fun v ↦ (hgrad v).differentiableAt, fun v₁ v₂ ↦ ?_⟩⟩
  rw [(hgrad v₁).gradient, (hgrad v₂).gradient,
    show -(A.toEuclideanLin (xMap v₁) - b) - -(A.toEuclideanLin (xMap v₂) - b) =
      A.toEuclideanLin (xMap v₂) - A.toEuclideanLin (xMap v₁) by abel, norm_sub_rev]
  exact hAx_lip v₁ v₂

/-- Direct quadratic-completion one-step descent for `-L_ρ(x^{k+2}, v^{k+1})`
along any exact MM primal step pair `(x^{k+1}, v^k)` and `(x^{k+2}, v^{k+1})`. -/
theorem neg_augLagrangian_step_descent {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {h : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ConvexOn ℝ univ f) (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | h p.1 ≤ (p.2 : EReal)})
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} {v₁ v₂ : EuclideanSpace ℝ (Fin m)}
    (hx₁ : IsMMPrimalStep f h A b ρ v₁ x₁) (hx₂ : IsMMPrimalStep f h A b ρ v₂ x₂) :
    h x₁ ≠ ⊥ ∧ h x₁ ≠ ⊤ ∧ h x₂ ≠ ⊥ ∧ h x₂ ≠ ⊤ ∧
      -realAugLagrangian f h A b ρ x₂ v₂ ≤
        -realAugLagrangian f h A b ρ x₁ v₁ - ⟪A.toEuclideanLin x₁ - b, v₂ - v₁⟫ +
          1 / (2 * ρ) * ‖v₂ - v₁‖ ^ 2 := by
  obtain ⟨h1_bot, h1_top, gF, hgF, hsum⟩ := exists_subgrad_of_isMMPrimalStep hf hh_prop hh_conv hx₁
  obtain ⟨h2_bot, h2_top, _⟩ := exists_subgrad_of_isMMPrimalStep hf hh_prop hh_conv hx₂
  have hsub := (TauCeti.mem_subdifferential_iff_forall_toReal_add_le
    (innerₗ (EuclideanSpace ℝ (Fin n))) (TauCeti.erealCompositeObj_ne_bot (f := f) hh_prop.ne_bot)
    (mt (TauCeti.erealCompositeObj_eq_top_iff (f := f)).mp h1_top)).mp hgF x₂
    (mt (TauCeti.erealCompositeObj_eq_top_iff (f := f)).mp h2_top)
  rw [TauCeti.erealCompositeObj_eq_coe_compositeObj h1_bot h1_top,
    TauCeti.erealCompositeObj_eq_coe_compositeObj h2_bot h2_top, EReal.toReal_coe,
    EReal.toReal_coe, innerₗ_apply_apply, real_inner_comm] at hsub
  set u : EuclideanSpace ℝ (Fin m) := A.toEuclideanLin (x₂ - x₁)
  set r : EuclideanSpace ℝ (Fin m) := A.toEuclideanLin x₁ - b
  set δ : EuclideanSpace ℝ (Fin m) := v₂ - v₁
  have hsum' := eq_neg_of_add_eq_zero_left (by rw [← hsum]; abel :
    gF + (Aᵀ.toEuclideanLin v₁ + ρ • Aᵀ.toEuclideanLin r) = 0)
  have hg_eq : ⟪gF, x₂ - x₁⟫ = -⟪v₁, u⟫ - ρ * ⟪r, u⟫ := by
    rw [hsum', inner_neg_left, inner_add_left, real_inner_smul_left,
      real_inner_comm (x₂ - x₁), real_inner_comm (x₂ - x₁),
      inner_toEuclideanLin_transpose, inner_toEuclideanLin_transpose, real_inner_comm u,
      real_inner_comm u]; ring
  have hAx2 : A.toEuclideanLin x₂ - b = r + u := by simp only [r, u, map_sub]; abel
  have hcompl_eq : ρ / 2 * ‖u + ρ⁻¹ • δ‖ ^ 2 =
      ρ / 2 * ‖u‖ ^ 2 + ⟪δ, u⟫ + 1 / (2 * ρ) * ‖δ‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), mul_pow, real_inner_comm u δ]
    field_simp [hρ.ne']
  have hv2_inner : ⟪v₂, r + u⟫ = ⟪v₁, r⟫ + ⟪v₁, u⟫ + ⟪r, δ⟫ + ⟪δ, u⟫ := by
    rw [show v₂ = v₁ + δ by simp only [δ]; abel, inner_add_left, inner_add_right,
      inner_add_right, real_inner_comm δ r]; ring
  refine ⟨h1_bot, h1_top, h2_bot, h2_top, ?_⟩
  simp only [realAugLagrangian_apply, hAx2, norm_add_sq_real r u, hv2_inner]
  change -_ ≤ -(TauCeti.compositeObj f h x₁ + ⟪v₁, r⟫ + ρ / 2 * ‖r‖ ^ 2) - ⟪r, δ⟫ +
    1 / (2 * ρ) * ‖δ‖ ^ 2
  linarith [show 0 ≤ ρ / 2 * ‖u + ρ⁻¹ • δ‖ ^ 2 by positivity]

/-- Linear convergence contraction factor for BMM. -/
def bmmLinearRate {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (μ β ρ c_p c_d : ℝ) : ℝ :=
  min (1 - 2 * β ^ 2 / (μ * c_p)) (1 - 1 / (ρ * c_d)) /
    (5 * c_p * c_d * (1 / A.minPosSingularValue ^ 2 + ρ / μ))

/-- Definitional expansion of `bmmLinearRate`. -/
theorem bmmLinearRate_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (μ β ρ c_p c_d : ℝ) :
    bmmLinearRate A μ β ρ c_p c_d =
      min (1 - 2 * β ^ 2 / (μ * c_p)) (1 - 1 / (ρ * c_d)) /
        (5 * c_p * c_d * (1 / A.minPosSingularValue ^ 2 + ρ / μ)) := by rfl

/-- Linear convergence rate parameter for BMM-D. -/
def bmmdLinearRate {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (β ρ c_d : ℝ) : ℝ :=
  1 / (2 * c_d) * min (A.minPosSingularValue ^ 2 / β) (1 / ρ)

/-- Definitional expansion of `bmmdLinearRate`. -/
theorem bmmdLinearRate_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (β ρ c_d : ℝ) :
    bmmdLinearRate A β ρ c_d = 1 / (2 * c_d) * min (A.minPosSingularValue ^ 2 / β) (1 / ρ) := by rfl

variable {m n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {fHat : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {h : EuclideanSpace ℝ (Fin n) → EReal}
  {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
  {qRhoHat : ℕ → EuclideanSpace ℝ (Fin m) → ℝ} {μ β ρ c_p c_d : ℝ}
  {xStar : EuclideanSpace ℝ (Fin n)} {vStar : EuclideanSpace ℝ (Fin m)}
  {x : ℕ → EuclideanSpace ℝ (Fin n)} {v : ℕ → EuclideanSpace ℝ (Fin m)}

private lemma mu_le_beta_of_matrix_ne_zero (hA : A ≠ 0) (hsc : StrongConvexOn univ μ f)
    (hs : IsBetaSmooth β f) : μ ≤ β := by
  have ⟨_, j, _⟩ : ∃ i j, A i j ≠ 0 := by by_contra! h0; exact hA (Matrix.ext fun i j ↦ h0 i j)
  let e : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have he : e ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0)
    (by simpa [e] using congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u.ofLp j) h0)
  obtain ⟨_, hd, hlip⟩ := isBetaSmooth_iff.mp hs
  have hcs : ⟪gradient f e - gradient f 0, e - 0⟫ ≤ β * ‖e - 0‖ ^ 2 :=
    (real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right (hlip e 0) (norm_nonneg _)).trans_eq (by ring))
  exact le_of_mul_le_mul_right (((strongConvexOn_univ_iff_gradient_mono hd).mp hsc e 0).trans hcs)
    (by rw [sub_zero]; exact sq_pos_of_pos (norm_pos_iff.mpr he))

/-- Under `A ≠ 0`, `μ`-strong convexity, `β`-smoothness, `0 < ρ`, `2 β² / μ < c_p`, and
`1 / ρ < c_d`, `bmmLinearRate A μ β ρ c_p c_d` lies strictly in `(0, 1)`. -/
theorem bmmLinearRate_mem_Ioo (hA : A ≠ 0) (hμ : 0 < μ) (hsc : StrongConvexOn univ μ f)
    (hs : IsBetaSmooth β f) (hρ : 0 < ρ) (hcp : 2 * β ^ 2 / μ < c_p) (hcd : 1 / ρ < c_d) :
    bmmLinearRate A μ β ρ c_p c_d ∈ Ioo 0 1 := by
  have hβ := (isBetaSmooth_iff.mp hs).1; have hσ_pos := Matrix.minPosSingularValue_pos_iff.mpr hA
  have hcp_pos : 0 < c_p := lt_trans (by positivity) hcp
  have hcd_pos : 0 < c_d := lt_trans (by positivity) hcd
  have hcp_mul : 2 * β ^ 2 < μ * c_p := by linarith [(div_lt_iff₀ hμ).mp hcp]
  have hcd_mul : 1 < ρ * c_d := by linarith [(div_lt_iff₀ hρ).mp hcd]
  have hmin_pos : 0 < min (1 - 2 * β ^ 2 / (μ * c_p)) (1 - 1 / (ρ * c_d)) :=
    lt_min (sub_pos.mpr ((div_lt_one (by positivity)).mpr hcp_mul))
      (sub_pos.mpr ((div_lt_one (by positivity)).mpr hcd_mul))
  have hmin_lt1 : min (1 - 2 * β ^ 2 / (μ * c_p)) (1 - 1 / (ρ * c_d)) < 1 :=
    (min_le_left _ _).trans_lt (by linarith [show 0 < 2 * β ^ 2 / (μ * c_p) by positivity])
  have hμ_sq : μ ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ hμ.le (mu_le_beta_of_matrix_ne_zero hA hsc hs) 2
  have hden_gt1 : 1 < 5 * c_p * c_d * (1 / A.minPosSingularValue ^ 2 + ρ / μ) := by
    have hdiv_gt : 2 < c_p / μ := (lt_div_iff₀ hμ).mpr (by nlinarith only [hcp_mul, hμ_sq, hμ])
    have h1 : 1 < 5 * (c_p / μ) * (ρ * c_d) := by nlinarith only [hdiv_gt, hcd_mul]
    have h2 : 0 < 5 * c_p * c_d * (1 / A.minPosSingularValue ^ 2) := by positivity
    linarith [show 5 * c_p * c_d * (1 / A.minPosSingularValue ^ 2 + ρ / μ) =
      5 * c_p * c_d * (1 / A.minPosSingularValue ^ 2) + 5 * (c_p / μ) * (ρ * c_d) by ring]
  rw [mem_Ioo, bmmLinearRate_def]
  exact ⟨by positivity, (div_lt_one (lt_trans zero_lt_one hden_gt1)).mpr (hmin_lt1.trans hden_gt1)⟩

/-- Under `A ≠ 0`, `0 < β`, `0 < ρ`, and `0 < c_d`, `bmmdLinearRate A β ρ c_d` is strictly
positive. -/
theorem bmmdLinearRate_pos (hA : A ≠ 0) (hβ : 0 < β) (hρ : 0 < ρ) (hcd : 0 < c_d) :
    0 < bmmdLinearRate A β ρ c_d := by
  have hσ_pos := Matrix.minPosSingularValue_pos_iff.mpr hA; rw [bmmdLinearRate_def]; positivity

/-! ### 2. Shared helpers and Theorem 3.3 (Convergence of BMM) -/

private lemma hasFDerivAt_innerSL_grad {z : EuclideanSpace ℝ (Fin n)}
    (hd : DifferentiableAt ℝ f z) : HasFDerivAt f (innerSL ℝ (gradient f z)) z := by
  convert hd.hasGradientAt.hasFDerivAt using 1; ext y; simp

private lemma norm_add_sq_le_two_mul {d : ℕ} (a₁ a₂ : EuclideanSpace ℝ (Fin d)) :
    ‖a₁ + a₂‖ ^ 2 ≤ 2 * ‖a₁‖ ^ 2 + 2 * ‖a₂‖ ^ 2 := by
  linarith [norm_add_sq_real a₁ a₂, norm_sub_sq_real a₁ a₂, sq_nonneg ‖a₁ - a₂‖]

private lemma norm_add_sq_le_four_mul {d : ℕ} (a₁ a₂ a₃ a₄ : EuclideanSpace ℝ (Fin d)) :
    ‖a₁ + a₂ + a₃ + a₄‖ ^ 2 ≤ 4 * ‖a₁‖ ^ 2 + 4 * ‖a₂‖ ^ 2 + 4 * ‖a₃‖ ^ 2 + 4 * ‖a₄‖ ^ 2 := by
  have h12 := norm_add_sq_le_two_mul a₁ a₂; have h34 := norm_add_sq_le_two_mul a₃ a₄
  have hall := norm_add_sq_le_two_mul (a₁ + a₂) (a₃ + a₄)
  rw [show a₁ + a₂ + a₃ + a₄ = (a₁ + a₂) + (a₃ + a₄) by abel]; linarith

private lemma tendsto_norm_sub_zero_of_sq {α : Type*} [NormedAddCommGroup α] {u : ℕ → α} {c : α}
    (h : Tendsto (fun t ↦ ‖u t - c‖ ^ 2) atTop (𝓝 0)) : Tendsto u atTop (𝓝 c) := by
  have hs := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp h
  rw [Real.sqrt_zero] at hs
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (hs.congr fun t ↦ by
    simp only [Function.comp_apply, Real.sqrt_sq (norm_nonneg _)])

private lemma sum_Icc_one_eq_range (u : ℕ → ℝ) (K : ℕ) :
    ∑ t ∈ Finset.Icc 1 K, u t = ∑ j ∈ Finset.range K, u (j + 1) := by
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' u 0 K 1, zero_add]; rfl

private lemma nullProj_eq_zero_of_foc {g : EuclideanSpace ℝ (Fin n)}
    {vk r : EuclideanSpace ℝ (Fin m)}
    (hfoc : g + Aᵀ.toEuclideanLin vk + ρ • Aᵀ.toEuclideanLin r = 0) : nullProj A g = 0 := by
  have h0 := congrArg (nullProj A) hfoc
  simpa only [map_add, map_smul, nullProj_transpose_toEuclideanLin_apply, smul_zero, add_zero,
    map_zero] using h0

private lemma inner_dual_residual_of_foc {g xNext : EuclideanSpace ℝ (Fin n)}
    {vk : EuclideanSpace ℝ (Fin m)} (hxStar_feas : A.toEuclideanLin xStar = b)
    (hfoc : g + Aᵀ.toEuclideanLin vk + ρ • Aᵀ.toEuclideanLin (A.toEuclideanLin xNext - b) = 0) :
    ⟪vk, A.toEuclideanLin xNext - b⟫ =
      ⟪g, xStar - xNext⟫ - ρ * ‖A.toEuclideanLin xNext - b‖ ^ 2 := by
  rw [← hxStar_feas, ← map_sub, real_inner_comm (A.toEuclideanLin (xNext - xStar)),
    ← inner_toEuclideanLin_transpose]
  have heq : Aᵀ.toEuclideanLin vk =
      -(g + ρ • Aᵀ.toEuclideanLin (A.toEuclideanLin xNext - b)) :=
    eq_neg_of_add_eq_zero_left (by rw [← hfoc]; abel)
  rw [heq, inner_neg_right, inner_add_right, real_inner_smul_right,
    inner_toEuclideanLin_transpose, map_sub, hxStar_feas, real_inner_self_eq_norm_sq,
    show ⟪xNext - xStar, g⟫ = -⟪g, xStar - xNext⟫ by
      rw [real_inner_comm, ← inner_neg_right, neg_sub]]
  ring

private lemma dualModel_step_lagrangian_bound {qHat : EuclideanSpace ℝ (Fin m) → ℝ}
    {xNext : EuclideanSpace ℝ (Fin n)} {vk vNext : EuclideanSpace ℝ (Fin m)} (hρ : 0 ≤ ρ)
    (hp : ProblemAssumption f β h A b xStar) (hvStar : IsKKTMultiplier f h A xStar vStar)
    (hqHat : DualModelMMAssumption f h A b ρ xNext qHat)
    (hstep_d : IsBDADualStep qHat c_d vk vNext) (hcd : 0 ≤ c_d)
    (hxNext_bot : h xNext ≠ ⊥) (hxNext_top : h xNext ≠ ⊤) :
    TauCeti.compositeObj f h xStar - realAugLagrangian f h A b ρ xNext vNext ≤
      c_d / 2 * ‖vStar - vk‖ ^ 2 - c_d / 2 * ‖vStar - vNext‖ ^ 2 -
        c_d / 2 * ‖vNext - vk‖ ^ 2 := by
  obtain ⟨hxStar_feas, hxStar_bot, hxStar_top, _⟩ :=
    isPrimalOpt_iff.mp (problemAssumption_iff.mp hp).2.2.2.2.2
  obtain ⟨hq_conc, hq_ub, hq_lb⟩ := dualModelMMAssumption_iff.mp hqHat
  have hqg := isBDADualStep_quadratic_growth hq_conc hcd hstep_d vStar
  rw [norm_sub_rev vNext vStar] at hqg
  have h1 := hq_ub vNext
  rw [augLagrangian_eq_coe_realAugLagrangian hxNext_bot hxNext_top, EReal.coe_le_coe_iff] at h1
  have h2 := hq_lb vStar
  rw [hvStar.augDualFunc_eq hxStar_feas hρ,
    TauCeti.erealCompositeObj_eq_coe_compositeObj hxStar_bot hxStar_top,
    EReal.coe_le_coe_iff] at h2
  linarith

private lemma mem_subdifferential_add_gradient {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ univ f) (hd : Differentiable ℝ f) (hh_bot : ∀ z, h z ≠ ⊥)
    {z s : EuclideanSpace ℝ (Fin n)}
    (hs : s ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) h z) :
    gradient f z + s ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (TauCeti.erealCompositeObj f h) z := by
  obtain ⟨_, htop, _⟩ := (TauCeti.mem_subdifferential_iff _).mp hs
  have hs_le := (TauCeti.mem_subdifferential_iff_forall_toReal_add_le
    (innerₗ (EuclideanSpace ℝ (Fin n))) hh_bot htop).mp hs
  refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le
    (innerₗ (EuclideanSpace ℝ (Fin n))) (TauCeti.erealCompositeObj_ne_bot (f := f) hh_bot)
    (mt (TauCeti.erealCompositeObj_eq_top_iff (f := f)).mp htop)).mpr fun y hy ↦ ?_
  have hy_top : h y ≠ ⊤ := mt (TauCeti.erealCompositeObj_eq_top_iff (f := f)).mpr hy
  have hconv_f := hf.add_inner_le_of_hasFDerivAt (hasFDerivAt_innerSL_grad (hd z)) y
  have hsub_h := hs_le y hy_top
  rw [innerₗ_apply_apply, real_inner_comm] at hsub_h ⊢
  rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hh_bot z) htop,
    TauCeti.erealCompositeObj_eq_coe_compositeObj (hh_bot y) hy_top, EReal.toReal_coe,
    EReal.toReal_coe, TauCeti.compositeObj_def, TauCeti.compositeObj_def, inner_add_left]
  linarith

private lemma dual_iterates_sub_mem_range (hq_conc : ∀ k, ConcaveOn ℝ univ (qRhoHat k))
    (hcd : 0 < c_d) (hrange : ∀ k, DualSubgradInRangeAssumption A (qRhoHat k))
    (hdual : ∀ k, IsBDADualStep (qRhoHat k) c_d (v k) (v (k + 1)))
    (hv0 : vStar - v 0 ∈ LinearMap.range A.toEuclideanLin) (k : ℕ) :
    v k - vStar ∈ LinearMap.range A.toEuclideanLin := by
  induction k with
  | zero => simpa only [neg_sub] using (LinearMap.range A.toEuclideanLin).neg_mem hv0
  | succ j ih =>
    convert (LinearMap.range A.toEuclideanLin).add_mem
      (isBDADualStep_sub_mem_range (hq_conc j) hcd (hrange j) (hdual j)) ih using 1; abel

private lemma bregman_lb_of_isBetaSmooth (hf : ConvexOn ℝ univ f) (hs : IsBetaSmooth β f)
    (y z : EuclideanSpace ℝ (Fin n)) :
    1 / (2 * β) * ‖gradient f y - gradient f z‖ ^ 2 ≤ f z - f y - ⟪gradient f y, z - y⟫ := by
  obtain ⟨hβ, hd, _⟩ := isBetaSmooth_iff.mp hs
  set w : EuclideanSpace ℝ (Fin n) := z - β⁻¹ • (gradient f z - gradient f y)
  have hw_sub : w - z = -(β⁻¹ • (gradient f z - gradient f y)) := by simp only [w]; abel
  have hconv := hf.add_inner_le_of_hasFDerivAt (hasFDerivAt_innerSL_grad (hd y)) w
  have hsm := hs.hasLipschitzGrad.apply_le_add_inner_add_div_norm_sq z w
  rw [show w - y = (z - y) + (w - z) by abel, inner_add_right] at hconv
  have hnorm_w : β / 2 * ‖w - z‖ ^ 2 = 1 / (2 * β) * ‖gradient f y - gradient f z‖ ^ 2 := by
    rw [hw_sub, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hβ.le), mul_pow,
      norm_sub_rev]; field_simp [hβ.ne']
  have hinner_w : -⟪gradient f z, w - z⟫ + ⟪gradient f y, w - z⟫ =
      1 / β * ‖gradient f y - gradient f z‖ ^ 2 := by
    rw [show -⟪gradient f z, w - z⟫ + ⟪gradient f y, w - z⟫ =
        -⟪gradient f z - gradient f y, w - z⟫ by rw [inner_sub_left]; ring,
      hw_sub, inner_neg_right, neg_neg, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_sub_rev]; field_simp [hβ.ne']
  linarith [show 1 / β * ‖gradient f y - gradient f z‖ ^ 2 -
    1 / (2 * β) * ‖gradient f y - gradient f z‖ ^ 2 =
    1 / (2 * β) * ‖gradient f y - gradient f z‖ ^ 2 by field_simp [hβ.ne']; ring]

private lemma bmm_step_fundamental {xPrev xNext gHat s : EuclideanSpace ℝ (Fin n)}
    {vk vNext : EuclideanSpace ℝ (Fin m)} {k : ℕ} (hρ : 0 ≤ ρ)
    (hp : ProblemAssumption f β h A b xStar) (hvStar : IsKKTMultiplier f h A xStar vStar)
    (hqHat : DualModelMMAssumption f h A b ρ xNext (qRhoHat k))
    (hstep_d : IsBDADualStep (qRhoHat k) c_d vk vNext) (hcd : 0 < c_d)
    (hxNext_bot : h xNext ≠ ⊥) (hxNext_top : h xNext ≠ ⊤)
    (hs_sub : s ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) h xNext)
    (hfoc : gHat + s + c_p • (xNext - xPrev) + Aᵀ.toEuclideanLin vk +
      ρ • Aᵀ.toEuclideanLin (A.toEuclideanLin xNext - b) = 0) :
    (f xStar - f xNext - ⟪gHat, xStar - xNext⟫) +
        (ρ / 2 - 1 / (2 * c_d)) * ‖A.toEuclideanLin xNext - b‖ ^ 2 ≤
      pdWeightedNormSq c_p c_d xStar vStar xPrev vk -
        pdWeightedNormSq c_p c_d xStar vStar xNext vNext - c_p / 2 * ‖xNext - xPrev‖ ^ 2 := by
  obtain ⟨_, _, hh_prop, _, _, hopt⟩ := problemAssumption_iff.mp hp
  obtain ⟨hxStar_feas, _, hxStar_top, _⟩ := isPrimalOpt_iff.mp hopt
  have hdm := dualModel_step_lagrangian_bound hρ hp hvStar hqHat hstep_d hcd.le
    hxNext_bot hxNext_top
  have hAT := inner_dual_residual_of_foc hxStar_feas hfoc
  rw [inner_add_left, inner_add_left, real_inner_smul_left] at hAT
  have hsq_x := norm_add_sq_real (xStar - xNext) (xNext - xPrev)
  rw [show (xStar - xNext) + (xNext - xPrev) = xStar - xPrev by abel,
    real_inner_comm (xNext - xPrev)] at hsq_x
  have hcp_id : 2 * ⟪xNext - xPrev, xStar - xNext⟫ =
      ‖xStar - xPrev‖ ^ 2 - ‖xStar - xNext‖ ^ 2 - ‖xNext - xPrev‖ ^ 2 := by linarith
  have hamgm : ⟪vNext - vk, A.toEuclideanLin xNext - b⟫ ≤
      c_d / 2 * ‖vNext - vk‖ ^ 2 + 1 / (2 * c_d) * ‖A.toEuclideanLin xNext - b‖ ^ 2 := by
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * c_d)
    rw [show 2 * c_d * (c_d / 2 * ‖vNext - vk‖ ^ 2 +
        1 / (2 * c_d) * ‖A.toEuclideanLin xNext - b‖ ^ 2) =
      c_d ^ 2 * ‖vNext - vk‖ ^ 2 + ‖A.toEuclideanLin xNext - b‖ ^ 2 by field_simp [hcd.ne']]
    nlinarith only [real_inner_le_norm (vNext - vk) (A.toEuclideanLin xNext - b),
      sq_nonneg (c_d * ‖vNext - vk‖ - ‖A.toEuclideanLin xNext - b‖), hcd]
  have hv_split : ⟪vNext, A.toEuclideanLin xNext - b⟫ =
      ⟪vk, A.toEuclideanLin xNext - b⟫ + ⟪vNext - vk, A.toEuclideanLin xNext - b⟫ := by
    rw [← inner_add_left, add_sub_cancel]
  have hs_ineq := (TauCeti.mem_subdifferential_iff_forall_toReal_add_le
    (innerₗ (EuclideanSpace ℝ (Fin n))) hh_prop.ne_bot hxNext_top).mp hs_sub xStar hxStar_top
  rw [innerₗ_apply_apply, real_inner_comm] at hs_ineq
  rw [realAugLagrangian_apply, TauCeti.compositeObj_def, TauCeti.compositeObj_def] at hdm
  rw [pdWeightedNormSq_apply, pdWeightedNormSq_apply]
  linarith [congrArg (fun u ↦ c_p / 2 * u) hcp_id]

/-- One-step BMM Lyapunov descent inequality. -/
theorem bmm_lyapunov_step (hρ : 0 < ρ) (hp : ProblemAssumption f β h A b xStar)
    (hvStar : IsKKTMultiplier f h A xStar vStar)
    (hfHat : ∀ k, PrimalModelAssumption f (x k) (fHat k))
    (hqHat : ∀ k, DualModelMMAssumption f h A b ρ (x (k + 1)) (qRhoHat k))
    (hbmm : IsBMMSeq fHat h A b qRhoHat ρ c_p c_d x v) (hcd : 0 < c_d) (k : ℕ) :
    (c_p - β) / 2 * ‖x (k + 1) - x k‖ ^ 2 +
        (ρ / 2 - 1 / (2 * c_d)) * ‖A.toEuclideanLin (x (k + 1)) - b‖ ^ 2 ≤
      pdWeightedNormSq c_p c_d xStar vStar (x k) (v k) -
        pdWeightedNormSq c_p c_d xStar vStar (x (k + 1)) (v (k + 1)) := by
  obtain ⟨_, hs, hh_prop, _, hh_conv, _⟩ := problemAssumption_iff.mp hp
  obtain ⟨hstep_p, hstep_d⟩ := (isBMMSeq_iff.mp hbmm) k
  obtain ⟨hx1_bot, hx1_top, gHat, hgHat, s, hs_sub, hfoc⟩ := exists_subgrad_of_isBMMPrimalStep
    (primalModelAssumption_iff.mp (hfHat k)).1 hh_prop hh_conv hstep_p
  have hbase := bmm_step_fundamental hρ.le hp hvStar (hqHat k) hstep_d hcd hx1_bot hx1_top
    hs_sub hfoc
  have hub := primalModel_smooth_upper_bound hs (hfHat k) (x (k + 1))
  have hminor := (primalModelAssumption_iff.mp (hfHat k)).2.2 xStar
  have hsub := (TauCeti.mem_subdifferential_coe_iff _ (fHat k)).mp hgHat xStar
  rw [innerₗ_apply_apply, real_inner_comm] at hsub
  linarith

/-- Sublinear convergence of BMM. -/
theorem thm_BMM_sublinear (hp : ProblemAssumption f β h A b xStar)
    (hslater : HasSlaterQualification h A b)
    (hfHat : ∀ k, PrimalModelAssumption f (x k) (fHat k))
    (hqHat : ∀ k, DualModelMMAssumption f h A b ρ (x (k + 1)) (qRhoHat k))
    (hbmm : IsBMMSeq fHat h A b qRhoHat ρ c_p c_d x v)
    (hρ : 0 < ρ) (hcp : β < c_p) (hcd : 1 / ρ < c_d) :
    ∃ g_F : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ k, 1 ≤ k →
        g_F k ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (TauCeti.erealCompositeObj f h) (x k)) ∧
      Tendsto (fun k ↦ nullProj A (g_F k)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ A.toEuclideanLin (x k)) atTop (𝓝 b) ∧
      IsBigO atTop
        (fun k : ℕ ↦ (1 / (k : ℝ)) * ∑ t ∈ Finset.Icc 1 k, ‖nullProj A (g_F t)‖ ^ 2)
        (fun k : ℕ ↦ 1 / (k : ℝ)) ∧
      IsLittleO atTop (runningMinFromOne fun t ↦ ‖nullProj A (g_F t)‖ ^ 2)
        (fun k : ℕ ↦ 1 / (k : ℝ)) ∧
      IsBigO atTop
        (fun k : ℕ ↦ (1 / (k : ℝ)) * ∑ t ∈ Finset.Icc 1 k, ‖A.toEuclideanLin (x t) - b‖ ^ 2)
        (fun k : ℕ ↦ 1 / (k : ℝ)) ∧
      IsLittleO atTop (runningMinFromOne fun t ↦ ‖A.toEuclideanLin (x t) - b‖ ^ 2)
        (fun k : ℕ ↦ 1 / (k : ℝ)) ∧
      IsLittleO atTop (runningMin fun t ↦ ‖A.toEuclideanLin (x t) - b‖ ^ 2)
        (fun k : ℕ ↦ 1 / (k : ℝ)) ∧
      (∀ g₀ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (TauCeti.erealCompositeObj f h) (x 0),
        let g' : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ if k = 0 then g₀ else g_F k
        (∀ k, g' k ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (TauCeti.erealCompositeObj f h) (x k)) ∧
        IsLittleO atTop (runningMin fun t ↦ ‖nullProj A (g' t)‖ ^ 2)
          (fun k : ℕ ↦ 1 / (k : ℝ))) := by
  classical
  obtain ⟨hf_conv, hs, hh_prop, _, hh_conv, _⟩ := problemAssumption_iff.mp hp
  obtain ⟨hβ, hf_diff, _⟩ := isBetaSmooth_iff.mp hs
  obtain ⟨vStar, hvStar⟩ := exists_isKKTMultiplier_of_slater hp hslater
  have hcp_pos : 0 < c_p := hβ.trans hcp; have hcd_pos : 0 < c_d := lt_trans (by positivity) hcd
  have hstep_data : ∀ j : ℕ, ∃ s : EuclideanSpace ℝ (Fin n),
      s ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) h (x (j + 1)) ∧
      ‖nullProj A (gradient f (x (j + 1)) + s)‖ ≤ (β + c_p) * ‖x (j + 1) - x j‖ := fun j ↦ by
    obtain ⟨_, _, gHat, hgHat, s, hs_sub, hfoc⟩ := exists_subgrad_of_isBMMPrimalStep
      (primalModelAssumption_iff.mp (hfHat j)).1 hh_prop hh_conv ((isBMMSeq_iff.mp hbmm) j).1
    refine ⟨s, hs_sub, ?_⟩
    have hp_foc : nullProj A (gHat + s) = -(c_p • nullProj A (x (j + 1) - x j)) := by
      have h0 := congrArg (nullProj A) hfoc
      rw [map_add, map_add, map_add, map_smul, map_smul, nullProj_transpose_toEuclideanLin_apply,
        nullProj_transpose_toEuclideanLin_apply, smul_zero, add_zero, add_zero, map_zero] at h0
      exact eq_neg_of_add_eq_zero_left h0
    have hsplit : nullProj A (gradient f (x (j + 1)) + s) =
        nullProj A (gradient f (x (j + 1)) - gHat) + nullProj A (gHat + s) := by
      rw [← map_add]; congr 1; abel
    have hnorm1 : ‖nullProj A (gradient f (x (j + 1)) - gHat)‖ ≤ β * ‖x (j + 1) - x j‖ :=
      (norm_nullProj_apply_le A _).trans
        (by rw [norm_sub_rev]; exact primalModel_subgrad_error_bound hs (hfHat j) _ _ hgHat)
    have hnorm2 : ‖nullProj A (gHat + s)‖ ≤ c_p * ‖x (j + 1) - x j‖ := by
      rw [hp_foc, norm_neg, norm_smul, Real.norm_of_nonneg hcp_pos.le]
      exact mul_le_mul_of_nonneg_left (norm_nullProj_apply_le A _) hcp_pos.le
    calc
      ‖nullProj A (gradient f (x (j + 1)) + s)‖
        ≤ ‖nullProj A (gradient f (x (j + 1)) - gHat)‖ + ‖nullProj A (gHat + s)‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ (β + c_p) * ‖x (j + 1) - x j‖ := by linarith
  choose s hs_sub hs_bound using hstep_data
  let g_F : ℕ → EuclideanSpace ℝ (Fin n) := fun | 0 => 0 | j + 1 => gradient f (x (j + 1)) + s j
  have hg_sub : ∀ k, 1 ≤ k → g_F k ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (TauCeti.erealCompositeObj f h) (x k) := fun k hk ↦ by
    cases k with
    | zero => omega
    | succ j => exact mem_subdifferential_add_gradient hf_conv hf_diff hh_prop.ne_bot (hs_sub j)
  have hc_x : 0 < (c_p - β) / 2 := by linarith
  have hc_Ax : 0 < ρ / 2 - 1 / (2 * c_d) := by
    have hmul := (div_lt_iff₀ hρ).mp hcd
    linarith [(div_lt_div_iff₀ (by positivity : 0 < 2 * c_d) (by norm_num : (0 : ℝ) < 2)).mpr
      (by linarith : 1 * 2 < ρ * (2 * c_d))]
  let V : ℕ → ℝ := fun k ↦ pdWeightedNormSq c_p c_d xStar vStar (x k) (v k)
  have hV_nonneg : ∀ k, 0 ≤ V k := fun k ↦
    pdWeightedNormSq_nonneg hcp_pos.le hcd_pos.le xStar vStar (x k) (v k)
  have htele : ∀ K : ℕ, ∑ j ∈ Finset.range K,
      ((c_p - β) / 2 * ‖x (j + 1) - x j‖ ^ 2 +
        (ρ / 2 - 1 / (2 * c_d)) * ‖A.toEuclideanLin (x (j + 1)) - b‖ ^ 2) ≤ V 0 - V K := fun K ↦
    Nat.rec (by simp) (fun j ih ↦ by
      rw [Finset.sum_range_succ]
      linarith [bmm_lyapunov_step hρ hp hvStar hfHat hqHat hbmm hcd_pos j]) K
  have hsum_P : ∀ K : ℕ, 1 ≤ K → (∑ t ∈ Finset.Icc 1 K, ‖nullProj A (g_F t)‖ ^ 2) ≤
      2 * (β + c_p) ^ 2 / (c_p - β) * V 0 := fun K _ ↦ by
    have hP_le : ∑ t ∈ Finset.Icc 1 K, ‖nullProj A (g_F t)‖ ^ 2 ≤
        (β + c_p) ^ 2 * ∑ j ∈ Finset.range K, ‖x (j + 1) - x j‖ ^ 2 := by
      rw [sum_Icc_one_eq_range, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦
        (pow_le_pow_left₀ (norm_nonneg _) (hs_bound j) 2).trans_eq (mul_pow _ _ 2)
    have htele_x : (c_p - β) / 2 * ∑ j ∈ Finset.range K, ‖x (j + 1) - x j‖ ^ 2 ≤ V 0 := by
      rw [Finset.mul_sum]
      have hsub_le := Finset.sum_le_sum (s := Finset.range K) fun j _ ↦
        le_add_of_nonneg_right (a := (c_p - β) / 2 * ‖x (j + 1) - x j‖ ^ 2)
          (by positivity : 0 ≤ (ρ / 2 - 1 / (2 * c_d)) * ‖A.toEuclideanLin (x (j + 1)) - b‖ ^ 2)
      linarith [htele K, hV_nonneg K]
    have hdiv := (le_div_iff₀ hc_x).mpr (by linarith :
      (∑ j ∈ Finset.range K, ‖x (j + 1) - x j‖ ^ 2) * ((c_p - β) / 2) ≤ V 0)
    have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ (β + c_p) ^ 2)
    refine hP_le.trans (hmul.trans_eq ?_); field_simp [hc_x.ne']
  have hsum_Ax : ∀ K : ℕ, 1 ≤ K → (∑ t ∈ Finset.Icc 1 K, ‖A.toEuclideanLin (x t) - b‖ ^ 2) ≤
      V 0 / (ρ / 2 - 1 / (2 * c_d)) := fun K _ ↦ by
    rw [sum_Icc_one_eq_range, le_div_iff₀ hc_Ax, mul_comm, Finset.mul_sum]
    have hsub_le := Finset.sum_le_sum (s := Finset.range K) fun j _ ↦
      le_add_of_nonneg_left (a := (ρ / 2 - 1 / (2 * c_d)) * ‖A.toEuclideanLin (x (j + 1)) - b‖ ^ 2)
        (by positivity : 0 ≤ (c_p - β) / 2 * ‖x (j + 1) - x j‖ ^ 2)
    linarith [htele K, hV_nonneg K]
  obtain ⟨_, htend_P_sq, _, hbigO_P, _, hlo1_P⟩ :=
    summable_nonneg_rates (fun t _ ↦ sq_nonneg _) hsum_P
  obtain ⟨_, htend_Ax_sq, _, hbigO_Ax, _, hlo1_Ax⟩ :=
    summable_nonneg_rates (fun t _ ↦ sq_nonneg _) hsum_Ax
  refine ⟨g_F, hg_sub, tendsto_norm_sub_zero_of_sq (by simpa using htend_P_sq),
    tendsto_norm_sub_zero_of_sq htend_Ax_sq, hbigO_P, hlo1_P, hbigO_Ax, hlo1_Ax,
    isLittleO_runningMin_of_runningMinFromOne (fun _ ↦ sq_nonneg _) hlo1_Ax, ?_⟩
  intro g₀ hg₀ g'
  have hg'_sub : ∀ k, g' k ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (TauCeti.erealCompositeObj f h) (x k) := fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk0
    · simpa [g'] using hg₀
    · simpa [g', hk0] using hg_sub k (Nat.one_le_iff_ne_zero.mpr hk0)
  have h1_eq : runningMinFromOne (fun t ↦ ‖nullProj A (g' t)‖ ^ 2) =
      runningMinFromOne (fun t ↦ ‖nullProj A (g_F t)‖ ^ 2) := by
    ext k
    by_cases hk : 1 ≤ k
    · rw [runningMinFromOne_of_le _ hk, runningMinFromOne_of_le _ hk]
      refine le_antisymm (Finset.le_inf' _ _ fun t ht ↦ ?_) (Finset.le_inf' _ _ fun t ht ↦ ?_)
      · have ht0 : t ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp ht).1
        exact (Finset.inf'_le (fun u ↦ ‖nullProj A (g' u)‖ ^ 2) ht).trans_eq
          (by simp only [g', ite_eq_right ht0])
      · have ht0 : t ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp ht).1
        exact (Finset.inf'_le (fun u ↦ ‖nullProj A (g_F u)‖ ^ 2) ht).trans_eq
          (by simp only [g', ite_eq_right ht0])
    · have hk0 : k = 0 := Nat.lt_one_iff.mp (not_le.mp hk); simp [hk0]
  exact ⟨hg'_sub, isLittleO_runningMin_of_runningMinFromOne (fun _ ↦ sq_nonneg _) (h1_eq ▸ hlo1_P)⟩

private lemma bmm_linear_coeff_bounds {σ : ℝ} (hμ : 0 < μ) (hβ : 0 < β) (hμ_β : μ ≤ β)
    (hσ : 0 < σ) (hρ : 0 < ρ) (hcp : 2 * β ^ 2 / μ < c_p) (hcd : 1 / ρ < c_d) :
    let α := min (1 - 2 * β ^ 2 / (μ * c_p)) (1 - 1 / (ρ * c_d)) /
      (5 * c_p * c_d * (1 / σ ^ 2 + ρ / μ))
    α * (2 * β ^ 2 * c_d / σ ^ 2 + c_p) ≤ μ / 4 ∧
      α * (2 * β ^ 2 * c_d / σ ^ 2 + 2 * c_p ^ 2 * c_d / σ ^ 2 + c_p) ≤ c_p / 2 - β ^ 2 / μ ∧
      α * (2 * ρ ^ 2 * c_d) ≤ ρ / 2 - 1 / (2 * c_d) := by
  intro α
  have hcp_pos : 0 < c_p := lt_trans (by positivity) hcp
  have hcd_pos : 0 < c_d := lt_trans (by positivity) hcd
  have hcp_mul : 2 * β ^ 2 < μ * c_p := by linarith [(div_lt_iff₀ hμ).mp hcp]
  have hcd_mul : 1 < ρ * c_d := by linarith [(div_lt_iff₀ hρ).mp hcd]
  have hμ_sq : μ ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ hμ.le hμ_β 2
  have hcp_gt : 2 * μ < c_p := by nlinarith only [hcp_mul, hμ_sq, hμ]
  have h5 : 0 < 5 * c_p * c_d * (1 / σ ^ 2 + ρ / μ) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have hl : min (1 - 2 * β ^ 2 / (μ * c_p)) (1 - 1 / (ρ * c_d)) ≤ 1 :=
      (min_le_left _ _).trans (by linarith [show 0 < 2 * β ^ 2 / (μ * c_p) by positivity])
    have h1 : 2 * β ^ 2 * c_d / σ ^ 2 ≤ c_p * c_d * (μ / σ ^ 2) := by
      rw [show 2 * β ^ 2 * c_d / σ ^ 2 = (2 * β ^ 2) * (c_d / σ ^ 2) by ring,
        show c_p * c_d * (μ / σ ^ 2) = (μ * c_p) * (c_d / σ ^ 2) by ring]
      exact mul_le_mul_of_nonneg_right hcp_mul.le (by positivity)
    have h2 : c_p ≤ c_p * (ρ * c_d) := le_mul_of_one_le_right hcp_pos.le hcd_mul.le
    have h3 : 0 ≤ 1 / 4 * c_p * c_d * (μ / σ ^ 2) + 1 / 4 * c_p * c_d * ρ := by positivity
    have hscale : 5 / 4 * c_p * c_d * (μ / σ ^ 2 + ρ) =
        μ / 4 * (5 * c_p * c_d * (1 / σ ^ 2 + ρ / μ)) := by field_simp [hμ.ne']
    dsimp only [α]; rw [div_mul_eq_mul_div, div_le_iff₀ h5]
    exact (mul_le_mul_of_nonneg_right hl (by positivity)).trans (by linarith)
  · have h4β : 4 * β ^ 2 ≤ c_p ^ 2 := by
      have h1 : 4 * β ^ 4 ≤ β ^ 2 * c_p ^ 2 :=
        by nlinarith only [hcp_mul, hμ_sq, hβ, hμ, hcp_pos]
      nlinarith only [h1, hβ]
    have hbd : (2 * β ^ 2 * c_d / σ ^ 2 + 2 * c_p ^ 2 * c_d / σ ^ 2 + c_p) / c_p ≤
        5 * c_p * c_d * (1 / σ ^ 2 + ρ / μ) / 2 := by
      have hb1 : 2 * β ^ 2 * c_d / σ ^ 2 / c_p ≤ 1 / 2 * c_p * c_d * (1 / σ ^ 2) := by
        rw [show 2 * β ^ 2 * c_d / σ ^ 2 / c_p = (4 * β ^ 2) * (c_d / (2 * σ ^ 2 * c_p)) by
          field_simp [hσ.ne', hcp_pos.ne']; ring,
          show 1 / 2 * c_p * c_d * (1 / σ ^ 2) = c_p ^ 2 * (c_d / (2 * σ ^ 2 * c_p)) by
          field_simp [hσ.ne', hcp_pos.ne']]
        exact mul_le_mul_of_nonneg_right h4β (by positivity)
      have hb2 : 2 * c_p ^ 2 * c_d / σ ^ 2 / c_p = 2 * c_p * c_d * (1 / σ ^ 2) := by
        field_simp [hσ.ne', hcp_pos.ne']
      have hb3 : c_p / c_p ≤ 5 / 2 * c_p * c_d * (ρ / μ) := by
        have hdiv : 2 < c_p / μ := (lt_div_iff₀ hμ).mpr hcp_gt
        rw [div_self hcp_pos.ne',
          show 5 / 2 * c_p * c_d * (ρ / μ) = 5 / 2 * (c_p / μ) * (ρ * c_d) by ring]
        nlinarith only [hdiv, hcd_mul]
      rw [add_div, add_div]; linarith
    have hmul := mul_le_mul_of_nonneg_left hbd (div_pos (sub_pos.mpr hcp_mul) hμ).le
    rw [show (μ * c_p - 2 * β ^ 2) / μ *
        ((2 * β ^ 2 * c_d / σ ^ 2 + 2 * c_p ^ 2 * c_d / σ ^ 2 + c_p) / c_p) =
        (1 - 2 * β ^ 2 / (μ * c_p)) *
          (2 * β ^ 2 * c_d / σ ^ 2 + 2 * c_p ^ 2 * c_d / σ ^ 2 + c_p) by
        field_simp [hμ.ne', hcp_pos.ne'],
      show (μ * c_p - 2 * β ^ 2) / μ * (5 * c_p * c_d * (1 / σ ^ 2 + ρ / μ) / 2) =
        (c_p / 2 - β ^ 2 / μ) * (5 * c_p * c_d * (1 / σ ^ 2 + ρ / μ)) by
        field_simp [hμ.ne']] at hmul
    dsimp only [α]; rw [div_mul_eq_mul_div, div_le_iff₀ h5]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans hmul
  · have hbd : 2 * ρ * c_d ≤ 5 / 2 * c_p * c_d * (1 / σ ^ 2 + ρ / μ) := by
      have hdiv : 2 < c_p / μ := (lt_div_iff₀ hμ).mpr hcp_gt
      have h1 : 2 * ρ ≤ 5 / 2 * (c_p / μ) * ρ := by nlinarith only [hdiv, hρ]
      have h2 : 0 ≤ 5 / 2 * c_p * c_d * (1 / σ ^ 2) := by positivity
      linarith [mul_le_mul_of_nonneg_right h1 hcd_pos.le,
        show 5 / 2 * c_p * c_d * (1 / σ ^ 2 + ρ / μ) =
          5 / 2 * c_p * c_d * (1 / σ ^ 2) + 5 / 2 * (c_p / μ) * ρ * c_d by ring]
    have hmul := mul_le_mul_of_nonneg_left hbd (div_pos (sub_pos.mpr hcd_mul) hcd_pos).le
    rw [show (ρ * c_d - 1) / c_d * (2 * ρ * c_d) = (1 - 1 / (ρ * c_d)) * (2 * ρ ^ 2 * c_d) by
        field_simp [hρ.ne', hcd_pos.ne'],
      show (ρ * c_d - 1) / c_d * (5 / 2 * c_p * c_d * (1 / σ ^ 2 + ρ / μ)) =
        (ρ / 2 - 1 / (2 * c_d)) * (5 * c_p * c_d * (1 / σ ^ 2 + ρ / μ)) by
        field_simp [hcd_pos.ne']] at hmul
    dsimp only [α]; rw [div_mul_eq_mul_div, div_le_iff₀ h5]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans hmul

/-- Linear convergence of BMM when `h = 0` and `A ≠ 0`. -/
theorem thm_BMM_linear (hA : A ≠ 0) (hμ : 0 < μ) (hsc : StrongConvexOn univ μ f)
    (hp : ProblemAssumption f β 0 A b xStar)
    (hfHat : ∀ k, PrimalModelAssumption f (x k) (fHat k))
    (hqHat : ∀ k, DualModelMMAssumption f 0 A b ρ (x (k + 1)) (qRhoHat k))
    (hrange : ∀ k, DualSubgradInRangeAssumption A (qRhoHat k))
    (hbmm : IsBMMSeq fHat 0 A b qRhoHat ρ c_p c_d x v)
    (hρ : 0 < ρ) (hcp : 2 * β ^ 2 / μ < c_p) (hcd : 1 / ρ < c_d) :
    bmmLinearRate A μ β ρ c_p c_d ∈ Ioo 0 1 ∧
      (∃ vStar : EuclideanSpace ℝ (Fin m), IsKKTMultiplier f 0 A xStar vStar ∧
        vStar - v 0 ∈ LinearMap.range A.toEuclideanLin) ∧
      ∀ vStar : EuclideanSpace ℝ (Fin m), IsKKTMultiplier f 0 A xStar vStar →
        vStar - v 0 ∈ LinearMap.range A.toEuclideanLin →
        ∀ k : ℕ, pdWeightedNormSq c_p c_d xStar vStar (x (k + 1)) (v (k + 1)) ≤
            (1 - bmmLinearRate A μ β ρ c_p c_d) *
              pdWeightedNormSq c_p c_d xStar vStar (x k) (v k) ∧
          pdWeightedNormSq c_p c_d xStar vStar (x k) (v k) ≤
            (1 - bmmLinearRate A μ β ρ c_p c_d) ^ k *
              pdWeightedNormSq c_p c_d xStar vStar (x 0) (v 0) := by
  obtain ⟨hf_conv, hs, _, _, _, hopt⟩ := problemAssumption_iff.mp hp
  obtain ⟨hβ, hf_diff, hgrad_lip⟩ := isBetaSmooth_iff.mp hs
  obtain ⟨hxStar_feas, -, -, -⟩ := isPrimalOpt_iff.mp hopt
  have hrate_mem := bmmLinearRate_mem_Ioo hA hμ hsc hs hρ hcp hcd
  refine ⟨hrate_mem, lemma_vstar_in_range_of_forall_ne_top hp (fun _ ↦ EReal.zero_ne_top) (v 0),
    fun vStar hvStar hv0 ↦ ?_⟩
  have hσ_pos := Matrix.minPosSingularValue_pos_iff.mpr hA
  have hcp_pos : 0 < c_p := lt_trans (by positivity) hcp
  have hcd_pos : 0 < c_d := lt_trans (by positivity) hcd
  obtain ⟨hc1, hc2, hc3⟩ := bmm_linear_coeff_bounds hμ hβ (mu_le_beta_of_matrix_ne_zero hA hsc hs)
    hσ_pos hρ hcp hcd
  have hone_step : ∀ j : ℕ, pdWeightedNormSq c_p c_d xStar vStar (x (j + 1)) (v (j + 1)) ≤
      (1 - bmmLinearRate A μ β ρ c_p c_d) *
        pdWeightedNormSq c_p c_d xStar vStar (x j) (v j) := fun j ↦ by
    obtain ⟨hstep_p, hstep_d⟩ := (isBMMSeq_iff.mp hbmm) j
    obtain ⟨gHat, hgHat, hfoc⟩ := exists_subgrad_of_isBMMPrimalStep_zero_h
      (primalModelAssumption_iff.mp (hfHat j)).1 hstep_p
    have h0_sub : (0 : EuclideanSpace ℝ (Fin n)) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (0 : EuclideanSpace ℝ (Fin n) → EReal) (x (j + 1)) := by
      rw [TauCeti.mem_subdifferential_iff]
      exact ⟨EReal.zero_ne_bot, EReal.zero_ne_top, fun _ ↦ by simp⟩
    have hbase := bmm_step_fundamental hρ.le hp hvStar (hqHat j) hstep_d hcd_pos
      EReal.zero_ne_bot EReal.zero_ne_top h0_sub (by rw [add_zero]; exact hfoc)
    have hsc_x := hsc.add_inner_add_half_le_of_hasFDerivAt
      (hasFDerivAt_innerSL_grad (hf_diff (x (j + 1)))) xStar
    have herr := primalModel_subgrad_error_bound hs (hfHat j) (x (j + 1)) gHat hgHat
    have hgrad_err : -(β ^ 2 / μ * ‖x (j + 1) - x j‖ ^ 2) - μ / 4 * ‖xStar - x (j + 1)‖ ^ 2 ≤
        ⟪gradient f (x (j + 1)) - gHat, xStar - x (j + 1)⟫ := by
      have hcs := real_inner_le_norm (gHat - gradient f (x (j + 1))) (xStar - x (j + 1))
      rw [show gHat - gradient f (x (j + 1)) = -(gradient f (x (j + 1)) - gHat) by abel,
        inner_neg_left, norm_neg] at hcs
      have herr_sq : ‖gradient f (x (j + 1)) - gHat‖ ^ 2 ≤ β ^ 2 * ‖x (j + 1) - x j‖ ^ 2 := by
        rw [norm_sub_rev]
        exact (pow_le_pow_left₀ (norm_nonneg _) herr 2).trans_eq (mul_pow _ _ 2)
      have hmul : -(β ^ 2 * ‖x (j + 1) - x j‖ ^ 2) - μ ^ 2 / 4 * ‖xStar - x (j + 1)‖ ^ 2 ≤
          μ * ⟪gradient f (x (j + 1)) - gHat, xStar - x (j + 1)⟫ := by
        nlinarith only [hcs, sq_nonneg (‖gradient f (x (j + 1)) - gHat‖ -
          μ / 2 * ‖xStar - x (j + 1)‖), herr_sq, hμ]
      refine le_of_mul_le_mul_left ?_ hμ
      exact hmul.trans_eq' (by field_simp [hμ.ne'])
    have hlyap : μ / 4 * ‖xStar - x (j + 1)‖ ^ 2 +
        (c_p / 2 - β ^ 2 / μ) * ‖x (j + 1) - x j‖ ^ 2 +
        (ρ / 2 - 1 / (2 * c_d)) * ‖A.toEuclideanLin (x (j + 1)) - b‖ ^ 2 ≤
        pdWeightedNormSq c_p c_d xStar vStar (x j) (v j) -
          pdWeightedNormSq c_p c_d xStar vStar (x (j + 1)) (v (j + 1)) := by
      have hsplit : ⟪gradient f (x (j + 1)) - gHat, xStar - x (j + 1)⟫ =
          ⟪gradient f (x (j + 1)), xStar - x (j + 1)⟫ - ⟪gHat, xStar - x (j + 1)⟫ :=
        inner_sub_left (gradient f (x (j + 1))) gHat (xStar - x (j + 1))
      linarith
    have hvj_range := dual_iterates_sub_mem_range
      (fun t ↦ (dualModelMMAssumption_iff.mp (hqHat t)).1) hcd_pos hrange
      (fun t ↦ ((isBMMSeq_iff.mp hbmm) t).2) hv0 j
    have hAx_range : A.toEuclideanLin (x (j + 1)) - b ∈ LinearMap.range A.toEuclideanLin :=
      ⟨x (j + 1) - xStar, by rw [map_sub, hxStar_feas]⟩
    have hAT_eq : Aᵀ.toEuclideanLin (v j - vStar) =
        (gradient f xStar - gradient f (x (j + 1))) + (gradient f (x (j + 1)) - gHat) +
          (-(c_p • (x (j + 1) - x j))) +
          (-(ρ • Aᵀ.toEuclideanLin (A.toEuclideanLin (x (j + 1)) - b))) := by
      rw [map_sub, eq_neg_of_add_eq_zero_right hfoc,
        eq_neg_of_add_eq_zero_right (hvStar.gradient_add_eq_zero hf_conv hf_diff)]; abel
    have hmp_eq : v j - vStar =
        Aᵀ.toEuclideanLin.moorePenroseInverse (gradient f xStar - gradient f (x (j + 1))) +
          Aᵀ.toEuclideanLin.moorePenroseInverse (gradient f (x (j + 1)) - gHat) +
          Aᵀ.toEuclideanLin.moorePenroseInverse (-(c_p • (x (j + 1) - x j))) +
          -(ρ • (A.toEuclideanLin (x (j + 1)) - b)) := by
      have h_last : Aᵀ.toEuclideanLin.moorePenroseInverse
          (-(ρ • Aᵀ.toEuclideanLin (A.toEuclideanLin (x (j + 1)) - b))) =
          -(ρ • (A.toEuclideanLin (x (j + 1)) - b)) := by
        rw [map_neg, map_smul,
          Matrix.moorePenroseInverse_transpose_apply_of_mem_range hAx_range]
      rw [← Matrix.moorePenroseInverse_transpose_apply_of_mem_range hvj_range, hAT_eq,
        map_add, map_add, map_add, h_last]
    have hv_sq : ‖vStar - v j‖ ^ 2 ≤
        4 * β ^ 2 / A.minPosSingularValue ^ 2 * ‖xStar - x (j + 1)‖ ^ 2 +
          4 * (β ^ 2 + c_p ^ 2) / A.minPosSingularValue ^ 2 * ‖x (j + 1) - x j‖ ^ 2 +
          4 * ρ ^ 2 * ‖A.toEuclideanLin (x (j + 1)) - b‖ ^ 2 := by
      have h4 := norm_add_sq_le_four_mul
        (Aᵀ.toEuclideanLin.moorePenroseInverse (gradient f xStar - gradient f (x (j + 1))))
        (Aᵀ.toEuclideanLin.moorePenroseInverse (gradient f (x (j + 1)) - gHat))
        (Aᵀ.toEuclideanLin.moorePenroseInverse (-(c_p • (x (j + 1) - x j))))
        (-(ρ • (A.toEuclideanLin (x (j + 1)) - b)))
      have hinv : (A.minPosSingularValue)⁻¹ ^ 2 = 1 / A.minPosSingularValue ^ 2 := by ring
      have hmp1 := (Matrix.norm_moorePenroseInverse_transpose_apply_le A
        (gradient f xStar - gradient f (x (j + 1)))).trans
        (mul_le_mul_of_nonneg_left (hgrad_lip xStar (x (j + 1))) (by positivity))
      have hmp2 : ‖Aᵀ.toEuclideanLin.moorePenroseInverse
          (gradient f (x (j + 1)) - gHat)‖ ≤
          A.minPosSingularValue⁻¹ * (β * ‖x (j + 1) - x j‖) :=
        (Matrix.norm_moorePenroseInverse_transpose_apply_le A _).trans
          (mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact herr) (by positivity))
      have hmp3 := (Matrix.norm_moorePenroseInverse_transpose_apply_le A
        (-(c_p • (x (j + 1) - x j)))).trans_eq
        (by rw [norm_neg, norm_smul, Real.norm_of_nonneg hcp_pos.le])
      have hsq1 : ‖Aᵀ.toEuclideanLin.moorePenroseInverse (gradient f xStar -
          gradient f (x (j + 1)))‖ ^ 2 ≤
          1 / A.minPosSingularValue ^ 2 * β ^ 2 * ‖xStar - x (j + 1)‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) hmp1 2).trans_eq (by rw [mul_pow, mul_pow, hinv]; ring)
      have hsq2 : ‖Aᵀ.toEuclideanLin.moorePenroseInverse (gradient f (x (j + 1)) - gHat)‖ ^ 2 ≤
          1 / A.minPosSingularValue ^ 2 * β ^ 2 * ‖x (j + 1) - x j‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) hmp2 2).trans_eq (by rw [mul_pow, mul_pow, hinv]; ring)
      have hsq3 : ‖Aᵀ.toEuclideanLin.moorePenroseInverse (-(c_p • (x (j + 1) - x j)))‖ ^ 2 ≤
          1 / A.minPosSingularValue ^ 2 * c_p ^ 2 * ‖x (j + 1) - x j‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) hmp3 2).trans_eq (by rw [mul_pow, mul_pow, hinv]; ring)
      have hsq4 : ‖-(ρ • (A.toEuclideanLin (x (j + 1)) - b))‖ ^ 2 =
          ρ ^ 2 * ‖A.toEuclideanLin (x (j + 1)) - b‖ ^ 2 := by
        rw [norm_neg, norm_smul, Real.norm_of_nonneg hρ.le, mul_pow]
      rw [norm_sub_rev vStar (v j), hmp_eq]
      have h4' : ‖Aᵀ.toEuclideanLin.moorePenroseInverse
          (gradient f xStar - gradient f (x (j + 1))) +
          Aᵀ.toEuclideanLin.moorePenroseInverse (gradient f (x (j + 1)) - gHat) +
          Aᵀ.toEuclideanLin.moorePenroseInverse (-(c_p • (x (j + 1) - x j))) +
          -(ρ • (A.toEuclideanLin (x (j + 1)) - b))‖ ^ 2 ≤
          4 * (1 / A.minPosSingularValue ^ 2 * β ^ 2 * ‖xStar - x (j + 1)‖ ^ 2) +
          4 * (1 / A.minPosSingularValue ^ 2 * β ^ 2 * ‖x (j + 1) - x j‖ ^ 2) +
          4 * (1 / A.minPosSingularValue ^ 2 * c_p ^ 2 * ‖x (j + 1) - x j‖ ^ 2) +
          4 * (ρ ^ 2 * ‖A.toEuclideanLin (x (j + 1)) - b‖ ^ 2) := by linarith
      exact h4'.trans_eq (by ring)
    have htri := norm_add_sq_le_two_mul (xStar - x (j + 1)) (x (j + 1) - x j)
    rw [show (xStar - x (j + 1)) + (x (j + 1) - x j) = xStar - x j by abel] at htri
    have h1 := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ c_p / 2)
    have h2 := mul_le_mul_of_nonneg_left hv_sq (by positivity : 0 ≤ c_d / 2)
    have hpd_le : pdWeightedNormSq c_p c_d xStar vStar (x j) (v j) ≤
        (2 * β ^ 2 * c_d / A.minPosSingularValue ^ 2 + c_p) * ‖xStar - x (j + 1)‖ ^ 2 +
          (2 * β ^ 2 * c_d / A.minPosSingularValue ^ 2 +
            2 * c_p ^ 2 * c_d / A.minPosSingularValue ^ 2 + c_p) * ‖x (j + 1) - x j‖ ^ 2 +
          (2 * ρ ^ 2 * c_d) * ‖A.toEuclideanLin (x (j + 1)) - b‖ ^ 2 := by
      rw [pdWeightedNormSq_apply]
      have h2_eq : c_d / 2 * (4 * β ^ 2 / A.minPosSingularValue ^ 2 * ‖xStar - x (j + 1)‖ ^ 2 +
          4 * (β ^ 2 + c_p ^ 2) / A.minPosSingularValue ^ 2 * ‖x (j + 1) - x j‖ ^ 2 +
          4 * ρ ^ 2 * ‖A.toEuclideanLin (x (j + 1)) - b‖ ^ 2) =
          (2 * β ^ 2 * c_d / A.minPosSingularValue ^ 2) * ‖xStar - x (j + 1)‖ ^ 2 +
          (2 * β ^ 2 * c_d / A.minPosSingularValue ^ 2 +
            2 * c_p ^ 2 * c_d / A.minPosSingularValue ^ 2) * ‖x (j + 1) - x j‖ ^ 2 +
          (2 * ρ ^ 2 * c_d) * ‖A.toEuclideanLin (x (j + 1)) - b‖ ^ 2 := by ring
      linarith
    rw [← bmmLinearRate_def] at hc1 hc2 hc3
    have h_a := mul_le_mul_of_nonneg_right hc1 (sq_nonneg ‖xStar - x (j + 1)‖)
    have h_b := mul_le_mul_of_nonneg_right hc2 (sq_nonneg ‖x (j + 1) - x j‖)
    have h_c := mul_le_mul_of_nonneg_right hc3 (sq_nonneg ‖A.toEuclideanLin (x (j + 1)) - b‖)
    linarith [mul_le_mul_of_nonneg_left hpd_le hrate_mem.1.le]
  exact fun k ↦ ⟨hone_step k, Nat.rec (by simp) (fun j ih ↦ (hone_step j).trans
    ((mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hrate_mem.2.le)).trans_eq
      (by rw [pow_succ' _ j, mul_assoc]))) k⟩

omit μ in
/-- **Theorem 3.3 (Convergence of BMM).** Combined sublinear convergence for
composite objectives and linear primal-dual convergence when `h = 0` and `A ≠ 0`. -/
theorem thm_BMM (hp : ProblemAssumption f β h A b xStar)
    (hslater : HasSlaterQualification h A b)
    (hfHat : ∀ k, PrimalModelAssumption f (x k) (fHat k))
    (hqHat : ∀ k, DualModelMMAssumption f h A b ρ (x (k + 1)) (qRhoHat k))
    (hbmm : IsBMMSeq fHat h A b qRhoHat ρ c_p c_d x v)
    (hρ : 0 < ρ) (hcp : β < c_p) (hcd : 1 / ρ < c_d) :
    (∃ g_F : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ k, 1 ≤ k →
        g_F k ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (TauCeti.erealCompositeObj f h) (x k)) ∧
      Tendsto (fun k ↦ nullProj A (g_F k)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ A.toEuclideanLin (x k)) atTop (𝓝 b) ∧
      IsBigO atTop
        (fun k : ℕ ↦ (1 / (k : ℝ)) * ∑ t ∈ Finset.Icc 1 k, ‖nullProj A (g_F t)‖ ^ 2)
        (fun k : ℕ ↦ 1 / (k : ℝ)) ∧
      IsLittleO atTop (runningMinFromOne fun t ↦ ‖nullProj A (g_F t)‖ ^ 2)
        (fun k : ℕ ↦ 1 / (k : ℝ)) ∧
      IsBigO atTop
        (fun k : ℕ ↦ (1 / (k : ℝ)) * ∑ t ∈ Finset.Icc 1 k, ‖A.toEuclideanLin (x t) - b‖ ^ 2)
        (fun k : ℕ ↦ 1 / (k : ℝ)) ∧
      IsLittleO atTop (runningMinFromOne fun t ↦ ‖A.toEuclideanLin (x t) - b‖ ^ 2)
        (fun k : ℕ ↦ 1 / (k : ℝ)) ∧
      IsLittleO atTop (runningMin fun t ↦ ‖A.toEuclideanLin (x t) - b‖ ^ 2)
        (fun k : ℕ ↦ 1 / (k : ℝ)) ∧
      (∀ g₀ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (TauCeti.erealCompositeObj f h) (x 0),
        let g' : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ if k = 0 then g₀ else g_F k
        (∀ k, g' k ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (TauCeti.erealCompositeObj f h) (x k)) ∧
        IsLittleO atTop (runningMin fun t ↦ ‖nullProj A (g' t)‖ ^ 2)
          (fun k : ℕ ↦ 1 / (k : ℝ)))) ∧
    (∀ {μ : ℝ}, h = 0 → A ≠ 0 → 0 < μ → StrongConvexOn univ μ f → 2 * β ^ 2 / μ < c_p →
      (∀ k, DualSubgradInRangeAssumption A (qRhoHat k)) →
      bmmLinearRate A μ β ρ c_p c_d ∈ Ioo 0 1 ∧
      (∃ vStar : EuclideanSpace ℝ (Fin m), IsKKTMultiplier f h A xStar vStar ∧
        vStar - v 0 ∈ LinearMap.range A.toEuclideanLin) ∧
      ∀ vStar : EuclideanSpace ℝ (Fin m), IsKKTMultiplier f h A xStar vStar →
        vStar - v 0 ∈ LinearMap.range A.toEuclideanLin →
        ∀ k : ℕ, pdWeightedNormSq c_p c_d xStar vStar (x (k + 1)) (v (k + 1)) ≤
            (1 - bmmLinearRate A μ β ρ c_p c_d) *
              pdWeightedNormSq c_p c_d xStar vStar (x k) (v k) ∧
          pdWeightedNormSq c_p c_d xStar vStar (x k) (v k) ≤
            (1 - bmmLinearRate A μ β ρ c_p c_d) ^ k *
              pdWeightedNormSq c_p c_d xStar vStar (x 0) (v 0)) := by
  refine ⟨thm_BMM_sublinear hp hslater hfHat hqHat hbmm hρ hcp hcd, ?_⟩
  rintro μ rfl hA hμ hsc hcp2 hrange
  exact thm_BMM_linear hA hμ hsc hp hfHat hqHat hrange hbmm hρ hcp2 hcd

/-! ### 3. Theorem 3.4 (Convergence of BMM-D) -/

/-- One-step BMM-D Lyapunov descent inequality. -/
theorem bmmd_lyapunov_step (hρ : 0 < ρ) (hcd : 1 / ρ ≤ c_d)
    (hp : ProblemAssumption f β h A b xStar) (hvStar : IsKKTMultiplier f h A xStar vStar)
    (hqHat : ∀ k, DualModelMMAssumption f h A b ρ (x (k + 1)) (qRhoHat k))
    (hbmmd : IsBMMDSeq f h A b qRhoHat ρ c_d x v) (k : ℕ) :
    ∃ g_F ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (TauCeti.erealCompositeObj f h) (x (k + 2)),
      nullProj A g_F = 0 ∧
      (TauCeti.compositeObj f h xStar - TauCeti.compositeObj f h (x (k + 2)) -
          ⟪g_F, xStar - x (k + 2)⟫) +
          ρ / 2 * ‖A.toEuclideanLin (x (k + 2)) - b‖ ^ 2 ≤
        c_d / 2 * ‖vStar - v k‖ ^ 2 - c_d / 2 * ‖vStar - v (k + 1)‖ ^ 2 := by
  obtain ⟨hf_conv, _, hh_prop, _, hh_conv, hopt⟩ := problemAssumption_iff.mp hp
  obtain ⟨hxStar_feas, -, -, -⟩ := isPrimalOpt_iff.mp hopt
  have hcd_pos : 0 < c_d := lt_of_lt_of_le (by positivity) hcd
  have hcd_ge_inv : 1 / (2 * ρ) ≤ c_d / 2 := by linarith [show 1 / (2 * ρ) = (1 / ρ) / 2 by ring]
  obtain ⟨hstep_p1, hstep_d⟩ := (isBMMDSeq_iff.mp hbmmd) k
  obtain ⟨hstep_p2, _⟩ := (isBMMDSeq_iff.mp hbmmd) (k + 1)
  obtain ⟨hx1_bot, hx1_top, _, _, hdesc⟩ :=
    neg_augLagrangian_step_descent hρ hf_conv hh_prop hh_conv hstep_p1 hstep_p2
  have hdm := dualModel_step_lagrangian_bound hρ.le hp hvStar (hqHat k) hstep_d hcd_pos.le
    hx1_bot hx1_top
  obtain ⟨_, _, g_F, hg_F, hfoc2⟩ :=
    exists_subgrad_of_isMMPrimalStep hf_conv hh_prop hh_conv hstep_p2
  refine ⟨g_F, hg_F, nullProj_eq_zero_of_foc hfoc2, ?_⟩
  have hinner_v := inner_dual_residual_of_foc hxStar_feas hfoc2
  have hdiff_v : 1 / (2 * ρ) * ‖v (k + 1) - v k‖ ^ 2 ≤ c_d / 2 * ‖v (k + 1) - v k‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hcd_ge_inv (sq_nonneg _)
  have hlag_shift : realAugLagrangian f h A b ρ (x (k + 1)) (v k) +
      ⟪A.toEuclideanLin (x (k + 1)) - b, v (k + 1) - v k⟫ =
      realAugLagrangian f h A b ρ (x (k + 1)) (v (k + 1)) := by
    rw [realAugLagrangian_apply, realAugLagrangian_apply,
      real_inner_comm (v (k + 1) - v k), inner_sub_left]; ring
  rw [realAugLagrangian_apply] at hdesc
  linarith

/-- Sublinear convergence of BMM-D. -/
theorem thm_BMM_D_sublinear (hp : ProblemAssumption f β h A b xStar)
    (hslater : HasSlaterQualification h A b)
    (hqHat : ∀ k, DualModelMMAssumption f h A b ρ (x (k + 1)) (qRhoHat k))
    (hbmmd : IsBMMDSeq f h A b qRhoHat ρ c_d x v) (hρ : 0 < ρ) (hcd : 1 / ρ ≤ c_d) :
    ∃ g_F : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ k, 1 ≤ k →
        g_F k ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (TauCeti.erealCompositeObj f h) (x k) ∧ nullProj A (g_F k) = 0) ∧
      Tendsto (fun k ↦ A.toEuclideanLin (x k)) atTop (𝓝 b) ∧
      IsBigO atTop
        (fun k : ℕ ↦ (1 / (k : ℝ)) * ∑ t ∈ Finset.Icc 1 k, ‖A.toEuclideanLin (x t) - b‖ ^ 2)
        (fun k : ℕ ↦ 1 / (k : ℝ)) ∧
      IsLittleO atTop (runningMinFromOne fun t ↦ ‖A.toEuclideanLin (x t) - b‖ ^ 2)
        (fun k : ℕ ↦ 1 / (k : ℝ)) ∧
      IsLittleO atTop (runningMin fun t ↦ ‖A.toEuclideanLin (x t) - b‖ ^ 2)
        (fun k : ℕ ↦ 1 / (k : ℝ)) := by
  classical
  obtain ⟨hf_conv, _, hh_prop, _, hh_conv, hopt⟩ := problemAssumption_iff.mp hp
  obtain ⟨_, hxStar_bot, hxStar_top, _⟩ := isPrimalOpt_iff.mp hopt
  obtain ⟨vStar, hvStar⟩ := exists_isKKTMultiplier_of_slater hp hslater
  have hstep1 : ∃ g₁ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (TauCeti.erealCompositeObj f h) (x 1), nullProj A g₁ = 0 := by
    obtain ⟨_, _, g₁, hg₁, hfoc1⟩ := exists_subgrad_of_isMMPrimalStep hf_conv hh_prop hh_conv
      ((isBMMDSeq_iff.mp hbmmd) 0).1
    exact ⟨g₁, hg₁, nullProj_eq_zero_of_foc hfoc1⟩
  choose g₁ hg₁ hnull₁ using hstep1
  choose g_tail hg_tail hnull_tail hdesc_tail using
    fun k ↦ bmmd_lyapunov_step hρ hcd hp hvStar hqHat hbmmd k
  let g_F : ℕ → EuclideanSpace ℝ (Fin n) := fun | 0 => 0 | 1 => g₁ | j + 2 => g_tail j
  have hg_all : ∀ k, 1 ≤ k → g_F k ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (TauCeti.erealCompositeObj f h) (x k) ∧ nullProj A (g_F k) = 0 := fun k hk ↦ by
    rcases k with _ | _ | j
    · omega
    · exact ⟨hg₁, hnull₁⟩
    · exact ⟨hg_tail j, hnull_tail j⟩
  have hstep_Ax : ∀ k : ℕ, ρ / 2 * ‖A.toEuclideanLin (x (k + 2)) - b‖ ^ 2 ≤
      c_d / 2 * ‖vStar - v k‖ ^ 2 - c_d / 2 * ‖vStar - v (k + 1)‖ ^ 2 := fun k ↦ by
    have hx2_top := TauCeti.ne_top_of_mem_subdifferential _ (hg_tail k)
    have hx2_h_top : h (x (k + 2)) ≠ ⊤ :=
      mt (TauCeti.erealCompositeObj_eq_top_iff (f := f)).mpr hx2_top
    have hsub := (TauCeti.mem_subdifferential_iff_forall_toReal_add_le
      (innerₗ (EuclideanSpace ℝ (Fin n))) (TauCeti.erealCompositeObj_ne_bot (f := f) hh_prop.ne_bot)
      hx2_top).mp (hg_tail k) xStar
      (mt (TauCeti.erealCompositeObj_eq_top_iff (f := f)).mp hxStar_top)
    rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hh_prop.ne_bot _) hx2_h_top,
      TauCeti.erealCompositeObj_eq_coe_compositeObj hxStar_bot hxStar_top,
      EReal.toReal_coe, EReal.toReal_coe, innerₗ_apply_apply, real_inner_comm] at hsub
    linarith [hdesc_tail k]
  have htele : ∀ K : ℕ, ρ / 2 * ∑ k ∈ Finset.range K, ‖A.toEuclideanLin (x (k + 2)) - b‖ ^ 2 ≤
      c_d / 2 * ‖vStar - v 0‖ ^ 2 - c_d / 2 * ‖vStar - v K‖ ^ 2 := fun K ↦
    Nat.rec (by simp) (fun j ih ↦ by rw [Finset.sum_range_succ, mul_add]; linarith [hstep_Ax j]) K
  have hsum_Ax : ∀ K : ℕ, 1 ≤ K →
      (∑ t ∈ Finset.Icc 1 K, ‖A.toEuclideanLin (x t) - b‖ ^ 2) ≤
        ‖A.toEuclideanLin (x 1) - b‖ ^ 2 + (c_d / ρ) * ‖vStar - v 0‖ ^ 2 := fun K hK ↦ by
    have hsplit : ∑ t ∈ Finset.Icc 1 K, ‖A.toEuclideanLin (x t) - b‖ ^ 2 =
        ‖A.toEuclideanLin (x 1) - b‖ ^ 2 +
          ∑ k ∈ Finset.range (K - 1), ‖A.toEuclideanLin (x (k + 2)) - b‖ ^ 2 := by
      have hK_eq : K = (K - 1) + 1 := (Nat.sub_add_cancel hK).symm
      rw [sum_Icc_one_eq_range]
      conv_lhs =>
        rw [hK_eq, Finset.sum_range_succ' (fun j ↦ ‖A.toEuclideanLin (x (j + 1)) - b‖ ^ 2)]
      rw [zero_add, add_comm]
    have hcd_pos : 0 < c_d := lt_of_lt_of_le (by positivity) hcd
    have hbd : (∑ k ∈ Finset.range (K - 1), ‖A.toEuclideanLin (x (k + 2)) - b‖ ^ 2) * (ρ / 2) ≤
        c_d / 2 * ‖vStar - v 0‖ ^ 2 := by
      linarith [htele (K - 1), show 0 ≤ c_d / 2 * ‖vStar - v (K - 1)‖ ^ 2 by positivity]
    have hdiv : ∑ k ∈ Finset.range (K - 1), ‖A.toEuclideanLin (x (k + 2)) - b‖ ^ 2 ≤
        c_d / ρ * ‖vStar - v 0‖ ^ 2 :=
      ((le_div_iff₀ (half_pos hρ)).mpr hbd).trans_eq (by field_simp [hρ.ne'])
    linarith
  obtain ⟨_, htend_Ax_sq, _, hbigO_Ax, _, hlo1_Ax⟩ :=
    summable_nonneg_rates (fun t _ ↦ sq_nonneg _) hsum_Ax
  exact ⟨g_F, hg_all, tendsto_norm_sub_zero_of_sq htend_Ax_sq, hbigO_Ax, hlo1_Ax,
    isLittleO_runningMin_of_runningMinFromOne (fun _ ↦ sq_nonneg _) hlo1_Ax⟩

/-- Linear convergence of BMM-D when `h = 0` and `A ≠ 0`. -/
theorem thm_BMM_D_linear (hA : A ≠ 0) (hp : ProblemAssumption f β 0 A b xStar)
    (hqHat : ∀ k, DualModelMMAssumption f 0 A b ρ (x (k + 1)) (qRhoHat k))
    (hrange : ∀ k, DualSubgradInRangeAssumption A (qRhoHat k))
    (hbmmd : IsBMMDSeq f 0 A b qRhoHat ρ c_d x v) (hρ : 0 < ρ) (hcd : 1 / ρ ≤ c_d) :
    0 < bmmdLinearRate A β ρ c_d ∧
      (∃ vStar : EuclideanSpace ℝ (Fin m), IsKKTMultiplier f 0 A xStar vStar ∧
        vStar - v 0 ∈ LinearMap.range A.toEuclideanLin) ∧
      ∀ vStar : EuclideanSpace ℝ (Fin m), IsKKTMultiplier f 0 A xStar vStar →
        vStar - v 0 ∈ LinearMap.range A.toEuclideanLin →
        ∀ k : ℕ, ‖v k - vStar‖ ^ 2 ≤
            1 / (1 + bmmdLinearRate A β ρ c_d) ^ k * ‖v 0 - vStar‖ ^ 2 ∧
          ‖gradient f (x (k + 1)) - gradient f xStar‖ ^ 2 ≤
            β / (ρ * (1 + bmmdLinearRate A β ρ c_d) ^ ((k : ℤ) - 1)) * ‖v 0 - vStar‖ ^ 2 ∧
          ‖A.toEuclideanLin (x (k + 1)) - b‖ ^ 2 ≤
            1 / (1 + bmmdLinearRate A β ρ c_d) ^ ((k : ℤ) - 1) *
              (1 / ρ ^ 2) * ‖v 0 - vStar‖ ^ 2 := by
  obtain ⟨hf_conv, hs, _, _, _, hopt⟩ := problemAssumption_iff.mp hp
  obtain ⟨hβ, hf_diff, _⟩ := isBetaSmooth_iff.mp hs
  obtain ⟨hxStar_feas, -, -, -⟩ := isPrimalOpt_iff.mp hopt
  have hcd_pos : 0 < c_d := lt_of_lt_of_le (by positivity) hcd
  have hrate_pos := bmmdLinearRate_pos hA hβ hρ hcd_pos
  refine ⟨hrate_pos, lemma_vstar_in_range_of_forall_ne_top hp (fun _ ↦ EReal.zero_ne_top) (v 0),
    fun vStar hvStar hv0 ↦ ?_⟩
  set α : ℝ := bmmdLinearRate A β ρ c_d; have h1α_pos : 0 < 1 + α := by linarith
  have hσ_pos := Matrix.minPosSingularValue_pos_iff.mpr hA
  have hv_step : ∀ j : ℕ, (1 + α) * ‖v (j + 1) - vStar‖ ^ 2 ≤ ‖v j - vStar‖ ^ 2 := fun j ↦ by
    obtain ⟨g_F, hg_F, _, hdesc⟩ := bmmd_lyapunov_step hρ hcd hp hvStar hqHat hbmmd j
    have hF0 : TauCeti.erealCompositeObj f (0 : EuclideanSpace ℝ (Fin n) → EReal) =
        fun z ↦ (f z : EReal) := by ext z; exact TauCeti.erealCompositeObj_zero_right f z
    rw [hF0, mem_subdifferential_coe_iff_eq_gradient hf_conv (hf_diff (x (j + 2)))] at hg_F
    rw [hg_F, TauCeti.compositeObj_zero_right, TauCeti.compositeObj_zero_right] at hdesc
    have hbr := bregman_lb_of_isBetaSmooth hf_conv hs (x (j + 2)) xStar
    have h1k : 1 / (2 * β) * ‖gradient f (x (j + 2)) - gradient f xStar‖ ^ 2 +
        ρ / 2 * ‖A.toEuclideanLin (x (j + 2)) - b‖ ^ 2 ≤
        c_d / 2 * ‖vStar - v j‖ ^ 2 - c_d / 2 * ‖vStar - v (j + 1)‖ ^ 2 := by linarith
    have hvj1_range := dual_iterates_sub_mem_range
      (fun t ↦ (dualModelMMAssumption_iff.mp (hqHat t)).1) hcd_pos hrange
      (fun t ↦ ((isBMMDSeq_iff.mp hbmmd) t).2) hv0 (j + 1)
    have hAx_range : A.toEuclideanLin (x (j + 2)) - b ∈ LinearMap.range A.toEuclideanLin :=
      ⟨x (j + 2) - xStar, by rw [map_sub, hxStar_feas]⟩
    have hfoc2 := exists_subgrad_of_isMMPrimalStep_zero_h hf_conv hf_diff
      ((isBMMDSeq_iff.mp hbmmd) (j + 1)).1
    have hAT_eq : Aᵀ.toEuclideanLin (v (j + 1) - vStar) =
        (gradient f xStar - gradient f (x (j + 2))) -
          ρ • Aᵀ.toEuclideanLin (A.toEuclideanLin (x (j + 2)) - b) := by
      rw [map_sub, eq_neg_of_add_eq_zero_right (hvStar.gradient_add_eq_zero hf_conv hf_diff)]
      have hvp : Aᵀ.toEuclideanLin (v (j + 1)) =
          -(gradient f (x (j + 2)) + ρ • Aᵀ.toEuclideanLin (A.toEuclideanLin (x (j + 2)) - b)) :=
        eq_neg_of_add_eq_zero_left (by rw [← hfoc2]; abel)
      rw [hvp]; abel
    have hmp_eq : v (j + 1) - vStar =
        Aᵀ.toEuclideanLin.moorePenroseInverse (gradient f xStar - gradient f (x (j + 2))) +
          -(ρ • (A.toEuclideanLin (x (j + 2)) - b)) := by
      rw [← Matrix.moorePenroseInverse_transpose_apply_of_mem_range hvj1_range, hAT_eq,
        sub_eq_add_neg, map_add, map_neg, map_smul,
        Matrix.moorePenroseInverse_transpose_apply_of_mem_range hAx_range]
    have hvj1_sq : c_d / 2 * ‖v (j + 1) - vStar‖ ^ 2 ≤
        c_d / A.minPosSingularValue ^ 2 * ‖gradient f (x (j + 2)) - gradient f xStar‖ ^ 2 +
          c_d * ρ ^ 2 * ‖A.toEuclideanLin (x (j + 2)) - b‖ ^ 2 := by
      have h2 := norm_add_sq_le_two_mul
        (Aᵀ.toEuclideanLin.moorePenroseInverse (gradient f xStar - gradient f (x (j + 2))))
        (-(ρ • (A.toEuclideanLin (x (j + 2)) - b)))
      have hsq1 := (pow_le_pow_left₀ (norm_nonneg _)
        (Matrix.norm_moorePenroseInverse_transpose_apply_le A _) 2).trans_eq (by
          rw [mul_pow, norm_sub_rev (gradient f xStar) (gradient f (x (j + 2))),
            show (A.minPosSingularValue)⁻¹ ^ 2 = 1 / A.minPosSingularValue ^ 2 by ring])
      have hsq2 : ‖-(ρ • (A.toEuclideanLin (x (j + 2)) - b))‖ ^ 2 =
          ρ ^ 2 * ‖A.toEuclideanLin (x (j + 2)) - b‖ ^ 2 := by
        rw [norm_neg, norm_smul, Real.norm_of_nonneg hρ.le, mul_pow]
      rw [← hmp_eq] at h2
      have hmul := mul_le_mul_of_nonneg_left (by linarith : ‖v (j + 1) - vStar‖ ^ 2 ≤
        2 * (1 / A.minPosSingularValue ^ 2 * ‖gradient f (x (j + 2)) - gradient f xStar‖ ^ 2) +
          2 * (ρ ^ 2 * ‖A.toEuclideanLin (x (j + 2)) - b‖ ^ 2)) (by positivity : 0 ≤ c_d / 2)
      linarith [show c_d / 2 *
          (2 * (1 / A.minPosSingularValue ^ 2 * ‖gradient f (x (j + 2)) - gradient f xStar‖ ^ 2) +
            2 * (ρ ^ 2 * ‖A.toEuclideanLin (x (j + 2)) - b‖ ^ 2)) =
          c_d / A.minPosSingularValue ^ 2 * ‖gradient f (x (j + 2)) - gradient f xStar‖ ^ 2 +
            c_d * ρ ^ 2 * ‖A.toEuclideanLin (x (j + 2)) - b‖ ^ 2 by ring]
    have ha1 : α * (c_d / A.minPosSingularValue ^ 2) ≤ 1 / (2 * β) := by
      have hmin : α ≤ 1 / (2 * c_d) * (A.minPosSingularValue ^ 2 / β) := by
        dsimp only [α]; rw [bmmdLinearRate_def]
        exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      exact (mul_le_mul_of_nonneg_right hmin (by positivity)).trans_eq
        (by field_simp [hσ_pos.ne', hcd_pos.ne', hβ.ne'])
    have ha2 : α * (c_d * ρ ^ 2) ≤ ρ / 2 := by
      have hmin : α ≤ 1 / (2 * c_d) * (1 / ρ) := by
        dsimp only [α]; rw [bmmdLinearRate_def]
        exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      exact (mul_le_mul_of_nonneg_right hmin (by positivity)).trans_eq
        (by field_simp [hcd_pos.ne', hρ.ne'])
    have hα_bd : α * (c_d / 2 * ‖v (j + 1) - vStar‖ ^ 2) ≤
        1 / (2 * β) * ‖gradient f (x (j + 2)) - gradient f xStar‖ ^ 2 +
          ρ / 2 * ‖A.toEuclideanLin (x (j + 2)) - b‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right ha1
        (sq_nonneg ‖gradient f (x (j + 2)) - gradient f xStar‖)
      have h2 := mul_le_mul_of_nonneg_right ha2
        (sq_nonneg ‖A.toEuclideanLin (x (j + 2)) - b‖)
      have hmul := mul_le_mul_of_nonneg_left hvj1_sq hrate_pos.le
      rw [mul_add, ← mul_assoc, ← mul_assoc] at hmul
      linarith
    rw [norm_sub_rev vStar (v j), norm_sub_rev vStar (v (j + 1))] at h1k
    exact le_of_mul_le_mul_left (by linarith) (half_pos hcd_pos)
  have hv_rate : ∀ k : ℕ, ‖v k - vStar‖ ^ 2 ≤ 1 / (1 + α) ^ k * ‖v 0 - vStar‖ ^ 2 := fun k ↦ by
    have hpow : (1 + α) ^ k * ‖v k - vStar‖ ^ 2 ≤ ‖v 0 - vStar‖ ^ 2 :=
      Nat.rec (by simp) (fun j ih ↦ (by rw [pow_succ, mul_assoc]; exact
        (mul_le_mul_of_nonneg_left (hv_step j) (pow_nonneg h1α_pos.le j)).trans ih)) k
    rw [one_div_mul_eq_div, le_div_iff₀ (pow_pos h1α_pos k), mul_comm]; exact hpow
  intro k
  have hfoc := exists_subgrad_of_isMMPrimalStep_zero_h hf_conv hf_diff
    ((isBMMDSeq_iff.mp hbmmd) k).1
  have hsum_k : gradient f (x (k + 1)) =
      -(Aᵀ.toEuclideanLin (v k) + ρ • Aᵀ.toEuclideanLin (A.toEuclideanLin (x (k + 1)) - b)) :=
    eq_neg_of_add_eq_zero_left (by rw [← hfoc]; abel)
  have hsum_star : gradient f xStar = -Aᵀ.toEuclideanLin vStar :=
    eq_neg_of_add_eq_zero_left (hvStar.gradient_add_eq_zero hf_conv hf_diff)
  have hgrad_diff : gradient f (x (k + 1)) - gradient f xStar =
      -(Aᵀ.toEuclideanLin (v k - vStar)) -
        ρ • Aᵀ.toEuclideanLin (A.toEuclideanLin (x (k + 1)) - b) := by
    rw [hsum_k, hsum_star, map_sub Aᵀ.toEuclideanLin (v k) vStar]; abel
  have hid : ⟪gradient f (x (k + 1)) - gradient f xStar, x (k + 1) - xStar⟫ +
      ρ * ‖A.toEuclideanLin (x (k + 1)) - b‖ ^ 2 =
      -⟪v k - vStar, A.toEuclideanLin (x (k + 1)) - b⟫ := by
    have h1 : ⟪Aᵀ.toEuclideanLin (v k - vStar), x (k + 1) - xStar⟫ =
        ⟪v k - vStar, A.toEuclideanLin (x (k + 1)) - b⟫ := by
      rw [real_inner_comm, inner_toEuclideanLin_transpose, real_inner_comm, map_sub, hxStar_feas]
    have h2 : ⟪Aᵀ.toEuclideanLin (A.toEuclideanLin (x (k + 1)) - b), x (k + 1) - xStar⟫ =
        ‖A.toEuclideanLin (x (k + 1)) - b‖ ^ 2 := by
      rw [real_inner_comm, inner_toEuclideanLin_transpose, map_sub, hxStar_feas,
        real_inner_self_eq_norm_sq]
    rw [hgrad_diff, inner_sub_left, inner_neg_left, real_inner_smul_left, h1, h2]
    ring
  have hcoco : ‖gradient f (x (k + 1)) - gradient f xStar‖ ^ 2 ≤
      β * ⟪gradient f (x (k + 1)) - gradient f xStar, x (k + 1) - xStar⟫ := by
    have hc := hs.hasLipschitzGrad.norm_grad_sub_sq_le_mul_inner hf_conv xStar (x (k + 1))
    have hin : ⟪x (k + 1) - xStar, gradient f (x (k + 1)) - gradient f xStar⟫ =
        ⟪gradient f (x (k + 1)) - gradient f xStar, x (k + 1) - xStar⟫ :=
      real_inner_comm _ _
    have hnsq : ‖gradient f xStar - gradient f (x (k + 1))‖ ^ 2 =
        ‖gradient f (x (k + 1)) - gradient f xStar‖ ^ 2 := by rw [norm_sub_rev]
    linarith
  have hcs := real_inner_le_norm (-(v k - vStar)) (A.toEuclideanLin (x (k + 1)) - b)
  rw [inner_neg_left, norm_neg] at hcs
  have hzpow : 1 / (1 + α) ^ k ≤ 1 / (1 + α) ^ ((k : ℤ) - 1) :=
    one_div_le_one_div_of_le (zpow_pos h1α_pos _)
      (((zpow_le_zpow_iff_right₀ (by linarith : 1 < 1 + α)).mpr (by omega)).trans_eq
        (zpow_natCast (1 + α) k))
  have hfeas_v : ‖A.toEuclideanLin (x (k + 1)) - b‖ ^ 2 ≤ 1 / ρ ^ 2 * ‖v k - vStar‖ ^ 2 := by
    have hnonneg : 0 ≤ ⟪gradient f (x (k + 1)) - gradient f xStar, x (k + 1) - xStar⟫ :=
      le_of_mul_le_mul_left
        (by nlinarith [hcoco, sq_nonneg ‖gradient f (x (k + 1)) - gradient f xStar‖]) hβ
    have hρr : ρ * ‖A.toEuclideanLin (x (k + 1)) - b‖ ^ 2 ≤
        ‖v k - vStar‖ * ‖A.toEuclideanLin (x (k + 1)) - b‖ := by linarith
    rcases eq_or_lt_of_le (norm_nonneg (A.toEuclideanLin (x (k + 1)) - b)) with h0 | hpos
    · rw [← h0]; norm_num; positivity
    · have hle : ρ * ‖A.toEuclideanLin (x (k + 1)) - b‖ ≤ ‖v k - vStar‖ := by
        nlinarith only [hρr, hpos]
      have hsq : ρ ^ 2 * ‖A.toEuclideanLin (x (k + 1)) - b‖ ^ 2 ≤ ‖v k - vStar‖ ^ 2 := by
        have h := pow_le_pow_left₀ (by positivity) hle 2; rw [mul_pow] at h; exact h
      rw [one_div_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hρ), mul_comm]; exact hsq
  have hgra_v : ‖gradient f (x (k + 1)) - gradient f xStar‖ ^ 2 ≤ β / ρ * ‖v k - vStar‖ ^ 2 := by
    have hquad : ‖v k - vStar‖ * ‖A.toEuclideanLin (x (k + 1)) - b‖ -
        ρ * ‖A.toEuclideanLin (x (k + 1)) - b‖ ^ 2 ≤ 1 / (4 * ρ) * ‖v k - vStar‖ ^ 2 := by
      refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 4 * ρ)
      rw [show 4 * ρ * (1 / (4 * ρ) * ‖v k - vStar‖ ^ 2) = ‖v k - vStar‖ ^ 2 by field_simp [hρ.ne']]
      nlinarith only [sq_nonneg (‖v k - vStar‖ - 2 * ρ * ‖A.toEuclideanLin (x (k + 1)) - b‖)]
    have h4 : 1 / (4 * ρ) * ‖v k - vStar‖ ^ 2 ≤ 1 / ρ * ‖v k - vStar‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hρ (by linarith)) (sq_nonneg _)
    have hle : ‖gradient f (x (k + 1)) - gradient f xStar‖ ^ 2 ≤
        β * (1 / ρ * ‖v k - vStar‖ ^ 2) := by
      have h2 := mul_le_mul_of_nonneg_left (by linarith :
        ⟪gradient f (x (k + 1)) - gradient f xStar, x (k + 1) - xStar⟫ ≤
          1 / ρ * ‖v k - vStar‖ ^ 2) hβ.le
      exact hcoco.trans h2
    exact hle.trans_eq (by ring)
  refine ⟨hv_rate k, (hgra_v.trans (mul_le_mul_of_nonneg_left (hv_rate k)
    (by positivity))).trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hzpow
    (sq_nonneg _)) (by positivity)).trans_eq (by ring)),
    (hfeas_v.trans (mul_le_mul_of_nonneg_left (hv_rate k) (by positivity))).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hzpow (sq_nonneg _))
      (by positivity)).trans_eq (by ring))⟩

/-- **Theorem 3.4 (Convergence of BMM-D).** Combined sublinear convergence for
composite objectives and linear dual, gradient, and feasibility convergence when `h = 0` and
`A ≠ 0`. -/
theorem thm_BMM_D (hp : ProblemAssumption f β h A b xStar)
    (hslater : HasSlaterQualification h A b)
    (hqHat : ∀ k, DualModelMMAssumption f h A b ρ (x (k + 1)) (qRhoHat k))
    (hbmmd : IsBMMDSeq f h A b qRhoHat ρ c_d x v) (hρ : 0 < ρ) (hcd : 1 / ρ ≤ c_d) :
    (∃ g_F : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ k, 1 ≤ k →
        g_F k ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (TauCeti.erealCompositeObj f h) (x k) ∧ nullProj A (g_F k) = 0) ∧
      Tendsto (fun k ↦ A.toEuclideanLin (x k)) atTop (𝓝 b) ∧
      IsBigO atTop
        (fun k : ℕ ↦ (1 / (k : ℝ)) * ∑ t ∈ Finset.Icc 1 k, ‖A.toEuclideanLin (x t) - b‖ ^ 2)
        (fun k : ℕ ↦ 1 / (k : ℝ)) ∧
      IsLittleO atTop (runningMinFromOne fun t ↦ ‖A.toEuclideanLin (x t) - b‖ ^ 2)
        (fun k : ℕ ↦ 1 / (k : ℝ)) ∧
      IsLittleO atTop (runningMin fun t ↦ ‖A.toEuclideanLin (x t) - b‖ ^ 2)
        (fun k : ℕ ↦ 1 / (k : ℝ))) ∧
    (h = 0 → A ≠ 0 → (∀ k, DualSubgradInRangeAssumption A (qRhoHat k)) →
      0 < bmmdLinearRate A β ρ c_d ∧
      (∃ vStar : EuclideanSpace ℝ (Fin m), IsKKTMultiplier f h A xStar vStar ∧
        vStar - v 0 ∈ LinearMap.range A.toEuclideanLin) ∧
      ∀ vStar : EuclideanSpace ℝ (Fin m), IsKKTMultiplier f h A xStar vStar →
        vStar - v 0 ∈ LinearMap.range A.toEuclideanLin →
        ∀ k : ℕ, ‖v k - vStar‖ ^ 2 ≤
            1 / (1 + bmmdLinearRate A β ρ c_d) ^ k * ‖v 0 - vStar‖ ^ 2 ∧
          ‖gradient f (x (k + 1)) - gradient f xStar‖ ^ 2 ≤
            β / (ρ * (1 + bmmdLinearRate A β ρ c_d) ^ ((k : ℤ) - 1)) * ‖v 0 - vStar‖ ^ 2 ∧
          ‖A.toEuclideanLin (x (k + 1)) - b‖ ^ 2 ≤
            1 / (1 + bmmdLinearRate A β ρ c_d) ^ ((k : ℤ) - 1) *
              (1 / ρ ^ 2) * ‖v 0 - vStar‖ ^ 2) := by
  refine ⟨thm_BMM_D_sublinear hp hslater hqHat hbmmd hρ hcd, ?_⟩
  rintro rfl hA hrange; exact thm_BMM_D_linear hA hp hqHat hrange hbmmd hρ hcd

/-! ### 4. Remark 3 specializations and non-vacuity witness -/

private lemma primalModelAssumption_linearPrimalCut (hconv : ConvexOn ℝ univ f)
    (hdiff : Differentiable ℝ f) (xk : EuclideanSpace ℝ (Fin n)) :
    PrimalModelAssumption f xk (linearPrimalCut f xk) := by
  rw [← show cuttingPlanePrimalModel f (fun _ ↦ xk) {0} (Finset.singleton_nonempty 0) =
    linearPrimalCut f xk from funext fun z ↦ by
      rw [cuttingPlanePrimalModel_eq_sup', Finset.sup'_singleton]]
  exact primalModelAssumption_cuttingPlane hconv hdiff (fun _ ↦ xk)
    (Finset.singleton_nonempty 0) (Finset.mem_singleton_self 0)

/-- Equivalence of `IsBMMPSeq` (with dual step `ρ`) with `IsBMMSeq` for
`qRhoHat k = approxAugDualCut f h A b ρ (x (k + 1))` and `c_d = ρ⁻¹`. -/
theorem isBMMPSeq_iff_isBMMSeq_approxAugDualCut (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hρ : 0 < ρ) :
    IsBMMPSeq fHat h A b ρ c_p x v ↔
      IsBMMSeq fHat h A b (fun k ↦ approxAugDualCut f h A b ρ (x (k + 1))) ρ c_p ρ⁻¹ x v := by
  rw [isBMMPSeq_iff, isBMMSeq_iff]
  refine forall_congr' fun k ↦ and_congr_right' ?_
  rw [isBDADualStep_approxAugDualCut_iff (inv_pos.mpr hρ) ρ (x (k + 1)) (v k) (v (k + 1)),
    inv_inv]

/-- Remark 3 model verification for linearized MM (`IsBMMPSeq` with linear primal cuts and single
augmented-dual cut `qRhoHat k = approxAugDualCut f h A b ρ (x (k + 1))`). -/
theorem linearizedMM_satisfies_bmm_assumptions (hp : ProblemAssumption f β h A b xStar)
    (hlmm : IsBMMPSeq (fun k ↦ linearPrimalCut f (x k)) h A b ρ c_p x v) (hρ : 0 < ρ) :
    (∀ k, PrimalModelAssumption f (x k) (linearPrimalCut f (x k))) ∧
      (∀ k, DualModelMMAssumption f h A b ρ (x (k + 1))
        (approxAugDualCut f h A b ρ (x (k + 1)))) ∧
      (∀ k, DualSubgradInRangeAssumption A (approxAugDualCut f h A b ρ (x (k + 1)))) ∧
      IsBMMSeq (fun k ↦ linearPrimalCut f (x k)) h A b
        (fun k ↦ approxAugDualCut f h A b ρ (x (k + 1))) ρ c_p ρ⁻¹ x v := by
  obtain ⟨hf_conv, hs, hh_prop, _, hh_conv, hopt⟩ := problemAssumption_iff.mp hp
  have hfHat := fun k ↦ primalModelAssumption_linearPrimalCut hf_conv (isBetaSmooth_iff.mp hs).2.1
    (x k)
  have hbmm := (isBMMPSeq_iff_isBMMSeq_approxAugDualCut f hρ).mp hlmm
  have hfeas : ∃ z, IsFeasible A b z := ⟨xStar, isFeasible_iff.mpr (isPrimalOpt_iff.mp hopt).1⟩
  refine ⟨hfHat, fun k ↦ ?_, fun k ↦ dualSubgradInRange_approxAugDualCut f h hfeas ρ (x (k + 1)),
    hbmm⟩
  obtain ⟨hbot, htop, _⟩ := exists_subgrad_of_isBMMPrimalStep
    (primalModelAssumption_iff.mp (hfHat k)).1 hh_prop hh_conv ((isBMMSeq_iff.mp hbmm) k).1
  exact dualModelMMAssumption_approxAugDualCut f A b ρ hbot htop

/-- Equivalence of `IsMMSeq` with `IsBMMDSeq` for
`qRhoHat k = approxAugDualCut f h A b ρ (x (k + 1))` and `c_d = 1 / ρ`. -/
theorem isMMSeq_iff_isBMMDSeq_approxAugDualCut (hρ : 0 < ρ) :
    IsMMSeq f h A b ρ x v ↔
      IsBMMDSeq f h A b (fun k ↦ approxAugDualCut f h A b ρ (x (k + 1))) ρ (1 / ρ) x v := by
  rw [isMMSeq_iff, isBMMDSeq_iff]
  refine forall_congr' fun k ↦ and_congr_right' ?_
  rw [isBDADualStep_approxAugDualCut_iff (by positivity : 0 < 1 / ρ) ρ
    (x (k + 1)) (v k) (v (k + 1)), one_div, inv_inv]

/-- Remark 3 sublinear specialization for classical MM (`IsMMSeq`): inherits `thm_BMM_D_sublinear`
at `c_d = 1 / ρ`. -/
theorem mm_sublinear (hp : ProblemAssumption f β h A b xStar)
    (hslater : HasSlaterQualification h A b) (hmm : IsMMSeq f h A b ρ x v) (hρ : 0 < ρ) :
    ∃ g_F : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ k, 1 ≤ k →
        g_F k ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (TauCeti.erealCompositeObj f h) (x k) ∧ nullProj A (g_F k) = 0) ∧
      Tendsto (fun k ↦ A.toEuclideanLin (x k)) atTop (𝓝 b) ∧
      IsBigO atTop
        (fun k : ℕ ↦ (1 / (k : ℝ)) * ∑ t ∈ Finset.Icc 1 k, ‖A.toEuclideanLin (x t) - b‖ ^ 2)
        (fun k : ℕ ↦ 1 / (k : ℝ)) ∧
      IsLittleO atTop (runningMinFromOne fun t ↦ ‖A.toEuclideanLin (x t) - b‖ ^ 2)
        (fun k : ℕ ↦ 1 / (k : ℝ)) ∧
      IsLittleO atTop (runningMin fun t ↦ ‖A.toEuclideanLin (x t) - b‖ ^ 2)
        (fun k : ℕ ↦ 1 / (k : ℝ)) := by
  obtain ⟨hf_conv, _, hh_prop, _, hh_conv, _⟩ := problemAssumption_iff.mp hp
  have hbmmd := (isMMSeq_iff_isBMMDSeq_approxAugDualCut hρ).mp hmm
  refine thm_BMM_D_sublinear hp hslater (fun k ↦ ?_) hbmmd hρ le_rfl
  obtain ⟨hbot, htop, _⟩ := exists_subgrad_of_isMMPrimalStep hf_conv hh_prop hh_conv
    ((isBMMDSeq_iff.mp hbmmd) k).1
  exact dualModelMMAssumption_approxAugDualCut f A b ρ hbot htop

/-- Remark 3 linear specialization for classical MM (`IsMMSeq`) when `h = 0` and `A ≠ 0`,
establishing linear convergence for MM without strong convexity of `f` or rank assumptions on
`A`. -/
theorem mm_linear (hA : A ≠ 0) (hp : ProblemAssumption f β 0 A b xStar)
    (hmm : IsMMSeq f 0 A b ρ x v) (hρ : 0 < ρ) :
    0 < bmmdLinearRate A β ρ (1 / ρ) ∧
      (∃ vStar : EuclideanSpace ℝ (Fin m), IsKKTMultiplier f 0 A xStar vStar ∧
        vStar - v 0 ∈ LinearMap.range A.toEuclideanLin) ∧
      ∀ vStar : EuclideanSpace ℝ (Fin m), IsKKTMultiplier f 0 A xStar vStar →
        vStar - v 0 ∈ LinearMap.range A.toEuclideanLin →
        ∀ k : ℕ, ‖v k - vStar‖ ^ 2 ≤
            1 / (1 + bmmdLinearRate A β ρ (1 / ρ)) ^ k * ‖v 0 - vStar‖ ^ 2 ∧
          ‖gradient f (x (k + 1)) - gradient f xStar‖ ^ 2 ≤
            β / (ρ * (1 + bmmdLinearRate A β ρ (1 / ρ)) ^ ((k : ℤ) - 1)) * ‖v 0 - vStar‖ ^ 2 ∧
          ‖A.toEuclideanLin (x (k + 1)) - b‖ ^ 2 ≤
            1 / (1 + bmmdLinearRate A β ρ (1 / ρ)) ^ ((k : ℤ) - 1) *
              (1 / ρ ^ 2) * ‖v 0 - vStar‖ ^ 2 := by
  have hopt := (problemAssumption_iff.mp hp).2.2.2.2.2
  have hfeas : ∃ z, IsFeasible A b z := ⟨xStar, isFeasible_iff.mpr (isPrimalOpt_iff.mp hopt).1⟩
  exact thm_BMM_D_linear hA hp
    (fun _ ↦ dualModelMMAssumption_approxAugDualCut f A b ρ EReal.zero_ne_bot EReal.zero_ne_top)
    (fun k ↦ dualSubgradInRange_approxAugDualCut f 0 hfeas ρ (x (k + 1)))
    ((isMMSeq_iff_isBMMDSeq_approxAugDualCut hρ).mp hmm) hρ le_rfl

private lemma hasGradientAt_half_norm_sq (z : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) z z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.congr_fderiv
    (by ext w; simp : _ = (2 : ℝ) • innerSL ℝ z)).const_mul (1 / 2 : ℝ) using 1; ext w; simp

/-- Concrete rank-deficient (`m = 1, n = 2`) bundle witness jointly satisfying all hypotheses of
`thm_BMM_linear` and `thm_BMM_D_linear` with `x 0 = 0 ≠ xStar` and `v 0 = 0`. -/
theorem exists_nontrivial_bmm_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (fHat : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (A : Matrix (Fin 1) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 1))
      (qRhoHatB qRhoHatD : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ) (xStar : EuclideanSpace ℝ (Fin 2))
      (xB xD : ℕ → EuclideanSpace ℝ (Fin 2)) (wB wD : ℕ → EuclideanSpace ℝ (Fin 1)),
      A ≠ 0 ∧ xB 0 ≠ xStar ∧ wB 0 = 0 ∧ xD 0 ≠ xStar ∧ wD 0 = 0 ∧
      StrongConvexOn univ 1 f ∧ ProblemAssumption f 1 0 A b xStar ∧
      (∀ k, PrimalModelAssumption f (xB k) (fHat k)) ∧
      (∀ k, DualModelMMAssumption f 0 A b 1 (xB (k + 1)) (qRhoHatB k)) ∧
      (∀ k, DualSubgradInRangeAssumption A (qRhoHatB k)) ∧
      IsBMMSeq fHat 0 A b qRhoHatB 1 3 2 xB wB ∧
      (2 * (1 : ℝ) ^ 2 / 1 < 3 ∧ (1 : ℝ) / 1 < 2) ∧
      (∀ k, DualModelMMAssumption f 0 A b 1 (xD (k + 1)) (qRhoHatD k)) ∧
      (∀ k, DualSubgradInRangeAssumption A (qRhoHatD k)) ∧
      IsBMMDSeq f 0 A b qRhoHatD 1 1 xD wD ∧ ((1 : ℝ) / 1 ≤ 1) := by
  classical
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ 1 / 2 * ‖z‖ ^ 2
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (2 : ℝ))
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hdiff : Differentiable ℝ f := fun z ↦ (hasGradientAt_half_norm_sq z).differentiableAt
  have hgrad : ∀ z, gradient f z = z := fun z ↦ (hasGradientAt_half_norm_sq z).gradient
  have hsc : StrongConvexOn univ 1 f := (strongConvexOn_univ_iff_gradient_mono hdiff).mpr
    fun z w ↦ by rw [hgrad z, hgrad w, one_mul, real_inner_self_eq_norm_sq]
  have hconv : ConvexOn ℝ univ f := strongConvexOn_zero.mp
    ((strongConvexOn_univ_iff_gradient_mono hdiff).mpr fun z w ↦ by
      rw [hgrad z, hgrad w, zero_mul, real_inner_self_eq_norm_sq]; exact sq_nonneg _)
  have hsmooth : IsBetaSmooth 1 f :=
    isBetaSmooth_iff.mpr ⟨zero_lt_one, hdiff, fun z w ↦ by rw [hgrad z, hgrad w, one_mul]⟩
  have h0_prop : TauCeti.IsProper (0 : EuclideanSpace ℝ (Fin 2) → EReal) :=
    TauCeti.isProper_iff.mpr ⟨fun _ ↦ EReal.zero_ne_bot, 0, EReal.zero_ne_top⟩
  have h0_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | (0 : EReal) ≤ (p.2 : EReal)} := by
    rintro ⟨_, r₁⟩ hr₁ ⟨_, r₂⟩ hr₂ a d ha hd _
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, ← EReal.coe_zero,
      EReal.coe_le_coe_iff] at hr₁ hr₂ ⊢; positivity
  have hA_ne : A ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0)
    (by simpa [A] using congrArg (fun M : Matrix (Fin 1) (Fin 2) ℝ ↦ M 0 0) h0)
  have hxStar_feas : A.toEuclideanLin xStar = b := by
    ext i; fin_cases i; simp [A, b, xStar, Matrix.mulVec, dotProduct]
  have hxStar_sq : ‖xStar‖ ^ 2 = 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [xStar]
  have hznorm : ∀ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ^ 2 = z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2 := fun z ↦ by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hopt : IsPrimalOpt f 0 A b xStar := isPrimalOpt_iff.mpr
    ⟨hxStar_feas, EReal.zero_ne_bot, EReal.zero_ne_top, fun z hz ↦ by
      simp only [TauCeti.erealCompositeObj_zero_right, EReal.coe_le_coe_iff, f, hxStar_sq, hznorm z]
      have hsum2 : z.ofLp 0 + z.ofLp 1 = 2 := by
        simpa [A, b, Matrix.mulVec, dotProduct] using congrArg (fun u ↦ u.ofLp 0) hz
      nlinarith only [hsum2, sq_nonneg (z.ofLp 0 - 1), sq_nonneg (z.ofLp 1 - 1)]⟩
  have hfeas : ∃ z, IsFeasible A b z := ⟨xStar, isFeasible_iff.mpr hxStar_feas⟩
  have hp_mod : ∀ z, PrimalModelAssumption f z (polyakPrimalModel f 0 z) := fun z ↦
    primalModelAssumption_polyak hconv hdiff (fun w ↦ by dsimp only [f]; positivity) z
  have hq_mod : ∀ z, DualModelMMAssumption f 0 A b 1 z (polyakAugDualModel f 0 A b 1 2 z) :=
    fun z ↦ dualModelMMAssumption_polyak 1 EReal.zero_ne_bot EReal.zero_ne_top fun w ↦ by
      have hle := augDualFunc_le_of_isFeasible (f := f) (h := 0) 1
        (isFeasible_iff.mpr hxStar_feas) w
      rw [TauCeti.erealCompositeObj_zero_right] at hle
      refine hle.trans (EReal.coe_le_coe_iff.mpr ?_)
      simp [f, hxStar_sq]
  have hstepXB := fun xk vk ↦ (existsUnique_isBMMPrimalStep (A := A) (b := b) (ρ := 1)
    (primalModelAssumption_iff.mp (hp_mod xk)).1 h0_prop lowerSemicontinuous_const h0_conv
    zero_le_one (by norm_num : (0 : ℝ) < 3) xk vk).exists
  have hstepWB := fun xN vk ↦ (existsUnique_isBDADualStep (dualModelMMAssumption_iff.mp
    (hq_mod xN)).1 (by norm_num : (0 : ℝ) < 2) vk).exists
  let zvB : ℕ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) := fun k ↦
    Nat.rec ((0, 0) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
      (fun _ p ↦ let xN := (hstepXB p.1 p.2).choose; (xN, (hstepWB xN p.2).choose)) k
  have hAtb : Aᵀ.toEuclideanLin b = (2 : ℝ) • xStar := by
    ext i; fin_cases i <;> simp [A, b, xStar, Matrix.mulVec, dotProduct]
  have hAAt : ∀ y : EuclideanSpace ℝ (Fin 1),
      A.toEuclideanLin (Aᵀ.toEuclideanLin y) = (2 : ℝ) • y :=
    fun y ↦ by ext i; fin_cases i; simp [A, Matrix.mulVec, dotProduct]
  have hstepXD : ∀ vk : EuclideanSpace ℝ (Fin 1), ∃ xN, IsMMPrimalStep f 0 A b 1 vk xN :=
    fun vk ↦ by
      let xN : EuclideanSpace ℝ (Fin 2) := (2 / 3 : ℝ) • xStar - (1 / 3 : ℝ) • Aᵀ.toEuclideanLin vk
      refine ⟨xN, isMMPrimalStep_iff.mpr (isMinOn_univ_iff.mpr fun z ↦ ?_)⟩
      simp only [TauCeti.erealCompositeObj_zero_right, augLagrangian_apply, ← EReal.coe_add,
        EReal.coe_le_coe_iff, f]
      have hgrad_xN : gradient f xN + Aᵀ.toEuclideanLin vk +
          (1 : ℝ) • Aᵀ.toEuclideanLin (A.toEuclideanLin xN - b) = 0 := by
        rw [hgrad xN, one_smul]; simp only [xN, map_sub, map_smul, hxStar_feas, hAAt, hAtb]; module
      have hfz := hconv.add_inner_le_of_hasFDerivAt (hasFDerivAt_innerSL_grad (hdiff xN)) z
      have hA_diff : A.toEuclideanLin z - b =
          (A.toEuclideanLin xN - b) + (A.toEuclideanLin z - A.toEuclideanLin xN) := by abel
      have hdot : ⟪gradient f xN + Aᵀ.toEuclideanLin vk +
          (1 : ℝ) • Aᵀ.toEuclideanLin (A.toEuclideanLin xN - b), z - xN⟫ = 0 := by
        rw [hgrad_xN, inner_zero_left]
      have hdot2 : ⟪gradient f xN, z - xN⟫ + ⟪vk, A.toEuclideanLin z - A.toEuclideanLin xN⟫ +
          ⟪A.toEuclideanLin xN - b, A.toEuclideanLin z - A.toEuclideanLin xN⟫ = 0 := by
        rw [inner_add_left, inner_add_left, one_smul] at hdot
        have e1 : ⟪Aᵀ.toEuclideanLin vk, z - xN⟫ =
            ⟪vk, A.toEuclideanLin z - A.toEuclideanLin xN⟫ := by
          rw [real_inner_comm (z - xN), inner_toEuclideanLin_transpose, real_inner_comm, map_sub]
        have e2 : ⟪Aᵀ.toEuclideanLin (A.toEuclideanLin xN - b), z - xN⟫ =
            ⟪A.toEuclideanLin xN - b, A.toEuclideanLin z - A.toEuclideanLin xN⟫ := by
          rw [real_inner_comm (z - xN), inner_toEuclideanLin_transpose,
            real_inner_comm (A.toEuclideanLin xN - b), map_sub A.toEuclideanLin z xN]
        linarith
      have hv_diff : ⟪vk, A.toEuclideanLin z - b⟫ =
          ⟪vk, A.toEuclideanLin xN - b⟫ + ⟪vk, A.toEuclideanLin z - A.toEuclideanLin xN⟫ := by
        rw [hA_diff, inner_add_right]
      have hsq_diff : ‖A.toEuclideanLin z - b‖ ^ 2 =
          ‖A.toEuclideanLin xN - b‖ ^ 2 +
            2 * ⟪A.toEuclideanLin xN - b, A.toEuclideanLin z - A.toEuclideanLin xN⟫ +
            ‖A.toEuclideanLin z - A.toEuclideanLin xN‖ ^ 2 := by
        rw [hA_diff, norm_add_sq_real]
      have hq_eq : 1 / 2 * ‖xN‖ ^ 2 + (⟪vk, A.toEuclideanLin xN - b⟫ +
          1 / 2 * ‖A.toEuclideanLin xN - b‖ ^ 2) +
          (⟪gradient f xN, z - xN⟫ + ⟪vk, A.toEuclideanLin z - A.toEuclideanLin xN⟫ +
            ⟪A.toEuclideanLin xN - b, A.toEuclideanLin z - A.toEuclideanLin xN⟫) +
          1 / 2 * ‖A.toEuclideanLin z - A.toEuclideanLin xN‖ ^ 2 ≤
          1 / 2 * ‖z‖ ^ 2 +
            (⟪vk, A.toEuclideanLin z - b⟫ + 1 / 2 * ‖A.toEuclideanLin z - b‖ ^ 2) := by
        dsimp only [f] at hfz; linarith
      linarith [sq_nonneg ‖A.toEuclideanLin z - A.toEuclideanLin xN‖]
  have hstepWD := fun xN vk ↦ (existsUnique_isBDADualStep (dualModelMMAssumption_iff.mp
    (hq_mod xN)).1 zero_lt_one vk).exists
  let zvD : ℕ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) := fun k ↦
    Nat.rec ((0, 0) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
      (fun _ p ↦ let xN := (hstepXD p.2).choose; (xN, (hstepWD xN p.2).choose)) k
  exact ⟨f, fun k ↦ polyakPrimalModel f 0 (zvB k).1, A, b,
    fun k ↦ polyakAugDualModel f 0 A b 1 2 (zvB (k + 1)).1,
    fun k ↦ polyakAugDualModel f 0 A b 1 2 (zvD (k + 1)).1,
    xStar, fun k ↦ (zvB k).1, fun k ↦ (zvD k).1,
    fun k ↦ (zvB k).2, fun k ↦ (zvD k).2,
    hA_ne, fun h0 ↦ zero_ne_one (congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0) h0), rfl,
    fun h0 ↦ zero_ne_one (congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0) h0), rfl,
    hsc, problemAssumption_iff.mpr ⟨hconv, hsmooth, h0_prop, lowerSemicontinuous_const, h0_conv,
      hopt⟩,
    fun k ↦ hp_mod (zvB k).1, fun k ↦ hq_mod (zvB (k + 1)).1,
    fun k ↦ dualSubgradInRange_polyakAugDualModel f 0 hfeas 1 2 (zvB (k + 1)).1,
    isBMMSeq_iff.mpr fun k ↦ ⟨(hstepXB (zvB k).1 (zvB k).2).choose_spec,
      (hstepWB (zvB (k + 1)).1 (zvB k).2).choose_spec⟩,
    ⟨by norm_num, by norm_num⟩,
    fun k ↦ hq_mod (zvD (k + 1)).1,
    fun k ↦ dualSubgradInRange_polyakAugDualModel f 0 hfeas 1 2 (zvD (k + 1)).1,
    isBMMDSeq_iff.mpr fun k ↦ ⟨(hstepXD (zvD k).2).choose_spec,
      (hstepWD (zvD (k + 1)).1 (zvD k).2).choose_spec⟩, by norm_num⟩

end Papers.arxiv_2511_14069
