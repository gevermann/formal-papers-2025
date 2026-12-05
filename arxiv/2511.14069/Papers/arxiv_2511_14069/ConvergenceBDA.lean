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

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Convergence Analysis of Bundle Dual Ascent (BDA and BDA-D)

Sublinear (`O(1 / k)` ergodic average and `o(1 / k)` running minimum) and linear convergence of
Bundle Dual Ascent (`IsBDASeq`) and Dual-Bundle Dual Ascent (`IsBDADSeq`), Remark 2 specializations
to the primal-dual gradient method and classical dual ascent, and a non-degenerate Polyak-bundle
witness for `arXiv:2511.14069v1` (*Primal-Dual Bundle Methods for Linear Equality-Constrained
Problems* by Zhuoqing Zheng, Tao Liu, and Xuyang Wu), verified under standard Lean axioms.

## Main declarations & source correspondence (`main.tex`)

* **Section 3.2 Theorem 3.1
  & Appendix B.1**: `bdaLinearRate`, `bdaLinearRate_def`,
  `bdaLinearRate_mem_Ioo`, `bda_lyapunov_step`, `thm_BDA_sublinear`, `thm_BDA_linear`, `thm_BDA`.
* **Section 3.2 Theorem 3.2 & Appendix B.2**: `bdadLinearRate`,
  `bdadLinearRate_def`, `bdadLinearRate_mem_Ioo`, `bdad_lyapunov_step`, `thm_BDA_D_sublinear`,
  `thm_BDA_D_linear`, `thm_BDA_D`.
* **Section 3.2 Remark 2 (lines 804–806) & intended-domain witness**:
  `primalModelAssumption_linearPrimalCut`, `isBDAPSeq_iff_isBDASeq_approxDualCut`,
  `primalDualGrad_sublinear`, `primalDualGrad_linear`, `isDASeq_iff_isBDADSeq_approxDualCut`,
  `da_sublinear`, `da_linear`, `exists_nontrivial_bda_witness`.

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

/-! ### 1. Linear convergence contraction factors and parameter bounds -/

/-- Linear convergence contraction factor for BDA. -/
def bdaLinearRate {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (μ β c_p c_d : ℝ) : ℝ :=
  A.minPosSingularValue ^ 2 / (6 * c_d * c_p) *
    min (1 - 2 * β ^ 2 / (μ * c_p)) (1 - 2 * ‖A‖ ^ 2 / (μ * c_d))

/-- Definitional expansion of `bdaLinearRate`. -/
theorem bdaLinearRate_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (μ β c_p c_d : ℝ) :
    bdaLinearRate A μ β c_p c_d = A.minPosSingularValue ^ 2 / (6 * c_d * c_p) *
      min (1 - 2 * β ^ 2 / (μ * c_p)) (1 - 2 * ‖A‖ ^ 2 / (μ * c_d)) := by rfl

/-- Linear convergence contraction factor for BDA-D. -/
def bdadLinearRate {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (μ β c_d : ℝ) : ℝ :=
  A.minPosSingularValue ^ 2 / (β ^ 2 * c_d) * (μ - ‖A‖ ^ 2 / c_d)

/-- Definitional expansion of `bdadLinearRate`. -/
theorem bdadLinearRate_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (μ β c_d : ℝ) :
    bdadLinearRate A μ β c_d =
      A.minPosSingularValue ^ 2 / (β ^ 2 * c_d) * (μ - ‖A‖ ^ 2 / c_d) := by rfl

variable {m n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {fHat : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {h : EuclideanSpace ℝ (Fin n) → EReal}
  {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
  {qHat : ℕ → EuclideanSpace ℝ (Fin m) → ℝ} {μ β c_p c_d : ℝ}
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

/-- Under `A ≠ 0`, `μ`-strong convexity, `β`-smoothness, and `2 β² / μ < c_p`,
`2 ‖A‖² / μ < c_d`, `bdaLinearRate A μ β c_p c_d` lies strictly in `(0, 1)`. -/
theorem bdaLinearRate_mem_Ioo (hA : A ≠ 0) (hμ : 0 < μ) (hsc : StrongConvexOn univ μ f)
    (hs : IsBetaSmooth β f) (hcp : 2 * β ^ 2 / μ < c_p) (hcd : 2 * ‖A‖ ^ 2 / μ < c_d) :
    bdaLinearRate A μ β c_p c_d ∈ Ioo 0 1 := by
  have hβ := (isBetaSmooth_iff.mp hs).1
  have hσ_pos := Matrix.minPosSingularValue_pos_iff.mpr hA
  have hcp_pos : 0 < c_p := lt_trans (by positivity) hcp
  have hcd_pos : 0 < c_d := lt_of_le_of_lt (by positivity) hcd
  have hcp_mul : 2 * β ^ 2 < μ * c_p := by linarith [(div_lt_iff₀ hμ).mp hcp]
  have hcd_mul : 2 * ‖A‖ ^ 2 < μ * c_d := by linarith [(div_lt_iff₀ hμ).mp hcd]
  have hmin_pos : 0 < min (1 - 2 * β ^ 2 / (μ * c_p)) (1 - 2 * ‖A‖ ^ 2 / (μ * c_d)) :=
    lt_min (sub_pos.mpr ((div_lt_one (by positivity)).mpr hcp_mul))
      (sub_pos.mpr ((div_lt_one (by positivity)).mpr hcd_mul))
  have hmin_lt1 : min (1 - 2 * β ^ 2 / (μ * c_p)) (1 - 2 * ‖A‖ ^ 2 / (μ * c_d)) < 1 :=
    (min_le_left _ _).trans_lt (by linarith [show 0 < 2 * β ^ 2 / (μ * c_p) by positivity])
  have hσ_sq := pow_le_pow_left₀ hσ_pos.le (Matrix.minPosSingularValue_le_opNorm A) 2
  have hμ_sq := pow_le_pow_left₀ hμ.le (mu_le_beta_of_matrix_ne_zero hA hsc hs) 2
  have hfrac_le : A.minPosSingularValue ^ 2 / (6 * c_d * c_p) ≤ 1 :=
    (div_le_one (by positivity)).mpr
      (by nlinarith only [hσ_sq, hμ_sq, hcp_mul, hcd_mul, hμ, hcp_pos, hcd_pos, hσ_pos])
  rw [mem_Ioo, bdaLinearRate_def]
  exact ⟨by positivity, (mul_lt_mul_of_pos_left hmin_lt1 (by positivity)).trans_le (by linarith)⟩

/-- Under `A ≠ 0`, `μ`-strong convexity, `β`-smoothness, and `‖A‖² / μ < c_d`,
`bdadLinearRate A μ β c_d` lies strictly in `(0, 1)`. -/
theorem bdadLinearRate_mem_Ioo (hA : A ≠ 0) (hμ : 0 < μ) (hsc : StrongConvexOn univ μ f)
    (hs : IsBetaSmooth β f) (hcd : ‖A‖ ^ 2 / μ < c_d) :
    bdadLinearRate A μ β c_d ∈ Ioo 0 1 := by
  have hβ := (isBetaSmooth_iff.mp hs).1
  have hσ_pos := Matrix.minPosSingularValue_pos_iff.mpr hA
  have hcd_pos : 0 < c_d := lt_of_le_of_lt (by positivity) hcd
  have hcd_mul : ‖A‖ ^ 2 < μ * c_d := by linarith [(div_lt_iff₀ hμ).mp hcd]
  have hdiff_pos : 0 < μ - ‖A‖ ^ 2 / c_d := sub_pos.mpr ((div_lt_iff₀ hcd_pos).mpr hcd_mul)
  have hσ_sq := pow_le_pow_left₀ hσ_pos.le (Matrix.minPosSingularValue_le_opNorm A) 2
  have hμ_sq := pow_le_pow_left₀ hμ.le (mu_le_beta_of_matrix_ne_zero hA hsc hs) 2
  rw [mem_Ioo, bdadLinearRate_def]; refine ⟨by positivity, ?_⟩
  have hβ_ne := hβ.ne'; have hcd_ne := hcd_pos.ne'
  rw [show A.minPosSingularValue ^ 2 / (β ^ 2 * c_d) * (μ - ‖A‖ ^ 2 / c_d) =
      A.minPosSingularValue ^ 2 * (μ * c_d - ‖A‖ ^ 2) / (β ^ 2 * c_d ^ 2) by
    field_simp [hβ_ne, hcd_ne], div_lt_one (by positivity)]
  have hpos_den : 0 < β ^ 2 * c_d ^ 2 := by positivity
  nlinarith only [hσ_sq, hμ_sq, hcd_mul, hpos_den, sq_nonneg (μ * c_d - 2 * ‖A‖ ^ 2), sq_nonneg c_d]

/-! ### 2. Shared helpers and Theorem 3.1 (Convergence of BDA) -/

private lemma hasFDerivAt_innerSL_grad {z : EuclideanSpace ℝ (Fin n)}
    (hd : DifferentiableAt ℝ f z) : HasFDerivAt f (innerSL ℝ (gradient f z)) z := by
  have hg := hd.hasGradientAt.hasFDerivAt
  rwa [show (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f z) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) = innerSL ℝ (gradient f z) by ext y; simp] at hg

private lemma norm_add_sq_le_two_mul {d : ℕ} (u w : EuclideanSpace ℝ (Fin d)) :
    ‖u + w‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  linarith [norm_add_sq_real u w, norm_sub_sq_real u w, sq_nonneg ‖u - w‖]

private lemma geometric_decay_of_step (u : ℕ → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hstep : ∀ k, u (k + 1) ≤ r * u k) (k : ℕ) : u k ≤ r ^ k * u 0 :=
  Nat.rec (by simp) (fun j ih ↦ (hstep j).trans ((mul_le_mul_of_nonneg_left ih hr).trans_eq
    (by rw [pow_succ' r j, mul_assoc]))) k

private lemma composite_primal_dual_step_bound {qHatk : EuclideanSpace ℝ (Fin m) → ℝ}
    {xNext g s : EuclideanSpace ℝ (Fin n)} {vk vNext : EuclideanSpace ℝ (Fin m)}
    (hsc : StrongConvexOn univ μ f) (hp : ProblemAssumption f β h A b xStar)
    (hvStar : IsKKTMultiplier f h A xStar vStar)
    (hqHat : DualModelDAAssumption f h A b xNext qHatk)
    (hstep_d : IsBDADualStep qHatk c_d vk vNext) (hcd : 0 < c_d)
    (hxNext_bot : h xNext ≠ ⊥) (hxNext_top : h xNext ≠ ⊤)
    (hs_sub : s ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) h xNext)
    (hfoc : g + s + Aᵀ.toEuclideanLin vk = 0) :
    μ / 2 * ‖xStar - xNext‖ ^ 2 + ⟪gradient f xNext - g, xStar - xNext⟫ ≤
      c_d / 2 * ‖vStar - vk‖ ^ 2 - c_d / 2 * ‖vStar - vNext‖ ^ 2 +
        ‖A‖ ^ 2 / (2 * c_d) * ‖xStar - xNext‖ ^ 2 := by
  obtain ⟨_, hs, hh_prop, _, _, hopt⟩ := problemAssumption_iff.mp hp
  obtain ⟨hxStar_feas, hxStar_bot, hxStar_top, _⟩ := isPrimalOpt_iff.mp hopt
  obtain ⟨hq_conc, hq_ub, hq_lb⟩ := dualModelDAAssumption_iff.mp hqHat
  have hqg := isBDADualStep_quadratic_growth hq_conc hcd.le hstep_d vStar
  rw [norm_sub_rev vNext vStar] at hqg
  have h1 := hq_ub vNext; rw [lagrangian_eq_coe_realLagrangian hxNext_bot hxNext_top,
    realLagrangian_apply, EReal.coe_le_coe_iff] at h1
  have h2 := hq_lb vStar; rw [hvStar.dualFunc_eq hxStar_feas,
    TauCeti.erealCompositeObj_eq_coe_compositeObj hxStar_bot hxStar_top, EReal.coe_le_coe_iff] at h2
  have hsplit : ⟪vNext, A.toEuclideanLin xNext - b⟫ =
      ⟪vNext - vk, A.toEuclideanLin (xNext - xStar)⟫ + ⟪Aᵀ.toEuclideanLin vk, xNext - xStar⟫ := by
    conv_lhs => rw [← sub_add_cancel vNext vk, ← hxStar_feas, ← map_sub]
    rw [inner_add_left, real_inner_comm _ vk, ← inner_toEuclideanLin_transpose,
      real_inner_comm (xNext - xStar)]
  have hamgm : ⟪vNext - vk, A.toEuclideanLin (xNext - xStar)⟫ ≤
      c_d / 2 * ‖vNext - vk‖ ^ 2 + 1 / (2 * c_d) * ‖A.toEuclideanLin (xNext - xStar)‖ ^ 2 := by
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * c_d)
    have hcd_ne := hcd.ne'
    rw [show 2 * c_d * (c_d / 2 * ‖vNext - vk‖ ^ 2 +
        1 / (2 * c_d) * ‖A.toEuclideanLin (xNext - xStar)‖ ^ 2) =
      c_d ^ 2 * ‖vNext - vk‖ ^ 2 + ‖A.toEuclideanLin (xNext - xStar)‖ ^ 2 by field_simp [hcd_ne]]
    nlinarith only [real_inner_le_norm (vNext - vk) (A.toEuclideanLin (xNext - xStar)),
      sq_nonneg (c_d * ‖vNext - vk‖ - ‖A.toEuclideanLin (xNext - xStar)‖), hcd]
  have hop : ‖A.toEuclideanLin (xNext - xStar)‖ ≤ ‖A‖ * ‖xStar - xNext‖ := by
    rw [← norm_sub_rev xNext xStar, Matrix.l2_opNorm_def, LinearEquiv.trans_apply]
    exact A.toEuclideanLin.toContinuousLinearMap.le_opNorm (xNext - xStar)
  have hA_sq : 1 / (2 * c_d) * ‖A.toEuclideanLin (xNext - xStar)‖ ^ 2 ≤
      ‖A‖ ^ 2 / (2 * c_d) * ‖xStar - xNext‖ ^ 2 := (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (norm_nonneg _) hop 2).trans_eq (mul_pow _ _ 2))
    (by positivity)).trans_eq (by ring)
  have hinner_AT : -⟪Aᵀ.toEuclideanLin vk, xNext - xStar⟫ =
      -⟪g, xStar - xNext⟫ - ⟪s, xStar - xNext⟫ := by
    rw [eq_neg_of_add_eq_zero_right hfoc, show xNext - xStar = -(xStar - xNext) by abel,
      inner_neg_left, inner_neg_right, neg_neg, inner_add_left]; ring
  have hle := (TauCeti.mem_subdifferential_iff_forall_toReal_add_le
    (innerₗ (EuclideanSpace ℝ (Fin n))) hh_prop.ne_bot hxNext_top).mp hs_sub xStar hxStar_top
  rw [innerₗ_apply_apply, real_inner_comm] at hle
  have hf_sc := hsc.add_inner_add_half_le_of_hasFDerivAt
    (hasFDerivAt_innerSL_grad ((isBetaSmooth_iff.mp hs).2.1 xNext)) xStar
  rw [TauCeti.compositeObj_def] at h1 h2
  linarith [show ⟪gradient f xNext - g, xStar - xNext⟫ =
    ⟪gradient f xNext, xStar - xNext⟫ - ⟪g, xStar - xNext⟫ from inner_sub_left _ _ _]

private lemma sublinear_rates_of_lyapunov {V : ℕ → ℝ} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hV : ∀ k, 0 ≤ V k) (hstep : ∀ k, c₁ * ‖xStar - x (k + 1)‖ ^ 2 ≤ V k - V (k + 1)) :
    Tendsto x atTop (𝓝 xStar) ∧
      IsBigO atTop (fun k : ℕ ↦ (1 / (k : ℝ)) * ∑ t ∈ Finset.Icc 1 k, ‖xStar - x t‖ ^ 2)
        (fun k : ℕ ↦ 1 / (k : ℝ)) ∧
      IsLittleO atTop (runningMinFromOne fun t ↦ ‖xStar - x t‖ ^ 2) (fun k : ℕ ↦ 1 / (k : ℝ)) ∧
      IsLittleO atTop (runningMin fun t ↦ ‖xStar - x t‖ ^ 2) (fun k : ℕ ↦ 1 / (k : ℝ)) := by
  have htele : ∀ K : ℕ, c₁ * (∑ k ∈ Finset.range K, ‖xStar - x (k + 1)‖ ^ 2) ≤ V 0 - V K := fun K ↦
    Nat.rec (by simp) (fun j ih ↦ by rw [Finset.sum_range_succ, mul_add]; linarith [hstep j]) K
  have hsum : ∀ K : ℕ, 1 ≤ K → (∑ t ∈ Finset.Icc 1 K, ‖xStar - x t‖ ^ 2) ≤ V 0 / c₁ := fun K _ ↦ by
    rw [show (∑ t ∈ Finset.Icc 1 K, ‖xStar - x t‖ ^ 2) =
        ∑ k ∈ Finset.range K, ‖xStar - x (k + 1)‖ ^ 2 by
      rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun t ↦ ‖xStar - x t‖ ^ 2) 0 K 1, zero_add];
      rfl, le_div_iff₀ hc₁, mul_comm]; linarith [htele K, hV K]
  obtain ⟨_, htend_sq, _, hbigO, _, hlo1⟩ :=
    summable_nonneg_rates (fun t _ ↦ sq_nonneg ‖xStar - x t‖) hsum
  have hsqrt := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp htend_sq
  rw [Real.sqrt_zero] at hsqrt
  refine ⟨tendsto_iff_dist_tendsto_zero.mpr (hsqrt.congr fun t ↦ ?_), hbigO, hlo1,
    isLittleO_runningMin_of_runningMinFromOne (fun _ ↦ sq_nonneg _) hlo1⟩
  simp only [Function.comp_apply, Real.sqrt_sq (norm_nonneg _), dist_eq_norm, norm_sub_rev]

private lemma dual_iterates_sub_mem_range (hq_conc : ∀ k, ConcaveOn ℝ univ (qHat k))
    (hcd : 0 < c_d) (hrange : ∀ k, DualSubgradInRangeAssumption A (qHat k))
    (hdual : ∀ k, IsBDADualStep (qHat k) c_d (v k) (v (k + 1)))
    (hv0 : vStar - v 0 ∈ LinearMap.range A.toEuclideanLin) (k : ℕ) :
    v k - vStar ∈ LinearMap.range A.toEuclideanLin := by
  induction k with
  | zero => simpa only [neg_sub] using (LinearMap.range A.toEuclideanLin).neg_mem hv0
  | succ j ih =>
    convert (LinearMap.range A.toEuclideanLin).add_mem
      (isBDADualStep_sub_mem_range (hq_conc j) hcd (hrange j) (hdual j)) ih using 1; abel

private lemma bda_linear_coeff_bounds {σ a : ℝ} (hμ : 0 < μ) (hβ : 0 < β) (hμ_β : μ ≤ β)
    (hσ : 0 < σ) (hσ_a : σ ≤ a) (hcp : 2 * β ^ 2 / μ < c_p) (hcd : 2 * a ^ 2 / μ < c_d) :
    let α := σ ^ 2 / (6 * c_d * c_p) * min (1 - 2 * β ^ 2 / (μ * c_p)) (1 - 2 * a ^ 2 / (μ * c_d))
    α * (2 * β ^ 2 * c_d / σ ^ 2 + c_p) ≤ μ / 4 - a ^ 2 / (2 * c_d) ∧
      α * (c_d * (2 * β ^ 2 + c_p ^ 2) / σ ^ 2 + c_p) ≤ c_p / 2 - β ^ 2 / μ := by
  intro α; have hcp_pos : 0 < c_p := lt_trans (by positivity) hcp
  have hcd_pos : 0 < c_d := lt_of_le_of_lt (by positivity) hcd
  have hcp_mul := (div_lt_iff₀ hμ).mp hcp; have hcd_mul := (div_lt_iff₀ hμ).mp hcd
  have hσ_sq := pow_le_pow_left₀ hσ.le hσ_a 2
  have hσ_ne := hσ.ne'; have hμ_ne := hμ.ne'; have hcd_ne := hcd_pos.ne'; have hcp_ne := hcp_pos.ne'
  refine ⟨(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
      (by positivity)).trans ?_,
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
      (by positivity)).trans ?_⟩
  · rw [show σ ^ 2 / (6 * c_d * c_p) * (1 - 2 * a ^ 2 / (μ * c_d)) *
        (2 * β ^ 2 * c_d / σ ^ 2 + c_p) = (c_d * μ - 2 * a ^ 2) *
        (2 * β ^ 2 * c_d + σ ^ 2 * c_p) / (6 * μ * c_d ^ 2 * c_p) by
      field_simp [hσ_ne, hμ_ne, hcd_ne, hcp_ne], div_le_iff₀ (by positivity),
      show (μ / 4 - a ^ 2 / (2 * c_d)) * (6 * μ * c_d ^ 2 * c_p) =
        (c_d * μ - 2 * a ^ 2) * (3 / 2 * μ * c_d * c_p) by field_simp [hcd_ne]; ring]
    exact mul_le_mul_of_nonneg_left
      (by nlinarith only [hcp_mul, hcd_mul, hσ_sq, hcp_pos, hcd_pos]) (by linarith)
  · rw [show σ ^ 2 / (6 * c_d * c_p) * (1 - 2 * β ^ 2 / (μ * c_p)) *
        (c_d * (2 * β ^ 2 + c_p ^ 2) / σ ^ 2 + c_p) = (c_p * μ - 2 * β ^ 2) *
        (2 * β ^ 2 * c_d + c_d * c_p ^ 2 + σ ^ 2 * c_p) / (6 * μ * c_d * c_p ^ 2) by
      field_simp [hσ_ne, hμ_ne, hcd_ne, hcp_ne], div_le_iff₀ (by positivity),
      show (c_p / 2 - β ^ 2 / μ) * (6 * μ * c_d * c_p ^ 2) =
        (c_p * μ - 2 * β ^ 2) * (3 * c_d * c_p ^ 2) by field_simp [hμ_ne]; ring]
    have h2β_lt_cp : 2 * β < c_p := by nlinarith only [hcp_mul, hμ_β, hβ, hcp_pos]
    have hβ_sq : 2 * β ^ 2 ≤ c_p ^ 2 := by nlinarith only [h2β_lt_cp, hβ]
    have hσ_cp : σ ^ 2 ≤ c_d * c_p := by
      nlinarith only [hσ_sq, hcd_mul, hμ_β, h2β_lt_cp, hcd_pos, sq_nonneg σ]
    have ht1 := mul_le_mul_of_nonneg_right hβ_sq hcd_pos.le
    have ht2 := mul_le_mul_of_nonneg_right hσ_cp hcp_pos.le
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

/-- One-step BDA Lyapunov descent inequality. -/
theorem bda_lyapunov_step (hμ : 0 < μ) (hsc : StrongConvexOn univ μ f)
    (hp : ProblemAssumption f β h A b xStar) (hvStar : IsKKTMultiplier f h A xStar vStar)
    (hfHat : ∀ k, PrimalModelAssumption f (x k) (fHat k))
    (hqHat : ∀ k, DualModelDAAssumption f h A b (x (k + 1)) (qHat k))
    (hbda : IsBDASeq fHat h A b qHat c_p c_d x v) (hcd : 0 < c_d) (k : ℕ) :
    (μ / 4 - ‖A‖ ^ 2 / (2 * c_d)) * ‖xStar - x (k + 1)‖ ^ 2 +
        (c_p / 2 - β ^ 2 / μ) * ‖x (k + 1) - x k‖ ^ 2 ≤
      pdWeightedNormSq c_p c_d xStar vStar (x k) (v k) -
        pdWeightedNormSq c_p c_d xStar vStar (x (k + 1)) (v (k + 1)) := by
  obtain ⟨_, hs, hh_prop, _, hh_conv, _⟩ := problemAssumption_iff.mp hp
  obtain ⟨hstep_p, hstep_d⟩ := (isBDASeq_iff.mp hbda) k
  obtain ⟨hx1_bot, hx1_top, gHat, hgHat, s, hs_sub, hfoc⟩ := exists_subgrad_of_isBDAPrimalStep
    (primalModelAssumption_iff.mp (hfHat k)).1 hh_prop hh_conv hstep_p
  have hbase := composite_primal_dual_step_bound hsc hp hvStar (hqHat k) hstep_d hcd hx1_bot
    hx1_top hs_sub (show (gHat + c_p • (x (k + 1) - x k)) + s + Aᵀ.toEuclideanLin (v k) = 0 by
      rw [← hfoc]; abel)
  rw [sub_add_eq_sub_sub, inner_sub_left, real_inner_smul_left] at hbase
  have hsq := norm_add_sq_real (xStar - x (k + 1)) (x (k + 1) - x k)
  rw [show (xStar - x (k + 1)) + (x (k + 1) - x k) = xStar - x k by abel, real_inner_comm] at hsq
  have herr := primalModel_subgrad_error_bound hs (hfHat k) (x (k + 1)) gHat hgHat
  have hgrad_err : -(β ^ 2 / μ * ‖x (k + 1) - x k‖ ^ 2) - μ / 4 * ‖xStar - x (k + 1)‖ ^ 2 ≤
      ⟪gradient f (x (k + 1)) - gHat, xStar - x (k + 1)⟫ := by
    have hcs : -⟪gradient f (x (k + 1)) - gHat, xStar - x (k + 1)⟫ ≤
        ‖gHat - gradient f (x (k + 1))‖ * ‖xStar - x (k + 1)‖ := by
      linarith [real_inner_le_norm (gHat - gradient f (x (k + 1))) (xStar - x (k + 1)),
        show ⟪gHat - gradient f (x (k + 1)), xStar - x (k + 1)⟫ =
          -⟪gradient f (x (k + 1)) - gHat, xStar - x (k + 1)⟫ by rw [← inner_neg_left, neg_sub]]
    have herr_sq := (pow_le_pow_left₀ (norm_nonneg _) herr 2).trans_eq (mul_pow _ _ 2)
    refine le_of_mul_le_mul_left ?_ hμ; have hμ_ne := hμ.ne'
    rw [show μ * (-(β ^ 2 / μ * ‖x (k + 1) - x k‖ ^ 2) - μ / 4 * ‖xStar - x (k + 1)‖ ^ 2) =
      -(β ^ 2 * ‖x (k + 1) - x k‖ ^ 2) - μ ^ 2 / 4 * ‖xStar - x (k + 1)‖ ^ 2 by field_simp [hμ_ne]]
    nlinarith only [hcs, sq_nonneg (‖gHat - gradient f (x (k + 1))‖ - μ / 2 * ‖xStar - x (k + 1)‖),
      herr_sq, hμ]
  rw [pdWeightedNormSq_apply, pdWeightedNormSq_apply]; linarith [congrArg (fun u ↦ c_p / 2 * u) hsq]

/-- Sublinear convergence of BDA. -/
theorem thm_BDA_sublinear (hμ : 0 < μ) (hsc : StrongConvexOn univ μ f)
    (hp : ProblemAssumption f β h A b xStar) (hslater : HasSlaterQualification h A b)
    (hfHat : ∀ k, PrimalModelAssumption f (x k) (fHat k))
    (hqHat : ∀ k, DualModelDAAssumption f h A b (x (k + 1)) (qHat k))
    (hbda : IsBDASeq fHat h A b qHat c_p c_d x v) (hcp : 2 * β ^ 2 / μ < c_p)
    (hcd : 2 * ‖A‖ ^ 2 / μ < c_d) :
    Tendsto x atTop (𝓝 xStar) ∧
      IsBigO atTop (fun k : ℕ ↦ (1 / (k : ℝ)) * ∑ t ∈ Finset.Icc 1 k, ‖xStar - x t‖ ^ 2)
        (fun k : ℕ ↦ 1 / (k : ℝ)) ∧
      IsLittleO atTop (runningMinFromOne fun t ↦ ‖xStar - x t‖ ^ 2) (fun k : ℕ ↦ 1 / (k : ℝ)) ∧
      IsLittleO atTop (runningMin fun t ↦ ‖xStar - x t‖ ^ 2) (fun k : ℕ ↦ 1 / (k : ℝ)) := by
  obtain ⟨vStar, hvStar⟩ := exists_isKKTMultiplier_of_slater hp hslater
  have hcp_pos : 0 < c_p := lt_of_le_of_lt (by positivity) hcp
  have hcd_pos : 0 < c_d := lt_of_le_of_lt (by positivity) hcd
  have hc1_pos : 0 < μ / 4 - ‖A‖ ^ 2 / (2 * c_d) := by
    have hmul := (div_lt_iff₀ hμ).mp hcd
    linarith [(div_lt_div_iff₀ (by positivity : 0 < 2 * c_d) (by norm_num : (0 : ℝ) < 4)).mpr
      (by linarith : ‖A‖ ^ 2 * 4 < μ * (2 * c_d))]
  have hc2_pos : 0 < c_p / 2 - β ^ 2 / μ := by linarith [mul_div_assoc 2 (β ^ 2) μ, hcp]
  refine sublinear_rates_of_lyapunov hc1_pos
    (fun k ↦ pdWeightedNormSq_nonneg hcp_pos.le hcd_pos.le xStar vStar (x k) (v k)) fun k ↦ ?_
  linarith [bda_lyapunov_step hμ hsc hp hvStar hfHat hqHat hbda hcd_pos k,
    show 0 ≤ (c_p / 2 - β ^ 2 / μ) * ‖x (k + 1) - x k‖ ^ 2 by positivity]

/-- Linear convergence of BDA when `h = 0` and `A ≠ 0`. -/
theorem thm_BDA_linear (hA : A ≠ 0) (hμ : 0 < μ) (hsc : StrongConvexOn univ μ f)
    (hp : ProblemAssumption f β 0 A b xStar) (hfHat : ∀ k, PrimalModelAssumption f (x k) (fHat k))
    (hqHat : ∀ k, DualModelDAAssumption f 0 A b (x (k + 1)) (qHat k))
    (hrange : ∀ k, DualSubgradInRangeAssumption A (qHat k))
    (hbda : IsBDASeq fHat 0 A b qHat c_p c_d x v) (hcp : 2 * β ^ 2 / μ < c_p)
    (hcd : 2 * ‖A‖ ^ 2 / μ < c_d) :
    bdaLinearRate A μ β c_p c_d ∈ Ioo 0 1 ∧
      (∃ vStar : EuclideanSpace ℝ (Fin m), IsKKTMultiplier f 0 A xStar vStar ∧
        vStar - v 0 ∈ LinearMap.range A.toEuclideanLin) ∧
      ∀ vStar : EuclideanSpace ℝ (Fin m), IsKKTMultiplier f 0 A xStar vStar →
        vStar - v 0 ∈ LinearMap.range A.toEuclideanLin →
        ∀ k : ℕ, pdWeightedNormSq c_p c_d xStar vStar (x (k + 1)) (v (k + 1)) ≤
            (1 - bdaLinearRate A μ β c_p c_d) * pdWeightedNormSq c_p c_d xStar vStar (x k) (v k) ∧
          pdWeightedNormSq c_p c_d xStar vStar (x k) (v k) ≤
            (1 - bdaLinearRate A μ β c_p c_d) ^ k *
              pdWeightedNormSq c_p c_d xStar vStar (x 0) (v 0) := by
  obtain ⟨hf_conv, hs, _, _, _, _⟩ := problemAssumption_iff.mp hp
  obtain ⟨hβ, hf_diff, hgrad_lip⟩ := isBetaSmooth_iff.mp hs
  have hrate_mem := bdaLinearRate_mem_Ioo hA hμ hsc hs hcp hcd
  refine ⟨hrate_mem, lemma_vstar_in_range_of_forall_ne_top hp (fun _ ↦ EReal.zero_ne_top) (v 0),
    fun vStar hvStar hv0 ↦ ?_⟩
  have hσ_pos := Matrix.minPosSingularValue_pos_iff.mpr hA
  have hcp_pos : 0 < c_p := lt_trans (by positivity) hcp
  have hcd_pos : 0 < c_d := lt_of_le_of_lt (by positivity) hcd
  obtain ⟨hcoeff1, hcoeff2⟩ := bda_linear_coeff_bounds hμ hβ
    (mu_le_beta_of_matrix_ne_zero hA hsc hs) hσ_pos (Matrix.minPosSingularValue_le_opNorm A)
    hcp hcd
  have hone_step : ∀ j : ℕ, pdWeightedNormSq c_p c_d xStar vStar (x (j + 1)) (v (j + 1)) ≤
      (1 - bdaLinearRate A μ β c_p c_d) * pdWeightedNormSq c_p c_d xStar vStar (x j) (v j) := by
    intro j; have hlyap := bda_lyapunov_step hμ hsc hp hvStar hfHat hqHat hbda hcd_pos j
    have hvj_range := dual_iterates_sub_mem_range
      (fun t ↦ (dualModelDAAssumption_iff.mp (hqHat t)).1) hcd_pos hrange
      (fun t ↦ ((isBDASeq_iff.mp hbda) t).2) hv0 j
    obtain ⟨gHat, hgHat, hfoc⟩ := exists_subgrad_of_isBDAPrimalStep_zero_h
      (primalModelAssumption_iff.mp (hfHat j)).1 ((isBDASeq_iff.mp hbda) j).1
    have hAT_diff : Aᵀ.toEuclideanLin (v j - vStar) =
        (gradient f xStar - gHat) - c_p • (x (j + 1) - x j) := by
      rw [map_sub, eq_neg_of_add_eq_zero_right hfoc,
        eq_neg_of_add_eq_zero_right (hvStar.gradient_add_eq_zero hf_conv hf_diff)]; abel
    have hAT_sq : ‖Aᵀ.toEuclideanLin (v j - vStar)‖ ^ 2 ≤ 4 * β ^ 2 * ‖xStar - x (j + 1)‖ ^ 2 +
        (4 * β ^ 2 + 2 * c_p ^ 2) * ‖x (j + 1) - x j‖ ^ 2 := by
      have h1 := norm_add_sq_le_two_mul (gradient f xStar - gHat) (-(c_p • (x (j + 1) - x j)))
      rw [← sub_eq_add_neg, norm_neg, norm_smul, Real.norm_of_nonneg hcp_pos.le, mul_pow] at h1
      have h2 := norm_add_sq_le_two_mul (gradient f xStar - gradient f (x (j + 1)))
        (gradient f (x (j + 1)) - gHat)
      rw [show (gradient f xStar - gradient f (x (j + 1))) + (gradient f (x (j + 1)) - gHat) =
        gradient f xStar - gHat by abel] at h2
      have hsm_sq := (pow_le_pow_left₀ (norm_nonneg _) (hgrad_lip xStar (x (j + 1))) 2).trans_eq
        (mul_pow _ _ 2)
      have herr := primalModel_subgrad_error_bound hs (hfHat j) (x (j + 1)) gHat hgHat
      rw [norm_sub_rev] at herr
      rw [hAT_diff]; linarith [(pow_le_pow_left₀ (norm_nonneg _) herr 2).trans_eq (mul_pow _ _ 2)]
    have hv_sq : A.minPosSingularValue ^ 2 * ‖vStar - v j‖ ^ 2 ≤
        ‖Aᵀ.toEuclideanLin (v j - vStar)‖ ^ 2 := by
      rw [norm_sub_rev vStar (v j)]; exact (mul_pow _ _ 2).symm.trans_le (pow_le_pow_left₀
        (mul_nonneg hσ_pos.le (norm_nonneg _))
        (Matrix.minPosSingularValue_mul_norm_le_norm_transpose_of_mem_range hvj_range) 2)
    have hv_bound : c_d / 2 * ‖vStar - v j‖ ^ 2 ≤
        (2 * β ^ 2 * c_d / A.minPosSingularValue ^ 2) * ‖xStar - x (j + 1)‖ ^ 2 +
          (c_d * (2 * β ^ 2 + c_p ^ 2) / A.minPosSingularValue ^ 2) * ‖x (j + 1) - x j‖ ^ 2 := by
      refine le_of_mul_le_mul_left ?_ (sq_pos_of_pos hσ_pos); have hσ_ne := hσ_pos.ne'
      rw [show A.minPosSingularValue ^ 2 * (c_d / 2 * ‖vStar - v j‖ ^ 2) =
          c_d / 2 * (A.minPosSingularValue ^ 2 * ‖vStar - v j‖ ^ 2) by ring,
        show A.minPosSingularValue ^ 2 *
          ((2 * β ^ 2 * c_d / A.minPosSingularValue ^ 2) * ‖xStar - x (j + 1)‖ ^ 2 +
            (c_d * (2 * β ^ 2 + c_p ^ 2) / A.minPosSingularValue ^ 2) * ‖x (j + 1) - x j‖ ^ 2) =
          c_d / 2 * (4 * β ^ 2 * ‖xStar - x (j + 1)‖ ^ 2 +
            (4 * β ^ 2 + 2 * c_p ^ 2) * ‖x (j + 1) - x j‖ ^ 2) by field_simp [hσ_ne]; ring]
      exact mul_le_mul_of_nonneg_left (hv_sq.trans hAT_sq) (by positivity)
    have htri := norm_add_sq_le_two_mul (xStar - x (j + 1)) (x (j + 1) - x j)
    rw [show (xStar - x (j + 1)) + (x (j + 1) - x j) = xStar - x j by abel] at htri
    have hpd_le : pdWeightedNormSq c_p c_d xStar vStar (x j) (v j) ≤
        (2 * β ^ 2 * c_d / A.minPosSingularValue ^ 2 + c_p) * ‖xStar - x (j + 1)‖ ^ 2 +
          (c_d * (2 * β ^ 2 + c_p ^ 2) / A.minPosSingularValue ^ 2 + c_p) *
            ‖x (j + 1) - x j‖ ^ 2 := by
      rw [pdWeightedNormSq_apply]
      linarith [mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ c_p / 2)]
    have hc1 := mul_le_mul_of_nonneg_right hcoeff1 (sq_nonneg ‖xStar - x (j + 1)‖)
    have hc2 := mul_le_mul_of_nonneg_right hcoeff2 (sq_nonneg ‖x (j + 1) - x j‖)
    rw [← bdaLinearRate_def] at hc1 hc2
    linarith [mul_le_mul_of_nonneg_left hpd_le hrate_mem.1.le]
  exact fun k ↦ ⟨hone_step k, geometric_decay_of_step
    (fun j ↦ pdWeightedNormSq c_p c_d xStar vStar (x j) (v j))
    (sub_nonneg.mpr hrate_mem.2.le) hone_step k⟩

/-- **Theorem 3.1 (Convergence of BDA).** Combined sublinear convergence for
composite objectives and linear primal-dual convergence when `h = 0` and `A ≠ 0`. -/
theorem thm_BDA (hμ : 0 < μ) (hsc : StrongConvexOn univ μ f)
    (hp : ProblemAssumption f β h A b xStar) (hslater : HasSlaterQualification h A b)
    (hfHat : ∀ k, PrimalModelAssumption f (x k) (fHat k))
    (hqHat : ∀ k, DualModelDAAssumption f h A b (x (k + 1)) (qHat k))
    (hbda : IsBDASeq fHat h A b qHat c_p c_d x v) (hcp : 2 * β ^ 2 / μ < c_p)
    (hcd : 2 * ‖A‖ ^ 2 / μ < c_d) :
    (Tendsto x atTop (𝓝 xStar) ∧
      IsBigO atTop (fun k : ℕ ↦ (1 / (k : ℝ)) * ∑ t ∈ Finset.Icc 1 k, ‖xStar - x t‖ ^ 2)
        (fun k : ℕ ↦ 1 / (k : ℝ)) ∧
      IsLittleO atTop (runningMinFromOne fun t ↦ ‖xStar - x t‖ ^ 2) (fun k : ℕ ↦ 1 / (k : ℝ)) ∧
      IsLittleO atTop (runningMin fun t ↦ ‖xStar - x t‖ ^ 2) (fun k : ℕ ↦ 1 / (k : ℝ))) ∧
    (h = 0 → A ≠ 0 → (∀ k, DualSubgradInRangeAssumption A (qHat k)) →
      bdaLinearRate A μ β c_p c_d ∈ Ioo 0 1 ∧
      (∃ vStar : EuclideanSpace ℝ (Fin m), IsKKTMultiplier f h A xStar vStar ∧
        vStar - v 0 ∈ LinearMap.range A.toEuclideanLin) ∧
      ∀ vStar : EuclideanSpace ℝ (Fin m), IsKKTMultiplier f h A xStar vStar →
        vStar - v 0 ∈ LinearMap.range A.toEuclideanLin →
        ∀ k : ℕ, pdWeightedNormSq c_p c_d xStar vStar (x (k + 1)) (v (k + 1)) ≤
            (1 - bdaLinearRate A μ β c_p c_d) * pdWeightedNormSq c_p c_d xStar vStar (x k) (v k) ∧
          pdWeightedNormSq c_p c_d xStar vStar (x k) (v k) ≤
            (1 - bdaLinearRate A μ β c_p c_d) ^ k *
              pdWeightedNormSq c_p c_d xStar vStar (x 0) (v 0)) := by
  refine ⟨thm_BDA_sublinear hμ hsc hp hslater hfHat hqHat hbda hcp hcd, ?_⟩
  rintro rfl hA hrange; exact thm_BDA_linear hA hμ hsc hp hfHat hqHat hrange hbda hcp hcd

/-! ### 3. Theorem 3.2 (Convergence of BDA-D) -/

/-- One-step BDA-D Lyapunov descent inequality. -/
theorem bdad_lyapunov_step (hsc : StrongConvexOn univ μ f)
    (hp : ProblemAssumption f β h A b xStar) (hvStar : IsKKTMultiplier f h A xStar vStar)
    (hqHat : ∀ k, DualModelDAAssumption f h A b (x (k + 1)) (qHat k))
    (hbdad : IsBDADSeq f h A b qHat c_d x v) (hcd : 0 < c_d) (k : ℕ) :
    (μ / 2 - ‖A‖ ^ 2 / (2 * c_d)) * ‖xStar - x (k + 1)‖ ^ 2 ≤
      c_d / 2 * (‖vStar - v k‖ ^ 2 - ‖vStar - v (k + 1)‖ ^ 2) := by
  obtain ⟨hf_conv, hs, hh_prop, _, hh_conv, _⟩ := problemAssumption_iff.mp hp
  obtain ⟨hstep_p, hstep_d⟩ := (isBDADSeq_iff.mp hbdad) k
  obtain ⟨hx1_bot, hx1_top, s, hs_sub, hfoc⟩ :=
    exists_subgrad_of_isDAPrimalStep hf_conv (isBetaSmooth_iff.mp hs).2.1 hh_prop hh_conv hstep_p
  have hbase := composite_primal_dual_step_bound hsc hp hvStar (hqHat k) hstep_d hcd hx1_bot
    hx1_top hs_sub hfoc
  rw [sub_self, inner_zero_left, add_zero] at hbase; linarith

/-- Sublinear convergence of BDA-D. -/
theorem thm_BDA_D_sublinear (hμ : 0 < μ) (hsc : StrongConvexOn univ μ f)
    (hp : ProblemAssumption f β h A b xStar) (hslater : HasSlaterQualification h A b)
    (hqHat : ∀ k, DualModelDAAssumption f h A b (x (k + 1)) (qHat k))
    (hbdad : IsBDADSeq f h A b qHat c_d x v) (hcd : ‖A‖ ^ 2 / μ < c_d) :
    Tendsto x atTop (𝓝 xStar) ∧
      IsBigO atTop (fun k : ℕ ↦ (1 / (k : ℝ)) * ∑ t ∈ Finset.Icc 1 k, ‖xStar - x t‖ ^ 2)
        (fun k : ℕ ↦ 1 / (k : ℝ)) ∧
      IsLittleO atTop (runningMinFromOne fun t ↦ ‖xStar - x t‖ ^ 2) (fun k : ℕ ↦ 1 / (k : ℝ)) ∧
      IsLittleO atTop (runningMin fun t ↦ ‖xStar - x t‖ ^ 2) (fun k : ℕ ↦ 1 / (k : ℝ)) := by
  obtain ⟨vStar, hvStar⟩ := exists_isKKTMultiplier_of_slater hp hslater
  have hcd_pos : 0 < c_d := lt_of_le_of_lt (by positivity) hcd
  have hc1_pos : 0 < μ / 2 - ‖A‖ ^ 2 / (2 * c_d) := by
    have hmul := (div_lt_iff₀ hμ).mp hcd
    linarith [(div_lt_div_iff₀ (by positivity : 0 < 2 * c_d) (by norm_num : (0 : ℝ) < 2)).mpr
      (by linarith : ‖A‖ ^ 2 * 2 < μ * (2 * c_d))]
  refine sublinear_rates_of_lyapunov (V := fun k ↦ c_d / 2 * ‖vStar - v k‖ ^ 2) hc1_pos
    (fun k ↦ by positivity) fun k ↦ ?_
  linarith [bdad_lyapunov_step hsc hp hvStar hqHat hbdad hcd_pos k]

/-- Linear convergence of BDA-D when `h = 0` and `A ≠ 0`. -/
theorem thm_BDA_D_linear (hA : A ≠ 0) (hμ : 0 < μ) (hsc : StrongConvexOn univ μ f)
    (hp : ProblemAssumption f β 0 A b xStar)
    (hqHat : ∀ k, DualModelDAAssumption f 0 A b (x (k + 1)) (qHat k))
    (hrange : ∀ k, DualSubgradInRangeAssumption A (qHat k))
    (hbdad : IsBDADSeq f 0 A b qHat c_d x v) (hcd : ‖A‖ ^ 2 / μ < c_d) :
    bdadLinearRate A μ β c_d ∈ Ioo 0 1 ∧
      (∃ vStar : EuclideanSpace ℝ (Fin m), IsKKTMultiplier f 0 A xStar vStar ∧
        vStar - v 0 ∈ LinearMap.range A.toEuclideanLin) ∧
      ∀ vStar : EuclideanSpace ℝ (Fin m), IsKKTMultiplier f 0 A xStar vStar →
        vStar - v 0 ∈ LinearMap.range A.toEuclideanLin →
        ∀ k : ℕ, ‖xStar - x (k + 1)‖ ^ 2 ≤
            c_d / (μ - ‖A‖ ^ 2 / c_d) * (1 - bdadLinearRate A μ β c_d) ^ k * ‖vStar - v 0‖ ^ 2 ∧
          ‖vStar - v k‖ ^ 2 ≤ (1 - bdadLinearRate A μ β c_d) ^ k * ‖vStar - v 0‖ ^ 2 := by
  obtain ⟨hf_conv, hs, _, _, _, _⟩ := problemAssumption_iff.mp hp
  obtain ⟨hβ, hf_diff, hgrad_lip⟩ := isBetaSmooth_iff.mp hs
  have hrate_mem := bdadLinearRate_mem_Ioo hA hμ hsc hs hcd
  refine ⟨hrate_mem, lemma_vstar_in_range_of_forall_ne_top hp (fun _ ↦ EReal.zero_ne_top) (v 0),
    fun vStar hvStar hv0 ↦ ?_⟩
  have hσ_pos := Matrix.minPosSingularValue_pos_iff.mpr hA
  have hcd_pos : 0 < c_d := lt_of_le_of_lt (by positivity) hcd
  have hcd_mul := (div_lt_iff₀ hμ).mp hcd
  set δ : ℝ := μ - ‖A‖ ^ 2 / c_d with hδ_def
  have hδ_pos : 0 < δ := sub_pos.mpr ((div_lt_iff₀ hcd_pos).mpr (by linarith))
  have hx_le_v_diff : ∀ j : ℕ,
      δ / c_d * ‖xStar - x (j + 1)‖ ^ 2 ≤ ‖vStar - v j‖ ^ 2 - ‖vStar - v (j + 1)‖ ^ 2 := fun j ↦ by
    have hmul := mul_le_mul_of_nonneg_left
      (bdad_lyapunov_step hsc hp hvStar hqHat hbdad hcd_pos j) (by positivity : 0 ≤ 2 / c_d)
    have hcd_ne := hcd_pos.ne'
    rwa [show 2 / c_d * ((μ / 2 - ‖A‖ ^ 2 / (2 * c_d)) * ‖xStar - x (j + 1)‖ ^ 2) =
        δ / c_d * ‖xStar - x (j + 1)‖ ^ 2 by rw [hδ_def]; field_simp [hcd_ne],
      show 2 / c_d * (c_d / 2 * (‖vStar - v j‖ ^ 2 - ‖vStar - v (j + 1)‖ ^ 2)) =
        ‖vStar - v j‖ ^ 2 - ‖vStar - v (j + 1)‖ ^ 2 by field_simp [hcd_ne]] at hmul
  have hv_step : ∀ j : ℕ,
      ‖vStar - v (j + 1)‖ ^ 2 ≤ (1 - bdadLinearRate A μ β c_d) * ‖vStar - v j‖ ^ 2 := fun j ↦ by
    have hvj_range := dual_iterates_sub_mem_range
      (fun t ↦ (dualModelDAAssumption_iff.mp (hqHat t)).1) hcd_pos hrange
      (fun t ↦ ((isBDADSeq_iff.mp hbdad) t).2) hv0 j
    have hfoc := exists_subgrad_of_isDAPrimalStep_zero_h hf_conv hf_diff
      ((isBDADSeq_iff.mp hbdad) j).1
    have hv_le : A.minPosSingularValue * ‖vStar - v j‖ ≤ β * ‖xStar - x (j + 1)‖ := by
      rw [norm_sub_rev vStar (v j)]
      refine (Matrix.minPosSingularValue_mul_norm_le_norm_transpose_of_mem_range hvj_range).trans ?_
      rw [map_sub, eq_neg_of_add_eq_zero_right hfoc,
        eq_neg_of_add_eq_zero_right (hvStar.gradient_add_eq_zero hf_conv hf_diff),
        show -gradient f (x (j + 1)) - -gradient f xStar =
          gradient f xStar - gradient f (x (j + 1)) by abel]
      exact hgrad_lip xStar (x (j + 1))
    have hv_sq : A.minPosSingularValue ^ 2 / β ^ 2 * ‖vStar - v j‖ ^ 2 ≤
        ‖xStar - x (j + 1)‖ ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hβ)]
      have hsq := pow_le_pow_left₀ (mul_nonneg hσ_pos.le (norm_nonneg _)) hv_le 2
      linarith [mul_pow A.minPosSingularValue ‖vStar - v j‖ 2, mul_pow β ‖xStar - x (j + 1)‖ 2]
    have hmul := mul_le_mul_of_nonneg_left hv_sq (by positivity : 0 ≤ δ / c_d)
    rw [show δ / c_d * (A.minPosSingularValue ^ 2 / β ^ 2 * ‖vStar - v j‖ ^ 2) =
      bdadLinearRate A μ β c_d * ‖vStar - v j‖ ^ 2 by rw [bdadLinearRate_def, ← hδ_def]; ring]
      at hmul
    linarith [hx_le_v_diff j]
  have hv_pow := geometric_decay_of_step (fun j ↦ ‖vStar - v j‖ ^ 2)
    (sub_nonneg.mpr hrate_mem.2.le) hv_step
  refine fun k ↦ ⟨?_, hv_pow k⟩
  have hmul := mul_le_mul_of_nonneg_left
    (show δ / c_d * ‖xStar - x (k + 1)‖ ^ 2 ≤
      (1 - bdadLinearRate A μ β c_d) ^ k * ‖vStar - v 0‖ ^ 2 by
      linarith [hx_le_v_diff k, hv_pow k, sq_nonneg ‖vStar - v (k + 1)‖])
    (by positivity : 0 ≤ c_d / δ)
  have hcd_ne := hcd_pos.ne'; have hδ_ne := hδ_pos.ne'
  rwa [show c_d / δ * (δ / c_d * ‖xStar - x (k + 1)‖ ^ 2) = ‖xStar - x (k + 1)‖ ^ 2 by
    field_simp [hcd_ne, hδ_ne], ← mul_assoc] at hmul

/-- **Theorem 3.2 (Convergence of BDA-D).** Combined sublinear convergence for
composite objectives and linear primal and dual convergence when `h = 0` and `A ≠ 0`. -/
theorem thm_BDA_D (hμ : 0 < μ) (hsc : StrongConvexOn univ μ f)
    (hp : ProblemAssumption f β h A b xStar) (hslater : HasSlaterQualification h A b)
    (hqHat : ∀ k, DualModelDAAssumption f h A b (x (k + 1)) (qHat k))
    (hbdad : IsBDADSeq f h A b qHat c_d x v) (hcd : ‖A‖ ^ 2 / μ < c_d) :
    (Tendsto x atTop (𝓝 xStar) ∧
      IsBigO atTop (fun k : ℕ ↦ (1 / (k : ℝ)) * ∑ t ∈ Finset.Icc 1 k, ‖xStar - x t‖ ^ 2)
        (fun k : ℕ ↦ 1 / (k : ℝ)) ∧
      IsLittleO atTop (runningMinFromOne fun t ↦ ‖xStar - x t‖ ^ 2) (fun k : ℕ ↦ 1 / (k : ℝ)) ∧
      IsLittleO atTop (runningMin fun t ↦ ‖xStar - x t‖ ^ 2) (fun k : ℕ ↦ 1 / (k : ℝ))) ∧
    (h = 0 → A ≠ 0 → (∀ k, DualSubgradInRangeAssumption A (qHat k)) →
      bdadLinearRate A μ β c_d ∈ Ioo 0 1 ∧
      (∃ vStar : EuclideanSpace ℝ (Fin m), IsKKTMultiplier f h A xStar vStar ∧
        vStar - v 0 ∈ LinearMap.range A.toEuclideanLin) ∧
      ∀ vStar : EuclideanSpace ℝ (Fin m), IsKKTMultiplier f h A xStar vStar →
        vStar - v 0 ∈ LinearMap.range A.toEuclideanLin →
        ∀ k : ℕ, ‖xStar - x (k + 1)‖ ^ 2 ≤
            c_d / (μ - ‖A‖ ^ 2 / c_d) * (1 - bdadLinearRate A μ β c_d) ^ k * ‖vStar - v 0‖ ^ 2 ∧
          ‖vStar - v k‖ ^ 2 ≤ (1 - bdadLinearRate A μ β c_d) ^ k * ‖vStar - v 0‖ ^ 2) := by
  refine ⟨thm_BDA_D_sublinear hμ hsc hp hslater hqHat hbdad hcd, ?_⟩
  rintro rfl hA hrange; exact thm_BDA_D_linear hA hμ hsc hp hqHat hrange hbdad hcd

/-! ### 4. Remark 2 specializations and non-vacuity witness -/

/-- The first-order cutting plane `linearPrimalCut f xk` satisfies `PrimalModelAssumption`. -/
theorem primalModelAssumption_linearPrimalCut (hconv : ConvexOn ℝ univ f)
    (hdiff : Differentiable ℝ f) (xk : EuclideanSpace ℝ (Fin n)) :
    PrimalModelAssumption f xk (linearPrimalCut f xk) := by
  rw [← show cuttingPlanePrimalModel f (fun _ ↦ xk) {0} (Finset.singleton_nonempty 0) =
    linearPrimalCut f xk from funext fun z ↦ by
      rw [cuttingPlanePrimalModel_eq_sup', Finset.sup'_singleton]]
  exact primalModelAssumption_cuttingPlane hconv hdiff (fun _ ↦ xk)
    (Finset.singleton_nonempty 0) (Finset.mem_singleton_self 0)

/-- Equivalence of `IsBDAPSeq` with `IsBDASeq` for `qHat k = approxDualCut f h A b (x (k + 1))`. -/
theorem isBDAPSeq_iff_isBDASeq_approxDualCut (f : EuclideanSpace ℝ (Fin n) → ℝ) (hcd : 0 < c_d) :
    IsBDAPSeq fHat h A b c_p c_d⁻¹ x v ↔
      IsBDASeq fHat h A b (fun k ↦ approxDualCut f h A b (x (k + 1))) c_p c_d x v :=
  (isBDAPSeq_iff.trans (forall_congr' fun k ↦ and_congr_right'
    (isBDADualStep_approxDualCut_iff hcd (x (k + 1)) (v k) (v (k + 1))).symm)).trans
    isBDASeq_iff.symm

/-- Remark 2 sublinear specialization for the primal-dual gradient method. -/
theorem primalDualGrad_sublinear (hμ : 0 < μ) (hsc : StrongConvexOn univ μ f)
    (hp : ProblemAssumption f β h A b xStar) (hslater : HasSlaterQualification h A b)
    (hpdg : IsBDAPSeq (fun k ↦ linearPrimalCut f (x k)) h A b c_p c_d⁻¹ x v)
    (hcp : 2 * β ^ 2 / μ < c_p) (hcd : 2 * ‖A‖ ^ 2 / μ < c_d) :
    Tendsto x atTop (𝓝 xStar) ∧
      IsBigO atTop (fun k : ℕ ↦ (1 / (k : ℝ)) * ∑ t ∈ Finset.Icc 1 k, ‖xStar - x t‖ ^ 2)
        (fun k : ℕ ↦ 1 / (k : ℝ)) ∧
      IsLittleO atTop (runningMinFromOne fun t ↦ ‖xStar - x t‖ ^ 2) (fun k : ℕ ↦ 1 / (k : ℝ)) ∧
      IsLittleO atTop (runningMin fun t ↦ ‖xStar - x t‖ ^ 2) (fun k : ℕ ↦ 1 / (k : ℝ)) := by
  obtain ⟨hf_conv, hs, hh_prop, _, hh_conv, _⟩ := problemAssumption_iff.mp hp
  have hfHat := fun k ↦ primalModelAssumption_linearPrimalCut hf_conv (isBetaSmooth_iff.mp hs).2.1
    (x k)
  have hbda := (isBDAPSeq_iff_isBDASeq_approxDualCut f (lt_of_le_of_lt (by positivity) hcd)).mp hpdg
  refine thm_BDA_sublinear hμ hsc hp hslater hfHat (fun k ↦ ?_) hbda hcp hcd
  obtain ⟨hbot, htop, _⟩ := exists_subgrad_of_isBDAPrimalStep
    (primalModelAssumption_iff.mp (hfHat k)).1 hh_prop hh_conv ((isBDASeq_iff.mp hbda) k).1
  exact dualModelDAAssumption_approxDualCut f A b hbot htop

/-- Remark 2 linear specialization for the primal-dual gradient method when `h = 0` and `A ≠ 0`. -/
theorem primalDualGrad_linear (hA : A ≠ 0) (hμ : 0 < μ) (hsc : StrongConvexOn univ μ f)
    (hp : ProblemAssumption f β 0 A b xStar)
    (hpdg : IsBDAPSeq (fun k ↦ linearPrimalCut f (x k)) 0 A b c_p c_d⁻¹ x v)
    (hcp : 2 * β ^ 2 / μ < c_p) (hcd : 2 * ‖A‖ ^ 2 / μ < c_d) :
    bdaLinearRate A μ β c_p c_d ∈ Ioo 0 1 ∧
      (∃ vStar : EuclideanSpace ℝ (Fin m), IsKKTMultiplier f 0 A xStar vStar ∧
        vStar - v 0 ∈ LinearMap.range A.toEuclideanLin) ∧
      ∀ vStar : EuclideanSpace ℝ (Fin m), IsKKTMultiplier f 0 A xStar vStar →
        vStar - v 0 ∈ LinearMap.range A.toEuclideanLin →
        ∀ k : ℕ, pdWeightedNormSq c_p c_d xStar vStar (x (k + 1)) (v (k + 1)) ≤
            (1 - bdaLinearRate A μ β c_p c_d) * pdWeightedNormSq c_p c_d xStar vStar (x k) (v k) ∧
          pdWeightedNormSq c_p c_d xStar vStar (x k) (v k) ≤
            (1 - bdaLinearRate A μ β c_p c_d) ^ k *
              pdWeightedNormSq c_p c_d xStar vStar (x 0) (v 0) := by
  obtain ⟨hf_conv, hs, _, _, _, hopt⟩ := problemAssumption_iff.mp hp
  have hfeas : ∃ z, IsFeasible A b z := ⟨xStar, isFeasible_iff.mpr (isPrimalOpt_iff.mp hopt).1⟩
  exact thm_BDA_linear hA hμ hsc hp
    (fun k ↦ primalModelAssumption_linearPrimalCut hf_conv (isBetaSmooth_iff.mp hs).2.1 (x k))
    (fun _ ↦ dualModelDAAssumption_approxDualCut f A b EReal.zero_ne_bot EReal.zero_ne_top)
    (fun k ↦ dualSubgradInRange_approxDualCut f 0 hfeas (x (k + 1)))
    ((isBDAPSeq_iff_isBDASeq_approxDualCut f (lt_of_le_of_lt (by positivity) hcd)).mp hpdg) hcp hcd

/-- Equivalence of `IsDASeq` with `IsBDADSeq` for `qHat k = approxDualCut f h A b (x (k + 1))`. -/
theorem isDASeq_iff_isBDADSeq_approxDualCut (hcd : 0 < c_d) :
    IsDASeq f h A b c_d⁻¹ x v ↔
      IsBDADSeq f h A b (fun k ↦ approxDualCut f h A b (x (k + 1))) c_d x v :=
  (isDASeq_iff.trans (forall_congr' fun k ↦ and_congr_right'
    (isBDADualStep_approxDualCut_iff hcd (x (k + 1)) (v k) (v (k + 1))).symm)).trans
    isBDADSeq_iff.symm

/-- Remark 2 sublinear specialization for classical dual ascent (`IsDASeq`). -/
theorem da_sublinear (hμ : 0 < μ) (hsc : StrongConvexOn univ μ f)
    (hp : ProblemAssumption f β h A b xStar) (hslater : HasSlaterQualification h A b)
    (hda : IsDASeq f h A b c_d⁻¹ x v) (hcd : ‖A‖ ^ 2 / μ < c_d) :
    Tendsto x atTop (𝓝 xStar) ∧
      IsBigO atTop (fun k : ℕ ↦ (1 / (k : ℝ)) * ∑ t ∈ Finset.Icc 1 k, ‖xStar - x t‖ ^ 2)
        (fun k : ℕ ↦ 1 / (k : ℝ)) ∧
      IsLittleO atTop (runningMinFromOne fun t ↦ ‖xStar - x t‖ ^ 2) (fun k : ℕ ↦ 1 / (k : ℝ)) ∧
      IsLittleO atTop (runningMin fun t ↦ ‖xStar - x t‖ ^ 2) (fun k : ℕ ↦ 1 / (k : ℝ)) := by
  obtain ⟨hf_conv, hs, hh_prop, _, hh_conv, _⟩ := problemAssumption_iff.mp hp
  have hbdad := (isDASeq_iff_isBDADSeq_approxDualCut (lt_of_le_of_lt (by positivity) hcd)).mp hda
  refine thm_BDA_D_sublinear hμ hsc hp hslater (fun k ↦ ?_) hbdad hcd
  obtain ⟨hbot, htop, _⟩ := exists_subgrad_of_isDAPrimalStep hf_conv
    (isBetaSmooth_iff.mp hs).2.1 hh_prop hh_conv ((isBDADSeq_iff.mp hbdad) k).1
  exact dualModelDAAssumption_approxDualCut f A b hbot htop

/-- Remark 2 linear specialization for classical dual ascent when `h = 0` and `A ≠ 0`. -/
theorem da_linear (hA : A ≠ 0) (hμ : 0 < μ) (hsc : StrongConvexOn univ μ f)
    (hp : ProblemAssumption f β 0 A b xStar) (hda : IsDASeq f 0 A b c_d⁻¹ x v)
    (hcd : ‖A‖ ^ 2 / μ < c_d) :
    bdadLinearRate A μ β c_d ∈ Ioo 0 1 ∧
      (∃ vStar : EuclideanSpace ℝ (Fin m), IsKKTMultiplier f 0 A xStar vStar ∧
        vStar - v 0 ∈ LinearMap.range A.toEuclideanLin) ∧
      ∀ vStar : EuclideanSpace ℝ (Fin m), IsKKTMultiplier f 0 A xStar vStar →
        vStar - v 0 ∈ LinearMap.range A.toEuclideanLin →
        ∀ k : ℕ, ‖xStar - x (k + 1)‖ ^ 2 ≤
            c_d / (μ - ‖A‖ ^ 2 / c_d) * (1 - bdadLinearRate A μ β c_d) ^ k * ‖vStar - v 0‖ ^ 2 ∧
          ‖vStar - v k‖ ^ 2 ≤ (1 - bdadLinearRate A μ β c_d) ^ k * ‖vStar - v 0‖ ^ 2 := by
  have hopt := (problemAssumption_iff.mp hp).2.2.2.2.2
  have hfeas : ∃ z, IsFeasible A b z := ⟨xStar, isFeasible_iff.mpr (isPrimalOpt_iff.mp hopt).1⟩
  exact thm_BDA_D_linear hA hμ hsc hp
    (fun _ ↦ dualModelDAAssumption_approxDualCut f A b EReal.zero_ne_bot EReal.zero_ne_top)
    (fun k ↦ dualSubgradInRange_approxDualCut f 0 hfeas (x (k + 1)))
    ((isDASeq_iff_isBDADSeq_approxDualCut (lt_of_le_of_lt (by positivity) hcd)).mp hda) hcd

private lemma hasGradientAt_half_norm_sq (z : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) z z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.congr_fderiv
    (by ext w; simp : _ = (2 : ℝ) • innerSL ℝ z)).const_mul (1 / 2 : ℝ) using 1; ext w; simp

/-- Concrete rank-deficient (`m = 1, n = 2`) Polyak-bundle witness jointly satisfying all hypotheses
of `thm_BDA_linear` with `x 0 = 0 ≠ xStar` and `v 0 = 0`. -/
theorem exists_nontrivial_bda_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (fHat : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (A : Matrix (Fin 1) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 1))
      (qHat : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ) (xStar : EuclideanSpace ℝ (Fin 2))
      (x : ℕ → EuclideanSpace ℝ (Fin 2)) (v : ℕ → EuclideanSpace ℝ (Fin 1)),
      A ≠ 0 ∧ x 0 ≠ xStar ∧ v 0 = 0 ∧ StrongConvexOn univ 1 f ∧ ProblemAssumption f 1 0 A b xStar ∧
      (∀ k, PrimalModelAssumption f (x k) (fHat k)) ∧
      (∀ k, DualModelDAAssumption f 0 A b (x (k + 1)) (qHat k)) ∧
      (∀ k, DualSubgradInRangeAssumption A (qHat k)) ∧
      IsBDASeq fHat 0 A b qHat 3 9 x v ∧ 2 * (1 : ℝ) ^ 2 / 1 < 3 ∧ 2 * ‖A‖ ^ 2 / 1 < 9 := by
  classical
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ 1 / 2 * ‖z‖ ^ 2
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (2 : ℝ))
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hdiff : Differentiable ℝ f := fun z ↦ (hasGradientAt_half_norm_sq z).differentiableAt
  have hgrad : ∀ z, gradient f z = z := fun z ↦ (hasGradientAt_half_norm_sq z).gradient
  have hsc : StrongConvexOn univ 1 f := (strongConvexOn_univ_iff_gradient_mono hdiff).mpr
    fun z w ↦ by rw [hgrad z, hgrad w, one_mul, real_inner_self_eq_norm_sq]
  have hconv : ConvexOn ℝ univ f := (strongConvexOn_zero.mp
    ((strongConvexOn_univ_iff_gradient_mono hdiff).mpr fun z w ↦ by
      rw [hgrad z, hgrad w, zero_mul, real_inner_self_eq_norm_sq]; exact sq_nonneg _))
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
  have hA_norm : ‖A‖ ≤ 2 := by
    rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun z ↦
      (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    change ‖A.toEuclideanLin z‖ ^ 2 ≤ (2 * ‖z‖) ^ 2
    rw [show ‖A.toEuclideanLin z‖ ^ 2 = (z.ofLp 0 + z.ofLp 1) ^ 2 by
      rw [EuclideanSpace.norm_sq_eq]; simp [A, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs],
      mul_pow, hznorm z]; nlinarith only [sq_nonneg (z.ofLp 0 - z.ofLp 1)]
  have hp_mod : ∀ z, PrimalModelAssumption f z (polyakPrimalModel f 0 z) := fun z ↦
    primalModelAssumption_polyak hconv hdiff (fun w ↦ by dsimp only [f]; positivity) z
  have hq_mod : ∀ z, DualModelDAAssumption f 0 A b z (polyakDualModel f 0 A b 1 z) := fun z ↦
    dualModelDAAssumption_polyak EReal.zero_ne_bot EReal.zero_ne_top fun w ↦
      (dualFunc_le_of_isFeasible (isFeasible_iff.mpr hxStar_feas) w).trans_eq
        (by simp [TauCeti.erealCompositeObj_zero_right, f, hxStar_sq])
  have hstepX := fun xk vk ↦ (existsUnique_isBDAPrimalStep (A := A) (b := b)
    (primalModelAssumption_iff.mp (hp_mod xk)).1 h0_prop lowerSemicontinuous_const h0_conv
    (by norm_num : (0 : ℝ) < 3) xk vk).exists
  have hstepV := fun xN vk ↦ (existsUnique_isBDADualStep (dualModelDAAssumption_iff.mp
    (hq_mod xN)).1 (by norm_num : (0 : ℝ) < 9) vk).exists
  let zv : ℕ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) := fun k ↦
    Nat.rec ((0, 0) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
      (fun _ p ↦ let xN := (hstepX p.1 p.2).choose; (xN, (hstepV xN p.2).choose)) k
  exact ⟨f, fun k ↦ polyakPrimalModel f 0 (zv k).1, A, b,
    fun k ↦ polyakDualModel f 0 A b 1 (zv (k + 1)).1, xStar, fun k ↦ (zv k).1, fun k ↦ (zv k).2,
    hA_ne, fun h0 ↦ zero_ne_one (congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0) h0), rfl,
    hsc, problemAssumption_iff.mpr ⟨hconv, hsmooth, h0_prop, lowerSemicontinuous_const, h0_conv,
      hopt⟩, fun k ↦ hp_mod (zv k).1, fun k ↦ hq_mod (zv (k + 1)).1,
    fun k ↦ dualSubgradInRange_polyakDualModel f 0 ⟨xStar, isFeasible_iff.mpr hxStar_feas⟩ 1
      (zv (k + 1)).1,
    isBDASeq_iff.mpr fun k ↦ ⟨(hstepX (zv k).1 (zv k).2).choose_spec,
      (hstepV (zv (k + 1)).1 (zv k).2).choose_spec⟩, by norm_num,
    by linarith [pow_le_pow_left₀ (norm_nonneg A) hA_norm 2]⟩

end Papers.arxiv_2511_14069
