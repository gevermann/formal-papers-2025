module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiujiang Jin, Aryan Mokhtari,
   "Affine-Invariant Global Non-Asymptotic Convergence Analysis of BFGS under Self-Concordance",
   arXiv:2507.00361v2, https://arxiv.org/abs/2507.00361. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00361.Defs
public import Papers.arxiv_2507_00361.SelfConcordantLemmas
public import Papers.arxiv_2507_00361.BFGSDescent
public import Papers.arxiv_2507_00361.BFGSPotentialLemmas
public import Papers.arxiv_2507_00361.LinearConvergence

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Optimization.SelfConcordant.MatrixBounds
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Global Superlinear Convergence Rates for Self-Concordant BFGS

Global non-asymptotic superlinear convergence analysis for unit-step-first Armijo-Wolfe BFGS
under strict convexity and strong self-concordance (`arXiv:2507.00361v2`, Section 4 and Appendix C):

1. **Unit-step admissibility (Lemma 4.1)**:
   constant ordering `delta_chain`, sharp step sufficiency `lem_unit_step_size_sharp` with
   threshold `delta1Sharp`, literal step form `lem_unit_step_size_step`, and trajectory form
   `lem_unit_step_size`.
2. **Threshold `t₀` and bad-set bound (Lemma 4.2)**:
   `suboptimalityGap_le_delta1_of_t0Threshold_le`, bad-index finset `badSet`, and finite
   cardinality bounds `badSet_card_le_sum` and `lem_bad_set`.
3. **Global superlinear convergence rate (Theorem 4.1 & Corollary 4.1)**:
   exponential-product sum forms `superlinear_rate_sum_exp_prefix` and `superlinear_rate_sum_exp`,
   polynomial-sum forms `superlinear_rate_sum` and `superlinear_rate_sum_of_exact`, Theorem 4.1
   (`superlinear_rate`, `superlinear_rate_mul`), and Corollary 4.1 (`coro_superlinear_rate`).

All results hold under standard Lean axioms.

## Source correspondence

Read against `main.tex` (`arXiv:2507.00361v2`):

* Lemma `\label{lem:unit_step_size}` (proof `\label{proof_lem:unit_step_size}`): `delta_chain`,
  `lem_unit_step_size_sharp`, `lem_unit_step_size_step`, `lem_unit_step_size`.
* Lemma `\label{lem:bad_set}` (proof `\label{proof_lem:bad_set}`):
  `suboptimalityGap_le_delta1_of_t0Threshold_le`, `badSet`, `badSet_eq_of_gradient_ne_zero`,
  `badSet_card_le_sum`, `lem_bad_set`.
* Theorem `\label{thm:superlinear_rate_2}` (proof `\label{proof_thm:superlinear_rate_2}`):
  `superlinear_rate_sum_exp_prefix`, `superlinear_rate_sum_exp`, `superlinear_rate_sum`,
  `superlinear_rate_sum_of_exact`, `superlinear_rate`, `superlinear_rate_mul`.
* Corollary `\label{coro:superlinear_rate}`: `coro_superlinear_rate`.

## Formalization notes

None of the theorem or lemma statements are false. In the proof of Theorem 4.1 in `main.tex`,
line 1098 displays coefficient `2 + ...` instead of `3 + ...` when combining `(1024)` and
`(1028)`, line 1090 writes `Ψ(B̃_{t₀})` for `Ψ(B̃₀)`, and line 1032 splits the product at `t₀`
as if it were an integer; the exact statement of Theorem 4.1 (`superlinear_rate`,
`superlinear_rate_mul`) and Corollary 4.1 (`coro_superlinear_rate`) are nevertheless sound and
proved for all real `t₀` and all `t : ℕ` by using the `min (δ₄ δ₆) δ₅ > 4` potential slack and
the `2 D₀` slack in `sum_scaledGap_le`.
-/

public section

open Filter InnerProductSpace Set
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace Topology

namespace Papers.arxiv_2507_00361

/-! ### 0. Scalar, Trajectory, and Gap-Slack Helpers -/

section Helpers

private lemma finite_geom_sum_exp_neg_le' {u : ℝ} (hu : 0 < u) (m : ℕ) :
    ∑ j ∈ Finset.range m, (Real.exp (-u)) ^ j ≤ 1 + 1 / u := by
  set r : ℝ := Real.exp (-u)
  have hr_pos : 0 < r := Real.exp_pos (-u)
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hu)
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  rw [geom_sum_eq hr_lt.ne m, show (r ^ m - 1) / (r - 1) = (1 - r ^ m) / (1 - r) from by
    rw [← neg_sub 1 (r ^ m), ← neg_sub 1 r, neg_div_neg_eq]]
  have hgeom := div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr_pos.le m)) h1r_pos.le
  have hexp : (u + 1) * r ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp u) hr_pos.le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
  refine hgeom.trans ?_
  rw [show (1 : ℝ) + 1 / u = (u + 1) / u by field_simp [hu.ne'], div_le_div_iff₀ h1r_pos hu]
  linarith

private lemma one_half_lt_delta6 {α β : ℝ} (hα : 0 < α) (hβ : α < β) (hβ1 : β < 1) :
    1 / 2 < delta6 α β := by
  have h2ab_pos : 0 < 2 * α * (1 - β) := mul_pos (by linarith) (sub_pos.mpr hβ1)
  have h2ab_lt : 2 * α * (1 - β) < 1 / 2 := by
    have h1 : 2 * α * (1 - β) < 2 * β * (1 - β) := by nlinarith
    linarith [sq_nonneg (β - 1 / 2)]
  have hexp_half : Real.exp (1 / 2) < 2 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num; exact Real.exp_one_lt_d9.trans (by norm_num)
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  rw [delta6_def]
  exact ((Real.lt_log_iff_exp_lt two_pos).mpr hexp_half).trans
    (Real.log_lt_log two_pos ((lt_div_iff₀ h2ab_pos).mpr (by linarith)))

private lemma two_hundred_forty_le_delta4 {α β : ℝ} (hα2 : α < 1 / 2) (hβ0 : 0 < β)
    (hβ1 : β < 1) : 240 ≤ delta4 α β := by
  set m := min (Conic.nesterovOmega (delta2 α - 1)) (Conic.nesterovOmega (delta3 β - 1))
  have hm_pos : 0 < m := one_div_pos.mp (delta4_def α β ▸ delta4_pos hα2 hβ0 hβ1)
  have h1 := fifteen_div_sixteen_le_delta2 α; have h2 := delta2_lt_one hα2
  have hanti : Conic.nesterovOmega (delta2 α - 1) ≤ Conic.nesterovOmega (-1 / 16) :=
    strictAntiOn_nesterovOmega_Ioc.antitoneOn (a := (-1 / 16 : ℝ)) (b := delta2 α - 1)
      ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hω_le : Conic.nesterovOmega (-1 / 16) ≤ 1 / 240 := by
    rw [Conic.nesterovOmega_def, show (1 + (-1 / 16 : ℝ)) = (16 / 15 : ℝ)⁻¹ by norm_num,
      Real.log_inv]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16 / 15)]
  rw [delta4_def, one_div, le_inv_comm₀ (by norm_num) hm_pos, ← one_div]
  exact (min_le_left _ _).trans (hanti.trans hω_le)

private lemma max_delta4_mul_delta6_delta5_le {α β : ℝ} (hα : 0 < α) (hβ : α < β)
    (hβ1 : β < 1) (hα2 : α < 1 / 2) :
    max (delta4 α β * delta6 α β) (delta5 α β) ≤ delta4 α β * delta6 α β + delta5 α β - 4 := by
  have hβ0 : 0 < β := hα.trans hβ
  have hd2_ge := fifteen_div_sixteen_le_delta2 α; have hd2_lt := delta2_lt_one hα2
  have hd3 := one_lt_delta3 hβ0 hβ1
  have h5 : 4 < delta5 α β := ((lt_div_iff₀ (by linarith)).mpr (by nlinarith)).trans_le
    (delta5_def α β ▸ le_max_right _ _)
  have h46 : 4 < delta4 α β * delta6 α β := by
    nlinarith [two_hundred_forty_le_delta4 hα2 hβ0 hβ1, one_half_lt_delta6 hα hβ hβ1]
  linarith [lt_min h46 h5, max_add_min (delta4 α β * delta6 α β) (delta5 α β)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma traj_step' {f : EuclideanSpace ℝ ι → ℝ} {α β : ℝ} {x : ℕ → EuclideanSpace ℝ ι}
    {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ} (htraj : IsArmijoWolfeBFGS f α β x B η) (t : ℕ) :
    0 < η t ∧ x (t + 1) = x t + η t • qnDir f (B t) (x t) ∧
      B (t + 1) = Optimization.bfgsUpdate (B t) (x (t + 1) - x t).ofLp
        (gradient f (x (t + 1)) - gradient f (x t)).ofLp := by
  rw [isArmijoWolfeBFGS_def, isBFGSTrajectory_def] at htraj; exact htraj.1 t

omit [Fintype ι] [DecidableEq ι] in
private lemma scaledGap_le_of_apply_le' {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    {x_star z x : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star) (hle : f z ≤ f x) :
    scaledGap f M x_star z ≤ scaledGap f M x_star x := by
  simp only [scaledGap_def, suboptimalityGap_def]
  exact mul_le_mul_of_nonneg_left (nesterovOmegaInv_mono
    (div_nonneg (mul_nonneg (sq_nonneg M) (sub_nonneg.mpr (hx_star (mem_univ z)))) (by norm_num))
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hle _) (sq_nonneg M)) (by norm_num))) two_pos.le

private lemma weightedGradDiff_sq_div_le_scaledGap' {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M) {x_star x x_next : EuclideanSpace ℝ ι}
    (hx_star : IsMinOn f Set.univ x_star) (hdec : f x_next ≤ f x)
    (hys : 0 < weightedGradDiff (Optimization.hessianMat f x_star)
      (gradient f x_next - gradient f x) ⬝ᵥ
      weightedStep (Optimization.hessianMat f x_star) (x_next - x)) :
    let P := Optimization.hessianMat f x_star
    (weightedGradDiff P (gradient f x_next - gradient f x) ⬝ᵥ
        weightedGradDiff P (gradient f x_next - gradient f x)) /
      (weightedGradDiff P (gradient f x_next - gradient f x) ⬝ᵥ weightedStep P (x_next - x)) ≤
      1 + scaledGap f M x_star x := by
  intro P
  set J := Optimization.averageHessianMat f x x_next
  set s := (x_next - x).ofLp; set y := (gradient f x_next - gradient f x).ofLp
  have hP := hf.posDef_hessianMat x_star; have hJ := hf.posDef_averageHessianMat x x_next
  have hJ_symm := Optimization.isSymm_averageHessianMat hf.contDiff_two x x_next
  have hy_eq : y = J *ᵥ s := by
    have h := Optimization.gradient_ofLp_eq_add_averageHessianMat_mulVec hf.contDiff_two x x_next
    rw [show y = (gradient f x_next).ofLp - (gradient f x).ofLp from rfl, h, add_sub_cancel_left]
  have hc : 0 < 1 + scaledGap f M x_star x := by linarith [scaledGap_nonneg f M x_star x]
  have hinv_le : P⁻¹ ≤ (1 + scaledGap f M x_star x) • J⁻¹ := by
    have h0 := hJ.inv_le_inv (hf.averageHessianMat_step_le_scaledGap hx_star hdec).2
    let _ : Invertible (1 + scaledGap f M x_star x) := invertibleOfNonzero hc.ne'
    rw [Matrix.inv_smul P _ ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit), invOf_eq_inv] at h0
    have h1 := smul_le_smul_of_nonneg_left h0 hc.le
    rwa [smul_smul, mul_inv_cancel₀ hc.ne', one_smul] at h1
  have hconj := Matrix.transpose_mul_mul_le_of_le hinv_le J
  rw [hJ_symm.eq, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_nonsing_inv J ((Matrix.isUnit_iff_isUnit_det J).mp hJ.isUnit),
    Matrix.one_mul] at hconj
  have hP_inv : P⁻¹ = (CFC.sqrt P)⁻¹ * (CFC.sqrt P)⁻¹ := by
    have hS := (Matrix.isUnit_iff_isUnit_det _).mp (hP.isStrictlyPositive.isUnit_cfcSqrt P)
    have hmul : (CFC.sqrt P * CFC.sqrt P) * ((CFC.sqrt P)⁻¹ * (CFC.sqrt P)⁻¹) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt P) (CFC.sqrt P)⁻¹,
        Matrix.mul_nonsing_inv _ hS, Matrix.one_mul, Matrix.mul_nonsing_inv _ hS]
    rw [CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg] at hmul
    exact Matrix.inv_eq_right_inv hmul
  have hquad := Matrix.dotProduct_mulVec_le_of_loewner hconj s
  have hlhs : weightedGradDiff P (gradient f x_next - gradient f x) ⬝ᵥ
      weightedGradDiff P (gradient f x_next - gradient f x) = s ⬝ᵥ ((J * P⁻¹ * J) *ᵥ s) := by
    rw [weightedGradDiff_def, show (CFC.sqrt P)⁻¹ *ᵥ y ⬝ᵥ (CFC.sqrt P)⁻¹ *ᵥ y = y ⬝ᵥ (P⁻¹ *ᵥ y) from
      by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (isSymm_inv_cfcSqrt P).eq,
        Matrix.mulVec_mulVec, ← hP_inv, dotProduct_comm]]
    rw [hy_eq, dotProduct_comm (J *ᵥ s), Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      hJ_symm.eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, dotProduct_comm]
  have hrhs : s ⬝ᵥ (((1 + scaledGap f M x_star x) • J) *ᵥ s) =
      (1 + scaledGap f M x_star x) * (weightedGradDiff P (gradient f x_next - gradient f x) ⬝ᵥ
        weightedStep P (x_next - x)) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← hy_eq, dotProduct_comm s y,
      ← dotProduct_weightedGradDiff_weightedStep hP]
  rw [← hlhs, hrhs] at hquad; exact (div_le_iff₀ hys).mpr hquad

private lemma sum_scaledGap_add_two_mul_le {f : EuclideanSpace ℝ ι → ℝ} {M α β : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (htraj : IsArmijoWolfeBFGS f α β x B η)
    (hα : 0 < α) (hβ : α < β) (hβ1 : β < 1) (hB0 : (B 0).PosDef) (t : ℕ) :
    ∑ i ∈ Finset.range t, scaledGap f M x_star (x i) + 2 * scaledGap f M x_star (x 0) ≤
      scaledGap f M x_star (x 0) *
        (potentialPsi (barB0 f M x_star (x 0) (B 0)) +
          3 * (1 + scaledGap f M x_star (x 0)) ^ 2 / (α * (1 - β))) := by
  set D0 := scaledGap f M x_star (x 0); set C0 := f (x 0) - f x_star
  set ψ := potentialPsi (barB0 f M x_star (x 0) (B 0)); set x0 := M ^ 2 * C0 / 4
  have hD0_eq : D0 = 2 * nesterovOmegaInv x0 := by
    rw [show D0 = scaledGap f M x_star (x 0) from rfl, scaledGap_def, suboptimalityGap_def]
  have hx0_nn : 0 ≤ x0 := mul_nonneg (mul_nonneg (sq_nonneg M)
    (sub_nonneg.mpr (hx_star (mem_univ (x 0))))) (by norm_num)
  have hψ_nn : 0 ≤ ψ := potentialPsi_nonneg (posDef_barB0 hf x_star (x 0) hB0)
  have hD0_nn : 0 ≤ D0 := scaledGap_nonneg f M x_star (x 0)
  have hαβ_pos : 0 < α * (1 - β) := mul_pos hα (sub_pos.mpr hβ1)
  set ρ0 := α * (1 - β) / (1 + D0) ^ 2
  have hρ0_pos : 0 < ρ0 := div_pos hαβ_pos (sq_pos_of_pos (by linarith))
  have hρ0_lt : ρ0 < 1 / 4 := by
    have h1 : 2 * α * (1 - β) < 2 * β * (1 - β) := by nlinarith
    have h2ab : 2 * α * (1 - β) < 1 / 2 := by linarith [sq_nonneg (β - 1 / 2)]
    exact (div_le_self hαβ_pos.le (by nlinarith [hD0_nn])).trans_lt (by linarith)
  have h_inv_ρ0 : 4 < ρ0⁻¹ := by rw [← one_div, lt_div_iff₀ hρ0_pos]; linarith
  rw [show 3 * (1 + D0) ^ 2 / (α * (1 - β)) = 3 * ρ0⁻¹ from by
    dsimp only [ρ0]; field_simp [hαβ_pos.ne']]
  rcases eq_or_lt_of_le hx0_nn with hx0_zero | hx0_pos
  · have hM2 : 0 < M ^ 2 / 4 := div_pos (sq_pos_of_pos hf.pos) (by norm_num)
    have hC0_zero : C0 = 0 := (mul_eq_zero.mp (by linarith [show x0 = M ^ 2 * C0 / 4 from rfl] :
      (M ^ 2 / 4) * C0 = 0)).resolve_left hM2.ne'
    have hDi_zero : ∀ i : ℕ, scaledGap f M x_star (x i) = 0 := fun i ↦ by
      have hle := htraj.apply_le_of_le hα.le hβ1 hB0 (Nat.zero_le i)
      have hge : f x_star ≤ f (x i) := hx_star (mem_univ (x i))
      rw [scaledGap_def, suboptimalityGap_def, show f (x i) - f x_star = 0 by linarith,
        mul_zero, zero_div, nesterovOmegaInv_zero, mul_zero]
    simp only [hDi_zero, Finset.sum_const_zero, show D0 = 0 from hDi_zero 0, mul_zero, add_zero,
      zero_mul, le_refl]
  · set K := Nat.floor ψ + 1
    have hK_pos : 1 ≤ K := Nat.le_add_left 1 _
    have hK_le_ψ1 : (K : ℝ) ≤ ψ + 1 := by push_cast [K]; linarith [Nat.floor_le hψ_nn]
    have hDi_le_D0 : ∀ i : ℕ, scaledGap f M x_star (x i) ≤ D0 := fun i ↦
      scaledGap_le_of_apply_le' hx_star (htraj.apply_le_of_le hα.le hβ1 hB0 (Nat.zero_le i))
    by_cases htK : t ≤ K
    · have hsum_le : ∑ i ∈ Finset.range t, scaledGap f M x_star (x i) ≤ (t : ℝ) * D0 :=
        (Finset.sum_le_sum fun i _ ↦ hDi_le_D0 i).trans_eq (by simp)
      have ht_le : (t : ℝ) ≤ K := Nat.cast_le.mpr htK
      have h3 : ((t : ℝ) + 2) * D0 ≤ (ψ + 3 * ρ0⁻¹) * D0 :=
        mul_le_mul_of_nonneg_right (by linarith only [hK_le_ψ1, ht_le, h_inv_ρ0]) hD0_nn
      linarith only [hsum_le, h3,
        show ((t : ℝ) + 2) * D0 = (t : ℝ) * D0 + 2 * D0 from by ring,
        show (ψ + 3 * ρ0⁻¹) * D0 = D0 * (ψ + 3 * ρ0⁻¹) from by ring]
    · have hKt : K ≤ t := Nat.le_of_not_ge htK
      have hsplit : ∑ i ∈ Finset.range t, scaledGap f M x_star (x i) =
          (∑ i ∈ Finset.range K, scaledGap f M x_star (x i)) +
            ∑ j ∈ Finset.range (t - K), scaledGap f M x_star (x (K + j)) := by
        simpa only [Nat.add_sub_of_le hKt] using
          Finset.sum_range_add (fun i ↦ scaledGap f M x_star (x i)) K (t - K)
      have hpart1 : ∑ i ∈ Finset.range K, scaledGap f M x_star (x i) ≤ (ψ + 1) * D0 :=
        ((Finset.sum_le_sum fun i _ ↦ hDi_le_D0 i).trans_eq (by simp)).trans
          (mul_le_mul_of_nonneg_right hK_le_ψ1 hD0_nn)
      have htail_point : ∀ j : ℕ, scaledGap f M x_star (x (K + j)) ≤
          (2 * Real.sqrt (2 * x0)) * (Real.exp (-ρ0 / 2)) ^ j +
            (2 * x0) * (Real.exp (-ρ0)) ^ j := fun j ↦ by
        set i := K + j
        have hi_r : (0 : ℝ) < i := Nat.cast_pos.mpr (le_trans hK_pos (Nat.le_add_right K j))
        have hrate : (f (x i) - f x_star) / C0 ≤ (1 - ρ0 * Real.exp (-ψ / (i : ℝ))) ^ i := by
          simpa only [C0, ρ0, ψ, mul_div_right_comm] using
            first_linear_rate hf hx_star htraj hα.le hβ hβ1 hB0 i
        have hexp_psi : Real.exp (-ψ / (i : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr <| by
          rw [neg_div]; exact neg_nonpos.mpr (div_nonneg hψ_nn hi_r.le)
        have hbase_exp : (1 - ρ0 * Real.exp (-ψ / (i : ℝ))) ^ i ≤
            Real.exp (-((i : ℝ) * (ρ0 * Real.exp (-ψ / (i : ℝ))))) := by
          have hpow := pow_le_pow_left₀
            (by nlinarith [hρ0_lt, mul_le_of_le_one_right hρ0_pos.le hexp_psi])
            (by linarith [Real.add_one_le_exp (-(ρ0 * Real.exp (-ψ / (i : ℝ))))] :
              1 - ρ0 * Real.exp (-ψ / (i : ℝ)) ≤ Real.exp (-(ρ0 * Real.exp (-ψ / (i : ℝ))))) i
          rwa [← Real.exp_nat_mul, mul_neg] at hpow
        have hexp_arg : -((i : ℝ) * (ρ0 * Real.exp (-ψ / (i : ℝ)))) ≤ -ρ0 * (j : ℝ) := by
          have h1 : 1 - ψ / (i : ℝ) ≤ Real.exp (-ψ / (i : ℝ)) := by
            rw [neg_div]; linarith [Real.add_one_le_exp (-(ψ / (i : ℝ)))]
          have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hρ0_pos.le) hi_r.le
          rw [show (i : ℝ) * (ρ0 * (1 - ψ / (i : ℝ))) = ρ0 * ((i : ℝ) - ψ) from by
            field_simp [hi_r.ne']] at h2
          have h4 : (j : ℝ) ≤ (i : ℝ) - ψ := by
            have hi_cast : (i : ℝ) = (K : ℝ) + (j : ℝ) := by simp [i]
            linarith [Nat.lt_floor_add_one ψ, show (K : ℝ) = ↑⌊ψ⌋₊ + 1 from by push_cast [K]; rfl]
          linarith [mul_le_mul_of_nonneg_left h4 hρ0_pos.le]
        have hratio_le : (f (x i) - f x_star) / C0 ≤ (Real.exp (-ρ0)) ^ j :=
          (hrate.trans hbase_exp).trans ((Real.exp_le_exp.mpr hexp_arg).trans_eq <| by
            rw [show -ρ0 * (j : ℝ) = (j : ℝ) * (-ρ0) from by ring, Real.exp_nat_mul])
        have hM2 : 0 < M ^ 2 / 4 := div_pos (sq_pos_of_pos hf.pos) (by norm_num)
        have hC0_pos : 0 < C0 := by nlinarith [show (M ^ 2 / 4) * C0 = x0 from by dsimp [x0]; ring]
        have hxi_le : M ^ 2 * (f (x i) - f x_star) / 4 ≤ (Real.exp (-ρ0)) ^ j * x0 := by
          rw [show M ^ 2 * (f (x i) - f x_star) / 4 = ((f (x i) - f x_star) / C0) * x0 from by
            dsimp [x0]; field_simp [hC0_pos.ne']]
          exact mul_le_mul_of_nonneg_right hratio_le hx0_nn
        have hDi_inv : scaledGap f M x_star (x i) ≤
            2 * (Real.sqrt (2 * ((Real.exp (-ρ0)) ^ j * x0)) + (Real.exp (-ρ0)) ^ j * x0) := by
          rw [scaledGap_def, suboptimalityGap_def]
          exact mul_le_mul_of_nonneg_left ((nesterovOmegaInv_mono
            (div_nonneg (mul_nonneg (sq_nonneg M) (sub_nonneg.mpr (hx_star (mem_univ (x i)))))
              (by norm_num)) hxi_le).trans <|
            nesterovOmegaInv_le_sqrt_add (mul_nonneg (pow_nonneg (Real.exp_nonneg _) j) hx0_nn))
            two_pos.le
        have hsqrt_eq : Real.sqrt (2 * ((Real.exp (-ρ0)) ^ j * x0)) =
            (Real.exp (-ρ0 / 2)) ^ j * Real.sqrt (2 * x0) := by
          rw [show Real.exp (-ρ0) = (Real.exp (-ρ0 / 2)) ^ 2 by
              rw [← Real.exp_nat_mul]; congr 1; ring,
            ← pow_mul, mul_comm 2 j, pow_mul, show 2 * (((Real.exp (-ρ0 / 2)) ^ j) ^ 2 * x0) =
              ((Real.exp (-ρ0 / 2)) ^ j) ^ 2 * (2 * x0) by ring,
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg (Real.exp_nonneg _) j)]
        rw [hsqrt_eq] at hDi_inv; linarith
      have hpart2 : ∑ j ∈ Finset.range (t - K), scaledGap f M x_star (x (K + j)) ≤
          (2 * Real.sqrt (2 * x0)) * (1 + 2 * ρ0⁻¹) + (2 * x0) * (1 + ρ0⁻¹) := by
        have hsum := Finset.sum_le_sum (s := Finset.range (t - K)) fun j _ ↦ htail_point j
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
        have hg1 := finite_geom_sum_exp_neg_le' (div_pos hρ0_pos two_pos) (t - K)
        have hg2 := finite_geom_sum_exp_neg_le' hρ0_pos (t - K)
        rw [show -(ρ0 / 2) = -ρ0 / 2 from by ring, one_div_div,
          show 2 / ρ0 = 2 * ρ0⁻¹ from div_eq_mul_inv 2 ρ0] at hg1
        rw [one_div] at hg2
        linarith [mul_le_mul_of_nonneg_left hg1 (by positivity : 0 ≤ 2 * Real.sqrt (2 * x0)),
          mul_le_mul_of_nonneg_left hg2 (by positivity : 0 ≤ 2 * x0)]
      have hD0_upper : D0 ≤ 2 * Real.sqrt (2 * x0) + 2 * x0 := by
        rw [hD0_eq]; linarith [nesterovOmegaInv_le_sqrt_add hx0_nn]
      have hD0_lower : 2 * Real.sqrt (2 * x0) + (4 / 3) * x0 ≤ D0 := by
        rw [hD0_eq]; linarith [nesterovOmegaInv_ge_sqrt_add hx0_nn]
      have h1 := mul_le_mul_of_nonneg_right
        (by linarith only [h_inv_ρ0] : 2 * ρ0⁻¹ + 4 ≤ 3 * ρ0⁻¹)
        (by positivity : 0 ≤ 2 * Real.sqrt (2 * x0))
      have h2 := mul_le_mul_of_nonneg_right
        (by linarith only [h_inv_ρ0] : 2 * ρ0⁻¹ + 8 ≤ (3 * ρ0⁻¹) * (4 / 3)) hx0_nn
      have h3 := mul_le_mul_of_nonneg_left hD0_lower (by positivity : 0 ≤ 3 * ρ0⁻¹)
      rw [hsplit]
      linarith only [hpart1, hpart2, hD0_upper, h1, h2, h3,
        show (3 * ρ0⁻¹) * (2 * Real.sqrt (2 * x0) + (4 / 3) * x0) =
          (3 * ρ0⁻¹) * (2 * Real.sqrt (2 * x0)) + (3 * ρ0⁻¹) * (4 / 3) * x0 from by ring,
        show D0 * (ψ + 3 * ρ0⁻¹) = ψ * D0 + (3 * ρ0⁻¹) * D0 from by ring]

end Helpers

/-! ### 1. Lemma 4.1: Unit Step-Size Admissibility -/

section UnitStepSize

/-- Sharp threshold constant `δ₁'` without the redundant `1 / 16` cap:
`δ₁' := (4 / M²) * min {ω(1/32), ω((√(2(1 - α)) - 1)/2), ω((1/√(1 - β) - 1)/2)}`. -/
noncomputable def delta1Sharp (M α β : ℝ) : ℝ :=
  4 / M ^ 2 *
    min (Conic.nesterovOmega (1 / 32))
      (min (Conic.nesterovOmega ((Real.sqrt (2 * (1 - α)) - 1) / 2))
        (Conic.nesterovOmega ((1 / Real.sqrt (1 - β) - 1) / 2)))

theorem delta1Sharp_def (M α β : ℝ) :
    delta1Sharp M α β =
      4 / M ^ 2 *
        min (Conic.nesterovOmega (1 / 32))
          (min (Conic.nesterovOmega ((Real.sqrt (2 * (1 - α)) - 1) / 2))
            (Conic.nesterovOmega ((1 / Real.sqrt (1 - β) - 1) / 2))) := by rfl

/-- Exact decomposition `delta1 M α β = min (1 / 16) (delta1Sharp M α β)`. -/
theorem delta1_eq_min_delta1Sharp (M α β : ℝ) :
    delta1 M α β = min (1 / 16) (delta1Sharp M α β) := by
  have hM2 : 0 ≤ 4 / M ^ 2 := by positivity
  rw [delta1_def, delta1Sharp_def, mul_min_of_nonneg _ _ hM2, mul_min_of_nonneg _ _ hM2, min_assoc]

/-- Upper bound `delta1 M α β ≤ delta1Sharp M α β`. -/
theorem delta1_le_delta1Sharp (M α β : ℝ) : delta1 M α β ≤ delta1Sharp M α β := by
  rw [delta1_eq_min_delta1Sharp]; exact min_le_right _ _

/-- Positivity of `delta1Sharp M α β` for `0 < M`, `α < 1 / 2`, and `0 < β < 1`. -/
theorem delta1Sharp_pos {M α β : ℝ} (hM : 0 < M) (hα2 : α < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1) :
    0 < delta1Sharp M α β := by
  have hα_sqrt : 1 < Real.sqrt (2 * (1 - α)) := by rw [Real.lt_sqrt (by norm_num)]; linarith
  have hβ_sqrt_pos : 0 < Real.sqrt (1 - β) := Real.sqrt_pos.mpr (by linarith)
  have hβ_inv : 1 < 1 / Real.sqrt (1 - β) :=
    (one_lt_div hβ_sqrt_pos).mpr ((Real.sqrt_lt' zero_lt_one).mpr (by linarith))
  rw [delta1Sharp_def]
  exact mul_pos (div_pos (by norm_num) (sq_pos_of_pos hM))
    (lt_min (Conic.nesterovOmega_pos (by norm_num))
      (lt_min (Conic.nesterovOmega_pos (by linarith)) (Conic.nesterovOmega_pos (by linarith))))

/-- **Lemma 4.1, constant chain**:
`0 < δ₁ < δ₂ < 1 < δ₃` for `0 < M`, `α < 1 / 2`, and `0 < β < 1`. -/
theorem delta_chain {M α β : ℝ} (hM : 0 < M) (hα2 : α < 1 / 2)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    0 < delta1 M α β ∧ delta1 M α β < delta2 α ∧ delta2 α < 1 ∧ 1 < delta3 β :=
  ⟨delta1_pos hM hα2 hβ0 hβ1, delta1_lt_delta2 M α β, delta2_lt_one hα2, one_lt_delta3 hβ0 hβ1⟩

private lemma scaledGap_le_of_suboptimalityGap_le {ι : Type*} {f : EuclideanSpace ℝ ι → ℝ}
    {M : ℝ} (hM : 0 < M) {x_star x : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    {u : ℝ} (hu : 0 ≤ u) (hC : suboptimalityGap f x_star x ≤ 4 / M ^ 2 * Conic.nesterovOmega u) :
    scaledGap f M x_star x ≤ 2 * u := by
  have hC_nn : 0 ≤ suboptimalityGap f x_star x := by
    rw [suboptimalityGap_def]; exact sub_nonneg.mpr (hx_star (mem_univ x))
  have hM2C_le : M ^ 2 * suboptimalityGap f x_star x / 4 ≤ Conic.nesterovOmega u := by
    have hmul := mul_le_mul_of_nonneg_left hC (by positivity : 0 ≤ M ^ 2 / 4)
    have hrhs : M ^ 2 / 4 * (4 / M ^ 2 * Conic.nesterovOmega u) = Conic.nesterovOmega u := by
      field_simp [hM.ne']
    linarith [show M ^ 2 / 4 * suboptimalityGap f x_star x =
      M ^ 2 * suboptimalityGap f x_star x / 4 by ring]
  have hmono := nesterovOmegaInv_mono (by positivity) hM2C_le
  rw [nesterovOmegaInv_nesterovOmega hu] at hmono
  rw [scaledGap_def]; linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Lemma 4.1 (sharp step form)**:
when `C ≤ delta1Sharp M α β` and `δ₂ ≤ ρ ≤ δ₃`, the unit step `η = 1` satisfies both
Armijo-Wolfe conditions. -/
theorem lem_unit_step_size_sharp {f : EuclideanSpace ℝ ι → ℝ} {M α β : ℝ} {B : Matrix ι ι ℝ}
    {x_star x : EuclideanSpace ℝ ι} (hf : IsStrictlyConvexStronglySelfConcordant f M)
    (hx_star : IsMinOn f Set.univ x_star) (hB : B.PosDef)
    (hα : 0 < α) (hα2 : α < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hC : suboptimalityGap f x_star x ≤ delta1Sharp M α β)
    (hρ_lo : delta2 α ≤ rhoVal f B x_star x) (hρ_hi : rhoVal f B x_star x ≤ delta3 β) :
    SatisfiesArmijoWolfeStep f α β x (qnDir f B x) 1 := by
  set d := qnDir f B x; set D := scaledGap f M x_star x; set ρ := rhoVal f B x_star x
  have hM2 : 0 ≤ 4 / M ^ 2 := by positivity
  have hC_32 : suboptimalityGap f x_star x ≤ 4 / M ^ 2 * Conic.nesterovOmega (1 / 32) :=
    hC.trans (delta1Sharp_def M α β ▸ mul_le_mul_of_nonneg_left (min_le_left _ _) hM2)
  have hC_α : suboptimalityGap f x_star x ≤
      4 / M ^ 2 * Conic.nesterovOmega ((Real.sqrt (2 * (1 - α)) - 1) / 2) :=
    hC.trans (delta1Sharp_def M α β ▸
      mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hM2)
  have hC_β : suboptimalityGap f x_star x ≤
      4 / M ^ 2 * Conic.nesterovOmega ((1 / Real.sqrt (1 - β) - 1) / 2) :=
    hC.trans (delta1Sharp_def M α β ▸
      mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hM2)
  have hρ_15 : 15 / 16 ≤ ρ := (fifteen_div_sixteen_le_delta2 α).trans hρ_lo
  have hρ_pos : 0 < ρ := by linarith
  have hg : gradient f x ≠ 0 := fun hg0 ↦ by
    have hd0 : qnDir f B x = 0 := by ext i; simp [qnDir_def, hg0]
    have hρ0 : ρ = 0 := by
      rw [show ρ = rhoVal f B x_star x from rfl, rhoVal_def, hd0, inner_zero_right, neg_zero,
        zero_div]
    linarith
  have hdec : f (x + (1 : ℝ) • d) ≤ f x := by
    rw [one_smul]; exact lemma_decrease_step hf hx_star hB hC_32 hρ_15
  have hH_star := hf.posDef_hessianMat x_star
  obtain ⟨hp_lb, hn_lb⟩ := lower_bound_of_apply_add_qnDir_le hf hx_star hB hg hH_star
    (by simp only [one_smul, d]) hdec
  have hsα_pos : 0 < Real.sqrt (2 * (1 - α)) := Real.sqrt_pos.mpr (by linarith)
  have hsα_gt1 : 1 < Real.sqrt (2 * (1 - α)) := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  have hD_α : 1 + D ≤ Real.sqrt (2 * (1 - α)) := by
    linarith [scaledGap_le_of_suboptimalityGap_le hf.pos hx_star (by linarith) hC_α]
  have hρ_α : 1 / Real.sqrt (2 * (1 - α)) ≤ ρ :=
    (delta2_def α ▸ le_max_right (15 / 16 : ℝ) _).trans hρ_lo
  have h_arm_ratio : α ≤ 1 - (1 + D) / (2 * ρ) := by
    have hdiv := div_le_div₀ hsα_pos.le hD_α (by positivity)
      (mul_le_mul_of_nonneg_left hρ_α two_pos.le)
    have heq : Real.sqrt (2 * (1 - α)) / (2 * (1 / Real.sqrt (2 * (1 - α)))) = 1 - α := by
      have hsq : Real.sqrt (2 * (1 - α)) * Real.sqrt (2 * (1 - α)) = 2 * (1 - α) :=
        Real.mul_self_sqrt (by linarith)
      field_simp [hsα_pos.ne']; linarith
    linarith
  have hsβ_pos : 0 < Real.sqrt (1 - β) := Real.sqrt_pos.mpr (by linarith)
  have hsβ_lt1 : Real.sqrt (1 - β) < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
  have hD_β : 1 + D ≤ 1 / Real.sqrt (1 - β) := by
    have := (one_lt_div hsβ_pos).mpr hsβ_lt1
    linarith [scaledGap_le_of_suboptimalityGap_le hf.pos hx_star (by linarith) hC_β]
  have h_curv_ratio : 1 - β ≤ 1 / ((1 + D) * ρ) := by
    have h1D_pos : 0 < 1 + D := by linarith [scaledGap_nonneg f M x_star x]
    have hρ_β : ρ ≤ 1 / Real.sqrt (1 - β) := by rwa [← delta3_def]
    have hmul := mul_le_mul hD_β hρ_β hρ_pos.le (by positivity)
    have hsq : (1 / Real.sqrt (1 - β)) * (1 / Real.sqrt (1 - β)) = 1 / (1 - β) := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (by linarith)]
    simpa only [one_div_one_div] using
      one_div_le_one_div_of_le (mul_pos h1D_pos hρ_pos) (hmul.trans_eq hsq)
  have hgd_pos : 0 < -⟪gradient f x, d⟫_ℝ := dotProduct_neg_gradient_qnDir_pos hB hg
  have hgs_eq : -(weightedGrad (Optimization.hessianMat f x_star) (gradient f x) ⬝ᵥ
      weightedStep (Optimization.hessianMat f x_star) (x + (1 : ℝ) • d - x)) =
      -⟪gradient f x, d⟫_ℝ := by
    rw [dotProduct_weightedGrad_weightedStep hH_star, add_sub_cancel_left, one_smul,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hp_ge : α ≤ (f x - f (x + (1 : ℝ) • d)) / (-⟪gradient f x, d⟫_ℝ) := by
    have h1 := h_arm_ratio.trans hp_lb; rwa [pHat_def, hgs_eq] at h1
  have hn_ge : 1 - β ≤
      (⟪gradient f (x + (1 : ℝ) • d), d⟫_ℝ - ⟪gradient f x, d⟫_ℝ) / (-⟪gradient f x, d⟫_ℝ) := by
    have h1 := h_curv_ratio.trans hn_lb
    rw [nHat_def, dotProduct_weightedGradDiff_weightedStep hH_star, hgs_eq,
      add_sub_cancel_left, one_smul, WithLp.ofLp_sub, sub_dotProduct] at h1
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm d.ofLp,
      one_smul] using h1
  rw [satisfiesArmijoWolfeStep_iff]
  exact ⟨⟨zero_lt_one, by linarith [(le_div_iff₀ hgd_pos).mp hp_ge]⟩,
    by linarith [(le_div_iff₀ hgd_pos).mp hn_ge]⟩

/-- **Lemma 4.1 (literal step form)**:
if `C ≤ δ₁` and `δ₂ ≤ ρ ≤ δ₃`, then `η = 1` satisfies the Armijo-Wolfe conditions. -/
theorem lem_unit_step_size_step {f : EuclideanSpace ℝ ι → ℝ} {M α β : ℝ} {B : Matrix ι ι ℝ}
    {x_star x : EuclideanSpace ℝ ι} (hf : IsStrictlyConvexStronglySelfConcordant f M)
    (hx_star : IsMinOn f Set.univ x_star) (hB : B.PosDef)
    (hα : 0 < α) (hα2 : α < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hC : suboptimalityGap f x_star x ≤ delta1 M α β)
    (hρ_lo : delta2 α ≤ rhoVal f B x_star x) (hρ_hi : rhoVal f B x_star x ≤ delta3 β) :
    SatisfiesArmijoWolfeStep f α β x (qnDir f B x) 1 :=
  lem_unit_step_size_sharp hf hx_star hB hα hα2 hβ0 hβ1
    (hC.trans (delta1_le_delta1Sharp M α β)) hρ_lo hρ_hi

/-- **Lemma 4.1 (trajectory form)**:
along an `IsArmijoWolfeBFGS` trajectory, `C_t ≤ δ₁` and `δ₂ ≤ ρ_t ≤ δ₃` guarantee that `η = 1`
satisfies the Armijo-Wolfe conditions at iteration `t`. -/
theorem lem_unit_step_size {f : EuclideanSpace ℝ ι → ℝ} {M α β : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (htraj : IsArmijoWolfeBFGS f α β x B η)
    (hα : 0 < α) (hα2 : α < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1) (hB0 : (B 0).PosDef)
    {t : ℕ} (hC : suboptimalityGap f x_star (x t) ≤ delta1 M α β)
    (hρ_lo : delta2 α ≤ rhoSeq f x_star x B t) (hρ_hi : rhoSeq f x_star x B t ≤ delta3 β) :
    SatisfiesArmijoWolfeStep f α β (x t) (qnDir f (B t) (x t)) 1 :=
  lem_unit_step_size_step hf hx_star (htraj.posDef_B hβ1 hB0 t) hα hα2 hβ0 hβ1 hC
    (by rwa [← rhoSeq_def]) (by rwa [← rhoSeq_def])

end UnitStepSize

/-! ### 2. Lemma 4.2: Threshold `t₀` and Bad-Set Cardinality -/

section BadSet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Lemma 4.2, part 1**:
for every `t ≥ t₀`, the suboptimality gap satisfies `C_t ≤ δ₁`. -/
theorem suboptimalityGap_le_delta1_of_t0Threshold_le {f : EuclideanSpace ℝ ι → ℝ} {M α β : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (htraj : IsArmijoWolfeBFGS f α β x B η)
    (hα : 0 < α) (hβ : α < β) (hβ1 : β < 1) (hα2 : α < 1 / 2) (hB0 : (B 0).PosDef)
    {t : ℕ} (ht : t0Threshold f M α β x_star (x 0) (B 0) ≤ (t : ℝ)) :
    suboptimalityGap f x_star (x t) ≤ delta1 M α β := by
  set C0 := suboptimalityGap f x_star (x 0)
  set D0 := scaledGap f M x_star (x 0)
  set δ₁ := delta1 M α β
  by_cases hC0 : C0 ≤ δ₁
  · have hmono := htraj.apply_le_of_le hα.le hβ1 hB0 (Nat.zero_le t)
    rw [suboptimalityGap_def]
    linarith [show C0 = f (x 0) - f x_star from suboptimalityGap_def f x_star (x 0)]
  · push Not at hC0
    have hδ1_pos : 0 < δ₁ := delta1_pos hf.pos hα2 (hα.trans hβ) hβ1
    have hC0_pos : 0 < C0 := hδ1_pos.trans hC0
    rw [t0Threshold_def] at ht
    have hψ_le := (le_max_left _ _).trans ht
    have hlog_le := (le_max_right _ _).trans ht
    have hrate := first_linear_rate_simplified hf hx_star htraj hα.le hβ hβ1 hB0 hψ_le
    set u := α * (1 - β) / (3 * (1 + D0) ^ 2)
    have h1D0 : 1 ≤ 1 + D0 := by linarith [scaledGap_nonneg f M x_star (x 0)]
    have hu_pos : 0 < u := div_pos (mul_pos hα (sub_pos.mpr hβ1)) (by positivity)
    have hu_le1 : u ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
    have h1u_exp : (1 - u) ^ t ≤ Real.exp (-(t : ℝ) * u) := by
      have hpow := pow_le_pow_left₀ (sub_nonneg.mpr hu_le1)
        (by linarith [Real.add_one_le_exp (-u)] : 1 - u ≤ Real.exp (-u)) t
      rwa [← Real.exp_nat_mul, mul_neg, ← neg_mul] at hpow
    have hlog_prod : Real.log (C0 / δ₁) ≤ (t : ℝ) * u := by
      rw [show 3 * (1 + D0) ^ 2 / (α * (1 - β)) = u⁻¹ from by dsimp only [u]; rw [inv_div]]
        at hlog_le
      have hmul := mul_le_mul_of_nonneg_right hlog_le hu_pos.le
      rwa [mul_right_comm, inv_mul_cancel₀ hu_pos.ne', one_mul] at hmul
    have hexp_le : Real.exp (-(t : ℝ) * u) ≤ δ₁ / C0 := by
      have hlog_eq : Real.log (δ₁ / C0) = -Real.log (C0 / δ₁) := by rw [← Real.log_inv, inv_div]
      exact (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log (div_pos hδ1_pos hC0_pos))
    have hdiv : (f (x t) - f x_star) / C0 ≤ δ₁ / C0 := by
      simpa only [C0, suboptimalityGap_def, u] using hrate.trans (h1u_exp.trans hexp_le)
    rw [suboptimalityGap_def]; exact (div_le_div_iff_of_pos_right hC0_pos).mp hdiv

/-- Bad-index finset `I = {t₀ ≤ i < t : ∇f(x_i) ≠ 0 ∧ ρ_i ∉ [δ₂, δ₃]}` from `\label{lem:bad_set}`.
Note that `∇f(x_i) ≠ 0` filters out exact stationary iterates at `x_*`, where the algorithm has
already converged (`x_{i+1} = x_i`) and `ρ_i = 0 / 0 = 0` by Lean totalization. -/
noncomputable def badSet (f : EuclideanSpace ℝ ι → ℝ) (M α β : ℝ)
    (x_star : EuclideanSpace ℝ ι) (x : ℕ → EuclideanSpace ℝ ι) (B : ℕ → Matrix ι ι ℝ)
    (t : ℕ) : Finset ℕ :=
  (Finset.range t).filter fun i : ℕ ↦
    t0Threshold f M α β x_star (x 0) (B 0) ≤ (i : ℝ) ∧
      gradient f (x i) ≠ 0 ∧
      ¬ (delta2 α ≤ rhoSeq f x_star x B i ∧ rhoSeq f x_star x B i ≤ delta3 β)

theorem badSet_def (f : EuclideanSpace ℝ ι → ℝ) (M α β : ℝ) (x_star : EuclideanSpace ℝ ι)
    (x : ℕ → EuclideanSpace ℝ ι) (B : ℕ → Matrix ι ι ℝ) (t : ℕ) :
    badSet f M α β x_star x B t =
      (Finset.range t).filter fun i : ℕ ↦
        t0Threshold f M α β x_star (x 0) (B 0) ≤ (i : ℝ) ∧
          gradient f (x i) ≠ 0 ∧
          ¬ (delta2 α ≤ rhoSeq f x_star x B i ∧ rhoSeq f x_star x B i ≤ delta3 β) := by rfl

@[simp]
theorem mem_badSet {f : EuclideanSpace ℝ ι → ℝ} {M α β : ℝ} {x_star : EuclideanSpace ℝ ι}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {t i : ℕ} :
    i ∈ badSet f M α β x_star x B t ↔
      i < t ∧ t0Threshold f M α β x_star (x 0) (B 0) ≤ (i : ℝ) ∧
        gradient f (x i) ≠ 0 ∧
        ¬ (delta2 α ≤ rhoSeq f x_star x B i ∧ rhoSeq f x_star x B i ≤ delta3 β) := by
  rw [badSet_def, Finset.mem_filter, Finset.mem_range]

/-- When all iterates `i < t` are nonstationary, `badSet` matches the literal predicate
`{t₀ ≤ i < t : ρ_i ∉ [δ₂, δ₃]}`. -/
theorem badSet_eq_of_gradient_ne_zero {f : EuclideanSpace ℝ ι → ℝ} {M α β : ℝ}
    {x_star : EuclideanSpace ℝ ι} {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ}
    {t : ℕ} (hg : ∀ i < t, gradient f (x i) ≠ 0) :
    badSet f M α β x_star x B t =
      (Finset.range t).filter fun i : ℕ ↦
        t0Threshold f M α β x_star (x 0) (B 0) ≤ (i : ℝ) ∧
          ¬ (delta2 α ≤ rhoSeq f x_star x B i ∧ rhoSeq f x_star x B i ≤ delta3 β) := by
  ext i; simp only [mem_badSet, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨hi, ht0, _, hρ⟩ ↦ ⟨hi, ht0, hρ⟩, fun ⟨hi, ht0, hρ⟩ ↦ ⟨hi, ht0, hg i hi, hρ⟩⟩

private lemma min_omega_le_omega_of_not_mem {α β ρ : ℝ} (hα2 : α < 1 / 2) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hρ_pos : 0 < ρ) (hnot : ¬ (delta2 α ≤ ρ ∧ ρ ≤ delta3 β)) :
    min (Conic.nesterovOmega (delta2 α - 1)) (Conic.nesterovOmega (delta3 β - 1)) ≤
      Conic.nesterovOmega (ρ - 1) := by
  rw [not_and_or] at hnot
  rcases hnot with hlt | hgt
  · push Not at hlt
    have hd2_lt := delta2_lt_one hα2
    exact (min_le_left _ _).trans <| strictAntiOn_nesterovOmega_Ioc.antitoneOn
      (⟨by linarith, by linarith⟩ : (ρ - 1) ∈ Set.Ioc (-1) 0)
      (⟨by linarith [fifteen_div_sixteen_le_delta2 α], by linarith⟩ :
        (delta2 α - 1) ∈ Set.Ioc (-1) 0) (by linarith)
  · push Not at hgt; have hd3 := one_lt_delta3 hβ0 hβ1
    exact (min_le_right _ _).trans (Conic.nesterovOmega_mono (by linarith) (by linarith))

/-- **Lemma 4.2, intermediate sum bound (`main.tex:1006`)**:
`|I| ≤ δ₄ (Ψ(B̃₀) + 2 ∑_{i < t} D_i)`. -/
theorem badSet_card_le_sum {f : EuclideanSpace ℝ ι → ℝ} {M α β : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (htraj : IsArmijoWolfeBFGS f α β x B η)
    (hα : 0 < α) (hβ : α < β) (hβ1 : β < 1) (hα2 : α < 1 / 2) (hB0 : (B 0).PosDef)
    (t : ℕ) :
    ((badSet f M α β x_star x B t).card : ℝ) ≤
      delta4 α β * (potentialPsi (tildeB0 f x_star (B 0)) +
        2 * ∑ i ∈ Finset.range t, scaledGap f M x_star (x i)) := by
  have hβ0 : 0 < β := hα.trans hβ
  have h_exists_prefix : ∃ t' : ℕ, t' ≤ t ∧
      badSet f M α β x_star x B t ⊆ Finset.range t' ∧ ∀ i < t', gradient f (x i) ≠ 0 := by
    by_cases hnz : ∀ i < t, gradient f (x i) ≠ 0
    · exact ⟨t, le_rfl, fun i hi ↦ Finset.mem_range.mpr (mem_badSet.mp hi).1, hnz⟩
    · push Not at hnz
      let t' := Nat.find hnz
      have ht'_spec := Nat.find_spec hnz
      have hmin : ∀ i < t', gradient f (x i) ≠ 0 := fun i hi ↦ by
        have hnot := Nat.find_min hnz hi; push Not at hnot; exact hnot (hi.trans ht'_spec.1)
      have hzero_ge : ∀ i, t' ≤ i → gradient f (x i) = 0 := fun i hti ↦ by
        have hft' := eq_of_gradient_eq_zero_of_convex hf.differentiable hf.convexOn hx_star
          ht'_spec.2
        have hle := htraj.apply_le_of_le hα.le hβ1 hB0 hti
        by_contra hgi
        have hne : x i ≠ x_star := fun h0 ↦ hgi ((hf.gradient_eq_zero_iff_eq hx_star (x i)).mpr h0)
        linarith [sub_pos_of_isMinOn_of_ne hf.strictConvexOn hx_star hne]
      refine ⟨t', ht'_spec.1.le, fun i hi ↦ Finset.mem_range.mpr ?_, hmin⟩
      by_contra! hti; exact (mem_badSet.mp hi).2.2.1 (hzero_ge i hti)
  rcases h_exists_prefix with ⟨t', ht't, hsub, hnz'⟩
  set m := min (Conic.nesterovOmega (delta2 α - 1)) (Conic.nesterovOmega (delta3 β - 1))
  have hm_pos : 0 < m := one_div_pos.mp (delta4_def α β ▸ delta4_pos hα2 hβ0 hβ1)
  have hP := hf.posDef_hessianMat x_star
  have hω_nn : ∀ i ∈ Finset.range t', 0 ≤ Conic.nesterovOmega (rhoSeq f x_star x B i - 1) :=
    fun i hi ↦ Conic.nesterovOmega_nonneg <| by
      have hρ := rhoVal_pos hP (htraj.posDef_B hβ1 hB0 i) (hnz' i (Finset.mem_range.mp hi))
      rw [rhoSeq_def]; linarith
  have hm_le : ∀ i ∈ badSet f M α β x_star x B t,
      m ≤ Conic.nesterovOmega (rhoSeq f x_star x B i - 1) := fun i hi ↦
    min_omega_le_omega_of_not_mem hα2 hβ0 hβ1 (by
      rw [rhoSeq_def]
      exact rhoVal_pos hP (htraj.posDef_B hβ1 hB0 i) (hnz' i (Finset.mem_range.mp (hsub hi))))
      (mem_badSet.mp hi).2.2.2
  have hm_sum : m * ((badSet f M α β x_star x B t).card : ℝ) ≤
      ∑ i ∈ Finset.range t', Conic.nesterovOmega (rhoSeq f x_star x B i - 1) := by
    have h1 : m * ((badSet f M α β x_star x B t).card : ℝ) =
        ∑ _i ∈ badSet f M α β x_star x B t, m := by simp [mul_comm]
    linarith [Finset.sum_le_sum hm_le,
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ ↦ hω_nn i hi]
  have hsup := lemma_BFGS_superlinear hf hx_star htraj hα.le hβ1 hB0 t'
  have hD_sub : ∑ i ∈ Finset.range t', scaledGap f M x_star (x i) ≤
      ∑ i ∈ Finset.range t, scaledGap f M x_star (x i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht't) fun i _ _ ↦
      scaledGap_nonneg f M x_star (x i)
  rw [delta4_def, one_div_mul_eq_div, le_div_iff₀ hm_pos, mul_comm]
  linarith

/-- **Lemma 4.2**:
`|I| ≤ δ₄ (Ψ(B̃₀) + 2 D₀ (Ψ(B̄₀) + 3 (1 + D₀)² / (α (1 - β))))`. -/
theorem lem_bad_set {f : EuclideanSpace ℝ ι → ℝ} {M α β : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (htraj : IsArmijoWolfeBFGS f α β x B η)
    (hα : 0 < α) (hβ : α < β) (hβ1 : β < 1) (hα2 : α < 1 / 2) (hB0 : (B 0).PosDef)
    (t : ℕ) :
    ((badSet f M α β x_star x B t).card : ℝ) ≤
      delta4 α β * (potentialPsi (tildeB0 f x_star (B 0)) +
        2 * scaledGap f M x_star (x 0) *
          (potentialPsi (barB0 f M x_star (x 0) (B 0)) +
            3 * (1 + scaledGap f M x_star (x 0)) ^ 2 / (α * (1 - β)))) :=
  (badSet_card_le_sum hf hx_star htraj hα hβ hβ1 hα2 hB0 t).trans
    (mul_le_mul_of_nonneg_left (by linarith [sum_scaledGap_le hf hx_star htraj hα hβ hβ1 hα2 hB0 t])
      (delta4_pos hα2 (hα.trans hβ) hβ1).le)

end BadSet

/-! ### 3. Theorem 4.1 & Corollary 4.1: Global Superlinear Convergence Rates -/

section SuperlinearRate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma fifteen_lt_delta4_mul_scaledGap_of_delta1Sharp_lt {f : EuclideanSpace ℝ ι → ℝ}
    {M α β : ℝ} {x_star x0 : EuclideanSpace ℝ ι}
    (hf : IsStrictlyConvexStronglySelfConcordant f M)
    (hα2 : α < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hC0 : delta1Sharp M α β < suboptimalityGap f x_star x0) :
    15 < delta4 α β * scaledGap f M x_star x0 := by
  set u := Real.sqrt (2 * (1 - α)) - 1; set v := 1 / Real.sqrt (1 - β) - 1
  have hsα : 1 < Real.sqrt (2 * (1 - α)) := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  have hsβ0 : 0 < Real.sqrt (1 - β) := Real.sqrt_pos.mpr (by linarith)
  have hsβ1 : Real.sqrt (1 - β) < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
  have hu_pos : 0 < u := by linarith
  have hv_pos : 0 < v := by have := (one_lt_div hsβ0).mpr hsβ1; linarith
  set r := min (1 / 32) (min (u / 2) (v / 2))
  have hr_pos : 0 < r := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hω_min : Conic.nesterovOmega r = min (Conic.nesterovOmega (1 / 32))
      (min (Conic.nesterovOmega (u / 2)) (Conic.nesterovOmega (v / 2))) := by
    refine le_antisymm (le_min (Conic.nesterovOmega_mono hr_pos.le (min_le_left _ _))
      (le_min (Conic.nesterovOmega_mono hr_pos.le ((min_le_right _ _).trans (min_le_left _ _)))
        (Conic.nesterovOmega_mono hr_pos.le ((min_le_right _ _).trans (min_le_right _ _))))) ?_
    rcases min_cases (1 / 32 : ℝ) (min (u / 2) (v / 2)) with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact le_trans (min_le_left _ _) (by rw [← h1])
    · rcases min_cases (u / 2) (v / 2) with ⟨h3, _⟩ | ⟨h4, _⟩
      · exact le_trans ((min_le_right _ _).trans (min_le_left _ _)) (by rw [← h3, ← h2])
      · exact le_trans ((min_le_right _ _).trans (min_le_right _ _)) (by rw [← h4, ← h2])
  rw [delta1Sharp_def, ← hω_min] at hC0
  have hω_lt : Conic.nesterovOmega r < M ^ 2 * suboptimalityGap f x_star x0 / 4 := by
    have hmul := mul_lt_mul_of_pos_left hC0
      (div_pos (sq_pos_of_pos hf.pos) (by norm_num : (0 : ℝ) < 4))
    have : M ^ 2 / 4 * (4 / M ^ 2 * Conic.nesterovOmega r) = Conic.nesterovOmega r := by
      field_simp [hf.pos.ne']
    linarith [show M ^ 2 / 4 * suboptimalityGap f x_star x0 =
      M ^ 2 * suboptimalityGap f x_star x0 / 4 by ring]
  have hD0_gt : 2 * r < scaledGap f M x_star x0 := by
    have hω_nn := Conic.nesterovOmega_nonneg (by linarith : -1 < r)
    have hinv := strictMonoOn_nesterovOmegaInv hω_nn (hω_nn.trans hω_lt.le) hω_lt
    rw [nesterovOmegaInv_nesterovOmega hr_pos.le] at hinv; rw [scaledGap_def]; linarith
  have hm_pos : 0 < min (Conic.nesterovOmega (delta2 α - 1)) (Conic.nesterovOmega (delta3 β - 1)) :=
    one_div_pos.mp (delta4_def α β ▸ delta4_pos hα2 hβ0 hβ1)
  have hbound : ∀ {w : ℝ}, 0 < w → w ≤ 1 / 16 → w < scaledGap f M x_star x0 →
      min (Conic.nesterovOmega (delta2 α - 1)) (Conic.nesterovOmega (delta3 β - 1)) ≤ w ^ 2 / 2 →
      15 < delta4 α β * scaledGap f M x_star x0 := fun {w} hw0 hw16 hwD hm_w ↦ by
    have hd4 : 2 / w ^ 2 ≤ delta4 α β := by
      rw [delta4_def]
      exact (div_le_div_of_nonneg_left zero_le_one hm_pos hm_w).trans_eq' (by rw [one_div_div])
    have h1 : (2 / w ^ 2) * w = 2 / w := by field_simp [hw0.ne']
    have h2 : (32 : ℝ) ≤ 2 / w := by rw [le_div_iff₀ hw0]; linarith
    nlinarith [mul_le_mul_of_nonneg_right hd4 hw0.le]
  rcases min_cases (1 / 32 : ℝ) (min (u / 2) (v / 2)) with ⟨hr1, _⟩ | ⟨hr2, _⟩
  · have : 1 / 16 < scaledGap f M x_star x0 := by linarith [hr1]
    nlinarith [two_hundred_forty_le_delta4 hα2 hβ0 hβ1]
  · rcases min_cases (u / 2) (v / 2) with ⟨hr3, _⟩ | ⟨hr4, _⟩
    · have hr_eq := hr2.trans hr3
      have hd2_ge : 1 / (1 + u) ≤ delta2 α := by
        rw [show 1 + u = Real.sqrt (2 * (1 - α)) by dsimp only [u]; ring, delta2_def]
        exact le_max_right _ _
      have h1d2_nn : 0 ≤ 1 - delta2 α := sub_nonneg.mpr (delta2_lt_one hα2).le
      have h1d2_le : 1 - delta2 α ≤ u / (1 + u) := by
        have : 1 - 1 / (1 + u) = u / (1 + u) := by field_simp [(by linarith : 1 + u ≠ 0)]; ring
        linarith
      have hω_u : Conic.nesterovOmega (delta2 α - 1) ≤ u ^ 2 / 2 := by
        rw [show Conic.nesterovOmega (delta2 α - 1) = Conic.nesterovOmegaStar (1 - delta2 α) from by
          rw [Conic.nesterovOmega_def, Conic.nesterovOmegaStar_def]; ring_nf]
        refine (nesterovOmegaStar_le_of_nonneg_of_lt_one h1d2_nn
          (by linarith [fifteen_div_sixteen_le_delta2 α])).trans ?_
        have hdiv := div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ h1d2_nn h1d2_le 2) (by positivity)
          (by linarith [show 2 / (1 + u) = 2 * (1 / (1 + u)) by ring] :
            2 / (1 + u) ≤ 2 * (1 - (1 - delta2 α)))
        rw [show (u / (1 + u)) ^ 2 / (2 / (1 + u)) = u ^ 2 / (2 * (1 + u)) by
          field_simp [(by linarith : 1 + u ≠ 0)]] at hdiv
        exact hdiv.trans (div_le_div_of_nonneg_left (sq_nonneg u) (by norm_num) (by linarith))
      exact hbound hu_pos (by linarith [min_le_left (1 / 32 : ℝ) (min (u / 2) (v / 2))])
        (by linarith) ((min_le_left _ _).trans hω_u)
    · have hr_eq := hr2.trans hr4
      have hω_v : Conic.nesterovOmega (delta3 β - 1) ≤ v ^ 2 / 2 := by
        rw [delta3_def]; exact nesterovOmega_le_sq_div_two hv_pos.le
      exact hbound hv_pos (by linarith [min_le_left (1 / 32 : ℝ) (min (u / 2) (v / 2))])
        (by linarith) ((min_le_right _ _).trans hω_v)

private lemma i_bar_factor_ge {f : EuclideanSpace ℝ ι → ℝ} {M α β : ℝ} {B P : Matrix ι ι ℝ}
    {x_star x x_next : EuclideanSpace ℝ ι}
    (hf : IsStrictlyConvexStronglySelfConcordant f M)
    (hx_star : IsMinOn f Set.univ x_star) (hB : B.PosDef) (hP : P.PosDef)
    (hα : 0 < α) (hα2 : α < 1 / 2) (hβ1 : β < 1)
    (hg : gradient f x ≠ 0) (hx_next : x_next = x + (1 : ℝ) • qnDir f B x)
    (hstep : SatisfiesArmijoWolfeStep f α β x (qnDir f B x) 1)
    (hC : suboptimalityGap f x_star x ≤ delta1Sharp M α β)
    (hρ_lo : delta2 α ≤ rhoVal f B x_star x) (hρ_hi : rhoVal f B x_star x ≤ delta3 β) :
    (1 / 2 : ℝ) * Real.exp
        (-(delta5 α β * Conic.nesterovOmega (rhoVal f B x_star x - 1) +
          (2 * delta2 α - 1 / 16 - Real.log (delta2 α)) / (2 * delta2 α - 17 / 16) *
            scaledGap f M x_star x)) ≤
      pHat f P x x_next * nHat f P x x_next := by
  set D := scaledGap f M x_star x; set ρ := rhoVal f B x_star x
  set δ₂ := delta2 α; set δ₃ := delta3 β
  have hD_nn := scaledGap_nonneg f M x_star x
  have hC_32 : suboptimalityGap f x_star x ≤ 4 / M ^ 2 * Conic.nesterovOmega (1 / 32) :=
    hC.trans (delta1Sharp_def M α β ▸ mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
  have hD_le : D ≤ 1 / 16 := by
    linarith [scaledGap_le_of_suboptimalityGap_le hf.pos hx_star (by norm_num) hC_32]
  have hd2_15 := fifteen_div_sixteen_le_delta2 α; have hd2_pos := delta2_pos α
  have hd2_lt1 := delta2_lt_one hα2; have hρ_pos : 0 < ρ := lt_of_lt_of_le hd2_pos hρ_lo
  have hden_d2_pos : 0 < 2 * δ₂ - 17 / 16 := by linarith
  have hden_ρ_pos : 0 < 2 * ρ - 1 - D := by linarith
  have h1D_pos : 0 < 1 + D := by linarith
  have hu_eq : 2 - (1 + D) / ρ = (2 * ρ - 1 - D) / ρ := by field_simp [hρ_pos.ne']; ring
  have hu_pos : 0 < 2 - (1 + D) / ρ := by rw [hu_eq]; exact div_pos hden_ρ_pos hρ_pos
  obtain ⟨hp_lb, hn_lb⟩ := lem_lower_bound hf hx_star hB hstep hα.le hβ1 hg hP hx_next
  have hpn_prod : (1 / 2 : ℝ) * ((2 - (1 + D) / ρ) / ((1 + D) * ρ)) ≤
      pHat f P x x_next * nHat f P x x_next := by
    have heq : (1 / 2 : ℝ) * ((2 - (1 + D) / ρ) / ((1 + D) * ρ)) =
        (1 - (1 + D) / (2 * ρ)) * (1 / ((1 + D) * ρ)) := by field_simp [hρ_pos.ne', h1D_pos.ne']
    have hp_pos : 0 < 1 - (1 + D) / (2 * ρ) := by rw [sub_pos, div_lt_one (by positivity)]; linarith
    rw [heq]; exact mul_le_mul hp_lb hn_lb (by positivity) (hp_pos.le.trans hp_lb)
  have hinv_1D : Real.exp (-D) ≤ 1 / (1 + D) := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ h1D_pos (by linarith [Real.add_one_le_exp D])
  have hlog_u : 1 - 1 / (2 - (1 + D) / ρ) ≤ Real.log (2 - (1 + D) / ρ) := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
    rw [Real.log_inv, ← one_div] at h1; linarith
  have halg : 1 - 1 / (2 - (1 + D) / ρ) - Real.log ρ =
      (Conic.nesterovOmega (ρ - 1) - (2 * (ρ - 1) * Real.log ρ + (1 - Real.log ρ) * D)) /
        (2 * ρ - 1 - D) := by
    rw [hu_eq, Conic.nesterovOmega_def, show 1 + (ρ - 1) = ρ by ring]
    field_simp [hρ_pos.ne', hden_ρ_pos.ne']; ring
  have hω_nn : 0 ≤ Conic.nesterovOmega (ρ - 1) := Conic.nesterovOmega_nonneg (by linarith)
  have h2ρ_nn : 0 ≤ 2 * (ρ - 1) * Real.log ρ := by
    rcases le_or_gt 1 ρ with h1 | h1
    · exact mul_nonneg (mul_nonneg two_pos.le (sub_nonneg.mpr h1)) (Real.log_nonneg h1)
    · exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos two_pos.le (by linarith)) (Real.log_nonpos hρ_pos.le h1.le)
  have h1_log_d2_pos : 0 < 1 - Real.log δ₂ := by linarith [Real.log_neg hd2_pos hd2_lt1]
  have hX_le_Y : 2 * (ρ - 1) * Real.log ρ + (1 - Real.log ρ) * D ≤
      2 * (ρ - 1) * Real.log ρ + (1 - Real.log δ₂) * D := by
    have hlog_le := Real.log_le_log hd2_pos hρ_lo
    linarith [mul_le_mul_of_nonneg_right (by linarith : 1 - Real.log ρ ≤ 1 - Real.log δ₂) hD_nn]
  have hden_div := div_le_div_of_nonneg_left
    (add_nonneg h2ρ_nn (mul_nonneg h1_log_d2_pos.le hD_nn)) hden_d2_pos
    (by linarith : 2 * δ₂ - 17 / 16 ≤ 2 * ρ - 1 - D)
  have hρlog_le : 2 * (ρ - 1) * Real.log ρ / (2 * δ₂ - 17 / 16) ≤
      delta5 α β * Conic.nesterovOmega (ρ - 1) := by
    rcases le_or_gt 1 ρ with h1 | h1
    · have hsq : (ρ - 1) * Real.log ρ ≤ (ρ - 1) ^ 2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left
          (by linarith [Real.log_le_sub_one_of_pos hρ_pos]) (sub_nonneg.mpr h1)
      have hω := nesterovOmega_ge_of_nonneg (sub_nonneg.mpr h1)
      rw [show 1 + (ρ - 1) = ρ by ring] at hω
      have h2ρ_ω : (ρ - 1) ^ 2 ≤ 2 * ρ * Conic.nesterovOmega (ρ - 1) := by
        linarith [(div_le_iff₀ (by positivity : 0 < 2 * ρ)).mp hω]
      have hsq_ω : (ρ - 1) ^ 2 ≤ 2 * δ₃ * Conic.nesterovOmega (ρ - 1) :=
        h2ρ_ω.trans (mul_le_mul_of_nonneg_right (by linarith) hω_nn)
      have hdiv : 2 * (ρ - 1) * Real.log ρ / (2 * δ₂ - 17 / 16) ≤
          4 * δ₃ / (2 * δ₂ - 17 / 16) * Conic.nesterovOmega (ρ - 1) := by
        rw [show 4 * δ₃ / (2 * δ₂ - 17 / 16) * Conic.nesterovOmega (ρ - 1) =
          (4 * δ₃ * Conic.nesterovOmega (ρ - 1)) / (2 * δ₂ - 17 / 16) by ring]
        exact div_le_div_of_nonneg_right (by linarith) hden_d2_pos.le
      exact hdiv.trans (mul_le_mul_of_nonneg_right (delta5_def α β ▸ le_max_right _ _) hω_nn)
    · have hlog_ge : 1 - 1 / ρ ≤ Real.log ρ := by
        have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hρ_pos)
        rw [Real.log_inv, ← one_div] at h; linarith
      have hsq : (ρ - 1) * Real.log ρ ≤ (ρ - 1) ^ 2 / ρ := by
        have hmul := mul_le_mul_of_nonpos_left hlog_ge (by linarith : ρ - 1 ≤ 0)
        have heq : (ρ - 1) * (1 - 1 / ρ) = (ρ - 1) ^ 2 / ρ := by field_simp [hρ_pos.ne']
        linarith
      have hω := nesterovOmega_ge_of_nonpos (x := ρ - 1) (by linarith) (by linarith)
      rw [show 2 + (ρ - 1) = ρ + 1 by ring] at hω
      have h1ρ : (ρ - 1) ^ 2 ≤ (ρ + 1) * Conic.nesterovOmega (ρ - 1) := by
        linarith [(div_le_iff₀ (by linarith : 0 < ρ + 1)).mp hω]
      have hdiv_ρ : (ρ - 1) ^ 2 / ρ ≤ (1 + 1 / δ₂) * Conic.nesterovOmega (ρ - 1) := by
        have h1 : (ρ - 1) ^ 2 / ρ ≤ (ρ + 1) / ρ * Conic.nesterovOmega (ρ - 1) := by
          rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right h1ρ hρ_pos.le
        have hid : (ρ + 1) / ρ = 1 + 1 / ρ := by field_simp [hρ_pos.ne']
        have h1d2 : 1 + 1 / ρ ≤ 1 + 1 / δ₂ :=
          add_le_add le_rfl (one_div_le_one_div_of_le hd2_pos hρ_lo)
        exact h1.trans (by rw [hid]; exact mul_le_mul_of_nonneg_right h1d2 hω_nn)
      have hdiv : 2 * (ρ - 1) * Real.log ρ / (2 * δ₂ - 17 / 16) ≤
          (2 + 2 / δ₂) / (2 * δ₂ - 17 / 16) * Conic.nesterovOmega (ρ - 1) := by
        rw [show (2 + 2 / δ₂) / (2 * δ₂ - 17 / 16) * Conic.nesterovOmega (ρ - 1) =
          (2 * ((1 + 1 / δ₂) * Conic.nesterovOmega (ρ - 1))) / (2 * δ₂ - 17 / 16) by ring]
        exact div_le_div_of_nonneg_right (by linarith) hden_d2_pos.le
      exact hdiv.trans (mul_le_mul_of_nonneg_right (delta5_def α β ▸ le_max_left _ _) hω_nn)
  have hexp_u : Real.exp (-(delta5 α β * Conic.nesterovOmega (ρ - 1) +
        (1 - Real.log δ₂) / (2 * δ₂ - 17 / 16) * D)) ≤ (2 - (1 + D) / ρ) / ρ := by
    refine (Real.exp_le_exp.mpr ?_).trans_eq (Real.exp_log (div_pos hu_pos hρ_pos))
    have h0 := div_le_div_of_nonneg_right
      (by linarith : -(2 * (ρ - 1) * Real.log ρ + (1 - Real.log δ₂) * D) ≤
        Conic.nesterovOmega (ρ - 1) - (2 * (ρ - 1) * Real.log ρ + (1 - Real.log ρ) * D))
      hden_ρ_pos.le
    rw [neg_div] at h0
    have h1 := (neg_le_neg hden_div).trans h0
    have h2 : -(delta5 α β * Conic.nesterovOmega (ρ - 1) +
          (1 - Real.log δ₂) / (2 * δ₂ - 17 / 16) * D) ≤
        -((2 * (ρ - 1) * Real.log ρ + (1 - Real.log δ₂) * D) / (2 * δ₂ - 17 / 16)) := by
      rw [add_div, neg_add, show (1 - Real.log δ₂) * D / (2 * δ₂ - 17 / 16) =
        (1 - Real.log δ₂) / (2 * δ₂ - 17 / 16) * D by ring]; linarith
    rw [Real.log_div hu_pos.ne' hρ_pos.ne']; linarith
  have hT_eq : -(delta5 α β * Conic.nesterovOmega (ρ - 1) +
        (2 * δ₂ - 1 / 16 - Real.log δ₂) / (2 * δ₂ - 17 / 16) * D) =
      -D + -(delta5 α β * Conic.nesterovOmega (ρ - 1) +
        (1 - Real.log δ₂) / (2 * δ₂ - 17 / 16) * D) := by
    have hc : (2 * δ₂ - 1 / 16 - Real.log δ₂) / (2 * δ₂ - 17 / 16) =
        1 + (1 - Real.log δ₂) / (2 * δ₂ - 17 / 16) := by
      rw [show 2 * δ₂ - 1 / 16 - Real.log δ₂ = (2 * δ₂ - 17 / 16) + (1 - Real.log δ₂) by ring,
        add_div, div_self hden_d2_pos.ne']
    rw [hc]; ring
  have hprod := mul_le_mul hinv_1D hexp_u (Real.exp_nonneg _) (by positivity)
  rw [show (1 / (1 + D)) * ((2 - (1 + D) / ρ) / ρ) = (2 - (1 + D) / ρ) / ((1 + D) * ρ) from by
    rw [one_div, inv_mul_eq_div, div_div, mul_comm (1 + D) ρ]] at hprod
  have hhalf : (1 / 2 : ℝ) * Real.exp (-(delta5 α β * Conic.nesterovOmega (ρ - 1) +
      (2 * δ₂ - 1 / 16 - Real.log δ₂) / (2 * δ₂ - 17 / 16) * D)) ≤
      (1 / 2 : ℝ) * ((2 - (1 + D) / ρ) / ((1 + D) * ρ)) := by
    rw [hT_eq, Real.exp_add]; exact mul_le_mul_of_nonneg_left hprod (by norm_num)
  exact hhalf.trans hpn_prod

private lemma prod_qHat_ge {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    {x : ℕ → EuclideanSpace ℝ ι} {t : ℕ} (hnz : ∀ i < t, gradient f (x i) ≠ 0) :
    let P := Optimization.hessianMat f x_star
    (2 : ℝ) ^ t * Real.exp (-(2 * ∑ i ∈ Finset.range t, scaledGap f M x_star (x i))) ≤
      ∏ i ∈ Finset.range t, qHat f P x_star (x i) := by
  intro P
  have hq : ∀ i ∈ Finset.range t,
      2 * Real.exp (-(2 * scaledGap f M x_star (x i))) ≤ qHat f P x_star (x i) := fun i hi ↦ by
    have hne : x i ≠ x_star := fun h0 ↦
      hnz i (Finset.mem_range.mp hi) ((hf.gradient_eq_zero_iff_eq hx_star (x i)).mpr h0)
    have h1 := Real.add_one_le_exp (scaledGap f M x_star (x i))
    have hexp_sq : (1 + scaledGap f M x_star (x i)) ^ 2 ≤
        Real.exp (2 * scaledGap f M x_star (x i)) := by
      have hpow := pow_le_pow_left₀ (by linarith [scaledGap_nonneg f M x_star (x i)])
        (by linarith : 1 + scaledGap f M x_star (x i) ≤ Real.exp (scaledGap f M x_star (x i))) 2
      rwa [← Real.exp_nat_mul, Nat.cast_ofNat] at hpow
    have h2div : 2 * Real.exp (-(2 * scaledGap f M x_star (x i))) ≤
        2 / (1 + scaledGap f M x_star (x i)) ^ 2 := by
      rw [Real.exp_neg, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (by norm_num)
        (sq_pos_of_pos (by linarith [scaledGap_nonneg f M x_star (x i)])) hexp_sq
    rw [show qHat f P x_star (x i) =
      (tildeGrad f x_star (x i) ⬝ᵥ tildeGrad f x_star (x i)) / (f (x i) - f x_star) from by
        rw [qHat_def, tildeGrad_def]]
    exact h2div.trans (hf.tildeGrad_sq_div_suboptimalityGap_bounds hx_star hne).1
  have h := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hq
  rwa [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum] at h

private lemma prod_cosThetaSq_div_mHat_ge {f : EuclideanSpace ℝ ι → ℝ} {M α β : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (htraj : IsArmijoWolfeBFGS f α β x B η) (hα : 0 < α) (hβ1 : β < 1) (hB0 : (B 0).PosDef)
    {t : ℕ} (hnz : ∀ i < t, gradient f (x i) ≠ 0) :
    let P := Optimization.hessianMat f x_star
    Real.exp (-(potentialPsi (tildeB0 f x_star (B 0)) +
        ∑ i ∈ Finset.range t, scaledGap f M x_star (x i))) ≤
      ∏ i ∈ Finset.range t, cosThetaSq P (gradient f (x i)) (x (i + 1) - x i) /
        mHat f P (x i) (x (i + 1)) := by
  intro P
  have hP := hf.posDef_hessianMat x_star
  have hls := fun i (hi : i < t) ↦ lemma_line_search_trajectory htraj hα.le hβ1 hB0 P hP (hnz i hi)
  have hsum_ge : -(∑ i ∈ Finset.range t, scaledGap f M x_star (x i)) ≤
      ∑ i ∈ Finset.range t,
        (1 - (weightedGradDiff P (gradient f (x (i + 1)) - gradient f (x i)) ⬝ᵥ
            weightedGradDiff P (gradient f (x (i + 1)) - gradient f (x i))) /
          (weightedGradDiff P (gradient f (x (i + 1)) - gradient f (x i)) ⬝ᵥ
            weightedStep P (x (i + 1) - x i))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i hi ↦ by
      linarith [weightedGradDiff_sq_div_le_scaledGap' hf hx_star
        (htraj.apply_succ_le hα.le hβ1 hB0 i) (hls i (Finset.mem_range.mp hi)).2.2.2.2.1]
  have hs := sum_log_cosThetaSq_div_mHat_ge htraj hα.le hβ1 hB0 P hP t hnz
  rw [← tildeB0_def f x_star (B 0)] at hs
  have hcm : ∀ i ∈ Finset.range t, 0 < cosThetaSq P (gradient f (x i))
      (x (i + 1) - x i) / mHat f P (x i) (x (i + 1)) := fun i hi ↦ by
    have hlt := Finset.mem_range.mp hi; have hst := traj_step' htraj i
    have hBi := htraj.posDef_B hβ1 hB0 i
    exact div_pos (cosThetaSq_pos hP hBi hst.1 (hnz i hlt) hst.2.1)
      (mHat_pos hP hBi hst.1 (hnz i hlt) hst.2.1 <| by
        rw [← dotProduct_weightedGradDiff_weightedStep hP]; exact (hls i hlt).2.2.2.2.1)
  exact (Real.exp_le_exp.mpr (by linarith)).trans_eq <| by
    rw [Real.exp_sum]; exact Finset.prod_congr rfl fun i hi ↦ Real.exp_log (hcm i hi)

private lemma superlinear_exponent_le {f : EuclideanSpace ℝ ι → ℝ} {M α β : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (htraj : IsArmijoWolfeBFGS f α β x B η)
    (hα : 0 < α) (hβ : α < β) (hβ1 : β < 1) (hα2 : α < 1 / 2) (hB0 : (B 0).PosDef)
    {t : ℕ} (hnz : ∀ i < t, gradient f (x i) ≠ 0) {k0 : ℕ}
    {I_bad I_bar : Finset ℕ}
    (hdisj : Disjoint I_bad I_bar) (hsub_bad : I_bad ⊆ Finset.range t)
    (hsub_bar : I_bar ⊆ Finset.range t)
    (hbad : ∀ i ∈ I_bad, ¬ (delta2 α ≤ rhoSeq f x_star x B i ∧ rhoSeq f x_star x B i ≤ delta3 β)) :
    let T : ℝ := (2 * delta2 α - 1 / 16 - Real.log (delta2 α)) / (2 * delta2 α - 17 / 16)
    delta6 α β * (k0 : ℝ) + delta6 α β * (I_bad.card : ℝ) +
        delta5 α β * ∑ i ∈ I_bar, Conic.nesterovOmega (rhoSeq f x_star x B i - 1) +
        T * ∑ i ∈ I_bar, scaledGap f M x_star (x i) +
        potentialPsi (tildeB0 f x_star (B 0)) +
        3 * ∑ i ∈ Finset.range t, scaledGap f M x_star (x i) ≤
      delta6 α β * (k0 : ℝ) + delta7 α β * potentialPsi (tildeB0 f x_star (B 0)) +
        delta8 α β * ∑ i ∈ Finset.range t, scaledGap f M x_star (x i) := by
  intro T
  have hβ0 := hα.trans hβ; have hP := hf.posDef_hessianMat x_star
  set ψ := potentialPsi (tildeB0 f x_star (B 0))
  set S := ∑ i ∈ Finset.range t, scaledGap f M x_star (x i)
  have hψ_nn := potentialPsi_nonneg (posDef_tildeB0 hf x_star hB0)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ scaledGap_nonneg f M x_star (x i)
  set m := min (Conic.nesterovOmega (delta2 α - 1)) (Conic.nesterovOmega (delta3 β - 1))
  have hm_pos : 0 < m := one_div_pos.mp (delta4_def α β ▸ delta4_pos hα2 hβ0 hβ1)
  have hω_nn : ∀ i ∈ Finset.range t, 0 ≤ Conic.nesterovOmega (rhoSeq f x_star x B i - 1) :=
    fun i hi ↦ Conic.nesterovOmega_nonneg <| by
      have hρ := rhoVal_pos hP (htraj.posDef_B hβ1 hB0 i) (hnz i (Finset.mem_range.mp hi))
      rw [rhoSeq_def]; linarith
  have hm_bad : ∀ i ∈ I_bad, m ≤ Conic.nesterovOmega (rhoSeq f x_star x B i - 1) := fun i hi ↦
    min_omega_le_omega_of_not_mem hα2 hβ0 hβ1 (by
      rw [rhoSeq_def]
      exact rhoVal_pos hP (htraj.posDef_B hβ1 hB0 i) (hnz i (Finset.mem_range.mp (hsub_bad hi))))
      (hbad i hi)
  have h_bad_bar : m * (I_bad.card : ℝ) +
      ∑ i ∈ I_bar, Conic.nesterovOmega (rhoSeq f x_star x B i - 1) ≤ ψ + 2 * S := by
    have h1 : m * (I_bad.card : ℝ) ≤
        ∑ i ∈ I_bad, Conic.nesterovOmega (rhoSeq f x_star x B i - 1) := by
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm] using Finset.sum_le_sum hm_bad
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hsub_bad hsub_bar)
      fun i hi _ ↦ hω_nn i hi
    rw [Finset.sum_union hdisj] at h2
    linarith [lemma_BFGS_superlinear hf hx_star htraj hα.le hβ1 hB0 t]
  have h4m : delta4 α β * m = 1 := by rw [delta4_def]; exact one_div_mul_cancel hm_pos.ne'
  set Mmx := max (delta4 α β * delta6 α β) (delta5 α β)
  have hMmx_pos : 0 < Mmx := lt_of_lt_of_le (delta5_pos α β) (le_max_right _ _)
  have hmix : delta6 α β * (I_bad.card : ℝ) +
      delta5 α β * ∑ i ∈ I_bar, Conic.nesterovOmega (rhoSeq f x_star x B i - 1) ≤
      Mmx * (ψ + 2 * S) := by
    have h1 : delta6 α β * (I_bad.card : ℝ) =
        (delta4 α β * delta6 α β) * (m * (I_bad.card : ℝ)) := by
      rw [← mul_one (delta6 α β * (I_bad.card : ℝ)), ← h4m]; ring
    have h2 : (delta4 α β * delta6 α β) * (m * (I_bad.card : ℝ)) +
        delta5 α β * ∑ i ∈ I_bar, Conic.nesterovOmega (rhoSeq f x_star x B i - 1) ≤
        Mmx * (m * (I_bad.card : ℝ) +
          ∑ i ∈ I_bar, Conic.nesterovOmega (rhoSeq f x_star x B i - 1)) := by
      rw [mul_add]; exact add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hm_pos.le (Nat.cast_nonneg _)))
        (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Finset.sum_nonneg fun i hi ↦ hω_nn i (hsub_bar hi)))
    rw [h1]; exact h2.trans (mul_le_mul_of_nonneg_left h_bad_bar hMmx_pos.le)
  have hslack := mul_le_mul_of_nonneg_right (max_delta4_mul_delta6_delta5_le hα hβ hβ1 hα2)
    (add_nonneg hψ_nn (mul_nonneg two_pos.le hS_nn))
  have hT_nn : 0 ≤ T := by
    have hd2 := fifteen_div_sixteen_le_delta2 α
    have hlog := Real.log_le_sub_one_of_pos (delta2_pos α)
    exact div_nonneg (by linarith) (by linarith)
  have hT_bar := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub_bar
    fun i _ _ ↦ scaledGap_nonneg f M x_star (x i)) hT_nn
  have h7_eq : delta7 α β * ψ = ψ + delta4 α β * delta6 α β * ψ + delta5 α β * ψ := by
    rw [delta7_def]; ring
  have h8_eq : delta8 α β * S =
      2 * S + 2 * delta4 α β * delta6 α β * S + 2 * delta5 α β * S + T * S := by
    rw [delta8_def]; dsimp only [T]; ring
  have hdist : (delta4 α β * delta6 α β + delta5 α β - 4) * (ψ + 2 * S) =
      delta4 α β * delta6 α β * ψ + delta5 α β * ψ - 4 * ψ +
        (2 * delta4 α β * delta6 α β * S + 2 * delta5 α β * S - 8 * S) := by ring
  linarith

private lemma pow_one_sub_exp_le_div {E1 E2 : ℝ} (hE1 : 0 ≤ E1) (hE : E1 ≤ E2) (t : ℕ) :
    (1 - Real.exp (-E1 / (t : ℝ))) ^ t ≤ (E2 / (t : ℝ)) ^ t := by
  have hexp_le1 : Real.exp (-E1 / (t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr <| by
    rw [neg_div]; exact neg_nonpos.mpr (div_nonneg hE1 (Nat.cast_nonneg t))
  have h1_le_exp : -(E1 / (t : ℝ)) + 1 ≤ Real.exp (-E1 / (t : ℝ)) := by
    rw [← neg_div]; exact Real.add_one_le_exp (-E1 / (t : ℝ))
  have hdiv : E1 / (t : ℝ) ≤ E2 / (t : ℝ) := div_le_div_of_nonneg_right hE (Nat.cast_nonneg t)
  exact pow_le_pow_left₀ (by linarith) (by linarith) t

private lemma superlinear_E_nonneg {f : EuclideanSpace ℝ ι → ℝ} {M α β : ℝ}
    (x : ℕ → EuclideanSpace ℝ ι) {B : ℕ → Matrix ι ι ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M) (x_star : EuclideanSpace ℝ ι)
    (hα : 0 < α) (hβ : α < β) (hβ1 : β < 1) (hα2 : α < 1 / 2) (hB0 : (B 0).PosDef)
    {c : ℝ} (hc : 0 ≤ c) (t : ℕ) :
    0 ≤ delta6 α β * c + delta7 α β * potentialPsi (tildeB0 f x_star (B 0)) +
      delta8 α β * ∑ i ∈ Finset.range t, scaledGap f M x_star (x i) :=
  have hβ0 := hα.trans hβ
  add_nonneg (add_nonneg (mul_nonneg (delta6_pos hα hα2 hβ0 hβ1).le hc)
      (mul_nonneg (delta7_pos hα hα2 hβ0 hβ1).le
        (potentialPsi_nonneg (posDef_tildeB0 hf x_star hB0))))
    (mul_nonneg (delta8_pos hα hα2 hβ0 hβ1).le
      (Finset.sum_nonneg fun i _ ↦ scaledGap_nonneg f M x_star (x i)))

/-- **Theorem 4.1 (prefix-index exponential sum form)**:
exact finite-prefix split at `k₀ = 0` when `C₀ ≤ delta1Sharp` and `k₀ = min t ⌈t₀⌉₊` when
`delta1Sharp < C₀`, for every `t : ℕ`. -/
theorem superlinear_rate_sum_exp_prefix {f : EuclideanSpace ℝ ι → ℝ} {M α β : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (htraj : IsArmijoWolfeBFGS f α β x B η) (hunit : IsUnitStepFirst f α β x B η)
    (hα : 0 < α) (hβ : α < β) (hβ1 : β < 1) (hα2 : α < 1 / 2) (hB0 : (B 0).PosDef)
    (t : ℕ) :
    let k0 : ℕ :=
      if suboptimalityGap f x_star (x 0) ≤ delta1Sharp M α β then 0
      else min t (Nat.ceil (t0Threshold f M α β x_star (x 0) (B 0)))
    (f (x t) - f x_star) / (f (x 0) - f x_star) ≤
      (1 - Real.exp (-(delta6 α β * (k0 : ℝ) +
          delta7 α β * potentialPsi (tildeB0 f x_star (B 0)) +
          delta8 α β * ∑ i ∈ Finset.range t, scaledGap f M x_star (x i)) / (t : ℝ))) ^ t := by
  classical
  intro k0
  set E := delta6 α β * (k0 : ℝ) + delta7 α β * potentialPsi (tildeB0 f x_star (B 0)) +
    delta8 α β * ∑ i ∈ Finset.range t, scaledGap f M x_star (x i)
  have hβ0 := hα.trans hβ
  have hE_nn : 0 ≤ E := superlinear_E_nonneg x hf x_star hα hβ hβ1 hα2 hB0 (Nat.cast_nonneg k0) t
  have hbase_nn : 0 ≤ 1 - Real.exp (-E / (t : ℝ)) := by
    have h1 : Real.exp (-E / (t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr <| by
      rw [neg_div]; exact neg_nonpos.mpr (div_nonneg hE_nn (Nat.cast_nonneg t))
    linarith
  rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht_pos
  · simp only [pow_zero]; by_cases h0 : f (x 0) - f x_star = 0 <;> simp [h0]
  · by_cases hnz : ∀ i < t, gradient f (x i) ≠ 0
    · set P := Optimization.hessianMat f x_star; have hP := hf.posDef_hessianMat x_star
      have hk0_le : k0 ≤ t := by
        dsimp only [k0]; split_ifs
        · exact Nat.zero_le t
        · exact min_le_left _ _
      have hk0_gap : ∀ i ∈ Finset.range t, k0 ≤ i →
          suboptimalityGap f x_star (x i) ≤ delta1Sharp M α β := fun i hi hik ↦ by
        dsimp only [k0] at hik; split_ifs at hik with hC0
        · have := htraj.apply_le_of_le hα.le hβ1 hB0 (Nat.zero_le i)
          rw [suboptimalityGap_def] at hC0 ⊢; linarith
        · have hi_lt := Finset.mem_range.mp hi
          have hceil_le : Nat.ceil (t0Threshold f M α β x_star (x 0) (B 0)) ≤ i := by
            rcases le_or_gt t (Nat.ceil (t0Threshold f M α β x_star (x 0) (B 0))) with hle | hlt
            · rw [min_eq_left hle] at hik; omega
            · rw [min_eq_right hlt.le] at hik; exact hik
          exact (suboptimalityGap_le_delta1_of_t0Threshold_le hf hx_star htraj hα hβ hβ1 hα2 hB0
            ((Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_le))).trans (delta1_le_delta1Sharp M α β)
      let I_pre := Finset.range k0; let I_ge := (Finset.range t).filter fun i ↦ k0 ≤ i
      let I_bad := (Finset.range t).filter fun i ↦
        k0 ≤ i ∧ ¬ (delta2 α ≤ rhoSeq f x_star x B i ∧ rhoSeq f x_star x B i ≤ delta3 β)
      let I_bar := (Finset.range t).filter fun i ↦
        k0 ≤ i ∧ delta2 α ≤ rhoSeq f x_star x B i ∧ rhoSeq f x_star x B i ≤ delta3 β
      have hdisj_bad_bar : Disjoint I_bad I_bar :=
        Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ h1.2 h2.2
      have hunion_ge : I_bad ∪ I_bar = I_ge := by
        ext i; simp only [I_bad, I_bar, I_ge, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        tauto
      have hdisj_pre_ge : Disjoint I_pre I_ge := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        simp only [I_pre, I_ge, Finset.mem_range, Finset.mem_filter] at h1 h2; omega
      have hunion_all : I_pre ∪ I_ge = Finset.range t := by
        ext i; simp only [I_pre, I_ge, Finset.mem_union, Finset.mem_range, Finset.mem_filter]
        exact ⟨fun h ↦ h.elim (fun hi ↦ hi.trans_le hk0_le) (fun ⟨hi, _⟩ ↦ hi),
          fun hi ↦ (lt_or_ge i k0).imp_right fun h ↦ ⟨hi, h⟩⟩
      have hcard_eq : k0 + I_bad.card + I_bar.card = t := by
        rw [add_assoc, ← Finset.card_range k0, ← Finset.card_union_of_disjoint hdisj_bad_bar,
          hunion_ge, ← Finset.card_union_of_disjoint hdisj_pre_ge, hunion_all, Finset.card_range]
      have hls := fun i (hi : i < t) ↦
        lemma_line_search_trajectory htraj hα.le hβ1 hB0 P hP (hnz i hi)
      let pn : ℕ → ℝ := fun i ↦ pHat f P (x i) (x (i + 1)) * nHat f P (x i) (x (i + 1))
      have hpn_all : ∀ i ∈ Finset.range t, (1 / 2 : ℝ) * Real.exp (-delta6 α β) ≤ pn i :=
        fun i hi ↦ by
          have hi_lt := Finset.mem_range.mp hi
          have hexp6 : (1 / 2 : ℝ) * Real.exp (-delta6 α β) = α * (1 - β) := by
            have h2ab : 0 < 2 * α * (1 - β) := mul_pos (by linarith) (sub_pos.mpr hβ1)
            rw [delta6_def, Real.exp_neg, Real.exp_log (one_div_pos.mpr h2ab)]; simp [one_div]; ring
          rw [hexp6]; exact mul_le_mul (hls i hi_lt).2.1 (hls i hi_lt).2.2.1
            (sub_nonneg.mpr hβ1.le) (hα.le.trans (hls i hi_lt).2.1)
      have hpn_pre :
          (1 / 2 : ℝ) ^ k0 * Real.exp (-(delta6 α β * (k0 : ℝ))) ≤ ∏ i ∈ I_pre, pn i := by
        have h := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦
          hpn_all i (Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hk0_le))
        rw [Finset.prod_const, Finset.card_range, mul_pow, ← Real.exp_nat_mul] at h
        simpa only [mul_neg, mul_comm (k0 : ℝ) (delta6 α β)] using h
      have hpn_bad : (1 / 2 : ℝ) ^ I_bad.card * Real.exp (-(delta6 α β * (I_bad.card : ℝ))) ≤
          ∏ i ∈ I_bad, pn i := by
        have hsub : I_bad ⊆ Finset.range t := Finset.filter_subset _ _
        have h := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ hpn_all i (hsub hi)
        rw [Finset.prod_const, mul_pow, ← Real.exp_nat_mul] at h
        simpa only [mul_neg, mul_comm (I_bad.card : ℝ) (delta6 α β)] using h
      set T := (2 * delta2 α - 1 / 16 - Real.log (delta2 α)) / (2 * delta2 α - 17 / 16)
      set s_bar_ω := ∑ i ∈ I_bar, Conic.nesterovOmega (rhoSeq f x_star x B i - 1)
      set s_bar_D := ∑ i ∈ I_bar, scaledGap f M x_star (x i)
      set s_D := ∑ i ∈ Finset.range t, scaledGap f M x_star (x i)
      have hpn_bar : (1 / 2 : ℝ) ^ I_bar.card * Real.exp (-(delta5 α β * s_bar_ω + T * s_bar_D)) ≤
          ∏ i ∈ I_bar, pn i := by
        rw [isUnitStepFirst_def] at hunit
        have hstep : ∀ i ∈ I_bar, (1 / 2 : ℝ) * Real.exp (-(delta5 α β *
            Conic.nesterovOmega (rhoSeq f x_star x B i - 1) + T * scaledGap f M x_star (x i))) ≤
            pn i := fun i hi ↦ by
          have hmem := Finset.mem_filter.mp hi
          have hCi := hk0_gap i hmem.1 hmem.2.1; have hBi := htraj.posDef_B hβ1 hB0 i
          have hstep1 := lem_unit_step_size_sharp hf hx_star hBi hα hα2 hβ0 hβ1 hCi
            (by rw [← rhoSeq_def]; exact hmem.2.2.1) (by rw [← rhoSeq_def]; exact hmem.2.2.2)
          have hxn : x (i + 1) = x i + (1 : ℝ) • qnDir f (B i) (x i) := by
            rw [(traj_step' htraj i).2.1, hunit i hstep1]
          simpa only [pn, rhoSeq_def] using i_bar_factor_ge hf hx_star hBi hP hα hα2 hβ1
            (hnz i (Finset.mem_range.mp hmem.1)) hxn hstep1 hCi
            (by rw [← rhoSeq_def]; exact hmem.2.2.1) (by rw [← rhoSeq_def]; exact hmem.2.2.2)
        have h := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hstep
        rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum] at h
        simpa only [s_bar_ω, s_bar_D, Finset.sum_neg_distrib, Finset.sum_add_distrib,
          Finset.mul_sum] using h
      have hpn_total : (1 / 2 : ℝ) ^ t * Real.exp (-(delta6 α β * (k0 : ℝ) +
            delta6 α β * (I_bad.card : ℝ) + delta5 α β * s_bar_ω + T * s_bar_D)) ≤
          ∏ i ∈ Finset.range t, pn i := by
        have hmul := mul_le_mul (mul_le_mul hpn_pre hpn_bad (by positivity)
          (le_trans (by positivity) hpn_pre)) hpn_bar (by positivity)
          (mul_nonneg (le_trans (by positivity) hpn_pre) (le_trans (by positivity) hpn_bad))
        have heq1 : (1 / 2 : ℝ) ^ t * Real.exp (-(delta6 α β * (k0 : ℝ) +
              delta6 α β * (I_bad.card : ℝ) + delta5 α β * s_bar_ω + T * s_bar_D)) =
            ((1 / 2 : ℝ) ^ k0 * Real.exp (-(delta6 α β * (k0 : ℝ)))) *
            ((1 / 2 : ℝ) ^ I_bad.card * Real.exp (-(delta6 α β * (I_bad.card : ℝ)))) *
            ((1 / 2 : ℝ) ^ I_bar.card * Real.exp (-(delta5 α β * s_bar_ω + T * s_bar_D))) := by
          rw [← hcard_eq, pow_add, pow_add, show -(delta6 α β * (k0 : ℝ) +
              delta6 α β * (I_bad.card : ℝ) + delta5 α β * s_bar_ω + T * s_bar_D) =
              -(delta6 α β * (k0 : ℝ)) + -(delta6 α β * (I_bad.card : ℝ)) +
              -(delta5 α β * s_bar_ω + T * s_bar_D) from by ring, Real.exp_add, Real.exp_add]
          ring
        rw [mul_assoc (∏ i ∈ I_pre, pn i), ← Finset.prod_union hdisj_bad_bar, hunion_ge,
          ← Finset.prod_union hdisj_pre_ge, hunion_all] at hmul
        exact heq1 ▸ hmul
      have hq_prod := prod_qHat_ge hf hx_star hnz
      have hcm_prod := prod_cosThetaSq_div_mHat_ge hf hx_star htraj hα hβ1 hB0 hnz
      let fac : ℕ → ℝ := fun i ↦ pHat f P (x i) (x (i + 1)) * qHat f P x_star (x i) *
        nHat f P (x i) (x (i + 1)) * cosThetaSq P (gradient f (x i)) (x (i + 1) - x i) /
        mHat f P (x i) (x (i + 1))
      set E0 := delta6 α β * (k0 : ℝ) + delta6 α β * (I_bad.card : ℝ) +
        delta5 α β * s_bar_ω + T * s_bar_D + potentialPsi (tildeB0 f x_star (B 0)) + 3 * s_D
      have hE0_le_prod : Real.exp (-E0) ≤ ∏ i ∈ Finset.range t, fac i := by
        have hpn_nn := Finset.prod_nonneg fun i hi ↦ le_trans (by positivity) (hpn_all i hi)
        have hmul := mul_le_mul (mul_le_mul hpn_total hq_prod (by positivity) hpn_nn) hcm_prod
          (Real.exp_nonneg _) (mul_nonneg hpn_nn (le_trans (by positivity) hq_prod))
        have h_half_two : (1 / 2 : ℝ) ^ t * (2 : ℝ) ^ t = 1 := by rw [← mul_pow]; norm_num
        have heq1 : Real.exp (-E0) =
            ((1 / 2 : ℝ) ^ t * Real.exp (-(delta6 α β * (k0 : ℝ) + delta6 α β * (I_bad.card : ℝ) +
              delta5 α β * s_bar_ω + T * s_bar_D))) *
            ((2 : ℝ) ^ t * Real.exp (-(2 * s_D))) *
            Real.exp (-(potentialPsi (tildeB0 f x_star (B 0)) + s_D)) := by
          calc Real.exp (-E0) = ((1 / 2 : ℝ) ^ t * (2 : ℝ) ^ t) * Real.exp (-E0) := by
                rw [h_half_two, one_mul]
            _ = _ := by
                rw [show -E0 = -(delta6 α β * (k0 : ℝ) + delta6 α β * (I_bad.card : ℝ) +
                    delta5 α β * s_bar_ω + T * s_bar_D) + -(2 * s_D) +
                    -(potentialPsi (tildeB0 f x_star (B 0)) + s_D) from by dsimp only [E0]; ring,
                  Real.exp_add, Real.exp_add]; ring
        have hfac_split :
            (∏ i ∈ Finset.range t, pn i) * (∏ i ∈ Finset.range t, qHat f P x_star (x i)) *
            (∏ i ∈ Finset.range t, cosThetaSq P (gradient f (x i)) (x (i + 1) - x i) /
              mHat f P (x i) (x (i + 1))) = ∏ i ∈ Finset.range t, fac i := by
          simp only [fac, pn, mul_div_assoc, Finset.prod_mul_distrib]; ring
        exact heq1 ▸ hfac_split ▸ hmul
      have hE0_le_E : E0 ≤ E := superlinear_exponent_le hf hx_star htraj hα hβ hβ1 hα2 hB0 hnz
        hdisj_bad_bar (fun i hi ↦ (Finset.mem_filter.mp hi).1)
        (fun i hi ↦ (Finset.mem_filter.mp hi).1) fun i hi ↦ (Finset.mem_filter.mp hi).2.2
      have hroot : Real.exp (-E / (t : ℝ)) ≤ (∏ i ∈ Finset.range t, fac i) ^ ((t : ℝ)⁻¹) := by
        have h1 := Real.rpow_le_rpow (Real.exp_nonneg (-E))
          ((Real.exp_le_exp.mpr (neg_le_neg hE0_le_E)).trans hE0_le_prod)
          (inv_nonneg.mpr (Nat.cast_nonneg t))
        rwa [← Real.exp_mul, ← div_eq_mul_inv] at h1
      have hfac_mem : ∀ i ∈ Finset.range t, 0 ≤ fac i ∧ fac i ≤ 1 := fun i hi ↦ by
        have hi_lt := Finset.mem_range.mp hi
        have hne : x i ≠ x_star := fun h0 ↦
          hnz i hi_lt ((hf.gradient_eq_zero_iff_eq hx_star (x i)).mpr h0)
        have hden := sub_pos_of_isMinOn_of_ne hf.strictConvexOn hx_star hne
        have hst := traj_step' htraj i
        dsimp only [fac]
        rw [pHat_mul_qHat_mul_nHat_mul_cosThetaSq_div_mHat hP (htraj.posDef_B hβ1 hB0 i) hst.1
          (hnz i hi_lt) (sub_pos.mp hden) hst.2.1
          (by rw [← dotProduct_weightedGradDiff_weightedStep hP]; exact (hls i hi_lt).2.2.2.2.1)]
        exact ⟨div_nonneg (sub_nonneg.mpr (htraj.apply_succ_le hα.le hβ1 hB0 i)) hden.le,
          (div_le_one hden).mpr (sub_le_sub_left (hx_star (mem_univ (x (i + 1)))) _)⟩
      have h0_prod : 0 ≤ 1 - (∏ i ∈ Finset.range t, fac i) ^ ((t : ℝ)⁻¹) := by
        linarith [Real.rpow_le_one (Finset.prod_nonneg fun i hi ↦ (hfac_mem i hi).1)
          (Finset.prod_le_one₀ (fun i hi ↦ (hfac_mem i hi).1) (fun i hi ↦ (hfac_mem i hi).2))
          (inv_nonneg.mpr (Nat.cast_nonneg t))]
      exact (suboptimality_ratio_le_geom_mean_product htraj hα.le hβ1 hB0 P hP
        hf.differentiable hf.convexOn hx_star ht_pos).trans
        (pow_le_pow_left₀ h0_prod (by linarith) t)
    · push Not at hnz; rcases hnz with ⟨i0, hi0, hg0⟩
      have hfx_i0 := eq_of_gradient_eq_zero_of_convex hf.differentiable hf.convexOn hx_star hg0
      have hfx_t : f (x t) = f x_star := le_antisymm
        (by linarith [htraj.apply_le_of_le hα.le hβ1 hB0 hi0.le]) (hx_star (mem_univ (x t)))
      rw [hfx_t, sub_self, zero_div]; exact pow_nonneg hbase_nn t

private lemma pow_one_sub_exp_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (t : ℕ) :
    (1 - Real.exp (-a / (t : ℝ))) ^ t ≤ (1 - Real.exp (-b / (t : ℝ))) ^ t := by
  have h1 : Real.exp (-a / (t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr <| by
    rw [neg_div]; exact neg_nonpos.mpr (div_nonneg ha (Nat.cast_nonneg t))
  have h2 := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hab) (Nat.cast_nonneg t))
  exact pow_le_pow_left₀ (by linarith) (by linarith) t

/-- **Theorem 4.1 (exponential sum form with `⌈t₀⌉₊`)**:
holds for all `t : ℕ` without assuming `t₀` is an integer. -/
theorem superlinear_rate_sum_exp {f : EuclideanSpace ℝ ι → ℝ} {M α β : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (htraj : IsArmijoWolfeBFGS f α β x B η) (hunit : IsUnitStepFirst f α β x B η)
    (hα : 0 < α) (hβ : α < β) (hβ1 : β < 1) (hα2 : α < 1 / 2) (hB0 : (B 0).PosDef)
    (t : ℕ) :
    (f (x t) - f x_star) / (f (x 0) - f x_star) ≤
      (1 - Real.exp (-(delta6 α β * (Nat.ceil (t0Threshold f M α β x_star (x 0) (B 0)) : ℝ) +
          delta7 α β * potentialPsi (tildeB0 f x_star (B 0)) +
          delta8 α β * ∑ i ∈ Finset.range t, scaledGap f M x_star (x i)) / (t : ℝ))) ^ t := by
  have hbase := superlinear_rate_sum_exp_prefix hf hx_star htraj hunit hα hβ hβ1 hα2 hB0 t
  dsimp only at hbase
  set k0 : ℕ := if suboptimalityGap f x_star (x 0) ≤ delta1Sharp M α β then 0
    else min t (Nat.ceil (t0Threshold f M α β x_star (x 0) (B 0)))
  have h6 := delta6_pos hα hα2 (hα.trans hβ) hβ1
  have hk0 : k0 ≤ Nat.ceil (t0Threshold f M α β x_star (x 0) (B 0)) := by
    dsimp only [k0]; split_ifs
    · exact Nat.zero_le _
    · exact min_le_right _ _
  have hE1 := superlinear_E_nonneg x hf x_star hα hβ hβ1 hα2 hB0 (Nat.cast_nonneg k0) t
  exact hbase.trans (pow_one_sub_exp_mono hE1
    (by linarith [mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hk0) h6.le]) t)

/-- **Theorem 4.1 (polynomial sum form with `⌈t₀⌉₊`)**:
replaces `1 - exp(-x)` by `x` in `superlinear_rate_sum_exp`. -/
theorem superlinear_rate_sum {f : EuclideanSpace ℝ ι → ℝ} {M α β : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (htraj : IsArmijoWolfeBFGS f α β x B η) (hunit : IsUnitStepFirst f α β x B η)
    (hα : 0 < α) (hβ : α < β) (hβ1 : β < 1) (hα2 : α < 1 / 2) (hB0 : (B 0).PosDef)
    (t : ℕ) :
    (f (x t) - f x_star) / (f (x 0) - f x_star) ≤
      ((delta6 α β * (Nat.ceil (t0Threshold f M α β x_star (x 0) (B 0)) : ℝ) +
          delta7 α β * potentialPsi (tildeB0 f x_star (B 0)) +
          delta8 α β * ∑ i ∈ Finset.range t, scaledGap f M x_star (x i)) / (t : ℝ)) ^ t :=
  (superlinear_rate_sum_exp hf hx_star htraj hunit hα hβ hβ1 hα2 hB0 t).trans
    (pow_one_sub_exp_le_div
      (superlinear_E_nonneg x hf x_star hα hβ hβ1 hα2 hB0 (Nat.cast_nonneg _) t) le_rfl t)

/-- Exact-`t₀` sum bound when `C₀ ≤ delta1Sharp` or `t ≤ t₀` or `t₀` is an integer. -/
theorem superlinear_rate_sum_of_exact {f : EuclideanSpace ℝ ι → ℝ} {M α β : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (htraj : IsArmijoWolfeBFGS f α β x B η) (hunit : IsUnitStepFirst f α β x B η)
    (hα : 0 < α) (hβ : α < β) (hβ1 : β < 1) (hα2 : α < 1 / 2) (hB0 : (B 0).PosDef)
    (t : ℕ)
    (hexact : suboptimalityGap f x_star (x 0) ≤ delta1Sharp M α β ∨
      (t : ℝ) ≤ t0Threshold f M α β x_star (x 0) (B 0) ∨
      t0Threshold f M α β x_star (x 0) (B 0) =
        (Nat.ceil (t0Threshold f M α β x_star (x 0) (B 0)) : ℝ)) :
    (f (x t) - f x_star) / (f (x 0) - f x_star) ≤
      ((delta6 α β * t0Threshold f M α β x_star (x 0) (B 0) +
          delta7 α β * potentialPsi (tildeB0 f x_star (B 0)) +
          delta8 α β * ∑ i ∈ Finset.range t, scaledGap f M x_star (x i)) / (t : ℝ)) ^ t := by
  have hbase := superlinear_rate_sum_exp_prefix hf hx_star htraj hunit hα hβ hβ1 hα2 hB0 t
  dsimp only at hbase
  set k0 : ℕ := if suboptimalityGap f x_star (x 0) ≤ delta1Sharp M α β then 0
    else min t (Nat.ceil (t0Threshold f M α β x_star (x 0) (B 0)))
  have h6 := delta6_pos hα hα2 (hα.trans hβ) hβ1
  have hk0 : (k0 : ℝ) ≤ t0Threshold f M α β x_star (x 0) (B 0) := by
    dsimp only [k0]; split_ifs with hC0
    · simpa using t0Threshold_nonneg hf α β x_star (x 0) hB0
    · rcases hexact with h1 | h2 | h3
      · exact absurd h1 hC0
      · exact (Nat.cast_le.mpr (min_le_left _ _)).trans h2
      · exact (Nat.cast_le.mpr (min_le_right _ _)).trans h3.symm.le
  have hE1 := superlinear_E_nonneg x hf x_star hα hβ hβ1 hα2 hB0 (Nat.cast_nonneg k0) t
  exact hbase.trans (pow_one_sub_exp_le_div hE1
    (by linarith [mul_le_mul_of_nonneg_left hk0 h6.le]) t)

/-- **Theorem 4.1**:
global affine-invariant non-asymptotic superlinear convergence rate of unit-step-first
Armijo-Wolfe BFGS under strict convexity and strong self-concordance, holding verbatim for
all real `t₀` and all `t : ℕ`. -/
theorem superlinear_rate {f : EuclideanSpace ℝ ι → ℝ} {M α β : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (htraj : IsArmijoWolfeBFGS f α β x B η) (hunit : IsUnitStepFirst f α β x B η)
    (hα : 0 < α) (hβ : α < β) (hβ1 : β < 1) (hα2 : α < 1 / 2) (hB0 : (B 0).PosDef)
    (t : ℕ) :
    (f (x t) - f x_star) / (f (x 0) - f x_star) ≤
      ((delta6 α β * t0Threshold f M α β x_star (x 0) (B 0) +
          delta7 α β * potentialPsi (tildeB0 f x_star (B 0)) +
          delta8 α β * scaledGap f M x_star (x 0) *
            (potentialPsi (barB0 f M x_star (x 0) (B 0)) +
              3 * (1 + scaledGap f M x_star (x 0)) ^ 2 / (α * (1 - β)))) / (t : ℝ)) ^ t := by
  have hbase := superlinear_rate_sum_exp_prefix hf hx_star htraj hunit hα hβ hβ1 hα2 hB0 t
  dsimp only at hbase
  set k0 : ℕ := if suboptimalityGap f x_star (x 0) ≤ delta1Sharp M α β then 0
    else min t (Nat.ceil (t0Threshold f M α β x_star (x 0) (B 0)))
  have hβ0 := hα.trans hβ; have h6 := delta6_pos hα hα2 hβ0 hβ1
  have h8 := delta8_pos hα hα2 hβ0 hβ1
  have ht0 := t0Threshold_nonneg hf α β x_star (x 0) hB0
  set D0 := scaledGap f M x_star (x 0); set ψ := potentialPsi (barB0 f M x_star (x 0) (B 0))
  set B_sum := D0 * (ψ + 3 * (1 + D0) ^ 2 / (α * (1 - β)))
  set E1 := delta6 α β * (k0 : ℝ) + delta7 α β * potentialPsi (tildeB0 f x_star (B 0)) +
    delta8 α β * ∑ i ∈ Finset.range t, scaledGap f M x_star (x i)
  set E2 := delta6 α β * t0Threshold f M α β x_star (x 0) (B 0) +
    delta7 α β * potentialPsi (tildeB0 f x_star (B 0)) + delta8 α β * B_sum
  have hE1_nn : 0 ≤ E1 := superlinear_E_nonneg x hf x_star hα hβ hβ1 hα2 hB0 (Nat.cast_nonneg k0) t
  have hE1_le : E1 ≤ E2 := by
    by_cases hC0 : suboptimalityGap f x_star (x 0) ≤ delta1Sharp M α β
    · have hk0 : (k0 : ℝ) = 0 := by simp [k0, hC0]
      have h8_le := mul_le_mul_of_nonneg_left
        (sum_scaledGap_le hf hx_star htraj hα hβ hβ1 hα2 hB0 t) h8.le
      have h6_le := mul_le_mul_of_nonneg_left ht0 h6.le
      dsimp only [E1, E2]; rw [hk0, mul_zero] at *; linarith
    · push Not at hC0
      have hk0_lt : (k0 : ℝ) < t0Threshold f M α β x_star (x 0) (B 0) + 1 := by
        have h1 : (k0 : ℝ) ≤ (Nat.ceil (t0Threshold f M α β x_star (x 0) (B 0)) : ℝ) := by
          dsimp only [k0]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hC0)]
          exact Nat.cast_le.mpr (min_le_right _ _)
        exact h1.trans_lt (Nat.ceil_lt_add_one ht0)
      have h4_D0 := fifteen_lt_delta4_mul_scaledGap_of_delta1Sharp_lt hf hα2 hβ0 hβ1 hC0
      have h8_gt : 2 * delta4 α β * delta6 α β < delta8 α β := by
        have h5 := delta5_pos α β; have hd2 := fifteen_div_sixteen_le_delta2 α
        have hlog := Real.log_le_sub_one_of_pos (delta2_pos α)
        have hlast : 0 ≤ (2 * delta2 α - 1 / 16 - Real.log (delta2 α)) /
            (2 * delta2 α - 17 / 16) := div_nonneg (by linarith) (by linarith)
        rw [delta8_def]; linarith
      have hD0 := scaledGap_nonneg f M x_star (x 0)
      have h6_le_8D0 : delta6 α β ≤ delta8 α β * (2 * D0) := by
        have h1 : delta6 α β < 4 * (delta4 α β * D0) * delta6 α β := by nlinarith
        have h2 := mul_le_mul_of_nonneg_right h8_gt.le (by linarith : 0 ≤ 2 * D0); linarith
      have h8_diff := mul_le_mul_of_nonneg_left
        (sum_scaledGap_add_two_mul_le hf hx_star htraj hα hβ hβ1 hB0 t) h8.le
      have h6_k0 : delta6 α β * (k0 : ℝ) ≤
          delta6 α β * t0Threshold f M α β x_star (x 0) (B 0) + delta6 α β := by nlinarith
      dsimp only [E1, E2]; linarith
  simpa only [E2, B_sum, D0, ψ, mul_assoc] using
    hbase.trans (pow_one_sub_exp_le_div hE1_nn hE1_le t)

/-- Multiplicative form of Theorem 4.1. -/
theorem superlinear_rate_mul {f : EuclideanSpace ℝ ι → ℝ} {M α β : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (htraj : IsArmijoWolfeBFGS f α β x B η) (hunit : IsUnitStepFirst f α β x B η)
    (hα : 0 < α) (hβ : α < β) (hβ1 : β < 1) (hα2 : α < 1 / 2) (hB0 : (B 0).PosDef)
    (t : ℕ) :
    f (x t) - f x_star ≤
      ((delta6 α β * t0Threshold f M α β x_star (x 0) (B 0) +
          delta7 α β * potentialPsi (tildeB0 f x_star (B 0)) +
          delta8 α β * scaledGap f M x_star (x 0) *
            (potentialPsi (barB0 f M x_star (x 0) (B 0)) +
              3 * (1 + scaledGap f M x_star (x 0)) ^ 2 / (α * (1 - β)))) / (t : ℝ)) ^ t *
        (f (x 0) - f x_star) := by
  have hdiv := superlinear_rate hf hx_star htraj hunit hα hβ hβ1 hα2 hB0 t
  rcases eq_or_lt_of_le (sub_nonneg.mpr (hx_star (mem_univ (x 0)))) with h0 | hpos
  · have := htraj.apply_le_of_le hα.le hβ1 hB0 (Nat.zero_le t)
    have hxt : f (x t) - f x_star = 0 :=
      le_antisymm (by linarith) (sub_nonneg.mpr (hx_star (mem_univ (x t))))
    rw [hxt, ← h0, mul_zero]
  · exact (div_le_iff₀ hpos).mp hdiv

/-- **Corollary 4.1**:
specialization of Theorem 4.1 to scaled-identity initialization `B₀ = a • 1` (`0 < a`). -/
theorem coro_superlinear_rate {f : EuclideanSpace ℝ ι → ℝ} {M α β a : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (htraj : IsArmijoWolfeBFGS f α β x B η) (hunit : IsUnitStepFirst f α β x B η)
    (hα : 0 < α) (hβ : α < β) (hβ1 : β < 1) (hα2 : α < 1 / 2)
    (ha : 0 < a) (hB0 : B 0 = a • (1 : Matrix ι ι ℝ)) (t : ℕ) :
    (f (x t) - f x_star) / (f (x 0) - f x_star) ≤
      ((delta6 α β * t0Threshold f M α β x_star (x 0) (B 0) +
          delta7 α β * delta2Init f x_star a +
          delta8 α β * scaledGap f M x_star (x 0) *
            (delta1Init f M x_star (x 0) a +
              3 * (1 + scaledGap f M x_star (x 0)) ^ 2 / (α * (1 - β)))) / (t : ℝ)) ^ t := by
  have hB0_pos : (B 0).PosDef := by rw [hB0]; exact Matrix.PosDef.one.smul ha
  have hψ := potentialPsi_tildeB0_and_barB0_smul_one
    (M := M) (x0 := x 0) (hf.posDef_hessianMat x_star) a
  rw [← hB0] at hψ
  have hrate := superlinear_rate hf hx_star htraj hunit hα hβ hβ1 hα2 hB0_pos t
  rwa [hψ.1, hψ.2] at hrate

end SuperlinearRate

end Papers.arxiv_2507_00361
