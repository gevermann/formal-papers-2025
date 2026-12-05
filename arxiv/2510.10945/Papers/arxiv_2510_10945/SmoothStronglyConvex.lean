module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haishan Ye, Xiangyu Chang, Xi Chen, "A
   Unified Zeroth-Order Optimization Framework via Oblivious Randomized Sketching",
   arXiv:2510.10945, https://arxiv.org/abs/2510.10945. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10945.ConvexQuadratic

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real

/-!
# Convergence Analysis for Smooth and Strongly Convex Objectives

Formalizes Section 5 of Haishan Ye, Xiangyu Chang, and Xi Chen, *A Unified Zeroth-Order
Optimization Framework via Oblivious Randomized Sketching* (`arXiv:2510.10945`), under standard
Lean axioms:

* **Lemma `lem:g_prop1`** (`Sec5_convergence_smooth_convex.tex:9-17`, `appendix.tex:151-188`):
  `zoTaylorErrVec`, `zoGradEst_eq_of_hessianLipschitz`.
* **Lemma `lemma:th_part1`** (`Sec5_convergence_smooth_convex.tex:21-32`,
  `appendix.tex:189-221`):
  `lemma_th_part1_of_events`, `lemma_th_part1`, `lemma_th_part1_two_delta`.
* **Lemma `lemma:th_part2`** (`Sec5_convergence_smooth_convex.tex:35-47`,
  `appendix.tex:223-314`):
  `localRegionRadius`, `localPerturbation`, `lemma_th_part2_of_events`, `lemma_th_part2`,
  `lemma_th_part2_three_delta`.
* **Theorem `thm:main2`** (`Sec5_convergence_smooth_convex.tex:51-57`):
  `thm_main2`.
* **Corollary `cor:main2`** (`Sec5_convergence_smooth_convex.tex:59-69`):
  `cor_main2_two_phase_deterministic`, `cor_main2_high_prob`, `cor_main2_complexity_bounds`.
-/

public section

namespace Papers.arxiv_2510_10945

noncomputable section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace
open MeasureTheory Set PaperLib

/-! ### 1. Lemma `lem:g_prop1`: Sketched Gradient Structure under Hessian Lipschitzness -/

/-- Taylor-remainder error vector `w ∈ ℝ^ℓ` in Lemma `lem:g_prop1`, whose `i`-th entry is
`(φ(x + α s_i) - φ(x - α s_i) - 2 α ⟪∇φ(x), s_i⟫) / (2 α)`. -/
def zoTaylorErrVec {d ℓ : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Matrix (Fin d) (Fin ℓ) ℝ) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin ℓ) :=
  WithLp.toLp 2 fun i : Fin ℓ ↦
    (φ (x + α • colVec S i) - φ (x - α • colVec S i) - 2 * α * ⟪gradient φ x, colVec S i⟫) /
      (2 * α)

/-- Definitional unfolding of `zoTaylorErrVec`. -/
lemma zoTaylorErrVec_def {d ℓ : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Matrix (Fin d) (Fin ℓ) ℝ) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    zoTaylorErrVec φ S α x = WithLp.toLp 2 fun i : Fin ℓ ↦
      (φ (x + α • colVec S i) - φ (x - α • colVec S i) - 2 * α * ⟪gradient φ x, colVec S i⟫) /
        (2 * α) := by rfl

/-- Coordinate evaluation of `zoTaylorErrVec`. -/
@[simp] lemma zoTaylorErrVec_apply {d ℓ : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Matrix (Fin d) (Fin ℓ) ℝ) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin ℓ) :
    (zoTaylorErrVec φ S α x).ofLp i =
      (φ (x + α • colVec S i) - φ (x - α • colVec S i) - 2 * α * ⟪gradient φ x, colVec S i⟫) /
        (2 * α) := by rfl

/-- Bounded-noise norm estimate `‖zoNoiseVec f φ S α x‖ ^ 2 ≤ ℓ * σ ^ 2 / α ^ 2`. -/
private lemma norm_zoNoiseVec_sq_le {d ℓ : ℕ} {f φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {σ α : ℝ} (hnoise : IsBoundedNoise f φ σ) (hα : α ≠ 0)
    (S : Matrix (Fin d) (Fin ℓ) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖zoNoiseVec f φ S α x‖ ^ 2 ≤ (ℓ : ℝ) * σ ^ 2 / α ^ 2 := by
  obtain ⟨hσ, hbd⟩ := isBoundedNoise_iff.mp hnoise
  rw [EuclideanSpace.norm_sq_eq]
  have hcoord (i : Fin ℓ) : ‖(zoNoiseVec f φ S α x).ofLp i‖ ^ 2 ≤ σ ^ 2 / α ^ 2 := by
    rw [zoNoiseVec_apply, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hnum : |(f (x + α • colVec S i) - φ (x + α • colVec S i)) -
        (f (x - α • colVec S i) - φ (x - α • colVec S i))| ≤ 2 * σ := by
      linarith [abs_sub (f (x + α • colVec S i) - φ (x + α • colVec S i))
        (f (x - α • colVec S i) - φ (x - α • colVec S i)),
        hbd (x + α • colVec S i), hbd (x - α • colVec S i)]
    have hdiv_le : |(f (x + α • colVec S i) - φ (x + α • colVec S i)) -
        (f (x - α • colVec S i) - φ (x - α • colVec S i))| / (2 * |α|) ≤ σ / |α| := by
      rw [div_le_div_iff₀ (by positivity) (abs_pos.mpr hα)]; nlinarith [abs_pos.mpr hα]
    rw [show σ ^ 2 / α ^ 2 = (σ / |α|) ^ 2 by rw [div_pow, sq_abs]]
    exact pow_le_pow_left₀ (by positivity) hdiv_le 2
  calc ∑ i : Fin ℓ, ‖(zoNoiseVec f φ S α x).ofLp i‖ ^ 2
      ≤ ∑ _i : Fin ℓ, (σ ^ 2 / α ^ 2) := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (ℓ : ℝ) * σ ^ 2 / α ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Lemma `lem:g_prop1`**: under `Lhat`-Lipschitz Hessian (`HasHessianLipschitz φ Lhat`),
bounded oracle noise (`IsBoundedNoise f φ σ`), and `0 < α`, the sketched gradient estimator
decomposes as `g(x) = S Sᵀ ∇φ(x) + S w + S v` with
`‖w‖ ^ 2 ≤ (Lhat ^ 2 * α ^ 4 / 36) * ‖S‖_F ^ 6` and `‖v‖ ^ 2 ≤ ℓ * σ ^ 2 / α ^ 2`. -/
theorem zoGradEst_eq_of_hessianLipschitz {d ℓ : ℕ}
    {f φ : EuclideanSpace ℝ (Fin d) → ℝ} {Lhat σ α : ℝ}
    (hLhat : HasHessianLipschitz φ Lhat) (hnoise : IsBoundedNoise f φ σ) (hα : 0 < α)
    (S : Matrix (Fin d) (Fin ℓ) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    zoGradEst f S α x =
        (S * Sᵀ).toEuclideanLin (gradient φ x) +
          S.toEuclideanLin (zoTaylorErrVec φ S α x) +
          S.toEuclideanLin (zoNoiseVec f φ S α x) ∧
      ‖zoTaylorErrVec φ S α x‖ ^ 2 ≤ Lhat ^ 2 * α ^ 4 / 36 * frobNormSq S ^ 3 ∧
      ‖zoNoiseVec f φ S α x‖ ^ 2 ≤ (ℓ : ℝ) * σ ^ 2 / α ^ 2 := by
  have h2α : 2 * α ≠ 0 := mul_ne_zero two_ne_zero hα.ne'
  refine ⟨?_, ?_, norm_zoNoiseVec_sq_le hnoise hα.ne' S x⟩
  · rw [zoGradEst_def, ← sum_inner_colVec_smul_colVec, ← sum_smul_colVec, ← sum_smul_colVec,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← add_smul, ← add_smul, zoTaylorErrVec_apply, zoNoiseVec_apply]
    congr 1; field_simp [h2α]; ring
  · have hLhat0 : 0 ≤ Lhat := (hasHessianLipschitz_iff.mp hLhat).1
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord (i : Fin ℓ) :
        ‖(zoTaylorErrVec φ S α x).ofLp i‖ ^ 2 ≤
          Lhat ^ 2 * α ^ 4 / 36 * (‖colVec S i‖ ^ 2) ^ 3 := by
      have hplus := cubic_taylor_bound_of_hessianLipschitz hLhat x (x + α • colVec S i)
      have hminus := cubic_taylor_bound_of_hessianLipschitz hLhat x (x - α • colVec S i)
      rw [add_sub_cancel_left, inner_smul_right, norm_smul, Real.norm_of_nonneg hα.le] at hplus
      rw [sub_sub_cancel_left, inner_neg_right, inner_smul_right, matrixEnergyNormSq_neg, norm_neg,
        norm_smul, Real.norm_of_nonneg hα.le] at hminus
      set Dp : ℝ := φ (x + α • colVec S i) - φ x - α * ⟪gradient φ x, colVec S i⟫ -
          (1 / 2 : ℝ) * matrixEnergyNormSq (Optimization.hessianMatrix φ x) (α • colVec S i)
      set Dm : ℝ := φ (x - α • colVec S i) - φ x - -(α * ⟪gradient φ x, colVec S i⟫) -
          (1 / 2 : ℝ) * matrixEnergyNormSq (Optimization.hessianMatrix φ x) (α • colVec S i)
      have habs_le : |(zoTaylorErrVec φ S α x).ofLp i| ≤ Lhat * α ^ 2 * ‖colVec S i‖ ^ 3 / 6 := by
        rw [zoTaylorErrVec_apply, show φ (x + α • colVec S i) - φ (x - α • colVec S i) -
            2 * α * ⟪gradient φ x, colVec S i⟫ = Dp - Dm by simp only [Dp, Dm]; ring,
          abs_div, abs_of_pos (by positivity : 0 < 2 * α)]
        refine (div_le_div_of_nonneg_right (abs_sub Dp Dm) (by positivity)).trans ?_
        rw [div_le_div_iff₀ (by positivity : 0 < 2 * α) (by norm_num : (0 : ℝ) < 6)]
        nlinarith [hplus, hminus, mul_pow α ‖colVec S i‖ 3]
      rw [Real.norm_eq_abs, show Lhat ^ 2 * α ^ 4 / 36 * (‖colVec S i‖ ^ 2) ^ 3 =
        (Lhat * α ^ 2 * ‖colVec S i‖ ^ 3 / 6) ^ 2 by ring]
      exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
    have hsum_cube :
        ∑ i : Fin ℓ, (‖colVec S i‖ ^ 2) ^ 3 ≤ (∑ i : Fin ℓ, ‖colVec S i‖ ^ 2) ^ 3 := by
      calc ∑ i : Fin ℓ, (‖colVec S i‖ ^ 2) ^ 3
          ≤ ∑ i : Fin ℓ, ‖colVec S i‖ ^ 2 * (∑ j : Fin ℓ, ‖colVec S j‖ ^ 2) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ by
              have hsq := pow_le_pow_left₀ (sq_nonneg _)
                (Finset.single_le_sum (f := fun j : Fin ℓ ↦ ‖colVec S j‖ ^ 2)
                  (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)) 2
              rw [show (‖colVec S i‖ ^ 2) ^ 3 = ‖colVec S i‖ ^ 2 * (‖colVec S i‖ ^ 2) ^ 2 by ring]
              exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
        _ = (∑ i : Fin ℓ, ‖colVec S i‖ ^ 2) ^ 3 := by rw [← Finset.sum_mul]; ring
    calc ∑ i : Fin ℓ, ‖(zoTaylorErrVec φ S α x).ofLp i‖ ^ 2
        ≤ ∑ i : Fin ℓ, Lhat ^ 2 * α ^ 4 / 36 * (‖colVec S i‖ ^ 2) ^ 3 :=
          Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = Lhat ^ 2 * α ^ 4 / 36 * ∑ i : Fin ℓ, (‖colVec S i‖ ^ 2) ^ 3 := by rw [← Finset.mul_sum]
      _ ≤ Lhat ^ 2 * α ^ 4 / 36 * (∑ i : Fin ℓ, ‖colVec S i‖ ^ 2) ^ 3 :=
          mul_le_mul_of_nonneg_left hsum_cube (by positivity)
      _ = Lhat ^ 2 * α ^ 4 / 36 * frobNormSq S ^ 3 := by rw [frobNormSq_eq_sum_norm_colVec_sq]

/-! ### 2. Algebraic Helpers -/

private lemma inner_toEuclideanLin_eq {d ℓ : ℕ} (S : Matrix (Fin d) (Fin ℓ) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin ℓ)) :
    ⟪g, S.toEuclideanLin w⟫ = ⟪Sᵀ.toEuclideanLin g, w⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, Matrix.toLpLin_apply]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]

private lemma norm_add_add_sq_le {E : Type*} [NormedAddCommGroup E] (u w v : E) :
    ‖u + w + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 4 * ‖w‖ ^ 2 + 4 * ‖v‖ ^ 2 := by
  have h1 : ‖u + (w + v)‖ ^ 2 ≤ (‖u‖ + ‖w + v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  have h2 : ‖w + v‖ ^ 2 ≤ (‖w‖ + ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  rw [add_assoc]
  nlinarith [sq_nonneg (‖u‖ - ‖w + v‖), sq_nonneg (‖w‖ - ‖v‖)]

private lemma norm_add_add_cube_le {E : Type*} [NormedAddCommGroup E] (u w v : E) :
    ‖u + w + v‖ ^ 3 ≤ 4 * (‖u‖ ^ 3 + 4 * ‖w‖ ^ 3 + 4 * ‖v‖ ^ 3) := by
  have hcube (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
    have hnn : 0 ≤ 3 * (a + b) * (a - b) ^ 2 := by positivity
    linarith [show 4 * (a ^ 3 + b ^ 3) - (a + b) ^ 3 = 3 * (a + b) * (a - b) ^ 2 by ring]
  have htri : ‖u + w + v‖ ≤ ‖u‖ + (‖w‖ + ‖v‖) := by
    linarith [norm_add_le u w, norm_add_le (u + w) v]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 3
  have h2 := hcube ‖u‖ (‖w‖ + ‖v‖) (norm_nonneg u) (by positivity)
  have h3 := hcube ‖w‖ ‖v‖ (norm_nonneg w) (norm_nonneg v)
  linarith

private lemma neg_inner_sub_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u w v : E) :
    -⟪u, w⟫ - ⟪u, v⟫ ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 + ‖w‖ ^ 2 + ‖v‖ ^ 2 := by
  have h1 : 0 ≤ ‖(1 / 2 : ℝ) • u + w‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ‖(1 / 2 : ℝ) • u + v‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, norm_smul, inner_smul_left, conj_trivial,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h1 h2
  linarith

private lemma opNorm_sq_eq_opNorm_mul_transpose {d ℓ : ℕ} (S : Matrix (Fin d) (Fin ℓ) ℝ) :
    ‖S‖ ^ 2 = ‖S * Sᵀ‖ := by
  rw [← opNorm_transpose_mul_self_eq_mul_transpose S, sq]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.l2_opNorm_conjTranspose_mul_self S).symm

private lemma isObliviousSketch_mono_delta {Ω : Type*} [MeasurableSpace Ω] {d ℓ : ℕ}
    {P : Measure Ω} {S : Ω → Matrix (Fin d) (Fin ℓ) ℝ} {γ k δ₁ δ₂ : ℝ}
    (hS : IsObliviousSketch P S γ k δ₁) (hδ : δ₁ ≤ δ₂) :
    IsObliviousSketch P S γ k δ₂ := by
  rcases isObliviousSketch_iff.mp hS with ⟨hγ0, hγ1, hk1, hδ1, hprob⟩
  exact isObliviousSketch_iff.mpr
    ⟨hγ0, hγ1, hk1, lt_of_lt_of_le hδ1 hδ, fun A ↦ by linarith [hprob A]⟩

private lemma cube_le_of_sq_le {a B : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (h : a ^ 2 ≤ B ^ 2) :
    a ^ 3 ≤ B ^ 3 := by
  have h1 : √(a ^ 2) ≤ √(B ^ 2) := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq ha, Real.sqrt_sq hB] at h1
  exact pow_le_pow_left₀ ha h1 3

/-! ### 3. Lemma `lemma:th_part1`: Global One-Step Descent Bound -/

/-- **Lemma `lemma:th_part1` (deterministic one-step bound)**:
for a `μ`-strongly convex, `L`-smooth function `φ` with `Lhat`-Lipschitz Hessian, bounded noise
`σ`, minimizer `xStar`, `0 < k`, `0 < α`, and step size `η = ((5 + d / k) * L)⁻¹`, whenever
`‖S * Sᵀ‖ ≤ 5 / 4 + d / (4 * k)` and `(1 / 2) * ‖∇φ(x)‖ ^ 2 ≤ ‖Sᵀ ∇φ(x)‖ ^ 2`, Eq. `eq:dec`
holds. -/
theorem lemma_th_part1_of_events {d ℓ : ℕ}
    {f φ : EuclideanSpace ℝ (Fin d) → ℝ} {μ L Lhat σ k α η : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ φ)
    (hsmooth : Optimization.HasQuadSmooth L φ (gradient φ))
    (hLhat : HasHessianLipschitz φ Lhat) (hnoise : IsBoundedNoise f φ σ)
    (hmin : IsMinOn φ Set.univ xStar) (hk : 0 < k) (hα : 0 < α)
    (hη : η = ((5 + (d : ℝ) / k) * L)⁻¹)
    (S : Matrix (Fin d) (Fin ℓ) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hmat : ‖S * Sᵀ‖ ≤ 5 / 4 + (d : ℝ) / (4 * k))
    (hgrad : (1 / 2 : ℝ) * ‖gradient φ x‖ ^ 2 ≤ ‖Sᵀ.toEuclideanLin (gradient φ x)‖ ^ 2) :
    φ (x - η • zoGradEst f S α x) - φ xStar ≤
      (1 - μ / (4 * L) * (5 + (d : ℝ) / k)⁻¹) * (φ x - φ xStar) +
        3 / (2 * L) * (5 + (d : ℝ) / k)⁻¹ *
          (Lhat ^ 2 * α ^ 4 / 36 * frobNormSq S ^ 3 + (ℓ : ℝ) * σ ^ 2 / α ^ 2) := by
  have hL : 0 < L := hsmooth.lip_pos
  have hD_pos : 0 < 5 + (d : ℝ) / k := by positivity
  have hη_pos : 0 < η := by rw [hη]; positivity
  set g := zoGradEst f S α x
  set u := Sᵀ.toEuclideanLin (gradient φ x)
  set w := zoTaylorErrVec φ S α x
  set v := zoNoiseVec f φ S α x
  obtain ⟨hg_decomp, hw_le, hv_le⟩ := zoGradEst_eq_of_hessianLipschitz hLhat hnoise hα S x
  have hg_eq : g = S.toEuclideanLin (u + w + v) := by
    have h1 : (S * Sᵀ).toEuclideanLin (gradient φ x) = S.toEuclideanLin u := by
      ext j; simp [u, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    dsimp only [g, w, v]
    rw [hg_decomp, h1, map_add, map_add]
  have hsm := hsmooth.apply_le x (x - η • g)
  rw [sub_sub_cancel_left, sub_sub_cancel, inner_neg_right, inner_smul_right, norm_smul,
    Real.norm_of_nonneg hη_pos.le] at hsm
  have hinner_g : ⟪gradient φ x, g⟫ = ‖u‖ ^ 2 + ⟪u, w⟫ + ⟪u, v⟫ := by
    rw [hg_eq, inner_toEuclideanLin_eq, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq]
  have hlin_le : -(η * ⟪gradient φ x, g⟫) ≤ -(η / 2) * ‖u‖ ^ 2 + η * (‖w‖ ^ 2 + ‖v‖ ^ 2) := by
    rw [hinner_g]; nlinarith [neg_inner_sub_inner_le u w v]
  have hg_norm_sq : ‖g‖ ^ 2 ≤ ‖S * Sᵀ‖ * (2 * ‖u‖ ^ 2 + 4 * ‖w‖ ^ 2 + 4 * ‖v‖ ^ 2) := by
    rw [hg_eq]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le S (u + w + v)) 2
    rw [mul_pow, opNorm_sq_eq_opNorm_mul_transpose] at hsq
    exact hsq.trans (mul_le_mul_of_nonneg_left (norm_add_add_sq_le u w v) (norm_nonneg _))
  have hLη : L * (5 / 4 + (d : ℝ) / (4 * k)) * η = 1 / 4 := by
    rw [hη]; field_simp [hL.ne', hk.ne', hD_pos.ne']
  have hquad_le : L / 2 * (η * ‖g‖) ^ 2 ≤ (η / 4) * (‖u‖ ^ 2 + 2 * ‖w‖ ^ 2 + 2 * ‖v‖ ^ 2) := by
    have h2 : ‖g‖ ^ 2 ≤ (5 / 4 + (d : ℝ) / (4 * k)) * (2 * ‖u‖ ^ 2 + 4 * ‖w‖ ^ 2 + 4 * ‖v‖ ^ 2) :=
      hg_norm_sq.trans (mul_le_mul_of_nonneg_right hmat (by positivity))
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ L * η ^ 2 / 2 by positivity)
    have h4 : L * η ^ 2 * (5 / 4 + (d : ℝ) / (4 * k)) = η / 4 := by
      calc L * η ^ 2 * (5 / 4 + (d : ℝ) / (4 * k))
          = (L * (5 / 4 + (d : ℝ) / (4 * k)) * η) * η := by ring
        _ = η / 4 := by rw [hLη]; ring
    nlinarith [show L / 2 * (η * ‖g‖) ^ 2 = (L * η ^ 2 / 2) * ‖g‖ ^ 2 by ring]
  have hdiff : Differentiable ℝ φ :=
    (hasHessianLipschitz_iff.mp hLhat).2.1.differentiable (by decide)
  have hpl' : 2 * μ * (φ x - φ xStar) ≤ ‖gradient φ x‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left
      (sub_min_le_norm_grad_sq_div hμ hconv hdiff hmin x) (show (0 : ℝ) ≤ 2 * μ by positivity)
    have hcancel : 2 * μ * (1 / (2 * μ) * ‖gradient φ x‖ ^ 2) = ‖gradient φ x‖ ^ 2 := by
      field_simp [hμ.ne']
    linarith
  have hgrad_dec :
      μ / (4 * L) * (5 + (d : ℝ) / k)⁻¹ * (φ x - φ xStar) ≤ (η / 4) * ‖u‖ ^ 2 := by
    have hcoeff : η / 4 = (1 / (4 * L)) * (5 + (d : ℝ) / k)⁻¹ := by
      rw [hη]; field_simp [hL.ne', hD_pos.ne']
    rw [hcoeff, show μ / (4 * L) * (5 + (d : ℝ) / k)⁻¹ * (φ x - φ xStar) =
      ((1 / (4 * L)) * (5 + (d : ℝ) / k)⁻¹) * (μ * (φ x - φ xStar)) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have herr_inc :
      (3 * η / 2) * (‖w‖ ^ 2 + ‖v‖ ^ 2) ≤
        3 / (2 * L) * (5 + (d : ℝ) / k)⁻¹ *
          (Lhat ^ 2 * α ^ 4 / 36 * frobNormSq S ^ 3 + (ℓ : ℝ) * σ ^ 2 / α ^ 2) := by
    have hcoeff : 3 * η / 2 = 3 / (2 * L) * (5 + (d : ℝ) / k)⁻¹ := by
      rw [hη]; field_simp [hL.ne', hD_pos.ne']
    rw [hcoeff]
    exact mul_le_mul_of_nonneg_left (add_le_add hw_le hv_le) (by positivity)
  linarith

/-- High-probability helper for the two sketching events used in Lemma `lemma:th_part1`. -/
private lemma part1_events_high_prob {Ω : Type*} [MeasurableSpace Ω] {d ℓ : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → Matrix (Fin d) (Fin ℓ) ℝ} {k δ : ℝ}
    (hSm : Measurable S) (hS : IsObliviousSketch P S (1 / 4) k δ)
    (v : EuclideanSpace ℝ (Fin d)) :
    1 - 2 * δ ≤
      P.real {ω | ‖S ω * (S ω)ᵀ‖ ≤ 5 / 4 + (d : ℝ) / (4 * k) ∧
        frobNormSq (S ω) ≤ 5 * (ℓ : ℝ) / 4 + (d : ℝ) * (ℓ : ℝ) / (4 * k) ∧
        (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ ‖(S ω)ᵀ.toEuclideanLin v‖ ^ 2} := by
  have hk1 : 1 ≤ k := (isObliviousSketch_iff.mp hS).2.2.1
  have hδ0 : 0 < δ := (isObliviousSketch_iff.mp hS).2.2.2.1
  by_cases hd : 0 < d
  · have h1 := (isObliviousSketch_iff.mp hS).2.2.2.2 (1 : Matrix (Fin d) (Fin d) ℝ)
    have h2 := (isObliviousSketch_iff.mp hS).2.2.2.2 (rankOneMat hd v)
    have hm2 : MeasurableSet
        {ω | ‖(rankOneMat hd v)ᵀ * S ω * (S ω)ᵀ * rankOneMat hd v -
            (rankOneMat hd v)ᵀ * rankOneMat hd v‖ ≤
          (1 / 4 : ℝ) * (‖rankOneMat hd v‖ ^ 2 + frobNormSq (rankOneMat hd v) / k)} :=
      measurableSet_obliviousSketch_event hSm (rankOneMat hd v) _
    have hinter := measureReal_inter_ge hm2 h1 h2
    rw [show 1 - 2 * δ = 1 - (δ + δ) by ring]
    refine hinter.trans (measureReal_mono ?_)
    rintro ω ⟨hω1, hω2⟩
    simp only [Set.mem_ofPred_eq, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
      frobNormSq_one, Fintype.card_fin] at hω1 ⊢
    have h1_le : ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ ^ 2 ≤ 1 := by
      have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩; simp
    have hevt : ‖S ω * (S ω)ᵀ - (1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤
        (1 / 4 : ℝ) * (1 + (d : ℝ) / k) := by linarith
    have hSf := sketch_opNorm_and_frobNormSq_of_event (S ω) hevt
    have hvec := sketch_vec_norm_sq_bounds_of_event hd hk1 v (S ω) hω2
    exact ⟨by rw [← opNorm_sq_eq_opNorm_mul_transpose]; exact hSf.1, hSf.2, hvec.1⟩
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst hd0
    have huniv :
        {ω | ‖S ω * (S ω)ᵀ‖ ≤ 5 / 4 + ((0 : ℕ) : ℝ) / (4 * k) ∧
          frobNormSq (S ω) ≤ 5 * (ℓ : ℝ) / 4 + ((0 : ℕ) : ℝ) * (ℓ : ℝ) / (4 * k) ∧
          (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ ‖(S ω)ᵀ.toEuclideanLin v‖ ^ 2} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hM0 : S ω * (S ω)ᵀ = 0 := by ext i; exact Fin.elim0 i
      have hv0 : v = 0 := by ext i; exact Fin.elim0 i
      have hf0 : frobNormSq (S ω) = 0 := by simp [frobNormSq_def]
      rw [hM0, hv0, hf0]
      simp only [norm_zero, Nat.cast_zero, zero_div, add_zero, zero_mul, map_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, le_refl, and_true]
      exact ⟨by norm_num, by positivity⟩
    rw [huniv, show P.real Set.univ = 1 by simp [Measure.real, measure_univ]]
    linarith

/-- **Lemma `lemma:th_part1`** (calibrated with `δ / (2 * T)` to yield probability at least
`1 - δ / T`): for a `(1/4, k, δ / (2 * T))`-oblivious sketching matrix `S`, Eq. `eq:dec` holds
with probability at least `1 - δ / T`. -/
theorem lemma_th_part1 {Ω : Type*} [MeasurableSpace Ω] {d ℓ : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → Matrix (Fin d) (Fin ℓ) ℝ}
    {f φ : EuclideanSpace ℝ (Fin d) → ℝ} {μ L Lhat σ k δ T α η : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hSm : Measurable S) (hT : 0 < T)
    (hS : IsObliviousSketch P S (1 / 4) k (δ / (2 * T)))
    (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ φ)
    (hsmooth : Optimization.HasQuadSmooth L φ (gradient φ))
    (hLhat : HasHessianLipschitz φ Lhat) (hnoise : IsBoundedNoise f φ σ)
    (hmin : IsMinOn φ Set.univ xStar) (hα : 0 < α)
    (hη : η = ((5 + (d : ℝ) / k) * L)⁻¹)
    (x : EuclideanSpace ℝ (Fin d)) :
    1 - δ / T ≤
      P.real {ω |
        φ (x - η • zoGradEst f (S ω) α x) - φ xStar ≤
          (1 - μ / (4 * L) * (5 + (d : ℝ) / k)⁻¹) * (φ x - φ xStar) +
            3 / (2 * L) * (5 + (d : ℝ) / k)⁻¹ *
              (Lhat ^ 2 * α ^ 4 / 36 * frobNormSq (S ω) ^ 3 + (ℓ : ℝ) * σ ^ 2 / α ^ 2)} := by
  have hk : 0 < k := lt_of_lt_of_le zero_lt_one (isObliviousSketch_iff.mp hS).2.2.1
  have hev := part1_events_high_prob hSm hS (gradient φ x)
  rw [show 2 * (δ / (2 * T)) = δ / T by field_simp [hT.ne']] at hev
  refine hev.trans (measureReal_mono ?_)
  rintro ω ⟨hmat, _, hgrad⟩
  exact lemma_th_part1_of_events hμ hconv hsmooth hLhat hnoise hmin hk hα hη (S ω) x hmat hgrad

/-- **Lemma `lemma:th_part1` (literal `δ / T` calibration yielding probability `1 - 2 * δ / T`)**:
for a `(1/4, k, δ / T)`-oblivious sketching matrix `S`, Eq. `eq:dec` holds with probability at
least `1 - 2 * δ / T`. -/
theorem lemma_th_part1_two_delta {Ω : Type*} [MeasurableSpace Ω] {d ℓ : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → Matrix (Fin d) (Fin ℓ) ℝ}
    {f φ : EuclideanSpace ℝ (Fin d) → ℝ} {μ L Lhat σ k δ T α η : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hSm : Measurable S)
    (hS : IsObliviousSketch P S (1 / 4) k (δ / T))
    (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ φ)
    (hsmooth : Optimization.HasQuadSmooth L φ (gradient φ))
    (hLhat : HasHessianLipschitz φ Lhat) (hnoise : IsBoundedNoise f φ σ)
    (hmin : IsMinOn φ Set.univ xStar) (hα : 0 < α)
    (hη : η = ((5 + (d : ℝ) / k) * L)⁻¹)
    (x : EuclideanSpace ℝ (Fin d)) :
    1 - 2 * δ / T ≤
      P.real {ω |
        φ (x - η • zoGradEst f (S ω) α x) - φ xStar ≤
          (1 - μ / (4 * L) * (5 + (d : ℝ) / k)⁻¹) * (φ x - φ xStar) +
            3 / (2 * L) * (5 + (d : ℝ) / k)⁻¹ *
              (Lhat ^ 2 * α ^ 4 / 36 * frobNormSq (S ω) ^ 3 + (ℓ : ℝ) * σ ^ 2 / α ^ 2)} := by
  have hk : 0 < k := lt_of_lt_of_le zero_lt_one (isObliviousSketch_iff.mp hS).2.2.1
  have hev := part1_events_high_prob hSm hS (gradient φ x)
  rw [show 2 * (δ / T) = 2 * δ / T by ring] at hev
  refine hev.trans (measureReal_mono ?_)
  rintro ω ⟨hmat, _, hgrad⟩
  exact lemma_th_part1_of_events hμ hconv hsmooth hLhat hnoise hmin hk hα hη (S ω) x hmat hgrad

/-! ### 4. Lemma `lemma:th_part2`: Local One-Step Contraction Bound -/

/-- Radius of the local contraction region in Lemma `lemma:th_part2`:
`R = 3 * √2 * C₁ ^ 2 / (16 * √L * Lhat * C₂ ^ 3)`. -/
def localRegionRadius (C₁ L Lhat C₂ : ℝ) : ℝ :=
  3 * √2 * C₁ ^ 2 / (16 * √L * Lhat * C₂ ^ 3)

/-- Definitional unfolding of `localRegionRadius`. -/
lemma localRegionRadius_def (C₁ L Lhat C₂ : ℝ) :
    localRegionRadius C₁ L Lhat C₂ = 3 * √2 * C₁ ^ 2 / (16 * √L * Lhat * C₂ ^ 3) := by rfl

/-- Local asymptotic perturbation constant `C₄` in Lemma `lemma:th_part2`:
`C₄ = μ⁻¹ * (20 ℓ σ^2 / α^2 + 5 C₃^3 Lhat^2 α^4 / 9) +`
`8 C₂^3 Lhat / (3 C₁^2 μ) * (C₃^(9/2) Lhat^3 α^6 / 6^3 + ℓ^(3/2) σ^3 / α^3)`. -/
def localPerturbation (μ C₁ C₂ C₃ Lhat α σ : ℝ) (ℓ : ℕ) : ℝ :=
  μ⁻¹ * (20 * (ℓ : ℝ) * σ ^ 2 / α ^ 2 + 5 * C₃ ^ 3 * Lhat ^ 2 * α ^ 4 / 9) +
    8 * C₂ ^ 3 * Lhat / (3 * C₁ ^ 2 * μ) *
      (C₃ ^ (9 / 2 : ℝ) * Lhat ^ 3 * α ^ 6 / 6 ^ 3 + (ℓ : ℝ) ^ (3 / 2 : ℝ) * σ ^ 3 / α ^ 3)

/-- Definitional unfolding of `localPerturbation`. -/
lemma localPerturbation_def (μ C₁ C₂ C₃ Lhat α σ : ℝ) (ℓ : ℕ) :
    localPerturbation μ C₁ C₂ C₃ Lhat α σ ℓ =
      μ⁻¹ * (20 * (ℓ : ℝ) * σ ^ 2 / α ^ 2 + 5 * C₃ ^ 3 * Lhat ^ 2 * α ^ 4 / 9) +
        8 * C₂ ^ 3 * Lhat / (3 * C₁ ^ 2 * μ) *
          (C₃ ^ (9 / 2 : ℝ) * Lhat ^ 3 * α ^ 6 / 6 ^ 3 +
            (ℓ : ℝ) ^ (3 / 2 : ℝ) * σ ^ 3 / α ^ 3) := by rfl

private lemma localPerturbation_nonneg {μ C₁ C₂ C₃ Lhat α σ : ℝ} {ℓ : ℕ}
    (hμ : 0 < μ) (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hLhat : 0 ≤ Lhat) (hα : 0 < α) (hσ : 0 ≤ σ) :
    0 ≤ localPerturbation μ C₁ C₂ C₃ Lhat α σ ℓ := by
  rw [localPerturbation_def]
  have h1 : 0 ≤ C₃ ^ (9 / 2 : ℝ) := Real.rpow_nonneg hC₃ _
  have h2 : 0 ≤ (ℓ : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg ℓ) _
  positivity

private lemma local_ratio_eq {μ C₁ C₂ C₃ Lhat α σ A B : ℝ} {ℓ : ℕ}
    (hμ : μ ≠ 0) (hC₁ : C₁ ≠ 0) (hα : α ≠ 0) :
    (5 / (2 * C₁) * (C₃ ^ 3 * Lhat ^ 2 * α ^ 4 / 36 + (ℓ : ℝ) * σ ^ 2 / α ^ 2) +
        C₂ ^ 3 * Lhat / (3 * C₁ ^ 3) *
          (A * Lhat ^ 3 * α ^ 6 / 6 ^ 3 + B * σ ^ 3 / α ^ 3)) / (μ / (8 * C₁)) =
      μ⁻¹ * (20 * (ℓ : ℝ) * σ ^ 2 / α ^ 2 + 5 * C₃ ^ 3 * Lhat ^ 2 * α ^ 4 / 9) +
        8 * C₂ ^ 3 * Lhat / (3 * C₁ ^ 2 * μ) *
          (A * Lhat ^ 3 * α ^ 6 / 6 ^ 3 + B * σ ^ 3 / α ^ 3) := by
  field_simp [hμ, hC₁, hα]; ring

private lemma local_cubic_grad_bound {L Lhat C₁ C₂ η nu ng Δ : ℝ}
    (hL : 0 < L) (hLhat : 0 < Lhat) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hnu : 0 ≤ nu) (hng : 0 ≤ ng) (hη : η = (2 * C₁)⁻¹)
    (hgrad2 : nu ^ 2 ≤ (3 / 2 : ℝ) * ng ^ 2) (hng_le : ng ^ 2 ≤ 2 * L * Δ)
    (hlocal : √Δ ≤ localRegionRadius C₁ L Lhat C₂) :
    (2 * Lhat * η ^ 3 * C₂ ^ 3 / 3) * nu ^ 3 ≤ (C₁ / 4) * η ^ 2 * nu ^ 2 := by
  have hη_pos : 0 < η := by rw [hη]; positivity
  have hu_le_two : nu ≤ 2 * ng := by
    have h2 := Real.sqrt_le_sqrt (show nu ^ 2 ≤ (2 * ng) ^ 2 by nlinarith [hgrad2, sq_nonneg ng])
    rwa [Real.sqrt_sq hnu, Real.sqrt_sq (by positivity)] at h2
  have hgrad_le : ng ≤ √(2 * L) * √Δ := by
    have h1 := Real.sqrt_le_sqrt hng_le
    rwa [Real.sqrt_sq hng, Real.sqrt_mul (by positivity)] at h1
  have hcoef_le : (4 * Lhat * η * C₂ ^ 3 / 3) * ng ≤ C₁ / 4 := by
    have h1 : (4 * Lhat * η * C₂ ^ 3 / 3) * ng ≤
        (4 * Lhat * η * C₂ ^ 3 / 3) * (√(2 * L) * localRegionRadius C₁ L Lhat C₂) :=
      mul_le_mul_of_nonneg_left
        (hgrad_le.trans (mul_le_mul_of_nonneg_left hlocal (Real.sqrt_nonneg _))) (by positivity)
    have hsqrtL_ne : √L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
    have heq :
        (4 * Lhat * η * C₂ ^ 3 / 3) * (√(2 * L) * localRegionRadius C₁ L Lhat C₂) = C₁ / 4 := by
      rw [hη, Real.sqrt_mul (by norm_num) L, localRegionRadius_def,
        show (4 * Lhat * (2 * C₁)⁻¹ * C₂ ^ 3 / 3) *
            (√2 * √L * (3 * √2 * C₁ ^ 2 / (16 * √L * Lhat * C₂ ^ 3))) =
          (√2 * √2) * (4 * 3 * Lhat * C₂ ^ 3 * √L * C₁ ^ 2) /
            (3 * 2 * C₁ * 16 * √L * Lhat * C₂ ^ 3) by ring, Real.mul_self_sqrt (by norm_num)]
      field_simp [hC₁.ne', hLhat.ne', hC₂.ne', hsqrtL_ne]; norm_num
    linarith only [h1, heq]
  have h2 : (2 * Lhat * η ^ 3 * C₂ ^ 3 / 3) * nu ^ 3 ≤
      ((4 * Lhat * η * C₂ ^ 3 / 3) * ng) * (η ^ 2 * nu ^ 2) := by
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu_le_two (sq_nonneg nu))
      (show (0 : ℝ) ≤ 2 * Lhat * η ^ 3 * C₂ ^ 3 / 3 by positivity)
    linarith only [h3, show nu ^ 3 = nu * nu ^ 2 by ring]
  linarith only [h2,
    mul_le_mul_of_nonneg_right hcoef_le (show (0 : ℝ) ≤ η ^ 2 * nu ^ 2 by positivity)]

private lemma rpow_half_pow_eq {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (x ^ ((n : ℝ) / 2)) ^ 2 = x ^ n ∧ (x ^ ((n : ℝ) / 2)) ^ 3 = x ^ ((3 * (n : ℝ)) / 2) := by
  constructor
  · rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx]; push_cast
    rw [show (n : ℝ) / 2 * 2 = (n : ℝ) by ring, Real.rpow_natCast]
  · rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hx]; push_cast
    rw [show (n : ℝ) / 2 * 3 = (3 * (n : ℝ)) / 2 by ring]

/-- **Lemma `lemma:th_part2` (deterministic local one-step contraction)**:
in the local region `√(φ(x) - φ(xStar)) ≤ localRegionRadius C₁ L Lhat C₂` with step size
`η = (2 * C₁)⁻¹`, whenever the three sketching inequalities hold at `x`, Eq. `eq:dec1` holds. -/
theorem lemma_th_part2_of_events {d ℓ : ℕ}
    {f φ : EuclideanSpace ℝ (Fin d) → ℝ} {μ L Lhat σ k α C₁ C₂ C₃ η : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)}
    (S : Matrix (Fin d) (Fin ℓ) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ φ)
    (hsmooth : Optimization.HasQuadSmooth L φ (gradient φ))
    (hLhat_pos : 0 < Lhat) (hLhat : HasHessianLipschitz φ Lhat)
    (hnoise : IsBoundedNoise f φ σ) (hmin : IsMinOn φ Set.univ xStar)
    (hk : 0 < k) (hα : 0 < α) (hC₁_pos : 0 < C₁)
    (hC₁ : 5 * ‖Optimization.hessianMatrix φ x‖ +
      (Optimization.hessianMatrix φ x).trace / k ≤ C₁)
    (hC₂ : C₂ = √(5 / 4 + (d : ℝ) / (4 * k)))
    (hη : η = (2 * C₁)⁻¹)
    (hlocal : √(φ x - φ xStar) ≤ localRegionRadius C₁ L Lhat C₂)
    (hmat : ‖Sᵀ * Optimization.hessianMatrix φ x * S‖ ≤
      5 * ‖Optimization.hessianMatrix φ x‖ / 4 + (Optimization.hessianMatrix φ x).trace / (4 * k))
    (hS_op : ‖S‖ ≤ C₂) (hS_frob : frobNormSq S ≤ C₃)
    (hgrad : (1 / 2 : ℝ) * ‖gradient φ x‖ ^ 2 ≤ ‖Sᵀ.toEuclideanLin (gradient φ x)‖ ^ 2 ∧
      ‖Sᵀ.toEuclideanLin (gradient φ x)‖ ^ 2 ≤ (3 / 2 : ℝ) * ‖gradient φ x‖ ^ 2) :
    φ (x - η • zoGradEst f S α x) - φ xStar - localPerturbation μ C₁ C₂ C₃ Lhat α σ ℓ ≤
      (1 - μ / (8 * C₁)) * (φ x - φ xStar - localPerturbation μ C₁ C₂ C₃ Lhat α σ ℓ) := by
  have hL : 0 < L := hsmooth.lip_pos
  have hσ : 0 ≤ σ := (isBoundedNoise_iff.mp hnoise).1
  have hC₂_pos : 0 < C₂ := by rw [hC₂]; exact Real.sqrt_pos.mpr (by positivity)
  have hC₃ : 0 ≤ C₃ := (frobNormSq_nonneg S).trans hS_frob
  have hη_pos : 0 < η := by rw [hη]; positivity
  set g := zoGradEst f S α x
  set u := Sᵀ.toEuclideanLin (gradient φ x)
  set w := zoTaylorErrVec φ S α x
  set v := zoNoiseVec f φ S α x
  set H := Optimization.hessianMatrix φ x
  obtain ⟨hg_decomp, hw_le, hv_le⟩ := zoGradEst_eq_of_hessianLipschitz hLhat hnoise hα S x
  have hg_eq : g = S.toEuclideanLin (u + w + v) := by
    have h1 : (S * Sᵀ).toEuclideanLin (gradient φ x) = S.toEuclideanLin u := by
      ext j; simp [u, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    dsimp only [g, w, v]; rw [hg_decomp, h1, map_add, map_add]
  have htaylor_up :
      φ (x - η • g) ≤ φ x - η * ⟪gradient φ x, g⟫ + (η ^ 2 / 2) * matrixEnergyNormSq H g +
        (Lhat * η ^ 3 / 6) * ‖g‖ ^ 3 := by
    have ht := cubic_taylor_bound_of_hessianLipschitz hLhat x (x - η • g)
    rw [sub_sub_cancel_left, inner_neg_right, inner_smul_right, matrixEnergyNormSq_neg,
      matrixEnergyNormSq_smul, norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le] at ht
    linarith only [(abs_le.mp ht).2, mul_pow η ‖g‖ 3]
  have hlin_le : -(η * ⟪gradient φ x, g⟫) ≤ -(η / 2) * ‖u‖ ^ 2 + η * (‖w‖ ^ 2 + ‖v‖ ^ 2) := by
    have hinner_g : ⟪gradient φ x, g⟫ = ‖u‖ ^ 2 + ⟪u, w⟫ + ⟪u, v⟫ := by
      rw [hg_eq, inner_toEuclideanLin_eq, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq]
    rw [hinner_g]; nlinarith [neg_inner_sub_inner_le u w v]
  have hquad_le :
      (η ^ 2 / 2) * matrixEnergyNormSq H g ≤
        (C₁ / 4) * η ^ 2 * (‖u‖ ^ 2 + 2 * ‖w‖ ^ 2 + 2 * ‖v‖ ^ 2) := by
    have hmat_C₁ : ‖Sᵀ * H * S‖ ≤ C₁ / 4 := by
      linarith [show 5 * ‖H‖ / 4 + H.trace / (4 * k) = (5 * ‖H‖ + H.trace / k) / 4 by ring]
    have h0 : matrixEnergyNormSq H g ≤ ‖Sᵀ * H * S‖ * ‖u + w + v‖ ^ 2 := by
      rw [hg_eq]; exact matrixEnergyNormSq_mulVec_le H S (u + w + v)
    have h1 := h0.trans
      (mul_le_mul hmat_C₁ (norm_add_add_sq_le u w v) (sq_nonneg _) (by positivity))
    linarith only [mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ η ^ 2 / 2 by positivity)]
  have hcubic_le :
      (Lhat * η ^ 3 / 6) * ‖g‖ ^ 3 ≤
        (2 * Lhat * η ^ 3 * C₂ ^ 3 / 3) * (‖u‖ ^ 3 + 4 * ‖w‖ ^ 3 + 4 * ‖v‖ ^ 3) := by
    have hop : ‖g‖ ≤ C₂ * ‖u + w + v‖ := by
      rw [hg_eq]
      exact (norm_toEuclideanLin_le S _).trans (mul_le_mul_of_nonneg_right hS_op (norm_nonneg _))
    have hcube2 := (by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hop 3 :
      ‖g‖ ^ 3 ≤ C₂ ^ 3 * ‖u + w + v‖ ^ 3).trans
      (mul_le_mul_of_nonneg_left (norm_add_add_cube_le u w v) (by positivity))
    linarith only [mul_le_mul_of_nonneg_left hcube2 (show (0 : ℝ) ≤ Lhat * η ^ 3 / 6 by positivity)]
  have hcubic_u_le := local_cubic_grad_bound hL hLhat_pos hC₁_pos hC₂_pos (norm_nonneg u)
    (norm_nonneg _) hη hgrad.2 (norm_grad_sq_le_two_L_mul_sub hsmooth hmin x) hlocal
  have hwv_loose : η * (1 + (C₁ / 2) * η) * (‖w‖ ^ 2 + ‖v‖ ^ 2) ≤
      η * (1 + 8 * C₁ * η) * (‖w‖ ^ 2 + ‖v‖ ^ 2) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have hstep_comb :
      φ (x - η • g) - φ xStar ≤
        φ x - φ xStar - (1 / (8 * C₁)) * ‖u‖ ^ 2 + (5 / (2 * C₁)) * (‖w‖ ^ 2 + ‖v‖ ^ 2) +
          (C₂ ^ 3 * Lhat / (3 * C₁ ^ 3)) * (‖w‖ ^ 3 + ‖v‖ ^ 3) := by
    have hc_u : η * (1 / 2 - (C₁ / 2) * η) = 1 / (8 * C₁) := by
      rw [hη]; field_simp [hC₁_pos.ne']; ring
    have hc_wv2 : η * (1 + 8 * C₁ * η) = 5 / (2 * C₁) := by
      rw [hη]; field_simp [hC₁_pos.ne']; ring
    have hc_wv3 : 8 * C₂ ^ 3 * Lhat * η ^ 3 / 3 = C₂ ^ 3 * Lhat / (3 * C₁ ^ 3) := by
      rw [hη]; field_simp [hC₁_pos.ne']; ring
    have hmid :
        φ (x - η • g) - φ xStar ≤
          φ x - φ xStar - η * (1 / 2 - (C₁ / 2) * η) * ‖u‖ ^ 2 +
            η * (1 + 8 * C₁ * η) * (‖w‖ ^ 2 + ‖v‖ ^ 2) +
            (8 * C₂ ^ 3 * Lhat * η ^ 3 / 3) * (‖w‖ ^ 3 + ‖v‖ ^ 3) := by
      linarith only [htaylor_up, hlin_le, hquad_le, hcubic_le, hcubic_u_le, hwv_loose]
    rwa [hc_u, hc_wv2, hc_wv3] at hmid
  have hdiff : Differentiable ℝ φ :=
    (hasHessianLipschitz_iff.mp hLhat).2.1.differentiable (by decide)
  have hdec_term : μ / (8 * C₁) * (φ x - φ xStar) ≤ 1 / (8 * C₁) * ‖u‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left
      (sub_min_le_norm_grad_sq_div hμ hconv hdiff hmin x) (show (0 : ℝ) ≤ 2 * μ by positivity)
    have hcancel : 2 * μ * (1 / (2 * μ) * ‖gradient φ x‖ ^ 2) = ‖gradient φ x‖ ^ 2 := by
      field_simp [hμ.ne']
    have h1 : μ * (φ x - φ xStar) ≤ ‖u‖ ^ 2 := by linarith only [hmul, hcancel, hgrad.1]
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 / (8 * C₁) by positivity)
    linarith only [h2, show 1 / (8 * C₁) * (μ * (φ x - φ xStar)) =
      μ / (8 * C₁) * (φ x - φ xStar) by ring]
  have hw_sq_C₃ : ‖w‖ ^ 2 ≤ Lhat ^ 2 * α ^ 4 / 36 * C₃ ^ 3 :=
    hw_le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (frobNormSq_nonneg S) hS_frob 3)
      (by positivity))
  have hw_cube : ‖w‖ ^ 3 ≤ C₃ ^ (9 / 2 : ℝ) * Lhat ^ 3 * α ^ 6 / 6 ^ 3 := by
    obtain ⟨hp2, hp3⟩ := rpow_half_pow_eq hC₃ 3; norm_num at hp2 hp3
    have hB : 0 ≤ C₃ ^ (3 / 2 : ℝ) * Lhat * α ^ 2 / 6 := by
      have := Real.rpow_nonneg hC₃ (3 / 2 : ℝ); positivity
    rw [show C₃ ^ (9 / 2 : ℝ) * Lhat ^ 3 * α ^ 6 / 6 ^ 3 =
      (C₃ ^ (3 / 2 : ℝ) * Lhat * α ^ 2 / 6) ^ 3 by
        rw [show (C₃ ^ (3 / 2 : ℝ) * Lhat * α ^ 2 / 6) ^ 3 =
          (C₃ ^ (3 / 2 : ℝ)) ^ 3 * Lhat ^ 3 * α ^ 6 / 6 ^ 3 by ring, hp3]]
    exact cube_le_of_sq_le (norm_nonneg w) hB (by
      rwa [show (C₃ ^ (3 / 2 : ℝ) * Lhat * α ^ 2 / 6) ^ 2 = Lhat ^ 2 * α ^ 4 / 36 * C₃ ^ 3 by
        rw [show (C₃ ^ (3 / 2 : ℝ) * Lhat * α ^ 2 / 6) ^ 2 =
          Lhat ^ 2 * α ^ 4 / 36 * (C₃ ^ (3 / 2 : ℝ)) ^ 2 by ring, hp2]])
  have hv_cube : ‖v‖ ^ 3 ≤ (ℓ : ℝ) ^ (3 / 2 : ℝ) * σ ^ 3 / α ^ 3 := by
    have hℓ0 : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
    obtain ⟨hp2, hp3⟩ := rpow_half_pow_eq hℓ0 1; norm_num at hp2 hp3
    have hB : 0 ≤ (ℓ : ℝ) ^ (1 / 2 : ℝ) * σ / α := by
      have := Real.rpow_nonneg hℓ0 (1 / 2 : ℝ); positivity
    rw [show (ℓ : ℝ) ^ (3 / 2 : ℝ) * σ ^ 3 / α ^ 3 = ((ℓ : ℝ) ^ (1 / 2 : ℝ) * σ / α) ^ 3 by
      rw [show ((ℓ : ℝ) ^ (1 / 2 : ℝ) * σ / α) ^ 3 =
        ((ℓ : ℝ) ^ (1 / 2 : ℝ)) ^ 3 * σ ^ 3 / α ^ 3 by ring, hp3]]
    exact cube_le_of_sq_le (norm_nonneg v) hB (by
      rwa [show ((ℓ : ℝ) ^ (1 / 2 : ℝ) * σ / α) ^ 2 = (ℓ : ℝ) * σ ^ 2 / α ^ 2 by
        rw [show ((ℓ : ℝ) ^ (1 / 2 : ℝ) * σ / α) ^ 2 =
          ((ℓ : ℝ) ^ (1 / 2 : ℝ)) ^ 2 * σ ^ 2 / α ^ 2 by ring, hp2]])
  have hpre :
      φ (x - η • g) - φ xStar ≤
        (1 - μ / (8 * C₁)) * (φ x - φ xStar) +
          (5 / (2 * C₁) * (C₃ ^ 3 * Lhat ^ 2 * α ^ 4 / 36 + (ℓ : ℝ) * σ ^ 2 / α ^ 2) +
            C₂ ^ 3 * Lhat / (3 * C₁ ^ 3) *
              (C₃ ^ (9 / 2 : ℝ) * Lhat ^ 3 * α ^ 6 / 6 ^ 3 +
                (ℓ : ℝ) ^ (3 / 2 : ℝ) * σ ^ 3 / α ^ 3)) := by
    have h2_le := mul_le_mul_of_nonneg_left (by linarith only [hw_sq_C₃, hv_le] :
      ‖w‖ ^ 2 + ‖v‖ ^ 2 ≤ C₃ ^ 3 * Lhat ^ 2 * α ^ 4 / 36 + (ℓ : ℝ) * σ ^ 2 / α ^ 2)
      (show (0 : ℝ) ≤ 5 / (2 * C₁) by positivity)
    have h3_le := mul_le_mul_of_nonneg_left (add_le_add hw_cube hv_cube)
      (show (0 : ℝ) ≤ C₂ ^ 3 * Lhat / (3 * C₁ ^ 3) by positivity)
    linarith only [hstep_comb, hdec_term, h2_le, h3_le,
      show (1 - μ / (8 * C₁)) * (φ x - φ xStar) =
        φ x - φ xStar - μ / (8 * C₁) * (φ x - φ xStar) by ring]
  have hshift := linear_contraction_shift (show 0 < μ / (8 * C₁) by positivity) hpre
  rw [localPerturbation_def]
  rwa [local_ratio_eq hμ.ne' hC₁_pos.ne' hα.ne'] at hshift

/-- High-probability helper for the three sketching events used in Lemma `lemma:th_part2`. -/
private lemma part2_events_high_prob {Ω : Type*} [MeasurableSpace Ω] {d ℓ : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → Matrix (Fin d) (Fin ℓ) ℝ} {k δ : ℝ}
    (hSm : Measurable S) (hS : IsObliviousSketch P S (1 / 4) k δ)
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef) (v : EuclideanSpace ℝ (Fin d)) :
    1 - 3 * δ ≤
      P.real {ω |
        ‖(S ω)ᵀ * H * S ω‖ ≤ 5 * ‖H‖ / 4 + H.trace / (4 * k) ∧
        ‖S ω‖ ≤ √(5 / 4 + (d : ℝ) / (4 * k)) ∧
        frobNormSq (S ω) ≤ 5 * (ℓ : ℝ) / 4 + (d : ℝ) * (ℓ : ℝ) / (4 * k) ∧
        (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ ‖(S ω)ᵀ.toEuclideanLin v‖ ^ 2 ∧
        ‖(S ω)ᵀ.toEuclideanLin v‖ ^ 2 ≤ (3 / 2 : ℝ) * ‖v‖ ^ 2} := by
  have hk1 : 1 ≤ k := (isObliviousSketch_iff.mp hS).2.2.1
  have hδ0 : 0 < δ := (isObliviousSketch_iff.mp hS).2.2.2.1
  by_cases hd : 0 < d
  · have h1 := (isObliviousSketch_iff.mp hS).2.2.2.2 (CFC.sqrt H)
    have h2 := (isObliviousSketch_iff.mp hS).2.2.2.2 (1 : Matrix (Fin d) (Fin d) ℝ)
    have h3 := (isObliviousSketch_iff.mp hS).2.2.2.2 (rankOneMat hd v)
    have hm2 := measurableSet_obliviousSketch_event hSm (1 : Matrix (Fin d) (Fin d) ℝ)
      ((1 / 4 : ℝ) * (‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ ^ 2 +
        frobNormSq (1 : Matrix (Fin d) (Fin d) ℝ) / k))
    have hm3 := measurableSet_obliviousSketch_event hSm (rankOneMat hd v)
      ((1 / 4 : ℝ) * (‖rankOneMat hd v‖ ^ 2 + frobNormSq (rankOneMat hd v) / k))
    have hinter := measureReal_inter_ge hm3 (measureReal_inter_ge hm2 h1 h2) h3
    rw [show 1 - 3 * δ = 1 - (δ + δ + δ) by ring]
    refine hinter.trans (measureReal_mono ?_)
    rintro ω ⟨⟨hω1, hω2⟩, hω3⟩
    have hmat := opNorm_sketch_posSemidef_le_of_event hH hω1
    rw [show ((1 / 4 : ℝ) + 1) * ‖H‖ + (1 / 4 : ℝ) * H.trace / k =
      5 * ‖H‖ / 4 + H.trace / (4 * k) by ring] at hmat
    simp only [Set.mem_ofPred_eq, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
      frobNormSq_one, Fintype.card_fin] at hω2
    have h1_le : ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ ^ 2 ≤ 1 := by
      have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩; simp
    have hevt : ‖S ω * (S ω)ᵀ - (1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤
        (1 / 4 : ℝ) * (1 + (d : ℝ) / k) := by linarith
    have hSf := sketch_opNorm_and_frobNormSq_of_event (S ω) hevt
    have hSop : ‖S ω‖ ≤ √(5 / 4 + (d : ℝ) / (4 * k)) := by
      have hsq := Real.sqrt_le_sqrt hSf.1
      rwa [Real.sqrt_sq (norm_nonneg _)] at hsq
    have hvec := sketch_vec_norm_sq_bounds_of_event hd hk1 v (S ω) hω3
    exact ⟨hmat, hSop, hSf.2, hvec.1, hvec.2⟩
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst hd0
    have huniv :
        {ω | ‖(S ω)ᵀ * H * S ω‖ ≤ 5 * ‖H‖ / 4 + H.trace / (4 * k) ∧
          ‖S ω‖ ≤ √(5 / 4 + ((0 : ℕ) : ℝ) / (4 * k)) ∧
          frobNormSq (S ω) ≤ 5 * (ℓ : ℝ) / 4 + ((0 : ℕ) : ℝ) * (ℓ : ℝ) / (4 * k) ∧
          (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ ‖(S ω)ᵀ.toEuclideanLin v‖ ^ 2 ∧
          ‖(S ω)ᵀ.toEuclideanLin v‖ ^ 2 ≤ (3 / 2 : ℝ) * ‖v‖ ^ 2} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hS0 : S ω = 0 := by ext i; exact Fin.elim0 i
      have hH0 : H = 0 := by ext i; exact Fin.elim0 i
      have hv0 : v = 0 := by ext i; exact Fin.elim0 i
      have hf0 : frobNormSq (0 : Matrix (Fin 0) (Fin ℓ) ℝ) = 0 := by simp [frobNormSq_def]
      rw [hS0, hH0, hv0, hf0]
      simp only [Matrix.transpose_zero, Matrix.zero_mul, norm_zero, Matrix.trace_zero,
        Nat.cast_zero, zero_div, add_zero, zero_mul, map_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, le_refl, and_true]
      exact ⟨by norm_num, Real.sqrt_nonneg _, by positivity⟩
    rw [huniv, show P.real Set.univ = 1 by simp [Measure.real, measure_univ]]
    linarith

/-- **Lemma `lemma:th_part2`** (calibrated with `δ / (3 * T)` to yield probability at least
`1 - δ / T`): for a `(1/4, k, δ / (3 * T))`-oblivious sketching matrix `S`, Eq. `eq:dec1` holds
with probability at least `1 - δ / T`. -/
theorem lemma_th_part2 {Ω : Type*} [MeasurableSpace Ω] {d ℓ : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → Matrix (Fin d) (Fin ℓ) ℝ}
    {f φ : EuclideanSpace ℝ (Fin d) → ℝ} {μ L Lhat σ k δ T α C₁ C₂ C₃ η : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (x : EuclideanSpace ℝ (Fin d))
    (hSm : Measurable S) (hT : 0 < T)
    (hS : IsObliviousSketch P S (1 / 4) k (δ / (3 * T)))
    (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ φ)
    (hsmooth : Optimization.HasQuadSmooth L φ (gradient φ))
    (hLhat_pos : 0 < Lhat) (hLhat : HasHessianLipschitz φ Lhat)
    (hnoise : IsBoundedNoise f φ σ) (hmin : IsMinOn φ Set.univ xStar)
    (hα : 0 < α) (hC₁_pos : 0 < C₁)
    (hC₁ : 5 * ‖Optimization.hessianMatrix φ x‖ +
      (Optimization.hessianMatrix φ x).trace / k ≤ C₁)
    (hC₂ : C₂ = √(5 / 4 + (d : ℝ) / (4 * k)))
    (hC₃ : C₃ = 5 * (ℓ : ℝ) / 4 + (d : ℝ) * (ℓ : ℝ) / (4 * k))
    (hη : η = (2 * C₁)⁻¹)
    (hlocal : √(φ x - φ xStar) ≤ localRegionRadius C₁ L Lhat C₂) :
    1 - δ / T ≤
      P.real {ω |
        φ (x - η • zoGradEst f (S ω) α x) - φ xStar - localPerturbation μ C₁ C₂ C₃ Lhat α σ ℓ ≤
          (1 - μ / (8 * C₁)) * (φ x - φ xStar - localPerturbation μ C₁ C₂ C₃ Lhat α σ ℓ)} := by
  have hk : 0 < k := lt_of_lt_of_le zero_lt_one (isObliviousSketch_iff.mp hS).2.2.1
  have hH_psd : (Optimization.hessianMatrix φ x).PosSemidef :=
    (hessianMatrix_bounds_of_strongConvex_smooth hμ hconv hsmooth
      (hasHessianLipschitz_iff.mp hLhat).2.1 x).1.posSemidef
  have hev := part2_events_high_prob hSm hS hH_psd (gradient φ x)
  rw [show 3 * (δ / (3 * T)) = δ / T by field_simp [hT.ne']] at hev
  refine hev.trans (measureReal_mono ?_)
  rintro ω ⟨hmat, hSop, hSfrob, hgrad1, hgrad2⟩
  rw [← hC₂] at hSop; rw [← hC₃] at hSfrob
  exact lemma_th_part2_of_events (S ω) x hμ hconv hsmooth hLhat_pos hLhat hnoise hmin hk hα
    hC₁_pos hC₁ hC₂ hη hlocal hmat hSop hSfrob ⟨hgrad1, hgrad2⟩

/-- **Lemma `lemma:th_part2` (literal `δ / T` calibration yielding probability `1 - 3 * δ / T`)**:
for a `(1/4, k, δ / T)`-oblivious sketching matrix `S`, Eq. `eq:dec1` holds with probability at
least `1 - 3 * δ / T`. -/
theorem lemma_th_part2_three_delta {Ω : Type*} [MeasurableSpace Ω] {d ℓ : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → Matrix (Fin d) (Fin ℓ) ℝ}
    {f φ : EuclideanSpace ℝ (Fin d) → ℝ} {μ L Lhat σ k δ T α C₁ C₂ C₃ η : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (x : EuclideanSpace ℝ (Fin d))
    (hSm : Measurable S)
    (hS : IsObliviousSketch P S (1 / 4) k (δ / T))
    (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ φ)
    (hsmooth : Optimization.HasQuadSmooth L φ (gradient φ))
    (hLhat_pos : 0 < Lhat) (hLhat : HasHessianLipschitz φ Lhat)
    (hnoise : IsBoundedNoise f φ σ) (hmin : IsMinOn φ Set.univ xStar)
    (hα : 0 < α) (hC₁_pos : 0 < C₁)
    (hC₁ : 5 * ‖Optimization.hessianMatrix φ x‖ +
      (Optimization.hessianMatrix φ x).trace / k ≤ C₁)
    (hC₂ : C₂ = √(5 / 4 + (d : ℝ) / (4 * k)))
    (hC₃ : C₃ = 5 * (ℓ : ℝ) / 4 + (d : ℝ) * (ℓ : ℝ) / (4 * k))
    (hη : η = (2 * C₁)⁻¹)
    (hlocal : √(φ x - φ xStar) ≤ localRegionRadius C₁ L Lhat C₂) :
    1 - 3 * δ / T ≤
      P.real {ω |
        φ (x - η • zoGradEst f (S ω) α x) - φ xStar - localPerturbation μ C₁ C₂ C₃ Lhat α σ ℓ ≤
          (1 - μ / (8 * C₁)) * (φ x - φ xStar - localPerturbation μ C₁ C₂ C₃ Lhat α σ ℓ)} := by
  have hk : 0 < k := lt_of_lt_of_le zero_lt_one (isObliviousSketch_iff.mp hS).2.2.1
  have hH_psd : (Optimization.hessianMatrix φ x).PosSemidef :=
    (hessianMatrix_bounds_of_strongConvex_smooth hμ hconv hsmooth
      (hasHessianLipschitz_iff.mp hLhat).2.1 x).1.posSemidef
  have hev := part2_events_high_prob hSm hS hH_psd (gradient φ x)
  rw [show 3 * (δ / T) = 3 * δ / T by ring] at hev
  refine hev.trans (measureReal_mono ?_)
  rintro ω ⟨hmat, hSop, hSfrob, hgrad1, hgrad2⟩
  rw [← hC₂] at hSop; rw [← hC₃] at hSfrob
  exact lemma_th_part2_of_events (S ω) x hμ hconv hsmooth hLhat_pos hLhat hnoise hmin hk hα
    hC₁_pos hC₁ hC₂ hη hlocal hmat hSop hSfrob ⟨hgrad1, hgrad2⟩

/-! ### 5. Theorem `thm:main2`: Two-Regime One-Step Convergence Theorem -/

/-- **Theorem `thm:main2`**: combining Lemmas `lemma:th_part1` and `lemma:th_part2` for a
`(1/4, k, δ / (3 * T))`-oblivious sketching matrix `S`:
1. When `√(φ(x) - φ(xStar)) > localRegionRadius C₁ L Lhat C₂` with `η₁ = ((5 + d / k) * L)⁻¹`,
   Eq. `eq:dec` holds with probability at least `1 - δ / T`.
2. When `√(φ(x) - φ(xStar)) ≤ localRegionRadius C₁ L Lhat C₂` with `η₂ = (2 * C₁)⁻¹`,
   Eq. `eq:dec1` holds with probability at least `1 - δ / T`. -/
theorem thm_main2 {Ω : Type*} [MeasurableSpace Ω] {d ℓ : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → Matrix (Fin d) (Fin ℓ) ℝ}
    {f φ : EuclideanSpace ℝ (Fin d) → ℝ} {μ L Lhat σ k δ T α C₁ C₂ C₃ η₁ η₂ : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (x : EuclideanSpace ℝ (Fin d))
    (hSm : Measurable S) (hT : 0 < T)
    (hS : IsObliviousSketch P S (1 / 4) k (δ / (3 * T)))
    (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ φ)
    (hsmooth : Optimization.HasQuadSmooth L φ (gradient φ))
    (hLhat_pos : 0 < Lhat) (hLhat : HasHessianLipschitz φ Lhat)
    (hnoise : IsBoundedNoise f φ σ) (hmin : IsMinOn φ Set.univ xStar)
    (hα : 0 < α) (hC₁_pos : 0 < C₁)
    (hC₁ : 5 * ‖Optimization.hessianMatrix φ x‖ +
      (Optimization.hessianMatrix φ x).trace / k ≤ C₁)
    (hC₂ : C₂ = √(5 / 4 + (d : ℝ) / (4 * k)))
    (hC₃ : C₃ = 5 * (ℓ : ℝ) / 4 + (d : ℝ) * (ℓ : ℝ) / (4 * k))
    (hη₁ : η₁ = ((5 + (d : ℝ) / k) * L)⁻¹)
    (hη₂ : η₂ = (2 * C₁)⁻¹) :
    (localRegionRadius C₁ L Lhat C₂ < √(φ x - φ xStar) →
      1 - δ / T ≤
        P.real {ω |
          φ (x - η₁ • zoGradEst f (S ω) α x) - φ xStar ≤
            (1 - μ / (4 * L) * (5 + (d : ℝ) / k)⁻¹) * (φ x - φ xStar) +
              3 / (2 * L) * (5 + (d : ℝ) / k)⁻¹ *
                (Lhat ^ 2 * α ^ 4 / 36 * frobNormSq (S ω) ^ 3 + (ℓ : ℝ) * σ ^ 2 / α ^ 2)}) ∧
    (√(φ x - φ xStar) ≤ localRegionRadius C₁ L Lhat C₂ →
      1 - δ / T ≤
        P.real {ω |
          φ (x - η₂ • zoGradEst f (S ω) α x) - φ xStar -
              localPerturbation μ C₁ C₂ C₃ Lhat α σ ℓ ≤
            (1 - μ / (8 * C₁)) *
              (φ x - φ xStar - localPerturbation μ C₁ C₂ C₃ Lhat α σ ℓ)}) := by
  have hδ_pos : 0 < δ := by
    have h := (isObliviousSketch_iff.mp hS).2.2.2.1
    by_contra hle; push Not at hle
    linarith [div_nonpos_of_nonpos_of_nonneg hle (by positivity : (0 : ℝ) ≤ 3 * T)]
  have hS2 : IsObliviousSketch P S (1 / 4) k (δ / (2 * T)) :=
    isObliviousSketch_mono_delta hS (by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)
  exact ⟨fun _ ↦ lemma_th_part1 hSm hT hS2 hμ hconv hsmooth hLhat hnoise hmin hα hη₁ x,
    fun hloc ↦ lemma_th_part2 x hSm hT hS hμ hconv hsmooth hLhat_pos hLhat hnoise hmin hα
      hC₁_pos hC₁ hC₂ hC₃ hη₂ hloc⟩

/-! ### 6. Corollary `cor:main2`: Two-Phase Convergence and Complexity -/

/-- For `d > 0`, strong convexity, smoothness, and Hessian Lipschitzness imply `β₁ ≤ 1` and
`β₂ ≤ 1`. -/
private lemma phase1_phase2_rates_le_one {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ L Lhat k C₁ : ℝ} (hd : 0 < d) (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ φ)
    (hsmooth : Optimization.HasQuadSmooth L φ (gradient φ)) (hLhat : HasHessianLipschitz φ Lhat)
    (hk : 0 < k) (hC₁_pos : 0 < C₁)
    (hC₁ : ∀ x, 5 * ‖Optimization.hessianMatrix φ x‖ +
      (Optimization.hessianMatrix φ x).trace / k ≤ C₁) :
    μ / (4 * L) * (5 + (d : ℝ) / k)⁻¹ ≤ 1 ∧ μ / (8 * C₁) ≤ 1 := by
  have hL : 0 < L := hsmooth.lip_pos
  have hC2 : ContDiff ℝ 2 φ := (hasHessianLipschitz_iff.mp hLhat).2.1
  have hdiff : Differentiable ℝ φ := hC2.differentiable (by decide)
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have hsc := hconv.add_inner_add_half_le_of_hasFDerivAt ((hdiff 0).hasGradientAt.hasFDerivAt) e
  have hsm := hsmooth.apply_le 0 e
  rw [sub_zero, he] at hsc; rw [sub_zero, zero_sub, norm_neg, he] at hsm
  have hμ_le_L : μ ≤ L := by linarith
  have hβ1 : μ / (4 * L) * (5 + (d : ℝ) / k)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity : (0 : ℝ) < 5 + (d : ℝ) / k)]
    have h1 : μ / (4 * L) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have : (0 : ℝ) ≤ (d : ℝ) / k := by positivity
    linarith
  have hquad : μ ≤ matrixEnergyNormSq (Optimization.hessianMatrix φ 0) e := by
    by_contra hlt; push Not at hlt
    set δ := μ - matrixEnergyNormSq (Optimization.hessianMatrix φ 0) e
    have hLhat0 : 0 ≤ Lhat := (hasHessianLipschitz_iff.mp hLhat).1
    set t := δ / (Lhat + 1)
    have ht : 0 < t := by positivity
    have hsc_t := hconv.add_inner_add_half_le_of_hasFDerivAt
      ((hdiff 0).hasGradientAt.hasFDerivAt) (t • e)
    have htay := cubic_taylor_bound_of_hessianLipschitz hLhat 0 (t • e)
    rw [sub_zero, norm_smul, Real.norm_of_nonneg ht.le, he, mul_one] at hsc_t htay
    rw [matrixEnergyNormSq_smul] at htay
    have hmul : t ^ 2 * δ ≤ (Lhat / 3) * t ^ 3 := by nlinarith [(abs_le.mp htay).2]
    have hdiv : δ ≤ (Lhat / 3) * t := by nlinarith [sq_pos_of_pos ht]
    have hlt2 : (Lhat / 3) * t < δ := by
      calc (Lhat / 3) * t < (Lhat + 1) * (δ / (Lhat + 1)) :=
            mul_lt_mul_of_pos_right (by linarith) ht
        _ = δ := mul_div_cancel₀ δ (by linarith)
    linarith
  have hμ_le_H : μ ≤ ‖Optimization.hessianMatrix φ 0‖ := by
    have hcs := (le_abs_self _).trans
      (abs_real_inner_le_norm e ((Optimization.hessianMatrix φ 0).toEuclideanLin e))
    have hop := norm_toEuclideanLin_le (Optimization.hessianMatrix φ 0) e
    rw [matrixEnergyNormSq_def] at hquad; rw [he] at hcs hop; nlinarith
  have htr_nn : 0 ≤ (Optimization.hessianMatrix φ 0).trace :=
    (hessianMatrix_bounds_of_strongConvex_smooth hμ hconv hsmooth hC2 0).1.posSemidef.trace_nonneg
  exact ⟨hβ1, by rw [div_le_one (by positivity)]; linarith [hC₁ 0, div_nonneg htr_nn hk.le]⟩

/-- Generic scalar power telescoping over `n` steps of a shifted contraction. -/
private lemma scalar_telescope_pow {a : ℕ → ℝ} {β C : ℝ} (hβ1 : β ≤ 1) :
    ∀ n : ℕ, (∀ t < n, a (t + 1) - C ≤ (1 - β) * (a t - C)) →
      a n - C ≤ (1 - β) ^ n * (a 0 - C)
  | 0, _ => by simp
  | n + 1, hsteps => by
      have hih := scalar_telescope_pow hβ1 n fun t ht ↦ hsteps t (Nat.lt_succ_of_lt ht)
      calc a (n + 1) - C ≤ (1 - β) * (a n - C) := hsteps n (Nat.lt_succ_self n)
        _ ≤ (1 - β) * ((1 - β) ^ n * (a 0 - C)) := mul_le_mul_of_nonneg_left hih (by linarith)
        _ = (1 - β) ^ (n + 1) * (a 0 - C) := by rw [pow_succ']; ring

/-- Exponential-to-logarithmic contraction step. -/
private lemma exp_contraction_le {a₀ C M target β : ℝ} {T : ℕ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (htarget : 0 < target)
    (hM1 : a₀ - C ≤ M) (hM2 : target ≤ M)
    (hT : β⁻¹ * Real.log (M / target) ≤ (T : ℝ)) :
    (1 - β) ^ T * (a₀ - C) ≤ target := by
  by_cases hnn : 0 ≤ a₀ - C
  · have hM_pos : 0 < M := lt_of_lt_of_le htarget hM2
    have hTβ : Real.log (M / target) ≤ (T : ℝ) * β := by
      have hmul := mul_le_mul_of_nonneg_right hT hβ0.le
      rwa [show β⁻¹ * Real.log (M / target) * β = (β⁻¹ * β) * Real.log (M / target) by ring,
        inv_mul_cancel₀ hβ0.ne', one_mul] at hmul
    have hexp_le : Real.exp (-(T : ℝ) * β) ≤ target / M := by
      rw [Real.log_div hM_pos.ne' htarget.ne'] at hTβ
      calc Real.exp (-(T : ℝ) * β) ≤ Real.exp (Real.log (target / M)) :=
            Real.exp_le_exp.mpr (by rw [Real.log_div htarget.ne' hM_pos.ne']; linarith)
        _ = target / M := Real.exp_log (div_pos htarget hM_pos)
    calc (1 - β) ^ T * (a₀ - C)
        ≤ Real.exp (-(T : ℝ) * β) * (a₀ - C) :=
          mul_le_mul_of_nonneg_right (one_sub_pow_le_exp hβ1 T) hnn
      _ ≤ (target / M) * M := mul_le_mul hexp_le hM1 hnn (by positivity)
      _ = target := div_mul_cancel₀ target hM_pos.ne'
  · linarith [mul_nonpos_of_nonneg_of_nonpos
      (pow_nonneg (show 0 ≤ 1 - β by linarith) T) (le_of_not_ge hnn)]

/-- **Corollary `cor:main2` (deterministic two-phase schedule)**:
running Algorithm 1 for `T₁` global steps (`η₁ = ((5 + d / k) * L)⁻¹`) followed by `T₂` local
steps (`η₂ = (2 * C₁)⁻¹`), under explicit perturbation smallness in Phase 1 (`P₁ < R ^ 2`, where
`P₁ = (6 / μ) * (Lhat ^ 2 * α ^ 4 / 36 * C₃ ^ 3 + ℓ * σ ^ 2 / α ^ 2)` and
`R = localRegionRadius C₁ L Lhat C₂`) and `C₄ ≤ R ^ 2`, Phase 1 enters the local region
`√(φ(x_{T₁}) - φ(xStar)) ≤ R`, Phase 2 remains inside the local region at every step, and
after `T₂` local steps `φ(x_{T₁ + T₂}) - φ(xStar) ≤ ε + C₄`. -/
theorem cor_main2_two_phase_deterministic {d ℓ : ℕ}
    {f φ : EuclideanSpace ℝ (Fin d) → ℝ} {μ L Lhat σ k α C₁ C₂ C₃ η₁ η₂ ε : ℝ}
    {x₀ xStar : EuclideanSpace ℝ (Fin d)}
    (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ φ)
    (hsmooth : Optimization.HasQuadSmooth L φ (gradient φ))
    (hLhat_pos : 0 < Lhat) (hLhat : HasHessianLipschitz φ Lhat)
    (hnoise : IsBoundedNoise f φ σ) (hmin : IsMinOn φ Set.univ xStar)
    (hk : 0 < k) (hα : 0 < α) (hε : 0 < ε) (hC₁_pos : 0 < C₁)
    (hC₁ : ∀ x, 5 * ‖Optimization.hessianMatrix φ x‖ +
      (Optimization.hessianMatrix φ x).trace / k ≤ C₁)
    (hC₂ : C₂ = √(5 / 4 + (d : ℝ) / (4 * k)))
    (hC₃_nn : 0 ≤ C₃)
    (hη₁ : η₁ = ((5 + (d : ℝ) / k) * L)⁻¹) (hη₂ : η₂ = (2 * C₁)⁻¹)
    (S : ℕ → Matrix (Fin d) (Fin ℓ) ℝ) (T₁ T₂ : ℕ)
    (hP₁ : (6 / μ) * (Lhat ^ 2 * α ^ 4 / 36 * C₃ ^ 3 + (ℓ : ℝ) * σ ^ 2 / α ^ 2) <
      localRegionRadius C₁ L Lhat C₂ ^ 2)
    (hC₄ : localPerturbation μ C₁ C₂ C₃ Lhat α σ ℓ ≤ localRegionRadius C₁ L Lhat C₂ ^ 2)
    (hT₁ : (4 * L / μ) * (5 + (d : ℝ) / k) *
        Real.log (max (φ x₀ - φ xStar -
            (6 / μ) * (Lhat ^ 2 * α ^ 4 / 36 * C₃ ^ 3 + (ℓ : ℝ) * σ ^ 2 / α ^ 2))
          (localRegionRadius C₁ L Lhat C₂ ^ 2 -
            (6 / μ) * (Lhat ^ 2 * α ^ 4 / 36 * C₃ ^ 3 + (ℓ : ℝ) * σ ^ 2 / α ^ 2)) /
          (localRegionRadius C₁ L Lhat C₂ ^ 2 -
            (6 / μ) * (Lhat ^ 2 * α ^ 4 / 36 * C₃ ^ 3 + (ℓ : ℝ) * σ ^ 2 / α ^ 2))) ≤ (T₁ : ℝ))
    (hT₂ : (8 * C₁ / μ) *
        Real.log (max (localRegionRadius C₁ L Lhat C₂ ^ 2 -
            localPerturbation μ C₁ C₂ C₃ Lhat α σ ℓ) ε / ε) ≤ (T₂ : ℝ))
    (hphase1 : ∀ t < T₁,
      let xt := zoGradIter f S α (fun s ↦ if s < T₁ then η₁ else η₂) x₀ t
      ‖S t * (S t)ᵀ‖ ≤ 5 / 4 + (d : ℝ) / (4 * k) ∧
      frobNormSq (S t) ≤ C₃ ∧
      (1 / 2 : ℝ) * ‖gradient φ xt‖ ^ 2 ≤ ‖(S t)ᵀ.toEuclideanLin (gradient φ xt)‖ ^ 2)
    (hphase2 : ∀ s < T₂,
      let xt := zoGradIter f S α (fun r ↦ if r < T₁ then η₁ else η₂) x₀ (T₁ + s)
      ‖(S (T₁ + s))ᵀ * Optimization.hessianMatrix φ xt * S (T₁ + s)‖ ≤
        5 * ‖Optimization.hessianMatrix φ xt‖ / 4 +
          (Optimization.hessianMatrix φ xt).trace / (4 * k) ∧
      ‖S (T₁ + s)‖ ≤ C₂ ∧
      frobNormSq (S (T₁ + s)) ≤ C₃ ∧
      (1 / 2 : ℝ) * ‖gradient φ xt‖ ^ 2 ≤ ‖(S (T₁ + s))ᵀ.toEuclideanLin (gradient φ xt)‖ ^ 2 ∧
      ‖(S (T₁ + s))ᵀ.toEuclideanLin (gradient φ xt)‖ ^ 2 ≤ (3 / 2 : ℝ) * ‖gradient φ xt‖ ^ 2) :
    φ (zoGradIter f S α (fun s ↦ if s < T₁ then η₁ else η₂) x₀ (T₁ + T₂)) - φ xStar ≤
      ε + localPerturbation μ C₁ C₂ C₃ Lhat α σ ℓ := by
  have hL : 0 < L := hsmooth.lip_pos
  have hσ : 0 ≤ σ := (isBoundedNoise_iff.mp hnoise).1
  have hC₂_pos : 0 < C₂ := by rw [hC₂]; exact Real.sqrt_pos.mpr (by positivity)
  by_cases hd : 0 < d
  · obtain ⟨hβ₁1, hβ₂1⟩ := phase1_phase2_rates_le_one hd hμ hconv hsmooth hLhat hk hC₁_pos hC₁
    set ηSeq : ℕ → ℝ := fun s ↦ if s < T₁ then η₁ else η₂
    set x : ℕ → EuclideanSpace ℝ (Fin d) := zoGradIter f S α ηSeq x₀
    set R : ℝ := localRegionRadius C₁ L Lhat C₂
    set P₁ : ℝ := (6 / μ) * (Lhat ^ 2 * α ^ 4 / 36 * C₃ ^ 3 + (ℓ : ℝ) * σ ^ 2 / α ^ 2)
    set C₄ : ℝ := localPerturbation μ C₁ C₂ C₃ Lhat α σ ℓ
    set β₁ : ℝ := μ / (4 * L) * (5 + (d : ℝ) / k)⁻¹
    set β₂ : ℝ := μ / (8 * C₁)
    have hD_pos : 0 < 5 + (d : ℝ) / k := by positivity
    have hβ₁_pos : 0 < β₁ := by positivity
    have hβ₂_pos : 0 < β₂ := by positivity
    have hR_pos : 0 < R := by
      rw [show R = 3 * √2 * C₁ ^ 2 / (16 * √L * Lhat * C₂ ^ 3) from rfl]
      have : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
      have : 0 < √L := Real.sqrt_pos.mpr hL
      positivity
    have hPhase1_step (t : ℕ) (ht : t < T₁) :
        (φ (x (t + 1)) - φ xStar) - P₁ ≤ (1 - β₁) * ((φ (x t) - φ xStar) - P₁) := by
      obtain ⟨hmat, hfrob, hgrad⟩ := hphase1 t ht
      have hstep := lemma_th_part1_of_events hμ hconv hsmooth hLhat hnoise hmin hk hα hη₁
        (S t) (x t) hmat hgrad
      rw [← show x (t + 1) = x t - η₁ • zoGradEst f (S t) α (x t) by
        simp only [x, zoGradIter_succ, ηSeq, ht, ↓reduceIte]] at hstep
      have herr_le :
          3 / (2 * L) * (5 + (d : ℝ) / k)⁻¹ *
              (Lhat ^ 2 * α ^ 4 / 36 * frobNormSq (S t) ^ 3 + (ℓ : ℝ) * σ ^ 2 / α ^ 2) ≤
            3 / (2 * L) * (5 + (d : ℝ) / k)⁻¹ *
              (Lhat ^ 2 * α ^ 4 / 36 * C₃ ^ 3 + (ℓ : ℝ) * σ ^ 2 / α ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (frobNormSq_nonneg _) hfrob 3)
          (show (0 : ℝ) ≤ Lhat ^ 2 * α ^ 4 / 36 by positivity)
        linarith only [h1]
      have hshift := linear_contraction_shift hβ₁_pos (by linarith only [hstep, herr_le] :
        φ (x (t + 1)) - φ xStar ≤ (1 - β₁) * (φ (x t) - φ xStar) +
          3 / (2 * L) * (5 + (d : ℝ) / k)⁻¹ *
            (Lhat ^ 2 * α ^ 4 / 36 * C₃ ^ 3 + (ℓ : ℝ) * σ ^ 2 / α ^ 2))
      rwa [show (3 / (2 * L) * (5 + (d : ℝ) / k)⁻¹ *
          (Lhat ^ 2 * α ^ 4 / 36 * C₃ ^ 3 + (ℓ : ℝ) * σ ^ 2 / α ^ 2)) / β₁ = P₁ by
        simp only [β₁, P₁]; field_simp [hL.ne', hμ.ne', hD_pos.ne']; ring] at hshift
    have htel1 : (φ (x T₁) - φ xStar) - P₁ ≤ (1 - β₁) ^ T₁ * ((φ x₀ - φ xStar) - P₁) := by
      have h := scalar_telescope_pow (a := fun t ↦ φ (x t) - φ xStar) hβ₁1 T₁ hPhase1_step
      rwa [show x 0 = x₀ from zoGradIter_zero f S α ηSeq x₀] at h
    have hT₁_in_local : φ (x T₁) - φ xStar ≤ R ^ 2 := by
      have hβ₁_inv : β₁⁻¹ = (4 * L / μ) * (5 + (d : ℝ) / k) := by
        simp only [β₁]; field_simp [hL.ne', hμ.ne', hD_pos.ne']
      linarith [exp_contraction_le (a₀ := φ x₀ - φ xStar) (C := P₁)
        (M := max (φ x₀ - φ xStar - P₁) (R ^ 2 - P₁)) (target := R ^ 2 - P₁)
        hβ₁_pos hβ₁1 (by linarith) (le_max_left _ _) (le_max_right _ _) (by rwa [hβ₁_inv])]
    have hPhase2_inv : ∀ s ≤ T₂, φ (x (T₁ + s)) - φ xStar ≤ R ^ 2 ∧
        (φ (x (T₁ + s)) - φ xStar) - C₄ ≤ (1 - β₂) ^ s * ((φ (x T₁) - φ xStar) - C₄) := by
      intro s
      induction s with
      | zero => intro _; simp only [add_zero, pow_zero, one_mul]; exact ⟨hT₁_in_local, le_rfl⟩
      | succ s ih =>
          intro hs_le
          have hs_lt : s < T₂ := Nat.lt_of_succ_le hs_le
          obtain ⟨hloc_s, htel_s⟩ := ih (Nat.le_of_lt hs_lt)
          have hsqrt_s : √(φ (x (T₁ + s)) - φ xStar) ≤ R := by
            have h1 := Real.sqrt_le_sqrt hloc_s; rwa [Real.sqrt_sq hR_pos.le] at h1
          obtain ⟨hmat, hSop, hSfrob, hgrad1, hgrad2⟩ := hphase2 s hs_lt
          have hstep := lemma_th_part2_of_events (S (T₁ + s)) (x (T₁ + s)) hμ hconv hsmooth
            hLhat_pos hLhat hnoise hmin hk hα hC₁_pos (hC₁ (x (T₁ + s))) hC₂ hη₂ hsqrt_s
            hmat hSop hSfrob ⟨hgrad1, hgrad2⟩
          have hnot_lt : ¬ (T₁ + s < T₁) := by omega
          rw [← show x (T₁ + (s + 1)) = x (T₁ + s) - η₂ • zoGradEst f (S (T₁ + s)) α (x (T₁ + s))
            by rw [show T₁ + (s + 1) = (T₁ + s) + 1 by omega]
               simp only [x, zoGradIter_succ, ηSeq, hnot_lt, ↓reduceIte]] at hstep
          have h1m_nn : 0 ≤ 1 - β₂ := by linarith
          refine ⟨by nlinarith [mul_le_mul_of_nonneg_left (show (φ (x (T₁ + s)) - φ xStar) - C₄ ≤
              R ^ 2 - C₄ by linarith) h1m_nn], ?_⟩
          calc (φ (x (T₁ + (s + 1))) - φ xStar) - C₄
              ≤ (1 - β₂) * ((φ (x (T₁ + s)) - φ xStar) - C₄) := hstep
            _ ≤ (1 - β₂) * ((1 - β₂) ^ s * ((φ (x T₁) - φ xStar) - C₄)) :=
                mul_le_mul_of_nonneg_left htel_s h1m_nn
            _ = (1 - β₂) ^ (s + 1) * ((φ (x T₁) - φ xStar) - C₄) := by rw [pow_succ']; ring
    have htel2 := (hPhase2_inv T₂ le_rfl).2
    have hβ₂_inv : β₂⁻¹ = 8 * C₁ / μ := by simp only [β₂]; field_simp [hC₁_pos.ne', hμ.ne']
    linarith [exp_contraction_le (a₀ := φ (x T₁) - φ xStar) (C := C₄)
      (M := max (R ^ 2 - C₄) ε) (target := ε) hβ₂_pos hβ₂1 hε
      ((by linarith : φ (x T₁) - φ xStar - C₄ ≤ R ^ 2 - C₄).trans (le_max_left _ _))
      (le_max_right _ _) (by rwa [hβ₂_inv])]
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd; subst hd0
    have heq : zoGradIter f S α (fun s ↦ if s < T₁ then η₁ else η₂) x₀ (T₁ + T₂) = xStar := by
      ext i; exact Fin.elim0 i
    rw [heq, sub_self]
    linarith [localPerturbation_nonneg (ℓ := ℓ) hμ hC₁_pos hC₂_pos.le hC₃_nn hLhat_pos.le hα hσ]

/-! ### 7. Measurability and Product-Measure Slice Helpers -/

private lemma measurable_l2OpNorm_sq {n : ℕ} :
    Measurable (fun M : Matrix (Fin n) (Fin n) ℝ ↦ ‖M‖) := by
  let L : (Fin n → Fin n → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    { toFun := fun M ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of M)
      map_add' := fun M N ↦ by
        ext x i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, add_mul,
          Finset.sum_add_distrib]
      map_smul' := fun c M ↦ by
        ext x i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_assoc,
          Finset.mul_sum] }
  let e : (Fin n → Fin n → ℝ) ≃ᵐ Matrix (Fin n) (Fin n) ℝ :=
    Matrix.ofMeasurableEquiv (Fin n) (Fin n) ℝ
  rw [show (fun M : Matrix (Fin n) (Fin n) ℝ ↦ ‖M‖) = (fun M ↦ ‖L M‖) ∘ e.symm by
    funext M; simp only [Function.comp_apply, Matrix.l2_opNorm_def]; congr 1]
  exact (continuous_norm.comp L.continuous_of_finiteDimensional).measurable.comp e.symm.measurable

private lemma measurable_matrix_mul' {Ω : Type*} [MeasurableSpace Ω] {m n p : ℕ}
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} {B : Ω → Matrix (Fin n) (Fin p) ℝ}
    (hA : Measurable A) (hB : Measurable B) : Measurable (fun ω ↦ A ω * B ω) :=
  Measurable.of_eval_matrix _ fun _ _ ↦ by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun _ _ ↦ (hA.eval_matrix).mul (hB.eval_matrix)

private lemma measurable_matrix_transpose' {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A) : Measurable (fun ω ↦ (A ω)ᵀ) :=
  Measurable.of_eval_matrix _ fun _ _ ↦ hA.eval_matrix

private lemma measurable_l2OpNorm_rect {m n : ℕ} :
    Measurable (fun M : Matrix (Fin m) (Fin n) ℝ ↦ ‖M‖) := by
  rw [show (fun M : Matrix (Fin m) (Fin n) ℝ ↦ ‖M‖) = fun M ↦ √‖Mᵀ * M‖ by
    funext M
    have h : ‖Mᵀ * M‖ = ‖M‖ ^ 2 := by
      rw [sq]; simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.l2_opNorm_conjTranspose_mul_self M
    rw [h, Real.sqrt_sq (norm_nonneg M)]]
  exact Real.continuous_sqrt.measurable.comp <| measurable_l2OpNorm_sq.comp
    (measurable_matrix_mul' (measurable_matrix_transpose' measurable_id) measurable_id)

private lemma measurable_matrix_trace {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {A : Ω → Matrix (Fin d) (Fin d) ℝ} (hA : Measurable A) : Measurable (fun ω ↦ (A ω).trace) :=
  Finset.measurable_sum Finset.univ fun _ _ ↦ hA.eval_matrix

private lemma measurable_frobNormSq' {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A) :
    Measurable (fun ω ↦ frobNormSq (A ω)) := by
  simp_rw [frobNormSq_def]
  exact Finset.measurable_sum Finset.univ fun _ _ ↦
    Finset.measurable_sum Finset.univ fun _ _ ↦ (hA.eval_matrix).pow_const 2

private lemma measurable_colVec' {Ω : Type*} [MeasurableSpace Ω] {d ℓ : ℕ}
    {S : Ω → Matrix (Fin d) (Fin ℓ) ℝ} (hS : Measurable S) (i : Fin ℓ) :
    Measurable (fun ω ↦ colVec (S ω) i) := by
  have hpi : Measurable (fun ω (j : Fin d) ↦ S ω j i) :=
    measurable_pi_iff.mpr fun _ ↦ hS.eval_matrix
  have hcomp : Measurable (fun ω ↦ WithLp.toLp 2 (fun j : Fin d ↦ S ω j i)) :=
    (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp hpi
  simpa [colVec_def] using hcomp

private lemma measurable_toEuclideanLin_apply {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} {v : Ω → EuclideanSpace ℝ (Fin n)}
    (hA : Measurable A) (hv : Measurable v) : Measurable (fun ω ↦ (A ω).toEuclideanLin (v ω)) := by
  have hpi : Measurable (fun ω (i : Fin m) ↦ ((A ω).toEuclideanLin (v ω)).ofLp i) :=
    measurable_pi_iff.mpr fun _ ↦ by
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum Finset.univ fun j _ ↦
        (hA.eval_matrix).mul
          ((measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 (Fin n → ℝ)).comp hv))
  exact (WithLp.measurable_toLp 2 (Fin m → ℝ)).comp hpi

private lemma continuous_gradient_of_contDiff {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hC2 : ContDiff ℝ 2 φ) : Continuous (gradient φ) := by
  have hcont_fd : Continuous (fderiv ℝ φ) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hC2).2.2.continuous
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp hcont_fd

private lemma measurable_hessianMatrix_of_contDiff {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hC2 : ContDiff ℝ 2 φ) : Measurable (Optimization.hessianMatrix φ) := by
  have hcont_fd2 : Continuous (fderiv ℝ (fderiv ℝ φ)) :=
    ((contDiff_succ_iff_fderiv (n := 0)).mp
      ((contDiff_succ_iff_fderiv (n := 1)).mp hC2).2.2).2.2.continuous
  refine Measurable.of_eval_matrix _ fun j k ↦ ?_
  rw [show (fun x ↦ Optimization.hessianMatrix φ x j k) = fun x ↦
    fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single k (1 : ℝ)) from
    funext fun x ↦ Optimization.hessianMatrix_apply φ x j k]
  exact ((hcont_fd2.clm_apply continuous_const).clm_apply continuous_const).measurable

private lemma measurable_zoGradIter_pi' {Ω : Type*} [MeasurableSpace Ω] {d ℓ T : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    {S : Fin T → Ω → Matrix (Fin d) (Fin ℓ) ℝ} (hSm : ∀ i, Measurable (S i))
    (α : ℝ) (ηSeq : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ t : ℕ, Measurable (fun ω : Fin T → Ω ↦
      zoGradIter f (fun s ↦ if h : s < T then S ⟨s, h⟩ (ω ⟨s, h⟩) else 0) α ηSeq x₀ t)
  | 0 => by simp only [zoGradIter_zero]; exact measurable_const
  | t + 1 => by
      have hxt := measurable_zoGradIter_pi' hf hSm α ηSeq x₀ t
      simp only [zoGradIter_succ]
      have hSt : Measurable (fun ω : Fin T → Ω ↦
          if h : t < T then S ⟨t, h⟩ (ω ⟨t, h⟩) else (0 : Matrix (Fin d) (Fin ℓ) ℝ)) := by
        split_ifs with h
        · exact (hSm ⟨t, h⟩).comp (measurable_pi_apply (⟨t, h⟩ : Fin T))
        · exact measurable_const
      refine hxt.sub ((?_: Measurable _).const_smul (ηSeq t))
      simp_rw [zoGradEst_def]
      refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
      have hcol := measurable_colVec' hSt i
      exact (((hf.comp (hxt.add (hcol.const_smul α))).sub
        (hf.comp (hxt.sub (hcol.const_smul α)))).div_const (2 * α)).smul hcol

private lemma zoGradIter_congr_lt' {d ℓ : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {S₁ S₂ : ℕ → Matrix (Fin d) (Fin ℓ) ℝ} (α : ℝ) (ηSeq : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ t : ℕ, (∀ s < t, S₁ s = S₂ s) →
      zoGradIter f S₁ α ηSeq x₀ t = zoGradIter f S₂ α ηSeq x₀ t
  | 0, _ => by simp only [zoGradIter_zero]
  | t + 1, h => by
      simp only [zoGradIter_succ, zoGradIter_congr_lt' f α ηSeq x₀ t
        fun s hs ↦ h s (Nat.lt_succ_of_lt hs), h t (Nat.lt_succ_self t)]

/-- Fubini/Tonelli slice lower bound on a finite product probability space `Measure.pi μm`. -/
private lemma pi_measureReal_ge_of_slice {Ω : Type*} [MeasurableSpace Ω] :
    ∀ {T : ℕ} (μm : Fin T → Measure Ω) [∀ t, IsProbabilityMeasure (μm t)]
      (t : Fin T) {E : Set (Fin T → Ω)} {p : ℝ},
      MeasurableSet E →
      (∀ ω₀ : Fin T → Ω, p ≤ (μm t).real {u : Ω | Function.update ω₀ t u ∈ E}) →
      p ≤ (Measure.pi μm).real E
  | 0, _, _, t, _, _, _, _ => Fin.elim0 t
  | n + 1, μm, _, t, E, p, hE, hslice => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Ω) t
      have hmp := measurePreserving_piFinSuccAbove μm t
      obtain ⟨u₀⟩ : Nonempty Ω := Measure.nonempty_of_neZero (μm t)
      let P_rest : Measure (Fin n → Ω) := Measure.pi (fun j : Fin n ↦ μm (t.succAbove j))
      have hmeas_eq : (Measure.pi μm) E =
          ∫⁻ y : Fin n → Ω, μm t ((fun u : Ω ↦ (u, y)) ⁻¹' (e.symm ⁻¹' E)) ∂P_rest := by
        have h1 : (Measure.pi μm) E = ((μm t).prod P_rest) (e.symm ⁻¹' E) := by
          simpa [P_rest, e] using (hmp.symm.measure_preimage hE.nullMeasurableSet).symm
        rw [h1, Measure.prod_apply_symm (e.symm.measurable hE)]
      have hslice_enn (y : Fin n → Ω) :
          ENNReal.ofReal p ≤ μm t ((fun u : Ω ↦ (u, y)) ⁻¹' (e.symm ⁻¹' E)) := by
        have hset : ((fun u : Ω ↦ (u, y)) ⁻¹' (e.symm ⁻¹' E)) =
            {u : Ω | Function.update (e.symm (u₀, y)) t u ∈ E} := by
          ext u
          have heq : e.symm (u, y) = Function.update (e.symm (u₀, y)) t u := by
            funext i
            by_cases hi : i = t
            · subst hi; simp [e]
            · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hi
              rw [Function.update_of_ne hi, ← hj]; simp [e]
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, heq]
        rw [hset]
        calc ENNReal.ofReal p
            ≤ ENNReal.ofReal ((μm t).real {u : Ω | Function.update (e.symm (u₀, y)) t u ∈ E}) :=
              ENNReal.ofReal_le_ofReal (hslice (e.symm (u₀, y)))
          _ = μm t {u : Ω | Function.update (e.symm (u₀, y)) t u ∈ E} := by
              rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      have hint_ge : ENNReal.ofReal p ≤ (Measure.pi μm) E := by
        rw [hmeas_eq]
        calc ENNReal.ofReal p = ∫⁻ _y : Fin n → Ω, ENNReal.ofReal p ∂P_rest := by
                rw [lintegral_const, measure_univ, mul_one]
          _ ≤ ∫⁻ y : Fin n → Ω, μm t ((fun u : Ω ↦ (u, y)) ⁻¹' (e.symm ⁻¹' E)) ∂P_rest :=
                lintegral_mono hslice_enn
      by_cases hnn : 0 ≤ p
      · rw [Measure.real, ← ENNReal.toReal_ofReal hnn]
        exact ENNReal.toReal_mono (measure_ne_top _ _) hint_ge
      · linarith [measureReal_nonneg (μ := Measure.pi μm) (s := E)]

/-- **Corollary `cor:main2` (high-probability `T = T₁ + T₂`-step bound)**:
for `T = T₁ + T₂ > 0` independent `(1/4, k, δ / (3 * T))`-oblivious sketching matrices on the
product probability space `Measure.pi μm`, Algorithm 1 with the two-phase step-size schedule
achieves `φ(x_{T₁ + T₂}) - φ(xStar) ≤ ε + C₄` with probability at least `1 - δ`. -/
theorem cor_main2_high_prob {Ω : Type*} [MeasurableSpace Ω] {d ℓ T₁ T₂ : ℕ}
    (μm : Fin (T₁ + T₂) → Measure Ω) [∀ t, IsProbabilityMeasure (μm t)]
    {S : Fin (T₁ + T₂) → Ω → Matrix (Fin d) (Fin ℓ) ℝ}
    {f φ : EuclideanSpace ℝ (Fin d) → ℝ} {μ L Lhat σ k δ α C₁ C₂ C₃ η₁ η₂ ε : ℝ}
    {x₀ xStar : EuclideanSpace ℝ (Fin d)}
    (hT : 0 < T₁ + T₂) (hf : Measurable f) (hSm : ∀ t, Measurable (S t))
    (hS : ∀ t, IsObliviousSketch (μm t) (S t) (1 / 4) k (δ / (3 * ((T₁ + T₂ : ℕ) : ℝ))))
    (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ φ)
    (hsmooth : Optimization.HasQuadSmooth L φ (gradient φ))
    (hLhat_pos : 0 < Lhat) (hLhat : HasHessianLipschitz φ Lhat)
    (hnoise : IsBoundedNoise f φ σ) (hmin : IsMinOn φ Set.univ xStar)
    (hα : 0 < α) (hε : 0 < ε) (hC₁_pos : 0 < C₁)
    (hC₁ : ∀ x, 5 * ‖Optimization.hessianMatrix φ x‖ +
      (Optimization.hessianMatrix φ x).trace / k ≤ C₁)
    (hC₂ : C₂ = √(5 / 4 + (d : ℝ) / (4 * k)))
    (hC₃ : C₃ = 5 * (ℓ : ℝ) / 4 + (d : ℝ) * (ℓ : ℝ) / (4 * k))
    (hη₁ : η₁ = ((5 + (d : ℝ) / k) * L)⁻¹) (hη₂ : η₂ = (2 * C₁)⁻¹)
    (hP₁ : (6 / μ) * (Lhat ^ 2 * α ^ 4 / 36 * C₃ ^ 3 + (ℓ : ℝ) * σ ^ 2 / α ^ 2) <
      localRegionRadius C₁ L Lhat C₂ ^ 2)
    (hC₄ : localPerturbation μ C₁ C₂ C₃ Lhat α σ ℓ ≤ localRegionRadius C₁ L Lhat C₂ ^ 2)
    (hT₁ : (4 * L / μ) * (5 + (d : ℝ) / k) *
        Real.log (max (φ x₀ - φ xStar -
            (6 / μ) * (Lhat ^ 2 * α ^ 4 / 36 * C₃ ^ 3 + (ℓ : ℝ) * σ ^ 2 / α ^ 2))
          (localRegionRadius C₁ L Lhat C₂ ^ 2 -
            (6 / μ) * (Lhat ^ 2 * α ^ 4 / 36 * C₃ ^ 3 + (ℓ : ℝ) * σ ^ 2 / α ^ 2)) /
          (localRegionRadius C₁ L Lhat C₂ ^ 2 -
            (6 / μ) * (Lhat ^ 2 * α ^ 4 / 36 * C₃ ^ 3 + (ℓ : ℝ) * σ ^ 2 / α ^ 2))) ≤ (T₁ : ℝ))
    (hT₂ : (8 * C₁ / μ) *
        Real.log (max (localRegionRadius C₁ L Lhat C₂ ^ 2 -
            localPerturbation μ C₁ C₂ C₃ Lhat α σ ℓ) ε / ε) ≤ (T₂ : ℝ)) :
    1 - δ ≤
      (Measure.pi μm).real {ω : Fin (T₁ + T₂) → Ω |
        φ (zoGradIter f (fun s ↦ if h : s < T₁ + T₂ then S ⟨s, h⟩ (ω ⟨s, h⟩) else 0)
            α (fun s ↦ if s < T₁ then η₁ else η₂) x₀ (T₁ + T₂)) - φ xStar ≤
          ε + localPerturbation μ C₁ C₂ C₃ Lhat α σ ℓ} := by
  have hT_pos : (0 : ℝ) < ((T₁ + T₂ : ℕ) : ℝ) := Nat.cast_pos.mpr hT
  have hk : 0 < k := lt_of_lt_of_le zero_lt_one (isObliviousSketch_iff.mp (hS ⟨0, hT⟩)).2.2.1
  have hC₃_nn : 0 ≤ C₃ := by rw [hC₃]; positivity
  have hC2_smooth : ContDiff ℝ 2 φ := (hasHessianLipschitz_iff.mp hLhat).2.1
  let ηSeq : ℕ → ℝ := fun s ↦ if s < T₁ then η₁ else η₂
  let Sseq : (Fin (T₁ + T₂) → Ω) → ℕ → Matrix (Fin d) (Fin ℓ) ℝ :=
    fun ω s ↦ if h : s < T₁ + T₂ then S ⟨s, h⟩ (ω ⟨s, h⟩) else 0
  let xIter : ℕ → (Fin (T₁ + T₂) → Ω) → EuclideanSpace ℝ (Fin d) :=
    fun t ω ↦ zoGradIter f (Sseq ω) α ηSeq x₀ t
  let goodStep : Fin (T₁ + T₂) → Set (Fin (T₁ + T₂) → Ω) := fun t ↦
    if t.val < T₁ then
      {ω | ‖S t (ω t) * (S t (ω t))ᵀ‖ ≤ 5 / 4 + (d : ℝ) / (4 * k) ∧
        frobNormSq (S t (ω t)) ≤ C₃ ∧
        (1 / 2 : ℝ) * ‖gradient φ (xIter t.val ω)‖ ^ 2 ≤
          ‖(S t (ω t))ᵀ.toEuclideanLin (gradient φ (xIter t.val ω))‖ ^ 2}
    else
      {ω | ‖(S t (ω t))ᵀ * Optimization.hessianMatrix φ (xIter t.val ω) * S t (ω t)‖ ≤
          5 * ‖Optimization.hessianMatrix φ (xIter t.val ω)‖ / 4 +
            (Optimization.hessianMatrix φ (xIter t.val ω)).trace / (4 * k) ∧
        ‖S t (ω t)‖ ≤ C₂ ∧ frobNormSq (S t (ω t)) ≤ C₃ ∧
        (1 / 2 : ℝ) * ‖gradient φ (xIter t.val ω)‖ ^ 2 ≤
          ‖(S t (ω t))ᵀ.toEuclideanLin (gradient φ (xIter t.val ω))‖ ^ 2 ∧
        ‖(S t (ω t))ᵀ.toEuclideanLin (gradient φ (xIter t.val ω))‖ ^ 2 ≤
          (3 / 2 : ℝ) * ‖gradient φ (xIter t.val ω)‖ ^ 2}
  have hgrad_meas : Measurable (gradient φ) :=
    (continuous_gradient_of_contDiff hC2_smooth).measurable
  have hhess_meas : Measurable (Optimization.hessianMatrix φ) :=
    measurable_hessianMatrix_of_contDiff hC2_smooth
  have hgood_meas (t : Fin (T₁ + T₂)) : MeasurableSet (goodStep t) := by
    have hSt : Measurable (fun ω : Fin (T₁ + T₂) → Ω ↦ S t (ω t)) :=
      (hSm t).comp (measurable_pi_apply t)
    have hStT := measurable_matrix_transpose' hSt
    have hxt := measurable_zoGradIter_pi' hf hSm α ηSeq x₀ t.val
    have hgt := hgrad_meas.comp hxt
    have hgnorm2 := (continuous_norm.measurable.comp hgt).pow_const 2
    have hSgnorm2 :=
      (continuous_norm.measurable.comp (measurable_toEuclideanLin_apply hStT hgt)).pow_const 2
    have hfrob_m : MeasurableSet {ω : Fin (T₁ + T₂) → Ω | frobNormSq (S t (ω t)) ≤ C₃} :=
      measurableSet_le (measurable_frobNormSq' hSt) measurable_const
    have hg1_m : MeasurableSet
        {ω : Fin (T₁ + T₂) → Ω | (1 / 2 : ℝ) * ‖gradient φ (xIter t.val ω)‖ ^ 2 ≤
          ‖(S t (ω t))ᵀ.toEuclideanLin (gradient φ (xIter t.val ω))‖ ^ 2} :=
      measurableSet_le (measurable_const.mul hgnorm2) hSgnorm2
    dsimp only [goodStep]; split_ifs
    · exact (measurableSet_le (measurable_l2OpNorm_rect.comp (measurable_matrix_mul' hSt hStT))
        measurable_const).inter (hfrob_m.inter hg1_m)
    · have hHt := hhess_meas.comp hxt
      exact (measurableSet_le
          (measurable_l2OpNorm_rect.comp
            (measurable_matrix_mul' (measurable_matrix_mul' hStT hHt) hSt))
          (((measurable_const.mul (measurable_l2OpNorm_rect.comp hHt)).div_const 4).add
            ((measurable_matrix_trace hHt).div_const (4 * k)))).inter
        ((measurableSet_le (measurable_l2OpNorm_rect.comp hSt) measurable_const).inter
          (hfrob_m.inter (hg1_m.inter (measurableSet_le hSgnorm2 (measurable_const.mul hgnorm2)))))
  have hgood_prob (t : Fin (T₁ + T₂)) :
      1 - δ / ((T₁ + T₂ : ℕ) : ℝ) ≤ (Measure.pi μm).real (goodStep t) := by
    refine pi_measureReal_ge_of_slice μm t (hgood_meas t) fun ω₀ ↦ ?_
    set x_fix : EuclideanSpace ℝ (Fin d) := xIter t.val ω₀
    have hx_indep (u : Ω) : xIter t.val (Function.update ω₀ t u) = x_fix := by
      refine zoGradIter_congr_lt' f α ηSeq x₀ t.val fun s hs ↦ ?_
      have hsT : s < T₁ + T₂ := lt_trans hs t.isLt
      have hne : (⟨s, hsT⟩ : Fin (T₁ + T₂)) ≠ t := fun heq ↦ by
        have hval : s = t.val := congr_arg Fin.val heq; omega
      simp only [Sseq, hsT, ↓reduceDIte, Function.update_of_ne hne]
    dsimp only [goodStep]; split_ifs
    · have hprob := part1_events_high_prob (hSm t) (hS t) (gradient φ x_fix)
      have hδ_pos : 0 < δ := by
        have h := (isObliviousSketch_iff.mp (hS t)).2.2.2.1
        by_contra hle; push Not at hle
        linarith [div_nonpos_of_nonpos_of_nonneg hle
          (by positivity : (0 : ℝ) ≤ 3 * ((T₁ + T₂ : ℕ) : ℝ))]
      have h23 : 1 - δ / ((T₁ + T₂ : ℕ) : ℝ) ≤ 1 - 2 * (δ / (3 * ((T₁ + T₂ : ℕ) : ℝ))) := by
        have hmul : 2 * (δ / (3 * ((T₁ + T₂ : ℕ) : ℝ))) =
            (2 / 3) * (δ / ((T₁ + T₂ : ℕ) : ℝ)) := by ring
        linarith [show (0 : ℝ) ≤ δ / ((T₁ + T₂ : ℕ) : ℝ) by positivity]
      refine h23.trans (hprob.trans (measureReal_mono fun u hu ↦ ?_))
      simpa only [Set.mem_ofPred_eq, Function.update_self, hx_indep u, hC₃] using hu
    · have hH_psd : (Optimization.hessianMatrix φ x_fix).PosSemidef :=
        (hessianMatrix_bounds_of_strongConvex_smooth hμ hconv hsmooth hC2_smooth x_fix).1.posSemidef
      have hprob := part2_events_high_prob (hSm t) (hS t) hH_psd (gradient φ x_fix)
      rw [show 3 * (δ / (3 * ((T₁ + T₂ : ℕ) : ℝ))) = δ / ((T₁ + T₂ : ℕ) : ℝ) by
        field_simp [hT_pos.ne']] at hprob
      refine hprob.trans (measureReal_mono fun u hu ↦ ?_)
      simpa only [Set.mem_ofPred_eq, Function.update_self, hx_indep u, hC₂, hC₃] using hu
  have hall := measureReal_iInter_ge (P := Measure.pi μm) hgood_meas hgood_prob
  rw [show ∑ _t : Fin (T₁ + T₂), δ / ((T₁ + T₂ : ℕ) : ℝ) = δ by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hT_pos.ne']] at hall
  refine hall.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_iInter] at hω
  refine cor_main2_two_phase_deterministic hμ hconv hsmooth hLhat_pos hLhat hnoise hmin hk hα
    hε hC₁_pos hC₁ hC₂ hC₃_nn hη₁ hη₂ (Sseq ω) T₁ T₂ hP₁ hC₄ hT₁ hT₂ ?_ ?_
  · intro t ht
    have htT : t < T₁ + T₂ := Nat.lt_of_lt_of_le ht (Nat.le_add_right T₁ T₂)
    have hωt := hω ⟨t, htT⟩
    simp only [goodStep, ht, ↓reduceIte, Set.mem_ofPred_eq] at hωt
    simpa only [Sseq, htT, ↓reduceDIte, xIter, ηSeq] using hωt
  · intro s hs
    have hsT : T₁ + s < T₁ + T₂ := Nat.add_lt_add_left hs T₁
    have hnot : ¬ (T₁ + s < T₁) := by omega
    have hωs := hω ⟨T₁ + s, hsT⟩
    simp only [goodStep, hnot, ↓reduceIte, Set.mem_ofPred_eq] at hωs
    simpa only [Sseq, hsT, ↓reduceDIte, xIter, ηSeq] using hωs

/-- **Corollary `cor:main2` (iteration and query complexity bounds, Eqs. `eq:T3` and `eq:Q3`)**:
when `(ℓ : ℝ) ≤ c * (k + Real.log ((T : ℝ) / δ))` and `Real.log ((T : ℝ) / δ) < k` with
`c > 0`, `ℓ > 0`, `k > 0`, and `C₁ ≤ 5 * H_op + H_tr / k`, the two-phase iteration threshold
`T₀ = (4 * L / μ) * (5 + d / k) * M₁ + (8 * C₁ / μ) * M₂` and query count `Q₀ = T₀ * ℓ` satisfy
`T₀ ≤ (20 * L / μ + 8 * c * d * L / (μ * ℓ)) * M₁ + (8 * C₁ / μ) * M₂` and
`Q₀ ≤ (20 * ℓ * L / μ + 8 * c * d * L / μ) * M₁ + (40 * ℓ * H_op / μ + 16 * c * H_tr / μ) * M₂`. -/
theorem cor_main2_complexity_bounds {d ℓ T : ℕ}
    {μ L k c δ C₁ H_op H_tr M₁ M₂ : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hk : 0 < k) (hc : 0 < c) (hℓ : 0 < ℓ)
    (hH_tr : 0 ≤ H_tr) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hC₁_le : C₁ ≤ 5 * H_op + H_tr / k)
    (hℓ_bound : (ℓ : ℝ) ≤ c * (k + Real.log ((T : ℝ) / δ)))
    (hk_gt : Real.log ((T : ℝ) / δ) < k) :
    let T₀ := (4 * L / μ) * (5 + (d : ℝ) / k) * M₁ + (8 * C₁ / μ) * M₂
    T₀ ≤ (20 * L / μ + 8 * c * (d : ℝ) * L / (μ * (ℓ : ℝ))) * M₁ + (8 * C₁ / μ) * M₂ ∧
      T₀ * (ℓ : ℝ) ≤
        (20 * (ℓ : ℝ) * L / μ + 8 * c * (d : ℝ) * L / μ) * M₁ +
          (40 * (ℓ : ℝ) * H_op / μ + 16 * c * H_tr / μ) * M₂ := by
  intro T₀
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hinv_k : k⁻¹ ≤ 2 * c / (ℓ : ℝ) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hk hℓ_pos]; nlinarith
  have hd_div : (d : ℝ) / k ≤ 2 * c * (d : ℝ) / (ℓ : ℝ) := by
    calc (d : ℝ) / k = (d : ℝ) * k⁻¹ := by ring
      _ ≤ (d : ℝ) * (2 * c / (ℓ : ℝ)) := mul_le_mul_of_nonneg_left hinv_k (Nat.cast_nonneg d)
      _ = 2 * c * (d : ℝ) / (ℓ : ℝ) := by ring
  have hT1_coeff :
      (4 * L / μ) * (5 + (d : ℝ) / k) ≤ 20 * L / μ + 8 * c * (d : ℝ) * L / (μ * (ℓ : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left
      (by linarith : 5 + (d : ℝ) / k ≤ 5 + 2 * c * (d : ℝ) / (ℓ : ℝ))
      (show (0 : ℝ) ≤ 4 * L / μ by positivity)
    have h2 : (4 * L / μ) * (5 + 2 * c * (d : ℝ) / (ℓ : ℝ)) =
        20 * L / μ + 8 * c * (d : ℝ) * L / (μ * (ℓ : ℝ)) := by
      field_simp [hμ.ne', hℓ_pos.ne']; ring
    linarith
  have hT₀_le :
      T₀ ≤ (20 * L / μ + 8 * c * (d : ℝ) * L / (μ * (ℓ : ℝ))) * M₁ + (8 * C₁ / μ) * M₂ := by
    dsimp only [T₀]; linarith [mul_le_mul_of_nonneg_right hT1_coeff hM₁]
  refine ⟨hT₀_le, ?_⟩
  have hC₁_bound : C₁ ≤ 5 * H_op + 2 * c * H_tr / (ℓ : ℝ) := by
    have htr_div : H_tr / k ≤ 2 * c * H_tr / (ℓ : ℝ) := by
      calc H_tr / k = H_tr * k⁻¹ := by ring
        _ ≤ H_tr * (2 * c / (ℓ : ℝ)) := mul_le_mul_of_nonneg_left hinv_k hH_tr
        _ = 2 * c * H_tr / (ℓ : ℝ) := by ring
    linarith
  have hQ1 : ((20 * L / μ + 8 * c * (d : ℝ) * L / (μ * (ℓ : ℝ))) * M₁) * (ℓ : ℝ) =
      (20 * (ℓ : ℝ) * L / μ + 8 * c * (d : ℝ) * L / μ) * M₁ := by
    field_simp [hμ.ne', hℓ_pos.ne']
  have hQ2 : ((8 * C₁ / μ) * M₂) * (ℓ : ℝ) ≤
      (40 * (ℓ : ℝ) * H_op / μ + 16 * c * H_tr / μ) * M₂ := by
    have h1 := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith : 8 * C₁ ≤ 8 * (5 * H_op + 2 * c * H_tr / (ℓ : ℝ)))
        hμ.le) hℓ_pos.le
    have h2 : (8 * (5 * H_op + 2 * c * H_tr / (ℓ : ℝ)) / μ) * (ℓ : ℝ) =
        40 * (ℓ : ℝ) * H_op / μ + 16 * c * H_tr / μ := by
      field_simp [hμ.ne', hℓ_pos.ne']; ring
    linarith [mul_le_mul_of_nonneg_right (by linarith : (8 * C₁ / μ) * (ℓ : ℝ) ≤
      40 * (ℓ : ℝ) * H_op / μ + 16 * c * H_tr / μ) hM₂]
  linarith [mul_le_mul_of_nonneg_right hT₀_le hℓ_pos.le]

end

end Papers.arxiv_2510_10945
