module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amlan Sinha, Ryne Beeson, "Bi-Level Optimal
   Control Framework For Missed-Thrust-Design With First-Order Bounds On Maximum
   Missed-Thrust-Duration", arXiv:2512.18984, https://arxiv.org/abs/2512.18984v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18984.ContinuousLQRKKT

import PaperLib.Optimization.Control.MaximumPrinciple.Necessity
import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous-Time Lower-Level LQR KKT Necessity

Formalizes first-order KKT necessity for the continuous-time lower-level linear quadratic
regulator (LQR) with missed-thrust outage constraints from `arXiv:2512.18984v1` (Section 3.2):

## Main declarations

* `isPiecewiseContinuousOn_congr_off_finset`, `isPiecewiseContinuousOn_add`,
  `isPiecewiseContinuousOn_sub`, `isPiecewiseContinuousOn_ite_le`,
  `isPiecewiseContinuousOn_ite_lt`, `aestronglyMeasurable_of_isPiecewiseContinuousOn`,
  `intervalIntegrable_dotProduct_mulVec_of_l2`: piecewise-continuous algebra, measurability, and
  quadratic `L²` integrability lemmas on compact horizons.
* `llLQR_kkt_on_Icc`: constructs the smooth backward costate `μ` on an arbitrary compact horizon
  `[a, b]` (`a < b`) via `ODE.existsUnique_backwardAdjointSol`, proves variational orthogonality
  against `L²` outage-vanishing perturbations via `Dynamics.adjoint_variational_identity_hilbert`,
  and deduces almost-everywhere and continuity-point KKT stationarity.
* `llLQR_kkt_of_optimal` and `llLQR_kkt_of_optimal_singleOutage`: KKT necessity and affine
  feedback characterization on `[0, 1]` for general outage sets and single outage intervals
  `Ico τ₁ τ₂`.

## Source correspondence

* `sections/methodology.tex`: Eq. `eq:mte LL cost`–`eq:mte feedback_law` (lines 167–238) in
  `arXiv:2512.18984v1`.

## Formalization Notes

* None in this module (the stationary feedback law retains `uRef` per
  `README.md#formalization-notes`).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology intervalIntegral

namespace Papers.arxiv_2512_18984

section ContinuousLLLQRNecessity

private lemma quadForm_nonneg {k : Type*} [Fintype k] {S : Matrix k k ℝ}
    (hS : S.PosSemidef) (v : k → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma inner_euclideanSpace_eq_dotProduct {k : Type*} [Fintype k]
    (x y : EuclideanSpace ℝ k) : inner ℝ x y = x.ofLp ⬝ᵥ y.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]

private lemma dotProduct_mulVec_transpose {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix n m ℝ) (u : n → ℝ) (v : m → ℝ) :
    u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (Mᵀ *ᵥ u) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma quad_sub_quad_symm {k : Type*} [Fintype k] {S : Matrix k k ℝ} (hS : S.IsSymm)
    (y x : k → ℝ) :
    y ⬝ᵥ (S *ᵥ y) - x ⬝ᵥ (S *ᵥ x) - 2 * (x ⬝ᵥ (S *ᵥ (y - x))) = (y - x) ⬝ᵥ (S *ᵥ (y - x)) := by
  simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]
  rw [hS.dotProduct_mulVec_comm (x := x) (y := y)]; ring

private lemma quad_add_smul {k : Type*} [Fintype k] {S : Matrix k k ℝ} (hS : S.IsSymm)
    (v w : k → ℝ) (ε : ℝ) : (v + ε • w) ⬝ᵥ (S *ᵥ (v + ε • w)) =
      v ⬝ᵥ (S *ᵥ v) + 2 * ε * ((S *ᵥ v) ⬝ᵥ w) + ε ^ 2 * (w ⬝ᵥ (S *ᵥ w)) := by
  have h := quad_sub_quad_symm hS (v + ε • w) v; rw [add_sub_cancel_left] at h
  have h1 : v ⬝ᵥ (S *ᵥ (ε • w)) = ε * ((S *ᵥ v) ⬝ᵥ w) := by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hS.dotProduct_mulVec_comm,
      dotProduct_comm]
  have h2 : (ε • w) ⬝ᵥ (S *ᵥ (ε • w)) = ε ^ 2 * (w ⬝ᵥ (S *ᵥ w)) := by
    simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
  linarith

private lemma eq_feedback_expr_of_stat {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    {R : Matrix m m ℝ} (hR : R.PosDef) {B : Matrix n m ℝ} {uRef u : m → ℝ} {μ : n → ℝ}
    (h : R *ᵥ (u - uRef) + Bᵀ *ᵥ μ = 0) :
    u = uRef - R⁻¹ *ᵥ Bᵀ *ᵥ μ := by
  have hmul := congrArg (R⁻¹ *ᵥ ·) (eq_neg_of_add_eq_zero_left h)
  have hRu : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul R hRu, Matrix.one_mulVec,
    Matrix.mulVec_neg] at hmul
  calc u = uRef + (u - uRef) := (add_sub_cancel _ _).symm
    _ = uRef - R⁻¹ *ᵥ Bᵀ *ᵥ μ := by rw [hmul, sub_eq_add_neg]

private lemma continuous_quadForm {k : Type*} [Fintype k] (Q : Matrix k k ℝ) :
    Continuous (fun x : EuclideanSpace ℝ k ↦ x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)) := by
  have hof := (EuclideanSpace.equiv k ℝ).continuous
  exact continuous_finsetSum Finset.univ
    (f := fun i (x : EuclideanSpace ℝ k) ↦ x.ofLp i * (Q *ᵥ x.ofLp) i) fun i _ ↦
    ((continuous_apply i).comp hof).mul (continuous_finsetSum Finset.univ
      (f := fun j (x : EuclideanSpace ℝ k) ↦ Q i j * x.ofLp j) fun j _ ↦
      continuous_const.mul ((continuous_apply j).comp hof))

private lemma continuousOn_quadForm {n : Type*} [Fintype n] (Q : Matrix n n ℝ)
    {S : Set ℝ} {x : ℝ → EuclideanSpace ℝ n} (hx : ContinuousOn x S) :
    ContinuousOn (fun t ↦ (x t).ofLp ⬝ᵥ (Q *ᵥ (x t).ofLp)) S :=
  (continuous_quadForm Q).comp_continuousOn hx

private noncomputable def matrixMulVecCLM {n m : Type*} [Fintype m]
    (M : Matrix n m ℝ) : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ n :=
  { toLinearMap :=
      { toFun := fun x ↦ WithLp.toLp 2 (M *ᵥ x.ofLp)
        map_add' := fun x y ↦ by ext i; simp [Matrix.mulVec_add]
        map_smul' := fun c x ↦ by ext i; simp [Matrix.mulVec_smul] }
    cont := (EuclideanSpace.equiv n ℝ).symm.continuous.comp (continuous_pi fun i ↦
      continuous_finsetSum Finset.univ (f := fun j (x : EuclideanSpace ℝ m) ↦ M i j * x.ofLp j)
        fun j _ ↦ Continuous.mul continuous_const
          ((continuous_apply j).comp (EuclideanSpace.equiv m ℝ).continuous)) }

private lemma matrixMulVecCLM_apply {n m : Type*} [Fintype m]
    (M : Matrix n m ℝ) (x : EuclideanSpace ℝ m) :
    matrixMulVecCLM M x = WithLp.toLp 2 (M *ᵥ x.ofLp) := rfl

private lemma matrixMulVecCLM_adjoint {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix n m ℝ) : (matrixMulVecCLM M).adjoint = matrixMulVecCLM Mᵀ := by
  classical
  ext x i
  have h := ContinuousLinearMap.adjoint_inner_left (matrixMulVecCLM M)
    (WithLp.toLp 2 (Pi.single i (1 : ℝ))) x
  simp only [matrixMulVecCLM_apply, inner_euclideanSpace_eq_dotProduct] at h
  rw [dotProduct_mulVec_transpose] at h; rw [matrixMulVecCLM_apply]
  simpa [dotProduct, Pi.single_apply] using h

private lemma norm_toLp_two_le_sum {n : Type*} [Fintype n] (w : n → ℝ) :
    ‖WithLp.toLp 2 w‖ ≤ ∑ i : n, |w i| := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  calc ∑ i : n, ‖w i‖ ^ 2 = ∑ i : n, |w i| * |w i| :=
        Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq]
    _ ≤ (∑ i : n, |w i|) ^ 2 := by
        rw [sq, Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_; rw [Finset.mul_sum]
        exact Finset.single_le_sum (f := fun j ↦ |w i| * |w j|)
          (fun j _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)

private lemma matrixMulVecCLM_norm_le {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix n m ℝ) : ‖matrixMulVecCLM M‖ ≤ ∑ i : n, ∑ j : m, |M i j| := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun x ↦ ?_
  calc ‖matrixMulVecCLM M x‖ ≤ ∑ i : n, |(M *ᵥ x.ofLp) i| := norm_toLp_two_le_sum (M *ᵥ x.ofLp)
    _ ≤ ∑ i : n, ∑ j : m, |M i j| * ‖x‖ := Finset.sum_le_sum fun i _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left
            (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j) (abs_nonneg _))
    _ = (∑ i : n, ∑ j : m, |M i j|) * ‖x‖ := by simp only [← Finset.sum_mul]

private lemma continuousOn_matrixMulVecCLM {n m : Type*} [Fintype n] [Fintype m]
    {M : ℝ → Matrix n m ℝ} {s : Set ℝ} (hM : ContinuousOn M s) :
    ContinuousOn (fun t ↦ matrixMulVecCLM (M t)) s ∧
      ∀ t, ‖matrixMulVecCLM (M t)‖ ≤ ∑ i : n, ∑ j : m, |M t i j| := by
  refine ⟨fun t₀ ht₀ ↦ ?_, fun t ↦ matrixMulVecCLM_norm_le (M t)⟩
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsum : Tendsto (fun t ↦ ∑ i : n, ∑ j : m, |M t i j - M t₀ i j|) (𝓝[s] t₀) (𝓝 0) := by
    rw [← show (∑ _i : n, ∑ _j : m, (0 : ℝ)) = 0 from by simp]
    exact tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦ by
      have hij : ContinuousWithinAt (fun t ↦ M t i j) s t₀ :=
        ((continuous_apply j).comp (continuous_apply i :
          Continuous fun A : Matrix n m ℝ ↦ A i)).continuousAt.comp_continuousWithinAt (hM t₀ ht₀)
      simpa only [sub_self, abs_zero] using (hij.sub_const (M t₀ i j)).abs
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hsum
  rw [show matrixMulVecCLM (M t) - matrixMulVecCLM (M t₀) = matrixMulVecCLM (M t - M t₀) by
    ext x i; simp [matrixMulVecCLM_apply, Matrix.sub_mulVec]]
  exact matrixMulVecCLM_norm_le (M t - M t₀)

private lemma continuous_mulVec_const {n m : Type*} [Fintype m] (M : Matrix n m ℝ) :
    Continuous (fun v : m → ℝ ↦ M *ᵥ v) :=
  continuous_pi fun i ↦ continuous_finsetSum Finset.univ (f := fun j (v : m → ℝ) ↦ M i j * v j)
    fun j _ ↦ continuous_const.mul (continuous_apply j)

private lemma continuous_transpose_mulVec_pair {n m : Type*} [Fintype n] :
    Continuous (fun p : Matrix n m ℝ × (n → ℝ) ↦ p.1ᵀ *ᵥ p.2) :=
  continuous_pi fun i ↦ continuous_finsetSum Finset.univ
    (f := fun j (p : Matrix n m ℝ × (n → ℝ)) ↦ p.1 j i * p.2 j) fun j _ ↦
    (((continuous_apply i).comp (continuous_apply j :
      Continuous fun M : Matrix n m ℝ ↦ M j)).comp continuous_fst).mul
      ((continuous_apply j).comp continuous_snd)

private lemma exists_smooth_backwardAdjointSol_on {n : Type*} [Fintype n]
    {a b : ℝ} (hab : a ≤ b) {A : ℝ → Matrix n n ℝ} (hA : ContinuousOn A (Icc a b))
    {g : ℝ → n → ℝ} (hg : ContinuousOn g (Icc a b)) (μ_b : n → ℝ) :
    ∃ μ : ℝ → n → ℝ, ContinuousOn μ (Icc a b) ∧ μ b = μ_b ∧
      ∀ t ∈ Icc a b, HasDerivAt μ (-((A t)ᵀ *ᵥ μ t + g t)) t := by
  let clamp : ℝ → ℝ := fun t ↦ max a (min b t)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ t : ℝ, clamp t ∈ Icc a b :=
    fun t ↦ ⟨le_max_left a _, max_le hab (min_le_left b t)⟩
  have hclamp_eq : ∀ t ∈ Icc a b, clamp t = t :=
    fun t ht ↦ by dsimp [clamp]; rw [min_eq_right ht.2, max_eq_right ht.1]
  let A_cl : ℝ → (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) :=
    fun t ↦ matrixMulVecCLM (A (clamp t))
  let g_cl : ℝ → EuclideanSpace ℝ n := fun t ↦ WithLp.toLp 2 (g (clamp t))
  have hA_cl_cont : Continuous A_cl := continuousOn_univ.mp
    ((continuousOn_matrixMulVecCLM hA).1.comp hclamp_cont.continuousOn fun t _ ↦ hclamp_mem t)
  have hg_cl_cont : Continuous g_cl := continuousOn_univ.mp
    ((EuclideanSpace.equiv n ℝ).symm.continuous.comp_continuousOn
      (hg.comp hclamp_cont.continuousOn fun t _ ↦ hclamp_mem t))
  obtain ⟨p₁, hp₁_ac, hp₁_b, hp₁_sol, -, -⟩ :=
    ODE.existsUnique_backwardAdjointSol (A := A_cl) (g := g_cl) (by linarith : a - 1 ≤ b)
      hA_cl_cont.aestronglyMeasurable hA_cl_cont.norm.continuousOn.integrableOn_Icc
      hg_cl_cont.continuousOn.integrableOn_Icc (WithLp.toLp 2 μ_b)
  have hfwd_lip := ODE.isCaratheodoryLipschitzOn_neg_adjoint (A := A_cl) (g := g_cl)
    (by linarith : b ≤ b + 1) hA_cl_cont.aestronglyMeasurable
    hA_cl_cont.norm.continuousOn.integrableOn_Icc hg_cl_cont.continuousOn.integrableOn_Icc
  let p₂ : ℝ → EuclideanSpace ℝ n := hfwd_lip.forwardSol (WithLp.toLp 2 μ_b)
  classical
  let p : ℝ → EuclideanSpace ℝ n := fun t ↦ if t ≤ b then p₁ t else p₂ t
  have hp_cont : ContinuousOn p (Icc (a - 1) (b + 1)) := by
    rw [← Icc_union_Icc_eq_Icc (by linarith : a - 1 ≤ b) (by linarith : b ≤ b + 1)]
    refine ContinuousOn.union_of_isClosed
      (((uIcc_of_le (by linarith : a - 1 ≤ b)) ▸ hp₁_ac.continuousOn).congr fun t ht ↦
        ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h)
      ((hfwd_lip.continuousOn_forwardSol (WithLp.toLp 2 μ_b)).congr fun t ht ↦ by
        rcases eq_or_lt_of_le ht.1 with rfl | hlt
        · dsimp only [p]; simp [hp₁_b]
        · dsimp only [p]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt.not_ge])
      isClosed_Icc isClosed_Icc
  let F : ℝ → EuclideanSpace ℝ n := fun s ↦ (A_cl s).adjoint (p s) + g_cl s
  have hF_cont : ContinuousOn F (Icc (a - 1) (b + 1)) :=
    ((ContinuousLinearMap.adjoint.continuous.comp hA_cl_cont).continuousOn.clm_apply hp_cont).add
      hg_cl_cont.continuousOn
  have hp_bt : ∀ t ∈ Icc (a - 1) (b + 1), p t = WithLp.toLp 2 μ_b - ∫ s in b..t, F s := by
    intro t ht; rcases le_or_gt t b with htb | hbt
    · dsimp only [p]; rw [ite_eq_left_iff.mpr fun h ↦ absurd htb h, hp₁_sol t ⟨ht.1, htb⟩,
        intervalIntegral.integral_symm b t, ← sub_eq_add_neg]
      congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_; rw [uIcc_of_ge htb] at hs
      simp only [F, p, ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h]
    · dsimp only [p]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbt.not_ge]; dsimp only [p₂]
      rw [hfwd_lip.forwardSol_eq_add_intervalIntegral (WithLp.toLp 2 μ_b) t ⟨hbt.le, ht.2⟩,
        sub_eq_add_neg, ← intervalIntegral.integral_neg]
      congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_; rw [uIcc_of_le hbt.le] at hs
      rcases eq_or_lt_of_le hs.1 with rfl | hlt
      · simp only [F, p, le_rfl, ↓reduceIte, hp₁_b, hfwd_lip.forwardSol_initial]; abel
      · simp only [F, p, ite_eq_right_iff.mpr fun h ↦ absurd h hlt.not_ge]; abel
  let eOut : EuclideanSpace ℝ n →L[ℝ] (n → ℝ) := (EuclideanSpace.equiv n ℝ).toContinuousLinearMap
  refine ⟨fun t ↦ (p t).ofLp, eOut.continuous.comp_continuousOn
    (hp_cont.mono (Icc_subset_Icc (by linarith) (by linarith))),
    by simp [p, hp₁_b], fun t ht ↦ ?_⟩
  have ht_Ioo : t ∈ Ioo (a - 1) (b + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hb_u : b ∈ uIcc (a - 1) (b + 1) :=
    (uIcc_of_le (by linarith : a - 1 ≤ b + 1)).symm ▸ ⟨by linarith, by linarith⟩
  have ht_u : t ∈ uIcc (a - 1) (b + 1) :=
    (uIcc_of_le (by linarith : a - 1 ≤ b + 1)).symm ▸ Ioo_subset_Icc_self ht_Ioo
  have hderiv_p : HasDerivAt p (-F t) t := by
    have hd := (hasDerivAt_const t (WithLp.toLp 2 μ_b)).sub
      (intervalIntegral.integral_hasDerivAt_right
        ((hF_cont.intervalIntegrable_of_Icc (by linarith)).mono_set
          (uIcc_subset_uIcc hb_u ht_u))
        ((hF_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht_Ioo)
        (hF_cont.continuousAt (Icc_mem_nhds ht_Ioo.1 ht_Ioo.2)))
    refine (hd.congr_deriv (by simp)).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds ht_Ioo.1 ht_Ioo.2] with s hs; exact hp_bt s hs
  refine (eOut.hasFDerivAt.comp_hasDerivAt t hderiv_p).congr_deriv ?_; ext i
  simp only [F, A_cl, g_cl, hclamp_eq t ht, matrixMulVecCLM_adjoint, eOut,
    ContinuousLinearEquiv.coe_coe, EuclideanSpace.equiv, PiLp.continuousLinearEquiv_apply,
    PiLp.neg_apply, PiLp.add_apply, matrixMulVecCLM_apply, Pi.neg_apply, Pi.add_apply]

/-- Modifying a piecewise-continuous function on `[a, b]` at finitely many points `F₀` preserves
`IsPiecewiseContinuousOn`. -/
theorem isPiecewiseContinuousOn_congr_off_finset {U : Type*} [TopologicalSpace U]
    {a b : ℝ} {f g : ℝ → U} (F₀ : Finset ℝ) (heq : ∀ t ∈ Icc a b \ (F₀ : Set ℝ), f t = g t)
    (hg : IsPiecewiseContinuousOn g (Icc a b)) : IsPiecewiseContinuousOn f (Icc a b) := by
  rw [isPiecewiseContinuousOn_iff] at hg ⊢; obtain ⟨Fg, hFg⟩ := hg
  refine ⟨F₀ ∪ Fg, fun s hs ↦ ?_⟩
  have hsub : Icc a b \ ((F₀ ∪ Fg : Finset ℝ) : Set ℝ) ⊆ Icc a b \ (Fg : Set ℝ) :=
    sdiff_subset_sdiff_right (Finset.coe_subset.mpr Finset.subset_union_right)
  exact ((hFg s ⟨hs.1, fun h ↦ hs.2 (by simp [h])⟩).mono hsub).congr
    (fun t ht ↦ heq t ⟨ht.1, fun h ↦ ht.2 (by simp [h])⟩)
    (heq s ⟨hs.1, fun h ↦ hs.2 (by simp [h])⟩)

/-- Pointwise addition preserves `IsPiecewiseContinuousOn`. -/
theorem isPiecewiseContinuousOn_add {U : Type*} [TopologicalSpace U] [Add U]
    [ContinuousAdd U] {S : Set ℝ} {f g : ℝ → U}
    (hf : IsPiecewiseContinuousOn f S) (hg : IsPiecewiseContinuousOn g S) :
    IsPiecewiseContinuousOn (fun t ↦ f t + g t) S := by
  rw [isPiecewiseContinuousOn_iff] at hf hg ⊢; obtain ⟨F₁, hF₁⟩ := hf; obtain ⟨F₂, hF₂⟩ := hg
  exact ⟨F₁ ∪ F₂,
    (hF₁.mono (sdiff_subset_sdiff_right (Finset.coe_subset.mpr Finset.subset_union_left))).add
      (hF₂.mono (sdiff_subset_sdiff_right (Finset.coe_subset.mpr Finset.subset_union_right)))⟩

/-- Pointwise subtraction preserves `IsPiecewiseContinuousOn`. -/
theorem isPiecewiseContinuousOn_sub {U : Type*} [TopologicalSpace U] [Sub U]
    [ContinuousSub U] {S : Set ℝ} {f g : ℝ → U}
    (hf : IsPiecewiseContinuousOn f S) (hg : IsPiecewiseContinuousOn g S) :
    IsPiecewiseContinuousOn (fun t ↦ f t - g t) S := by
  rw [isPiecewiseContinuousOn_iff] at hf hg ⊢; obtain ⟨F₁, hF₁⟩ := hf; obtain ⟨F₂, hF₂⟩ := hg
  exact ⟨F₁ ∪ F₂,
    (hF₁.mono (sdiff_subset_sdiff_right (Finset.coe_subset.mpr Finset.subset_union_left))).sub
      (hF₂.mono (sdiff_subset_sdiff_right (Finset.coe_subset.mpr Finset.subset_union_right)))⟩

/-- Concatenation `if t ≤ c then u₁ t else u₂ t` of piecewise-continuous functions on `[a, c]` and
`[c, b]` is piecewise continuous on `[a, b]`. -/
theorem isPiecewiseContinuousOn_ite_le {U : Type*} [TopologicalSpace U]
    {a b c : ℝ} {u₁ u₂ : ℝ → U}
    (hu₁ : IsPiecewiseContinuousOn u₁ (Icc a c)) (hu₂ : IsPiecewiseContinuousOn u₂ (Icc c b)) :
    IsPiecewiseContinuousOn (fun t ↦ if t ≤ c then u₁ t else u₂ t) (Icc a b) := by
  rw [isPiecewiseContinuousOn_iff] at hu₁ hu₂ ⊢; obtain ⟨F₁, hF₁⟩ := hu₁; obtain ⟨F₂, hF₂⟩ := hu₂
  refine ⟨insert c (F₁ ∪ F₂), fun s hs ↦ ?_⟩
  simp only [Set.mem_sdiff, mem_Icc, Finset.mem_coe, Finset.mem_insert, Finset.mem_union,
    not_or] at hs
  rcases lt_or_gt_of_ne hs.2.1 with hlt | hgt
  · have hnhds : 𝓝[Icc a b \ ((insert c (F₁ ∪ F₂) : Finset ℝ) : Set ℝ)] s ≤
        𝓝[Icc a c \ (F₁ : Set ℝ)] s := nhdsWithin_le_of_mem (by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with t ht1 ht2
      exact ⟨⟨ht1.1.1, (mem_Iio.mp ht2).le⟩, fun h ↦ ht1.2 (by simp [h])⟩)
    refine ContinuousWithinAt.congr_of_eventuallyEq
      ((hF₁ s ⟨⟨hs.1.1, hlt.le⟩, hs.2.2.1⟩).mono_left hnhds) ?_
      (ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with t ht
    exact ite_eq_left_iff.mpr fun h ↦ absurd (mem_Iio.mp ht).le h
  · have hnhds : 𝓝[Icc a b \ ((insert c (F₁ ∪ F₂) : Finset ℝ) : Set ℝ)] s ≤
        𝓝[Icc c b \ (F₂ : Set ℝ)] s := nhdsWithin_le_of_mem (by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with t ht1 ht2
      exact ⟨⟨(mem_Ioi.mp ht2).le, ht1.1.2⟩, fun h ↦ ht1.2 (by simp [h])⟩)
    refine ContinuousWithinAt.congr_of_eventuallyEq
      ((hF₂ s ⟨⟨hgt.le, hs.1.2⟩, hs.2.2.2⟩).mono_left hnhds) ?_
      (ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hgt))
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with t ht
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt (mem_Ioi.mp ht))

/-- Concatenation `if t < c then u₁ t else u₂ t` of piecewise-continuous functions on `[a, c]` and
`[c, b]` is piecewise continuous on `[a, b]`. -/
theorem isPiecewiseContinuousOn_ite_lt {U : Type*} [TopologicalSpace U]
    {a b c : ℝ} {u₁ u₂ : ℝ → U}
    (hu₁ : IsPiecewiseContinuousOn u₁ (Icc a c)) (hu₂ : IsPiecewiseContinuousOn u₂ (Icc c b)) :
    IsPiecewiseContinuousOn (fun t ↦ if t < c then u₁ t else u₂ t) (Icc a b) :=
  isPiecewiseContinuousOn_congr_off_finset {c} (fun t ht ↦ by
    rcases lt_or_gt_of_ne (by simpa using ht.2) with h | h
    · simp [h, h.le]
    · simp [not_lt.mpr h.le, not_le.mpr h]) (isPiecewiseContinuousOn_ite_le hu₁ hu₂)

/-- Every piecewise-continuous function on `[a, b]` into a second-countable normed group is
a.e. strongly measurable with respect to `volume.restrict (Icc a b)`. -/
theorem aestronglyMeasurable_of_isPiecewiseContinuousOn {U : Type*}
    [NormedAddCommGroup U] [SecondCountableTopology U]
    {u : ℝ → U} {a b : ℝ} (hu : IsPiecewiseContinuousOn u (Icc a b)) :
    AEStronglyMeasurable u (volume.restrict (Icc a b)) := by
  rw [isPiecewiseContinuousOn_iff] at hu; obtain ⟨F, hF⟩ := hu
  have hae : Icc a b \ (F : Set ℝ) =ᵐ[volume] Icc a b := by
    rw [MeasureTheory.ae_eq_set]
    exact ⟨by simp, measure_mono_null (fun _ hx ↦ by_contra fun hm ↦ hx.2 ⟨hx.1, hm⟩)
      (F.finite_toSet.measure_zero volume)⟩
  rw [← Measure.restrict_congr_set hae]
  exact hF.aestronglyMeasurable (measurableSet_Icc.diff F.measurableSet)

private lemma posDef_exists_coercive_const {m : Type*} [Fintype m]
    {R : Matrix m m ℝ} (hR : R.PosDef) : ∃ c > 0, ∀ v : m → ℝ, c * ‖v‖ ^ 2 ≤ v ⬝ᵥ (R *ᵥ v) := by
  classical
  by_cases hm : IsEmpty m
  · exact ⟨1, zero_lt_one, fun v ↦ by simp [Subsingleton.elim v 0]⟩
  · rw [not_isEmpty_iff] at hm
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ m) 1).exists_isMinOn
        ⟨WithLp.toLp 2 (Pi.single (Classical.arbitrary m) (1 : ℝ)), by simp⟩
        (continuous_quadForm R).continuousOn
    have hz₀_ne : z₀.ofLp ≠ 0 := fun h ↦ by
      have h1 : ‖z₀‖ = 1 := by simpa using hz₀_mem
      have h0 : ‖z₀‖ = 0 := by simp [EuclideanSpace.norm_eq, h]
      linarith
    have hc_pos : 0 < z₀.ofLp ⬝ᵥ (R *ᵥ z₀.ofLp) := hR.dotProduct_mulVec_pos hz₀_ne
    refine ⟨z₀.ofLp ⬝ᵥ (R *ᵥ z₀.ofLp), hc_pos, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · let z : EuclideanSpace ℝ m := WithLp.toLp 2 v
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr fun h ↦
        hv (by ext i; simpa [z] using congrArg (fun w : EuclideanSpace ℝ m ↦ w.ofLp i) h)
      have hmin : z₀.ofLp ⬝ᵥ (R *ᵥ z₀.ofLp) ≤ (‖z‖⁻¹ • z).ofLp ⬝ᵥ (R *ᵥ (‖z‖⁻¹ • z).ofLp) :=
        hz₀_min (by simp [norm_smul, inv_mul_cancel₀ hz_pos.ne'])
      have hsc : (‖z‖⁻¹ • z).ofLp ⬝ᵥ (R *ᵥ (‖z‖⁻¹ • z).ofLp) =
          (‖z‖⁻¹) ^ 2 * (z.ofLp ⬝ᵥ (R *ᵥ z.ofLp)) := by
        rw [show (‖z‖⁻¹ • z).ofLp = ‖z‖⁻¹ • z.ofLp from rfl,
          Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
      rw [hsc] at hmin
      have hle_z : (z₀.ofLp ⬝ᵥ (R *ᵥ z₀.ofLp)) * ‖z‖ ^ 2 ≤ v ⬝ᵥ (R *ᵥ v) := by
        have h := mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖z‖)
        have hcan : (‖z‖⁻¹) ^ 2 * (z.ofLp ⬝ᵥ (R *ᵥ z.ofLp)) * ‖z‖ ^ 2 = v ⬝ᵥ (R *ᵥ v) := by
          field_simp [hz_pos.ne']; rfl
        rwa [hcan] at h
      have hv_le_z : ‖v‖ ≤ ‖z‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun i ↦ PiLp.norm_apply_le z i
      exact (mul_le_mul_of_nonneg_left
        (by nlinarith [norm_nonneg v, hv_le_z]) hc_pos.le).trans hle_z

private lemma intervalIntegrable_err_sq_of_admissible {n m : Type*} [Fintype n] [Fintype m]
    {a b : ℝ} (hab : a ≤ b) {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hR : R.PosDef)
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {uRef : ℝ → m → ℝ}
    {ξ₀ : EuclideanSpace ℝ n} {ξω : ℝ → EuclideanSpace ℝ n} {uω : ℝ → m → ℝ}
    (hadm : Dynamics.IsPiecewiseAdmissibleProcess (llLQRDyn A B uRef)
      (llLQRRunCost Q R uRef) Set.univ a b ξ₀ ξω uω)
    (huRef_pc : IsPiecewiseContinuousOn uRef (Icc a b))
    (huω_pc : IsPiecewiseContinuousOn uω (Icc a b)) :
    IntervalIntegrable (fun t ↦ ‖uω t - uRef t‖ ^ 2) volume a b := by
  obtain ⟨-, hcont, -, -, hLint, -, -⟩ := hadm
  have hR_quad_int : IntervalIntegrable
      (fun t ↦ (uω t - uRef t) ⬝ᵥ (R *ᵥ (uω t - uRef t))) volume a b := by
    simpa [llLQRRunCost_apply] using hLint.sub
      ((continuousOn_quadForm Q hcont).intervalIntegrable_of_Icc (μ := volume) hab)
  obtain ⟨c, hc_pos, hc_bound⟩ := posDef_exists_coercive_const hR
  have hsub : volume.restrict (uIoc a b) ≤ volume.restrict (Icc a b) :=
    Measure.restrict_mono (uIoc_of_le hab ▸ Ioc_subset_Icc_self) le_rfl
  have hmeas_sq : AEStronglyMeasurable (fun t ↦ ‖uω t - uRef t‖ ^ 2)
      (volume.restrict (uIoc a b)) :=
    ((continuous_pow 2).comp continuous_norm).comp_aestronglyMeasurable
      (((aestronglyMeasurable_of_isPiecewiseContinuousOn huω_pc).sub
        (aestronglyMeasurable_of_isPiecewiseContinuousOn huRef_pc)).mono_measure hsub)
  refine (hR_quad_int.const_mul c⁻¹).mono_fun' hmeas_sq (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_le_mul_iff_of_pos_left hc_pos, ← mul_assoc,
    mul_inv_cancel₀ hc_pos.ne', one_mul]
  exact hc_bound (uω t - uRef t)

/-- Bilinear pairing `u t ⬝ᵥ (R *ᵥ v t)` of square-integrable piecewise-continuous vector functions
on `[a, b]` (`a ≤ b`) is interval-integrable. -/
theorem intervalIntegrable_dotProduct_mulVec_of_l2 {m : Type*} [Fintype m]
    {a b : ℝ} (hab : a ≤ b) (R : Matrix m m ℝ) {u v : ℝ → m → ℝ}
    (hu_pc : IsPiecewiseContinuousOn u (Icc a b)) (hv_pc : IsPiecewiseContinuousOn v (Icc a b))
    (hu_l2 : IntervalIntegrable (fun t ↦ ‖u t‖ ^ 2) volume a b)
    (hv_l2 : IntervalIntegrable (fun t ↦ ‖v t‖ ^ 2) volume a b) :
    IntervalIntegrable (fun t ↦ u t ⬝ᵥ (R *ᵥ v t)) volume a b := by
  have hsub : volume.restrict (uIoc a b) ≤ volume.restrict (Icc a b) :=
    Measure.restrict_mono (uIoc_of_le hab ▸ Ioc_subset_Icc_self) le_rfl
  have hcont_uv : Continuous (fun p : (m → ℝ) × (m → ℝ) ↦ p.1 ⬝ᵥ (R *ᵥ p.2)) :=
    continuous_finsetSum Finset.univ (f := fun i (p : (m → ℝ) × (m → ℝ)) ↦ p.1 i * (R *ᵥ p.2) i)
      fun i _ ↦ ((continuous_apply i).comp continuous_fst).mul
        (((continuous_apply i).comp (continuous_mulVec_const R)).comp continuous_snd)
  have hmeas : AEStronglyMeasurable (fun t ↦ u t ⬝ᵥ (R *ᵥ v t)) (volume.restrict (uIoc a b)) :=
    hcont_uv.comp_aestronglyMeasurable
      (((aestronglyMeasurable_of_isPiecewiseContinuousOn hu_pc).mono_measure hsub).prodMk
        ((aestronglyMeasurable_of_isPiecewiseContinuousOn hv_pc).mono_measure hsub))
  let C : ℝ := ∑ i : m, ∑ j : m, |R i j|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ((hu_l2.add hv_l2).const_mul C).mono_fun' hmeas (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only; rw [Real.norm_eq_abs]
  calc |u t ⬝ᵥ (R *ᵥ v t)| ≤ ∑ i : m, |u t i| * ∑ j : m, |R i j| * |v t j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ ↦ by rw [abs_mul])) (abs_nonneg _))
    _ ≤ ∑ i : m, ‖u t‖ * ∑ j : m, |R i j| * ‖v t‖ := Finset.sum_le_sum fun i _ ↦
        mul_le_mul (norm_le_pi_norm (u t) i) (Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (norm_le_pi_norm (v t) j) (abs_nonneg _))
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)) (norm_nonneg _)
    _ = C * (‖u t‖ * ‖v t‖) := by simp only [C, ← Finset.sum_mul, ← Finset.mul_sum]; ring
    _ ≤ C * (‖u t‖ ^ 2 + ‖v t‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖u t‖ - ‖v t‖)]) hC

private lemma intervalIntegrable_clm_toLp_of_l2 {m E : Type*} [Fintype m]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} (hab : a ≤ b)
    {K : ℝ → EuclideanSpace ℝ m →L[ℝ] E} (hK_cont : ContinuousOn K (Icc a b))
    {δu : ℝ → m → ℝ} (hδu_pc : IsPiecewiseContinuousOn δu (Icc a b))
    (hδu_l2 : IntervalIntegrable (fun t ↦ ‖δu t‖ ^ 2) volume a b) :
    IntervalIntegrable (fun t ↦ K t (WithLp.toLp 2 (δu t))) volume a b := by
  classical
  have hδu_meas := aestronglyMeasurable_of_isPiecewiseContinuousOn hδu_pc
  have hsub : volume.restrict (uIoc a b) ≤ volume.restrict (Icc a b) :=
    Measure.restrict_mono (uIoc_of_le hab ▸ Ioc_subset_Icc_self) le_rfl
  have hδu_int : IntervalIntegrable δu volume a b :=
    ((intervalIntegrable_const (c := (1 : ℝ))).add hδu_l2).mono_fun'
      (hδu_meas.mono_measure hsub) (Filter.Eventually.of_forall fun t ↦ by
        dsimp only; nlinarith [sq_nonneg (‖δu t‖ - 1)])
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hK_cont
  have hexpand : ∀ t, K t (WithLp.toLp 2 (δu t)) =
      ∑ j : m, δu t j • K t (WithLp.toLp 2 (Pi.single j (1 : ℝ))) := fun t ↦ by
    rw [show WithLp.toLp 2 (δu t) = ∑ j : m, δu t j • WithLp.toLp 2 (Pi.single j (1 : ℝ)) from by
      ext i; simp [Pi.single_apply]]; simp [map_sum, map_smul]
  have hmeas : AEStronglyMeasurable (fun t ↦ K t (WithLp.toLp 2 (δu t)))
      (volume.restrict (uIoc a b)) := by
    simp_rw [hexpand]; exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      (((continuous_apply j).comp_aestronglyMeasurable hδu_meas).smul
        ((hK_cont.clm_apply continuousOn_const).aestronglyMeasurable
          measurableSet_Icc)).mono_measure hsub
  refine (hδu_int.norm.const_mul (max M 0 * (Fintype.card m : ℝ))).mono_fun' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  have hnorm_toLp : ‖WithLp.toLp 2 (δu t)‖ ≤ (Fintype.card m : ℝ) * ‖δu t‖ :=
    (norm_toLp_two_le_sum (δu t)).trans (by
      calc ∑ j : m, |δu t j| ≤ ∑ _j : m, ‖δu t‖ :=
            Finset.sum_le_sum fun j _ ↦ norm_le_pi_norm (δu t) j
        _ = (Fintype.card m : ℝ) * ‖δu t‖ := by simp [nsmul_eq_mul])
  calc ‖K t (WithLp.toLp 2 (δu t))‖ ≤ ‖K t‖ * ‖WithLp.toLp 2 (δu t)‖ := (K t).le_opNorm _
    _ ≤ max M 0 * ((Fintype.card m : ℝ) * ‖δu t‖) :=
        mul_le_mul ((hM t (Ioc_subset_Icc_self (uIoc_of_le hab ▸ ht))).trans (le_max_left _ _))
          hnorm_toLp (norm_nonneg _) (le_max_right _ _)
    _ = max M 0 * (Fintype.card m : ℝ) * ‖δu t‖ := by ring

private lemma continuousAt_eq_zero_of_orth_indicator {m : Type*} [Fintype m]
    {a b : ℝ} (hab : a < b) {outage : Set ℝ} {r : ℝ → m → ℝ}
    (hψ_pc : IsPiecewiseContinuousOn (outageᶜ.indicator r) (Icc a b))
    (horth : ∀ δu : ℝ → m → ℝ, IsPiecewiseContinuousOn δu (Icc a b) →
      IntervalIntegrable (fun t ↦ ‖δu t‖ ^ 2) volume a b →
      (∀ t ∈ outage, δu t = 0) → ∫ t in a..b, r t ⬝ᵥ δu t = 0)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) (hcont_t₀ : ContinuousAt (outageᶜ.indicator r) t₀) :
    outageᶜ.indicator r t₀ = 0 := by
  classical
  let ψ : ℝ → m → ℝ := outageᶜ.indicator r
  rw [isPiecewiseContinuousOn_iff] at hψ_pc; obtain ⟨Fψ, hFψ⟩ := hψ_pc
  obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := Metric.isOpen_iff.mp
    (isOpen_Ioo.sdiff (Fψ.erase t₀).finite_toSet.isClosed) t₀
    ⟨ht₀, Finset.mem_coe.not.mpr (Finset.notMem_erase t₀ Fψ)⟩
  let δ : ℝ := ε₀ / 2; have hδ_pos : 0 < δ := half_pos hε₀_pos
  let S : Set ℝ := Icc (t₀ - δ) (t₀ + δ)
  have hS_sub : S ⊆ Ioo a b \ ((Fψ.erase t₀ : Finset ℝ) : Set ℝ) := fun s hs ↦ hε₀_sub (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by dsimp [δ, S] at hs ⊢; linarith [hs.1],
      by dsimp [δ, S] at hs ⊢; linarith [hs.2]⟩)
  have hS_Ioo : S ⊆ Ioo a b := fun s hs ↦ (hS_sub hs).1
  have hψ_cont_S : ContinuousOn ψ S := fun s hs ↦ by
    by_cases hst : s = t₀
    · subst hst; exact hcont_t₀.continuousWithinAt
    · exact ((hFψ.mono (sdiff_subset_sdiff_left Ioo_subset_Icc_self)).continuousAt
        ((isOpen_Ioo.sdiff Fψ.finite_toSet.isClosed).mem_nhds
          ⟨hS_Ioo hs, fun hF ↦ (hS_sub hs).2 (Finset.mem_coe.mpr
            (Finset.mem_erase.mpr ⟨hst, hF⟩))⟩)).continuousWithinAt
  let δu : ℝ → m → ℝ := S.indicator ψ
  have hδu_pc : IsPiecewiseContinuousOn δu (Icc a b) := by
    rw [isPiecewiseContinuousOn_iff]
    refine ⟨insert (t₀ - δ) (insert (t₀ + δ) Fψ), fun s hs ↦ ?_⟩
    simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_insert, not_or] at hs
    by_cases hsS : s ∈ S
    · have hs_int : s ∈ Ioo (t₀ - δ) (t₀ + δ) :=
        ⟨hsS.1.lt_of_ne (Ne.symm hs.2.1), hsS.2.lt_of_ne hs.2.2.1⟩
      have hsub : Ioo (t₀ - δ) (t₀ + δ) \ (Fψ : Set ℝ) ⊆ Icc a b \ (Fψ : Set ℝ) :=
        fun t ht ↦ ⟨Ioo_subset_Icc_self (hS_Ioo (Ioo_subset_Icc_self ht.1)), ht.2⟩
      refine (((hFψ.mono hsub).continuousAt ((isOpen_Ioo.sdiff Fψ.finite_toSet.isClosed).mem_nhds
        ⟨hs_int, hs.2.2.2⟩)).congr ?_).continuousWithinAt
      filter_upwards [Ioo_mem_nhds hs_int.1 hs_int.2] with t ht
      exact (indicator_of_mem (Ioo_subset_Icc_self ht) ψ).symm
    · refine (continuousWithinAt_const (b := (0 : m → ℝ))).congr_of_eventuallyEq ?_
        (indicator_of_notMem hsS ψ)
      filter_upwards [nhdsWithin_le_nhds (isClosed_Icc.isOpen_compl.mem_nhds hsS)] with t ht
      exact indicator_of_notMem ht ψ
  have hδu_l2 : IntervalIntegrable (fun t ↦ ‖δu t‖ ^ 2) volume a b := by
    rw [show (fun t ↦ ‖δu t‖ ^ 2) = S.indicator (fun s ↦ ‖ψ s‖ ^ 2) from
      funext fun t ↦ by by_cases ht : t ∈ S <;> simp [δu, ht]]
    exact ((integrable_indicator_iff measurableSet_Icc).mpr
      (hψ_cont_S.norm.pow 2).integrableOn_Icc).intervalIntegrable
  have hort := horth δu hδu_pc hδu_l2 fun t ht ↦ by by_cases hm : t ∈ S <;> simp [δu, hm, ψ, ht]
  have hdot_zero : ∫ t in (t₀ - δ)..(t₀ + δ), ψ t ⬝ᵥ ψ t = 0 := by
    have hind_fun : (fun t ↦ r t ⬝ᵥ δu t) = S.indicator (fun s ↦ ψ s ⬝ᵥ ψ s) :=
      funext fun t ↦ by by_cases hm : t ∈ S <;> [by_cases ho : t ∈ outage; simp [δu, hm]] <;>
        simp [δu, hm, ψ, ho]
    rw [hind_fun, intervalIntegral.integral_of_le hab.le, setIntegral_indicator measurableSet_Icc,
      inter_eq_right.mpr (hS_Ioo.trans Ioo_subset_Ioc_self),
      setIntegral_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le (by linarith : t₀ - δ ≤ t₀ + δ)] at hort; exact hort
  have hdot_cont_fn : Continuous (fun v : m → ℝ ↦ v ⬝ᵥ v) :=
    continuous_finsetSum Finset.univ (f := fun i (v : m → ℝ) ↦ v i * v i) fun i _ ↦
      (continuous_apply i).mul (continuous_apply i)
  have hae_dot := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae
    (by linarith : t₀ - δ ≤ t₀ + δ)
    (Filter.Eventually.of_forall fun s ↦ Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (ψ s i))
    ((hdot_cont_fn.comp_continuousOn hψ_cont_S).intervalIntegrable_of_Icc (by linarith))).1
    hdot_zero
  by_contra hne
  have hpos : 0 < ψ t₀ ⬝ᵥ ψ t₀ := lt_of_le_of_ne
    (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (ψ t₀ i))
    (fun h ↦ hne (dotProduct_self_eq_zero.mp h.symm))
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.1
    (((hdot_cont_fn.continuousAt.comp hcont_t₀).eventually (lt_mem_nhds hpos)).and
      (isOpen_Ioo.mem_nhds (show t₀ ∈ Ioo (t₀ - δ) (t₀ + δ) from ⟨by linarith, by linarith⟩)))
  have hvol : 0 < (volume.restrict (Ioc (t₀ - δ) (t₀ + δ))) (Metric.ball t₀ r₁) := by
    rw [Measure.restrict_apply measurableSet_ball,
      inter_eq_left.mpr fun s hs ↦ Ioo_subset_Ioc_self (hr₁ hs).2]
    exact Metric.measure_ball_pos volume t₀ hr₁_pos
  exact hvol.ne' (measure_mono_null (fun s hs ↦ (hr₁ hs).1.ne') (ae_iff.1 hae_dot))

/-- First-order KKT necessity for the continuous-time lower-level LQR Bolza problem on a compact
horizon `[a, b]` (`a < b`) under `Q, Qf ⪰ 0`, `R ≻ 0`, continuous `(A, B)`, and outage constraint
`u = 0` on `outage`. -/
theorem llLQR_kkt_on_Icc {n m : Type*} [Fintype n] [Fintype m]
    {a b : ℝ} (hab : a < b) {Q Qf : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef)
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {uRef : ℝ → m → ℝ} {outage : Set ℝ}
    (hA_cont : ContinuousOn A (Icc a b)) (hB_cont : ContinuousOn B (Icc a b))
    (huRef_pc : IsPiecewiseContinuousOn uRef (Icc a b))
    {ξ₀ : EuclideanSpace ℝ n} {ξω : ℝ → EuclideanSpace ℝ n} {uω : ℝ → m → ℝ}
    (hadm_star : Dynamics.IsPiecewiseAdmissibleProcess (llLQRDyn A B uRef)
      (llLQRRunCost Q R uRef) Set.univ a b ξ₀ ξω uω)
    (huω_pc : IsPiecewiseContinuousOn uω (Icc a b)) (hout_star : ∀ t ∈ outage, uω t = 0)
    (hopt : ∀ (ξ : ℝ → EuclideanSpace ℝ n) (u : ℝ → m → ℝ),
      Dynamics.IsPiecewiseAdmissibleProcess (llLQRDyn A B uRef)
        (llLQRRunCost Q R uRef) Set.univ a b ξ₀ ξ u →
      IsPiecewiseContinuousOn u (Icc a b) → (∀ t ∈ outage, u t = 0) →
      Dynamics.bolzaCost (llLQRRunCost Q R uRef) (llLQRTermCost Qf) a b ξω uω ≤
        Dynamics.bolzaCost (llLQRRunCost Q R uRef) (llLQRTermCost Qf) a b ξ u) :
    ∃ μ : ℝ → n → ℝ, ContinuousOn μ (Icc a b) ∧ μ b = Qf *ᵥ (ξω b).ofLp ∧
      (∀ t ∈ Icc a b, HasDerivAt μ (-((A t)ᵀ *ᵥ μ t + Q *ᵥ (ξω t).ofLp)) t) ∧
      (∀ δu : ℝ → m → ℝ, IsPiecewiseContinuousOn δu (Icc a b) →
        IntervalIntegrable (fun t ↦ ‖δu t‖ ^ 2) volume a b → (∀ t ∈ outage, δu t = 0) →
        ∫ t in a..b, (R *ᵥ (uω t - uRef t) + (B t)ᵀ *ᵥ μ t) ⬝ᵥ δu t = 0) ∧
      (IsPiecewiseContinuousOn
          (outageᶜ.indicator (fun t ↦ R *ᵥ (uω t - uRef t) + (B t)ᵀ *ᵥ μ t)) (Icc a b) →
        (∀ᵐ t ∂(volume.restrict (Ioo a b)),
          t ∉ outage → R *ᵥ (uω t - uRef t) + (B t)ᵀ *ᵥ μ t = 0) ∧
        (∀ t ∈ Ioo a b \ outage, ContinuousAt
            (outageᶜ.indicator (fun s ↦ R *ᵥ (uω s - uRef s) + (B s)ᵀ *ᵥ μ s)) t →
          R *ᵥ (uω t - uRef t) + (B t)ᵀ *ᵥ μ t = 0)) := by
  have herr_l2 := intervalIntegrable_err_sq_of_admissible hab.le hR hadm_star huRef_pc huω_pc
  obtain ⟨hx_a, hx_cont, -, hf_star_int, hL_star_int, F_star, hdx_star⟩ := hadm_star
  have hQξ_cont : ContinuousOn (fun t ↦ Q *ᵥ (ξω t).ofLp) (Icc a b) :=
    (continuous_mulVec_const Q).comp_continuousOn
      ((EuclideanSpace.equiv n ℝ).continuous.comp_continuousOn hx_cont)
  obtain ⟨μ, hμ_cont, hμ_b, hμ_deriv⟩ :=
    exists_smooth_backwardAdjointSol_on hab.le hA_cont hQξ_cont (Qf *ᵥ (ξω b).ofLp)
  let A_clm : ℝ → (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) := fun t ↦ matrixMulVecCLM (A t)
  let B_clm : ℝ → (EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ n) := fun t ↦ matrixMulVecCLM (B t)
  let p : ℝ → EuclideanSpace ℝ n := fun t ↦ WithLp.toLp 2 (μ t)
  let g_x : ℝ → EuclideanSpace ℝ n := fun t ↦ WithLp.toLp 2 (Q *ᵥ (ξω t).ofLp)
  let g_f : EuclideanSpace ℝ n := WithLp.toLp 2 (Qf *ᵥ (ξω b).ofLp)
  have hA_clm_cont := (continuousOn_matrixMulVecCLM hA_cont).1
  have hB_clm_cont := (continuousOn_matrixMulVecCLM hB_cont).1
  have hgx_cont : ContinuousOn g_x (Icc a b) :=
    (EuclideanSpace.equiv n ℝ).symm.continuous.comp_continuousOn hQξ_cont
  let e_in : (n → ℝ) →L[ℝ] EuclideanSpace ℝ n :=
    ((EuclideanSpace.equiv n ℝ).symm : (n → ℝ) ≃L[ℝ] EuclideanSpace ℝ n).toContinuousLinearMap
  have hp_deriv : ∀ t ∈ Icc a b, HasDerivAt p (-((A_clm t).adjoint (p t)) - g_x t) t :=
    fun t ht ↦ (e_in.hasFDerivAt.comp_hasDerivAt t (hμ_deriv t ht)).congr_deriv (by
      ext i; simp [e_in, A_clm, p, g_x, matrixMulVecCLM_adjoint, matrixMulVecCLM_apply,
        sub_eq_add_neg, add_comm])
  have herr_pc := isPiecewiseContinuousOn_sub huω_pc huRef_pc
  have h_ortho : ∀ δu : ℝ → m → ℝ, IsPiecewiseContinuousOn δu (Icc a b) →
      IntervalIntegrable (fun t ↦ ‖δu t‖ ^ 2) volume a b → (∀ t ∈ outage, δu t = 0) →
      ∫ t in a..b, (R *ᵥ (uω t - uRef t) + (B t)ᵀ *ᵥ μ t) ⬝ᵥ δu t = 0 := by
    intro δu hδu_pc hδu_l2 hδu_out
    have hBδu_int := intervalIntegrable_clm_toLp_of_l2 hab.le hB_clm_cont hδu_pc hδu_l2
    have hy_lip := ODE.isCaratheodoryLipschitzOn_linear (A := A_clm)
      (g := fun t ↦ B_clm t (WithLp.toLp 2 (δu t))) hab.le
      (hA_clm_cont.aestronglyMeasurable measurableSet_Icc) hA_clm_cont.norm.integrableOn_Icc
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mp hBδu_int)
    let y : ℝ → EuclideanSpace ℝ n := hy_lip.forwardSol 0
    have hy_init : y a = 0 := hy_lip.forwardSol_initial 0
    have hy_cont : ContinuousOn y (Icc a b) := hy_lip.continuousOn_forwardSol 0
    have hy_rhs_int : IntervalIntegrable
        (fun t ↦ A_clm t (y t) + B_clm t (WithLp.toLp 2 (δu t))) volume a b :=
      (hA_clm_cont.clm_apply hy_cont).intervalIntegrable_of_Icc hab.le |>.add hBδu_int
    have hδu_pc_copy := hδu_pc
    rw [isPiecewiseContinuousOn_iff] at hδu_pc; obtain ⟨F_δ, hF_δ⟩ := hδu_pc
    have hy_deriv : ∀ t ∈ Ioo a b \ (F_δ : Set ℝ),
        HasDerivAt y (A_clm t (y t) + B_clm t (WithLp.toLp 2 (δu t))) t := by
      intro t ht
      have hopen : IsOpen (Ioo a b \ (F_δ : Set ℝ)) := isOpen_Ioo.sdiff F_δ.finite_toSet.isClosed
      have hrhs_cont : ContinuousOn (fun s ↦ A_clm s (y s) + B_clm s (WithLp.toLp 2 (δu s)))
          (Ioo a b \ (F_δ : Set ℝ)) :=
        ((hA_clm_cont.mono (Ioo_subset_Icc_self.trans' Set.sdiff_subset)).clm_apply
          (hy_cont.mono (Ioo_subset_Icc_self.trans' Set.sdiff_subset))).add
          ((hB_clm_cont.mono (Ioo_subset_Icc_self.trans' Set.sdiff_subset)).clm_apply
            ((EuclideanSpace.equiv m ℝ).symm.continuous.comp_continuousOn
              (hF_δ.mono (sdiff_subset_sdiff_left Ioo_subset_Icc_self))))
      have ht_u : t ∈ uIcc a b := (uIcc_of_le hab.le).symm ▸ Ioo_subset_Icc_self ht.1
      have hd := intervalIntegral.integral_hasDerivAt_right
        (hy_rhs_int.mono_set (uIcc_subset_uIcc_left ht_u))
        (hrhs_cont.stronglyMeasurableAtFilter hopen t ht)
        (hrhs_cont.continuousAt (hopen.mem_nhds ht))
      refine (hd.const_add (0 : EuclideanSpace ℝ n)).congr_of_eventuallyEq ?_
      filter_upwards [Icc_mem_nhds ht.1.1 ht.1.2] with s hs
      exact hy_lip.forwardSol_eq_add_intervalIntegral 0 s hs
    have hadj := Dynamics.adjoint_variational_identity_hilbert hab.le hA_clm_cont hgx_cont
      hp_deriv (g_f := g_f) (by simp [p, g_f, hμ_b]) hy_init hy_cont
      (u_star := 0) (u := fun t ↦ WithLp.toLp 2 (δu t))
      (by simpa only [Pi.zero_apply, sub_zero] using hBδu_int)
      (by simpa only [Pi.zero_apply, sub_zero] using hy_deriv)
    have h_adj_dot :
        (∫ t in a..b, (Q *ᵥ (ξω t).ofLp) ⬝ᵥ (y t).ofLp) + (Qf *ᵥ (ξω b).ofLp) ⬝ᵥ (y b).ofLp =
          ∫ t in a..b, ((B t)ᵀ *ᵥ μ t) ⬝ᵥ δu t := by
      simpa only [g_x, g_f, B_clm, p, Pi.zero_apply, sub_zero, matrixMulVecCLM_adjoint,
        matrixMulVecCLM_apply, inner_euclideanSpace_eq_dotProduct] using hadj
    have hyQy_int :=
      (continuousOn_quadForm Q hy_cont).intervalIntegrable_of_Icc (μ := volume) hab.le
    have hy_ofLp_cont : ContinuousOn (fun t ↦ (y t).ofLp) (Icc a b) :=
      (EuclideanSpace.equiv n ℝ).continuous.comp_continuousOn hy_cont
    have hξωQy_int : IntervalIntegrable (fun t ↦ (Q *ᵥ (ξω t).ofLp) ⬝ᵥ (y t).ofLp) volume a b :=
      (continuousOn_finsetSum Finset.univ (f := fun i t ↦ (Q *ᵥ (ξω t).ofLp) i * (y t).ofLp i)
        fun i _ ↦ ((continuous_apply i).comp_continuousOn hQξ_cont).mul
          ((continuous_apply i).comp_continuousOn hy_ofLp_cont)).intervalIntegrable_of_Icc hab.le
    have hδuRδu_int := intervalIntegrable_dotProduct_mulVec_of_l2 hab.le R
      hδu_pc_copy hδu_pc_copy hδu_l2 hδu_l2
    have herrRδu_int :
        IntervalIntegrable (fun t ↦ (R *ᵥ (uω t - uRef t)) ⬝ᵥ δu t) volume a b := by
      rw [show (fun t ↦ (R *ᵥ (uω t - uRef t)) ⬝ᵥ δu t) =
          fun t ↦ (uω t - uRef t) ⬝ᵥ (R *ᵥ δu t) from funext fun t ↦ by
        rw [dotProduct_comm, hR.isHermitian.isSymm.dotProduct_mulVec_comm]]
      exact intervalIntegrable_dotProduct_mulVec_of_l2 hab.le R herr_pc hδu_pc_copy herr_l2 hδu_l2
    let L₁ : ℝ := (∫ t in a..b, ((Q *ᵥ (ξω t).ofLp) ⬝ᵥ (y t).ofLp +
      (R *ᵥ (uω t - uRef t)) ⬝ᵥ δu t)) + (Qf *ᵥ (ξω b).ofLp) ⬝ᵥ (y b).ofLp
    let L₂ : ℝ := (∫ t in a..b, ((y t).ofLp ⬝ᵥ (Q *ᵥ (y t).ofLp) + δu t ⬝ᵥ (R *ᵥ δu t))) +
      (y b).ofLp ⬝ᵥ (Qf *ᵥ (y b).ofLp)
    have hL₂_nonneg : 0 ≤ L₂ := add_nonneg
      (intervalIntegral.integral_nonneg hab.le fun t _ ↦ add_nonneg
        (quadForm_nonneg hQ (y t).ofLp) (quadForm_nonneg hR.posSemidef (δu t)))
      (quadForm_nonneg hQf (y b).ofLp)
    have hquad_ge : ∀ ε : ℝ, 0 ≤ 2 * ε * L₁ + ε ^ 2 * L₂ := fun ε ↦ by
      let ξ_ε : ℝ → EuclideanSpace ℝ n := fun t ↦ ξω t + ε • y t
      let u_ε : ℝ → m → ℝ := fun t ↦ uω t + ε • δu t
      have hf_ε_eq : ∀ t, llLQRDyn A B uRef t (ξ_ε t) (u_ε t) =
          llLQRDyn A B uRef t (ξω t) (uω t) +
            ε • (A_clm t (y t) + B_clm t (WithLp.toLp 2 (δu t))) := fun t ↦ by
        dsimp only [ξ_ε, u_ε]; ext i
        simp only [llLQRDyn_apply, A_clm, B_clm, matrixMulVecCLM_apply, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
          Matrix.mulVec, dotProduct, mul_add, mul_sub, Finset.mul_sum,
          Finset.sum_add_distrib, Finset.sum_sub_distrib]
        simp_rw [← mul_assoc, mul_comm _ ε]; ring
      have hrun_diff : ∀ t, llLQRRunCost Q R uRef t (ξ_ε t) (u_ε t) =
          llLQRRunCost Q R uRef t (ξω t) (uω t) +
            (2 * ε) * ((Q *ᵥ (ξω t).ofLp) ⬝ᵥ (y t).ofLp + (R *ᵥ (uω t - uRef t)) ⬝ᵥ δu t) +
            ε ^ 2 * ((y t).ofLp ⬝ᵥ (Q *ᵥ (y t).ofLp) + δu t ⬝ᵥ (R *ᵥ δu t)) := fun t ↦ by
        have hQ_s := quad_add_smul hQ.isHermitian.isSymm (ξω t).ofLp (y t).ofLp ε
        have hR_s := quad_add_smul hR.isHermitian.isSymm (uω t - uRef t) (δu t) ε
        have hu_sub : u_ε t - uRef t = (uω t - uRef t) + ε • δu t := by ext i; simp [u_ε]; ring
        simp only [llLQRRunCost_apply, hu_sub,
          show (ξ_ε t).ofLp = (ξω t).ofLp + ε • (y t).ofLp from rfl]
        linarith
      have hrun_ε_int : IntervalIntegrable
          (fun t ↦ llLQRRunCost Q R uRef t (ξ_ε t) (u_ε t)) volume a b := by
        simp_rw [hrun_diff]
        exact (hL_star_int.add ((hξωQy_int.add herrRδu_int).const_mul (2 * ε))).add
          ((hyQy_int.add hδuRδu_int).const_mul (ε ^ 2))
      have hadm_ε : Dynamics.IsPiecewiseAdmissibleProcess (llLQRDyn A B uRef)
          (llLQRRunCost Q R uRef) Set.univ a b ξ₀ ξ_ε u_ε := by
        refine ⟨by simp [ξ_ε, hx_a, hy_init],
          hx_cont.add ((continuousOn_const (c := ε)).smul hy_cont),
          fun _ _ ↦ trivial, by simp_rw [hf_ε_eq]; exact hf_star_int.add (hy_rhs_int.smul ε),
          hrun_ε_int, F_star ∪ F_δ, fun t ht ↦ ?_⟩
        rw [hf_ε_eq]
        exact (hdx_star t ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr
          (Finset.mem_union_left F_δ h))⟩).add
          ((hy_deriv t ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr
            (Finset.mem_union_right F_star h))⟩).const_smul ε)
      have hle := hopt ξ_ε u_ε hadm_ε
        (isPiecewiseContinuousOn_add huω_pc ⟨F_δ, (continuousOn_const (c := ε)).smul hF_δ⟩)
        fun t ht ↦ by simp [u_ε, hout_star t ht, hδu_out t ht]
      simp only [Dynamics.bolzaCost_apply] at hle
      have hrun_int_diff : (∫ t in a..b, llLQRRunCost Q R uRef t (ξ_ε t) (u_ε t)) -
          (∫ t in a..b, llLQRRunCost Q R uRef t (ξω t) (uω t)) =
          2 * ε * (∫ t in a..b, ((Q *ᵥ (ξω t).ofLp) ⬝ᵥ (y t).ofLp +
            (R *ᵥ (uω t - uRef t)) ⬝ᵥ δu t)) +
          ε ^ 2 * (∫ t in a..b, ((y t).ofLp ⬝ᵥ (Q *ᵥ (y t).ofLp) + δu t ⬝ᵥ (R *ᵥ δu t))) := by
        simp_rw [hrun_diff]; rw [intervalIntegral.integral_add
            (hL_star_int.add ((hξωQy_int.add herrRδu_int).const_mul (2 * ε)))
            ((hyQy_int.add hδuRδu_int).const_mul (ε ^ 2)),
          intervalIntegral.integral_add hL_star_int
            ((hξωQy_int.add herrRδu_int).const_mul (2 * ε)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
      have hterm_diff : llLQRTermCost Qf (ξ_ε b) - llLQRTermCost Qf (ξω b) =
          2 * ε * ((Qf *ᵥ (ξω b).ofLp) ⬝ᵥ (y b).ofLp) +
            ε ^ 2 * ((y b).ofLp ⬝ᵥ (Qf *ᵥ (y b).ofLp)) := by
        have hQf_s := quad_add_smul hQf.isHermitian.isSymm (ξω b).ofLp (y b).ofLp ε
        simp only [llLQRTermCost_apply,
          show (ξ_ε b).ofLp = (ξω b).ofLp + ε • (y b).ofLp from rfl]
        linarith
      dsimp only [L₁, L₂]; linarith
    have hL₁_zero : L₁ = 0 := by
      have hspec := hquad_ge (-L₁ / (L₂ + 1)); have hpos1 : 0 < L₂ + 1 := by linarith
      have halg : 2 * (-L₁ / (L₂ + 1)) * L₁ + (-L₁ / (L₂ + 1)) ^ 2 * L₂ =
          -(L₁ ^ 2 * (L₂ + 2) / (L₂ + 1) ^ 2) := by field_simp [hpos1.ne']; ring
      rw [halg] at hspec
      have hmul_le : L₁ ^ 2 * (L₂ + 2) ≤ 0 := by
        have h := mul_le_mul_of_nonneg_right
          (by linarith : L₁ ^ 2 * (L₂ + 2) / (L₂ + 1) ^ 2 ≤ 0) (sq_nonneg (L₂ + 1))
        rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hpos1.ne'), zero_mul] at h
      exact sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg L₁))
    have hBμδu_int : IntervalIntegrable (fun t ↦ ((B t)ᵀ *ᵥ μ t) ⬝ᵥ δu t) volume a b := by
      have heq_fn : (fun t ↦ ((B t)ᵀ *ᵥ μ t) ⬝ᵥ δu t) =
          fun t ↦ (innerSL ℝ ((B_clm t).adjoint (p t))) (WithLp.toLp 2 (δu t)) :=
        funext fun t ↦ by
          simp [B_clm, p, matrixMulVecCLM_adjoint, matrixMulVecCLM_apply, innerSL_apply_apply,
            inner_euclideanSpace_eq_dotProduct]
      rw [heq_fn]
      exact intervalIntegrable_clm_toLp_of_l2 hab.le ((innerSL ℝ).continuous.comp_continuousOn
        ((ContinuousLinearMap.adjoint.continuous.comp_continuousOn hB_clm_cont).clm_apply
          ((EuclideanSpace.equiv n ℝ).symm.continuous.comp_continuousOn hμ_cont)))
        hδu_pc_copy hδu_l2
    have hL₁_eq : L₁ = ∫ t in a..b, (R *ᵥ (uω t - uRef t) + (B t)ᵀ *ᵥ μ t) ⬝ᵥ δu t := by
      dsimp only [L₁]; rw [intervalIntegral.integral_add hξωQy_int herrRδu_int, add_assoc,
        add_comm (∫ t in a..b, (R *ᵥ (uω t - uRef t)) ⬝ᵥ δu t), ← add_assoc, h_adj_dot,
        add_comm (∫ t in a..b, ((B t)ᵀ *ᵥ μ t) ⬝ᵥ δu t),
        ← intervalIntegral.integral_add herrRδu_int hBμδu_int]
      exact intervalIntegral.integral_congr fun t _ ↦ (add_dotProduct _ _ _).symm
    linarith
  refine ⟨μ, hμ_cont, hμ_b, hμ_deriv, h_ortho, fun hψ_pc ↦ ⟨?_, fun t ht hcont_t ↦ ?_⟩⟩
  · have hψ_copy := hψ_pc; rw [isPiecewiseContinuousOn_iff] at hψ_pc; obtain ⟨Fψ, hFψ⟩ := hψ_pc
    have hnotF : ∀ᵐ t ∂(volume.restrict (Ioo a b)), t ∉ (Fψ : Set ℝ) := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      exact (by simpa [ae_iff] using Fψ.finite_toSet.measure_zero volume :
        ∀ᵐ t ∂volume, t ∉ (Fψ : Set ℝ)).mono fun t ht _ ↦ ht
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hnotF] with t ht_Ioo htF htout
    have hz := continuousAt_eq_zero_of_orth_indicator hab hψ_copy h_ortho ht_Ioo
      ((hFψ.mono (sdiff_subset_sdiff_left Ioo_subset_Icc_self)).continuousAt
        ((isOpen_Ioo.sdiff Fψ.finite_toSet.isClosed).mem_nhds ⟨ht_Ioo, htF⟩))
    rwa [indicator_of_mem htout] at hz
  · have hz := continuousAt_eq_zero_of_orth_indicator hab hψ_pc h_ortho ht.1 hcont_t
    rwa [indicator_of_mem ht.2] at hz

/-- Continuous-time lower-level LQR KKT necessity on `[0, 1]`: for any optimal
piecewise-continuous outage-respecting control process `(ξω, uω)` under `Q, Qf ⪰ 0`, `R ≻ 0`, and
continuous `(A, B)`, there exists a smooth backward costate `μ` on `[0, 1]` satisfying the
terminal condition `μ 1 = Qf ξω 1`, adjoint ODE on `[0, 1]`, variational orthogonality against all
`L²` outage-vanishing perturbations `δu`, and a.e. / continuity-point KKT stationarity and affine
feedback law. -/
theorem llLQR_kkt_of_optimal {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    {Q Qf : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef)
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {uRef : ℝ → m → ℝ} {outage : Set ℝ}
    (hA_cont : ContinuousOn A (Icc 0 1)) (hB_cont : ContinuousOn B (Icc 0 1))
    (huRef_pc : IsPiecewiseContinuousOn uRef (Icc 0 1))
    {ξ₀ : EuclideanSpace ℝ n} {ξω : ℝ → EuclideanSpace ℝ n} {uω : ℝ → m → ℝ}
    (hadm_star : Dynamics.IsPiecewiseAdmissibleProcess (llLQRDyn A B uRef)
      (llLQRRunCost Q R uRef) Set.univ 0 1 ξ₀ ξω uω)
    (huω_pc : IsPiecewiseContinuousOn uω (Icc 0 1)) (hout_star : ∀ t ∈ outage, uω t = 0)
    (hopt : ∀ (ξ : ℝ → EuclideanSpace ℝ n) (u : ℝ → m → ℝ),
      Dynamics.IsPiecewiseAdmissibleProcess (llLQRDyn A B uRef)
        (llLQRRunCost Q R uRef) Set.univ 0 1 ξ₀ ξ u → (∀ t ∈ outage, u t = 0) →
      Dynamics.bolzaCost (llLQRRunCost Q R uRef) (llLQRTermCost Qf) 0 1 ξω uω ≤
        Dynamics.bolzaCost (llLQRRunCost Q R uRef) (llLQRTermCost Qf) 0 1 ξ u) :
    ∃ μ : ℝ → n → ℝ, ContinuousOn μ (Icc 0 1) ∧ μ 1 = Qf *ᵥ (ξω 1).ofLp ∧
      (∀ t ∈ Icc 0 1, HasDerivAt μ (-((A t)ᵀ *ᵥ μ t + Q *ᵥ (ξω t).ofLp)) t) ∧
      (∀ δu : ℝ → m → ℝ, IsPiecewiseContinuousOn δu (Icc 0 1) →
        IntervalIntegrable (fun t ↦ ‖δu t‖ ^ 2) volume 0 1 → (∀ t ∈ outage, δu t = 0) →
        ∫ t in (0 : ℝ)..1, (R *ᵥ (uω t - uRef t) + (B t)ᵀ *ᵥ μ t) ⬝ᵥ δu t = 0) ∧
      (IsPiecewiseContinuousOn
          (outageᶜ.indicator (fun t ↦ R *ᵥ (uω t - uRef t) + (B t)ᵀ *ᵥ μ t)) (Icc 0 1) →
        (∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
          t ∉ outage → R *ᵥ (uω t - uRef t) + (B t)ᵀ *ᵥ μ t = 0) ∧
        (∀ t ∈ Ioo (0 : ℝ) 1 \ outage, ContinuousAt
            (outageᶜ.indicator (fun s ↦ R *ᵥ (uω s - uRef s) + (B s)ᵀ *ᵥ μ s)) t →
          R *ᵥ (uω t - uRef t) + (B t)ᵀ *ᵥ μ t = 0 ∧
            uω t = llLQRFeedback R B uRef μ outage t)) := by
  obtain ⟨μ, hμ_cont, hμ_b, hμ_deriv, horth, hstat⟩ := llLQR_kkt_on_Icc zero_lt_one hQ hQf hR
    hA_cont hB_cont huRef_pc hadm_star huω_pc hout_star fun ξ u hadm _ hout ↦ hopt ξ u hadm hout
  refine ⟨μ, hμ_cont, hμ_b, hμ_deriv, horth, fun hψ_pc ↦ ?_⟩
  obtain ⟨hae, hpt⟩ := hstat hψ_pc
  refine ⟨hae, fun t ht hcont_t ↦ ⟨hpt t ht hcont_t, ?_⟩⟩
  rw [llLQRFeedback_of_mem_availSet R B uRef μ ((mem_availSet_iff _ _).mpr
    ⟨Ioo_subset_Icc_self ht.1, ht.2⟩)]
  exact eq_feedback_expr_of_stat hR (hpt t ht hcont_t)

/-- Specialization of `llLQR_kkt_of_optimal` to a single outage interval `Ico τ₁ τ₂`,
automatically discharging piecewise continuity of the indicator residual and giving pointwise
stationarity and `llLQRFeedback` at every continuity point in `(0, 1) \ Ico τ₁ τ₂` off `{τ₁, τ₂}`
(or everywhere when `τ₁ = τ₂`). -/
theorem llLQR_kkt_of_optimal_singleOutage {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    {Q Qf : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef)
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {uRef : ℝ → m → ℝ} {τ₁ τ₂ : ℝ}
    (hA_cont : ContinuousOn A (Icc 0 1)) (hB_cont : ContinuousOn B (Icc 0 1))
    (huRef_pc : IsPiecewiseContinuousOn uRef (Icc 0 1))
    {ξ₀ : EuclideanSpace ℝ n} {ξω : ℝ → EuclideanSpace ℝ n} {uω : ℝ → m → ℝ}
    (hadm_star : Dynamics.IsPiecewiseAdmissibleProcess (llLQRDyn A B uRef)
      (llLQRRunCost Q R uRef) Set.univ 0 1 ξ₀ ξω uω)
    (huω_pc : IsPiecewiseContinuousOn uω (Icc 0 1)) (hout_star : ∀ t ∈ Ico τ₁ τ₂, uω t = 0)
    (hopt : ∀ (ξ : ℝ → EuclideanSpace ℝ n) (u : ℝ → m → ℝ),
      Dynamics.IsPiecewiseAdmissibleProcess (llLQRDyn A B uRef)
        (llLQRRunCost Q R uRef) Set.univ 0 1 ξ₀ ξ u → (∀ t ∈ Ico τ₁ τ₂, u t = 0) →
      Dynamics.bolzaCost (llLQRRunCost Q R uRef) (llLQRTermCost Qf) 0 1 ξω uω ≤
        Dynamics.bolzaCost (llLQRRunCost Q R uRef) (llLQRTermCost Qf) 0 1 ξ u) :
    ∃ μ : ℝ → n → ℝ, ContinuousOn μ (Icc 0 1) ∧ μ 1 = Qf *ᵥ (ξω 1).ofLp ∧
      (∀ t ∈ Icc 0 1, HasDerivAt μ (-((A t)ᵀ *ᵥ μ t + Q *ᵥ (ξω t).ofLp)) t) ∧
      (∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        t ∉ Ico τ₁ τ₂ → R *ᵥ (uω t - uRef t) + (B t)ᵀ *ᵥ μ t = 0) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1 \ Ico τ₁ τ₂, (t < τ₁ ∨ τ₂ < t ∨ τ₁ = τ₂) →
        ContinuousAt uRef t → ContinuousAt uω t →
        R *ᵥ (uω t - uRef t) + (B t)ᵀ *ᵥ μ t = 0 ∧
          uω t = llLQRFeedback R B uRef μ (Ico τ₁ τ₂) t) := by
  classical
  obtain ⟨μ, hμ_cont, hμ_b, hμ_deriv, -, hstat⟩ := llLQR_kkt_of_optimal hQ hQf hR hA_cont hB_cont
    huRef_pc hadm_star huω_pc hout_star hopt
  let r : ℝ → m → ℝ := fun t ↦ R *ᵥ (uω t - uRef t) + (B t)ᵀ *ᵥ μ t
  have hr_pc : IsPiecewiseContinuousOn r (Icc 0 1) := by
    rw [isPiecewiseContinuousOn_iff] at huω_pc huRef_pc ⊢
    obtain ⟨F₁, hF₁⟩ := huω_pc; obtain ⟨F₂, hF₂⟩ := huRef_pc
    refine ⟨F₁ ∪ F₂, ((continuous_mulVec_const R).comp_continuousOn
      ((hF₁.mono (sdiff_subset_sdiff_right (Finset.coe_subset.mpr Finset.subset_union_left))).sub
        (hF₂.mono (sdiff_subset_sdiff_right
          (Finset.coe_subset.mpr Finset.subset_union_right))))).add
      (continuous_transpose_mulVec_pair.comp_continuousOn
        ((hB_cont.mono Set.sdiff_subset).prodMk (hμ_cont.mono Set.sdiff_subset)))⟩
  have hψ_pc : IsPiecewiseContinuousOn ((Ico τ₁ τ₂)ᶜ.indicator r) (Icc 0 1) := by
    rw [isPiecewiseContinuousOn_iff] at hr_pc ⊢; obtain ⟨Fr, hFr⟩ := hr_pc
    refine ⟨insert τ₁ (insert τ₂ Fr), fun t ht ↦ ?_⟩
    simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_insert, not_or] at ht
    have hsub : Icc 0 1 \ ((insert τ₁ (insert τ₂ Fr) : Finset ℝ) : Set ℝ) ⊆
        Icc 0 1 \ (Fr : Set ℝ) :=
      sdiff_subset_sdiff_right fun x hx ↦ Finset.mem_coe.mpr
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))
    have hrc := (hFr t ⟨ht.1, ht.2.2.2⟩).mono hsub
    rcases lt_or_gt_of_ne ht.2.1 with hlt1 | hgt1
    · refine hrc.congr_of_eventuallyEq ?_ (indicator_of_mem
        (show t ∈ (Ico τ₁ τ₂)ᶜ from fun h ↦ not_le_of_gt hlt1 h.1) r)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt1)] with s hs
      exact indicator_of_mem
        (show s ∈ (Ico τ₁ τ₂)ᶜ from fun h ↦ not_le_of_gt (mem_Iio.mp hs) h.1) r
    · rcases lt_or_gt_of_ne ht.2.2.1 with hlt2 | hgt2
      · refine (continuousWithinAt_const (b := (0 : m → ℝ))).congr_of_eventuallyEq ?_
          (indicator_of_notMem (not_not.mpr ⟨hgt1.le, hlt2⟩) r)
        filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hgt1 hlt2)] with s hs
        exact indicator_of_notMem (not_not.mpr ⟨hs.1.le, hs.2⟩) r
      · refine hrc.congr_of_eventuallyEq ?_ (indicator_of_mem
          (show t ∈ (Ico τ₁ τ₂)ᶜ from fun h ↦ not_lt_of_ge hgt2.le h.2) r)
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt2)] with s hs
        exact indicator_of_mem
          (show s ∈ (Ico τ₁ τ₂)ᶜ from fun h ↦ not_lt_of_ge (mem_Ioi.mp hs).le h.2) r
  obtain ⟨hae, hpt⟩ := hstat hψ_pc
  refine ⟨μ, hμ_cont, hμ_b, hμ_deriv, hae, fun t ht hreg huRef_t huω_t ↦ ?_⟩
  have hr_cont : ContinuousAt r t :=
    ((continuous_mulVec_const R).continuousAt.comp (huω_t.sub huRef_t)).add
      (continuous_transpose_mulVec_pair.continuousAt.comp
        ((hB_cont.continuousAt (Icc_mem_nhds ht.1.1 ht.1.2)).prodMk
          (hμ_cont.continuousAt (Icc_mem_nhds ht.1.1 ht.1.2))))
  have hψ_cont : ContinuousAt ((Ico τ₁ τ₂)ᶜ.indicator r) t := by
    rcases hreg with hlt | hgt | rfl
    · refine hr_cont.congr ?_; filter_upwards [Iio_mem_nhds hlt] with s hs
      exact (indicator_of_mem
        (show s ∈ (Ico τ₁ τ₂)ᶜ from fun h ↦ not_le_of_gt (mem_Iio.mp hs) h.1) r).symm
    · refine hr_cont.congr ?_; filter_upwards [Ioi_mem_nhds hgt] with s hs
      exact (indicator_of_mem
        (show s ∈ (Ico τ₁ τ₂)ᶜ from fun h ↦ not_lt_of_ge (mem_Ioi.mp hs).le h.2) r).symm
    · simpa [Ico_self, compl_empty] using hr_cont
  exact hpt t ht hψ_cont

end ContinuousLLLQRNecessity

end Papers.arxiv_2512_18984
