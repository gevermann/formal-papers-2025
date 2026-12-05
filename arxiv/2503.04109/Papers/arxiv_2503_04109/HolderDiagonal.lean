module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenzi Odani, "Repeated Eigenvalues Imply
   Nodes? A Problem of Planar Differential Equations", arXiv:2503.04109,
   https://arxiv.org/abs/2503.04109v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04109.Definitions

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Cauchy
import Papers.arxiv_2503_04109.DistinctNodeFocus
import Papers.arxiv_2503_04109.NormalForms
import TauCeti.Topology.MetricSpace.Holder

/-!
# Hölder-Derivative Characterizations and Diagonalizable Repeated-Eigenvalue Nodes

Coordinate-wise partial-derivative characterization of the planar $C^{1,\alpha}$ regularity
predicate `IsC1AlphaAt`, the inclusion $C^2 \implies C^{1,\alpha}$ ($0 < \alpha \le 1$), and
Case 1 (diagonalizable repeated negative eigenvalue $J = \lambda I$, $\lambda < 0$) of the
$C^{1,\alpha}$ node theorem in Kenzi Odani's preprint *"Repeated Eigenvalues Imply Nodes? A
Problem of Planar Differential Equations"* (`arXiv:2503.04109v1`). All results are proved under
standard Lean axioms.

## Main declarations

* `isC1AlphaAt_iff_jacobianMatrix_entries`: `f` is of class $C^{1,\alpha}$ near `p ∈ U` if and
  only if `f` is $C^1$ on `U` and all four entries of `jacobianMatrix f` are $\alpha$-Hölder
  continuous on an open ball around `p` in `U`.
* `isC1AlphaAt_of_contDiffOn_two`: every $C^2$ planar map on an open set `U` is locally of class
  $C^{1,\alpha}$ at every `p ∈ U` for $0 < \alpha \le 1$.
* `isAttractingNode_of_c1Alpha_scalar_neg`: if `g` is $C^{1,\alpha}$ ($\alpha > 0$) near `0` with
  `g 0 = 0` and scalar negative linearization `Dg(0) = l • I` ($l < 0$), then `0` is an attracting
  node of `g`.

## Source correspondence

- `main.tex` (`arXiv:2503.04109v1`, Section 1, lines 262–266, and
  Section 2, Proof of Theorem 2, Case 1, lines 351–425).

## Formalization Notes

None.
-/

public section

open Filter Matrix Metric Set Topology WithLp
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2503_04109

/-! ### 1. Partial-Derivative Characterization of `IsC1AlphaAt` and `C² ⟹ C^{1,α}` -/

private lemma jacobianMatrix_apply_eq_fderiv (f : E2 → E2) (x : E2) (i j : Fin 2) :
    jacobianMatrix f x i j = fderiv ℝ f x (EuclideanSpace.single j 1) i := by
  rw [← toEuclideanCLM_jacobianMatrix f x, Matrix.toEuclideanCLM_apply_apply]
  fin_cases i <;> fin_cases j <;> simp

private lemma abs_jacobianMatrix_sub_le_opNorm (f : E2 → E2) (x y : E2) (i j : Fin 2) :
    |jacobianMatrix f x i j - jacobianMatrix f y i j| ≤ ‖fderiv ℝ f x - fderiv ℝ f y‖ := by
  rw [jacobianMatrix_apply_eq_fderiv, jacobianMatrix_apply_eq_fderiv]
  have hsub : fderiv ℝ f x (EuclideanSpace.single j 1) i -
      fderiv ℝ f y (EuclideanSpace.single j 1) i =
      ((fderiv ℝ f x - fderiv ℝ f y) (EuclideanSpace.single j 1)) i := rfl
  rw [hsub, ← Real.norm_eq_abs]
  calc ‖((fderiv ℝ f x - fderiv ℝ f y) (EuclideanSpace.single j 1)) i‖
      ≤ ‖(fderiv ℝ f x - fderiv ℝ f y) (EuclideanSpace.single j 1)‖ :=
        PiLp.norm_apply_le _ i
    _ ≤ ‖fderiv ℝ f x - fderiv ℝ f y‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
        (fderiv ℝ f x - fderiv ℝ f y).le_opNorm _
    _ = ‖fderiv ℝ f x - fderiv ℝ f y‖ := by
        rw [PiLp.norm_single, norm_one, mul_one]

private lemma norm_e2_le_abs_add_abs (w : E2) : ‖w‖ ≤ |w 0| + |w 1| := by
  have hsq : ‖w‖ ^ 2 ≤ (|w 0| + |w 1|) ^ 2 := by
    rw [norm_sq_e2]
    have h0 : w 0 ^ 2 = |w 0| ^ 2 := (sq_abs (w 0)).symm
    have h1 : w 1 ^ 2 = |w 1| ^ 2 := (sq_abs (w 1)).symm
    have hprod : 0 ≤ 2 * |w 0| * |w 1| := by positivity
    linarith
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg w), Real.sqrt_sq (by positivity)] at hsqrt

private lemma opNorm_toEuclideanCLM_le_sum_abs (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ≤ ∑ i : Fin 2, ∑ j : Fin 2, |A i j| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hv0 : |v 0| ≤ ‖v‖ := PiLp.norm_apply_le v 0
  have hv1 : |v 1| ≤ ‖v‖ := PiLp.norm_apply_le v 1
  have hcoord : ∀ i : Fin 2,
      |(Matrix.toEuclideanCLM (𝕜 := ℝ) A v) i| ≤ (|A i 0| + |A i 1|) * ‖v‖ := fun i ↦ by
    rw [Matrix.toEuclideanCLM_apply_apply]
    simp only [Fin.sum_univ_two]
    calc |A i 0 * v 0 + A i 1 * v 1|
        ≤ |A i 0 * v 0| + |A i 1 * v 1| := abs_add_le _ _
      _ = |A i 0| * |v 0| + |A i 1| * |v 1| := by rw [abs_mul, abs_mul]
      _ ≤ |A i 0| * ‖v‖ + |A i 1| * ‖v‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hv0 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hv1 (abs_nonneg _))
      _ = (|A i 0| + |A i 1|) * ‖v‖ := (add_mul _ _ _).symm
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A v‖
      ≤ |(Matrix.toEuclideanCLM (𝕜 := ℝ) A v) 0| +
          |(Matrix.toEuclideanCLM (𝕜 := ℝ) A v) 1| := norm_e2_le_abs_add_abs _
    _ ≤ (|A 0 0| + |A 0 1|) * ‖v‖ + (|A 1 0| + |A 1 1|) * ‖v‖ :=
        add_le_add (hcoord 0) (hcoord 1)
    _ = (∑ i : Fin 2, ∑ j : Fin 2, |A i j|) * ‖v‖ := by
        simp only [Fin.sum_univ_two]
        ring

private lemma opNorm_fderiv_sub_le_sum_jacobianMatrix (f : E2 → E2) (x y : E2) :
    ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤
      ∑ i : Fin 2, ∑ j : Fin 2, |jacobianMatrix f x i j - jacobianMatrix f y i j| := by
  rw [← toEuclideanCLM_jacobianMatrix f x, ← toEuclideanCLM_jacobianMatrix f y, ← map_sub]
  simpa only [Matrix.sub_apply] using
    opNorm_toEuclideanCLM_le_sum_abs (jacobianMatrix f x - jacobianMatrix f y)

/-- A planar vector field `f : E2 → E2` is of class `C^{1,α}` near `p ∈ U` if and only if `f` is
`C¹` on `U` and every entry `(i, j)` of its Jacobian matrix is `α`-Hölder continuous on an open
ball around `p` contained in `U`. -/
theorem isC1AlphaAt_iff_jacobianMatrix_entries {f : E2 → E2} {U : Set E2} {p : E2} {α : ℝ} :
    IsC1AlphaAt f U p α ↔
      ContDiffOn ℝ 1 f U ∧
        ∃ r > 0, Metric.ball p r ⊆ U ∧
          ∀ i j : Fin 2, ∃ C : ℝ≥0,
            HolderOnWith C α.toNNReal (fun x ↦ jacobianMatrix f x i j) (Metric.ball p r) := by
  rw [isC1AlphaAt_iff]
  refine and_congr_right fun _hc1 ↦ ⟨?_, ?_⟩
  · rintro ⟨r, hr, hsub, C, hC⟩
    refine ⟨r, hr, hsub, fun i j ↦ ⟨C, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩⟩
    rw [Real.dist_eq]
    calc |jacobianMatrix f x i j - jacobianMatrix f y i j|
        ≤ ‖fderiv ℝ f x - fderiv ℝ f y‖ := abs_jacobianMatrix_sub_le_opNorm f x y i j
      _ = dist (fderiv ℝ f x) (fderiv ℝ f y) := (dist_eq_norm _ _).symm
      _ ≤ (C : ℝ) * dist x y ^ (α.toNNReal : ℝ) := hC.dist_le hx hy
  · rintro ⟨r, hr, hsub, hentries⟩
    choose C hC using hentries
    refine ⟨r, hr, hsub, ∑ i : Fin 2, ∑ j : Fin 2, C i j,
      HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
    rw [dist_eq_norm]
    calc ‖fderiv ℝ f x - fderiv ℝ f y‖
        ≤ ∑ i : Fin 2, ∑ j : Fin 2, |jacobianMatrix f x i j - jacobianMatrix f y i j| :=
          opNorm_fderiv_sub_le_sum_jacobianMatrix f x y
      _ ≤ ∑ i : Fin 2, ∑ j : Fin 2, (C i j : ℝ) * dist x y ^ (α.toNNReal : ℝ) := by
          refine Finset.sum_le_sum fun i _hi ↦ Finset.sum_le_sum fun j _hj ↦ ?_
          simpa only [Real.dist_eq] using (hC i j).dist_le hx hy
      _ = ((∑ i : Fin 2, ∑ j : Fin 2, C i j : ℝ≥0) : ℝ) * dist x y ^ (α.toNNReal : ℝ) := by
          push_cast
          simp only [Fin.sum_univ_two]
          ring

private lemma dist_le_rpow_of_dist_le_one {x y : E2} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hd : dist x y ≤ 1) :
    dist x y ≤ dist x y ^ (α.toNNReal : ℝ) := by
  rw [Real.coe_toNNReal α hα0.le]
  rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist x y) with hzero | hpos
  · rw [← hzero, Real.zero_rpow hα0.ne']
  · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hd hα1

/-- Every `C²` planar map on an open set `U` is locally of class `C^{1,α}` at every `p ∈ U` for
`0 < α ≤ 1`. -/
theorem isC1AlphaAt_of_contDiffOn_two {f : E2 → E2} {U : Set E2} {p : E2} {α : ℝ}
    (hU : IsOpen U) (hp : p ∈ U) (hα0 : 0 < α) (hα1 : α ≤ 1) (hf : ContDiffOn ℝ 2 f U) :
    IsC1AlphaAt f U p α := by
  have hc1 : ContDiffOn ℝ 1 f U := hf.of_le (by norm_num)
  have hf_at : ContDiffAt ℝ 2 f p := (hf p hp).contDiffAt (hU.mem_nhds hp)
  have hdf_at : ContDiffAt ℝ 1 (fderiv ℝ f) p :=
    hf_at.fderiv_right (m := 1) (by norm_num)
  obtain ⟨K, s, hs_nhds, hK_lip⟩ := hdf_at.exists_lipschitzOnWith
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hs_nhds (hU.mem_nhds hp))
  let r : ℝ := min (r₀ / 2) (1 / 2)
  have hr : 0 < r := lt_min (half_pos hr₀) (by norm_num)
  have hr_lt_r₀ : r < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
  have hball_sub : Metric.ball p r ⊆ s ∩ U :=
    (Metric.ball_subset_ball hr_lt_r₀.le).trans hr₀_sub
  refine ⟨hc1, r, hr, fun x hx ↦ (hball_sub hx).2, K,
    HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  have hxy_lip : dist (fderiv ℝ f x) (fderiv ℝ f y) ≤ (K : ℝ) * dist x y :=
    hK_lip.dist_le_mul x (hball_sub hx).1 y (hball_sub hy).1
  have hd_le_one : dist x y ≤ 1 := by
    have hxp : dist x p < 1 / 2 := (Metric.mem_ball.mp hx).trans_le (min_le_right _ _)
    have hyp : dist y p < 1 / 2 := (Metric.mem_ball.mp hy).trans_le (min_le_right _ _)
    calc dist x y ≤ dist x p + dist p y := dist_triangle x p y
      _ = dist x p + dist y p := by rw [dist_comm p y]
      _ ≤ 1 := by linarith
  exact hxy_lip.trans (mul_le_mul_of_nonneg_left
    (dist_le_rpow_of_dist_le_one hα0 hα1 hd_le_one) K.2)

/-! ### 2. Diagonalizable Repeated Negative Eigenvalue (`J = l • 1`) under `C^{1,α}` -/

private lemma toEuclideanCLM_smul_one_apply (l : ℝ) (v : E2) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (l • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v = l • v := by
  ext i
  rw [Matrix.toEuclideanCLM_apply_apply]
  fin_cases i <;> simp [Fin.sum_univ_two]

private lemma inner_toEuclideanCLM_smul_one (l : ℝ) (v : E2) :
    inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (l • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v) =
      l * ‖v‖ ^ 2 := by
  rw [toEuclideanCLM_smul_one_apply, real_inner_smul_right, real_inner_self_eq_norm_sq]

private lemma det_smul_one_fin_two (l : ℝ) :
    (l • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = l ^ 2 := by
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]

private lemma two_mul_inner_scalar_rem_le {g : E2 → E2} {l α c d M : ℝ}
    (hα : 0 < α) (hM : 0 < M) (hd_le_c : d ≤ c) (hd_small : M * d ^ α ≤ (-l) / 2)
    (hrem : ∀ u ∈ Metric.ball (0 : E2) c,
      ‖g u - Matrix.toEuclideanCLM (𝕜 := ℝ) (l • (1 : Matrix (Fin 2) (Fin 2) ℝ)) u‖ ≤
        M * ‖u‖ ^ (1 + α))
    {u : E2} (hu : ‖u‖ < d) :
    2 * inner ℝ u (g u) ≤ -(-l) * ‖u‖ ^ 2 := by
  let L : E2 →L[ℝ] E2 := Matrix.toEuclideanCLM (𝕜 := ℝ) (l • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  have hu_c : u ∈ Metric.ball (0 : E2) c := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hu.trans_le hd_le_c
  have hsplit : inner ℝ u (g u) = l * ‖u‖ ^ 2 + inner ℝ u (g u - L u) := by
    rw [← inner_toEuclideanCLM_smul_one l u]
    change inner ℝ u (g u) = inner ℝ u (L u) + inner ℝ u (g u - L u)
    rw [← inner_add_right, add_sub_cancel]
  have hrpow_split : ‖u‖ ^ (1 + α) = ‖u‖ * ‖u‖ ^ α := by
    rw [Real.rpow_add' (norm_nonneg u) (by positivity), Real.rpow_one]
  have hrem_u : ‖g u - L u‖ ≤ M * (‖u‖ * ‖u‖ ^ α) := by
    rw [← hrpow_split]
    exact hrem u hu_c
  have hpow_le : ‖u‖ ^ α ≤ d ^ α := Real.rpow_le_rpow (norm_nonneg u) hu.le hα.le
  have hcs : inner ℝ u (g u - L u) ≤ ((-l) / 2) * ‖u‖ ^ 2 := by
    calc inner ℝ u (g u - L u)
        ≤ ‖u‖ * ‖g u - L u‖ := real_inner_le_norm _ _
      _ ≤ ‖u‖ * (M * (‖u‖ * ‖u‖ ^ α)) := mul_le_mul_of_nonneg_left hrem_u (norm_nonneg u)
      _ = (M * ‖u‖ ^ α) * ‖u‖ ^ 2 := by ring
      _ ≤ (M * d ^ α) * ‖u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hM.le) (sq_nonneg _)
      _ ≤ ((-l) / 2) * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hd_small (sq_nonneg _)
  linarith

private lemma norm_traj_le_mul_exp_of_scalar_c1Alpha {g : E2 → E2} {V : Set E2}
    {l α c d M : ℝ} {x₀ : E2} {x : ℝ → E2}
    (hl : l < 0) (hα : 0 < α) (hM : 0 < M) (hd_le_c : d ≤ c)
    (hd_small : M * d ^ α ≤ (-l) / 2)
    (hrem : ∀ u ∈ Metric.ball (0 : E2) c,
      ‖g u - Matrix.toEuclideanCLM (𝕜 := ℝ) (l • (1 : Matrix (Fin 2) (Fin 2) ℝ)) u‖ ≤
        M * ‖u‖ ^ (1 + α))
    (hx₀_ball : x₀ ∈ Metric.ball (0 : E2) d) (hx₀_ne : x₀ ≠ 0)
    (hx : ODE.IsGlobalForwardODESol g V x₀ x) :
    ∀ t ≥ 0, ‖x t‖ ≤ ‖x₀‖ ∧ ‖x t‖ ≤ ‖x₀‖ * Real.exp (-((-l) / 2) * t) := by
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀_ne
  have hx₀_lt_d : ‖x₀‖ < d := by simpa [Metric.mem_ball, dist_zero_right] using hx₀_ball
  intro t ht
  have hbar := ODE.le_of_hasDerivWithinAt_le_neg_below_barrier
    (V := fun s ↦ ‖x s‖ ^ 2) (V' := fun s ↦ 2 * inner ℝ (x s) (g (x s)))
    (a := 0) (B := ‖x₀‖ ^ 2) (μ := -l)
    (neg_pos.mpr hl) (pow_pos hx₀_pos 2) (hx.continuousOn.norm.fun_pow 2)
    (fun s hs ↦ ODE.hasDerivWithinAt_norm_sq (hx.hasDerivWithinAt_Ici hs))
    (by rw [hx.apply_zero])
    (fun s _hs hWs ↦ by
      have hxs_le : ‖x s‖ ≤ ‖x₀‖ := by
        have hsqrt := Real.sqrt_le_sqrt hWs
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt
      exact two_mul_inner_scalar_rem_le hα hM hd_le_c hd_small hrem (hxs_le.trans_lt hx₀_lt_d))
    ht
  rw [hx.apply_zero, sub_zero] at hbar
  refine ⟨?_, ?_⟩
  · have hsqrt := Real.sqrt_le_sqrt hbar.1
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt
  · have hexp_sq : ‖x₀‖ ^ 2 * Real.exp (-(-l) * t) =
        (‖x₀‖ * Real.exp (-((-l) / 2) * t)) ^ 2 := by
      rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
      congr 1
      ring
    rw [hexp_sq] at hbar
    have hsqrt := Real.sqrt_le_sqrt hbar.2
    rwa [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))] at hsqrt

private lemma abs_angleDeriv_le_exp_of_scalar_c1Alpha {g : E2 → E2} {V : Set E2}
    {l α c M k : ℝ} {x₀ : E2} {x : ℝ → E2} {θ : ℝ → ℝ}
    (hα : 0 < α) (hM : 0 < M)
    (hrem : ∀ u ∈ Metric.ball (0 : E2) c,
      ‖g u - Matrix.toEuclideanCLM (𝕜 := ℝ) (l • (1 : Matrix (Fin 2) (Fin 2) ℝ)) u‖ ≤
        M * ‖u‖ ^ (1 + α))
    (hx : ODE.IsGlobalForwardODESol g V x₀ x)
    (hx_ne : ∀ t ≥ 0, x t ≠ 0)
    (hx_ball : ∀ t ≥ 0, x t ∈ Metric.ball (0 : E2) c)
    (hx_exp : ∀ t ≥ 0, ‖x t‖ ≤ ‖x₀‖ * Real.exp (-k * t))
    (hθ : IsAngleLiftOn x θ (Set.Ici 0)) {t : ℝ} (ht : 0 < t) :
    ∃ dθ : ℝ, HasDerivAt θ dθ t ∧
      |dθ| ≤ (M * ‖x₀‖ ^ α) * Real.exp (-(α * k) * t) := by
  let L : E2 →L[ℝ] E2 := Matrix.toEuclideanCLM (𝕜 := ℝ) (l • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  let rem : E2 → E2 := fun u ↦ g u - L u
  let dθ : ℝ := (x t 0 * g (x t) 1 - x t 1 * g (x t) 0) / ‖x t‖ ^ 2
  have hd : HasDerivAt θ dθ t := by
    simpa only [e2EquivComplex_apply_re, e2EquivComplex_apply_im, dθ] using
      hasDerivAt_isAngleLiftOn (γ' := fun s ↦ g (x s)) hθ ht (hx.hasDerivAt ht)
  refine ⟨dθ, hd, ?_⟩
  have hnx_pos : 0 < ‖x t‖ := norm_pos_iff.mpr (hx_ne t ht.le)
  have hcross_eq : x t 0 * g (x t) 1 - x t 1 * g (x t) 0 =
      x t 0 * rem (x t) 1 - x t 1 * rem (x t) 0 := by
    have hg_eq : ∀ i : Fin 2, g (x t) i = l * x t i + rem (x t) i := fun i ↦ by
      have hLi : L (x t) i = l * x t i := by
        change (Matrix.toEuclideanCLM (𝕜 := ℝ) (l • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (x t)) i = _
        rw [toEuclideanCLM_smul_one_apply, PiLp.smul_apply, smul_eq_mul]
      dsimp [rem]
      linarith
    rw [hg_eq 0, hg_eq 1]
    ring
  have hdθ_le_rem : |dθ| ≤ ‖rem (x t)‖ / ‖x t‖ := by
    dsimp [dθ]
    rw [hcross_eq, abs_div, abs_of_pos (pow_pos hnx_pos 2)]
    calc |x t 0 * rem (x t) 1 - x t 1 * rem (x t) 0| / ‖x t‖ ^ 2
        ≤ (‖x t‖ * ‖rem (x t)‖) / ‖x t‖ ^ 2 :=
          div_le_div_of_nonneg_right (abs_cross_le_mul_norm (x t) (rem (x t))) (by positivity)
      _ = ‖rem (x t)‖ / ‖x t‖ := by
          rw [sq, mul_div_mul_left _ _ hnx_pos.ne']
  have hrem_div : ‖rem (x t)‖ / ‖x t‖ ≤ M * ‖x t‖ ^ α := by
    have h1 : ‖rem (x t)‖ ≤ M * (‖x t‖ * ‖x t‖ ^ α) := by
      have hrp : ‖x t‖ ^ (1 + α) = ‖x t‖ * ‖x t‖ ^ α := by
        rw [Real.rpow_add' (norm_nonneg _) (by positivity), Real.rpow_one]
      rw [← hrp]
      exact hrem (x t) (hx_ball t ht.le)
    exact (div_le_iff₀ hnx_pos).mpr (by linarith)
  have hrpow_exp : ‖x t‖ ^ α ≤ ‖x₀‖ ^ α * Real.exp (-(α * k) * t) := by
    calc ‖x t‖ ^ α
        ≤ (‖x₀‖ * Real.exp (-k * t)) ^ α :=
          Real.rpow_le_rpow (norm_nonneg _) (hx_exp t ht.le) hα.le
      _ = ‖x₀‖ ^ α * (Real.exp (-k * t)) ^ α :=
          Real.mul_rpow (norm_nonneg x₀) (Real.exp_nonneg _)
      _ = ‖x₀‖ ^ α * Real.exp (-(α * k) * t) := by
          rw [← Real.exp_mul]
          congr 2
          ring
  exact (hdθ_le_rem.trans hrem_div).trans
    ((mul_le_mul_of_nonneg_left hrpow_exp hM.le).trans_eq (mul_assoc _ _ _).symm)

private lemma abs_sub_le_of_abs_hasDerivAt_le_exp_neg {θ : ℝ → ℝ} {K μ : ℝ}
    (hK : 0 ≤ K) (hμ : 0 < μ) (hθ_cont : ContinuousOn θ (Set.Ici 0))
    (hθ_deriv : ∀ t > 0, ∃ dθ : ℝ, HasDerivAt θ dθ t ∧ |dθ| ≤ K * Real.exp (-μ * t)) :
    ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → |θ t - θ s| ≤ (K / μ) * Real.exp (-μ * s) := by
  let Φ : ℝ → ℝ := fun τ ↦ -(K / μ) * Real.exp (-μ * τ)
  have hΦ_deriv : ∀ τ : ℝ, HasDerivAt Φ (K * Real.exp (-μ * τ)) τ := fun τ ↦ by
    have hd1 : HasDerivAt (fun u : ℝ ↦ -μ * u) (-μ) τ := by
      simpa only [mul_one] using (hasDerivAt_id' τ).const_mul (-μ)
    have hd2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-μ * u)) (Real.exp (-μ * τ) * (-μ)) τ :=
      hd1.exp
    refine (hd2.const_mul (-(K / μ))).congr_deriv ?_
    field_simp [hμ.ne']
  have hΦ_cont : ContinuousOn Φ (Set.Ici 0) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      |>.continuousOn
  have hmono_sub : MonotoneOn (fun τ ↦ Φ τ - θ τ) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (hΦ_cont.sub hθ_cont) ?_ ?_
    · rw [interior_Ici]
      intro τ hτ
      obtain ⟨dθ, hdθ, _hbd⟩ := hθ_deriv τ hτ
      exact ((hΦ_deriv τ).fun_sub hdθ).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro τ hτ
      obtain ⟨dθ, hdθ, hbd⟩ := hθ_deriv τ hτ
      rw [((hΦ_deriv τ).fun_sub hdθ).deriv]
      linarith [(abs_le.mp hbd).2]
  have hmono_add : MonotoneOn (fun τ ↦ Φ τ + θ τ) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (hΦ_cont.add hθ_cont) ?_ ?_
    · rw [interior_Ici]
      intro τ hτ
      obtain ⟨dθ, hdθ, _hbd⟩ := hθ_deriv τ hτ
      exact ((hΦ_deriv τ).fun_add hdθ).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro τ hτ
      obtain ⟨dθ, hdθ, hbd⟩ := hθ_deriv τ hτ
      rw [((hΦ_deriv τ).fun_add hdθ).deriv]
      linarith [(abs_le.mp hbd).1]
  intro s t hs hst
  have ht0 : 0 ≤ t := hs.trans hst
  have h1 : Φ s - θ s ≤ Φ t - θ t := hmono_sub hs ht0 hst
  have h2 : Φ s + θ s ≤ Φ t + θ t := hmono_add hs ht0 hst
  have habs : |θ t - θ s| ≤ Φ t - Φ s := abs_le.mpr ⟨by linarith, by linarith⟩
  have hΦ_diff : Φ t - Φ s ≤ (K / μ) * Real.exp (-μ * s) := by
    dsimp [Φ]
    have hpos : 0 ≤ (K / μ) * Real.exp (-μ * t) :=
      mul_nonneg (div_nonneg hK hμ.le) (Real.exp_nonneg _)
    linarith
  exact habs.trans hΦ_diff

private lemma exists_tendsto_of_abs_hasDerivAt_le_exp_neg {θ : ℝ → ℝ} {K μ : ℝ}
    (hK : 0 ≤ K) (hμ : 0 < μ) (hθ_cont : ContinuousOn θ (Set.Ici 0))
    (hθ_deriv : ∀ t > 0, ∃ dθ : ℝ, HasDerivAt θ dθ t ∧ |dθ| ≤ K * Real.exp (-μ * t)) :
    ∃ θstar : ℝ, Filter.Tendsto θ Filter.atTop (𝓝 θstar) ∧
      ∀ t ≥ 0, |θstar - θ t| ≤ (K / μ) * Real.exp (-μ * t) := by
  have htail : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → |θ t - θ s| ≤ (K / μ) * Real.exp (-μ * s) :=
    abs_sub_le_of_abs_hasDerivAt_le_exp_neg hK hμ hθ_cont hθ_deriv
  have hexp_zero : Filter.Tendsto (fun s : ℝ ↦ (K / μ) * Real.exp (-μ * s))
      Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero, neg_mul] using
      tendsto_const_nhds.mul
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hμ))
  have hcauchy : CauchySeq θ := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hexp_zero ε hε
    let N : ℝ := max N₀ 0
    have hN_nonneg : 0 ≤ N := le_max_right N₀ 0
    have hN_small : (K / μ) * Real.exp (-μ * N) < ε := by
      have hdist := hN₀ N (le_max_left N₀ 0)
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (div_nonneg hK hμ.le) (Real.exp_nonneg _))] at hdist
      exact hdist
    refine ⟨N, fun t ht ↦ ?_⟩
    rw [Real.dist_eq]
    exact (htail hN_nonneg ht).trans_lt hN_small
  obtain ⟨θstar, hθstar⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨θstar, hθstar, fun t ht ↦ ?_⟩
  have hlim_abs : Filter.Tendsto (fun s ↦ |θ s - θ t|) Filter.atTop (𝓝 |θstar - θ t|) :=
    (hθstar.sub tendsto_const_nhds).abs
  exact le_of_tendsto hlim_abs (by
    filter_upwards [Filter.eventually_ge_atTop t] with s hs
    exact htail ht hs)

/-- If a planar vector field `g` is of class `C^{1,α}` (`α > 0`) near the equilibrium `0 ∈ V` and
its linearization at `0` is a negative scalar multiple `l • 1` (`l < 0`) of the identity matrix,
then `0` is an attracting node of `g` on `V`. -/
theorem isAttractingNode_of_c1Alpha_scalar_neg {g : E2 → E2} {V : Set E2} {l α : ℝ}
    (hV : IsOpen V) (h0V : (0 : E2) ∈ V) (hα : 0 < α) (hg_c1a : IsC1AlphaAt g V 0 α)
    (hg0 : g 0 = 0)
    (hg' : HasFDerivAt g (Matrix.toEuclideanCLM (𝕜 := ℝ) (l • (1 : Matrix (Fin 2) (Fin 2) ℝ))) 0)
    (hl : l < 0) :
    IsAttractingNode g V 0 := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := l • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let L : E2 →L[ℝ] E2 := Matrix.toEuclideanCLM (𝕜 := ℝ) D
  have hinner : ∀ v : E2, inner ℝ v (L v) ≤ -(-l) * ‖v‖ ^ 2 := fun v ↦ by
    rw [inner_toEuclideanCLM_smul_one, neg_neg]
  have hattr : IsAttractingEquilibrium g V 0 :=
    isAttractingEquilibrium_of_inner_le hV h0V hg_c1a.1 hg0 hg' (neg_pos.mpr hl) hinner
  refine ⟨hattr, ?_⟩
  rcases hattr with ⟨_h0V', _hg0', _hstab, r_attr, hr_attr, hr_attr_sub, hglobal⟩
  obtain ⟨c, hc, M, hM, _hc_sub, hrem_raw⟩ :=
    exists_norm_remainder_le_rpow_of_isC1AlphaAt hα hg_c1a
  have hrem : ∀ u ∈ Metric.ball (0 : E2) c, ‖g u - L u‖ ≤ M * ‖u‖ ^ (1 + α) := fun u hu ↦ by
    simpa only [zero_add, hg0, sub_zero, hg'.fderiv] using hrem_raw u hu
  let k : ℝ := (-l) / 2
  have hk : 0 < k := half_pos (neg_pos.mpr hl)
  let d₁ : ℝ := (k / M) ^ (1 / α)
  have hd₁_pos : 0 < d₁ := Real.rpow_pos_of_pos (div_pos hk hM) (1 / α)
  let d : ℝ := min (min r_attr c) d₁
  have hd : 0 < d := lt_min (lt_min hr_attr hc) hd₁_pos
  have hd_le_rattr : d ≤ r_attr := (min_le_left _ _).trans (min_le_left _ _)
  have hd_le_c : d ≤ c := (min_le_left _ _).trans (min_le_right _ _)
  have hd_small : M * d ^ α ≤ k := by
    have hd_le_d₁ : d ≤ d₁ := min_le_right _ _
    have hd₁_pow : d₁ ^ α = k / M := by
      dsimp [d₁]
      rw [← Real.rpow_mul (div_pos hk hM).le, one_div_mul_cancel hα.ne', Real.rpow_one]
    calc M * d ^ α
        ≤ M * d₁ ^ α := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd.le hd_le_d₁ hα.le) hM.le
      _ = M * (k / M) := by rw [hd₁_pow]
      _ = k := mul_div_cancel₀ k hM.ne'
  refine ⟨d, hd, (Metric.ball_subset_ball hd_le_rattr).trans hr_attr_sub,
    fun x₀ hx₀ hx₀_ne x hx ↦ ?_⟩
  have hx₀_attr : x₀ ∈ Metric.ball (0 : E2) r_attr := Metric.ball_subset_ball hd_le_rattr hx₀
  obtain ⟨hx_tend, hne_all⟩ := (hglobal x₀ hx₀_attr).2 x hx
  have hx_ne : ∀ t ≥ 0, x t ≠ 0 := fun t ht ↦ (hne_all hx₀_ne t ht).1
  have hx_decay := norm_traj_le_mul_exp_of_scalar_c1Alpha hl hα hM hd_le_c hd_small hrem
    hx₀ hx₀_ne hx
  have hx₀_lt_d : ‖x₀‖ < d := by simpa [Metric.mem_ball, dist_zero_right] using hx₀
  have hx_ball_c : ∀ t ≥ 0, x t ∈ Metric.ball (0 : E2) c := fun t ht ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    exact ((hx_decay t ht).1.trans_lt hx₀_lt_d).trans_le hd_le_c
  obtain ⟨θ, hθ⟩ := exists_isAngleLiftOn_Ici hx.continuousOn hx_ne
  have hθ_deriv : ∀ t > 0, ∃ dθ : ℝ,
      HasDerivAt θ dθ t ∧ |dθ| ≤ (M * ‖x₀‖ ^ α) * Real.exp (-(α * k) * t) :=
    fun t ht ↦ abs_angleDeriv_le_exp_of_scalar_c1Alpha hα hM hrem hx hx_ne hx_ball_c
      (fun s hs ↦ (hx_decay s hs).2) hθ ht
  have hK_nn : 0 ≤ M * ‖x₀‖ ^ α := mul_nonneg hM.le (Real.rpow_nonneg (norm_nonneg x₀) α)
  obtain ⟨θstar, hθ_tend, _hθ_rate⟩ :=
    exists_tendsto_of_abs_hasDerivAt_le_exp_neg hK_nn (mul_pos hα hk) hθ.continuousOn hθ_deriv
  have hD_det : D.det ≠ 0 := by
    dsimp [D]
    rw [det_smul_one_fin_two]
    exact pow_ne_zero 2 hl.ne
  exact exists_unitDir_tendsto_of_fderiv_inv hD_det hg0 hg' hx_tend hx_ne hθ hθ_tend

end Papers.arxiv_2503_04109

end
