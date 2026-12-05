module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Eshima, Luc Deike, Howard A. Stone,
   "Similarity Solutions of Shock Formation for First-order Strictly Hyperbolic Systems",
   arXiv:2511.00672, https://arxiv.org/abs/2511.00672. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2511_00672.BurgersProfile
public import Papers.arxiv_2511_00672.SpectralStructure

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Shock-Frame Expansion and Asymptotic Matching

Formalization of the quadratic Taylor remainder bound, next-order shock-frame expansion,
left-eigenvector reduction, gauge shift, Burgers rescaling, and asymptotic matching of Eshima,
Deike, and Stone (`arXiv:2511.00672`, Sections 4.2–4.3).

## Main declarations

* `quadraticFluxVector`, `exists_quadratic_taylor_remainder_bound`, `IsNextOrderAdvecPDE`,
  `shockFrameChange`, `IsNextOrderShockFramePDE`, `isNextOrderShockFramePDE_iff`,
  `expansionAnsatz`, `IsSubstitutedExpansion`, `IsSimplifiedSubstitutedExpansion`,
  `substitutedExpansion_dotProduct_leftEigVec`, `similarityConstantC1`, `similarityConstant`,
  `not_preserves_leading_printed_gauge`, `repaired_gauge_shift`, `IsBeforeScalingBurgers`,
  `beforeScalingBurgers_of_simplified`, `isBeforeScalingBurgers_iff_shockFrame`,
  `scaledBurgersG`, `contDiffOn_scaledBurgersG`, `scaledBurgersG_solves_beforeScalingBurgers`,
  `tendsto_scaledBurgersG_nhdsGT_zero`, `scaledBurgersG_eventually_bounded_nhdsGT_zero`,
  `h_bounded_of_matching`, `h_bounded_of_matching_scaledBurgers`, `IsPrintedL236`,
  `IsRepairedL236`, `printedIntegratedLHS`, `repairedIntegratedLHS`,
  `not_printed_L236_of_burgers`, `not_printed_L241_of_burgers`,
  `substituted_after_beforeScaling_repaired`, `integrated_qi_eq_repaired`,
  `exists_nonzero_q_of_single_offset`, `q_eq_zero_of_two_offsets`.

## Source correspondence

* `main.tex`, Section 4.2 (`subsec:higher_exp`,
  `eq:nord_exp`–`eq:before_scaling_burgers`, `eq:c`).
* `main.tex`, Section 4.3 (`subsec:matching`, `eq:alg_eq`,
  `eq:g_bounded`, `eq:h_bounded`, `eq:integrated_qi_eq`).

## Formalization Notes

* `main.tex` line 197 (`subsec:higher_exp`): printed gauge shift omits `τ^(α - 1)` in `g`
  (`not_preserves_leading_printed_gauge`, `repaired_gauge_shift`).
* `main.tex` lines 236, 241 (`subsec:matching`): printed `- c₂ e_i g ∂g/∂x̄` and `- c₂ e_i g² / 2`
  have wrong sign instead of `+` (`not_printed_L236_of_burgers`, `not_printed_L241_of_burgers`,
  `substituted_after_beforeScaling_repaired`, `integrated_qi_eq_repaired`).
* `main.tex` line 244 (`subsec:matching`): single-offset matching leaves `G_i(τ)` free
  (`exists_nonzero_q_of_single_offset`); two offsets force `q = 0` (`q_eq_zero_of_two_offsets`).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped Matrix ContDiff

namespace Papers.arxiv_2511_00672

private lemma hasDerivAt_pi_apply {N : ℕ} {f : ℝ → Fin N → ℝ} {f' : Fin N → ℝ} {a : ℝ}
    (hf : HasDerivAt f f' a) (i : Fin N) :
    HasDerivAt (fun s ↦ f s i) (f' i) a := hasDerivAt_pi.mp hf i

private lemma deriv_pi_apply {N : ℕ} {f : ℝ → Fin N → ℝ} {a : ℝ} (hf : DifferentiableAt ℝ f a)
    (i : Fin N) : deriv f a i = deriv (fun s ↦ f s i) a :=
  (hasDerivAt_pi_apply hf.hasDerivAt i).deriv.symm

private lemma hasDerivAt_mulVec_const {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {f : ℝ → Fin N → ℝ} {f' : Fin N → ℝ} {a : ℝ} (hf : HasDerivAt f f' a) :
    HasDerivAt (fun s ↦ A *ᵥ f s) (A *ᵥ f') a := by
  rw [hasDerivAt_pi]; intro i; simpa only [Matrix.mulVec, dotProduct] using
    HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_pi_apply hf j).const_mul (A i j)

private lemma hasDerivAt_comp₂ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {f' : (ℝ × ℝ) →L[ℝ] E} {dx dy a : ℝ} {γ₁ γ₂ : ℝ → ℝ} (hf : HasFDerivAt f f'
      (γ₁ a, γ₂ a)) (h1 : HasDerivAt γ₁ dx a) (h2 : HasDerivAt γ₂ dy a) :
    HasDerivAt (fun t ↦ f (γ₁ t, γ₂ t)) (f' (dx, dy)) a := hf.comp_hasDerivAt a (h1.prodMk h2)

private lemma fderiv_entry_eq_sum_matDerivEntry {N : ℕ} (M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (fStar v : Fin N → ℝ) (i j : Fin N) :
    fderiv ℝ (fun u ↦ M u i j) fStar v = ∑ k : Fin N, matDerivEntry M fStar i j k * v k := by
  conv_lhs => rw [show v = ∑ k : Fin N, v k • Pi.single k (1 : ℝ) by
    ext m; simp [Finset.sum_apply, Pi.single_apply], map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul, matDerivEntry_apply, mul_comm]

/-! ### 1. Quadratic Taylor remainder and next-order shock-frame PDE -/

section QuadraticTaylorAndNextOrder

/-- Quadratic state-flux vector `(i ↦ ∑ j, ∑ k, M_{ij,k}(f_*) v_k w_j)`. -/
def quadraticFluxVector {N : ℕ} (M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (fStar v w : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ ∑ j : Fin N, ∑ k : Fin N, matDerivEntry M fStar i j k * v k * w j

/-- Definitional expansion of `quadraticFluxVector`. -/
theorem quadraticFluxVector_def {N : ℕ} (M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (fStar v w : Fin N → ℝ) : quadraticFluxVector M fStar v w = fun i ↦
      ∑ j : Fin N, ∑ k : Fin N, matDerivEntry M fStar i j k * v k * w j := rfl

/-- Component evaluation for `quadraticFluxVector`. -/
@[simp, grind =] theorem quadraticFluxVector_apply {N : ℕ}
    (M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ) (fStar v w : Fin N → ℝ) (i : Fin N) :
    quadraticFluxVector M fStar v w i = ∑ j : Fin N, ∑ k : Fin N,
      matDerivEntry M fStar i j k * v k * w j := rfl

/-- Left scalar homogeneity of `quadraticFluxVector`. -/
theorem quadraticFluxVector_smul_left {N : ℕ} (M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (fStar : Fin N → ℝ) (a : ℝ) (v w : Fin N → ℝ) : quadraticFluxVector M fStar (a • v) w =
      a • quadraticFluxVector M fStar v w := by
  ext i; simp only [quadraticFluxVector_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Right scalar homogeneity of `quadraticFluxVector`. -/
theorem quadraticFluxVector_smul_right {N : ℕ} (M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (fStar v : Fin N → ℝ) (b : ℝ) (w : Fin N → ℝ) : quadraticFluxVector M fStar v (b • w) =
      b • quadraticFluxVector M fStar v w := by
  ext i; simp only [quadraticFluxVector_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Left additivity of `quadraticFluxVector`. -/
theorem quadraticFluxVector_add_left {N : ℕ} (M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (fStar v₁ v₂ w : Fin N → ℝ) : quadraticFluxVector M fStar (v₁ + v₂) w =
      quadraticFluxVector M fStar v₁ w + quadraticFluxVector M fStar v₂ w := by
  ext i; simp only [quadraticFluxVector_apply, Pi.add_apply, ← Finset.sum_add_distrib]; exact
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Right additivity of `quadraticFluxVector`. -/
theorem quadraticFluxVector_add_right {N : ℕ} (M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (fStar v w₁ w₂ : Fin N → ℝ) : quadraticFluxVector M fStar v (w₁ + w₂) =
      quadraticFluxVector M fStar v w₁ + quadraticFluxVector M fStar v w₂ := by
  ext i; simp only [quadraticFluxVector_apply, Pi.add_apply, ← Finset.sum_add_distrib]; exact
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Left zero identity for `quadraticFluxVector`. -/
@[simp] theorem quadraticFluxVector_zero_left {N : ℕ} (M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (fStar w : Fin N → ℝ) : quadraticFluxVector M fStar 0 w = 0 := by ext i; simp

/-- Right zero identity for `quadraticFluxVector`. -/
@[simp] theorem quadraticFluxVector_zero_right {N : ℕ} (M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (fStar v : Fin N → ℝ) : quadraticFluxVector M fStar v 0 = 0 := by ext i; simp

private lemma entry_taylor_remainder_bound_single {N : ℕ} {g : (Fin N → ℝ) → ℝ}
    {fStar : Fin N → ℝ} (hg : ContDiffAt ℝ 2 g fStar) : ∃ r C, 0 < r ∧ 0 ≤ C ∧
      ∀ v : Fin N → ℝ, ‖v‖ < r → |g (fStar + v) - g fStar - fderiv ℝ g fStar v| ≤ C * ‖v‖ ^ 2 := by
  have hg1 := hg.fderiv_right (m := 1) (by decide : ((1 : ℕ∞) : WithTop ℕ∞) + 1 ≤ 2)
  have hg2 := (hg1.fderiv_right (m := 0) (by decide : ((0 : ℕ∞) : WithTop ℕ∞) + 1 ≤ 1)).continuousAt
  let K := ‖fderiv ℝ (fderiv ℝ g) fStar‖ + 1
  have hK : ∀ᶠ z in 𝓝 fStar, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ K := (hg2.norm.tendsto.eventually
    (Iio_mem_nhds (by linarith : ‖fderiv ℝ (fderiv ℝ g) fStar‖ < K))).mono fun _ hz ↦ hz.le
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (((hg.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by simp)).and
      (((hg1.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by simp)).and hK))
  refine ⟨r, K, hr, by positivity, fun v hv ↦ ?_⟩
  have hlip : ∀ z ∈ Metric.ball fStar r, ‖fderiv ℝ g z - fderiv ℝ g fStar‖ ≤ K * ‖z - fStar‖ :=
    fun z hz ↦ by
      simpa [dist_eq_norm] using (convex_ball fStar r).norm_image_sub_le_of_norm_fderiv_le
        (fun u hu ↦ (hball u hu).2.1) (fun u hu ↦ (hball u hu).2.2) (Metric.mem_ball_self hr) hz
  let h : (Fin N → ℝ) → ℝ := fun u ↦ g u - g fStar - fderiv ℝ g fStar (u - fStar)
  have hseg : ∀ z ∈ segment ℝ fStar (fStar + v), z ∈ Metric.ball fStar r ∧ ‖z - fStar‖ ≤ ‖v‖ := by
    intro z hz; rw [segment_eq_image'] at hz; obtain ⟨t, ht, rfl⟩ := hz
    have hnorm : ‖fStar + t • (fStar + v - fStar) - fStar‖ = t * ‖v‖ := by
      rw [add_sub_cancel_left, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    rw [Metric.mem_ball, dist_eq_norm, hnorm]
    exact ⟨lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg v) ht.2) hv,
      mul_le_of_le_one_left (norm_nonneg v) ht.2⟩
  have hh : ∀ z ∈ segment ℝ fStar (fStar + v),
      HasFDerivAt h (fderiv ℝ g z - fderiv ℝ g fStar) z := fun z hz ↦ by
    have hlin : HasFDerivAt (fun u ↦ fderiv ℝ g fStar (u - fStar)) (fderiv ℝ g fStar) z := by
      simpa [Function.comp_def] using
        (fderiv ℝ g fStar).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const fStar)
    exact ((hball z (hseg z hz).1).1.hasFDerivAt.sub_const _).sub hlin
  have hbd := (convex_segment fStar (fStar + v)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ (hh z hz).differentiableAt)
    (fun z hz ↦ by
      rw [(hh z hz).fderiv]
      exact (hlip z (hseg z hz).1).trans (mul_le_mul_of_nonneg_left (hseg z hz).2 (by positivity)))
    (left_mem_segment ℝ fStar (fStar + v)) (right_mem_segment ℝ fStar (fStar + v))
  rw [show h (fStar + v) = g (fStar + v) - g fStar - fderiv ℝ g fStar v by simp [h],
    show h fStar = 0 by simp [h], sub_zero, add_sub_cancel_left, Real.norm_eq_abs] at hbd
  nlinarith [sq (‖v‖)]

/-- Second-order Taylor remainder estimate for `M` around `fStar` when each entry is `C²`. -/
theorem exists_quadratic_taylor_remainder_bound {N : ℕ}
    {M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ} {fStar : Fin N → ℝ}
    (hM : ∀ i j : Fin N, ContDiffAt ℝ 2 (fun v ↦ M v i j) fStar) :
    ∃ r C, 0 < r ∧ 0 ≤ C ∧ ∀ v w : Fin N → ℝ, ‖v‖ < r →
      ‖(M (fStar + v) - M fStar) *ᵥ w - quadraticFluxVector M fStar v w‖ ≤ C * ‖v‖ ^ 2 * ‖w‖ := by
  classical
  have hentry : ∀ p : Fin N × Fin N, ∃ rc : ℝ × ℝ, 0 < rc.1 ∧ 0 ≤ rc.2 ∧
      ∀ v : Fin N → ℝ, ‖v‖ < rc.1 → |M (fStar + v) p.1 p.2 - M fStar p.1 p.2 -
        fderiv ℝ (fun u ↦ M u p.1 p.2) fStar v| ≤ rc.2 * ‖v‖ ^ 2 := fun p ↦ by
    obtain ⟨r, C, hr, hC, hb⟩ := entry_taylor_remainder_bound_single (hM p.1 p.2)
    exact ⟨(r, C), hr, hC, hb⟩
  choose rc hrc using hentry
  by_cases hne : (Finset.univ : Finset (Fin N × Fin N)).Nonempty
  · let r := Finset.univ.inf' hne fun p ↦ (rc p).1; let C := ∑ p : Fin N × Fin N, (rc p).2
    have hC : 0 ≤ C := Finset.sum_nonneg fun p _ ↦ (hrc p).2.1
    refine ⟨r, C, (Finset.lt_inf'_iff hne).mpr fun p _ ↦ (hrc p).1, hC, fun v w hv ↦ ?_⟩
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hC (sq_nonneg ‖v‖)) (norm_nonneg w))]
    intro i; rw [Pi.sub_apply, Matrix.mulVec, dotProduct, quadraticFluxVector_apply,
      Real.norm_eq_abs, show (∑ j : Fin N, (M (fStar + v) - M fStar) i j * w j) -
        ∑ j : Fin N, ∑ k : Fin N, matDerivEntry M fStar i j k * v k * w j = ∑ j : Fin N,
        (M (fStar + v) i j - M fStar i j - fderiv ℝ (fun u ↦ M u i j) fStar v) * w j by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [fderiv_entry_eq_sum_matDerivEntry M fStar v i j, Matrix.sub_apply, ← Finset.sum_mul]
      ring]
    calc |∑ j : Fin N, (M (fStar + v) i j - M fStar i j - fderiv ℝ (fun u ↦ M u i j) fStar v) * w j|
        ≤ ∑ j : Fin N, ((rc (i, j)).2 * ‖v‖ ^ 2) * ‖w‖ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [abs_mul]
          exact mul_le_mul ((hrc (i, j)).2.2 v
            (lt_of_lt_of_le hv (Finset.inf'_le _ (Finset.mem_univ (i, j)))))
            (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm w j) (abs_nonneg _)
            (mul_nonneg (hrc (i, j)).2.1 (sq_nonneg ‖v‖))
      _ ≤ C * ‖v‖ ^ 2 * ‖w‖ := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]; gcongr
          simpa [C, Fintype.sum_prod_type] using Finset.single_le_sum
            (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦ (hrc (i', j)).2.1) (Finset.mem_univ i)
  · exact ⟨1, 0, zero_lt_one, le_rfl, fun v w _ ↦ (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      fun i ↦ False.elim (hne ⟨(i, i), Finset.mem_univ _⟩)⟩

/-- Next-order shock-centered hyperbolic PDE in `(x', τ)` coordinates. -/
def IsNextOrderAdvecPDE {N : ℕ} (M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ) (fStar : Fin N → ℝ)
    (U' : Set (ℝ × ℝ)) (f' : ℝ × ℝ → Fin N → ℝ) : Prop :=
  ∀ p ∈ U', DifferentiableAt ℝ (fun y ↦ f' (y, p.2)) p.1 ∧ DifferentiableAt ℝ (fun s ↦ f' (p.1, s))
    p.2 ∧ deriv (fun s ↦ f' (p.1, s)) p.2 + M fStar *ᵥ deriv (fun y ↦ f' (y, p.2)) p.1 +
      quadraticFluxVector M fStar (f' p) (deriv (fun y ↦ f' (y, p.2)) p.1) = 0

/-- Definitional unfolding of `IsNextOrderAdvecPDE`. -/
@[grind =] theorem isNextOrderAdvecPDE_iff {N : ℕ} {M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    {fStar : Fin N → ℝ} {U' : Set (ℝ × ℝ)} {f' : ℝ × ℝ → Fin N → ℝ} :
    IsNextOrderAdvecPDE M fStar U' f' ↔ ∀ p ∈ U', DifferentiableAt ℝ (fun y ↦ f' (y, p.2)) p.1 ∧
      DifferentiableAt ℝ (fun s ↦ f' (p.1, s)) p.2 ∧ deriv (fun s ↦ f' (p.1, s)) p.2 +
        M fStar *ᵥ deriv (fun y ↦ f' (y, p.2)) p.1 + quadraticFluxVector M fStar (f' p)
        (deriv (fun y ↦ f' (y, p.2)) p.1) = 0 := Iff.rfl

/-- Domain monotonicity for `IsNextOrderAdvecPDE`. -/
theorem IsNextOrderAdvecPDE.mono {N : ℕ} {M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    {fStar : Fin N → ℝ} {U₁ U₂ : Set (ℝ × ℝ)} {f' : ℝ × ℝ → Fin N → ℝ}
    (h : IsNextOrderAdvecPDE M fStar U₂ f') (hU : U₁ ⊆ U₂) :
    IsNextOrderAdvecPDE M fStar U₁ f' := fun p hp ↦ h p (hU hp)

/-- Shock-frame change of coordinates `x' = xbar + lam * τ`. -/
def shockFrameChange {N : ℕ} (lam : ℝ) (f' : ℝ × ℝ → Fin N → ℝ) (p : ℝ × ℝ) : Fin N → ℝ :=
  f' (p.1 + lam * p.2, p.2)

/-- Evaluation formula for `shockFrameChange`. -/
@[simp, grind =] theorem shockFrameChange_apply {N : ℕ} (lam : ℝ) (f' : ℝ × ℝ → Fin N → ℝ)
    (p : ℝ × ℝ) : shockFrameChange lam f' p = f' (p.1 + lam * p.2, p.2) := rfl

/-- Next-order hyperbolic PDE in shock-frame `(xbar, τ)` coordinates. -/
def IsNextOrderShockFramePDE {N : ℕ} (M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (fStar : Fin N → ℝ) (lam : ℝ) (V : Set (ℝ × ℝ)) (ftilde : ℝ × ℝ → Fin N → ℝ) : Prop :=
  ∀ p ∈ V, DifferentiableAt ℝ (fun y ↦ ftilde (y, p.2)) p.1 ∧ DifferentiableAt ℝ (fun s ↦
    ftilde (p.1, s)) p.2 ∧ deriv (fun s ↦ ftilde (p.1, s)) p.2 + (M fStar - lam • 1) *ᵥ
      deriv (fun y ↦ ftilde (y, p.2)) p.1 + quadraticFluxVector M fStar (ftilde p)
      (deriv (fun y ↦ ftilde (y, p.2)) p.1) = 0

/-- Definitional unfolding of `IsNextOrderShockFramePDE`. -/
@[grind =] theorem isNextOrderShockFramePDE_def {N : ℕ}
    {M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ} {fStar : Fin N → ℝ} {lam : ℝ}
    {V : Set (ℝ × ℝ)} {ftilde : ℝ × ℝ → Fin N → ℝ} :
    IsNextOrderShockFramePDE M fStar lam V ftilde ↔ ∀ p ∈ V, DifferentiableAt ℝ (fun y ↦
      ftilde (y, p.2)) p.1 ∧ DifferentiableAt ℝ (fun s ↦ ftilde (p.1, s)) p.2 ∧
      deriv (fun s ↦ ftilde (p.1, s)) p.2 + (M fStar - lam • 1) *ᵥ
        deriv (fun y ↦ ftilde (y, p.2)) p.1 + quadraticFluxVector M fStar (ftilde p)
        (deriv (fun y ↦ ftilde (y, p.2)) p.1) = 0 := Iff.rfl

/-- Domain monotonicity for `IsNextOrderShockFramePDE`. -/
theorem IsNextOrderShockFramePDE.mono {N : ℕ} {M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    {fStar : Fin N → ℝ} {lam : ℝ} {V₁ V₂ : Set (ℝ × ℝ)} {ftilde : ℝ × ℝ → Fin N → ℝ}
    (h : IsNextOrderShockFramePDE M fStar lam V₂ ftilde) (hV : V₁ ⊆ V₂) :
    IsNextOrderShockFramePDE M fStar lam V₁ ftilde := fun p hp ↦ h p (hV hp)

private lemma shockFrameChange_pointwise {N : ℕ} {M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    {fStar : Fin N → ℝ} {lam : ℝ} {f' : ℝ × ℝ → Fin N → ℝ} {p : ℝ × ℝ}
    (hf' : DifferentiableAt ℝ f' (p.1 + lam * p.2, p.2)) :
    let q : ℝ × ℝ := (p.1 + lam * p.2, p.2); let ft := shockFrameChange lam f'
    DifferentiableAt ℝ (fun y ↦ ft (y, p.2)) p.1 ∧ DifferentiableAt ℝ (fun s ↦ ft (p.1, s)) p.2 ∧
      DifferentiableAt ℝ (fun y ↦ f' (y, q.2)) q.1 ∧ DifferentiableAt ℝ (fun s ↦ f' (q.1, s)) q.2 ∧
      deriv (fun s ↦ ft (p.1, s)) p.2 + (M fStar - lam • 1) *ᵥ deriv (fun y ↦ ft (y, p.2)) p.1 +
        quadraticFluxVector M fStar (ft p) (deriv (fun y ↦ ft (y, p.2)) p.1) =
      deriv (fun s ↦ f' (q.1, s)) q.2 + M fStar *ᵥ deriv (fun y ↦ f' (y, q.2)) q.1 +
        quadraticFluxVector M fStar (f' q) (deriv (fun y ↦ f' (y, q.2)) q.1) := by
  intro q ft; have hf := hf'.hasFDerivAt
  have hft1 := hasDerivAt_comp₂ hf ((hasDerivAt_id' p.1).add_const (lam * p.2))
    (hasDerivAt_const p.1 p.2)
  have hft2 := hasDerivAt_comp₂ hf (show HasDerivAt (fun s ↦ p.1 + lam * s) lam p.2 from
    (((hasDerivAt_id' p.2).const_mul lam).const_add p.1).congr_deriv (mul_one lam))
    (hasDerivAt_id' p.2)
  have hf1 := hasDerivAt_comp₂ hf (hasDerivAt_id' q.1) (hasDerivAt_const q.1 q.2)
  have hf2 := hasDerivAt_comp₂ hf (hasDerivAt_const q.2 q.1) (hasDerivAt_id' q.2)
  refine ⟨hft1.differentiableAt, hft2.differentiableAt, hf1.differentiableAt,
    hf2.differentiableAt, ?_⟩
  dsimp only [ft, shockFrameChange]; rw [hft2.deriv, hft1.deriv, hf2.deriv, hf1.deriv,
    show fderiv ℝ f' q (lam, 1) = lam • fderiv ℝ f' q (1, 0) + fderiv ℝ f' q (0, 1) by
      rw [show ((lam : ℝ), (1 : ℝ)) = lam • ((1 : ℝ), 0) + (1 : ℝ) • (0, (1 : ℝ)) by ext <;> simp,
        map_add, map_smul, one_smul], Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  dsimp [q]; abel

/-- Equivalence between `IsNextOrderAdvecPDE` and `IsNextOrderShockFramePDE`. -/
theorem isNextOrderShockFramePDE_iff {N : ℕ} {M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    {fStar : Fin N → ℝ} {lam : ℝ} {U' : Set (ℝ × ℝ)} {f' : ℝ × ℝ → Fin N → ℝ}
    (hf' : ∀ q ∈ U', DifferentiableAt ℝ f' q) : IsNextOrderShockFramePDE M fStar lam
        ((fun p : ℝ × ℝ ↦ (p.1 + lam * p.2, p.2)) ⁻¹' U') (shockFrameChange lam f') ↔
      IsNextOrderAdvecPDE M fStar U' f' := by
  refine ⟨fun h q hq ↦ ?_, fun h p hp ↦ ?_⟩
  · let p := (q.1 - lam * q.2, q.2)
    have hq_eq : (p.1 + lam * p.2, p.2) = q := Prod.ext (by dsimp [p]; ring) rfl
    obtain ⟨_, _, hpde'⟩ := h p (by simpa [hq_eq] using hq)
    obtain ⟨_, _, hf1, hf2, hrel⟩ := shockFrameChange_pointwise (M := M) (fStar := fStar)
      (lam := lam) (f' := f') (p := p) (by simpa [hq_eq] using hf' q hq)
    rw [hq_eq] at hf1 hf2 hrel; exact ⟨hf1, hf2, by rw [← hrel]; exact hpde'⟩
  · obtain ⟨hft1, hft2, _, _, hrel⟩ := shockFrameChange_pointwise (M := M) (fStar := fStar)
      (lam := lam) (f' := f') (p := p) (hf' _ hp)
    exact ⟨hft1, hft2, by rw [hrel]; exact (h _ hp).2.2⟩

end QuadraticTaylorAndNextOrder

/-! ### 2. Substituted asymptotic expansion, left-eigenvector projection, and gauge shift -/

section SubstitutedExpansionAndGauge

/-- Asymptotic expansion ansatz `f'(xbar, τ) = g(xbar, τ) • e + τ ^ (α - 1) • q + h(xbar, τ)`. -/
def expansionAnsatz {N : ℕ} (g : ℝ × ℝ → ℝ) (q : Fin N → ℝ) (h : ℝ × ℝ → Fin N → ℝ)
    (e : Fin N → ℝ) (α xbar τ : ℝ) : Fin N → ℝ :=
  g (xbar, τ) • e + (τ ^ (α - 1)) • q + h (xbar, τ)

/-- Evaluation formula for `expansionAnsatz`. -/
@[simp, grind =] theorem expansionAnsatz_apply {N : ℕ} (g : ℝ × ℝ → ℝ) (q : Fin N → ℝ)
    (h : ℝ × ℝ → Fin N → ℝ) (e : Fin N → ℝ) (α xbar τ : ℝ) :
    expansionAnsatz g q h e α xbar τ = g (xbar, τ) • e + (τ ^ (α - 1)) • q + h (xbar, τ) := rfl

/-- Substituted shock-frame asymptotic expansion system. -/
def IsSubstitutedExpansion {N : ℕ} (M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ) (fStar : Fin N → ℝ)
    (lam : ℝ) (e q : Fin N → ℝ) (α : ℝ) (V : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ)
    (h : ℝ × ℝ → Fin N → ℝ) : Prop :=
  ∀ p ∈ V, DifferentiableAt ℝ (fun y ↦ g (y, p.2)) p.1 ∧ DifferentiableAt ℝ (fun s ↦
    g (p.1, s) • e + s ^ (α - 1) • q) p.2 ∧ DifferentiableAt ℝ (fun y ↦ h (y, p.2)) p.1 ∧
    deriv (fun s ↦ g (p.1, s) • e + s ^ (α - 1) • q) p.2 + (M fStar - lam • 1) *ᵥ
      deriv (fun y ↦ h (y, p.2)) p.1 + quadraticFluxVector M fStar (g p • e + p.2 ^ (α - 1) • q)
      (deriv (fun y ↦ g (y, p.2)) p.1 • e) = 0

/-- Definitional unfolding of `IsSubstitutedExpansion`. -/
@[grind =] theorem isSubstitutedExpansion_iff {N : ℕ}
    {M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ} {fStar : Fin N → ℝ} {lam : ℝ} {e q : Fin N → ℝ}
    {α : ℝ} {V : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ → Fin N → ℝ} :
    IsSubstitutedExpansion M fStar lam e q α V g h ↔ ∀ p ∈ V, DifferentiableAt ℝ (fun y ↦
      g (y, p.2)) p.1 ∧ DifferentiableAt ℝ (fun s ↦ g (p.1, s) • e + s ^ (α - 1) • q) p.2 ∧
      DifferentiableAt ℝ (fun y ↦ h (y, p.2)) p.1 ∧ deriv (fun s ↦ g (p.1, s) • e +
        s ^ (α - 1) • q) p.2 + (M fStar - lam • 1) *ᵥ deriv (fun y ↦ h (y, p.2)) p.1 +
        quadraticFluxVector M fStar (g p • e + p.2 ^ (α - 1) • q)
        (deriv (fun y ↦ g (y, p.2)) p.1 • e) = 0 := Iff.rfl

/-- Domain monotonicity for `IsSubstitutedExpansion`. -/
theorem IsSubstitutedExpansion.mono {N : ℕ} {M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    {fStar : Fin N → ℝ} {lam : ℝ} {e q : Fin N → ℝ} {α : ℝ} {V₁ V₂ : Set (ℝ × ℝ)}
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ → Fin N → ℝ} (hs : IsSubstitutedExpansion M fStar lam e q α V₂ g h)
    (hV : V₁ ⊆ V₂) : IsSubstitutedExpansion M fStar lam e q α V₁ g h := fun p hp ↦ hs p (hV hp)

/-- Left-eigenvector projection of the substituted expansion system, eliminating `h`. -/
def IsSimplifiedSubstitutedExpansion {N : ℕ} (M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (fStar : Fin N → ℝ) (e eL q : Fin N → ℝ) (α : ℝ) (V : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ V, DifferentiableAt ℝ (fun y ↦ g (y, p.2)) p.1 ∧ (∀ i : Fin N, DifferentiableAt ℝ (fun s ↦
    e i * eL i * g (p.1, s) + q i * eL i * s ^ (α - 1)) p.2) ∧ (∑ i : Fin N, deriv (fun s ↦
      e i * eL i * g (p.1, s) + q i * eL i * s ^ (α - 1)) p.2) + ∑ i : Fin N, ∑ j : Fin N,
      ∑ k : Fin N, matDerivEntry M fStar i j k * (eL i * e k * g p + eL i * q k * p.2 ^ (α - 1)) *
        deriv (fun y ↦ g (y, p.2)) p.1 * e j = 0

/-- Definitional unfolding of `IsSimplifiedSubstitutedExpansion`. -/
@[grind =] theorem isSimplifiedSubstitutedExpansion_iff {N : ℕ}
    {M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ} {fStar : Fin N → ℝ} {e eL q : Fin N → ℝ}
    {α : ℝ} {V : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ} :
    IsSimplifiedSubstitutedExpansion M fStar e eL q α V g ↔ ∀ p ∈ V, DifferentiableAt ℝ (fun y ↦
      g (y, p.2)) p.1 ∧ (∀ i : Fin N, DifferentiableAt ℝ (fun s ↦ e i * eL i * g (p.1, s) +
        q i * eL i * s ^ (α - 1)) p.2) ∧ (∑ i : Fin N, deriv (fun s ↦ e i * eL i * g (p.1, s) +
        q i * eL i * s ^ (α - 1)) p.2) + ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        matDerivEntry M fStar i j k * (eL i * e k * g p + eL i * q k * p.2 ^ (α - 1)) *
          deriv (fun y ↦ g (y, p.2)) p.1 * e j = 0 := Iff.rfl

/-- Domain monotonicity for `IsSimplifiedSubstitutedExpansion`. -/
theorem IsSimplifiedSubstitutedExpansion.mono {N : ℕ}
    {M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ} {fStar : Fin N → ℝ} {e eL q : Fin N → ℝ}
    {α : ℝ} {V₁ V₂ : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ}
    (hs : IsSimplifiedSubstitutedExpansion M fStar e eL q α V₂ g) (hV : V₁ ⊆ V₂) :
    IsSimplifiedSubstitutedExpansion M fStar e eL q α V₁ g := fun p hp ↦ hs p (hV hp)

/-- Pairing `IsSubstitutedExpansion` with `eL ᵥ* M fStar = lam • eL` eliminates `h`. -/
theorem substitutedExpansion_dotProduct_leftEigVec {N : ℕ}
    {M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ} {fStar : Fin N → ℝ} {lam : ℝ} {e eL q : Fin N → ℝ}
    {α : ℝ} {V : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ → Fin N → ℝ}
    (heL : eL ᵥ* M fStar = lam • eL) (hs : IsSubstitutedExpansion M fStar lam e q α V g h) :
    IsSimplifiedSubstitutedExpansion M fStar e eL q α V g := by
  intro p hp; obtain ⟨hgx, hgt, _, hpde⟩ := hs p hp
  refine ⟨hgx, fun i ↦ (show (fun s ↦ e i * eL i * g (p.1, s) + q i * eL i * s ^ (α - 1)) =
    fun s ↦ eL i * (g (p.1, s) • e + s ^ (α - 1) • q) i from funext fun s ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring) ▸
    (differentiableAt_pi.mp hgt i).const_mul (eL i), ?_⟩
  have hdot := congrArg (fun v : Fin N → ℝ ↦ eL ⬝ᵥ v) hpde
  rwa [dotProduct_add, dotProduct_add, dotProduct_zero,
    show eL ⬝ᵥ ((M fStar - lam • 1) *ᵥ deriv (fun y ↦ h (y, p.2)) p.1) = 0 by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_sub, heL, Matrix.vecMul_smul, Matrix.vecMul_one,
        sub_self, zero_dotProduct], add_zero,
    show eL ⬝ᵥ deriv (fun s ↦ g (p.1, s) • e + s ^ (α - 1) • q) p.2 = ∑ i : Fin N,
        deriv (fun s ↦ e i * eL i * g (p.1, s) + q i * eL i * s ^ (α - 1)) p.2 by
      rw [dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [deriv_pi_apply hgt i, ← deriv_const_mul (eL i) (differentiableAt_pi.mp hgt i)]
      congr 1; ext s; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring,
    show eL ⬝ᵥ quadraticFluxVector M fStar (g p • e + p.2 ^ (α - 1) • q)
        (deriv (fun y ↦ g (y, p.2)) p.1 • e) = ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        matDerivEntry M fStar i j k * (eL i * e k * g p + eL i * q k * p.2 ^ (α - 1)) *
          deriv (fun y ↦ g (y, p.2)) p.1 * e j by
      simp only [dotProduct, quadraticFluxVector_apply, Finset.mul_sum]; exact Finset.sum_congr
        rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring] at hdot

/-- First-order residual advection constant `c₁` from the projected asymptotic expansion. -/
def similarityConstantC1 {N : ℕ} (M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (fStar e eL q : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, matDerivEntry M fStar i j k * eL i * e j * q k) /
    (eL ⬝ᵥ e)

/-- Definitional expansion of `similarityConstantC1`. -/
theorem similarityConstantC1_def {N : ℕ} (M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (fStar e eL q : Fin N → ℝ) : similarityConstantC1 M fStar e eL q = (∑ i : Fin N, ∑ j : Fin N,
      ∑ k : Fin N, matDerivEntry M fStar i j k * eL i * e j * q k) / (eL ⬝ᵥ e) := rfl

/-- Similarity scaling constant `c = -(∑ i j k, M_{ij,k}(f_*) e^L_i e_j e_k) / (e^L ⬝ᵥ e)`. -/
def similarityConstant {N : ℕ} (M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (fStar e eL : Fin N → ℝ) : ℝ :=
  -(∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, matDerivEntry M fStar i j k * eL i * e j * e k) /
    (eL ⬝ᵥ e)

/-- Definitional expansion of `similarityConstant`. -/
theorem similarityConstant_def {N : ℕ} (M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (fStar e eL : Fin N → ℝ) : similarityConstant M fStar e eL = -(∑ i : Fin N, ∑ j : Fin N,
      ∑ k : Fin N, matDerivEntry M fStar i j k * eL i * e j * e k) / (eL ⬝ᵥ e) := rfl

/-- Disproof of the printed gauge shift omitting `τ ^ (α - 1)`. -/
theorem not_preserves_leading_printed_gauge {N : ℕ} {e eL q : Fin N → ℝ} {g α τ : ℝ}
    (hqe : q ⬝ᵥ eL ≠ 0) (hee : e ⬝ᵥ eL ≠ 0) (he0 : e ≠ 0) (hτ : τ ^ (α - 1) ≠ 1) :
    (g + (q ⬝ᵥ eL) / (e ⬝ᵥ eL)) • e + (τ ^ (α - 1)) • (q - ((q ⬝ᵥ eL) / (e ⬝ᵥ eL)) • e) ≠
      g • e + (τ ^ (α - 1)) • q := by
  intro h; let s := (q ⬝ᵥ eL) / (e ⬝ᵥ eL)
  have hdiff : ((1 - τ ^ (α - 1)) * s) • e = 0 := by rw [← sub_eq_zero.mpr h]; ext i; simp [s]; ring
  exact (smul_eq_zero.mp hdiff).elim
    (fun hc ↦ mul_ne_zero (sub_ne_zero.mpr hτ.symm) (div_ne_zero hqe hee) hc) he0

/-- Numerical counterexample to the printed gauge shift at `N = 1`, `e = eL = q = 1`, `τ = 4`. -/
theorem not_preserves_leading_printed_gauge_witness :
    let e : Fin 1 → ℝ := fun _ ↦ 1; let eL : Fin 1 → ℝ := fun _ ↦ 1; let q : Fin 1 → ℝ := fun _ ↦ 1
    (0 + (q ⬝ᵥ eL) / (e ⬝ᵥ eL)) • e + ((4 : ℝ) ^ ((3 / 2 : ℝ) - 1)) •
      (q - ((q ⬝ᵥ eL) / (e ⬝ᵥ eL)) • e) ≠ (0 : ℝ) • e + ((4 : ℝ) ^ ((3 / 2 : ℝ) - 1)) • q := by
  have hτ : (4 : ℝ) ^ ((3 / 2 : ℝ) - 1) ≠ 1 := by
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul zero_le_two]; norm_num
  exact not_preserves_leading_printed_gauge (by simp [dotProduct]) (by simp [dotProduct])
    (fun h ↦ one_ne_zero (congr_fun h 0)) hτ

/-- Repaired gauge shift including `τ ^ (α - 1)` in `g`. -/
theorem repaired_gauge_shift {N : ℕ} {e eL q : Fin N → ℝ} {g α τ : ℝ} (heL : eL ⬝ᵥ e ≠ 0) :
    let s := (q ⬝ᵥ eL) / (eL ⬝ᵥ e)
    (g + s * τ ^ (α - 1)) • e + (τ ^ (α - 1)) • (q - s • e) = g • e + (τ ^ (α - 1)) • q ∧
      (q - s • e) ⬝ᵥ eL = 0 := by
  refine ⟨by ext i; simp; ring, ?_⟩
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm e eL, div_mul_cancel₀ _ heL,
    sub_self]

/-- Scalar before-scaling Burgers PDE `∂_τ g + c₁ τ^(α - 1) ∂_{xbar} g - c₂ g ∂_{xbar} g = 0`. -/
def IsBeforeScalingBurgers (c₁ c₂ α : ℝ) (V : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ V, DifferentiableAt ℝ (fun y ↦ g (y, p.2)) p.1 ∧ DifferentiableAt ℝ (fun s ↦ g (p.1, s))
    p.2 ∧ deriv (fun s ↦ g (p.1, s)) p.2 + c₁ * p.2 ^ (α - 1) * deriv (fun y ↦ g (y, p.2)) p.1 -
      c₂ * g p * deriv (fun y ↦ g (y, p.2)) p.1 = 0

/-- Definitional unfolding of `IsBeforeScalingBurgers`. -/
@[grind =] theorem isBeforeScalingBurgers_iff {c₁ c₂ α : ℝ} {V : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ} :
    IsBeforeScalingBurgers c₁ c₂ α V g ↔ ∀ p ∈ V, DifferentiableAt ℝ (fun y ↦ g (y, p.2)) p.1 ∧
      DifferentiableAt ℝ (fun s ↦ g (p.1, s)) p.2 ∧ deriv (fun s ↦ g (p.1, s)) p.2 +
        c₁ * p.2 ^ (α - 1) * deriv (fun y ↦ g (y, p.2)) p.1 -
        c₂ * g p * deriv (fun y ↦ g (y, p.2)) p.1 = 0 := Iff.rfl

/-- Domain monotonicity for `IsBeforeScalingBurgers`. -/
theorem IsBeforeScalingBurgers.mono {c₁ c₂ α : ℝ} {V₁ V₂ : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ}
    (h : IsBeforeScalingBurgers c₁ c₂ α V₂ g) (hV : V₁ ⊆ V₂) :
    IsBeforeScalingBurgers c₁ c₂ α V₁ g := fun p hp ↦ h p (hV hp)

/-- Under `q ⬝ᵥ eL = 0` and `eL ⬝ᵥ e ≠ 0`, `IsSimplifiedSubstitutedExpansion` implies
`IsBeforeScalingBurgers`. -/
theorem beforeScalingBurgers_of_simplified {N : ℕ}
    {M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ} {fStar : Fin N → ℝ} {e eL q : Fin N → ℝ}
    {α : ℝ} {V : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ} (hqe : q ⬝ᵥ eL = 0) (heL : eL ⬝ᵥ e ≠ 0)
    (hs : IsSimplifiedSubstitutedExpansion M fStar e eL q α V g) :
    IsBeforeScalingBurgers (similarityConstantC1 M fStar e eL q)
      (similarityConstant M fStar e eL) α V g := by
  intro p hp; obtain ⟨hgx, hcomp_diff, hpde⟩ := hs p hp
  have hsum_fn : (fun s ↦ ∑ i : Fin N, (e i * eL i * g (p.1, s) + q i * eL i * s ^ (α - 1))) =
      fun s ↦ (eL ⬝ᵥ e) * g (p.1, s) := by
    ext s; rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      show (∑ i : Fin N, q i * eL i) = 0 by simpa [dotProduct] using hqe, zero_mul, add_zero]
    congr 1; simp only [dotProduct]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hgt : DifferentiableAt ℝ (fun s ↦ g (p.1, s)) p.2 :=
    (show (fun s ↦ g (p.1, s)) = fun s ↦ (eL ⬝ᵥ e)⁻¹ * (eL ⬝ᵥ e * g (p.1, s)) from
      funext fun s ↦ by field_simp [heL]) ▸
      ((hsum_fn ▸ DifferentiableAt.fun_sum fun i _ ↦ hcomp_diff i).const_mul (eL ⬝ᵥ e)⁻¹)
  refine ⟨hgx, hgt, ?_⟩
  rw [show (∑ i : Fin N, deriv (fun s ↦ e i * eL i * g (p.1, s) +
      q i * eL i * s ^ (α - 1)) p.2) = (eL ⬝ᵥ e) * deriv (fun s ↦ g (p.1, s)) p.2 by
      rw [← deriv_sum (fun i _ ↦ hcomp_diff i), show (∑ i : Fin N, fun s ↦ e i * eL i * g (p.1, s)
        + q i * eL i * s ^ (α - 1)) = fun s ↦ ∑ i : Fin N, (e i * eL i * g (p.1, s) +
          q i * eL i * s ^ (α - 1)) from funext fun _ ↦ Finset.sum_apply _ _ _,
        hsum_fn, deriv_const_mul _ hgt],
    show (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, matDerivEntry M fStar i j k *
        (eL i * e k * g p + eL i * q k * p.2 ^ (α - 1)) * deriv (fun y ↦ g (y, p.2)) p.1 * e j) =
      (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, matDerivEntry M fStar i j k * eL i * e j * e k) *
        g p * deriv (fun y ↦ g (y, p.2)) p.1 + (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        matDerivEntry M fStar i j k * eL i * e j * q k) * p.2 ^ (α - 1) *
        deriv (fun y ↦ g (y, p.2)) p.1 by
      simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring] at hpde
  have hdiv := congrArg (fun x ↦ x / (eL ⬝ᵥ e)) hpde; rw [zero_div] at hdiv
  rw [similarityConstantC1_def, similarityConstant_def, ← hdiv]; field_simp [heL]; ring

end SubstitutedExpansionAndGauge

/-! ### 3. Burgers rescaling, matching limits, and integrated equations -/

section BurgersRescalingAndMatching

private lemma beforeScalingRescale_pointwise {c₁ c₂ α : ℝ} {gtilde : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hc₂ : c₂ ≠ 0) (hα : α ≠ 0) (hp : 0 < p.2)
    (hgt : DifferentiableAt ℝ gtilde (c₂⁻¹ * (p.1 - c₁ * α⁻¹ * p.2 ^ α), p.2)) :
    let q := (c₂⁻¹ * (p.1 - c₁ * α⁻¹ * p.2 ^ α), p.2)
    let g : ℝ × ℝ → ℝ := fun r ↦ gtilde (c₂⁻¹ * (r.1 - c₁ * α⁻¹ * r.2 ^ α), r.2)
    DifferentiableAt ℝ (fun y ↦ g (y, p.2)) p.1 ∧ DifferentiableAt ℝ (fun s ↦ g (p.1, s)) p.2 ∧
      DifferentiableAt ℝ (fun y ↦ gtilde (y, q.2)) q.1 ∧
      DifferentiableAt ℝ (fun s ↦ gtilde (q.1, s)) q.2 ∧
      deriv (fun s ↦ g (p.1, s)) p.2 + c₁ * p.2 ^ (α - 1) * deriv (fun y ↦ g (y, p.2)) p.1 -
        c₂ * g p * deriv (fun y ↦ g (y, p.2)) p.1 =
      deriv (fun s ↦ gtilde (q.1, s)) q.2 - gtilde q * deriv (fun y ↦ gtilde (y, q.2)) q.1 := by
  intro q g; have hf := hgt.hasFDerivAt
  have h1x : HasDerivAt (fun y ↦ c₂⁻¹ * (y - c₁ * α⁻¹ * p.2 ^ α)) c₂⁻¹ p.1 :=
    (((hasDerivAt_id' p.1).sub_const _).const_mul c₂⁻¹).congr_deriv (mul_one c₂⁻¹)
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ α) (α * p.2 ^ (α - 1)) p.2 :=
    ((hasDerivAt_id' p.2).rpow_const (Or.inl hp.ne')).congr_deriv (by simp)
  have h1s : HasDerivAt (fun s ↦ c₂⁻¹ * (p.1 - c₁ * α⁻¹ * s ^ α))
      (-(c₂⁻¹ * (c₁ * α⁻¹ * (α * p.2 ^ (α - 1))))) p.2 :=
    (((hpow.const_mul (c₁ * α⁻¹)).const_sub p.1).const_mul c₂⁻¹).congr_deriv (by ring)
  have hg1 := hasDerivAt_comp₂ hf h1x (hasDerivAt_const p.1 p.2)
  have hg2 := hasDerivAt_comp₂ hf h1s (hasDerivAt_id' p.2)
  have hgt1 := hasDerivAt_comp₂ hf (hasDerivAt_id' q.1) (hasDerivAt_const q.1 q.2)
  have hgt2 := hasDerivAt_comp₂ hf (hasDerivAt_const q.2 q.1) (hasDerivAt_id' q.2)
  refine ⟨hg1.differentiableAt, hg2.differentiableAt, hgt1.differentiableAt,
    hgt2.differentiableAt, ?_⟩
  dsimp only [g]; rw [hg2.deriv, hg1.deriv, hgt2.deriv, hgt1.deriv,
    show fderiv ℝ gtilde q (-(c₂⁻¹ * (c₁ * α⁻¹ * (α * p.2 ^ (α - 1)))), 1) =
        -(c₂⁻¹ * (c₁ * α⁻¹ * (α * p.2 ^ (α - 1)))) * fderiv ℝ gtilde q (1, 0) +
          fderiv ℝ gtilde q (0, 1) by
      rw [show ((-(c₂⁻¹ * (c₁ * α⁻¹ * (α * p.2 ^ (α - 1)))) : ℝ), (1 : ℝ)) =
          (-(c₂⁻¹ * (c₁ * α⁻¹ * (α * p.2 ^ (α - 1))))) • ((1 : ℝ), 0) + (1 : ℝ) • (0, (1 : ℝ))
        by ext <;> simp, map_add, map_smul, one_smul, smul_eq_mul],
    show fderiv ℝ gtilde q (c₂⁻¹, 0) = c₂⁻¹ * fderiv ℝ gtilde q (1, 0) by
      rw [show ((c₂⁻¹ : ℝ), (0 : ℝ)) = c₂⁻¹ • ((1 : ℝ), 0) by ext <;> simp, map_smul, smul_eq_mul]]
  dsimp [q]; field_simp [hc₂, hα]; ring

/-- Rescaling equivalence between `IsBeforeScalingBurgers` and `IsBurgersShockFrameSol`. -/
theorem isBeforeScalingBurgers_iff_shockFrame {c₁ c₂ α : ℝ} {W : Set (ℝ × ℝ)}
    {gtilde : ℝ × ℝ → ℝ} (hc₂ : c₂ ≠ 0) (hα : α ≠ 0) (hW : ∀ q ∈ W, 0 < q.2)
    (hgtilde : ∀ q ∈ W, DifferentiableAt ℝ gtilde q) :
    IsBeforeScalingBurgers c₁ c₂ α {p : ℝ × ℝ | (c₂⁻¹ * (p.1 - c₁ * α⁻¹ * p.2 ^ α), p.2) ∈ W}
        (fun p ↦ gtilde (c₂⁻¹ * (p.1 - c₁ * α⁻¹ * p.2 ^ α), p.2)) ↔
      IsBurgersShockFrameSol W gtilde := by
  constructor
  · intro h q hq; let p := (c₂ * q.1 + c₁ * α⁻¹ * q.2 ^ α, q.2)
    have hq_eq : (c₂⁻¹ * (p.1 - c₁ * α⁻¹ * p.2 ^ α), p.2) = q :=
      Prod.ext (by dsimp [p]; field_simp [hc₂]; ring) rfl
    obtain ⟨_, _, hpde⟩ := h p (by simpa [hq_eq] using hq)
    obtain ⟨_, _, hgt1, hgt2, hrel⟩ := beforeScalingRescale_pointwise (c₁ := c₁) (c₂ := c₂)
      (α := α) (gtilde := gtilde) (p := p) hc₂ hα (hW q hq) (by simpa [hq_eq] using hgtilde q hq)
    rw [hq_eq] at hgt1 hgt2 hrel; exact ⟨hgt1, hgt2, by rw [← hrel]; exact hpde⟩
  · intro h p hp; rw [Set.mem_ofPred_eq] at hp
    obtain ⟨hg1, hg2, _, _, hrel⟩ := beforeScalingRescale_pointwise (c₁ := c₁) (c₂ := c₂)
      (α := α) (gtilde := gtilde) (p := p) hc₂ hα (by simpa using hW _ hp) (hgtilde _ hp)
    exact ⟨hg1, hg2, by rw [hrel]; exact (h _ hp).2.2⟩

/-- Explicit rescaled cubic Burgers similarity profile in `(xbar, τ)` coordinates. -/
def scaledBurgersG (c₁ c₂ K : ℝ) (p : ℝ × ℝ) : ℝ := p.2 ^ (1 / 2 : ℝ) *
  cubicProfile K (c₂⁻¹ * (p.1 - (2 * c₁ / 3) * p.2 ^ (3 / 2 : ℝ)) * p.2 ^ (-3 / 2 : ℝ))

/-- Evaluation formula for `scaledBurgersG`. -/
@[simp, grind =] theorem scaledBurgersG_apply (c₁ c₂ K : ℝ) (p : ℝ × ℝ) :
    scaledBurgersG c₁ c₂ K p = p.2 ^ (1 / 2 : ℝ) *
      cubicProfile K (c₂⁻¹ * (p.1 - (2 * c₁ / 3) * p.2 ^ (3 / 2 : ℝ)) * p.2 ^ (-3 / 2 : ℝ)) := rfl

/-- `scaledBurgersG c₁ c₂ K` is $C^\infty$ jointly on `{p | 0 < p.2}` for `0 < K`. -/
theorem contDiffOn_scaledBurgersG {c₁ c₂ K : ℝ} (hK : 0 < K) :
    ContDiffOn ℝ (⊤ : ℕ∞) (scaledBurgersG c₁ c₂ K) {p : ℝ × ℝ | 0 < p.2} := fun p hp ↦
  ((contDiffAt_snd.rpow_const_of_ne hp.ne').mul ((contDiff_cubicProfile hK).contDiffAt.comp p
    ((contDiffAt_const.mul (contDiffAt_fst.sub (contDiffAt_const.mul
      (contDiffAt_snd.rpow_const_of_ne hp.ne')))).mul
      (contDiffAt_snd.rpow_const_of_ne hp.ne')))).contDiffWithinAt

private lemma contDiffOn_burgersAnsatz_cubic {K : ℝ} (hK : 0 < K) :
    ContDiffOn ℝ (⊤ : ℕ∞) (burgersAnsatz (3 / 2) (cubicProfile K)) {q : ℝ × ℝ | 0 < q.2} :=
  fun q hq ↦ ((contDiffAt_snd.rpow_const_of_ne hq.ne').mul
    ((contDiff_cubicProfile hK).contDiffAt.comp q
      (contDiffAt_fst.mul (contDiffAt_snd.rpow_const_of_ne hq.ne')))).contDiffWithinAt

/-- For `0 < K` and `c₂ ≠ 0`, `scaledBurgersG c₁ c₂ K` solves `IsBeforeScalingBurgers`
with `α = 3 / 2`. -/
theorem scaledBurgersG_solves_beforeScalingBurgers {c₁ c₂ K : ℝ} (hK : 0 < K) (hc₂ : c₂ ≠ 0) :
    IsBeforeScalingBurgers c₁ c₂ (3 / 2) {p : ℝ × ℝ | 0 < p.2} (scaledBurgersG c₁ c₂ K) := by
  let W : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.2}
  have hdiff : ∀ q ∈ W, DifferentiableAt ℝ (burgersAnsatz (3 / 2) (cubicProfile K)) q :=
    fun q hq ↦ ((contDiffOn_burgersAnsatz_cubic hK).contDiffAt
      ((isOpen_lt continuous_const continuous_snd).mem_nhds hq)).differentiableAt (by simp)
  have hresc := (isBeforeScalingBurgers_iff_shockFrame (c₁ := c₁) (c₂ := c₂) (α := 3 / 2)
    hc₂ (by norm_num) (fun _ hq ↦ hq) hdiff).mpr
    ((isBurgersShockFrameSol_upperHalf_burgersAnsatz_iff (α := 3 / 2)
      (F := cubicProfile K)).mpr (cubicProfile_burgersODE hK))
  have hfun : (fun p : ℝ × ℝ ↦ burgersAnsatz (3 / 2) (cubicProfile K)
      (c₂⁻¹ * (p.1 - c₁ * (3 / 2 : ℝ)⁻¹ * p.2 ^ (3 / 2 : ℝ)), p.2)) = scaledBurgersG c₁ c₂ K := by
    ext p; rw [burgersAnsatz_apply, scaledBurgersG_apply, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num,
      show -(3 / 2 : ℝ) = -3 / 2 by norm_num, show c₁ * (3 / 2 : ℝ)⁻¹ = 2 * c₁ / 3 by ring]
  rw [show {p : ℝ × ℝ | (c₂⁻¹ * (p.1 - c₁ * (3 / 2 : ℝ)⁻¹ * p.2 ^ (3 / 2 : ℝ)), p.2) ∈ W} = W
    from by ext p; simp [W]] at hresc; rwa [hfun] at hresc

/-- Matching limit at fixed offset `Δ`: `scaledBurgersG c₁ c₂ K (Δ, τ) → signedCbrt (-Δ/(K*c₂))`. -/
theorem tendsto_scaledBurgersG_nhdsGT_zero {c₁ c₂ K : ℝ} (hK : 0 < K) (hc₂ : c₂ ≠ 0) (Δ : ℝ) :
    Tendsto (fun τ ↦ scaledBurgersG c₁ c₂ K (Δ, τ)) (𝓝[>] 0) (𝓝 (signedCbrt (-Δ / (K * c₂)))) := by
  let A : ℝ → ℝ := fun τ ↦ -c₂⁻¹ * (Δ - (2 * c₁ / 3) * τ ^ (3 / 2 : ℝ))
  have hrpow : Tendsto (fun τ : ℝ ↦ τ ^ (3 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((continuous_id : Continuous (id : ℝ → ℝ)).rpow_const fun _ ↦
      Or.inr (by norm_num : (0 : ℝ) ≤ 3 / 2)).continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  have hA_lim : Tendsto A (𝓝[>] 0) (𝓝 (-Δ / c₂)) := by simpa [A, div_eq_mul_inv, mul_comm] using
    ((tendsto_const_nhds (x := Δ)).sub (hrpow.const_mul (2 * c₁ / 3))).const_mul (-c₂⁻¹)
  have h_alg : ∀ᶠ τ in 𝓝[>] 0,
      τ * scaledBurgersG c₁ c₂ K (Δ, τ) + K * scaledBurgersG c₁ c₂ K (Δ, τ) ^ 3 = A τ := by
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    let ξ := c₂⁻¹ * (Δ - (2 * c₁ / 3) * τ ^ (3 / 2 : ℝ)) * τ ^ (-3 / 2 : ℝ)
    rw [scaledBurgersG_apply, show τ * (τ ^ (1 / 2 : ℝ) * cubicProfile K ξ) +
      K * (τ ^ (1 / 2 : ℝ) * cubicProfile K ξ) ^ 3 =
        τ ^ (3 / 2 : ℝ) * (cubicProfile K ξ + K * (cubicProfile K ξ) ^ 3) by
      rw [mul_pow, ← mul_assoc, show τ * τ ^ (1 / 2 : ℝ) = τ ^ (3 / 2 : ℝ) by
          conv_lhs => { lhs; rw [← Real.rpow_one τ] }
          rw [← Real.rpow_add hτ]; norm_num,
        show (τ ^ (1 / 2 : ℝ)) ^ 3 = τ ^ (3 / 2 : ℝ) by
          rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hτ.le]; norm_num]; ring,
      cubicProfile_add_mul_cube hK ξ]; dsimp [A, ξ]; rw [mul_neg, mul_comm (τ ^ (3 / 2 : ℝ)),
      mul_assoc _ (τ ^ (-3 / 2 : ℝ)), ← Real.rpow_add hτ,
      show (-3 / 2 : ℝ) + 3 / 2 = 0 by norm_num, Real.rpow_zero, mul_one]; ring
  have hK_bound : ∀ᶠ τ in 𝓝[>] 0, K * |scaledBurgersG c₁ c₂ K (Δ, τ)| ^ 3 ≤ |A τ| := by
    filter_upwards [self_mem_nhdsWithin, h_alg] with τ (hτ : 0 < τ) hτ_eq
    rcases le_or_gt 0 (scaledBurgersG c₁ c₂ K (Δ, τ)) with hy | hy
    · rw [abs_of_nonneg hy]; linarith [mul_nonneg hτ.le hy, le_abs_self (A τ)]
    · rw [abs_of_neg hy, (by decide : Odd 3).neg_pow]
      linarith [mul_nonpos_of_nonneg_of_nonpos hτ.le hy.le, neg_le_abs (A τ)]
  let M := max ((|-Δ / c₂| + 1) / K) 1
  have hY_bd : ∀ᶠ τ in 𝓝[>] 0, |scaledBurgersG c₁ c₂ K (Δ, τ)| ≤ M := by
    filter_upwards [hK_bound, (hA_lim.abs.eventually (Iio_mem_nhds (by linarith :
      |-Δ / c₂| < |-Δ / c₂| + 1))).mono fun _ hz ↦ hz.le] with τ hK_b hA_b
    have hcub : |scaledBurgersG c₁ c₂ K (Δ, τ)| ^ 3 ≤ M := ((le_div_iff₀' hK).mpr hK_b).trans
      ((div_le_div_of_nonneg_right hA_b hK.le).trans (le_max_left ((|-Δ / c₂| + 1) / K) 1))
    by_contra hlt; push Not at hlt
    have h1 := lt_of_le_of_lt (le_max_right ((|-Δ / c₂| + 1) / K) 1) hlt
    nlinarith [sq_nonneg (|scaledBurgersG c₁ c₂ K (Δ, τ)|)]
  have hτY_lim : Tendsto (fun τ ↦ τ * scaledBurgersG c₁ c₂ K (Δ, τ)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ((hY_bd.and self_mem_nhdsWithin).mono fun τ
        ⟨hbd, (hτ : 0 < τ)⟩ ↦ show ‖τ * scaledBurgersG c₁ c₂ K (Δ, τ)‖ ≤ τ * M by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos hτ]; exact mul_le_mul_of_nonneg_left hbd hτ.le)
      (by simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).mul_const M))
  have hY3_lim :
      Tendsto (fun τ ↦ scaledBurgersG c₁ c₂ K (Δ, τ) ^ 3) (𝓝[>] 0) (𝓝 (-Δ / (K * c₂))) := by
    have hdiv := (((sub_zero (-Δ / c₂)) ▸ (hA_lim.sub hτY_lim)).div_const K).congr'
      (h_alg.mono fun τ hτ_eq ↦ by
        have hsub : A τ - τ * scaledBurgersG c₁ c₂ K (Δ, τ) =
            K * scaledBurgersG c₁ c₂ K (Δ, τ) ^ 3 := by linarith
        change (A τ - τ * scaledBurgersG c₁ c₂ K (Δ, τ)) / K = scaledBurgersG c₁ c₂ K (Δ, τ) ^ 3
        rw [hsub, mul_div_cancel_left₀ _ hK.ne'])
    rwa [show (-Δ / c₂) / K = -Δ / (K * c₂) by field_simp [hK.ne', hc₂]] at hdiv
  simpa only [Function.comp_def, signedCbrt_pow_three_left] using
    (continuous_signedCbrt.tendsto (-Δ / (K * c₂))).comp hY3_lim

/-- Eventual boundedness of `scaledBurgersG c₁ c₂ K (Δ, τ)` as `τ → 0⁺`. -/
theorem scaledBurgersG_eventually_bounded_nhdsGT_zero {c₁ c₂ K : ℝ} (hK : 0 < K) (hc₂ : c₂ ≠ 0)
    (Δ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ τ in 𝓝[>] 0, |scaledBurgersG c₁ c₂ K (Δ, τ)| ≤ C :=
  ⟨|signedCbrt (-Δ / (K * c₂))| + 1, by positivity,
    ((tendsto_scaledBurgersG_nhdsGT_zero hK hc₂ Δ).abs.eventually
      (Iio_mem_nhds (by linarith))).mono fun _ hz ↦ hz.le⟩

/-- Boundedness of `h(Δ, τ)` as `τ → 0⁺` from matching limits when `1 ≤ α` and `g` is bounded. -/
theorem h_bounded_of_matching {N : ℕ} {f' h : ℝ × ℝ → Fin N → ℝ} {g : ℝ × ℝ → ℝ}
    {e q f₀ : Fin N → ℝ} {α Δ : ℝ} (hα : 1 ≤ α)
    (hf'_eq : ∀ᶠ τ in 𝓝[>] 0, f' (Δ, τ) = expansionAnsatz g q h e α Δ τ)
    (hmatch : Tendsto (fun τ ↦ f' (Δ, τ)) (𝓝[>] 0) (𝓝 f₀))
    (hg_bd : ∃ Cg : ℝ, ∀ᶠ τ in 𝓝[>] 0, |g (Δ, τ)| ≤ Cg) :
    ∃ Ch : ℝ, 0 ≤ Ch ∧ ∀ᶠ τ in 𝓝[>] 0, ‖h (Δ, τ)‖ ≤ Ch := by
  obtain ⟨Cg, hCg⟩ := hg_bd; refine ⟨(‖f₀‖ + 1) + max Cg 0 * ‖e‖ + ‖q‖, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hf'_eq, (hmatch.norm.eventually (Iio_mem_nhds (by linarith :
    ‖f₀‖ < ‖f₀‖ + 1))).mono fun _ hz ↦ hz.le, hCg, Filter.Eventually.mono
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)) fun _ h ↦ h.le] with
    τ (hτ : 0 < τ) heq hfbd hgbd hτ1
  rw [show h (Δ, τ) = f' (Δ, τ) - g (Δ, τ) • e - (τ ^ (α - 1)) • q by
    rw [heq, expansionAnsatz_apply]; abel]
  refine ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans ?_
  rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hτ.le _)]
  linarith [mul_le_mul_of_nonneg_right (hgbd.trans (le_max_left Cg 0)) (norm_nonneg e),
    mul_le_mul_of_nonneg_right (Real.rpow_le_one hτ.le hτ1 (sub_nonneg.mpr hα)) (norm_nonneg q)]

/-- Specialization of `h_bounded_of_matching` for `g = scaledBurgersG c₁ c₂ K` and `α = 3 / 2`. -/
theorem h_bounded_of_matching_scaledBurgers {N : ℕ} {f' h : ℝ × ℝ → Fin N → ℝ}
    {e q f₀ : Fin N → ℝ} {c₁ c₂ K Δ : ℝ} (hK : 0 < K) (hc₂ : c₂ ≠ 0) (hf'_eq : ∀ᶠ τ in 𝓝[>] 0,
      f' (Δ, τ) = expansionAnsatz (scaledBurgersG c₁ c₂ K) q h e (3 / 2) Δ τ)
    (hmatch : Tendsto (fun τ ↦ f' (Δ, τ)) (𝓝[>] 0) (𝓝 f₀)) :
    ∃ Ch : ℝ, 0 ≤ Ch ∧ ∀ᶠ τ in 𝓝[>] 0, ‖h (Δ, τ)‖ ≤ Ch := by
  obtain ⟨Cg, _, hCg⟩ := scaledBurgersG_eventually_bounded_nhdsGT_zero (c₁ := c₁) hK hc₂ Δ
  exact h_bounded_of_matching (by norm_num : (1 : ℝ) ≤ 3 / 2) hf'_eq hmatch ⟨Cg, hCg⟩

/-- Printed differential equation (`main.tex` line 236, with `- c₂ eᵢ g ∂_{xbar} g`). -/
def IsPrintedL236 {N : ℕ} (M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ) (fStar : Fin N → ℝ)
    (lam : ℝ) (e q : Fin N → ℝ) (c₁ c₂ : ℝ) (V : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ)
    (h : ℝ × ℝ → Fin N → ℝ) : Prop :=
  ∀ p ∈ V, DifferentiableAt ℝ (fun y ↦ g (y, p.2)) p.1 ∧ DifferentiableAt ℝ (fun y ↦ h (y, p.2))
    p.1 ∧ ∀ i : Fin N, -c₁ * e i * p.2 ^ (1 / 2 : ℝ) * deriv (fun y ↦ g (y, p.2)) p.1 -
      c₂ * e i * g p * deriv (fun y ↦ g (y, p.2)) p.1 + ((M fStar - lam • 1) *ᵥ
        deriv (fun y ↦ h (y, p.2)) p.1) i + (quadraticFluxVector M fStar
        (g p • e + p.2 ^ (1 / 2 : ℝ) • q) (deriv (fun y ↦ g (y, p.2)) p.1 • e)) i =
      -(1 / 2 : ℝ) * q i * p.2 ^ (-(1 / 2 : ℝ))

/-- Repaired differential equation (with `+ c₂ eᵢ g ∂_{xbar} g`). -/
def IsRepairedL236 {N : ℕ} (M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ) (fStar : Fin N → ℝ)
    (lam : ℝ) (e q : Fin N → ℝ) (c₁ c₂ : ℝ) (V : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ)
    (h : ℝ × ℝ → Fin N → ℝ) : Prop :=
  ∀ p ∈ V, DifferentiableAt ℝ (fun y ↦ g (y, p.2)) p.1 ∧ DifferentiableAt ℝ (fun y ↦ h (y, p.2))
    p.1 ∧ ∀ i : Fin N, -c₁ * e i * p.2 ^ (1 / 2 : ℝ) * deriv (fun y ↦ g (y, p.2)) p.1 +
      c₂ * e i * g p * deriv (fun y ↦ g (y, p.2)) p.1 + ((M fStar - lam • 1) *ᵥ
        deriv (fun y ↦ h (y, p.2)) p.1) i + (quadraticFluxVector M fStar
        (g p • e + p.2 ^ (1 / 2 : ℝ) • q) (deriv (fun y ↦ g (y, p.2)) p.1 • e)) i =
      -(1 / 2 : ℝ) * q i * p.2 ^ (-(1 / 2 : ℝ))

/-- Left-hand side (without `G i τ`) of the printed integrated equation (`main.tex` line 241). -/
def printedIntegratedLHS {N : ℕ} (M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ) (fStar : Fin N → ℝ)
    (lam : ℝ) (e q : Fin N → ℝ) (c₁ c₂ : ℝ) (g : ℝ × ℝ → ℝ) (h : ℝ × ℝ → Fin N → ℝ)
    (p : ℝ × ℝ) (i : Fin N) : ℝ := -c₁ * e i * p.2 ^ (1 / 2 : ℝ) * g p -
  c₂ * e i * (g p ^ 2 / 2) + ((M fStar - lam • 1) *ᵥ h p) i + ∑ j : Fin N, ∑ k : Fin N,
    matDerivEntry M fStar i j k * ((1 / 2 : ℝ) * e k * g p + q k * p.2 ^ (1 / 2 : ℝ)) * g p * e j

/-- Left-hand side (without `G i τ`) of the repaired integrated equation (`+ c₂ eᵢ g² / 2`). -/
def repairedIntegratedLHS {N : ℕ} (M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ) (fStar : Fin N → ℝ)
    (lam : ℝ) (e q : Fin N → ℝ) (c₁ c₂ : ℝ) (g : ℝ × ℝ → ℝ) (h : ℝ × ℝ → Fin N → ℝ)
    (p : ℝ × ℝ) (i : Fin N) : ℝ := -c₁ * e i * p.2 ^ (1 / 2 : ℝ) * g p +
  c₂ * e i * (g p ^ 2 / 2) + ((M fStar - lam • 1) *ᵥ h p) i + ∑ j : Fin N, ∑ k : Fin N,
    matDerivEntry M fStar i j k * ((1 / 2 : ℝ) * e k * g p + q k * p.2 ^ (1 / 2 : ℝ)) * g p * e j

/-- Disproof of the printed `- c₂ eᵢ g ∂_{xbar} g` equation for the `N = 1` Burgers system. -/
theorem not_printed_L236_of_burgers : ¬ IsPrintedL236 burgersMatrix 0 0 (fun _ ↦ 1) 0 0 1
    {p : ℝ × ℝ | 0 < p.2} (scaledBurgersG 0 1 1) 0 := by
  intro hp; have h0 := (hp (-2, 1) (by simp)).2.2 0
  have hcub : cubicProfile 1 (-2) = 1 := (cubicProfile_eq_iff zero_lt_one).mpr (by ring)
  have hslice : (fun y : ℝ ↦ scaledBurgersG 0 1 1 (y, 1)) = cubicProfile 1 := funext fun y ↦ by
    simp [scaledBurgersG_apply]
  have hval : scaledBurgersG 0 1 1 (-2, 1) = 1 := (congrFun hslice (-2)).trans hcub
  have hderiv : deriv (fun y ↦ scaledBurgersG 0 1 1 (y, (-2, 1).2)) (-2, 1).1 = -(1 / 4 : ℝ) := by
    change deriv (fun y ↦ scaledBurgersG 0 1 1 (y, 1)) (-2) = -(1 / 4 : ℝ)
    rw [hslice, deriv_cubicProfile zero_lt_one (-2), hcub]; norm_num
  rw [hval, hderiv] at h0; simp only [Pi.zero_apply, deriv_const, Matrix.mulVec_zero,
    quadraticFluxVector_apply, matDerivEntry_burgersMatrix, Fin.sum_univ_one, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, mul_zero, add_zero] at h0; norm_num at h0

/-- Disproof of the printed `- c₂ eᵢ g² / 2` integrated equation for the `N = 1` Burgers system. -/
theorem not_printed_L241_of_burgers : ¬ ∃ G : Fin 1 → ℝ → ℝ, ∀ (τ : ℝ), 0 < τ → ∀ xbar : ℝ,
    ∀ i : Fin 1, G i τ + printedIntegratedLHS burgersMatrix 0 0 (fun _ ↦ 1) 0 0 1
      (scaledBurgersG 0 1 1) 0 (xbar, τ) i = -(1 / 2 : ℝ) * (0 : Fin 1 → ℝ) i * xbar *
      τ ^ (-(1 / 2 : ℝ)) := by
  rintro ⟨G, hG⟩; have h0 := hG 1 zero_lt_one 0 0; have h2 := hG 1 zero_lt_one (-2) 0
  have hg0 : scaledBurgersG 0 1 1 (0, 1) = 0 := by simp [cubicProfile_zero zero_lt_one]
  have hg2 : scaledBurgersG 0 1 1 (-2, 1) = 1 := by
    simp only [scaledBurgersG_apply, Real.one_rpow, inv_one, one_mul, mul_zero]
    exact (cubicProfile_eq_iff (by norm_num)).mpr (by ring)
  simp only [printedIntegratedLHS, hg0, hg2, Pi.zero_apply, Matrix.mulVec_zero, Fin.sum_univ_one,
    matDerivEntry_burgersMatrix, neg_mul, zero_mul, sub_zero, add_zero, mul_zero,
    zero_pow two_ne_zero, zero_div, one_pow, mul_one, neg_zero] at h0 h2; linarith

/-- Repaired substituted differential equation (`+ c₂ eᵢ g ∂_{xbar} g`) for `α = 3 / 2`. -/
theorem substituted_after_beforeScaling_repaired {N : ℕ}
    {M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ} {fStar : Fin N → ℝ} {lam : ℝ} {e q : Fin N → ℝ}
    {c₁ c₂ : ℝ} {V : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ → Fin N → ℝ}
    (hV : ∀ p ∈ V, 0 < p.2) (hs : IsSubstitutedExpansion M fStar lam e q (3 / 2) V g h)
    (hb : IsBeforeScalingBurgers c₁ c₂ (3 / 2) V g) :
    IsRepairedL236 M fStar lam e q c₁ c₂ V g h := by
  intro p hp; obtain ⟨hgx, _, hhx, hpde⟩ := hs p hp; obtain ⟨_, hgt, hb_eq⟩ := hb p hp
  refine ⟨hgx, hhx, fun i ↦ ?_⟩
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ ((3 / 2 : ℝ) - 1))
      ((1 / 2 : ℝ) * p.2 ^ (-(1 / 2 : ℝ))) p.2 := ((hasDerivAt_id' p.2).rpow_const
      (p := (3 / 2 : ℝ) - 1) (Or.inl (hV p hp).ne')).congr_deriv (by norm_num)
  have hcomp_i := congr_fun hpde i
  rw [((hgt.hasDerivAt.smul_const e).fun_add (hpow.smul_const q)).deriv] at hcomp_i
  simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hcomp_i
  have hdt : deriv (fun s ↦ g (p.1, s)) p.2 = -c₁ * p.2 ^ (1 / 2 : ℝ) *
      deriv (fun y ↦ g (y, p.2)) p.1 + c₂ * g p * deriv (fun y ↦ g (y, p.2)) p.1 := by
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] at hb_eq; linarith
  rw [hdt, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] at hcomp_i; linarith

/-- Repaired integrated matching equation on `Ω ×ˢ T` (`Ω` convex). -/
theorem integrated_qi_eq_repaired {N : ℕ}
    {M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ} {fStar : Fin N → ℝ} {lam : ℝ}
    {e q : Fin N → ℝ} {c₁ c₂ : ℝ} {Ω T : Set ℝ} {g : ℝ × ℝ → ℝ}
    {h : ℝ × ℝ → Fin N → ℝ} (hΩ : Convex ℝ Ω)
    (hrep : IsRepairedL236 M fStar lam e q c₁ c₂ (Ω ×ˢ T) g h) :
    ∃ G : Fin N → ℝ → ℝ, ∀ τ ∈ T, ∀ xbar ∈ Ω, ∀ i : Fin N,
      G i τ + repairedIntegratedLHS M fStar lam e q c₁ c₂ g h (xbar, τ) i =
        -(1 / 2 : ℝ) * q i * xbar * τ ^ (-(1 / 2 : ℝ)) := by
  classical
  by_cases hΩ_ne : Ω.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hΩ_ne
    refine ⟨fun i τ ↦ -(repairedIntegratedLHS M fStar lam e q c₁ c₂ g h (x₀, τ) i +
        (1 / 2 : ℝ) * q i * x₀ * τ ^ (-(1 / 2 : ℝ))), fun τ hτ xbar hxbar i ↦ ?_⟩
    let φ : ℝ → ℝ := fun y ↦ repairedIntegratedLHS M fStar lam e q c₁ c₂ g h (y, τ) i +
      (1 / 2 : ℝ) * q i * y * τ ^ (-(1 / 2 : ℝ))
    have hφ_diff : ∀ y ∈ Ω, DifferentiableAt ℝ φ y ∧ deriv φ y = 0 := fun y hy ↦ by
      obtain ⟨hgy, hhy, h236⟩ := hrep (y, τ) ⟨hy, hτ⟩
      have hdg := hgy.hasDerivAt; have hdh := hhy.hasDerivAt
      have ht1 := hdg.const_mul (-c₁ * e i * τ ^ (1 / 2 : ℝ))
      have ht2 : HasDerivAt (fun y ↦ c₂ * e i * (g (y, τ) ^ 2 / 2))
          (c₂ * e i * g (y, τ) * deriv (fun z ↦ g (z, τ)) y) y :=
        (((hdg.pow 2).div_const 2).const_mul (c₂ * e i)).congr_deriv (by simp; ring)
      have ht3 := hasDerivAt_pi_apply (hasDerivAt_mulVec_const (M fStar - lam • 1) hdh) i
      have ht4 : HasDerivAt (fun y ↦ ∑ j : Fin N, ∑ k : Fin N, matDerivEntry M fStar i j k *
          ((1 / 2 : ℝ) * e k * g (y, τ) + q k * τ ^ (1 / 2 : ℝ)) * g (y, τ) * e j)
          (∑ j : Fin N, ∑ k : Fin N, matDerivEntry M fStar i j k *
            (e k * g (y, τ) + q k * τ ^ (1 / 2 : ℝ)) * deriv (fun z ↦ g (z, τ)) y * e j) y :=
        HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun k _ ↦
          ((((hdg.const_mul ((1 / 2 : ℝ) * e k)).add_const (q k * τ ^ (1 / 2 : ℝ))).const_mul
            (matDerivEntry M fStar i j k)).fun_mul hdg |>.mul_const (e j)).congr_deriv (by ring)
      have ht5 : HasDerivAt (fun y ↦ (1 / 2 : ℝ) * q i * y * τ ^ (-(1 / 2 : ℝ)))
          ((1 / 2 : ℝ) * q i * τ ^ (-(1 / 2 : ℝ))) y := by
        simpa using
          ((hasDerivAt_id' y).const_mul ((1 / 2 : ℝ) * q i)).mul_const (τ ^ (-(1 / 2 : ℝ)))
      have hφ_has' : HasDerivAt φ _ y := (((ht1.fun_add ht2).fun_add ht3).fun_add ht4).fun_add ht5
      have hquad : (quadraticFluxVector M fStar (g (y, τ) • e + τ ^ (1 / 2 : ℝ) • q)
            (deriv (fun z ↦ g (z, τ)) y • e)) i = ∑ j : Fin N, ∑ k : Fin N,
          matDerivEntry M fStar i j k *
            (e k * g (y, τ) + q k * τ ^ (1 / 2 : ℝ)) * deriv (fun z ↦ g (z, τ)) y * e j := by
        simp only [quadraticFluxVector_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      have h236i := h236 i; rw [hquad] at h236i
      exact ⟨hφ_has'.differentiableAt, by rw [hφ_has'.deriv]; linarith⟩
    have hconst := hΩ.norm_image_sub_le_of_norm_deriv_le (fun y hy ↦ (hφ_diff y hy).1)
      (fun y hy ↦ by rw [(hφ_diff y hy).2, norm_zero]) hx₀ hxbar
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hconst; dsimp [φ] at hconst; linarith
  · exact ⟨0, fun τ _ xbar hxbar _ ↦ False.elim (hΩ_ne ⟨xbar, hxbar⟩)⟩

/-- Single-offset obstruction in asymptotic matching: at a single offset `Δ₀`, `q ≠ 0` can
satisfy the global substituted-expansion, Burgers, and integrated matching systems on `{τ > 0}`
together with single-offset convergence as `τ → 0⁺` by absorbing `-(1/2) qᵢ Δ₀ τ^(-1/2)` into
`Gᵢ(τ)`. -/
theorem exists_nonzero_q_of_single_offset (Δ₀ : ℝ) :
    ∃ (M : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (fStar : Fin 2 → ℝ) (lam : ℝ)
      (e eL q : Fin 2 → ℝ) (c₁ c₂ : ℝ) (g : ℝ × ℝ → ℝ) (h : ℝ × ℝ → Fin 2 → ℝ)
      (G : Fin 2 → ℝ → ℝ), IsStrictlyHyperbolicMatrix (M fStar) ∧ M fStar *ᵥ e = lam • e ∧
      eL ᵥ* M fStar = lam • eL ∧ eL ⬝ᵥ e ≠ 0 ∧ q ⬝ᵥ eL = 0 ∧ q ≠ 0 ∧
      c₁ = similarityConstantC1 M fStar e eL q ∧ c₂ = similarityConstant M fStar e eL ∧
      IsSubstitutedExpansion M fStar lam e q (3 / 2) {p : ℝ × ℝ | 0 < p.2} g h ∧
      IsBeforeScalingBurgers c₁ c₂ (3 / 2) {p : ℝ × ℝ | 0 < p.2} g ∧
      IsRepairedL236 M fStar lam e q c₁ c₂ {p : ℝ × ℝ | 0 < p.2} g h ∧
      (∀ τ : ℝ, 0 < τ → ∀ xbar : ℝ, ∀ i : Fin 2, G i τ +
        repairedIntegratedLHS M fStar lam e q c₁ c₂ g h (xbar, τ) i =
          -(1 / 2 : ℝ) * q i * xbar * τ ^ (-(1 / 2 : ℝ))) ∧
      (∃ Cg : ℝ, ∀ᶠ τ in 𝓝[>] 0, |g (Δ₀, τ)| ≤ Cg) ∧ (∀ τ : ℝ, h (Δ₀, τ) = 0) ∧
      (∃ f₀ : Fin 2 → ℝ, Tendsto (fun τ ↦ expansionAnsatz g q h e (3 / 2) Δ₀ τ)
        (𝓝[>] 0) (𝓝 f₀)) := by
  let M : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun v ↦ Matrix.diagonal ![-v 0, (1 : ℝ)]
  let e : Fin 2 → ℝ := ![1, 0]; let eL : Fin 2 → ℝ := ![1, 0]; let q : Fin 2 → ℝ := ![0, 1]
  let g := scaledBurgersG 0 1 1
  let h : ℝ × ℝ → Fin 2 → ℝ := fun p ↦ ![0, -(1 / 2 : ℝ) * (p.1 - Δ₀) * p.2 ^ (-(1 / 2 : ℝ))]
  let G : Fin 2 → ℝ → ℝ := fun i τ ↦ if i = 0 then 0 else -(1 / 2 : ℝ) * Δ₀ * τ ^ (-(1 / 2 : ℝ))
  have hsh : IsStrictlyHyperbolicMatrix (M 0) :=
    (show M 0 = Matrix.diagonal ![(0 : ℝ), 1] by ext i j; fin_cases i <;> fin_cases j <;> simp [M])
      ▸ isStrictlyHyperbolicMatrix_diagonal fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> first | rfl | norm_num at hab
  have hderiv : ∀ i j k : Fin 2,
      matDerivEntry M 0 i j k = if i = 0 ∧ j = 0 ∧ k = 0 then -1 else 0 := by
    let p0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
    have hM00 : fderiv ℝ (fun v : Fin 2 → ℝ ↦ M v 0 0) 0 = -p0 := (show (fun v : Fin 2 → ℝ ↦
      M v 0 0) = ⇑(-p0) from funext fun v ↦ by simp [M, p0]) ▸ (-p0).hasFDerivAt.fderiv
    intro i j k; rw [matDerivEntry_apply]; fin_cases i <;> fin_cases j <;> fin_cases k
    · change (fderiv ℝ (fun v : Fin 2 → ℝ ↦ M v 0 0) 0) (Pi.single 0 1) = -1; rw [hM00]; simp [p0]
    · change (fderiv ℝ (fun v : Fin 2 → ℝ ↦ M v 0 0) 0) (Pi.single 1 1) = 0; rw [hM00]; simp [p0]
    all_goals simp [M]
  have hburg : IsBeforeScalingBurgers 0 1 (3 / 2) {p : ℝ × ℝ | 0 < p.2} g :=
    scaledBurgersG_solves_beforeScalingBurgers zero_lt_one one_ne_zero
  have hsub : IsSubstitutedExpansion M 0 0 e q (3 / 2) {p : ℝ × ℝ | 0 < p.2} g h := by
    intro p (hp : 0 < p.2); obtain ⟨hgx, hgt, hb_eq⟩ := hburg p hp
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ ((3 / 2 : ℝ) - 1))
        ((1 / 2 : ℝ) * p.2 ^ (-(1 / 2 : ℝ))) p.2 := ((hasDerivAt_id' p.2).rpow_const
        (p := (3 / 2 : ℝ) - 1) (Or.inl hp.ne')).congr_deriv (by norm_num)
    have hgt_vec : HasDerivAt (fun s ↦ g (p.1, s) • e + s ^ ((3 / 2 : ℝ) - 1) • q)
        (deriv (fun s ↦ g (p.1, s)) p.2 • e + ((1 / 2 : ℝ) * p.2 ^ (-(1 / 2 : ℝ))) • q) p.2 :=
      (hgt.hasDerivAt.smul_const e).fun_add (hpow.smul_const q)
    have hhx : HasDerivAt (fun y ↦ h (y, p.2)) ![0, -(1 / 2 : ℝ) * p.2 ^ (-(1 / 2 : ℝ))] p.1 := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · simpa [h] using hasDerivAt_const p.1 (0 : ℝ)
      · simpa [h] using (((hasDerivAt_id' p.1).sub_const Δ₀).const_mul (-(1 / 2 : ℝ))).mul_const
          (p.2 ^ (-(1 / 2 : ℝ)))
    refine ⟨hgx, hgt_vec.differentiableAt, hhx.differentiableAt, ?_⟩
    rw [hgt_vec.deriv, hhx.deriv]; ext i; simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, quadraticFluxVector_apply, hderiv]
    fin_cases i
    · simp [M, e, q, Matrix.mulVec_diagonal, Fin.sum_univ_two]
      simp only [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] at hb_eq; linarith
    · simp [M, e, q, Matrix.mulVec_diagonal]
  have hrep : IsRepairedL236 M 0 0 e q 0 1 {p : ℝ × ℝ | 0 < p.2} g h :=
    substituted_after_beforeScaling_repaired (fun _ hp ↦ hp) hsub hburg
  have hh_zero : ∀ τ : ℝ, h (Δ₀, τ) = 0 := fun τ ↦ by ext i; fin_cases i <;> simp [h]
  obtain ⟨Cg, _, hCg⟩ := scaledBurgersG_eventually_bounded_nhdsGT_zero (c₁ := 0)
    (by norm_num : (0 : ℝ) < 1) one_ne_zero Δ₀
  have hrpow_lim : Tendsto (fun τ : ℝ ↦ τ ^ ((3 / 2 : ℝ) - 1)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) - 1 ≠ 0)] using
      (((continuous_id : Continuous (id : ℝ → ℝ)).rpow_const fun _ ↦
        Or.inr (by norm_num : (0 : ℝ) ≤ (3 / 2 : ℝ) - 1)).continuousAt (x := (0 : ℝ))).tendsto
      |>.mono_left nhdsWithin_le_nhds
  have hf0_lim : Tendsto (fun τ ↦ expansionAnsatz g q h e (3 / 2) Δ₀ τ) (𝓝[>] 0)
      (𝓝 (signedCbrt (-Δ₀ / (1 * 1)) • e + (0 : ℝ) • q + 0)) := by
    simp only [expansionAnsatz_apply, hh_zero]
    exact (((tendsto_scaledBurgersG_nhdsGT_zero (c₁ := 0) (c₂ := 1) (K := 1) zero_lt_one
      one_ne_zero Δ₀).smul_const e).add (hrpow_lim.smul_const q)).add tendsto_const_nhds
  refine ⟨M, 0, 0, e, eL, q, 0, 1, g, h, G, hsh,
    by ext i; fin_cases i <;> simp [M, e, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
    by ext i; fin_cases i <;> simp [M, eL, Matrix.vecMul, dotProduct, Fin.sum_univ_two],
    by simp [dotProduct, eL, e, Fin.sum_univ_two], by simp [dotProduct, q, eL, Fin.sum_univ_two],
    fun h0 ↦ one_ne_zero (congr_fun h0 1),
    by simp only [similarityConstantC1_def, Fin.sum_univ_two, hderiv]; simp [eL, e, q, dotProduct],
    by simp only [similarityConstant_def, Fin.sum_univ_two, hderiv]; simp [eL, e, dotProduct],
    hsub, hburg, hrep, fun τ _ xbar i ↦ ?_, ⟨Cg, hCg⟩, hh_zero, ⟨_, hf0_lim⟩⟩
  simp only [repairedIntegratedLHS, hderiv]; fin_cases i <;>
    · simp [G, Fin.sum_univ_two, Matrix.mulVec_diagonal, M, e, q, h]; ring

private lemma abs_repairedIntegratedLHS_le {N : ℕ} {M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    {fStar : Fin N → ℝ} {lam : ℝ} {e q : Fin N → ℝ} {c₁ c₂ Δ Cg Ch : ℝ} {g : ℝ × ℝ → ℝ}
    {h : ℝ × ℝ → Fin N → ℝ} (i : Fin N) (hg_b : ∀ᶠ τ in 𝓝[>] 0, |g (Δ, τ)| ≤ Cg)
    (hh_b : ∀ᶠ τ in 𝓝[>] 0, ‖h (Δ, τ)‖ ≤ Ch) :
    ∃ B : ℝ, ∀ᶠ τ in 𝓝[>] 0, |repairedIntegratedLHS M fStar lam e q c₁ c₂ g h (Δ, τ) i| ≤ B := by
  let Cg' := max Cg 0; let Ch' := max Ch 0
  refine ⟨|c₁| * |e i| * Cg' + |c₂| * |e i| * (Cg' ^ 2 / 2) + (∑ j : Fin N,
    |M fStar i j - lam * (1 : Matrix (Fin N) (Fin N) ℝ) i j| * Ch') + ∑ j : Fin N, ∑ k : Fin N,
      |matDerivEntry M fStar i j k| * ((1 / 2 : ℝ) * |e k| * Cg' + |q k|) * Cg' * |e j|, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hg_b, hh_b, Filter.Eventually.mono
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)) fun _ h ↦ h.le] with
    τ (hτ : 0 < τ) hgb hhb hτ_le
  have hτ12 := Real.rpow_le_one hτ.le hτ_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hτ12_nn := Real.rpow_nonneg hτ.le (1 / 2 : ℝ)
  have hg' := hgb.trans (le_max_left Cg 0); have hh' := hhb.trans (le_max_left Ch 0)
  have hm_bd : |((M fStar - lam • 1) *ᵥ h (Δ, τ)) i| ≤
      ∑ j : Fin N, |M fStar i j - lam * (1 : Matrix (Fin N) (Fin N) ℝ) i j| * Ch' := by
    rw [Matrix.mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (h (Δ, τ)) j).trans hh') (abs_nonneg _)
  have hq_bd : |∑ j : Fin N, ∑ k : Fin N, matDerivEntry M fStar i j k *
        ((1 / 2 : ℝ) * e k * g (Δ, τ) + q k * τ ^ (1 / 2 : ℝ)) * g (Δ, τ) * e j| ≤
      ∑ j : Fin N, ∑ k : Fin N, |matDerivEntry M fStar i j k| *
        ((1 / 2 : ℝ) * |e k| * Cg' + |q k|) * Cg' * |e j| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
    simp only [abs_mul]
    have hmid : |(1 / 2 : ℝ) * e k * g (Δ, τ) + q k * τ ^ (1 / 2 : ℝ)| ≤
        (1 / 2 : ℝ) * |e k| * Cg' + |q k| := by
      have hstep : (1 / 2 : ℝ) * |e k| * |g (Δ, τ)| + |q k| * τ ^ (1 / 2 : ℝ) ≤
          (1 / 2 : ℝ) * |e k| * Cg' + |q k| * 1 := by gcongr
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_mul, abs_of_nonneg hτ12_nn]
      exact hstep.trans_eq (by ring)
    exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hmid (abs_nonneg _))
      hg' (abs_nonneg _) (by positivity)) (abs_nonneg _)
  have ht1 : |-c₁ * e i * τ ^ (1 / 2 : ℝ) * g (Δ, τ)| ≤ |c₁| * |e i| * Cg' := by
    have hstep : |c₁| * |e i| * τ ^ (1 / 2 : ℝ) * |g (Δ, τ)| ≤ |c₁| * |e i| * 1 * Cg' := by gcongr
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg hτ12_nn]; exact hstep.trans_eq (by ring)
  have ht2 : |c₂ * e i * (g (Δ, τ) ^ 2 / 2)| ≤ |c₂| * |e i| * (Cg' ^ 2 / 2) := by
    rw [abs_mul, abs_mul, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; gcongr
  dsimp only [repairedIntegratedLHS]
  exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _)
    le_rfl)) le_rfl)).trans (add_le_add (add_le_add (add_le_add ht1 ht2) hm_bd) hq_bd)

/-- Repaired deduction of `q = 0` (`main.tex` line 244) from two distinct offsets `Δ₁ ≠ Δ₂`. -/
theorem q_eq_zero_of_two_offsets {N : ℕ} {M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    {fStar : Fin N → ℝ} {lam : ℝ} {e q : Fin N → ℝ} {c₁ c₂ Δ₁ Δ₂ : ℝ} {g : ℝ × ℝ → ℝ}
    {h : ℝ × ℝ → Fin N → ℝ} {G : Fin N → ℝ → ℝ} (hΔ : Δ₁ ≠ Δ₂)
    (heq₁ : ∀ᶠ τ in 𝓝[>] 0, ∀ i : Fin N, G i τ + repairedIntegratedLHS M fStar lam e q c₁ c₂
      g h (Δ₁, τ) i = -(1 / 2 : ℝ) * q i * Δ₁ * τ ^ (-(1 / 2 : ℝ)))
    (heq₂ : ∀ᶠ τ in 𝓝[>] 0, ∀ i : Fin N, G i τ + repairedIntegratedLHS M fStar lam e q c₁ c₂
      g h (Δ₂, τ) i = -(1 / 2 : ℝ) * q i * Δ₂ * τ ^ (-(1 / 2 : ℝ)))
    (hg₁ : ∃ C : ℝ, ∀ᶠ τ in 𝓝[>] 0, |g (Δ₁, τ)| ≤ C)
    (hg₂ : ∃ C : ℝ, ∀ᶠ τ in 𝓝[>] 0, |g (Δ₂, τ)| ≤ C)
    (hh₁ : ∃ C : ℝ, ∀ᶠ τ in 𝓝[>] 0, ‖h (Δ₁, τ)‖ ≤ C)
    (hh₂ : ∃ C : ℝ, ∀ᶠ τ in 𝓝[>] 0, ‖h (Δ₂, τ)‖ ≤ C) : q = 0 := by
  obtain ⟨Cg₁, hCg₁⟩ := hg₁; obtain ⟨Cg₂, hCg₂⟩ := hg₂
  obtain ⟨Ch₁, hCh₁⟩ := hh₁; obtain ⟨Ch₂, hCh₂⟩ := hh₂
  ext i; rw [Pi.zero_apply]
  obtain ⟨B₁, hB₁⟩ := abs_repairedIntegratedLHS_le (M := M) (fStar := fStar) (lam := lam)
    (e := e) (q := q) (c₁ := c₁) (c₂ := c₂) i hCg₁ hCh₁
  obtain ⟨B₂, hB₂⟩ := abs_repairedIntegratedLHS_le (M := M) (fStar := fStar) (lam := lam)
    (e := e) (q := q) (c₁ := c₁) (c₂ := c₂) i hCg₂ hCh₂
  by_contra hqi; let coeff := |-(1 / 2 : ℝ) * q i * (Δ₁ - Δ₂)|
  have hcoeff : 0 < coeff :=
    abs_pos.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hqi) (sub_ne_zero.mpr hΔ))
  have hbd_ev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), coeff * τ ^ (-(1 / 2 : ℝ)) ≤ B₁ + B₂ := by
    filter_upwards [self_mem_nhdsWithin, heq₁, heq₂, hB₁, hB₂] with τ (hτ : 0 < τ) h1 h2 hb1 hb2
    have hdiff : -(1 / 2 : ℝ) * q i * (Δ₁ - Δ₂) * τ ^ (-(1 / 2 : ℝ)) =
        repairedIntegratedLHS M fStar lam e q c₁ c₂ g h (Δ₁, τ) i -
          repairedIntegratedLHS M fStar lam e q c₁ c₂ g h (Δ₂, τ) i := by
      have := h1 i; have := h2 i; linarith
    exact (show coeff * τ ^ (-(1 / 2 : ℝ)) =
      |repairedIntegratedLHS M fStar lam e q c₁ c₂ g h (Δ₁, τ) i -
        repairedIntegratedLHS M fStar lam e q c₁ c₂ g h (Δ₂, τ) i| by
      rw [← hdiff, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hτ _)]).trans_le
      ((abs_sub _ _).trans (add_le_add hb1 hb2))
  have hinv_top : Tendsto (fun τ : ℝ ↦ τ ^ (-(1 / 2 : ℝ))) (𝓝[>] 0) atTop :=
    ((tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      Real.sqrt (by simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds)
      (Filter.Eventually.mono self_mem_nhdsWithin fun _ hτ ↦ Real.sqrt_pos.mpr hτ))).congr'
      (Filter.Eventually.mono self_mem_nhdsWithin fun τ (hτ : 0 < τ) ↦ by
        rw [Function.comp_apply, Real.sqrt_eq_rpow, ← Real.rpow_neg hτ.le]))
  obtain ⟨τ, _, _⟩ :=
    ((Tendsto.const_mul_atTop hcoeff hinv_top).eventually_ge_atTop (B₁ + B₂ + 1)).and hbd_ev
      |>.exists; linarith

end BurgersRescalingAndMatching

end Papers.arxiv_2511_00672
end
end
