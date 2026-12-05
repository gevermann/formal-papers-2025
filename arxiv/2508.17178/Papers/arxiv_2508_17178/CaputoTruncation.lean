module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shipeng Li, Hengfei Ding, "A Relaxed
   Step-Ratio Constraint for Time-Fractional Cahn--Hilliard Equations: Analysis and
   Computation", arXiv:2508.17178, https://arxiv.org/abs/2508.17178v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2508_17178.CaputoIdentities

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Nonuniform L2 Caputo Truncation Error Analysis and Power-Law Verification

This module proves the temporal truncation error estimate for the nonuniform L2 discrete Caputo
operator on $C^3[0, T]$ for arbitrary nonuniform temporal meshes and verifies the analytical
power-law test case on the specialized cubic nonuniform mesh (`arXiv:2508.17178v1`, Sections 2
and 5.1), re-exporting `CaputoIdentities`, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_17178.sSup_abs_iteratedDeriv_eq_within`,
  `Papers.arxiv_2508_17178.abs_caputoTruncationError_one_le`,
  `Papers.arxiv_2508_17178.abs_caputoTruncationError_of_two_le`,
  `Papers.arxiv_2508_17178.abs_caputoTruncationError_le`: nonuniform L2 Caputo truncation
  error bounds of order $\tau_1^{2-\alpha}$ ($n = 1$) and $\tau_{\max}^{3-\alpha}$ ($n \ge 2$).
* `Papers.arxiv_2508_17178.example51Func`, `Papers.arxiv_2508_17178.contDiffOn_example51Func`,
  `Papers.arxiv_2508_17178.caputoDeriv_example51Func`,
  `Papers.arxiv_2508_17178.caputoDeriv_example51Func'`,
  `Papers.arxiv_2508_17178.abs_caputoTruncationError_example51Func_cubicMesh_le`: regularity,
  exact Caputo fractional derivative, and cubic-mesh truncation bound for $w(t) = t^{3+\alpha}$.

## Source correspondence

* `JCP.tex` (`arXiv:2508.17178v1`):
  * `\label{Th.2.1}` (L285--366): truncation error estimate for the nonuniform L2 Caputo scheme.
  * `\label{ex.5.1}` (L1135--1144): analytical test function $w(t) = t^{3+\alpha}$ on $[0, 1]$.

## Formalization Notes

None. Splitting the pointwise kernel majorant at $t_n - \tau_{\max}$ establishes the exact stated
constant $(3\alpha + 1) / (12\Gamma(2 - \alpha))$ of `\label{Th.2.1}` unconditionally for every
`TemporalMesh` without any adjacent step-ratio restriction.
-/

public section

namespace Papers.arxiv_2508_17178

open Filter MeasureTheory Polynomial Set
open scoped Topology

/-! ### 1. Truncation Error Bounds on $C^3[0, T]$ -/

section TruncationError

variable {N : ℕ} {T : ℝ}

private lemma integral_Ioo_sub_rpow {a b tn p : ℝ} (hab : a ≤ b) (hp : -1 < p) :
    (∫ s in Ioo a b, (tn - s) ^ p) = ((tn - a) ^ (p + 1) - (tn - b) ^ (p + 1)) / (p + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ p) tn, integral_rpow (Or.inl hp)]

private lemma integrableOn_Ioo_sub_rpow {a b tn p : ℝ} (hab : a ≤ b) (hp : -1 < p) :
    IntegrableOn (fun s ↦ (tn - s) ^ p) (Ioo a b) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp
    (by simpa [sub_sub_cancel] using
      (intervalIntegral.intervalIntegrable_rpow' hp (a := tn - a) (b := tn - b)).comp_sub_left tn)

private lemma mul_rpow_one_sub {x α : ℝ} (hx : 0 ≤ x) (hα1 : α < 1) :
    x * x ^ (1 - α) = x ^ (2 - α) := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp [Real.zero_rpow (by linarith : 2 - α ≠ 0)]
  · rw [← Real.rpow_one_add' hpos.le (by linarith)]; congr 1; ring

private lemma rpow_mul_self_eq {x p : ℝ} (hx : 0 < x) : x ^ p * x = x ^ (p + 1) :=
  (Real.rpow_add_one hx.ne' p).symm

private lemma continuousOn_sub_rpow (s : Set ℝ) {tn p : ℝ} (hs : ∀ x ∈ s, x < tn) :
    ContinuousOn (fun x : ℝ ↦ (tn - x) ^ p) s :=
  ContinuousOn.rpow_const (s := s) (continuous_const.sub continuous_id).continuousOn
    fun x hx ↦ Or.inl (sub_pos.mpr (hs x hx)).ne'

private lemma integrableOn_sub_rpow_mul {a b tn α : ℝ} (hab : a ≤ b) (hbtn : b ≤ tn)
    (hα1 : α < 1) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) :
    IntegrableOn (fun s ↦ (tn - s) ^ (-α) * g s) (Ioo a b) := by
  have hcomp := isCompact_Icc.image_of_continuousOn hg.norm
  set M₀ := sSup ((fun t ↦ |g t|) '' Icc a b)
  refine Integrable.mono'
    ((integrableOn_Ioo_sub_rpow (tn := tn) hab (by linarith : -1 < -α)).const_mul M₀)
    (((continuousOn_sub_rpow (Ioo a b) fun _ hx ↦ lt_of_lt_of_le hx.2 hbtn).mul
      (hg.mono Ioo_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have htnx : 0 < tn - x := sub_pos.mpr (lt_of_lt_of_le hx.2 hbtn)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos htnx _), mul_comm M₀]
  exact mul_le_mul_of_nonneg_left
    (le_csSup hcomp.bddAbove ⟨x, Ioo_subset_Icc_self hx, rfl⟩) (Real.rpow_nonneg htnx.le _)

private lemma iteratedDeriv_eq_within_of_mem_Ioo {w : ℝ → ℝ} {T x : ℝ} (hx : x ∈ Ioo 0 T)
    (m : ℕ) : iteratedDeriv m w x = iteratedDerivWithin m w (Icc 0 T) x := by
  induction m generalizing x with
  | zero => simp [iteratedDerivWithin_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDerivWithin_succ]
    have hev : iteratedDeriv k w =ᶠ[𝓝 x] iteratedDerivWithin k w (Icc 0 T) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun _ hy ↦ ih hy
    rw [hev.deriv_eq,
      derivWithin_of_mem_nhds (mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self)]

private lemma abs_iteratedDeriv_le_within {w : ℝ → ℝ} {T t : ℝ} (hT : 0 < T) {m : ℕ}
    (hw : ContDiffOn ℝ m w (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    |iteratedDeriv m w t| ≤ |iteratedDerivWithin m w (Icc 0 T) t| := by
  rcases m with _ | k
  · simp [iteratedDerivWithin_zero]
  · rw [iteratedDeriv_succ, iteratedDerivWithin_succ]
    by_cases hdiff : DifferentiableAt ℝ (iteratedDeriv k w) t
    · have hk_cont := hw.continuousOn_iteratedDerivWithin
        (by exact_mod_cast Nat.le_succ k) (uniqueDiffOn_Icc hT)
      have hk_diff := hw.differentiableOn_iteratedDerivWithin
        (by exact_mod_cast Nat.lt_succ_self k) (uniqueDiffOn_Icc hT)
      have hneBot : (𝓝[Ioo 0 T] t).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hT.ne]; exact ht)
      have heq_t : iteratedDeriv k w t = iteratedDerivWithin k w (Icc 0 T) t :=
        tendsto_nhds_unique_of_eventuallyEq
          (hdiff.continuousAt.continuousWithinAt.mono_left
            (nhdsWithin_mono t Ioo_subset_Icc_self))
          ((hk_cont t ht).mono_left (nhdsWithin_mono t Ioo_subset_Icc_self))
          (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun _ hx ↦
            iteratedDeriv_eq_within_of_mem_Ioo hx k)
      have hud : UniqueDiffWithinAt ℝ (Ioo 0 T) t := by
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · exact (uniqueDiffWithinAt_Ioi (0 : ℝ)).inter (Iio_mem_nhds hT)
        · rcases eq_or_lt_of_le ht.2 with hEqT | htT
          · rw [hEqT, show Ioo 0 T = Iio T ∩ Ioi 0 from Set.inter_comm (Ioi 0) (Iio T)]
            exact (uniqueDiffWithinAt_Iio T).inter (Ioi_mem_nhds hT)
          · exact isOpen_Ioo.uniqueDiffWithinAt ⟨ht0, htT⟩
      have heq_d := congrArg (fun f : ℝ →L[ℝ] ℝ ↦ f 1) (hud.eq
        hdiff.hasDerivAt.hasDerivWithinAt
        (((hk_diff t ht).hasDerivWithinAt.mono Ioo_subset_Icc_self).congr
          (fun _ hx ↦ iteratedDeriv_eq_within_of_mem_Ioo hx k) heq_t))
      simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at heq_d; rw [heq_d]
    · simp [deriv_zero_of_not_differentiableAt hdiff]

private lemma bddAbove_abs_iteratedDeriv {w : ℝ → ℝ} {T a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hbT : b ≤ T) {m : ℕ} (hw : ContDiffOn ℝ m w (Icc 0 T)) :
    BddAbove ((fun t ↦ |iteratedDeriv m w t|) '' Icc a b) := by
  have hT : 0 < T := lt_of_le_of_lt ha (lt_of_lt_of_le hab hbT)
  have hbddB := (isCompact_Icc.image_of_continuousOn
    (((hw.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hT)).mono
      (Icc_subset_Icc ha hbT)).norm)).bddAbove
  exact ⟨sSup ((fun t ↦ |iteratedDerivWithin m w (Icc 0 T) t|) '' Icc a b), fun _ ⟨t, ht, h⟩ ↦
    h ▸ (abs_iteratedDeriv_le_within hT hw (Icc_subset_Icc ha hbT ht)).trans
      (le_csSup hbddB ⟨t, ht, rfl⟩)⟩

/-- Equality of $\sup_{t \in [a, b]} |w^{(m)}(t)|$ and the within-interval supremum
$\sup_{t \in [a, b]} |w_{[0, T]}^{(m)}(t)|$ for $w \in C^m[0, T]$ and $0 \le a < b \le T$. -/
theorem sSup_abs_iteratedDeriv_eq_within {w : ℝ → ℝ} {T a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hbT : b ≤ T) {m : ℕ} (hw : ContDiffOn ℝ m w (Icc 0 T)) :
    sSup ((fun t ↦ |iteratedDeriv m w t|) '' Icc a b) =
      sSup ((fun t ↦ |iteratedDerivWithin m w (Icc 0 T) t|) '' Icc a b) := by
  have hT : 0 < T := lt_of_le_of_lt ha (lt_of_lt_of_le hab hbT)
  have hcont : ContinuousOn (fun t ↦ |iteratedDerivWithin m w (Icc 0 T) t|) (Icc a b) :=
    ((hw.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hT)).mono
      (Icc_subset_Icc ha hbT)).norm
  have hbddB := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  have hbddA := bddAbove_abs_iteratedDeriv ha hab hbT hw
  refine le_antisymm
    (csSup_le ⟨|iteratedDeriv m w a|, a, left_mem_Icc.mpr hab.le, rfl⟩ fun _ ⟨t, ht, h⟩ ↦
      h ▸ (abs_iteratedDeriv_le_within hT hw (Icc_subset_Icc ha hbT ht)).trans
        (le_csSup hbddB ⟨t, ht, rfl⟩))
    (csSup_le ⟨|iteratedDerivWithin m w (Icc 0 T) a|, a, left_mem_Icc.mpr hab.le, rfl⟩ ?_)
  rintro _ ⟨t, ht, rfl⟩
  have hsub : Icc a b ⊆ {x ∈ Icc a b |
      |iteratedDerivWithin m w (Icc 0 T) x| ≤
        sSup ((fun s ↦ |iteratedDeriv m w s|) '' Icc a b)} := by
    refine (by rw [closure_Ioo hab.ne] : Icc a b ⊆ closure (Ioo a b)).trans
      ((hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).closure_subset_iff.mpr ?_)
    intro x hx
    refine ⟨Ioo_subset_Icc_self hx, ?_⟩
    change |iteratedDerivWithin m w (Icc 0 T) x| ≤ _
    rw [← iteratedDeriv_eq_within_of_mem_Ioo ⟨lt_of_le_of_lt ha hx.1, lt_of_lt_of_le hx.2 hbT⟩ m]
    exact le_csSup hbddA ⟨x, Ioo_subset_Icc_self hx, rfl⟩
  exact (hsub ht).2

private lemma exists_deriv2_zero_of_three_roots {φ : ℝ → ℝ} {x₀ x₁ x₂ : ℝ}
    (hx₀₁ : x₀ < x₁) (hx₁₂ : x₁ < x₂)
    (hφ0 : ContinuousOn φ (Icc x₀ x₂)) (hφ1 : ContinuousOn (deriv φ) (Ioo x₀ x₂))
    (h0 : φ x₀ = 0) (h1 : φ x₁ = 0) (h2 : φ x₂ = 0) :
    ∃ ζ ∈ Ioo x₀ x₂, iteratedDeriv 2 φ ζ = 0 := by
  obtain ⟨ξ₀, hξ₀, hφ'₀⟩ :=
    exists_deriv_eq_zero hx₀₁ (hφ0.mono (Icc_subset_Icc_right hx₁₂.le)) (h0.trans h1.symm)
  obtain ⟨ξ₁, hξ₁, hφ'₁⟩ :=
    exists_deriv_eq_zero hx₁₂ (hφ0.mono (Icc_subset_Icc_left hx₀₁.le)) (h1.trans h2.symm)
  obtain ⟨ζ, hζ, hφ''⟩ := exists_deriv_eq_zero (hξ₀.2.trans hξ₁.1)
    (hφ1.mono fun _ hy ↦ ⟨lt_of_lt_of_le hξ₀.1 hy.1, lt_of_le_of_lt hy.2 hξ₁.2⟩)
    (hφ'₀.trans hφ'₁.symm)
  refine ⟨ζ, ⟨hξ₀.1.trans hζ.1, hζ.2.trans hξ₁.2⟩, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hφ''

private lemma exists_deriv3_zero_of_four_roots {φ : ℝ → ℝ} {x₀ x₁ x₂ x₃ : ℝ}
    (hx₀₁ : x₀ < x₁) (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ < x₃)
    (hφ0 : ContinuousOn φ (Icc x₀ x₃)) (hφ1 : ContinuousOn (deriv φ) (Ioo x₀ x₃))
    (hφ2 : ContinuousOn (iteratedDeriv 2 φ) (Ioo x₀ x₃))
    (h0 : φ x₀ = 0) (h1 : φ x₁ = 0) (h2 : φ x₂ = 0) (h3 : φ x₃ = 0) :
    ∃ ζ ∈ Ioo x₀ x₃, iteratedDeriv 3 φ ζ = 0 := by
  obtain ⟨ξ₀, hξ₀, hφ'₀⟩ := exists_deriv_eq_zero hx₀₁
    (hφ0.mono (Icc_subset_Icc_right (hx₁₂.le.trans hx₂₃.le))) (h0.trans h1.symm)
  obtain ⟨ξ₁, hξ₁, hφ'₁⟩ := exists_deriv_eq_zero hx₁₂
    (hφ0.mono (Icc_subset_Icc hx₀₁.le hx₂₃.le)) (h1.trans h2.symm)
  obtain ⟨ξ₂, hξ₂, hφ'₂⟩ := exists_deriv_eq_zero hx₂₃
    (hφ0.mono (Icc_subset_Icc_left (hx₀₁.le.trans hx₁₂.le))) (h2.trans h3.symm)
  have hsub : Icc ξ₀ ξ₂ ⊆ Ioo x₀ x₃ := fun _ hy ↦
    ⟨lt_of_lt_of_le hξ₀.1 hy.1, lt_of_le_of_lt hy.2 hξ₂.2⟩
  obtain ⟨ζ, hζ, hφ'''⟩ := exists_deriv2_zero_of_three_roots (hξ₀.2.trans hξ₁.1)
    (hξ₁.2.trans hξ₂.1) (hφ1.mono hsub)
    ((by simpa [iteratedDeriv_succ, iteratedDeriv_one] using hφ2 :
      ContinuousOn (deriv (deriv φ)) (Ioo x₀ x₃)).mono (Ioo_subset_Icc_self.trans hsub))
    hφ'₀ hφ'₁ hφ'₂
  exact ⟨ζ, ⟨hξ₀.1.trans hζ.1, hζ.2.trans hξ₂.2⟩, by rw [iteratedDeriv_succ']; exact hφ'''⟩

private lemma iteratedDeriv_two_affine (a b : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ a + b * t) = fun _ ↦ 0 := by
  have hd1 : deriv (fun t : ℝ ↦ a + b * t) = fun _ ↦ b :=
    funext fun t ↦ by simp [(((hasDerivAt_id' t).const_mul b).const_add a).deriv]
  rw [iteratedDeriv_succ', hd1, iteratedDeriv_one]; ext t; simp

private lemma iteratedDeriv_three_quad (a b c : ℝ) :
    iteratedDeriv 3 (fun t : ℝ ↦ a + b * t + c * t ^ 2) = fun _ ↦ 0 := by
  have hd1 : deriv (fun t : ℝ ↦ a + b * t + c * t ^ 2) = fun t ↦ b + c * (2 * t) :=
    funext fun t ↦ ((((hasDerivAt_id' t).const_mul b).const_add a).add
      (by simpa using (hasDerivAt_pow 2 t).const_mul c)).congr_deriv (by ring) |>.deriv
  rw [iteratedDeriv_succ', hd1]
  simpa [mul_assoc, mul_left_comm] using iteratedDeriv_two_affine b (c * 2)

private lemma iteratedDeriv_two_linearLagrange (M : TemporalMesh N T) (w : ℕ → ℝ) :
    iteratedDeriv 2 (fun t ↦ (linearLagrangePoly M w).eval t) = fun _ ↦ 0 := by
  rw [show (fun t ↦ (linearLagrangePoly M w).eval t) = fun t ↦
      ((-M.t 1) / (M.t 0 - M.t 1) * w 0 + (-M.t 0) / (M.t 1 - M.t 0) * w 1) +
        (w 0 / (M.t 0 - M.t 1) + w 1 / (M.t 1 - M.t 0)) * t from
    funext fun t ↦ by rw [linearLagrangePoly_eval]; ring]
  exact iteratedDeriv_two_affine _ _

private lemma iteratedDeriv_three_quadLagrange (M : TemporalMesh N T) (w : ℕ → ℝ)
    {k : ℕ} (hk : 1 ≤ k) :
    iteratedDeriv 3 (fun t ↦ (quadLagrangePoly M w k).eval t) = fun _ ↦ 0 := by
  set a₀ := w (k - 1); set a₁ := backDiff w k / M.step k
  set a₂ := (backDiff w (k + 1) / M.step (k + 1) - backDiff w k / M.step k) /
    (M.step k + M.step (k + 1))
  rw [show (fun t ↦ (quadLagrangePoly M w k).eval t) = fun t ↦
      (a₀ - a₁ * M.t (k - 1) + a₂ * M.t (k - 1) * M.t k) +
        (a₁ - a₂ * (M.t (k - 1) + M.t k)) * t + a₂ * t ^ 2 from funext fun t ↦ by
    rw [quadLagrangePoly_eval M w hk t]; dsimp only [a₀, a₁, a₂]; ring]
  exact iteratedDeriv_three_quad _ _ _

private lemma iteratedDeriv_two_quad_nodal (a b : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ (t - a) * (t - b)) = fun _ ↦ 2 := by
  have hd1 : deriv (fun t : ℝ ↦ (t - a) * (t - b)) = fun t ↦ (t - b) + (t - a) :=
    funext fun t ↦ ((((hasDerivAt_id' t).sub_const a).mul
      ((hasDerivAt_id' t).sub_const b)).congr_deriv (by ring)).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
  exact funext fun t ↦ ((((hasDerivAt_id' t).sub_const b).add
    ((hasDerivAt_id' t).sub_const a)).congr_deriv (by ring)).deriv

private lemma iteratedDeriv_three_cubic_nodal (a b c : ℝ) :
    iteratedDeriv 3 (fun t : ℝ ↦ (t - a) * (t - b) * (t - c)) = fun _ ↦ 6 := by
  have hd1 : deriv (fun t : ℝ ↦ (t - a) * (t - b) * (t - c)) =
      fun t ↦ ((t - b) + (t - a)) * (t - c) + (t - a) * (t - b) :=
    funext fun t ↦ (((((hasDerivAt_id' t).sub_const a).mul ((hasDerivAt_id' t).sub_const b)).mul
      ((hasDerivAt_id' t).sub_const c)).congr_deriv (by dsimp; ring)).deriv
  have hd2 : iteratedDeriv 2 (fun t : ℝ ↦ (t - a) * (t - b) * (t - c)) =
      fun t ↦ 2 * (t - c) + ((t - b) + (t - a)) + ((t - b) + (t - a)) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]; ext t
    exact ((((((hasDerivAt_id' t).sub_const b).add ((hasDerivAt_id' t).sub_const a)).mul
      ((hasDerivAt_id' t).sub_const c)).add
      (((hasDerivAt_id' t).sub_const a).mul ((hasDerivAt_id' t).sub_const b))).congr_deriv
      (by dsimp; ring)).deriv
  rw [iteratedDeriv_succ, hd2]; ext t
  have h2 := ((hasDerivAt_id' t).sub_const b).add ((hasDerivAt_id' t).sub_const a)
  exact (((((hasDerivAt_id' t).sub_const c).const_mul (2 : ℝ)).add h2).add h2).congr_deriv
    (by ring) |>.deriv

private lemma mesh_t_le_T (M : TemporalMesh N T) {k : ℕ} (hk : k ≤ N) : M.t k ≤ T := by
  have h := M.strictMono_t.monotone hk; rwa [M.t_end] at h

private lemma contDiff_linearLagrange_eval (M : TemporalMesh N T) (w : ℕ → ℝ) (m : WithTop ℕ∞) :
    ContDiff ℝ m (fun t ↦ (linearLagrangePoly M w).eval t) := by
  rw [show (fun t ↦ (linearLagrangePoly M w).eval t) = fun t ↦
      (t - M.t 1) / (M.t 0 - M.t 1) * w 0 + (t - M.t 0) / (M.t 1 - M.t 0) * w 1 from
    funext (linearLagrangePoly_eval M w)]
  exact (((contDiff_id.sub contDiff_const).div_const _).mul contDiff_const).add
    (((contDiff_id.sub contDiff_const).div_const _).mul contDiff_const)

private lemma contDiff_quadLagrange_eval (M : TemporalMesh N T) (w : ℕ → ℝ)
    {k : ℕ} (hk : 1 ≤ k) (m : WithTop ℕ∞) :
    ContDiff ℝ m (fun t ↦ (quadLagrangePoly M w k).eval t) := by
  rw [show (fun t ↦ (quadLagrangePoly M w k).eval t) = fun t ↦
      w (k - 1) + (backDiff w k / M.step k) * (t - M.t (k - 1)) +
        ((backDiff w (k + 1) / M.step (k + 1) - backDiff w k / M.step k) /
          (M.step k + M.step (k + 1))) * ((t - M.t (k - 1)) * (t - M.t k)) from
    funext (quadLagrangePoly_eval M w hk)]
  exact (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))).add
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).mul (contDiff_id.sub contDiff_const)))

private lemma linearLagrangePoly_eval_node (M : TemporalMesh N T) (w : ℝ → ℝ)
    {i : ℕ} (hi : i ∈ ({0, 1} : Finset ℕ)) :
    (linearLagrangePoly M (w ∘ M.t)).eval (M.t i) = w (M.t i) := by
  rw [linearLagrangePoly_def]
  exact Lagrange.eval_interpolate_at_node (w ∘ M.t) M.strictMono_t.injective.injOn hi

private lemma quadLagrangePoly_eval_node (M : TemporalMesh N T) (w : ℝ → ℝ)
    (k : ℕ) {i : ℕ} (hi : i ∈ ({k - 1, k, k + 1} : Finset ℕ)) :
    (quadLagrangePoly M (w ∘ M.t) k).eval (M.t i) = w (M.t i) := by
  rw [quadLagrangePoly_def]
  exact Lagrange.eval_interpolate_at_node (w ∘ M.t) M.strictMono_t.injective.injOn hi

private lemma abs_sub_linearLagrange_le (M : TemporalMesh N T) {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (Icc 0 T)) {s : ℝ} (hs : s ∈ Icc (M.t 0) (M.t 1)) :
    |w s - (linearLagrangePoly M (w ∘ M.t)).eval s| ≤
      (sSup ((fun t ↦ |iteratedDeriv 2 w t|) '' Icc (M.t 0) (M.t 1)) / 2) *
        |(s - M.t 0) * (s - M.t 1)| := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · rw [linearLagrangePoly_eval_node M w (by simp)]; simp
  rcases eq_or_lt_of_le hs.2 with rfl | hs1
  · rw [linearLagrangePoly_eval_node M w (by simp)]; simp
  generalize hL : linearLagrangePoly M (w ∘ M.t) = L
  have hL_node : ∀ i ∈ ({0, 1} : Finset ℕ), L.eval (M.t i) = w (M.t i) := fun i hi ↦
    hL ▸ linearLagrangePoly_eval_node M w hi
  have hL_cd : ContDiff ℝ 2 (fun t ↦ L.eval t) := hL ▸ contDiff_linearLagrange_eval M (w ∘ M.t) 2
  have hL_d2 : iteratedDeriv 2 (fun t ↦ L.eval t) = fun _ ↦ 0 :=
    hL ▸ iteratedDeriv_two_linearLagrange M (w ∘ M.t)
  generalize hc : (w s - L.eval s) / ((s - M.t 0) * (s - M.t 1)) = c
  have hwL : w s - L.eval s = c * ((s - M.t 0) * (s - M.t 1)) := by
    rw [← hc, div_mul_cancel₀ _ (mul_ne_zero (sub_ne_zero.mpr hs0.ne') (sub_ne_zero.mpr hs1.ne))]
  have hsub01 : Icc (M.t 0) (M.t 1) ⊆ Icc 0 T :=
    Icc_subset_Icc (M.t_nonneg 0) (mesh_t_le_T M M.pos_N)
  have hP_cd : ContDiff ℝ 2 (fun t ↦ (t - M.t 0) * (t - M.t 1)) :=
    (contDiff_id.sub contDiff_const).mul (contDiff_id.sub contDiff_const)
  set φ : ℝ → ℝ := fun t ↦ (w t - L.eval t) - c * ((t - M.t 0) * (t - M.t 1))
  have hφ_cd : ContDiffOn ℝ 2 φ (Icc (M.t 0) (M.t 1)) :=
    ((hw.mono hsub01).sub hL_cd.contDiffOn).sub (contDiff_const.mul hP_cd).contDiffOn
  have hφ1 : ContinuousOn (deriv φ) (Ioo (M.t 0) (M.t 1)) :=
    ((hφ_cd.mono Ioo_subset_Icc_self).derivWithin isOpen_Ioo.uniqueDiffOn
      (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn.congr
      (fun _ hx ↦ (derivWithin_of_isOpen isOpen_Ioo hx).symm)
  obtain ⟨ζ, hζ, hφ''⟩ := exists_deriv2_zero_of_three_roots hs0 hs1 hφ_cd.continuousOn hφ1
    (by simp [φ, hL_node 0 (by simp)]) (by simp [φ, hwL]) (by simp [φ, hL_node 1 (by simp)])
  have hwζ : ContDiffAt ℝ 2 w ζ :=
    (hw.mono hsub01).contDiffAt (mem_of_superset (Ioo_mem_nhds hζ.1 hζ.2) Ioo_subset_Icc_self)
  change iteratedDeriv 2
    (fun t ↦ (w t - L.eval t) - c * ((t - M.t 0) * (t - M.t 1))) ζ = 0 at hφ''
  rw [iteratedDeriv_fun_sub (hwζ.sub hL_cd.contDiffAt) (contDiffAt_const.mul hP_cd.contDiffAt),
    iteratedDeriv_fun_sub hwζ hL_cd.contDiffAt, iteratedDeriv_const_mul_field, hL_d2,
    iteratedDeriv_two_quad_nodal] at hφ''
  have hbdd := bddAbove_abs_iteratedDeriv (M.t_nonneg 0) (M.strictMono_t Nat.zero_lt_one)
    (mesh_t_le_T M M.pos_N) hw
  rw [hwL, abs_mul, show c = iteratedDeriv 2 w ζ / 2 by linarith, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (le_csSup hbdd ⟨ζ, Ioo_subset_Icc_self hζ, rfl⟩) (by norm_num))
    (abs_nonneg _)

private lemma abs_sub_quadLagrange_le (M : TemporalMesh N T) {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ 3 w (Icc 0 T)) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k + 1 ≤ N) {s : ℝ}
    (hs : s ∈ Icc (M.t (k - 1)) (M.t (k + 1))) :
    |w s - (quadLagrangePoly M (w ∘ M.t) k).eval s| ≤
      (sSup ((fun t ↦ |iteratedDeriv 3 w t|) '' Icc (M.t (k - 1)) (M.t (k + 1))) / 6) *
        |(s - M.t (k - 1)) * (s - M.t k) * (s - M.t (k + 1))| := by
  rcases eq_or_lt_of_le hs.1 with rfl | hsk0
  · rw [quadLagrangePoly_eval_node M w k (by simp)]; simp
  rcases eq_or_lt_of_le hs.2 with rfl | hsk2
  · rw [quadLagrangePoly_eval_node M w k (by simp)]; simp
  rcases eq_or_ne s (M.t k) with rfl | hsk1
  · rw [quadLagrangePoly_eval_node M w k (by simp)]; simp
  generalize hL : quadLagrangePoly M (w ∘ M.t) k = L
  have hL_node : ∀ i ∈ ({k - 1, k, k + 1} : Finset ℕ), L.eval (M.t i) = w (M.t i) := fun i hi ↦
    hL ▸ quadLagrangePoly_eval_node M w k hi
  have hL_cd : ContDiff ℝ 3 (fun t ↦ L.eval t) :=
    hL ▸ contDiff_quadLagrange_eval M (w ∘ M.t) hk1 3
  have hL_d3 : iteratedDeriv 3 (fun t ↦ L.eval t) = fun _ ↦ 0 :=
    hL ▸ iteratedDeriv_three_quadLagrange M (w ∘ M.t) hk1
  generalize hc : (w s - L.eval s) / ((s - M.t (k - 1)) * (s - M.t k) * (s - M.t (k + 1))) = c
  have hwL : w s - L.eval s = c * ((s - M.t (k - 1)) * (s - M.t k) * (s - M.t (k + 1))) := by
    rw [← hc, div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hsk0.ne')
      (sub_ne_zero.mpr hsk1)) (sub_ne_zero.mpr hsk2.ne))]
  have hsub_k : Icc (M.t (k - 1)) (M.t (k + 1)) ⊆ Icc 0 T :=
    Icc_subset_Icc (M.t_nonneg (k - 1)) (mesh_t_le_T M hkN)
  have hP_cd : ContDiff ℝ 3 (fun t ↦ (t - M.t (k - 1)) * (t - M.t k) * (t - M.t (k + 1))) :=
    ((contDiff_id.sub contDiff_const).mul (contDiff_id.sub contDiff_const)).mul
      (contDiff_id.sub contDiff_const)
  set φ : ℝ → ℝ :=
    fun t ↦ (w t - L.eval t) - c * ((t - M.t (k - 1)) * (t - M.t k) * (t - M.t (k + 1)))
  have hφ_cd : ContDiffOn ℝ 3 φ (Icc (M.t (k - 1)) (M.t (k + 1))) :=
    ((hw.mono hsub_k).sub hL_cd.contDiffOn).sub (contDiff_const.mul hP_cd).contDiffOn
  have hφ1_cd : ContDiffOn ℝ 2 (deriv φ) (Ioo (M.t (k - 1)) (M.t (k + 1))) :=
    ((hφ_cd.mono Ioo_subset_Icc_self).derivWithin isOpen_Ioo.uniqueDiffOn
      (by decide : (2 : WithTop ℕ∞) + 1 ≤ 3)).congr
      (fun _ hx ↦ (derivWithin_of_isOpen isOpen_Ioo hx).symm)
  have hφ2 : ContinuousOn (iteratedDeriv 2 φ) (Ioo (M.t (k - 1)) (M.t (k + 1))) := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using
      (hφ1_cd.derivWithin isOpen_Ioo.uniqueDiffOn
        (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn.congr
        (fun _ hx ↦ (derivWithin_of_isOpen isOpen_Ioo hx).symm)
  obtain ⟨ζ, hζ, hφ'''⟩ : ∃ ζ ∈ Ioo (M.t (k - 1)) (M.t (k + 1)), iteratedDeriv 3 φ ζ = 0 := by
    rcases lt_or_gt_of_ne hsk1 with hlt | hgt
    · exact exists_deriv3_zero_of_four_roots hsk0 hlt (M.strictMono_t (show k < k + 1 by omega))
        hφ_cd.continuousOn hφ1_cd.continuousOn hφ2
        (by simp [φ, hL_node (k - 1) (by simp)]) (by simp [φ, hwL])
        (by simp [φ, hL_node k (by simp)]) (by simp [φ, hL_node (k + 1) (by simp)])
    · exact exists_deriv3_zero_of_four_roots (M.strictMono_t (show k - 1 < k by omega)) hgt hsk2
        hφ_cd.continuousOn hφ1_cd.continuousOn hφ2
        (by simp [φ, hL_node (k - 1) (by simp)]) (by simp [φ, hL_node k (by simp)])
        (by simp [φ, hwL]) (by simp [φ, hL_node (k + 1) (by simp)])
  have hwζ : ContDiffAt ℝ 3 w ζ :=
    (hw.mono hsub_k).contDiffAt (mem_of_superset (Ioo_mem_nhds hζ.1 hζ.2) Ioo_subset_Icc_self)
  change iteratedDeriv 3
    (fun t ↦ (w t - L.eval t) - c * ((t - M.t (k - 1)) * (t - M.t k) * (t - M.t (k + 1)))) ζ = 0
    at hφ'''
  rw [iteratedDeriv_fun_sub (hwζ.sub hL_cd.contDiffAt) (contDiffAt_const.mul hP_cd.contDiffAt),
    iteratedDeriv_fun_sub hwζ hL_cd.contDiffAt, iteratedDeriv_const_mul_field, hL_d3,
    iteratedDeriv_three_cubic_nodal] at hφ'''
  have hbdd := bddAbove_abs_iteratedDeriv (M.t_nonneg (k - 1))
    (M.strictMono_t (show k - 1 < k + 1 by omega)) (mesh_t_le_T M hkN) hw
  rw [hwL, abs_mul, show c = iteratedDeriv 3 w ζ / 6 by linarith, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (le_csSup hbdd ⟨ζ, Ioo_subset_Icc_self hζ, rfl⟩) (by norm_num))
    (abs_nonneg _)

private lemma ibp_caputo_piece {a b tn α : ℝ} (hab : a < b) (hbtn : b ≤ tn) (hα0 : 0 < α)
    (hα1 : α < 1) {e e' : ℝ → ℝ} (he_cont : ContinuousOn e (Icc a b))
    (he'_cont : ContinuousOn e' (Icc a b)) (he_deriv : ∀ x ∈ Ioo a b, HasDerivAt e (e' x) x)
    (hea : e a = 0) (heb : e b = 0) :
    (∫ s in Ioo a b, (tn - s) ^ (-α) * e' s) =
      -α * ∫ s in Ioo a b, (tn - s) ^ (-α - 1) * e s := by
  have hcomp := isCompact_Icc.image_of_continuousOn he'_cont.norm
  set M₁ := sSup ((fun t ↦ |e' t|) '' Icc a b)
  have he'_bound : ∀ t ∈ Icc a b, ‖e' t‖ ≤ M₁ := fun t ht ↦ le_csSup hcomp.bddAbove ⟨t, ht, rfl⟩
  have he_lip : ∀ x ∈ Icc a b, |e x| ≤ M₁ * (b - x) := fun x hx ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2
      (he_cont.mono (Icc_subset_Icc_left hx.1))
      (fun y hy ↦ he_deriv y ⟨lt_of_le_of_lt hx.1 hy.1, hy.2⟩)
      ((he'_cont.mono (Icc_subset_Icc_left hx.1)).intervalIntegrable_of_Icc hx.2)
    rw [show |e x| = ‖∫ y in x..b, e' y‖ by rw [hftc, heb, zero_sub, Real.norm_eq_abs, abs_neg]]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ by
      rw [uIoc_of_le hx.2] at hy; exact he'_bound y ⟨hx.1.trans hy.1.le, hy.2⟩).trans_eq
      (by rw [abs_of_nonneg (sub_nonneg.mpr hx.2)])
  set f : ℝ → ℝ := fun x ↦ (tn - x) ^ (-α) * e x
  set g₁ : ℝ → ℝ := fun x ↦ (tn - x) ^ (-α - 1) * e x
  set g₂ : ℝ → ℝ := fun x ↦ (tn - x) ^ (-α) * e' x
  set f' : ℝ → ℝ := fun x ↦ α * g₁ x + g₂ x
  have hf_deriv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x := fun x hx ↦ by
    have htnx : 0 < tn - x := sub_pos.mpr (lt_of_lt_of_le hx.2 hbtn)
    have h1 : HasDerivAt (fun s ↦ tn - s) (-1) x := by simpa using (hasDerivAt_id' x).const_sub tn
    have h2 : HasDerivAt (fun s ↦ (tn - s) ^ (-α)) (α * (tn - x) ^ (-α - 1)) x := by
      convert h1.rpow_const (Or.inl htnx.ne') using 1; ring
    exact (h2.mul (he_deriv x hx)).congr_deriv (by simp [f', g₁, g₂]; ring)
  have hg₁_int : IntegrableOn g₁ (Ioo a b) := by
    refine Integrable.mono'
      ((integrableOn_Ioo_sub_rpow (tn := b) hab.le (by linarith : -1 < -α)).const_mul M₁)
      (((continuousOn_sub_rpow (Ioo a b) fun _ hx ↦ lt_of_lt_of_le hx.2 hbtn).mul
        (he_cont.mono Ioo_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hbx : 0 < b - x := sub_pos.mpr hx.2
    have htnx : b - x ≤ tn - x := sub_le_sub_right hbtn x
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le hbx htnx) _)]
    calc (tn - x) ^ (-α - 1) * |e x|
        ≤ (b - x) ^ (-α - 1) * (M₁ * (b - x)) :=
          mul_le_mul (Real.rpow_le_rpow_of_nonpos hbx htnx (by linarith))
            (he_lip x (Ioo_subset_Icc_self hx)) (abs_nonneg _) (Real.rpow_nonneg hbx.le _)
      _ = M₁ * ((b - x) ^ (-α - 1) * (b - x)) := by ring
      _ = M₁ * (b - x) ^ (-α) := by rw [rpow_mul_self_eq hbx, sub_add_cancel]
  have hg₂_int : IntegrableOn g₂ (Ioo a b) := integrableOn_sub_rpow_mul hab.le hbtn hα1 he'_cont
  have hf'_int : IntervalIntegrable f' volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr ((hg₁_int.const_mul α).add hg₂_int)
  have hla : Tendsto f (𝓝[>] a) (𝓝 0) := by
    have htna : 0 < tn - a := sub_pos.mpr (lt_of_lt_of_le hab hbtn)
    have hpow_a : Tendsto (fun x ↦ (tn - x) ^ (-α)) (𝓝[>] a) (𝓝 ((tn - a) ^ (-α))) :=
      ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl htna.ne')).continuousWithinAt
    have he_a : Tendsto e (𝓝[>] a) (𝓝 0) := by
      rw [← hea]
      exact (he_cont.continuousWithinAt (left_mem_Icc.mpr hab.le)).mono_left
        (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hab) Ioo_subset_Icc_self))
    simpa [f] using hpow_a.mul he_a
  have hlb : Tendsto f (𝓝[<] b) (𝓝 0) := by
    have h0 : Tendsto (fun x ↦ b - x) (𝓝[<] b) (𝓝 (b - b)) :=
      (continuous_const.sub continuous_id).continuousWithinAt
    rw [sub_self] at h0
    have h1 : Tendsto (fun x ↦ (b - x) ^ (1 - α)) (𝓝[<] b) (𝓝 ((0 : ℝ) ^ (1 - α))) :=
      (Real.continuous_rpow_const (by linarith : 0 ≤ 1 - α)).continuousAt.tendsto.comp h0
    rw [Real.zero_rpow (by linarith : 1 - α ≠ 0)] at h1
    refine squeeze_zero_norm' ?_ (by simpa using h1.const_mul M₁)
    filter_upwards [Ioo_mem_nhdsLT hab] with x hx
    have hbx : 0 < b - x := sub_pos.mpr hx.2
    have htnx : b - x ≤ tn - x := sub_le_sub_right hbtn x
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le hbx htnx) _)]
    calc (tn - x) ^ (-α) * |e x|
        ≤ (b - x) ^ (-α) * (M₁ * (b - x)) :=
          mul_le_mul (Real.rpow_le_rpow_of_nonpos hbx htnx (by linarith))
            (he_lip x (Ioo_subset_Icc_self hx)) (abs_nonneg _) (Real.rpow_nonneg hbx.le _)
      _ = M₁ * ((b - x) ^ (-α) * (b - x)) := by ring
      _ = M₁ * (b - x) ^ (1 - α) := by rw [rpow_mul_self_eq hbx]; ring_nf
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hab hf_deriv hf'_int hla hlb
  rw [sub_self, intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo] at hftc
  change (∫ x in Ioo a b, (α * g₁ x + g₂ x)) = 0 at hftc
  rw [integral_add (hg₁_int.const_mul α) hg₂_int, integral_const_mul] at hftc
  change α * (∫ s in Ioo a b, (tn - s) ^ (-α - 1) * e s) +
    (∫ s in Ioo a b, (tn - s) ^ (-α) * e' s) = 0 at hftc
  linarith

private lemma caputoDeriv_eq_within_integral (M : TemporalMesh N T) (α : ℝ)
    (w : ℝ → ℝ) {n : ℕ} (hnN : n ≤ N) :
    caputoDeriv α 0 w (M.t n) =
      (1 / Real.Gamma (1 - α)) *
        ∫ s in Ioo 0 (M.t n), (M.t n - s) ^ (-α) * derivWithin w (Icc 0 T) s := by
  rw [caputoDeriv_def, riemannLiouvilleIntegral_def]
  have hcongr :
      (∫ s in Ioo 0 (M.t n),
        ((M.t n - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) • deriv w s) =
      ∫ s in Ioo 0 (M.t n),
        (1 / Real.Gamma (1 - α)) * ((M.t n - s) ^ (-α) * derivWithin w (Icc 0 T) s) :=
    setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      have hs0T : s ∈ Ioo 0 T := ⟨hs.1, lt_of_lt_of_le hs.2 (mesh_t_le_T M hnN)⟩
      have hd : deriv w s = derivWithin w (Icc 0 T) s := by
        rw [← iteratedDeriv_one, iteratedDeriv_eq_within_of_mem_Ioo hs0T 1,
          iteratedDerivWithin_one]
      rw [smul_eq_mul, hd, show (1 - α) - 1 = -α by ring]; ring
  rw [hcongr, integral_const_mul]

private lemma hasDerivAt_within_of_contDiffOn {w : ℝ → ℝ} {T x : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hw : ContDiffOn ℝ m w (Icc 0 T)) (hx : x ∈ Ioo 0 T) :
    HasDerivAt w (derivWithin w (Icc 0 T) x) x := by
  have hdiff : DifferentiableAt ℝ w x :=
    ((hw.mono Ioo_subset_Icc_self).contDiffAt (Ioo_mem_nhds hx.1 hx.2)).differentiableAt
      (by exact_mod_cast (by omega : m ≠ 0))
  rw [← iteratedDerivWithin_one, ← iteratedDeriv_eq_within_of_mem_Ioo hx 1, iteratedDeriv_one]
  exact hdiff.hasDerivAt

private lemma integral_Ioo_mesh_split {F : ℝ → ℝ} (M : TemporalMesh N T) {m : ℕ}
    (hm : 1 ≤ m) (hF : IntegrableOn F (Ioo 0 (M.t m))) :
    (∫ s in Ioo 0 (M.t m), F s) =
      ∑ k ∈ Finset.Icc 1 m, ∫ s in Ioo (M.t (k - 1)) (M.t k), F s := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hm) with rfl | hk1
    · simp [M.t_zero]
    · have hk_le : M.t k ≤ M.t (k + 1) := M.strictMono_t.monotone (Nat.le_succ k)
      have hFk := hF.mono_set (Ioo_subset_Ioo_right hk_le)
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le (M.t_nonneg k)).mpr hFk)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hk_le).mpr
          (hF.mono_set (Ioo_subset_Ioo_left (M.t_nonneg k))))
      rw [intervalIntegral.integral_of_le (M.t_nonneg k), intervalIntegral.integral_of_le hk_le,
        intervalIntegral.integral_of_le (M.t_nonneg (k + 1)), integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hadj
      rw [← hadj, ih hk1 hFk, Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), Nat.add_sub_cancel]

private lemma abs_setIntegral_Ioo_le {a b : ℝ} {F G : ℝ → ℝ} (hF : ContinuousOn F (Ioo a b))
    (hG : IntegrableOn G (Ioo a b)) (hle : ∀ x ∈ Ioo a b, ‖F x‖ ≤ G x) :
    |∫ s in Ioo a b, F s| ≤ ∫ s in Ioo a b, G s := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    (setIntegral_mono_on (Integrable.mono' hG (hF.aestronglyMeasurable measurableSet_Ioo).norm ?_)
      hG measurableSet_Ioo hle)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [norm_norm]; exact hle x hx

/-- Truncation error estimate for the discrete L2 Caputo operator at the first time step $n = 1$
on $C^2[0, T]$. -/
theorem abs_caputoTruncationError_one_le (M : TemporalMesh N T) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {w : ℝ → ℝ} (hw : ContDiffOn ℝ 2 w (Icc 0 T)) :
    |caputoTruncationError M α w 1| ≤
      (α / (2 * Real.Gamma (3 - α))) *
        (sSup ((fun t ↦ |iteratedDeriv 2 w t|) '' Icc (M.t 0) (M.t 1))) *
        M.step 1 ^ (2 - α) := by
  have ht01 : M.t 0 < M.t 1 := M.strictMono_t Nat.zero_lt_one
  have hsub01 : Icc (M.t 0) (M.t 1) ⊆ Icc 0 T :=
    Icc_subset_Icc (M.t_nonneg 0) (mesh_t_le_T M M.pos_N)
  generalize hL : linearLagrangePoly M (w ∘ M.t) = L
  have hL_node : ∀ i ∈ ({0, 1} : Finset ℕ), L.eval (M.t i) = w (M.t i) := fun i hi ↦
    hL ▸ linearLagrangePoly_eval_node M w hi
  have hL_cd : ContDiff ℝ 2 (fun t ↦ L.eval t) := hL ▸ contDiff_linearLagrange_eval M (w ∘ M.t) 2
  set e : ℝ → ℝ := fun s ↦ w s - L.eval s
  set e' : ℝ → ℝ := fun s ↦ derivWithin w (Icc 0 T) s - (Polynomial.derivative L).eval s
  have hw'_cont : ContinuousOn (derivWithin w (Icc 0 T)) (Icc 0 T) := by
    simpa [iteratedDerivWithin_one] using hw.continuousOn_iteratedDerivWithin
      (by decide : (1 : WithTop ℕ∞) ≤ 2) (uniqueDiffOn_Icc M.pos_T)
  have he_cont : ContinuousOn e (Icc (M.t 0) (M.t 1)) :=
    (hw.continuousOn.mono hsub01).sub hL_cd.continuous.continuousOn
  have he'_cont : ContinuousOn e' (Icc (M.t 0) (M.t 1)) :=
    (hw'_cont.mono hsub01).sub (Polynomial.derivative L).continuous.continuousOn
  have he_deriv : ∀ x ∈ Ioo (M.t 0) (M.t 1), HasDerivAt e (e' x) x := fun x hx ↦
    (hasDerivAt_within_of_contDiffOn (by decide : 1 ≤ 2) hw
      ⟨lt_of_le_of_lt (M.t_nonneg 0) hx.1, lt_of_lt_of_le hx.2 (mesh_t_le_T M M.pos_N)⟩).sub
      (L.hasDerivAt x)
  have herr : caputoTruncationError M α w 1 =
      (-α / Real.Gamma (1 - α)) * ∫ s in Ioo (M.t 0) (M.t 1), (M.t 1 - s) ^ (-α - 1) * e s := by
    rw [caputoTruncationError_def, caputoDeriv_eq_within_integral M α w M.pos_N,
      discreteCaputoL2_one_eq_integral M hα1, show (fun k ↦ w (M.t k)) = w ∘ M.t from rfl, hL]
    have hsub_int :
        (∫ s in Ioo 0 (M.t 1), (M.t 1 - s) ^ (-α) * derivWithin w (Icc 0 T) s) -
          (∫ s in Ioo (M.t 0) (M.t 1), (M.t 1 - s) ^ (-α) * (Polynomial.derivative L).eval s) =
        ∫ s in Ioo (M.t 0) (M.t 1), (M.t 1 - s) ^ (-α) * e' s := by
      rw [show Ioo 0 (M.t 1) = Ioo (M.t 0) (M.t 1) by rw [M.t_zero],
        ← integral_sub (integrableOn_sub_rpow_mul ht01.le le_rfl hα1 (hw'_cont.mono hsub01))
          (integrableOn_sub_rpow_mul ht01.le le_rfl hα1
            (Polynomial.derivative L).continuous.continuousOn)]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by simp only [e']; ring
    rw [← mul_sub, hsub_int, ibp_caputo_piece ht01 le_rfl hα0 hα1 he_cont he'_cont he_deriv
      (sub_eq_zero.mpr (hL_node 0 (by simp)).symm)
      (sub_eq_zero.mpr (hL_node 1 (by simp)).symm)]; ring
  set K₂ := sSup ((fun t ↦ |iteratedDeriv 2 w t|) '' Icc (M.t 0) (M.t 1))
  have hmaj_int : IntegrableOn
      (fun s ↦ (K₂ / 2) * (M.step 1 * (M.t 1 - s) ^ (-α) - (M.t 1 - s) ^ (1 - α)))
      (Ioo (M.t 0) (M.t 1)) :=
    (((integrableOn_Ioo_sub_rpow ht01.le (by linarith : -1 < -α)).const_mul (M.step 1)).sub
      (integrableOn_Ioo_sub_rpow ht01.le (by linarith : -1 < 1 - α))).const_mul (K₂ / 2)
  have hint_bound := abs_setIntegral_Ioo_le (F := fun s ↦ (M.t 1 - s) ^ (-α - 1) * e s)
    ((continuousOn_sub_rpow (Ioo (M.t 0) (M.t 1)) fun _ hx ↦ hx.2).mul
      (he_cont.mono Ioo_subset_Icc_self))
    hmaj_int fun x hx ↦ by
      have h1x : 0 < M.t 1 - x := sub_pos.mpr hx.2
      have hpow : (M.t 1 - x) * (M.t 1 - x) ^ (-α) = (M.t 1 - x) ^ (1 - α) := by
        rw [mul_comm, rpow_mul_self_eq h1x]; congr 1; ring
      have hex : |e x| ≤ (K₂ / 2) * |(x - M.t 0) * (x - M.t 1)| := by
        dsimp only [e]; rw [← hL]; exact abs_sub_linearLagrange_le M hw (Ioo_subset_Icc_self hx)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos h1x _)]
      calc (M.t 1 - x) ^ (-α - 1) * |e x|
          ≤ (M.t 1 - x) ^ (-α - 1) * ((K₂ / 2) * |(x - M.t 0) * (x - M.t 1)|) :=
            mul_le_mul_of_nonneg_left hex (Real.rpow_nonneg h1x.le _)
        _ = (K₂ / 2) * ((x - M.t 0) * ((M.t 1 - x) ^ (-α - 1) * (M.t 1 - x))) := by
            rw [abs_mul, abs_of_pos (sub_pos.mpr hx.1), abs_sub_comm, abs_of_pos h1x]; ring
        _ = (K₂ / 2) * ((M.step 1 - (M.t 1 - x)) * (M.t 1 - x) ^ (-α)) := by
            rw [rpow_mul_self_eq h1x, sub_add_cancel, M.step_of_one_le le_rfl]; ring_nf
        _ = (K₂ / 2) * (M.step 1 * (M.t 1 - x) ^ (-α) - (M.t 1 - x) ^ (1 - α)) := by
            rw [sub_mul, hpow]
  have hmaj_eval :
      (∫ s in Ioo (M.t 0) (M.t 1),
        (K₂ / 2) * (M.step 1 * (M.t 1 - s) ^ (-α) - (M.t 1 - s) ^ (1 - α))) =
      (K₂ / 2) * ((1 / ((1 - α) * (2 - α))) * M.step 1 ^ (2 - α)) := by
    rw [integral_const_mul, integral_sub
      ((integrableOn_Ioo_sub_rpow ht01.le (by linarith : -1 < -α)).const_mul (M.step 1))
      (integrableOn_Ioo_sub_rpow ht01.le (by linarith : -1 < 1 - α)),
      integral_const_mul, integral_Ioo_sub_rpow ht01.le (by linarith : -1 < -α),
      integral_Ioo_sub_rpow ht01.le (by linarith : -1 < 1 - α),
      sub_self, Real.zero_rpow (by linarith : -α + 1 ≠ 0),
      Real.zero_rpow (by linarith : 1 - α + 1 ≠ 0), ← M.step_of_one_le le_rfl,
      show -α + 1 = 1 - α by ring, show 1 - α + 1 = 2 - α by ring, sub_zero, sub_zero,
      ← mul_div_assoc, mul_rpow_one_sub (M.step_pos le_rfl).le hα1]
    congr 1; field_simp [(show 1 - α ≠ 0 by linarith), (show 2 - α ≠ 0 by linarith)]; ring
  have hG1 : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
    rw [show 2 - α = (1 - α) + 1 by ring, Real.Gamma_add_one (by linarith)]
  have hG3 : Real.Gamma (3 - α) = (2 - α) * Real.Gamma (2 - α) := by
    rw [show 3 - α = (2 - α) + 1 by ring, Real.Gamma_add_one (by linarith)]
  rw [herr, abs_mul, abs_div, abs_neg, abs_of_pos hα0, abs_of_pos hG1]
  calc (α / Real.Gamma (1 - α)) * |∫ s in Ioo (M.t 0) (M.t 1), (M.t 1 - s) ^ (-α - 1) * e s|
      ≤ (α / Real.Gamma (1 - α)) *
          ((K₂ / 2) * ((1 / ((1 - α) * (2 - α))) * M.step 1 ^ (2 - α))) := by
        rw [← hmaj_eval]; exact mul_le_mul_of_nonneg_left hint_bound (by positivity)
    _ = (α / (2 * Real.Gamma (3 - α))) * K₂ * M.step 1 ^ (2 - α) := by
        rw [hG3, hG2]
        field_simp [hG1.ne', (show 1 - α ≠ 0 by linarith), (show 2 - α ≠ 0 by linarith)]

private lemma caputoTruncationError_of_two_le_eq_sum (M : TemporalMesh N T) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {w : ℝ → ℝ} (hw : ContDiffOn ℝ 3 w (Icc 0 T)) {n : ℕ} (hn : 2 ≤ n)
    (hnN : n ≤ N) :
    caputoTruncationError M α w n =
      (-α / Real.Gamma (1 - α)) *
        ((∑ k ∈ Finset.Icc 1 (n - 1),
            ∫ s in Ioo (M.t (k - 1)) (M.t k),
              (M.t n - s) ^ (-α - 1) * (w s - (quadLagrangePoly M (w ∘ M.t) k).eval s)) +
          ∫ s in Ioo (M.t (n - 1)) (M.t n),
            (M.t n - s) ^ (-α - 1) * (w s - (quadLagrangePoly M (w ∘ M.t) (n - 1)).eval s)) := by
  have hw'_cont : ContinuousOn (derivWithin w (Icc 0 T)) (Icc 0 T) := by
    simpa [iteratedDerivWithin_one] using hw.continuousOn_iteratedDerivWithin
      (by decide : (1 : WithTop ℕ∞) ≤ 3) (uniqueDiffOn_Icc M.pos_T)
  have hsplit := integral_Ioo_mesh_split M (by omega : 1 ≤ n)
    (integrableOn_sub_rpow_mul (M.t_nonneg n) le_rfl hα1
      (hw'_cont.mono (Icc_subset_Icc le_rfl (mesh_t_le_T M hnN))))
  rw [show Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp; omega), add_comm] at hsplit
  rw [caputoTruncationError_def, caputoDeriv_eq_within_integral M α w hnN,
    show (fun k ↦ w (M.t k)) = w ∘ M.t from rfl,
    discreteCaputoL2_eq_piecewise_quad_integral M hα1 (w ∘ M.t) hn, hsplit, ← mul_sub,
    show -α / Real.Gamma (1 - α) = 1 / Real.Gamma (1 - α) * (-α) by ring, mul_assoc]
  congr 1
  have hibp_piece : ∀ {k : ℕ} (hk1 : 1 ≤ k) {a b : ℝ}
      (ha : M.t (k - 1) ≤ a) (hab : a < b) (hbn : b ≤ M.t n)
      (hva : (quadLagrangePoly M (w ∘ M.t) k).eval a = w a)
      (hvb : (quadLagrangePoly M (w ∘ M.t) k).eval b = w b),
      (∫ s in Ioo a b, (M.t n - s) ^ (-α) * derivWithin w (Icc 0 T) s) -
          (∫ s in Ioo a b, (M.t n - s) ^ (-α) *
            (Polynomial.derivative (quadLagrangePoly M (w ∘ M.t) k)).eval s) =
        -α * ∫ s in Ioo a b,
          (M.t n - s) ^ (-α - 1) * (w s - (quadLagrangePoly M (w ∘ M.t) k).eval s) := by
    intro k hk1 a b ha hab hbn hva hvb
    have hsub : Icc a b ⊆ Icc 0 T :=
      Icc_subset_Icc ((M.t_nonneg (k - 1)).trans ha) (hbn.trans (mesh_t_le_T M hnN))
    generalize hL : quadLagrangePoly M (w ∘ M.t) k = L at hva hvb ⊢
    have hL_cd : ContDiff ℝ 3 (fun t ↦ L.eval t) :=
      hL ▸ contDiff_quadLagrange_eval M (w ∘ M.t) hk1 3
    have hL'_cont : ContinuousOn (fun s ↦ (Polynomial.derivative L).eval s) (Icc a b) :=
      (Polynomial.derivative L).continuous.continuousOn
    rw [← integral_sub (integrableOn_sub_rpow_mul hab.le hbn hα1 (hw'_cont.mono hsub))
        (integrableOn_sub_rpow_mul hab.le hbn hα1 hL'_cont),
      show (∫ s in Ioo a b, ((M.t n - s) ^ (-α) * derivWithin w (Icc 0 T) s -
          (M.t n - s) ^ (-α) * (Polynomial.derivative L).eval s)) =
        ∫ s in Ioo a b, (M.t n - s) ^ (-α) *
          (derivWithin w (Icc 0 T) s - (Polynomial.derivative L).eval s) from
        setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring]
    exact ibp_caputo_piece (e' := fun s ↦ derivWithin w (Icc 0 T) s -
        (Polynomial.derivative L).eval s) hab hbn hα0 hα1
      ((hw.continuousOn.mono hsub).sub hL_cd.continuous.continuousOn)
      ((hw'_cont.mono hsub).sub hL'_cont)
      (fun x hx ↦ (hasDerivAt_within_of_contDiffOn (by decide : 1 ≤ 3) hw
        ⟨lt_of_le_of_lt ((M.t_nonneg (k - 1)).trans ha) hx.1,
          lt_of_lt_of_le hx.2 (hbn.trans (mesh_t_le_T M hnN))⟩).sub (L.hasDerivAt x))
      (sub_eq_zero.mpr hva.symm) (sub_eq_zero.mpr hvb.symm)
  rw [show ∀ A B C D : ℝ, (A + B) - (C + D) = (A - C) + (B - D) from fun _ _ _ _ ↦ by ring,
    ← Finset.sum_sub_distrib, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hk1, hkn1⟩ := Finset.mem_Icc.mp hk
    exact hibp_piece hk1 le_rfl (M.strictMono_t (by omega)) (M.strictMono_t.monotone (by omega))
      (quadLagrangePoly_eval_node M w k (by simp)) (quadLagrangePoly_eval_node M w k (by simp))
  · have hn_eq : n - 1 + 1 = n := by omega
    exact hibp_piece (by omega) (M.strictMono_t.monotone (by omega)) (M.strictMono_t (by omega))
      le_rfl (quadLagrangePoly_eval_node M w (n - 1) (by simp))
      (by rw [← hn_eq]; exact quadLagrangePoly_eval_node M w (n - 1) (by simp))

private lemma integral_Ioo_sub_rpow_of_lt {a b tn p : ℝ} (hab : a ≤ b) (hbtn : b < tn)
    (hp : p ≠ -1) :
    (∫ s in Ioo a b, (tn - s) ^ p) = ((tn - a) ^ (p + 1) - (tn - b) ^ (p + 1)) / (p + 1) := by
  have hmem : (0 : ℝ) ∉ uIcc (tn - b) (tn - a) := by
    rw [uIcc_of_le (sub_le_sub_left hab tn)]; intro h0; linarith [h0.1]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ p) tn,
    integral_rpow (Or.inr ⟨hp, hmem⟩)]

private lemma continuousOn_rpow_mul_cubic (s : Set ℝ) {tn p a b c : ℝ} (hs : ∀ x ∈ s, x < tn) :
    ContinuousOn (fun x : ℝ ↦ (tn - x) ^ p * |(x - a) * (x - b) * (x - c)|) s :=
  (continuousOn_sub_rpow s hs).mul
    (((continuous_id.sub continuous_const).mul (continuous_id.sub continuous_const)).mul
      (continuous_id.sub continuous_const)).norm.continuousOn

private lemma setIntegral_Ioo_mono_nonneg {a b : ℝ} {F G : ℝ → ℝ}
    (hF : ContinuousOn F (Ioo a b)) (hG : IntegrableOn G (Ioo a b))
    (hnonneg : ∀ x ∈ Ioo a b, 0 ≤ F x) (hle : ∀ x ∈ Ioo a b, F x ≤ G x) :
    (∫ s in Ioo a b, F s) ≤ ∫ s in Ioo a b, G s := by
  refine setIntegral_mono_on
    (Integrable.mono' hG (hF.aestronglyMeasurable measurableSet_Ioo) ?_) hG measurableSet_Ioo hle
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_of_nonneg (hnonneg x hx)]; exact hle x hx

private lemma quad_nodal_integral_bound (M : TemporalMesh N T) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {n : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N) :
    (∑ k ∈ Finset.Icc 1 (n - 1),
        ∫ s in Ioo (M.t (k - 1)) (M.t k),
          (M.t n - s) ^ (-α - 1) * |(s - M.t (k - 1)) * (s - M.t k) * (s - M.t (k + 1))|) +
      ∫ s in Ioo (M.t (n - 1)) (M.t n),
        (M.t n - s) ^ (-α - 1) * |(s - M.t (n - 2)) * (s - M.t (n - 1)) * (s - M.t n)| ≤
      ((3 * α + 1) / (2 * α * (1 - α))) * M.maxStep ^ (3 - α) := by
  set τₘ := M.maxStep; have hτₘ : 0 < τₘ := M.maxStep_pos
  set β := M.step n / τₘ
  have hβ0 : 0 < β := div_pos (M.step_pos (by omega)) hτₘ
  have hβ1 : β ≤ 1 := (div_le_one hτₘ).mpr (M.step_le_maxStep (by omega) hnN)
  have htn_sub : M.t n - M.t (n - 1) = β * τₘ := by
    rw [← M.step_of_one_le (by omega), div_mul_cancel₀ _ hτₘ.ne']
  have hlast :
      (∫ s in Ioo (M.t (n - 1)) (M.t n),
        (M.t n - s) ^ (-α - 1) * |(s - M.t (n - 2)) * (s - M.t (n - 1)) * (s - M.t n)|) ≤
      ((1 + β) * β ^ (2 - α) / (1 - α)) * τₘ ^ (3 - α) := by
    have htn1 : M.t (n - 1) < M.t n := M.strictMono_t (by omega)
    have hint_le := setIntegral_Ioo_mono_nonneg
      (continuousOn_rpow_mul_cubic (Ioo (M.t (n - 1)) (M.t n)) fun _ hx ↦ hx.2)
      ((integrableOn_Ioo_sub_rpow (tn := M.t n) htn1.le (by linarith : -1 < -α)).const_mul _)
      (fun _ hx ↦ mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hx.2).le _) (abs_nonneg _))
      fun s hs ↦ by
        have hns : 0 < M.t n - s := sub_pos.mpr hs.2
        have hsn1 : 0 < s - M.t (n - 1) := sub_pos.mpr hs.1
        have htn21 : M.t (n - 2) < M.t (n - 1) := M.strictMono_t (by omega)
        have hstep_n1 : M.t (n - 1) - M.t (n - 2) ≤ τₘ := by
          have h := M.step_le_maxStep (by omega : 1 ≤ n - 1) (by omega : n - 1 ≤ N)
          rwa [M.step_of_one_le (by omega), show n - 1 - 1 = n - 2 by omega] at h
        have habs : |(s - M.t (n - 2)) * (s - M.t (n - 1)) * (s - M.t n)| ≤
            ((1 + β) * β * τₘ ^ 2) * (M.t n - s) := by
          rw [abs_mul, abs_mul, abs_of_pos (by linarith), abs_of_pos hsn1, abs_sub_comm,
            abs_of_pos hns]
          exact (mul_le_mul_of_nonneg_right (mul_le_mul (show s - M.t (n - 2) ≤ (1 + β) * τₘ by
              linarith) (show s - M.t (n - 1) ≤ β * τₘ by linarith) hsn1.le (by positivity))
            hns.le).trans_eq (by ring)
        calc (M.t n - s) ^ (-α - 1) * |(s - M.t (n - 2)) * (s - M.t (n - 1)) * (s - M.t n)|
            ≤ (M.t n - s) ^ (-α - 1) * (((1 + β) * β * τₘ ^ 2) * (M.t n - s)) :=
              mul_le_mul_of_nonneg_left habs (Real.rpow_nonneg hns.le _)
          _ = ((1 + β) * β * τₘ ^ 2) * ((M.t n - s) ^ (-α - 1) * (M.t n - s)) := by ring
          _ = ((1 + β) * β * τₘ ^ 2) * (M.t n - s) ^ (-α) := by
              rw [rpow_mul_self_eq hns, sub_add_cancel]
    refine hint_le.trans_eq ?_
    rw [integral_const_mul, integral_Ioo_sub_rpow (tn := M.t n) htn1.le (by linarith : -1 < -α),
      sub_self, Real.zero_rpow (by linarith : -α + 1 ≠ 0), sub_zero,
      show -α + 1 = 1 - α by ring, htn_sub, Real.mul_rpow hβ0.le hτₘ.le]
    have hτ2 : τₘ ^ 2 * τₘ ^ (1 - α) = τₘ ^ (3 - α) := by
      rw [← Real.rpow_natCast τₘ 2, ← Real.rpow_add hτₘ]; congr 1; push_cast; ring
    calc ((1 + β) * β * τₘ ^ 2) * (β ^ (1 - α) * τₘ ^ (1 - α) / (1 - α))
        = ((1 + β) * (β * β ^ (1 - α)) * (τₘ ^ 2 * τₘ ^ (1 - α))) / (1 - α) := by ring
      _ = ((1 + β) * β ^ (2 - α) / (1 - α)) * τₘ ^ (3 - α) := by
          rw [mul_rpow_one_sub hβ0.le hα1, hτ2]; ring
  set g : ℝ → ℝ := fun s ↦
    if s < M.t n - τₘ then (1 / 2) * τₘ ^ 3 * (M.t n - s) ^ (-α - 1)
    else τₘ * (M.t n - s) ^ (1 - α)
  have hg_int : IntegrableOn g (Ioo 0 (M.t (n - 1))) := by
    have htn1_lt : M.t (n - 1) < M.t n := M.strictMono_t (by omega)
    have hg1 : IntegrableOn (fun s ↦ (1 / 2) * τₘ ^ 3 * (M.t n - s) ^ (-α - 1))
        (Ioo 0 (M.t (n - 1))) :=
      (continuousOn_const.mul (continuousOn_sub_rpow (Icc 0 (M.t (n - 1)))
        fun _ hx ↦ lt_of_le_of_lt hx.2 htn1_lt)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hg2 : IntegrableOn (fun s ↦ τₘ * (M.t n - s) ^ (1 - α)) (Ioo 0 (M.t (n - 1))) :=
      (integrableOn_Ioo_sub_rpow (tn := M.t n) (M.t_nonneg (n - 1))
        (by linarith : -1 < 1 - α)).const_mul τₘ
    rw [show g = (Iio (M.t n - τₘ)).piecewise
        (fun s ↦ (1 / 2) * τₘ ^ 3 * (M.t n - s) ^ (-α - 1))
        (fun s ↦ τₘ * (M.t n - s) ^ (1 - α)) from funext fun s ↦ by simp [g, Set.piecewise]]
    exact Integrable.piecewise measurableSet_Iio.nullMeasurableSet
      (Integrable.mono_measure hg1 Measure.restrict_le_self)
      (Integrable.mono_measure hg2 Measure.restrict_le_self)
  have hhist_term : ∀ k ∈ Finset.Icc 1 (n - 1),
      (∫ s in Ioo (M.t (k - 1)) (M.t k),
        (M.t n - s) ^ (-α - 1) * |(s - M.t (k - 1)) * (s - M.t k) * (s - M.t (k + 1))|) ≤
      ∫ s in Ioo (M.t (k - 1)) (M.t k), g s := fun k hk ↦ by
    obtain ⟨hk1, hkn1⟩ := Finset.mem_Icc.mp hk
    refine setIntegral_Ioo_mono_nonneg
      (continuousOn_rpow_mul_cubic (Ioo (M.t (k - 1)) (M.t k)) fun _ hx ↦
        lt_of_lt_of_le hx.2 (M.strictMono_t.monotone (by omega)))
      (hg_int.mono_set (Ioo_subset_Ioo (M.t_nonneg (k - 1)) (M.strictMono_t.monotone hkn1)))
      (fun _ hx ↦ mul_nonneg (Real.rpow_nonneg
        (sub_pos.mpr (lt_of_lt_of_le hx.2 (M.strictMono_t.monotone (by omega)))).le _)
        (abs_nonneg _))
      fun s hs ↦ ?_
    have hsk0 : 0 < s - M.t (k - 1) := sub_pos.mpr hs.1
    have hsk1 : 0 < M.t k - s := sub_pos.mpr hs.2
    have htk_succ : M.t k < M.t (k + 1) := M.strictMono_t (Nat.lt_succ_self k)
    have htk1_n : M.t (k + 1) ≤ M.t n := M.strictMono_t.monotone (by omega)
    have hsk2 : 0 < M.t (k + 1) - s := by linarith
    have hns : 0 < M.t n - s := by linarith
    have hstep_k : M.t k - M.t (k - 1) ≤ τₘ :=
      M.step_of_one_le hk1 ▸ M.step_le_maxStep hk1 (by omega : k ≤ N)
    have hstep_k1 : M.t (k + 1) - M.t k ≤ τₘ :=
      M.step_succ k ▸ M.step_le_maxStep (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ N)
    rw [abs_mul, abs_mul, abs_of_pos hsk0, abs_sub_comm s (M.t k), abs_of_pos hsk1,
      abs_sub_comm s (M.t (k + 1)), abs_of_pos hsk2]
    by_cases hlt : s < M.t n - τₘ
    · simp only [g, hlt, ↓reduceIte]
      have h12 : (s - M.t (k - 1)) * (M.t k - s) ≤ τₘ ^ 2 / 4 := by
        nlinarith [sq_nonneg ((s - M.t (k - 1)) - (M.t k - s))]
      have hprod : (s - M.t (k - 1)) * (M.t k - s) * (M.t (k + 1) - s) ≤ (1 / 2) * τₘ ^ 3 :=
        (mul_le_mul h12 (show M.t (k + 1) - s ≤ 2 * τₘ by linarith) hsk2.le
          (by positivity)).trans_eq (by ring)
      exact (mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg hns.le _)).trans_eq (by ring)
    · simp only [g, hlt, ↓reduceIte]
      have hprod : (s - M.t (k - 1)) * (M.t k - s) * (M.t (k + 1) - s) ≤
          τₘ * (M.t n - s) ^ 2 :=
        (mul_le_mul (mul_le_mul (show s - M.t (k - 1) ≤ τₘ by linarith)
            (show M.t k - s ≤ M.t n - s by linarith) hsk1.le hτₘ.le)
          (show M.t (k + 1) - s ≤ M.t n - s by linarith) hsk2.le (by positivity)).trans_eq
          (by ring)
      calc (M.t n - s) ^ (-α - 1) * ((s - M.t (k - 1)) * (M.t k - s) * (M.t (k + 1) - s))
          ≤ (M.t n - s) ^ (-α - 1) * (τₘ * (M.t n - s) ^ 2) :=
            mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg hns.le _)
        _ = τₘ * ((M.t n - s) ^ (-α - 1) * (M.t n - s) ^ (2 : ℝ)) := by norm_cast; ring
        _ = τₘ * (M.t n - s) ^ (1 - α) := by rw [← Real.rpow_add hns]; ring_nf
  have hg_bound : (∫ s in Ioo 0 (M.t (n - 1)), g s) ≤
      (1 / (2 * α) + (1 - β ^ (2 - α)) / (2 - α)) * τₘ ^ (3 - α) := by
    have hτ3 : τₘ ^ 3 * τₘ ^ (-α) = τₘ ^ (3 - α) := by
      rw [← Real.rpow_natCast τₘ 3, ← Real.rpow_add hτₘ]; congr 1
    have hτ1 : τₘ * τₘ ^ (2 - α) = τₘ ^ (3 - α) := by
      rw [mul_comm, rpow_mul_self_eq hτₘ]; congr 1; ring
    have hleft_est : ∀ c : ℝ, 0 ≤ c → c ≤ M.t n - τₘ →
        (∫ s in Ioo 0 c, g s) ≤ (1 / (2 * α)) * τₘ ^ (3 - α) := fun c hc0 hc_le ↦ by
      have hcongr : (∫ s in Ioo 0 c, g s) =
          ∫ s in Ioo 0 c, (1 / 2) * τₘ ^ 3 * (M.t n - s) ^ (-α - 1) :=
        setIntegral_congr_fun measurableSet_Ioo fun _ hs ↦ by simp [g, lt_of_lt_of_le hs.2 hc_le]
      rw [hcongr, integral_const_mul,
        integral_Ioo_sub_rpow_of_lt (tn := M.t n) hc0 (by linarith) (by linarith),
        sub_zero, show -α - 1 + 1 = -α by ring]
      have hpos_tn : 0 < M.t n ^ (-α) := Real.rpow_pos_of_pos (M.t_pos (by omega)) _
      have hnc_pow : (M.t n - c) ^ (-α) ≤ τₘ ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos hτₘ (by linarith) (by linarith)
      have hdiv : (M.t n ^ (-α) - (M.t n - c) ^ (-α)) / (-α) ≤ τₘ ^ (-α) / α := by
        rw [div_neg, neg_div', neg_sub]; exact div_le_div_of_nonneg_right (by linarith) hα0.le
      calc (1 / 2) * τₘ ^ 3 * ((M.t n ^ (-α) - (M.t n - c) ^ (-α)) / (-α))
          ≤ (1 / 2) * τₘ ^ 3 * (τₘ ^ (-α) / α) := mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = (1 / (2 * α)) * (τₘ ^ 3 * τₘ ^ (-α)) := by ring
        _ = (1 / (2 * α)) * τₘ ^ (3 - α) := by rw [hτ3]
    have hright_est : ∀ c : ℝ, M.t n - τₘ ≤ c → c ≤ M.t (n - 1) →
        (∫ s in Ioo c (M.t (n - 1)), g s) ≤ ((1 - β ^ (2 - α)) / (2 - α)) * τₘ ^ (3 - α) :=
      fun c hc_ge hc_le ↦ by
        have hcongr : (∫ s in Ioo c (M.t (n - 1)), g s) =
            ∫ s in Ioo c (M.t (n - 1)), τₘ * (M.t n - s) ^ (1 - α) :=
          setIntegral_congr_fun measurableSet_Ioo fun _ hs ↦ by
            simp [g, not_lt.mpr (hc_ge.trans hs.1.le)]
        rw [hcongr, integral_const_mul,
          integral_Ioo_sub_rpow (tn := M.t n) hc_le (by linarith : -1 < 1 - α),
          show 1 - α + 1 = 2 - α by ring, htn_sub, Real.mul_rpow hβ0.le hτₘ.le]
        have hnc_le : (M.t n - c) ^ (2 - α) ≤ τₘ ^ (2 - α) :=
          Real.rpow_le_rpow (by linarith [M.strictMono_t (by omega : n - 1 < n)])
            (by linarith) (by linarith)
        calc τₘ * (((M.t n - c) ^ (2 - α) - β ^ (2 - α) * τₘ ^ (2 - α)) / (2 - α))
            ≤ τₘ * ((τₘ ^ (2 - α) - β ^ (2 - α) * τₘ ^ (2 - α)) / (2 - α)) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right (sub_le_sub_right hnc_le _) (by linarith)) hτₘ.le
          _ = ((1 - β ^ (2 - α)) / (2 - α)) * (τₘ * τₘ ^ (2 - α)) := by ring
          _ = ((1 - β ^ (2 - α)) / (2 - α)) * τₘ ^ (3 - α) := by rw [hτ1]
    by_cases hcaseA : M.t n - τₘ ≤ 0
    · exact (hright_est 0 hcaseA (M.t_nonneg (n - 1))).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity))
    · push Not at hcaseA
      by_cases hcaseB : M.t (n - 1) ≤ M.t n - τₘ
      · have hβ_eq1 : β = 1 := le_antisymm hβ1
          (by rw [le_div_iff₀ hτₘ, one_mul, M.step_of_one_le (by omega)]; linarith)
        exact (hleft_est (M.t (n - 1)) (M.t_nonneg (n - 1)) hcaseB).trans_eq
          (by rw [hβ_eq1, Real.one_rpow]; ring)
      · push Not at hcaseB
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le hcaseA.le).mpr
            (hg_int.mono_set (Ioo_subset_Ioo_right hcaseB.le)))
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le hcaseB.le).mpr
            (hg_int.mono_set (Ioo_subset_Ioo_left hcaseA.le)))
        rw [intervalIntegral.integral_of_le hcaseA.le, intervalIntegral.integral_of_le hcaseB.le,
          intervalIntegral.integral_of_le (M.t_nonneg (n - 1)), integral_Ioc_eq_integral_Ioo,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hadj
        rw [← hadj, add_mul]
        exact add_le_add (hleft_est _ hcaseA.le le_rfl) (hright_est _ le_rfl hcaseB.le)
  have hhist_sum := (Finset.sum_le_sum hhist_term).trans
    ((integral_Ioo_mesh_split M (by omega : 1 ≤ n - 1) hg_int).symm.trans_le hg_bound)
  have hβ_pow_le : β ^ (2 - α) ≤ 1 := Real.rpow_le_one hβ0.le hβ1 (by linarith)
  have hcoeff : (1 + β) * β ^ (2 - α) / (1 - α) +
      (1 / (2 * α) + (1 - β ^ (2 - α)) / (2 - α)) ≤ (3 * α + 1) / (2 * α * (1 - α)) := by
    have h2 : (1 - β ^ (2 - α)) / (2 - α) ≤ (1 - β ^ (2 - α)) / (1 - α) :=
      div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
    have h3 : (1 + β) * β ^ (2 - α) / (1 - α) ≤ 2 * β ^ (2 - α) / (1 - α) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hβ0.le _)) (by linarith)
    have h4 : (1 + β ^ (2 - α)) / (1 - α) ≤ 2 / (1 - α) :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    calc (1 + β) * β ^ (2 - α) / (1 - α) + (1 / (2 * α) + (1 - β ^ (2 - α)) / (2 - α))
        ≤ (2 * β ^ (2 - α) / (1 - α) + (1 - β ^ (2 - α)) / (1 - α)) + 1 / (2 * α) := by linarith
      _ = (1 + β ^ (2 - α)) / (1 - α) + 1 / (2 * α) := by ring
      _ ≤ 2 / (1 - α) + 1 / (2 * α) := by linarith
      _ = (3 * α + 1) / (2 * α * (1 - α)) := by
          field_simp [hα0.ne', (show 1 - α ≠ 0 by linarith)]; ring
  calc _ ≤ (1 / (2 * α) + (1 - β ^ (2 - α)) / (2 - α)) * τₘ ^ (3 - α) +
          ((1 + β) * β ^ (2 - α) / (1 - α)) * τₘ ^ (3 - α) := add_le_add hhist_sum hlast
    _ = ((1 + β) * β ^ (2 - α) / (1 - α) +
          (1 / (2 * α) + (1 - β ^ (2 - α)) / (2 - α))) * τₘ ^ (3 - α) := by ring
    _ ≤ ((3 * α + 1) / (2 * α * (1 - α))) * τₘ ^ (3 - α) :=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)

/-- Truncation error estimate for the discrete L2 Caputo operator at time levels $n \ge 2$ on
$C^3[0, T]$. -/
theorem abs_caputoTruncationError_of_two_le (M : TemporalMesh N T) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {w : ℝ → ℝ} (hw : ContDiffOn ℝ 3 w (Icc 0 T)) {n : ℕ} (hn : 2 ≤ n)
    (hnN : n ≤ N) :
    |caputoTruncationError M α w n| ≤
      ((3 * α + 1) / (12 * Real.Gamma (2 - α))) *
        (sSup ((fun t ↦ |iteratedDeriv 3 w t|) '' Icc (M.t 0) (M.t n))) *
        M.maxStep ^ (3 - α) := by
  have ht0n : M.t 0 < M.t n := M.strictMono_t (by omega)
  have hbdd_all := bddAbove_abs_iteratedDeriv (M.t_nonneg 0) ht0n (mesh_t_le_T M hnN) hw
  set K₃ := sSup ((fun t ↦ |iteratedDeriv 3 w t|) '' Icc (M.t 0) (M.t n))
  have hK₃_nonneg : 0 ≤ K₃ :=
    (abs_nonneg _).trans (le_csSup hbdd_all ⟨M.t 0, left_mem_Icc.mpr ht0n.le, rfl⟩)
  have hK₃_sub : ∀ k, 1 ≤ k → k + 1 ≤ n →
      sSup ((fun t ↦ |iteratedDeriv 3 w t|) '' Icc (M.t (k - 1)) (M.t (k + 1))) ≤ K₃ :=
    fun k hk1 hkn1 ↦ csSup_le_csSup hbdd_all
      ⟨|iteratedDeriv 3 w (M.t (k - 1))|, M.t (k - 1),
        left_mem_Icc.mpr (M.strictMono_t (by omega)).le, rfl⟩
      (image_mono (Icc_subset_Icc (M.strictMono_t.monotone (Nat.zero_le _))
        (M.strictMono_t.monotone hkn1)))
  have hpiece_bound : ∀ k, 1 ≤ k → k + 1 ≤ n → ∀ a b : ℝ,
      M.t (k - 1) ≤ a → a < b → b ≤ M.t (k + 1) → b ≤ M.t n →
      |∫ s in Ioo a b, (M.t n - s) ^ (-α - 1) * (w s - (quadLagrangePoly M (w ∘ M.t) k).eval s)| ≤
        (K₃ / 6) * ∫ s in Ioo a b,
          (M.t n - s) ^ (-α - 1) * |(s - M.t (k - 1)) * (s - M.t k) * (s - M.t (k + 1))| := by
    intro k hk1 hkn1 a b ha hab hb hbn
    have hmaj_int : IntegrableOn
        (fun s ↦ (K₃ / 6) * ((M.t n - s) ^ (-α - 1) *
          |(s - M.t (k - 1)) * (s - M.t k) * (s - M.t (k + 1))|)) (Ioo a b) := by
      have hcont := continuousOn_rpow_mul_cubic (Ioo a b) (tn := M.t n) (p := -α - 1)
        (a := M.t (k - 1)) (b := M.t k) (c := M.t (k + 1)) fun _ hx ↦ lt_of_lt_of_le hx.2 hbn
      by_cases hbtn : b < M.t n
      · exact (((continuousOn_rpow_mul_cubic (Icc a b)
          fun _ hx ↦ lt_of_le_of_lt hx.2 hbtn).integrableOn_Icc.mono_set
          Ioo_subset_Icc_self).const_mul (K₃ / 6))
      · have hbeq : b = M.t n := le_antisymm hbn (not_lt.mp hbtn)
        subst hbeq
        have hcomp_q := isCompact_Icc.image_of_continuousOn
          (((continuous_id.sub continuous_const).mul
            (continuous_id.sub continuous_const)).norm.continuousOn :
            ContinuousOn (fun s ↦ |(s - M.t (k - 1)) * (s - M.t k)|) (Icc a (M.t n)))
        set M_q := sSup ((fun s ↦ |(s - M.t (k - 1)) * (s - M.t k)|) '' Icc a (M.t n))
        refine Integrable.mono'
          ((integrableOn_Ioo_sub_rpow (tn := M.t n) hab.le (by linarith : -1 < -α)).const_mul
            ((K₃ / 6) * M_q))
          ((hcont.const_mul (K₃ / 6)).aestronglyMeasurable measurableSet_Ioo) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have hnx : 0 < M.t n - x := sub_pos.mpr hx.2
        have hk1_eq : k + 1 = n := le_antisymm hkn1 (by
          by_contra hlt; have := M.strictMono_t (by omega : k + 1 < n); linarith)
        rw [Real.norm_of_nonneg
          (mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg hnx.le _) (abs_nonneg _))),
          hk1_eq]
        have hq_le : |(x - M.t (k - 1)) * (x - M.t k)| ≤ M_q :=
          le_csSup hcomp_q.bddAbove ⟨x, Ioo_subset_Icc_self hx, rfl⟩
        calc (K₃ / 6) * ((M.t n - x) ^ (-α - 1) *
              |(x - M.t (k - 1)) * (x - M.t k) * (x - M.t n)|)
            = (K₃ / 6) * |(x - M.t (k - 1)) * (x - M.t k)| *
                ((M.t n - x) ^ (-α - 1) * (M.t n - x)) := by
              rw [abs_mul, abs_sub_comm x (M.t n), abs_of_pos hnx]; ring
          _ ≤ ((K₃ / 6) * M_q) * (M.t n - x) ^ (-α) := by
              rw [rpow_mul_self_eq hnx, sub_add_cancel]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hq_le (by positivity)) (Real.rpow_nonneg hnx.le _)
    have hsub_ab : Icc a b ⊆ Icc 0 T :=
      Icc_subset_Icc ((M.t_nonneg (k - 1)).trans ha) (hbn.trans (mesh_t_le_T M hnN))
    have hL_cont : ContinuousOn (fun s ↦ (quadLagrangePoly M (w ∘ M.t) k).eval s) (Icc a b) :=
      (contDiff_quadLagrange_eval M (w ∘ M.t) hk1 3).continuous.continuousOn
    rw [← integral_const_mul]
    exact abs_setIntegral_Ioo_le
      ((continuousOn_sub_rpow (Ioo a b) fun _ hx ↦ lt_of_lt_of_le hx.2 hbn).mul
        (((hw.continuousOn.mono hsub_ab).sub hL_cont).mono Ioo_subset_Icc_self))
      hmaj_int fun s hs ↦ by
        have hns : 0 < M.t n - s := sub_pos.mpr (lt_of_lt_of_le hs.2 hbn)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hns _)]
        have hrem := (abs_sub_quadLagrange_le M hw hk1 (by omega)
          ⟨ha.trans hs.1.le, hs.2.le.trans hb⟩).trans
          (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (hK₃_sub k hk1 hkn1) (by norm_num)) (abs_nonneg _))
        exact (mul_le_mul_of_nonneg_left hrem (Real.rpow_nonneg hns.le _)).trans_eq (by ring)
  have hG1 : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
    rw [show 2 - α = (1 - α) + 1 by ring, Real.Gamma_add_one (by linarith)]
  rw [caputoTruncationError_of_two_le_eq_sum M hα0 hα1 hw hn hnN,
    abs_mul, abs_div, abs_neg, abs_of_pos hα0, abs_of_pos hG1]
  set S := (∑ k ∈ Finset.Icc 1 (n - 1),
      ∫ s in Ioo (M.t (k - 1)) (M.t k),
        (M.t n - s) ^ (-α - 1) * (w s - (quadLagrangePoly M (w ∘ M.t) k).eval s)) +
    ∫ s in Ioo (M.t (n - 1)) (M.t n),
      (M.t n - s) ^ (-α - 1) * (w s - (quadLagrangePoly M (w ∘ M.t) (n - 1)).eval s)
  have habs_sum : |S| ≤ (K₃ / 6) * (((3 * α + 1) / (2 * α * (1 - α))) * M.maxStep ^ (3 - α)) := by
    have hmid : (∑ k ∈ Finset.Icc 1 (n - 1),
          |∫ s in Ioo (M.t (k - 1)) (M.t k),
            (M.t n - s) ^ (-α - 1) * (w s - (quadLagrangePoly M (w ∘ M.t) k).eval s)|) +
        |∫ s in Ioo (M.t (n - 1)) (M.t n),
          (M.t n - s) ^ (-α - 1) * (w s - (quadLagrangePoly M (w ∘ M.t) (n - 1)).eval s)| ≤
        (∑ k ∈ Finset.Icc 1 (n - 1), (K₃ / 6) * ∫ s in Ioo (M.t (k - 1)) (M.t k),
          (M.t n - s) ^ (-α - 1) * |(s - M.t (k - 1)) * (s - M.t k) * (s - M.t (k + 1))|) +
        (K₃ / 6) * ∫ s in Ioo (M.t (n - 1)) (M.t n),
          (M.t n - s) ^ (-α - 1) * |(s - M.t (n - 2)) * (s - M.t (n - 1)) * (s - M.t n)| := by
      refine add_le_add (Finset.sum_le_sum fun k hk ↦ ?_) ?_
      · obtain ⟨hk1, hkn1⟩ := Finset.mem_Icc.mp hk
        exact hpiece_bound k hk1 (by omega) (M.t (k - 1)) (M.t k) le_rfl
          (M.strictMono_t (by omega)) (M.strictMono_t.monotone (Nat.le_succ k))
          (M.strictMono_t.monotone (by omega))
      · have hn_eq1 : n - 1 - 1 = n - 2 := by omega
        have hn_eq2 : n - 1 + 1 = n := by omega
        have h := hpiece_bound (n - 1) (by omega) (by omega) (M.t (n - 1)) (M.t n)
          (M.strictMono_t.monotone (by omega)) (M.strictMono_t (by omega)) (by rw [hn_eq2]) le_rfl
        rwa [hn_eq1, hn_eq2] at h
    refine ((abs_add_le _ _).trans (add_le_add_left (Finset.abs_sum_le_sum_abs _ _) _)).trans
      (hmid.trans ?_)
    rw [← Finset.mul_sum, ← mul_add]
    exact mul_le_mul_of_nonneg_left (quad_nodal_integral_bound M hα0 hα1 hn hnN) (by positivity)
  calc (α / Real.Gamma (1 - α)) * |S|
      ≤ (α / Real.Gamma (1 - α)) *
          ((K₃ / 6) * (((3 * α + 1) / (2 * α * (1 - α))) * M.maxStep ^ (3 - α))) :=
        mul_le_mul_of_nonneg_left habs_sum (by positivity)
    _ = ((3 * α + 1) / (12 * Real.Gamma (2 - α))) * K₃ * M.maxStep ^ (3 - α) := by
        rw [hG2]; field_simp [hα0.ne', hG1.ne', (show 1 - α ≠ 0 by linarith)]; ring

/-- Unified truncation error estimate for the nonuniform L2 discrete Caputo operator on
$C^3[0, T]$: order $\tau_1^{2-\alpha}$ at $n = 1$ and order $\tau_{\max}^{3-\alpha}$ at every
$2 \le n \le N$. -/
theorem abs_caputoTruncationError_le (M : TemporalMesh N T) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 3 w (Icc 0 T)) {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    |caputoTruncationError M α w n| ≤
      if n = 1 then
        (α / (2 * Real.Gamma (3 - α))) *
          (sSup ((fun t ↦ |iteratedDeriv 2 w t|) '' Icc (M.t 0) (M.t 1))) *
          M.step 1 ^ (2 - α)
      else
        ((3 * α + 1) / (12 * Real.Gamma (2 - α))) *
          (sSup ((fun t ↦ |iteratedDeriv 3 w t|) '' Icc (M.t 0) (M.t n))) *
          M.maxStep ^ (3 - α) := by
  rcases eq_or_lt_of_le hn1 with rfl | hn2
  · simp only [↓reduceIte]
    exact abs_caputoTruncationError_one_le M hα0 hα1 (hw.of_le (by decide))
  · simp only [show n ≠ 1 by omega, ↓reduceIte]
    exact abs_caputoTruncationError_of_two_le M hα0 hα1 hw hn2 hnN

end TruncationError

/-! ### 2. Analytical Power-Law Test Case -/

section Example51

/-- Analytical power-law test function $w(t) = t^{3 + \alpha}$ on $[0, 1]$. -/
noncomputable def example51Func (α t : ℝ) : ℝ :=
  t ^ (3 + α)

/-- Definitional unfolding of `example51Func`. -/
theorem example51Func_def (α : ℝ) : example51Func α = fun t : ℝ ↦ t ^ (3 + α) := by
  rfl

/-- Pointwise evaluation of `example51Func`. -/
@[simp, grind =]
theorem example51Func_apply (α t : ℝ) : example51Func α t = t ^ (3 + α) := by
  rfl

/-- Regularity $w(t) = t^{3+\alpha} \in C^3[0, 1]$ for all $\alpha > 0$. -/
theorem contDiffOn_example51Func {α : ℝ} (hα : 0 < α) :
    ContDiffOn ℝ 3 (example51Func α) (Icc 0 1) :=
  (Real.contDiff_rpow_const_of_le (by push_cast; linarith : ((3 : ℕ) : ℝ) ≤ 3 + α)).contDiffOn

/-- Exact Caputo fractional derivative
${}^C D_{0^+}^\alpha (t^{3+\alpha}) = \frac{\Gamma(4+\alpha)}{\Gamma(4)} t^3$ for
$0 < \alpha < 1$ and $t > 0$. -/
theorem caputoDeriv_example51Func {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    caputoDeriv α 0 (example51Func α) t = (Real.Gamma (4 + α) / Real.Gamma 4) * t ^ 3 := by
  have hfn : example51Func α = fun s : ℝ ↦ (s - 0) ^ (3 + α) := funext fun _ ↦ by simp
  rw [hfn, caputoDeriv_sub_rpow hα1 (by linarith : 0 < 3 + α) ht, sub_zero,
    show 3 + α + 1 = 4 + α by ring, show 4 + α - α = 4 by ring,
    show 3 + α - α = (3 : ℕ) by push_cast; ring, Real.rpow_natCast]

/-- Evaluated factorial form ${}^C D_{0^+}^\alpha (t^{3+\alpha}) = \frac{\Gamma(4+\alpha)}{6} t^3$
for $0 < \alpha < 1$ and $t > 0$. -/
theorem caputoDeriv_example51Func' {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    caputoDeriv α 0 (example51Func α) t = (Real.Gamma (4 + α) / 6) * t ^ 3 := by
  rw [caputoDeriv_example51Func hα0 hα1 ht, show (4 : ℝ) = (3 : ℕ) + 1 by norm_num,
    Real.Gamma_nat_eq_factorial]
  norm_num [Nat.factorial]

private lemma cubicTemporalMesh_one_maxStep {N : ℕ} (hN : 0 < N) :
    (cubicTemporalMesh hN zero_lt_one).maxStep =
      (2 * (N : ℝ) + 1) ^ 3 / (cubicMeshDenom N : ℝ) := by
  have hden_pos : (0 : ℝ) < (cubicMeshDenom N : ℝ) := by
    rw [cubicMeshDenom_def]
    exact_mod_cast (show 0 < N * (N + 2) * (2 * N ^ 2 + 4 * N + 3) by positivity)
  apply le_antisymm
  · rw [TemporalMesh.maxStep_le_iff]; intro k hk1 hkN
    rw [cubicTemporalMesh_step, cubicMeshStep_def]
    simp only [show k ≠ 0 by omega, ↓reduceIte, mul_one]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast (show 2 * k + 1 ≤ 2 * N + 1 by omega)) 3) hden_pos.le
  · have h := (cubicTemporalMesh hN zero_lt_one).step_le_maxStep hN le_rfl
    rw [cubicTemporalMesh_step, cubicMeshStep_def] at h
    simpa [show N ≠ 0 by omega] using h

private lemma iteratedDeriv_three_example51Func (α t : ℝ) :
    iteratedDeriv 3 (example51Func α) t = (3 + α) * (2 + α) * (1 + α) * t ^ α := by
  rw [show example51Func α = fun x : ℝ ↦ x ^ (3 + α) from rfl, iteratedDeriv_succ',
    iteratedDeriv_succ', iteratedDeriv_one, Real.deriv_rpow_const',
    show 3 + α - 1 = 2 + α by ring]
  have hd2 : deriv (fun x : ℝ ↦ (3 + α) * x ^ (2 + α)) =
      fun x : ℝ ↦ (3 + α) * ((2 + α) * x ^ (1 + α)) :=
    funext fun x ↦ by
      rw [deriv_const_mul_field, Real.deriv_rpow_const, show 2 + α - 1 = 1 + α by ring]
  rw [hd2, deriv_const_mul_field, deriv_const_mul_field, Real.deriv_rpow_const,
    show 1 + α - 1 = α by ring]; ring

/-- Truncation error bound for the analytical test function $w(t) = t^{3+\alpha}$ on the
specialized cubic nonuniform mesh on $[0, 1]$ for $2 \le n \le N$. -/
theorem abs_caputoTruncationError_example51Func_cubicMesh_le {N : ℕ} (hN : 0 < N) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} (hn2 : 2 ≤ n) (hnN : n ≤ N) :
    |caputoTruncationError (cubicTemporalMesh hN zero_lt_one) α (example51Func α) n| ≤
      ((3 * α + 1) / (12 * Real.Gamma (2 - α))) * ((3 + α) * (2 + α) * (1 + α)) *
        ((2 * (N : ℝ) + 1) ^ 3 / (cubicMeshDenom N : ℝ)) ^ (3 - α) := by
  set M := cubicTemporalMesh hN zero_lt_one
  have hbase :=
    abs_caputoTruncationError_of_two_le M hα0 hα1 (contDiffOn_example51Func hα0) hn2 hnN
  have hsub0n : Icc (M.t 0) (M.t n) ⊆ Icc 0 1 :=
    Icc_subset_Icc (M.t_nonneg 0) (mesh_t_le_T M hnN)
  have hK₃ :
      sSup ((fun t ↦ |iteratedDeriv 3 (example51Func α) t|) '' Icc (M.t 0) (M.t n)) ≤
        (3 + α) * (2 + α) * (1 + α) := by
    refine csSup_le ⟨|iteratedDeriv 3 (example51Func α) (M.t 0)|, M.t 0,
      left_mem_Icc.mpr (M.strictMono_t (by omega)).le, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    dsimp only
    have ht01 : t ∈ Icc (0 : ℝ) 1 := hsub0n ht
    rw [iteratedDeriv_three_example51Func α t,
      abs_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg ht01.1 α))]
    have hpow1 : t ^ α ≤ 1 := Real.rpow_le_one ht01.1 ht01.2 hα0.le
    nlinarith [show (0 : ℝ) < (3 + α) * (2 + α) * (1 + α) by positivity]
  rw [cubicTemporalMesh_one_maxStep hN] at hbase
  have hG2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  exact hbase.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK₃ (by positivity))
    (by positivity))

end Example51

end Papers.arxiv_2508_17178
