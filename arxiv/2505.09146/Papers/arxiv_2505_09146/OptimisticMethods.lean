module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Antesh Upadhyay, Sang Bin Moon, and Abolfazl Hashemi, "Optimization via First-Order Switching
   Methods: Skew-Symmetric Dynamics and Optimistic Discretization", arXiv:2505.09146 (2025-05-14),
   https://arxiv.org/abs/2505.09146. Original paper copyright (c) 2025 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2505_09146.SoftSwitching

import PaperLib.Analysis.FixedPoint.BrowderGohdeKirk
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Optimistic Discretization: Implicit SSPPM and Fixed-Point Existence

Formalization of the Soft Switching Proximal Point Method (SSPPM) on real Hilbert spaces,
including literal-statement index-shift counterexamples and sharp repaired convergence for SSPPM,
the Lipschitz bound for the trimmed-hinge switching field, and Banach contraction and
Browder–Göhde–Kirk nonexpansive fixed-point existence.

## Main declarations

* `Papers.arxiv_2505_09146.IsSSPPMTraj`, `Papers.arxiv_2505_09146.isSSPPMTraj_def`,
  `Papers.arxiv_2505_09146.isSSPPMTraj_iff`: implicit backward-Euler SSPPM trajectory predicate
  `w (t + 1) = w t - eta • F (w (t + 1))` for `1 ≤ t`.
* `Papers.arxiv_2505_09146.ssppm_thm5_counterexample_T1_empty`,
  `Papers.arxiv_2505_09146.ssppm_thm5_counterexample_T2_not_isEpsSolution`: concrete
  `EuclideanSpace ℝ (Fin 1)` counterexamples satisfying all standing assumptions and admitting
  unique global SSPPM trajectories for which the unshifted `[1, T]` active set is empty (`T = 1`)
  or produces a weighted average failing `IsEpsSolution` (`T = 2`).
* `Papers.arxiv_2505_09146.ssppm_convex_complexity_repaired`,
  `Papers.arxiv_2505_09146.ssppm_convex_complexity_of_zero_indexed`: repaired `O(ε⁻¹)`
  complexity bounds for SSPPM over the shifted iterates `v t = w (t + 1)` and for `0`-indexed
  trajectories.
* `Papers.arxiv_2505_09146.lipschitzWith_switchingField_trimmedHinge`,
  `Papers.arxiv_2505_09146.lipschitzWith_two_mul_switchingField_trimmedHinge`: global Lipschitz
  constants `L + 2 * G ^ 2 * β` and `2 * (L + G ^ 2 * β)` of
  `switchingField (trimmedHinge β) eps f g`.
* `Papers.arxiv_2505_09146.ssppmStep_existsUnique_of_contraction`,
  `Papers.arxiv_2505_09146.ssppmIter_existsUnique_of_contraction`,
  `Papers.arxiv_2505_09146.ssppmStep_exists_of_nonexpansive`,
  `Papers.arxiv_2505_09146.ssppmIter_exists_of_nonexpansive`,
  `Papers.arxiv_2505_09146.ssppm_complexity_of_lipschitz_smooth`: Banach contraction and
  Browder–Göhde–Kirk step/trajectory existence and end-to-end SSPPM complexity under smoothness
  and Lipschitzness.

## Source correspondence

From `main.tex` (arXiv:2505.09146, 2025-05-14),
Section `\label{sec:OSGM}` and Appendix D:

* `\label{eq:SSPPM}`: `Papers.arxiv_2505_09146.IsSSPPMTraj`.
* `\label{thm:sgm5}`: `Papers.arxiv_2505_09146.ssppm_thm5_counterexample_T1_empty`,
  `Papers.arxiv_2505_09146.ssppm_thm5_counterexample_T2_not_isEpsSolution`,
  `Papers.arxiv_2505_09146.ssppm_convex_complexity_repaired`,
  `Papers.arxiv_2505_09146.ssppm_convex_complexity_of_zero_indexed`.
* `\label{prop:lip}`: `Papers.arxiv_2505_09146.lipschitzWith_switchingField_trimmedHinge`,
  `Papers.arxiv_2505_09146.lipschitzWith_two_mul_switchingField_trimmedHinge`.
* Section 5.1 fixed-point existence:
  `Papers.arxiv_2505_09146.ssppmStep_existsUnique_of_contraction`,
  `Papers.arxiv_2505_09146.ssppmIter_existsUnique_of_contraction`,
  `Papers.arxiv_2505_09146.ssppmStep_exists_of_nonexpansive`,
  `Papers.arxiv_2505_09146.ssppmIter_exists_of_nonexpansive`,
  `Papers.arxiv_2505_09146.ssppm_complexity_of_lipschitz_smooth`.

## Formalization Notes

* In `main.tex` (arXiv:2505.09146, 2025-05-14),
  Theorem `\label{thm:sgm5}` and Appendix D evaluate `A` and `\bar{w}` over
  `t \in [T] = {1, ..., T}` with `D = ‖w₁ - wStar‖`, while setting `w₀ = w₁` and shifting
  `t = 0 .. T - 1` into `1 .. T` without enforcing an implicit SSPPM step from `w₀` to `w₁`.
  As shown by `ssppm_thm5_counterexample_T1_empty` and
  `ssppm_thm5_counterexample_T2_not_isEpsSolution`, the literal unshifted `[1, T]` claim fails
  when `w₁` is the initial point; shifting the active set to `v t = w (t + 1)` (or `0`-indexing
  with `w 0 = w₁`) restores the sharp theorem (`ssppm_convex_complexity_repaired`,
  `ssppm_convex_complexity_of_zero_indexed`).
-/

@[expose] public section

open scoped Gradient InnerProductSpace NNReal
open Filter Set Topology PaperLib.Optimization.FirstOrder

namespace Papers.arxiv_2505_09146

/-! ### SSPPM trajectory, counterexamples, and repair -/

section SSPPMTrajectory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Implicit backward-Euler SSPPM trajectory predicate: for every `1 ≤ t`, the next iterate
`w (t + 1)` satisfies `w (t + 1) = w t - eta • switchingField (trimmedHinge β) eps f g (w (t + 1))`.
-/
def IsSSPPMTraj (β eps eta : ℝ) (f g : H → ℝ) (w : ℕ → H) : Prop :=
  ∀ t : ℕ, 1 ≤ t →
    w (t + 1) = w t - eta • switchingField (trimmedHinge β) eps f g (w (t + 1))

/-- Definitional equation for `Papers.arxiv_2505_09146.IsSSPPMTraj`. -/
theorem isSSPPMTraj_def (β eps eta : ℝ) (f g : H → ℝ) (w : ℕ → H) :
    IsSSPPMTraj β eps eta f g w =
      (∀ t : ℕ, 1 ≤ t →
        w (t + 1) = w t - eta • switchingField (trimmedHinge β) eps f g (w (t + 1))) :=
  rfl

/-- Characterization of `Papers.arxiv_2505_09146.IsSSPPMTraj`. -/
@[simp, grind =]
theorem isSSPPMTraj_iff {β eps eta : ℝ} {f g : H → ℝ} {w : ℕ → H} :
    IsSSPPMTraj β eps eta f g w ↔
      ∀ t : ℕ, 1 ≤ t →
        w (t + 1) = w t - eta • switchingField (trimmedHinge β) eps f g (w (t + 1)) :=
  Iff.rfl

end SSPPMTrajectory

section Counterexamples

private lemma antitone_trimmedHinge_neg_sub {β eps : ℝ} (hβ : 0 ≤ β) :
    Antitone fun x : ℝ ↦ trimmedHinge β (-x - eps) := fun x y hxy ↦ by
  dsimp only; rw [trimmedHinge_eq_min_max, trimmedHinge_eq_min_max]
  refine min_le_min le_rfl (max_le_max le_rfl ?_)
  have h1 : -y - eps ≤ -x - eps := by linarith
  linarith [mul_le_mul_of_nonneg_left h1 hβ]

private lemma iterFromOne_unique_of_step_unique {α : Type*} {P : α → α → Prop} {step : α → α}
    {w₁ : α} (huniq : ∀ u v, P u v → v = step u) {w' : ℕ → α}
    (hw'0 : w' 0 = w₁) (hw'1 : w' 1 = w₁) (hw'traj : ∀ t : ℕ, 1 ≤ t → P (w' t) (w' (t + 1))) :
    w' = iterFromOne (fun _ u ↦ step u) w₁ := by
  funext t; induction t with
  | zero => exact hw'0.trans (iterFromOne_zero _ _).symm
  | succ n ih => cases n with
    | zero => exact hw'1.trans (iterFromOne_one _ _).symm
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      have h' := hw'traj (m + 1) hm1; rw [ih] at h'
      exact (huniq _ _ h').trans (iterFromOne_succ (fun _ u ↦ step u) w₁ hm1).symm

private lemma ivt_linear_trimmedHinge {a c β eps : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hβ : 0 ≤ β) :
    let σ : ℝ → ℝ := fun x ↦ trimmedHinge β (-x - eps)
    let φ : ℝ → ℝ := fun x ↦ x + c * (σ x * (-1) + (1 - σ x) * a)
    Continuous φ ∧ StrictMono φ ∧ ∀ y : ℝ, ∃! x : ℝ, φ x = y := by
  intro σ φ
  have hσ_cont : Continuous σ := by
    rw [show σ = fun x ↦ min 1 (max 0 (1 + β * (-x - eps))) from
      funext fun x ↦ trimmedHinge_eq_min_max β (-x - eps)]; fun_prop
  have hφ_cont : Continuous φ := by dsimp only [φ]; fun_prop
  have hσ_anti : Antitone σ := antitone_trimmedHinge_neg_sub hβ
  have hφ_strict : StrictMono φ := fun x y hxy ↦ by
    have hmul : 0 ≤ c * ((a + 1) * (σ x - σ y)) :=
      mul_nonneg hc (mul_nonneg (by linarith) (sub_nonneg.mpr (hσ_anti hxy.le)))
    dsimp only [φ]; linarith
  refine ⟨hφ_cont, hφ_strict, fun y ↦ ?_⟩
  have hlo : φ (y - c * a) ≤ y := by
    have hσ0 := trimmedHinge_nonneg β (-(y - c * a) - eps)
    have hσ1 := trimmedHinge_le_one β (-(y - c * a) - eps)
    have hval : σ (y - c * a) * (-1) + (1 - σ (y - c * a)) * a ≤ a := by
      nlinarith [mul_le_mul_of_nonneg_right (by linarith : 1 - σ (y - c * a) ≤ 1) ha]
    have hmul := mul_le_mul_of_nonneg_left hval hc; dsimp only [φ]; linarith
  have hhi : y ≤ φ (y + c) := by
    have hσ1 := trimmedHinge_le_one β (-(y + c) - eps)
    have hval : -1 ≤ σ (y + c) * (-1) + (1 - σ (y + c)) * a := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hσ1) ha]
    have hmul := mul_le_mul_of_nonneg_left hval hc; dsimp only [φ]; linarith
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by nlinarith : y - c * a ≤ y + c)
    hφ_cont.continuousOn ⟨hlo, hhi⟩
  exact ⟨x, hx, fun z hz ↦ hφ_strict.injective (hz.trans hx.symm)⟩

private lemma fin1_eq_smul_e0 (e₀ : EuclideanSpace ℝ (Fin 1))
    (he₀ : e₀ = WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) (w : EuclideanSpace ℝ (Fin 1)) :
    w = (w.ofLp 0) • e₀ := by
  ext i; obtain rfl : i = 0 := Fin.eq_zero i; simp [he₀]

private lemma fin1_linear_props (a : ℝ) :
    let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ a * w.ofLp 0
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ -(w.ofLp 0)
    ‖e₀‖ = 1 ∧ ConvexOn ℝ Set.univ f ∧ ConvexOn ℝ Set.univ g ∧
      Differentiable ℝ f ∧ Differentiable ℝ g ∧
      (∀ w, ∇ f w = a • e₀) ∧ (∀ w, ∇ g w = -e₀) ∧
      TauCeti.HasLipschitzGrad 0 f (∇ f) ∧ TauCeti.HasLipschitzGrad 0 g (∇ g) := by
  intro e₀ f g
  have he₀_sq : ‖e₀‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [e₀]
  have he₀_norm : ‖e₀‖ = 1 := by nlinarith [norm_nonneg e₀]
  have hf_inner : f = fun w ↦ ⟪a • e₀, w⟫_ℝ := by
    ext w; rw [real_inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, e₀]; ring
  have hg_inner : g = fun w ↦ ⟪-e₀, w⟫_ℝ := by
    ext w; dsimp only [g]; rw [inner_neg_left, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, e₀]
  have hf_fd : ∀ w, HasFDerivAt f (innerSL ℝ (a • e₀)) w := fun w ↦ by
    rw [hf_inner]; exact (innerSL ℝ (a • e₀)).hasFDerivAt
  have hg_fd : ∀ w, HasFDerivAt g (innerSL ℝ (-e₀)) w := fun w ↦ by
    rw [hg_inner]; exact (innerSL ℝ (-e₀)).hasFDerivAt
  have hf_grad : ∀ w, ∇ f w = a • e₀ := fun w ↦
    (hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hf_fd w)).gradient
  have hg_grad : ∀ w, ∇ g w = -e₀ := fun w ↦
    (hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hg_fd w)).gradient
  refine ⟨he₀_norm, hf_inner ▸ (innerSL ℝ (a • e₀)).toLinearMap.convexOn convex_univ,
    hg_inner ▸ (innerSL ℝ (-e₀)).toLinearMap.convexOn convex_univ,
    fun w ↦ (hf_fd w).differentiableAt, fun w ↦ (hg_fd w).differentiableAt,
    hf_grad, hg_grad,
    ⟨le_rfl, fun w ↦ hf_grad w ▸ hf_fd w, fun x y ↦ by rw [hf_grad, hf_grad, sub_self]; simp⟩,
    ⟨le_rfl, fun w ↦ hg_grad w ▸ hg_fd w, fun x y ↦ by rw [hg_grad, hg_grad, sub_self]; simp⟩⟩

private lemma fin1_linear_lip_opt {a C : ℝ} (ha0 : 0 ≤ a) (haC : a ≤ C) (h1C : 1 ≤ C) :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ a * w.ofLp 0
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ -(w.ofLp 0)
    LipschitzWith (Real.toNNReal C) f ∧ LipschitzWith (Real.toNNReal C) g ∧
      IsConstrainedOpt f g (0 : EuclideanSpace ℝ (Fin 1)) := by
  intro f g
  have hprops := fin1_linear_props a; have hC : 0 ≤ C := zero_le_one.trans h1C
  refine ⟨?_, ?_, isConstrainedOpt_iff.mpr ⟨by simp [g], fun w hw ↦ ?_⟩⟩
  · rw [lipschitzWith_iff_norm_gradient_le hprops.2.2.2.1 hC]; intro w
    rw [hprops.2.2.2.2.2.1 w, norm_smul, Real.norm_of_nonneg ha0, hprops.1, mul_one]; exact haC
  · rw [lipschitzWith_iff_norm_gradient_le hprops.2.2.2.2.1 hC]; intro w
    rw [hprops.2.2.2.2.2.2.1 w, norm_neg, hprops.1]; exact h1C
  · have hw0 : 0 ≤ w.ofLp 0 := by dsimp only [g] at hw; linarith
    dsimp only [f]; simp only [WithLp.ofLp_zero, Pi.zero_apply, mul_zero]; positivity

private lemma fin1_ssppm_traj_existsUnique {a β eps eta : ℝ}
    (ha : 0 ≤ a) (hβ : 0 ≤ β) (heta : 0 ≤ eta) (w₁ : EuclideanSpace ℝ (Fin 1)) :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ a * w.ofLp 0
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ -(w.ofLp 0)
    ∃! w : ℕ → EuclideanSpace ℝ (Fin 1), w 0 = w₁ ∧ w 1 = w₁ ∧ IsSSPPMTraj β eps eta f g w := by
  intro f g
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have hprops := fin1_linear_props a
  have hivt := ivt_linear_trimmedHinge ha heta hβ (eps := eps)
  have hstep_eq : ∀ u v : EuclideanSpace ℝ (Fin 1),
      v = u - eta • switchingField (trimmedHinge β) eps f g v ↔
        (v.ofLp 0 + eta * (trimmedHinge β (-v.ofLp 0 - eps) * (-1) +
          (1 - trimmedHinge β (-v.ofLp 0 - eps)) * a)) = u.ofLp 0 := by
    intro u v
    have hfield : switchingField (trimmedHinge β) eps f g v =
        (trimmedHinge β (-v.ofLp 0 - eps) * (-1) +
          (1 - trimmedHinge β (-v.ofLp 0 - eps)) * a) • e₀ := by
      rw [switchingField_apply, hprops.2.2.2.2.2.1 v, hprops.2.2.2.2.2.2.1 v]
      dsimp only [g]; rw [smul_neg, smul_smul, ← neg_smul, ← mul_neg_one, ← add_smul]
    rw [hfield]; constructor
    · intro hv
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) hv
      simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        e₀] at h0
      linarith
    · intro h0
      rw [fin1_eq_smul_e0 e₀ rfl v, fin1_eq_smul_e0 e₀ rfl u, smul_smul, ← sub_smul]
      have hof : (v.ofLp 0 • e₀).ofLp 0 = v.ofLp 0 := by simp [e₀]
      congr 1; rw [hof]; linarith
  have hstep_uniq : ∀ u : EuclideanSpace ℝ (Fin 1),
      ∃! v : EuclideanSpace ℝ (Fin 1), v = u - eta • switchingField (trimmedHinge β) eps f g v := by
    intro u; obtain ⟨x, _, hx_uniq⟩ := hivt.2.2 (u.ofLp 0)
    refine ⟨x • e₀, (hstep_eq u (x • e₀)).mpr ?_, fun v hv ↦ ?_⟩
    · have hof : (x • e₀).ofLp 0 = x := by simp [e₀]
      rwa [hof]
    · rw [fin1_eq_smul_e0 e₀ rfl v, hx_uniq (v.ofLp 0) ((hstep_eq u v).mp hv)]
  let step := fun u ↦ (hstep_uniq u).choose
  have hspec : ∀ u, step u = u - eta • switchingField (trimmedHinge β) eps f g (step u) :=
    fun u ↦ (hstep_uniq u).choose_spec.1
  let w := iterFromOne (fun _ u ↦ step u) w₁
  refine ⟨w, ⟨iterFromOne_zero _ _, iterFromOne_one _ _, ?_⟩, fun w' ⟨hw'0, hw'1, hw'traj⟩ ↦ ?_⟩
  · rw [isSSPPMTraj_iff]; intro t ht; dsimp only [w]; rw [iterFromOne_succ _ _ ht]; exact hspec _
  · exact iterFromOne_unique_of_step_unique (fun u v hv ↦
      ((hstep_uniq u).choose_spec.2 v hv).trans ((hstep_uniq u).choose_spec.2 _ (hspec u)).symm)
      hw'0 hw'1 hw'traj

/-- Literal-statement counterexample (`T = 1`) to the unshifted `[1, T]` formulation of SSPPM
convergence: on `EuclideanSpace ℝ (Fin 1)` with linear `f w = 2 * w.ofLp 0`, `g w = -(w.ofLp 0)`,
`wStar = 0`, `w₁ = -e₀`, `T = 1`, and `eta = 1`, all standing convexity, differentiability,
Lipschitz, smoothness, and optimality hypotheses hold and a unique global SSPPM trajectory exists,
yet the unshifted active set `ssgmActiveSet g eps w T` is empty. -/
theorem ssppm_thm5_counterexample_T1_empty :
    let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ (2 : ℝ) * w.ofLp 0
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ -(w.ofLp 0)
    let wStar : EuclideanSpace ℝ (Fin 1) := 0
    let w₁ : EuclideanSpace ℝ (Fin 1) := -e₀
    let T : ℕ := 1
    let eta : ℝ := 1
    let D : ℝ := ‖w₁ - wStar‖
    let eps : ℝ := D ^ 2 / (eta * T)
    let β : ℝ := 2 / eps
    ConvexOn ℝ Set.univ f ∧ ConvexOn ℝ Set.univ g ∧
      Differentiable ℝ f ∧ Differentiable ℝ g ∧
      LipschitzWith (Real.toNNReal 2) f ∧ LipschitzWith (Real.toNNReal 2) g ∧
      TauCeti.HasLipschitzGrad 0 f (∇ f) ∧ TauCeti.HasLipschitzGrad 0 g (∇ g) ∧
      IsConstrainedOpt f g wStar ∧ w₁ ≠ wStar ∧
      (∃! w : ℕ → EuclideanSpace ℝ (Fin 1),
        w 0 = w₁ ∧ w 1 = w₁ ∧ IsSSPPMTraj β eps eta f g w) ∧
      ∀ w : ℕ → EuclideanSpace ℝ (Fin 1),
        w 0 = w₁ → w 1 = w₁ → IsSSPPMTraj β eps eta f g w →
        ssgmActiveSet g eps w T = ∅ := by
  intro e₀ f g wStar w₁ T eta D eps β
  have hprops := fin1_linear_props 2
  have hD : D = 1 := by dsimp only [D, w₁, wStar]; rw [sub_zero, norm_neg, hprops.1]
  have heps : eps = 1 := by dsimp only [eps, T, eta]; rw [hD]; norm_num
  have hβ_eq : β = 2 := by dsimp only [β]; rw [heps]; norm_num
  have hlo := fin1_linear_lip_opt (a := 2) (C := 2) (by norm_num) le_rfl (by norm_num)
  have hw_ne : w₁ ≠ wStar := fun h ↦ by
    have hn := congrArg norm h; dsimp only [w₁, wStar] at hn
    rw [norm_neg, hprops.1, norm_zero] at hn; norm_num at hn
  refine ⟨hprops.2.1, hprops.2.2.1, hprops.2.2.2.1, hprops.2.2.2.2.1, hlo.1, hlo.2.1,
    hprops.2.2.2.2.2.2.2.1, hprops.2.2.2.2.2.2.2.2, hlo.2.2, hw_ne,
    fin1_ssppm_traj_existsUnique (by norm_num) (by rw [hβ_eq]; norm_num) (by norm_num) w₁,
    fun w _ hw1 _ ↦ ?_⟩
  ext t; simp only [mem_ssgmActiveSet_iff, Finset.notMem_empty, iff_false, not_and, not_lt]
  intro ht1 htT; obtain rfl := Nat.le_antisymm htT ht1; rw [hw1, heps]; simp [g, w₁, e₀]

/-- Literal-statement counterexample (`T = 2`) to the unshifted `[1, T]` formulation of SSPPM
convergence: on `EuclideanSpace ℝ (Fin 1)` with `f w = 100 * w.ofLp 0`, `g w = -(w.ofLp 0)`,
`wStar = 0`, `w₁ = e₀`, `T = 2`, and `eta = 1`, all standing assumptions hold and a unique global
SSPPM trajectory exists with `w 2 = (-40 / 81 : ℝ) • e₀`, `ssgmActiveSet g eps w T = {1, 2}`
(nonempty with strictly positive weight sum), and `ssgmAvg β eps g w A = (6481 / 6723 : ℝ) • e₀`,
yet `¬ IsEpsSolution f g wStar eps (ssgmAvg β eps g w A)`. -/
theorem ssppm_thm5_counterexample_T2_not_isEpsSolution :
    let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ (100 : ℝ) * w.ofLp 0
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ -(w.ofLp 0)
    let wStar : EuclideanSpace ℝ (Fin 1) := 0
    let w₁ : EuclideanSpace ℝ (Fin 1) := e₀
    let T : ℕ := 2
    let eta : ℝ := 1
    let D : ℝ := ‖w₁ - wStar‖
    let eps : ℝ := D ^ 2 / (eta * T)
    let β : ℝ := 2 / eps
    ConvexOn ℝ Set.univ f ∧ ConvexOn ℝ Set.univ g ∧
      Differentiable ℝ f ∧ Differentiable ℝ g ∧
      LipschitzWith (Real.toNNReal 100) f ∧ LipschitzWith (Real.toNNReal 100) g ∧
      TauCeti.HasLipschitzGrad 0 f (∇ f) ∧ TauCeti.HasLipschitzGrad 0 g (∇ g) ∧
      IsConstrainedOpt f g wStar ∧ w₁ ≠ wStar ∧
      (∃! w : ℕ → EuclideanSpace ℝ (Fin 1),
        w 0 = w₁ ∧ w 1 = w₁ ∧ IsSSPPMTraj β eps eta f g w) ∧
      ∀ w : ℕ → EuclideanSpace ℝ (Fin 1),
        w 0 = w₁ → w 1 = w₁ → IsSSPPMTraj β eps eta f g w →
        w 2 = (-40 / 81 : ℝ) • e₀ ∧ ssgmActiveSet g eps w T = {1, 2} ∧
          (ssgmActiveSet g eps w T).Nonempty ∧
          0 < ∑ t ∈ ssgmActiveSet g eps w T, (1 - trimmedHinge β (g (w t) - eps)) ∧
          ssgmAvg β eps g w (ssgmActiveSet g eps w T) = (6481 / 6723 : ℝ) • e₀ ∧
          ¬ IsEpsSolution f g wStar eps (ssgmAvg β eps g w (ssgmActiveSet g eps w T)) := by
  intro e₀ f g wStar w₁ T eta D eps β
  have hprops := fin1_linear_props 100
  have hD : D = 1 := by dsimp only [D, w₁, wStar]; rw [sub_zero, hprops.1]
  have heps : eps = 1 / 2 := by dsimp only [eps, T, eta]; rw [hD]; norm_num
  have hβ_eq : β = 4 := by dsimp only [β]; rw [heps]; norm_num
  have hlo := fin1_linear_lip_opt (a := 100) (C := 100) (by norm_num) le_rfl (by norm_num)
  have hw_ne : w₁ ≠ wStar := fun h ↦ by
    have hn := congrArg norm h; dsimp only [w₁, wStar] at hn
    rw [hprops.1, norm_zero] at hn; norm_num at hn
  refine ⟨hprops.2.1, hprops.2.2.1, hprops.2.2.2.1, hprops.2.2.2.2.1, hlo.1, hlo.2.1,
    hprops.2.2.2.2.2.2.2.1, hprops.2.2.2.2.2.2.2.2, hlo.2.2, hw_ne,
    fin1_ssppm_traj_existsUnique (by norm_num) (by rw [hβ_eq]; norm_num) (by norm_num) w₁,
    fun w _ hw1 hwtraj ↦ ?_⟩
  have hstep1 := hwtraj 1 le_rfl
  let w2star : EuclideanSpace ℝ (Fin 1) := (-40 / 81 : ℝ) • e₀
  have hgw2star : g w2star = 40 / 81 := by
    dsimp only [g, w2star]; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, e₀]; norm_num
  have htrim2 : trimmedHinge β (g w2star - eps) = 79 / 81 := by
    rw [hgw2star, heps, hβ_eq, trimmedHinge_eq_min_max]; norm_num
  have hhivt := ivt_linear_trimmedHinge (a := 100) (c := 1) (β := 4) (eps := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hw2_eq : w 2 = w2star := by
    have h1 : (w 2).ofLp 0 + 1 * (trimmedHinge 4 (-(w 2).ofLp 0 - 1 / 2) * (-1) +
        (1 - trimmedHinge 4 (-(w 2).ofLp 0 - 1 / 2)) * 100) = 1 := by
      have hf1 : switchingField (trimmedHinge β) eps f g (w 2) =
          (trimmedHinge 4 (-(w 2).ofLp 0 - 1 / 2) * (-1) +
            (1 - trimmedHinge 4 (-(w 2).ofLp 0 - 1 / 2)) * 100) • e₀ := by
        rw [switchingField_apply, hprops.2.2.2.2.2.1 (w 2), hprops.2.2.2.2.2.2.1 (w 2), hβ_eq, heps]
        dsimp only [g]; rw [smul_neg, smul_smul, ← neg_smul, ← mul_neg_one, ← add_smul]
      rw [hf1, hw1] at hstep1
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) hstep1
      simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        e₀, w₁, eta] at h0
      linarith
    have h2 : w2star.ofLp 0 + 1 * (trimmedHinge 4 (-w2star.ofLp 0 - 1 / 2) * (-1) +
        (1 - trimmedHinge 4 (-w2star.ofLp 0 - 1 / 2)) * 100) = 1 := by
      rw [show w2star.ofLp 0 = -40 / 81 by simp [w2star, e₀],
        show trimmedHinge 4 (-(-40 / 81) - 1 / 2) = 79 / 81 by
          rw [trimmedHinge_eq_min_max]; norm_num]; norm_num
    have hx := (hhivt.2.2 1).choose_spec.2
    rw [fin1_eq_smul_e0 e₀ rfl (w 2), (hx ((w 2).ofLp 0) h1).trans (hx (w2star.ofLp 0) h2).symm]
    exact (fin1_eq_smul_e0 e₀ rfl w2star).symm
  have hgw1 : g (w 1) = -1 := by rw [hw1]
  have hgw2 : g (w 2) = 40 / 81 := by rw [hw2_eq]; exact hgw2star
  have hA : ssgmActiveSet g eps w T = {1, 2} := by
    ext t; simp only [mem_ssgmActiveSet_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨ht1, ht2, _⟩ ↦ by omega, ?_⟩
    rintro (rfl | rfl)
    · exact ⟨le_rfl, by norm_num [T], by rw [hgw1, heps]; norm_num⟩
    · exact ⟨by norm_num, by norm_num [T], by rw [hgw2, heps]; norm_num⟩
  have htrim1 : trimmedHinge β (g (w 1) - eps) = 0 := by
    rw [hgw1, heps, hβ_eq, trimmedHinge_eq_min_max]; norm_num
  have hsum_pos : 0 < ∑ t ∈ ssgmActiveSet g eps w T, (1 - trimmedHinge β (g (w t) - eps)) := by
    rw [hA, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), htrim1, hw2_eq, htrim2]; norm_num
  have havg : ssgmAvg β eps g w (ssgmActiveSet g eps w T) = (6481 / 6723 : ℝ) • e₀ := by
    rw [ssgmAvg_def, hA, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    have hden : ∑ s ∈ ({1, 2} : Finset ℕ), (1 - trimmedHinge β (g (w s) - eps)) = 83 / 81 := by
      rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), htrim1, hw2_eq, htrim2]; norm_num
    rw [show ssgmWeights β eps g w {1, 2} 1 = 81 / 83 by
        rw [ssgmWeights_def, hden, htrim1]; norm_num,
      show ssgmWeights β eps g w {1, 2} 2 = 2 / 83 by
        rw [ssgmWeights_def, hden, hw2_eq, htrim2]; norm_num, hw1, hw2_eq]
    dsimp only [w₁, w2star]; rw [smul_smul, ← add_smul]; congr 1; norm_num
  have hnot_sol : ¬ IsEpsSolution f g wStar eps (ssgmAvg β eps g w (ssgmActiveSet g eps w T)) := by
    rw [isEpsSolution_iff, havg, heps]; rintro ⟨hf_gap, _⟩
    have hfval : f ((6481 / 6723 : ℝ) • e₀) = 100 * (6481 / 6723) := by dsimp only [f]; simp [e₀]
    rw [hfval, show f wStar = 0 by simp [f, wStar]] at hf_gap; norm_num at hf_gap
  exact ⟨hw2_eq, hA, hA ▸ Finset.insert_nonempty 1 {2}, hsum_pos, havg, hnot_sol⟩

end Counterexamples

section RepairedTheorem5

private lemma sum_Icc_sub_succ_opt (a : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, (a t - a (t + 1)) = a 1 - a (T + 1) := by
  induction T with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih]; ring

private lemma inner_sub_le_norm_sq_sub_div_of_eq_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {wNext wCurr wStar u : H} {eta : ℝ}
    (heta : 0 < eta) (hstep : wNext = wCurr - eta • u) :
    ⟪u, wNext - wStar⟫_ℝ ≤ (‖wCurr - wStar‖ ^ 2 - ‖wNext - wStar‖ ^ 2) / (2 * eta) := by
  have hid : ‖wCurr - wStar‖ ^ 2 =
      ‖wNext - wStar‖ ^ 2 + 2 * eta * ⟪u, wNext - wStar⟫_ℝ + eta ^ 2 * ‖u‖ ^ 2 := by
    have hdiff : wCurr - wStar = (wNext - wStar) + eta • u := by nth_rw 1 [hstep]; abel
    rw [hdiff, norm_add_sq_real, real_inner_smul_right, real_inner_comm (wNext - wStar) u,
      norm_smul, Real.norm_of_nonneg heta.le, mul_pow]; ring
  have hsq_nn : 0 ≤ eta ^ 2 * ‖u‖ ^ 2 := by positivity
  rw [le_div_iff₀ (by positivity)]; linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Repaired SSPPM complexity bound over shifted iterates: for convex differentiable
`f, g : H → ℝ`, a constrained optimum `wStar`, `0 < T`, `w₁ ≠ wStar`, `0 < eta`, and any
`1`-based SSPPM trajectory `w` with `w 1 = w₁`, `eps = ‖w₁ - wStar‖ ^ 2 / (eta * T)`, and
`β = 2 / eps`, the shifted sequence `v t = w (t + 1)` yields a nonempty active set
`A = ssgmActiveSet g eps v T`, strictly positive weight denominator, and an `eps`-solution
`ssgmAvg β eps g v A`. -/
theorem ssppm_convex_complexity_repaired {f g : H → ℝ} {wStar w₁ : H} {eta : ℝ} {T : ℕ}
    {w : ℕ → H}
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g)
    (hf_diff : Differentiable ℝ f) (hg_diff : Differentiable ℝ g)
    (hopt : IsConstrainedOpt f g wStar) (hT : 0 < T) (hw₁ : w₁ ≠ wStar) (heta : 0 < eta)
    (hw_init : w 1 = w₁)
    (hw_traj : IsSSPPMTraj (2 / (‖w₁ - wStar‖ ^ 2 / (eta * T)))
      (‖w₁ - wStar‖ ^ 2 / (eta * T)) eta f g w) :
    let v : ℕ → H := fun t ↦ w (t + 1)
    let eps : ℝ := ‖w₁ - wStar‖ ^ 2 / (eta * T)
    let β : ℝ := 2 / eps
    let A : Finset ℕ := ssgmActiveSet g eps v T
    let wBar : H := ssgmAvg β eps g v A
    A.Nonempty ∧
      0 < ∑ t ∈ A, (1 - trimmedHinge β (g (v t) - eps)) ∧
      IsEpsSolution f g wStar eps wBar := by
  intro v eps β A wBar
  have hD : 0 < ‖w₁ - wStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw₁)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have heps : 0 < eps := by dsimp only [eps]; positivity
  have hterm : ∀ t ∈ Finset.Icc 1 T,
      trimmedHinge β (g (v t) - eps) * (g (v t) - g wStar) +
          (1 - trimmedHinge β (g (v t) - eps)) * (f (v t) - f wStar) ≤
        (‖w t - wStar‖ ^ 2 - ‖w (t + 1) - wStar‖ ^ 2) / (2 * eta) := fun t ht ↦
    (inner_switchingField_sub_ge hf_conv hg_conv hf_diff hg_diff
      (trimmedHinge_nonneg β _) (trimmedHinge_le_one β _) wStar).trans
      (inner_sub_le_norm_sq_sub_div_of_eq_sub heta (hw_traj t (Finset.mem_Icc.mp ht).1))
  have hsum_le : ∑ t ∈ Finset.Icc 1 T,
      (trimmedHinge β (g (v t) - eps) * (g (v t) - g wStar) +
        (1 - trimmedHinge β (g (v t) - eps)) * (f (v t) - f wStar)) ≤ (eps / 2) * T := calc
    ∑ t ∈ Finset.Icc 1 T, _
        ≤ ∑ t ∈ Finset.Icc 1 T, (‖w t - wStar‖ ^ 2 - ‖w (t + 1) - wStar‖ ^ 2) / (2 * eta) :=
          Finset.sum_le_sum hterm
    _ = (‖w 1 - wStar‖ ^ 2 - ‖w (T + 1) - wStar‖ ^ 2) / (2 * eta) := by
          rw [← Finset.sum_div, sum_Icc_sub_succ_opt (fun t ↦ ‖w t - wStar‖ ^ 2) T]
    _ ≤ ‖w₁ - wStar‖ ^ 2 / (2 * eta) := by
          rw [hw_init]
          exact div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _)) (by positivity)
    _ = (eps / 2) * T := by
          dsimp only [eps]; have heta_ne := heta.ne'; have hT_ne := hT_pos.ne'; field_simp
  exact weighted_isEpsSolution_of_sum_le hf_conv hg_conv hopt.feasible hT heps rfl hsum_le

/-- `0`-indexed SSPPM convergence: if `w 0 = w₁` and `w (t + 1) = w t - eta • F (w (t + 1))`
holds for every `t : ℕ` (so `w 1, ..., w T` are genuine SSPPM iterates), then the unshifted
active set `ssgmActiveSet g eps w T` is nonempty and `ssgmAvg β eps g w A` is an `eps`-solution.
-/
theorem ssppm_convex_complexity_of_zero_indexed {f g : H → ℝ} {wStar w₁ : H} {eta : ℝ} {T : ℕ}
    {w : ℕ → H}
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g)
    (hf_diff : Differentiable ℝ f) (hg_diff : Differentiable ℝ g)
    (hopt : IsConstrainedOpt f g wStar) (hT : 0 < T) (hw₁ : w₁ ≠ wStar) (heta : 0 < eta)
    (hw_init : w 0 = w₁)
    (hw_traj : ∀ t : ℕ,
      w (t + 1) = w t - eta •
        switchingField (trimmedHinge (2 / (‖w₁ - wStar‖ ^ 2 / (eta * T))))
          (‖w₁ - wStar‖ ^ 2 / (eta * T)) f g (w (t + 1))) :
    let eps : ℝ := ‖w₁ - wStar‖ ^ 2 / (eta * T)
    let β : ℝ := 2 / eps
    let A : Finset ℕ := ssgmActiveSet g eps w T
    let wBar : H := ssgmAvg β eps g w A
    A.Nonempty ∧
      0 < ∑ t ∈ A, (1 - trimmedHinge β (g (w t) - eps)) ∧
      IsEpsSolution f g wStar eps wBar := by
  let w' : ℕ → H := fun t ↦ match t with | 0 => w₁ | n + 1 => w n
  have hw'_traj : IsSSPPMTraj (2 / (‖w₁ - wStar‖ ^ 2 / (eta * T)))
      (‖w₁ - wStar‖ ^ 2 / (eta * T)) eta f g w' := fun t ht ↦ by
    cases t with | zero => exact absurd ht (by norm_num) | succ n => exact hw_traj n
  simpa only [w'] using ssppm_convex_complexity_repaired hf_conv hg_conv hf_diff hg_diff
    hopt hT hw₁ heta hw_init hw'_traj

end RepairedTheorem5

/-! ### Lipschitz constant of trimmed-hinge switching field and step existence -/

section FixedPointExistence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Sharp Lipschitz constant `L + 2 * G ^ 2 * β` of `switchingField (trimmedHinge β) eps f g`
on a real Hilbert space when `0 ≤ β`, `0 ≤ G`, and `f, g` are `G`-Lipschitz and `L`-smooth. -/
theorem lipschitzWith_switchingField_trimmedHinge {β eps G L : ℝ} {f g : H → ℝ}
    (hβ : 0 ≤ β) (hG : 0 ≤ G)
    (hf_lip : LipschitzWith (Real.toNNReal G) f) (hg_lip : LipschitzWith (Real.toNNReal G) g)
    (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hg_smooth : TauCeti.HasLipschitzGrad L g (∇ g)) :
    LipschitzWith (Real.toNNReal (L + 2 * G ^ 2 * β))
      (switchingField (trimmedHinge β) eps f g) := by
  have hf_diff : Differentiable ℝ f := fun z ↦ (hf_smooth.hasFDerivAt z).differentiableAt
  have hg_diff : Differentiable ℝ g := fun z ↦ (hg_smooth.hasFDerivAt z).differentiableAt
  have hf_grad_le := (lipschitzWith_iff_norm_gradient_le hf_diff hG).mp hf_lip
  have hg_grad_le := (lipschitzWith_iff_norm_gradient_le hg_diff hG).mp hg_lip
  have hK_nonneg : 0 ≤ L + 2 * G ^ 2 * β := by have := hf_smooth.nonneg; positivity
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hK_nonneg,
    switchingField_apply, switchingField_apply]
  set sx := trimmedHinge β (g x - eps); set sy := trimmedHinge β (g y - eps)
  have hsx0 := trimmedHinge_nonneg β (g x - eps)
  have hsx1 := one_sub_trimmedHinge_nonneg β (g x - eps)
  have hsplit : (sx • ∇ g x + (1 - sx) • ∇ f x) - (sy • ∇ g y + (1 - sy) • ∇ f y) =
      sx • (∇ g x - ∇ g y) + (1 - sx) • (∇ f x - ∇ f y) + (sx - sy) • (∇ g y - ∇ f y) := by
    simp only [smul_sub, sub_smul, one_smul]; abel
  have ht1 : ‖sx • (∇ g x - ∇ g y)‖ ≤ sx * (L * ‖x - y‖) := by
    rw [norm_smul, Real.norm_of_nonneg hsx0]
    exact mul_le_mul_of_nonneg_left (hg_smooth.lipschitz x y) hsx0
  have ht2 : ‖(1 - sx) • (∇ f x - ∇ f y)‖ ≤ (1 - sx) * (L * ‖x - y‖) := by
    rw [norm_smul, Real.norm_of_nonneg hsx1]
    exact mul_le_mul_of_nonneg_left (hf_smooth.lipschitz x y) hsx1
  have hsig_diff : |sx - sy| ≤ β * G * ‖x - y‖ := by
    have h1 := abs_trimmedHinge_sub_le hβ (g x - eps) (g y - eps)
    rw [sub_sub_sub_cancel_right] at h1
    have h2 := hg_lip.dist_le_mul x y
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal G hG] at h2
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 hβ).trans_eq (by ring))
  have ht3 : ‖(sx - sy) • (∇ g y - ∇ f y)‖ ≤ 2 * G ^ 2 * β * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hgd : ‖∇ g y - ∇ f y‖ ≤ 2 * G :=
      (norm_sub_le _ _).trans (by linarith [hg_grad_le y, hf_grad_le y])
    exact (mul_le_mul hsig_diff hgd (norm_nonneg _) (by positivity)).trans_eq (by ring)
  rw [hsplit]
  calc ‖sx • (∇ g x - ∇ g y) + (1 - sx) • (∇ f x - ∇ f y) + (sx - sy) • (∇ g y - ∇ f y)‖
      ≤ ‖sx • (∇ g x - ∇ g y)‖ + ‖(1 - sx) • (∇ f x - ∇ f y)‖ +
          ‖(sx - sy) • (∇ g y - ∇ f y)‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ sx * (L * ‖x - y‖) + (1 - sx) * (L * ‖x - y‖) + 2 * G ^ 2 * β * ‖x - y‖ := by gcongr
    _ = (L + 2 * G ^ 2 * β) * ‖x - y‖ := by ring

/-- Weakened Lipschitz bound `2 * (L + G ^ 2 * β)` for `switchingField (trimmedHinge β) eps f g`
when `0 ≤ β`, `0 ≤ G`, and `f, g` are `G`-Lipschitz and `L`-smooth. -/
theorem lipschitzWith_two_mul_switchingField_trimmedHinge {β eps G L : ℝ} {f g : H → ℝ}
    (hβ : 0 ≤ β) (hG : 0 ≤ G)
    (hf_lip : LipschitzWith (Real.toNNReal G) f) (hg_lip : LipschitzWith (Real.toNNReal G) g)
    (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hg_smooth : TauCeti.HasLipschitzGrad L g (∇ g)) :
    LipschitzWith (Real.toNNReal (2 * (L + G ^ 2 * β)))
      (switchingField (trimmedHinge β) eps f g) :=
  (lipschitzWith_switchingField_trimmedHinge hβ hG hf_lip hg_lip hf_smooth hg_smooth).weaken
    (Real.toNNReal_le_toNNReal (by linarith [hf_smooth.nonneg]))

/-- Banach contraction step existence and uniqueness: if `F` is `GF`-Lipschitz (`0 ≤ GF`),
`0 ≤ eta`, and `eta * GF < 1`, then `wNext = wCurr - eta • F wNext` has a unique solution for every
`wCurr : H`. -/
theorem ssppmStep_existsUnique_of_contraction {F : H → H} {GF eta : ℝ}
    (hGF : 0 ≤ GF) (heta : 0 ≤ eta) (hF_lip : LipschitzWith (Real.toNNReal GF) F)
    (hlt : eta * GF < 1) (wCurr : H) :
    ∃! wNext : H, wNext = wCurr - eta • F wNext := by
  let T : H → H := fun w ↦ wCurr - eta • F w
  have hcw : ContractingWith (Real.toNNReal (eta * GF)) T := by
    refine ⟨by rw [← NNReal.coe_lt_coe, NNReal.coe_one,
      Real.coe_toNNReal _ (mul_nonneg heta hGF)]; exact hlt,
      LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (mul_nonneg heta hGF)]; dsimp only [T]
    rw [sub_sub_sub_cancel_left, ← smul_sub, norm_smul, Real.norm_of_nonneg heta, norm_sub_rev]
    have hF := hF_lip.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal GF hGF] at hF
    exact (mul_le_mul_of_nonneg_left hF heta).trans_eq (by ring)
  have hne : Nonempty H := ⟨wCurr⟩
  exact ⟨hcw.fixedPoint T, hcw.fixedPoint_isFixedPt.eq.symm,
    fun w hw ↦ hcw.fixedPoint_unique hw.symm⟩

/-- Unique global SSPPM trajectory existence under Banach contraction: for `G`-Lipschitz,
`L`-smooth `f, g` with `0 ≤ β`, `0 ≤ eta`, and `eta * (2 * (L + G ^ 2 * β)) < 1`, there exists a
unique `1`-based SSPPM trajectory `w` with `w 0 = w₁` and `w 1 = w₁`. -/
theorem ssppmIter_existsUnique_of_contraction {β eps G L eta : ℝ} {f g : H → ℝ}
    (hβ : 0 ≤ β) (hG : 0 ≤ G) (heta : 0 ≤ eta)
    (hf_lip : LipschitzWith (Real.toNNReal G) f) (hg_lip : LipschitzWith (Real.toNNReal G) g)
    (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hg_smooth : TauCeti.HasLipschitzGrad L g (∇ g))
    (hlt : eta * (2 * (L + G ^ 2 * β)) < 1) (w₁ : H) :
    ∃! w : ℕ → H, w 0 = w₁ ∧ w 1 = w₁ ∧ IsSSPPMTraj β eps eta f g w := by
  have hGF : 0 ≤ 2 * (L + G ^ 2 * β) := by have := hf_smooth.nonneg; positivity
  have hstep := ssppmStep_existsUnique_of_contraction hGF heta
    (lipschitzWith_two_mul_switchingField_trimmedHinge (eps := eps) hβ hG
      hf_lip hg_lip hf_smooth hg_smooth) hlt
  let step := fun u ↦ (hstep u).choose
  have hspec : ∀ u, step u = u - eta • switchingField (trimmedHinge β) eps f g (step u) :=
    fun u ↦ (hstep u).choose_spec.1
  let w := iterFromOne (fun _ u ↦ step u) w₁
  refine ⟨w, ⟨iterFromOne_zero _ _, iterFromOne_one _ _, ?_⟩, fun w' ⟨hw'0, hw'1, hw'traj⟩ ↦ ?_⟩
  · rw [isSSPPMTraj_iff]; intro t ht; dsimp only [w]; rw [iterFromOne_succ _ _ ht]; exact hspec _
  · exact iterFromOne_unique_of_step_unique (fun u v hv ↦
      ((hstep u).choose_spec.2 v hv).trans ((hstep u).choose_spec.2 _ (hspec u)).symm)
      hw'0 hw'1 hw'traj

/-- Browder–Göhde–Kirk nonexpansive fixed-point existence for an implicit SSPPM step: if
`∀ x, ‖F x‖ ≤ G`, `F` is `GF`-Lipschitz, `0 ≤ G`, `0 ≤ GF`, `0 ≤ eta`, and `eta * GF ≤ 1`, then
every `wCurr : H` admits a solution `wNext ∈ Metric.closedBall wCurr (eta * G)` to
`wNext = wCurr - eta • F wNext`. -/
theorem ssppmStep_exists_of_nonexpansive {F : H → H} {G GF eta : ℝ}
    (hG : 0 ≤ G) (hGF : 0 ≤ GF) (heta : 0 ≤ eta)
    (hF_bdd : ∀ x : H, ‖F x‖ ≤ G) (hF_lip : LipschitzWith (Real.toNNReal GF) F)
    (hle : eta * GF ≤ 1) (wCurr : H) :
    ∃ wNext ∈ Metric.closedBall wCurr (eta * G), wNext = wCurr - eta • F wNext := by
  let C : Set H := Metric.closedBall wCurr (eta * G); let T : H → H := fun w ↦ wCurr - eta • F w
  have hMaps : Set.MapsTo T C C := fun w _ ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]; dsimp only [T]
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg heta]
    exact mul_le_mul_of_nonneg_left (hF_bdd w) heta
  have hT : IsNonexpansiveOn C T := by
    rw [isNonexpansiveOn_iff]; intro x _ y _; dsimp only [T]
    rw [sub_sub_sub_cancel_left, ← smul_sub, norm_smul, Real.norm_of_nonneg heta, norm_sub_rev]
    have hF := hF_lip.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal GF hGF] at hF
    exact (mul_le_mul_of_nonneg_left hF heta).trans <|
      (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans_eq' (by ring) |>.trans_eq (one_mul _)
  obtain ⟨wNext, hwNext⟩ := hT.nonempty_fixedPointsOn
    ⟨wCurr, Metric.mem_closedBall_self (mul_nonneg heta hG)⟩
    Metric.isBounded_closedBall Metric.isClosed_closedBall (convex_closedBall wCurr (eta * G)) hMaps
  rw [mem_fixedPointsOn_iff] at hwNext; exact ⟨wNext, hwNext.1, hwNext.2.eq.symm⟩

/-- Global SSPPM trajectory existence under Browder–Göhde–Kirk nonexpansiveness: for `G`-Lipschitz,
`L`-smooth `f, g` with `0 ≤ β`, `0 ≤ G`, `0 ≤ eta`, and `eta * (2 * (L + G ^ 2 * β)) ≤ 1`, there
exists a `1`-based SSPPM trajectory `w` with `w 0 = w₁` and `w 1 = w₁`. -/
theorem ssppmIter_exists_of_nonexpansive {β eps G L eta : ℝ} {f g : H → ℝ}
    (hβ : 0 ≤ β) (hG : 0 ≤ G) (heta : 0 ≤ eta)
    (hf_lip : LipschitzWith (Real.toNNReal G) f) (hg_lip : LipschitzWith (Real.toNNReal G) g)
    (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hg_smooth : TauCeti.HasLipschitzGrad L g (∇ g))
    (hle : eta * (2 * (L + G ^ 2 * β)) ≤ 1) (w₁ : H) :
    ∃ w : ℕ → H, w 0 = w₁ ∧ w 1 = w₁ ∧ IsSSPPMTraj β eps eta f g w := by
  have hF_bdd : ∀ z : H, ‖switchingField (trimmedHinge β) eps f g z‖ ≤ G := fun z ↦
    norm_switchingField_le (trimmedHinge_nonneg β _) (trimmedHinge_le_one β _)
      ((lipschitzWith_iff_norm_gradient_le
        (fun x ↦ (hf_smooth.hasFDerivAt x).differentiableAt) hG).mp hf_lip z)
      ((lipschitzWith_iff_norm_gradient_le
        (fun x ↦ (hg_smooth.hasFDerivAt x).differentiableAt) hG).mp hg_lip z)
  have hGF : 0 ≤ 2 * (L + G ^ 2 * β) := by have := hf_smooth.nonneg; positivity
  have hstep : ∀ u : H, ∃ v : H, v = u - eta • switchingField (trimmedHinge β) eps f g v :=
    fun u ↦ by
      obtain ⟨v, _, hv⟩ := ssppmStep_exists_of_nonexpansive hG hGF heta hF_bdd
        (lipschitzWith_two_mul_switchingField_trimmedHinge (eps := eps) hβ hG
          hf_lip hg_lip hf_smooth hg_smooth) hle u
      exact ⟨v, hv⟩
  let w := iterFromOne (fun _ u ↦ (hstep u).choose) w₁
  refine ⟨w, iterFromOne_zero _ _, iterFromOne_one _ _, ?_⟩
  rw [isSSPPMTraj_iff]; intro t ht; dsimp only [w]; rw [iterFromOne_succ _ _ ht]
  exact (hstep (w t)).choose_spec

/-- End-to-end existence and repaired complexity guarantee for SSPPM on convex `G`-Lipschitz
`L`-smooth functions `f, g : H → ℝ` whenever `0 < eta` and the nonexpansiveness condition
`eta * (2 * (L + G ^ 2 * β)) ≤ 1` holds with `eps = ‖w₁ - wStar‖ ^ 2 / (eta * T)` and
`β = 2 / eps`. -/
theorem ssppm_complexity_of_lipschitz_smooth {f g : H → ℝ} {G L eta : ℝ} {wStar w₁ : H} {T : ℕ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g) (hG : 0 ≤ G)
    (hf_lip : LipschitzWith (Real.toNNReal G) f) (hg_lip : LipschitzWith (Real.toNNReal G) g)
    (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hg_smooth : TauCeti.HasLipschitzGrad L g (∇ g))
    (hopt : IsConstrainedOpt f g wStar) (hT : 0 < T) (hw₁ : w₁ ≠ wStar) (heta : 0 < eta)
    (hstep : eta * (2 * (L + G ^ 2 * (2 / (‖w₁ - wStar‖ ^ 2 / (eta * T))))) ≤ 1) :
    let eps : ℝ := ‖w₁ - wStar‖ ^ 2 / (eta * T)
    let β : ℝ := 2 / eps
    ∃ w : ℕ → H, w 0 = w₁ ∧ w 1 = w₁ ∧ IsSSPPMTraj β eps eta f g w ∧
      let v : ℕ → H := fun t ↦ w (t + 1)
      let A : Finset ℕ := ssgmActiveSet g eps v T
      let wBar : H := ssgmAvg β eps g v A
      A.Nonempty ∧ 0 < ∑ t ∈ A, (1 - trimmedHinge β (g (v t) - eps)) ∧
        IsEpsSolution f g wStar eps wBar := by
  intro eps β
  have hD : 0 < ‖w₁ - wStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw₁)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have heps : 0 < eps := by dsimp only [eps]; positivity
  have hβ : 0 ≤ β := by dsimp only [β]; positivity
  obtain ⟨w, hw0, hw1, hwtraj⟩ := ssppmIter_exists_of_nonexpansive (eps := eps) hβ hG heta.le
    hf_lip hg_lip hf_smooth hg_smooth hstep w₁
  exact ⟨w, hw0, hw1, hwtraj, ssppm_convex_complexity_repaired hf_conv hg_conv
    (fun z ↦ (hf_smooth.hasFDerivAt z).differentiableAt)
    (fun z ↦ (hg_smooth.hasFDerivAt z).differentiableAt) hopt hT hw₁ heta hw1 hwtraj⟩

end FixedPointExistence

end Papers.arxiv_2505_09146

end
