module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Antesh Upadhyay, Sang Bin Moon, and Abolfazl Hashemi, "Optimization via First-Order Switching
   Methods: Skew-Symmetric Dynamics and Optimistic Discretization", arXiv:2505.09146 (2025-05-14),
   https://arxiv.org/abs/2505.09146. Original paper copyright (c) 2025 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2505_09146.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Hard Switching Gradient Method (SGM) Convergence

Formalization of the hard Switching Gradient Method (SGM) on real Hilbert spaces, its active-index
averaging reduction, and non-asymptotic iteration complexity bounds for convex `G`-Lipschitz and
convex `L`-smooth constrained optimization problems.

## Main declarations

* `Papers.arxiv_2505_09146.sgmDir`, `Papers.arxiv_2505_09146.sgmDir_def`,
  `Papers.arxiv_2505_09146.sgmDir_of_le`, `Papers.arxiv_2505_09146.sgmDir_of_gt`,
  `Papers.arxiv_2505_09146.norm_sgmDir_le`: hard switching update direction choosing `∇ f w` when
  `g w ≤ eps` and `∇ g w` when `eps < g w`.
* `Papers.arxiv_2505_09146.sgmStep`, `Papers.arxiv_2505_09146.sgmStep_def`,
  `Papers.arxiv_2505_09146.sgmStep_apply`: single SGM step `w - eta • sgmDir f g eps w`.
* `Papers.arxiv_2505_09146.sgmIter`, `Papers.arxiv_2505_09146.sgmIter_def`,
  `Papers.arxiv_2505_09146.sgmIter_one`, `Papers.arxiv_2505_09146.sgmIter_succ`: `1`-based SGM
  iterate trajectory.
* `Papers.arxiv_2505_09146.sgmActiveSet`, `Papers.arxiv_2505_09146.sgmActiveSet_def`,
  `Papers.arxiv_2505_09146.mem_sgmActiveSet_iff`: active feasible-tolerance index set
  `{t ∈ Finset.Icc 1 T | g (w t) ≤ eps}`.
* `Papers.arxiv_2505_09146.uniformAvg`, `Papers.arxiv_2505_09146.uniformAvg_def`,
  `Papers.arxiv_2505_09146.convexOn_uniformAvg_le`,
  `Papers.arxiv_2505_09146.uniformAvg_le_const`: uniform average over a finite index set and
  Jensen inequalities for convex functions.
* `Papers.arxiv_2505_09146.sgm_isEpsSolution_of_sum_le`: reusable partition-averaging reduction
  from a cumulative switching suboptimality bound to nonemptiness of `sgmActiveSet` and
  `IsEpsSolution` of the uniform average iterate.
* `Papers.arxiv_2505_09146.sgm_convex_lipschitz_complexity`: `O(ε⁻²)` convergence guarantee of
  SGM for differentiable convex `G`-Lipschitz objective and constraint functions.
* `Papers.arxiv_2505_09146.sgm_convex_smooth_complexity`,
  `Papers.arxiv_2505_09146.sgm_convex_smooth_complexity_of_isMinOn`: `O(ε⁻²)` convergence
  guarantee of SGM for convex `L`-smooth objective and constraint functions bounded below or
  attaining global minima.
* `Papers.arxiv_2505_09146.sgm_fin2_witness`: concrete non-vacuity witness on
  `EuclideanSpace ℝ (Fin 2)` jointly instantiating both complexity theorems on non-degenerate
  problems with active constraints.

## Source correspondence

From `main.tex`:

* `\label{eq:SGM}`: `Papers.arxiv_2505_09146.sgmDir`, `Papers.arxiv_2505_09146.sgmStep`,
  `Papers.arxiv_2505_09146.sgmIter`.
* `\label{thm:sgm1}`: `Papers.arxiv_2505_09146.sgm_isEpsSolution_of_sum_le`,
  `Papers.arxiv_2505_09146.sgm_convex_lipschitz_complexity`.
* `\label{thm:sgm2}`: `Papers.arxiv_2505_09146.sgm_convex_smooth_complexity`,
  `Papers.arxiv_2505_09146.sgm_convex_smooth_complexity_of_isMinOn`.

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib.Optimization.FirstOrder
open scoped Gradient InnerProductSpace

namespace Papers.arxiv_2505_09146

/-! ### Hard SGM update definitions -/

section SgmDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Hard switching direction at `w`: uses `∇ f w` when `g w ≤ eps` and `∇ g w` when
`eps < g w`. -/
noncomputable def sgmDir (f g : H → ℝ) (eps : ℝ) (w : H) : H :=
  if g w ≤ eps then ∇ f w else ∇ g w

/-- Definitional equation for `Papers.arxiv_2505_09146.sgmDir`. -/
theorem sgmDir_def (f g : H → ℝ) (eps : ℝ) (w : H) :
    sgmDir f g eps w = if g w ≤ eps then ∇ f w else ∇ g w :=
  rfl

/-- Evaluation of `Papers.arxiv_2505_09146.sgmDir` in the feasible-tolerance regime
`g w ≤ eps`. -/
@[simp, grind =]
theorem sgmDir_of_le {f g : H → ℝ} {eps : ℝ} {w : H} (h : g w ≤ eps) :
    sgmDir f g eps w = ∇ f w := by
  rw [sgmDir_def, ite_eq_left h]

/-- Evaluation of `Papers.arxiv_2505_09146.sgmDir` in the violated-constraint regime
`eps < g w`. -/
@[simp, grind =]
theorem sgmDir_of_gt {f g : H → ℝ} {eps : ℝ} {w : H} (h : eps < g w) :
    sgmDir f g eps w = ∇ g w := by
  rw [sgmDir_def, ite_eq_right (not_le.mpr h)]

/-- Uniform norm bound for `Papers.arxiv_2505_09146.sgmDir` given bounds on `‖∇ f w‖` and
`‖∇ g w‖`. -/
theorem norm_sgmDir_le {f g : H → ℝ} {w : H} {G : ℝ} (eps : ℝ)
    (hf : ‖∇ f w‖ ≤ G) (hg : ‖∇ g w‖ ≤ G) :
    ‖sgmDir f g eps w‖ ≤ G := by
  rw [sgmDir_def]
  split_ifs
  · exact hf
  · exact hg

/-- One step of the hard Switching Gradient Method with tolerance `eps` and step size `eta`. -/
noncomputable def sgmStep (f g : H → ℝ) (eps eta : ℝ) (w : H) : H :=
  w - eta • sgmDir f g eps w

/-- Function-level definitional equation for `Papers.arxiv_2505_09146.sgmStep`. -/
theorem sgmStep_def (f g : H → ℝ) (eps eta : ℝ) :
    sgmStep f g eps eta = fun w ↦ w - eta • sgmDir f g eps w :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2505_09146.sgmStep`. -/
@[simp, grind =]
theorem sgmStep_apply (f g : H → ℝ) (eps eta : ℝ) (w : H) :
    sgmStep f g eps eta w = w - eta • sgmDir f g eps w :=
  rfl

/-- `1`-based iterate sequence of the hard Switching Gradient Method starting from `w₁` with
tolerance `eps` and step-size schedule `eta`. -/
noncomputable def sgmIter (f g : H → ℝ) (eps : ℝ) (eta : ℕ → ℝ) (w₁ : H) : ℕ → H :=
  iterFromOne (fun t w ↦ sgmStep f g eps (eta t) w) w₁

/-- Function-level definitional equation for `Papers.arxiv_2505_09146.sgmIter`. -/
theorem sgmIter_def (f g : H → ℝ) (eps : ℝ) (eta : ℕ → ℝ) (w₁ : H) :
    sgmIter f g eps eta w₁ = iterFromOne (fun t w ↦ sgmStep f g eps (eta t) w) w₁ :=
  rfl

/-- Initial iterate `Papers.arxiv_2505_09146.sgmIter f g eps eta w₁ 1 = w₁`. -/
@[simp, grind =]
theorem sgmIter_one (f g : H → ℝ) (eps : ℝ) (eta : ℕ → ℝ) (w₁ : H) :
    sgmIter f g eps eta w₁ 1 = w₁ := by
  rw [sgmIter_def, iterFromOne_one]

/-- One-step recurrence of `Papers.arxiv_2505_09146.sgmIter` for `1 ≤ t`. -/
theorem sgmIter_succ (f g : H → ℝ) (eps : ℝ) (eta : ℕ → ℝ) (w₁ : H) {t : ℕ} (ht : 1 ≤ t) :
    sgmIter f g eps eta w₁ (t + 1) =
      sgmStep f g eps (eta t) (sgmIter f g eps eta w₁ t) := by
  rw [sgmIter_def, iterFromOne_succ _ _ ht]

private lemma sgmIter_zero_step (f g : H → ℝ) (eps : ℝ) (w₁ : H) {t : ℕ} (ht : 1 ≤ t) :
    sgmIter f g eps (fun _ ↦ 0) w₁ t = w₁ := by
  induction t with
  | zero => exact absurd ht (by norm_num)
  | succ n ih =>
    cases n with
    | zero => exact sgmIter_one f g eps (fun _ ↦ 0) w₁
    | succ m =>
      rw [sgmIter_succ f g eps (fun _ ↦ 0) w₁ (Nat.succ_le_succ (Nat.zero_le m)),
        sgmStep_apply, zero_smul, sub_zero]
      exact ih (Nat.succ_le_succ (Nat.zero_le m))

private lemma sub_le_inner_sgmDir {f g : H → ℝ} {eps : ℝ} {x : H}
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g)
    (hf_diff : DifferentiableAt ℝ f x) (hg_diff : DifferentiableAt ℝ g x) (wStar : H) :
    (if g x ≤ eps then f x - f wStar else g x - g wStar) ≤
      ⟪sgmDir f g eps x, x - wStar⟫_ℝ := by
  split_ifs with hle
  · rw [sgmDir_of_le hle]
    have hgrad : HasFDerivAt f (innerSL ℝ (∇ f x)) x :=
      hasGradientAt_iff_hasFDerivAt_innerSL.mp hf_diff.hasGradientAt
    have htan := hf_conv.add_inner_le_of_hasFDerivAt hgrad wStar
    rw [show wStar - x = -(x - wStar) by abel, inner_neg_right] at htan
    linarith
  · rw [sgmDir_of_gt (lt_of_not_ge hle)]
    have hgrad : HasFDerivAt g (innerSL ℝ (∇ g x)) x :=
      hasGradientAt_iff_hasFDerivAt_innerSL.mp hg_diff.hasGradientAt
    have htan := hg_conv.add_inner_le_of_hasFDerivAt hgrad wStar
    rw [show wStar - x = -(x - wStar) by abel, inner_neg_right] at htan
    linarith

end SgmDefs

/-! ### Active index set -/

section ActiveSet

variable {H : Type*}

/-- Active index set `{t ∈ Finset.Icc 1 T | g (w t) ≤ eps}` of iterates satisfying the
constraint tolerance `eps`. -/
noncomputable def sgmActiveSet (g : H → ℝ) (eps : ℝ) (w : ℕ → H) (T : ℕ) : Finset ℕ :=
  (Finset.Icc 1 T).filter fun t ↦ g (w t) ≤ eps

/-- Definitional equation for `Papers.arxiv_2505_09146.sgmActiveSet`. -/
theorem sgmActiveSet_def (g : H → ℝ) (eps : ℝ) (w : ℕ → H) (T : ℕ) :
    sgmActiveSet g eps w T = (Finset.Icc 1 T).filter fun t ↦ g (w t) ≤ eps :=
  rfl

/-- Membership characterization for `Papers.arxiv_2505_09146.sgmActiveSet`. -/
@[simp, grind =]
theorem mem_sgmActiveSet_iff {g : H → ℝ} {eps : ℝ} {w : ℕ → H} {T t : ℕ} :
    t ∈ sgmActiveSet g eps w T ↔ 1 ≤ t ∧ t ≤ T ∧ g (w t) ≤ eps := by
  rw [sgmActiveSet_def, Finset.mem_filter, Finset.mem_Icc, and_assoc]

end ActiveSet

/-! ### Uniform averaging and partition reduction -/

section UniformAvg

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Uniform average `(A.card : ℝ)⁻¹ • ∑ t ∈ A, w t` of a sequence `w` over a finite index set
`A`. -/
noncomputable def uniformAvg (A : Finset ℕ) (w : ℕ → H) : H :=
  (A.card : ℝ)⁻¹ • ∑ t ∈ A, w t

/-- Definitional equation for `Papers.arxiv_2505_09146.uniformAvg`. -/
theorem uniformAvg_def (A : Finset ℕ) (w : ℕ → H) :
    uniformAvg A w = (A.card : ℝ)⁻¹ • ∑ t ∈ A, w t :=
  rfl

/-- Jensen inequality for `Papers.arxiv_2505_09146.uniformAvg` applied to a convex function `φ`
on a nonempty finite index set `A`. -/
theorem convexOn_uniformAvg_le {A : Finset ℕ} (hA : A.Nonempty) {φ : H → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) (w : ℕ → H) :
    φ (uniformAvg A w) ≤ (A.card : ℝ)⁻¹ * ∑ t ∈ A, φ (w t) := by
  have hcard : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hsum : ∑ _ ∈ A, (A.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']
  have hjensen := hφ.map_sum_le (t := A) (w := fun _ ↦ (A.card : ℝ)⁻¹) (p := w)
    (fun _ _ ↦ inv_nonneg.mpr hcard.le) hsum (fun _ _ ↦ Set.mem_univ _)
  rw [← Finset.smul_sum] at hjensen
  simpa only [uniformAvg_def, smul_eq_mul, ← Finset.mul_sum] using hjensen

/-- Uniform upper bound `φ (uniformAvg A w) ≤ C` when `φ` is convex, `A` is nonempty, and
`φ (w t) ≤ C` for every `t ∈ A`. -/
theorem uniformAvg_le_const {A : Finset ℕ} (hA : A.Nonempty) {φ : H → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) {w : ℕ → H} {C : ℝ} (hC : ∀ t ∈ A, φ (w t) ≤ C) :
    φ (uniformAvg A w) ≤ C := by
  have hcard : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  calc
    φ (uniformAvg A w)
      ≤ (A.card : ℝ)⁻¹ * ∑ t ∈ A, φ (w t) := convexOn_uniformAvg_le hA hφ w
    _ ≤ (A.card : ℝ)⁻¹ * ∑ _ ∈ A, C :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hC) (inv_nonneg.mpr hcard.le)
    _ = C := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul]

/-- Partition-averaging reduction for switching methods: if `f` and `g` are convex, `g wStar ≤ 0`,
`0 < T`, and the cumulative switching suboptimality over `Finset.Icc 1 T` is at most `eps * T`,
then `sgmActiveSet g eps w T` is nonempty and its uniform average is an `eps`-solution relative to
`wStar`. -/
theorem sgm_isEpsSolution_of_sum_le {f g : H → ℝ} {wStar : H} {eps : ℝ} {w : ℕ → H} {T : ℕ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g)
    (hgstar : g wStar ≤ 0) (hT : 0 < T)
    (hsum : ∑ t ∈ Finset.Icc 1 T,
      (if g (w t) ≤ eps then f (w t) - f wStar else g (w t) - g wStar) ≤ eps * (T : ℝ)) :
    (sgmActiveSet g eps w T).Nonempty ∧
      IsEpsSolution f g wStar eps (uniformAvg (sgmActiveSet g eps w T) w) := by
  let A : Finset ℕ := sgmActiveSet g eps w T
  let B : Finset ℕ := (Finset.Icc 1 T).filter fun t ↦ ¬ g (w t) ≤ eps
  have hsplit : ∑ t ∈ A, (f (w t) - f wStar) + ∑ t ∈ B, (g (w t) - g wStar) ≤ eps * (T : ℝ) := by
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 T) (fun t ↦ g (w t) ≤ eps)
      (fun t ↦ if g (w t) ≤ eps then f (w t) - f wStar else g (w t) - g wStar)
    have hAeq : ∑ t ∈ (Finset.Icc 1 T).filter (fun t ↦ g (w t) ≤ eps),
        (if g (w t) ≤ eps then f (w t) - f wStar else g (w t) - g wStar) =
        ∑ t ∈ A, (f (w t) - f wStar) := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      exact ite_eq_left (Finset.mem_filter.mp ht).2
    have hBeq : ∑ t ∈ B,
        (if g (w t) ≤ eps then f (w t) - f wStar else g (w t) - g wStar) =
        ∑ t ∈ B, (g (w t) - g wStar) := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      exact ite_eq_right (Finset.mem_filter.mp ht).2
    rw [hAeq, hBeq] at hpart
    linarith
  have hcard_nat : A.card + B.card = T := by
    have hfc := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 T)
      (fun t ↦ g (w t) ≤ eps) (fun _ ↦ (1 : ℕ))
    simpa only [A, B, sgmActiveSet_def, Finset.sum_const, smul_eq_mul, mul_one,
      Nat.card_Icc, Nat.add_sub_cancel] using hfc
  have hcard_real : (A.card : ℝ) + (B.card : ℝ) = (T : ℝ) := by
    exact_mod_cast hcard_nat
  have hB_gt : ∀ t ∈ B, eps < g (w t) - g wStar := fun t ht ↦ by
    have hgt : eps < g (w t) := lt_of_not_ge (Finset.mem_filter.mp ht).2
    linarith
  have hA_nonempty : A.Nonempty := by
    by_contra hA_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hA_empty
    have hAcard0 : A.card = 0 := by rw [hA_empty, Finset.card_empty]
    have hBcard : B.card = T := by omega
    have hB_nonempty : B.Nonempty := Finset.card_pos.mp (hBcard.symm ▸ hT)
    have hlt : ∑ _ ∈ B, eps < ∑ t ∈ B, (g (w t) - g wStar) :=
      Finset.sum_lt_sum_of_nonempty hB_nonempty hB_gt
    rw [Finset.sum_const, nsmul_eq_mul, hBcard] at hlt
    rw [hA_empty, Finset.sum_empty, zero_add] at hsplit
    linarith
  refine ⟨hA_nonempty, isEpsSolution_iff.mpr ⟨?_, ?_⟩⟩
  · have hB_ge : (B.card : ℝ) * eps ≤ ∑ t ∈ B, (g (w t) - g wStar) := by
      calc
        (B.card : ℝ) * eps = ∑ _ ∈ B, eps := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ t ∈ B, (g (w t) - g wStar) := Finset.sum_le_sum fun t ht ↦ (hB_gt t ht).le
    have hA_sum : ∑ t ∈ A, (f (w t) - f wStar) ≤ (A.card : ℝ) * eps := by
      have hTmul : eps * (T : ℝ) = (A.card : ℝ) * eps + (B.card : ℝ) * eps := by
        rw [← hcard_real]; ring
      linarith
    have hcard_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_nonempty.card_pos
    have hsub : ∑ t ∈ A, f (w t) - (A.card : ℝ) * f wStar ≤ (A.card : ℝ) * eps := by
      rwa [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hA_sum
    have hmul := mul_le_mul_of_nonneg_left
      (show ∑ t ∈ A, f (w t) ≤ (A.card : ℝ) * (f wStar + eps) by linarith)
      (inv_nonneg.mpr hcard_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul] at hmul
    have hj := convexOn_uniformAvg_le hA_nonempty hf_conv w
    linarith
  · exact uniformAvg_le_const hA_nonempty hg_conv fun t ht ↦ (mem_sgmActiveSet_iff.mp ht).2.2

end UniformAvg

/-! ### Non-asymptotic convergence of hard SGM -/

section Convergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma sum_Icc_sub_succ (a : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, (a t - a (t + 1)) = a 1 - a (T + 1) := by
  induction T with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)), ih]
    ring

private lemma sgm_sum_zero_of_eq_wStar {f g : H → ℝ} {wStar : H}
    (hgstar : g wStar ≤ 0) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T,
      (if g (sgmIter f g 0 (fun _ ↦ 0) wStar t) ≤ 0 then
        f (sgmIter f g 0 (fun _ ↦ 0) wStar t) - f wStar
      else g (sgmIter f g 0 (fun _ ↦ 0) wStar t) - g wStar) ≤ 0 * (T : ℝ) := by
  have hterm : ∀ t ∈ Finset.Icc 1 T,
      (if g (sgmIter f g 0 (fun _ ↦ 0) wStar t) ≤ 0 then
        f (sgmIter f g 0 (fun _ ↦ 0) wStar t) - f wStar
      else g (sgmIter f g 0 (fun _ ↦ 0) wStar t) - g wStar) = 0 := fun t ht ↦ by
    rw [sgmIter_zero_step f g 0 wStar (Finset.mem_Icc.mp ht).1, ite_eq_left hgstar, sub_self]
  rw [Finset.sum_eq_zero hterm, zero_mul]

/-- Convergence of hard SGM for differentiable convex `G`-Lipschitz objective and constraint
functions: with tolerance `eps = D * G / √T` and constant step size `eta = D / (G * √T)` (where
`D = ‖w₁ - wStar‖`), the active index set `sgmActiveSet g eps w T` is nonempty and its uniform
average is an `eps`-solution relative to `wStar`. -/
theorem sgm_convex_lipschitz_complexity {f g : H → ℝ} {G : ℝ} {wStar : H} {T : ℕ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g)
    (hf_diff : Differentiable ℝ f) (hg_diff : Differentiable ℝ g)
    (hG : 0 < G) (hf_lip : LipschitzWith (Real.toNNReal G) f)
    (hg_lip : LipschitzWith (Real.toNNReal G) g)
    (hopt : IsConstrainedOpt f g wStar) (hT : 0 < T) (w₁ : H) :
    let D : ℝ := ‖w₁ - wStar‖
    let eps : ℝ := D * G / Real.sqrt T
    let eta : ℝ := D / (G * Real.sqrt T)
    let w : ℕ → H := sgmIter f g eps (fun _ ↦ eta) w₁
    let A : Finset ℕ := sgmActiveSet g eps w T
    let wBar : H := uniformAvg A w
    A.Nonempty ∧ IsEpsSolution f g wStar eps wBar := by
  intro D eps eta w A wBar
  refine sgm_isEpsSolution_of_sum_le hf_conv hg_conv hopt.feasible hT ?_
  rcases (norm_nonneg (w₁ - wStar)).eq_or_lt with hD0 | hDpos
  · have hw₁ : w₁ = wStar := sub_eq_zero.mp (norm_eq_zero.mp hD0.symm)
    have heps0 : eps = 0 := by simp [eps, D, ← hD0]
    have heta0 : eta = 0 := by simp [eta, D, ← hD0]
    simpa only [w, hw₁, heps0, heta0] using sgm_sum_zero_of_eq_wStar (f := f) hopt.feasible T
  · have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTpos
    have heta_pos : 0 < eta := div_pos hDpos (mul_pos hG hsqrt_pos)
    have hf_grad : ∀ x : H, ‖∇ f x‖ ≤ G :=
      (lipschitzWith_iff_norm_gradient_le hf_diff hG.le).mp hf_lip
    have hg_grad : ∀ x : H, ‖∇ g x‖ ≤ G :=
      (lipschitzWith_iff_norm_gradient_le hg_diff hG.le).mp hg_lip
    have hterm : ∀ t ∈ Finset.Icc 1 T,
        (if g (w t) ≤ eps then f (w t) - f wStar else g (w t) - g wStar) ≤
          (‖w t - wStar‖ ^ 2 - ‖w (t + 1) - wStar‖ ^ 2) / (2 * eta) + eta * G ^ 2 / 2 := by
      intro t ht
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      have hconv := sub_le_inner_sgmDir (eps := eps) hf_conv hg_conv
        (hf_diff (w t)) (hg_diff (w t)) wStar
      have hstep : w (t + 1) = w t - eta • sgmDir f g eps (w t) := by
        simpa only [w, sgmStep_apply] using sgmIter_succ f g eps (fun _ ↦ eta) w₁ ht1
      have hid := inner_step_eq_norm_sq_sub_div (wStar := wStar) heta_pos.ne' hstep
      have hu_norm : ‖sgmDir f g eps (w t)‖ ≤ G :=
        norm_sgmDir_le eps (hf_grad (w t)) (hg_grad (w t))
      have hu_sq : ‖sgmDir f g eps (w t)‖ ^ 2 ≤ G ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) hG.le).mpr hu_norm
      have hmul : eta * ‖sgmDir f g eps (w t)‖ ^ 2 / 2 ≤ eta * G ^ 2 / 2 := by
        gcongr
      linarith
    have hsum_le : ∑ t ∈ Finset.Icc 1 T,
        (if g (w t) ≤ eps then f (w t) - f wStar else g (w t) - g wStar) ≤
        D ^ 2 / (2 * eta) + (T : ℝ) * (eta * G ^ 2 / 2) := by
      calc
        ∑ t ∈ Finset.Icc 1 T,
            (if g (w t) ≤ eps then f (w t) - f wStar else g (w t) - g wStar)
          ≤ ∑ t ∈ Finset.Icc 1 T,
              ((‖w t - wStar‖ ^ 2 - ‖w (t + 1) - wStar‖ ^ 2) / (2 * eta) + eta * G ^ 2 / 2) :=
            Finset.sum_le_sum hterm
        _ = (∑ t ∈ Finset.Icc 1 T, (‖w t - wStar‖ ^ 2 - ‖w (t + 1) - wStar‖ ^ 2)) / (2 * eta) +
              (T : ℝ) * (eta * G ^ 2 / 2) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Nat.card_Icc,
              Nat.add_sub_cancel, nsmul_eq_mul]
        _ = (D ^ 2 - ‖w (T + 1) - wStar‖ ^ 2) / (2 * eta) + (T : ℝ) * (eta * G ^ 2 / 2) := by
            rw [sum_Icc_sub_succ (fun t ↦ ‖w t - wStar‖ ^ 2) T]
            simp only [w, D, sgmIter_one]
        _ ≤ D ^ 2 / (2 * eta) + (T : ℝ) * (eta * G ^ 2 / 2) := by
            have hnn : 0 ≤ ‖w (T + 1) - wStar‖ ^ 2 / (2 * eta) := by positivity
            rw [sub_div]
            linarith
    refine hsum_le.trans_eq ?_
    have hsq : Real.sqrt T ^ 2 = (T : ℝ) := Real.sq_sqrt hTpos.le
    dsimp only [eps, eta]
    field_simp [hDpos.ne', hG.ne', hsqrt_pos.ne']
    nlinarith [hsq]

private lemma sgm_smooth_stepsize_bound {L D Δmax : ℝ} {T : ℕ}
    (hL : 0 < L) (hD : 0 < D) (hΔ : 0 ≤ Δmax) (hT : 0 < T) :
    let eps : ℝ := 2 * L * D ^ 2 / T + Real.sqrt (8 * L * D ^ 2 * Δmax / T)
    let eta : ℝ :=
      if Δmax = 0 then 1 / (2 * L)
      else min (1 / (2 * L)) (Real.sqrt (D ^ 2 / (2 * L * Δmax * T)))
    D ^ 2 / eta + 2 * L * eta * (T : ℝ) * Δmax ≤ eps * (T : ℝ) := by
  intro eps eta
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hepsT : eps * (T : ℝ) =
      2 * L * D ^ 2 + 2 * Real.sqrt (2 * L * D ^ 2 * Δmax * (T : ℝ)) := by
    dsimp only [eps]
    rw [add_mul, div_mul_cancel₀ _ hTpos.ne']
    congr 1
    have hmul_sqrt : Real.sqrt (8 * L * D ^ 2 * Δmax / (T : ℝ)) * (T : ℝ) =
        Real.sqrt (8 * L * D ^ 2 * Δmax * (T : ℝ)) := by
      symm
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow,
        Real.sq_sqrt (by positivity)]
      field_simp [hTpos.ne']
    rw [hmul_sqrt, show 8 * L * D ^ 2 * Δmax * (T : ℝ) =
        2 ^ 2 * (2 * L * D ^ 2 * Δmax * (T : ℝ)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hepsT]
  by_cases hΔ0 : Δmax = 0
  · have heta_eq : eta = 1 / (2 * L) := ite_eq_left hΔ0
    have h1 : D ^ 2 / (1 / (2 * L)) = 2 * L * D ^ 2 := by field_simp [hL.ne']
    simp only [heta_eq, hΔ0, h1, mul_zero, zero_mul, Real.sqrt_zero, add_zero, le_refl]
  · have hΔpos : 0 < Δmax := lt_of_le_of_ne hΔ (Ne.symm hΔ0)
    let s : ℝ := Real.sqrt (D ^ 2 / (2 * L * Δmax * (T : ℝ)))
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hs_sq : s ^ 2 = D ^ 2 / (2 * L * Δmax * (T : ℝ)) :=
      Real.sq_sqrt (by positivity)
    have heta_eq : eta = min (1 / (2 * L)) s := ite_eq_right hΔ0
    have hprod_s : 2 * L * s * (T : ℝ) * Δmax =
        Real.sqrt (2 * L * D ^ 2 * Δmax * (T : ℝ)) := by
      symm
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
      have hsq : (2 * L * s * (T : ℝ) * Δmax) ^ 2 =
          (2 * L * (T : ℝ) * Δmax) ^ 2 * s ^ 2 := by ring
      rw [hsq, hs_sq]
      field_simp [hL.ne', hΔpos.ne', hTpos.ne']
    have hdiv_s : D ^ 2 / s = Real.sqrt (2 * L * D ^ 2 * Δmax * (T : ℝ)) := by
      symm
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow, hs_sq]
      field_simp [hL.ne', hΔpos.ne', hTpos.ne']
    rcases le_total (1 / (2 * L)) s with hle | hge
    · have heta_val : eta = 1 / (2 * L) := heta_eq.trans (min_eq_left hle)
      rw [heta_val]
      have hfirst : D ^ 2 / (1 / (2 * L)) = 2 * L * D ^ 2 := by field_simp [hL.ne']
      have hsecond : 2 * L * (1 / (2 * L)) * (T : ℝ) * Δmax ≤
          2 * L * s * (T : ℝ) * Δmax := by
        have h1 := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * L)
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (T : ℝ) * Δmax)
        linarith
      have hsqrt_nn : 0 ≤ Real.sqrt (2 * L * D ^ 2 * Δmax * (T : ℝ)) := Real.sqrt_nonneg _
      linarith
    · have heta_val : eta = s := heta_eq.trans (min_eq_right hge)
      rw [heta_val, hdiv_s, hprod_s]
      have hfirst_nn : 0 ≤ 2 * L * D ^ 2 := by positivity
      linarith

/-- Convergence of hard SGM for convex `L`-smooth objective and constraint functions bounded below
on a real Hilbert space: with `Δmax = max (f wStar - ⨅ x, f x) (g wStar - ⨅ x, g x)`,
`D = ‖w₁ - wStar‖`, tolerance `eps = 2 * L * D ^ 2 / T + √(8 * L * D ^ 2 * Δmax / T)`, and step
size `eta = 1 / (2 * L)` when `Δmax = 0` or `min (1 / (2 * L)) √(D ^ 2 / (2 * L * Δmax * T))`
otherwise (branching explicitly on `Δmax = 0` to guard against totalized division by zero),
`sgmActiveSet g eps w T` is nonempty and its uniform average is an `eps`-solution relative to
`wStar`. -/
theorem sgm_convex_smooth_complexity {f g : H → ℝ} {L : ℝ} {wStar : H} {T : ℕ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g)
    (hL : 0 < L)
    (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hg_smooth : TauCeti.HasLipschitzGrad L g (∇ g))
    (hf_bdd : BddBelow (Set.range f)) (hg_bdd : BddBelow (Set.range g))
    (hopt : IsConstrainedOpt f g wStar) (hT : 0 < T) (w₁ : H) :
    let fInf : ℝ := ⨅ x, f x
    let gInf : ℝ := ⨅ x, g x
    let Δmax : ℝ := max (f wStar - fInf) (g wStar - gInf)
    let D : ℝ := ‖w₁ - wStar‖
    let eps : ℝ := 2 * L * D ^ 2 / T + Real.sqrt (8 * L * D ^ 2 * Δmax / T)
    let eta : ℝ :=
      if Δmax = 0 then 1 / (2 * L)
      else min (1 / (2 * L)) (Real.sqrt (D ^ 2 / (2 * L * Δmax * T)))
    let w : ℕ → H := sgmIter f g eps (fun _ ↦ eta) w₁
    let A : Finset ℕ := sgmActiveSet g eps w T
    let wBar : H := uniformAvg A w
    A.Nonempty ∧ IsEpsSolution f g wStar eps wBar := by
  intro fInf gInf Δmax D eps eta w A wBar
  refine sgm_isEpsSolution_of_sum_le hf_conv hg_conv hopt.feasible hT ?_
  have hf_gap_nonneg : 0 ≤ f wStar - fInf := sub_nonneg.mpr (ciInf_le hf_bdd wStar)
  have hΔ_nonneg : 0 ≤ Δmax := hf_gap_nonneg.trans (le_max_left _ _)
  rcases (norm_nonneg (w₁ - wStar)).eq_or_lt with hD0 | hDpos
  · by_cases hΔ0 : Δmax = 0
    · have hw₁ : w₁ = wStar := sub_eq_zero.mp (norm_eq_zero.mp hD0.symm)
      have heps0 : eps = 0 := by simp [eps, D, ← hD0]
      have hf_gap0 : f wStar - fInf = 0 :=
        le_antisymm ((le_max_left _ _).trans_eq hΔ0) hf_gap_nonneg
      have hg_gap0 : g wStar - gInf = 0 :=
        le_antisymm ((le_max_right _ _).trans_eq hΔ0) (sub_nonneg.mpr (ciInf_le hg_bdd wStar))
      have hgrad_f0 : ∇ f wStar = 0 := by
        have hsq := norm_grad_sq_le_two_mul_sub_of_bddBelow hf_smooth hf_bdd wStar
        have hle : ‖∇ f wStar‖ ^ 2 ≤ 0 := by simpa only [fInf, hf_gap0, mul_zero] using hsq
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
      have hgrad_g0 : ∇ g wStar = 0 := by
        have hsq := norm_grad_sq_le_two_mul_sub_of_bddBelow hg_smooth hg_bdd wStar
        have hle : ‖∇ g wStar‖ ^ 2 ≤ 0 := by simpa only [gInf, hg_gap0, mul_zero] using hsq
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
      have hdir0 : sgmDir f g eps wStar = 0 := by
        rw [sgmDir_def]
        split_ifs
        · exact hgrad_f0
        · exact hgrad_g0
      have hw_const : ∀ t : ℕ, 1 ≤ t → w t = wStar := by
        intro t ht
        induction t with
        | zero => exact absurd ht (by norm_num)
        | succ n ih =>
          cases n with
          | zero => simpa only [w, hw₁] using sgmIter_one f g eps (fun _ ↦ eta) wStar
          | succ m =>
            have hprev : w (m + 1) = wStar := ih (Nat.succ_le_succ (Nat.zero_le m))
            calc
              w (m + 1 + 1) = sgmStep f g eps eta (w (m + 1)) :=
                sgmIter_succ f g eps (fun _ ↦ eta) w₁ (Nat.succ_le_succ (Nat.zero_le m))
              _ = wStar - eta • sgmDir f g eps wStar := by rw [hprev, sgmStep_apply]
              _ = wStar := by rw [hdir0, smul_zero, sub_zero]
      have hterm0 : ∀ t ∈ Finset.Icc 1 T,
          (if g (w t) ≤ eps then f (w t) - f wStar else g (w t) - g wStar) = 0 := fun t ht ↦ by
        rw [hw_const t (Finset.mem_Icc.mp ht).1, heps0, ite_eq_left hopt.feasible, sub_self]
      rw [Finset.sum_eq_zero hterm0, heps0, zero_mul]
    · have hw₁ : w₁ = wStar := sub_eq_zero.mp (norm_eq_zero.mp hD0.symm)
      have heps0 : eps = 0 := by simp [eps, D, ← hD0]
      have heta0 : eta = 0 := by
        simp only [eta, ite_eq_right hΔ0, D, ← hD0, sq, zero_mul, zero_div, Real.sqrt_zero]
        exact min_eq_right (by positivity)
      simpa only [w, hw₁, heps0, heta0] using sgm_sum_zero_of_eq_wStar (f := f) hopt.feasible T
  · have heta_pos : 0 < eta := by
      dsimp only [eta]
      split_ifs with hΔ0
      · positivity
      · have hΔpos : 0 < Δmax := lt_of_le_of_ne hΔ_nonneg (Ne.symm hΔ0)
        exact lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
    have heta_le : eta ≤ 1 / (2 * L) := by
      dsimp only [eta]
      split_ifs
      · exact le_rfl
      · exact min_le_left _ _
    have hhalf : (1 / 2 : ℝ) ≤ 1 - eta * L := by
      have hmul : eta * L ≤ 1 / 2 := by
        have h1 := mul_le_mul_of_nonneg_right heta_le hL.le
        have hrew : 1 / (2 * L) * L = 1 / 2 := by field_simp [hL.ne']
        linarith
      linarith
    let phi : ℕ → ℝ := fun t ↦ if g (w t) ≤ eps then f (w t) - f wStar else g (w t) - g wStar
    have hterm : ∀ t ∈ Finset.Icc 1 T,
        (1 - eta * L) * phi t ≤
          (‖w t - wStar‖ ^ 2 - ‖w (t + 1) - wStar‖ ^ 2) / (2 * eta) + eta * L * Δmax := by
      intro t ht
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      have hconv : phi t ≤ ⟪sgmDir f g eps (w t), w t - wStar⟫_ℝ :=
        sub_le_inner_sgmDir (eps := eps) hf_conv hg_conv
          (hf_smooth.hasFDerivAt (w t)).differentiableAt
          (hg_smooth.hasFDerivAt (w t)).differentiableAt wStar
      have hstep : w (t + 1) = w t - eta • sgmDir f g eps (w t) := by
        simpa only [w, sgmStep_apply] using sgmIter_succ f g eps (fun _ ↦ eta) w₁ ht1
      have hid := inner_step_eq_norm_sq_sub_div (wStar := wStar) heta_pos.ne' hstep
      have hnorm_sq : ‖sgmDir f g eps (w t)‖ ^ 2 ≤ 2 * L * (phi t + Δmax) := by
        dsimp only [phi]
        split_ifs with hle
        · rw [sgmDir_of_le hle]
          have hself := norm_grad_sq_le_two_mul_sub_of_bddBelow hf_smooth hf_bdd (w t)
          have hgap : f wStar - fInf ≤ Δmax := le_max_left _ _
          have hdecomp : f (w t) - fInf ≤ f (w t) - f wStar + Δmax := by linarith
          exact hself.trans (mul_le_mul_of_nonneg_left hdecomp (by positivity))
        · rw [sgmDir_of_gt (lt_of_not_ge hle)]
          have hself := norm_grad_sq_le_two_mul_sub_of_bddBelow hg_smooth hg_bdd (w t)
          have hgap : g wStar - gInf ≤ Δmax := le_max_right _ _
          have hdecomp : g (w t) - gInf ≤ g (w t) - g wStar + Δmax := by linarith
          exact hself.trans (mul_le_mul_of_nonneg_left hdecomp (by positivity))
      have hmul : eta * ‖sgmDir f g eps (w t)‖ ^ 2 / 2 ≤ eta * L * (phi t + Δmax) := by
        have h1 := mul_le_mul_of_nonneg_left hnorm_sq (by positivity : 0 ≤ eta / 2)
        have h2 : eta / 2 * (2 * L * (phi t + Δmax)) = eta * L * (phi t + Δmax) := by ring
        have h3 : eta / 2 * ‖sgmDir f g eps (w t)‖ ^ 2 = eta * ‖sgmDir f g eps (w t)‖ ^ 2 / 2 := by
          ring
        linarith
      linarith
    have hsum_scaled : (1 - eta * L) * ∑ t ∈ Finset.Icc 1 T, phi t ≤
        D ^ 2 / (2 * eta) + L * eta * (T : ℝ) * Δmax := by
      calc
        (1 - eta * L) * ∑ t ∈ Finset.Icc 1 T, phi t
          = ∑ t ∈ Finset.Icc 1 T, (1 - eta * L) * phi t := Finset.mul_sum _ _ _
        _ ≤ ∑ t ∈ Finset.Icc 1 T,
              ((‖w t - wStar‖ ^ 2 - ‖w (t + 1) - wStar‖ ^ 2) / (2 * eta) + eta * L * Δmax) :=
            Finset.sum_le_sum hterm
        _ = (∑ t ∈ Finset.Icc 1 T, (‖w t - wStar‖ ^ 2 - ‖w (t + 1) - wStar‖ ^ 2)) / (2 * eta) +
              (T : ℝ) * (eta * L * Δmax) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Nat.card_Icc,
              Nat.add_sub_cancel, nsmul_eq_mul]
        _ = (D ^ 2 - ‖w (T + 1) - wStar‖ ^ 2) / (2 * eta) + L * eta * (T : ℝ) * Δmax := by
            rw [sum_Icc_sub_succ (fun t ↦ ‖w t - wStar‖ ^ 2) T]
            simp only [w, D, sgmIter_one]
            ring
        _ ≤ D ^ 2 / (2 * eta) + L * eta * (T : ℝ) * Δmax := by
            have hnn : 0 ≤ ‖w (T + 1) - wStar‖ ^ 2 / (2 * eta) := by positivity
            rw [sub_div]
            linarith
    have hsum_raw : ∑ t ∈ Finset.Icc 1 T, phi t ≤
        D ^ 2 / eta + 2 * L * eta * (T : ℝ) * Δmax := by
      rcases le_or_gt (∑ t ∈ Finset.Icc 1 T, phi t) 0 with hnonpos | hpos
      · have h1 : 0 ≤ D ^ 2 / eta := by positivity
        have h2 : 0 ≤ 2 * L * eta * (T : ℝ) * Δmax := by positivity
        linarith
      · have hmul : (1 / 2 : ℝ) * ∑ t ∈ Finset.Icc 1 T, phi t ≤
            (1 - eta * L) * ∑ t ∈ Finset.Icc 1 T, phi t :=
          mul_le_mul_of_nonneg_right hhalf hpos.le
        have hdiv : D ^ 2 / (2 * eta) = (D ^ 2 / eta) / 2 := by ring
        linarith
    exact hsum_raw.trans (sgm_smooth_stepsize_bound hL hDpos hΔ_nonneg hT)

/-- Corollary of `Papers.arxiv_2505_09146.sgm_convex_smooth_complexity` when `f` and `g` attain
their global minima at `xf` and `xg`, expressing the optimality gap bound directly as
`Δmax = max (f wStar - f xf) (g wStar - g xg)` (with explicit `Δmax = 0` step-size branching to
guard against totalized division by zero). -/
theorem sgm_convex_smooth_complexity_of_isMinOn {f g : H → ℝ} {L : ℝ} {xf xg wStar : H} {T : ℕ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g)
    (hL : 0 < L)
    (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hg_smooth : TauCeti.HasLipschitzGrad L g (∇ g))
    (hf_min : IsMinOn f Set.univ xf) (hg_min : IsMinOn g Set.univ xg)
    (hopt : IsConstrainedOpt f g wStar) (hT : 0 < T) (w₁ : H) :
    let Δmax : ℝ := max (f wStar - f xf) (g wStar - g xg)
    let D : ℝ := ‖w₁ - wStar‖
    let eps : ℝ := 2 * L * D ^ 2 / T + Real.sqrt (8 * L * D ^ 2 * Δmax / T)
    let eta : ℝ :=
      if Δmax = 0 then 1 / (2 * L)
      else min (1 / (2 * L)) (Real.sqrt (D ^ 2 / (2 * L * Δmax * T)))
    let w : ℕ → H := sgmIter f g eps (fun _ ↦ eta) w₁
    let A : Finset ℕ := sgmActiveSet g eps w T
    let wBar : H := uniformAvg A w
    A.Nonempty ∧ IsEpsSolution f g wStar eps wBar := by
  have : Nonempty H := ⟨xf⟩
  have hf_bdd : BddBelow (Set.range f) := ⟨f xf, by
    rintro _ ⟨x, rfl⟩
    exact hf_min (Set.mem_univ x)⟩
  have hg_bdd : BddBelow (Set.range g) := ⟨g xg, by
    rintro _ ⟨x, rfl⟩
    exact hg_min (Set.mem_univ x)⟩
  have hf_inf : (⨅ x, f x) = f xf :=
    le_antisymm (ciInf_le hf_bdd xf) (le_ciInf fun x ↦ hf_min (Set.mem_univ x))
  have hg_inf : (⨅ x, g x) = g xg :=
    le_antisymm (ciInf_le hg_bdd xg) (le_ciInf fun x ↦ hg_min (Set.mem_univ x))
  have hmain := sgm_convex_smooth_complexity hf_conv hg_conv hL hf_smooth hg_smooth
    hf_bdd hg_bdd hopt hT w₁
  simpa only [hf_inf, hg_inf] using hmain

end Convergence

/-! ### Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

private lemma convexOn_sqrt_one_add_norm_sq {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] :
    ConvexOn ℝ Set.univ fun w : H ↦ Real.sqrt (1 + ‖w‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hrhs_nn : 0 ≤ a * Real.sqrt (1 + ‖x‖ ^ 2) + b * Real.sqrt (1 + ‖y‖ ^ 2) := by positivity
  rw [Real.sqrt_le_iff]
  refine ⟨hrhs_nn, ?_⟩
  have hcs : 1 + ‖x‖ * ‖y‖ ≤ Real.sqrt (1 + ‖x‖ ^ 2) * Real.sqrt (1 + ‖y‖ ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (‖x‖ - ‖y‖)])
  have hsq_tri : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htri
  have hsq_x : Real.sqrt (1 + ‖x‖ ^ 2) ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hsq_y : Real.sqrt (1 + ‖y‖ ^ 2) ^ 2 = 1 + ‖y‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hprod : 2 * a * b * (1 + ‖x‖ * ‖y‖) ≤
      2 * a * b * (Real.sqrt (1 + ‖x‖ ^ 2) * Real.sqrt (1 + ‖y‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left hcs (by positivity)
  have h1 : (a * Real.sqrt (1 + ‖x‖ ^ 2) + b * Real.sqrt (1 + ‖y‖ ^ 2)) ^ 2 =
      a ^ 2 * (1 + ‖x‖ ^ 2) + b ^ 2 * (1 + ‖y‖ ^ 2) +
        2 * a * b * (Real.sqrt (1 + ‖x‖ ^ 2) * Real.sqrt (1 + ‖y‖ ^ 2)) := by
    calc
      (a * Real.sqrt (1 + ‖x‖ ^ 2) + b * Real.sqrt (1 + ‖y‖ ^ 2)) ^ 2
        = a ^ 2 * Real.sqrt (1 + ‖x‖ ^ 2) ^ 2 + b ^ 2 * Real.sqrt (1 + ‖y‖ ^ 2) ^ 2 +
            2 * a * b * (Real.sqrt (1 + ‖x‖ ^ 2) * Real.sqrt (1 + ‖y‖ ^ 2)) := by ring
      _ = a ^ 2 * (1 + ‖x‖ ^ 2) + b ^ 2 * (1 + ‖y‖ ^ 2) +
            2 * a * b * (Real.sqrt (1 + ‖x‖ ^ 2) * Real.sqrt (1 + ‖y‖ ^ 2)) := by
          rw [hsq_x, hsq_y]
  have h2 : 1 + (a * ‖x‖ + b * ‖y‖) ^ 2 =
      a ^ 2 * (1 + ‖x‖ ^ 2) + b ^ 2 * (1 + ‖y‖ ^ 2) + 2 * a * b * (1 + ‖x‖ * ‖y‖) := by
    calc
      1 + (a * ‖x‖ + b * ‖y‖) ^ 2
        = (a + b) ^ 2 + (a * ‖x‖ + b * ‖y‖) ^ 2 := by rw [hab, one_pow]
      _ = a ^ 2 * (1 + ‖x‖ ^ 2) + b ^ 2 * (1 + ‖y‖ ^ 2) + 2 * a * b * (1 + ‖x‖ * ‖y‖) := by
          ring
  linarith

private lemma convexOn_half_norm_sub_sq {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (v : H) (c : ℝ) :
    ConvexOn ℝ Set.univ fun w : H ↦ (1 / 2 : ℝ) * ‖w - v‖ ^ 2 - c := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hrew : a • x + b • y - v = a • (x - v) + b • (y - v) := by
    rw [smul_sub, smul_sub]
    have hv : a • v + b • v = v := by rw [← add_smul, hab, one_smul]
    calc
      a • x + b • y - v = a • x + b • y - (a • v + b • v) := by rw [hv]
      _ = a • x - a • v + (b • y - b • v) := by abel
  have htri : ‖a • x + b • y - v‖ ≤ a * ‖x - v‖ + b * ‖y - v‖ := by
    rw [hrew]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq : ‖a • x + b • y - v‖ ^ 2 ≤ (a * ‖x - v‖ + b * ‖y - v‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htri
  have hj : (a * ‖x - v‖ + b * ‖y - v‖) ^ 2 ≤ a * ‖x - v‖ ^ 2 + b * ‖y - v‖ ^ 2 := by
    have hdiff : a * ‖x - v‖ ^ 2 + b * ‖y - v‖ ^ 2 - (a * ‖x - v‖ + b * ‖y - v‖) ^ 2 =
        a * b * (‖x - v‖ - ‖y - v‖) ^ 2 := by
      have ha1 : a * (1 - a) = a * b := by nlinarith
      have hb1 : b * (1 - b) = a * b := by nlinarith
      nlinarith
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x - v‖ - ‖y - v‖))]
  have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  linarith

private lemma hasFDerivAt_sqrt_one_add_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (w : H) :
    HasFDerivAt (fun x : H ↦ Real.sqrt (1 + ‖x‖ ^ 2))
      (innerSL ℝ ((Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ • w)) w := by
  have hpos : (0 : ℝ) < 1 + ‖w‖ ^ 2 := by positivity
  have hinner : HasFDerivAt (fun x : H ↦ 1 + ‖x‖ ^ 2) (2 • innerSL ℝ w) w :=
    ((hasStrictFDerivAt_norm_sq w).hasFDerivAt).const_add (1 : ℝ)
  have hsqrt := Real.hasDerivAt_sqrt hpos.ne'
  have hcomp := hsqrt.comp_hasFDerivAt w hinner
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, nsmul_eq_mul,
    Nat.cast_ofNat, smul_eq_mul]
  have hne : Real.sqrt (1 + ‖w‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hne]

private lemma lipschitzWith_sqrt_one_add_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    LipschitzWith (Real.toNNReal 1) fun w : H ↦ Real.sqrt (1 + ‖w‖ ^ 2) := by
  have hdiff : Differentiable ℝ fun w : H ↦ Real.sqrt (1 + ‖w‖ ^ 2) := fun w ↦
    (hasFDerivAt_sqrt_one_add_norm_sq w).differentiableAt
  rw [lipschitzWith_iff_norm_gradient_le hdiff zero_le_one]
  intro w
  have hgrad : ∇ (fun x : H ↦ Real.sqrt (1 + ‖x‖ ^ 2)) w =
      (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ • w :=
    (hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hasFDerivAt_sqrt_one_add_norm_sq w)).gradient
  rw [hgrad, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  have hpos : 0 < Real.sqrt (1 + ‖w‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hle : ‖w‖ ≤ Real.sqrt (1 + ‖w‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  rw [inv_mul_le_iff₀ hpos, mul_one]
  exact hle

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` jointly instantiating both
`Papers.arxiv_2505_09146.sgm_convex_lipschitz_complexity` (on `f₁ w = √(1 + ‖w‖²)` and
`g₁ w = 1 - ⟪e₀, w⟫_ℝ`) and `Papers.arxiv_2505_09146.sgm_convex_smooth_complexity_of_isMinOn` (on
`f₂ w = (1/2) * ‖w‖²` and `g₂ w = (1/2) * ‖w - 2 • e₀‖² - 1/2`), with active constraints,
strictly positive initial distance, strictly positive optimality gap `Δmax`, and initially
violated tolerances. -/
theorem sgm_fin2_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then (1 : ℝ) else 0
    let f₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ Real.sqrt (1 + ‖w‖ ^ 2)
    let g₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ 1 - ⟪e₀, w⟫_ℝ
    let f₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2
    let g₂ : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun w ↦ (1 / 2 : ℝ) * ‖w - (2 : ℝ) • e₀‖ ^ 2 - 1 / 2
    let wStar : EuclideanSpace ℝ (Fin 2) := e₀
    let w₁ : EuclideanSpace ℝ (Fin 2) := 0
    let eps₁ : ℝ := ‖w₁ - wStar‖ * 1 / Real.sqrt (4 : ℕ)
    let eta₁ : ℝ := ‖w₁ - wStar‖ / (1 * Real.sqrt (4 : ℕ))
    let wSeq₁ : ℕ → EuclideanSpace ℝ (Fin 2) := sgmIter f₁ g₁ eps₁ (fun _ ↦ eta₁) w₁
    let A₁ : Finset ℕ := sgmActiveSet g₁ eps₁ wSeq₁ 4
    let Δmax : ℝ := max (f₂ wStar - f₂ 0) (g₂ wStar - g₂ ((2 : ℝ) • e₀))
    let eps₂ : ℝ :=
      2 * 1 * ‖w₁ - wStar‖ ^ 2 / (16 : ℕ) +
        Real.sqrt (8 * 1 * ‖w₁ - wStar‖ ^ 2 * Δmax / (16 : ℕ))
    let eta₂ : ℝ :=
      if Δmax = 0 then 1 / (2 * (1 : ℝ))
      else min (1 / (2 * (1 : ℝ)))
        (Real.sqrt (‖w₁ - wStar‖ ^ 2 / (2 * 1 * Δmax * (16 : ℕ))))
    let wSeq₂ : ℕ → EuclideanSpace ℝ (Fin 2) := sgmIter f₂ g₂ eps₂ (fun _ ↦ eta₂) w₁
    let A₂ : Finset ℕ := sgmActiveSet g₂ eps₂ wSeq₂ 16
    (0 < ‖w₁ - wStar‖ ∧ g₁ wStar = 0 ∧ eps₁ < g₁ w₁ ∧
      A₁.Nonempty ∧ IsEpsSolution f₁ g₁ wStar eps₁ (uniformAvg A₁ wSeq₁)) ∧
    (0 < Δmax ∧ g₂ wStar = 0 ∧ eps₂ < g₂ w₁ ∧
      A₂.Nonempty ∧ IsEpsSolution f₂ g₂ wStar eps₂ (uniformAvg A₂ wSeq₂)) := by
  intro e₀ f₁ g₁ f₂ g₂ wStar w₁ eps₁ eta₁ wSeq₁ A₁ Δmax eps₂ eta₂ wSeq₂ A₂
  have he₀_sq : ‖e₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [e₀]
  have he₀_norm : ‖e₀‖ = 1 := by nlinarith [norm_nonneg e₀]
  have hD : ‖w₁ - wStar‖ = 1 := by
    simp only [w₁, wStar, zero_sub, norm_neg, he₀_norm]
  -- Problem 1: convex 1-Lipschitz witness for `sgm_convex_lipschitz_complexity`.
  have hg₁_conv : ConvexOn ℝ Set.univ g₁ := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [g₁, inner_add_right, inner_smul_right, smul_eq_mul]
    nlinarith
  have hf₁_diff : Differentiable ℝ f₁ := fun w ↦
    (hasFDerivAt_sqrt_one_add_norm_sq w).differentiableAt
  have hg₁_fderiv : ∀ w : EuclideanSpace ℝ (Fin 2), HasFDerivAt g₁ (innerSL ℝ (-e₀)) w := by
    intro w
    have hconst : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) 0 w :=
      hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) w
    have hlin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪e₀, x⟫_ℝ) (innerSL ℝ e₀) w :=
      (innerSL ℝ e₀).hasFDerivAt
    convert hconst.sub hlin using 1
    ext v
    simp
  have hg₁_diff : Differentiable ℝ g₁ := fun w ↦ (hg₁_fderiv w).differentiableAt
  have hg₁_lip : LipschitzWith (Real.toNNReal 1) g₁ := by
    rw [lipschitzWith_iff_norm_gradient_le hg₁_diff zero_le_one]
    intro w
    have hgrad : ∇ g₁ w = -e₀ :=
      (hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hg₁_fderiv w)).gradient
    rw [hgrad, norm_neg, he₀_norm]
  have hg₁_star : g₁ wStar = 0 := by
    dsimp only [g₁, wStar]
    rw [real_inner_self_eq_norm_sq, he₀_sq, sub_self]
  have hopt₁ : IsConstrainedOpt f₁ g₁ wStar := by
    refine isConstrainedOpt_iff.mpr ⟨hg₁_star.le, fun w hw ↦ ?_⟩
    have hge : 1 ≤ ⟪e₀, w⟫_ℝ := by
      dsimp only [g₁] at hw
      linarith
    have hnorm : 1 ≤ ‖w‖ := by
      have hcs := real_inner_le_norm e₀ w
      rw [he₀_norm, one_mul] at hcs
      exact hge.trans hcs
    have hsq : 1 ≤ ‖w‖ ^ 2 := by
      nlinarith [(sq_le_sq₀ zero_le_one (norm_nonneg w)).mpr hnorm]
    dsimp only [f₁, wStar]
    rw [he₀_sq]
    exact Real.sqrt_le_sqrt (by linarith)
  have hthm1 : A₁.Nonempty ∧ IsEpsSolution f₁ g₁ wStar eps₁ (uniformAvg A₁ wSeq₁) :=
    sgm_convex_lipschitz_complexity convexOn_sqrt_one_add_norm_sq hg₁_conv hf₁_diff hg₁_diff
      zero_lt_one lipschitzWith_sqrt_one_add_norm_sq hg₁_lip hopt₁ (by norm_num : 0 < 4) w₁
  have heps₁_lt : eps₁ < g₁ w₁ := by
    have hsqrt4 : Real.sqrt (4 : ℕ) = 2 := by
      rw [Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hg₁_0 : g₁ w₁ = 1 := by simp [g₁, w₁]
    rw [hg₁_0]
    dsimp only [eps₁]
    rw [hD, hsqrt4]
    norm_num
  -- Problem 2: convex 1-smooth witness for `sgm_convex_smooth_complexity_of_isMinOn`.
  have hf₂_conv : ConvexOn ℝ Set.univ f₂ := by
    simpa only [sub_zero] using convexOn_half_norm_sub_sq (0 : EuclideanSpace ℝ (Fin 2)) 0
  have hf₂_fderiv : ∀ w : EuclideanSpace ℝ (Fin 2), HasFDerivAt f₂ (innerSL ℝ w) w :=
    hasFDerivAt_half_norm_sq
  have hf₂_grad : ∀ w : EuclideanSpace ℝ (Fin 2), ∇ f₂ w = w := fun w ↦
    (hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hf₂_fderiv w)).gradient
  have hf₂_smooth : TauCeti.HasLipschitzGrad 1 f₂ (∇ f₂) := by
    refine ⟨zero_le_one, fun w ↦ ?_, fun x y ↦ ?_⟩
    · rw [hf₂_grad w]
      exact hf₂_fderiv w
    · rw [hf₂_grad x, hf₂_grad y, one_mul]
  have hg₂_fderiv : ∀ w : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt g₂ (innerSL ℝ (w - (2 : ℝ) • e₀)) w := by
    intro w
    have hshift : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x - (2 : ℝ) • e₀)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) w :=
      (hasFDerivAt_id w).sub_const ((2 : ℝ) • e₀)
    have hcomp := (hf₂_fderiv (w - (2 : ℝ) • e₀)).comp w hshift
    have hsub : HasFDerivAt g₂ ((innerSL ℝ (w - (2 : ℝ) • e₀)).comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) w := hcomp.sub_const (1 / 2 : ℝ)
    simpa only [ContinuousLinearMap.comp_id] using hsub
  have hg₂_grad : ∀ w : EuclideanSpace ℝ (Fin 2), ∇ g₂ w = w - (2 : ℝ) • e₀ := fun w ↦
    (hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hg₂_fderiv w)).gradient
  have hg₂_smooth : TauCeti.HasLipschitzGrad 1 g₂ (∇ g₂) := by
    refine ⟨zero_le_one, fun w ↦ ?_, fun x y ↦ ?_⟩
    · rw [hg₂_grad w]
      exact hg₂_fderiv w
    · rw [hg₂_grad x, hg₂_grad y, sub_sub_sub_cancel_right, one_mul]
  have hf₂_min : IsMinOn f₂ Set.univ 0 := fun w _ ↦ by
    change f₂ 0 ≤ f₂ w
    dsimp only [f₂]
    rw [norm_zero, zero_pow two_ne_zero, mul_zero]
    positivity
  have hg₂_min : IsMinOn g₂ Set.univ ((2 : ℝ) • e₀) := fun w _ ↦ by
    change g₂ ((2 : ℝ) • e₀) ≤ g₂ w
    dsimp only [g₂]
    rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
    nlinarith [sq_nonneg ‖w - (2 : ℝ) • e₀‖]
  have hg₂_star : g₂ wStar = 0 := by
    dsimp only [g₂, wStar]
    have hsub : e₀ - (2 : ℝ) • e₀ = -e₀ := by
      rw [two_smul]
      abel
    rw [hsub, norm_neg, he₀_sq]
    norm_num
  have hopt₂ : IsConstrainedOpt f₂ g₂ wStar := by
    refine isConstrainedOpt_iff.mpr ⟨hg₂_star.le, fun w hw ↦ ?_⟩
    dsimp only [g₂] at hw
    have hsq_le : ‖w - (2 : ℝ) • e₀‖ ^ 2 ≤ 1 := by linarith
    have hnorm_le : ‖w - (2 : ℝ) • e₀‖ ≤ 1 := by
      nlinarith [norm_nonneg (w - (2 : ℝ) • e₀)]
    have h2e₀ : ‖(2 : ℝ) • e₀‖ = 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm]
      norm_num
    have htri : ‖(2 : ℝ) • e₀‖ ≤ ‖w‖ + ‖(2 : ℝ) • e₀ - w‖ := by
      simpa only [add_sub_cancel] using norm_add_le w ((2 : ℝ) • e₀ - w)
    rw [norm_sub_rev] at htri
    have hnorm_ge : 1 ≤ ‖w‖ := by linarith
    dsimp only [f₂, wStar]
    rw [he₀_sq]
    nlinarith [(sq_le_sq₀ zero_le_one (norm_nonneg w)).mpr hnorm_ge]
  have hthm2 : A₂.Nonempty ∧ IsEpsSolution f₂ g₂ wStar eps₂ (uniformAvg A₂ wSeq₂) :=
    sgm_convex_smooth_complexity_of_isMinOn hf₂_conv
      (convexOn_half_norm_sub_sq ((2 : ℝ) • e₀) (1 / 2)) zero_lt_one
      hf₂_smooth hg₂_smooth hf₂_min hg₂_min hopt₂ (by norm_num : 0 < 16) w₁
  have hΔ_eq : Δmax = 1 / 2 := by
    dsimp only [Δmax, f₂, g₂, wStar]
    have hsub : e₀ - (2 : ℝ) • e₀ = -e₀ := by
      rw [two_smul]
      abel
    rw [hsub, norm_neg, sub_self, norm_zero, he₀_sq]
    norm_num
  have heps₂_lt : eps₂ < g₂ w₁ := by
    have hg₂_0 : g₂ w₁ = 3 / 2 := by
      dsimp only [g₂, w₁]
      rw [zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow, he₀_sq]
      norm_num
    rw [hg₂_0]
    dsimp only [eps₂]
    rw [hD, hΔ_eq, Nat.cast_ofNat]
    have hsqrt_quarter : Real.sqrt (8 * 1 * 1 ^ 2 * (1 / 2) / 16) = 1 / 2 := by
      rw [show (8 * 1 * 1 ^ 2 * (1 / 2) / 16 : ℝ) = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsqrt_quarter]
    norm_num
  exact ⟨⟨by linarith, hg₁_star, heps₁_lt, hthm1.1, hthm1.2⟩,
    ⟨by linarith, hg₂_star, heps₂_lt, hthm2.1, hthm2.2⟩⟩

end Witness

end Papers.arxiv_2505_09146

end
