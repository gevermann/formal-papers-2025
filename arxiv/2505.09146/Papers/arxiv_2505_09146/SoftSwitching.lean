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

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Soft Switching Gradient Method (SSGM) via Trimmed Hinge

Definitions and non-asymptotic iteration-complexity guarantees for the Soft Switching Gradient
Method (SSGM) using the trimmed-hinge blending function on real Hilbert spaces, together with a
reusable weighted soft-switching reduction lemma and a concrete non-vacuity witness on
`EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Papers.arxiv_2505_09146.ssgmStep`, `Papers.arxiv_2505_09146.ssgmStep_def`,
  `Papers.arxiv_2505_09146.ssgmStep_apply`: single forward-Euler SSGM update
  `w - eta • switchingField (trimmedHinge β) eps f g w`.
* `Papers.arxiv_2505_09146.ssgmIter`, `Papers.arxiv_2505_09146.ssgmIter_def`,
  `Papers.arxiv_2505_09146.ssgmIter_one`, `Papers.arxiv_2505_09146.ssgmIter_succ`: `1`-based
  SSGM iterate sequence.
* `Papers.arxiv_2505_09146.ssgmActiveSet`, `Papers.arxiv_2505_09146.ssgmActiveSet_def`,
  `Papers.arxiv_2505_09146.mem_ssgmActiveSet_iff`: strict constraint-feasibility index set
  `{t ∈ Icc 1 T | g (w t) < eps}`.
* `Papers.arxiv_2505_09146.ssgmWeights`, `Papers.arxiv_2505_09146.ssgmWeights_def`,
  `Papers.arxiv_2505_09146.ssgmWeights_nonneg`,
  `Papers.arxiv_2505_09146.sum_ssgmWeights_eq_one`: normalized trimmed-hinge averaging weights
  over a finite index set `A`.
* `Papers.arxiv_2505_09146.ssgmAvg`, `Papers.arxiv_2505_09146.ssgmAvg_def`: weighted iterate
  average over `A`.
* `Papers.arxiv_2505_09146.weighted_isEpsSolution_of_sum_le`: reusable weighted soft-switching
  reduction yielding nonemptiness of `ssgmActiveSet`, positivity of the weight denominator, and
  `IsEpsSolution` for `ssgmAvg` from a cumulative blended suboptimality bound.
* `Papers.arxiv_2505_09146.ssgm_convex_lipschitz_complexity`: `O(eps⁻²)` complexity guarantee
  for SSGM on convex differentiable `G`-Lipschitz problems.
* `Papers.arxiv_2505_09146.ssgm_convex_smooth_complexity`,
  `Papers.arxiv_2505_09146.ssgm_convex_smooth_complexity_of_isMinOn`: smoothness-adaptive
  complexity guarantees for SSGM on convex `L`-smooth problems bounded below or attaining global
  minima.
* `Papers.arxiv_2505_09146.ssgm_fin2_witness`: non-degenerate `EuclideanSpace ℝ (Fin 2)` witness
  jointly instantiating both complexity theorems with an active constraint and strictly positive
  `Δmax`.

## Source correspondence

From `main.tex`, Section `\label{sec:soft}`:

* `\label{eq:soft-SGM}`: `Papers.arxiv_2505_09146.ssgmStep`,
  `Papers.arxiv_2505_09146.ssgmIter`, `Papers.arxiv_2505_09146.ssgmActiveSet`,
  `Papers.arxiv_2505_09146.ssgmWeights`, `Papers.arxiv_2505_09146.ssgmAvg`.
* `\label{thm:sgm3}`: `Papers.arxiv_2505_09146.weighted_isEpsSolution_of_sum_le`,
  `Papers.arxiv_2505_09146.ssgm_convex_lipschitz_complexity`.
* `\label{thm:sgm4}`: `Papers.arxiv_2505_09146.ssgm_convex_smooth_complexity`,
  `Papers.arxiv_2505_09146.ssgm_convex_smooth_complexity_of_isMinOn`.

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib.Optimization.FirstOrder
open scoped Gradient InnerProductSpace

namespace Papers.arxiv_2505_09146

/-! ### Soft Switching Gradient Method definitions -/

section SSGMDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Single forward-Euler step of the Soft Switching Gradient Method with trimmed-hinge blending
parameter `β`, constraint threshold `eps`, and step size `eta`. -/
noncomputable def ssgmStep (β eps eta : ℝ) (f g : H → ℝ) (w : H) : H :=
  w - eta • switchingField (trimmedHinge β) eps f g w

/-- Function-level definitional equation for `Papers.arxiv_2505_09146.ssgmStep`. -/
theorem ssgmStep_def (β eps eta : ℝ) (f g : H → ℝ) :
    ssgmStep β eps eta f g = fun w ↦ w - eta • switchingField (trimmedHinge β) eps f g w :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2505_09146.ssgmStep`. -/
@[simp, grind =]
theorem ssgmStep_apply (β eps eta : ℝ) (f g : H → ℝ) (w : H) :
    ssgmStep β eps eta f g w = w - eta • switchingField (trimmedHinge β) eps f g w :=
  rfl

/-- `1`-based iterate sequence of the Soft Switching Gradient Method initialized at `w₁`. -/
noncomputable def ssgmIter (β eps eta : ℝ) (f g : H → ℝ) (w₁ : H) : ℕ → H :=
  iterFromOne (fun _ w ↦ ssgmStep β eps eta f g w) w₁

/-- Definitional equation for `Papers.arxiv_2505_09146.ssgmIter`. -/
theorem ssgmIter_def (β eps eta : ℝ) (f g : H → ℝ) (w₁ : H) :
    ssgmIter β eps eta f g w₁ = iterFromOne (fun _ w ↦ ssgmStep β eps eta f g w) w₁ :=
  rfl

/-- Initial iterate `Papers.arxiv_2505_09146.ssgmIter β eps eta f g w₁ 1 = w₁`. -/
@[simp, grind =]
theorem ssgmIter_one (β eps eta : ℝ) (f g : H → ℝ) (w₁ : H) :
    ssgmIter β eps eta f g w₁ 1 = w₁ := by
  rw [ssgmIter_def, iterFromOne_one]

/-- One-step recurrence of `Papers.arxiv_2505_09146.ssgmIter` for every index `t ≥ 1`. -/
theorem ssgmIter_succ (β eps eta : ℝ) (f g : H → ℝ) (w₁ : H) {t : ℕ} (ht : 1 ≤ t) :
    ssgmIter β eps eta f g w₁ (t + 1) =
      ssgmStep β eps eta f g (ssgmIter β eps eta f g w₁ t) := by
  rw [ssgmIter_def, iterFromOne_succ _ _ ht]

end SSGMDefs

section SSGMAveraging

/-- Active iterate index set `{t ∈ Finset.Icc 1 T | g (w t) < eps}` with strict constraint
inequality. -/
noncomputable def ssgmActiveSet {H : Type*} (g : H → ℝ) (eps : ℝ) (w : ℕ → H) (T : ℕ) :
    Finset ℕ := by
  classical
  exact (Finset.Icc 1 T).filter fun t ↦ g (w t) < eps

/-- Definitional equation for `Papers.arxiv_2505_09146.ssgmActiveSet`. -/
theorem ssgmActiveSet_def {H : Type*} (g : H → ℝ) (eps : ℝ) (w : ℕ → H) (T : ℕ) :
    ssgmActiveSet g eps w T =
      (by classical exact (Finset.Icc 1 T).filter fun t ↦ g (w t) < eps) :=
  rfl

/-- Membership characterization for `Papers.arxiv_2505_09146.ssgmActiveSet`. -/
@[simp, grind =]
theorem mem_ssgmActiveSet_iff {H : Type*} {g : H → ℝ} {eps : ℝ} {w : ℕ → H} {T t : ℕ} :
    t ∈ ssgmActiveSet g eps w T ↔ 1 ≤ t ∧ t ≤ T ∧ g (w t) < eps := by
  rw [ssgmActiveSet_def]
  simp [and_assoc]

/-- Normalized trimmed-hinge averaging weight for index `t` over a finite index set `A`. -/
noncomputable def ssgmWeights {H : Type*} (β eps : ℝ) (g : H → ℝ) (w : ℕ → H) (A : Finset ℕ)
    (t : ℕ) : ℝ :=
  (1 - trimmedHinge β (g (w t) - eps)) / ∑ s ∈ A, (1 - trimmedHinge β (g (w s) - eps))

/-- Definitional equation for `Papers.arxiv_2505_09146.ssgmWeights`. -/
theorem ssgmWeights_def {H : Type*} (β eps : ℝ) (g : H → ℝ) (w : ℕ → H) (A : Finset ℕ) (t : ℕ) :
    ssgmWeights β eps g w A t =
      (1 - trimmedHinge β (g (w t) - eps)) / ∑ s ∈ A, (1 - trimmedHinge β (g (w s) - eps)) :=
  rfl

/-- Nonnegativity of `Papers.arxiv_2505_09146.ssgmWeights` for all parameters and indices. -/
theorem ssgmWeights_nonneg {H : Type*} (β eps : ℝ) (g : H → ℝ) (w : ℕ → H) (A : Finset ℕ)
    (t : ℕ) : 0 ≤ ssgmWeights β eps g w A t := by
  rw [ssgmWeights_def]
  exact div_nonneg (one_sub_trimmedHinge_nonneg β _)
    (Finset.sum_nonneg fun s _ ↦ one_sub_trimmedHinge_nonneg β _)

/-- The trimmed-hinge averaging weights sum to `1` over any nonempty index set `A` on which
`g (w t) < eps` whenever `0 < β`. -/
theorem sum_ssgmWeights_eq_one {H : Type*} {β eps : ℝ} {g : H → ℝ} {w : ℕ → H} {A : Finset ℕ}
    (hA : A.Nonempty) (hβ : 0 < β) (hg : ∀ t ∈ A, g (w t) < eps) :
    ∑ t ∈ A, ssgmWeights β eps g w A t = 1 := by
  have hden : 0 < ∑ s ∈ A, (1 - trimmedHinge β (g (w s) - eps)) :=
    Finset.sum_pos (fun s hs ↦ one_sub_trimmedHinge_pos_of_neg hβ (sub_neg.mpr (hg s hs))) hA
  simp_rw [ssgmWeights_def]
  rw [← Finset.sum_div, div_self hden.ne']

/-- Trimmed-hinge weighted average `∑ t ∈ A, ssgmWeights β eps g w A t • w t` of the iterate
sequence `w` over `A`. -/
noncomputable def ssgmAvg {H : Type*} [AddCommGroup H] [Module ℝ H] (β eps : ℝ) (g : H → ℝ)
    (w : ℕ → H) (A : Finset ℕ) : H :=
  ∑ t ∈ A, ssgmWeights β eps g w A t • w t

/-- Definitional equation for `Papers.arxiv_2505_09146.ssgmAvg`. -/
theorem ssgmAvg_def {H : Type*} [AddCommGroup H] [Module ℝ H] (β eps : ℝ) (g : H → ℝ) (w : ℕ → H)
    (A : Finset ℕ) :
    ssgmAvg β eps g w A = ∑ t ∈ A, ssgmWeights β eps g w A t • w t :=
  rfl

end SSGMAveraging

/-! ### Reusable weighted soft-switching reduction -/

section WeightedReduction

/-- Telescoping sum of first differences over `Finset.Icc 1 T`. -/
private lemma sum_Icc_sub_succ (a : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, (a t - a (t + 1)) = a 1 - a (T + 1) := by
  induction T with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih]
    ring

/-- Weighted soft-switching reduction: for convex functions `f, g : H → ℝ`, a feasible point
`g wStar ≤ 0`, `0 < T`, `0 < eps`, and `β = 2 / eps`, any iterate sequence `w : ℕ → H` satisfying
the cumulative blended suboptimality bound
`∑ t ∈ Finset.Icc 1 T, (σ t * (g (w t) - g wStar) + (1 - σ t) * (f (w t) - f wStar)) ≤`
`(eps / 2) * T` with `σ t = trimmedHinge β (g (w t) - eps)` yields a nonempty active set
`A = ssgmActiveSet g eps w T`, strictly positive weight denominator `∑ t ∈ A, (1 - σ t)`, and an
`eps`-solution `ssgmAvg β eps g w A`. -/
theorem weighted_isEpsSolution_of_sum_le {H : Type*} [AddCommGroup H] [Module ℝ H]
    {f g : H → ℝ} {wStar : H} {w : ℕ → H} {T : ℕ} {β eps : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g)
    (hgstar : g wStar ≤ 0) (hT : 0 < T) (heps : 0 < eps) (hβ : β = 2 / eps)
    (hsum : ∑ t ∈ Finset.Icc 1 T,
      (trimmedHinge β (g (w t) - eps) * (g (w t) - g wStar) +
        (1 - trimmedHinge β (g (w t) - eps)) * (f (w t) - f wStar)) ≤ (eps / 2) * T) :
    let A := ssgmActiveSet g eps w T
    A.Nonempty ∧
      0 < ∑ t ∈ A, (1 - trimmedHinge β (g (w t) - eps)) ∧
      IsEpsSolution f g wStar eps (ssgmAvg β eps g w A) := by
  classical
  intro A
  let σ : ℕ → ℝ := fun t ↦ trimmedHinge β (g (w t) - eps)
  let B : Finset ℕ := (Finset.Icc 1 T).filter fun t ↦ ¬ g (w t) < eps
  have hβ_pos : 0 < β := by
    rw [hβ]
    positivity
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hA_eq : A = (Finset.Icc 1 T).filter fun t ↦ g (w t) < eps := by
    ext t
    simp [A, mem_ssgmActiveSet_iff, and_assoc]
  have hsplit :
      (∑ t ∈ A, (σ t * (g (w t) - g wStar) + (1 - σ t) * (f (w t) - f wStar))) +
        ∑ t ∈ B, (σ t * (g (w t) - g wStar) + (1 - σ t) * (f (w t) - f wStar)) =
      ∑ t ∈ Finset.Icc 1 T, (σ t * (g (w t) - g wStar) + (1 - σ t) * (f (w t) - f wStar)) := by
    rw [hA_eq]
    exact Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 T) (fun t ↦ g (w t) < eps) _
  have hcard : (A.card : ℝ) + (B.card : ℝ) = (T : ℝ) := by
    have hsum1 := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 T)
      (fun t ↦ g (w t) < eps) (fun _ ↦ (1 : ℝ))
    rw [← hA_eq] at hsum1
    simpa [B] using hsum1
  have hB_ge : (B.card : ℝ) * eps ≤
      ∑ t ∈ B, (σ t * (g (w t) - g wStar) + (1 - σ t) * (f (w t) - f wStar)) := by
    calc
      (B.card : ℝ) * eps = ∑ _t ∈ B, eps := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ B, (σ t * (g (w t) - g wStar) + (1 - σ t) * (f (w t) - f wStar)) := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have ht_ge : eps ≤ g (w t) := not_lt.mp (Finset.mem_filter.mp ht).2
        have hσ1 : σ t = 1 := trimmedHinge_of_nonneg hβ_pos.le (sub_nonneg.mpr ht_ge)
        rw [hσ1]
        linarith
  have hA_nonempty : A.Nonempty := by
    by_contra hA_empty
    have hA0 : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA_empty
    have hBcard : (B.card : ℝ) = (T : ℝ) := by
      rw [hA0, Finset.card_empty, Nat.cast_zero, zero_add] at hcard
      exact hcard
    rw [hA0, Finset.sum_empty, zero_add] at hsplit
    rw [hBcard] at hB_ge
    nlinarith
  have hA_lt : ∀ t ∈ A, g (w t) < eps := fun t ht ↦ (mem_ssgmActiveSet_iff.mp ht).2.2
  have hS_pos : 0 < ∑ t ∈ A, (1 - σ t) :=
    Finset.sum_pos (fun t ht ↦ one_sub_trimmedHinge_pos_of_neg hβ_pos (sub_neg.mpr (hA_lt t ht)))
      hA_nonempty
  have hα_nonneg : ∀ t ∈ A, 0 ≤ ssgmWeights β eps g w A t := fun t _ ↦
    ssgmWeights_nonneg β eps g w A t
  have hα_sum : ∑ t ∈ A, ssgmWeights β eps g w A t = 1 :=
    sum_ssgmWeights_eq_one hA_nonempty hβ_pos hA_lt
  have hcon : g (ssgmAvg β eps g w A) ≤ eps := by
    rw [ssgmAvg_def]
    calc
      g (∑ t ∈ A, ssgmWeights β eps g w A t • w t)
        ≤ ∑ t ∈ A, ssgmWeights β eps g w A t * g (w t) :=
          hg_conv.map_sum_le hα_nonneg hα_sum fun t _ ↦ Set.mem_univ (w t)
      _ ≤ ∑ t ∈ A, ssgmWeights β eps g w A t * eps :=
          Finset.sum_le_sum fun t ht ↦
            mul_le_mul_of_nonneg_left (hA_lt t ht).le (hα_nonneg t ht)
      _ = (∑ t ∈ A, ssgmWeights β eps g w A t) * eps := by rw [← Finset.sum_mul]
      _ = eps := by rw [hα_sum, one_mul]
  have hobj : f (ssgmAvg β eps g w A) - f wStar ≤ eps := by
    let S : ℝ := ∑ t ∈ A, (1 - σ t)
    let sσ : ℝ := ∑ t ∈ A, σ t
    have hS_add : S + sσ = (A.card : ℝ) := by
      dsimp only [S, sσ]
      rw [← Finset.sum_add_distrib]
      simp
    have hinv : eps - 1 / β = eps / 2 := by
      rw [hβ]
      field_simp
      ring
    have hA_g : (eps / 2) * sσ ≤ ∑ t ∈ A, σ t * (g (w t) - g wStar) := by
      dsimp only [sσ]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      rw [← hinv]
      exact trimmedHinge_mul_sub_ge hβ_pos hgstar
    have hA_split :
        ∑ t ∈ A, (σ t * (g (w t) - g wStar) + (1 - σ t) * (f (w t) - f wStar)) =
          (∑ t ∈ A, σ t * (g (w t) - g wStar)) + ∑ t ∈ A, (1 - σ t) * (f (w t) - f wStar) :=
      Finset.sum_add_distrib
    have hB_nonneg : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg B.card
    have hA_f : ∑ t ∈ A, (1 - σ t) * (f (w t) - f wStar) ≤ eps * S := by
      nlinarith
    have hconv_f : f (ssgmAvg β eps g w A) ≤ ∑ t ∈ A, ssgmWeights β eps g w A t * f (w t) := by
      rw [ssgmAvg_def]
      exact hf_conv.map_sum_le hα_nonneg hα_sum fun t _ ↦ Set.mem_univ (w t)
    have hgap :
        ∑ t ∈ A, ssgmWeights β eps g w A t * f (w t) - f wStar =
          (∑ t ∈ A, (1 - σ t) * (f (w t) - f wStar)) / S := by
      have hfstar : f wStar = ∑ t ∈ A, ssgmWeights β eps g w A t * f wStar := by
        rw [← Finset.sum_mul, hα_sum, one_mul]
      calc
        ∑ t ∈ A, ssgmWeights β eps g w A t * f (w t) - f wStar
          = ∑ t ∈ A, ssgmWeights β eps g w A t * f (w t) -
              ∑ t ∈ A, ssgmWeights β eps g w A t * f wStar := by rw [← hfstar]
        _ = ∑ t ∈ A, (ssgmWeights β eps g w A t * f (w t) -
              ssgmWeights β eps g w A t * f wStar) := by rw [← Finset.sum_sub_distrib]
        _ = (∑ t ∈ A, (1 - σ t) * (f (w t) - f wStar)) / S := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [ssgmWeights_def]
          dsimp only [S, σ]
          ring
    have hdiv : (∑ t ∈ A, (1 - σ t) * (f (w t) - f wStar)) / S ≤ eps := by
      calc
        (∑ t ∈ A, (1 - σ t) * (f (w t) - f wStar)) / S
          ≤ (eps * S) / S := div_le_div_of_nonneg_right hA_f hS_pos.le
        _ = eps := mul_div_cancel_right₀ eps hS_pos.ne'
    linarith
  exact ⟨hA_nonempty, hS_pos, isEpsSolution_iff.mpr ⟨hobj, hcon⟩⟩

end WeightedReduction

/-! ### Iteration complexity of SSGM -/

section SSGMComplexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Iteration complexity of the Soft Switching Gradient Method for convex, differentiable,
`G`-Lipschitz objective and constraint functions on a real Hilbert space: with
`D = ‖w₁ - wStar‖`, `eps = 2 * D * G / Real.sqrt T`, `eta = D / (G * Real.sqrt T)`, and
`β = 2 / eps`, the active set `A` is nonempty, the weighted-average denominator is strictly
positive, and the weighted iterate average `wBar` is an `eps`-solution. -/
theorem ssgm_convex_lipschitz_complexity {f g : H → ℝ} {wStar w₁ : H} {G : ℝ} {T : ℕ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g)
    (hf_diff : Differentiable ℝ f) (hg_diff : Differentiable ℝ g)
    (hG : 0 < G) (hf_lip : LipschitzWith (Real.toNNReal G) f)
    (hg_lip : LipschitzWith (Real.toNNReal G) g)
    (hopt : IsConstrainedOpt f g wStar) (hT : 0 < T) (hw : w₁ ≠ wStar) :
    let D := ‖w₁ - wStar‖
    let eps := 2 * D * G / Real.sqrt T
    let eta := D / (G * Real.sqrt T)
    let β := 2 / eps
    let w := ssgmIter β eps eta f g w₁
    let A := ssgmActiveSet g eps w T
    let wBar := ssgmAvg β eps g w A
    A.Nonempty ∧
      0 < ∑ t ∈ A, (1 - trimmedHinge β (g (w t) - eps)) ∧
      IsEpsSolution f g wStar eps wBar := by
  intro D eps eta β w A wBar
  have hD : 0 < D := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqrtT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have heps : 0 < eps := by
    dsimp only [eps]
    positivity
  have heta : 0 < eta := by
    dsimp only [eta]
    positivity
  have hf_grad : ∀ x : H, ‖∇ f x‖ ≤ G :=
    (lipschitzWith_iff_norm_gradient_le hf_diff hG.le).mp hf_lip
  have hg_grad : ∀ x : H, ‖∇ g x‖ ≤ G :=
    (lipschitzWith_iff_norm_gradient_le hg_diff hG.le).mp hg_lip
  have hterm : ∀ t ∈ Finset.Icc 1 T,
      trimmedHinge β (g (w t) - eps) * (g (w t) - g wStar) +
          (1 - trimmedHinge β (g (w t) - eps)) * (f (w t) - f wStar) ≤
        (‖w t - wStar‖ ^ 2 - ‖w (t + 1) - wStar‖ ^ 2) / (2 * eta) + eta * G ^ 2 / 2 := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hstep : w (t + 1) = w t - eta • switchingField (trimmedHinge β) eps f g (w t) := by
      dsimp only [w]
      rw [ssgmIter_succ β eps eta f g w₁ ht1, ssgmStep_apply]
    have hvar := inner_switchingField_sub_ge hf_conv hg_conv hf_diff hg_diff
      (trimmedHinge_nonneg β (g (w t) - eps)) (trimmedHinge_le_one β (g (w t) - eps)) wStar
    have htele := inner_step_eq_norm_sq_sub_div (wStar := wStar) heta.ne' hstep
    have hnorm : ‖switchingField (trimmedHinge β) eps f g (w t)‖ ≤ G :=
      norm_switchingField_le (trimmedHinge_nonneg β _) (trimmedHinge_le_one β _)
        (hf_grad (w t)) (hg_grad (w t))
    have hsq : ‖switchingField (trimmedHinge β) eps f g (w t)‖ ^ 2 ≤ G ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) hG.le).mpr hnorm
    have hmul : eta * ‖switchingField (trimmedHinge β) eps f g (w t)‖ ^ 2 / 2 ≤
        eta * G ^ 2 / 2 := by
      gcongr
    linarith
  have hsum_le : ∑ t ∈ Finset.Icc 1 T,
      (trimmedHinge β (g (w t) - eps) * (g (w t) - g wStar) +
        (1 - trimmedHinge β (g (w t) - eps)) * (f (w t) - f wStar)) ≤ (eps / 2) * T := by
    have h1 : ∑ t ∈ Finset.Icc 1 T,
        (trimmedHinge β (g (w t) - eps) * (g (w t) - g wStar) +
          (1 - trimmedHinge β (g (w t) - eps)) * (f (w t) - f wStar)) ≤
        (∑ t ∈ Finset.Icc 1 T, (‖w t - wStar‖ ^ 2 - ‖w (t + 1) - wStar‖ ^ 2) / (2 * eta)) +
          ∑ _t ∈ Finset.Icc 1 T, (eta * G ^ 2 / 2) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum hterm
    have h2 : ∑ t ∈ Finset.Icc 1 T,
        (‖w t - wStar‖ ^ 2 - ‖w (t + 1) - wStar‖ ^ 2) / (2 * eta) ≤ D ^ 2 / (2 * eta) := by
      rw [← Finset.sum_div, sum_Icc_sub_succ (fun t ↦ ‖w t - wStar‖ ^ 2) T]
      have hw1 : w 1 = w₁ := ssgmIter_one β eps eta f g w₁
      rw [hw1]
      exact div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _)) (by positivity)
    have h3 : ∑ _t ∈ Finset.Icc 1 T, (eta * G ^ 2 / 2) = (T : ℝ) * (eta * G ^ 2 / 2) := by
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have h4 : D ^ 2 / (2 * eta) + (T : ℝ) * (eta * G ^ 2 / 2) = (eps / 2) * (T : ℝ) := by
      have hsqT : Real.sqrt T ^ 2 = (T : ℝ) := Real.sq_sqrt hT_pos.le
      dsimp only [eta, eps]
      have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
      have hsqrt_ne : Real.sqrt T ≠ 0 := hsqrtT.ne'
      have hG_ne : G ≠ 0 := hG.ne'
      have hD_ne : D ≠ 0 := hD.ne'
      field_simp
      nlinarith [hsqT]
    linarith
  exact weighted_isEpsSolution_of_sum_le hf_conv hg_conv hopt.feasible hT heps rfl hsum_le

private lemma ssgm_smooth_stepsize_bound {L D Δmax : ℝ} {T : ℕ}
    (hL : 0 < L) (hD : 0 < D) (hΔ : 0 ≤ Δmax) (hT : 0 < T) :
    let eps : ℝ := 4 * L * D ^ 2 / T + Real.sqrt (32 * L * D ^ 2 * Δmax / T)
    let eta : ℝ := if Δmax = 0 then 1 / (2 * L)
      else min (1 / (2 * L)) (Real.sqrt (D ^ 2 / (2 * L * Δmax * T)))
    D ^ 2 / eta + 2 * L * eta * (T : ℝ) * Δmax ≤ (eps / 2) * (T : ℝ) := by
  intro eps eta
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hrhs_rew : (eps / 2) * (T : ℝ) =
      2 * L * D ^ 2 + ((T : ℝ) / 2) * Real.sqrt (32 * L * D ^ 2 * Δmax / T) := by
    dsimp only [eps]
    field_simp
    ring
  rw [hrhs_rew]
  by_cases hΔ0 : Δmax = 0
  · have heta_eq : eta = 1 / (2 * L) := ite_eq_left_iff.mpr fun h ↦ absurd hΔ0 h
    have hdiv : D ^ 2 / (1 / (2 * L)) = 2 * L * D ^ 2 := by field_simp
    rw [heta_eq, hΔ0, hdiv]
    simp
  · have hΔ_pos : 0 < Δmax := lt_of_le_of_ne hΔ (Ne.symm hΔ0)
    let a : ℝ := 1 / (2 * L)
    let b : ℝ := Real.sqrt (D ^ 2 / (2 * L * Δmax * T))
    let R : ℝ := ((T : ℝ) / 2) * Real.sqrt (32 * L * D ^ 2 * Δmax / T)
    have heta_eq : eta = min a b := ite_eq_right_iff.mpr fun h ↦ absurd h hΔ0
    have ha_pos : 0 < a := by positivity
    have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
    have hR_nonneg : 0 ≤ R := by positivity
    have hb_sq : b ^ 2 = D ^ 2 / (2 * L * Δmax * T) := Real.sq_sqrt (by positivity)
    have hR_sq : R ^ 2 = 8 * L * D ^ 2 * Δmax * T := by
      dsimp only [R]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp
      ring
    change D ^ 2 / eta + 2 * L * eta * (T : ℝ) * Δmax ≤ 2 * L * D ^ 2 + R
    rw [heta_eq]
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab]
      have hdiv : D ^ 2 / a = 2 * L * D ^ 2 := by dsimp only [a]; field_simp
      have h2a : 2 * L * a * (T : ℝ) * Δmax ≤ 2 * L * b * (T : ℝ) * Δmax := by gcongr
      have hb_le_R : 2 * L * b * (T : ℝ) * Δmax ≤ R := by
        have hsq_le : (2 * L * b * (T : ℝ) * Δmax) ^ 2 ≤ R ^ 2 := by
          have hmul_sq : (2 * L * b * (T : ℝ) * Δmax) ^ 2 = 2 * L * D ^ 2 * Δmax * T := by
            calc
              (2 * L * b * (T : ℝ) * Δmax) ^ 2 =
                  4 * L ^ 2 * (T : ℝ) ^ 2 * Δmax ^ 2 * b ^ 2 := by ring
              _ = 4 * L ^ 2 * (T : ℝ) ^ 2 * Δmax ^ 2 * (D ^ 2 / (2 * L * Δmax * T)) := by
                  rw [hb_sq]
              _ = 2 * L * D ^ 2 * Δmax * T := by field_simp; ring
          nlinarith [mul_pos (mul_pos (mul_pos hL (sq_pos_of_pos hD)) hΔ_pos) hT_pos]
        exact (sq_le_sq₀ (by positivity) hR_nonneg).mp hsq_le
      linarith
    · rw [min_eq_right hba]
      have hsum_eq_R : D ^ 2 / b + 2 * L * b * (T : ℝ) * Δmax = R := by
        have hsq_eq : (D ^ 2 / b + 2 * L * b * (T : ℝ) * Δmax) ^ 2 = R ^ 2 := by
          have hexp : (D ^ 2 / b + 2 * L * b * (T : ℝ) * Δmax) ^ 2 =
              D ^ 4 / b ^ 2 + 4 * L * D ^ 2 * (T : ℝ) * Δmax +
                4 * L ^ 2 * (T : ℝ) ^ 2 * Δmax ^ 2 * b ^ 2 := by
            field_simp; ring
          rw [hexp, hb_sq, hR_sq]
          field_simp; ring
        exact (sq_eq_sq₀ (by positivity) hR_nonneg).mp hsq_eq
      have hpos_lead : 0 ≤ 2 * L * D ^ 2 := by positivity
      linarith

/-- Smoothness-adaptive iteration complexity of the Soft Switching Gradient Method for convex,
`L`-smooth objective and constraint functions bounded below on a real Hilbert space. -/
theorem ssgm_convex_smooth_complexity {f g : H → ℝ} {wStar w₁ : H} {L : ℝ} {T : ℕ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g)
    (hL : 0 < L) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hg_smooth : TauCeti.HasLipschitzGrad L g (∇ g))
    (hf_bdd : BddBelow (Set.range f)) (hg_bdd : BddBelow (Set.range g))
    (hopt : IsConstrainedOpt f g wStar) (hT : 0 < T) (hw : w₁ ≠ wStar) :
    let D := ‖w₁ - wStar‖
    let fInf := ⨅ x, f x
    let gInf := ⨅ x, g x
    let Δmax := max (f wStar - fInf) (g wStar - gInf)
    let eps := 4 * L * D ^ 2 / T + Real.sqrt (32 * L * D ^ 2 * Δmax / T)
    let β := 2 / eps
    let eta := if Δmax = 0 then 1 / (2 * L)
      else min (1 / (2 * L)) (Real.sqrt (D ^ 2 / (2 * L * Δmax * T)))
    let w := ssgmIter β eps eta f g w₁
    let A := ssgmActiveSet g eps w T
    let wBar := ssgmAvg β eps g w A
    A.Nonempty ∧
      0 < ∑ t ∈ A, (1 - trimmedHinge β (g (w t) - eps)) ∧
      IsEpsSolution f g wStar eps wBar := by
  intro D fInf gInf Δmax eps β eta w A wBar
  have hD : 0 < D := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hf_inf_le : fInf ≤ f wStar := ciInf_le hf_bdd wStar
  have hg_inf_le : gInf ≤ g wStar := ciInf_le hg_bdd wStar
  have hΔ_nonneg : 0 ≤ Δmax := le_max_of_le_left (sub_nonneg.mpr hf_inf_le)
  have hfΔ : f wStar - fInf ≤ Δmax := le_max_left _ _
  have hgΔ : g wStar - gInf ≤ Δmax := le_max_right _ _
  have heps : 0 < eps := by
    have h1 : 0 < 4 * L * D ^ 2 / T := by positivity
    have h2 : 0 ≤ Real.sqrt (32 * L * D ^ 2 * Δmax / T) := Real.sqrt_nonneg _
    dsimp only [eps]
    linarith
  have heta_pos : 0 < eta := by
    dsimp only [eta]
    split_ifs with hΔ0
    · positivity
    · have hΔ_pos : 0 < Δmax := lt_of_le_of_ne hΔ_nonneg (Ne.symm hΔ0)
      exact lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have heta_le : eta ≤ 1 / (2 * L) := by
    dsimp only [eta]
    split_ifs with hΔ0
    · exact le_rfl
    · exact min_le_left _ _
  have hf_diff : Differentiable ℝ f := fun x ↦ (hf_smooth.hasFDerivAt x).differentiableAt
  have hg_diff : Differentiable ℝ g := fun x ↦ (hg_smooth.hasFDerivAt x).differentiableAt
  let q : ℕ → ℝ := fun t ↦
    trimmedHinge β (g (w t) - eps) * (g (w t) - g wStar) +
      (1 - trimmedHinge β (g (w t) - eps)) * (f (w t) - f wStar)
  have hterm : ∀ t ∈ Finset.Icc 1 T,
      (1 - eta * L) * q t ≤
        (‖w t - wStar‖ ^ 2 - ‖w (t + 1) - wStar‖ ^ 2) / (2 * eta) + eta * L * Δmax := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hstep : w (t + 1) = w t - eta • switchingField (trimmedHinge β) eps f g (w t) := by
      dsimp only [w]
      rw [ssgmIter_succ β eps eta f g w₁ ht1, ssgmStep_apply]
    have hσ0 : 0 ≤ trimmedHinge β (g (w t) - eps) := trimmedHinge_nonneg β _
    have hσ1 : trimmedHinge β (g (w t) - eps) ≤ 1 := trimmedHinge_le_one β _
    have h1σ : 0 ≤ 1 - trimmedHinge β (g (w t) - eps) := one_sub_trimmedHinge_nonneg β _
    have hvar : q t ≤ ⟪switchingField (trimmedHinge β) eps f g (w t), w t - wStar⟫_ℝ :=
      inner_switchingField_sub_ge hf_conv hg_conv hf_diff hg_diff hσ0 hσ1 wStar
    have htele := inner_step_eq_norm_sq_sub_div (wStar := wStar) heta_pos.ne' hstep
    have hnorm_sq := norm_switchingField_sq_le (f := f) (g := g) (w := w t) hσ0 hσ1
    have hfg : ‖∇ f (w t)‖ ^ 2 ≤ 2 * L * ((f (w t) - f wStar) + Δmax) := by
      have hsb := norm_grad_sq_le_two_mul_sub_of_bddBelow hf_smooth hf_bdd (w t)
      nlinarith
    have hgg : ‖∇ g (w t)‖ ^ 2 ≤ 2 * L * ((g (w t) - g wStar) + Δmax) := by
      have hsb := norm_grad_sq_le_two_mul_sub_of_bddBelow hg_smooth hg_bdd (w t)
      nlinarith
    have hfield_sq : ‖switchingField (trimmedHinge β) eps f g (w t)‖ ^ 2 ≤
        2 * L * q t + 2 * L * Δmax := by
      have hcomb :
          trimmedHinge β (g (w t) - eps) * ‖∇ g (w t)‖ ^ 2 +
              (1 - trimmedHinge β (g (w t) - eps)) * ‖∇ f (w t)‖ ^ 2 ≤
            trimmedHinge β (g (w t) - eps) * (2 * L * ((g (w t) - g wStar) + Δmax)) +
              (1 - trimmedHinge β (g (w t) - eps)) * (2 * L * ((f (w t) - f wStar) + Δmax)) :=
        add_le_add (mul_le_mul_of_nonneg_left hgg hσ0) (mul_le_mul_of_nonneg_left hfg h1σ)
      have hrew :
          trimmedHinge β (g (w t) - eps) * (2 * L * ((g (w t) - g wStar) + Δmax)) +
              (1 - trimmedHinge β (g (w t) - eps)) * (2 * L * ((f (w t) - f wStar) + Δmax)) =
            2 * L * q t + 2 * L * Δmax := by
        dsimp only [q]
        ring
      linarith
    nlinarith
  have hQ_bound : (1 - eta * L) * (∑ t ∈ Finset.Icc 1 T, q t) ≤
      D ^ 2 / (2 * eta) + L * eta * (T : ℝ) * Δmax := by
    have h1 : (1 - eta * L) * (∑ t ∈ Finset.Icc 1 T, q t) ≤
        (∑ t ∈ Finset.Icc 1 T, (‖w t - wStar‖ ^ 2 - ‖w (t + 1) - wStar‖ ^ 2) / (2 * eta)) +
          ∑ _t ∈ Finset.Icc 1 T, (eta * L * Δmax) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum hterm
    have h2 : ∑ t ∈ Finset.Icc 1 T,
        (‖w t - wStar‖ ^ 2 - ‖w (t + 1) - wStar‖ ^ 2) / (2 * eta) ≤ D ^ 2 / (2 * eta) := by
      rw [← Finset.sum_div, sum_Icc_sub_succ (fun t ↦ ‖w t - wStar‖ ^ 2) T]
      have hw1 : w 1 = w₁ := ssgmIter_one β eps eta f g w₁
      rw [hw1]
      exact div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _)) (by positivity)
    have h3 : ∑ _t ∈ Finset.Icc 1 T, (eta * L * Δmax) = L * eta * (T : ℝ) * Δmax := by
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      ring
    linarith
  have hsum_le : ∑ t ∈ Finset.Icc 1 T, q t ≤ (eps / 2) * (T : ℝ) := by
    rcases le_or_gt (∑ t ∈ Finset.Icc 1 T, q t) 0 with hQ_nonpos | hQ_pos
    · have hrhs_pos : 0 < (eps / 2) * (T : ℝ) := by positivity
      linarith
    · have hetaL : eta * L ≤ 1 / 2 := by
        have hmul := mul_le_mul_of_nonneg_right heta_le hL.le
        have hcan : 1 / (2 * L) * L = 1 / 2 := by
          field_simp
        linarith
      have hhalf : (1 / 2 : ℝ) * (∑ t ∈ Finset.Icc 1 T, q t) ≤
          (1 - eta * L) * (∑ t ∈ Finset.Icc 1 T, q t) :=
        mul_le_mul_of_nonneg_right (by linarith) hQ_pos.le
      have hQ_eta : ∑ t ∈ Finset.Icc 1 T, q t ≤ D ^ 2 / eta + 2 * L * eta * (T : ℝ) * Δmax := by
        have hrew : 2 * (D ^ 2 / (2 * eta) + L * eta * (T : ℝ) * Δmax) =
            D ^ 2 / eta + 2 * L * eta * (T : ℝ) * Δmax := by
          field_simp
        linarith
      exact hQ_eta.trans (ssgm_smooth_stepsize_bound hL hD hΔ_nonneg hT)
  exact weighted_isEpsSolution_of_sum_le hf_conv hg_conv hopt.feasible hT heps rfl hsum_le

/-- Smoothness-adaptive iteration complexity of the Soft Switching Gradient Method for convex,
`L`-smooth objective and constraint functions attaining global minima at `xf` and `xg`. -/
theorem ssgm_convex_smooth_complexity_of_isMinOn {f g : H → ℝ} {wStar w₁ xf xg : H} {L : ℝ}
    {T : ℕ} (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g)
    (hL : 0 < L) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hg_smooth : TauCeti.HasLipschitzGrad L g (∇ g))
    (hf_min : IsMinOn f Set.univ xf) (hg_min : IsMinOn g Set.univ xg)
    (hopt : IsConstrainedOpt f g wStar) (hT : 0 < T) (hw : w₁ ≠ wStar) :
    let D := ‖w₁ - wStar‖
    let Δmax := max (f wStar - f xf) (g wStar - g xg)
    let eps := 4 * L * D ^ 2 / T + Real.sqrt (32 * L * D ^ 2 * Δmax / T)
    let β := 2 / eps
    let eta := if Δmax = 0 then 1 / (2 * L)
      else min (1 / (2 * L)) (Real.sqrt (D ^ 2 / (2 * L * Δmax * T)))
    let w := ssgmIter β eps eta f g w₁
    let A := ssgmActiveSet g eps w T
    A.Nonempty ∧
      0 < ∑ t ∈ A, (1 - trimmedHinge β (g (w t) - eps)) ∧
      IsEpsSolution f g wStar eps (ssgmAvg β eps g w A) := by
  have hf_bdd : BddBelow (Set.range f) :=
    ⟨f xf, by rintro _ ⟨x, rfl⟩; exact hf_min (Set.mem_univ x)⟩
  have hg_bdd : BddBelow (Set.range g) :=
    ⟨g xg, by rintro _ ⟨x, rfl⟩; exact hg_min (Set.mem_univ x)⟩
  have : Nonempty H := ⟨wStar⟩
  have hf_inf : (⨅ x, f x) = f xf :=
    le_antisymm (ciInf_le hf_bdd xf) (le_ciInf fun x ↦ hf_min (Set.mem_univ x))
  have hg_inf : (⨅ x, g x) = g xg :=
    le_antisymm (ciInf_le hg_bdd xg) (le_ciInf fun x ↦ hg_min (Set.mem_univ x))
  simpa only [hf_inf, hg_inf] using
    ssgm_convex_smooth_complexity hf_conv hg_conv hL hf_smooth hg_smooth hf_bdd hg_bdd hopt hT hw

end SSGMComplexity

/-! ### Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

/-- Pseudo-Huber potential `w ↦ Real.sqrt (1 + ‖w - c‖ ^ 2)` shifted by `c` is convex on `Set.univ`.
-/
private lemma convexOn_pseudoHuber {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E) :
    ConvexOn ℝ Set.univ (fun w : E ↦ Real.sqrt (1 + ‖w - c‖ ^ 2)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 : 0 ≤ Real.sqrt (1 + ‖(a • x + b • y) - c‖ ^ 2) := Real.sqrt_nonneg _
  have h2 : 0 ≤ a * Real.sqrt (1 + ‖x - c‖ ^ 2) + b * Real.sqrt (1 + ‖y - c‖ ^ 2) :=
    add_nonneg (mul_nonneg ha (Real.sqrt_nonneg _)) (mul_nonneg hb (Real.sqrt_nonneg _))
  refine (sq_le_sq₀ h1 h2).mp ?_
  rw [Real.sq_sqrt (by positivity)]
  have hcomb : (a • x + b • y) - c = a • (x - c) + b • (y - c) := by
    calc
      (a • x + b • y) - c = a • x + b • y - (a + b) • c := by rw [hab, one_smul]
      _ = a • (x - c) + b • (y - c) := by
        rw [add_smul, smul_sub, smul_sub]
        abel
  have hnorm : ‖(a • x + b • y) - c‖ ≤ a * ‖x - c‖ + b * ‖y - c‖ := by
    rw [hcomb]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hnorm_sq : ‖(a • x + b • y) - c‖ ^ 2 ≤ (a * ‖x - c‖ + b * ‖y - c‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm
  have hcs : 1 + ‖x - c‖ * ‖y - c‖ ≤
      Real.sqrt (1 + ‖x - c‖ ^ 2) * Real.sqrt (1 + ‖y - c‖ ^ 2) := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (‖x - c‖ - ‖y - c‖)]
  have hsqx : Real.sqrt (1 + ‖x - c‖ ^ 2) ^ 2 = 1 + ‖x - c‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hsqy : Real.sqrt (1 + ‖y - c‖ ^ 2) ^ 2 = 1 + ‖y - c‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hab_sq : a ^ 2 + 2 * a * b + b ^ 2 = 1 := by
    nlinarith
  have hmul_cs : 2 * a * b * (1 + ‖x - c‖ * ‖y - c‖) ≤
      2 * a * b * (Real.sqrt (1 + ‖x - c‖ ^ 2) * Real.sqrt (1 + ‖y - c‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left hcs (by positivity)
  calc
    1 + ‖a • x + b • y - c‖ ^ 2
      ≤ (a ^ 2 + 2 * a * b + b ^ 2) + (a * ‖x - c‖ + b * ‖y - c‖) ^ 2 := by linarith
    _ = a ^ 2 * (1 + ‖x - c‖ ^ 2) + b ^ 2 * (1 + ‖y - c‖ ^ 2) +
          2 * a * b * (1 + ‖x - c‖ * ‖y - c‖) := by ring
    _ ≤ a ^ 2 * Real.sqrt (1 + ‖x - c‖ ^ 2) ^ 2 + b ^ 2 * Real.sqrt (1 + ‖y - c‖ ^ 2) ^ 2 +
          2 * a * b * (Real.sqrt (1 + ‖x - c‖ ^ 2) * Real.sqrt (1 + ‖y - c‖ ^ 2)) := by
        rw [hsqx, hsqy]
        linarith
    _ = (a * Real.sqrt (1 + ‖x - c‖ ^ 2) + b * Real.sqrt (1 + ‖y - c‖ ^ 2)) ^ 2 := by ring

/-- Fréchet derivative of the shifted pseudo-Huber potential `w ↦ Real.sqrt (1 + ‖w - c‖ ^ 2)`. -/
private lemma hasFDerivAt_pseudoHuber {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c w : E) :
    HasFDerivAt (fun x : E ↦ Real.sqrt (1 + ‖x - c‖ ^ 2))
      (innerSL ℝ ((Real.sqrt (1 + ‖w - c‖ ^ 2))⁻¹ • (w - c))) w := by
  have hsub : HasFDerivAt (fun x : E ↦ x - c) (ContinuousLinearMap.id ℝ E) w :=
    (hasFDerivAt_id w).sub_const c
  have hhalf : HasFDerivAt (fun x : E ↦ (1 / 2 : ℝ) * ‖x - c‖ ^ 2) (innerSL ℝ (w - c)) w := by
    have hcomp := (hasFDerivAt_half_norm_sq (w - c)).comp w hsub
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hcomp
  have hnorm_sq : HasFDerivAt (fun x : E ↦ 1 + ‖x - c‖ ^ 2) ((2 : ℝ) • innerSL ℝ (w - c)) w := by
    have hmul := hhalf.const_mul (2 : ℝ)
    have hadd := hmul.const_add (1 : ℝ)
    convert hadd using 1
    ext x
    ring
  have hpos : 1 + ‖w - c‖ ^ 2 ≠ 0 := by positivity
  have hcomp :
      HasFDerivAt (fun x : E ↦ Real.sqrt (1 + ‖x - c‖ ^ 2))
        ((1 / (2 * Real.sqrt (1 + ‖w - c‖ ^ 2))) • ((2 : ℝ) • innerSL ℝ (w - c))) w :=
    (Real.hasDerivAt_sqrt hpos).comp_hasFDerivAt w hnorm_sq
  have hderiv :
      (1 / (2 * Real.sqrt (1 + ‖w - c‖ ^ 2))) • ((2 : ℝ) • innerSL ℝ (w - c)) =
        innerSL ℝ ((Real.sqrt (1 + ‖w - c‖ ^ 2))⁻¹ • (w - c)) := by
    rw [smul_smul, map_smul]
    congr 1
    field_simp
  rwa [hderiv] at hcomp

/-- The shifted pseudo-Huber gradient `w ↦ (Real.sqrt (1 + ‖w - c‖ ^ 2))⁻¹ • (w - c)` is
`1`-Lipschitz. -/
private lemma norm_pseudoHuber_grad_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c x y : E) :
    ‖(Real.sqrt (1 + ‖x - c‖ ^ 2))⁻¹ • (x - c) - (Real.sqrt (1 + ‖y - c‖ ^ 2))⁻¹ • (y - c)‖ ≤
      1 * ‖x - y‖ := by
  rw [one_mul]
  let u : E := x - c
  let v : E := y - c
  let a : ℝ := Real.sqrt (1 + ‖u‖ ^ 2)
  let b : ℝ := Real.sqrt (1 + ‖v‖ ^ 2)
  have ha_ge : 1 ≤ a := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖u‖])
  have hb_ge : 1 ≤ b := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖v‖])
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have ha_sq : a ^ 2 = 1 + ‖u‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hb_sq : b ^ 2 = 1 + ‖v‖ ^ 2 := Real.sq_sqrt (by positivity)
  have huv : x - y = u - v := by
    dsimp only [u, v]
    abel
  rw [huv]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hcs : 1 + ⟪u, v⟫_ℝ ≤ a * b := by
    have hinner : ⟪u, v⟫_ℝ ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
    have hquad : 1 + ‖u‖ * ‖v‖ ≤ a * b := by
      refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
      rw [mul_pow, ha_sq, hb_sq]
      nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
    linarith
  have hnorm_lhs :
      ‖a⁻¹ • u - b⁻¹ • v‖ ^ 2 + (a⁻¹ - b⁻¹) ^ 2 = 2 * (a * b - 1 - ⟪u, v⟫_ℝ) / (a * b) := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le),
      Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le), real_inner_smul_left, real_inner_smul_right]
    have ha_ne : a ≠ 0 := ha_pos.ne'
    have hb_ne : b ≠ 0 := hb_pos.ne'
    field_simp
    nlinarith [ha_sq, hb_sq]
  have hdiv_le : 2 * (a * b - 1 - ⟪u, v⟫_ℝ) / (a * b) ≤ 2 * (a * b - 1 - ⟪u, v⟫_ℝ) :=
    div_le_self (by linarith) (by nlinarith)
  have hnorm_rhs : ‖u - v‖ ^ 2 = (a - b) ^ 2 + 2 * (a * b - 1 - ⟪u, v⟫_ℝ) := by
    rw [norm_sub_sq_real]
    nlinarith [ha_sq, hb_sq]
  nlinarith [sq_nonneg (a⁻¹ - b⁻¹), sq_nonneg (a - b)]

/-- Non-degenerate witness on `EuclideanSpace ℝ (Fin 2)` jointly instantiating both the
convex-Lipschitz and convex-smooth SSGM complexity theorems with an active constraint
`g wStar = 0`, distinct global minimizers `xf ≠ xg`, and strictly positive `Δmax`. -/
theorem ssgm_fin2_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then (1 : ℝ) else 0
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ Real.sqrt (1 + ‖w‖ ^ 2)
    let g : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun w ↦ Real.sqrt (1 + ‖w - (2 : ℝ) • e₀‖ ^ 2) - Real.sqrt 2
    let wStar : EuclideanSpace ℝ (Fin 2) := e₀
    let w₁ : EuclideanSpace ℝ (Fin 2) := 0
    let xf : EuclideanSpace ℝ (Fin 2) := 0
    let xg : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • e₀
    let T : ℕ := 4
    let D := ‖w₁ - wStar‖
    let eps₃ := 2 * D * 1 / Real.sqrt T
    let eta₃ := D / (1 * Real.sqrt T)
    let β₃ := 2 / eps₃
    let w₃ := ssgmIter β₃ eps₃ eta₃ f g w₁
    let A₃ := ssgmActiveSet g eps₃ w₃ T
    let Δmax := max (f wStar - f xf) (g wStar - g xg)
    let eps₄ := 4 * 1 * D ^ 2 / T + Real.sqrt (32 * 1 * D ^ 2 * Δmax / T)
    let β₄ := 2 / eps₄
    let eta₄ := if Δmax = 0 then 1 / (2 * 1)
      else min (1 / (2 * 1)) (Real.sqrt (D ^ 2 / (2 * 1 * Δmax * T)))
    let w₄ := ssgmIter β₄ eps₄ eta₄ f g w₁
    let A₄ := ssgmActiveSet g eps₄ w₄ T
    IsConstrainedOpt f g wStar ∧
      g wStar = 0 ∧
      0 < Δmax ∧
      (A₃.Nonempty ∧
        0 < ∑ t ∈ A₃, (1 - trimmedHinge β₃ (g (w₃ t) - eps₃)) ∧
        IsEpsSolution f g wStar eps₃ (ssgmAvg β₃ eps₃ g w₃ A₃)) ∧
      (A₄.Nonempty ∧
        0 < ∑ t ∈ A₄, (1 - trimmedHinge β₄ (g (w₄ t) - eps₄)) ∧
        IsEpsSolution f g wStar eps₄ (ssgmAvg β₄ eps₄ g w₄ A₄)) := by
  intro e₀ f g wStar w₁ xf xg T D eps₃ eta₃ β₃ w₃ A₃ Δmax eps₄ β₄ eta₄ w₄ A₄
  have he₀_sq : ‖e₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [e₀]
  have he₀_norm : ‖e₀‖ = 1 := by
    nlinarith [norm_nonneg e₀]
  have hf_eq : f = fun w ↦ Real.sqrt (1 + ‖w - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) := by
    ext w
    simp [f]
  have hf_conv : ConvexOn ℝ Set.univ f := by
    rw [hf_eq]
    exact convexOn_pseudoHuber 0
  have hg_conv : ConvexOn ℝ Set.univ g :=
    (convexOn_pseudoHuber ((2 : ℝ) • e₀)).sub (concaveOn_const (Real.sqrt 2) convex_univ)
  have hf_fderiv : ∀ w, HasFDerivAt f (innerSL ℝ ((Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ • w)) w := by
    intro w
    have h := hasFDerivAt_pseudoHuber (0 : EuclideanSpace ℝ (Fin 2)) w
    simpa only [sub_zero] using h
  have hf_grad : ∀ w, ∇ f w = (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ • w := fun w ↦
    (hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hf_fderiv w)).gradient
  have hg_fderiv : ∀ w, HasFDerivAt g
      (innerSL ℝ ((Real.sqrt (1 + ‖w - (2 : ℝ) • e₀‖ ^ 2))⁻¹ • (w - (2 : ℝ) • e₀))) w := by
    intro w
    exact (hasFDerivAt_pseudoHuber ((2 : ℝ) • e₀) w).sub_const (Real.sqrt 2)
  have hg_grad : ∀ w, ∇ g w =
      (Real.sqrt (1 + ‖w - (2 : ℝ) • e₀‖ ^ 2))⁻¹ • (w - (2 : ℝ) • e₀) := fun w ↦
    (hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hg_fderiv w)).gradient
  have hf_diff : Differentiable ℝ f := fun w ↦ (hf_fderiv w).differentiableAt
  have hg_diff : Differentiable ℝ g := fun w ↦ (hg_fderiv w).differentiableAt
  have hf_lip : LipschitzWith (Real.toNNReal 1) f := by
    refine (lipschitzWith_iff_norm_gradient_le hf_diff zero_le_one).mpr fun w ↦ ?_
    rw [hf_grad w, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      inv_mul_eq_div]
    refine (div_le_one (Real.sqrt_pos.mpr (by positivity))).mpr ?_
    refine (sq_le_sq₀ (norm_nonneg w) (Real.sqrt_nonneg _)).mp ?_
    rw [Real.sq_sqrt (by positivity)]
    linarith
  have hg_lip : LipschitzWith (Real.toNNReal 1) g := by
    refine (lipschitzWith_iff_norm_gradient_le hg_diff zero_le_one).mpr fun w ↦ ?_
    rw [hg_grad w, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      inv_mul_eq_div]
    refine (div_le_one (Real.sqrt_pos.mpr (by positivity))).mpr ?_
    refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [Real.sq_sqrt (by positivity)]
    linarith
  have hf_smooth : TauCeti.HasLipschitzGrad 1 f (∇ f) := by
    refine ⟨zero_le_one, fun w ↦ ?_, fun x y ↦ ?_⟩
    · rw [hf_grad w]
      exact hf_fderiv w
    · rw [hf_grad x, hf_grad y]
      simpa only [sub_zero] using norm_pseudoHuber_grad_sub_le (0 : EuclideanSpace ℝ (Fin 2)) x y
  have hg_smooth : TauCeti.HasLipschitzGrad 1 g (∇ g) := by
    refine ⟨zero_le_one, fun w ↦ ?_, fun x y ↦ ?_⟩
    · rw [hg_grad w]
      exact hg_fderiv w
    · rw [hg_grad x, hg_grad y]
      exact norm_pseudoHuber_grad_sub_le ((2 : ℝ) • e₀) x y
  have hf_min : IsMinOn f Set.univ xf := fun w _ ↦ by
    dsimp only [f, xf]
    rw [norm_zero, zero_pow two_ne_zero, add_zero]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖w‖])
  have hg_min : IsMinOn g Set.univ xg := fun w _ ↦ by
    dsimp only [g, xg]
    rw [sub_self, norm_zero, zero_pow two_ne_zero, add_zero]
    exact sub_le_sub_right (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖w - (2 : ℝ) • e₀‖])) _
  have hg_star : g wStar = 0 := by
    dsimp only [g, wStar]
    have hsub : e₀ - (2 : ℝ) • e₀ = -e₀ := by
      rw [two_smul]
      abel
    rw [hsub, norm_neg, he₀_sq]
    norm_num
  have hopt : IsConstrainedOpt f g wStar := by
    refine ⟨by rw [hg_star], fun w hw ↦ ?_⟩
    have hsqrt_le : Real.sqrt (1 + ‖w - (2 : ℝ) • e₀‖ ^ 2) ≤ Real.sqrt 2 := by
      dsimp only [g] at hw
      linarith
    have hball_sq : 1 + ‖w - (2 : ℝ) • e₀‖ ^ 2 ≤ 2 := by
      have hsq := (sq_le_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mpr hsqrt_le
      rwa [Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)] at hsq
    have hball : ‖w - (2 : ℝ) • e₀‖ ≤ 1 := by
      nlinarith [norm_nonneg (w - (2 : ℝ) • e₀)]
    have htri : ‖(2 : ℝ) • e₀‖ ≤ ‖w‖ + ‖w - (2 : ℝ) • e₀‖ := by
      calc
        ‖(2 : ℝ) • e₀‖ = ‖w + ((2 : ℝ) • e₀ - w)‖ := by abel_nf
        _ ≤ ‖w‖ + ‖(2 : ℝ) • e₀ - w‖ := norm_add_le _ _
        _ = ‖w‖ + ‖w - (2 : ℝ) • e₀‖ := by rw [norm_sub_rev]
    have h2e₀ : ‖(2 : ℝ) • e₀‖ = 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm]
      norm_num
    have hw_ge : 1 ≤ ‖w‖ := by linarith
    dsimp only [f, wStar]
    rw [he₀_sq]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_le_sq₀ zero_le_one (norm_nonneg w) |>.mpr hw_ge])
  have hΔ_pos : 0 < Δmax := by
    have hf_gap : 0 < f wStar - f xf := by
      dsimp only [f, wStar, xf]
      rw [he₀_sq, norm_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_one]
      have h1lt2 : (1 : ℝ) < Real.sqrt 2 := by
        rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
        exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
      rw [show (1 : ℝ) + 1 = 2 by norm_num]
      linarith
    exact lt_max_of_lt_left hf_gap
  have hw_ne : w₁ ≠ wStar := by
    intro h
    have hnorm := congrArg norm h
    dsimp only [w₁, wStar] at hnorm
    rw [norm_zero, he₀_norm] at hnorm
    norm_num at hnorm
  have hT : 0 < T := by decide
  have hthm3 := ssgm_convex_lipschitz_complexity hf_conv hg_conv hf_diff hg_diff zero_lt_one
    hf_lip hg_lip hopt hT hw_ne
  have hthm4 := ssgm_convex_smooth_complexity_of_isMinOn hf_conv hg_conv zero_lt_one
    hf_smooth hg_smooth hf_min hg_min hopt hT hw_ne
  exact ⟨hopt, hg_star, hΔ_pos, hthm3, hthm4⟩

end Witness

end Papers.arxiv_2505_09146

end
