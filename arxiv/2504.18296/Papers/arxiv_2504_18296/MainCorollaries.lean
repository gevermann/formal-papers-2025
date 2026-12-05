/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Nilsson, Pontus Giselsson, "The
   Symmetry Coefficient of Positively Homogeneous Functions", arXiv:2504.18296,
   https://arxiv.org/abs/2504.18296. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_18296.Asymptotics1D
public import Papers.arxiv_2504_18296.ClosedFormValues
public import Papers.arxiv_2504_18296.SymmetryND

/-!
# Higher-Dimensional Asymptotics and Introduction Corollaries for arXiv:2504.18296

Formalizes the concluding higher-dimensional asymptotic corollary (Corollary 5.2,
`corassymptotic theorem higher dim` in `sections/5_The_Symmetry_Coefficient_of_nd.tex:108-117`)
and the exact quartic-plus-quadratic symmetry coefficient evaluation
`α(ω_{β,γ}) = α(|·|^4) = 2 - √3` highlighted in Section 1 (`sections/1_Introduction.tex:68-78`)
of Max Nilsson and Pontus Giselsson, *The Symmetry Coefficient of Positively Homogeneous Functions*
(`arXiv:2504.18296`).
-/

public section

namespace Papers.arxiv_2504_18296

open Asymptotics Filter Topology
open PaperLib
open PaperLib.Optimization (bregmanSymmetryCoeff)
open VariationalAnalysis (InGamma0 IsLegendre)

/-- **Corollary 5.2 (`corassymptotic theorem higher dim`)**: for every positive integer `n`,
1. `α(‖·‖_2^p) = α(‖·‖_p^p) > (2p)⁻¹` for all `p > 2`;
2. `α(‖·‖_2^p) = α(‖·‖_p^p) ~ (2p)⁻¹` as `p → ∞` (both `IsEquivalent` and `2p · α → 1`). -/
theorem cor_asymptotic_higher_dim (n : ℕ) [NeZero n] :
    (∀ p : ℝ, 2 < p →
      bregmanSymmetryCoeff (l2NormPow n p) = bregmanSymmetryCoeff (lpNormPow n p) ∧
        (2 * p)⁻¹ < bregmanSymmetryCoeff (lpNormPow n p)) ∧
    ((fun p : ℝ ↦ bregmanSymmetryCoeff (l2NormPow n p)) ~[atTop] fun p : ℝ ↦ (2 * p)⁻¹) ∧
    ((fun p : ℝ ↦ bregmanSymmetryCoeff (lpNormPow n p)) ~[atTop] fun p : ℝ ↦ (2 * p)⁻¹) := by
  have heq_l2 : (fun p : ℝ ↦ bregmanSymmetryCoeff (l2NormPow n p)) =ᶠ[atTop]
      fun p : ℝ ↦ bregmanSymmetryCoeff (absPow p) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with p hp
    exact bregmanSymmetryCoeff_l2NormPow_of_neZero hp
  have heq_lp : (fun p : ℝ ↦ bregmanSymmetryCoeff (lpNormPow n p)) =ᶠ[atTop]
      fun p : ℝ ↦ bregmanSymmetryCoeff (absPow p) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with p hp
    exact bregmanSymmetryCoeff_lpNormPow hp
  refine ⟨fun p hp ↦ ?_, ?_, ?_⟩
  · have hp1 : 1 < p := by linarith
    rw [bregmanSymmetryCoeff_l2NormPow_of_neZero hp1, bregmanSymmetryCoeff_lpNormPow hp1]
    exact ⟨rfl, bregmanSymmetryCoeff_absPow_gt_inv_two_mul hp⟩
  · exact heq_l2.isEquivalent.trans bregmanSymmetryCoeff_absPow_isEquivalent
  · exact heq_lp.isEquivalent.trans bregmanSymmetryCoeff_absPow_isEquivalent

/-- **Introduction quartic-plus-quadratic corollary** (`sections/1_Introduction.tex:68-78`):
for every positive integer `n` and all `β, γ > 0`, the reference potential
`ω_{β,γ}(x) = (β / 4) ‖x‖_2^4 + (γ / 2) ‖x‖_2^2` on `ℝ^n` is Legendre and satisfies
`α(ω_{β,γ}) = α(|·|^4) = 2 - √3`. -/
theorem symmetry_omega_beta_gamma (n : ℕ) [NeZero n] {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    let ω : EuclideanSpace ℝ (Fin n) → EReal :=
      fun x ↦ ((β / 4 : ℝ) : EReal) * l2NormPow n 4 x + ((γ / 2 : ℝ) : EReal) * l2NormPow n 2 x
    (InGamma0 ω ∧ IsLegendre ω) ∧
      bregmanSymmetryCoeff ω = bregmanSymmetryCoeff (absPow 4) ∧
      bregmanSymmetryCoeff ω = 2 - Real.sqrt 3 := by
  intro ω
  let p : Fin 2 → ℝ := ![2, 4]
  let lam : Fin 2 → ℝ := ![γ / 2, β / 4]
  let r : Fin 2 → ℝ := ![2, 2]
  have hmain := symmetry_sum_normPow (n := n) (m := 2) (hm := le_rfl) (p := p) (lam := lam) (r := r)
    (hp0 := by change (1 : ℝ) < 2; norm_num)
    (hmono := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact le_rfl
      · change (2 : ℝ) ≤ 4; norm_num
      · exact absurd hij (by decide)
      · exact le_rfl)
    (hlow := by change (2 : ℝ) < 4; norm_num)
    (hhigh := by change (2 : ℝ) < 4; norm_num)
    (hlam := fun i ↦ by
      fin_cases i
      · change 0 < γ / 2; positivity
      · change 0 < β / 4; positivity)
    (hr := fun i ↦ by fin_cases i <;> exact Or.inl rfl)
  have hω_eq : ω = fun x : EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin 2, ((lam i : ℝ) : EReal) *
        (if r i = 2 then l2NormPow n (p i) x else lpNormPow n (p i) x) := by
    funext x
    simp [ω, Fin.sum_univ_two, p, lam, r, add_comm]
  rw [hω_eq]
  have hmin : bregmanSymmetryCoeff (absPow 4) ≤ bregmanSymmetryCoeff (absPow 2) := by
    rw [bregmanSymmetryCoeff_absPow_two]
    exact Optimization.bregmanSymmetryCoeff_le_one (inGamma0_and_isLegendre_absPow (by norm_num)).1
      (inGamma0_and_isLegendre_absPow (by norm_num)).2
  have hp0_eq : p ⟨0, by omega⟩ = 2 := rfl
  have hp1_eq : p ⟨2 - 1, by omega⟩ = 4 := rfl
  have hval := hmain.2
  rw [hp0_eq, hp1_eq, min_eq_right hmin] at hval
  exact ⟨hmain.1, hval, hval.trans bregmanSymmetryCoeff_absPow_four⟩

end Papers.arxiv_2504_18296
