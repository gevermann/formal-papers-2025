module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Gryshchuk, S. A. Plaksa, "A
   hypercomplex method for solving piecewise continuous biharmonic problem in domains with
   corner points", arXiv:2504.17351, https://arxiv.org/abs/2504.17351. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17351.KernelPointwise

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Diagonal Zeroing, Circle-Derivative Lower Bound, and Bounds for `Ω₁`

This module defines the diagonal zeroing operator `zeroDiag`, establishes reusable local
corner-product comparability lemmas, proves the corner-weighted circle-derivative lower bound
`exists_lower_bound_circle_deriv`, and proves the global and local modulus and two-point
difference bounds for `kernelOmega1` in Lemma 10 of S. V.
Gryshchuk and S. A. Plaksa, "A hypercomplex method for solving piecewise continuous biharmonic
problem in domains with corner points" (`arXiv:2504.17351v1`), under standard Lean axioms.

## Main declarations

* `zeroDiag`: diagonal zeroing `if S = Z then 0 else Ω S Z`, leaving `S ↦ Ω S Z / (S - Z)`,
  `cauchyCircleIntegral`, `cauchyPV`, and `cauchyBoundaryPV` unchanged everywhere.
* `prod_rpow_comparable_near`, `prod_rpow_comparable_two_point`, `prod_rpow_neg_local_le`:
  pointwise corner-product comparability and local corner singularity estimates.
* `exists_lower_bound_circle_deriv`: corner-weighted lower bound on `‖σ'Γ S‖`.
* `exists_bound_kernelOmega1_global`, `exists_bound_kernelOmega1_local`: global and local
  corner-weighted modulus and two-point difference bounds for `kernelOmega1`.

## Source correspondence

Formalizes the `Ω₁` kernel estimates of Lemma 10 (`\label{BikhIntToInequaliS}`,
`\eqref{sumAjBj}`–`\eqref{Dob-drob-oz-2}`) in `main.tex`
(`arXiv:2504.17351v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2504_17351

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

/-! ### Section 1: Diagonal Zeroing and Pointwise Product Helpers -/

section Helpers

/-- Zeroes a two-variable kernel along the diagonal `S = Z` (`main.tex:1491-1492`), leaving
`S ↦ Ω S Z / (S - Z)` identically unchanged everywhere. -/
def zeroDiag (Ω : ℂ → ℂ → ℂ) (S Z : ℂ) : ℂ := if S = Z then 0 else Ω S Z

theorem zeroDiag_def (Ω : ℂ → ℂ → ℂ) :
    zeroDiag Ω = fun S Z ↦ if S = Z then 0 else Ω S Z := by rfl

@[simp, grind =]
theorem zeroDiag_apply (Ω : ℂ → ℂ → ℂ) (S Z : ℂ) :
    zeroDiag Ω S Z = if S = Z then 0 else Ω S Z := by rfl

theorem zeroDiag_of_ne (Ω : ℂ → ℂ → ℂ) {S Z : ℂ} (h : S ≠ Z) : zeroDiag Ω S Z = Ω S Z := by
  rw [zeroDiag_apply, ite_eq_right h]

theorem zeroDiag_self (Ω : ℂ → ℂ → ℂ) (Z : ℂ) : zeroDiag Ω Z Z = 0 := by
  rw [zeroDiag_apply, ite_eq_left rfl]

theorem zeroDiag_div_sub (Ω : ℂ → ℂ → ℂ) (S Z : ℂ) :
    zeroDiag Ω S Z / (S - Z) = Ω S Z / (S - Z) := by
  by_cases h : S = Z
  · subst h; simp
  · rw [zeroDiag_of_ne Ω h]

theorem cauchyCircleIntegral_zeroDiag (Ω : ℂ → ℂ → ℂ) (Z : ℂ) :
    cauchyCircleIntegral (zeroDiag Ω) Z = cauchyCircleIntegral Ω Z := by
  simp_rw [cauchyCircleIntegral_apply, zeroDiag_div_sub]

theorem cauchyPV_zeroDiag (Ω : ℂ → ℂ → ℂ) (Z : ℂ) :
    cauchyPV (fun S ↦ zeroDiag Ω S Z) Z = cauchyPV (fun S ↦ Ω S Z) Z := by
  simp_rw [cauchyPV_def]
  congr 1; ext δ; simp_rw [truncCauchyIntegral_def, zeroDiag_div_sub]

theorem cauchyBoundaryPV_zeroDiag (Ω : ℂ → ℂ → ℂ) (Z : ℂ) :
    cauchyBoundaryPV (zeroDiag Ω) Z = cauchyBoundaryPV Ω Z := by
  simp_rw [cauchyBoundaryPV_apply, cauchyPV_zeroDiag]

theorem aestronglyMeasurable_zeroDiag_circleMap {Ω : ℂ → ℂ → ℂ} {Z : ℂ}
    (hΩ : AEStronglyMeasurable (fun θ ↦ Ω (circleMap 0 1 θ) Z) volume) :
    AEStronglyMeasurable (fun θ ↦ zeroDiag Ω (circleMap 0 1 θ) Z) volume := by
  refine hΩ.congr ?_
  have hae : ∀ᵐ θ ∂volume, circleMap 0 1 θ ∉ ({Z} : Set ℂ) :=
    ((Set.countable_singleton Z).preimage_circleMap 0 one_ne_zero).ae_notMem volume
  filter_upwards [hae] with θ hθ
  exact (zeroDiag_of_ne Ω fun h ↦ hθ (Set.mem_singleton_iff.mpr h)).symm

/-- Comparability of `∏ k, ‖S - X k‖ ^ (β k)` and `∏ k, (‖S - X k‖ + ‖Z - X k‖) ^ (β k)` when
`‖S - Z‖ ≤ mathcalR X Z / 8`. -/
theorem prod_rpow_comparable_near {m : ℕ} {X : Fin m → ℂ} {β : Fin m → ℝ}
    (hβ : ∀ k, β k ∈ Ioc (-1 : ℝ) 1) {S Z : ℂ} (hS : S ∉ cornerSet X) (hZ : Z ∉ cornerSet X)
    (hnear : ‖S - Z‖ ≤ mathcalR X Z / 8) :
    (∏ k, ‖S - X k‖ ^ (β k) ≤ (3 : ℝ) ^ m * ∏ k, (‖S - X k‖ + ‖Z - X k‖) ^ (β k)) ∧
      (∏ k, (‖S - X k‖ + ‖Z - X k‖) ^ (β k) ≤ (3 : ℝ) ^ m * ∏ k, ‖S - X k‖ ^ (β k)) := by
  have h1 : ∀ k : Fin m, ‖S - X k‖ ^ (β k) ≤ 3 * (‖S - X k‖ + ‖Z - X k‖) ^ (β k) ∧
      (‖S - X k‖ + ‖Z - X k‖) ^ (β k) ≤ 3 * ‖S - X k‖ ^ (β k) := fun k ↦ by
    have hSk_pos : 0 < ‖S - X k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hS ⟨k, h.symm⟩)
    have hZk_pos : 0 < ‖Z - X k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hZ ⟨k, h.symm⟩)
    have hRk : mathcalR X Z ≤ ‖Z - X k‖ := mathcalR_le_norm_sub X Z k
    have htri1 := norm_sub_le (S - X k) (S - Z)
    rw [show (S - X k) - (S - Z) = Z - X k by ring] at htri1
    have htri2 := norm_add_le (S - Z) (Z - X k)
    rw [show (S - Z) + (Z - X k) = S - X k by ring] at htri2
    have hSk_low : (7 / 8) * ‖Z - X k‖ ≤ ‖S - X k‖ := by linarith
    have hSk_up : ‖S - X k‖ ≤ (9 / 8) * ‖Z - X k‖ := by linarith
    exact ⟨rpow_le_const_mul_rpow hSk_pos (by positivity) (by norm_num) (hβ k) (by linarith)
        (by linarith),
      rpow_le_const_mul_rpow (by positivity) hSk_pos (by norm_num) (hβ k)
        (by linarith) (by linarith)⟩
  refine ⟨(prod_le_prod_nn' Finset.univ (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      fun k _ ↦ (h1 k).1).trans_eq
        (by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]),
    (prod_le_prod_nn' Finset.univ (fun _ _ ↦ Real.rpow_nonneg (by positivity) _)
      fun k _ ↦ (h1 k).2).trans_eq
        (by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin])⟩

/-- Two-point comparability between `∏ k, (‖S - X k‖ + ‖Z₀ - X k‖) ^ (β k)` and
`∏ k, (‖S - X k‖ + ‖Z - X k‖) ^ (β k)` under `2 * ‖Z - Z₀‖ ≤ ‖S - Z₀‖`. -/
theorem prod_rpow_comparable_two_point {m : ℕ} {X : Fin m → ℂ} {β : Fin m → ℝ}
    (hβ : ∀ k, β k ∈ Ioc (-1 : ℝ) 1) {S Z Z₀ : ℂ} (hS : S ∉ cornerSet X)
    (hZ₀ : Z₀ ∉ cornerSet X) (h2 : 2 * ‖Z - Z₀‖ ≤ ‖S - Z₀‖) :
    (∏ k, (‖S - X k‖ + ‖Z₀ - X k‖) ^ (β k) ≤
        (3 : ℝ) ^ m * ∏ k, (‖S - X k‖ + ‖Z - X k‖) ^ (β k)) ∧
      (∏ k, (‖S - X k‖ + ‖Z - X k‖) ^ (β k) ≤
        (3 : ℝ) ^ m * ∏ k, (‖S - X k‖ + ‖Z₀ - X k‖) ^ (β k)) := by
  have h1 : ∀ k : Fin m,
      (‖S - X k‖ + ‖Z₀ - X k‖) ^ (β k) ≤ 3 * (‖S - X k‖ + ‖Z - X k‖) ^ (β k) ∧
      (‖S - X k‖ + ‖Z - X k‖) ^ (β k) ≤ 3 * (‖S - X k‖ + ‖Z₀ - X k‖) ^ (β k) := fun k ↦ by
    have hSk_pos : 0 < ‖S - X k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hS ⟨k, h.symm⟩)
    have hZ₀k_pos : 0 < ‖Z₀ - X k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hZ₀ ⟨k, h.symm⟩)
    have hcomp := norm_sub_add_norm_sub_comparable (Xk := X k) h2
    have hsum1_pos : 0 < ‖S - X k‖ + ‖Z₀ - X k‖ := add_pos hSk_pos hZ₀k_pos
    have hsum2_pos : 0 < ‖S - X k‖ + ‖Z - X k‖ := add_pos_of_pos_of_nonneg hSk_pos (norm_nonneg _)
    exact ⟨rpow_le_const_mul_rpow hsum1_pos hsum2_pos (by norm_num) (hβ k) hcomp.2.1
        (by linarith [hcomp.2.2.1, hsum1_pos]),
      rpow_le_const_mul_rpow hsum2_pos hsum1_pos (by norm_num) (hβ k)
        (by linarith [hcomp.2.2.1, hsum1_pos]) hcomp.2.1⟩
  refine ⟨(prod_le_prod_nn' Finset.univ (fun _ _ ↦ Real.rpow_nonneg (by positivity) _)
      fun k _ ↦ (h1 k).1).trans_eq
        (by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]),
    (prod_le_prod_nn' Finset.univ (fun _ _ ↦ Real.rpow_nonneg (by positivity) _)
      fun k _ ↦ (h1 k).2).trans_eq
        (by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin])⟩

/-- Local bound `∏ k, ‖S - X k‖ ^ (-(γ k)) ≤ C / (mathcalR X Z₀) ^ (γ j)` for `S` in the half-disk
`closedDiskAt (sphere 0 1) (mathcalR X Z₀ / 2) Z₀`. -/
theorem prod_rpow_neg_local_le {m : ℕ} {X : Fin m → ℂ} {γ : Fin m → ℝ} {r₀ : ℝ}
    (hX_inj : Function.Injective X) (hr₀_lt : r₀ < mathcalR0 X / 4) (hγ_nn : ∀ k, 0 ≤ γ k) :
    ∃ C ≥ 0, ∀ j : Fin m, ∀ Z₀ ∈ closedDiskAt (sphere (0 : ℂ) 1) r₀ (X j) \ {X j},
      ∀ S ∈ closedDiskAt (sphere (0 : ℂ) 1) (mathcalR X Z₀ / 2) Z₀,
        ∏ k, ‖S - X k‖ ^ (-(γ k)) ≤ C / (mathcalR X Z₀) ^ (γ j) := by
  have hR₀_pos : 0 < mathcalR0 X := mathcalR0_pos hX_inj
  let K_other : ℝ := ∏ k : Fin m, max (((3 / 8 : ℝ) * mathcalR0 X) ^ (-(γ k))) 1
  let K_j : ℝ := ∏ k : Fin m, (2 : ℝ) ^ (γ k)
  have hK_nn : 0 ≤ K_other :=
    Finset.prod_nonneg fun _ _ ↦ zero_le_one.trans (le_max_right _ _)
  refine ⟨K_other * K_j, by positivity, fun j Z₀ hZ₀ S hS ↦ ?_⟩
  have hRZ₀ := mathcalR_eq_norm_sub_of_lt
    (show ‖Z₀ - X j‖ < mathcalR0 X / 2 by linarith [hZ₀.1.2, hr₀_lt, hR₀_pos])
  have hR_pos : 0 < mathcalR X Z₀ := hRZ₀.1 ▸ norm_pos_iff.mpr (sub_ne_zero.mpr hZ₀.2)
  have hSXj_low : (1 / 2) * mathcalR X Z₀ ≤ ‖S - X j‖ := by
    have htri := norm_add_le (Z₀ - S) (S - X j)
    rw [show (Z₀ - S) + (S - X j) = Z₀ - X j by ring, norm_sub_rev Z₀ S, ← hRZ₀.1] at htri
    linarith [hS.2]
  have haj : ‖S - X j‖ ^ (-(γ j)) ≤ 2 ^ (γ j) / (mathcalR X Z₀) ^ (γ j) := by
    have heq : ((1 / 2 : ℝ) * mathcalR X Z₀) ^ (-(γ j)) = 2 ^ (γ j) / (mathcalR X Z₀) ^ (γ j) := by
      rw [Real.mul_rpow (by norm_num) hR_pos.le, one_div, Real.inv_rpow zero_le_two,
        Real.rpow_neg zero_le_two, inv_inv, Real.rpow_neg hR_pos.le, div_eq_mul_inv]
    exact (Real.rpow_le_rpow_of_nonpos (by positivity) hSXj_low (neg_nonpos.mpr (hγ_nn j))).trans_eq
      heq
  have hother : ∏ k ∈ Finset.univ.erase j, ‖S - X k‖ ^ (-(γ k)) ≤ K_other := by
    have hpt : ∏ k ∈ Finset.univ.erase j, ‖S - X k‖ ^ (-(γ k)) ≤
        ∏ k ∈ Finset.univ.erase j, max (((3 / 8 : ℝ) * mathcalR0 X) ^ (-(γ k))) 1 :=
      prod_le_prod_nn' (Finset.univ.erase j)
        (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun k hk ↦ by
          have htri := norm_add_le (Z₀ - S) (S - X k)
          rw [show (Z₀ - S) + (S - X k) = Z₀ - X k by ring, norm_sub_rev Z₀ S] at htri
          have h1 := hRZ₀.2 k (Finset.mem_erase.mp hk).1
          have h2 : mathcalR X Z₀ < mathcalR0 X / 4 := by
            rw [hRZ₀.1]; exact lt_of_le_of_lt hZ₀.1.2 hr₀_lt
          exact (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hS.2])
            (neg_nonpos.mpr (hγ_nn k))).trans (le_max_left _ _)
    refine hpt.trans ?_
    dsimp only [K_other]
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j)]
    exact le_mul_of_one_le_right
      (Finset.prod_nonneg fun _ _ ↦ zero_le_one.trans (le_max_right _ _)) (le_max_right _ _)
  have h2j_le : (2 : ℝ) ^ (γ j) ≤ K_j := by
    dsimp only [K_j]; rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j)]
    have hprod_ge1 : (1 : ℝ) ≤ ∏ k ∈ Finset.univ.erase j, (2 : ℝ) ^ (γ k) := by
      simpa using prod_le_prod_nn' (Finset.univ.erase j) (fun _ _ ↦ zero_le_one)
        (fun k _ ↦ Real.one_le_rpow one_le_two (hγ_nn k))
    exact le_mul_of_one_le_left (Real.rpow_nonneg zero_le_two _) hprod_ge1
  rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ ‖S - X k‖ ^ (-(γ k))) (Finset.mem_univ j)]
  calc ‖S - X j‖ ^ (-(γ j)) * ∏ k ∈ Finset.univ.erase j, ‖S - X k‖ ^ (-(γ k))
      ≤ (2 ^ (γ j) / (mathcalR X Z₀) ^ (γ j)) * K_other :=
        mul_le_mul haj hother (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (by positivity)
    _ ≤ (K_j / (mathcalR X Z₀) ^ (γ j)) * K_other :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h2j_le (by positivity)) hK_nn
    _ = (K_other * K_j) / (mathcalR X Z₀) ^ (γ j) := by ring

end Helpers

/-! ### Section 2: Corner-Weighted Lower Bound on `‖σ'Γ S‖` -/

section CircleDerivLowerBound

/-- Corner-weighted lower bound `C * ∏ k, ‖S - X k‖ ^ (β k) ≤ ‖σ'Γ S‖` obtained by passing
to the tangential circle limit in `exists_lower_bound_conformalQuot`. -/
theorem exists_lower_bound_circle_deriv {m : ℕ} {X : Fin m → ℂ} {σ σ'Γ : ℂ → ℂ}
    {β : Fin m → ℝ} {r₀ c₂ : ℝ}
    (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1)
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1))
    (hσ_diff : DifferentiableOn ℂ σ (ball (0 : ℂ) 1))
    (hσ_inj : Set.InjOn σ (closedBall (0 : ℂ) 1))
    (hσ'Γ_deriv : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      HasDerivWithinAt σ (σ'Γ T) (sphere (0 : ℂ) 1 \ cornerSet X) T)
    (hσ'Γ_cont : ContinuousOn σ'Γ (sphere (0 : ℂ) 1 \ cornerSet X))
    (hσ'Γ_ne : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, σ'Γ T ≠ 0)
    (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < mathcalR0 X / 4) (hc₂ : 0 < c₂)
    (h_loc_low : ∀ j : Fin m, ∀ Z ∈ closedDiskAt (closedBall (0 : ℂ) 1) r₀ (X j) \ cornerSet X,
      ∀ S ∈ closedDiskAt (sphere (0 : ℂ) 1) (2 * r₀) (X j) \ cornerSet X, S ≠ Z →
        c₂ * (‖S - X j‖ + ‖Z - X j‖) ^ (β j) ≤ ‖conformalQuot σ S Z‖) :
    ∃ C > 0, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, C * ∏ k, ‖S - X k‖ ^ (β k) ≤ ‖σ'Γ S‖ := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_lower_bound_conformalQuot hX hσ_cont hσ_diff hσ_inj
    hσ'Γ_deriv hσ'Γ_cont hσ'Γ_ne hr₀_pos hr₀_lt hc₂ h_loc_low
  let K₂ : ℝ := ∏ k : Fin m, (2 : ℝ) ^ (β k)
  have hK₂_pos : 0 < K₂ := Finset.prod_pos fun _ _ ↦ Real.rpow_pos_of_pos two_pos _
  refine ⟨C₀ * K₂, mul_pos hC₀_pos hK₂_pos, fun S hS ↦ ?_⟩
  let θ₀ : ℝ := S.arg
  have hθ₀ : circleMap 0 1 θ₀ = S := by
    simpa [circleMap_zero, mem_sphere_zero_iff_norm.mp hS.1] using
      Complex.norm_mul_exp_arg_mul_I S
  let T : ℝ → ℂ := fun t ↦ circleMap 0 1 (θ₀ + t)
  have hT_cont : Continuous T :=
    (continuous_circleMap 0 1).comp (continuous_const.add continuous_id)
  have hT_lim : Tendsto T (𝓝[>] (0 : ℝ)) (𝓝 S) := by
    rw [← hθ₀]; simpa [T] using (hT_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have h_open : IsOpen (cornerSet X)ᶜ := (Set.finite_range X).isClosed.isOpen_compl
  have hT_not_corner : ∀ᶠ t in 𝓝[>] (0 : ℝ), T t ∉ cornerSet X :=
    hT_lim (h_open.mem_nhds hS.2)
  have hT_ne : ∀ᶠ t in 𝓝[>] (0 : ℝ), T t ≠ S := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht heq
    have hS_ne : S ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hS.1]; norm_num)
    have h1 : Complex.exp ((t : ℂ) * Complex.I) = 1 := by
      have hfac : T t = S * Complex.exp ((t : ℂ) * Complex.I) := by
        simp only [T, ← hθ₀, circleMap_zero, Complex.ofReal_one, one_mul, Complex.ofReal_add,
          add_mul, Complex.exp_add]
      rw [hfac] at heq
      exact mul_left_cancel₀ hS_ne (heq.trans (mul_one S).symm)
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat] at him
    have hk_eq : t = (k : ℝ) * (2 * Real.pi) := by simpa [mul_assoc, mul_comm] using him
    have hlt_pos : (0 : ℝ) < (k : ℝ) * (2 * Real.pi) := hk_eq ▸ ht.1
    have hk_pos : (0 : ℤ) < k := by
      exact_mod_cast (mul_pos_iff_of_pos_right Real.two_pi_pos).mp hlt_pos
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    linarith [ht.2, Real.two_le_pi, mul_le_mul_of_nonneg_right hk1 Real.two_pi_pos.le]
  have hT_in : Tendsto T (𝓝[>] (0 : ℝ)) (𝓝[(sphere (0 : ℂ) 1 \ cornerSet X) \ {S}] S) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hT_lim
      (by filter_upwards [hT_not_corner, hT_ne] with t htc htn
          exact ⟨⟨circleMap_mem_sphere 0 zero_le_one _, htc⟩, htn⟩)
  have hderiv : Tendsto (slope σ S) (𝓝[(sphere (0 : ℂ) 1 \ cornerSet X) \ {S}] S) (𝓝 (σ'Γ S)) :=
    hasDerivWithinAt_iff_tendsto_slope.mp (hσ'Γ_deriv S hS)
  have hlim_rhs : Tendsto (fun t : ℝ ↦ ‖conformalQuot σ (T t) S‖) (𝓝[>] 0) (𝓝 ‖σ'Γ S‖) := by
    refine ((hderiv.comp hT_in).norm).congr' ?_
    filter_upwards [hT_ne] with t htn
    rw [Function.comp_apply, slope_def_field, conformalQuot_apply]
  have hlim_prod : Tendsto (fun t : ℝ ↦ ∏ k, (‖T t - X k‖ + ‖S - X k‖) ^ (β k)) (𝓝[>] 0)
      (𝓝 (∏ k, (2 * ‖S - X k‖) ^ (β k))) := by
    refine tendsto_finsetProd Finset.univ fun k _ ↦ ?_
    have hpos : 0 < 2 * ‖S - X k‖ :=
      mul_pos two_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hS.2 ⟨k, h.symm⟩))
    have hsum : Tendsto (fun t : ℝ ↦ ‖T t - X k‖ + ‖S - X k‖) (𝓝[>] 0) (𝓝 (2 * ‖S - X k‖)) := by
      simpa only [two_mul] using ((hT_lim.sub tendsto_const_nhds).norm).add tendsto_const_nhds
    exact Tendsto.rpow hsum tendsto_const_nhds (Or.inl hpos.ne')
  have hle := le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hlim_prod) hlim_rhs (by
    filter_upwards [hT_not_corner, hT_ne] with t htc htn
    exact hC₀ S ⟨sphere_subset_closedBall hS.1, hS.2⟩ (T t)
      ⟨circleMap_mem_sphere 0 zero_le_one _, htc⟩ htn)
  have hprod_eq : (∏ k, (2 * ‖S - X k‖) ^ (β k)) = K₂ * ∏ k, ‖S - X k‖ ^ (β k) := by
    dsimp only [K₂]; rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦
      Real.mul_rpow zero_le_two (norm_nonneg (S - X k))
  rw [hprod_eq, ← mul_assoc] at hle; exact hle

end CircleDerivLowerBound

/-! ### Section 3: Pointwise, Global, and Local Lemma 10 Bounds for `kernelOmega1` -/

section KernelOmega1Bounds

private lemma raw_kernelOmega1_pt {m : ℕ} {X : Fin m → ℂ} {ψ : ℂ → ℝ} {σ σ'Γ : ℂ → ℂ}
    {β γ : Fin m → ℝ} {c_ψ C_low C₈ : ℝ} (hc_ψ : 0 ≤ c_ψ) (hC_low : 0 < C_low) (hC₈ : 0 ≤ C₈)
    {r₀ : ℝ} {ω₁ ω₁' : ℝ → ℝ}
    {S Z : ℂ} (hS : S ∈ sphere (0 : ℂ) 1 \ cornerSet X)
    (hψ : |ψ S| ≤ c_ψ * ∏ k, ‖S - X k‖ ^ (-(γ k)))
    (hlow : C_low * ∏ k, (‖S - X k‖ + ‖Z - X k‖) ^ (β k) ≤ ‖conformalQuot σ S Z‖)
    (hsub : ‖σ'Γ S - conformalQuot σ S Z‖ ≤ C₈ * min (cornerModulus X r₀ ω₁ ω₁' Z ‖S - Z‖ /
      cornerModulus X r₀ ω₁ ω₁' Z (mathcalR X Z / 2)) 1 *
        (∏ k, ‖S - X k‖ ^ (β k) + ∏ k, (‖S - X k‖ + ‖Z - X k‖) ^ (β k)))
    (hK_nn : 0 ≤ min (cornerModulus X r₀ ω₁ ω₁' Z ‖S - Z‖ /
      cornerModulus X r₀ ω₁ ω₁' Z (mathcalR X Z / 2)) 1) :
    ‖kernelOmega1 ψ σ σ'Γ S Z‖ ≤ (c_ψ * C₈ / C_low) *
      min (cornerModulus X r₀ ω₁ ω₁' Z ‖S - Z‖ /
        cornerModulus X r₀ ω₁ ω₁' Z (mathcalR X Z / 2)) 1 *
      ((∏ k, ‖S - X k‖ ^ (-(γ k))) *
        (1 + ∏ k, (‖S - X k‖ / (‖S - X k‖ + ‖Z - X k‖)) ^ (β k))) := by
  let P_S := ∏ k, ‖S - X k‖ ^ (β k); let P_SZ := ∏ k, (‖S - X k‖ + ‖Z - X k‖) ^ (β k)
  let K_min := min (cornerModulus X r₀ ω₁ ω₁' Z ‖S - Z‖ /
    cornerModulus X r₀ ω₁ ω₁' Z (mathcalR X Z / 2)) 1
  have hPSZ_pos : 0 < P_SZ := Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos
    (add_pos_of_pos_of_nonneg (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hS.2 ⟨k, h.symm⟩))
      (norm_nonneg _)) _
  have hd_pos : 0 < ‖conformalQuot σ S Z‖ := lt_of_lt_of_le (mul_pos hC_low hPSZ_pos) hlow
  have hd_ne : conformalQuot σ S Z ≠ 0 := norm_ne_zero_iff.mp hd_pos.ne'
  have hrat_eq : P_S / P_SZ = ∏ k, (‖S - X k‖ / (‖S - X k‖ + ‖Z - X k‖)) ^ (β k) := by
    dsimp only [P_S, P_SZ]; rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun k _ ↦
      (Real.div_rpow (norm_nonneg _) (by positivity) (β k)).symm
  rw [kernelOmega1_apply, show σ'Γ S / conformalQuot σ S Z - 1 =
      (σ'Γ S - conformalQuot σ S Z) / conformalQuot σ S Z by field_simp [hd_ne],
    norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div]
  have hquot : ‖σ'Γ S - conformalQuot σ S Z‖ / ‖conformalQuot σ S Z‖ ≤
      (C₈ / C_low) * K_min * (1 + P_S / P_SZ) := by
    calc ‖σ'Γ S - conformalQuot σ S Z‖ / ‖conformalQuot σ S Z‖
        ≤ (C₈ * K_min * (P_S + P_SZ)) / (C_low * P_SZ) :=
          div_le_div₀ (mul_nonneg (mul_nonneg hC₈ hK_nn) (by positivity)) hsub
            (mul_pos hC_low hPSZ_pos) hlow
      _ = (C₈ / C_low) * K_min * (1 + P_S / P_SZ) := by
          field_simp [hC_low.ne', hPSZ_pos.ne']; ring
  rw [hrat_eq] at hquot
  exact (mul_le_mul hψ hquot (by positivity) (by positivity)).trans_eq (by ring)

private lemma raw_kernelOmega1_diff {m : ℕ} {X : Fin m → ℂ} {ψ : ℂ → ℝ} {σ σ'Γ : ℂ → ℂ}
    {β γ : Fin m → ℝ} {c_ψ c₁_nn C_low C₉ : ℝ} (hc_ψ : 0 ≤ c_ψ) (hc₁ : 0 ≤ c₁_nn)
    (hC_low : 0 < C_low) (hC₉ : 0 ≤ C₉) {r₀ : ℝ} {ω₁ ω₁' : ℝ → ℝ}
    {S Z Z₀ : ℂ} (hS : S ∈ sphere (0 : ℂ) 1 \ cornerSet X)
    (hZ₀ : Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X)
    (hβ : ∀ k, β k ∈ Ioc (-1 : ℝ) 1) (h2 : 2 * ‖Z - Z₀‖ ≤ ‖S - Z₀‖)
    (hψ : |ψ S| ≤ c_ψ * ∏ k, ‖S - X k‖ ^ (-(γ k)))
    (hσ' : ‖σ'Γ S‖ ≤ c₁_nn * ∏ k, ‖S - X k‖ ^ (β k))
    (hlowZ : C_low * ∏ k, (‖S - X k‖ + ‖Z - X k‖) ^ (β k) ≤ ‖conformalQuot σ S Z‖)
    (hlowZ₀ : C_low * ∏ k, (‖S - X k‖ + ‖Z₀ - X k‖) ^ (β k) ≤ ‖conformalQuot σ S Z₀‖)
    (hdiff : ‖conformalQuot σ S Z - conformalQuot σ S Z₀‖ ≤
      C₉ * (‖Z - Z₀‖ / ‖S - Z₀‖) * min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S - Z₀‖ /
        cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1 *
        (∏ k, (‖S - X k‖ + ‖Z₀ - X k‖) ^ (β k) + ∏ k, (‖Z - X k‖ + ‖Z₀ - X k‖) ^ (β k)))
    (hK_nn : 0 ≤ min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S - Z₀‖ /
      cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1) :
    ‖kernelOmega1 ψ σ σ'Γ S Z - kernelOmega1 ψ σ σ'Γ S Z₀‖ ≤
      (c_ψ * c₁_nn * (3 : ℝ) ^ m * C₉ / C_low ^ 2) * (‖Z - Z₀‖ / ‖S - Z₀‖) *
        min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S - Z₀‖ /
          cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1 *
        ((∏ k, ‖S - X k‖ ^ (-(γ k))) *
          (∏ k, (‖S - X k‖ / (‖S - X k‖ + ‖Z - X k‖)) ^ (β k)) *
          (1 + ∏ k, ((‖Z - X k‖ + ‖Z₀ - X k‖) / (‖S - X k‖ + ‖Z₀ - X k‖)) ^ (β k))) := by
  let P_S := ∏ k, ‖S - X k‖ ^ (β k); let P_SZ := ∏ k, (‖S - X k‖ + ‖Z - X k‖) ^ (β k)
  let P_SZ₀ := ∏ k, (‖S - X k‖ + ‖Z₀ - X k‖) ^ (β k)
  let P_ZZ₀ := ∏ k, (‖Z - X k‖ + ‖Z₀ - X k‖) ^ (β k)
  let K_min := min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S - Z₀‖ /
    cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1
  have hPSZ_pos : 0 < P_SZ := Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos
    (add_pos_of_pos_of_nonneg (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hS.2 ⟨k, h.symm⟩))
      (norm_nonneg _)) _
  have hPSZ₀_pos : 0 < P_SZ₀ := Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos
    (add_pos_of_pos_of_nonneg (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hS.2 ⟨k, h.symm⟩))
      (norm_nonneg _)) _
  have hdZ_ne : conformalQuot σ S Z ≠ 0 :=
    norm_ne_zero_iff.mp (lt_of_lt_of_le (mul_pos hC_low hPSZ_pos) hlowZ).ne'
  have hdZ₀_ne : conformalQuot σ S Z₀ ≠ 0 :=
    norm_ne_zero_iff.mp (lt_of_lt_of_le (mul_pos hC_low hPSZ₀_pos) hlowZ₀).ne'
  have hcmp := (prod_rpow_comparable_two_point hβ hS.2 hZ₀.2 h2).2
  have halg : kernelOmega1 ψ σ σ'Γ S Z - kernelOmega1 ψ σ σ'Γ S Z₀ =
      (ψ S : ℂ) * σ'Γ S * ((conformalQuot σ S Z₀ - conformalQuot σ S Z) /
        (conformalQuot σ S Z * conformalQuot σ S Z₀)) := by
    simp only [kernelOmega1_apply]; field_simp [hdZ_ne, hdZ₀_ne]; ring
  rw [halg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div, norm_mul,
    norm_sub_rev (conformalQuot σ S Z₀)]
  have hrat1 : P_S / P_SZ = ∏ k, (‖S - X k‖ / (‖S - X k‖ + ‖Z - X k‖)) ^ (β k) := by
    dsimp only [P_S, P_SZ]; rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun k _ ↦
      (Real.div_rpow (norm_nonneg _) (by positivity) (β k)).symm
  have hrat2 : P_ZZ₀ / P_SZ₀ =
      ∏ k, ((‖Z - X k‖ + ‖Z₀ - X k‖) / (‖S - X k‖ + ‖Z₀ - X k‖)) ^ (β k) := by
    dsimp only [P_ZZ₀, P_SZ₀]; rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun k _ ↦
      (Real.div_rpow (by positivity) (by positivity) (β k)).symm
  have hquot : ‖σ'Γ S‖ * (‖conformalQuot σ S Z - conformalQuot σ S Z₀‖ /
      (‖conformalQuot σ S Z‖ * ‖conformalQuot σ S Z₀‖)) ≤
      (c₁_nn * (3 : ℝ) ^ m * C₉ / C_low ^ 2) * (‖Z - Z₀‖ / ‖S - Z₀‖) * K_min *
        ((P_S / P_SZ) * (1 + P_ZZ₀ / P_SZ₀)) := by
    have hnum_le : ‖σ'Γ S‖ * ‖conformalQuot σ S Z - conformalQuot σ S Z₀‖ ≤
        (c₁_nn * P_S) * (C₉ * (‖Z - Z₀‖ / ‖S - Z₀‖) * K_min * (P_SZ₀ + P_ZZ₀)) :=
      mul_le_mul hσ' hdiff (norm_nonneg _) (by positivity)
    calc ‖σ'Γ S‖ * (‖conformalQuot σ S Z - conformalQuot σ S Z₀‖ /
          (‖conformalQuot σ S Z‖ * ‖conformalQuot σ S Z₀‖))
        = (‖σ'Γ S‖ * ‖conformalQuot σ S Z - conformalQuot σ S Z₀‖) /
            (‖conformalQuot σ S Z‖ * ‖conformalQuot σ S Z₀‖) := by ring
      _ ≤ ((c₁_nn * P_S) * (C₉ * (‖Z - Z₀‖ / ‖S - Z₀‖) * K_min * (P_SZ₀ + P_ZZ₀))) /
            ((C_low * P_SZ) * (C_low * P_SZ₀)) :=
          div_le_div₀ (by positivity) hnum_le (by positivity)
            (mul_le_mul hlowZ hlowZ₀ (mul_pos hC_low hPSZ₀_pos).le (norm_nonneg _))
      _ ≤ (c₁_nn * (3 : ℝ) ^ m * C₉ / C_low ^ 2) * (‖Z - Z₀‖ / ‖S - Z₀‖) * K_min *
            ((P_S / P_SZ) * (1 + P_ZZ₀ / P_SZ₀)) := by
          have h1 : (c₁_nn * P_S) * (C₉ * (‖Z - Z₀‖ / ‖S - Z₀‖) * K_min * (P_SZ₀ + P_ZZ₀)) /
              ((C_low * P_SZ) * (C_low * P_SZ₀)) =
              (c₁_nn * C₉ / C_low ^ 2) * (‖Z - Z₀‖ / ‖S - Z₀‖) * K_min *
                ((P_S / P_SZ) * (1 + P_ZZ₀ / P_SZ₀)) := by
            field_simp [hC_low.ne', hPSZ_pos.ne', hPSZ₀_pos.ne']
          rw [h1]
          have hpow : (1 : ℝ) ≤ (3 : ℝ) ^ m := one_le_pow₀ (by norm_num)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
              (le_mul_of_one_le_right hc₁ hpow) hC₉) (sq_nonneg _)) (by positivity)) hK_nn)
            (by positivity)
  rw [hrat1, hrat2] at hquot
  calc |ψ S| * ‖σ'Γ S‖ * (‖conformalQuot σ S Z - conformalQuot σ S Z₀‖ /
        (‖conformalQuot σ S Z‖ * ‖conformalQuot σ S Z₀‖))
      = |ψ S| * (‖σ'Γ S‖ * (‖conformalQuot σ S Z - conformalQuot σ S Z₀‖ /
          (‖conformalQuot σ S Z‖ * ‖conformalQuot σ S Z₀‖))) := by ring
    _ ≤ (c_ψ * ∏ k, ‖S - X k‖ ^ (-(γ k))) *
          ((c₁_nn * (3 : ℝ) ^ m * C₉ / C_low ^ 2) * (‖Z - Z₀‖ / ‖S - Z₀‖) * K_min *
            ((∏ k, (‖S - X k‖ / (‖S - X k‖ + ‖Z - X k‖)) ^ (β k)) *
              (1 + ∏ k, ((‖Z - X k‖ + ‖Z₀ - X k‖) / (‖S - X k‖ + ‖Z₀ - X k‖)) ^ (β k)))) :=
        mul_le_mul hψ hquot (by positivity) (by positivity)
    _ = _ := by ring

/-- Global modulus and two-point difference bounds for `kernelOmega1` in Lemma 10 part 1
(`\`label{BikhIntToInequaliS}`). -/
theorem exists_bound_kernelOmega1_global {m : ℕ} {X : Fin m → ℂ} {σ σ'Γ : ℂ → ℂ}
    {β γ : Fin m → ℝ} {r₀ c₁ c₂ c_ψ β_top β₀ : ℝ} {ω₁ ω₁' : ℝ → ℝ} {ψ : ℂ → ℝ}
    (hm : 0 < m) (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) (hX_inj : Function.Injective X)
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1))
    (hσ_diff : DifferentiableOn ℂ σ (ball (0 : ℂ) 1))
    (hσ_inj : Set.InjOn σ (closedBall (0 : ℂ) 1))
    (hσ'Γ_deriv : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      HasDerivWithinAt σ (σ'Γ T) (sphere (0 : ℂ) 1 \ cornerSet X) T)
    (hσ'Γ_cont : ContinuousOn σ'Γ (sphere (0 : ℂ) 1 \ cornerSet X))
    (hσ'Γ_ne : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, σ'Γ T ≠ 0)
    (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < mathcalR0 X / 4) (hβ : ∀ j, β j ∈ Ioc (-1 : ℝ) 1)
    (h_deriv_bound : ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X,
      ‖Complex.derivExt σ σ'Γ Z‖ ≤ c₁ * ∏ j, ‖Z - X j‖ ^ (β j))
    (hc₂ : 0 < c₂)
    (h_loc_low : ∀ j : Fin m, ∀ Z ∈ closedDiskAt (closedBall (0 : ℂ) 1) r₀ (X j) \ cornerSet X,
      ∀ S ∈ closedDiskAt (sphere (0 : ℂ) 1) (2 * r₀) (X j) \ cornerSet X, S ≠ Z →
        c₂ * (‖S - X j‖ + ‖Z - X j‖) ^ (β j) ≤ ‖conformalQuot σ S Z‖)
    (hω₁_pos : ∀ η > 0, 0 < ω₁ η) (hω₁_mono : MonotoneOn ω₁ (Ioi 0))
    (hω₁_sub : IsSubadditiveOnPos ω₁) (hω₁'_pos : ∀ η > 0, 0 < ω₁' η)
    (hω₁'_mono : MonotoneOn ω₁' (Ioi 0)) (hω₁'_sub : IsSubadditiveOnPos ω₁')
    (h_mod_near : NearModBound X σ σ'Γ β r₀ c₁ ω₁')
    (h_mod_far : FarModBound X σ σ'Γ β r₀ c₁ ω₁)
    (hγ_nn : ∀ k, 0 ≤ γ k) (hβ_top : ∀ k, γ k + max 0 (-β k) ≤ β_top)
    (hβ₀ : ∀ k, max 0 (-β k) ≤ β₀)
    (hψ_bd : ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, |ψ S| ≤ c_ψ * ∏ k, ‖S - X k‖ ^ (-(γ k))) :
    ∃ C ≥ 0,
      (∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, S ≠ Z →
        ‖kernelOmega1 ψ σ σ'Γ S Z‖ ≤ (C / (mathcalR X S) ^ β_top) *
          min (cornerModulus X r₀ ω₁ ω₁' Z ‖S - Z‖ /
            cornerModulus X r₀ ω₁ ω₁' Z (mathcalR X Z / 2)) 1) ∧
      (∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
        ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
        2 * ‖Z - Z₀‖ ≤ ‖S - Z₀‖ → S ≠ Z₀ →
        ‖kernelOmega1 ψ σ σ'Γ S Z - kernelOmega1 ψ σ σ'Γ S Z₀‖ ≤
          (C / ((mathcalR X S) ^ β_top * (mathcalR X Z₀) ^ β₀)) *
            min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S - Z₀‖ /
              cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1 *
            (‖Z - Z₀‖ / ‖S - Z₀‖)) := by
  have hc_ψ : 0 ≤ max c_ψ 0 := le_max_right _ _
  have hc₁ : 0 ≤ max c₁ 0 := le_max_right _ _
  obtain ⟨C_low, hC_low, hlow⟩ := exists_lower_bound_conformalQuot hX hσ_cont hσ_diff hσ_inj
    hσ'Γ_deriv hσ'Γ_cont hσ'Γ_ne hr₀_pos hr₀_lt hc₂ h_loc_low
  obtain ⟨C₈, hC₈, hsub⟩ := exists_upper_bound_deriv_sub_conformalQuot hm hX hX_inj hσ_cont hσ_diff
    hσ'Γ_deriv hσ'Γ_cont hr₀_pos hβ h_deriv_bound hω₁_pos hω₁_mono hω₁_sub hω₁'_pos hω₁'_mono
    hω₁'_sub h_mod_near h_mod_far
  obtain ⟨C₉, hC₉, hdiff⟩ := exists_upper_bound_diff_conformalQuot hm hX hX_inj hσ_cont hσ_diff
    hσ'Γ_deriv hσ'Γ_cont hr₀_pos hβ h_deriv_bound hω₁_pos hω₁_mono hω₁_sub hω₁'_pos hω₁'_mono
    hω₁'_sub h_mod_near h_mod_far
  obtain ⟨C_q, hCq_nn, hCq⟩ := prod_rpow_quot_global_le hm hX hX_inj hγ_nn hβ_top
  obtain ⟨C_d, hCd_nn, hCd⟩ := prod_rpow_diff_global_le hm hX hX_inj hγ_nn hβ_top hβ₀
  let A₁ := max c_ψ 0 * C₈ / C_low * C_q
  let A₂ := max c_ψ 0 * max c₁ 0 * (3 : ℝ) ^ m * C₉ / C_low ^ 2 * C_d
  have hω₁_p : OmegaProps ω₁ := ⟨hω₁_pos, hω₁_mono, hω₁_sub⟩
  have hω₁'_p : OmegaProps ω₁' := ⟨hω₁'_pos, hω₁'_mono, hω₁'_sub⟩
  refine ⟨max A₁ A₂, by positivity, fun Z hZ S hS hSZ ↦ ?_, fun Z₀ hZ₀ Z hZ S hS h2 hSZ₀ ↦ ?_⟩
  · have hcm := cornerModulus_props X r₀ hω₁_p hω₁'_p Z
    let K_min := min (cornerModulus X r₀ ω₁ ω₁' Z ‖S - Z‖ /
      cornerModulus X r₀ ω₁ ω₁' Z (mathcalR X Z / 2)) 1
    have hK_nn : 0 ≤ K_min :=
      le_min (div_nonneg (hcm.1 _ (norm_pos_iff.mpr (sub_ne_zero.mpr hSZ))).le
        (hcm.1 _ (half_pos ((mathcalR_pos_iff hm Z).mpr hZ.2))).le) zero_le_one
    have hψ' : |ψ S| ≤ max c_ψ 0 * ∏ k, ‖S - X k‖ ^ (-(γ k)) :=
      (hψ_bd S hS).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
    have hsub' := hsub Z hZ S hS hSZ; rw [Complex.derivExt_of_mem_sphere hS.1] at hsub'
    have hraw := raw_kernelOmega1_pt hc_ψ hC_low hC₈.le hS hψ' (hlow Z hZ S hS hSZ) hsub' hK_nn
    have hpr := hCq S hS Z hZ.1
    have hR_nn : 0 ≤ (mathcalR X S) ^ β_top := Real.rpow_nonneg (mathcalR_nonneg X S) _
    calc ‖kernelOmega1 ψ σ σ'Γ S Z‖
        ≤ (max c_ψ 0 * C₈ / C_low) * K_min * (C_q / (mathcalR X S) ^ β_top) :=
          hraw.trans (mul_le_mul_of_nonneg_left hpr (by positivity))
      _ = (A₁ / (mathcalR X S) ^ β_top) * K_min := by dsimp [A₁]; ring
      _ ≤ (max A₁ A₂ / (mathcalR X S) ^ β_top) * K_min :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (le_max_left A₁ A₂) hR_nn) hK_nn
  · have hcm := cornerModulus_props X r₀ hω₁_p hω₁'_p Z₀
    let K_min := min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S - Z₀‖ /
      cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1
    have hK_nn : 0 ≤ K_min :=
      le_min (div_nonneg (hcm.1 _ (norm_pos_iff.mpr (sub_ne_zero.mpr hSZ₀))).le
        (hcm.1 _ (half_pos ((mathcalR_pos_iff hm Z₀).mpr hZ₀.2))).le) zero_le_one
    have hψ' : |ψ S| ≤ max c_ψ 0 * ∏ k, ‖S - X k‖ ^ (-(γ k)) :=
      (hψ_bd S hS).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
    have hσ' : ‖σ'Γ S‖ ≤ max c₁ 0 * ∏ k, ‖S - X k‖ ^ (β k) := by
      have h1 := h_deriv_bound S ⟨sphere_subset_closedBall hS.1, hS.2⟩
      rw [Complex.derivExt_of_mem_sphere hS.1] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
    have hSZ : S ≠ Z := sub_ne_zero.mp (norm_pos_iff.mp (by
      have := norm_add_le (S - Z) (Z - Z₀); rw [show (S - Z) + (Z - Z₀) = S - Z₀ by ring] at this
      have : 0 < ‖S - Z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hSZ₀); linarith))
    have hraw := raw_kernelOmega1_diff hc_ψ hc₁ hC_low hC₉.le hS hZ₀ hβ h2 hψ' hσ'
      (hlow Z hZ S hS hSZ) (hlow Z₀ ⟨sphere_subset_closedBall hZ₀.1, hZ₀.2⟩ S hS hSZ₀)
      (hdiff Z₀ hZ₀ Z hZ S hS h2 hSZ₀) hK_nn
    have hpr := hCd S hS Z₀ hZ₀ Z hZ.1 h2
    have hR_nn : 0 ≤ (mathcalR X S) ^ β_top * (mathcalR X Z₀) ^ β₀ :=
      mul_nonneg (Real.rpow_nonneg (mathcalR_nonneg X S) _)
        (Real.rpow_nonneg (mathcalR_nonneg X Z₀) _)
    calc ‖kernelOmega1 ψ σ σ'Γ S Z - kernelOmega1 ψ σ σ'Γ S Z₀‖
        ≤ (max c_ψ 0 * max c₁ 0 * (3 : ℝ) ^ m * C₉ / C_low ^ 2) * (‖Z - Z₀‖ / ‖S - Z₀‖) *
            K_min * (C_d / ((mathcalR X S) ^ β_top * (mathcalR X Z₀) ^ β₀)) :=
          hraw.trans (mul_le_mul_of_nonneg_left hpr (by positivity))
      _ = (A₂ / ((mathcalR X S) ^ β_top * (mathcalR X Z₀) ^ β₀)) * K_min *
            (‖Z - Z₀‖ / ‖S - Z₀‖) := by dsimp [A₂]; ring
      _ ≤ (max A₁ A₂ / ((mathcalR X S) ^ β_top * (mathcalR X Z₀) ^ β₀)) * K_min *
            (‖Z - Z₀‖ / ‖S - Z₀‖) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (le_max_right A₁ A₂) hR_nn) hK_nn)
            (div_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Local corner modulus and two-point difference bounds for `kernelOmega1` in Lemma 10 part 2. -/
theorem exists_bound_kernelOmega1_local {m : ℕ} {X : Fin m → ℂ} {σ σ'Γ : ℂ → ℂ}
    {β γ : Fin m → ℝ} {r₀ c₁ c₂ c_ψ : ℝ} {ω₁ ω₁' : ℝ → ℝ} {ψ : ℂ → ℝ}
    (hm : 0 < m) (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) (hX_inj : Function.Injective X)
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1))
    (hσ_diff : DifferentiableOn ℂ σ (ball (0 : ℂ) 1))
    (hσ_inj : Set.InjOn σ (closedBall (0 : ℂ) 1))
    (hσ'Γ_deriv : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      HasDerivWithinAt σ (σ'Γ T) (sphere (0 : ℂ) 1 \ cornerSet X) T)
    (hσ'Γ_cont : ContinuousOn σ'Γ (sphere (0 : ℂ) 1 \ cornerSet X))
    (hσ'Γ_ne : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, σ'Γ T ≠ 0)
    (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < mathcalR0 X / 4) (hβ : ∀ j, β j ∈ Ioc (-1 : ℝ) 1)
    (h_deriv_bound : ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X,
      ‖Complex.derivExt σ σ'Γ Z‖ ≤ c₁ * ∏ j, ‖Z - X j‖ ^ (β j))
    (hc₂ : 0 < c₂)
    (h_loc_low : ∀ j : Fin m, ∀ Z ∈ closedDiskAt (closedBall (0 : ℂ) 1) r₀ (X j) \ cornerSet X,
      ∀ S ∈ closedDiskAt (sphere (0 : ℂ) 1) (2 * r₀) (X j) \ cornerSet X, S ≠ Z →
        c₂ * (‖S - X j‖ + ‖Z - X j‖) ^ (β j) ≤ ‖conformalQuot σ S Z‖)
    (hω₁_pos : ∀ η > 0, 0 < ω₁ η) (hω₁_mono : MonotoneOn ω₁ (Ioi 0))
    (hω₁_sub : IsSubadditiveOnPos ω₁) (hω₁'_pos : ∀ η > 0, 0 < ω₁' η)
    (hω₁'_mono : MonotoneOn ω₁' (Ioi 0)) (hω₁'_sub : IsSubadditiveOnPos ω₁')
    (h_mod_near : NearModBound X σ σ'Γ β r₀ c₁ ω₁')
    (h_mod_far : FarModBound X σ σ'Γ β r₀ c₁ ω₁) (hγ_nn : ∀ k, 0 ≤ γ k)
    (hψ_bd : ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, |ψ S| ≤ c_ψ * ∏ k, ‖S - X k‖ ^ (-(γ k))) :
    let γ' : Fin m → ℝ := fun k ↦ if β k < 0 then -β k else 0
    ∃ C ≥ 0,
      (∀ j : Fin m, ∀ S ∈ closedDiskAt (sphere (0 : ℂ) 1) (mathcalR0 X / 2) (X j) \ cornerSet X,
        ∀ Z ∈ closedDiskAt (closedBall (0 : ℂ) 1) r₀ (X j) \ cornerSet X, S ≠ Z →
        ‖kernelOmega1 ψ σ σ'Γ S Z‖ ≤
          C * ((max (mathcalR X S) (mathcalR X Z)) ^ (γ' j) / (mathcalR X S) ^ (γ j + γ' j)) *
            min (cornerModulus X r₀ ω₁ ω₁' Z ‖S - Z‖ /
              cornerModulus X r₀ ω₁ ω₁' Z (mathcalR X Z / 2)) 1) ∧
      (∀ j : Fin m, ∀ Z₀ ∈ closedDiskAt (sphere (0 : ℂ) 1) r₀ (X j) \ {X j},
        ∀ Z ∈ closedDiskAt (closedBall (0 : ℂ) 1) (mathcalR X Z₀ / 4) Z₀,
        ∀ S ∈ closedDiskAt (sphere (0 : ℂ) 1) (mathcalR X Z₀ / 2) Z₀,
        2 * ‖Z - Z₀‖ ≤ ‖S - Z₀‖ →
        ‖kernelOmega1 ψ σ σ'Γ S Z - kernelOmega1 ψ σ σ'Γ S Z₀‖ ≤
          C * (1 / (mathcalR X Z₀) ^ (γ j)) * (‖Z - Z₀‖ / ‖S - Z₀‖)) := by
  intro γ'
  have hc_ψ : 0 ≤ max c_ψ 0 := le_max_right _ _
  have hc₁ : 0 ≤ max c₁ 0 := le_max_right _ _
  obtain ⟨C_low, hC_low, hlow⟩ := exists_lower_bound_conformalQuot hX hσ_cont hσ_diff hσ_inj
    hσ'Γ_deriv hσ'Γ_cont hσ'Γ_ne hr₀_pos hr₀_lt hc₂ h_loc_low
  obtain ⟨C₈, hC₈, hsub⟩ := exists_upper_bound_deriv_sub_conformalQuot hm hX hX_inj hσ_cont hσ_diff
    hσ'Γ_deriv hσ'Γ_cont hr₀_pos hβ h_deriv_bound hω₁_pos hω₁_mono hω₁_sub hω₁'_pos hω₁'_mono
    hω₁'_sub h_mod_near h_mod_far
  obtain ⟨C₉, hC₉, hdiff⟩ := exists_upper_bound_diff_conformalQuot hm hX hX_inj hσ_cont hσ_diff
    hσ'Γ_deriv hσ'Γ_cont hr₀_pos hβ h_deriv_bound hω₁_pos hω₁_mono hω₁_sub hω₁'_pos hω₁'_mono
    hω₁'_sub h_mod_near h_mod_far
  obtain ⟨C_q, hCq_nn, hCq⟩ := prod_rpow_quot_local_le hX hX_inj hr₀_lt hγ_nn
  obtain ⟨C_d, hCd_nn, hCd⟩ := prod_rpow_diff_local_le hX hX_inj hr₀_pos hr₀_lt hγ_nn
  let A₁ := max c_ψ 0 * C₈ / C_low * C_q
  let A₂ := max c_ψ 0 * max c₁ 0 * (3 : ℝ) ^ m * C₉ / C_low ^ 2 * C_d
  have hω₁_p : OmegaProps ω₁ := ⟨hω₁_pos, hω₁_mono, hω₁_sub⟩
  have hω₁'_p : OmegaProps ω₁' := ⟨hω₁'_pos, hω₁'_mono, hω₁'_sub⟩
  refine ⟨max A₁ A₂, by positivity, fun j S hS Z hZ hSZ ↦ ?_,
    fun j Z₀ hZ₀ Z hZ S hS h2 ↦ ?_⟩
  · have hcm := cornerModulus_props X r₀ hω₁_p hω₁'_p Z
    let K_min := min (cornerModulus X r₀ ω₁ ω₁' Z ‖S - Z‖ /
      cornerModulus X r₀ ω₁ ω₁' Z (mathcalR X Z / 2)) 1
    have hK_nn : 0 ≤ K_min :=
      le_min (div_nonneg (hcm.1 _ (norm_pos_iff.mpr (sub_ne_zero.mpr hSZ))).le
        (hcm.1 _ (half_pos ((mathcalR_pos_iff hm Z).mpr hZ.2))).le) zero_le_one
    have hψ' : |ψ S| ≤ max c_ψ 0 * ∏ k, ‖S - X k‖ ^ (-(γ k)) :=
      (hψ_bd S ⟨hS.1.1, hS.2⟩).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
    have hsub' := hsub Z ⟨hZ.1.1, hZ.2⟩ S ⟨hS.1.1, hS.2⟩ hSZ
    rw [Complex.derivExt_of_mem_sphere hS.1.1] at hsub'
    have hraw := raw_kernelOmega1_pt hc_ψ hC_low hC₈.le ⟨hS.1.1, hS.2⟩ hψ'
      (hlow Z ⟨hZ.1.1, hZ.2⟩ S ⟨hS.1.1, hS.2⟩ hSZ) hsub' hK_nn
    have hpr : (∏ k, ‖S - X k‖ ^ (-(γ k))) *
        (1 + ∏ k, (‖S - X k‖ / (‖S - X k‖ + ‖Z - X k‖)) ^ (β k)) ≤
        C_q * ((max (mathcalR X S) (mathcalR X Z)) ^ (γ' j) /
          (mathcalR X S) ^ (γ j + γ' j)) := hCq j S hS Z hZ
    let W := (max (mathcalR X S) (mathcalR X Z)) ^ (γ' j) / (mathcalR X S) ^ (γ j + γ' j)
    have hW_nn : 0 ≤ W := div_nonneg (Real.rpow_nonneg (le_max_of_le_left (mathcalR_nonneg X S)) _)
      (Real.rpow_nonneg (mathcalR_nonneg X S) _)
    calc ‖kernelOmega1 ψ σ σ'Γ S Z‖
        ≤ (max c_ψ 0 * C₈ / C_low) * K_min * (C_q * W) :=
          hraw.trans (mul_le_mul_of_nonneg_left hpr (by positivity))
      _ = A₁ * W * K_min := by dsimp [A₁]; ring
      _ ≤ max A₁ A₂ * W * K_min :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left A₁ A₂) hW_nn) hK_nn
  · by_cases hSZ₀ : S = Z₀
    · have : Z = Z₀ := by
        rw [hSZ₀, sub_self, norm_zero] at h2
        exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith [norm_nonneg (Z - Z₀)]))
      subst hSZ₀; subst this; simp
    · have hRZ₀ := mathcalR_eq_norm_sub_of_lt
        (show ‖Z₀ - X j‖ < mathcalR0 X / 2 by linarith [hZ₀.1.2, hr₀_lt])
      have hZ₀_not : Z₀ ∉ cornerSet X := fun ⟨k, hk⟩ ↦ by
        rcases eq_or_ne k j with rfl | hkj
        · exact hZ₀.2 hk.symm
        · have := hRZ₀.2 k hkj; rw [hk, sub_self, norm_zero] at this; linarith
      have hS_not : S ∉ cornerSet X := fun ⟨k, hk⟩ ↦ by
        have hRk := mathcalR_le_norm_sub X Z₀ k
        have htri : ‖Z₀ - X k‖ ≤ ‖Z₀ - S‖ + ‖S - X k‖ := by
          rw [show Z₀ - X k = (Z₀ - S) + (S - X k) by ring]; exact norm_add_le _ _
        have hlt : ‖Z₀ - S‖ < mathcalR X Z₀ := by
          rw [norm_sub_rev]; linarith [hS.2, (mathcalR_pos_iff hm Z₀).mpr hZ₀_not]
        have hSXk : ‖S - X k‖ = 0 := by rw [hk, sub_self, norm_zero]
        linarith
      have hZ_not : Z ∉ cornerSet X := fun ⟨k, hk⟩ ↦ by
        have hRk := mathcalR_le_norm_sub X Z₀ k
        have htri : ‖Z₀ - X k‖ ≤ ‖Z₀ - Z‖ + ‖Z - X k‖ := by
          rw [show Z₀ - X k = (Z₀ - Z) + (Z - X k) by ring]; exact norm_add_le _ _
        have hlt : ‖Z₀ - Z‖ < mathcalR X Z₀ := by
          rw [norm_sub_rev]; linarith [hZ.2, (mathcalR_pos_iff hm Z₀).mpr hZ₀_not]
        have hZXk : ‖Z - X k‖ = 0 := by rw [hk, sub_self, norm_zero]
        linarith
      have hSZ : S ≠ Z := sub_ne_zero.mp (norm_pos_iff.mp (by
        have := norm_add_le (S - Z) (Z - Z₀); rw [show (S - Z) + (Z - Z₀) = S - Z₀ by ring] at this
        have : 0 < ‖S - Z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hSZ₀); linarith))
      have hcm := cornerModulus_props X r₀ hω₁_p hω₁'_p Z₀
      let K_min := min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S - Z₀‖ /
        cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1
      have hK_le1 : K_min ≤ 1 := min_le_right _ _
      have hK_nn : 0 ≤ K_min :=
        le_min (div_nonneg (hcm.1 _ (norm_pos_iff.mpr (sub_ne_zero.mpr hSZ₀))).le
          (hcm.1 _ (half_pos ((mathcalR_pos_iff hm Z₀).mpr hZ₀_not))).le) zero_le_one
      have hψ' : |ψ S| ≤ max c_ψ 0 * ∏ k, ‖S - X k‖ ^ (-(γ k)) :=
        (hψ_bd S ⟨hS.1, hS_not⟩).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
      have hσ' : ‖σ'Γ S‖ ≤ max c₁ 0 * ∏ k, ‖S - X k‖ ^ (β k) := by
        have h1 := h_deriv_bound S ⟨sphere_subset_closedBall hS.1, hS_not⟩
        rw [Complex.derivExt_of_mem_sphere hS.1] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
      have hraw := raw_kernelOmega1_diff hc_ψ hc₁ hC_low hC₉.le ⟨hS.1, hS_not⟩ ⟨hZ₀.1.1, hZ₀_not⟩
        hβ h2 hψ' hσ' (hlow Z ⟨hZ.1, hZ_not⟩ S ⟨hS.1, hS_not⟩ hSZ)
        (hlow Z₀ ⟨sphere_subset_closedBall hZ₀.1.1, hZ₀_not⟩ S ⟨hS.1, hS_not⟩ hSZ₀)
        (hdiff Z₀ ⟨hZ₀.1.1, hZ₀_not⟩ Z ⟨hZ.1, hZ_not⟩ S ⟨hS.1, hS_not⟩ h2 hSZ₀) hK_nn
      have hpr := hCd j Z₀ hZ₀ Z hZ S hS
      have hR_nn : 0 ≤ (1 : ℝ) / (mathcalR X Z₀) ^ (γ j) :=
        div_nonneg zero_le_one (Real.rpow_nonneg (mathcalR_nonneg X Z₀) _)
      calc ‖kernelOmega1 ψ σ σ'Γ S Z - kernelOmega1 ψ σ σ'Γ S Z₀‖
          ≤ (max c_ψ 0 * max c₁ 0 * (3 : ℝ) ^ m * C₉ / C_low ^ 2) * (‖Z - Z₀‖ / ‖S - Z₀‖) * 1 *
              (C_d / (mathcalR X Z₀) ^ (γ j)) :=
            hraw.trans (mul_le_mul (mul_le_mul_of_nonneg_left hK_le1 (by positivity)) hpr
              (by positivity) (by positivity))
        _ = A₂ * (1 / (mathcalR X Z₀) ^ (γ j)) * (‖Z - Z₀‖ / ‖S - Z₀‖) := by dsimp [A₂]; ring
        _ ≤ max A₁ A₂ * (1 / (mathcalR X Z₀) ^ (γ j)) * (‖Z - Z₀‖ / ‖S - Z₀‖) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right A₁ A₂) hR_nn)
              (div_nonneg (norm_nonneg _) (norm_nonneg _))

end KernelOmega1Bounds

end Papers.arxiv_2504_17351
