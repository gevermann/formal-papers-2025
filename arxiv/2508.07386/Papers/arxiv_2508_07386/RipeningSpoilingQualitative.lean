/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emir Sezik, Jacob Knight, Henry Alston,
   Connor Roberts, Thibault Bertrand, Gunnar Pruessner, Luca Cocconi, "Conditional splitting
   probabilities for hidden-state inference in drift-diffusive processes", arXiv:2508.07386,
   https://arxiv.org/abs/2508.07386, DOI: https://doi.org/10.1098/rspa.2025.0716. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07386.RipeningSpoiling

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Ripening--Spoiling Qualitative Behavior, Non-Monotonicity, and Asymptotics

Qualitative analysis of Section 3.1 (`\label{ss:rip_spoil}`, lines 317--335, Fig. 1) of
Sezik, Knight, Alston, Roberts, Bertrand, Pruessner, and Cocconi,
*Conditional splitting probabilities for hidden-state inference in drift-diffusive processes*
(arXiv:2508.07386):

1. **Strict positivity & boundary limits (`main.tex:317`)**: strict decrease of Dirichlet and Robin
   modes in `λ`, positivity of `Π(-L / 2, R | x, U)` on `(-L / 2, L / 2]` (including `κ = 0`),
   and vanishing as `x → -L / 2` and at `x = L / 2` as `κ → ∞`.
2. **Permeability monotonicity & spatial non-monotonicity (`main.tex:317--318`, Fig. 1a--b)**:
   strict decrease in `κ`, interior maxima of joint splitting probabilities for Dirichlet and
   all `κ > 0`, zero right-boundary slope and interior maxima of conditional splitting
   probabilities for all `κ ≥ 0` (including `κ = 0` and large `L`).
3. **Zero-diffusivity factorization (`\label{eq:decoupled_factorisation}`) & Figure 1 witness**:
   convergence as `D → 0⁺` to the spoiled steady state and non-vacuity on `(r=1, s=10, D=0.3, L=1)`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2508_07386

/-! ### 4. Elementary Hyperbolic Monotonicity Helpers -/

section HyperbolicHelpers

private lemma strictMonoOn_Ici_zero_of_hasDerivAt {f f' : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt f (f' t) t) (hpos : ∀ t > 0, 0 < f' t) : StrictMonoOn f (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
    (fun t ht ↦ by rw [interior_Ici] at ht; rw [(hd t).deriv]; exact hpos t ht)

private lemma sinh_lt_mul_cosh {u : ℝ} (hu : 0 < u) : Real.sinh u < u * Real.cosh u := by
  have hm := strictMonoOn_Ici_zero_of_hasDerivAt (f := fun t ↦ t * Real.cosh t - Real.sinh t)
    (fun t ↦ (((hasDerivAt_id' t).fun_mul (Real.hasDerivAt_cosh t)).fun_sub
      (Real.hasDerivAt_sinh t)).congr_deriv (by ring))
    (fun t ht ↦ mul_pos ht (Real.sinh_pos_iff.mpr ht))
  have hlt := hm le_rfl hu.le hu; simp only [zero_mul, Real.sinh_zero, sub_self] at hlt; linarith

private lemma id_lt_sinh_mul_cosh {u : ℝ} (hu : 0 < u) : u < Real.sinh u * Real.cosh u := by
  have hm := strictMonoOn_Ici_zero_of_hasDerivAt (f := fun t ↦ Real.sinh t * Real.cosh t - t)
    (fun t ↦ (((Real.hasDerivAt_sinh t).fun_mul (Real.hasDerivAt_cosh t)).fun_sub
      (hasDerivAt_id' t)).congr_deriv (by linear_combination Real.cosh_sq_sub_sinh_sq t))
    (fun t ht ↦ mul_pos two_pos (pow_pos (Real.sinh_pos_iff.mpr ht) 2))
  have hlt := hm le_rfl hu.le hu; simp only [Real.sinh_zero, zero_mul, sub_self] at hlt; linarith

private lemma mul_sinh_mul_cosh_lt {v u : ℝ} (hv : 0 ≤ v) (hvu : v < u) :
    v * Real.sinh v * Real.cosh u < u * Real.cosh v * Real.sinh u := by
  have hm := strictMonoOn_Ici_zero_of_hasDerivAt
    (f := fun t ↦ t * Real.sinh t / Real.cosh t)
    (f' := fun t ↦ (Real.sinh t * Real.cosh t + t) / Real.cosh t ^ 2)
    (fun t ↦ (((hasDerivAt_id' t).fun_mul (Real.hasDerivAt_sinh t)).fun_div
      (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne').congr_deriv (by
        congr 1; linear_combination t * Real.cosh_sq_sub_sinh_sq t))
    (fun t ht ↦ div_pos (by linarith [mul_pos (Real.sinh_pos_iff.mpr ht) (Real.cosh_pos t)])
      (pow_pos (Real.cosh_pos t) 2))
  have hlt := hm hv (hv.trans hvu.le) hvu
  rw [div_lt_div_iff₀ (Real.cosh_pos v) (Real.cosh_pos u)] at hlt; linarith

private lemma mul_cosh_mul_sinh_lt {v u : ℝ} (hv : 0 < v) (hvu : v < u) :
    v * Real.cosh v * Real.sinh u < u * Real.sinh v * Real.cosh u := by
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun t ↦ t * Real.cosh t / Real.sinh t)
      ((Real.sinh t * Real.cosh t - t) / Real.sinh t ^ 2) t := fun t ht ↦
    (((hasDerivAt_id' t).fun_mul (Real.hasDerivAt_cosh t)).fun_div (Real.hasDerivAt_sinh t)
      (Real.sinh_pos_iff.mpr ht).ne').congr_deriv (by
        congr 1; linear_combination -t * Real.cosh_sq_sub_sinh_sq t)
  have hm : StrictMonoOn (fun t ↦ t * Real.cosh t / Real.sinh t) (Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Ioi] at ht; rw [(hd t ht).deriv]
        exact div_pos (sub_pos.mpr (id_lt_sinh_mul_cosh ht))
          (pow_pos (Real.sinh_pos_iff.mpr ht) 2))
  have hlt := hm hv (hv.trans hvu) hvu
  rw [div_lt_div_iff₀ (Real.sinh_pos_iff.mpr hv) (Real.sinh_pos_iff.mpr (hv.trans hvu))] at hlt
  linarith

private lemma mul_cosh_mul_sinh_le {v u : ℝ} (hv : 0 < v) (hvu : v ≤ u) :
    v * Real.cosh v * Real.sinh u ≤ u * Real.sinh v * Real.cosh u :=
  hvu.eq_or_lt.elim (fun h ↦ by rw [h]; exact le_of_eq (by ring))
    (fun h ↦ (mul_cosh_mul_sinh_lt hv h).le)

private lemma sinh_sub_mul_cosh_add_neg {u v : ℝ} (hv : 0 ≤ v) (hvu : v < u) :
    Real.sinh (u - v) - (u - v) * Real.cosh (u + v) < 0 := by
  have huv : 0 < u - v := sub_pos.mpr hvu
  have h2 : Real.cosh (u - v) ≤ Real.cosh (u + v) := Real.cosh_le_cosh.mpr (by
    rw [abs_of_pos huv, abs_of_pos (by linarith)]; linarith)
  nlinarith [sinh_lt_mul_cosh huv]

private lemma quarter_exp_le_sinh {u : ℝ} (hu : 1 ≤ u) : Real.exp u / 4 ≤ Real.sinh u := by
  have hp := Real.exp_pos u
  have hneg : 2 * Real.exp (-u) ≤ Real.exp u := by
    rw [Real.exp_neg]
    calc 2 * (Real.exp u)⁻¹ ≤ Real.exp (2 * u) * (Real.exp u)⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (2 * u)])
            (inv_nonneg.mpr hp.le)
      _ = Real.exp u := by
          rw [show 2 * u = u + u by ring, Real.exp_add, mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]
  rw [Real.sinh_eq]; linarith

end HyperbolicHelpers

/-! ### 5. Qualitative Properties, Monotonicity, Non-Monotonicity, and `D → 0⁺` Factorization -/

/-- Strict decrease of the left-exit Dirichlet spectral mode in `λ > 0` on `(-L / 2, L / 2)`. -/
theorem strictAntiOn_decoupledDirichletMode_left {D L : ℝ} (hD : 0 < D) (hL : 0 < L)
    {x : ℝ} (hx : x ∈ Ioo (-L / 2) (L / 2)) :
    StrictAntiOn (fun lam ↦ decoupledDirichletMode D L lam .left x) (Ioi 0) := by
  set y : ℝ := L / 2 - x
  have hy_pos : 0 < y := sub_pos.mpr hx.2; have hy_lt : y < L := by dsimp [y]; linarith [hx.1]
  have hg_d : ∀ a ∈ Ioi (0 : ℝ), HasDerivAt (fun t ↦ Real.sinh (t * y) / Real.sinh (t * L))
      ((y * Real.cosh (a * y) * Real.sinh (a * L) -
        L * Real.sinh (a * y) * Real.cosh (a * L)) / Real.sinh (a * L) ^ 2) a := fun a ha ↦
    ((((hasDerivAt_id' a).mul_const y).sinh).fun_div (((hasDerivAt_id' a).mul_const L).sinh)
      (Real.sinh_pos_iff.mpr (mul_pos ha hL)).ne').congr_deriv (by ring)
  have hg_anti : StrictAntiOn (fun t ↦ Real.sinh (t * y) / Real.sinh (t * L)) (Ioi 0) :=
    strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun a ha ↦ (hg_d a ha).continuousAt.continuousWithinAt)
      (fun a ha ↦ by
        rw [interior_Ioi] at ha; rw [(hg_d a ha).deriv]
        refine div_neg_of_neg_of_pos ?_ (pow_pos (Real.sinh_pos_iff.mpr (mul_pos ha hL)) 2)
        have hlt := mul_cosh_mul_sinh_lt (mul_pos ha hy_pos) (mul_lt_mul_of_pos_left hy_lt ha)
        exact neg_of_mul_neg_right (by linarith : a * (y * Real.cosh (a * y) * Real.sinh (a * L) -
          L * Real.sinh (a * y) * Real.cosh (a * L)) < 0) ha.le)
  intro lam₁ hlam₁ lam₂ hlam₂ hlt; dsimp only
  rw [decoupledDirichletMode_of_pos hlam₁, decoupledDirichletMode_of_pos hlam₂]
  have halt := Real.sqrt_lt_sqrt (div_nonneg (le_of_lt hlam₁) hD.le)
    (div_lt_div_of_pos_right hlt hD)
  simpa [y, SplitSide.sign_left, sub_eq_add_neg, mul_comm] using
    hg_anti (Real.sqrt_pos.mpr (div_pos hlam₁ hD)) (Real.sqrt_pos.mpr (div_pos hlam₂ hD)) halt

/-- Strict decrease of the left-exit Robin spectral mode in `λ > 0` for every `κ ≥ 0` and
`x ∈ (-L / 2, L / 2]`. -/
theorem strictAntiOn_decoupledRobinMode_left {D L kappa : ℝ} (hD : 0 < D) (hL : 0 < L)
    (hkappa : 0 ≤ kappa) {x : ℝ} (hx : x ∈ Ioc (-L / 2) (L / 2)) :
    StrictAntiOn (fun lam ↦ decoupledRobinMode D L kappa lam .left x) (Ioi 0) := by
  set y : ℝ := L / 2 - x
  have hy_nn : 0 ≤ y := sub_nonneg.mpr hx.2; have hy_lt : y < L := by dsimp [y]; linarith [hx.1]
  let A : ℝ → ℝ := fun a ↦ a * Real.cosh (a * y) + kappa * Real.sinh (a * y)
  let B : ℝ → ℝ := fun a ↦ a * Real.cosh (a * L) + kappa * Real.sinh (a * L)
  let A' : ℝ → ℝ := fun a ↦
    Real.cosh (a * y) + a * y * Real.sinh (a * y) + kappa * y * Real.cosh (a * y)
  let B' : ℝ → ℝ := fun a ↦
    Real.cosh (a * L) + a * L * Real.sinh (a * L) + kappa * L * Real.cosh (a * L)
  have hB_pos : ∀ a ∈ Ioi (0 : ℝ), 0 < B a := fun a ha ↦ by
    dsimp [B]; linarith [mul_pos ha (Real.cosh_pos (a * L)),
      mul_nonneg hkappa (Real.sinh_nonneg_iff.mpr (mul_nonneg ha.le hL.le))]
  have hA_d : ∀ a, HasDerivAt A (A' a) a := fun a ↦
    (((hasDerivAt_id' a).fun_mul ((hasDerivAt_id' a).mul_const y).cosh).fun_add
      (((hasDerivAt_id' a).mul_const y).sinh.const_mul kappa)).congr_deriv (by dsimp [A']; ring)
  have hB_d : ∀ a, HasDerivAt B (B' a) a := fun a ↦
    (((hasDerivAt_id' a).fun_mul ((hasDerivAt_id' a).mul_const L).cosh).fun_add
      (((hasDerivAt_id' a).mul_const L).sinh.const_mul kappa)).congr_deriv (by dsimp [B']; ring)
  have hg_d : ∀ a ∈ Ioi (0 : ℝ),
      HasDerivAt (fun t ↦ A t / B t) ((A' a * B a - A a * B' a) / B a ^ 2) a := fun a ha ↦
    (hA_d a).fun_div (hB_d a) (hB_pos a ha).ne'
  have hg_anti : StrictAntiOn (fun t ↦ A t / B t) (Ioi 0) :=
    strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun a ha ↦ (hg_d a ha).continuousAt.continuousWithinAt)
      (fun a ha ↦ by
        rw [interior_Ioi] at ha; rw [(hg_d a ha).deriv]
        refine div_neg_of_neg_of_pos ?_ (pow_pos (hB_pos a ha) 2)
        set v : ℝ := a * y; set u : ℝ := a * L
        have hv_nn : 0 ≤ v := mul_nonneg ha.le hy_nn
        have hvu : v < u := mul_lt_mul_of_pos_left hy_lt ha
        have h0 := sub_neg.mpr (mul_sinh_mul_cosh_lt hv_nn hvu)
        have h1 := sinh_sub_mul_cosh_add_neg hv_nn hvu
        rw [Real.sinh_sub, Real.cosh_add] at h1
        have h2 : v * Real.cosh v * Real.sinh u - u * Real.sinh v * Real.cosh u ≤ 0 :=
          hv_nn.eq_or_lt.elim (fun h ↦ by rw [← h]; simp)
            (fun hvpos ↦ (sub_neg.mpr (mul_cosh_mul_sinh_lt hvpos hvu)).le)
        have hneg : a * (A' a * B a - A a * B' a) < 0 := by
          rw [show a * (A' a * B a - A a * B' a) =
            a ^ 2 * (v * Real.sinh v * Real.cosh u - u * Real.cosh v * Real.sinh u) +
            kappa * a * (Real.sinh u * Real.cosh v - Real.cosh u * Real.sinh v -
              (u - v) * (Real.cosh u * Real.cosh v + Real.sinh u * Real.sinh v)) +
            kappa ^ 2 * (v * Real.cosh v * Real.sinh u - u * Real.sinh v * Real.cosh u) by
            dsimp [A, B, A', B', v, u]; ring]
          linarith [mul_neg_of_pos_of_neg (pow_pos ha 2) h0,
            mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hkappa ha.le) h1.le,
            mul_nonpos_of_nonneg_of_nonpos (sq_nonneg kappa) h2]
        exact neg_of_mul_neg_right hneg ha.le)
  intro lam₁ hlam₁ lam₂ hlam₂ hlt; dsimp only
  rw [decoupledRobinMode_of_pos hlam₁, decoupledRobinMode_of_pos hlam₂]
  have halt := Real.sqrt_lt_sqrt (div_nonneg (le_of_lt hlam₁) hD.le)
    (div_lt_div_of_pos_right hlt hD)
  simpa [A, B, y] using
    hg_anti (Real.sqrt_pos.mpr (div_pos hlam₁ hD)) (Real.sqrt_pos.mpr (div_pos hlam₂ hD)) halt

/-- Strict positivity of `Π(-L / 2, R | x, U)` on `(-L / 2, L / 2]` for every `κ ≥ 0`
(`main.tex:317`). -/
theorem ripeningJointSplit_left_ripe_unripe_pos {D L kappa r s : ℝ}
    (hD : 0 < D) (hL : 0 < L) (hkappa : 0 ≤ kappa) (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s)
    {x : ℝ} (hx : x ∈ Ioc (-L / 2) (L / 2)) :
    0 < ripeningJointSplit D L kappa r s .left .ripe x .unripe := by
  rw [ripeningJointSplit_left_ripe_unripe_eq]
  have hanti := strictAntiOn_decoupledRobinMode_left hD hL hkappa hx
  rcases lt_or_gt_of_ne hrs with hlt | hgt
  · exact mul_pos (div_pos hr (sub_pos.mpr hlt)) (sub_pos.mpr (hanti hr hs hlt))
  · exact mul_pos_of_neg_of_neg (div_neg_of_pos_of_neg hr (sub_neg.mpr hgt))
      (sub_neg.mpr (hanti hs hr hgt))

/-- Non-triviality at a perfectly reflecting right boundary (`κ = 0`, `main.tex:317`). -/
theorem ripeningJointSplit_left_ripe_unripe_reflecting_pos {D L r s : ℝ}
    (hD : 0 < D) (hL : 0 < L) (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s)
    {x : ℝ} (hx : x ∈ Ioc (-L / 2) (L / 2)) :
    0 < ripeningJointSplit D L 0 r s .left .ripe x .unripe :=
  ripeningJointSplit_left_ripe_unripe_pos hD hL le_rfl hr hs hrs hx

/-- Strict positivity of `ripeningDirichletJointSplit` for `(left, ripe | x, unripe)` on
`(-L / 2, L / 2)`. -/
theorem ripeningDirichletJointSplit_left_ripe_unripe_pos {D L r s : ℝ}
    (hD : 0 < D) (hL : 0 < L) (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s)
    {x : ℝ} (hx : x ∈ Ioo (-L / 2) (L / 2)) :
    0 < ripeningDirichletJointSplit D L r s .left .ripe x .unripe := by
  rw [ripeningDirichletJointSplit_left_ripe_unripe_eq]
  have hanti := strictAntiOn_decoupledDirichletMode_left hD hL hx
  rcases lt_or_gt_of_ne hrs with hlt | hgt
  · exact mul_pos (div_pos hr (sub_pos.mpr hlt)) (sub_pos.mpr (hanti hr hs hlt))
  · exact mul_pos_of_neg_of_neg (div_neg_of_pos_of_neg hr (sub_neg.mpr hgt))
      (sub_neg.mpr (hanti hs hr hgt))

/-- Strict positivity of `Π(R | -L / 2; x, U)` on `(-L / 2, L / 2]` for every `κ ≥ 0`. -/
theorem condSplitPointwise_ripeningJointSplit_left_ripe_unripe_pos {D L kappa r s : ℝ}
    (hD : 0 < D) (hL : 0 < L) (hkappa : 0 ≤ kappa) (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s)
    {x : ℝ} (hx : x ∈ Ioc (-L / 2) (L / 2)) :
    0 < condSplitPointwise Measure.count (ripeningJointSplit D L kappa r s) .left .ripe x
      .unripe := by
  rw [condSplitPointwise_apply, marginalSplit_ripeningJointSplit, decoupledRobinMode_zero]
  exact div_pos (ripeningJointSplit_left_ripe_unripe_pos hD hL hkappa hr hs hrs hx)
    (div_pos (by nlinarith [hx.2]) (by positivity))

/-- Vanishing at `x = -L / 2`: `Π(-L / 2, R | -L / 2, U) = 0` (`main.tex:317`). -/
theorem ripeningJointSplit_left_ripe_unripe_at_neg_half {D L kappa r s : ℝ}
    (hD : 0 < D) (hL : 0 < L) (hkappa : 0 ≤ kappa) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ripeningJointSplit D L kappa r s .left .ripe (-L / 2) .unripe = 0 := by
  rw [ripeningJointSplit_left_ripe_unripe_eq,
    show decoupledRobinMode D L kappa r .left (-L / 2) = 1 from
      ((isRobinSplitBC_iff ..).mp (isRobinSplitBC_decoupledRobinMode hD hL hkappa hr)).1,
    show decoupledRobinMode D L kappa s .left (-L / 2) = 1 from
      ((isRobinSplitBC_iff ..).mp (isRobinSplitBC_decoupledRobinMode hD hL hkappa hs)).1,
    sub_self, mul_zero]

/-- Vanishing of the conditional splitting probability at `x = -L / 2` (`main.tex:317`). -/
theorem condSplitPointwise_ripeningJointSplit_left_ripe_unripe_at_neg_half {D L kappa r s : ℝ}
    (hD : 0 < D) (hL : 0 < L) (hkappa : 0 ≤ kappa) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    condSplitPointwise Measure.count (ripeningJointSplit D L kappa r s) .left .ripe (-L / 2)
      .unripe = 0 := by
  rw [condSplitPointwise_apply,
    ripeningJointSplit_left_ripe_unripe_at_neg_half hD hL hkappa hr hs, zero_div]

/-- Limit `Π(-L / 2, R | x, U) → 0` as `x → -L / 2` (`main.tex:317`). -/
theorem tendsto_ripeningJointSplit_left_ripe_unripe_neg_half {D L kappa r s : ℝ}
    (hD : 0 < D) (hL : 0 < L) (hkappa : 0 ≤ kappa) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Tendsto (fun x ↦ ripeningJointSplit D L kappa r s .left .ripe x .unripe)
      (𝓝 (-L / 2)) (𝓝 0) := by
  rw [← ripeningJointSplit_left_ripe_unripe_at_neg_half (kappa := kappa) hD hL hkappa hr hs]
  exact (contDiff_ripeningJointSplit D L kappa r s .left .ripe .unripe).continuous.tendsto _

/-- Limit `Π(R | -L / 2; x, U) → 0` as `x → -L / 2` (`main.tex:317`). -/
theorem tendsto_condSplitPointwise_ripeningJointSplit_left_ripe_unripe_neg_half {D L kappa r s : ℝ}
    (hD : 0 < D) (hL : 0 < L) (hkappa : 0 ≤ kappa) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Tendsto (fun x ↦ condSplitPointwise Measure.count (ripeningJointSplit D L kappa r s)
      .left .ripe x .unripe) (𝓝 (-L / 2)) (𝓝 0) := by
  have hmarg : Tendsto (fun x ↦ marginalSplit Measure.count (ripeningJointSplit D L kappa r s)
      .left x .unripe) (𝓝 (-L / 2)) (𝓝 1) := by
    simp_rw [marginalSplit_ripeningJointSplit]
    rw [← show decoupledRobinMode D L kappa 0 .left (-L / 2) = 1 from
      ((isRobinSplitBC_iff ..).mp (isRobinSplitBC_decoupledRobinMode (D := D) hD hL
        hkappa le_rfl)).1]
    exact (contDiff_decoupledRobinMode D L kappa 0 .left).continuous.tendsto _
  simpa only [Pi.div_def, condSplitPointwise_apply, zero_div] using
    (tendsto_ripeningJointSplit_left_ripe_unripe_neg_half hD hL hkappa hr hs).div hmarg one_ne_zero

/-- Vanishing of `ripeningDirichletJointSplit` at `x = L / 2` (`main.tex:317`). -/
theorem ripeningDirichletJointSplit_left_ripe_unripe_at_pos_half {D L r s : ℝ}
    (hD : 0 < D) (hL : 0 < L) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ripeningDirichletJointSplit D L r s .left .ripe (L / 2) .unripe = 0 := by
  rw [ripeningDirichletJointSplit_left_ripe_unripe_eq,
    show decoupledDirichletMode D L r .left (L / 2) = 0 from
      ((isDirichletSplitBC_iff ..).mp (isDirichletSplitBC_decoupledDirichletMode hD hL hr) .left).2,
    show decoupledDirichletMode D L s .left (L / 2) = 0 from
      ((isDirichletSplitBC_iff ..).mp (isDirichletSplitBC_decoupledDirichletMode hD hL hs) .left).2,
    sub_self, mul_zero]

/-- Vanishing of `Π(-L / 2, R | L / 2, U)` in the fully permeable limit `κ → ∞` (`main.tex:317`).
-/
theorem tendsto_ripeningJointSplit_left_ripe_unripe_at_pos_half_kappa_atTop {D L r s : ℝ}
    (hD : 0 < D) (hL : 0 < L) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Tendsto (fun kappa ↦ ripeningJointSplit D L kappa r s .left .ripe (L / 2) .unripe)
      atTop (𝓝 0) := by
  rw [← ripeningDirichletJointSplit_left_ripe_unripe_at_pos_half hD hL hr hs]
  exact tendsto_ripeningJointSplit_dirichlet hD hL hr hs .left .ripe
    (right_mem_Icc.mpr (by linarith)) .unripe

/-- Strict decrease in right-boundary permeability `κ` (`main.tex:317`, Fig. 1a): decreasing `κ`
strictly increases `Π(-L / 2, R | x, U)` for every `x ∈ (-L / 2, L / 2]`. -/
theorem strictAntiOn_ripeningJointSplit_left_ripe_unripe_kappa {D L r s : ℝ}
    (hD : 0 < D) (hL : 0 < L) (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s)
    {x : ℝ} (hx : x ∈ Ioc (-L / 2) (L / 2)) :
    StrictAntiOn (fun kappa ↦ ripeningJointSplit D L kappa r s .left .ripe x .unripe) (Ici 0) := by
  set z : ℝ := L / 2 + x
  have hz_pos : 0 < z := by dsimp [z]; linarith [hx.1]
  have hz_le : z ≤ L := by dsimp [z]; linarith [hx.2]
  have hmode_d : ∀ {lam : ℝ}, 0 < lam → ∀ {κ : ℝ}, 0 ≤ κ →
      HasDerivAt (fun k ↦ decoupledRobinMode D L k lam .left x)
        (-Real.sqrt (lam / D) * Real.sinh (Real.sqrt (lam / D) * z) /
          (Real.sqrt (lam / D) * Real.cosh (Real.sqrt (lam / D) * L) +
            κ * Real.sinh (Real.sqrt (lam / D) * L)) ^ 2) κ := fun {lam} hlam {κ} hκ ↦ by
    set a := Real.sqrt (lam / D)
    have ha : 0 < a := Real.sqrt_pos.mpr (div_pos hlam hD)
    have hden_pos : 0 < a * Real.cosh (a * L) + κ * Real.sinh (a * L) := by
      linarith [mul_pos ha (Real.cosh_pos (a * L)),
        mul_nonneg hκ (Real.sinh_nonneg_iff.mpr (mul_nonneg ha.le hL.le))]
    rw [show (fun k ↦ decoupledRobinMode D L k lam .left x) =
      fun k ↦ (a * Real.cosh (a * (L / 2 - x)) + k * Real.sinh (a * (L / 2 - x))) /
        (a * Real.cosh (a * L) + k * Real.sinh (a * L)) from
      funext fun k ↦ decoupledRobinMode_of_pos hlam .left x]
    have hnum : HasDerivAt (fun k ↦ a * Real.cosh (a * (L / 2 - x)) +
        k * Real.sinh (a * (L / 2 - x))) (Real.sinh (a * (L / 2 - x))) κ :=
      ((hasDerivAt_const κ (a * Real.cosh (a * (L / 2 - x)))).fun_add
        ((hasDerivAt_id' κ).mul_const (Real.sinh (a * (L / 2 - x))))).congr_deriv (by ring)
    have hden : HasDerivAt (fun k ↦ a * Real.cosh (a * L) + k * Real.sinh (a * L))
        (Real.sinh (a * L)) κ :=
      ((hasDerivAt_const κ (a * Real.cosh (a * L))).fun_add
        ((hasDerivAt_id' κ).mul_const (Real.sinh (a * L)))).congr_deriv (by ring)
    refine (hnum.fun_div hden hden_pos.ne').congr_deriv ?_
    have hsub : Real.sinh (a * (L / 2 - x)) * Real.cosh (a * L) -
        Real.cosh (a * (L / 2 - x)) * Real.sinh (a * L) = -Real.sinh (a * z) := by
      rw [show -Real.sinh (a * z) = Real.sinh (a * (L / 2 - x) - a * L) by
        rw [show a * (L / 2 - x) - a * L = -(a * z) by dsimp [z]; ring, Real.sinh_neg],
        Real.sinh_sub]
    congr 1; linear_combination a * hsub
  have hflux_anti : ∀ {κ : ℝ}, 0 ≤ κ →
      StrictAntiOn (fun a : ℝ ↦ a * Real.sinh (a * z) /
        (a * Real.cosh (a * L) + κ * Real.sinh (a * L)) ^ 2) (Ioi 0) := fun {κ} hκ ↦ by
    let N : ℝ → ℝ := fun a ↦ a * Real.sinh (a * z)
    let P : ℝ → ℝ := fun a ↦ a * Real.cosh (a * L) + κ * Real.sinh (a * L)
    let N' : ℝ → ℝ := fun a ↦ Real.sinh (a * z) + a * z * Real.cosh (a * z)
    let P' : ℝ → ℝ := fun a ↦ (1 + κ * L) * Real.cosh (a * L) + a * L * Real.sinh (a * L)
    have hP_pos : ∀ a ∈ Ioi (0 : ℝ), 0 < P a := fun a ha ↦ by
      dsimp [P]; linarith [mul_pos ha (Real.cosh_pos (a * L)),
        mul_nonneg hκ (Real.sinh_nonneg_iff.mpr (mul_nonneg ha.le hL.le))]
    have hN_d : ∀ a, HasDerivAt N (N' a) a := fun a ↦
      ((hasDerivAt_id' a).fun_mul ((hasDerivAt_id' a).mul_const z).sinh).congr_deriv
        (by dsimp [N']; ring)
    have hP_d : ∀ a, HasDerivAt P (P' a) a := fun a ↦
      (((hasDerivAt_id' a).fun_mul ((hasDerivAt_id' a).mul_const L).cosh).fun_add
        (((hasDerivAt_id' a).mul_const L).sinh.const_mul κ)).congr_deriv (by dsimp [P']; ring)
    have hq_d : ∀ a ∈ Ioi (0 : ℝ),
        HasDerivAt (fun t ↦ N t / P t ^ 2) ((N' a * P a - 2 * N a * P' a) / P a ^ 3) a :=
      fun a ha ↦ by
        have hP2 : HasDerivAt (fun t ↦ P t ^ 2) (2 * P a * P' a) a :=
          ((hP_d a).fun_pow 2).congr_deriv (by ring)
        refine ((hN_d a).fun_div hP2 (pow_pos (hP_pos a ha) 2).ne').congr_deriv ?_
        have hPne := (hP_pos a ha).ne'; field_simp [hPne]
    exact strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun a ha ↦ (hq_d a ha).continuousAt.continuousWithinAt)
      (fun a ha ↦ by
        rw [interior_Ioi] at ha; rw [(hq_d a ha).deriv]
        refine div_neg_of_neg_of_pos ?_ (pow_pos (hP_pos a ha) 3)
        set u : ℝ := a * L; set v : ℝ := a * z; set c : ℝ := κ * L
        have hu_pos : 0 < u := mul_pos ha hL; have hv_pos : 0 < v := mul_pos ha hz_pos
        have hsh_u : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu_pos
        have hsh_v : 0 < Real.sinh v := Real.sinh_pos_iff.mpr hv_pos
        have hN_le : N' a * Real.sinh u ≤ (Real.sinh u + u * Real.cosh u) * Real.sinh v := by
          have := mul_cosh_mul_sinh_le hv_pos (mul_le_mul_of_nonneg_left hz_le ha.le)
          dsimp [N', u, v] at *; linarith
        have hstep1 : L * Real.sinh u * (N' a * P a - 2 * N a * P' a) ≤
            Real.sinh v * ((Real.sinh u + u * Real.cosh u) * (u * Real.cosh u + c * Real.sinh u) -
              2 * u * Real.sinh u * ((1 + c) * Real.cosh u + u * Real.sinh u)) := by
          have hLP : L * P a = u * Real.cosh u + c * Real.sinh u := by dsimp [P, u, c]; ring
          have hP' : P' a = (1 + c) * Real.cosh u + u * Real.sinh u := rfl
          calc L * Real.sinh u * (N' a * P a - 2 * N a * P' a)
              = (N' a * Real.sinh u) * (L * P a) - 2 * (u * Real.sinh v) * Real.sinh u * P' a := by
                dsimp [N, u, v]; ring
            _ ≤ ((Real.sinh u + u * Real.cosh u) * Real.sinh v) * (L * P a) -
                  2 * (u * Real.sinh v) * Real.sinh u * P' a := by
                linarith [mul_le_mul_of_nonneg_right hN_le (mul_pos hL (hP_pos a ha)).le]
            _ = _ := by rw [hLP, hP']; ring
        have hneg_rhs : (Real.sinh u + u * Real.cosh u) * (u * Real.cosh u + c * Real.sinh u) -
            2 * u * Real.sinh u * ((1 + c) * Real.cosh u + u * Real.sinh u) < 0 := by
          rw [show (Real.sinh u + u * Real.cosh u) * (u * Real.cosh u + c * Real.sinh u) -
              2 * u * Real.sinh u * ((1 + c) * Real.cosh u + u * Real.sinh u) =
              u * (u - Real.sinh u * Real.cosh u) - u ^ 2 * Real.sinh u ^ 2 +
                c * Real.sinh u * (Real.sinh u - u * Real.cosh u) by
            linear_combination u ^ 2 * Real.cosh_sq_sub_sinh_sq u]
          linarith [mul_neg_of_pos_of_neg hu_pos (sub_neg.mpr (id_lt_sinh_mul_cosh hu_pos)),
            mul_pos (pow_pos hu_pos 2) (pow_pos hsh_u 2),
            mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg hκ hL.le) hsh_u.le)
              (sub_neg.mpr (sinh_lt_mul_cosh hu_pos)).le]
        exact neg_of_mul_neg_right (lt_of_le_of_lt hstep1 (mul_neg_of_pos_of_neg hsh_v hneg_rhs))
          (mul_pos hL hsh_u).le)
  have hF_d : ∀ κ ∈ Ici (0 : ℝ),
      HasDerivAt (fun k ↦ ripeningJointSplit D L k r s .left .ripe x .unripe)
        (r / (s - r) * (Real.sqrt (s / D) * Real.sinh (Real.sqrt (s / D) * z) /
            (Real.sqrt (s / D) * Real.cosh (Real.sqrt (s / D) * L) +
              κ * Real.sinh (Real.sqrt (s / D) * L)) ^ 2 -
          Real.sqrt (r / D) * Real.sinh (Real.sqrt (r / D) * z) /
            (Real.sqrt (r / D) * Real.cosh (Real.sqrt (r / D) * L) +
              κ * Real.sinh (Real.sqrt (r / D) * L)) ^ 2)) κ := fun κ hκ ↦ by
    rw [show (fun k ↦ ripeningJointSplit D L k r s .left .ripe x .unripe) = fun k ↦
      r / (s - r) * (decoupledRobinMode D L k r .left x - decoupledRobinMode D L k s .left x) from
      funext fun k ↦ ripeningJointSplit_left_ripe_unripe_eq D L k r s x]
    exact (((hmode_d hr hκ).fun_sub (hmode_d hs hκ)).const_mul (r / (s - r))).congr_deriv (by ring)
  exact strictAntiOn_of_deriv_neg (convex_Ici 0)
    (fun κ hκ ↦ (hF_d κ hκ).continuousAt.continuousWithinAt)
    (fun κ hκ ↦ by
      rw [interior_Ici] at hκ; rw [(hF_d κ hκ.le).deriv]
      have har := Real.sqrt_pos.mpr (div_pos hr hD); have has := Real.sqrt_pos.mpr (div_pos hs hD)
      have hfa := hflux_anti hκ.le
      rcases lt_or_gt_of_ne hrs with hlt | hgt
      · exact mul_neg_of_pos_of_neg (div_pos hr (sub_pos.mpr hlt))
          (sub_neg.mpr (hfa har has (Real.sqrt_lt_sqrt (div_nonneg hr.le hD.le)
            (div_lt_div_of_pos_right hlt hD))))
      · exact mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg hr (sub_neg.mpr hgt))
          (sub_pos.mpr (hfa has har (Real.sqrt_lt_sqrt (div_nonneg hs.le hD.le)
            (div_lt_div_of_pos_right hgt hD)))))

private lemma exists_interior_max_of_boundary_lt {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (ha : ∃ x ∈ Ioo a b, f a < f x)
    (hb : ∃ x ∈ Ioo a b, f b < f x) :
    ∃ x₀ ∈ Ioo a b, (∀ x ∈ Icc a b, f x ≤ f x₀) ∧ f a < f x₀ ∧ f b < f x₀ := by
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab.le⟩ hcont
  obtain ⟨xa, hxa, hfa⟩ := ha; obtain ⟨xb, hxb, hfb⟩ := hb
  have hgt_a : f a < f x₀ := hfa.trans_le (hx₀_max ⟨hxa.1.le, hxa.2.le⟩)
  have hgt_b : f b < f x₀ := hfb.trans_le (hx₀_max ⟨hxb.1.le, hxb.2.le⟩)
  exact ⟨x₀, ⟨lt_of_le_of_ne hx₀_mem.1 (by rintro rfl; linarith),
    lt_of_le_of_ne hx₀_mem.2 (by rintro rfl; linarith)⟩, fun x hx ↦ hx₀_max hx, hgt_a, hgt_b⟩

private lemma exists_lt_of_hasDerivAt_neg {f : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (hd : HasDerivAt f d b) (hneg : d < 0) : ∃ x ∈ Ioo a b, f b < f x := by
  have hslope : Tendsto (slope f b) (𝓝[<] b) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono b fun _ hx ↦ (mem_Iio.mp hx).ne)
  obtain ⟨x, hx_slope, hx_mem⟩ :=
    ((hslope.eventually (gt_mem_nhds hneg)).and (Ioo_mem_nhdsLT hab)).exists
  rw [slope_def_field] at hx_slope
  have hxb : x - b < 0 := sub_neg.mpr hx_mem.2
  have hnum := mul_pos_of_neg_of_neg hx_slope hxb
  rw [div_mul_cancel₀ _ hxb.ne] at hnum; exact ⟨x, hx_mem, by linarith⟩

private lemma exists_lt_of_deriv_zero_deriv2_pos {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc2 : ContDiff ℝ 2 f) (hd1 : deriv f b = 0) (hd2 : 0 < deriv (deriv f) b) :
    ∃ x ∈ Ioo a b, f b < f x := by
  have hslope : Tendsto (slope (deriv f) b) (𝓝[<] b) (𝓝 (deriv (deriv f) b)) :=
    (hasDerivAt_iff_tendsto_slope.mp (hc2.differentiable_deriv_two b).hasDerivAt).mono_left
      (nhdsWithin_mono b fun _ hx ↦ (mem_Iio.mp hx).ne)
  have hneg_near : ∀ᶠ x in 𝓝[<] b, deriv f x < 0 := by
    filter_upwards [hslope.eventually (lt_mem_nhds hd2), self_mem_nhdsWithin] with x hx hxb
    have hxb' : x - b < 0 := sub_neg.mpr (mem_Iio.mp hxb)
    rw [slope_def_field, hd1, sub_zero] at hx
    have := mul_neg_of_pos_of_neg hx hxb'; rwa [div_mul_cancel₀ _ hxb'.ne] at this
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := Metric.mem_nhdsWithin_iff.mp
    (Filter.inter_mem hneg_near (Ioo_mem_nhdsLT hab))
  let t : ℝ := b - δ / 2
  have htb : t ∈ Ioo a b := (hδ_prop ⟨by
    rw [Metric.mem_ball, Real.dist_eq, show t - b = -(δ / 2) by dsimp [t]; ring, abs_neg,
      abs_of_pos (half_pos hδ_pos)]; linarith, by simp only [mem_Iio, t]; linarith⟩).2
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope f (deriv f) htb.2
    hc2.continuous.continuousOn (fun z _ ↦ (hc2.differentiable (by decide) z).hasDerivAt)
  have hξ_ball : ξ ∈ Metric.ball b δ ∩ Iio b :=
    ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hξ_mem.2)]
        have h1 : b - δ / 2 < ξ := hξ_mem.1; linarith, hξ_mem.2⟩
  have hbt : 0 < b - t := sub_pos.mpr htb.2
  have hmul := mul_neg_of_neg_of_pos (hδ_prop hξ_ball).1 hbt
  rw [hξ_eq, div_mul_cancel₀ _ hbt.ne'] at hmul; exact ⟨t, htb, by linarith⟩

/-- Non-monotonicity in `x` of `ripeningDirichletJointSplit` (`main.tex:317`): for all
`D, L, r, s > 0` with `r ≠ s`, the global maximum on `[-L / 2, L / 2]` lies in `(-L / 2, L / 2)`.
-/
theorem exists_interior_max_ripeningDirichletJointSplit_left_ripe_unripe {D L r s : ℝ}
    (hD : 0 < D) (hL : 0 < L) (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) :
    ∃ x₀ ∈ Ioo (-L / 2) (L / 2),
      (∀ x ∈ Icc (-L / 2) (L / 2),
        ripeningDirichletJointSplit D L r s .left .ripe x .unripe ≤
          ripeningDirichletJointSplit D L r s .left .ripe x₀ .unripe) ∧
      ripeningDirichletJointSplit D L r s .left .ripe (-L / 2) .unripe <
        ripeningDirichletJointSplit D L r s .left .ripe x₀ .unripe ∧
      ripeningDirichletJointSplit D L r s .left .ripe (L / 2) .unripe <
        ripeningDirichletJointSplit D L r s .left .ripe x₀ .unripe := by
  have h0_pos := ripeningDirichletJointSplit_left_ripe_unripe_pos hD hL hr hs hrs
    (x := 0) ⟨by linarith, by linarith⟩
  have hfa : ripeningDirichletJointSplit D L r s .left .ripe (-L / 2) .unripe = 0 := by
    rw [ripeningDirichletJointSplit_left_ripe_unripe_eq,
      show decoupledDirichletMode D L r .left (-L / 2) = 1 from
        ((isDirichletSplitBC_iff ..).mp (isDirichletSplitBC_decoupledDirichletMode hD hL hr.le)
          .left).1,
      show decoupledDirichletMode D L s .left (-L / 2) = 1 from
        ((isDirichletSplitBC_iff ..).mp (isDirichletSplitBC_decoupledDirichletMode hD hL hs.le)
          .left).1, sub_self, mul_zero]
  have hfb := ripeningDirichletJointSplit_left_ripe_unripe_at_pos_half hD hL hr.le hs.le
  exact exists_interior_max_of_boundary_lt (by linarith)
    (contDiff_ripeningDirichletJointSplit D L r s .left .ripe .unripe).continuous.continuousOn
    ⟨0, ⟨by linarith, by linarith⟩, by linarith⟩ ⟨0, ⟨by linarith, by linarith⟩, by linarith⟩

/-- Non-monotonicity in `x` of `ripeningJointSplit` for every `κ > 0` (`main.tex:317`, Fig. 1a):
the global maximum on `[-L / 2, L / 2]` lies strictly in `(-L / 2, L / 2)`. -/
theorem exists_interior_max_ripeningJointSplit_left_ripe_unripe_of_kappa_pos {D L kappa r s : ℝ}
    (hD : 0 < D) (hL : 0 < L) (hkappa : 0 < kappa) (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) :
    ∃ x₀ ∈ Ioo (-L / 2) (L / 2),
      (∀ x ∈ Icc (-L / 2) (L / 2),
        ripeningJointSplit D L kappa r s .left .ripe x .unripe ≤
          ripeningJointSplit D L kappa r s .left .ripe x₀ .unripe) ∧
      ripeningJointSplit D L kappa r s .left .ripe (-L / 2) .unripe <
        ripeningJointSplit D L kappa r s .left .ripe x₀ .unripe ∧
      ripeningJointSplit D L kappa r s .left .ripe (L / 2) .unripe <
        ripeningJointSplit D L kappa r s .left .ripe x₀ .unripe := by
  have hfc2 := contDiff_ripeningJointSplit D L kappa r s .left .ripe .unripe
  have hfa := ripeningJointSplit_left_ripe_unripe_at_neg_half hD hL hkappa.le hr.le hs.le
  have h0_pos := ripeningJointSplit_left_ripe_unripe_pos hD hL hkappa.le hr hs hrs
    (x := 0) ⟨by linarith, by linarith⟩
  have hfb_pos := ripeningJointSplit_left_ripe_unripe_pos hD hL hkappa.le hr hs hrs
    (x := L / 2) ⟨by linarith, le_rfl⟩
  have hrobin := ((isRobinSplitBC_iff ..).mp
    (isRobinSplitBC_ripeningJointSplit hD hL hkappa.le hr.le hs.le hrs .ripe .unripe)).2.1
  exact exists_interior_max_of_boundary_lt (by linarith) hfc2.continuous.continuousOn
    ⟨0, ⟨by linarith, by linarith⟩, by linarith⟩
    (exists_lt_of_hasDerivAt_neg (by linarith)
      (hfc2.differentiable (by decide) (L / 2)).hasDerivAt (by linarith [mul_pos hkappa hfb_pos]))

/-- Zero-slope right-boundary condition for the conditional splitting probability (Fig. 1b):
`∂_x Π(R | -L / 2; x, U)|_{x = L / 2} = 0` for every `κ ≥ 0`. -/
theorem deriv_condSplitPointwise_ripeningJointSplit_left_ripe_unripe_at_pos_half
    {D L kappa r s : ℝ} (hD : 0 < D) (hL : 0 < L) (hkappa : 0 ≤ kappa) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hrs : r ≠ s) :
    deriv (fun x ↦ condSplitPointwise Measure.count (ripeningJointSplit D L kappa r s)
      .left .ripe x .unripe) (L / 2) = 0 := by
  let u : ℝ → ℝ := fun x ↦ ripeningJointSplit D L kappa r s .left .ripe x .unripe
  let m : ℝ → ℝ := fun x ↦ decoupledRobinMode D L kappa 0 .left x
  rw [show (fun x ↦ condSplitPointwise Measure.count (ripeningJointSplit D L kappa r s)
      .left .ripe x .unripe) = fun x ↦ u x / m x from
    funext fun x ↦ by rw [condSplitPointwise_apply, marginalSplit_ripeningJointSplit]]
  have hm_pos : 0 < m (L / 2) := by
    change 0 < decoupledRobinMode D L kappa 0 .left (L / 2)
    rw [decoupledRobinMode_zero]; simp only [sub_self, mul_zero, add_zero]; positivity
  have hd := (((contDiff_ripeningJointSplit D L kappa r s .left .ripe .unripe).differentiable
    (by decide) (L / 2)).hasDerivAt.fun_div
    ((contDiff_decoupledRobinMode D L kappa 0 .left).differentiable
      (by decide) (L / 2)).hasDerivAt hm_pos.ne').deriv
  have hu_bc := ((isRobinSplitBC_iff ..).mp
    (isRobinSplitBC_ripeningJointSplit hD hL hkappa hr hs hrs .ripe .unripe)).2.1
  have hm_bc := ((isRobinSplitBC_iff ..).mp
    (isRobinSplitBC_decoupledRobinMode hD hL hkappa le_rfl)).2.1
  rw [hd, show deriv u (L / 2) * m (L / 2) - u (L / 2) * deriv m (L / 2) = 0 by
    linear_combination m (L / 2) * hu_bc - u (L / 2) * hm_bc, zero_div]

/-- Explicit formula for `D * ∂_x^2 Π(-L / 2, R | x, U)` from the spectral ODE. -/
theorem deriv2_ripeningJointSplit_left_ripe_unripe_eq {D L kappa r s : ℝ}
    (hD : 0 < D) (hr : 0 ≤ r) (hs : 0 ≤ s) (x : ℝ) :
    D * deriv (deriv (fun z ↦ ripeningJointSplit D L kappa r s .left .ripe z .unripe)) x =
      r / (s - r) * (r * decoupledRobinMode D L kappa r .left x -
        s * decoupledRobinMode D L kappa s .left x) := by
  rw [show (fun z ↦ ripeningJointSplit D L kappa r s .left .ripe z .unripe) = fun z ↦
    r / (s - r) * (decoupledRobinMode D L kappa r .left z -
      decoupledRobinMode D L kappa s .left z) from
    funext fun z ↦ ripeningJointSplit_left_ripe_unripe_eq D L kappa r s z]
  have hr2 := contDiff_decoupledRobinMode D L kappa r .left
  have hs2 := contDiff_decoupledRobinMode D L kappa s .left
  rw [show deriv (fun z ↦ r / (s - r) * (decoupledRobinMode D L kappa r .left z -
      decoupledRobinMode D L kappa s .left z)) = fun z ↦ r / (s - r) *
      (deriv (decoupledRobinMode D L kappa r .left) z -
        deriv (decoupledRobinMode D L kappa s .left) z) from
    funext fun z ↦ (((hr2.differentiable (by decide) z).hasDerivAt.fun_sub
      (hs2.differentiable (by decide) z).hasDerivAt).const_mul _).deriv,
    (((hr2.differentiable_deriv_two x).hasDerivAt.fun_sub
      (hs2.differentiable_deriv_two x).hasDerivAt).const_mul (r / (s - r))).deriv]
  have hode_r := decoupledRobinMode_ode (L := L) (kappa := kappa) hD hr .left x
  have hode_s := decoupledRobinMode_ode (L := L) (kappa := kappa) hD hs .left x
  linear_combination (r / (s - r)) * hode_r - (r / (s - r)) * hode_s

/-- Non-monotonicity of `x ↦ Π(R | -L / 2; x, U)` for any `κ ≥ 0` (including `κ = 0`, where
conditional and joint probabilities coincide) whenever `∂_x^2 Π(-L / 2, R | x, U)|_{x = L/2} > 0`
(`main.tex:318`, Fig. 1b). -/
theorem exists_interior_max_condSplitPointwise_ripeningJointSplit_of_deriv2_pos
    {D L kappa r s : ℝ} (hD : 0 < D) (hL : 0 < L) (hkappa : 0 ≤ kappa) (hr : 0 < r) (hs : 0 < s)
    (hrs : r ≠ s)
    (hd2_pos : 0 < deriv (deriv (fun z ↦ ripeningJointSplit D L kappa r s .left .ripe z .unripe))
      (L / 2)) :
    ∃ x₀ ∈ Ioo (-L / 2) (L / 2),
      (∀ x ∈ Icc (-L / 2) (L / 2),
        condSplitPointwise Measure.count (ripeningJointSplit D L kappa r s)
            .left .ripe x .unripe ≤
          condSplitPointwise Measure.count (ripeningJointSplit D L kappa r s)
            .left .ripe x₀ .unripe) ∧
      condSplitPointwise Measure.count (ripeningJointSplit D L kappa r s)
          .left .ripe (-L / 2) .unripe <
        condSplitPointwise Measure.count (ripeningJointSplit D L kappa r s)
          .left .ripe x₀ .unripe ∧
      condSplitPointwise Measure.count (ripeningJointSplit D L kappa r s)
          .left .ripe (L / 2) .unripe <
        condSplitPointwise Measure.count (ripeningJointSplit D L kappa r s)
          .left .ripe x₀ .unripe := by
  let u : ℝ → ℝ := fun x ↦ ripeningJointSplit D L kappa r s .left .ripe x .unripe
  let m : ℝ → ℝ := fun x ↦ decoupledRobinMode D L kappa 0 .left x
  have hu_c2 := contDiff_ripeningJointSplit D L kappa r s .left .ripe .unripe
  have hm_c2 := contDiff_decoupledRobinMode D L kappa 0 .left
  have hm_pos : ∀ x ∈ Icc (-L / 2) (L / 2), 0 < m x := fun x hx ↦ by
    change 0 < decoupledRobinMode D L kappa 0 .left x
    rw [decoupledRobinMode_zero]; exact div_pos (by nlinarith [hx.2]) (by positivity)
  have hc_cont : ContinuousOn (fun x ↦ condSplitPointwise Measure.count
      (ripeningJointSplit D L kappa r s) .left .ripe x .unripe) (Icc (-L / 2) (L / 2)) := by
    rw [show (fun x ↦ condSplitPointwise Measure.count (ripeningJointSplit D L kappa r s)
        .left .ripe x .unripe) = fun x ↦ u x / m x from
      funext fun x ↦ by rw [condSplitPointwise_apply, marginalSplit_ripeningJointSplit]]
    exact hu_c2.continuous.continuousOn.div hm_c2.continuous.continuousOn
      fun x hx ↦ (hm_pos x hx).ne'
  let h : ℝ → ℝ := fun x ↦ u x * m (L / 2) - u (L / 2) * m x
  have hh_d1_eq : deriv h = fun x ↦ deriv u x * m (L / 2) - u (L / 2) * deriv m x := funext fun x ↦
    (((hu_c2.differentiable (by decide) x).hasDerivAt.mul_const _).fun_sub
      ((hm_c2.differentiable (by decide) x).hasDerivAt.const_mul _)).deriv
  have hh_d1 : deriv h (L / 2) = 0 := by
    rw [hh_d1_eq]; dsimp only
    have hu_bc := ((isRobinSplitBC_iff ..).mp
      (isRobinSplitBC_ripeningJointSplit hD hL hkappa hr.le hs.le hrs .ripe .unripe)).2.1
    have hm_bc := ((isRobinSplitBC_iff ..).mp
      (isRobinSplitBC_decoupledRobinMode hD hL hkappa le_rfl)).2.1
    linear_combination m (L / 2) * hu_bc - u (L / 2) * hm_bc
  have hh_d2 : 0 < deriv (deriv h) (L / 2) := by
    rw [hh_d1_eq,
      (((hu_c2.differentiable_deriv_two (L / 2)).hasDerivAt.mul_const (m (L / 2))).fun_sub
        ((hm_c2.differentiable_deriv_two (L / 2)).hasDerivAt.const_mul (u (L / 2)))).deriv]
    have hm_d2 : deriv (deriv m) (L / 2) = 0 := by
      have hode := decoupledRobinMode_ode (L := L) (kappa := kappa) hD le_rfl .left (L / 2)
      rw [zero_mul] at hode; exact (mul_eq_zero.mp hode).resolve_left hD.ne'
    rw [hm_d2, mul_zero, sub_zero]
    exact mul_pos hd2_pos (hm_pos (L / 2) (right_mem_Icc.mpr (by linarith)))
  obtain ⟨x₁, hx₁_Ioo, hx₁_gt⟩ := exists_lt_of_deriv_zero_deriv2_pos (by linarith : -L / 2 < L / 2)
    ((hu_c2.mul contDiff_const).sub (contDiff_const.mul hm_c2)) hh_d1 hh_d2
  have hcx₁ : condSplitPointwise Measure.count (ripeningJointSplit D L kappa r s)
      .left .ripe (L / 2) .unripe <
      condSplitPointwise Measure.count (ripeningJointSplit D L kappa r s)
        .left .ripe x₁ .unripe := by
    simp only [condSplitPointwise_apply, marginalSplit_ripeningJointSplit]
    rw [div_lt_div_iff₀ (hm_pos (L / 2) (right_mem_Icc.mpr (by linarith)))
      (hm_pos x₁ ⟨hx₁_Ioo.1.le, hx₁_Ioo.2.le⟩)]
    have hhb : h (L / 2) = 0 := by dsimp [h]; ring
    dsimp [h, u, m] at hx₁_gt hhb ⊢; linarith
  have hca := condSplitPointwise_ripeningJointSplit_left_ripe_unripe_at_neg_half
    hD hL hkappa hr.le hs.le
  have hc0 := condSplitPointwise_ripeningJointSplit_left_ripe_unripe_pos
    hD hL hkappa hr hs hrs (x := 0) ⟨by linarith, by linarith⟩
  exact exists_interior_max_of_boundary_lt (by linarith) hc_cont
    ⟨0, ⟨by linarith, by linarith⟩, by linarith⟩ ⟨x₁, hx₁_Ioo, hcx₁⟩

private lemma exists_L_deriv2_pos_for_all_kappa {D r s : ℝ} (hD : 0 < D) (hr : 0 < r)
    (hs : 0 < s) (hrs : r ≠ s) :
    ∃ L₀ > 0, ∀ L ≥ L₀, ∀ kappa ≥ 0,
      0 < deriv (deriv (fun z ↦ ripeningJointSplit D L kappa r s .left .ripe z .unripe))
        (L / 2) := by
  have horder : ∀ {α β : ℝ}, 0 < α → α < β →
      ∃ L₀ > 0, ∀ L ≥ L₀, ∀ kappa ≥ 0,
        β * decoupledRobinMode D L kappa β .left (L / 2) <
          α * decoupledRobinMode D L kappa α .left (L / 2) := fun {α β} hα hαβ ↦ by
    have hβ : 0 < β := hα.trans hαβ
    set a := Real.sqrt (α / D); set b := Real.sqrt (β / D)
    have ha : 0 < a := Real.sqrt_pos.mpr (div_pos hα hD)
    have hb : 0 < b := Real.sqrt_pos.mpr (div_pos hβ hD)
    have hab : a < b := Real.sqrt_lt_sqrt (div_nonneg hα.le hD.le) (div_lt_div_of_pos_right hαβ hD)
    let C : ℝ := max (4 * β / α) (4 * β * b / (α * a)) + 1
    refine ⟨max (1 / a) (Real.log C / (b - a)) + 1, by positivity, fun L hL kappa hkappa ↦ ?_⟩
    have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL
    have haL : 1 ≤ a * L := by
      have h1 : 1 / a ≤ L := le_trans (le_trans (le_max_left _ _) (by linarith)) hL
      rwa [div_le_iff₀ ha, mul_comm] at h1
    have hbL : 1 ≤ b * L := le_trans haL (mul_le_mul_of_nonneg_right hab.le hL_pos.le)
    have hexp_ge : C ≤ Real.exp ((b - a) * L) := by
      have h1 : Real.log C / (b - a) ≤ L := le_trans (le_trans (le_max_right _ _) (by linarith)) hL
      rw [div_le_iff₀ (sub_pos.mpr hab)] at h1
      simpa [Real.exp_log (by positivity : 0 < C), mul_comm] using Real.exp_le_exp.mpr h1
    have hexp_mul : Real.exp ((b - a) * L) * Real.exp (a * L) = Real.exp (b * L) := by
      rw [← Real.exp_add]; congr 1; ring
    have hcosh_r : β * Real.cosh (a * L) < α * Real.cosh (b * L) := by
      have hca : Real.cosh (a * L) ≤ Real.exp (a * L) := by
        rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : -(a * L) ≤ a * L)]
      have hcb : Real.exp (b * L) / 2 ≤ Real.cosh (b * L) := by
        rw [Real.cosh_eq]; linarith [Real.exp_pos (-(b * L))]
      have h1 : 4 * β / α < Real.exp ((b - a) * L) := by
        dsimp [C] at hexp_ge; linarith [le_max_left (4 * β / α) (4 * β * b / (α * a))]
      have h2 := mul_lt_mul_of_pos_right h1 (mul_pos hα (Real.exp_pos (a * L)))
      rw [show 4 * β / α * (α * Real.exp (a * L)) = 4 * β * Real.exp (a * L) by field_simp [hα.ne'],
        show Real.exp ((b - a) * L) * (α * Real.exp (a * L)) = α * Real.exp (b * L) by
          rw [← hexp_mul]; ring] at h2
      calc β * Real.cosh (a * L) ≤ β * Real.exp (a * L) := mul_le_mul_of_nonneg_left hca hβ.le
        _ < α * (Real.exp (b * L) / 2) := by linarith [mul_pos hβ (Real.exp_pos (a * L))]
        _ ≤ α * Real.cosh (b * L) := mul_le_mul_of_nonneg_left hcb hα.le
    have hsinh_r : β * b * Real.sinh (a * L) < α * a * Real.sinh (b * L) := by
      have hsa : Real.sinh (a * L) ≤ Real.exp (a * L) := by
        rw [Real.sinh_eq]; linarith [Real.exp_pos (a * L), Real.exp_pos (-(a * L))]
      have h1 : 4 * β * b / (α * a) < Real.exp ((b - a) * L) := by
        dsimp [C] at hexp_ge; linarith [le_max_right (4 * β / α) (4 * β * b / (α * a))]
      have h2 := mul_lt_mul_of_pos_right h1 (mul_pos (mul_pos hα ha) (Real.exp_pos (a * L)))
      rw [show 4 * β * b / (α * a) * (α * a * Real.exp (a * L)) = 4 * β * b * Real.exp (a * L) by
          field_simp [hα.ne', ha.ne'],
        show Real.exp ((b - a) * L) * (α * a * Real.exp (a * L)) = α * a * Real.exp (b * L) by
          rw [← hexp_mul]; ring] at h2
      calc β * b * Real.sinh (a * L) ≤ β * b * Real.exp (a * L) :=
            mul_le_mul_of_nonneg_left hsa (mul_pos hβ hb).le
        _ < α * a * (Real.exp (b * L) / 4) := by linarith
        _ ≤ α * a * Real.sinh (b * L) :=
            mul_le_mul_of_nonneg_left (quarter_exp_le_sinh hbL) (mul_pos hα ha).le
    rw [decoupledRobinMode_of_pos hα, decoupledRobinMode_of_pos hβ]; dsimp only
    simp only [sub_self, mul_zero, Real.cosh_zero, Real.sinh_zero, mul_one, add_zero]
    have hda : 0 < a * Real.cosh (a * L) + kappa * Real.sinh (a * L) := by
      linarith [mul_pos ha (Real.cosh_pos (a * L)),
        mul_nonneg hkappa (Real.sinh_nonneg_iff.mpr (mul_nonneg ha.le hL_pos.le))]
    have hdb : 0 < b * Real.cosh (b * L) + kappa * Real.sinh (b * L) := by
      linarith [mul_pos hb (Real.cosh_pos (b * L)),
        mul_nonneg hkappa (Real.sinh_nonneg_iff.mpr (mul_nonneg hb.le hL_pos.le))]
    rw [mul_div_assoc', mul_div_assoc', div_lt_div_iff₀ hdb hda]
    have hmul1 : β * b * (a * Real.cosh (a * L)) < α * a * (b * Real.cosh (b * L)) := by
      nlinarith [mul_pos ha hb]
    linarith [mul_le_mul_of_nonneg_left hsinh_r.le hkappa]
  rcases lt_or_gt_of_ne hrs with hlt | hgt
  · obtain ⟨L₀, hL₀, hprop⟩ := horder hr hlt
    refine ⟨L₀, hL₀, fun L hL kappa hkappa ↦ pos_of_mul_pos_right ?_ hD.le⟩
    rw [deriv2_ripeningJointSplit_left_ripe_unripe_eq hD hr.le hs.le]
    exact mul_pos (div_pos hr (sub_pos.mpr hlt)) (sub_pos.mpr (hprop L hL kappa hkappa))
  · obtain ⟨L₀, hL₀, hprop⟩ := horder hs hgt
    refine ⟨L₀, hL₀, fun L hL kappa hkappa ↦ pos_of_mul_pos_right ?_ hD.le⟩
    rw [deriv2_ripeningJointSplit_left_ripe_unripe_eq hD hr.le hs.le]
    exact mul_pos_of_neg_of_neg (div_neg_of_pos_of_neg hr (sub_neg.mpr hgt))
      (sub_neg.mpr (hprop L hL kappa hkappa))

/-- Large-domain non-monotonicity of `x ↦ Π(R | -L / 2; x, U)` for ALL `κ ≥ 0`
(`main.tex:318`, Fig. 1b): for any `D, r, s > 0` with `r ≠ s`, there exists `L₀ > 0` such that
for all `L ≥ L₀` and all `κ ≥ 0`, `x ↦ Π(R | -L / 2; x, U)` attains a strict interior maximum on
`(-L / 2, L / 2)`. -/
theorem exists_L_interior_max_condSplitPointwise_ripeningJointSplit {D r s : ℝ}
    (hD : 0 < D) (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) :
    ∃ L₀ > 0, ∀ L ≥ L₀, ∀ kappa ≥ 0,
      ∃ x₀ ∈ Ioo (-L / 2) (L / 2),
        (∀ x ∈ Icc (-L / 2) (L / 2),
          condSplitPointwise Measure.count (ripeningJointSplit D L kappa r s)
              .left .ripe x .unripe ≤
            condSplitPointwise Measure.count (ripeningJointSplit D L kappa r s)
              .left .ripe x₀ .unripe) ∧
        condSplitPointwise Measure.count (ripeningJointSplit D L kappa r s)
            .left .ripe (-L / 2) .unripe <
          condSplitPointwise Measure.count (ripeningJointSplit D L kappa r s)
            .left .ripe x₀ .unripe ∧
        condSplitPointwise Measure.count (ripeningJointSplit D L kappa r s)
            .left .ripe (L / 2) .unripe <
          condSplitPointwise Measure.count (ripeningJointSplit D L kappa r s)
            .left .ripe x₀ .unripe := by
  obtain ⟨L₀, hL₀, hderiv2⟩ := exists_L_deriv2_pos_for_all_kappa hD hr hs hrs
  exact ⟨L₀, hL₀, fun L hL kappa hkappa ↦
    exists_interior_max_condSplitPointwise_ripeningJointSplit_of_deriv2_pos hD
      (lt_of_lt_of_le hL₀ hL) hkappa hr hs hrs (hderiv2 L hL kappa hkappa)⟩

/-- Vanishing-diffusivity factorization (`\eqref{eq:decoupled_factorisation}`): as `D → 0⁺` for
`x ∈ (-L / 2, L / 2)`, `ripeningJointSplit` converges to `δ_{y_exit, S} * mode(0)`. -/
theorem tendsto_ripeningJointSplit_zero_diffusivity {L kappa r s : ℝ}
    (hL : 0 < L) (hkappa : 0 ≤ kappa) (hr : 0 < r) (hs : 0 < s)
    (side : SplitSide) (y_exit : RipeningState) {x : ℝ} (hx : x ∈ Ioo (-L / 2) (L / 2))
    (y : RipeningState) :
    Tendsto (fun D ↦ ripeningJointSplit D L kappa r s side y_exit x y) (𝓝[>] 0)
      (𝓝 ((if y_exit = .spoiled then 1 else 0) * decoupledRobinMode 1 L kappa 0 side x)) := by
  simp_rw [ripeningJointSplit_def, ← ripeningLeftEig_zero_eq_ite r s y_exit]
  exact tendsto_spectralRobinJointSplit_zero_diffusivity hL hkappa (ripeningEigval_zero r s)
    (ripeningEigval_succ_pos hr hs) (ripeningRightEig_zero r s) side y_exit hx y
    (M := fun n ↦ if n < 3 then |ripeningLeftEig r s n y_exit * ripeningRightEig r s n y| else 0)
    (fun n ↦ by
      split_ifs with h
      · exact le_rfl
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt h); simp)
    (summable_of_ne_finset_zero (s := Finset.range 3) fun n hn ↦ by
      simp [Finset.mem_range.not.mp hn])

/-- As `D → 0⁺`, exiting in the transient ripe state has vanishing probability on `(-L / 2, L / 2)`.
-/
theorem tendsto_ripeningJointSplit_left_ripe_zero_diffusivity {L kappa r s : ℝ}
    (hL : 0 < L) (hkappa : 0 ≤ kappa) (hr : 0 < r) (hs : 0 < s)
    {x : ℝ} (hx : x ∈ Ioo (-L / 2) (L / 2)) (y : RipeningState) :
    Tendsto (fun D ↦ ripeningJointSplit D L kappa r s .left .ripe x y) (𝓝[>] 0) (𝓝 0) := by
  simpa using tendsto_ripeningJointSplit_zero_diffusivity hL hkappa hr hs .left .ripe hx y

/-! ### 6. Concrete Non-Vacuity Witness (Figure 1 Parameters) -/

/-- Non-vacuity witness on the Figure 1 parameter regime (`r = 1, s = 10, D = 3 / 10, L = 1`,
`main.tex:333`) at `κ = 0` and `κ = 1`. -/
theorem exists_ripeningSpoiling_witness :
    (ripeningBackwardMatrix 1 10).IsMarkovGenerator ∧
    ripeningJointSplit (3 / 10) 1 0 1 10 .left .ripe (-1 / 2) .unripe = 0 ∧
    0 < ripeningJointSplit (3 / 10) 1 0 1 10 .left .ripe 0 .unripe ∧
    0 < ripeningJointSplit (3 / 10) 1 0 1 10 .left .ripe (1 / 2) .unripe ∧
    ripeningJointSplit (3 / 10) 1 1 1 10 .left .ripe 0 .unripe <
      ripeningJointSplit (3 / 10) 1 0 1 10 .left .ripe 0 .unripe ∧
    marginalSplit Measure.count (ripeningJointSplit (3 / 10) 1 1 1 10) .left 0 .unripe = 3 / 4 ∧
    (∑ side : SplitSide, ∑ y_exit : RipeningState,
      ripeningJointSplit (3 / 10) 1 1 1 10 side y_exit 0 .unripe) = 1 ∧
    IsRobinSplitBC (-1 / 2) (1 / 2) 1 0
      (fun side x ↦ ripeningJointSplit (3 / 10) 1 1 1 10 side .ripe x .unripe) ∧
    (∃ x₀ ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      (∀ x ∈ Icc (-1 / 2 : ℝ) (1 / 2),
        ripeningJointSplit (3 / 10) 1 1 1 10 .left .ripe x .unripe ≤
          ripeningJointSplit (3 / 10) 1 1 1 10 .left .ripe x₀ .unripe) ∧
      ripeningJointSplit (3 / 10) 1 1 1 10 .left .ripe (1 / 2) .unripe <
        ripeningJointSplit (3 / 10) 1 1 1 10 .left .ripe x₀ .unripe) ∧
    (∃ x₀ ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      (∀ x ∈ Icc (-1 / 2 : ℝ) (1 / 2),
        ripeningJointSplit (3 / 10) 1 0 1 10 .left .ripe x .unripe ≤
          ripeningJointSplit (3 / 10) 1 0 1 10 .left .ripe x₀ .unripe) ∧
      ripeningJointSplit (3 / 10) 1 0 1 10 .left .ripe (1 / 2) .unripe <
        ripeningJointSplit (3 / 10) 1 0 1 10 .left .ripe x₀ .unripe) ∧
    Tendsto (fun D ↦ ripeningJointSplit D 1 1 1 10 .left .ripe 0 .unripe) (𝓝[>] 0) (𝓝 0) := by
  have hD : (0 : ℝ) < 3 / 10 := by norm_num
  have hL : (0 : ℝ) < 1 := by norm_num
  have hr : (0 : ℝ) < 1 := by norm_num
  have hs : (0 : ℝ) < 10 := by norm_num
  have hrs : (1 : ℝ) ≠ 10 := by norm_num
  have hbc : IsRobinSplitBC (-1 / 2) (1 / 2) 1 0
      (fun side x ↦ ripeningJointSplit (3 / 10) 1 1 1 10 side .ripe x .unripe) := by
    simpa using isRobinSplitBC_ripeningJointSplit hD hL (by norm_num : (0 : ℝ) ≤ 1)
      hr.le hs.le hrs .ripe .unripe
  refine ⟨isMarkovGenerator_ripeningBackwardMatrix hr.le hs.le,
    ripeningJointSplit_left_ripe_unripe_at_neg_half hD hL le_rfl hr.le hs.le,
    ripeningJointSplit_left_ripe_unripe_reflecting_pos hD hL hr hs hrs ⟨by norm_num, by norm_num⟩,
    ripeningJointSplit_left_ripe_unripe_reflecting_pos hD hL hr hs hrs ⟨by norm_num, by norm_num⟩,
    strictAntiOn_ripeningJointSplit_left_ripe_unripe_kappa hD hL hr hs hrs
      ⟨by norm_num, by norm_num⟩ (le_refl 0) (by norm_num) (by norm_num),
    by rw [marginalSplit_ripeningJointSplit, decoupledRobinMode_zero]; norm_num,
    sum_ripeningJointSplit_eq_one hL (by norm_num) 0 .unripe, hbc, ?_, ?_,
    tendsto_ripeningJointSplit_left_ripe_zero_diffusivity hL (by norm_num) hr hs
      ⟨by norm_num, by norm_num⟩ .unripe⟩
  · obtain ⟨x₀, hx₀, hmax, _, hgt⟩ :=
      exists_interior_max_ripeningJointSplit_left_ripe_unripe_of_kappa_pos hD hL hr hr hs hrs
    exact ⟨x₀, hx₀, hmax, hgt⟩
  · have hcosh_lt : 10 * Real.cosh (Real.sqrt (1 / (3 / 10))) <
        Real.cosh (Real.sqrt (10 / (3 / 10))) := by
      have ha_lt : Real.sqrt (1 / (3 / 10 : ℝ)) < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hb_gt : (5 : ℝ) < Real.sqrt (10 / (3 / 10 : ℝ)) := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hca : Real.cosh (Real.sqrt (1 / (3 / 10 : ℝ))) ≤ Real.cosh 2 := Real.cosh_le_cosh.mpr
        (by rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            exact ha_lt.le)
      have hcb : Real.cosh 5 ≤ Real.cosh (Real.sqrt (10 / (3 / 10 : ℝ))) := Real.cosh_le_cosh.mpr
        (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 5), abs_of_nonneg (Real.sqrt_nonneg _)]
            exact hb_gt.le)
      have he2 : Real.exp 2 = Real.exp 1 ^ 2 := by
        rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      have he5 : Real.exp 5 = Real.exp 1 ^ 5 := by
        rw [show (5 : ℝ) = (5 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      have hcosh2 : Real.cosh 2 < 5 := by
        rw [Real.cosh_eq, he2]
        have he_lt : Real.exp 1 < 28 / 10 := by linarith [Real.exp_one_lt_d9]
        have hexp_sq : Real.exp 1 ^ 2 < (28 / 10 : ℝ) ^ 2 := by nlinarith [Real.exp_pos 1]
        linarith [Real.exp_le_one_iff.mpr (by norm_num : (-2 : ℝ) ≤ 0)]
      have hcosh5 : (70 : ℝ) < Real.cosh 5 := by
        rw [Real.cosh_eq, he5]
        have hexp5 : (27 / 10 : ℝ) ^ 5 < Real.exp 1 ^ 5 :=
          pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num)
        linarith [Real.exp_pos (-5), show (140 : ℝ) < (27 / 10 : ℝ) ^ 5 by norm_num]
      linarith
    have hmode_half : ∀ {lam : ℝ}, 0 < lam →
        decoupledRobinMode (3 / 10) 1 0 lam .left (1 / 2) =
          1 / Real.cosh (Real.sqrt (lam / (3 / 10))) := fun {lam} hlam ↦ by
      rw [decoupledRobinMode_of_pos hlam]
      have ha : Real.sqrt (lam / (3 / 10 : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      dsimp only; simp only [sub_self, mul_zero, Real.cosh_zero, Real.sinh_zero, mul_one,
        zero_mul, add_zero, one_div]
      rw [div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
    have hd2_pos : 0 < deriv (deriv (fun z ↦
        ripeningJointSplit (3 / 10) 1 0 1 10 .left .ripe z .unripe)) (1 / 2) := by
      refine pos_of_mul_pos_right ?_ hD.le
      rw [deriv2_ripeningJointSplit_left_ripe_unripe_eq hD hr.le hs.le,
        hmode_half hr, hmode_half hs]
      have hdiff : 10 * (1 / Real.cosh (Real.sqrt (10 / (3 / 10)))) <
          1 * (1 / Real.cosh (Real.sqrt (1 / (3 / 10)))) := by
        rw [mul_one_div, one_mul, div_lt_div_iff₀ (Real.cosh_pos _) (Real.cosh_pos _)]; linarith
      exact mul_pos (by norm_num) (sub_pos.mpr hdiff)
    obtain ⟨x₀, hx₀, hmax, _, hgt⟩ :=
      exists_interior_max_condSplitPointwise_ripeningJointSplit_of_deriv2_pos
        hD hL le_rfl hr hs hrs hd2_pos
    simp_rw [condSplitPointwise_ripeningJointSplit_zero_kappa] at hmax hgt
    exact ⟨x₀, hx₀, hmax, hgt⟩

end Papers.arxiv_2508_07386

end
