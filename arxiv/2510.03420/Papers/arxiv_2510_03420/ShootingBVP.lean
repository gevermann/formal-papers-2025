module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manh Tuan Hoang and Matthias Ehrhardt,
"A Generalized Second-Order Positivity-Preserving Numerical Method for Non-Autonomous Dynamical
Systems with Applications", arXiv:2510.03420 (v1), https://arxiv.org/abs/2510.03420.
Original paper copyright (c) 2025 Manh Tuan Hoang and Matthias Ehrhardt, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2510_03420.DenominatorFamilies

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Shooting Reduction and Generalized NSFD Discretization for Nonlinear Dirichlet BVPs

This module formalizes Section 6 of Manh Tuan Hoang and Matthias Ehrhardt, *A Generalized
Second-Order Positivity-Preserving Numerical Method for Non-Autonomous Dynamical Systems with
Applications* (`arXiv:2510.03420v1`):

1. **Nonlinear two-point Dirichlet BVPs and reflection symmetry**: the positive-solution predicate
   `Papers.arxiv_2510_03420.IsPositiveDirichletBVPSol` for $u''(t) + \lambda f(u(t)) = 0$ on
   $[0, L]$ with $u(0) = u(L) = 0$ and $u(t) > 0$ on $(0, L)$, together with the full proof in Lean
   with standard axioms of midpoint reflection symmetry $u(t) = u(L - t)$ on $[0, L]$, strict
   positivity $u(t) > 0$ on $(0, L / 2]$, strict monotonicity $u'(t) > 0$ on $[0, L / 2)$,
   vanishing midpoint slope $u'(L / 2) = 0$, and global midpoint maximization
   $\max_{t \in [0, L]} u(t) = u(L / 2)$ under $\lambda > 0$ and $f(w) > 0$ for $w > 0$.
2. **Shooting IVP reduction and statement-discrepancy counterexamples**: the two-dimensional
   autonomous shooting vector field `Papers.arxiv_2510_03420.shootingRHS` and phase-space curve
   `Papers.arxiv_2510_03420.shootingCurve`, mapping $(0, L / 2)$ into the open positive orthant
   `interior (ODE.nonnegOrthant (Fin 2))` with terminal condition $y_2(L / 2) = u'(L / 2) = 0$,
   alongside explicit counterexamples to the printed formulas $u(t) = u(L / 2 - t)$ and
   $g_2(y_1, y_2) = -\lambda f(y_1) / y_2$.
3. **Production–destruction shooting system and generalized NSFD discretization**: the nonnegative
   production–destruction representation `Papers.arxiv_2510_03420.shootingProdDest` with
   $g_2(y_1, y_2) = \lambda f(y_1) / y_2$, second-derivative trajectory jet formulas, and
   unconditional positivity preservation together with $\mathcal{O}(h^3)$ local truncation error
   along `(u, u')` on $(0, L / 2)$ (`shootingGenNSFD_general_positivity_and_order_two` and
   `shootingGenNSFD_positivity_and_order_two`).
4. **Bratu Dirichlet BVP benchmark**: the convex exponential reaction
   `Papers.arxiv_2510_03420.bratuReaction` ($f(w) = e^w$), the exact analytical positive
   solution `Papers.arxiv_2510_03420.bratuBenchSol` for parameter
   `Papers.arxiv_2510_03420.bratuBenchLam` ($\lambda = 2 / \cosh^2(1 / 2)$) on $[0, 1]$, and
   joint verification of midpoint symmetry, monotonicity, positivity preservation, and second-order
   local consistency (`bratuBench_verified`).

## Main declarations

- `Papers.arxiv_2510_03420.IsPositiveDirichletBVPSol`,
  `Papers.arxiv_2510_03420.positiveDirichletBVP_symmetry_and_monotonicity`,
  `Papers.arxiv_2510_03420.positiveDirichletBVP_symm`,
  `Papers.arxiv_2510_03420.positiveDirichletBVP_pos_on_Ioc`,
  `Papers.arxiv_2510_03420.positiveDirichletBVP_deriv_pos_on_Ico`,
  `Papers.arxiv_2510_03420.positiveDirichletBVP_derivWithin_pos_on_Ico`,
  `Papers.arxiv_2510_03420.positiveDirichletBVP_deriv_mid_eq_zero`,
  `Papers.arxiv_2510_03420.positiveDirichletBVP_isMaxOn_mid`.
- `Papers.arxiv_2510_03420.shootingRHS`, `Papers.arxiv_2510_03420.shootingCurve`,
  `Papers.arxiv_2510_03420.positiveDirichletBVP_shooting_reduction`,
  `Papers.arxiv_2510_03420.bvp_printed_symmetry_and_g2_discrepancy`.
- `Papers.arxiv_2510_03420.shootingProdDest`,
  `Papers.arxiv_2510_03420.rhs_shootingProdDest_eq`,
  `Papers.arxiv_2510_03420.trajectoryJet_shootingProdDest_eq`,
  `Papers.arxiv_2510_03420.shootingExpNSFDStep`,
  `Papers.arxiv_2510_03420.shootingGenNSFD_general_positivity_and_order_two`,
  `Papers.arxiv_2510_03420.shootingGenNSFD_positivity_and_order_two`.
- `Papers.arxiv_2510_03420.bratuReaction`, `Papers.arxiv_2510_03420.bratuBenchLam`,
  `Papers.arxiv_2510_03420.bratuBenchSol`,
  `Papers.arxiv_2510_03420.isPositiveDirichletBVPSol_bratuBenchSol`,
  `Papers.arxiv_2510_03420.bratuBench_verified`.

## Source correspondence

- Source preprint: `arXiv:2510.03420v1`, Section 6:
  - `\eqref{eq:BVP}` and midpoint symmetry/monotonicity properties (pp. 15–16, lines 988–1017):
    `IsPositiveDirichletBVPSol`, `positiveDirichletBVP_symmetry_and_monotonicity`,
    `positiveDirichletBVP_symm`, `positiveDirichletBVP_pos_on_Ioc`,
    `positiveDirichletBVP_deriv_pos_on_Ico`, `positiveDirichletBVP_deriv_mid_eq_zero`,
    `positiveDirichletBVP_isMaxOn_mid`.
  - `\eqref{eq:BVP1}` (p. 15, lines 999–1007): `bratuReaction`, `bratuReaction_pos`,
    `contDiff_bratuReaction`, `convexOn_bratuReaction`, `bratuBenchLam`, `bratuBenchSol`,
    `isPositiveDirichletBVPSol_bratuBenchSol`, `bratuBench_verified`.
  - `\eqref{eq:BVP2}` and terminal slope condition (p. 16, lines 1018–1025 and 1045):
    `shootingRHS`, `shootingCurve`, `positiveDirichletBVP_shooting_reduction`.
  - `\eqref{eq:BVP3}`–`\eqref{eq:BVP4}` and NSFD application (p. 16, lines 1027–1045):
    `shootingProdDest`, `rhs_shootingProdDest_eq`, `trajectoryJet_shootingProdDest_eq`,
    `shootingExpNSFDStep`, `shootingGenNSFD_general_positivity_and_order_two`,
    `shootingGenNSFD_positivity_and_order_two`, `bvp_printed_symmetry_and_g2_discrepancy`.

## Formalization notes

- On p. 16, line 1011 (`arXiv:2510.03420v1`), symmetry about the midpoint $t = L / 2$ is printed
  as $u(t) = u(L / 2 - t)$ for $0 \le t \le L$ (which at $t = L / 2$ would equate the positive peak
  $u(L / 2) > 0$ with $u(0) = 0$, and for $t > L / 2$ evaluates $u$ outside $[0, L]$); the
  intended midpoint reflection identity is $u(t) = u(L - t)$ for $0 \le t \le L$, proved in
  `positiveDirichletBVP_symm` and contrasted on $u(t) = t(1 - t)$ in
  `bvp_printed_symmetry_and_g2_discrepancy`.
- On p. 16, line 1025 (`arXiv:2510.03420v1`), the shooting condition after `\eqref{eq:BVP2}`
  prints $v'(L / 2) = 0$, whereas $v'(L / 2) = -\lambda f(u(L / 2)) < 0$; line 1045 states the
  intended terminal condition $y_2(s, L / 2) = 0$, i.e., $v(L / 2) = u'(L / 2) = 0$, formalized
  in `positiveDirichletBVP_shooting_reduction`.
- In `\eqref{eq:BVP4}` (`arXiv:2510.03420v1`, p. 16, line 1040), the destruction factor is printed
  with a minus sign as $g_2(y_1, y_2) = -\lambda f(y_1) / y_2$, which is negative on
  $\mathrm{int}(\mathbb{R}_+^2)$ and gives
  $f_2 - y_2 g_2 = +\lambda f(y_1) \neq -\lambda f(y_1)$ when substituted into `\eqref{eq:BVP3}`
  (`bvp_printed_symmetry_and_g2_discrepancy`). Omitting the redundant minus sign gives
  $g_2(y_1, y_2) = \lambda f(y_1) / y_2 \ge 0$ in `shootingProdDest`.
-/

@[expose] public section

open Filter Function Metric Real Set
open scoped Asymptotics ContDiff Topology

namespace Papers.arxiv_2510_03420

/-! ## 1. Nonlinear Two-Point Dirichlet BVP and Midpoint Reflection Symmetry -/

section DirichletBVP

/-- A function `u : ℝ → ℝ` is a **positive solution of the nonlinear two-point Dirichlet BVP**
`u''(t) + lam * f(u(t)) = 0` on `[0, L]` if `0 < L`, `u` is `C^2` on `Icc 0 L`, solves the ODE on
`Ioo 0 L`, vanishes at both endpoints `0` and `L`, and is strictly positive on `Ioo 0 L`. -/
def IsPositiveDirichletBVPSol (f : ℝ → ℝ) (lam L : ℝ) (u : ℝ → ℝ) : Prop :=
  0 < L ∧ ContDiffOn ℝ 2 u (Icc 0 L) ∧
    (∀ t ∈ Ioo 0 L, iteratedDeriv 2 u t + lam * f (u t) = 0) ∧
    u 0 = 0 ∧ u L = 0 ∧ (∀ t ∈ Ioo 0 L, 0 < u t)

/-- Defining equality for `Papers.arxiv_2510_03420.IsPositiveDirichletBVPSol`. -/
theorem isPositiveDirichletBVPSol_def (f : ℝ → ℝ) (lam L : ℝ) (u : ℝ → ℝ) :
    IsPositiveDirichletBVPSol f lam L u =
      (0 < L ∧ ContDiffOn ℝ 2 u (Icc 0 L) ∧
        (∀ t ∈ Ioo 0 L, iteratedDeriv 2 u t + lam * f (u t) = 0) ∧
        u 0 = 0 ∧ u L = 0 ∧ (∀ t ∈ Ioo 0 L, 0 < u t)) := rfl

@[simp, grind =]
theorem isPositiveDirichletBVPSol_iff {f : ℝ → ℝ} {lam L : ℝ} {u : ℝ → ℝ} :
    IsPositiveDirichletBVPSol f lam L u ↔
      0 < L ∧ ContDiffOn ℝ 2 u (Icc 0 L) ∧
        (∀ t ∈ Ioo 0 L, iteratedDeriv 2 u t + lam * f (u t) = 0) ∧
        u 0 = 0 ∧ u L = 0 ∧ (∀ t ∈ Ioo 0 L, 0 < u t) := Iff.rfl

/-- Strict positivity `0 < L` of the interval length for a positive Dirichlet BVP solution. -/
theorem IsPositiveDirichletBVPSol.length_pos {f : ℝ → ℝ} {lam L : ℝ} {u : ℝ → ℝ}
    (hu : IsPositiveDirichletBVPSol f lam L u) : 0 < L := hu.1

/-- `C^2` regularity on `Icc 0 L` of a positive Dirichlet BVP solution. -/
theorem IsPositiveDirichletBVPSol.contDiffOn {f : ℝ → ℝ} {lam L : ℝ} {u : ℝ → ℝ}
    (hu : IsPositiveDirichletBVPSol f lam L u) : ContDiffOn ℝ 2 u (Icc 0 L) := hu.2.1

/-- Interior differential equation `iteratedDeriv 2 u t = -lam * f (u t)` on `Ioo 0 L`. -/
theorem IsPositiveDirichletBVPSol.iteratedDeriv_two_eq {f : ℝ → ℝ} {lam L : ℝ} {u : ℝ → ℝ}
    (hu : IsPositiveDirichletBVPSol f lam L u) {t : ℝ} (ht : t ∈ Ioo 0 L) :
    iteratedDeriv 2 u t = -lam * f (u t) := by
  linarith [hu.2.2.1 t ht]

/-- Left boundary condition `u 0 = 0`. -/
theorem IsPositiveDirichletBVPSol.apply_zero {f : ℝ → ℝ} {lam L : ℝ} {u : ℝ → ℝ}
    (hu : IsPositiveDirichletBVPSol f lam L u) : u 0 = 0 := hu.2.2.2.1

/-- Right boundary condition `u L = 0`. -/
theorem IsPositiveDirichletBVPSol.apply_right {f : ℝ → ℝ} {lam L : ℝ} {u : ℝ → ℝ}
    (hu : IsPositiveDirichletBVPSol f lam L u) : u L = 0 := hu.2.2.2.2.1

/-- Strict interior positivity `0 < u t` for `t ∈ Ioo 0 L`. -/
theorem IsPositiveDirichletBVPSol.pos_on_Ioo {f : ℝ → ℝ} {lam L : ℝ} {u : ℝ → ℝ}
    (hu : IsPositiveDirichletBVPSol f lam L u) {t : ℝ} (ht : t ∈ Ioo 0 L) : 0 < u t :=
  hu.2.2.2.2.2 t ht

/-- Nonnegativity `0 ≤ u t` on the closed interval `Icc 0 L`. -/
theorem IsPositiveDirichletBVPSol.nonneg_on_Icc {f : ℝ → ℝ} {lam L : ℝ} {u : ℝ → ℝ}
    (hu : IsPositiveDirichletBVPSol f lam L u) {t : ℝ} (ht : t ∈ Icc 0 L) : 0 ≤ u t := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp [hu.apply_zero]
  · rcases eq_or_lt_of_le ht.2 with rfl | htL
    · simp [hu.apply_right]
    · exact (hu.pos_on_Ioo ⟨ht0, htL⟩).le

private theorem IsPositiveDirichletBVPSol.contDiffAt_two {f : ℝ → ℝ} {lam L : ℝ} {u : ℝ → ℝ}
    (hu : IsPositiveDirichletBVPSol f lam L u) {t : ℝ} (ht : t ∈ Ioo 0 L) :
    ContDiffAt ℝ 2 u t :=
  (hu.contDiffOn t (Ioo_subset_Icc_self ht)).contDiffAt (Icc_mem_nhds ht.1 ht.2)

private theorem IsPositiveDirichletBVPSol.hasDerivAt_u {f : ℝ → ℝ} {lam L : ℝ} {u : ℝ → ℝ}
    (hu : IsPositiveDirichletBVPSol f lam L u) {t : ℝ} (ht : t ∈ Ioo 0 L) :
    HasDerivAt u (deriv u t) t :=
  ((hu.contDiffAt_two ht).differentiableAt (by norm_num)).hasDerivAt

private theorem IsPositiveDirichletBVPSol.hasDerivAt_deriv_u {f : ℝ → ℝ} {lam L : ℝ} {u : ℝ → ℝ}
    (hu : IsPositiveDirichletBVPSol f lam L u) {t : ℝ} (ht : t ∈ Ioo 0 L) :
    HasDerivAt (deriv u) (-lam * f (u t)) t := by
  have hcd1 : ContDiffOn ℝ 1 (deriv u) (Ioo 0 L) :=
    (hu.contDiffOn.mono Ioo_subset_Icc_self).deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hd : DifferentiableAt ℝ (deriv u) t :=
    (hcd1.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds ht)
  have h2 : deriv (deriv u) t = -lam * f (u t) := by
    have hiter : iteratedDeriv 2 u t = deriv (deriv u) t := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    rw [← hiter]
    exact hu.iteratedDeriv_two_eq ht
  exact h2 ▸ hd.hasDerivAt

private theorem const_on_Icc_of_deriv_zero {a b : ℝ} {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc a b))
    (hg_deriv : ∀ s ∈ Ioo a b, HasDerivAt g 0 s) :
    ∀ s ∈ Icc a b, g s = g a := by
  have hd_int : ∀ s ∈ interior (Icc a b), HasDerivWithinAt g 0 (interior (Icc a b)) s :=
    fun s hs ↦ (hg_deriv s (by simpa only [interior_Icc] using hs)).hasDerivWithinAt
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hg_cont hd_int
    (fun _ _ ↦ le_rfl)
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hg_cont hd_int
    (fun _ _ ↦ le_rfl)
  exact fun s hs ↦ le_antisymm (hanti ⟨le_rfl, hs.1.trans hs.2⟩ hs hs.1)
    (hmono ⟨le_rfl, hs.1.trans hs.2⟩ hs hs.1)

private theorem IsPositiveDirichletBVPSol.exists_maximizer_and_monotonicity
    {f : ℝ → ℝ} {lam L : ℝ} {u : ℝ → ℝ}
    (hu : IsPositiveDirichletBVPSol f lam L u)
    (hlam : 0 < lam) (hf_pos : ∀ w > 0, 0 < f w) :
    ∃ tStar ∈ Ioo 0 L, IsMaxOn u (Icc 0 L) tStar ∧ deriv u tStar = 0 ∧
      0 < derivWithin u (Icc 0 L) 0 ∧
      (∀ t ∈ Ioo 0 tStar, 0 < deriv u t) ∧
      (∀ t ∈ Ioo tStar L, deriv u t < 0) ∧
      StrictMonoOn u (Icc 0 tStar) ∧ StrictAntiOn u (Icc tStar L) := by
  have hL : 0 < L := hu.length_pos
  have hu_cont : ContinuousOn u (Icc 0 L) := hu.contDiffOn.continuousOn
  have hmid_mem : L / 2 ∈ Ioo 0 L := ⟨by linarith, by linarith⟩
  obtain ⟨tStar, htStar_Icc, htStar_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hL.le⟩ hu_cont
  have hutStar_pos : 0 < u tStar :=
    (hu.pos_on_Ioo hmid_mem).trans_le (htStar_max (Ioo_subset_Icc_self hmid_mem))
  have htStar_Ioo : tStar ∈ Ioo 0 L := by
    refine ⟨lt_of_le_of_ne htStar_Icc.1 ?_, lt_of_le_of_ne htStar_Icc.2 ?_⟩
    · rintro rfl; exact hutStar_pos.ne' hu.apply_zero
    · rintro rfl; exact hutStar_pos.ne' hu.apply_right
  have hd_tStar : deriv u tStar = 0 :=
    (htStar_max.isLocalMax (Icc_mem_nhds htStar_Ioo.1 htStar_Ioo.2)).deriv_eq_zero
  let u' : ℝ → ℝ := derivWithin u (Icc 0 L)
  have hu'_cont : ContinuousOn u' (Icc 0 L) :=
    hu.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc hL) (by norm_num)
  have hu'_eq_deriv : ∀ t ∈ Ioo 0 L, u' t = deriv u t :=
    fun t ht ↦ derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
  have hu'_anti : StrictAntiOn u' (Icc 0 L) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 L) hu'_cont
      (f' := fun t ↦ -lam * f (u t)) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      have hd : HasDerivWithinAt (deriv u) (-lam * f (u t)) (Ioo 0 L) t :=
        (hu.hasDerivAt_deriv_u ht).hasDerivWithinAt
      simpa only [interior_Icc] using hd.congr hu'_eq_deriv (hu'_eq_deriv t ht)
    · intro t ht
      rw [interior_Icc] at ht
      have hfu : 0 < f (u t) := hf_pos (u t) (hu.pos_on_Ioo ht)
      nlinarith
  have hu'_tStar : u' tStar = 0 := by rw [hu'_eq_deriv tStar htStar_Ioo, hd_tStar]
  have hu'_pos_left : ∀ t ∈ Ico 0 tStar, 0 < u' t := fun t ht ↦ by
    rw [← hu'_tStar]
    exact hu'_anti ⟨ht.1, ht.2.le.trans htStar_Icc.2⟩ htStar_Icc ht.2
  have hderiv_pos_left : ∀ t ∈ Ioo 0 tStar, 0 < deriv u t := fun t ht ↦ by
    rw [← hu'_eq_deriv t ⟨ht.1, ht.2.trans htStar_Ioo.2⟩]
    exact hu'_pos_left t ⟨ht.1.le, ht.2⟩
  have hderiv_neg_right : ∀ t ∈ Ioo tStar L, deriv u t < 0 := fun t ht ↦ by
    rw [← hu'_eq_deriv t ⟨htStar_Ioo.1.trans ht.1, ht.2⟩, ← hu'_tStar]
    exact hu'_anti htStar_Icc ⟨(htStar_Ioo.1.trans ht.1).le, ht.2.le⟩ ht.1
  have hu_mono_left : StrictMonoOn u (Icc 0 tStar) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 tStar)
      (hu_cont.mono (Icc_subset_Icc le_rfl htStar_Icc.2)) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    exact hderiv_pos_left t ht
  have hu_anti_right : StrictAntiOn u (Icc tStar L) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc tStar L)
      (hu_cont.mono (Icc_subset_Icc htStar_Icc.1 le_rfl)) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    exact hderiv_neg_right t ht
  exact ⟨tStar, htStar_Ioo, htStar_max, hd_tStar, hu'_pos_left 0 ⟨le_rfl, htStar_Ioo.1⟩,
    hderiv_pos_left, hderiv_neg_right, hu_mono_left, hu_anti_right⟩

private theorem IsPositiveDirichletBVPSol.exists_level_matching_mirror
    {f : ℝ → ℝ} {lam L tStar : ℝ} {u : ℝ → ℝ}
    (hu : IsPositiveDirichletBVPSol f lam L u)
    (htStar_Ioo : tStar ∈ Ioo 0 L) (htStar_max : IsMaxOn u (Icc 0 L) tStar)
    (hu_mono_left : StrictMonoOn u (Icc 0 tStar))
    (hu_anti_right : StrictAntiOn u (Icc tStar L)) :
    ∃ σ : ℝ → ℝ, ContinuousOn σ (Icc tStar L) ∧
      (∀ s ∈ Icc tStar L, u (σ s) = u s) ∧
      (∀ s ∈ Ioo tStar L, σ s ∈ Ioo 0 tStar) ∧
      σ tStar = tStar ∧ σ L = 0 := by
  have hu_cont : ContinuousOn u (Icc 0 L) := hu.contDiffOn.continuousOn
  have htStar_Icc : tStar ∈ Icc 0 L := Ioo_subset_Icc_self htStar_Ioo
  have hutStar_pos : 0 < u tStar := hu.pos_on_Ioo htStar_Ioo
  let M : ℝ := u tStar
  let uSub : Icc 0 tStar → Icc 0 M := fun x ↦
    ⟨u x.1, hu.nonneg_on_Icc ⟨x.2.1, x.2.2.trans htStar_Icc.2⟩,
      htStar_max ⟨x.2.1, x.2.2.trans htStar_Icc.2⟩⟩
  have huSub_mono : StrictMono uSub := fun x y hxy ↦ hu_mono_left x.2 y.2 hxy
  have huSub_surj : Surjective uSub := fun y ↦ by
    have hy_mem : y.1 ∈ Icc (u 0) (u tStar) := by
      rw [hu.apply_zero]; exact y.2
    obtain ⟨t, ht_mem, htu⟩ := intermediate_value_Icc htStar_Icc.1
      (hu_cont.mono (Icc_subset_Icc le_rfl htStar_Icc.2)) hy_mem
    exact ⟨⟨t, ht_mem⟩, Subtype.ext htu⟩
  let iso : Icc 0 tStar ≃ₜ Icc 0 M :=
    (huSub_mono.orderIsoOfSurjective uSub huSub_surj).toHomeomorph
  have hiso_apply : ∀ x : Icc 0 tStar, (iso x).1 = u x.1 := fun _ ↦ rfl
  have hiso_symm_u : ∀ y : Icc 0 M, u (iso.symm y).1 = y.1 := fun y ↦ by
    have h1 := congrArg Subtype.val (iso.apply_symm_apply y)
    rwa [hiso_apply] at h1
  let clampRight : ℝ → Icc 0 M := fun s ↦ Set.projIcc 0 M hutStar_pos.le (u s)
  let σ : ℝ → ℝ := fun s ↦ (iso.symm (clampRight s)).1
  have hclamp_cont : ContinuousOn clampRight (Icc tStar L) :=
    continuous_projIcc.comp_continuousOn (hu_cont.mono (Icc_subset_Icc htStar_Icc.1 le_rfl))
  have hσ_cont : ContinuousOn σ (Icc tStar L) :=
    (continuous_subtype_val.comp iso.symm.continuous).comp_continuousOn hclamp_cont
  have hu_mem_IccM : ∀ s ∈ Icc tStar L, u s ∈ Icc 0 M := fun s hs ↦
    ⟨hu.nonneg_on_Icc ⟨htStar_Icc.1.trans hs.1, hs.2⟩,
      htStar_max ⟨htStar_Icc.1.trans hs.1, hs.2⟩⟩
  have hσ_u : ∀ s ∈ Icc tStar L, u (σ s) = u s := fun s hs ↦ by
    dsimp only [σ, clampRight]
    rw [hiso_symm_u]
    exact congrArg Subtype.val (Set.projIcc_of_mem hutStar_pos.le (hu_mem_IccM s hs))
  have hσ_mem : ∀ s ∈ Icc tStar L, σ s ∈ Icc 0 tStar := fun s _ ↦ (iso.symm (clampRight s)).2
  have hσ_tStar : σ tStar = tStar := by
    apply hu_mono_left.injOn (hσ_mem tStar ⟨le_rfl, htStar_Icc.2⟩) ⟨htStar_Icc.1, le_rfl⟩
    exact hσ_u tStar ⟨le_rfl, htStar_Icc.2⟩
  have hσ_L : σ L = 0 := by
    apply hu_mono_left.injOn (hσ_mem L ⟨htStar_Icc.2, le_rfl⟩) ⟨le_rfl, htStar_Icc.1⟩
    rw [hσ_u L ⟨htStar_Icc.2, le_rfl⟩, hu.apply_right, hu.apply_zero]
  have hσ_Ioo : ∀ s ∈ Ioo tStar L, σ s ∈ Ioo 0 tStar := fun s hs ↦ by
    have hmem := hσ_mem s (Ioo_subset_Icc_self hs)
    have hus_pos : 0 < u s := hu.pos_on_Ioo ⟨htStar_Ioo.1.trans hs.1, hs.2⟩
    have hus_lt : u s < u tStar :=
      hu_anti_right ⟨le_rfl, htStar_Icc.2⟩ (Ioo_subset_Icc_self hs) hs.1
    refine ⟨lt_of_le_of_ne hmem.1 ?_, lt_of_le_of_ne hmem.2 ?_⟩
    · intro h0
      have h1 := hσ_u s (Ioo_subset_Icc_self hs)
      rw [← h0, hu.apply_zero] at h1
      exact hus_pos.ne h1
    · intro ht
      have h1 := hσ_u s (Ioo_subset_Icc_self hs)
      rw [ht] at h1
      exact hus_lt.ne h1.symm
  exact ⟨σ, hσ_cont, hσ_u, hσ_Ioo, hσ_tStar, hσ_L⟩

private theorem IsPositiveDirichletBVPSol.hasDerivAt_mirror_neg_one
    {f : ℝ → ℝ} {lam L tStar : ℝ} {u σ : ℝ → ℝ}
    (hu : IsPositiveDirichletBVPSol f lam L u)
    (htStar_Ioo : tStar ∈ Ioo 0 L)
    (hderiv_pos_left : ∀ t ∈ Ioo 0 tStar, 0 < deriv u t)
    (hderiv_neg_right : ∀ t ∈ Ioo tStar L, deriv u t < 0)
    (hσ_cont : ContinuousOn σ (Icc tStar L))
    (hσ_u : ∀ s ∈ Icc tStar L, u (σ s) = u s)
    (hσ_Ioo : ∀ s ∈ Ioo tStar L, σ s ∈ Ioo 0 tStar)
    (hσ_tStar : σ tStar = tStar) :
    ∀ s ∈ Ioo tStar L, HasDerivAt σ (-1) s := by
  have hσ_deriv : ∀ s ∈ Ioo tStar L, HasDerivAt σ (deriv u s / deriv u (σ s)) s := fun s hs ↦ by
    have hσs_Ioo := hσ_Ioo s hs
    have hσ_ca : ContinuousAt σ s :=
      hσ_cont.continuousAt (Icc_mem_nhds hs.1 hs.2)
    have hu_σs : HasDerivAt u (deriv u (σ s)) (σ s) :=
      hu.hasDerivAt_u ⟨hσs_Ioo.1, hσs_Ioo.2.trans htStar_Ioo.2⟩
    have hu_s : HasDerivAt u (deriv u s) s :=
      hu.hasDerivAt_u ⟨htStar_Ioo.1.trans hs.1, hs.2⟩
    have hne : deriv u (σ s) ≠ 0 := (hderiv_pos_left (σ s) hσs_Ioo).ne'
    have hcomp : u ∘ σ =ᶠ[𝓝 s] u := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
      exact hσ_u r (Ioo_subset_Icc_self hr)
    exact HasDerivAt.of_comp_left hσ_ca hu_σs hu_s hne hcomp
  let Φ : ℝ → ℝ := fun s ↦ (deriv u (σ s)) ^ 2 - (deriv u s) ^ 2
  have hΦ_deriv : ∀ s ∈ Ioo tStar L, HasDerivAt Φ 0 s := fun s hs ↦ by
    have hσs_Ioo := hσ_Ioo s hs
    have hσs_0L : σ s ∈ Ioo 0 L := ⟨hσs_Ioo.1, hσs_Ioo.2.trans htStar_Ioo.2⟩
    have hs_0L : s ∈ Ioo 0 L := ⟨htStar_Ioo.1.trans hs.1, hs.2⟩
    have hd_du_σ : HasDerivAt (fun r ↦ deriv u (σ r))
        ((-lam * f (u (σ s))) * (deriv u s / deriv u (σ s))) s :=
      (hu.hasDerivAt_deriv_u hσs_0L).comp s (hσ_deriv s hs)
    have hd_sq1 : HasDerivAt (fun r ↦ (deriv u (σ r)) ^ 2)
        (2 * deriv u (σ s) * ((-lam * f (u (σ s))) * (deriv u s / deriv u (σ s)))) s := by
      convert hd_du_σ.pow 2 using 1
      ring
    have hd_du_s : HasDerivAt (deriv u) (-lam * f (u s)) s := hu.hasDerivAt_deriv_u hs_0L
    have hd_sq2 : HasDerivAt (fun r ↦ (deriv u r) ^ 2)
        (2 * deriv u s * (-lam * f (u s))) s := by
      convert hd_du_s.pow 2 using 1
      ring
    have hne : deriv u (σ s) ≠ 0 := (hderiv_pos_left (σ s) hσs_Ioo).ne'
    convert hd_sq1.sub hd_sq2 using 1
    rw [hσ_u s (Ioo_subset_Icc_self hs)]
    field_simp [hne]
    ring
  have hderiv_u_cont : ContinuousOn (deriv u) (Ioo 0 L) :=
    (hu.contDiffOn.mono Ioo_subset_Icc_self).continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hΦ_zero : ∀ s ∈ Ioo tStar L, Φ s = 0 := fun s hs ↦ by
    have hsub_cont : ContinuousOn Φ (Icc tStar s) := by
      have h1 : MapsTo σ (Icc tStar s) (Ioo 0 L) := fun r hr ↦ by
        rcases eq_or_lt_of_le hr.1 with rfl | hgt
        · rw [hσ_tStar]; exact htStar_Ioo
        · have hIoo := hσ_Ioo r ⟨hgt, hr.2.trans_lt hs.2⟩
          exact ⟨hIoo.1, hIoo.2.trans htStar_Ioo.2⟩
      have h2 : Icc tStar s ⊆ Ioo 0 L := fun r hr ↦
        ⟨htStar_Ioo.1.trans_le hr.1, hr.2.trans_lt hs.2⟩
      have hc1 : ContinuousOn (fun r ↦ deriv u (σ r)) (Icc tStar s) :=
        hderiv_u_cont.comp (hσ_cont.mono (Icc_subset_Icc le_rfl hs.2.le)) h1
      have hc2 : ContinuousOn (deriv u) (Icc tStar s) := hderiv_u_cont.mono h2
      exact (hc1.pow 2).sub (hc2.pow 2)
    have hconst := const_on_Icc_of_deriv_zero hsub_cont
      (fun r hr ↦ hΦ_deriv r ⟨hr.1, hr.2.trans hs.2⟩) s ⟨hs.1.le, le_rfl⟩
    rw [hconst]
    simp [Φ, hσ_tStar]
  intro s hs
  have hsq : (deriv u (σ s)) ^ 2 = (deriv u s) ^ 2 := sub_eq_zero.mp (hΦ_zero s hs)
  have hpos : 0 < deriv u (σ s) := hderiv_pos_left (σ s) (hσ_Ioo s hs)
  have hneg : deriv u s < 0 := hderiv_neg_right s hs
  have habs : |deriv u (σ s)| = |deriv u s| := by
    rw [← sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs, hsq]
  rw [abs_of_pos hpos, abs_of_neg hneg] at habs
  have hratio : deriv u s / deriv u (σ s) = -1 := by
    rw [habs, div_neg, div_self hneg.ne]
  exact hratio ▸ hσ_deriv s hs

/-- **Laetsch reflection symmetry, positivity, monotonicity, and midpoint maximum**: for any
parameter `lam > 0`, reaction `f : ℝ → ℝ` satisfying `0 < f w` for all `w > 0`, and positive
solution `u` of `u''(t) + lam * f(u(t)) = 0` on `[0, L]` with `u(0) = u(L) = 0`:
1. `u` is symmetric about the midpoint `L / 2`, satisfying `u t = u (L - t)` for all `t ∈ Icc 0 L`;
2. `0 < u t` for all `t ∈ Ioc 0 (L / 2)`;
3. `0 < deriv u t` for all `t ∈ Ioo 0 (L / 2)` and `0 < derivWithin u (Icc 0 L) 0`;
4. `deriv u (L / 2) = 0` and `L / 2` is a global maximizer of `u` on `Icc 0 L`. -/
theorem positiveDirichletBVP_symmetry_and_monotonicity
    {f : ℝ → ℝ} {lam L : ℝ} {u : ℝ → ℝ}
    (hlam : 0 < lam) (hf_pos : ∀ w > 0, 0 < f w)
    (hu : IsPositiveDirichletBVPSol f lam L u) :
    (∀ t ∈ Icc 0 L, u t = u (L - t)) ∧
      (∀ t ∈ Ioc 0 (L / 2), 0 < u t) ∧
      ((∀ t ∈ Ioo 0 (L / 2), 0 < deriv u t) ∧ 0 < derivWithin u (Icc 0 L) 0) ∧
      deriv u (L / 2) = 0 ∧
      IsMaxOn u (Icc 0 L) (L / 2) := by
  obtain ⟨tStar, htStar_Ioo, htStar_max, hd_tStar, hu'_pos_zero, hderiv_pos_left,
      hderiv_neg_right, hu_mono_left, hu_anti_right⟩ :=
    hu.exists_maximizer_and_monotonicity hlam hf_pos
  obtain ⟨σ, hσ_cont, hσ_u, hσ_Ioo, hσ_tStar, hσ_L⟩ :=
    hu.exists_level_matching_mirror htStar_Ioo htStar_max hu_mono_left hu_anti_right
  have hσ_deriv_neg_one : ∀ s ∈ Ioo tStar L, HasDerivAt σ (-1) s :=
    hu.hasDerivAt_mirror_neg_one htStar_Ioo hderiv_pos_left hderiv_neg_right
      hσ_cont hσ_u hσ_Ioo hσ_tStar
  have hsum_const : ∀ s ∈ Icc tStar L, σ s + s = 2 * tStar := fun s hs ↦ by
    have hc : ContinuousOn (fun r ↦ σ r + r) (Icc tStar L) := hσ_cont.add continuousOn_id
    have hd : ∀ r ∈ Ioo tStar L, HasDerivAt (fun x ↦ σ x + x) 0 r := fun r hr ↦ by
      have hd0 : HasDerivAt (fun x ↦ σ x + x) (-1 + 1) r :=
        (hσ_deriv_neg_one r hr).add (hasDerivAt_id' r)
      rwa [neg_add_cancel] at hd0
    rw [const_on_Icc_of_deriv_zero hc hd s hs, hσ_tStar]
    ring
  have htStar_eq : tStar = L / 2 := by
    have hL_eq := hsum_const L ⟨htStar_Ioo.2.le, le_rfl⟩
    rw [hσ_L, zero_add] at hL_eq
    linarith
  have hsymm : ∀ t ∈ Icc 0 L, u t = u (L - t) := fun t ht ↦ by
    rcases le_total (L / 2) t with hge | hle
    · have ht_mem : t ∈ Icc tStar L := ⟨htStar_eq.symm ▸ hge, ht.2⟩
      have hσt : σ t = L - t := by
        have h1 := hsum_const t ht_mem
        linarith [htStar_eq]
      rw [← hσt, hσ_u t ht_mem]
    · have hLt_mem : L - t ∈ Icc tStar L := ⟨by linarith, by linarith [ht.1]⟩
      have hσLt : σ (L - t) = t := by
        have h1 := hsum_const (L - t) hLt_mem
        linarith [htStar_eq]
      have h2 := hσ_u (L - t) hLt_mem
      rwa [hσLt] at h2
  refine ⟨hsymm, ?_, ⟨?_, hu'_pos_zero⟩, htStar_eq ▸ hd_tStar, htStar_eq ▸ htStar_max⟩
  · intro t ht
    exact hu.pos_on_Ioo ⟨ht.1, by linarith [ht.2, hu.length_pos]⟩
  · intro t ht
    exact hderiv_pos_left t (htStar_eq.symm ▸ ht)

/-- **Midpoint reflection symmetry**: every positive solution `u` of `u'' + lam * f(u) = 0` on
`[0, L]` with `u 0 = u L = 0`, `0 < lam`, and `∀ w > 0, 0 < f w` satisfies `u t = u (L - t)` on
`Icc 0 L`. -/
theorem positiveDirichletBVP_symm {f : ℝ → ℝ} {lam L : ℝ} {u : ℝ → ℝ}
    (hlam : 0 < lam) (hf_pos : ∀ w > 0, 0 < f w) (hu : IsPositiveDirichletBVPSol f lam L u)
    {t : ℝ} (ht : t ∈ Icc 0 L) : u t = u (L - t) :=
  (positiveDirichletBVP_symmetry_and_monotonicity hlam hf_pos hu).1 t ht

/-- **Half-interval strict positivity**: `0 < u t` for every `t ∈ Ioc 0 (L / 2)`. -/
theorem positiveDirichletBVP_pos_on_Ioc {f : ℝ → ℝ} {lam L : ℝ} {u : ℝ → ℝ}
    (hlam : 0 < lam) (hf_pos : ∀ w > 0, 0 < f w) (hu : IsPositiveDirichletBVPSol f lam L u)
    {t : ℝ} (ht : t ∈ Ioc 0 (L / 2)) : 0 < u t :=
  (positiveDirichletBVP_symmetry_and_monotonicity hlam hf_pos hu).2.1 t ht

/-- **Strict positivity of the slope on `[0, L / 2)`**: `0 < deriv u t` on `Ioo 0 (L / 2)` and
`0 < derivWithin u (Icc 0 L) 0` at the left boundary. -/
theorem positiveDirichletBVP_deriv_pos_on_Ico {f : ℝ → ℝ} {lam L : ℝ} {u : ℝ → ℝ}
    (hlam : 0 < lam) (hf_pos : ∀ w > 0, 0 < f w) (hu : IsPositiveDirichletBVPSol f lam L u) :
    (∀ t ∈ Ioo 0 (L / 2), 0 < deriv u t) ∧ 0 < derivWithin u (Icc 0 L) 0 :=
  (positiveDirichletBVP_symmetry_and_monotonicity hlam hf_pos hu).2.2.1

/-- **Within-interval positive slope on `Ico 0 (L / 2)`**: `0 < derivWithin u (Icc 0 L) t` holds
for every `t ∈ Ico 0 (L / 2)`. -/
theorem positiveDirichletBVP_derivWithin_pos_on_Ico {f : ℝ → ℝ} {lam L : ℝ} {u : ℝ → ℝ}
    (hlam : 0 < lam) (hf_pos : ∀ w > 0, 0 < f w) (hu : IsPositiveDirichletBVPSol f lam L u)
    {t : ℝ} (ht : t ∈ Ico 0 (L / 2)) : 0 < derivWithin u (Icc 0 L) t := by
  obtain ⟨hIoo, h0⟩ := positiveDirichletBVP_deriv_pos_on_Ico hlam hf_pos hu
  rcases eq_or_lt_of_le ht.1 with rfl | hpos
  · exact h0
  · rw [derivWithin_of_mem_nhds (Icc_mem_nhds hpos (by linarith [ht.2, hu.length_pos]))]
    exact hIoo t ⟨hpos, ht.2⟩

/-- **Vanishing midpoint derivative**: `deriv u (L / 2) = 0`. -/
theorem positiveDirichletBVP_deriv_mid_eq_zero {f : ℝ → ℝ} {lam L : ℝ} {u : ℝ → ℝ}
    (hlam : 0 < lam) (hf_pos : ∀ w > 0, 0 < f w) (hu : IsPositiveDirichletBVPSol f lam L u) :
    deriv u (L / 2) = 0 :=
  (positiveDirichletBVP_symmetry_and_monotonicity hlam hf_pos hu).2.2.2.1

/-- **Global midpoint maximum**: `L / 2` maximizes `u` over `Icc 0 L`. -/
theorem positiveDirichletBVP_isMaxOn_mid {f : ℝ → ℝ} {lam L : ℝ} {u : ℝ → ℝ}
    (hlam : 0 < lam) (hf_pos : ∀ w > 0, 0 < f w) (hu : IsPositiveDirichletBVPSol f lam L u) :
    IsMaxOn u (Icc 0 L) (L / 2) :=
  (positiveDirichletBVP_symmetry_and_monotonicity hlam hf_pos hu).2.2.2.2

end DirichletBVP

/-! ## 2. Shooting IVP Reduction and Statement-Discrepancy Counterexamples -/

section ShootingReduction

/-- Right-hand side vector field `y ↦ (y_1, -lam * f(y_0))` of the two-dimensional first-order
shooting ODE system `u' = v`, `v' = -lam * f(u)` on `EuclideanSpace ℝ (Fin 2)`. -/
def shootingRHS (f : ℝ → ℝ) (lam : ℝ) :
    ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ y ↦ WithLp.toLp 2 ![y 1, -lam * f (y 0)]

/-- Defining equality for `Papers.arxiv_2510_03420.shootingRHS`. -/
theorem shootingRHS_def (f : ℝ → ℝ) (lam t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    shootingRHS f lam t y = WithLp.toLp 2 ![y 1, -lam * f (y 0)] := rfl

@[simp, grind =]
theorem shootingRHS_zero (f : ℝ → ℝ) (lam t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    shootingRHS f lam t y 0 = y 1 := rfl

@[simp, grind =]
theorem shootingRHS_one (f : ℝ → ℝ) (lam t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    shootingRHS f lam t y 1 = -lam * f (y 0) := rfl

/-- Phase-space trajectory `t ↦ (u t, deriv u t)` in `EuclideanSpace ℝ (Fin 2)` associated with a
scalar function `u : ℝ → ℝ`. -/
noncomputable def shootingCurve (u : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![u t, deriv u t]

/-- Defining equality for `Papers.arxiv_2510_03420.shootingCurve`. -/
theorem shootingCurve_def (u : ℝ → ℝ) (t : ℝ) :
    shootingCurve u t = WithLp.toLp 2 ![u t, deriv u t] := rfl

@[simp, grind =]
theorem shootingCurve_zero (u : ℝ → ℝ) (t : ℝ) :
    shootingCurve u t 0 = u t := rfl

@[simp, grind =]
theorem shootingCurve_one (u : ℝ → ℝ) (t : ℝ) :
    shootingCurve u t 1 = deriv u t := rfl

private theorem hasDerivAt_fin_two {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    {w : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hd0 : HasDerivAt (fun s ↦ y s 0) (w 0) t)
    (hd1 : HasDerivAt (fun s ↦ y s 1) (w 1) t) :
    HasDerivAt y w t := by
  have hy_eq : y = fun s ↦ y s 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      y s 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext s i; fin_cases i <;> simp
  have hw_eq : w = w 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      w 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  rw [hy_eq, hw_eq]
  exact (hd0.smul_const _).add (hd1.smul_const _)

private theorem IsPositiveDirichletBVPSol.hasDerivAt_shootingCurve
    {f : ℝ → ℝ} {lam L : ℝ} {u : ℝ → ℝ}
    (hu : IsPositiveDirichletBVPSol f lam L u) {t : ℝ} (ht : t ∈ Ioo 0 L) :
    HasDerivAt (shootingCurve u) (shootingRHS f lam t (shootingCurve u t)) t :=
  hasDerivAt_fin_two (hu.hasDerivAt_u ht) (hu.hasDerivAt_deriv_u ht)

/-- **Shooting IVP reduction on `[0, L / 2]`**: for any positive solution `u` of the Dirichlet BVP
with `0 < lam` and `∀ w > 0, 0 < f w`, the phase curve `y = shootingCurve u` (`y t = (u t, u' t)`)
maps `Ioo 0 (L / 2)` into `interior (ODE.nonnegOrthant (Fin 2))`, solves
`HasDerivAt y (shootingRHS f lam t (y t)) t` on `Ioo 0 (L / 2)`, starts at `y 0 0 = 0` with
positive initial right-hand slope `0 < derivWithin u (Icc 0 L) 0`, and satisfies the terminal
shooting condition `y (L / 2) 1 = 0` (i.e. `deriv u (L / 2) = 0`; note that
`deriv (fun t ↦ y t 1) (L / 2) = -lam * f (u (L / 2)) < 0`, so the terminal condition vanishes on
`v(L / 2) = y_2(L / 2)` rather than `v'(L / 2)`). -/
theorem positiveDirichletBVP_shooting_reduction
    {f : ℝ → ℝ} {lam L : ℝ} {u : ℝ → ℝ}
    (hlam : 0 < lam) (hf_pos : ∀ w > 0, 0 < f w)
    (hu : IsPositiveDirichletBVPSol f lam L u) :
    (∀ t ∈ Ioo 0 (L / 2), shootingCurve u t ∈ interior (ODE.nonnegOrthant (Fin 2))) ∧
      (∀ t ∈ Ioo 0 (L / 2),
        HasDerivAt (shootingCurve u) (shootingRHS f lam t (shootingCurve u t)) t) ∧
      shootingCurve u 0 0 = 0 ∧
      0 < derivWithin u (Icc 0 L) 0 ∧
      shootingCurve u (L / 2) 1 = 0 ∧
      deriv (fun t ↦ shootingCurve u t 1) (L / 2) < 0 := by
  have hL : 0 < L := hu.length_pos
  obtain ⟨-, hpos, ⟨hderiv_pos, hd0_pos⟩, hmid_zero, -⟩ :=
    positiveDirichletBVP_symmetry_and_monotonicity hlam hf_pos hu
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ hu.hasDerivAt_shootingCurve ⟨ht.1, by linarith [ht.2]⟩,
    hu.apply_zero, hd0_pos, hmid_zero, ?_⟩
  · rw [mem_interior_nonnegOrthant_iff]
    intro i
    fin_cases i
    · exact hpos t ⟨ht.1, ht.2.le⟩
    · exact hderiv_pos t ht
  · have hmid_Ioo : L / 2 ∈ Ioo 0 L := ⟨by linarith, by linarith⟩
    have hd : deriv (deriv u) (L / 2) = -lam * f (u (L / 2)) :=
      (hu.hasDerivAt_deriv_u hmid_Ioo).deriv
    change deriv (deriv u) (L / 2) < 0
    rw [hd]
    have hfu : 0 < f (u (L / 2)) := hf_pos (u (L / 2)) (hu.pos_on_Ioo hmid_Ioo)
    nlinarith

/-- **Counterexamples to `u(t) = u(L / 2 - t)`, `u''(L / 2) = 0`, and `-lam * f(y 0) / y 1`**:
1. For `f ≡ 1`, `lam = 2`, and `L = 1`, `u(t) = t * (1 - t)` satisfies
   `IsPositiveDirichletBVPSol (fun _ ↦ 1) 2 1 u` and midpoint reflection `u(t) = u(1 - t)` on
   `Icc 0 1`, whereas at `t = 1 / 2` we have `u(1 / 2) = 1 / 4 ≠ 0 = u(1 / 2 - 1 / 2)` (refuting
   `u(t) = u(L / 2 - t)`) and `iteratedDeriv 2 u (1 / 2) = -2 ≠ 0` (refuting `u''(L / 2) = 0`).
2. For any `lam > 0`, reaction `f` with `∀ w > 0, 0 < f w`, `t : ℝ`, and
   `y ∈ interior (ODE.nonnegOrthant (Fin 2))`, the expression
   `g₂_printed = -lam * f (y 0) / y 1` is strictly negative (`g₂_printed < 0`) and satisfies
   `0 - y 1 * g₂_printed = lam * f (y 0) ≠ shootingRHS f lam t y 1`. -/
theorem bvp_printed_symmetry_and_g2_discrepancy :
    (let u : ℝ → ℝ := fun t ↦ t * (1 - t);
      IsPositiveDirichletBVPSol (fun _ ↦ 1) 2 1 u ∧
        (∀ t ∈ Icc (0 : ℝ) 1, u t = u (1 - t)) ∧
        u (1 / 2) = 1 / 4 ∧
        u (1 / 2 - 1 / 2) = 0 ∧
        u (1 / 2) ≠ u (1 / 2 - 1 / 2) ∧
        iteratedDeriv 2 u (1 / 2) = -2) ∧
      (∀ (f : ℝ → ℝ) (lam t : ℝ) (y : EuclideanSpace ℝ (Fin 2)),
        0 < lam → (∀ w > 0, 0 < f w) → y ∈ interior (ODE.nonnegOrthant (Fin 2)) →
          let g₂_printed : ℝ := -lam * f (y 0) / y 1;
          g₂_printed < 0 ∧
            0 - y 1 * g₂_printed = lam * f (y 0) ∧
            0 - y 1 * g₂_printed ≠ shootingRHS f lam t y 1) := by
  have hd1 : deriv (fun t : ℝ ↦ t * (1 - t)) = fun t ↦ 1 - 2 * t := by
    ext t
    have hd : HasDerivAt (fun s : ℝ ↦ s * (1 - s)) (1 - 2 * t) t := by
      convert (hasDerivAt_id' t).mul ((hasDerivAt_id' t).const_sub (1 : ℝ)) using 1
      ring
    exact hd.deriv
  have hd2 : ∀ t : ℝ, iteratedDeriv 2 (fun s : ℝ ↦ s * (1 - s)) t = -2 := fun t ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1]
    have hd : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s) (-2) t := by
      convert ((hasDerivAt_id' t).const_mul 2).const_sub (1 : ℝ) using 1
      ring
    exact hd.deriv
  refine ⟨?_, fun f lam t y hlam hf_pos hy ↦ ?_⟩
  · dsimp only
    refine ⟨⟨zero_lt_one, by fun_prop, fun t _ ↦ by rw [hd2 t]; ring, by ring, by ring,
      fun t ht ↦ mul_pos ht.1 (sub_pos.mpr ht.2)⟩,
      fun t _ ↦ by ring, by norm_num, by norm_num, by norm_num, hd2 (1 / 2)⟩
  · dsimp only
    have hy0 : 0 < y 0 := mem_interior_nonnegOrthant_iff.mp hy 0
    have hy1 : 0 < y 1 := mem_interior_nonnegOrthant_iff.mp hy 1
    have hfy0 : 0 < f (y 0) := hf_pos (y 0) hy0
    have hprod_pos : 0 < lam * f (y 0) := mul_pos hlam hfy0
    have hval : 0 - y 1 * (-lam * f (y 0) / y 1) = lam * f (y 0) := by
      rw [mul_div_cancel₀ _ hy1.ne']
      ring
    refine ⟨div_neg_of_neg_of_pos (by linarith) hy1, hval, ?_⟩
    rw [hval, shootingRHS_one]
    linarith

end ShootingReduction

/-! ## 3. Shooting Production–Destruction System and Generalized NSFD Method -/

section ShootingNSFD

/-- Nonnegative two-dimensional **production–destruction system** for the shooting ODE
`y_0' = y_1`, `y_1' = -lam * f(y_0)` on `interior (ODE.nonnegOrthant (Fin 2))`, with
`f_0(t, y) = y_1`, `g_0(t, y) = 0`, `f_1(t, y) = 0`, and `g_1(t, y) = lam * f(y_0) / y_1`. -/
noncomputable def shootingProdDest (f : ℝ → ℝ) (lam : ℝ)
    (hf : ∀ w > 0, 0 ≤ f w) (hlam : 0 ≤ lam) : ProductionDestructionSystem 2 where
  f := ![fun _ y ↦ y 1, fun _ _ ↦ 0]
  g := ![fun _ _ ↦ 0, fun _ y ↦ lam * f (y 0) / y 1]
  f_nonneg i _ _ y hy := by
    fin_cases i
    · exact (mem_interior_nonnegOrthant_iff.mp hy 1).le
    · exact le_rfl
  g_nonneg i _ _ y hy := by
    fin_cases i
    · exact le_rfl
    · exact div_nonneg (mul_nonneg hlam (hf (y 0) (mem_interior_nonnegOrthant_iff.mp hy 0)))
        (mem_interior_nonnegOrthant_iff.mp hy 1).le

/-- Defining equality for `Papers.arxiv_2510_03420.shootingProdDest`. -/
theorem shootingProdDest_def (f : ℝ → ℝ) (lam : ℝ)
    (hf : ∀ w > 0, 0 ≤ f w) (hlam : 0 ≤ lam) :
    shootingProdDest f lam hf hlam =
      { f := ![fun _ y ↦ y 1, fun _ _ ↦ 0]
        g := ![fun _ _ ↦ 0, fun _ y ↦ lam * f (y 0) / y 1]
        f_nonneg := (shootingProdDest f lam hf hlam).f_nonneg
        g_nonneg := (shootingProdDest f lam hf hlam).g_nonneg } := rfl

@[simp, grind =]
theorem shootingProdDest_f_zero (f : ℝ → ℝ) (lam : ℝ)
    (hf : ∀ w > 0, 0 ≤ f w) (hlam : 0 ≤ lam) (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    (shootingProdDest f lam hf hlam).f 0 t y = y 1 := rfl

@[simp, grind =]
theorem shootingProdDest_f_one (f : ℝ → ℝ) (lam : ℝ)
    (hf : ∀ w > 0, 0 ≤ f w) (hlam : 0 ≤ lam) (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    (shootingProdDest f lam hf hlam).f 1 t y = 0 := rfl

@[simp, grind =]
theorem shootingProdDest_g_zero (f : ℝ → ℝ) (lam : ℝ)
    (hf : ∀ w > 0, 0 ≤ f w) (hlam : 0 ≤ lam) (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    (shootingProdDest f lam hf hlam).g 0 t y = 0 := rfl

@[simp, grind =]
theorem shootingProdDest_g_one (f : ℝ → ℝ) (lam : ℝ)
    (hf : ∀ w > 0, 0 ≤ f w) (hlam : 0 ≤ lam) (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    (shootingProdDest f lam hf hlam).g 1 t y = lam * f (y 0) / y 1 := rfl

/-- On `interior (ODE.nonnegOrthant (Fin 2))`, the right-hand side of `shootingProdDest` reproduces
`shootingRHS f lam` identically. -/
theorem rhs_shootingProdDest_eq (f : ℝ → ℝ) (lam : ℝ)
    (hf : ∀ w > 0, 0 ≤ f w) (hlam : 0 ≤ lam) (t : ℝ)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ interior (ODE.nonnegOrthant (Fin 2))) :
    (shootingProdDest f lam hf hlam).rhs t y = shootingRHS f lam t y := by
  ext i
  rw [ProductionDestructionSystem.rhs_apply]
  fin_cases i
  · simp
  · have hy1 : y 1 ≠ 0 := (mem_interior_nonnegOrthant_iff.mp hy 1).ne'
    simp only [Fin.mk_one, shootingProdDest_f_one, shootingProdDest_g_one, shootingRHS_one]
    rw [mul_div_cancel₀ _ hy1]
    ring

/-- On `interior (ODE.nonnegOrthant (Fin 2))`, the second-derivative trajectory jet of
`(shootingProdDest f lam hf hlam).rhs` coincides with `trajectoryJet (shootingRHS f lam)`. -/
theorem trajectoryJet_shootingProdDest_eq (f : ℝ → ℝ) (lam : ℝ)
    (hf : ∀ w > 0, 0 ≤ f w) (hlam : 0 ≤ lam) (i : Fin 2) (t : ℝ)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ interior (ODE.nonnegOrthant (Fin 2))) :
    trajectoryJet (shootingProdDest f lam hf hlam).rhs i t y =
      trajectoryJet (shootingRHS f lam) i t y := by
  rw [trajectoryJet_apply, trajectoryJet_apply]
  have ht_eq : (fun s ↦ (shootingProdDest f lam hf hlam).rhs s y i) =
      fun s ↦ shootingRHS f lam s y i :=
    funext fun s ↦ congrArg (fun z ↦ z i) (rhs_shootingProdDest_eq f lam hf hlam s hy)
  rw [ht_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hy_nhds : interior (ODE.nonnegOrthant (Fin 2)) ∈ 𝓝 y :=
    (isOpen_interior_nonnegOrthant 2).mem_nhds hy
  have hray_tend : Tendsto (fun s : ℝ ↦ y + s • EuclideanSpace.single j (1 : ℝ)) (𝓝 0) (𝓝 y) := by
    have hc : Continuous (fun s : ℝ ↦ y + s • EuclideanSpace.single j (1 : ℝ)) := by fun_prop
    have htend := (hc.continuousAt (x := (0 : ℝ))).tendsto
    rwa [zero_smul, add_zero] at htend
  have hev : (fun s : ℝ ↦ (shootingProdDest f lam hf hlam).rhs t
        (y + s • EuclideanSpace.single j (1 : ℝ)) i) =ᶠ[𝓝 0]
      fun s : ℝ ↦ shootingRHS f lam t (y + s • EuclideanSpace.single j (1 : ℝ)) i := by
    filter_upwards [hray_tend.eventually hy_nhds] with s hs
    exact congrArg (fun z ↦ z i) (rhs_shootingProdDest_eq f lam hf hlam t hs)
  rw [coordPartial_def, coordPartial_def, hev.deriv_eq,
    congrArg (fun z ↦ z j) (rhs_shootingProdDest_eq f lam hf hlam t hy)]

/-- Explicit formula `trajectoryJet (shootingRHS f lam) 0 t y = -lam * f (y 0)` for the first
coordinate of the shooting trajectory jet. -/
@[simp]
theorem trajectoryJet_shootingRHS_zero (f : ℝ → ℝ) (lam t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    trajectoryJet (shootingRHS f lam) 0 t y = -lam * f (y 0) := by
  rw [trajectoryJet_apply, Fin.sum_univ_two]
  simp [coordPartial_proj]

/-- Explicit formula `trajectoryJet (shootingRHS f lam) 1 t y = -lam * deriv f (y 0) * y 1` for the
second coordinate of the shooting trajectory jet when `f` is differentiable at `y 0`. -/
theorem trajectoryJet_shootingRHS_one {f : ℝ → ℝ} (lam t : ℝ) {y : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f (y 0)) :
    trajectoryJet (shootingRHS f lam) 1 t y = -lam * deriv f (y 0) * y 1 := by
  rw [trajectoryJet_apply, Fin.sum_univ_two]
  have hd0 : coordPartial (fun z : EuclideanSpace ℝ (Fin 2) ↦ -lam * f (z 0)) 0 y =
      -lam * deriv f (y 0) := by
    apply HasDerivAt.coordPartial_eq
    have harg : HasDerivAt (fun s : ℝ ↦ (y + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0)
        1 0 := by
      have heq : (fun s : ℝ ↦ (y + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0) =
          fun s ↦ y 0 + s := by ext s; simp
      rw [heq]
      have hd_id : HasDerivAt (fun s : ℝ ↦ y 0 + s) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add (y 0)
      exact hd_id
    have hf0 : HasDerivAt f (deriv f (y 0))
        ((y + (0 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0) := by
      have hz0 : (y + (0 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = y 0 := by simp
      rw [hz0]
      exact hf.hasDerivAt
    have hcomp : HasDerivAt (fun s : ℝ ↦ f ((y + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0))
        (deriv f (y 0) * 1) 0 := hf0.comp (0 : ℝ) harg
    convert hcomp.const_mul (-lam) using 1
    ring
  have hd1 : coordPartial (fun z : EuclideanSpace ℝ (Fin 2) ↦ -lam * f (z 0)) 1 y = 0 := by
    rw [coordPartial_def]
    have heq : (fun s : ℝ ↦ -lam * f ((y + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0)) =
        fun _ ↦ -lam * f (y 0) := by ext s; simp
    rw [heq, deriv_const]
  simp only [shootingRHS_zero, shootingRHS_one, deriv_const, hd0, hd1]
  ring

/-- Bootstrap from `ContDiff ℝ 2 f` and `IsPositiveDirichletBVPSol f lam L u` to `C^3` regularity
of both coordinates of `shootingCurve u` at every interior point `t ∈ Ioo 0 L`. -/
private theorem IsPositiveDirichletBVPSol.contDiffAt_three_shootingCurve
    {f : ℝ → ℝ} {lam L : ℝ} {u : ℝ → ℝ}
    (hf_cd : ContDiff ℝ 2 f) (hu : IsPositiveDirichletBVPSol f lam L u)
    {t : ℝ} (ht : t ∈ Ioo 0 L) (i : Fin 2) :
    ContDiffAt ℝ 3 (fun s ↦ shootingCurve u s i) t := by
  have hu_cd2 : ContDiffOn ℝ 2 u (Ioo 0 L) := hu.contDiffOn.mono Ioo_subset_Icc_self
  have hu_diff : DifferentiableOn ℝ u (Ioo 0 L) := hu_cd2.differentiableOn (by norm_num)
  have hu'_cd1 : ContDiffOn ℝ 1 (deriv u) (Ioo 0 L) :=
    hu_cd2.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hu'_diff : DifferentiableOn ℝ (deriv u) (Ioo 0 L) := hu'_cd1.differentiableOn one_ne_zero
  have hrhs_cd2 : ContDiffOn ℝ 2 (fun s ↦ -lam * f (u s)) (Ioo 0 L) :=
    (contDiff_const.mul hf_cd).comp_contDiffOn hu_cd2
  have hu''_cd2 : ContDiffOn ℝ 2 (deriv (deriv u)) (Ioo 0 L) :=
    hrhs_cd2.congr fun s hs ↦ (hu.hasDerivAt_deriv_u hs).deriv
  have hu'_cd3 : ContDiffOn ℝ 3 (deriv u) (Ioo 0 L) := by
    rw [show (3 : ℕ∞ω) = (2 : ℕ) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨hu'_diff, by simp, hu''_cd2⟩
  have hu_cd4 : ContDiffOn ℝ 4 u (Ioo 0 L) := by
    rw [show (4 : ℕ∞ω) = (3 : ℕ) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨hu_diff, by simp, hu'_cd3⟩
  fin_cases i
  · exact ((hu_cd4.of_le (by norm_num)).contDiffAt (isOpen_Ioo.mem_nhds ht))
  · exact hu'_cd3.contDiffAt (isOpen_Ioo.mem_nhds ht)

private theorem differentiableAt_shootingProdDest_rhs {f : ℝ → ℝ} {lam t : ℝ}
    {y : EuclideanSpace ℝ (Fin 2)} {hf : ∀ w > 0, 0 ≤ f w} {hlam : 0 ≤ lam}
    (hf_diff : DifferentiableAt ℝ f (y 0))
    (hy : y ∈ interior (ODE.nonnegOrthant (Fin 2))) (i : Fin 2) :
    DifferentiableAt ℝ
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (shootingProdDest f lam hf hlam).rhs p.1 p.2 i)
      (t, y) := by
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ interior (ODE.nonnegOrthant (Fin 2))) :=
    isOpen_univ.prod (isOpen_interior_nonnegOrthant 2)
  have hev : (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        (shootingProdDest f lam hf hlam).rhs p.1 p.2 i) =ᶠ[𝓝 (t, y)]
      fun p ↦ shootingRHS f lam p.1 p.2 i := by
    filter_upwards [hopen.mem_nhds ⟨mem_univ t, hy⟩] with p hp
    exact congrArg (fun z ↦ z i) (rhs_shootingProdDest_eq f lam hf hlam p.1 hp.2)
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  fin_cases i
  · change DifferentiableAt ℝ
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ EuclideanSpace.proj (1 : Fin 2) p.2) (t, y)
    fun_prop
  · change DifferentiableAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      -lam * f (EuclideanSpace.proj (0 : Fin 2) p.2)) (t, y)
    have hproj : DifferentiableAt ℝ
        (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ EuclideanSpace.proj (0 : Fin 2) p.2) (t, y) := by
      fun_prop
    exact (hf_diff.comp (t, y) hproj).const_mul (-lam)

/-- **General positivity preservation and second-order consistency for the shooting NSFD family**:
for any denominator family `ϕ`, weight family `φ` with parameters `κ`, and nonnegative
decompositions `(A i, B i)` of `trajectoryJet (shootingRHS f lam) i / (2 * κ i)` on
`posTimeStateDomain 2`, the generalized NSFD scheme applied to `shootingProdDest f lam hf hlam`
is unconditionally positivity-preserving and achieves `O(h^3)` local truncation error along
`shootingCurve u` at every `t ∈ Ioo 0 (L / 2)` for every positive Dirichlet BVP solution `u` with
`ContDiff ℝ 2 f`. -/
theorem shootingGenNSFD_general_positivity_and_order_two
    {f : ℝ → ℝ} {lam L : ℝ} (hlam : 0 < lam) (hf_pos : ∀ w > 0, 0 < f w)
    (hf_cd : ContDiff ℝ 2 f)
    {ϕ : Fin 2 → ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {φ : Fin 2 → ℝ → ℝ} {κ : Fin 2 → ℝ}
    {A B : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hϕ : ∀ i, IsDenominatorFun (ϕ i))
    (hϕ2 : ∀ i, ∀ t ≥ 0, ∀ y ∈ interior (ODE.nonnegOrthant (Fin 2)),
      iteratedDeriv 2 (fun h ↦ ϕ i h t y) 0 =
        2 * (shootingProdDest f lam (fun w hw ↦ (hf_pos w hw).le) hlam.le).g i t y)
    (hφ : ∀ i, IsWeightFun (φ i) (κ i))
    (hϕ_cd : ∀ i t, ∀ y ∈ interior (ODE.nonnegOrthant (Fin 2)),
      ContDiffAt ℝ 3 (fun h ↦ ϕ i h t y) 0)
    (hφ_cd : ∀ i, ContDiffAt ℝ 2 (φ i) 0)
    (hAB : ∀ i, (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ A i p.1 p.2,
      fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ B i p.1 p.2) ∈
      NonnegDecomposition (posTimeStateDomain 2)
        (fun p ↦ trajectoryJet (shootingRHS f lam) i p.1 p.2 / (2 * κ i))) :
    let S := shootingProdDest f lam (fun w hw ↦ (hf_pos w hw).le) hlam.le
    IsPositivityPreserving (genNSFDStep S ϕ φ A B) ∧
      ∀ {u : ℝ → ℝ}, IsPositiveDirichletBVPSol f lam L u →
        ∀ t ∈ Ioo 0 (L / 2),
          shootingCurve u t ∈ interior (ODE.nonnegOrthant (Fin 2)) ∧
            (fun h ↦ ‖genNSFDStep S ϕ φ A B h t (shootingCurve u t) - shootingCurve u (t + h)‖)
              =O[𝓝[>] 0] (fun h ↦ h ^ 3) := by
  intro S
  have hAB_S : ∀ i, (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ A i p.1 p.2,
      fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ B i p.1 p.2) ∈
      NonnegDecomposition (posTimeStateDomain 2)
        (fun p ↦ trajectoryJet S.rhs i p.1 p.2 / (2 * κ i)) := fun i ↦ by
    have hmem := mem_nonnegDecomposition_iff.mp (hAB i)
    refine mem_nonnegDecomposition_iff.mpr ⟨hmem.1, hmem.2.1, fun p hp ↦ ?_⟩
    have hp_dom := mem_posTimeStateDomain_iff.mp hp
    rw [hmem.2.2 p hp,
      trajectoryJet_shootingProdDest_eq f lam (fun w hw ↦ (hf_pos w hw).le) hlam.le i p.1 hp_dom.2]
  have hmain := genNSFD_positivity_and_order_two_consistent hϕ hϕ2 hφ hAB_S
  refine ⟨hmain.1, fun {u} hu t ht ↦ ?_⟩
  obtain ⟨hy_int, hy_deriv, -, -, -, -⟩ := positiveDirichletBVP_shooting_reduction hlam hf_pos hu
  have hyt : shootingCurve u t ∈ interior (ODE.nonnegOrthant (Fin 2)) := hy_int t ht
  have ht_0L : t ∈ Ioo 0 L := ⟨ht.1, by linarith [ht.2, hu.length_pos]⟩
  have hy_sol : ∀ᶠ s in 𝓝 t, HasDerivAt (shootingCurve u) (S.rhs s (shootingCurve u s)) s := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    rw [rhs_shootingProdDest_eq f lam _ hlam.le s (hy_int s hs)]
    exact hy_deriv s hs
  have hf_diff : DifferentiableAt ℝ f (shootingCurve u t 0) :=
    (hf_cd.differentiable (by norm_num)).differentiableAt
  exact ⟨hyt, hmain.2 (shootingCurve u) t ht.1.le hyt (fun i ↦ hϕ_cd i t _ hyt) hφ_cd
    (hu.contDiffAt_three_shootingCurve hf_cd ht_0L) hy_sol
    (differentiableAt_shootingProdDest_rhs hf_diff hyt)⟩

/-- Canonical explicit one-step map of the generalized second-order NSFD method for the shooting
system `shootingProdDest`, instantiated with exponential denominators `expDenom`, linear weight
`idWeight` (`κ = 1`), and smooth quadratic nonnegative decomposition `quadNonnegDecomp`. -/
noncomputable def shootingExpNSFDStep (f : ℝ → ℝ) (lam : ℝ)
    (hf : ∀ w > 0, 0 ≤ f w) (hlam : 0 ≤ lam) :
    ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  let S := shootingProdDest f lam hf hlam
  genNSFDStep S (fun i ↦ expDenom (S.g i)) (fun _ ↦ idWeight)
    (fun i t y ↦ (quadNonnegDecomp
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        trajectoryJet (shootingRHS f lam) i p.1 p.2 / (2 * 1))).1 (t, y))
    (fun i t y ↦ (quadNonnegDecomp
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        trajectoryJet (shootingRHS f lam) i p.1 p.2 / (2 * 1))).2 (t, y))

/-- Defining equality for `Papers.arxiv_2510_03420.shootingExpNSFDStep`. -/
theorem shootingExpNSFDStep_def (f : ℝ → ℝ) (lam : ℝ)
    (hf : ∀ w > 0, 0 ≤ f w) (hlam : 0 ≤ lam) :
    shootingExpNSFDStep f lam hf hlam =
      let S := shootingProdDest f lam hf hlam
      genNSFDStep S (fun i ↦ expDenom (S.g i)) (fun _ ↦ idWeight)
        (fun i t y ↦ (quadNonnegDecomp
          (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
            trajectoryJet (shootingRHS f lam) i p.1 p.2 / (2 * 1))).1 (t, y))
        (fun i t y ↦ (quadNonnegDecomp
          (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
            trajectoryJet (shootingRHS f lam) i p.1 p.2 / (2 * 1))).2 (t, y)) := rfl

/-- **Unconditional positivity preservation and third-order local consistency of
`shootingExpNSFDStep`**: for `0 < lam`, `∀ w > 0, 0 < f w`, and `ContDiff ℝ 2 f`, the canonical
shooting NSFD scheme `shootingExpNSFDStep` is unconditionally positivity-preserving on
`interior (ODE.nonnegOrthant (Fin 2))`, and along every positive Dirichlet BVP solution `u` on
`[0, L]` its local truncation error along `shootingCurve u = (u, deriv u)` is `O(h^3)` at every
`t ∈ Ioo 0 (L / 2)`. -/
theorem shootingGenNSFD_positivity_and_order_two
    {f : ℝ → ℝ} {lam L : ℝ} {u : ℝ → ℝ}
    (hlam : 0 < lam) (hf_pos : ∀ w > 0, 0 < f w) (hf_cd : ContDiff ℝ 2 f)
    (hu : IsPositiveDirichletBVPSol f lam L u) :
    IsPositivityPreserving
        (shootingExpNSFDStep f lam (fun w hw ↦ (hf_pos w hw).le) hlam.le) ∧
      ∀ t ∈ Ioo 0 (L / 2),
        shootingCurve u t ∈ interior (ODE.nonnegOrthant (Fin 2)) ∧
          (fun h ↦ ‖shootingExpNSFDStep f lam (fun w hw ↦ (hf_pos w hw).le) hlam.le
              h t (shootingCurve u t) - shootingCurve u (t + h)‖)
            =O[𝓝[>] 0] (fun h ↦ h ^ 3) := by
  let S := shootingProdDest f lam (fun w hw ↦ (hf_pos w hw).le) hlam.le
  have hgen := shootingGenNSFD_general_positivity_and_order_two (L := L) hlam hf_pos hf_cd
    (ϕ := fun i ↦ expDenom (S.g i)) (φ := fun _ ↦ idWeight) (κ := fun _ ↦ 1)
    (A := fun i t y ↦ (quadNonnegDecomp
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        trajectoryJet (shootingRHS f lam) i p.1 p.2 / (2 * 1))).1 (t, y))
    (B := fun i t y ↦ (quadNonnegDecomp
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        trajectoryJet (shootingRHS f lam) i p.1 p.2 / (2 * 1))).2 (t, y))
    (fun i ↦ isDenominatorFun_expDenom (S.g i))
    (fun i t _ y _ ↦ iteratedDeriv_two_expDenom_zero (S.g i) t y)
    (fun _ ↦ isWeightFun_idWeight)
    (fun i t y _ ↦ (contDiff_expDenom (S.g i) t y).contDiffAt)
    (fun _ ↦ contDiff_idWeight.contDiffAt)
    (fun i ↦ quadNonnegDecomp_mem_nonnegDecomposition (posTimeStateDomain 2) _)
  exact ⟨hgen.1, hgen.2 hu⟩

end ShootingNSFD

/-! ## 4. Bratu Dirichlet BVP Specialization and Exact Analytical Witness -/

section BratuBenchmark

/-- Exponential reaction function `w ↦ Real.exp w` of the one-dimensional Bratu equation
`u''(t) + lam * e^{u(t)} = 0`. -/
noncomputable def bratuReaction (w : ℝ) : ℝ := Real.exp w

/-- Defining equality for `Papers.arxiv_2510_03420.bratuReaction`. -/
theorem bratuReaction_def (w : ℝ) : bratuReaction w = Real.exp w := rfl

@[simp, grind =]
theorem bratuReaction_apply (w : ℝ) : bratuReaction w = Real.exp w := rfl

/-- `bratuReaction w = e^w` is strictly positive for every `w : ℝ`. -/
theorem bratuReaction_pos (w : ℝ) : 0 < bratuReaction w := Real.exp_pos w

/-- `bratuReaction` is smooth (`ContDiff ℝ k` for every `k : ℕ∞ω`, including `⊤`). -/
@[fun_prop]
theorem contDiff_bratuReaction {k : ℕ∞ω} : ContDiff ℝ k bratuReaction := Real.contDiff_exp

/-- `bratuReaction` is strictly convex on `univ`. -/
theorem strictConvexOn_bratuReaction : StrictConvexOn ℝ univ bratuReaction := strictConvexOn_exp

/-- `bratuReaction` is convex on `univ`. -/
theorem convexOn_bratuReaction : ConvexOn ℝ univ bratuReaction := convexOn_exp

/-- Exact Bratu eigenvalue parameter `2 / (Real.cosh (1 / 2)) ^ 2` corresponding to the unit
hyperbolic-secant profile on `[0, 1]`. -/
noncomputable def bratuBenchLam : ℝ := 2 / (Real.cosh (1 / 2)) ^ 2

/-- Defining equality for `Papers.arxiv_2510_03420.bratuBenchLam`. -/
theorem bratuBenchLam_def : bratuBenchLam = 2 / (Real.cosh (1 / 2)) ^ 2 := rfl

/-- `bratuBenchLam` is strictly positive. -/
theorem bratuBenchLam_pos : 0 < bratuBenchLam := by
  rw [bratuBenchLam_def]
  have hc : 0 < Real.cosh (1 / 2) := Real.cosh_pos (1 / 2)
  positivity

/-- Exact analytical positive solution
`u(t) = 2 * Real.log (Real.cosh (1 / 2) / Real.cosh (t - 1 / 2))` of the Bratu Dirichlet BVP on
`[0, 1]` at parameter `bratuBenchLam = 2 / (Real.cosh (1 / 2)) ^ 2`. -/
noncomputable def bratuBenchSol (t : ℝ) : ℝ :=
  2 * Real.log (Real.cosh (1 / 2) / Real.cosh (t - 1 / 2))

/-- Defining equality for `Papers.arxiv_2510_03420.bratuBenchSol`. -/
theorem bratuBenchSol_def (t : ℝ) :
    bratuBenchSol t = 2 * Real.log (Real.cosh (1 / 2) / Real.cosh (t - 1 / 2)) := rfl

/-- `bratuBenchSol` is `C^∞` on all of `ℝ`. -/
@[fun_prop]
theorem contDiff_bratuBenchSol {k : ℕ∞ω} : ContDiff ℝ k bratuBenchSol := by
  rw [show bratuBenchSol = fun s ↦ 2 * Real.log (Real.cosh (1 / 2) / Real.cosh (s - 1 / 2))
    from funext bratuBenchSol_def, contDiff_iff_contDiffAt]
  intro t
  have hc1 : Real.cosh (1 / 2 : ℝ) ≠ 0 := (Real.cosh_pos _).ne'
  have hc2 : Real.cosh (t - 1 / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have hdiv_ne : Real.cosh (1 / 2 : ℝ) / Real.cosh (t - 1 / 2) ≠ 0 := div_ne_zero hc1 hc2
  have hshift : ContDiffAt ℝ k (fun s : ℝ ↦ s - 1 / 2) t :=
    (contDiff_id.sub contDiff_const).contDiffAt
  have hcosh : ContDiffAt ℝ k (fun s : ℝ ↦ Real.cosh (s - 1 / 2)) t :=
    Real.contDiff_cosh.contDiffAt.comp t hshift
  have hquot : ContDiffAt ℝ k (fun s : ℝ ↦ Real.cosh (1 / 2) / Real.cosh (s - 1 / 2)) t :=
    ContDiffAt.div contDiffAt_const hcosh hc2
  exact contDiffAt_const.mul (hquot.log hdiv_ne)

private theorem hasDerivAt_bratuBenchSol (t : ℝ) :
    HasDerivAt bratuBenchSol (-2 * (Real.sinh (t - 1 / 2) / Real.cosh (t - 1 / 2))) t := by
  have heq : bratuBenchSol =
      fun s ↦ 2 * Real.log (Real.cosh (1 / 2)) - 2 * Real.log (Real.cosh (s - 1 / 2)) := by
    ext s
    rw [bratuBenchSol_def, Real.log_div (Real.cosh_pos _).ne' (Real.cosh_pos _).ne']
    ring
  rw [heq]
  have hcosh : HasDerivAt (fun s : ℝ ↦ Real.cosh (s - 1 / 2)) (Real.sinh (t - 1 / 2)) t := by
    have h1 := ((hasDerivAt_id' t).sub_const (1 / 2 : ℝ)).cosh
    rwa [mul_one] at h1
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (Real.cosh (s - 1 / 2)))
      (Real.sinh (t - 1 / 2) / Real.cosh (t - 1 / 2)) t :=
    hcosh.log (Real.cosh_pos _).ne'
  convert (hasDerivAt_const t (2 * Real.log (Real.cosh (1 / 2)))).sub (hlog.const_mul 2) using 1
  ring

private theorem iteratedDeriv_two_bratuBenchSol (t : ℝ) :
    iteratedDeriv 2 bratuBenchSol t = -2 / (Real.cosh (t - 1 / 2)) ^ 2 := by
  have hd1 : deriv bratuBenchSol =
      fun s ↦ -2 * (Real.sinh (s - 1 / 2) / Real.cosh (s - 1 / 2)) :=
    funext fun s ↦ (hasDerivAt_bratuBenchSol s).deriv
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1]
  have hsinh : HasDerivAt (fun s : ℝ ↦ Real.sinh (s - 1 / 2)) (Real.cosh (t - 1 / 2)) t := by
    have h1 := ((hasDerivAt_id' t).sub_const (1 / 2 : ℝ)).sinh
    rwa [mul_one] at h1
  have hcosh : HasDerivAt (fun s : ℝ ↦ Real.cosh (s - 1 / 2)) (Real.sinh (t - 1 / 2)) t := by
    have h1 := ((hasDerivAt_id' t).sub_const (1 / 2 : ℝ)).cosh
    rwa [mul_one] at h1
  have hc_ne : Real.cosh (t - 1 / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have hquot : HasDerivAt (fun s : ℝ ↦ -2 * (Real.sinh (s - 1 / 2) / Real.cosh (s - 1 / 2)))
      (-2 / (Real.cosh (t - 1 / 2)) ^ 2) t := by
    convert (hsinh.div hcosh hc_ne).const_mul (-2 : ℝ) using 1
    have hid := Real.cosh_sq_sub_sinh_sq (t - 1 / 2)
    have hnum : Real.cosh (t - 1 / 2) * Real.cosh (t - 1 / 2) -
        Real.sinh (t - 1 / 2) * Real.sinh (t - 1 / 2) = 1 := by
      linear_combination hid
    rw [hnum]
    ring
  exact hquot.deriv

/-- **Exact Bratu BVP witness**: `bratuBenchSol` is a genuine positive solution of the nonlinear
two-point Dirichlet BVP `u''(t) + bratuBenchLam * e^{u(t)} = 0` on `[0, 1]` with
`u(0) = u(1) = 0`. -/
theorem isPositiveDirichletBVPSol_bratuBenchSol :
    IsPositiveDirichletBVPSol bratuReaction bratuBenchLam 1 bratuBenchSol := by
  refine ⟨zero_lt_one, contDiff_bratuBenchSol.contDiffOn, fun t _ ↦ ?_, ?_, ?_, fun t ht ↦ ?_⟩
  · rw [iteratedDeriv_two_bratuBenchSol t, bratuBenchLam_def, bratuReaction_apply,
      bratuBenchSol_def]
    set r : ℝ := Real.cosh (1 / 2) / Real.cosh (t - 1 / 2)
    have hr_pos : 0 < r := div_pos (Real.cosh_pos _) (Real.cosh_pos _)
    have hexp_sq : Real.exp (2 * Real.log r) = r ^ 2 := by
      rw [two_mul, Real.exp_add, Real.exp_log hr_pos, sq]
    rw [hexp_sq]
    have hc1_ne : Real.cosh (1 / 2 : ℝ) ≠ 0 := (Real.cosh_pos _).ne'
    have hc2_ne : Real.cosh (t - 1 / 2) ≠ 0 := (Real.cosh_pos _).ne'
    dsimp only [r]
    field_simp [hc1_ne, hc2_ne]
    ring
  · rw [bratuBenchSol_def, zero_sub, Real.cosh_neg, div_self (Real.cosh_pos _).ne',
      Real.log_one, mul_zero]
  · rw [bratuBenchSol_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      div_self (Real.cosh_pos _).ne', Real.log_one, mul_zero]
  · rw [bratuBenchSol_def]
    have habs : |t - 1 / 2| < |1 / 2| := by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hcosh_lt : Real.cosh (t - 1 / 2) < Real.cosh (1 / 2) :=
      Real.cosh_lt_cosh.mpr habs
    have hdiv_gt : 1 < Real.cosh (1 / 2) / Real.cosh (t - 1 / 2) :=
      (one_lt_div (Real.cosh_pos _)).mpr hcosh_lt
    exact mul_pos zero_lt_two (Real.log_pos hdiv_gt)

/-- **Joint verification on the Bratu benchmark**: `bratuBenchSol` simultaneously satisfies all
hypotheses and conclusions of `positiveDirichletBVP_symmetry_and_monotonicity` and
`shootingGenNSFD_positivity_and_order_two` on `[0, 1]`, confirming midpoint symmetry
`bratuBenchSol t = bratuBenchSol (1 - t)`, strict slope positivity on `[0, 1 / 2)`, midpoint peak
attainment at `t = 1 / 2`, unconditional positivity preservation of `shootingExpNSFDStep`, and
`O(h^3)` local truncation error along `shootingCurve bratuBenchSol` on `Ioo 0 (1 / 2)`. -/
theorem bratuBench_verified :
    IsPositiveDirichletBVPSol bratuReaction bratuBenchLam 1 bratuBenchSol ∧
      (∀ t ∈ Icc (0 : ℝ) 1, bratuBenchSol t = bratuBenchSol (1 - t)) ∧
      (∀ t ∈ Ioc (0 : ℝ) (1 / 2), 0 < bratuBenchSol t) ∧
      ((∀ t ∈ Ioo (0 : ℝ) (1 / 2), 0 < deriv bratuBenchSol t) ∧
        0 < derivWithin bratuBenchSol (Icc 0 1) 0) ∧
      deriv bratuBenchSol (1 / 2) = 0 ∧
      IsMaxOn bratuBenchSol (Icc 0 1) (1 / 2) ∧
      IsPositivityPreserving
        (shootingExpNSFDStep bratuReaction bratuBenchLam
          (fun w _ ↦ (bratuReaction_pos w).le) bratuBenchLam_pos.le) ∧
      ∀ t ∈ Ioo (0 : ℝ) (1 / 2),
        shootingCurve bratuBenchSol t ∈ interior (ODE.nonnegOrthant (Fin 2)) ∧
          (fun h ↦ ‖shootingExpNSFDStep bratuReaction bratuBenchLam
              (fun w _ ↦ (bratuReaction_pos w).le) bratuBenchLam_pos.le
              h t (shootingCurve bratuBenchSol t) - shootingCurve bratuBenchSol (t + h)‖)
            =O[𝓝[>] 0] (fun h ↦ h ^ 3) := by
  have hsol := isPositiveDirichletBVPSol_bratuBenchSol
  obtain ⟨hsymm, hpos, hderiv, hmid, hmax⟩ :=
    positiveDirichletBVP_symmetry_and_monotonicity bratuBenchLam_pos
      (fun w _ ↦ bratuReaction_pos w) hsol
  obtain ⟨hpos_pres, hloc⟩ :=
    shootingGenNSFD_positivity_and_order_two bratuBenchLam_pos
      (fun w _ ↦ bratuReaction_pos w) contDiff_bratuReaction hsol
  exact ⟨hsol, hsymm, hpos, hderiv, hmid, hmax, hpos_pres, hloc⟩

end BratuBenchmark

end Papers.arxiv_2510_03420
