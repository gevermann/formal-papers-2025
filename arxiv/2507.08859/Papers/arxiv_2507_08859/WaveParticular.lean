/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor I. Korzyuk, Jan V. Rudzko,
   Vladislav V. Kolyachko, "A Mixed Problem for the Wave Equation in a Curvilinear Half-Strip with
   Discontinuous Initial Data", arXiv:2507.08859 (v1), https://arxiv.org/abs/2507.08859, DOI:
   10.29235/1561-2430-2025-61-3-183-194. Original paper copyright (c) 2025 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Mathlib.Analysis.SpecialFunctions.Exp

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Planar Wave Operator, Intrinsic Domain Partials, and Boundary ODE Solver

This module develops PDE and ODE analytical foundations for the mixed problem for the
one-dimensional wave equation in a curvilinear half-strip (`arXiv:2507.08859v1`):

1. **Planar wave operator and d'Alembert characteristic calculus**: the operator
   `waveOp a u = ∂_t² u - a² ∂_x² u`, traveling-wave differentiation formulas, the characteristic
   pullback mixed-partial identity, the general `C²` d'Alembert decomposition theorem on open
   preconnected horizontally/vertically convex planar domains, and uniqueness of characteristic
   splittings up to a constant shift.
2. **Intrinsic planar partial derivatives and wave operator on subsets**: the intrinsic operators
   `partialFstWithin`, `partialSndWithin`, and `waveOpWithin` on arbitrary planar domains
   `S : Set (ℝ × ℝ)` defined via `fderivWithin`, together with set congruence, agreement with
   unrestricted derivatives, `C¹`/`C⁰` regularity on `UniqueDiffOn` domains, mixed-partial symmetry
   and wave-equation extension to closures of open sets, linearity, curve and coordinate-slice
   chain rules, and intrinsic d'Alembert traveling-wave calculus on `S`.
3. **Second-order constant-coefficient boundary ODE solver**: closed-form integrating-factor
   solution `boundaryOdeSol` and first derivative `boundaryOdeDeriv` for the right-boundary ODE
   `a² P''(z) + b P'(z) = h(z)` on `[z₀, z₁]` with initial data `(P₀, P₁)` at `z₀`, together with
   `C²([z₀, z₁])` regularity, uniqueness, constant-shift covariance, congruence, and zero-data
   vanishing.

## Main declarations

* `Papers.arxiv_2507_08859.waveOp`, `Papers.arxiv_2507_08859.waveOp_travelingWave_eq_zero`,
  `Papers.arxiv_2507_08859.charPullback`,
  `Papers.arxiv_2507_08859.partialFst_partialSnd_charPullback_eq`,
  `Papers.arxiv_2507_08859.exists_add_decomp_of_partialFst_partialSnd_eq_zero`,
  `Papers.arxiv_2507_08859.exists_dAlembert_decomp_of_waveOp_eq_zero`,
  `Papers.arxiv_2507_08859.exists_const_of_travelingWave_eq_zero`,
  `Papers.arxiv_2507_08859.exists_const_shift_of_travelingWave_eq`
* `Papers.arxiv_2507_08859.partialFstWithin`, `Papers.arxiv_2507_08859.partialSndWithin`,
  `Papers.arxiv_2507_08859.waveOpWithin`,
  `Papers.arxiv_2507_08859.waveOpWithin_eq_waveOp_of_contDiffAt`,
  `Papers.arxiv_2507_08859.waveOpWithin_eq_waveOp_of_isOpen_subset`,
  `Papers.arxiv_2507_08859.contDiffOn_one_partialFstWithin`,
  `Papers.arxiv_2507_08859.contDiffOn_one_partialSndWithin`,
  `Papers.arxiv_2507_08859.continuousOn_waveOpWithin`,
  `Papers.arxiv_2507_08859.partialFstWithin_partialSndWithin_eq`,
  `Papers.arxiv_2507_08859.waveOpWithin_eq_of_closure`,
  `Papers.arxiv_2507_08859.hasDerivWithinAt_comp_curve_within`,
  `Papers.arxiv_2507_08859.derivWithin_fst_slice`,
  `Papers.arxiv_2507_08859.derivWithin_twice_fst_slice`,
  `Papers.arxiv_2507_08859.derivWithin_snd_slice`,
  `Papers.arxiv_2507_08859.derivWithin_twice_snd_slice`,
  `Papers.arxiv_2507_08859.contDiffOn_two_travelingWave`,
  `Papers.arxiv_2507_08859.partialFstWithin_travelingWave`,
  `Papers.arxiv_2507_08859.partialSndWithin_travelingWave`,
  `Papers.arxiv_2507_08859.partialFstWithin_twice_travelingWave`,
  `Papers.arxiv_2507_08859.partialSndWithin_twice_travelingWave`,
  `Papers.arxiv_2507_08859.waveOpWithin_travelingWave_eq_zero`
* `Papers.arxiv_2507_08859.boundaryOdeSol`, `Papers.arxiv_2507_08859.boundaryOdeDeriv`,
  `Papers.arxiv_2507_08859.hasDerivWithinAt_boundaryOdeSol`,
  `Papers.arxiv_2507_08859.hasDerivWithinAt_boundaryOdeDeriv`,
  `Papers.arxiv_2507_08859.boundaryOdeSol_ode`,
  `Papers.arxiv_2507_08859.contDiffOn_two_boundaryOdeSol`,
  `Papers.arxiv_2507_08859.boundaryOdeSol_unique`,
  `Papers.arxiv_2507_08859.boundaryOdeSol_shift_P₀`,
  `Papers.arxiv_2507_08859.boundaryOdeSol_congr`,
  `Papers.arxiv_2507_08859.boundaryOdeSol_zero_data`

## Source correspondence

* `KRK_preprint_vesti.tex` (`arXiv:2507.08859v1`):
  * Section 1, Eqs. (1)–(3): `Papers.arxiv_2507_08859.waveOp`,
    `Papers.arxiv_2507_08859.partialFstWithin`,
    `Papers.arxiv_2507_08859.partialSndWithin`, `Papers.arxiv_2507_08859.waveOpWithin`.
  * Section 3, Eqs. (9), (11)–(12): `Papers.arxiv_2507_08859.waveOp_travelingWave_eq_zero`,
    `Papers.arxiv_2507_08859.exists_dAlembert_decomp_of_waveOp_eq_zero`,
    `Papers.arxiv_2507_08859.exists_const_shift_of_travelingWave_eq`,
    `Papers.arxiv_2507_08859.waveOpWithin_travelingWave_eq_zero`.
  * Section 3, Eqs. (16)–(18), Assertion 7, and Section 4, Eqs. (37), (42):
    `Papers.arxiv_2507_08859.boundaryOdeSol`, `Papers.arxiv_2507_08859.boundaryOdeDeriv`,
    `Papers.arxiv_2507_08859.boundaryOdeSol_ode`,
    `Papers.arxiv_2507_08859.contDiffOn_two_boundaryOdeSol`,
    `Papers.arxiv_2507_08859.boundaryOdeSol_unique`,
    `Papers.arxiv_2507_08859.boundaryOdeSol_shift_P₀`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_08859

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

/-! ### 1. Planar Wave Operator and d'Alembert Characteristic Calculus -/

section WaveOperator

/-- One-dimensional planar wave operator `(∂_t² - a² ∂_x²) u(t, x)` at `p = (t, x) ∈ ℝ × ℝ`. -/
noncomputable def waveOp (a : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialFst (partialFst u) p - a ^ 2 * partialSnd (partialSnd u) p

/-- Definitional unfolding of `Papers.arxiv_2507_08859.waveOp`. -/
theorem waveOp_def (a : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    waveOp a u p = partialFst (partialFst u) p - a ^ 2 * partialSnd (partialSnd u) p := rfl

@[simp]
theorem waveOp_const (a c : ℝ) (p : ℝ × ℝ) : waveOp a (fun _ ↦ c) p = 0 := by
  have h1 : partialFst (fun _ : ℝ × ℝ ↦ c) = fun _ ↦ 0 := funext fun q ↦ partialFst_const c q
  have h2 : partialSnd (fun _ : ℝ × ℝ ↦ c) = fun _ ↦ 0 := funext fun q ↦ partialSnd_const c q
  rw [waveOp_def, h1, h2]; simp

@[simp]
theorem waveOp_zero (a : ℝ) (p : ℝ × ℝ) : waveOp a 0 p = 0 := waveOp_const a 0 p

/-- Scalar multiplication commutes unconditionally with `Papers.arxiv_2507_08859.waveOp`. -/
theorem waveOp_const_mul (a c : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    waveOp a (fun q ↦ c * u q) p = c * waveOp a u p := by
  have h1 : partialFst (fun q ↦ c * u q) = fun q ↦ c * partialFst u q :=
    funext fun q ↦ by simpa [smul_eq_mul] using partialFst_const_smul c u q
  have h2 : partialSnd (fun q ↦ c * u q) = fun q ↦ c * partialSnd u q :=
    funext fun q ↦ by simpa [smul_eq_mul] using partialSnd_const_smul c u q
  have h11 : partialFst (fun q ↦ c * partialFst u q) p = c * partialFst (partialFst u) p := by
    simpa [smul_eq_mul] using partialFst_const_smul c (partialFst u) p
  have h22 : partialSnd (fun q ↦ c * partialSnd u q) p = c * partialSnd (partialSnd u) p := by
    simpa [smul_eq_mul] using partialSnd_const_smul c (partialSnd u) p
  rw [waveOp_def, waveOp_def, h1, h2, h11, h22]; ring

@[simp]
theorem waveOp_neg (a : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    waveOp a (fun q ↦ -u q) p = -waveOp a u p := by
  simpa using waveOp_const_mul a (-1) u p

/-- Local congruence of `Papers.arxiv_2507_08859.waveOp` on an open planar set `Ω`. -/
theorem waveOp_congrOn {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {a : ℝ} {u v : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hp : p ∈ Ω) (h : EqOn u v Ω) : waveOp a u p = waveOp a v p := by
  rw [waveOp_def, waveOp_def, partialFst_congrOn hΩ hp (fun _ hq ↦ partialFst_congrOn hΩ hq h),
    partialSnd_congrOn hΩ hp (fun _ hq ↦ partialSnd_congrOn hΩ hq h)]

private lemma exists_isOpen_contDiffOn_of_contDiffAt {n : WithTop ℕ∞} {u : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hu : ContDiffAt ℝ n u p) (hn : n = ∞ → n = ω := by simp) :
    ∃ Ω : Set (ℝ × ℝ), IsOpen Ω ∧ p ∈ Ω ∧ ContDiffOn ℝ n u Ω := by
  obtain ⟨U, hU, huU⟩ := hu.contDiffOn (m := n) le_rfl hn
  obtain ⟨Ω, hΩU, hΩopen, hpΩ⟩ := _root_.mem_nhds_iff.mp hU
  exact ⟨Ω, hΩopen, hpΩ, huU.mono hΩU⟩

/-- Additivity of `Papers.arxiv_2507_08859.waveOp` for functions `C²` at `p`. -/
theorem waveOp_add {a : ℝ} {u v : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    waveOp a (fun q ↦ u q + v q) p = waveOp a u p + waveOp a v p := by
  obtain ⟨Ω₁, hΩ₁, hp₁, hu₁⟩ := exists_isOpen_contDiffOn_of_contDiffAt hu
  obtain ⟨Ω₂, hΩ₂, hp₂, hv₂⟩ := exists_isOpen_contDiffOn_of_contDiffAt hv
  let Ω := Ω₁ ∩ Ω₂
  have hΩ : IsOpen Ω := hΩ₁.inter hΩ₂
  have hp : p ∈ Ω := ⟨hp₁, hp₂⟩
  have huΩ : ContDiffOn ℝ 2 u Ω := hu₁.mono inter_subset_left
  have hvΩ : ContDiffOn ℝ 2 v Ω := hv₂.mono inter_subset_right
  have hu1 : ContDiffOn ℝ 1 u Ω := huΩ.of_le (by norm_num)
  have hv1 : ContDiffOn ℝ 1 v Ω := hvΩ.of_le (by norm_num)
  rw [waveOp_def, waveOp_def, waveOp_def,
    partialFst_congrOn hΩ hp (fun _ hq ↦ hu1.partialFst_add hv1 hΩ hq),
    (huΩ.partialFst hΩ).partialFst_add (hvΩ.partialFst hΩ) hΩ hp,
    partialSnd_congrOn hΩ hp (fun _ hq ↦ hu1.partialSnd_add hv1 hΩ hq),
    (huΩ.partialSnd hΩ).partialSnd_add (hvΩ.partialSnd hΩ) hΩ hp]; ring

/-- Subtractivity of `Papers.arxiv_2507_08859.waveOp` for functions `C²` at `p`. -/
theorem waveOp_sub {a : ℝ} {u v : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    waveOp a (fun q ↦ u q - v q) p = waveOp a u p - waveOp a v p := by
  have heq : (fun q ↦ u q - v q) = fun q ↦ u q + -v q := funext fun _ ↦ sub_eq_add_neg _ _
  rw [heq, waveOp_add hu hv.neg, waveOp_neg, sub_eq_add_neg]

/-! #### Forward d'Alembert traveling-wave calculus -/

/-- First time partial derivative of a d'Alembert traveling wave `g(x - a t) + p(x + a t)`. -/
theorem partialFst_travelingWave (a : ℝ) {g p : ℝ → ℝ} {q : ℝ × ℝ}
    (hg : DifferentiableAt ℝ g (q.2 - a * q.1))
    (hp : DifferentiableAt ℝ p (q.2 + a * q.1)) :
    partialFst (fun r : ℝ × ℝ ↦ g (r.2 - a * r.1) + p (r.2 + a * r.1)) q =
      -a * deriv g (q.2 - a * q.1) + a * deriv p (q.2 + a * q.1) := by
  have h1 : HasDerivAt (fun t ↦ g (q.2 - a * t)) (deriv g (q.2 - a * q.1) * (-a)) q.1 := by
    have hlin : HasDerivAt (fun t ↦ q.2 - a * t) (-a) q.1 :=
      (((hasDerivAt_id q.1).const_mul a).const_sub q.2).congr_deriv (by ring)
    exact hg.hasDerivAt.comp q.1 hlin
  have h2 : HasDerivAt (fun t ↦ p (q.2 + a * t)) (deriv p (q.2 + a * q.1) * a) q.1 := by
    have hlin : HasDerivAt (fun t ↦ q.2 + a * t) a q.1 :=
      (((hasDerivAt_id q.1).const_mul a).const_add q.2).congr_deriv (by ring)
    exact hp.hasDerivAt.comp q.1 hlin
  rw [partialFst_def]
  change deriv (fun t ↦ g (q.2 - a * t) + p (q.2 + a * t)) q.1 = _
  rw [(h1.fun_add h2).deriv]
  ring

/-- First spatial partial derivative of a d'Alembert traveling wave `g(x - a t) + p(x + a t)`. -/
theorem partialSnd_travelingWave (a : ℝ) {g p : ℝ → ℝ} {q : ℝ × ℝ}
    (hg : DifferentiableAt ℝ g (q.2 - a * q.1))
    (hp : DifferentiableAt ℝ p (q.2 + a * q.1)) :
    partialSnd (fun r : ℝ × ℝ ↦ g (r.2 - a * r.1) + p (r.2 + a * r.1)) q =
      deriv g (q.2 - a * q.1) + deriv p (q.2 + a * q.1) := by
  have h1 : HasDerivAt (fun x ↦ g (x - a * q.1)) (deriv g (q.2 - a * q.1) * 1) q.2 :=
    hg.hasDerivAt.comp q.2 ((hasDerivAt_id q.2).sub_const (a * q.1))
  have h2 : HasDerivAt (fun x ↦ p (x + a * q.1)) (deriv p (q.2 + a * q.1) * 1) q.2 :=
    hp.hasDerivAt.comp q.2 ((hasDerivAt_id q.2).add_const (a * q.1))
  rw [partialSnd_def]
  change deriv (fun x ↦ g (x - a * q.1) + p (x + a * q.1)) q.2 = _
  rw [(h1.fun_add h2).deriv]
  ring

private lemma differentiableAt_deriv_of_contDiffAt_two {g : ℝ → ℝ} {z : ℝ}
    (hg : ContDiffAt ℝ 2 g z) : DifferentiableAt ℝ (deriv g) z := by
  obtain ⟨U, hU, hgU⟩ := hg.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨V, hVU, hVopen, hzV⟩ := _root_.mem_nhds_iff.mp hU
  exact ((hgU.mono hVU).deriv_of_isOpen hVopen (m := 1) (by norm_num)).differentiableOn
    one_ne_zero z hzV |>.differentiableAt (hVopen.mem_nhds hzV)

/-- Second time partial derivative of a `C²` d'Alembert traveling wave `g(x - a t) + p(x + a t)`. -/
theorem partialFst_partialFst_travelingWave (a : ℝ) {g p : ℝ → ℝ} {q : ℝ × ℝ}
    (hg : ContDiffAt ℝ 2 g (q.2 - a * q.1))
    (hp : ContDiffAt ℝ 2 p (q.2 + a * q.1)) :
    partialFst (partialFst fun r : ℝ × ℝ ↦ g (r.2 - a * r.1) + p (r.2 + a * r.1)) q =
      a ^ 2 * (deriv (deriv g) (q.2 - a * q.1) + deriv (deriv p) (q.2 + a * q.1)) := by
  have hg_ev : ∀ᶠ t in 𝓝 q.1, DifferentiableAt ℝ g (q.2 - a * t) := by
    have hc : ContinuousAt (fun t : ℝ ↦ q.2 - a * t) q.1 := by fun_prop
    filter_upwards [hc.eventually (hg.eventually (by simp))] with t ht
    exact ht.differentiableAt (by norm_num)
  have hp_ev : ∀ᶠ t in 𝓝 q.1, DifferentiableAt ℝ p (q.2 + a * t) := by
    have hc : ContinuousAt (fun t : ℝ ↦ q.2 + a * t) q.1 := by fun_prop
    filter_upwards [hc.eventually (hp.eventually (by simp))] with t ht
    exact ht.differentiableAt (by norm_num)
  have heq : (fun t ↦ partialFst (fun r : ℝ × ℝ ↦ g (r.2 - a * r.1) + p (r.2 + a * r.1))
      (t, q.2)) =ᶠ[𝓝 q.1]
      fun t ↦ -a * deriv g (q.2 - a * t) + a * deriv p (q.2 + a * t) := by
    filter_upwards [hg_ev, hp_ev] with t hgt hpt
    exact partialFst_travelingWave a (q := (t, q.2)) hgt hpt
  have hdg := (differentiableAt_deriv_of_contDiffAt_two hg).hasDerivAt
  have hdp := (differentiableAt_deriv_of_contDiffAt_two hp).hasDerivAt
  have hd1 : HasDerivAt (fun t ↦ -a * deriv g (q.2 - a * t))
      (-a * (deriv (deriv g) (q.2 - a * q.1) * (-a))) q.1 := by
    have hlin : HasDerivAt (fun t ↦ q.2 - a * t) (-a) q.1 :=
      (((hasDerivAt_id q.1).const_mul a).const_sub q.2).congr_deriv (by ring)
    exact (hdg.comp q.1 hlin).const_mul (-a)
  have hd2 : HasDerivAt (fun t ↦ a * deriv p (q.2 + a * t))
      (a * (deriv (deriv p) (q.2 + a * q.1) * a)) q.1 := by
    have hlin : HasDerivAt (fun t ↦ q.2 + a * t) a q.1 :=
      (((hasDerivAt_id q.1).const_mul a).const_add q.2).congr_deriv (by ring)
    exact (hdp.comp q.1 hlin).const_mul a
  rw [partialFst_def, heq.deriv_eq, (hd1.fun_add hd2).deriv]
  ring

/-- Second spatial partial derivative of a `C²` d'Alembert traveling wave
`g(x - a t) + p(x + a t)`. -/
theorem partialSnd_partialSnd_travelingWave (a : ℝ) {g p : ℝ → ℝ} {q : ℝ × ℝ}
    (hg : ContDiffAt ℝ 2 g (q.2 - a * q.1))
    (hp : ContDiffAt ℝ 2 p (q.2 + a * q.1)) :
    partialSnd (partialSnd fun r : ℝ × ℝ ↦ g (r.2 - a * r.1) + p (r.2 + a * r.1)) q =
      deriv (deriv g) (q.2 - a * q.1) + deriv (deriv p) (q.2 + a * q.1) := by
  have hg_ev : ∀ᶠ x in 𝓝 q.2, DifferentiableAt ℝ g (x - a * q.1) := by
    have hc : ContinuousAt (fun x : ℝ ↦ x - a * q.1) q.2 := by fun_prop
    filter_upwards [hc.eventually (hg.eventually (by simp))] with x hx
    exact hx.differentiableAt (by norm_num)
  have hp_ev : ∀ᶠ x in 𝓝 q.2, DifferentiableAt ℝ p (x + a * q.1) := by
    have hc : ContinuousAt (fun x : ℝ ↦ x + a * q.1) q.2 := by fun_prop
    filter_upwards [hc.eventually (hp.eventually (by simp))] with x hx
    exact hx.differentiableAt (by norm_num)
  have heq : (fun x ↦ partialSnd (fun r : ℝ × ℝ ↦ g (r.2 - a * r.1) + p (r.2 + a * r.1))
      (q.1, x)) =ᶠ[𝓝 q.2]
      fun x ↦ deriv g (x - a * q.1) + deriv p (x + a * q.1) := by
    filter_upwards [hg_ev, hp_ev] with x hgx hpx
    exact partialSnd_travelingWave a (q := (q.1, x)) hgx hpx
  have hdg := (differentiableAt_deriv_of_contDiffAt_two hg).hasDerivAt
  have hdp := (differentiableAt_deriv_of_contDiffAt_two hp).hasDerivAt
  have hd1 : HasDerivAt (fun x ↦ deriv g (x - a * q.1))
      (deriv (deriv g) (q.2 - a * q.1) * 1) q.2 :=
    (hdg.comp q.2 ((hasDerivAt_id q.2).sub_const (a * q.1))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hd2 : HasDerivAt (fun x ↦ deriv p (x + a * q.1))
      (deriv (deriv p) (q.2 + a * q.1) * 1) q.2 :=
    (hdp.comp q.2 ((hasDerivAt_id q.2).add_const (a * q.1))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  rw [partialSnd_def, heq.deriv_eq, (hd1.fun_add hd2).deriv]
  ring

/-- Any `C²` d'Alembert superposition `g(x - a t) + p(x + a t)` solves the homogeneous wave
equation `waveOp a u = 0`. -/
theorem waveOp_travelingWave_eq_zero (a : ℝ) {g p : ℝ → ℝ} {q : ℝ × ℝ}
    (hg : ContDiffAt ℝ 2 g (q.2 - a * q.1))
    (hp : ContDiffAt ℝ 2 p (q.2 + a * q.1)) :
    waveOp a (fun r : ℝ × ℝ ↦ g (r.2 - a * r.1) + p (r.2 + a * r.1)) q = 0 := by
  rw [waveOp_def, partialFst_partialFst_travelingWave a hg hp,
    partialSnd_partialSnd_travelingWave a hg hp, sub_self]

/-! #### Characteristic pullback and mixed partial identity -/

/-- Pullback of a planar function `u(t, x)` to characteristic coordinates `(ξ, η) = (x - a t,
x + a t)` via the inverse map `(ξ, η) ↦ ((η - ξ) / (2 a), (ξ + η) / 2)`. -/
noncomputable def charPullback (a : ℝ) (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  u ((q.2 - q.1) / (2 * a), (q.1 + q.2) / 2)

/-- Definitional unfolding of `Papers.arxiv_2507_08859.charPullback`. -/
theorem charPullback_def (a : ℝ) (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    charPullback a u q = u ((q.2 - q.1) / (2 * a), (q.1 + q.2) / 2) := rfl

@[simp, grind =]
theorem charPullback_apply (a : ℝ) (u : ℝ × ℝ → ℝ) (ξ η : ℝ) :
    charPullback a u (ξ, η) = u ((η - ξ) / (2 * a), (ξ + η) / 2) := rfl

/-- Evaluating `charPullback a u` at `(p.2 - a * p.1, p.2 + a * p.1)` recovers `u p` (`a ≠ 0`). -/
theorem charPullback_charCoords {a : ℝ} (ha : a ≠ 0) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    charPullback a u (p.2 - a * p.1, p.2 + a * p.1) = u p := by
  rw [charPullback_apply]
  congr 1
  ext <;> dsimp <;> field_simp [ha] <;> ring

/-- Mixed-partial factorization of the planar wave operator in characteristic coordinates:
`∂_ξ ∂_η (charPullback a u)(ξ, η) = - waveOp a u ((η - ξ)/(2 a), (ξ + η)/2) / (4 a²)`. -/
theorem partialFst_partialSnd_charPullback_eq {a : ℝ} (ha : a ≠ 0) {u : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u ((q.2 - q.1) / (2 * a), (q.1 + q.2) / 2)) :
    partialFst (partialSnd (charPullback a u)) q =
      -waveOp a u ((q.2 - q.1) / (2 * a), (q.1 + q.2) / 2) / (4 * a ^ 2) := by
  set Φ : ℝ × ℝ → ℝ × ℝ := fun r ↦ ((r.2 - r.1) / (2 * a), (r.1 + r.2) / 2)
  obtain ⟨Ω, hΩ, hqΩ, huΩ⟩ := exists_isOpen_contDiffOn_of_contDiffAt hu
  have hu1 : ContDiffOn ℝ 1 u Ω := huΩ.of_le (by norm_num)
  have hΦ_cont : Continuous Φ := by fun_prop
  have hSnd_near : ∀ r, Φ r ∈ Ω →
      partialSnd (charPullback a u) r =
        (1 / (2 * a)) * partialFst u (Φ r) + (1 / 2) * partialSnd u (Φ r) := by
    intro r hr
    have ht : HasDerivAt (fun η ↦ (η - r.1) / (2 * a)) (1 / (2 * a)) r.2 := by
      simpa [one_div] using ((hasDerivAt_id r.2).sub_const r.1).div_const (2 * a)
    have hx : HasDerivAt (fun η ↦ (r.1 + η) / 2) (1 / 2) r.2 := by
      simpa [one_div] using ((hasDerivAt_id r.2).const_add r.1).div_const 2
    have hc := hasDerivAt_comp_curve hΩ hu1 hr ht hx
    rw [partialSnd_def]
    simpa [charPullback_def, Φ, smul_eq_mul] using hc.deriv
  have hmem : ∀ᶠ ξ in 𝓝 q.1, Φ (ξ, q.2) ∈ Ω :=
    (hΦ_cont.comp (continuous_id.prodMk continuous_const)).continuousAt.preimage_mem_nhds
      (hΩ.mem_nhds hqΩ)
  have heq : (fun ξ ↦ partialSnd (charPullback a u) (ξ, q.2)) =ᶠ[𝓝 q.1]
      fun ξ ↦ (1 / (2 * a)) * partialFst u (Φ (ξ, q.2)) +
        (1 / 2) * partialSnd u (Φ (ξ, q.2)) :=
    hmem.mono fun ξ hξ ↦ hSnd_near (ξ, q.2) hξ
  have ht' : HasDerivAt (fun ξ ↦ (q.2 - ξ) / (2 * a)) (-1 / (2 * a)) q.1 := by
    simpa [neg_div] using ((hasDerivAt_const q.1 q.2).sub (hasDerivAt_id q.1)).div_const (2 * a)
  have hx' : HasDerivAt (fun ξ ↦ (ξ + q.2) / 2) (1 / 2) q.1 := by
    simpa [one_div] using ((hasDerivAt_id q.1).add_const q.2).div_const 2
  have hd1 := (hasDerivAt_comp_curve hΩ (huΩ.partialFst hΩ) hqΩ ht' hx').const_mul (1 / (2 * a))
  have hd2 := (hasDerivAt_comp_curve hΩ (huΩ.partialSnd hΩ) hqΩ ht' hx').const_mul (1 / 2)
  have hsymm := partialFst_partialSnd_eq_partialSnd_partialFst hΩ huΩ hqΩ
  rw [partialFst_def, heq.deriv_eq]
  change deriv (fun y ↦ 1 / (2 * a) * partialFst u ((q.2 - y) / (2 * a), (y + q.2) / 2) +
    1 / 2 * partialSnd u ((q.2 - y) / (2 * a), (y + q.2) / 2)) q.1 = _
  rw [(hd1.fun_add hd2).deriv]
  simp only [smul_eq_mul] at hsymm ⊢
  rw [waveOp_def, hsymm]
  field_simp [ha]
  ring

/-! #### General d'Alembert decomposition on horizontally and vertically convex open sets -/

private lemma convex_of_isPreconnected_real {I : Set ℝ} (hI : IsPreconnected I) : Convex ℝ I := by
  intro x hx y hy c d hc hd hcd
  simp only [smul_eq_mul]
  have hcx : c * x + d * x = x := by rw [← add_mul, hcd, one_mul]
  have hcy : c * y + d * y = y := by rw [← add_mul, hcd, one_mul]
  rcases le_total x y with hxy | hyx
  · exact hI.Icc_subset hx hy ⟨by linarith [mul_le_mul_of_nonneg_left hxy hd],
      by linarith [mul_le_mul_of_nonneg_left hxy hc]⟩
  · exact hI.Icc_subset hy hx ⟨by linarith [mul_le_mul_of_nonneg_left hyx hc],
      by linarith [mul_le_mul_of_nonneg_left hyx hd]⟩

private lemma hasDerivAt_intervalIntegral_open_convex {I : Set ℝ} (hI : IsOpen I)
    (hIc : Convex ℝ I) {x₀ x : ℝ} (hx₀ : x₀ ∈ I) (hx : x ∈ I) {g : ℝ → ℝ}
    (hg : ContinuousOn g I) : HasDerivAt (fun t ↦ ∫ s in x₀..t, g s) (g x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (hg.mono (hIc.ordConnected.uIcc_subset hx₀ hx)).intervalIntegrable
    (hg.stronglyMeasurableAtFilter hI x hx) (hg.continuousAt (hI.mem_nhds hx))

/-- **General `C²` additive decomposition theorem**: if `S ⊆ ℝ × ℝ` is open, preconnected,
horizontally convex, and vertically convex, and `U ∈ C²(S)` satisfies `∂_ξ ∂_η U = 0` on `S`,
then `U(ξ, η) = G(ξ) + P(η)` on `S` for some `G ∈ C²(π₁(S))` and `P ∈ C²(π₂(S))`. -/
theorem exists_add_decomp_of_partialFst_partialSnd_eq_zero {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    (hconn : IsPreconnected S) (hhoriz : ∀ η, Convex ℝ {ξ | (ξ, η) ∈ S})
    (hvert : ∀ ξ, Convex ℝ {η | (ξ, η) ∈ S}) {U : ℝ × ℝ → ℝ}
    (hU : ContDiffOn ℝ 2 U S) (hmix : ∀ q ∈ S, partialFst (partialSnd U) q = 0) :
    ∃ G P : ℝ → ℝ, ContDiffOn ℝ 2 G (Prod.fst '' S) ∧ ContDiffOn ℝ 2 P (Prod.snd '' S) ∧
      ∀ q ∈ S, U q = G q.1 + P q.2 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
  · exact ⟨0, 0, by simp, by simp, by simp⟩
  let I₁ : Set ℝ := Prod.fst '' S
  let I₂ : Set ℝ := Prod.snd '' S
  have hI₁_open : IsOpen I₁ := isOpenMap_fst S hS
  have hI₂_open : IsOpen I₂ := isOpenMap_snd S hS
  have hI₁_conv : Convex ℝ I₁ :=
    convex_of_isPreconnected_real (hconn.image Prod.fst continuous_fst.continuousOn)
  have hI₂_conv : Convex ℝ I₂ :=
    convex_of_isPreconnected_real (hconn.image Prod.snd continuous_snd.continuousOn)
  have hU₁_c1 : ContDiffOn ℝ 1 (partialFst U) S := hU.partialFst hS
  have hU₂_c1 : ContDiffOn ℝ 1 (partialSnd U) S := hU.partialSnd hS
  have hU₁_indep : ∀ {ξ η₁ η₂ : ℝ}, (ξ, η₁) ∈ S → (ξ, η₂) ∈ S →
      partialFst U (ξ, η₁) = partialFst U (ξ, η₂) := fun {ξ η₁ η₂} h1 h2 ↦ by
    refine (hS.preimage (continuous_const.prodMk continuous_id)).is_const_of_deriv_eq_zero
      (hvert ξ).isPreconnected (f := fun η ↦ partialFst U (ξ, η))
      (fun _ hη ↦ (hU₁_c1.differentiableAt_snd hS le_rfl hη).differentiableWithinAt) ?_ h1 h2
    intro η hη; change partialSnd (partialFst U) (ξ, η) = 0
    rw [← partialFst_partialSnd_eq_partialSnd_partialFst (p := (ξ, η)) hS hU hη]
    exact hmix (ξ, η) hη
  have hU₂_indep : ∀ {ξ₁ ξ₂ η : ℝ}, (ξ₁, η) ∈ S → (ξ₂, η) ∈ S →
      partialSnd U (ξ₁, η) = partialSnd U (ξ₂, η) := fun {ξ₁ ξ₂ η} h1 h2 ↦
    (hS.preimage (continuous_id.prodMk continuous_const)).is_const_of_deriv_eq_zero
      (hhoriz η).isPreconnected (f := fun ξ ↦ partialSnd U (ξ, η))
      (fun _ hξ ↦ (hU₂_c1.differentiableAt_fst hS le_rfl hξ).differentiableWithinAt)
      (fun ξ hξ ↦ hmix (ξ, η) hξ) h1 h2
  let g₁ : ℝ → ℝ := fun ξ ↦ if h : ∃ η, (ξ, η) ∈ S then partialFst U (ξ, Classical.choose h) else 0
  let p₁ : ℝ → ℝ := fun η ↦ if h : ∃ ξ, (ξ, η) ∈ S then partialSnd U (Classical.choose h, η) else 0
  have hg₁_eq : ∀ {ξ η : ℝ}, (ξ, η) ∈ S → g₁ ξ = partialFst U (ξ, η) := fun {ξ η} hξη ↦ by
    have hex : ∃ η', (ξ, η') ∈ S := ⟨η, hξη⟩
    simp only [g₁, hex, ↓reduceDIte]; exact hU₁_indep (Classical.choose_spec hex) hξη
  have hp₁_eq : ∀ {ξ η : ℝ}, (ξ, η) ∈ S → p₁ η = partialSnd U (ξ, η) := fun {ξ η} hξη ↦ by
    have hex : ∃ ξ', (ξ', η) ∈ S := ⟨ξ, hξη⟩
    simp only [p₁, hex, ↓reduceDIte]; exact hU₂_indep (Classical.choose_spec hex) hξη
  have hg₁_c1 : ContDiffOn ℝ 1 g₁ I₁ := by
    rintro _ ⟨⟨ξ₀, η₀⟩, hq, rfl⟩
    refine (((hU₁_c1.contDiffAt (hS.mem_nhds hq)).comp ξ₀
      (contDiffAt_id.prodMk contDiffAt_const)).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(hS.preimage (continuous_id.prodMk continuous_const)).mem_nhds hq] with _ hξ
    exact hg₁_eq hξ
  have hp₁_c1 : ContDiffOn ℝ 1 p₁ I₂ := by
    rintro _ ⟨⟨ξ₀, η₀⟩, hq, rfl⟩
    refine (((hU₂_c1.contDiffAt (hS.mem_nhds hq)).comp η₀
      (contDiffAt_const.prodMk contDiffAt_id)).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(hS.preimage (continuous_const.prodMk continuous_id)).mem_nhds hq] with _ hη
    exact hp₁_eq hη
  let G : ℝ → ℝ := fun ξ ↦ ∫ s in q₀.1..ξ, g₁ s
  let P : ℝ → ℝ := fun η ↦ U q₀ + ∫ t in q₀.2..η, p₁ t
  have hG_deriv : ∀ ξ ∈ I₁, HasDerivAt G (g₁ ξ) ξ := fun ξ hξ ↦
    hasDerivAt_intervalIntegral_open_convex hI₁_open hI₁_conv ⟨q₀, hq₀, rfl⟩ hξ hg₁_c1.continuousOn
  have hP_deriv : ∀ η ∈ I₂, HasDerivAt P (p₁ η) η := fun η hη ↦
    (hasDerivAt_intervalIntegral_open_convex hI₂_open hI₂_conv ⟨q₀, hq₀, rfl⟩ hη
      hp₁_c1.continuousOn).const_add (U q₀)
  have hG_c2 : ContDiffOn ℝ 2 G I₁ := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hI₁_open]
    exact ⟨fun ξ hξ ↦ (hG_deriv ξ hξ).differentiableAt.differentiableWithinAt, by simp,
      hg₁_c1.congr fun ξ hξ ↦ (hG_deriv ξ hξ).deriv⟩
  have hP_c2 : ContDiffOn ℝ 2 P I₂ := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hI₂_open]
    exact ⟨fun η hη ↦ (hP_deriv η hη).differentiableAt.differentiableWithinAt, by simp,
      hp₁_c1.congr fun η hη ↦ (hP_deriv η hη).deriv⟩
  refine ⟨G, P, hG_c2, hP_c2, fun q hq ↦ ?_⟩
  let D : ℝ × ℝ → ℝ := fun r ↦ U r - (G r.1 + P r.2)
  have hD_fderiv : ∀ r ∈ S, HasFDerivAt D (0 : ℝ × ℝ →L[ℝ] ℝ) r := by
    intro r hr
    have hUr := (hU.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).hasFDerivAt_of_partial_real hS hr
    have hGr : HasFDerivAt (fun x : ℝ × ℝ ↦ G x.1) (g₁ r.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) r :=
      ((hG_deriv r.1 ⟨r, hr, rfl⟩).hasFDerivAt.comp r (hasFDerivAt_fst (𝕜 := ℝ))).congr_fderiv
        (by ext <;> simp)
    have hPr : HasFDerivAt (fun x : ℝ × ℝ ↦ P x.2) (p₁ r.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) r :=
      ((hP_deriv r.2 ⟨r, hr, rfl⟩).hasFDerivAt.comp r (hasFDerivAt_snd (𝕜 := ℝ))).congr_fderiv
        (by ext <;> simp)
    refine (hUr.sub (hGr.add hPr)).congr_fderiv ?_
    rw [hg₁_eq (show (r.1, r.2) ∈ S from hr), hp₁_eq (show (r.1, r.2) ∈ S from hr), sub_self]
  have hD_const : D q = D q₀ :=
    hS.is_const_of_fderiv_eq_zero hconn
      (fun r hr ↦ (hD_fderiv r hr).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ (hD_fderiv r hr).fderiv) hq hq₀
  have hDq₀ : D q₀ = 0 := by simp [D, G, P]
  linarith [show U q - (G q.1 + P q.2) = D q from rfl]

private lemma inv_charCoords {a : ℝ} (ha : a ≠ 0) (q : ℝ × ℝ) :
    (((q.2 + a * q.1) - (q.2 - a * q.1)) / (2 * a),
      ((q.2 - a * q.1) + (q.2 + a * q.1)) / 2) = q := by
  ext <;> dsimp <;> field_simp [ha] <;> ring

/-- **d'Alembert decomposition theorem**: if `Ω ⊆ ℝ × ℝ` is open, `0 < a`, `u ∈ C²(Ω)` solves
`waveOp a u = 0` on `Ω`, and the characteristic coordinate domain
`S = {q | ((q.2 - q.1)/(2 a), (q.1 + q.2)/2) ∈ Ω}` is preconnected, horizontally convex, and
vertically convex, then `u(t, x) = g(x - a t) + p(x + a t)` on `Ω` for `C²` profiles `g, p`. -/
theorem exists_dAlembert_decomp_of_waveOp_eq_zero {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {a : ℝ} (ha : 0 < a) {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hwave : ∀ p ∈ Ω, waveOp a u p = 0)
    (hconn : IsPreconnected {q : ℝ × ℝ | ((q.2 - q.1) / (2 * a), (q.1 + q.2) / 2) ∈ Ω})
    (hhoriz : ∀ η, Convex ℝ {ξ | ((η - ξ) / (2 * a), (ξ + η) / 2) ∈ Ω})
    (hvert : ∀ ξ, Convex ℝ {η | ((η - ξ) / (2 * a), (ξ + η) / 2) ∈ Ω}) :
    let S := {q : ℝ × ℝ | ((q.2 - q.1) / (2 * a), (q.1 + q.2) / 2) ∈ Ω}
    ∃ g p : ℝ → ℝ, ContDiffOn ℝ 2 g (Prod.fst '' S) ∧ ContDiffOn ℝ 2 p (Prod.snd '' S) ∧
      ∀ q ∈ Ω, u q = g (q.2 - a * q.1) + p (q.2 + a * q.1) := by
  set S : Set (ℝ × ℝ) := {q : ℝ × ℝ | ((q.2 - q.1) / (2 * a), (q.1 + q.2) / 2) ∈ Ω}
  set Φ : ℝ × ℝ → ℝ × ℝ := fun q ↦ ((q.2 - q.1) / (2 * a), (q.1 + q.2) / 2)
  have hΦ_smooth : ContDiff ℝ 2 Φ := by fun_prop
  have hS_open : IsOpen S := hΩ.preimage hΦ_smooth.continuous
  have hU_c2 : ContDiffOn ℝ 2 (charPullback a u) S := hu.comp hΦ_smooth.contDiffOn fun _ hq ↦ hq
  have hmix : ∀ q ∈ S, partialFst (partialSnd (charPullback a u)) q = 0 := fun q hq ↦ by
    rw [partialFst_partialSnd_charPullback_eq ha.ne' (hu.contDiffAt (hΩ.mem_nhds hq)),
      hwave (Φ q) hq]; simp
  obtain ⟨g, p, hg, hp, hdecomp⟩ :=
    exists_add_decomp_of_partialFst_partialSnd_eq_zero hS_open hconn hhoriz hvert hU_c2 hmix
  refine ⟨g, p, hg, hp, fun q hq ↦ ?_⟩
  have hmem : (q.2 - a * q.1, q.2 + a * q.1) ∈ S := by
    change Φ (q.2 - a * q.1, q.2 + a * q.1) ∈ Ω; dsimp only [Φ]; rwa [inv_charCoords ha.ne' q]
  simpa [charPullback_charCoords ha.ne'] using hdecomp (q.2 - a * q.1, q.2 + a * q.1) hmem

/-- Preconnectedness of `Ω` transfers to the characteristic coordinate preimage
`{q | ((q.2 - q.1)/(2 a), (q.1 + q.2)/2) ∈ Ω}` whenever `a ≠ 0`. -/
theorem isPreconnected_charPreimage_of_isPreconnected {Ω : Set (ℝ × ℝ)} (hΩ : IsPreconnected Ω)
    {a : ℝ} (ha : a ≠ 0) :
    IsPreconnected {q : ℝ × ℝ | ((q.2 - q.1) / (2 * a), (q.1 + q.2) / 2) ∈ Ω} := by
  have himg : (fun p : ℝ × ℝ ↦ (p.2 - a * p.1, p.2 + a * p.1)) '' Ω =
      {q : ℝ × ℝ | ((q.2 - q.1) / (2 * a), (q.1 + q.2) / 2) ∈ Ω} := by
    ext q; constructor
    · rintro ⟨p, hp, rfl⟩; change _ ∈ Ω; rwa [inv_charCoords ha p]
    · intro hq; refine ⟨((q.2 - q.1) / (2 * a), (q.1 + q.2) / 2), hq, ?_⟩
      ext <;> dsimp <;> field_simp [ha] <;> ring
  exact himg ▸ hΩ.image _ (by fun_prop)

/-! #### Uniqueness of characteristic splittings up to a constant shift -/

private lemma exists_const_of_add_eq_zero_on_isConnected {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    (hconn : IsConnected S) {G P : ℝ → ℝ} (hsum : ∀ q ∈ S, G q.1 + P q.2 = 0) :
    ∃ C : ℝ, (∀ ξ ∈ Prod.fst '' S, G ξ = C) ∧ (∀ η ∈ Prod.snd '' S, P η = -C) := by
  obtain ⟨q₀, hq₀⟩ := hconn.nonempty
  have hloc : IsLocallyConstant (fun q : S ↦ G q.1.1) := by
    rw [IsLocallyConstant.iff_eventually_eq]; rintro ⟨q, hq⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds hq)
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds q hr)] with ⟨q', hq'⟩ hq'_ball
    have hmid : (q.1, q'.2) ∈ S := by
      apply hball; rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact (le_max_right (dist q'.1 q.1) (dist q'.2 q.2)).trans_lt
        (by simpa [Metric.mem_ball, Prod.dist_eq] using hq'_ball)
    linarith [hsum q hq, hsum (q.1, q'.2) hmid, hsum q' hq']
  have : PreconnectedSpace S := Subtype.preconnectedSpace hconn.isPreconnected
  refine ⟨G q₀.1, ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩; exact hloc.apply_eq_of_preconnectedSpace ⟨q, hq⟩ ⟨q₀, hq₀⟩
  · rintro _ ⟨q, hq, rfl⟩
    linarith [hloc.apply_eq_of_preconnectedSpace ⟨q, hq⟩ ⟨q₀, hq₀⟩, hsum q hq]

/-- If `g(x - a t) + p(x + a t) = 0` on a nonempty connected open planar set `Ω` (`a ≠ 0`),
then `g` and `p` are opposite constants on the characteristic projections of `Ω`. -/
theorem exists_const_of_travelingWave_eq_zero {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hconn : IsConnected Ω) {a : ℝ} (ha : a ≠ 0) {g p : ℝ → ℝ}
    (hzero : ∀ q ∈ Ω, g (q.2 - a * q.1) + p (q.2 + a * q.1) = 0) :
    ∃ C : ℝ, (∀ ξ ∈ (fun q : ℝ × ℝ ↦ q.2 - a * q.1) '' Ω, g ξ = C) ∧
      (∀ η ∈ (fun q : ℝ × ℝ ↦ q.2 + a * q.1) '' Ω, p η = -C) := by
  let S : Set (ℝ × ℝ) := {r : ℝ × ℝ | ((r.2 - r.1) / (2 * a), (r.1 + r.2) / 2) ∈ Ω}
  have hmemS : ∀ {q : ℝ × ℝ}, q ∈ Ω → (q.2 - a * q.1, q.2 + a * q.1) ∈ S := fun {q} hq ↦ by
    change _ ∈ Ω; rwa [inv_charCoords ha q]
  obtain ⟨q₀, hq₀⟩ := hconn.nonempty
  have hS_conn : IsConnected S := ⟨⟨_, hmemS hq₀⟩,
    isPreconnected_charPreimage_of_isPreconnected hconn.isPreconnected ha⟩
  have hsum : ∀ r ∈ S, g r.1 + p r.2 = 0 := fun r hr ↦ by
    have h1 : ((r.1 + r.2) / 2) - a * ((r.2 - r.1) / (2 * a)) = r.1 := by field_simp [ha]; ring
    have h2 : ((r.1 + r.2) / 2) + a * ((r.2 - r.1) / (2 * a)) = r.2 := by field_simp [ha]; ring
    simpa [h1, h2] using hzero _ hr
  obtain ⟨C, hC1, hC2⟩ :=
    exists_const_of_add_eq_zero_on_isConnected (hΩ.preimage (by fun_prop)) hS_conn hsum
  refine ⟨C, ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩; exact hC1 _ ⟨_, hmemS hq, rfl⟩
  · rintro _ ⟨q, hq, rfl⟩; exact hC2 _ ⟨_, hmemS hq, rfl⟩

/-- Uniqueness up to a constant shift for d'Alembert decompositions on a connected open set `Ω`:
if `g₁(x - a t) + p₁(x + a t) = g₂(x - a t) + p₂(x + a t)` on `Ω` (`a ≠ 0`), then `g₁ = g₂ + C`
and `p₁ = p₂ - C` on the characteristic projections of `Ω`. -/
theorem exists_const_shift_of_travelingWave_eq {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hconn : IsConnected Ω) {a : ℝ} (ha : a ≠ 0) {g₁ p₁ g₂ p₂ : ℝ → ℝ}
    (heq : ∀ q ∈ Ω, g₁ (q.2 - a * q.1) + p₁ (q.2 + a * q.1) =
      g₂ (q.2 - a * q.1) + p₂ (q.2 + a * q.1)) :
    ∃ C : ℝ, (∀ ξ ∈ (fun q : ℝ × ℝ ↦ q.2 - a * q.1) '' Ω, g₁ ξ = g₂ ξ + C) ∧
      (∀ η ∈ (fun q : ℝ × ℝ ↦ q.2 + a * q.1) '' Ω, p₁ η = p₂ η - C) := by
  obtain ⟨C, h1, h2⟩ := exists_const_of_travelingWave_eq_zero hΩ hconn ha
    (g := fun ξ ↦ g₁ ξ - g₂ ξ) (p := fun η ↦ p₁ η - p₂ η)
    fun q hq ↦ by linarith [heq q hq]
  exact ⟨C, fun ξ hξ ↦ by linarith [h1 ξ hξ], fun η hη ↦ by linarith [h2 η hη]⟩

end WaveOperator

/-! ### 2. Intrinsic Planar Partial Derivatives and Wave Operator on Subsets -/

section PlanarPartialWithin

/-- Intrinsic first-coordinate partial derivative of `u : ℝ × ℝ → ℝ` within `S ⊆ ℝ × ℝ` at `p`. -/
noncomputable def partialFstWithin (u : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ)) (p : ℝ × ℝ) : ℝ :=
  fderivWithin ℝ u S p (1, 0)

/-- Intrinsic second-coordinate partial derivative of `u : ℝ × ℝ → ℝ` within `S ⊆ ℝ × ℝ` at `p`. -/
noncomputable def partialSndWithin (u : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ)) (p : ℝ × ℝ) : ℝ :=
  fderivWithin ℝ u S p (0, 1)

/-- Intrinsic planar wave operator `(∂_t² - a² ∂_x²) u` within `S ⊆ ℝ × ℝ` at `p`. -/
noncomputable def waveOpWithin (a : ℝ) (u : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ)) (p : ℝ × ℝ) : ℝ :=
  partialFstWithin (partialFstWithin u S) S p -
    a ^ 2 * partialSndWithin (partialSndWithin u S) S p

/-- Definitional unfolding of `Papers.arxiv_2507_08859.partialFstWithin`. -/
theorem partialFstWithin_def (u : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ)) (p : ℝ × ℝ) :
    partialFstWithin u S p = fderivWithin ℝ u S p (1, 0) := rfl

/-- Definitional unfolding of `Papers.arxiv_2507_08859.partialSndWithin`. -/
theorem partialSndWithin_def (u : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ)) (p : ℝ × ℝ) :
    partialSndWithin u S p = fderivWithin ℝ u S p (0, 1) := rfl

/-- Definitional unfolding of `Papers.arxiv_2507_08859.waveOpWithin`. -/
theorem waveOpWithin_def (a : ℝ) (u : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ)) (p : ℝ × ℝ) :
    waveOpWithin a u S p =
      partialFstWithin (partialFstWithin u S) S p -
        a ^ 2 * partialSndWithin (partialSndWithin u S) S p := rfl

/-! #### Set congruence and agreement with unrestricted derivatives -/

/-- Set congruence of `partialFstWithin` on `S` at `p ∈ S`. -/
theorem partialFstWithin_congr {u v : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (h : EqOn u v S) (hp : p ∈ S) : partialFstWithin u S p = partialFstWithin v S p := by
  rw [partialFstWithin_def, partialFstWithin_def, fderivWithin_congr h (h hp)]

/-- Set congruence of `partialSndWithin` on `S` at `p ∈ S`. -/
theorem partialSndWithin_congr {u v : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (h : EqOn u v S) (hp : p ∈ S) : partialSndWithin u S p = partialSndWithin v S p := by
  rw [partialSndWithin_def, partialSndWithin_def, fderivWithin_congr h (h hp)]

/-- Set congruence of `waveOpWithin` on `S` at `p ∈ S`. -/
theorem waveOpWithin_congr {a : ℝ} {u v : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (h : EqOn u v S) (hp : p ∈ S) : waveOpWithin a u S p = waveOpWithin a v S p := by
  rw [waveOpWithin_def, waveOpWithin_def,
    partialFstWithin_congr (fun _ hq ↦ partialFstWithin_congr h hq) hp,
    partialSndWithin_congr (fun _ hq ↦ partialSndWithin_congr h hq) hp]

private lemma fderivWithin_congr_of_mem_nhds {u v : ℝ × ℝ → ℝ} {S Ω : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hΩ : Ω ∈ 𝓝 p) (h : EqOn u v (S ∩ Ω)) (hp : p ∈ S ∩ Ω) :
    fderivWithin ℝ u S p = fderivWithin ℝ v S p := by
  have hev : u =ᶠ[𝓝[S] p] v := by
    filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hΩ)] with q hq; exact h hq
  exact hev.fderivWithin_eq (h hp)

/-- Agreement of `partialFstWithin u S p` with `partialFst u p` when `S ∈ 𝓝 p`. -/
theorem partialFstWithin_eq_partialFst_of_mem_nhds {u : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hS : S ∈ 𝓝 p) (hu : DifferentiableAt ℝ u p) : partialFstWithin u S p = partialFst u p := by
  rw [partialFstWithin_def, fderivWithin_of_mem_nhds hS, hu.hasFDerivAt.partialFst_eq]

/-- Agreement of `partialSndWithin u S p` with `partialSnd u p` when `S ∈ 𝓝 p`. -/
theorem partialSndWithin_eq_partialSnd_of_mem_nhds {u : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hS : S ∈ 𝓝 p) (hu : DifferentiableAt ℝ u p) : partialSndWithin u S p = partialSnd u p := by
  rw [partialSndWithin_def, fderivWithin_of_mem_nhds hS, hu.hasFDerivAt.partialSnd_eq]

/-- Agreement of `partialFstWithin u S p` with `partialFst u p` for `C¹` `u` at `p`. -/
theorem partialFstWithin_eq_partialFst_of_contDiffAt {u : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hS : UniqueDiffWithinAt ℝ S p) (hu : ContDiffAt ℝ 1 u p) :
    partialFstWithin u S p = partialFst u p := by
  have hd := hu.differentiableAt one_ne_zero
  rw [partialFstWithin_def, fderivWithin_eq_fderiv hS hd, hd.hasFDerivAt.partialFst_eq]

/-- Agreement of `partialSndWithin u S p` with `partialSnd u p` for `C¹` `u` at `p`. -/
theorem partialSndWithin_eq_partialSnd_of_contDiffAt {u : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hS : UniqueDiffWithinAt ℝ S p) (hu : ContDiffAt ℝ 1 u p) :
    partialSndWithin u S p = partialSnd u p := by
  have hd := hu.differentiableAt one_ne_zero
  rw [partialSndWithin_def, fderivWithin_eq_fderiv hS hd, hd.hasFDerivAt.partialSnd_eq]

/-- Second intrinsic first-partial agrees with `partialFst (partialFst u) p` for `C²` `u` at `p`. -/
theorem partialFstWithin_twice_eq_of_contDiffAt {u : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hS : UniqueDiffOn ℝ S) (hp : p ∈ S) (hu : ContDiffAt ℝ 2 u p) :
    partialFstWithin (partialFstWithin u S) S p = partialFst (partialFst u) p := by
  obtain ⟨Ω, hΩ, hpΩ, huΩ⟩ := exists_isOpen_contDiffOn_of_contDiffAt hu
  have heq : EqOn (partialFstWithin u S) (partialFst u) (S ∩ Ω) := fun q hq ↦
    partialFstWithin_eq_partialFst_of_contDiffAt (hS q hq.1)
      ((huΩ.of_le (by norm_num)).contDiffAt (hΩ.mem_nhds hq.2))
  rw [partialFstWithin_def, fderivWithin_congr_of_mem_nhds (hΩ.mem_nhds hpΩ) heq ⟨hp, hpΩ⟩,
    ← partialFstWithin_def]
  exact partialFstWithin_eq_partialFst_of_contDiffAt (hS p hp)
    ((huΩ.partialFst hΩ).contDiffAt (hΩ.mem_nhds hpΩ))

/-- Second intrinsic second-partial equals `partialSnd (partialSnd u) p` for `u` `C²` at `p`. -/
theorem partialSndWithin_twice_eq_of_contDiffAt {u : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hS : UniqueDiffOn ℝ S) (hp : p ∈ S) (hu : ContDiffAt ℝ 2 u p) :
    partialSndWithin (partialSndWithin u S) S p = partialSnd (partialSnd u) p := by
  obtain ⟨Ω, hΩ, hpΩ, huΩ⟩ := exists_isOpen_contDiffOn_of_contDiffAt hu
  have heq : EqOn (partialSndWithin u S) (partialSnd u) (S ∩ Ω) := fun q hq ↦
    partialSndWithin_eq_partialSnd_of_contDiffAt (hS q hq.1)
      ((huΩ.of_le (by norm_num)).contDiffAt (hΩ.mem_nhds hq.2))
  rw [partialSndWithin_def, fderivWithin_congr_of_mem_nhds (hΩ.mem_nhds hpΩ) heq ⟨hp, hpΩ⟩,
    ← partialSndWithin_def]
  exact partialSndWithin_eq_partialSnd_of_contDiffAt (hS p hp)
    ((huΩ.partialSnd hΩ).contDiffAt (hΩ.mem_nhds hpΩ))

/-- Agreement of `waveOpWithin` with `waveOp` at `p ∈ S` when `UniqueDiffOn ℝ S` and
`ContDiffAt ℝ 2 u p`. -/
theorem waveOpWithin_eq_waveOp_of_contDiffAt {a : ℝ} {u : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hS : UniqueDiffOn ℝ S) (hp : p ∈ S) (hu : ContDiffAt ℝ 2 u p) :
    waveOpWithin a u S p = waveOp a u p := by
  rw [waveOpWithin_def, waveOp_def, partialFstWithin_twice_eq_of_contDiffAt hS hp hu,
    partialSndWithin_twice_eq_of_contDiffAt hS hp hu]

private lemma partialWithin_step_isOpen_subset {Ω S : Set (ℝ × ℝ)} (hΩS : Ω ⊆ S) (hΩ : IsOpen Ω)
    {gW g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g Ω) (heq : EqOn gW g Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialFstWithin gW S p = partialFst g p ∧ partialSndWithin gW S p = partialSnd g p := by
  have hS : S ∈ 𝓝 p := mem_of_superset (hΩ.mem_nhds hp) hΩS
  have hd : DifferentiableAt ℝ g p := (hg.contDiffAt (hΩ.mem_nhds hp)).differentiableAt one_ne_zero
  have hc := fderivWithin_congr_of_mem_nhds (hΩ.mem_nhds hp) (fun _ hq ↦ heq hq.2) ⟨hΩS hp, hp⟩
  exact ⟨by rw [partialFstWithin_def, hc, ← partialFstWithin_def,
      partialFstWithin_eq_partialFst_of_mem_nhds hS hd],
    by rw [partialSndWithin_def, hc, ← partialSndWithin_def,
      partialSndWithin_eq_partialSnd_of_mem_nhds hS hd]⟩

/-- Agreement of `waveOpWithin` with `waveOp` on any open subset `Ω ⊆ S` where `u` is `C²`. -/
theorem waveOpWithin_eq_waveOp_of_isOpen_subset {Ω S : Set (ℝ × ℝ)} (hΩS : Ω ⊆ S) (hΩ : IsOpen Ω)
    {a : ℝ} {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 2 u Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    waveOpWithin a u S p = waveOp a u p := by
  have hu1 : ContDiffOn ℝ 1 u Ω := hu.of_le (by norm_num)
  have h1 := (partialWithin_step_isOpen_subset hΩS hΩ (hu.partialFst hΩ) (fun q hq ↦
    partialFstWithin_eq_partialFst_of_mem_nhds (mem_of_superset (hΩ.mem_nhds hq) hΩS)
      ((hu1.contDiffAt (hΩ.mem_nhds hq)).differentiableAt one_ne_zero)) hp).1
  have h2 := (partialWithin_step_isOpen_subset hΩS hΩ (hu.partialSnd hΩ) (fun q hq ↦
    partialSndWithin_eq_partialSnd_of_mem_nhds (mem_of_superset (hΩ.mem_nhds hq) hΩS)
      ((hu1.contDiffAt (hΩ.mem_nhds hq)).differentiableAt one_ne_zero)) hp).2
  rw [waveOpWithin_def, waveOp_def, h1, h2]

/-! #### Regularity, Schwarz symmetry on closures, and wave-equation closure extension -/

/-- Continuity of `partialFstWithin u S` on `S` when `UniqueDiffOn ℝ S` and `ContDiffOn ℝ 1 u S`. -/
theorem continuousOn_partialFstWithin {u : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hS : UniqueDiffOn ℝ S) (hu : ContDiffOn ℝ 1 u S) : ContinuousOn (partialFstWithin u S) S :=
  ((hu.fderivWithin hS (m := 0) (by norm_num)).clm_apply contDiffOn_const).continuousOn

/-- Continuity of `partialSndWithin u S` on `S` when `UniqueDiffOn ℝ S` and `ContDiffOn ℝ 1 u S`. -/
theorem continuousOn_partialSndWithin {u : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hS : UniqueDiffOn ℝ S) (hu : ContDiffOn ℝ 1 u S) : ContinuousOn (partialSndWithin u S) S :=
  ((hu.fderivWithin hS (m := 0) (by norm_num)).clm_apply contDiffOn_const).continuousOn

/-- `partialFstWithin u S` is `C¹` on `S` when `UniqueDiffOn ℝ S` and `ContDiffOn ℝ 2 u S`. -/
theorem contDiffOn_one_partialFstWithin {u : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hS : UniqueDiffOn ℝ S) (hu : ContDiffOn ℝ 2 u S) : ContDiffOn ℝ 1 (partialFstWithin u S) S :=
  (hu.fderivWithin hS (m := 1) (by norm_num)).clm_apply contDiffOn_const

/-- `partialSndWithin u S` is `C¹` on `S` when `UniqueDiffOn ℝ S` and `ContDiffOn ℝ 2 u S`. -/
theorem contDiffOn_one_partialSndWithin {u : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hS : UniqueDiffOn ℝ S) (hu : ContDiffOn ℝ 2 u S) : ContDiffOn ℝ 1 (partialSndWithin u S) S :=
  (hu.fderivWithin hS (m := 1) (by norm_num)).clm_apply contDiffOn_const

/-- Continuity of `partialFstWithin (partialFstWithin u S) S` on `S` for `u ∈ C²(S)`. -/
theorem continuousOn_partialFstWithin_twice {u : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hS : UniqueDiffOn ℝ S) (hu : ContDiffOn ℝ 2 u S) :
    ContinuousOn (partialFstWithin (partialFstWithin u S) S) S :=
  continuousOn_partialFstWithin hS (contDiffOn_one_partialFstWithin hS hu)

/-- Continuity of `partialSndWithin (partialSndWithin u S) S` on `S` for `u ∈ C²(S)`. -/
theorem continuousOn_partialSndWithin_twice {u : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hS : UniqueDiffOn ℝ S) (hu : ContDiffOn ℝ 2 u S) :
    ContinuousOn (partialSndWithin (partialSndWithin u S) S) S :=
  continuousOn_partialSndWithin hS (contDiffOn_one_partialSndWithin hS hu)

/-- Continuity of `waveOpWithin a u S` on `S` when `UniqueDiffOn ℝ S` and `ContDiffOn ℝ 2 u S`. -/
theorem continuousOn_waveOpWithin {a : ℝ} {u : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hS : UniqueDiffOn ℝ S) (hu : ContDiffOn ℝ 2 u S) : ContinuousOn (waveOpWithin a u S) S :=
  (continuousOn_partialFstWithin_twice hS hu).sub
    (continuousOn_const.mul (continuousOn_partialSndWithin_twice hS hu))

/-- Mixed-partial symmetry on the closure `S = closure Ω` of an open set `Ω` when
`UniqueDiffOn ℝ S` and `ContDiffOn ℝ 2 u S`. -/
theorem partialFstWithin_partialSndWithin_eq {Ω S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S)
    (hΩ : IsOpen Ω) (hcl : S = closure Ω) {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 2 u S)
    {p : ℝ × ℝ} (hp : p ∈ S) :
    partialFstWithin (partialSndWithin u S) S p =
      partialSndWithin (partialFstWithin u S) S p := by
  have hΩS : Ω ⊆ S := hcl ▸ subset_closure
  have huΩ : ContDiffOn ℝ 2 u Ω := hu.mono hΩS
  have hu1 : ContDiffOn ℝ 1 u Ω := huΩ.of_le (by norm_num)
  have heqΩ : EqOn (partialFstWithin (partialSndWithin u S) S)
      (partialSndWithin (partialFstWithin u S) S) Ω := fun q hq ↦ by
    rw [(partialWithin_step_isOpen_subset hΩS hΩ (huΩ.partialSnd hΩ) (fun r hr ↦
        partialSndWithin_eq_partialSnd_of_mem_nhds (mem_of_superset (hΩ.mem_nhds hr) hΩS)
          ((hu1.contDiffAt (hΩ.mem_nhds hr)).differentiableAt one_ne_zero)) hq).1,
      (partialWithin_step_isOpen_subset hΩS hΩ (huΩ.partialFst hΩ) (fun r hr ↦
        partialFstWithin_eq_partialFst_of_mem_nhds (mem_of_superset (hΩ.mem_nhds hr) hΩS)
          ((hu1.contDiffAt (hΩ.mem_nhds hr)).differentiableAt one_ne_zero)) hq).2,
      partialFst_partialSnd_eq_partialSnd_partialFst hΩ huΩ hq]
  exact heqΩ.of_subset_closure
    (continuousOn_partialFstWithin hS (contDiffOn_one_partialSndWithin hS hu))
    (continuousOn_partialSndWithin hS (contDiffOn_one_partialFstWithin hS hu)) hΩS hcl.le hp

/-- Extension of the inhomogeneous wave equation from an open set `Ω` to `S = closure Ω` for
`u ∈ C²(S)` and `f ∈ C⁰(S)`. -/
theorem waveOpWithin_eq_of_closure {Ω S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S)
    (hΩ : IsOpen Ω) (hcl : S = closure Ω) {a : ℝ} {u f : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u S) (hf : ContinuousOn f S) (hwave : ∀ p ∈ Ω, waveOp a u p = f p) :
    ∀ p ∈ S, waveOpWithin a u S p = f p := by
  have hΩS : Ω ⊆ S := hcl ▸ subset_closure
  have heqΩ : EqOn (waveOpWithin a u S) f Ω := fun q hq ↦ by
    rw [waveOpWithin_eq_waveOp_of_isOpen_subset hΩS hΩ (hu.mono hΩS) hq, hwave q hq]
  exact heqΩ.of_subset_closure (continuousOn_waveOpWithin hS hu) hf hΩS hcl.le

/-! #### Linearity on `S` -/

@[simp]
theorem partialFstWithin_const (c : ℝ) (S : Set (ℝ × ℝ)) (p : ℝ × ℝ) :
    partialFstWithin (fun _ ↦ c) S p = 0 := by simp [partialFstWithin_def]

@[simp]
theorem partialSndWithin_const (c : ℝ) (S : Set (ℝ × ℝ)) (p : ℝ × ℝ) :
    partialSndWithin (fun _ ↦ c) S p = 0 := by simp [partialSndWithin_def]

@[simp]
theorem waveOpWithin_const (a c : ℝ) (S : Set (ℝ × ℝ)) (p : ℝ × ℝ) :
    waveOpWithin a (fun _ ↦ c) S p = 0 := by
  have h1 : partialFstWithin (fun _ : ℝ × ℝ ↦ c) S = fun _ ↦ 0 :=
    funext fun q ↦ partialFstWithin_const c S q
  have h2 : partialSndWithin (fun _ : ℝ × ℝ ↦ c) S = fun _ ↦ 0 :=
    funext fun q ↦ partialSndWithin_const c S q
  rw [waveOpWithin_def, h1, h2]; simp

@[simp]
theorem partialFstWithin_zero (S : Set (ℝ × ℝ)) (p : ℝ × ℝ) : partialFstWithin 0 S p = 0 :=
  partialFstWithin_const 0 S p

@[simp]
theorem partialSndWithin_zero (S : Set (ℝ × ℝ)) (p : ℝ × ℝ) : partialSndWithin 0 S p = 0 :=
  partialSndWithin_const 0 S p

@[simp]
theorem waveOpWithin_zero (a : ℝ) (S : Set (ℝ × ℝ)) (p : ℝ × ℝ) : waveOpWithin a 0 S p = 0 :=
  waveOpWithin_const a 0 S p

/-- Scalar multiplication commutes with `partialFstWithin` at `p ∈ S` under `UniqueDiffOn ℝ S`. -/
theorem partialFstWithin_const_mul (c : ℝ) {u : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hS : UniqueDiffOn ℝ S) {p : ℝ × ℝ} (hp : p ∈ S) :
    partialFstWithin (fun q ↦ c * u q) S p = c * partialFstWithin u S p := by
  have hsmul : (fun q ↦ c * u q) = c • u := funext fun _ ↦ (smul_eq_mul _ _).symm
  rw [partialFstWithin_def, partialFstWithin_def, hsmul,
    fderivWithin_const_smul_field c (hS p hp)]; simp

/-- Scalar multiplication commutes with `partialSndWithin` at `p ∈ S` under `UniqueDiffOn ℝ S`. -/
theorem partialSndWithin_const_mul (c : ℝ) {u : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hS : UniqueDiffOn ℝ S) {p : ℝ × ℝ} (hp : p ∈ S) :
    partialSndWithin (fun q ↦ c * u q) S p = c * partialSndWithin u S p := by
  have hsmul : (fun q ↦ c * u q) = c • u := funext fun _ ↦ (smul_eq_mul _ _).symm
  rw [partialSndWithin_def, partialSndWithin_def, hsmul,
    fderivWithin_const_smul_field c (hS p hp)]; simp

/-- Scalar multiplication commutes with `waveOpWithin` at `p ∈ S` under `UniqueDiffOn ℝ S`. -/
theorem waveOpWithin_const_mul (a c : ℝ) {u : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hS : UniqueDiffOn ℝ S) {p : ℝ × ℝ} (hp : p ∈ S) :
    waveOpWithin a (fun q ↦ c * u q) S p = c * waveOpWithin a u S p := by
  rw [waveOpWithin_def, waveOpWithin_def,
    partialFstWithin_congr (fun _ hq ↦ partialFstWithin_const_mul c hS hq) hp,
    partialSndWithin_congr (fun _ hq ↦ partialSndWithin_const_mul c hS hq) hp,
    partialFstWithin_const_mul c hS hp, partialSndWithin_const_mul c hS hp]; ring

/-- Negation commutes with `partialFstWithin` at `p ∈ S` under `UniqueDiffOn ℝ S`. -/
theorem partialFstWithin_neg {u : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hS : UniqueDiffOn ℝ S) {p : ℝ × ℝ} (hp : p ∈ S) :
    partialFstWithin (fun q ↦ -u q) S p = -partialFstWithin u S p := by
  simpa using partialFstWithin_const_mul (-1) hS hp

/-- Negation commutes with `partialSndWithin` at `p ∈ S` under `UniqueDiffOn ℝ S`. -/
theorem partialSndWithin_neg {u : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hS : UniqueDiffOn ℝ S) {p : ℝ × ℝ} (hp : p ∈ S) :
    partialSndWithin (fun q ↦ -u q) S p = -partialSndWithin u S p := by
  simpa using partialSndWithin_const_mul (-1) hS hp

/-- Negation commutes with `waveOpWithin` at `p ∈ S` under `UniqueDiffOn ℝ S`. -/
theorem waveOpWithin_neg (a : ℝ) {u : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hS : UniqueDiffOn ℝ S) {p : ℝ × ℝ} (hp : p ∈ S) :
    waveOpWithin a (fun q ↦ -u q) S p = -waveOpWithin a u S p := by
  simpa using waveOpWithin_const_mul a (-1) hS hp

/-- Additivity of `partialFstWithin` on `S` for `C¹` functions. -/
theorem partialFstWithin_add {u v : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S)
    (hu : ContDiffOn ℝ 1 u S) (hv : ContDiffOn ℝ 1 v S) {p : ℝ × ℝ} (hp : p ∈ S) :
    partialFstWithin (fun q ↦ u q + v q) S p =
      partialFstWithin u S p + partialFstWithin v S p := by
  rw [partialFstWithin_def, partialFstWithin_def, partialFstWithin_def,
    fderivWithin_fun_add (hS p hp) (hu.differentiableOn one_ne_zero p hp)
      (hv.differentiableOn one_ne_zero p hp)]; simp

/-- Additivity of `partialSndWithin` on `S` for `C¹` functions. -/
theorem partialSndWithin_add {u v : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S)
    (hu : ContDiffOn ℝ 1 u S) (hv : ContDiffOn ℝ 1 v S) {p : ℝ × ℝ} (hp : p ∈ S) :
    partialSndWithin (fun q ↦ u q + v q) S p =
      partialSndWithin u S p + partialSndWithin v S p := by
  rw [partialSndWithin_def, partialSndWithin_def, partialSndWithin_def,
    fderivWithin_fun_add (hS p hp) (hu.differentiableOn one_ne_zero p hp)
      (hv.differentiableOn one_ne_zero p hp)]; simp

/-- Additivity of `waveOpWithin` on `S` for `C²` functions. -/
theorem waveOpWithin_add {a : ℝ} {u v : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S)
    (hu : ContDiffOn ℝ 2 u S) (hv : ContDiffOn ℝ 2 v S) {p : ℝ × ℝ} (hp : p ∈ S) :
    waveOpWithin a (fun q ↦ u q + v q) S p =
      waveOpWithin a u S p + waveOpWithin a v S p := by
  have hu1 : ContDiffOn ℝ 1 u S := hu.of_le (by norm_num)
  have hv1 : ContDiffOn ℝ 1 v S := hv.of_le (by norm_num)
  rw [waveOpWithin_def, waveOpWithin_def, waveOpWithin_def,
    partialFstWithin_congr (fun _ hq ↦ partialFstWithin_add hS hu1 hv1 hq) hp,
    partialSndWithin_congr (fun _ hq ↦ partialSndWithin_add hS hu1 hv1 hq) hp,
    partialFstWithin_add hS (contDiffOn_one_partialFstWithin hS hu)
      (contDiffOn_one_partialFstWithin hS hv) hp,
    partialSndWithin_add hS (contDiffOn_one_partialSndWithin hS hu)
      (contDiffOn_one_partialSndWithin hS hv) hp]; ring

/-- Subtractivity of `partialFstWithin` on `S` for `C¹` functions. -/
theorem partialFstWithin_sub {u v : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S)
    (hu : ContDiffOn ℝ 1 u S) (hv : ContDiffOn ℝ 1 v S) {p : ℝ × ℝ} (hp : p ∈ S) :
    partialFstWithin (fun q ↦ u q - v q) S p =
      partialFstWithin u S p - partialFstWithin v S p := by
  have heq : (fun q ↦ u q - v q) = fun q ↦ u q + -v q := funext fun _ ↦ sub_eq_add_neg _ _
  rw [heq, partialFstWithin_add hS hu hv.neg hp, partialFstWithin_neg hS hp, sub_eq_add_neg]

/-- Subtractivity of `partialSndWithin` on `S` for `C¹` functions. -/
theorem partialSndWithin_sub {u v : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S)
    (hu : ContDiffOn ℝ 1 u S) (hv : ContDiffOn ℝ 1 v S) {p : ℝ × ℝ} (hp : p ∈ S) :
    partialSndWithin (fun q ↦ u q - v q) S p =
      partialSndWithin u S p - partialSndWithin v S p := by
  have heq : (fun q ↦ u q - v q) = fun q ↦ u q + -v q := funext fun _ ↦ sub_eq_add_neg _ _
  rw [heq, partialSndWithin_add hS hu hv.neg hp, partialSndWithin_neg hS hp, sub_eq_add_neg]

/-- Subtractivity of `waveOpWithin` on `S` for `C²` functions. -/
theorem waveOpWithin_sub {a : ℝ} {u v : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S)
    (hu : ContDiffOn ℝ 2 u S) (hv : ContDiffOn ℝ 2 v S) {p : ℝ × ℝ} (hp : p ∈ S) :
    waveOpWithin a (fun q ↦ u q - v q) S p =
      waveOpWithin a u S p - waveOpWithin a v S p := by
  have heq : (fun q ↦ u q - v q) = fun q ↦ u q + -v q := funext fun _ ↦ sub_eq_add_neg _ _
  rw [heq, waveOpWithin_add hS hu hv.neg hp, waveOpWithin_neg a hS hp, sub_eq_add_neg]

/-! #### Curve chain rule and coordinate-slice derivatives on `S` -/

private lemma clm_prod_real_apply (L : ℝ × ℝ →L[ℝ] ℝ) (v : ℝ × ℝ) :
    L v = v.1 * L (1, 0) + v.2 * L (0, 1) := by
  calc L v = L (v.1 • (1, 0) + v.2 • (0, 1)) := by congr 1; ext <;> simp
    _ = v.1 * L (1, 0) + v.2 * L (0, 1) := by rw [map_add, map_smul, map_smul]; simp

/-- Intrinsic chain rule along a curve `s ↦ (α s, β s)` mapping `I` into `S` for `u ∈ C¹(S)`. -/
theorem hasDerivWithinAt_comp_curve_within {u : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hu : ContDiffOn ℝ 1 u S) {α β : ℝ → ℝ} {I : Set ℝ} {α' β' t : ℝ}
    (hmaps : MapsTo (fun s ↦ (α s, β s)) I S) (ht : t ∈ I)
    (hα : HasDerivWithinAt α α' I t) (hβ : HasDerivWithinAt β β' I t) :
    HasDerivWithinAt (fun s ↦ u (α s, β s))
      (α' * partialFstWithin u S (α t, β t) + β' * partialSndWithin u S (α t, β t)) I t :=
  (((hu.differentiableOn one_ne_zero (α t, β t) (hmaps ht)).hasFDerivWithinAt
    ).comp_hasDerivWithinAt t (hα.prodMk hβ) hmaps).congr_deriv
      (clm_prod_real_apply (fderivWithin ℝ u S (α t, β t)) (α', β'))

/-- First `derivWithin` of the time slice `s ↦ u (s, x)` on `J ⊆ ℝ` mapping into `S`. -/
theorem derivWithin_fst_slice {u : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} {J : Set ℝ}
    (hJ : UniqueDiffOn ℝ J) (hu : ContDiffOn ℝ 1 u S) {t x : ℝ}
    (hmaps : MapsTo (fun s ↦ (s, x)) J S) (ht : t ∈ J) :
    derivWithin (fun s ↦ u (s, x)) J t = partialFstWithin u S (t, x) :=
  ((hasDerivWithinAt_comp_curve_within hu hmaps ht (hasDerivWithinAt_id t J)
    (hasDerivWithinAt_const t J x)).congr_deriv (by ring)).derivWithin (hJ t ht)

/-- Second `derivWithin` of the time slice `s ↦ u (s, x)` on `J ⊆ ℝ` mapping into `S`. -/
theorem derivWithin_twice_fst_slice {u : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} {J : Set ℝ}
    (hJ : UniqueDiffOn ℝ J) (hS : UniqueDiffOn ℝ S) (hu : ContDiffOn ℝ 2 u S) {t x : ℝ}
    (hmaps : MapsTo (fun s ↦ (s, x)) J S) (ht : t ∈ J) :
    derivWithin (derivWithin (fun s ↦ u (s, x)) J) J t =
      partialFstWithin (partialFstWithin u S) S (t, x) := by
  have heq : EqOn (derivWithin (fun s ↦ u (s, x)) J) (fun s ↦ partialFstWithin u S (s, x)) J :=
    fun _ hs ↦ derivWithin_fst_slice hJ (hu.of_le (by norm_num)) hmaps hs
  rw [derivWithin_congr heq (heq ht)]
  exact derivWithin_fst_slice hJ (contDiffOn_one_partialFstWithin hS hu) hmaps ht

/-- First `derivWithin` of the spatial slice `y ↦ u (t, y)` on `K ⊆ ℝ` mapping into `S`. -/
theorem derivWithin_snd_slice {u : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} {K : Set ℝ}
    (hK : UniqueDiffOn ℝ K) (hu : ContDiffOn ℝ 1 u S) {t x : ℝ}
    (hmaps : MapsTo (fun y ↦ (t, y)) K S) (hx : x ∈ K) :
    derivWithin (fun y ↦ u (t, y)) K x = partialSndWithin u S (t, x) :=
  ((hasDerivWithinAt_comp_curve_within hu hmaps hx (hasDerivWithinAt_const x K t)
    (hasDerivWithinAt_id x K)).congr_deriv (by ring)).derivWithin (hK x hx)

/-- Second `derivWithin` of the spatial slice `y ↦ u (t, y)` on `K ⊆ ℝ` mapping into `S`. -/
theorem derivWithin_twice_snd_slice {u : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} {K : Set ℝ}
    (hK : UniqueDiffOn ℝ K) (hS : UniqueDiffOn ℝ S) (hu : ContDiffOn ℝ 2 u S) {t x : ℝ}
    (hmaps : MapsTo (fun y ↦ (t, y)) K S) (hx : x ∈ K) :
    derivWithin (derivWithin (fun y ↦ u (t, y)) K) K x =
      partialSndWithin (partialSndWithin u S) S (t, x) := by
  have heq : EqOn (derivWithin (fun y ↦ u (t, y)) K) (fun y ↦ partialSndWithin u S (t, y)) K :=
    fun _ hy ↦ derivWithin_snd_slice hK (hu.of_le (by norm_num)) hmaps hy
  rw [derivWithin_congr heq (heq hx)]
  exact derivWithin_snd_slice hK (contDiffOn_one_partialSndWithin hS hu) hmaps hx

/-! #### Traveling-wave `Within` calculus on `S` -/

/-- A d'Alembert superposition `g(x - a t) + p(x + a t)` of `C²` profiles on `I` and `J` is `C²`
on any planar subset `S` whose characteristic coordinates lie in `I` and `J`. -/
theorem contDiffOn_two_travelingWave (a : ℝ) {g p : ℝ → ℝ} {I J : Set ℝ} {S : Set (ℝ × ℝ)}
    (hg : ContDiffOn ℝ 2 g I) (hp : ContDiffOn ℝ 2 p J)
    (hmem : ∀ q ∈ S, q.2 - a * q.1 ∈ I ∧ q.2 + a * q.1 ∈ J) :
    ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ g (q.2 - a * q.1) + p (q.2 + a * q.1)) S := by
  have hφ₁ : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ q.2 - a * q.1) := by fun_prop
  have hφ₂ : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ q.2 + a * q.1) := by fun_prop
  exact (hg.comp hφ₁.contDiffOn fun q hq ↦ (hmem q hq).1).add
    (hp.comp hφ₂.contDiffOn fun q hq ↦ (hmem q hq).2)

private lemma fderivWithin_travelingWave_apply (a : ℝ) (v : ℝ × ℝ) {g p : ℝ → ℝ} {I J : Set ℝ}
    {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S) (hg : ContDiffOn ℝ 1 g I)
    (hp : ContDiffOn ℝ 1 p J) (hmem : ∀ q ∈ S, q.2 - a * q.1 ∈ I ∧ q.2 + a * q.1 ∈ J)
    {q : ℝ × ℝ} (hq : q ∈ S) :
    fderivWithin ℝ (fun r : ℝ × ℝ ↦ g (r.2 - a * r.1) + p (r.2 + a * r.1)) S q v =
      (v.2 - a * v.1) * derivWithin g I (q.2 - a * q.1) +
        (v.2 + a * v.1) * derivWithin p J (q.2 + a * q.1) := by
  let L₁ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ - a • ContinuousLinearMap.fst ℝ ℝ ℝ
  let L₂ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ + a • ContinuousLinearMap.fst ℝ ℝ ℝ
  have hL₁ : HasFDerivWithinAt (fun r : ℝ × ℝ ↦ r.2 - a * r.1) L₁ S q :=
    L₁.hasFDerivWithinAt.congr (fun r _ ↦ by simp [L₁, smul_eq_mul]) (by simp [L₁, smul_eq_mul])
  have hL₂ : HasFDerivWithinAt (fun r : ℝ × ℝ ↦ r.2 + a * r.1) L₂ S q :=
    L₂.hasFDerivWithinAt.congr (fun r _ ↦ by simp [L₂, smul_eq_mul]) (by simp [L₂, smul_eq_mul])
  have hgd := (hg.differentiableOn one_ne_zero _ (hmem q hq).1).hasDerivWithinAt
  have hpd := (hp.differentiableOn one_ne_zero _ (hmem q hq).2).hasDerivWithinAt
  have hc₁ : HasFDerivWithinAt (fun r : ℝ × ℝ ↦ g (r.2 - a * r.1))
      (((1 : ℝ →L[ℝ] ℝ).smulRight (derivWithin g I (q.2 - a * q.1))).comp L₁) S q :=
    hgd.hasFDerivWithinAt.comp q hL₁ fun r hr ↦ (hmem r hr).1
  have hc₂ : HasFDerivWithinAt (fun r : ℝ × ℝ ↦ p (r.2 + a * r.1))
      (((1 : ℝ →L[ℝ] ℝ).smulRight (derivWithin p J (q.2 + a * q.1))).comp L₂) S q :=
    hpd.hasFDerivWithinAt.comp q hL₂ fun r hr ↦ (hmem r hr).2
  rw [(hc₁.fun_add hc₂).fderivWithin (hS q hq)]
  have hsimp : (((1 : ℝ →L[ℝ] ℝ).smulRight (derivWithin g I (q.2 - a * q.1))).comp L₁ +
      ((1 : ℝ →L[ℝ] ℝ).smulRight (derivWithin p J (q.2 + a * q.1))).comp L₂) v =
      v.2 * derivWithin g I (q.2 - a * q.1) - a * (v.1 * derivWithin g I (q.2 - a * q.1)) +
        (v.2 * derivWithin p J (q.2 + a * q.1) + a * (v.1 * derivWithin p J (q.2 + a * q.1))) := by
    simp [L₁, L₂, smul_eq_mul]
  rw [hsimp]; ring

/-- Intrinsic first time partial derivative of `g(x - a t) + p(x + a t)` on `S`. -/
theorem partialFstWithin_travelingWave (a : ℝ) {g p : ℝ → ℝ} {I J : Set ℝ} {S : Set (ℝ × ℝ)}
    (hS : UniqueDiffOn ℝ S) (hg : ContDiffOn ℝ 1 g I) (hp : ContDiffOn ℝ 1 p J)
    (hmem : ∀ q ∈ S, q.2 - a * q.1 ∈ I ∧ q.2 + a * q.1 ∈ J) {q : ℝ × ℝ} (hq : q ∈ S) :
    partialFstWithin (fun r : ℝ × ℝ ↦ g (r.2 - a * r.1) + p (r.2 + a * r.1)) S q =
      -a * derivWithin g I (q.2 - a * q.1) + a * derivWithin p J (q.2 + a * q.1) := by
  rw [partialFstWithin_def, fderivWithin_travelingWave_apply a (1, 0) hS hg hp hmem hq]; ring

/-- Intrinsic first spatial partial derivative of `g(x - a t) + p(x + a t)` on `S`. -/
theorem partialSndWithin_travelingWave (a : ℝ) {g p : ℝ → ℝ} {I J : Set ℝ} {S : Set (ℝ × ℝ)}
    (hS : UniqueDiffOn ℝ S) (hg : ContDiffOn ℝ 1 g I) (hp : ContDiffOn ℝ 1 p J)
    (hmem : ∀ q ∈ S, q.2 - a * q.1 ∈ I ∧ q.2 + a * q.1 ∈ J) {q : ℝ × ℝ} (hq : q ∈ S) :
    partialSndWithin (fun r : ℝ × ℝ ↦ g (r.2 - a * r.1) + p (r.2 + a * r.1)) S q =
      derivWithin g I (q.2 - a * q.1) + derivWithin p J (q.2 + a * q.1) := by
  rw [partialSndWithin_def, fderivWithin_travelingWave_apply a (0, 1) hS hg hp hmem hq]; ring

/-- Intrinsic second time partial derivative of `g(x - a t) + p(x + a t)` on `S`. -/
theorem partialFstWithin_twice_travelingWave (a : ℝ) {g p : ℝ → ℝ} {I J : Set ℝ} {S : Set (ℝ × ℝ)}
    (hS : UniqueDiffOn ℝ S) (hI : UniqueDiffOn ℝ I) (hJ : UniqueDiffOn ℝ J)
    (hg : ContDiffOn ℝ 2 g I) (hp : ContDiffOn ℝ 2 p J)
    (hmem : ∀ q ∈ S, q.2 - a * q.1 ∈ I ∧ q.2 + a * q.1 ∈ J) {q : ℝ × ℝ} (hq : q ∈ S) :
    partialFstWithin (partialFstWithin (fun r : ℝ × ℝ ↦ g (r.2 - a * r.1) + p (r.2 + a * r.1)) S)
        S q =
      a ^ 2 * (derivWithin (derivWithin g I) I (q.2 - a * q.1) +
        derivWithin (derivWithin p J) J (q.2 + a * q.1)) := by
  have hg' : ContDiffOn ℝ 1 (derivWithin g I) I := hg.derivWithin hI (m := 1) (by norm_num)
  have hp' : ContDiffOn ℝ 1 (derivWithin p J) J := hp.derivWithin hJ (m := 1) (by norm_num)
  have heq : EqOn (partialFstWithin (fun r : ℝ × ℝ ↦ g (r.2 - a * r.1) + p (r.2 + a * r.1)) S)
      (fun r : ℝ × ℝ ↦ (-a * derivWithin g I (r.2 - a * r.1)) +
        (a * derivWithin p J (r.2 + a * r.1))) S :=
    fun _ hr ↦ partialFstWithin_travelingWave a hS (hg.of_le (by norm_num))
      (hp.of_le (by norm_num)) hmem hr
  rw [partialFstWithin_congr heq hq,
    partialFstWithin_travelingWave a hS (contDiffOn_const.mul hg') (contDiffOn_const.mul hp')
      hmem hq, derivWithin_const_mul_field (-a), derivWithin_const_mul_field a]; ring

/-- Intrinsic second spatial partial derivative of `g(x - a t) + p(x + a t)` on `S`. -/
theorem partialSndWithin_twice_travelingWave (a : ℝ) {g p : ℝ → ℝ} {I J : Set ℝ} {S : Set (ℝ × ℝ)}
    (hS : UniqueDiffOn ℝ S) (hI : UniqueDiffOn ℝ I) (hJ : UniqueDiffOn ℝ J)
    (hg : ContDiffOn ℝ 2 g I) (hp : ContDiffOn ℝ 2 p J)
    (hmem : ∀ q ∈ S, q.2 - a * q.1 ∈ I ∧ q.2 + a * q.1 ∈ J) {q : ℝ × ℝ} (hq : q ∈ S) :
    partialSndWithin (partialSndWithin (fun r : ℝ × ℝ ↦ g (r.2 - a * r.1) + p (r.2 + a * r.1)) S)
        S q =
      derivWithin (derivWithin g I) I (q.2 - a * q.1) +
        derivWithin (derivWithin p J) J (q.2 + a * q.1) := by
  have hg' : ContDiffOn ℝ 1 (derivWithin g I) I := hg.derivWithin hI (m := 1) (by norm_num)
  have hp' : ContDiffOn ℝ 1 (derivWithin p J) J := hp.derivWithin hJ (m := 1) (by norm_num)
  have heq : EqOn (partialSndWithin (fun r : ℝ × ℝ ↦ g (r.2 - a * r.1) + p (r.2 + a * r.1)) S)
      (fun r : ℝ × ℝ ↦ derivWithin g I (r.2 - a * r.1) + derivWithin p J (r.2 + a * r.1)) S :=
    fun _ hr ↦ partialSndWithin_travelingWave a hS (hg.of_le (by norm_num))
      (hp.of_le (by norm_num)) hmem hr
  rw [partialSndWithin_congr heq hq, partialSndWithin_travelingWave a hS hg' hp' hmem hq]

/-- Any `C²` d'Alembert superposition `g(x - a t) + p(x + a t)` solves the intrinsic homogeneous
wave equation `waveOpWithin a W S = 0` on `S`. -/
theorem waveOpWithin_travelingWave_eq_zero (a : ℝ) {g p : ℝ → ℝ} {I J : Set ℝ} {S : Set (ℝ × ℝ)}
    (hS : UniqueDiffOn ℝ S) (hI : UniqueDiffOn ℝ I) (hJ : UniqueDiffOn ℝ J)
    (hg : ContDiffOn ℝ 2 g I) (hp : ContDiffOn ℝ 2 p J)
    (hmem : ∀ q ∈ S, q.2 - a * q.1 ∈ I ∧ q.2 + a * q.1 ∈ J) {q : ℝ × ℝ} (hq : q ∈ S) :
    waveOpWithin a (fun r : ℝ × ℝ ↦ g (r.2 - a * r.1) + p (r.2 + a * r.1)) S q = 0 := by
  rw [waveOpWithin_def, partialFstWithin_twice_travelingWave a hS hI hJ hg hp hmem hq,
    partialSndWithin_twice_travelingWave a hS hI hJ hg hp hmem hq, sub_self]

end PlanarPartialWithin

/-! ### 3. Second-Order Constant-Coefficient Boundary ODE Solver -/

section BoundaryODE

/-- Closed-form solution of the initial value problem `a² P''(z) + b P'(z) = h(z)` on `[z₀, z₁]`
with initial data `P(z₀) = P₀` and `P'(z₀) = P₁`. -/
noncomputable def boundaryOdeSol (a b z₀ P₀ P₁ : ℝ) (h : ℝ → ℝ) (z : ℝ) : ℝ :=
  P₀ + ∫ η in z₀..z, Real.exp (b * (z₀ - η) / a ^ 2) *
    (P₁ + ∫ ξ in z₀..η, (1 / a ^ 2) * Real.exp (b * (ξ - z₀) / a ^ 2) * h ξ)

/-- Closed-form first derivative `P'(z)` of `Papers.arxiv_2507_08859.boundaryOdeSol`. -/
noncomputable def boundaryOdeDeriv (a b z₀ P₁ : ℝ) (h : ℝ → ℝ) (z : ℝ) : ℝ :=
  Real.exp (b * (z₀ - z) / a ^ 2) *
    (P₁ + ∫ ξ in z₀..z, (1 / a ^ 2) * Real.exp (b * (ξ - z₀) / a ^ 2) * h ξ)

/-- Definitional unfolding of `Papers.arxiv_2507_08859.boundaryOdeSol`. -/
theorem boundaryOdeSol_def (a b z₀ P₀ P₁ : ℝ) (h : ℝ → ℝ) (z : ℝ) :
    boundaryOdeSol a b z₀ P₀ P₁ h z =
      P₀ + ∫ η in z₀..z, Real.exp (b * (z₀ - η) / a ^ 2) *
        (P₁ + ∫ ξ in z₀..η, (1 / a ^ 2) * Real.exp (b * (ξ - z₀) / a ^ 2) * h ξ) := rfl

/-- Definitional unfolding of `Papers.arxiv_2507_08859.boundaryOdeDeriv`. -/
theorem boundaryOdeDeriv_def (a b z₀ P₁ : ℝ) (h : ℝ → ℝ) (z : ℝ) :
    boundaryOdeDeriv a b z₀ P₁ h z =
      Real.exp (b * (z₀ - z) / a ^ 2) *
        (P₁ + ∫ ξ in z₀..z, (1 / a ^ 2) * Real.exp (b * (ξ - z₀) / a ^ 2) * h ξ) := rfl

/-- Integral representation of `boundaryOdeSol` in terms of `boundaryOdeDeriv`. -/
theorem boundaryOdeSol_eq_add_integral_boundaryOdeDeriv (a b z₀ P₀ P₁ : ℝ) (h : ℝ → ℝ) (z : ℝ) :
    boundaryOdeSol a b z₀ P₀ P₁ h z = P₀ + ∫ η in z₀..z, boundaryOdeDeriv a b z₀ P₁ h η := rfl

@[simp]
theorem boundaryOdeSol_at_left (a b z₀ P₀ P₁ : ℝ) (h : ℝ → ℝ) :
    boundaryOdeSol a b z₀ P₀ P₁ h z₀ = P₀ := by simp [boundaryOdeSol_def]

@[simp]
theorem boundaryOdeDeriv_at_left (a b z₀ P₁ : ℝ) (h : ℝ → ℝ) :
    boundaryOdeDeriv a b z₀ P₁ h z₀ = P₁ := by simp [boundaryOdeDeriv_def]

/-- Shifting the initial value `P₀` by `c` shifts `boundaryOdeSol` by `c` everywhere. -/
theorem boundaryOdeSol_shift_P₀ (a b z₀ P₀ c P₁ : ℝ) (h : ℝ → ℝ) (z : ℝ) :
    boundaryOdeSol a b z₀ (P₀ + c) P₁ h z = boundaryOdeSol a b z₀ P₀ P₁ h z + c := by
  rw [boundaryOdeSol_def, boundaryOdeSol_def]; ring

/-- Congruence of `boundaryOdeDeriv` on `[z₀, z₁]` when the forcing functions agree on
`[z₀, z₁]`. -/
theorem boundaryOdeDeriv_congr {a b z₀ z₁ P₁ : ℝ} {h₁ h₂ : ℝ → ℝ}
    (hh : EqOn h₁ h₂ (Icc z₀ z₁)) :
    EqOn (boundaryOdeDeriv a b z₀ P₁ h₁) (boundaryOdeDeriv a b z₀ P₁ h₂) (Icc z₀ z₁) := by
  intro z hz
  rw [boundaryOdeDeriv_def, boundaryOdeDeriv_def]; congr 2
  exact intervalIntegral.integral_congr fun _ hξ ↦
    by rw [hh (uIcc_subset_Icc ⟨le_rfl, hz.1.trans hz.2⟩ hz hξ)]

/-- Congruence of `boundaryOdeSol` on `[z₀, z₁]` when the forcing functions agree on `[z₀, z₁]`. -/
theorem boundaryOdeSol_congr {a b z₀ z₁ P₀ P₁ : ℝ} {h₁ h₂ : ℝ → ℝ}
    (hh : EqOn h₁ h₂ (Icc z₀ z₁)) :
    EqOn (boundaryOdeSol a b z₀ P₀ P₁ h₁) (boundaryOdeSol a b z₀ P₀ P₁ h₂) (Icc z₀ z₁) := by
  intro z hz
  rw [boundaryOdeSol_eq_add_integral_boundaryOdeDeriv,
    boundaryOdeSol_eq_add_integral_boundaryOdeDeriv]; congr 1
  exact intervalIntegral.integral_congr fun _ hη ↦
    boundaryOdeDeriv_congr hh (uIcc_subset_Icc ⟨le_rfl, hz.1.trans hz.2⟩ hz hη)

/-- With homogeneous initial data `P₀ = 0`, `P₁ = 0` and forcing `h = 0` on `[z₀, z₁]`,
`boundaryOdeSol` vanishes identically on `[z₀, z₁]`. -/
theorem boundaryOdeSol_zero_data {a b z₀ z₁ : ℝ} {h : ℝ → ℝ}
    (hh : EqOn h 0 (Icc z₀ z₁)) {z : ℝ} (hz : z ∈ Icc z₀ z₁) :
    boundaryOdeSol a b z₀ 0 0 h z = 0 := by
  rw [boundaryOdeSol_congr hh hz, boundaryOdeSol_def]; simp

private lemma continuousOn_primitive_Icc {z₀ z₁ : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Icc z₀ z₁)) :
    ContinuousOn (fun z ↦ ∫ ξ in z₀..z, g ξ) (Icc z₀ z₁) := by
  rcases lt_or_ge z₁ z₀ with hlt | hle
  · rw [Icc_eq_empty_of_lt hlt]; exact continuousOn_empty _
  · exact intervalIntegral.continuousOn_integral_upper_of_continuousOn
      (F := fun ξ _ ↦ g ξ) (hg.comp continuousOn_fst fun _ hp ↦ hp.1)
      ⟨le_rfl, hle⟩ continuousOn_id (mapsTo_id _)

private lemma hasDerivWithinAt_primitive_Icc {z₀ z₁ z : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc z₀ z₁)) (hz : z ∈ Icc z₀ z₁) :
    HasDerivWithinAt (fun w ↦ ∫ ξ in z₀..w, g ξ) (g z) (Icc z₀ z₁) z :=
  (intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn (F := fun ξ _ ↦ g ξ)
    (Ft := fun _ _ ↦ 0) (hg.comp continuousOn_fst fun _ hp ↦ hp.1) continuousOn_const
    (fun ξ _ t _ ↦ hasDerivWithinAt_const t (Icc z₀ z₁) (g ξ)) ⟨le_rfl, hz.1.trans hz.2⟩ hz
    eventually_mem_nhdsWithin (hasDerivWithinAt_id z (Icc z₀ z₁))).congr_deriv (by simp)

/-- Continuity of `boundaryOdeDeriv` on `[z₀, z₁]` when `h` is continuous on `[z₀, z₁]`. -/
theorem continuousOn_boundaryOdeDeriv {a b z₀ z₁ P₁ : ℝ} {h : ℝ → ℝ}
    (hh : ContinuousOn h (Icc z₀ z₁)) :
    ContinuousOn (boundaryOdeDeriv a b z₀ P₁ h) (Icc z₀ z₁) := by
  have hg : ContinuousOn (fun ξ ↦ (1 / a ^ 2) * Real.exp (b * (ξ - z₀) / a ^ 2) * h ξ)
      (Icc z₀ z₁) := ((continuous_const.mul (Real.continuous_exp.comp
    ((continuous_const.mul (continuous_id.sub continuous_const)).div_const _))).continuousOn).mul hh
  have hexp : ContinuousOn (fun z ↦ Real.exp (b * (z₀ - z) / a ^ 2)) (Icc z₀ z₁) :=
    (Real.continuous_exp.comp
      ((continuous_const.mul (continuous_const.sub continuous_id)).div_const _)).continuousOn
  exact hexp.mul (continuousOn_const.add (continuousOn_primitive_Icc hg))

/-- Within `[z₀, z₁]`, `boundaryOdeSol` has derivative `boundaryOdeDeriv`. -/
theorem hasDerivWithinAt_boundaryOdeSol {a b z₀ z₁ P₀ P₁ : ℝ} {h : ℝ → ℝ}
    (hh : ContinuousOn h (Icc z₀ z₁)) {z : ℝ} (hz : z ∈ Icc z₀ z₁) :
    HasDerivWithinAt (boundaryOdeSol a b z₀ P₀ P₁ h)
      (boundaryOdeDeriv a b z₀ P₁ h z) (Icc z₀ z₁) z := by
  change HasDerivWithinAt (fun w ↦ P₀ + ∫ η in z₀..w, boundaryOdeDeriv a b z₀ P₁ h η) _ _ _
  exact (hasDerivWithinAt_primitive_Icc (continuousOn_boundaryOdeDeriv hh) hz).const_add P₀

/-- Within `[z₀, z₁]`, `boundaryOdeDeriv` has derivative
`(h z - b * boundaryOdeDeriv a b z₀ P₁ h z) / a ^ 2` whenever `a ≠ 0`. -/
theorem hasDerivWithinAt_boundaryOdeDeriv {a b z₀ z₁ P₁ : ℝ} (ha : a ≠ 0) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Icc z₀ z₁)) {z : ℝ} (hz : z ∈ Icc z₀ z₁) :
    HasDerivWithinAt (boundaryOdeDeriv a b z₀ P₁ h)
      ((h z - b * boundaryOdeDeriv a b z₀ P₁ h z) / a ^ 2) (Icc z₀ z₁) z := by
  have hexp : HasDerivWithinAt (fun w ↦ Real.exp (b * (z₀ - w) / a ^ 2))
      ((-b / a ^ 2) * Real.exp (b * (z₀ - z) / a ^ 2)) (Icc z₀ z₁) z := by
    have hlin : HasDerivAt (fun w ↦ b * (z₀ - w) / a ^ 2) (-b / a ^ 2) z := by
      simpa [neg_div] using
        (((hasDerivAt_const z z₀).sub (hasDerivAt_id z)).const_mul b).div_const (a ^ 2)
    exact ((Real.hasDerivAt_exp _).comp z hlin).hasDerivWithinAt.congr_deriv (by ring)
  have hg : ContinuousOn (fun ξ ↦ (1 / a ^ 2) * Real.exp (b * (ξ - z₀) / a ^ 2) * h ξ)
      (Icc z₀ z₁) := ((continuous_const.mul (Real.continuous_exp.comp
    ((continuous_const.mul (continuous_id.sub continuous_const)).div_const _))).continuousOn).mul hh
  have hint := (hasDerivWithinAt_primitive_Icc hg hz).const_add P₁
  refine (hexp.mul hint).congr_deriv ?_
  have hexp_mul : Real.exp (b * (z₀ - z) / a ^ 2) * Real.exp (b * (z - z₀) / a ^ 2) = 1 := by
    rw [← Real.exp_add, show b * (z₀ - z) / a ^ 2 + b * (z - z₀) / a ^ 2 = 0 by ring, Real.exp_zero]
  rw [boundaryOdeDeriv_def]
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  calc
    -b / a ^ 2 * Real.exp (b * (z₀ - z) / a ^ 2) *
        (P₁ + ∫ ξ in z₀..z, 1 / a ^ 2 * Real.exp (b * (ξ - z₀) / a ^ 2) * h ξ) +
      Real.exp (b * (z₀ - z) / a ^ 2) * (1 / a ^ 2 * Real.exp (b * (z - z₀) / a ^ 2) * h z) =
      -b / a ^ 2 * Real.exp (b * (z₀ - z) / a ^ 2) *
        (P₁ + ∫ ξ in z₀..z, 1 / a ^ 2 * Real.exp (b * (ξ - z₀) / a ^ 2) * h ξ) +
      (1 / a ^ 2) * (Real.exp (b * (z₀ - z) / a ^ 2) * Real.exp (b * (z - z₀) / a ^ 2)) * h z := by
      ring
    _ = _ := by rw [hexp_mul]; field_simp [ha2]; ring

/-- First `derivWithin` of `boundaryOdeSol` on `[z₀, z₁]` (`z₀ < z₁`). -/
theorem derivWithin_boundaryOdeSol {a b z₀ z₁ P₀ P₁ : ℝ} (hz₀₁ : z₀ < z₁) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Icc z₀ z₁)) {z : ℝ} (hz : z ∈ Icc z₀ z₁) :
    derivWithin (boundaryOdeSol a b z₀ P₀ P₁ h) (Icc z₀ z₁) z =
      boundaryOdeDeriv a b z₀ P₁ h z :=
  (hasDerivWithinAt_boundaryOdeSol hh hz).derivWithin (uniqueDiffOn_Icc hz₀₁ z hz)

/-- Second `derivWithin` of `boundaryOdeSol` on `[z₀, z₁]` (`z₀ < z₁`, `a ≠ 0`). -/
theorem derivWithin_derivWithin_boundaryOdeSol {a b z₀ z₁ P₀ P₁ : ℝ} (hz₀₁ : z₀ < z₁)
    (ha : a ≠ 0) {h : ℝ → ℝ} (hh : ContinuousOn h (Icc z₀ z₁)) {z : ℝ} (hz : z ∈ Icc z₀ z₁) :
    derivWithin (derivWithin (boundaryOdeSol a b z₀ P₀ P₁ h) (Icc z₀ z₁)) (Icc z₀ z₁) z =
      (h z - b * boundaryOdeDeriv a b z₀ P₁ h z) / a ^ 2 := by
  have heq : EqOn (derivWithin (boundaryOdeSol a b z₀ P₀ P₁ h) (Icc z₀ z₁))
      (boundaryOdeDeriv a b z₀ P₁ h) (Icc z₀ z₁) := fun _ hw ↦ derivWithin_boundaryOdeSol hz₀₁ hh hw
  exact ((hasDerivWithinAt_boundaryOdeDeriv ha hh hz).congr heq (heq hz)).derivWithin
    (uniqueDiffOn_Icc hz₀₁ z hz)

/-- `boundaryOdeSol` satisfies `a² P''(z) + b P'(z) = h(z)` everywhere on `[z₀, z₁]`. -/
theorem boundaryOdeSol_ode {a b z₀ z₁ P₀ P₁ : ℝ} (hz₀₁ : z₀ < z₁) (ha : a ≠ 0) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Icc z₀ z₁)) :
    ∀ z ∈ Icc z₀ z₁,
      a ^ 2 * derivWithin (derivWithin (boundaryOdeSol a b z₀ P₀ P₁ h) (Icc z₀ z₁))
          (Icc z₀ z₁) z +
        b * derivWithin (boundaryOdeSol a b z₀ P₀ P₁ h) (Icc z₀ z₁) z = h z := fun z hz ↦ by
  rw [derivWithin_derivWithin_boundaryOdeSol hz₀₁ ha hh hz, derivWithin_boundaryOdeSol hz₀₁ hh hz]
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  field_simp [ha2]; ring

/-- `boundaryOdeSol` belongs to `C²([z₀, z₁])` whenever `z₀ < z₁`, `a ≠ 0`, and
`h ∈ C⁰([z₀, z₁])`. -/
theorem contDiffOn_two_boundaryOdeSol {a b z₀ z₁ P₀ P₁ : ℝ} (hz₀₁ : z₀ < z₁) (ha : a ≠ 0)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc z₀ z₁)) :
    ContDiffOn ℝ 2 (boundaryOdeSol a b z₀ P₀ P₁ h) (Icc z₀ z₁) := by
  have huniq := uniqueDiffOn_Icc hz₀₁
  have hc1_deriv : ContDiffOn ℝ 1 (boundaryOdeDeriv a b z₀ P₁ h) (Icc z₀ z₁) := by
    rw [contDiffOn_one_iff_derivWithin huniq]
    refine ⟨fun z hz ↦ (hasDerivWithinAt_boundaryOdeDeriv ha hh hz).differentiableWithinAt, ?_⟩
    exact ((hh.sub (continuousOn_const.mul (continuousOn_boundaryOdeDeriv hh))).div_const _).congr
      fun z hz ↦ (hasDerivWithinAt_boundaryOdeDeriv ha hh hz).derivWithin (huniq z hz)
  rw [show (2 : ℕ∞ω) = (1 : ℕ) + 1 from rfl, contDiffOn_succ_iff_derivWithin huniq]
  exact ⟨fun z hz ↦ (hasDerivWithinAt_boundaryOdeSol hh hz).differentiableWithinAt, by simp,
    hc1_deriv.congr fun z hz ↦ derivWithin_boundaryOdeSol hz₀₁ hh hz⟩

/-- Uniqueness of the `C²([z₀, z₁])` solution to the initial value problem
`a² P''(z) + b P'(z) = h(z)` with `P(z₀) = P₀` and `P'(z₀) = P₁`. -/
theorem boundaryOdeSol_unique {a b z₀ z₁ P₀ P₁ : ℝ} (hz₀₁ : z₀ < z₁) (ha : a ≠ 0)
    {h P : ℝ → ℝ} (hh : ContinuousOn h (Icc z₀ z₁))
    (hP : ContDiffOn ℝ 2 P (Icc z₀ z₁)) (hP₀ : P z₀ = P₀)
    (hP₁ : derivWithin P (Icc z₀ z₁) z₀ = P₁)
    (hode : ∀ z ∈ Icc z₀ z₁,
      a ^ 2 * derivWithin (derivWithin P (Icc z₀ z₁)) (Icc z₀ z₁) z +
        b * derivWithin P (Icc z₀ z₁) z = h z) :
    ∀ z ∈ Icc z₀ z₁, P z = boundaryOdeSol a b z₀ P₀ P₁ h z := by
  have huniq := uniqueDiffOn_Icc hz₀₁
  have hz₀_mem : z₀ ∈ Icc z₀ z₁ := ⟨le_rfl, hz₀₁.le⟩
  let S := boundaryOdeSol a b z₀ P₀ P₁ h
  have hS_c2 := contDiffOn_two_boundaryOdeSol (b := b) (P₀ := P₀) (P₁ := P₁) hz₀₁ ha hh
  let Q : ℝ → ℝ := fun z ↦ P z - S z
  have hQ_c2 : ContDiffOn ℝ 2 Q (Icc z₀ z₁) := hP.sub hS_c2
  have hQ_c1 : ContDiffOn ℝ 1 (derivWithin Q (Icc z₀ z₁)) (Icc z₀ z₁) :=
    hQ_c2.derivWithin huniq (by norm_num)
  have hP_diff : DifferentiableOn ℝ P (Icc z₀ z₁) := hP.differentiableOn (by norm_num)
  have hS_diff : DifferentiableOn ℝ S (Icc z₀ z₁) := hS_c2.differentiableOn (by norm_num)
  have hQ1_eq : ∀ z ∈ Icc z₀ z₁,
      derivWithin Q (Icc z₀ z₁) z =
        derivWithin P (Icc z₀ z₁) z - derivWithin S (Icc z₀ z₁) z := fun z hz ↦
    ((hP_diff z hz).hasDerivWithinAt.fun_sub (hS_diff z hz).hasDerivWithinAt).derivWithin
      (huniq z hz)
  have hP1_diff : DifferentiableOn ℝ (derivWithin P (Icc z₀ z₁)) (Icc z₀ z₁) :=
    (hP.derivWithin huniq (m := 1) (by norm_num)).differentiableOn one_ne_zero
  have hS1_diff : DifferentiableOn ℝ (derivWithin S (Icc z₀ z₁)) (Icc z₀ z₁) :=
    (hS_c2.derivWithin huniq (m := 1) (by norm_num)).differentiableOn one_ne_zero
  have hQ2_eq : ∀ z ∈ Icc z₀ z₁,
      derivWithin (derivWithin Q (Icc z₀ z₁)) (Icc z₀ z₁) z =
        derivWithin (derivWithin P (Icc z₀ z₁)) (Icc z₀ z₁) z -
          derivWithin (derivWithin S (Icc z₀ z₁)) (Icc z₀ z₁) z := fun z hz ↦
    (((hP1_diff z hz).hasDerivWithinAt.fun_sub (hS1_diff z hz).hasDerivWithinAt).congr
      (fun w hw ↦ hQ1_eq w hw) (hQ1_eq z hz)).derivWithin (huniq z hz)
  let M : ℝ → ℝ := fun z ↦ Real.exp (b * (z - z₀) / a ^ 2) * derivWithin Q (Icc z₀ z₁) z
  have hM_deriv : ∀ z ∈ Icc z₀ z₁, HasDerivWithinAt M 0 (Icc z₀ z₁) z := fun z hz ↦ by
    have hexp : HasDerivWithinAt (fun w ↦ Real.exp (b * (w - z₀) / a ^ 2))
        ((b / a ^ 2) * Real.exp (b * (z - z₀) / a ^ 2)) (Icc z₀ z₁) z := by
      have hlin : HasDerivAt (fun w ↦ b * (w - z₀) / a ^ 2) (b / a ^ 2) z := by
        simpa using (((hasDerivAt_id z).sub_const z₀).const_mul b).div_const (a ^ 2)
      exact ((Real.hasDerivAt_exp _).comp z hlin).hasDerivWithinAt.congr_deriv (by ring)
    refine (hexp.mul (hQ_c1.differentiableOn one_ne_zero z hz).hasDerivWithinAt).congr_deriv ?_
    have hodeQ : a ^ 2 * derivWithin (derivWithin Q (Icc z₀ z₁)) (Icc z₀ z₁) z +
        b * derivWithin Q (Icc z₀ z₁) z = 0 := by
      rw [hQ2_eq z hz, hQ1_eq z hz]
      linarith [hode z hz, boundaryOdeSol_ode (b := b) (P₀ := P₀) (P₁ := P₁) hz₀₁ ha hh z hz]
    have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
    have hd2 : derivWithin (derivWithin Q (Icc z₀ z₁)) (Icc z₀ z₁) z =
        -(b / a ^ 2) * derivWithin Q (Icc z₀ z₁) z := by field_simp [ha2]; linarith
    rw [hd2]; ring
  have hMz₀ : M z₀ = 0 := by
    dsimp only [M, S]; rw [hQ1_eq z₀ hz₀_mem, hP₁, derivWithin_boundaryOdeSol hz₀₁ hh hz₀_mem]; simp
  have hQ1_zero : ∀ z ∈ Icc z₀ z₁, derivWithin Q (Icc z₀ z₁) z = 0 := fun z hz ↦ by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hM_deriv
      (fun _ _ ↦ by simp) (convex_Icc z₀ z₁) hz₀_mem hz
    rw [hMz₀, sub_zero, zero_mul, norm_le_zero_iff] at hmvt
    exact (mul_eq_zero.mp hmvt).resolve_left (Real.exp_ne_zero _)
  have hQ_deriv : ∀ z ∈ Icc z₀ z₁, HasDerivWithinAt Q 0 (Icc z₀ z₁) z := fun z hz ↦ by
    have hd := ((hQ_c2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableOn
      one_ne_zero z hz).hasDerivWithinAt
    rwa [hQ1_zero z hz] at hd
  have hQz₀ : Q z₀ = 0 := by simp [Q, S, hP₀]
  intro z hz
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hQ_deriv
    (fun _ _ ↦ by simp) (convex_Icc z₀ z₁) hz₀_mem hz
  rw [hQz₀, sub_zero, zero_mul, norm_le_zero_iff] at hmvt
  exact sub_eq_zero.mp hmvt

end BoundaryODE

end Papers.arxiv_2507_08859
