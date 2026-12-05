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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2508_07386.Formalism

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Decoupled Brownian Motion with Hidden Internal State: Spectral Representation

Formalization of Section 3 (`\label{s:decoupled}`, lines 184--286) of Sezik et al.,
*Conditional splitting probabilities for hidden-state inference in drift-diffusive processes*
(arXiv:2508.07386):

1. **Homogeneous Brownian spectral modes**: `decoupledDirichletMode` and `decoupledRobinMode`
   on `[-L / 2, L / 2]` avoiding totalized `κ⁻¹` at `κ = 0`, satisfying the eigenvalue ODE
   (`\label{eq:reduced_back_fp}`), boundary conditions (`\label{eq:bcs_projected}`,
   `\label{eq:bcs_perm_projected}`), superposition (`\label{eq:superp_sol}`--
   `\label{eq:constants_of_integration}`), `λ → 0⁺`, `κ → ∞`, and `D → 0⁺` / `L → ∞` decay.
2. **Spectral series joint splitting probability**: `spectralDirichletJointSplit` and
   `spectralRobinJointSplit` (`\label{eq:exp_in_basis}`, `\label{eq:gen_noint_sinh}`,
   `\label{eq:joint_split_prob_semiperm_pair}`), `D → 0⁺` factorization
   (`\label{eq:decoupled_factorisation}`), stationary-prior factorization (`condSplitPrior`),
   and marginalization (`marginalSplit`).
3. **Concrete non-vacuity witness**: symmetric `Bool` flip CTMC (`λ₀ = 0`, `λ₁ = 2`).

## Main declarations

* `Papers.«arxiv-2508.07386».decoupledDirichletMode`,
  `Papers.«arxiv-2508.07386».decoupledDirichletMode_ode`,
  `Papers.«arxiv-2508.07386».isDirichletSplitBC_decoupledDirichletMode`,
  `Papers.«arxiv-2508.07386».tendsto_decoupledDirichletMode_nhdsWithin_zero`,
  `Papers.«arxiv-2508.07386».decoupledDirichletMode_eq_superposition`.
* `Papers.«arxiv-2508.07386».decoupledRobinMode`,
  `Papers.«arxiv-2508.07386».decoupledRobinMode_ode`,
  `Papers.«arxiv-2508.07386».isRobinSplitBC_decoupledRobinMode`,
  `Papers.«arxiv-2508.07386».tendsto_decoupledRobinMode_nhdsWithin_zero`,
  `Papers.«arxiv-2508.07386».tendsto_decoupledRobinMode_dirichlet`,
  `Papers.«arxiv-2508.07386».tendsto_decoupledRobinMode_zero_diffusivity`,
  `Papers.«arxiv-2508.07386».tendsto_decoupledRobinMode_large_length`.
* `Papers.«arxiv-2508.07386».spectralDirichletJointSplit`,
  `Papers.«arxiv-2508.07386».spectralRobinJointSplit`,
  `Papers.«arxiv-2508.07386».tendsto_spectralRobinJointSplit_dirichlet`,
  `Papers.«arxiv-2508.07386».tendsto_spectralRobinJointSplit_zero_diffusivity`,
  `Papers.«arxiv-2508.07386».marginalSplit_spectralRobinJointSplit`,
  `Papers.«arxiv-2508.07386».marginalSplit_spectralDirichletJointSplit`,
  `Papers.«arxiv-2508.07386».condSplitPrior_spectralRobinJointSplit`,
  `Papers.«arxiv-2508.07386».condSplitPrior_spectralDirichletJointSplit`,
  `Papers.«arxiv-2508.07386».exists_decoupledSpectral_witness`.

## Source correspondence

* `main.tex` (`\label{s:decoupled}`, lines 184--286):
  * `\label{eq:bcs_projected}`, `\label{eq:bcs_perm_projected}`:
    `isDirichletSplitBC_decoupledDirichletMode`, `isRobinSplitBC_decoupledRobinMode`.
  * `\label{eq:reduced_back_fp}`: `decoupledDirichletMode_ode`, `decoupledRobinMode_ode`.
  * `\label{eq:superp_sol}`--`\label{eq:gen_noint_sinh}`: `decoupledDirichletMode`,
    `decoupledDirichletMode_eq_superposition`, `tendsto_decoupledDirichletMode_nhdsWithin_zero`,
    `spectralDirichletJointSplit`.
  * `\label{eq:joint_split_prob_semiperm_pair}`: `decoupledRobinMode`,
    `spectralRobinJointSplit`, `tendsto_decoupledRobinMode_dirichlet`,
    `tendsto_spectralRobinJointSplit_dirichlet`.
  * `\label{eq:decoupled_factorisation}`: `tendsto_decoupledRobinMode_zero_diffusivity`,
    `tendsto_decoupledRobinMode_large_length`, `tendsto_spectralRobinJointSplit_zero_diffusivity`,
    `condSplitPrior_spectralRobinJointSplit`, `marginalSplit_spectralRobinJointSplit`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2508_07386

/-! ### 1. Analytical Helpers and Homogeneous Brownian Spectral Modes -/

section Helpers

private lemma tendsto_sinh_mul_div (c : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.sinh (t * c) / t) (𝓝[≠] 0) (𝓝 c) := by
  have hmul : HasDerivAt (fun t : ℝ ↦ t * c) c 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const c
  have hd : HasDerivAt (fun t : ℝ ↦ Real.sinh (t * c)) c 0 := by
    simpa only [Function.comp_def, zero_mul, Real.cosh_zero, one_mul] using
      (Real.hasDerivAt_sinh (0 * c)).comp (0 : ℝ) hmul
  refine (hasDerivAt_iff_tendsto_slope.mp hd).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _; simp [slope_def_field]

private lemma tendsto_sqrt_div_nhdsWithin_zero {D : ℝ} (hD : 0 < D) :
    Tendsto (fun lam : ℝ ↦ Real.sqrt (lam / D)) (𝓝[>] 0) (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨by
        have hc : ContinuousAt (fun lam : ℝ ↦ Real.sqrt (lam / D)) 0 :=
          (continuous_id.div_const D).sqrt.continuousAt
        simpa using hc.continuousWithinAt.tendsto,
      eventually_nhdsWithin_of_forall fun _ h ↦ Real.sqrt_ne_zero'.mpr (div_pos h hD)⟩

private lemma tendsto_inv_linear_ratio (a b c d : ℝ) (hd : d ≠ 0) :
    Tendsto (fun κ : ℝ ↦ (a * κ⁻¹ + b) / (c * κ⁻¹ + d)) atTop (𝓝 (b / d)) := by
  have h1 : Tendsto (fun κ : ℝ ↦ a * κ⁻¹ + b) atTop (𝓝 b) := by
    simpa using (tendsto_inv_atTop_zero.const_mul a).add tendsto_const_nhds
  have h2 : Tendsto (fun κ : ℝ ↦ c * κ⁻¹ + d) atTop (𝓝 d) := by
    simpa using (tendsto_inv_atTop_zero.const_mul c).add tendsto_const_nhds
  exact h1.div h2 hd

private lemma sinh_ge_quarter_exp {u : ℝ} (hu : 1 ≤ u) : Real.exp u / 4 ≤ Real.sinh u := by
  have h1 : 3 ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
  have hpos := Real.exp_pos u
  have hexp_neg : Real.exp (-u) ≤ Real.exp u / 2 := by
    have hmul : 2 * Real.exp (-u) ≤ Real.exp u := by
      rw [Real.exp_neg]
      calc 2 * (Real.exp u)⁻¹ ≤ Real.exp (2 * u) * (Real.exp u)⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hpos.le)
        _ = Real.exp u := by
            rw [show 2 * u = u + u by ring, Real.exp_add, mul_assoc,
              mul_inv_cancel₀ hpos.ne', mul_one]
    linarith
  rw [Real.sinh_eq]; linarith

end Helpers

section DirichletMode

/-- Homogeneous Brownian Dirichlet spectral mode on `[-L / 2, L / 2]` (`\label{eq:gen_noint_sinh}`),
continuously extended to `λ = 0` via `(L / 2 + s.sign * x) / L`. -/
def decoupledDirichletMode (D L lam : ℝ) (s : SplitSide) (x : ℝ) : ℝ :=
  if lam ≤ 0 then (L / 2 + s.sign * x) / L
  else Real.sinh (Real.sqrt (lam / D) * (L / 2 + s.sign * x)) / Real.sinh (Real.sqrt (lam / D) * L)

lemma decoupledDirichletMode_def (D L lam : ℝ) (s : SplitSide) :
    decoupledDirichletMode D L lam s = fun x ↦ if lam ≤ 0 then (L / 2 + s.sign * x) / L
      else Real.sinh (Real.sqrt (lam / D) * (L / 2 + s.sign * x)) /
        Real.sinh (Real.sqrt (lam / D) * L) := rfl

@[simp, grind =]
lemma decoupledDirichletMode_apply (D L lam : ℝ) (s : SplitSide) (x : ℝ) :
    decoupledDirichletMode D L lam s x = if lam ≤ 0 then (L / 2 + s.sign * x) / L
      else Real.sinh (Real.sqrt (lam / D) * (L / 2 + s.sign * x)) /
        Real.sinh (Real.sqrt (lam / D) * L) := rfl

lemma decoupledDirichletMode_zero (D L : ℝ) (s : SplitSide) (x : ℝ) :
    decoupledDirichletMode D L 0 s x = (L / 2 + s.sign * x) / L := by simp

lemma decoupledDirichletMode_of_pos {D L lam : ℝ} (hlam : 0 < lam) (s : SplitSide) (x : ℝ) :
    decoupledDirichletMode D L lam s x = Real.sinh (Real.sqrt (lam / D) * (L / 2 + s.sign * x)) /
      Real.sinh (Real.sqrt (lam / D) * L) := by simp [not_le.mpr hlam]

/-- Smoothness of `Papers.«arxiv-2508.07386».decoupledDirichletMode` in position `x`. -/
lemma contDiff_decoupledDirichletMode (D L lam : ℝ) (s : SplitSide) :
    ContDiff ℝ 2 (decoupledDirichletMode D L lam s) := by
  rw [decoupledDirichletMode_def]; split_ifs
  · exact (contDiff_const.add (contDiff_const.mul contDiff_id)).div_const L
  · exact (Real.contDiff_sinh.comp
      (contDiff_const.mul (contDiff_const.add (contDiff_const.mul contDiff_id)))).div_const _

/-- Interval range `[0, 1]` for `Papers.«arxiv-2508.07386».decoupledDirichletMode` on `[-L / 2, L /
2]`. -/
theorem decoupledDirichletMode_mem_Icc {D L : ℝ} (hD : 0 < D) (hL : 0 < L)
    (lam : ℝ) (s : SplitSide) {x : ℝ} (hx : x ∈ Icc (-L / 2) (L / 2)) :
    decoupledDirichletMode D L lam s x ∈ Icc 0 1 := by
  have harg : 0 ≤ L / 2 + s.sign * x := by
    cases s <;> simp only [SplitSide.sign_left, SplitSide.sign_right] <;> linarith [hx.1, hx.2]
  have hle : L / 2 + s.sign * x ≤ L := by
    cases s <;> simp only [SplitSide.sign_left, SplitSide.sign_right] <;> linarith [hx.1, hx.2]
  by_cases hlam : lam ≤ 0
  · simp only [decoupledDirichletMode_apply, hlam, ↓reduceIte, mem_Icc]
    exact ⟨div_nonneg harg hL.le, (div_le_one hL).mpr hle⟩
  · have hpos : 0 < lam := lt_of_not_ge hlam
    have ha : 0 < Real.sqrt (lam / D) := Real.sqrt_pos.mpr (div_pos hpos hD)
    rw [decoupledDirichletMode_of_pos hpos]
    exact ⟨div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg ha.le harg))
        (Real.sinh_nonneg_iff.mpr (mul_nonneg ha.le hL.le)),
      (div_le_one (Real.sinh_pos_iff.mpr (mul_pos ha hL))).mpr
        (Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left hle ha.le))⟩

/-- Magnitude bound `|decoupledDirichletMode D L lam s x| ≤ 1` on `[-L / 2, L / 2]`. -/
theorem abs_decoupledDirichletMode_le_one {D L : ℝ} (hD : 0 < D) (hL : 0 < L)
    (lam : ℝ) (s : SplitSide) {x : ℝ} (hx : x ∈ Icc (-L / 2) (L / 2)) :
    |decoupledDirichletMode D L lam s x| ≤ 1 := by
  have h := decoupledDirichletMode_mem_Icc hD hL lam s hx
  exact abs_le.mpr ⟨by linarith [h.1], h.2⟩

/-- Backward eigenvalue ODE (`\label{eq:reduced_back_fp}`) for `decoupledDirichletMode`. -/
theorem decoupledDirichletMode_ode {D L lam : ℝ} (hD : 0 < D) (hlam : 0 ≤ lam)
    (s : SplitSide) (x : ℝ) :
    D * deriv (deriv (decoupledDirichletMode D L lam s)) x =
      lam * decoupledDirichletMode D L lam s x := by
  rcases hlam.eq_or_lt with rfl | hpos
  · have hd1 : deriv (decoupledDirichletMode D L 0 s) = fun _ : ℝ ↦ s.sign / L :=
      funext fun z ↦ by
        rw [decoupledDirichletMode_def]; simp only [le_refl, ↓reduceIte]
        have h : HasDerivAt (fun x ↦ (L / 2 + s.sign * x) / L) (s.sign / L) z := by
          simpa using (((hasDerivAt_const z (L / 2)).add
            ((hasDerivAt_id z).const_mul s.sign)).div_const L)
        exact h.deriv
    rw [hd1, deriv_const', mul_zero, zero_mul]
  · have hlin : ∀ z, HasDerivAt (fun w : ℝ ↦ Real.sqrt (lam / D) * (L / 2 + s.sign * w))
        (Real.sqrt (lam / D) * s.sign) z := fun z ↦ by
      simpa using ((hasDerivAt_const z (L / 2)).add
        ((hasDerivAt_id z).const_mul s.sign)).const_mul (Real.sqrt (lam / D))
    have hd1 : deriv (decoupledDirichletMode D L lam s) = fun z ↦ Real.sqrt (lam / D) * s.sign *
        Real.cosh (Real.sqrt (lam / D) * (L / 2 + s.sign * z)) /
          Real.sinh (Real.sqrt (lam / D) * L) := funext fun z ↦ by
      rw [decoupledDirichletMode_def]; simp only [not_le.mpr hpos, ↓reduceIte]
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        (((Real.hasDerivAt_sinh _).comp z (hlin z)).div_const _).deriv
    have hd2 : HasDerivAt (deriv (decoupledDirichletMode D L lam s))
        ((Real.sqrt (lam / D) * s.sign) * (Real.sqrt (lam / D) * s.sign) *
          Real.sinh (Real.sqrt (lam / D) * (L / 2 + s.sign * x)) /
          Real.sinh (Real.sqrt (lam / D) * L)) x := by
      rw [hd1]
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        ((((Real.hasDerivAt_cosh _).comp x (hlin x)).const_mul
          (Real.sqrt (lam / D) * s.sign)).div_const _)
    rw [hd2.deriv, decoupledDirichletMode_of_pos hpos]
    have hsq := Real.mul_self_sqrt (div_nonneg hpos.le hD.le)
    have hss : s.sign * s.sign = 1 := by cases s <;> norm_num
    rw [show D * (Real.sqrt (lam / D) * s.sign * (Real.sqrt (lam / D) * s.sign) *
          Real.sinh (Real.sqrt (lam / D) * (L / 2 + s.sign * x)) /
          Real.sinh (Real.sqrt (lam / D) * L)) =
        (D * ((Real.sqrt (lam / D) * Real.sqrt (lam / D)) * (s.sign * s.sign))) *
          (Real.sinh (Real.sqrt (lam / D) * (L / 2 + s.sign * x)) /
            Real.sinh (Real.sqrt (lam / D) * L)) by ring, hsq, hss, mul_one,
      mul_div_cancel₀ _ hD.ne']

/-- Absorbing Dirichlet boundary conditions (`\label{eq:bcs_projected}`) for
`Papers.«arxiv-2508.07386».decoupledDirichletMode` on `(-L / 2, L / 2)`. -/
theorem isDirichletSplitBC_decoupledDirichletMode {D L lam : ℝ} (hD : 0 < D) (hL : 0 < L)
    (hlam : 0 ≤ lam) :
    IsDirichletSplitBC (-L / 2) (L / 2) 1 (fun s x ↦ decoupledDirichletMode D L lam s x) := by
  rw [isDirichletSplitBC_iff]; intro s
  rcases hlam.eq_or_lt with rfl | hpos
  · cases s <;> simp only [decoupledDirichletMode_zero, SplitSide.coord_left,
      SplitSide.coord_right, SplitSide.other_left, SplitSide.other_right, SplitSide.sign_left,
      SplitSide.sign_right] <;> exact ⟨by field_simp [hL.ne']; ring, by field_simp [hL.ne']; ring⟩
  · have haL := Real.sinh_ne_zero.mpr (mul_pos (Real.sqrt_pos.mpr (div_pos hpos hD)) hL).ne'
    cases s <;> simp only [decoupledDirichletMode_of_pos hpos, SplitSide.coord_left,
      SplitSide.coord_right, SplitSide.other_left, SplitSide.other_right, SplitSide.sign_left,
      SplitSide.sign_right]
    · exact ⟨by rw [show L / 2 + -1 * (-L / 2) = L by ring, div_self haL],
        by rw [show L / 2 + -1 * (L / 2) = 0 by ring, mul_zero, Real.sinh_zero, zero_div]⟩
    · exact ⟨by rw [show L / 2 + 1 * (L / 2) = L by ring, div_self haL],
        by rw [show L / 2 + 1 * (-L / 2) = 0 by ring, mul_zero, Real.sinh_zero, zero_div]⟩

/-- Zero-eigenvalue limit `λ → 0⁺` for `Papers.«arxiv-2508.07386».decoupledDirichletMode`. -/
theorem tendsto_decoupledDirichletMode_nhdsWithin_zero {D L : ℝ} (hD : 0 < D) (hL : 0 < L)
    (s : SplitSide) (x : ℝ) :
    Tendsto (fun lam ↦ decoupledDirichletMode D L lam s x) (𝓝[>] 0)
      (𝓝 (decoupledDirichletMode D L 0 s x)) := by
  have ha := tendsto_sqrt_div_nhdsWithin_zero hD
  have hquot := ((tendsto_sinh_mul_div (L / 2 + s.sign * x)).comp ha).div
    ((tendsto_sinh_mul_div L).comp ha) hL.ne'
  rw [decoupledDirichletMode_zero]; refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  have hpos : 0 < lam := mem_Ioi.mp hlam
  dsimp only [Pi.div_def, Function.comp_def]
  rw [decoupledDirichletMode_of_pos hpos,
    div_div_div_cancel_right₀ (Real.sqrt_ne_zero'.mpr (div_pos hpos hD))]

/-- Exponential superposition equivalence (`\label{eq:superp_sol}`--
`\label{eq:constants_of_integration}`, `\label{eq:gen_noint_sinh}`). -/
theorem decoupledDirichletMode_eq_superposition {D L lam : ℝ} (hD : 0 < D) (hL : 0 < L)
    (hlam : 0 < lam) (s : SplitSide) (x : ℝ) :
    let k := Real.sqrt (lam / D); let f₁ := fun z ↦ Real.exp (k * z)
    let f₂ := fun z ↦ Real.exp (-k * z); let xE := s.coord (-L / 2) (L / 2)
    let xO := s.other.coord (-L / 2) (L / 2); let d := f₁ xE * f₂ xO - f₁ xO * f₂ xE
    d ≠ 0 ∧ (f₂ xO / d) * f₁ x + (-f₁ xO / d) * f₂ x = decoupledDirichletMode D L lam s x := by
  intro k f₁ f₂ xE xO d
  have hkL : Real.exp (k * L) - Real.exp (-(k * L)) ≠ 0 := fun h0 ↦
    Real.sinh_ne_zero.mpr (mul_pos (Real.sqrt_pos.mpr (div_pos hlam hD)) hL).ne'
      (by rw [Real.sinh_eq, h0, zero_div])
  have hdenL : Real.exp (k * (-L / 2)) * Real.exp (-k * (L / 2)) -
      Real.exp (k * (L / 2)) * Real.exp (-k * (-L / 2)) =
      -(Real.exp (k * L) - Real.exp (-(k * L))) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have hdenR : Real.exp (k * (L / 2)) * Real.exp (-k * (-L / 2)) -
      Real.exp (k * (-L / 2)) * Real.exp (-k * (L / 2)) =
      Real.exp (k * L) - Real.exp (-(k * L)) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  rw [decoupledDirichletMode_of_pos hlam]; dsimp only [d, f₁, f₂, xE, xO]
  cases s <;> simp only [SplitSide.coord_left, SplitSide.coord_right, SplitSide.other_left,
    SplitSide.other_right, SplitSide.sign_left, SplitSide.sign_right]
  · refine ⟨by rw [hdenL]; exact neg_ne_zero.mpr hkL, ?_⟩
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, Real.sinh_eq, Real.sinh_eq,
      div_div_div_cancel_right₀ two_ne_zero, hdenL,
      show Real.exp (-k * (L / 2)) * Real.exp (k * x) +
        -Real.exp (k * (L / 2)) * Real.exp (-k * x) =
        -(Real.exp (k * (L / 2 + -1 * x)) - Real.exp (-(k * (L / 2 + -1 * x)))) by
        rw [← Real.exp_add, neg_mul (Real.exp _), ← Real.exp_add]; ring_nf, neg_div_neg_eq]
  · refine ⟨by rw [hdenR]; exact hkL, ?_⟩
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, Real.sinh_eq, Real.sinh_eq,
      div_div_div_cancel_right₀ two_ne_zero, hdenR,
      show Real.exp (-k * (-L / 2)) * Real.exp (k * x) +
        -Real.exp (k * (-L / 2)) * Real.exp (-k * x) =
        Real.exp (k * (L / 2 + 1 * x)) - Real.exp (-(k * (L / 2 + 1 * x))) by
        rw [← Real.exp_add, neg_mul (Real.exp _), ← Real.exp_add]; ring_nf]

end DirichletMode

section RobinMode

/-- Partially permeable Robin spectral mode on `[-L / 2, L / 2]`
(`\label{eq:joint_split_prob_semiperm_pair}`), continuously extended to `λ = 0` and `κ = 0`. -/
def decoupledRobinMode (D L kappa lam : ℝ) (s : SplitSide) (x : ℝ) : ℝ :=
  if lam ≤ 0 then match s with
    | .left => (1 + kappa * (L / 2 - x)) / (1 + kappa * L)
    | .right => (kappa * (L / 2 + x)) / (1 + kappa * L)
  else let a := Real.sqrt (lam / D); let d := a * Real.cosh (a * L) + kappa * Real.sinh (a * L)
    match s with
    | .left => (a * Real.cosh (a * (L / 2 - x)) + kappa * Real.sinh (a * (L / 2 - x))) / d
    | .right => (kappa * Real.sinh (a * (L / 2 + x))) / d

lemma decoupledRobinMode_def (D L kappa lam : ℝ) (s : SplitSide) :
    decoupledRobinMode D L kappa lam s = fun x ↦ if lam ≤ 0 then match s with
        | .left => (1 + kappa * (L / 2 - x)) / (1 + kappa * L)
        | .right => (kappa * (L / 2 + x)) / (1 + kappa * L)
      else let a := Real.sqrt (lam / D); let d := a * Real.cosh (a * L) + kappa * Real.sinh (a * L)
        match s with
        | .left => (a * Real.cosh (a * (L / 2 - x)) + kappa * Real.sinh (a * (L / 2 - x))) / d
        | .right => (kappa * Real.sinh (a * (L / 2 + x))) / d := rfl

@[simp, grind =]
lemma decoupledRobinMode_apply (D L kappa lam : ℝ) (s : SplitSide) (x : ℝ) :
    decoupledRobinMode D L kappa lam s x = if lam ≤ 0 then match s with
        | .left => (1 + kappa * (L / 2 - x)) / (1 + kappa * L)
        | .right => (kappa * (L / 2 + x)) / (1 + kappa * L)
      else let a := Real.sqrt (lam / D); let d := a * Real.cosh (a * L) + kappa * Real.sinh (a * L)
        match s with
        | .left => (a * Real.cosh (a * (L / 2 - x)) + kappa * Real.sinh (a * (L / 2 - x))) / d
        | .right => (kappa * Real.sinh (a * (L / 2 + x))) / d := rfl

lemma decoupledRobinMode_zero (D L kappa : ℝ) (s : SplitSide) (x : ℝ) :
    decoupledRobinMode D L kappa 0 s x = match s with
      | .left => (1 + kappa * (L / 2 - x)) / (1 + kappa * L)
      | .right => (kappa * (L / 2 + x)) / (1 + kappa * L) := by simp

lemma decoupledRobinMode_zero_indep_diffusivity (D₁ D₂ L kappa : ℝ) (s : SplitSide) (x : ℝ) :
    decoupledRobinMode D₁ L kappa 0 s x = decoupledRobinMode D₂ L kappa 0 s x := by simp

lemma decoupledRobinMode_of_pos {D L kappa lam : ℝ} (hlam : 0 < lam) (s : SplitSide) (x : ℝ) :
    decoupledRobinMode D L kappa lam s x =
      let a := Real.sqrt (lam / D); let d := a * Real.cosh (a * L) + kappa * Real.sinh (a * L)
      match s with
      | .left => (a * Real.cosh (a * (L / 2 - x)) + kappa * Real.sinh (a * (L / 2 - x))) / d
      | .right => (kappa * Real.sinh (a * (L / 2 + x))) / d := by simp [not_le.mpr hlam]

/-- For `κ > 0`, `decoupledRobinMode D L κ 0` matches `(L / 2 + κ⁻¹ - x) / (L + κ⁻¹)` and
`(L / 2 + x) / (L + κ⁻¹)` (`\label{eq:decoupled_factorisation}`). -/
lemma decoupledRobinMode_zero_eq_inv_form {D L kappa : ℝ} (hkappa : 0 < kappa) (s : SplitSide)
    (x : ℝ) :
    decoupledRobinMode D L kappa 0 s x = match s with
      | .left => (L / 2 + kappa⁻¹ - x) / (L + kappa⁻¹)
      | .right => (L / 2 + x) / (L + kappa⁻¹) := by
  rw [decoupledRobinMode_zero]; cases s <;> dsimp only
  · rw [show 1 + kappa * (L / 2 - x) = kappa * (L / 2 + kappa⁻¹ - x) by
        field_simp [hkappa.ne']; ring,
      show 1 + kappa * L = kappa * (L + kappa⁻¹) by field_simp [hkappa.ne']; ring,
      mul_div_mul_left _ _ hkappa.ne']
  · rw [show 1 + kappa * L = kappa * (L + kappa⁻¹) by field_simp [hkappa.ne']; ring,
      mul_div_mul_left _ _ hkappa.ne']

private lemma robinDenom_pos {D L kappa lam : ℝ} (hD : 0 < D) (hL : 0 < L)
    (hkappa : 0 ≤ kappa) (hlam : 0 < lam) :
    0 < Real.sqrt (lam / D) * Real.cosh (Real.sqrt (lam / D) * L) +
      kappa * Real.sinh (Real.sqrt (lam / D) * L) := by
  have ha : 0 < Real.sqrt (lam / D) := Real.sqrt_pos.mpr (div_pos hlam hD)
  linarith [mul_pos ha (Real.cosh_pos (Real.sqrt (lam / D) * L)),
    mul_nonneg hkappa (Real.sinh_nonneg_iff.mpr (mul_nonneg ha.le hL.le))]

/-- Smoothness of `Papers.«arxiv-2508.07386».decoupledRobinMode` in position `x`. -/
lemma contDiff_decoupledRobinMode (D L kappa lam : ℝ) (s : SplitSide) :
    ContDiff ℝ 2 (decoupledRobinMode D L kappa lam s) := by
  rw [decoupledRobinMode_def]; split_ifs
  · cases s
    · exact (contDiff_const.add (contDiff_const.mul
        (contDiff_const.sub contDiff_id))).div_const _
    · exact (contDiff_const.mul (contDiff_const.add contDiff_id)).div_const _
  · cases s
    · exact ((contDiff_const.mul (Real.contDiff_cosh.comp
        (contDiff_const.mul (contDiff_const.sub contDiff_id)))).add
        (contDiff_const.mul (Real.contDiff_sinh.comp
          (contDiff_const.mul (contDiff_const.sub contDiff_id))))).div_const _
    · exact (contDiff_const.mul (Real.contDiff_sinh.comp
        (contDiff_const.mul (contDiff_const.add contDiff_id)))).div_const _

private lemma hasDerivAt_decoupledRobinMode_zero {D L kappa : ℝ} (s : SplitSide) (x : ℝ) :
    HasDerivAt (decoupledRobinMode D L kappa 0 s)
      (match s with | .left => -kappa / (1 + kappa * L) | .right => kappa / (1 + kappa * L)) x := by
  rw [decoupledRobinMode_def]; simp only [le_refl, ↓reduceIte]; cases s
  · simpa using ((((hasDerivAt_const x (L / 2)).sub (hasDerivAt_id x)).const_mul kappa).const_add
      1).div_const (1 + kappa * L)
  · simpa using (((hasDerivAt_const x (L / 2)).add (hasDerivAt_id x)).const_mul kappa).div_const
      (1 + kappa * L)

private lemma hasDerivAt_decoupledRobinMode_pos {D L kappa lam : ℝ} (hlam : 0 < lam)
    (s : SplitSide) (x : ℝ) :
    let a := Real.sqrt (lam / D); let d := a * Real.cosh (a * L) + kappa * Real.sinh (a * L)
    HasDerivAt (decoupledRobinMode D L kappa lam s)
      (match s with
      | .left => (-a * (a * Real.sinh (a * (L / 2 - x)) +
          kappa * Real.cosh (a * (L / 2 - x)))) / d
      | .right => (kappa * a * Real.cosh (a * (L / 2 + x))) / d) x := by
  intro a d; rw [decoupledRobinMode_def]; simp only [not_le.mpr hlam, ↓reduceIte]; cases s
  · have hlin : HasDerivAt (fun z : ℝ ↦ a * (L / 2 - z)) (-a) x := by
      simpa using ((hasDerivAt_const x (L / 2)).sub (hasDerivAt_id x)).const_mul a
    simpa [a, d, mul_add, mul_assoc, mul_comm, mul_left_comm] using
      ((((Real.hasDerivAt_cosh _).comp x hlin).const_mul a).add
        (((Real.hasDerivAt_sinh _).comp x hlin).const_mul kappa)).div_const d
  · have hlin : HasDerivAt (fun z : ℝ ↦ a * (L / 2 + z)) a x := by
      simpa using ((hasDerivAt_const x (L / 2)).add (hasDerivAt_id x)).const_mul a
    simpa [a, d, mul_assoc, mul_comm, mul_left_comm] using
      (((Real.hasDerivAt_sinh _).comp x hlin).const_mul kappa).div_const d

/-- Interval range `[0, 1]` for `Papers.«arxiv-2508.07386».decoupledRobinMode` on `[-L / 2, L / 2]`.
-/
theorem decoupledRobinMode_mem_Icc {D L kappa : ℝ} (hD : 0 < D) (hL : 0 < L)
    (hkappa : 0 ≤ kappa) (lam : ℝ) (s : SplitSide) {x : ℝ} (hx : x ∈ Icc (-L / 2) (L / 2)) :
    decoupledRobinMode D L kappa lam s x ∈ Icc 0 1 := by
  have h1 : 0 ≤ L / 2 - x := by linarith [hx.2]
  have h2 : 0 ≤ L / 2 + x := by linarith [hx.1]
  have h1_le : L / 2 - x ≤ L := by linarith [hx.1]
  have h2_le : L / 2 + x ≤ L := by linarith [hx.2]
  by_cases hlam : lam ≤ 0
  · simp only [decoupledRobinMode_apply, hlam, ↓reduceIte, mem_Icc]
    have hden : 0 < 1 + kappa * L := by positivity
    cases s
    · exact ⟨div_nonneg (by positivity) hden.le, (div_le_one hden).mpr (by nlinarith)⟩
    · exact ⟨div_nonneg (mul_nonneg hkappa h2) hden.le, (div_le_one hden).mpr (by nlinarith)⟩
  · have hpos : 0 < lam := lt_of_not_ge hlam
    have ha : 0 < Real.sqrt (lam / D) := Real.sqrt_pos.mpr (div_pos hpos hD)
    have hden := robinDenom_pos hD hL hkappa hpos
    rw [decoupledRobinMode_of_pos hpos]; refine ⟨?_, ?_⟩
    · cases s
      · exact div_nonneg (add_nonneg (mul_nonneg ha.le (Real.cosh_pos _).le)
          (mul_nonneg hkappa (Real.sinh_nonneg_iff.mpr (mul_nonneg ha.le h1)))) hden.le
      · exact div_nonneg (mul_nonneg hkappa
          (Real.sinh_nonneg_iff.mpr (mul_nonneg ha.le h2))) hden.le
    · cases s
      · have hcosh : Real.cosh (Real.sqrt (lam / D) * (L / 2 - x)) ≤
            Real.cosh (Real.sqrt (lam / D) * L) := Real.cosh_le_cosh.mpr (by
          rw [abs_of_nonneg (mul_nonneg ha.le h1), abs_of_nonneg (mul_nonneg ha.le hL.le)]
          exact mul_le_mul_of_nonneg_left h1_le ha.le)
        exact (div_le_one hden).mpr (add_le_add (mul_le_mul_of_nonneg_left hcosh ha.le)
          (mul_le_mul_of_nonneg_left
            (Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left h1_le ha.le)) hkappa))
      · exact (div_le_one hden).mpr (le_add_of_nonneg_of_le
          (mul_nonneg ha.le (Real.cosh_pos _).le)
          (mul_le_mul_of_nonneg_left
            (Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left h2_le ha.le)) hkappa))

/-- Magnitude bound `|decoupledRobinMode D L kappa lam s x| ≤ 1` on `[-L / 2, L / 2]`. -/
theorem abs_decoupledRobinMode_le_one {D L kappa : ℝ} (hD : 0 < D) (hL : 0 < L)
    (hkappa : 0 ≤ kappa) (lam : ℝ) (s : SplitSide) {x : ℝ} (hx : x ∈ Icc (-L / 2) (L / 2)) :
    |decoupledRobinMode D L kappa lam s x| ≤ 1 := by
  have h := decoupledRobinMode_mem_Icc hD hL hkappa lam s hx
  exact abs_le.mpr ⟨by linarith [h.1], h.2⟩

/-- Backward eigenvalue ODE (`\label{eq:reduced_back_fp}`) for `decoupledRobinMode`. -/
theorem decoupledRobinMode_ode {D L kappa lam : ℝ} (hD : 0 < D) (hlam : 0 ≤ lam)
    (s : SplitSide) (x : ℝ) :
    D * deriv (deriv (decoupledRobinMode D L kappa lam s)) x =
      lam * decoupledRobinMode D L kappa lam s x := by
  rcases hlam.eq_or_lt with rfl | hpos
  · have hd1 : deriv (decoupledRobinMode D L kappa 0 s) = fun _ : ℝ ↦
        match s with | .left => -kappa / (1 + kappa * L) | .right => kappa / (1 + kappa * L) :=
      funext fun z ↦ (hasDerivAt_decoupledRobinMode_zero s z).deriv
    rw [hd1, deriv_const', mul_zero, zero_mul]
  · set a := Real.sqrt (lam / D); set d := a * Real.cosh (a * L) + kappa * Real.sinh (a * L)
    have hsq : a * a = lam / D := Real.mul_self_sqrt (div_nonneg hpos.le hD.le)
    cases s
    · have hd1 : deriv (decoupledRobinMode D L kappa lam .left) = fun z ↦ (-a * (a *
          Real.sinh (a * (L / 2 - z)) + kappa * Real.cosh (a * (L / 2 - z)))) / d :=
        funext fun z ↦ (hasDerivAt_decoupledRobinMode_pos hpos .left z).deriv
      have hlin : HasDerivAt (fun z : ℝ ↦ a * (L / 2 - z)) (-a) x := by
        simpa using ((hasDerivAt_const x (L / 2)).sub (hasDerivAt_id x)).const_mul a
      have hd2 := (((((Real.hasDerivAt_sinh _).comp x hlin).const_mul a).add
        (((Real.hasDerivAt_cosh _).comp x hlin).const_mul kappa)).const_mul (-a)).div_const d
      rw [hd1]; change D * deriv (fun z ↦ (-a * (a * Real.sinh (a * (L / 2 - z)) +
          kappa * Real.cosh (a * (L / 2 - z)))) / d) x = _
      rw [show deriv (fun z ↦ (-a * (a * Real.sinh (a * (L / 2 - z)) +
          kappa * Real.cosh (a * (L / 2 - z)))) / d) x = (-a * (a * (Real.cosh (a * (L / 2 - x)) *
          -a) + kappa * (Real.sinh (a * (L / 2 - x)) * -a))) / d from hd2.deriv,
        decoupledRobinMode_of_pos hpos]
      change D * ((-a * (a * (Real.cosh (a * (L / 2 - x)) * -a) +
          kappa * (Real.sinh (a * (L / 2 - x)) * -a))) / d) =
        lam * ((a * Real.cosh (a * (L / 2 - x)) + kappa * Real.sinh (a * (L / 2 - x))) / d)
      rw [show D * ((-a * (a * (Real.cosh (a * (L / 2 - x)) * -a) +
          kappa * (Real.sinh (a * (L / 2 - x)) * -a))) / d) = (D * (a * a)) *
          ((a * Real.cosh (a * (L / 2 - x)) + kappa * Real.sinh (a * (L / 2 - x))) / d) by ring,
        hsq, mul_div_cancel₀ _ hD.ne']
    · have hd1 : deriv (decoupledRobinMode D L kappa lam .right) = fun z ↦
          (kappa * a * Real.cosh (a * (L / 2 + z))) / d :=
        funext fun z ↦ (hasDerivAt_decoupledRobinMode_pos hpos .right z).deriv
      have hlin : HasDerivAt (fun z : ℝ ↦ a * (L / 2 + z)) a x := by
        simpa using ((hasDerivAt_const x (L / 2)).add (hasDerivAt_id x)).const_mul a
      have hd2 := (((Real.hasDerivAt_cosh _).comp x hlin).const_mul (kappa * a)).div_const d
      rw [hd1]; change D * deriv (fun z ↦ (kappa * a * Real.cosh (a * (L / 2 + z))) / d) x = _
      rw [show deriv (fun z ↦ (kappa * a * Real.cosh (a * (L / 2 + z))) / d) x =
          (kappa * a * (Real.sinh (a * (L / 2 + x)) * a)) / d from hd2.deriv,
        decoupledRobinMode_of_pos hpos]
      change D * ((kappa * a * (Real.sinh (a * (L / 2 + x)) * a)) / d) =
        lam * ((kappa * Real.sinh (a * (L / 2 + x))) / d)
      rw [show D * ((kappa * a * (Real.sinh (a * (L / 2 + x)) * a)) / d) =
          (D * (a * a)) * ((kappa * Real.sinh (a * (L / 2 + x))) / d) by ring,
        hsq, mul_div_cancel₀ _ hD.ne']

/-- Partially permeable Robin boundary conditions (`\label{eq:bcs_perm_projected}`) for
`Papers.«arxiv-2508.07386».decoupledRobinMode` on `(-L / 2, L / 2)`. -/
theorem isRobinSplitBC_decoupledRobinMode {D L kappa lam : ℝ} (hD : 0 < D) (hL : 0 < L)
    (hkappa : 0 ≤ kappa) (hlam : 0 ≤ lam) :
    IsRobinSplitBC (-L / 2) (L / 2) kappa 1 (fun s x ↦ decoupledRobinMode D L kappa lam s x) := by
  rw [isRobinSplitBC_iff]
  rcases hlam.eq_or_lt with rfl | hpos
  · have hden : 1 + kappa * L ≠ 0 := by positivity
    have hdL := (hasDerivAt_decoupledRobinMode_zero (D := D) (L := L) (kappa := kappa)
      .left (L / 2)).deriv
    have hdR := (hasDerivAt_decoupledRobinMode_zero (D := D) (L := L) (kappa := kappa)
      .right (L / 2)).deriv
    change _ ∧ deriv (decoupledRobinMode D L kappa 0 .left) (L / 2) + _ = 0 ∧ _ ∧
      deriv (decoupledRobinMode D L kappa 0 .right) (L / 2) + _ = _
    rw [hdL, hdR]; simp only [decoupledRobinMode_zero]
    exact ⟨by rw [show L / 2 - -L / 2 = L by ring, div_self hden],
      by rw [show L / 2 - L / 2 = 0 by ring]; field_simp [hden]; ring,
      by rw [show L / 2 + -L / 2 = 0 by ring, mul_zero, zero_div],
      by rw [add_halves]; field_simp [hden]⟩
  · have hden := (robinDenom_pos hD hL hkappa hpos).ne'
    have hdL := (hasDerivAt_decoupledRobinMode_pos (D := D) (L := L) (kappa := kappa) hpos
      .left (L / 2)).deriv
    have hdR := (hasDerivAt_decoupledRobinMode_pos (D := D) (L := L) (kappa := kappa) hpos
      .right (L / 2)).deriv
    change _ ∧ deriv (decoupledRobinMode D L kappa lam .left) (L / 2) + _ = 0 ∧ _ ∧
      deriv (decoupledRobinMode D L kappa lam .right) (L / 2) + _ = _
    rw [hdL, hdR]; simp only [decoupledRobinMode_of_pos hpos]
    exact ⟨by rw [show L / 2 - -L / 2 = L by ring, div_self hden],
      by rw [show L / 2 - L / 2 = 0 by ring, mul_zero, Real.sinh_zero, Real.cosh_zero]; ring,
      by rw [show L / 2 + -L / 2 = 0 by ring, mul_zero, Real.sinh_zero, mul_zero, zero_div],
      by rw [add_halves]; field_simp [hden]⟩

/-- Zero-eigenvalue limit `λ → 0⁺` for `Papers.«arxiv-2508.07386».decoupledRobinMode`. -/
theorem tendsto_decoupledRobinMode_nhdsWithin_zero {D L kappa : ℝ} (hD : 0 < D) (hL : 0 < L)
    (hkappa : 0 ≤ kappa) (s : SplitSide) (x : ℝ) :
    Tendsto (fun lam ↦ decoupledRobinMode D L kappa lam s x) (𝓝[>] 0)
      (𝓝 (decoupledRobinMode D L kappa 0 s x)) := by
  have ha := tendsto_sqrt_div_nhdsWithin_zero hD
  have ha0 := ha.mono_right nhdsWithin_le_nhds
  have h0L : Tendsto (fun lam ↦ Real.sqrt (lam / D) * L) (𝓝[>] 0) (𝓝 0) := by
    simpa using ha0.mul_const L
  have hcoshL : Tendsto (fun lam ↦ Real.cosh (Real.sqrt (lam / D) * L)) (𝓝[>] 0) (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_cosh.tendsto 0).comp h0L
  have hden := hcoshL.add (((tendsto_sinh_mul_div L).comp ha).const_mul kappa)
  have hden_ne : 1 + kappa * L ≠ 0 := by positivity
  rw [decoupledRobinMode_zero]; cases s <;> dsimp only
  · have h0x : Tendsto (fun lam ↦ Real.sqrt (lam / D) * (L / 2 - x)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ha0.mul_const (L / 2 - x)
    have hcoshx : Tendsto (fun lam ↦ Real.cosh (Real.sqrt (lam / D) * (L / 2 - x)))
        (𝓝[>] 0) (𝓝 1) := by
      simpa [Function.comp_def] using (Real.continuous_cosh.tendsto 0).comp h0x
    have hq : Tendsto (fun lam ↦ (Real.cosh (Real.sqrt (lam / D) * (L / 2 - x)) +
          kappa * (Real.sinh (Real.sqrt (lam / D) * (L / 2 - x)) / Real.sqrt (lam / D))) /
        (Real.cosh (Real.sqrt (lam / D) * L) +
          kappa * (Real.sinh (Real.sqrt (lam / D) * L) / Real.sqrt (lam / D))))
        (𝓝[>] 0) (𝓝 ((1 + kappa * (L / 2 - x)) / (1 + kappa * L))) :=
      (hcoshx.add (((tendsto_sinh_mul_div (L / 2 - x)).comp ha).const_mul kappa)).div hden hden_ne
    refine hq.congr' (eventually_nhdsWithin_of_forall fun lam hlam ↦ ?_)
    have hpos : 0 < lam := mem_Ioi.mp hlam
    dsimp only; rw [decoupledRobinMode_of_pos hpos]; dsimp only
    field_simp [(Real.sqrt_ne_zero'.mpr (div_pos hpos hD))]
  · have hq : Tendsto (fun lam ↦ (kappa * (Real.sinh (Real.sqrt (lam / D) * (L / 2 + x)) /
          Real.sqrt (lam / D))) / (Real.cosh (Real.sqrt (lam / D) * L) +
          kappa * (Real.sinh (Real.sqrt (lam / D) * L) / Real.sqrt (lam / D))))
        (𝓝[>] 0) (𝓝 ((kappa * (L / 2 + x)) / (1 + kappa * L))) :=
      (((tendsto_sinh_mul_div (L / 2 + x)).comp ha).const_mul kappa).div hden hden_ne
    refine hq.congr' (eventually_nhdsWithin_of_forall fun lam hlam ↦ ?_)
    have hpos : 0 < lam := mem_Ioi.mp hlam
    dsimp only; rw [decoupledRobinMode_of_pos hpos]; dsimp only
    field_simp [(Real.sqrt_ne_zero'.mpr (div_pos hpos hD))]

/-- Fully permeable limit `κ → ∞` recovering `Papers.«arxiv-2508.07386».decoupledDirichletMode` from
`Papers.«arxiv-2508.07386».decoupledRobinMode` (`main.tex:266`). -/
theorem tendsto_decoupledRobinMode_dirichlet {D L lam : ℝ} (hD : 0 < D) (hL : 0 < L)
    (hlam : 0 ≤ lam) (s : SplitSide) (x : ℝ) :
    Tendsto (fun kappa ↦ decoupledRobinMode D L kappa lam s x) atTop
      (𝓝 (decoupledDirichletMode D L lam s x)) := by
  rcases hlam.eq_or_lt with rfl | hpos
  · rw [decoupledDirichletMode_zero]; cases s
    · have hq : Tendsto (fun κ : ℝ ↦ (1 * κ⁻¹ + (L / 2 - x)) / (1 * κ⁻¹ + L)) atTop
          (𝓝 ((L / 2 + (-1 : ℝ) * x) / L)) := by
        simpa [sub_eq_add_neg] using tendsto_inv_linear_ratio 1 (L / 2 - x) 1 L hL.ne'
      refine hq.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun κ hk ↦ ?_)
      dsimp only; rw [decoupledRobinMode_zero]; field_simp [hk.ne']
    · have hq : Tendsto (fun κ : ℝ ↦ (0 * κ⁻¹ + (L / 2 + x)) / (1 * κ⁻¹ + L)) atTop
          (𝓝 ((L / 2 + (1 : ℝ) * x) / L)) := by
        simpa using tendsto_inv_linear_ratio 0 (L / 2 + x) 1 L hL.ne'
      refine hq.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun κ hk ↦ ?_)
      dsimp only; rw [decoupledRobinMode_zero]; field_simp [hk.ne']; ring
  · rw [decoupledDirichletMode_of_pos hpos]
    have hshL := Real.sinh_ne_zero.mpr (mul_pos (Real.sqrt_pos.mpr (div_pos hpos hD)) hL).ne'
    let a := Real.sqrt (lam / D)
    cases s
    · have hq : Tendsto (fun κ : ℝ ↦ ((a * Real.cosh (a * (L / 2 - x))) * κ⁻¹ +
          Real.sinh (a * (L / 2 - x))) / ((a * Real.cosh (a * L)) * κ⁻¹ + Real.sinh (a * L)))
          atTop (𝓝 (Real.sinh (a * (L / 2 + (-1 : ℝ) * x)) / Real.sinh (a * L))) := by
        simpa [sub_eq_add_neg] using tendsto_inv_linear_ratio (a * Real.cosh (a * (L / 2 - x)))
          (Real.sinh (a * (L / 2 - x))) (a * Real.cosh (a * L)) (Real.sinh (a * L)) hshL
      refine hq.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun κ hk ↦ ?_)
      dsimp only [a]; rw [decoupledRobinMode_of_pos hpos]; dsimp only
      rw [← mul_div_mul_left _ _ hk.ne']
      congr 1 <;> field_simp [hk.ne']
    · have hq : Tendsto (fun κ : ℝ ↦ (0 * κ⁻¹ + Real.sinh (a * (L / 2 + x))) /
          ((a * Real.cosh (a * L)) * κ⁻¹ + Real.sinh (a * L))) atTop
          (𝓝 (Real.sinh (a * (L / 2 + (1 : ℝ) * x)) / Real.sinh (a * L))) := by
        simpa using tendsto_inv_linear_ratio 0 (Real.sinh (a * (L / 2 + x)))
          (a * Real.cosh (a * L)) (Real.sinh (a * L)) hshL
      refine hq.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun κ hk ↦ ?_)
      dsimp only [a]; rw [decoupledRobinMode_of_pos hpos]; dsimp only
      rw [← mul_div_mul_left _ _ hk.ne']
      congr 1 <;> [ring; field_simp [hk.ne']]

private lemma decoupledRobinMode_le_four_exp {D L kappa lam : ℝ} (hD : 0 < D) (hL : 0 < L)
    (hkappa : 0 ≤ kappa) (hlam : 0 < lam) (s : SplitSide) {x : ℝ}
    (hx : x ∈ Ioo (-L / 2) (L / 2)) (hu : 1 ≤ Real.sqrt (lam / D) * L) :
    decoupledRobinMode D L kappa lam s x ≤
      4 * Real.exp (-Real.sqrt (lam / D) * (if s = .left then L / 2 + x else L / 2 - x)) := by
  set a : ℝ := Real.sqrt (lam / D); have ha : 0 < a := Real.sqrt_pos.mpr (div_pos hlam hD)
  have hc_ge : Real.exp (a * L) / 4 ≤ Real.cosh (a * L) := by
    have := Real.exp_pos (a * L); have := Real.exp_pos (-(a * L)); rw [Real.cosh_eq]; linarith
  have hden_ge : (a + kappa) * (Real.exp (a * L) / 4) ≤
      a * Real.cosh (a * L) + kappa * Real.sinh (a * L) := by
    calc (a + kappa) * (Real.exp (a * L) / 4) =
          a * (Real.exp (a * L) / 4) + kappa * (Real.exp (a * L) / 4) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hc_ge ha.le)
          (mul_le_mul_of_nonneg_left (sinh_ge_quarter_exp hu) hkappa)
  have hden_pos : 0 < (a + kappa) * (Real.exp (a * L) / 4) := by positivity
  have hsum_ne : a + kappa ≠ 0 := by positivity
  have hs_le : ∀ v, Real.sinh v ≤ Real.exp v := fun v ↦ by
    have := Real.exp_pos v; have := Real.exp_pos (-v); rw [Real.sinh_eq]; linarith
  rw [decoupledRobinMode_of_pos hlam]; cases s
  · have hc_le : Real.cosh (a * (L / 2 - x)) ≤ Real.exp (a * (L / 2 - x)) := by
      have := Real.exp_le_exp.mpr
        (by linarith [mul_nonneg ha.le (by linarith [hx.2] : 0 ≤ L / 2 - x)] :
          -(a * (L / 2 - x)) ≤ a * (L / 2 - x))
      rw [Real.cosh_eq]; linarith
    have hnum_le : a * Real.cosh (a * (L / 2 - x)) + kappa * Real.sinh (a * (L / 2 - x)) ≤
        (a + kappa) * Real.exp (a * (L / 2 - x)) := by
      calc _ ≤ a * Real.exp (a * (L / 2 - x)) + kappa * Real.exp (a * (L / 2 - x)) :=
            add_le_add (mul_le_mul_of_nonneg_left hc_le ha.le)
              (mul_le_mul_of_nonneg_left (hs_le _) hkappa)
        _ = _ := by ring
    refine (div_le_div₀ (by positivity) hnum_le hden_pos hden_ge).trans_eq ?_
    rw [mul_div_mul_left _ _ hsum_ne, div_div_eq_mul_div, mul_comm _ (4 : ℝ), mul_div_assoc,
      ← Real.exp_sub, show a * (L / 2 - x) - a * L = -a * (L / 2 + x) by ring]; simp
  · have hnum_le : kappa * Real.sinh (a * (L / 2 + x)) ≤
        (a + kappa) * Real.exp (a * (L / 2 + x)) :=
      (mul_le_mul_of_nonneg_left (hs_le _) hkappa).trans
        (by nlinarith [Real.exp_pos (a * (L / 2 + x))])
    refine (div_le_div₀ (by positivity) hnum_le hden_pos hden_ge).trans_eq ?_
    rw [mul_div_mul_left _ _ hsum_ne, div_div_eq_mul_div, mul_comm _ (4 : ℝ), mul_div_assoc,
      ← Real.exp_sub, show a * (L / 2 + x) - a * L = -a * (L / 2 - x) by ring]; simp

/-- Asymptotic exponential decay of excited Robin modes (`λ > 0`) as `D → 0⁺` for
`x ∈ (-L / 2, L / 2)`. -/
theorem tendsto_decoupledRobinMode_zero_diffusivity {L kappa lam : ℝ} (hL : 0 < L)
    (hkappa : 0 ≤ kappa) (hlam : 0 < lam) (s : SplitSide) {x : ℝ}
    (hx : x ∈ Ioo (-L / 2) (L / 2)) :
    Tendsto (fun D ↦ decoupledRobinMode D L kappa lam s x) (𝓝[>] 0) (𝓝 0) := by
  let δ : ℝ := if s = .left then L / 2 + x else L / 2 - x
  have hδ : 0 < δ := by dsimp [δ]; split_ifs <;> linarith [hx.1, hx.2]
  have ha : Tendsto (fun D : ℝ ↦ Real.sqrt (lam / D)) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv, Function.comp_def] using
      Real.tendsto_sqrt_atTop.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hlam)
  have hbound : Tendsto (fun D : ℝ ↦ 4 * Real.exp (-Real.sqrt (lam / D) * δ)) (𝓝[>] 0) (𝓝 0) := by
    simpa [neg_mul] using (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (ha.atTop_mul_const hδ))).const_mul 4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with D hD
    exact (decoupledRobinMode_mem_Icc (mem_Ioi.mp hD) hL hkappa lam s ⟨hx.1.le, hx.2.le⟩).1
  · filter_upwards [self_mem_nhdsWithin,
        (ha.atTop_mul_const hL).eventually (eventually_ge_atTop 1)] with D hD h1
    exact decoupledRobinMode_le_four_exp (mem_Ioi.mp hD) hL hkappa hlam s hx h1

/-- Asymptotic exponential decay of excited Robin modes (`λ > 0`) as `L → ∞` at `x = r L` for
`r ∈ (-1 / 2, 1 / 2)`. -/
theorem tendsto_decoupledRobinMode_large_length {D kappa lam : ℝ} (hD : 0 < D)
    (hkappa : 0 ≤ kappa) (hlam : 0 < lam) (s : SplitSide) {r : ℝ}
    (hr : r ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    Tendsto (fun L ↦ decoupledRobinMode D L kappa lam s (r * L)) atTop (𝓝 0) := by
  let a : ℝ := Real.sqrt (lam / D); have ha : 0 < a := Real.sqrt_pos.mpr (div_pos hlam hD)
  let ρ : ℝ := if s = .left then 1 / 2 + r else 1 / 2 - r
  have hρ : 0 < ρ := by dsimp [ρ]; split_ifs <;> linarith [hr.1, hr.2]
  have hbound : Tendsto (fun L : ℝ ↦ 4 * Real.exp (-a * (ρ * L))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_id.const_mul_atTop hρ).const_mul_atTop ha))).const_mul 4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    exact (decoupledRobinMode_mem_Icc hD hL hkappa lam s
      ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩).1
  · filter_upwards [eventually_ge_atTop (a⁻¹)] with L hL
    have hu : 1 ≤ a * L := by
      rw [← mul_inv_cancel₀ ha.ne', mul_comm a L, mul_comm a a⁻¹]
      exact mul_le_mul_of_nonneg_right hL ha.le
    refine (decoupledRobinMode_le_four_exp hD ((inv_pos.mpr ha).trans_le hL) hkappa hlam s
      ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩ hu).trans_eq ?_
    rw [show (if s = .left then L / 2 + r * L else L / 2 - r * L) = ρ * L by
      dsimp [ρ]; split_ifs <;> ring]

end RobinMode

/-! ### 2. Spectral Series Joint Splitting Probability, Factorization, and Marginalization -/

section SpectralSeries

/-- Spectral series expansion (`\label{eq:exp_in_basis}`, `\label{eq:gen_noint_sinh}`) for the
joint splitting probability with fully permeable Dirichlet boundaries. -/
def spectralDirichletJointSplit {𝕐 : Type*} (D L : ℝ) (lam : ℕ → ℝ) (v u : ℕ → 𝕐 → ℝ)
    (s : SplitSide) (y_exit : 𝕐) (x : ℝ) (y : 𝕐) : ℝ :=
  ∑' n : ℕ, v n y_exit * u n y * decoupledDirichletMode D L (lam n) s x

lemma spectralDirichletJointSplit_def {𝕐 : Type*} (D L : ℝ) (lam : ℕ → ℝ) (v u : ℕ → 𝕐 → ℝ) :
    spectralDirichletJointSplit D L lam v u = fun s y_exit x y ↦
      ∑' n : ℕ, v n y_exit * u n y * decoupledDirichletMode D L (lam n) s x := rfl

@[simp, grind =]
lemma spectralDirichletJointSplit_apply {𝕐 : Type*} (D L : ℝ) (lam : ℕ → ℝ) (v u : ℕ → 𝕐 → ℝ)
    (s : SplitSide) (y_exit : 𝕐) (x : ℝ) (y : 𝕐) :
    spectralDirichletJointSplit D L lam v u s y_exit x y =
      ∑' n : ℕ, v n y_exit * u n y * decoupledDirichletMode D L (lam n) s x := rfl

/-- Spectral series expansion (`\label{eq:exp_in_basis}`,
`\label{eq:joint_split_prob_semiperm_pair}`) for the joint splitting probability with a partially
permeable Robin boundary at `L / 2`. -/
def spectralRobinJointSplit {𝕐 : Type*} (D L kappa : ℝ) (lam : ℕ → ℝ) (v u : ℕ → 𝕐 → ℝ)
    (s : SplitSide) (y_exit : 𝕐) (x : ℝ) (y : 𝕐) : ℝ :=
  ∑' n : ℕ, v n y_exit * u n y * decoupledRobinMode D L kappa (lam n) s x

lemma spectralRobinJointSplit_def {𝕐 : Type*} (D L kappa : ℝ) (lam : ℕ → ℝ) (v u : ℕ → 𝕐 → ℝ) :
    spectralRobinJointSplit D L kappa lam v u = fun s y_exit x y ↦
      ∑' n : ℕ, v n y_exit * u n y * decoupledRobinMode D L kappa (lam n) s x := rfl

@[simp, grind =]
lemma spectralRobinJointSplit_apply {𝕐 : Type*} (D L kappa : ℝ) (lam : ℕ → ℝ) (v u : ℕ → 𝕐 → ℝ)
    (s : SplitSide) (y_exit : 𝕐) (x : ℝ) (y : 𝕐) :
    spectralRobinJointSplit D L kappa lam v u s y_exit x y =
      ∑' n : ℕ, v n y_exit * u n y * decoupledRobinMode D L kappa (lam n) s x := rfl

private lemma summable_spectralModeSeries {𝕐 : Type*} {mode : ℝ → SplitSide → ℝ → ℝ}
    {lam : ℕ → ℝ} {v u : ℕ → 𝕐 → ℝ} {s : SplitSide} {y_exit y : 𝕐} {x : ℝ} {M : ℕ → ℝ}
    (hbdd : ∀ r, |mode r s x| ≤ 1) (hM : ∀ n, |v n y_exit * u n y| ≤ M n) (hsum : Summable M) :
    Summable (fun n ↦ v n y_exit * u n y * mode (lam n) s x) :=
  hsum.of_norm_bounded fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hM n) (hbdd _) (abs_nonneg _) ((abs_nonneg _).trans (hM n))).trans_eq
      (mul_one _)

/-- Summability of `Papers.«arxiv-2508.07386».spectralDirichletJointSplit` under a summable
envelope. -/
theorem summable_spectralDirichletJointSplit {𝕐 : Type*} {D L : ℝ} (hD : 0 < D) (hL : 0 < L)
    (lam : ℕ → ℝ) {v u : ℕ → 𝕐 → ℝ} {s : SplitSide} {y_exit y : 𝕐} {x : ℝ}
    (hx : x ∈ Icc (-L / 2) (L / 2)) {M : ℕ → ℝ} (hM : ∀ n, |v n y_exit * u n y| ≤ M n)
    (hsum : Summable M) :
    Summable (fun n ↦ v n y_exit * u n y * decoupledDirichletMode D L (lam n) s x) :=
  summable_spectralModeSeries (fun r ↦ abs_decoupledDirichletMode_le_one hD hL r s hx) hM hsum

/-- Summability of `Papers.«arxiv-2508.07386».spectralRobinJointSplit` under a summable envelope. -/
theorem summable_spectralRobinJointSplit {𝕐 : Type*} {D L kappa : ℝ} (hD : 0 < D) (hL : 0 < L)
    (hkappa : 0 ≤ kappa) (lam : ℕ → ℝ) {v u : ℕ → 𝕐 → ℝ} {s : SplitSide} {y_exit y : 𝕐} {x : ℝ}
    (hx : x ∈ Icc (-L / 2) (L / 2)) {M : ℕ → ℝ} (hM : ∀ n, |v n y_exit * u n y| ≤ M n)
    (hsum : Summable M) :
    Summable (fun n ↦ v n y_exit * u n y * decoupledRobinMode D L kappa (lam n) s x) :=
  summable_spectralModeSeries (fun r ↦ abs_decoupledRobinMode_le_one hD hL hkappa r s hx) hM hsum

/-- Fully permeable limit `κ → ∞` of the spectral joint splitting series (`main.tex:266`). -/
theorem tendsto_spectralRobinJointSplit_dirichlet {𝕐 : Type*} {D L : ℝ} (hD : 0 < D) (hL : 0 < L)
    {lam : ℕ → ℝ} (hlam : ∀ n, 0 ≤ lam n) {v u : ℕ → 𝕐 → ℝ} (s : SplitSide) (y_exit : 𝕐)
    {x : ℝ} (hx : x ∈ Icc (-L / 2) (L / 2)) (y : 𝕐) {M : ℕ → ℝ}
    (hM : ∀ n, |v n y_exit * u n y| ≤ M n) (hsum : Summable M) :
    Tendsto (fun kappa ↦ spectralRobinJointSplit D L kappa lam v u s y_exit x y) atTop
      (𝓝 (spectralDirichletJointSplit D L lam v u s y_exit x y)) := by
  simp_rw [spectralRobinJointSplit_apply, spectralDirichletJointSplit_apply]
  refine tendsto_tsum_of_dominated_convergence hsum
    (fun n ↦ tendsto_const_nhds.mul (tendsto_decoupledRobinMode_dirichlet hD hL (hlam n) s x)) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with kappa hkappa n
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (hM n) (abs_decoupledRobinMode_le_one hD hL hkappa (lam n) s hx)
    (abs_nonneg _) ((abs_nonneg _).trans (hM n))).trans_eq (mul_one _)

/-- Vanishing-diffusivity factorization (`\label{eq:decoupled_factorisation}`): as `D → 0⁺` for
`x ∈ (-L / 2, L / 2)`, `spectralRobinJointSplit` converges to
`v 0 y_exit * decoupledRobinMode 1 L κ 0 s x`, independent of `y`. -/
theorem tendsto_spectralRobinJointSplit_zero_diffusivity {𝕐 : Type*} {L kappa : ℝ}
    (hL : 0 < L) (hkappa : 0 ≤ kappa) {lam : ℕ → ℝ} (hlam0 : lam 0 = 0)
    (hlam_pos : ∀ n, 0 < lam (n + 1)) {v u : ℕ → 𝕐 → ℝ} (hu0 : ∀ y, u 0 y = 1)
    (s : SplitSide) (y_exit : 𝕐) {x : ℝ} (hx : x ∈ Ioo (-L / 2) (L / 2)) (y : 𝕐)
    {M : ℕ → ℝ} (hM : ∀ n, |v n y_exit * u n y| ≤ M n) (hsum : Summable M) :
    Tendsto (fun D ↦ spectralRobinJointSplit D L kappa lam v u s y_exit x y) (𝓝[>] 0)
      (𝓝 (v 0 y_exit * decoupledRobinMode 1 L kappa 0 s x)) := by
  let g : ℕ → ℝ := fun n ↦ if n = 0 then v 0 y_exit * decoupledRobinMode 1 L kappa 0 s x else 0
  have hg_sum : ∑' n : ℕ, g n = v 0 y_exit * decoupledRobinMode 1 L kappa 0 s x := by
    rw [tsum_eq_single 0 (fun n hn ↦ by simp [g, hn])]; simp [g]
  rw [← hg_sum]; simp_rw [spectralRobinJointSplit_apply]
  refine tendsto_tsum_of_dominated_convergence hsum (fun n ↦ ?_) ?_
  · cases n with
    | zero =>
      simp only [g, ↓reduceIte, hlam0, hu0 y, mul_one,
        decoupledRobinMode_zero_indep_diffusivity (D₂ := 1)]
      exact tendsto_const_nhds
    | succ n =>
      simp only [g, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      simpa only [mul_zero] using
        (tendsto_decoupledRobinMode_zero_diffusivity hL hkappa (hlam_pos n) s hx).const_mul
          (v (n + 1) y_exit * u (n + 1) y)
  · filter_upwards [self_mem_nhdsWithin] with D hD n
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hM n) (abs_decoupledRobinMode_le_one (mem_Ioi.mp hD) hL hkappa (lam n) s
      ⟨hx.1.le, hx.2.le⟩) (abs_nonneg _) ((abs_nonneg _).trans (hM n))).trans_eq (mul_one _)

private lemma marginalSplit_spectralModeSeries {𝕐 : Type*} [MeasurableSpace 𝕐]
    {μY : Measure 𝕐} {mode : ℝ → SplitSide → ℝ → ℝ} {lam : ℕ → ℝ} (hlam0 : lam 0 = 0)
    {v u : ℕ → 𝕐 → ℝ} (hu0 : ∀ y, u 0 y = 1) {s : SplitSide} {x : ℝ} {y : 𝕐}
    (hbdd : ∀ n, |mode (lam n) s x| ≤ 1) (hv_int : ∀ n, Integrable (v n) μY)
    (hv_orth : ∀ n, ∫ y_exit, v n y_exit ∂μY = if n = 0 then 1 else 0)
    (hsum : Summable (fun n ↦ |u n y| * ∫ y_exit, |v n y_exit| ∂μY)) :
    marginalSplit μY (fun s y_exit x y ↦ ∑' n : ℕ, v n y_exit * u n y * mode (lam n) s x) s x y =
      mode 0 s x := by
  rw [marginalSplit_apply]
  have hF_int : ∀ n, Integrable (fun y_exit ↦ v n y_exit * u n y * mode (lam n) s x) μY :=
    fun n ↦ by simpa only [mul_assoc] using (hv_int n).mul_const (u n y * mode (lam n) s x)
  have hF_sum : Summable (fun n ↦ ∫ y_exit, ‖v n y_exit * u n y * mode (lam n) s x‖ ∂μY) := by
    refine hsum.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    rw [show (fun y_exit ↦ ‖v n y_exit * u n y * mode (lam n) s x‖) =
        fun y_exit ↦ |u n y| * |mode (lam n) s x| * |v n y_exit| from funext fun _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]; ring, integral_const_mul]
    calc |u n y| * |mode (lam n) s x| * ∫ y_exit, |v n y_exit| ∂μY
        ≤ |u n y| * 1 * ∫ y_exit, |v n y_exit| ∂μY := by gcongr; exact hbdd n
      _ = _ := by rw [mul_one]
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hterm : ∀ n, ∫ y_exit, v n y_exit * u n y * mode (lam n) s x ∂μY =
      if n = 0 then mode 0 s x else 0 := fun n ↦ by
    rw [show (fun y_exit ↦ v n y_exit * u n y * mode (lam n) s x) =
        fun y_exit ↦ v n y_exit * (u n y * mode (lam n) s x) from funext fun _ ↦ by ring,
      integral_mul_const, hv_orth n]
    cases n with | zero => simp [hlam0, hu0 y] | succ _ => simp
  simp_rw [hterm]; rw [tsum_eq_single 0 (fun n hn ↦ by simp [hn])]; simp

/-- Marginalization over `y_exit` (`main.tex:281`) for
`Papers.«arxiv-2508.07386».spectralRobinJointSplit`.
-/
theorem marginalSplit_spectralRobinJointSplit {𝕐 : Type*} [MeasurableSpace 𝕐]
    {μY : Measure 𝕐} {D L kappa : ℝ} (hD : 0 < D) (hL : 0 < L) (hkappa : 0 ≤ kappa)
    {lam : ℕ → ℝ} (hlam0 : lam 0 = 0) {v u : ℕ → 𝕐 → ℝ} (hu0 : ∀ y, u 0 y = 1)
    {s : SplitSide} {x : ℝ} (hx : x ∈ Icc (-L / 2) (L / 2)) {y : 𝕐}
    (hv_int : ∀ n, Integrable (v n) μY)
    (hv_orth : ∀ n, ∫ y_exit, v n y_exit ∂μY = if n = 0 then 1 else 0)
    (hsum : Summable (fun n ↦ |u n y| * ∫ y_exit, |v n y_exit| ∂μY)) :
    marginalSplit μY (spectralRobinJointSplit D L kappa lam v u) s x y =
      decoupledRobinMode D L kappa 0 s x := by
  simpa only [spectralRobinJointSplit_def] using marginalSplit_spectralModeSeries hlam0 hu0
    (fun n ↦ abs_decoupledRobinMode_le_one hD hL hkappa (lam n) s hx) hv_int hv_orth hsum

/-- Marginalization over `y_exit` for `Papers.«arxiv-2508.07386».spectralDirichletJointSplit`. -/
theorem marginalSplit_spectralDirichletJointSplit {𝕐 : Type*} [MeasurableSpace 𝕐]
    {μY : Measure 𝕐} {D L : ℝ} (hD : 0 < D) (hL : 0 < L) {lam : ℕ → ℝ} (hlam0 : lam 0 = 0)
    {v u : ℕ → 𝕐 → ℝ} (hu0 : ∀ y, u 0 y = 1) {s : SplitSide} {x : ℝ}
    (hx : x ∈ Icc (-L / 2) (L / 2)) {y : 𝕐} (hv_int : ∀ n, Integrable (v n) μY)
    (hv_orth : ∀ n, ∫ y_exit, v n y_exit ∂μY = if n = 0 then 1 else 0)
    (hsum : Summable (fun n ↦ |u n y| * ∫ y_exit, |v n y_exit| ∂μY)) :
    marginalSplit μY (spectralDirichletJointSplit D L lam v u) s x y =
      decoupledDirichletMode D L 0 s x := by
  simpa only [spectralDirichletJointSplit_def] using marginalSplit_spectralModeSeries hlam0 hu0
    (fun n ↦ abs_decoupledDirichletMode_le_one hD hL (lam n) s hx) hv_int hv_orth hsum

private lemma condSplitPrior_spectralModeSeries {𝕐 : Type*} [MeasurableSpace 𝕐]
    {μY μY0 : Measure 𝕐} {μX : Measure ℝ} [IsFiniteMeasure μX] [IsProbabilityMeasure μY0]
    {L : ℝ} {mode : ℝ → SplitSide → ℝ → ℝ} {lam : ℕ → ℝ} (hlam0 : lam 0 = 0)
    {v u : ℕ → 𝕐 → ℝ} (hu0 : ∀ y, u 0 y = 1) {s : SplitSide} {y_exit : 𝕐}
    (hmode_cont : ∀ n, Continuous (mode (lam n) s))
    (hmode_bdd : ∀ n, ∀ x ∈ Icc (-L / 2) (L / 2), |mode (lam n) s x| ≤ 1)
    (hμX_supp : ∀ᵐ x ∂μX, x ∈ Icc (-L / 2) (L / 2))
    (hu_int : ∀ n, Integrable (u n) μY0) (hu_orth : ∀ n, ∫ y, u n y ∂μY0 = if n = 0 then 1 else 0)
    (hv_int : ∀ n, Integrable (v n) μY) (hv_orth : ∀ n, ∫ y', v n y' ∂μY = if n = 0 then 1 else 0)
    (hsum_num : Summable (fun n ↦ |v n y_exit| * ∫ y, |u n y| ∂μY0))
    (hsum_marg : ∀ᵐ y ∂μY0, Summable (fun n ↦ |u n y| * ∫ y', |v n y'| ∂μY))
    (hne : (∫ x, mode 0 s x ∂μX) ≠ 0) :
    condSplitPrior μY (μX.prod μY0)
      (fun s y_exit x y ↦ ∑' n : ℕ, v n y_exit * u n y * mode (lam n) s x) s y_exit =
      v 0 y_exit := by
  rw [condSplitPrior_apply]
  have hm_int : ∀ n, Integrable (mode (lam n) s) μX := fun n ↦ Integrable.of_bound
    (hmode_cont n).aestronglyMeasurable 1
    (hμX_supp.mono fun x hx ↦ (Real.norm_eq_abs _).trans_le (hmode_bdd n x hx))
  have hF_int : ∀ n, Integrable (fun p : ℝ × 𝕐 ↦
      v n y_exit * u n p.2 * mode (lam n) s p.1) (μX.prod μY0) := fun n ↦
    ((hm_int n).smul_prod ((hu_int n).const_mul (v n y_exit))).congr
      (Eventually.of_forall fun p ↦ by simp [smul_eq_mul]; ring)
  have hF_sum : Summable (fun n ↦
      ∫ p : ℝ × 𝕐, ‖v n y_exit * u n p.2 * mode (lam n) s p.1‖ ∂(μX.prod μY0)) := by
    refine (hsum_num.mul_left (μX.real univ)).of_nonneg_of_le
      (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    rw [show (fun p : ℝ × 𝕐 ↦ ‖v n y_exit * u n p.2 * mode (lam n) s p.1‖) =
        fun p ↦ (fun x ↦ |mode (lam n) s x|) p.1 * (fun y ↦ |v n y_exit| * |u n y|) p.2 from
        funext fun p ↦ by rw [Real.norm_eq_abs, abs_mul, abs_mul]; ring,
      integral_prod_mul (fun x ↦ |mode (lam n) s x|) (fun y ↦ |v n y_exit| * |u n y|),
      integral_const_mul]
    have hX_le : ∫ x, |mode (lam n) s x| ∂μX ≤ μX.real univ := by
      simpa using integral_mono_ae (hm_int n).abs (integrable_const 1)
        (hμX_supp.mono fun x hx ↦ hmode_bdd n x hx)
    exact mul_le_mul_of_nonneg_right hX_le
      (mul_nonneg (abs_nonneg _) (integral_nonneg fun _ ↦ abs_nonneg _))
  have hnum : ∫ p : ℝ × 𝕐, ∑' n : ℕ, v n y_exit * u n p.2 * mode (lam n) s p.1 ∂(μX.prod μY0) =
      v 0 y_exit * ∫ x, mode 0 s x ∂μX := by
    rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum]
    have hterm : ∀ n, ∫ p : ℝ × 𝕐, v n y_exit * u n p.2 * mode (lam n) s p.1 ∂(μX.prod μY0) =
        if n = 0 then v 0 y_exit * ∫ x, mode 0 s x ∂μX else 0 := fun n ↦ by
      rw [show (fun p : ℝ × 𝕐 ↦ v n y_exit * u n p.2 * mode (lam n) s p.1) =
          fun p ↦ (fun x ↦ mode (lam n) s x) p.1 * (fun y ↦ v n y_exit * u n y) p.2 from
          funext fun _ ↦ by ring,
        integral_prod_mul (fun x ↦ mode (lam n) s x) (fun y ↦ v n y_exit * u n y),
        integral_const_mul, hu_orth n]
      cases n with | zero => simp [hlam0, mul_comm] | succ _ => simp
    simp_rw [hterm]; rw [tsum_eq_single 0 (fun n hn ↦ by simp [hn])]; simp
  have hmarg_ae : (fun p : ℝ × 𝕐 ↦ marginalSplit μY
      (fun s y_exit x y ↦ ∑' n : ℕ, v n y_exit * u n y * mode (lam n) s x) s p.1 p.2)
      =ᵐ[μX.prod μY0] fun p : ℝ × 𝕐 ↦ mode 0 s p.1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμX_supp,
      Measure.quasiMeasurePreserving_snd.ae hsum_marg] with p hx_mem hy_sum
    exact marginalSplit_spectralModeSeries hlam0 hu0 (fun n ↦ hmode_bdd n p.1 hx_mem)
      hv_int hv_orth hy_sum
  have hden : ∫ p : ℝ × 𝕐, marginalSplit μY
      (fun s y_exit x y ↦ ∑' n : ℕ, v n y_exit * u n y * mode (lam n) s x) s p.1 p.2
      ∂(μX.prod μY0) = ∫ x, mode 0 s x ∂μX := by
    rw [integral_congr_ae hmarg_ae]
    simpa [hlam0] using (integral_fun_fst (μ := μX) (ν := μY0) (mode 0 s))
  rw [hnum, hden, mul_div_cancel_right₀ _ hne]

/-- Stationary-prior factorization (`main.tex:278-279`): under `μ0 = μX.prod μY0` with `μY0`
stationary for `(u n)`, `condSplitPrior` collapses to `v 0 y_exit`. -/
theorem condSplitPrior_spectralRobinJointSplit {𝕐 : Type*} [MeasurableSpace 𝕐]
    {μY μY0 : Measure 𝕐} {μX : Measure ℝ} [IsFiniteMeasure μX] [IsProbabilityMeasure μY0]
    {D L kappa : ℝ} (hD : 0 < D) (hL : 0 < L) (hkappa : 0 ≤ kappa) {lam : ℕ → ℝ} (hlam0 : lam 0 = 0)
    {v u : ℕ → 𝕐 → ℝ} (hu0 : ∀ y, u 0 y = 1) (s : SplitSide) (y_exit : 𝕐)
    (hμX_supp : ∀ᵐ x ∂μX, x ∈ Icc (-L / 2) (L / 2)) (hu_int : ∀ n, Integrable (u n) μY0)
    (hu_orth : ∀ n, ∫ y, u n y ∂μY0 = if n = 0 then 1 else 0) (hv_int : ∀ n, Integrable (v n) μY)
    (hv_orth : ∀ n, ∫ y', v n y' ∂μY = if n = 0 then 1 else 0)
    (hsum_num : Summable (fun n ↦ |v n y_exit| * ∫ y, |u n y| ∂μY0))
    (hsum_marg : ∀ᵐ y ∂μY0, Summable (fun n ↦ |u n y| * ∫ y', |v n y'| ∂μY))
    (hne : (∫ x, decoupledRobinMode D L kappa 0 s x ∂μX) ≠ 0) :
    condSplitPrior μY (μX.prod μY0) (spectralRobinJointSplit D L kappa lam v u) s y_exit =
      v 0 y_exit := by
  simpa only [spectralRobinJointSplit_def] using condSplitPrior_spectralModeSeries hlam0 hu0
    (fun n ↦ (contDiff_decoupledRobinMode D L kappa (lam n) s).continuous)
    (fun n x hx ↦ abs_decoupledRobinMode_le_one hD hL hkappa (lam n) s hx)
    hμX_supp hu_int hu_orth hv_int hv_orth hsum_num hsum_marg hne

/-- Stationary-prior factorization under an interior probability prior `μX` on `(-L / 2, L / 2)`
whenever exit through side `s` is active (`s = .left ∨ 0 < κ`). -/
theorem condSplitPrior_spectralRobinJointSplit_of_ae_Ioo {𝕐 : Type*} [MeasurableSpace 𝕐]
    {μY μY0 : Measure 𝕐} {μX : Measure ℝ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY0]
    {D L kappa : ℝ} (hD : 0 < D) (hL : 0 < L) (hkappa : 0 ≤ kappa) {lam : ℕ → ℝ} (hlam0 : lam 0 = 0)
    {v u : ℕ → 𝕐 → ℝ} (hu0 : ∀ y, u 0 y = 1) (s : SplitSide) (hs : s = .left ∨ 0 < kappa)
    (y_exit : 𝕐) (hμX_supp : ∀ᵐ x ∂μX, x ∈ Ioo (-L / 2) (L / 2))
    (hu_int : ∀ n, Integrable (u n) μY0) (hu_orth : ∀ n, ∫ y, u n y ∂μY0 = if n = 0 then 1 else 0)
    (hv_int : ∀ n, Integrable (v n) μY) (hv_orth : ∀ n, ∫ y', v n y' ∂μY = if n = 0 then 1 else 0)
    (hsum_num : Summable (fun n ↦ |v n y_exit| * ∫ y, |u n y| ∂μY0))
    (hsum_marg : ∀ᵐ y ∂μY0, Summable (fun n ↦ |u n y| * ∫ y', |v n y'| ∂μY)) :
    condSplitPrior μY (μX.prod μY0) (spectralRobinJointSplit D L kappa lam v u) s y_exit =
      v 0 y_exit := by
  have hIcc : ∀ᵐ x ∂μX, x ∈ Icc (-L / 2) (L / 2) :=
    hμX_supp.mono fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩
  have hint : Integrable (fun x ↦ decoupledRobinMode D L kappa 0 s x) μX := Integrable.of_bound
    (contDiff_decoupledRobinMode D L kappa 0 s).continuous.aestronglyMeasurable 1 (hIcc.mono
      fun x hx ↦ (Real.norm_eq_abs _).trans_le (abs_decoupledRobinMode_le_one hD hL hkappa 0 s hx))
  have hpos_ae : ∀ᵐ x ∂μX, 0 < decoupledRobinMode D L kappa 0 s x :=
    hμX_supp.mono fun x hx ↦ by
      rw [decoupledRobinMode_zero]; have hden : 0 < 1 + kappa * L := by positivity
      cases s
      · exact div_pos (by nlinarith [hx.2]) hden
      · exact div_pos (mul_pos (hs.resolve_left (by simp)) (by linarith [hx.1])) hden
  have hae : Function.support (fun x ↦ decoupledRobinMode D L kappa 0 s x) =ᵐ[μX] univ :=
    hpos_ae.mono fun _ h ↦ iff_true_intro h.ne'
  have hsupp : μX (Function.support fun x ↦ decoupledRobinMode D L kappa 0 s x) ≠ 0 := by
    rw [measure_congr hae, measure_univ]; exact one_ne_zero
  have hpos := (integral_pos_iff_support_of_nonneg_ae (hpos_ae.mono fun _ h ↦ h.le) hint).mpr
    (pos_iff_ne_zero.mpr hsupp)
  exact condSplitPrior_spectralRobinJointSplit hD hL hkappa hlam0 hu0 s y_exit
    hIcc hu_int hu_orth hv_int hv_orth hsum_num hsum_marg hpos.ne'

/-- Stationary-prior factorization (`main.tex:278-279`) for
`Papers.«arxiv-2508.07386».spectralDirichletJointSplit`. -/
theorem condSplitPrior_spectralDirichletJointSplit {𝕐 : Type*} [MeasurableSpace 𝕐]
    {μY μY0 : Measure 𝕐} {μX : Measure ℝ} [IsFiniteMeasure μX] [IsProbabilityMeasure μY0]
    {D L : ℝ} (hD : 0 < D) (hL : 0 < L) {lam : ℕ → ℝ} (hlam0 : lam 0 = 0)
    {v u : ℕ → 𝕐 → ℝ} (hu0 : ∀ y, u 0 y = 1) (s : SplitSide) (y_exit : 𝕐)
    (hμX_supp : ∀ᵐ x ∂μX, x ∈ Icc (-L / 2) (L / 2)) (hu_int : ∀ n, Integrable (u n) μY0)
    (hu_orth : ∀ n, ∫ y, u n y ∂μY0 = if n = 0 then 1 else 0) (hv_int : ∀ n, Integrable (v n) μY)
    (hv_orth : ∀ n, ∫ y', v n y' ∂μY = if n = 0 then 1 else 0)
    (hsum_num : Summable (fun n ↦ |v n y_exit| * ∫ y, |u n y| ∂μY0))
    (hsum_marg : ∀ᵐ y ∂μY0, Summable (fun n ↦ |u n y| * ∫ y', |v n y'| ∂μY))
    (hne : (∫ x, decoupledDirichletMode D L 0 s x ∂μX) ≠ 0) :
    condSplitPrior μY (μX.prod μY0) (spectralDirichletJointSplit D L lam v u) s y_exit =
      v 0 y_exit := by
  simpa only [spectralDirichletJointSplit_def] using condSplitPrior_spectralModeSeries hlam0 hu0
    (fun n ↦ (contDiff_decoupledDirichletMode D L (lam n) s).continuous)
    (fun n x hx ↦ abs_decoupledDirichletMode_le_one hD hL (lam n) s hx)
    hμX_supp hu_int hu_orth hv_int hv_orth hsum_num hsum_marg hne

end SpectralSeries


/-! ### 4. Concrete Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete non-vacuity witness on a symmetric two-state `Bool` Markov-jump internal state
(`λ₀ = 0`, `λ₁ = 2`, `D = 2`, `L = 2`, `κ = 1`). -/
theorem exists_decoupledSpectral_witness :
    ∃ (lam : ℕ → ℝ) (v u : ℕ → Bool → ℝ) (μY0 : Measure Bool),
      IsProbabilityMeasure μY0 ∧
      IsRobinSplitBC (-1) 1 1 1 (fun s x ↦ decoupledRobinMode 2 2 1 2 s x) ∧
      IsDirichletSplitBC (-1) 1 1 (fun s x ↦ decoupledDirichletMode 2 2 2 s x) ∧
      Tendsto (fun l ↦ decoupledDirichletMode 2 2 l .left 0) (𝓝[>] 0) (𝓝 (1 / 2)) ∧
      spectralRobinJointSplit 2 2 1 lam v u .left true 0 true = 1 / 3 + Real.exp (-1) / 2 ∧
      spectralRobinJointSplit 2 2 1 lam v u .left true 0 false = 1 / 3 - Real.exp (-1) / 2 ∧
      Tendsto (fun D ↦ spectralRobinJointSplit D 2 1 lam v u .left true 0 true)
        (𝓝[>] 0) (𝓝 (1 / 3)) ∧
      marginalSplit Measure.count (spectralRobinJointSplit 2 2 1 lam v u) .left 0 true = 2 / 3 ∧
      condSplitPrior Measure.count ((Measure.dirac 0).prod μY0)
        (spectralRobinJointSplit 2 2 1 lam v u) .left true = 1 / 2 := by
  let lam : ℕ → ℝ | 0 => 0 | 1 => 2 | n + 2 => (n : ℝ) + 3
  let v : ℕ → Bool → ℝ | 0, _ => 1 / 2 | 1, y => if y then 1 / 2 else -(1 / 2) | _ + 2, _ => 0
  let u : ℕ → Bool → ℝ | 0, _ => 1 | 1, y => if y then 1 else -1 | _ + 2, _ => 0
  let μY0 : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.count
  have hprob : IsProbabilityMeasure μY0 := ⟨by
    simp only [μY0, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_bool, Nat.cast_ofNat, one_div]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  have hrob0 : decoupledRobinMode 2 2 1 0 .left 0 = 2 / 3 := by
    rw [decoupledRobinMode_zero]; norm_num
  have hrob2 : decoupledRobinMode 2 2 1 2 .left 0 = Real.exp (-1) := by
    rw [decoupledRobinMode_of_pos (by norm_num : (0 : ℝ) < 2)]
    have ha : Real.sqrt (2 / 2 : ℝ) = 1 := by norm_num
    dsimp only; rw [ha, show (1 : ℝ) * (2 / 2 - 0) = 1 by norm_num,
      show (1 : ℝ) * 2 = 2 by norm_num, one_mul, one_mul, one_mul, one_mul,
      Real.cosh_add_sinh, Real.cosh_add_sinh, ← Real.exp_sub]; norm_num
  have hsplit_eq (y : Bool) : spectralRobinJointSplit 2 2 1 lam v u .left true 0 y =
      1 / 3 + u 1 y * (Real.exp (-1) / 2) := by
    rw [spectralRobinJointSplit_apply, tsum_eq_sum (s := ({0, 1} : Finset ℕ)) (fun n hn ↦ by
      rcases n with _ | _ | n <;> simp_all [v, u])]
    simp only [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1), lam, v, hrob0, hrob2]
    dsimp [u]; ring
  have hv_int : ∀ n, Integrable (v n) Measure.count := fun _ ↦ Integrable.of_finite
  have hv_orth : ∀ n, ∫ y_exit, v n y_exit ∂Measure.count = if n = 0 then 1 else 0 := fun n ↦ by
    rw [integral_fintype (hv_int n)]; rcases n with _ | _ | n <;> simp [v]
  have hu_int : ∀ n, Integrable (u n) μY0 := fun _ ↦ Integrable.of_finite
  have hu_orth : ∀ n, ∫ y, u n y ∂μY0 = if n = 0 then 1 else 0 := fun n ↦ by
    rw [integral_fintype (hu_int n)]; rcases n with _ | _ | n <;> simp [μY0, u]
  have hsum_num : Summable (fun n ↦ |v n true| * ∫ y, |u n y| ∂μY0) :=
    summable_of_ne_finset_zero (s := {0, 1}) fun n hn ↦ by rcases n with _ | _ | n <;> simp_all [v]
  have hsum_marg : ∀ᵐ y ∂μY0, Summable (fun n ↦ |u n y| * ∫ y', |v n y'| ∂Measure.count) :=
    Eventually.of_forall fun y ↦ summable_of_ne_finset_zero (s := {0, 1}) fun n hn ↦ by
      rcases n with _ | _ | n <;> simp_all [u]
  refine ⟨lam, v, u, μY0, hprob, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using isRobinSplitBC_decoupledRobinMode (D := 2) (L := 2) (kappa := 1) (lam := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · simpa using isDirichletSplitBC_decoupledDirichletMode (D := 2) (L := 2) (lam := 2)
      (by norm_num) (by norm_num) (by norm_num)
  · simpa [decoupledDirichletMode_zero] using
      tendsto_decoupledDirichletMode_nhdsWithin_zero (D := 2) (L := 2)
        (by norm_num) (by norm_num) .left 0
  · rw [hsplit_eq true]; simp [u]
  · rw [hsplit_eq false]; simp [u]; ring
  · have hlim := tendsto_spectralRobinJointSplit_zero_diffusivity (L := 2) (kappa := 1)
      (lam := lam) (v := v) (u := u) (by norm_num) (by norm_num) rfl
      (fun n ↦ by cases n with | zero => norm_num [lam] | succ _ => dsimp [lam]; positivity)
      (fun _ ↦ rfl) .left true (x := 0) (by constructor <;> norm_num) true
      (M := fun n ↦ if n ≤ 1 then 1 else 0)
      (fun n ↦ by rcases n with _ | _ | n <;> simp [v, u] <;> norm_num)
      (summable_of_ne_finset_zero (s := ({0, 1} : Finset ℕ)) fun n hn ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        split_ifs with h <;> [omega; rfl])
    rwa [show v 0 true * decoupledRobinMode 1 2 1 0 .left 0 = 1 / 3 by
      rw [decoupledRobinMode_zero]; simp [v]; norm_num] at hlim
  · have hsum_t : Summable (fun n ↦ |u n true| * ∫ y', |v n y'| ∂Measure.count) :=
      summable_of_ne_finset_zero (s := {0, 1}) fun n hn ↦ by
        rcases n with _ | _ | n <;> simp_all [u]
    rw [marginalSplit_spectralRobinJointSplit (D := 2) (L := 2) (kappa := 1) (lam := lam)
      (v := v) (u := u) (by norm_num) (by norm_num) (by norm_num) rfl (fun _ ↦ rfl) (s := .left)
      (by constructor <;> norm_num) hv_int hv_orth hsum_t, hrob0]
  · have hsupp : ∀ᵐ x ∂(Measure.dirac (0 : ℝ)), x ∈ Ioo (-2 / 2 : ℝ) (2 / 2) := by simp
    rw [condSplitPrior_spectralRobinJointSplit_of_ae_Ioo (μY := Measure.count)
      (μY0 := μY0) (μX := Measure.dirac 0) (D := 2) (L := 2) (kappa := 1) (lam := lam)
      (v := v) (u := u) (by norm_num) (by norm_num) (by norm_num) rfl (fun _ ↦ rfl) .left
      (Or.inl rfl) true hsupp hu_int hu_orth hv_int hv_orth hsum_num hsum_marg]

end NonVacuityWitness


end Papers.arxiv_2508_07386

end
