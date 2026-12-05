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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# 1D Cooperative Elliptic Maximum Principles for Splitting-Probability Systems

This module establishes the 1D cooperative elliptic maximum principles used throughout
arXiv:2508.07386 (Sezik, Knight, Alston, Roberts, Bertrand, Pruessner, and Cocconi,
*Conditional splitting probabilities for hidden-state inference in drift-diffusive processes*)
to prove uniqueness of solutions to coupled stationary Kolmogorov backward equations
(`\label{eq:stat_kolm_back}`) under Dirichlet, partially permeable Robin, and $C^1$-glued
piecewise boundary conditions.

## Main declarations

* `Papers.«arxiv-2508.07386».eq_zero_of_cooperative_elliptic_robin`: uniqueness for coupled 1D
  cooperative elliptic systems with Dirichlet condition at `a` and Robin condition at `b`.
* `Papers.«arxiv-2508.07386».le_zero_of_cooperative_elliptic_dirichlet`,
  `Papers.«arxiv-2508.07386».nonneg_of_cooperative_elliptic_dirichlet`,
  `Papers.«arxiv-2508.07386».eq_zero_of_cooperative_elliptic_dirichlet`: subsolution,
  supersolution (nonnegativity), and uniqueness principles for coupled 1D cooperative elliptic
  systems with Dirichlet conditions at both `a` and `b`.
* `Papers.«arxiv-2508.07386».le_zero_of_cooperative_elliptic_piecewise_dirichlet`,
  `Papers.«arxiv-2508.07386».nonneg_of_cooperative_elliptic_piecewise_dirichlet`,
  `Papers.«arxiv-2508.07386».eq_zero_of_cooperative_elliptic_piecewise_dirichlet`: subsolution,
  supersolution (nonnegativity), and uniqueness principles for $C^1$-glued two-region piecewise
  cooperative elliptic systems with Dirichlet boundary conditions.

## Source correspondence

* Supports uniqueness of the stationary Kolmogorov backward equation (`\label{eq:stat_kolm_back}`)
  in Sections 2--4 (`\label{s:formalism}`, `\label{ss:rip_spoil}`, `\label{ss:RnT_split}`,
  `\label{ss:intermittent}`, `\label{ss:resetting}`) of
  `main.tex`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2508_07386

/-! ### 6. 1D Cooperative Elliptic Maximum Principle -/

section CooperativeEllipticUniqueness

private lemma hasDerivWithinAt_Iic_deriv_nonneg_of_max {f : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (hmax : ∀ x ∈ Icc a b, f x ≤ f b) (hd : HasDerivWithinAt f d (Iic b) b) : 0 ≤ d := by
  have hslope : Tendsto (slope f b) (𝓝[<] b) (𝓝 d) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono b fun x hx ↦ ⟨(mem_Iio.mp hx).le, (mem_Iio.mp hx).ne⟩)
  have hnonneg : ∀ᶠ x in 𝓝[<] b, 0 ≤ slope f b x := by
    filter_upwards [Ioo_mem_nhdsLT hab] with x hx
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax x ⟨hx.1.le, hx.2.le⟩))
      (sub_nonpos.mpr hx.2.le)
  exact ge_of_tendsto hslope hnonneg

private lemma deriv2_nonpos_of_maxOn_right {g g' : ℝ → ℝ} {c b g'' : ℝ} (hcb : c < b)
    (hmax : ∀ x ∈ Icc c b, g x ≤ g c) (hc0 : g' c = 0)
    (hg : ∀ x ∈ Ico c b, HasDerivAt g (g' x) x)
    (hg' : HasDerivWithinAt g' g'' (Ici c) c) : g'' ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hslope : Tendsto (slope g' c) (𝓝[>] c) (𝓝 g'') :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hg').mono_left
      (nhdsWithin_mono c fun x hx ↦ ⟨(mem_Ioi.mp hx).le, (mem_Ioi.mp hx).ne'⟩)
  have hpos_near : ∀ᶠ x in 𝓝[>] c, 0 < g' x := by
    filter_upwards [hslope.eventually (lt_mem_nhds hpos), self_mem_nhdsWithin] with x hx hxc
    have hxc' : 0 < x - c := sub_pos.mpr (mem_Ioi.mp hxc)
    rw [slope_def_field, hc0, sub_zero] at hx
    exact (lt_div_iff₀ hxc').mp hx |>.trans_le' (by positivity)
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := Metric.mem_nhdsWithin_iff.mp
    (Filter.inter_mem hpos_near (Ioo_mem_nhdsGT hcb))
  let t : ℝ := c + δ / 2
  have ht_mem : t ∈ Metric.ball c δ ∩ Ioi c := by
    refine ⟨?_, by simp only [mem_Ioi, t]; linarith⟩
    rw [Metric.mem_ball, Real.dist_eq, show t - c = δ / 2 by dsimp [t]; ring,
      abs_of_pos (half_pos hδ_pos)]
    linarith
  have htb : t ∈ Ioo c b := (hδ_prop ht_mem).2
  have hcont : ContinuousOn g (Icc c t) := fun x hx ↦
    (hg x ⟨hx.1, hx.2.trans_lt htb.2⟩).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Ioo c t, HasDerivAt g (g' x) x := fun x hx ↦
    hg x ⟨hx.1.le, hx.2.trans htb.2⟩
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope g g' (by dsimp [t]; linarith) hcont hdiff
  have hξ_ball : ξ ∈ Metric.ball c δ ∩ Ioi c := by
    refine ⟨?_, hξ_mem.1⟩
    have hξ_lt : ξ < c + δ := hξ_mem.2.trans (by dsimp [t]; linarith)
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hξ_mem.1)]
    linarith
  have hg'_pos : 0 < g' ξ := (hδ_prop hξ_ball).1
  have hgt : g c < g t := by
    have htc_pos : 0 < t - c := by dsimp [t]; linarith
    have hmul : 0 < g' ξ * (t - c) := mul_pos hg'_pos htc_pos
    rw [hξ_eq, div_mul_cancel₀ _ htc_pos.ne'] at hmul
    linarith
  exact absurd (hmax t ⟨htb.1.le, htb.2.le⟩) (not_le.mpr hgt)

private lemma deriv_eq_zero_and_deriv2_nonpos_of_interior_max {f : ℝ → ℝ} {a b x₁ : ℝ}
    (hx₁ : x₁ ∈ Ioo a b) (hmax : ∀ x ∈ Icc a b, f x ≤ f x₁)
    (hf₁ : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x) (hf₂ : DifferentiableAt ℝ (deriv f) x₁) :
    deriv f x₁ = 0 ∧ deriv (deriv f) x₁ ≤ 0 := by
  have hloc : IsLocalMax f x₁ :=
    Filter.eventually_of_mem (Icc_mem_nhds hx₁.1 hx₁.2) fun x hx ↦ hmax x hx
  have hd0 : deriv f x₁ = 0 := hloc.hasDerivAt_eq_zero (hf₁ x₁ hx₁).hasDerivAt
  refine ⟨hd0, ?_⟩
  exact deriv2_nonpos_of_maxOn_right hx₁.2 (fun x hx ↦ hmax x ⟨hx₁.1.le.trans hx.1, hx.2⟩)
    hd0 (fun x hx ↦ (hf₁ x ⟨hx₁.1.trans_le hx.1, hx.2⟩).hasDerivAt)
    hf₂.hasDerivAt.hasDerivWithinAt

private lemma cooperative_exists_pos_max {S : Type*} [Finite S]
    {a b : ℝ} (hab : a < b) {u : ℝ → S → ℝ}
    (hu_cont : ∀ y, ContinuousOn (fun x ↦ u x y) (Icc a b))
    (hpos : ∃ x ∈ Icc a b, ∃ y, 0 < u x y) :
    ∃ (x₀ : ℝ) (y₀ : S), x₀ ∈ Icc a b ∧ 0 < u x₀ y₀ ∧
      ∀ x ∈ Icc a b, ∀ y : S, u x y ≤ u x₀ y₀ := by
  classical
  have := Fintype.ofFinite S
  obtain ⟨x_pos, hx_pos, y_pos, h_pos_val⟩ := hpos
  have hS_ne : (Finset.univ : Finset S).Nonempty := ⟨y_pos, Finset.mem_univ y_pos⟩
  have hmax_y : ∀ y : S, ∃ xm ∈ Icc a b, ∀ x ∈ Icc a b, u x y ≤ u xm y := fun y ↦
    isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab.le⟩ (hu_cont y)
  choose xm hxm_mem hxm_max using hmax_y
  obtain ⟨y₀, _, hy₀_max⟩ :=
    Finset.exists_max_image Finset.univ (fun y ↦ u (xm y) y) hS_ne
  refine ⟨xm y₀, y₀, hxm_mem y₀, ?_, fun x hx y ↦
    (hxm_max y x hx).trans (hy₀_max y (Finset.mem_univ y))⟩
  exact h_pos_val.trans_le ((hxm_max y_pos x_pos hx_pos).trans (hy₀_max y_pos (Finset.mem_univ _)))

private lemma cooperative_quad_gamma_pos {D : ℝ} (hD : 0 < D) (B Q0 : ℝ) :
    0 < ((|B| + 1) / D + max Q0 0 + 1) ∧
      0 < D * ((|B| + 1) / D + max Q0 0 + 1) ^ 2 -
        |B| * ((|B| + 1) / D + max Q0 0 + 1) - max Q0 0 := by
  set γ : ℝ := (|B| + 1) / D + max Q0 0 + 1
  have hγ_pos : 0 < γ := by positivity
  have h1 : (|B| + 1) / D ≤ γ := by
    have hnn : 0 ≤ max Q0 0 + 1 := by positivity
    dsimp [γ]; linarith
  have h2 : max Q0 0 + 1 ≤ γ := by
    have hnn : 0 ≤ (|B| + 1) / D := by positivity
    dsimp [γ]; linarith
  have hDγ : 1 ≤ D * γ - |B| := by
    have hmul : |B| + 1 ≤ D * γ := by rwa [div_le_iff₀ hD, mul_comm] at h1
    linarith
  have hprod : 1 * (max Q0 0 + 1) ≤ (D * γ - |B|) * γ :=
    mul_le_mul hDγ h2 (by positivity) (by positivity)
  have hsq : max Q0 0 + 1 ≤ D * γ ^ 2 - |B| * γ := by
    calc max Q0 0 + 1 = 1 * (max Q0 0 + 1) := (one_mul _).symm
      _ ≤ (D * γ - |B|) * γ := hprod
      _ = D * γ ^ 2 - |B| * γ := by ring
  exact ⟨hγ_pos, by linarith⟩

private lemma cooperative_diag_nonpos {S : Type*} [Fintype S] (Q : Matrix S S ℝ) (y₀ : S)
    (hQ_off : ∀ y y', y ≠ y' → 0 ≤ Q y y') (hQ_row : ∀ y, ∑ y', Q y y' ≤ 0) :
    Q y₀ y₀ ≤ 0 := by
  classical
  have hsum_erase : Q y₀ y₀ + ∑ y' ∈ Finset.univ.erase y₀, Q y₀ y' = ∑ y', Q y₀ y' :=
    Finset.add_sum_erase Finset.univ (fun y' ↦ Q y₀ y') (Finset.mem_univ y₀)
  have hoff_nn : 0 ≤ ∑ y' ∈ Finset.univ.erase y₀, Q y₀ y' :=
    Finset.sum_nonneg fun y' hy' ↦ hQ_off y₀ y' (Finset.ne_of_mem_erase hy').symm
  linarith [hQ_row y₀]

private lemma cooperative_offdiag_gap_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (y₀ : S) (M : ℝ) (ux : S → ℝ) (hM_pos : 0 ≤ M) (hux : ∀ y', ux y' ≤ M)
    (hQ_off : ∀ y y', y ≠ y' → 0 ≤ Q y y') (hQ_row : ∀ y, ∑ y', Q y y' ≤ 0) :
    0 ≤ -Q y₀ y₀ * M - ∑ y' ∈ Finset.univ.erase y₀, Q y₀ y' * ux y' := by
  have hsum_row : ∑ y' ∈ Finset.univ.erase y₀, Q y₀ y' ≤ -Q y₀ y₀ := by
    have h1 := Finset.add_sum_erase Finset.univ (fun y' ↦ Q y₀ y') (Finset.mem_univ y₀)
    linarith [hQ_row y₀]
  have hdiff_nn : 0 ≤ ∑ y' ∈ Finset.univ.erase y₀, Q y₀ y' * (M - ux y') :=
    Finset.sum_nonneg fun y' hy' ↦
      mul_nonneg (hQ_off y₀ y' (Finset.ne_of_mem_erase hy').symm) (sub_nonneg.mpr (hux y'))
  have hexp : ∑ y' ∈ Finset.univ.erase y₀, Q y₀ y' * (M - ux y') =
      (∑ y' ∈ Finset.univ.erase y₀, Q y₀ y') * M -
        ∑ y' ∈ Finset.univ.erase y₀, Q y₀ y' * ux y' := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hM_mul : (∑ y' ∈ Finset.univ.erase y₀, Q y₀ y') * M ≤ -Q y₀ y₀ * M :=
    mul_le_mul_of_nonneg_right hsum_row hM_pos
  have h1 := hdiff_nn
  rw [hexp] at h1
  linarith

private lemma cooperative_upper_le_zero {S : Type*} [Fintype S] {a b D κ : ℝ}
    (hab : a < b) (hD : 0 < D) (hκ : 0 ≤ κ)
    {u : ℝ → S → ℝ} {d_b : S → ℝ} {b_drift : ℝ → S → ℝ} {Q : ℝ → Matrix S S ℝ}
    (hu_cont : ∀ y, ContinuousOn (fun x ↦ u x y) (Icc a b))
    (hu_diff₁ : ∀ y, ∀ x ∈ Ioo a b, DifferentiableAt ℝ (fun z ↦ u z y) x)
    (hu_diff₂ : ∀ y, ∀ x ∈ Ioo a b, DifferentiableAt ℝ (deriv (fun z ↦ u z y)) x)
    (hu_deriv_b : ∀ y, HasDerivWithinAt (fun z ↦ u z y) (d_b y) (Iic b) b)
    (hQ_off : ∀ x ∈ Ioo a b, ∀ y y', y ≠ y' → 0 ≤ Q x y y')
    (hQ_row : ∀ x ∈ Ioo a b, ∀ y, ∑ y', Q x y y' ≤ 0)
    (hb_bdd : ∃ B : ℝ, ∀ x ∈ Ioo a b, ∀ y, |b_drift x y| ≤ B)
    (hQ_bdd : ∃ Q0 : ℝ, ∀ x ∈ Ioo a b, ∀ y, -(Q x y y) ≤ Q0)
    (hODE : ∀ x ∈ Ioo a b, ∀ y,
      D * deriv (deriv (fun z ↦ u z y)) x + b_drift x y * deriv (fun z ↦ u z y) x +
        ∑ y', Q x y y' * u x y' = 0)
    (hbc_a : ∀ y, u a y = 0) (hbc_b : ∀ y, d_b y + κ * u b y = 0) :
    ∀ x ∈ Icc a b, ∀ y, u x y ≤ 0 := by
  classical
  by_cases hS : IsEmpty S
  · intro _ _ y; exact hS.elim y
  by_contra hpos
  push Not at hpos
  obtain ⟨x₀, y₀, hx₀_mem, hM_pos, hM_max⟩ := cooperative_exists_pos_max hab hu_cont hpos
  let M : ℝ := u x₀ y₀
  obtain ⟨B, hB⟩ := hb_bdd
  obtain ⟨Q0, hQ0⟩ := hQ_bdd
  let γ : ℝ := (|B| + 1) / D + max Q0 0 + 1
  obtain ⟨hγ_pos, hγ_quad⟩ := cooperative_quad_gamma_pos hD B Q0
  let ψ : ℝ → ℝ := fun x ↦ Real.exp (γ * (b - x)) - 1
  have hψ_nonneg : ∀ x ∈ Icc a b, 0 ≤ ψ x := fun x hx ↦ by
    dsimp [ψ]; linarith [Real.one_le_exp (mul_nonneg hγ_pos.le (sub_nonneg.mpr hx.2))]
  have hψ_b : ψ b = 0 := by simp [ψ]
  have hψ_deriv : ∀ x, HasDerivAt ψ (-γ * Real.exp (γ * (b - x))) x := fun x ↦ by
    have hlin : HasDerivAt (fun z ↦ γ * (b - z)) (-γ) x := by
      simpa using ((hasDerivAt_const x b).sub (hasDerivAt_id x)).const_mul γ
    exact ((hlin.exp).sub_const 1).congr_deriv (by ring)
  have hψ'_deriv : ∀ x, HasDerivAt (fun z ↦ -γ * Real.exp (γ * (b - z)))
      (γ ^ 2 * Real.exp (γ * (b - x))) x := fun x ↦ by
    have hlin : HasDerivAt (fun z ↦ γ * (b - z)) (-γ) x := by
      simpa using ((hasDerivAt_const x b).sub (hasDerivAt_id x)).const_mul γ
    exact ((hlin.exp).const_mul (-γ)).congr_deriv (by ring)
  let ε : ℝ := M / (2 * (ψ a + 1))
  have hψa_nn : 0 ≤ ψ a := hψ_nonneg a (left_mem_Icc.mpr hab.le)
  have hε_pos : 0 < ε := div_pos hM_pos (by linarith)
  let w : ℝ → ℝ := fun x ↦ u x y₀ - M + ε * ψ x
  have hw_cont : ContinuousOn w (Icc a b) :=
    ((hu_cont y₀).sub continuousOn_const).add (continuousOn_const.mul
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).sub
        continuous_const).continuousOn)
  obtain ⟨x₁, hx₁_mem, hx₁_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab.le⟩ hw_cont
  have hw_a : w a < 0 := by
    have hε_le : ε * ψ a ≤ M / 2 := by
      rw [show ε * ψ a = (M / 2) * (ψ a / (ψ a + 1)) by dsimp [ε]; ring]
      have hfrac : ψ a / (ψ a + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      nlinarith
    have hua : u a y₀ = 0 := hbc_a y₀
    dsimp [w]; linarith
  have hw_x₀ : 0 ≤ w x₀ := by dsimp [w]; nlinarith [hψ_nonneg x₀ hx₀_mem]
  have hw_x₁_nn : 0 ≤ w x₁ := hw_x₀.trans (hx₁_max hx₀_mem)
  have hx₁_ne_a : x₁ ≠ a := by
    rintro rfl
    linarith
  have hx₁_gt_a : a < x₁ := lt_of_le_of_ne hx₁_mem.1 hx₁_ne_a.symm
  have hx₁_ne_b : x₁ ≠ b := by
    intro hxb
    subst hxb
    have hub_eq : u x₁ y₀ = M := by
      have h1 : 0 ≤ u x₁ y₀ - M := by
        have := hw_x₁_nn; dsimp [w] at this; rw [hψ_b] at this; linarith
      linarith [hM_max x₁ hx₁_mem y₀]
    have hwd : HasDerivWithinAt w (d_b y₀ + ε * (-γ * Real.exp (γ * (x₁ - x₁)))) (Iic x₁) x₁ := by
      have h1 := (hu_deriv_b y₀).sub_const M
      have h2 := ((hψ_deriv x₁).const_mul ε).hasDerivWithinAt (s := Iic x₁)
      exact h1.add h2
    have h0le := hasDerivWithinAt_Iic_deriv_nonneg_of_max hab hx₁_max hwd
    have hdb : d_b y₀ = -κ * M := by
      have hbc0 := hbc_b y₀
      rw [hub_eq] at hbc0
      linarith
    have hexp0 : Real.exp (γ * (x₁ - x₁)) = 1 := by simp
    have hκM : 0 ≤ κ * M := mul_nonneg hκ hM_pos.le
    rw [hdb, hexp0] at h0le
    nlinarith
  have hx₁_Ioo : x₁ ∈ Ioo a b := ⟨hx₁_gt_a, lt_of_le_of_ne hx₁_mem.2 hx₁_ne_b⟩
  have hw_diff₁ : ∀ x ∈ Ioo a b, DifferentiableAt ℝ w x := fun x hx ↦
    ((hu_diff₁ y₀ x hx).sub_const M).add ((hψ_deriv x).differentiableAt.const_mul ε)
  have hw_deriv_eq : ∀ x ∈ Ioo a b,
      deriv w x = deriv (fun z ↦ u z y₀) x + ε * (-γ * Real.exp (γ * (b - x))) := fun x hx ↦ by
    have hd := ((hu_diff₁ y₀ x hx).hasDerivAt.sub_const M).add
      ((hψ_deriv x).const_mul ε)
    exact hd.deriv
  have hwev : deriv w =ᶠ[𝓝 x₁] fun x ↦
      deriv (fun z ↦ u z y₀) x + ε * (-γ * Real.exp (γ * (b - x))) := by
    filter_upwards [Ioo_mem_nhds hx₁_Ioo.1 hx₁_Ioo.2] with x hx
    exact hw_deriv_eq x hx
  have hw_diff₂ : DifferentiableAt ℝ (deriv w) x₁ := by
    rw [hwev.differentiableAt_iff]
    exact (hu_diff₂ y₀ x₁ hx₁_Ioo).add ((hψ'_deriv x₁).differentiableAt.const_mul ε)
  obtain ⟨hw1, hw2⟩ := deriv_eq_zero_and_deriv2_nonpos_of_interior_max hx₁_Ioo hx₁_max
    hw_diff₁ hw_diff₂
  have hw2_eq : deriv (deriv w) x₁ =
      deriv (deriv (fun z ↦ u z y₀)) x₁ + ε * (γ ^ 2 * Real.exp (γ * (b - x₁))) := by
    rw [hwev.deriv_eq]
    exact ((hu_diff₂ y₀ x₁ hx₁_Ioo).hasDerivAt.add ((hψ'_deriv x₁).const_mul ε)).deriv
  have hw1_eq : deriv w x₁ =
      deriv (fun z ↦ u z y₀) x₁ + ε * (-γ * Real.exp (γ * (b - x₁))) :=
    hw_deriv_eq x₁ hx₁_Ioo
  have hQ_diag_nonpos : Q x₁ y₀ y₀ ≤ 0 :=
    cooperative_diag_nonpos (Q x₁) y₀ (hQ_off x₁ hx₁_Ioo) (hQ_row x₁ hx₁_Ioo)
  have hLHS_nonpos :
      D * deriv (deriv w) x₁ + b_drift x₁ y₀ * deriv w x₁ + Q x₁ y₀ y₀ * w x₁ ≤ 0 := by
    rw [hw1, mul_zero, add_zero]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hD.le hw2)
      (mul_nonpos_of_nonpos_of_nonneg hQ_diag_nonpos hw_x₁_nn)
  have h_sum_split :
      ∑ y', Q x₁ y₀ y' * u x₁ y' =
        Q x₁ y₀ y₀ * u x₁ y₀ + ∑ y' ∈ Finset.univ.erase y₀, Q x₁ y₀ y' * u x₁ y' :=
    (Finset.add_sum_erase Finset.univ (fun y' ↦ Q x₁ y₀ y' * u x₁ y') (Finset.mem_univ y₀)).symm
  have hcoop_nn :
      0 ≤ -Q x₁ y₀ y₀ * M - ∑ y' ∈ Finset.univ.erase y₀, Q x₁ y₀ y' * u x₁ y' :=
    cooperative_offdiag_gap_nonneg (Q x₁) y₀ M (u x₁) hM_pos.le
      (hM_max x₁ ⟨hx₁_Ioo.1.le, hx₁_Ioo.2.le⟩) (hQ_off x₁ hx₁_Ioo) (hQ_row x₁ hx₁_Ioo)
  have hψ_op_pos :
      0 < D * (γ ^ 2 * Real.exp (γ * (b - x₁))) +
        b_drift x₁ y₀ * (-γ * Real.exp (γ * (b - x₁))) + Q x₁ y₀ y₀ * ψ x₁ := by
    have hB_le : -|B| ≤ b_drift x₁ y₀ := by
      have := (abs_le.mp (hB x₁ hx₁_Ioo y₀)).1
      linarith [le_abs_self B]
    have hB_ge : b_drift x₁ y₀ ≤ |B| :=
      (le_abs_self _).trans ((hB x₁ hx₁_Ioo y₀).trans (le_abs_self B))
    have hQ_ge : -max Q0 0 ≤ Q x₁ y₀ y₀ := by
      linarith [hQ0 x₁ hx₁_Ioo y₀, le_max_left Q0 0]
    have hexp_pos : 0 < Real.exp (γ * (b - x₁)) := Real.exp_pos _
    have h_rew :
        D * (γ ^ 2 * Real.exp (γ * (b - x₁))) +
            b_drift x₁ y₀ * (-γ * Real.exp (γ * (b - x₁))) + Q x₁ y₀ y₀ * ψ x₁ =
          (D * γ ^ 2 - b_drift x₁ y₀ * γ + Q x₁ y₀ y₀) * Real.exp (γ * (b - x₁)) -
            Q x₁ y₀ y₀ := by
      dsimp [ψ]; ring
    rw [h_rew]
    have hcoef : D * γ ^ 2 - |B| * γ - max Q0 0 ≤ D * γ ^ 2 - b_drift x₁ y₀ * γ + Q x₁ y₀ y₀ := by
      nlinarith
    have h1 : 0 < (D * γ ^ 2 - b_drift x₁ y₀ * γ + Q x₁ y₀ y₀) * Real.exp (γ * (b - x₁)) :=
      mul_pos (lt_of_lt_of_le hγ_quad hcoef) hexp_pos
    linarith
  have hODE_x₁ := hODE x₁ hx₁_Ioo y₀
  rw [h_sum_split] at hODE_x₁
  have hLHS_eq :
      D * deriv (deriv w) x₁ + b_drift x₁ y₀ * deriv w x₁ + Q x₁ y₀ y₀ * w x₁ =
        (D * deriv (deriv (fun z ↦ u z y₀)) x₁ + b_drift x₁ y₀ * deriv (fun z ↦ u z y₀) x₁ +
            (Q x₁ y₀ y₀ * u x₁ y₀ + ∑ y' ∈ Finset.univ.erase y₀, Q x₁ y₀ y' * u x₁ y')) +
          (-Q x₁ y₀ y₀ * M - ∑ y' ∈ Finset.univ.erase y₀, Q x₁ y₀ y' * u x₁ y') +
          ε * (D * (γ ^ 2 * Real.exp (γ * (b - x₁))) +
            b_drift x₁ y₀ * (-γ * Real.exp (γ * (b - x₁))) + Q x₁ y₀ y₀ * ψ x₁) := by
    rw [hw2_eq, hw1_eq]
    dsimp [w]
    ring
  rw [hODE_x₁, zero_add] at hLHS_eq
  linarith [mul_pos hε_pos hψ_op_pos]

/-- **1D cooperative elliptic maximum principle with Robin boundary condition**: any solution of
`D u''(x, y) + b(x, y) u'(x, y) + (Q(x) u(x))_y = 0` on `(a, b)` for a cooperative off-diagonal
nonnegative matrix `Q(x)` with row sums `≤ 0`, vanishing at `a` and satisfying
`u'(b, y) + κ u(b, y) = 0` (`κ ≥ 0`), vanishes identically on `[a, b]`. -/
theorem eq_zero_of_cooperative_elliptic_robin {S : Type*} [Fintype S] {a b D κ : ℝ}
    (hab : a < b) (hD : 0 < D) (hκ : 0 ≤ κ)
    {u : ℝ → S → ℝ} {d_b : S → ℝ} {b_drift : ℝ → S → ℝ} {Q : ℝ → Matrix S S ℝ}
    (hu_cont : ∀ y, ContinuousOn (fun x ↦ u x y) (Icc a b))
    (hu_diff₁ : ∀ y, ∀ x ∈ Ioo a b, DifferentiableAt ℝ (fun z ↦ u z y) x)
    (hu_diff₂ : ∀ y, ∀ x ∈ Ioo a b, DifferentiableAt ℝ (deriv (fun z ↦ u z y)) x)
    (hu_deriv_b : ∀ y, HasDerivWithinAt (fun z ↦ u z y) (d_b y) (Iic b) b)
    (hQ_off : ∀ x ∈ Ioo a b, ∀ y y', y ≠ y' → 0 ≤ Q x y y')
    (hQ_row : ∀ x ∈ Ioo a b, ∀ y, ∑ y', Q x y y' ≤ 0)
    (hb_bdd : ∃ B : ℝ, ∀ x ∈ Ioo a b, ∀ y, |b_drift x y| ≤ B)
    (hQ_bdd : ∃ Q0 : ℝ, ∀ x ∈ Ioo a b, ∀ y, -(Q x y y) ≤ Q0)
    (hODE : ∀ x ∈ Ioo a b, ∀ y,
      D * deriv (deriv (fun z ↦ u z y)) x + b_drift x y * deriv (fun z ↦ u z y) x +
        ∑ y', Q x y y' * u x y' = 0)
    (hbc_a : ∀ y, u a y = 0) (hbc_b : ∀ y, d_b y + κ * u b y = 0) :
    ∀ x ∈ Icc a b, ∀ y, u x y = 0 := by
  have hle := cooperative_upper_le_zero hab hD hκ hu_cont hu_diff₁ hu_diff₂ hu_deriv_b
    hQ_off hQ_row hb_bdd hQ_bdd hODE hbc_a hbc_b
  have hneg_cont : ∀ y, ContinuousOn (fun x ↦ -u x y) (Icc a b) := fun y ↦ (hu_cont y).neg
  have hneg_diff₁ : ∀ y, ∀ x ∈ Ioo a b, DifferentiableAt ℝ (fun z ↦ -u z y) x := fun y x hx ↦
    (hu_diff₁ y x hx).neg
  have hneg_deriv_eq : ∀ y, deriv (fun z ↦ -u z y) = fun z ↦ -deriv (fun z ↦ u z y) z := fun y ↦
    funext fun z ↦ deriv.neg
  have hneg_diff₂ : ∀ y, ∀ x ∈ Ioo a b, DifferentiableAt ℝ (deriv (fun z ↦ -u z y)) x := by
    intro y x hx
    rw [hneg_deriv_eq y]
    exact (hu_diff₂ y x hx).neg
  have hneg_deriv_b : ∀ y, HasDerivWithinAt (fun z ↦ -u z y) (-d_b y) (Iic b) b := fun y ↦
    (hu_deriv_b y).neg
  have hneg_ODE : ∀ x ∈ Ioo a b, ∀ y,
      D * deriv (deriv (fun z ↦ -u z y)) x + b_drift x y * deriv (fun z ↦ -u z y) x +
        ∑ y', Q x y y' * (-u x y') = 0 := by
    intro x hx y
    rw [hneg_deriv_eq y]
    have hd2 : deriv (fun z ↦ -deriv (fun z ↦ u z y) z) x = -deriv (deriv (fun z ↦ u z y)) x :=
      deriv.neg
    rw [hd2]
    have h0 := hODE x hx y
    simp only [mul_neg, Finset.sum_neg_distrib]
    linarith
  have hge := cooperative_upper_le_zero hab hD hκ hneg_cont hneg_diff₁ hneg_diff₂ hneg_deriv_b
    hQ_off hQ_row hb_bdd hQ_bdd hneg_ODE (fun y ↦ by simp [hbc_a y])
    (fun y ↦ by linarith [hbc_b y])
  intro x hx y
  linarith [hle x hx y, hge x hx y]

/-- **1D cooperative elliptic subsolution maximum principle with Dirichlet boundary conditions**:
any subsolution of `D u''(x, y) + b(x, y) u'(x, y) + (Q(x) u(x))_y ≥ 0` on `(a, b)` that is
nonpositive at both endpoints `a` and `b` satisfies `u(x, y) ≤ 0` on `[a, b]`. -/
theorem le_zero_of_cooperative_elliptic_dirichlet {S : Type*} [Fintype S] {a b D : ℝ}
    (hab : a < b) (hD : 0 < D)
    {u : ℝ → S → ℝ} {b_drift : ℝ → S → ℝ} {Q : ℝ → Matrix S S ℝ}
    (hu_cont : ∀ y, ContinuousOn (fun x ↦ u x y) (Icc a b))
    (hu_diff₁ : ∀ y, ∀ x ∈ Ioo a b, DifferentiableAt ℝ (fun z ↦ u z y) x)
    (hu_diff₂ : ∀ y, ∀ x ∈ Ioo a b, DifferentiableAt ℝ (deriv (fun z ↦ u z y)) x)
    (hQ_off : ∀ x ∈ Ioo a b, ∀ y y', y ≠ y' → 0 ≤ Q x y y')
    (hQ_row : ∀ x ∈ Ioo a b, ∀ y, ∑ y', Q x y y' ≤ 0)
    (hb_bdd : ∃ B : ℝ, ∀ x ∈ Ioo a b, ∀ y, |b_drift x y| ≤ B)
    (hQ_bdd : ∃ Q0 : ℝ, ∀ x ∈ Ioo a b, ∀ y, -(Q x y y) ≤ Q0)
    (hODE : ∀ x ∈ Ioo a b, ∀ y,
      0 ≤ D * deriv (deriv (fun z ↦ u z y)) x + b_drift x y * deriv (fun z ↦ u z y) x +
        ∑ y', Q x y y' * u x y')
    (hbc_a : ∀ y, u a y ≤ 0) (hbc_b : ∀ y, u b y ≤ 0) :
    ∀ x ∈ Icc a b, ∀ y, u x y ≤ 0 := by
  classical
  by_cases hS : IsEmpty S
  · intro _ _ y; exact hS.elim y
  by_contra hpos
  push Not at hpos
  obtain ⟨x₀, y₀, hx₀_mem, hM_pos, hM_max⟩ := cooperative_exists_pos_max hab hu_cont hpos
  let M : ℝ := u x₀ y₀
  obtain ⟨B, hB⟩ := hb_bdd
  obtain ⟨Q0, hQ0⟩ := hQ_bdd
  let γ : ℝ := (|B| + 1) / D + max Q0 0 + 1
  obtain ⟨hγ_pos, hγ_quad⟩ := cooperative_quad_gamma_pos hD B Q0
  let ψ : ℝ → ℝ := fun x ↦ Real.exp (γ * (x - a)) - 1
  have hψ_nonneg : ∀ x ∈ Icc a b, 0 ≤ ψ x := fun x hx ↦ by
    dsimp [ψ]; linarith [Real.one_le_exp (mul_nonneg hγ_pos.le (sub_nonneg.mpr hx.1))]
  have hψ_a : ψ a = 0 := by simp [ψ]
  have hψ_deriv : ∀ x, HasDerivAt ψ (γ * Real.exp (γ * (x - a))) x := fun x ↦ by
    have hlin : HasDerivAt (fun z ↦ γ * (z - a)) γ x := by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul γ
    exact ((hlin.exp).sub_const 1).congr_deriv (by ring)
  have hψ'_deriv : ∀ x, HasDerivAt (fun z ↦ γ * Real.exp (γ * (z - a)))
      (γ ^ 2 * Real.exp (γ * (x - a))) x := fun x ↦ by
    have hlin : HasDerivAt (fun z ↦ γ * (z - a)) γ x := by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul γ
    exact ((hlin.exp).const_mul γ).congr_deriv (by ring)
  let ε : ℝ := M / (2 * (ψ b + 1))
  have hψb_nn : 0 ≤ ψ b := hψ_nonneg b (right_mem_Icc.mpr hab.le)
  have hε_pos : 0 < ε := div_pos hM_pos (by linarith)
  let w : ℝ → ℝ := fun x ↦ u x y₀ - M + ε * ψ x
  have hw_cont : ContinuousOn w (Icc a b) :=
    ((hu_cont y₀).sub continuousOn_const).add (continuousOn_const.mul
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).sub
        continuous_const).continuousOn)
  obtain ⟨x₁, hx₁_mem, hx₁_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab.le⟩ hw_cont
  have hw_a : w a < 0 := by dsimp [w]; rw [hψ_a]; linarith [hbc_a y₀]
  have hw_b : w b < 0 := by
    have hε_le : ε * ψ b ≤ M / 2 := by
      rw [show ε * ψ b = (M / 2) * (ψ b / (ψ b + 1)) by dsimp [ε]; ring]
      have hfrac : ψ b / (ψ b + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      nlinarith
    dsimp [w]; linarith [hbc_b y₀]
  have hw_x₀ : 0 ≤ w x₀ := by dsimp [w]; nlinarith [hψ_nonneg x₀ hx₀_mem]
  have hw_x₁_nn : 0 ≤ w x₁ := hw_x₀.trans (hx₁_max hx₀_mem)
  have hx₁_Ioo : x₁ ∈ Ioo a b := ⟨lt_of_le_of_ne hx₁_mem.1 (by rintro rfl; linarith),
    lt_of_le_of_ne hx₁_mem.2 (by rintro rfl; linarith)⟩
  have hw_diff₁ : ∀ x ∈ Ioo a b, DifferentiableAt ℝ w x := fun x hx ↦
    ((hu_diff₁ y₀ x hx).sub_const M).add ((hψ_deriv x).differentiableAt.const_mul ε)
  have hw_deriv_eq : ∀ x ∈ Ioo a b,
      deriv w x = deriv (fun z ↦ u z y₀) x + ε * (γ * Real.exp (γ * (x - a))) := fun x hx ↦
    (((hu_diff₁ y₀ x hx).hasDerivAt.sub_const M).add ((hψ_deriv x).const_mul ε)).deriv
  have hwev : deriv w =ᶠ[𝓝 x₁] fun x ↦
      deriv (fun z ↦ u z y₀) x + ε * (γ * Real.exp (γ * (x - a))) := by
    filter_upwards [Ioo_mem_nhds hx₁_Ioo.1 hx₁_Ioo.2] with x hx
    exact hw_deriv_eq x hx
  have hw_diff₂ : DifferentiableAt ℝ (deriv w) x₁ := by
    rw [hwev.differentiableAt_iff]
    exact (hu_diff₂ y₀ x₁ hx₁_Ioo).add ((hψ'_deriv x₁).differentiableAt.const_mul ε)
  obtain ⟨hw1, hw2⟩ := deriv_eq_zero_and_deriv2_nonpos_of_interior_max hx₁_Ioo hx₁_max
    hw_diff₁ hw_diff₂
  have hw2_eq : deriv (deriv w) x₁ =
      deriv (deriv (fun z ↦ u z y₀)) x₁ + ε * (γ ^ 2 * Real.exp (γ * (x₁ - a))) := by
    rw [hwev.deriv_eq]
    exact ((hu_diff₂ y₀ x₁ hx₁_Ioo).hasDerivAt.add ((hψ'_deriv x₁).const_mul ε)).deriv
  have hw1_eq : deriv w x₁ =
      deriv (fun z ↦ u z y₀) x₁ + ε * (γ * Real.exp (γ * (x₁ - a))) :=
    hw_deriv_eq x₁ hx₁_Ioo
  have hQ_diag_nonpos : Q x₁ y₀ y₀ ≤ 0 :=
    cooperative_diag_nonpos (Q x₁) y₀ (hQ_off x₁ hx₁_Ioo) (hQ_row x₁ hx₁_Ioo)
  have hLHS_nonpos :
      D * deriv (deriv w) x₁ + b_drift x₁ y₀ * deriv w x₁ + Q x₁ y₀ y₀ * w x₁ ≤ 0 := by
    rw [hw1, mul_zero, add_zero]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hD.le hw2)
      (mul_nonpos_of_nonpos_of_nonneg hQ_diag_nonpos hw_x₁_nn)
  have h_sum_split :
      ∑ y', Q x₁ y₀ y' * u x₁ y' =
        Q x₁ y₀ y₀ * u x₁ y₀ + ∑ y' ∈ Finset.univ.erase y₀, Q x₁ y₀ y' * u x₁ y' :=
    (Finset.add_sum_erase Finset.univ (fun y' ↦ Q x₁ y₀ y' * u x₁ y') (Finset.mem_univ y₀)).symm
  have hcoop_nn :
      0 ≤ -Q x₁ y₀ y₀ * M - ∑ y' ∈ Finset.univ.erase y₀, Q x₁ y₀ y' * u x₁ y' :=
    cooperative_offdiag_gap_nonneg (Q x₁) y₀ M (u x₁) hM_pos.le
      (hM_max x₁ ⟨hx₁_Ioo.1.le, hx₁_Ioo.2.le⟩) (hQ_off x₁ hx₁_Ioo) (hQ_row x₁ hx₁_Ioo)
  have hψ_op_pos :
      0 < D * (γ ^ 2 * Real.exp (γ * (x₁ - a))) +
        b_drift x₁ y₀ * (γ * Real.exp (γ * (x₁ - a))) + Q x₁ y₀ y₀ * ψ x₁ := by
    have hB_le : -|B| ≤ b_drift x₁ y₀ := by
      have := (abs_le.mp (hB x₁ hx₁_Ioo y₀)).1
      linarith [le_abs_self B]
    have hQ_ge : -max Q0 0 ≤ Q x₁ y₀ y₀ := by
      linarith [hQ0 x₁ hx₁_Ioo y₀, le_max_left Q0 0]
    have hexp_pos : 0 < Real.exp (γ * (x₁ - a)) := Real.exp_pos _
    have h_rew :
        D * (γ ^ 2 * Real.exp (γ * (x₁ - a))) +
            b_drift x₁ y₀ * (γ * Real.exp (γ * (x₁ - a))) + Q x₁ y₀ y₀ * ψ x₁ =
          (D * γ ^ 2 + b_drift x₁ y₀ * γ + Q x₁ y₀ y₀) * Real.exp (γ * (x₁ - a)) -
            Q x₁ y₀ y₀ := by
      dsimp [ψ]; ring
    rw [h_rew]
    have hcoef : D * γ ^ 2 - |B| * γ - max Q0 0 ≤ D * γ ^ 2 + b_drift x₁ y₀ * γ + Q x₁ y₀ y₀ := by
      nlinarith
    have h1 : 0 < (D * γ ^ 2 + b_drift x₁ y₀ * γ + Q x₁ y₀ y₀) * Real.exp (γ * (x₁ - a)) :=
      mul_pos (lt_of_lt_of_le hγ_quad hcoef) hexp_pos
    linarith
  have hODE_x₁ := hODE x₁ hx₁_Ioo y₀
  rw [h_sum_split] at hODE_x₁
  have hLHS_eq :
      D * deriv (deriv w) x₁ + b_drift x₁ y₀ * deriv w x₁ + Q x₁ y₀ y₀ * w x₁ =
        (D * deriv (deriv (fun z ↦ u z y₀)) x₁ + b_drift x₁ y₀ * deriv (fun z ↦ u z y₀) x₁ +
            (Q x₁ y₀ y₀ * u x₁ y₀ + ∑ y' ∈ Finset.univ.erase y₀, Q x₁ y₀ y' * u x₁ y')) +
          (-Q x₁ y₀ y₀ * M - ∑ y' ∈ Finset.univ.erase y₀, Q x₁ y₀ y' * u x₁ y') +
          ε * (D * (γ ^ 2 * Real.exp (γ * (x₁ - a))) +
            b_drift x₁ y₀ * (γ * Real.exp (γ * (x₁ - a))) + Q x₁ y₀ y₀ * ψ x₁) := by
    rw [hw2_eq, hw1_eq]
    dsimp [w]
    ring
  linarith [mul_pos hε_pos hψ_op_pos]

/-- **1D cooperative elliptic supersolution (nonnegativity) maximum principle with Dirichlet
boundary conditions**: any supersolution of
`D u''(x, y) + b(x, y) u'(x, y) + (Q(x) u(x))_y ≤ 0` on `(a, b)` that is nonnegative at both
endpoints `a` and `b` satisfies `0 ≤ u(x, y)` on `[a, b]`. -/
theorem nonneg_of_cooperative_elliptic_dirichlet {S : Type*} [Fintype S] {a b D : ℝ}
    (hab : a < b) (hD : 0 < D)
    {u : ℝ → S → ℝ} {b_drift : ℝ → S → ℝ} {Q : ℝ → Matrix S S ℝ}
    (hu_cont : ∀ y, ContinuousOn (fun x ↦ u x y) (Icc a b))
    (hu_diff₁ : ∀ y, ∀ x ∈ Ioo a b, DifferentiableAt ℝ (fun z ↦ u z y) x)
    (hu_diff₂ : ∀ y, ∀ x ∈ Ioo a b, DifferentiableAt ℝ (deriv (fun z ↦ u z y)) x)
    (hQ_off : ∀ x ∈ Ioo a b, ∀ y y', y ≠ y' → 0 ≤ Q x y y')
    (hQ_row : ∀ x ∈ Ioo a b, ∀ y, ∑ y', Q x y y' ≤ 0)
    (hb_bdd : ∃ B : ℝ, ∀ x ∈ Ioo a b, ∀ y, |b_drift x y| ≤ B)
    (hQ_bdd : ∃ Q0 : ℝ, ∀ x ∈ Ioo a b, ∀ y, -(Q x y y) ≤ Q0)
    (hODE : ∀ x ∈ Ioo a b, ∀ y,
      D * deriv (deriv (fun z ↦ u z y)) x + b_drift x y * deriv (fun z ↦ u z y) x +
        ∑ y', Q x y y' * u x y' ≤ 0)
    (hbc_a : ∀ y, 0 ≤ u a y) (hbc_b : ∀ y, 0 ≤ u b y) :
    ∀ x ∈ Icc a b, ∀ y, 0 ≤ u x y := by
  have hneg_deriv_eq : ∀ y, deriv (fun z ↦ -u z y) = fun z ↦ -deriv (fun z ↦ u z y) z := fun y ↦
    funext fun z ↦ deriv.neg
  have hle := le_zero_of_cooperative_elliptic_dirichlet (u := fun x y ↦ -u x y) hab hD
    (fun y ↦ (hu_cont y).neg)
    (fun y x hx ↦ (hu_diff₁ y x hx).neg)
    (fun y x hx ↦ by rw [hneg_deriv_eq y]; exact (hu_diff₂ y x hx).neg)
    hQ_off hQ_row hb_bdd hQ_bdd
    (fun x hx y ↦ by
      rw [hneg_deriv_eq y, show deriv (fun z ↦ -deriv (fun z ↦ u z y) z) x =
        -deriv (deriv (fun z ↦ u z y)) x from deriv.neg]
      have h0 := hODE x hx y
      simp only [mul_neg, Finset.sum_neg_distrib]
      linarith)
    (fun y ↦ neg_nonpos.mpr (hbc_a y))
    (fun y ↦ neg_nonpos.mpr (hbc_b y))
  intro x hx y
  linarith [hle x hx y]

/-- **1D cooperative elliptic maximum principle with Dirichlet boundary conditions**: any solution
of `D u''(x, y) + b(x, y) u'(x, y) + (Q(x) u(x))_y = 0` on `(a, b)` vanishing at both endpoints
`a` and `b` vanishes identically on `[a, b]`. -/
theorem eq_zero_of_cooperative_elliptic_dirichlet {S : Type*} [Fintype S] {a b D : ℝ}
    (hab : a < b) (hD : 0 < D)
    {u : ℝ → S → ℝ} {b_drift : ℝ → S → ℝ} {Q : ℝ → Matrix S S ℝ}
    (hu_cont : ∀ y, ContinuousOn (fun x ↦ u x y) (Icc a b))
    (hu_diff₁ : ∀ y, ∀ x ∈ Ioo a b, DifferentiableAt ℝ (fun z ↦ u z y) x)
    (hu_diff₂ : ∀ y, ∀ x ∈ Ioo a b, DifferentiableAt ℝ (deriv (fun z ↦ u z y)) x)
    (hQ_off : ∀ x ∈ Ioo a b, ∀ y y', y ≠ y' → 0 ≤ Q x y y')
    (hQ_row : ∀ x ∈ Ioo a b, ∀ y, ∑ y', Q x y y' ≤ 0)
    (hb_bdd : ∃ B : ℝ, ∀ x ∈ Ioo a b, ∀ y, |b_drift x y| ≤ B)
    (hQ_bdd : ∃ Q0 : ℝ, ∀ x ∈ Ioo a b, ∀ y, -(Q x y y) ≤ Q0)
    (hODE : ∀ x ∈ Ioo a b, ∀ y,
      D * deriv (deriv (fun z ↦ u z y)) x + b_drift x y * deriv (fun z ↦ u z y) x +
        ∑ y', Q x y y' * u x y' = 0)
    (hbc_a : ∀ y, u a y = 0) (hbc_b : ∀ y, u b y = 0) :
    ∀ x ∈ Icc a b, ∀ y, u x y = 0 := by
  have hle := le_zero_of_cooperative_elliptic_dirichlet hab hD hu_cont hu_diff₁ hu_diff₂ hQ_off
    hQ_row hb_bdd hQ_bdd (fun x hx y ↦ (hODE x hx y).ge) (fun y ↦ (hbc_a y).le)
    (fun y ↦ (hbc_b y).le)
  have hge := nonneg_of_cooperative_elliptic_dirichlet hab hD hu_cont hu_diff₁ hu_diff₂ hQ_off
    hQ_row hb_bdd hQ_bdd (fun x hx y ↦ (hODE x hx y).le) (fun y ↦ (hbc_a y).ge)
    (fun y ↦ (hbc_b y).ge)
  intro x hx y
  exact le_antisymm (hle x hx y) (hge x hx y)

/-- **Piecewise $C^1$-glued 1D cooperative elliptic subsolution maximum principle**: two $C^2$
branches `u₁` on `[a, c]` and `u₂` on `[c, b]` satisfying cooperative elliptic inequalities
`0 ≤ L u₁` on `(a, c)` and `0 ≤ L u₂` on `[c, b]`, glued continuously and in first derivative at
`c` and nonpositive at `a` and `b`, satisfy `u₁ ≤ 0` on `[a, c]` and `u₂ ≤ 0` on `[c, b]`. -/
theorem le_zero_of_cooperative_elliptic_piecewise_dirichlet {S : Type*} [Fintype S]
    {a c b D : ℝ} (hac : a < c) (hcb : c < b) (hD : 0 < D)
    {u₁ u₂ : ℝ → S → ℝ} {b₁ b₂ : S → ℝ} {Q : Matrix S S ℝ}
    (hu₁ : ∀ y, ContDiff ℝ 2 (fun x ↦ u₁ x y))
    (hu₂ : ∀ y, ContDiff ℝ 2 (fun x ↦ u₂ x y))
    (hQ_off : ∀ y y', y ≠ y' → 0 ≤ Q y y')
    (hQ_row : ∀ y, ∑ y', Q y y' ≤ 0)
    (hODE₁ : ∀ x ∈ Ioo a c, ∀ y,
      0 ≤ D * deriv (deriv (fun z ↦ u₁ z y)) x + b₁ y * deriv (fun z ↦ u₁ z y) x +
        ∑ y', Q y y' * u₁ x y')
    (hODE₂ : ∀ x ∈ Icc c b, ∀ y,
      0 ≤ D * deriv (deriv (fun z ↦ u₂ z y)) x + b₂ y * deriv (fun z ↦ u₂ z y) x +
        ∑ y', Q y y' * u₂ x y')
    (hglue_val : ∀ y, u₁ c y = u₂ c y)
    (hglue_deriv : ∀ y, deriv (fun z ↦ u₁ z y) c = deriv (fun z ↦ u₂ z y) c)
    (hbc_a : ∀ y, u₁ a y ≤ 0) (hbc_b : ∀ y, u₂ b y ≤ 0) :
    (∀ x ∈ Icc a c, ∀ y, u₁ x y ≤ 0) ∧ (∀ x ∈ Icc c b, ∀ y, u₂ x y ≤ 0) := by
  classical
  let u : ℝ → S → ℝ := fun x y ↦ if x ≤ c then u₁ x y else u₂ x y
  have hab : a < b := hac.trans hcb
  have hu_eq₁ : ∀ x ∈ Icc a c, ∀ y, u x y = u₁ x y := fun x hx y ↦ by simp [u, hx.2]
  have hu_eq₂ : ∀ x ∈ Icc c b, ∀ y, u x y = u₂ x y := fun x hx y ↦ by
    rcases eq_or_lt_of_le hx.1 with rfl | hlt
    · simp [u, hglue_val y]
    · simp [u, not_le.mpr hlt]
  have hu_cont : ∀ y, ContinuousOn (fun x ↦ u x y) (Icc a b) := fun y ↦ by
    have hc1 : ContinuousOn (fun x ↦ u₁ x y) (Icc a c) := (hu₁ y).continuous.continuousOn
    have hc2 : ContinuousOn (fun x ↦ u₂ x y) (Icc c b) := (hu₂ y).continuous.continuousOn
    have hsub : Icc a b = Icc a c ∪ Icc c b := (Icc_union_Icc_eq_Icc hac.le hcb.le).symm
    rw [hsub]
    exact ContinuousOn.union_of_isClosed (hc1.congr fun x hx ↦ hu_eq₁ x hx y)
      (hc2.congr fun x hx ↦ hu_eq₂ x hx y) isClosed_Icc isClosed_Icc
  have hu_hasDerivAt : ∀ y x, HasDerivAt (fun z ↦ u z y)
      (if x ≤ c then deriv (fun z ↦ u₁ z y) x else deriv (fun z ↦ u₂ z y) x) x := by
    intro y x
    rcases lt_trichotomy x c with hlt | rfl | hgt
    · have hev : (fun z ↦ u z y) =ᶠ[𝓝 x] fun z ↦ u₁ z y := by
        filter_upwards [Iio_mem_nhds hlt] with z hz
        simp [u, (mem_Iio.mp hz).le]
      simp only [hlt.le, ↓reduceIte]
      exact ((hu₁ y).differentiable (by decide) x).hasDerivAt.congr_of_eventuallyEq hev
    · have hleft : HasDerivWithinAt (fun z ↦ u z y) (deriv (fun z ↦ u₁ z y) x) (Iic x) x := by
        refine ((hu₁ y).differentiable (by decide) x).hasDerivAt.hasDerivWithinAt.congr ?_ ?_
        · intro z hz; simp [u, mem_Iic.mp hz]
        · simp [u]
      have hright : HasDerivWithinAt (fun z ↦ u z y) (deriv (fun z ↦ u₁ z y) x) (Ici x) x := by
        rw [hglue_deriv y]
        refine ((hu₂ y).differentiable (by decide) x).hasDerivAt.hasDerivWithinAt.congr ?_ ?_
        · intro z hz
          rcases eq_or_lt_of_le (mem_Ici.mp hz) with rfl | hzlt
          · simp [u, hglue_val y]
          · simp [u, not_le.mpr hzlt]
        · simp [u, hglue_val y]
      simp only [le_refl, ↓reduceIte]
      simpa [Iic_union_Ici] using hleft.union hright
    · have hev : (fun z ↦ u z y) =ᶠ[𝓝 x] fun z ↦ u₂ z y := by
        filter_upwards [Ioi_mem_nhds hgt] with z hz
        simp [u, not_le.mpr (mem_Ioi.mp hz)]
      simp only [not_le.mpr hgt, ↓reduceIte]
      exact ((hu₂ y).differentiable (by decide) x).hasDerivAt.congr_of_eventuallyEq hev
  by_cases hS : IsEmpty S
  · exact ⟨fun _ _ y ↦ hS.elim y, fun _ _ y ↦ hS.elim y⟩
  suffices hmain : ∀ x ∈ Icc a b, ∀ y, u x y ≤ 0 by
    exact ⟨fun x hx y ↦ by simpa [hu_eq₁ x hx y] using hmain x ⟨hx.1, hx.2.trans hcb.le⟩ y,
      fun x hx y ↦ by simpa [hu_eq₂ x hx y] using hmain x ⟨hac.le.trans hx.1, hx.2⟩ y⟩
  by_contra hpos
  push Not at hpos
  obtain ⟨x₀, y₀, hx₀_mem, hM_pos, hM_max⟩ := cooperative_exists_pos_max hab hu_cont hpos
  let M : ℝ := u x₀ y₀
  let B : ℝ := max |b₁ y₀| |b₂ y₀|
  let Q0 : ℝ := max (-(Q y₀ y₀)) 0
  let γ : ℝ := (|B| + 1) / D + max Q0 0 + 1
  obtain ⟨hγ_pos, hγ_quad_abs⟩ := cooperative_quad_gamma_pos hD B Q0
  have hγ_quad : 0 < D * γ ^ 2 - B * γ - Q0 := by
    have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (le_max_left _ _)
    have hQ00 : 0 ≤ Q0 := le_max_right _ _
    have h1 : |B| = B := abs_of_nonneg hB0
    have h2 : max Q0 0 = Q0 := max_eq_left hQ00
    have hq' : 0 < D * ((B + 1) / D + Q0 + 1) ^ 2 - B * ((B + 1) / D + Q0 + 1) - Q0 := by
      simpa [h1, h2] using hγ_quad_abs
    simpa [γ, h1, h2] using hq'
  let ψ : ℝ → ℝ := fun x ↦ Real.exp (γ * (x - a)) - 1
  have hψ_nonneg : ∀ x ∈ Icc a b, 0 ≤ ψ x := fun x hx ↦ by
    dsimp [ψ]; linarith [Real.one_le_exp (mul_nonneg hγ_pos.le (sub_nonneg.mpr hx.1))]
  have hψ_a : ψ a = 0 := by simp [ψ]
  have hψ_deriv : ∀ x, HasDerivAt ψ (γ * Real.exp (γ * (x - a))) x := fun x ↦ by
    have hlin : HasDerivAt (fun z ↦ γ * (z - a)) γ x := by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul γ
    exact ((hlin.exp).sub_const 1).congr_deriv (by ring)
  have hψ'_deriv : ∀ x, HasDerivAt (fun z ↦ γ * Real.exp (γ * (z - a)))
      (γ ^ 2 * Real.exp (γ * (x - a))) x := fun x ↦ by
    have hlin : HasDerivAt (fun z ↦ γ * (z - a)) γ x := by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul γ
    exact ((hlin.exp).const_mul γ).congr_deriv (by ring)
  let ε : ℝ := M / (2 * (ψ b + 1))
  have hψb_nn : 0 ≤ ψ b := hψ_nonneg b (right_mem_Icc.mpr hab.le)
  have hε_pos : 0 < ε := div_pos hM_pos (by linarith)
  let w : ℝ → ℝ := fun x ↦ u x y₀ - M + ε * ψ x
  have hw_cont : ContinuousOn w (Icc a b) :=
    ((hu_cont y₀).sub continuousOn_const).add (continuousOn_const.mul
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).sub
        continuous_const).continuousOn)
  obtain ⟨x₁, hx₁_mem, hx₁_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab.le⟩ hw_cont
  have hw_a : w a < 0 := by
    have hua : u a y₀ ≤ 0 := by
      rw [hu_eq₁ a (left_mem_Icc.mpr hac.le) y₀]; exact hbc_a y₀
    dsimp [w]; rw [hψ_a]; linarith
  have hw_b : w b < 0 := by
    have hε_le : ε * ψ b ≤ M / 2 := by
      rw [show ε * ψ b = (M / 2) * (ψ b / (ψ b + 1)) by dsimp [ε]; ring]
      have hfrac : ψ b / (ψ b + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      nlinarith
    have hub : u b y₀ ≤ 0 := by
      rw [hu_eq₂ b (right_mem_Icc.mpr hcb.le) y₀]; exact hbc_b y₀
    dsimp [w]; linarith
  have hw_x₀ : 0 ≤ w x₀ := by dsimp [w]; nlinarith [hψ_nonneg x₀ hx₀_mem]
  have hw_x₁_nn : 0 ≤ w x₁ := hw_x₀.trans (hx₁_max hx₀_mem)
  have hx₁_Ioo : x₁ ∈ Ioo a b := ⟨lt_of_le_of_ne hx₁_mem.1 (by rintro rfl; linarith),
    lt_of_le_of_ne hx₁_mem.2 (by rintro rfl; linarith)⟩
  have hw_deriv_x₁ : HasDerivAt w
      ((if x₁ ≤ c then deriv (fun z ↦ u₁ z y₀) x₁ else deriv (fun z ↦ u₂ z y₀) x₁) +
        ε * (γ * Real.exp (γ * (x₁ - a)))) x₁ :=
    ((hu_hasDerivAt y₀ x₁).sub_const M).add ((hψ_deriv x₁).const_mul ε)
  have hw_loc : IsLocalMax w x₁ :=
    Filter.eventually_of_mem (Icc_mem_nhds hx₁_Ioo.1 hx₁_Ioo.2) fun x hx ↦ hx₁_max hx
  have hw1 : (if x₁ ≤ c then deriv (fun z ↦ u₁ z y₀) x₁ else deriv (fun z ↦ u₂ z y₀) x₁) +
      ε * (γ * Real.exp (γ * (x₁ - a))) = 0 :=
    hw_loc.hasDerivAt_eq_zero hw_deriv_x₁
  have hQ_diag_nonpos : Q y₀ y₀ ≤ 0 := cooperative_diag_nonpos Q y₀ hQ_off hQ_row
  have hcoop_nn :
      0 ≤ -Q y₀ y₀ * M - ∑ y' ∈ Finset.univ.erase y₀, Q y₀ y' * u x₁ y' :=
    cooperative_offdiag_gap_nonneg Q y₀ M (u x₁) hM_pos.le (hM_max x₁ hx₁_mem) hQ_off hQ_row
  have hψ_op_pos : ∀ bk : ℝ, |bk| ≤ B →
      0 < D * (γ ^ 2 * Real.exp (γ * (x₁ - a))) +
        bk * (γ * Real.exp (γ * (x₁ - a))) + Q y₀ y₀ * ψ x₁ := by
    intro bk hbk
    have hbk_le : -B ≤ bk := by linarith [(abs_le.mp hbk).1]
    have hQ_ge : -Q0 ≤ Q y₀ y₀ := by linarith [le_max_left (-(Q y₀ y₀)) 0]
    have hexp_pos : 0 < Real.exp (γ * (x₁ - a)) := Real.exp_pos _
    have h_rew :
        D * (γ ^ 2 * Real.exp (γ * (x₁ - a))) +
            bk * (γ * Real.exp (γ * (x₁ - a))) + Q y₀ y₀ * ψ x₁ =
          (D * γ ^ 2 + bk * γ + Q y₀ y₀) * Real.exp (γ * (x₁ - a)) - Q y₀ y₀ := by
      dsimp [ψ]; ring
    rw [h_rew]
    have hcoef : D * γ ^ 2 - B * γ - Q0 ≤ D * γ ^ 2 + bk * γ + Q y₀ y₀ := by nlinarith
    linarith [mul_pos (lt_of_lt_of_le hγ_quad hcoef) hexp_pos]
  rcases lt_or_ge x₁ c with hlt | hge
  · have hx₁_Ioo1 : x₁ ∈ Ioo a c := ⟨hx₁_Ioo.1, hlt⟩
    let w₁ : ℝ → ℝ := fun x ↦ u₁ x y₀ - M + ε * ψ x
    have hw₁_max : ∀ x ∈ Icc a c, w₁ x ≤ w₁ x₁ := fun x hx ↦ by
      have h1 := hx₁_max ⟨hx.1, hx.2.trans hcb.le⟩
      simpa [w₁, w, hu_eq₁ x hx y₀, hu_eq₁ x₁ ⟨hx₁_Ioo1.1.le, hx₁_Ioo1.2.le⟩ y₀] using h1
    have hw₁_diff₁ : ∀ x ∈ Ioo a c, DifferentiableAt ℝ w₁ x := fun x _ ↦
      (((hu₁ y₀).differentiable (by decide) x).sub_const M).add
        ((hψ_deriv x).differentiableAt.const_mul ε)
    have hw₁_deriv_eq : ∀ x,
        deriv w₁ x = deriv (fun z ↦ u₁ z y₀) x + ε * (γ * Real.exp (γ * (x - a))) := fun x ↦
      ((((hu₁ y₀).differentiable (by decide) x).hasDerivAt.sub_const M).add
        ((hψ_deriv x).const_mul ε)).deriv
    have hw₁_diff₂ : DifferentiableAt ℝ (deriv w₁) x₁ := by
      rw [show deriv w₁ = fun x ↦
          deriv (fun z ↦ u₁ z y₀) x + ε * (γ * Real.exp (γ * (x - a))) from funext hw₁_deriv_eq]
      exact ((hu₁ y₀).differentiable_deriv_two x₁).add ((hψ'_deriv x₁).differentiableAt.const_mul ε)
    obtain ⟨hw1', hw2'⟩ :=
      deriv_eq_zero_and_deriv2_nonpos_of_interior_max hx₁_Ioo1 hw₁_max hw₁_diff₁ hw₁_diff₂
    have hw2'_eq : deriv (deriv w₁) x₁ =
        deriv (deriv (fun z ↦ u₁ z y₀)) x₁ + ε * (γ ^ 2 * Real.exp (γ * (x₁ - a))) := by
      rw [show deriv w₁ = fun x ↦
          deriv (fun z ↦ u₁ z y₀) x + ε * (γ * Real.exp (γ * (x - a))) from funext hw₁_deriv_eq]
      exact (((hu₁ y₀).differentiable_deriv_two x₁).hasDerivAt.add
        ((hψ'_deriv x₁).const_mul ε)).deriv
    have hw₁_x₁_nn : 0 ≤ w₁ x₁ := by
      simpa [w₁, w, hu_eq₁ x₁ ⟨hx₁_Ioo1.1.le, hx₁_Ioo1.2.le⟩ y₀] using hw_x₁_nn
    have hLHS_nonpos :
        D * deriv (deriv w₁) x₁ + b₁ y₀ * deriv w₁ x₁ + Q y₀ y₀ * w₁ x₁ ≤ 0 := by
      rw [hw1', mul_zero, add_zero]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hD.le hw2')
        (mul_nonpos_of_nonpos_of_nonneg hQ_diag_nonpos hw₁_x₁_nn)
    have hODE_x₁ := hODE₁ x₁ hx₁_Ioo1 y₀
    have h_sum_split :
        ∑ y', Q y₀ y' * u₁ x₁ y' =
          Q y₀ y₀ * u₁ x₁ y₀ + ∑ y' ∈ Finset.univ.erase y₀, Q y₀ y' * u₁ x₁ y' :=
      (Finset.add_sum_erase Finset.univ (fun y' ↦ Q y₀ y' * u₁ x₁ y') (Finset.mem_univ y₀)).symm
    rw [h_sum_split] at hODE_x₁
    have h_sum_eq : ∑ y' ∈ Finset.univ.erase y₀, Q y₀ y' * u x₁ y' =
        ∑ y' ∈ Finset.univ.erase y₀, Q y₀ y' * u₁ x₁ y' :=
      Finset.sum_congr rfl fun y' _ ↦ by rw [hu_eq₁ x₁ ⟨hx₁_Ioo1.1.le, hx₁_Ioo1.2.le⟩ y']
    have hLHS_eq :
        D * deriv (deriv w₁) x₁ + b₁ y₀ * deriv w₁ x₁ + Q y₀ y₀ * w₁ x₁ =
          (D * deriv (deriv (fun z ↦ u₁ z y₀)) x₁ + b₁ y₀ * deriv (fun z ↦ u₁ z y₀) x₁ +
              (Q y₀ y₀ * u₁ x₁ y₀ + ∑ y' ∈ Finset.univ.erase y₀, Q y₀ y' * u₁ x₁ y')) +
            (-Q y₀ y₀ * M - ∑ y' ∈ Finset.univ.erase y₀, Q y₀ y' * u x₁ y') +
            ε * (D * (γ ^ 2 * Real.exp (γ * (x₁ - a))) +
              b₁ y₀ * (γ * Real.exp (γ * (x₁ - a))) + Q y₀ y₀ * ψ x₁) := by
      rw [hw2'_eq, hw₁_deriv_eq x₁, h_sum_eq]
      dsimp [w₁]
      ring
    linarith [mul_pos hε_pos (hψ_op_pos (b₁ y₀) (le_max_left _ _))]
  · have hx₁_Icc2 : x₁ ∈ Icc c b := ⟨hge, hx₁_mem.2⟩
    let w₂ : ℝ → ℝ := fun x ↦ u₂ x y₀ - M + ε * ψ x
    let dw₂ : ℝ → ℝ := fun x ↦ deriv (fun z ↦ u₂ z y₀) x + ε * (γ * Real.exp (γ * (x - a)))
    have hw₂_deriv : ∀ x, HasDerivAt w₂ (dw₂ x) x := fun x ↦
      (((hu₂ y₀).differentiable (by decide) x).hasDerivAt.sub_const M).add
        ((hψ_deriv x).const_mul ε)
    have hdw₂_deriv : ∀ x, HasDerivAt dw₂
        (deriv (deriv (fun z ↦ u₂ z y₀)) x + ε * (γ ^ 2 * Real.exp (γ * (x - a)))) x := fun x ↦
      ((hu₂ y₀).differentiable_deriv_two x).hasDerivAt.add ((hψ'_deriv x).const_mul ε)
    have hw₂_deriv_x₁ : dw₂ x₁ = 0 := by
      dsimp [dw₂]
      rcases eq_or_lt_of_le hge with rfl | hgt
      · simp only [le_refl, ↓reduceIte] at hw1
        simpa [hglue_deriv y₀] using hw1
      · simp only [not_le.mpr hgt, ↓reduceIte] at hw1
        exact hw1
    have hw2_nonpos :
        deriv (deriv (fun z ↦ u₂ z y₀)) x₁ + ε * (γ ^ 2 * Real.exp (γ * (x₁ - a))) ≤ 0 := by
      rcases eq_or_lt_of_le hge with rfl | hgt
      · refine deriv2_nonpos_of_maxOn_right hcb (fun x hx ↦ ?_) hw₂_deriv_x₁
          (fun x _ ↦ hw₂_deriv x) (hdw₂_deriv c).hasDerivWithinAt
        have h1 := hx₁_max ⟨hac.le.trans hx.1, hx.2⟩
        simpa [w₂, w, hu_eq₂ x hx y₀, hu_eq₂ c hx₁_Icc2 y₀] using h1
      · have hw₂_Ioo2 : x₁ ∈ Ioo c b := ⟨hgt, hx₁_Ioo.2⟩
        have hw₂_max : ∀ x ∈ Icc c b, w₂ x ≤ w₂ x₁ := fun x hx ↦ by
          have h1 := hx₁_max ⟨hac.le.trans hx.1, hx.2⟩
          simpa [w₂, w, hu_eq₂ x hx y₀, hu_eq₂ x₁ hx₁_Icc2 y₀] using h1
        have hw₂_deriv_eq : deriv w₂ = dw₂ := funext fun x ↦ (hw₂_deriv x).deriv
        have hw₂_diff₁ : ∀ x ∈ Ioo c b, DifferentiableAt ℝ w₂ x := fun x _ ↦
          (hw₂_deriv x).differentiableAt
        have hw₂_diff₂ : DifferentiableAt ℝ (deriv w₂) x₁ := by
          rw [hw₂_deriv_eq]
          exact (hdw₂_deriv x₁).differentiableAt
        have hres := (deriv_eq_zero_and_deriv2_nonpos_of_interior_max hw₂_Ioo2 hw₂_max
          hw₂_diff₁ hw₂_diff₂).2
        rwa [hw₂_deriv_eq, (hdw₂_deriv x₁).deriv] at hres
    have hw₂_x₁_nn : 0 ≤ w₂ x₁ := by
      simpa [w₂, w, hu_eq₂ x₁ hx₁_Icc2 y₀] using hw_x₁_nn
    have hLHS_nonpos :
        D * (deriv (deriv (fun z ↦ u₂ z y₀)) x₁ + ε * (γ ^ 2 * Real.exp (γ * (x₁ - a)))) +
          b₂ y₀ * dw₂ x₁ + Q y₀ y₀ * w₂ x₁ ≤ 0 := by
      rw [hw₂_deriv_x₁, mul_zero, add_zero]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hD.le hw2_nonpos)
        (mul_nonpos_of_nonpos_of_nonneg hQ_diag_nonpos hw₂_x₁_nn)
    have hODE_x₁ := hODE₂ x₁ hx₁_Icc2 y₀
    have h_sum_split :
        ∑ y', Q y₀ y' * u₂ x₁ y' =
          Q y₀ y₀ * u₂ x₁ y₀ + ∑ y' ∈ Finset.univ.erase y₀, Q y₀ y' * u₂ x₁ y' :=
      (Finset.add_sum_erase Finset.univ (fun y' ↦ Q y₀ y' * u₂ x₁ y') (Finset.mem_univ y₀)).symm
    rw [h_sum_split] at hODE_x₁
    have h_sum_eq : ∑ y' ∈ Finset.univ.erase y₀, Q y₀ y' * u x₁ y' =
        ∑ y' ∈ Finset.univ.erase y₀, Q y₀ y' * u₂ x₁ y' :=
      Finset.sum_congr rfl fun y' _ ↦ by rw [hu_eq₂ x₁ hx₁_Icc2 y']
    have hLHS_eq :
        D * (deriv (deriv (fun z ↦ u₂ z y₀)) x₁ + ε * (γ ^ 2 * Real.exp (γ * (x₁ - a)))) +
            b₂ y₀ * dw₂ x₁ + Q y₀ y₀ * w₂ x₁ =
          (D * deriv (deriv (fun z ↦ u₂ z y₀)) x₁ + b₂ y₀ * deriv (fun z ↦ u₂ z y₀) x₁ +
              (Q y₀ y₀ * u₂ x₁ y₀ + ∑ y' ∈ Finset.univ.erase y₀, Q y₀ y' * u₂ x₁ y')) +
            (-Q y₀ y₀ * M - ∑ y' ∈ Finset.univ.erase y₀, Q y₀ y' * u x₁ y') +
            ε * (D * (γ ^ 2 * Real.exp (γ * (x₁ - a))) +
              b₂ y₀ * (γ * Real.exp (γ * (x₁ - a))) + Q y₀ y₀ * ψ x₁) := by
      rw [h_sum_eq]
      dsimp [w₂, dw₂]
      ring
    linarith [mul_pos hε_pos (hψ_op_pos (b₂ y₀) (le_max_right _ _))]

/-- **Piecewise $C^1$-glued 1D cooperative elliptic supersolution (nonnegativity) maximum
principle**: two $C^2$ branches `u₁` on `[a, c]` and `u₂` on `[c, b]` satisfying cooperative
elliptic inequalities `L u₁ ≤ 0` on `(a, c)` and `L u₂ ≤ 0` on `[c, b]`, glued continuously and in
first derivative at `c` and nonnegative at `a` and `b`, satisfy `0 ≤ u₁` on `[a, c]` and `0 ≤ u₂`
on `[c, b]`. -/
theorem nonneg_of_cooperative_elliptic_piecewise_dirichlet {S : Type*} [Fintype S]
    {a c b D : ℝ} (hac : a < c) (hcb : c < b) (hD : 0 < D)
    {u₁ u₂ : ℝ → S → ℝ} {b₁ b₂ : S → ℝ} {Q : Matrix S S ℝ}
    (hu₁ : ∀ y, ContDiff ℝ 2 (fun x ↦ u₁ x y))
    (hu₂ : ∀ y, ContDiff ℝ 2 (fun x ↦ u₂ x y))
    (hQ_off : ∀ y y', y ≠ y' → 0 ≤ Q y y')
    (hQ_row : ∀ y, ∑ y', Q y y' ≤ 0)
    (hODE₁ : ∀ x ∈ Ioo a c, ∀ y,
      D * deriv (deriv (fun z ↦ u₁ z y)) x + b₁ y * deriv (fun z ↦ u₁ z y) x +
        ∑ y', Q y y' * u₁ x y' ≤ 0)
    (hODE₂ : ∀ x ∈ Icc c b, ∀ y,
      D * deriv (deriv (fun z ↦ u₂ z y)) x + b₂ y * deriv (fun z ↦ u₂ z y) x +
        ∑ y', Q y y' * u₂ x y' ≤ 0)
    (hglue_val : ∀ y, u₁ c y = u₂ c y)
    (hglue_deriv : ∀ y, deriv (fun z ↦ u₁ z y) c = deriv (fun z ↦ u₂ z y) c)
    (hbc_a : ∀ y, 0 ≤ u₁ a y) (hbc_b : ∀ y, 0 ≤ u₂ b y) :
    (∀ x ∈ Icc a c, ∀ y, 0 ≤ u₁ x y) ∧ (∀ x ∈ Icc c b, ∀ y, 0 ≤ u₂ x y) := by
  have hneg_deriv₁ : ∀ y, deriv (fun z ↦ -u₁ z y) = fun z ↦ -deriv (fun z ↦ u₁ z y) z :=
    fun y ↦ funext fun z ↦ deriv.neg
  have hneg_deriv₂ : ∀ y, deriv (fun z ↦ -u₂ z y) = fun z ↦ -deriv (fun z ↦ u₂ z y) z :=
    fun y ↦ funext fun z ↦ deriv.neg
  have hle := le_zero_of_cooperative_elliptic_piecewise_dirichlet hac hcb hD
    (fun y ↦ (hu₁ y).neg) (fun y ↦ (hu₂ y).neg) hQ_off hQ_row
    (fun x hx y ↦ by
      rw [hneg_deriv₁ y, show deriv (fun z ↦ -deriv (fun z ↦ u₁ z y) z) x =
        -deriv (deriv (fun z ↦ u₁ z y)) x from deriv.neg]
      have h0 := hODE₁ x hx y
      simp only [mul_neg, Finset.sum_neg_distrib]
      linarith)
    (fun x hx y ↦ by
      rw [hneg_deriv₂ y, show deriv (fun z ↦ -deriv (fun z ↦ u₂ z y) z) x =
        -deriv (deriv (fun z ↦ u₂ z y)) x from deriv.neg]
      have h0 := hODE₂ x hx y
      simp only [mul_neg, Finset.sum_neg_distrib]
      linarith)
    (fun y ↦ by simp [hglue_val y])
    (fun y ↦ by rw [hneg_deriv₁ y, hneg_deriv₂ y]; simp [hglue_deriv y])
    (fun y ↦ neg_nonpos.mpr (hbc_a y))
    (fun y ↦ neg_nonpos.mpr (hbc_b y))
  exact ⟨fun x hx y ↦ by linarith [hle.1 x hx y], fun x hx y ↦ by linarith [hle.2 x hx y]⟩

/-- **Piecewise $C^1$-glued 1D cooperative elliptic maximum principle**: two $C^2$ branches `u₁` on
`[a, c]` and `u₂` on `[c, b]` solving constant-coefficient cooperative elliptic systems on `(a, c)`
and `[c, b]`, glued continuously and in first derivative at `c` and vanishing at `a` and `b`,
vanish identically on `[a, c]` and `[c, b]`. -/
theorem eq_zero_of_cooperative_elliptic_piecewise_dirichlet {S : Type*} [Fintype S]
    {a c b D : ℝ} (hac : a < c) (hcb : c < b) (hD : 0 < D)
    {u₁ u₂ : ℝ → S → ℝ} {b₁ b₂ : S → ℝ} {Q : Matrix S S ℝ}
    (hu₁ : ∀ y, ContDiff ℝ 2 (fun x ↦ u₁ x y))
    (hu₂ : ∀ y, ContDiff ℝ 2 (fun x ↦ u₂ x y))
    (hQ_off : ∀ y y', y ≠ y' → 0 ≤ Q y y')
    (hQ_row : ∀ y, ∑ y', Q y y' ≤ 0)
    (hODE₁ : ∀ x ∈ Ioo a c, ∀ y,
      D * deriv (deriv (fun z ↦ u₁ z y)) x + b₁ y * deriv (fun z ↦ u₁ z y) x +
        ∑ y', Q y y' * u₁ x y' = 0)
    (hODE₂ : ∀ x ∈ Icc c b, ∀ y,
      D * deriv (deriv (fun z ↦ u₂ z y)) x + b₂ y * deriv (fun z ↦ u₂ z y) x +
        ∑ y', Q y y' * u₂ x y' = 0)
    (hglue_val : ∀ y, u₁ c y = u₂ c y)
    (hglue_deriv : ∀ y, deriv (fun z ↦ u₁ z y) c = deriv (fun z ↦ u₂ z y) c)
    (hbc_a : ∀ y, u₁ a y = 0) (hbc_b : ∀ y, u₂ b y = 0) :
    (∀ x ∈ Icc a c, ∀ y, u₁ x y = 0) ∧ (∀ x ∈ Icc c b, ∀ y, u₂ x y = 0) := by
  have hle := le_zero_of_cooperative_elliptic_piecewise_dirichlet hac hcb hD hu₁ hu₂ hQ_off hQ_row
    (fun x hx y ↦ (hODE₁ x hx y).ge) (fun x hx y ↦ (hODE₂ x hx y).ge) hglue_val hglue_deriv
    (fun y ↦ (hbc_a y).le) (fun y ↦ (hbc_b y).le)
  have hge := nonneg_of_cooperative_elliptic_piecewise_dirichlet hac hcb hD hu₁ hu₂ hQ_off hQ_row
    (fun x hx y ↦ (hODE₁ x hx y).le) (fun x hx y ↦ (hODE₂ x hx y).le) hglue_val hglue_deriv
    (fun y ↦ (hbc_a y).ge) (fun y ↦ (hbc_b y).ge)
  exact ⟨fun x hx y ↦ le_antisymm (hle.1 x hx y) (hge.1 x hx y),
    fun x hx y ↦ le_antisymm (hle.2 x hx y) (hge.2 x hx y)⟩

end CooperativeEllipticUniqueness

end Papers.arxiv_2508_07386
