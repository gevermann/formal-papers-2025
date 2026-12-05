/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saverio Salzo, "The iterates of FISTA
   converge even under inexact computations and stochastic gradients", arXiv:2511.12665 (v4),
   https://arxiv.org/abs/2511.12665. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2511_12665.BasicFacts
public import Papers.arxiv_2511_12665.Defs
public import Papers.arxiv_2511_12665.ParametersAndPrep

import PaperLib.Analysis.Convex.BrondstedRockafellar
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Convergence of Deterministic Inexact FISTA (Theorem 3.6)

This module formalizes the core deterministic convergence infrastructure and Theorem 3.6 in
Section 3.3 of `arXiv:2511.12665v4` (the follow-on Remarks 3.7–3.11 live in
`DeterministicRemarks.lean`):

* `epsSubdiff_descent_ineq`: descent inequality from an `ε`-subdifferential inclusion for `g`.
* `harmonic_shifted_tendsto_atTop`: shifted harmonic divergence `∑ (t_{k+ν} - 1)⁻¹ = +∞`.
* `weak_converge_of_energy_diff`: common Opial + Boţ–Chen weak convergence deduction from energy
  convergence (reused by Remarks 3.9, 3.11 and Theorem 3.13).
* `inexactFISTA_epsSubdiff_core`: shared analysis under general `ε`-subdifferential error triples.
* `inexactFISTA_rate`, `inexactFISTA_converge`: Theorem 3.6, giving the
  nonasymptotic objective-value rate, `O(1 / t_{k-1}^2)` rate, and weak convergence of both
  `(x_k)` and `(y_k)` to a common minimizer `x_* ∈ S_*` for general admissible weights `t_k`.

## Source correspondence

Read against `Iterates_of_Inexact_FISTA_v4.tex`
(`arXiv:2511.12665v4`, compiled up to `\end{document}` at line 2139):

* Theorem 3.6 (`\label{mainthm}`, lines 932–1071): `inexactFISTA_rate`, `inexactFISTA_converge`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Bornology Filter Finset Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2511_12665

/-! ### Shared descent, averaging, and Opial helpers -/

section DeterministicHelpers

private def detFistaV {H : Type*} [AddCommGroup H] [Module ℝ H] (t : ℕ → ℝ) (x y : ℕ → H) :
    ℕ → H
  | 0 => y 0
  | k + 1 => x k + t k • (x (k + 1) - x k)

private lemma detFistaV_y_eq {H : Type*} [AddCommGroup H] [Module ℝ H] {t : ℕ → ℝ}
    (ht : TauCeti.IsNesterovWeightSeq t) {x y : ℕ → H}
    (hy_rec : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k))
    (k : ℕ) :
    y k = (1 - (t k)⁻¹) • x k + (t k)⁻¹ • detFistaV t x y k := by
  cases k with
  | zero =>
    simp [detFistaV, ht.zero_eq]
  | succ k =>
    rw [hy_rec k, detFistaV]
    simp only [smul_add, smul_sub, sub_smul, one_smul, smul_smul, div_eq_inv_mul]
    module

private lemma detFistaV_succ_eq_sub {H : Type*} [AddCommGroup H] [Module ℝ H] (t : ℕ → ℝ)
    (x y : ℕ → H) (k : ℕ) :
    detFistaV t x y (k + 1) = x (k + 1) + (t k - 1) • (x (k + 1) - x k) := by
  rw [detFistaV, sub_smul, one_smul]
  abel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Composite objective descent inequality from an `ε`-subdifferential inclusion for `g` and
`L`-smoothness/convexity of `f`. -/
lemma epsSubdiff_descent_ineq {L : ℝ} {f : H → ℝ} {g : H → EReal}
    (hf_c : ConvexOn ℝ univ f) (hf_s : TauCeti.HasLipschitzGrad L f (gradient f))
    {γ δ₁ : ℝ} (hγ : 0 < γ) {x xPlus b e : H}
    (heps : γ⁻¹ • (x + e - xPlus) - gradient f x - b ∈
      TauCeti.epsSubdifferential (innerₗ H) g (δ₁ ^ 2 / (2 * γ)) xPlus) :
    g xPlus ≠ ⊤ ∧ ∀ z : H, g z ≠ ⊤ →
      2 * γ * (TauCeti.compositeObj f g xPlus - TauCeti.compositeObj f g z) ≤
        ‖x - z‖ ^ 2 - ‖xPlus - z‖ ^ 2 - (1 - γ * L) * ‖x - xPlus‖ ^ 2 +
          2 * ⟪xPlus - z, e - γ • b⟫ + δ₁ ^ 2 := by
  have hxPlus : g xPlus ≠ ⊤ := TauCeti.ne_top_of_mem_epsSubdifferential (innerₗ H) heps
  refine ⟨hxPlus, fun z hz ↦ ?_⟩
  have hg_diff : (g xPlus).toReal - (g z).toReal ≤
      ⟪xPlus - z, γ⁻¹ • (x - xPlus) - gradient f x + γ⁻¹ • e - b⟫ + δ₁ ^ 2 / (2 * γ) := by
    have hsub := TauCeti.toReal_add_sub_le_toReal_of_mem_epsSubdifferential (innerₗ H) heps hz
    rw [innerₗ_apply_apply] at hsub
    have hdir : γ⁻¹ • (x + e - xPlus) - gradient f x - b =
        γ⁻¹ • (x - xPlus) - gradient f x + γ⁻¹ • e - b := by
      rw [show x + e - xPlus = (x - xPlus) + e by abel, smul_add]
      abel
    have hneg : z - xPlus = -(xPlus - z) := by abel
    rw [hdir, hneg, inner_neg_left] at hsub
    linarith
  have hf_1 : f xPlus ≤ f x + ⟪gradient f x, xPlus - x⟫ + L / 2 * ‖xPlus - x‖ ^ 2 :=
    hf_s.apply_le_add_inner_add_div_norm_sq x xPlus
  have hf_2 : f x + ⟪gradient f x, z - x⟫ ≤ f z :=
    hf_c.add_inner_le_of_hasFDerivAt (hf_s.hasFDerivAt x) z
  have hf_diff : f xPlus - f z ≤ ⟪xPlus - z, gradient f x⟫ + L / 2 * ‖xPlus - x‖ ^ 2 := by
    have hinner : ⟪gradient f x, xPlus - x⟫ - ⟪gradient f x, z - x⟫ =
        ⟪xPlus - z, gradient f x⟫ := by
      rw [← inner_sub_right, real_inner_comm]
      congr 1
      abel
    linarith
  have hcomp_diff : TauCeti.compositeObj f g xPlus - TauCeti.compositeObj f g z ≤
      γ⁻¹ * ⟪xPlus - z, x - xPlus⟫ + L / 2 * ‖x - xPlus‖ ^ 2 +
        ⟪xPlus - z, γ⁻¹ • e - b⟫ + δ₁ ^ 2 / (2 * γ) := by
    rw [TauCeti.compositeObj_def, TauCeti.compositeObj_def, norm_sub_rev x xPlus]
    have hsplit : ⟪xPlus - z, γ⁻¹ • (x - xPlus) - gradient f x + γ⁻¹ • e - b⟫ =
        γ⁻¹ * ⟪xPlus - z, x - xPlus⟫ - ⟪xPlus - z, gradient f x⟫ +
          ⟪xPlus - z, γ⁻¹ • e - b⟫ := by
      have hrearr : γ⁻¹ • (x - xPlus) - gradient f x + γ⁻¹ • e - b =
          γ⁻¹ • (x - xPlus) - gradient f x + (γ⁻¹ • e - b) := by abel
      rw [hrearr, inner_add_right, inner_sub_right, real_inner_smul_right]
    linarith
  have hmul : 2 * γ * (TauCeti.compositeObj f g xPlus - TauCeti.compositeObj f g z) ≤
      2 * ⟪xPlus - z, x - xPlus⟫ + γ * L * ‖x - xPlus‖ ^ 2 +
        2 * ⟪xPlus - z, e - γ • b⟫ + δ₁ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hcomp_diff (by positivity : 0 ≤ 2 * γ)
    have h2 : 2 * γ * ⟪xPlus - z, γ⁻¹ • e - b⟫ = 2 * ⟪xPlus - z, e - γ • b⟫ := by
      have hid : γ • (γ⁻¹ • e - b) = e - γ • b := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hγ.ne', one_smul]
      rw [show 2 * γ * ⟪xPlus - z, γ⁻¹ • e - b⟫ = 2 * (γ * ⟪xPlus - z, γ⁻¹ • e - b⟫) by ring,
        ← real_inner_smul_right, hid]
    have h3 : 2 * γ * (γ⁻¹ * ⟪xPlus - z, x - xPlus⟫ + L / 2 * ‖x - xPlus‖ ^ 2 +
        ⟪xPlus - z, γ⁻¹ • e - b⟫ + δ₁ ^ 2 / (2 * γ)) =
        2 * ⟪xPlus - z, x - xPlus⟫ + γ * L * ‖x - xPlus‖ ^ 2 +
          2 * ⟪xPlus - z, e - γ • b⟫ + δ₁ ^ 2 := by
      rw [mul_add, mul_add, mul_add, h2]
      have ha : 2 * γ * (γ⁻¹ * ⟪xPlus - z, x - xPlus⟫) = 2 * ⟪xPlus - z, x - xPlus⟫ := by
        field_simp
      have hb : 2 * γ * (L / 2 * ‖x - xPlus‖ ^ 2) = γ * L * ‖x - xPlus‖ ^ 2 := by ring
      have hc : 2 * γ * (δ₁ ^ 2 / (2 * γ)) = δ₁ ^ 2 := by field_simp
      linarith
    linarith
  have hnorm : ‖x - z‖ ^ 2 = ‖x - xPlus‖ ^ 2 + ‖xPlus - z‖ ^ 2 + 2 * ⟪x - xPlus, xPlus - z⟫ := by
    have hid : x - z = (x - xPlus) + (xPlus - z) := by abel
    rw [hid, norm_add_sq_real]
    ring
  rw [real_inner_comm] at hnorm
  linarith

/-- Shifted harmonic divergence of `∑ (t (k + ν) - 1)⁻¹` whenever `t` is admissible and
`t k → +∞`. -/
lemma harmonic_shifted_tendsto_atTop {t : ℕ → ℝ} (ht : TauCeti.IsNesterovWeightSeq t)
    (ht_top : Tendsto t atTop atTop) :
    ∃ ν : ℕ, 1 ≤ ν ∧ (∀ k, 0 < t (k + ν) - 1) ∧
      Tendsto (fun n ↦ ∑ k ∈ range n, (t (k + ν) - 1)⁻¹) atTop atTop := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht_top.eventually_gt_atTop (1 : ℝ))
  let ν : ℕ := max N 1
  have hν_pos : 1 ≤ ν := le_max_right N 1
  have hpos : ∀ k : ℕ, 0 < t (k + ν) - 1 := fun k ↦
    sub_pos.mpr (hN (k + ν) (le_trans (le_max_left N 1) (Nat.le_add_left _ _)))
  refine ⟨ν, hν_pos, hpos, ?_⟩
  rw [← not_summable_iff_tendsto_nat_atTop_of_nonneg (fun k ↦ inv_nonneg.mpr (hpos k).le)]
  intro hsum
  have hdom : ∀ k : ℕ, ((k + ν : ℕ) : ℝ)⁻¹ ≤ (t (k + ν) - 1)⁻¹ := by
    intro k
    have hk_le : t (k + ν) - 1 ≤ ((k + ν : ℕ) : ℝ) := by
      have h1 := isNesterovWeightSeq_le_add_one ht (k + ν)
      push_cast at h1 ⊢
      linarith
    exact inv_anti₀ (hpos k) hk_le
  have hharm : Summable (fun k : ℕ ↦ ((k + ν : ℕ) : ℝ)⁻¹) :=
    Summable.of_nonneg_of_le (fun k ↦ by positivity) hdom hsum
  exact Real.not_summable_natCast_inv
    ((summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ)⁻¹) ν).mp hharm)

/-- Weak convergence of `(x_k)` and `(y_k)` to a common minimizer in `optSet f g` from boundedness
of `(v_k, w_k)`, `F(x_{k+1}) → F_*`, and convergence of inner products `⟪w_k, x₂ - x₁⟫` across
`x₁, x₂ ∈ optSet f g`. -/
lemma weak_converge_of_energy_diff {L : ℝ} {f : H → ℝ} {g : H → EReal}
    (hF : IsCompositeAssump L f g) {t : ℕ → ℝ} (ht : TauCeti.IsNesterovWeightSeq t)
    (ht_top : Tendsto t atTop atTop) {x y v w : ℕ → H}
    (hgx : ∀ k, g (x (k + 1)) ≠ ⊤)
    (hF_lim : Tendsto (fun k ↦ TauCeti.compositeObj f g (x (k + 1)) - optVal f g) atTop (𝓝 0))
    (hy_eq : ∀ k, y k = (1 - (t k)⁻¹) • x k + (t k)⁻¹ • v k)
    (hw_rec : ∀ k, w (k + 1) = x (k + 1) + (t k - 1) • (x (k + 1) - x k))
    (hv_bdd : ∃ Mv : ℝ, ∀ k, ‖v k‖ ≤ Mv)
    (hw_bdd : ∃ Mw : ℝ, ∀ k, ‖w k‖ ≤ Mw)
    (hw_inner : ∀ x₁ ∈ optSet f g, ∀ x₂ ∈ optSet f g,
      ∃ β : ℝ, Tendsto (fun k ↦ ⟪w k, x₂ - x₁⟫) atTop (𝓝 β)) :
    ∃ xStar ∈ optSet f g,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  obtain ⟨Mv, hMv⟩ := hv_bdd
  obtain ⟨Mw, hMw⟩ := hw_bdd
  have hx_eq : ∀ k, x (k + 1) = (1 - (t k)⁻¹) • x k + (t k)⁻¹ • w (k + 1) := by
    intro k
    have ht_ne : t k ≠ 0 := ht.ne_zero k
    rw [hw_rec k]
    have h1 : (t k)⁻¹ * t k = 1 := inv_mul_cancel₀ ht_ne
    refine Eq.symm (calc
      (1 - (t k)⁻¹) • x k + (t k)⁻¹ • (x (k + 1) + (t k - 1) • (x (k + 1) - x k))
          = (1 - (t k)⁻¹ - (t k)⁻¹ * t k + (t k)⁻¹) • x k +
              ((t k)⁻¹ * t k) • x (k + 1) := by
            simp only [smul_add, smul_sub, sub_smul, add_smul, one_smul, smul_smul]; abel
        _ = x (k + 1) := by
            rw [h1, one_smul]
            have h0 : 1 - (t k)⁻¹ - 1 + (t k)⁻¹ = 0 := by ring
            rw [h0, zero_smul, zero_add])
  let Mx : ℝ := max ‖x 0‖ Mw
  have hx_bdd : ∀ k, ‖x k‖ ≤ Mx := by
    intro k
    induction k with
    | zero => exact le_max_left _ _
    | succ k ih =>
      rw [hx_eq k]
      have h0 : 0 ≤ 1 - (t k)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (ht.one_le k))
      have h1 : 0 ≤ (t k)⁻¹ := inv_nonneg.mpr (ht.nonneg k)
      calc ‖(1 - (t k)⁻¹) • x k + (t k)⁻¹ • w (k + 1)‖
          ≤ ‖(1 - (t k)⁻¹) • x k‖ + ‖(t k)⁻¹ • w (k + 1)‖ := norm_add_le _ _
        _ = (1 - (t k)⁻¹) * ‖x k‖ + (t k)⁻¹ * ‖w (k + 1)‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg h1]
        _ ≤ (1 - (t k)⁻¹) * Mx + (t k)⁻¹ * Mx := by
            gcongr; exact (hMw (k + 1)).trans (le_max_right _ _)
        _ = Mx := by ring
  have hx_range_bdd : IsBounded (range x) :=
    isBounded_iff_forall_norm_le.mpr ⟨Mx, by rintro _ ⟨k, rfl⟩; exact hx_bdd k⟩
  have hcl : Optimization.weakSeqClusterSet x ⊆ optSet f g := by
    rintro xBar ⟨φ, hφ, hlim⟩
    let ψ : ℕ → ℕ := fun n ↦ φ (n + 1) - 1
    have hφ_pos : ∀ n, 1 ≤ φ (n + 1) := fun n ↦
      Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le (φ n)) (hφ (Nat.lt_succ_self n)))
    have hψ_succ : ∀ n, ψ n + 1 = φ (n + 1) := fun n ↦ Nat.sub_add_cancel (hφ_pos n)
    have hψ_top : Tendsto ψ atTop atTop :=
      tendsto_atTop_mono (fun n ↦ by
        have hle : n + 1 ≤ φ (n + 1) := hφ.id_le (n + 1)
        exact Nat.le_sub_of_add_le hle) tendsto_id
    have hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ H (x (ψ n + 1))) atTop
        (𝓝 (toWeakSpace ℝ H xBar)) := by
      simp_rw [hψ_succ]
      exact hlim.comp (tendsto_add_atTop_nat 1)
    have hu_val : Tendsto (fun n ↦ TauCeti.compositeObj f g (x (ψ n + 1))) atTop
        (𝓝 (optVal f g)) := by
      have heq : (fun n ↦ TauCeti.compositeObj f g (x (ψ n + 1))) =
          fun n ↦ (TauCeti.compositeObj f g (x (ψ n + 1)) - optVal f g) + optVal f g := by
        ext n; ring
      rw [heq]
      simpa using (hF_lim.comp hψ_top).add (tendsto_const_nhds (x := optVal f g))
    exact hF.mem_optSet_of_tendsto_toWeakSpace (fun n ↦ hgx (ψ n)) hu_weak hu_val
  obtain ⟨ν, _, hpos, hdiv⟩ := harmonic_shifted_tendsto_atTop ht ht_top
  have hinner_x : ∀ x₁ ∈ optSet f g, ∀ x₂ ∈ optSet f g,
      ∃ β : ℝ, Tendsto (fun k ↦ ⟪x k, x₂ - x₁⟫) atTop (𝓝 β) := by
    intro x₁ hx₁ x₂ hx₂
    obtain ⟨β, hβ⟩ := hw_inner x₁ hx₁ x₂ hx₂
    refine ⟨β, ?_⟩
    let a : ℕ → ℝ := fun k ↦ ⟪x (k + ν), x₂ - x₁⟫
    let lam : ℕ → ℝ := fun k ↦ t (k + ν) - 1
    have hrec_lim : Tendsto (fun k ↦ a (k + 1) + lam k * (a (k + 1) - a k)) atTop (𝓝 β) := by
      have hid : (fun k ↦ a (k + 1) + lam k * (a (k + 1) - a k)) =
          fun k ↦ ⟪w ((k + ν) + 1), x₂ - x₁⟫ := by
        ext k
        dsimp [a, lam]
        rw [show k + 1 + ν = (k + ν) + 1 by omega, hw_rec (k + ν), inner_add_left,
          real_inner_smul_left, inner_sub_left]
      rw [hid]
      exact (hβ.comp (tendsto_add_atTop_nat (ν + 1))).congr fun k ↦ by
        simp only [Function.comp_apply, add_assoc]
    have ha_lim := tendsto_of_add_mul_sub hpos hdiv hrec_lim
    exact (tendsto_add_atTop_iff_nat ν).mp ha_lim
  obtain ⟨xStar, ⟨hxStar_mem, hx_weak⟩, _⟩ :=
    opial_weak_converge_of_inner_tendsto hx_range_bdd hcl hinner_x
  refine ⟨xStar, hxStar_mem, hx_weak, ?_⟩
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro φ
  have hxφ := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx_weak φ
  have hinv_zero : Tendsto (fun k ↦ (t k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ht_top
  have hdiff_zero : Tendsto (fun k ↦ φ (y k) - φ (x k)) atTop (𝓝 0) := by
    have heq : (fun k ↦ φ (y k) - φ (x k)) = fun k ↦ (t k)⁻¹ * φ (v k - x k) := by
      ext k
      have hyx : y k - x k = (t k)⁻¹ • (v k - x k) := by
        rw [hy_eq k, sub_smul, one_smul, smul_sub]
        abel
      rw [← φ.map_sub, hyx, φ.map_smul, smul_eq_mul]
    rw [heq]
    refine squeeze_zero_norm' (a := fun k ↦ (t k)⁻¹ * (‖φ‖ * (Mv + Mx))) ?_ ?_
    · filter_upwards with k
      have htk0 : 0 ≤ (t k)⁻¹ := inv_nonneg.mpr (ht.nonneg k)
      rw [norm_mul, Real.norm_of_nonneg htk0]
      refine mul_le_mul_of_nonneg_left ?_ htk0
      calc ‖φ (v k - x k)‖ ≤ ‖φ‖ * ‖v k - x k‖ := φ.le_opNorm _
        _ ≤ ‖φ‖ * (‖v k‖ + ‖x k‖) := by gcongr; exact norm_sub_le _ _
        _ ≤ ‖φ‖ * (Mv + Mx) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          linarith [hMv k, hx_bdd k]
    · simpa using hinv_zero.mul_const (‖φ‖ * (Mv + Mx))
  simpa using hxφ.add hdiff_zero

/-- Shared core analysis for deterministic inexact FISTA under `ε`-subdifferential residual
triples `(δ₁, δ₂, e)`. -/
lemma inexactFISTA_epsSubdiff_core {L : ℝ} {f : H → ℝ} {g : H → EReal}
    (hF : IsCompositeAssump L f g) {γ : ℝ} (hγ : 0 < γ) (hγL : γ ≤ 1 / L)
    {t δ₁ δ₂ : ℕ → ℝ} (ht : TauCeti.IsNesterovWeightSeq t)
    {b x y : ℕ → H} (hy0 : y 0 = x 0)
    (hy_rec : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k))
    (hstep : ∀ k, 0 ≤ δ₁ k ∧ 0 ≤ δ₂ k ∧ ∃ e_k : H, ‖e_k‖ ≤ δ₂ k ∧
      γ⁻¹ • (y k + e_k - x (k + 1)) - gradient f (y k) - b k ∈
        TauCeti.epsSubdifferential (innerₗ H) g (δ₁ k ^ 2 / (2 * γ)) (x (k + 1))) :
    (∀ xStar ∈ optSet f g, ∀ k : ℕ, 1 ≤ k →
      TauCeti.compositeObj f g (x k) - optVal f g ≤
        (1 / (2 * γ * t (k - 1) ^ 2)) *
          (‖x 0 - xStar‖ + 2 * ∑ i ∈ range k, t i * (δ₂ i + γ * ‖b i‖) +
            Real.sqrt (∑ i ∈ range k, t i ^ 2 * δ₁ i ^ 2)) ^ 2) ∧
    (Tendsto t atTop atTop →
      Summable (fun k ↦ t k * (δ₂ k + γ * ‖b k‖)) →
      Summable (fun k ↦ t k ^ 2 * δ₁ k ^ 2) →
      (∀ xStar ∈ optSet f g, ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k →
        TauCeti.compositeObj f g (x k) - optVal f g ≤ C / t (k - 1) ^ 2) ∧
      ∃ xStar ∈ optSet f g,
        Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H xStar))) := by
  have hgx : ∀ k, g (x (k + 1)) ≠ ⊤ := fun k ↦ by
    obtain ⟨_, _, e_k, _, heps⟩ := hstep k
    exact (epsSubdiff_descent_ineq hF.convex_f hF.smooth_f hγ heps).1
  let v : ℕ → H := detFistaV t x y
  have hv0 : v 0 = x 0 := by simp [v, detFistaV, hy0]
  have hy_v : ∀ k, y k = (1 - (t k)⁻¹) • x k + (t k)⁻¹ • v k := detFistaV_y_eq ht hy_rec
  have hx_v : ∀ k, x (k + 1) = (1 - (t k)⁻¹) • x k + (t k)⁻¹ • v (k + 1) := by
    intro k
    have ht_ne : t k ≠ 0 := ht.ne_zero k
    dsimp [v, detFistaV]
    simp only [smul_add, smul_sub, sub_smul, one_smul, smul_smul, inv_mul_cancel₀ ht_ne]
    abel
  let lam : ℕ → ℝ := fun k ↦ 2 * t k * (δ₂ k + γ * ‖b k‖)
  let xi : ℕ → ℝ := fun k ↦ t k ^ 2 * δ₁ k ^ 2
  have hlam : ∀ k, 0 ≤ lam k := fun k ↦ by
    have hδ₂ : 0 ≤ δ₂ k := (hstep k).2.1
    exact mul_nonneg (mul_nonneg (by positivity) (ht.nonneg k)) (by positivity)
  have hxi : ∀ k, 0 ≤ xi k := fun k ↦ by dsimp [xi]; positivity
  let E : H → ℕ → ℝ := fun xStar ↦
    fun
      | 0 => ‖v 0 - xStar‖ ^ 2
      | m + 1 =>
          2 * γ * t m ^ 2 * (TauCeti.compositeObj f g (x (m + 1)) - optVal f g) +
            ‖v (m + 1) - xStar‖ ^ 2
  have hE_nonneg : ∀ xStar : H, ∀ k : ℕ, 0 ≤ E xStar k := by
    intro xStar k
    cases k with
    | zero => exact sq_nonneg _
    | succ m =>
      have hr : 0 ≤ TauCeti.compositeObj f g (x (m + 1)) - optVal f g :=
        sub_nonneg.mpr (hF.optVal_le_compositeObj (hgx m))
      exact add_nonneg (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hr) (sq_nonneg _)
  have hE_rec : ∀ xStar ∈ optSet f g, ∀ k : ℕ,
      E xStar (k + 1) ≤ E xStar k + lam k * Real.sqrt (E xStar (k + 1)) + xi k := by
    intro xStar hxStar k
    obtain ⟨hδ₁, hδ₂, e_k, he_k, heps⟩ := hstep k
    have hineq := (epsSubdiff_descent_ineq hF.convex_f hF.smooth_f hγ heps).2
    let z : H := (1 - (t k)⁻¹) • x k + (t k)⁻¹ • xStar
    have hgz : g z ≠ ⊤ := by
      cases k with
      | zero =>
        have hz0 : z = xStar := by simp [z, ht.zero_eq]
        rw [hz0]
        exact hF.g_ne_top_of_mem_optSet hxStar
      | succ m =>
        have h0 : 0 ≤ 1 - (t (m + 1))⁻¹ :=
          sub_nonneg.mpr (inv_le_one_of_one_le₀ (ht.one_le (m + 1)))
        have h1 : 0 ≤ (t (m + 1))⁻¹ := inv_nonneg.mpr (ht.nonneg (m + 1))
        exact hF.convexOn_compositeObj.1 (hgx m) (hF.g_ne_top_of_mem_optSet hxStar) h0 h1
          (by ring)
    have hFz_sub : TauCeti.compositeObj f g z - optVal f g ≤
        (1 - (t k)⁻¹) * (TauCeti.compositeObj f g (x k) - optVal f g) := by
      cases k with
      | zero =>
        have hz0 : z = xStar := by simp [z, ht.zero_eq]
        rw [hz0, hF.compositeObj_eq_optVal_of_mem_optSet hxStar, ht.zero_eq]
        simp
      | succ m =>
        have h0 : 0 ≤ 1 - (t (m + 1))⁻¹ :=
          sub_nonneg.mpr (inv_le_one_of_one_le₀ (ht.one_le (m + 1)))
        have h1 : 0 ≤ (t (m + 1))⁻¹ := inv_nonneg.mpr (ht.nonneg (m + 1))
        have hconv := hF.convexOn_compositeObj.2 (hgx m) (hF.g_ne_top_of_mem_optSet hxStar)
          h0 h1 (by ring)
        rw [smul_eq_mul, smul_eq_mul, hF.compositeObj_eq_optVal_of_mem_optSet hxStar] at hconv
        dsimp only [z]
        linarith
    have hyz : y k - z = (t k)⁻¹ • (v k - xStar) := by
      rw [hy_v k]; dsimp only [z]; simp only [smul_sub]; abel
    have hxz : x (k + 1) - z = (t k)⁻¹ • (v (k + 1) - xStar) := by
      rw [hx_v k]; dsimp only [z]; simp only [smul_sub]; abel
    have hdesc := hineq z hgz
    have hγL' : 0 ≤ 1 - γ * L := by
      have hposL := hF.pos_L
      rw [le_div_iff₀ hposL] at hγL
      linarith
    have hnorm_y : ‖y k - z‖ ^ 2 = ‖v k - xStar‖ ^ 2 / t k ^ 2 := by
      rw [hyz, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht.nonneg k)), mul_pow, inv_pow,
        div_eq_inv_mul]
    have hnorm_x : ‖x (k + 1) - z‖ ^ 2 = ‖v (k + 1) - xStar‖ ^ 2 / t k ^ 2 := by
      rw [hxz, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht.nonneg k)), mul_pow, inv_pow,
        div_eq_inv_mul]
    have hinner_err : ⟪x (k + 1) - z, e_k - γ • b k⟫ ≤
        ((δ₂ k + γ * ‖b k‖) / t k) * ‖v (k + 1) - xStar‖ := by
      have htk_inv : 0 ≤ (t k)⁻¹ := inv_nonneg.mpr (ht.nonneg k)
      have hbd : 0 ≤ δ₂ k + γ * ‖b k‖ := add_nonneg hδ₂ (mul_nonneg hγ.le (norm_nonneg _))
      calc ⟪x (k + 1) - z, e_k - γ • b k⟫
          ≤ ‖x (k + 1) - z‖ * ‖e_k - γ • b k‖ := real_inner_le_norm _ _
        _ ≤ ((t k)⁻¹ * ‖v (k + 1) - xStar‖) * (δ₂ k + γ * ‖b k‖) := by
            refine mul_le_mul ?_ ?_ (norm_nonneg _)
              (mul_nonneg htk_inv (norm_nonneg _))
            · rw [hxz, norm_smul, Real.norm_of_nonneg htk_inv]
            · calc ‖e_k - γ • b k‖ ≤ ‖e_k‖ + ‖γ • b k‖ := norm_sub_le _ _
                _ = ‖e_k‖ + γ * ‖b k‖ := by rw [norm_smul, Real.norm_of_nonneg hγ.le]
                _ ≤ δ₂ k + γ * ‖b k‖ := by linarith
        _ = ((δ₂ k + γ * ‖b k‖) / t k) * ‖v (k + 1) - xStar‖ := by
            rw [div_eq_mul_inv]; ring
    have hdrop : -(1 - γ * L) * ‖y k - x (k + 1)‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγL') (sq_nonneg _)
    have hscaled : 2 * γ * t k ^ 2 * (TauCeti.compositeObj f g (x (k + 1)) - optVal f g) +
        ‖v (k + 1) - xStar‖ ^ 2 ≤
        2 * γ * (t k ^ 2 * (1 - (t k)⁻¹)) * (TauCeti.compositeObj f g (x k) - optVal f g) +
          ‖v k - xStar‖ ^ 2 + 2 * t k * (δ₂ k + γ * ‖b k‖) * ‖v (k + 1) - xStar‖ +
          t k ^ 2 * δ₁ k ^ 2 := by
      have hcomb : 2 * γ * ((TauCeti.compositeObj f g (x (k + 1)) - optVal f g) -
          (TauCeti.compositeObj f g z - optVal f g)) ≤
          ‖v k - xStar‖ ^ 2 / t k ^ 2 - ‖v (k + 1) - xStar‖ ^ 2 / t k ^ 2 +
            2 * ((δ₂ k + γ * ‖b k‖) / t k) * ‖v (k + 1) - xStar‖ + δ₁ k ^ 2 := by
        have hsub_eq : TauCeti.compositeObj f g (x (k + 1)) - TauCeti.compositeObj f g z =
            (TauCeti.compositeObj f g (x (k + 1)) - optVal f g) -
              (TauCeti.compositeObj f g z - optVal f g) := by ring
        rw [← hsub_eq]
        linarith [hdesc, hnorm_y, hnorm_x, hinner_err, hdrop]
      have hmul_t := mul_le_mul_of_nonneg_left hcomb (sq_nonneg (t k))
      have ht_ne : t k ≠ 0 := ht.ne_zero k
      have hL_eq : t k ^ 2 * (2 * γ * ((TauCeti.compositeObj f g (x (k + 1)) - optVal f g) -
          (TauCeti.compositeObj f g z - optVal f g))) =
          2 * γ * t k ^ 2 * (TauCeti.compositeObj f g (x (k + 1)) - optVal f g) -
            2 * γ * t k ^ 2 * (TauCeti.compositeObj f g z - optVal f g) := by ring
      have hR_eq : t k ^ 2 * (‖v k - xStar‖ ^ 2 / t k ^ 2 - ‖v (k + 1) - xStar‖ ^ 2 / t k ^ 2 +
          2 * ((δ₂ k + γ * ‖b k‖) / t k) * ‖v (k + 1) - xStar‖ + δ₁ k ^ 2) =
          ‖v k - xStar‖ ^ 2 - ‖v (k + 1) - xStar‖ ^ 2 +
            2 * t k * (δ₂ k + γ * ‖b k‖) * ‖v (k + 1) - xStar‖ + t k ^ 2 * δ₁ k ^ 2 := by
        field_simp
      rw [hL_eq, hR_eq] at hmul_t
      have hFz_scaled := mul_le_mul_of_nonneg_left hFz_sub
        (show 0 ≤ 2 * γ * t k ^ 2 by positivity)
      linarith
    have hE_prev :
        2 * γ * (t k ^ 2 * (1 - (t k)⁻¹)) * (TauCeti.compositeObj f g (x k) - optVal f g) +
          ‖v k - xStar‖ ^ 2 ≤ E xStar k := by
      cases k with
      | zero => simp [E, ht.zero_eq]
      | succ m =>
        have hsq_le : t (m + 1) ^ 2 * (1 - (t (m + 1))⁻¹) ≤ t m ^ 2 := by
          have ht_ne : t (m + 1) ≠ 0 := ht.ne_zero (m + 1)
          have hid : t (m + 1) ^ 2 * (1 - (t (m + 1))⁻¹) = t (m + 1) ^ 2 - t (m + 1) := by
            field_simp
          rw [hid]
          exact ht.sq_sub_le m
        have hr : 0 ≤ TauCeti.compositeObj f g (x (m + 1)) - optVal f g :=
          sub_nonneg.mpr (hF.optVal_le_compositeObj (hgx m))
        dsimp only [E]
        gcongr
    have hv_sqrt : ‖v (k + 1) - xStar‖ ≤ Real.sqrt (E xStar (k + 1)) := by
      have hle : ‖v (k + 1) - xStar‖ ^ 2 ≤ E xStar (k + 1) := by
        have hr : 0 ≤ TauCeti.compositeObj f g (x (k + 1)) - optVal f g :=
          sub_nonneg.mpr (hF.optVal_le_compositeObj (hgx k))
        dsimp only [E]
        linarith [show 0 ≤ 2 * γ * t k ^ 2 * (TauCeti.compositeObj f g (x (k + 1)) - optVal f g)
          by positivity]
      exact Real.le_sqrt_of_sq_le hle
    have hlam_mul : 2 * t k * (δ₂ k + γ * ‖b k‖) * ‖v (k + 1) - xStar‖ ≤
        lam k * Real.sqrt (E xStar (k + 1)) :=
      mul_le_mul_of_nonneg_left hv_sqrt (hlam k)
    dsimp only [E] at hE_prev ⊢
    change 2 * γ * t k ^ 2 * (TauCeti.compositeObj f g (x (k + 1)) - optVal f g) +
        ‖v (k + 1) - xStar‖ ^ 2 ≤ E xStar k + lam k * Real.sqrt (E xStar (k + 1)) + xi k
    linarith
  have hpart1 : ∀ xStar ∈ optSet f g, ∀ k : ℕ, 1 ≤ k →
      TauCeti.compositeObj f g (x k) - optVal f g ≤
        (1 / (2 * γ * t (k - 1) ^ 2)) *
          (‖x 0 - xStar‖ + 2 * ∑ i ∈ range k, t i * (δ₂ i + γ * ‖b i‖) +
            Real.sqrt (∑ i ∈ range k, t i ^ 2 * δ₁ i ^ 2)) ^ 2 := by
    intro xStar hxStar k hk
    cases k with
    | zero => exact absurd hk (by decide)
    | succ m =>
      rw [Nat.add_sub_cancel]
      have hbound := recurrence_sqrt_bound (hE_nonneg xStar) hlam hxi (hE_rec xStar hxStar)
        m (m + 1) le_rfl
      have hE0 : Real.sqrt (E xStar 0) = ‖x 0 - xStar‖ := by
        simp [E, hv0, Real.sqrt_sq (norm_nonneg _)]
      have hsum_lam : ∑ j ∈ range (m + 1), lam j =
          2 * ∑ i ∈ range (m + 1), t i * (δ₂ i + γ * ‖b i‖) := by
        dsimp [lam]
        simp_rw [mul_assoc]
        rw [← mul_sum]
      rw [hE0, hsum_lam] at hbound
      have hr_le : 2 * γ * t m ^ 2 * (TauCeti.compositeObj f g (x (m + 1)) - optVal f g) ≤
          E xStar (m + 1) := by
        dsimp only [E]; linarith [sq_nonneg ‖v (m + 1) - xStar‖]
      have hden_pos : 0 < 2 * γ * t m ^ 2 := mul_pos (by positivity) (sq_pos_of_pos (ht.pos m))
      have hdiv := div_le_div_of_nonneg_right (hr_le.trans hbound) hden_pos.le
      rw [mul_div_cancel_left₀ _ hden_pos.ne'] at hdiv
      simpa only [one_div, inv_mul_eq_div] using hdiv
  refine ⟨hpart1, fun ht_top hlam_base hxi_sum ↦ ?_⟩
  have hlam_sum : Summable lam := by
    simpa [lam, mul_assoc] using hlam_base.mul_left 2
  have hE_conv : ∀ xStar ∈ optSet f g, ∃ l ≥ 0, Tendsto (E xStar) atTop (𝓝 l) :=
    fun xStar hxStar ↦ recurrence_sqrt_tendsto (hE_nonneg xStar) hlam hxi hlam_sum hxi_sum
      (hE_rec xStar hxStar)
  have hrate : ∀ xStar ∈ optSet f g, ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k →
      TauCeti.compositeObj f g (x k) - optVal f g ≤ C / t (k - 1) ^ 2 := by
    intro xStar hxStar
    let C : ℝ :=
      (‖x 0 - xStar‖ + 2 * (∑' i, t i * (δ₂ i + γ * ‖b i‖)) +
        Real.sqrt (∑' i, t i ^ 2 * δ₁ i ^ 2)) ^ 2 / (2 * γ)
    refine ⟨C, by positivity, fun k hk ↦ ?_⟩
    have hp := hpart1 xStar hxStar k hk
    have hnonneg₁ : ∀ i, 0 ≤ t i * (δ₂ i + γ * ‖b i‖) := fun i ↦
      mul_nonneg (ht.nonneg i) (add_nonneg (hstep i).2.1 (by positivity))
    have hs1 : ∑ i ∈ range k, t i * (δ₂ i + γ * ‖b i‖) ≤ ∑' i, t i * (δ₂ i + γ * ‖b i‖) :=
      hlam_base.sum_le_tsum (range k) fun i _ ↦ hnonneg₁ i
    have hs2 : ∑ i ∈ range k, t i ^ 2 * δ₁ i ^ 2 ≤ ∑' i, t i ^ 2 * δ₁ i ^ 2 :=
      hxi_sum.sum_le_tsum (range k) fun i _ ↦ hxi i
    have hbase : ‖x 0 - xStar‖ + 2 * ∑ i ∈ range k, t i * (δ₂ i + γ * ‖b i‖) +
          Real.sqrt (∑ i ∈ range k, t i ^ 2 * δ₁ i ^ 2) ≤
        ‖x 0 - xStar‖ + 2 * (∑' i, t i * (δ₂ i + γ * ‖b i‖)) +
          Real.sqrt (∑' i, t i ^ 2 * δ₁ i ^ 2) := by
      linarith [Real.sqrt_le_sqrt hs2]
    have hbase0 : 0 ≤ ‖x 0 - xStar‖ + 2 * ∑ i ∈ range k, t i * (δ₂ i + γ * ‖b i‖) +
        Real.sqrt (∑ i ∈ range k, t i ^ 2 * δ₁ i ^ 2) := by
      refine add_nonneg (add_nonneg (norm_nonneg _) ?_) (Real.sqrt_nonneg _)
      exact mul_nonneg (by positivity) (sum_nonneg fun i _ ↦ hnonneg₁ i)
    have hsq := pow_le_pow_left₀ hbase0 hbase 2
    have hden : 0 < 2 * γ * t (k - 1) ^ 2 :=
      mul_pos (by positivity) (sq_pos_of_pos (ht.pos (k - 1)))
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 1 / (2 * γ * t (k - 1) ^ 2))
    refine hp.trans (hmul.trans_eq ?_)
    dsimp only [C]
    ring
  refine ⟨hrate, ?_⟩
  obtain ⟨xStar₀, hxStar₀⟩ := hF.nonempty_optSet
  obtain ⟨l₀, _, hl₀⟩ := hE_conv xStar₀ hxStar₀
  have hE0_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ k, E xStar₀ k ≤ M := by
    obtain ⟨B, hB⟩ := hl₀.bddAbove_range
    refine ⟨max B 0, le_max_right _ _, fun k ↦ (hB (mem_range_self k)).trans (le_max_left _ _)⟩
  obtain ⟨M, _, hEM⟩ := hE0_bdd
  have hF_lim :
      Tendsto (fun k ↦ TauCeti.compositeObj f g (x (k + 1)) - optVal f g) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun k ↦ M / (2 * γ * t k ^ 2))
      (fun k ↦ sub_nonneg.mpr (hF.optVal_le_compositeObj (hgx k))) ?_ ?_
    · intro k
      have hr : 2 * γ * t k ^ 2 * (TauCeti.compositeObj f g (x (k + 1)) - optVal f g) ≤
          E xStar₀ (k + 1) := by
        dsimp only [E]; linarith [sq_nonneg ‖v (k + 1) - xStar₀‖]
      have hden : 0 < 2 * γ * t k ^ 2 := mul_pos (by positivity) (sq_pos_of_pos (ht.pos k))
      exact (mul_div_cancel_left₀ _ hden.ne').symm.trans_le
        (div_le_div_of_nonneg_right (hr.trans (hEM (k + 1))) hden.le)
    · have ht_sq : Tendsto (fun k ↦ 2 * γ * t k ^ 2) atTop atTop :=
        ((tendsto_pow_atTop (two_ne_zero)).comp ht_top).const_mul_atTop (by positivity)
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := M)).div_atTop ht_sq
  have hv_bdd : ∃ Mv : ℝ, ∀ k, ‖v k‖ ≤ Mv := by
    refine ⟨Real.sqrt M + ‖xStar₀‖, fun k ↦ ?_⟩
    have hsq : ‖v k - xStar₀‖ ^ 2 ≤ M := by
      cases k with
      | zero => exact hEM 0
      | succ m =>
        have hr : 0 ≤ TauCeti.compositeObj f g (x (m + 1)) - optVal f g :=
          sub_nonneg.mpr (hF.optVal_le_compositeObj (hgx m))
        calc ‖v (m + 1) - xStar₀‖ ^ 2
            ≤ 2 * γ * t m ^ 2 * (TauCeti.compositeObj f g (x (m + 1)) - optVal f g) +
                ‖v (m + 1) - xStar₀‖ ^ 2 := by
              linarith [show 0 ≤ 2 * γ * t m ^ 2 *
                (TauCeti.compositeObj f g (x (m + 1)) - optVal f g) by positivity]
          _ = E xStar₀ (m + 1) := rfl
          _ ≤ M := hEM (m + 1)
    have hnorm : ‖v k - xStar₀‖ ≤ Real.sqrt M := Real.le_sqrt_of_sq_le hsq
    calc ‖v k‖ = ‖(v k - xStar₀) + xStar₀‖ := by congr 1; abel
      _ ≤ ‖v k - xStar₀‖ + ‖xStar₀‖ := norm_add_le _ _
      _ ≤ Real.sqrt M + ‖xStar₀‖ := by linarith
  have hv_inner : ∀ x₁ ∈ optSet f g, ∀ x₂ ∈ optSet f g,
      ∃ β : ℝ, Tendsto (fun k ↦ ⟪v k, x₂ - x₁⟫) atTop (𝓝 β) := by
    intro x₁ hx₁ x₂ hx₂
    obtain ⟨l₁, _, hl₁⟩ := hE_conv x₁ hx₁
    obtain ⟨l₂, _, hl₂⟩ := hE_conv x₂ hx₂
    refine ⟨(l₁ - l₂ - (‖x₁‖ ^ 2 - ‖x₂‖ ^ 2)) / 2, ?_⟩
    have hdiff : ∀ k : ℕ, ⟪v k, x₂ - x₁⟫ =
        ((E x₁ k - E x₂ k) - (‖x₁‖ ^ 2 - ‖x₂‖ ^ 2)) / 2 := by
      intro k
      have hpol : ‖v k - x₁‖ ^ 2 - ‖v k - x₂‖ ^ 2 =
          2 * ⟪v k, x₂ - x₁⟫ + ‖x₁‖ ^ 2 - ‖x₂‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_right]
        ring
      have hE_eq : E x₁ k - E x₂ k = ‖v k - x₁‖ ^ 2 - ‖v k - x₂‖ ^ 2 := by
        cases k with
        | zero => rfl
        | succ m => dsimp only [E]; ring
      rw [hE_eq, hpol]
      ring
    simp_rw [hdiff]
    exact (((hl₁.sub hl₂).sub tendsto_const_nhds).div_const 2)
  exact weak_converge_of_energy_diff hF ht ht_top hgx hF_lim hy_v (detFistaV_succ_eq_sub t x y)
    hv_bdd hv_bdd hv_inner

end DeterministicHelpers

/-! ### Theorem 3.6 -/

section DeterministicFISTATheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Nonasymptotic objective-value rate for deterministic inexact FISTA:** under
`IsCompositeAssump` and `IsInexactFISTA` with `γ ≤ 1 / L`, there exist error-splitting sequences
`δ₁, δ₂ : ℕ → ℝ` (independent of `x_*` and `k`) with `0 ≤ δ₁ k`, `0 ≤ δ₂ k`, and
`δ₁ k ^ 2 + δ₂ k ^ 2 ≤ δ k ^ 2` such that for every minimizer `x_* ∈ optSet f g` and `k ≥ 1`,
`F(x_k) - F_* ≤ (1 / (2 γ t_{k-1}^2)) *`
`(‖x_0 - x_*‖ + 2 ∑_{i < k} t_i (δ_{2,i} + γ ‖b_i‖) + √(∑_{i < k} t_i^2 δ_{1,i}^2))^2`. -/
theorem inexactFISTA_rate {L : ℝ} {f : H → ℝ} {g : H → EReal}
    (hF : IsCompositeAssump L f g) {γ : ℝ} {t δ : ℕ → ℝ} {b x y : ℕ → H}
    (halg : IsInexactFISTA f g γ t δ b x y) (hγL : γ ≤ 1 / L) :
    ∃ δ₁ δ₂ : ℕ → ℝ, (∀ k, 0 ≤ δ₁ k ∧ 0 ≤ δ₂ k ∧ δ₁ k ^ 2 + δ₂ k ^ 2 ≤ δ k ^ 2) ∧
      ∀ xStar ∈ optSet f g, ∀ k : ℕ, 1 ≤ k →
        TauCeti.compositeObj f g (x k) - optVal f g ≤
          (1 / (2 * γ * t (k - 1) ^ 2)) *
            (‖x 0 - xStar‖ + 2 * ∑ i ∈ range k, t i * (δ₂ i + γ * ‖b i‖) +
              Real.sqrt (∑ i ∈ range k, t i ^ 2 * δ₁ i ^ 2)) ^ 2 := by
  have hprop : ∀ k, ∃ δ₁ δ₂ : ℝ, 0 ≤ δ₁ ∧ 0 ≤ δ₂ ∧ δ₁ ^ 2 + δ₂ ^ 2 ≤ δ k ^ 2 ∧
      ∃ e : H, ‖e‖ ≤ δ₂ ∧
        γ⁻¹ • (y k + e - x (k + 1)) - gradient f (y k) - b k ∈
          TauCeti.epsSubdifferential (innerₗ H) g (δ₁ ^ 2 / (2 * γ)) (x (k + 1)) := by
    intro k
    obtain ⟨δ₁, δ₂, hδ₁, hδ₂, hsum, e, he, heps⟩ :=
      exists_inexactProx_scaled_epsSubdiff hF.proper_g hF.convex_g hF.lsc_g halg.pos_gamma
        (halg.x_succ k)
    refine ⟨δ₁, δ₂, hδ₁, hδ₂, hsum, e, he, ?_⟩
    have heq : γ⁻¹ • (y k - γ • (gradient f (y k) + b k) + e - x (k + 1)) =
        γ⁻¹ • (y k + e - x (k + 1)) - gradient f (y k) - b k := by
      have hre : y k - γ • (gradient f (y k) + b k) + e - x (k + 1) =
          (y k + e - x (k + 1)) - γ • (gradient f (y k) + b k) := by abel
      rw [hre, smul_sub, smul_smul, inv_mul_cancel₀ halg.pos_gamma.ne', one_smul]
      abel
    rwa [heq] at heps
  choose δ₁ δ₂ hδ₁ hδ₂ hsum hrest using hprop
  refine ⟨δ₁, δ₂, fun k ↦ ⟨hδ₁ k, hδ₂ k, hsum k⟩, ?_⟩
  exact (inexactFISTA_epsSubdiff_core hF halg.pos_gamma hγL halg.weights halg.y_zero
    halg.y_succ (fun k ↦ ⟨hδ₁ k, hδ₂ k, hrest k⟩)).1

/-- **Weak iterate convergence and `O(1 / t_{k-1}^2)` rate for deterministic inexact FISTA:**
under `IsCompositeAssump` and `IsInexactFISTA` with `γ ≤ 1 / L`, if `t k → +∞` and `(t_k δ_k)`
and `(t_k ‖b_k‖)` are summable, then `F(x_k) - F_* = O(1 / t_{k-1}^2)` and both `(x_k)` and `(y_k)`
converge weakly to a common minimizer `x_* ∈ optSet f g`. -/
theorem inexactFISTA_converge {L : ℝ} {f : H → ℝ} {g : H → EReal}
    (hF : IsCompositeAssump L f g) {γ : ℝ} {t δ : ℕ → ℝ} {b x y : ℕ → H}
    (halg : IsInexactFISTA f g γ t δ b x y) (hγL : γ ≤ 1 / L)
    (ht_top : Tendsto t atTop atTop)
    (hδ_sum : Summable (fun k ↦ t k * δ k)) (hb_sum : Summable (fun k ↦ t k * ‖b k‖)) :
    (∀ xStar ∈ optSet f g, ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k →
      TauCeti.compositeObj f g (x k) - optVal f g ≤ C / t (k - 1) ^ 2) ∧
    (fun k ↦ TauCeti.compositeObj f g (x k) - optVal f g) =O[atTop]
      (fun k ↦ (t (k - 1) ^ 2)⁻¹) ∧
    ∃ xStar ∈ optSet f g,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  have hprop : ∀ k, ∃ δ₁ δ₂ : ℝ, 0 ≤ δ₁ ∧ 0 ≤ δ₂ ∧ δ₁ ^ 2 + δ₂ ^ 2 ≤ δ k ^ 2 ∧
      ∃ e : H, ‖e‖ ≤ δ₂ ∧
        γ⁻¹ • (y k + e - x (k + 1)) - gradient f (y k) - b k ∈
          TauCeti.epsSubdifferential (innerₗ H) g (δ₁ ^ 2 / (2 * γ)) (x (k + 1)) := by
    intro k
    obtain ⟨δ₁, δ₂, hδ₁, hδ₂, hsum, e, he, heps⟩ :=
      exists_inexactProx_scaled_epsSubdiff hF.proper_g hF.convex_g hF.lsc_g halg.pos_gamma
        (halg.x_succ k)
    refine ⟨δ₁, δ₂, hδ₁, hδ₂, hsum, e, he, ?_⟩
    have heq : γ⁻¹ • (y k - γ • (gradient f (y k) + b k) + e - x (k + 1)) =
        γ⁻¹ • (y k + e - x (k + 1)) - gradient f (y k) - b k := by
      have hre : y k - γ • (gradient f (y k) + b k) + e - x (k + 1) =
          (y k + e - x (k + 1)) - γ • (gradient f (y k) + b k) := by abel
      rw [hre, smul_sub, smul_smul, inv_mul_cancel₀ halg.pos_gamma.ne', one_smul]
      abel
    rwa [heq] at heps
  choose δ₁ δ₂ hδ₁ hδ₂ hsum hrest using hprop
  have hδ₁_le : ∀ k, δ₁ k ≤ δ k := fun k ↦ by
    have hsq : δ₁ k ^ 2 ≤ δ k ^ 2 := by linarith [hsum k, sq_nonneg (δ₂ k)]
    exact (abs_le_of_sq_le_sq' hsq (halg.nonneg_delta k)).2
  have hδ₂_le : ∀ k, δ₂ k ≤ δ k := fun k ↦ by
    have hsq : δ₂ k ^ 2 ≤ δ k ^ 2 := by linarith [hsum k, sq_nonneg (δ₁ k)]
    exact (abs_le_of_sq_le_sq' hsq (halg.nonneg_delta k)).2
  have hlam_sum : Summable (fun k ↦ t k * (δ₂ k + γ * ‖b k‖)) := by
    have h1 : Summable (fun k ↦ t k * δ₂ k) :=
      Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (halg.weights.nonneg k) (hδ₂ k))
        (fun k ↦ mul_le_mul_of_nonneg_left (hδ₂_le k) (halg.weights.nonneg k)) hδ_sum
    have h2 : Summable (fun k ↦ t k * (γ * ‖b k‖)) := by
      simpa only [mul_left_comm] using hb_sum.mul_left γ
    simpa only [mul_add] using h1.add h2
  have hxi_sum : Summable (fun k ↦ t k ^ 2 * δ₁ k ^ 2) := by
    have hzero := hδ_sum.tendsto_atTop_zero
    obtain ⟨N, hN⟩ :=
      eventually_atTop.mp (hzero.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < 1)))
    have hsq_sum : Summable (fun k ↦ (t k * δ k) ^ 2) := by
      refine (summable_nat_add_iff N).mp ?_
      refine Summable.of_nonneg_of_le (fun k ↦ sq_nonneg _) (fun k ↦ ?_)
        ((summable_nat_add_iff N).mpr hδ_sum)
      have h0 : 0 ≤ t (k + N) * δ (k + N) :=
        mul_nonneg (halg.weights.nonneg _) (halg.nonneg_delta _)
      have h1 : t (k + N) * δ (k + N) ≤ 1 := hN (k + N) (Nat.le_add_left _ _)
      nlinarith
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hsq_sum
    have hle : t k * δ₁ k ≤ t k * δ k :=
      mul_le_mul_of_nonneg_left (hδ₁_le k) (halg.weights.nonneg k)
    have h0 : 0 ≤ t k * δ₁ k := mul_nonneg (halg.weights.nonneg k) (hδ₁ k)
    calc t k ^ 2 * δ₁ k ^ 2 = (t k * δ₁ k) ^ 2 := by ring
      _ ≤ (t k * δ k) ^ 2 := pow_le_pow_left₀ h0 hle 2
  obtain ⟨hrate, hxStar, hx_weak, hy_weak⟩ :=
    (inexactFISTA_epsSubdiff_core hF halg.pos_gamma hγL halg.weights halg.y_zero
      halg.y_succ (fun k ↦ ⟨hδ₁ k, hδ₂ k, hrest k⟩)).2 ht_top hlam_sum hxi_sum
  have hbigO : (fun k ↦ TauCeti.compositeObj f g (x k) - optVal f g) =O[atTop]
      (fun k ↦ (t (k - 1) ^ 2)⁻¹) := by
    obtain ⟨x₀Star, hx₀Star⟩ := hF.nonempty_optSet
    obtain ⟨C, _, hC⟩ := hrate x₀Star hx₀Star
    refine IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    cases k with
    | zero => exact absurd hk (by decide)
    | succ m =>
      have hg_m : g (x (m + 1)) ≠ ⊤ := halg.g_x_succ_ne_top hF.proper_g m
      have h0 : 0 ≤ TauCeti.compositeObj f g (x (m + 1)) - optVal f g :=
        sub_nonneg.mpr (hF.optVal_le_compositeObj hg_m)
      have hinv0 : 0 ≤ (t m ^ 2)⁻¹ := by positivity
      rw [Nat.add_sub_cancel, Real.norm_of_nonneg h0, Real.norm_of_nonneg hinv0, ← div_eq_mul_inv]
      exact hC (m + 1) hk
  exact ⟨hrate, hbigO, hxStar, hx_weak, hy_weak⟩

end DeterministicFISTATheorem

end Papers.arxiv_2511_12665

end
