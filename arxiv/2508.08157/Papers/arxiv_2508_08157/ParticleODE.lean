/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young-Pil Choi, Chiara Cicolani, Cristina
   Pignotti, "Time-delayed opinion dynamics with leader-follower interactions: consensus,
   stability, and mean-field limits", arXiv:2508.08157, https://arxiv.org/abs/2508.08157, DOI:
   https://doi.org/10.4310/CMS.260326190826. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.RetardedEquation
public import Papers.arxiv_2508_08157.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Particle ODE Well-Posedness, A Priori Bounds, and Leader Regularity

Global existence, uniqueness, uniform a priori radius bounds, and `C¹` leader regularity for
the time-delayed Hegselmann--Krause leader-follower particle ODE system (`\eqref{eqA}`) and the
autonomous delayed leader subsystem (`\eqref{pde1}`) on `EuclideanSpace ℝ (Fin d)`
(arXiv:2508.08157):

1. **A priori uniform norm bounds**: `particleInitRadius_eq_of_isParticleSol`,
   `norm_le_leaderInitRadius_of_isLeaderSolOn`, and
   `norm_le_particleInitRadius_of_isParticleSol`.
2. **Interaction Lipschitz bounds and coupled particle well-posedness**:
   `norm_kernelInteraction_sub_le`,
   `norm_particleLeaderRHS_sub_le`,
   `norm_particleFollowerRHS_sub_le`,
   `hasDerivWithinAt_particleLeader_of_isParticleSol`,
   `hasDerivWithinAt_particleFollower_of_isParticleSol`,
   `exists_isParticleSol`, `eq_of_isParticleSol`,
   `eq_of_isParticleSol_of_eqOn`, and `existsUnique_isParticleSol`.
3. **Leader subsystem well-posedness and `C¹` regularity**:
   `isParticleSol_leader_toIsLeaderSolOn`,
   `exists_global_isLeaderSolOn`, `exists_isLeaderSolOn`,
   `eqOn_of_isLeaderSolOn`, and `contDiffOn_of_isLeaderSolOn`.
4. **Intended-domain non-vacuity witness**:
   `existsUnique_isParticleSol_concreteWitness`.

## Main declarations

* `norm_le_leaderInitRadius_of_isLeaderSolOn`,
  `norm_le_particleInitRadius_of_isParticleSol`.
* `norm_kernelInteraction_sub_le`,
  `norm_particleLeaderRHS_sub_le`,
  `exists_isParticleSol`, `eq_of_isParticleSol`,
  `existsUnique_isParticleSol`.
* `isParticleSol_leader_toIsLeaderSolOn`,
  `exists_global_isLeaderSolOn`, `exists_isLeaderSolOn`,
  `eqOn_of_isLeaderSolOn`, `contDiffOn_of_isLeaderSolOn`.
* `existsUnique_isParticleSol_concreteWitness`.

## Source correspondence

* Section 1 (`\label{sec1}`): `\eqref{eqA}`, `\eqref{weight}`, `\eqref{ic1A}`, `\eqref{ic2A}`,
  `\eqref{pde1}`, Theorem `\ref{1.7}` (`\bar y_i \in C^1([0, T))`).
* Section 2 (`\label{sec2}`): Lemma `\ref{4}` (`|x_i(t)| \le C_0`, `|y_i(t)| \le C_0`).
* Section 3 (`\label{sec3}`): `C_0^y`, leader ODE well-posedness in the proof of Theorem
  `\ref{1.7}`.

## Formalization Notes

None in this module (see `Papers/arxiv-2508.08157/README.md` for downstream notes).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2508_08157

open Filter Function MeasureTheory Metric Set Topology
open scoped NNReal

/-! ### 1. A Priori Uniform Norm Bounds -/

section AprioriBounds

private lemma two_mul_inner_sub_le_sq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {R : ℝ} {z x : E} (hz : ‖z‖ ≤ R) :
    2 * inner ℝ (z - x) x ≤ R ^ 2 - ‖x‖ ^ 2 := by
  have h1 : 2 * inner ℝ (z - x) x = ‖z‖ ^ 2 - ‖x‖ ^ 2 - ‖z - x‖ ^ 2 := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, norm_sub_sq_real]
    ring
  have h2 : ‖z‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg z]
  nlinarith [sq_nonneg ‖z - x‖]

private lemma two_mul_inner_avg_kernel_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {w : Fin n → ℝ} {z : Fin n → E} {x : E} {K R : ℝ}
    (hK : 0 ≤ K) (hw : ∀ j, 0 ≤ w j ∧ w j ≤ K) (hz : ∀ j, ‖z j‖ ≤ R) (hx : ‖x‖ ≤ R) :
    2 * inner ℝ (((n : ℝ)⁻¹) • ∑ j : Fin n, w j • (z j - x)) x ≤ K * (R ^ 2 - ‖x‖ ^ 2) := by
  have hsq : 0 ≤ R ^ 2 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using mul_nonneg hK hsq
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    rw [real_inner_smul_left, sum_inner, Finset.mul_sum, Finset.mul_sum]
    have hsum : ∑ j : Fin n, 2 * ((n : ℝ)⁻¹ * inner ℝ (w j • (z j - x)) x) =
        (n : ℝ)⁻¹ * ∑ j : Fin n, w j * (2 * inner ℝ (z j - x) x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_left]
      ring
    calc
      ∑ j : Fin n, 2 * ((n : ℝ)⁻¹ * inner ℝ (w j • (z j - x)) x)
          = (n : ℝ)⁻¹ * ∑ j : Fin n, w j * (2 * inner ℝ (z j - x) x) := hsum
      _ ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, w j * (R ^ 2 - ‖x‖ ^ 2) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
              (inv_nonneg.2 hn_pos.le)
            exact mul_le_mul_of_nonneg_left (two_mul_inner_sub_le_sq_sub (hz j)) (hw j).1
      _ ≤ (n : ℝ)⁻¹ * ∑ _j : Fin n, K * (R ^ 2 - ‖x‖ ^ 2) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
              (inv_nonneg.2 hn_pos.le)
            exact mul_le_mul_of_nonneg_right (hw j).2 hsq
      _ = K * (R ^ 2 - ‖x‖ ^ 2) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hn_pos.ne', one_mul]

private lemma exp_norm_sq_antitone_contradiction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : ℝ → E} {s₀ R K : ℝ} (hs₀ : 0 < s₀)
    (hf_cont : ContinuousOn f (Icc 0 s₀)) (hf0 : ‖f 0‖ < R) (hfs₀ : ‖f s₀‖ = R)
    (hderiv : ∀ s ∈ Ioo 0 s₀,
      ∃ v : E, HasDerivAt f v s ∧ 2 * inner ℝ v (f s) ≤ K * (R ^ 2 - ‖f s‖ ^ 2)) :
    False := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (K * s) * (‖f s‖ ^ 2 - R ^ 2)
  have hg_cont : ContinuousOn g (Icc 0 s₀) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((hf_cont.norm.pow 2).sub continuousOn_const)
  have hg_diff : DifferentiableOn ℝ g (interior (Icc 0 s₀)) := by
    intro s hs
    rw [interior_Icc] at hs
    obtain ⟨v, hv, _⟩ := hderiv s hs
    have h_exp : HasDerivAt (fun t ↦ Real.exp (K * t)) (Real.exp (K * s) * K) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul K).exp
    have h_sq : HasDerivAt (fun t ↦ ‖f t‖ ^ 2 - R ^ 2) (2 * inner ℝ (f s) v) s := by
      simpa using hv.norm_sq.sub_const (R ^ 2)
    exact (h_exp.mul h_sq).differentiableAt.differentiableWithinAt
  have hg_nonpos : ∀ s ∈ interior (Icc 0 s₀), deriv g s ≤ 0 := by
    intro s hs
    rw [interior_Icc] at hs
    obtain ⟨v, hv, hv_le⟩ := hderiv s hs
    have h_exp : HasDerivAt (fun t ↦ Real.exp (K * t)) (Real.exp (K * s) * K) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul K).exp
    have h_sq : HasDerivAt (fun t ↦ ‖f t‖ ^ 2 - R ^ 2) (2 * inner ℝ (f s) v) s := by
      simpa using hv.norm_sq.sub_const (R ^ 2)
    change deriv ((fun t ↦ Real.exp (K * t)) * fun t ↦ ‖f t‖ ^ 2 - R ^ 2) s ≤ 0
    rw [(h_exp.mul h_sq).deriv]
    have h_alg : Real.exp (K * s) * K * (‖f s‖ ^ 2 - R ^ 2) +
          Real.exp (K * s) * (2 * inner ℝ (f s) v) =
        Real.exp (K * s) * (2 * inner ℝ v (f s) - K * (R ^ 2 - ‖f s‖ ^ 2)) := by
      rw [real_inner_comm (f s)]
      ring
    rw [h_alg]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.2 hv_le)
  have hg_anti : AntitoneOn g (Icc 0 s₀) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 s₀) hg_cont hg_diff hg_nonpos
  have hg_le : g s₀ ≤ g 0 := hg_anti ⟨le_rfl, hs₀.le⟩ ⟨hs₀.le, le_rfl⟩ hs₀.le
  have hgs₀ : g s₀ = 0 := by simp [g, hfs₀]
  have hg0 : g 0 < 0 := by
    have hsq0 : ‖f 0‖ ^ 2 < R ^ 2 := by nlinarith [norm_nonneg (f 0)]
    simpa [g] using hsq0
  linarith

private lemma isClosed_closedInterval_inter_exists_norm_ge {α E : Type*} [NormedAddCommGroup E]
    [Finite α] {f : α → ℝ → E} {a b C : ℝ} (hf : ∀ i, ContinuousOn (f i) (Icc a b)) :
    IsClosed {s ∈ Icc a b | ∃ i : α, C ≤ ‖f i s‖} := by
  classical
  have hset : {s ∈ Icc a b | ∃ i : α, C ≤ ‖f i s‖} =
      ⋃ i : α, Icc a b ∩ (fun s ↦ ‖f i s‖) ⁻¹' Ici C := by
    ext s
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_Ici]
    exact ⟨fun ⟨hs, i, hi⟩ ↦ ⟨i, hs, hi⟩, fun ⟨i, hs, hi⟩ ↦ ⟨hs, i, hi⟩⟩
  rw [hset]
  refine isClosed_iUnion_of_finite fun i ↦ ?_
  exact (hf i).norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici

private lemma finWindowRadius_congr {α E : Type*} [NormedAddCommGroup E]
    {f g : α → ℝ → E} {S : Set ℝ} (h : ∀ i, EqOn (f i) (g i) S) :
    finWindowRadius f S = finWindowRadius g S := by
  rw [finWindowRadius_def, finWindowRadius_def]
  congr 1
  ext r
  constructor
  · rintro ⟨i, s, hs, rfl⟩
    exact ⟨i, s, hs, by rw [h i hs]⟩
  · rintro ⟨i, s, hs, rfl⟩
    exact ⟨i, s, hs, by rw [h i hs]⟩

private lemma norm_le_window_of_lt_on_Ioo {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    {τ s₀ C₀ M : ℝ} (hs₀ : 0 < s₀) (hcont : ContinuousAt f s₀)
    (hinit : ∀ u ∈ Icc (-τ) 0, ‖f u‖ ≤ C₀) (hCM : C₀ ≤ M)
    (hlt : ∀ s ∈ Ioo 0 s₀, ‖f s‖ < M) :
    ∀ u ∈ Icc (-τ) s₀, ‖f u‖ ≤ M := by
  intro u hu
  rcases le_or_gt u 0 with hu0 | hu0
  · exact (hinit u ⟨hu.1, hu0⟩).trans hCM
  · by_cases hus₀ : u < s₀
    · exact (hlt u ⟨hu0, hus₀⟩).le
    · have hueq : u = s₀ := le_antisymm hu.2 (not_lt.1 hus₀)
      rw [hueq]
      have hev : ∀ᶠ s in 𝓝[<] s₀, ‖f s‖ ≤ M :=
        Filter.eventually_of_mem (Ioo_mem_nhdsLT hs₀) fun s hs ↦ (hlt s hs).le
      exact le_of_tendsto (hcont.norm.tendsto.mono_left nhdsWithin_le_nhds) hev

/-- For any coupled particle solution, the initial radius evaluated on the trajectory agrees with
the initial radius evaluated on the prescribed initial histories. -/
theorem particleInitRadius_eq_of_isParticleSol {d m N : ℕ}
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {τ₁ τ₂ : ℝ}
    {y₀ y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
    {x₀ x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsParticleSol ψ φ ρ τ₁ τ₂ y₀ x₀ y x) :
    particleInitRadius (max τ₁ τ₂) y x = particleInitRadius (max τ₁ τ₂) y₀ x₀ := by
  obtain ⟨_, _, _, _, hy_eq, hx_eq⟩ := (isParticleSol_iff ..).1 hsol
  rw [particleInitRadius_def, particleInitRadius_def,
    finWindowRadius_congr fun j s hs ↦ hx_eq j s hs,
    finWindowRadius_congr fun i s hs ↦ hy_eq i s hs]

/-- **A priori uniform bound for leader solutions**: any solution of the delayed leader subsystem
on `[-τ₁, T)` with `0 ≤ τ₁` remains inside the closed ball of radius `leaderInitRadius τ₁ y₀`
throughout `[-τ₁, T)`. -/
theorem norm_le_leaderInitRadius_of_isLeaderSolOn {d m : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {τ₁ T : ℝ}
    {y₀ y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ : IsWeightKernel ψ) (hτ₁ : 0 ≤ τ₁)
    (hy₀ : ∀ i, ContinuousOn (y₀ i) (Icc (-τ₁) 0))
    (hy : IsLeaderSolOn ψ τ₁ y₀ T y) :
    ∀ i, ∀ t ∈ Ico (-τ₁) T, ‖y i t‖ ≤ leaderInitRadius τ₁ y₀ := by
  obtain ⟨hy_cont, hy_deriv, hy_eq⟩ := (isLeaderSolOn_iff ..).1 hy
  let C₀ : ℝ := leaderInitRadius τ₁ y₀
  have h_init : ∀ j, ∀ u ∈ Icc (-τ₁) 0, ‖y j u‖ ≤ C₀ := fun j u hu ↦ by
    rw [hy_eq j u hu]
    dsimp only [C₀]
    rw [leaderInitRadius_def]
    exact norm_le_finWindowRadius hy₀ hu
  intro i t ht
  by_cases ht0 : t ≤ 0
  · exact h_init i t ⟨ht.1, ht0⟩
  · have ht_pos : 0 < t := lt_of_not_ge ht0
    by_contra! h_lt
    let ε : ℝ := (‖y i t‖ - C₀) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    let A : Set ℝ := {s ∈ Icc 0 t | ∃ k : Fin m, C₀ + ε ≤ ‖y k s‖}
    have hsub : Icc 0 t ⊆ Ico (-τ₁) T := fun s hs ↦ ⟨by linarith [hs.1], hs.2.trans_lt ht.2⟩
    have hA_closed : IsClosed A :=
      isClosed_closedInterval_inter_exists_norm_ge fun k ↦ (hy_cont k).mono hsub
    have hA_ne : A.Nonempty := ⟨t, ⟨ht_pos.le, le_rfl⟩, i, by dsimp only [ε]; linarith⟩
    have hA_bdd : BddBelow A := ⟨0, fun _ hs ↦ hs.1.1⟩
    set s₀ : ℝ := sInf A
    obtain ⟨hs₀_Icc, k, hk_ge⟩ := hA_closed.csInf_mem hA_ne hA_bdd
    have hs₀_pos : 0 < s₀ := by
      refine lt_of_le_of_ne hs₀_Icc.1 (fun h0 ↦ ?_)
      have h0_le : ‖y k 0‖ ≤ C₀ := h_init k 0 ⟨neg_nonpos.2 hτ₁, le_rfl⟩
      rw [h0] at h0_le
      linarith
    have h_lt_on : ∀ j, ∀ s ∈ Ioo 0 s₀, ‖y j s‖ < C₀ + ε := fun j s hs ↦ by
      by_contra! hge
      exact (csInf_le hA_bdd ⟨⟨hs.1.le, hs.2.le.trans hs₀_Icc.2⟩, j, hge⟩).not_gt hs.2
    have h_le_window : ∀ j, ∀ u ∈ Icc (-τ₁) s₀, ‖y j u‖ ≤ C₀ + ε := fun j ↦
      norm_le_window_of_lt_on_Ioo hs₀_pos
        ((hy_cont j).continuousWithinAt (hsub hs₀_Icc) |>.continuousAt
          (Ico_mem_nhds (by linarith) (hs₀_Icc.2.trans_lt ht.2)))
        (h_init j) (by linarith) (h_lt_on j)
    have hk_eq : ‖y k s₀‖ = C₀ + ε :=
      le_antisymm (h_le_window k s₀ ⟨by linarith, le_rfl⟩) hk_ge
    have hk0 : ‖y k 0‖ < C₀ + ε := by
      have := h_init k 0 ⟨neg_nonpos.2 hτ₁, le_rfl⟩
      linarith
    refine exp_norm_sq_antitone_contradiction (K := kernelInfNorm ψ) hs₀_pos
      ((hy_cont k).mono fun s hs ↦ hsub ⟨hs.1, hs.2.trans hs₀_Icc.2⟩) hk0 hk_eq ?_
    intro s hs
    have hd : HasDerivAt (y k) (particleLeaderRHS ψ τ₁ y k s) s :=
      (hy_deriv k s ⟨hs.1.le, lt_trans hs.2 (lt_of_le_of_lt hs₀_Icc.2 ht.2)⟩).hasDerivAt
        (Ici_mem_nhds hs.1)
    refine ⟨particleLeaderRHS ψ τ₁ y k s, hd, ?_⟩
    rw [particleLeaderRHS_apply]
    refine two_mul_inner_avg_kernel_le (kernelInfNorm_nonneg ψ)
      (fun j ↦ ⟨(hψ.pos _ _).le, (le_abs_self _).trans (abs_le_kernelInfNorm hψ _ _)⟩)
      (fun j ↦ h_le_window j (s - τ₁) ⟨by linarith [hs.1], by linarith [hτ₁, hs.2]⟩)
      (h_le_window k s ⟨by linarith [hs.1], hs.2.le⟩)

/-- **A priori uniform bound for coupled particle solutions**: every solution `(y, x)` of the
delayed particle ODE system with `0 ≤ τ₁` and `0 ≤ τ₂` stays inside the closed ball of radius
`particleInitRadius (max τ₁ τ₂) y₀ x₀` for all `t ≥ -max τ₁ τ₂`. -/
theorem norm_le_particleInitRadius_of_isParticleSol {d m N : ℕ}
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {τ₁ τ₂ : ℝ}
    {y₀ y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
    {x₀ x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ : IsWeightKernel ψ) (hφ : IsWeightKernel φ) (hρ : IsWeightKernel ρ)
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    (hsol : IsParticleSol ψ φ ρ τ₁ τ₂ y₀ x₀ y x) :
    ∀ t ≥ -max τ₁ τ₂,
      (∀ i, ‖y i t‖ ≤ particleInitRadius (max τ₁ τ₂) y₀ x₀) ∧
      (∀ j, ‖x j t‖ ≤ particleInitRadius (max τ₁ τ₂) y₀ x₀) := by
  let τ : ℝ := max τ₁ τ₂
  have hτ : 0 ≤ τ := le_max_of_le_left hτ₁
  obtain ⟨hy_cont, hx_cont, hy_deriv, hx_deriv, hy_eq, hx_eq⟩ := (isParticleSol_iff ..).1 hsol
  have hy₀_cont : ∀ i, ContinuousOn (y₀ i) (Icc (-τ) 0) := fun i ↦
    ((hy_cont i).mono Icc_subset_Ici_self).congr fun s hs ↦ (hy_eq i s hs).symm
  have hx₀_cont : ∀ j, ContinuousOn (x₀ j) (Icc (-τ) 0) := fun j ↦
    ((hx_cont j).mono Icc_subset_Ici_self).congr fun s hs ↦ (hx_eq j s hs).symm
  let C₀ : ℝ := particleInitRadius τ y₀ x₀
  have hy_init : ∀ i, ∀ u ∈ Icc (-τ) 0, ‖y i u‖ ≤ C₀ := fun i u hu ↦ by
    rw [hy_eq i u hu]
    dsimp only [C₀]
    rw [particleInitRadius_def]
    exact (norm_le_finWindowRadius hy₀_cont hu).trans (le_max_right _ _)
  have hx_init : ∀ j, ∀ u ∈ Icc (-τ) 0, ‖x j u‖ ≤ C₀ := fun j u hu ↦ by
    rw [hx_eq j u hu]
    dsimp only [C₀]
    rw [particleInitRadius_def]
    exact (norm_le_finWindowRadius hx₀_cont hu).trans (le_max_left _ _)
  intro t ht
  by_cases ht0 : t ≤ 0
  · exact ⟨fun i ↦ hy_init i t ⟨ht, ht0⟩, fun j ↦ hx_init j t ⟨ht, ht0⟩⟩
  · have ht_pos : 0 < t := lt_of_not_ge ht0
    by_contra! h_bad
    have h_ex : ∃ r > C₀, (∃ i : Fin m, ‖y i t‖ = r) ∨ (∃ j : Fin N, ‖x j t‖ = r) := by
      by_cases hy_all : ∀ i, ‖y i t‖ ≤ C₀
      · obtain ⟨j, hj⟩ := h_bad hy_all
        exact ⟨‖x j t‖, hj, Or.inr ⟨j, rfl⟩⟩
      · obtain ⟨i, hi⟩ := not_forall.1 hy_all
        exact ⟨‖y i t‖, lt_of_not_ge hi, Or.inl ⟨i, rfl⟩⟩
    obtain ⟨r, hr_gt, hr_att⟩ := h_ex
    let ε : ℝ := (r - C₀) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    let A : Set ℝ :=
      {s ∈ Icc 0 t | ∃ i : Fin m, C₀ + ε ≤ ‖y i s‖} ∪
        {s ∈ Icc 0 t | ∃ j : Fin N, C₀ + ε ≤ ‖x j s‖}
    have hsub : Icc 0 t ⊆ Ici (-τ) := fun s hs ↦ (neg_nonpos.2 hτ).trans hs.1
    have hA_closed : IsClosed A :=
      (isClosed_closedInterval_inter_exists_norm_ge fun i ↦ (hy_cont i).mono hsub).union
        (isClosed_closedInterval_inter_exists_norm_ge fun j ↦ (hx_cont j).mono hsub)
    have ht_mem : t ∈ A := by
      rcases hr_att with ⟨i, hi⟩ | ⟨j, hj⟩
      · exact Or.inl ⟨⟨ht_pos.le, le_rfl⟩, i, by dsimp only [ε]; linarith⟩
      · exact Or.inr ⟨⟨ht_pos.le, le_rfl⟩, j, by dsimp only [ε]; linarith⟩
    have hA_ne : A.Nonempty := ⟨t, ht_mem⟩
    have hA_bdd : BddBelow A := ⟨0, fun s hs ↦ by rcases hs with h | h <;> exact h.1.1⟩
    set s₀ : ℝ := sInf A
    have hs₀_mem : s₀ ∈ A := hA_closed.csInf_mem hA_ne hA_bdd
    have hs₀_Icc : s₀ ∈ Icc 0 t := by rcases hs₀_mem with h | h <;> exact h.1
    have hs₀_pos : 0 < s₀ := by
      refine lt_of_le_of_ne hs₀_Icc.1 (fun h0 ↦ ?_)
      rcases hs₀_mem with ⟨_, i, hi⟩ | ⟨_, j, hj⟩
      · have h0_le := hy_init i 0 ⟨neg_nonpos.2 hτ, le_rfl⟩
        rw [h0] at h0_le
        linarith
      · have h0_le := hx_init j 0 ⟨neg_nonpos.2 hτ, le_rfl⟩
        rw [h0] at h0_le
        linarith
    have hy_lt_on : ∀ i, ∀ s ∈ Ioo 0 s₀, ‖y i s‖ < C₀ + ε := fun i s hs ↦ by
      by_contra! hge
      exact (csInf_le hA_bdd (Or.inl ⟨⟨hs.1.le, hs.2.le.trans hs₀_Icc.2⟩, i, hge⟩)).not_gt hs.2
    have hx_lt_on : ∀ j, ∀ s ∈ Ioo 0 s₀, ‖x j s‖ < C₀ + ε := fun j s hs ↦ by
      by_contra! hge
      exact (csInf_le hA_bdd (Or.inr ⟨⟨hs.1.le, hs.2.le.trans hs₀_Icc.2⟩, j, hge⟩)).not_gt hs.2
    have hs₀_nhds : Ici (-τ) ∈ 𝓝 s₀ := Ici_mem_nhds (by linarith)
    have hy_win : ∀ i, ∀ u ∈ Icc (-τ) s₀, ‖y i u‖ ≤ C₀ + ε := fun i ↦
      norm_le_window_of_lt_on_Ioo hs₀_pos
        ((hy_cont i).continuousWithinAt (hsub hs₀_Icc) |>.continuousAt hs₀_nhds)
        (hy_init i) (by linarith) (hy_lt_on i)
    have hx_win : ∀ j, ∀ u ∈ Icc (-τ) s₀, ‖x j u‖ ≤ C₀ + ε := fun j ↦
      norm_le_window_of_lt_on_Ioo hs₀_pos
        ((hx_cont j).continuousWithinAt (hsub hs₀_Icc) |>.continuousAt hs₀_nhds)
        (hx_init j) (by linarith) (hx_lt_on j)
    let K : ℝ := 2 * kernelBound ψ φ ρ
    have hK_nn : 0 ≤ kernelBound ψ φ ρ := kernelBound_nonneg ψ φ ρ
    rcases hs₀_mem with ⟨_, i, hi_ge⟩ | ⟨_, j, hj_ge⟩
    · have hi0 : ‖y i 0‖ < C₀ + ε := by
        have := hy_init i 0 ⟨neg_nonpos.2 hτ, le_rfl⟩
        linarith
      refine exp_norm_sq_antitone_contradiction (K := K) hs₀_pos
        ((hy_cont i).mono fun s hs ↦ hsub ⟨hs.1, hs.2.trans hs₀_Icc.2⟩)
        hi0 (le_antisymm (hy_win i s₀ ⟨by dsimp only [τ]; linarith [hτ₁], le_rfl⟩) hi_ge) ?_
      intro s hs
      refine ⟨particleLeaderRHS ψ τ₁ y i s, hy_deriv i s hs.1, ?_⟩
      rw [particleLeaderRHS_apply]
      have h_inner :
          2 * inner ℝ (((m : ℝ)⁻¹) • ∑ l : Fin m,
            ψ (y i s) (y l (s - τ₁)) • (y l (s - τ₁) - y i s)) (y i s) ≤
            kernelBound ψ φ ρ * ((C₀ + ε) ^ 2 - ‖y i s‖ ^ 2) :=
        two_mul_inner_avg_kernel_le hK_nn
          (fun l ↦ ⟨(hψ.pos _ _).le, le_kernelBound_left hψ _ _⟩)
          (fun l ↦ hy_win l (s - τ₁)
            ⟨by dsimp only [τ]; linarith [hs.1, le_max_left τ₁ τ₂], by linarith [hτ₁, hs.2]⟩)
          (hy_win i s ⟨by dsimp only [τ]; linarith [hτ₁, hs.1], hs.2.le⟩)
      have hsq : 0 ≤ (C₀ + ε) ^ 2 - ‖y i s‖ ^ 2 := by
        have := hy_win i s ⟨by dsimp only [τ]; linarith [hτ₁, hs.1], hs.2.le⟩
        nlinarith [norm_nonneg (y i s)]
      dsimp only [K]
      nlinarith
    · have hj0 : ‖x j 0‖ < C₀ + ε := by
        have := hx_init j 0 ⟨neg_nonpos.2 hτ, le_rfl⟩
        linarith
      refine exp_norm_sq_antitone_contradiction (K := K) hs₀_pos
        ((hx_cont j).mono fun s hs ↦ hsub ⟨hs.1, hs.2.trans hs₀_Icc.2⟩)
        hj0 (le_antisymm (hx_win j s₀ ⟨by dsimp only [τ]; linarith [hτ₁], le_rfl⟩) hj_ge) ?_
      intro s hs
      refine ⟨particleFollowerRHS φ ρ τ₁ τ₂ y x j s, hx_deriv j s hs.1, ?_⟩
      rw [particleFollowerRHS_apply, inner_add_left, mul_add]
      have hx_s : ‖x j s‖ ≤ C₀ + ε :=
        hx_win j s ⟨by dsimp only [τ]; linarith [hτ₁, hs.1], hs.2.le⟩
      have hφ_part :
          2 * inner ℝ (((N : ℝ)⁻¹) • ∑ l : Fin N,
            φ (x j s) (x l (s - τ₂)) • (x l (s - τ₂) - x j s)) (x j s) ≤
            kernelBound ψ φ ρ * ((C₀ + ε) ^ 2 - ‖x j s‖ ^ 2) :=
        two_mul_inner_avg_kernel_le hK_nn
          (fun l ↦ ⟨(hφ.pos _ _).le, le_kernelBound_mid hφ _ _⟩)
          (fun l ↦ hx_win l (s - τ₂)
            ⟨by dsimp only [τ]; linarith [hs.1, le_max_right τ₁ τ₂], by linarith [hτ₂, hs.2]⟩)
          hx_s
      have hρ_part :
          2 * inner ℝ (((m : ℝ)⁻¹) • ∑ l : Fin m,
            ρ (x j s) (y l (s - τ₁)) • (y l (s - τ₁) - x j s)) (x j s) ≤
            kernelBound ψ φ ρ * ((C₀ + ε) ^ 2 - ‖x j s‖ ^ 2) :=
        two_mul_inner_avg_kernel_le hK_nn
          (fun l ↦ ⟨(hρ.pos _ _).le, le_kernelBound_right hρ _ _⟩)
          (fun l ↦ hy_win l (s - τ₁)
            ⟨by dsimp only [τ]; linarith [hs.1, le_max_left τ₁ τ₂], by linarith [hτ₁, hs.2]⟩)
          hx_s
      dsimp only [K]
      linarith

end AprioriBounds

/-! ### 2. Interaction Lipschitz Estimates and Coupled Particle Well-Posedness -/

section CoupledParticleSystem

/-- Local Lipschitz bound for the pairwise interaction term `w u v • (v - u)` when
`u₁, v₁ ∈ closedBall 0 R`. -/
theorem norm_kernelInteraction_sub_le {d : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Lw : ℝ≥0}
    (hw : IsLipWeightKernel w Lw) {R : ℝ} {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin d)}
    (hu₁ : ‖u₁‖ ≤ R) (hv₁ : ‖v₁‖ ≤ R) :
    ‖w u₁ v₁ • (v₁ - u₁) - w u₂ v₂ • (v₂ - u₂)‖ ≤
      (2 * R * (Lw : ℝ) + kernelInfNorm w) * (‖u₁ - u₂‖ + ‖v₁ - v₂‖) := by
  have hdecomp :
      w u₁ v₁ • (v₁ - u₁) - w u₂ v₂ • (v₂ - u₂) =
        (w u₁ v₁ - w u₂ v₂) • (v₁ - u₁) + w u₂ v₂ • ((v₁ - v₂) - (u₁ - u₂)) := by
    simp only [sub_smul, smul_sub]
    abel
  rw [hdecomp]
  have hdiff1 : ‖v₁ - u₁‖ ≤ 2 * R := by
    calc ‖v₁ - u₁‖ ≤ ‖v₁‖ + ‖u₁‖ := norm_sub_le v₁ u₁
      _ ≤ R + R := add_le_add hv₁ hu₁
      _ = 2 * R := by ring
  have hdiff2 : ‖(v₁ - v₂) - (u₁ - u₂)‖ ≤ ‖u₁ - u₂‖ + ‖v₁ - v₂‖ := by
    rw [add_comm ‖u₁ - u₂‖]
    exact norm_sub_le (v₁ - v₂) (u₁ - u₂)
  calc
    ‖(w u₁ v₁ - w u₂ v₂) • (v₁ - u₁) + w u₂ v₂ • ((v₁ - v₂) - (u₁ - u₂))‖
        ≤ ‖(w u₁ v₁ - w u₂ v₂) • (v₁ - u₁)‖ + ‖w u₂ v₂ • ((v₁ - v₂) - (u₁ - u₂))‖ :=
          norm_add_le _ _
    _ = |w u₁ v₁ - w u₂ v₂| * ‖v₁ - u₁‖ + |w u₂ v₂| * ‖(v₁ - v₂) - (u₁ - u₂)‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ((Lw : ℝ) * (‖u₁ - u₂‖ + ‖v₁ - v₂‖)) * (2 * R) +
          kernelInfNorm w * (‖u₁ - u₂‖ + ‖v₁ - v₂‖) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul (hw.abs_sub_le u₁ v₁ u₂ v₂) hdiff1 (norm_nonneg _)
              (mul_nonneg Lw.coe_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)))
          · exact mul_le_mul (abs_le_kernelInfNorm hw.isWeightKernel u₂ v₂) hdiff2
              (norm_nonneg _) (kernelInfNorm_nonneg w)
    _ = (2 * R * (Lw : ℝ) + kernelInfNorm w) * (‖u₁ - u₂‖ + ‖v₁ - v₂‖) := by ring

private lemma norm_avg_kernelInteraction_sub_le {d n : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Lw : ℝ≥0}
    (hw : IsLipWeightKernel w Lw) {R : ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin d)} {v₁ v₂ : Fin n → EuclideanSpace ℝ (Fin d)}
    (hu₁ : ‖u₁‖ ≤ R) (hv₁ : ∀ j, ‖v₁ j‖ ≤ R) :
    ‖((n : ℝ)⁻¹) • ∑ j : Fin n, w u₁ (v₁ j) • (v₁ j - u₁) -
        ((n : ℝ)⁻¹) • ∑ j : Fin n, w u₂ (v₂ j) • (v₂ j - u₂)‖ ≤
      (2 * R * (Lw : ℝ) + kernelInfNorm w) *
        (‖u₁ - u₂‖ + (n : ℝ)⁻¹ * ∑ j : Fin n, ‖v₁ j - v₂ j‖) := by
  have hC : 0 ≤ 2 * R * (Lw : ℝ) + kernelInfNorm w := by
    have hR : 0 ≤ R := (norm_nonneg u₁).trans hu₁
    exact add_nonneg (mul_nonneg (mul_nonneg zero_le_two hR) Lw.coe_nonneg)
      (kernelInfNorm_nonneg w)
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, inv_zero, zero_smul, sub_self, norm_zero, zero_mul, add_zero]
    exact mul_nonneg hC (norm_nonneg _)
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le)]
    calc
      (n : ℝ)⁻¹ * ‖∑ j : Fin n, (w u₁ (v₁ j) • (v₁ j - u₁) - w u₂ (v₂ j) • (v₂ j - u₂))‖
          ≤ (n : ℝ)⁻¹ * ∑ j : Fin n,
              ‖w u₁ (v₁ j) • (v₁ j - u₁) - w u₂ (v₂ j) • (v₂ j - u₂)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hn_pos.le)
      _ ≤ (n : ℝ)⁻¹ * ∑ j : Fin n,
            (2 * R * (Lw : ℝ) + kernelInfNorm w) * (‖u₁ - u₂‖ + ‖v₁ j - v₂ j‖) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
              (inv_nonneg.2 hn_pos.le)
            exact norm_kernelInteraction_sub_le hw hu₁ (hv₁ j)
      _ = (2 * R * (Lw : ℝ) + kernelInfNorm w) *
            (‖u₁ - u₂‖ + (n : ℝ)⁻¹ * ∑ j : Fin n, ‖v₁ j - v₂ j‖) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
              nsmul_eq_mul]
            field_simp [hn_pos.ne']

/-- Local Lipschitz estimate for `particleLeaderRHS` when the first trajectory
remains in `closedBall 0 R` at `t` and `t - τ₁`. -/
theorem norm_particleLeaderRHS_sub_le {d m : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Lψ : ℝ≥0}
    (hψ : IsLipWeightKernel ψ Lψ) {τ₁ R t : ℝ}
    {y₁ y₂ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {i : Fin m}
    (hy₁t : ‖y₁ i t‖ ≤ R) (hy₁d : ∀ j, ‖y₁ j (t - τ₁)‖ ≤ R) :
    ‖particleLeaderRHS ψ τ₁ y₁ i t - particleLeaderRHS ψ τ₁ y₂ i t‖ ≤
      (2 * R * (Lψ : ℝ) + kernelInfNorm ψ) *
        (‖y₁ i t - y₂ i t‖ + (m : ℝ)⁻¹ * ∑ j : Fin m, ‖y₁ j (t - τ₁) - y₂ j (t - τ₁)‖) := by
  rw [particleLeaderRHS_apply, particleLeaderRHS_apply]
  exact norm_avg_kernelInteraction_sub_le hψ hy₁t hy₁d

/-- Local Lipschitz estimate for `particleFollowerRHS` when the first trajectory
remains in `closedBall 0 R` at `t`, `t - τ₂`, and `t - τ₁`. -/
theorem norm_particleFollowerRHS_sub_le {d m N : ℕ}
    {φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Lφ Lρ : ℝ≥0}
    (hφ : IsLipWeightKernel φ Lφ) (hρ : IsLipWeightKernel ρ Lρ) {τ₁ τ₂ R t : ℝ}
    {y₁ y₂ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
    {x₁ x₂ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {i : Fin N}
    (hx₁t : ‖x₁ i t‖ ≤ R) (hx₁d : ∀ j, ‖x₁ j (t - τ₂)‖ ≤ R) (hy₁d : ∀ j, ‖y₁ j (t - τ₁)‖ ≤ R) :
    ‖particleFollowerRHS φ ρ τ₁ τ₂ y₁ x₁ i t - particleFollowerRHS φ ρ τ₁ τ₂ y₂ x₂ i t‖ ≤
      (2 * R * (Lφ : ℝ) + kernelInfNorm φ) *
          (‖x₁ i t - x₂ i t‖ + (N : ℝ)⁻¹ * ∑ j : Fin N, ‖x₁ j (t - τ₂) - x₂ j (t - τ₂)‖) +
        (2 * R * (Lρ : ℝ) + kernelInfNorm ρ) *
          (‖x₁ i t - x₂ i t‖ + (m : ℝ)⁻¹ * ∑ j : Fin m, ‖y₁ j (t - τ₁) - y₂ j (t - τ₁)‖) := by
  rw [particleFollowerRHS_apply, particleFollowerRHS_apply]
  have hsplit :
      (((N : ℝ)⁻¹) • ∑ j : Fin N, φ (x₁ i t) (x₁ j (t - τ₂)) • (x₁ j (t - τ₂) - x₁ i t) +
          ((m : ℝ)⁻¹) • ∑ j : Fin m, ρ (x₁ i t) (y₁ j (t - τ₁)) • (y₁ j (t - τ₁) - x₁ i t)) -
        (((N : ℝ)⁻¹) • ∑ j : Fin N, φ (x₂ i t) (x₂ j (t - τ₂)) • (x₂ j (t - τ₂) - x₂ i t) +
          ((m : ℝ)⁻¹) • ∑ j : Fin m, ρ (x₂ i t) (y₂ j (t - τ₁)) • (y₂ j (t - τ₁) - x₂ i t)) =
        (((N : ℝ)⁻¹) • ∑ j : Fin N, φ (x₁ i t) (x₁ j (t - τ₂)) • (x₁ j (t - τ₂) - x₁ i t) -
          ((N : ℝ)⁻¹) • ∑ j : Fin N, φ (x₂ i t) (x₂ j (t - τ₂)) • (x₂ j (t - τ₂) - x₂ i t)) +
        (((m : ℝ)⁻¹) • ∑ j : Fin m, ρ (x₁ i t) (y₁ j (t - τ₁)) • (y₁ j (t - τ₁) - x₁ i t) -
          ((m : ℝ)⁻¹) • ∑ j : Fin m, ρ (x₂ i t) (y₂ j (t - τ₁)) • (y₂ j (t - τ₁) - x₂ i t)) := by
    abel
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_avg_kernelInteraction_sub_le hφ hx₁t hx₁d)
    (norm_avg_kernelInteraction_sub_le hρ hx₁t hy₁d))

private def retractCoupledField {d m N : ℕ}
    (ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (τ₁ τ₂ R : ℝ)
    (η : ℝ → (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) :
    (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)) :=
  let σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := radialRetract R
  (fun i ↦ ((m : ℝ)⁻¹) • ∑ j : Fin m,
      ψ (σ ((η 0).1 i)) (σ ((η (-τ₁)).1 j)) • (σ ((η (-τ₁)).1 j) - σ ((η 0).1 i)),
   fun i ↦ ((N : ℝ)⁻¹) • ∑ j : Fin N,
      φ (σ ((η 0).2 i)) (σ ((η (-τ₂)).2 j)) • (σ ((η (-τ₂)).2 j) - σ ((η 0).2 i)) +
    ((m : ℝ)⁻¹) • ∑ j : Fin m,
      ρ (σ ((η 0).2 i)) (σ ((η (-τ₁)).1 j)) • (σ ((η (-τ₁)).1 j) - σ ((η 0).2 i)))

private lemma norm_retract_avg_sub_le {d n : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Lw : ℝ≥0}
    (hw : IsLipWeightKernel w Lw) {R : ℝ} (hR : 0 ≤ R)
    {u₁ u₂ : EuclideanSpace ℝ (Fin d)} {v₁ v₂ : Fin n → EuclideanSpace ℝ (Fin d)}
    {H : ℝ} (hu : ‖u₁ - u₂‖ ≤ H) (hv : ∀ j, ‖v₁ j - v₂ j‖ ≤ H) :
    ‖((n : ℝ)⁻¹) • ∑ j : Fin n,
          w (radialRetract R u₁) (radialRetract R (v₁ j)) •
            (radialRetract R (v₁ j) - radialRetract R u₁) -
        ((n : ℝ)⁻¹) • ∑ j : Fin n,
          w (radialRetract R u₂) (radialRetract R (v₂ j)) •
            (radialRetract R (v₂ j) - radialRetract R u₂)‖ ≤
      2 * (2 * R * (Lw : ℝ) + kernelInfNorm w) * H := by
  have hlip := lipschitzWith_one_radialRetract (E := EuclideanSpace ℝ (Fin d)) hR
  have h_u : ‖radialRetract R u₁ - radialRetract R u₂‖ ≤ H := by
    have h1 := hlip.dist_le_mul u₁ u₂
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at h1
    exact h1.trans hu
  have h_v : ∀ j, ‖radialRetract R (v₁ j) - radialRetract R (v₂ j)‖ ≤ H := fun j ↦ by
    have h1 := hlip.dist_le_mul (v₁ j) (v₂ j)
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at h1
    exact h1.trans (hv j)
  have hC : 0 ≤ 2 * R * (Lw : ℝ) + kernelInfNorm w :=
    add_nonneg (mul_nonneg (mul_nonneg zero_le_two hR) Lw.coe_nonneg) (kernelInfNorm_nonneg w)
  have hH : 0 ≤ H := (norm_nonneg _).trans hu
  have h_main := norm_avg_kernelInteraction_sub_le
    (u₂ := radialRetract R u₂) (v₂ := fun j ↦ radialRetract R (v₂ j)) hw
    (norm_radialRetract_le hR u₁) (fun j ↦ norm_radialRetract_le hR (v₁ j))
  refine h_main.trans ?_
  have h_sum_le :
      (n : ℝ)⁻¹ * ∑ j : Fin n, ‖radialRetract R (v₁ j) - radialRetract R (v₂ j)‖ ≤ H := by
    rcases eq_or_ne n 0 with rfl | hn
    · simpa using hH
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
      calc
        (n : ℝ)⁻¹ * ∑ j : Fin n, ‖radialRetract R (v₁ j) - radialRetract R (v₂ j)‖
            ≤ (n : ℝ)⁻¹ * ∑ _j : Fin n, H :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ h_v j)
                (inv_nonneg.2 hn_pos.le)
        _ = H := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
                inv_mul_cancel₀ hn_pos.ne', one_mul]
  calc
    (2 * R * (Lw : ℝ) + kernelInfNorm w) *
        (‖radialRetract R u₁ - radialRetract R u₂‖ +
          (n : ℝ)⁻¹ * ∑ j : Fin n, ‖radialRetract R (v₁ j) - radialRetract R (v₂ j)‖)
        ≤ (2 * R * (Lw : ℝ) + kernelInfNorm w) * (H + H) :=
          mul_le_mul_of_nonneg_left (add_le_add h_u h_sum_le) hC
    _ = 2 * (2 * R * (Lw : ℝ) + kernelInfNorm w) * H := by ring

private lemma isRetardedLipschitz_retractCoupledField {d m N : ℕ}
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Lψ Lφ Lρ : ℝ≥0}
    (hψ : IsLipWeightKernel ψ Lψ) (hφ : IsLipWeightKernel φ Lφ) (hρ : IsLipWeightKernel ρ Lρ)
    {τ₁ τ₂ R : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hR : 0 ≤ R) :
    ODE.IsRetardedLipschitz (retractCoupledField (m := m) (N := N) ψ φ ρ τ₁ τ₂ R)
      (max τ₁ τ₂)
      (max (2 * (2 * R * (Lψ : ℝ) + kernelInfNorm ψ))
        (2 * (2 * R * (Lφ : ℝ) + kernelInfNorm φ) + 2 * (2 * R * (Lρ : ℝ) + kernelInfNorm ρ))) := by
  let L₁ : ℝ := 2 * (2 * R * (Lψ : ℝ) + kernelInfNorm ψ)
  let L₂ : ℝ := 2 * (2 * R * (Lφ : ℝ) + kernelInfNorm φ) + 2 * (2 * R * (Lρ : ℝ) + kernelInfNorm ρ)
  let L : ℝ := max L₁ L₂
  have hL₁_nn : 0 ≤ L₁ := by
    have := kernelInfNorm_nonneg ψ
    dsimp only [L₁]
    positivity
  have hL_nn : 0 ≤ L := le_max_of_le_left hL₁_nn
  rw [ODE.isRetardedLipschitz_iff]
  refine ⟨hL_nn, fun η₁ η₂ hη₁ hη₂ ↦ ?_⟩
  let H : ℝ := ODE.historySupNorm (max τ₁ τ₂) (η₁ - η₂)
  have hH_nn : 0 ≤ H := ODE.historySupNorm_nonneg _ _
  have hθ : ∀ θ ∈ Icc (-max τ₁ τ₂) 0, ‖η₁ θ - η₂ θ‖ ≤ H := fun θ hθ ↦
    ODE.norm_apply_le_historySupNorm (hη₁.sub hη₂) hθ
  have h0_mem : (0 : ℝ) ∈ Icc (-max τ₁ τ₂) 0 := ⟨neg_nonpos.2 (le_max_of_le_left hτ₁), le_rfl⟩
  have hτ₁_mem : -τ₁ ∈ Icc (-max τ₁ τ₂) 0 :=
    ⟨neg_le_neg (le_max_left τ₁ τ₂), neg_nonpos.2 hτ₁⟩
  have hτ₂_mem : -τ₂ ∈ Icc (-max τ₁ τ₂) 0 :=
    ⟨neg_le_neg (le_max_right τ₁ τ₂), neg_nonpos.2 hτ₂⟩
  have h1_0 : ∀ i, ‖(η₁ 0).1 i - (η₂ 0).1 i‖ ≤ H := fun i ↦
    (norm_le_pi_norm ((η₁ 0).1 - (η₂ 0).1) i).trans
      ((norm_fst_le (η₁ 0 - η₂ 0)).trans (hθ 0 h0_mem))
  have h1_d : ∀ j, ‖(η₁ (-τ₁)).1 j - (η₂ (-τ₁)).1 j‖ ≤ H := fun j ↦
    (norm_le_pi_norm ((η₁ (-τ₁)).1 - (η₂ (-τ₁)).1) j).trans
      ((norm_fst_le (η₁ (-τ₁) - η₂ (-τ₁))).trans (hθ (-τ₁) hτ₁_mem))
  have h2_0 : ∀ i, ‖(η₁ 0).2 i - (η₂ 0).2 i‖ ≤ H := fun i ↦
    (norm_le_pi_norm ((η₁ 0).2 - (η₂ 0).2) i).trans
      ((norm_snd_le (η₁ 0 - η₂ 0)).trans (hθ 0 h0_mem))
  have h2_d : ∀ j, ‖(η₁ (-τ₂)).2 j - (η₂ (-τ₂)).2 j‖ ≤ H := fun j ↦
    (norm_le_pi_norm ((η₁ (-τ₂)).2 - (η₂ (-τ₂)).2) j).trans
      ((norm_snd_le (η₁ (-τ₂) - η₂ (-τ₂))).trans (hθ (-τ₂) hτ₂_mem))
  have h_fst :
      ‖(retractCoupledField ψ φ ρ τ₁ τ₂ R η₁).1 - (retractCoupledField ψ φ ρ τ₁ τ₂ R η₂).1‖ ≤
        L * H := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hL_nn hH_nn)]
    intro i
    dsimp only [retractCoupledField]
    rw [Pi.sub_apply]
    exact (norm_retract_avg_sub_le hψ hR (h1_0 i) h1_d).trans
      (mul_le_mul_of_nonneg_right (le_max_left L₁ L₂) hH_nn)
  have h_snd :
      ‖(retractCoupledField ψ φ ρ τ₁ τ₂ R η₁).2 - (retractCoupledField ψ φ ρ τ₁ τ₂ R η₂).2‖ ≤
        L * H := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hL_nn hH_nn)]
    intro i
    dsimp only [retractCoupledField]
    rw [Pi.sub_apply, add_sub_add_comm]
    calc
      ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ 2 * (2 * R * (Lφ : ℝ) + kernelInfNorm φ) * H +
            2 * (2 * R * (Lρ : ℝ) + kernelInfNorm ρ) * H :=
          add_le_add (norm_retract_avg_sub_le hφ hR (h2_0 i) h2_d)
            (norm_retract_avg_sub_le hρ hR (h2_0 i) h1_d)
      _ = L₂ * H := by dsimp only [L₂]; ring
      _ ≤ L * H := mul_le_mul_of_nonneg_right (le_max_right L₁ L₂) hH_nn
  exact max_le h_fst h_snd

private lemma inner_radialRetract_sub_nonpos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {R : ℝ} (hR : 0 ≤ R) {x : E} (hx : R < ‖x‖) (u : E) :
    inner ℝ (radialRetract R u - radialRetract R x) x ≤ 0 := by
  have hx_pos : 0 < ‖x‖ := lt_of_le_of_lt hR hx
  have h1 : inner ℝ (radialRetract R u) x ≤ R * ‖x‖ :=
    (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_radialRetract_le hR u) (norm_nonneg x))
  have h_ret : radialRetract R x = (R / ‖x‖) • x := by
    rw [radialRetract_def, ite_eq_right_iff]
    intro hle
    exact False.elim (hx.not_ge hle)
  have h2 : inner ℝ (radialRetract R x) x = R * ‖x‖ := by
    rw [h_ret, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hx_pos.ne']
  rw [inner_sub_left, h2]
  linarith

private lemma inner_avg_retract_nonpos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {w : Fin n → ℝ} {z : Fin n → E} {x : E} {R : ℝ}
    (hR : 0 ≤ R) (hx : R < ‖x‖) (hw : ∀ j, 0 ≤ w j) :
    inner ℝ (((n : ℝ)⁻¹) • ∑ j : Fin n, w j • (radialRetract R (z j) - radialRetract R x)) x ≤
      0 := by
  rw [real_inner_smul_left, sum_inner]
  refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (Nat.cast_nonneg _))
    (Finset.sum_nonpos fun j _ ↦ ?_)
  rw [real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos (hw j) (inner_radialRetract_sub_nonpos hR hx (z j))

private lemma norm_le_of_deriv_inner_nonpos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : ℝ → E} {R : ℝ} (hR : 0 ≤ R)
    (hf_cont : ContinuousOn f (Ici 0)) (hf0 : ‖f 0‖ ≤ R)
    (hderiv : ∀ s > 0, R < ‖f s‖ → ∃ v : E, HasDerivAt f v s ∧ inner ℝ v (f s) ≤ 0) :
    ∀ t ≥ 0, ‖f t‖ ≤ R := by
  intro t ht
  by_contra! h_gt
  have ht_pos : 0 < t := lt_of_le_of_ne ht (fun h0 ↦ by rw [← h0] at h_gt; linarith)
  let B : Set ℝ := {s ∈ Icc 0 t | ‖f s‖ ≤ R}
  have hB_closed : IsClosed B :=
    ((hf_cont.mono Icc_subset_Ici_self).norm).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have hB_ne : B.Nonempty := ⟨0, ⟨le_rfl, ht⟩, hf0⟩
  have hB_bdd : BddAbove B := ⟨t, fun _ hs ↦ hs.1.2⟩
  set s₀ : ℝ := sSup B
  have hs₀_mem : s₀ ∈ B := hB_closed.csSup_mem hB_ne hB_bdd
  have hs₀_lt : s₀ < t :=
    lt_of_le_of_ne hs₀_mem.1.2 (fun heq ↦ by rw [← heq] at h_gt; linarith [hs₀_mem.2])
  have h_gt_on : ∀ s ∈ Ioo s₀ t, R < ‖f s‖ := fun s hs ↦ by
    by_contra! hle
    exact (le_csSup hB_bdd ⟨⟨hs₀_mem.1.1.trans hs.1.le, hs.2.le⟩, hle⟩).not_gt hs.1
  have h_sub : Icc s₀ t ⊆ Ici 0 := fun _ hs ↦ hs₀_mem.1.1.trans hs.1
  have h_anti : AntitoneOn (fun s ↦ ‖f s‖ ^ 2) (Icc s₀ t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc s₀ t)
      (((hf_cont.mono h_sub).norm).pow 2) ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨v, hv, _⟩ := hderiv s (hs₀_mem.1.1.trans_lt hs.1) (h_gt_on s hs)
      exact hv.norm_sq.differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨v, hv, hv_le⟩ := hderiv s (hs₀_mem.1.1.trans_lt hs.1) (h_gt_on s hs)
      rw [hv.norm_sq.deriv, real_inner_comm]
      exact mul_nonpos_of_nonneg_of_nonpos zero_le_two hv_le
  have hsq_le : ‖f t‖ ^ 2 ≤ ‖f s₀‖ ^ 2 := h_anti ⟨le_rfl, hs₀_lt.le⟩ ⟨hs₀_lt.le, le_rfl⟩ hs₀_lt.le
  have hsq_lt : ‖f s₀‖ ^ 2 < ‖f t‖ ^ 2 := by nlinarith [norm_nonneg (f s₀), hs₀_mem.2]
  linarith

/-- **Global existence for the coupled particle ODE system**: for Lipschitz positive bounded
weight kernels and nonnegative delays, every continuous initial history on `[-max τ₁ τ₂, 0]`
admits a global-in-time classical solution. -/
theorem exists_isParticleSol {d m N : ℕ}
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Lψ Lφ Lρ : ℝ≥0}
    {τ₁ τ₂ : ℝ} {y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
    {x₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ : IsLipWeightKernel ψ Lψ) (hφ : IsLipWeightKernel φ Lφ) (hρ : IsLipWeightKernel ρ Lρ)
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    (hy₀ : ∀ i, ContinuousOn (y₀ i) (Icc (-max τ₁ τ₂) 0))
    (hx₀ : ∀ j, ContinuousOn (x₀ j) (Icc (-max τ₁ τ₂) 0)) :
    ∃ (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
      (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)),
      IsParticleSol ψ φ ρ τ₁ τ₂ y₀ x₀ y x := by
  let τ : ℝ := max τ₁ τ₂
  have hτ : 0 ≤ τ := le_max_of_le_left hτ₁
  let R : ℝ := particleInitRadius τ y₀ x₀
  have hR : 0 ≤ R := particleInitRadius_nonneg τ y₀ x₀
  let η₀ : ℝ → (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)) :=
    fun t ↦ (fun i ↦ y₀ i t, fun j ↦ x₀ j t)
  have hη₀_cont : ContinuousOn η₀ (Icc (-τ) 0) :=
    (continuousOn_pi.2 hy₀).prodMk (continuousOn_pi.2 hx₀)
  obtain ⟨z, hz⟩ := ODE.exists_isGlobalRetardedSol_of_isRetardedLipschitz hτ
    (isRetardedLipschitz_retractCoupledField hψ hφ hρ hτ₁ hτ₂ hR) hη₀_cont
  let y : Fin m → ℝ → EuclideanSpace ℝ (Fin d) := fun i t ↦ (z t).1 i
  let x : Fin N → ℝ → EuclideanSpace ℝ (Fin d) := fun j t ↦ (z t).2 j
  have hy_cont : ∀ i, ContinuousOn (y i) (Ici (-τ)) := fun i ↦
    (continuous_apply i).comp_continuousOn (continuous_fst.comp_continuousOn hz.continuousOn)
  have hx_cont : ∀ j, ContinuousOn (x j) (Ici (-τ)) := fun j ↦
    (continuous_apply j).comp_continuousOn (continuous_snd.comp_continuousOn hz.continuousOn)
  have hy_eq : ∀ i, ∀ t ∈ Icc (-τ) 0, y i t = y₀ i t := fun i t ht ↦
    congrFun (congrArg Prod.fst (hz.eqOn ht)) i
  have hx_eq : ∀ j, ∀ t ∈ Icc (-τ) 0, x j t = x₀ j t := fun j t ht ↦
    congrFun (congrArg Prod.snd (hz.eqOn ht)) j
  have hy_init : ∀ i, ∀ t ∈ Icc (-τ) 0, ‖y i t‖ ≤ R := fun i t ht ↦ by
    rw [hy_eq i t ht]
    dsimp only [R]
    rw [particleInitRadius_def]
    exact (norm_le_finWindowRadius hy₀ ht).trans (le_max_right _ _)
  have hx_init : ∀ j, ∀ t ∈ Icc (-τ) 0, ‖x j t‖ ≤ R := fun j t ht ↦ by
    rw [hx_eq j t ht]
    dsimp only [R]
    rw [particleInitRadius_def]
    exact (norm_le_finWindowRadius hx₀ ht).trans (le_max_left _ _)
  have hy_ball : ∀ i, ∀ t ≥ -τ, ‖y i t‖ ≤ R := fun i t ht ↦ by
    by_cases ht0 : t ≤ 0
    · exact hy_init i t ⟨ht, ht0⟩
    · refine norm_le_of_deriv_inner_nonpos hR
        ((hy_cont i).mono (Ici_subset_Ici.2 (neg_nonpos.2 hτ)))
        (hy_init i 0 ⟨neg_nonpos.2 hτ, le_rfl⟩) ?_ t (not_le.1 ht0).le
      intro s hs hs_gt
      have hds := (hasDerivAt_pi.1 (hz.hasDerivAt hs).fst) i
      refine ⟨_, hds, ?_⟩
      dsimp only [retractCoupledField, ODE.historySegment_apply]
      rw [add_zero]
      exact inner_avg_retract_nonpos hR hs_gt fun _ ↦ (hψ.isWeightKernel.pos _ _).le
  have hx_ball : ∀ j, ∀ t ≥ -τ, ‖x j t‖ ≤ R := fun j t ht ↦ by
    by_cases ht0 : t ≤ 0
    · exact hx_init j t ⟨ht, ht0⟩
    · refine norm_le_of_deriv_inner_nonpos hR
        ((hx_cont j).mono (Ici_subset_Ici.2 (neg_nonpos.2 hτ)))
        (hx_init j 0 ⟨neg_nonpos.2 hτ, le_rfl⟩) ?_ t (not_le.1 ht0).le
      intro s hs hs_gt
      have hds := (hasDerivAt_pi.1 (hz.hasDerivAt hs).snd) j
      refine ⟨_, hds, ?_⟩
      dsimp only [retractCoupledField, ODE.historySegment_apply]
      rw [add_zero, inner_add_left]
      exact add_nonpos
        (inner_avg_retract_nonpos hR hs_gt fun _ ↦ (hφ.isWeightKernel.pos _ _).le)
        (inner_avg_retract_nonpos hR hs_gt fun _ ↦ (hρ.isWeightKernel.pos _ _).le)
  refine ⟨y, x, (isParticleSol_iff ..).2
    ⟨hy_cont, hx_cont, fun i t ht ↦ ?_, fun j t ht ↦ ?_, hy_eq, hx_eq⟩⟩
  · refine ((hasDerivAt_pi.1 (hz.hasDerivAt ht).fst) i).congr_deriv ?_
    dsimp only [retractCoupledField, ODE.historySegment_apply]
    rw [particleLeaderRHS_apply, add_zero, ← sub_eq_add_neg,
      radialRetract_eq_self (hy_ball i t (by linarith [hτ]))]
    refine congrArg (((m : ℝ)⁻¹) • ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [radialRetract_eq_self (hy_ball k (t - τ₁) (by linarith [le_max_left τ₁ τ₂]))]
  · refine ((hasDerivAt_pi.1 (hz.hasDerivAt ht).snd) j).congr_deriv ?_
    dsimp only [retractCoupledField, ODE.historySegment_apply]
    rw [particleFollowerRHS_apply, add_zero, ← sub_eq_add_neg,
      radialRetract_eq_self (hx_ball j t (by linarith [hτ]))]
    congr 1
    · refine congrArg (((N : ℝ)⁻¹) • ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [radialRetract_eq_self (hx_ball k (t - τ₂) (by linarith [le_max_right τ₁ τ₂]))]
    · refine congrArg (((m : ℝ)⁻¹) • ·) (Finset.sum_congr rfl fun l _ ↦ ?_)
      rw [← sub_eq_add_neg,
        radialRetract_eq_self (hy_ball l (t - τ₁) (by linarith [le_max_left τ₁ τ₂]))]

private lemma continuousOn_particleLeaderRHS_of_continuousOn {d m : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : Continuous (uncurry ψ)) {τ₁ : ℝ} {y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
    {S : Set ℝ} (hy : ∀ j, ContinuousOn (y j) S)
    (hy_delay : ∀ j, ContinuousOn (fun t ↦ y j (t - τ₁)) S) (i : Fin m) :
    ContinuousOn (fun t ↦ particleLeaderRHS ψ τ₁ y i t) S := by
  have hfn : (fun t ↦ particleLeaderRHS ψ τ₁ y i t) =
      fun t ↦ ((m : ℝ)⁻¹) • ∑ j : Fin m, ψ (y i t) (y j (t - τ₁)) • (y j (t - τ₁) - y i t) :=
    funext fun t ↦ particleLeaderRHS_apply ψ τ₁ y i t
  rw [hfn]
  exact (continuousOn_finsetSum (Finset.univ : Finset (Fin m)) fun j _ ↦
    (hψ.comp_continuousOn ((hy i).prodMk (hy_delay j))).smul ((hy_delay j).sub (hy i))).const_smul
    ((m : ℝ)⁻¹)

private lemma continuousOn_particleFollowerRHS_of_continuousOn {d m N : ℕ}
    {φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : Continuous (uncurry φ)) (hρ : Continuous (uncurry ρ)) {τ₁ τ₂ : ℝ}
    {y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {S : Set ℝ} (hx : ∀ j, ContinuousOn (x j) S)
    (hx_delay : ∀ j, ContinuousOn (fun t ↦ x j (t - τ₂)) S)
    (hy_delay : ∀ l, ContinuousOn (fun t ↦ y l (t - τ₁)) S) (i : Fin N) :
    ContinuousOn (fun t ↦ particleFollowerRHS φ ρ τ₁ τ₂ y x i t) S := by
  have hfn : (fun t ↦ particleFollowerRHS φ ρ τ₁ τ₂ y x i t) =
      fun t ↦
        ((N : ℝ)⁻¹) • ∑ j : Fin N, φ (x i t) (x j (t - τ₂)) • (x j (t - τ₂) - x i t) +
        ((m : ℝ)⁻¹) • ∑ j : Fin m, ρ (x i t) (y j (t - τ₁)) • (y j (t - τ₁) - x i t) :=
    funext fun t ↦ particleFollowerRHS_apply φ ρ τ₁ τ₂ y x i t
  rw [hfn]
  exact ((continuousOn_finsetSum (Finset.univ : Finset (Fin N)) fun j _ ↦
    (hφ.comp_continuousOn ((hx i).prodMk (hx_delay j))).smul
      ((hx_delay j).sub (hx i))).const_smul ((N : ℝ)⁻¹)).add
    ((continuousOn_finsetSum (Finset.univ : Finset (Fin m)) fun j _ ↦
      (hρ.comp_continuousOn ((hx i).prodMk (hy_delay j))).smul
        ((hy_delay j).sub (hx i))).const_smul ((m : ℝ)⁻¹))

private lemma hasDerivWithinAt_Ici_zero_of_continuousOn_rhs {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f g : ℝ → E}
    (hf_cont : ContinuousOn f (Ici 0)) (hg_cont : ContinuousOn g (Ici 0))
    (hf_deriv : ∀ t > 0, HasDerivAt f (g t) t) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt f (g t) (Ici 0) t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hf_int : ∀ u ≥ 0, f u = f 0 + ∫ s in 0..u, g s := fun u hu ↦ by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu
        (hf_cont.mono Icc_subset_Ici_self) (fun s hs ↦ hf_deriv s hs.1)
        ((hg_cont.mono (by rw [uIcc_of_le hu]; exact Icc_subset_Ici_self)).intervalIntegrable)
      rw [hftc]
      abel
    have hd_int : HasDerivWithinAt (fun u ↦ f 0 + ∫ s in 0..u, g s) (g 0) (Ici 0) 0 := by
      simpa using (intervalIntegral.integral_hasDerivWithinAt_right
        (IntervalIntegrable.refl (a := 0))
        ((hg_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
          measurableSet_Ioi 0)
        ((hg_cont 0 le_rfl).mono Ioi_subset_Ici_self)).const_add (f 0)
    exact hd_int.congr (fun u hu ↦ hf_int u hu) (hf_int 0 le_rfl)
  · exact (hf_deriv t ht_pos).hasDerivWithinAt

/-- Any leader trajectory in a coupled particle solution with `0 ≤ τ₁` is right-differentiable
at every `t ≥ 0` (including `t = 0`) with derivative `particleLeaderRHS ψ τ₁ y i t` within
`[0, ∞)`. -/
theorem hasDerivWithinAt_particleLeader_of_isParticleSol {d m N : ℕ}
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {τ₁ τ₂ : ℝ}
    {y₀ y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
    {x₀ x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ : IsWeightKernel ψ) (hτ₁ : 0 ≤ τ₁)
    (hsol : IsParticleSol ψ φ ρ τ₁ τ₂ y₀ x₀ y x)
    (i : Fin m) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (y i) (particleLeaderRHS ψ τ₁ y i t) (Ici 0) t := by
  obtain ⟨hy_cont, _, hy_deriv, _, _, _⟩ := (isParticleSol_iff ..).1 hsol
  have hτ : 0 ≤ max τ₁ τ₂ := le_max_of_le_left hτ₁
  have hy_cont0 : ∀ j, ContinuousOn (y j) (Ici 0) := fun j ↦
    (hy_cont j).mono (Ici_subset_Ici.2 (neg_nonpos.2 hτ))
  have hy_delay : ∀ j, ContinuousOn (fun s ↦ y j (s - τ₁)) (Ici 0) := fun j ↦
    (hy_cont j).comp (continuous_id.sub continuous_const).continuousOn
      fun s hs ↦ by simp only [mem_Ici] at hs ⊢; linarith [le_max_left τ₁ τ₂]
  exact hasDerivWithinAt_Ici_zero_of_continuousOn_rhs (hy_cont0 i)
    (continuousOn_particleLeaderRHS_of_continuousOn hψ.continuous hy_cont0 hy_delay i)
    (hy_deriv i) ht

/-- Any follower trajectory in a coupled particle solution with `0 ≤ max τ₁ τ₂` is
right-differentiable at every `t ≥ 0` (including `t = 0`) with derivative
`particleFollowerRHS φ ρ τ₁ τ₂ y x j t` within `[0, ∞)`. -/
theorem hasDerivWithinAt_particleFollower_of_isParticleSol {d m N : ℕ}
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {τ₁ τ₂ : ℝ}
    {y₀ y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
    {x₀ x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hφ : IsWeightKernel φ) (hρ : IsWeightKernel ρ) (hτ : 0 ≤ max τ₁ τ₂)
    (hsol : IsParticleSol ψ φ ρ τ₁ τ₂ y₀ x₀ y x)
    (j : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (x j) (particleFollowerRHS φ ρ τ₁ τ₂ y x j t) (Ici 0) t := by
  obtain ⟨hy_cont, hx_cont, _, hx_deriv, _, _⟩ := (isParticleSol_iff ..).1 hsol
  have hx_cont0 : ∀ k, ContinuousOn (x k) (Ici 0) := fun k ↦
    (hx_cont k).mono (Ici_subset_Ici.2 (neg_nonpos.2 hτ))
  have hx_delay : ∀ k, ContinuousOn (fun s ↦ x k (s - τ₂)) (Ici 0) := fun k ↦
    (hx_cont k).comp (continuous_id.sub continuous_const).continuousOn
      fun s hs ↦ by simp only [mem_Ici] at hs ⊢; linarith [le_max_right τ₁ τ₂]
  have hy_delay : ∀ l, ContinuousOn (fun s ↦ y l (s - τ₁)) (Ici 0) := fun l ↦
    (hy_cont l).comp (continuous_id.sub continuous_const).continuousOn
      fun s hs ↦ by simp only [mem_Ici] at hs ⊢; linarith [le_max_left τ₁ τ₂]
  exact hasDerivWithinAt_Ici_zero_of_continuousOn_rhs (hx_cont0 j)
    (continuousOn_particleFollowerRHS_of_continuousOn hφ.continuous hρ.continuous
      hx_cont0 hx_delay hy_delay j)
    (hx_deriv j) ht

private lemma isGlobalRetardedSol_retractCoupled_of_isParticleSol {d m N : ℕ}
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {τ₁ τ₂ : ℝ}
    {y₀ y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
    {x₀ x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ : IsWeightKernel ψ) (hφ : IsWeightKernel φ) (hρ : IsWeightKernel ρ)
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    (hsol : IsParticleSol ψ φ ρ τ₁ τ₂ y₀ x₀ y x) :
    ODE.IsGlobalRetardedSol (max τ₁ τ₂)
      (retractCoupledField ψ φ ρ τ₁ τ₂ (particleInitRadius (max τ₁ τ₂) y₀ x₀))
      (fun t ↦ (fun i ↦ y₀ i t, fun j ↦ x₀ j t))
      (fun t ↦ (fun i ↦ y i t, fun j ↦ x j t)) := by
  obtain ⟨hy_cont, hx_cont, _, _, hy_eq, hx_eq⟩ := (isParticleSol_iff ..).1 hsol
  have hτ : 0 ≤ max τ₁ τ₂ := le_max_of_le_left hτ₁
  have h_ball := norm_le_particleInitRadius_of_isParticleSol hψ hφ hρ hτ₁ hτ₂ hsol
  rw [ODE.isGlobalRetardedSol_iff]
  refine ⟨fun t ht ↦ Prod.ext (funext fun i ↦ hy_eq i t ht) (funext fun j ↦ hx_eq j t ht),
    (continuousOn_pi.2 hy_cont).prodMk (continuousOn_pi.2 hx_cont), fun t ht ↦ ?_⟩
  have hd_y : HasDerivWithinAt (fun s i ↦ y i s)
      (fun i ↦ particleLeaderRHS ψ τ₁ y i t) (Ici 0) t :=
    hasDerivWithinAt_pi.2 fun i ↦
      hasDerivWithinAt_particleLeader_of_isParticleSol hψ hτ₁ hsol i ht
  have hd_x : HasDerivWithinAt (fun s j ↦ x j s)
      (fun j ↦ particleFollowerRHS φ ρ τ₁ τ₂ y x j t) (Ici 0) t :=
    hasDerivWithinAt_pi.2 fun j ↦
      hasDerivWithinAt_particleFollower_of_isParticleSol hφ hρ hτ hsol j ht
  rw [mem_Ici] at ht
  refine (hd_y.prodMk hd_x).congr_deriv ?_
  dsimp only [retractCoupledField, ODE.historySegment_apply]
  rw [add_zero]
  refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
  · dsimp only
    rw [particleLeaderRHS_apply, ← sub_eq_add_neg,
      radialRetract_eq_self ((h_ball t (by linarith [ht, hτ])).1 i)]
    refine congrArg (((m : ℝ)⁻¹) • ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [radialRetract_eq_self ((h_ball (t - τ₁) (by linarith [ht, le_max_left τ₁ τ₂])).1 k)]
  · dsimp only
    rw [particleFollowerRHS_apply,
      radialRetract_eq_self ((h_ball t (by linarith [ht, hτ])).2 j)]
    congr 1
    · refine congrArg (((N : ℝ)⁻¹) • ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [← sub_eq_add_neg,
        radialRetract_eq_self ((h_ball (t - τ₂) (by linarith [ht, le_max_right τ₁ τ₂])).2 k)]
    · refine congrArg (((m : ℝ)⁻¹) • ·) (Finset.sum_congr rfl fun l _ ↦ ?_)
      rw [← sub_eq_add_neg,
        radialRetract_eq_self ((h_ball (t - τ₁) (by linarith [ht, le_max_left τ₁ τ₂])).1 l)]

/-- **Global uniqueness for coupled particle solutions** with initial histories agreeing on
`[-max τ₁ τ₂, 0]`: solutions coincide everywhere on `[-max τ₁ τ₂, ∞)`. -/
theorem eq_of_isParticleSol_of_eqOn {d m N : ℕ}
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Lψ Lφ Lρ : ℝ≥0}
    {τ₁ τ₂ : ℝ} {y₀₁ y₀₂ y₁ y₂ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
    {x₀₁ x₀₂ x₁ x₂ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ : IsLipWeightKernel ψ Lψ) (hφ : IsLipWeightKernel φ Lφ) (hρ : IsLipWeightKernel ρ Lρ)
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    (hsol₁ : IsParticleSol ψ φ ρ τ₁ τ₂ y₀₁ x₀₁ y₁ x₁)
    (hsol₂ : IsParticleSol ψ φ ρ τ₁ τ₂ y₀₂ x₀₂ y₂ x₂)
    (hy₀ : ∀ i, EqOn (y₀₁ i) (y₀₂ i) (Icc (-max τ₁ τ₂) 0))
    (hx₀ : ∀ j, EqOn (x₀₁ j) (x₀₂ j) (Icc (-max τ₁ τ₂) 0)) :
    (∀ i, ∀ t ≥ -max τ₁ τ₂, y₁ i t = y₂ i t) ∧
    (∀ j, ∀ t ≥ -max τ₁ τ₂, x₁ j t = x₂ j t) := by
  let τ : ℝ := max τ₁ τ₂
  have hτ : 0 ≤ τ := le_max_of_le_left hτ₁
  have hR_eq : particleInitRadius τ y₀₁ x₀₁ = particleInitRadius τ y₀₂ x₀₂ := by
    rw [particleInitRadius_def, particleInitRadius_def,
      finWindowRadius_congr hx₀, finWindowRadius_congr hy₀]
  have hz₁ := isGlobalRetardedSol_retractCoupled_of_isParticleSol
    hψ.isWeightKernel hφ.isWeightKernel hρ.isWeightKernel hτ₁ hτ₂ hsol₁
  have hz₂ := isGlobalRetardedSol_retractCoupled_of_isParticleSol
    hψ.isWeightKernel hφ.isWeightKernel hρ.isWeightKernel hτ₁ hτ₂ hsol₂
  rw [← hR_eq] at hz₂
  have heq := ODE.eqOn_of_isGlobalRetardedSol hτ
    (isRetardedLipschitz_retractCoupledField hψ hφ hρ hτ₁ hτ₂ (particleInitRadius_nonneg τ y₀₁ x₀₁))
    hz₁ hz₂ fun t ht ↦ Prod.ext (funext fun i ↦ hy₀ i ht) (funext fun j ↦ hx₀ j ht)
  exact ⟨fun i t ht ↦ congrFun (congrArg Prod.fst (heq ht)) i,
    fun j t ht ↦ congrFun (congrArg Prod.snd (heq ht)) j⟩

/-- **Global uniqueness for coupled particle solutions**: any two solutions with the same initial
data coincide everywhere on `[-max τ₁ τ₂, ∞)`. -/
theorem eq_of_isParticleSol {d m N : ℕ}
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Lψ Lφ Lρ : ℝ≥0}
    {τ₁ τ₂ : ℝ} {y₀ y₁ y₂ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
    {x₀ x₁ x₂ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ : IsLipWeightKernel ψ Lψ) (hφ : IsLipWeightKernel φ Lφ) (hρ : IsLipWeightKernel ρ Lρ)
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    (hsol₁ : IsParticleSol ψ φ ρ τ₁ τ₂ y₀ x₀ y₁ x₁)
    (hsol₂ : IsParticleSol ψ φ ρ τ₁ τ₂ y₀ x₀ y₂ x₂) :
    (∀ i, ∀ t ≥ -max τ₁ τ₂, y₁ i t = y₂ i t) ∧
    (∀ j, ∀ t ≥ -max τ₁ τ₂, x₁ j t = x₂ j t) :=
  eq_of_isParticleSol_of_eqOn hψ hφ hρ hτ₁ hτ₂ hsol₁ hsol₂
    (fun _ ↦ eqOn_refl _ _) (fun _ ↦ eqOn_refl _ _)

/-- **Global existence and uniqueness on `[-max τ₁ τ₂, ∞)`** for the coupled delayed particle
system with Lipschitz weight kernels and continuous initial histories. -/
theorem existsUnique_isParticleSol {d m N : ℕ}
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Lψ Lφ Lρ : ℝ≥0}
    {τ₁ τ₂ : ℝ} {y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
    {x₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ : IsLipWeightKernel ψ Lψ) (hφ : IsLipWeightKernel φ Lφ) (hρ : IsLipWeightKernel ρ Lρ)
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    (hy₀ : ∀ i, ContinuousOn (y₀ i) (Icc (-max τ₁ τ₂) 0))
    (hx₀ : ∀ j, ContinuousOn (x₀ j) (Icc (-max τ₁ τ₂) 0)) :
    ∃ (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
      (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)),
      IsParticleSol ψ φ ρ τ₁ τ₂ y₀ x₀ y x ∧
      ∀ y' x', IsParticleSol ψ φ ρ τ₁ τ₂ y₀ x₀ y' x' →
        (∀ i, ∀ t ≥ -max τ₁ τ₂, y' i t = y i t) ∧
        (∀ j, ∀ t ≥ -max τ₁ τ₂, x' j t = x j t) := by
  obtain ⟨y, x, hsol⟩ := exists_isParticleSol hψ hφ hρ hτ₁ hτ₂ hy₀ hx₀
  exact ⟨y, x, hsol, fun y' x' hsol' ↦ eq_of_isParticleSol hψ hφ hρ hτ₁ hτ₂ hsol' hsol⟩

end CoupledParticleSystem

/-! ### 3. Leader-Only ODE Well-Posedness and `C¹` Regularity -/

section LeaderSubsystem

/-- The leader component of any coupled particle solution with `0 ≤ τ₁` satisfies
`IsLeaderSolOn` on `[-τ₁, T)` for every `T : ℝ`. -/
theorem isParticleSol_leader_toIsLeaderSolOn {d m N : ℕ}
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {τ₁ τ₂ : ℝ}
    {y₀ y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
    {x₀ x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ : IsWeightKernel ψ) (hτ₁ : 0 ≤ τ₁)
    (hsol : IsParticleSol ψ φ ρ τ₁ τ₂ y₀ x₀ y x) (T : ℝ) :
    IsLeaderSolOn ψ τ₁ y₀ T y := by
  obtain ⟨hy_cont, _, _, _, hy_eq, _⟩ := (isParticleSol_iff ..).1 hsol
  rw [isLeaderSolOn_iff]
  refine ⟨fun i ↦ (hy_cont i).mono fun t ht ↦ le_trans (neg_le_neg (le_max_left τ₁ τ₂)) ht.1,
    fun i t ht ↦ hasDerivWithinAt_particleLeader_of_isParticleSol hψ hτ₁ hsol i ht.1,
    fun i t ht ↦ hy_eq i t ⟨le_trans (neg_le_neg (le_max_left τ₁ τ₂)) ht.1, ht.2⟩⟩

/-- **Global existence for the autonomous delayed leader subsystem** on `[-τ₁, T)` simultaneously
for all `T ≥ 0`. -/
theorem exists_global_isLeaderSolOn {d m : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Lψ : ℝ≥0}
    {τ₁ : ℝ} {y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ : IsLipWeightKernel ψ Lψ) (hτ₁ : 0 ≤ τ₁)
    (hy₀ : ∀ i, ContinuousOn (y₀ i) (Icc (-τ₁) 0)) :
    ∃ y : Fin m → ℝ → EuclideanSpace ℝ (Fin d), ∀ T ≥ 0, IsLeaderSolOn ψ τ₁ y₀ T y := by
  have hhy₀ : ∀ i, ContinuousOn (y₀ i) (Icc (-max τ₁ τ₁) 0) := by
    simpa only [max_self] using hy₀
  obtain ⟨y, _, hsol⟩ := exists_isParticleSol (N := 0) (x₀ := fun j ↦ Fin.elim0 j)
    hψ hψ hψ hτ₁ hτ₁ hhy₀ fun j ↦ Fin.elim0 j
  exact ⟨y, fun T _ ↦ isParticleSol_leader_toIsLeaderSolOn hψ.isWeightKernel hτ₁ hsol T⟩

/-- **Finite-horizon existence for the autonomous delayed leader subsystem** on `[-τ₁, T)`. -/
theorem exists_isLeaderSolOn {d m : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Lψ : ℝ≥0}
    {τ₁ T : ℝ} {y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ : IsLipWeightKernel ψ Lψ) (hτ₁ : 0 ≤ τ₁)
    (hy₀ : ∀ i, ContinuousOn (y₀ i) (Icc (-τ₁) 0)) :
    ∃ y : Fin m → ℝ → EuclideanSpace ℝ (Fin d), IsLeaderSolOn ψ τ₁ y₀ T y := by
  have hhy₀ : ∀ i, ContinuousOn (y₀ i) (Icc (-max τ₁ τ₁) 0) := by
    simpa only [max_self] using hy₀
  obtain ⟨y, _, hsol⟩ := exists_isParticleSol (N := 0) (x₀ := fun j ↦ Fin.elim0 j)
    hψ hψ hψ hτ₁ hτ₁ hhy₀ fun j ↦ Fin.elim0 j
  exact ⟨y, isParticleSol_leader_toIsLeaderSolOn hψ.isWeightKernel hτ₁ hsol T⟩

/-- **Uniqueness on `[-τ₁, T)`** for solutions of `IsLeaderSolOn` with Lipschitz
weight kernel and nonnegative delay. -/
theorem eqOn_of_isLeaderSolOn {d m : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Lψ : ℝ≥0}
    {τ₁ T : ℝ} {y₀ y₁ y₂ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ : IsLipWeightKernel ψ Lψ) (hτ₁ : 0 ≤ τ₁)
    (hy₁ : IsLeaderSolOn ψ τ₁ y₀ T y₁) (hy₂ : IsLeaderSolOn ψ τ₁ y₀ T y₂) :
    ∀ i, EqOn (y₁ i) (y₂ i) (Ico (-τ₁) T) := by
  intro i t ht
  obtain ⟨hy₁_cont, hy₁_deriv, hy₁_eq⟩ := (isLeaderSolOn_iff ..).1 hy₁
  obtain ⟨hy₂_cont, hy₂_deriv, hy₂_eq⟩ := (isLeaderSolOn_iff ..).1 hy₂
  by_cases ht0 : t ≤ 0
  · exact (hy₁_eq i t ⟨ht.1, ht0⟩).trans (hy₂_eq i t ⟨ht.1, ht0⟩).symm
  · have ht_pos : 0 < t := lt_of_not_ge ht0
    have hT_pos : 0 < T := ht_pos.trans ht.2
    have hy₀_cont : ∀ j, ContinuousOn (y₀ j) (Icc (-τ₁) 0) := fun j ↦
      ((hy₁_cont j).mono (Icc_subset_Ico_right hT_pos)).congr fun s hs ↦ (hy₁_eq j s hs).symm
    let R : ℝ := leaderInitRadius τ₁ y₀
    have hR : 0 ≤ R := leaderInitRadius_nonneg τ₁ y₀
    have hb₁ := norm_le_leaderInitRadius_of_isLeaderSolOn hψ.isWeightKernel hτ₁ hy₀_cont hy₁
    have hb₂ := norm_le_leaderInitRadius_of_isLeaderSolOn hψ.isWeightKernel hτ₁ hy₀_cont hy₂
    let f := retractCoupledField (m := m) (N := 0) ψ ψ ψ τ₁ τ₁ R
    have hf : ODE.IsRetardedLipschitz f τ₁
        (max (2 * (2 * R * (Lψ : ℝ) + kernelInfNorm ψ))
          (2 * (2 * R * (Lψ : ℝ) + kernelInfNorm ψ) +
            2 * (2 * R * (Lψ : ℝ) + kernelInfNorm ψ))) := by
      simpa only [max_self] using
        isRetardedLipschitz_retractCoupledField (m := m) (N := 0) hψ hψ hψ hτ₁ hτ₁ hR
    let η₀ : ℝ → (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin 0 → EuclideanSpace ℝ (Fin d)) :=
      fun s ↦ (fun j ↦ y₀ j s, fun j ↦ Fin.elim0 j)
    have hη₀ : ContinuousOn η₀ (Icc (-τ₁) 0) :=
      (continuousOn_pi.2 hy₀_cont).prodMk (continuousOn_pi.2 fun j ↦ Fin.elim0 j)
    obtain ⟨z, _, _, _, _, hz_uniq⟩ :=
      ODE.existsUnique_on_Icc_of_isRetardedLipschitz hτ₁ ht_pos.le hf hη₀
    have h_sol_to_int :
        ∀ yk : Fin m → ℝ → EuclideanSpace ℝ (Fin d),
          (∀ j, ContinuousOn (yk j) (Ico (-τ₁) T)) →
          (∀ j, ∀ s ∈ Ico 0 T,
            HasDerivWithinAt (yk j) (particleLeaderRHS ψ τ₁ yk j s) (Ici 0) s) →
          (∀ j, ∀ s ∈ Icc (-τ₁) 0, yk j s = y₀ j s) →
          (∀ j, ∀ s ∈ Ico (-τ₁) T, ‖yk j s‖ ≤ R) →
          EqOn (fun s ↦ (fun j ↦ yk j s, fun j ↦ Fin.elim0 j)) z (Icc (-τ₁) t) := by
      intro yk hcont hderiv heq hbound
      let zk : ℝ → (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin 0 → EuclideanSpace ℝ (Fin d)) :=
        fun s ↦ (fun j ↦ yk j s, fun j ↦ Fin.elim0 j)
      have hzk_eq : EqOn zk η₀ (Icc (-τ₁) 0) := fun s hs ↦
        Prod.ext (funext fun j ↦ heq j s hs) (funext fun j ↦ Fin.elim0 j)
      have hzk_cont : ContinuousOn zk (Icc (-τ₁) t) :=
        (continuousOn_pi.2 fun j ↦ (hcont j).mono (Icc_subset_Ico_right ht.2)).prodMk
          (continuousOn_pi.2 fun j ↦ Fin.elim0 j)
      refine hz_uniq zk hzk_eq hzk_cont fun u hu ↦ ?_
      have h_rhs_cont : ∀ j, ContinuousOn (fun s ↦ particleLeaderRHS ψ τ₁ yk j s) (Icc 0 u) :=
        fun j ↦ continuousOn_particleLeaderRHS_of_continuousOn hψ.isWeightKernel.continuous
          (fun l ↦ (hcont l).mono fun s (hs : s ∈ Icc 0 u) ↦
            ⟨by linarith [hs.1], hs.2.trans_lt (hu.2.trans_lt ht.2)⟩)
          (fun l ↦ (hcont l).comp (continuous_id.sub continuous_const).continuousOn
            fun s (hs : s ∈ Icc 0 u) ↦
              ⟨by linarith [hs.1], by linarith [hs.2, hu.2, ht.2]⟩)
          j
      have h_ftc : ∀ j, yk j u = y₀ j 0 + ∫ s in 0..u, particleLeaderRHS ψ τ₁ yk j s := by
        intro j
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1
          ((hcont j).mono fun s (hs : s ∈ Icc 0 u) ↦
            ⟨by linarith [hs.1], hs.2.trans_lt (hu.2.trans_lt ht.2)⟩)
          (fun s (hs : s ∈ Ioo 0 u) ↦
            (hderiv j s ⟨hs.1.le, lt_trans hs.2 (lt_of_le_of_lt hu.2 ht.2)⟩).hasDerivAt
              (Ici_mem_nhds hs.1))
          ((h_rhs_cont j).mono (by rw [uIcc_of_le hu.1])).intervalIntegrable
        rw [hftc, heq j 0 ⟨neg_nonpos.2 hτ₁, le_rfl⟩]
        abel
      have h_rhs_sub : ContinuousOn (fun s j ↦ particleLeaderRHS ψ τ₁ yk j s) (Icc 0 u) :=
        continuousOn_pi.2 h_rhs_cont
      let g : ℝ → (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin 0 → EuclideanSpace ℝ (Fin d)) :=
        fun s ↦ (fun j ↦ particleLeaderRHS ψ τ₁ yk j s, fun j ↦ Fin.elim0 j)
      have hg_int : IntervalIntegrable g volume 0 u :=
        ((h_rhs_sub.prodMk (continuousOn_pi.2 fun j ↦ Fin.elim0 j)).mono
          (by rw [uIcc_of_le hu.1])).intervalIntegrable
      have hg1_int : IntervalIntegrable (fun s j ↦ particleLeaderRHS ψ τ₁ yk j s) volume 0 u :=
        (h_rhs_sub.mono (by rw [uIcc_of_le hu.1])).intervalIntegrable
      have h_eq_on : EqOn (fun s ↦ f (ODE.historySegment zk s)) g (uIcc 0 u) := by
        intro s hs
        rw [uIcc_of_le hu.1] at hs
        dsimp only [f, retractCoupledField, ODE.historySegment_apply, zk, g]
        rw [add_zero]
        refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ Fin.elim0 j)
        dsimp only
        rw [particleLeaderRHS_apply, ← sub_eq_add_neg,
          radialRetract_eq_self
            (hbound j s ⟨by linarith [hs.1], hs.2.trans_lt (hu.2.trans_lt ht.2)⟩)]
        refine congrArg (((m : ℝ)⁻¹) • ·) (Finset.sum_congr rfl fun l _ ↦ ?_)
        rw [radialRetract_eq_self (hbound l (s - τ₁)
          ⟨by linarith [hs.1], by linarith [hs.2, hu.2, ht.2]⟩)]
      rw [intervalIntegral.integral_congr h_eq_on]
      refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ Fin.elim0 j)
      have hfst := (ContinuousLinearMap.fst ℝ (Fin m → EuclideanSpace ℝ (Fin d))
        (Fin 0 → EuclideanSpace ℝ (Fin d))).intervalIntegral_comp_comm hg_int
      have hproj := (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) j).intervalIntegral_comp_comm hg1_int
      have h_eval : (η₀ 0 + ∫ s in 0..u, g s).1 j =
          y₀ j 0 + ∫ s in 0..u, particleLeaderRHS ψ τ₁ yk j s := by
        change (η₀ 0).1 j +
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) j)
            ((ContinuousLinearMap.fst ℝ (Fin m → EuclideanSpace ℝ (Fin d))
              (Fin 0 → EuclideanSpace ℝ (Fin d))) (∫ s in 0..u, g s)) = _
        rw [← hfst]
        change (η₀ 0).1 j +
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) j)
            (∫ s in 0..u, fun l ↦ particleLeaderRHS ψ τ₁ yk l s) = _
        rw [← hproj]
        rfl
      rw [h_eval]
      exact h_ftc j
    have h1 := h_sol_to_int y₁ hy₁_cont hy₁_deriv hy₁_eq hb₁
    have h2 := h_sol_to_int y₂ hy₂_cont hy₂_deriv hy₂_eq hb₂
    have ht_mem : t ∈ Icc (-τ₁) t := ⟨ht.1, le_rfl⟩
    exact congrFun (congrArg Prod.fst ((h1 ht_mem).trans (h2 ht_mem).symm)) i

/-- **Continuous differentiability of leader trajectories**: for `0 ≤ τ₁` and a jointly continuous
kernel `ψ`, every solution of `IsLeaderSolOn ψ τ₁ y₀ T y` belongs to
`C¹([0, T))`. -/
theorem contDiffOn_of_isLeaderSolOn {d m : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {τ₁ T : ℝ} {y₀ y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ : Continuous (uncurry ψ)) (hτ₁ : 0 ≤ τ₁)
    (hy : IsLeaderSolOn ψ τ₁ y₀ T y) :
    ∀ i, ContDiffOn ℝ 1 (y i) (Ico 0 T) := by
  obtain ⟨hy_cont, hy_deriv, _⟩ := (isLeaderSolOn_iff ..).1 hy
  intro i
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ico 0 T)]
  have hderiv_Ico : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt (y i) (particleLeaderRHS ψ τ₁ y i t) (Ico 0 T) t := fun t ht ↦
    (hy_deriv i t ht).mono Ico_subset_Ici_self
  refine ⟨fun t ht ↦ (hderiv_Ico t ht).differentiableWithinAt, ?_⟩
  have hrhs_cont : ContinuousOn (fun t ↦ particleLeaderRHS ψ τ₁ y i t) (Ico 0 T) :=
    continuousOn_particleLeaderRHS_of_continuousOn hψ
      (fun j ↦ (hy_cont j).mono (Ico_subset_Ico_left (neg_nonpos.2 hτ₁)))
      (fun j ↦ (hy_cont j).comp (continuous_id.sub continuous_const).continuousOn
        fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      i
  exact hrhs_cont.congr fun t ht ↦
    (hderiv_Ico t ht).derivWithin (uniqueDiffOn_Ico 0 T t ht)

end LeaderSubsystem

/-! ### 4. Concrete Intended-Domain Non-Vacuity Witness -/

section Witness

/-- Concrete intended-domain witness in `EuclideanSpace ℝ (Fin 2)` with `m = 2` leaders, `N = 3`
followers, unit delays `τ₁ = τ₂ = 1`, non-constant Cucker--Smale weight kernel
`w(x, y) = (1 + ‖x - y‖ ^ 2)⁻¹`, and non-constant linear initial histories, yielding a unique
global coupled particle solution on `[-1, ∞)`. -/
theorem existsUnique_isParticleSol_concreteWitness :
    let w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x y ↦ (1 + ‖x - y‖ ^ 2)⁻¹
    let y₀ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun i t ↦ ((i : ℝ) + t) • EuclideanSpace.single 0 1
    let x₀ : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun j t ↦ ((j : ℝ) + 2 * t) • EuclideanSpace.single 1 1
    IsLipWeightKernel w 2 ∧
    w 0 (EuclideanSpace.single 0 1) ≠ w 0 0 ∧
    (∃ y x,
      IsParticleSol w w w 1 1 y₀ x₀ y x ∧
      (∀ y' x', IsParticleSol w w w 1 1 y₀ x₀ y' x' →
        (∀ i, ∀ t ≥ -1, y' i t = y i t) ∧
        (∀ j, ∀ t ≥ -1, x' j t = x j t)) ∧
      y 0 (-1) ≠ y 0 0 ∧
      y 0 0 ≠ y 1 0 ∧
      x 0 0 ≠ x 1 0 ∧
      (∀ t ≥ -1,
        (∀ i, ‖y i t‖ ≤ particleInitRadius 1 y₀ x₀) ∧
        (∀ j, ‖x j t‖ ≤ particleInitRadius 1 y₀ x₀))) := by
  dsimp only
  let w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x y ↦ (1 + ‖x - y‖ ^ 2)⁻¹
  let y₀ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun i t ↦ ((i : ℝ) + t) • EuclideanSpace.single 0 1
  let x₀ : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun j t ↦ ((j : ℝ) + 2 * t) • EuclideanSpace.single 1 1
  have hw_lip : LipschitzWith 2 (uncurry w) := by
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    rw [Real.dist_eq, uncurry_apply_pair, uncurry_apply_pair]
    set a : ℝ := ‖p.1 - p.2‖
    set b : ℝ := ‖q.1 - q.2‖
    have ha : 0 ≤ a := norm_nonneg _
    have hb : 0 ≤ b := norm_nonneg _
    have hden_a : 0 < 1 + a ^ 2 := by positivity
    have hden_b : 0 < 1 + b ^ 2 := by positivity
    have hid : w p.1 p.2 - w q.1 q.2 = (b - a) * ((a + b) / ((1 + a ^ 2) * (1 + b ^ 2))) := by
      simp only [w]
      change (1 + a ^ 2)⁻¹ - (1 + b ^ 2)⁻¹ = _
      field_simp
      ring
    have hfrac : |(a + b) / ((1 + a ^ 2) * (1 + b ^ 2))| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg (add_nonneg ha hb) (mul_pos hden_a hden_b).le),
        div_le_one (mul_pos hden_a hden_b)]
      nlinarith [sq_nonneg (a - 1), sq_nonneg (b - 1), sq_nonneg a, sq_nonneg b]
    have hdiff : |b - a| ≤ 2 * dist p q := by
      rw [abs_sub_comm]
      have h1 : |a - b| ≤ ‖(p.1 - p.2) - (q.1 - q.2)‖ := abs_norm_sub_norm_le _ _
      have h2 : ‖(p.1 - p.2) - (q.1 - q.2)‖ ≤ ‖p.1 - q.1‖ + ‖p.2 - q.2‖ := by
        rw [show (p.1 - p.2) - (q.1 - q.2) = (p.1 - q.1) - (p.2 - q.2) by abel]
        exact norm_sub_le _ _
      have h3 : ‖p.1 - q.1‖ ≤ dist p q := by rw [← dist_eq_norm]; exact le_max_left _ _
      have h4 : ‖p.2 - q.2‖ ≤ dist p q := by rw [← dist_eq_norm]; exact le_max_right _ _
      linarith
    rw [hid, abs_mul]
    calc
      |b - a| * |(a + b) / ((1 + a ^ 2) * (1 + b ^ 2))|
          ≤ |b - a| * 1 := mul_le_mul_of_nonneg_left hfrac (abs_nonneg _)
      _ = |b - a| := mul_one _
      _ ≤ (2 : ℝ≥0) * dist p q := by simpa using hdiff
  have hw_kernel : IsLipWeightKernel w 2 := by
    rw [isLipWeightKernel_iff]
    refine ⟨hw_lip, fun x y ↦ by positivity, 1,
      fun x y ↦ inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖x - y‖])⟩
  have hw_nonconst : w 0 (EuclideanSpace.single 0 1) ≠ w 0 0 := by
    have hnorm : ‖(0 : EuclideanSpace ℝ (Fin 2)) - EuclideanSpace.single 0 1‖ = 1 := by
      rw [zero_sub, norm_neg, PiLp.norm_single]
      norm_num
    simp only [w, hnorm, sub_self, norm_zero]
    norm_num
  have hy₀_cont : ∀ i, ContinuousOn (y₀ i) (Icc (-max (1 : ℝ) 1) 0) := fun i ↦
    ((continuous_const.add continuous_id).smul continuous_const).continuousOn
  have hx₀_cont : ∀ j, ContinuousOn (x₀ j) (Icc (-max (1 : ℝ) 1) 0) := fun j ↦
    ((continuous_const.add (continuous_const.mul continuous_id)).smul continuous_const).continuousOn
  obtain ⟨y, x, hsol, huniq⟩ :=
    existsUnique_isParticleSol hw_kernel hw_kernel hw_kernel zero_le_one zero_le_one
      hy₀_cont hx₀_cont
  have hmax : max (1 : ℝ) 1 = 1 := max_self 1
  have hball := norm_le_particleInitRadius_of_isParticleSol
    hw_kernel.isWeightKernel hw_kernel.isWeightKernel hw_kernel.isWeightKernel
    zero_le_one zero_le_one hsol
  rw [hmax] at huniq hball
  obtain ⟨_, _, _, _, hy_eq, hx_eq⟩ := (isParticleSol_iff ..).1 hsol
  rw [hmax] at hy_eq hx_eq
  have he0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0 := by
    intro h
    have := congrArg (‖·‖) h
    simp [PiLp.norm_single] at this
  have he1 : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ≠ 0 := by
    intro h
    have := congrArg (‖·‖) h
    simp [PiLp.norm_single] at this
  refine ⟨hw_kernel, hw_nonconst, y, x, hsol, huniq, ?_, ?_, ?_, hball⟩
  · rw [hy_eq 0 (-1) ⟨le_rfl, by norm_num⟩, hy_eq 0 0 ⟨by norm_num, le_rfl⟩]
    intro h
    dsimp only [y₀] at h
    norm_num at h
  · rw [hy_eq 0 0 ⟨by norm_num, le_rfl⟩, hy_eq 1 0 ⟨by norm_num, le_rfl⟩]
    intro h
    dsimp only [y₀] at h
    norm_num at h
    exact he0 h.symm
  · rw [hx_eq 0 0 ⟨by norm_num, le_rfl⟩, hx_eq 1 0 ⟨by norm_num, le_rfl⟩]
    intro h
    dsimp only [x₀] at h
    norm_num at h
    exact he1 h.symm

end Witness

end Papers.arxiv_2508_08157
