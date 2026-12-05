module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam Van Tran, Le Thi Thanh Hai, "Globally
   Finite time and Globally Fixed-time stable Dynamical Systems for solving Inverse
   Quasi-variational inequality problems", arXiv:2503.04590, https://arxiv.org/abs/2503.04590.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04590.Basic

import PaperLib.Analysis.ODE.PeanoDissipative
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Finite-Time Stability Analysis for IQVIPs (`arXiv:2503.04590`, Section 3)

Formalization of Section 3 (`\label{finite stability}`, lines 436–524 of
`main.tex`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Bhat–Bernstein Lyapunov criterion (`\label{lm1-finite}`, Theorem 3.1)**:
   - Direct Dini-derivative comparison lemmas (`antitoneOn_of_hasDerivAt_le_rpow`,
     `eq_zero_of_hasDerivAt_le_rpow`, `exists_settlingTime_of_hasDerivAt_le_rpow`) via
     `Real.antitoneOn_of_lowerLeftDini_nonpos_off_countable` and
     `Real.antitoneOn_of_lowerRightDini_nonpos_off_countable`.
   - Trajectory comparison (`bhatBernstein_trajectory_settling`), local finite-time stability
     (`bhatBernstein_local`), and global finite-time stability (`bhatBernstein_global`).
2. **Finite-time projection dynamical system (`\eqref{newydynamicalsystem-finite}`)**:
   - Vector field `finiteTimeField` with `_def`, zero-residual vanishing
     (`finiteTimeField_eq_zero_of_iqviResidual_eq_zero`), norm identity (`norm_finiteTimeField_eq`),
     global continuity (`continuous_finiteTimeField`, `continuous_finiteTimeField_of_assumptionA`),
     and global forward ODE existence on proper Hilbert spaces via Cauchy–Peano local existence
     and interval gluing (`exists_isGlobalForwardODESol_finiteTimeField`).
3. **Equilibrium characterization (Proposition 3.1 `\label{pro3-finite}` & Corollary 3.1
   `\label{pro4}`)**:
   - Equivalence of equilibria of `finiteTimeField` with zeros of `iqviResidual`, equilibria of
     `nominalField` (`\eqref{firstdynamicalsystem1}`) and `nominalFieldTimeVar`
     (`\eqref{firstdynamicalsystem}`), and solutions of `IQVIP(Φ, f)` (`\eqref{iqvip}`).
4. **Global finite-time stability (Theorem 3.2 `\label{tr2-fin}` & `(A)`-only sharpening)**:
   - Global finite-time stability and explicit settling-time bound under Assumption `(A)` plus
     `\eqref{dk cho beta}` (`isGloballyFiniteTimeStable_finiteTimeField`,
     `hasSettlingTimeBound_finiteTimeField`), as well as the sharper unconditional `(A)`-only
     result (`isGloballyFiniteTimeStable_finiteTimeField_of_assumptionA`,
     `hasSettlingTimeBound_finiteTimeField_of_assumptionA`). Note that in the intermediate proof
     line 517 of `main.tex`, `c / c^((γ - 2)/(γ - 1))` simplifies to `c^(1/(γ - 1))` rather than
     `c^(γ/(γ - 1))`; Theorem 3.2's existential statement (`∃ K > 0, ∃ p ∈ (0.5, 1), ...`) holds
     verbatim with `K = σ * (β - √(L^2 + α^2 - 2αβ) - μ)^(1/(γ - 1)) * 2^p`.
-/

@[expose] public section

open Filter Function Metric Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2503_04590

/-! ### 1. Bhat–Bernstein Lyapunov Theorem for Finite-Time Stability (Theorem 3.1) -/

section BhatBernstein

/-- Bhat–Bernstein settling-time upper bound `v₀ ^ (1 - p) / (K * (1 - p))` (Theorem 3.1). -/
noncomputable def bhatBernsteinSettlingBound (K p v₀ : ℝ) : ℝ :=
  v₀ ^ (1 - p) / (K * (1 - p))

/-- Definitional equality for `bhatBernsteinSettlingBound`. -/
theorem bhatBernsteinSettlingBound_def (K p v₀ : ℝ) :
    bhatBernsteinSettlingBound K p v₀ = v₀ ^ (1 - p) / (K * (1 - p)) := rfl

/-- Nonnegativity of `bhatBernsteinSettlingBound K p v₀` for `0 < K`, `p < 1`, and `0 ≤ v₀`. -/
theorem bhatBernsteinSettlingBound_nonneg {K p v₀ : ℝ} (hK : 0 < K) (hp₁ : p < 1) (hv₀ : 0 ≤ v₀) :
    0 ≤ bhatBernsteinSettlingBound K p v₀ :=
  div_nonneg (Real.rpow_nonneg hv₀ _) (mul_nonneg hK.le (sub_nonneg.mpr hp₁.le))

private lemma antitoneOn_of_hasDerivAt_le_rpow_Icc {K p T : ℝ} {v : ℝ → ℝ}
    (hK : 0 < K)
    (hv_cont : ContinuousOn v (Icc 0 T)) (hv_nn : ∀ t ∈ Icc 0 T, 0 ≤ v t)
    (hv_deriv : ∀ t ∈ Ioo 0 T, 0 < v t →
      ∃ v', HasDerivAt v v' t ∧ v' ≤ -K * (v t) ^ p) :
    AntitoneOn v (Icc 0 T) :=
  Real.antitoneOn_of_lowerLeftDini_nonpos_off_countable (convex_Icc 0 T) hv_cont
    ((countable_singleton (0 : ℝ)).union (countable_singleton T)) fun t ht ↦ by
      have ht_oo : t ∈ Ioo 0 T :=
        ⟨lt_of_le_of_ne ht.1.1 (Ne.symm fun h ↦ ht.2 (Or.inl h)),
         lt_of_le_of_ne ht.1.2 (fun h ↦ ht.2 (Or.inr h))⟩
      by_cases hv_pos : 0 < v t
      · obtain ⟨v', hv', hle⟩ := hv_deriv t ht_oo hv_pos
        have hpos_rhs : 0 < K * (v t) ^ p := mul_pos hK (Real.rpow_pos_of_pos hv_pos p)
        rw [(Real.hasDerivWithinAt_Iio_iff_dini.mp hv'.hasDerivWithinAt).2]
        exact EReal.coe_le_coe_iff.mpr (by linarith)
      · have hvt0 : v t = 0 := le_antisymm (not_lt.mp hv_pos) (hv_nn t ht.1)
        have hmin : IsLocalMin v t := by
          filter_upwards [Icc_mem_nhds ht_oo.1 ht_oo.2] with s hs
          rw [hvt0]; exact hv_nn s hs
        exact (Real.lowerLeftDini_le_upperLeftDini v t).trans hmin.upperLeftDini_nonpos

private lemma antitoneOn_of_hasDerivAt_le_rpow {K p : ℝ} {v : ℝ → ℝ}
    (hK : 0 < K)
    (hv_cont : ContinuousOn v (Ici 0)) (hv_nn : ∀ t ≥ 0, 0 ≤ v t)
    (hv_deriv : ∀ t > 0, 0 < v t →
      ∃ v', HasDerivAt v v' t ∧ v' ≤ -K * (v t) ^ p) :
    AntitoneOn v (Ici 0) :=
  Real.antitoneOn_of_lowerLeftDini_nonpos_off_countable (convex_Ici 0) hv_cont
    (countable_singleton 0) fun t ht ↦ by
      have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht.2)
      by_cases hv_pos : 0 < v t
      · obtain ⟨v', hv', hle⟩ := hv_deriv t ht_pos hv_pos
        have hpos_rhs : 0 < K * (v t) ^ p := mul_pos hK (Real.rpow_pos_of_pos hv_pos p)
        rw [(Real.hasDerivWithinAt_Iio_iff_dini.mp hv'.hasDerivWithinAt).2]
        exact EReal.coe_le_coe_iff.mpr (by linarith)
      · have hvt0 : v t = 0 := le_antisymm (not_lt.mp hv_pos) (hv_nn t ht.1)
        have hmin : IsLocalMin v t := by
          filter_upwards [Ici_mem_nhds ht_pos] with s hs
          rw [hvt0]; exact hv_nn s hs
        exact (Real.lowerLeftDini_le_upperLeftDini v t).trans hmin.upperLeftDini_nonpos

private lemma eq_zero_of_hasDerivAt_le_rpow {K p : ℝ} {v : ℝ → ℝ}
    (hK : 0 < K) (hp₁ : p < 1)
    (hv_cont : ContinuousOn v (Ici 0)) (hv_nn : ∀ t ≥ 0, 0 ≤ v t)
    (hv_deriv : ∀ t > 0, 0 < v t →
      ∃ v', HasDerivAt v v' t ∧ v' ≤ -K * (v t) ^ p) :
    ∀ t ≥ bhatBernsteinSettlingBound K p (v 0), v t = 0 := by
  have hanti := antitoneOn_of_hasDerivAt_le_rpow hK hv_cont hv_nn hv_deriv
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp₁
  have hden_pos : 0 < K * (1 - p) := mul_pos hK h1p_pos
  have hTmax_nn : 0 ≤ bhatBernsteinSettlingBound K p (v 0) :=
    bhatBernsteinSettlingBound_nonneg hK hp₁ (hv_nn 0 le_rfl)
  intro t ht
  by_contra hne
  have hvt_pos : 0 < v t := lt_of_le_of_ne (hv_nn t (hTmax_nn.trans ht)) (Ne.symm hne)
  have ht_pos : 0 < t := by
    refine lt_of_le_of_ne (hTmax_nn.trans ht) fun ht0 ↦ ?_
    rw [← ht0] at hvt_pos ht
    have hT0 : bhatBernsteinSettlingBound K p (v 0) = 0 := le_antisymm ht hTmax_nn
    rw [bhatBernsteinSettlingBound_def, div_eq_zero_iff] at hT0
    rcases hT0 with hpow | hden
    · exact (Real.rpow_pos_of_pos hvt_pos (1 - p)).ne' hpow
    · exact hden_pos.ne' hden
  have hvs_pos : ∀ s ∈ Icc 0 t, 0 < v s := fun s hs ↦
    hvt_pos.trans_le (hanti (mem_Ici.mpr hs.1) (mem_Ici.mpr ht_pos.le) hs.2)
  let W : ℝ → ℝ := fun s ↦ (v s) ^ (1 - p) / (K * (1 - p))
  let g : ℝ → ℝ := fun s ↦ W s + s
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    (((hv_cont.mono Icc_subset_Ici_self).rpow_const
      fun s hs ↦ Or.inl (hvs_pos s hs).ne').div_const (K * (1 - p))).add continuousOn_id
  have hg_anti : AntitoneOn g (Icc 0 t) :=
    Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Icc 0 t) hg_cont
      (countable_singleton 0) fun s hs ↦ by
        have hs_pos : 0 < s := lt_of_le_of_ne hs.1.1 (Ne.symm hs.2)
        have hvs : 0 < v s := hvs_pos s hs.1
        obtain ⟨v', hv', hle⟩ := hv_deriv s hs_pos hvs
        have hW_deriv : HasDerivAt W (((1 - p) * (v s) ^ ((1 - p) - 1) * v') / (K * (1 - p))) s :=
          ((hv'.rpow_const (p := 1 - p) (Or.inl hvs.ne')).div_const (K * (1 - p))).congr_deriv
            (by ring)
        have hg_deriv : HasDerivAt g
            (((1 - p) * (v s) ^ ((1 - p) - 1) * v') / (K * (1 - p)) + 1) s :=
          hW_deriv.add (hasDerivAt_id s)
        have hd_le : ((1 - p) * (v s) ^ ((1 - p) - 1) * v') / (K * (1 - p)) + 1 ≤ 0 := by
          have hrpow_nn : 0 ≤ (v s) ^ ((1 - p) - 1) := Real.rpow_nonneg hvs.le _
          have h1 : ((1 - p) * (v s) ^ ((1 - p) - 1) * v') / (K * (1 - p)) ≤
              ((1 - p) * (v s) ^ ((1 - p) - 1) * (-K * (v s) ^ p)) / (K * (1 - p)) := by
            gcongr
          have h2 : ((1 - p) * (v s) ^ ((1 - p) - 1) * (-K * (v s) ^ p)) / (K * (1 - p)) = -1 := by
            have hprod : (v s) ^ ((1 - p) - 1) * (v s) ^ p = 1 := by
              rw [← Real.rpow_add hvs, show (1 - p) - 1 + p = (0 : ℝ) by ring, Real.rpow_zero]
            calc ((1 - p) * (v s) ^ ((1 - p) - 1) * (-K * (v s) ^ p)) / (K * (1 - p))
                = -((K * (1 - p)) * ((v s) ^ ((1 - p) - 1) * (v s) ^ p)) / (K * (1 - p)) := by
                    ring
              _ = -((K * (1 - p)) * 1) / (K * (1 - p)) := by rw [hprod]
              _ = -1 := by field_simp [hden_pos.ne']
          linarith
        rw [(Real.hasDerivWithinAt_Ioi_iff_dini.mp hg_deriv.hasDerivWithinAt).2]
        exact EReal.coe_le_coe_iff.mpr hd_le
  have hgt_le : g t ≤ g 0 := hg_anti ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ ht_pos.le
  have hWt_pos : 0 < W t := div_pos (Real.rpow_pos_of_pos hvt_pos (1 - p)) hden_pos
  dsimp only [g, W] at hgt_le
  rw [add_zero] at hgt_le
  change (v t) ^ (1 - p) / (K * (1 - p)) + t ≤ bhatBernsteinSettlingBound K p (v 0) at hgt_le
  linarith

private lemma exists_settlingTime_of_hasDerivAt_le_rpow {K p : ℝ} {v : ℝ → ℝ}
    (hK : 0 < K) (hp₁ : p < 1)
    (hv_cont : ContinuousOn v (Ici 0)) (hv_nn : ∀ t ≥ 0, 0 ≤ v t) (hv₀_pos : 0 < v 0)
    (hv_deriv : ∀ t > 0, 0 < v t →
      ∃ v', HasDerivAt v v' t ∧ v' ≤ -K * (v t) ^ p) :
    ∃ τ > (0 : ℝ), τ ≤ bhatBernsteinSettlingBound K p (v 0) ∧
      (∀ t ∈ Ico 0 τ, 0 < v t) ∧ ∀ t ≥ τ, v t = 0 := by
  have hanti := antitoneOn_of_hasDerivAt_le_rpow hK hv_cont hv_nn hv_deriv
  have heq0 := eq_zero_of_hasDerivAt_le_rpow hK hp₁ hv_cont hv_nn hv_deriv
  let Tmax : ℝ := bhatBernsteinSettlingBound K p (v 0)
  have hTmax_nn : 0 ≤ Tmax := bhatBernsteinSettlingBound_nonneg hK hp₁ hv₀_pos.le
  let Z : Set ℝ := {t ∈ Ici (0 : ℝ) | v t = 0}
  have hZ_closed : IsClosed Z :=
    hv_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
  have hZ_ne : Z.Nonempty := ⟨Tmax, hTmax_nn, heq0 Tmax le_rfl⟩
  have hZ_bdd : BddBelow Z := ⟨0, fun _ ht ↦ ht.1⟩
  let τ : ℝ := sInf Z
  have hτ_mem : τ ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
  have hτ_pos : 0 < τ := lt_of_le_of_ne hτ_mem.1 fun h0 ↦ by
    have hvτ := hτ_mem.2
    rw [← h0] at hvτ
    linarith
  have hτ_le : τ ≤ Tmax := csInf_le hZ_bdd ⟨hTmax_nn, heq0 Tmax le_rfl⟩
  refine ⟨τ, hτ_pos, hτ_le, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · refine lt_of_le_of_ne (hv_nn t ht.1) fun h0 ↦ ?_
    have hle : τ ≤ t := csInf_le hZ_bdd ⟨ht.1, h0.symm⟩
    linarith [ht.2]
  · exact le_antisymm
      ((hanti (mem_Ici.mpr hτ_mem.1) (mem_Ici.mpr (hτ_mem.1.trans ht)) ht).trans_eq hτ_mem.2)
      (hv_nn t (hτ_mem.1.trans ht))

section TrajectoryAndLyapunov

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- **Trajectory-level Bhat–Bernstein comparison (Theorem 3.1, `\label{lm1-finite}`)**:
along any global forward solution `u` remaining in `U`, `V (u t)` is nonincreasing and `u(t)`
converges to `u*` in finite time `τ ≤ V(u₀)^(1 - p) / (K * (1 - p))`, remaining equal to `u*`
for all `t ≥ τ`. -/
theorem bhatBernstein_trajectory_settling {T : H → H} {U : Set H} {uStar u₀ : H}
    {V : H → ℝ} {V' : H → H →L[ℝ] ℝ} {K p : ℝ}
    (hK : 0 < K) (hp₁ : p < 1)
    (hV₀ : V uStar = 0) (hV_pos : ∀ u ∈ U \ {uStar}, 0 < V u)
    (hV' : ∀ u ∈ U, HasFDerivAt V (V' u) u)
    (hVdiss : ∀ u ∈ U \ {uStar}, V' u (T u) ≤ -K * (V u) ^ p)
    {u : ℝ → H} (hu : ODE.IsGlobalForwardODESol T Set.univ u₀ u)
    (huU : ∀ t ≥ 0, u t ∈ U) :
    AntitoneOn (fun t ↦ V (u t)) (Ici 0) ∧
      (∀ t ≥ bhatBernsteinSettlingBound K p (V u₀), u t = uStar) ∧
      (u₀ ≠ uStar →
        ∃ τ > (0 : ℝ), τ ≤ bhatBernsteinSettlingBound K p (V u₀) ∧
          (∀ t ∈ Ico 0 τ, u t ∈ U \ {uStar}) ∧
          Tendsto u (𝓝 τ) (𝓝 uStar) ∧
          ∀ t ≥ τ, u t = uStar) := by
  let v : ℝ → ℝ := fun t ↦ V (u t)
  have hv_eq_zero : ∀ t ≥ 0, v t = 0 ↔ u t = uStar := fun t ht ↦ by
    refine ⟨fun hv0 ↦ by_contra fun hne ↦ ?_, fun heq ↦ by simp [v, heq, hV₀]⟩
    linarith [hV_pos (u t) ⟨huU t ht, hne⟩]
  have hv_nn : ∀ t ≥ 0, 0 ≤ v t := fun t ht ↦ by
    rcases eq_or_ne (u t) uStar with heq | hne
    · simp [v, heq, hV₀]
    · exact (hV_pos (u t) ⟨huU t ht, hne⟩).le
  have hv_cont : ContinuousOn v (Ici 0) := fun t ht ↦
    ((hV' (u t) (huU t ht)).continuousAt.continuousWithinAt).comp (hu.continuousOn t ht)
      (mapsTo_univ u (Ici 0))
  have hv_deriv : ∀ t > 0, 0 < v t →
      ∃ v', HasDerivAt v v' t ∧ v' ≤ -K * (v t) ^ p := fun t ht hvt ↦ by
    have hne : u t ≠ uStar := fun heq ↦ by simp [v, heq, hV₀] at hvt
    refine ⟨V' (u t) (T (u t)),
      (hV' (u t) (huU t ht.le)).comp_hasDerivAt t (hu.hasDerivAt ht),
      hVdiss (u t) ⟨huU t ht.le, hne⟩⟩
  have hanti := antitoneOn_of_hasDerivAt_le_rpow hK hv_cont hv_nn hv_deriv
  have heq0 := eq_zero_of_hasDerivAt_le_rpow hK hp₁ hv_cont hv_nn hv_deriv
  have hTmax_nn : 0 ≤ bhatBernsteinSettlingBound K p (V u₀) :=
    bhatBernsteinSettlingBound_nonneg hK hp₁ (by simpa [v, hu.apply_zero] using hv_nn 0 le_rfl)
  refine ⟨hanti, fun t ht ↦ ?_, fun hu₀_ne ↦ ?_⟩
  · have hv0 : v t = 0 := heq0 t (by simpa only [v, hu.apply_zero] using ht)
    exact (hv_eq_zero t (hTmax_nn.trans ht)).mp hv0
  · have hv₀_pos : 0 < v 0 := by
      dsimp only [v]; rw [hu.apply_zero]
      exact hV_pos u₀ ⟨by simpa [hu.apply_zero] using huU 0 le_rfl, hu₀_ne⟩
    obtain ⟨τ, hτ_pos, hτ_le, hv_pos_ico, hv_zero_ici⟩ :=
      exists_settlingTime_of_hasDerivAt_le_rpow hK hp₁ hv_cont hv_nn hv₀_pos hv_deriv
    rw [show v 0 = V u₀ by dsimp only [v]; rw [hu.apply_zero]] at hτ_le
    have huτ : u τ = uStar := (hv_eq_zero τ hτ_pos.le).mp (hv_zero_ici τ le_rfl)
    have hlim : Tendsto u (𝓝 τ) (𝓝 uStar) := by
      rw [← huτ]
      exact ((hu.continuousOn τ hτ_pos.le).continuousAt (Ici_mem_nhds hτ_pos)).tendsto
    refine ⟨τ, hτ_pos, hτ_le, fun t ht ↦ ⟨huU t ht.1, fun heq ↦ ?_⟩, hlim,
      fun t ht ↦ (hv_eq_zero t (hτ_pos.le.trans ht)).mp (hv_zero_ici t ht)⟩
    have hv_zero : v t = 0 := (hv_eq_zero t ht.1).mpr heq
    linarith [hv_pos_ico t ht]

private lemma exists_sphere_lyapunov_barrier [ProperSpace H] {T : H → H} {U : Set H} {uStar : H}
    {V : H → ℝ} {V' : H → H →L[ℝ] ℝ} {K p ε : ℝ}
    (hK : 0 < K) (hε : 0 < ε) (hball_sub : closedBall uStar ε ⊆ U)
    (hV₀ : V uStar = 0) (hV_pos : ∀ u ∈ U \ {uStar}, 0 < V u)
    (hV' : ∀ u ∈ U, HasFDerivAt V (V' u) u)
    (hVdiss : ∀ u ∈ U \ {uStar}, V' u (T u) ≤ -K * (V u) ^ p) :
    ∃ m > (0 : ℝ),
      (∀ u ∈ closedBall uStar ε, V u < m → u ∈ ball uStar ε) ∧
      ∀ {u₀ : H} {u : ℝ → H}, u₀ ∈ ball uStar ε → V u₀ < m →
        ODE.IsGlobalForwardODESol T Set.univ u₀ u →
        ∀ t ≥ 0, u t ∈ ball uStar ε ∧ V (u t) ≤ V u₀ := by
  rcases subsingleton_or_nontrivial H with _ | _
  · refine ⟨1, zero_lt_one, fun u _ _ ↦ ?_, fun {u₀ u} _ _ _ t _ ↦ ?_⟩
    · rw [Subsingleton.elim u uStar]; exact mem_ball_self hε
    · rw [Subsingleton.elim (u t) uStar, Subsingleton.elim u₀ uStar]
      exact ⟨mem_ball_self hε, le_rfl⟩
  · obtain ⟨wε, hwε⟩ := (NormedSpace.sphere_nonempty (x := uStar) (r := ε)).mpr hε.le
    have hV_cont : ContinuousOn V U := fun u hu ↦ (hV' u hu).continuousAt.continuousWithinAt
    have hsphere_sub : sphere uStar ε ⊆ U := sphere_subset_closedBall.trans hball_sub
    obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
      (isCompact_sphere uStar ε).exists_isMinOn ⟨wε, hwε⟩ (hV_cont.mono hsphere_sub)
    have hw₀_ne : w₀ ≠ uStar := fun h0 ↦ by
      rw [mem_sphere, h0, dist_self] at hw₀_mem
      linarith
    have hm_pos : 0 < V w₀ := hV_pos w₀ ⟨hsphere_sub hw₀_mem, hw₀_ne⟩
    have hball_of_lt : ∀ u ∈ closedBall uStar ε, V u < V w₀ → u ∈ ball uStar ε := by
      intro u hu hVlt
      rw [mem_ball]
      refine lt_of_le_of_ne (mem_closedBall.mp hu) fun hdist ↦ ?_
      have hw₀_le : V w₀ ≤ V u := hw₀_min (mem_sphere.mpr hdist)
      linarith
    refine ⟨V w₀, hm_pos, hball_of_lt, fun {u₀ u} hu₀ hVu₀ hu t ht ↦ ?_⟩
    have hstay_ball : ∀ s ≥ 0, u s ∈ ball uStar ε := by
      intro s hs
      by_contra hnot
      rw [mem_ball, not_lt] at hnot
      let A : Set ℝ := {r ∈ Icc 0 s | ε ≤ dist (u r) uStar}
      have hdist_cont : ContinuousOn (fun r ↦ dist (u r) uStar) (Icc 0 s) :=
        (continuous_id.dist continuous_const).comp_continuousOn
          (hu.continuousOn.mono Icc_subset_Ici_self)
      have hA_closed : IsClosed A :=
        hdist_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hA_ne : A.Nonempty := ⟨s, ⟨hs, le_rfl⟩, hnot⟩
      let tstar : ℝ := sInf A
      have htstar_mem : tstar ∈ A := hA_closed.csInf_mem hA_ne ⟨0, fun _ hr ↦ hr.1.1⟩
      have htstar_pos : 0 < tstar := lt_of_le_of_ne htstar_mem.1.1 fun h0 ↦ by
        have hge := htstar_mem.2
        rw [← h0, hu.apply_zero] at hge
        linarith [mem_ball.mp hu₀]
      have hbefore : ∀ r ∈ Ico 0 tstar, dist (u r) uStar < ε := fun r hr ↦ by_contra fun hge ↦
        not_le_of_gt hr.2 (csInf_le ⟨0, fun _ h ↦ h.1.1⟩
          ⟨⟨hr.1, hr.2.le.trans htstar_mem.1.2⟩, not_lt.mp hge⟩)
      have hd_le : dist (u tstar) uStar ≤ ε := by
        have hne : (𝓝[Ico 0 tstar] tstar).NeBot := by
          rw [nhdsWithin_Ico_eq_nhdsLT htstar_pos]; infer_instance
        exact le_of_tendsto
          ((hdist_cont tstar htstar_mem.1).mono fun r (hr : r ∈ Ico 0 tstar) ↦
            ⟨hr.1, hr.2.le.trans htstar_mem.1.2⟩)
          (eventually_nhdsWithin_of_forall fun r hr ↦ (hbefore r hr).le)
      have hdist_eq : dist (u tstar) uStar = ε := le_antisymm hd_le htstar_mem.2
      have hIcc_sub_U : ∀ r ∈ Icc 0 tstar, u r ∈ U := fun r hr ↦ by
        rcases hr.2.eq_or_lt with rfl | hlt
        · exact hball_sub (mem_closedBall.mpr hd_le)
        · exact hball_sub (ball_subset_closedBall (mem_ball.mpr (hbefore r ⟨hr.1, hlt⟩)))
      have hv_cont : ContinuousOn (fun r ↦ V (u r)) (Icc 0 tstar) := fun r hr ↦
        ((hV' (u r) (hIcc_sub_U r hr)).continuousAt.continuousWithinAt).comp
          (hu.continuousOn.mono Icc_subset_Ici_self r hr) (mapsTo_univ u (Icc 0 tstar))
      have hv_nn : ∀ r ∈ Icc 0 tstar, 0 ≤ V (u r) := fun r hr ↦ by
        rcases eq_or_ne (u r) uStar with heq | hne
        · simp [heq, hV₀]
        · exact (hV_pos (u r) ⟨hIcc_sub_U r hr, hne⟩).le
      have hanti_icc := antitoneOn_of_hasDerivAt_le_rpow_Icc hK hv_cont hv_nn
        fun r hr hvr ↦ by
          have hne : u r ≠ uStar := fun heq ↦ by simp [heq, hV₀] at hvr
          exact ⟨V' (u r) (T (u r)),
            (hV' (u r) (hIcc_sub_U r (Ioo_subset_Icc_self hr))).comp_hasDerivAt r
              (hu.hasDerivAt hr.1),
            hVdiss (u r) ⟨hIcc_sub_U r (Ioo_subset_Icc_self hr), hne⟩⟩
      have hV_le : V (u tstar) ≤ V u₀ := by
        have h := hanti_icc ⟨le_rfl, htstar_pos.le⟩ ⟨htstar_pos.le, le_rfl⟩ htstar_pos.le
        dsimp only at h
        rwa [hu.apply_zero] at h
      have hw₀_le : V w₀ ≤ V (u tstar) := hw₀_min (mem_sphere.mpr hdist_eq)
      linarith
    have hIcc_sub_U : ∀ s ∈ Icc 0 t, u s ∈ U := fun s hs ↦
      hball_sub (ball_subset_closedBall (hstay_ball s hs.1))
    have hv_cont : ContinuousOn (fun s ↦ V (u s)) (Icc 0 t) := fun s hs ↦
      ((hV' (u s) (hIcc_sub_U s hs)).continuousAt.continuousWithinAt).comp
        (hu.continuousOn.mono Icc_subset_Ici_self s hs) (mapsTo_univ u (Icc 0 t))
    have hv_nn : ∀ s ∈ Icc 0 t, 0 ≤ V (u s) := fun s hs ↦ by
      rcases eq_or_ne (u s) uStar with heq | hne
      · simp [heq, hV₀]
      · exact (hV_pos (u s) ⟨hIcc_sub_U s hs, hne⟩).le
    have hanti_icc := antitoneOn_of_hasDerivAt_le_rpow_Icc hK hv_cont hv_nn
      fun s hs hvs ↦ by
        have hne : u s ≠ uStar := fun heq ↦ by simp [heq, hV₀] at hvs
        exact ⟨V' (u s) (T (u s)),
          (hV' (u s) (hIcc_sub_U s (Ioo_subset_Icc_self hs))).comp_hasDerivAt s
            (hu.hasDerivAt hs.1),
          hVdiss (u s) ⟨hIcc_sub_U s (Ioo_subset_Icc_self hs), hne⟩⟩
    exact ⟨hstay_ball t ht,
      by simpa [hu.apply_zero] using hanti_icc ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht⟩

/-- **Theorem 3.1, local form (`\label{lm1-finite}`)**: on a proper real normed space `H`, if `U`
is an open neighborhood of the equilibrium `u*`, `T` is continuous on `U`, `V` is Fréchet
differentiable on `U` with `V(u*) = 0`, `V(u) > 0` on `U \ {u*}`, and
`V'(u)(T(u)) ≤ -K * V(u)^p` on `U \ {u*}` (`0 < K`, `0 < p < 1`), then `u*` is finite-time stable
with an open basin `N ⊆ U` carrying the quantitative settling-time bound
`τ ≤ V(u₀)^(1 - p) / (K * (1 - p))`. -/
theorem bhatBernstein_local [ProperSpace H] {T : H → H} {U : Set H} {uStar : H}
    {V : H → ℝ} {V' : H → H →L[ℝ] ℝ} {K p : ℝ}
    (hU : IsOpen U) (huStar : uStar ∈ U) (hEq : IsEquilibrium T uStar)
    (hT_cont : ContinuousOn T U)
    (hV₀ : V uStar = 0) (hV_pos : ∀ u ∈ U \ {uStar}, 0 < V u)
    (hV' : ∀ u ∈ U, HasFDerivAt V (V' u) u)
    (hVdiss : ∀ u ∈ U \ {uStar}, V' u (T u) ≤ -K * (V u) ^ p)
    (hK : 0 < K) (hp₁ : p < 1) :
    IsFiniteTimeStable T uStar ∧
      ∃ N : Set H, IsOpen N ∧ uStar ∈ N ∧ N ⊆ U ∧
        HasSettlingTimeBound T uStar N (bhatBernsteinSettlingBound K p ∘ V) := by
  obtain ⟨r, hr_pos, hball_r⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds huStar)
  have hV_cont : ContinuousOn V U := fun u hu ↦ (hV' u hu).continuousAt.continuousWithinAt
  have hlyap : ODE.IsLyapunovStableOn T Set.univ uStar := fun ε hε ↦ by
    let ε' : ℝ := min ε r
    have hε'_pos : 0 < ε' := lt_min hε hr_pos
    have hε'_le_r : ε' ≤ r := min_le_right _ _
    obtain ⟨m, hm_pos, _, htrap⟩ := exists_sphere_lyapunov_barrier hK hε'_pos
      ((closedBall_subset_closedBall hε'_le_r).trans hball_r) hV₀ hV_pos hV' hVdiss
    have hV_cont_at : ContinuousAt V uStar := (hV' uStar huStar).continuousAt
    obtain ⟨δ₁, hδ₁, hV_lt⟩ := Metric.mem_nhds_iff.mp
      (hV_cont_at.preimage_mem_nhds (Iio_mem_nhds (by rwa [hV₀])))
    refine ⟨min δ₁ ε', lt_min hδ₁ hε'_pos, fun u₀ _ hu₀ u hu t ht ↦ ?_⟩
    have hu₀_ball : u₀ ∈ ball uStar ε' :=
      (mem_ball.mpr (hu₀.trans_le (min_le_right _ _)))
    have hVu₀ : V u₀ < m := hV_lt (hu₀.trans_le (min_le_left _ _))
    exact (mem_ball.mp (htrap hu₀_ball hVu₀ hu t ht).1).trans_le (min_le_left _ _)
  obtain ⟨mr, hmr_pos, hball_of_lt, htrap_r⟩ := exists_sphere_lyapunov_barrier hK hr_pos
    hball_r hV₀ hV_pos hV' hVdiss
  let N : Set H := {u ∈ ball uStar r | V u < mr}
  have hN_open : IsOpen N := by
    have hcont_ball : ContinuousOn V (ball uStar r) :=
      hV_cont.mono (ball_subset_closedBall.trans hball_r)
    have hsub_open : IsOpen {u : ball uStar r | V u.1 < mr} :=
      isOpen_Iio.preimage hcont_ball.domRestrict
    rcases isOpen_induced_iff.mp hsub_open with ⟨W, hW_open, hW_eq⟩
    have hN_eq : N = ball uStar r ∩ W := by
      ext u
      simp only [N, mem_ofPred_eq, mem_inter_iff]
      refine ⟨fun ⟨hub, hV⟩ ↦ ⟨hub, ?_⟩, fun ⟨hub, huW⟩ ↦ ⟨hub, ?_⟩⟩
      · have : (⟨u, hub⟩ : ball uStar r) ∈ {x : ball uStar r | V x.1 < mr} := hV
        rw [← hW_eq] at this; exact this
      · have : (⟨u, hub⟩ : ball uStar r) ∈ {x : ball uStar r | V x.1 < mr} := by
          rw [← hW_eq]; exact huW
        exact this
    rw [hN_eq]; exact isOpen_ball.inter hW_open
  have huStar_N : uStar ∈ N := ⟨mem_ball_self hr_pos, by rwa [hV₀]⟩
  have hN_sub_U : N ⊆ U := fun u hu ↦ hball_r (ball_subset_closedBall hu.1)
  obtain ⟨M, hM⟩ := (isCompact_closedBall uStar r).exists_bound_of_continuousOn
    (hT_cont.mono hball_r)
  let M₀ : ℝ := max M 0 + 1
  have hM₀_pos : 0 < M₀ := by positivity
  have hex_N : ∀ u₀ ∈ N, ∃ u : ℝ → H, ODE.IsGlobalForwardODESol T Set.univ u₀ u := by
    intro u₀ hu₀
    let K₀ : Set H := {y ∈ closedBall uStar r | V y ≤ V u₀}
    have hK₀_closed : IsClosed K₀ :=
      (hV_cont.mono hball_r).preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic
    have hK₀_comp : IsCompact K₀ :=
      (isCompact_closedBall uStar r).of_isClosed_subset hK₀_closed fun _ hy ↦ hy.1
    have hK₀_sub : K₀ ⊆ ball uStar r := fun y hy ↦
      hball_of_lt y hy.1 (hy.2.trans_lt hu₀.2)
    have hK₀_ne : K₀.Nonempty := ⟨u₀, ball_subset_closedBall hu₀.1, le_rfl⟩
    let gap : H → ℝ := fun y ↦ r - dist y uStar
    have hgap_cont : Continuous gap := continuous_const.sub (continuous_id.dist continuous_const)
    obtain ⟨y_min, hy_min_mem, hy_min_le⟩ :=
      hK₀_comp.exists_isMinOn hK₀_ne hgap_cont.continuousOn
    let ρ : ℝ := gap y_min
    have hρ_pos : 0 < ρ := sub_pos.mpr (mem_ball.mp (hK₀_sub hy_min_mem))
    let h_step : ℝ := ρ / M₀
    have hh_pos : 0 < h_step := div_pos hρ_pos hM₀_pos
    have hstep_local : ∀ y ∈ K₀, ∃ w : ℝ → H,
        ODE.IsLocalForwardODESol T Set.univ y h_step w ∧ w h_step ∈ K₀ := by
      intro y hy
      have hball_y_sub : closedBall y ρ ⊆ closedBall uStar r := by
        intro z hz
        rw [mem_closedBall] at hz ⊢
        have hgap_y : ρ ≤ r - dist y uStar := hy_min_le hy
        calc dist z uStar ≤ dist z y + dist y uStar := dist_triangle z y uStar
          _ ≤ ρ + dist y uStar := by gcongr
          _ ≤ r := by linarith
      have hf_cont : ContinuousOn (uncurry fun _ : ℝ ↦ T) (Icc 0 h_step ×ˢ closedBall y ρ) :=
        ((hT_cont.mono hball_r).comp continuousOn_snd fun _ hp ↦ hball_y_sub hp.2)
      have hf_bound : ∀ t ∈ Icc 0 h_step, ∀ z ∈ closedBall y ρ, ‖T z‖ ≤ M₀ := by
        intro _ _ z hz
        exact (hM z (hball_y_sub hz)).trans ((le_max_left M 0).trans (by linarith))
      have hmul : M₀ * max (h_step - 0) (0 - 0) ≤ ρ := by
        rw [sub_zero, sub_self, max_eq_left hh_pos.le]
        dsimp only [h_step]
        rw [mul_div_cancel₀ ρ hM₀_pos.ne']
      obtain ⟨w, hw_cont, hw₀, hw_ball, hw_deriv⟩ :=
        ODE.exists_eq_forall_mem_Icc_hasDerivWithinAt_of_continuousOn
          ⟨le_rfl, hh_pos.le⟩ hρ_pos.le hM₀_pos.le hmul hf_cont hf_bound
      have hw_sol : ODE.IsLocalForwardODESol T Set.univ y h_step w :=
        ⟨hh_pos.le, hw₀, fun _ _ ↦ mem_univ _, hw_deriv⟩
      have hw_U : ∀ s ∈ Icc 0 h_step, w s ∈ U := fun s hs ↦
        hball_r (hball_y_sub (hw_ball s hs))
      have hVw_cont : ContinuousOn (fun s ↦ V (w s)) (Icc 0 h_step) := fun s hs ↦
        ((hV' (w s) (hw_U s hs)).continuousAt.continuousWithinAt).comp
          (hw_cont.continuousOn s hs) (mapsTo_univ w (Icc 0 h_step))
      have hVw_nn : ∀ s ∈ Icc 0 h_step, 0 ≤ V (w s) := fun s hs ↦ by
        rcases eq_or_ne (w s) uStar with heq | hne
        · simp [heq, hV₀]
        · exact (hV_pos (w s) ⟨hw_U s hs, hne⟩).le
      have hanti_w := antitoneOn_of_hasDerivAt_le_rpow_Icc hK hVw_cont hVw_nn
        fun s hs hVs ↦ by
          have hne : w s ≠ uStar := fun heq ↦ by simp [heq, hV₀] at hVs
          exact ⟨V' (w s) (T (w s)),
            (hV' (w s) (hw_U s (Ioo_subset_Icc_self hs))).comp_hasDerivAt s
              ((hw_deriv s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)),
            hVdiss (w s) ⟨hw_U s (Ioo_subset_Icc_self hs), hne⟩⟩
      have hVw_le : V (w h_step) ≤ V u₀ := by
        have h1 : V (w h_step) ≤ V (w 0) :=
          hanti_w ⟨le_rfl, hh_pos.le⟩ ⟨hh_pos.le, le_rfl⟩ hh_pos.le
        rw [hw₀] at h1
        exact h1.trans hy.2
      exact ⟨w, hw_sol, ⟨hball_y_sub (hw_ball h_step ⟨hh_pos.le, le_rfl⟩), hVw_le⟩⟩
    let MType : ℕ → Type _ := fun n ↦ Σ x : ℝ → H,
      PLift (ODE.IsLocalForwardODESol T Set.univ u₀ ((n : ℝ) * h_step) x ∧
        x ((n : ℝ) * h_step) ∈ K₀)
    let P : ∀ n : ℕ, MType n :=
      Nat.rec (motive := MType)
        ⟨fun _ ↦ u₀, ⟨by
            simpa only [Nat.cast_zero, zero_mul] using
              ODE.IsLocalForwardODESol.of_zero (x := fun _ ↦ u₀) (Ω := Set.univ) (x₀ := u₀) rfl
                (mem_univ u₀),
          by
            simpa only [Nat.cast_zero, zero_mul] using
              (show u₀ ∈ K₀ from ⟨ball_subset_closedBall hu₀.1, le_rfl⟩)⟩⟩
        fun n ih ↦ by
          let w := Classical.choose (hstep_local (ih.1 (n * h_step)) ih.2.down.2)
          have hw := Classical.choose_spec (hstep_local (ih.1 (n * h_step)) ih.2.down.2)
          have hcast : ((n + 1 : ℕ) : ℝ) * h_step = (n : ℝ) * h_step + h_step := by
            push_cast; ring
          have hglued : ODE.IsLocalForwardODESol T Set.univ u₀ ((n + 1 : ℕ) * h_step)
              (ODE.glueForward (n * h_step) ih.1 w) := by
            rw [hcast]
            exact ih.2.down.1.glue hw.1
          have hend : ODE.glueForward (n * h_step) ih.1 w (((n + 1 : ℕ) : ℝ) * h_step) ∈ K₀ := by
            rw [hcast, ODE.glueForward_eq_right hw.1.apply_zero (le_add_of_nonneg_right hh_pos.le),
              add_sub_cancel_left]
            exact hw.2
          exact ⟨ODE.glueForward (n * h_step) ih.1 w, ⟨hglued, hend⟩⟩
    have hagree_succ : ∀ (n : ℕ) {t : ℝ}, t ≤ (n : ℝ) * h_step → (P (n + 1)).1 t = (P n).1 t :=
      fun n {t} ht ↦ ODE.glueForward_of_le _ _ ht
    have hagree : ∀ {m n : ℕ}, m ≤ n → ∀ {t : ℝ}, t ≤ (m : ℝ) * h_step → (P n).1 t = (P m).1 t := by
      intro m n hmn
      induction hmn with
      | refl => intro _ _; rfl
      | @step k hmk ih =>
        intro t ht
        have htk : t ≤ (k : ℝ) * h_step :=
          ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmk) hh_pos.le)
        exact (hagree_succ k htk).trans (ih ht)
    let u : ℝ → H := fun t ↦ (P (⌊max t 0 / h_step⌋₊ + 1)).1 t
    have hlt : ∀ t ≥ (0 : ℝ), t < ((⌊max t 0 / h_step⌋₊ + 1 : ℕ) : ℝ) * h_step := fun t ht ↦ by
      rw [max_eq_left ht]
      have hfloor := Nat.lt_floor_add_one (t / h_step)
      have hmul := (div_lt_iff₀ hh_pos).mp hfloor
      exact_mod_cast hmul
    have hu_eq : ∀ (n : ℕ) {t : ℝ}, 0 ≤ t → t ≤ (n : ℝ) * h_step → u t = (P n).1 t := by
      intro n t ht htn
      let m : ℕ := ⌊max t 0 / h_step⌋₊ + 1
      have htm : t ≤ (m : ℝ) * h_step := (hlt t ht).le
      rcases le_total m n with hmn | hnm
      · exact (hagree hmn htm).symm
      · exact hagree hnm htn
    refine ⟨u, ?_, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    · rw [hu_eq 0 le_rfl (by simp)]
      exact (P 0).2.down.1.apply_zero
    · let n : ℕ := ⌊max t 0 / h_step⌋₊ + 1
      have htn_lt : t < (n : ℝ) * h_step := hlt t ht
      have hux : u t = (P n).1 t := hu_eq n ht htn_lt.le
      rw [hux]
      have hnhds : Icc (0 : ℝ) ((n : ℝ) * h_step) ∈ 𝓝[Ici 0] t :=
        mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds htn_lt))
          fun _ hs ↦ ⟨hs.1, hs.2.le⟩
      exact (((P n).2.down.1.hasDerivWithinAt ⟨ht, htn_lt.le⟩).congr
        (fun s hs ↦ hu_eq n hs.1 hs.2) hux).mono_of_mem_nhdsWithin hnhds
  have hsettle : HasSettlingTimeBound T uStar N (bhatBernsteinSettlingBound K p ∘ V) := by
    intro u₀ hu₀ u hu
    have hu_stay : ∀ t ≥ 0, u t ∈ U := fun t ht ↦
      hball_r (ball_subset_closedBall (htrap_r hu₀.1.1 hu₀.1.2 hu t ht).1)
    obtain ⟨_, _, hfin⟩ := bhatBernstein_trajectory_settling hK hp₁ hV₀ hV_pos hV' hVdiss hu hu_stay
    obtain ⟨τ, hτ_pos, hτ_le, hne_ico, hlim, hzero⟩ := hfin hu₀.2
    exact ⟨τ, hτ_pos, hτ_le, fun t ht ↦ (hne_ico t ht).2, hlim, hzero⟩
  refine ⟨⟨hEq, hlyap, N, hN_open, huStar_N, fun u₀ hu₀ ↦ ⟨hex_N u₀ hu₀.1, fun u hu ↦ ?_⟩⟩,
    N, hN_open, huStar_N, hN_sub_U, hsettle⟩
  obtain ⟨τ, hτ_pos, _, hne_ico, hlim, hzero⟩ := hsettle u₀ hu₀ u hu
  refine ⟨τ, hτ_pos, fun t ht ↦ ⟨⟨(htrap_r (u := u) hu₀.1.1 hu₀.1.2 hu t ht.1).1,
    ((htrap_r (u := u) hu₀.1.1 hu₀.1.2 hu t ht.1).2).trans_lt hu₀.1.2⟩, hne_ico t ht⟩,
    hlim, hzero⟩

/-- **Theorem 3.1, global form (`\label{lm1-finite}`)**: on a proper real normed space `H`, if
`U = Set.univ`, `V` is Fréchet differentiable everywhere with `V(u*) = 0`, `V(u) > 0` for
`u ≠ u*`, `x ↦ V(u* + x)` is radially unbounded, and `V'(u)(T(u)) ≤ -K * V(u)^p` for `u ≠ u*`
(`0 < K`, `0 < p < 1`), then `u*` is globally finite-time stable with global settling-time bound
`τ ≤ V(u₀)^(1 - p) / (K * (1 - p))`. -/
theorem bhatBernstein_global [ProperSpace H] {T : H → H} {uStar : H}
    {V : H → ℝ} {V' : H → H →L[ℝ] ℝ} {K p : ℝ}
    (hEq : IsEquilibrium T uStar)
    (hex : ∀ u₀ : H, ∃ u : ℝ → H, ODE.IsGlobalForwardODESol T Set.univ u₀ u)
    (hV₀ : V uStar = 0) (hV_pos : ∀ u ∈ ({uStar}ᶜ : Set H), 0 < V u)
    (hV_rad : IsRadiallyUnbounded (fun x ↦ V (uStar + x)))
    (hV' : ∀ u : H, HasFDerivAt V (V' u) u)
    (hVdiss : ∀ u ∈ ({uStar}ᶜ : Set H), V' u (T u) ≤ -K * (V u) ^ p)
    (hK : 0 < K) (hp₁ : p < 1) :
    IsGloballyFiniteTimeStable T uStar ∧
      HasSettlingTimeBound T uStar Set.univ (bhatBernsteinSettlingBound K p ∘ V) := by
  have hU_pos : ∀ u ∈ (Set.univ : Set H) \ {uStar}, 0 < V u := fun u hu ↦ hV_pos u hu.2
  have hU_diss : ∀ u ∈ (Set.univ : Set H) \ {uStar}, V' u (T u) ≤ -K * (V u) ^ p :=
    fun u hu ↦ hVdiss u hu.2
  have hlyap : ODE.IsLyapunovStableOn T Set.univ uStar := fun ε hε ↦ by
    rcases subsingleton_or_nontrivial H with _ | _
    · exact ⟨1, zero_lt_one, fun _ _ _ u _ t _ ↦ by
        rw [Subsingleton.elim (u t) uStar, dist_self]; exact hε⟩
    · obtain ⟨zε, hzε⟩ := (NormedSpace.sphere_nonempty (x := (0 : H)) (r := ε)).mpr hε.le
      have hzε_norm : ‖zε‖ = ε := by simpa [mem_sphere_zero_iff_norm] using hzε
      let V₀ : H → ℝ := fun x ↦ V (uStar + x)
      have hV₀_cont : Continuous V₀ :=
        (continuous_iff_continuousAt.mpr fun u ↦ (hV' u).continuousAt).comp
          (continuous_const.add continuous_id)
      obtain ⟨r, _, hr⟩ := hV_rad (V₀ zε)
      let K_ann : Set H := closedBall (0 : H) (max ε r) \ ball (0 : H) ε
      have hzε_mem : zε ∈ K_ann := by simp [K_ann, hzε_norm]
      obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
        ((isCompact_closedBall (0 : H) (max ε r)).diff isOpen_ball).exists_isMinOn
          ⟨zε, hzε_mem⟩ hV₀_cont.continuousOn
      have hz₀_ne : uStar + z₀ ≠ uStar := fun heq ↦ by
        have h0 : z₀ = 0 := add_eq_left.mp heq
        simp [h0, hε] at hz₀_mem
      have hm_pos : 0 < V₀ z₀ := hV_pos (uStar + z₀) hz₀_ne
      have hcoercive : ∀ x : H, ε ≤ ‖x‖ → V₀ z₀ ≤ V₀ x := fun x hx ↦
        (le_or_gt ‖x‖ (max ε r)).elim
          (fun hle ↦ hz₀_min ⟨by simpa [mem_closedBall_zero_iff] using hle,
            by simpa [mem_ball_zero_iff] using hx⟩)
          fun hgt ↦ (hz₀_min hzε_mem).trans (hr x ((le_max_right ε r).trans hgt.le))
      have hV₀_zero : V₀ 0 = 0 := by simp [V₀, hV₀]
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp
        (hV₀_cont.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by rwa [hV₀_zero])))
      refine ⟨δ, hδ_pos, fun u₀ _ hu₀ u hu t ht ↦ ?_⟩
      obtain ⟨hanti, _, _⟩ := bhatBernstein_trajectory_settling hK hp₁ hV₀ hU_pos
        (fun z _ ↦ hV' z) hU_diss hu (fun _ _ ↦ mem_univ _)
      have hVt_le : V (u t) ≤ V u₀ := by
        simpa [hu.apply_zero] using hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
      have hVu₀_lt : V u₀ < V₀ z₀ := by
        have hdiff : dist (u₀ - uStar) 0 < δ := by simpa [dist_eq_norm] using hu₀
        simpa [V₀, add_sub_cancel] using hball hdiff
      have hVt_lt : V₀ (u t - uStar) < V₀ z₀ := by
        simpa [V₀, add_sub_cancel] using hVt_le.trans_lt hVu₀_lt
      rw [dist_eq_norm]
      by_contra hnot
      exact not_le_of_gt hVt_lt (hcoercive (u t - uStar) (not_lt.mp hnot))
  have hsettle : HasSettlingTimeBound T uStar Set.univ (bhatBernsteinSettlingBound K p ∘ V) := by
    intro u₀ hu₀ u hu
    obtain ⟨_, _, hfin⟩ := bhatBernstein_trajectory_settling hK hp₁ hV₀ hU_pos
      (fun z _ ↦ hV' z) hU_diss hu (fun _ _ ↦ mem_univ _)
    obtain ⟨τ, hτ_pos, hτ_le, hne_ico, hlim, hzero⟩ := hfin hu₀.2
    exact ⟨τ, hτ_pos, hτ_le, fun t ht ↦ (hne_ico t ht).2, hlim, hzero⟩
  refine ⟨⟨hEq, hlyap, fun u₀ hu₀ ↦ ⟨hex u₀, fun u hu ↦ ?_⟩⟩, hsettle⟩
  exact let ⟨τ, hτ_pos, _, hne, hlim, hzero⟩ := hsettle u₀ ⟨mem_univ u₀, hu₀⟩ u hu
    ⟨τ, hτ_pos, hne, hlim, hzero⟩

end TrajectoryAndLyapunov

end BhatBernstein

/-! ### 2. Finite-Time Projection Dynamical System (`\eqref{newydynamicalsystem-finite}`) -/

section FiniteTimeSystem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Proposed finite-time projection vector field `\eqref{newydynamicalsystem-finite}`:
`F(u) = -σ * T(u) / ‖T(u)‖ ^ ((γ - 2) / (γ - 1))` where `T = iqviResidual Φ ... f α`. -/
noncomputable def finiteTimeField (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u)) (f : H → H)
    (α σ γ : ℝ) (u : H) : H :=
  -(σ • ((‖iqviResidual Φ hne hcomp hconv f α u‖ ^ ((γ - 2) / (γ - 1)))⁻¹ •
    iqviResidual Φ hne hcomp hconv f α u))

/-- Definitional equality for `finiteTimeField`. -/
theorem finiteTimeField_def (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u)) (f : H → H)
    (α σ γ : ℝ) (u : H) :
    finiteTimeField Φ hne hcomp hconv f α σ γ u =
      -(σ • ((‖iqviResidual Φ hne hcomp hconv f α u‖ ^ ((γ - 2) / (γ - 1)))⁻¹ •
        iqviResidual Φ hne hcomp hconv f α u)) :=
  rfl

/-- At any zero of `iqviResidual`, `finiteTimeField` vanishes (lines 463–466). -/
theorem finiteTimeField_eq_zero_of_iqviResidual_eq_zero (Φ : H → Set H)
    (hne : ∀ u, (Φ u).Nonempty) (hcomp : ∀ u, IsComplete (Φ u))
    (hconv : ∀ u, Convex ℝ (Φ u)) (f : H → H) (α σ γ : ℝ) {u : H}
    (hu : iqviResidual Φ hne hcomp hconv f α u = 0) :
    finiteTimeField Φ hne hcomp hconv f α σ γ u = 0 := by
  simp [finiteTimeField_def, hu]

/-- Norm identity for `finiteTimeField` (lines 465–466): for `0 ≤ σ` and `2 < γ`,
`‖finiteTimeField ... u‖ = σ * ‖iqviResidual ... u‖ ^ (1 / (γ - 1))`. -/
theorem norm_finiteTimeField_eq (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u)) (f : H → H)
    {α σ γ : ℝ} (hσ : 0 ≤ σ) (hγ : 2 < γ) (u : H) :
    ‖finiteTimeField Φ hne hcomp hconv f α σ γ u‖ =
      σ * ‖iqviResidual Φ hne hcomp hconv f α u‖ ^ (1 / (γ - 1)) := by
  set T := iqviResidual Φ hne hcomp hconv f α
  have hγ1 : 0 < γ - 1 := by linarith
  rcases eq_or_ne (T u) 0 with h0 | hne_u
  · rw [finiteTimeField_eq_zero_of_iqviResidual_eq_zero Φ hne hcomp hconv f α σ γ h0,
      norm_zero, h0, norm_zero, Real.zero_rpow (one_div_pos.mpr hγ1).ne', mul_zero]
  · have hr_pos : 0 < ‖T u‖ := norm_pos_iff.mpr hne_u
    have hpow_pos : 0 < ‖T u‖ ^ ((γ - 2) / (γ - 1)) := Real.rpow_pos_of_pos hr_pos _
    rw [finiteTimeField_def, norm_neg, norm_smul, Real.norm_of_nonneg hσ, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpow_pos), ← Real.rpow_neg hr_pos.le]
    calc σ * (‖T u‖ ^ (-((γ - 2) / (γ - 1))) * ‖T u‖)
        = σ * (‖T u‖ ^ (-((γ - 2) / (γ - 1))) * ‖T u‖ ^ (1 : ℝ)) := by rw [Real.rpow_one]
      _ = σ * ‖T u‖ ^ (-((γ - 2) / (γ - 1)) + 1) := by rw [← Real.rpow_add hr_pos]
      _ = σ * ‖T u‖ ^ (1 / (γ - 1)) := by
          congr 2; field_simp [hγ1.ne']; ring

/-- Global continuity of `finiteTimeField` for `2 < γ` whenever `iqviResidual` is continuous. -/
theorem continuous_finiteTimeField (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u)) (f : H → H)
    {α σ γ : ℝ} (hγ : 2 < γ)
    (hT_cont : Continuous (iqviResidual Φ hne hcomp hconv f α)) :
    Continuous (finiteTimeField Φ hne hcomp hconv f α σ γ) := by
  set T := iqviResidual Φ hne hcomp hconv f α
  let q : ℝ := (γ - 2) / (γ - 1)
  have hγ1 : 0 < γ - 1 := by linarith
  have hq_nn : 0 ≤ q := div_nonneg (by linarith) hγ1.le
  let g : H → H := fun u ↦ (‖T u‖ ^ q)⁻¹ • T u
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro u₀
    rcases eq_or_ne (T u₀) 0 with h0 | hne₀
    · have hg₀ : g u₀ = 0 := by simp [g, h0]
      rw [ContinuousAt, hg₀, tendsto_zero_iff_norm_tendsto_zero]
      have hnorm_g : ∀ u : H, ‖g u‖ = ‖T u‖ ^ (1 / (γ - 1)) := fun u ↦ by
        have h1 := norm_finiteTimeField_eq Φ hne hcomp hconv f (α := α) zero_le_one hγ u
        simpa [finiteTimeField_def, g, q, T] using h1
      simp_rw [hnorm_g]
      have hp_pos : 0 < 1 / (γ - 1) := one_div_pos.mpr hγ1
      have hcomp_cont : Continuous (fun u : H ↦ ‖T u‖ ^ (1 / (γ - 1))) :=
        (hT_cont.norm).rpow_const fun _ ↦ Or.inr hp_pos.le
      have htend := (hcomp_cont.continuousAt (x := u₀)).tendsto
      rw [h0, norm_zero, Real.zero_rpow hp_pos.ne'] at htend
      exact htend
    · have hpow_ne : ‖T u₀‖ ^ q ≠ 0 :=
        (Real.rpow_pos_of_pos (norm_pos_iff.mpr hne₀) q).ne'
      have hscalar : ContinuousAt (fun u : H ↦ (‖T u‖ ^ q)⁻¹) u₀ :=
        (((hT_cont.norm.rpow_const fun _ ↦ Or.inr hq_nn)).continuousAt).inv₀ hpow_ne
      exact hscalar.smul hT_cont.continuousAt
  exact (hg_cont.const_smul σ).neg

/-- Global continuity of `finiteTimeField` under Assumption `(A)` and `2 < γ`. -/
theorem continuous_finiteTimeField_of_assumptionA (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u)) {f : H → H} {L β α μ : ℝ}
    (hA : IsAssumptionA Φ hne hcomp hconv f L β α μ) (σ : ℝ) {γ : ℝ} (hγ : 2 < γ) :
    Continuous (finiteTimeField Φ hne hcomp hconv f α σ γ) :=
  continuous_finiteTimeField Φ hne hcomp hconv f hγ
    (lipschitzWith_iqviResidual Φ hne hcomp hconv hA).continuous

/-- Global forward ODE existence for `\eqref{newydynamicalsystem-finite}` on a proper real inner
product space under Assumption `(A)`, `0 < σ`, and `2 < γ`, constructed via Cauchy–Peano local
existence and uniform-step interval gluing. -/
theorem exists_isGlobalForwardODESol_finiteTimeField [ProperSpace H] (Φ : H → Set H)
    (hne : ∀ u, (Φ u).Nonempty) (hcomp : ∀ u, IsComplete (Φ u))
    (hconv : ∀ u, Convex ℝ (Φ u)) {f : H → H} {L β α μ : ℝ}
    (hA : IsAssumptionA Φ hne hcomp hconv f L β α μ) {σ γ : ℝ}
    (hσ : 0 < σ) (hγ : 2 < γ) (u₀ : H) :
    ∃ u : ℝ → H, ODE.IsGlobalForwardODESol (finiteTimeField Φ hne hcomp hconv f α σ γ)
      Set.univ u₀ u := by
  let F := finiteTimeField Φ hne hcomp hconv f α σ γ
  let T := iqviResidual Φ hne hcomp hconv f α
  have hF_cont : Continuous F := continuous_finiteTimeField_of_assumptionA Φ hne hcomp hconv hA σ hγ
  have hγ1 : 0 < γ - 1 := by linarith
  have hp_pos : 0 < 1 / (γ - 1) := one_div_pos.mpr hγ1
  have hp_le_one : 1 / (γ - 1) ≤ 1 := (div_le_one hγ1).mpr (by linarith)
  let LT : ℝ := max 0 (2 * L + α + μ)
  have hLT_nn : 0 ≤ LT := le_max_left 0 _
  let A : ℝ := σ * LT
  let B : ℝ := σ * (1 + ‖T 0‖)
  have hA_nn : 0 ≤ A := mul_nonneg hσ.le hLT_nn
  have hB_nn : 0 ≤ B := by positivity
  have hgrowth : ∀ u : H, ‖F u‖ ≤ A * ‖u‖ + B := fun u ↦ by
    have hT_le : ‖T u‖ ≤ LT * ‖u‖ + ‖T 0‖ := by
      have hlip := norm_iqviResidual_sub_le Φ hne hcomp hconv hA.lip hA.movingProjLip
        hA.alpha_pos.le u 0
      rw [sub_zero] at hlip
      calc ‖T u‖ ≤ ‖T u - T 0‖ + ‖T 0‖ := norm_le_norm_sub_add _ _
        _ ≤ (2 * L + α + μ) * ‖u‖ + ‖T 0‖ := by gcongr
        _ ≤ LT * ‖u‖ + ‖T 0‖ := by gcongr; exact le_max_right 0 _
    have hrpow_le : ‖T u‖ ^ (1 / (γ - 1)) ≤ 1 + ‖T u‖ := by
      rcases le_or_gt ‖T u‖ 1 with hle1 | hgt1
      · exact (Real.rpow_le_one (norm_nonneg _) hle1 hp_pos.le).trans
          (by linarith [norm_nonneg (T u)])
      · calc ‖T u‖ ^ (1 / (γ - 1)) ≤ ‖T u‖ ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hgt1.le hp_le_one
          _ = ‖T u‖ := Real.rpow_one _
          _ ≤ 1 + ‖T u‖ := by linarith
    rw [norm_finiteTimeField_eq Φ hne hcomp hconv f hσ.le hγ u]
    calc σ * ‖T u‖ ^ (1 / (γ - 1)) ≤ σ * (1 + ‖T u‖) :=
          mul_le_mul_of_nonneg_left hrpow_le hσ.le
      _ ≤ σ * (1 + (LT * ‖u‖ + ‖T 0‖)) := by gcongr
      _ = A * ‖u‖ + B := by dsimp only [A, B]; ring
  let h : ℝ := 1 / (A + 1)
  have hh_pos : 0 < h := one_div_pos.mpr (by linarith)
  have hstep : ∀ y : H, ∃ w : ℝ → H, ODE.IsLocalForwardODESol F Set.univ y h w := by
    intro y
    let Ry : ℝ := A * ‖y‖ + B + 1
    have hRy_pos : 0 < Ry := by positivity
    let My : ℝ := A * (‖y‖ + Ry) + B
    have hMy_pos : 0 < My := by positivity
    have hf_cont : ContinuousOn (uncurry fun _ : ℝ ↦ F) (Icc 0 h ×ˢ closedBall y Ry) :=
      hF_cont.continuousOn.comp continuousOn_snd fun _ hp ↦ hp.2
    have hf_bound : ∀ t ∈ Icc 0 h, ∀ z ∈ closedBall y Ry, ‖F z‖ ≤ My := fun _ _ z hz ↦ by
      have hz_norm : ‖z‖ ≤ ‖y‖ + Ry := by
        calc ‖z‖ ≤ ‖z - y‖ + ‖y‖ := norm_le_norm_sub_add z y
          _ ≤ Ry + ‖y‖ := by have := mem_closedBall_iff_norm.mp hz; gcongr
          _ = ‖y‖ + Ry := add_comm _ _
      exact (hgrowth z).trans (by dsimp only [My]; gcongr)
    have hmul : My * max (h - 0) (0 - 0) ≤ Ry := by
      rw [sub_zero, sub_self, max_eq_left hh_pos.le]
      have hMy_le : My ≤ (A + 1) * Ry := by dsimp only [My, Ry]; nlinarith
      calc My * h ≤ ((A + 1) * Ry) * (1 / (A + 1)) :=
            mul_le_mul_of_nonneg_right hMy_le hh_pos.le
        _ = Ry := by field_simp [show A + 1 ≠ 0 by linarith]
    obtain ⟨w, _, hw₀, _, hw_deriv⟩ :=
      ODE.exists_eq_forall_mem_Icc_hasDerivWithinAt_of_continuousOn
        ⟨le_rfl, hh_pos.le⟩ hRy_pos.le hMy_pos.le hmul hf_cont hf_bound
    exact ⟨w, hh_pos.le, hw₀, fun _ _ ↦ mem_univ _, hw_deriv⟩
  let MType : ℕ → Type _ := fun n ↦
    Σ x : ℝ → H, PLift (ODE.IsLocalForwardODESol F Set.univ u₀ ((n : ℝ) * h) x)
  let P : ∀ n : ℕ, MType n :=
    Nat.rec (motive := MType)
      ⟨fun _ ↦ u₀, ⟨by
        simpa only [Nat.cast_zero, zero_mul] using
          ODE.IsLocalForwardODESol.of_zero (x := fun _ ↦ u₀) (Ω := Set.univ) (x₀ := u₀) rfl
            (mem_univ u₀)⟩⟩
      fun n ih ↦ by
        let w := Classical.choose (hstep (ih.1 (n * h)))
        have hw := Classical.choose_spec (hstep (ih.1 (n * h)))
        have hcast : ((n + 1 : ℕ) : ℝ) * h = (n : ℝ) * h + h := by push_cast; ring
        have hglued : ODE.IsLocalForwardODESol F Set.univ u₀ ((n + 1 : ℕ) * h)
            (ODE.glueForward (n * h) ih.1 w) := by
          rw [hcast]
          exact ih.2.down.glue hw
        exact ⟨ODE.glueForward (n * h) ih.1 w, ⟨hglued⟩⟩
  have hagree_succ : ∀ (n : ℕ) {t : ℝ}, t ≤ (n : ℝ) * h → (P (n + 1)).1 t = (P n).1 t :=
    fun n {t} ht ↦ ODE.glueForward_of_le _ _ ht
  have hagree : ∀ {m n : ℕ}, m ≤ n → ∀ {t : ℝ}, t ≤ (m : ℝ) * h → (P n).1 t = (P m).1 t := by
    intro m n hmn
    induction hmn with
    | refl => intro _ _; rfl
    | @step k hmk ih =>
      intro t ht
      have htk : t ≤ (k : ℝ) * h :=
        ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmk) hh_pos.le)
      exact (hagree_succ k htk).trans (ih ht)
  let u : ℝ → H := fun t ↦ (P (⌊max t 0 / h⌋₊ + 1)).1 t
  have hlt : ∀ t ≥ (0 : ℝ), t < ((⌊max t 0 / h⌋₊ + 1 : ℕ) : ℝ) * h := fun t ht ↦ by
    rw [max_eq_left ht]
    have hmul := (div_lt_iff₀ hh_pos).mp (Nat.lt_floor_add_one (t / h))
    exact_mod_cast hmul
  have hu_eq : ∀ (n : ℕ) {t : ℝ}, 0 ≤ t → t ≤ (n : ℝ) * h → u t = (P n).1 t := by
    intro n t ht htn
    let m : ℕ := ⌊max t 0 / h⌋₊ + 1
    have htm : t ≤ (m : ℝ) * h := (hlt t ht).le
    rcases le_total m n with hmn | hnm
    · exact (hagree hmn htm).symm
    · exact hagree hnm htn
  refine ⟨u, ?_, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
  · rw [hu_eq 0 le_rfl (by simp)]
    exact (P 0).2.down.apply_zero
  · let n : ℕ := ⌊max t 0 / h⌋₊ + 1
    have htn_lt : t < (n : ℝ) * h := hlt t ht
    have hux : u t = (P n).1 t := hu_eq n ht htn_lt.le
    rw [hux]
    have hnhds : Icc (0 : ℝ) ((n : ℝ) * h) ∈ 𝓝[Ici 0] t :=
      mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds htn_lt))
        fun _ hs ↦ ⟨hs.1, hs.2.le⟩
    exact (((P n).2.down.hasDerivWithinAt ⟨ht, htn_lt.le⟩).congr
      (fun s hs ↦ hu_eq n hs.1 hs.2) hux).mono_of_mem_nhdsWithin hnhds

end FiniteTimeSystem

/-! ### 3. Equilibrium Characterization (Proposition 3.1 & Corollary 3.1) -/

section Equilibria

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For `0 < σ` and `2 < γ`, `u*` is an equilibrium of `finiteTimeField` if and only if
`iqviResidual ... u* = 0`. -/
theorem isEquilibrium_finiteTimeField_iff_iqviResidual_eq_zero (Φ : H → Set H)
    (hne : ∀ u, (Φ u).Nonempty) (hcomp : ∀ u, IsComplete (Φ u))
    (hconv : ∀ u, Convex ℝ (Φ u)) (f : H → H) {α σ γ : ℝ}
    (hσ : 0 < σ) (hγ : 2 < γ) (uStar : H) :
    IsEquilibrium (finiteTimeField Φ hne hcomp hconv f α σ γ) uStar ↔
      iqviResidual Φ hne hcomp hconv f α uStar = 0 := by
  have hp_pos : 0 < 1 / (γ - 1) := one_div_pos.mpr (by linarith)
  rw [isEquilibrium_iff, ← norm_eq_zero,
    norm_finiteTimeField_eq Φ hne hcomp hconv f hσ.le hγ uStar, mul_eq_zero,
    or_iff_right hσ.ne', Real.rpow_eq_zero (norm_nonneg _) hp_pos.ne', norm_eq_zero]

/-- **Proposition 3.1 (`\label{pro3-finite}`, constant-gain `\eqref{firstdynamicalsystem1}`)**:
for `0 < σ` and `2 < γ`, `u*` is an equilibrium point of `\eqref{newydynamicalsystem-finite}` if
and only if it is an equilibrium point of `\eqref{firstdynamicalsystem1}`. -/
theorem isEquilibrium_finiteTimeField_iff_nominalField (Φ : H → Set H)
    (hne : ∀ u, (Φ u).Nonempty) (hcomp : ∀ u, IsComplete (Φ u))
    (hconv : ∀ u, Convex ℝ (Φ u)) (f : H → H) {α σ γ : ℝ}
    (hσ : 0 < σ) (hγ : 2 < γ) (uStar : H) :
    IsEquilibrium (finiteTimeField Φ hne hcomp hconv f α σ γ) uStar ↔
      IsEquilibrium (nominalField Φ hne hcomp hconv f α σ) uStar := by
  rw [isEquilibrium_finiteTimeField_iff_iqviResidual_eq_zero Φ hne hcomp hconv f hσ hγ uStar,
    isEquilibrium_iff, nominalField_def, neg_eq_zero, smul_eq_zero, or_iff_right hσ.ne']

/-- **Proposition 3.1 (`\label{pro3-finite}`, time-varying gain `\eqref{firstdynamicalsystem}`)**:
for `0 < σ`, `σt t > 0` for all `t > 0`, and `2 < γ`, `u*` is an equilibrium point of
`\eqref{newydynamicalsystem-finite}` if and only if it is an equilibrium point of
`\eqref{firstdynamicalsystem}` for all `t > 0`. -/
theorem isEquilibrium_finiteTimeField_iff_nominalFieldTimeVar (Φ : H → Set H)
    (hne : ∀ u, (Φ u).Nonempty) (hcomp : ∀ u, IsComplete (Φ u))
    (hconv : ∀ u, Convex ℝ (Φ u)) (f : H → H) {α σ γ : ℝ} {σt : ℝ → ℝ}
    (hσ : 0 < σ) (hσt : ∀ t > 0, 0 < σt t) (hγ : 2 < γ) (uStar : H) :
    IsEquilibrium (finiteTimeField Φ hne hcomp hconv f α σ γ) uStar ↔
      ∀ t > 0, IsEquilibrium (nominalFieldTimeVar Φ hne hcomp hconv f α σt t) uStar := by
  rw [isEquilibrium_finiteTimeField_iff_iqviResidual_eq_zero Φ hne hcomp hconv f hσ hγ uStar]
  refine ⟨fun hz t _ ↦ by simp [isEquilibrium_iff, nominalFieldTimeVar_def, hz], fun h ↦ ?_⟩
  have h1 := h 1 one_pos
  rw [isEquilibrium_iff, nominalFieldTimeVar_def, neg_eq_zero, smul_eq_zero,
    or_iff_right (hσt 1 one_pos).ne'] at h1
  exact h1

/-- **Corollary 3.1 (`\label{pro4}`)**: for `0 < α`, `0 < σ`, and `2 < γ`, `u*` is a solution to
`IQVIP(Φ, f)` (`\eqref{iqvip}`) if and only if it is an equilibrium point of
`\eqref{newydynamicalsystem-finite}`. -/
theorem isIQVIPSol_iff_isEquilibrium_finiteTimeField (Φ : H → Set H)
    (hne : ∀ u, (Φ u).Nonempty) (hcomp : ∀ u, IsComplete (Φ u))
    (hconv : ∀ u, Convex ℝ (Φ u)) {f : H → H} {α σ γ : ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hγ : 2 < γ) (uStar : H) :
    IsIQVIPSol Φ f uStar ↔
      IsEquilibrium (finiteTimeField Φ hne hcomp hconv f α σ γ) uStar :=
  (isIQVIPSol_iff_iqviResidual_eq_zero Φ hne hcomp hconv hα).trans
    (isEquilibrium_finiteTimeField_iff_iqviResidual_eq_zero Φ hne hcomp hconv f hσ hγ uStar).symm

end Equilibria

/-! ### 4. Global Finite-Time Stability of `\eqref{newydynamicalsystem-finite}` (Theorem 3.2) -/

section MainTheorems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma hasFDerivAt_half_norm_sub_sq (uStar u : H) :
    HasFDerivAt (fun x : H ↦ (1 / 2 : ℝ) * ‖x - uStar‖ ^ 2) (innerSL ℝ (u - uStar)) u := by
  have hid : HasFDerivAt (fun x : H ↦ x - uStar) (ContinuousLinearMap.id ℝ H) u :=
    (hasFDerivAt_id u).sub_const uStar
  have hinner : HasFDerivAt (fun x : H ↦ ⟪x - uStar, x - uStar⟫_ℝ)
      ((2 : ℝ) • innerSL ℝ (u - uStar)) u := by
    refine (hid.inner ℝ hid).congr_fderiv ?_
    ext v
    simp [two_smul, inner_sub_left, inner_sub_right, real_inner_comm]
  have hsq : (fun x : H ↦ (1 / 2 : ℝ) * ‖x - uStar‖ ^ 2) =
      fun x : H ↦ (1 / 2 : ℝ) * ⟪x - uStar, x - uStar⟫_ℝ := by
    ext x; rw [real_inner_self_eq_norm_sq]
  rw [hsq]
  simpa [smul_smul] using hinner.const_mul (1 / 2 : ℝ)

omit [InnerProductSpace ℝ H] in
private lemma isRadiallyUnbounded_half_norm_sq :
    IsRadiallyUnbounded (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  intro R
  let r : ℝ := max (Real.sqrt (2 * max R 0) + 1) 1
  refine ⟨r, by positivity, fun x hx ↦ ?_⟩
  have hsq1 : 2 * max R 0 ≤ r ^ 2 := by
    have hsqrt_le : Real.sqrt (2 * max R 0) ≤ r :=
      (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
    calc 2 * max R 0 = Real.sqrt (2 * max R 0) ^ 2 :=
          (Real.sq_sqrt (by positivity)).symm
      _ ≤ r ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (2 * max R 0)]) hsqrt_le
  have hsq2 : r ^ 2 ≤ ‖x‖ ^ 2 := by
    calc r ^ 2 = r * r := sq r
      _ ≤ ‖x‖ * ‖x‖ := mul_self_le_mul_self (by positivity) hx
      _ = ‖x‖ ^ 2 := (sq ‖x‖).symm
  linarith [le_max_left R 0]

omit [InnerProductSpace ℝ H] in
private lemma bhatBernsteinSettlingBound_half_norm_sq (K p : ℝ) (u₀ uStar : H) :
    bhatBernsteinSettlingBound K p ((1 / 2 : ℝ) * ‖u₀ - uStar‖ ^ 2) =
      (1 / (2 : ℝ) ^ (1 - p)) * ‖u₀ - uStar‖ ^ (2 * (1 - p)) / (K * (1 - p)) := by
  rw [bhatBernsteinSettlingBound_def, Real.mul_rpow (by positivity) (sq_nonneg _),
    show ‖u₀ - uStar‖ ^ 2 = ‖u₀ - uStar‖ ^ (2 : ℝ) by rw [Real.rpow_two],
    ← Real.rpow_mul (norm_nonneg _), mul_comm (2 : ℝ) (1 - p)]
  conv_lhs => rw [one_div, Real.inv_rpow two_pos.le, ← one_div]

private lemma lyapunov_dissipation_finiteTimeField (Φ : H → Set H)
    (hne : ∀ u, (Φ u).Nonempty) (hcomp : ∀ u, IsComplete (Φ u))
    (hconv : ∀ u, Convex ℝ (Φ u)) (f : H → H) {α σ γ c₁ c₂ : ℝ}
    (hσ : 0 < σ) (hγ : 2 < γ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) {uStar : H}
    (hinner : ∀ u ≠ uStar, c₁ * ‖u - uStar‖ ^ 2 ≤
      ⟪u - uStar, iqviResidual Φ hne hcomp hconv f α u⟫_ℝ)
    (hnorm : ∀ u ≠ uStar, ‖iqviResidual Φ hne hcomp hconv f α u‖ ≤ c₂ * ‖u - uStar‖)
    {u : H} (hu : u ≠ uStar) :
    innerSL ℝ (u - uStar) (finiteTimeField Φ hne hcomp hconv f α σ γ u) ≤
      -(σ * (c₁ / c₂ ^ ((γ - 2) / (γ - 1))) * (2 : ℝ) ^ (γ / (2 * (γ - 1)))) *
        ((1 / 2 : ℝ) * ‖u - uStar‖ ^ 2) ^ (γ / (2 * (γ - 1))) := by
  set T := iqviResidual Φ hne hcomp hconv f α
  let q : ℝ := (γ - 2) / (γ - 1)
  let p : ℝ := γ / (2 * (γ - 1))
  have hγ1 : 0 < γ - 1 := by linarith
  have hq_pos : 0 < q := div_pos (by linarith) hγ1
  have hd_pos : 0 < ‖u - uStar‖ := norm_sub_pos_iff.mpr hu
  have hT_pos : 0 < ‖T u‖ := by
    have hin := hinner u hu
    have hcs := hin.trans (real_inner_le_norm (u - uStar) (T u))
    have hpos_prod : 0 < ‖u - uStar‖ * ‖T u‖ := (mul_pos hc₁ (sq_pos_of_pos hd_pos)).trans_le hcs
    exact pos_of_mul_pos_right hpos_prod hd_pos.le
  have hTq_pos : 0 < ‖T u‖ ^ q := Real.rpow_pos_of_pos hT_pos q
  have hTq_le : ‖T u‖ ^ q ≤ c₂ ^ q * ‖u - uStar‖ ^ q := by
    calc ‖T u‖ ^ q ≤ (c₂ * ‖u - uStar‖) ^ q :=
          Real.rpow_le_rpow hT_pos.le (hnorm u hu) hq_pos.le
      _ = c₂ ^ q * ‖u - uStar‖ ^ q := Real.mul_rpow hc₂.le hd_pos.le
  have hinv_le : (c₂ ^ q * ‖u - uStar‖ ^ q)⁻¹ ≤ (‖T u‖ ^ q)⁻¹ :=
    inv_anti₀ hTq_pos hTq_le
  have hinner_val : innerSL ℝ (u - uStar) (finiteTimeField Φ hne hcomp hconv f α σ γ u) =
      -(σ * ((‖T u‖ ^ q)⁻¹ * ⟪u - uStar, T u⟫_ℝ)) := by
    rw [finiteTimeField_def, innerSL_apply_apply, inner_neg_right, real_inner_smul_right,
      real_inner_smul_right]
  have h1 : σ * (c₁ * ‖u - uStar‖ ^ 2) * (c₂ ^ q * ‖u - uStar‖ ^ q)⁻¹ ≤
      σ * ((‖T u‖ ^ q)⁻¹ * ⟪u - uStar, T u⟫_ℝ) := by
    calc σ * (c₁ * ‖u - uStar‖ ^ 2) * (c₂ ^ q * ‖u - uStar‖ ^ q)⁻¹
        ≤ σ * (c₁ * ‖u - uStar‖ ^ 2) * (‖T u‖ ^ q)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ ≤ σ * ⟪u - uStar, T u⟫_ℝ * (‖T u‖ ^ q)⁻¹ := by
          gcongr; exact hinner u hu
      _ = σ * ((‖T u‖ ^ q)⁻¹ * ⟪u - uStar, T u⟫_ℝ) := by ring
  have hpow_id : ‖u - uStar‖ ^ 2 * (‖u - uStar‖ ^ q)⁻¹ =
      (2 : ℝ) ^ p * ((1 / 2 : ℝ) * ‖u - uStar‖ ^ 2) ^ p := by
    have h2p : 2 * p = 2 - q := by
      dsimp only [p, q]; field_simp [hγ1.ne']; ring
    have hrhs : (2 : ℝ) ^ p * ((1 / 2 : ℝ) * ‖u - uStar‖ ^ 2) ^ p = ‖u - uStar‖ ^ (2 * p) := by
      rw [← Real.mul_rpow two_pos.le (by positivity),
        show (2 : ℝ) * ((1 / 2 : ℝ) * ‖u - uStar‖ ^ 2) = ‖u - uStar‖ ^ (2 : ℝ) by
          rw [Real.rpow_two]; ring,
        ← Real.rpow_mul hd_pos.le]
    rw [hrhs, h2p, ← Real.rpow_neg hd_pos.le,
      show ‖u - uStar‖ ^ 2 = ‖u - uStar‖ ^ (2 : ℝ) by rw [Real.rpow_two],
      ← Real.rpow_add hd_pos, sub_eq_add_neg 2 q]
  have h2 : σ * (c₁ * ‖u - uStar‖ ^ 2) * (c₂ ^ q * ‖u - uStar‖ ^ q)⁻¹ =
      (σ * (c₁ / c₂ ^ q) * (2 : ℝ) ^ p) * ((1 / 2 : ℝ) * ‖u - uStar‖ ^ 2) ^ p := by
    rw [mul_inv, div_eq_mul_inv]
    calc σ * (c₁ * ‖u - uStar‖ ^ 2) * ((c₂ ^ q)⁻¹ * (‖u - uStar‖ ^ q)⁻¹)
        = (σ * (c₁ * (c₂ ^ q)⁻¹)) * (‖u - uStar‖ ^ 2 * (‖u - uStar‖ ^ q)⁻¹) := by ring
      _ = (σ * (c₁ * (c₂ ^ q)⁻¹) * (2 : ℝ) ^ p) * ((1 / 2 : ℝ) * ‖u - uStar‖ ^ 2) ^ p := by
          rw [hpow_id]; ring
  rw [hinner_val]
  linarith

private theorem globalFiniteTimeStability_finiteTimeField_of_coercive [ProperSpace H]
    (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty) (hcomp : ∀ u, IsComplete (Φ u))
    (hconv : ∀ u, Convex ℝ (Φ u)) {f : H → H} {L β α μ σ γ c₁ c₂ : ℝ}
    (hA : IsAssumptionA Φ hne hcomp hconv f L β α μ)
    (hσ : 0 < σ) (hγ : 2 < γ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) {uStar : H}
    (huStar : IsIQVIPSol Φ f uStar)
    (hinner : ∀ u ≠ uStar, c₁ * ‖u - uStar‖ ^ 2 ≤
      ⟪u - uStar, iqviResidual Φ hne hcomp hconv f α u⟫_ℝ)
    (hnorm : ∀ u ≠ uStar, ‖iqviResidual Φ hne hcomp hconv f α u‖ ≤ c₂ * ‖u - uStar‖) :
    IsGloballyFiniteTimeStable (finiteTimeField Φ hne hcomp hconv f α σ γ) uStar ∧
      HasSettlingTimeBound (finiteTimeField Φ hne hcomp hconv f α σ γ) uStar Set.univ
        (fun u₀ ↦
          let p := γ / (2 * (γ - 1))
          let K := σ * (c₁ / c₂ ^ ((γ - 2) / (γ - 1))) * (2 : ℝ) ^ p
          (1 / (2 : ℝ) ^ (1 - p)) * ‖u₀ - uStar‖ ^ (2 * (1 - p)) / (K * (1 - p))) := by
  let p : ℝ := γ / (2 * (γ - 1))
  let K : ℝ := σ * (c₁ / c₂ ^ ((γ - 2) / (γ - 1))) * (2 : ℝ) ^ p
  have hγ1 : 0 < γ - 1 := by linarith
  have hp₁ : p < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hK_pos : 0 < K := by
    have hpow : 0 < c₂ ^ ((γ - 2) / (γ - 1)) := Real.rpow_pos_of_pos hc₂ _
    have h2p : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos two_pos _
    positivity
  let V : H → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖u - uStar‖ ^ 2
  have hEq : IsEquilibrium (finiteTimeField Φ hne hcomp hconv f α σ γ) uStar :=
    (isIQVIPSol_iff_isEquilibrium_finiteTimeField Φ hne hcomp hconv hA.alpha_pos hσ hγ uStar).mp
      huStar
  have hrad : IsRadiallyUnbounded (fun x ↦ V (uStar + x)) := by
    simpa [V, add_sub_cancel_left] using isRadiallyUnbounded_half_norm_sq
  obtain ⟨hgft, hsettle⟩ := bhatBernstein_global (V := V) (V' := fun u ↦ innerSL ℝ (u - uStar))
    hEq (exists_isGlobalForwardODESol_finiteTimeField Φ hne hcomp hconv hA hσ hγ)
    (by simp [V]) (fun u hu ↦ by
      have : 0 < ‖u - uStar‖ := norm_sub_pos_iff.mpr hu
      dsimp only [V]; positivity)
    hrad (hasFDerivAt_half_norm_sub_sq uStar)
    (fun u hu ↦ lyapunov_dissipation_finiteTimeField Φ hne hcomp hconv f hσ hγ hc₁ hc₂
      hinner hnorm hu)
    hK_pos hp₁
  refine ⟨hgft, fun u₀ hu₀ u hu ↦ ?_⟩
  obtain ⟨τ, hτ_pos, hτ_le, hne_ico, hlim, hzero⟩ := hsettle u₀ hu₀ u hu
  rw [Function.comp_apply, bhatBernsteinSettlingBound_half_norm_sq] at hτ_le
  exact ⟨τ, hτ_pos, hτ_le, hne_ico, hlim, hzero⟩

/-- **Theorem 3.2 (`\label{tr2-fin}`)**: on a proper Hilbert space `H`, under Assumption `(A)` and
`\eqref{dk cho beta}` (`√(L^2 + α^2 - 2αβ) + μ < β`) with `0 < σ` and `2 < γ`, the unique
solution `u*` of `IQVIP(Φ, f)` is a globally finite-time stable equilibrium of
`\eqref{newydynamicalsystem-finite}` with explicit settling-time bound
`T(u₀) ≤ (1 / 2^(1 - p)) * ‖u₀ - u*‖^(2(1 - p)) / (K * (1 - p))`, where
`p = γ / (2(γ - 1)) ∈ (0.5, 1)` and `K = σ * (β - √(L^2 + α^2 - 2αβ) - μ)^(1/(γ - 1)) * 2^p`. -/
theorem isGloballyFiniteTimeStable_finiteTimeField [CompleteSpace H] [ProperSpace H]
    (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty) (hcomp : ∀ u, IsComplete (Φ u))
    (hconv : ∀ u, Convex ℝ (Φ u)) {f : H → H} {L β α μ : ℝ}
    (hA : IsAssumptionA Φ hne hcomp hconv f L β α μ)
    (hbeta : Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) + μ < β)
    {σ γ : ℝ} (hσ : 0 < σ) (hγ : 2 < γ) :
    ∃! uStar : H, IsIQVIPSol Φ f uStar ∧
      IsGloballyFiniteTimeStable (finiteTimeField Φ hne hcomp hconv f α σ γ) uStar ∧
      ∃ K > (0 : ℝ), ∃ p ∈ Ioo (1 / 2 : ℝ) 1,
        HasSettlingTimeBound (finiteTimeField Φ hne hcomp hconv f α σ γ) uStar Set.univ
          (fun u₀ ↦ (1 / (2 : ℝ) ^ (1 - p)) * ‖u₀ - uStar‖ ^ (2 * (1 - p)) / (K * (1 - p))) := by
  obtain ⟨uStar, huStar, huniq⟩ := existsUnique_isIQVIPSol Φ hne hcomp hconv hA
  let c₁ : ℝ := β - Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) - μ
  let c₂ : ℝ := |L| + μ + Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) + 1
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; linarith
  have hc₂_pos : 0 < c₂ := by
    have hrad := Real.sqrt_nonneg (L ^ 2 + α ^ 2 - 2 * α * β)
    have habs := abs_nonneg L
    dsimp only [c₂]; linarith [hA.mu_pos]
  obtain ⟨hgft, hsettle⟩ := globalFiniteTimeStability_finiteTimeField_of_coercive
    Φ hne hcomp hconv hA hσ hγ hc₁_pos hc₂_pos huStar
    (fun u hu ↦ (inner_iqviResidual_ge_of_beta Φ hne hcomp hconv hA.lip hA.stronglyMonotone
      hA.movingProjLip hA.alpha_pos hbeta huStar hu).2)
    (fun u _ ↦ (norm_iqviResidual_le Φ hne hcomp hconv hA.lip hA.stronglyMonotone
      hA.movingProjLip hA.alpha_pos huStar u).trans
      (mul_le_mul_of_nonneg_right (by have hL := le_abs_self L; dsimp only [c₂]; linarith)
        (norm_nonneg _)))
  let p : ℝ := γ / (2 * (γ - 1))
  let K : ℝ := σ * (c₁ / c₂ ^ ((γ - 2) / (γ - 1))) * (2 : ℝ) ^ p
  have hγ1 : 0 < γ - 1 := by linarith
  have hp_gt : (1 / 2 : ℝ) < p := by
    dsimp only [p]
    rw [div_lt_div_iff₀ two_pos (by linarith)]
    linarith
  have hp_lt : p < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hK_pos : 0 < K := by
    have hpow : 0 < c₂ ^ ((γ - 2) / (γ - 1)) := Real.rpow_pos_of_pos hc₂_pos _
    have h2p : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos two_pos _
    positivity
  exact ⟨uStar, ⟨huStar, hgft, K, hK_pos, p, ⟨hp_gt, hp_lt⟩, hsettle⟩, fun u hu ↦ huniq u hu.1⟩

/-- Sharper `(A)`-only global finite-time stability theorem for `\eqref{newydynamicalsystem-finite}`
(without requiring `\eqref{dk cho beta}`): using the unconditional firm-nonexpansiveness bounds
`inner_iqviResidual_ge_of_assumptionA` and `norm_iqviResidual_le`, Assumption `(A)` alone with
`0 < σ` and `2 < γ` guarantees global finite-time stability of the unique IQVIP solution `u*`. -/
theorem isGloballyFiniteTimeStable_finiteTimeField_of_assumptionA [CompleteSpace H] [ProperSpace H]
    (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty) (hcomp : ∀ u, IsComplete (Φ u))
    (hconv : ∀ u, Convex ℝ (Φ u)) {f : H → H} {L β α μ : ℝ}
    (hA : IsAssumptionA Φ hne hcomp hconv f L β α μ)
    {σ γ : ℝ} (hσ : 0 < σ) (hγ : 2 < γ) :
    ∃! uStar : H, IsIQVIPSol Φ f uStar ∧
      IsGloballyFiniteTimeStable (finiteTimeField Φ hne hcomp hconv f α σ γ) uStar ∧
      ∃ K > (0 : ℝ), ∃ p ∈ Ioo (1 / 2 : ℝ) 1,
        HasSettlingTimeBound (finiteTimeField Φ hne hcomp hconv f α σ γ) uStar Set.univ
          (fun u₀ ↦ (1 / (2 : ℝ) ^ (1 - p)) * ‖u₀ - uStar‖ ^ (2 * (1 - p)) / (K * (1 - p))) := by
  obtain ⟨uStar, huStar, huniq⟩ := existsUnique_isIQVIPSol Φ hne hcomp hconv hA
  let c₁ : ℝ := α - Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) - μ
  let c₂ : ℝ := |L| + μ + Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) + 1
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; linarith [hA.contraction_lt]
  have hc₂_pos : 0 < c₂ := by
    have hrad := Real.sqrt_nonneg (L ^ 2 + α ^ 2 - 2 * α * β)
    have habs := abs_nonneg L
    dsimp only [c₂]; linarith [hA.mu_pos]
  obtain ⟨hgft, hsettle⟩ := globalFiniteTimeStability_finiteTimeField_of_coercive
    Φ hne hcomp hconv hA hσ hγ hc₁_pos hc₂_pos huStar
    (fun u _ ↦ inner_iqviResidual_ge_of_assumptionA Φ hne hcomp hconv hA huStar u)
    (fun u _ ↦ (norm_iqviResidual_le Φ hne hcomp hconv hA.lip hA.stronglyMonotone
      hA.movingProjLip hA.alpha_pos huStar u).trans
      (mul_le_mul_of_nonneg_right (by have hL := le_abs_self L; dsimp only [c₂]; linarith)
        (norm_nonneg _)))
  let p : ℝ := γ / (2 * (γ - 1))
  let K : ℝ := σ * (c₁ / c₂ ^ ((γ - 2) / (γ - 1))) * (2 : ℝ) ^ p
  have hγ1 : 0 < γ - 1 := by linarith
  have hp_gt : (1 / 2 : ℝ) < p := by
    dsimp only [p]
    rw [div_lt_div_iff₀ two_pos (by linarith)]
    linarith
  have hp_lt : p < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hK_pos : 0 < K := by
    have hpow : 0 < c₂ ^ ((γ - 2) / (γ - 1)) := Real.rpow_pos_of_pos hc₂_pos _
    have h2p : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos two_pos _
    positivity
  exact ⟨uStar, ⟨huStar, hgft, K, hK_pos, p, ⟨hp_gt, hp_lt⟩, hsettle⟩, fun u hu ↦ huniq u hu.1⟩

end MainTheorems

end Papers.arxiv_2503_04590
