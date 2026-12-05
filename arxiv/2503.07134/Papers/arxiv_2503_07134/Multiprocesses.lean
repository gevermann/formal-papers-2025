module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Tauchnitz, "Optimal control problems
   with free right end point", arXiv:2503.07134, https://arxiv.org/abs/2503.07134. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.07134/README.md.
-/

public import Papers.arxiv_2503_07134.MultiprocessDefs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Ordered
import Papers.arxiv_2503_07134.VolterraDifferentiability
import Papers.arxiv_2503_07134.VolterraExistence

/-!
# Optimal Multiprocesses: Pontryagin Maximum Principle

This module formalizes Pontryagin's maximum principle for optimal multiprocesses in Section 2
(`2-2-PMP.tex`, `2-3-Beweis.tex`) of Nico Tauchnitz's monograph *Optimal control problems with
free right end point* (`arXiv:2503.07134v1`) under standard Lean axioms, building on and
re-exporting `Papers.«arxiv-2503.07134».MultiprocessDefs`.

## Main declarations

* `multiprocess_pontryagin_maximum_principle`: Pontryagin's maximum principle for strong local
  minima of regular optimal multiprocesses, establishing existence of a piecewise-`C¹` adjoint
  trajectory satisfying the adjoint equation, terminal transversality `p(t₁) = 0`, and both
  mode-wise and supremum Hamiltonian maximality outside a finite subset of `(t₀, t₁)` (and
  almost everywhere on `[t₀, t₁]`).

## Source correspondence

* `2-2-PMP.tex` (`SatzPMPeinfachMP`, lines 40–65) and `2-3-Beweis.tex` (lines 17–44):
  `multiprocess_pontryagin_maximum_principle`.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2503_07134

/-! ### Switching Needle Variation and Pontryagin Maximum Principle -/

section MaximumPrinciple

private lemma continuousOn_two_pieces {E : Type*} [TopologicalSpace E]
    {g₁ g₂ : ℝ → E} {a s b : ℝ} (has : a ≤ s) (hsb : s ≤ b)
    (h₁ : ContinuousOn g₁ (Icc a s)) (h₂ : ContinuousOn g₂ (Icc s b)) (heq : g₁ s = g₂ s) :
    ContinuousOn (fun t ↦ if t < s then g₁ t else g₂ t) (Icc a b) := by
  have hcov : Icc a b = (Icc a b ∩ Iic s) ∪ (Icc a b ∩ Ici s) := by
    ext x; simp only [mem_Icc, mem_union, mem_inter_iff, mem_Iic, mem_Ici]
    exact ⟨fun hx ↦ (le_total x s).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hI₁ : Icc a b ∩ Iic s = Icc a s := by
    ext x; simp only [mem_inter_iff, mem_Icc, mem_Iic]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hsb⟩, h.2⟩⟩
  have hI₂ : Icc a b ∩ Ici s = Icc s b := by
    ext x; simp only [mem_inter_iff, mem_Icc, mem_Ici]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨has.trans h.1, h.2⟩, h.1⟩⟩
  have hpaste : ContinuousOn ((Iic s).piecewise g₁ g₂) (Icc a b) := by
    rw [hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_Icc.inter isClosed_Iic) (isClosed_Icc.inter isClosed_Ici)
    · rw [hI₁]; exact h₁.congr fun x hx ↦ by simp [Set.piecewise, hx.2]
    · rw [hI₂]; exact h₂.congr fun x hx ↦ by
        rcases hx.1.eq_or_lt with rfl | hlt
        · simp [Set.piecewise, heq]
        · simp [Set.piecewise, not_le_of_gt hlt]
  refine hpaste.congr fun x _ ↦ ?_
  dsimp only [Set.piecewise]
  rcases lt_trichotomy x s with hlt | rfl | hgt
  · simp [hlt, hlt.le]
  · simp [heq]
  · simp [not_lt_of_gt hgt, not_le_of_gt hgt]

private lemma pwDeriv_const_add_integral_mp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g : ℝ → E} {a b : ℝ} (hg : IsPiecewiseContinuousOn g a b) (hab : a < b)
    (z : E) {t : ℝ} (ht : t ∈ Icc a b) :
    pwDeriv (fun u ↦ z + ∫ r in a..u, g r) b t = g t := by
  let F : ℝ → E := fun u ↦ ∫ r in a..u, g r
  have hF_pc1 : TauCeti.IsPiecewiseC1On F a b :=
    intervalIntegral_isPiecewiseContinuousOn_isPiecewiseC1On hg hab.le
  obtain ⟨_, hF_right, hF_left, _⟩ := (tauCeti_isPiecewiseC1On_iff_pwDeriv hab.le).mp hF_pc1
  have hpw := pwDeriv_intervalIntegral_eq_of_mem_Icc hg hab ht
  rcases ht.2.eq_or_lt with htb | htb
  · rw [htb] at hpw ⊢
    rw [pwDeriv_of_ge le_rfl] at hpw ⊢
    rw [(HasDerivWithinAt.const_add z (hF_left hab).hasDerivWithinAt).derivWithin
      (uniqueDiffWithinAt_Iic b)]
    exact hpw
  · rw [pwDeriv_of_lt htb] at hpw ⊢
    rw [(HasDerivWithinAt.const_add z (hF_right t ⟨ht.1, htb⟩).hasDerivWithinAt).derivWithin
      (uniqueDiffWithinAt_Ici t)]
    exact hpw

private lemma needle_avg_tendsto {E Y : Type*} [NormedAddCommGroup E] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] {G₁ : ℝ → E → Y} {G₂ G₂_loc : ℝ → Y} {x_star : ℝ → E}
    {z_fam : ℝ → ℝ → E} {a b c₀ τ lam_max γ K_lip : ℝ}
    (hc₀_ge : a ≤ c₀) (hc₀_lt : c₀ < τ) (hτ_le : τ ≤ b) (hτ_Ioo : τ ∈ Ioo a b)
    (hlam_max : 0 < lam_max) (hγ : 0 < γ) (hK_pos : 0 < K_lip)
    (hx_cont : ContinuousOn x_star (Icc a b))
    (hz_bd : ∀ lam ∈ Ioo 0 lam_max, ∀ s ∈ Icc (τ - lam) τ, ‖z_fam lam s - x_star s‖ ≤ K_lip * lam)
    (hG₁_cont : ContinuousWithinAt (fun q : ℝ × E ↦ G₁ q.1 q.2)
      {q | q.1 ∈ Icc a b ∧ ‖q.2 - x_star q.1‖ < γ} (τ, x_star τ))
    (hG₂_loc_cont : ContinuousAt G₂_loc τ) (hG₂_eq : ∀ s ∈ Ioc c₀ τ, G₂ s = G₂_loc s)
    (hint₁ : ∀ lam ∈ Ioo 0 lam_max, lam < τ - c₀ → K_lip * lam < γ / 2 →
      IntervalIntegrable (fun s ↦ G₁ s (z_fam lam s)) volume (τ - lam) τ)
    (hint₂ : ∀ lam ∈ Ioo 0 lam_max, lam < τ - c₀ → IntervalIntegrable G₂ volume (τ - lam) τ) :
    Tendsto (fun lam : ℝ ↦ lam⁻¹ • ∫ s in (τ - lam)..τ, (G₁ s (z_fam lam s) - G₂ s))
      (𝓝[>] 0) (𝓝 (G₁ τ (x_star τ) - G₂ τ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hG₁_close⟩ :=
    Metric.continuousWithinAt_iff.mp hG₁_cont (ε / 4) (by positivity)
  obtain ⟨δ₂, hδ₂, hG₂_close⟩ :=
    Metric.continuousAt_iff.mp hG₂_loc_cont (ε / 4) (by positivity)
  have hx_at_τ : ContinuousAt x_star τ :=
    (hx_cont τ (Ioo_subset_Icc_self hτ_Ioo)).continuousAt (Icc_mem_nhds hτ_Ioo.1 hτ_Ioo.2)
  obtain ⟨δ₃, hδ₃, hx_close⟩ := Metric.continuousAt_iff.mp hx_at_τ (δ₁ / 2) (half_pos hδ₁)
  let δ_all : ℝ := min (min lam_max (τ - c₀))
    (min (γ / (4 * K_lip)) (min δ₁ (min δ₂ (min δ₃ (δ₁ / (2 * K_lip))))))
  have hδ_all_pos : 0 < δ_all := lt_min (lt_min hlam_max (sub_pos.mpr hc₀_lt))
    (lt_min (by positivity) (lt_min hδ₁ (lt_min hδ₂ (lt_min hδ₃ (by positivity)))))
  filter_upwards [Ioo_mem_nhdsGT hδ_all_pos] with lam hlam
  have hlam_pos : 0 < lam := hlam.1
  have hlam_Ioo : lam ∈ Ioo 0 lam_max :=
    ⟨hlam_pos, hlam.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hlam_c₀ : lam < τ - c₀ := hlam.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hK_γ : K_lip * lam < γ / 2 := by
    have h1 : lam < γ / (4 * K_lip) :=
      hlam.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    calc K_lip * lam < K_lip * (γ / (4 * K_lip)) := mul_lt_mul_of_pos_left h1 hK_pos
      _ = γ / 4 := by field_simp
      _ < γ / 2 := by linarith
  have hi1 := hint₁ lam hlam_Ioo hlam_c₀ hK_γ
  have hi2 := hint₂ lam hlam_Ioo hlam_c₀
  let v_lim : Y := G₁ τ (x_star τ) - G₂ τ
  have hconst_int : lam⁻¹ • ∫ _ in (τ - lam)..τ, v_lim = v_lim := by
    rw [intervalIntegral.integral_const, show τ - (τ - lam) = lam by ring,
      smul_smul, inv_mul_cancel₀ hlam_pos.ne', one_smul]
  rw [dist_eq_norm]
  change ‖(lam⁻¹ • ∫ s in (τ - lam)..τ, (G₁ s (z_fam lam s) - G₂ s)) - v_lim‖ < ε
  rw [← hconst_int, ← smul_sub,
    ← intervalIntegral.integral_sub (hi1.sub hi2) intervalIntegrable_const,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam_pos)]
  have hint_le : ‖∫ s in (τ - lam)..τ, ((G₁ s (z_fam lam s) - G₂ s) - v_lim)‖ ≤
      (ε / 2) * |τ - (τ - lam)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    rw [uIoc_of_le (by linarith)] at hs
    have hs_Icc : s ∈ Icc (τ - lam) τ := ⟨hs.1.le, hs.2⟩
    have hs_full : s ∈ Icc a b := ⟨by linarith [hs.1], hs.2.trans hτ_le⟩
    dsimp only [v_lim]
    rw [hG₂_eq s ⟨by linarith [hs.1], hs.2⟩, hG₂_eq τ ⟨hc₀_lt, le_rfl⟩]
    have hs_δ₁ : |s - τ| < δ₁ := by
      rw [abs_of_nonpos (by linarith [hs.2])]
      have : lam < δ₁ := hlam.2.trans_le ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
      linarith [hs.1]
    have hs_δ₂ : dist s τ < δ₂ := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.2])]
      have : lam < δ₂ := hlam.2.trans_le ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      linarith [hs.1]
    have hs_δ₃ : dist s τ < δ₃ := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.2])]
      have : lam < δ₃ := hlam.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
      linarith [hs.1]
    have hK_δ₁ : K_lip * lam < δ₁ / 2 := by
      have h1 : lam < δ₁ / (2 * K_lip) := hlam.2.trans_le ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _)))))
      calc K_lip * lam < K_lip * (δ₁ / (2 * K_lip)) := mul_lt_mul_of_pos_left h1 hK_pos
        _ = δ₁ / 2 := by field_simp
    have hz_xτ : ‖z_fam lam s - x_star τ‖ < δ₁ := by
      have hx_s : ‖x_star s - x_star τ‖ < δ₁ / 2 := by
        simpa [dist_eq_norm] using hx_close hs_δ₃
      calc ‖z_fam lam s - x_star τ‖
          ≤ ‖z_fam lam s - x_star s‖ + ‖x_star s - x_star τ‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < δ₁ / 2 + δ₁ / 2 :=
            add_lt_add ((hz_bd lam hlam_Ioo s hs_Icc).trans_lt hK_δ₁) hx_s
        _ = δ₁ := add_halves δ₁
    have hz_γ : ‖z_fam lam s - x_star s‖ < γ :=
      (hz_bd lam hlam_Ioo s hs_Icc).trans_lt (hK_γ.trans (half_lt_self hγ))
    have hb₁ : ‖G₁ s (z_fam lam s) - G₁ τ (x_star τ)‖ < ε / 4 := by
      have hdist_prod : dist (s, z_fam lam s) (τ, x_star τ) < δ₁ := by
        rw [dist_eq_norm, Prod.norm_def, max_lt_iff]
        exact ⟨by simpa [Real.dist_eq] using hs_δ₁, hz_xτ⟩
      simpa [dist_eq_norm] using hG₁_close (x := (s, z_fam lam s)) ⟨hs_full, hz_γ⟩ hdist_prod
    have hb₂ : ‖G₂_loc s - G₂_loc τ‖ < ε / 4 := by simpa [dist_eq_norm] using hG₂_close hs_δ₂
    calc ‖(G₁ s (z_fam lam s) - G₂_loc s) - (G₁ τ (x_star τ) - G₂_loc τ)‖
        = ‖(G₁ s (z_fam lam s) - G₁ τ (x_star τ)) - (G₂_loc s - G₂_loc τ)‖ := by congr 1; abel
      _ ≤ ε / 4 + ε / 4 := (norm_sub_le _ _).trans (add_le_add hb₁.le hb₂.le)
      _ = ε / 2 := by ring
  rw [show τ - (τ - lam) = lam by ring, abs_of_pos hlam_pos] at hint_le
  calc lam⁻¹ * ‖∫ s in (τ - lam)..τ, ((G₁ s (z_fam lam s) - G₂ s) - v_lim)‖
      ≤ lam⁻¹ * ((ε / 2) * lam) := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hlam_pos.le)
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-- **Pontryagin's Maximum Principle for Optimal Multiprocesses**: if an admissible regular
multiprocess `(x_star, u_star, A_star)` is a strong local minimum of `P`, there exists an adjoint
trajectory `p ∈ PC₁([t₀, t₁], E)` satisfying the adjoint differential equation on `[t₀, t₁]`, the
transversality condition `p(t₁) = 0`, and the multiprocess maximum condition outside a finite
subset of `(t₀, t₁)` (and hence almost everywhere on `[t₀, t₁]`), both in mode-wise inequality
form and in supremum Hamiltonian equality form. -/
theorem multiprocess_pontryagin_maximum_principle {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] {k : ℕ} {X : Fin k → Type*}
    [∀ s, TopologicalSpace (X s)] (P : MultiprocessProblem E k X)
    {x_star : ℝ → E} {u_star : ∀ s : Fin k, ℝ → X s} {A_star : PartitionK k (Icc P.t₀ P.t₁)}
    (hLip : P.IsLipRegular x_star) (hMin : P.IsStrongLocalMin x_star u_star A_star) :
    ∃ p : ℝ → E,
      TauCeti.IsPiecewiseC1On p P.t₀ P.t₁ ∧
      (∀ t ∈ Icc P.t₀ P.t₁, pwDeriv p P.t₁ t =
        -gradient (fun x ↦ multiprocessPontryagin P A_star t x (fun s ↦ u_star s t) (p t))
          (x_star t)) ∧
      p P.t₁ = 0 ∧
      (∃ S : Finset ℝ, (S : Set ℝ) ⊆ Ioo P.t₀ P.t₁ ∧
        ∀ t ∈ Icc P.t₀ P.t₁ \ (S : Set ℝ),
          (∀ s : Fin k, ∀ v ∈ P.U s,
            multiprocessModePontryagin P s t (x_star t) v (p t) ≤
              multiprocessPontryagin P A_star t (x_star t) (fun j ↦ u_star j t) (p t)) ∧
          multiprocessPontryagin P A_star t (x_star t) (fun j ↦ u_star j t) (p t) =
            multiprocessHamiltonian P t (x_star t) (p t)) ∧
      (∀ᵐ t ∂volume, t ∈ Icc P.t₀ P.t₁ →
        (∀ s : Fin k, ∀ v ∈ P.U s,
          multiprocessModePontryagin P s t (x_star t) v (p t) ≤
            multiprocessPontryagin P A_star t (x_star t) (fun j ↦ u_star j t) (p t)) ∧
        multiprocessPontryagin P A_star t (x_star t) (fun j ↦ u_star j t) (p t) =
          multiprocessHamiltonian P t (x_star t) (p t)) := by
  classical
  have hMin' := hMin
  rw [MultiprocessProblem.isStrongLocalMin_iff] at hMin'
  obtain ⟨hAdm, ε_min, hε_min, hopt⟩ := hMin'
  obtain ⟨p, hp_pc1, hp_t1, hp_pw, ⟨F_p, _, hp_hd⟩, _⟩ :=
    existsUnique_multiprocess_adjoint P hAdm hLip
  rw [MultiprocessProblem.isAdmissible_iff] at hAdm
  obtain ⟨ht, hx_pc1, hu_adm, hx_t0, hx_pw⟩ := hAdm
  rw [MultiprocessProblem.isLipRegular_iff] at hLip
  obtain ⟨γ, hLipγ⟩ := hLip
  rw [MultiprocessProblem.isLipRegularWith_iff] at hLipγ
  obtain ⟨hγ, hreg⟩ := hLipγ
  have hx_cont : ContinuousOn x_star (Icc P.t₀ P.t₁) := uIcc_of_le ht.le ▸ hx_pc1.continuousOn
  have hp_cont : ContinuousOn p (Icc P.t₀ P.t₁) := uIcc_of_le ht.le ▸ hp_pc1.continuousOn
  have hx_zero : ∀ t ∈ Icc P.t₀ P.t₁, ‖x_star t - x_star t‖ < γ := fun _ _ ↦ by simp [hγ]
  obtain ⟨S_x, _, hSx_diff⟩ := exists_finset_pwDeriv_eq_deriv hx_pc1 ht.le
  have hx_int_sub : ∀ {c d : ℝ}, Icc c d ⊆ Icc P.t₀ P.t₁ → c ≤ d →
      x_star d - x_star c =
        ∫ s in c..d, partitionCompose A_star P.φ s (x_star s) (fun j ↦ u_star j s) := by
    intro c d hcd_sub hcd_le
    refine (intervalIntegral_eq_sub_of_isPiecewiseC1On
      (hx_pc1.mono (by rwa [uIcc_of_le hcd_le, uIcc_of_le ht.le])) hcd_le
      (S := S_x) fun s hs ↦ ?_).2.symm
    have hs_Ioo : s ∈ Ioo P.t₀ P.t₁ :=
      ⟨(hcd_sub (left_mem_Icc.mpr hcd_le)).1.trans_lt hs.1.1,
        hs.1.2.trans_le (hcd_sub (right_mem_Icc.mpr hcd_le)).2⟩
    obtain ⟨hd_s, hpw_s⟩ := hSx_diff s ⟨hs_Ioo, hs.2⟩
    rw [← hx_pw s (Ioo_subset_Icc_self hs_Ioo), hpw_s]
    exact hd_s.hasDerivAt
  let r_tube : ℝ := min (γ / 2) ε_min
  have hr_pos : 0 < r_tube := lt_min (half_pos hγ) hε_min
  have hr_lt_γ : r_tube < γ := (min_le_left _ _).trans_lt (half_lt_self hγ)
  have hr_le_ε : r_tube ≤ ε_min := min_le_right _ _
  obtain ⟨_, _, M_star, hM_star, hVol_star⟩ := isVolterraUniformC1On_partitionCompose A_star
    ht hr_pos hr_lt_γ hx_cont (fun s ↦ (hu_adm s).1) (fun s ↦ (hreg s).2.1)
    (fun s t ht' x hx' v ↦ ((hreg s).2.2.1 t ht' x hx' v).2) (fun s ↦ (hreg s).2.2.2.2)
  obtain ⟨M_f, hMf_pos, hFx_bd, hFx_unif⟩ := uniform_fderiv_scalar_partitionCompose A_star
    ht hr_pos hr_lt_γ hx_cont (fun s ↦ (hu_adm s).1) (fun s ↦ (hreg s).1)
    (fun s t ht' x hx' v ↦ ((hreg s).2.2.1 t ht' x hx' v).1) (fun s ↦ (hreg s).2.2.2.1)
  have hΦx_pc : IsPiecewiseContinuousOn
      (fun t ↦ partitionComposeDeriv A_star P.φ t (x_star t) (fun s ↦ u_star s t)) P.t₀ P.t₁ :=
    partitionCompose_isPiecewiseContinuousOn ht A_star
      (fun s τ y v ↦ fderiv ℝ (fun z ↦ P.φ s τ z v) y) x_star u_star fun s ↦
      isPiecewiseContinuousOn_comp_tube
        (G := fun τ y v ↦ fderiv ℝ (fun z ↦ P.φ s τ z v) y)
        hx_cont hx_zero (hu_adm s).1 (hreg s).2.2.2.2
  have hf_star_pc : IsPiecewiseContinuousOn
      (fun t ↦ partitionCompose A_star P.f t (x_star t) (fun j ↦ u_star j t)) P.t₀ P.t₁ :=
    partitionCompose_isPiecewiseContinuousOn ht A_star P.f x_star u_star fun s ↦
      isPiecewiseContinuousOn_comp_tube (G := P.f s) hx_cont hx_zero (hu_adm s).1 (hreg s).1
  obtain ⟨S_A, hSA_sub, hSA_sw⟩ := A_star.exists_finset_needleSwitch
  choose S_u hSu_sub hSu_cont _ using fun s ↦ (hu_adm s).1
  have hH_pc : IsPiecewiseContinuousOn
      (fun t ↦ multiprocessPontryagin P A_star t (x_star t) (fun j ↦ u_star j t) (p t))
      P.t₀ P.t₁ := by
    have hmode_pc : ∀ s : Fin k, IsPiecewiseContinuousOn
        (fun t ↦ multiprocessModePontryagin P s t (x_star t) (u_star s t) (p t)) P.t₀ P.t₁ := by
      intro s
      have hφ_pc := isPiecewiseContinuousOn_comp_tube (G := P.φ s)
        hx_cont hx_zero (hu_adm s).1 (hreg s).2.1
      have hf_pc := isPiecewiseContinuousOn_comp_tube (G := P.f s)
        hx_cont hx_zero (hu_adm s).1 (hreg s).1
      simp_rw [multiprocessModePontryagin_apply]
      exact ((isPiecewiseContinuousOn_prodMk (isPiecewiseContinuousOn_of_continuousOn hp_cont)
        hφ_pc).comp_continuous continuous_inner).sub hf_pc
    refine (partitionCompose_isPiecewiseContinuousOn ht A_star
      (fun s τ y v ↦ multiprocessModePontryagin P s τ y v (p τ)) x_star u_star hmode_pc).congr
      fun t _ ↦ ?_
    rw [multiprocessPontryagin_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hm : t ∈ A_star.part s <;> simp [Set.indicator, hm]
  obtain ⟨S_H, hSH_sub, hSH_cont, _⟩ := hH_pc
  let S_bad : Finset ℝ := S_A ∪ S_H ∪ Finset.univ.biUnion S_u
  have hS_bad_sub : (S_bad : Set ℝ) ⊆ Ioo P.t₀ P.t₁ := by
    intro r hr
    simp only [S_bad, Finset.coe_union, Finset.coe_biUnion, Finset.coe_univ, mem_univ,
      iUnion_true, mem_union, mem_iUnion] at hr
    rcases hr with (hrA | hrH) | ⟨s, hrs⟩
    · exact hSA_sub hrA
    · exact hSH_sub hrH
    · exact hSu_sub s hrs
  -- Step 1: Maximum inequality at every interior point `τ ∈ (t₀, t₁) \ S_bad`.
  have hmax_Ioo : ∀ τ ∈ Ioo P.t₀ P.t₁ \ (S_bad : Set ℝ), ∀ s₀ : Fin k, ∀ v₀ ∈ P.U s₀,
      multiprocessModePontryagin P s₀ τ (x_star τ) v₀ (p τ) ≤
        multiprocessPontryagin P A_star τ (x_star τ) (fun j ↦ u_star j τ) (p τ) := by
    intro τ hτ s₀ v₀ hv₀
    have hτ_Icc : τ ∈ Icc P.t₀ P.t₁ := Ioo_subset_Icc_self hτ.1
    have hτ_not_SA : τ ∉ S_A := fun hm ↦ hτ.2 (by simp [S_bad, hm])
    obtain ⟨⟨c₀, d₀, j₀, hc₀_ge, hc₀_lt, hd₀_gt, _, hIoo_j₀⟩, hrem_A⟩ :=
      hSA_sw τ ⟨hτ.1, hτ_not_SA⟩
    have hu_cont_τ : ContinuousAt (u_star j₀) τ := by
      have hnot : τ ∉ S_u j₀ := fun hm ↦ hτ.2 (Finset.mem_coe.mpr
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ _, hm⟩)))
      exact (hSu_cont j₀ τ ⟨hτ_Icc, hnot⟩).continuousAt (Icc_mem_nhds hτ.1.1 hτ.1.2)
    obtain ⟨L₀, hL₀, M₀, hM₀, hVol_mode⟩ := isVolterraUniformC1On_comp_of_proper
      (F := fun _ s x (v : X s₀) ↦ P.φ s₀ s x v)
      (Fx := fun _ s x (v : X s₀) ↦ fderiv ℝ (fun y ↦ P.φ s₀ s y v) x)
      (u := fun _ ↦ v₀) ht hr_pos hr_lt_γ hx_cont
      (isPiecewiseContinuousOn_of_continuousOn continuousOn_const)
      ((hreg s₀).2.1.comp (by fun_prop) fun _ hq ↦ ⟨hq.2.1, hq.2.2⟩)
      ((hreg s₀).2.2.2.2.comp (by fun_prop) fun _ hq ↦ ⟨hq.2.1, hq.2.2⟩)
      (fun _ _ s hs x hx v ↦ ((hreg s₀).2.2.1 s hs x hx v).2.hasFDerivAt)
    have hmode_lip : IsVolterraLipschitzOn (fun _ s x ↦ P.φ s₀ s x v₀)
        (volterraStripS x_star P.t₀ P.t₁ r_tube) P.t₀ P.t₁ L₀ M₀ := hVol_mode.1
    have hsub_τ : Icc τ P.t₁ ⊆ Icc P.t₀ P.t₁ := Icc_subset_Icc hτ.1.1.le le_rfl
    obtain ⟨δ_Φ, Φ, hδ_Φ, _, hΦ_at, hΦ₀, hΦ_tube, hΦ_sol, _, hΦ_var⟩ :=
      contDiffAt_volterra_initialValue_tube hVol_star hτ.1.2 hsub_τ hr_pos
        (hx_cont.mono hsub_τ)
        (fun _ ht' _ hs' _ hv ↦ ⟨hsub_τ ht', hsub_τ hs', hv.le⟩)
        (hx_cont.mono hsub_τ) (fun _ _ ↦ by simp [hr_pos])
        (fun t ht' ↦ by rw [← hx_int_sub (Icc_subset_Icc hτ.1.1.le ht'.2) ht'.1]; abel)
    have hΦ_diff : DifferentiableAt ℝ Φ (x_star τ) := hΦ_at.differentiableAt one_ne_zero
    let v_jump : E := P.φ s₀ τ (x_star τ) v₀ -
      partitionCompose A_star P.φ τ (x_star τ) (fun j ↦ u_star j τ)
    let yC : C(Icc τ P.t₁, E) := fderiv ℝ Φ (x_star τ) v_jump
    let y : ℝ → E := Set.IccExtend hτ.1.2.le yC
    have hy_cont_all : Continuous y := (ContinuousMap.IccExtend hτ.1.2.le yC).continuous
    have hy_eq_yC : ∀ {t : ℝ} (ht' : t ∈ Icc τ P.t₁), y t = yC ⟨t, ht'⟩ :=
      fun ht' ↦ Set.IccExtend_of_mem hτ.1.2.le yC ht'
    have hy_τ : y τ = v_jump := by
      rw [hy_eq_yC (left_mem_Icc.mpr hτ.1.2.le),
        (hΦ_var v_jump).2.1 ⟨τ, left_mem_Icc.mpr hτ.1.2.le⟩,
        intervalIntegral.integral_same, add_zero]
    -- Adjoint-variational duality on `[τ, P.t₁]`.
    have hduality : ⟪p τ, v_jump⟫_ℝ =
        -∫ t in τ..P.t₁,
          partitionComposeDeriv A_star P.f t (x_star t) (fun j ↦ u_star j t) (y t) := by
      let g_y : ℝ → E := fun s ↦
        partitionComposeDeriv A_star P.φ s (x_star s) (fun j ↦ u_star j s) (y s)
      have hgy_pc : IsPiecewiseContinuousOn g_y P.t₀ P.t₁ :=
        hΦx_pc.clm_apply (isPiecewiseContinuousOn_of_continuousOn hy_cont_all.continuousOn)
      let Y_full : ℝ → E := fun t ↦ (v_jump - ∫ s in P.t₀..τ, g_y s) + ∫ s in P.t₀..t, g_y s
      have hY_pc1 : TauCeti.IsPiecewiseC1On Y_full P.t₀ P.t₁ :=
        (TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const).add
          (intervalIntegral_isPiecewiseContinuousOn_isPiecewiseC1On hgy_pc ht.le)
      have hY_eq_y : EqOn Y_full y (Icc τ P.t₁) := fun t ht' ↦ by
        have h1 := (hgy_pc.intervalIntegrable ht.le).mono_set
          (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le ht.le ▸ hτ_Icc))
        have h2 := (hgy_pc.intervalIntegrable ht.le).mono_set
          (uIcc_subset_uIcc (uIcc_of_le ht.le ▸ hτ_Icc) (uIcc_of_le ht.le ▸ hsub_τ ht'))
        dsimp only [Y_full]
        rw [sub_add_eq_add_sub, add_sub_assoc,
          ← intervalIntegral.integral_add_adjacent_intervals h1 h2,
          hy_eq_yC ht', (hΦ_var v_jump).2.1 ⟨t, ht'⟩]
        abel
      have hy_pc1 : TauCeti.IsPiecewiseC1On y τ P.t₁ :=
        (hY_pc1.mono (by rw [uIcc_of_le hτ.1.2.le, uIcc_of_le ht.le]; exact hsub_τ)).congr
          (by rw [uIcc_of_le hτ.1.2.le]; exact hY_eq_y.symm)
      obtain ⟨F_y, _, hFy_diff⟩ := exists_finset_pwDeriv_eq_deriv hy_pc1 hτ.1.2.le
      have hy_pw : ∀ s ∈ Icc τ P.t₁, pwDeriv y P.t₁ s = g_y s := fun s hs ↦ by
        rw [← pwDeriv_congr hτ.1.2 hY_eq_y hs]
        exact pwDeriv_const_add_integral_mp hgy_pc ht
          (v_jump - ∫ r in P.t₀..τ, g_y r) (hsub_τ hs)
      have hip_pc1 : TauCeti.IsPiecewiseC1On (fun t ↦ ⟪p t, y t⟫_ℝ) τ P.t₁ :=
        isPiecewiseC1On_inner
          (hp_pc1.mono (by rw [uIcc_of_le hτ.1.2.le, uIcc_of_le ht.le]; exact hsub_τ)) hy_pc1
      have hip_ftc := (intervalIntegral_eq_sub_of_isPiecewiseC1On hip_pc1 hτ.1.2.le
        (g := fun t ↦
          partitionComposeDeriv A_star P.f t (x_star t) (fun j ↦ u_star j t) (y t))
        (S := F_p ∪ F_y) fun t ht_mem ↦ by
          simp only [Finset.coe_union, Set.mem_sdiff, mem_union, not_or] at ht_mem
          have ht_Ioo_full : t ∈ Ioo P.t₀ P.t₁ := ⟨hτ.1.1.trans ht_mem.1.1, ht_mem.1.2⟩
          have ht_Icc_full : t ∈ Icc P.t₀ P.t₁ := Ioo_subset_Icc_self ht_Ioo_full
          have hd_p := hp_hd t ⟨ht_Ioo_full, ht_mem.2.1⟩
          rw [(hasGradientAt_multiprocessPontryagin P A_star ht_Icc_full (p t)
            fun s ↦ (hreg s).2.2.1 t ht_Icc_full (x_star t) (hx_zero t ht_Icc_full)
              (u_star s t)).gradient] at hd_p
          obtain ⟨hd_y_diff, hd_y_eq⟩ := hFy_diff t ⟨ht_mem.1, ht_mem.2.2⟩
          have hd_y : HasDerivAt y (g_y t) t := by
            rw [← hy_pw t (Ioo_subset_Icc_self ht_mem.1), hd_y_eq]
            exact hd_y_diff.hasDerivAt
          convert hd_p.inner ℝ hd_y using 1
          dsimp only [g_y]
          rw [neg_sub, inner_sub_left, ContinuousLinearMap.adjoint_inner_left,
            toDual_symm_apply]
          ring).2
      rw [hp_t1, inner_zero_left, zero_sub, hy_τ] at hip_ftc
      linarith
    -- Construct needle family on `[τ - lam, τ]` for `0 < lam < lam_max`.
    let K_lip : ℝ := M_star + M₀
    have hK_pos : 0 < K_lip := add_pos hM_star hM₀
    let lam_max : ℝ := min (min (τ - c₀) (d₀ - τ))
      (min (1 / (2 * L₀)) (min (r_tube / (2 * K_lip)) (δ_Φ / (2 * K_lip))))
    have hlam_max_pos : 0 < lam_max := lt_min (lt_min (sub_pos.mpr hc₀_lt) (sub_pos.mpr hd₀_gt))
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
    have hK_le_r : ∀ {lam : ℝ}, lam ∈ Ioo 0 lam_max → K_lip * lam < r_tube / 2 := by
      intro lam hlam
      have hlam_r : lam < r_tube / (2 * K_lip) :=
        hlam.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      calc K_lip * lam < K_lip * (r_tube / (2 * K_lip)) := mul_lt_mul_of_pos_left hlam_r hK_pos
        _ = r_tube / 2 := by field_simp
    have hneedle_ex : ∀ lam ∈ Ioo 0 lam_max, ∃ z : ℝ → E,
        ContinuousOn z (Icc (τ - lam) τ) ∧
        (∀ t ∈ Icc (τ - lam) τ, ‖z t - x_star t‖ ≤ K_lip * lam) ∧
        (∀ t ∈ Icc (τ - lam) τ,
          z t = x_star (τ - lam) + ∫ s in (τ - lam)..t, P.φ s₀ s (z s) v₀) := by
      intro lam hlam
      have hlam_pos : 0 < lam := hlam.1
      have hlam_c₀ : lam < τ - c₀ :=
        hlam.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hlam_L₀ : lam < 1 / (2 * L₀) :=
        hlam.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hsub_lam : Icc (τ - lam) τ ⊆ Icc P.t₀ P.t₁ :=
        Icc_subset_Icc (by linarith) hτ_Icc.2
      have hρ_le : K_lip * lam ≤ r_tube := by linarith [hK_le_r hlam, hr_pos]
      have hmax_eq : max ((τ - lam) - (τ - lam)) (τ - (τ - lam)) = lam := by
        simp [max_eq_right hlam_pos.le]
      have hq_lt : max ((τ - lam) - (τ - lam)) (τ - (τ - lam)) * L₀ < 1 := by
        rw [hmax_eq]
        calc lam * L₀ < (1 / (2 * L₀)) * L₀ := mul_lt_mul_of_pos_right hlam_L₀ hL₀
          _ = 1 / 2 := by field_simp
          _ < 1 := by norm_num
      have hmap_bd : ∀ t ∈ Icc (τ - lam) τ,
          ‖x_star (τ - lam) - x_star t‖ +
            max ((τ - lam) - (τ - lam)) (τ - (τ - lam)) * M₀ ≤ K_lip * lam := by
        intro t ht_mem
        rw [hmax_eq, norm_sub_rev,
          hx_int_sub (Icc_subset_Icc (hsub_lam (left_mem_Icc.mpr (by linarith))).1
            (hsub_lam ht_mem).2) ht_mem.1]
        have hint_bd : ‖∫ s in (τ - lam)..t,
            partitionCompose A_star P.φ s (x_star s) (fun j ↦ u_star j s)‖ ≤
            M_star * |t - (τ - lam)| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
          rw [uIoc_of_le ht_mem.1] at hs
          have hs_Icc : s ∈ Icc P.t₀ P.t₁ := hsub_lam ⟨hs.1.le, hs.2.trans ht_mem.2⟩
          exact hVol_star.1.norm_le ⟨hs_Icc, hs_Icc, by simp [hr_pos.le]⟩
        rw [abs_of_nonneg (sub_nonneg.mpr ht_mem.1)] at hint_bd
        have hM_le : M_star * (t - (τ - lam)) ≤ M_star * lam :=
          mul_le_mul_of_nonneg_left (by linarith [ht_mem.2]) hM_star.le
        dsimp only [K_lip]; linarith
      obtain ⟨z, hz_cont, hz_bd, hz_eq, _⟩ := volterra_contraction_on_subinterval
        hmode_lip (by linarith : τ - lam ≤ τ) hsub_lam (left_mem_Icc.mpr (by linarith))
        (hx_cont.mono hsub_lam) continuousOn_const (mul_pos hK_pos hlam_pos)
        (fun _ ht' _ hs' _ hv ↦ ⟨hsub_lam ht', hsub_lam hs', hv.trans hρ_le⟩) hq_lt hmap_bd
      exact ⟨z, hz_cont, hz_bd, hz_eq⟩
    let z_fam : ℝ → ℝ → E := fun lam ↦
      if h : lam ∈ Ioo 0 lam_max then (hneedle_ex lam h).choose else x_star
    have hz_spec : ∀ {lam : ℝ} (h : lam ∈ Ioo 0 lam_max),
        ContinuousOn (z_fam lam) (Icc (τ - lam) τ) ∧
        (∀ t ∈ Icc (τ - lam) τ, ‖z_fam lam t - x_star t‖ ≤ K_lip * lam) ∧
        (∀ t ∈ Icc (τ - lam) τ,
          z_fam lam t = x_star (τ - lam) + ∫ s in (τ - lam)..t, P.φ s₀ s (z_fam lam s) v₀) := by
      intro lam h; dsimp only [z_fam]; split_ifs; exact (hneedle_ex lam h).choose_spec
    have hz_ball_Φ : ∀ {lam : ℝ}, lam ∈ Ioo 0 lam_max →
        z_fam lam τ ∈ Metric.ball (x_star τ) δ_Φ := by
      intro lam h
      have hlam_δ : lam < δ_Φ / (2 * K_lip) :=
        h.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      rw [Metric.mem_ball, dist_eq_norm]
      calc ‖z_fam lam τ - x_star τ‖
          ≤ K_lip * lam := (hz_spec h).2.1 τ (right_mem_Icc.mpr (by linarith [h.1]))
        _ < K_lip * (δ_Φ / (2 * K_lip)) := mul_lt_mul_of_pos_left hlam_δ hK_pos
        _ = δ_Φ / 2 := by field_simp
        _ < δ_Φ := half_lt_self hδ_Φ
    -- Jump difference quotient `(z_fam lam τ - x_star τ) / lam → v_jump`.
    have hjump_tendsto :
        Tendsto (fun lam : ℝ ↦ lam⁻¹ • (z_fam lam τ - x_star τ)) (𝓝[>] 0) (𝓝 v_jump) := by
      have havg := needle_avg_tendsto
        (G₁ := fun s x ↦ P.φ s₀ s x v₀)
        (G₂ := fun s ↦ partitionCompose A_star P.φ s (x_star s) (fun j ↦ u_star j s))
        (G₂_loc := fun s ↦ P.φ j₀ s (x_star s) (u_star j₀ s))
        hc₀_ge hc₀_lt hτ_Icc.2 hτ.1 hlam_max_pos hγ hK_pos hx_cont
        (fun _ hlam s hs ↦ (hz_spec hlam).2.1 s hs)
        (by
          have hproj : Continuous (fun q : ℝ × E ↦ (q.1, q.2, v₀)) := by fun_prop
          exact ContinuousWithinAt.comp (f := fun q : ℝ × E ↦ (q.1, q.2, v₀))
            (g := fun r : ℝ × E × X s₀ ↦ P.φ s₀ r.1 r.2.1 r.2.2)
            ((hreg s₀).2.1 (τ, x_star τ, v₀) ⟨hτ_Icc, hx_zero τ hτ_Icc⟩)
            hproj.continuousWithinAt fun _ hq ↦ ⟨hq.1, hq.2⟩)
        (by
          have hcw : ContinuousWithinAt (fun s ↦ (s, x_star s, u_star j₀ s))
              (Icc P.t₀ P.t₁) τ :=
            continuousWithinAt_id.prodMk ((hx_cont τ hτ_Icc).prodMk hu_cont_τ.continuousWithinAt)
          exact (ContinuousWithinAt.comp (f := fun s ↦ (s, x_star s, u_star j₀ s))
            (g := fun r : ℝ × E × X j₀ ↦ P.φ j₀ r.1 r.2.1 r.2.2)
            ((hreg j₀).2.1 (τ, x_star τ, u_star j₀ τ) ⟨hτ_Icc, hx_zero τ hτ_Icc⟩)
            hcw fun s hs ↦ ⟨hs, hx_zero s hs⟩).continuousAt (Icc_mem_nhds hτ.1.1 hτ.1.2))
        (fun s hs ↦ partitionCompose_apply_of_mem A_star P.φ
          (hIoo_j₀ ⟨hs.1, hs.2.trans_lt hd₀_gt⟩))
        (fun lam hlam hlam_c₀ _ ↦ by
          have hsub_lam : Icc (τ - lam) τ ⊆ Icc P.t₀ P.t₁ :=
            Icc_subset_Icc (by linarith [hlam.1]) hτ_Icc.2
          have hρ_le : K_lip * lam ≤ r_tube := by linarith [hK_le_r hlam, hr_pos]
          exact hmode_lip.intervalIntegrable_comp (by linarith [hlam.1]) hsub_lam (hz_spec hlam).1
            (fun _ ht' _ hs' ↦ ⟨hsub_lam ht', hsub_lam hs',
              ((hz_spec hlam).2.1 _ hs').trans hρ_le⟩) (right_mem_Icc.mpr (by linarith [hlam.1])))
        (fun lam hlam hlam_c₀ ↦ by
          have hsub_lam : Icc (τ - lam) τ ⊆ Icc P.t₀ P.t₁ :=
            Icc_subset_Icc (by linarith [hlam.1]) hτ_Icc.2
          exact hVol_star.1.intervalIntegrable_comp (by linarith [hlam.1]) hsub_lam
            (hx_cont.mono hsub_lam)
            (fun _ ht' _ hs' ↦ ⟨hsub_lam ht', hsub_lam hs', by simp [hr_pos.le]⟩)
            (right_mem_Icc.mpr (by linarith [hlam.1])))
      refine havg.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hlam_max_pos] with lam hlam
      have hlam_c₀ : lam < τ - c₀ :=
        hlam.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hsub_lam : Icc (τ - lam) τ ⊆ Icc P.t₀ P.t₁ :=
        Icc_subset_Icc (by linarith [hlam.1]) hτ_Icc.2
      have hρ_le : K_lip * lam ≤ r_tube := by linarith [hK_le_r hlam, hr_pos]
      have hi1 := hmode_lip.intervalIntegrable_comp (by linarith [hlam.1]) hsub_lam
        (hz_spec hlam).1 (fun _ ht' _ hs' ↦ ⟨hsub_lam ht', hsub_lam hs',
          ((hz_spec hlam).2.1 _ hs').trans hρ_le⟩) (right_mem_Icc.mpr (by linarith [hlam.1]))
      have hi2 := hVol_star.1.intervalIntegrable_comp (by linarith [hlam.1]) hsub_lam
        (hx_cont.mono hsub_lam)
        (fun _ ht' _ hs' ↦ ⟨hsub_lam ht', hsub_lam hs', by simp [hr_pos.le]⟩)
        (right_mem_Icc.mpr (by linarith [hlam.1]))
      rw [intervalIntegral.integral_sub hi1 hi2, ← hx_int_sub hsub_lam (by linarith [hlam.1]),
        (hz_spec hlam).2.2 τ (right_mem_Icc.mpr (by linarith [hlam.1]))]
      congr 1; abel
    -- Uniform variational quotient `(Φ (z_fam lam τ) - Φ (x_star τ)) / lam → yC`
    -- in `C([τ, t₁], E)`.
    have hΦ_quot : Tendsto (fun lam : ℝ ↦ lam⁻¹ • (Φ (z_fam lam τ) - Φ (x_star τ)))
        (𝓝[>] 0) (𝓝 yC) := by
      have hlin_part : Tendsto
          (fun lam : ℝ ↦ fderiv ℝ Φ (x_star τ) (lam⁻¹ • (z_fam lam τ - x_star τ)))
          (𝓝[>] 0) (𝓝 yC) :=
        ((fderiv ℝ Φ (x_star τ)).continuous.tendsto v_jump).comp hjump_tendsto
      have hrem_part : Tendsto
          (fun lam : ℝ ↦ lam⁻¹ • (Φ (z_fam lam τ) - Φ (x_star τ) -
            fderiv ℝ Φ (x_star τ) (z_fam lam τ - x_star τ))) (𝓝[>] 0) (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have ho := (hasFDerivAt_iff_isLittleO.mp hΦ_diff.hasFDerivAt).def
          (show 0 < ε / (2 * K_lip) by positivity)
        rw [Metric.eventually_nhds_iff] at ho
        obtain ⟨δ_o, hδ_o, ho_bd⟩ := ho
        let δ_r : ℝ := min lam_max (δ_o / (2 * K_lip))
        filter_upwards [Ioo_mem_nhdsGT (show 0 < δ_r from lt_min hlam_max_pos (by positivity))]
          with lam hlam
        have hlam_Ioo : lam ∈ Ioo 0 lam_max := ⟨hlam.1, hlam.2.trans_le (min_le_left _ _)⟩
        have hdist_z : dist (z_fam lam τ) (x_star τ) < δ_o := by
          rw [dist_eq_norm]
          have h1 : lam < δ_o / (2 * K_lip) := hlam.2.trans_le (min_le_right _ _)
          calc ‖z_fam lam τ - x_star τ‖
              ≤ K_lip * lam := (hz_spec hlam_Ioo).2.1 τ (right_mem_Icc.mpr (by linarith [hlam.1]))
            _ < K_lip * (δ_o / (2 * K_lip)) := mul_lt_mul_of_pos_left h1 hK_pos
            _ = δ_o / 2 := by field_simp
            _ < δ_o := half_lt_self hδ_o
        have hrem_le := ho_bd hdist_z
        rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam.1)]
        have hz_le : ‖z_fam lam τ - x_star τ‖ ≤ K_lip * lam :=
          (hz_spec hlam_Ioo).2.1 τ (right_mem_Icc.mpr (by linarith [hlam.1]))
        calc lam⁻¹ * ‖Φ (z_fam lam τ) - Φ (x_star τ) -
              fderiv ℝ Φ (x_star τ) (z_fam lam τ - x_star τ)‖
            ≤ lam⁻¹ * ((ε / (2 * K_lip)) * (K_lip * lam)) :=
              mul_le_mul_of_nonneg_left
                (hrem_le.trans (mul_le_mul_of_nonneg_left hz_le (by positivity)))
                (inv_nonneg.mpr hlam.1.le)
          _ = ε / 2 := by
              have : K_lip ≠ 0 := hK_pos.ne'
              have : lam ≠ 0 := hlam.1.ne'
              field_simp
          _ < ε := half_lt_self hε
      simpa only [add_zero] using (hlin_part.add hrem_part).congr' (by
        filter_upwards [self_mem_nhdsWithin] with lam (_ : 0 < lam)
        rw [map_smul, smul_sub, add_sub_cancel])
    -- Spliced needle state, control, and partition family for `lam ∈ (0, lam_max)`.
    let x_tail : ℝ → ℝ → E := fun lam t ↦ Set.IccExtend hτ.1.2.le (Φ (z_fam lam τ)) t
    let x_lam : ℝ → ℝ → E := fun lam t ↦
      if t < τ - lam then x_star t else if t < τ then z_fam lam t else x_tail lam t
    let u_lam : ℝ → ∀ s : Fin k, ℝ → X s := fun lam ↦
      Function.update u_star s₀
        (fun t ↦ if t < τ - lam then u_star s₀ t else if t < τ then v₀ else u_star s₀ t)
    have hx_lam_props : ∀ {lam : ℝ}, lam ∈ Ioo 0 lam_max →
        ContinuousOn (x_lam lam) (Icc P.t₀ P.t₁) ∧
        (∀ t ∈ Icc P.t₀ P.t₁, ‖x_lam lam t - x_star t‖ < r_tube) := by
      intro lam hlam
      have hlam_c₀ : lam < τ - c₀ :=
        hlam.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have htail_cont : ContinuousOn (x_tail lam) (Icc τ P.t₁) :=
        (ContinuousMap.IccExtend hτ.1.2.le (Φ (z_fam lam τ))).continuous.continuousOn
      have hglue_τ : z_fam lam τ = x_tail lam τ := by
        dsimp only [x_tail]
        rw [Set.IccExtend_of_mem hτ.1.2.le _ (left_mem_Icc.mpr hτ.1.2.le),
          hΦ_sol _ (hz_ball_Φ hlam) ⟨τ, left_mem_Icc.mpr hτ.1.2.le⟩,
          intervalIntegral.integral_same, add_zero]
      have hcont_right : ContinuousOn (fun t ↦ if t < τ then z_fam lam t else x_tail lam t)
          (Icc (τ - lam) P.t₁) :=
        continuousOn_two_pieces (by linarith [hlam.1]) hτ.1.2.le (hz_spec hlam).1 htail_cont
          hglue_τ
      have hglue_left : x_star (τ - lam) =
          (if τ - lam < τ then z_fam lam (τ - lam) else x_tail lam (τ - lam)) := by
        rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot (by linarith [hlam.1])).elim,
          (hz_spec hlam).2.2 (τ - lam) (left_mem_Icc.mpr (by linarith [hlam.1])),
          intervalIntegral.integral_same, add_zero]
      refine ⟨continuousOn_two_pieces (by linarith) (by linarith [hlam.1, hτ.1.2])
        (hx_cont.mono (Icc_subset_Icc le_rfl (by linarith [hlam.1, hτ.1.2]))) hcont_right
        hglue_left, fun t ht_mem ↦ ?_⟩
      dsimp only [x_lam]
      split_ifs with h1 h2
      · simp [hr_pos]
      · exact ((hz_spec hlam).2.1 t ⟨not_lt.mp h1, h2.le⟩).trans_lt
          ((hK_le_r hlam).trans (half_lt_self hr_pos))
      · dsimp only [x_tail]
        rw [Set.IccExtend_of_mem hτ.1.2.le _ ⟨not_lt.mp h2, ht_mem.2⟩]
        exact mem_volterraOpenTube_iff.mp (hΦ_tube _ (hz_ball_Φ hlam))
          ⟨t, ⟨not_lt.mp h2, ht_mem.2⟩⟩
    -- Objective difference quotient on `[τ - lam, τ]` and `[τ, P.t₁]`.
    have hf_needle_tendsto : Tendsto (fun lam : ℝ ↦
        lam⁻¹ * ∫ s in (τ - lam)..τ,
          (P.f s₀ s (z_fam lam s) v₀ -
            partitionCompose A_star P.f s (x_star s) (fun j ↦ u_star j s)))
        (𝓝[>] 0)
        (𝓝 (P.f s₀ τ (x_star τ) v₀ -
          partitionCompose A_star P.f τ (x_star τ) (fun j ↦ u_star j τ))) := by
      simpa only [smul_eq_mul] using needle_avg_tendsto
        (G₁ := fun s x ↦ P.f s₀ s x v₀)
        (G₂ := fun s ↦ partitionCompose A_star P.f s (x_star s) (fun j ↦ u_star j s))
        (G₂_loc := fun s ↦ P.f j₀ s (x_star s) (u_star j₀ s))
        hc₀_ge hc₀_lt hτ_Icc.2 hτ.1 hlam_max_pos hγ hK_pos hx_cont
        (fun _ hlam s hs ↦ (hz_spec hlam).2.1 s hs)
        (by
          have hproj : Continuous (fun q : ℝ × E ↦ (q.1, q.2, v₀)) := by fun_prop
          exact ContinuousWithinAt.comp (f := fun q : ℝ × E ↦ (q.1, q.2, v₀))
            (g := fun r : ℝ × E × X s₀ ↦ P.f s₀ r.1 r.2.1 r.2.2)
            ((hreg s₀).1 (τ, x_star τ, v₀) ⟨hτ_Icc, hx_zero τ hτ_Icc⟩)
            hproj.continuousWithinAt fun _ hq ↦ ⟨hq.1, hq.2⟩)
        (by
          have hcw : ContinuousWithinAt (fun s ↦ (s, x_star s, u_star j₀ s))
              (Icc P.t₀ P.t₁) τ :=
            continuousWithinAt_id.prodMk ((hx_cont τ hτ_Icc).prodMk hu_cont_τ.continuousWithinAt)
          exact (ContinuousWithinAt.comp (f := fun s ↦ (s, x_star s, u_star j₀ s))
            (g := fun r : ℝ × E × X j₀ ↦ P.f j₀ r.1 r.2.1 r.2.2)
            ((hreg j₀).1 (τ, x_star τ, u_star j₀ τ) ⟨hτ_Icc, hx_zero τ hτ_Icc⟩)
            hcw fun s hs ↦ ⟨hs, hx_zero s hs⟩).continuousAt (Icc_mem_nhds hτ.1.1 hτ.1.2))
        (fun s hs ↦ partitionCompose_apply_of_mem A_star P.f
          (hIoo_j₀ ⟨hs.1, hs.2.trans_lt hd₀_gt⟩))
        (fun lam hlam hlam_c₀ hK_γ ↦ by
          have hsub_lam : Icc (τ - lam) τ ⊆ Icc P.t₀ P.t₁ :=
            Icc_subset_Icc (by linarith [hlam.1]) hτ_Icc.2
          have hcont_f : ContinuousOn (fun s ↦ P.f s₀ s (z_fam lam s) v₀) (Icc (τ - lam) τ) :=
            (hreg s₀).1.comp (continuousOn_id.prodMk
              ((hz_spec hlam).1.prodMk continuousOn_const))
              fun s hs ↦ ⟨hsub_lam hs, ((hz_spec hlam).2.1 s hs).trans_lt
                (hK_γ.trans (half_lt_self hγ))⟩
          exact hcont_f.intervalIntegrable_of_Icc (by linarith [hlam.1]))
        (fun lam hlam hlam_c₀ ↦ (hf_star_pc.intervalIntegrable ht.le).mono_set
          (uIcc_subset_uIcc
            (uIcc_of_le ht.le ▸ ⟨by linarith [hlam.1], (by linarith [hlam.1] : τ - lam ≤ τ).trans
              hτ_Icc.2⟩)
            (uIcc_of_le ht.le ▸ hτ_Icc)))
    have hf_tail_tendsto : Tendsto (fun lam : ℝ ↦
        lam⁻¹ * ∫ t in τ..P.t₁,
          (partitionCompose A_star P.f t (x_tail lam t) (fun j ↦ u_star j t) -
            partitionCompose A_star P.f t (x_star t) (fun j ↦ u_star j t)))
        (𝓝[>] 0)
        (𝓝 (∫ t in τ..P.t₁,
          partitionComposeDeriv A_star P.f t (x_star t) (fun j ↦ u_star j t) (y t))) := by
      have hy_f_int : IntervalIntegrable
          (fun t ↦ partitionComposeDeriv A_star P.f t (x_star t) (fun j ↦ u_star j t) (y t))
          volume τ P.t₁ := by
        have hFx_pc : IsPiecewiseContinuousOn
            (fun t ↦ partitionComposeDeriv A_star P.f t (x_star t) (fun s ↦ u_star s t))
            P.t₀ P.t₁ :=
          partitionCompose_isPiecewiseContinuousOn ht A_star
            (fun s r w v ↦ fderiv ℝ (fun z ↦ P.f s r z v) w) x_star u_star fun s ↦
            isPiecewiseContinuousOn_comp_tube
              (G := fun r w v ↦ fderiv ℝ (fun z ↦ P.f s r z v) w)
              hx_cont hx_zero (hu_adm s).1 (hreg s).2.2.2.1
        exact ((hFx_pc.clm_apply
          (isPiecewiseContinuousOn_of_continuousOn hy_cont_all.continuousOn)).intervalIntegrable
          ht.le).mono_set (uIcc_subset_uIcc (uIcc_of_le ht.le ▸ hτ_Icc)
            (uIcc_of_le ht.le ▸ right_mem_Icc.mpr ht.le))
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hlen_pos : 0 < P.t₁ - τ := sub_pos.mpr hτ.1.2
      let ε_u : ℝ := ε / (4 * (P.t₁ - τ) * (‖yC‖ + 1))
      obtain ⟨δ_u, hδ_u, hunif_f⟩ := hFx_unif ε_u (by positivity)
      have hz_lim : Tendsto (fun lam ↦ z_fam lam τ) (𝓝[>] 0) (𝓝 (x_star τ)) := by
        rw [Metric.tendsto_nhds]
        intro η hη
        let δ_η : ℝ := min lam_max (η / (2 * K_lip))
        filter_upwards [Ioo_mem_nhdsGT (show 0 < δ_η from lt_min hlam_max_pos (by positivity))]
          with lam hlam
        have hlam_Ioo : lam ∈ Ioo 0 lam_max := ⟨hlam.1, hlam.2.trans_le (min_le_left _ _)⟩
        have h1 : lam < η / (2 * K_lip) := hlam.2.trans_le (min_le_right _ _)
        rw [dist_eq_norm]
        calc ‖z_fam lam τ - x_star τ‖
            ≤ K_lip * lam := (hz_spec hlam_Ioo).2.1 τ (right_mem_Icc.mpr (by linarith [hlam.1]))
          _ < K_lip * (η / (2 * K_lip)) := mul_lt_mul_of_pos_left h1 hK_pos
          _ = η / 2 := by field_simp
          _ < η := half_lt_self hη
      have hev₁ := (Metric.tendsto_nhds.mp (hΦ_diff.continuousAt.tendsto.comp hz_lim)) δ_u hδ_u
      have hev₂ := (Metric.tendsto_nhds.mp hΦ_quot)
        (min 1 (ε / (4 * (P.t₁ - τ) * M_f))) (lt_min zero_lt_one (by positivity))
      filter_upwards [Ioo_mem_nhdsGT hlam_max_pos, hev₁, hev₂] with lam hlam hdist_Φ hdist_q
      have hlam_pos : 0 < lam := hlam.1
      have hf_xlam_pc : IsPiecewiseContinuousOn
          (fun t ↦ partitionCompose A_star P.f t (x_lam lam t) (fun j ↦ u_star j t))
          P.t₀ P.t₁ :=
        partitionCompose_isPiecewiseContinuousOn ht A_star P.f (x_lam lam) u_star fun s ↦
          isPiecewiseContinuousOn_comp_tube (G := P.f s) (hx_lam_props hlam).1
            (fun t ht' ↦ ((hx_lam_props hlam).2 t ht').trans hr_lt_γ)
            (hu_adm s).1 (hreg s).1
      have htail_int : IntervalIntegrable
          (fun t ↦ partitionCompose A_star P.f t (x_tail lam t) (fun j ↦ u_star j t))
          volume τ P.t₁ := by
        refine ((hf_xlam_pc.intervalIntegrable ht.le).mono_set
          (uIcc_subset_uIcc (uIcc_of_le ht.le ▸ hτ_Icc)
            (uIcc_of_le ht.le ▸ right_mem_Icc.mpr ht.le))).congr_uIoo fun t ht' ↦ ?_
        rw [uIoo_of_le hτ.1.2.le] at ht'
        dsimp only [x_lam]
        rw [ite_eq_right_iff.mpr fun hnot ↦ (not_lt_of_gt (by linarith [ht'.1]) hnot).elim,
          ite_eq_right_iff.mpr fun hnot ↦ (not_lt_of_gt ht'.1 hnot).elim]
      have hstar_int_τ : IntervalIntegrable
          (fun t ↦ partitionCompose A_star P.f t (x_star t) (fun j ↦ u_star j t))
          volume τ P.t₁ :=
        (hf_star_pc.intervalIntegrable ht.le).mono_set
          (uIcc_subset_uIcc (uIcc_of_le ht.le ▸ hτ_Icc)
            (uIcc_of_le ht.le ▸ right_mem_Icc.mpr ht.le))
      let qC : C(Icc τ P.t₁, E) := lam⁻¹ • (Φ (z_fam lam τ) - Φ (x_star τ))
      have hq_norm : ‖qC‖ ≤ ‖yC‖ + 1 := by
        have h1 : ‖qC - yC‖ < 1 := by
          simpa [dist_eq_norm] using hdist_q.trans_le (min_le_left _ _)
        linarith [norm_sub_norm_le qC yC]
      rw [dist_eq_norm, show lam⁻¹ * ∫ t in τ..P.t₁,
          (partitionCompose A_star P.f t (x_tail lam t) (fun j ↦ u_star j t) -
            partitionCompose A_star P.f t (x_star t) (fun j ↦ u_star j t)) =
          ∫ t in τ..P.t₁,
            lam⁻¹ * (partitionCompose A_star P.f t (x_tail lam t) (fun j ↦ u_star j t) -
              partitionCompose A_star P.f t (x_star t) (fun j ↦ u_star j t)) by
            rw [← intervalIntegral.integral_const_mul],
        ← intervalIntegral.integral_sub ((htail_int.sub hstar_int_τ).const_mul lam⁻¹) hy_f_int]
      have hint_le : ‖∫ t in τ..P.t₁,
          (lam⁻¹ * (partitionCompose A_star P.f t (x_tail lam t) (fun j ↦ u_star j t) -
              partitionCompose A_star P.f t (x_star t) (fun j ↦ u_star j t)) -
            partitionComposeDeriv A_star P.f t (x_star t) (fun j ↦ u_star j t) (y t))‖ ≤
          (ε / 2) := by
        have hbd : ∀ t ∈ uIoc τ P.t₁,
            ‖lam⁻¹ * (partitionCompose A_star P.f t (x_tail lam t) (fun j ↦ u_star j t) -
                partitionCompose A_star P.f t (x_star t) (fun j ↦ u_star j t)) -
              partitionComposeDeriv A_star P.f t (x_star t) (fun j ↦ u_star j t) (y t)‖ ≤
              ε / (2 * (P.t₁ - τ)) := by
          intro t ht'
          rw [uIoc_of_le hτ.1.2.le] at ht'
          have ht_τ : t ∈ Icc τ P.t₁ := ⟨ht'.1.le, ht'.2⟩
          have ht_full : t ∈ Icc P.t₀ P.t₁ := hsub_τ ht_τ
          let F_t : E → ℝ := fun w ↦ partitionCompose A_star P.f t w (fun j ↦ u_star j t)
          let DF_t : E → (E →L[ℝ] ℝ) := fun w ↦
            partitionComposeDeriv A_star P.f t w (fun j ↦ u_star j t)
          let φ_t : E →L[ℝ] ℝ := DF_t (x_star t)
          let xt : E := x_tail lam t
          have hxt_tube : ‖xt - x_star t‖ < r_tube := by
            dsimp only [xt, x_tail]
            rw [Set.IccExtend_of_mem hτ.1.2.le _ ht_τ]
            exact mem_volterraOpenTube_iff.mp (hΦ_tube _ (hz_ball_Φ hlam)) ⟨t, ht_τ⟩
          have hxt_δu : ‖xt - x_star t‖ < δ_u := by
            dsimp only [xt, x_tail]
            rw [Set.IccExtend_of_mem hτ.1.2.le _ ht_τ, ← hΦ₀ ⟨t, ht_τ⟩]
            exact (ContinuousMap.norm_coe_le_norm (Φ (z_fam lam τ) - Φ (x_star τ))
              ⟨t, ht_τ⟩).trans_lt (by simpa [dist_eq_norm] using hdist_Φ)
          have hseg_mv : ‖F_t xt - F_t (x_star t) - φ_t (xt - x_star t)‖ ≤
              ε_u * ‖xt - x_star t‖ := by
            let B : Set E := Metric.closedBall (x_star t) ‖xt - x_star t‖
            have hw_norm : ∀ {w : E}, w ∈ B → ‖w - x_star t‖ ≤ ‖xt - x_star t‖ := by
              intro w hw; simpa [B, Metric.mem_closedBall, dist_eq_norm] using hw
            refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
              (f := F_t) (f' := DF_t) (φ := φ_t) (C := ε_u) (s := B)
              (fun w hw ↦ (hasFDerivAt_partitionCompose A_star P.f ht_full fun j ↦
                ((hreg j).2.2.1 t ht_full w ((hw_norm hw).trans_lt
                  (hxt_tube.trans hr_lt_γ)) (u_star j t)).1).hasFDerivWithinAt)
              (fun w hw ↦ (hunif_f t ht_full w
                ((hw_norm hw).trans hxt_tube.le)
                ((hw_norm hw).trans_lt hxt_δu)).le)
              (convex_closedBall _ _)
              (Metric.mem_closedBall_self (norm_nonneg _))
              (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]))
          have hq_eq : lam⁻¹ • (xt - x_star t) = qC ⟨t, ht_τ⟩ := by
            dsimp only [qC, xt, x_tail]
            rw [Set.IccExtend_of_mem hτ.1.2.le _ ht_τ, ← hΦ₀ ⟨t, ht_τ⟩]
            rfl
          have hrew : lam⁻¹ * (F_t xt - F_t (x_star t)) - φ_t (y t) =
              lam⁻¹ * (F_t xt - F_t (x_star t) - φ_t (xt - x_star t)) +
                φ_t (qC ⟨t, ht_τ⟩ - yC ⟨t, ht_τ⟩) := by
            rw [hy_eq_yC ht_τ, ← hq_eq, map_sub φ_t (lam⁻¹ • (xt - x_star t)), map_smul,
              smul_eq_mul]
            ring
          rw [show partitionCompose A_star P.f t (x_tail lam t) (fun j ↦ u_star j t) = F_t xt
              from rfl,
            show partitionCompose A_star P.f t (x_star t) (fun j ↦ u_star j t) = F_t (x_star t)
              from rfl,
            show partitionComposeDeriv A_star P.f t (x_star t) (fun j ↦ u_star j t) (y t) =
              φ_t (y t) from rfl,
            hrew]
          have hterm1 : ‖lam⁻¹ * (F_t xt - F_t (x_star t) - φ_t (xt - x_star t))‖ ≤
              ε / (4 * (P.t₁ - τ)) := by
            rw [norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam_pos)]
            have hq_bd : lam⁻¹ * ‖xt - x_star t‖ ≤ ‖yC‖ + 1 := by
              rw [← abs_of_pos (inv_pos.mpr hlam_pos), ← Real.norm_eq_abs, ← norm_smul, hq_eq]
              exact (ContinuousMap.norm_coe_le_norm qC ⟨t, ht_τ⟩).trans hq_norm
            calc lam⁻¹ * ‖F_t xt - F_t (x_star t) - φ_t (xt - x_star t)‖
                ≤ lam⁻¹ * (ε_u * ‖xt - x_star t‖) :=
                  mul_le_mul_of_nonneg_left hseg_mv (inv_nonneg.mpr hlam_pos.le)
              _ = ε_u * (lam⁻¹ * ‖xt - x_star t‖) := by ring
              _ ≤ ε_u * (‖yC‖ + 1) := mul_le_mul_of_nonneg_left hq_bd (by positivity)
              _ = ε / (4 * (P.t₁ - τ)) := by
                  dsimp only [ε_u]
                  have : P.t₁ - τ ≠ 0 := hlen_pos.ne'
                  have : ‖yC‖ + 1 ≠ 0 := by positivity
                  field_simp
          have hterm2 : ‖φ_t (qC ⟨t, ht_τ⟩ - yC ⟨t, ht_τ⟩)‖ ≤ ε / (4 * (P.t₁ - τ)) := by
            have hφ_bd : ‖φ_t‖ ≤ M_f := hFx_bd t ht_full (x_star t) (by simp [hr_pos.le])
            have hqy_bd : ‖qC ⟨t, ht_τ⟩ - yC ⟨t, ht_τ⟩‖ ≤ ε / (4 * (P.t₁ - τ) * M_f) :=
              (ContinuousMap.norm_coe_le_norm (qC - yC) ⟨t, ht_τ⟩).trans
                (by simpa [dist_eq_norm] using (hdist_q.le.trans (min_le_right _ _)))
            calc ‖φ_t (qC ⟨t, ht_τ⟩ - yC ⟨t, ht_τ⟩)‖
                ≤ ‖φ_t‖ * ‖qC ⟨t, ht_τ⟩ - yC ⟨t, ht_τ⟩‖ := φ_t.le_opNorm _
              _ ≤ M_f * (ε / (4 * (P.t₁ - τ) * M_f)) :=
                  mul_le_mul hφ_bd hqy_bd (norm_nonneg _) hMf_pos.le
              _ = ε / (4 * (P.t₁ - τ)) := by
                  have : P.t₁ - τ ≠ 0 := hlen_pos.ne'
                  have : M_f ≠ 0 := hMf_pos.ne'
                  field_simp
          calc ‖lam⁻¹ * (F_t xt - F_t (x_star t) - φ_t (xt - x_star t)) +
                φ_t (qC ⟨t, ht_τ⟩ - yC ⟨t, ht_τ⟩)‖
              ≤ ‖lam⁻¹ * (F_t xt - F_t (x_star t) - φ_t (xt - x_star t))‖ +
                ‖φ_t (qC ⟨t, ht_τ⟩ - yC ⟨t, ht_τ⟩)‖ := norm_add_le _ _
            _ ≤ ε / (4 * (P.t₁ - τ)) + ε / (4 * (P.t₁ - τ)) := add_le_add hterm1 hterm2
            _ = ε / (2 * (P.t₁ - τ)) := by
                have : P.t₁ - τ ≠ 0 := hlen_pos.ne'
                field_simp; norm_num
        calc ‖∫ t in τ..P.t₁,
              (lam⁻¹ * (partitionCompose A_star P.f t (x_tail lam t) (fun j ↦ u_star j t) -
                  partitionCompose A_star P.f t (x_star t) (fun j ↦ u_star j t)) -
                partitionComposeDeriv A_star P.f t (x_star t) (fun j ↦ u_star j t) (y t))‖
            ≤ (ε / (2 * (P.t₁ - τ))) * |P.t₁ - τ| :=
              intervalIntegral.norm_integral_le_of_norm_le_const hbd
          _ = ε / 2 := by
              rw [abs_of_pos hlen_pos]
              have : P.t₁ - τ ≠ 0 := hlen_pos.ne'
              field_simp
      exact hint_le.trans_lt (half_lt_self hε)
    -- Admissibility of `(x_lam lam, u_lam lam, A_lam)` and passing the objective quotient to `0⁺`.
    let A_lam_of : ∀ lam : ℝ, lam ∈ Ioo 0 lam_max → PartitionK k (Icc P.t₀ P.t₁) :=
      fun lam hlam ↦ A_star.needleSwitch s₀ (τ - lam) τ (by linarith [hlam.1])
        (Ico_subset_Icc_self.trans (Icc_subset_Icc
          (by linarith [hlam.1, hlam.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))])
          hτ_Icc.2))
        (fun j ↦ hrem_A (τ - lam) j)
    have hobj_ge : ∀ {lam : ℝ} (hlam : lam ∈ Ioo 0 lam_max),
        0 ≤ lam⁻¹ * (P.objective (x_lam lam) (u_lam lam) (A_lam_of lam hlam) -
          P.objective x_star u_star A_star) := by
      intro lam hlam
      have hlam_pos : 0 < lam := hlam.1
      have hlam_c₀ : lam < τ - c₀ :=
        hlam.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hsub_lam : Icc (τ - lam) τ ⊆ Icc P.t₀ P.t₁ :=
        Icc_subset_Icc (by linarith) hτ_Icc.2
      let A_lam := A_lam_of lam hlam
      let rhs_lam : ℝ → E := fun t ↦
        partitionCompose A_lam P.φ t (x_lam lam t) (fun j ↦ u_lam lam j t)
      have hu_lam_adm : ∀ s : Fin k, IsPiecewiseContinuousOn (u_lam lam s) P.t₀ P.t₁ ∧
          MapsTo (u_lam lam s) (Icc P.t₀ P.t₁) (P.U s) := by
        intro s
        by_cases hs : s = s₀
        · subst hs
          have hpiece : IsPiecewiseContinuousOn (u_lam lam s) P.t₀ P.t₁ :=
            ((hu_adm s).1.piecewise_lt (s := τ - lam)
              ((isPiecewiseContinuousOn_of_continuousOn continuousOn_const).piecewise_lt (s := τ)
                (hu_adm s).1 hτ.1) ⟨by linarith, by linarith⟩).congr
              fun t _ ↦ by dsimp only [u_lam]; rw [Function.update_self]
          refine ⟨hpiece, fun t ht_mem ↦ ?_⟩
          dsimp only [u_lam]; rw [Function.update_self]
          split_ifs
          · exact (hu_adm s).2 ht_mem
          · exact hv₀
          · exact (hu_adm s).2 ht_mem
        · refine ⟨(hu_adm s).1.congr fun t _ ↦ by dsimp only [u_lam]; rw [Function.update_of_ne hs],
            fun t ht_mem ↦ ?_⟩
          dsimp only [u_lam]; rw [Function.update_of_ne hs]; exact (hu_adm s).2 ht_mem
      have hrhs_pc : IsPiecewiseContinuousOn rhs_lam P.t₀ P.t₁ :=
        partitionCompose_isPiecewiseContinuousOn ht A_lam P.φ (x_lam lam) (u_lam lam) fun s ↦
          isPiecewiseContinuousOn_comp_tube (G := P.φ s) (hx_lam_props hlam).1
            (fun t ht' ↦ ((hx_lam_props hlam).2 t ht').trans hr_lt_γ)
            (hu_lam_adm s).1 (hreg s).2.1
      have hcongr_left : ∀ s ∈ Ico P.t₀ (τ - lam),
          rhs_lam s = partitionCompose A_star P.φ s (x_star s) (fun j ↦ u_star j s) := by
        intro s hs
        have hs_not : s ∉ Ico (τ - lam) τ := fun hm ↦ (not_le_of_gt hs.2) hm.1
        dsimp only [rhs_lam, A_lam, A_lam_of]
        rw [partitionCompose_needleSwitch_of_notMem_Ico _ _ _ _ _ _ hs_not]
        obtain ⟨j, hj, _⟩ := A_star.existsUnique_mem ⟨hs.1, hs.2.le.trans (by linarith)⟩
        rw [partitionCompose_apply_of_mem A_star P.φ hj,
          partitionCompose_apply_of_mem A_star P.φ hj]
        have hx_eq : x_lam lam s = x_star s := by dsimp only [x_lam]; simp [hs.2]
        have hu_eq : u_lam lam j s = u_star j s := by
          dsimp only [u_lam]
          by_cases hjs : j = s₀
          · subst hjs; simp [hs.2]
          · simp [Function.update_of_ne hjs]
        rw [hx_eq, hu_eq]
      have hcongr_mid : ∀ s ∈ Ico (τ - lam) τ, rhs_lam s = P.φ s₀ s (z_fam lam s) v₀ := by
        intro s hs
        dsimp only [rhs_lam, A_lam, A_lam_of]
        rw [partitionCompose_needleSwitch_of_mem_Ico _ _ _ _ _ _ hs]
        have hx_eq : x_lam lam s = z_fam lam s := by
          dsimp only [x_lam]; simp [not_lt_of_ge hs.1, hs.2]
        have hu_eq : u_lam lam s₀ s = v₀ := by
          dsimp only [u_lam]; rw [Function.update_self]; simp [not_lt_of_ge hs.1, hs.2]
        rw [hx_eq, hu_eq]
      have hcongr_right : ∀ s ∈ Icc τ P.t₁,
          rhs_lam s = partitionCompose A_star P.φ s (x_tail lam s) (fun j ↦ u_star j s) := by
        intro s hs
        have hs_not : s ∉ Ico (τ - lam) τ := fun hm ↦ (not_lt_of_ge hs.1) hm.2
        dsimp only [rhs_lam, A_lam, A_lam_of]
        rw [partitionCompose_needleSwitch_of_notMem_Ico _ _ _ _ _ _ hs_not]
        obtain ⟨j, hj, _⟩ := A_star.existsUnique_mem (hsub_τ hs)
        rw [partitionCompose_apply_of_mem A_star P.φ hj,
          partitionCompose_apply_of_mem A_star P.φ hj]
        have hs_not1 : ¬s < τ - lam := not_lt_of_ge ((sub_le_self τ hlam_pos.le).trans hs.1)
        have hs_not2 : ¬s < τ := not_lt_of_ge hs.1
        have hx_eq : x_lam lam s = x_tail lam s := by
          dsimp only [x_lam]
          rw [ite_eq_right_iff.mpr fun h ↦ (hs_not1 h).elim,
            ite_eq_right_iff.mpr fun h ↦ (hs_not2 h).elim]
        have hu_eq : u_lam lam j s = u_star j s := by
          dsimp only [u_lam]
          by_cases hjs : j = s₀
          · subst hjs
            rw [Function.update_self, ite_eq_right_iff.mpr fun h ↦ (hs_not1 h).elim,
              ite_eq_right_iff.mpr fun h ↦ (hs_not2 h).elim]
          · simp [Function.update_of_ne hjs]
        rw [hx_eq, hu_eq]
      have hx_lam_int : ∀ t ∈ Icc P.t₀ P.t₁, x_lam lam t = P.x₀ + ∫ s in P.t₀..t, rhs_lam s := by
        intro t ht_mem
        rcases lt_or_ge t (τ - lam) with h1 | h1
        · have hceq : EqOn rhs_lam
              (fun s ↦ partitionCompose A_star P.φ s (x_star s) (fun j ↦ u_star j s))
              (uIoo P.t₀ t) := fun s hs ↦ by
            rw [uIoo_of_le ht_mem.1] at hs
            exact hcongr_left s ⟨hs.1.le, hs.2.trans h1⟩
          rw [intervalIntegral.integral_congr_uIoo hceq,
            ← hx_int_sub (Icc_subset_Icc le_rfl ht_mem.2) ht_mem.1, hx_t0]
          dsimp only [x_lam]; simp [h1]
        · have hleft_sub : Icc P.t₀ (τ - lam) ⊆ Icc P.t₀ P.t₁ :=
            Icc_subset_Icc le_rfl (by linarith)
          have hint1 : IntervalIntegrable rhs_lam volume P.t₀ (τ - lam) :=
            (hrhs_pc.intervalIntegrable ht.le).mono_set
              (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le ht.le ▸ ⟨by linarith, by linarith⟩))
          have hpart1 : ∫ s in P.t₀..(τ - lam), rhs_lam s = x_star (τ - lam) - P.x₀ := by
            have hceq : EqOn rhs_lam
                (fun s ↦ partitionCompose A_star P.φ s (x_star s) (fun j ↦ u_star j s))
                (uIoo P.t₀ (τ - lam)) := fun s hs ↦ by
              rw [uIoo_of_le (by linarith)] at hs
              exact hcongr_left s ⟨hs.1.le, hs.2⟩
            rw [intervalIntegral.integral_congr_uIoo hceq, ← hx_int_sub hleft_sub (by linarith),
              hx_t0]
          rcases lt_or_ge t τ with h2 | h2
          · have hint2 : IntervalIntegrable rhs_lam volume (τ - lam) t :=
              (hrhs_pc.intervalIntegrable ht.le).mono_set
                (uIcc_subset_uIcc (uIcc_of_le ht.le ▸ ⟨by linarith, by linarith⟩)
                  (uIcc_of_le ht.le ▸ ht_mem))
            have hceq2 : EqOn rhs_lam (fun s ↦ P.φ s₀ s (z_fam lam s) v₀) (uIoo (τ - lam) t) :=
              fun s hs ↦ by
                rw [uIoo_of_le h1] at hs
                exact hcongr_mid s ⟨hs.1.le, hs.2.trans h2⟩
            rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hpart1,
              intervalIntegral.integral_congr_uIoo hceq2]
            have hz_t := (hz_spec hlam).2.2 t ⟨h1, h2.le⟩
            dsimp only [x_lam]
            rw [ite_eq_right_iff.mpr fun h ↦ (not_lt_of_ge h1 h).elim,
              ite_eq_left_iff.mpr fun h ↦ (h h2).elim, hz_t]
            abel
          · have hint2 : IntervalIntegrable rhs_lam volume (τ - lam) τ :=
              (hrhs_pc.intervalIntegrable ht.le).mono_set
                (uIcc_subset_uIcc (uIcc_of_le ht.le ▸ ⟨by linarith, by linarith⟩)
                  (uIcc_of_le ht.le ▸ hτ_Icc))
            have hint3 : IntervalIntegrable rhs_lam volume τ t :=
              (hrhs_pc.intervalIntegrable ht.le).mono_set
                (uIcc_subset_uIcc (uIcc_of_le ht.le ▸ hτ_Icc) (uIcc_of_le ht.le ▸ ht_mem))
            have hceq2 : EqOn rhs_lam (fun s ↦ P.φ s₀ s (z_fam lam s) v₀) (uIoo (τ - lam) τ) :=
              fun s hs ↦ by
                rw [uIoo_of_le (by linarith)] at hs
                exact hcongr_mid s ⟨hs.1.le, hs.2⟩
            have hceq3 : EqOn rhs_lam
                (fun s ↦ partitionCompose A_star P.φ s (x_tail lam s) (fun j ↦ u_star j s))
                (uIoo τ t) := fun s hs ↦ by
              rw [uIoo_of_le h2] at hs
              exact hcongr_right s ⟨hs.1.le, hs.2.le.trans ht_mem.2⟩
            have htail_eq : x_tail lam t = z_fam lam τ +
                ∫ s in τ..t, partitionCompose A_star P.φ s (x_tail lam s) (fun j ↦ u_star j s) := by
              have ht_τ : t ∈ Icc τ P.t₁ := ⟨h2, ht_mem.2⟩
              dsimp only [x_tail]
              rw [Set.IccExtend_of_mem hτ.1.2.le _ ht_τ,
                hΦ_sol _ (hz_ball_Φ hlam) ⟨t, ht_τ⟩]
            rw [← intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3,
              ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hpart1,
              intervalIntegral.integral_congr_uIoo hceq2,
              intervalIntegral.integral_congr_uIoo hceq3]
            have hz_τ := (hz_spec hlam).2.2 τ (right_mem_Icc.mpr (by linarith))
            have ht_not1 : ¬t < τ - lam := not_lt_of_ge ((sub_le_self τ hlam.1.le).trans h2)
            have ht_not2 : ¬t < τ := not_lt_of_ge h2
            dsimp only [x_lam]
            rw [ite_eq_right_iff.mpr fun h ↦ (ht_not1 h).elim,
              ite_eq_right_iff.mpr fun h ↦ (ht_not2 h).elim, htail_eq, hz_τ]
            abel
      let X_int : ℝ → E := fun t ↦ P.x₀ + ∫ s in P.t₀..t, rhs_lam s
      have hX_pc1 : TauCeti.IsPiecewiseC1On X_int P.t₀ P.t₁ :=
        (TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const).add
          (intervalIntegral_isPiecewiseContinuousOn_isPiecewiseC1On hrhs_pc ht.le)
      have hx_lam_pc1 : TauCeti.IsPiecewiseC1On (x_lam lam) P.t₀ P.t₁ :=
        hX_pc1.congr fun t ht' ↦ hx_lam_int t (uIcc_of_le ht.le ▸ ht')
      have hx_lam_adm : P.IsAdmissible (x_lam lam) (u_lam lam) A_lam := by
        rw [MultiprocessProblem.isAdmissible_iff]
        refine ⟨ht, hx_lam_pc1, hu_lam_adm, ?_, fun t ht_mem ↦ ?_⟩
        · rw [hx_lam_int P.t₀ (left_mem_Icc.mpr ht.le), intervalIntegral.integral_same, add_zero]
        · rw [pwDeriv_congr ht hx_lam_int ht_mem]
          exact pwDeriv_const_add_integral_mp hrhs_pc ht P.x₀ ht_mem
      have hopt_lam := hopt (x_lam lam) (u_lam lam) A_lam hx_lam_adm
        (fun t ht' ↦ ((hx_lam_props hlam).2 t ht').trans_le hr_le_ε)
      exact mul_nonneg (inv_nonneg.mpr hlam_pos.le) (sub_nonneg.mpr hopt_lam)
    -- Express objective difference on `[P.t₀, P.t₁]` as the needle + tail integrals.
    have hobj_lim : Tendsto (fun lam : ℝ ↦
        if hlam : lam ∈ Ioo 0 lam_max then
          lam⁻¹ * (P.objective (x_lam lam) (u_lam lam) (A_lam_of lam hlam) -
            P.objective x_star u_star A_star)
        else 0)
        (𝓝[>] 0)
        (𝓝 ((P.f s₀ τ (x_star τ) v₀ -
            partitionCompose A_star P.f τ (x_star τ) (fun j ↦ u_star j τ)) +
          ∫ t in τ..P.t₁,
            partitionComposeDeriv A_star P.f t (x_star t) (fun j ↦ u_star j t) (y t))) := by
      refine (hf_needle_tendsto.add hf_tail_tendsto).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hlam_max_pos] with lam hlam
      split_ifs with hlam'
      swap
      · exact (hlam' hlam).elim
      have hlam_pos : 0 < lam := hlam.1
      have hlam_c₀ : lam < τ - c₀ :=
        hlam.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hsub_lam : Icc (τ - lam) τ ⊆ Icc P.t₀ P.t₁ :=
        Icc_subset_Icc (by linarith) hτ_Icc.2
      let A_lam := A_lam_of lam hlam'
      let f_lam : ℝ → ℝ := fun t ↦ partitionCompose A_lam P.f t (x_lam lam t) (u_lam lam · t)
      let f_ref : ℝ → ℝ := fun t ↦ partitionCompose A_star P.f t (x_star t) (fun j ↦ u_star j t)
      have hu_lam_pc : ∀ s : Fin k, IsPiecewiseContinuousOn (u_lam lam s) P.t₀ P.t₁ := by
        intro s
        by_cases hs : s = s₀
        · subst hs
          exact ((hu_adm s).1.piecewise_lt (s := τ - lam)
            ((isPiecewiseContinuousOn_of_continuousOn continuousOn_const).piecewise_lt (s := τ)
              (hu_adm s).1 hτ.1) ⟨by linarith, by linarith⟩).congr
            fun t _ ↦ by dsimp only [u_lam]; rw [Function.update_self]
        · exact (hu_adm s).1.congr fun t _ ↦ by dsimp only [u_lam]; rw [Function.update_of_ne hs]
      have hflam_pc : IsPiecewiseContinuousOn f_lam P.t₀ P.t₁ :=
        partitionCompose_isPiecewiseContinuousOn ht A_lam P.f (x_lam lam) (u_lam lam) fun s ↦
          isPiecewiseContinuousOn_comp_tube (G := P.f s) (hx_lam_props hlam).1
            (fun t ht' ↦ ((hx_lam_props hlam).2 t ht').trans hr_lt_γ) (hu_lam_pc s) (hreg s).1
      have hflam_int : IntervalIntegrable f_lam volume P.t₀ P.t₁ :=
        hflam_pc.intervalIntegrable ht.le
      have hfref_int : IntervalIntegrable f_ref volume P.t₀ P.t₁ :=
        hf_star_pc.intervalIntegrable ht.le
      have hdiff_int1 : IntervalIntegrable (fun t ↦ f_lam t - f_ref t) volume P.t₀ (τ - lam) :=
        (hflam_int.sub hfref_int).mono_set
          (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le ht.le ▸ ⟨by linarith, by linarith⟩))
      have hdiff_int2 : IntervalIntegrable (fun t ↦ f_lam t - f_ref t) volume (τ - lam) τ :=
        (hflam_int.sub hfref_int).mono_set
          (uIcc_subset_uIcc (uIcc_of_le ht.le ▸ ⟨by linarith, by linarith⟩)
            (uIcc_of_le ht.le ▸ hτ_Icc))
      have hdiff_int3 : IntervalIntegrable (fun t ↦ f_lam t - f_ref t) volume τ P.t₁ :=
        (hflam_int.sub hfref_int).mono_set
          (uIcc_subset_uIcc (uIcc_of_le ht.le ▸ hτ_Icc)
            (uIcc_of_le ht.le ▸ right_mem_Icc.mpr ht.le))
      have hpart1 : ∫ t in P.t₀..(τ - lam), (f_lam t - f_ref t) = 0 := by
        have hceq : EqOn (fun t ↦ f_lam t - f_ref t) (fun _ ↦ 0) (uIoo P.t₀ (τ - lam)) := by
          intro t ht'
          rw [uIoo_of_le (by linarith)] at ht'
          have ht_not : t ∉ Ico (τ - lam) τ := fun hm ↦ (not_le_of_gt ht'.2) hm.1
          dsimp only [f_lam, f_ref, A_lam, A_lam_of]
          rw [partitionCompose_needleSwitch_of_notMem_Ico _ _ _ _ _ _ ht_not]
          obtain ⟨j, hj, _⟩ := A_star.existsUnique_mem ⟨ht'.1.le, ht'.2.le.trans (by linarith)⟩
          rw [partitionCompose_apply_of_mem A_star P.f hj,
            partitionCompose_apply_of_mem A_star P.f hj]
          have hx_eq : x_lam lam t = x_star t := by dsimp only [x_lam]; simp [ht'.2]
          have hu_eq : u_lam lam j t = u_star j t := by
            dsimp only [u_lam]
            by_cases hjs : j = s₀
            · subst hjs; simp [ht'.2]
            · simp [Function.update_of_ne hjs]
          rw [hx_eq, hu_eq, sub_self]
        rw [intervalIntegral.integral_congr_uIoo hceq, intervalIntegral.integral_zero]
      have hpart2 : ∫ t in (τ - lam)..τ, (f_lam t - f_ref t) =
          ∫ t in (τ - lam)..τ,
            (P.f s₀ t (z_fam lam t) v₀ -
              partitionCompose A_star P.f t (x_star t) (fun j ↦ u_star j t)) := by
        refine intervalIntegral.integral_congr_uIoo fun t ht' ↦ ?_
        rw [uIoo_of_le (by linarith [hlam.1])] at ht'
        dsimp only [f_lam, f_ref, A_lam, A_lam_of]
        rw [partitionCompose_needleSwitch_of_mem_Ico _ _ _ _ _ _ ⟨ht'.1.le, ht'.2⟩]
        have hx_eq : x_lam lam t = z_fam lam t := by
          dsimp only [x_lam]; simp [not_lt_of_gt ht'.1, ht'.2]
        have hu_eq : u_lam lam s₀ t = v₀ := by
          dsimp only [u_lam]; rw [Function.update_self]; simp [not_lt_of_gt ht'.1, ht'.2]
        rw [hx_eq, hu_eq]
      have hpart3 : ∫ t in τ..P.t₁, (f_lam t - f_ref t) =
          ∫ t in τ..P.t₁,
            (partitionCompose A_star P.f t (x_tail lam t) (fun j ↦ u_star j t) -
              partitionCompose A_star P.f t (x_star t) (fun j ↦ u_star j t)) := by
        refine intervalIntegral.integral_congr_uIoo fun t ht' ↦ ?_
        rw [uIoo_of_le hτ.1.2.le] at ht'
        have ht_not : t ∉ Ico (τ - lam) τ := fun hm ↦ (not_lt_of_gt ht'.1) hm.2
        dsimp only [f_lam, f_ref, A_lam, A_lam_of]
        rw [partitionCompose_needleSwitch_of_notMem_Ico _ _ _ _ _ _ ht_not]
        obtain ⟨j, hj, _⟩ := A_star.existsUnique_mem ⟨hτ_Icc.1.trans ht'.1.le, ht'.2.le⟩
        have ht_not1 : ¬t < τ - lam := not_lt_of_gt ((sub_lt_self τ hlam.1).trans ht'.1)
        have ht_not2 : ¬t < τ := not_lt_of_gt ht'.1
        have hx_eq : x_lam lam t = x_tail lam t := by
          dsimp only [x_lam]
          rw [ite_eq_right_iff.mpr fun h ↦ (ht_not1 h).elim,
            ite_eq_right_iff.mpr fun h ↦ (ht_not2 h).elim]
        have hu_eq : u_lam lam j t = u_star j t := by
          dsimp only [u_lam]
          by_cases hjs : j = s₀
          · subst hjs
            rw [Function.update_self, ite_eq_right_iff.mpr fun h ↦ (ht_not1 h).elim,
              ite_eq_right_iff.mpr fun h ↦ (ht_not2 h).elim]
          · simp [Function.update_of_ne hjs]
        simp only [partitionCompose_apply_of_mem A_star P.f hj, hx_eq, hu_eq]
      rw [MultiprocessProblem.objective_apply, MultiprocessProblem.objective_apply,
        ← intervalIntegral.integral_sub hflam_int hfref_int,
        ← intervalIntegral.integral_add_adjacent_intervals (hdiff_int1.trans hdiff_int2) hdiff_int3,
        ← intervalIntegral.integral_add_adjacent_intervals hdiff_int1 hdiff_int2,
        hpart1, zero_add, hpart2, hpart3, mul_add]
    have hnonneg : 0 ≤ (P.f s₀ τ (x_star τ) v₀ -
        partitionCompose A_star P.f τ (x_star τ) (fun j ↦ u_star j τ)) +
        ∫ t in τ..P.t₁,
          partitionComposeDeriv A_star P.f t (x_star t) (fun j ↦ u_star j t) (y t) :=
      ge_of_tendsto hobj_lim (by
        filter_upwards [Ioo_mem_nhdsGT hlam_max_pos] with lam hlam
        split_ifs with hlam'
        · exact hobj_ge hlam
        · exact (hlam' hlam).elim)
    rw [multiprocessModePontryagin_apply,
      multiprocessPontryagin_eq_inner_sub P A_star hτ_Icc (x_star τ) (fun j ↦ u_star j τ) (p τ)]
    have hinner_diff : ⟪p τ, P.φ s₀ τ (x_star τ) v₀⟫_ℝ -
        ⟪p τ, partitionCompose A_star P.φ τ (x_star τ) (fun j ↦ u_star j τ)⟫_ℝ = ⟪p τ, v_jump⟫_ℝ :=
      (inner_sub_right (p τ) _ _).symm
    linarith [hduality, hinner_diff, hnonneg]
  -- Step 2: Extend from `(t₀, t₁) \ S_bad` to `[t₀, t₁] \ S_bad` by right/left continuity.
  have hmax_Icc : ∀ t ∈ Icc P.t₀ P.t₁ \ (S_bad : Set ℝ), ∀ s₀ : Fin k, ∀ v₀ ∈ P.U s₀,
      multiprocessModePontryagin P s₀ t (x_star t) v₀ (p t) ≤
        multiprocessPontryagin P A_star t (x_star t) (fun j ↦ u_star j t) (p t) := by
    intro t ht_mem s₀ v₀ hv₀
    rcases ht_mem with ⟨⟨ht0, ht1⟩, ht_not⟩
    rcases ht0.eq_or_lt with rfl | ht_gt
    · -- Left endpoint `t = P.t₀`: pass `r → P.t₀⁺`.
      have h_rhs : ContinuousWithinAt
          (fun r ↦ multiprocessPontryagin P A_star r (x_star r) (fun j ↦ u_star j r) (p r))
          (Icc P.t₀ P.t₁) P.t₀ :=
        hSH_cont P.t₀ ⟨left_mem_Icc.mpr ht.le, fun hm ↦ ht_not (Finset.mem_coe.mpr
          (Finset.mem_union_left _ (Finset.mem_union_right _ hm)))⟩
      have h_lhs : ContinuousWithinAt
          (fun r ↦ multiprocessModePontryagin P s₀ r (x_star r) v₀ (p r)) (Icc P.t₀ P.t₁) P.t₀ := by
        have hφ_cw : ContinuousWithinAt (fun r ↦ P.φ s₀ r (x_star r) v₀) (Icc P.t₀ P.t₁) P.t₀ :=
          ContinuousWithinAt.comp (f := fun r ↦ (r, x_star r, v₀))
            (g := fun q : ℝ × E × X s₀ ↦ P.φ s₀ q.1 q.2.1 q.2.2)
            ((hreg s₀).2.1 _ ⟨left_mem_Icc.mpr ht.le, hx_zero P.t₀ (left_mem_Icc.mpr ht.le)⟩)
            (continuousWithinAt_id.prodMk ((hx_cont P.t₀ (left_mem_Icc.mpr ht.le)).prodMk
              continuousWithinAt_const))
            fun r hr ↦ ⟨hr, hx_zero r hr⟩
        have hf_cw : ContinuousWithinAt (fun r ↦ P.f s₀ r (x_star r) v₀) (Icc P.t₀ P.t₁) P.t₀ :=
          ContinuousWithinAt.comp (f := fun r ↦ (r, x_star r, v₀))
            (g := fun q : ℝ × E × X s₀ ↦ P.f s₀ q.1 q.2.1 q.2.2)
            ((hreg s₀).1 _ ⟨left_mem_Icc.mpr ht.le, hx_zero P.t₀ (left_mem_Icc.mpr ht.le)⟩)
            (continuousWithinAt_id.prodMk ((hx_cont P.t₀ (left_mem_Icc.mpr ht.le)).prodMk
              continuousWithinAt_const))
            fun r hr ↦ ⟨hr, hx_zero r hr⟩
        simp only [multiprocessModePontryagin_apply]
        exact ((hp_cont P.t₀ (left_mem_Icc.mpr ht.le)).inner hφ_cw).sub hf_cw
      have htend_in : Tendsto id (𝓝[Ioo P.t₀ P.t₁] P.t₀) (𝓝[Icc P.t₀ P.t₁] P.t₀) :=
        tendsto_nhdsWithin_mono_left Ioo_subset_Icc_self tendsto_id
      have hne_R : (𝓝[Ioo P.t₀ P.t₁] P.t₀).NeBot := left_nhdsWithin_Ioo_neBot ht
      have hev_le : ∀ᶠ r in 𝓝[Ioo P.t₀ P.t₁] P.t₀,
          multiprocessModePontryagin P s₀ r (x_star r) v₀ (p r) ≤
            multiprocessPontryagin P A_star r (x_star r) (fun j ↦ u_star j r) (p r) := by
        let qR := S_bad.filter (fun x ↦ P.t₀ < x ∧ x < P.t₁)
        have hd_ex : ∃ d, P.t₀ < d ∧ d ≤ P.t₁ ∧ Disjoint (S_bad : Set ℝ) (Ioo P.t₀ d) := by
          by_cases hq : qR.Nonempty
          · have hm := Finset.mem_filter.mp (qR.min'_mem hq)
            exact ⟨qR.min' hq, hm.2.1, hm.2.2.le, Set.disjoint_left.mpr fun x hxS hx ↦
              (qR.min'_le x (Finset.mem_filter.mpr ⟨hxS, hx.1, hx.2.trans hm.2.2⟩)).not_gt hx.2⟩
          · exact ⟨P.t₁, ht, le_rfl, Set.disjoint_left.mpr fun x hxS hx ↦
              hq ⟨x, Finset.mem_filter.mpr ⟨hxS, hx.1, hx.2⟩⟩⟩
        obtain ⟨d, hd_gt, _, hdisj⟩ := hd_ex
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hd_gt), self_mem_nhdsWithin]
          with r hrb hr_Ioo
        have hr_not : r ∉ S_bad := fun hm ↦ Set.disjoint_left.mp hdisj hm ⟨hr_Ioo.1, hrb⟩
        exact hmax_Ioo r ⟨hr_Ioo, hr_not⟩ s₀ v₀ hv₀
      exact le_of_tendsto_of_tendsto (h_lhs.tendsto.comp htend_in) (h_rhs.tendsto.comp htend_in)
        hev_le
    · rcases ht1.eq_or_lt with rfl | ht_lt
      · -- Right endpoint `t = P.t₁`: pass `r → P.t₁⁻`.
        have h_rhs : ContinuousWithinAt
            (fun r ↦ multiprocessPontryagin P A_star r (x_star r) (fun j ↦ u_star j r) (p r))
            (Icc P.t₀ P.t₁) P.t₁ :=
          hSH_cont P.t₁ ⟨right_mem_Icc.mpr ht.le, fun hm ↦ ht_not (Finset.mem_coe.mpr
            (Finset.mem_union_left _ (Finset.mem_union_right _ hm)))⟩
        have h_lhs : ContinuousWithinAt
            (fun r ↦ multiprocessModePontryagin P s₀ r (x_star r) v₀ (p r))
            (Icc P.t₀ P.t₁) P.t₁ := by
          have hφ_cw : ContinuousWithinAt (fun r ↦ P.φ s₀ r (x_star r) v₀) (Icc P.t₀ P.t₁) P.t₁ :=
            ContinuousWithinAt.comp (f := fun r ↦ (r, x_star r, v₀))
              (g := fun q : ℝ × E × X s₀ ↦ P.φ s₀ q.1 q.2.1 q.2.2)
              ((hreg s₀).2.1 _ ⟨right_mem_Icc.mpr ht.le, hx_zero P.t₁ (right_mem_Icc.mpr ht.le)⟩)
              (continuousWithinAt_id.prodMk ((hx_cont P.t₁ (right_mem_Icc.mpr ht.le)).prodMk
                continuousWithinAt_const))
              fun r hr ↦ ⟨hr, hx_zero r hr⟩
          have hf_cw : ContinuousWithinAt (fun r ↦ P.f s₀ r (x_star r) v₀) (Icc P.t₀ P.t₁) P.t₁ :=
            ContinuousWithinAt.comp (f := fun r ↦ (r, x_star r, v₀))
              (g := fun q : ℝ × E × X s₀ ↦ P.f s₀ q.1 q.2.1 q.2.2)
              ((hreg s₀).1 _ ⟨right_mem_Icc.mpr ht.le, hx_zero P.t₁ (right_mem_Icc.mpr ht.le)⟩)
              (continuousWithinAt_id.prodMk ((hx_cont P.t₁ (right_mem_Icc.mpr ht.le)).prodMk
                continuousWithinAt_const))
              fun r hr ↦ ⟨hr, hx_zero r hr⟩
          simp only [multiprocessModePontryagin_apply]
          exact ((hp_cont P.t₁ (right_mem_Icc.mpr ht.le)).inner hφ_cw).sub hf_cw
        have htend_in : Tendsto id (𝓝[Ioo P.t₀ P.t₁] P.t₁) (𝓝[Icc P.t₀ P.t₁] P.t₁) :=
          tendsto_nhdsWithin_mono_left Ioo_subset_Icc_self tendsto_id
        have hne_L : (𝓝[Ioo P.t₀ P.t₁] P.t₁).NeBot := right_nhdsWithin_Ioo_neBot ht
        have hev_le : ∀ᶠ r in 𝓝[Ioo P.t₀ P.t₁] P.t₁,
            multiprocessModePontryagin P s₀ r (x_star r) v₀ (p r) ≤
              multiprocessPontryagin P A_star r (x_star r) (fun j ↦ u_star j r) (p r) := by
          let qL := S_bad.filter (fun x ↦ P.t₀ < x ∧ x < P.t₁)
          have hc_ex : ∃ c, P.t₀ ≤ c ∧ c < P.t₁ ∧ Disjoint (S_bad : Set ℝ) (Ioo c P.t₁) := by
            by_cases hq : qL.Nonempty
            · have hm := Finset.mem_filter.mp (qL.max'_mem hq)
              exact ⟨qL.max' hq, hm.2.1.le, hm.2.2, Set.disjoint_left.mpr fun x hxS hx ↦
                (qL.le_max' x (Finset.mem_filter.mpr ⟨hxS, hm.2.1.trans hx.1, hx.2⟩)).not_gt hx.1⟩
            · exact ⟨P.t₀, le_rfl, ht, Set.disjoint_left.mpr fun x hxS hx ↦
                hq ⟨x, Finset.mem_filter.mpr ⟨hxS, hx.1, hx.2⟩⟩⟩
          obtain ⟨c, _, hc_lt, hdisj⟩ := hc_ex
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hc_lt), self_mem_nhdsWithin]
            with r hrc hr_Ioo
          have hr_not : r ∉ S_bad := fun hm ↦ Set.disjoint_left.mp hdisj hm ⟨hrc, hr_Ioo.2⟩
          exact hmax_Ioo r ⟨hr_Ioo, hr_not⟩ s₀ v₀ hv₀
        exact le_of_tendsto_of_tendsto (h_lhs.tendsto.comp htend_in) (h_rhs.tendsto.comp htend_in)
          hev_le
      · exact hmax_Ioo t ⟨⟨ht_gt, ht_lt⟩, ht_not⟩ s₀ v₀ hv₀
  -- Step 3: Deduce `multiprocessHamiltonian` equality via `IsGreatest.csSup_eq` and `∀ᵐ t`.
  have hmax_full : ∀ t ∈ Icc P.t₀ P.t₁ \ (S_bad : Set ℝ),
      (∀ s : Fin k, ∀ v ∈ P.U s,
        multiprocessModePontryagin P s t (x_star t) v (p t) ≤
          multiprocessPontryagin P A_star t (x_star t) (fun j ↦ u_star j t) (p t)) ∧
      multiprocessPontryagin P A_star t (x_star t) (fun j ↦ u_star j t) (p t) =
        multiprocessHamiltonian P t (x_star t) (p t) := by
    intro t ht_mem
    refine ⟨hmax_Icc t ht_mem, ?_⟩
    rw [multiprocessHamiltonian_apply]
    obtain ⟨s, hs, _⟩ := A_star.existsUnique_mem ht_mem.1
    have hIG : IsGreatest
        {r : ℝ | ∃ j : Fin k, ∃ w ∈ P.U j, r = multiprocessModePontryagin P j t (x_star t) w (p t)}
        (multiprocessPontryagin P A_star t (x_star t) (fun j ↦ u_star j t) (p t)) :=
      ⟨⟨s, u_star s t, (hu_adm s).2 ht_mem.1, multiprocessPontryagin_apply_of_mem P A_star hs⟩,
        fun r ⟨j, w, hw, hr⟩ ↦ hr ▸ hmax_Icc t ht_mem j w hw⟩
    exact hIG.csSup_eq.symm
  refine ⟨p, hp_pc1, hp_pw, hp_t1, ⟨S_bad, hS_bad_sub, hmax_full⟩, ?_⟩
  have hae : ∀ᵐ t ∂volume, t ∉ (S_bad : Set ℝ) :=
    compl_mem_ae_iff.mpr (S_bad.finite_toSet.measure_zero volume)
  filter_upwards [hae] with t ht_not ht_Icc
  exact hmax_full t ⟨ht_Icc, ht_not⟩

end MaximumPrinciple

end Papers.arxiv_2503_07134
