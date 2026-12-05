/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Precup, Andrei Stan, Wei-Shih Du,
   "Control of semilinear differential equations with moving singularities", arXiv:2505.11531
   (v1), https://arxiv.org/abs/2505.11531v1, DOI: https://doi.org/10.3390/fractalfract9040198.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import PaperLib.Analysis.ODE.BihariOsgood
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Standing Hypotheses, Singular IVP Solutions, and Literature Preliminaries

This module formalizes Section 1 of Precup, Stan, and Du (`arXiv:2505.11531v1`), setting up the
first-order semilinear initial value problem with moving singularity
$$u'(t) = f(t, u(t), \lambda), \quad t \in [0, \theta(\lambda)), \qquad u(0) = u_0(\lambda),$$
together with standing regularity and cut-off Lipschitz hypotheses `(h1)`–`(h2)`, growth hypotheses
`(h3)` and `(h3')`, existence and uniqueness of solutions `u_λ` on `[0, θ(λ))` (Lemma 1.1), the
equivalent Volterra integral equation (1.5), and the three cited literature principles used in the
paper (Arzelà–Ascoli sequence extraction, Urysohn subsequence convergence, and Grönwall's
inequality).

## Main declarations

* `Papers.arxiv_2505_11531.MovingSingularityHyp`: standing hypotheses `(h1)` and `(h2)` on
  `(f, θ, u₀)`.
* `Papers.arxiv_2505_11531.SingularityGrowthHyp`: growth condition `(h3')` with exponent `q`.
* `Papers.arxiv_2505_11531.SubcriticalSingularityHyp`: subcritical growth condition `(h3)`
  (`q = 1`).
* `Papers.arxiv_2505_11531.IsSingularIVPSol`: solution predicate for problem (1.1) on
  `[0, θ(λ))`.
* `Papers.arxiv_2505_11531.isSingularIVPSol_eqOn`,
  `Papers.arxiv_2505_11531.exists_isSingularIVPSol`,
  `Papers.arxiv_2505_11531.singularIVPSol`: existence, uniqueness, and canonical selection of
  `u_λ` (Lemma 1.1), with integral equation `singularIVPSol_integral_eq` (eq. (1.5)).
* `Papers.arxiv_2505_11531.tendsto_of_subseq_tendsto`: subsequence-of-subsequence convergence
  criterion (Theorem 1.3).
* `Papers.arxiv_2505_11531.gronwall_ineq_continuous`: continuous integral Grönwall inequality
  (Theorem 1.4).
* `Papers.arxiv_2505_11531.arzela_ascoli_subseq_of_uniformBounded_equicontinuous`: Arzelà–Ascoli
  uniformly convergent subsequence extraction on compact intervals (Theorem 1.2).

## Source correspondence (`main.tex`)

* Problem (1.1): `IsSingularIVPSol`.
* Conditions `(h1)` and `(h2)`: `MovingSingularityHyp`.
* Lemma 1.1 and eq. (1.5): `isSingularIVPSol_eqOn`,
  `exists_isSingularIVPSol`, `singularIVPSol`, `singularIVPSol_integral_eq`.
* Theorem 1.2 (Arzelà–Ascoli): `arzela_ascoli_subseq_of_uniformBounded_equicontinuous`.
* Theorem 1.3: `tendsto_of_subseq_tendsto`.
* Theorem 1.4 (Grönwall inequality): `gronwall_ineq_continuous`.
* Conditions `(h3)` and `(h3')`: `SubcriticalSingularityHyp`, `SingularityGrowthHyp`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_11531

open Filter MeasureTheory Metric Set Topology
open scoped NNReal

/-! ### Standing Hypotheses `(h1)`, `(h2)`, `(h3)`, and `(h3')` -/

/-- Standing hypotheses `(h1)` and `(h2)` for the semilinear ODE with moving singularity:
`θ(λ) > 0` for `λ > 0`, `θ`, `u₀`, and the cut-off Lipschitz constants `λ ↦ L(λ, ε)` (`ε > 0`) are
continuous on `(0, ∞)`, `(t, x, λ) ↦ f(t, x, λ)` is continuous on
`{(t, x, λ) : λ > 0, t ∈ [0, θ(λ)), x ∈ ℝ}`, and `x ↦ f(t, x, λ)` is `L(λ, ε)`-Lipschitz on
`[0, θ(λ) - ε]` whenever `0 < ε < θ(λ)`. -/
def MovingSingularityHyp (f : ℝ → ℝ → ℝ → ℝ) (θ u₀ : ℝ → ℝ) : Prop :=
  (∀ ⦃lam⦄, 0 < lam → 0 < θ lam) ∧
  ContinuousOn θ (Ioi 0) ∧
  ContinuousOn u₀ (Ioi 0) ∧
  ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)
    {p : ℝ × ℝ × ℝ | 0 < p.2.2 ∧ p.1 ∈ Ico 0 (θ p.2.2)} ∧
  ∃ L : ℝ → ℝ → ℝ,
    (∀ ⦃ε⦄, 0 < ε → ContinuousOn (fun lam ↦ L lam ε) (Ioi 0)) ∧
    ∀ ⦃lam ε⦄, 0 < lam → 0 < ε → ε < θ lam →
      ∀ ⦃t⦄, t ∈ Icc 0 (θ lam - ε) → ∀ x y : ℝ, |f t x lam - f t y lam| ≤ L lam ε * |x - y|

@[simp]
theorem movingSingularityHyp_iff {f : ℝ → ℝ → ℝ → ℝ} {θ u₀ : ℝ → ℝ} :
    MovingSingularityHyp f θ u₀ ↔
      (∀ ⦃lam⦄, 0 < lam → 0 < θ lam) ∧
      ContinuousOn θ (Ioi 0) ∧
      ContinuousOn u₀ (Ioi 0) ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)
        {p : ℝ × ℝ × ℝ | 0 < p.2.2 ∧ p.1 ∈ Ico 0 (θ p.2.2)} ∧
      ∃ L : ℝ → ℝ → ℝ,
        (∀ ⦃ε⦄, 0 < ε → ContinuousOn (fun lam ↦ L lam ε) (Ioi 0)) ∧
        ∀ ⦃lam ε⦄, 0 < lam → 0 < ε → ε < θ lam →
          ∀ ⦃t⦄, t ∈ Icc 0 (θ lam - ε) → ∀ x y : ℝ, |f t x lam - f t y lam| ≤ L lam ε * |x - y| :=
  Iff.rfl

theorem MovingSingularityHyp.theta_pos {f : ℝ → ℝ → ℝ → ℝ} {θ u₀ : ℝ → ℝ}
    (h : MovingSingularityHyp f θ u₀) {lam : ℝ} (hlam : 0 < lam) : 0 < θ lam :=
  h.1 hlam

theorem MovingSingularityHyp.continuousOn_theta {f : ℝ → ℝ → ℝ → ℝ} {θ u₀ : ℝ → ℝ}
    (h : MovingSingularityHyp f θ u₀) : ContinuousOn θ (Ioi 0) :=
  h.2.1

theorem MovingSingularityHyp.continuousOn_u₀ {f : ℝ → ℝ → ℝ → ℝ} {θ u₀ : ℝ → ℝ}
    (h : MovingSingularityHyp f θ u₀) : ContinuousOn u₀ (Ioi 0) :=
  h.2.2.1

theorem MovingSingularityHyp.continuousOn_f {f : ℝ → ℝ → ℝ → ℝ} {θ u₀ : ℝ → ℝ}
    (h : MovingSingularityHyp f θ u₀) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)
      {p : ℝ × ℝ × ℝ | 0 < p.2.2 ∧ p.1 ∈ Ico 0 (θ p.2.2)} :=
  h.2.2.2.1

/-- Growth condition `(h3')` with exponent `q`: there exist `a > q` and a continuous nonnegative
function `C` on `(0, ∞)` such that `|f(t, x, λ)| ≤ |x| / (a (θ(λ) - t)) + C(λ)` for all
`λ > 0`, `t ∈ [0, θ(λ))`, and `x ∈ ℝ`. -/
def SingularityGrowthHyp (f : ℝ → ℝ → ℝ → ℝ) (θ : ℝ → ℝ) (q : ℝ) : Prop :=
  ∃ a > q, ∃ C : ℝ → ℝ,
    (∀ ⦃lam⦄, 0 < lam → 0 ≤ C lam) ∧
    ContinuousOn C (Ioi 0) ∧
    ∀ ⦃lam⦄, 0 < lam → ∀ ⦃t⦄, t ∈ Ico 0 (θ lam) → ∀ x : ℝ,
      |f t x lam| ≤ |x| / (a * (θ lam - t)) + C lam

@[simp]
theorem singularityGrowthHyp_iff {f : ℝ → ℝ → ℝ → ℝ} {θ : ℝ → ℝ} {q : ℝ} :
    SingularityGrowthHyp f θ q ↔
      ∃ a > q, ∃ C : ℝ → ℝ,
        (∀ ⦃lam⦄, 0 < lam → 0 ≤ C lam) ∧
        ContinuousOn C (Ioi 0) ∧
        ∀ ⦃lam⦄, 0 < lam → ∀ ⦃t⦄, t ∈ Ico 0 (θ lam) → ∀ x : ℝ,
          |f t x lam| ≤ |x| / (a * (θ lam - t)) + C lam :=
  Iff.rfl

/-- Subcritical singularity growth condition `(h3)` (`a > 1`). -/
def SubcriticalSingularityHyp (f : ℝ → ℝ → ℝ → ℝ) (θ : ℝ → ℝ) : Prop :=
  SingularityGrowthHyp f θ 1

@[simp]
theorem subcriticalSingularityHyp_iff {f : ℝ → ℝ → ℝ → ℝ} {θ : ℝ → ℝ} :
    SubcriticalSingularityHyp f θ ↔ SingularityGrowthHyp f θ 1 :=
  Iff.rfl

/-! ### Solutions to the Initial Value Problem with Moving Singularity -/

/-- A function `u : ℝ → ℝ` solves the initial value problem `u'(t) = f(t, u(t), λ)` on
`[0, θ(λ))` with `u(0) = u₀(λ)`. -/
def IsSingularIVPSol (f : ℝ → ℝ → ℝ → ℝ) (θ u₀ : ℝ → ℝ) (lam : ℝ) (u : ℝ → ℝ) : Prop :=
  u 0 = u₀ lam ∧ ∀ t ∈ Ico 0 (θ lam), HasDerivWithinAt u (f t (u t) lam) (Ico 0 (θ lam)) t

@[simp]
theorem isSingularIVPSol_iff {f : ℝ → ℝ → ℝ → ℝ} {θ u₀ : ℝ → ℝ} {lam : ℝ} {u : ℝ → ℝ} :
    IsSingularIVPSol f θ u₀ lam u ↔
      u 0 = u₀ lam ∧ ∀ t ∈ Ico 0 (θ lam), HasDerivWithinAt u (f t (u t) lam) (Ico 0 (θ lam)) t :=
  Iff.rfl

theorem IsSingularIVPSol.zero_eq {f : ℝ → ℝ → ℝ → ℝ} {θ u₀ : ℝ → ℝ} {lam : ℝ} {u : ℝ → ℝ}
    (hu : IsSingularIVPSol f θ u₀ lam u) : u 0 = u₀ lam :=
  hu.1

theorem IsSingularIVPSol.hasDerivWithinAt {f : ℝ → ℝ → ℝ → ℝ} {θ u₀ : ℝ → ℝ} {lam : ℝ} {u : ℝ → ℝ}
    (hu : IsSingularIVPSol f θ u₀ lam u) {t : ℝ} (ht : t ∈ Ico 0 (θ lam)) :
    HasDerivWithinAt u (f t (u t) lam) (Ico 0 (θ lam)) t :=
  hu.2 t ht

theorem IsSingularIVPSol.continuousOn {f : ℝ → ℝ → ℝ → ℝ} {θ u₀ : ℝ → ℝ} {lam : ℝ} {u : ℝ → ℝ}
    (hu : IsSingularIVPSol f θ u₀ lam u) : ContinuousOn u (Ico 0 (θ lam)) :=
  fun t ht ↦ (hu.2 t ht).continuousWithinAt

/-- Uniqueness on `[0, θ(λ))` for solutions of problem (1.1) under `(h1)`–`(h2)` (Lemma 1.1). -/
theorem isSingularIVPSol_eqOn {f : ℝ → ℝ → ℝ → ℝ} {θ u₀ : ℝ → ℝ}
    (hf : MovingSingularityHyp f θ u₀) {lam : ℝ} (hlam : 0 < lam) {u₁ u₂ : ℝ → ℝ}
    (hu₁ : IsSingularIVPSol f θ u₀ lam u₁) (hu₂ : IsSingularIVPSol f θ u₀ lam u₂) :
    EqOn u₁ u₂ (Ico 0 (θ lam)) := by
  intro t ht
  obtain ⟨L, _, hL⟩ := hf.2.2.2.2
  have hθ : 0 < θ lam := hf.theta_pos hlam
  let b := (t + θ lam) / 2
  have htb : t < b := by dsimp [b]; linarith [ht.2]
  have hbθ : b < θ lam := by dsimp [b]; linarith [ht.2]
  let ε := θ lam - b
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hεθ : ε < θ lam := by dsimp [ε, b]; linarith [ht.1]
  have hsub : Icc 0 b ⊆ Ico 0 (θ lam) := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 hbθ⟩
  let K : ℝ≥0 := ⟨max (L lam ε) 0, le_max_right _ _⟩
  have hlip : ∀ s ∈ Ico 0 b, LipschitzOnWith K (fun x ↦ f s x lam) univ := by
    intro s hs
    refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    have hs' : s ∈ Icc 0 (θ lam - ε) := ⟨hs.1, by dsimp [ε]; linarith [hs.2]⟩
    exact (hL hlam hε hεθ hs' x y).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  have heq := ODE_solution_unique_of_mem_Icc_right hlip
    (hu₁.continuousOn.mono hsub)
    (fun s hs ↦ (hu₁.hasDerivWithinAt (hsub (Ico_subset_Icc_self hs))).mono_of_mem_nhdsWithin
      (Ico_mem_nhdsGE_of_mem ⟨hs.1, lt_of_lt_of_le hs.2 hbθ.le⟩))
    (fun _ _ ↦ trivial)
    (hu₂.continuousOn.mono hsub)
    (fun s hs ↦ (hu₂.hasDerivWithinAt (hsub (Ico_subset_Icc_self hs))).mono_of_mem_nhdsWithin
      (Ico_mem_nhdsGE_of_mem ⟨hs.1, lt_of_lt_of_le hs.2 hbθ.le⟩))
    (fun _ _ ↦ trivial)
    (hu₁.zero_eq.trans hu₂.zero_eq.symm)
  exact heq ⟨ht.1, htb.le⟩

section ExistenceHelpers

private lemma continuousOn_f_slice {f : ℝ → ℝ → ℝ → ℝ} {θ u₀ : ℝ → ℝ}
    (hf : MovingSingularityHyp f θ u₀) {lam T : ℝ} (hlam : 0 < lam) (hTθ : T < θ lam) :
    ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2 lam) (Icc 0 T ×ˢ univ) := by
  have hcomp : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, p.2, lam)) (Icc 0 T ×ˢ univ) := by fun_prop
  have hmap : MapsTo (fun p : ℝ × ℝ ↦ (p.1, p.2, lam)) (Icc 0 T ×ˢ univ)
      {p : ℝ × ℝ × ℝ | 0 < p.2.2 ∧ p.1 ∈ Ico 0 (θ p.2.2)} := by
    intro p hp
    exact ⟨hlam, hp.1.1, lt_of_le_of_lt hp.1.2 hTθ⟩
  exact hf.continuousOn_f.comp hcomp hmap

private lemma glue_hasDerivWithinAt_Icc {f : ℝ → ℝ → ℝ} {u v : ℝ → ℝ} {t₀ t₁ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ < t₁) (huv : u t₀ = v t₀)
    (hu : ∀ t ∈ Icc 0 t₀, HasDerivWithinAt u (f t (u t)) (Icc 0 t₀) t)
    (hv : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt v (f t (v t)) (Icc t₀ t₁) t) :
    ∀ t ∈ Icc 0 t₁,
      HasDerivWithinAt (fun s ↦ if s ≤ t₀ then u s else v s)
        (f t (if t ≤ t₀ then u t else v t)) (Icc 0 t₁) t := by
  let w : ℝ → ℝ := fun s ↦ if s ≤ t₀ then u s else v s
  intro t ht
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · have hw_eq : w =ᶠ[𝓝 t] u := by
      filter_upwards [Iio_mem_nhds hlt] with s hs
      simp [w, le_of_lt hs]
    have hmem : t ∈ Icc 0 t₀ := ⟨ht.1, hlt.le⟩
    have hnhds : Icc 0 t₀ ∈ 𝓝[Icc 0 t₁] t := by
      rw [mem_nhdsWithin]
      refine ⟨Iio t₀, isOpen_Iio, hlt, fun s hs ↦ ⟨hs.2.1, le_of_lt hs.1⟩⟩
    have hd := (hu t hmem).congr_of_eventuallyEq (hw_eq.filter_mono nhdsWithin_le_nhds)
      (by simp [w, hlt.le])
    simpa [w, hlt.le] using hd.mono_of_mem_nhdsWithin hnhds
  · have hu_eq : EqOn w u (Icc 0 t) := fun s hs ↦ by simp [w, hs.2]
    have hv_eq : EqOn w v (Icc t t₁) := by
      intro s hs
      by_cases hst : s = t
      · subst hst; simp [w, huv]
      · have hnot : ¬s ≤ t := not_le.mpr (lt_of_le_of_ne hs.1 (Ne.symm hst))
        simp [w, hnot]
    have hd₁ : HasDerivWithinAt w (f t (w t)) (Icc 0 t) t := by
      simpa [w] using (hu t ⟨ht₀, le_rfl⟩).congr_of_mem hu_eq ⟨ht₀, le_rfl⟩
    have hd₂ : HasDerivWithinAt w (f t (w t)) (Icc t t₁) t := by
      have hvt : v t = w t := by simp [w, huv]
      simpa [hvt] using (hv t ⟨le_rfl, ht₀₁.le⟩).congr_of_mem hv_eq ⟨le_rfl, ht₀₁.le⟩
    simpa only [Icc_union_Icc_eq_Icc ht₀ ht₀₁.le] using hd₁.union hd₂
  · have hw_eq : w =ᶠ[𝓝 t] v := by
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      simp [w, not_le.mpr hs]
    have hmem : t ∈ Icc t₀ t₁ := ⟨hgt.le, ht.2⟩
    have hnhds : Icc t₀ t₁ ∈ 𝓝[Icc 0 t₁] t := by
      rw [mem_nhdsWithin]
      refine ⟨Ioi t₀, isOpen_Ioi, hgt, fun s hs ↦ ⟨le_of_lt hs.1, hs.2.2⟩⟩
    have hd := (hv t hmem).congr_of_eventuallyEq (hw_eq.filter_mono nhdsWithin_le_nhds)
      (by simp [w, not_le.mpr hgt])
    simpa [w, not_le.mpr hgt] using hd.mono_of_mem_nhdsWithin hnhds

private lemma exists_sol_Icc_of_subdiv {f : ℝ → ℝ → ℝ → ℝ} {θ u₀ : ℝ → ℝ}
    (hf : MovingSingularityHyp f θ u₀) {lam T : ℝ} (hlam : 0 < lam) (hT0 : 0 < T)
    (hTθ : T < θ lam) :
    ∃ u : ℝ → ℝ, u 0 = u₀ lam ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt u (f t (u t) lam) (Icc 0 T) t := by
  obtain ⟨L, _, hL⟩ := hf.2.2.2.2
  let ε := θ lam - T
  have hε : 0 < ε := sub_pos.mpr hTθ
  have hεθ : ε < θ lam := by dsimp [ε]; linarith
  let L₀ : ℝ := max (L lam ε) 0
  have hL₀ : 0 ≤ L₀ := le_max_right _ _
  have hlip_all : ∀ t ∈ Icc 0 T, ∀ x y : ℝ, |f t x lam - f t y lam| ≤ L₀ * |x - y| := by
    intro t ht x y
    have ht' : t ∈ Icc 0 (θ lam - ε) := ⟨ht.1, by dsimp [ε]; linarith [ht.2]⟩
    exact (hL hlam hε hεθ ht' x y).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  have hf_cont := continuousOn_f_slice hf hlam hTθ
  let M : ℕ := 2 * Nat.ceil (L₀ * T) + 2
  have hM_pos : (0 : ℝ) < M := by positivity
  let h : ℝ := T / M
  have hh_pos : 0 < h := div_pos hT0 hM_pos
  have hLh : L₀ * h ≤ 1 / 2 := by
    have hceil : L₀ * T ≤ (Nat.ceil (L₀ * T) : ℝ) := Nat.le_ceil _
    have hM_ge : 2 * (Nat.ceil (L₀ * T) : ℝ) + 2 ≤ (M : ℝ) := by
      simp only [M]; push_cast; linarith
    have hM_ge' : 2 * (L₀ * T) ≤ (M : ℝ) := by linarith
    calc L₀ * h = (L₀ * T) / (M : ℝ) := by simp [h]; ring
      _ ≤ 1 / 2 := by rw [div_le_div_iff₀ hM_pos (by norm_num)]; linarith
  have hstep : ∀ j ≤ M, ∃ u : ℝ → ℝ, u 0 = u₀ lam ∧
      ∀ t ∈ Icc 0 ((j : ℝ) * h), HasDerivWithinAt u (f t (u t) lam) (Icc 0 ((j : ℝ) * h)) t := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨fun _ ↦ u₀ lam, rfl, fun t ht ↦ ?_⟩
      simp only [Nat.cast_zero, zero_mul, Icc_self, mem_singleton_iff] at ht ⊢
      subst ht
      refine hasDerivWithinAt_iff_tendsto.mpr ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : x = 0)
      simp [hx]
    | succ j ih =>
      intro hjM
      obtain ⟨u, hu0, hu_deriv⟩ := ih (Nat.le_of_succ_le hjM)
      let t₀ : ℝ := (j : ℝ) * h
      let t₁ : ℝ := ((j + 1 : ℕ) : ℝ) * h
      let x₀ : ℝ := u t₀
      have ht₀ : 0 ≤ t₀ := by positivity
      have ht₀₁ : t₀ < t₁ := by
        simp only [t₀, t₁, Nat.cast_add, Nat.cast_one]
        nlinarith
      have ht₁T : t₁ ≤ T := by
        have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hjM
        calc t₁ = ((j + 1 : ℕ) : ℝ) * (T / (M : ℝ)) := rfl
          _ ≤ (M : ℝ) * (T / (M : ℝ)) := mul_le_mul_of_nonneg_right hj1 (le_of_lt hh_pos)
          _ = T := mul_div_cancel₀ T (ne_of_gt hM_pos)
      have hslice_cont : ContinuousOn (fun s ↦ f s x₀ lam) (Icc t₀ t₁) := by
        refine hf_cont.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ?_
        exact ⟨⟨le_trans ht₀ hs.1, le_trans hs.2 ht₁T⟩, trivial⟩
      obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hslice_cont
      let K₀ : ℝ := max C₀ 0
      have hK₀ : 0 ≤ K₀ := le_max_right _ _
      let a : ℝ := 2 * K₀ * h + 1
      have ha : 0 < a := by positivity
      let K_bound : ℝ := L₀ * a + K₀
      have hK_bound : 0 ≤ K_bound := by positivity
      have hPL : IsPicardLindelof (fun t x ↦ f t x lam) ⟨t₀, left_mem_Icc.mpr ht₀₁.le⟩ x₀
          ⟨a, ha.le⟩ 0 ⟨K_bound, hK_bound⟩ ⟨L₀, hL₀⟩ := by
        refine
          { lipschitzOnWith := fun t ht ↦ LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
            continuousOn := fun x _ ↦ ?_
            norm_le := fun t ht x hx ↦ ?_
            mul_max_le := ?_ }
        · rw [Real.dist_eq, Real.dist_eq]
          exact hlip_all t ⟨le_trans ht₀ ht.1, le_trans ht.2 ht₁T⟩ x y
        · refine hf_cont.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ?_
          exact ⟨⟨le_trans ht₀ ht.1, le_trans ht.2 ht₁T⟩, trivial⟩
        · rw [Real.norm_eq_abs]
          have h1 : |f t x lam - f t x₀ lam| ≤ L₀ * |x - x₀| :=
            hlip_all t ⟨le_trans ht₀ ht.1, le_trans ht.2 ht₁T⟩ x x₀
          have h2 : |f t x₀ lam| ≤ K₀ :=
            (by simpa [Real.norm_eq_abs] using hC₀ t ht : |f t x₀ lam| ≤ C₀).trans (le_max_left _ _)
          have hx' : |x - x₀| ≤ a := by
            rw [Metric.mem_closedBall, Real.dist_eq] at hx
            exact hx
          calc |f t x lam| ≤ |f t x lam - f t x₀ lam| + |f t x₀ lam| := by
                simpa using abs_add_le (f t x lam - f t x₀ lam) (f t x₀ lam)
            _ ≤ L₀ * |x - x₀| + K₀ := by gcongr
            _ ≤ L₀ * a + K₀ := by gcongr
        · have hmax : max (t₁ - t₀) (t₀ - t₀) = h := by
            have hsub : t₁ - t₀ = h := by
              simp only [t₀, t₁, Nat.cast_add, Nat.cast_one]; ring
            rw [hsub, sub_self, max_eq_left hh_pos.le]
          change K_bound * max (t₁ - t₀) (t₀ - t₀) ≤ a - 0
          rw [hmax, sub_zero]
          calc (L₀ * a + K₀) * h = (L₀ * h) * a + K₀ * h := by ring
            _ ≤ (1 / 2) * a + K₀ * h := by gcongr
            _ ≤ a := by dsimp [a]; linarith
      obtain ⟨v, hv0, hv_deriv⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
      refine ⟨fun s ↦ if s ≤ t₀ then u s else v s, ?_, ?_⟩
      · simp [ht₀, hu0]
      · exact glue_hasDerivWithinAt_Icc (f := fun t x ↦ f t x lam) ht₀ ht₀₁ hv0.symm
          hu_deriv hv_deriv
  obtain ⟨u, hu0, hu_deriv⟩ := hstep M le_rfl
  have hMT : (M : ℝ) * h = T := mul_div_cancel₀ T (ne_of_gt hM_pos)
  rw [hMT] at hu_deriv
  exact ⟨u, hu0, hu_deriv⟩

end ExistenceHelpers

/-- Existence of a solution `u_λ` on `[0, θ(λ))` to problem (1.1) under `(h1)`–`(h2)`
(Lemma 1.1). -/
theorem exists_isSingularIVPSol {f : ℝ → ℝ → ℝ → ℝ} {θ u₀ : ℝ → ℝ}
    (hf : MovingSingularityHyp f θ u₀) {lam : ℝ} (hlam : 0 < lam) :
    ∃ u : ℝ → ℝ, IsSingularIVPSol f θ u₀ lam u := by
  classical
  have hθ : 0 < θ lam := hf.theta_pos hlam
  let T : ℕ → ℝ := fun n ↦ (1 - (1 / 2 : ℝ) ^ (n + 1)) * θ lam
  have hT_pos : ∀ n : ℕ, 0 < T n := by
    intro n
    have hp : (1 / 2 : ℝ) ^ (n + 1) < 1 :=
      pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero n)
    have : 0 < 1 - (1 / 2 : ℝ) ^ (n + 1) := sub_pos.mpr hp
    exact mul_pos this hθ
  have hT_lt : ∀ n : ℕ, T n < θ lam := by
    intro n
    have hp : 0 < (1 / 2 : ℝ) ^ (n + 1) := by positivity
    dsimp [T]
    nlinarith
  have hT_mono : Monotone T := by
    intro m n hmn
    have hp : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ (m + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right hmn 1)
    dsimp [T]
    nlinarith
  have hT_tendsto : Tendsto T atTop (𝓝 (θ lam)) := by
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hpow
    simpa [T] using hsub.mul_const (θ lam)
  have hex_n : ∀ n : ℕ, ∃ u : ℝ → ℝ, u 0 = u₀ lam ∧
      ∀ t ∈ Icc 0 (T n), HasDerivWithinAt u (f t (u t) lam) (Icc 0 (T n)) t :=
    fun n ↦ exists_sol_Icc_of_subdiv hf hlam (hT_pos n) (hT_lt n)
  choose u_n hu_n0 hu_n_deriv using hex_n
  obtain ⟨L, _, hL⟩ := hf.2.2.2.2
  have hcompat : ∀ m n : ℕ, m ≤ n → EqOn (u_n m) (u_n n) (Icc 0 (T m)) := by
    intro m n hmn
    let ε := θ lam - T m
    have hε : 0 < ε := sub_pos.mpr (hT_lt m)
    have hεθ : ε < θ lam := by dsimp [ε]; linarith [hT_pos m]
    let K : ℝ≥0 := ⟨max (L lam ε) 0, le_max_right _ _⟩
    have hlip : ∀ s ∈ Ico 0 (T m), LipschitzOnWith K (fun x ↦ f s x lam) univ := by
      intro s hs
      refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
      rw [Real.dist_eq, Real.dist_eq]
      have hs' : s ∈ Icc 0 (θ lam - ε) := ⟨hs.1, by dsimp [ε]; linarith [hs.2]⟩
      exact (hL hlam hε hεθ hs' x y).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    have hsub : Icc 0 (T m) ⊆ Icc 0 (T n) := Icc_subset_Icc_right (hT_mono hmn)
    exact ODE_solution_unique_of_mem_Icc_right hlip
      (fun s hs ↦ (hu_n_deriv m s hs).continuousWithinAt)
      (fun s hs ↦ (hu_n_deriv m s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs))
      (fun _ _ ↦ trivial)
      (fun s hs ↦ ((hu_n_deriv n s (hsub hs)).mono hsub).continuousWithinAt)
      (fun s hs ↦
        ((hu_n_deriv n s (hsub (Ico_subset_Icc_self hs))).mono hsub).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem hs))
      (fun _ _ ↦ trivial)
      ((hu_n0 m).trans (hu_n0 n).symm)
  have hex_idx : ∀ t ∈ Ico 0 (θ lam), ∃ n : ℕ, t < T n := by
    intro t ht
    exact ((tendsto_order.mp hT_tendsto).1 t ht.2).exists
  let u : ℝ → ℝ := fun t ↦ if ht : t ∈ Ico 0 (θ lam) then u_n (Nat.find (hex_idx t ht)) t else 0
  have hu_eq_un : ∀ n : ℕ, EqOn u (u_n n) (Ico 0 (T n)) := by
    intro n t ht
    have ht_θ : t ∈ Ico 0 (θ lam) := ⟨ht.1, lt_trans ht.2 (hT_lt n)⟩
    have hfind : Nat.find (hex_idx t ht_θ) ≤ n := Nat.find_min' (hex_idx t ht_θ) ht.2
    simp only [u, dite_eq_left ht_θ]
    exact hcompat _ n hfind ⟨ht.1, (Nat.find_spec (hex_idx t ht_θ)).le⟩
  refine ⟨u, ?_, ?_⟩
  · have h0 : (0 : ℝ) ∈ Ico 0 (T 0) := ⟨le_rfl, hT_pos 0⟩
    rw [hu_eq_un 0 h0, hu_n0 0]
  · intro t ht
    obtain ⟨n, htn⟩ := hex_idx t ht
    have ht_n : t ∈ Ico 0 (T n) := ⟨ht.1, htn⟩
    have hnhds : Ico 0 (T n) ∈ 𝓝[Ico 0 (θ lam)] t := by
      rw [mem_nhdsWithin]
      refine ⟨Iio (T n), isOpen_Iio, htn, fun s hs ↦ ⟨hs.2.1, hs.1⟩⟩
    have hd := ((hu_n_deriv n t (Ico_subset_Icc_self ht_n)).mono Ico_subset_Icc_self).congr_of_mem
      (hu_eq_un n) ht_n
    rw [← hu_eq_un n ht_n] at hd
    exact hd.mono_of_mem_nhdsWithin hnhds

/-- Canonical unique solution `u_λ` of problem (1.1) on `[0, θ(λ))`. -/
noncomputable def singularIVPSol (f : ℝ → ℝ → ℝ → ℝ) (θ u₀ : ℝ → ℝ) (lam : ℝ) : ℝ → ℝ := by
  classical
  exact if h : ∃ u : ℝ → ℝ, IsSingularIVPSol f θ u₀ lam u then Classical.choose h else 0

theorem singularIVPSol_spec {f : ℝ → ℝ → ℝ → ℝ} {θ u₀ : ℝ → ℝ}
    (hf : MovingSingularityHyp f θ u₀) {lam : ℝ} (hlam : 0 < lam) :
    IsSingularIVPSol f θ u₀ lam (singularIVPSol f θ u₀ lam) := by
  classical
  have hex := exists_isSingularIVPSol hf hlam
  simpa only [singularIVPSol, dite_eq_left hex] using Classical.choose_spec hex

theorem singularIVPSol_zero {f : ℝ → ℝ → ℝ → ℝ} {θ u₀ : ℝ → ℝ}
    (hf : MovingSingularityHyp f θ u₀) {lam : ℝ} (hlam : 0 < lam) :
    singularIVPSol f θ u₀ lam 0 = u₀ lam :=
  (singularIVPSol_spec hf hlam).zero_eq

theorem hasDerivWithinAt_singularIVPSol {f : ℝ → ℝ → ℝ → ℝ} {θ u₀ : ℝ → ℝ}
    (hf : MovingSingularityHyp f θ u₀) {lam : ℝ} (hlam : 0 < lam) {t : ℝ}
    (ht : t ∈ Ico 0 (θ lam)) :
    HasDerivWithinAt (singularIVPSol f θ u₀ lam) (f t (singularIVPSol f θ u₀ lam t) lam)
      (Ico 0 (θ lam)) t :=
  (singularIVPSol_spec hf hlam).hasDerivWithinAt ht

theorem continuousOn_singularIVPSol {f : ℝ → ℝ → ℝ → ℝ} {θ u₀ : ℝ → ℝ}
    (hf : MovingSingularityHyp f θ u₀) {lam : ℝ} (hlam : 0 < lam) :
    ContinuousOn (singularIVPSol f θ u₀ lam) (Ico 0 (θ lam)) :=
  (singularIVPSol_spec hf hlam).continuousOn

theorem eqOn_singularIVPSol_of_isSingularIVPSol {f : ℝ → ℝ → ℝ → ℝ} {θ u₀ : ℝ → ℝ}
    (hf : MovingSingularityHyp f θ u₀) {lam : ℝ} (hlam : 0 < lam) {u : ℝ → ℝ}
    (hu : IsSingularIVPSol f θ u₀ lam u) :
    EqOn u (singularIVPSol f θ u₀ lam) (Ico 0 (θ lam)) :=
  isSingularIVPSol_eqOn hf hlam hu (singularIVPSol_spec hf hlam)

/-- Volterra integral equation (1.5) satisfied by `u_λ` on
`[0, θ(λ))` (Lemma 1.1). -/
theorem singularIVPSol_integral_eq {f : ℝ → ℝ → ℝ → ℝ} {θ u₀ : ℝ → ℝ}
    (hf : MovingSingularityHyp f θ u₀) {lam : ℝ} (hlam : 0 < lam) {t : ℝ}
    (ht : t ∈ Ico 0 (θ lam)) :
    singularIVPSol f θ u₀ lam t =
      u₀ lam + ∫ s in (0 : ℝ)..t, f s (singularIVPSol f θ u₀ lam s) lam := by
  let u := singularIVPSol f θ u₀ lam
  have hu_spec := singularIVPSol_spec hf hlam
  have hsub : Icc 0 t ⊆ Ico 0 (θ lam) := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
  have hu_cont : ContinuousOn u (Icc 0 t) := hu_spec.continuousOn.mono hsub
  have hf_cont : ContinuousOn (fun s ↦ f s (u s) lam) (Icc 0 t) := by
    have hcomp : ContinuousOn (fun s ↦ (s, u s, lam)) (Icc 0 t) :=
      continuousOn_id.prodMk (hu_cont.prodMk continuousOn_const)
    exact hf.continuousOn_f.comp hcomp fun s hs ↦ ⟨hlam, hsub hs⟩
  have hderiv : ∀ s ∈ Ioo 0 t, HasDerivAt u (f s (u s) lam) s := by
    intro s hs
    exact ((hu_spec.hasDerivWithinAt (hsub (Ioo_subset_Icc_self hs))).mono hsub).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hu_cont hderiv
    (hf_cont.intervalIntegrable_of_Icc ht.1)
  have hu0 : u 0 = u₀ lam := hu_spec.zero_eq
  rw [hint, hu0]
  ring

/-! ### Cited Literature Results (Section 1) -/

/-- **Urysohn subsequence convergence criterion** (Theorem 1.3):
if every subsequence of `(x_n)` in a topological space `X` admits a further subsequence converging
to `x`, then `(x_n)` converges to `x`. -/
theorem tendsto_of_subseq_tendsto {X : Type*} [TopologicalSpace X] {u : ℕ → X} {x : X}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (u ∘ φ ∘ ψ) atTop (𝓝 x)) :
    Tendsto u atTop (𝓝 x) := by
  rw [tendsto_iff_forall_eventually_mem]
  intro U hU
  by_contra hnot
  have hfreq : ∃ᶠ n in atTop, u n ∉ U := by
    rw [Filter.frequently_atTop]
    intro N
    by_contra hall
    push Not at hall
    apply hnot
    rw [eventually_atTop]
    exact ⟨N, hall⟩
  obtain ⟨φ, hφ_mono, hφ_mem⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨ψ, hψ_mono, hψ_tendsto⟩ := h φ hφ_mono
  have hev := (tendsto_iff_forall_eventually_mem.mp hψ_tendsto) U hU
  obtain ⟨m, hm⟩ := eventually_atTop.mp hev
  exact hφ_mem (ψ m) (hm m le_rfl)

/-- **Continuous integral Grönwall inequality** (Theorem 1.4): if `u, v` are continuous on
`[a, b]`, `0 < c`, and `|u(t)| ≤ c + ∫_a^t |u(s)| |v(s)| ds` for all `t ∈ [a, b]`, then
`|u(t)| ≤ c exp(∫_a^t |v(s)| ds)` for all `t ∈ [a, b]`. -/
theorem gronwall_ineq_continuous {u v : ℝ → ℝ} {a b c : ℝ}
    (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b)) (hc : 0 < c)
    (hle : ∀ t ∈ Icc a b, |u t| ≤ c + ∫ s in a..t, |u s| * |v s|) :
    ∀ t ∈ Icc a b, |u t| ≤ c * Real.exp (∫ s in a..t, |v s|) := by
  have _ := hc
  exact ODE.le_mul_exp_integral_of_le_const_add_integral_mul
    (continuous_abs.comp_continuousOn hu) (continuous_abs.comp_continuousOn hv)
    (fun _ _ ↦ abs_nonneg _) (fun t ht ↦ by simpa only [mul_comm] using hle t ht)

/-- **Arzelà–Ascoli sequential compactness on compact intervals** (Theorem 1.2): a uniformly
bounded, equicontinuous sequence of functions `u_k : ℝ → ℝ` on `[a, b]` admits a subsequence
converging uniformly on `[a, b]` to a continuous function `u*`. -/
theorem arzela_ascoli_subseq_of_uniformBounded_equicontinuous {u : ℕ → ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b) (hcont : ∀ k : ℕ, ContinuousOn (u k) (Icc a b))
    (hbdd : ∀ k : ℕ, ∀ t ∈ Icc a b, |u k t| ≤ M)
    (hequi : ∀ ε > 0, ∃ δ > 0, ∀ k : ℕ, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |x - y| ≤ δ → |u k x - u k y| ≤ ε) :
    ∃ (uStar : ℝ → ℝ) (φ : ℕ → ℕ),
      ContinuousOn uStar (Icc a b) ∧ StrictMono φ ∧
      TendstoUniformlyOn (fun n ↦ u (φ n)) uStar atTop (Icc a b) := by
  let f : ℕ → C(Icc a b, ℝ) := fun k ↦ ⟨(Icc a b).domRestrict (u k), (hcont k).domRestrict⟩
  have hfequi : Equicontinuous fun k ↦ ⇑(f k) := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ_bound⟩ := hequi (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun y hy k ↦ ?_⟩
    rw [Real.dist_eq]
    have hxy : |(x : ℝ) - (y : ℝ)| ≤ δ := by
      rw [abs_sub_comm]
      exact le_of_lt (by simpa [Subtype.dist_eq, Real.dist_eq] using hy)
    exact lt_of_le_of_lt (hδ_bound k x x.2 y y.2 hxy) (half_lt_self hε)
  have hfpt : ∀ x : Icc a b, ∃ Q : Set ℝ, IsCompact Q ∧ ∀ k : ℕ, f k x ∈ Q := by
    intro x
    refine ⟨Icc (-M) M, isCompact_Icc, fun k ↦ abs_le.mp (hbdd k x x.2)⟩
  have hcomp : IsCompact (closure (range f)) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous hfequi hfpt
  obtain ⟨gStar, _, φ, hφ_mono, hφ_tendsto⟩ :=
    hcomp.tendsto_subseq (fun k ↦ subset_closure (mem_range_self k))
  let uStar : ℝ → ℝ := fun t ↦ gStar (projIcc a b hab t)
  have huStar_cont : ContinuousOn uStar (Icc a b) :=
    (gStar.continuous.comp continuous_projIcc).continuousOn
  have huStar_eq : ∀ t : ℝ, ∀ ht : t ∈ Icc a b, uStar t = gStar ⟨t, ht⟩ := fun t ht ↦ by
    simp [uStar, projIcc_of_mem hab ht]
  refine ⟨uStar, φ, huStar_cont, hφ_mono, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hφ_tendsto ε hε
  refine eventually_atTop.mpr ⟨N, fun n hn t ht ↦ ?_⟩
  rw [huStar_eq t ht, Real.dist_eq, abs_sub_comm, ← Real.dist_eq]
  have hpt := ContinuousMap.dist_apply_le_dist (f := f (φ n)) (g := gStar) ⟨t, ht⟩
  exact lt_of_le_of_lt hpt (hN n hn)

end Papers.arxiv_2505_11531
