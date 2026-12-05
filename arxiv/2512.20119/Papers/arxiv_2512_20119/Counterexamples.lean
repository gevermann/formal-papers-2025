module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Bakr, Smain Amari,
   "Group-Theoretical Origin of the Sectoral-Tesseral-Zonal Trichotomy in Spherical Harmonics",
   arXiv:2512.20119 (v1), https://arxiv.org/abs/2512.20119. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_20119.ClassificationAndCavities

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples to Literal Prose/Classification Claims in `arXiv:2512.20119v1`

Machine-checked counterexamples and explicit refutations on the shared project carriers
(`IsAssocLegendreSol`, `IsRegularAtNorthPole`, `IsRegularAtSouthPole`, `IsTesseralParam`,
`HasRegularAngularMode`) for two literal claims in Mustafa Bakr and Smain Amari,
*Group-Theoretical Origin of the Sectoral-Tesseral-Zonal Trichotomy in Spherical Harmonics*
(`arXiv:2512.20119v1`), paired with the sharp repaired statements proved in
`SingularityDichotomy.lean` (`proposition_singularity_dichotomy`,
`isRegularAtSouthPole_iff_general`) and `ClassificationAndCavities.lean`
(`theorem_group_theoretical_classification`):

1. **South-pole connection factor $\sin(\nu\pi)$** (`main_geomtric__2_.tex:180` and Remark 4.1,
   `main_geomtric__2_.tex:202`): for non-integer azimuthal index $m = 2/3$ and $\nu = 5/3 \ne m$,
   $\Theta(\theta) = \cos\theta (\sin\theta)^{2/3}$ is a nontrivial both-pole-regular associated
   Legendre solution even though $\sin(\nu\pi) = -\sqrt{3}/2 \ne 0$
   (`errata_sin_nu_pi_counterexample`, `remark_perspectives_sin_nu_pi_criterion_refuted`).
2. **Continuous diagonal tesseral families** (Theorem 5.1, `main_geomtric__2_.tex:219`):
   varying $m > 0$ continuously along $\nu(m) = m + k$ ($k \in \mathbb{Z}_{>0}$) yields a jointly
   continuous family of nontrivial both-pole-regular tesseral eigenfunctions, e.g. at $k = 1$,
   $\Theta_m(\theta) = -2(m + 1)\cos\theta (\sin\theta)^m$
   (`errata_continuous_tesseral_family_counterexample`,
   `theorem_classification_no_continuous_tesseral_refuted`).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_20119

open Filter Topology Real

/-- Counterexample witnessing that the prose criterion `sin(νπ) = 0` is not necessary for
south-pole regularity when `m` is non-integer: at `ν = 5/3`, `m = 2/3`, the explicit function
`Θ(θ) = cos θ · (sin θ)^(2/3)` is a nontrivial associated Legendre solution regular at both poles
despite `ν ≠ m` and `sin(νπ) ≠ 0` (here `ν - |m| = 1 ∈ ℕ`). -/
theorem errata_sin_nu_pi_counterexample :
    (5 / 3 : ℝ) ≠ (2 / 3 : ℝ) ∧
    Real.sin ((5 / 3 : ℝ) * π) ≠ 0 ∧
    IsAssocLegendreSol (5 / 3) (2 / 3) (fun θ ↦ Real.cos θ * (Real.sin θ) ^ (2 / 3 : ℝ)) ∧
    (∃ θ ∈ Set.Ioo 0 π, Real.cos θ * (Real.sin θ) ^ (2 / 3 : ℝ) ≠ 0) ∧
    IsRegularAtNorthPole (fun θ ↦ Real.cos θ * (Real.sin θ) ^ (2 / 3 : ℝ)) ∧
    IsRegularAtSouthPole (fun θ ↦ Real.cos θ * (Real.sin θ) ^ (2 / 3 : ℝ)) := by
  let Θ : ℝ → ℝ := fun θ ↦ Real.cos θ * (Real.sin θ) ^ (2 / 3 : ℝ)
  have hsin_ne : Real.sin ((5 / 3 : ℝ) * π) ≠ 0 := by
    rw [show (5 / 3 : ℝ) * π = 2 * π - π / 3 by ring, Real.sin_two_pi_sub, Real.sin_pi_div_three]
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  have hsol : IsAssocLegendreSol (5 / 3) (2 / 3) Θ := by
    have hm : (0 : ℝ) < 2 / 3 := by norm_num
    have hrod := (isAssocLegendreSol_rodriguesProfile_add hm 1).const_mul (-(3 / 10 : ℝ))
    have hnu : (2 / 3 : ℝ) + ((1 : ℕ) : ℝ) = 5 / 3 := by norm_num
    rw [hnu] at hrod
    refine hrod.congr_on fun θ hθ ↦ ?_
    have hform := rodriguesProfile_add_one (2 / 3 : ℝ) hθ
    rw [show (2 / 3 : ℝ) + 1 = 5 / 3 by norm_num] at hform
    dsimp only [Θ]
    rw [hform]
    ring
  have hne : ∃ θ ∈ Set.Ioo 0 π, Θ θ ≠ 0 := by
    refine ⟨π / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
    have hcos : 0 < Real.cos (π / 4) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hsin : 0 < Real.sin (π / 4) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    dsimp only [Θ]
    positivity
  have hcont : Continuous Θ :=
    Real.continuous_cos.mul (Real.continuous_sin.rpow_const fun _ ↦ Or.inr (by norm_num))
  exact ⟨by norm_num, hsin_ne, hsol, hne,
    isRegularAtNorthPole_of_continuous hcont,
    isRegularAtSouthPole_of_continuous hcont⟩

/-- Explicit refutation of the Section 4.1 (`main_geomtric__2_.tex:180`) and Remark 4.1
(`main_geomtric__2_.tex:202`, `rem:perspectives`) claim that every nontrivial both-pole-regular
solution of the associated Legendre equation with `ν ≥ 0` and `ν ≠ m` satisfies `sin(νπ) = 0`. -/
theorem remark_perspectives_sin_nu_pi_criterion_refuted :
    ¬ (∀ (ν m : ℝ) (Θ : ℝ → ℝ),
      0 ≤ ν → ν ≠ m → IsAssocLegendreSol ν m Θ →
      (∃ θ ∈ Set.Ioo 0 π, Θ θ ≠ 0) →
      IsRegularAtNorthPole Θ → IsRegularAtSouthPole Θ →
      Real.sin (ν * π) = 0) := by
  intro hall
  obtain ⟨hne_num, hsin_ne, hsol, hne, hN, hS⟩ := errata_sin_nu_pi_counterexample
  exact hsin_ne (hall (5 / 3) (2 / 3) _ (by norm_num) hne_num hsol hne hN hS)

/-- Counterexample showing that a continuous one-parameter family of globally regular tesseral
modes exists along every positive-integer diagonal $\nu = m + k$ ($k \in \mathbb{Z}_{>0}$,
$m > 0$ real), explicitly given at $k = 1$ by
`rodriguesProfile (m + 1) 1 θ = -2 (m + 1) cos θ (sin θ)^m`. -/
theorem errata_continuous_tesseral_family_counterexample :
    (∀ (k : ℕ), 0 < k → ∀ (m : ℝ), 0 < m →
      IsTesseralParam (m + (k : ℝ)) m ∧
      HasRegularAngularMode (m + (k : ℝ)) m ∧
      IsAssocLegendreSol (m + (k : ℝ)) m (rodriguesProfile (m + (k : ℝ)) k) ∧
      (∃ θ ∈ Set.Ioo 0 π, rodriguesProfile (m + (k : ℝ)) k θ ≠ 0) ∧
      IsRegularAtNorthPole (rodriguesProfile (m + (k : ℝ)) k) ∧
      IsRegularAtSouthPole (rodriguesProfile (m + (k : ℝ)) k)) ∧
    (∀ (m : ℝ), 0 < m → ∀ θ ∈ Set.Ioo 0 π,
      rodriguesProfile (m + 1) 1 θ = -2 * (m + 1) * Real.cos θ * Real.sin θ ^ m) := by
  refine ⟨fun k hk m hm ↦ ?_, fun m _ θ hθ ↦ rodriguesProfile_add_one m hθ⟩
  have hreg := loweredSectoralMode_tesseral_regular hm k
  have hsol := isAssocLegendreSol_rodriguesProfile_add hm k
  have hN := isRegularAtNorthPole_of_tendsto hreg.2.1
  have hS := isRegularAtSouthPole_of_tendsto hreg.2.2.1
  have hne : ∃ θ ∈ Set.Ioo 0 π, rodriguesProfile (m + (k : ℝ)) k θ ≠ 0 := by
    obtain ⟨θ, hθ, hmode⟩ := hreg.1
    refine ⟨θ, hθ, ?_⟩
    rw [loweredSectoralMode_eq_rodrigues (m + (k : ℝ)) k hθ 0] at hmode
    exact Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul hmode)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hlt : |m| < m + (k : ℝ) := by
    rw [abs_of_pos hm]
    linarith
  refine ⟨⟨by rwa [abs_of_pos hm], hlt, k, hk, by rw [abs_of_pos hm]⟩,
    ⟨rodriguesProfile (m + (k : ℝ)) k, hsol, hne, hN, hS⟩,
    hsol, hne, hN, hS⟩

/-- Explicit refutation of the literal sentence *"No continuous family of tesseral harmonics
exists"* in Theorem 5.1 (`main_geomtric__2_.tex:219`, `thm:classification`): along `ν(m) = m + 1`
for `m ∈ (0, ∞)`, `Θ_m(θ) = -2(m + 1) cos θ (sin θ)^m` is jointly continuous on
`(0, ∞) × [0, π]` and for every `m > 0` defines a nontrivial both-pole-regular tesseral mode. -/
theorem theorem_classification_no_continuous_tesseral_refuted :
    ¬ (∀ (ν_fam : ℝ → ℝ) (Θ_fam : ℝ → ℝ → ℝ),
      ContinuousOn ν_fam (Set.Ioi 0) →
      ContinuousOn (fun p : ℝ × ℝ ↦ Θ_fam p.1 p.2) (Set.Ioi 0 ×ˢ Set.Icc 0 π) →
      ¬ (∀ m > 0,
        IsTesseralParam (ν_fam m) m ∧
        IsAssocLegendreSol (ν_fam m) m (Θ_fam m) ∧
        (∃ θ ∈ Set.Ioo 0 π, Θ_fam m θ ≠ 0) ∧
        IsRegularAtNorthPole (Θ_fam m) ∧
        IsRegularAtSouthPole (Θ_fam m))) := by
  intro hall
  let ν_fam : ℝ → ℝ := fun m ↦ m + 1
  let Θ_fam : ℝ → ℝ → ℝ := fun m θ ↦ -2 * (m + 1) * Real.cos θ * Real.sin θ ^ m
  have hν_cont : ContinuousOn ν_fam (Set.Ioi 0) :=
    (continuous_id.add continuous_const).continuousOn
  have hΘ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Θ_fam p.1 p.2) (Set.Ioi 0 ×ˢ Set.Icc 0 π) := by
    have hcoef : ContinuousOn (fun p : ℝ × ℝ ↦ -2 * (p.1 + 1) * Real.cos p.2)
        (Set.Ioi 0 ×ˢ Set.Icc 0 π) :=
      ((continuous_const.mul (continuous_fst.add continuous_const)).mul
        (Real.continuous_cos.comp continuous_snd)).continuousOn
    have hrpow : ContinuousOn (fun p : ℝ × ℝ ↦ Real.sin p.2 ^ p.1)
        (Set.Ioi 0 ×ˢ Set.Icc 0 π) := by
      intro p hp
      exact (((Real.continuous_sin.comp continuous_snd).continuousAt).rpow
        continuous_fst.continuousAt (Or.inr hp.1)).continuousWithinAt
    exact hcoef.mul hrpow
  refine hall ν_fam Θ_fam hν_cont hΘ_cont fun m hm ↦ ?_
  obtain ⟨htess, -, hsol_rod, hne_rod, -, -⟩ :=
    errata_continuous_tesseral_family_counterexample.1 1 Nat.one_pos m hm
  have htess' : IsTesseralParam (ν_fam m) m := by
    simpa [ν_fam] using htess
  have hsol_rod' : IsAssocLegendreSol (ν_fam m) m (rodriguesProfile (m + 1) 1) := by
    simpa [ν_fam] using hsol_rod
  have hsol : IsAssocLegendreSol (ν_fam m) m (Θ_fam m) :=
    hsol_rod'.congr_on fun θ hθ ↦ rodriguesProfile_add_one m hθ
  have hne : ∃ θ ∈ Set.Ioo 0 π, Θ_fam m θ ≠ 0 := by
    obtain ⟨θ, hθ, hne0⟩ := hne_rod
    refine ⟨θ, hθ, ?_⟩
    have hrod_eq : rodriguesProfile (m + ((1 : ℕ) : ℝ)) 1 θ = Θ_fam m θ := by
      simpa [Θ_fam] using rodriguesProfile_add_one m hθ
    rwa [← hrod_eq]
  have hcont_m : Continuous (Θ_fam m) :=
    (continuous_const.mul Real.continuous_cos).mul
      (Real.continuous_sin.rpow_const fun _ ↦ Or.inr hm.le)
  exact ⟨htess', hsol, hne,
    isRegularAtNorthPole_of_continuous hcont_m,
    isRegularAtSouthPole_of_continuous hcont_m⟩

end Papers.arxiv_2512_20119

