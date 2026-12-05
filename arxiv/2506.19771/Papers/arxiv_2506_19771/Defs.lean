/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parameshwar R. Pasnoori, Patrick Azaria,
   "Interplay between Symmetry Breaking and Interactions in a Symmetry Protected Topological
   Phase", arXiv:2506.19771 (v1), https://arxiv.org/abs/2506.19771. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Model parameters, boundary regimes, and sub-phases of the Massive Thirring model

This module defines the coupling parameters, Luttinger parameter, scaling exponent, soliton charge
and renormalized mass, Dirichlet boundary conditions (`OBC` and dual `OBC`), boundary regions I
and II, and mid-gap sub-phases `A₁`–`A₄` from Sections 1–2 and 4–5 of `arXiv:2506.19771v1`.

## Main declarations

* `Papers.arxiv_2506_19771.renormalizedCoupling`: `u(g) = π / 2 - Real.arctan (g / 2)`.
* `Papers.arxiv_2506_19771.luttingerBetaSq`: `β²(u) = 4π * (2 - 2u / π)`.
* `Papers.arxiv_2506_19771.scalingGamma`: `γ(u) = π / (2u)`.
* `Papers.arxiv_2506_19771.solitonCharge`: `q(u) = π / (2 * (π - u))`.
* `Papers.arxiv_2506_19771.solitonMass`: renormalized soliton mass `m(m₀, u, Λ)`.
* `Papers.arxiv_2506_19771.InRegionI`, `Papers.arxiv_2506_19771.InRegionII`: boundary field
  regimes `(-u, u)` and `(-π, -(π - u)) ∪ (π - u, π)` (and modulo `2π`).
* `Papers.arxiv_2506_19771.SubPhase`: the four mid-gap quadrants `A₁, A₂, A₃, A₄`.
* `Papers.arxiv_2506_19771.boundStateEnergy`: `m_b = m * sin (γ * φ_b)`.

## Source correspondence

`PRB.tex`: Eqs. (1)–(8), (\ref{mass}), (\ref{anomalousBC}), (\ref{anomalousdualBC}),
(\ref{region}), (\ref{solcharge}), (\ref{bsenergy}), and Table I (`arXiv:2506.19771v1`).
-/

@[expose] public section

noncomputable section

open Real

namespace Papers.arxiv_2506_19771

/-- The renormalized coupling `u(g) = π / 2 - arctan (g / 2)` of the Massive Thirring model. -/
def renormalizedCoupling (g : ℝ) : ℝ := π / 2 - Real.arctan (g / 2)

/-- Unfolding lemma for `renormalizedCoupling`. -/
theorem renormalizedCoupling_def (g : ℝ) :
    renormalizedCoupling g = π / 2 - Real.arctan (g / 2) := rfl

/-- At the free-fermion (Luther–Emery) point `g = 0`, `u(0) = π / 2`. -/
@[simp]
theorem renormalizedCoupling_zero : renormalizedCoupling 0 = π / 2 := by
  simp [renormalizedCoupling]

/-- For every real coupling `g`, `0 < u(g) < π`. -/
theorem renormalizedCoupling_mem_Ioo (g : ℝ) :
    0 < renormalizedCoupling g ∧ renormalizedCoupling g < π := by
  have h1 : -(π / 2) < Real.arctan (g / 2) := Real.neg_pi_div_two_lt_arctan (g / 2)
  have h2 : Real.arctan (g / 2) < π / 2 := Real.arctan_lt_pi_div_two (g / 2)
  rw [renormalizedCoupling_def]
  constructor <;> linarith

/-- In the repulsive regime `g > 0`, `0 < u(g) < π / 2`. -/
theorem renormalizedCoupling_lt_pi_div_two {g : ℝ} (hg : 0 < g) :
    renormalizedCoupling g < π / 2 := by
  rw [renormalizedCoupling_def]
  have ha : 0 < Real.arctan (g / 2) := Real.arctan_pos.mpr (by positivity)
  linarith

/-- Repulsive regime characterization: `0 < g` iff `renormalizedCoupling g < π / 2`. -/
@[simp]
theorem renormalizedCoupling_lt_pi_div_two_iff {g : ℝ} :
    renormalizedCoupling g < π / 2 ↔ 0 < g := by
  rw [renormalizedCoupling_def]
  constructor
  · intro h
    have ha : 0 < Real.arctan (g / 2) := by linarith
    have := Real.arctan_pos.mp ha
    linarith
  · intro hg
    have := Real.arctan_pos.mpr (by positivity : 0 < g / 2)
    linarith

/-- The coupling map `g ↦ u(g)` is strictly decreasing on `ℝ`. -/
theorem strictAnti_renormalizedCoupling : StrictAnti renormalizedCoupling := by
  intro a b hab
  simp only [renormalizedCoupling_def, sub_lt_sub_iff_left]
  exact Real.arctan_strictMono (by linarith)

/-- `tan (u(g)) = 2 / g` for `g ≠ 0`. -/
theorem tan_renormalizedCoupling {g : ℝ} (hg : g ≠ 0) :
    Real.tan (renormalizedCoupling g) = 2 / g := by
  rw [renormalizedCoupling_def, Real.tan_pi_div_two_sub, Real.tan_arctan]
  field_simp

/-- The squared Luttinger parameter `β² = 4π (2 - 2u / π) = 8(π - u)`. -/
def luttingerBetaSq (u : ℝ) : ℝ := 4 * π * (2 - 2 * u / π)

/-- Unfolding lemma for `luttingerBetaSq`. -/
theorem luttingerBetaSq_def (u : ℝ) : luttingerBetaSq u = 4 * π * (2 - 2 * u / π) := rfl

/-- Simplified identity `β²(u) = 8 * (π - u)`. -/
@[simp]
theorem luttingerBetaSq_eq (u : ℝ) : luttingerBetaSq u = 8 * (π - u) := by
  rw [luttingerBetaSq_def]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- At `u = π / 2`, `β² = 4π` (the Luther–Emery free-fermion line). -/
theorem luttingerBetaSq_pi_div_two : luttingerBetaSq (π / 2) = 4 * π := by
  rw [luttingerBetaSq_eq]
  ring

/-- For `u < π / 2`, the sine-Gordon Luttinger parameter lies in the repulsive Thirring range
`4π < β² < 8π`. -/
theorem four_pi_lt_luttingerBetaSq {u : ℝ} (hu0 : 0 < u) (hu : u < π / 2) :
    4 * π < luttingerBetaSq u ∧ luttingerBetaSq u < 8 * π := by
  rw [luttingerBetaSq_eq]
  constructor <;> linarith

/-- The scaling exponent `γ(u) = π / (2 * u)`. -/
def scalingGamma (u : ℝ) : ℝ := π / (2 * u)

/-- Unfolding lemma for `scalingGamma`. -/
theorem scalingGamma_def (u : ℝ) : scalingGamma u = π / (2 * u) := rfl

/-- At `u = π / 2`, `γ(π / 2) = 1`. -/
@[simp]
theorem scalingGamma_pi_div_two : scalingGamma (π / 2) = 1 := by
  rw [scalingGamma_def]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

/-- In the regularized repulsive interval `π / 3 < u < π / 2`, we have `1 < γ < 3 / 2`. -/
theorem scalingGamma_mem_Ioo {u : ℝ} (hu1 : π / 3 < u) (hu2 : u < π / 2) :
    1 < scalingGamma u ∧ scalingGamma u < 3 / 2 := by
  rw [scalingGamma_def]
  have hu0 : 0 < u := lt_trans (by positivity) hu1
  constructor
  · rw [one_lt_div (by positivity)]
    linarith
  · rw [div_lt_div_iff₀ (by positivity) two_pos]
    linarith

/-- Key pole-ordering condition: `γ(u) < π / (π - u)` iff `π / 3 < u` (for `0 < u < π`). -/
theorem scalingGamma_lt_pi_div_pi_sub_iff {u : ℝ} (hu0 : 0 < u) (hupi : u < π) :
    scalingGamma u < π / (π - u) ↔ π / 3 < u := by
  rw [scalingGamma_def, div_lt_div_iff₀ (by positivity) (sub_pos.mpr hupi)]
  constructor
  · intro h
    nlinarith [Real.pi_pos]
  · intro h
    nlinarith [Real.pi_pos]

/-- The renormalized soliton charge `q(u) = π / (2 * (π - u))`. -/
def solitonCharge (u : ℝ) : ℝ := π / (2 * (π - u))

/-- Unfolding lemma for `solitonCharge`. -/
theorem solitonCharge_def (u : ℝ) : solitonCharge u = π / (2 * (π - u)) := rfl

/-- At the free-fermion point `u = π / 2`, the soliton charge is `q = 1`. -/
@[simp]
theorem solitonCharge_pi_div_two : solitonCharge (π / 2) = 1 := by
  rw [solitonCharge_def]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- For `0 < u < π`, the soliton charge `q(u)` is strictly positive. -/
theorem solitonCharge_pos {u : ℝ} (hu : u < π) : 0 < solitonCharge u := by
  rw [solitonCharge_def]
  exact div_pos Real.pi_pos (by linarith)

/-- In the repulsive regime `0 < u < π / 2`, `1 / 2 < q(u) < 1`. -/
theorem solitonCharge_mem_Ioo {u : ℝ} (hu0 : 0 < u) (hu2 : u < π / 2) :
    1 / 2 < solitonCharge u ∧ solitonCharge u < 1 := by
  rw [solitonCharge_def]
  have hpi : 0 < π - u := by linarith [Real.pi_pos]
  constructor
  · rw [div_lt_div_iff₀ two_pos (by positivity)]
    linarith [Real.pi_pos]
  · rw [div_lt_one (by positivity)]
    linarith [Real.pi_pos]

/-- The renormalized soliton mass `m(m₀, u, Λ)` from Eq. (\ref{mass}), defined as `|m₀|` at the
free-fermion point `u = π / 2` and `(|m₀| * γ / (π * (γ - 1))) * tan (π * γ) * exp (Λ * (1 - γ))`
otherwise. -/
def solitonMass (m₀ u Λ : ℝ) : ℝ :=
  if u = π / 2 then |m₀|
  else (|m₀| * scalingGamma u / (π * (scalingGamma u - 1))) *
    Real.tan (π * scalingGamma u) * Real.exp (Λ * (1 - scalingGamma u))

/-- Unfolding lemma for `solitonMass`. -/
theorem solitonMass_def (m₀ u Λ : ℝ) :
    solitonMass m₀ u Λ =
      if u = π / 2 then |m₀|
      else (|m₀| * scalingGamma u / (π * (scalingGamma u - 1))) *
        Real.tan (π * scalingGamma u) * Real.exp (Λ * (1 - scalingGamma u)) := rfl

/-- At the free-fermion point `u = π / 2`, `solitonMass m₀ (π / 2) Λ = |m₀|`. -/
@[simp]
theorem solitonMass_pi_div_two (m₀ Λ : ℝ) : solitonMass m₀ (π / 2) Λ = |m₀| := by
  simp [solitonMass_def]

/-- For `u ≠ π / 2`, `solitonMass` takes the explicit Thacker–Bergknoff form. -/
theorem solitonMass_of_ne {m₀ u Λ : ℝ} (hu : u ≠ π / 2) :
    solitonMass m₀ u Λ =
      (|m₀| * scalingGamma u / (π * (scalingGamma u - 1))) *
        Real.tan (π * scalingGamma u) * Real.exp (Λ * (1 - scalingGamma u)) := by
  simp [solitonMass_def, hu]

/-- In the regularized repulsive regime `π / 3 < u < π / 2` with `m₀ ≠ 0`, the renormalized
soliton mass `solitonMass m₀ u Λ` is strictly positive. -/
theorem solitonMass_pos {m₀ u Λ : ℝ} (hm₀ : m₀ ≠ 0) (hu1 : π / 3 < u) (hu2 : u < π / 2) :
    0 < solitonMass m₀ u Λ := by
  rw [solitonMass_of_ne hu2.ne]
  have hγ := scalingGamma_mem_Ioo hu1 hu2
  have htan : 0 < Real.tan (π * scalingGamma u) := by
    have hsin : Real.sin (π * scalingGamma u) < 0 := by
      have harg : π * scalingGamma u ∈ Set.Ioo π (3 * π / 2) := by
        constructor <;> nlinarith [Real.pi_pos, hγ.1, hγ.2]
      have harg' : π * scalingGamma u - π ∈ Set.Ioo 0 (π / 2) := by
        constructor <;> linarith [harg.1, harg.2]
      have hsin_pos : 0 < Real.sin (π * scalingGamma u - π) :=
        Real.sin_pos_of_pos_of_lt_pi harg'.1 (by linarith [harg'.2, Real.pi_pos])
      rw [Real.sin_sub_pi] at hsin_pos
      linarith
    have hcos : Real.cos (π * scalingGamma u) < 0 := by
      have harg : π * scalingGamma u - π ∈ Set.Ioo 0 (π / 2) := by
        constructor <;> nlinarith [Real.pi_pos, hγ.1, hγ.2]
      have hcos_pos : 0 < Real.cos (π * scalingGamma u - π) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [harg.1, Real.pi_pos], harg.2⟩
      rw [Real.cos_sub_pi] at hcos_pos
      linarith
    rw [Real.tan_eq_sin_div_cos]
    exact div_pos_of_neg_of_neg hsin hcos
  have hm_abs : 0 < |m₀| := abs_pos.mpr hm₀
  have hpref : 0 < |m₀| * scalingGamma u / (π * (scalingGamma u - 1)) := by
    refine div_pos (mul_pos hm_abs (by linarith [hγ.1])) ?_
    exact mul_pos Real.pi_pos (by linarith [hγ.1])
  exact mul_pos (mul_pos hpref htan) (Real.exp_pos _)

/-- Open boundary condition (`OBC`) phases `(φ, φ') = (φ_L + u - π/2, φ_R + u - π/2)`. -/
def obcPhases (u φL φR : ℝ) : ℝ × ℝ :=
  (φL + u - π / 2, φR + u - π / 2)

/-- Dual open boundary condition (`\widehat{OBC}`) phases `(φ_L + u + π/2, φ_R + u + π/2)`. -/
def dualObcPhases (u φL φR : ℝ) : ℝ × ℝ :=
  (φL + u + π / 2, φR + u + π / 2)

/-- Unfolding for `obcPhases`. -/
@[simp]
theorem obcPhases_def (u φL φR : ℝ) :
    obcPhases u φL φR = (φL + u - π / 2, φR + u - π / 2) := rfl

/-- Unfolding for `dualObcPhases`. -/
@[simp]
theorem dualObcPhases_def (u φL φR : ℝ) :
    dualObcPhases u φL φR = (φL + u + π / 2, φR + u + π / 2) := rfl

/-- Shifting the boundary fields `(φ_L, φ_R) ↦ (φ_L + π, φ_R + π)` maps `OBC` to dual `OBC`. -/
theorem obcPhases_add_pi (u φL φR : ℝ) :
    obcPhases u (φL + π) (φR + π) = dualObcPhases u φL φR := by
  ext <;> simp <;> ring

/-- Region I of boundary fields: `-u < φ < u`. -/
def InRegionI (u φ : ℝ) : Prop := -u < φ ∧ φ < u

/-- Unfolding lemma for `InRegionI`. -/
@[simp]
theorem inRegionI_iff (u φ : ℝ) : InRegionI u φ ↔ -u < φ ∧ φ < u := Iff.rfl

/-- Region II of boundary fields in `(-π, π]`: `(-π < φ ∧ φ < -(π - u)) ∨ (π - u < φ ∧ φ < π)`. -/
def InRegionII (u φ : ℝ) : Prop :=
  (-π < φ ∧ φ < -(π - u)) ∨ (π - u < φ ∧ φ < π)

/-- Unfolding lemma for `InRegionII`. -/
@[simp]
theorem inRegionII_iff (u φ : ℝ) :
    InRegionII u φ ↔ (-π < φ ∧ φ < -(π - u)) ∨ (π - u < φ ∧ φ < π) := Iff.rfl

/-- Shifting `φ ∈ (-u, u)` by `π` modulo `2π` (choosing `φ + π` for `φ < 0` and `φ - π` for
`0 < φ`, with `φ = 0` landing at `π`) maps Region I into Region II (when `φ ≠ 0`). -/
theorem inRegionII_shift_of_inRegionI {u φ : ℝ} (hI : InRegionI u φ) (h0 : φ ≠ 0) :
    InRegionII u (if φ < 0 then φ + π else φ - π) := by
  rw [inRegionI_iff] at hI
  rw [inRegionII_iff]
  rcases lt_or_gt_of_ne h0 with hlt | hgt
  · simp only [hlt, ↓reduceIte]
    right
    constructor <;> linarith
  · have hnot : ¬φ < 0 := not_lt_of_gt hgt
    simp only [hnot, ↓reduceIte]
    left
    constructor <;> linarith

/-- Bound-state energy `m_b = m * sin (γ(u) * φ)` from Eq. (\ref{bsenergy}). -/
def boundStateEnergy (m u φ : ℝ) : ℝ := m * Real.sin (scalingGamma u * φ)

/-- Unfolding lemma for `boundStateEnergy`. -/
theorem boundStateEnergy_def (m u φ : ℝ) :
    boundStateEnergy m u φ = m * Real.sin (scalingGamma u * φ) := rfl

/-- Bound-state energy is odd in the boundary field `φ`. -/
@[simp]
theorem boundStateEnergy_neg (m u φ : ℝ) :
    boundStateEnergy m u (-φ) = -boundStateEnergy m u φ := by
  simp [boundStateEnergy_def, Real.sin_neg]

/-- When `φ = 0`, the bound-state energy vanishes. -/
@[simp]
theorem boundStateEnergy_zero (m u : ℝ) : boundStateEnergy m u 0 = 0 := by
  simp [boundStateEnergy_def]

/-- Inside Region I (`-u < φ < u`) with `m > 0` and `u > 0`, the bound-state energy is strictly
below the soliton mass gap: `|m_b| < m`. -/
theorem abs_boundStateEnergy_lt {m u φ : ℝ} (hm : 0 < m) (hu : 0 < u) (hφ : InRegionI u φ) :
    |boundStateEnergy m u φ| < m := by
  rw [boundStateEnergy_def, abs_mul, abs_of_pos hm]
  have harg : |scalingGamma u * φ| < π / 2 := by
    rw [scalingGamma_def, abs_mul, abs_of_pos (by positivity)]
    have hphi : |φ| < u := abs_lt.mpr ((inRegionI_iff u φ).mp hφ)
    calc (π / (2 * u)) * |φ| < (π / (2 * u)) * u :=
          mul_lt_mul_of_pos_left hphi (by positivity)
      _ = π / 2 := by field_simp [hu.ne']
  have hsin : |Real.sin (scalingGamma u * φ)| < 1 := by
    have hle : |scalingGamma u * φ| ≤ π := le_trans harg.le (by linarith [Real.pi_pos])
    rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi hle]
    have hlt : Real.sin |scalingGamma u * φ| < Real.sin (π / 2) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (by linarith [Real.pi_pos, abs_nonneg (scalingGamma u * φ)]) (le_refl _) harg
    rwa [Real.sin_pi_div_two] at hlt
  nlinarith

/-- Energy of an `N`-particle Bethe state `E = ∑ j, m₀ * cosh (β j)` from Eq. (\ref{eneq}). -/
def mtEnergy {N : ℕ} (m₀ : ℝ) (β : Fin N → ℂ) : ℂ :=
  ∑ j : Fin N, (m₀ : ℂ) * Complex.cosh (β j)

/-- Unfolding lemma for `mtEnergy`. -/
theorem mtEnergy_def {N : ℕ} (m₀ : ℝ) (β : Fin N → ℂ) :
    mtEnergy m₀ β = ∑ j : Fin N, (m₀ : ℂ) * Complex.cosh (β j) := rfl

/-- Total energy is invariant under rapidity reflections `β j ↦ -β j`. -/
@[simp]
theorem mtEnergy_neg {N : ℕ} (m₀ : ℝ) (β : Fin N → ℂ) :
    mtEnergy m₀ (fun j ↦ -β j) = mtEnergy m₀ β := by
  simp [mtEnergy_def, Complex.cosh_neg]

/-- Shifting all rapidities onto the `iπ` line (`β j = α j + iπ`) negates the energy. -/
theorem mtEnergy_add_pi_mul_I {N : ℕ} (m₀ : ℝ) (α : Fin N → ℂ) :
    mtEnergy m₀ (fun j ↦ α j + Real.pi * Complex.I) = -mtEnergy m₀ α := by
  simp [mtEnergy_def, Complex.cosh_add_pi_mul_I, Finset.sum_neg_distrib]

/-- The four open mid-gap sub-phases `A₁, A₂, A₃, A₄` in the `(φ_L, φ_R)` square `(-u, u)²`. -/
inductive SubPhase : Type
  | A1 | A2 | A3 | A4
  deriving DecidableEq, Repr

/-- Membership predicate of `(φ_L, φ_R)` in a mid-gap sub-phase from Table I (`PRB.tex`). -/
def InSubPhase (u φL φR : ℝ) : SubPhase → Prop
  | .A1 => 0 < φL ∧ φL < u ∧ 0 < φR ∧ φR < u
  | .A2 => -u < φL ∧ φL < 0 ∧ 0 < φR ∧ φR < u
  | .A3 => -u < φL ∧ φL < 0 ∧ -u < φR ∧ φR < 0
  | .A4 => 0 < φL ∧ φL < u ∧ -u < φR ∧ φR < 0

/-- Charge conjugation maps `(φ_L, φ_R) ↦ (-φ_L, -φ_R)`, exchanging `A₁ ↔ A₃` and `A₂ ↔ A₄`. -/
def SubPhase.conj : SubPhase → SubPhase
  | .A1 => .A3
  | .A2 => .A4
  | .A3 => .A1
  | .A4 => .A2

/-- Charge conjugation on sub-phases is an involution. -/
@[simp]
theorem SubPhase.conj_conj (p : SubPhase) : p.conj.conj = p := by
  cases p <;> rfl

/-- Membership in `SubPhase` is equivariant under `(φ_L, φ_R) ↦ (-φ_L, -φ_R)`. -/
theorem inSubPhase_neg_iff (u φL φR : ℝ) (p : SubPhase) :
    InSubPhase u (-φL) (-φR) p.conj ↔ InSubPhase u φL φR p := by
  cases p <;> simp only [InSubPhase, SubPhase.conj] <;> constructor <;> intro h <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The four mid-gap states `|-1⟩`, `|0⟩_L`, `|0⟩_R`, `|+1⟩`. -/
inductive MidGapState : Type
  | ketNegOne
  | ketZeroL
  | ketZeroR
  | ketPosOne
  deriving DecidableEq, Repr

/-- Normal-ordered charge `𝒩 ∈ {-1, 0, +1}` after absorbing `(φ_L + φ_R) / (2π)`. -/
def MidGapState.charge : MidGapState → ℤ
  | .ketNegOne => -1
  | .ketZeroL => 0
  | .ketZeroR => 0
  | .ketPosOne => 1

/-- Number of localized boundary bound states `(n_L, n_R)` in Table II. -/
def MidGapState.boundStateCountL : MidGapState → ℕ
  | .ketNegOne => 0
  | .ketZeroL => 1
  | .ketZeroR => 0
  | .ketPosOne => 1

/-- Right-boundary bound state count `n_R ∈ {0, 1}`. -/
def MidGapState.boundStateCountR : MidGapState → ℕ
  | .ketNegOne => 0
  | .ketZeroL => 0
  | .ketZeroR => 1
  | .ketPosOne => 1

/-- Total fermionic parity `𝒫 = (-1)^𝒩` from Eq. (\ref{fermionicparity}). -/
def fermionicParity (n : ℤ) : ℤ := (-1) ^ n.natAbs

/-- Local boundary bound-state parity `𝒫_{L,R} = (-1)^{n_{L,R}}` from Eq. (\ref{bsparity}). -/
def localBoundaryParity (n : ℕ) : ℤ := (-1) ^ n

/-- The exact parity constraint `𝒫 = -𝒫_L 𝒫_R` across all four mid-gap states (Table II). -/
theorem midGapState_parity_constraint (s : MidGapState) :
    fermionicParity s.charge =
      -(localBoundaryParity s.boundStateCountL * localBoundaryParity s.boundStateCountR) := by
  cases s <;> decide

/-- Charge conjugation on mid-gap states: `|-1⟩ ↔ |+1⟩` and `|0⟩_L ↔ |0⟩_R`. -/
def MidGapState.conj : MidGapState → MidGapState
  | .ketNegOne => .ketPosOne
  | .ketZeroL => .ketZeroR
  | .ketZeroR => .ketZeroL
  | .ketPosOne => .ketNegOne

@[simp]
theorem MidGapState.conj_ketNegOne : MidGapState.ketNegOne.conj = .ketPosOne := rfl

@[simp]
theorem MidGapState.conj_ketZeroL : MidGapState.ketZeroL.conj = .ketZeroR := rfl

@[simp]
theorem MidGapState.conj_ketZeroR : MidGapState.ketZeroR.conj = .ketZeroL := rfl

@[simp]
theorem MidGapState.conj_ketPosOne : MidGapState.ketPosOne.conj = .ketNegOne := rfl

/-- Energy of a mid-gap state relative to `E_{|-1⟩}` from Eq. (\ref{MSenergies}). -/
def MidGapState.relEnergy (m u φL φR : ℝ) : MidGapState → ℝ
  | .ketNegOne => 0
  | .ketZeroL => boundStateEnergy m u φL
  | .ketZeroR => boundStateEnergy m u φR
  | .ketPosOne => boundStateEnergy m u φL + boundStateEnergy m u φR

@[simp]
theorem MidGapState.relEnergy_ketNegOne (m u φL φR : ℝ) :
    MidGapState.ketNegOne.relEnergy m u φL φR = 0 := rfl

@[simp]
theorem MidGapState.relEnergy_ketZeroL (m u φL φR : ℝ) :
    MidGapState.ketZeroL.relEnergy m u φL φR = boundStateEnergy m u φL := rfl

@[simp]
theorem MidGapState.relEnergy_ketZeroR (m u φL φR : ℝ) :
    MidGapState.ketZeroR.relEnergy m u φL φR = boundStateEnergy m u φR := rfl

@[simp]
theorem MidGapState.relEnergy_ketPosOne (m u φL φR : ℝ) :
    MidGapState.ketPosOne.relEnergy m u φL φR =
      boundStateEnergy m u φL + boundStateEnergy m u φR := rfl

end Papers.arxiv_2506_19771

end
