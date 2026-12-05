module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Razvan C. Fetecau and Hansol Park,
   "Ground states and phase transitions for an aggregation model with fast diffusion on sphere",
   arXiv:2512.18358 (v1), https://arxiv.org/abs/2512.18358v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18358.HFunction

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Singular-Part Equilibria, Critical Strength `κ₃`, and Phase Transitions

This module formalizes Section 3.2 of `arXiv:2512.18358v1` (Lemma 3.3 `\label{lem:alpha}`,
Equations `\eqref{eqn:find-alpha}`–`\eqref{eqn:kappa3}`, `\eqref{eqn:mu-alphak}`, and
Proposition 3.1 part b `\label{prop:bif}`): the singular-mass equation `f_κ(α) = g(α)`, the
inverted branch map `κ(α)`, the critical threshold `κ₃` and tangency weight `ᾱ`, exact solution
counts in cases ii) and iii), the canonical solution branches `α_κ` and `α̃_κ` with their
monotonicity, derivatives, and boundary limits, the Euler–Lagrange equilibrium properties of
`μ_{α_κ}` and `μ_{α̃_κ}`, and weak concentration `μ_{α_κ} → δ_{x₀}` as `κ → ∞`.

## Main declarations

* `Papers.arxiv_2512_18358.fKappa`, `gSing`, `kappaOfAlpha`, `alphaBar`, `kappa3`,
  `mixedEqMeasure`: algebraic functions (`\eqref{eqn:fg}`, `\eqref{eqn:alphac}`,
  `\eqref{eqn:kappa3}`) and measure-valued equilibria (`\eqref{eqn:mu-alpha-mod}`).
* `Papers.arxiv_2512_18358.alphaEq_iff_fKappa_eq_gSing`, `hasDerivAt_kappaOfAlpha`,
  `tendsto_kappaOfAlpha_nhdsLT_one`, `kappaOfAlpha_strictMonoOn_case_ii`,
  `kappaOfAlpha_strictAntiOn_Icc`, `kappaOfAlpha_strictMonoOn_Ico`, `kappa3_lt_kappa2`:
  equivalence with `\eqref{eqn:find-alpha}` and calculus of `κ(α)`.
* `Papers.arxiv_2512_18358.existsUnique_fKappa_eq_gSing_case_ii`,
  `not_exists_fKappa_eq_gSing_of_lt_kappa3_case_iii`, `fKappa_eq_gSing_at_kappa3_iff`,
  `existsUnique_lower_and_upper_fKappa_eq_gSing_case_iii`,
  `existsUnique_fKappa_eq_gSing_ge_kappa2_case_iii`: Lemma 3.3.
* `Papers.arxiv_2512_18358.alphaKappa`, `alphaTildeKappa`, `mixedEqKappa`, `mixedEqTildeKappa`,
  `hasDerivAt_alphaKappa_case_ii`, `hasDerivAt_alphaKappa_case_iii`,
  `hasDerivAt_alphaTildeKappa_case_iii`, `tendsto_integral_mixedEqKappa_atTop`: canonical branches,
  derivatives, limits, Euler–Lagrange stationarity, and concentration as `κ → ∞` (Prop 3.1b).

## Source correspondence

* `Sphere-fast_diffusion_Final.tex` (`arXiv:2512.18358v1`):
  `\label{eqn:find-alpha}`,
  and `\label{prop:bif}` part b.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_18358

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

local notation3 "E(" d ")" => EuclideanSpace ℝ (Fin (d + 1))
local notation3 "S(" d ")" => sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
local notation3 "dS(" d ")" => (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere

/-! ### Core definitions (`\eqref{eqn:fg}`, `\eqref{eqn:alphac}`, `\eqref{eqn:kappa3}`) -/

/-- Linear left-hand side `f_κ(α) = κ (s̄ + α (1 - s̄))` of `\eqref{eqn:alpha-fg}`
(`\eqref{eqn:fg}`). -/
def fKappa (d : ℕ) (m κ α : ℝ) : ℝ := κ * (sBar d m + α * (1 - sBar d m))

theorem fKappa_def (d : ℕ) (m κ α : ℝ) :
    fKappa d m κ α = κ * (sBar d m + α * (1 - sBar d m)) := by rfl

/-- Singular right-hand side `g(α) = (1 - α)^(m - 1) κ₂ s̄` of `\eqref{eqn:alpha-fg}`
(`\eqref{eqn:fg}`). -/
def gSing (d : ℕ) (m α : ℝ) : ℝ := (1 - α) ^ (m - 1) * kappa2 d m * sBar d m

theorem gSing_def (d : ℕ) (m α : ℝ) :
    gSing d m α = (1 - α) ^ (m - 1) * kappa2 d m * sBar d m := by rfl

/-- Interaction strength `κ(α) = (1 - α)^(m - 1) κ₂ s̄ / (s̄ + α (1 - s̄))` solving
`f_κ(α) = g(α)` for `α ∈ [0, 1)`. -/
def kappaOfAlpha (d : ℕ) (m α : ℝ) : ℝ :=
  (1 - α) ^ (m - 1) * kappa2 d m * sBar d m / (sBar d m + α * (1 - sBar d m))

theorem kappaOfAlpha_def (d : ℕ) (m α : ℝ) :
    kappaOfAlpha d m α =
      (1 - α) ^ (m - 1) * kappa2 d m * sBar d m / (sBar d m + α * (1 - sBar d m)) := by rfl

/-- Tangency Dirac weight `ᾱ = (1 - 2 s̄ + m s̄) / ((1 - s̄)(2 - m))` (`\eqref{eqn:alphac}`). -/
def alphaBar (d : ℕ) (m : ℝ) : ℝ :=
  (1 - 2 * sBar d m + m * sBar d m) / ((1 - sBar d m) * (2 - m))

theorem alphaBar_def (d : ℕ) (m : ℝ) :
    alphaBar d m = (1 - 2 * sBar d m + m * sBar d m) / ((1 - sBar d m) * (2 - m)) := by rfl

/-- Third critical interaction strength `κ₃ = κ₂ ((1 - m) s̄ / (1 - s̄)) (1 - ᾱ)^(m - 2)`
(`\eqref{eqn:kappa3}`). -/
def kappa3 (d : ℕ) (m : ℝ) : ℝ :=
  kappa2 d m * ((1 - m) * sBar d m / (1 - sBar d m)) * (1 - alphaBar d m) ^ (m - 2)

theorem kappa3_def (d : ℕ) (m : ℝ) :
    kappa3 d m =
      kappa2 d m * ((1 - m) * sBar d m / (1 - sBar d m)) * (1 - alphaBar d m) ^ (m - 2) := by rfl

/-- Measure-valued equilibrium `μ_α = α δ_{x₀} + (1 - α) ρ̄ dS` (`\eqref{eqn:mu-alpha-mod}`). -/
def mixedEqMeasure (d : ℕ) (m α : ℝ) (x₀ : S(d)) : Measure S(d) :=
  mixedSphereMeasure d α x₀ (singRegDensity d m x₀)

theorem mixedEqMeasure_def (d : ℕ) (m α : ℝ) (x₀ : S(d)) :
    mixedEqMeasure d m α x₀ = mixedSphereMeasure d α x₀ (singRegDensity d m x₀) := by rfl

/-! ### Private algebraic and monotonicity-inverse helpers -/

private lemma m_lt_one_of_lt_crit {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : m < 1 - 2 / (d : ℝ)) :
    m < 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  linarith [div_pos two_pos hd_pos]

private lemma denom_pos {d : ℕ} (hd : 1 ≤ d) {m α : ℝ} (hm : m < 1 - 2 / (d : ℝ))
    (hα : 0 ≤ α) : 0 < sBar d m + α * (1 - sBar d m) := by
  have hs0 := sBar_pos hd hm
  have hs1 := sBar_lt_one hd hm
  nlinarith

private lemma case_ii_m_pos {d : ℕ} (hd : 3 ≤ d) {m : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) : 0 < m := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdiv : 2 / ((d : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  linarith

private lemma case_iii_m_lt {d : ℕ} (hd : 3 ≤ d) {m : ℝ}
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) : m < 1 - 2 / (d : ℝ) := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlt : 2 / (d : ℝ) < 2 / ((d : ℝ) - 1) :=
    div_lt_div_of_pos_left two_pos (by linarith) (by linarith)
  linarith

private lemma continuousAt_of_strictMonoOn_leftInv {f g : ℝ → ℝ} {a b κ : ℝ}
    (hf : StrictMonoOn f (Ico a b)) {J : Set ℝ} (hJ : J ∈ 𝓝 κ)
    (hg_mem : ∀ t ∈ J, g t ∈ Ioo a b) (hg_inv : ∀ t ∈ J, f (g t) = t) :
    ContinuousAt g κ := by
  have hκJ : κ ∈ J := mem_of_mem_nhds hJ
  have hα : g κ ∈ Ioo a b := hg_mem κ hκJ
  rw [Metric.continuousAt_iff]
  intro ε hε
  let δ := min (min (g κ - a) (b - g κ) / 2) (ε / 2)
  have hδ : 0 < δ := lt_min (half_pos (lt_min (sub_pos.mpr hα.1) (sub_pos.mpr hα.2))) (half_pos hε)
  have hδ1 : δ < g κ - a := (min_le_left _ _).trans_lt (half_lt_self (lt_min (sub_pos.mpr hα.1)
    (sub_pos.mpr hα.2)) |>.trans_le (min_le_left _ _))
  have hδ2 : δ < b - g κ := (min_le_left _ _).trans_lt (half_lt_self (lt_min (sub_pos.mpr hα.1)
    (sub_pos.mpr hα.2)) |>.trans_le (min_le_right _ _))
  have hδ3 : δ < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  have hlo : f (g κ - δ) < κ := by
    have h : f (g κ - δ) < f (g κ) := hf ⟨by linarith, by linarith⟩ ⟨hα.1.le, hα.2⟩ (by linarith)
    rwa [hg_inv κ hκJ] at h
  have hhi : κ < f (g κ + δ) := by
    have h : f (g κ) < f (g κ + δ) := hf ⟨hα.1.le, hα.2⟩ ⟨by linarith, by linarith⟩ (by linarith)
    rwa [hg_inv κ hκJ] at h
  have hnhds : J ∩ Ioo (f (g κ - δ)) (f (g κ + δ)) ∈ 𝓝 κ :=
    inter_mem hJ (Ioo_mem_nhds hlo hhi)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨r, hr, fun t ht ↦ ?_⟩
  obtain ⟨htJ, htlo, hthi⟩ := hball ht
  have hgt := hg_mem t htJ
  have h1 : g κ - δ < g t := (hf.lt_iff_lt ⟨by linarith, by linarith⟩ ⟨hgt.1.le, hgt.2⟩).mp
    (by rwa [hg_inv t htJ])
  have h2 : g t < g κ + δ := (hf.lt_iff_lt ⟨hgt.1.le, hgt.2⟩ ⟨by linarith, by linarith⟩).mp
    (by rwa [hg_inv t htJ])
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma continuousAt_of_strictAntiOn_leftInv {f g : ℝ → ℝ} {a b κ : ℝ}
    (hf : StrictAntiOn f (Icc a b)) {J : Set ℝ} (hJ : J ∈ 𝓝 κ)
    (hg_mem : ∀ t ∈ J, g t ∈ Ioo a b) (hg_inv : ∀ t ∈ J, f (g t) = t) :
    ContinuousAt g κ := by
  have hκJ : κ ∈ J := mem_of_mem_nhds hJ
  have hα : g κ ∈ Ioo a b := hg_mem κ hκJ
  rw [Metric.continuousAt_iff]
  intro ε hε
  let δ := min (min (g κ - a) (b - g κ) / 2) (ε / 2)
  have hδ : 0 < δ := lt_min (half_pos (lt_min (sub_pos.mpr hα.1) (sub_pos.mpr hα.2))) (half_pos hε)
  have hδ1 : δ < g κ - a := (min_le_left _ _).trans_lt (half_lt_self (lt_min (sub_pos.mpr hα.1)
    (sub_pos.mpr hα.2)) |>.trans_le (min_le_left _ _))
  have hδ2 : δ < b - g κ := (min_le_left _ _).trans_lt (half_lt_self (lt_min (sub_pos.mpr hα.1)
    (sub_pos.mpr hα.2)) |>.trans_le (min_le_right _ _))
  have hδ3 : δ < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  have hlo : f (g κ + δ) < κ := by
    have h : f (g κ + δ) < f (g κ) := hf ⟨hα.1.le, hα.2.le⟩ ⟨by linarith, by linarith⟩ (by linarith)
    rwa [hg_inv κ hκJ] at h
  have hhi : κ < f (g κ - δ) := by
    have h : f (g κ) < f (g κ - δ) := hf ⟨by linarith, by linarith⟩ ⟨hα.1.le, hα.2.le⟩ (by linarith)
    rwa [hg_inv κ hκJ] at h
  have hnhds : J ∩ Ioo (f (g κ + δ)) (f (g κ - δ)) ∈ 𝓝 κ :=
    inter_mem hJ (Ioo_mem_nhds hlo hhi)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨r, hr, fun t ht ↦ ?_⟩
  obtain ⟨htJ, htlo, hthi⟩ := hball ht
  have hgt := hg_mem t htJ
  have h1 : g κ - δ < g t := (hf.lt_iff_gt ⟨hgt.1.le, hgt.2.le⟩ ⟨by linarith, by linarith⟩).mp
    (by rwa [hg_inv t htJ])
  have h2 : g t < g κ + δ := (hf.lt_iff_gt ⟨by linarith, by linarith⟩ ⟨hgt.1.le, hgt.2.le⟩).mp
    (by rwa [hg_inv t htJ])
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-! ### Equivalence with `\eqref{eqn:find-alpha}` and calculus of `kappaOfAlpha` -/

/-- Equivalence between `\eqref{eqn:find-alpha}` and `f_κ(α) = g(α)` (`\eqref{eqn:alpha-fg}`). -/
theorem alphaEq_iff_fKappa_eq_gSing {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / (d : ℝ)) (κ α : ℝ) :
    κ * (α + (1 - α) * sBar d m) = Metric.unitSphereArea d ^ (1 - m) *
        (m * (1 - α) ^ (m - 1) / (1 - m)) * thetaIntegral0 d (1 / (m - 1)) 1 ^ (1 - m) ↔
      fKappa d m κ α = gSing d m α := by
  rw [fKappa_def, gSing_def, show α + (1 - α) * sBar d m = sBar d m + α * (1 - sBar d m) by ring,
    show Metric.unitSphereArea d ^ (1 - m) * (m * (1 - α) ^ (m - 1) / (1 - m)) *
      thetaIntegral0 d (1 / (m - 1)) 1 ^ (1 - m) = (1 - α) ^ (m - 1) *
      (Metric.unitSphereArea d ^ (1 - m) * (m / (1 - m)) *
        thetaIntegral0 d (1 / (m - 1)) 1 ^ (1 - m)) by ring,
    ← kappa2_mul_sBar hd hm₀ hm, mul_assoc]

/-- For `α ≥ 0`, `f_κ(α) = g(α)` holds iff `κ(α) = κ`. -/
theorem fKappa_eq_gSing_iff_kappaOfAlpha_eq {d : ℕ} (hd : 1 ≤ d) {m κ α : ℝ}
    (hm : m < 1 - 2 / (d : ℝ)) (hα : 0 ≤ α) :
    fKappa d m κ α = gSing d m α ↔ kappaOfAlpha d m α = κ := by
  have hden := denom_pos hd hm hα
  rw [fKappa_def, gSing_def, kappaOfAlpha_def, div_eq_iff hden.ne', mul_comm κ, eq_comm]

/-- At `α = 0`, `κ(0) = κ₂`. -/
theorem kappaOfAlpha_zero {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : m < 1 - 2 / (d : ℝ)) :
    kappaOfAlpha d m 0 = kappa2 d m := by
  rw [kappaOfAlpha_def, sub_zero, Real.one_rpow, one_mul, zero_mul, add_zero,
    mul_div_cancel_right₀ _ (sBar_pos hd hm).ne']

/-- Strict positivity of `κ(α)` on `[0, 1)`. -/
theorem kappaOfAlpha_pos {d : ℕ} (hd : 1 ≤ d) {m α : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / (d : ℝ)) (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    0 < kappaOfAlpha d m α := by
  rw [kappaOfAlpha_def]
  exact div_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hα₁) _)
    (kappa2_pos hd hm₀ hm)) (sBar_pos hd hm)) (denom_pos hd hm hα₀)

/-- Continuity of `κ(α)` on `[0, 1)`. -/
theorem continuousOn_kappaOfAlpha {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : m < 1 - 2 / (d : ℝ)) :
    ContinuousOn (kappaOfAlpha d m) (Ico 0 1) := by
  rw [show kappaOfAlpha d m = fun α ↦
      (1 - α) ^ (m - 1) * kappa2 d m * sBar d m / (sBar d m + α * (1 - sBar d m)) from
      funext fun _ ↦ kappaOfAlpha_def d m _]
  have h1 : ContinuousOn (fun α : ℝ ↦ (1 - α) ^ (m - 1)) (Ico 0 1) :=
    (continuousOn_const.sub continuousOn_id).rpow_const fun α hα ↦ Or.inl (sub_pos.mpr hα.2).ne'
  exact ((h1.mul continuousOn_const).mul continuousOn_const).div
    (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
    fun α hα ↦ (denom_pos hd hm hα.1).ne'

/-- Blow-up `κ(α) → +∞` as `α ↗ 1`. -/
theorem tendsto_kappaOfAlpha_nhdsLT_one {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / (d : ℝ)) : Tendsto (kappaOfAlpha d m) (𝓝[<] 1) atTop := by
  have hm1 : 0 < 1 - m := sub_pos.mpr (m_lt_one_of_lt_crit hd hm)
  have hId : Tendsto (fun α : ℝ ↦ α) (𝓝[<] 1) (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h1sub : Tendsto (fun α : ℝ ↦ 1 - α) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hId; rwa [sub_self] at h)
      (eventually_of_mem self_mem_nhdsWithin fun α hα ↦ sub_pos.mpr hα)
  have hblow : Tendsto (fun α : ℝ ↦ (1 - α) ^ (m - 1)) (𝓝[<] 1) atTop := by
    have hpow : Tendsto (fun x : ℝ ↦ x ^ (m - 1)) (𝓝[>] 0) atTop :=
      ((tendsto_rpow_atTop hm1).comp tendsto_inv_nhdsGT_zero).congr'
        (eventually_of_mem self_mem_nhdsWithin fun x hx ↦ by
          simp only [comp_apply, Real.inv_rpow (mem_Ioi.mp hx).le,
            ← Real.rpow_neg (mem_Ioi.mp hx).le, neg_sub])
    exact hpow.comp h1sub
  have hden : Tendsto (fun α : ℝ ↦ sBar d m + α * (1 - sBar d m)) (𝓝[<] 1) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := sBar d m)).add
      (hId.mul (tendsto_const_nhds (x := 1 - sBar d m)))
    rwa [one_mul, add_sub_cancel] at h
  have hfac : Tendsto (fun α : ℝ ↦ kappa2 d m * sBar d m / (sBar d m + α * (1 - sBar d m)))
      (𝓝[<] 1) (𝓝 (kappa2 d m * sBar d m)) := by
    have h := (tendsto_const_nhds (x := kappa2 d m * sBar d m)).div hden one_ne_zero
    rwa [div_one] at h
  have hprod := hblow.atTop_mul_pos (mul_pos (kappa2_pos hd hm₀ hm) (sBar_pos hd hm)) hfac
  exact hprod.congr fun α ↦ by rw [kappaOfAlpha_def]; ring

/-- Exact derivative of `κ(α)` for `α ∈ [0, 1)`. -/
theorem hasDerivAt_kappaOfAlpha {d : ℕ} (hd : 1 ≤ d) {m α : ℝ} (hm : m < 1 - 2 / (d : ℝ))
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    HasDerivAt (kappaOfAlpha d m)
      (kappaOfAlpha d m α * ((2 - m) * (1 - sBar d m) * (α - alphaBar d m)) /
        ((1 - α) * (sBar d m + α * (1 - sBar d m)))) α := by
  have hm1 : m < 1 := m_lt_one_of_lt_crit hd hm
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have hden := denom_pos hd hm hα₀
  have hs1 : 0 < 1 - sBar d m := sub_pos.mpr (sBar_lt_one hd hm)
  have h2m : 0 < 2 - m := by linarith
  have hnum : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (m - 1) * kappa2 d m * sBar d m)
      ((-(m - 1) * (1 - α) ^ (m - 1 - 1)) * kappa2 d m * sBar d m) α := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (m - 1)) (-(m - 1) * (1 - α) ^ (m - 1 - 1)) α :=
      ((Real.hasDerivAt_rpow_const (p := m - 1) (Or.inl h1α.ne')).comp α
        ((hasDerivAt_id α).const_sub 1)).congr_deriv (by ring)
    exact (h1.mul_const (kappa2 d m)).mul_const (sBar d m)
  have hbot : HasDerivAt (fun t : ℝ ↦ sBar d m + t * (1 - sBar d m)) (1 - sBar d m) α :=
    ((hasDerivAt_const α (sBar d m)).add ((hasDerivAt_id α).mul_const (1 - sBar d m))).congr_deriv
      (by ring)
  have hq := (hnum.div hbot hden.ne').congr_of_eventuallyEq (Eventually.of_forall fun t ↦
    (kappaOfAlpha_def d m t).symm)
  refine hq.congr_deriv ?_
  have hrpow : (1 - α) ^ (m - 1 - 1) = (1 - α) ^ (m - 1) / (1 - α) := by
    rw [eq_div_iff h1α.ne', ← Real.rpow_add_one h1α.ne']; congr 1; ring
  rw [hrpow, kappaOfAlpha_def, alphaBar_def]
  field_simp [h1α.ne', hden.ne', hs1.ne', h2m.ne']
  ring

/-- Closed form `1 - ᾱ = (1 - m) / ((1 - s̄)(2 - m))`. -/
theorem one_sub_alphaBar {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : m < 1 - 2 / (d : ℝ)) :
    1 - alphaBar d m = (1 - m) / ((1 - sBar d m) * (2 - m)) := by
  have hs1 : 1 - sBar d m ≠ 0 := (sub_pos.mpr (sBar_lt_one hd hm)).ne'
  have h2m : 2 - m ≠ 0 := by linarith [m_lt_one_of_lt_crit hd hm]
  rw [alphaBar_def]
  field_simp [hs1, h2m]
  ring

/-- Upper bound `ᾱ < 1` for `d ≥ 1` and `m < 1 - 2 / d`. -/
theorem alphaBar_lt_one {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : m < 1 - 2 / (d : ℝ)) :
    alphaBar d m < 1 := by
  have hpos : 0 < 1 - alphaBar d m := by
    rw [one_sub_alphaBar hd hm]
    exact div_pos (sub_pos.mpr (m_lt_one_of_lt_crit hd hm))
      (mul_pos (sub_pos.mpr (sBar_lt_one hd hm)) (by linarith [m_lt_one_of_lt_crit hd hm]))
  linarith

/-- Evaluation `κ(ᾱ) = κ₃` (`\eqref{eqn:kappa3}`). -/
theorem kappaOfAlpha_alphaBar {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : m < 1 - 2 / (d : ℝ)) :
    kappaOfAlpha d m (alphaBar d m) = kappa3 d m := by
  have hm1 : m < 1 := m_lt_one_of_lt_crit hd hm
  have hs1 : 0 < 1 - sBar d m := sub_pos.mpr (sBar_lt_one hd hm)
  have h2m : 0 < 2 - m := by linarith
  have h1ab : 0 < 1 - alphaBar d m := sub_pos.mpr (alphaBar_lt_one hd hm)
  have hden : sBar d m + alphaBar d m * (1 - sBar d m) = 1 / (2 - m) := by
    rw [alphaBar_def]; field_simp [hs1.ne', h2m.ne']; ring
  have hrpow : (1 - alphaBar d m) ^ (m - 1) =
      (1 - alphaBar d m) ^ (m - 2) * (1 - alphaBar d m) := by
    rw [← Real.rpow_add_one h1ab.ne']; congr 1; ring
  rw [kappaOfAlpha_def, kappa3_def, hden, hrpow, one_sub_alphaBar hd hm]
  field_simp [hs1.ne', h2m.ne']

/-- Strict positivity `0 < κ₃` for `d ≥ 1` and `0 < m < 1 - 2 / d`. -/
theorem kappa3_pos {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm₀ : 0 < m) (hm : m < 1 - 2 / (d : ℝ)) :
    0 < kappa3 d m := by
  rw [kappa3_def]
  exact mul_pos (mul_pos (kappa2_pos hd hm₀ hm) (div_pos
    (mul_pos (sub_pos.mpr (m_lt_one_of_lt_crit hd hm)) (sBar_pos hd hm))
    (sub_pos.mpr (sBar_lt_one hd hm))))
    (Real.rpow_pos_of_pos (sub_pos.mpr (alphaBar_lt_one hd hm)) _)

/-- Unified strict monotonicity of `κ(α)` on `[max 0 ᾱ, 1)` for `d ≥ 1` and `0 < m < 1 - 2 / d`. -/
theorem kappaOfAlpha_strictMonoOn_max {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / (d : ℝ)) :
    StrictMonoOn (kappaOfAlpha d m) (Ico (max 0 (alphaBar d m)) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico _ _)
    ((continuousOn_kappaOfAlpha hd hm).mono (Ico_subset_Ico_left (le_max_left _ _))) fun α hα ↦ ?_
  rw [interior_Ico] at hα
  have hα0 : 0 ≤ α := (le_max_left _ _).trans hα.1.le
  have hab : alphaBar d m < α := (le_max_right _ _).trans_lt hα.1
  rw [(hasDerivAt_kappaOfAlpha hd hm hα0 hα.2).deriv]
  exact div_pos (mul_pos (kappaOfAlpha_pos hd hm₀ hm hα0 hα.2)
    (mul_pos (mul_pos (by linarith [m_lt_one_of_lt_crit hd hm])
      (sub_pos.mpr (sBar_lt_one hd hm))) (sub_pos.mpr hab)))
    (mul_pos (sub_pos.mpr hα.2) (denom_pos hd hm hα0))

/-- Slope comparison criterion (`1 < (2 - m) s̄ ↔ 1 - 2 / (d - 1) < m`) from Lemma 3.3. -/
theorem one_lt_two_sub_m_mul_sBar_iff {d : ℕ} (hd : 3 ≤ d) {m : ℝ} (hm : m < 1 - 2 / (d : ℝ)) :
    1 < (2 - m) * sBar d m ↔ 1 - 2 / ((d : ℝ) - 1) < m := by
  have hd1 : 1 ≤ d := by omega
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hden : 0 < (1 - m) * (d : ℝ) - 1 := by
    have h := (div_lt_iff₀ (Nat.cast_pos.mpr hd1 : (0 : ℝ) < (d : ℝ))).mp
      (by linarith : 2 / (d : ℝ) < 1 - m)
    linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  rw [sBar_def, mul_one_div, one_lt_div hden, sub_lt_iff_lt_add]
  constructor
  · intro h
    have h1 : 1 - m < 2 / ((d : ℝ) - 1) := (lt_div_iff₀ hd1_pos).mpr (by linarith)
    linarith
  · intro h
    have h1 : (1 - m) * ((d : ℝ) - 1) < 2 := (lt_div_iff₀ hd1_pos).mp (by linarith)
    linarith

/-- In Case ii (`1 - 2 / (d - 1) < m < 1 - 2 / d`), `ᾱ < 0`. -/
theorem alphaBar_neg {d : ℕ} (hd : 3 ≤ d) {m : ℝ} (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m)
    (hm₂ : m < 1 - 2 / (d : ℝ)) : alphaBar d m < 0 := by
  have hd1 : 1 ≤ d := by omega
  have h1 := (one_lt_two_sub_m_mul_sBar_iff hd hm₂).mpr hm₁
  rw [alphaBar_def]
  exact div_neg_of_neg_of_pos (by linarith)
    (mul_pos (sub_pos.mpr (sBar_lt_one hd1 hm₂)) (by linarith [m_lt_one_of_lt_crit hd1 hm₂]))

/-- In Case ii, `deriv (kappaOfAlpha d m) α > 0` on `[0, 1)`. -/
theorem deriv_kappaOfAlpha_pos_case_ii {d : ℕ} (hd : 3 ≤ d) {m α : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ))
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) : 0 < deriv (kappaOfAlpha d m) α := by
  have hd1 : 1 ≤ d := by omega
  have hm₀ := case_ii_m_pos hd hm₁
  rw [(hasDerivAt_kappaOfAlpha hd1 hm₂ hα₀ hα₁).deriv]
  exact div_pos (mul_pos (kappaOfAlpha_pos hd1 hm₀ hm₂ hα₀ hα₁)
    (mul_pos (mul_pos (by linarith [m_lt_one_of_lt_crit hd1 hm₂])
      (sub_pos.mpr (sBar_lt_one hd1 hm₂))) (by linarith [alphaBar_neg hd hm₁ hm₂])))
    (mul_pos (sub_pos.mpr hα₁) (denom_pos hd1 hm₂ hα₀))

/-- In Case ii, `κ(α)` is strictly increasing on `[0, 1)`. -/
theorem kappaOfAlpha_strictMonoOn_case_ii {d : ℕ} (hd : 3 ≤ d) {m : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ)) :
    StrictMonoOn (kappaOfAlpha d m) (Ico 0 1) := by
  have hmax : max 0 (alphaBar d m) = 0 := max_eq_left (alphaBar_neg hd hm₁ hm₂).le
  simpa only [hmax] using
    kappaOfAlpha_strictMonoOn_max (by omega : 1 ≤ d) (case_ii_m_pos hd hm₁) hm₂

/-- In Case iii (`m < 1 - 2 / (d - 1)` with `d ≥ 3`), `0 < ᾱ`. -/
theorem alphaBar_pos {d : ℕ} (hd : 3 ≤ d) {m : ℝ} (hm : m < 1 - 2 / ((d : ℝ) - 1)) :
    0 < alphaBar d m := by
  have hd1 : 1 ≤ d := by omega
  have hm₂ := case_iii_m_lt hd hm
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hden : 0 < (1 - m) * (d : ℝ) - 1 := by
    have h := (div_lt_iff₀ (Nat.cast_pos.mpr hd1 : (0 : ℝ) < (d : ℝ))).mp
      (by linarith : 2 / (d : ℝ) < 1 - m)
    linarith
  have h1 : (1 - m) * ((d : ℝ) - 1) > 2 := (div_lt_iff₀ (by linarith : (0 : ℝ) < (d : ℝ) - 1)).mp
    (by linarith)
  have hlt : (2 - m) * sBar d m < 1 := by
    rw [sBar_def, mul_one_div, div_lt_one hden]; linarith
  rw [alphaBar_def]
  exact div_pos (by linarith)
    (mul_pos (sub_pos.mpr (sBar_lt_one hd1 hm₂)) (by linarith [m_lt_one_of_lt_crit hd1 hm₂]))

/-- In Case iii, `κ(α)` is strictly decreasing on `[0, ᾱ]`. -/
theorem kappaOfAlpha_strictAntiOn_Icc {d : ℕ} (hd : 3 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) :
    StrictAntiOn (kappaOfAlpha d m) (Icc 0 (alphaBar d m)) := by
  have hd1 : 1 ≤ d := by omega
  have hm₂ := case_iii_m_lt hd hm
  have hab1 := alphaBar_lt_one hd1 hm₂
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    ((continuousOn_kappaOfAlpha hd1 hm₂).mono fun α hα ↦ ⟨hα.1, hα.2.trans_lt hab1⟩)
    fun α hα ↦ ?_
  rw [interior_Icc] at hα
  have hα₁ : α < 1 := hα.2.trans hab1
  rw [(hasDerivAt_kappaOfAlpha hd1 hm₂ hα.1.le hα₁).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (kappaOfAlpha_pos hd1 hm₀ hm₂ hα.1.le hα₁)
    (mul_neg_of_pos_of_neg (mul_pos (by linarith [m_lt_one_of_lt_crit hd1 hm₂])
      (sub_pos.mpr (sBar_lt_one hd1 hm₂))) (sub_neg.mpr hα.2)))
    (mul_pos (sub_pos.mpr hα₁) (denom_pos hd1 hm₂ hα.1.le))

/-- In Case iii, `κ(α)` is strictly increasing on `[ᾱ, 1)`. -/
theorem kappaOfAlpha_strictMonoOn_Ico {d : ℕ} (hd : 3 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) :
    StrictMonoOn (kappaOfAlpha d m) (Ico (alphaBar d m) 1) := by
  have hmax : max 0 (alphaBar d m) = alphaBar d m := max_eq_right (alphaBar_pos hd hm).le
  simpa only [hmax] using
    kappaOfAlpha_strictMonoOn_max (by omega : 1 ≤ d) hm₀ (case_iii_m_lt hd hm)

/-- In Case iii, `κ₃ < κ₂`. -/
theorem kappa3_lt_kappa2 {d : ℕ} (hd : 3 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) : kappa3 d m < kappa2 d m := by
  have hd1 : 1 ≤ d := by omega
  have hm₂ := case_iii_m_lt hd hm
  have hab0 := alphaBar_pos hd hm
  rw [← kappaOfAlpha_alphaBar hd1 hm₂, ← kappaOfAlpha_zero hd1 hm₂]
  exact kappaOfAlpha_strictAntiOn_Icc hd hm₀ hm ⟨le_rfl, hab0.le⟩ ⟨hab0.le, le_rfl⟩ hab0

/-! ### Lemma 3.3: Exact solution counts for `f_κ(α) = g(α)` -/

private lemma existsUnique_upper_kappaOfAlpha {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / (d : ℝ)) (hκ : kappaOfAlpha d m (max 0 (alphaBar d m)) < κ) :
    ∃! α, α ∈ Ioo (max 0 (alphaBar d m)) 1 ∧ kappaOfAlpha d m α = κ := by
  set α₀ := max 0 (alphaBar d m)
  have hα₀1 : α₀ < 1 := max_lt zero_lt_one (alphaBar_lt_one hd hm)
  have hmono := kappaOfAlpha_strictMonoOn_max hd hm₀ hm
  have hev : ∀ᶠ α in 𝓝[<] 1, α ∈ Ioo α₀ 1 ∧ κ < kappaOfAlpha d m α :=
    (eventually_of_mem (Ioo_mem_nhdsLT hα₀1) fun _ h ↦ h).and
      ((tendsto_kappaOfAlpha_nhdsLT_one hd hm₀ hm).eventually (eventually_gt_atTop κ))
  obtain ⟨b, hb_mem, hκb⟩ := hev.exists
  have hcont : ContinuousOn (kappaOfAlpha d m) (Icc α₀ b) :=
    (continuousOn_kappaOfAlpha hd hm).mono fun α hα ↦
      ⟨(le_max_left _ _).trans hα.1, hα.2.trans_lt hb_mem.2⟩
  obtain ⟨α, hαb, hαeq⟩ := intermediate_value_Ioo hb_mem.1.le hcont ⟨hκ, hκb⟩
  refine ⟨α, ⟨⟨hαb.1, hαb.2.trans hb_mem.2⟩, hαeq⟩, fun β ⟨hβ, hβeq⟩ ↦
    hmono.injOn ⟨hβ.1.le, hβ.2⟩ ⟨hαb.1.le, hαb.2.trans hb_mem.2⟩ (hβeq.trans hαeq.symm)⟩

/-- Lemma 3.3 (Case ii, subcritical): for `κ ≤ κ₂`, `f_κ(α) = g(α)` has no solution in `(0, 1)`. -/
theorem not_exists_fKappa_eq_gSing_of_le_kappa2_case_ii {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ)) (hκ : κ ≤ kappa2 d m) :
    ¬ ∃ α ∈ Ioo (0 : ℝ) 1, fKappa d m κ α = gSing d m α := by
  rintro ⟨α, hα, heq⟩
  have hd1 : 1 ≤ d := by omega
  rw [fKappa_eq_gSing_iff_kappaOfAlpha_eq hd1 hm₂ hα.1.le] at heq
  have hlt := kappaOfAlpha_strictMonoOn_case_ii hd hm₁ hm₂ ⟨le_rfl, zero_lt_one⟩
    ⟨hα.1.le, hα.2⟩ hα.1
  rw [kappaOfAlpha_zero hd1 hm₂, heq] at hlt
  linarith

/-- Lemma 3.3 (Case ii, supercritical): for `κ > κ₂`, `f_κ(α) = g(α)` has a unique solution in
`(0, 1)`. -/
theorem existsUnique_fKappa_eq_gSing_case_ii {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ)) (hκ : kappa2 d m < κ) :
    ∃! α, α ∈ Ioo (0 : ℝ) 1 ∧ fKappa d m κ α = gSing d m α := by
  have hd1 : 1 ≤ d := by omega
  have hmax : max 0 (alphaBar d m) = 0 := max_eq_left (alphaBar_neg hd hm₁ hm₂).le
  have hκ' : kappaOfAlpha d m (max 0 (alphaBar d m)) < κ := by
    rwa [hmax, kappaOfAlpha_zero hd1 hm₂]
  obtain ⟨α, ⟨hα, hαeq⟩, huniq⟩ :=
    existsUnique_upper_kappaOfAlpha hd1 (case_ii_m_pos hd hm₁) hm₂ hκ'
  rw [hmax] at hα
  refine ⟨α, ⟨hα, (fKappa_eq_gSing_iff_kappaOfAlpha_eq hd1 hm₂ hα.1.le).mpr hαeq⟩,
    fun β ⟨hβ, hβeq⟩ ↦ huniq β ⟨by rwa [hmax],
      (fKappa_eq_gSing_iff_kappaOfAlpha_eq hd1 hm₂ hβ.1.le).mp hβeq⟩⟩

/-- Lemma 3.3 (Case iii, subcritical): for `κ < κ₃`, `f_κ(α) = g(α)` has no solution in `(0, 1)`. -/
theorem not_exists_fKappa_eq_gSing_of_lt_kappa3_case_iii {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ}
    (hm₀ : 0 < m) (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hκ : κ < kappa3 d m) :
    ¬ ∃ α ∈ Ioo (0 : ℝ) 1, fKappa d m κ α = gSing d m α := by
  rintro ⟨α, hα, heq⟩
  have hd1 : 1 ≤ d := by omega
  have hm₂ := case_iii_m_lt hd hm
  have hab0 := alphaBar_pos hd hm
  rw [fKappa_eq_gSing_iff_kappaOfAlpha_eq hd1 hm₂ hα.1.le] at heq
  rcases le_or_gt α (alphaBar d m) with hle | hgt
  · have h := (kappaOfAlpha_strictAntiOn_Icc hd hm₀ hm).antitoneOn ⟨hα.1.le, hle⟩
      ⟨hab0.le, le_rfl⟩ hle
    rw [kappaOfAlpha_alphaBar hd1 hm₂, heq] at h; linarith
  · have h := (kappaOfAlpha_strictMonoOn_Ico hd hm₀ hm).monotoneOn
      ⟨le_rfl, alphaBar_lt_one hd1 hm₂⟩ ⟨hgt.le, hα.2⟩ hgt.le
    rw [kappaOfAlpha_alphaBar hd1 hm₂, heq] at h; linarith

/-- Lemma 3.3 (Case iii, tangency `κ = κ₃`): `ᾱ` is the unique solution in `(0, 1)`. -/
theorem fKappa_eq_gSing_at_kappa3_iff {d : ℕ} (hd : 3 ≤ d) {m α : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) :
    (α ∈ Ioo (0 : ℝ) 1 ∧ fKappa d m (kappa3 d m) α = gSing d m α) ↔ α = alphaBar d m := by
  have hd1 : 1 ≤ d := by omega
  have hm₂ := case_iii_m_lt hd hm
  have hab0 := alphaBar_pos hd hm
  have hab1 := alphaBar_lt_one hd1 hm₂
  constructor
  · rintro ⟨hα, heq⟩
    rw [fKappa_eq_gSing_iff_kappaOfAlpha_eq hd1 hm₂ hα.1.le] at heq
    rcases lt_trichotomy α (alphaBar d m) with hlt | rfl | hgt
    · have h := kappaOfAlpha_strictAntiOn_Icc hd hm₀ hm ⟨hα.1.le, hlt.le⟩ ⟨hab0.le, le_rfl⟩ hlt
      rw [kappaOfAlpha_alphaBar hd1 hm₂, heq] at h; exact absurd h (lt_irrefl _)
    · rfl
    · have h := kappaOfAlpha_strictMonoOn_Ico hd hm₀ hm ⟨le_rfl, hab1⟩ ⟨hgt.le, hα.2⟩ hgt
      rw [kappaOfAlpha_alphaBar hd1 hm₂, heq] at h; exact absurd h (lt_irrefl _)
  · rintro rfl
    exact ⟨⟨hab0, hab1⟩, (fKappa_eq_gSing_iff_kappaOfAlpha_eq hd1 hm₂ hab0.le).mpr
      (kappaOfAlpha_alphaBar hd1 hm₂)⟩

/-- Lemma 3.3 (Case iii, bistable regime `κ₃ < κ < κ₂`): unique lower solution in `(0, ᾱ)` and
unique upper solution in `(ᾱ, 1)`, which are the only solutions in `(0, 1)`. -/
theorem existsUnique_lower_and_upper_fKappa_eq_gSing_case_iii {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ}
    (hm₀ : 0 < m) (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hκ₃ : kappa3 d m < κ) (hκ₂ : κ < kappa2 d m) :
    (∃! α₁, α₁ ∈ Ioo (0 : ℝ) (alphaBar d m) ∧ fKappa d m κ α₁ = gSing d m α₁) ∧
    (∃! α₂, α₂ ∈ Ioo (alphaBar d m) 1 ∧ fKappa d m κ α₂ = gSing d m α₂) ∧
    ∀ α ∈ Ioo (0 : ℝ) 1, fKappa d m κ α = gSing d m α →
      α ∈ Ioo (0 : ℝ) (alphaBar d m) ∨ α ∈ Ioo (alphaBar d m) 1 := by
  have hd1 : 1 ≤ d := by omega
  have hm₂ := case_iii_m_lt hd hm
  have hab0 := alphaBar_pos hd hm
  have hab1 := alphaBar_lt_one hd1 hm₂
  have hanti := kappaOfAlpha_strictAntiOn_Icc hd hm₀ hm
  have hcont : ContinuousOn (kappaOfAlpha d m) (Icc 0 (alphaBar d m)) :=
    (continuousOn_kappaOfAlpha hd1 hm₂).mono fun α hα ↦ ⟨hα.1, hα.2.trans_lt hab1⟩
  have hmem : κ ∈ Ioo (kappaOfAlpha d m (alphaBar d m)) (kappaOfAlpha d m 0) := by
    rw [kappaOfAlpha_alphaBar hd1 hm₂, kappaOfAlpha_zero hd1 hm₂]; exact ⟨hκ₃, hκ₂⟩
  obtain ⟨α₁, hα₁, hα₁eq⟩ := intermediate_value_Ioo' hab0.le hcont hmem
  have hlower : ∃! α₁, α₁ ∈ Ioo (0 : ℝ) (alphaBar d m) ∧ fKappa d m κ α₁ = gSing d m α₁ :=
    ⟨α₁, ⟨hα₁, (fKappa_eq_gSing_iff_kappaOfAlpha_eq hd1 hm₂ hα₁.1.le).mpr hα₁eq⟩,
      fun β ⟨hβ, hβeq⟩ ↦ hanti.injOn ⟨hβ.1.le, hβ.2.le⟩ ⟨hα₁.1.le, hα₁.2.le⟩
        (((fKappa_eq_gSing_iff_kappaOfAlpha_eq hd1 hm₂ hβ.1.le).mp hβeq).trans hα₁eq.symm)⟩
  have hmax : max 0 (alphaBar d m) = alphaBar d m := max_eq_right hab0.le
  have hκ' : kappaOfAlpha d m (max 0 (alphaBar d m)) < κ := by
    rwa [hmax, kappaOfAlpha_alphaBar hd1 hm₂]
  obtain ⟨α₂, ⟨hα₂, hα₂eq⟩, huniq₂⟩ := existsUnique_upper_kappaOfAlpha hd1 hm₀ hm₂ hκ'
  rw [hmax] at hα₂
  have hupper : ∃! α₂, α₂ ∈ Ioo (alphaBar d m) 1 ∧ fKappa d m κ α₂ = gSing d m α₂ :=
    ⟨α₂, ⟨hα₂, (fKappa_eq_gSing_iff_kappaOfAlpha_eq hd1 hm₂ (hab0.trans hα₂.1).le).mpr hα₂eq⟩,
      fun β ⟨hβ, hβeq⟩ ↦ huniq₂ β ⟨by rwa [hmax],
        (fKappa_eq_gSing_iff_kappaOfAlpha_eq hd1 hm₂ (hab0.trans hβ.1).le).mp hβeq⟩⟩
  refine ⟨hlower, hupper, fun α hα heq ↦ ?_⟩
  rcases lt_trichotomy α (alphaBar d m) with hlt | rfl | hgt
  · exact Or.inl ⟨hα.1, hlt⟩
  · rw [fKappa_eq_gSing_iff_kappaOfAlpha_eq hd1 hm₂ hab0.le, kappaOfAlpha_alphaBar hd1 hm₂] at heq
    exact absurd heq hκ₃.ne
  · exact Or.inr ⟨hgt, hα.2⟩

/-- In Case iii, for `κ ≥ κ₂`, any solution `α ∈ (0, 1)` of `f_κ(α) = g(α)` satisfies `ᾱ < α`. -/
theorem alphaBar_lt_of_fKappa_eq_gSing_ge_kappa2_case_iii {d : ℕ} (hd : 3 ≤ d) {m κ α : ℝ}
    (hm₀ : 0 < m) (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hκ : kappa2 d m ≤ κ)
    (hα : α ∈ Ioo (0 : ℝ) 1) (heq : fKappa d m κ α = gSing d m α) : alphaBar d m < α := by
  have hd1 : 1 ≤ d := by omega
  have hm₂ := case_iii_m_lt hd hm
  by_contra hle
  push Not at hle
  rw [fKappa_eq_gSing_iff_kappaOfAlpha_eq hd1 hm₂ hα.1.le] at heq
  have hlt := kappaOfAlpha_strictAntiOn_Icc hd hm₀ hm ⟨le_rfl, (alphaBar_pos hd hm).le⟩
    ⟨hα.1.le, hle⟩ hα.1
  rw [kappaOfAlpha_zero hd1 hm₂, heq] at hlt
  linarith

/-- Lemma 3.3 (Case iii, `κ ≥ κ₂`): unique solution in `(0, 1)` of `f_κ(α) = g(α)` (which lies
in `(ᾱ, 1)`). -/
theorem existsUnique_fKappa_eq_gSing_ge_kappa2_case_iii {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ}
    (hm₀ : 0 < m) (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hκ : kappa2 d m ≤ κ) :
    ∃! α, α ∈ Ioo (0 : ℝ) 1 ∧ fKappa d m κ α = gSing d m α := by
  have hd1 : 1 ≤ d := by omega
  have hm₂ := case_iii_m_lt hd hm
  have hab0 := alphaBar_pos hd hm
  have hmax : max 0 (alphaBar d m) = alphaBar d m := max_eq_right hab0.le
  have hκ' : kappaOfAlpha d m (max 0 (alphaBar d m)) < κ := by
    rw [hmax, kappaOfAlpha_alphaBar hd1 hm₂]
    exact (kappa3_lt_kappa2 hd hm₀ hm).trans_le hκ
  obtain ⟨α, ⟨hα, hαeq⟩, huniq⟩ := existsUnique_upper_kappaOfAlpha hd1 hm₀ hm₂ hκ'
  rw [hmax] at hα
  refine ⟨α, ⟨⟨hab0.trans hα.1, hα.2⟩,
      (fKappa_eq_gSing_iff_kappaOfAlpha_eq hd1 hm₂ (hab0.trans hα.1).le).mpr hαeq⟩,
    fun β ⟨hβ, hβeq⟩ ↦ ?_⟩
  have hβab := alphaBar_lt_of_fKappa_eq_gSing_ge_kappa2_case_iii hd hm₀ hm hκ hβ hβeq
  exact huniq β ⟨by rw [hmax]; exact ⟨hβab, hβ.2⟩,
    (fKappa_eq_gSing_iff_kappaOfAlpha_eq hd1 hm₂ hβ.1.le).mp hβeq⟩

/-! ### Canonical solution branches `α_κ`, `α̃_κ` and measure-valued equilibria -/

/-- Upper singular-weight branch `α_κ ∈ [max 0 ᾱ, 1)` solving `f_κ(α) = g(α)`. -/
def alphaKappa (d : ℕ) (m κ : ℝ) : ℝ :=
  Classical.epsilon fun α ↦ α ∈ Ico (max 0 (alphaBar d m)) 1 ∧ fKappa d m κ α = gSing d m α

theorem alphaKappa_def (d : ℕ) (m κ : ℝ) :
    alphaKappa d m κ = Classical.epsilon fun α ↦
      α ∈ Ico (max 0 (alphaBar d m)) 1 ∧ fKappa d m κ α = gSing d m α := by rfl

/-- Lower singular-weight branch `α̃_κ ∈ [0, ᾱ]` solving `f_κ(α) = g(α)` in Case iii. -/
def alphaTildeKappa (d : ℕ) (m κ : ℝ) : ℝ :=
  Classical.epsilon fun α ↦ α ∈ Icc 0 (alphaBar d m) ∧ fKappa d m κ α = gSing d m α

theorem alphaTildeKappa_def (d : ℕ) (m κ : ℝ) :
    alphaTildeKappa d m κ =
      Classical.epsilon fun α ↦ α ∈ Icc 0 (alphaBar d m) ∧ fKappa d m κ α = gSing d m α := by rfl

/-- Measure-valued equilibrium `μ_{α_κ}` along the upper branch (`\eqref{eqn:mu-alphak}`). -/
def mixedEqKappa (d : ℕ) (m κ : ℝ) (x₀ : S(d)) : Measure S(d) :=
  mixedEqMeasure d m (alphaKappa d m κ) x₀

theorem mixedEqKappa_def (d : ℕ) (m κ : ℝ) (x₀ : S(d)) :
    mixedEqKappa d m κ x₀ = mixedEqMeasure d m (alphaKappa d m κ) x₀ := by rfl

/-- Measure-valued equilibrium `μ_{α̃_κ}` along the lower branch in Case iii. -/
def mixedEqTildeKappa (d : ℕ) (m κ : ℝ) (x₀ : S(d)) : Measure S(d) :=
  mixedEqMeasure d m (alphaTildeKappa d m κ) x₀

theorem mixedEqTildeKappa_def (d : ℕ) (m κ : ℝ) (x₀ : S(d)) :
    mixedEqTildeKappa d m κ x₀ = mixedEqMeasure d m (alphaTildeKappa d m κ) x₀ := by rfl

private lemma alphaKappa_spec_general {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / (d : ℝ)) (hκ : kappaOfAlpha d m (max 0 (alphaBar d m)) ≤ κ) :
    alphaKappa d m κ ∈ Ico (max 0 (alphaBar d m)) 1 ∧
      fKappa d m κ (alphaKappa d m κ) = gSing d m (alphaKappa d m κ) := by
  have hex : ∃ α, α ∈ Ico (max 0 (alphaBar d m)) 1 ∧ fKappa d m κ α = gSing d m α := by
    rcases hκ.eq_or_lt with rfl | hlt
    · exact ⟨max 0 (alphaBar d m), ⟨le_rfl, max_lt zero_lt_one (alphaBar_lt_one hd hm)⟩,
        (fKappa_eq_gSing_iff_kappaOfAlpha_eq hd hm (le_max_left _ _)).mpr rfl⟩
    · obtain ⟨α, ⟨hα, hαeq⟩, _⟩ := existsUnique_upper_kappaOfAlpha hd hm₀ hm hlt
      exact ⟨α, ⟨hα.1.le, hα.2⟩,
        (fKappa_eq_gSing_iff_kappaOfAlpha_eq hd hm ((le_max_left _ _).trans hα.1.le)).mpr hαeq⟩
  exact Classical.epsilon_spec hex

private lemma kappaOfAlpha_alphaKappa_general {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / (d : ℝ)) (hκ : kappaOfAlpha d m (max 0 (alphaBar d m)) ≤ κ) :
    kappaOfAlpha d m (alphaKappa d m κ) = κ := by
  obtain ⟨hmem, heq⟩ := alphaKappa_spec_general hd hm₀ hm hκ
  exact (fKappa_eq_gSing_iff_kappaOfAlpha_eq hd hm ((le_max_left _ _).trans hmem.1)).mp heq

private lemma alphaKappa_eq_of_mem_Ico {d : ℕ} (hd : 1 ≤ d) {m κ α : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / (d : ℝ)) (hα : α ∈ Ico (max 0 (alphaBar d m)) 1)
    (heq : fKappa d m κ α = gSing d m α) : alphaKappa d m κ = α := by
  have hmono := kappaOfAlpha_strictMonoOn_max hd hm₀ hm
  have hκeq : kappaOfAlpha d m α = κ :=
    (fKappa_eq_gSing_iff_kappaOfAlpha_eq hd hm ((le_max_left _ _).trans hα.1)).mp heq
  have hκle : kappaOfAlpha d m (max 0 (alphaBar d m)) ≤ κ := by
    rw [← hκeq]
    exact hmono.monotoneOn ⟨le_rfl, max_lt zero_lt_one (alphaBar_lt_one hd hm)⟩ hα hα.1
  obtain ⟨hmem, hfeq⟩ := alphaKappa_spec_general hd hm₀ hm hκle
  exact hmono.injOn hmem hα (((fKappa_eq_gSing_iff_kappaOfAlpha_eq hd hm
    ((le_max_left _ _).trans hmem.1)).mp hfeq).trans hκeq.symm)

/-- In Case ii, for `κ > κ₂`, `α_κ ∈ (0, 1)`. -/
theorem alphaKappa_mem_Ioo_case_ii {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ)) (hκ : kappa2 d m < κ) :
    alphaKappa d m κ ∈ Ioo (0 : ℝ) 1 := by
  have hd1 : 1 ≤ d := by omega
  have hmax : max 0 (alphaBar d m) = 0 := max_eq_left (alphaBar_neg hd hm₁ hm₂).le
  have hκ' : kappaOfAlpha d m (max 0 (alphaBar d m)) ≤ κ := by
    rw [hmax, kappaOfAlpha_zero hd1 hm₂]; exact hκ.le
  obtain ⟨hmem, _⟩ := alphaKappa_spec_general hd1 (case_ii_m_pos hd hm₁) hm₂ hκ'
  have hkeq := kappaOfAlpha_alphaKappa_general hd1 (case_ii_m_pos hd hm₁) hm₂ hκ'
  rw [hmax] at hmem
  refine ⟨lt_of_le_of_ne hmem.1 fun h0 ↦ ?_, hmem.2⟩
  rw [← h0, kappaOfAlpha_zero hd1 hm₂] at hkeq; linarith

/-- In Case ii, for `κ ≥ κ₂`, `f_κ(α_κ) = g(α_κ)`. -/
theorem fKappa_alphaKappa_eq_gSing_case_ii {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ)) (hκ : kappa2 d m ≤ κ) :
    fKappa d m κ (alphaKappa d m κ) = gSing d m (alphaKappa d m κ) := by
  have hd1 : 1 ≤ d := by omega
  have hmax : max 0 (alphaBar d m) = 0 := max_eq_left (alphaBar_neg hd hm₁ hm₂).le
  exact (alphaKappa_spec_general hd1 (case_ii_m_pos hd hm₁) hm₂
    (by rwa [hmax, kappaOfAlpha_zero hd1 hm₂])).2

/-- In Case ii, for `κ ≥ κ₂`, `κ(α_κ) = κ`. -/
theorem kappaOfAlpha_alphaKappa_case_ii {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ)) (hκ : kappa2 d m ≤ κ) :
    kappaOfAlpha d m (alphaKappa d m κ) = κ := by
  have hd1 : 1 ≤ d := by omega
  have hmax : max 0 (alphaBar d m) = 0 := max_eq_left (alphaBar_neg hd hm₁ hm₂).le
  exact kappaOfAlpha_alphaKappa_general hd1 (case_ii_m_pos hd hm₁) hm₂
    (by rwa [hmax, kappaOfAlpha_zero hd1 hm₂])

/-- In Case ii, at `κ = κ₂`, `α_{κ₂} = 0`. -/
theorem alphaKappa_kappa2_case_ii {d : ℕ} (hd : 3 ≤ d) {m : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ)) :
    alphaKappa d m (kappa2 d m) = 0 := by
  have hd1 : 1 ≤ d := by omega
  have hmax : max 0 (alphaBar d m) = 0 := max_eq_left (alphaBar_neg hd hm₁ hm₂).le
  exact alphaKappa_eq_of_mem_Ico hd1 (case_ii_m_pos hd hm₁) hm₂
    (by rw [hmax]; exact ⟨le_rfl, one_pos⟩)
    ((fKappa_eq_gSing_iff_kappaOfAlpha_eq hd1 hm₂ le_rfl).mpr (kappaOfAlpha_zero hd1 hm₂))

/-- In Case iii, for `κ ≥ κ₃`, `α_κ ∈ [ᾱ, 1)`. -/
theorem alphaKappa_mem_Ico_case_iii {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hκ : kappa3 d m ≤ κ) :
    alphaKappa d m κ ∈ Ico (alphaBar d m) 1 := by
  have hd1 : 1 ≤ d := by omega
  have hm₂ := case_iii_m_lt hd hm
  have hmax : max 0 (alphaBar d m) = alphaBar d m := max_eq_right (alphaBar_pos hd hm).le
  simpa only [hmax] using (alphaKappa_spec_general hd1 hm₀ hm₂
    (by rwa [hmax, kappaOfAlpha_alphaBar hd1 hm₂])).1

/-- In Case iii, for `κ > κ₃`, `α_κ ∈ (ᾱ, 1)`. -/
theorem alphaKappa_mem_Ioo_case_iii {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hκ : kappa3 d m < κ) :
    alphaKappa d m κ ∈ Ioo (alphaBar d m) 1 := by
  have hd1 : 1 ≤ d := by omega
  have hm₂ := case_iii_m_lt hd hm
  have hmem := alphaKappa_mem_Ico_case_iii hd hm₀ hm hκ.le
  have hmax : max 0 (alphaBar d m) = alphaBar d m := max_eq_right (alphaBar_pos hd hm).le
  have hκ' : kappaOfAlpha d m (max 0 (alphaBar d m)) ≤ κ := by
    rw [hmax, kappaOfAlpha_alphaBar hd1 hm₂]; exact hκ.le
  have hkeq := kappaOfAlpha_alphaKappa_general hd1 hm₀ hm₂ hκ'
  refine ⟨lt_of_le_of_ne hmem.1 fun h0 ↦ ?_, hmem.2⟩
  rw [← h0, kappaOfAlpha_alphaBar hd1 hm₂] at hkeq; linarith

/-- In Case iii, for `κ ≥ κ₃`, `f_κ(α_κ) = g(α_κ)`. -/
theorem fKappa_alphaKappa_eq_gSing_case_iii {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hκ : kappa3 d m ≤ κ) :
    fKappa d m κ (alphaKappa d m κ) = gSing d m (alphaKappa d m κ) := by
  have hd1 : 1 ≤ d := by omega
  have hm₂ := case_iii_m_lt hd hm
  have hmax : max 0 (alphaBar d m) = alphaBar d m := max_eq_right (alphaBar_pos hd hm).le
  exact (alphaKappa_spec_general hd1 hm₀ hm₂ (by rwa [hmax, kappaOfAlpha_alphaBar hd1 hm₂])).2

/-- In Case iii, for `κ ≥ κ₃`, `κ(α_κ) = κ`. -/
theorem kappaOfAlpha_alphaKappa_case_iii {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hκ : kappa3 d m ≤ κ) :
    kappaOfAlpha d m (alphaKappa d m κ) = κ := by
  have hd1 : 1 ≤ d := by omega
  have hm₂ := case_iii_m_lt hd hm
  have hmax : max 0 (alphaBar d m) = alphaBar d m := max_eq_right (alphaBar_pos hd hm).le
  exact kappaOfAlpha_alphaKappa_general hd1 hm₀ hm₂ (by rwa [hmax, kappaOfAlpha_alphaBar hd1 hm₂])

/-- In Case iii, at `κ = κ₃`, `α_{κ₃} = ᾱ`. -/
theorem alphaKappa_kappa3_case_iii {d : ℕ} (hd : 3 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) : alphaKappa d m (kappa3 d m) = alphaBar d m := by
  have hd1 : 1 ≤ d := by omega
  have hm₂ := case_iii_m_lt hd hm
  have hab0 := alphaBar_pos hd hm
  have hmax : max 0 (alphaBar d m) = alphaBar d m := max_eq_right hab0.le
  exact alphaKappa_eq_of_mem_Ico hd1 hm₀ hm₂
    (by rw [hmax]; exact ⟨le_rfl, alphaBar_lt_one hd1 hm₂⟩)
    ((fKappa_eq_gSing_iff_kappaOfAlpha_eq hd1 hm₂ hab0.le).mpr (kappaOfAlpha_alphaBar hd1 hm₂))

private lemma alphaTildeKappa_spec {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hκ₃ : kappa3 d m ≤ κ) (hκ₂ : κ ≤ kappa2 d m) :
    alphaTildeKappa d m κ ∈ Icc (0 : ℝ) (alphaBar d m) ∧
      fKappa d m κ (alphaTildeKappa d m κ) = gSing d m (alphaTildeKappa d m κ) := by
  have hd1 : 1 ≤ d := by omega
  have hm₂ := case_iii_m_lt hd hm
  have hab0 := alphaBar_pos hd hm
  have hex : ∃ α, α ∈ Icc (0 : ℝ) (alphaBar d m) ∧ fKappa d m κ α = gSing d m α := by
    rcases hκ₃.eq_or_lt with rfl | hlt₃
    · exact ⟨alphaBar d m, ⟨hab0.le, le_rfl⟩,
        (fKappa_eq_gSing_iff_kappaOfAlpha_eq hd1 hm₂ hab0.le).mpr (kappaOfAlpha_alphaBar hd1 hm₂)⟩
    · rcases hκ₂.eq_or_lt with rfl | hlt₂
      · exact ⟨0, ⟨le_rfl, hab0.le⟩,
          (fKappa_eq_gSing_iff_kappaOfAlpha_eq hd1 hm₂ le_rfl).mpr (kappaOfAlpha_zero hd1 hm₂)⟩
      · obtain ⟨⟨α₁, ⟨hα₁, hα₁eq⟩, _⟩, _, _⟩ :=
          existsUnique_lower_and_upper_fKappa_eq_gSing_case_iii hd hm₀ hm hlt₃ hlt₂
        exact ⟨α₁, ⟨hα₁.1.le, hα₁.2.le⟩, hα₁eq⟩
  exact Classical.epsilon_spec hex

/-- In Case iii, for `κ ∈ [κ₃, κ₂]`, `α̃_κ ∈ [0, ᾱ]`. -/
theorem alphaTildeKappa_mem_Icc_case_iii {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hκ₃ : kappa3 d m ≤ κ) (hκ₂ : κ ≤ kappa2 d m) :
    alphaTildeKappa d m κ ∈ Icc (0 : ℝ) (alphaBar d m) :=
  (alphaTildeKappa_spec hd hm₀ hm hκ₃ hκ₂).1

/-- In Case iii, for `κ ∈ [κ₃, κ₂]`, `f_κ(α̃_κ) = g(α̃_κ)`. -/
theorem fKappa_alphaTildeKappa_eq_gSing_case_iii {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hκ₃ : kappa3 d m ≤ κ) (hκ₂ : κ ≤ kappa2 d m) :
    fKappa d m κ (alphaTildeKappa d m κ) = gSing d m (alphaTildeKappa d m κ) :=
  (alphaTildeKappa_spec hd hm₀ hm hκ₃ hκ₂).2

/-- In Case iii, for `κ ∈ [κ₃, κ₂]`, `κ(α̃_κ) = κ`. -/
theorem kappaOfAlpha_alphaTildeKappa_case_iii {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hκ₃ : kappa3 d m ≤ κ) (hκ₂ : κ ≤ kappa2 d m) :
    kappaOfAlpha d m (alphaTildeKappa d m κ) = κ := by
  obtain ⟨hmem, heq⟩ := alphaTildeKappa_spec hd hm₀ hm hκ₃ hκ₂
  exact (fKappa_eq_gSing_iff_kappaOfAlpha_eq (by omega) (case_iii_m_lt hd hm) hmem.1).mp heq

/-- In Case iii, for `κ ∈ (κ₃, κ₂)`, `α̃_κ ∈ (0, ᾱ)`. -/
theorem alphaTildeKappa_mem_Ioo_case_iii {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hκ₃ : kappa3 d m < κ) (hκ₂ : κ < kappa2 d m) :
    alphaTildeKappa d m κ ∈ Ioo (0 : ℝ) (alphaBar d m) := by
  have hd1 : 1 ≤ d := by omega
  have hm₂ := case_iii_m_lt hd hm
  have hmem := alphaTildeKappa_mem_Icc_case_iii hd hm₀ hm hκ₃.le hκ₂.le
  have hkeq := kappaOfAlpha_alphaTildeKappa_case_iii hd hm₀ hm hκ₃.le hκ₂.le
  refine ⟨lt_of_le_of_ne hmem.1 fun h0 ↦ ?_, lt_of_le_of_ne hmem.2 fun h1 ↦ ?_⟩
  · rw [← h0, kappaOfAlpha_zero hd1 hm₂] at hkeq; linarith
  · rw [h1, kappaOfAlpha_alphaBar hd1 hm₂] at hkeq; linarith

/-- In Case iii, at `κ = κ₃`, `α̃_{κ₃} = ᾱ = α_{κ₃}` (the two branches coalesce). -/
theorem alphaTildeKappa_kappa3_case_iii {d : ℕ} (hd : 3 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) : alphaTildeKappa d m (kappa3 d m) = alphaBar d m := by
  have hd1 : 1 ≤ d := by omega
  have hm₂ := case_iii_m_lt hd hm
  have hle := (kappa3_lt_kappa2 hd hm₀ hm).le
  exact (kappaOfAlpha_strictAntiOn_Icc hd hm₀ hm).injOn
    (alphaTildeKappa_mem_Icc_case_iii hd hm₀ hm le_rfl hle)
    ⟨(alphaBar_pos hd hm).le, le_rfl⟩
    ((kappaOfAlpha_alphaTildeKappa_case_iii hd hm₀ hm le_rfl hle).trans
      (kappaOfAlpha_alphaBar hd1 hm₂).symm)

/-- In Case iii, at `κ = κ₂`, `α̃_{κ₂} = 0`. -/
theorem alphaTildeKappa_kappa2_case_iii {d : ℕ} (hd : 3 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) : alphaTildeKappa d m (kappa2 d m) = 0 := by
  have hd1 : 1 ≤ d := by omega
  have hm₂ := case_iii_m_lt hd hm
  have hle := (kappa3_lt_kappa2 hd hm₀ hm).le
  exact (kappaOfAlpha_strictAntiOn_Icc hd hm₀ hm).injOn
    (alphaTildeKappa_mem_Icc_case_iii hd hm₀ hm hle le_rfl)
    ⟨le_rfl, (alphaBar_pos hd hm).le⟩
    ((kappaOfAlpha_alphaTildeKappa_case_iii hd hm₀ hm hle le_rfl).trans
      (kappaOfAlpha_zero hd1 hm₂).symm)

/-- In Case iii, for `κ ∈ (κ₃, κ₂)`, `0 < α̃_κ < ᾱ < α_κ < 1`. -/
theorem alphaTildeKappa_lt_alphaBar_lt_alphaKappa_case_iii {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ}
    (hm₀ : 0 < m) (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hκ₃ : kappa3 d m < κ) (hκ₂ : κ < kappa2 d m) :
    0 < alphaTildeKappa d m κ ∧ alphaTildeKappa d m κ < alphaBar d m ∧
      alphaBar d m < alphaKappa d m κ ∧ alphaKappa d m κ < 1 := by
  have h1 := alphaTildeKappa_mem_Ioo_case_iii hd hm₀ hm hκ₃ hκ₂
  have h2 := alphaKappa_mem_Ioo_case_iii hd hm₀ hm hκ₃
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- In Case iii, at `κ = κ₃`, `α̃_{κ₃} = α_{κ₃}`. -/
theorem alphaTildeKappa_eq_alphaKappa_at_kappa3_case_iii {d : ℕ} (hd : 3 ≤ d) {m : ℝ}
    (hm₀ : 0 < m) (hm : m < 1 - 2 / ((d : ℝ) - 1)) :
    alphaTildeKappa d m (kappa3 d m) = alphaKappa d m (kappa3 d m) := by
  rw [alphaTildeKappa_kappa3_case_iii hd hm₀ hm, alphaKappa_kappa3_case_iii hd hm₀ hm]

/-! ### Monotonicity, derivatives, and limits of `α_κ` and `α̃_κ` -/

/-- In Case ii, `α_κ` is strictly increasing on `[κ₂, ∞)`. -/
theorem alphaKappa_strictMonoOn_Ici_case_ii {d : ℕ} (hd : 3 ≤ d) {m : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ)) :
    StrictMonoOn (alphaKappa d m) (Ici (kappa2 d m)) := by
  intro κ₁ hκ₁ κ₂ hκ₂ hlt
  have hd1 : 1 ≤ d := by omega
  have hmax : max 0 (alphaBar d m) = 0 := max_eq_left (alphaBar_neg hd hm₁ hm₂).le
  have hmem₁ : alphaKappa d m κ₁ ∈ Ico 0 1 := by
    simpa only [hmax] using (alphaKappa_spec_general hd1 (case_ii_m_pos hd hm₁) hm₂
      (by rwa [hmax, kappaOfAlpha_zero hd1 hm₂])).1
  have hmem₂ : alphaKappa d m κ₂ ∈ Ico 0 1 := by
    simpa only [hmax] using (alphaKappa_spec_general hd1 (case_ii_m_pos hd hm₁) hm₂
      (by rwa [hmax, kappaOfAlpha_zero hd1 hm₂])).1
  exact ((kappaOfAlpha_strictMonoOn_case_ii hd hm₁ hm₂).lt_iff_lt hmem₁ hmem₂).mp (by
    rwa [kappaOfAlpha_alphaKappa_case_ii hd hm₁ hm₂ hκ₁,
      kappaOfAlpha_alphaKappa_case_ii hd hm₁ hm₂ hκ₂])

/-- In Case ii, `α_κ` is strictly increasing on `(κ₂, ∞)`. -/
theorem alphaKappa_strictMonoOn_Ioi_case_ii {d : ℕ} (hd : 3 ≤ d) {m : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ)) :
    StrictMonoOn (alphaKappa d m) (Ioi (kappa2 d m)) :=
  (alphaKappa_strictMonoOn_Ici_case_ii hd hm₁ hm₂).mono Ioi_subset_Ici_self

/-- In Case iii, `α_κ` is strictly increasing on `[κ₃, ∞)`. -/
theorem alphaKappa_strictMonoOn_Ici_case_iii {d : ℕ} (hd : 3 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) :
    StrictMonoOn (alphaKappa d m) (Ici (kappa3 d m)) := by
  intro κ₁ hκ₁ κ₂ hκ₂ hlt
  exact ((kappaOfAlpha_strictMonoOn_Ico hd hm₀ hm).lt_iff_lt
    (alphaKappa_mem_Ico_case_iii hd hm₀ hm hκ₁) (alphaKappa_mem_Ico_case_iii hd hm₀ hm hκ₂)).mp (by
    rwa [kappaOfAlpha_alphaKappa_case_iii hd hm₀ hm hκ₁,
      kappaOfAlpha_alphaKappa_case_iii hd hm₀ hm hκ₂])

/-- In Case iii, `α̃_κ` is strictly decreasing on `[κ₃, κ₂]`. -/
theorem alphaTildeKappa_strictAntiOn_Icc_case_iii {d : ℕ} (hd : 3 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) :
    StrictAntiOn (alphaTildeKappa d m) (Icc (kappa3 d m) (kappa2 d m)) := by
  intro κ₁ hκ₁ κ₂ hκ₂ hlt
  exact ((kappaOfAlpha_strictAntiOn_Icc hd hm₀ hm).lt_iff_gt
    (alphaTildeKappa_mem_Icc_case_iii hd hm₀ hm hκ₁.1 hκ₁.2)
    (alphaTildeKappa_mem_Icc_case_iii hd hm₀ hm hκ₂.1 hκ₂.2)).mp (by
    rwa [kappaOfAlpha_alphaTildeKappa_case_iii hd hm₀ hm hκ₁.1 hκ₁.2,
      kappaOfAlpha_alphaTildeKappa_case_iii hd hm₀ hm hκ₂.1 hκ₂.2])

/-- In Case iii, `α̃_κ` is strictly decreasing on `(κ₃, κ₂)`. -/
theorem alphaTildeKappa_strictAntiOn_Ioo_case_iii {d : ℕ} (hd : 3 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) :
    StrictAntiOn (alphaTildeKappa d m) (Ioo (kappa3 d m) (kappa2 d m)) :=
  (alphaTildeKappa_strictAntiOn_Icc_case_iii hd hm₀ hm).mono Ioo_subset_Icc_self

/-- Exact derivative of `κ ↦ α_κ` in Case ii (`κ > κ₂`). -/
theorem hasDerivAt_alphaKappa_case_ii {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ)) (hκ : kappa2 d m < κ) :
    HasDerivAt (alphaKappa d m)
      (((1 - alphaKappa d m κ) * (sBar d m + alphaKappa d m κ * (1 - sBar d m))) /
        (κ * ((2 - m) * (1 - sBar d m) * (alphaKappa d m κ - alphaBar d m)))) κ := by
  have hd1 : 1 ≤ d := by omega
  have hm₀ := case_ii_m_pos hd hm₁
  have hα := alphaKappa_mem_Ioo_case_ii hd hm₁ hm₂ hκ
  have hkeq := kappaOfAlpha_alphaKappa_case_ii hd hm₁ hm₂ hκ.le
  have hcont : ContinuousAt (alphaKappa d m) κ :=
    continuousAt_of_strictMonoOn_leftInv (kappaOfAlpha_strictMonoOn_case_ii hd hm₁ hm₂)
      (Ioi_mem_nhds hκ) (fun _ ht ↦ alphaKappa_mem_Ioo_case_ii hd hm₁ hm₂ ht)
      (fun _ ht ↦ kappaOfAlpha_alphaKappa_case_ii hd hm₁ hm₂ (mem_Ioi.mp ht).le)
  have hf := hasDerivAt_kappaOfAlpha hd1 hm₂ hα.1.le hα.2
  have hf'_ne : kappaOfAlpha d m (alphaKappa d m κ) * ((2 - m) * (1 - sBar d m) *
      (alphaKappa d m κ - alphaBar d m)) /
      ((1 - alphaKappa d m κ) * (sBar d m + alphaKappa d m κ * (1 - sBar d m))) ≠ 0 := by
    rw [← hf.deriv]
    exact (deriv_kappaOfAlpha_pos_case_ii hd hm₁ hm₂ hα.1.le hα.2).ne'
  have hinv := hf.of_local_left_inverse hcont hf'_ne
    (eventually_of_mem (Ioi_mem_nhds hκ) fun _ ht ↦
      kappaOfAlpha_alphaKappa_case_ii hd hm₁ hm₂ (mem_Ioi.mp ht).le)
  exact hinv.congr_deriv (by rw [hkeq, inv_div])

/-- Exact derivative of `κ ↦ α_κ` in Case iii (`κ > κ₃`). -/
theorem hasDerivAt_alphaKappa_case_iii {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hκ : kappa3 d m < κ) :
    HasDerivAt (alphaKappa d m)
      (((1 - alphaKappa d m κ) * (sBar d m + alphaKappa d m κ * (1 - sBar d m))) /
        (κ * ((2 - m) * (1 - sBar d m) * (alphaKappa d m κ - alphaBar d m)))) κ := by
  have hd1 : 1 ≤ d := by omega
  have hm₂ := case_iii_m_lt hd hm
  have hα := alphaKappa_mem_Ioo_case_iii hd hm₀ hm hκ
  have hα0 : 0 ≤ alphaKappa d m κ := (alphaBar_pos hd hm).le.trans hα.1.le
  have hkeq := kappaOfAlpha_alphaKappa_case_iii hd hm₀ hm hκ.le
  have hcont : ContinuousAt (alphaKappa d m) κ :=
    continuousAt_of_strictMonoOn_leftInv (kappaOfAlpha_strictMonoOn_Ico hd hm₀ hm)
      (Ioi_mem_nhds hκ) (fun _ ht ↦ alphaKappa_mem_Ioo_case_iii hd hm₀ hm ht)
      (fun _ ht ↦ kappaOfAlpha_alphaKappa_case_iii hd hm₀ hm (mem_Ioi.mp ht).le)
  have hf := hasDerivAt_kappaOfAlpha hd1 hm₂ hα0 hα.2
  have hf'_ne : kappaOfAlpha d m (alphaKappa d m κ) * ((2 - m) * (1 - sBar d m) *
      (alphaKappa d m κ - alphaBar d m)) /
      ((1 - alphaKappa d m κ) * (sBar d m + alphaKappa d m κ * (1 - sBar d m))) ≠ 0 :=
    (div_pos (mul_pos (kappaOfAlpha_pos hd1 hm₀ hm₂ hα0 hα.2)
      (mul_pos (mul_pos (by linarith [m_lt_one_of_lt_crit hd1 hm₂])
        (sub_pos.mpr (sBar_lt_one hd1 hm₂))) (sub_pos.mpr hα.1)))
      (mul_pos (sub_pos.mpr hα.2) (denom_pos hd1 hm₂ hα0))).ne'
  have hinv := hf.of_local_left_inverse hcont hf'_ne
    (eventually_of_mem (Ioi_mem_nhds hκ) fun _ ht ↦
      kappaOfAlpha_alphaKappa_case_iii hd hm₀ hm (mem_Ioi.mp ht).le)
  exact hinv.congr_deriv (by rw [hkeq, inv_div])

/-- Exact derivative of `κ ↦ α̃_κ` in Case iii (`κ ∈ (κ₃, κ₂)`). -/
theorem hasDerivAt_alphaTildeKappa_case_iii {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hκ₃ : kappa3 d m < κ) (hκ₂ : κ < kappa2 d m) :
    HasDerivAt (alphaTildeKappa d m)
      (((1 - alphaTildeKappa d m κ) * (sBar d m + alphaTildeKappa d m κ * (1 - sBar d m))) /
        (κ * ((2 - m) * (1 - sBar d m) * (alphaTildeKappa d m κ - alphaBar d m)))) κ := by
  have hd1 : 1 ≤ d := by omega
  have hm₂ := case_iii_m_lt hd hm
  have hα := alphaTildeKappa_mem_Ioo_case_iii hd hm₀ hm hκ₃ hκ₂
  have hα1 : alphaTildeKappa d m κ < 1 := hα.2.trans (alphaBar_lt_one hd1 hm₂)
  have hkeq := kappaOfAlpha_alphaTildeKappa_case_iii hd hm₀ hm hκ₃.le hκ₂.le
  have hcont : ContinuousAt (alphaTildeKappa d m) κ :=
    continuousAt_of_strictAntiOn_leftInv (kappaOfAlpha_strictAntiOn_Icc hd hm₀ hm)
      (Ioo_mem_nhds hκ₃ hκ₂) (fun _ ht ↦ alphaTildeKappa_mem_Ioo_case_iii hd hm₀ hm ht.1 ht.2)
      (fun _ ht ↦ kappaOfAlpha_alphaTildeKappa_case_iii hd hm₀ hm ht.1.le ht.2.le)
  have hf := hasDerivAt_kappaOfAlpha hd1 hm₂ hα.1.le hα1
  have hf'_ne : kappaOfAlpha d m (alphaTildeKappa d m κ) * ((2 - m) * (1 - sBar d m) *
      (alphaTildeKappa d m κ - alphaBar d m)) /
      ((1 - alphaTildeKappa d m κ) * (sBar d m + alphaTildeKappa d m κ * (1 - sBar d m))) ≠ 0 :=
    (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (kappaOfAlpha_pos hd1 hm₀ hm₂ hα.1.le hα1)
      (mul_neg_of_pos_of_neg (mul_pos (by linarith [m_lt_one_of_lt_crit hd1 hm₂])
        (sub_pos.mpr (sBar_lt_one hd1 hm₂))) (sub_neg.mpr hα.2)))
      (mul_pos (sub_pos.mpr hα1) (denom_pos hd1 hm₂ hα.1.le))).ne
  have hinv := hf.of_local_left_inverse hcont hf'_ne
    (eventually_of_mem (Ioo_mem_nhds hκ₃ hκ₂) fun _ ht ↦
      kappaOfAlpha_alphaTildeKappa_case_iii hd hm₀ hm ht.1.le ht.2.le)
  exact hinv.congr_deriv (by rw [hkeq, inv_div])

/-- In Case ii, `α_κ ↘ 0` as `κ ↘ κ₂`. -/
theorem tendsto_alphaKappa_nhdsGT_kappa2_case_ii {d : ℕ} (hd : 3 ≤ d) {m : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ)) :
    Tendsto (alphaKappa d m) (𝓝[>] (kappa2 d m)) (𝓝 0) := by
  have hd1 : 1 ≤ d := by omega
  have hmono := kappaOfAlpha_strictMonoOn_case_ii hd hm₁ hm₂
  rw [tendsto_order]
  refine ⟨fun a ha ↦ eventually_of_mem self_mem_nhdsWithin fun κ hκ ↦
      ha.trans (alphaKappa_mem_Ioo_case_ii hd hm₁ hm₂ hκ).1,
    fun b hb ↦ ?_⟩
  let b' := min (1 / 2) b
  have hb'0 : 0 < b' := lt_min (by positivity) hb
  have hb'1 : b' < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hlt : kappa2 d m < kappaOfAlpha d m b' := by
    rw [← kappaOfAlpha_zero hd1 hm₂]
    exact hmono ⟨le_rfl, one_pos⟩ ⟨hb'0.le, hb'1⟩ hb'0
  filter_upwards [Ioo_mem_nhdsGT hlt] with κ hκ
  have hmem := alphaKappa_mem_Ioo_case_ii hd hm₁ hm₂ hκ.1
  have hαlt : alphaKappa d m κ < b' := (hmono.lt_iff_lt ⟨hmem.1.le, hmem.2⟩ ⟨hb'0.le, hb'1⟩).mp
    (by rw [kappaOfAlpha_alphaKappa_case_ii hd hm₁ hm₂ hκ.1.le]; exact hκ.2)
  exact hαlt.trans_le (min_le_right _ _)

/-- General limit `α_κ ↗ 1` as `κ → ∞` for `d ≥ 1` and `0 < m < 1 - 2 / d`. -/
theorem tendsto_alphaKappa_atTop {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / (d : ℝ)) : Tendsto (alphaKappa d m) atTop (𝓝 1) := by
  set α₀ := max 0 (alphaBar d m)
  have hα₀1 : α₀ < 1 := max_lt one_pos (alphaBar_lt_one hd hm)
  have hmono := kappaOfAlpha_strictMonoOn_max hd hm₀ hm
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · let a' := max α₀ a
    have ha'0 : α₀ ≤ a' := le_max_left _ _
    have ha'1 : a' < 1 := max_lt hα₀1 ha
    filter_upwards [eventually_gt_atTop (max (kappaOfAlpha d m α₀) (kappaOfAlpha d m a'))]
      with κ hκ
    have hκ₀ : kappaOfAlpha d m α₀ ≤ κ := (le_max_left _ _).trans hκ.le
    have hmem := (alphaKappa_spec_general hd hm₀ hm hκ₀).1
    have hlt : a' < alphaKappa d m κ := (hmono.lt_iff_lt ⟨ha'0, ha'1⟩ hmem).mp (by
      rw [kappaOfAlpha_alphaKappa_general hd hm₀ hm hκ₀]
      exact (le_max_right _ _).trans_lt hκ)
    exact (le_max_right _ _).trans_lt hlt
  · filter_upwards [eventually_ge_atTop (kappaOfAlpha d m α₀)] with κ hκ
    exact (alphaKappa_spec_general hd hm₀ hm hκ).1.2.trans hb

/-- In Case ii, `α_κ → 1` as `κ → ∞`. -/
theorem tendsto_alphaKappa_atTop_case_ii {d : ℕ} (hd : 3 ≤ d) {m : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ)) :
    Tendsto (alphaKappa d m) atTop (𝓝 1) :=
  tendsto_alphaKappa_atTop (by omega) (case_ii_m_pos hd hm₁) hm₂

/-- In Case iii, `α_κ → 1` as `κ → ∞`. -/
theorem tendsto_alphaKappa_atTop_case_iii {d : ℕ} (hd : 3 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) : Tendsto (alphaKappa d m) atTop (𝓝 1) :=
  tendsto_alphaKappa_atTop (by omega) hm₀ (case_iii_m_lt hd hm)

/-- In Case iii, `α̃_κ ↘ 0` as `κ ↗ κ₂` (Lemma 3.3 and Prop 3.1b). -/
theorem tendsto_alphaTildeKappa_nhdsLT_kappa2_case_iii {d : ℕ} (hd : 3 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) :
    Tendsto (alphaTildeKappa d m) (𝓝[<] (kappa2 d m)) (𝓝 0) := by
  have hd1 : 1 ≤ d := by omega
  have hm₂ := case_iii_m_lt hd hm
  have hab0 := alphaBar_pos hd hm
  have hanti := kappaOfAlpha_strictAntiOn_Icc hd hm₀ hm
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhdsLT (kappa3_lt_kappa2 hd hm₀ hm)] with κ hκ
    exact ha.trans (alphaTildeKappa_mem_Ioo_case_iii hd hm₀ hm hκ.1 hκ.2).1
  · let b' := min (alphaBar d m / 2) b
    have hb'0 : 0 < b' := lt_min (half_pos hab0) hb
    have hb'ab : b' < alphaBar d m := (min_le_left _ _).trans_lt (half_lt_self hab0)
    have hlt₂ : kappaOfAlpha d m b' < kappa2 d m := by
      rw [← kappaOfAlpha_zero hd1 hm₂]
      exact hanti ⟨le_rfl, hab0.le⟩ ⟨hb'0.le, hb'ab.le⟩ hb'0
    have hlt₃ : kappa3 d m < kappaOfAlpha d m b' := by
      rw [← kappaOfAlpha_alphaBar hd1 hm₂]
      exact hanti ⟨hb'0.le, hb'ab.le⟩ ⟨hab0.le, le_rfl⟩ hb'ab
    filter_upwards [Ioo_mem_nhdsLT hlt₂] with κ hκ
    have hmem := alphaTildeKappa_mem_Icc_case_iii hd hm₀ hm (hlt₃.trans hκ.1).le hκ.2.le
    have hαlt : alphaTildeKappa d m κ < b' :=
      (hanti.lt_iff_gt ⟨hb'0.le, hb'ab.le⟩ hmem).mp (by
        rw [kappaOfAlpha_alphaTildeKappa_case_iii hd hm₀ hm (hlt₃.trans hκ.1).le hκ.2.le]
        exact hκ.1)
    exact hαlt.trans_le (min_le_right _ _)

/-- In Case iii, `α̃_κ ↗ ᾱ` as `κ ↘ κ₃`. -/
theorem tendsto_alphaTildeKappa_nhdsGT_kappa3_case_iii {d : ℕ} (hd : 3 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) :
    Tendsto (alphaTildeKappa d m) (𝓝[>] (kappa3 d m)) (𝓝 (alphaBar d m)) := by
  have hd1 : 1 ≤ d := by omega
  have hm₂ := case_iii_m_lt hd hm
  have hab0 := alphaBar_pos hd hm
  have hanti := kappaOfAlpha_strictAntiOn_Icc hd hm₀ hm
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · let a' := max 0 a
    have ha'0 : 0 ≤ a' := le_max_left _ _
    have ha'ab : a' < alphaBar d m := max_lt hab0 ha
    have hlt₃ : kappa3 d m < kappaOfAlpha d m a' := by
      rw [← kappaOfAlpha_alphaBar hd1 hm₂]
      exact hanti ⟨ha'0, ha'ab.le⟩ ⟨hab0.le, le_rfl⟩ ha'ab
    have hle₂ : kappaOfAlpha d m a' ≤ kappa2 d m := by
      rw [← kappaOfAlpha_zero hd1 hm₂]
      exact hanti.antitoneOn ⟨le_rfl, hab0.le⟩ ⟨ha'0, ha'ab.le⟩ ha'0
    filter_upwards [Ioo_mem_nhdsGT hlt₃] with κ hκ
    have hmem := alphaTildeKappa_mem_Icc_case_iii hd hm₀ hm hκ.1.le (hκ.2.le.trans hle₂)
    have hlt : a' < alphaTildeKappa d m κ := (hanti.lt_iff_gt hmem ⟨ha'0, ha'ab.le⟩).mp (by
      rw [kappaOfAlpha_alphaTildeKappa_case_iii hd hm₀ hm hκ.1.le (hκ.2.le.trans hle₂)]
      exact hκ.2)
    exact (le_max_right _ _).trans_lt hlt
  · filter_upwards [Ioo_mem_nhdsGT (kappa3_lt_kappa2 hd hm₀ hm)] with κ hκ
    exact (alphaTildeKappa_mem_Ioo_case_iii hd hm₀ hm hκ.1 hκ.2).2.trans hb

/-- In Case iii, `α_κ ↘ ᾱ` as `κ ↘ κ₃`. -/
theorem tendsto_alphaKappa_nhdsGT_kappa3_case_iii {d : ℕ} (hd : 3 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) :
    Tendsto (alphaKappa d m) (𝓝[>] (kappa3 d m)) (𝓝 (alphaBar d m)) := by
  have hd1 : 1 ≤ d := by omega
  have hm₂ := case_iii_m_lt hd hm
  have hab1 := alphaBar_lt_one hd1 hm₂
  have hmono := kappaOfAlpha_strictMonoOn_Ico hd hm₀ hm
  rw [tendsto_order]
  refine ⟨fun a ha ↦ eventually_of_mem self_mem_nhdsWithin fun κ hκ ↦
      ha.trans (alphaKappa_mem_Ioo_case_iii hd hm₀ hm hκ).1,
    fun b hb ↦ ?_⟩
  let b' := min ((alphaBar d m + 1) / 2) b
  have hb'ab : alphaBar d m < b' := lt_min (by linarith) hb
  have hb'1 : b' < 1 := (min_le_left _ _).trans_lt (by linarith)
  have hlt : kappa3 d m < kappaOfAlpha d m b' := by
    rw [← kappaOfAlpha_alphaBar hd1 hm₂]
    exact hmono ⟨le_rfl, hab1⟩ ⟨hb'ab.le, hb'1⟩ hb'ab
  filter_upwards [Ioo_mem_nhdsGT hlt] with κ hκ
  have hmem := alphaKappa_mem_Ico_case_iii hd hm₀ hm (mem_Ioo.mp hκ).1.le
  have hαlt : alphaKappa d m κ < b' := (hmono.lt_iff_lt hmem ⟨hb'ab.le, hb'1⟩).mp (by
    rw [kappaOfAlpha_alphaKappa_case_iii hd hm₀ hm hκ.1.le]; exact hκ.2)
  exact hαlt.trans_le (min_le_right _ _)

/-! ### Equilibrium properties of `μ_{α_κ}`, `μ_{α̃_κ}` and concentration (Prop 3.1b) -/

/-- `mixedEqMeasure d m α x₀` is a probability measure on `S^d` for `α ∈ [0, 1]`. -/
theorem isProbabilityMeasure_mixedEqMeasure {d : ℕ} (hd : 1 ≤ d) {m α : ℝ}
    (hm : m < 1 - 2 / (d : ℝ)) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (x₀ : S(d)) :
    IsProbabilityMeasure (mixedEqMeasure d m α x₀) :=
  isProbabilityMeasure_mixedSphereMeasure d hα₀ hα₁ x₀ (isSphereProbDensity_singRegDensity hd hm x₀)

/-- Center of mass of `mixedEqMeasure d m α x₀`: `c_{μ_α} = (α + (1 - α) s̄) x₀`. -/
theorem sphereBarycenter_mixedEqMeasure {d : ℕ} (hd : 1 ≤ d) {m α : ℝ}
    (hm : m < 1 - 2 / (d : ℝ)) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (x₀ : S(d)) :
    sphereBarycenter d (mixedEqMeasure d m α x₀) = (α + (1 - α) * sBar d m) • (x₀ : E(d)) := by
  rw [mixedEqMeasure_def, sphereBarycenter_mixedSphereMeasure d hα₀ hα₁ x₀
    (isSphereProbDensity_singRegDensity hd hm x₀), densityBarycenter_singRegDensity hd hm x₀,
    smul_smul, ← add_smul]

/-- Norm of the center of mass of `mixedEqMeasure d m α x₀`. -/
theorem norm_sphereBarycenter_mixedEqMeasure {d : ℕ} (hd : 1 ≤ d) {m α : ℝ}
    (hm : m < 1 - 2 / (d : ℝ)) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (x₀ : S(d)) :
    ‖sphereBarycenter d (mixedEqMeasure d m α x₀)‖ = α + (1 - α) * sBar d m := by
  rw [sphereBarycenter_mixedEqMeasure hd hm hα₀ hα₁ x₀, norm_smul, norm_eq_of_mem_sphere x₀,
    mul_one, Real.norm_of_nonneg (by nlinarith [sBar_pos hd hm])]

/-- For `α ∈ [0, 1)`, `mixedEqMeasure d m α x₀` belongs to `admissibleSymSet d x₀`. -/
theorem mem_admissibleSymSet_mixedEqMeasure {d : ℕ} (hd : 1 ≤ d) {m α : ℝ}
    (hm : m < 1 - 2 / (d : ℝ)) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (x₀ : S(d)) :
    mixedEqMeasure d m α x₀ ∈ admissibleSymSet d x₀ := by
  rw [mem_admissibleSymSet_iff]
  refine ⟨α, singRegDensity d m x₀, hα₀, hα₁, isSphereProbDensity_singRegDensity hd hm x₀, ?_, rfl⟩
  rw [norm_densityBarycenter_singRegDensity hd hm x₀, densityBarycenter_singRegDensity hd hm x₀]

private lemma alphaKappa_mem_and_eq_cases {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / (d : ℝ))
    (hκ : (1 - 2 / ((d : ℝ) - 1) < m ∧ kappa2 d m < κ) ∨
      (m < 1 - 2 / ((d : ℝ) - 1) ∧ kappa3 d m ≤ κ)) :
    alphaKappa d m κ ∈ Ioo (0 : ℝ) 1 ∧
      fKappa d m κ (alphaKappa d m κ) = gSing d m (alphaKappa d m κ) := by
  rcases hκ with ⟨hm₁, hκ₂⟩ | ⟨hm₁, hκ₃⟩
  · exact ⟨alphaKappa_mem_Ioo_case_ii hd hm₁ hm hκ₂,
      fKappa_alphaKappa_eq_gSing_case_ii hd hm₁ hm hκ₂.le⟩
  · have hmem := alphaKappa_mem_Ico_case_iii hd hm₀ hm₁ hκ₃
    exact ⟨⟨(alphaBar_pos hd hm₁).trans_le hmem.1, hmem.2⟩,
      fKappa_alphaKappa_eq_gSing_case_iii hd hm₀ hm₁ hκ₃⟩

/-- `μ_{α_κ}` is a probability measure on `S^d` in Cases ii (`κ > κ₂`) and iii (`κ ≥ κ₃`). -/
theorem isProbabilityMeasure_mixedEqKappa {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / (d : ℝ))
    (hκ : (1 - 2 / ((d : ℝ) - 1) < m ∧ kappa2 d m < κ) ∨
      (m < 1 - 2 / ((d : ℝ) - 1) ∧ kappa3 d m ≤ κ)) (x₀ : S(d)) :
    IsProbabilityMeasure (mixedEqKappa d m κ x₀) := by
  have hmem := (alphaKappa_mem_and_eq_cases hd hm₀ hm hκ).1
  exact isProbabilityMeasure_mixedEqMeasure (by omega) hm hmem.1.le hmem.2.le x₀

/-- Center of mass of `μ_{α_κ}` in Cases ii (`κ > κ₂`) and iii (`κ ≥ κ₃`). -/
theorem sphereBarycenter_mixedEqKappa {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / (d : ℝ))
    (hκ : (1 - 2 / ((d : ℝ) - 1) < m ∧ kappa2 d m < κ) ∨
      (m < 1 - 2 / ((d : ℝ) - 1) ∧ kappa3 d m ≤ κ)) (x₀ : S(d)) :
    sphereBarycenter d (mixedEqKappa d m κ x₀) =
      (alphaKappa d m κ + (1 - alphaKappa d m κ) * sBar d m) • (x₀ : E(d)) := by
  have hmem := (alphaKappa_mem_and_eq_cases hd hm₀ hm hκ).1
  exact sphereBarycenter_mixedEqMeasure (by omega) hm hmem.1.le hmem.2.le x₀

/-- `μ_{α_κ}` satisfies the regular-density Euler–Lagrange equation `\eqref{eqn:EL-rho}`. -/
theorem mixedEqKappa_eulerLagrange_rho {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / (d : ℝ))
    (hκ : (1 - 2 / ((d : ℝ) - 1) < m ∧ kappa2 d m < κ) ∨
      (m < 1 - 2 / ((d : ℝ) - 1) ∧ kappa3 d m ≤ κ)) {x₀ x : S(d)} (hx : x ≠ x₀) :
    m / (m - 1) * (1 - alphaKappa d m κ) ^ m * singRegDensity d m x₀ x ^ (m - 1) -
      κ * (1 - alphaKappa d m κ) *
        inner ℝ (densityBarycenter d (singRegDensity d m x₀)) (x : E(d)) *
        (alphaKappa d m κ / ‖densityBarycenter d (singRegDensity d m x₀)‖ +
          (1 - alphaKappa d m κ)) =
      -(1 - alphaKappa d m κ) * κ * (alphaKappa d m κ + (1 - alphaKappa d m κ) * sBar d m) := by
  obtain ⟨hmem, heq⟩ := alphaKappa_mem_and_eq_cases hd hm₀ hm hκ
  have hαeq := (alphaEq_iff_fKappa_eq_gSing (by omega) hm₀ hm κ (alphaKappa d m κ)).mpr heq
  rw [thetaIntegral0_def] at hαeq
  exact singRegDensity_eulerLagrange_rho (by omega) hm hmem.2 hαeq hx

/-- `μ_{α_κ}` satisfies the singular-weight Euler–Lagrange equation `\eqref{eqn:EL-alpha}`. -/
theorem mixedEqKappa_eulerLagrange_alpha {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / (d : ℝ))
    (hκ : (1 - 2 / ((d : ℝ) - 1) < m ∧ kappa2 d m < κ) ∨
      (m < 1 - 2 / ((d : ℝ) - 1) ∧ kappa3 d m ≤ κ)) (x₀ : S(d)) :
    m * (1 - alphaKappa d m κ) ^ (m - 1) / (1 - m) * (∫ x, singRegDensity d m x₀ x ^ m ∂dS(d)) -
      κ * (1 - ‖densityBarycenter d (singRegDensity d m x₀)‖) *
        (alphaKappa d m κ + (1 - alphaKappa d m κ) *
          ‖densityBarycenter d (singRegDensity d m x₀)‖) = 0 := by
  obtain ⟨_, heq⟩ := alphaKappa_mem_and_eq_cases hd hm₀ hm hκ
  have hαeq := (alphaEq_iff_fKappa_eq_gSing (by omega) hm₀ hm κ (alphaKappa d m κ)).mpr heq
  rw [thetaIntegral0_def] at hαeq
  exact singRegDensity_eulerLagrange_alpha (by omega) hm hαeq x₀

/-- Stationarity `d/dt E[μ_t] = 0` at `t = α_κ`. -/
theorem hasDerivAt_energy_mixedEqKappa_zero {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / (d : ℝ))
    (hκ : (1 - 2 / ((d : ℝ) - 1) < m ∧ kappa2 d m < κ) ∨
      (m < 1 - 2 / ((d : ℝ) - 1) ∧ kappa3 d m ≤ κ)) (x₀ : S(d)) :
    HasDerivAt (fun t : ℝ ↦ sphereFastDiffusionEnergy d m κ (mixedEqMeasure d m t x₀)) 0
      (alphaKappa d m κ) := by
  obtain ⟨hmem, heq⟩ := alphaKappa_mem_and_eq_cases hd hm₀ hm hκ
  have hαeq := (alphaEq_iff_fKappa_eq_gSing (by omega) hm₀ hm κ (alphaKappa d m κ)).mpr heq
  rw [thetaIntegral0_def] at hαeq
  exact hasDerivAt_energy_mixedSphereMeasure_singRegDensity_zero (by omega) hm₀ hm hmem.1 hmem.2
    hαeq x₀

/-- `μ_{α̃_κ}` is a probability measure on `S^d` in Case iii (`κ₃ ≤ κ < κ₂`). -/
theorem isProbabilityMeasure_mixedEqTildeKappa {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hκ₃ : kappa3 d m ≤ κ) (hκ₂ : κ ≤ kappa2 d m) (x₀ : S(d)) :
    IsProbabilityMeasure (mixedEqTildeKappa d m κ x₀) := by
  have hm₂ := case_iii_m_lt hd hm
  have hmem := alphaTildeKappa_mem_Icc_case_iii hd hm₀ hm hκ₃ hκ₂
  exact isProbabilityMeasure_mixedEqMeasure (by omega) hm₂ hmem.1
    (hmem.2.trans (alphaBar_lt_one (by omega) hm₂).le) x₀

/-- Center of mass of `μ_{α̃_κ}` in Case iii (`κ₃ ≤ κ ≤ κ₂`). -/
theorem sphereBarycenter_mixedEqTildeKappa {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hκ₃ : kappa3 d m ≤ κ) (hκ₂ : κ ≤ kappa2 d m) (x₀ : S(d)) :
    sphereBarycenter d (mixedEqTildeKappa d m κ x₀) =
      (alphaTildeKappa d m κ + (1 - alphaTildeKappa d m κ) * sBar d m) • (x₀ : E(d)) := by
  have hm₂ := case_iii_m_lt hd hm
  have hmem := alphaTildeKappa_mem_Icc_case_iii hd hm₀ hm hκ₃ hκ₂
  exact sphereBarycenter_mixedEqMeasure (by omega) hm₂ hmem.1
    (hmem.2.trans (alphaBar_lt_one (by omega) hm₂).le) x₀

/-- `μ_{α̃_κ}` satisfies the regular-density Euler–Lagrange equation `\eqref{eqn:EL-rho}`. -/
theorem mixedEqTildeKappa_eulerLagrange_rho {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hκ₃ : kappa3 d m ≤ κ) (hκ₂ : κ ≤ kappa2 d m)
    {x₀ x : S(d)} (hx : x ≠ x₀) :
    m / (m - 1) * (1 - alphaTildeKappa d m κ) ^ m * singRegDensity d m x₀ x ^ (m - 1) -
      κ * (1 - alphaTildeKappa d m κ) *
        inner ℝ (densityBarycenter d (singRegDensity d m x₀)) (x : E(d)) *
        (alphaTildeKappa d m κ / ‖densityBarycenter d (singRegDensity d m x₀)‖ +
          (1 - alphaTildeKappa d m κ)) =
      -(1 - alphaTildeKappa d m κ) * κ *
        (alphaTildeKappa d m κ + (1 - alphaTildeKappa d m κ) * sBar d m) := by
  have hm₂ := case_iii_m_lt hd hm
  have hmem := alphaTildeKappa_mem_Icc_case_iii hd hm₀ hm hκ₃ hκ₂
  have hαeq := (alphaEq_iff_fKappa_eq_gSing (by omega) hm₀ hm₂ κ (alphaTildeKappa d m κ)).mpr
    (fKappa_alphaTildeKappa_eq_gSing_case_iii hd hm₀ hm hκ₃ hκ₂)
  rw [thetaIntegral0_def] at hαeq
  exact singRegDensity_eulerLagrange_rho (by omega) hm₂
    (hmem.2.trans_lt (alphaBar_lt_one (by omega) hm₂)) hαeq hx

/-- `μ_{α̃_κ}` satisfies the singular-weight Euler–Lagrange equation `\eqref{eqn:EL-alpha}`. -/
theorem mixedEqTildeKappa_eulerLagrange_alpha {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hκ₃ : kappa3 d m ≤ κ) (hκ₂ : κ ≤ kappa2 d m) (x₀ : S(d)) :
    m * (1 - alphaTildeKappa d m κ) ^ (m - 1) / (1 - m) *
        (∫ x, singRegDensity d m x₀ x ^ m ∂dS(d)) -
      κ * (1 - ‖densityBarycenter d (singRegDensity d m x₀)‖) *
        (alphaTildeKappa d m κ + (1 - alphaTildeKappa d m κ) *
          ‖densityBarycenter d (singRegDensity d m x₀)‖) = 0 := by
  have hm₂ := case_iii_m_lt hd hm
  have hαeq := (alphaEq_iff_fKappa_eq_gSing (by omega) hm₀ hm₂ κ (alphaTildeKappa d m κ)).mpr
    (fKappa_alphaTildeKappa_eq_gSing_case_iii hd hm₀ hm hκ₃ hκ₂)
  rw [thetaIntegral0_def] at hαeq
  exact singRegDensity_eulerLagrange_alpha (by omega) hm₂ hαeq x₀

/-- Stationarity `d/dt E[μ_t] = 0` at `t = α̃_κ` (`κ₃ ≤ κ < κ₂`). -/
theorem hasDerivAt_energy_mixedEqTildeKappa_zero {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hκ₃ : kappa3 d m ≤ κ) (hκ₂ : κ < kappa2 d m) (x₀ : S(d)) :
    HasDerivAt (fun t : ℝ ↦ sphereFastDiffusionEnergy d m κ (mixedEqMeasure d m t x₀)) 0
      (alphaTildeKappa d m κ) := by
  have hm₂ := case_iii_m_lt hd hm
  have hmem := alphaTildeKappa_mem_Icc_case_iii hd hm₀ hm hκ₃ hκ₂.le
  have hpos : 0 < alphaTildeKappa d m κ := lt_of_le_of_ne hmem.1 fun h0 ↦ by
    have hkeq := kappaOfAlpha_alphaTildeKappa_case_iii hd hm₀ hm hκ₃ hκ₂.le
    rw [← h0, kappaOfAlpha_zero (by omega) hm₂] at hkeq; linarith
  have hαeq := (alphaEq_iff_fKappa_eq_gSing (by omega) hm₀ hm₂ κ (alphaTildeKappa d m κ)).mpr
    (fKappa_alphaTildeKappa_eq_gSing_case_iii hd hm₀ hm hκ₃ hκ₂.le)
  rw [thetaIntegral0_def] at hαeq
  exact hasDerivAt_energy_mixedSphereMeasure_singRegDensity_zero (by omega) hm₀ hm₂ hpos
    (hmem.2.trans_lt (alphaBar_lt_one (by omega) hm₂)) hαeq x₀

/-- Weak concentration `μ_{α_κ} → δ_{x₀}` as `κ → ∞` (Proposition 3.1 part b): for every
continuous `f : S^d → ℝ`, `∫ f dμ_{α_κ} → f(x₀)` as `κ → ∞`. -/
theorem tendsto_integral_mixedEqKappa_atTop {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / (d : ℝ)) (x₀ : S(d)) {f : S(d) → ℝ} (hf : Continuous f) :
    Tendsto (fun κ ↦ ∫ x, f x ∂(mixedEqKappa d m κ x₀)) atTop (𝓝 (f x₀)) := by
  have hρ := isSphereProbDensity_singRegDensity hd hm x₀
  have hprob_ac : IsProbabilityMeasure (acSphereMeasure d (singRegDensity d m x₀)) :=
    isProbabilityMeasure_acSphereMeasure d hρ
  have hcomp : CompactSpace S(d) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hf_int_dirac : Integrable f (Measure.dirac x₀) := hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace f)
  have hf_int_ac : Integrable f (acSphereMeasure d (singRegDensity d m x₀)) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hrew : ∀ᶠ κ in atTop, ∫ x, f x ∂(mixedEqKappa d m κ x₀) =
      alphaKappa d m κ * f x₀ +
        (1 - alphaKappa d m κ) * ∫ x, f x ∂(acSphereMeasure d (singRegDensity d m x₀)) := by
    filter_upwards [eventually_ge_atTop (kappaOfAlpha d m (max 0 (alphaBar d m)))] with κ hκ
    have hmem := (alphaKappa_spec_general hd hm₀ hm hκ).1
    have hα₀ : 0 ≤ alphaKappa d m κ := (le_max_left _ _).trans hmem.1
    have hα₁ : alphaKappa d m κ ≤ 1 := hmem.2.le
    rw [mixedEqKappa_def, mixedEqMeasure_def, mixedSphereMeasure_def,
      integral_add_measure (hf_int_dirac.smul_measure ENNReal.ofReal_ne_top)
        (hf_int_ac.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hα₀,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hα₁), integral_dirac, smul_eq_mul, smul_eq_mul]
  refine (tendsto_congr' hrew).mpr ?_
  have hlim := ((tendsto_alphaKappa_atTop hd hm₀ hm).mul_const (f x₀)).add
    (((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_alphaKappa_atTop hd hm₀ hm)).mul_const
      (∫ x, f x ∂(acSphereMeasure d (singRegDensity d m x₀))))
  simpa only [one_mul, sub_self, zero_mul, add_zero] using hlim

end Papers.arxiv_2512_18358

end
