module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Magnanini, Giacomo Passuello, "A
   standard CLT for triangles in a class of ERGs", arXiv:2507.17484,
   https://arxiv.org/abs/2507.17484, DOI: https://doi.org/10.30757/ALEA.v23-07. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_17484.PhasePotential

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Radin--Yin Two-Parameter Phase Diagram and Analyticity

This module formalizes under standard Lean axioms the Radin--Yin two-parameter phase diagram,
joint real-analyticity of the maximizer `uStar` and variational free energy `variationalFreeEnergy`,
and the explicit asymptotic variance formulas for the edge--triangle exponential random graph
model:

1. **Replica-symmetric phase diagram**: `replicaSymmetricDomain`, `alphaCrit = 27 / 8`,
   `hCrit = log 2 - 3 / 2`, `critPoint`, unique supercritical coexistence curve
   `coexistenceCurve` (strictly decreasing, continuous on `(alphaCrit, ∞)` with right-limit
   `hCrit`), `coexistenceLocus`, `uniquenessRegion`, and open `analyticityRegion`.
2. **Real-analyticity and derivatives**: canonical maximizer `uStar`, joint real-analyticity of
   `uStar` and `variationalFreeEnergy` on `analyticityRegion`, first and second `α`-derivatives
   `6 * ∂_α f = u*³` and `6 * ∂_{αα} f = cltVariance`, strict positivity `cltVariance_pos`,
   mean-field comparison via `meanFieldCoeff`, and Erdős--Rényi specialization at `α = 0`.

## Main declarations

- `Papers.arxiv_2507_17484.replicaSymmetricDomain`, `Papers.arxiv_2507_17484.alphaCrit`,
  `Papers.arxiv_2507_17484.hCrit`, `Papers.arxiv_2507_17484.critPoint`,
  `Papers.arxiv_2507_17484.coexistenceCurve`, `Papers.arxiv_2507_17484.coexistenceLocus`,
  `Papers.arxiv_2507_17484.uniquenessRegion`, `Papers.arxiv_2507_17484.analyticityRegion`
- `Papers.arxiv_2507_17484.uStar`, `Papers.arxiv_2507_17484.cltVariance`,
  `Papers.arxiv_2507_17484.meanFieldCoeff`, `Papers.arxiv_2507_17484.isOpen_analyticityRegion`,
  `Papers.arxiv_2507_17484.analyticAt_uStar_uncurry`,
  `Papers.arxiv_2507_17484.analyticAt_variationalFreeEnergy_uncurry`,
  `Papers.arxiv_2507_17484.six_mul_deriv_variationalFreeEnergy`,
  `Papers.arxiv_2507_17484.six_mul_deriv_deriv_variationalFreeEnergy`

## Source correspondence

- Subsection 2.2 (Radin--Yin phase diagram) -> `coexistenceCurve`, `coexistenceLocus`,
  `uniquenessRegion`, `analyticityRegion`, `strictAntiOn_coexistenceCurve`,
  `continuousOn_coexistenceCurve`, `tendsto_coexistenceCurve_alphaCrit`
- Section 3 & Section 4 variance and free-energy derivatives (`v(α, h)`, Remark 3.3(a),
  Corollary 4.4 proof equations) -> `cltVariance`, `cltVariance_pos`,
  `cltVariance_eq_div_meanFieldCoeff`, `six_mul_deriv_variationalFreeEnergy`,
  `six_mul_deriv_deriv_variationalFreeEnergy`

## Formalization Notes

- In Remark 3.3(a) (line 404 of `arXiv:2507.17484v1`), the conjectured identity
  `v(α, h) = 3 u*⁴ / (4 c₀)` with `c₀ = (1 - 2 α u*² (1 - u*)) / (4 α u* (1 - u*))` omits a factor
  of `α` in the denominator: unconditionally on `analyticityRegion` for `α ≠ 0`, one has
  `3 u*⁴ / (4 c₀) = α * v(α, h)`, i.e. `v(α, h) = 3 u*⁴ / (4 α c₀)`
  (`cltVariance_eq_div_meanFieldCoeff`, `cltVariance_ne_conjectured_at_two`).
-/

public section

noncomputable section

open Filter Set

open scoped Topology

namespace Papers.arxiv_2507_17484

/-! ### 4. Radin--Yin Two-Parameter Phase Diagram and Analyticity -/

/-- Replica-symmetric domain `{(α, h) : α > -2}` for the edge--triangle model. -/
def replicaSymmetricDomain : Set (ℝ × ℝ) :=
  {x | -2 < x.1}

theorem replicaSymmetricDomain_def : replicaSymmetricDomain = {x : ℝ × ℝ | -2 < x.1} := by
  rfl

/-- Critical triangle parameter `α_c = 27 / 8`. -/
def alphaCrit : ℝ := 27 / 8

/-- Critical edge parameter `h_c = log 2 - 3 / 2`. -/
def hCrit : ℝ := Real.log 2 - 3 / 2

/-- Critical point `(α_c, h_c) = (27 / 8, log 2 - 3 / 2)`. -/
def critPoint : ℝ × ℝ := (alphaCrit, hCrit)

private theorem scalarObj_eq_genObj (α h : ℝ) :
    scalarObj α h = genObj (fun u ↦ (α / 3) * u ^ 3) h := by
  ext u
  simp only [scalarObj_def, genObj_def]
  ring

private theorem hasDerivAt_cubic_g (α u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (α / 3) * x ^ 3) (α * u ^ 2) u := by
  convert (hasDerivAt_pow 3 u).const_mul (α / 3) using 1
  ring

private theorem hasDerivAt_cubic_g' (α u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ α * x ^ 2) (2 * α * u) u := by
  convert (hasDerivAt_pow 2 u).const_mul α using 1
  ring

private theorem sq_mul_one_sub_le (u : ℝ) (_hu : 0 ≤ u) :
    u ^ 2 * (1 - u) ≤ 4 / 27 := by
  have : 4 / 27 - u ^ 2 * (1 - u) = (u - 2 / 3) ^ 2 * (u + 1 / 3) := by ring
  nlinarith [sq_nonneg (u - 2 / 3)]

private theorem sq_mul_one_sub_lt (u : ℝ) (_hu : 0 ≤ u) (hne : u ≠ 2 / 3) :
    u ^ 2 * (1 - u) < 4 / 27 := by
  have hid : 4 / 27 - u ^ 2 * (1 - u) = (u - 2 / 3) ^ 2 * (u + 1 / 3) := by ring
  have hsq : 0 < (u - 2 / 3) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hne)
  nlinarith

/-- For `α ≤ 27 / 8`, `scalarObj α h` is strictly concave on `[0, 1]`. -/
theorem strictConcaveOn_scalarObj {α : ℝ} (hα : α ≤ alphaCrit) (h : ℝ) :
    StrictConcaveOn ℝ (Set.Icc 0 1) (scalarObj α h) := by
  rw [scalarObj_eq_genObj]
  refine (strictConcaveOn_and_uniq_of_genW_lt_one_off_pt (hasDerivAt_cubic_g α)
    (hasDerivAt_cubic_g' α) (2 / 3) (fun u hu hne ↦ ?_) h).1
  simp only [genW_def, alphaCrit] at *
  have hpos : 0 < u ^ 2 * (1 - u) := mul_pos (sq_pos_of_pos hu.1) (sub_pos.2 hu.2)
  have hlt := sq_mul_one_sub_lt u hu.1.le hne
  have : u * (1 - u) * (2 * α * u) = 2 * α * (u ^ 2 * (1 - u)) := by ring
  nlinarith

/-- For `α ≤ 27 / 8`, `scalarObj α h` has a unique global maximizer on `[0, 1]`. -/
theorem uniq_isMaxOn_scalarObj_of_le_alphaCrit {α : ℝ} (hα : α ≤ alphaCrit) {h u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ Set.Icc 0 1) (hu₂ : u₂ ∈ Set.Icc 0 1)
    (hm₁ : IsMaxOn (scalarObj α h) (Set.Icc 0 1) u₁)
    (hm₂ : IsMaxOn (scalarObj α h) (Set.Icc 0 1) u₂) :
    u₁ = u₂ := by
  rw [scalarObj_eq_genObj] at hm₁ hm₂
  refine (strictConcaveOn_and_uniq_of_genW_lt_one_off_pt (hasDerivAt_cubic_g α)
    (hasDerivAt_cubic_g' α) (2 / 3) (fun u hu hne ↦ ?_) h).2 u₁ hu₁ u₂ hu₂ hm₁ hm₂
  simp only [genW_def, alphaCrit] at *
  have hpos : 0 < u ^ 2 * (1 - u) := mul_pos (sq_pos_of_pos hu.1) (sub_pos.2 hu.2)
  have hlt := sq_mul_one_sub_lt u hu.1.le hne
  have : u * (1 - u) * (2 * α * u) = 2 * α * (u ^ 2 * (1 - u)) := by ring
  nlinarith

private theorem unimodal_cubic_genW {α : ℝ} (hα : alphaCrit < α) :
    1 < genW (fun x ↦ 2 * α * x) (2 / 3) ∧
      StrictMonoOn (genW (fun x ↦ 2 * α * x)) (Set.Icc 0 (2 / 3)) ∧
      StrictAntiOn (genW (fun x ↦ 2 * α * x)) (Set.Icc (2 / 3) 1) := by
  have hα0 : 0 < α := by unfold alphaCrit at hα; linarith
  have hWm : 1 < genW (fun x ↦ 2 * α * x) (2 / 3) := by
    simp only [genW_def, alphaCrit] at *; nlinarith
  have hW_deriv : ∀ x, HasDerivAt (genW (fun t ↦ 2 * α * t)) (2 * α * x * (2 - 3 * x)) x := by
    intro x
    have h_eq : genW (fun t ↦ 2 * α * t) = fun t ↦ 2 * α * t ^ 2 - 2 * α * t ^ 3 := by
      ext t; rw [genW_def]; ring
    rw [h_eq]
    convert ((hasDerivAt_pow 2 x).const_mul (2 * α)).sub
      ((hasDerivAt_pow 3 x).const_mul (2 * α)) using 1
    ring
  have hW_cont : Continuous (genW (fun t ↦ 2 * α * t)) :=
    Differentiable.continuous fun x ↦ (hW_deriv x).differentiableAt
  refine ⟨hWm, ?_, ?_⟩
  · refine strictMonoOn_of_deriv_pos (convex_Icc 0 (2 / 3)) hW_cont.continuousOn ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hW_deriv x).deriv]
    exact mul_pos (mul_pos (by positivity) hx.1) (by linarith [hx.2])
  · refine strictAntiOn_of_deriv_neg (convex_Icc (2 / 3) 1) hW_cont.continuousOn ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hW_deriv x).deriv]
    exact mul_neg_of_pos_of_neg (mul_pos (by positivity) (by linarith [hx.1])) (by linarith [hx.1])

/-- For every `α > alphaCrit`, there exists a unique `h` at which `scalarObj α h` has two distinct
global maximizers on `[0, 1]`. -/
theorem existsUnique_coexistence_of_alphaCrit_lt {α : ℝ} (hα : alphaCrit < α) :
    ∃! h : ℝ, ∃ u₁ ∈ Set.Icc 0 1, ∃ u₂ ∈ Set.Icc 0 1, u₁ < u₂ ∧
      IsMaxOn (scalarObj α h) (Set.Icc 0 1) u₁ ∧
      IsMaxOn (scalarObj α h) (Set.Icc 0 1) u₂ := by
  obtain ⟨hWm, hW_mono, hW_anti⟩ := unimodal_cubic_genW hα
  obtain ⟨u₁, hu₁, u₂, hu₂, _, _, cStar, _, ⟨uL, huL, uR, huR, hmL, hmR⟩, hlt_uniq, hgt_uniq⟩ :=
    existsUnique_coexistence_of_unimodal (hasDerivAt_cubic_g α) (hasDerivAt_cubic_g' α)
      (by fun_prop) (u_m := 2 / 3) (by norm_num) hWm hW_mono hW_anti
  refine ⟨cStar, ?_, ?_⟩
  · refine ⟨uL, ⟨huL.1.le, (huL.2.trans (hu₁.2.trans (by norm_num))).le⟩,
      uR, ⟨((by norm_num : (0 : ℝ) < 2 / 3).trans (hu₂.1.trans huR.1)).le, huR.2.le⟩,
      huL.2.trans (hu₁.2.trans (hu₂.1.trans huR.1)), ?_, ?_⟩
    · rwa [scalarObj_eq_genObj]
    · rwa [scalarObj_eq_genObj]
  · rintro h ⟨v₁, hv₁, v₂, hv₂, hv12, hmv₁, hmv₂⟩
    rw [scalarObj_eq_genObj] at hmv₁ hmv₂
    rcases lt_trichotomy h cStar with hlt | rfl | hgt
    · exact False.elim (hv12.ne ((hlt_uniq h hlt v₂ hv₂ hmv₂).2 v₁ hv₁ hmv₁))
    · rfl
    · exact False.elim (hv12.ne ((hgt_uniq h hgt v₂ hv₂ hmv₂).2 v₁ hv₁ hmv₁))

/-- Radin--Yin coexistence curve `q(α)` for `α > alphaCrit` (defaulting to `hCrit` for
`α ≤ alphaCrit`). -/
def coexistenceCurve (α : ℝ) : ℝ :=
  if hα : alphaCrit < α then (existsUnique_coexistence_of_alphaCrit_lt hα).choose else hCrit

private theorem coexistenceCurve_spec {α : ℝ} (hα : alphaCrit < α) :
    (∃ uL ∈ Set.Ioo (0 : ℝ) (2 / 3), ∃ uR ∈ Set.Ioo (2 / 3 : ℝ) 1,
      IsMaxOn (scalarObj α (coexistenceCurve α)) (Set.Icc 0 1) uL ∧
      IsMaxOn (scalarObj α (coexistenceCurve α)) (Set.Icc 0 1) uR) ∧
    (∀ h < coexistenceCurve α, ∀ u ∈ Set.Icc 0 1, IsMaxOn (scalarObj α h) (Set.Icc 0 1) u →
      u ∈ Set.Ioo (0 : ℝ) (2 / 3) ∧
      2 * α * u ^ 2 * (1 - u) < 1 ∧
      ∀ v ∈ Set.Icc 0 1, IsMaxOn (scalarObj α h) (Set.Icc 0 1) v → v = u) ∧
    (∀ h > coexistenceCurve α, ∀ u ∈ Set.Icc 0 1, IsMaxOn (scalarObj α h) (Set.Icc 0 1) u →
      u ∈ Set.Ioo (2 / 3 : ℝ) 1 ∧
      2 * α * u ^ 2 * (1 - u) < 1 ∧
      ∀ v ∈ Set.Icc 0 1, IsMaxOn (scalarObj α h) (Set.Icc 0 1) v → v = u) := by
  obtain ⟨hWm, hW_mono, hW_anti⟩ := unimodal_cubic_genW hα
  obtain ⟨u₁, hu₁, u₂, hu₂, hu₁_eq, hu₂_eq, cStar, _, ⟨uL, huL, uR, huR, hmL, hmR⟩,
      hlt_uniq, hgt_uniq⟩ :=
    existsUnique_coexistence_of_unimodal (hasDerivAt_cubic_g α) (hasDerivAt_cubic_g' α)
      (by fun_prop) (u_m := 2 / 3) (by norm_num) hWm hW_mono hW_anti
  have hc_eq : coexistenceCurve α = cStar := by
    unfold coexistenceCurve
    split_ifs
    refine (existsUnique_coexistence_of_alphaCrit_lt hα).unique
      (existsUnique_coexistence_of_alphaCrit_lt hα).choose_spec.1 ?_
    refine ⟨uL, ⟨huL.1.le, (huL.2.trans (hu₁.2.trans (by norm_num))).le⟩,
      uR, ⟨((by norm_num : (0 : ℝ) < 2 / 3).trans (hu₂.1.trans huR.1)).le, huR.2.le⟩,
      huL.2.trans (hu₁.2.trans (hu₂.1.trans huR.1)), ?_, ?_⟩
    · rwa [scalarObj_eq_genObj]
    · rwa [scalarObj_eq_genObj]
  rw [hc_eq]
  refine ⟨⟨uL, ⟨huL.1, huL.2.trans hu₁.2⟩, uR, ⟨hu₂.1.trans huR.1, huR.2⟩,
    by rwa [scalarObj_eq_genObj], by rwa [scalarObj_eq_genObj]⟩, ?_, ?_⟩
  · intro h hh u hu hmax
    rw [scalarObj_eq_genObj] at hmax
    obtain ⟨hu_u₁, huniq⟩ := hlt_uniq h hh u hu hmax
    have hW_lt : genW (fun x ↦ 2 * α * x) u < 1 :=
      hu₁_eq ▸ hW_mono ⟨hu_u₁.1.le, (hu_u₁.2.trans hu₁.2).le⟩ ⟨hu₁.1.le, hu₁.2.le⟩ hu_u₁.2
    refine ⟨⟨hu_u₁.1, hu_u₁.2.trans hu₁.2⟩, ?_,
      fun v hv hmv ↦ huniq v hv (by rwa [scalarObj_eq_genObj] at hmv)⟩
    rw [genW_def] at hW_lt
    linarith [show 2 * α * u ^ 2 * (1 - u) = u * (1 - u) * (2 * α * u) by ring]
  · intro h hh u hu hmax
    rw [scalarObj_eq_genObj] at hmax
    obtain ⟨hu_u₂, huniq⟩ := hgt_uniq h hh u hu hmax
    have hW_lt : genW (fun x ↦ 2 * α * x) u < 1 :=
      hu₂_eq ▸ hW_anti ⟨hu₂.1.le, hu₂.2.le⟩ ⟨(hu₂.1.trans hu_u₂.1).le, hu_u₂.2.le⟩ hu_u₂.1
    refine ⟨⟨hu₂.1.trans hu_u₂.1, hu_u₂.2⟩, ?_,
      fun v hv hmv ↦ huniq v hv (by rwa [scalarObj_eq_genObj] at hmv)⟩
    rw [genW_def] at hW_lt
    linarith [show 2 * α * u ^ 2 * (1 - u) = u * (1 - u) * (2 * α * u) by ring]

/-- At `(alphaCrit, hCrit)`, `u = 2 / 3` is the unique global maximizer of `scalarObj`. -/
theorem isMaxOn_scalarObj_critPoint :
    IsMaxOn (scalarObj alphaCrit hCrit) (Set.Icc 0 1) (2 / 3) := by
  obtain ⟨u, hu, hmax, _⟩ := exists_isMaxOn_scalarObj alphaCrit hCrit
  have hpsi : genPsi (fun x ↦ alphaCrit * x ^ 2) u = hCrit := by
    rw [scalarObj_eq_genObj] at hmax
    exact (mem_Ioo_and_genPsi_eq_of_isMaxOn (hasDerivAt_cubic_g alphaCrit)
      ⟨hu.1.le, hu.2.le⟩ hmax).2
  have hpsi_23 : genPsi (fun x ↦ alphaCrit * x ^ 2) (2 / 3) = hCrit := by
    simp only [genPsi_def, alphaCrit, hCrit]
    rw [show (2 / 3 : ℝ) / (1 - 2 / 3) = 2 by norm_num]
    ring
  have hmono : StrictMonoOn (genPsi (fun x ↦ alphaCrit * x ^ 2)) (Set.Ioo 0 1) := by
    refine strictMonoOn_Ioo_of_deriv_pos_off_pt (2 / 3)
      (continuousOn_genPsi (by fun_prop)) (fun t ht hne ↦ ?_)
    rw [(hasDerivAt_genPsi (hasDerivAt_cubic_g' alphaCrit) ht).deriv]
    refine div_pos (sub_pos.2 ?_) (mul_pos ht.1 (sub_pos.2 ht.2))
    simp only [genW_def, alphaCrit]
    linarith [sq_mul_one_sub_lt t ht.1.le hne,
      show t * (1 - t) * (2 * (27 / 8) * t) = (27 / 4) * (t ^ 2 * (1 - t)) by ring]
  have heq : u = 2 / 3 := hmono.injOn hu (by norm_num) (hpsi.trans hpsi_23.symm)
  rwa [← heq]

/-- On `(alphaCrit, ∞)`, `coexistenceCurve α < hCrit`. -/
theorem coexistenceCurve_lt_hCrit {α : ℝ} (hα : alphaCrit < α) :
    coexistenceCurve α < hCrit := by
  by_contra! hge
  have h23_max := isMaxOn_scalarObj_critPoint
  have hle_left : ∀ u ∈ Set.Icc (0 : ℝ) (2 / 3),
      scalarObj α hCrit u ≤ scalarObj α hCrit (2 / 3) := by
    intro u hu
    have hdiff : ∀ t, scalarObj α hCrit t =
        scalarObj alphaCrit hCrit t + ((α - alphaCrit) / 6) * t ^ 3 := by
      intro t; simp only [scalarObj_def]; ring
    have hu_pow : u ^ 3 ≤ (2 / 3 : ℝ) ^ 3 := pow_le_pow_left₀ hu.1 hu.2 3
    have hle0 : scalarObj alphaCrit hCrit u ≤ scalarObj alphaCrit hCrit (2 / 3) :=
      h23_max ⟨hu.1, hu.2.trans (by norm_num)⟩
    rw [hdiff u, hdiff (2 / 3)]
    nlinarith
  have hd_pos : 0 < deriv (scalarObj α hCrit) (2 / 3) := by
    have hmem : (2 / 3 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
    rw [scalarObj_eq_genObj, (hasDerivAt_genObj (hasDerivAt_cubic_g α) hCrit hmem).deriv]
    simp only [genPsi_def, alphaCrit, hCrit] at *
    rw [show (2 / 3 : ℝ) / (1 - 2 / 3) = 2 by norm_num]
    linarith
  have hex_left : ∃ u ∈ Set.Ioo (0 : ℝ) (2 / 3),
      IsMaxOn (scalarObj α hCrit) (Set.Icc 0 1) u := by
    rcases eq_or_lt_of_le hge with heq | hlt
    · obtain ⟨⟨uL, huL, _, _, hmL, _⟩, _, _⟩ := coexistenceCurve_spec hα
      exact ⟨uL, huL, heq ▸ hmL⟩
    · obtain ⟨u, hu, hmax, _⟩ := exists_isMaxOn_scalarObj α hCrit
      exact ⟨u, ((coexistenceCurve_spec hα).2.1 hCrit hlt u ⟨hu.1.le, hu.2.le⟩ hmax).1, hmax⟩
  obtain ⟨uL, huL, hmL⟩ := hex_left
  have h23_also_max : IsMaxOn (scalarObj α hCrit) (Set.Icc 0 1) (2 / 3) :=
    fun x hx ↦ (hmL hx).trans (hle_left uL ⟨huL.1.le, huL.2.le⟩)
  have hzero : deriv (scalarObj α hCrit) (2 / 3) = 0 :=
    (h23_also_max.isLocalMax (Icc_mem_nhds (by norm_num) (by norm_num))).deriv_eq_zero
  linarith

/-- Strict antitonicity of `coexistenceCurve` on `(alphaCrit, ∞)`. -/
theorem strictAntiOn_coexistenceCurve :
    StrictAntiOn coexistenceCurve (Set.Ioi alphaCrit) := by
  intro α₁ hα₁ α₂ hα₂ hα12
  rw [mem_Ioi] at hα₁ hα₂
  by_contra! hge
  obtain ⟨⟨uL₁, huL₁, uR₁, huR₁, _, hmR₁⟩, _, _⟩ := coexistenceCurve_spec hα₁
  let h₁ := coexistenceCurve α₁
  have hstrict : ∀ u ∈ Set.Icc (0 : ℝ) (2 / 3),
      scalarObj α₂ h₁ u < scalarObj α₂ h₁ uR₁ := by
    intro u hu
    have hdiff : ∀ t, scalarObj α₂ h₁ t =
        scalarObj α₁ h₁ t + ((α₂ - α₁) / 6) * t ^ 3 := by
      intro t; simp only [scalarObj_def]; ring
    have hle1 : scalarObj α₁ h₁ u ≤ scalarObj α₁ h₁ uR₁ :=
      hmR₁ ⟨hu.1, hu.2.trans (by norm_num)⟩
    have hlt_pow : u ^ 3 < uR₁ ^ 3 :=
      pow_lt_pow_left₀ (hu.2.trans_lt huR₁.1) hu.1 (by decide)
    rw [hdiff u, hdiff uR₁]
    nlinarith
  have hex_left : ∃ u ∈ Set.Ioo (0 : ℝ) (2 / 3),
      IsMaxOn (scalarObj α₂ h₁) (Set.Icc 0 1) u := by
    rcases eq_or_lt_of_le hge with heq | hlt
    · obtain ⟨⟨uL₂, huL₂, _, _, hmL₂, _⟩, _, _⟩ := coexistenceCurve_spec hα₂
      refine ⟨uL₂, huL₂, ?_⟩
      change IsMaxOn (scalarObj α₂ (coexistenceCurve α₁)) (Set.Icc 0 1) uL₂
      rwa [heq]
    · obtain ⟨u, hu, hmax, _⟩ := exists_isMaxOn_scalarObj α₂ h₁
      exact ⟨u, ((coexistenceCurve_spec hα₂).2.1 h₁ hlt u ⟨hu.1.le, hu.2.le⟩ hmax).1, hmax⟩
  obtain ⟨u, hu, hmu⟩ := hex_left
  have hmax_uR₁ : scalarObj α₂ h₁ uR₁ ≤ scalarObj α₂ h₁ u :=
    hmu ⟨((by norm_num : (0 : ℝ) < 2 / 3).trans huR₁.1).le, huR₁.2.le⟩
  have hlt_u : scalarObj α₂ h₁ u < scalarObj α₂ h₁ uR₁ := hstrict u ⟨hu.1.le, hu.2.le⟩
  linarith

/-- Coexistence locus `M^{rs} = {(α, h) : α > α_c, h < h_c, h = q(α)}`. -/
def coexistenceLocus : Set (ℝ × ℝ) :=
  {x | alphaCrit < x.1 ∧ x.2 < hCrit ∧ x.2 = coexistenceCurve x.1}

theorem coexistenceLocus_def :
    coexistenceLocus =
      {x : ℝ × ℝ | alphaCrit < x.1 ∧ x.2 < hCrit ∧ x.2 = coexistenceCurve x.1} := by
  rfl

/-- Replica-symmetric uniqueness region `U^{rs}_{α,h} = D^{rs}_{α,h} \ M^{rs}`. -/
def uniquenessRegion : Set (ℝ × ℝ) :=
  replicaSymmetricDomain \ coexistenceLocus

theorem uniquenessRegion_def :
    uniquenessRegion = replicaSymmetricDomain \ coexistenceLocus := by
  rfl

/-- Analyticity region `U^{rs}_{α,h} \ {(α_c, h_c)}`. -/
def analyticityRegion : Set (ℝ × ℝ) :=
  uniquenessRegion \ {critPoint}

theorem analyticityRegion_def :
    analyticityRegion = uniquenessRegion \ {critPoint} := by
  rfl

/-- Canonical global maximizer `u*_{α,h} ∈ (0, 1)` of `scalarObj α h` on `[0, 1]`. -/
def uStar (α h : ℝ) : ℝ :=
  (exists_isMaxOn_scalarObj α h).choose

/-- `uStar α h` lies in `(0, 1)` for all `(α, h)`. -/
theorem uStar_mem_Ioo (α h : ℝ) : uStar α h ∈ Set.Ioo 0 1 :=
  (exists_isMaxOn_scalarObj α h).choose_spec.1

/-- `uStar α h` maximizes `scalarObj α h` on `[0, 1]`. -/
theorem isMaxOn_uStar (α h : ℝ) : IsMaxOn (scalarObj α h) (Set.Icc 0 1) (uStar α h) :=
  (exists_isMaxOn_scalarObj α h).choose_spec.2.1

/-- `scalarObj α h (uStar α h) = variationalFreeEnergy α h`. -/
@[simp, grind =]
theorem scalarObj_uStar (α h : ℝ) :
    scalarObj α h (uStar α h) = variationalFreeEnergy α h :=
  (exists_isMaxOn_scalarObj α h).choose_spec.2.2

/-- `uStar α h` satisfies the fixed-point equation `exp (α u² + h) / (1 + exp (α u² + h)) = u`. -/
theorem isFixedPoint_uStar (α h : ℝ) :
    Real.exp (α * (uStar α h) ^ 2 + h) / (1 + Real.exp (α * (uStar α h) ^ 2 + h)) = uStar α h :=
  isFixedPoint_of_isMaxOn_scalarObj ⟨(uStar_mem_Ioo α h).1.le, (uStar_mem_Ioo α h).2.le⟩
    (isMaxOn_uStar α h)

/-- Logit form of the fixed-point equation for `uStar α h`. -/
theorem logit_uStar (α h : ℝ) :
    Real.log (uStar α h / (1 - uStar α h)) - α * (uStar α h) ^ 2 = h := by
  have hfp := (logit_eq_iff (uStar_mem_Ioo α h)).2 (isFixedPoint_uStar α h)
  linarith

/-- On `uniquenessRegion`, `uStar α h` is the unique global maximizer of `scalarObj α h` on
`[0, 1]`. -/
theorem eq_uStar_of_isMaxOn {α h u : ℝ} (hp : (α, h) ∈ uniquenessRegion)
    (hu : u ∈ Set.Icc 0 1) (hmax : IsMaxOn (scalarObj α h) (Set.Icc 0 1) u) :
    u = uStar α h := by
  rcases le_or_gt α alphaCrit with hle | hgt
  · exact uniq_isMaxOn_scalarObj_of_le_alphaCrit hle hu
      ⟨(uStar_mem_Ioo α h).1.le, (uStar_mem_Ioo α h).2.le⟩ hmax (isMaxOn_uStar α h)
  · have hne : h ≠ coexistenceCurve α := by
      intro heq
      exact hp.2 ⟨hgt, heq ▸ coexistenceCurve_lt_hCrit hgt, heq⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt_h
    · exact ((coexistenceCurve_spec hgt).2.1 h hlt (uStar α h)
        ⟨(uStar_mem_Ioo α h).1.le, (uStar_mem_Ioo α h).2.le⟩ (isMaxOn_uStar α h)).2.2 u hu hmax
    · exact ((coexistenceCurve_spec hgt).2.2 h hgt_h (uStar α h)
        ⟨(uStar_mem_Ioo α h).1.le, (uStar_mem_Ioo α h).2.le⟩ (isMaxOn_uStar α h)).2.2 u hu hmax

/-- At `(alphaCrit, hCrit)`, `uStar alphaCrit hCrit = 2 / 3`. -/
@[simp, grind =]
theorem uStar_critPoint : uStar alphaCrit hCrit = 2 / 3 := by
  have hmem : (alphaCrit, hCrit) ∈ uniquenessRegion := by
    refine ⟨by unfold replicaSymmetricDomain alphaCrit; norm_num, ?_⟩
    rintro ⟨hlt, _, _⟩
    exact lt_irrefl _ hlt
  exact (eq_uStar_of_isMaxOn hmem (by norm_num) isMaxOn_scalarObj_critPoint).symm

/-- At `α = 0`, `uStar 0 h = exp h / (1 + exp h)`. -/
@[simp, grind =]
theorem uStar_zero_left (h : ℝ) :
    uStar 0 h = Real.exp h / (1 + Real.exp h) := by
  simpa using (isFixedPoint_uStar 0 h).symm

/-- Full-plane nondegenerate-uniqueness locus `R₂ ⊆ ℝ × ℝ`. -/
private def regSet2p : Set (ℝ × ℝ) :=
  {p | (∀ u ∈ Set.Icc 0 1, IsMaxOn (scalarObj p.1 p.2) (Set.Icc 0 1) u → u = uStar p.1 p.2) ∧
    2 * p.1 * (uStar p.1 p.2) ^ 2 * (1 - uStar p.1 p.2) < 1}

private theorem mem_regSet2p_iff (α h : ℝ) :
    (α, h) ∈ regSet2p ↔
      ¬ ((α = alphaCrit ∧ h = hCrit) ∨ (alphaCrit < α ∧ h = coexistenceCurve α)) := by
  constructor
  · rintro ⟨huniq, hnd⟩ hbad
    dsimp only [regSet2p, Set.mem_ofPred_eq] at hnd
    rcases hbad with ⟨rfl, rfl⟩ | ⟨hgt, rfl⟩
    · rw [uStar_critPoint] at hnd
      unfold alphaCrit at hnd
      norm_num at hnd
    · obtain ⟨⟨uL, huL, uR, huR, hmL, hmR⟩, _, _⟩ := coexistenceCurve_spec hgt
      have h1 := huniq uL ⟨huL.1.le, (huL.2.trans (by norm_num)).le⟩ hmL
      have h2 := huniq uR ⟨((by norm_num : (0 : ℝ) < 2 / 3).trans huR.1).le, huR.2.le⟩ hmR
      linarith [huL.2, huR.1]
  · intro hgood
    push Not at hgood
    rcases lt_trichotomy α alphaCrit with hlt | heq_a | hgt
    · refine ⟨fun u hu hmu ↦ uniq_isMaxOn_scalarObj_of_le_alphaCrit hlt.le hu
        ⟨(uStar_mem_Ioo α h).1.le, (uStar_mem_Ioo α h).2.le⟩ hmu (isMaxOn_uStar α h), ?_⟩
      dsimp only
      have hu := uStar_mem_Ioo α h
      have hpos : 0 < (uStar α h) ^ 2 * (1 - uStar α h) :=
        mul_pos (sq_pos_of_pos hu.1) (sub_pos.2 hu.2)
      have hle := sq_mul_one_sub_le (uStar α h) hu.1.le
      unfold alphaCrit at hlt
      nlinarith
    · subst heq_a
      have hne_h : h ≠ hCrit := hgood.1 rfl
      refine ⟨fun u hu hmu ↦ uniq_isMaxOn_scalarObj_of_le_alphaCrit le_rfl hu
        ⟨(uStar_mem_Ioo alphaCrit h).1.le, (uStar_mem_Ioo alphaCrit h).2.le⟩ hmu
        (isMaxOn_uStar alphaCrit h), ?_⟩
      dsimp only
      have hu := uStar_mem_Ioo alphaCrit h
      have hne_23 : uStar alphaCrit h ≠ 2 / 3 := by
        intro heq
        apply hne_h
        have hlog := logit_uStar alphaCrit h
        rw [heq, show (2 / 3 : ℝ) / (1 - 2 / 3) = 2 by norm_num] at hlog
        unfold alphaCrit hCrit at *
        linarith
      have hlt_k := sq_mul_one_sub_lt (uStar alphaCrit h) hu.1.le hne_23
      change 2 * alphaCrit * (uStar alphaCrit h) ^ 2 * (1 - uStar alphaCrit h) < 1
      have hsub : 2 * alphaCrit * (uStar alphaCrit h) ^ 2 * (1 - uStar alphaCrit h) =
          (27 / 4) * ((uStar alphaCrit h) ^ 2 * (1 - uStar alphaCrit h)) := by
        unfold alphaCrit; ring
      linarith
    · have hne_q : h ≠ coexistenceCurve α := hgood.2 hgt
      rcases lt_or_gt_of_ne hne_q with hh_lt | hh_gt
      · obtain ⟨_, hnd, huniq⟩ := (coexistenceCurve_spec hgt).2.1 h hh_lt (uStar α h)
          ⟨(uStar_mem_Ioo α h).1.le, (uStar_mem_Ioo α h).2.le⟩ (isMaxOn_uStar α h)
        exact ⟨huniq, hnd⟩
      · obtain ⟨_, hnd, huniq⟩ := (coexistenceCurve_spec hgt).2.2 h hh_gt (uStar α h)
          ⟨(uStar_mem_Ioo α h).1.le, (uStar_mem_Ioo α h).2.le⟩ (isMaxOn_uStar α h)
        exact ⟨huniq, hnd⟩

private theorem analyticityRegion_eq_inter :
    analyticityRegion = replicaSymmetricDomain ∩ regSet2p := by
  ext ⟨α, h⟩
  simp only [analyticityRegion, uniquenessRegion, coexistenceLocus, critPoint, Set.mem_sdiff,
    mem_singleton_iff, Prod.ext_iff, mem_inter_iff, Set.mem_ofPred_eq, mem_regSet2p_iff]
  constructor
  · rintro ⟨⟨hdom, hnot_coex⟩, hnot_crit⟩
    refine ⟨hdom, fun hbad ↦ ?_⟩
    rcases hbad with ⟨rfl, rfl⟩ | ⟨hgt, rfl⟩
    · exact hnot_crit ⟨rfl, rfl⟩
    · exact hnot_coex ⟨hgt, coexistenceCurve_lt_hCrit hgt, rfl⟩
  · rintro ⟨hdom, hreg⟩
    refine ⟨⟨hdom, fun ⟨hgt, _, heq⟩ ↦ hreg (Or.inr ⟨hgt, heq⟩)⟩,
      fun ⟨h1, h2⟩ ↦ hreg (Or.inl ⟨h1, h2⟩)⟩

private theorem isOpen_regSet2p_and_continuousAt :
    IsOpen regSet2p ∧ ∀ p ∈ regSet2p, ContinuousAt (fun z : ℝ × ℝ ↦ uStar z.1 z.2) p := by
  have hall : ∀ p ∈ regSet2p, ContinuousAt (fun z : ℝ × ℝ ↦ uStar z.1 z.2) p ∧
      ∀ᶠ z in 𝓝 p, z ∈ regSet2p := by
    intro p ⟨huniq, hnd⟩
    let P : ℝ × ℝ → ℝ → ℝ := fun z u ↦ (z.1 / 6) * u ^ 3 + (z.2 / 2) * u
    let P₁ : ℝ × ℝ → ℝ → ℝ := fun z u ↦ (z.1 / 2) * u ^ 2 + z.2 / 2
    let P₂ : ℝ × ℝ → ℝ → ℝ := fun z u ↦ z.1 * u
    have hP₁ : ∀ z u, HasDerivAt (P z) (P₁ z u) u := fun z u ↦ by
      have h1 : HasDerivAt (fun t ↦ (z.1 / 6) * t ^ 3 + (z.2 / 2) * t)
          ((z.1 / 6) * (3 * u ^ 2) + (z.2 / 2) * 1) u :=
        ((hasDerivAt_pow 3 u).const_mul (z.1 / 6)).add ((hasDerivAt_id u).const_mul (z.2 / 2))
      change HasDerivAt (P z) (P₁ z u) u
      convert h1 using 1
      dsimp [P₁]; ring
    have hP₂ : ∀ z u, HasDerivAt (P₁ z) (P₂ z u) u := fun z u ↦ by
      have h1 : HasDerivAt (fun t ↦ (z.1 / 2) * t ^ 2 + z.2 / 2)
          ((z.1 / 2) * (2 * u ^ 1) + 0) u :=
        ((hasDerivAt_pow 2 u).const_mul (z.1 / 2)).add (hasDerivAt_const u (z.2 / 2))
      change HasDerivAt (P₁ z) (P₂ z u) u
      convert h1 using 1
      dsimp [P₂]; ring
    have hLip : ∀ z, ∀ u ∈ Set.Icc (0 : ℝ) 1, |P z u - P p u| ≤ 2 * dist z p := by
      intro z u hu
      have hd1 : |z.1 - p.1| ≤ dist z p := by
        rw [← Real.dist_eq]; exact le_max_left _ _
      have hd2 : |z.2 - p.2| ≤ dist z p := by
        rw [← Real.dist_eq]; exact le_max_right _ _
      have hu3 : |u ^ 3| ≤ 1 := by
        rw [abs_of_nonneg (pow_nonneg hu.1 3)]; exact pow_le_one₀ hu.1 hu.2
      have hu1 : |u| ≤ 1 := by rw [abs_of_nonneg hu.1]; exact hu.2
      have hsub : P z u - P p u = ((z.1 - p.1) / 6) * u ^ 3 + ((z.2 - p.2) / 2) * u := by
        dsimp [P]; ring
      rw [hsub]
      calc |((z.1 - p.1) / 6) * u ^ 3 + ((z.2 - p.2) / 2) * u|
          ≤ |((z.1 - p.1) / 6) * u ^ 3| + |((z.2 - p.2) / 2) * u| := abs_add_le _ _
        _ = (|z.1 - p.1| / 6) * |u ^ 3| + (|z.2 - p.2| / 2) * |u| := by
            simp [abs_mul, abs_div]
        _ ≤ (dist z p / 6) * 1 + (dist z p / 2) * 1 := by gcongr
        _ ≤ 2 * dist z p := by linarith [dist_nonneg (x := z) (y := p)]
    have hnd' : uStar p.1 p.2 * (1 - uStar p.1 p.2) * (2 * P₂ p (uStar p.1 p.2)) < 1 := by
      dsimp [P₂]; linarith [show uStar p.1 p.2 * (1 - uStar p.1 p.2) * (2 * (p.1 * uStar p.1 p.2)) =
        2 * p.1 * (uStar p.1 p.2) ^ 2 * (1 - uStar p.1 p.2) by ring]
    have h_eq : ∀ z, (fun t ↦ P z t - (1 / 2) * binaryNegEntropy t) = scalarObj z.1 z.2 := by
      intro z; ext t; rw [scalarObj_def]
    have huniq' : ∀ u ∈ Set.Icc 0 1,
        IsMaxOn (fun t ↦ P p t - (1 / 2) * binaryNegEntropy t) (Set.Icc 0 1) u →
          u = uStar p.1 p.2 := by
      simpa only [h_eq p] using huniq
    obtain ⟨_, hcont, hev⟩ := eventually_uniq_nondegen_and_continuousAt p hP₁ hP₂
      (continuous_fst.fst.mul continuous_snd) (by norm_num : (0 : ℝ) < 2) hLip
      (uStar_mem_Ioo p.1 p.2) huniq' hnd'
      (fun z ↦ ⟨(uStar_mem_Ioo z.1 z.2).1.le, (uStar_mem_Ioo z.1 z.2).2.le⟩)
      (fun z ↦ by simpa only [h_eq z] using isMaxOn_uStar z.1 z.2)
    refine ⟨hcont, hev.mono fun z ⟨huz, _, hndz⟩ ↦ ?_⟩
    refine ⟨by simpa only [h_eq z] using huz, ?_⟩
    dsimp [P₂] at hndz
    linarith [show 2 * z.1 * (uStar z.1 z.2) ^ 2 * (1 - uStar z.1 z.2) =
      uStar z.1 z.2 * (1 - uStar z.1 z.2) * (2 * (z.1 * uStar z.1 z.2)) by ring]
  exact ⟨isOpen_iff_mem_nhds.2 fun p hp ↦ (hall p hp).2, fun p hp ↦ (hall p hp).1⟩

/-- Openness of `analyticityRegion` in `ℝ × ℝ`. -/
theorem isOpen_analyticityRegion : IsOpen analyticityRegion := by
  rw [analyticityRegion_eq_inter]
  exact (isOpen_lt continuous_const continuous_fst).inter isOpen_regSet2p_and_continuousAt.1

/-- Continuity of `coexistenceCurve` on `[alphaCrit, ∞)` (hence on `(alphaCrit, ∞)` and right-limit
`hCrit` at `alphaCrit`). -/
private theorem continuousOn_coexistenceCurve_Ici :
    ContinuousOn coexistenceCurve (Set.Ici alphaCrit) := by
  intro α₀ hα₀
  rw [mem_Ici] at hα₀
  have hbdd : ∀ᶠ α in 𝓝[Set.Ici alphaCrit] α₀,
      coexistenceCurve α ∈ Set.Icc (-(Real.log (2 * (α₀ + 1) + 2) + (α₀ + 1) + |hCrit| + 1))
        (Real.log (2 * (α₀ + 1) + 2) + (α₀ + 1) + |hCrit| + 1) := by
    have hlt_mem : Set.Iio (α₀ + 1) ∈ 𝓝 α₀ := Iio_mem_nhds (by linarith)
    filter_upwards [nhdsWithin_le_nhds hlt_mem, self_mem_nhdsWithin] with α hα_hi hα_lo
    rw [mem_Iio] at hα_hi; rw [mem_Ici] at hα_lo
    let B : ℝ := Real.log (2 * (α₀ + 1) + 2) + (α₀ + 1) + |hCrit| + 1
    rcases eq_or_lt_of_le hα_lo with rfl | hgt
    · unfold coexistenceCurve
      split_ifs with hlt
      · exact absurd hlt (lt_irrefl _)
      · have hlog0 : 0 ≤ Real.log (2 * (α₀ + 1) + 2) :=
          Real.log_nonneg (by unfold alphaCrit at hα₀; linarith)
        have ha0 : 0 ≤ α₀ + 1 := by unfold alphaCrit at hα₀; linarith
        exact ⟨by linarith [neg_abs_le hCrit], by linarith [le_abs_self hCrit]⟩
    · obtain ⟨hWm, hW_mono, hW_anti⟩ := unimodal_cubic_genW hgt
      obtain ⟨u₁, hu₁, u₂, hu₂, hu₁_eq, hu₂_eq, cStar, hcStar,
          ⟨uL, huL, uR, huR, hmL, hmR⟩, _, _⟩ :=
        existsUnique_coexistence_of_unimodal (hasDerivAt_cubic_g α) (hasDerivAt_cubic_g' α)
          (by fun_prop) (u_m := 2 / 3) (by norm_num) hWm hW_mono hW_anti
      have hc_eq : coexistenceCurve α = cStar := by
        unfold coexistenceCurve
        split_ifs with hlt
        · refine (existsUnique_coexistence_of_alphaCrit_lt hlt).unique
            (existsUnique_coexistence_of_alphaCrit_lt hlt).choose_spec.1 ?_
          refine ⟨uL, ⟨huL.1.le, (huL.2.trans (hu₁.2.trans (by norm_num))).le⟩,
            uR, ⟨((by norm_num : (0 : ℝ) < 2 / 3).trans (hu₂.1.trans huR.1)).le, huR.2.le⟩,
            huL.2.trans (hu₁.2.trans (hu₂.1.trans huR.1)), ?_, ?_⟩
          · rwa [scalarObj_eq_genObj]
          · rwa [scalarObj_eq_genObj]
        · exact absurd hgt hlt
      rw [hc_eq]
      have hα_pos : 0 < α := by unfold alphaCrit at hgt; linarith
      have hu₁_lo : 1 / (2 * (α₀ + 1) + 2) ≤ u₁ := by
        have h1 : 1 = 2 * α * u₁ ^ 2 * (1 - u₁) := by rw [genW_def] at hu₁_eq; linarith
        have h2 : u₁ ^ 2 * (1 - u₁) ≤ u₁ := by nlinarith [hu₁.1, hu₁.2]
        have h2a : 2 * α * u₁ ^ 2 * (1 - u₁) ≤ 2 * (α₀ + 1) * u₁ := by nlinarith [hu₁.1, hα_hi]
        have h3 : 1 ≤ u₁ * (2 * (α₀ + 1) + 2) := by nlinarith [hu₁.1]
        rwa [div_le_iff₀ (by linarith)]
      have h1u₂_lo : 1 / (2 * (α₀ + 1) + 2) ≤ 1 - u₂ := by
        have h1 : 1 = 2 * α * u₂ ^ 2 * (1 - u₂) := by rw [genW_def] at hu₂_eq; linarith
        have h2 : u₂ ^ 2 ≤ 1 := by nlinarith [hu₂.1, hu₂.2]
        have h2a : 2 * α * u₂ ^ 2 * (1 - u₂) ≤ 2 * (α₀ + 1) * (1 - u₂) := by
          have hα0_pos : 0 ≤ α₀ + 1 := by unfold alphaCrit at hα₀; linarith
          have hle1 : α * u₂ ^ 2 ≤ (α₀ + 1) * 1 :=
            mul_le_mul hα_hi.le h2 (sq_nonneg u₂) hα0_pos
          nlinarith [sub_pos.2 hu₂.2]
        have h3 : 1 ≤ (1 - u₂) * (2 * (α₀ + 1) + 2) := by nlinarith [sub_pos.2 hu₂.2]
        rwa [div_le_iff₀ (by linarith)]
      have hpsi₁_hi : genPsi (fun x ↦ α * x ^ 2) u₁ ≤ B := by
        rw [genPsi_def]
        have hdiv : u₁ / (1 - u₁) ≤ 2 * (α₀ + 1) + 2 := by
          rw [div_le_iff₀ (by linarith [hu₁.2])]
          nlinarith [hu₁.1, hu₁.2]
        have hlog : Real.log (u₁ / (1 - u₁)) ≤ Real.log (2 * (α₀ + 1) + 2) :=
          Real.log_le_log (div_pos hu₁.1 (by linarith [hu₁.2])) hdiv
        dsimp [B]
        nlinarith [sq_nonneg u₁, abs_nonneg hCrit]
      have hpsi₂_lo : -B ≤ genPsi (fun x ↦ α * x ^ 2) u₂ := by
        rw [genPsi_def]
        have hdiv : 1 / (2 * (α₀ + 1) + 2) ≤ u₂ / (1 - u₂) := by
          have : 1 ≤ u₂ / (1 - u₂) := (one_le_div (sub_pos.2 hu₂.2)).2 (by linarith [hu₂.1])
          have : 1 / (2 * (α₀ + 1) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
          linarith
        have hlog : -Real.log (2 * (α₀ + 1) + 2) ≤ Real.log (u₂ / (1 - u₂)) := by
          have := Real.log_le_log (div_pos zero_lt_one (by linarith)) hdiv
          rwa [one_div, Real.log_inv] at this
        have hau2 : α * u₂ ^ 2 ≤ α₀ + 1 := by
          have hsq : u₂ ^ 2 ≤ 1 := by nlinarith [hu₂.1, hu₂.2]
          nlinarith [hα_pos, hα_hi]
        dsimp [B]
        linarith [abs_nonneg hCrit]
      exact ⟨by linarith [hcStar.1], by linarith [hcStar.2]⟩
  refine continuousWithinAt_of_isClosed_graph isOpen_regSet2p_and_continuousAt.1.isClosed_compl
    (fun α hα h ↦ ?_) hα₀ hbdd
  rw [mem_Ici] at hα
  rw [mem_compl_iff, mem_regSet2p_iff, not_not]
  unfold coexistenceCurve
  rcases eq_or_lt_of_le hα with rfl | hgt
  · split_ifs with hlt
    · exact absurd hlt (lt_irrefl _)
    · exact ⟨fun hh ↦ hh.elim (fun h1 ↦ h1.2) (fun h2 ↦ absurd h2.1 (lt_irrefl _)),
        fun hh ↦ Or.inl ⟨rfl, hh⟩⟩
  · split_ifs with hlt
    · exact ⟨fun hh ↦ hh.elim (fun h1 ↦ (hgt.ne' h1.1).elim) (fun h2 ↦ h2.2),
        fun hh ↦ Or.inr ⟨hgt, hh⟩⟩
    · exact absurd hgt hlt

/-- Continuity of `coexistenceCurve` on `(alphaCrit, ∞)`. -/
theorem continuousOn_coexistenceCurve :
    ContinuousOn coexistenceCurve (Set.Ioi alphaCrit) :=
  continuousOn_coexistenceCurve_Ici.mono Ioi_subset_Ici_self

/-- As `α → alphaCrit⁺`, `coexistenceCurve α → hCrit`. -/
theorem tendsto_coexistenceCurve_alphaCrit :
    Tendsto coexistenceCurve (𝓝[>] alphaCrit) (𝓝 hCrit) := by
  have hcont := continuousOn_coexistenceCurve_Ici alphaCrit (Set.mem_Ici.mpr le_rfl)
  have hc0 : coexistenceCurve alphaCrit = hCrit := by
    unfold coexistenceCurve
    split_ifs with hlt
    · exact absurd hlt (lt_irrefl _)
    · rfl
  rw [← hc0]
  exact hcont.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)

/-- Joint real-analyticity of `uStar` on `analyticityRegion`. -/
theorem analyticAt_uStar_uncurry {α h : ℝ} (hp : (α, h) ∈ analyticityRegion) :
    AnalyticAt ℝ (fun p : ℝ × ℝ ↦ uStar p.1 p.2) (α, h) := by
  have hreg : (α, h) ∈ regSet2p := (analyticityRegion_eq_inter ▸ hp).2
  let u₀ := uStar α h
  have hu₀ : u₀ ∈ Set.Ioo 0 1 := uStar_mem_Ioo α h
  have h1u₀ : 0 < 1 - u₀ := sub_pos.2 hu₀.2
  let Ψ : ℝ × ℝ → ℝ := fun z ↦ Real.log (z.2 / (1 - z.2)) - z.1 * z.2 ^ 2
  have hΨ_eq : Ψ (α, u₀) = h := logit_uStar α h
  have hΨ_an : AnalyticAt ℝ Ψ (α, u₀) := by
    have hlog_eq : Ψ =ᶠ[𝓝 (α, u₀)]
        fun z : ℝ × ℝ ↦ Real.log z.2 - Real.log (1 - z.2) - z.1 * z.2 ^ 2 := by
      filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hu₀⟩] with z hz
      dsimp [Ψ]
      rw [Real.log_div hz.2.1.ne' (sub_pos.2 hz.2.2).ne']
    refine AnalyticAt.congr ?_ hlog_eq.symm
    have ha1 : AnalyticAt ℝ (fun z : ℝ × ℝ ↦ z.1) (α, u₀) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _
    have ha2 : AnalyticAt ℝ (fun z : ℝ × ℝ ↦ z.2) (α, u₀) :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _
    have hlog1 : AnalyticAt ℝ (fun z : ℝ × ℝ ↦ Real.log z.2) (α, u₀) :=
      AnalyticAt.comp (g := Real.log) (f := fun z : ℝ × ℝ ↦ z.2)
        (analyticAt_id.log hu₀.1) ha2
    have hlog2 : AnalyticAt ℝ (fun z : ℝ × ℝ ↦ Real.log (1 - z.2)) (α, u₀) :=
      AnalyticAt.comp (g := Real.log) (f := fun z : ℝ × ℝ ↦ 1 - z.2)
        (analyticAt_id.log h1u₀) (analyticAt_const.sub ha2)
    exact (hlog1.sub hlog2).sub (ha1.mul (ha2.pow 2))
  let s : ℝ := (1 - 2 * α * u₀ ^ 2 * (1 - u₀)) / (u₀ * (1 - u₀))
  let L : ℝ →L[ℝ] ℝ := (-u₀ ^ 2) • ContinuousLinearMap.id ℝ ℝ
  have hs_pos : 0 < s :=
    div_pos (sub_pos.2 hreg.2) (mul_pos hu₀.1 h1u₀)
  have hΨ_fd : HasFDerivAt Ψ (L.coprod (s • ContinuousLinearMap.id ℝ ℝ)) (α, u₀) := by
    have hf1 : HasFDerivAt (fun z : ℝ × ℝ ↦ Real.log (z.2 / (1 - z.2)))
        ((1 / (u₀ * (1 - u₀))) • ContinuousLinearMap.snd ℝ ℝ ℝ) (α, u₀) := by
      have h1 := (hasDerivAt_logit hu₀).hasFDerivAt.comp (α, u₀)
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      refine h1.congr_fderiv ?_
      apply ContinuousLinearMap.ext; rintro ⟨da, du⟩
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.toSpanSingleton_apply,
        smul_apply, smul_eq_mul, one_div]
      ring
    have hsq : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2 ^ 2)
        ((2 * u₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) (α, u₀) := by
      have h1 := (hasDerivAt_pow 2 u₀).hasFDerivAt.comp (α, u₀)
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      refine h1.congr_fderiv ?_
      apply ContinuousLinearMap.ext; rintro ⟨da, du⟩
      simp [mul_comm]
    have hf2 : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 * z.2 ^ 2)
        ((u₀ ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (α * (2 * u₀)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (α, u₀) := by
      have hmul := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.mul hsq
      refine hmul.congr_fderiv ?_
      apply ContinuousLinearMap.ext; rintro ⟨da, du⟩
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul]
      ring
    refine (hf1.sub hf2).congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨da, du⟩
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.coprod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.id_apply,
      smul_eq_mul, L, s]
    have hu0_ne : u₀ ≠ 0 := hu₀.1.ne'
    have h1u0_ne : 1 - u₀ ≠ 0 := h1u₀.ne'
    field_simp
    ring
  have hv_cont : ContinuousAt (fun p : ℝ × ℝ ↦ uStar p.1 p.2) (α, Ψ (α, u₀)) := by
    rw [hΨ_eq]
    exact isOpen_regSet2p_and_continuousAt.2 (α, h) hreg
  have hv_eq : ∀ᶠ p : ℝ × ℝ in 𝓝 (α, Ψ (α, u₀)), Ψ (p.1, uStar p.1 p.2) = p.2 :=
    Filter.Eventually.of_forall fun p ↦ logit_uStar p.1 p.2
  have han := analyticAt_section_of_shear hΨ_an hΨ_fd hs_pos.ne'
    (by rw [hΨ_eq]) hv_cont hv_eq
  rwa [hΨ_eq] at han

/-- Joint real-analyticity of `variationalFreeEnergy` on `analyticityRegion`. -/
theorem analyticAt_variationalFreeEnergy_uncurry {α h : ℝ} (hp : (α, h) ∈ analyticityRegion) :
    AnalyticAt ℝ (fun p : ℝ × ℝ ↦ variationalFreeEnergy p.1 p.2) (α, h) := by
  have hu_an : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ uStar p.1 p.2) (α, h) :=
    analyticAt_uStar_uncurry hp
  have hu₀ := uStar_mem_Ioo α h
  have ha1 : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ p.1) (α, h) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _
  have ha2 : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ p.2) (α, h) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _
  have hent_an : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ binaryNegEntropy (uStar p.1 p.2)) (α, h) :=
    AnalyticAt.comp (𝕜 := ℝ) (g := binaryNegEntropy) (f := fun p : ℝ × ℝ ↦ uStar p.1 p.2)
      (analyticAt_binaryNegEntropy hu₀) hu_an
  have h_eq : (fun p : ℝ × ℝ ↦ variationalFreeEnergy p.1 p.2) =
      fun p : ℝ × ℝ ↦ (p.1 / 6) * (uStar p.1 p.2) ^ 3 + (p.2 / 2) * uStar p.1 p.2 -
        (1 / 2) * binaryNegEntropy (uStar p.1 p.2) := by
    ext p; rw [← scalarObj_def, scalarObj_uStar p.1 p.2]
  rw [h_eq]
  exact (((ha1.mul analyticAt_const).mul (hu_an.pow 3)).add
    ((ha2.mul analyticAt_const).mul hu_an)).sub (analyticAt_const.mul hent_an)

/-- Real-analyticity of `a ↦ uStar a h` at `α` when `(α, h) ∈ analyticityRegion`. -/
theorem analyticAt_uStar {α h : ℝ} (hp : (α, h) ∈ analyticityRegion) :
    AnalyticAt ℝ (fun a ↦ uStar a h) α :=
  AnalyticAt.comp (g := fun p : ℝ × ℝ ↦ uStar p.1 p.2) (f := fun a : ℝ ↦ (a, h))
    (analyticAt_uStar_uncurry hp) (analyticAt_id.prod analyticAt_const)

/-- Real-analyticity of `a ↦ variationalFreeEnergy a h` at `α` when `(α, h) ∈ analyticityRegion`. -/
theorem analyticAt_variationalFreeEnergy {α h : ℝ} (hp : (α, h) ∈ analyticityRegion) :
    AnalyticAt ℝ (fun a ↦ variationalFreeEnergy a h) α :=
  AnalyticAt.comp (g := fun p : ℝ × ℝ ↦ variationalFreeEnergy p.1 p.2) (f := fun a : ℝ ↦ (a, h))
    (analyticAt_variationalFreeEnergy_uncurry hp) (analyticAt_id.prod analyticAt_const)

/-- Asymptotic triangle CLT variance `v(α, h) = 3 * (uStar α h) ^ 2 * ∂_α uStar α h`. -/
def cltVariance (α h : ℝ) : ℝ :=
  3 * (uStar α h) ^ 2 * deriv (fun a ↦ uStar a h) α

/-- Definitional unfolding of `cltVariance`. -/
theorem cltVariance_def (α h : ℝ) :
    cltVariance α h = 3 * (uStar α h) ^ 2 * deriv (fun a ↦ uStar a h) α := by
  rfl

/-- Explicit formula for `∂_α uStar α h` on `analyticityRegion`. -/
theorem deriv_uStar {α h : ℝ} (hp : (α, h) ∈ analyticityRegion) :
    deriv (fun a ↦ uStar a h) α =
      (uStar α h) ^ 3 * (1 - uStar α h) /
        (1 - 2 * α * (uStar α h) ^ 2 * (1 - uStar α h)) := by
  have hreg : (α, h) ∈ regSet2p := (analyticityRegion_eq_inter ▸ hp).2
  let u : ℝ → ℝ := fun a ↦ uStar a h
  have hu_diff : DifferentiableAt ℝ u α := (analyticAt_uStar hp).differentiableAt
  have hu₀ := uStar_mem_Ioo α h
  have h1u₀ : 0 < 1 - u α := sub_pos.2 hu₀.2
  have hsq : HasDerivAt (fun a ↦ (u a) ^ 2) (2 * u α * deriv u α) α := by
    have h1 := (hasDerivAt_pow 2 (u α)).comp α hu_diff.hasDerivAt
    have h2 : (fun a ↦ (u a) ^ 2) = ((fun x : ℝ ↦ x ^ 2) ∘ u) := rfl
    rw [h2]
    convert h1 using 1
    ring
  have hlogit : HasDerivAt (fun a ↦ Real.log (u a / (1 - u a)))
      ((1 / (u α * (1 - u α))) * deriv u α) α := by
    have h1 := (hasDerivAt_logit hu₀).comp α hu_diff.hasDerivAt
    have h2 : (fun a ↦ Real.log (u a / (1 - u a))) =
        ((fun t : ℝ ↦ Real.log (t / (1 - t))) ∘ u) := rfl
    rw [h2]
    exact h1
  have hprod : HasDerivAt (fun a ↦ a * (u a) ^ 2)
      (1 * (u α) ^ 2 + α * (2 * u α * deriv u α)) α :=
    (hasDerivAt_id α).mul hsq
  have hd_lhs : HasDerivAt (fun a ↦ Real.log (u a / (1 - u a)) - a * (u a) ^ 2)
      ((1 / (u α * (1 - u α))) * deriv u α -
        (1 * (u α) ^ 2 + α * (2 * u α * deriv u α))) α :=
    hlogit.sub hprod
  have hconst : (fun a ↦ Real.log (u a / (1 - u a)) - a * (u a) ^ 2) = fun _ ↦ h := by
    ext a; exact logit_uStar a h
  rw [hconst] at hd_lhs
  have hzero : (1 / (u α * (1 - u α))) * deriv u α -
      (1 * (u α) ^ 2 + α * (2 * u α * deriv u α)) = 0 :=
    hd_lhs.unique (hasDerivAt_const α h)
  have hden_pos : 0 < 1 - 2 * α * (u α) ^ 2 * (1 - u α) := sub_pos.2 hreg.2
  have hu0_ne : u α ≠ 0 := hu₀.1.ne'
  have h1u0_ne : 1 - u α ≠ 0 := h1u₀.ne'
  have hlin : (1 - 2 * α * (u α) ^ 2 * (1 - u α)) * deriv u α = (u α) ^ 3 * (1 - u α) := by
    have hmul := congrArg (fun t ↦ u α * (1 - u α) * t) hzero
    field_simp at hmul
    linarith
  rw [eq_div_iff hden_pos.ne']
  linarith

/-- Strict positivity of `∂_α uStar α h` on `analyticityRegion`. -/
theorem deriv_uStar_pos {α h : ℝ} (hp : (α, h) ∈ analyticityRegion) :
    0 < deriv (fun a ↦ uStar a h) α := by
  have hreg : (α, h) ∈ regSet2p := (analyticityRegion_eq_inter ▸ hp).2
  have hu₀ := uStar_mem_Ioo α h
  rw [deriv_uStar hp]
  exact div_pos (mul_pos (pow_pos hu₀.1 3) (sub_pos.2 hu₀.2)) (sub_pos.2 hreg.2)

/-- Explicit rational formula for `cltVariance α h` on `analyticityRegion`. -/
theorem cltVariance_eq_explicit {α h : ℝ} (hp : (α, h) ∈ analyticityRegion) :
    cltVariance α h =
      3 * (uStar α h) ^ 5 * (1 - uStar α h) /
        (1 - 2 * α * (uStar α h) ^ 2 * (1 - uStar α h)) := by
  rw [cltVariance_def, deriv_uStar hp]
  ring

/-- Strict positivity of `cltVariance α h` on `analyticityRegion`. -/
theorem cltVariance_pos {α h : ℝ} (hp : (α, h) ∈ analyticityRegion) :
    0 < cltVariance α h := by
  rw [cltVariance_def]
  exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (uStar_mem_Ioo α h).1)) (deriv_uStar_pos hp)

/-- Mean-field comparison coefficient `c₀(α, h)` from the variance remark. -/
def meanFieldCoeff (α h : ℝ) : ℝ :=
  (1 - 2 * α * (uStar α h) ^ 2 * (1 - uStar α h)) / (4 * α * uStar α h * (1 - uStar α h))

/-- Definitional unfolding of `meanFieldCoeff`. -/
theorem meanFieldCoeff_def (α h : ℝ) :
    meanFieldCoeff α h =
      (1 - 2 * α * (uStar α h) ^ 2 * (1 - uStar α h)) / (4 * α * uStar α h * (1 - uStar α h)) := by
  rfl

/-- Unconditionally for `α ≠ 0` and `(α, h) ∈ analyticityRegion`,
`3 * u*⁴ / (4 * meanFieldCoeff α h) = α * cltVariance α h`. -/
theorem three_mul_uStar_pow_four_div_four_mul_meanFieldCoeff {α h : ℝ}
    (hα : α ≠ 0) (hp : (α, h) ∈ analyticityRegion) :
    3 * (uStar α h) ^ 4 / (4 * meanFieldCoeff α h) = α * cltVariance α h := by
  have hreg : (α, h) ∈ regSet2p := (analyticityRegion_eq_inter ▸ hp).2
  have hu := uStar_mem_Ioo α h
  have hu0 : uStar α h ≠ 0 := hu.1.ne'
  have h1u0 : 1 - uStar α h ≠ 0 := (sub_pos.2 hu.2).ne'
  have hden : 1 - 2 * α * (uStar α h) ^ 2 * (1 - uStar α h) ≠ 0 := (sub_pos.2 hreg.2).ne'
  rw [meanFieldCoeff_def, cltVariance_eq_explicit hp]
  field_simp

/-- Repaired mean-field variance relation: for `α ≠ 0` and `(α, h) ∈ analyticityRegion`,
`cltVariance α h = 3 * (uStar α h) ^ 4 / (4 * α * meanFieldCoeff α h)`. -/
theorem cltVariance_eq_div_meanFieldCoeff {α h : ℝ}
    (hα : α ≠ 0) (hp : (α, h) ∈ analyticityRegion) :
    cltVariance α h = 3 * (uStar α h) ^ 4 / (4 * α * meanFieldCoeff α h) := by
  have hid := three_mul_uStar_pow_four_div_four_mul_meanFieldCoeff hα hp
  calc cltVariance α h
      = (α * cltVariance α h) / α := (mul_div_cancel_left₀ _ hα).symm
    _ = (3 * (uStar α h) ^ 4 / (4 * meanFieldCoeff α h)) / α := by rw [hid]
    _ = 3 * (uStar α h) ^ 4 / (4 * α * meanFieldCoeff α h) := by rw [div_div]; ring

/-- For `α ≠ 0` and `(α, h) ∈ analyticityRegion`, the unscaled identity
`cltVariance α h = 3 * u*⁴ / (4 * meanFieldCoeff α h)` holds if and only if `α = 1`. -/
theorem cltVariance_eq_conjectured_iff {α h : ℝ}
    (hα : α ≠ 0) (hp : (α, h) ∈ analyticityRegion) :
    cltVariance α h = 3 * (uStar α h) ^ 4 / (4 * meanFieldCoeff α h) ↔ α = 1 := by
  rw [three_mul_uStar_pow_four_div_four_mul_meanFieldCoeff hα hp]
  have hv : 0 < cltVariance α h := cltVariance_pos hp
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by subst h; ring⟩

/-- Counterexample in `analyticityRegion` (`α = 2, h = -1 / 2`) showing the missing `α` factor in
`3 * u*⁴ / (4 * c₀)`. -/
theorem cltVariance_ne_conjectured_at_two :
    (2, -(1 / 2 : ℝ)) ∈ analyticityRegion ∧
      cltVariance 2 (-(1 / 2)) ≠
        3 * (uStar 2 (-(1 / 2))) ^ 4 / (4 * meanFieldCoeff 2 (-(1 / 2))) := by
  have hp : (2, -(1 / 2 : ℝ)) ∈ analyticityRegion := by
    rw [analyticityRegion_eq_inter]
    refine ⟨by unfold replicaSymmetricDomain; norm_num, ?_⟩
    rw [mem_regSet2p_iff]
    unfold alphaCrit
    norm_num
  exact ⟨hp, mt (cltVariance_eq_conjectured_iff (by norm_num) hp).1 (by norm_num)⟩

/-- First `α`-derivative of `variationalFreeEnergy`: `6 * ∂_α f_{α,h} = (uStar α h) ^ 3`. -/
theorem six_mul_deriv_variationalFreeEnergy {α h : ℝ} (hp : (α, h) ∈ analyticityRegion) :
    6 * deriv (fun a ↦ variationalFreeEnergy a h) α = (uStar α h) ^ 3 := by
  let u : ℝ → ℝ := fun a ↦ uStar a h
  have hu_diff : DifferentiableAt ℝ u α := (analyticAt_uStar hp).differentiableAt
  have hu₀ := uStar_mem_Ioo α h
  have hf_eq : (fun a ↦ variationalFreeEnergy a h) =
      fun a ↦ (a / 6) * (u a) ^ 3 + (h / 2) * u a - (1 / 2) * binaryNegEntropy (u a) := by
    ext a; rw [← scalarObj_def, scalarObj_uStar a h]
  have hd_u3 : HasDerivAt (fun a ↦ (u a) ^ 3) (3 * (u α) ^ 2 * deriv u α) α := by
    have h1 := (hasDerivAt_pow 3 (u α)).comp α hu_diff.hasDerivAt
    have h2 : (fun a ↦ (u a) ^ 3) = ((fun x : ℝ ↦ x ^ 3) ∘ u) := rfl
    rw [h2]
    convert h1 using 1
  have hd_a6 : HasDerivAt (fun a : ℝ ↦ a / 6) (1 / 6) α := by
    simpa using (hasDerivAt_id α).div_const (6 : ℝ)
  have hd1 := hd_a6.mul hd_u3
  have hd2 := hu_diff.hasDerivAt.const_mul (h / 2)
  have hd3 := ((hasDerivAt_binaryNegEntropy hu₀).comp α hu_diff.hasDerivAt).const_mul (1 / 2)
  have hd_f : HasDerivAt (fun a ↦ (a / 6) * (u a) ^ 3 + (h / 2) * u a -
      (1 / 2) * binaryNegEntropy (u a))
      ((1 / 6 * (u α) ^ 3 + (α / 6) * (3 * (u α) ^ 2 * deriv u α)) +
        (h / 2) * deriv u α - (1 / 2) * (Real.log (u α / (1 - u α)) * deriv u α)) α :=
    (hd1.add hd2).sub hd3
  rw [hf_eq, hd_f.deriv]
  have hlog := logit_uStar α h
  dsimp [u] at hlog ⊢
  linear_combination -(3 * deriv (fun a ↦ uStar a h) α) * hlog

/-- Second `α`-derivative of `variationalFreeEnergy`: `6 * ∂_{αα} f_{α,h} = cltVariance α h`. -/
theorem six_mul_deriv_deriv_variationalFreeEnergy {α h : ℝ} (hp : (α, h) ∈ analyticityRegion) :
    6 * deriv (deriv (fun a ↦ variationalFreeEnergy a h)) α = cltVariance α h := by
  have hev_an : ∀ᶠ a in 𝓝 α, (a, h) ∈ analyticityRegion :=
    (continuousAt_id.prodMk continuousAt_const).eventually (isOpen_analyticityRegion.mem_nhds hp)
  have hev_d : deriv (fun a ↦ variationalFreeEnergy a h) =ᶠ[𝓝 α]
      fun a ↦ (1 / 6) * (uStar a h) ^ 3 := by
    filter_upwards [hev_an] with a ha
    have := six_mul_deriv_variationalFreeEnergy ha
    linarith
  have hu_diff : DifferentiableAt ℝ (fun a ↦ uStar a h) α := (analyticAt_uStar hp).differentiableAt
  have hd_u3 : HasDerivAt (fun a ↦ (1 / 6 : ℝ) * (uStar a h) ^ 3)
      ((1 / 6) * (3 * (uStar α h) ^ 2 * deriv (fun a ↦ uStar a h) α)) α := by
    have h1 := (hasDerivAt_pow 3 (uStar α h)).comp α hu_diff.hasDerivAt
    have h2 : HasDerivAt (fun a ↦ (uStar a h) ^ 3)
        (3 * (uStar α h) ^ 2 * deriv (fun a ↦ uStar a h) α) α := by
      have h3 : (fun a ↦ (uStar a h) ^ 3) = ((fun x : ℝ ↦ x ^ 3) ∘ fun a ↦ uStar a h) := rfl
      rw [h3]
      convert h1 using 1
    exact h2.const_mul (1 / 6)
  rw [hev_d.deriv_eq, hd_u3.deriv, cltVariance_def]
  ring

/-- For every `h : ℝ`, `(0, h) ∈ analyticityRegion`. -/
theorem zero_mem_analyticityRegion (h : ℝ) : (0, h) ∈ analyticityRegion := by
  rw [analyticityRegion_eq_inter]
  refine ⟨by unfold replicaSymmetricDomain; norm_num, ?_⟩
  rw [mem_regSet2p_iff]
  unfold alphaCrit
  norm_num

/-- Erdős--Rényi variance at `α = 0`: `cltVariance 0 h = 3 * p ^ 5 * (1 - p)` with
`p = exp h / (1 + exp h)`. -/
theorem cltVariance_zero_left (h : ℝ) :
    cltVariance 0 h =
      3 * (Real.exp h / (1 + Real.exp h)) ^ 5 * (1 - Real.exp h / (1 + Real.exp h)) := by
  rw [cltVariance_eq_explicit (zero_mem_analyticityRegion h), uStar_zero_left]
  ring

end Papers.arxiv_2507_17484
end
