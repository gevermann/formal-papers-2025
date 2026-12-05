module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julián López-Gómez, Eduardo
   Muñoz-Hernández, Fabio Zanolin, "Global multiplicity results in a Moore–Nehari type problem
   with a spectral parameter", arXiv:2505.00431, https://arxiv.org/abs/2505.00431, DOI:
   https://doi.org/10.1016/j.jde.2025.113628. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import TauCeti.Topology.ContinuousMap.Ascoli
import TauCeti.Topology.Order.ProjIcc

/-!
# Banach Space `𝒞¹([0, 1]; ℝ)` and Dirichlet Green's Operator for the Moore–Nehari Problem

Foundational Banach-space and Dirichlet Green-operator infrastructure on `[0, 1]` for the
one-dimensional Moore–Nehari problem `-u'' = λ u + a_h(x) u^p` with `u(0) = u(1) = 0`.

## Main declarations

* **Banach space `𝒞¹([0, 1]; ℝ)`**: `c1Submodule01`,
  `C1UnitInterval`, `isClosed_c1Submodule01`,
  `toC0CLM`, `derivC0CLM`,
  `toC1UnitInterval`, `isBounded_range_toC1UnitInterval_iff`,
  `tendsto_toC1UnitInterval_iff`.
* **Piecewise weight and Dirichlet Green's operator**: `mooreNehariWeight`,
  `integral_mooreNehariWeight`, `dirichletGreen01`,
  `contDiffOn_one_dirichletGreen01`, `derivWithin_dirichletGreen01`,
  `abs_dirichletGreen01_mooreNehariWeight_mul_le`,
  `abs_derivWithin_dirichletGreen01_mooreNehariWeight_mul_le`,
  `exists_subseq_tendsto_toC1UnitInterval_dirichletGreen01`.

## Source correspondence

Source: `LGMHZ_25.tex`:
- `\label{1.3}`: `mooreNehariWeight`, `integral_mooreNehariWeight`.
- `\label{3.3}`: `dirichletGreen01`,
  `exists_subseq_tendsto_toC1UnitInterval_dirichletGreen01`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff NNReal

namespace Papers.arxiv_2505_00431

/-! ### 1. Canonical Banach Space `𝒞¹([0, 1]; ℝ)` and `𝒞([0, 1]; ℝ)` Bridges -/

section C1Space

private lemma continuousOn_dite_Icc01 (g : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ContinuousOn (fun t : ℝ ↦ if ht : t ∈ Set.Icc (0 : ℝ) 1 then g ⟨t, ht⟩ else 0)
      (Set.Icc (0 : ℝ) 1) :=
  (g.continuous.comp
    (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one))).continuousOn.congr
    fun t ht ↦ by simp [ht, Set.projIcc_of_mem zero_le_one ht]

private lemma intervalIntegrable_dite_Icc01 (g : C(Set.Icc (0 : ℝ) 1, ℝ))
    (x : Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun t : ℝ ↦ if ht : t ∈ Set.Icc (0 : ℝ) 1 then g ⟨t, ht⟩ else 0)
      volume 0 x.1 :=
  ((continuousOn_dite_Icc01 g).mono
    (uIcc_of_le x.2.1 ▸ Icc_subset_Icc_right x.2.2)).intervalIntegrable

lemma zero_mem_Icc01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩

/-- The closed linear subspace of `C([0, 1], ℝ) × C([0, 1], ℝ)` consisting of pairs `(u, v)` where
`u(x) - u(0) = ∫₀ˣ v(t) dt` for all `x ∈ [0, 1]`. -/
def c1Submodule01 :
    Submodule ℝ (C(Set.Icc (0 : ℝ) 1, ℝ) × C(Set.Icc (0 : ℝ) 1, ℝ)) where
  carrier := { q | ∀ x : Set.Icc (0 : ℝ) 1,
    q.1 x - q.1 ⟨0, zero_mem_Icc01⟩ =
      ∫ t in (0 : ℝ)..x.1, (if ht : t ∈ Set.Icc (0 : ℝ) 1 then q.2 ⟨t, ht⟩ else 0) }
  zero_mem' x := by simp
  add_mem' {q₁ q₂} hq₁ hq₂ x := by
    have hcongr : EqOn
        (fun t : ℝ ↦ (if ht : t ∈ Set.Icc (0 : ℝ) 1 then q₁.2 ⟨t, ht⟩ else 0) +
          (if ht : t ∈ Set.Icc (0 : ℝ) 1 then q₂.2 ⟨t, ht⟩ else 0))
        (fun t : ℝ ↦ if ht : t ∈ Set.Icc (0 : ℝ) 1 then q₁.2 ⟨t, ht⟩ + q₂.2 ⟨t, ht⟩ else 0)
        (uIcc 0 x.1) := fun t _ ↦ by by_cases ht : t ∈ Set.Icc (0 : ℝ) 1 <;> simp [ht]
    change (q₁.1 + q₂.1) x - (q₁.1 + q₂.1) ⟨0, zero_mem_Icc01⟩ =
      ∫ t in (0 : ℝ)..x.1, (if ht : t ∈ Set.Icc (0 : ℝ) 1 then (q₁.2 + q₂.2) ⟨t, ht⟩ else 0)
    simp only [ContinuousMap.add_apply]
    have hq₁x : q₁.1 x - q₁.1 ⟨0, zero_mem_Icc01⟩ =
        ∫ t in (0 : ℝ)..x.1, (if ht : t ∈ Set.Icc (0 : ℝ) 1 then q₁.2 ⟨t, ht⟩ else 0) := hq₁ x
    have hq₂x : q₂.1 x - q₂.1 ⟨0, zero_mem_Icc01⟩ =
        ∫ t in (0 : ℝ)..x.1, (if ht : t ∈ Set.Icc (0 : ℝ) 1 then q₂.2 ⟨t, ht⟩ else 0) := hq₂ x
    rw [show q₁.1 x + q₂.1 x - (q₁.1 ⟨0, zero_mem_Icc01⟩ + q₂.1 ⟨0, zero_mem_Icc01⟩) =
        (q₁.1 x - q₁.1 ⟨0, zero_mem_Icc01⟩) + (q₂.1 x - q₂.1 ⟨0, zero_mem_Icc01⟩) by ring,
      hq₁x, hq₂x, ← intervalIntegral.integral_add (intervalIntegrable_dite_Icc01 q₁.2 x)
        (intervalIntegrable_dite_Icc01 q₂.2 x)]
    exact intervalIntegral.integral_congr hcongr
  smul_mem' c {q} hq x := by
    have hcongr : EqOn
        (fun t : ℝ ↦ c * (if ht : t ∈ Set.Icc (0 : ℝ) 1 then q.2 ⟨t, ht⟩ else 0))
        (fun t : ℝ ↦ if ht : t ∈ Set.Icc (0 : ℝ) 1 then c * q.2 ⟨t, ht⟩ else 0)
        (uIcc 0 x.1) := fun t _ ↦ by by_cases ht : t ∈ Set.Icc (0 : ℝ) 1 <;> simp [ht]
    change (c • q.1) x - (c • q.1) ⟨0, zero_mem_Icc01⟩ =
      ∫ t in (0 : ℝ)..x.1, (if ht : t ∈ Set.Icc (0 : ℝ) 1 then (c • q.2) ⟨t, ht⟩ else 0)
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
    have hqx : q.1 x - q.1 ⟨0, zero_mem_Icc01⟩ =
        ∫ t in (0 : ℝ)..x.1, (if ht : t ∈ Set.Icc (0 : ℝ) 1 then q.2 ⟨t, ht⟩ else 0) := hq x
    rw [← mul_sub, hqx, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr hcongr

/-- Definitional carrier identity for `c1Submodule01`. -/
theorem c1Submodule01_carrier :
    (c1Submodule01 : Set (C(Set.Icc (0 : ℝ) 1, ℝ) × C(Set.Icc (0 : ℝ) 1, ℝ))) =
      { q | ∀ x : Set.Icc (0 : ℝ) 1,
        q.1 x - q.1 ⟨0, zero_mem_Icc01⟩ =
          ∫ t in (0 : ℝ)..x.1, (if ht : t ∈ Set.Icc (0 : ℝ) 1 then q.2 ⟨t, ht⟩ else 0) } := rfl

@[simp, grind =]
theorem mem_c1Submodule01_iff {q : C(Set.Icc (0 : ℝ) 1, ℝ) × C(Set.Icc (0 : ℝ) 1, ℝ)} :
    q ∈ c1Submodule01 ↔ ∀ x : Set.Icc (0 : ℝ) 1,
      q.1 x - q.1 ⟨0, zero_mem_Icc01⟩ =
        ∫ t in (0 : ℝ)..x.1, (if ht : t ∈ Set.Icc (0 : ℝ) 1 then q.2 ⟨t, ht⟩ else 0) := Iff.rfl

/-- Canonical Banach space `𝒞¹([0, 1]; ℝ)` realized as the closed subspace `c1Submodule01`. -/
abbrev C1UnitInterval : Type := ↥c1Submodule01

/-- `c1Submodule01` is closed in `C([0, 1], ℝ) × C([0, 1], ℝ)`, equipping `C1UnitInterval` with a
canonical Banach-space structure. -/
theorem isClosed_c1Submodule01 :
    IsClosed (c1Submodule01 : Set (C(Set.Icc (0 : ℝ) 1, ℝ) × C(Set.Icc (0 : ℝ) 1, ℝ))) := by
  have heq : (c1Submodule01 : Set (C(Set.Icc (0 : ℝ) 1, ℝ) × C(Set.Icc (0 : ℝ) 1, ℝ))) =
      ⋂ x : Set.Icc (0 : ℝ) 1, { q : C(Set.Icc (0 : ℝ) 1, ℝ) × C(Set.Icc (0 : ℝ) 1, ℝ) |
        q.1 x - q.1 ⟨0, zero_mem_Icc01⟩ =
          ∫ t in (0 : ℝ)..x.1, (if ht : t ∈ Set.Icc (0 : ℝ) 1 then q.2 ⟨t, ht⟩ else 0) } := by
    ext q; simp
  rw [heq]
  refine isClosed_iInter fun x ↦ isClosed_eq ?_ ?_
  · exact ((continuous_eval_const x).comp continuous_fst).sub
      ((continuous_eval_const (⟨0, zero_mem_Icc01⟩ : Set.Icc (0 : ℝ) 1)).comp continuous_fst)
  · refine (LipschitzWith.of_dist_le_mul (K := 1) fun q₁ q₂ ↦ ?_).continuous
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    have hsub : EqOn
        (fun t : ℝ ↦ (if ht : t ∈ Set.Icc (0 : ℝ) 1 then q₁.2 ⟨t, ht⟩ else 0) -
          (if ht : t ∈ Set.Icc (0 : ℝ) 1 then q₂.2 ⟨t, ht⟩ else 0))
        (fun t : ℝ ↦ if ht : t ∈ Set.Icc (0 : ℝ) 1 then (q₁.2 - q₂.2) ⟨t, ht⟩ else 0)
        (uIcc 0 x.1) := fun t _ ↦ by by_cases ht : t ∈ Set.Icc (0 : ℝ) 1 <;> simp [ht]
    rw [← intervalIntegral.integral_sub (intervalIntegrable_dite_Icc01 q₁.2 x)
      (intervalIntegrable_dite_Icc01 q₂.2 x), intervalIntegral.integral_congr hsub,
      ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖q₁.2 - q₂.2‖) fun t ht ↦ ?_
      ).trans ?_
    · rw [uIoc_of_le x.2.1] at ht
      have hmem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.trans x.2.2⟩
      simpa [hmem] using ContinuousMap.norm_coe_le_norm (q₁.2 - q₂.2) ⟨t, hmem⟩
    · rw [sub_zero, abs_of_nonneg x.2.1]
      exact (mul_le_of_le_one_right (norm_nonneg _) x.2.2).trans
        (by rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_right _ _)

/-- Complete Banach-space instance on `C1UnitInterval`. -/
instance instCompleteSpaceC1UnitInterval : CompleteSpace C1UnitInterval :=
  isClosed_c1Submodule01.completeSpace_coe

/-- Continuous linear value projection `C1UnitInterval →L[ℝ] C([0, 1], ℝ)`. -/
def toC0CLM : C1UnitInterval →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) :=
  (ContinuousLinearMap.fst ℝ (C(Set.Icc (0 : ℝ) 1, ℝ)) (C(Set.Icc (0 : ℝ) 1, ℝ))).comp
    c1Submodule01.subtypeL

/-- Definitional unfolding of `toC0CLM`. -/
theorem toC0CLM_def :
    toC0CLM =
      (ContinuousLinearMap.fst ℝ (C(Set.Icc (0 : ℝ) 1, ℝ)) (C(Set.Icc (0 : ℝ) 1, ℝ))).comp
        c1Submodule01.subtypeL := rfl

@[simp, grind =]
theorem toC0CLM_apply (u : C1UnitInterval) : toC0CLM u = u.1.1 := rfl

/-- Continuous linear derivative projection `C1UnitInterval →L[ℝ] C([0, 1], ℝ)`. -/
def derivC0CLM : C1UnitInterval →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) :=
  (ContinuousLinearMap.snd ℝ (C(Set.Icc (0 : ℝ) 1, ℝ)) (C(Set.Icc (0 : ℝ) 1, ℝ))).comp
    c1Submodule01.subtypeL

/-- Definitional unfolding of `derivC0CLM`. -/
theorem derivC0CLM_def :
    derivC0CLM =
      (ContinuousLinearMap.snd ℝ (C(Set.Icc (0 : ℝ) 1, ℝ)) (C(Set.Icc (0 : ℝ) 1, ℝ))).comp
        c1Submodule01.subtypeL := rfl

@[simp, grind =]
theorem derivC0CLM_apply (u : C1UnitInterval) : derivC0CLM u = u.1.2 := rfl

/-- Canonical constructor embedding a `C¹` function on `[0, 1]` into `C1UnitInterval`. -/
def toC1UnitInterval (u : ℝ → ℝ) (hu : ContDiffOn ℝ 1 u (Set.Icc 0 1)) : C1UnitInterval :=
  ⟨(⟨fun x ↦ u x.1, hu.continuousOn.comp_continuous continuous_subtype_val fun x ↦ x.2⟩,
    ⟨fun x ↦ derivWithin u (Set.Icc 0 1) x.1,
      (ContDiffOn.continuousOn_derivWithin hu (uniqueDiffOn_Icc zero_lt_one)
        le_rfl).comp_continuous continuous_subtype_val fun x ↦ x.2⟩), by
    intro x
    dsimp only [ContinuousMap.coe_mk]
    have hdu : ContinuousOn (derivWithin u (Set.Icc 0 1)) (Set.Icc 0 1) :=
      ContDiffOn.continuousOn_derivWithin hu (uniqueDiffOn_Icc zero_lt_one) le_rfl
    have hcongr : EqOn
        (fun t : ℝ ↦ if ht : t ∈ Set.Icc (0 : ℝ) 1 then derivWithin u (Set.Icc 0 1) t else 0)
        (derivWithin u (Set.Icc 0 1)) (uIcc 0 x.1) := fun t ht ↦ by
      rw [uIcc_of_le x.2.1] at ht
      simp [show t ∈ Set.Icc (0 : ℝ) 1 from ⟨ht.1, ht.2.trans x.2.2⟩]
    rw [intervalIntegral.integral_congr hcongr]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le x.2.1
      (hu.continuousOn.mono (Icc_subset_Icc_right x.2.2))
      (fun t ht ↦ ((hu.differentiableOn one_ne_zero t
        ⟨ht.1.le, ht.2.le.trans x.2.2⟩).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds ht.1 (ht.2.trans_le x.2.2)))
      (hdu.mono (uIcc_of_le x.2.1 ▸ Icc_subset_Icc_right x.2.2)).intervalIntegrable).symm⟩

/-- Definitional unfolding of `toC1UnitInterval` in the ambient product. -/
theorem toC1UnitInterval_coe (u : ℝ → ℝ) (hu : ContDiffOn ℝ 1 u (Set.Icc 0 1)) :
    (toC1UnitInterval u hu : C(Set.Icc (0 : ℝ) 1, ℝ) × C(Set.Icc (0 : ℝ) 1, ℝ)) =
      (⟨fun x ↦ u x.1, hu.continuousOn.comp_continuous continuous_subtype_val fun x ↦ x.2⟩,
       ⟨fun x ↦ derivWithin u (Set.Icc 0 1) x.1,
         (ContDiffOn.continuousOn_derivWithin hu (uniqueDiffOn_Icc zero_lt_one)
           le_rfl).comp_continuous continuous_subtype_val fun x ↦ x.2⟩) := rfl

@[simp, grind =]
theorem toC1UnitInterval_fst_apply (u : ℝ → ℝ) (hu : ContDiffOn ℝ 1 u (Set.Icc 0 1))
    (x : Set.Icc (0 : ℝ) 1) : (toC1UnitInterval u hu).1.1 x = u x.1 := rfl

@[simp, grind =]
theorem toC1UnitInterval_snd_apply (u : ℝ → ℝ) (hu : ContDiffOn ℝ 1 u (Set.Icc 0 1))
    (x : Set.Icc (0 : ℝ) 1) : (toC1UnitInterval u hu).1.2 x = derivWithin u (Set.Icc 0 1) x.1 := rfl

theorem toC1UnitInterval_fst_mk (u : ℝ → ℝ) (hu : ContDiffOn ℝ 1 u (Set.Icc 0 1))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : (toC1UnitInterval u hu).1.1 ⟨x, hx⟩ = u x := rfl

theorem toC1UnitInterval_snd_mk (u : ℝ → ℝ) (hu : ContDiffOn ℝ 1 u (Set.Icc 0 1))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (toC1UnitInterval u hu).1.2 ⟨x, hx⟩ = derivWithin u (Set.Icc 0 1) x := rfl

/-- Every element `q : C1UnitInterval` lifts via `Set.projIcc 0 1` to a `C¹` function on `[0, 1]`
whose within-interval derivative on `[0, 1]` is `q.1.2`. -/
theorem contDiffOn_and_derivWithin_of_mem_c1Submodule01 (q : C1UnitInterval) :
    ContDiffOn ℝ 1 (fun t ↦ q.1.1 (Set.projIcc 0 1 zero_le_one t)) (Set.Icc 0 1) ∧
      ∀ x : Set.Icc (0 : ℝ) 1,
        derivWithin (fun t ↦ q.1.1 (Set.projIcc 0 1 zero_le_one t)) (Set.Icc 0 1) x.1 =
          q.1.2 x := by
  let f : ℝ → ℝ := fun t ↦ q.1.1 (Set.projIcc 0 1 zero_le_one t)
  let g : ℝ → ℝ := fun t ↦ q.1.2 (Set.projIcc 0 1 zero_le_one t)
  have hf : Continuous f :=
    q.1.1.continuous.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one))
  have hg : Continuous g :=
    q.1.2.continuous.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one))
  have hfeq : ∀ t : ℝ, (ht : t ∈ Set.Icc (0 : ℝ) 1) → f t = q.1.1 ⟨t, ht⟩ := fun t ht ↦ by
    simp [f, Set.projIcc_of_mem zero_le_one ht]
  have hgeq : ∀ t : ℝ, (ht : t ∈ Set.Icc (0 : ℝ) 1) → g t = q.1.2 ⟨t, ht⟩ := fun t ht ↦ by
    simp [g, Set.projIcc_of_mem zero_le_one ht]
  have hd_ioo : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (g t) t := fun t ht ↦ by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
    have hev : f =ᶠ[𝓝 t] fun s ↦ q.1.1 ⟨0, zero_mem_Icc01⟩ + ∫ r in (0 : ℝ)..s, g r := by
      filter_upwards [hmem] with s hs
      have hs' : s ∈ Set.Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
      have hqs := q.2 ⟨s, hs'⟩
      have hc : EqOn (fun r : ℝ ↦ if hr : r ∈ Set.Icc (0 : ℝ) 1 then q.1.2 ⟨r, hr⟩ else 0) g
          (uIcc 0 s) := fun r hr ↦ by
        rw [uIcc_of_le hs'.1] at hr
        have hr' : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans hs'.2⟩
        simp [hr', hgeq r hr']
      rw [hfeq s hs']
      rw [intervalIntegral.integral_congr hc] at hqs
      linarith
    exact ((intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_add _
      ).congr_of_eventuallyEq hev
  have hc1 : ContDiffOn ℝ 1 f (Set.Icc 0 1) :=
    TauCeti.contDiffOn_Icc_of_continuous_jet (n := 1) (J := fun k ↦ if k = 0 then f else g)
      (fun _ _ ↦ rfl)
      (fun j _ ↦ by by_cases hj : j = 0 <;> simp [hj, hf.continuousOn, hg.continuousOn])
      fun j hj x hx ↦ by
        obtain rfl : j = 0 := by omega
        exact hd_ioo x hx
  refine ⟨hc1, fun x ↦ ?_⟩
  rw [← hgeq x.1 x.2]
  exact (TauCeti.hasDerivWithinAt_Icc_of_continuousOn hf.continuousOn hg.continuousOn hd_ioo
    x.2).derivWithin (uniqueDiffOn_Icc zero_lt_one x.1 x.2)

/-- The value projection `toC0CLM : C1UnitInterval →L[ℝ] C([0, 1], ℝ)` is injective. -/
theorem toC0CLM_injective : Function.Injective toC0CLM := by
  intro q₁ q₂ h
  have h1 : q₁.1.1 = q₂.1.1 := h
  apply Subtype.ext; apply Prod.ext h1; ext x
  rw [← (contDiffOn_and_derivWithin_of_mem_c1Submodule01 q₁).2 x,
    ← (contDiffOn_and_derivWithin_of_mem_c1Submodule01 q₂).2 x, h1]

/-- Norm bound characterization in `C1UnitInterval`. -/
theorem norm_le_iff_c1UnitInterval {q : C1UnitInterval} {M : ℝ} (hM : 0 ≤ M) :
    ‖q‖ ≤ M ↔ (∀ x : Set.Icc (0 : ℝ) 1, |q.1.1 x| ≤ M) ∧
      ∀ x : Set.Icc (0 : ℝ) 1, |q.1.2 x| ≤ M := by
  change ‖(q : C(Set.Icc (0 : ℝ) 1, ℝ) × C(Set.Icc (0 : ℝ) 1, ℝ))‖ ≤ M ↔ _
  rw [Prod.norm_def, max_le_iff, ContinuousMap.norm_le _ hM,
    ContinuousMap.norm_le _ hM]
  simp [Real.norm_eq_abs]

/-- Boundedness characterization for subsets of `C1UnitInterval`. -/
theorem isBounded_c1UnitInterval_iff {S : Set C1UnitInterval} :
    Bornology.IsBounded S ↔
      (∃ M₀ : ℝ, ∀ q ∈ S, ∀ x : Set.Icc (0 : ℝ) 1, |q.1.1 x| ≤ M₀) ∧
        ∃ M₁ : ℝ, ∀ q ∈ S, ∀ x : Set.Icc (0 : ℝ) 1, |q.1.2 x| ≤ M₁ := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  constructor
  · rintro ⟨R, hR⟩
    let M : ℝ := max R 0
    have hM : 0 ≤ M := le_max_right R 0
    refine ⟨⟨M, fun q hq x ↦ ?_⟩, ⟨M, fun q hq x ↦ ?_⟩⟩
    · have hqR : ‖q‖ ≤ M := (mem_closedBall_zero_iff.mp (hR hq)).trans (le_max_left R 0)
      exact ((norm_le_iff_c1UnitInterval hM).mp hqR).1 x
    have hqR : ‖q‖ ≤ M := (mem_closedBall_zero_iff.mp (hR hq)).trans (le_max_left R 0)
    exact ((norm_le_iff_c1UnitInterval hM).mp hqR).2 x
  · rintro ⟨⟨M₀, hM₀⟩, ⟨M₁, hM₁⟩⟩
    let M : ℝ := max (max M₀ M₁) 0
    have hM : 0 ≤ M := le_max_right _ 0
    refine ⟨M, fun q hq ↦ ?_⟩
    exact mem_closedBall_zero_iff.mpr ((norm_le_iff_c1UnitInterval hM).mpr ⟨
      fun x ↦ (hM₀ q hq x).trans ((le_max_left M₀ M₁).trans (le_max_left _ 0)),
      fun x ↦ (hM₁ q hq x).trans ((le_max_right M₀ M₁).trans (le_max_left _ 0))⟩)

/-- Boundedness characterization in `C1UnitInterval` for a family of `C¹` functions
on `[0, 1]`. -/
theorem isBounded_range_toC1UnitInterval_iff {ι : Sort*} {u : ι → ℝ → ℝ}
    (hu : ∀ i, ContDiffOn ℝ 1 (u i) (Set.Icc 0 1)) :
    Bornology.IsBounded (Set.range fun i ↦ toC1UnitInterval (u i) (hu i)) ↔
      (∃ M₀ : ℝ, ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1, |u i x| ≤ M₀) ∧
        ∃ M₁ : ℝ, ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1,
          |derivWithin (u i) (Set.Icc 0 1) x| ≤ M₁ := by
  rw [isBounded_c1UnitInterval_iff]
  constructor
  · rintro ⟨⟨M₀, hM₀⟩, ⟨M₁, hM₁⟩⟩
    refine ⟨⟨M₀, fun i x hx ↦ ?_⟩, ⟨M₁, fun i x hx ↦ ?_⟩⟩
    · simpa [toC1UnitInterval_fst_apply] using hM₀ _ (mem_range_self i) ⟨x, hx⟩
    · simpa [toC1UnitInterval_snd_apply] using hM₁ _ (mem_range_self i) ⟨x, hx⟩
  · rintro ⟨⟨M₀, hM₀⟩, ⟨M₁, hM₁⟩⟩
    refine ⟨⟨M₀, ?_⟩, ⟨M₁, ?_⟩⟩
    · rintro q ⟨i, rfl⟩ x; exact hM₀ i x.1 x.2
    · rintro q ⟨i, rfl⟩ x; exact hM₁ i x.1 x.2

/-- Convergence characterization in `C1UnitInterval` via uniform convergence of values and
derivatives on `[0, 1]`. -/
theorem tendsto_c1UnitInterval_iff {ι : Type*} {l : Filter ι} {q : ι → C1UnitInterval}
    {q₀ : C1UnitInterval} :
    Tendsto q l (𝓝 q₀) ↔
      TendstoUniformly (fun i (x : Set.Icc (0 : ℝ) 1) ↦ (q i).1.1 x) (fun x ↦ q₀.1.1 x) l ∧
        TendstoUniformly (fun i (x : Set.Icc (0 : ℝ) 1) ↦ (q i).1.2 x)
          (fun x ↦ q₀.1.2 x) l := by
  rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff, Prod.tendsto_iff,
    ContinuousMap.tendsto_iff_tendstoUniformly, ContinuousMap.tendsto_iff_tendstoUniformly]
  rfl

/-- A family `toC1UnitInterval (u i) (hu i)` converges in `C1UnitInterval` to
`toC1UnitInterval u₀ hu₀` if and only if both `u i` and `derivWithin (u i) (Set.Icc 0 1)` converge
uniformly on `Set.Icc 0 1`. -/
theorem tendsto_toC1UnitInterval_iff {ι : Type*} {l : Filter ι} {u : ι → ℝ → ℝ}
    (hu : ∀ i, ContDiffOn ℝ 1 (u i) (Set.Icc 0 1)) {u₀ : ℝ → ℝ}
    (hu₀ : ContDiffOn ℝ 1 u₀ (Set.Icc 0 1)) :
    Tendsto (fun i ↦ toC1UnitInterval (u i) (hu i)) l (𝓝 (toC1UnitInterval u₀ hu₀)) ↔
      TendstoUniformlyOn u u₀ l (Set.Icc 0 1) ∧
        TendstoUniformlyOn (fun i ↦ derivWithin (u i) (Set.Icc 0 1))
          (derivWithin u₀ (Set.Icc 0 1)) l (Set.Icc 0 1) := by
  rw [tendsto_c1UnitInterval_iff, tendstoUniformlyOn_iff_tendstoUniformly_comp_coe,
    tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  simp only [toC1UnitInterval_fst_apply, toC1UnitInterval_snd_apply]
  rfl

instance instNontrivialC1UnitInterval : Nontrivial C1UnitInterval :=
  ⟨0, toC1UnitInterval (fun _ ↦ 1) contDiffOn_const, fun h ↦ by
    have h0 := congrArg (fun q : C1UnitInterval ↦ q.1.1 ⟨0, zero_mem_Icc01⟩) h
    simp only [ZeroMemClass.coe_zero, Prod.fst_zero, ContinuousMap.zero_apply,
      toC1UnitInterval_fst_apply] at h0
    norm_num at h0⟩

end C1Space

/-! ### 2. Piecewise Weight `a_h` and Dirichlet Green's Operator `𝒦` -/

section WeightAndGreen

/-- Piecewise constant Moore–Nehari weight `a_h` equal to `1` on `[0, (1 - h)/2] ∪ [(1 + h)/2, 1]`
and `0` on `((1 - h)/2, (1 + h)/2)`. -/
def mooreNehariWeight (h x : ℝ) : ℝ :=
  if x ∈ Set.Icc 0 ((1 - h) / 2) ∪ Set.Icc ((1 + h) / 2) 1 then 1 else 0

/-- Definitional unfolding of `mooreNehariWeight`. -/
theorem mooreNehariWeight_def (h x : ℝ) :
    mooreNehariWeight h x =
      if x ∈ Set.Icc 0 ((1 - h) / 2) ∪ Set.Icc ((1 + h) / 2) 1 then 1 else 0 := rfl

@[simp, grind =]
theorem mooreNehariWeight_of_mem_left {h x : ℝ} (hx : x ∈ Set.Icc 0 ((1 - h) / 2)) :
    mooreNehariWeight h x = 1 := by simp [mooreNehariWeight_def, hx]

@[simp, grind =]
theorem mooreNehariWeight_of_mem_right {h x : ℝ} (hx : x ∈ Set.Icc ((1 + h) / 2) 1) :
    mooreNehariWeight h x = 1 := by simp [mooreNehariWeight_def, hx]

@[simp, grind =]
theorem mooreNehariWeight_of_mem_mid {h x : ℝ} (hx : x ∈ Set.Ioo ((1 - h) / 2) ((1 + h) / 2)) :
    mooreNehariWeight h x = 0 := by
  simp [mooreNehariWeight_def, not_le.mpr hx.1, not_le.mpr hx.2]

/-- Reflection symmetry `a_h(1 - x) = a_h(x)` of the Moore–Nehari weight. -/
@[simp, grind =]
theorem mooreNehariWeight_one_sub (h x : ℝ) :
    mooreNehariWeight h (1 - x) = mooreNehariWeight h x := by
  simp only [mooreNehariWeight_def, mem_union, mem_Icc]
  have hiff : (0 ≤ 1 - x ∧ 1 - x ≤ (1 - h) / 2) ∨ ((1 + h) / 2 ≤ 1 - x ∧ 1 - x ≤ 1) ↔
      (0 ≤ x ∧ x ≤ (1 - h) / 2) ∨ ((1 + h) / 2 ≤ x ∧ x ≤ 1) := by
    constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
  rw [if_congr hiff rfl rfl]

/-- Nonnegativity of `mooreNehariWeight`. -/
theorem mooreNehariWeight_nonneg (h x : ℝ) : 0 ≤ mooreNehariWeight h x := by
  rw [mooreNehariWeight_def]; split_ifs <;> norm_num

/-- Upper bound `mooreNehariWeight h x ≤ 1`. -/
theorem mooreNehariWeight_le_one (h x : ℝ) : mooreNehariWeight h x ≤ 1 := by
  rw [mooreNehariWeight_def]; split_ifs <;> norm_num

/-- Absolute value bound `|mooreNehariWeight h x| ≤ 1`. -/
theorem abs_mooreNehariWeight_le_one (h x : ℝ) : |mooreNehariWeight h x| ≤ 1 := by
  rw [abs_of_nonneg (mooreNehariWeight_nonneg h x)]; exact mooreNehariWeight_le_one h x

/-- `mooreNehariWeight h` is measurable on `ℝ`. -/
theorem measurable_mooreNehariWeight (h : ℝ) : Measurable (mooreNehariWeight h) :=
  Measurable.ite (measurableSet_Icc.union measurableSet_Icc) measurable_const measurable_const

/-- `mooreNehariWeight h` is interval integrable on `[a, b]` for all `a, b : ℝ`. -/
theorem intervalIntegrable_mooreNehariWeight (h a b : ℝ) :
    IntervalIntegrable (mooreNehariWeight h) volume a b := by
  refine IntervalIntegrable.mono_fun (intervalIntegrable_const (c := (1 : ℝ)))
    (measurable_mooreNehariWeight h).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  simpa [Real.norm_eq_abs] using abs_mooreNehariWeight_le_one h x

/-- Interval integrability of `a_h(y) * g(y)` on `[0, 1]` whenever `g` is interval integrable. -/
lemma intervalIntegrable_mooreNehariWeight_mul {h : ℝ} {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 1) :
    IntervalIntegrable (fun y ↦ mooreNehariWeight h y * g y) volume 0 1 := by
  refine IntervalIntegrable.mono_fun hg
    ((measurable_mooreNehariWeight h).aestronglyMeasurable.mul
      (by simpa [uIoc_of_le zero_le_one] using hg.aestronglyMeasurable))
    (Eventually.of_forall fun y ↦ ?_)
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mooreNehariWeight_nonneg h y)]
  exact mul_le_of_le_one_left (abs_nonneg _) (mooreNehariWeight_le_one h y)

/-- For `h ∈ [0, 1]`, the total integral `∫₀¹ a_h(x) dx = 1 - h`. -/
theorem integral_mooreNehariWeight {h : ℝ} (hh : h ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x in (0 : ℝ)..1, mooreNehariWeight h x = 1 - h := by
  have ha : 0 ≤ (1 - h) / 2 := by linarith [hh.2]
  have hab : (1 - h) / 2 ≤ (1 + h) / 2 := by linarith [hh.1]
  have hb : (1 + h) / 2 ≤ 1 := by linarith [hh.2]
  have hi := intervalIntegrable_mooreNehariWeight h
  have h1 : ∫ x in (0 : ℝ)..((1 - h) / 2), mooreNehariWeight h x = (1 - h) / 2 := by
    have hc : EqOn (mooreNehariWeight h) (fun _ ↦ 1) (uIcc 0 ((1 - h) / 2)) := fun x hx ↦ by
      rw [uIcc_of_le ha] at hx; exact mooreNehariWeight_of_mem_left hx
    rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      mul_one]
  have h2 : ∫ x in ((1 - h) / 2)..((1 + h) / 2), mooreNehariWeight h x = 0 := by
    have hc : EqOn (mooreNehariWeight h) (fun _ ↦ 0) (Ioo ((1 - h) / 2) ((1 + h) / 2)) :=
      fun _ hx ↦ mooreNehariWeight_of_mem_mid hx
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo hc, integral_zero]
  have h3 : ∫ x in ((1 + h) / 2)..1, mooreNehariWeight h x = (1 - h) / 2 := by
    have hc : EqOn (mooreNehariWeight h) (fun _ ↦ 1) (uIcc ((1 + h) / 2) 1) := fun x hx ↦ by
      rw [uIcc_of_le hb] at hx; exact mooreNehariWeight_of_mem_right hx
    rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((1 - h) / 2)) (hi ((1 - h) / 2) 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hi ((1 - h) / 2) ((1 + h) / 2))
      (hi ((1 + h) / 2) 1), h1, h2, h3]
  ring

/-- For `h ∈ [0, 1]` and `g` interval integrable with `|g y| ≤ M` on `[0, 1]`,
`∫₀¹ a_h(y) * |g y| dy ≤ (1 - h) * M`. -/
theorem integral_mooreNehariWeight_mul_abs_le {h M : ℝ} (hh : h ∈ Set.Icc (0 : ℝ) 1)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1) (hM : ∀ y ∈ Set.Icc (0 : ℝ) 1, |g y| ≤ M) :
    ∫ y in (0 : ℝ)..1, mooreNehariWeight h y * |g y| ≤ (1 - h) * M := by
  have hint1 : IntervalIntegrable (fun y ↦ mooreNehariWeight h y * |g y|) volume 0 1 := by
    refine IntervalIntegrable.mono_fun (hg.abs.const_mul 1) ?_ ?_
    · exact (measurable_mooreNehariWeight h).aestronglyMeasurable.mul
        (by simpa [uIoc_of_le zero_le_one] using hg.abs.aestronglyMeasurable)
    · filter_upwards with y
      simp only [Real.norm_eq_abs, abs_mul, abs_abs, one_mul,
        abs_of_nonneg (mooreNehariWeight_nonneg h y)]
      exact mul_le_of_le_one_left (abs_nonneg _) (mooreNehariWeight_le_one h y)
  have hint2 : IntervalIntegrable (fun y ↦ mooreNehariWeight h y * M) volume 0 1 :=
    (intervalIntegrable_mooreNehariWeight h 0 1).mul_const M
  calc ∫ y in (0 : ℝ)..1, mooreNehariWeight h y * |g y|
      ≤ ∫ y in (0 : ℝ)..1, mooreNehariWeight h y * M :=
        intervalIntegral.integral_mono_on zero_le_one hint1 hint2 fun y hy ↦
          mul_le_mul_of_nonneg_left (hM y hy) (mooreNehariWeight_nonneg h y)
    _ = (∫ y in (0 : ℝ)..1, mooreNehariWeight h y) * M := intervalIntegral.integral_mul_const _ _
    _ = (1 - h) * M := by rw [integral_mooreNehariWeight hh]

/-- Explicit 1D Dirichlet Green's operator on `[0, 1]`, matching `(3.3)`:
`𝒦 f(x) = ∫₀ˣ (y - x) f(y) dy - x ∫₀¹ (y - 1) f(y) dy`. -/
def dirichletGreen01 (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ y in (0 : ℝ)..x, (y - x) * f y) - x * ∫ y in (0 : ℝ)..1, (y - 1) * f y

/-- Definitional formula for `dirichletGreen01`. -/
theorem dirichletGreen01_def (f : ℝ → ℝ) (x : ℝ) :
    dirichletGreen01 f x =
      (∫ y in (0 : ℝ)..x, (y - x) * f y) - x * ∫ y in (0 : ℝ)..1, (y - 1) * f y := rfl

@[simp, grind =]
theorem dirichletGreen01_zero_arg (x : ℝ) : dirichletGreen01 (fun _ ↦ 0) x = 0 := by
  simp [dirichletGreen01_def]

@[simp, grind =]
theorem dirichletGreen01_at_zero (f : ℝ → ℝ) : dirichletGreen01 f 0 = 0 := by
  simp [dirichletGreen01_def]

@[simp, grind =]
theorem dirichletGreen01_at_one (f : ℝ → ℝ) : dirichletGreen01 f 1 = 0 := by
  simp [dirichletGreen01_def]

/-- Scalar homogeneity of `dirichletGreen01`. -/
@[simp]
theorem dirichletGreen01_smul (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    dirichletGreen01 (fun y ↦ c * f y) x = c * dirichletGreen01 f x := by
  simp only [dirichletGreen01_def, mul_sub]
  have h1 : (fun y ↦ (y - x) * (c * f y)) = fun y ↦ c * ((y - x) * f y) := funext fun _ ↦ by ring
  have h2 : (fun y ↦ (y - 1) * (c * f y)) = fun y ↦ c * ((y - 1) * f y) := funext fun _ ↦ by ring
  rw [h1, h2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

lemma intervalIntegrable_mul_sub_const {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (c a b : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun y ↦ (y - c) * f y) volume a b := by
  have hmono : IntervalIntegrable f volume a b :=
    hf.mono_set (uIcc_subset_Icc (by simpa using ha) (by simpa using hb))
  exact hmono.continuousOn_mul (continuous_id.sub continuous_const).continuousOn

/-- Additivity of `dirichletGreen01` for interval-integrable functions on `[0, 1]`. -/
theorem dirichletGreen01_add {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    dirichletGreen01 (fun y ↦ f y + g y) x = dirichletGreen01 f x + dirichletGreen01 g x := by
  have hx1 : IntervalIntegrable (fun y ↦ (y - x) * f y) volume 0 x :=
    intervalIntegrable_mul_sub_const hf x 0 x zero_mem_Icc01 hx
  have hx2 : IntervalIntegrable (fun y ↦ (y - x) * g y) volume 0 x :=
    intervalIntegrable_mul_sub_const hg x 0 x zero_mem_Icc01 hx
  have h11 : IntervalIntegrable (fun y ↦ (y - 1) * f y) volume 0 1 :=
    intervalIntegrable_mul_sub_const hf 1 0 1 zero_mem_Icc01 ⟨zero_le_one, le_rfl⟩
  have h12 : IntervalIntegrable (fun y ↦ (y - 1) * g y) volume 0 1 :=
    intervalIntegrable_mul_sub_const hg 1 0 1 zero_mem_Icc01 ⟨zero_le_one, le_rfl⟩
  have ha : (fun y ↦ (y - x) * (f y + g y)) = fun y ↦ (y - x) * f y + (y - x) * g y :=
    funext fun _ ↦ by ring
  have hb : (fun y ↦ (y - 1) * (f y + g y)) = fun y ↦ (y - 1) * f y + (y - 1) * g y :=
    funext fun _ ↦ by ring
  rw [dirichletGreen01_def, dirichletGreen01_def, dirichletGreen01_def,
    intervalIntegral.integral_congr (fun y _ ↦ congrFun ha y),
    intervalIntegral.integral_congr (fun y _ ↦ congrFun hb y),
    intervalIntegral.integral_add hx1 hx2, intervalIntegral.integral_add h11 h12]
  ring

/-- Subtractivity of `dirichletGreen01` for interval-integrable functions on `[0, 1]`. -/
theorem dirichletGreen01_sub {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    dirichletGreen01 (fun y ↦ f y - g y) x = dirichletGreen01 f x - dirichletGreen01 g x := by
  have heq : (fun y ↦ f y - g y) = fun y ↦ f y + (-1) * g y := funext fun _ ↦ by ring
  rw [heq, dirichletGreen01_add hf (hg.const_mul (-1)) hx, dirichletGreen01_smul]
  ring

/-- Green-kernel decomposition on `[0, 1]`:
`𝒦 f(x) = ∫₀ˣ y(1 - x) f(y) dy + ∫ₓ¹ x(1 - y) f(y) dy`. -/
theorem dirichletGreen01_eq_kernel_sum {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    dirichletGreen01 f x =
      (∫ y in (0 : ℝ)..x, y * (1 - x) * f y) + ∫ y in x..1, x * (1 - y) * f y := by
  have h01 : IntervalIntegrable (fun y ↦ (y - 1) * f y) volume 0 1 :=
    intervalIntegrable_mul_sub_const hf 1 0 1 zero_mem_Icc01 ⟨zero_le_one, le_rfl⟩
  have h0x : IntervalIntegrable (fun y ↦ (y - 1) * f y) volume 0 x :=
    h01.mono_set (uIcc_subset_Icc (by simp) (by simpa using hx))
  have hx1 : IntervalIntegrable (fun y ↦ (y - 1) * f y) volume x 1 :=
    h01.mono_set (uIcc_subset_Icc (by simpa using hx) (by simp))
  have hf0x : IntervalIntegrable (fun y ↦ y * f y) volume 0 x := by
    simpa using intervalIntegrable_mul_sub_const hf 0 0 x zero_mem_Icc01 hx
  have hfx : IntervalIntegrable (fun y ↦ x * f y) volume 0 x :=
    (hf.mono_set (uIcc_subset_Icc (by simp) (by simpa using hx))).const_mul x
  have hsplit : ∫ y in (0 : ℝ)..1, (y - 1) * f y =
      (∫ y in (0 : ℝ)..x, (y - 1) * f y) + ∫ y in x..1, (y - 1) * f y :=
    (intervalIntegral.integral_add_adjacent_intervals h0x hx1).symm
  have hL : (∫ y in (0 : ℝ)..x, (y - x) * f y) - x * ∫ y in (0 : ℝ)..x, (y - 1) * f y =
      ∫ y in (0 : ℝ)..x, y * (1 - x) * f y := by
    have heq1 : (fun y ↦ (y - x) * f y) = fun y ↦ y * f y - x * f y := funext fun _ ↦ by ring
    have heq2 : (fun y ↦ (y - 1) * f y) = fun y ↦ y * f y - f y := funext fun _ ↦ by ring
    have heq3 : (fun y ↦ y * (1 - x) * f y) = fun y ↦ (1 - x) * (y * f y) := funext fun _ ↦ by ring
    have hfx' : IntervalIntegrable f volume 0 x :=
      hf.mono_set (uIcc_subset_Icc (by simp) (by simpa using hx))
    rw [heq1, heq2, heq3, intervalIntegral.integral_sub hf0x hfx,
      intervalIntegral.integral_sub hf0x hfx', intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    ring
  have hR : -(x * ∫ y in x..1, (y - 1) * f y) = ∫ y in x..1, x * (1 - y) * f y := by
    have heq : (fun y ↦ x * (1 - y) * f y) = fun y ↦ (-x) * ((y - 1) * f y) :=
      funext fun _ ↦ by ring
    rw [heq, intervalIntegral.integral_const_mul]
    ring
  rw [dirichletGreen01_def, hsplit]
  linarith

/-- If `f ≥ 0` on `[0, 1]`, then `dirichletGreen01 f x ≥ 0` for all `x ∈ [0, 1]`. -/
theorem dirichletGreen01_nonneg {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hnn : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f y) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ dirichletGreen01 f x := by
  rw [dirichletGreen01_eq_kernel_sum hf hx]
  refine add_nonneg (intervalIntegral.integral_nonneg hx.1 fun y hy ↦ ?_)
    (intervalIntegral.integral_nonneg hx.2 fun y hy ↦ ?_)
  · exact mul_nonneg (mul_nonneg hy.1 (sub_nonneg.mpr hx.2))
      (hnn y ⟨hy.1, hy.2.trans hx.2⟩)
  · exact mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hy.2))
      (hnn y ⟨hx.1.trans hy.1, hy.2⟩)

/-- Pointwise bound `|dirichletGreen01 f x| ≤ ∫₀¹ |f y| dy` for `x ∈ [0, 1]`. -/
theorem abs_dirichletGreen01_le_integral_abs {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |dirichletGreen01 f x| ≤ ∫ y in (0 : ℝ)..1, |f y| := by
  rw [dirichletGreen01_eq_kernel_sum hf hx]
  have h0x_sub : uIcc 0 x ⊆ uIcc 0 1 := uIcc_subset_Icc (by simp) (by simpa using hx)
  have hx1_sub : uIcc x 1 ⊆ uIcc 0 1 := uIcc_subset_Icc (by simpa using hx) (by simp)
  have h1_int : IntervalIntegrable (fun y ↦ y * (1 - x) * f y) volume 0 x :=
    (hf.mono_set h0x_sub).continuousOn_mul (continuous_id.mul continuous_const).continuousOn
  have h2_int : IntervalIntegrable (fun y ↦ x * (1 - y) * f y) volume x 1 :=
    (hf.mono_set hx1_sub).continuousOn_mul
      (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn
  have h1_abs : |∫ y in (0 : ℝ)..x, y * (1 - x) * f y| ≤ ∫ y in (0 : ℝ)..x, |f y| := by
    calc |∫ y in (0 : ℝ)..x, y * (1 - x) * f y|
        ≤ ∫ y in (0 : ℝ)..x, |y * (1 - x) * f y| :=
          intervalIntegral.norm_integral_le_integral_norm (E := ℝ) hx.1
      _ ≤ ∫ y in (0 : ℝ)..x, |f y| := by
          refine intervalIntegral.integral_mono_on hx.1 h1_int.abs (hf.abs.mono_set h0x_sub)
            fun y hy ↦ ?_
          rw [abs_mul, abs_of_nonneg (mul_nonneg hy.1 (sub_nonneg.mpr hx.2))]
          have hle1 : y * (1 - x) ≤ 1 := by
            have hy1 : y ≤ 1 := hy.2.trans hx.2
            have h1x : 1 - x ≤ 1 := by linarith [hx.1]
            nlinarith [hy.1, sub_nonneg.mpr hx.2]
          exact mul_le_of_le_one_left (abs_nonneg _) hle1
  have h2_abs : |∫ y in x..1, x * (1 - y) * f y| ≤ ∫ y in x..1, |f y| := by
    calc |∫ y in x..1, x * (1 - y) * f y|
        ≤ ∫ y in x..1, |x * (1 - y) * f y| :=
          intervalIntegral.norm_integral_le_integral_norm (E := ℝ) hx.2
      _ ≤ ∫ y in x..1, |f y| := by
          refine intervalIntegral.integral_mono_on hx.2 h2_int.abs (hf.abs.mono_set hx1_sub)
            fun y hy ↦ ?_
          rw [abs_mul, abs_of_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hy.2))]
          have hle1 : x * (1 - y) ≤ 1 := by
            have h1y : 1 - y ≤ 1 := by linarith [hx.1, hy.1]
            nlinarith [hx.1, hx.2, sub_nonneg.mpr hy.2]
          exact mul_le_of_le_one_left (abs_nonneg _) hle1
  calc |((∫ y in (0 : ℝ)..x, y * (1 - x) * f y) + ∫ y in x..1, x * (1 - y) * f y)|
      ≤ |∫ y in (0 : ℝ)..x, y * (1 - x) * f y| + |∫ y in x..1, x * (1 - y) * f y| := abs_add_le _ _
    _ ≤ (∫ y in (0 : ℝ)..x, |f y|) + ∫ y in x..1, |f y| := add_le_add h1_abs h2_abs
    _ = ∫ y in (0 : ℝ)..1, |f y| :=
        intervalIntegral.integral_add_adjacent_intervals
          (hf.abs.mono_set h0x_sub) (hf.abs.mono_set hx1_sub)

/-- Explicit derivative identity on `[0, 1]` for `dirichletGreen01`:
`d/dx (𝒦 f)(x) = -(∫₀ˣ f(y) dy) - ∫₀¹ (y - 1) f(y) dy`. -/
theorem hasDerivWithinAt_dirichletGreen01 {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (dirichletGreen01 f)
      (-(∫ y in (0 : ℝ)..x, f y) - ∫ y in (0 : ℝ)..1, (y - 1) * f y) (Set.Icc 0 1) x := by
  let I : ℝ → ℝ := fun z ↦ ∫ y in (0 : ℝ)..z, y * f y
  let P : ℝ → ℝ := fun z ↦ ∫ y in (0 : ℝ)..z, f y
  let c : ℝ := ∫ y in (0 : ℝ)..1, (y - 1) * f y
  have hI_cont : ContinuousOn I (Set.Icc 0 1) := by
    have hI_int : IntervalIntegrable (fun y ↦ y * f y) volume 0 1 := by
      simpa using intervalIntegrable_mul_sub_const hf 0 0 1 zero_mem_Icc01
        ⟨zero_le_one, le_rfl⟩
    have h := intervalIntegral.continuousOn_primitive_interval' hI_int
      (by simp : (0 : ℝ) ∈ uIcc 0 1)
    simpa [I] using h
  have hP_cont : ContinuousOn P (Set.Icc 0 1) := by
    simpa [P] using intervalIntegral.continuousOn_primitive_interval' hf
      (by simp : (0 : ℝ) ∈ uIcc 0 1)
  have hG_eq : EqOn (dirichletGreen01 f) (fun z ↦ I z - z * P z - z * c) (Set.Icc 0 1) := by
    intro z hz
    have h0z_y : IntervalIntegrable (fun y ↦ y * f y) volume 0 z := by
      simpa using intervalIntegrable_mul_sub_const hf 0 0 z zero_mem_Icc01 hz
    have h0z_f : IntervalIntegrable f volume 0 z :=
      hf.mono_set (uIcc_subset_Icc (by simp) (by simpa using hz))
    have hsub : (fun y ↦ (y - z) * f y) = fun y ↦ y * f y - z * f y := funext fun _ ↦ by ring
    rw [dirichletGreen01_def, hsub, intervalIntegral.integral_sub h0z_y (h0z_f.const_mul z),
      intervalIntegral.integral_const_mul]
  have hG_cont : ContinuousOn (dirichletGreen01 f) (Set.Icc 0 1) := by
    refine ContinuousOn.congr ?_ hG_eq
    exact (hI_cont.sub (continuousOn_id.mul hP_cont)).sub (continuousOn_id.mul continuousOn_const)
  have hD_cont : ContinuousOn (fun z ↦ -P z - c) (Set.Icc 0 1) :=
    hP_cont.neg.sub continuousOn_const
  have h_int_d : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      dirichletGreen01 f z = ∫ r in (0 : ℝ)..z, (-P r - c) := fun z hz ↦ by
    have h0z_sub : uIcc 0 z ⊆ uIcc 0 1 := uIcc_subset_Icc (by simp) (by simpa using hz)
    have hPi : IntervalIntegrable P volume 0 z :=
      (hP_cont.mono (uIcc_of_le hz.1 ▸ Icc_subset_Icc_right hz.2)).intervalIntegrable
    have hci : IntervalIntegrable (fun _ : ℝ ↦ c) volume 0 z := intervalIntegrable_const
    have h_id_P := TauCeti.intervalIntegral.integral_deriv_smul_primitive_eq_sub_of_le
      (φ := fun r : ℝ ↦ r) hz.1 contDiff_id (hf.mono_set h0z_sub)
    simp only [deriv_id'', smul_eq_mul, one_mul] at h_id_P
    have h_eq_P : (∫ r in (0 : ℝ)..z, (-P r - c)) = -(∫ r in (0 : ℝ)..z, P r) - z * c := by
      have hsub := intervalIntegral.integral_sub (a := (0 : ℝ)) (b := z) (f := fun r ↦ -P r)
        (g := fun _ ↦ c) hPi.neg hci
      have hneg := intervalIntegral.integral_neg (a := (0 : ℝ)) (b := z) (f := P) (μ := volume)
      have hconst : ∫ (_ : ℝ) in (0 : ℝ)..z, c = z * c := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      rw [hsub, hneg, hconst]
    rw [h_eq_P, h_id_P, hG_eq hz]
    change I z - z * P z - z * c = -(z * P z - I z) - z * c
    ring
  have hd_ioo : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (dirichletGreen01 f) (-P z - c) z := by
    intro z hz
    obtain ⟨g, hg, hgeq⟩ := ContinuousOn.exists_continuous_eqOn_Icc hD_cont
    have hgw := (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 z)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt)
    rw [hgeq (Ioo_subset_Icc_self hz)] at hgw
    have hprim : HasDerivAt (fun w ↦ ∫ r in (0 : ℝ)..w, (-P r - c)) (-P z - c) z :=
      hgw.congr_of_eventuallyEq (Eventually.mono (Icc_mem_nhds hz.1 hz.2) fun w hw ↦
        intervalIntegral.integral_congr
          (hgeq.symm.mono (uIcc_of_le hw.1 ▸ Icc_subset_Icc_right hw.2)))
    exact hprim.congr_of_eventuallyEq (Eventually.mono (Icc_mem_nhds hz.1 hz.2) fun w hw ↦
      h_int_d w hw)
  exact TauCeti.hasDerivWithinAt_Icc_of_continuousOn hG_cont hD_cont hd_ioo hx

/-- `dirichletGreen01 f` is `C¹` on `[0, 1]` whenever `f` is interval integrable on `[0, 1]`. -/
theorem contDiffOn_one_dirichletGreen01 {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    ContDiffOn ℝ 1 (dirichletGreen01 f) (Set.Icc 0 1) := by
  have hud := uniqueDiffOn_Icc zero_lt_one
  have hP_cont : ContinuousOn (fun x ↦ ∫ y in (0 : ℝ)..x, f y) (Set.Icc 0 1) := by
    simpa using intervalIntegral.continuousOn_primitive_interval' hf (by simp)
  have hD_cont : ContinuousOn
      (fun x ↦ -(∫ y in (0 : ℝ)..x, f y) - ∫ y in (0 : ℝ)..1, (y - 1) * f y) (Set.Icc 0 1) :=
    hP_cont.neg.sub continuousOn_const
  refine (contDiffOn_one_iff_derivWithin hud).mpr ⟨fun x hx ↦
    (hasDerivWithinAt_dirichletGreen01 hf hx).differentiableWithinAt,
    hD_cont.congr fun x hx ↦ (hasDerivWithinAt_dirichletGreen01 hf hx).derivWithin (hud x hx)⟩

/-- Exact formula for `derivWithin (dirichletGreen01 f) (Set.Icc 0 1) x` for `x ∈ [0, 1]`. -/
theorem derivWithin_dirichletGreen01 {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    derivWithin (dirichletGreen01 f) (Set.Icc 0 1) x =
      -(∫ y in (0 : ℝ)..x, f y) - ∫ y in (0 : ℝ)..1, (y - 1) * f y :=
  (hasDerivWithinAt_dirichletGreen01 hf hx).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)

/-- Pointwise bound on the derivative of `dirichletGreen01 f` on `[0, 1]`:
`|derivWithin (dirichletGreen01 f) (Set.Icc 0 1) x| ≤ 2 * ∫₀¹ |f y| dy`. -/
theorem abs_derivWithin_dirichletGreen01_le_two_mul_integral_abs {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |derivWithin (dirichletGreen01 f) (Set.Icc 0 1) x| ≤ 2 * ∫ y in (0 : ℝ)..1, |f y| := by
  rw [derivWithin_dirichletGreen01 hf hx]
  have h0x_sub : uIcc 0 x ⊆ uIcc 0 1 := uIcc_subset_Icc (by simp) (by simpa using hx)
  have hx1_sub : uIcc x 1 ⊆ uIcc 0 1 := uIcc_subset_Icc (by simpa using hx) (by simp)
  have h1 : |∫ y in (0 : ℝ)..x, f y| ≤ ∫ y in (0 : ℝ)..1, |f y| := by
    calc |∫ y in (0 : ℝ)..x, f y|
        ≤ ∫ y in (0 : ℝ)..x, |f y| :=
          intervalIntegral.norm_integral_le_integral_norm (E := ℝ) hx.1
      _ ≤ ∫ y in (0 : ℝ)..1, |f y| := by
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (hf.abs.mono_set h0x_sub) (hf.abs.mono_set hx1_sub)]
          exact le_add_of_nonneg_right
            (intervalIntegral.integral_nonneg hx.2 fun _ _ ↦ abs_nonneg _)
  have h2 : |∫ y in (0 : ℝ)..1, (y - 1) * f y| ≤ ∫ y in (0 : ℝ)..1, |f y| := by
    have hmul : IntervalIntegrable (fun y ↦ (y - 1) * f y) volume 0 1 :=
      intervalIntegrable_mul_sub_const hf 1 0 1 zero_mem_Icc01 ⟨zero_le_one, le_rfl⟩
    calc |∫ y in (0 : ℝ)..1, (y - 1) * f y|
        ≤ ∫ y in (0 : ℝ)..1, |(y - 1) * f y| :=
          intervalIntegral.norm_integral_le_integral_norm (E := ℝ) zero_le_one
      _ ≤ ∫ y in (0 : ℝ)..1, |f y| := by
          refine intervalIntegral.integral_mono_on zero_le_one hmul.abs hf.abs fun y hy ↦ ?_
          rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hy.2), neg_sub]
          exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [hy.1])
  calc |-(∫ y in (0 : ℝ)..x, f y) - ∫ y in (0 : ℝ)..1, (y - 1) * f y|
      ≤ |-(∫ y in (0 : ℝ)..x, f y)| + |∫ y in (0 : ℝ)..1, (y - 1) * f y| := abs_sub _ _
    _ = |∫ y in (0 : ℝ)..x, f y| + |∫ y in (0 : ℝ)..1, (y - 1) * f y| := by rw [abs_neg]
    _ ≤ (∫ y in (0 : ℝ)..1, |f y|) + ∫ y in (0 : ℝ)..1, |f y| := add_le_add h1 h2
    _ = 2 * ∫ y in (0 : ℝ)..1, |f y| := by ring

/-- Pointwise bound `|dirichletGreen01 f x| ≤ M` when `|f y| ≤ M` on `[0, 1]`. -/
theorem abs_dirichletGreen01_le {f : ℝ → ℝ} {M : ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hM : ∀ y ∈ Set.Icc (0 : ℝ) 1, |f y| ≤ M) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |dirichletGreen01 f x| ≤ M := by
  calc |dirichletGreen01 f x|
      ≤ ∫ y in (0 : ℝ)..1, |f y| := abs_dirichletGreen01_le_integral_abs hf hx
    _ ≤ ∫ _ in (0 : ℝ)..1, M :=
        intervalIntegral.integral_mono_on zero_le_one hf.abs intervalIntegrable_const hM
    _ = M := by simp

/-- Pointwise derivative bound `|derivWithin (dirichletGreen01 f) (Set.Icc 0 1) x| ≤ 2 * M`
when `|f y| ≤ M` on `[0, 1]`. -/
theorem abs_derivWithin_dirichletGreen01_le {f : ℝ → ℝ} {M : ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hM : ∀ y ∈ Set.Icc (0 : ℝ) 1, |f y| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |derivWithin (dirichletGreen01 f) (Set.Icc 0 1) x| ≤ 2 * M := by
  calc |derivWithin (dirichletGreen01 f) (Set.Icc 0 1) x|
      ≤ 2 * ∫ y in (0 : ℝ)..1, |f y| :=
        abs_derivWithin_dirichletGreen01_le_two_mul_integral_abs hf hx
    _ ≤ 2 * ∫ _ in (0 : ℝ)..1, M := mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_on zero_le_one hf.abs intervalIntegrable_const hM)
        (by norm_num)
    _ = 2 * M := by simp

/-- `M`-Lipschitz estimate for `derivWithin (dirichletGreen01 f) (Set.Icc 0 1)` on `[0, 1]`. -/
theorem abs_derivWithin_dirichletGreen01_sub_le {f : ℝ → ℝ} {M : ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hM : ∀ y ∈ Set.Icc (0 : ℝ) 1, |f y| ≤ M)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1) (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1) :
    |derivWithin (dirichletGreen01 f) (Set.Icc 0 1) x₁ -
        derivWithin (dirichletGreen01 f) (Set.Icc 0 1) x₂| ≤ M * |x₁ - x₂| := by
  rw [derivWithin_dirichletGreen01 hf hx₁, derivWithin_dirichletGreen01 hf hx₂]
  have hsub : (-(∫ y in (0 : ℝ)..x₁, f y) - ∫ y in (0 : ℝ)..1, (y - 1) * f y) -
      (-(∫ y in (0 : ℝ)..x₂, f y) - ∫ y in (0 : ℝ)..1, (y - 1) * f y) =
      ∫ y in x₁..x₂, f y := by
    have h01 : IntervalIntegrable f volume 0 x₁ :=
      hf.mono_set (uIcc_subset_Icc (by simp) (by simpa using hx₁))
    have h12 : IntervalIntegrable f volume x₁ x₂ :=
      hf.mono_set (uIcc_subset_Icc (by simpa using hx₁) (by simpa using hx₂))
    have hsum := intervalIntegral.integral_add_adjacent_intervals h01 h12
    have h02' : ∫ y in (0 : ℝ)..x₂, f y = (∫ y in (0 : ℝ)..x₁, f y) + ∫ y in x₁..x₂, f y :=
      hsum.symm
    linarith [h02']
  rw [hsub]
  suffices hle_case : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, a ≤ b →
      |∫ y in a..b, f y| ≤ M * |a - b| by
    rcases le_total x₁ x₂ with hle | hle
    · exact hle_case x₁ hx₁ x₂ hx₂ hle
    · rw [intervalIntegral.integral_symm, abs_neg, abs_sub_comm x₁ x₂]
      exact hle_case x₂ hx₂ x₁ hx₁ hle
  intro a ha b hb hab
  calc |∫ y in a..b, f y|
      ≤ ∫ y in a..b, |f y| := intervalIntegral.norm_integral_le_integral_norm (E := ℝ) hab
    _ ≤ ∫ _ in a..b, M :=
        intervalIntegral.integral_mono_on hab
          (hf.abs.mono_set (uIcc_subset_Icc (by simpa using ha) (by simpa using hb)))
          intervalIntegrable_const fun y hy ↦ hM y ⟨ha.1.trans hy.1, hy.2.trans hb.2⟩
    _ = M * |a - b| := by
        rw [intervalIntegral.integral_const, smul_eq_mul, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr hab), mul_comm]

/-- Nonlinear vanishing bound as `h → 1⁻` in `C⁰`:
`|dirichletGreen01 (fun y ↦ mooreNehariWeight h y * g y) x| ≤ (1 - h) * M`. -/
theorem abs_dirichletGreen01_mooreNehariWeight_mul_le {h M : ℝ} (hh : h ∈ Set.Icc (0 : ℝ) 1)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1) (hM : ∀ y ∈ Set.Icc (0 : ℝ) 1, |g y| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |dirichletGreen01 (fun y ↦ mooreNehariWeight h y * g y) x| ≤ (1 - h) * M := by
  have hint := intervalIntegrable_mooreNehariWeight_mul (h := h) hg
  calc |dirichletGreen01 (fun y ↦ mooreNehariWeight h y * g y) x|
      ≤ ∫ y in (0 : ℝ)..1, |mooreNehariWeight h y * g y| :=
        abs_dirichletGreen01_le_integral_abs hint hx
    _ = ∫ y in (0 : ℝ)..1, mooreNehariWeight h y * |g y| :=
        intervalIntegral.integral_congr fun y _ ↦ by
          rw [abs_mul, abs_of_nonneg (mooreNehariWeight_nonneg h y)]
    _ ≤ (1 - h) * M := integral_mooreNehariWeight_mul_abs_le hh hg hM

/-- Nonlinear vanishing bound as `h → 1⁻` in `C¹`:
`|derivWithin (dirichletGreen01 (fun y ↦ mooreNehariWeight h y * g y)) (Set.Icc 0 1) x|`
is bounded by `2 * (1 - h) * M`. -/
theorem abs_derivWithin_dirichletGreen01_mooreNehariWeight_mul_le {h M : ℝ}
    (hh : h ∈ Set.Icc (0 : ℝ) 1) {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1)
    (hM : ∀ y ∈ Set.Icc (0 : ℝ) 1, |g y| ≤ M) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |derivWithin (dirichletGreen01 (fun y ↦ mooreNehariWeight h y * g y)) (Set.Icc 0 1) x| ≤
      2 * (1 - h) * M := by
  have hint := intervalIntegrable_mooreNehariWeight_mul (h := h) hg
  calc |derivWithin (dirichletGreen01 (fun y ↦ mooreNehariWeight h y * g y)) (Set.Icc 0 1) x|
      ≤ 2 * ∫ y in (0 : ℝ)..1, |mooreNehariWeight h y * g y| :=
        abs_derivWithin_dirichletGreen01_le_two_mul_integral_abs hint hx
    _ = 2 * ∫ y in (0 : ℝ)..1, mooreNehariWeight h y * |g y| := by
        congr 1; exact intervalIntegral.integral_congr fun y _ ↦ by
          rw [abs_mul, abs_of_nonneg (mooreNehariWeight_nonneg h y)]
    _ ≤ 2 * ((1 - h) * M) :=
        mul_le_mul_of_nonneg_left (integral_mooreNehariWeight_mul_abs_le hh hg hM) (by norm_num)
    _ = 2 * (1 - h) * M := by ring

/-- **Sequential `C¹` compactness of `dirichletGreen01`**: if `wₙ ∈ C¹([0, 1])` has uniformly
bounded values and derivatives, `λₙ → λ_*`, `hₙ → 1⁻`, and `gₙ` is uniformly bounded on `[0, 1]`,
then `uₙ = dirichletGreen01 (λₙ wₙ + a_{hₙ} gₙ)` admits a subsequence converging in `C1UnitInterval`
to `dirichletGreen01 (λ_* ψ)` for a uniform `C⁰`-limit `ψ` of `wₙ`. -/
theorem exists_subseq_tendsto_toC1UnitInterval_dirichletGreen01
    {w g : ℕ → ℝ → ℝ} {lam h : ℕ → ℝ} {lamStar M₀ M₁ Mg : ℝ}
    (hw : ∀ n, ContDiffOn ℝ 1 (w n) (Set.Icc 0 1))
    (hwM₀ : ∀ n, ∀ x ∈ Set.Icc (0 : ℝ) 1, |w n x| ≤ M₀)
    (hwM₁ : ∀ n, ∀ x ∈ Set.Icc (0 : ℝ) 1, |derivWithin (w n) (Set.Icc 0 1) x| ≤ M₁)
    (hg_int : ∀ n, IntervalIntegrable (g n) volume 0 1)
    (hgM : ∀ n, ∀ x ∈ Set.Icc (0 : ℝ) 1, |g n x| ≤ Mg)
    (hlam : Tendsto lam atTop (𝓝 lamStar))
    (hh_mem : ∀ n, h n ∈ Set.Icc (0 : ℝ) 1)
    (hh_tend : Tendsto h atTop (𝓝 1)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ ψ : C(Set.Icc (0 : ℝ) 1, ℝ),
      TendstoUniformly (fun k (x : Set.Icc (0 : ℝ) 1) ↦ w (σ k) x.1) (fun x ↦ ψ x) atTop ∧
      ∀ (hu : ∀ n, ContDiffOn ℝ 1 (dirichletGreen01 (fun y ↦
          lam n * w n y + mooreNehariWeight (h n) y * g n y)) (Set.Icc 0 1))
        (hψ : ContDiffOn ℝ 1 (dirichletGreen01 (fun y ↦
          lamStar * ψ (Set.projIcc 0 1 zero_le_one y))) (Set.Icc 0 1)),
        Tendsto (fun k ↦ toC1UnitInterval
          (dirichletGreen01 (fun y ↦
            lam (σ k) * w (σ k) y + mooreNehariWeight (h (σ k)) y * g (σ k) y))
          (hu (σ k))) atTop
          (𝓝 (toC1UnitInterval
            (dirichletGreen01 (fun y ↦ lamStar * ψ (Set.projIcc 0 1 zero_le_one y))) hψ)) := by
  have hM₁_nn : 0 ≤ M₁ := (abs_nonneg _).trans (hwM₁ 0 0 zero_mem_Icc01)
  let L : ℝ≥0 := ⟨M₁, hM₁_nn⟩
  let W : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ) := fun n ↦
    ⟨fun x ↦ w n x.1, (hw n).continuousOn.comp_continuous continuous_subtype_val fun x ↦ x.2⟩
  have hLip : ∀ n, LipschitzWith L (W n) := fun n ↦
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq]
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := w n) (f' := derivWithin (w n) (Set.Icc 0 1)) (C := M₁)
        (fun z hz ↦ ((hw n).differentiableOn one_ne_zero z hz).hasDerivWithinAt)
        (fun z hz ↦ by simpa [Real.norm_eq_abs] using hwM₁ n z hz)
        (convex_Icc (0 : ℝ) 1) y.2 x.2
      change |w n x.1 - w n y.1| ≤ M₁ * |x.1 - y.1|
      simpa [Real.norm_eq_abs] using hmv
  have hKc : IsCompact (closure (range W)) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous
      (LipschitzWith.uniformEquicontinuous (fun n ↦ ⇑(W n)) L hLip).equicontinuous
      fun x ↦ ⟨Metric.closedBall 0 M₀, isCompact_closedBall 0 M₀, fun n ↦
        mem_closedBall_zero_iff.mpr (by simpa [W, Real.norm_eq_abs] using hwM₀ n x.1 x.2)⟩
  obtain ⟨ψ, -, σ, hσ, hlim⟩ := hKc.tendsto_subseq fun n ↦ subset_closure (mem_range_self n)
  have hunif :
      TendstoUniformly (fun k (x : Set.Icc (0 : ℝ) 1) ↦ w (σ k) x.1) (fun x ↦ ψ x) atTop :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mp hlim
  refine ⟨σ, hσ, ψ, hunif, fun hu hψ ↦ ?_⟩
  rw [tendsto_toC1UnitInterval_iff (fun k ↦ hu (σ k)) hψ]
  let ψext : ℝ → ℝ := fun y ↦ ψ (Set.projIcc 0 1 zero_le_one y)
  have hψ_cont : Continuous ψext :=
    ψ.continuous.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one))
  have hψ_int : IntervalIntegrable (fun y ↦ lamStar * ψext y) volume 0 1 :=
    (continuous_const.mul hψ_cont).intervalIntegrable 0 1
  have h_w_int : ∀ n, IntervalIntegrable (w n) volume 0 1 := fun n ↦
    ((hw n).continuousOn.mono (by simp)).intervalIntegrable
  have h_ag_int : ∀ n, IntervalIntegrable (fun y ↦ mooreNehariWeight (h n) y * g n y) volume 0 1 :=
    fun n ↦ intervalIntegrable_mooreNehariWeight_mul (hg_int n)
  have h_rhs_unif : TendstoUniformlyOn (fun k y ↦ lam (σ k) * w (σ k) y - lamStar * ψext y)
      0 atTop (Set.Icc 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hM₀_nn : 0 ≤ M₀ := (abs_nonneg _).trans (hwM₀ 0 0 zero_mem_Icc01)
    let c₁ : ℝ := M₀ + 1
    let c₂ : ℝ := |lamStar| + 1
    have h1 : ∀ᶠ k in atTop, |lam (σ k) - lamStar| < ε / (2 * c₁) := by
      have ht := (Metric.tendsto_nhds.mp (hlam.comp hσ.tendsto_atTop)) (ε / (2 * c₁))
        (by positivity)
      simpa [Real.dist_eq] using ht
    have h2 : ∀ᶠ k in atTop, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        |w (σ k) y - ψext y| < ε / (2 * c₂) := by
      have hu' := Metric.tendstoUniformly_iff.mp hunif (ε / (2 * c₂)) (by positivity)
      filter_upwards [hu'] with k hk y hy
      have hky := hk ⟨y, hy⟩
      rw [dist_comm, Real.dist_eq] at hky
      simpa [ψext, Set.projIcc_of_mem zero_le_one hy] using hky
    filter_upwards [h1, h2] with k hk1 hk2 y hy
    rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs]
    have heq : lam (σ k) * w (σ k) y - lamStar * ψext y =
        (lam (σ k) - lamStar) * w (σ k) y + lamStar * (w (σ k) y - ψext y) := by ring
    rw [heq]
    have hb1 : |(lam (σ k) - lamStar) * w (σ k) y| ≤ ε / 2 := by
      rw [abs_mul]
      calc |lam (σ k) - lamStar| * |w (σ k) y|
          ≤ (ε / (2 * c₁)) * M₀ :=
            mul_le_mul hk1.le (hwM₀ (σ k) y hy) (abs_nonneg _) (by positivity)
        _ ≤ (ε / (2 * c₁)) * c₁ :=
            mul_le_mul_of_nonneg_left (by dsimp [c₁]; linarith) (by positivity)
        _ = ε / 2 := by field_simp [show c₁ ≠ 0 by positivity]
    have hb2 : |lamStar * (w (σ k) y - ψext y)| < ε / 2 := by
      rw [abs_mul]
      calc |lamStar| * |w (σ k) y - ψext y|
          ≤ |lamStar| * (ε / (2 * c₂)) :=
            mul_le_mul_of_nonneg_left (hk2 y hy).le (abs_nonneg _)
        _ < c₂ * (ε / (2 * c₂)) :=
            mul_lt_mul_of_pos_right (by dsimp [c₂]; linarith) (by positivity)
        _ = ε / 2 := by field_simp [show c₂ ≠ 0 by positivity]
    linarith [abs_add_le ((lam (σ k) - lamStar) * w (σ k) y) (lamStar * (w (σ k) y - ψext y))]
  have hMg_nn : 0 ≤ Mg := (abs_nonneg _).trans (hgM 0 0 zero_mem_Icc01)
  have h_sub_split : ∀ k x, x ∈ Set.Icc (0 : ℝ) 1 →
      dirichletGreen01
        (fun y ↦ lam (σ k) * w (σ k) y + mooreNehariWeight (h (σ k)) y * g (σ k) y) x -
        dirichletGreen01 (fun y ↦ lamStar * ψext y) x =
      dirichletGreen01 (fun y ↦ lam (σ k) * w (σ k) y - lamStar * ψext y) x +
        dirichletGreen01 (fun y ↦ mooreNehariWeight (h (σ k)) y * g (σ k) y) x := by
    intro k x hx
    rw [dirichletGreen01_add ((h_w_int (σ k)).const_mul (lam (σ k))) (h_ag_int (σ k)) hx,
      dirichletGreen01_sub ((h_w_int (σ k)).const_mul (lam (σ k))) hψ_int hx]
    ring
  have h_deriv_split : ∀ k x, x ∈ Set.Icc (0 : ℝ) 1 →
      derivWithin (dirichletGreen01 (fun y ↦
        lam (σ k) * w (σ k) y + mooreNehariWeight (h (σ k)) y * g (σ k) y)) (Set.Icc 0 1) x -
      derivWithin (dirichletGreen01 (fun y ↦ lamStar * ψext y)) (Set.Icc 0 1) x =
      derivWithin (dirichletGreen01 (fun y ↦ lam (σ k) * w (σ k) y - lamStar * ψext y))
        (Set.Icc 0 1) x +
      derivWithin (dirichletGreen01 (fun y ↦ mooreNehariWeight (h (σ k)) y * g (σ k) y))
        (Set.Icc 0 1) x := by
    intro k x hx
    rw [derivWithin_dirichletGreen01 (((h_w_int (σ k)).const_mul _).add (h_ag_int (σ k))) hx,
      derivWithin_dirichletGreen01 hψ_int hx,
      derivWithin_dirichletGreen01 (((h_w_int (σ k)).const_mul _).sub hψ_int) hx,
      derivWithin_dirichletGreen01 (h_ag_int (σ k)) hx]
    have h0x_sub : uIcc 0 x ⊆ uIcc 0 1 := uIcc_subset_Icc (by simp) (by simpa using hx)
    have h0x_1 : IntervalIntegrable (fun y ↦ lam (σ k) * w (σ k) y) volume 0 x :=
      ((h_w_int (σ k)).const_mul _).mono_set h0x_sub
    have h0x_2 :
        IntervalIntegrable (fun y ↦ mooreNehariWeight (h (σ k)) y * g (σ k) y) volume 0 x :=
      (h_ag_int (σ k)).mono_set h0x_sub
    have h0x_3 : IntervalIntegrable (fun y ↦ lamStar * ψext y) volume 0 x :=
      hψ_int.mono_set h0x_sub
    have h01_1 : IntervalIntegrable (fun y ↦ (y - 1) * (lam (σ k) * w (σ k) y)) volume 0 1 :=
      intervalIntegrable_mul_sub_const ((h_w_int (σ k)).const_mul _) 1 0 1
        zero_mem_Icc01 ⟨zero_le_one, le_rfl⟩
    have h01_2 : IntervalIntegrable
        (fun y ↦ (y - 1) * (mooreNehariWeight (h (σ k)) y * g (σ k) y)) volume 0 1 :=
      intervalIntegrable_mul_sub_const (h_ag_int (σ k)) 1 0 1
        zero_mem_Icc01 ⟨zero_le_one, le_rfl⟩
    have h01_3 : IntervalIntegrable (fun y ↦ (y - 1) * (lamStar * ψext y)) volume 0 1 :=
      intervalIntegrable_mul_sub_const hψ_int 1 0 1
        zero_mem_Icc01 ⟨zero_le_one, le_rfl⟩
    have hm1 :
        (fun y ↦ (y - 1) * (lam (σ k) * w (σ k) y + mooreNehariWeight (h (σ k)) y * g (σ k) y)) =
        fun y ↦ (y - 1) * (lam (σ k) * w (σ k) y) +
          (y - 1) * (mooreNehariWeight (h (σ k)) y * g (σ k) y) := funext fun _ ↦ by ring
    have hm2 : (fun y ↦ (y - 1) * (lam (σ k) * w (σ k) y - lamStar * ψext y)) =
        fun y ↦ (y - 1) * (lam (σ k) * w (σ k) y) - (y - 1) * (lamStar * ψext y) :=
      funext fun _ ↦ by ring
    rw [intervalIntegral.integral_add h0x_1 h0x_2, intervalIntegral.integral_sub h0x_1 h0x_3,
      hm1, intervalIntegral.integral_add h01_1 h01_2, hm2,
      intervalIntegral.integral_sub h01_1 h01_3]
    ring
  constructor
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hA := (Metric.tendstoUniformlyOn_iff.mp h_rhs_unif) (ε / 2) (by positivity)
    have hB : ∀ᶠ k in atTop, 1 - h (σ k) < ε / (2 * (Mg + 1)) := by
      have ht := (Metric.tendsto_nhds.mp (hh_tend.comp hσ.tendsto_atTop)) (ε / (2 * (Mg + 1)))
        (by positivity)
      filter_upwards [ht] with k hk
      change |h (σ k) - 1| < ε / (2 * (Mg + 1)) at hk
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hh_mem (σ k)).2)] at hk
      exact hk
    filter_upwards [hA, hB] with k hkA hkB x hx
    rw [dist_comm, Real.dist_eq, h_sub_split k x hx]
    have hb1 : |dirichletGreen01 (fun y ↦ lam (σ k) * w (σ k) y - lamStar * ψext y) x| ≤ ε / 2 :=
      abs_dirichletGreen01_le (((h_w_int (σ k)).const_mul _).sub hψ_int)
        (fun y hy ↦ by
          have := hkA y hy
          rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs] at this
          exact this.le) hx
    have hb2 :
        |dirichletGreen01 (fun y ↦ mooreNehariWeight (h (σ k)) y * g (σ k) y) x| < ε / 2 := by
      calc |dirichletGreen01 (fun y ↦ mooreNehariWeight (h (σ k)) y * g (σ k) y) x|
          ≤ (1 - h (σ k)) * Mg :=
            abs_dirichletGreen01_mooreNehariWeight_mul_le (hh_mem (σ k)) (hg_int (σ k))
              (hgM (σ k)) hx
        _ ≤ (1 - h (σ k)) * (Mg + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr (hh_mem (σ k)).2)
        _ < (ε / (2 * (Mg + 1))) * (Mg + 1) :=
            mul_lt_mul_of_pos_right hkB (by positivity)
        _ = ε / 2 := by field_simp [show Mg + 1 ≠ 0 by positivity]
    exact (abs_add_le _ _).trans_lt (by linarith)
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hA := (Metric.tendstoUniformlyOn_iff.mp h_rhs_unif) (ε / 4) (by positivity)
    have hB : ∀ᶠ k in atTop, 1 - h (σ k) < ε / (4 * (Mg + 1)) := by
      have ht := (Metric.tendsto_nhds.mp (hh_tend.comp hσ.tendsto_atTop)) (ε / (4 * (Mg + 1)))
        (by positivity)
      filter_upwards [ht] with k hk
      change |h (σ k) - 1| < ε / (4 * (Mg + 1)) at hk
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hh_mem (σ k)).2)] at hk
      exact hk
    filter_upwards [hA, hB] with k hkA hkB x hx
    rw [dist_comm, Real.dist_eq, h_deriv_split k x hx]
    have hb1 : |derivWithin (dirichletGreen01 (fun y ↦ lam (σ k) * w (σ k) y - lamStar * ψext y))
        (Set.Icc 0 1) x| ≤ ε / 2 := by
      calc |derivWithin (dirichletGreen01 (fun y ↦ lam (σ k) * w (σ k) y - lamStar * ψext y))
            (Set.Icc 0 1) x|
          ≤ 2 * (ε / 4) := abs_derivWithin_dirichletGreen01_le
            (((h_w_int (σ k)).const_mul _).sub hψ_int)
            (fun y hy ↦ by
              have := hkA y hy
              rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs] at this
              exact this.le) hx
        _ = ε / 2 := by ring
    have hb2 : |derivWithin (dirichletGreen01 (fun y ↦ mooreNehariWeight (h (σ k)) y * g (σ k) y))
        (Set.Icc 0 1) x| < ε / 2 := by
      calc |derivWithin (dirichletGreen01 (fun y ↦ mooreNehariWeight (h (σ k)) y * g (σ k) y))
            (Set.Icc 0 1) x|
          ≤ 2 * (1 - h (σ k)) * Mg :=
            abs_derivWithin_dirichletGreen01_mooreNehariWeight_mul_le (hh_mem (σ k)) (hg_int (σ k))
              (hgM (σ k)) hx
        _ ≤ 2 * (1 - h (σ k)) * (Mg + 1) :=
            mul_le_mul_of_nonneg_left (by linarith)
              (mul_nonneg zero_le_two (sub_nonneg.mpr (hh_mem (σ k)).2))
        _ < 2 * (ε / (4 * (Mg + 1))) * (Mg + 1) := by
            have hpos : (0 : ℝ) < Mg + 1 := by positivity
            nlinarith
        _ = ε / 2 := by
            have hne : Mg + 1 ≠ 0 := by positivity
            field_simp [hne]; ring
    exact (abs_add_le _ _).trans_lt (by linarith)

end WeightAndGreen

end Papers.arxiv_2505_00431
