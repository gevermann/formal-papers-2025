module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Jamróz and Rafał Kucharski,
   "Detection of coordinated fleet vehicles in route choice urban games. Part I. Inverse fleet
   assignment theory", arXiv:2506.22966 (v1), https://arxiv.org/abs/2506.22966. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2506_22966.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Inverse Fleet Assignment Theorem and Lipschitz Stability

This module formalizes the continuous inverse fleet assignment theory for coordinated vehicle
routing in urban traffic networks. Given the combined route flow `q = qHDV + qCRV`, fleet size
`qCRV`, and behavioral weights `(lamHDV, lamCRV)` with `lamHDV < lamCRV`, we prove that at most
one fleet route flow `f` can arise as a local or global minimizer of `fleetObj` when `fderiv ℝ t q`
is positive definite on zero-sum feasible directions, and establish quantitative Lipschitz
continuity of the single-valued inverse operators on each total-flow slice under `C²` regularity.

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2506.22966»`:

* `first_order_opt_localRouteFleetAssign`, `first_order_opt_sub_localRouteFleetAssign`,
  `nonpos_mul_inner_of_mem_localRouteFleetAssign_sub`, `eq_of_mem_localRouteFleetAssign_sub`:
  first-order variational inequalities and uniqueness of local and global route fleet assignments
  at prescribed total flow under zero-sum positive definiteness.
* `inverseCRVSet`, `inverseHDVSet`, `subsingleton_inverseCRVSet_iff_pairs`,
  `subsingleton_inversePairs_iff_inverseHDVSet`, `subsingleton_inverseCRVSet`,
  `subsingleton_inverseHDVSet`: inverse fleet and human-driven flow sets, equivalence of the three
  inverse uniqueness formulations, and inverse uniqueness for selfish, malicious, and disruptive
  strategies.
* `rayleighModulus`, `fderivSupNorm`, `hessianSupNorm`, `inverseLipConst`,
  `norm_sub_le_of_mem_inverseCRVSet`: Rayleigh coercivity modulus, derivative and
  second-derivative operator-norm suprema on a total-flow slice, and quantitative Lipschitz bound
  for inverse fleet assignments.
* `achievableTotalFlows`, `inverseCRVOp`, `inverseHDVOp`, `lipschitzOnWith_inverseCRVOp`,
  `lipschitzOnWith_inverseHDVOp`, `continuousOn_inverseCRVOp`, `continuousOn_inverseHDVOp`:
  total-flow slice domain, single-valued inverse operators, and their Lipschitz and topological
  continuity.

## Source correspondence

Formalizes the inverse assignment theorems and Lipschitz continuity from `arXiv:2506.22966v1`:

* Section 3.1 (`\label{th_inverse}`, `\label{eq_der1}`, `\label{eq_der2}`, `\label{eq_last}`,
  `\label{rem_feasibledir}`, `\label{rem_localmin}`):
  `first_order_opt_sub_localRouteFleetAssign`, `nonpos_mul_inner_of_mem_localRouteFleetAssign_sub`,
  `eq_of_mem_localRouteFleetAssign_sub`, `inverseCRVSet`, `inverseHDVSet`,
  `subsingleton_inverseCRVSet_iff_pairs`, `subsingleton_inversePairs_iff_inverseHDVSet`,
  `subsingleton_inverseCRVSet`, `subsingleton_inverseHDVSet`, `subsingleton_inverse_selfish`,
  `subsingleton_inverse_malicious`, `subsingleton_inverse_disruptive`.
* Section 3.1 (`\label{Th_continuity}`, `\label{eq_LipC}`):
  `rayleighModulus`, `rayleighModulus_pos`, `fderivSupNorm`, `hessianSupNorm`,
  `norm_sub_le_of_mem_inverseCRVSet`, `achievableTotalFlows`, `inverseCRVOp`, `inverseHDVOp`,
  `inverseLipConst`, `lipschitzOnWith_inverseCRVOp`, `lipschitzOnWith_inverseHDVOp`,
  `continuousOn_inverseCRVOp`, `continuousOn_inverseHDVOp`,
  `malicious_switching_continuous_inverse`.
-/

@[expose] public section

namespace Papers.arxiv_2506_22966

open Filter Set WithLp
open scoped Topology NNReal

/-! ### 1. First-order optimality and the inverse fleet assignment theorem -/

section FirstOrderAndInverse

variable {R : Type*} [Fintype R]

private lemma nonneg_deriv_of_localMin_segment {φ : ℝ → ℝ} {d : ℝ}
    (hderiv : HasDerivAt φ d 0) (hmin : ∀ᶠ δ in 𝓝[Icc (0 : ℝ) 1] 0, φ 0 ≤ φ δ) :
    0 ≤ d := by
  have hmin_nhds : ∀ᶠ δ in 𝓝 (0 : ℝ), δ ∈ Icc (0 : ℝ) 1 → φ 0 ≤ φ δ :=
    eventually_nhdsWithin_iff.mp hmin
  have hslope_lim : Tendsto (slope φ 0) (𝓝[>] 0) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left (nhdsGT_le_nhdsNE 0)
  have hslope_nonneg : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 ≤ slope φ 0 δ := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, nhdsWithin_le_nhds hmin_nhds] with δ hδ hle
    rw [slope_def_field, sub_zero]
    exact div_nonneg (sub_nonneg.mpr (hle (Ioo_subset_Icc_self hδ))) hδ.1.le
  exact ge_of_tendsto hslope_lim hslope_nonneg

/-- First-order variational inequality for a local route fleet minimizer `f` at HDV flow `h`:
along every feasible displacement `f' - f` (`f' ∈ feasibleFlows R qCRV`), the directional
derivative of `fleetObj lamHDV lamCRV t h` at `f` is nonnegative. -/
theorem first_order_opt_localRouteFleetAssign {lamHDV lamCRV qCRV : ℝ}
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R}
    {Dt : EuclideanSpace ℝ R →L[ℝ] EuclideanSpace ℝ R}
    {h f f' : EuclideanSpace ℝ R}
    (ht : HasFDerivAt t Dt (h + f))
    (hf : f ∈ localRouteFleetAssign lamHDV lamCRV qCRV t h)
    (hf' : f' ∈ feasibleFlows R qCRV) :
    0 ≤ lamCRV * inner ℝ (f' - f) (t (h + f)) +
      inner ℝ (lamHDV • h + lamCRV • f) (Dt (f' - f)) := by
  obtain ⟨hf_feas, hmin⟩ := mem_localRouteFleetAssign_iff.mp hf
  let γ : ℝ → EuclideanSpace ℝ R := fun δ ↦ f + δ • (f' - f)
  have hmaps : MapsTo γ (Icc (0 : ℝ) 1) (feasibleFlows R qCRV) := fun δ hδ ↦ by
    have hconv_eq : γ δ = (1 - δ) • f + δ • f' := by ext r; simp [γ]; ring
    rw [hconv_eq]
    exact convex_feasibleFlows R qCRV hf_feas hf' (sub_nonneg.mpr hδ.2) hδ.1 (sub_add_cancel 1 δ)
  have h0 : γ 0 = f := by simp [γ]
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ_tendsto : Tendsto γ (𝓝[Icc (0 : ℝ) 1] 0) (𝓝[feasibleFlows R qCRV] f) :=
    h0 ▸ hγ_cont.continuousWithinAt.tendsto_nhdsWithin hmaps
  have hmin_seg : ∀ᶠ δ in 𝓝[Icc (0 : ℝ) 1] (0 : ℝ),
      fleetObj lamHDV lamCRV t h (γ 0) ≤ fleetObj lamHDV lamCRV t h (γ δ) := by
    simpa [h0] using hγ_tendsto.eventually hmin
  exact nonneg_deriv_of_localMin_segment
    (hasDerivAt_fleetObj_line lamHDV lamCRV ht (f' - f)) hmin_seg

/-- First-order variational inequality in terms of total flow `q` and local fleet minimizer
`f ∈ localRouteFleetAssign lamHDV lamCRV qCRV t (q - f)`: for every `f' ∈ feasibleFlows R qCRV`
with feasible direction `g = f' - f`,
`0 ≤ lamCRV * ⟨g, t q⟩ + ⟨(lamCRV - lamHDV) • f + lamHDV • q, Dt g⟩`. -/
theorem first_order_opt_sub_localRouteFleetAssign {lamHDV lamCRV qCRV : ℝ}
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R}
    {Dt : EuclideanSpace ℝ R →L[ℝ] EuclideanSpace ℝ R}
    {q f f' : EuclideanSpace ℝ R}
    (ht : HasFDerivAt t Dt q)
    (hf : f ∈ localRouteFleetAssign lamHDV lamCRV qCRV t (q - f))
    (hf' : f' ∈ feasibleFlows R qCRV) :
    0 ≤ lamCRV * inner ℝ (f' - f) (t q) +
      inner ℝ ((lamCRV - lamHDV) • f + lamHDV • q) (Dt (f' - f)) := by
  have ht' : HasFDerivAt t Dt (q - f + f) := by simpa [sub_add_cancel] using ht
  have hw : lamHDV • (q - f) + lamCRV • f = (lamCRV - lamHDV) • f + lamHDV • q := by
    ext r; simp; ring
  simpa [sub_add_cancel, hw] using first_order_opt_localRouteFleetAssign ht' hf hf'

/-- First-order variational inequality for a global route fleet minimizer
`f ∈ routeFleetAssign lamHDV lamCRV qCRV t (q - f)` at total flow `q`. -/
theorem first_order_opt_sub_routeFleetAssign {lamHDV lamCRV qCRV : ℝ}
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R}
    {Dt : EuclideanSpace ℝ R →L[ℝ] EuclideanSpace ℝ R}
    {q f f' : EuclideanSpace ℝ R}
    (ht : HasFDerivAt t Dt q)
    (hf : f ∈ routeFleetAssign lamHDV lamCRV qCRV t (q - f))
    (hf' : f' ∈ feasibleFlows R qCRV) :
    0 ≤ lamCRV * inner ℝ (f' - f) (t q) +
      inner ℝ ((lamCRV - lamHDV) • f + lamHDV • q) (Dt (f' - f)) :=
  first_order_opt_sub_localRouteFleetAssign ht
    (routeFleetAssign_subset_localRouteFleetAssign lamHDV lamCRV qCRV t (q - f) hf) hf'

/-- Monotonicity-type variational inequality for two local route fleet minimizers generating the
same total flow `q`: if `f₁ ∈ localRouteFleetAssign lamHDV lamCRV qCRV t (q - f₁)` and
`f₂ ∈ localRouteFleetAssign lamHDV lamCRV qCRV t (q - f₂)`, then
`(lamCRV - lamHDV) * ⟨f₂ - f₁, Dt (f₂ - f₁)⟩ ≤ 0`. -/
theorem nonpos_mul_inner_of_mem_localRouteFleetAssign_sub {lamHDV lamCRV qCRV : ℝ}
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R}
    {Dt : EuclideanSpace ℝ R →L[ℝ] EuclideanSpace ℝ R}
    {q f₁ f₂ : EuclideanSpace ℝ R}
    (ht : HasFDerivAt t Dt q)
    (hf₁ : f₁ ∈ localRouteFleetAssign lamHDV lamCRV qCRV t (q - f₁))
    (hf₂ : f₂ ∈ localRouteFleetAssign lamHDV lamCRV qCRV t (q - f₂)) :
    (lamCRV - lamHDV) * inner ℝ (f₂ - f₁) (Dt (f₂ - f₁)) ≤ 0 := by
  have h1 :=
    first_order_opt_sub_localRouteFleetAssign ht hf₁ (mem_localRouteFleetAssign_iff.mp hf₂).1
  have h2 :=
    first_order_opt_sub_localRouteFleetAssign ht hf₂ (mem_localRouteFleetAssign_iff.mp hf₁).1
  rw [(neg_sub f₂ f₁).symm, map_neg, inner_neg_left, inner_neg_right] at h2
  simp only [inner_add_left, real_inner_smul_left] at h1 h2
  have heq : (lamCRV - lamHDV) * inner ℝ f₁ (Dt (f₂ - f₁)) -
      (lamCRV - lamHDV) * inner ℝ f₂ (Dt (f₂ - f₁)) =
      -((lamCRV - lamHDV) * inner ℝ (f₂ - f₁) (Dt (f₂ - f₁))) := by rw [inner_sub_left]; ring
  linarith

/-- Variational inequality `(lamCRV - lamHDV) * ⟨f₂ - f₁, Dt (f₂ - f₁)⟩ ≤ 0` for two global route
fleet minimizers generating the same total flow `q`. -/
theorem nonpos_mul_inner_of_mem_routeFleetAssign_sub {lamHDV lamCRV qCRV : ℝ}
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R}
    {Dt : EuclideanSpace ℝ R →L[ℝ] EuclideanSpace ℝ R}
    {q f₁ f₂ : EuclideanSpace ℝ R}
    (ht : HasFDerivAt t Dt q)
    (hf₁ : f₁ ∈ routeFleetAssign lamHDV lamCRV qCRV t (q - f₁))
    (hf₂ : f₂ ∈ routeFleetAssign lamHDV lamCRV qCRV t (q - f₂)) :
    (lamCRV - lamHDV) * inner ℝ (f₂ - f₁) (Dt (f₂ - f₁)) ≤ 0 :=
  nonpos_mul_inner_of_mem_localRouteFleetAssign_sub ht
    (routeFleetAssign_subset_localRouteFleetAssign lamHDV lamCRV qCRV t (q - f₁) hf₁)
    (routeFleetAssign_subset_localRouteFleetAssign lamHDV lamCRV qCRV t (q - f₂) hf₂)

/-- General local inverse uniqueness on zero-sum feasible directions: when `lamHDV < lamCRV`, `t`
has Fréchet derivative `Dt` at `q`, and `IsZeroSumPosDefOp Dt`, at most one fleet flow `f` can
satisfy `f ∈ localRouteFleetAssign lamHDV lamCRV qCRV t (q - f)`. -/
theorem eq_of_mem_localRouteFleetAssign_sub {lamHDV lamCRV qCRV : ℝ} (hlam : lamHDV < lamCRV)
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R}
    {Dt : EuclideanSpace ℝ R →L[ℝ] EuclideanSpace ℝ R}
    {q f₁ f₂ : EuclideanSpace ℝ R}
    (ht : HasFDerivAt t Dt q) (hpos : IsZeroSumPosDefOp Dt)
    (hf₁ : f₁ ∈ localRouteFleetAssign lamHDV lamCRV qCRV t (q - f₁))
    (hf₂ : f₂ ∈ localRouteFleetAssign lamHDV lamCRV qCRV t (q - f₂)) :
    f₁ = f₂ := by
  by_contra hne
  have hg_sum : flowSum (f₂ - f₁) = 0 := by
    rw [flowSum_sub, (mem_feasibleFlows_iff.mp (mem_localRouteFleetAssign_iff.mp hf₂).1).2,
      (mem_feasibleFlows_iff.mp (mem_localRouteFleetAssign_iff.mp hf₁).1).2, sub_self]
  have hprod_pos : 0 < (lamCRV - lamHDV) * inner ℝ (f₂ - f₁) (Dt (f₂ - f₁)) :=
    mul_pos (sub_pos.mpr hlam)
      (isZeroSumPosDefOp_iff.mp hpos (f₂ - f₁) (sub_ne_zero.mpr (Ne.symm hne)) hg_sum)
  exact hprod_pos.not_ge (nonpos_mul_inner_of_mem_localRouteFleetAssign_sub ht hf₁ hf₂)

/-- Global inverse uniqueness on zero-sum feasible directions: when `lamHDV < lamCRV`, `t` has
Fréchet derivative `Dt` at `q`, and `IsZeroSumPosDefOp Dt`, at most one fleet flow `f` can satisfy
`f ∈ routeFleetAssign lamHDV lamCRV qCRV t (q - f)`. -/
theorem eq_of_mem_routeFleetAssign_sub {lamHDV lamCRV qCRV : ℝ} (hlam : lamHDV < lamCRV)
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R}
    {Dt : EuclideanSpace ℝ R →L[ℝ] EuclideanSpace ℝ R}
    {q f₁ f₂ : EuclideanSpace ℝ R}
    (ht : HasFDerivAt t Dt q) (hpos : IsZeroSumPosDefOp Dt)
    (hf₁ : f₁ ∈ routeFleetAssign lamHDV lamCRV qCRV t (q - f₁))
    (hf₂ : f₂ ∈ routeFleetAssign lamHDV lamCRV qCRV t (q - f₂)) :
    f₁ = f₂ :=
  eq_of_mem_localRouteFleetAssign_sub hlam ht hpos
    (routeFleetAssign_subset_localRouteFleetAssign lamHDV lamCRV qCRV t (q - f₁) hf₁)
    (routeFleetAssign_subset_localRouteFleetAssign lamHDV lamCRV qCRV t (q - f₂) hf₂)

/-- Inverse fleet flow solution set `(I - H⁻¹)(q)`: feasible fleet route flows `f` with nonnegative
residual human-driven flow `q - f` such that `f ∈ routeFleetAssign lamHDV lamCRV qCRV t (q - f)`. -/
noncomputable def inverseCRVSet (lamHDV lamCRV qCRV : ℝ)
    (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) (q : EuclideanSpace ℝ R) :
    Set (EuclideanSpace ℝ R) :=
  {f | IsNonnegFlow (q - f) ∧ f ∈ routeFleetAssign lamHDV lamCRV qCRV t (q - f)}

theorem inverseCRVSet_def (lamHDV lamCRV qCRV : ℝ)
    (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) (q : EuclideanSpace ℝ R) :
    inverseCRVSet lamHDV lamCRV qCRV t q =
      {f | IsNonnegFlow (q - f) ∧ f ∈ routeFleetAssign lamHDV lamCRV qCRV t (q - f)} := rfl

@[simp, grind =]
theorem mem_inverseCRVSet_iff {lamHDV lamCRV qCRV : ℝ}
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} {q f : EuclideanSpace ℝ R} :
    f ∈ inverseCRVSet lamHDV lamCRV qCRV t q ↔
      IsNonnegFlow (q - f) ∧ f ∈ routeFleetAssign lamHDV lamCRV qCRV t (q - f) := Iff.rfl

/-- Inverse human-driven flow solution set `H⁻¹(q)`: nonnegative HDV route flows `h` such that the
combined total flow `q` belongs to `totalFlowAssign lamHDV lamCRV qCRV t h`. -/
noncomputable def inverseHDVSet (lamHDV lamCRV qCRV : ℝ)
    (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) (q : EuclideanSpace ℝ R) :
    Set (EuclideanSpace ℝ R) :=
  {h | IsNonnegFlow h ∧ q ∈ totalFlowAssign lamHDV lamCRV qCRV t h}

theorem inverseHDVSet_def (lamHDV lamCRV qCRV : ℝ)
    (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) (q : EuclideanSpace ℝ R) :
    inverseHDVSet lamHDV lamCRV qCRV t q =
      {h | IsNonnegFlow h ∧ q ∈ totalFlowAssign lamHDV lamCRV qCRV t h} := rfl

@[simp, grind =]
theorem mem_inverseHDVSet_iff {lamHDV lamCRV qCRV : ℝ}
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} {q h : EuclideanSpace ℝ R} :
    h ∈ inverseHDVSet lamHDV lamCRV qCRV t q ↔
      IsNonnegFlow h ∧ q ∈ totalFlowAssign lamHDV lamCRV qCRV t h := Iff.rfl

/-- `h` lies in `inverseHDVSet lamHDV lamCRV qCRV t q` iff `q - h` lies in
`inverseCRVSet lamHDV lamCRV qCRV t q`. -/
theorem mem_inverseHDVSet_iff_sub_mem_inverseCRVSet {lamHDV lamCRV qCRV : ℝ}
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} {q h : EuclideanSpace ℝ R} :
    h ∈ inverseHDVSet lamHDV lamCRV qCRV t q ↔ q - h ∈ inverseCRVSet lamHDV lamCRV qCRV t q := by
  rw [mem_inverseHDVSet_iff, mem_totalFlowAssign_iff, mem_inverseCRVSet_iff, sub_sub_cancel]

/-- `f` lies in `inverseCRVSet lamHDV lamCRV qCRV t q` iff `q - f` lies in
`inverseHDVSet lamHDV lamCRV qCRV t q`. -/
theorem mem_inverseCRVSet_iff_sub_mem_inverseHDVSet {lamHDV lamCRV qCRV : ℝ}
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} {q f : EuclideanSpace ℝ R} :
    f ∈ inverseCRVSet lamHDV lamCRV qCRV t q ↔ q - f ∈ inverseHDVSet lamHDV lamCRV qCRV t q := by
  rw [mem_inverseHDVSet_iff_sub_mem_inverseCRVSet, sub_sub_cancel]

private theorem subsingleton_inversePairs_of_crv {lamHDV lamCRV qCRV : ℝ}
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} {q : EuclideanSpace ℝ R}
    (hsub : (inverseCRVSet lamHDV lamCRV qCRV t q).Subsingleton) :
    {p : EuclideanSpace ℝ R × EuclideanSpace ℝ R |
      IsNonnegFlow p.1 ∧ p.1 + p.2 = q ∧
        p.2 ∈ routeFleetAssign lamHDV lamCRV qCRV t p.1}.Subsingleton := by
  rintro ⟨h₁, f₁⟩ hp₁ ⟨h₂, f₂⟩ hp₂
  have heq₁ : h₁ = q - f₁ := eq_sub_of_add_eq hp₁.2.1
  have heq₂ : h₂ = q - f₂ := eq_sub_of_add_eq hp₂.2.1
  have hf : f₁ = f₂ := hsub (mem_inverseCRVSet_iff.mpr ⟨heq₁ ▸ hp₁.1, heq₁ ▸ hp₁.2.2⟩)
    (mem_inverseCRVSet_iff.mpr ⟨heq₂ ▸ hp₂.1, heq₂ ▸ hp₂.2.2⟩)
  exact Prod.ext (by rw [heq₁, heq₂, hf]) hf

private theorem subsingleton_inversePairs_of_hdv {lamHDV lamCRV qCRV : ℝ}
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} {q : EuclideanSpace ℝ R}
    (hsub : (inverseHDVSet lamHDV lamCRV qCRV t q).Subsingleton) :
    {p : EuclideanSpace ℝ R × EuclideanSpace ℝ R |
      IsNonnegFlow p.1 ∧ p.1 + p.2 = q ∧
        p.2 ∈ routeFleetAssign lamHDV lamCRV qCRV t p.1}.Subsingleton := by
  rintro ⟨h₁, f₁⟩ hp₁ ⟨h₂, f₂⟩ hp₂
  have heq₁ : f₁ = q - h₁ := eq_sub_of_add_eq' hp₁.2.1
  have heq₂ : f₂ = q - h₂ := eq_sub_of_add_eq' hp₂.2.1
  have hh : h₁ = h₂ := hsub
    (mem_inverseHDVSet_iff.mpr ⟨hp₁.1, mem_totalFlowAssign_iff.mpr (heq₁ ▸ hp₁.2.2)⟩)
    (mem_inverseHDVSet_iff.mpr ⟨hp₂.1, mem_totalFlowAssign_iff.mpr (heq₂ ▸ hp₂.2.2)⟩)
  exact Prod.ext hh (by rw [heq₁, heq₂, hh])

private theorem subsingleton_inverseCRVSet_of_pairs {lamHDV lamCRV qCRV : ℝ}
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} {q : EuclideanSpace ℝ R}
    (hsub : {p : EuclideanSpace ℝ R × EuclideanSpace ℝ R |
      IsNonnegFlow p.1 ∧ p.1 + p.2 = q ∧
        p.2 ∈ routeFleetAssign lamHDV lamCRV qCRV t p.1}.Subsingleton) :
    (inverseCRVSet lamHDV lamCRV qCRV t q).Subsingleton := fun f₁ hf₁ f₂ hf₂ ↦ by
  have hm₁ : (q - f₁, f₁) ∈ {p : EuclideanSpace ℝ R × EuclideanSpace ℝ R |
      IsNonnegFlow p.1 ∧ p.1 + p.2 = q ∧ p.2 ∈ routeFleetAssign lamHDV lamCRV qCRV t p.1} :=
    ⟨hf₁.1, sub_add_cancel q f₁, hf₁.2⟩
  have hm₂ : (q - f₂, f₂) ∈ {p : EuclideanSpace ℝ R × EuclideanSpace ℝ R |
      IsNonnegFlow p.1 ∧ p.1 + p.2 = q ∧ p.2 ∈ routeFleetAssign lamHDV lamCRV qCRV t p.1} :=
    ⟨hf₂.1, sub_add_cancel q f₂, hf₂.2⟩
  exact congrArg Prod.snd (hsub hm₁ hm₂)

private theorem subsingleton_inverseHDVSet_of_pairs {lamHDV lamCRV qCRV : ℝ}
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} {q : EuclideanSpace ℝ R}
    (hsub : {p : EuclideanSpace ℝ R × EuclideanSpace ℝ R |
      IsNonnegFlow p.1 ∧ p.1 + p.2 = q ∧
        p.2 ∈ routeFleetAssign lamHDV lamCRV qCRV t p.1}.Subsingleton) :
    (inverseHDVSet lamHDV lamCRV qCRV t q).Subsingleton := fun h₁ hh₁ h₂ hh₂ ↦ by
  have hm₁ : (h₁, q - h₁) ∈ {p : EuclideanSpace ℝ R × EuclideanSpace ℝ R |
      IsNonnegFlow p.1 ∧ p.1 + p.2 = q ∧ p.2 ∈ routeFleetAssign lamHDV lamCRV qCRV t p.1} :=
    ⟨hh₁.1, add_sub_cancel h₁ q, mem_totalFlowAssign_iff.mp hh₁.2⟩
  have hm₂ : (h₂, q - h₂) ∈ {p : EuclideanSpace ℝ R × EuclideanSpace ℝ R |
      IsNonnegFlow p.1 ∧ p.1 + p.2 = q ∧ p.2 ∈ routeFleetAssign lamHDV lamCRV qCRV t p.1} :=
    ⟨hh₂.1, add_sub_cancel h₂ q, mem_totalFlowAssign_iff.mp hh₂.2⟩
  exact congrArg Prod.fst (hsub hm₁ hm₂)

/-- Equivalence between uniqueness of the inverse fleet flow in `inverseCRVSet` and uniqueness of
the feasible decomposition pair `(qHDV, qCRV)` summing to `q`. -/
theorem subsingleton_inverseCRVSet_iff_pairs (lamHDV lamCRV qCRV : ℝ)
    (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) (q : EuclideanSpace ℝ R) :
    (inverseCRVSet lamHDV lamCRV qCRV t q).Subsingleton ↔
      {p : EuclideanSpace ℝ R × EuclideanSpace ℝ R |
        IsNonnegFlow p.1 ∧ p.1 + p.2 = q ∧
          p.2 ∈ routeFleetAssign lamHDV lamCRV qCRV t p.1}.Subsingleton :=
  ⟨subsingleton_inversePairs_of_crv, subsingleton_inverseCRVSet_of_pairs⟩

/-- Equivalence between uniqueness of the feasible decomposition pair `(qHDV, qCRV)` summing to `q`
and `H⁻¹(q)` (`inverseHDVSet`) having at most one element. -/
theorem subsingleton_inversePairs_iff_inverseHDVSet (lamHDV lamCRV qCRV : ℝ)
    (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) (q : EuclideanSpace ℝ R) :
    {p : EuclideanSpace ℝ R × EuclideanSpace ℝ R |
      IsNonnegFlow p.1 ∧ p.1 + p.2 = q ∧
        p.2 ∈ routeFleetAssign lamHDV lamCRV qCRV t p.1}.Subsingleton ↔
      (inverseHDVSet lamHDV lamCRV qCRV t q).Subsingleton :=
  ⟨subsingleton_inverseHDVSet_of_pairs, subsingleton_inversePairs_of_hdv⟩

/-- Equivalence between `inverseCRVSet` and `inverseHDVSet` each having at most one element. -/
theorem subsingleton_inverseCRVSet_iff_inverseHDVSet (lamHDV lamCRV qCRV : ℝ)
    (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) (q : EuclideanSpace ℝ R) :
    (inverseCRVSet lamHDV lamCRV qCRV t q).Subsingleton ↔
      (inverseHDVSet lamHDV lamCRV qCRV t q).Subsingleton :=
  (subsingleton_inverseCRVSet_iff_pairs lamHDV lamCRV qCRV t q).trans
    (subsingleton_inversePairs_iff_inverseHDVSet lamHDV lamCRV qCRV t q)

/-- Inverse fleet assignment uniqueness on zero-sum feasible directions: if `lamHDV < lamCRV`, `t`
is differentiable at `q`, and `IsZeroSumPosDefOp (fderiv ℝ t q)`, then `inverseCRVSet` at `q` has
at most one element. -/
theorem subsingleton_inverseCRVSet_of_isZeroSumPosDefOp {lamHDV lamCRV : ℝ}
    (hlam : lamHDV < lamCRV) (qCRV : ℝ)
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} {q : EuclideanSpace ℝ R}
    (ht : DifferentiableAt ℝ t q) (hpos : IsZeroSumPosDefOp (fderiv ℝ t q)) :
    (inverseCRVSet lamHDV lamCRV qCRV t q).Subsingleton :=
  fun _ hf₁ _ hf₂ ↦ eq_of_mem_routeFleetAssign_sub hlam ht.hasFDerivAt hpos hf₁.2 hf₂.2

/-- Under `lamHDV < lamCRV`, differentiability of `t` at `q`, and
`IsZeroSumPosDefOp (fderiv ℝ t q)`, the decomposition pair set at `q` has at most one element. -/
theorem subsingleton_inversePairs_of_isZeroSumPosDefOp {lamHDV lamCRV : ℝ}
    (hlam : lamHDV < lamCRV) (qCRV : ℝ)
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} {q : EuclideanSpace ℝ R}
    (ht : DifferentiableAt ℝ t q) (hpos : IsZeroSumPosDefOp (fderiv ℝ t q)) :
    {p : EuclideanSpace ℝ R × EuclideanSpace ℝ R |
      IsNonnegFlow p.1 ∧ p.1 + p.2 = q ∧
        p.2 ∈ routeFleetAssign lamHDV lamCRV qCRV t p.1}.Subsingleton :=
  (subsingleton_inverseCRVSet_iff_pairs lamHDV lamCRV qCRV t q).mp
    (subsingleton_inverseCRVSet_of_isZeroSumPosDefOp hlam qCRV ht hpos)

/-- Under `lamHDV < lamCRV`, differentiability of `t` at `q`, and
`IsZeroSumPosDefOp (fderiv ℝ t q)`, `inverseHDVSet` at `q` has at most one element. -/
theorem subsingleton_inverseHDVSet_of_isZeroSumPosDefOp {lamHDV lamCRV : ℝ}
    (hlam : lamHDV < lamCRV) (qCRV : ℝ)
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} {q : EuclideanSpace ℝ R}
    (ht : DifferentiableAt ℝ t q) (hpos : IsZeroSumPosDefOp (fderiv ℝ t q)) :
    (inverseHDVSet lamHDV lamCRV qCRV t q).Subsingleton :=
  (subsingleton_inverseCRVSet_iff_inverseHDVSet lamHDV lamCRV qCRV t q).mp
    (subsingleton_inverseCRVSet_of_isZeroSumPosDefOp hlam qCRV ht hpos)

/-- Inverse fleet assignment theorem (`inverseCRVSet` formulation): if `lamHDV < lamCRV`, `t` is
differentiable at `q`, and `fderiv ℝ t q` is positive definite, then `inverseCRVSet` at `q` has at
most one element. -/
theorem subsingleton_inverseCRVSet {lamHDV lamCRV : ℝ} (hlam : lamHDV < lamCRV) (qCRV : ℝ)
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} {q : EuclideanSpace ℝ R}
    (ht : DifferentiableAt ℝ t q) (hpos : IsPosDefOp (fderiv ℝ t q)) :
    (inverseCRVSet lamHDV lamCRV qCRV t q).Subsingleton :=
  subsingleton_inverseCRVSet_of_isZeroSumPosDefOp hlam qCRV ht hpos.isZeroSumPosDefOp

/-- Inverse fleet assignment theorem (decomposition-pair formulation): if `lamHDV < lamCRV`, `t` is
differentiable at `q`, and `fderiv ℝ t q` is positive definite, then at most one pair
`(qHDV, qCRV)` with `IsNonnegFlow qHDV` satisfies `qHDV + qCRV = q` and
`qCRV ∈ routeFleetAssign lamHDV lamCRV qCRV_tot t qHDV`. -/
theorem subsingleton_inversePairs {lamHDV lamCRV : ℝ} (hlam : lamHDV < lamCRV) (qCRV : ℝ)
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} {q : EuclideanSpace ℝ R}
    (ht : DifferentiableAt ℝ t q) (hpos : IsPosDefOp (fderiv ℝ t q)) :
    {p : EuclideanSpace ℝ R × EuclideanSpace ℝ R |
      IsNonnegFlow p.1 ∧ p.1 + p.2 = q ∧
        p.2 ∈ routeFleetAssign lamHDV lamCRV qCRV t p.1}.Subsingleton :=
  subsingleton_inversePairs_of_isZeroSumPosDefOp hlam qCRV ht hpos.isZeroSumPosDefOp

/-- Inverse fleet assignment theorem (`H⁻¹(q)` formulation): if `lamHDV < lamCRV`, `t` is
differentiable at `q`, and `fderiv ℝ t q` is positive definite, then `inverseHDVSet` at `q` has at
most one element. -/
theorem subsingleton_inverseHDVSet {lamHDV lamCRV : ℝ} (hlam : lamHDV < lamCRV) (qCRV : ℝ)
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} {q : EuclideanSpace ℝ R}
    (ht : DifferentiableAt ℝ t q) (hpos : IsPosDefOp (fderiv ℝ t q)) :
    (inverseHDVSet lamHDV lamCRV qCRV t q).Subsingleton :=
  subsingleton_inverseHDVSet_of_isZeroSumPosDefOp hlam qCRV ht hpos.isZeroSumPosDefOp

/-- Combined `C¹` formulation of the inverse fleet assignment theorem: for `ContDiff ℝ 1 t`,
`lamHDV < lamCRV`, and positive-definite `fderiv ℝ t q`, all three inverse sets at `q` are
subsingletons. -/
theorem subsingleton_inverse_of_contDiff {lamHDV lamCRV : ℝ} (hlam : lamHDV < lamCRV) (qCRV : ℝ)
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} (ht : ContDiff ℝ 1 t)
    {q : EuclideanSpace ℝ R} (hpos : IsPosDefOp (fderiv ℝ t q)) :
    (inverseCRVSet lamHDV lamCRV qCRV t q).Subsingleton ∧
      {p : EuclideanSpace ℝ R × EuclideanSpace ℝ R |
        IsNonnegFlow p.1 ∧ p.1 + p.2 = q ∧
          p.2 ∈ routeFleetAssign lamHDV lamCRV qCRV t p.1}.Subsingleton ∧
      (inverseHDVSet lamHDV lamCRV qCRV t q).Subsingleton :=
  have hdiff : DifferentiableAt ℝ t q := (ht.differentiable one_ne_zero).differentiableAt
  ⟨subsingleton_inverseCRVSet hlam qCRV hdiff hpos,
    subsingleton_inversePairs hlam qCRV hdiff hpos,
    subsingleton_inverseHDVSet hlam qCRV hdiff hpos⟩

/-- For a selfish fleet `(0, 1)`, positive definiteness of `fderiv ℝ t q` on zero-sum directions
guarantees inverse uniqueness of both fleet and human-driven route flows. -/
theorem subsingleton_inverse_selfish (qCRV : ℝ)
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} {q : EuclideanSpace ℝ R}
    (ht : DifferentiableAt ℝ t q) (hpos : IsZeroSumPosDefOp (fderiv ℝ t q)) :
    (inverseCRVSet 0 1 qCRV t q).Subsingleton ∧ (inverseHDVSet 0 1 qCRV t q).Subsingleton :=
  ⟨subsingleton_inverseCRVSet_of_isZeroSumPosDefOp zero_lt_one qCRV ht hpos,
    subsingleton_inverseHDVSet_of_isZeroSumPosDefOp zero_lt_one qCRV ht hpos⟩

/-- For a malicious fleet `(-1, 0)`, positive definiteness of `fderiv ℝ t q` on zero-sum directions
guarantees inverse uniqueness of both fleet and human-driven route flows. -/
theorem subsingleton_inverse_malicious (qCRV : ℝ)
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} {q : EuclideanSpace ℝ R}
    (ht : DifferentiableAt ℝ t q) (hpos : IsZeroSumPosDefOp (fderiv ℝ t q)) :
    (inverseCRVSet (-1) 0 qCRV t q).Subsingleton ∧ (inverseHDVSet (-1) 0 qCRV t q).Subsingleton :=
  ⟨subsingleton_inverseCRVSet_of_isZeroSumPosDefOp neg_one_lt_zero qCRV ht hpos,
    subsingleton_inverseHDVSet_of_isZeroSumPosDefOp neg_one_lt_zero qCRV ht hpos⟩

/-- For a disruptive fleet `(-1, 1)`, positive definiteness of `fderiv ℝ t q` on zero-sum
directions guarantees inverse uniqueness of both fleet and human-driven route flows. -/
theorem subsingleton_inverse_disruptive (qCRV : ℝ)
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} {q : EuclideanSpace ℝ R}
    (ht : DifferentiableAt ℝ t q) (hpos : IsZeroSumPosDefOp (fderiv ℝ t q)) :
    (inverseCRVSet (-1) 1 qCRV t q).Subsingleton ∧ (inverseHDVSet (-1) 1 qCRV t q).Subsingleton :=
  ⟨subsingleton_inverseCRVSet_of_isZeroSumPosDefOp (by norm_num) qCRV ht hpos,
    subsingleton_inverseHDVSet_of_isZeroSumPosDefOp (by norm_num) qCRV ht hpos⟩

/-- Sharpness of `lamHDV < lamCRV` for the social strategy `(1, 1)`: on two symmetric affine
routes, `inverseHDVSet 1 1 30 t !₂[50, 50]` is not a subsingleton even though `fderiv ℝ t` is the
identity everywhere. -/
theorem not_subsingleton_inverseHDVSet_social :
    ¬ (inverseHDVSet 1 1 30
        (indepLinkDelayVec (fun _ : Fin 2 ↦ fun x : ℝ ↦ 1 + x)) !₂[50, 50]).Subsingleton := by
  obtain ⟨_, _, hh₁, hh₂, hne, hmem₁, hmem₂⟩ := exists_social_nonunique_inverse
  exact fun hsub ↦ hne (hsub ⟨(mem_feasibleFlows_iff.mp hh₁).1, hmem₁⟩
    ⟨(mem_feasibleFlows_iff.mp hh₂).1, hmem₂⟩)

/-- Sharpness of `lamHDV < lamCRV` for the altruistic strategy `(1, 0)`: on three independent
routes with strictly increasing delays `τ`,
`inverseHDVSet 1 0 30 (indepLinkDelayVec τ) !₂[30, 30, 40]` is not a subsingleton. -/
theorem not_subsingleton_inverseHDVSet_altruistic {τ : Fin 3 → ℝ → ℝ}
    (hmono : ∀ r, StrictMono (τ r)) :
    ¬ (inverseHDVSet 1 0 30 (indepLinkDelayVec τ) !₂[30, 30, 40]).Subsingleton := by
  obtain ⟨h1, h2, hne⟩ := totalFlowAssign_altruistic_nonunique hmono
  exact fun hsub ↦ hne (hsub
    ⟨by rw [isNonnegFlow_iff]; intro i; fin_cases i <;> norm_num, by simp [h1]⟩
    ⟨by rw [isNonnegFlow_iff]; intro i; fin_cases i <;> norm_num, by simp [h2]⟩)

end FirstOrderAndInverse

/-! ### 2. Lipschitz stability and continuity of the inverse fleet assignment operator -/

section InverseContinuity

variable {R : Type*} [Fintype R]

/-- Minimum Rayleigh quotient `inf_{q ∈ feasibleFlows R qTot, ‖u‖ = 1} ⟨u, fderiv ℝ t q u⟩` of
`fderiv ℝ t` over the total-flow slice `feasibleFlows R qTot` and the unit sphere. -/
noncomputable def rayleighModulus (qTot : ℝ)
    (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) : ℝ :=
  sInf ((fun p : EuclideanSpace ℝ R × EuclideanSpace ℝ R ↦ inner ℝ p.2 (fderiv ℝ t p.1 p.2)) ''
    (feasibleFlows R qTot ×ˢ Metric.sphere (0 : EuclideanSpace ℝ R) 1))

theorem rayleighModulus_def (qTot : ℝ) (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) :
    rayleighModulus qTot t =
      sInf ((fun p : EuclideanSpace ℝ R × EuclideanSpace ℝ R ↦ inner ℝ p.2 (fderiv ℝ t p.1 p.2)) ''
        (feasibleFlows R qTot ×ˢ Metric.sphere (0 : EuclideanSpace ℝ R) 1)) := rfl

private lemma continuous_rayleighPair {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R}
    (ht : ContDiff ℝ 1 t) :
    Continuous (fun p : EuclideanSpace ℝ R × EuclideanSpace ℝ R ↦
      inner ℝ p.2 (fderiv ℝ t p.1 p.2)) :=
  continuous_snd.inner (ht.continuous_fderiv_apply one_ne_zero)

private lemma isCompact_unitSphere : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ R) 1) :=
  Metric.isCompact_of_isClosed_isBounded Metric.isClosed_sphere Metric.isBounded_sphere

private lemma unitSphere_nonempty [Nontrivial (EuclideanSpace ℝ R)] :
    (Metric.sphere (0 : EuclideanSpace ℝ R) 1).Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ R)
  exact ⟨‖v‖⁻¹ • v, by simp [norm_smul, inv_mul_cancel₀ (norm_pos_iff.mpr hv).ne']⟩

/-- On a nontrivial Euclidean route space and nonempty total-flow slice `feasibleFlows R qTot`, if
`t` is `C¹` and `fderiv ℝ t q` is positive definite for every `q ∈ feasibleFlows R qTot`, then the
Rayleigh coercivity modulus `rayleighModulus qTot t` is strictly positive. -/
theorem rayleighModulus_pos [Nontrivial (EuclideanSpace ℝ R)] {qTot : ℝ}
    (hne : (feasibleFlows R qTot).Nonempty)
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} (ht : ContDiff ℝ 1 t)
    (hpos : ∀ q ∈ feasibleFlows R qTot, IsPosDefOp (fderiv ℝ t q)) :
    0 < rayleighModulus qTot t := by
  let ψ : EuclideanSpace ℝ R × EuclideanSpace ℝ R → ℝ := fun p ↦ inner ℝ p.2 (fderiv ℝ t p.1 p.2)
  have himg_compact : IsCompact (ψ '' (feasibleFlows R qTot ×ˢ Metric.sphere 0 1)) :=
    ((isCompact_feasibleFlows R qTot).prod isCompact_unitSphere).image (continuous_rayleighPair ht)
  obtain ⟨⟨q₀, u₀⟩, ⟨hq₀, hu₀⟩, heq⟩ :=
    himg_compact.sInf_mem ((hne.prod unitSphere_nonempty).image ψ)
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
    have hnorm : ‖u₀‖ = 1 := by simpa [Metric.mem_sphere] using hu₀
    simp [h0] at hnorm
  rw [rayleighModulus_def, ← heq]
  exact isPosDefOp_iff.mp (hpos q₀ hq₀) u₀ hu₀_ne

/-- Uniform quadratic coercivity `rayleighModulus qTot t * ‖g‖ ^ 2 ≤ ⟨g, fderiv ℝ t q g⟩` for every
`q ∈ feasibleFlows R qTot` and every direction `g : EuclideanSpace ℝ R`. -/
theorem rayleighModulus_mul_norm_sq_le {qTot : ℝ}
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} (ht : ContDiff ℝ 1 t)
    {q : EuclideanSpace ℝ R} (hq : q ∈ feasibleFlows R qTot) (g : EuclideanSpace ℝ R) :
    rayleighModulus qTot t * ‖g‖ ^ 2 ≤ inner ℝ g (fderiv ℝ t q g) := by
  by_cases hg : g = 0
  · subst hg; simp
  · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    let u : EuclideanSpace ℝ R := ‖g‖⁻¹ • g
    have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ R) 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hg_pos.ne']
    let ψ : EuclideanSpace ℝ R × EuclideanSpace ℝ R → ℝ := fun p ↦ inner ℝ p.2 (fderiv ℝ t p.1 p.2)
    have himg_bdd : BddBelow (ψ '' (feasibleFlows R qTot ×ˢ Metric.sphere 0 1)) :=
      ((isCompact_feasibleFlows R qTot).prod isCompact_unitSphere).image
        (continuous_rayleighPair ht) |>.bddBelow
    have hle : rayleighModulus qTot t ≤ ψ (q, u) := csInf_le himg_bdd ⟨(q, u), ⟨hq, hu_mem⟩, rfl⟩
    have hψ_eq : ψ (q, u) = (‖g‖ ^ 2)⁻¹ * inner ℝ g (fderiv ℝ t q g) := by
      simp only [ψ, u, map_smul, real_inner_smul_left, real_inner_smul_right]; ring
    rw [hψ_eq] at hle
    have hsq_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos hg_pos
    calc rayleighModulus qTot t * ‖g‖ ^ 2
        ≤ ((‖g‖ ^ 2)⁻¹ * inner ℝ g (fderiv ℝ t q g)) * ‖g‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hle hsq_pos.le
      _ = inner ℝ g (fderiv ℝ t q g) := by
          rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hsq_pos.ne', one_mul]

/-- Supremum `sup_{q ∈ feasibleFlows R qTot} ‖fderiv ℝ t q‖` of the operator norm of `fderiv ℝ t`
over `feasibleFlows R qTot`. -/
noncomputable def fderivSupNorm (qTot : ℝ)
    (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) : ℝ :=
  sSup ((fun q ↦ ‖fderiv ℝ t q‖) '' feasibleFlows R qTot)

theorem fderivSupNorm_def (qTot : ℝ) (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) :
    fderivSupNorm qTot t = sSup ((fun q ↦ ‖fderiv ℝ t q‖) '' feasibleFlows R qTot) := rfl

private theorem fderivSupNorm_nonneg_gen {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (qTot : ℝ) {g : EuclideanSpace ℝ R → F} (hg : ContDiff ℝ 1 g) :
    0 ≤ sSup ((fun q ↦ ‖fderiv ℝ g q‖) '' feasibleFlows R qTot) := by
  rcases (feasibleFlows R qTot).eq_empty_or_nonempty with hemp | ⟨q₀, hq₀⟩
  · simp [hemp]
  · exact (norm_nonneg _).trans (le_csSup
      ((isCompact_feasibleFlows R qTot).image (hg.continuous_fderiv one_ne_zero).norm).bddAbove
      ⟨q₀, hq₀, rfl⟩)

private theorem norm_fderiv_le_sup_gen {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {qTot : ℝ} {g : EuclideanSpace ℝ R → F} (hg : ContDiff ℝ 1 g)
    {q : EuclideanSpace ℝ R} (hq : q ∈ feasibleFlows R qTot) :
    ‖fderiv ℝ g q‖ ≤ sSup ((fun q ↦ ‖fderiv ℝ g q‖) '' feasibleFlows R qTot) :=
  le_csSup ((isCompact_feasibleFlows R qTot).image (hg.continuous_fderiv one_ne_zero).norm).bddAbove
    ⟨q, hq, rfl⟩

private theorem norm_sub_le_sup_mul_gen {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {qTot : ℝ} {g : EuclideanSpace ℝ R → F} (hg : ContDiff ℝ 1 g)
    {q₁ q₂ : EuclideanSpace ℝ R}
    (hq₁ : q₁ ∈ feasibleFlows R qTot) (hq₂ : q₂ ∈ feasibleFlows R qTot) :
    ‖g q₁ - g q₂‖ ≤ sSup ((fun q ↦ ‖fderiv ℝ g q‖) '' feasibleFlows R qTot) * ‖q₁ - q₂‖ :=
  (convex_feasibleFlows R qTot).norm_image_sub_le_of_norm_fderiv_le
    (fun _ _ ↦ (hg.differentiable one_ne_zero).differentiableAt)
    (fun _ hq ↦ norm_fderiv_le_sup_gen hg hq) hq₂ hq₁

/-- For `ContDiff ℝ 1 t`, `fderivSupNorm qTot t` is nonnegative. -/
theorem fderivSupNorm_nonneg (qTot : ℝ) {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R}
    (ht : ContDiff ℝ 1 t) : 0 ≤ fderivSupNorm qTot t := fderivSupNorm_nonneg_gen qTot ht

/-- Pointwise operator-norm bound `‖fderiv ℝ t q‖ ≤ fderivSupNorm qTot t` on `feasibleFlows R qTot`
for `C¹` route delays. -/
theorem norm_fderiv_le_fderivSupNorm {qTot : ℝ}
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} (ht : ContDiff ℝ 1 t)
    {q : EuclideanSpace ℝ R} (hq : q ∈ feasibleFlows R qTot) :
    ‖fderiv ℝ t q‖ ≤ fderivSupNorm qTot t := norm_fderiv_le_sup_gen ht hq

/-- Mean-value Lipschitz bound `‖t q₁ - t q₂‖ ≤ fderivSupNorm qTot t * ‖q₁ - q₂‖` on the convex
slice `feasibleFlows R qTot`. -/
theorem norm_sub_le_fderivSupNorm_mul {qTot : ℝ}
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} (ht : ContDiff ℝ 1 t)
    {q₁ q₂ : EuclideanSpace ℝ R}
    (hq₁ : q₁ ∈ feasibleFlows R qTot) (hq₂ : q₂ ∈ feasibleFlows R qTot) :
    ‖t q₁ - t q₂‖ ≤ fderivSupNorm qTot t * ‖q₁ - q₂‖ := norm_sub_le_sup_mul_gen ht hq₁ hq₂

/-- Supremum `sup_{q ∈ feasibleFlows R qTot} ‖fderiv ℝ (fderiv ℝ t) q‖` of the second-derivative
operator norm over `feasibleFlows R qTot`. -/
noncomputable def hessianSupNorm (qTot : ℝ)
    (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) : ℝ :=
  sSup ((fun q ↦ ‖fderiv ℝ (fderiv ℝ t) q‖) '' feasibleFlows R qTot)

theorem hessianSupNorm_def (qTot : ℝ) (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) :
    hessianSupNorm qTot t =
      sSup ((fun q ↦ ‖fderiv ℝ (fderiv ℝ t) q‖) '' feasibleFlows R qTot) := rfl

private lemma contDiff_one_fderiv_of_contDiff_two
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} (ht : ContDiff ℝ 2 t) :
    ContDiff ℝ 1 (fderiv ℝ t) := by
  have ht' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) t := ht
  exact (contDiff_succ_iff_fderiv.mp ht').2.2

private lemma contDiff_one_of_two
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} (ht : ContDiff ℝ 2 t) :
    ContDiff ℝ 1 t := ht.of_le (by norm_num)

/-- For `ContDiff ℝ 2 t`, `hessianSupNorm qTot t` is nonnegative. -/
theorem hessianSupNorm_nonneg (qTot : ℝ) {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R}
    (ht : ContDiff ℝ 2 t) : 0 ≤ hessianSupNorm qTot t :=
  fderivSupNorm_nonneg_gen qTot (contDiff_one_fderiv_of_contDiff_two ht)

/-- Pointwise operator-norm bound `‖fderiv ℝ (fderiv ℝ t) q‖ ≤ hessianSupNorm qTot t` on
`feasibleFlows R qTot` for `C²` route delays. -/
theorem norm_fderiv_fderiv_le_hessianSupNorm {qTot : ℝ}
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} (ht : ContDiff ℝ 2 t)
    {q : EuclideanSpace ℝ R} (hq : q ∈ feasibleFlows R qTot) :
    ‖fderiv ℝ (fderiv ℝ t) q‖ ≤ hessianSupNorm qTot t :=
  norm_fderiv_le_sup_gen (contDiff_one_fderiv_of_contDiff_two ht) hq

/-- Mean-value Lipschitz bound `‖fderiv ℝ t q₁ - fderiv ℝ t q₂‖ ≤ hessianSupNorm qTot t * ‖q₁ - q₂‖`
for the derivative operator across `feasibleFlows R qTot`. -/
theorem norm_fderiv_sub_le_hessianSupNorm_mul {qTot : ℝ}
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} (ht : ContDiff ℝ 2 t)
    {q₁ q₂ : EuclideanSpace ℝ R}
    (hq₁ : q₁ ∈ feasibleFlows R qTot) (hq₂ : q₂ ∈ feasibleFlows R qTot) :
    ‖fderiv ℝ t q₁ - fderiv ℝ t q₂‖ ≤ hessianSupNorm qTot t * ‖q₁ - q₂‖ :=
  norm_sub_le_sup_mul_gen (contDiff_one_fderiv_of_contDiff_two ht) hq₁ hq₂

/-- Quantitative stability estimate for local route fleet minimizers across `feasibleFlows R qTot`:
given any positive zero-sum coercivity constant `0 < ρ` on `feasibleFlows R qTot`, any two local
minimizers `f₁, f₂` corresponding to `q₁, q₂ ∈ feasibleFlows R qTot` satisfy the five-term
perturbation bound in terms of `fderivSupNorm qTot t`, `hessianSupNorm qTot t`, and `ρ`. -/
theorem norm_sub_le_of_mem_localRouteFleetAssign_sub {lamHDV lamCRV qCRV qTot ρ : ℝ}
    (hlam : lamHDV < lamCRV) (hρ : 0 < ρ)
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} (ht : ContDiff ℝ 2 t)
    (hcoerc : ∀ q ∈ feasibleFlows R qTot, ∀ g : EuclideanSpace ℝ R,
      flowSum g = 0 → ρ * ‖g‖ ^ 2 ≤ inner ℝ g (fderiv ℝ t q g))
    {q₁ q₂ f₁ f₂ : EuclideanSpace ℝ R}
    (hq₁ : q₁ ∈ feasibleFlows R qTot) (hq₂ : q₂ ∈ feasibleFlows R qTot)
    (hf₁ : f₁ ∈ localRouteFleetAssign lamHDV lamCRV qCRV t (q₁ - f₁))
    (hf₂ : f₂ ∈ localRouteFleetAssign lamHDV lamCRV qCRV t (q₂ - f₂)) :
    ‖f₁ - f₂‖ ≤
      ((((lamCRV - lamHDV) * qCRV + |lamHDV| * qTot) * hessianSupNorm qTot t +
          (|lamCRV| + |lamHDV|) * fderivSupNorm qTot t) /
        ((lamCRV - lamHDV) * ρ)) * ‖q₁ - q₂‖ := by
  have ht1 : ContDiff ℝ 1 t := contDiff_one_of_two ht
  have hdiff : Differentiable ℝ t := ht1.differentiable one_ne_zero
  have hf₁_feas : f₁ ∈ feasibleFlows R qCRV := (mem_localRouteFleetAssign_iff.mp hf₁).1
  have hf₂_feas : f₂ ∈ feasibleFlows R qCRV := (mem_localRouteFleetAssign_iff.mp hf₂).1
  have hqCRV_nonneg : 0 ≤ qCRV := nonneg_of_mem_feasibleFlows hf₁_feas
  have hqTot_nonneg : 0 ≤ qTot := nonneg_of_mem_feasibleFlows hq₁
  have hM1_nonneg : 0 ≤ fderivSupNorm qTot t := fderivSupNorm_nonneg qTot ht1
  have hM2_nonneg : 0 ≤ hessianSupNorm qTot t := hessianSupNorm_nonneg qTot ht
  let L : ℝ := lamCRV - lamHDV
  have hL_pos : 0 < L := sub_pos.mpr hlam
  let g : EuclideanSpace ℝ R := f₂ - f₁
  by_cases hg0 : g = 0
  · rw [(sub_eq_zero.mp hg0).symm, sub_self, norm_zero]; positivity
  · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg0
    have hg_sum : flowSum g = 0 := by
      rw [flowSum_sub, (mem_feasibleFlows_iff.mp hf₂_feas).2,
        (mem_feasibleFlows_iff.mp hf₁_feas).2, sub_self]
    let Dt₁ := fderiv ℝ t q₁
    let Dt₂ := fderiv ℝ t q₂
    have hopt₁ := first_order_opt_sub_localRouteFleetAssign (hdiff q₁).hasFDerivAt hf₁ hf₂_feas
    have hopt₂ := first_order_opt_sub_localRouteFleetAssign (hdiff q₂).hasFDerivAt hf₂ hf₁_feas
    rw [(neg_sub f₂ f₁).symm, map_neg, inner_neg_left, inner_neg_right] at hopt₂
    let A : ℝ := L * inner ℝ g (Dt₁ g)
    let B : ℝ := L * inner ℝ f₂ ((Dt₂ - Dt₁) g)
    let C : ℝ := lamCRV * inner ℝ g (t q₁ - t q₂)
    let D : ℝ := lamHDV * inner ℝ q₁ ((Dt₁ - Dt₂) g)
    let E : ℝ := lamHDV * inner ℝ (q₁ - q₂) (Dt₂ g)
    have hABCDE : A + B ≤ C + D + E := by
      simp only [A, B, C, D, E, L, g, Dt₁, Dt₂, sub_apply,
        inner_add_left, inner_sub_left, inner_sub_right, real_inner_smul_left] at hopt₁ hopt₂ ⊢
      linarith
    have hA_low : L * ρ * ‖g‖ ^ 2 ≤ A := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hcoerc q₁ hq₁ g hg_sum) hL_pos.le
    have hDt_diff_norm : ‖Dt₁ - Dt₂‖ ≤ hessianSupNorm qTot t * ‖q₁ - q₂‖ :=
      norm_fderiv_sub_le_hessianSupNorm_mul ht hq₁ hq₂
    have hDt_diff_norm' : ‖Dt₂ - Dt₁‖ ≤ hessianSupNorm qTot t * ‖q₁ - q₂‖ := by
      rw [norm_sub_rev]; exact hDt_diff_norm
    have hB_up : |B| ≤ L * qCRV * hessianSupNorm qTot t * ‖q₁ - q₂‖ * ‖g‖ := by
      calc |B| = L * |inner ℝ f₂ ((Dt₂ - Dt₁) g)| := by rw [abs_mul, abs_of_pos hL_pos]
        _ ≤ L * (‖f₂‖ * (‖Dt₂ - Dt₁‖ * ‖g‖)) := by
              gcongr; exact (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left ((Dt₂ - Dt₁).le_opNorm g) (norm_nonneg _))
        _ ≤ L * (qCRV * ((hessianSupNorm qTot t * ‖q₁ - q₂‖) * ‖g‖)) := by
              gcongr; exact norm_le_of_mem_feasibleFlows hf₂_feas
        _ = L * qCRV * hessianSupNorm qTot t * ‖q₁ - q₂‖ * ‖g‖ := by ring
    have hC_up : |C| ≤ |lamCRV| * fderivSupNorm qTot t * ‖q₁ - q₂‖ * ‖g‖ := by
      calc |C| = |lamCRV| * |inner ℝ g (t q₁ - t q₂)| := abs_mul _ _
        _ ≤ |lamCRV| * (‖g‖ * ‖t q₁ - t q₂‖) := by gcongr; exact abs_real_inner_le_norm _ _
        _ ≤ |lamCRV| * (‖g‖ * (fderivSupNorm qTot t * ‖q₁ - q₂‖)) := by
              gcongr; exact norm_sub_le_fderivSupNorm_mul ht1 hq₁ hq₂
        _ = |lamCRV| * fderivSupNorm qTot t * ‖q₁ - q₂‖ * ‖g‖ := by ring
    have hD_up : |D| ≤ |lamHDV| * qTot * hessianSupNorm qTot t * ‖q₁ - q₂‖ * ‖g‖ := by
      calc |D| = |lamHDV| * |inner ℝ q₁ ((Dt₁ - Dt₂) g)| := abs_mul _ _
        _ ≤ |lamHDV| * (‖q₁‖ * (‖Dt₁ - Dt₂‖ * ‖g‖)) := by
              gcongr; exact (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left ((Dt₁ - Dt₂).le_opNorm g) (norm_nonneg _))
        _ ≤ |lamHDV| * (qTot * ((hessianSupNorm qTot t * ‖q₁ - q₂‖) * ‖g‖)) := by
              gcongr; exact norm_le_of_mem_feasibleFlows hq₁
        _ = |lamHDV| * qTot * hessianSupNorm qTot t * ‖q₁ - q₂‖ * ‖g‖ := by ring
    have hE_up : |E| ≤ |lamHDV| * fderivSupNorm qTot t * ‖q₁ - q₂‖ * ‖g‖ := by
      calc |E| = |lamHDV| * |inner ℝ (q₁ - q₂) (Dt₂ g)| := abs_mul _ _
        _ ≤ |lamHDV| * (‖q₁ - q₂‖ * (‖Dt₂‖ * ‖g‖)) := by
              gcongr; exact (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left (Dt₂.le_opNorm g) (norm_nonneg _))
        _ ≤ |lamHDV| * (‖q₁ - q₂‖ * (fderivSupNorm qTot t * ‖g‖)) := by
              gcongr; exact norm_fderiv_le_fderivSupNorm ht1 hq₂
        _ = |lamHDV| * fderivSupNorm qTot t * ‖q₁ - q₂‖ * ‖g‖ := by ring
    have hA_abs : A ≤ |B| + |C| + |D| + |E| := by
      linarith [neg_abs_le B, le_abs_self C, le_abs_self D, le_abs_self E]
    have hquad_le : (L * ρ * ‖g‖) * ‖g‖ ≤
        (((L * qCRV + |lamHDV| * qTot) * hessianSupNorm qTot t +
          (|lamCRV| + |lamHDV|) * fderivSupNorm qTot t) * ‖q₁ - q₂‖) * ‖g‖ := by
      rw [show (L * ρ * ‖g‖) * ‖g‖ = L * ρ * ‖g‖ ^ 2 by ring]; linarith
    have hlin_le : (L * ρ) * ‖g‖ ≤
        (((L * qCRV + |lamHDV| * qTot) * hessianSupNorm qTot t +
          (|lamCRV| + |lamHDV|) * fderivSupNorm qTot t) * ‖q₁ - q₂‖) := by
      simpa [mul_assoc] using le_of_mul_le_mul_right hquad_le hg_pos
    rw [(norm_sub_rev f₂ f₁).symm, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hL_pos hρ), mul_comm]
    exact hlin_le

/-- Quantitative Lipschitz inequality for inverse fleet route flows across `feasibleFlows R qTot`:
for `ContDiff ℝ 2 t`, `lamHDV < lamCRV`, and positive-definite `fderiv ℝ t` on
`feasibleFlows R qTot`, any `f₁ ∈ inverseCRVSet lamHDV lamCRV qCRV t q₁` and
`f₂ ∈ inverseCRVSet lamHDV lamCRV qCRV t q₂` (`q₁, q₂ ∈ feasibleFlows R qTot`) satisfy the explicit
bound in terms of `rayleighModulus qTot t`, `fderivSupNorm qTot t`, and `hessianSupNorm qTot t`. -/
theorem norm_sub_le_of_mem_inverseCRVSet [Nontrivial (EuclideanSpace ℝ R)]
    {lamHDV lamCRV qCRV qTot : ℝ} (hlam : lamHDV < lamCRV)
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} (ht : ContDiff ℝ 2 t)
    (hpos : ∀ q ∈ feasibleFlows R qTot, IsPosDefOp (fderiv ℝ t q))
    {q₁ q₂ f₁ f₂ : EuclideanSpace ℝ R}
    (hq₁ : q₁ ∈ feasibleFlows R qTot) (hq₂ : q₂ ∈ feasibleFlows R qTot)
    (hf₁ : f₁ ∈ inverseCRVSet lamHDV lamCRV qCRV t q₁)
    (hf₂ : f₂ ∈ inverseCRVSet lamHDV lamCRV qCRV t q₂) :
    ‖f₁ - f₂‖ ≤
      ((((lamCRV - lamHDV) * qCRV + |lamHDV| * qTot) * hessianSupNorm qTot t +
          (|lamCRV| + |lamHDV|) * fderivSupNorm qTot t) /
        ((lamCRV - lamHDV) * rayleighModulus qTot t)) * ‖q₁ - q₂‖ :=
  norm_sub_le_of_mem_localRouteFleetAssign_sub hlam
    (rayleighModulus_pos ⟨q₁, hq₁⟩ (contDiff_one_of_two ht) hpos) ht
    (fun _ hq g _ ↦ rayleighModulus_mul_norm_sq_le (contDiff_one_of_two ht) hq g) hq₁ hq₂
    (routeFleetAssign_subset_localRouteFleetAssign lamHDV lamCRV qCRV t (q₁ - f₁) hf₁.2)
    (routeFleetAssign_subset_localRouteFleetAssign lamHDV lamCRV qCRV t (q₂ - f₂) hf₂.2)

/-- Companion quantitative Lipschitz inequality for the residual human-driven route flows
`q₁ - f₁` and `q₂ - f₂` across `feasibleFlows R qTot`. -/
theorem norm_hdv_sub_le_of_mem_inverseCRVSet [Nontrivial (EuclideanSpace ℝ R)]
    {lamHDV lamCRV qCRV qTot : ℝ} (hlam : lamHDV < lamCRV)
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} (ht : ContDiff ℝ 2 t)
    (hpos : ∀ q ∈ feasibleFlows R qTot, IsPosDefOp (fderiv ℝ t q))
    {q₁ q₂ f₁ f₂ : EuclideanSpace ℝ R}
    (hq₁ : q₁ ∈ feasibleFlows R qTot) (hq₂ : q₂ ∈ feasibleFlows R qTot)
    (hf₁ : f₁ ∈ inverseCRVSet lamHDV lamCRV qCRV t q₁)
    (hf₂ : f₂ ∈ inverseCRVSet lamHDV lamCRV qCRV t q₂) :
    ‖(q₁ - f₁) - (q₂ - f₂)‖ ≤
      (1 + (((lamCRV - lamHDV) * qCRV + |lamHDV| * qTot) * hessianSupNorm qTot t +
            (|lamCRV| + |lamHDV|) * fderivSupNorm qTot t) /
          ((lamCRV - lamHDV) * rayleighModulus qTot t)) * ‖q₁ - q₂‖ := by
  have hf_le := norm_sub_le_of_mem_inverseCRVSet hlam ht hpos hq₁ hq₂ hf₁ hf₂
  have hsub : (q₁ - f₁) - (q₂ - f₂) = (q₁ - q₂) - (f₁ - f₂) := by abel
  calc ‖(q₁ - f₁) - (q₂ - f₂)‖ = ‖(q₁ - q₂) - (f₁ - f₂)‖ := by rw [hsub]
    _ ≤ ‖q₁ - q₂‖ + ‖f₁ - f₂‖ := norm_sub_le _ _
    _ ≤ ‖q₁ - q₂‖ +
        ((((lamCRV - lamHDV) * qCRV + |lamHDV| * qTot) * hessianSupNorm qTot t +
            (|lamCRV| + |lamHDV|) * fderivSupNorm qTot t) /
          ((lamCRV - lamHDV) * rayleighModulus qTot t)) * ‖q₁ - q₂‖ := by gcongr
    _ = (1 + (((lamCRV - lamHDV) * qCRV + |lamHDV| * qTot) * hessianSupNorm qTot t +
            (|lamCRV| + |lamHDV|) * fderivSupNorm qTot t) /
          ((lamCRV - lamHDV) * rayleighModulus qTot t)) * ‖q₁ - q₂‖ := by ring

/-- Achievable total-flow slice: combined route flows `q ∈ feasibleFlows R qTot` that admit at least
one inverse fleet assignment in `inverseCRVSet lamHDV lamCRV qCRV t q`. -/
noncomputable def achievableTotalFlows (lamHDV lamCRV qCRV qTot : ℝ)
    (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) : Set (EuclideanSpace ℝ R) :=
  {q ∈ feasibleFlows R qTot | (inverseCRVSet lamHDV lamCRV qCRV t q).Nonempty}

theorem achievableTotalFlows_def (lamHDV lamCRV qCRV qTot : ℝ)
    (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) :
    achievableTotalFlows lamHDV lamCRV qCRV qTot t =
      {q ∈ feasibleFlows R qTot | (inverseCRVSet lamHDV lamCRV qCRV t q).Nonempty} := rfl

@[simp, grind =]
theorem mem_achievableTotalFlows_iff {lamHDV lamCRV qCRV qTot : ℝ}
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} {q : EuclideanSpace ℝ R} :
    q ∈ achievableTotalFlows lamHDV lamCRV qCRV qTot t ↔
      q ∈ feasibleFlows R qTot ∧ (inverseCRVSet lamHDV lamCRV qCRV t q).Nonempty := Iff.rfl

/-- Every achievable total flow on the `qTot`-slice belongs to `feasibleFlows R qTot`. -/
theorem achievableTotalFlows_subset_feasibleFlows (lamHDV lamCRV qCRV qTot : ℝ)
    (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) :
    achievableTotalFlows lamHDV lamCRV qCRV qTot t ⊆ feasibleFlows R qTot := fun _ hq ↦ hq.1

/-- `achievableTotalFlows lamHDV lamCRV qCRV qTot t` coincides with the forward image of
`feasibleFlows R (qTot - qCRV)` under the set-valued total-flow operator `totalFlowAssign`. -/
theorem achievableTotalFlows_eq_biUnion_totalFlowAssign (lamHDV lamCRV qCRV qTot : ℝ)
    (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) :
    achievableTotalFlows lamHDV lamCRV qCRV qTot t =
      ⋃ h ∈ feasibleFlows R (qTot - qCRV), totalFlowAssign lamHDV lamCRV qCRV t h := by
  ext q
  simp only [mem_achievableTotalFlows_iff, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hq, f, hf_nonneg, hf_assign⟩
    refine ⟨q - f, ⟨hf_nonneg, ?_⟩, ?_⟩
    · rw [flowSum_sub, (mem_feasibleFlows_iff.mp hq).2,
        (mem_feasibleFlows_iff.mp (mem_routeFleetAssign_iff.mp hf_assign).1).2]
    · rw [mem_totalFlowAssign_iff, sub_sub_cancel]; exact hf_assign
  · rintro ⟨h, hh, hq_tot⟩
    have hf_assign : q - h ∈ routeFleetAssign lamHDV lamCRV qCRV t h :=
      mem_totalFlowAssign_iff.mp hq_tot
    have hf_feas : q - h ∈ feasibleFlows R qCRV := (mem_routeFleetAssign_iff.mp hf_assign).1
    have hq_eq : h + (q - h) = q := add_sub_cancel h q
    refine ⟨⟨?_, ?_⟩, q - h, ?_, ?_⟩
    · rw [← hq_eq]; exact (mem_feasibleFlows_iff.mp hh).1.add (mem_feasibleFlows_iff.mp hf_feas).1
    · rw [← hq_eq, flowSum_add, (mem_feasibleFlows_iff.mp hh).2,
        (mem_feasibleFlows_iff.mp hf_feas).2, sub_add_cancel]
    · rw [sub_sub_cancel]; exact (mem_feasibleFlows_iff.mp hh).1
    · rwa [sub_sub_cancel]

/-- For a continuous route delay `t`, nonempty route set `R`, and `0 ≤ qCRV ≤ qTot`, the
achievable total-flow slice `achievableTotalFlows lamHDV lamCRV qCRV qTot t` is nonempty. -/
theorem achievableTotalFlows_nonempty [Nonempty R] (lamHDV lamCRV : ℝ)
    {qCRV qTot : ℝ} (hqCRV : 0 ≤ qCRV) (hle : qCRV ≤ qTot)
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} (ht : Continuous t) :
    (achievableTotalFlows lamHDV lamCRV qCRV qTot t).Nonempty := by
  rw [achievableTotalFlows_eq_biUnion_totalFlowAssign]
  obtain ⟨h, hh⟩ := (feasibleFlows_nonempty_iff R (qTot - qCRV)).mpr (sub_nonneg.mpr hle)
  obtain ⟨f, hf⟩ := routeFleetAssign_nonempty hqCRV lamHDV lamCRV ht h
  exact ⟨h + f, mem_iUnion₂.mpr ⟨h, hh, mem_totalFlowAssign_iff_exists.mpr ⟨f, hf, rfl⟩⟩⟩

/-- Single-valued inverse fleet assignment operator `I - H⁻¹ : q ↦ qCRV` selecting the inverse fleet
route flow from `inverseCRVSet lamHDV lamCRV qCRV t q` when nonempty (and `0` outside the
achievable domain). -/
noncomputable def inverseCRVOp (lamHDV lamCRV qCRV : ℝ)
    (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) (q : EuclideanSpace ℝ R) :
    EuclideanSpace ℝ R := by
  classical
  exact if h : (inverseCRVSet lamHDV lamCRV qCRV t q).Nonempty then h.some else 0

theorem inverseCRVOp_def (lamHDV lamCRV qCRV : ℝ)
    (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) (q : EuclideanSpace ℝ R) :
    inverseCRVOp lamHDV lamCRV qCRV t q =
      @dite _ (inverseCRVSet lamHDV lamCRV qCRV t q).Nonempty (Classical.propDecidable _)
        (fun h ↦ h.some) (fun _ ↦ 0) := by
  classical
  rfl

/-- Whenever `inverseCRVSet lamHDV lamCRV qCRV t q` is nonempty, `inverseCRVOp` selects a member of
`inverseCRVSet lamHDV lamCRV qCRV t q`. -/
theorem inverseCRVOp_mem {lamHDV lamCRV qCRV : ℝ}
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} {q : EuclideanSpace ℝ R}
    (h : (inverseCRVSet lamHDV lamCRV qCRV t q).Nonempty) :
    inverseCRVOp lamHDV lamCRV qCRV t q ∈ inverseCRVSet lamHDV lamCRV qCRV t q := by
  classical
  change (if h' : (inverseCRVSet lamHDV lamCRV qCRV t q).Nonempty then h'.some else 0) ∈
    inverseCRVSet lamHDV lamCRV qCRV t q
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact h.some_mem

/-- On `achievableTotalFlows`, `inverseCRVOp` belongs to `inverseCRVSet`. -/
theorem inverseCRVOp_mem_of_mem_achievableTotalFlows {lamHDV lamCRV qCRV qTot : ℝ}
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} {q : EuclideanSpace ℝ R}
    (hq : q ∈ achievableTotalFlows lamHDV lamCRV qCRV qTot t) :
    inverseCRVOp lamHDV lamCRV qCRV t q ∈ inverseCRVSet lamHDV lamCRV qCRV t q :=
  inverseCRVOp_mem hq.2

@[simp]
theorem inverseCRVOp_of_not_nonempty {lamHDV lamCRV qCRV : ℝ}
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} {q : EuclideanSpace ℝ R}
    (h : ¬ (inverseCRVSet lamHDV lamCRV qCRV t q).Nonempty) :
    inverseCRVOp lamHDV lamCRV qCRV t q = 0 := by
  classical
  change (if h' : (inverseCRVSet lamHDV lamCRV qCRV t q).Nonempty then h'.some else 0) = 0
  rw [dite_eq_right_of_eq_false (eq_false h)]

/-- When `inverseCRVSet lamHDV lamCRV qCRV t q` is a subsingleton, `inverseCRVOp` recovers its
unique element `f`. -/
theorem inverseCRVOp_eq_of_subsingleton {lamHDV lamCRV qCRV : ℝ}
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} {q f : EuclideanSpace ℝ R}
    (hsub : (inverseCRVSet lamHDV lamCRV qCRV t q).Subsingleton)
    (hf : f ∈ inverseCRVSet lamHDV lamCRV qCRV t q) :
    inverseCRVOp lamHDV lamCRV qCRV t q = f :=
  hsub (inverseCRVOp_mem ⟨f, hf⟩) hf

/-- Single-valued inverse human-driven flow operator `H⁻¹ : q ↦ q - inverseCRVOp ... q`, coherently
paired with `inverseCRVOp` so that `inverseHDVOp ... q + inverseCRVOp ... q = q`. -/
noncomputable def inverseHDVOp (lamHDV lamCRV qCRV : ℝ)
    (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) (q : EuclideanSpace ℝ R) :
    EuclideanSpace ℝ R :=
  q - inverseCRVOp lamHDV lamCRV qCRV t q

theorem inverseHDVOp_def (lamHDV lamCRV qCRV : ℝ)
    (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) (q : EuclideanSpace ℝ R) :
    inverseHDVOp lamHDV lamCRV qCRV t q = q - inverseCRVOp lamHDV lamCRV qCRV t q := rfl

@[simp, grind =]
theorem inverseHDVOp_add_inverseCRVOp (lamHDV lamCRV qCRV : ℝ)
    (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) (q : EuclideanSpace ℝ R) :
    inverseHDVOp lamHDV lamCRV qCRV t q + inverseCRVOp lamHDV lamCRV qCRV t q = q :=
  sub_add_cancel q _

/-- Whenever `inverseHDVSet lamHDV lamCRV qCRV t q` is nonempty, `inverseHDVOp` selects a member of
`inverseHDVSet lamHDV lamCRV qCRV t q`. -/
theorem inverseHDVOp_mem {lamHDV lamCRV qCRV : ℝ}
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} {q : EuclideanSpace ℝ R}
    (h : (inverseHDVSet lamHDV lamCRV qCRV t q).Nonempty) :
    inverseHDVOp lamHDV lamCRV qCRV t q ∈ inverseHDVSet lamHDV lamCRV qCRV t q := by
  obtain ⟨h₀, hh₀⟩ := h
  rw [inverseHDVOp_def, ← mem_inverseCRVSet_iff_sub_mem_inverseHDVSet]
  exact inverseCRVOp_mem ⟨q - h₀, mem_inverseHDVSet_iff_sub_mem_inverseCRVSet.mp hh₀⟩

/-- On `achievableTotalFlows`, `inverseHDVOp` belongs to `inverseHDVSet`. -/
theorem inverseHDVOp_mem_of_mem_achievableTotalFlows {lamHDV lamCRV qCRV qTot : ℝ}
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} {q : EuclideanSpace ℝ R}
    (hq : q ∈ achievableTotalFlows lamHDV lamCRV qCRV qTot t) :
    inverseHDVOp lamHDV lamCRV qCRV t q ∈ inverseHDVSet lamHDV lamCRV qCRV t q := by
  rw [inverseHDVOp_def, ← mem_inverseCRVSet_iff_sub_mem_inverseHDVSet]
  exact inverseCRVOp_mem hq.2

/-- When `inverseHDVSet lamHDV lamCRV qCRV t q` is a subsingleton, `inverseHDVOp` recovers its
unique element `h`. -/
theorem inverseHDVOp_eq_of_subsingleton {lamHDV lamCRV qCRV : ℝ}
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} {q h : EuclideanSpace ℝ R}
    (hsub : (inverseHDVSet lamHDV lamCRV qCRV t q).Subsingleton)
    (hh : h ∈ inverseHDVSet lamHDV lamCRV qCRV t q) :
    inverseHDVOp lamHDV lamCRV qCRV t q = h :=
  hsub (inverseHDVOp_mem ⟨h, hh⟩) hh

/-- Bundled `ℝ≥0` Lipschitz constant for `inverseCRVOp` on `achievableTotalFlows` under
positive-definite `fderiv ℝ t`. -/
noncomputable def inverseLipConst (lamHDV lamCRV qCRV qTot : ℝ)
    (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) : ℝ≥0 :=
  Real.toNNReal
    ((((lamCRV - lamHDV) * qCRV + |lamHDV| * qTot) * hessianSupNorm qTot t +
        (|lamCRV| + |lamHDV|) * fderivSupNorm qTot t) /
      ((lamCRV - lamHDV) * rayleighModulus qTot t))

theorem inverseLipConst_def (lamHDV lamCRV qCRV qTot : ℝ)
    (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) :
    inverseLipConst lamHDV lamCRV qCRV qTot t =
      Real.toNNReal
        ((((lamCRV - lamHDV) * qCRV + |lamHDV| * qTot) * hessianSupNorm qTot t +
            (|lamCRV| + |lamHDV|) * fderivSupNorm qTot t) /
          ((lamCRV - lamHDV) * rayleighModulus qTot t)) := rfl

/-- On a nontrivial Euclidean route space with nonempty `feasibleFlows R qTot` and `0 ≤ qCRV`, the
coerced Lipschitz constant `(inverseLipConst lamHDV lamCRV qCRV qTot t : ℝ)` equals the exact
un-truncated ratio with strictly positive denominator `(lamCRV - lamHDV) * rayleighModulus qTot t`.
-/
theorem coe_inverseLipConst [Nontrivial (EuclideanSpace ℝ R)]
    {lamHDV lamCRV qCRV qTot : ℝ} (hlam : lamHDV < lamCRV) (hqCRV : 0 ≤ qCRV)
    (hne : (feasibleFlows R qTot).Nonempty)
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} (ht : ContDiff ℝ 2 t)
    (hpos : ∀ q ∈ feasibleFlows R qTot, IsPosDefOp (fderiv ℝ t q)) :
    (inverseLipConst lamHDV lamCRV qCRV qTot t : ℝ) =
      ((((lamCRV - lamHDV) * qCRV + |lamHDV| * qTot) * hessianSupNorm qTot t +
          (|lamCRV| + |lamHDV|) * fderivSupNorm qTot t) /
        ((lamCRV - lamHDV) * rayleighModulus qTot t)) := by
  obtain ⟨q₀, hq₀⟩ := hne
  have hqTot : 0 ≤ qTot := nonneg_of_mem_feasibleFlows hq₀
  have hL : 0 < lamCRV - lamHDV := sub_pos.mpr hlam
  have hρ : 0 < rayleighModulus qTot t :=
    rayleighModulus_pos ⟨q₀, hq₀⟩ (contDiff_one_of_two ht) hpos
  have hM1 : 0 ≤ fderivSupNorm qTot t := fderivSupNorm_nonneg qTot (contDiff_one_of_two ht)
  have hM2 : 0 ≤ hessianSupNorm qTot t := hessianSupNorm_nonneg qTot ht
  rw [inverseLipConst_def, Real.coe_toNNReal _ (by positivity)]

private lemma feasibleFlows_subsingleton_of_subsingleton [Subsingleton R] (qCRV : ℝ) :
    (feasibleFlows R qCRV).Subsingleton := fun f₁ hf₁ f₂ hf₂ ↦ by
  ext r
  have hsum : ∀ f : EuclideanSpace ℝ R, flowSum f = f.ofLp r := fun f ↦ by
    rw [flowSum_def, Finset.sum_eq_single r (fun r' _ hr' ↦ absurd (Subsingleton.elim r' r) hr')
      (fun h ↦ absurd (Finset.mem_univ r) h)]
  rw [← hsum f₁, ← hsum f₂, (mem_feasibleFlows_iff.mp hf₁).2, (mem_feasibleFlows_iff.mp hf₂).2]

private lemma exists_zeroSum_coercive_of_nontrivial [Nontrivial R] {qTot : ℝ}
    (hne : (feasibleFlows R qTot).Nonempty)
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} (ht : ContDiff ℝ 1 t)
    (hpos : ∀ q ∈ feasibleFlows R qTot, IsZeroSumPosDefOp (fderiv ℝ t q)) :
    ∃ ρ > 0, ∀ q ∈ feasibleFlows R qTot, ∀ g : EuclideanSpace ℝ R,
      flowSum g = 0 → ρ * ‖g‖ ^ 2 ≤ inner ℝ g (fderiv ℝ t q g) := by
  classical
  let Z : Set (EuclideanSpace ℝ R) :=
    Metric.sphere (0 : EuclideanSpace ℝ R) 1 ∩ {u | flowSum u = 0}
  have hZ_compact : IsCompact Z :=
    Metric.isCompact_of_isClosed_isBounded
      (Metric.isClosed_sphere.inter (isClosed_eq continuous_flowSum continuous_const))
      (Metric.isBounded_sphere.subset inter_subset_left)
  obtain ⟨r₁, r₂, hrne⟩ := exists_pair_ne R
  let v : EuclideanSpace ℝ R := EuclideanSpace.single r₁ 1 - EuclideanSpace.single r₂ 1
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun hv0 ↦ by
    have h1 : v.ofLp r₁ = 0 := by simp [hv0]
    simp [v, hrne] at h1
  have hv_Z : ‖v‖⁻¹ • v ∈ Z := ⟨by simp [norm_smul, inv_mul_cancel₀ hv_pos.ne'], by simp [v]⟩
  let ψ : EuclideanSpace ℝ R × EuclideanSpace ℝ R → ℝ := fun p ↦ inner ℝ p.2 (fderiv ℝ t p.1 p.2)
  obtain ⟨⟨q₀, u₀⟩, ⟨hq₀, hu₀_sph, hu₀_sum⟩, hmin⟩ :=
    ((isCompact_feasibleFlows R qTot).prod hZ_compact).exists_isMinOn
      (hne.prod ⟨‖v‖⁻¹ • v, hv_Z⟩) (continuous_rayleighPair ht).continuousOn
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
    have hnorm : ‖u₀‖ = 1 := by simpa [Metric.mem_sphere] using hu₀_sph
    simp [h0] at hnorm
  refine ⟨ψ (q₀, u₀), isZeroSumPosDefOp_iff.mp (hpos q₀ hq₀) u₀ hu₀_ne hu₀_sum, fun q hq g hg ↦ ?_⟩
  by_cases hg0 : g = 0
  · subst hg0; simp
  · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg0
    let u : EuclideanSpace ℝ R := ‖g‖⁻¹ • g
    have huZ : u ∈ Z := ⟨by simp [u, norm_smul, inv_mul_cancel₀ hg_pos.ne'], by simp [u, hg]⟩
    have hle : ψ (q₀, u₀) ≤ ψ (q, u) := isMinOn_iff.mp hmin (q, u) ⟨hq, huZ⟩
    have hψ_eq : ψ (q, u) = (‖g‖ ^ 2)⁻¹ * inner ℝ g (fderiv ℝ t q g) := by
      simp only [ψ, u, map_smul, real_inner_smul_left, real_inner_smul_right]; ring
    rw [hψ_eq] at hle
    have hsq_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos hg_pos
    calc ψ (q₀, u₀) * ‖g‖ ^ 2
        ≤ ((‖g‖ ^ 2)⁻¹ * inner ℝ g (fderiv ℝ t q g)) * ‖g‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hle hsq_pos.le
      _ = inner ℝ g (fderiv ℝ t q g) := by
          rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hsq_pos.ne', one_mul]

private lemma lipschitzOnWith_inverseHDVOp_of_crv {lamHDV lamCRV qCRV : ℝ}
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} {S : Set (EuclideanSpace ℝ R)} {K : ℝ≥0}
    (hK : LipschitzOnWith K (inverseCRVOp lamHDV lamCRV qCRV t) S) :
    LipschitzOnWith (1 + K) (inverseHDVOp lamHDV lamCRV qCRV t) S := by
  refine LipschitzOnWith.of_dist_le_mul fun q₁ hq₁ q₂ hq₂ ↦ ?_
  have hd := hK.dist_le_mul q₁ hq₁ q₂ hq₂
  simp only [dist_eq_norm] at hd ⊢
  have hsub : inverseHDVOp lamHDV lamCRV qCRV t q₁ - inverseHDVOp lamHDV lamCRV qCRV t q₂ =
      (q₁ - q₂) -
        (inverseCRVOp lamHDV lamCRV qCRV t q₁ - inverseCRVOp lamHDV lamCRV qCRV t q₂) := by
    simp only [inverseHDVOp_def]; abel
  calc ‖inverseHDVOp lamHDV lamCRV qCRV t q₁ - inverseHDVOp lamHDV lamCRV qCRV t q₂‖
        ≤ ‖q₁ - q₂‖ +
          ‖inverseCRVOp lamHDV lamCRV qCRV t q₁ - inverseCRVOp lamHDV lamCRV qCRV t q₂‖ := by
          rw [hsub]; exact norm_sub_le _ _
    _ ≤ ‖q₁ - q₂‖ + (K : ℝ) * ‖q₁ - q₂‖ := by gcongr
    _ = ↑(1 + K) * ‖q₁ - q₂‖ := by push_cast; ring

/-- Lipschitz stability of `inverseCRVOp` and `inverseHDVOp` on `achievableTotalFlows` under
zero-sum positive definiteness of `fderiv ℝ t` across `feasibleFlows R qTot`. -/
theorem exists_lipschitzOnWith_inverseOp_of_isZeroSumPosDefOp
    {lamHDV lamCRV : ℝ} (hlam : lamHDV < lamCRV) (qCRV qTot : ℝ)
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} (ht : ContDiff ℝ 2 t)
    (hpos : ∀ q ∈ feasibleFlows R qTot, IsZeroSumPosDefOp (fderiv ℝ t q)) :
    ∃ K : ℝ≥0,
      LipschitzOnWith K (inverseCRVOp lamHDV lamCRV qCRV t)
        (achievableTotalFlows lamHDV lamCRV qCRV qTot t) ∧
      LipschitzOnWith (1 + K) (inverseHDVOp lamHDV lamCRV qCRV t)
        (achievableTotalFlows lamHDV lamCRV qCRV qTot t) := by
  let S := achievableTotalFlows lamHDV lamCRV qCRV qTot t
  rcases S.eq_empty_or_nonempty with hemp | ⟨q₀, hq₀⟩
  · refine ⟨0, ?_, ?_⟩ <;> simp [S, hemp]
  · by_cases hsubR : Subsingleton R
    · have hK : LipschitzOnWith 0 (inverseCRVOp lamHDV lamCRV qCRV t) S :=
        LipschitzOnWith.of_dist_le_mul fun q₁ hq₁ q₂ hq₂ ↦ by
          have heq := feasibleFlows_subsingleton_of_subsingleton qCRV
            (mem_routeFleetAssign_iff.mp (inverseCRVOp_mem_of_mem_achievableTotalFlows hq₁).2).1
            (mem_routeFleetAssign_iff.mp (inverseCRVOp_mem_of_mem_achievableTotalFlows hq₂).2).1
          simp [heq]
      exact ⟨0, hK, lipschitzOnWith_inverseHDVOp_of_crv hK⟩
    · have hnt : Nontrivial R := not_subsingleton_iff_nontrivial.mp hsubR
      obtain ⟨ρ, hρ, hcoerc⟩ :=
        exists_zeroSum_coercive_of_nontrivial ⟨q₀, hq₀.1⟩ (contDiff_one_of_two ht) hpos
      obtain ⟨f₀, hf₀⟩ := hq₀.2
      have hqCRV : 0 ≤ qCRV := nonneg_of_mem_feasibleFlows (mem_routeFleetAssign_iff.mp hf₀.2).1
      have hqTot : 0 ≤ qTot := nonneg_of_mem_feasibleFlows hq₀.1
      have hL : 0 < lamCRV - lamHDV := sub_pos.mpr hlam
      have hM1 : 0 ≤ fderivSupNorm qTot t := fderivSupNorm_nonneg qTot (contDiff_one_of_two ht)
      have hM2 : 0 ≤ hessianSupNorm qTot t := hessianSupNorm_nonneg qTot ht
      let c : ℝ :=
        ((((lamCRV - lamHDV) * qCRV + |lamHDV| * qTot) * hessianSupNorm qTot t +
            (|lamCRV| + |lamHDV|) * fderivSupNorm qTot t) /
          ((lamCRV - lamHDV) * ρ))
      let K : ℝ≥0 := ⟨c, by positivity⟩
      have hK_crv : LipschitzOnWith K (inverseCRVOp lamHDV lamCRV qCRV t) S := by
        refine LipschitzOnWith.of_dist_le_mul fun q₁ hq₁ q₂ hq₂ ↦ ?_
        have hf₁ := inverseCRVOp_mem_of_mem_achievableTotalFlows hq₁
        have hf₂ := inverseCRVOp_mem_of_mem_achievableTotalFlows hq₂
        rw [dist_eq_norm, dist_eq_norm]
        exact norm_sub_le_of_mem_localRouteFleetAssign_sub hlam hρ ht hcoerc hq₁.1 hq₂.1
          (routeFleetAssign_subset_localRouteFleetAssign _ _ _ _ _ hf₁.2)
          (routeFleetAssign_subset_localRouteFleetAssign _ _ _ _ _ hf₂.2)
      exact ⟨K, hK_crv, lipschitzOnWith_inverseHDVOp_of_crv hK_crv⟩

/-- Lipschitz continuity of `inverseCRVOp` (`I - H⁻¹ : q ↦ qCRV`) on `achievableTotalFlows` with
explicit constant `inverseLipConst lamHDV lamCRV qCRV qTot t`. -/
theorem lipschitzOnWith_inverseCRVOp {lamHDV lamCRV : ℝ} (hlam : lamHDV < lamCRV)
    (qCRV qTot : ℝ) {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} (ht : ContDiff ℝ 2 t)
    (hpos : ∀ q ∈ feasibleFlows R qTot, IsPosDefOp (fderiv ℝ t q)) :
    LipschitzOnWith (inverseLipConst lamHDV lamCRV qCRV qTot t)
      (inverseCRVOp lamHDV lamCRV qCRV t)
      (achievableTotalFlows lamHDV lamCRV qCRV qTot t) := by
  refine LipschitzOnWith.of_dist_le_mul fun q₁ hq₁ q₂ hq₂ ↦ ?_
  by_cases hsubR : Subsingleton R
  · have heq := feasibleFlows_subsingleton_of_subsingleton qCRV
      (mem_routeFleetAssign_iff.mp (inverseCRVOp_mem_of_mem_achievableTotalFlows hq₁).2).1
      (mem_routeFleetAssign_iff.mp (inverseCRVOp_mem_of_mem_achievableTotalFlows hq₂).2).1
    rw [heq, dist_self]; positivity
  · classical
    have hntR : Nontrivial R := not_subsingleton_iff_nontrivial.mp hsubR
    obtain ⟨r₁, _, _⟩ := exists_pair_ne R
    have hntE : Nontrivial (EuclideanSpace ℝ R) :=
      ⟨⟨0, EuclideanSpace.single r₁ 1, fun h0 ↦ by
        have h1 := congrArg (fun v : EuclideanSpace ℝ R ↦ v.ofLp r₁) h0; simp at h1⟩⟩
    have hf₁ := inverseCRVOp_mem_of_mem_achievableTotalFlows hq₁
    have hf₂ := inverseCRVOp_mem_of_mem_achievableTotalFlows hq₂
    have hqCRV : 0 ≤ qCRV := nonneg_of_mem_feasibleFlows (mem_routeFleetAssign_iff.mp hf₁.2).1
    rw [dist_eq_norm, dist_eq_norm, coe_inverseLipConst hlam hqCRV ⟨q₁, hq₁.1⟩ ht hpos]
    exact norm_sub_le_of_mem_inverseCRVSet hlam ht hpos hq₁.1 hq₂.1 hf₁ hf₂

/-- Lipschitz continuity of `inverseHDVOp` (`H⁻¹ : q ↦ qHDV`) on `achievableTotalFlows` with
explicit constant `1 + inverseLipConst lamHDV lamCRV qCRV qTot t`. -/
theorem lipschitzOnWith_inverseHDVOp {lamHDV lamCRV : ℝ} (hlam : lamHDV < lamCRV)
    (qCRV qTot : ℝ) {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} (ht : ContDiff ℝ 2 t)
    (hpos : ∀ q ∈ feasibleFlows R qTot, IsPosDefOp (fderiv ℝ t q)) :
    LipschitzOnWith (1 + inverseLipConst lamHDV lamCRV qCRV qTot t)
      (inverseHDVOp lamHDV lamCRV qCRV t)
      (achievableTotalFlows lamHDV lamCRV qCRV qTot t) :=
  lipschitzOnWith_inverseHDVOp_of_crv (lipschitzOnWith_inverseCRVOp hlam qCRV qTot ht hpos)

/-- Continuity of the inverse fleet assignment operator `inverseCRVOp` (`I - H⁻¹ : q ↦ qCRV`) on
`achievableTotalFlows` under zero-sum positive definiteness of `fderiv ℝ t`. -/
theorem continuousOn_inverseCRVOp_of_isZeroSumPosDefOp {lamHDV lamCRV : ℝ}
    (hlam : lamHDV < lamCRV) (qCRV qTot : ℝ)
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} (ht : ContDiff ℝ 2 t)
    (hpos : ∀ q ∈ feasibleFlows R qTot, IsZeroSumPosDefOp (fderiv ℝ t q)) :
    ContinuousOn (inverseCRVOp lamHDV lamCRV qCRV t)
      (achievableTotalFlows lamHDV lamCRV qCRV qTot t) :=
  (exists_lipschitzOnWith_inverseOp_of_isZeroSumPosDefOp
    hlam qCRV qTot ht hpos).choose_spec.1.continuousOn

/-- Continuity of the inverse human-driven flow operator `inverseHDVOp` (`H⁻¹ : q ↦ qHDV`) on
`achievableTotalFlows` under zero-sum positive definiteness of `fderiv ℝ t`. -/
theorem continuousOn_inverseHDVOp_of_isZeroSumPosDefOp {lamHDV lamCRV : ℝ}
    (hlam : lamHDV < lamCRV) (qCRV qTot : ℝ)
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} (ht : ContDiff ℝ 2 t)
    (hpos : ∀ q ∈ feasibleFlows R qTot, IsZeroSumPosDefOp (fderiv ℝ t q)) :
    ContinuousOn (inverseHDVOp lamHDV lamCRV qCRV t)
      (achievableTotalFlows lamHDV lamCRV qCRV qTot t) :=
  (exists_lipschitzOnWith_inverseOp_of_isZeroSumPosDefOp
    hlam qCRV qTot ht hpos).choose_spec.2.continuousOn

/-- Continuity of the inverse fleet assignment operator `inverseCRVOp` (`I - H⁻¹ : q ↦ qCRV`) on
the total-flow slice `achievableTotalFlows` for `C²` delays with positive-definite `fderiv ℝ t` and
`lamHDV < lamCRV`. -/
theorem continuousOn_inverseCRVOp {lamHDV lamCRV : ℝ} (hlam : lamHDV < lamCRV)
    (qCRV qTot : ℝ) {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} (ht : ContDiff ℝ 2 t)
    (hpos : ∀ q ∈ feasibleFlows R qTot, IsPosDefOp (fderiv ℝ t q)) :
    ContinuousOn (inverseCRVOp lamHDV lamCRV qCRV t)
      (achievableTotalFlows lamHDV lamCRV qCRV qTot t) :=
  (lipschitzOnWith_inverseCRVOp hlam qCRV qTot ht hpos).continuousOn

/-- Continuity of the inverse human-driven flow operator `inverseHDVOp` (`H⁻¹ : q ↦ qHDV`) on the
total-flow slice `achievableTotalFlows` for `C²` delays with positive-definite `fderiv ℝ t` and
`lamHDV < lamCRV`. -/
theorem continuousOn_inverseHDVOp {lamHDV lamCRV : ℝ} (hlam : lamHDV < lamCRV)
    (qCRV qTot : ℝ) {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} (ht : ContDiff ℝ 2 t)
    (hpos : ∀ q ∈ feasibleFlows R qTot, IsPosDefOp (fderiv ℝ t q)) :
    ContinuousOn (inverseHDVOp lamHDV lamCRV qCRV t)
      (achievableTotalFlows lamHDV lamCRV qCRV qTot t) :=
  (lipschitzOnWith_inverseHDVOp hlam qCRV qTot ht hpos).continuousOn

private noncomputable def diagScaleMap (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ toLp 2 (fun i ↦ (1 + 2 * q.ofLp i) * v.ofLp i)
      map_add' := fun u v ↦ by ext i; simp [mul_add]
      map_smul' := fun c v ↦ by ext i; simp; ring }

private lemma quadratic_indep_fderiv (q : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (indepLinkDelayVec (fun _ : Fin 2 ↦ fun x : ℝ ↦ 1 + x + x ^ 2))
      (diagScaleMap q) q := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro i; rw [hasFDerivWithinAt_univ]
  have hcoord : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (indepLinkDelayVec (fun _ : Fin 2 ↦ fun x : ℝ ↦ 1 + x + x ^ 2) x).ofLp i) =
      fun x ↦ 1 + (EuclideanSpace.proj i) x + ((EuclideanSpace.proj i) x) ^ 2 := by ext x; simp
  rw [hcoord]
  have hp : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (EuclideanSpace.proj (𝕜 := ℝ) i) x)
      (EuclideanSpace.proj (𝕜 := ℝ) i) q := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  convert (hp.const_add (1 : ℝ)).add (hp.pow 2) using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply, add_apply, smul_apply]
  have h1 : (diagScaleMap q v).ofLp i = (1 + 2 * q.ofLp i) * v.ofLp i := rfl
  have h2 : (EuclideanSpace.proj (𝕜 := ℝ) i) q = q.ofLp i := rfl
  have h3 : (EuclideanSpace.proj (𝕜 := ℝ) i) v = v.ofLp i := rfl
  change (diagScaleMap q v).ofLp i =
    (EuclideanSpace.proj (𝕜 := ℝ) i) v +
      ((2 : ℕ) • ((EuclideanSpace.proj (𝕜 := ℝ) i) q) ^ (2 - 1)) •
        (EuclideanSpace.proj (𝕜 := ℝ) i) v
  rw [h1, h2, h3]; simp [smul_eq_mul]; ring

/-- Concrete two-route malicious-strategy example illustrating that `inverseCRVOp` and
`inverseHDVOp` are continuous on a nonempty achievable total-flow slice even when the forward
operator `routeFleetAssign (-1) 0 50 t` switches discontinuously at `!₂[25, 25]`. -/
theorem malicious_switching_continuous_inverse :
    let t := indepLinkDelayVec (fun _ : Fin 2 ↦ fun x : ℝ ↦ 1 + x + x ^ 2)
    routeFleetAssign (-1) 0 50 t !₂[25, 25] = {!₂[50, 0], !₂[0, 50]} ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ 25 →
        routeFleetAssign (-1) 0 50 t !₂[25 + ε, 25 - ε] = {!₂[50, 0]}) ∧
      (∀ ε : ℝ, ε < 0 → -25 ≤ ε →
        routeFleetAssign (-1) 0 50 t !₂[25 + ε, 25 - ε] = {!₂[0, 50]}) ∧
      (achievableTotalFlows (-1) 0 50 100 t).Nonempty ∧
      ContinuousOn (inverseCRVOp (-1) 0 50 t) (achievableTotalFlows (-1) 0 50 100 t) ∧
      ContinuousOn (inverseHDVOp (-1) 0 50 t) (achievableTotalFlows (-1) 0 50 100 t) := by
  intro t
  have ht_c2 : ContDiff ℝ 2 t := by
    rw [contDiff_euclidean]
    intro i
    have hcoord : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (t x).ofLp i) =
        fun x ↦ 1 + (EuclideanSpace.proj i) x + ((EuclideanSpace.proj i) x) ^ 2 := by
      ext x; simp [t]
    rw [hcoord]
    have hproj : ContDiff ℝ 2 (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 2) → ℝ) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    exact (contDiff_const.add hproj).add (hproj.pow 2)
  have hpos : ∀ q ∈ feasibleFlows (Fin 2) 100, IsPosDefOp (fderiv ℝ t q) := by
    intro q hq
    rw [(quadratic_indep_fderiv q).fderiv, isPosDefOp_iff]
    intro v hv
    have hinner : inner ℝ v (diagScaleMap q v) =
        ∑ i : Fin 2, (1 + 2 * q.ofLp i) * (v.ofLp i) ^ 2 := by
      simp [PiLp.inner_apply, diagScaleMap]; ring_nf
    rw [hinner]
    have hq_nonneg : ∀ i, 0 ≤ q.ofLp i := (mem_feasibleFlows_iff.mp hq).1
    obtain ⟨i₀, hi₀⟩ : ∃ i, v.ofLp i ≠ 0 := by
      by_contra hnone; push Not at hnone; exact hv (PiLp.ext hnone)
    exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (by linarith [hq_nonneg i]) (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (by linarith [hq_nonneg i₀]) (sq_pos_of_ne_zero hi₀)⟩
  have hc0_feas : (!₂[50, 0] : EuclideanSpace ℝ (Fin 2)) ∈ feasibleFlows (Fin 2) 50 := by
    rw [mem_feasibleFlows_iff, isNonnegFlow_iff, Fin.forall_fin_two, flowSum_def, Fin.sum_univ_two]
    norm_num
  have hc1_feas : (!₂[0, 50] : EuclideanSpace ℝ (Fin 2)) ∈ feasibleFlows (Fin 2) 50 := by
    rw [mem_feasibleFlows_iff, isNonnegFlow_iff, Fin.forall_fin_two, flowSum_def, Fin.sum_univ_two]
    norm_num
  have hdiff_id : ∀ (ε : ℝ) (f : EuclideanSpace ℝ (Fin 2)), f ∈ feasibleFlows (Fin 2) 50 →
      fleetObj (-1) 0 t !₂[25 + ε, 25 - ε] f -
        fleetObj (-1) 0 t !₂[25 + ε, 25 - ε] !₂[50, 0] =
        f.ofLp 1 * (50 * (50 - f.ofLp 1) + 302 * ε) := fun ε f hf ↦ by
    have hsum : f.ofLp 0 + f.ofLp 1 = 50 := by
      simpa [flowSum_def, Fin.sum_univ_two] using (mem_feasibleFlows_iff.mp hf).2
    have hf0 : f.ofLp 0 = 50 - f.ofLp 1 := by linarith
    simp only [fleetObj_eq_sum, Fin.sum_univ_two, t, indepLinkDelayVec_ofLp_apply,
      PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hf0]; ring
  have hdiff_id' : ∀ (ε : ℝ) (f : EuclideanSpace ℝ (Fin 2)), f ∈ feasibleFlows (Fin 2) 50 →
      fleetObj (-1) 0 t !₂[25 + ε, 25 - ε] f -
        fleetObj (-1) 0 t !₂[25 + ε, 25 - ε] !₂[0, 50] =
        f.ofLp 0 * (50 * (50 - f.ofLp 0) - 302 * ε) := fun ε f hf ↦ by
    have hsum : f.ofLp 0 + f.ofLp 1 = 50 := by
      simpa [flowSum_def, Fin.sum_univ_two] using (mem_feasibleFlows_iff.mp hf).2
    have hf1 : f.ofLp 1 = 50 - f.ofLp 0 := by linarith
    simp only [fleetObj_eq_sum, Fin.sum_univ_two, t, indepLinkDelayVec_ofLp_apply,
      PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hf1]; ring
  refine ⟨?_, ?_, ?_,
    achievableTotalFlows_nonempty (-1) 0 (by norm_num) (by norm_num) ht_c2.continuous,
    continuousOn_inverseCRVOp neg_one_lt_zero 50 100 ht_c2 hpos,
    continuousOn_inverseHDVOp neg_one_lt_zero 50 100 ht_c2 hpos⟩
  · ext f
    simp only [mem_routeFleetAssign_iff_forall, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hf, hmin⟩
      have hsum : f.ofLp 0 + f.ofLp 1 = 50 := by
        simpa [flowSum_def, Fin.sum_univ_two] using (mem_feasibleFlows_iff.mp hf).2
      have hle := hmin !₂[50, 0] hc0_feas
      have hdiff := hdiff_id 0 f hf
      simp only [add_zero, sub_zero, mul_zero] at hdiff
      have hrem : 0 ≤ 50 - f.ofLp 1 := by linarith [(mem_feasibleFlows_iff.mp hf).1 0]
      have hprod_ge : 0 ≤ f.ofLp 1 * (50 * (50 - f.ofLp 1)) :=
        mul_nonneg ((mem_feasibleFlows_iff.mp hf).1 1) (by positivity)
      rcases mul_eq_zero.mp (le_antisymm (by linarith) hprod_ge) with hf1_0 | h50_0
      · left; ext i; fin_cases i <;> simp <;> linarith
      · right; ext i; fin_cases i <;> simp <;> linarith
    · rintro (rfl | rfl)
      · refine ⟨hc0_feas, fun f' hf' ↦ ?_⟩
        have hsum' : f'.ofLp 0 + f'.ofLp 1 = 50 := by
          simpa [flowSum_def, Fin.sum_univ_two] using (mem_feasibleFlows_iff.mp hf').2
        have hdiff := hdiff_id 0 f' hf'
        simp only [add_zero, sub_zero, mul_zero] at hdiff
        have hrem : 0 ≤ 50 - f'.ofLp 1 := by linarith [(mem_feasibleFlows_iff.mp hf').1 0]
        have hnonneg : 0 ≤ f'.ofLp 1 * (50 * (50 - f'.ofLp 1)) :=
          mul_nonneg ((mem_feasibleFlows_iff.mp hf').1 1) (by positivity)
        linarith
      · refine ⟨hc1_feas, fun f' hf' ↦ ?_⟩
        have hsum' : f'.ofLp 0 + f'.ofLp 1 = 50 := by
          simpa [flowSum_def, Fin.sum_univ_two] using (mem_feasibleFlows_iff.mp hf').2
        have hdiff := hdiff_id' 0 f' hf'
        simp only [add_zero, sub_zero, mul_zero] at hdiff
        have hrem : 0 ≤ 50 - f'.ofLp 0 := by linarith [(mem_feasibleFlows_iff.mp hf').1 1]
        have hnonneg : 0 ≤ f'.ofLp 0 * (50 * (50 - f'.ofLp 0)) :=
          mul_nonneg ((mem_feasibleFlows_iff.mp hf').1 0) (by positivity)
        linarith
  · intro ε hε _
    ext f
    simp only [mem_routeFleetAssign_iff_forall, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hf, hmin⟩
      have hsum : f.ofLp 0 + f.ofLp 1 = 50 := by
        simpa [flowSum_def, Fin.sum_univ_two] using (mem_feasibleFlows_iff.mp hf).2
      have hle := hmin !₂[50, 0] hc0_feas
      have hdiff := hdiff_id ε f hf
      have hrem : 0 ≤ 50 - f.ofLp 1 := by linarith [(mem_feasibleFlows_iff.mp hf).1 0]
      have hf1_0 : f.ofLp 1 = 0 := by
        by_contra hne
        have hpos_prod : 0 < f.ofLp 1 * (50 * (50 - f.ofLp 1) + 302 * ε) :=
          mul_pos (lt_of_le_of_ne ((mem_feasibleFlows_iff.mp hf).1 1) (Ne.symm hne)) (by linarith)
        linarith
      ext i; fin_cases i <;> simp <;> linarith
    · rintro rfl
      refine ⟨hc0_feas, fun f' hf' ↦ ?_⟩
      have hsum' : f'.ofLp 0 + f'.ofLp 1 = 50 := by
        simpa [flowSum_def, Fin.sum_univ_two] using (mem_feasibleFlows_iff.mp hf').2
      have hdiff := hdiff_id ε f' hf'
      have hrem : 0 ≤ 50 - f'.ofLp 1 := by linarith [(mem_feasibleFlows_iff.mp hf').1 0]
      have hnonneg : 0 ≤ f'.ofLp 1 * (50 * (50 - f'.ofLp 1) + 302 * ε) :=
        mul_nonneg ((mem_feasibleFlows_iff.mp hf').1 1) (by linarith)
      linarith
  · intro ε hε _
    ext f
    simp only [mem_routeFleetAssign_iff_forall, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hf, hmin⟩
      have hsum : f.ofLp 0 + f.ofLp 1 = 50 := by
        simpa [flowSum_def, Fin.sum_univ_two] using (mem_feasibleFlows_iff.mp hf).2
      have hle := hmin !₂[0, 50] hc1_feas
      have hdiff := hdiff_id' ε f hf
      have hrem : 0 ≤ 50 - f.ofLp 0 := by linarith [(mem_feasibleFlows_iff.mp hf).1 1]
      have hf0_0 : f.ofLp 0 = 0 := by
        by_contra hne
        have hpos_prod : 0 < f.ofLp 0 * (50 * (50 - f.ofLp 0) - 302 * ε) :=
          mul_pos (lt_of_le_of_ne ((mem_feasibleFlows_iff.mp hf).1 0) (Ne.symm hne)) (by linarith)
        linarith
      ext i; fin_cases i <;> simp <;> linarith
    · rintro rfl
      refine ⟨hc1_feas, fun f' hf' ↦ ?_⟩
      have hsum' : f'.ofLp 0 + f'.ofLp 1 = 50 := by
        simpa [flowSum_def, Fin.sum_univ_two] using (mem_feasibleFlows_iff.mp hf').2
      have hdiff := hdiff_id' ε f' hf'
      have hrem : 0 ≤ 50 - f'.ofLp 0 := by linarith [(mem_feasibleFlows_iff.mp hf').1 1]
      have hnonneg : 0 ≤ f'.ofLp 0 * (50 * (50 - f'.ofLp 0) - 302 * ε) :=
        mul_nonneg ((mem_feasibleFlows_iff.mp hf').1 0) (by linarith)
      linarith

end InverseContinuity

end Papers.arxiv_2506_22966
