module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Razvan C Fetecau, Hansol Park, Vishnu
   Vaidya, "Global energy minimizers for a diffusion-aggregation model on sphere",
   arXiv:2509.23227, https://arxiv.org/abs/2509.23227, DOI:
   https://doi.org/10.1088/1361-6544/ae6961. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_23227.CanonicalProfiles
public import Papers.arxiv_2509_23227.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2509_23227.AppendixAB
import Papers.arxiv_2509_23227.AppendixC
import Papers.arxiv_2509_23227.AppendixD
import Papers.arxiv_2509_23227.SphereZonal
import Papers.arxiv_2509_23227.UniformStability

/-!
# Critical Points, Rotational Symmetry, and Bregman Lower Bound

Variational characterization and global energy minimization structure on $\mathbb{S}^d$ under
standard Lean axioms: measure- and density-level global minimizer equivalence, strict-convexity
rotational symmetry of global minimizers, directional first variation along convex combinations,
full Karush-Kuhn-Tucker / Euler-Lagrange characterization of equilibria, equivalence with the
canonical profile family `canonicalProfile`, and the moment-constrained Bregman lower bound
$E[\rho] \ge E[\rho_*(\cdot; s, x_0)]$.

## Main declarations

* `IsGlobalMinimizer`, `IsMeasureGlobalMinimizer`, `isMeasureGlobalMinimizer_densityMeasure_iff`,
  `freeEnergy_nonneg`, `integrable_rpow_of_isGlobalMinimizer`, `isGlobalMinimizer_iff_freeEnergy`
* `isGlobalMinimizer_rotation_invariant`
* `hasDerivWithinAt_freeEnergy_convex_combo`, `isGlobalMinimizer_implies_isEquilibrium`,
  `isEquilibrium_iff_exists_kkt`, `isEquilibrium_iff_canonicalProfile`
* `freeEnergy_ge_canonicalProfile`

## Source correspondence

* `arXiv:2509.23227`, `main.tex`: `\label{energy-sphere}`, `\label{eqn:system-cs-mg1}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_23227

open MeasureTheory Metric Set Filter
open scoped ENNReal RealInnerProductSpace Topology Interval

/-! ### Global energy minimizers on densities and absolutely continuous measures -/

/-- Global minimizer of `extFreeEnergy d m κ` over $\mathcal{P}_{\mathrm{ac}}(\mathbb{S}^d)$. -/
def IsGlobalMinimizer (d : ℕ) (m κ : ℝ) (ρ : UnitSphere d → ℝ) : Prop :=
  IsProbDensity d ρ ∧
    ∀ ν : UnitSphere d → ℝ, IsProbDensity d ν → extFreeEnergy d m κ ρ ≤ extFreeEnergy d m κ ν

/-- Definitional unfolding of `IsGlobalMinimizer`. -/
@[simp]
theorem isGlobalMinimizer_iff {d : ℕ} {m κ : ℝ} {ρ : UnitSphere d → ℝ} :
    IsGlobalMinimizer d m κ ρ ↔
      IsProbDensity d ρ ∧
        ∀ ν : UnitSphere d → ℝ, IsProbDensity d ν →
          extFreeEnergy d m κ ρ ≤ extFreeEnergy d m κ ν := by rfl

/-- Global minimizer of the extended free energy over absolutely continuous probability measures
on $\mathbb{S}^d$. -/
def IsMeasureGlobalMinimizer (d : ℕ) (m κ : ℝ) (μ : Measure (UnitSphere d)) : Prop :=
  IsProbabilityMeasure μ ∧ μ ≪ sphereMeasure d ∧
    ∀ ν : Measure (UnitSphere d), IsProbabilityMeasure ν → ν ≪ sphereMeasure d →
      extMeasureFreeEnergy d m κ μ ≤ extMeasureFreeEnergy d m κ ν

/-- Definitional unfolding of `IsMeasureGlobalMinimizer`. -/
@[simp]
theorem isMeasureGlobalMinimizer_iff {d : ℕ} {m κ : ℝ} {μ : Measure (UnitSphere d)} :
    IsMeasureGlobalMinimizer d m κ μ ↔
      IsProbabilityMeasure μ ∧ μ ≪ sphereMeasure d ∧
        ∀ ν : Measure (UnitSphere d), IsProbabilityMeasure ν → ν ≪ sphereMeasure d →
          extMeasureFreeEnergy d m κ μ ≤ extMeasureFreeEnergy d m κ ν := by rfl

/-- Equivalence between measure-level global minimization for $\rho\,\mathrm{d}S$ and
density-level global minimization for $\rho$. -/
theorem isMeasureGlobalMinimizer_densityMeasure_iff {d : ℕ} {m κ : ℝ} {ρ : UnitSphere d → ℝ}
    (hρ : IsProbDensity d ρ) :
    IsMeasureGlobalMinimizer d m κ (densityMeasure d ρ) ↔ IsGlobalMinimizer d m κ ρ := by
  rw [isMeasureGlobalMinimizer_iff, isGlobalMinimizer_iff]
  refine ⟨fun ⟨_, _, hmin⟩ ↦ ⟨hρ, fun ν hν ↦ ?_⟩,
    fun ⟨_, hmin⟩ ↦ ⟨isProbabilityMeasure_densityMeasure hρ,
      absolutelyContinuous_densityMeasure ρ, fun ν hν_prob hν_ac ↦ ?_⟩⟩
  · have h := hmin (densityMeasure d ν) (isProbabilityMeasure_densityMeasure hν)
      (absolutelyContinuous_densityMeasure ν)
    rwa [extMeasureFreeEnergy_densityMeasure hρ, extMeasureFreeEnergy_densityMeasure hν] at h
  · rw [extMeasureFreeEnergy_densityMeasure hρ, extMeasureFreeEnergy_def]
    exact hmin _ (isProbDensity_rnDeriv_of_absolutelyContinuous hν_ac)

/-- Nonnegativity of `freeEnergy d m κ ρ` for $m > 1$, $\kappa \ge 0$, and any probability density
$\rho$ on $\mathbb{S}^d$. -/
theorem freeEnergy_nonneg {d : ℕ} {m κ : ℝ} (hm : 1 < m) (hκ0 : 0 ≤ κ)
    {ρ : UnitSphere d → ℝ} (hρ : IsProbDensity d ρ) :
    0 ≤ freeEnergy d m κ ρ := by
  rw [freeEnergy_eq_entropy_sub_centerOfMass_sq hρ]
  have hint_nn : 0 ≤ ∫ x, ρ x ^ m ∂sphereMeasure d :=
    integral_nonneg_of_ae ((isProbDensity_iff.mp hρ).2.1.mono fun _ hx ↦ Real.rpow_nonneg hx m)
  have hcm := norm_centerOfMass_le_one hρ
  have h1 : 0 ≤ (1 / (m - 1)) * ∫ x, ρ x ^ m ∂sphereMeasure d :=
    mul_nonneg (one_div_nonneg.mpr (sub_pos.mpr hm).le) hint_nn
  have h2 : 0 ≤ -(κ / 2) * ‖centerOfMass d ρ‖ ^ 2 + κ / 2 := by
    have hsq : ‖centerOfMass d ρ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (centerOfMass d ρ)]
    nlinarith
  linarith

/-- Every global minimizer of `extFreeEnergy` ($m > 1$, $\kappa \ge 0$) belongs to $L^m$. -/
theorem integrable_rpow_of_isGlobalMinimizer {d : ℕ} {m κ : ℝ} (hm : 1 < m) (hκ0 : 0 ≤ κ)
    {ρ : UnitSphere d → ℝ} (hmin : IsGlobalMinimizer d m κ ρ) :
    Integrable (fun x ↦ ρ x ^ m) (sphereMeasure d) := by
  by_contra hnot
  have htop := extFreeEnergy_eq_top_of_not_integrable (κ := κ) hm hmin.1 hnot
  have hle := hmin.2 (uniformDensity d) (isProbDensity_uniformDensity d)
  rw [htop, extFreeEnergy_eq_ofReal_freeEnergy hm hκ0 (isProbDensity_uniformDensity d)
    (by rw [uniformDensity_def]; exact integrable_const _)] at hle
  exact not_lt_of_ge hle ENNReal.ofReal_lt_top

/-- Characterization of `IsGlobalMinimizer` via `freeEnergy` on $L^m$-integrable probability
densities for $m > 1$ and $\kappa \ge 0$. -/
theorem isGlobalMinimizer_iff_freeEnergy {d : ℕ} {m κ : ℝ} (hm : 1 < m) (hκ0 : 0 ≤ κ)
    {ρ : UnitSphere d → ℝ} :
    IsGlobalMinimizer d m κ ρ ↔
      IsProbDensity d ρ ∧ Integrable (fun x ↦ ρ x ^ m) (sphereMeasure d) ∧
        ∀ ν : UnitSphere d → ℝ, IsProbDensity d ν →
          Integrable (fun x ↦ ν x ^ m) (sphereMeasure d) →
          freeEnergy d m κ ρ ≤ freeEnergy d m κ ν := by
  refine ⟨fun hmin ↦ ?_, fun ⟨hρ, hρm, hmin⟩ ↦ ⟨hρ, fun ν hν ↦ ?_⟩⟩
  · have hρm := integrable_rpow_of_isGlobalMinimizer hm hκ0 hmin
    refine ⟨hmin.1, hρm, fun ν hν hνm ↦ ?_⟩
    have hle := hmin.2 ν hν
    rw [extFreeEnergy_eq_ofReal_freeEnergy hm hκ0 hmin.1 hρm,
      extFreeEnergy_eq_ofReal_freeEnergy hm hκ0 hν hνm] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (freeEnergy_nonneg hm hκ0 hν)).mp hle
  · by_cases hνm : Integrable (fun x ↦ ν x ^ m) (sphereMeasure d)
    · rw [extFreeEnergy_eq_ofReal_freeEnergy hm hκ0 hρ hρm,
        extFreeEnergy_eq_ofReal_freeEnergy hm hκ0 hν hνm]
      exact ENNReal.ofReal_le_ofReal (hmin ν hν hνm)
    · rw [extFreeEnergy_eq_top_of_not_integrable (κ := κ) hm hν hνm]
      exact le_top

/-- A.e.-congruence invariance of `IsGlobalMinimizer`. -/
theorem isGlobalMinimizer_congr_ae {d : ℕ} {m κ : ℝ} {ρ₁ ρ₂ : UnitSphere d → ℝ}
    (hae : ρ₁ =ᵐ[sphereMeasure d] ρ₂) :
    IsGlobalMinimizer d m κ ρ₁ ↔ IsGlobalMinimizer d m κ ρ₂ := by
  have hprob : IsProbDensity d ρ₁ ↔ IsProbDensity d ρ₂ := by
    simp only [isProbDensity_iff]
    exact ⟨fun ⟨hi, hnn, hm⟩ ↦ ⟨hi.congr hae, hnn.congr (hae.mono fun _ h ↦ by simp [h]),
        (integral_congr_ae hae.symm).trans hm⟩,
      fun ⟨hi, hnn, hm⟩ ↦ ⟨hi.congr hae.symm, hnn.congr (hae.mono fun _ h ↦ by simp [h]),
        (integral_congr_ae hae).trans hm⟩⟩
  have he := extFreeEnergy_congr_ae (d := d) (m := m) (κ := κ) hae
  exact ⟨fun ⟨hp, hm⟩ ↦ ⟨hprob.mp hp, fun ν hν ↦ he ▸ hm ν hν⟩,
    fun ⟨hp, hm⟩ ↦ ⟨hprob.mpr hp, fun ν hν ↦ he.symm ▸ hm ν hν⟩⟩

/-- A.e.-congruence invariance of `IsEquilibrium`. -/
theorem isEquilibrium_congr_ae {d : ℕ} {m κ : ℝ} {ρ₁ ρ₂ : UnitSphere d → ℝ}
    (hae : ρ₁ =ᵐ[sphereMeasure d] ρ₂) :
    IsEquilibrium d m κ ρ₁ ↔ IsEquilibrium d m κ ρ₂ := by
  have hprob : IsProbDensity d ρ₁ ↔ IsProbDensity d ρ₂ := by
    simp only [isProbDensity_iff]
    exact ⟨fun ⟨hi, hnn, hm⟩ ↦ ⟨hi.congr hae, hnn.congr (hae.mono fun _ h ↦ by simp [h]),
        (integral_congr_ae hae.symm).trans hm⟩,
      fun ⟨hi, hnn, hm⟩ ↦ ⟨hi.congr hae.symm, hnn.congr (hae.mono fun _ h ↦ by simp [h]),
        (integral_congr_ae hae).trans hm⟩⟩
  have hint : Integrable (fun x ↦ ρ₁ x ^ m) (sphereMeasure d) ↔
      Integrable (fun x ↦ ρ₂ x ^ m) (sphereMeasure d) :=
    integrable_congr (hae.mono fun _ h ↦ by simp [h])
  have hfun : ∀ ν : UnitSphere d → ℝ,
      (fun t : ℝ ↦ freeEnergy d m κ (fun x ↦ (1 - t) * ρ₁ x + t * ν x)) =
        fun t : ℝ ↦ freeEnergy d m κ (fun x ↦ (1 - t) * ρ₂ x + t * ν x) := fun ν ↦ by
    ext t; exact freeEnergy_congr_ae (hae.mono fun x h ↦ by simp [h])
  simp only [isEquilibrium_iff, hprob, hint, hfun]

/-! ### Strict convexity of $u \mapsto u^m$ and rotational invariance of global minimizers -/

/-- First-order convexity inequality $a^m - b^m \ge m b^{m-1}(a - b)$ for $a, b \ge 0$ and
$m > 1$. -/
theorem rpow_sub_ge_mul_sub {m a b : ℝ} (hm : 1 < m) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    m * b ^ (m - 1) * (a - b) ≤ a ^ m - b ^ m := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hm0 : 0 < m := by linarith
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp only [Real.zero_rpow hm1.ne', Real.zero_rpow hm0.ne', mul_zero, zero_mul, sub_zero]
    exact Real.rpow_nonneg ha m
  · let g : ℝ → ℝ := fun u ↦ u ^ m - b ^ m - m * b ^ (m - 1) * (u - b)
    have hg_cont : ContinuousOn g (Ici 0) :=
      ((continuous_id.rpow_const fun _ ↦ Or.inr hm0.le).sub continuous_const |>.sub
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
    have hg_deriv : ∀ u : ℝ, 0 < u → HasDerivAt g (m * u ^ (m - 1) - m * b ^ (m - 1)) u :=
      fun u hu ↦ by
        have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ m - b ^ m) (m * u ^ (m - 1)) u := by
          simpa using ((hasDerivAt_id u).rpow_const (p := m) (Or.inl hu.ne')).sub_const (b ^ m)
        have hd2 : HasDerivAt (fun x : ℝ ↦ m * b ^ (m - 1) * (x - b)) (m * b ^ (m - 1)) u := by
          simpa using ((hasDerivAt_id u).sub_const b).const_mul (m * b ^ (m - 1))
        exact hd1.sub hd2
    have hgb : g b = 0 := by simp [g]
    suffices 0 ≤ g a by dsimp [g] at this; linarith
    rcases le_total a b with hab | hab
    · have hanti : AntitoneOn g (Icc 0 b) := antitoneOn_of_deriv_nonpos (convex_Icc 0 b)
        (hg_cont.mono Icc_subset_Ici_self)
        (fun u hu ↦ by
          rw [interior_Icc] at hu
          exact (hg_deriv u hu.1).differentiableAt.differentiableWithinAt)
        fun u hu ↦ by
          rw [interior_Icc] at hu; rw [(hg_deriv u hu.1).deriv]
          exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hu.1.le hu.2.le hm1.le) hm0.le)
      rw [← hgb]; exact hanti ⟨ha, hab⟩ ⟨hb_pos.le, le_rfl⟩ hab
    · have hmono : MonotoneOn g (Ici b) := monotoneOn_of_deriv_nonneg (convex_Ici b)
        (hg_cont.mono (Ici_subset_Ici.mpr hb_pos.le))
        (fun u hu ↦ by
          rw [interior_Ici] at hu
          exact (hg_deriv u (hb_pos.trans hu)).differentiableAt.differentiableWithinAt)
        fun u hu ↦ by
          rw [interior_Ici] at hu; rw [(hg_deriv u (hb_pos.trans hu)).deriv]
          exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hb_pos.le hu.le hm1.le) hm0.le)
      rw [← hgb]; exact hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hab) hab

/-- Strict equality case $a^m - b^m = m b^{m-1}(a - b) \iff a = b$ for $a, b \ge 0$ and $m > 1$. -/
theorem rpow_sub_eq_mul_sub_iff {m a b : ℝ} (hm : 1 < m) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ m - b ^ m = m * b ^ (m - 1) * (a - b) ↔ a = b := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; ring⟩
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hm0 : 0 < m := by linarith
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp only [Real.zero_rpow hm0.ne', Real.zero_rpow hm1.ne', sub_zero, mul_zero, zero_mul] at heq
    by_contra hne
    exact (Real.rpow_pos_of_pos (lt_of_le_of_ne ha (Ne.symm hne)) m).ne' heq
  · let g : ℝ → ℝ := fun u ↦ u ^ m - b ^ m - m * b ^ (m - 1) * (u - b)
    have hg_cont : ContinuousOn g (Ici 0) :=
      ((continuous_id.rpow_const fun _ ↦ Or.inr hm0.le).sub continuous_const |>.sub
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
    have hg_deriv : ∀ u : ℝ, 0 < u → HasDerivAt g (m * u ^ (m - 1) - m * b ^ (m - 1)) u :=
      fun u hu ↦ by
        have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ m - b ^ m) (m * u ^ (m - 1)) u := by
          simpa using ((hasDerivAt_id u).rpow_const (p := m) (Or.inl hu.ne')).sub_const (b ^ m)
        have hd2 : HasDerivAt (fun x : ℝ ↦ m * b ^ (m - 1) * (x - b)) (m * b ^ (m - 1)) u := by
          simpa using ((hasDerivAt_id u).sub_const b).const_mul (m * b ^ (m - 1))
        exact hd1.sub hd2
    have hga : g a = 0 := by dsimp [g]; linarith
    have hgb : g b = 0 := by simp [g]
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have hanti : StrictAntiOn g (Icc 0 b) := strictAntiOn_of_deriv_neg (convex_Icc 0 b)
        (hg_cont.mono Icc_subset_Ici_self) fun u hu ↦ by
          rw [interior_Icc] at hu; rw [(hg_deriv u hu.1).deriv]
          exact sub_neg.mpr (mul_lt_mul_of_pos_left
            (Real.rpow_lt_rpow hu.1.le hu.2 hm1) hm0)
      linarith [hanti ⟨ha, hlt.le⟩ ⟨hb_pos.le, le_rfl⟩ hlt]
    · rfl
    · have hmono : StrictMonoOn g (Ici b) := strictMonoOn_of_deriv_pos (convex_Ici b)
        (hg_cont.mono (Ici_subset_Ici.mpr hb_pos.le)) fun u hu ↦ by
          rw [interior_Ici] at hu; rw [(hg_deriv u (hb_pos.trans hu)).deriv]
          exact sub_pos.mpr (mul_lt_mul_of_pos_left
            (Real.rpow_lt_rpow hb_pos.le hu hm1) hm0)
      linarith [hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hgt.le) hgt]

/-- Convexity inequality $((1 - t)a + t b)^m \le (1 - t)a^m + t b^m$ for $a, b \ge 0$,
$t \in [0, 1]$, and $m > 1$. -/
theorem rpow_convex_combo_le {m a b t : ℝ} (hm : 1 < m) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : t ∈ Icc 0 1) :
    ((1 - t) * a + t * b) ^ m ≤ (1 - t) * a ^ m + t * b ^ m := by
  set c := (1 - t) * a + t * b
  have hc : 0 ≤ c := add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ha) (mul_nonneg ht.1 hb)
  have h1 := rpow_sub_ge_mul_sub hm ha hc
  have h2 := rpow_sub_ge_mul_sub hm hb hc
  have hcomb : (1 - t) * (a - c) + t * (b - c) = 0 := by dsimp [c]; ring
  nlinarith [ht.1, sub_nonneg.mpr ht.2]

/-- Strict midpoint convexity of $u \mapsto u^m$ on $[0, \infty)$ for $m > 1$. -/
theorem rpow_midpoint_le_and_eq_iff {m a b : ℝ} (hm : 1 < m) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((a + b) / 2) ^ m ≤ (a ^ m + b ^ m) / 2 ∧
      (((a + b) / 2) ^ m = (a ^ m + b ^ m) / 2 ↔ a = b) := by
  have heq : (a + b) / 2 = (1 - (1 / 2 : ℝ)) * a + (1 / 2 : ℝ) * b := by ring
  have ht : (1 / 2 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have hle : ((a + b) / 2) ^ m ≤ (a ^ m + b ^ m) / 2 := by
    rw [heq]; linarith [rpow_convex_combo_le hm ha hb ht]
  refine ⟨hle, ⟨fun h ↦ ?_, fun h ↦ by subst h; ring⟩⟩
  set c := (a + b) / 2
  have hc : 0 ≤ c := by positivity
  have h1 := rpow_sub_ge_mul_sub hm ha hc
  have h2 := rpow_sub_ge_mul_sub hm hb hc
  have h1' : a ^ m - c ^ m ≥ m * c ^ (m - 1) * (a - c) := h1
  have h2' : b ^ m - c ^ m ≥ m * c ^ (m - 1) * (b - c) := h2
  have hsum_zero : m * c ^ (m - 1) * (a - c) + m * c ^ (m - 1) * (b - c) = 0 := by
    dsimp [c]; ring
  have h1_eq : a ^ m - c ^ m = m * c ^ (m - 1) * (a - c) := by linarith
  have hac := (rpow_sub_eq_mul_sub_iff hm ha hc).mp h1_eq
  linarith

private lemma rpow_add_le_mul_add_cp {m : ℝ} (hm : 0 ≤ m) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ m ≤ 2 ^ m * (a ^ m + b ^ m) := by
  have hle : a + b ≤ 2 * max a b := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  calc (a + b) ^ m ≤ (2 * max a b) ^ m := Real.rpow_le_rpow (by positivity) hle hm
    _ = 2 ^ m * max a b ^ m := Real.mul_rpow zero_le_two (le_max_of_le_left ha)
    _ ≤ 2 ^ m * (a ^ m + b ^ m) := by
      gcongr
      rcases le_total a b with h | h
      · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha m]
      · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb m]

private lemma integrable_rpow_convex_combo {d : ℕ} {m t : ℝ} (hm : 1 < m) (ht : t ∈ Icc 0 1)
    {ρ ν : UnitSphere d → ℝ} (hρ_int : Integrable ρ (sphereMeasure d))
    (hν_int : Integrable ν (sphereMeasure d))
    (hρ_nn : ∀ᵐ x ∂sphereMeasure d, 0 ≤ ρ x)
    (hν_nn : ∀ᵐ x ∂sphereMeasure d, 0 ≤ ν x)
    (hρm : Integrable (fun x ↦ ρ x ^ m) (sphereMeasure d))
    (hνm : Integrable (fun x ↦ ν x ^ m) (sphereMeasure d)) :
    Integrable (fun x ↦ ((1 - t) * ρ x + t * ν x) ^ m) (sphereMeasure d) := by
  have hm0 : 0 ≤ m := by linarith
  have hmeas_lin : AEStronglyMeasurable (fun x ↦ (1 - t) * ρ x + t * ν x) (sphereMeasure d) :=
    ((hρ_int.const_mul (1 - t)).add (hν_int.const_mul t)).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (fun x ↦ ((1 - t) * ρ x + t * ν x) ^ m) (sphereMeasure d) :=
    (((continuous_id.max (continuous_const (y := (0 : ℝ)))).rpow_const
      fun _ ↦ Or.inr hm0).comp_aestronglyMeasurable hmeas_lin).congr <| by
        filter_upwards [hρ_nn, hν_nn] with x hx1 hx2
        dsimp only [Function.comp_apply, id_eq]
        rw [max_eq_left (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hx1) (mul_nonneg ht.1 hx2))]
  refine ((hρm.const_mul (1 - t)).add (hνm.const_mul t)).mono' hmeas ?_
  filter_upwards [hρ_nn, hν_nn] with x hx1 hx2
  have hnn : 0 ≤ (1 - t) * ρ x + t * ν x :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hx1) (mul_nonneg ht.1 hx2)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn m)]
  exact rpow_convex_combo_le hm hx1 hx2 ht

/-- Rotational invariance of global minimizers: any global minimizer $\rho$ ($m > 1$,
$\kappa \ge 0$) satisfies $\rho \circ R = \rho$ a.e. for every orthogonal transformation $R$ fixing
the center of mass $c_\rho$. -/
theorem isGlobalMinimizer_rotation_invariant {d : ℕ} {m κ : ℝ} (hm : 1 < m) (hκ0 : 0 ≤ κ)
    {ρ : UnitSphere d → ℝ} (hmin : IsGlobalMinimizer d m κ ρ)
    (R : AmbientSpace d ≃ₗᵢ[ℝ] AmbientSpace d) (hR : R (centerOfMass d ρ) = centerOfMass d ρ) :
    (fun x ↦ ρ (R.unitSphereEquiv x)) =ᵐ[sphereMeasure d] ρ := by
  obtain ⟨hρ, hρm, hle⟩ := (isGlobalMinimizer_iff_freeEnergy hm hκ0).mp hmin
  rcases isProbDensity_iff.mp hρ with ⟨hρ_int, hρ_nn, hρ_mass⟩
  let ρ' : UnitSphere d → ℝ := fun x ↦ ρ (R.unitSphereEquiv x)
  have hρ'_int : Integrable ρ' (sphereMeasure d) :=
    (integrable_comp_unitSphereEquiv R (f := ρ)).mpr hρ_int
  have hρ'_nn : ∀ᵐ x ∂sphereMeasure d, 0 ≤ ρ' x := by
    have hcont : Continuous (R.unitSphereEquiv : UnitSphere d → UnitSphere d) := by
      have hfun : (R.unitSphereEquiv : UnitSphere d → UnitSphere d) =
          R.unitSphereIsometryEquiv.toHomeomorph := by ext1 x; apply Subtype.ext; simp
      rw [hfun]; exact R.unitSphereIsometryEquiv.toHomeomorph.continuous
    have hmp : MeasurePreserving R.unitSphereEquiv (sphereMeasure d) (sphereMeasure d) :=
      ⟨hcont.measurable, map_unitSphereEquiv_sphereMeasure R⟩
    exact hmp.quasiMeasurePreserving.ae hρ_nn
  have hρ'_mass : ∫ x, ρ' x ∂sphereMeasure d = 1 := by
    rw [show ∫ x, ρ' x ∂sphereMeasure d = ∫ x, ρ (R.unitSphereEquiv x) ∂sphereMeasure d from rfl,
      integral_comp_unitSphereEquiv R ρ, hρ_mass]
  have hρ' : IsProbDensity d ρ' := isProbDensity_iff.mpr ⟨hρ'_int, hρ'_nn, hρ'_mass⟩
  have hρ'm : Integrable (fun x ↦ ρ' x ^ m) (sphereMeasure d) :=
    (integrable_comp_unitSphereEquiv R (f := fun x ↦ ρ x ^ m)).mpr hρm
  have hcm' : centerOfMass d ρ' = centerOfMass d ρ := by
    rw [show ρ' = fun x ↦ ρ (R.unitSphereEquiv x) from rfl, centerOfMass_comp_unitSphereEquiv]
    exact R.symm_apply_eq.mpr hR.symm
  have hm_eq : ∫ x, ρ' x ^ m ∂sphereMeasure d = ∫ x, ρ x ^ m ∂sphereMeasure d :=
    integral_comp_unitSphereEquiv R (fun x ↦ ρ x ^ m)
  let ρmid : UnitSphere d → ℝ := fun x ↦ (ρ x + ρ' x) / 2
  have hmid_eq : ρmid = fun x ↦ (1 - (1 / 2 : ℝ)) * ρ x + (1 / 2 : ℝ) * ρ' x := by
    ext x; dsimp [ρmid]; ring
  have hmid_int : Integrable ρmid (sphereMeasure d) := (hρ_int.add hρ'_int).div_const 2
  have hmid_nn : ∀ᵐ x ∂sphereMeasure d, 0 ≤ ρmid x := by
    filter_upwards [hρ_nn, hρ'_nn] with x hx1 hx2; dsimp [ρmid]; positivity
  have hmid_mass : ∫ x, ρmid x ∂sphereMeasure d = 1 := by
    dsimp [ρmid]; simp_rw [div_eq_mul_inv, integral_mul_const]
    rw [integral_add hρ_int hρ'_int, hρ_mass, hρ'_mass]; norm_num
  have hmid_prob : IsProbDensity d ρmid := isProbDensity_iff.mpr ⟨hmid_int, hmid_nn, hmid_mass⟩
  have hmid_m : Integrable (fun x ↦ ρmid x ^ m) (sphereMeasure d) := by
    rw [hmid_eq]
    exact integrable_rpow_convex_combo hm ⟨by norm_num, by norm_num⟩ hρ_int hρ'_int hρ_nn hρ'_nn
      hρm hρ'm
  have hcm_mid : centerOfMass d ρmid = centerOfMass d ρ := by
    have h1 : Integrable (fun x : UnitSphere d ↦ ρ x • (x : AmbientSpace d)) (sphereMeasure d) :=
      hρ_int.norm.mono'
        (hρ_int.aestronglyMeasurable.smul continuous_subtype_val.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by rw [norm_smul, norm_eq_of_mem_sphere x, mul_one])
    have h2 :
        Integrable (fun x : UnitSphere d ↦ ρ' x • (x : AmbientSpace d)) (sphereMeasure d) :=
      hρ'_int.norm.mono'
        (hρ'_int.aestronglyMeasurable.smul continuous_subtype_val.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by rw [norm_smul, norm_eq_of_mem_sphere x, mul_one])
    rw [centerOfMass_def]
    have hfun : (fun x : UnitSphere d ↦ ρmid x • (x : AmbientSpace d)) = fun x ↦
        (1 / 2 : ℝ) • (ρ x • (x : AmbientSpace d) + ρ' x • (x : AmbientSpace d)) := by
      ext1 x; dsimp [ρmid]; rw [← add_smul, smul_smul]; ring_nf
    rw [hfun, integral_smul, integral_add h1 h2, ← centerOfMass_def, ← centerOfMass_def, hcm',
      ← two_smul ℝ (centerOfMass d ρ), smul_smul]; norm_num
  have hEmid : freeEnergy d m κ ρ ≤ freeEnergy d m κ ρmid := hle ρmid hmid_prob hmid_m
  rw [freeEnergy_eq_entropy_sub_centerOfMass_sq hρ,
    freeEnergy_eq_entropy_sub_centerOfMass_sq hmid_prob, hcm_mid] at hEmid
  have hm_pos : 0 < 1 / (m - 1) := one_div_pos.mpr (sub_pos.mpr hm)
  have hint_le : ∫ x, ρ x ^ m ∂sphereMeasure d ≤ ∫ x, ρmid x ^ m ∂sphereMeasure d := by
    have hm_le : (1 / (m - 1)) * ∫ x, ρ x ^ m ∂sphereMeasure d ≤
        (1 / (m - 1)) * ∫ x, ρmid x ^ m ∂sphereMeasure d := by linarith
    exact le_of_mul_le_mul_left hm_le hm_pos
  have hpt : (fun x ↦ ρmid x ^ m) ≤ᵐ[sphereMeasure d] fun x ↦ (ρ x ^ m + ρ' x ^ m) / 2 := by
    filter_upwards [hρ_nn, hρ'_nn] with x hx1 hx2
    exact (rpow_midpoint_le_and_eq_iff hm hx1 hx2).1
  have hint_avg : ∫ x, (ρ x ^ m + ρ' x ^ m) / 2 ∂sphereMeasure d =
      ∫ x, ρ x ^ m ∂sphereMeasure d := by
    simp_rw [div_eq_mul_inv, integral_mul_const]
    rw [integral_add hρm hρ'm, hm_eq]; ring
  have hint_mid_le : ∫ x, ρmid x ^ m ∂sphereMeasure d ≤
      ∫ x, (ρ x ^ m + ρ' x ^ m) / 2 ∂sphereMeasure d :=
    integral_mono_ae hmid_m ((hρm.add hρ'm).div_const 2) hpt
  have hint_eq : ∫ x, ((ρ x ^ m + ρ' x ^ m) / 2 - ρmid x ^ m) ∂sphereMeasure d = 0 := by
    have hsub := integral_sub ((hρm.add hρ'm).div_const 2) hmid_m
    change ∫ x, ((ρ x ^ m + ρ' x ^ m) / 2 - ρmid x ^ m) ∂sphereMeasure d =
        (∫ x, (ρ x ^ m + ρ' x ^ m) / 2 ∂sphereMeasure d) -
          ∫ x, ρmid x ^ m ∂sphereMeasure d at hsub
    rw [hsub, hint_avg]
    linarith
  have hdiff_nn : 0 ≤ᵐ[sphereMeasure d] fun x ↦ (ρ x ^ m + ρ' x ^ m) / 2 - ρmid x ^ m :=
    hpt.mono fun _ hx ↦ sub_nonneg.mpr hx
  have hzero_ae := (integral_eq_zero_iff_of_nonneg_ae hdiff_nn
    (((hρm.add hρ'm).div_const 2).sub hmid_m)).mp hint_eq
  filter_upwards [hzero_ae, hρ_nn, hρ'_nn] with x hx hx1 hx2
  dsimp only [Pi.zero_apply] at hx
  have heq : ρmid x ^ m = (ρ x ^ m + ρ' x ^ m) / 2 := by linarith [hx]
  exact ((rpow_midpoint_le_and_eq_iff hm hx1 hx2).2.mp heq).symm

/-! ### Directional first variation and Karush-Kuhn-Tucker characterization of equilibria -/

private lemma rpow_m_sub_rpow_m_le {m a b : ℝ} (hm : 1 < m) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) :
    |(((1 - t) * a + t * b) ^ m - a ^ m) / t| ≤ m * 2 ^ m * (a ^ m + b ^ m) := by
  have hm0 : 0 < m := by linarith
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [mul_zero, zero_add, Real.zero_rpow hm0.ne', sub_zero]
    rw [Real.mul_rpow ht.1.le hb, mul_div_assoc,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le m)
        (div_nonneg (Real.rpow_nonneg hb m) ht.1.le))]
    have hpow : t ^ m / t ≤ 1 := by
      rw [div_le_one ht.1]
      exact Real.rpow_le_self_of_le_one ht.1.le (by linarith [ht.2]) hm.le
    have h1 : b ^ m * (t ^ m / t) ≤ b ^ m := mul_le_of_le_one_right (Real.rpow_nonneg hb m) hpow
    have h2 : (1 : ℝ) ≤ m * 2 ^ m := by
      have h2m : (1 : ℝ) ≤ 2 ^ m := Real.one_le_rpow (by norm_num) hm0.le
      nlinarith
    calc t ^ m * (b ^ m / t) = b ^ m * (t ^ m / t) := by ring
      _ ≤ b ^ m := h1
      _ ≤ (m * 2 ^ m) * b ^ m := le_mul_of_one_le_left (Real.rpow_nonneg hb m) h2
  · let f : ℝ → ℝ := fun r ↦ ((1 - r) * a + r * b) ^ m
    have hpos : ∀ s ∈ Icc (0 : ℝ) t, 0 < (1 - s) * a + s * b := fun s hs ↦ by
      have hs1 : 0 < 1 - s := by linarith [hs.2, ht.2]
      exact add_pos_of_pos_of_nonneg (mul_pos hs1 ha_pos) (mul_nonneg hs.1 hb)
    have hderiv : ∀ s ∈ Icc (0 : ℝ) t,
        HasDerivAt f (m * ((1 - s) * a + s * b) ^ (m - 1) * (b - a)) s := fun s hs ↦ by
      have hlin : HasDerivAt (fun r : ℝ ↦ (1 - r) * a + r * b) (b - a) s :=
        ((((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)).mul_const a).fun_add
          ((hasDerivAt_id s).mul_const b)).congr_deriv (by ring)
      exact (hlin.rpow_const (p := m) (Or.inl (hpos s hs).ne')).congr_deriv (by ring)
    obtain ⟨c, hc, hmvt⟩ := exists_hasDerivAt_eq_slope f
      (fun s ↦ m * ((1 - s) * a + s * b) ^ (m - 1) * (b - a)) ht.1
      (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ hderiv s (Ioo_subset_Icc_self hs))
    have hq : (((1 - t) * a + t * b) ^ m - a ^ m) / t =
        m * ((1 - c) * a + c * b) ^ (m - 1) * (b - a) := by
      simpa [f, slope_def_field] using hmvt.symm
    have hc_pos : 0 ≤ (1 - c) * a + c * b := (hpos c (Ioo_subset_Icc_self hc)).le
    have hc_le : (1 - c) * a + c * b ≤ a + b := by
      have hc1 : 1 - c ≤ 1 := by linarith [hc.1]
      have hct : c ≤ 1 := by linarith [hc.2, ht.2]
      nlinarith
    rw [hq, abs_mul, abs_mul, abs_of_pos hm0, abs_of_nonneg (Real.rpow_nonneg hc_pos _)]
    calc m * ((1 - c) * a + c * b) ^ (m - 1) * |b - a|
        ≤ m * (a + b) ^ (m - 1) * (a + b) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hc_pos hc_le hm1.le) hm0.le)
            (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) (by positivity)
      _ = m * (a + b) ^ m := by
          rw [mul_assoc, ← Real.rpow_add_one (add_pos_of_pos_of_nonneg ha_pos hb).ne']; ring_nf
      _ ≤ m * 2 ^ m * (a ^ m + b ^ m) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (rpow_add_le_mul_add_cp hm0.le ha_pos.le hb) hm0.le

private lemma integrable_rpow_sub_one_mul {d : ℕ} {m : ℝ} (hm : 1 < m) {ρ ν : UnitSphere d → ℝ}
    (hρ_int : Integrable ρ (sphereMeasure d)) (hν_int : Integrable ν (sphereMeasure d))
    (hρ_nn : ∀ᵐ x ∂sphereMeasure d, 0 ≤ ρ x) (hν_nn : ∀ᵐ x ∂sphereMeasure d, 0 ≤ ν x)
    (hρm : Integrable (fun x ↦ ρ x ^ m) (sphereMeasure d))
    (hνm : Integrable (fun x ↦ ν x ^ m) (sphereMeasure d)) :
    Integrable (fun x ↦ ρ x ^ (m - 1) * ν x) (sphereMeasure d) ∧
      Integrable (fun x ↦ ρ x ^ (m - 1) * (ν x - ρ x)) (sphereMeasure d) := by
  have hm0 : 0 < m := by linarith
  have hm1 : 0 ≤ m - 1 := (sub_pos.mpr hm).le
  have hmeas1 : AEStronglyMeasurable (fun x ↦ ρ x ^ (m - 1)) (sphereMeasure d) :=
    (((continuous_id.max (continuous_const (y := (0 : ℝ)))).rpow_const
      fun _ ↦ Or.inr hm1).comp_aestronglyMeasurable hρ_int.aestronglyMeasurable).congr <|
        hρ_nn.mono fun x hx ↦ by dsimp only [Function.comp_apply, id_eq]; rw [max_eq_left hx]
  have hbound : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ^ (m - 1) * b ≤ a ^ m + b ^ m := fun {a b} ha hb ↦ by
    rcases le_total a b with hab | hba
    · calc a ^ (m - 1) * b ≤ b ^ (m - 1) * b :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha hab hm1) hb
        _ = b ^ m := by
            rcases eq_or_lt_of_le hb with rfl | hb_pos
            · simp [Real.zero_rpow (sub_pos.mpr hm).ne', Real.zero_rpow hm0.ne']
            · rw [← Real.rpow_add_one hb_pos.ne', sub_add_cancel]
        _ ≤ a ^ m + b ^ m := le_add_of_nonneg_left (Real.rpow_nonneg ha m)
    · calc a ^ (m - 1) * b ≤ a ^ (m - 1) * a :=
            mul_le_mul_of_nonneg_left hba (Real.rpow_nonneg ha _)
        _ = a ^ m := by
            rcases eq_or_lt_of_le ha with rfl | ha_pos
            · simp [Real.zero_rpow (sub_pos.mpr hm).ne', Real.zero_rpow hm0.ne']
            · rw [← Real.rpow_add_one ha_pos.ne', sub_add_cancel]
        _ ≤ a ^ m + b ^ m := le_add_of_nonneg_right (Real.rpow_nonneg hb m)
  have hint_nu : Integrable (fun x ↦ ρ x ^ (m - 1) * ν x) (sphereMeasure d) :=
    (hρm.add hνm).mono' (hmeas1.mul hν_int.aestronglyMeasurable) <| by
      filter_upwards [hρ_nn, hν_nn] with x hx1 hx2
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx1 _) hx2)]
      exact hbound hx1 hx2
  have hint_rho : Integrable (fun x ↦ ρ x ^ (m - 1) * ρ x) (sphereMeasure d) :=
    hρm.congr <| hρ_nn.mono fun x hx ↦ by
      dsimp only
      rcases eq_or_lt_of_le hx with h0 | hx_pos
      · rw [← h0, Real.zero_rpow (sub_pos.mpr hm).ne', mul_zero, Real.zero_rpow hm0.ne']
      · rw [← Real.rpow_add_one hx_pos.ne', sub_add_cancel]
  exact ⟨hint_nu, (hint_nu.sub hint_rho).congr (ae_of_all _ fun x ↦ by dsimp; ring)⟩

/-- Directional first variation of `freeEnergy` along convex combinations $(1 - t)\rho + t\nu$
at $t = 0^+$. -/
theorem hasDerivWithinAt_freeEnergy_convex_combo {d : ℕ} {m κ : ℝ} (hm : 1 < m)
    {ρ ν : UnitSphere d → ℝ} (hρ : IsProbDensity d ρ) (hν : IsProbDensity d ν)
    (hρm : Integrable (fun x ↦ ρ x ^ m) (sphereMeasure d))
    (hνm : Integrable (fun x ↦ ν x ^ m) (sphereMeasure d)) :
    HasDerivWithinAt (fun t : ℝ ↦ freeEnergy d m κ (fun x ↦ (1 - t) * ρ x + t * ν x))
      (∫ x, ((m / (m - 1)) * ρ x ^ (m - 1) - κ * ⟪centerOfMass d ρ, (x : AmbientSpace d)⟫) *
        (ν x - ρ x) ∂sphereMeasure d) (Ici 0) 0 := by
  rcases isProbDensity_iff.mp hρ with ⟨hρ_int, hρ_nn, hρ_mass⟩
  rcases isProbDensity_iff.mp hν with ⟨hν_int, hν_nn, hν_mass⟩
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  let ρt : ℝ → UnitSphere d → ℝ := fun t x ↦ (1 - t) * ρ x + t * ν x
  have hρt_int (t : ℝ) : Integrable (ρt t) (sphereMeasure d) :=
    (hρ_int.const_mul (1 - t)).add (hν_int.const_mul t)
  have hρt_mass (t : ℝ) : ∫ x, ρt t x ∂sphereMeasure d = 1 := by
    change ∫ x, ((1 - t) * ρ x + t * ν x) ∂sphereMeasure d = 1
    rw [integral_add (hρ_int.const_mul (1 - t)) (hν_int.const_mul t), integral_const_mul,
      integral_const_mul, hρ_mass, hν_mass]; ring
  have hcm_lin (t : ℝ) :
      centerOfMass d (ρt t) = (1 - t) • centerOfMass d ρ + t • centerOfMass d ν := by
    have h1 : Integrable (fun x : UnitSphere d ↦ ρ x • (x : AmbientSpace d)) (sphereMeasure d) :=
      hρ_int.norm.mono'
        (hρ_int.aestronglyMeasurable.smul continuous_subtype_val.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by rw [norm_smul, norm_eq_of_mem_sphere x, mul_one])
    have h2 : Integrable (fun x : UnitSphere d ↦ ν x • (x : AmbientSpace d)) (sphereMeasure d) :=
      hν_int.norm.mono'
        (hν_int.aestronglyMeasurable.smul continuous_subtype_val.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by rw [norm_smul, norm_eq_of_mem_sphere x, mul_one])
    rw [centerOfMass_def]
    have hfun : (fun x : UnitSphere d ↦ ρt t x • (x : AmbientSpace d)) = fun x ↦
        (1 - t) • (ρ x • (x : AmbientSpace d)) + t • (ν x • (x : AmbientSpace d)) := by
      ext1 x; dsimp [ρt]; rw [add_smul, mul_smul, mul_smul]
    have hsum := integral_add (h1.smul (1 - t)) (h2.smul t)
    simp only [Pi.smul_apply] at hsum
    rw [hfun, hsum, integral_smul, integral_smul, ← centerOfMass_def, ← centerOfMass_def]
  have hE (t : ℝ) : freeEnergy d m κ (ρt t) =
      (1 / (m - 1)) * ∫ x, ρt t x ^ m ∂sphereMeasure d -
        (κ / 2) * ‖(1 - t) • centerOfMass d ρ + t • centerOfMass d ν‖ ^ 2 + κ / 2 := by
    rw [freeEnergy_eq_of_integral_eq_one (hρt_int t) (hρt_mass t), hcm_lin t]
  let g : ℝ → ℝ := fun t ↦ ∫ x, ρt t x ^ m ∂sphereMeasure d
  have hIoi : Ici (0 : ℝ) \ {0} = Ioi 0 := by ext t; simp [lt_iff_le_and_ne, eq_comm]
  have hg : HasDerivWithinAt g (∫ x, m * ρ x ^ (m - 1) * (ν x - ρ x) ∂sphereMeasure d)
      (Ici 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope, hIoi]
    let bound : UnitSphere d → ℝ := fun x ↦ m * 2 ^ m * (ρ x ^ m + ν x ^ m)
    have hbound : Integrable bound (sphereMeasure d) := (hρm.add hνm).const_mul (m * 2 ^ m)
    let F : ℝ → UnitSphere d → ℝ := fun t x ↦ (ρt t x ^ m - ρ x ^ m) / t
    have hslope : (fun t ↦ ∫ x, F t x ∂sphereMeasure d) =ᶠ[𝓝[>] 0] slope g 0 := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
      rw [slope_def_field, sub_zero]
      have ht_int : Integrable (fun x ↦ ρt t x ^ m) (sphereMeasure d) :=
        integrable_rpow_convex_combo hm ⟨ht.1.le, by linarith [ht.2]⟩ hρ_int hν_int hρ_nn hν_nn
          hρm hνm
      rw [show g 0 = ∫ x, ρ x ^ m ∂sphereMeasure d by simp [g, ρt],
        ← integral_sub ht_int hρm, ← integral_div]
    refine (tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound ?_).congr' hslope
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
      have ht_int := integrable_rpow_convex_combo hm ⟨ht.1.le, by linarith [ht.2]⟩ hρ_int hν_int
        hρ_nn hν_nn hρm hνm
      exact (ht_int.sub hρm).div_const t |>.aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
      filter_upwards [hρ_nn, hν_nn] with x hx1 hx2
      rw [Real.norm_eq_abs]
      exact rpow_m_sub_rpow_m_le hm hx1 hx2 ht
    · filter_upwards [hρ_nn, hν_nn] with x hx1 hx2
      rcases eq_or_lt_of_le hx1 with h0 | hx1_pos
      · rw [← h0, Real.zero_rpow hm1.ne', mul_zero, zero_mul]
        have hev : (fun t ↦ F t x) =ᶠ[𝓝[>] 0] fun t ↦ ν x ^ m * t ^ (m - 1) := by
          filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
          dsimp [F, ρt]; rw [← h0, mul_zero, zero_add, Real.zero_rpow (by linarith : m ≠ 0),
            sub_zero, Real.mul_rpow ht.1.le hx2, mul_div_assoc, Real.rpow_sub ht.1, Real.rpow_one]
          ring
        have hlim : Tendsto (fun t ↦ ν x ^ m * t ^ (m - 1)) (𝓝[>] 0) (𝓝 0) := by
          have hr := (Real.continuousAt_rpow_const 0 (m - 1) (Or.inr hm1.le)).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Ioi 0))
          rw [Real.zero_rpow hm1.ne'] at hr
          simpa using tendsto_const_nhds.mul hr
        exact hlim.congr' hev.symm
      · have hd0 : HasDerivAt (fun r : ℝ ↦ ((1 - r) * ρ x + r * ν x) ^ m)
            (m * ρ x ^ (m - 1) * (ν x - ρ x)) 0 := by
          have hlin : HasDerivAt (fun r : ℝ ↦ (1 - r) * ρ x + r * ν x) (ν x - ρ x) 0 :=
            ((((hasDerivAt_const 0 (1 : ℝ)).fun_sub (hasDerivAt_id 0)).mul_const (ρ x)).fun_add
              ((hasDerivAt_id 0).mul_const (ν x))).congr_deriv (by ring)
          simpa using (hlin.rpow_const (p := m) (Or.inl (by simpa using hx1_pos.ne'))).congr_deriv
            (by ring)
        have hsl := hasDerivWithinAt_iff_tendsto_slope.mp (hd0.hasDerivWithinAt (s := Ici 0))
        rw [hIoi] at hsl
        exact hsl.congr' (eventually_of_mem self_mem_nhdsWithin fun t _ ↦ by
          simp [slope_def_field, F, ρt])
  have hcm_d : HasDerivAt (fun t : ℝ ↦ ‖(1 - t) • centerOfMass d ρ + t • centerOfMass d ν‖ ^ 2)
      (2 * ⟪centerOfMass d ρ, centerOfMass d ν - centerOfMass d ρ⟫) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (1 - t) • centerOfMass d ρ + t • centerOfMass d ν)
        (centerOfMass d ν - centerOfMass d ρ) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) • centerOfMass d ρ) (-centerOfMass d ρ) 0 := by
        simpa using ((hasDerivAt_const 0 (1 : ℝ)).fun_sub (hasDerivAt_id 0)).smul_const
          (centerOfMass d ρ)
      have h2 : HasDerivAt (fun t : ℝ ↦ t • centerOfMass d ν) (centerOfMass d ν) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (centerOfMass d ν)
      exact (h1.fun_add h2).congr_deriv (by abel)
    have hnorm := hlin.inner ℝ hlin
    simp only [sub_zero, one_smul, zero_smul, add_zero, real_inner_self_eq_norm_sq] at hnorm
    exact hnorm.congr_deriv (by rw [real_inner_comm (centerOfMass d ν - centerOfMass d ρ)]; ring)
  have hdiff_cm : ⟪centerOfMass d ρ, centerOfMass d ν - centerOfMass d ρ⟫ =
      ∫ x, ⟪centerOfMass d ρ, (x : AmbientSpace d)⟫ * (ν x - ρ x) ∂sphereMeasure d := by
    have h_sub_int : Integrable (fun x : UnitSphere d ↦ (ν x - ρ x) • (x : AmbientSpace d))
        (sphereMeasure d) :=
      (hν_int.sub hρ_int).norm.mono'
        ((hν_int.sub hρ_int).aestronglyMeasurable.smul continuous_subtype_val.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by rw [norm_smul, norm_eq_of_mem_sphere x, mul_one, Pi.sub_apply])
    have hclm := (innerSL ℝ (centerOfMass d ρ)).integral_comp_comm h_sub_int
    have h1 : Integrable (fun x : UnitSphere d ↦ ρ x • (x : AmbientSpace d)) (sphereMeasure d) :=
      hρ_int.norm.mono'
        (hρ_int.aestronglyMeasurable.smul continuous_subtype_val.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by rw [norm_smul, norm_eq_of_mem_sphere x, mul_one])
    have h2 : Integrable (fun x : UnitSphere d ↦ ν x • (x : AmbientSpace d)) (sphereMeasure d) :=
      hν_int.norm.mono'
        (hν_int.aestronglyMeasurable.smul continuous_subtype_val.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by rw [norm_smul, norm_eq_of_mem_sphere x, mul_one])
    have hcm_sub : centerOfMass d ν - centerOfMass d ρ =
        ∫ x, (ν x - ρ x) • (x : AmbientSpace d) ∂sphereMeasure d := by
      rw [centerOfMass_def, centerOfMass_def, ← integral_sub h2 h1]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [sub_smul])
    rw [hcm_sub, ← innerSL_apply_apply, ← hclm]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      simp only [innerSL_apply_apply, real_inner_smul_right, mul_comm])
  have hint1 : Integrable (fun x : UnitSphere d ↦ (m / (m - 1)) * (ρ x ^ (m - 1) * (ν x - ρ x)))
      (sphereMeasure d) :=
    (integrable_rpow_sub_one_mul hm hρ_int hν_int hρ_nn hν_nn hρm hνm).2.const_mul _
  have hint2 : Integrable
      (fun x : UnitSphere d ↦ κ * (⟪centerOfMass d ρ, (x : AmbientSpace d)⟫ * (ν x - ρ x)))
      (sphereMeasure d) := by
    have h_inner_prod :
        Integrable (fun x : UnitSphere d ↦ ⟪centerOfMass d ρ, (x : AmbientSpace d)⟫ * (ν x - ρ x))
          (sphereMeasure d) :=
      (hν_int.sub hρ_int).norm.mono'
        (((continuous_const.inner continuous_subtype_val).aestronglyMeasurable).mul
          (hν_int.sub hρ_int).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          dsimp only [Pi.mul_apply, Pi.sub_apply]
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          have hb := abs_real_inner_le_norm (centerOfMass d ρ) (x : AmbientSpace d)
          rw [norm_eq_of_mem_sphere x, mul_one] at hb
          have hmul := mul_le_mul_of_nonneg_right (hb.trans (norm_centerOfMass_le_one hρ))
            (abs_nonneg (ν x - ρ x))
          simpa only [one_mul] using hmul)
    exact h_inner_prod.const_mul κ
  have hint_eq : (1 / (m - 1)) * (∫ x, m * ρ x ^ (m - 1) * (ν x - ρ x) ∂sphereMeasure d) -
      (κ / 2) * (2 * ⟪centerOfMass d ρ, centerOfMass d ν - centerOfMass d ρ⟫) =
      ∫ x, ((m / (m - 1)) * ρ x ^ (m - 1) - κ * ⟪centerOfMass d ρ, (x : AmbientSpace d)⟫) *
        (ν x - ρ x) ∂sphereMeasure d := by
    rw [hdiff_cm, show (κ / 2) * (2 * ∫ x, ⟪centerOfMass d ρ, (x : AmbientSpace d)⟫ * (ν x - ρ x)
        ∂sphereMeasure d) = ∫ x, κ * (⟪centerOfMass d ρ, (x : AmbientSpace d)⟫ * (ν x - ρ x))
        ∂sphereMeasure d by rw [integral_const_mul]; ring,
      show (1 / (m - 1)) * (∫ x, m * ρ x ^ (m - 1) * (ν x - ρ x) ∂sphereMeasure d) =
        ∫ x, (m / (m - 1)) * (ρ x ^ (m - 1) * (ν x - ρ x)) ∂sphereMeasure d by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by ring),
      ← integral_sub hint1 hint2]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  have hcomb := (((hg.const_mul (1 / (m - 1))).fun_sub
    (hcm_d.hasDerivWithinAt.const_mul (κ / 2))).add_const (κ / 2)).congr_deriv hint_eq
  have h0_fn : freeEnergy d m κ (ρt 0) =
      1 / (m - 1) * g 0 - κ / 2 * ‖centerOfMass d ρ‖ ^ 2 + κ / 2 := by
    have hcm0 : (1 - (0 : ℝ)) • centerOfMass d ρ + (0 : ℝ) • centerOfMass d ν =
        centerOfMass d ρ := by simp
    simpa only [hcm0] using hE 0
  have hcm0' : ‖(1 - (0 : ℝ)) • centerOfMass d ρ + (0 : ℝ) • centerOfMass d ν‖ ^ 2 =
      ‖centerOfMass d ρ‖ ^ 2 := by simp
  refine hcomb.congr (fun t _ ↦ hE t) ?_
  rw [hcm0', ← h0_fn]

/-- Every global minimizer of `extFreeEnergy` ($m > 1$, $\kappa \ge 0$) is an equilibrium. -/
theorem isGlobalMinimizer_implies_isEquilibrium {d : ℕ} {m κ : ℝ} (hm : 1 < m) (hκ0 : 0 ≤ κ)
    {ρ : UnitSphere d → ℝ} (hmin : IsGlobalMinimizer d m κ ρ) : IsEquilibrium d m κ ρ := by
  obtain ⟨hρ, hρm, hle⟩ := (isGlobalMinimizer_iff_freeEnergy hm hκ0).mp hmin
  rcases isProbDensity_iff.mp hρ with ⟨hρ_int, hρ_nn, hρ_mass⟩
  refine isEquilibrium_iff.mpr ⟨hρ, hρm, fun ν hν hνm ↦ ?_⟩
  rcases isProbDensity_iff.mp hν with ⟨hν_int, hν_nn, hν_mass⟩
  let δ := ∫ x, ((m / (m - 1)) * ρ x ^ (m - 1) - κ * ⟪centerOfMass d ρ, (x : AmbientSpace d)⟫) *
    (ν x - ρ x) ∂sphereMeasure d
  refine ⟨δ, hasDerivWithinAt_freeEnergy_convex_combo hm hρ hν hρm hνm, ?_⟩
  have hIoi : Ici (0 : ℝ) \ {0} = Ioi 0 := by ext t; simp [lt_iff_le_and_ne, eq_comm]
  have hsl := hasDerivWithinAt_iff_tendsto_slope.mp
    (hasDerivWithinAt_freeEnergy_convex_combo (d := d) (κ := κ) hm hρ hν hρm hνm)
  rw [hIoi] at hsl
  refine ge_of_tendsto hsl ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  have hρt_prob : IsProbDensity d (fun x ↦ (1 - t) * ρ x + t * ν x) := by
    refine isProbDensity_iff.mpr ⟨(hρ_int.const_mul (1 - t)).add (hν_int.const_mul t), ?_, ?_⟩
    · filter_upwards [hρ_nn, hν_nn] with x hx1 hx2
      exact add_nonneg (mul_nonneg (by linarith [ht.2]) hx1) (mul_nonneg ht.1.le hx2)
    · rw [integral_add (hρ_int.const_mul (1 - t)) (hν_int.const_mul t), integral_const_mul,
        integral_const_mul, hρ_mass, hν_mass]; ring
  have hρt_m : Integrable (fun x ↦ ((1 - t) * ρ x + t * ν x) ^ m) (sphereMeasure d) :=
    integrable_rpow_convex_combo hm ⟨ht.1.le, ht.2.le⟩ hρ_int hν_int hρ_nn hν_nn hρm hνm
  have hle_t := hle _ hρt_prob hρt_m
  have he0 : (fun x ↦ (1 : ℝ) * ρ x + (0 : ℝ) * ν x) = ρ := by ext x; ring
  rw [slope_def_field, sub_zero, he0, sub_zero]
  exact div_nonneg (sub_nonneg.mpr hle_t) ht.1.le

private lemma eq_kktProfile_of_kkt_ineq {d : ℕ} {m : ℝ} (hm : 1 < m) {lam : ℝ}
    {v : AmbientSpace d} {ρ : UnitSphere d → ℝ}
    (hnn : ∀ᵐ x ∂sphereMeasure d, 0 ≤ ρ x)
    (hkkt : ∀ᵐ x : UnitSphere d ∂sphereMeasure d,
      lam + ⟪v, (x : AmbientSpace d)⟫ ≤ (m / (m - 1)) * ρ x ^ (m - 1))
    (hslack : ∀ᵐ x : UnitSphere d ∂sphereMeasure d,
      ((m / (m - 1)) * ρ x ^ (m - 1) - (lam + ⟪v, (x : AmbientSpace d)⟫)) * ρ x = 0) :
    ρ =ᵐ[sphereMeasure d] kktProfile d m lam v := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hm0 : 0 < m := by linarith
  filter_upwards [hnn, hkkt, hslack] with x hx_nn hineq hs
  rw [kktProfile_apply]
  rcases eq_or_lt_of_le hx_nn with hx0 | hx_pos
  · rw [← hx0, Real.zero_rpow hm1.ne', mul_zero] at hineq
    rw [← hx0, max_eq_right hineq, Real.zero_rpow (one_div_pos.mpr hm1).ne', mul_zero]
  · have heq : (m / (m - 1)) * ρ x ^ (m - 1) = lam + ⟪v, (x : AmbientSpace d)⟫ :=
      sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_right hx_pos.ne')
    have hval : 0 < lam + ⟪v, (x : AmbientSpace d)⟫ := by
      rw [← heq]; exact mul_pos (div_pos hm0 hm1) (Real.rpow_pos_of_pos hx_pos _)
    rw [max_eq_left hval.le, ← heq,
      ← Real.mul_rpow (div_nonneg hm1.le hm0.le) (mul_nonneg (div_nonneg hm0.le hm1.le)
        (Real.rpow_nonneg hx_nn _)),
      ← mul_assoc, show ((m - 1) / m) * (m / (m - 1)) = 1 by field_simp [hm1.ne', hm0.ne'],
      one_mul, ← Real.rpow_mul hx_nn, mul_one_div_cancel hm1.ne', Real.rpow_one]

/-- Karush-Kuhn-Tucker / Euler-Lagrange characterization of variational equilibria: for $m > 1$,
a density $\rho$ is an equilibrium if and only if $\rho \in \mathcal{P}_{\mathrm{ac}} \cap L^m$
and there exists $\lambda \in \mathbb{R}$ such that
$\frac{m}{m-1}\rho(x)^{m-1} \ge \lambda + \langle \kappa c_\rho, x\rangle$ a.e. with
complementary slackness, equivalently $\rho = \rho_{\mathrm{KKT}}(\lambda, \kappa c_\rho)$
a.e. -/
theorem isEquilibrium_iff_exists_kkt {d : ℕ} {m κ : ℝ} (hm : 1 < m)
    {ρ : UnitSphere d → ℝ} :
    IsEquilibrium d m κ ρ ↔
      IsProbDensity d ρ ∧ Integrable (fun x ↦ ρ x ^ m) (sphereMeasure d) ∧
        ∃ lam : ℝ,
          (∀ᵐ x : UnitSphere d ∂sphereMeasure d,
            lam + ⟪κ • centerOfMass d ρ, (x : AmbientSpace d)⟫ ≤
              (m / (m - 1)) * ρ x ^ (m - 1)) ∧
          (∀ᵐ x : UnitSphere d ∂sphereMeasure d,
            ((m / (m - 1)) * ρ x ^ (m - 1) -
              (lam + ⟪κ • centerOfMass d ρ, (x : AmbientSpace d)⟫)) * ρ x = 0) ∧
          ρ =ᵐ[sphereMeasure d] kktProfile d m lam (κ • centerOfMass d ρ) := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hm0 : 0 < m := by linarith
  refine ⟨fun heq ↦ ?_, fun ⟨hρ, hρm, lam, hkkt, hslack, _⟩ ↦ ?_⟩
  · rcases isEquilibrium_iff.mp heq with ⟨hρ, hρm, hvar⟩
    rcases isProbDensity_iff.mp hρ with ⟨hρ_int, hρ_nn, hρ_mass⟩
    let φ : UnitSphere d → ℝ := fun x ↦
      (m / (m - 1)) * ρ x ^ (m - 1) - ⟪κ • centerOfMass d ρ, (x : AmbientSpace d)⟫
    have hφ_int : Integrable (fun x ↦ φ x * ρ x) (sphereMeasure d) := by
      have h1 : Integrable (fun x ↦ (m / (m - 1)) * ρ x ^ m) (sphereMeasure d) :=
        hρm.const_mul _
      have h2 : Integrable (fun x : UnitSphere d ↦
          ⟪κ • centerOfMass d ρ, (x : AmbientSpace d)⟫ * ρ x) (sphereMeasure d) :=
        (hρ_int.norm.const_mul ‖κ • centerOfMass d ρ‖).mono'
          ((continuous_const.inner continuous_subtype_val).aestronglyMeasurable.mul
            hρ_int.aestronglyMeasurable)
          (hρ_nn.mono fun x hx ↦ by
            have hb := abs_real_inner_le_norm (κ • centerOfMass d ρ) (x : AmbientSpace d)
            rw [norm_eq_of_mem_sphere x, mul_one] at hb
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg hx]
            exact mul_le_mul_of_nonneg_right hb hx)
      refine (h1.sub h2).congr ?_
      filter_upwards [hρ_nn] with x hx
      dsimp only [φ, Pi.sub_apply]
      rcases eq_or_lt_of_le hx with h0 | hx_pos
      · rw [← h0, mul_zero, Real.zero_rpow hm0.ne', mul_zero, mul_zero, sub_zero]
      · have hpow : ρ x ^ (m - 1) * ρ x = ρ x ^ m := by
          rw [← Real.rpow_add_one hx_pos.ne', sub_add_cancel]
        rw [sub_mul, mul_assoc, hpow]
    have hφ_meas : AEStronglyMeasurable φ (sphereMeasure d) := by
      have h1 :
          AEStronglyMeasurable (fun x ↦ (m / (m - 1)) * ρ x ^ (m - 1)) (sphereMeasure d) :=
        ((((continuous_id.max (continuous_const (y := (0 : ℝ)))).rpow_const
          fun _ ↦ Or.inr hm1.le).comp_aestronglyMeasurable hρ_int.aestronglyMeasurable).congr <|
            hρ_nn.mono fun x hx ↦ by dsimp only [Function.comp_apply, id_eq]; rw [max_eq_left hx]
          ).const_mul _
      exact h1.sub (continuous_const.inner continuous_subtype_val).aestronglyMeasurable
    let lam : ℝ := ∫ x, φ x * ρ x ∂sphereMeasure d
    have hφ_ge_lam : ∀ᵐ x : UnitSphere d ∂sphereMeasure d, lam ≤ φ x := by
      by_contra hnot
      have hpos_meas : 0 < sphereMeasure d {x : UnitSphere d | φ x < lam} := by
        rw [ae_iff] at hnot
        simp only [not_le] at hnot
        exact pos_iff_ne_zero.mpr hnot
      have hnull : NullMeasurableSet {x : UnitSphere d | φ x < lam} (sphereMeasure d) :=
        hφ_meas.aemeasurable.nullMeasurableSet_preimage measurableSet_Iio
      obtain ⟨T, hT_sub, hT_meas, hT_ae⟩ := hnull.exists_measurable_subset_ae_eq
      have hT_pos : 0 < (sphereMeasure d).real T := by
        have hT_eq : sphereMeasure d T = sphereMeasure d {x : UnitSphere d | φ x < lam} :=
          measure_congr hT_ae
        have hT_ne : sphereMeasure d T ≠ 0 := by rw [hT_eq]; exact hpos_meas.ne'
        exact ENNReal.toReal_pos hT_ne (measure_ne_top (sphereMeasure d) T)
      let cT : ℝ := ((sphereMeasure d).real T)⁻¹
      let ν : UnitSphere d → ℝ := T.indicator (fun _ ↦ cT)
      have hν_int : Integrable ν (sphereMeasure d) :=
        (integrable_const cT).indicator hT_meas
      have hν_prob : IsProbDensity d ν := by
        refine isProbDensity_iff.mpr ⟨hν_int, ae_of_all _ fun x ↦ ?_, ?_⟩
        · exact indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr hT_pos.le) _
        · rw [integral_indicator hT_meas, setIntegral_const, smul_eq_mul,
            mul_inv_cancel₀ hT_pos.ne']
      have hν_m : Integrable (fun x ↦ ν x ^ m) (sphereMeasure d) := by
        have hfun : (fun x ↦ ν x ^ m) = T.indicator (fun _ ↦ cT ^ m) := by
          ext x; dsimp only [ν]
          by_cases hx : x ∈ T <;> simp [hx, Real.zero_rpow hm0.ne']
        rw [hfun]
        exact (integrable_const (cT ^ m)).indicator hT_meas
      obtain ⟨δ, hδ_deriv, hδ_nn⟩ := hvar ν hν_prob hν_m
      have hd_canon := hasDerivWithinAt_freeEnergy_convex_combo (d := d) (κ := κ) hm hρ hν_prob
        hρm hν_m
      have hδ_eq : δ = ∫ x, ((m / (m - 1)) * ρ x ^ (m - 1) -
          κ * ⟪centerOfMass d ρ, (x : AmbientSpace d)⟫) * (ν x - ρ x) ∂sphereMeasure d := by
        simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
          congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
            ((uniqueDiffWithinAt_Ici (0 : ℝ)).eq hδ_deriv.hasFDerivWithinAt
              hd_canon.hasFDerivWithinAt)
      have hφ_int_nu : Integrable (fun x ↦ φ x * ν x) (sphereMeasure d) := by
        have h1 : Integrable (fun x ↦ (m / (m - 1)) * (ρ x ^ (m - 1) * ν x))
            (sphereMeasure d) :=
          (integrable_rpow_sub_one_mul hm hρ_int hν_int hρ_nn (isProbDensity_iff.mp hν_prob).2.1
            hρm hν_m).1.const_mul _
        have h2 : Integrable (fun x : UnitSphere d ↦
            ⟪κ • centerOfMass d ρ, (x : AmbientSpace d)⟫ * ν x) (sphereMeasure d) :=
          (hν_int.norm.const_mul ‖κ • centerOfMass d ρ‖).mono'
            ((continuous_const.inner continuous_subtype_val).aestronglyMeasurable.mul
              hν_int.aestronglyMeasurable)
            ((isProbDensity_iff.mp hν_prob).2.1.mono fun x hx ↦ by
              have hb := abs_real_inner_le_norm (κ • centerOfMass d ρ) (x : AmbientSpace d)
              rw [norm_eq_of_mem_sphere x, mul_one] at hb
              rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg hx]
              exact mul_le_mul_of_nonneg_right hb hx)
        exact (h1.sub h2).congr (ae_of_all _ fun x ↦ by dsimp only [φ, Pi.sub_apply]; ring)
      have hδ_simp : δ = (∫ x, φ x * ν x ∂sphereMeasure d) - lam := by
        rw [hδ_eq, show (fun x ↦ ((m / (m - 1)) * ρ x ^ (m - 1) -
            κ * ⟪centerOfMass d ρ, (x : AmbientSpace d)⟫) * (ν x - ρ x)) =
            fun x ↦ φ x * ν x - φ x * ρ x by
            ext x; dsimp only [φ]; rw [real_inner_smul_left]; ring,
          integral_sub hφ_int_nu hφ_int]
      have hlt_lam : ∫ x, φ x * ν x ∂sphereMeasure d < lam := by
        have hdiff_int : Integrable (fun x ↦ (lam - φ x) * ν x) (sphereMeasure d) :=
          ((hν_int.const_mul lam).sub hφ_int_nu).congr
            (ae_of_all _ fun x ↦ by dsimp only [Pi.sub_apply]; ring)
        have hdiff_nn : 0 ≤ᵐ[sphereMeasure d] fun x ↦ (lam - φ x) * ν x := by
          refine ae_of_all _ fun x ↦ ?_
          dsimp only [Pi.zero_apply, ν]
          by_cases hx : x ∈ T
          · have hlt : φ x < lam := hT_sub hx
            rw [indicator_of_mem hx]
            exact mul_nonneg (sub_nonneg.mpr hlt.le) (inv_nonneg.mpr hT_pos.le)
          · rw [indicator_of_notMem hx, mul_zero]
        have hdiff_pos : 0 < ∫ x, (lam - φ x) * ν x ∂sphereMeasure d := by
          rw [integral_pos_iff_support_of_nonneg_ae hdiff_nn hdiff_int]
          have hsub : T ⊆ Function.support (fun x ↦ (lam - φ x) * ν x) := fun x hx ↦ by
            have hlt : φ x < lam := hT_sub hx
            simp only [Function.mem_support, ν, indicator_of_mem hx, ne_eq, mul_eq_zero, not_or]
            exact ⟨(sub_pos.mpr hlt).ne', inv_ne_zero hT_pos.ne'⟩
          exact lt_of_lt_of_le (by
            have hne : sphereMeasure d T ≠ 0 := fun hz ↦ by
              rw [measureReal_def, hz, ENNReal.toReal_zero] at hT_pos
              exact lt_irrefl _ hT_pos
            exact pos_iff_ne_zero.mpr hne) (measure_mono hsub)
        rw [show (fun x ↦ (lam - φ x) * ν x) = fun x ↦ lam * ν x - φ x * ν x by ext x; ring,
          integral_sub (hν_int.const_mul lam) hφ_int_nu, integral_const_mul,
          (isProbDensity_iff.mp hν_prob).2.2, mul_one] at hdiff_pos
        linarith
      linarith
    have hprod_nn : 0 ≤ᵐ[sphereMeasure d] fun x ↦ (φ x - lam) * ρ x := by
      filter_upwards [hφ_ge_lam, hρ_nn] with x hx1 hx2
      exact mul_nonneg (sub_nonneg.mpr hx1) hx2
    have hprod_int : Integrable (fun x ↦ (φ x - lam) * ρ x) (sphereMeasure d) :=
      (hφ_int.sub (hρ_int.const_mul lam)).congr
        (ae_of_all _ fun x ↦ by dsimp only [Pi.sub_apply]; ring)
    have hint_zero : ∫ x, (φ x - lam) * ρ x ∂sphereMeasure d = 0 := by
      rw [show (fun x ↦ (φ x - lam) * ρ x) = fun x ↦ φ x * ρ x - lam * ρ x by ext x; ring,
        integral_sub hφ_int (hρ_int.const_mul lam), integral_const_mul, hρ_mass, mul_one,
        sub_self]
    have hzero_ae := (integral_eq_zero_iff_of_nonneg_ae hprod_nn hprod_int).mp hint_zero
    have hslack : ∀ᵐ x : UnitSphere d ∂sphereMeasure d,
        ((m / (m - 1)) * ρ x ^ (m - 1) -
          (lam + ⟪κ • centerOfMass d ρ, (x : AmbientSpace d)⟫)) * ρ x = 0 := by
      filter_upwards [hzero_ae] with x hx
      dsimp only [Pi.zero_apply, φ] at hx; linarith
    have hkkt : ∀ᵐ x : UnitSphere d ∂sphereMeasure d,
        lam + ⟪κ • centerOfMass d ρ, (x : AmbientSpace d)⟫ ≤ (m / (m - 1)) * ρ x ^ (m - 1) := by
      filter_upwards [hφ_ge_lam] with x hx; dsimp only [φ] at hx; linarith
    exact ⟨hρ, hρm, lam, hkkt, hslack, eq_kktProfile_of_kkt_ineq hm hρ_nn hkkt hslack⟩
  · refine isEquilibrium_iff.mpr ⟨hρ, hρm, fun ν hν hνm ↦ ?_⟩
    rcases isProbDensity_iff.mp hρ with ⟨hρ_int, hρ_nn, hρ_mass⟩
    rcases isProbDensity_iff.mp hν with ⟨hν_int, hν_nn, hν_mass⟩
    let δ := ∫ x, ((m / (m - 1)) * ρ x ^ (m - 1) - κ * ⟪centerOfMass d ρ, (x : AmbientSpace d)⟫) *
      (ν x - ρ x) ∂sphereMeasure d
    refine ⟨δ, hasDerivWithinAt_freeEnergy_convex_combo hm hρ hν hρm hνm, ?_⟩
    have hpt : 0 ≤ᵐ[sphereMeasure d] fun x ↦
        ((m / (m - 1)) * ρ x ^ (m - 1) - κ * ⟪centerOfMass d ρ, (x : AmbientSpace d)⟫) *
          (ν x - ρ x) - lam * (ν x - ρ x) := by
      filter_upwards [hkkt, hslack, hν_nn] with x h1 h2 hνx
      have hsm : ⟪κ • centerOfMass d ρ, (x : AmbientSpace d)⟫ =
          κ * ⟪centerOfMass d ρ, (x : AmbientSpace d)⟫ := real_inner_smul_left _ _ _
      rw [hsm] at h1 h2
      have hdiff_nn : 0 ≤ (m / (m - 1)) * ρ x ^ (m - 1) -
          (lam + κ * ⟪centerOfMass d ρ, (x : AmbientSpace d)⟫) := sub_nonneg.mpr h1
      calc ((m / (m - 1)) * ρ x ^ (m - 1) - κ * ⟪centerOfMass d ρ, (x : AmbientSpace d)⟫) *
              (ν x - ρ x) - lam * (ν x - ρ x)
          = ((m / (m - 1)) * ρ x ^ (m - 1) -
              (lam + κ * ⟪centerOfMass d ρ, (x : AmbientSpace d)⟫)) * ν x -
            ((m / (m - 1)) * ρ x ^ (m - 1) -
              (lam + κ * ⟪centerOfMass d ρ, (x : AmbientSpace d)⟫)) * ρ x := by ring
        _ = ((m / (m - 1)) * ρ x ^ (m - 1) -
              (lam + κ * ⟪centerOfMass d ρ, (x : AmbientSpace d)⟫)) * ν x := by rw [h2, sub_zero]
        _ ≥ 0 := mul_nonneg hdiff_nn hνx
    have hint1 : Integrable (fun x ↦
        ((m / (m - 1)) * ρ x ^ (m - 1) - κ * ⟪centerOfMass d ρ, (x : AmbientSpace d)⟫) *
          (ν x - ρ x)) (sphereMeasure d) := by
      have hi1 : Integrable (fun x ↦ (m / (m - 1)) * (ρ x ^ (m - 1) * (ν x - ρ x)))
          (sphereMeasure d) :=
        (integrable_rpow_sub_one_mul hm hρ_int hν_int hρ_nn hν_nn hρm hνm).2.const_mul _
      have hi2 : Integrable (fun x : UnitSphere d ↦
          κ * (⟪centerOfMass d ρ, (x : AmbientSpace d)⟫ * (ν x - ρ x))) (sphereMeasure d) := by
        have h_inner_prod : Integrable
            (fun x : UnitSphere d ↦ ⟪centerOfMass d ρ, (x : AmbientSpace d)⟫ * (ν x - ρ x))
            (sphereMeasure d) :=
          (hν_int.sub hρ_int).norm.mono'
            (((continuous_const.inner continuous_subtype_val).aestronglyMeasurable).mul
              (hν_int.sub hρ_int).aestronglyMeasurable)
            (ae_of_all _ fun x ↦ by
              dsimp only [Pi.mul_apply, Pi.sub_apply]
              rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
              have hb := abs_real_inner_le_norm (centerOfMass d ρ) (x : AmbientSpace d)
              rw [norm_eq_of_mem_sphere x, mul_one] at hb
              have hmul := mul_le_mul_of_nonneg_right (hb.trans (norm_centerOfMass_le_one hρ))
                (abs_nonneg (ν x - ρ x))
              simpa only [one_mul] using hmul)
        exact h_inner_prod.const_mul κ
      exact (hi1.sub hi2).congr (ae_of_all _ fun x ↦ by dsimp only [Pi.sub_apply]; ring)
    have hint2 : Integrable (fun x ↦ lam * (ν x - ρ x)) (sphereMeasure d) :=
      (hν_int.sub hρ_int).const_mul lam
    have hint_diff : 0 ≤ ∫ x, (((m / (m - 1)) * ρ x ^ (m - 1) -
        κ * ⟪centerOfMass d ρ, (x : AmbientSpace d)⟫) * (ν x - ρ x) - lam * (ν x - ρ x))
        ∂sphereMeasure d := integral_nonneg_of_ae hpt
    have hint_lam : ∫ x, lam * (ν x - ρ x) ∂sphereMeasure d = 0 := by
      rw [integral_const_mul, integral_sub hν_int hρ_int, hν_mass, hρ_mass, sub_self, mul_zero]
    rw [integral_sub hint1 hint2, hint_lam, sub_zero] at hint_diff
    exact hint_diff

/-- Classification of all variational equilibria for $d \ge 1$, $m > 1$, and $\kappa \ge 0$:
either $\rho = \rho_{\mathrm{uni}}$ a.e., or there exist $s \in (0, 1)$ and a pole $x_0 \in
\mathbb{S}^d$ such that $\kappa_{\mathrm{eff}}(s) = \kappa$ and $\rho = \rho_*(\cdot; s, x_0)$
a.e. -/
theorem isEquilibrium_iff_canonicalProfile {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm : 1 < m)
    (hκ0 : 0 ≤ κ) {ρ : UnitSphere d → ℝ} :
    IsEquilibrium d m κ ρ ↔
      ρ =ᵐ[sphereMeasure d] uniformDensity d ∨
        ∃ s ∈ Ioo (0 : ℝ) 1, ∃ x₀ : UnitSphere d,
          effectiveKappa d m s = κ ∧ ρ =ᵐ[sphereMeasure d] canonicalProfile d m s x₀ := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · obtain ⟨hρ, -, lam, -, -, hae⟩ := (isEquilibrium_iff_exists_kkt hm).mp heq
    have hkkt_prob : IsProbDensity d (kktProfile d m lam (κ • centerOfMass d ρ)) :=
      (isProbDensity_iff.mpr ⟨(isProbDensity_iff.mp hρ).1.congr hae,
        (isProbDensity_iff.mp hρ).2.1.congr (hae.mono fun _ hx ↦ by simp [hx]),
        (integral_congr_ae hae.symm).trans (isProbDensity_iff.mp hρ).2.2⟩)
    rcases eq_or_ne (κ • centerOfMass d ρ) 0 with hv0 | hvne
    · left
      have hkkt_const : ∃ c : ℝ, kktProfile d m lam (κ • centerOfMass d ρ) = fun _ ↦ c := by
        refine ⟨((m - 1) / m) ^ (1 / (m - 1)) * max lam 0 ^ (1 / (m - 1)), ?_⟩
        ext x; rw [kktProfile_apply, hv0, inner_zero_left, add_zero]
      rcases hkkt_const with ⟨c, hc⟩
      have hc_mass : c * TauCeti.roundSphereVolume d = 1 := by
        have hm1 := (isProbDensity_iff.mp hkkt_prob).2.2
        rw [hc, integral_const, sphereMeasure_real_univ, smul_eq_mul, mul_comm] at hm1
        exact hm1
      have hc_eq : c = 1 / TauCeti.roundSphereVolume d :=
        eq_one_div_of_mul_eq_one_left hc_mass
      refine hae.trans (ae_of_all _ fun x ↦ ?_)
      rw [hc, uniformDensity_apply, hc_eq]
    · right
      have hκ_pos : 0 < κ := lt_of_le_of_ne hκ0 fun h0 ↦ hvne (by rw [← h0, zero_smul])
      have hcm_ne : centerOfMass d ρ ≠ 0 := fun h0 ↦ hvne (by rw [h0, smul_zero])
      set s : ℝ := ‖centerOfMass d ρ‖
      have hs_pos : 0 < s := norm_pos_iff.mpr hcm_ne
      have hs_lt : s < 1 := norm_centerOfMass_lt_one hd hρ
      let x₀ : UnitSphere d :=
        ⟨s⁻¹ • centerOfMass d ρ, mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos),
            inv_mul_cancel₀ hs_pos.ne'])⟩
      have hcm_eq : centerOfMass d ρ = s • (x₀ : AmbientSpace d) := by
        change centerOfMass d ρ = s • (s⁻¹ • centerOfMass d ρ)
        rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
      have hv_eq : κ • centerOfMass d ρ = (κ * s) • (x₀ : AmbientSpace d) := by
        rw [hcm_eq, smul_smul]
      have hlam_gt : -(κ * s) < lam := by
        by_contra hnot
        have hle_norm : lam ≤ -‖κ • centerOfMass d ρ‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκ_pos]; linarith
        exact not_isProbDensity_kktProfile_of_le_neg hm hle_norm hkkt_prob
      have hkkt_cm : centerOfMass d (kktProfile d m lam ((κ * s) • (x₀ : AmbientSpace d))) =
          s • (x₀ : AmbientSpace d) := by
        rw [← hv_eq, ← hcm_eq]
        conv_lhs => rw [centerOfMass_def]
        conv_rhs => rw [centerOfMass_def]
        exact integral_congr_ae (hae.symm.mono fun x hx ↦ by
          change kktProfile d m lam (κ • centerOfMass d ρ) x • (x : AmbientSpace d) =
              ρ x • (x : AmbientSpace d)
          rw [hx])
      have hkkt_prob' :
          IsProbDensity d (kktProfile d m lam ((κ * s) • (x₀ : AmbientSpace d))) := by
        rwa [← hv_eq]
      rcases le_or_gt (κ * s) lam with hfs | hcs
      · have hfs_prob : IsProbDensity d (fsProfile d m κ lam s x₀) := by
          rwa [← kktProfile_eq_fsProfile (mul_pos hκ_pos hs_pos).le hfs x₀]
        have hfs_cm : centerOfMass d (fsProfile d m κ lam s x₀) = s • (x₀ : AmbientSpace d) := by
          rwa [← kktProfile_eq_fsProfile (mul_pos hκ_pos hs_pos).le hfs x₀]
        obtain ⟨hη, hs_eq, hH⟩ :=
          fsProfile_params_of_moments hd hm hκ_pos hs_pos hfs hfs_prob hfs_cm
        set η : ℝ := -lam / (κ * s)
        have hη_eq : η = fsEtaOfS d m s := eq_fsEtaOfS_of_fsCenterRatio_eq hm hη hs_eq.symm
        have hs_mem : s ∈ Ioc 0 (criticalS d m) := by
          rw [hs_eq]
          exact (bijOn_fsCenterRatio hm).mapsTo hη
        have heff : effectiveKappa d m s = κ := by
          rw [effectiveKappa_of_mem_Ioc hs_mem, ← hη_eq, hH, inv_inv]
        have hlam_eq : canonicalLambda d m s = lam := by
          rw [canonicalLambda_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hs_pos),
            ite_eq_left_iff.mpr fun h ↦ absurd hs_mem.2 h, heff, ← hη_eq]
          dsimp only [η]
          rw [neg_div, show -κ * s * -(lam / (κ * s)) = (κ * s) * (lam / (κ * s)) by ring,
            mul_div_cancel₀ _ (mul_pos hκ_pos hs_pos).ne']
        refine ⟨s, ⟨hs_pos, hs_lt⟩, x₀, heff, hae.trans (ae_of_all _ fun x ↦ ?_)⟩
        rw [canonicalProfile_apply, hv_eq, heff, hlam_eq]
      · have hcs_prob : IsProbDensity d (csProfile d m κ lam s x₀) := by
          rwa [← kktProfile_eq_csProfile hm (mul_pos hκ_pos hs_pos) hlam_gt hcs x₀]
        have hcs_cm : centerOfMass d (csProfile d m κ lam s x₀) = s • (x₀ : AmbientSpace d) := by
          rwa [← kktProfile_eq_csProfile hm (mul_pos hκ_pos hs_pos) hlam_gt hcs x₀]
        obtain ⟨hφ, hs_eq, hlam_eq', hF⟩ :=
          csProfile_params_of_moments hd hm hκ_pos hs_pos hlam_gt hcs hcs_prob hcs_cm
        set φ : ℝ := Real.arccos (-lam / (κ * s))
        have hφ_Ioc : φ ∈ Ioc 0 Real.pi := ⟨hφ.1, hφ.2.le⟩
        have hφ_eq : φ = csPhiOfS d m s := eq_csPhiOfS_of_csCenterRatio_eq hd hm hφ_Ioc hs_eq.symm
        have hs_gt : criticalS d m < s := by
          rw [hs_eq, ← csCenterRatio_pi_eq_criticalS]
          exact strictAntiOn_csCenterRatio hd hm hφ_Ioc ⟨Real.pi_pos, le_rfl⟩ hφ.2
        have hs_mem : s ∈ Ico (criticalS d m) 1 := ⟨hs_gt.le, hs_lt⟩
        have heff : effectiveKappa d m s = κ := by
          rw [effectiveKappa_of_mem_Ico hd hm hs_mem, ← hφ_eq, hF, inv_inv]
        have hlam_eq : canonicalLambda d m s = lam := by
          rw [canonicalLambda_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hs_pos),
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hs_gt), heff, ← hφ_eq, hlam_eq']
        refine ⟨s, ⟨hs_pos, hs_lt⟩, x₀, heff, hae.trans (ae_of_all _ fun x ↦ ?_)⟩
        rw [canonicalProfile_apply, hv_eq, heff, hlam_eq]
  · rintro (huni | ⟨s, hs, x₀, rfl, hae⟩)
    · exact (isEquilibrium_congr_ae huni).mpr (isEquilibrium_uniformDensity hm)
    · refine (isEquilibrium_congr_ae hae).mpr ?_
      refine (isEquilibrium_iff_exists_kkt hm).mpr ?_
      have hs_Ico : s ∈ Ico 0 1 := ⟨hs.1.le, hs.2⟩
      have hprob := isProbDensity_canonicalProfile hd hm hs_Ico x₀
      have hcm := centerOfMass_canonicalProfile hd hm hs_Ico x₀
      refine ⟨hprob, integrable_rpow_canonicalProfile hm s x₀, canonicalLambda d m s,
        ae_of_all _ fun x ↦ ?_, ae_of_all _ fun x ↦ ?_, ae_of_all _ fun x ↦ ?_⟩
      · rw [canonicalProfile_apply, hcm, smul_smul]
        exact kktProfile_rpow_ge hm (canonicalLambda d m s)
          ((effectiveKappa d m s * s) • (x₀ : AmbientSpace d)) x
      · rw [canonicalProfile_apply, hcm, smul_smul, mul_comm]
        exact mul_kktProfile_rpow_sub_eq_zero hm (canonicalLambda d m s)
          ((effectiveKappa d m s * s) • (x₀ : AmbientSpace d)) x
      · rw [canonicalProfile_apply, hcm, smul_smul]

/-- Bregman / strict-convexity fixed-moment lower bound ($d \ge 1$, $m > 1$, $\kappa \ge 0$):
every $L^m$-integrable probability density $\rho$ with $c_\rho = s x_0$ ($s \in [0, 1)$,
$x_0 \in \mathbb{S}^d$) satisfies $E[\rho_*(\cdot; s, x_0)] \le E[\rho]$, with equality if and
only if $\rho = \rho_*(\cdot; s, x_0)$ a.e. -/
theorem freeEnergy_ge_canonicalProfile {d : ℕ} (hd : 1 ≤ d) {m κ s : ℝ} (hm : 1 < m)
    (hs : s ∈ Ico (0 : ℝ) 1) (x₀ : UnitSphere d) {ρ : UnitSphere d → ℝ}
    (hρ : IsProbDensity d ρ) (hρm : Integrable (fun x ↦ ρ x ^ m) (sphereMeasure d))
    (hcm : centerOfMass d ρ = s • (x₀ : AmbientSpace d)) :
    freeEnergy d m κ (canonicalProfile d m s x₀) ≤ freeEnergy d m κ ρ ∧
      (freeEnergy d m κ (canonicalProfile d m s x₀) = freeEnergy d m κ ρ ↔
        ρ =ᵐ[sphereMeasure d] canonicalProfile d m s x₀) := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hm_pos : 0 < 1 / (m - 1) := one_div_pos.mpr hm1
  let ρs := canonicalProfile d m s x₀
  have hρs_prob : IsProbDensity d ρs := isProbDensity_canonicalProfile hd hm hs x₀
  have hρs_m : Integrable (fun x ↦ ρs x ^ m) (sphereMeasure d) :=
    integrable_rpow_canonicalProfile hm s x₀
  have hρs_cm : centerOfMass d ρs = s • (x₀ : AmbientSpace d) :=
    centerOfMass_canonicalProfile hd hm hs x₀
  rcases isProbDensity_iff.mp hρ with ⟨hρ_int, hρ_nn, hρ_mass⟩
  rcases isProbDensity_iff.mp hρs_prob with ⟨hρs_int, hρs_nn, hρs_mass⟩
  let lam := canonicalLambda d m s
  let v : AmbientSpace d := (effectiveKappa d m s * s) • (x₀ : AmbientSpace d)
  have hρs_eq : ρs = kktProfile d m lam v := canonicalProfile_def d m s x₀
  have hkkt_ge : ∀ x : UnitSphere d,
      lam + ⟪v, (x : AmbientSpace d)⟫ ≤ (m / (m - 1)) * ρs x ^ (m - 1) := fun x ↦ by
    rw [hρs_eq]; exact kktProfile_rpow_ge hm lam v x
  have hslack : ∀ x : UnitSphere d,
      ρs x * ((m / (m - 1)) * ρs x ^ (m - 1) - (lam + ⟪v, (x : AmbientSpace d)⟫)) = 0 :=
    fun x ↦ by rw [hρs_eq]; exact mul_kktProfile_rpow_sub_eq_zero hm lam v x
  let breg : UnitSphere d → ℝ := fun x ↦
    (1 / (m - 1)) * (ρ x ^ m - ρs x ^ m) - (lam + ⟪v, (x : AmbientSpace d)⟫) * (ρ x - ρs x)
  have hbreg_nn : ∀ᵐ x ∂sphereMeasure d, 0 ≤ breg x := by
    filter_upwards [hρ_nn, hρs_nn] with x hx1 hx2
    dsimp only [breg]
    have hconv := rpow_sub_ge_mul_sub hm hx1 hx2
    have hscaled : (m / (m - 1)) * ρs x ^ (m - 1) * (ρ x - ρs x) ≤
        (1 / (m - 1)) * (ρ x ^ m - ρs x ^ m) := by
      have hm_mul := mul_le_mul_of_nonneg_left hconv hm_pos.le
      calc (m / (m - 1)) * ρs x ^ (m - 1) * (ρ x - ρs x)
          = (1 / (m - 1)) * (m * ρs x ^ (m - 1) * (ρ x - ρs x)) := by ring
        _ ≤ (1 / (m - 1)) * (ρ x ^ m - ρs x ^ m) := hm_mul
    have hdiff : 0 ≤ ((m / (m - 1)) * ρs x ^ (m - 1) - (lam + ⟪v, (x : AmbientSpace d)⟫)) *
        ρ x := mul_nonneg (sub_nonneg.mpr (hkkt_ge x)) hx1
    have hlin : (lam + ⟪v, (x : AmbientSpace d)⟫) * (ρ x - ρs x) ≤
        (m / (m - 1)) * ρs x ^ (m - 1) * (ρ x - ρs x) := by
      linarith [hslack x]
    linarith
  have hbreg_int : Integrable breg (sphereMeasure d) := by
    have h1 : Integrable (fun x ↦ (1 / (m - 1)) * (ρ x ^ m - ρs x ^ m)) (sphereMeasure d) :=
      (hρm.sub hρs_m).const_mul _
    have h2 : Integrable (fun x : UnitSphere d ↦
        (lam + ⟪v, (x : AmbientSpace d)⟫) * (ρ x - ρs x)) (sphereMeasure d) :=
      ((hρ_int.sub hρs_int).norm.const_mul (|lam| + ‖v‖)).mono'
        (((continuous_const.add (continuous_const.inner continuous_subtype_val)
          ).aestronglyMeasurable).mul (hρ_int.sub hρs_int).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          dsimp only [Pi.mul_apply, Pi.sub_apply]
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          have hb := abs_real_inner_le_norm v (x : AmbientSpace d)
          rw [norm_eq_of_mem_sphere x, mul_one] at hb
          have hbdd : |lam + ⟪v, (x : AmbientSpace d)⟫| ≤ |lam| + ‖v‖ := by
            linarith [abs_add_le lam ⟪v, (x : AmbientSpace d)⟫]
          exact mul_le_mul_of_nonneg_right hbdd (abs_nonneg _))
    exact h1.sub h2
  have hinner_diff : ∫ x, ⟪v, (x : AmbientSpace d)⟫ * (ρ x - ρs x) ∂sphereMeasure d = 0 := by
    have h_sub : Integrable (fun x : UnitSphere d ↦ (ρ x - ρs x) • (x : AmbientSpace d))
        (sphereMeasure d) :=
      (hρ_int.sub hρs_int).norm.mono'
        ((hρ_int.sub hρs_int).aestronglyMeasurable.smul continuous_subtype_val.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by rw [norm_smul, norm_eq_of_mem_sphere x, mul_one, Pi.sub_apply])
    have hclm := (innerSL ℝ v).integral_comp_comm h_sub
    have h1 : Integrable (fun x : UnitSphere d ↦ ρ x • (x : AmbientSpace d)) (sphereMeasure d) :=
      hρ_int.norm.mono'
        (hρ_int.aestronglyMeasurable.smul continuous_subtype_val.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by rw [norm_smul, norm_eq_of_mem_sphere x, mul_one])
    have h2 : Integrable (fun x : UnitSphere d ↦ ρs x • (x : AmbientSpace d)) (sphereMeasure d) :=
      hρs_int.norm.mono'
        (hρs_int.aestronglyMeasurable.smul continuous_subtype_val.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by rw [norm_smul, norm_eq_of_mem_sphere x, mul_one])
    have hcm0 : ∫ x, (ρ x - ρs x) • (x : AmbientSpace d) ∂sphereMeasure d = 0 := by
      rw [show (fun x : UnitSphere d ↦ (ρ x - ρs x) • (x : AmbientSpace d)) =
          fun x ↦ ρ x • (x : AmbientSpace d) - ρs x • (x : AmbientSpace d) by
          ext1 x; rw [sub_smul], integral_sub h1 h2, ← centerOfMass_def, ← centerOfMass_def,
        hcm, hρs_cm, sub_self]
    rw [hcm0, map_zero] at hclm
    exact (integral_congr_ae (ae_of_all _ fun x ↦ by
      simp only [innerSL_apply_apply, real_inner_smul_right, mul_comm])).trans hclm
  have hlin_zero : ∫ x, (lam + ⟪v, (x : AmbientSpace d)⟫) * (ρ x - ρs x) ∂sphereMeasure d = 0 := by
    have ha : Integrable (fun x : UnitSphere d ↦ lam * (ρ x - ρs x)) (sphereMeasure d) :=
      (hρ_int.sub hρs_int).const_mul lam
    have hb : Integrable (fun x : UnitSphere d ↦ ⟪v, (x : AmbientSpace d)⟫ * (ρ x - ρs x))
        (sphereMeasure d) :=
      ((hρ_int.sub hρs_int).norm.const_mul ‖v‖).mono'
        ((continuous_const.inner continuous_subtype_val).aestronglyMeasurable.mul
          (hρ_int.sub hρs_int).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          dsimp only [Pi.mul_apply, Pi.sub_apply]
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          have hbd := abs_real_inner_le_norm v (x : AmbientSpace d)
          rw [norm_eq_of_mem_sphere x, mul_one] at hbd
          exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _))
    rw [show (fun x : UnitSphere d ↦ (lam + ⟪v, (x : AmbientSpace d)⟫) * (ρ x - ρs x)) =
        fun x ↦ lam * (ρ x - ρs x) + ⟪v, (x : AmbientSpace d)⟫ * (ρ x - ρs x) by
        ext x; ring,
      integral_add ha hb, integral_const_mul, integral_sub hρ_int hρs_int, hρ_mass, hρs_mass,
      sub_self, mul_zero, hinner_diff, add_zero]
  have hbreg_eq : ∫ x, breg x ∂sphereMeasure d = freeEnergy d m κ ρ - freeEnergy d m κ ρs := by
    have h1 : Integrable (fun x ↦ (1 / (m - 1)) * (ρ x ^ m - ρs x ^ m)) (sphereMeasure d) :=
      (hρm.sub hρs_m).const_mul _
    have h2 : Integrable (fun x : UnitSphere d ↦
        (lam + ⟪v, (x : AmbientSpace d)⟫) * (ρ x - ρs x)) (sphereMeasure d) := by
      have hdiff := h1.sub hbreg_int
      exact hdiff.congr (ae_of_all _ fun x ↦ by dsimp only [breg, Pi.sub_apply]; ring)
    rw [show breg = fun x ↦ (1 / (m - 1)) * (ρ x ^ m - ρs x ^ m) -
        (lam + ⟪v, (x : AmbientSpace d)⟫) * (ρ x - ρs x) from rfl,
      integral_sub h1 h2, hlin_zero, sub_zero, integral_const_mul, integral_sub hρm hρs_m,
      freeEnergy_eq_entropy_sub_centerOfMass_sq hρ,
      freeEnergy_eq_entropy_sub_centerOfMass_sq hρs_prob, hcm, hρs_cm]
    ring
  have hle : freeEnergy d m κ ρs ≤ freeEnergy d m κ ρ := by
    have hnn := integral_nonneg_of_ae hbreg_nn
    rw [hbreg_eq] at hnn; linarith
  refine ⟨hle, ⟨fun heq ↦ ?_, fun hae ↦ (freeEnergy_congr_ae hae).symm⟩⟩
  have hbreg_zero : ∫ x, breg x ∂sphereMeasure d = 0 := by rw [hbreg_eq, ← heq, sub_self]
  have hzero_ae := (integral_eq_zero_iff_of_nonneg_ae hbreg_nn hbreg_int).mp hbreg_zero
  filter_upwards [hzero_ae, hρ_nn, hρs_nn] with x hx hx1 hx2
  dsimp only [Pi.zero_apply, breg] at hx
  have hconv := rpow_sub_ge_mul_sub hm hx1 hx2
  have hscaled : (m / (m - 1)) * ρs x ^ (m - 1) * (ρ x - ρs x) ≤
      (1 / (m - 1)) * (ρ x ^ m - ρs x ^ m) := by
    have hm_mul := mul_le_mul_of_nonneg_left hconv hm_pos.le
    calc (m / (m - 1)) * ρs x ^ (m - 1) * (ρ x - ρs x)
        = (1 / (m - 1)) * (m * ρs x ^ (m - 1) * (ρ x - ρs x)) := by ring
      _ ≤ (1 / (m - 1)) * (ρ x ^ m - ρs x ^ m) := hm_mul
  have hdiff : 0 ≤ ((m / (m - 1)) * ρs x ^ (m - 1) - (lam + ⟪v, (x : AmbientSpace d)⟫)) *
      ρ x := mul_nonneg (sub_nonneg.mpr (hkkt_ge x)) hx1
  have hlin : (lam + ⟪v, (x : AmbientSpace d)⟫) * (ρ x - ρs x) ≤
      (m / (m - 1)) * ρs x ^ (m - 1) * (ρ x - ρs x) := by linarith [hslack x]
  have heq_scaled : (1 / (m - 1)) * (ρ x ^ m - ρs x ^ m) =
      (m / (m - 1)) * ρs x ^ (m - 1) * (ρ x - ρs x) := by linarith
  have heq_conv : ρ x ^ m - ρs x ^ m = m * ρs x ^ (m - 1) * (ρ x - ρs x) := by
    have hmul := congrArg ((m - 1) * ·) heq_scaled
    calc ρ x ^ m - ρs x ^ m
        = (m - 1) * ((1 / (m - 1)) * (ρ x ^ m - ρs x ^ m)) := by field_simp [hm1.ne']
      _ = (m - 1) * ((m / (m - 1)) * ρs x ^ (m - 1) * (ρ x - ρs x)) := hmul
      _ = m * ρs x ^ (m - 1) * (ρ x - ρs x) := by field_simp [hm1.ne']
  exact (rpow_sub_eq_mul_sub_iff hm hx1 hx2).mp heq_conv

end Papers.arxiv_2509_23227
