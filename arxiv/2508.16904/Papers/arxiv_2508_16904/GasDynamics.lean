module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minghong Han, Bingsong Long, Hairong Yuan,
   "Uniqueness of transonic shock solutions in general approximate nozzles for steady potential
   flow", arXiv:2508.16904, https://arxiv.org/abs/2508.16904v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2508_16904.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# One-Dimensional Gas Dynamics, Mass Flux Branches, and Rankine-Hugoniot Jump

Thermodynamic and monotonicity properties of the steady isentropic polytropic gas state functions
defined in `Papers.arxiv_2508_16904.Defs`:
- positivity and ordering of the critical sonic speed `c_*` and maximum vacuum speed `u_max`;
- strict antitonicity, `C²` regularity, and explicit derivatives of density `ρ(q²)` and mass flux
  `F(u) = ρ(u²) u`;
- construction, uniqueness, `C²` regularity, and derivatives of the subsonic and supersonic inverse
  branches of `F`;
- the one-dimensional Rankine-Hugoniot jump map `rhJump`, entropy pressure increase, explicit
  derivative formula, and the algebraic first-integral equivalence;
- the oblique-shock space-like property showing that the upstream normal velocity exceeds the local
  sonic speed.
-/

public section

namespace Papers.arxiv_2508_16904

open Filter Topology

/-! ### Basic speed, density, and pressure inequalities -/

/-- The squared critical sonic speed equals `2 c₀² / (γ + 1)`. -/
theorem critSonicSpeed_sq {γ c₀ : ℝ} (hγ : 1 < γ) :
    critSonicSpeed γ c₀ ^ 2 = 2 * c₀ ^ 2 / (γ + 1) := by
  rw [critSonicSpeed_def, Real.sq_sqrt]
  positivity

/-- The squared maximum (vacuum) speed equals `2 c₀² / (γ - 1)`. -/
theorem maxSpeed_sq {γ c₀ : ℝ} (hγ : 1 < γ) :
    maxSpeed γ c₀ ^ 2 = 2 * c₀ ^ 2 / (γ - 1) := by
  rw [maxSpeed_def, Real.sq_sqrt]
  exact div_nonneg (by positivity) (by linarith)

/-- The critical sonic speed is strictly positive for `γ > 1` and `c₀ > 0`. -/
theorem critSonicSpeed_pos {γ c₀ : ℝ} (hγ : 1 < γ) (hc₀ : 0 < c₀) :
    0 < critSonicSpeed γ c₀ := by
  rw [critSonicSpeed_def]
  exact Real.sqrt_pos.mpr (by positivity)

/-- The maximum (vacuum) speed is strictly positive for `γ > 1` and `c₀ > 0`. -/
theorem maxSpeed_pos {γ c₀ : ℝ} (hγ : 1 < γ) (hc₀ : 0 < c₀) :
    0 < maxSpeed γ c₀ := by
  rw [maxSpeed_def]
  exact Real.sqrt_pos.mpr (div_pos (by positivity) (by linarith))

/-- The critical sonic speed is strictly smaller than the maximum (vacuum) speed. -/
theorem critSonicSpeed_lt_maxSpeed {γ c₀ : ℝ} (hγ : 1 < γ) (hc₀ : 0 < c₀) :
    critSonicSpeed γ c₀ < maxSpeed γ c₀ := by
  rw [critSonicSpeed_def, maxSpeed_def]
  exact Real.sqrt_lt_sqrt (by positivity)
    (div_lt_div_of_pos_left (by positivity) (by linarith) (by linarith))

/-- At the critical sonic speed, the squared local sonic speed equals the squared flow speed. -/
theorem sonicSpeedSq_crit_eq {γ c₀ : ℝ} (hγ : 1 < γ) :
    sonicSpeedSq γ c₀ (critSonicSpeed γ c₀ ^ 2) = critSonicSpeed γ c₀ ^ 2 := by
  rw [sonicSpeedSq_def, critSonicSpeed_sq hγ]
  have h1 : γ + 1 ≠ 0 := by linarith
  field_simp
  ring

/-- At the maximum (vacuum) speed, the squared local sonic speed vanishes. -/
theorem sonicSpeedSq_max_eq {γ c₀ : ℝ} (hγ : 1 < γ) :
    sonicSpeedSq γ c₀ (maxSpeed γ c₀ ^ 2) = 0 := by
  rw [sonicSpeedSq_def, maxSpeed_sq hγ]
  have h1 : γ - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- The squared local sonic speed is strictly positive below the vacuum limit. -/
theorem sonicSpeedSq_pos_of_lt_maxSpeed {γ c₀ qSq : ℝ} (hγ : 1 < γ)
    (hq : qSq < maxSpeed γ c₀ ^ 2) :
    0 < sonicSpeedSq γ c₀ qSq := by
  rw [sonicSpeedSq_def]
  rw [maxSpeed_sq hγ] at hq
  have hsub : 0 < γ - 1 := by linarith
  have hmul : (γ - 1) * qSq < 2 * c₀ ^ 2 := (lt_div_iff₀' hsub).mp hq
  linarith

/-- A state is subsonic (`q² < c²(q²)`) if and only if `q² < c_*²`. -/
theorem sonicSpeedSq_gt_iff_lt_crit {γ c₀ qSq : ℝ} (hγ : 1 < γ) :
    qSq < sonicSpeedSq γ c₀ qSq ↔ qSq < critSonicSpeed γ c₀ ^ 2 := by
  rw [sonicSpeedSq_def, critSonicSpeed_sq hγ]
  have hadd : 0 < γ + 1 := by linarith
  rw [lt_div_iff₀ hadd]
  constructor <;> intro h <;> linarith

/-- A state is supersonic (`c²(q²) < q²`) if and only if `c_*² < q²`. -/
theorem sonicSpeedSq_lt_iff_gt_crit {γ c₀ qSq : ℝ} (hγ : 1 < γ) :
    sonicSpeedSq γ c₀ qSq < qSq ↔ critSonicSpeed γ c₀ ^ 2 < qSq := by
  rw [sonicSpeedSq_def, critSonicSpeed_sq hγ]
  have hadd : 0 < γ + 1 := by linarith
  rw [div_lt_iff₀ hadd]
  constructor <;> intro h <;> linarith

/-- The mass density is strictly positive strictly below the vacuum limit. -/
theorem density_pos {γ c₀ qSq : ℝ} (hγ : 1 < γ) (hq : qSq < maxSpeed γ c₀ ^ 2) :
    0 < density γ c₀ qSq := by
  rw [density_def]
  exact Real.rpow_pos_of_pos (div_pos (sonicSpeedSq_pos_of_lt_maxSpeed hγ hq) (by linarith)) _

/-- Polytropic relation `ρ(q²)^(γ - 1) = c²(q²) / γ` below the vacuum limit. -/
theorem density_pow_sub_one {γ c₀ qSq : ℝ} (hγ : 1 < γ) (hq : qSq < maxSpeed γ c₀ ^ 2) :
    (density γ c₀ qSq) ^ (γ - 1) = sonicSpeedSq γ c₀ qSq / γ := by
  rw [density_def, ← Real.rpow_mul (div_nonneg (sonicSpeedSq_pos_of_lt_maxSpeed hγ hq).le
    (by linarith))]
  have hne : γ - 1 ≠ 0 := by linarith
  rw [one_div_mul_cancel hne, Real.rpow_one]

/-- Mass density is strictly decreasing in the squared speed below the vacuum limit. -/
theorem density_strictAnti {γ c₀ q1 q2 : ℝ} (hγ : 1 < γ) (h12 : q1 < q2)
    (h2 : q2 < maxSpeed γ c₀ ^ 2) :
    density γ c₀ q2 < density γ c₀ q1 := by
  rw [density_def, density_def]
  apply Real.rpow_lt_rpow
  · exact div_nonneg (sonicSpeedSq_pos_of_lt_maxSpeed hγ h2).le (by linarith)
  · apply div_lt_div_of_pos_right _ (by linarith)
    rw [sonicSpeedSq_def, sonicSpeedSq_def]
    have hsub : 0 < (γ - 1) / 2 := by linarith
    nlinarith
  · exact one_div_pos.mpr (by linarith)

/-- Scalar pressure is strictly decreasing in the squared speed below the vacuum limit. -/
theorem pressure_strictAnti {γ c₀ q1 q2 : ℝ} (hγ : 1 < γ) (h12 : q1 < q2)
    (h2 : q2 < maxSpeed γ c₀ ^ 2) :
    pressure γ c₀ q2 < pressure γ c₀ q1 := by
  rw [pressure_def, pressure_def]
  exact Real.rpow_lt_rpow (density_pos hγ h2).le (density_strictAnti hγ h12 h2) (by linarith)

/-! ### Continuity, derivatives, and monotonicity of density and mass flux -/

/-- The density function is globally continuous for `γ > 1`. -/
theorem continuous_density {γ c₀ : ℝ} (hγ : 1 < γ) : Continuous (density γ c₀) := by
  have hfun : density γ c₀ = fun q => ((c₀ ^ 2 - (γ - 1) / 2 * q) / γ) ^ (1 / (γ - 1)) := by
    ext q
    rw [density_def, sonicSpeedSq_def]
  rw [hfun]
  have hlin : Continuous (fun q : ℝ => (c₀ ^ 2 - (γ - 1) / 2 * q) / γ) := by
    fun_prop
  exact (Real.continuous_rpow_const (one_div_nonneg.mpr (by linarith))).comp hlin

/-- The one-dimensional mass flux is globally continuous for `γ > 1`. -/
theorem continuous_massFlux {γ c₀ : ℝ} (hγ : 1 < γ) : Continuous (massFlux γ c₀) := by
  have hfun : massFlux γ c₀ = fun u => density γ c₀ (u ^ 2) * u := by
    ext u
    rw [massFlux_def]
  rw [hfun]
  exact ((continuous_density hγ).comp (continuous_pow 2)).mul continuous_id

/-- Explicit derivative of the mass density with respect to squared speed. -/
theorem hasDerivAt_density {γ c₀ qSq : ℝ} (hγ : 1 < γ) (hq : qSq < maxSpeed γ c₀ ^ 2) :
    HasDerivAt (density γ c₀) (-density γ c₀ qSq / (2 * sonicSpeedSq γ c₀ qSq)) qSq := by
  have hc2 : 0 < sonicSpeedSq γ c₀ qSq := sonicSpeedSq_pos_of_lt_maxSpeed hγ hq
  have hg_pos : 0 < sonicSpeedSq γ c₀ qSq / γ := div_pos hc2 (by linarith)
  have hlin : HasDerivAt (fun q : ℝ => (c₀ ^ 2 - (γ - 1) / 2 * q) / γ)
      (-((γ - 1) / 2) / γ) qSq := by
    have h1 : HasDerivAt (fun q : ℝ => c₀ ^ 2 - (γ - 1) / 2 * q) (-((γ - 1) / 2)) qSq := by
      simpa using ((hasDerivAt_id qSq).const_mul ((γ - 1) / 2)).const_sub (c₀ ^ 2)
    exact h1.div_const γ
  have hrpow := hlin.rpow_const (p := 1 / (γ - 1)) (Or.inl (by
    rw [← sonicSpeedSq_def]
    exact hg_pos.ne'))
  have hfun : density γ c₀ = fun q => ((c₀ ^ 2 - (γ - 1) / 2 * q) / γ) ^ (1 / (γ - 1)) := by
    ext q
    rw [density_def, sonicSpeedSq_def]
  rw [← hfun] at hrpow
  convert hrpow using 1
  rw [density_def, ← sonicSpeedSq_def, Real.rpow_sub hg_pos, Real.rpow_one]
  have hγ1 : γ - 1 ≠ 0 := by linarith
  have hγ0 : γ ≠ 0 := by linarith
  have hc2ne : sonicSpeedSq γ c₀ qSq ≠ 0 := hc2.ne'
  field_simp

/-- Mass density is `C²` strictly below the vacuum limit. -/
theorem contDiffAt_density {γ c₀ qSq : ℝ} (hγ : 1 < γ) (hq : qSq < maxSpeed γ c₀ ^ 2) :
    ContDiffAt ℝ 2 (density γ c₀) qSq := by
  have hc2 : 0 < sonicSpeedSq γ c₀ qSq := sonicSpeedSq_pos_of_lt_maxSpeed hγ hq
  have hne : (c₀ ^ 2 - (γ - 1) / 2 * qSq) / γ ≠ 0 := by
    rw [← sonicSpeedSq_def]
    exact (div_pos hc2 (by linarith)).ne'
  have hfun : density γ c₀ = fun q => ((c₀ ^ 2 - (γ - 1) / 2 * q) / γ) ^ (1 / (γ - 1)) := by
    ext q
    rw [density_def, sonicSpeedSq_def]
  rw [hfun]
  have hlin : ContDiffAt ℝ 2 (fun q : ℝ => (c₀ ^ 2 - (γ - 1) / 2 * q) / γ) qSq :=
    (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).div_const γ
  exact (Real.contDiffAt_rpow_const_of_ne (p := 1 / (γ - 1)) hne).comp qSq hlin

/-- Explicit derivative of the one-dimensional mass flux `F(u) = ρ(u²) u`. -/
theorem hasDerivAt_massFlux {γ c₀ u : ℝ} (hγ : 1 < γ) (hu : u ^ 2 < maxSpeed γ c₀ ^ 2) :
    HasDerivAt (massFlux γ c₀)
      (density γ c₀ (u ^ 2) * (1 - u ^ 2 / sonicSpeedSq γ c₀ (u ^ 2))) u := by
  have hc2 : 0 < sonicSpeedSq γ c₀ (u ^ 2) := sonicSpeedSq_pos_of_lt_maxSpeed hγ hu
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
    simpa using hasDerivAt_pow 2 u
  have hcomp : HasDerivAt (fun x : ℝ => density γ c₀ (x ^ 2))
      (-density γ c₀ (u ^ 2) / (2 * sonicSpeedSq γ c₀ (u ^ 2)) * (2 * u)) u :=
    HasDerivAt.comp (h := fun x : ℝ => x ^ 2) u (hasDerivAt_density hγ hu) hsq
  have hmul : HasDerivAt (fun x : ℝ => density γ c₀ (x ^ 2) * x)
      (-density γ c₀ (u ^ 2) / (2 * sonicSpeedSq γ c₀ (u ^ 2)) * (2 * u) * u +
        density γ c₀ (u ^ 2) * 1) u :=
    hcomp.mul (hasDerivAt_id' u)
  have hfun : massFlux γ c₀ = fun x => density γ c₀ (x ^ 2) * x := by
    ext x
    rw [massFlux_def]
  rw [← hfun] at hmul
  convert hmul using 1
  have hc2ne : sonicSpeedSq γ c₀ (u ^ 2) ≠ 0 := hc2.ne'
  field_simp
  ring

/-- The one-dimensional mass flux is `C²` strictly below the vacuum speed. -/
theorem contDiffAt_massFlux {γ c₀ u : ℝ} (hγ : 1 < γ) (hu : u ^ 2 < maxSpeed γ c₀ ^ 2) :
    ContDiffAt ℝ 2 (massFlux γ c₀) u := by
  have hfun : massFlux γ c₀ = fun x => density γ c₀ (x ^ 2) * x := by
    ext x
    rw [massFlux_def]
  rw [hfun]
  have hsq : ContDiffAt ℝ 2 (fun x : ℝ => x ^ 2) u := contDiffAt_id.pow 2
  have hcomp : ContDiffAt ℝ 2 (fun x : ℝ => density γ c₀ (x ^ 2)) u :=
    ContDiffAt.comp (f := fun x : ℝ => x ^ 2) u (contDiffAt_density hγ hu) hsq
  exact hcomp.mul contDiffAt_id

/-- The mass flux vanishes at zero flow speed. -/
@[simp]
theorem massFlux_zero (γ c₀ : ℝ) : massFlux γ c₀ 0 = 0 := by
  rw [massFlux_def, mul_zero]

/-- The mass flux vanishes at the maximum (vacuum) speed. -/
theorem massFlux_maxSpeed {γ c₀ : ℝ} (hγ : 1 < γ) :
    massFlux γ c₀ (maxSpeed γ c₀) = 0 := by
  rw [massFlux_def, density_def, sonicSpeedSq_max_eq hγ, zero_div]
  have hp : 1 / (γ - 1) ≠ 0 := one_div_ne_zero (by linarith)
  rw [Real.zero_rpow hp, zero_mul]

/-- The mass flux is strictly positive on `(0, u_max)`. -/
theorem massFlux_pos {γ c₀ u : ℝ} (hγ : 1 < γ) (hu0 : 0 < u) (hum : u < maxSpeed γ c₀) :
    0 < massFlux γ c₀ u := by
  rw [massFlux_def]
  have hsq : u ^ 2 < maxSpeed γ c₀ ^ 2 := by nlinarith
  exact mul_pos (density_pos hγ hsq) hu0

/-- The critical sonic mass flux `F(c_*)` is strictly positive. -/
theorem massFlux_crit_pos {γ c₀ : ℝ} (hγ : 1 < γ) (hc₀ : 0 < c₀) :
    0 < massFlux γ c₀ (critSonicSpeed γ c₀) :=
  massFlux_pos hγ (critSonicSpeed_pos hγ hc₀) (critSonicSpeed_lt_maxSpeed hγ hc₀)

/-- The mass flux is strictly increasing on the subsonic interval `[0, c_*]`. -/
theorem massFlux_strictMonoOn_subsonic {γ c₀ : ℝ} (hγ : 1 < γ) (hc₀ : 0 < c₀) :
    StrictMonoOn (massFlux γ c₀) (Set.Icc 0 (critSonicSpeed γ c₀)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_massFlux hγ).continuousOn
  intro u hu
  rw [interior_Icc] at hu
  have hlt : critSonicSpeed γ c₀ < maxSpeed γ c₀ := critSonicSpeed_lt_maxSpeed hγ hc₀
  have hsq_crit : u ^ 2 < critSonicSpeed γ c₀ ^ 2 := by nlinarith [hu.1, hu.2]
  have hsq_max : u ^ 2 < maxSpeed γ c₀ ^ 2 := by
    have : critSonicSpeed γ c₀ ^ 2 < maxSpeed γ c₀ ^ 2 := by
      nlinarith [critSonicSpeed_pos hγ hc₀]
    linarith
  rw [(hasDerivAt_massFlux hγ hsq_max).deriv]
  have hc2_pos : 0 < sonicSpeedSq γ c₀ (u ^ 2) := sonicSpeedSq_pos_of_lt_maxSpeed hγ hsq_max
  have hu_lt_c2 : u ^ 2 < sonicSpeedSq γ c₀ (u ^ 2) :=
    (sonicSpeedSq_gt_iff_lt_crit hγ).mpr hsq_crit
  have hfac : 0 < 1 - u ^ 2 / sonicSpeedSq γ c₀ (u ^ 2) := by
    rw [sub_pos, div_lt_one hc2_pos]
    exact hu_lt_c2
  exact mul_pos (density_pos hγ hsq_max) hfac

/-- The mass flux is strictly decreasing on the supersonic interval `[c_*, u_max]`. -/
theorem massFlux_strictAntiOn_supersonic {γ c₀ : ℝ} (hγ : 1 < γ) (hc₀ : 0 < c₀) :
    StrictAntiOn (massFlux γ c₀) (Set.Icc (critSonicSpeed γ c₀) (maxSpeed γ c₀)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_massFlux hγ).continuousOn
  intro u hu
  rw [interior_Icc] at hu
  have hcpos : 0 < critSonicSpeed γ c₀ := critSonicSpeed_pos hγ hc₀
  have hsq_crit : critSonicSpeed γ c₀ ^ 2 < u ^ 2 := by nlinarith [hu.1]
  have hsq_max : u ^ 2 < maxSpeed γ c₀ ^ 2 := by nlinarith [hu.1, hu.2]
  rw [(hasDerivAt_massFlux hγ hsq_max).deriv]
  have hc2_pos : 0 < sonicSpeedSq γ c₀ (u ^ 2) := sonicSpeedSq_pos_of_lt_maxSpeed hγ hsq_max
  have hc2_lt_u : sonicSpeedSq γ c₀ (u ^ 2) < u ^ 2 :=
    (sonicSpeedSq_lt_iff_gt_crit hγ).mpr hsq_crit
  have hfac : 1 - u ^ 2 / sonicSpeedSq γ c₀ (u ^ 2) < 0 := by
    rw [sub_neg, one_lt_div hc2_pos]
    exact hc2_lt_u
  exact mul_neg_of_pos_of_neg (density_pos hγ hsq_max) hfac

/-- On `[0, u_max]`, the mass flux attains its global maximum at the critical sonic speed `c_*`. -/
theorem massFlux_le_crit {γ c₀ u : ℝ} (hγ : 1 < γ) (hc₀ : 0 < c₀)
    (hu0 : 0 ≤ u) (hum : u ≤ maxSpeed γ c₀) :
    massFlux γ c₀ u ≤ massFlux γ c₀ (critSonicSpeed γ c₀) := by
  by_cases h : u ≤ critSonicSpeed γ c₀
  · exact (massFlux_strictMonoOn_subsonic hγ hc₀).monotoneOn
      ⟨hu0, h⟩ ⟨(critSonicSpeed_pos hγ hc₀).le, le_rfl⟩ h
  · push Not at h
    exact (massFlux_strictAntiOn_supersonic hγ hc₀).antitoneOn
      ⟨le_rfl, (critSonicSpeed_lt_maxSpeed hγ hc₀).le⟩ ⟨h.le, hum⟩ h.le

/-- On `[0, u_max]`, the mass flux is strictly below `F(c_*)` away from `c_*`. -/
theorem massFlux_lt_crit {γ c₀ u : ℝ} (hγ : 1 < γ) (hc₀ : 0 < c₀)
    (hu0 : 0 ≤ u) (hum : u ≤ maxSpeed γ c₀) (hne : u ≠ critSonicSpeed γ c₀) :
    massFlux γ c₀ u < massFlux γ c₀ (critSonicSpeed γ c₀) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact massFlux_strictMonoOn_subsonic hγ hc₀
      ⟨hu0, h.le⟩ ⟨(critSonicSpeed_pos hγ hc₀).le, le_rfl⟩ h
  · exact massFlux_strictAntiOn_supersonic hγ hc₀
      ⟨le_rfl, (critSonicSpeed_lt_maxSpeed hγ hc₀).le⟩ ⟨h.le, hum⟩ h

/-! ### Subsonic and supersonic inverse branches of the mass flux -/

/-- Subsonic inverse branch of the one-dimensional mass flux `F : (0, c_*) → (0, F(c_*))`. -/
noncomputable def subsonicRoot (γ c₀ m : ℝ) : ℝ :=
  Classical.epsilon (fun u => u ∈ Set.Ioo 0 (critSonicSpeed γ c₀) ∧ massFlux γ c₀ u = m)

/-- Supersonic inverse branch of the one-dimensional mass flux `F : (c_*, u_max) → (0, F(c_*))`. -/
noncomputable def supersonicRoot (γ c₀ m : ℝ) : ℝ :=
  Classical.epsilon (fun u => u ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀) ∧
    massFlux γ c₀ u = m)

private lemma exists_subsonic_preimage {γ c₀ m : ℝ} (hγ : 1 < γ) (hc₀ : 0 < c₀)
    (hm0 : 0 < m) (hmc : m < massFlux γ c₀ (critSonicSpeed γ c₀)) :
    ∃ u, u ∈ Set.Ioo 0 (critSonicSpeed γ c₀) ∧ massFlux γ c₀ u = m := by
  have hle : (0 : ℝ) ≤ critSonicSpeed γ c₀ := (critSonicSpeed_pos hγ hc₀).le
  have hmem : m ∈ Set.Ioo (massFlux γ c₀ 0) (massFlux γ c₀ (critSonicSpeed γ c₀)) := by
    rw [massFlux_zero]
    exact ⟨hm0, hmc⟩
  exact intermediate_value_Ioo hle (continuous_massFlux hγ).continuousOn hmem

private lemma exists_supersonic_preimage {γ c₀ m : ℝ} (hγ : 1 < γ) (hc₀ : 0 < c₀)
    (hm0 : 0 < m) (hmc : m < massFlux γ c₀ (critSonicSpeed γ c₀)) :
    ∃ u, u ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀) ∧ massFlux γ c₀ u = m := by
  have hle : critSonicSpeed γ c₀ ≤ maxSpeed γ c₀ := (critSonicSpeed_lt_maxSpeed hγ hc₀).le
  have hmem : m ∈ Set.Ioo (massFlux γ c₀ (maxSpeed γ c₀))
      (massFlux γ c₀ (critSonicSpeed γ c₀)) := by
    rw [massFlux_maxSpeed hγ]
    exact ⟨hm0, hmc⟩
  exact intermediate_value_Ioo' hle (continuous_massFlux hγ).continuousOn hmem

/-- The subsonic root lies in the open subsonic interval `(0, c_*)`. -/
theorem subsonicRoot_mem {γ c₀ m : ℝ} (hγ : 1 < γ) (hc₀ : 0 < c₀)
    (hm0 : 0 < m) (hmc : m < massFlux γ c₀ (critSonicSpeed γ c₀)) :
    subsonicRoot γ c₀ m ∈ Set.Ioo 0 (critSonicSpeed γ c₀) :=
  (Classical.epsilon_spec (exists_subsonic_preimage hγ hc₀ hm0 hmc)).1

/-- Applying `massFlux` to `subsonicRoot` recovers the prescribed mass flux `m`. -/
theorem massFlux_subsonicRoot {γ c₀ m : ℝ} (hγ : 1 < γ) (hc₀ : 0 < c₀)
    (hm0 : 0 < m) (hmc : m < massFlux γ c₀ (critSonicSpeed γ c₀)) :
    massFlux γ c₀ (subsonicRoot γ c₀ m) = m :=
  (Classical.epsilon_spec (exists_subsonic_preimage hγ hc₀ hm0 hmc)).2

/-- Any subsonic solution of `F(u) = m` coincides with `subsonicRoot γ c₀ m`. -/
theorem subsonicRoot_unique {γ c₀ m u : ℝ} (hγ : 1 < γ) (hc₀ : 0 < c₀)
    (hm0 : 0 < m) (hmc : m < massFlux γ c₀ (critSonicSpeed γ c₀))
    (hu : u ∈ Set.Ioo 0 (critSonicSpeed γ c₀)) (hF : massFlux γ c₀ u = m) :
    u = subsonicRoot γ c₀ m := by
  have hmem := subsonicRoot_mem hγ hc₀ hm0 hmc
  have hFm := massFlux_subsonicRoot hγ hc₀ hm0 hmc
  exact (massFlux_strictMonoOn_subsonic hγ hc₀).injOn
    ⟨hu.1.le, hu.2.le⟩ ⟨hmem.1.le, hmem.2.le⟩ (hF.trans hFm.symm)

/-- The supersonic root lies in the open supersonic interval `(c_*, u_max)`. -/
theorem supersonicRoot_mem {γ c₀ m : ℝ} (hγ : 1 < γ) (hc₀ : 0 < c₀)
    (hm0 : 0 < m) (hmc : m < massFlux γ c₀ (critSonicSpeed γ c₀)) :
    supersonicRoot γ c₀ m ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀) :=
  (Classical.epsilon_spec (exists_supersonic_preimage hγ hc₀ hm0 hmc)).1

/-- Applying `massFlux` to `supersonicRoot` recovers the prescribed mass flux `m`. -/
theorem massFlux_supersonicRoot {γ c₀ m : ℝ} (hγ : 1 < γ) (hc₀ : 0 < c₀)
    (hm0 : 0 < m) (hmc : m < massFlux γ c₀ (critSonicSpeed γ c₀)) :
    massFlux γ c₀ (supersonicRoot γ c₀ m) = m :=
  (Classical.epsilon_spec (exists_supersonic_preimage hγ hc₀ hm0 hmc)).2

/-- Any supersonic solution of `F(u) = m` coincides with `supersonicRoot γ c₀ m`. -/
theorem supersonicRoot_unique {γ c₀ m u : ℝ} (hγ : 1 < γ) (hc₀ : 0 < c₀)
    (hm0 : 0 < m) (hmc : m < massFlux γ c₀ (critSonicSpeed γ c₀))
    (hu : u ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀)) (hF : massFlux γ c₀ u = m) :
    u = supersonicRoot γ c₀ m := by
  have hmem := supersonicRoot_mem hγ hc₀ hm0 hmc
  have hFm := massFlux_supersonicRoot hγ hc₀ hm0 hmc
  exact (massFlux_strictAntiOn_supersonic hγ hc₀).injOn
    ⟨hu.1.le, hu.2.le⟩ ⟨hmem.1.le, hmem.2.le⟩ (hF.trans hFm.symm)

/-- Local inverse regularity and derivative transfer for a `C²` scalar map with nonzero
derivative. -/
private lemma hasDerivAt_and_contDiffAt_of_local_left_inverse
    {f g : ℝ → ℝ} {u f' : ℝ}
    (hC2 : ContDiffAt ℝ 2 f u) (hderiv : HasDerivAt f f' u) (hf' : f' ≠ 0)
    (hleft : ∀ᶠ x in 𝓝 u, g (f x) = x) :
    HasDerivAt g (1 / f') (f u) ∧ ContDiffAt ℝ 2 g (f u) := by
  let e : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun x => x * f'
      invFun := fun x => x * f'⁻¹
      left_inv := fun x => by simp [mul_assoc, mul_inv_cancel₀ hf']
      right_inv := fun x => by simp [mul_assoc, inv_mul_cancel₀ hf']
      map_add' := fun x y => add_mul x y f'
      map_smul' := fun r x => by simp [mul_assoc]
      continuous_toFun := continuous_id.mul continuous_const
      continuous_invFun := continuous_id.mul continuous_const }
  have heq : ContinuousLinearMap.toSpanSingleton ℝ f' = (e : ℝ →L[ℝ] ℝ) := by
    ext
    simp [e]
  have hfe : HasFDerivAt f (e : ℝ →L[ℝ] ℝ) u := by
    have h1 := hderiv.hasFDerivAt
    rwa [heq] at h1
  have hstrictF : HasStrictFDerivAt f (e : ℝ →L[ℝ] ℝ) u :=
    hC2.hasStrictFDerivAt hfe (by decide)
  have hstrictD : HasStrictDerivAt f f' u := by
    rw [hasStrictDerivAt_iff_hasStrictFDerivAt, heq]
    exact hstrictF
  have hderiv_g : HasDerivAt g (1 / f') (f u) := by
    rw [one_div]
    exact (hstrictD.to_local_left_inverse hf' hleft).hasDerivAt
  have hev : g =ᶠ[𝓝 (f u)] hC2.localInverse hfe (by decide) :=
    hstrictF.localInverse_unique hleft
  have hC2_g : ContDiffAt ℝ 2 g (f u) :=
    (hC2.to_localInverse hfe (by decide)).congr_of_eventuallyEq hev
  exact ⟨hderiv_g, hC2_g⟩

private lemma subsonicRoot_deriv_and_contDiff {γ c₀ m : ℝ} (hγ : 1 < γ) (hc₀ : 0 < c₀)
    (hm0 : 0 < m) (hmc : m < massFlux γ c₀ (critSonicSpeed γ c₀)) :
    HasDerivAt (subsonicRoot γ c₀)
      (1 / (density γ c₀ (subsonicRoot γ c₀ m ^ 2)
        * (1 - subsonicRoot γ c₀ m ^ 2 / sonicSpeedSq γ c₀ (subsonicRoot γ c₀ m ^ 2)))) m ∧
    ContDiffAt ℝ 2 (subsonicRoot γ c₀) m := by
  set u := subsonicRoot γ c₀ m
  have hu : u ∈ Set.Ioo 0 (critSonicSpeed γ c₀) := subsonicRoot_mem hγ hc₀ hm0 hmc
  have hFu : massFlux γ c₀ u = m := massFlux_subsonicRoot hγ hc₀ hm0 hmc
  have hsq_crit : u ^ 2 < critSonicSpeed γ c₀ ^ 2 := by nlinarith [hu.1, hu.2]
  have hsq_max : u ^ 2 < maxSpeed γ c₀ ^ 2 := by
    have : critSonicSpeed γ c₀ ^ 2 < maxSpeed γ c₀ ^ 2 := by
      nlinarith [critSonicSpeed_pos hγ hc₀, critSonicSpeed_lt_maxSpeed hγ hc₀]
    linarith
  have hc2_pos : 0 < sonicSpeedSq γ c₀ (u ^ 2) := sonicSpeedSq_pos_of_lt_maxSpeed hγ hsq_max
  have hf'_pos : 0 < density γ c₀ (u ^ 2) * (1 - u ^ 2 / sonicSpeedSq γ c₀ (u ^ 2)) := by
    apply mul_pos (density_pos hγ hsq_max)
    rw [sub_pos, div_lt_one hc2_pos]
    exact (sonicSpeedSq_gt_iff_lt_crit hγ).mpr hsq_crit
  have hleft : ∀ᶠ x in 𝓝 u, subsonicRoot γ c₀ (massFlux γ c₀ x) = x := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with x hx
    have hFx0 : 0 < massFlux γ c₀ x :=
      massFlux_pos hγ hx.1 (hx.2.trans (critSonicSpeed_lt_maxSpeed hγ hc₀))
    have hFxc : massFlux γ c₀ x < massFlux γ c₀ (critSonicSpeed γ c₀) :=
      massFlux_lt_crit hγ hc₀ hx.1.le (hx.2.le.trans (critSonicSpeed_lt_maxSpeed hγ hc₀).le)
        hx.2.ne
    exact (subsonicRoot_unique hγ hc₀ hFx0 hFxc hx rfl).symm
  have hres := hasDerivAt_and_contDiffAt_of_local_left_inverse
    (contDiffAt_massFlux hγ hsq_max) (hasDerivAt_massFlux hγ hsq_max) hf'_pos.ne' hleft
  simpa [hFu] using hres

private lemma supersonicRoot_deriv_and_contDiff {γ c₀ m : ℝ} (hγ : 1 < γ) (hc₀ : 0 < c₀)
    (hm0 : 0 < m) (hmc : m < massFlux γ c₀ (critSonicSpeed γ c₀)) :
    HasDerivAt (supersonicRoot γ c₀)
      (1 / (density γ c₀ (supersonicRoot γ c₀ m ^ 2)
        * (1 - supersonicRoot γ c₀ m ^ 2 / sonicSpeedSq γ c₀ (supersonicRoot γ c₀ m ^ 2)))) m ∧
    ContDiffAt ℝ 2 (supersonicRoot γ c₀) m := by
  set u := supersonicRoot γ c₀ m
  have hu : u ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀) :=
    supersonicRoot_mem hγ hc₀ hm0 hmc
  have hFu : massFlux γ c₀ u = m := massFlux_supersonicRoot hγ hc₀ hm0 hmc
  have hcpos : 0 < critSonicSpeed γ c₀ := critSonicSpeed_pos hγ hc₀
  have hsq_crit : critSonicSpeed γ c₀ ^ 2 < u ^ 2 := by nlinarith [hu.1]
  have hsq_max : u ^ 2 < maxSpeed γ c₀ ^ 2 := by nlinarith [hu.1, hu.2]
  have hc2_pos : 0 < sonicSpeedSq γ c₀ (u ^ 2) := sonicSpeedSq_pos_of_lt_maxSpeed hγ hsq_max
  have hf'_neg : density γ c₀ (u ^ 2) * (1 - u ^ 2 / sonicSpeedSq γ c₀ (u ^ 2)) < 0 := by
    apply mul_neg_of_pos_of_neg (density_pos hγ hsq_max)
    rw [sub_neg, one_lt_div hc2_pos]
    exact (sonicSpeedSq_lt_iff_gt_crit hγ).mpr hsq_crit
  have hleft : ∀ᶠ x in 𝓝 u, supersonicRoot γ c₀ (massFlux γ c₀ x) = x := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with x hx
    have hFx0 : 0 < massFlux γ c₀ x :=
      massFlux_pos hγ (hcpos.trans hx.1) hx.2
    have hFxc : massFlux γ c₀ x < massFlux γ c₀ (critSonicSpeed γ c₀) :=
      massFlux_lt_crit hγ hc₀ (hcpos.trans hx.1).le hx.2.le hx.1.ne'
    exact (supersonicRoot_unique hγ hc₀ hFx0 hFxc hx rfl).symm
  have hres := hasDerivAt_and_contDiffAt_of_local_left_inverse
    (contDiffAt_massFlux hγ hsq_max) (hasDerivAt_massFlux hγ hsq_max) hf'_neg.ne hleft
  simpa [hFu] using hres

/-- Explicit derivative of the subsonic inverse branch `subsonicRoot`. -/
theorem hasDerivAt_subsonicRoot {γ c₀ m : ℝ} (hγ : 1 < γ) (hc₀ : 0 < c₀)
    (hm0 : 0 < m) (hmc : m < massFlux γ c₀ (critSonicSpeed γ c₀)) :
    HasDerivAt (subsonicRoot γ c₀)
      (1 / (density γ c₀ (subsonicRoot γ c₀ m ^ 2)
        * (1 - subsonicRoot γ c₀ m ^ 2 / sonicSpeedSq γ c₀ (subsonicRoot γ c₀ m ^ 2)))) m :=
  (subsonicRoot_deriv_and_contDiff hγ hc₀ hm0 hmc).1

/-- Explicit derivative of the supersonic inverse branch `supersonicRoot`. -/
theorem hasDerivAt_supersonicRoot {γ c₀ m : ℝ} (hγ : 1 < γ) (hc₀ : 0 < c₀)
    (hm0 : 0 < m) (hmc : m < massFlux γ c₀ (critSonicSpeed γ c₀)) :
    HasDerivAt (supersonicRoot γ c₀)
      (1 / (density γ c₀ (supersonicRoot γ c₀ m ^ 2)
        * (1 - supersonicRoot γ c₀ m ^ 2 / sonicSpeedSq γ c₀ (supersonicRoot γ c₀ m ^ 2)))) m :=
  (supersonicRoot_deriv_and_contDiff hγ hc₀ hm0 hmc).1

/-- The subsonic inverse branch `subsonicRoot` is `C²` on `(0, F(c_*))`. -/
theorem contDiffAt_subsonicRoot {γ c₀ m : ℝ} (hγ : 1 < γ) (hc₀ : 0 < c₀)
    (hm0 : 0 < m) (hmc : m < massFlux γ c₀ (critSonicSpeed γ c₀)) :
    ContDiffAt ℝ 2 (subsonicRoot γ c₀) m :=
  (subsonicRoot_deriv_and_contDiff hγ hc₀ hm0 hmc).2

/-- The supersonic inverse branch `supersonicRoot` is `C²` on `(0, F(c_*))`. -/
theorem contDiffAt_supersonicRoot {γ c₀ m : ℝ} (hγ : 1 < γ) (hc₀ : 0 < c₀)
    (hm0 : 0 < m) (hmc : m < massFlux γ c₀ (critSonicSpeed γ c₀)) :
    ContDiffAt ℝ 2 (supersonicRoot γ c₀) m :=
  (supersonicRoot_deriv_and_contDiff hγ hc₀ hm0 hmc).2

/-! ### Rankine-Hugoniot jump map and algebraic first-integral equivalence -/

/-- One-dimensional Rankine-Hugoniot jump map sending a supersonic upstream speed `u_m`
to the unique subsonic downstream speed `u_p` with identical mass flux. -/
noncomputable def rhJump (γ c₀ u_m : ℝ) : ℝ :=
  subsonicRoot γ c₀ (massFlux γ c₀ u_m)

lemma rhJump_def (γ c₀ u_m : ℝ) :
    rhJump γ c₀ u_m = subsonicRoot γ c₀ (massFlux γ c₀ u_m) := by rfl

/-- The downstream speed after a Rankine-Hugoniot jump lies in `(0, c_*)`. -/
theorem rhJump_mem {γ c₀ u_m : ℝ} (hγ : 1 < γ) (hc₀ : 0 < c₀)
    (hu : u_m ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀)) :
    rhJump γ c₀ u_m ∈ Set.Ioo 0 (critSonicSpeed γ c₀) := by
  have hu0 : 0 < u_m := (critSonicSpeed_pos hγ hc₀).trans hu.1
  have hF0 : 0 < massFlux γ c₀ u_m := massFlux_pos hγ hu0 hu.2
  have hFc : massFlux γ c₀ u_m < massFlux γ c₀ (critSonicSpeed γ c₀) :=
    massFlux_lt_crit hγ hc₀ hu0.le hu.2.le hu.1.ne'
  rw [rhJump_def]
  exact subsonicRoot_mem hγ hc₀ hF0 hFc

/-- Mass flux is conserved across the one-dimensional Rankine-Hugoniot jump. -/
theorem rhJump_massFlux {γ c₀ u_m : ℝ} (hγ : 1 < γ) (hc₀ : 0 < c₀)
    (hu : u_m ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀)) :
    massFlux γ c₀ (rhJump γ c₀ u_m) = massFlux γ c₀ u_m := by
  have hu0 : 0 < u_m := (critSonicSpeed_pos hγ hc₀).trans hu.1
  have hF0 : 0 < massFlux γ c₀ u_m := massFlux_pos hγ hu0 hu.2
  have hFc : massFlux γ c₀ u_m < massFlux γ c₀ (critSonicSpeed γ c₀) :=
    massFlux_lt_crit hγ hc₀ hu0.le hu.2.le hu.1.ne'
  rw [rhJump_def]
  exact massFlux_subsonicRoot hγ hc₀ hF0 hFc

/-- Entropy condition: pressure strictly increases across a transonic Rankine-Hugoniot jump. -/
theorem rhJump_pressure_gt {γ c₀ u_m : ℝ} (hγ : 1 < γ) (hc₀ : 0 < c₀)
    (hu : u_m ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀)) :
    pressure γ c₀ (u_m ^ 2) < pressure γ c₀ (rhJump γ c₀ u_m ^ 2) := by
  have hp : rhJump γ c₀ u_m ∈ Set.Ioo 0 (critSonicSpeed γ c₀) := rhJump_mem hγ hc₀ hu
  have hlt : rhJump γ c₀ u_m < u_m := hp.2.trans hu.1
  have hsq : rhJump γ c₀ u_m ^ 2 < u_m ^ 2 := by nlinarith [hp.1]
  have hmax : u_m ^ 2 < maxSpeed γ c₀ ^ 2 := by
    nlinarith [(critSonicSpeed_pos hγ hc₀).trans hu.1, hu.2]
  exact pressure_strictAnti hγ hsq hmax

/-- Explicit derivative formula for the one-dimensional Rankine-Hugoniot jump map. -/
theorem hasDerivAt_rhJump {γ c₀ u_m : ℝ} (hγ : 1 < γ) (hc₀ : 0 < c₀)
    (hu : u_m ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀)) :
    HasDerivAt (rhJump γ c₀)
      (((sonicSpeedSq γ c₀ (u_m ^ 2) - u_m ^ 2) * u_m ^ (γ - 2)) /
        ((sonicSpeedSq γ c₀ (rhJump γ c₀ u_m ^ 2) - rhJump γ c₀ u_m ^ 2) *
          rhJump γ c₀ u_m ^ (γ - 2))) u_m := by
  set u_p := rhJump γ c₀ u_m
  have hu0 : 0 < u_m := (critSonicSpeed_pos hγ hc₀).trans hu.1
  have hF0 : 0 < massFlux γ c₀ u_m := massFlux_pos hγ hu0 hu.2
  have hFc : massFlux γ c₀ u_m < massFlux γ c₀ (critSonicSpeed γ c₀) :=
    massFlux_lt_crit hγ hc₀ hu0.le hu.2.le hu.1.ne'
  have hp : u_p ∈ Set.Ioo 0 (critSonicSpeed γ c₀) := rhJump_mem hγ hc₀ hu
  have hsq_m : u_m ^ 2 < maxSpeed γ c₀ ^ 2 := by nlinarith [hu0, hu.2]
  have hsq_p : u_p ^ 2 < maxSpeed γ c₀ ^ 2 := by
    have : u_p < maxSpeed γ c₀ := hp.2.trans (critSonicSpeed_lt_maxSpeed hγ hc₀)
    nlinarith [hp.1]
  have hfun : rhJump γ c₀ = subsonicRoot γ c₀ ∘ massFlux γ c₀ := by
    ext x
    rw [Function.comp_apply, rhJump_def]
  rw [hfun]
  have hcomp := (hasDerivAt_subsonicRoot hγ hc₀ hF0 hFc).comp u_m (hasDerivAt_massFlux hγ hsq_m)
  convert hcomp using 1
  -- Set up positivity and nonvanishing facts for the algebraic simplification.
  have hρm_pos : 0 < density γ c₀ (u_m ^ 2) := density_pos hγ hsq_m
  have hρp_pos : 0 < density γ c₀ (u_p ^ 2) := density_pos hγ hsq_p
  have hcm_pos : 0 < sonicSpeedSq γ c₀ (u_m ^ 2) := sonicSpeedSq_pos_of_lt_maxSpeed hγ hsq_m
  have hcp_pos : 0 < sonicSpeedSq γ c₀ (u_p ^ 2) := sonicSpeedSq_pos_of_lt_maxSpeed hγ hsq_p
  have hup_pos : 0 < u_p := hp.1
  have hcp_gt : u_p ^ 2 < sonicSpeedSq γ c₀ (u_p ^ 2) :=
    (sonicSpeedSq_gt_iff_lt_crit hγ).mpr (by nlinarith [hp.1, hp.2])
  have hdiff_p_ne : sonicSpeedSq γ c₀ (u_p ^ 2) - u_p ^ 2 ≠ 0 := by linarith
  have hflux : density γ c₀ (u_p ^ 2) * u_p = density γ c₀ (u_m ^ 2) * u_m := by
    simpa [massFlux_def] using rhJump_massFlux hγ hc₀ hu
  -- Relate `c_m²` and `c_p²` via `ρ^(γ - 1) = c² / γ` and `ρ_p u_p = ρ_m u_m`.
  have hratio_c : sonicSpeedSq γ c₀ (u_m ^ 2) * u_m ^ (γ - 1) =
      sonicSpeedSq γ c₀ (u_p ^ 2) * u_p ^ (γ - 1) := by
    have hpow_m := density_pow_sub_one hγ hsq_m
    have hpow_p := density_pow_sub_one hγ hsq_p
    have hγ0 : γ ≠ 0 := by linarith
    have h1 : sonicSpeedSq γ c₀ (u_m ^ 2) = γ * density γ c₀ (u_m ^ 2) ^ (γ - 1) := by
      field_simp [hγ0] at hpow_m ⊢
      linarith
    have h2 : sonicSpeedSq γ c₀ (u_p ^ 2) = γ * density γ c₀ (u_p ^ 2) ^ (γ - 1) := by
      field_simp [hγ0] at hpow_p ⊢
      linarith
    rw [h1, h2, mul_assoc, mul_assoc, ← Real.mul_rpow hρm_pos.le hu0.le,
      ← Real.mul_rpow hρp_pos.le hup_pos.le, hflux]
  -- Rewrite `u^(γ - 2)` as `u^(γ - 1) / u`.
  have hm2 : u_m ^ (γ - 2) = u_m ^ (γ - 1) / u_m := by
    have : γ - 2 = (γ - 1) - 1 := by ring
    rw [this, Real.rpow_sub hu0, Real.rpow_one]
  have hp2 : u_p ^ (γ - 2) = u_p ^ (γ - 1) / u_p := by
    have : γ - 2 = (γ - 1) - 1 := by ring
    rw [this, Real.rpow_sub hup_pos, Real.rpow_one]
  change ((sonicSpeedSq γ c₀ (u_m ^ 2) - u_m ^ 2) * u_m ^ (γ - 2)) /
      ((sonicSpeedSq γ c₀ (u_p ^ 2) - u_p ^ 2) * u_p ^ (γ - 2)) =
    1 / (density γ c₀ (u_p ^ 2) * (1 - u_p ^ 2 / sonicSpeedSq γ c₀ (u_p ^ 2))) *
      (density γ c₀ (u_m ^ 2) * (1 - u_m ^ 2 / sonicSpeedSq γ c₀ (u_m ^ 2)))
  rw [hm2, hp2]
  have hum_pow_ne : u_m ^ (γ - 1) ≠ 0 := (Real.rpow_pos_of_pos hu0 _).ne'
  have hup_pow_ne : u_p ^ (γ - 1) ≠ 0 := (Real.rpow_pos_of_pos hup_pos _).ne'
  have hρm_ne : density γ c₀ (u_m ^ 2) ≠ 0 := hρm_pos.ne'
  have hρp_ne : density γ c₀ (u_p ^ 2) ≠ 0 := hρp_pos.ne'
  have hcm_ne : sonicSpeedSq γ c₀ (u_m ^ 2) ≠ 0 := hcm_pos.ne'
  have hcp_ne : sonicSpeedSq γ c₀ (u_p ^ 2) ≠ 0 := hcp_pos.ne'
  have hu0_ne : u_m ≠ 0 := hu0.ne'
  have hup_ne : u_p ≠ 0 := hup_pos.ne'
  have h1p : 1 - u_p ^ 2 / sonicSpeedSq γ c₀ (u_p ^ 2) =
      (sonicSpeedSq γ c₀ (u_p ^ 2) - u_p ^ 2) / sonicSpeedSq γ c₀ (u_p ^ 2) := by
    field_simp
  have h1m : 1 - u_m ^ 2 / sonicSpeedSq γ c₀ (u_m ^ 2) =
      (sonicSpeedSq γ c₀ (u_m ^ 2) - u_m ^ 2) / sonicSpeedSq γ c₀ (u_m ^ 2) := by
    field_simp
  rw [h1p, h1m]
  field_simp
  calc
    sonicSpeedSq γ c₀ (u_m ^ 2) * (sonicSpeedSq γ c₀ (u_m ^ 2) - u_m ^ 2) *
        u_m ^ (γ - 1) * u_p * density γ c₀ (u_p ^ 2)
      = (sonicSpeedSq γ c₀ (u_m ^ 2) - u_m ^ 2) *
          (sonicSpeedSq γ c₀ (u_m ^ 2) * u_m ^ (γ - 1)) *
          (density γ c₀ (u_p ^ 2) * u_p) := by ring
    _ = (sonicSpeedSq γ c₀ (u_m ^ 2) - u_m ^ 2) *
          (sonicSpeedSq γ c₀ (u_p ^ 2) * u_p ^ (γ - 1)) *
          (density γ c₀ (u_m ^ 2) * u_m) := by rw [hratio_c, hflux]
    _ = u_m * (sonicSpeedSq γ c₀ (u_m ^ 2) - u_m ^ 2) * sonicSpeedSq γ c₀ (u_p ^ 2) *
          u_p ^ (γ - 1) * density γ c₀ (u_m ^ 2) := by ring

/-- The derivative of the Rankine-Hugoniot jump map is strictly negative on `(c_*, u_max)`. -/
theorem rhJump_deriv_neg {γ c₀ u_m : ℝ} (hγ : 1 < γ) (hc₀ : 0 < c₀)
    (hu : u_m ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀)) :
    ((sonicSpeedSq γ c₀ (u_m ^ 2) - u_m ^ 2) * u_m ^ (γ - 2)) /
      ((sonicSpeedSq γ c₀ (rhJump γ c₀ u_m ^ 2) - rhJump γ c₀ u_m ^ 2) *
        rhJump γ c₀ u_m ^ (γ - 2)) < 0 := by
  have hu0 : 0 < u_m := (critSonicSpeed_pos hγ hc₀).trans hu.1
  have hp : rhJump γ c₀ u_m ∈ Set.Ioo 0 (critSonicSpeed γ c₀) := rhJump_mem hγ hc₀ hu
  have hnum_neg : sonicSpeedSq γ c₀ (u_m ^ 2) - u_m ^ 2 < 0 := by
    have : sonicSpeedSq γ c₀ (u_m ^ 2) < u_m ^ 2 :=
      (sonicSpeedSq_lt_iff_gt_crit hγ).mpr (by nlinarith [critSonicSpeed_pos hγ hc₀, hu.1])
    linarith
  have hden_pos : 0 < sonicSpeedSq γ c₀ (rhJump γ c₀ u_m ^ 2) - rhJump γ c₀ u_m ^ 2 := by
    have : rhJump γ c₀ u_m ^ 2 < sonicSpeedSq γ c₀ (rhJump γ c₀ u_m ^ 2) :=
      (sonicSpeedSq_gt_iff_lt_crit hγ).mpr (by nlinarith [hp.1, hp.2])
    linarith
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos hnum_neg (Real.rpow_pos_of_pos hu0 _))
    (mul_pos hden_pos (Real.rpow_pos_of_pos hp.1 _))

/-- Algebraic first-integral equivalence relating the polytropic area-velocity identity to
conservation of the cross-sectional mass flux `F(u) · s`. -/
theorem algebraic_first_integral_iff {γ c₀ u u₀ s s₀ : ℝ} (hγ : 1 < γ)
    (hu0 : 0 < u) (hum : u < maxSpeed γ c₀)
    (hu₀0 : 0 < u₀) (hu₀m : u₀ < maxSpeed γ c₀)
    (hs : 0 < s) (hs₀ : 0 < s₀) :
    (2 * c₀ ^ 2 - (γ - 1) * u ^ 2) * (u * s) ^ (γ - 1) =
      (2 * c₀ ^ 2 - (γ - 1) * u₀ ^ 2) * (u₀ * s₀) ^ (γ - 1) ↔
    massFlux γ c₀ u * s = massFlux γ c₀ u₀ * s₀ := by
  have hrewrite : ∀ x t : ℝ, 0 < x → x < maxSpeed γ c₀ → 0 < t →
      (2 * c₀ ^ 2 - (γ - 1) * x ^ 2) * (x * t) ^ (γ - 1) =
        2 * γ * (massFlux γ c₀ x * t) ^ (γ - 1) := by
    intro x t hx0 hxm ht0
    have hsq : x ^ 2 < maxSpeed γ c₀ ^ 2 := by nlinarith
    have hρ_pos : 0 < density γ c₀ (x ^ 2) := density_pos hγ hsq
    have hpow := density_pow_sub_one hγ hsq
    have hγ0 : γ ≠ 0 := by linarith
    have hc2 : 2 * c₀ ^ 2 - (γ - 1) * x ^ 2 = 2 * sonicSpeedSq γ c₀ (x ^ 2) := by
      rw [sonicSpeedSq_def]
      ring
    have hs2 : sonicSpeedSq γ c₀ (x ^ 2) = γ * density γ c₀ (x ^ 2) ^ (γ - 1) := by
      field_simp [hγ0] at hpow ⊢
      linarith
    rw [hc2, hs2, massFlux_def, mul_assoc (density γ c₀ (x ^ 2)) x t,
      Real.mul_rpow hρ_pos.le (mul_pos hx0 ht0).le]
    ring
  rw [hrewrite u s hu0 hum hs, hrewrite u₀ s₀ hu₀0 hu₀m hs₀]
  have h2γ : 2 * γ ≠ 0 := by linarith
  have hA : 0 ≤ massFlux γ c₀ u * s := (mul_pos (massFlux_pos hγ hu0 hum) hs).le
  have hB : 0 ≤ massFlux γ c₀ u₀ * s₀ := (mul_pos (massFlux_pos hγ hu₀0 hu₀m) hs₀).le
  rw [mul_right_inj' h2γ]
  exact Real.rpow_left_inj hA hB (by linarith)

/-! ### Oblique-shock space-like property -/

/-- Across a transonic shock connecting a supersonic upstream state `(v_t, v_nm)` to a subsonic
downstream state `(v_t, v_np)` with matching normal mass flux, the upstream normal velocity
strictly exceeds the local sonic speed (`c²(v_t² + v_nm²) < v_nm²`). -/
theorem oblique_shock_normal_supersonic {γ c₀ v_t v_nm v_np : ℝ} (hγ : 1 < γ)
    (hsup : critSonicSpeed γ c₀ ^ 2 < v_t ^ 2 + v_nm ^ 2)
    (hmax : v_t ^ 2 + v_nm ^ 2 < maxSpeed γ c₀ ^ 2)
    (hsub : v_t ^ 2 + v_np ^ 2 < critSonicSpeed γ c₀ ^ 2)
    (hrh : density γ c₀ (v_t ^ 2 + v_nm ^ 2) * v_nm =
      density γ c₀ (v_t ^ 2 + v_np ^ 2) * v_np) :
    sonicSpeedSq γ c₀ (v_t ^ 2 + v_nm ^ 2) < v_nm ^ 2 := by
  -- Reduce to an effective 1D flow with stagnation sound speed `c̃₀ = √(c²(v_t²))`.
  have hvt_lt : v_t ^ 2 < maxSpeed γ c₀ ^ 2 := by nlinarith [sq_nonneg v_nm]
  have hc_eff_sq_pos : 0 < sonicSpeedSq γ c₀ (v_t ^ 2) :=
    sonicSpeedSq_pos_of_lt_maxSpeed hγ hvt_lt
  set c_eff := Real.sqrt (sonicSpeedSq γ c₀ (v_t ^ 2))
  have hc_eff_pos : 0 < c_eff := Real.sqrt_pos.mpr hc_eff_sq_pos
  have hc_eff_sq : c_eff ^ 2 = sonicSpeedSq γ c₀ (v_t ^ 2) := Real.sq_sqrt hc_eff_sq_pos.le
  have hsonic_eff : ∀ v : ℝ,
      sonicSpeedSq γ c_eff (v ^ 2) = sonicSpeedSq γ c₀ (v_t ^ 2 + v ^ 2) := by
    intro v
    rw [sonicSpeedSq_def, sonicSpeedSq_def, hc_eff_sq, sonicSpeedSq_def]
    ring
  have hdens_eff : ∀ v : ℝ,
      density γ c_eff (v ^ 2) = density γ c₀ (v_t ^ 2 + v ^ 2) := by
    intro v
    rw [density_def, density_def, hsonic_eff]
  -- Compare magnitudes of the normal velocities and equate effective 1D mass fluxes.
  have hvp_lt_vm_sq : v_np ^ 2 < v_nm ^ 2 := by linarith
  have habs_lt : |v_np| < |v_nm| := by
    rwa [← sq_lt_sq]
  have hmax_p : v_t ^ 2 + v_np ^ 2 < maxSpeed γ c₀ ^ 2 := by linarith
  have hρm_pos : 0 < density γ c₀ (v_t ^ 2 + v_nm ^ 2) := density_pos hγ hmax
  have hρp_pos : 0 < density γ c₀ (v_t ^ 2 + v_np ^ 2) := density_pos hγ hmax_p
  have hflux_abs : massFlux γ c_eff |v_nm| = massFlux γ c_eff |v_np| := by
    rw [massFlux_def, massFlux_def, sq_abs, sq_abs, hdens_eff, hdens_eff]
    have h1 := congrArg abs hrh
    rw [abs_mul, abs_mul, abs_of_pos hρm_pos, abs_of_pos hρp_pos] at h1
    exact h1
  -- If `v_nm² ≤ c²`, both `|v_np|` and `|v_nm|` lie in the strictly increasing subsonic branch.
  by_contra hle
  push Not at hle
  have hnot_sup : ¬ (critSonicSpeed γ c_eff ^ 2 < |v_nm| ^ 2) := by
    rw [← sonicSpeedSq_lt_iff_gt_crit hγ, sq_abs, hsonic_eff]
    exact not_lt.mpr hle
  have hsq_le : |v_nm| ^ 2 ≤ critSonicSpeed γ c_eff ^ 2 := not_lt.mp hnot_sup
  have hvm_le_crit : |v_nm| ≤ critSonicSpeed γ c_eff := by
    nlinarith [abs_nonneg v_nm, critSonicSpeed_pos hγ hc_eff_pos]
  have hlt_flux : massFlux γ c_eff |v_np| < massFlux γ c_eff |v_nm| :=
    massFlux_strictMonoOn_subsonic hγ hc_eff_pos
      ⟨abs_nonneg v_np, habs_lt.le.trans hvm_le_crit⟩
      ⟨abs_nonneg v_nm, hvm_le_crit⟩
      habs_lt
  linarith

end Papers.arxiv_2508_16904
