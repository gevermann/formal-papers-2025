module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Jafarimoghaddam, Manuel Soler, María
   Cerezo-Magaña, "A Surrogate Framework for General Cruise-Phase Optimization of Commercial
   Aircraft", arXiv:2509.00972, https://arxiv.org/abs/2509.00972. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.IntermediateValue

/-!
# ISA Aerodynamics, Small-Bank Secant Approximation, and Bandwidth Averaging

Formalization of three components from Jafarimoghaddam, Soler, and Cerezo-Magaña
(`arXiv:2509.00972`), proved under standard Lean axioms:

1. **Heading-angle dynamics and small-bank approximation**: `bankAngle_tan_eq`,
   `cos_le_one_sub_sq_div_two_add_pow_four_div_24`, `secant_sub_one_sub_half_sq_bound`, and
   `secant_deg6_estimate`.
2. **ISA atmosphere, Cavcar–Cavcar drag polar, thrust, and fuel rate**: `FlightModelParams`,
   `boeing767Params`, ISA positivity (`isaPressure_pos`, `isaDensity_pos`),
   `cavcarDrag_eq_quadratic_in_mass`, and `boeing767_cruise_positivity`.
3. **Bandwidth averaging strategy**: `flightTimeRatioBound`, `effectiveArcRatio`,
   `arcLengthChordRatio`, central-angle existence/uniqueness
   (`existsUnique_arcCentralAngle_of_mem_Ioo`) and range sharpness
   (`not_exists_arcCentralAngle_of_ge_pi_div_two`), circular-arc sagitta and diagonal-strip
   geometry, and `L∞` wind-field scaling with `domainAverageSpeed` bounds.
-/

public section

namespace Papers.arxiv_2509_00972

open scoped BigOperators Topology ENNReal

/-! ### Part 1: Heading-Angle Dynamics and Small-Bank Secant Approximation -/

/-- In a level coordinated turn (`L cos μ = m g`, `L sin μ = m v² / r`), `tan μ = v² / (r g)`. -/
theorem bankAngle_tan_eq {L m g v r μ : ℝ}
    (hL_vert : L * Real.cos μ = m * g) (hL_horiz : L * Real.sin μ = m * v ^ 2 / r)
    (hm : m ≠ 0) (hg : g ≠ 0) (hcos : Real.cos μ ≠ 0) :
    Real.tan μ = v ^ 2 / (r * g) := by
  apply mul_left_cancel₀ (mul_ne_zero hm hg)
  calc
    m * g * Real.tan μ = (L * Real.cos μ) * (Real.sin μ / Real.cos μ) := by
      rw [hL_vert, Real.tan_eq_sin_div_cos]
    _ = L * Real.sin μ := by field_simp [hcos]
    _ = m * v ^ 2 / r := hL_horiz
    _ = m * g * (v ^ 2 / (r * g)) := by by_cases hr : r = 0 <;> [simp [hr]; field_simp [hr, hg]]

/-- Global fourth-order Taylor upper bound `cos μ ≤ 1 - μ² / 2 + μ⁴ / 24` for all `μ : ℝ`. -/
theorem cos_le_one_sub_sq_div_two_add_pow_four_div_24 (μ : ℝ) :
    Real.cos μ ≤ 1 - μ ^ 2 / 2 + μ ^ 4 / 24 := by
  let f : ℝ → ℝ := fun x ↦ 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x
  let f' : ℝ → ℝ := fun x ↦ -x + x ^ 3 / 6 + Real.sin x
  have hf'_deriv : ∀ x, HasDerivAt f' (-1 + x ^ 2 / 2 + Real.cos x) x := fun x ↦ by
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 6) (x ^ 2 / 2) x := by
      convert (hasDerivAt_pow 3 x).div_const (6 : ℝ) using 1; ring
    exact ((hasDerivAt_id' x).neg.add h2).add (Real.hasDerivAt_sin x)
  have hf_deriv : ∀ x, HasDerivAt f (f' x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2 / 2) (-x) x := by
      convert (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2) using 1; ring
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 4 / 24) (x ^ 3 / 6) x := by
      convert (hasDerivAt_pow 4 x).div_const (24 : ℝ) using 1; ring
    convert (h1.add h2).sub (Real.hasDerivAt_cos x) using 1; simp only [f']; ring
  have hf'_mono : Monotone f' := monotone_of_deriv_nonneg (fun x ↦ (hf'_deriv x).differentiableAt)
    fun x ↦ by rw [(hf'_deriv x).deriv]; linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
  have hf_mono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hf_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hf_deriv t).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [(hf_deriv t).deriv]
        have h0 : f' 0 = 0 := by simp [f']
        linarith [hf'_mono (le_of_lt (by simpa [interior_Ici] using ht))]
  have hnonneg : 0 ≤ f |μ| := by
    have h0 : f 0 = 0 := by simp [f]
    linarith [hf_mono (Set.mem_Ici.mpr le_rfl) (abs_nonneg μ) (abs_nonneg μ)]
  have h4 : |μ| ^ 4 = μ ^ 4 := by
    calc |μ| ^ 4 = (|μ| ^ 2) ^ 2 := by ring
      _ = (μ ^ 2) ^ 2 := by rw [sq_abs]
      _ = μ ^ 4 := by ring
  have heq : f |μ| = f μ := by simp only [f, sq_abs, Real.cos_abs, h4]
  rw [heq] at hnonneg; dsimp only [f] at hnonneg; linarith

/-- Quantitative small-bank secant error bound: for `|μ| ≤ 1 / 2`,
`0 ≤ 1 / cos μ - (1 + μ² / 2)` and `|1 / cos μ - (1 + μ² / 2)| ≤ (2 / 7) * μ⁴`. -/
theorem secant_sub_one_sub_half_sq_bound {μ : ℝ} (hμ : |μ| ≤ 1 / 2) :
    0 ≤ 1 / Real.cos μ - (1 + μ ^ 2 / 2) ∧
      |1 / Real.cos μ - (1 + μ ^ 2 / 2)| ≤ (2 / 7 : ℝ) * μ ^ 4 := by
  have hμ2 : μ ^ 2 ≤ 1 / 4 := by
    have h : |μ| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [abs_nonneg μ]
    rw [sq_abs] at h; linarith
  have hcos_lb : 1 - μ ^ 2 / 2 ≤ Real.cos μ := Real.one_sub_sq_div_two_le_cos
  have hcos_ub := cos_le_one_sub_sq_div_two_add_pow_four_div_24 μ
  have hcos_ge : (7 / 8 : ℝ) ≤ Real.cos μ := by linarith
  have hcos_pos : 0 < Real.cos μ := by linarith
  have hdiff : 1 / Real.cos μ - (1 + μ ^ 2 / 2) =
      (1 - (1 + μ ^ 2 / 2) * Real.cos μ) / Real.cos μ := by field_simp [ne_of_gt hcos_pos]
  have hfac_pos : 0 ≤ 1 + μ ^ 2 / 2 := by positivity
  have hnum_lb : 0 ≤ 1 - (1 + μ ^ 2 / 2) * Real.cos μ := by
    have h1 := mul_le_mul_of_nonneg_left hcos_ub hfac_pos
    have h2 : (1 + μ ^ 2 / 2) * (1 - μ ^ 2 / 2 + μ ^ 4 / 24) =
        1 - μ ^ 4 * (5 / 24 - μ ^ 2 / 48) := by ring
    have h3 : 0 ≤ μ ^ 4 * (5 / 24 - μ ^ 2 / 48) := mul_nonneg (by positivity) (by linarith)
    linarith
  have hnum_ub : 1 - (1 + μ ^ 2 / 2) * Real.cos μ ≤ μ ^ 4 / 4 := by
    have h1 := mul_le_mul_of_nonneg_left hcos_lb hfac_pos; nlinarith
  have hge0 : 0 ≤ 1 / Real.cos μ - (1 + μ ^ 2 / 2) := by
    rw [hdiff]; exact div_nonneg hnum_lb (le_of_lt hcos_pos)
  refine ⟨hge0, ?_⟩
  rw [abs_of_nonneg hge0, hdiff, div_le_iff₀ hcos_pos]
  calc 1 - (1 + μ ^ 2 / 2) * Real.cos μ ≤ μ ^ 4 / 4 := hnum_ub
    _ = (2 / 7 : ℝ) * μ ^ 4 * (7 / 8) := by ring
    _ ≤ (2 / 7 : ℝ) * μ ^ 4 * Real.cos μ := mul_le_mul_of_nonneg_left hcos_ge (by positivity)

/-- Numerical secant estimate at `μ = 6° = 6 * π / 180`: `1 < 1 / cos μ < 1.006`. -/
theorem secant_deg6_estimate :
    1 < 1 / Real.cos (6 * (Real.pi / 180)) ∧ 1 / Real.cos (6 * (Real.pi / 180)) < 1.006 := by
  set μ : ℝ := 6 * (Real.pi / 180)
  have hμ_pos : 0 < μ := by dsimp only [μ]; linarith [Real.pi_gt_d4]
  have hμ_lt : μ < 0.105 := by dsimp only [μ]; linarith [Real.pi_lt_d4]
  obtain ⟨hge, hle⟩ := secant_sub_one_sub_half_sq_bound (by rw [abs_of_pos hμ_pos]; linarith)
  rw [abs_of_nonneg hge] at hle
  have hμ2 : μ ^ 2 < 0.105 ^ 2 := by nlinarith
  have hμ4 : μ ^ 4 < 0.105 ^ 4 := by nlinarith [sq_nonneg μ]
  exact ⟨by nlinarith, by linarith⟩

/-! ### Part 2: ISA Atmosphere, Cavcar–Cavcar Drag Polar, Thrust, and Fuel Rate -/

/-- Physical and aerodynamic constants for the ISA atmosphere, Cavcar–Cavcar compressible drag
polar, maximum thrust, and specific fuel consumption models. -/
@[ext]
structure FlightModelParams where
  /-- Compressible zero-lift drag coefficients `k_{0,p}` (`p = 1, ..., 5`). -/
  k0 : Fin 5 → ℝ
  /-- Compressible linear-lift drag coefficients `k_{1,p}` (`p = 1, ..., 5`). -/
  k1 : Fin 5 → ℝ
  /-- Compressible quadratic-lift drag coefficients `k_{2,p}` (`p = 1, ..., 5`). -/
  k2 : Fin 5 → ℝ
  /-- Incompressible zero-lift drag coefficient `C_{D,0,i}`. -/
  cd0i : ℝ
  /-- Incompressible linear-lift drag coefficient `C_{D,1,i}`. -/
  cd1i : ℝ
  /-- Incompressible quadratic-lift drag coefficient `C_{D,2,i}`. -/
  cd2i : ℝ
  /-- Wing reference surface area `s` (`m²`). -/
  wingArea : ℝ
  /-- Sea-level reference atmospheric pressure `P₀` (`Pa`). -/
  p0 : ℝ
  /-- Sea-level reference thrust `T₀` (`N`). -/
  t0 : ℝ
  /-- Sea-level reference specific fuel consumption `C_{s,0}` (`kg N⁻¹ s⁻¹`). -/
  cs0 : ℝ
  /-- Specific ideal gas constant for dry air `R̄` (`J kg⁻¹ K⁻¹`). -/
  rGas : ℝ
  /-- Isentropic expansion factor `c₀`. -/
  c0 : ℝ
  /-- Standard gravitational acceleration `g` (`m s⁻²`). -/
  g : ℝ
  /-- Sea-level reference temperature `Θ₀` (`K`). -/
  theta0 : ℝ
  /-- Tropospheric temperature lapse rate `β` (`K m⁻¹`). -/
  beta : ℝ

/-- Exact flight model constants for the Boeing 767-300ER aircraft. -/
noncomputable def boeing767Params : FlightModelParams :=
  ⟨![0.0067, -0.1861, 2.2420, -6.4350, 6.3428], ![0.0962, -0.7602, -1.2870, 3.7925, -2.7672],
   ![-0.1317, 1.3427, -1.2839, 5.0164, 0.0000], 0.01322, -0.00610, 0.06000, 283.3, 101325,
   500000, 9e-6, 287.04, 1.4, 9.81, 288.15, 0.0065⟩
theorem boeing767Params_def : boeing767Params =
    ⟨![0.0067, -0.1861, 2.2420, -6.4350, 6.3428], ![0.0962, -0.7602, -1.2870, 3.7925, -2.7672],
     ![-0.1317, 1.3427, -1.2839, 5.0164, 0.0000], 0.01322, -0.00610, 0.06000, 283.3, 101325,
     500000, 9e-6, 287.04, 1.4, 9.81, 288.15, 0.0065⟩ := by rfl

/-- Maximum takeoff weight (MTOW) of the Boeing 767-300ER in kilograms. -/
noncomputable def boeing767MTOW : ℝ := 186880
theorem boeing767MTOW_def : boeing767MTOW = 186880 := by rfl

/-- Maximum fuel capacity of the Boeing 767-300ER in kilograms. -/
noncomputable def boeing767MaxFuel : ℝ := 73635
theorem boeing767MaxFuel_def : boeing767MaxFuel = 73635 := by rfl

/-- ISA tropospheric temperature `Θ(h) = Θ₀ - β h`. -/
noncomputable def isaTemp (P : FlightModelParams) (h : ℝ) : ℝ := P.theta0 - P.beta * h
theorem isaTemp_def (P : FlightModelParams) : isaTemp P = fun h ↦ P.theta0 - P.beta * h := by rfl
@[simp] theorem isaTemp_apply (P : FlightModelParams) (h : ℝ) :
    isaTemp P h = P.theta0 - P.beta * h := by rfl

/-- ISA atmospheric pressure `P(h) = P₀ (Θ(h) / Θ₀)^(g / (β R̄))`. -/
noncomputable def isaPressure (P : FlightModelParams) (h : ℝ) : ℝ :=
  P.p0 * (isaTemp P h / P.theta0) ^ (P.g / (P.beta * P.rGas))
theorem isaPressure_def (P : FlightModelParams) :
    isaPressure P = fun h ↦ P.p0 * (isaTemp P h / P.theta0) ^ (P.g / (P.beta * P.rGas)) := by rfl
@[simp] theorem isaPressure_apply (P : FlightModelParams) (h : ℝ) :
    isaPressure P h = P.p0 * (isaTemp P h / P.theta0) ^ (P.g / (P.beta * P.rGas)) := by rfl

/-- ISA air density `ρ(h) = P(h) / (R̄ Θ(h))`. -/
noncomputable def isaDensity (P : FlightModelParams) (h : ℝ) : ℝ :=
  isaPressure P h / (P.rGas * isaTemp P h)
theorem isaDensity_def (P : FlightModelParams) :
    isaDensity P = fun h ↦ isaPressure P h / (P.rGas * isaTemp P h) := by rfl
@[simp] theorem isaDensity_apply (P : FlightModelParams) (h : ℝ) :
    isaDensity P h = isaPressure P h / (P.rGas * isaTemp P h) := by rfl

/-- ISA pressure is strictly positive whenever `P₀ > 0`, `Θ₀ > 0`, and `Θ(h) > 0`. -/
theorem isaPressure_pos {P : FlightModelParams} {h : ℝ}
    (hp0 : 0 < P.p0) (ht0 : 0 < P.theta0) (hT : 0 < isaTemp P h) : 0 < isaPressure P h := by
  rw [isaPressure_apply]; exact mul_pos hp0 (Real.rpow_pos_of_pos (div_pos hT ht0) _)

/-- ISA air density is strictly positive whenever `P₀ > 0`, `Θ₀ > 0`, `R̄ > 0`, and `Θ(h) > 0`. -/
theorem isaDensity_pos {P : FlightModelParams} {h : ℝ}
    (hp0 : 0 < P.p0) (ht0 : 0 < P.theta0) (hR : 0 < P.rGas) (hT : 0 < isaTemp P h) :
    0 < isaDensity P h := by
  rw [isaDensity_apply]; exact div_pos (isaPressure_pos hp0 ht0 hT) (mul_pos hR hT)

/-- Local Mach number `M = v / √(c₀ R̄ Θ(h))`. -/
noncomputable def machNumber (P : FlightModelParams) (v h : ℝ) : ℝ :=
  v / Real.sqrt (P.c0 * P.rGas * isaTemp P h)
theorem machNumber_def (P : FlightModelParams) :
    machNumber P = fun v h ↦ v / Real.sqrt (P.c0 * P.rGas * isaTemp P h) := by rfl
@[simp] theorem machNumber_apply (P : FlightModelParams) (v h : ℝ) :
    machNumber P v h = v / Real.sqrt (P.c0 * P.rGas * isaTemp P h) := by rfl

/-- Compressibility factor `K̄(M) = (M - 0.4)² / √(1 - M²)` for `M ≥ 0.4`, else `0`. -/
noncomputable def compressibilityFactor (M : ℝ) : ℝ :=
  if 0.4 ≤ M then (M - 0.4) ^ 2 / Real.sqrt (1 - M ^ 2) else 0
theorem compressibilityFactor_def : compressibilityFactor =
    fun M ↦ if 0.4 ≤ M then (M - 0.4) ^ 2 / Real.sqrt (1 - M ^ 2) else 0 := by rfl
@[simp] theorem compressibilityFactor_apply (M : ℝ) : compressibilityFactor M =
    if 0.4 ≤ M then (M - 0.4) ^ 2 / Real.sqrt (1 - M ^ 2) else 0 := by rfl

/-- Compressible drag coefficient `C_D(C_L, M)` in the Cavcar–Cavcar drag polar. -/
noncomputable def dragCoeff (P : FlightModelParams) (CL M : ℝ) : ℝ :=
  (P.cd0i + ∑ p : Fin 5, P.k0 p * compressibilityFactor M ^ (p.val + 1)) +
    (P.cd1i + ∑ p : Fin 5, P.k1 p * compressibilityFactor M ^ (p.val + 1)) * CL +
    (P.cd2i + ∑ p : Fin 5, P.k2 p * compressibilityFactor M ^ (p.val + 1)) * CL ^ 2
theorem dragCoeff_def (P : FlightModelParams) : dragCoeff P = fun CL M ↦
    (P.cd0i + ∑ p : Fin 5, P.k0 p * compressibilityFactor M ^ (p.val + 1)) +
      (P.cd1i + ∑ p : Fin 5, P.k1 p * compressibilityFactor M ^ (p.val + 1)) * CL +
      (P.cd2i + ∑ p : Fin 5, P.k2 p * compressibilityFactor M ^ (p.val + 1)) * CL ^ 2 := by rfl
@[simp] theorem dragCoeff_apply (P : FlightModelParams) (CL M : ℝ) : dragCoeff P CL M =
    (P.cd0i + ∑ p : Fin 5, P.k0 p * compressibilityFactor M ^ (p.val + 1)) +
      (P.cd1i + ∑ p : Fin 5, P.k1 p * compressibilityFactor M ^ (p.val + 1)) * CL +
      (P.cd2i + ∑ p : Fin 5, P.k2 p * compressibilityFactor M ^ (p.val + 1)) * CL ^ 2 := by rfl

/-- Level-flight lift coefficient `C_L = 2 m g / (ρ(h) s v²)`. -/
noncomputable def liftCoeff (P : FlightModelParams) (m v h : ℝ) : ℝ :=
  2 * m * P.g / (isaDensity P h * P.wingArea * v ^ 2)
theorem liftCoeff_def (P : FlightModelParams) :
    liftCoeff P = fun m v h ↦ 2 * m * P.g / (isaDensity P h * P.wingArea * v ^ 2) := by rfl
@[simp] theorem liftCoeff_apply (P : FlightModelParams) (m v h : ℝ) :
    liftCoeff P m v h = 2 * m * P.g / (isaDensity P h * P.wingArea * v ^ 2) := by rfl

/-- Aerodynamic drag force `D(m, v, h) = (1 / 2) ρ(h) v² s C_D(C_L, M)`. -/
noncomputable def cavcarDrag (P : FlightModelParams) (m v h : ℝ) : ℝ :=
  (1 / 2) * isaDensity P h * v ^ 2 * P.wingArea * dragCoeff P (liftCoeff P m v h) (machNumber P v h)
theorem cavcarDrag_def (P : FlightModelParams) : cavcarDrag P = fun m v h ↦
    (1 / 2) * isaDensity P h * v ^ 2 * P.wingArea *
      dragCoeff P (liftCoeff P m v h) (machNumber P v h) := by rfl
@[simp] theorem cavcarDrag_apply (P : FlightModelParams) (m v h : ℝ) : cavcarDrag P m v h =
    (1 / 2) * isaDensity P h * v ^ 2 * P.wingArea *
      dragCoeff P (liftCoeff P m v h) (machNumber P v h) := by rfl

/-- Maximum available thrust `T_max(v, h)` as a function of airspeed and altitude. -/
noncomputable def maxThrust (P : FlightModelParams) (v h : ℝ) : ℝ :=
  (isaPressure P h * P.theta0 / (P.p0 * isaTemp P h)) * P.t0 *
    (1 + (P.c0 - 1) / 2 * machNumber P v h ^ 2) ^ (P.c0 / (P.c0 - 1)) *
    (1 - 0.49 * Real.sqrt (machNumber P v h))
theorem maxThrust_def (P : FlightModelParams) : maxThrust P = fun v h ↦
    (isaPressure P h * P.theta0 / (P.p0 * isaTemp P h)) * P.t0 *
      (1 + (P.c0 - 1) / 2 * machNumber P v h ^ 2) ^ (P.c0 / (P.c0 - 1)) *
      (1 - 0.49 * Real.sqrt (machNumber P v h)) := by rfl
@[simp] theorem maxThrust_apply (P : FlightModelParams) (v h : ℝ) : maxThrust P v h =
    (isaPressure P h * P.theta0 / (P.p0 * isaTemp P h)) * P.t0 *
      (1 + (P.c0 - 1) / 2 * machNumber P v h ^ 2) ^ (P.c0 / (P.c0 - 1)) *
      (1 - 0.49 * Real.sqrt (machNumber P v h)) := by rfl

/-- Specific fuel consumption `C_s(v, h) = C_{s,0} √(Θ(h) / Θ₀) (1 + 1.2 M)`. -/
noncomputable def specificFuelConsumption (P : FlightModelParams) (v h : ℝ) : ℝ :=
  P.cs0 * Real.sqrt (isaTemp P h / P.theta0) * (1 + 1.2 * machNumber P v h)
theorem specificFuelConsumption_def (P : FlightModelParams) : specificFuelConsumption P =
    fun v h ↦ P.cs0 * Real.sqrt (isaTemp P h / P.theta0) * (1 + 1.2 * machNumber P v h) := by rfl
@[simp] theorem specificFuelConsumption_apply (P : FlightModelParams) (v h : ℝ) :
    specificFuelConsumption P v h =
      P.cs0 * Real.sqrt (isaTemp P h / P.theta0) * (1 + 1.2 * machNumber P v h) := by rfl

/-- For fixed airspeed and altitude with nonzero density, wing area, and airspeed, the
Cavcar–Cavcar drag expands as an explicit quadratic polynomial `A m² + B m + C` in mass `m`. -/
theorem cavcarDrag_eq_quadratic_in_mass (P : FlightModelParams) (m v h : ℝ)
    (hρ : isaDensity P h ≠ 0) (hs : P.wingArea ≠ 0) (hv : v ≠ 0) :
    cavcarDrag P m v h =
      (2 * P.g ^ 2 / (isaDensity P h * P.wingArea * v ^ 2) *
        (P.cd2i +
          ∑ p : Fin 5, P.k2 p * compressibilityFactor (machNumber P v h) ^ (p.val + 1))) * m ^ 2 +
      (P.g * (P.cd1i +
        ∑ p : Fin 5, P.k1 p * compressibilityFactor (machNumber P v h) ^ (p.val + 1))) * m +
      ((1 / 2) * isaDensity P h * v ^ 2 * P.wingArea *
        (P.cd0i +
          ∑ p : Fin 5, P.k0 p * compressibilityFactor (machNumber P v h) ^ (p.val + 1))) := by
  simp only [cavcarDrag_apply, dragCoeff_apply, liftCoeff_apply]; field_simp [hρ, hs, hv]; ring

/-- Non-vacuity and physical positivity witness for the Boeing 767-300ER model at cruise altitude
`h = 10000 m`, airspeed `v = 240 m/s`, and mass `m = 150000 kg`. -/
theorem boeing767_cruise_positivity :
    0 < isaTemp boeing767Params 10000 ∧ 0 < isaPressure boeing767Params 10000 ∧
      0 < isaDensity boeing767Params 10000 ∧ 0.7 < machNumber boeing767Params 240 10000 ∧
      machNumber boeing767Params 240 10000 < 0.9 ∧
      0 < liftCoeff boeing767Params 150000 240 10000 ∧
      0 < specificFuelConsumption boeing767Params 240 10000 ∧
      0 < maxThrust boeing767Params 240 10000 := by
  set P := boeing767Params
  have hPdef : P =
      ⟨![0.0067, -0.1861, 2.2420, -6.4350, 6.3428], ![0.0962, -0.7602, -1.2870, 3.7925, -2.7672],
       ![-0.1317, 1.3427, -1.2839, 5.0164, 0.0000], 0.01322, -0.00610, 0.06000, 283.3, 101325,
       500000, 9e-6, 287.04, 1.4, 9.81, 288.15, 0.0065⟩ := boeing767Params_def
  have hT_eq : isaTemp P 10000 = 223.15 := by rw [isaTemp_apply, hPdef]; norm_num
  have hT : 0 < isaTemp P 10000 := by linarith
  have hp0 : (0 : ℝ) < P.p0 := by rw [hPdef]; norm_num
  have ht0 : (0 : ℝ) < P.theta0 := by rw [hPdef]; norm_num
  have hR : (0 : ℝ) < P.rGas := by rw [hPdef]; norm_num
  have hP := isaPressure_pos hp0 ht0 hT
  have hρ := isaDensity_pos hp0 ht0 hR hT
  set a := Real.sqrt (P.c0 * P.rGas * isaTemp P 10000)
  have ha2 : P.c0 * P.rGas * isaTemp P 10000 = 89674.1664 := by
    rw [hT_eq, hPdef]; norm_num
  have ha_gt : (299 : ℝ) < a := by rw [Real.lt_sqrt (by norm_num), ha2]; norm_num
  have ha_lt : a < 300 := by rw [Real.sqrt_lt' (by norm_num), ha2]; norm_num
  set M := machNumber P 240 10000
  have hM_eq : M = 240 / a := machNumber_apply P 240 10000
  have hM_gt : 0.7 < M := by rw [hM_eq, lt_div_iff₀ (by linarith)]; linarith
  have hM_lt : M < 0.9 := by rw [hM_eq, div_lt_iff₀ (by linarith)]; linarith
  have hCL : 0 < liftCoeff P 150000 240 10000 := by
    have hg : (0 : ℝ) < P.g := by rw [hPdef]; norm_num
    have hs : (0 : ℝ) < P.wingArea := by rw [hPdef]; norm_num
    rw [liftCoeff_apply]; positivity
  have hCs : 0 < specificFuelConsumption P 240 10000 := by
    have hcs0 : (0 : ℝ) < P.cs0 := by rw [hPdef]; norm_num
    have h1 := Real.sqrt_pos.mpr (div_pos hT ht0)
    have h2 : 0 < 1 + 1.2 * M := by linarith
    rw [specificFuelConsumption_apply]; positivity
  have hTmax : 0 < maxThrust P 240 10000 := by
    have ht0_thr : (0 : ℝ) < P.t0 := by rw [hPdef]; norm_num
    have hc0 : P.c0 = 1.4 := by rw [hPdef]
    have h1 : 0 < isaPressure P 10000 * P.theta0 / (P.p0 * isaTemp P 10000) :=
      div_pos (mul_pos hP ht0) (mul_pos hp0 hT)
    have h2 : 0 < (1 + (P.c0 - 1) / 2 * M ^ 2) ^ (P.c0 / (P.c0 - 1)) :=
      Real.rpow_pos_of_pos (by rw [hc0]; nlinarith) _
    have hsqM : Real.sqrt M < 1 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
    have h3 : 0 < 1 - 0.49 * Real.sqrt M := by linarith
    rw [maxThrust_apply]; positivity
  exact ⟨hT, hP, hρ, hM_gt, hM_lt, hCL, hCs, hTmax⟩

/-! ### Part 3: Bandwidth Averaging Strategy -/

/-- Flight-time ratio bound: if a curved path of length `S` with tailwind `Ws` is faster than a
chord of length `L₀` with headwind `WL`, then `0 < S / L₀ < (v₀ + Ws) / (v₀ - WL)` and
`1 ≤ (v₀ + Ws) / (v₀ - WL)`. -/
theorem flightTimeRatioBound {L₀ S v₀ Ws WL : ℝ}
    (hL₀ : 0 < L₀) (hS : 0 < S) (hv₀ : 0 < v₀) (hWs : 0 ≤ Ws) (hWL0 : 0 ≤ WL) (hWL : WL < v₀)
    (htime : S / (v₀ + Ws) < L₀ / (v₀ - WL)) :
    0 < S / L₀ ∧ S / L₀ < (v₀ + Ws) / (v₀ - WL) ∧ 1 ≤ (v₀ + Ws) / (v₀ - WL) := by
  have hvWs : 0 < v₀ + Ws := by linarith
  have hvWL : 0 < v₀ - WL := sub_pos.mpr hWL
  refine ⟨div_pos hS hL₀, ?_, (one_le_div hvWL).mpr (by linarith)⟩
  rw [div_lt_div_iff₀ hvWs hvWL] at htime
  rw [div_lt_div_iff₀ hL₀ hvWL]; linarith

/-- Effective arc-to-chord length ratio `r = (1 + Wavg / v₀) / (1 - Wavg / v₀)`. -/
noncomputable def effectiveArcRatio (Wavg v₀ : ℝ) : ℝ := (1 + Wavg / v₀) / (1 - Wavg / v₀)
theorem effectiveArcRatio_def :
    effectiveArcRatio = fun Wavg v₀ ↦ (1 + Wavg / v₀) / (1 - Wavg / v₀) := by rfl
@[simp] theorem effectiveArcRatio_apply (Wavg v₀ : ℝ) :
    effectiveArcRatio Wavg v₀ = (1 + Wavg / v₀) / (1 - Wavg / v₀) := by rfl

/-- Whenever `0 < Wavg < v₀`, `1 < effectiveArcRatio Wavg v₀`. -/
theorem effectiveArcRatio_gt_one {Wavg v₀ : ℝ} (hW : 0 < Wavg) (hWv : Wavg < v₀) :
    1 < effectiveArcRatio Wavg v₀ := by
  have hv₀ : 0 < v₀ := lt_trans hW hWv
  rw [effectiveArcRatio_apply, one_lt_div (sub_pos.mpr ((div_lt_one hv₀).mpr hWv))]
  linarith [div_pos hW hv₀]

/-- Exact semicircular threshold: for `0 < v₀` and `Wavg < v₀`,
`effectiveArcRatio Wavg v₀ < π / 2 ↔ Wavg / v₀ < (π - 2) / (π + 2)`. -/
theorem effectiveArcRatio_lt_pi_div_two_iff {Wavg v₀ : ℝ} (hv₀ : 0 < v₀) (hWv : Wavg < v₀) :
    effectiveArcRatio Wavg v₀ < Real.pi / 2 ↔ Wavg / v₀ < (Real.pi - 2) / (Real.pi + 2) := by
  have hsub : 0 < 1 - Wavg / v₀ := sub_pos.mpr ((div_lt_one hv₀).mpr hWv)
  have hpi2 : (0 : ℝ) < Real.pi + 2 := by linarith [Real.pi_pos]
  rw [effectiveArcRatio_apply, div_lt_div_iff₀ hsub (by norm_num : (0 : ℝ) < 2), lt_div_iff₀ hpi2]
  constructor <;> intro h <;> linarith

/-- Arc-length-to-chord-length ratio `θ / (2 sin(θ / 2))` of a circular arc of central angle `θ`. -/
noncomputable def arcLengthChordRatio (θ : ℝ) : ℝ := θ / (2 * Real.sin (θ / 2))
theorem arcLengthChordRatio_def :
    arcLengthChordRatio = fun θ ↦ θ / (2 * Real.sin (θ / 2)) := by rfl
@[simp] theorem arcLengthChordRatio_apply (θ : ℝ) :
    arcLengthChordRatio θ = θ / (2 * Real.sin (θ / 2)) := by rfl

/-- At `θ = π` (a semicircle), `arcLengthChordRatio π = π / 2`. -/
theorem arcLengthChordRatio_pi : arcLengthChordRatio Real.pi = Real.pi / 2 := by
  rw [arcLengthChordRatio_apply, Real.sin_pi_div_two]; ring

private lemma sin_sub_mul_cos_pos {u : ℝ} (hu : u ∈ Set.Ioc 0 (Real.pi / 2)) :
    0 < Real.sin u - u * Real.cos u := by
  let g : ℝ → ℝ := fun t ↦ Real.sin t - t * Real.cos t
  have hg_deriv : ∀ t, HasDerivAt g (t * Real.sin t) t := fun t ↦ by
    have h := (Real.hasDerivAt_sin t).sub ((hasDerivAt_id' t).mul (Real.hasDerivAt_cos t))
    convert h using 1; ring
  have hg_mono : StrictMonoOn g (Set.Icc 0 (Real.pi / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
      fun t ht ↦ by
        rw [interior_Icc] at ht; rw [(hg_deriv t).deriv]
        exact mul_pos ht.1 (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos]))
  have h0 : g 0 = 0 := by simp [g]
  simpa only [g, h0] using hg_mono (Set.left_mem_Icc.mpr (by positivity)) ⟨le_of_lt hu.1, hu.2⟩ hu.1

private lemma hasDerivAt_arcLengthChordRatio {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 Real.pi) :
    HasDerivAt arcLengthChordRatio
      ((Real.sin (θ / 2) - (θ / 2) * Real.cos (θ / 2)) / (2 * Real.sin (θ / 2) ^ 2)) θ := by
  have hsin_ne : Real.sin (θ / 2) ≠ 0 := ne_of_gt <|
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  have hhalf : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) θ := by
    simpa using (hasDerivAt_id' θ).div_const (2 : ℝ)
  have hden : HasDerivAt (fun t : ℝ ↦ 2 * Real.sin (t / 2)) (Real.cos (θ / 2)) θ := by
    have h := ((Real.hasDerivAt_sin (θ / 2)).comp θ hhalf).const_mul (2 : ℝ)
    have hmul : 2 * (Real.cos (θ / 2) * (1 / 2)) = Real.cos (θ / 2) := by ring
    rwa [hmul] at h
  convert (hasDerivAt_id' θ).div hden (mul_ne_zero two_ne_zero hsin_ne) using 1
  · ext t; exact arcLengthChordRatio_apply t
  · field_simp [hsin_ne]

/-- The ratio `θ ↦ θ / (2 sin(θ / 2))` is strictly increasing on `(0, π]`. -/
theorem strictMonoOn_arcLengthChordRatio :
    StrictMonoOn arcLengthChordRatio (Set.Ioc 0 Real.pi) :=
  strictMonoOn_of_deriv_pos (convex_Ioc 0 Real.pi)
    (fun _ hθ ↦ (hasDerivAt_arcLengthChordRatio hθ).continuousAt.continuousWithinAt)
    fun θ hθ ↦ by
      rw [interior_Ioc] at hθ
      rw [(hasDerivAt_arcLengthChordRatio ⟨hθ.1, le_of_lt hθ.2⟩).deriv]
      have hnum := sin_sub_mul_cos_pos (u := θ / 2) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      have hsin : 0 < Real.sin (θ / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
      positivity

/-- As `θ → 0⁺`, `arcLengthChordRatio θ → 1`. -/
theorem tendsto_arcLengthChordRatio_zero :
    Filter.Tendsto arcLengthChordRatio (𝓝[>] 0) (𝓝 1) := by
  have hslope : Filter.Tendsto (fun u : ℝ ↦ Real.sin u / u) (𝓝[≠] 0) (𝓝 1) := by
    refine (hasDerivAt_iff_tendsto_slope_zero.mp (by simpa using Real.hasDerivAt_sin 0)).congr ?_
    intro u; simp [smul_eq_mul, div_eq_inv_mul]
  have hcont : Filter.Tendsto (fun θ : ℝ ↦ θ / 2) (𝓝[>] 0) (𝓝 0) := by
    have h := (continuous_id.div_const (2 : ℝ)).continuousAt (x := (0 : ℝ)) |>.tendsto
    simpa using h.mono_left nhdsWithin_le_nhds
  have hhalf : Filter.Tendsto (fun θ : ℝ ↦ θ / 2) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcont
      (by filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
          exact Set.mem_compl_singleton_iff.mpr (by linarith))
  have hinv : Filter.Tendsto (fun θ : ℝ ↦ (Real.sin (θ / 2) / (θ / 2))⁻¹) (𝓝[>] 0) (𝓝 1) := by
    simpa using (hslope.comp hhalf).inv₀ one_ne_zero
  exact hinv.congr fun θ ↦ by rw [arcLengthChordRatio_apply, inv_div, div_div, mul_comm]

/-- Existence and uniqueness of the circular-arc central angle: for every `r ∈ (1, π / 2)`, there
is a unique `θ ∈ (0, π)` solving `θ / (2 sin(θ / 2)) = r`. -/
theorem existsUnique_arcCentralAngle_of_mem_Ioo {r : ℝ} (hr : r ∈ Set.Ioo 1 (Real.pi / 2)) :
    ∃! θ ∈ Set.Ioo 0 Real.pi, arcLengthChordRatio θ = r := by
  obtain ⟨δ, hδ_lt, hδ_mem⟩ :=
    ((tendsto_arcLengthChordRatio_zero.eventually (Iio_mem_nhds hr.1)).and
      (Ioo_mem_nhdsGT Real.pi_pos)).exists
  have hcont : ContinuousOn arcLengthChordRatio (Set.Icc δ Real.pi) := fun _ hθ ↦
    (hasDerivAt_arcLengthChordRatio ⟨lt_of_lt_of_le hδ_mem.1 hθ.1, hθ.2⟩).continuousAt
      |>.continuousWithinAt
  have hr_mem : r ∈ Set.Icc (arcLengthChordRatio δ) (arcLengthChordRatio Real.pi) := by
    rw [arcLengthChordRatio_pi]; exact ⟨le_of_lt hδ_lt, le_of_lt hr.2⟩
  obtain ⟨θ, hθ_Icc, hθ_eq⟩ := intermediate_value_Icc (le_of_lt hδ_mem.2) hcont hr_mem
  have hθ_ne_pi : θ ≠ Real.pi := fun hpi ↦ by
    rw [hpi, arcLengthChordRatio_pi] at hθ_eq; linarith [hr.2]
  refine ⟨θ, ⟨⟨lt_of_lt_of_le hδ_mem.1 hθ_Icc.1, lt_of_le_of_ne hθ_Icc.2 hθ_ne_pi⟩, hθ_eq⟩, ?_⟩
  rintro θ' ⟨hθ'_Ioo, hθ'_eq⟩
  exact strictMonoOn_arcLengthChordRatio.injOn ⟨hθ'_Ioo.1, le_of_lt hθ'_Ioo.2⟩
    ⟨lt_of_lt_of_le hδ_mem.1 hθ_Icc.1, hθ_Icc.2⟩ (hθ'_eq.trans hθ_eq.symm)

/-- Necessary upper range condition: no `θ ∈ (0, π)` solves `arcLengthChordRatio θ = r` when
`r ≥ π / 2`. -/
theorem not_exists_arcCentralAngle_of_ge_pi_div_two {r : ℝ} (hr : Real.pi / 2 ≤ r) :
    ¬ ∃ θ ∈ Set.Ioo 0 Real.pi, arcLengthChordRatio θ = r := by
  rintro ⟨θ, hθ, heq⟩
  have hlt := strictMonoOn_arcLengthChordRatio ⟨hθ.1, le_of_lt hθ.2⟩ ⟨Real.pi_pos, le_rfl⟩ hθ.2
  rw [arcLengthChordRatio_pi] at hlt; linarith

/-- Necessary lower range condition: no `θ ∈ (0, π)` solves `arcLengthChordRatio θ = r` when
`r ≤ 1`. -/
theorem not_exists_arcCentralAngle_of_le_one {r : ℝ} (hr : r ≤ 1) :
    ¬ ∃ θ ∈ Set.Ioo 0 Real.pi, arcLengthChordRatio θ = r := by
  rintro ⟨θ, hθ, heq⟩
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  have hsin_lt := Real.sin_lt (by linarith [hθ.1] : 0 < θ / 2)
  have hgt : 1 < arcLengthChordRatio θ := by
    rw [arcLengthChordRatio_apply, one_lt_div (by positivity)]; linarith
  linarith

/-- Combined wind-to-angle solvability: when `0 < Wavg`, `0 < v₀`, and
`Wavg / v₀ < (π - 2) / (π + 2)` (which holds in particular whenever `Wavg / v₀ ≤ 1 / 6`), there is
a unique `θ ∈ (0, π)` solving `arcLengthChordRatio θ = effectiveArcRatio Wavg v₀`. -/
theorem existsUnique_arcCentralAngle_of_windRatio {Wavg v₀ : ℝ}
    (hW : 0 < Wavg) (hv₀ : 0 < v₀) (hcut : Wavg / v₀ < (Real.pi - 2) / (Real.pi + 2)) :
    ∃! θ ∈ Set.Ioo 0 Real.pi, arcLengthChordRatio θ = effectiveArcRatio Wavg v₀ := by
  have hWv : Wavg < v₀ := (div_lt_one hv₀).mp <| lt_trans hcut
    ((div_lt_one (by linarith [Real.pi_pos])).mpr (by linarith))
  exact existsUnique_arcCentralAngle_of_mem_Ioo
    ⟨effectiveArcRatio_gt_one hW hWv, (effectiveArcRatio_lt_pi_div_two_iff hv₀ hWv).mpr hcut⟩

/-- All Monte Carlo wind-ratio regimes `Wavg / v₀ ≤ 1 / 6 = 4 / 24` satisfy the semicircular
cutoff and admit a unique central angle `θ ∈ (0, π)`. -/
theorem existsUnique_arcCentralAngle_of_ratio_le_one_sixth {Wavg v₀ : ℝ}
    (hW : 0 < Wavg) (hv₀ : 0 < v₀) (hle : Wavg / v₀ ≤ 1 / 6) :
    ∃! θ ∈ Set.Ioo 0 Real.pi, arcLengthChordRatio θ = effectiveArcRatio Wavg v₀ := by
  have hcut : (1 / 6 : ℝ) < (Real.pi - 2) / (Real.pi + 2) := by
    rw [lt_div_iff₀ (by linarith [Real.pi_gt_three])]; linarith [Real.pi_gt_three]
  exact existsUnique_arcCentralAngle_of_windRatio hW hv₀ (lt_of_le_of_lt hle hcut)

/-- Radius `R = d / (2 sin(θ / 2))` of a circular arc of chord length `d` and central angle `θ`. -/
noncomputable def circularArcRadius (d θ : ℝ) : ℝ := d / (2 * Real.sin (θ / 2))
theorem circularArcRadius_def :
    circularArcRadius = fun d θ ↦ d / (2 * Real.sin (θ / 2)) := by rfl
@[simp] theorem circularArcRadius_apply (d θ : ℝ) :
    circularArcRadius d θ = d / (2 * Real.sin (θ / 2)) := by rfl

/-- Total circular-arc bandwidth `D = 2 R (1 - cos(θ / 2))` for chord `d` and central angle `θ`. -/
noncomputable def arcBandwidth (d θ : ℝ) : ℝ :=
  2 * (circularArcRadius d θ * (1 - Real.cos (θ / 2)))
theorem arcBandwidth_def :
    arcBandwidth = fun d θ ↦ 2 * (circularArcRadius d θ * (1 - Real.cos (θ / 2))) := by rfl
@[simp] theorem arcBandwidth_apply (d θ : ℝ) :
    arcBandwidth d θ = 2 * (circularArcRadius d θ * (1 - Real.cos (θ / 2))) := by rfl

/-- Exact sagitta identity: for `θ ∈ (0, π)`, `R (1 - cos(θ / 2)) = (d / 2) * tan(θ / 4)`. -/
theorem circularArcRadius_mul_one_sub_cos {d θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    circularArcRadius d θ * (1 - Real.cos (θ / 2)) = (d / 2) * Real.tan (θ / 4) := by
  have hsin_ne : Real.sin (θ / 4) ≠ 0 := ne_of_gt <|
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  have hcos_ne : Real.cos (θ / 4) ≠ 0 := ne_of_gt <|
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  have h2 : θ / 2 = 2 * (θ / 4) := by ring
  have h1c : 1 - Real.cos (2 * (θ / 4)) = 2 * Real.sin (θ / 4) ^ 2 := by
    rw [Real.cos_two_mul']; linarith [Real.sin_sq_add_cos_sq (θ / 4)]
  rw [circularArcRadius_apply, h2, h1c, Real.sin_two_mul, Real.tan_eq_sin_div_cos]
  field_simp [hsin_ne, hcos_ne]

/-- Simplified total bandwidth formula `arcBandwidth d θ = d * tan(θ / 4)` for `θ ∈ (0, π)`. -/
theorem arcBandwidth_eq_mul_tan {d θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    arcBandwidth d θ = d * Real.tan (θ / 4) := by
  rw [arcBandwidth_apply, circularArcRadius_mul_one_sub_cos hθ]; ring

/-- Substituting the diagonal chord `L₀ = √2 L` scales bandwidth by `√2` relative to side `L`. -/
theorem arcBandwidth_chord_eq_sqrt_two_mul (L θ : ℝ) :
    arcBandwidth (Real.sqrt 2 * L) θ = Real.sqrt 2 * arcBandwidth L θ := by
  simp only [arcBandwidth_apply, circularArcRadius_apply]; ring

/-- Diagonal bandwidth strip `B = {(x, y) ∈ [0, L]² | |y - x| ≤ (D / cos(π / 4)) / 2}`. -/
def bandwidthStrip (L D : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Icc 0 L ∧ p 1 ∈ Set.Icc 0 L ∧ |p 1 - p 0| ≤ (D / Real.cos (Real.pi / 4)) / 2}
theorem bandwidthStrip_def (L D : ℝ) : bandwidthStrip L D =
    {p | p 0 ∈ Set.Icc 0 L ∧ p 1 ∈ Set.Icc 0 L ∧
      |p 1 - p 0| ≤ (D / Real.cos (Real.pi / 4)) / 2} := by rfl
@[simp] theorem mem_bandwidthStrip {L D : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ bandwidthStrip L D ↔ p 0 ∈ Set.Icc 0 L ∧ p 1 ∈ Set.Icc 0 L ∧
      |p 1 - p 0| ≤ (D / Real.cos (Real.pi / 4)) / 2 := by rfl

/-- Equivalence between perpendicular distance `|(y - x) / √2| ≤ D / 2` to the diagonal `y = x`
and the vertical strip condition `|y - x| ≤ (D / cos(π / 4)) / 2`. -/
theorem mem_bandwidthStrip_iff_dist_diag (p : EuclideanSpace ℝ (Fin 2)) (D : ℝ) :
    |(p 1 - p 0) / Real.sqrt 2| ≤ D / 2 ↔
      |p 1 - p 0| ≤ (D / Real.cos (Real.pi / 4)) / 2 := by
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hbw : D / Real.cos (Real.pi / 4) = Real.sqrt 2 * D := by
    rw [Real.cos_pi_div_four]; field_simp [ne_of_gt hsqrt]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [abs_div, abs_of_pos hsqrt, div_le_iff₀ hsqrt, hbw]
  constructor <;> intro h <;> linarith

/-- Euclidean distance from `p ∈ ℝ²` to its orthogonal projection onto `y = x` equals
`|(p 1 - p 0) / √2|`. -/
theorem norm_sub_diagProj (p : EuclideanSpace ℝ (Fin 2)) :
    ‖p - WithLp.toLp 2 ![(p 0 + p 1) / 2, (p 0 + p 1) / 2]‖ = |(p 1 - p 0) / Real.sqrt 2| := by
  have hsq : ‖p - WithLp.toLp 2 ![(p 0 + p 1) / 2, (p 0 + p 1) / 2]‖ ^ 2 =
      ((p 1 - p 0) / Real.sqrt 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]

/-- `L∞`-normalized wind field `W̃(p) = (Wmax / wNorm) • W(p)`. -/
noncomputable def scaledWindField (Wmax wNorm : ℝ)
    (W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := (Wmax / wNorm) • W p
theorem scaledWindField_def (Wmax wNorm : ℝ)
    (W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    scaledWindField Wmax wNorm W = fun p ↦ (Wmax / wNorm) • W p := by rfl
@[simp] theorem scaledWindField_apply (Wmax wNorm : ℝ)
    (W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) :
    scaledWindField Wmax wNorm W p = (Wmax / wNorm) • W p := by rfl

/-- Pointwise norm scaling of `scaledWindField` for nonnegative `Wmax` and `wNorm`. -/
theorem norm_scaledWindField {Wmax wNorm : ℝ} (hWmax : 0 ≤ Wmax) (hwNorm : 0 ≤ wNorm)
    (W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2)) :
    ‖scaledWindField Wmax wNorm W p‖ = (Wmax / wNorm) * ‖W p‖ := by
  rw [scaledWindField_apply, norm_smul, Real.norm_of_nonneg (div_nonneg hWmax hwNorm)]

/-- Exact `L∞`-norm normalization: scaling `W` by `Wmax / ‖W‖_{L∞(Ω)}` sets its essential supremum
norm on `Ω` equal to `Wmax`. -/
theorem eLpNorm_scaledWindField {Wmax : ℝ} (hWmax : 0 ≤ Wmax)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hW_ne : MeasureTheory.eLpNorm W ⊤ (MeasureTheory.volume.restrict Ω) ≠ 0)
    (hW_top : MeasureTheory.eLpNorm W ⊤ (MeasureTheory.volume.restrict Ω) ≠ ⊤) :
    MeasureTheory.eLpNorm
      (scaledWindField Wmax
        (MeasureTheory.eLpNorm W ⊤ (MeasureTheory.volume.restrict Ω)).toReal W)
      ⊤ (MeasureTheory.volume.restrict Ω) = ENNReal.ofReal Wmax := by
  set μ := MeasureTheory.volume.restrict Ω
  set N := MeasureTheory.eLpNorm W ⊤ μ
  have hN_pos : 0 < N.toReal := ENNReal.toReal_pos hW_ne hW_top
  rw [scaledWindField_def]
  change MeasureTheory.eLpNorm ((Wmax / N.toReal) • W) ⊤ μ = ENNReal.ofReal Wmax
  rw [MeasureTheory.eLpNorm_const_smul, Real.eNorm_eq_ofReal (div_nonneg hWmax (le_of_lt hN_pos)),
    ENNReal.ofReal_div_of_pos hN_pos, ENNReal.ofReal_toReal hW_top]
  exact ENNReal.div_mul_cancel hW_ne hW_top

/-- Area-averaged wind speed `⟨‖W‖⟩_S = |S|⁻¹ ∫_S ‖W(p)‖ dp` over a planar region `S`. -/
noncomputable def domainAverageSpeed (S : Set (EuclideanSpace ℝ (Fin 2)))
    (W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (MeasureTheory.volume.real S)⁻¹ * ∫ p in S, ‖W p‖
theorem domainAverageSpeed_def (S : Set (EuclideanSpace ℝ (Fin 2))) :
    domainAverageSpeed S = fun W ↦ (MeasureTheory.volume.real S)⁻¹ * ∫ p in S, ‖W p‖ := by rfl
@[simp] theorem domainAverageSpeed_apply (S : Set (EuclideanSpace ℝ (Fin 2)))
    (W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    domainAverageSpeed S W = (MeasureTheory.volume.real S)⁻¹ * ∫ p in S, ‖W p‖ := by rfl

/-- The area-averaged wind speed is always nonnegative. -/
theorem domainAverageSpeed_nonneg (S : Set (EuclideanSpace ℝ (Fin 2)))
    (W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ domainAverageSpeed S W := by
  rw [domainAverageSpeed_apply]
  exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
    (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)

/-- Monotonicity of `domainAverageSpeed` under almost-everywhere pointwise speed comparison. -/
theorem domainAverageSpeed_mono {S : Set (EuclideanSpace ℝ (Fin 2))}
    {W₁ W₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hInt₁ : MeasureTheory.IntegrableOn (fun p ↦ ‖W₁ p‖) S MeasureTheory.volume)
    (hInt₂ : MeasureTheory.IntegrableOn (fun p ↦ ‖W₂ p‖) S MeasureTheory.volume)
    (hle : ∀ᵐ p ∂MeasureTheory.volume.restrict S, ‖W₁ p‖ ≤ ‖W₂ p‖) :
    domainAverageSpeed S W₁ ≤ domainAverageSpeed S W₂ := by
  rw [domainAverageSpeed_apply, domainAverageSpeed_apply]
  exact mul_le_mul_of_nonneg_left (MeasureTheory.integral_mono_ae hInt₁ hInt₂ hle)
    (inv_nonneg.mpr ENNReal.toReal_nonneg)

/-- If `‖W(p)‖ ≤ M` almost everywhere on a positive finite-measure region `S`, then
`domainAverageSpeed S W ≤ M`. -/
theorem domainAverageSpeed_le_of_ae_le {S : Set (EuclideanSpace ℝ (Fin 2))}
    {W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {M : ℝ}
    (hS_pos : 0 < MeasureTheory.volume.real S)
    (hInt : MeasureTheory.IntegrableOn (fun p ↦ ‖W p‖) S MeasureTheory.volume)
    (hM : ∀ᵐ p ∂MeasureTheory.volume.restrict S, ‖W p‖ ≤ M) :
    domainAverageSpeed S W ≤ M := by
  have hIntM : MeasureTheory.IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ M) S
      MeasureTheory.volume :=
    MeasureTheory.integrableOn_const (ENNReal.toReal_pos_iff.mp hS_pos).2.ne
  have hint_le : ∫ p in S, ‖W p‖ ≤ MeasureTheory.volume.real S * M := by
    calc ∫ p in S, ‖W p‖ ≤ ∫ _ in S, M := MeasureTheory.integral_mono_ae hInt hIntM hM
      _ = MeasureTheory.volume.real S * M := by rw [MeasureTheory.setIntegral_const, smul_eq_mul]
  rw [domainAverageSpeed_apply]
  calc (MeasureTheory.volume.real S)⁻¹ * ∫ p in S, ‖W p‖
      ≤ (MeasureTheory.volume.real S)⁻¹ * (MeasureTheory.volume.real S * M) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (le_of_lt hS_pos))
    _ = M := by field_simp [ne_of_gt hS_pos]

/-- For a constant wind field `w₀`, the area-averaged speed over any positive finite-measure
region equals `‖w₀‖`. -/
theorem domainAverageSpeed_const {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS_pos : 0 < MeasureTheory.volume.real S) (w₀ : EuclideanSpace ℝ (Fin 2)) :
    domainAverageSpeed S (fun _ ↦ w₀) = ‖w₀‖ := by
  rw [domainAverageSpeed_apply, MeasureTheory.setIntegral_const, smul_eq_mul]
  field_simp [ne_of_gt hS_pos]

/-- On any positive finite-measure subset `S ⊆ Ω` (such as `Ω` itself or a bandwidth strip
`B ⊆ Ω`), the area-averaged speed of the `L∞`-normalized wind field is bounded by `Wmax`. -/
theorem domainAverageSpeed_scaledWindField_le {Wmax : ℝ} (hWmax : 0 ≤ Wmax)
    {S Ω : Set (EuclideanSpace ℝ (Fin 2))} (hS_sub : S ⊆ Ω)
    (hS_pos : 0 < MeasureTheory.volume.real S)
    {W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hW_ne : MeasureTheory.eLpNorm W ⊤ (MeasureTheory.volume.restrict Ω) ≠ 0)
    (hW_top : MeasureTheory.eLpNorm W ⊤ (MeasureTheory.volume.restrict Ω) ≠ ⊤) :
    domainAverageSpeed S (scaledWindField Wmax
      (MeasureTheory.eLpNorm W ⊤ (MeasureTheory.volume.restrict Ω)).toReal W) ≤ Wmax := by
  set μ := MeasureTheory.volume.restrict Ω
  set Wscaled := scaledWindField Wmax (MeasureTheory.eLpNorm W ⊤ μ).toReal W
  have heLp := eLpNorm_scaledWindField hWmax hW_ne hW_top
  have hle_eLp := MeasureTheory.eLpNormEssSup_le_eLpNorm_top.trans_eq heLp
  have hae_Ω : ∀ᵐ p ∂μ, ‖Wscaled p‖ ≤ Wmax := by
    filter_upwards [MeasureTheory.eNorm_ae_le_eLpNormEssSup Wscaled μ] with p hp
    have hp' := hp.trans hle_eLp
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hWmax] at hp'
  have hmono : MeasureTheory.volume.restrict S ≤ μ :=
    MeasureTheory.Measure.restrict_mono hS_sub le_rfl
  have hae_S : ∀ᵐ p ∂MeasureTheory.volume.restrict S, ‖Wscaled p‖ ≤ Wmax :=
    MeasureTheory.ae_mono hmono hae_Ω
  have hmeas_Ω : MeasureTheory.AEStronglyMeasurable Wscaled μ :=
    MeasureTheory.aestronglyMeasurable_of_eLpNorm_ne_top (by rw [heLp]; exact ENNReal.ofReal_ne_top)
  have hInt : MeasureTheory.IntegrableOn (fun p ↦ ‖Wscaled p‖) S MeasureTheory.volume := by
    refine (MeasureTheory.integrableOn_const (C := Wmax)
      (ENNReal.toReal_pos_iff.mp hS_pos).2.ne).mono' (hmeas_Ω.mono_measure hmono).norm ?_
    filter_upwards [hae_S] with p hp; rwa [Real.norm_of_nonneg (norm_nonneg _)]
  exact domainAverageSpeed_le_of_ae_le hS_pos hInt hae_S

end Papers.arxiv_2509_00972
