module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, Evgeniy V. Chizhonkov, "A
   sufficient condition for the existence of smooth solutions of the relativistic cold plasma
   equations on any given time interval", arXiv:2510.16613 (v1),
   https://arxiv.org/abs/2510.16613. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs
public import PaperLib.Analysis.PDE.IncompressibleVorticity.Basic

/-!
# Definitions for Relativistic Cold Plasma Oscillations (`arXiv:2510.16613`)

Core mathematical definitions from Sections 2, 3, and 4 of Rozanova & Chizhonkov (2025),
*A sufficient condition for the existence of smooth solutions of the relativistic cold plasma
equations on any given time interval* (`arXiv:2510.16613v1`).

## Main contents

* 3D relativistic cold plasma Maxwell–Euler system (`\eqref{base1}`), planar 1D dimensional
  reduction (`\eqref{3gl2}`), dimensionless scaling (`\eqref{3gl3}`), density elimination
  (`\eqref{3gl4}`), and the Cauchy problem (`\eqref{u1}`, `\eqref{cd1}`).
* Energy invariant `C(ρ)`, lower bound `K_-(ρ) = 8 / C(ρ)^3`, and the sufficient smoothness
  expression `sufficientConditionExpr` (`\eqref{condn}`).
* Characteristic ODE system (`\eqref{char1}`), derivative characteristic system (`\eqref{char1d}`),
  and linearized system (`\eqref{char1dlin}`).
* Period integral `plasmaPeriodInt` / `plasmaPeriodTrig`, Gaussian pulse (`\eqref{cd1p}`), and odd
  laser-pulse initial data (`\eqref{cd1all}`).
-/

namespace Papers.arxiv_2510_16613

public section

noncomputable section

open IncompressibleNavierStokes (Vec3 spatialDiv vecCurl spatialConvection)
open Set

/-- 3D vector cross product on `Vec3`. -/
def crossProduct3D (u v : Vec3) : Vec3 :=
  WithLp.toLp 2 ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

@[simp]
theorem crossProduct3D_apply_zero (u v : Vec3) :
    crossProduct3D u v 0 = u 1 * v 2 - u 2 * v 1 := by rfl

@[simp]
theorem crossProduct3D_zero_right (u : Vec3) :
    crossProduct3D u 0 = 0 := by
  ext i
  rcases i with ⟨_ | _ | _ | i, hi⟩
  · simp [crossProduct3D]
  · simp [crossProduct3D]
  · simp [crossProduct3D]
  · omega

/-! ### Section 2: Dimensional and Dimensionless Plasma PDE Systems -/

/-- Physical parameters for the 3D relativistic cold electron plasma (`\eqref{base1}`):
electron charge `e < 0`, electron rest mass `m > 0`, and speed of light `c > 0`. -/
structure ColdPlasma3DParams where
  /-- Electron charge (`e < 0`). -/
  e : ℝ
  /-- Electron rest mass (`m > 0`). -/
  m : ℝ
  /-- Speed of light (`c > 0`). -/
  c : ℝ
  hm : 0 < m
  hc : 0 < c
  he : e < 0

/-- Dimensionless scaling parameter given by the unperturbed electron density `n₀ > 0`. -/
structure DimlessPlasmaScale (prm : ColdPlasma3DParams) where
  /-- Unperturbed electron concentration (`n₀ > 0`). -/
  n₀ : ℝ
  hn₀ : 0 < n₀

/-- Plasma frequency `ω_p = √(4π e² n₀ / m)`. -/
def plasmaFreq {prm : ColdPlasma3DParams} (sc : DimlessPlasmaScale prm) : ℝ :=
  Real.sqrt (4 * Real.pi * prm.e ^ 2 * sc.n₀ / prm.m)

theorem plasmaFreq_def {prm : ColdPlasma3DParams} (sc : DimlessPlasmaScale prm) :
    plasmaFreq sc = Real.sqrt (4 * Real.pi * prm.e ^ 2 * sc.n₀ / prm.m) := by rfl

@[simp]
theorem plasmaFreq_apply {prm : ColdPlasma3DParams} (sc : DimlessPlasmaScale prm) :
    plasmaFreq sc = Real.sqrt (4 * Real.pi * prm.e ^ 2 * sc.n₀ / prm.m) := by rfl

theorem plasmaFreq_pos {prm : ColdPlasma3DParams} (sc : DimlessPlasmaScale prm) :
    0 < plasmaFreq sc := by
  rw [plasmaFreq_apply, Real.sqrt_pos]
  exact div_pos
    (mul_pos (mul_pos (mul_pos (by positivity) Real.pi_pos) (sq_pos_of_ne_zero prm.he.ne)) sc.hn₀)
    prm.hm

/-- Characteristic plasma wave number `k_p = ω_p / c`. -/
def plasmaWaveNumber {prm : ColdPlasma3DParams} (sc : DimlessPlasmaScale prm) : ℝ :=
  plasmaFreq sc / prm.c

theorem plasmaWaveNumber_def {prm : ColdPlasma3DParams} (sc : DimlessPlasmaScale prm) :
    plasmaWaveNumber sc = plasmaFreq sc / prm.c := by rfl

@[simp]
theorem plasmaWaveNumber_apply {prm : ColdPlasma3DParams} (sc : DimlessPlasmaScale prm) :
    plasmaWaveNumber sc = plasmaFreq sc / prm.c := by rfl

theorem plasmaWaveNumber_pos {prm : ColdPlasma3DParams} (sc : DimlessPlasmaScale prm) :
    0 < plasmaWaveNumber sc :=
  div_pos (plasmaFreq_pos sc) prm.hc

/-- 3D relativistic Lorentz factor `γ(p) = √(1 + ‖p‖² / (m c)²)`. -/
def lorentzFactor3D (prm : ColdPlasma3DParams) (p : Vec3) : ℝ :=
  Real.sqrt (1 + ‖p‖ ^ 2 / (prm.m * prm.c) ^ 2)

theorem lorentzFactor3D_def (prm : ColdPlasma3DParams) (p : Vec3) :
    lorentzFactor3D prm p = Real.sqrt (1 + ‖p‖ ^ 2 / (prm.m * prm.c) ^ 2) := by rfl

@[simp]
theorem lorentzFactor3D_apply (prm : ColdPlasma3DParams) (p : Vec3) :
    lorentzFactor3D prm p = Real.sqrt (1 + ‖p‖ ^ 2 / (prm.m * prm.c) ^ 2) := by rfl

theorem one_le_lorentzFactor3D (prm : ColdPlasma3DParams) (p : Vec3) :
    1 ≤ lorentzFactor3D prm p := by
  rw [lorentzFactor3D_apply]
  have h0 : (0 : ℝ) ≤ ‖p‖ ^ 2 / (prm.m * prm.c) ^ 2 := by positivity
  simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + ‖p‖ ^ 2 / (prm.m * prm.c) ^ 2 by linarith)

theorem lorentzFactor3D_pos (prm : ColdPlasma3DParams) (p : Vec3) :
    0 < lorentzFactor3D prm p :=
  lt_of_lt_of_le one_pos (one_le_lorentzFactor3D prm p)

/-- 3D relativistic electron velocity `v = p / (m γ)`. -/
def velocity3D (prm : ColdPlasma3DParams) (p : Vec3) : Vec3 :=
  (prm.m * lorentzFactor3D prm p)⁻¹ • p

theorem velocity3D_def (prm : ColdPlasma3DParams) (p : Vec3) :
    velocity3D prm p = (prm.m * lorentzFactor3D prm p)⁻¹ • p := by rfl

@[simp]
theorem velocity3D_apply (prm : ColdPlasma3DParams) (p : Vec3) :
    velocity3D prm p = (prm.m * lorentzFactor3D prm p)⁻¹ • p := by rfl

/-- Classical solution predicate for the 3D relativistic cold plasma Maxwell–Euler equations
(`\eqref{base1}`) on `I ×ˢ Ω`. -/
def IsRelColdPlasma3DSol (prm : ColdPlasma3DParams) (I : Set ℝ) (Ω : Set Vec3)
    (n : ℝ → Vec3 → ℝ) (p E B : ℝ → Vec3 → Vec3) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun s ↦ n s x) t ∧ DifferentiableAt ℝ (n t) x ∧
    DifferentiableAt ℝ (fun s ↦ p s x) t ∧ DifferentiableAt ℝ (p t) x ∧
    DifferentiableAt ℝ (fun s ↦ E s x) t ∧ DifferentiableAt ℝ (E t) x ∧
    DifferentiableAt ℝ (fun s ↦ B s x) t ∧ DifferentiableAt ℝ (B t) x ∧
    deriv (fun s ↦ n s x) t +
      spatialDiv (fun y ↦ n t y • velocity3D prm (p t y)) x = 0 ∧
    deriv (fun s ↦ p s x) t +
      spatialConvection (fun y ↦ velocity3D prm (p t y)) (p t) x =
      prm.e • (E t x + prm.c⁻¹ • crossProduct3D (velocity3D prm (p t x)) (B t x)) ∧
    prm.c⁻¹ • deriv (fun s ↦ E s x) t =
      -(4 * Real.pi * prm.e / prm.c) • (n t x • velocity3D prm (p t x)) + vecCurl (B t) x ∧
    prm.c⁻¹ • deriv (fun s ↦ B s x) t = -vecCurl (E t) x ∧
    spatialDiv (B t) x = 0

theorem isRelColdPlasma3DSol_def (prm : ColdPlasma3DParams) (I : Set ℝ) (Ω : Set Vec3)
    (n : ℝ → Vec3 → ℝ) (p E B : ℝ → Vec3 → Vec3) :
    IsRelColdPlasma3DSol prm I Ω n p E B =
      (∀ t ∈ I, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun s ↦ n s x) t ∧ DifferentiableAt ℝ (n t) x ∧
        DifferentiableAt ℝ (fun s ↦ p s x) t ∧ DifferentiableAt ℝ (p t) x ∧
        DifferentiableAt ℝ (fun s ↦ E s x) t ∧ DifferentiableAt ℝ (E t) x ∧
        DifferentiableAt ℝ (fun s ↦ B s x) t ∧ DifferentiableAt ℝ (B t) x ∧
        deriv (fun s ↦ n s x) t +
          spatialDiv (fun y ↦ n t y • velocity3D prm (p t y)) x = 0 ∧
        deriv (fun s ↦ p s x) t +
          spatialConvection (fun y ↦ velocity3D prm (p t y)) (p t) x =
          prm.e • (E t x + prm.c⁻¹ • crossProduct3D (velocity3D prm (p t x)) (B t x)) ∧
        prm.c⁻¹ • deriv (fun s ↦ E s x) t =
          -(4 * Real.pi * prm.e / prm.c) • (n t x • velocity3D prm (p t x)) + vecCurl (B t) x ∧
        prm.c⁻¹ • deriv (fun s ↦ B s x) t = -vecCurl (E t) x ∧
        spatialDiv (B t) x = 0) := by rfl

theorem isRelColdPlasma3DSol_iff {prm : ColdPlasma3DParams} {I : Set ℝ} {Ω : Set Vec3}
    {n : ℝ → Vec3 → ℝ} {p E B : ℝ → Vec3 → Vec3} :
    IsRelColdPlasma3DSol prm I Ω n p E B ↔
      ∀ t ∈ I, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun s ↦ n s x) t ∧ DifferentiableAt ℝ (n t) x ∧
        DifferentiableAt ℝ (fun s ↦ p s x) t ∧ DifferentiableAt ℝ (p t) x ∧
        DifferentiableAt ℝ (fun s ↦ E s x) t ∧ DifferentiableAt ℝ (E t) x ∧
        DifferentiableAt ℝ (fun s ↦ B s x) t ∧ DifferentiableAt ℝ (B t) x ∧
        deriv (fun s ↦ n s x) t +
          spatialDiv (fun y ↦ n t y • velocity3D prm (p t y)) x = 0 ∧
        deriv (fun s ↦ p s x) t +
          spatialConvection (fun y ↦ velocity3D prm (p t y)) (p t) x =
          prm.e • (E t x + prm.c⁻¹ • crossProduct3D (velocity3D prm (p t x)) (B t x)) ∧
        prm.c⁻¹ • deriv (fun s ↦ E s x) t =
          -(4 * Real.pi * prm.e / prm.c) • (n t x • velocity3D prm (p t x)) + vecCurl (B t) x ∧
        prm.c⁻¹ • deriv (fun s ↦ B s x) t = -vecCurl (E t) x ∧
        spatialDiv (B t) x = 0 := by rfl

/-- 1D dimensional Lorentz factor `γ = √(1 + p_x² / (m c)²)`. -/
def planarLorentz1D (prm : ColdPlasma3DParams) (px : ℝ) : ℝ :=
  Real.sqrt (1 + px ^ 2 / (prm.m * prm.c) ^ 2)

theorem planarLorentz1D_def (prm : ColdPlasma3DParams) (px : ℝ) :
    planarLorentz1D prm px = Real.sqrt (1 + px ^ 2 / (prm.m * prm.c) ^ 2) := by rfl

@[simp]
theorem planarLorentz1D_apply (prm : ColdPlasma3DParams) (px : ℝ) :
    planarLorentz1D prm px = Real.sqrt (1 + px ^ 2 / (prm.m * prm.c) ^ 2) := by rfl

theorem one_le_planarLorentz1D (prm : ColdPlasma3DParams) (px : ℝ) :
    1 ≤ planarLorentz1D prm px := by
  rw [planarLorentz1D_apply]
  have h0 : (0 : ℝ) ≤ px ^ 2 / (prm.m * prm.c) ^ 2 := by positivity
  simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + px ^ 2 / (prm.m * prm.c) ^ 2 by linarith)

theorem planarLorentz1D_pos (prm : ColdPlasma3DParams) (px : ℝ) :
    0 < planarLorentz1D prm px :=
  lt_of_lt_of_le one_pos (one_le_planarLorentz1D prm px)

/-- 1D dimensional electron velocity `v_x = p_x / (m γ)`. -/
def planarVel1D (prm : ColdPlasma3DParams) (px : ℝ) : ℝ :=
  px / (prm.m * planarLorentz1D prm px)

theorem planarVel1D_def (prm : ColdPlasma3DParams) (px : ℝ) :
    planarVel1D prm px = px / (prm.m * planarLorentz1D prm px) := by rfl

@[simp]
theorem planarVel1D_apply (prm : ColdPlasma3DParams) (px : ℝ) :
    planarVel1D prm px = px / (prm.m * planarLorentz1D prm px) := by rfl

/-- Classical solution predicate for the 1D dimensional system (`\eqref{3gl2}`) on `I ×ˢ Ω`. -/
def IsPlanar1DPlasmaDimSol (prm : ColdPlasma3DParams) (I Ω : Set ℝ)
    (n px Ex : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun s ↦ n s x) t ∧ DifferentiableAt ℝ (n t) x ∧
    DifferentiableAt ℝ (fun s ↦ px s x) t ∧ DifferentiableAt ℝ (px t) x ∧
    DifferentiableAt ℝ (fun s ↦ Ex s x) t ∧
    deriv (fun s ↦ n s x) t + deriv (fun y ↦ n t y * planarVel1D prm (px t y)) x = 0 ∧
    deriv (fun s ↦ px s x) t + planarVel1D prm (px t x) * deriv (px t) x = prm.e * Ex t x ∧
    deriv (fun s ↦ Ex s x) t = -4 * Real.pi * prm.e * n t x * planarVel1D prm (px t x)

theorem isPlanar1DPlasmaDimSol_def (prm : ColdPlasma3DParams) (I Ω : Set ℝ)
    (n px Ex : ℝ → ℝ → ℝ) :
    IsPlanar1DPlasmaDimSol prm I Ω n px Ex =
      (∀ t ∈ I, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun s ↦ n s x) t ∧ DifferentiableAt ℝ (n t) x ∧
        DifferentiableAt ℝ (fun s ↦ px s x) t ∧ DifferentiableAt ℝ (px t) x ∧
        DifferentiableAt ℝ (fun s ↦ Ex s x) t ∧
        deriv (fun s ↦ n s x) t + deriv (fun y ↦ n t y * planarVel1D prm (px t y)) x = 0 ∧
        deriv (fun s ↦ px s x) t + planarVel1D prm (px t x) * deriv (px t) x = prm.e * Ex t x ∧
        deriv (fun s ↦ Ex s x) t = -4 * Real.pi * prm.e * n t x * planarVel1D prm (px t x)) := by
  rfl

theorem isPlanar1DPlasmaDimSol_iff {prm : ColdPlasma3DParams} {I Ω : Set ℝ}
    {n px Ex : ℝ → ℝ → ℝ} :
    IsPlanar1DPlasmaDimSol prm I Ω n px Ex ↔
      ∀ t ∈ I, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun s ↦ n s x) t ∧ DifferentiableAt ℝ (n t) x ∧
        DifferentiableAt ℝ (fun s ↦ px s x) t ∧ DifferentiableAt ℝ (px t) x ∧
        DifferentiableAt ℝ (fun s ↦ Ex s x) t ∧
        deriv (fun s ↦ n s x) t + deriv (fun y ↦ n t y * planarVel1D prm (px t y)) x = 0 ∧
        deriv (fun s ↦ px s x) t + planarVel1D prm (px t x) * deriv (px t) x = prm.e * Ex t x ∧
        deriv (fun s ↦ Ex s x) t = -4 * Real.pi * prm.e * n t x * planarVel1D prm (px t x) := by
  rfl

/-- Dimensionless relativistic Lorentz factor `γ = √(1 + P²)`. -/
def relGamma (P : ℝ) : ℝ := Real.sqrt (1 + P ^ 2)

theorem relGamma_def (P : ℝ) : relGamma P = Real.sqrt (1 + P ^ 2) := by rfl

@[simp]
theorem relGamma_apply (P : ℝ) : relGamma P = Real.sqrt (1 + P ^ 2) := by rfl

theorem one_le_relGamma (P : ℝ) : 1 ≤ relGamma P := by
  rw [relGamma_apply]
  have h0 : (0 : ℝ) ≤ P ^ 2 := by positivity
  simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + P ^ 2 by linarith)

theorem relGamma_pos (P : ℝ) : 0 < relGamma P :=
  lt_of_lt_of_le one_pos (one_le_relGamma P)

/-- Dimensionless relativistic electron velocity `V(P) = P / √(1 + P²)`. -/
def relVel (P : ℝ) : ℝ := P / Real.sqrt (1 + P ^ 2)

theorem relVel_def (P : ℝ) : relVel P = P / Real.sqrt (1 + P ^ 2) := by rfl

@[simp]
theorem relVel_apply (P : ℝ) : relVel P = P / Real.sqrt (1 + P ^ 2) := by rfl

/-- Dimensionless relativistic factor `K(P) = (1 + P²)^{-3/2}` appearing in the linearized
derivative equations (`\eqref{char1d}`, `\eqref{char1dlin}`). -/
def plasmaK (P : ℝ) : ℝ := ((1 + P ^ 2) * Real.sqrt (1 + P ^ 2))⁻¹

theorem plasmaK_def (P : ℝ) : plasmaK P = ((1 + P ^ 2) * Real.sqrt (1 + P ^ 2))⁻¹ := by rfl

@[simp]
theorem plasmaK_apply (P : ℝ) : plasmaK P = ((1 + P ^ 2) * Real.sqrt (1 + P ^ 2))⁻¹ := by rfl

theorem plasmaK_pos (P : ℝ) : 0 < plasmaK P := by
  rw [plasmaK_apply, inv_pos]
  exact mul_pos (by positivity) (relGamma_pos P)

theorem plasmaK_le_one (P : ℝ) : plasmaK P ≤ 1 := by
  rw [plasmaK_apply]
  refine inv_le_one_of_one_le₀ ?_
  have h1 : 1 ≤ 1 + P ^ 2 := by nlinarith
  have h2 : 1 ≤ Real.sqrt (1 + P ^ 2) := one_le_relGamma P
  nlinarith

/-- Classical solution predicate for the dimensionless system with density (`\eqref{3gl3}`)
on `I ×ˢ Ω`. -/
def IsDimlessDensityPlasmaSol (I Ω : Set ℝ) (N P E : ℝ × ℝ → ℝ) : Prop :=
  ∀ θ ∈ I, ∀ ρ ∈ Ω,
    DifferentiableAt ℝ (fun s ↦ N (s, ρ)) θ ∧ DifferentiableAt ℝ (fun y ↦ N (θ, y)) ρ ∧
    DifferentiableAt ℝ (fun s ↦ P (s, ρ)) θ ∧ DifferentiableAt ℝ (fun y ↦ P (θ, y)) ρ ∧
    DifferentiableAt ℝ (fun s ↦ E (s, ρ)) θ ∧
    deriv (fun s ↦ N (s, ρ)) θ + deriv (fun y ↦ N (θ, y) * relVel (P (θ, y))) ρ = 0 ∧
    deriv (fun s ↦ P (s, ρ)) θ + E (θ, ρ) +
      relVel (P (θ, ρ)) * deriv (fun y ↦ P (θ, y)) ρ = 0 ∧
    deriv (fun s ↦ E (s, ρ)) θ = N (θ, ρ) * relVel (P (θ, ρ))

theorem isDimlessDensityPlasmaSol_def (I Ω : Set ℝ) (N P E : ℝ × ℝ → ℝ) :
    IsDimlessDensityPlasmaSol I Ω N P E =
      (∀ θ ∈ I, ∀ ρ ∈ Ω,
        DifferentiableAt ℝ (fun s ↦ N (s, ρ)) θ ∧ DifferentiableAt ℝ (fun y ↦ N (θ, y)) ρ ∧
        DifferentiableAt ℝ (fun s ↦ P (s, ρ)) θ ∧ DifferentiableAt ℝ (fun y ↦ P (θ, y)) ρ ∧
        DifferentiableAt ℝ (fun s ↦ E (s, ρ)) θ ∧
        deriv (fun s ↦ N (s, ρ)) θ + deriv (fun y ↦ N (θ, y) * relVel (P (θ, y))) ρ = 0 ∧
        deriv (fun s ↦ P (s, ρ)) θ + E (θ, ρ) +
          relVel (P (θ, ρ)) * deriv (fun y ↦ P (θ, y)) ρ = 0 ∧
        deriv (fun s ↦ E (s, ρ)) θ = N (θ, ρ) * relVel (P (θ, ρ))) := by rfl

theorem isDimlessDensityPlasmaSol_iff {I Ω : Set ℝ} {N P E : ℝ × ℝ → ℝ} :
    IsDimlessDensityPlasmaSol I Ω N P E ↔
      ∀ θ ∈ I, ∀ ρ ∈ Ω,
        DifferentiableAt ℝ (fun s ↦ N (s, ρ)) θ ∧ DifferentiableAt ℝ (fun y ↦ N (θ, y)) ρ ∧
        DifferentiableAt ℝ (fun s ↦ P (s, ρ)) θ ∧ DifferentiableAt ℝ (fun y ↦ P (θ, y)) ρ ∧
        DifferentiableAt ℝ (fun s ↦ E (s, ρ)) θ ∧
        deriv (fun s ↦ N (s, ρ)) θ + deriv (fun y ↦ N (θ, y) * relVel (P (θ, y))) ρ = 0 ∧
        deriv (fun s ↦ P (s, ρ)) θ + E (θ, ρ) +
          relVel (P (θ, ρ)) * deriv (fun y ↦ P (θ, y)) ρ = 0 ∧
        deriv (fun s ↦ E (s, ρ)) θ = N (θ, ρ) * relVel (P (θ, ρ)) := by rfl

/-- Algebraic density recovery relation `N = 1 - ∂_ρ E` (`\eqref{3gl4}`). -/
def IsClassicalDensityRelation (I Ω : Set ℝ) (N E : ℝ × ℝ → ℝ) : Prop :=
  ∀ θ ∈ I, ∀ ρ ∈ Ω,
    DifferentiableAt ℝ (fun y ↦ E (θ, y)) ρ ∧
    N (θ, ρ) = 1 - deriv (fun y ↦ E (θ, y)) ρ

theorem isClassicalDensityRelation_def (I Ω : Set ℝ) (N E : ℝ × ℝ → ℝ) :
    IsClassicalDensityRelation I Ω N E =
      (∀ θ ∈ I, ∀ ρ ∈ Ω,
        DifferentiableAt ℝ (fun y ↦ E (θ, y)) ρ ∧
        N (θ, ρ) = 1 - deriv (fun y ↦ E (θ, y)) ρ) := by rfl

theorem isClassicalDensityRelation_iff {I Ω : Set ℝ} {N E : ℝ × ℝ → ℝ} :
    IsClassicalDensityRelation I Ω N E ↔
      ∀ θ ∈ I, ∀ ρ ∈ Ω,
        DifferentiableAt ℝ (fun y ↦ E (θ, y)) ρ ∧
        N (θ, ρ) = 1 - deriv (fun y ↦ E (θ, y)) ρ := by rfl

/-- Smooth (`C¹`) classical solution to the 1D relativistic cold plasma system (`\eqref{u1}`)
on `I ×ˢ Set.univ`. -/
def IsColdPlasma1DSolOn (I : Set ℝ) (P E : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 P (I ×ˢ univ) ∧ ContDiffOn ℝ 1 E (I ×ˢ univ) ∧
  ∀ θ ∈ I, ∀ ρ : ℝ,
    DifferentiableAt ℝ (fun s ↦ P (s, ρ)) θ ∧ DifferentiableAt ℝ (fun y ↦ P (θ, y)) ρ ∧
    DifferentiableAt ℝ (fun s ↦ E (s, ρ)) θ ∧ DifferentiableAt ℝ (fun y ↦ E (θ, y)) ρ ∧
    deriv (fun s ↦ P (s, ρ)) θ + relVel (P (θ, ρ)) * deriv (fun y ↦ P (θ, y)) ρ +
      E (θ, ρ) = 0 ∧
    deriv (fun s ↦ E (s, ρ)) θ + relVel (P (θ, ρ)) * deriv (fun y ↦ E (θ, y)) ρ -
      relVel (P (θ, ρ)) = 0

theorem isColdPlasma1DSolOn_def (I : Set ℝ) (P E : ℝ × ℝ → ℝ) :
    IsColdPlasma1DSolOn I P E =
      (ContDiffOn ℝ 1 P (I ×ˢ univ) ∧ ContDiffOn ℝ 1 E (I ×ˢ univ) ∧
      ∀ θ ∈ I, ∀ ρ : ℝ,
        DifferentiableAt ℝ (fun s ↦ P (s, ρ)) θ ∧ DifferentiableAt ℝ (fun y ↦ P (θ, y)) ρ ∧
        DifferentiableAt ℝ (fun s ↦ E (s, ρ)) θ ∧ DifferentiableAt ℝ (fun y ↦ E (θ, y)) ρ ∧
        deriv (fun s ↦ P (s, ρ)) θ + relVel (P (θ, ρ)) * deriv (fun y ↦ P (θ, y)) ρ +
          E (θ, ρ) = 0 ∧
        deriv (fun s ↦ E (s, ρ)) θ + relVel (P (θ, ρ)) * deriv (fun y ↦ E (θ, y)) ρ -
          relVel (P (θ, ρ)) = 0) := by rfl

theorem isColdPlasma1DSolOn_iff {I : Set ℝ} {P E : ℝ × ℝ → ℝ} :
    IsColdPlasma1DSolOn I P E ↔
      ContDiffOn ℝ 1 P (I ×ˢ univ) ∧ ContDiffOn ℝ 1 E (I ×ˢ univ) ∧
      ∀ θ ∈ I, ∀ ρ : ℝ,
        DifferentiableAt ℝ (fun s ↦ P (s, ρ)) θ ∧ DifferentiableAt ℝ (fun y ↦ P (θ, y)) ρ ∧
        DifferentiableAt ℝ (fun s ↦ E (s, ρ)) θ ∧ DifferentiableAt ℝ (fun y ↦ E (θ, y)) ρ ∧
        deriv (fun s ↦ P (s, ρ)) θ + relVel (P (θ, ρ)) * deriv (fun y ↦ P (θ, y)) ρ +
          E (θ, ρ) = 0 ∧
        deriv (fun s ↦ E (s, ρ)) θ + relVel (P (θ, ρ)) * deriv (fun y ↦ E (θ, y)) ρ -
          relVel (P (θ, ρ)) = 0 := by rfl

/-- Smooth solution to the Cauchy problem (`\eqref{u1}`, `\eqref{cd1}`) on `I ×ˢ Set.univ`. -/
def IsColdPlasma1DCauchySolOn (I : Set ℝ) (P₀ E₀ : ℝ → ℝ) (P E : ℝ × ℝ → ℝ) : Prop :=
  IsColdPlasma1DSolOn I P E ∧ ∀ ρ : ℝ, P (0, ρ) = P₀ ρ ∧ E (0, ρ) = E₀ ρ

theorem isColdPlasma1DCauchySolOn_def (I : Set ℝ) (P₀ E₀ : ℝ → ℝ) (P E : ℝ × ℝ → ℝ) :
    IsColdPlasma1DCauchySolOn I P₀ E₀ P E =
      (IsColdPlasma1DSolOn I P E ∧ ∀ ρ : ℝ, P (0, ρ) = P₀ ρ ∧ E (0, ρ) = E₀ ρ) := by rfl

theorem isColdPlasma1DCauchySolOn_iff {I : Set ℝ} {P₀ E₀ : ℝ → ℝ} {P E : ℝ × ℝ → ℝ} :
    IsColdPlasma1DCauchySolOn I P₀ E₀ P E ↔
      IsColdPlasma1DSolOn I P E ∧ ∀ ρ : ℝ, P (0, ρ) = P₀ ρ ∧ E (0, ρ) = E₀ ρ := by rfl

/-! ### Main Theorem Data Quantities & Characteristic Systems -/

/-- Characteristic energy invariant `C(ρ) = 2 √(1 + P₀(ρ)²) + E₀(ρ)²`. -/
def plasmaC (P₀ E₀ : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  2 * Real.sqrt (1 + P₀ ρ ^ 2) + E₀ ρ ^ 2

theorem plasmaC_def (P₀ E₀ : ℝ → ℝ) (ρ : ℝ) :
    plasmaC P₀ E₀ ρ = 2 * Real.sqrt (1 + P₀ ρ ^ 2) + E₀ ρ ^ 2 := by rfl

@[simp]
theorem plasmaC_apply (P₀ E₀ : ℝ → ℝ) (ρ : ℝ) :
    plasmaC P₀ E₀ ρ = 2 * Real.sqrt (1 + P₀ ρ ^ 2) + E₀ ρ ^ 2 := by rfl

theorem two_le_plasmaC (P₀ E₀ : ℝ → ℝ) (ρ : ℝ) : 2 ≤ plasmaC P₀ E₀ ρ := by
  rw [plasmaC_apply]
  have h1 : 1 ≤ Real.sqrt (1 + P₀ ρ ^ 2) := one_le_relGamma (P₀ ρ)
  nlinarith [sq_nonneg (E₀ ρ)]

/-- Lower bound `K_-(ρ) = 8 / C(ρ)³` on `K(θ) = (1 + P(θ)²)^{-3/2}` along the characteristic
from `ρ`. -/
def plasmaKMin (P₀ E₀ : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  8 / plasmaC P₀ E₀ ρ ^ 3

theorem plasmaKMin_def (P₀ E₀ : ℝ → ℝ) (ρ : ℝ) :
    plasmaKMin P₀ E₀ ρ = 8 / plasmaC P₀ E₀ ρ ^ 3 := by rfl

@[simp]
theorem plasmaKMin_apply (P₀ E₀ : ℝ → ℝ) (ρ : ℝ) :
    plasmaKMin P₀ E₀ ρ = 8 / plasmaC P₀ E₀ ρ ^ 3 := by rfl

theorem plasmaKMin_pos (P₀ E₀ : ℝ → ℝ) (ρ : ℝ) : 0 < plasmaKMin P₀ E₀ ρ := by
  rw [plasmaKMin_apply]
  have hC : 2 ≤ plasmaC P₀ E₀ ρ := two_le_plasmaC P₀ E₀ ρ
  positivity

theorem plasmaKMin_le_one (P₀ E₀ : ℝ → ℝ) (ρ : ℝ) : plasmaKMin P₀ E₀ ρ ≤ 1 := by
  rw [plasmaKMin_apply]
  have hC : 2 ≤ plasmaC P₀ E₀ ρ := two_le_plasmaC P₀ E₀ ρ
  have hC3 : 0 < plasmaC P₀ E₀ ρ ^ 3 := pow_pos (lt_of_lt_of_le (by norm_num) hC) 3
  rw [div_le_one hC3]
  nlinarith [sq_nonneg (plasmaC P₀ E₀ ρ)]

/-- Pointwise expression inside `\eqref{condn}`:
`K_-^{n-1} (1 - e₀)² - e₀² / K_- - p₀²`, where `p₀ = P₀'` and `e₀ = E₀'`. -/
def sufficientConditionExpr (n : ℕ) (P₀ E₀ : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  plasmaKMin P₀ E₀ ρ ^ (n - 1) * (1 - deriv E₀ ρ) ^ 2 -
    (deriv E₀ ρ) ^ 2 / plasmaKMin P₀ E₀ ρ - (deriv P₀ ρ) ^ 2

theorem sufficientConditionExpr_def (n : ℕ) (P₀ E₀ : ℝ → ℝ) (ρ : ℝ) :
    sufficientConditionExpr n P₀ E₀ ρ =
      plasmaKMin P₀ E₀ ρ ^ (n - 1) * (1 - deriv E₀ ρ) ^ 2 -
        (deriv E₀ ρ) ^ 2 / plasmaKMin P₀ E₀ ρ - (deriv P₀ ρ) ^ 2 := by rfl

@[simp]
theorem sufficientConditionExpr_apply (n : ℕ) (P₀ E₀ : ℝ → ℝ) (ρ : ℝ) :
    sufficientConditionExpr n P₀ E₀ ρ =
      plasmaKMin P₀ E₀ ρ ^ (n - 1) * (1 - deriv E₀ ρ) ^ 2 -
        (deriv E₀ ρ) ^ 2 / plasmaKMin P₀ E₀ ρ - (deriv P₀ ρ) ^ 2 := by rfl

/-- Vector field for the autonomous characteristic ODE (`\eqref{char1}`) on `(P, E, ρ)`. -/
def charRHS (_ : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-x.2.1, relVel x.1, relVel x.1)

theorem charRHS_def (t : ℝ) (x : ℝ × ℝ × ℝ) :
    charRHS t x = (-x.2.1, relVel x.1, relVel x.1) := by rfl

@[simp]
theorem charRHS_apply (t : ℝ) (P E ρ : ℝ) :
    charRHS t (P, E, ρ) = (-E, relVel P, relVel P) := by rfl

/-- Predicate stating that `(P, E, ρ)` solves the characteristic system (`\eqref{char1}`) on `S`. -/
def IsCharSolOn (S : Set ℝ) (P E ρ : ℝ → ℝ) : Prop :=
  ∀ θ ∈ S,
    HasDerivWithinAt P (-E θ) S θ ∧
    HasDerivWithinAt E (relVel (P θ)) S θ ∧
    HasDerivWithinAt ρ (relVel (P θ)) S θ

theorem isCharSolOn_def (S : Set ℝ) (P E ρ : ℝ → ℝ) :
    IsCharSolOn S P E ρ =
      (∀ θ ∈ S,
        HasDerivWithinAt P (-E θ) S θ ∧
        HasDerivWithinAt E (relVel (P θ)) S θ ∧
        HasDerivWithinAt ρ (relVel (P θ)) S θ) := by rfl

theorem isCharSolOn_iff {S : Set ℝ} {P E ρ : ℝ → ℝ} :
    IsCharSolOn S P E ρ ↔
      ∀ θ ∈ S,
        HasDerivWithinAt P (-E θ) S θ ∧
        HasDerivWithinAt E (relVel (P θ)) S θ ∧
        HasDerivWithinAt ρ (relVel (P θ)) S θ := by rfl

/-- Derivative characteristic system (`\eqref{char1d}`) along a trajectory `P(θ)`. -/
def IsGradCharSolOn (S : Set ℝ) (P p e : ℝ → ℝ) : Prop :=
  ∀ θ ∈ S,
    HasDerivWithinAt p (-e θ - plasmaK (P θ) * p θ ^ 2) S θ ∧
    HasDerivWithinAt e ((1 - e θ) * plasmaK (P θ) * p θ) S θ

theorem isGradCharSolOn_def (S : Set ℝ) (P p e : ℝ → ℝ) :
    IsGradCharSolOn S P p e =
      (∀ θ ∈ S,
        HasDerivWithinAt p (-e θ - plasmaK (P θ) * p θ ^ 2) S θ ∧
        HasDerivWithinAt e ((1 - e θ) * plasmaK (P θ) * p θ) S θ) := by rfl

theorem isGradCharSolOn_iff {S : Set ℝ} {P p e : ℝ → ℝ} :
    IsGradCharSolOn S P p e ↔
      ∀ θ ∈ S,
        HasDerivWithinAt p (-e θ - plasmaK (P θ) * p θ ^ 2) S θ ∧
        HasDerivWithinAt e ((1 - e θ) * plasmaK (P θ) * p θ) S θ := by rfl

/-- Linearized extended system (`\eqref{char1dlin}`) for `(p̄, ē, q)` along `P(θ)`. -/
def IsExtLinCharSolOn (S : Set ℝ) (P pBar eBar q : ℝ → ℝ) : Prop :=
  ∀ θ ∈ S,
    HasDerivWithinAt pBar (-eBar θ) S θ ∧
    HasDerivWithinAt eBar (plasmaK (P θ) * pBar θ) S θ ∧
    HasDerivWithinAt q (plasmaK (P θ) * pBar θ) S θ

theorem isExtLinCharSolOn_def (S : Set ℝ) (P pBar eBar q : ℝ → ℝ) :
    IsExtLinCharSolOn S P pBar eBar q =
      (∀ θ ∈ S,
        HasDerivWithinAt pBar (-eBar θ) S θ ∧
        HasDerivWithinAt eBar (plasmaK (P θ) * pBar θ) S θ ∧
        HasDerivWithinAt q (plasmaK (P θ) * pBar θ) S θ) := by rfl

theorem isExtLinCharSolOn_iff {S : Set ℝ} {P pBar eBar q : ℝ → ℝ} :
    IsExtLinCharSolOn S P pBar eBar q ↔
      ∀ θ ∈ S,
        HasDerivWithinAt pBar (-eBar θ) S θ ∧
        HasDerivWithinAt eBar (plasmaK (P θ) * pBar θ) S θ ∧
        HasDerivWithinAt q (plasmaK (P θ) * pBar θ) S θ := by rfl

/-- Momentum turning point `P_+ = √(C² - 4) / 2` for characteristic energy `C ≥ 2`. -/
def plasmaTurnP (C : ℝ) : ℝ := Real.sqrt (C ^ 2 - 4) / 2

theorem plasmaTurnP_def (C : ℝ) : plasmaTurnP C = Real.sqrt (C ^ 2 - 4) / 2 := by rfl

@[simp]
theorem plasmaTurnP_apply (C : ℝ) : plasmaTurnP C = Real.sqrt (C ^ 2 - 4) / 2 := by rfl

/-- Characteristic oscillation period integral from Section 3.1:
`T(C) = 2 ∫_{-P_+}^{P_+} dP / √(C - 2 √(1 + P²))`. -/
def plasmaPeriodInt (C : ℝ) : ℝ :=
  2 * ∫ P in (-plasmaTurnP C)..(plasmaTurnP C), 1 / Real.sqrt (C - 2 * Real.sqrt (1 + P ^ 2))

theorem plasmaPeriodInt_def (C : ℝ) :
    plasmaPeriodInt C =
      2 * ∫ P in (-plasmaTurnP C)..(plasmaTurnP C),
        1 / Real.sqrt (C - 2 * Real.sqrt (1 + P ^ 2)) := by rfl

/-- Nonsingular trigonometric parametrization of the period `T(C)`:
`4 √2 ∫₀^{π/2} (1 + (C/2 - 1) sin² φ) / √(2 + (C/2 - 1) sin² φ) dφ`. -/
def plasmaPeriodTrig (C : ℝ) : ℝ :=
  4 * Real.sqrt 2 * ∫ φ in (0 : ℝ)..(Real.pi / 2),
    (1 + (C / 2 - 1) * Real.sin φ ^ 2) / Real.sqrt (2 + (C / 2 - 1) * Real.sin φ ^ 2)

theorem plasmaPeriodTrig_def (C : ℝ) :
    plasmaPeriodTrig C =
      4 * Real.sqrt 2 * ∫ φ in (0 : ℝ)..(Real.pi / 2),
        (1 + (C / 2 - 1) * Real.sin φ ^ 2) / Real.sqrt (2 + (C / 2 - 1) * Real.sin φ ^ 2) := by
  rfl

/-! ### Sections 3.3 and 4.1: Gaussian Laser Pulse Initial Profiles -/

/-- Gaussian potential electric field profile (`\eqref{cd1p}`):
`E₀(ρ) = (a_* / ρ_*)² ρ exp(-2 ρ² / ρ_*²)`. -/
def gaussianE0 (aStar ρStar ρ : ℝ) : ℝ :=
  (aStar / ρStar) ^ 2 * ρ * Real.exp (-2 * ρ ^ 2 / ρStar ^ 2)

theorem gaussianE0_def (aStar ρStar ρ : ℝ) :
    gaussianE0 aStar ρStar ρ =
      (aStar / ρStar) ^ 2 * ρ * Real.exp (-2 * ρ ^ 2 / ρStar ^ 2) := by rfl

@[simp]
theorem gaussianE0_apply (aStar ρStar ρ : ℝ) :
    gaussianE0 aStar ρStar ρ =
      (aStar / ρStar) ^ 2 * ρ * Real.exp (-2 * ρ ^ 2 / ρStar ^ 2) := by rfl

/-- Odd Gaussian initial profile used in Section 4 (`\eqref{cd1all}`):
`f(ρ) = α ρ exp(-2 ρ² / ρ_*²)`. -/
def oddGaussianProfile (α ρStar ρ : ℝ) : ℝ :=
  α * ρ * Real.exp (-2 * ρ ^ 2 / ρStar ^ 2)

theorem oddGaussianProfile_def (α ρStar ρ : ℝ) :
    oddGaussianProfile α ρStar ρ = α * ρ * Real.exp (-2 * ρ ^ 2 / ρStar ^ 2) := by rfl

@[simp]
theorem oddGaussianProfile_apply (α ρStar ρ : ℝ) :
    oddGaussianProfile α ρStar ρ = α * ρ * Real.exp (-2 * ρ ^ 2 / ρStar ^ 2) := by rfl

end

end

end Papers.arxiv_2510_16613
