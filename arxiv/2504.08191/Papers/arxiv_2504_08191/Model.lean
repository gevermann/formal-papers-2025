module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Urmee Maitra, Ashish R. Hota, Rohit Gupta,
   Alfred O. Hero, "Optimal protection and vaccination against epidemics with reinfection risk",
   arXiv:2504.08191, https://arxiv.org/abs/2504.08191. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.ODE.PlanarStability
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Controlled SIRI Epidemiological Model, Equilibria, and Local Asymptotic Stability

Formalizes Section 2 of Urmee Maitra, Ashish R. Hota, Rohit Gupta, and
Alfred O. Hero, *Optimal protection and vaccination against epidemics with reinfection risk*
(`arXiv:2504.08191`):

1. **Controlled SIRI model & simplex state space**: positive epidemiological and economic
   parameters `SIRIParams`, the probability simplex `siriSimplex`, the admissible control box
   `siriControlSet`, the controlled SIRI vector field `siriField` and its control-affine
   decomposition (`siriDrift`, `siriProtField`, `siriVaccField`), total-mass conservation, and
   exact SIR (`β̂ = 0`) and SIS (`β = β̂`) special-case reductions.
2. **Equilibrium points (`E_DFE` and `E_EE`)**: existence, simplex membership, and classification
   of disease-free (`dfePoint`) and endemic (`endemicPoint`) equilibria under constant inputs
   `(uPEq, uVEq)`.
3. **Local asymptotic stability**: the reduced 2D `(x_S, x_I)` dynamics,
   the Jacobian matrix `siriReducedJacobian` at `E_DFE` and `E_EE`, negative-real-part eigenvalue
   criteria via `ODE.forall_re_neg_of_charpoly_finTwo_iff`, and full nonlinear local asymptotic
   stability `ODE.IsAsympStableOn` on the invariant simplex.

## Main declarations

* `Papers.arxiv_2504_08191.SIRIParams`
* `Papers.arxiv_2504_08191.siriSimplex`, `Papers.arxiv_2504_08191.siriEndemicSimplex`
* `Papers.arxiv_2504_08191.siriControlSet`
* `Papers.arxiv_2504_08191.siriField`, `Papers.arxiv_2504_08191.siriDrift`,
  `Papers.arxiv_2504_08191.siriProtField`, `Papers.arxiv_2504_08191.siriVaccField`
* `Papers.arxiv_2504_08191.dfePoint`, `Papers.arxiv_2504_08191.endemicPoint`
* `Papers.arxiv_2504_08191.siriReducedField`, `Papers.arxiv_2504_08191.siriReducedJacobian`
* `Papers.arxiv_2504_08191.prop_eq_pts_dfe_eigenvalues`,
  `Papers.arxiv_2504_08191.prop_eq_pts_dfe_asympStable`,
  `Papers.arxiv_2504_08191.prop_eq_pts_ee_eigenvalues`,
  `Papers.arxiv_2504_08191.prop_eq_pts_ee_asympStable`

## Source correspondence

- `main.tex` (`arXiv:2504.08191`):
  - Eq. `\eqref{system_eq}` (`main.tex:157-163`): `siriField`.
  - Remarks 2–3 (`main.tex:170, 176`): `siriField_sum_eq_zero`, `siriField_reinfection_zero`,
    `siriField_equal_rates`.
  - Equilibria (`main.tex:181-185`): `dfePoint`, `endemicPoint`, `siriField_dfePoint_eq_zero`,
    `siriField_endemicPoint_eq_zero`.
  - Proposition 1 (`\label{prop:eq_pts}`, `main.tex:189-229`): `siriReducedJacobian_dfe`,
    `siriReducedJacobian_ee`, `prop_eq_pts_dfe_eigenvalues`, `prop_eq_pts_dfe_asympStable`,
    `prop_eq_pts_ee_eigenvalues`, `prop_eq_pts_ee_asympStable`.

## Formalization Notes

- None in Section 2 equilibrium stability statements (for Lemma 2.1 simplex invariance, see
  `Invariance.lean` and `README.md#formalization-notes`).
-/

namespace Papers.arxiv_2504_08191

open Filter Topology Metric Set

public section

/-- Epidemiological parameters (`β`, `β̂`, `γ`), admissible control thresholds
(`uPMin`, `uVMax`), and linear running-cost weights (`cP`, `cV`, `cI`) for the controlled
SIRI epidemic optimal control problem (`arXiv:2504.08191`, Sections 2–3). -/
@[ext]
structure SIRIParams where
  /-- Initial infection rate `β > 0` for susceptible individuals. -/
  beta : ℝ
  /-- Reinfection rate `β̂ > 0` for recovered individuals. -/
  betaHat : ℝ
  /-- Natural recovery rate `γ > 0` for infected individuals. -/
  gamma : ℝ
  /-- Minimum unprotected fraction `u_{Pmin} ∈ (0, 1)`. -/
  uPMin : ℝ
  /-- Maximum vaccination rate `u_{Vmax} ∈ (0, 1)`. -/
  uVMax : ℝ
  /-- Protection cost weight `c_P > 0`. -/
  cP : ℝ
  /-- Vaccination cost weight `c_V > 0`. -/
  cV : ℝ
  /-- Infection cost weight `c_I > 0`. -/
  cI : ℝ
  /-- Positivity of initial infection rate `β`. -/
  beta_pos : 0 < beta
  /-- Positivity of reinfection rate `β̂`. -/
  betaHat_pos : 0 < betaHat
  /-- Positivity of recovery rate `γ`. -/
  gamma_pos : 0 < gamma
  /-- Positivity of protection lower threshold `u_{Pmin}`. -/
  uPMin_pos : 0 < uPMin
  /-- Strict upper bound `u_{Pmin} < 1` ensuring non-degenerate protection range. -/
  uPMin_lt_one : uPMin < 1
  /-- Positivity of vaccination upper threshold `u_{Vmax}`. -/
  uVMax_pos : 0 < uVMax
  /-- Strict upper bound `u_{Vmax} < 1` excluding instantaneous full vaccination. -/
  uVMax_lt_one : uVMax < 1
  /-- Positivity of protection cost weight `c_P`. -/
  cP_pos : 0 < cP
  /-- Positivity of vaccination cost weight `c_V`. -/
  cV_pos : 0 < cV
  /-- Positivity of infection cost weight `c_I`. -/
  cI_pos : 0 < cI

/-- Susceptible population fraction coordinate `x_S` of `x ∈ EuclideanSpace ℝ (Fin 3)`. -/
def xS (x : EuclideanSpace ℝ (Fin 3)) : ℝ := x 0

/-- Infected population fraction coordinate `x_I` of `x ∈ EuclideanSpace ℝ (Fin 3)`. -/
def xI (x : EuclideanSpace ℝ (Fin 3)) : ℝ := x 1

/-- Recovered population fraction coordinate `x_R` of `x ∈ EuclideanSpace ℝ (Fin 3)`. -/
def xR (x : EuclideanSpace ℝ (Fin 3)) : ℝ := x 2

/-- Construct a 3-compartment state vector `(s, i, r)` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def mkState (s i r : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![s, i, r]

@[simp, grind =]
lemma xS_mkState (s i r : ℝ) : xS (mkState s i r) = s := by simp [xS, mkState]

@[simp, grind =]
lemma xI_mkState (s i r : ℝ) : xI (mkState s i r) = i := by simp [xI, mkState]

@[simp, grind =]
lemma xR_mkState (s i r : ℝ) : xR (mkState s i r) = r := by simp [xR, mkState]

@[simp, grind =]
lemma mkState_eta (x : EuclideanSpace ℝ (Fin 3)) : mkState (xS x) (xI x) (xR x) = x := by
  ext j
  fin_cases j <;> simp [mkState, xS, xI, xR]

lemma xS_add (x y : EuclideanSpace ℝ (Fin 3)) : xS (x + y) = xS x + xS y := by simp [xS]
lemma xI_add (x y : EuclideanSpace ℝ (Fin 3)) : xI (x + y) = xI x + xI y := by simp [xI]
lemma xR_add (x y : EuclideanSpace ℝ (Fin 3)) : xR (x + y) = xR x + xR y := by simp [xR]
lemma xS_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : xS (c • x) = c * xS x := by simp [xS]
lemma xI_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : xI (c • x) = c * xI x := by simp [xI]
lemma xR_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : xR (c • x) = c * xR x := by simp [xR]

/-- The epidemiological probability simplex
`Δ² = {(x_S, x_I, x_R) ∈ ℝ³ | 0 ≤ x_S ∧ 0 ≤ x_I ∧ 0 ≤ x_R ∧ x_S + x_I + x_R = 1}`. -/
def siriSimplex : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | 0 ≤ xS x ∧ 0 ≤ xI x ∧ 0 ≤ xR x ∧ xS x + xI x + xR x = 1}

lemma mem_siriSimplex_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ siriSimplex ↔ 0 ≤ xS x ∧ 0 ≤ xI x ∧ 0 ≤ xR x ∧ xS x + xI x + xR x = 1 :=
  Iff.rfl

/-- The interior endemic simplex `{(x_S, x_I, x_R) ∈ Δ² | 0 < x_S ∧ 0 < x_I}` where both
susceptible and infected populations are strictly positive. -/
def siriEndemicSimplex : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | 0 < xS x ∧ 0 < xI x ∧ 0 ≤ xR x ∧ xS x + xI x + xR x = 1}

lemma mem_siriEndemicSimplex_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ siriEndemicSimplex ↔ 0 < xS x ∧ 0 < xI x ∧ 0 ≤ xR x ∧ xS x + xI x + xR x = 1 :=
  Iff.rfl

lemma siriEndemicSimplex_subset_siriSimplex : siriEndemicSimplex ⊆ siriSimplex := by
  intro x hx
  exact ⟨hx.1.le, hx.2.1.le, hx.2.2.1, hx.2.2.2⟩

/-- Admissible control box `U_ad = [u_{Pmin}, 1] × [0, u_{Vmax}]` (`main.tex:173, 317-318`). -/
def siriControlSet (p : SIRIParams) : Set (ℝ × ℝ) :=
  Icc p.uPMin 1 ×ˢ Icc 0 p.uVMax

lemma mem_siriControlSet_iff {p : SIRIParams} {u : ℝ × ℝ} :
    u ∈ siriControlSet p ↔ p.uPMin ≤ u.1 ∧ u.1 ≤ 1 ∧ 0 ≤ u.2 ∧ u.2 ≤ p.uVMax := by
  rw [siriControlSet, Set.mem_prod, Set.mem_Icc, Set.mem_Icc, and_assoc]

lemma siriControlSet_isCompact (p : SIRIParams) : IsCompact (siriControlSet p) :=
  isCompact_Icc.prod isCompact_Icc

lemma siriControlSet_convex (p : SIRIParams) : Convex ℝ (siriControlSet p) :=
  (convex_Icc p.uPMin 1).prod (convex_Icc 0 p.uVMax)

lemma siriControlSet_nonempty (p : SIRIParams) : (siriControlSet p).Nonempty :=
  ⟨(p.uPMin, 0), ⟨le_rfl, p.uPMin_lt_one.le⟩, ⟨le_rfl, p.uVMax_pos.le⟩⟩

/-- Drift vector field `f(x) = (0, -γ x_I, γ x_I)` in Eq. `\eqref{eq:compact_sys_eq}`
(`main.tex:245-248`). -/
noncomputable def siriDrift (p : SIRIParams) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  mkState 0 (-p.gamma * xI x) (p.gamma * xI x)

/-- Protection control vector field
`g_1(x) = (-β x_S x_I, β x_S x_I + β̂ x_R x_I, -β̂ x_I x_R)` (`main.tex:249-252`). -/
noncomputable def siriProtField (p : SIRIParams) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  mkState (-p.beta * xS x * xI x)
    (p.beta * xS x * xI x + p.betaHat * xR x * xI x)
    (-p.betaHat * xI x * xR x)

/-- Vaccination control vector field `g_2(x) = (-x_S, 0, x_S)` (`main.tex:253-257`). -/
noncomputable def siriVaccField (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  mkState (-xS x) 0 (xS x)

/-- Controlled SIRI vector field `F(x, u) = f(x) + u_P g_1(x) + u_V g_2(x)` in
Eq. `\eqref{system_eq}` (`main.tex:157-163`). -/
noncomputable def siriField (p : SIRIParams) (u : ℝ × ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  siriDrift p x + u.1 • siriProtField p x + u.2 • siriVaccField x

@[simp, grind =]
lemma xS_siriField (p : SIRIParams) (u : ℝ × ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    xS (siriField p u x) = -p.beta * xS x * xI x * u.1 - xS x * u.2 := by
  simp [siriField, siriDrift, siriProtField, siriVaccField, xS_add, xS_smul]
  ring

@[simp, grind =]
lemma xI_siriField (p : SIRIParams) (u : ℝ × ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    xI (siriField p u x) =
      p.beta * xS x * xI x * u.1 + p.betaHat * xR x * xI x * u.1 - p.gamma * xI x := by
  simp [siriField, siriDrift, siriProtField, siriVaccField, xI_add, xI_smul]
  ring

@[simp, grind =]
lemma xR_siriField (p : SIRIParams) (u : ℝ × ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    xR (siriField p u x) =
      -p.betaHat * xR x * xI x * u.1 + xS x * u.2 + p.gamma * xI x := by
  simp [siriField, siriDrift, siriProtField, siriVaccField, xR_add, xR_smul]
  ring

/-- Total population conservation along the SIRI vector field (Remark 2, `main.tex:170`):
`ẋ_S + ẋ_I + ẋ_R = 0` identically for all states and controls. -/
theorem siriField_sum_eq_zero (p : SIRIParams) (u : ℝ × ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    xS (siriField p u x) + xI (siriField p u x) + xR (siriField p u x) = 0 := by
  simp only [xS_siriField, xI_siriField, xR_siriField]
  ring

/-- Special case `β̂ = 0` (Remark 3, `main.tex:176`): when reinfection is absent (`β̂ = 0`),
the SIRI vector field reduces to the controlled SIR model with permanent recovery. -/
theorem siriField_reinfection_zero (β γ uP uV : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    let F_sir : EuclideanSpace ℝ (Fin 3) :=
      mkState (-β * xS x * xI x * uP - xS x * uV)
        (β * xS x * xI x * uP - γ * xI x)
        (xS x * uV + γ * xI x)
    mkState (-β * xS x * xI x * uP - xS x * uV)
      (β * xS x * xI x * uP + (0 : ℝ) * xR x * xI x * uP - γ * xI x)
      (-(0 : ℝ) * xR x * xI x * uP + xS x * uV + γ * xI x) = F_sir := by
  ext j
  fin_cases j <;> simp [mkState]

/-- Special case `β = β̂` (Remark 3, `main.tex:176`): when initial infection and reinfection
rates coincide (`p.betaHat = p.beta`), the aggregate non-infected fraction `y_S = x_S + x_R`
and infected fraction `x_I` obey the closed controlled SIS equations. -/
theorem siriField_equal_rates (p : SIRIParams) (h_eq : p.betaHat = p.beta)
    (u : ℝ × ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    xS (siriField p u x) + xR (siriField p u x) =
      -p.beta * (xS x + xR x) * xI x * u.1 + p.gamma * xI x ∧
    xI (siriField p u x) =
      p.beta * (xS x + xR x) * xI x * u.1 - p.gamma * xI x := by
  simp only [xS_siriField, xI_siriField, xR_siriField, h_eq]
  constructor <;> ring

/-! ### Equilibrium Points and Local Asymptotic Stability -/

/-- Disease-free equilibrium point `E_{DFE} = (0, 0, 1)` (`main.tex:183`). -/
noncomputable def dfePoint : EuclideanSpace ℝ (Fin 3) :=
  mkState 0 0 1

@[simp, grind =] lemma xS_dfePoint : xS dfePoint = 0 := by simp [dfePoint]
@[simp, grind =] lemma xI_dfePoint : xI dfePoint = 0 := by simp [dfePoint]
@[simp, grind =] lemma xR_dfePoint : xR dfePoint = 1 := by simp [dfePoint]

/-- Endemic equilibrium point
`E_{EE} = (0, 1 - γ / (β̂ u_P^{eq}), γ / (β̂ u_P^{eq}))` (`main.tex:184`). -/
noncomputable def endemicPoint (p : SIRIParams) (uPEq : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  mkState 0 (1 - p.gamma / (p.betaHat * uPEq)) (p.gamma / (p.betaHat * uPEq))

@[simp, grind =] lemma xS_endemicPoint (p : SIRIParams) (uPEq : ℝ) :
    xS (endemicPoint p uPEq) = 0 := by simp [endemicPoint]
@[simp, grind =] lemma xI_endemicPoint (p : SIRIParams) (uPEq : ℝ) :
    xI (endemicPoint p uPEq) = 1 - p.gamma / (p.betaHat * uPEq) := by simp [endemicPoint]
@[simp, grind =] lemma xR_endemicPoint (p : SIRIParams) (uPEq : ℝ) :
    xR (endemicPoint p uPEq) = p.gamma / (p.betaHat * uPEq) := by simp [endemicPoint]

theorem dfePoint_mem_siriSimplex : dfePoint ∈ siriSimplex := by
  simp [siriSimplex]

theorem siriField_dfePoint_eq_zero (p : SIRIParams) (uPEq uVEq : ℝ) :
    siriField p (uPEq, uVEq) dfePoint = 0 := by
  ext j
  fin_cases j
  · exact (xS_siriField p (uPEq, uVEq) dfePoint).trans (by simp)
  · exact (xI_siriField p (uPEq, uVEq) dfePoint).trans (by simp)
  · exact (xR_siriField p (uPEq, uVEq) dfePoint).trans (by simp)

theorem endemicPoint_mem_siriSimplex_iff (p : SIRIParams) {uPEq : ℝ} (huP : 0 < uPEq) :
    endemicPoint p uPEq ∈ siriSimplex ↔ p.gamma ≤ p.betaHat * uPEq := by
  have hden : 0 < p.betaHat * uPEq := mul_pos p.betaHat_pos huP
  simp only [mem_siriSimplex_iff, xS_endemicPoint, xI_endemicPoint, xR_endemicPoint]
  constructor
  · rintro ⟨_, hi, _, _⟩
    have hdiv : p.gamma / (p.betaHat * uPEq) ≤ 1 := by linarith
    exact (div_le_one hden).mp hdiv
  · intro hle
    refine ⟨le_rfl, ?_, div_nonneg p.gamma_pos.le hden.le, by ring⟩
    have hdiv : p.gamma / (p.betaHat * uPEq) ≤ 1 := (div_le_one hden).mpr hle
    linarith

theorem siriField_endemicPoint_eq_zero (p : SIRIParams) {uPEq : ℝ} (huP : uPEq ≠ 0)
    (uVEq : ℝ) :
    siriField p (uPEq, uVEq) (endemicPoint p uPEq) = 0 := by
  have hbH : p.betaHat ≠ 0 := p.betaHat_pos.ne'
  have hzero : (0 : EuclideanSpace ℝ (Fin 3)) = mkState 0 0 0 := by
    ext j
    fin_cases j <;> simp [mkState]
  rw [← mkState_eta (siriField p (uPEq, uVEq) (endemicPoint p uPEq)), hzero]
  congr 1
  · exact (xS_siriField p (uPEq, uVEq) (endemicPoint p uPEq)).trans (by simp)
  · refine (xI_siriField p (uPEq, uVEq) (endemicPoint p uPEq)).trans ?_
    simp only [xS_endemicPoint, xI_endemicPoint, xR_endemicPoint]
    field_simp [hbH, huP]
    ring
  · refine (xR_siriField p (uPEq, uVEq) (endemicPoint p uPEq)).trans ?_
    simp only [xS_endemicPoint, xI_endemicPoint, xR_endemicPoint]
    field_simp [hbH, huP]
    ring

/-- Classification of all equilibria in the probability simplex `Δ²` under positive constant
controls `u_P^{eq} > 0` and `u_V^{eq} > 0` (`main.tex:181-185`): any simplex equilibrium is
either `E_{DFE}` or, when `γ < β̂ u_P^{eq}`, `E_{EE}`. -/
theorem eq_dfePoint_or_endemicPoint_of_mem_siriSimplex (p : SIRIParams)
    {uPEq uVEq : ℝ} (huP : 0 < uPEq) (huV : 0 < uVEq)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ siriSimplex)
    (heq : siriField p (uPEq, uVEq) x = 0) :
    x = dfePoint ∨ (p.gamma < p.betaHat * uPEq ∧ x = endemicPoint p uPEq) := by
  obtain ⟨hS0, hI0, hR0, hsum⟩ := hx
  have hfS : xS (siriField p (uPEq, uVEq) x) = 0 := by rw [heq]; rfl
  have hfI : xI (siriField p (uPEq, uVEq) x) = 0 := by rw [heq]; rfl
  rw [xS_siriField] at hfS
  rw [xI_siriField] at hfI
  have hS_zero : xS x = 0 := by
    have hfac : 0 < p.beta * xI x * uPEq + uVEq := by
      have : 0 ≤ p.beta * xI x * uPEq := mul_nonneg (mul_nonneg p.beta_pos.le hI0) huP.le
      linarith
    have hprod : xS x * (p.beta * xI x * uPEq + uVEq) = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_right hfac.ne'
  rw [hS_zero] at hfI hsum
  by_cases hI_zero : xI x = 0
  · left
    ext j
    fin_cases j
    · exact hS_zero
    · exact hI_zero
    · change xR x = 1; linarith
  · right
    have hI_pos : 0 < xI x := lt_of_le_of_ne hI0 (Ne.symm hI_zero)
    have hden : p.betaHat * uPEq ≠ 0 := mul_ne_zero p.betaHat_pos.ne' huP.ne'
    have hR_val : xR x = p.gamma / (p.betaHat * uPEq) := by
      have hprod : xI x * (p.betaHat * uPEq * xR x - p.gamma) = 0 := by linarith
      have hlin : p.betaHat * uPEq * xR x = p.gamma := by
        linarith [(mul_eq_zero.mp hprod).resolve_left hI_pos.ne']
      exact eq_div_of_mul_eq hden (by linarith)
    have hI_val : xI x = 1 - p.gamma / (p.betaHat * uPEq) := by linarith
    have hlt : p.gamma < p.betaHat * uPEq := by
      have hdiv : p.gamma / (p.betaHat * uPEq) < 1 := by linarith
      exact (div_lt_one (mul_pos p.betaHat_pos huP)).mp hdiv
    refine ⟨hlt, ?_⟩
    ext j
    fin_cases j
    · exact hS_zero
    · exact hI_val
    · exact hR_val

/-- Reduced 2D `(x_S, x_I)` autonomous vector field on the simplex `x_R = 1 - x_S - x_I`
with constant inputs `(uPEq, uVEq)` (`main.tex:202-203`). -/
noncomputable def siriReducedField (p : SIRIParams) (uPEq uVEq : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    ![-p.beta * y 0 * y 1 * uPEq - y 0 * uVEq,
      p.beta * y 0 * y 1 * uPEq + p.betaHat * (1 - y 0 - y 1) * y 1 * uPEq - p.gamma * y 1]

@[simp, grind =]
lemma siriReducedField_apply_zero (p : SIRIParams) (uPEq uVEq : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    siriReducedField p uPEq uVEq y 0 = -p.beta * y 0 * y 1 * uPEq - y 0 * uVEq := by
  simp [siriReducedField]

@[simp, grind =]
lemma siriReducedField_apply_one (p : SIRIParams) (uPEq uVEq : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    siriReducedField p uPEq uVEq y 1 =
      p.beta * y 0 * y 1 * uPEq + p.betaHat * (1 - y 0 - y 1) * y 1 * uPEq - p.gamma * y 1 := by
  simp [siriReducedField]

/-- Reduced 2D simplex triangle `{(x_S, x_I) ∈ ℝ² | 0 ≤ x_S ∧ 0 ≤ x_I ∧ x_S + x_I ≤ 1}`. -/
def reducedSimplex2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 ≤ 1}

/-- Endemic reduced 2D simplex `{(x_S, x_I) ∈ ℝ² | 0 ≤ x_S ∧ 0 < x_I ∧ x_S + x_I ≤ 1}`. -/
def reducedEndemicSimplex2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | 0 ≤ y 0 ∧ 0 < y 1 ∧ y 0 + y 1 ≤ 1}

/-- Reduced 2D endemic equilibrium `(0, 1 - γ / (β̂ u_P^{eq}))`. -/
noncomputable def reducedEndemicPoint2D (p : SIRIParams) (uPEq : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1 - p.gamma / (p.betaHat * uPEq)]

@[simp, grind =]
lemma reducedEndemicPoint2D_apply_zero (p : SIRIParams) (uPEq : ℝ) :
    reducedEndemicPoint2D p uPEq 0 = 0 := by
  simp [reducedEndemicPoint2D]

@[simp, grind =]
lemma reducedEndemicPoint2D_apply_one (p : SIRIParams) (uPEq : ℝ) :
    reducedEndemicPoint2D p uPEq 1 = 1 - p.gamma / (p.betaHat * uPEq) := by
  simp [reducedEndemicPoint2D]

/-- Jacobian matrix `J(x_S, x_I, u_P, u_V)` of the reduced 2D `(x_S, x_I)` SIRI dynamics
(`main.tex:207-211`). -/
def siriReducedJacobian (p : SIRIParams) (xSVal xIVal uPEq uVEq : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![-p.beta * xIVal * uPEq - uVEq, -p.beta * xSVal * uPEq;
     (p.beta - p.betaHat) * xIVal * uPEq,
     p.beta * xSVal * uPEq + p.betaHat * (1 - xSVal - 2 * xIVal) * uPEq - p.gamma]

/-- Jacobian matrix at `E_{DFE}` (`main.tex:214-217`):
`J(E_{DFE}) = diag(-u_V^{eq}, β̂ u_P^{eq} - γ)`. -/
theorem siriReducedJacobian_dfe (p : SIRIParams) (uPEq uVEq : ℝ) :
    siriReducedJacobian p 0 0 uPEq uVEq =
      !![-uVEq, 0; 0, p.betaHat * uPEq - p.gamma] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [siriReducedJacobian]

/-- Jacobian matrix at `E_{EE}` (`main.tex:223-226`). -/
theorem siriReducedJacobian_ee (p : SIRIParams) {uPEq : ℝ} (huP : uPEq ≠ 0) (uVEq : ℝ) :
    siriReducedJacobian p 0 (1 - p.gamma / (p.betaHat * uPEq)) uPEq uVEq =
      !![-p.beta * (1 - p.gamma / (p.betaHat * uPEq)) * uPEq - uVEq, 0;
         (p.beta - p.betaHat) * (1 - p.gamma / (p.betaHat * uPEq)) * uPEq,
         -p.betaHat * uPEq + p.gamma] := by
  have hbH : p.betaHat ≠ 0 := p.betaHat_pos.ne'
  ext i j
  fin_cases i <;> fin_cases j <;> simp [siriReducedJacobian]
  field_simp [hbH, huP]
  ring

/-- **Proposition 1(i) (`\label{prop:eq_pts}`, `main.tex:192`) — spectral criterion**:
when `u_V^{eq} > 0` and `γ > β̂ u_P^{eq}`, all complex eigenvalues of `J(E_{DFE})` have
strictly negative real part. -/
theorem prop_eq_pts_dfe_eigenvalues (p : SIRIParams) {uPEq uVEq : ℝ}
    (huV : 0 < uVEq) (hstab : p.betaHat * uPEq < p.gamma) :
    ∀ μ : ℂ,
      ((siriReducedJacobian p 0 0 uPEq uVEq).map Complex.ofReal).charpoly.eval μ = 0 →
        μ.re < 0 := by
  rw [ODE.forall_re_neg_of_charpoly_finTwo_iff, siriReducedJacobian_dfe]
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  constructor
  · linarith
  · nlinarith

/-- **Proposition 1(ii) (`\label{prop:eq_pts}`, `main.tex:193`) — spectral criterion**:
when `u_V^{eq} > 0`, `u_P^{eq} > 0`, and `γ < β̂ u_P^{eq}`, all complex eigenvalues of
`J(E_{EE})` have strictly negative real part. -/
theorem prop_eq_pts_ee_eigenvalues (p : SIRIParams) {uPEq uVEq : ℝ}
    (huP : 0 < uPEq) (huV : 0 < uVEq) (hend : p.gamma < p.betaHat * uPEq) :
    ∀ μ : ℂ,
      ((siriReducedJacobian p 0 (1 - p.gamma / (p.betaHat * uPEq)) uPEq uVEq).map
        Complex.ofReal).charpoly.eval μ = 0 → μ.re < 0 := by
  rw [ODE.forall_re_neg_of_charpoly_finTwo_iff, siriReducedJacobian_ee p huP.ne']
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have hden : 0 < p.betaHat * uPEq := mul_pos p.betaHat_pos huP
  have hI_pos : 0 < 1 - p.gamma / (p.betaHat * uPEq) := by
    have : p.gamma / (p.betaHat * uPEq) < 1 := (div_lt_one hden).mpr hend
    linarith
  have h1 : 0 < p.beta * (1 - p.gamma / (p.betaHat * uPEq)) * uPEq + uVEq := by
    have : 0 < p.beta * (1 - p.gamma / (p.betaHat * uPEq)) * uPEq :=
      mul_pos (mul_pos p.beta_pos hI_pos) huP
    linarith
  have h2 : 0 < p.betaHat * uPEq - p.gamma := by linarith
  constructor
  · linarith
  · nlinarith

private lemma norm_finTwo_le_add (y : EuclideanSpace ℝ (Fin 2)) :
    ‖y‖ ≤ |y 0| + |y 1| := by
  have hnorm : ‖y‖ = Real.sqrt ((y 0) ^ 2 + (y 1) ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  have hsq : (y 0) ^ 2 + (y 1) ^ 2 ≤ (|y 0| + |y 1|) ^ 2 := by
    nlinarith [sq_abs (y 0), sq_abs (y 1), abs_nonneg (y 0), abs_nonneg (y 1)]
  calc
    Real.sqrt ((y 0) ^ 2 + (y 1) ^ 2) ≤ Real.sqrt ((|y 0| + |y 1|) ^ 2) :=
      Real.sqrt_le_sqrt hsq
    _ = |y 0| + |y 1| := Real.sqrt_sq (by positivity)

private lemma coord_abs_le_norm_finTwo (y : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    |y j| ≤ ‖y‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y j

private lemma siriReduced_y0_decay {p : SIRIParams} {uPEq uVEq : ℝ}
    (huP : 0 < uPEq) {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hsol : ODE.IsGlobalForwardODESol (siriReducedField p uPEq uVEq) reducedSimplex2D (y 0) y)
    (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ y t 0 ∧ y t 0 ≤ y 0 0 * Real.exp (-uVEq * t) := by
  have h_deriv : ∀ s ≥ 0, HasDerivWithinAt (fun r ↦ y r 0)
      (-(uVEq + p.beta * uPEq * y s 1) * y s 0) (Ici 0) s := by
    intro s hs
    have hd : HasDerivWithinAt y (siriReducedField p uPEq uVEq (y s)) (Ici 0) s :=
      hsol.2.2 s hs
    have hproj : HasDerivWithinAt (fun r ↦ y r 0)
        (siriReducedField p uPEq uVEq (y s) 0) (Ici 0) s :=
      (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivWithinAt s hd
    convert hproj using 1
    rw [siriReducedField_apply_zero]
    ring
  have h_nonneg : ∀ s ≥ 0, 0 ≤ y s 0 := fun s hs ↦ (hsol.2.1 s hs).1
  have h_le : ∀ s ≥ 0, -(uVEq + p.beta * uPEq * y s 1) * y s 0 ≤ (-uVEq) * y s 0 := by
    intro s hs
    have hI_nn : 0 ≤ y s 1 := (hsol.2.1 s hs).2.1
    have hprod_nn : 0 ≤ p.beta * uPEq * y s 1 * y s 0 :=
      mul_nonneg (mul_nonneg (mul_nonneg p.beta_pos.le huP.le) hI_nn) (h_nonneg s hs)
    linarith
  exact ⟨h_nonneg t ht, by
    simpa only [sub_zero] using
      ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
        (fun s hs ↦ (h_deriv s hs).continuousWithinAt)
        (fun s hs ↦ (h_deriv s hs).mono (Ici_subset_Ici.mpr hs))
        (fun s hs ↦ by simpa [neg_mul] using h_le s hs) ht⟩

/-- **Proposition 1(i) (`\label{prop:eq_pts}`, `main.tex:192`) — nonlinear asymptotic stability**:
for constant controls `u_P^{eq} > 0`, `u_V^{eq} > 0` with `γ > β̂ u_P^{eq}`, the disease-free
equilibrium `E_{DFE}` (`(0, 0)` in reduced `(x_S, x_I)` coordinates) is locally asymptotically
stable on the invariant simplex. -/
theorem prop_eq_pts_dfe_asympStable (p : SIRIParams) {uPEq uVEq : ℝ}
    (huP : 0 < uPEq) (huV : 0 < uVEq) (hstab : p.betaHat * uPEq < p.gamma) :
    ODE.IsAsympStableOn (siriReducedField p uPEq uVEq) reducedSimplex2D 0 := by
  let d : ℝ := p.gamma - p.betaHat * uPEq
  have hd : 0 < d := by dsimp [d]; linarith
  have hb_pos : 0 < p.beta * uPEq + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg p.beta_pos.le huP.le) zero_lt_one
  have h_decay_I : ∀ (y : ℝ → EuclideanSpace ℝ (Fin 2)),
      ODE.IsGlobalForwardODESol (siriReducedField p uPEq uVEq) reducedSimplex2D (y 0) y →
      y 0 0 * (p.beta * uPEq) ≤ d / 2 →
      ∀ t ≥ 0, 0 ≤ y t 1 ∧ y t 1 ≤ y 0 1 * Real.exp (-(d / 2) * t) := by
    intro y hsol hsmall t ht
    have hI_deriv : ∀ s ≥ 0, HasDerivWithinAt (fun r ↦ y r 1)
        (siriReducedField p uPEq uVEq (y s) 1) (Ici 0) s := by
      intro s hs
      exact (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.comp_hasDerivWithinAt s
        (hsol.2.2 s hs)
    have h_ineq : ∀ s ≥ 0, siriReducedField p uPEq uVEq (y s) 1 ≤ -(d / 2) * y s 1 := by
      intro s hs
      have hmem := hsol.2.1 s hs
      obtain ⟨hS_nn, hS_le⟩ := siriReduced_y0_decay huP hsol s hs
      have hexp_le : Real.exp (-uVEq * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hS_bound : y s 0 * (p.beta * uPEq) ≤ d / 2 := by
        have hb0 : 0 ≤ p.beta * uPEq := mul_nonneg p.beta_pos.le huP.le
        calc
          y s 0 * (p.beta * uPEq) ≤ (y 0 0 * Real.exp (-uVEq * s)) * (p.beta * uPEq) :=
            mul_le_mul_of_nonneg_right hS_le hb0
          _ = (y 0 0 * (p.beta * uPEq)) * Real.exp (-uVEq * s) := by ring
          _ ≤ (d / 2) * 1 := mul_le_mul hsmall hexp_le (Real.exp_pos _).le (by linarith)
          _ = d / 2 := mul_one _
      rw [siriReducedField_apply_one]
      have h1 : p.beta * y s 0 * y s 1 * uPEq = (y s 0 * (p.beta * uPEq)) * y s 1 := by ring
      have h2 : p.betaHat * (1 - y s 0 - y s 1) * y s 1 * uPEq ≤ p.betaHat * uPEq * y s 1 := by
        have hfac : 1 - y s 0 - y s 1 ≤ 1 := by linarith [hmem.1, hmem.2.1]
        have hpos : 0 ≤ p.betaHat * uPEq * y s 1 :=
          mul_nonneg (mul_nonneg p.betaHat_pos.le huP.le) hmem.2.1
        nlinarith
      have h3 : (y s 0 * (p.beta * uPEq)) * y s 1 ≤ (d / 2) * y s 1 :=
        mul_le_mul_of_nonneg_right hS_bound hmem.2.1
      dsimp [d] at h3 ⊢
      linarith
    exact ⟨(hsol.2.1 t ht).2.1, by
      simpa only [sub_zero] using
        ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
          (fun s hs ↦ (hI_deriv s hs).continuousWithinAt)
          (fun s hs ↦ (hI_deriv s hs).mono (Ici_subset_Ici.mpr hs))
          h_ineq ht⟩
  have hδ₀_pos : 0 < (d / 2) / (p.beta * uPEq + 1) := div_pos (half_pos hd) hb_pos
  rw [ODE.isAsympStableOn_iff]
  refine ⟨?_, ⟨(d / 2) / (p.beta * uPEq + 1), hδ₀_pos, ?_⟩⟩
  · rw [ODE.isLyapunovStableOn_iff]
    intro ε hε
    let δ : ℝ := min (ε / 2) ((d / 2) / (p.beta * uPEq + 1))
    refine ⟨δ, lt_min (half_pos hε) hδ₀_pos, ?_⟩
    intro y₀ hy₀ hdist y hsol t ht
    rw [← hsol.1] at hy₀ hdist
    have hsol' :
        ODE.IsGlobalForwardODESol (siriReducedField p uPEq uVEq) reducedSimplex2D (y 0) y :=
      ⟨rfl, hsol.2.1, hsol.2.2⟩
    have hy0_norm : ‖y 0‖ < δ := by simpa [dist_zero_right] using hdist
    have hy0_0_lt : y 0 0 < δ := by
      calc
        y 0 0 ≤ |y 0 0| := le_abs_self _
        _ ≤ ‖y 0‖ := coord_abs_le_norm_finTwo (y 0) 0
        _ < δ := hy0_norm
    have hy0_1_lt : y 0 1 < δ := by
      calc
        y 0 1 ≤ |y 0 1| := le_abs_self _
        _ ≤ ‖y 0‖ := coord_abs_le_norm_finTwo (y 0) 1
        _ < δ := hy0_norm
    have hsmall : y 0 0 * (p.beta * uPEq) ≤ d / 2 := by
      have h1 : y 0 0 ≤ (d / 2) / (p.beta * uPEq + 1) :=
        hy0_0_lt.le.trans (min_le_right _ _)
      have h2 : y 0 0 * (p.beta * uPEq + 1) ≤ d / 2 := (le_div_iff₀ hb_pos).mp h1
      nlinarith [hy₀.1]
    obtain ⟨hS_nn, hS_le⟩ := siriReduced_y0_decay huP hsol' t ht
    obtain ⟨hI_nn, hI_le⟩ := h_decay_I y hsol' hsmall t ht
    have hexp1 : Real.exp (-uVEq * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hexp2 : Real.exp (-(d / 2) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    rw [dist_zero_right]
    calc
      ‖y t‖ ≤ |y t 0| + |y t 1| := norm_finTwo_le_add (y t)
      _ = y t 0 + y t 1 := by rw [abs_of_nonneg hS_nn, abs_of_nonneg hI_nn]
      _ ≤ y 0 0 * Real.exp (-uVEq * t) + y 0 1 * Real.exp (-(d / 2) * t) := add_le_add hS_le hI_le
      _ ≤ y 0 0 * 1 + y 0 1 * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hexp1 hy₀.1) (mul_le_mul_of_nonneg_left hexp2 hy₀.2.1)
      _ < δ + δ := by linarith
      _ ≤ ε / 2 + ε / 2 := add_le_add (min_le_left _ _) (min_le_left _ _)
      _ = ε := add_halves ε
  · intro y₀ hy₀ hdist y hsol
    rw [← hsol.1] at hy₀ hdist
    have hsol' :
        ODE.IsGlobalForwardODESol (siriReducedField p uPEq uVEq) reducedSimplex2D (y 0) y :=
      ⟨rfl, hsol.2.1, hsol.2.2⟩
    have hy0_norm : ‖y 0‖ < (d / 2) / (p.beta * uPEq + 1) := by
      simpa [dist_zero_right] using hdist
    have hy0_0_lt : y 0 0 < (d / 2) / (p.beta * uPEq + 1) :=
      (le_abs_self _).trans_lt ((coord_abs_le_norm_finTwo (y 0) 0).trans_lt hy0_norm)
    have hsmall : y 0 0 * (p.beta * uPEq) ≤ d / 2 := by
      have h2 : y 0 0 * (p.beta * uPEq + 1) ≤ d / 2 :=
        (le_div_iff₀ hb_pos).mp hy0_0_lt.le
      nlinarith [hy₀.1]
    have h0_tend : Tendsto (fun t ↦ y t 0) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) atTop (𝓝 0)) ?_
        (eventually_ge_atTop 0 |>.mono fun t ht ↦ (siriReduced_y0_decay huP hsol' t ht).1)
        (eventually_ge_atTop 0 |>.mono fun t ht ↦ (siriReduced_y0_decay huP hsol' t ht).2)
      have hlin : Tendsto (fun t ↦ -uVEq * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr huV) tendsto_id
      simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlin)
    have h1_tend : Tendsto (fun t ↦ y t 1) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) atTop (𝓝 0)) ?_
        (eventually_ge_atTop 0 |>.mono fun t ht ↦ (h_decay_I y hsol' hsmall t ht).1)
        (eventually_ge_atTop 0 |>.mono fun t ht ↦ (h_decay_I y hsol' hsmall t ht).2)
      have hlin : Tendsto (fun t ↦ -(d / 2) * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (half_pos hd)) tendsto_id
      simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlin)
    rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) atTop (𝓝 0))
      (by simpa using h0_tend.abs.add h1_tend.abs)
      (Eventually.of_forall fun _ ↦ dist_nonneg)
      (Eventually.of_forall fun t ↦ by simpa [dist_zero_right] using norm_finTwo_le_add (y t))

private lemma tendsto_zero_of_siriReducedEndemic_y0 {p : SIRIParams} {uPEq uVEq : ℝ}
    (huP : 0 < uPEq) (huV : 0 < uVEq) {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hsol : ODE.IsGlobalForwardODESol (siriReducedField p uPEq uVEq)
      reducedEndemicSimplex2D (y 0) y) :
    Tendsto (fun t ↦ y t 0) atTop (𝓝 0) := by
  have hsol_simp :
      ODE.IsGlobalForwardODESol (siriReducedField p uPEq uVEq) reducedSimplex2D (y 0) y :=
    ⟨hsol.1, fun t ht ↦ ⟨(hsol.2.1 t ht).1, (hsol.2.1 t ht).2.1.le, (hsol.2.1 t ht).2.2⟩, hsol.2.2⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) atTop (𝓝 0)) ?_
    (eventually_ge_atTop 0 |>.mono fun t ht ↦ (siriReduced_y0_decay huP hsol_simp t ht).1)
    (eventually_ge_atTop 0 |>.mono fun t ht ↦ (siriReduced_y0_decay huP hsol_simp t ht).2)
  have hlin : Tendsto (fun t ↦ -uVEq * t) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr huV) tendsto_id
  simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlin)

private lemma hasDerivWithinAt_siriReduced_bernoulli {p : SIRIParams} {uPEq uVEq : ℝ}
    (huP : uPEq ≠ 0) {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hsol : ODE.IsGlobalForwardODESol (siriReducedField p uPEq uVEq)
      reducedEndemicSimplex2D (y 0) y)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ y s 1)
      ((p.betaHat * uPEq) * y t 1 *
        ((1 - p.gamma / (p.betaHat * uPEq)) - y t 1 - (1 - p.beta / p.betaHat) * y t 0))
      (Ici 0) t := by
  have hd : HasDerivWithinAt y (siriReducedField p uPEq uVEq (y t)) (Ici 0) t := hsol.2.2 t ht
  have hproj : HasDerivWithinAt (fun s ↦ y s 1) (siriReducedField p uPEq uVEq (y t) 1) (Ici 0) t :=
    (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.comp_hasDerivWithinAt t hd
  convert hproj using 1
  rw [siriReducedField_apply_one]
  have hbH : p.betaHat ≠ 0 := p.betaHat_pos.ne'
  field_simp [hbH, huP]
  ring

private lemma barrier_le_of_neg_deriv_on_boundary {f f' : ℝ → ℝ} {B T : ℝ}
    (h0 : f 0 < B)
    (hf : ∀ s ∈ Icc 0 T, HasDerivWithinAt f (f' s) (Ici 0) s)
    (hneg : ∀ s ∈ Ioc 0 T, f s = B → f' s < 0) :
    ∀ t ∈ Icc 0 T, f t ≤ B := by
  by_contra hnot
  push Not at hnot
  obtain ⟨t₀, ht₀, hgt⟩ := hnot
  have hcont : ContinuousOn f (Icc 0 T) :=
    fun s hs ↦ (hf s hs).continuousWithinAt.mono Icc_subset_Ici_self
  let S : Set ℝ := Icc 0 T ∩ f ⁻¹' Ici B
  have hS_closed : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_ne : S.Nonempty := ⟨t₀, ht₀, hgt.le⟩
  obtain ⟨t₁, ht₁, hmin⟩ :=
    (isCompact_Icc.of_isClosed_subset hS_closed Set.inter_subset_left).exists_isMinOn
      hS_ne continuousOn_id
  have ht₁_ne0 : t₁ ≠ 0 := by
    intro h_eq
    have : B ≤ f 0 := h_eq ▸ ht₁.2
    linarith
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁.1.1 (Ne.symm ht₁_ne0)
  have h_before : ∀ s ∈ Ico 0 t₁, f s < B := by
    intro s hs
    by_contra hge
    push Not at hge
    have hsS : s ∈ S := ⟨⟨hs.1, hs.2.le.trans ht₁.1.2⟩, hge⟩
    have : t₁ ≤ s := hmin hsS
    linarith [hs.2]
  have hf_eq_B : f t₁ = B := by
    refine le_antisymm ?_ ht₁.2
    have hev : ∀ᶠ s in 𝓝[<] t₁, s ∈ Icc 0 T ∧ f s ≤ B := by
      filter_upwards [Ioo_mem_nhdsLT ht₁_pos] with s hs
      exact ⟨⟨hs.1.le, hs.2.le.trans ht₁.1.2⟩, (h_before s ⟨hs.1.le, hs.2⟩).le⟩
    have hmap : Tendsto id (𝓝[<] t₁) (𝓝[Icc 0 T] t₁) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_id.mono_left nhdsWithin_le_nhds) (hev.mono fun _ h ↦ h.1)
    exact le_of_tendsto ((hcont t₁ ht₁.1).tendsto.comp hmap) (hev.mono fun _ h ↦ h.2)
  have hf'_neg : f' t₁ < 0 := hneg t₁ ⟨ht₁_pos, ht₁.1.2⟩ hf_eq_B
  have hd_t₁ : HasDerivWithinAt f (f' t₁) (Ioo 0 t₁) t₁ :=
    (hf t₁ ht₁.1).mono fun s hs ↦ hs.1.le
  have hsl : Tendsto (slope f t₁) (𝓝[<] t₁) (𝓝 (f' t₁)) := by
    have heq_nhds : 𝓝[Ioo 0 t₁] t₁ = 𝓝[<] t₁ :=
      le_antisymm (nhdsWithin_mono t₁ Set.Ioo_subset_Iio_self)
        (le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr (Ioo_mem_nhdsLT ht₁_pos)))
    rw [← heq_nhds]
    have hdiff_eq : (Ioo 0 t₁) \ {t₁} = Ioo 0 t₁ := by
      ext s
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, and_iff_left_iff_imp]
      intro hs h_eq
      subst h_eq
      exact lt_irrefl _ hs.2
    have hsl0 := hasDerivWithinAt_iff_tendsto_slope.mp hd_t₁
    rwa [hdiff_eq] at hsl0
  obtain ⟨s, hsl_neg, hs_Ioo⟩ :=
    ((hsl.eventually (gt_mem_nhds hf'_neg)).and (Ioo_mem_nhdsLT ht₁_pos)).exists
  rw [slope_def_field] at hsl_neg
  have hsub_neg : s - t₁ < 0 := sub_neg.mpr hs_Ioo.2
  have hnum_pos : 0 < f s - f t₁ := by
    by_contra hle
    push Not at hle
    have : 0 ≤ (f s - f t₁) / (s - t₁) := div_nonneg_of_nonpos hle hsub_neg.le
    linarith
  have : f s < B := h_before s ⟨hs_Ioo.1.le, hs_Ioo.2⟩
  linarith

/-- **Proposition 1(ii) (`\label{prop:eq_pts}`, `main.tex:193`) — nonlinear asymptotic stability**:
for constant controls `u_P^{eq} > 0`, `u_V^{eq} > 0` with `γ < β̂ u_P^{eq}`, the endemic
equilibrium `E_{EE}` (`(0, 1 - γ / (β̂ u_P^{eq}))` in reduced `(x_S, x_I)` coordinates) is
locally asymptotically stable on the endemic simplex (`x_I > 0`). -/
theorem prop_eq_pts_ee_asympStable (p : SIRIParams) {uPEq uVEq : ℝ}
    (huP : 0 < uPEq) (huV : 0 < uVEq) (hend : p.gamma < p.betaHat * uPEq) :
    ODE.IsAsympStableOn (siriReducedField p uPEq uVEq) reducedEndemicSimplex2D
      (reducedEndemicPoint2D p uPEq) := by
  let k : ℝ := p.betaHat * uPEq
  let iStar : ℝ := 1 - p.gamma / k
  let yStar : EuclideanSpace ℝ (Fin 2) := reducedEndemicPoint2D p uPEq
  have hk : 0 < k := mul_pos p.betaHat_pos huP
  have hiStar : 0 < iStar := by
    dsimp [iStar]
    have : p.gamma / k < 1 := (div_lt_one hk).mpr hend
    linarith
  have hyStar0 : yStar 0 = 0 := reducedEndemicPoint2D_apply_zero p uPEq
  have hyStar1 : yStar 1 = iStar := reducedEndemicPoint2D_apply_one p uPEq
  have h_attract : ∀ (y : ℝ → EuclideanSpace ℝ (Fin 2)),
      ODE.IsGlobalForwardODESol (siriReducedField p uPEq uVEq) reducedEndemicSimplex2D (y 0) y →
      Tendsto y atTop (𝓝 yStar) := by
    intro y hsol
    have h0_tend : Tendsto (fun t ↦ y t 0) atTop (𝓝 0) :=
      tendsto_zero_of_siriReducedEndemic_y0 huP huV hsol
    have hc_cont : ContinuousOn (fun t ↦ (1 - p.beta / p.betaHat) * y t 0) (Ici 0) := by
      refine continuousOn_const.mul ?_
      intro t ht
      exact ((PiLp.proj (𝕜 := ℝ) (p := 2) (fun _ : Fin 2 ↦ ℝ) 0).continuous.continuousWithinAt.comp
        (hsol.2.2 t ht).continuousWithinAt (mapsTo_univ _ _))
    have hc_tend : Tendsto (fun t ↦ (1 - p.beta / p.betaHat) * y t 0) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul h0_tend
    have h1_tend : Tendsto (fun t ↦ y t 1) atTop (𝓝 iStar) :=
      ODE.tendsto_equilibrium_of_coupled_bernoulli_ode hk hiStar hc_cont hc_tend
        (fun t ht ↦ (hsol.2.1 t ht).2.1)
        (fun t ht ↦ hasDerivWithinAt_siriReduced_bernoulli huP.ne' hsol ht)
    have h1_sub : Tendsto (fun t ↦ |y t 1 - iStar|) atTop (𝓝 0) := by
      simpa using (h1_tend.sub
        (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ iStar) atTop (𝓝 iStar))).abs
    rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) atTop (𝓝 0))
      (by simpa using h0_tend.abs.add h1_sub)
      (Eventually.of_forall fun _ ↦ dist_nonneg)
      (Eventually.of_forall fun t ↦ by
        rw [dist_eq_norm]
        calc
          ‖y t - yStar‖ ≤ |(y t - yStar) 0| + |(y t - yStar) 1| := norm_finTwo_le_add _
          _ = |y t 0| + |y t 1 - iStar| := by simp [hyStar0, hyStar1])
  rw [ODE.isAsympStableOn_iff]
  refine ⟨?_, ⟨1, zero_lt_one, fun y₀ _ _ y hsol ↦ by
    have hsol' : ODE.IsGlobalForwardODESol (siriReducedField p uPEq uVEq)
        reducedEndemicSimplex2D (y 0) y := ⟨rfl, hsol.2.1, hsol.2.2⟩
    exact h_attract y hsol'⟩⟩
  rw [ODE.isLyapunovStableOn_iff]
  intro ε hε
  let M : ℝ := |1 - p.beta / p.betaHat| + 1
  have hM : 0 < M := by positivity
  let η : ℝ := min (ε / 2) (iStar / 2)
  have hη : 0 < η := lt_min (half_pos hε) (half_pos hiStar)
  let δ : ℝ := min (η / 2) ((η / 2) / M)
  refine ⟨δ, lt_min (half_pos hη) (div_pos (half_pos hη) hM), ?_⟩
  intro y₀ hy₀ hdist y hsol t ht
  rw [← hsol.1] at hy₀ hdist
  have hsol_simp :
      ODE.IsGlobalForwardODESol (siriReducedField p uPEq uVEq) reducedSimplex2D (y 0) y :=
    ⟨rfl, fun s hs ↦ ⟨(hsol.2.1 s hs).1, (hsol.2.1 s hs).2.1.le, (hsol.2.1 s hs).2.2⟩, hsol.2.2⟩
  have hy0_0_lt : y 0 0 < δ := by
    have : |(y 0 - yStar) 0| ≤ ‖y 0 - yStar‖ := coord_abs_le_norm_finTwo (y 0 - yStar) 0
    have h0 : |y 0 0| < δ := by simpa [hyStar0, dist_eq_norm] using this.trans_lt hdist
    exact (le_abs_self _).trans_lt h0
  have hy0_1_lt : |y 0 1 - iStar| < δ := by
    have : |(y 0 - yStar) 1| ≤ ‖y 0 - yStar‖ := coord_abs_le_norm_finTwo (y 0 - yStar) 1
    simpa [hyStar1, dist_eq_norm] using this.trans_lt hdist
  have hc_bnd : ∀ s ≥ 0, |(1 - p.beta / p.betaHat) * y s 0| ≤ η / 2 := by
    intro s hs
    obtain ⟨hS_nn, hS_le⟩ := siriReduced_y0_decay huP hsol_simp s hs
    have hexp_le : Real.exp (-uVEq * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hy_s_le : y s 0 ≤ (η / 2) / M := by
      calc
        y s 0 ≤ y 0 0 * Real.exp (-uVEq * s) := hS_le
        _ ≤ y 0 0 * 1 := mul_le_mul_of_nonneg_left hexp_le hy₀.1
        _ ≤ δ := by linarith
        _ ≤ (η / 2) / M := min_le_right _ _
    have hyM : M * y s 0 ≤ η / 2 := (le_div_iff₀' hM).mp hy_s_le
    rw [abs_mul, abs_of_nonneg hS_nn]
    have hcoeff : |1 - p.beta / p.betaHat| ≤ M := by dsimp [M]; linarith
    nlinarith
  have h1_stay : |y t 1 - iStar| ≤ η := by
    have h0_lt_η : |y 0 1 - iStar| < η :=
      hy0_1_lt.trans_le ((min_le_left _ _).trans (half_le_self hη.le))
    have h0_lt_abs_η : |y 0 1 - iStar| < |η| := by
      simpa only [abs_of_pos hη] using h0_lt_η
    have hsq_le : (y t 1 - iStar) ^ 2 ≤ η ^ 2 := by
      refine barrier_le_of_neg_deriv_on_boundary
        (f := fun s ↦ (y s 1 - iStar) ^ 2)
        (f' := fun s ↦ 2 * (y s 1 - iStar) *
          (k * y s 1 * (iStar - y s 1 - (1 - p.beta / p.betaHat) * y s 0)))
        (B := η ^ 2) (T := t) (sq_lt_sq.mpr h0_lt_abs_η)
        (fun s hs ↦ ?_) (fun s hs hsq ↦ ?_) t (right_mem_Icc.mpr ht)
      · have hd1 := hasDerivWithinAt_siriReduced_bernoulli huP.ne' ⟨rfl, hsol.2.1, hsol.2.2⟩ hs.1
        dsimp only [iStar, k]
        simpa [two_mul, Pi.pow_def] using
          (hd1.sub_const (1 - p.gamma / (p.betaHat * uPEq))).pow 2
      · have habs : |y s 1 - iStar| = η := by
          have : |y s 1 - iStar| ^ 2 = η ^ 2 := by simpa [sq_abs] using hsq
          nlinarith [abs_nonneg (y s 1 - iStar)]
        have hy1_pos : 0 < y s 1 := (hsol.2.1 s hs.1.le).2.1
        have hcs : |(1 - p.beta / p.betaHat) * y s 0| ≤ η / 2 := hc_bnd s hs.1.le
        have hprod : 0 < (y s 1 - iStar) ^ 2 +
            (y s 1 - iStar) * ((1 - p.beta / p.betaHat) * y s 0) := by
          have h1 : -(η * (η / 2)) ≤ (y s 1 - iStar) * ((1 - p.beta / p.betaHat) * y s 0) := by
            have := neg_abs_le ((y s 1 - iStar) * ((1 - p.beta / p.betaHat) * y s 0))
            rw [abs_mul, habs] at this
            nlinarith
          nlinarith
        have hpos : 0 < 2 * k * y s 1 *
            ((y s 1 - iStar) ^ 2 + (y s 1 - iStar) * ((1 - p.beta / p.betaHat) * y s 0)) := by
          positivity
        have h_eq : 2 * (y s 1 - iStar) *
            (k * y s 1 * (iStar - y s 1 - (1 - p.beta / p.betaHat) * y s 0)) =
            -(2 * k * y s 1 *
              ((y s 1 - iStar) ^ 2 +
                (y s 1 - iStar) * ((1 - p.beta / p.betaHat) * y s 0))) := by ring
        linarith
    have : |y t 1 - iStar| ^ 2 ≤ η ^ 2 := by simpa [sq_abs] using hsq_le
    nlinarith [abs_nonneg (y t 1 - iStar)]
  obtain ⟨hS_nn, hS_le⟩ := siriReduced_y0_decay huP hsol_simp t ht
  have hexp_le : Real.exp (-uVEq * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hS_lt : y t 0 < η := by
    calc
      y t 0 ≤ y 0 0 * Real.exp (-uVEq * t) := hS_le
      _ ≤ y 0 0 * 1 := mul_le_mul_of_nonneg_left hexp_le hy₀.1
      _ < δ := by linarith
      _ ≤ η / 2 := min_le_left _ _
      _ < η := half_lt_self hη
  rw [dist_eq_norm]
  calc
    ‖y t - yStar‖ ≤ |(y t - yStar) 0| + |(y t - yStar) 1| := norm_finTwo_le_add _
    _ = y t 0 + |y t 1 - iStar| := by simp [hyStar0, hyStar1, abs_of_nonneg hS_nn]
    _ < η + η := by linarith
    _ ≤ ε / 2 + ε / 2 := add_le_add (min_le_left _ _) (min_le_left _ _)
    _ = ε := add_halves ε

end

end Papers.arxiv_2504_08191
