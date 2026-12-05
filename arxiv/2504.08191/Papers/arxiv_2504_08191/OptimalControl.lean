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

public import Papers.arxiv_2504_08191.Model
public import PaperLib.Optimization.Control.TrajectoryCompactness
public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bolza–Mayer Optimal Control Formulation, Existence, and Pontryagin Maximum Principle

Formalizes Section 3 of Urmee Maitra, Ashish R. Hota, Rohit Gupta, and
Alfred O. Hero, *Optimal protection and vaccination against epidemics with reinfection risk*
(`arXiv:2504.08191`):

1. **Bolza running cost & Mayer reduction (`\eqref{eq:ocp_original}`–`\eqref{eq:matrix2}`)**:
   the linear running cost `siriRunningCost` and finite-horizon objective `siriBolzaObjective`,
   the reduced 3-state Mayer formulation `z = (x_C, x_S, x_R)` with vector fields `mayerDrift`,
   `mayerProtField`, `mayerVaccField`, `mayerField`, compact convex velocity sets, and the
   trajectory equivalence `bolza_mayer_equivalence`.
2. **Filippov reachable-set compactness & existence of optimal controls**:
   compactness of the Mayer reachable set `mayer_reachableSet_isCompact` via
   `Dynamics.exists_subseq_tendstoUniformlyOn_controlAffine` and existence of an optimal
   admissible control `exists_optimal_mayer_control`.
3. **Pontryagin Maximum Principle & bang-bang optimality
   (`\eqref{eq:H_full}`–`\eqref{eq:uv_phi_v}`)**:
   the Hamiltonian `mayerHamiltonian`, costate dynamics `mayerCostateField`, terminal
   transversality `mayerTerminalCostate`, constancy `costate_lamC_eq_one`, switching functions
   `mayerSwitchingProt` and `mayerSwitchingVacc`, bang-bang control characterization, and
   extremal/singular predicates `IsPMPExtremal` and `IsSingularOn`.

## Main declarations

* `Papers.arxiv_2504_08191.siriRunningCost`, `Papers.arxiv_2504_08191.siriBolzaObjective`
* `Papers.arxiv_2504_08191.mayerDrift`, `Papers.arxiv_2504_08191.mayerProtField`,
  `Papers.arxiv_2504_08191.mayerVaccField`, `Papers.arxiv_2504_08191.mayerField`
* `Papers.arxiv_2504_08191.bolza_mayer_equivalence`
* `Papers.arxiv_2504_08191.mayer_reachableSet_isCompact`,
  `Papers.arxiv_2504_08191.exists_optimal_mayer_control`
* `Papers.arxiv_2504_08191.mayerHamiltonian`, `Papers.arxiv_2504_08191.mayerCostateField`,
  `Papers.arxiv_2504_08191.costate_lamC_eq_one`,
  `Papers.arxiv_2504_08191.mayerSwitchingProt`,
  `Papers.arxiv_2504_08191.mayerSwitchingVacc`
* `Papers.arxiv_2504_08191.hamiltonian_min_uP_pos`,
  `Papers.arxiv_2504_08191.hamiltonian_min_uP_neg`,
  `Papers.arxiv_2504_08191.hamiltonian_min_uV_neg`,
  `Papers.arxiv_2504_08191.hamiltonian_min_uV_pos`
* `Papers.arxiv_2504_08191.IsPMPExtremal`, `Papers.arxiv_2504_08191.IsSingularOn`

## Source correspondence

- `main.tex` (`arXiv:2504.08191`):
  - Eq. `\eqref{eq:ocp_original}` (`main.tex:309-321`): `siriRunningCost`, `siriBolzaObjective`,
    `siriBolzaObjective_eq_bolzaCost`.
  - Eqs. `\eqref{eq:xc}`, `\eqref{eq:ocp}`, `\eqref{eq:matrix2}` (`main.tex:326-361`):
    `mayerDrift`, `mayerProtField`, `mayerVaccField`, `mayerField`, `bolza_mayer_equivalence`.
  - Theorem 3.1 (`\label{Filippov}`, `main.tex:369-380`) & Theorem 3.2 (`main.tex:383-388`):
    `mayerField_image_isCompact`, `mayerField_image_convex`, `mayer_reachableSet_isCompact`,
    `exists_optimal_mayer_control`.
  - Eqs. `\eqref{eq:H_full}`–`\eqref{eq:uv_phi_v}` (`main.tex:399-462`): `mayerHamiltonian`,
    `mayerCostateField`, `mayerTerminalCostate`, `costate_lamC_eq_one`, `mayerSwitchingProt`,
    `mayerSwitchingVacc`, `hamiltonian_min_uP_pos`, `hamiltonian_min_uP_neg`,
    `hamiltonian_min_uV_neg`, `hamiltonian_min_uV_pos`, `IsPMPExtremal`, `IsSingularOn`.

## Formalization Notes

- In Eq. `\eqref{eq:phi_s}` (`main.tex:435`), the expanded formula for `ϕ_P(t)` has a sign typo
  `1 - x^*_S(t) + x^*_R(t)` instead of `1 - x^*_S(t) - x^*_R(t)` from `\eqref{eq:matrix2}`;
  `mayerSwitchingProt` is defined directly as `⟪λ, g_P(z)⟫` and expands with `1 - z_S - z_R`.
-/

namespace Papers.arxiv_2504_08191

open Filter Function MeasureTheory Set
open scoped Topology

public section

/-! ### Bolza running cost and objective (`\eqref{eq:ocp_original}`) -/

/-- Running cost integrand `L(x, u) = c_P (1 - u_P)(x_S + x_R) + c_V u_V x_S + c_I x_I`
in Eq. `\eqref{eq:ocp_original}` (`main.tex:312`). -/
def siriRunningCost (p : SIRIParams) (x : EuclideanSpace ℝ (Fin 3)) (u : ℝ × ℝ) : ℝ :=
  p.cP * (1 - u.1) * (xS x + xR x) + p.cV * u.2 * xS x + p.cI * xI x

lemma siriRunningCost_apply (p : SIRIParams) (x : EuclideanSpace ℝ (Fin 3)) (u : ℝ × ℝ) :
    siriRunningCost p x u =
      p.cP * (1 - u.1) * (xS x + xR x) + p.cV * u.2 * xS x + p.cI * xI x := by
  unfold siriRunningCost; rfl

/-- Finite-horizon Bolza objective `∫_0^T L(x(t), u(t)) dt` in Eq. `\eqref{eq:ocp_original}`
(`main.tex:312`). -/
noncomputable def siriBolzaObjective (p : SIRIParams) (T : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) (u : ℝ → ℝ × ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, siriRunningCost p (x t) (u t)

/-- Agreement of `siriBolzaObjective` with `Dynamics.bolzaCost` for zero terminal cost. -/
lemma siriBolzaObjective_eq_bolzaCost (p : SIRIParams) (T : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) (u : ℝ → ℝ × ℝ) :
    siriBolzaObjective p T x u =
      Dynamics.bolzaCost (fun _ x' u' ↦ siriRunningCost p x' u') (fun _ ↦ 0) 0 T x u := by
  rw [Dynamics.bolzaCost_apply, add_zero]
  rfl

lemma siriRunningCost_nonneg {p : SIRIParams} {x : EuclideanSpace ℝ (Fin 3)} {u : ℝ × ℝ}
    (hx : x ∈ siriSimplex) (hu : u ∈ siriControlSet p) :
    0 ≤ siriRunningCost p x u := by
  rw [mem_siriSimplex_iff] at hx
  rcases hx with ⟨hxS, hxI, hxR, -⟩
  rw [mem_siriControlSet_iff] at hu
  unfold siriRunningCost
  have h1 : 0 ≤ p.cP * (1 - u.1) * (xS x + xR x) :=
    mul_nonneg (mul_nonneg p.cP_pos.le (by linarith)) (by linarith)
  have h2 : 0 ≤ p.cV * u.2 * xS x := mul_nonneg (mul_nonneg p.cV_pos.le hu.2.2.1) hxS
  have h3 : 0 ≤ p.cI * xI x := mul_nonneg p.cI_pos.le hxI
  linarith

lemma siriRunningCost_le_bound {p : SIRIParams} {x : EuclideanSpace ℝ (Fin 3)} {u : ℝ × ℝ}
    (hx : x ∈ siriSimplex) (hu : u ∈ siriControlSet p) :
    siriRunningCost p x u ≤ 2 * p.cP + p.cV + p.cI := by
  rw [mem_siriSimplex_iff] at hx
  rcases hx with ⟨hxS, hxI, hxR, hsum⟩
  rw [mem_siriControlSet_iff] at hu
  unfold siriRunningCost
  have h1 : p.cP * (1 - u.1) * (xS x + xR x) ≤ 2 * p.cP := by
    have ha : (1 - u.1) * (xS x + xR x) ≤ 2 := by nlinarith [p.uPMin_pos, p.uPMin_lt_one]
    nlinarith [p.cP_pos]
  have h2 : p.cV * u.2 * xS x ≤ p.cV := by
    have ha : u.2 * xS x ≤ 1 := by nlinarith [p.uVMax_pos, p.uVMax_lt_one]
    nlinarith [p.cV_pos]
  have h3 : p.cI * xI x ≤ p.cI := by nlinarith [p.cI_pos]
  linarith

/-! ### Reduced Mayer state space and vector fields (`\eqref{eq:xc}`–`\eqref{eq:matrix2}`) -/

/-- Cumulative running-cost coordinate `x_C` of Mayer state `z = (x_C, x_S, x_R)`. -/
def zC (z : EuclideanSpace ℝ (Fin 3)) : ℝ := z 0

/-- Susceptible fraction coordinate `x_S` of Mayer state `z = (x_C, x_S, x_R)`. -/
def zS (z : EuclideanSpace ℝ (Fin 3)) : ℝ := z 1

/-- Recovered fraction coordinate `x_R` of Mayer state `z = (x_C, x_S, x_R)`. -/
def zR (z : EuclideanSpace ℝ (Fin 3)) : ℝ := z 2

/-- Construct a Mayer state vector `z = (c, s, r)` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def mkMayerState (c s r : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![c, s, r]

@[simp, grind =]
lemma zC_mkMayerState (c s r : ℝ) : zC (mkMayerState c s r) = c := by simp [zC, mkMayerState]

@[simp, grind =]
lemma zS_mkMayerState (c s r : ℝ) : zS (mkMayerState c s r) = s := by simp [zS, mkMayerState]

@[simp, grind =]
lemma zR_mkMayerState (c s r : ℝ) : zR (mkMayerState c s r) = r := by simp [zR, mkMayerState]

@[simp, grind =]
lemma mkMayerState_eta (z : EuclideanSpace ℝ (Fin 3)) :
    mkMayerState (zC z) (zS z) (zR z) = z := by
  ext j
  fin_cases j <;> simp [mkMayerState, zC, zS, zR]

lemma zC_add (w z : EuclideanSpace ℝ (Fin 3)) : zC (w + z) = zC w + zC z := by simp [zC]
lemma zS_add (w z : EuclideanSpace ℝ (Fin 3)) : zS (w + z) = zS w + zS z := by simp [zS]
lemma zR_add (w z : EuclideanSpace ℝ (Fin 3)) : zR (w + z) = zR w + zR z := by simp [zR]
lemma zC_smul (a : ℝ) (z : EuclideanSpace ℝ (Fin 3)) : zC (a • z) = a * zC z := by simp [zC]
lemma zS_smul (a : ℝ) (z : EuclideanSpace ℝ (Fin 3)) : zS (a • z) = a * zS z := by simp [zS]
lemma zR_smul (a : ℝ) (z : EuclideanSpace ℝ (Fin 3)) : zR (a • z) = a * zR z := by simp [zR]

/-- Mayer drift vector field `f(z)` in Eq. `\eqref{eq:matrix2}` (`main.tex:345-349`). -/
noncomputable def mayerDrift (p : SIRIParams) (z : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  mkMayerState (p.cP * (zS z + zR z) + p.cI * (1 - zS z - zR z)) 0
    (p.gamma * (1 - zS z - zR z))

lemma mayerDrift_def (p : SIRIParams) (z : EuclideanSpace ℝ (Fin 3)) :
    mayerDrift p z =
      mkMayerState (p.cP * (zS z + zR z) + p.cI * (1 - zS z - zR z)) 0
        (p.gamma * (1 - zS z - zR z)) := by
  unfold mayerDrift; rfl

/-- Mayer protection control vector field `g_P(z)` in Eq. `\eqref{eq:matrix2}`
(`main.tex:350-354`). -/
noncomputable def mayerProtField (p : SIRIParams) (z : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  mkMayerState (-p.cP * (zS z + zR z)) (-p.beta * zS z * (1 - zS z - zR z))
    (-p.betaHat * zR z * (1 - zS z - zR z))

lemma mayerProtField_def (p : SIRIParams) (z : EuclideanSpace ℝ (Fin 3)) :
    mayerProtField p z =
      mkMayerState (-p.cP * (zS z + zR z)) (-p.beta * zS z * (1 - zS z - zR z))
        (-p.betaHat * zR z * (1 - zS z - zR z)) := by
  unfold mayerProtField; rfl

/-- Mayer vaccination control vector field `g_V(z)` in Eq. `\eqref{eq:matrix2}`
(`main.tex:355-359`). -/
noncomputable def mayerVaccField (p : SIRIParams) (z : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  mkMayerState (p.cV * zS z) (-zS z) (zS z)

lemma mayerVaccField_def (p : SIRIParams) (z : EuclideanSpace ℝ (Fin 3)) :
    mayerVaccField p z = mkMayerState (p.cV * zS z) (-zS z) (zS z) := by
  unfold mayerVaccField; rfl

/-- Control-affine Mayer vector field `f(z) + g_P(z) u_P + g_V(z) u_V` in Eq. `\eqref{eq:ocp}`
(`main.tex:336`). -/
noncomputable def mayerField (p : SIRIParams) (u : ℝ × ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  mayerDrift p z + u.1 • mayerProtField p z + u.2 • mayerVaccField p z

lemma mayerField_def (p : SIRIParams) (u : ℝ × ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    mayerField p u z =
      mayerDrift p z + u.1 • mayerProtField p z + u.2 • mayerVaccField p z := by
  unfold mayerField; rfl

@[simp, grind =]
lemma zC_mayerField (p : SIRIParams) (u : ℝ × ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    zC (mayerField p u z) =
      p.cP * (1 - u.1) * (zS z + zR z) + p.cV * u.2 * zS z + p.cI * (1 - zS z - zR z) := by
  simp [mayerField, mayerDrift, mayerProtField, mayerVaccField, zC_add, zC_smul]
  ring

@[simp, grind =]
lemma zS_mayerField (p : SIRIParams) (u : ℝ × ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    zS (mayerField p u z) = -p.beta * zS z * (1 - zS z - zR z) * u.1 - zS z * u.2 := by
  simp [mayerField, mayerDrift, mayerProtField, mayerVaccField, zS_add, zS_smul]
  ring

@[simp, grind =]
lemma zR_mayerField (p : SIRIParams) (u : ℝ × ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    zR (mayerField p u z) =
      -p.betaHat * zR z * (1 - zS z - zR z) * u.1 + zS z * u.2 + p.gamma * (1 - zS z - zR z) := by
  simp [mayerField, mayerDrift, mayerProtField, mayerVaccField, zR_add, zR_smul]
  ring

private noncomputable def zCLM : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
  { toFun := zC, map_add' := zC_add, map_smul' := fun a z ↦ by simp [zC_smul] }

private noncomputable def zSLM : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
  { toFun := zS, map_add' := zS_add, map_smul' := fun a z ↦ by simp [zS_smul] }

private noncomputable def zRLM : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
  { toFun := zR, map_add' := zR_add, map_smul' := fun a z ↦ by simp [zR_smul] }

private noncomputable def xSLM : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
  { toFun := xS, map_add' := xS_add, map_smul' := fun a x ↦ by simp [xS_smul] }

private noncomputable def xILM : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
  { toFun := xI, map_add' := xI_add, map_smul' := fun a x ↦ by simp [xI_smul] }

private noncomputable def xRLM : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
  { toFun := xR, map_add' := xR_add, map_smul' := fun a x ↦ by simp [xR_smul] }

private lemma continuous_zC : Continuous zC := zCLM.continuous_of_finiteDimensional
private lemma continuous_zS : Continuous zS := zSLM.continuous_of_finiteDimensional
private lemma continuous_zR : Continuous zR := zRLM.continuous_of_finiteDimensional
private lemma continuous_xS : Continuous xS := xSLM.continuous_of_finiteDimensional
private lemma continuous_xI : Continuous xI := xILM.continuous_of_finiteDimensional
private lemma continuous_xR : Continuous xR := xRLM.continuous_of_finiteDimensional

private lemma mkMayerState_decomp (c s r : ℝ) :
    mkMayerState c s r =
      c • mkMayerState 1 0 0 + s • mkMayerState 0 1 0 + r • mkMayerState 0 0 1 := by
  rw [← mkMayerState_eta (c • mkMayerState 1 0 0 + s • mkMayerState 0 1 0 + r • mkMayerState 0 0 1)]
  simp [zC_add, zS_add, zR_add, zC_smul, zS_smul, zR_smul]

private lemma mkState_decomp (s i r : ℝ) :
    mkState s i r = s • mkState 1 0 0 + i • mkState 0 1 0 + r • mkState 0 0 1 := by
  rw [← mkState_eta (s • mkState 1 0 0 + i • mkState 0 1 0 + r • mkState 0 0 1)]
  simp [xS_add, xI_add, xR_add, xS_smul, xI_smul, xR_smul]

private lemma continuous_mkMayerState {α : Type*} [TopologicalSpace α] {c s r : α → ℝ}
    (hc : Continuous c) (hs : Continuous s) (hr : Continuous r) :
    Continuous (fun a ↦ mkMayerState (c a) (s a) (r a)) := by
  have heq : (fun a ↦ mkMayerState (c a) (s a) (r a)) = fun a ↦
      c a • mkMayerState 1 0 0 + s a • mkMayerState 0 1 0 + r a • mkMayerState 0 0 1 :=
    funext fun a ↦ mkMayerState_decomp (c a) (s a) (r a)
  rw [heq]
  exact ((hc.smul continuous_const).add (hs.smul continuous_const)).add (hr.smul continuous_const)

private lemma continuous_mkState {α : Type*} [TopologicalSpace α] {s i r : α → ℝ}
    (hs : Continuous s) (hi : Continuous i) (hr : Continuous r) :
    Continuous (fun a ↦ mkState (s a) (i a) (r a)) := by
  have heq : (fun a ↦ mkState (s a) (i a) (r a)) = fun a ↦
      s a • mkState 1 0 0 + i a • mkState 0 1 0 + r a • mkState 0 0 1 :=
    funext fun a ↦ mkState_decomp (s a) (i a) (r a)
  rw [heq]
  exact ((hs.smul continuous_const).add (hi.smul continuous_const)).add (hr.smul continuous_const)

private lemma continuous_mayerDrift (p : SIRIParams) : Continuous (mayerDrift p) :=
  continuous_mkMayerState
    (continuous_const.mul (continuous_zS.add continuous_zR) |>.add
      (continuous_const.mul ((continuous_const.sub continuous_zS).sub continuous_zR)))
    continuous_const
    (continuous_const.mul ((continuous_const.sub continuous_zS).sub continuous_zR))

private lemma continuous_mayerProtField (p : SIRIParams) : Continuous (mayerProtField p) :=
  continuous_mkMayerState
    (continuous_const.mul (continuous_zS.add continuous_zR))
    ((continuous_const.mul continuous_zS).mul
      ((continuous_const.sub continuous_zS).sub continuous_zR))
    ((continuous_const.mul continuous_zR).mul
      ((continuous_const.sub continuous_zS).sub continuous_zR))

private lemma continuous_mayerVaccField (p : SIRIParams) : Continuous (mayerVaccField p) :=
  continuous_mkMayerState (continuous_const.mul continuous_zS) continuous_zS.neg continuous_zS

/-- Compactness of the Mayer velocity set `{f(z) + g_P(z) u_P + g_V(z) u_V | u ∈ U_ad}` for
every `z ∈ ℝ³` (`main.tex:387`). -/
theorem mayerField_image_isCompact (p : SIRIParams) (z : EuclideanSpace ℝ (Fin 3)) :
    IsCompact {mayerField p u z | u ∈ siriControlSet p} := by
  have hcont : Continuous (fun u : ℝ × ℝ ↦ mayerField p u z) := by
    unfold mayerField
    exact ((continuous_const.add (continuous_fst.smul continuous_const)).add
      (continuous_snd.smul continuous_const))
  simpa [Set.image] using (siriControlSet_isCompact p).image hcont

/-- Convexity of the Mayer velocity set `{f(z) + g_P(z) u_P + g_V(z) u_V | u ∈ U_ad}` for
every `z ∈ ℝ³` (`main.tex:387`). -/
theorem mayerField_image_convex (p : SIRIParams) (z : EuclideanSpace ℝ (Fin 3)) :
    Convex ℝ {mayerField p u z | u ∈ siriControlSet p} := by
  let L : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun u ↦ u.1 • mayerProtField p z + u.2 • mayerVaccField p z
      map_add' := fun u v ↦ by simp [add_smul]; abel
      map_smul' := fun a u ↦ by simp [mul_smul, smul_add] }
  have himg : {mayerField p u z | u ∈ siriControlSet p} =
      (fun w ↦ mayerDrift p z + w) '' (L '' siriControlSet p) := by
    ext y
    simp only [mem_ofPred_eq, mem_image, exists_exists_and_eq_and, L, LinearMap.coe_mk,
      AddHom.coe_mk, mayerField, add_assoc]
  rw [himg]
  exact ((siriControlSet_convex p).linear_image L).translate (mayerDrift p z)

/-! ### Equivalence of Bolza and Mayer formulations (`main.tex:325-342`) -/

private lemma hasDerivAt_mkMayerState {c s r : ℝ → ℝ} {c' s' r' t : ℝ}
    (hc : HasDerivAt c c' t) (hs : HasDerivAt s s' t) (hr : HasDerivAt r r' t) :
    HasDerivAt (fun τ ↦ mkMayerState (c τ) (s τ) (r τ)) (mkMayerState c' s' r') t := by
  have heq : (fun τ ↦ mkMayerState (c τ) (s τ) (r τ)) = fun τ ↦
      c τ • mkMayerState 1 0 0 + s τ • mkMayerState 0 1 0 + r τ • mkMayerState 0 0 1 :=
    funext fun τ ↦ mkMayerState_decomp (c τ) (s τ) (r τ)
  rw [heq, mkMayerState_decomp c' s' r']
  exact ((hc.smul_const (mkMayerState 1 0 0)).add (hs.smul_const (mkMayerState 0 1 0))).add
    (hr.smul_const (mkMayerState 0 0 1))

private lemma hasDerivAt_mkState {s i r : ℝ → ℝ} {s' i' r' t : ℝ}
    (hs : HasDerivAt s s' t) (hi : HasDerivAt i i' t) (hr : HasDerivAt r r' t) :
    HasDerivAt (fun τ ↦ mkState (s τ) (i τ) (r τ)) (mkState s' i' r') t := by
  have heq : (fun τ ↦ mkState (s τ) (i τ) (r τ)) = fun τ ↦
      s τ • mkState 1 0 0 + i τ • mkState 0 1 0 + r τ • mkState 0 0 1 :=
    funext fun τ ↦ mkState_decomp (s τ) (i τ) (r τ)
  rw [heq, mkState_decomp s' i' r']
  exact ((hs.smul_const (mkState 1 0 0)).add (hi.smul_const (mkState 0 1 0))).add
    (hr.smul_const (mkState 0 0 1))

private lemma hasDerivAt_zC {f : ℝ → EuclideanSpace ℝ (Fin 3)}
    {f' : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun τ ↦ zC (f τ)) (zC f') t :=
  zCLM.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_zS {f : ℝ → EuclideanSpace ℝ (Fin 3)}
    {f' : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun τ ↦ zS (f τ)) (zS f') t :=
  zSLM.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_zR {f : ℝ → EuclideanSpace ℝ (Fin 3)}
    {f' : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun τ ↦ zR (f τ)) (zR f') t :=
  zRLM.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_xS {f : ℝ → EuclideanSpace ℝ (Fin 3)}
    {f' : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun τ ↦ xS (f τ)) (xS f') t :=
  xSLM.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_xR {f : ℝ → EuclideanSpace ℝ (Fin 3)}
    {f' : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun τ ↦ xR (f τ)) (xR f') t :=
  xRLM.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hf

/-- **Bolza–Mayer equivalence (`main.tex:325-342`).** Along any simplex-valued trajectory
`(x, x_C)` on `[0, T]` (`0 ≤ T`) with `x_C(0) = 0`, the augmented state
`z(t) = (x_C(t), x_S(t), x_R(t))` solves `ż = mayerField p (u(t)) (z(t))` on `(0, T)` if and only
if `x` solves `\eqref{system_eq}` and `x_C` solves `\eqref{eq:xc}`, and in that case `z_C(z(T))`
equals `siriBolzaObjective p T x u`. -/
theorem bolza_mayer_equivalence {p : SIRIParams} {T : ℝ} (hT : 0 ≤ T)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} {xC : ℝ → ℝ} {u : ℝ → ℝ × ℝ}
    (hxC0 : xC 0 = 0) (hxC_cont : ContinuousOn xC (Icc 0 T))
    (hsimp : ∀ t ∈ Icc 0 T, x t ∈ siriSimplex)
    (hL_int : IntervalIntegrable (fun t ↦ siriRunningCost p (x t) (u t)) volume 0 T) :
    let z : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ mkMayerState (xC t) (xS (x t)) (xR (x t))
    ((∀ t ∈ Ioo 0 T, HasDerivAt z (mayerField p (u t) (z t)) t) ↔
      (∀ t ∈ Ioo 0 T, HasDerivAt x (siriField p (u t) (x t)) t ∧
        HasDerivAt xC (siriRunningCost p (x t) (u t)) t)) ∧
    ((∀ t ∈ Ioo 0 T, HasDerivAt z (mayerField p (u t) (z t)) t) →
      zC (z T) = siriBolzaObjective p T x u) := by
  intro z
  have hxI_eq : ∀ t ∈ Icc 0 T, xI (x t) = 1 - xS (x t) - xR (x t) := fun t ht ↦ by
    have hs := (mem_siriSimplex_iff.mp (hsimp t ht)).2.2.2
    linarith
  have hiff : (∀ t ∈ Ioo 0 T, HasDerivAt z (mayerField p (u t) (z t)) t) ↔
      (∀ t ∈ Ioo 0 T, HasDerivAt x (siriField p (u t) (x t)) t ∧
        HasDerivAt xC (siriRunningCost p (x t) (u t)) t) := by
    constructor
    · intro hz t ht
      have hzt := hz t ht
      have hc' : HasDerivAt xC (zC (mayerField p (u t) (z t))) t := by
        simpa [z] using hasDerivAt_zC hzt
      have hs' : HasDerivAt (fun τ ↦ xS (x τ)) (zS (mayerField p (u t) (z t))) t := by
        simpa [z] using hasDerivAt_zS hzt
      have hr' : HasDerivAt (fun τ ↦ xR (x τ)) (zR (mayerField p (u t) (z t))) t := by
        simpa [z] using hasDerivAt_zR hzt
      have h_ev : (fun τ ↦ xI (x τ)) =ᶠ[𝓝 t] fun τ ↦ 1 - xS (x τ) - xR (x τ) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
        exact hxI_eq τ (Ioo_subset_Icc_self hτ)
      have hi' : HasDerivAt (fun τ ↦ xI (x τ))
          (-zS (mayerField p (u t) (z t)) - zR (mayerField p (u t) (z t))) t := by
        convert (((hasDerivAt_const t (1 : ℝ)).sub hs').sub hr').congr_of_eventuallyEq h_ev using 1
        ring
      have hxIt := hxI_eq t (Ioo_subset_Icc_self ht)
      refine ⟨?_, ?_⟩
      · have hmk := hasDerivAt_mkState hs' hi' hr'
        convert hmk using 1
        · funext τ
          exact (mkState_eta (x τ)).symm
        · rw [← mkState_eta (siriField p (u t) (x t))]
          congr 1
          · simp [z, hxIt]
          · simp [z, hxIt]; ring
          · simp [z, hxIt]
      · convert hc' using 1
        simp [z, siriRunningCost, hxIt]
    · intro hxu t ht
      obtain ⟨hx', hc'⟩ := hxu t ht
      have hxIt := hxI_eq t (Ioo_subset_Icc_self ht)
      have hmk := hasDerivAt_mkMayerState hc' (hasDerivAt_xS hx') (hasDerivAt_xR hx')
      convert hmk using 1
      rw [← mkMayerState_eta (mayerField p (u t) (z t))]
      congr 1
      · simp [z, siriRunningCost, hxIt]
      · simp [z, hxIt]
      · simp [z, hxIt]
  refine ⟨hiff, fun hz ↦ ?_⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := ∅)
    ((uIcc_of_le hT).symm ▸ hxC_cont) ?_ hL_int
  · rw [siriBolzaObjective, hftc, hxC0, sub_zero, zC_mkMayerState]
  · intro t ht
    rw [min_eq_left hT, max_eq_right hT] at ht
    exact ((hiff.mp hz) t ht.1).2

/-! ### Filippov reachable-set compactness and existence of an optimal control -/

/-- A control `u : ℝ → ℝ × ℝ` is admissible on `[0, T]` if it is Bochner-measurable on `Icc 0 T`
and takes values in `siriControlSet p` almost everywhere on `Icc 0 T` (`main.tex:335-339`). -/
def IsAdmissibleMayerControl (p : SIRIParams) (T : ℝ) (u : ℝ → ℝ × ℝ) : Prop :=
  AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ siriControlSet p

@[simp, grind =]
lemma isAdmissibleMayerControl_iff {p : SIRIParams} {T : ℝ} {u : ℝ → ℝ × ℝ} :
    IsAdmissibleMayerControl p T u ↔
      AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ siriControlSet p :=
  Iff.rfl

/-- A curve `z : ℝ → EuclideanSpace ℝ (Fin 3)` is a Carathéodory Mayer trajectory on `[0, T]`
starting at `z₀` under control `u` if `z` is continuous on `[0, T]`, stays in the epidemic
simplex, and solves the control-affine integral equation
`z(t) = z₀ + ∫_0^t mayerField p (u s) (z s) ds` for all `t ∈ [0, T]`. -/
def IsMayerTrajectory (p : SIRIParams) (T : ℝ) (z₀ : EuclideanSpace ℝ (Fin 3))
    (u : ℝ → ℝ × ℝ) (z : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ContinuousOn z (Icc 0 T) ∧
    (∀ t ∈ Icc 0 T, mkState (zS (z t)) (1 - zS (z t) - zR (z t)) (zR (z t)) ∈ siriSimplex) ∧
    ∀ t ∈ Icc 0 T, z t = z₀ + ∫ s in (0 : ℝ)..t, mayerField p (u s) (z s)

@[simp, grind =]
lemma isMayerTrajectory_iff {p : SIRIParams} {T : ℝ} {z₀ : EuclideanSpace ℝ (Fin 3)}
    {u : ℝ → ℝ × ℝ} {z : ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsMayerTrajectory p T z₀ u z ↔
      ContinuousOn z (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, mkState (zS (z t)) (1 - zS (z t) - zR (z t)) (zR (z t)) ∈ siriSimplex) ∧
        ∀ t ∈ Icc 0 T, z t = z₀ + ∫ s in (0 : ℝ)..t, mayerField p (u s) (z s) :=
  Iff.rfl

/-- Reachable set at terminal time `T` from initial Mayer state `z₀` over all admissible
controls (`\label{Filippov}`, `main.tex:378`). -/
def mayerReachableSet (p : SIRIParams) (T : ℝ) (z₀ : EuclideanSpace ℝ (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {zT | ∃ (u : ℝ → ℝ × ℝ) (z : ℝ → EuclideanSpace ℝ (Fin 3)),
    IsAdmissibleMayerControl p T u ∧ IsMayerTrajectory p T z₀ u z ∧ z T = zT}

private def fin2ControlSet (p : SIRIParams) : Set (Fin 2 → ℝ) :=
  {w | (w 0, w 1) ∈ siriControlSet p}

private lemma isCompact_fin2ControlSet (p : SIRIParams) : IsCompact (fin2ControlSet p) := by
  let e : (Fin 2 → ℝ) ≃ₜ ℝ × ℝ :=
    { toFun := fun w ↦ (w 0, w 1)
      invFun := fun u ↦ ![u.1, u.2]
      left_inv := fun w ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun u ↦ by ext <;> rfl
      continuous_toFun := (continuous_apply 0).prodMk (continuous_apply 1)
      continuous_invFun := continuous_pi fun i ↦ by fin_cases i <;> fun_prop }
  have heq : fin2ControlSet p = e ⁻¹' siriControlSet p := rfl
  rw [heq]
  exact e.isCompact_preimage.mpr (siriControlSet_isCompact p)

private lemma convex_fin2ControlSet (p : SIRIParams) : Convex ℝ (fin2ControlSet p) := by
  let L : (Fin 2 → ℝ) →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun w ↦ (w 0, w 1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact (siriControlSet_convex p).linear_preimage L

private lemma isClosed_siriSimplex : IsClosed siriSimplex := by
  have heq : siriSimplex =
      {x | 0 ≤ xS x} ∩ {x | 0 ≤ xI x} ∩ {x | 0 ≤ xR x} ∩ {x | xS x + xI x + xR x = 1} := by
    ext x
    rw [mem_siriSimplex_iff]
    simp only [mem_inter_iff, mem_ofPred_eq, and_assoc]
  rw [heq]
  exact (((isClosed_le continuous_const continuous_xS).inter
    (isClosed_le continuous_const continuous_xI)).inter
    (isClosed_le continuous_const continuous_xR)).inter
    (isClosed_eq ((continuous_xS.add continuous_xI).add continuous_xR) continuous_const)

private lemma norm_mayerState_le (z : EuclideanSpace ℝ (Fin 3)) :
    ‖z‖ ≤ |zC z| + |zS z| + |zR z| := by
  have hsq : ‖z‖ ^ 2 = |zC z| ^ 2 + |zS z| ^ 2 + |zR z| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [zC, zS, zR, Real.norm_eq_abs]
  nlinarith [norm_nonneg z, abs_nonneg (zC z), abs_nonneg (zS z), abs_nonneg (zR z)]

private lemma mayerTrajectory_uniform_bound {p : SIRIParams} {T : ℝ}
    {z₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ × ℝ} {z : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleMayerControl p T u) (hz : IsMayerTrajectory p T z₀ u z)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖z t‖ ≤ |zC z₀| + (2 * p.cP + p.cV + p.cI) * T + 2 := by
  rcases hz with ⟨hz_cont, hz_simp, hz_eq⟩
  have hS_abs : |zS (z t)| ≤ 1 := by
    have hs := mem_siriSimplex_iff.mp (hz_simp t ht)
    simp only [xS_mkState, xI_mkState, xR_mkState] at hs
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hR_abs : |zR (z t)| ≤ 1 := by
    have hs := mem_siriSimplex_iff.mp (hz_simp t ht)
    simp only [xS_mkState, xI_mkState, xR_mkState] at hs
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsub : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have hu_meas_sub : AEStronglyMeasurable u (volume.restrict (uIoc 0 t)) :=
    hu.1.mono_measure (Measure.restrict_mono (uIoc_of_le ht.1 ▸ hsub) le_rfl)
  have hae_sub : ∀ᵐ s ∂volume.restrict (uIoc 0 t), u s ∈ siriControlSet p := by
    rw [uIoc_of_le ht.1]
    exact ae_mono (Measure.restrict_mono hsub le_rfl) hu.2
  have hint_mayer : IntervalIntegrable (fun s ↦ mayerField p (u s) (z s)) volume 0 t := by
    have hint0 : IntervalIntegrable (fun s ↦ mayerDrift p (z s)) volume 0 t :=
      (((continuous_mayerDrift p).continuousOn.comp hz_cont
        (mapsTo_image _ _)).mono (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2)).intervalIntegrable
    obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((continuous_mayerProtField p).continuousOn.comp hz_cont (mapsTo_image _ _))
    obtain ⟨C2, hC2⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((continuous_mayerVaccField p).continuousOn.comp hz_cont (mapsTo_image _ _))
    have hsmul_int {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {C : ℝ}
        (hg : Continuous g) (hC : ∀ s ∈ Icc 0 T, ‖g (z s)‖ ≤ C)
        {c : ℝ → ℝ} (hc_m : AEStronglyMeasurable c (volume.restrict (uIoc 0 t)))
        (hc_b : ∀ᵐ s ∂volume.restrict (uIoc 0 t), |c s| ≤ 1) :
        IntervalIntegrable (fun s ↦ c s • g (z s)) volume 0 t := by
      have hg_m : AEStronglyMeasurable (fun s ↦ g (z s)) (volume.restrict (uIoc 0 t)) :=
        (hg.continuousOn.comp (hz_cont.mono (uIoc_of_le ht.1 ▸ hsub))
          (mapsTo_image _ _)).aestronglyMeasurable (uIoc_of_le ht.1 ▸ measurableSet_Ioc)
      refine IntervalIntegrable.mono_fun'
        (intervalIntegrable_const (c := max C 0)) (hc_m.smul hg_m) ?_
      rw [uIoc_of_le ht.1] at hc_b ⊢
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hc_b] with s hs hcs
      rw [norm_smul, Real.norm_eq_abs]
      have hgs : ‖g (z s)‖ ≤ max C 0 := le_max_of_le_left (hC s ⟨hs.1.le, hs.2.trans ht.2⟩)
      nlinarith [abs_nonneg (c s), norm_nonneg (g (z s))]
    have hint1 := hsmul_int (continuous_mayerProtField p) hC1
      (continuous_fst.comp_aestronglyMeasurable hu_meas_sub)
      (hae_sub.mono fun _ hu_s ↦ by
        rw [mem_siriControlSet_iff] at hu_s
        exact abs_le.mpr ⟨by linarith [p.uPMin_pos], hu_s.2.1⟩)
    have hint2 := hsmul_int (continuous_mayerVaccField p) hC2
      (continuous_snd.comp_aestronglyMeasurable hu_meas_sub)
      (hae_sub.mono fun _ hu_s ↦ by
        rw [mem_siriControlSet_iff] at hu_s
        exact abs_le.mpr ⟨by linarith, by linarith [p.uVMax_lt_one]⟩)
    exact (hint0.add hint1).add hint2
  have hzC_eq : zC (z t) = zC z₀ + ∫ s in (0 : ℝ)..t, zC (mayerField p (u s) (z s)) := by
    have h0 := congrArg zCLM.toContinuousLinearMap (hz_eq t ht)
    rw [map_add, ← zCLM.toContinuousLinearMap.intervalIntegral_comp_comm hint_mayer] at h0
    exact h0
  have hint_bound : |∫ s in (0 : ℝ)..t, zC (mayerField p (u s) (z s))| ≤
      (2 * p.cP + p.cV + p.cI) * T := by
    have hae_Ioc : ∀ᵐ s ∂volume.restrict (uIoc 0 t),
        ‖zC (mayerField p (u s) (z s))‖ ≤ 2 * p.cP + p.cV + p.cI := by
      rw [uIoc_of_le ht.1]
      have hae' : ∀ᵐ s ∂volume.restrict (Ioc 0 t), u s ∈ siriControlSet p :=
        ae_mono (Measure.restrict_mono hsub le_rfl) hu.2
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hae'] with s hs hu_s
      have hs_Icc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      have hcost_eq : zC (mayerField p (u s) (z s)) =
          siriRunningCost p (mkState (zS (z s)) (1 - zS (z s) - zR (z s)) (zR (z s))) (u s) := by
        simp [siriRunningCost]
      rw [Real.norm_eq_abs, hcost_eq,
        abs_of_nonneg (siriRunningCost_nonneg (hz_simp s hs_Icc) hu_s)]
      exact siriRunningCost_le_bound (hz_simp s hs_Icc) hu_s
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const_ae
      ((ae_restrict_iff' measurableSet_uIoc).mp hae_Ioc)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hnorm_le
    have hM_nn : 0 ≤ 2 * p.cP + p.cV + p.cI := by linarith [p.cP_pos, p.cV_pos, p.cI_pos]
    exact hnorm_le.trans (mul_le_mul_of_nonneg_left ht.2 hM_nn)
  have hC_abs : |zC (z t)| ≤ |zC z₀| + (2 * p.cP + p.cV + p.cI) * T := by
    rw [hzC_eq]
    exact (abs_add_le _ _).trans (by linarith)
  linarith [norm_mayerState_le (z t)]

/-- **Filippov reachable-set compactness (Theorem 3.1, `main.tex:369-388`).**
For any horizon `T > 0` and initial state `z₀ ∈ ℝ³`, the Mayer reachable set
`mayerReachableSet p T z₀` is compact in `EuclideanSpace ℝ (Fin 3)`. -/
theorem mayer_reachableSet_isCompact (p : SIRIParams) {T : ℝ} (hT : 0 < T)
    (z₀ : EuclideanSpace ℝ (Fin 3)) :
    IsCompact (mayerReachableSet p T z₀) := by
  rw [isCompact_iff_isSeqCompact]
  intro x hx
  choose u z hu hz hx_eq using hx
  let w : ℕ → ℝ → (Fin 2 → ℝ) := fun j t ↦ ![(u j t).1, (u j t).2]
  have hw_cont : Continuous (fun q : ℝ × ℝ ↦ (![q.1, q.2] : Fin 2 → ℝ)) :=
    continuous_pi fun i ↦ by fin_cases i <;> fun_prop
  have hw_meas : ∀ j, AEStronglyMeasurable (w j) (volume.restrict (Icc 0 T)) := fun j ↦
    hw_cont.comp_aestronglyMeasurable (hu j).1
  have hw_mem : ∀ j, ∀ᵐ t ∂volume.restrict (Icc 0 T), w j t ∈ fin2ControlSet p := fun j ↦
    (hu j).2.mono fun _ ht ↦ ht
  have hz_bdd : ∃ R, ∀ j, ∀ t ∈ Icc 0 T, ‖z j t‖ ≤ R :=
    ⟨|zC z₀| + (2 * p.cP + p.cV + p.cI) * T + 2,
      fun j _ ht ↦ mayerTrajectory_uniform_bound (hu j) (hz j) ht⟩
  have hz_eq : ∀ j, ∀ t ∈ Icc 0 T, z j t = z j 0 + ∫ s in (0 : ℝ)..t,
      (mayerDrift p (z j s) +
        ∑ k : Fin 2, w j s k • (![mayerProtField p, mayerVaccField p] k) (z j s)) := by
    intro j t ht
    have h0 := (hz j).2.2 t ht
    rw [(hz j).2.2 0 (left_mem_Icc.mpr hT.le), intervalIntegral.integral_same, add_zero]
    convert h0 using 3
    ext s
    rw [Fin.sum_univ_two]
    simp [w, mayerField, add_assoc]
  obtain ⟨φ, z_lim, w_lim, hφ_mono, hw_lim_meas, hw_lim_mem, hz_lim_ac, hz_unif, hz_lim_eq⟩ :=
    Dynamics.exists_subseq_tendstoUniformlyOn_controlAffine hT
      (isCompact_fin2ControlSet p) (convex_fin2ControlSet p)
      (continuous_mayerDrift p)
      (fun k ↦ by fin_cases k <;> simp [continuous_mayerProtField, continuous_mayerVaccField])
      hw_meas hw_mem hz_bdd hz_eq
  let u_lim : ℝ → ℝ × ℝ := fun t ↦ (w_lim t 0, w_lim t 1)
  have hu_lim : IsAdmissibleMayerControl p T u_lim :=
    ⟨((continuous_apply 0).prodMk (continuous_apply 1)).comp_aestronglyMeasurable hw_lim_meas,
      hw_lim_mem.mono fun _ ht ↦ ht⟩
  have hz0_eq : z_lim 0 = z₀ := by
    have hlim0 := hz_unif.tendsto_at (left_mem_Icc.mpr hT.le)
    have hconst0 : (fun r ↦ z (φ r) 0) = fun _ ↦ z₀ := funext fun r ↦ by
      rw [(hz (φ r)).2.2 0 (left_mem_Icc.mpr hT.le), intervalIntegral.integral_same, add_zero]
    rw [hconst0] at hlim0
    exact tendsto_nhds_unique hlim0 tendsto_const_nhds
  have hz_lim_traj : IsMayerTrajectory p T z₀ u_lim z_lim := by
    refine ⟨(uIcc_of_le hT.le) ▸ hz_lim_ac.continuousOn, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hpt := hz_unif.tendsto_at ht
      have hproj_cont : Continuous (fun q : EuclideanSpace ℝ (Fin 3) ↦
          mkState (zS q) (1 - zS q - zR q) (zR q)) :=
        continuous_mkState continuous_zS ((continuous_const.sub continuous_zS).sub continuous_zR)
          continuous_zR
      exact isClosed_siriSimplex.mem_of_tendsto (hproj_cont.continuousAt.tendsto.comp hpt)
        (Eventually.of_forall fun r ↦ (hz (φ r)).2.1 t ht)
    · rw [← hz0_eq]
      convert hz_lim_eq t ht using 3
      ext s
      rw [Fin.sum_univ_two]
      simp [u_lim, mayerField, add_assoc]
  refine ⟨z_lim T, ⟨u_lim, z_lim, hu_lim, hz_lim_traj, rfl⟩, φ, hφ_mono, ?_⟩
  have hlimT := hz_unif.tendsto_at (right_mem_Icc.mpr hT.le)
  exact hlimT.congr fun r ↦ hx_eq (φ r)

/-- Nonemptiness of `mayerReachableSet p T z₀` whenever every admissible control admits a
Carathéodory Mayer trajectory on `[0, T]`. -/
lemma mayerReachableSet_nonempty_of_exists (p : SIRIParams) (T : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 3))
    (hexist : ∀ u, IsAdmissibleMayerControl p T u → ∃ z, IsMayerTrajectory p T z₀ u z) :
    (mayerReachableSet p T z₀).Nonempty := by
  obtain ⟨u₀, hu₀⟩ := siriControlSet_nonempty p
  obtain ⟨z, hz⟩ := hexist (fun _ ↦ u₀)
    ⟨aestronglyMeasurable_const, Eventually.of_forall fun _ ↦ hu₀⟩
  exact ⟨z T, fun _ ↦ u₀, z,
    ⟨aestronglyMeasurable_const, Eventually.of_forall fun _ ↦ hu₀⟩, hz, rfl⟩

/-- **Existence of an optimal control (Theorem 3.2, `main.tex:383-388`).** Given `T > 0` and
nonemptiness of the reachable set `mayerReachableSet p T z₀`, there exists an optimal admissible
control `u*` and optimal Mayer trajectory `z*` minimizing `z_C(z(T))`. -/
theorem exists_optimal_mayer_control (p : SIRIParams) {T : ℝ} (hT : 0 < T)
    (z₀ : EuclideanSpace ℝ (Fin 3)) (hne : (mayerReachableSet p T z₀).Nonempty) :
    ∃ (u_star : ℝ → ℝ × ℝ) (z_star : ℝ → EuclideanSpace ℝ (Fin 3)),
      IsAdmissibleMayerControl p T u_star ∧
      IsMayerTrajectory p T z₀ u_star z_star ∧
      ∀ (u : ℝ → ℝ × ℝ) (z : ℝ → EuclideanSpace ℝ (Fin 3)),
        IsAdmissibleMayerControl p T u → IsMayerTrajectory p T z₀ u z →
          zC (z_star T) ≤ zC (z T) := by
  obtain ⟨zT_star, ⟨u_star, z_star, hu_star, hz_star, hzT_eq⟩, hmin⟩ :=
    (mayer_reachableSet_isCompact p hT z₀).exists_isMinOn hne continuous_zC.continuousOn
  refine ⟨u_star, z_star, hu_star, hz_star, fun u z hu hz ↦ ?_⟩
  rw [hzT_eq]
  exact hmin ⟨u, z, hu, hz, rfl⟩

/-! ### Pontryagin Maximum Principle and bang-bang structure
(`\eqref{eq:H_full}`–`\eqref{eq:uv_phi_v}`) -/

/-- Costate coordinate `λ_C` of `λ = (λ_C, λ_S, λ_R) ∈ EuclideanSpace ℝ (Fin 3)`. -/
def lamC (lam : EuclideanSpace ℝ (Fin 3)) : ℝ := lam 0

/-- Costate coordinate `λ_S` of `λ = (λ_C, λ_S, λ_R) ∈ EuclideanSpace ℝ (Fin 3)`. -/
def lamS (lam : EuclideanSpace ℝ (Fin 3)) : ℝ := lam 1

/-- Costate coordinate `λ_R` of `λ = (λ_C, λ_S, λ_R) ∈ EuclideanSpace ℝ (Fin 3)`. -/
def lamR (lam : EuclideanSpace ℝ (Fin 3)) : ℝ := lam 2

@[simp, grind =]
lemma lamC_mkMayerState (c s r : ℝ) : lamC (mkMayerState c s r) = c := by simp [lamC, mkMayerState]

@[simp, grind =]
lemma lamS_mkMayerState (c s r : ℝ) : lamS (mkMayerState c s r) = s := by simp [lamS, mkMayerState]

@[simp, grind =]
lemma lamR_mkMayerState (c s r : ℝ) : lamR (mkMayerState c s r) = r := by simp [lamR, mkMayerState]

/-- Pontryagin Hamiltonian `H(z, u, λ) = ⟪λ, f(z) + g_P(z) u_P + g_V(z) u_V⟫`
in Eq. `\eqref{eq:H_full}` (`main.tex:399`). -/
noncomputable def mayerHamiltonian (p : SIRIParams) (z : EuclideanSpace ℝ (Fin 3))
    (u : ℝ × ℝ) (lam : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  inner ℝ lam (mayerField p u z)

/-- Coordinate expansion of `mayerHamiltonian` matching Eq. `\eqref{eq:H_full}`
(`main.tex:401-403`). -/
theorem mayerHamiltonian_eq_expanded (p : SIRIParams) (z : EuclideanSpace ℝ (Fin 3))
    (u : ℝ × ℝ) (lam : EuclideanSpace ℝ (Fin 3)) :
    mayerHamiltonian p z u lam =
      lamC lam * (p.cP * (zS z + zR z) + p.cI * (1 - zS z - zR z) -
        p.cP * (zS z + zR z) * u.1 + p.cV * zS z * u.2) +
      lamS lam * (-p.beta * zS z * (1 - zS z - zR z) * u.1 - zS z * u.2) +
      lamR lam * (p.gamma * (1 - zS z - zR z) -
        p.betaHat * zR z * (1 - zS z - zR z) * u.1 + zS z * u.2) := by
  simp only [mayerHamiltonian, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three,
    star_trivial, dotProduct]
  change zC (mayerField p u z) * lamC lam + zS (mayerField p u z) * lamS lam +
    zR (mayerField p u z) * lamR lam = _
  simp only [zC_mayerField, zS_mayerField, zR_mayerField]
  ring

/-- Terminal transversality costate `λ^*(T) = (1, 0, 0)` in Eq. `\eqref{transversality}`
(`main.tex:421`). -/
noncomputable def mayerTerminalCostate : EuclideanSpace ℝ (Fin 3) :=
  mkMayerState 1 0 0

lemma mayerTerminalCostate_eq : mayerTerminalCostate = mkMayerState 1 0 0 := by
  unfold mayerTerminalCostate; rfl

/-- Costate ODE vector field `-∇_z H(z, u, λ)` in Eqs. `\eqref{eq:lambda_dot}` and
`main.tex:426-430`. -/
noncomputable def mayerCostateField (p : SIRIParams) (z : EuclideanSpace ℝ (Fin 3))
    (u : ℝ × ℝ) (lam : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  mkMayerState 0
    (-lamC lam * (p.cP - p.cI - p.cP * u.1 + p.cV * u.2) -
      lamS lam * (-p.beta * (1 - 2 * zS z - zR z) * u.1 - u.2) -
      lamR lam * (-p.gamma + p.betaHat * zR z * u.1 + u.2))
    (-lamC lam * (p.cP - p.cI - p.cP * u.1) -
      lamS lam * p.beta * zS z * u.1 -
      lamR lam * (-p.gamma - p.betaHat * (1 - zS z - 2 * zR z) * u.1))

lemma mayerCostateField_def (p : SIRIParams) (z : EuclideanSpace ℝ (Fin 3))
    (u : ℝ × ℝ) (lam : EuclideanSpace ℝ (Fin 3)) :
    mayerCostateField p z u lam =
      mkMayerState 0
        (-lamC lam * (p.cP - p.cI - p.cP * u.1 + p.cV * u.2) -
          lamS lam * (-p.beta * (1 - 2 * zS z - zR z) * u.1 - u.2) -
          lamR lam * (-p.gamma + p.betaHat * zR z * u.1 + u.2))
        (-lamC lam * (p.cP - p.cI - p.cP * u.1) -
          lamS lam * p.beta * zS z * u.1 -
          lamR lam * (-p.gamma - p.betaHat * (1 - zS z - 2 * zR z) * u.1)) := by
  unfold mayerCostateField; rfl

@[simp, grind =]
lemma lamC_mayerCostateField (p : SIRIParams) (z : EuclideanSpace ℝ (Fin 3))
    (u : ℝ × ℝ) (lam : EuclideanSpace ℝ (Fin 3)) :
    lamC (mayerCostateField p z u lam) = 0 := by
  simp [mayerCostateField]

/-- Along any costate trajectory solving `\eqref{eq:lambda_dot}` with terminal condition
`λ(T) = (1, 0, 0)`, the costate component `λ_C(t)` equals `1` identically on `[0, T]`
(`main.tex:426, 531`). -/
theorem costate_lamC_eq_one {p : SIRIParams} {T : ℝ}
    {z lam : ℝ → EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ × ℝ}
    (hlam : ∀ t ∈ Icc 0 T, HasDerivAt lam (mayerCostateField p (z t) (u t) (lam t)) t)
    (hterm : lam T = mayerTerminalCostate) {t : ℝ} (ht : t ∈ Icc 0 T) :
    lamC (lam t) = 1 := by
  have hT_val : lamC (lam T) = 1 := by simp [hterm, mayerTerminalCostate]
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · exact hT_val
  · have hderiv : ∀ s ∈ Icc t T, HasDerivAt (fun τ ↦ lamC (lam τ)) 0 s := fun s hs ↦ by
      have h0 := hasDerivAt_zC (hlam s ⟨ht.1.trans hs.1, hs.2⟩)
      change HasDerivAt (fun τ ↦ lamC (lam τ)) (lamC (mayerCostateField p (z s) (u s) (lam s))) s
        at h0
      simpa using h0
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope (fun τ ↦ lamC (lam τ)) (fun _ ↦ 0) hlt
      (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ hderiv s (Ioo_subset_Icc_self hs))
    symm at hc
    rw [div_eq_zero_iff] at hc
    rcases hc with hsub | hden
    · linarith
    · linarith

/-- Protection switching function `ϕ_P(z, λ) = ⟪λ, g_P(z)⟫` in Eq. `\eqref{eq:phi_s}`
(`main.tex:434`). -/
noncomputable def mayerSwitchingProt (p : SIRIParams) (z lam : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  inner ℝ lam (mayerProtField p z)

/-- Vaccination switching function `ϕ_V(z, λ) = ⟪λ, g_V(z)⟫` in Eq. `\eqref{eq:phi_v}`
(`main.tex:437`). -/
noncomputable def mayerSwitchingVacc (p : SIRIParams) (z lam : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  inner ℝ lam (mayerVaccField p z)

lemma mayerSwitchingVacc_def (p : SIRIParams) (z lam : EuclideanSpace ℝ (Fin 3)) :
    mayerSwitchingVacc p z lam = inner ℝ lam (mayerVaccField p z) := by
  unfold mayerSwitchingVacc; rfl

/-- Coordinate expansion of `mayerSwitchingProt` (`main.tex:434-435`). -/
lemma mayerSwitchingProt_eq (p : SIRIParams) (z lam : EuclideanSpace ℝ (Fin 3)) :
    mayerSwitchingProt p z lam =
      -lamC lam * p.cP * (zS z + zR z) -
        (lamS lam * p.beta * zS z + lamR lam * p.betaHat * zR z) * (1 - zS z - zR z) := by
  simp only [mayerSwitchingProt, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three,
    star_trivial, dotProduct]
  change zC (mayerProtField p z) * lamC lam + zS (mayerProtField p z) * lamS lam +
    zR (mayerProtField p z) * lamR lam = _
  simp only [mayerProtField, zC_mkMayerState, zS_mkMayerState, zR_mkMayerState]
  ring

/-- Coordinate expansion of `mayerSwitchingVacc` matching Eq. `\eqref{eq:phi_v}`
(`main.tex:438`). -/
lemma mayerSwitchingVacc_eq (p : SIRIParams) (z lam : EuclideanSpace ℝ (Fin 3)) :
    mayerSwitchingVacc p z lam = (lamC lam * p.cV - lamS lam + lamR lam) * zS z := by
  simp only [mayerSwitchingVacc, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three,
    star_trivial, dotProduct]
  change zC (mayerVaccField p z) * lamC lam + zS (mayerVaccField p z) * lamS lam +
    zR (mayerVaccField p z) * lamR lam = _
  simp only [mayerVaccField, zC_mkMayerState, zS_mkMayerState, zR_mkMayerState]
  ring

lemma inner_mkMayerState_left (lam : EuclideanSpace ℝ (Fin 3)) (c s r : ℝ) :
    inner ℝ lam (mkMayerState c s r) = c * lamC lam + s * lamS lam + r * lamR lam := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three, star_trivial,
    dotProduct]
  change zC (mkMayerState c s r) * lamC lam + zS (mkMayerState c s r) * lamS lam +
    zR (mkMayerState c s r) * lamR lam = _
  simp only [zC_mkMayerState, zS_mkMayerState, zR_mkMayerState]

/-- Affine decomposition of the Pontryagin Hamiltonian in the control variables `(u_P, u_V)`
(`main.tex:432-439`). -/
theorem mayerHamiltonian_eq_affine (p : SIRIParams) (z : EuclideanSpace ℝ (Fin 3))
    (u : ℝ × ℝ) (lam : EuclideanSpace ℝ (Fin 3)) :
    mayerHamiltonian p z u lam =
      inner ℝ lam (mayerDrift p z) +
        u.1 * mayerSwitchingProt p z lam +
        u.2 * mayerSwitchingVacc p z lam := by
  simp only [mayerHamiltonian, mayerField, mayerSwitchingProt, mayerSwitchingVacc,
    inner_add_right, inner_smul_right]

/-- Bang-bang law for `u_P` when `ϕ_P > 0`: `u^*_P = u_{Pmin}` (`main.tex:445`). -/
theorem hamiltonian_min_uP_pos {p : SIRIParams} {z lam : EuclideanSpace ℝ (Fin 3)}
    {u_star : ℝ × ℝ} (hu_mem : u_star ∈ siriControlSet p)
    (hmin : ∀ u ∈ siriControlSet p, mayerHamiltonian p z u_star lam ≤ mayerHamiltonian p z u lam)
    (hphi : 0 < mayerSwitchingProt p z lam) :
    u_star.1 = p.uPMin := by
  rw [mem_siriControlSet_iff] at hu_mem
  have hcomp : (p.uPMin, u_star.2) ∈ siriControlSet p :=
    mem_siriControlSet_iff.mpr ⟨le_rfl, p.uPMin_lt_one.le, hu_mem.2.2⟩
  have hle := hmin (p.uPMin, u_star.2) hcomp
  rw [mayerHamiltonian_eq_affine, mayerHamiltonian_eq_affine] at hle
  nlinarith

/-- Bang-bang law for `u_P` when `ϕ_P < 0`: `u^*_P = 1` (`main.tex:446`). -/
theorem hamiltonian_min_uP_neg {p : SIRIParams} {z lam : EuclideanSpace ℝ (Fin 3)}
    {u_star : ℝ × ℝ} (hu_mem : u_star ∈ siriControlSet p)
    (hmin : ∀ u ∈ siriControlSet p, mayerHamiltonian p z u_star lam ≤ mayerHamiltonian p z u lam)
    (hphi : mayerSwitchingProt p z lam < 0) :
    u_star.1 = 1 := by
  rw [mem_siriControlSet_iff] at hu_mem
  have hcomp : (1, u_star.2) ∈ siriControlSet p :=
    mem_siriControlSet_iff.mpr ⟨p.uPMin_lt_one.le, le_rfl, hu_mem.2.2⟩
  have hle := hmin (1, u_star.2) hcomp
  rw [mayerHamiltonian_eq_affine, mayerHamiltonian_eq_affine] at hle
  nlinarith

/-- Bang-bang law for `u_V` when `ϕ_V < 0`: `u^*_V = u_{Vmax}` (`main.tex:453`). -/
theorem hamiltonian_min_uV_neg {p : SIRIParams} {z lam : EuclideanSpace ℝ (Fin 3)}
    {u_star : ℝ × ℝ} (hu_mem : u_star ∈ siriControlSet p)
    (hmin : ∀ u ∈ siriControlSet p, mayerHamiltonian p z u_star lam ≤ mayerHamiltonian p z u lam)
    (hphi : mayerSwitchingVacc p z lam < 0) :
    u_star.2 = p.uVMax := by
  rw [mem_siriControlSet_iff] at hu_mem
  have hcomp : (u_star.1, p.uVMax) ∈ siriControlSet p :=
    mem_siriControlSet_iff.mpr ⟨hu_mem.1, hu_mem.2.1, p.uVMax_pos.le, le_rfl⟩
  have hle := hmin (u_star.1, p.uVMax) hcomp
  rw [mayerHamiltonian_eq_affine, mayerHamiltonian_eq_affine] at hle
  nlinarith

/-- Bang-bang law for `u_V` when `ϕ_V > 0`: `u^*_V = 0` (`main.tex:454`). -/
theorem hamiltonian_min_uV_pos {p : SIRIParams} {z lam : EuclideanSpace ℝ (Fin 3)}
    {u_star : ℝ × ℝ} (hu_mem : u_star ∈ siriControlSet p)
    (hmin : ∀ u ∈ siriControlSet p, mayerHamiltonian p z u_star lam ≤ mayerHamiltonian p z u lam)
    (hphi : 0 < mayerSwitchingVacc p z lam) :
    u_star.2 = 0 := by
  rw [mem_siriControlSet_iff] at hu_mem
  have hcomp : (u_star.1, 0) ∈ siriControlSet p :=
    mem_siriControlSet_iff.mpr ⟨hu_mem.1, hu_mem.2.1, le_rfl, p.uVMax_pos.le⟩
  have hle := hmin (u_star.1, 0) hcomp
  rw [mayerHamiltonian_eq_affine, mayerHamiltonian_eq_affine] at hle
  nlinarith

/-- Pontryagin Maximum Principle extremal triple `(z, λ, u)` on `[0, T]` for Eq. `\eqref{eq:ocp}`
(`main.tex:407-423`): admissible controls in `siriControlSet p`, state trajectory solving
`ż = mayerField p (u t) (z t)` in the epidemic simplex, costate trajectory solving
`λ̇ = mayerCostateField p (z t) (u t) (λ t)` with terminal transversality
`λ(T) = mayerTerminalCostate`, and pointwise Hamiltonian minimization on `[0, T]`. -/
def IsPMPExtremal (p : SIRIParams) (T : ℝ)
    (z lam : ℝ → EuclideanSpace ℝ (Fin 3)) (u : ℝ → ℝ × ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, u t ∈ siriControlSet p) ∧
  (∀ t ∈ Icc 0 T, mkState (zS (z t)) (1 - zS (z t) - zR (z t)) (zR (z t)) ∈ siriSimplex) ∧
  (∀ t ∈ Icc 0 T, HasDerivAt z (mayerField p (u t) (z t)) t) ∧
  (∀ t ∈ Icc 0 T, HasDerivAt lam (mayerCostateField p (z t) (u t) (lam t)) t) ∧
  lam T = mayerTerminalCostate ∧
  ∀ t ∈ Icc 0 T, ∀ v ∈ siriControlSet p,
    mayerHamiltonian p (z t) (u t) (lam t) ≤ mayerHamiltonian p (z t) v (lam t)

@[simp, grind =]
lemma isPMPExtremal_iff {p : SIRIParams} {T : ℝ}
    {z lam : ℝ → EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ × ℝ} :
    IsPMPExtremal p T z lam u ↔
      (∀ t ∈ Icc 0 T, u t ∈ siriControlSet p) ∧
      (∀ t ∈ Icc 0 T, mkState (zS (z t)) (1 - zS (z t) - zR (z t)) (zR (z t)) ∈ siriSimplex) ∧
      (∀ t ∈ Icc 0 T, HasDerivAt z (mayerField p (u t) (z t)) t) ∧
      (∀ t ∈ Icc 0 T, HasDerivAt lam (mayerCostateField p (z t) (u t) (lam t)) t) ∧
      lam T = mayerTerminalCostate ∧
      ∀ t ∈ Icc 0 T, ∀ v ∈ siriControlSet p,
        mayerHamiltonian p (z t) (u t) (lam t) ≤ mayerHamiltonian p (z t) v (lam t) :=
  Iff.rfl

/-- A switching function `φ : ℝ → ℝ` is singular on `I ⊆ ℝ` if `I` is open and nonempty and `φ`
vanishes identically on `I` (`main.tex:462`). -/
def IsSingularOn (phi : ℝ → ℝ) (I : Set ℝ) : Prop :=
  IsOpen I ∧ I.Nonempty ∧ ∀ t ∈ I, phi t = 0

@[simp, grind =]
lemma isSingularOn_iff {phi : ℝ → ℝ} {I : Set ℝ} :
    IsSingularOn phi I ↔ IsOpen I ∧ I.Nonempty ∧ ∀ t ∈ I, phi t = 0 :=
  Iff.rfl

end

end Papers.arxiv_2504_08191
