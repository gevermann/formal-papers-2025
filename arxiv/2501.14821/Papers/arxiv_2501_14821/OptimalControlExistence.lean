module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregorio Diaz, Jesus Ildefonso Diaz, "A
   bang-bang optimal control for a nonlinear system modeling the Gate Control Theory of Pain",
   arXiv:2501.14821, https://arxiv.org/abs/2501.14821. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2501_14821/README.md.
-/

public import PaperLib.Optimization.Control.TrajectoryCompactness
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Papers.arxiv_2501_14821.WindUpModel

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-!
# Gate Control Theory of Pain: Optimal Control Problem and Existence of Optimal Controls

This module formalizes Section 4 (`eq:minimization`, `eq:minimization1`, and Theorem
`theo:existenceoptimalcontrol`) of Gregorio Díaz and Jesús Ildefonso Díaz, *"A bang-bang optimal
control for a nonlinear system modeling the Gate Control Theory of Pain"* (`arXiv:2501.14821`), in
Lean under standard Lean axioms.

## Main declarations

* `PainControlObjective`, `IsAdmissiblePainObjective`, `IsAdmissibleControl`: objective functional
  parameters, derivative bounds on the terminal pain cost `S`, and `L^\infty` admissible control
  predicate on `[0, t_f]`.
* `controlledTrajectory`, `controlledTrajectory_abs_T_le`: state trajectory and uniform a priori
  bound on `|V_T(t)|` across all admissible controls.
* `painCostFromTraj`, `painCost`, `bddBelow_painCost`: objective functional
  `\mathbb{J}_{V_0}(x_s)` and its uniform lower boundedness.
* `gainPairImage`, `isCompact_gainPairImage`, `exists_measurable_invGain`: compactness of the
  small-fiber synaptic gain image `\{(g_{sE}(a), g_{sT}(a)) : a \in [\underline{x_s},
  \overline{x_s}]\}` and construction of a measurable right inverse.
* `exists_optimalControl`: existence of a global optimal control `x_s^*` via four-dimensional
  control-affine augmentation and Cesari/Filippov trajectory compactness under convexity of
  `gainPairImage`.
* `convex_gainPairImage_of_proportional`, `convex_gainPairImage_bcsTanhSystem`,
  `exists_optimalControl_bcsTanhSystem`, `exists_optimalControl_bcsTanh_benchmark`: sufficient
  proportionality condition for convexity of `gainPairImage` and concrete intended-domain
  witnesses for the hyperbolic-tangent BCS system.

## Source correspondence

* Section 4 (`eq:minimization`, `eq:minimization1`, lines 783–790):
  `PainControlObjective`, `IsAdmissiblePainObjective`, `IsAdmissibleControl`,
  `controlledTrajectory`, `painCostFromTraj`, `painCost`, `bddBelow_painCost`.
* Theorem 4 (`theo:existenceoptimalcontrol`, lines 889–902):
  `gainPairImage`, `isCompact_gainPairImage`, `exists_measurable_invGain`,
  `exists_optimalControl`, `convex_gainPairImage_of_proportional`,
  `convex_gainPairImage_bcsTanhSystem`, `exists_optimalControl_bcsTanhSystem`.

## Formalization Notes

See `Papers/arxiv_2501_14821/README.md` (Notes 4 and 7) regarding the convexity hypothesis on
`gainPairImage` in `theo:existenceoptimalcontrol` and explicit `LipschitzWith` regularity on
`responseE`, `responseI`, and `responseT`.
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2501_14821

/-! ### 1. Optimal control objective and admissible controls (eq:minimization1) -/

section ObjectiveAndControls

/-- Objective functional parameters and control bounds for the Gate Control Theory optimal control
problem (`eq:minimization1`). -/
@[ext]
structure PainControlObjective where
  /-- Final time horizon `t_f > 0`. -/
  tf : ℝ
  /-- Lower bound `\underline{x_s} \ge 0` on the short-fiber control frequency `x_s`. -/
  xsMin : ℝ
  /-- Upper bound `\overline{x_s}` on the short-fiber control frequency `x_s`. -/
  xsMax : ℝ
  /-- Positive reward weight `Q > 0` on `g_{sT}(x_s)` in the running cost. -/
  Q : ℝ
  /-- Terminal pain cost function `S(V_T(t_f))`. -/
  S : ℝ → ℝ
  /-- Positive lower bound `S'_- > 0` on the derivative `S'`. -/
  dSMin : ℝ
  /-- Upper bound `S'_+` on the derivative `S'`. -/
  dSMax : ℝ

/-- Structural admissibility assumptions on `PainControlObjective`: `t_f > 0`,
`0 \le \underline{x_s} \le \overline{x_s}`, `Q > 0`, and `S \in C^1(\mathbb{R})` with
`0 < S'_- \le S'(v) \le S'_+` (`eq:minimization1`). -/
class IsAdmissiblePainObjective (obj : PainControlObjective) : Prop where
  /-- Positivity of the final time `t_f`. -/
  tf_pos : 0 < obj.tf
  /-- Nonnegativity of the lower control bound `\underline{x_s}`. -/
  xsMin_nonneg : 0 ≤ obj.xsMin
  /-- Nonemptiness of the closed control interval `[\underline{x_s}, \overline{x_s}]`. -/
  xs_le : obj.xsMin ≤ obj.xsMax
  /-- Positivity of the control reward weight `Q`. -/
  Q_pos : 0 < obj.Q
  /-- Continuous differentiability of `S` on `ℝ`. -/
  S_contDiff : ContDiff ℝ 1 obj.S
  /-- Positivity of the lower derivative bound `S'_-`. -/
  dSMin_pos : 0 < obj.dSMin
  /-- Global derivative bounds `S'_- \le S'(v) \le S'_+`. -/
  deriv_S_mem : ∀ v : ℝ, deriv obj.S v ∈ Set.Icc obj.dSMin obj.dSMax

namespace IsAdmissiblePainObjective

/-- Continuity of the terminal pain cost `S` on `ℝ`. -/
theorem S_continuous (obj : PainControlObjective) [hobj : IsAdmissiblePainObjective obj] :
    Continuous obj.S :=
  hobj.S_contDiff.continuous

/-- Strict monotonicity of the terminal pain cost `S` from `0 < S'_- \le S'(v)`. -/
theorem strictMono_S (obj : PainControlObjective) [hobj : IsAdmissiblePainObjective obj] :
    StrictMono obj.S :=
  strictMono_of_deriv_pos fun v ↦ lt_of_lt_of_le hobj.dSMin_pos (hobj.deriv_S_mem v).1

end IsAdmissiblePainObjective

/-- Admissibility of a measurable control `x_s : ℝ → ℝ` valued a.e. in
`[\underline{x_s}, \overline{x_s}]` on `[0, t_f]` (`eq:minimization1`). -/
@[expose] def IsAdmissibleControl (obj : PainControlObjective) (xs : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable xs (volume.restrict (Icc 0 obj.tf)) ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 obj.tf), xs t ∈ Set.Icc obj.xsMin obj.xsMax

/-- Definitional unfolding of `IsAdmissibleControl`. -/
theorem isAdmissibleControl_def (obj : PainControlObjective) (xs : ℝ → ℝ) :
    IsAdmissibleControl obj xs ↔
      AEStronglyMeasurable xs (volume.restrict (Icc 0 obj.tf)) ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 obj.tf), xs t ∈ Set.Icc obj.xsMin obj.xsMax :=
  Iff.rfl

/-- Characterization of `IsAdmissibleControl` in `simp`-normal form. -/
@[simp, grind =]
theorem isAdmissibleControl_iff (obj : PainControlObjective) (xs : ℝ → ℝ) :
    IsAdmissibleControl obj xs ↔
      AEStronglyMeasurable xs (volume.restrict (Icc 0 obj.tf)) ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 obj.tf), obj.xsMin ≤ xs t ∧ xs t ≤ obj.xsMax :=
  Iff.rfl

namespace IsAdmissibleControl

/-- An admissible control is nonnegative almost everywhere on `[0, t_f]`. -/
theorem ae_nonneg (obj : PainControlObjective) [hobj : IsAdmissiblePainObjective obj]
    {xs : ℝ → ℝ} (hxs : IsAdmissibleControl obj xs) :
    ∀ᵐ t ∂volume.restrict (Icc 0 obj.tf), 0 ≤ xs t :=
  hxs.2.mono fun _ ht ↦ hobj.xsMin_nonneg.trans ht.1

end IsAdmissibleControl

/-- Every constant control taking values in `[\underline{x_s}, \overline{x_s}]` is admissible. -/
theorem isAdmissibleControl_const (obj : PainControlObjective) {c : ℝ}
    (hc : c ∈ Set.Icc obj.xsMin obj.xsMax) :
    IsAdmissibleControl obj (fun _ ↦ c) :=
  ⟨aestronglyMeasurable_const, Eventually.of_forall fun _ ↦ hc⟩

/-- Unique Carathéodory state trajectory `V(t) = (V_E(t), V_I(t), V_T(t))` on `[0, t_f]` driven
by an admissible control `x_s`. -/
@[expose] noncomputable def controlledTrajectory (p : GateControlSystem)
    [hp : IsAdmissibleGateSystem p] {KE KI KT : ℝ≥0}
    (hE : LipschitzWith KE (responseE p)) (hI : LipschitzWith KI (responseI p))
    (hT : LipschitzWith KT (responseT p)) (obj : PainControlObjective)
    [hobj : IsAdmissiblePainObjective obj] (v₀ : EuclideanSpace ℝ (Fin 3))
    (xs : ℝ → ℝ) (hxs : IsAdmissibleControl obj xs) : ℝ → EuclideanSpace ℝ (Fin 3) :=
  gateTrajectory p hE hI hT hobj.tf_pos.le xs hxs.1 hxs.ae_nonneg v₀

/-- Definitional unfolding of `controlledTrajectory`. -/
theorem controlledTrajectory_def (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {KE KI KT : ℝ≥0} (hE : LipschitzWith KE (responseE p))
    (hI : LipschitzWith KI (responseI p)) (hT : LipschitzWith KT (responseT p))
    (obj : PainControlObjective) [hobj : IsAdmissiblePainObjective obj]
    (v₀ : EuclideanSpace ℝ (Fin 3)) (xs : ℝ → ℝ) (hxs : IsAdmissibleControl obj xs) :
    controlledTrajectory p hE hI hT obj v₀ xs hxs =
      gateTrajectory p hE hI hT hobj.tf_pos.le xs hxs.1 hxs.ae_nonneg v₀ :=
  rfl

/-- Initial value `controlledTrajectory ... 0 = v₀`. -/
@[simp, grind =]
theorem controlledTrajectory_zero (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {KE KI KT : ℝ≥0} (hE : LipschitzWith KE (responseE p))
    (hI : LipschitzWith KI (responseI p)) (hT : LipschitzWith KT (responseT p))
    (obj : PainControlObjective) [hobj : IsAdmissiblePainObjective obj]
    (v₀ : EuclideanSpace ℝ (Fin 3)) (xs : ℝ → ℝ) (hxs : IsAdmissibleControl obj xs) :
    controlledTrajectory p hE hI hT obj v₀ xs hxs 0 = v₀ :=
  gateTrajectory_zero p hE hI hT hobj.tf_pos.le xs hxs.1 hxs.ae_nonneg v₀

private lemma abs_add4_le (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  linarith [abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]

private lemma controlledTrajectory_coord_bound (p : GateControlSystem)
    [hp : IsAdmissibleGateSystem p] {KE KI KT : ℝ≥0}
    (hE : LipschitzWith KE (responseE p)) (hI : LipschitzWith KI (responseI p))
    (hT : LipschitzWith KT (responseT p)) (obj : PainControlObjective)
    [hobj : IsAdmissiblePainObjective obj] (v₀ : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) {τ M : ℝ} (hτ : 0 < τ) (hM : 0 ≤ M)
    (hbound : ∀ (xs : ℝ → ℝ) (hxs : IsAdmissibleControl obj xs),
      ∀ᵐ t ∂volume.restrict (Icc 0 obj.tf),
        |τ * gateField p (xs t) (controlledTrajectory p hE hI hT obj v₀ xs hxs t) i +
          controlledTrajectory p hE hI hT obj v₀ xs hxs t i| ≤ M) :
    ∀ (xs : ℝ → ℝ) (hxs : IsAdmissibleControl obj xs), ∀ t ∈ Icc 0 obj.tf,
      |controlledTrajectory p hE hI hT obj v₀ xs hxs t i| ≤ |v₀ i - M| + M := by
  intro xs hxs t ht
  let proj : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i
  have hres := abs_le_abs_sub_mul_exp_add_of_deriv_add_le hτ hM hobj.tf_pos.le
    (proj.lipschitzWith.comp_absolutelyContinuousOnInterval
      (absolutelyContinuousOnInterval_gateTrajectory p hE hI hT hobj.tf_pos.le
        xs hxs.1 hxs.ae_nonneg v₀))
    (Eventually.mono (ae_hasDerivAt_gateTrajectory p hE hI hT hobj.tf_pos.le
      xs hxs.1 hxs.ae_nonneg v₀) fun s hs ↦ proj.hasFDerivAt.comp_hasDerivAt s hs)
    (hbound xs hxs) t ht
  have hV0 : controlledTrajectory p hE hI hT obj v₀ xs hxs 0 i = v₀ i := by
    rw [controlledTrajectory_zero]
  exact hV0 ▸ hres.2

/-- Uniform a priori bound on `|V_T(t)|` over `[0, t_f]` independent of the admissible control
`x_s`. -/
theorem controlledTrajectory_abs_T_le (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {KE KI KT : ℝ≥0} (hE : LipschitzWith KE (responseE p))
    (hI : LipschitzWith KI (responseI p)) (hT : LipschitzWith KT (responseT p))
    (obj : PainControlObjective) [hobj : IsAdmissiblePainObjective obj]
    (v₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃ RT : ℝ, 0 ≤ RT ∧ ∀ (xs : ℝ → ℝ) (hxs : IsAdmissibleControl obj xs),
      ∀ t ∈ Icc 0 obj.tf,
        |controlledTrajectory p hE hI hT obj v₀ xs hxs t 2| ≤ RT := by
  obtain ⟨MST, hMST_nn, hMST⟩ := hp.gST_adm.exists_nonneg_bound
  obtain ⟨ME_resp, hME_nn, hME_resp⟩ := exists_nonneg_bound_responseE p
  obtain ⟨MI_resp, hMI_nn, hMI_resp⟩ := exists_nonneg_bound_responseI p
  let MT : ℝ := |p.vT0| + MST + |p.gLT p.xl| + ME_resp + MI_resp
  refine ⟨|v₀ 2 - MT| + MT, by positivity,
    controlledTrajectory_coord_bound p hE hI hT obj v₀ 2 hp.tauT_pos (by positivity)
      fun xs hxs ↦ ?_⟩
  filter_upwards [hxs.ae_nonneg] with t ht
  let V := controlledTrajectory p hE hI hT obj v₀ xs hxs
  rw [show p.tauT * gateField p (xs t) (V t) 2 + V t 2 =
    p.vT0 + p.gST (xs t) + p.gLT p.xl + responseE p (V t 0) - responseI p (V t 1) by
    simp only [gateField_two]; field_simp [hp.tauT_pos.ne']; ring]
  have ha := abs_sub (p.vT0 + p.gST (xs t) + p.gLT p.xl + responseE p (V t 0))
    (responseI p (V t 1))
  have hb := abs_add4_le p.vT0 (p.gST (xs t)) (p.gLT p.xl) (responseE p (V t 0))
  rw [abs_of_nonneg (hp.gST_adm.nonneg _ ht), abs_of_nonneg (responseE_nonneg p (V t 0))] at hb
  rw [abs_of_nonneg (responseI_nonneg p (V t 1))] at ha
  linarith [hMST _ ht, hME_resp (V t 0), hMI_resp (V t 1)]

private lemma controlledTrajectory_abs_E_le (p : GateControlSystem)
    [hp : IsAdmissibleGateSystem p] {KE KI KT : ℝ≥0}
    (hE : LipschitzWith KE (responseE p)) (hI : LipschitzWith KI (responseI p))
    (hT : LipschitzWith KT (responseT p)) (obj : PainControlObjective)
    [hobj : IsAdmissiblePainObjective obj] (v₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃ RE : ℝ, 0 ≤ RE ∧ ∀ (xs : ℝ → ℝ) (hxs : IsAdmissibleControl obj xs),
      ∀ t ∈ Icc 0 obj.tf,
        |controlledTrajectory p hE hI hT obj v₀ xs hxs t 0| ≤ RE := by
  obtain ⟨MSE, hMSE_nn, hMSE⟩ := hp.gSE_adm.exists_nonneg_bound
  let ME : ℝ := |p.vE0| + MSE
  refine ⟨|v₀ 0 - ME| + ME, by positivity,
    controlledTrajectory_coord_bound p hE hI hT obj v₀ 0 hp.tauE_pos (by positivity)
      fun xs hxs ↦ ?_⟩
  filter_upwards [hxs.ae_nonneg] with t ht
  let V := controlledTrajectory p hE hI hT obj v₀ xs hxs
  rw [show p.tauE * gateField p (xs t) (V t) 0 + V t 0 = p.vE0 + p.gSE (xs t) by
    simp only [gateField_zero]; field_simp [hp.tauE_pos.ne']; ring]
  have ha := abs_add_le p.vE0 (p.gSE (xs t))
  rw [abs_of_nonneg (hp.gSE_adm.nonneg _ ht)] at ha
  linarith [hMSE _ ht]

private lemma controlledTrajectory_abs_I_le (p : GateControlSystem)
    [hp : IsAdmissibleGateSystem p] {KE KI KT : ℝ≥0}
    (hE : LipschitzWith KE (responseE p)) (hI : LipschitzWith KI (responseI p))
    (hT : LipschitzWith KT (responseT p)) (obj : PainControlObjective)
    [hobj : IsAdmissiblePainObjective obj] (v₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃ RI : ℝ, 0 ≤ RI ∧ ∀ (xs : ℝ → ℝ) (hxs : IsAdmissibleControl obj xs),
      ∀ t ∈ Icc 0 obj.tf,
        |controlledTrajectory p hE hI hT obj v₀ xs hxs t 1| ≤ RI := by
  obtain ⟨MT_resp, hMT_nn, hMT_resp⟩ := exists_nonneg_bound_responseT p
  let MI : ℝ := |p.vI0| + |p.gLI p.xl| + MT_resp + |p.alphaCI * p.gCI (p.psi p.xl)|
  refine ⟨|v₀ 1 - MI| + MI, by positivity,
    controlledTrajectory_coord_bound p hE hI hT obj v₀ 1 hp.tauI_pos (by positivity)
      fun xs hxs ↦ Eventually.of_forall fun t ↦ ?_⟩
  let V := controlledTrajectory p hE hI hT obj v₀ xs hxs
  rw [show p.tauI * gateField p (xs t) (V t) 1 + V t 1 =
    p.vI0 + p.gLI p.xl + responseT p (V t 2) + p.alphaCI * p.gCI (p.psi p.xl) by
    simp only [gateField_one]; field_simp [hp.tauI_pos.ne']; ring]
  have ha := abs_add4_le p.vI0 (p.gLI p.xl) (responseT p (V t 2))
    (p.alphaCI * p.gCI (p.psi p.xl))
  rw [abs_of_nonneg (responseT_nonneg p (V t 2))] at ha
  linarith [hMT_resp (V t 2)]

/-- Objective functional `\mathbb{J}_{V_0}(x_s)` evaluated on a trajectory `V` and control `x_s`
(`eq:minimization1`). -/
@[expose] noncomputable def painCostFromTraj (p : GateControlSystem) (obj : PainControlObjective)
    (V : ℝ → EuclideanSpace ℝ (Fin 3)) (xs : ℝ → ℝ) : ℝ :=
  (∫ σ in (0 : ℝ)..obj.tf, (1 / 2 : ℝ) * (V σ 2) ^ 2 - obj.Q * p.gST (xs σ)) +
    obj.S (V obj.tf 2)

/-- Definitional unfolding of `painCostFromTraj`. -/
theorem painCostFromTraj_def (p : GateControlSystem) (obj : PainControlObjective)
    (V : ℝ → EuclideanSpace ℝ (Fin 3)) (xs : ℝ → ℝ) :
    painCostFromTraj p obj V xs =
      (∫ σ in (0 : ℝ)..obj.tf, (1 / 2 : ℝ) * (V σ 2) ^ 2 - obj.Q * p.gST (xs σ)) +
        obj.S (V obj.tf 2) :=
  rfl

/-- Evaluation formula for `painCostFromTraj` in `simp`-normal form. -/
@[simp, grind =]
theorem painCostFromTraj_apply (p : GateControlSystem) (obj : PainControlObjective)
    (V : ℝ → EuclideanSpace ℝ (Fin 3)) (xs : ℝ → ℝ) :
    painCostFromTraj p obj V xs =
      (∫ σ in (0 : ℝ)..obj.tf, (2 : ℝ)⁻¹ * (V σ 2) ^ 2 - obj.Q * p.gST (xs σ)) +
        obj.S (V obj.tf 2) := by
  rw [painCostFromTraj_def, one_div]

/-- Objective functional `\mathbb{J}_{V_0}(x_s)` evaluated on the Carathéodory trajectory of an
admissible control `x_s` (`eq:minimization1`). -/
@[expose] noncomputable def painCost (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {KE KI KT : ℝ≥0} (hE : LipschitzWith KE (responseE p))
    (hI : LipschitzWith KI (responseI p)) (hT : LipschitzWith KT (responseT p))
    (obj : PainControlObjective) [hobj : IsAdmissiblePainObjective obj]
    (v₀ : EuclideanSpace ℝ (Fin 3)) (xs : ℝ → ℝ) (hxs : IsAdmissibleControl obj xs) : ℝ :=
  painCostFromTraj p obj (controlledTrajectory p hE hI hT obj v₀ xs hxs) xs

/-- Definitional unfolding of `painCost`. -/
theorem painCost_def (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {KE KI KT : ℝ≥0} (hE : LipschitzWith KE (responseE p))
    (hI : LipschitzWith KI (responseI p)) (hT : LipschitzWith KT (responseT p))
    (obj : PainControlObjective) [hobj : IsAdmissiblePainObjective obj]
    (v₀ : EuclideanSpace ℝ (Fin 3)) (xs : ℝ → ℝ) (hxs : IsAdmissibleControl obj xs) :
    painCost p hE hI hT obj v₀ xs hxs =
      painCostFromTraj p obj (controlledTrajectory p hE hI hT obj v₀ xs hxs) xs :=
  rfl

/-- Evaluation formula for `painCost`. -/
@[simp, grind =]
theorem painCost_apply (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {KE KI KT : ℝ≥0} (hE : LipschitzWith KE (responseE p))
    (hI : LipschitzWith KI (responseI p)) (hT : LipschitzWith KT (responseT p))
    (obj : PainControlObjective) [hobj : IsAdmissiblePainObjective obj]
    (v₀ : EuclideanSpace ℝ (Fin 3)) (xs : ℝ → ℝ) (hxs : IsAdmissibleControl obj xs) :
    painCost p hE hI hT obj v₀ xs hxs =
      painCostFromTraj p obj (controlledTrajectory p hE hI hT obj v₀ xs hxs) xs :=
  rfl

private lemma intervalIntegrable_painCost_integrand (p : GateControlSystem)
    [hp : IsAdmissibleGateSystem p] (obj : PainControlObjective)
    [hobj : IsAdmissiblePainObjective obj] {V : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hV : ContinuousOn V (Icc 0 obj.tf)) {xs : ℝ → ℝ} (hxs : IsAdmissibleControl obj xs) :
    IntervalIntegrable (fun σ ↦ (1 / 2 : ℝ) * (V σ 2) ^ 2 - obj.Q * p.gST (xs σ))
      volume 0 obj.tf := by
  have hV2_cont : ContinuousOn (fun σ ↦ (1 / 2 : ℝ) * (V σ 2) ^ 2) (Icc 0 obj.tf) :=
    continuousOn_const.mul
      (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp_continuousOn hV).pow 2)
  have hi1 : IntervalIntegrable (fun σ ↦ (1 / 2 : ℝ) * (V σ 2) ^ 2) volume 0 obj.tf :=
    hV2_cont.intervalIntegrable_of_Icc hobj.tf_pos.le
  have hgST_cont : Continuous (fun x ↦ p.gST (max x 0)) :=
    hp.gST_adm.contDiffOn.continuousOn.comp_continuous (by fun_prop) (fun x ↦ le_max_right x 0)
  have hm : AEStronglyMeasurable (fun σ ↦ obj.Q * p.gST (xs σ))
      (volume.restrict (Icc 0 obj.tf)) := by
    refine (((continuous_const (y := obj.Q)).mul hgST_cont).comp_aestronglyMeasurable
      hxs.1).congr ?_
    filter_upwards [hxs.ae_nonneg] with σ hσ
    change obj.Q * p.gST (max (xs σ) 0) = obj.Q * p.gST (xs σ)
    rw [max_eq_left hσ]
  obtain ⟨MST, hMST_nn, hMST⟩ := hp.gST_adm.exists_nonneg_bound
  have hi2 : IntervalIntegrable (fun σ ↦ obj.Q * p.gST (xs σ)) volume 0 obj.tf := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hobj.tf_pos.le]
    refine (integrableOn_const (C := obj.Q * MST) (hs := measure_Icc_lt_top.ne)).mono' hm ?_
    filter_upwards [hxs.ae_nonneg] with σ hσ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hobj.Q_pos,
      abs_of_nonneg (hp.gST_adm.nonneg _ hσ)]
    exact mul_le_mul_of_nonneg_left (hMST _ hσ) hobj.Q_pos.le
  exact hi1.sub hi2

/-- The set of objective values `\mathbb{J}_{V_0}(x_s)` over all admissible controls `x_s` is
bounded below (`eq:minimization`). -/
theorem bddBelow_painCost (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {KE KI KT : ℝ≥0} (hE : LipschitzWith KE (responseE p))
    (hI : LipschitzWith KI (responseI p)) (hT : LipschitzWith KT (responseT p))
    (obj : PainControlObjective) [hobj : IsAdmissiblePainObjective obj]
    (v₀ : EuclideanSpace ℝ (Fin 3)) :
    BddBelow {J : ℝ | ∃ (xs : ℝ → ℝ) (hxs : IsAdmissibleControl obj xs),
      J = painCost p hE hI hT obj v₀ xs hxs} := by
  obtain ⟨RT, hRT_nn, hRT⟩ := controlledTrajectory_abs_T_le p hE hI hT obj v₀
  obtain ⟨MS, hMS⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hobj.S_continuous.continuousOn (s := Icc (-RT) RT))
  obtain ⟨MST, hMST_nn, hMST⟩ := hp.gST_adm.exists_nonneg_bound
  refine ⟨obj.tf * (-obj.Q * MST) - MS, ?_⟩
  rintro _ ⟨xs, hxs, rfl⟩
  let V := controlledTrajectory p hE hI hT obj v₀ xs hxs
  have hint : IntervalIntegrable (fun σ ↦ (1 / 2 : ℝ) * (V σ 2) ^ 2 - obj.Q * p.gST (xs σ))
      volume 0 obj.tf :=
    intervalIntegrable_painCost_integrand p obj
      (continuousOn_gateTrajectory p hE hI hT hobj.tf_pos.le xs hxs.1 hxs.ae_nonneg v₀) hxs
  have hint_le : obj.tf * (-obj.Q * MST) ≤
      ∫ σ in (0 : ℝ)..obj.tf, (1 / 2 : ℝ) * (V σ 2) ^ 2 - obj.Q * p.gST (xs σ) := by
    have hmono := intervalIntegral.integral_mono_ae_restrict hobj.tf_pos.le
      (intervalIntegrable_const (c := -obj.Q * MST)) hint ?_
    · simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] using hmono
    · filter_upwards [hxs.ae_nonneg] with σ hσ
      have hsq : 0 ≤ (1 / 2 : ℝ) * (V σ 2) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
      have hQ : obj.Q * p.gST (xs σ) ≤ obj.Q * MST :=
        mul_le_mul_of_nonneg_left (hMST _ hσ) hobj.Q_pos.le
      linarith
  have hVtf_mem : V obj.tf 2 ∈ Icc (-RT) RT :=
    abs_le.mp (hRT xs hxs obj.tf (right_mem_Icc.mpr hobj.tf_pos.le))
  have hS_le : -MS ≤ obj.S (V obj.tf 2) := by
    have hnorm := hMS (V obj.tf 2) hVtf_mem
    rw [Real.norm_eq_abs] at hnorm
    exact neg_le_of_abs_le hnorm
  rw [painCost_apply, painCostFromTraj_def]
  linarith

end ObjectiveAndControls

/-! ### 2. Gain image compactness, measurable selector, and Theorem 4 -/

section ExistenceOfOptimalControl

/-- Image `U_s = \{ (g_{sE}(a), g_{sT}(a)) : a \in [\underline{x_s}, \overline{x_s}] \}` of the
admissible control interval under the small-fiber synaptic gain pair. -/
@[expose] noncomputable def gainPairImage (p : GateControlSystem)
    (obj : PainControlObjective) : Set (Fin 2 → ℝ) :=
  (fun a : ℝ ↦ ![p.gSE a, p.gST a]) '' Set.Icc obj.xsMin obj.xsMax

/-- Definitional unfolding of `gainPairImage`. -/
theorem gainPairImage_def (p : GateControlSystem) (obj : PainControlObjective) :
    gainPairImage p obj = (fun a : ℝ ↦ ![p.gSE a, p.gST a]) '' Set.Icc obj.xsMin obj.xsMax :=
  rfl

/-- Membership characterization for `gainPairImage`. -/
@[simp, grind =]
theorem mem_gainPairImage_iff (p : GateControlSystem) (obj : PainControlObjective)
    (w : Fin 2 → ℝ) :
    w ∈ gainPairImage p obj ↔
      ∃ a : ℝ, obj.xsMin ≤ a ∧ a ≤ obj.xsMax ∧ ![p.gSE a, p.gST a] = w := by
  simp [gainPairImage_def, and_assoc]

/-- Compactness of `gainPairImage p obj` for an admissible Gate Control system and objective. -/
theorem isCompact_gainPairImage (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    (obj : PainControlObjective) [hobj : IsAdmissiblePainObjective obj] :
    IsCompact (gainPairImage p obj) := by
  have hcont : ContinuousOn (fun a : ℝ ↦ ![p.gSE a, p.gST a]) (Icc obj.xsMin obj.xsMax) := by
    refine continuousOn_pi.mpr fun i ↦ ?_
    have hsub : Icc obj.xsMin obj.xsMax ⊆ Ici 0 :=
      fun a ha ↦ hobj.xsMin_nonneg.trans ha.1
    fin_cases i
    · exact hp.gSE_adm.contDiffOn.continuousOn.mono hsub
    · exact hp.gST_adm.contDiffOn.continuousOn.mono hsub
  exact isCompact_Icc.image_of_continuousOn hcont

/-- Existence of a measurable right inverse `invGain : (Fin 2 → ℝ) → ℝ` on `gainPairImage p obj`
(`theo:existenceoptimalcontrol`). -/
theorem exists_measurable_invGain (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    (obj : PainControlObjective) [hobj : IsAdmissiblePainObjective obj] :
    ∃ invGain : (Fin 2 → ℝ) → ℝ, Measurable invGain ∧
      ∀ w ∈ gainPairImage p obj,
        invGain w ∈ Set.Icc obj.xsMin obj.xsMax ∧
          ![p.gSE (invGain w), p.gST (invGain w)] = w := by
  classical
  let K := Set.Icc obj.xsMin obj.xsMax
  let U := gainPairImage p obj
  have hK_comp : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let f : K → U := fun a ↦ ⟨![p.gSE a.1, p.gST a.1], a.1, a.2, rfl⟩
  have hf_cont : Continuous f := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    have hsub : K ⊆ Ici 0 := fun a ha ↦ hobj.xsMin_nonneg.trans ha.1
    fin_cases i
    · exact continuousOn_iff_continuous_domRestrict.mp
        (hp.gSE_adm.contDiffOn.continuousOn.mono hsub)
    · exact continuousOn_iff_continuous_domRestrict.mp
        (hp.gST_adm.contDiffOn.continuousOn.mono hsub)
  have hf_bij : Bijective f := by
    refine ⟨fun a₁ a₂ h ↦ ?_, fun ⟨w, a, ha, hw⟩ ↦ ⟨⟨a, ha⟩, Subtype.ext hw⟩⟩
    have hgST : p.gST a₁.1 = p.gST a₂.1 := by
      have h1 := congrArg (fun z : U ↦ z.1 1) h
      simpa [f] using h1
    exact Subtype.ext (hp.gST_adm.strictMonoOn.injOn
      (hobj.xsMin_nonneg.trans a₁.2.1) (hobj.xsMin_nonneg.trans a₂.2.1) hgST)
  let e : K ≃ U := Equiv.ofBijective f hf_bij
  have he_cont : Continuous e := hf_cont
  let h : K ≃ₜ U := he_cont.homeoOfEquivCompactToT2
  let invGain : (Fin 2 → ℝ) → ℝ := fun w ↦ if hw : w ∈ U then (h.symm ⟨w, hw⟩).1 else obj.xsMin
  have hU_meas : MeasurableSet U := (isCompact_gainPairImage p obj).isClosed.measurableSet
  have hinv_meas : Measurable invGain :=
    Measurable.dite (continuous_subtype_val.comp h.symm.continuous).measurable
      measurable_const hU_meas
  refine ⟨invGain, hinv_meas, fun w hw ↦ ?_⟩
  have hinv_eq : invGain w = (h.symm ⟨w, hw⟩).1 := dite_eq_left_of_eq_true (eq_true hw)
  rw [hinv_eq]
  refine ⟨(h.symm ⟨w, hw⟩).2, ?_⟩
  have happ : (e (h.symm ⟨w, hw⟩)).1 = w := congrArg Subtype.val (h.apply_symm_apply ⟨w, hw⟩)
  simpa [e, f] using happ

private lemma continuous_toLp_four :
    Continuous (fun z : ℝ × ℝ × ℝ × ℝ ↦ (WithLp.toLp 2 ![z.1, z.2.1, z.2.2.1, z.2.2.2] :
      EuclideanSpace ℝ (Fin 4))) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_fst
  · exact continuous_fst.comp continuous_snd
  · exact continuous_fst.comp (continuous_snd.comp continuous_snd)
  · exact continuous_snd.comp (continuous_snd.comp continuous_snd)

private lemma euclideanSpace_four_norm_le_sum_abs (w : EuclideanSpace ℝ (Fin 4)) :
    ‖w‖ ≤ |w 0| + |w 1| + |w 2| + |w 3| := by
  have hsq : ‖w‖ ^ 2 ≤ (|w 0| + |w 1| + |w 2| + |w 3|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, ← sq_abs (w 0), ← sq_abs (w 1),
      ← sq_abs (w 2), ← sq_abs (w 3)]
    nlinarith [abs_nonneg (w 0), abs_nonneg (w 1), abs_nonneg (w 2), abs_nonneg (w 3)]
  exact (sq_le_sq₀ (norm_nonneg w) (by positivity)).mp hsq

private noncomputable def augDrift (p : GateControlSystem)
    (Y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2
    ![ -(Y 0 - p.vE0) / p.tauE,
       (-(Y 1 - p.vI0) + p.gLI p.xl + responseT p (Y 2) +
         p.alphaCI * p.gCI (p.psi p.xl)) / p.tauI,
       (-(Y 2 - p.vT0) + p.gLT p.xl + responseE p (Y 0) - responseI p (Y 1)) / p.tauT,
       (1 / 2 : ℝ) * (Y 2) ^ 2 ]

private noncomputable def augCtrl (p : GateControlSystem) (obj : PainControlObjective)
    (k : Fin 2) (_ : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  ![WithLp.toLp 2 ![1 / p.tauE, 0, 0, 0], WithLp.toLp 2 ![0, 0, 1 / p.tauT, -obj.Q]] k

private lemma continuous_augDrift (p : GateControlSystem) [hp : IsAdmissibleGateSystem p] :
    Continuous (augDrift p) := by
  have hE_cont : Continuous (responseE p) :=
    (hp.gET_adm.contDiffOn.continuousOn.comp_continuous hp.fE_adm.continuous
      hp.fE_adm.nonneg).congr fun v ↦ (responseE_apply p v).symm
  have hI_cont : Continuous (responseI p) :=
    (hp.gIT_adm.contDiffOn.continuousOn.comp_continuous hp.fI_adm.continuous
      hp.fI_adm.nonneg).congr fun v ↦ (responseI_apply p v).symm
  have hT_cont : Continuous (responseT p) :=
    (hp.gDI_adm.contDiffOn.continuousOn.comp_continuous
      (hp.varphi_adm.contDiff.continuous.comp hp.fT_adm.continuous)
      fun v ↦ hp.varphi_adm.nonneg_of_nonneg (hp.fT_adm.nonneg v)).congr
      fun v ↦ (responseT_apply p v).symm
  have hc : ∀ i : Fin 4, Continuous (fun Y : EuclideanSpace ℝ (Fin 4) ↦ Y i) :=
    fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) i
  refine continuous_toLp_four.comp
    (Continuous.prodMk ?_ (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)))
  · exact ((hc 0).sub continuous_const).neg.div_const p.tauE
  · exact (((((hc 1).sub continuous_const).neg.add continuous_const).add
      (hT_cont.comp (hc 2))).add continuous_const).div_const p.tauI
  · exact (((((hc 2).sub continuous_const).neg.add continuous_const).add
      (hE_cont.comp (hc 0))).sub (hI_cont.comp (hc 1))).div_const p.tauT
  · exact continuous_const.mul ((hc 2).pow 2)

private noncomputable def augTraj (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {KE KI KT : ℝ≥0} (hE : LipschitzWith KE (responseE p))
    (hI : LipschitzWith KI (responseI p)) (hT : LipschitzWith KT (responseT p))
    (obj : PainControlObjective) [hobj : IsAdmissiblePainObjective obj]
    (v₀ : EuclideanSpace ℝ (Fin 3)) (xs : ℝ → ℝ) (hxs : IsAdmissibleControl obj xs)
    (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  let V := controlledTrajectory p hE hI hT obj v₀ xs hxs
  WithLp.toLp 2
    ![V t 0, V t 1, V t 2,
      ∫ σ in (0 : ℝ)..t, (1 / 2 : ℝ) * (V σ 2) ^ 2 - obj.Q * p.gST (xs σ)]

private lemma continuousOn_augTraj (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {KE KI KT : ℝ≥0} (hE : LipschitzWith KE (responseE p))
    (hI : LipschitzWith KI (responseI p)) (hT : LipschitzWith KT (responseT p))
    (obj : PainControlObjective) [hobj : IsAdmissiblePainObjective obj]
    (v₀ : EuclideanSpace ℝ (Fin 3)) (xs : ℝ → ℝ) (hxs : IsAdmissibleControl obj xs) :
    ContinuousOn (augTraj p hE hI hT obj v₀ xs hxs) (Icc 0 obj.tf) := by
  let V := controlledTrajectory p hE hI hT obj v₀ xs hxs
  have hV_cont : ContinuousOn V (Icc 0 obj.tf) :=
    continuousOn_gateTrajectory p hE hI hT hobj.tf_pos.le xs hxs.1 hxs.ae_nonneg v₀
  have hint := intervalIntegrable_painCost_integrand p obj hV_cont hxs
  have hZ_cont : ContinuousOn
      (fun t ↦ ∫ σ in (0 : ℝ)..t, (1 / 2 : ℝ) * (V σ 2) ^ 2 - obj.Q * p.gST (xs σ))
      (Icc 0 obj.tf) := by
    have hprim := intervalIntegral.continuousOn_primitive_Icc
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hobj.tf_pos.le).mp hint)
    refine hprim.congr fun t ht ↦ ?_
    rw [intervalIntegral.integral_of_le ht.1, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hc : ∀ i : Fin 3, ContinuousOn (fun t ↦ V t i) (Icc 0 obj.tf) :=
    fun i ↦ (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp_continuousOn hV_cont
  exact continuous_toLp_four.comp_continuousOn
    ((hc 0).prodMk ((hc 1).prodMk ((hc 2).prodMk hZ_cont)))

private lemma augField_eq_gateField_and_cost (p : GateControlSystem) (obj : PainControlObjective)
    (v : EuclideanSpace ℝ (Fin 3)) (Y : EuclideanSpace ℝ (Fin 4))
    (hv0 : Y 0 = v 0) (hv1 : Y 1 = v 1) (hv2 : Y 2 = v 2) (xs : ℝ) :
    let G := augDrift p Y + ∑ k : Fin 2, ![p.gSE xs, p.gST xs] k • augCtrl p obj k Y
    G 0 = gateField p xs v 0 ∧ G 1 = gateField p xs v 1 ∧ G 2 = gateField p xs v 2 ∧
      G 3 = (1 / 2 : ℝ) * (v 2) ^ 2 - obj.Q * p.gST xs := by
  intro G
  have hG : ∀ i : Fin 4, G i = augDrift p Y i +
      p.gSE xs * augCtrl p obj 0 Y i + p.gST xs * augCtrl p obj 1 Y i := fun i ↦ by
    simp only [G, PiLp.add_apply, Fin.sum_univ_two, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hG 0, gateField_zero]
    change -(Y 0 - p.vE0) / p.tauE + p.gSE xs * (1 / p.tauE) + p.gST xs * 0 =
      (-(v 0 - p.vE0) + p.gSE xs) / p.tauE
    rw [hv0]; ring
  · rw [hG 1, gateField_one]
    change (-(Y 1 - p.vI0) + p.gLI p.xl + responseT p (Y 2) +
        p.alphaCI * p.gCI (p.psi p.xl)) / p.tauI + p.gSE xs * 0 + p.gST xs * 0 =
      (-(v 1 - p.vI0) + p.gLI p.xl + responseT p (v 2) +
        p.alphaCI * p.gCI (p.psi p.xl)) / p.tauI
    rw [hv1, hv2]; ring
  · rw [hG 2, gateField_two]
    change (-(Y 2 - p.vT0) + p.gLT p.xl + responseE p (Y 0) - responseI p (Y 1)) / p.tauT +
        p.gSE xs * 0 + p.gST xs * (1 / p.tauT) =
      (-(v 2 - p.vT0) + p.gST xs + p.gLT p.xl + responseE p (v 0) - responseI p (v 1)) / p.tauT
    rw [hv0, hv1, hv2]; ring
  · rw [hG 3]
    change (1 / 2 : ℝ) * (Y 2) ^ 2 + p.gSE xs * 0 + p.gST xs * (-obj.Q) =
      (1 / 2 : ℝ) * (v 2) ^ 2 - obj.Q * p.gST xs
    rw [hv2]; ring

private lemma integrableOn_augField (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    (obj : PainControlObjective) [hobj : IsAdmissiblePainObjective obj]
    {Y : ℝ → EuclideanSpace ℝ (Fin 4)} (hY_cont : ContinuousOn Y (Icc 0 obj.tf))
    {u : ℝ → Fin 2 → ℝ} (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 obj.tf)))
    (hu_mem : ∀ᵐ s ∂volume.restrict (Icc 0 obj.tf), u s ∈ gainPairImage p obj) :
    IntegrableOn
      (fun s ↦ augDrift p (Y s) + ∑ k : Fin 2, u s k • augCtrl p obj k (Y s))
      (Icc 0 obj.tf) := by
  have hdrift_cont : ContinuousOn (fun s ↦ augDrift p (Y s)) (Icc 0 obj.tf) :=
    (continuous_augDrift p).comp_continuousOn hY_cont
  have hdrift_int : IntegrableOn (fun s ↦ augDrift p (Y s)) (Icc 0 obj.tf) :=
    hdrift_cont.integrableOn_Icc
  obtain ⟨R_U, hR_U⟩ := (isCompact_gainPairImage p obj).isBounded.subset_closedBall
    (0 : Fin 2 → ℝ)
  have hu_bdd : ∀ᵐ s ∂volume.restrict (Icc 0 obj.tf), ‖u s‖ ≤ max R_U 0 := by
    filter_upwards [hu_mem] with s hs
    exact (dist_zero_right (u s) ▸ Metric.mem_closedBall.mp (hR_U hs)).trans (le_max_left R_U 0)
  have hctrl_int : ∀ k : Fin 2,
      IntegrableOn (fun s ↦ u s k • augCtrl p obj k (Y s)) (Icc 0 obj.tf) := fun k ↦ by
    let c := augCtrl p obj k 0
    have hconst : (fun s ↦ u s k • augCtrl p obj k (Y s)) = fun s ↦ u s k • c := by
      ext s i; simp [augCtrl, c]
    rw [hconst]
    have hm : AEStronglyMeasurable (fun s ↦ u s k • c) (volume.restrict (Icc 0 obj.tf)) :=
      ((continuous_apply k).comp_aestronglyMeasurable hu_meas).smul aestronglyMeasurable_const
    refine (integrableOn_const (C := max R_U 0 * ‖c‖)
      (hs := measure_Icc_lt_top.ne)).mono' hm ?_
    filter_upwards [hu_bdd] with s hsu
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm (u s) k).trans hsu) (norm_nonneg _)
  rw [show (fun s ↦ augDrift p (Y s) + ∑ k : Fin 2, u s k • augCtrl p obj k (Y s)) =
    fun s ↦ augDrift p (Y s) + (u s 0 • augCtrl p obj 0 (Y s) +
      u s 1 • augCtrl p obj 1 (Y s)) by ext s; simp [Fin.sum_univ_two]]
  exact hdrift_int.add ((hctrl_int 0).add (hctrl_int 1))

private lemma augTraj_eq_add_intervalIntegral (p : GateControlSystem)
    [hp : IsAdmissibleGateSystem p] {KE KI KT : ℝ≥0}
    (hE : LipschitzWith KE (responseE p)) (hI : LipschitzWith KI (responseI p))
    (hT : LipschitzWith KT (responseT p)) (obj : PainControlObjective)
    [hobj : IsAdmissiblePainObjective obj] (v₀ : EuclideanSpace ℝ (Fin 3))
    (xs : ℝ → ℝ) (hxs : IsAdmissibleControl obj xs)
    (hu_meas : AEStronglyMeasurable (fun s ↦ ![p.gSE (xs s), p.gST (xs s)])
      (volume.restrict (Icc 0 obj.tf)))
    (hu_mem : ∀ᵐ s ∂volume.restrict (Icc 0 obj.tf),
      ![p.gSE (xs s), p.gST (xs s)] ∈ gainPairImage p obj) :
    let Y := augTraj p hE hI hT obj v₀ xs hxs
    let u : ℝ → Fin 2 → ℝ := fun s ↦ ![p.gSE (xs s), p.gST (xs s)]
    ∀ t ∈ Icc 0 obj.tf,
      Y t = Y 0 +
        ∫ s in (0 : ℝ)..t, (augDrift p (Y s) + ∑ k : Fin 2, u s k • augCtrl p obj k (Y s)) := by
  intro Y u t ht
  let V := controlledTrajectory p hE hI hT obj v₀ xs hxs
  let G : ℝ → EuclideanSpace ℝ (Fin 4) :=
    fun s ↦ augDrift p (Y s) + ∑ k : Fin 2, u s k • augCtrl p obj k (Y s)
  have hG_int : IntegrableOn G (Icc 0 obj.tf) :=
    integrableOn_augField p obj (continuousOn_augTraj p hE hI hT obj v₀ xs hxs) hu_meas hu_mem
  have hG_ii : IntervalIntegrable G volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hG_int.mono_set (Icc_subset_Icc_right ht.2))
  have hV_int : IntervalIntegrable (fun s ↦ gateField p (xs s) (V s)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (((isCaratheodoryLipschitzOn_gateField p hE hI hT hobj.tf_pos.le xs hxs.1
        hxs.ae_nonneg).integrableOn_comp
        (continuousOn_gateTrajectory p hE hI hT hobj.tf_pos.le xs hxs.1
          hxs.ae_nonneg v₀)).mono_set (Icc_subset_Icc_right ht.2))
  have hV_eq : V t = v₀ + ∫ s in (0 : ℝ)..t, gateField p (xs s) (V s) :=
    gateTrajectory_eq_add_intervalIntegral p hE hI hT hobj.tf_pos.le xs
      hxs.1 hxs.ae_nonneg v₀ ht
  have hV_init : ∀ i : Fin 3, V 0 i = v₀ i := fun i ↦
    congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z i)
      (controlledTrajectory_zero p hE hI hT obj v₀ xs hxs)
  have hcoord : ∀ s, G s 0 = gateField p (xs s) (V s) 0 ∧
      G s 1 = gateField p (xs s) (V s) 1 ∧
      G s 2 = gateField p (xs s) (V s) 2 ∧
      G s 3 = (1 / 2 : ℝ) * (V s 2) ^ 2 - obj.Q * p.gST (xs s) :=
    fun s ↦ augField_eq_gateField_and_cost p obj (V s) (Y s) rfl rfl rfl (xs s)
  refine PiLp.ext fun i ↦ ?_
  have hproj4 : (∫ s in (0 : ℝ)..t, G s) i = ∫ s in (0 : ℝ)..t, G s i :=
    ((PiLp.proj 2 (fun _ : Fin 4 ↦ ℝ) i :
      EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).intervalIntegral_comp_comm hG_ii).symm
  rw [PiLp.add_apply, hproj4]
  fin_cases i
  · dsimp only
    have hYt : Y t ⟨0, by decide⟩ = V t 0 := rfl
    have hY0 : Y 0 ⟨0, by decide⟩ = V 0 0 := rfl
    have hG0 : ∀ s, G s ⟨0, by decide⟩ = gateField p (xs s) (V s) 0 := fun s ↦ (hcoord s).1
    have hproj3 : (∫ s in (0 : ℝ)..t, gateField p (xs s) (V s)) 0 =
        ∫ s in (0 : ℝ)..t, gateField p (xs s) (V s) 0 :=
      ((PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0 :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).intervalIntegral_comp_comm hV_int).symm
    rw [hYt, hY0, hV_init 0]; simp_rw [hG0]
    rw [← hproj3, ← PiLp.add_apply, ← hV_eq]
  · dsimp only
    have hYt : Y t ⟨1, by decide⟩ = V t 1 := rfl
    have hY0 : Y 0 ⟨1, by decide⟩ = V 0 1 := rfl
    have hG1 : ∀ s, G s ⟨1, by decide⟩ = gateField p (xs s) (V s) 1 := fun s ↦ (hcoord s).2.1
    have hproj3 : (∫ s in (0 : ℝ)..t, gateField p (xs s) (V s)) 1 =
        ∫ s in (0 : ℝ)..t, gateField p (xs s) (V s) 1 :=
      ((PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 1 :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).intervalIntegral_comp_comm hV_int).symm
    rw [hYt, hY0, hV_init 1]; simp_rw [hG1]
    rw [← hproj3, ← PiLp.add_apply, ← hV_eq]
  · dsimp only
    have hYt : Y t ⟨2, by decide⟩ = V t 2 := rfl
    have hY0 : Y 0 ⟨2, by decide⟩ = V 0 2 := rfl
    have hG2 : ∀ s, G s ⟨2, by decide⟩ = gateField p (xs s) (V s) 2 := fun s ↦ (hcoord s).2.2.1
    have hproj3 : (∫ s in (0 : ℝ)..t, gateField p (xs s) (V s)) 2 =
        ∫ s in (0 : ℝ)..t, gateField p (xs s) (V s) 2 :=
      ((PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2 :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).intervalIntegral_comp_comm hV_int).symm
    rw [hYt, hY0, hV_init 2]; simp_rw [hG2]
    rw [← hproj3, ← PiLp.add_apply, ← hV_eq]
  · dsimp only
    have hYt : Y t ⟨3, by decide⟩ =
        ∫ σ in (0 : ℝ)..t, (1 / 2 : ℝ) * (V σ 2) ^ 2 - obj.Q * p.gST (xs σ) := rfl
    have hY0 : Y 0 ⟨3, by decide⟩ = 0 := by simp [Y, augTraj]
    have hG3 : ∀ s, G s ⟨3, by decide⟩ =
        (1 / 2 : ℝ) * (V s 2) ^ 2 - obj.Q * p.gST (xs s) := fun s ↦ (hcoord s).2.2.2
    rw [hYt, hY0, zero_add]; simp_rw [hG3]

/-- **Existence of an optimal control (`theo:existenceoptimalcontrol`)**: if the two-dimensional
small-fiber synaptic gain image `gainPairImage p obj` is convex, then there exists an admissible
control `x_s^*` minimizing `painCost` over all admissible controls. -/
theorem exists_optimalControl (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {KE KI KT : ℝ≥0} (hE : LipschitzWith KE (responseE p))
    (hI : LipschitzWith KI (responseI p)) (hT : LipschitzWith KT (responseT p))
    (obj : PainControlObjective) [hobj : IsAdmissiblePainObjective obj]
    (hconv : Convex ℝ (gainPairImage p obj)) (v₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃ (xs_star : ℝ → ℝ) (hxs_star : IsAdmissibleControl obj xs_star),
      ∀ (xs : ℝ → ℝ) (hxs : IsAdmissibleControl obj xs),
        painCost p hE hI hT obj v₀ xs_star hxs_star ≤ painCost p hE hI hT obj v₀ xs hxs := by
  let J_set : Set ℝ :=
    {J : ℝ | ∃ (xs : ℝ → ℝ) (hxs : IsAdmissibleControl obj xs),
      J = painCost p hE hI hT obj v₀ xs hxs}
  have hxs₀ : IsAdmissibleControl obj (fun _ ↦ obj.xsMin) :=
    isAdmissibleControl_const obj (left_mem_Icc.mpr hobj.xs_le)
  have hJ_ne : J_set.Nonempty :=
    ⟨painCost p hE hI hT obj v₀ _ hxs₀, _, hxs₀, rfl⟩
  have hJ_bdd : BddBelow J_set := bddBelow_painCost p hE hI hT obj v₀
  obtain ⟨J_seq, -, hJ_tend, hJ_mem⟩ := exists_seq_tendsto_sInf hJ_ne hJ_bdd
  have hJ_mem' : ∀ n, ∃ (xs : ℝ → ℝ) (hxs : IsAdmissibleControl obj xs),
      J_seq n = painCost p hE hI hT obj v₀ xs hxs := hJ_mem
  choose xs_seq hxs_seq hJ_eq using hJ_mem'
  have hgSE_cont : Continuous (fun x ↦ p.gSE (max x 0)) :=
    hp.gSE_adm.contDiffOn.continuousOn.comp_continuous (by fun_prop) (fun x ↦ le_max_right x 0)
  have hgST_cont : Continuous (fun x ↦ p.gST (max x 0)) :=
    hp.gST_adm.contDiffOn.continuousOn.comp_continuous (by fun_prop) (fun x ↦ le_max_right x 0)
  let u_seq : ℕ → ℝ → Fin 2 → ℝ := fun j s ↦ ![p.gSE (xs_seq j s), p.gST (xs_seq j s)]
  have hu_meas : ∀ j, AEStronglyMeasurable (u_seq j) (volume.restrict (Icc 0 obj.tf)) := by
    intro j
    rw [aestronglyMeasurable_iff_aemeasurable, aemeasurable_pi_iff]
    intro k
    fin_cases k
    · refine (hgSE_cont.measurable.comp_aemeasurable (hxs_seq j).1.aemeasurable).congr ?_
      filter_upwards [(hxs_seq j).ae_nonneg] with s hs
      simp [u_seq, max_eq_left hs]
    · refine (hgST_cont.measurable.comp_aemeasurable (hxs_seq j).1.aemeasurable).congr ?_
      filter_upwards [(hxs_seq j).ae_nonneg] with s hs
      simp [u_seq, max_eq_left hs]
  have hu_mem : ∀ j, ∀ᵐ s ∂volume.restrict (Icc 0 obj.tf),
      u_seq j s ∈ gainPairImage p obj := fun j ↦
    (hxs_seq j).2.mono fun s hs ↦ ⟨xs_seq j s, hs, rfl⟩
  let Y_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin 4) :=
    fun j t ↦ augTraj p hE hI hT obj v₀ (xs_seq j) (hxs_seq j) t
  have hY_bdd : ∃ R, ∀ j, ∀ t ∈ Icc 0 obj.tf, ‖Y_seq j t‖ ≤ R := by
    obtain ⟨RE, hRE_nn, hRE⟩ := controlledTrajectory_abs_E_le p hE hI hT obj v₀
    obtain ⟨RI, hRI_nn, hRI⟩ := controlledTrajectory_abs_I_le p hE hI hT obj v₀
    obtain ⟨RT, hRT_nn, hRT⟩ := controlledTrajectory_abs_T_le p hE hI hT obj v₀
    obtain ⟨MST, hMST_nn, hMST⟩ := hp.gST_adm.exists_nonneg_bound
    let M_run : ℝ := (1 / 2 : ℝ) * RT ^ 2 + obj.Q * MST
    have hM_run_nn : 0 ≤ M_run :=
      add_nonneg (mul_nonneg (by norm_num) (sq_nonneg RT)) (mul_nonneg hobj.Q_pos.le hMST_nn)
    refine ⟨RE + RI + RT + obj.tf * M_run, fun j t ht ↦ ?_⟩
    let Vj := controlledTrajectory p hE hI hT obj v₀ (xs_seq j) (hxs_seq j)
    have hint_j : IntervalIntegrable
        (fun σ ↦ (1 / 2 : ℝ) * (Vj σ 2) ^ 2 - obj.Q * p.gST (xs_seq j σ)) volume 0 obj.tf :=
      intervalIntegrable_painCost_integrand p obj
        (continuousOn_gateTrajectory p hE hI hT hobj.tf_pos.le (xs_seq j) (hxs_seq j).1
          (hxs_seq j).ae_nonneg v₀) (hxs_seq j)
    have hZ_abs : |Y_seq j t 3| ≤ obj.tf * M_run := by
      have hsub : Icc 0 t ⊆ Icc 0 obj.tf := Icc_subset_Icc_right ht.2
      have h_it1 : IntervalIntegrable
          (fun σ ↦ |(1 / 2 : ℝ) * (Vj σ 2) ^ 2 - obj.Q * p.gST (xs_seq j σ)|) volume 0 t :=
        (hint_j.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hobj.tf_pos.le ▸ ht))).abs
      have hmono := intervalIntegral.integral_mono_ae_restrict ht.1 h_it1
        (intervalIntegrable_const (c := M_run)) ((ae_restrict_iff' measurableSet_Icc).mpr ?_)
      · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
        have h1 : |Y_seq j t 3| ≤ t * M_run :=
          (intervalIntegral.abs_integral_le_integral_abs ht.1).trans hmono
        exact h1.trans (mul_le_mul_of_nonneg_right ht.2 hM_run_nn)
      · filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
          (ae_restrict_of_ae_restrict_of_subset hsub (hxs_seq j).ae_nonneg)] with σ hσ hσt
        have hσ_nn : 0 ≤ xs_seq j σ := hσ hσt
        have hmem : σ ∈ Icc 0 obj.tf := hsub hσt
        have hVσ : |Vj σ 2| ≤ RT := hRT (xs_seq j) (hxs_seq j) σ hmem
        have hsq : (Vj σ 2) ^ 2 ≤ RT ^ 2 := by
          nlinarith [abs_nonneg (Vj σ 2), sq_abs (Vj σ 2)]
        have ha := abs_sub ((1 / 2 : ℝ) * (Vj σ 2) ^ 2) (obj.Q * p.gST (xs_seq j σ))
        rw [abs_of_nonneg (mul_nonneg (by norm_num) (sq_nonneg (Vj σ 2))),
          abs_of_nonneg (mul_nonneg hobj.Q_pos.le (hp.gST_adm.nonneg _ hσ_nn))] at ha
        dsimp only [M_run]
        linarith [hMST _ hσ_nn, mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 1 / 2),
          mul_le_mul_of_nonneg_left (hMST _ hσ_nn) hobj.Q_pos.le]
    have h0 : |Y_seq j t 0| ≤ RE := hRE (xs_seq j) (hxs_seq j) t ht
    have h1 : |Y_seq j t 1| ≤ RI := hRI (xs_seq j) (hxs_seq j) t ht
    have h2 : |Y_seq j t 2| ≤ RT := hRT (xs_seq j) (hxs_seq j) t ht
    exact (euclideanSpace_four_norm_le_sum_abs (Y_seq j t)).trans (by linarith)
  have hY_eq : ∀ j, ∀ t ∈ Icc 0 obj.tf, Y_seq j t = Y_seq j 0 +
      ∫ s in (0 : ℝ)..t,
        (augDrift p (Y_seq j s) + ∑ k : Fin 2, u_seq j s k • augCtrl p obj k (Y_seq j s)) :=
    fun j t ht ↦ augTraj_eq_add_intervalIntegral p hE hI hT obj v₀ (xs_seq j) (hxs_seq j)
      (hu_meas j) (hu_mem j) t ht
  obtain ⟨φ, Y_lim, u_lim, hφ, hu_lim_meas, hu_lim_mem, hY_lim_ac, hY_lim_unif, hY_lim_eq⟩ :=
    Dynamics.exists_subseq_tendstoUniformlyOn_controlAffine hobj.tf_pos
      (isCompact_gainPairImage p obj) hconv (continuous_augDrift p)
      (fun _ ↦ continuous_const) hu_meas hu_mem hY_bdd hY_eq
  obtain ⟨invGain, hinv_meas, hinv_spec⟩ := exists_measurable_invGain p obj
  let xs_star : ℝ → ℝ := invGain ∘ u_lim
  have hxs_star : IsAdmissibleControl obj xs_star :=
    ⟨(hinv_meas.comp_aemeasurable hu_lim_meas.aemeasurable).aestronglyMeasurable,
      hu_lim_mem.mono fun t ht ↦ (hinv_spec (u_lim t) ht).1⟩
  have hu_lim_eq : ∀ᵐ t ∂volume.restrict (Icc 0 obj.tf),
      u_lim t 0 = p.gSE (xs_star t) ∧ u_lim t 1 = p.gST (xs_star t) := by
    filter_upwards [hu_lim_mem] with t ht
    have hpair := (hinv_spec (u_lim t) ht).2
    exact ⟨(congrArg (fun z : Fin 2 → ℝ ↦ z 0) hpair).symm,
      (congrArg (fun z : Fin 2 → ℝ ↦ z 1) hpair).symm⟩
  let W : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ WithLp.toLp 2 ![Y_lim t 0, Y_lim t 1, Y_lim t 2]
  have hY0_lim : Y_lim 0 = WithLp.toLp 2 ![v₀ 0, v₀ 1, v₀ 2, 0] := by
    have htend := hY_lim_unif.tendsto_at (left_mem_Icc.mpr hobj.tf_pos.le)
    have hconst : (fun r ↦ Y_seq (φ r) 0) = fun _ ↦ WithLp.toLp 2 ![v₀ 0, v₀ 1, v₀ 2, 0] := by
      ext r i
      have hV0 := controlledTrajectory_zero p hE hI hT obj v₀ (xs_seq (φ r)) (hxs_seq (φ r))
      fin_cases i
      · exact congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) hV0
      · exact congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) hV0
      · exact congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) hV0
      · simp [Y_seq, augTraj]
    rw [hconst] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  let L3 : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun Y ↦ WithLp.toLp 2 ![Y 0, Y 1, Y 2]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp
      cont := by
        have hc : ∀ i : Fin 4, Continuous (fun Y : EuclideanSpace ℝ (Fin 4) ↦ Y i) :=
          fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) i
        exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
          (continuous_pi fun i ↦ by fin_cases i <;> exact hc _) }
  have hW_ac : AbsolutelyContinuousOnInterval W 0 obj.tf :=
    L3.lipschitzWith.comp_absolutelyContinuousOnInterval hY_lim_ac
  let G_lim : ℝ → EuclideanSpace ℝ (Fin 4) :=
    fun s ↦ augDrift p (Y_lim s) + ∑ k : Fin 2, u_lim s k • augCtrl p obj k (Y_lim s)
  have hY_lim_cont : ContinuousOn Y_lim (Icc 0 obj.tf) :=
    uIcc_of_le hobj.tf_pos.le ▸ hY_lim_ac.continuousOn
  have hG_lim_int : IntegrableOn G_lim (Icc 0 obj.tf) :=
    integrableOn_augField p obj hY_lim_cont hu_lim_meas hu_lim_mem
  have hY_lim_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 obj.tf), HasDerivAt Y_lim (G_lim t) t :=
    ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hobj.tf_pos.le hG_lim_int).mpr hY_lim_eq).2
  have hW_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 obj.tf),
      HasDerivAt W (gateField p (xs_star t) (W t)) t := by
    filter_upwards [hY_lim_deriv, hu_lim_eq] with t ht hut
    refine (L3.hasFDerivAt.comp_hasDerivAt t ht).congr_deriv ?_
    have hu_pair : u_lim t = ![p.gSE (xs_star t), p.gST (xs_star t)] := by
      ext k; fin_cases k <;> simp [hut.1, hut.2]
    have hG_eq := augField_eq_gateField_and_cost p obj (W t) (Y_lim t) rfl rfl rfl (xs_star t)
    rw [← hu_pair] at hG_eq
    ext i
    fin_cases i
    · exact hG_eq.1
    · exact hG_eq.2.1
    · exact hG_eq.2.2.1
  have hW0 : W 0 = v₀ := by
    ext i
    fin_cases i <;> simp [W, hY0_lim]
  obtain ⟨V_uniq, _, hV_uniq0, hV_uniq_d, hV_uniq⟩ :=
    existsUnique_gateTrajectory p hE hI hT hobj.tf_pos.le xs_star hxs_star.1 hxs_star.ae_nonneg v₀
  let V_star := controlledTrajectory p hE hI hT obj v₀ xs_star hxs_star
  have hW_eq_Vstar : EqOn W V_star (Icc 0 obj.tf) := by
    have h1 := hV_uniq W hW_ac hW0 hW_deriv
    have h2 := hV_uniq V_star
      (absolutelyContinuousOnInterval_gateTrajectory p hE hI hT hobj.tf_pos.le
        xs_star hxs_star.1 hxs_star.ae_nonneg v₀)
      (controlledTrajectory_zero p hE hI hT obj v₀ xs_star hxs_star)
      (ae_hasDerivAt_gateTrajectory p hE hI hT hobj.tf_pos.le
        xs_star hxs_star.1 hxs_star.ae_nonneg v₀)
    exact fun t ht ↦ (h1 ht).trans (h2 ht).symm
  have hY3_tf : Y_lim obj.tf 3 =
      ∫ σ in (0 : ℝ)..obj.tf, (1 / 2 : ℝ) * (V_star σ 2) ^ 2 - obj.Q * p.gST (xs_star σ) := by
    have hG_ii := (intervalIntegrable_iff_integrableOn_Icc_of_le hobj.tf_pos.le).mpr hG_lim_int
    have h3_eq : Y_lim obj.tf 3 = (Y_lim 0 + ∫ s in (0 : ℝ)..obj.tf, G_lim s) 3 :=
      congrArg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 3)
        (hY_lim_eq obj.tf (right_mem_Icc.mpr hobj.tf_pos.le))
    have hproj3 : (∫ s in (0 : ℝ)..obj.tf, G_lim s) 3 = ∫ s in (0 : ℝ)..obj.tf, G_lim s 3 :=
      ((PiLp.proj 2 (fun _ : Fin 4 ↦ ℝ) 3 :
        EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).intervalIntegral_comp_comm hG_ii).symm
    have hY0_3 : Y_lim 0 3 = 0 := by simp [hY0_lim]
    rw [PiLp.add_apply, hY0_3, zero_add, hproj3] at h3_eq
    rw [h3_eq]
    refine intervalIntegral.integral_congr_ae ?_
    have hsub : Ioc 0 obj.tf ⊆ Icc 0 obj.tf := Ioc_subset_Icc_self
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_lim_eq] with s hus hs
    have hs_ioc : s ∈ Ioc 0 obj.tf := (uIoc_of_le hobj.tf_pos.le) ▸ hs
    have hs_icc : s ∈ Icc 0 obj.tf := hsub hs_ioc
    have hus' := hus hs_icc
    have hV2_eq : Y_lim s 2 = V_star s 2 := by
      have hW := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) (hW_eq_Vstar hs_icc)
      simpa [W] using hW
    have hu_pair : u_lim s = ![p.gSE (xs_star s), p.gST (xs_star s)] := by
      ext k; fin_cases k <;> simp [hus'.1, hus'.2]
    have hG_eq := augField_eq_gateField_and_cost p obj (V_star s) (Y_lim s)
      (congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) (hW_eq_Vstar hs_icc))
      (congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) (hW_eq_Vstar hs_icc))
      hV2_eq (xs_star s)
    rw [← hu_pair] at hG_eq
    exact hG_eq.2.2.2
  have hcost_star_tend :
      Tendsto (fun r ↦ painCost p hE hI hT obj v₀ (xs_seq (φ r)) (hxs_seq (φ r)))
        atTop (𝓝 (painCost p hE hI hT obj v₀ xs_star hxs_star)) := by
    have hYtf_tend : Tendsto (fun r ↦ Y_seq (φ r) obj.tf) atTop (𝓝 (Y_lim obj.tf)) :=
      hY_lim_unif.tendsto_at (right_mem_Icc.mpr hobj.tf_pos.le)
    have hY3_tend : Tendsto (fun r ↦ Y_seq (φ r) obj.tf 3) atTop (𝓝 (Y_lim obj.tf 3)) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 3).tendsto _).comp hYtf_tend
    have hY2_tend : Tendsto (fun r ↦ Y_seq (φ r) obj.tf 2) atTop (𝓝 (V_star obj.tf 2)) := by
      have hV2_tf : Y_lim obj.tf 2 = V_star obj.tf 2 := by
        have hW := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2)
          (hW_eq_Vstar (right_mem_Icc.mpr hobj.tf_pos.le))
        simpa [W] using hW
      rw [← hV2_tf]
      exact ((PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 2).tendsto _).comp hYtf_tend
    have hS_tend : Tendsto (fun r ↦ obj.S (Y_seq (φ r) obj.tf 2))
        atTop (𝓝 (obj.S (V_star obj.tf 2))) :=
      (hobj.S_continuous.tendsto _).comp hY2_tend
    have hsum := hY3_tend.add hS_tend
    rw [hY3_tf] at hsum
    have heq_r : (fun r ↦ Y_seq (φ r) obj.tf 3 + obj.S (Y_seq (φ r) obj.tf 2)) =
        fun r ↦ painCost p hE hI hT obj v₀ (xs_seq (φ r)) (hxs_seq (φ r)) := by
      ext r
      simp [Y_seq, augTraj, painCost_apply]
    rw [heq_r] at hsum
    simpa [painCost_apply, painCostFromTraj_def, V_star] using hsum
  have hJ_sub_tend :
      Tendsto (fun r ↦ painCost p hE hI hT obj v₀ (xs_seq (φ r)) (hxs_seq (φ r)))
        atTop (𝓝 (sInf J_set)) := by
    have hsub : (fun r ↦ painCost p hE hI hT obj v₀ (xs_seq (φ r)) (hxs_seq (φ r))) =
        fun r ↦ J_seq (φ r) := by
      ext r; exact (hJ_eq (φ r)).symm
    rw [hsub]
    exact hJ_tend.comp hφ.tendsto_atTop
  have hstar_eq_inf : painCost p hE hI hT obj v₀ xs_star hxs_star = sInf J_set :=
    tendsto_nhds_unique hcost_star_tend hJ_sub_tend
  refine ⟨xs_star, hxs_star, fun xs hxs ↦ ?_⟩
  rw [hstar_eq_inf]
  exact csInf_le hJ_bdd ⟨xs, hxs, rfl⟩

/-- If `g_{sE}` and `g_{sT}` are proportional on `[\underline{x_s}, \overline{x_s}]`, then
`gainPairImage p obj` is convex (`theo:existenceoptimalcontrol`). -/
theorem convex_gainPairImage_of_proportional (p : GateControlSystem)
    [hp : IsAdmissibleGateSystem p] (obj : PainControlObjective)
    [hobj : IsAdmissiblePainObjective obj]
    (hprop : ∃ κ : ℝ, ∀ a ∈ Set.Icc obj.xsMin obj.xsMax, p.gSE a = κ * p.gST a) :
    Convex ℝ (gainPairImage p obj) := by
  obtain ⟨κ, hκ⟩ := hprop
  rw [convex_iff_forall_pos]
  rintro w₁ ⟨a₁, ha₁, rfl⟩ w₂ ⟨a₂, ha₂, rfl⟩ t₁ t₂ ht₁ ht₂ ht12
  let a_lo : ℝ := min a₁ a₂
  let a_hi : ℝ := max a₁ a₂
  have ha_lo_mem : a_lo ∈ Icc obj.xsMin obj.xsMax :=
    ⟨le_min ha₁.1 ha₂.1, min_le_of_left_le ha₁.2⟩
  have ha_hi_mem : a_hi ∈ Icc obj.xsMin obj.xsMax :=
    ⟨le_max_of_le_left ha₁.1, max_le ha₁.2 ha₂.2⟩
  have ha_lo_hi : a_lo ≤ a_hi := le_trans (min_le_left a₁ a₂) (le_max_left a₁ a₂)
  have hsub : Icc a_lo a_hi ⊆ Ici 0 := fun a ha ↦
    hobj.xsMin_nonneg.trans (ha_lo_mem.1.trans ha.1)
  have hgST_cont : ContinuousOn p.gST (Icc a_lo a_hi) :=
    hp.gST_adm.contDiffOn.continuousOn.mono hsub
  have hgST_mono : MonotoneOn p.gST (Ici 0) := hp.gST_adm.monotoneOn
  have ha1_ici : a₁ ∈ Ici 0 := hobj.xsMin_nonneg.trans ha₁.1
  have ha2_ici : a₂ ∈ Ici 0 := hobj.xsMin_nonneg.trans ha₂.1
  have hlo_le_1 : p.gST a_lo ≤ p.gST a₁ :=
    hgST_mono (hobj.xsMin_nonneg.trans ha_lo_mem.1) ha1_ici (min_le_left a₁ a₂)
  have hlo_le_2 : p.gST a_lo ≤ p.gST a₂ :=
    hgST_mono (hobj.xsMin_nonneg.trans ha_lo_mem.1) ha2_ici (min_le_right a₁ a₂)
  have h1_le_hi : p.gST a₁ ≤ p.gST a_hi :=
    hgST_mono ha1_ici (hobj.xsMin_nonneg.trans ha_hi_mem.1) (le_max_left a₁ a₂)
  have h2_le_hi : p.gST a₂ ≤ p.gST a_hi :=
    hgST_mono ha2_ici (hobj.xsMin_nonneg.trans ha_hi_mem.1) (le_max_right a₁ a₂)
  let y : ℝ := t₁ * p.gST a₁ + t₂ * p.gST a₂
  have hy_mem : y ∈ Icc (p.gST a_lo) (p.gST a_hi) := by
    refine ⟨?_, ?_⟩
    · calc p.gST a_lo = t₁ * p.gST a_lo + t₂ * p.gST a_lo := by rw [← add_mul, ht12, one_mul]
        _ ≤ t₁ * p.gST a₁ + t₂ * p.gST a₂ := add_le_add
            (mul_le_mul_of_nonneg_left hlo_le_1 ht₁.le)
            (mul_le_mul_of_nonneg_left hlo_le_2 ht₂.le)
    · calc t₁ * p.gST a₁ + t₂ * p.gST a₂
        _ ≤ t₁ * p.gST a_hi + t₂ * p.gST a_hi := add_le_add
            (mul_le_mul_of_nonneg_left h1_le_hi ht₁.le)
            (mul_le_mul_of_nonneg_left h2_le_hi ht₂.le)
        _ = p.gST a_hi := by rw [← add_mul, ht12, one_mul]
  obtain ⟨c, hc, hc_eq⟩ := intermediate_value_Icc ha_lo_hi hgST_cont hy_mem
  have hc_mem : c ∈ Icc obj.xsMin obj.xsMax :=
    ⟨ha_lo_mem.1.trans hc.1, hc.2.trans ha_hi_mem.2⟩
  refine ⟨c, hc_mem, ?_⟩
  ext i
  fin_cases i
  · change p.gSE c = t₁ * p.gSE a₁ + t₂ * p.gSE a₂
    rw [hκ c hc_mem, hκ a₁ ha₁, hκ a₂ ha₂, hc_eq]
    dsimp only [y]; ring
  · change p.gST c = t₁ * p.gST a₁ + t₂ * p.gST a₂
    rw [hc_eq]

private lemma bcsTanhSystem_gSE (tauE tauI tauT vuE vuI vuT vE0 vI0 vT0 alphaCI xl
    LE LI LT cSE cST cLI cLT cDI cCI cET cIT : ℝ) :
    (bcsTanhSystem tauE tauI tauT vuE vuI vuT vE0 vI0 vT0 alphaCI xl
      LE LI LT cSE cST cLI cLT cDI cCI cET cIT).gSE = fun x ↦ cSE * Real.tanh x :=
  rfl

private lemma bcsTanhSystem_gST (tauE tauI tauT vuE vuI vuT vE0 vI0 vT0 alphaCI xl
    LE LI LT cSE cST cLI cLT cDI cCI cET cIT : ℝ) :
    (bcsTanhSystem tauE tauI tauT vuE vuI vuT vE0 vI0 vT0 alphaCI xl
      LE LI LT cSE cST cLI cLT cDI cCI cET cIT).gST = fun x ↦ cST * Real.tanh x :=
  rfl

/-- Convexity of `gainPairImage` for the concrete hyperbolic-tangent BCS system. -/
theorem convex_gainPairImage_bcsTanhSystem {tauE tauI tauT : ℝ}
    (htauE : 0 < tauE) (htauI : 0 < tauI) (htauT : 0 < tauT)
    (vuE vuI vuT vE0 vI0 vT0 alphaCI : ℝ) (halpha : alphaCI ∈ Set.Icc (-1 : ℝ) 1)
    {xl : ℝ} (hxl : 0 ≤ xl) {LE LI LT : ℝ} (hLE : 0 < LE) (hLI : 0 < LI) (hLT : 0 < LT)
    {cSE cST cLI cLT cDI cCI cET cIT : ℝ} (hcSE : 0 < cSE) (hcST : 0 < cST) (hcLI : 0 < cLI)
    (hcLT : 0 < cLT) (hcDI : 0 < cDI) (hcCI : 0 < cCI) (hcET : 0 < cET) (hcIT : 0 < cIT)
    (obj : PainControlObjective) [hobj : IsAdmissiblePainObjective obj] :
    Convex ℝ (gainPairImage (bcsTanhSystem tauE tauI tauT vuE vuI vuT vE0 vI0 vT0 alphaCI xl
      LE LI LT cSE cST cLI cLT cDI cCI cET cIT) obj) := by
  let _ := isAdmissibleGateSystem_bcsTanhSystem htauE htauI htauT vuE vuI vuT vE0 vI0 vT0
    alphaCI halpha hxl hLE hLI hLT hcSE hcST hcLI hcLT hcDI hcCI hcET hcIT
  refine convex_gainPairImage_of_proportional _ obj ⟨cSE / cST, fun a _ ↦ ?_⟩
  rw [bcsTanhSystem_gSE, bcsTanhSystem_gST]
  field_simp [hcST.ne']

/-- Existence of a global optimal control for the hyperbolic-tangent BCS system. -/
theorem exists_optimalControl_bcsTanhSystem {tauE tauI tauT : ℝ}
    (htauE : 0 < tauE) (htauI : 0 < tauI) (htauT : 0 < tauT)
    (vuE vuI vuT vE0 vI0 vT0 alphaCI : ℝ) (halpha : alphaCI ∈ Set.Icc (-1 : ℝ) 1)
    {xl : ℝ} (hxl : 0 ≤ xl) {LE LI LT : ℝ} (hLE : 0 < LE) (hLI : 0 < LI) (hLT : 0 < LT)
    {cSE cST cLI cLT cDI cCI cET cIT : ℝ} (hcSE : 0 < cSE) (hcST : 0 < cST) (hcLI : 0 < cLI)
    (hcLT : 0 < cLT) (hcDI : 0 < cDI) (hcCI : 0 < cCI) (hcET : 0 < cET) (hcIT : 0 < cIT)
    (obj : PainControlObjective) [hobj : IsAdmissiblePainObjective obj]
    (v₀ : EuclideanSpace ℝ (Fin 3)) :
    let p := bcsTanhSystem tauE tauI tauT vuE vuI vuT vE0 vI0 vT0 alphaCI xl
      LE LI LT cSE cST cLI cLT cDI cCI cET cIT
    let _ := isAdmissibleGateSystem_bcsTanhSystem htauE htauI htauT vuE vuI vuT vE0 vI0 vT0
      alphaCI halpha hxl hLE hLI hLT hcSE hcST hcLI hcLT hcDI hcCI hcET hcIT
    ∃ (xs_star : ℝ → ℝ) (hxs_star : IsAdmissibleControl obj xs_star),
      ∀ (xs : ℝ → ℝ) (hxs : IsAdmissibleControl obj xs),
        painCost p
          (lipschitzWith_responseE_bcsTanhSystem htauE htauI htauT vuE vuI vuT vE0 vI0 vT0
            alphaCI halpha hxl hLE hLI hLT hcSE hcST hcLI hcLT hcDI hcCI hcET hcIT)
          (lipschitzWith_responseI_bcsTanhSystem htauE htauI htauT vuE vuI vuT vE0 vI0 vT0
            alphaCI halpha hxl hLE hLI hLT hcSE hcST hcLI hcLT hcDI hcCI hcET hcIT)
          (lipschitzWith_responseT_bcsTanhSystem htauE htauI htauT vuE vuI vuT vE0 vI0 vT0
            alphaCI halpha hxl hLE hLI hLT hcSE hcST hcLI hcLT hcDI hcCI hcET hcIT)
          obj v₀ xs_star hxs_star ≤
        painCost p
          (lipschitzWith_responseE_bcsTanhSystem htauE htauI htauT vuE vuI vuT vE0 vI0 vT0
            alphaCI halpha hxl hLE hLI hLT hcSE hcST hcLI hcLT hcDI hcCI hcET hcIT)
          (lipschitzWith_responseI_bcsTanhSystem htauE htauI htauT vuE vuI vuT vE0 vI0 vT0
            alphaCI halpha hxl hLE hLI hLT hcSE hcST hcLI hcLT hcDI hcCI hcET hcIT)
          (lipschitzWith_responseT_bcsTanhSystem htauE htauI htauT vuE vuI vuT vE0 vI0 vT0
            alphaCI halpha hxl hLE hLI hLT hcSE hcST hcLI hcLT hcDI hcCI hcET hcIT)
          obj v₀ xs hxs := by
  intro p hp_inst
  exact exists_optimalControl p
    (lipschitzWith_responseE_bcsTanhSystem htauE htauI htauT vuE vuI vuT vE0 vI0 vT0
      alphaCI halpha hxl hLE hLI hLT hcSE hcST hcLI hcLT hcDI hcCI hcET hcIT)
    (lipschitzWith_responseI_bcsTanhSystem htauE htauI htauT vuE vuI vuT vE0 vI0 vT0
      alphaCI halpha hxl hLE hLI hLT hcSE hcST hcLI hcLT hcDI hcCI hcET hcIT)
    (lipschitzWith_responseT_bcsTanhSystem htauE htauI htauT vuE vuI vuT vE0 vI0 vT0
      alphaCI halpha hxl hLE hLI hLT hcSE hcST hcLI hcLT hcDI hcCI hcET hcIT)
    obj
    (convex_gainPairImage_bcsTanhSystem htauE htauI htauT vuE vuI vuT vE0 vI0 vT0
      alphaCI halpha hxl hLE hLI hLT hcSE hcST hcLI hcLT hcDI hcCI hcET hcIT obj)
    v₀

/-- Non-vacuity benchmark: the concrete hyperbolic-tangent BCS system with physiological threshold
`V_u = -55` and linear terminal cost `S(v) = v` admits an optimal control on `[0, 1]`. -/
theorem exists_optimalControl_bcsTanh_benchmark (v₀ : EuclideanSpace ℝ (Fin 3)) :
    let p := bcsTanhSystem 1 1 1 (-55) (-55) (-55) (-60) (-60) (-60) 0 1
      1 1 1 1 1 1 1 1 1 1 1
    let obj : PainControlObjective := ⟨1, 0, 10, 1, id, 1, 1⟩
    let _ := isAdmissibleGateSystem_bcsTanhSystem zero_lt_one zero_lt_one zero_lt_one
      (-55) (-55) (-55) (-60) (-60) (-60) 0 (by norm_num) zero_le_one
      zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
      zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    let _ : IsAdmissiblePainObjective obj :=
      ⟨zero_lt_one, le_rfl, by norm_num, zero_lt_one, contDiff_id, zero_lt_one,
        fun v ↦ by change (1 : ℝ) ≤ deriv id v ∧ deriv id v ≤ 1; simp⟩
    ∃ (xs_star : ℝ → ℝ) (hxs_star : IsAdmissibleControl obj xs_star),
      ∀ (xs : ℝ → ℝ) (hxs : IsAdmissibleControl obj xs),
        painCost p
          (lipschitzWith_responseE_bcsTanhSystem zero_lt_one zero_lt_one zero_lt_one
            (-55) (-55) (-55) (-60) (-60) (-60) 0 (by norm_num) zero_le_one
            zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
            zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one)
          (lipschitzWith_responseI_bcsTanhSystem zero_lt_one zero_lt_one zero_lt_one
            (-55) (-55) (-55) (-60) (-60) (-60) 0 (by norm_num) zero_le_one
            zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
            zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one)
          (lipschitzWith_responseT_bcsTanhSystem zero_lt_one zero_lt_one zero_lt_one
            (-55) (-55) (-55) (-60) (-60) (-60) 0 (by norm_num) zero_le_one
            zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
            zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one)
          obj v₀ xs_star hxs_star ≤
        painCost p
          (lipschitzWith_responseE_bcsTanhSystem zero_lt_one zero_lt_one zero_lt_one
            (-55) (-55) (-55) (-60) (-60) (-60) 0 (by norm_num) zero_le_one
            zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
            zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one)
          (lipschitzWith_responseI_bcsTanhSystem zero_lt_one zero_lt_one zero_lt_one
            (-55) (-55) (-55) (-60) (-60) (-60) 0 (by norm_num) zero_le_one
            zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
            zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one)
          (lipschitzWith_responseT_bcsTanhSystem zero_lt_one zero_lt_one zero_lt_one
            (-55) (-55) (-55) (-60) (-60) (-60) 0 (by norm_num) zero_le_one
            zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
            zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one)
          obj v₀ xs hxs := by
  intro p obj hp_inst hobj_inst
  exact exists_optimalControl_bcsTanhSystem zero_lt_one zero_lt_one zero_lt_one
    (-55) (-55) (-55) (-60) (-60) (-60) 0 (by norm_num) zero_le_one
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one obj v₀

end ExistenceOfOptimalControl

end Papers.arxiv_2501_14821
